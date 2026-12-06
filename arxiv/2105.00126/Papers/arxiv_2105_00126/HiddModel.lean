module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
José Eduardo Carvajal-Rubio, Juan Diego Sánchez-Torres, Michael Defoort,
Mohamed Djemai, Alexander G. Loukianov,
"On the Efficient Implementation of an Implicit Discrete-Time Differentiator",
arXiv:2105.00126 (v1), https://arxiv.org/abs/2105.00126.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Interval
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# HIDD Toeplitz Model and Implicit Switching Pair (Section II)

Formalization of Section II (`conference_041818.tex:138–205`) of Carvajal-Rubio,
Sánchez-Torres, Defoort, Djemai, and Loukianov (`arXiv:2105.00126v1`):

1. **HIDD matrices and discrete-time state update (`conference_041818.tex:141–170`)**:
   upper-triangular Toeplitz transition and input matrices `hiddPhi` and `hiddBStar` built
   directly from `Matrix.toeplitz`, inheriting `Matrix.IsToeplitz`, `Matrix.IsBanded 0 n`, and
   `Matrix.BlockTriangular id`, together with `hiddPsi` and `hiddNextState`.
2. **Switching coefficients, auxiliary polynomials, and Lemma 1
   (`conference_041818.tex:174–202`)**: `hiddCoeffA`, `hiddCoeffB`, `hiddPolyEval`,
   `hiddPolyNeg`, `hiddPolyPos`, unique positive roots `hiddRootNeg` and `hiddRootPos`,
   switching selector pair `(hiddSigmaTilde, hiddXi)`, and direct HIDD-parameter uniqueness
   (`existsUnique_hidd_implicit_pair_of_params`).

## Main declarations

- `Papers.arxiv_2105_00126.hiddPhi`, `Papers.arxiv_2105_00126.hiddBStar`,
  `Papers.arxiv_2105_00126.hiddPsi`, `Papers.arxiv_2105_00126.hiddNextState`.
- `Papers.arxiv_2105_00126.hiddCoeffA`, `Papers.arxiv_2105_00126.hiddCoeffB`,
  `Papers.arxiv_2105_00126.hiddPolyEval`, `Papers.arxiv_2105_00126.hiddPolyNeg`,
  `Papers.arxiv_2105_00126.hiddPolyPos`,
  `Papers.arxiv_2105_00126.existsUnique_pos_root_hiddPolyEval`,
  `Papers.arxiv_2105_00126.hiddRootNeg`, `Papers.arxiv_2105_00126.hiddRootPos`,
  `Papers.arxiv_2105_00126.hiddSigmaTilde`, `Papers.arxiv_2105_00126.hiddXi`,
  `Papers.arxiv_2105_00126.existsUnique_hidd_implicit_pair`,
  `Papers.arxiv_2105_00126.existsUnique_hidd_implicit_pair_of_params`,
  `Papers.arxiv_2105_00126.hiddNextState_zero_sub_eq_hiddSigmaTilde`.

## Source correspondence

- `conference_041818.tex` (`arXiv:2105.00126v1`):
  Section II (HIDD state equation at `conference_041818.tex:141–147`, $\Phi(\tau)$ and
  $B^\ast(\tau)$ at `conference_041818.tex:149–170`, and Lemma 1 at
  `conference_041818.tex:174–202`).

## Formalization Notes

None in this module (Section II.A and Section III statement discrepancies are documented in
`Papers/arxiv_2105_00126/SwitchingRoot.lean`, `Papers/arxiv_2105_00126/OperationCounts.lean`,
`Papers/arxiv_2105_00126/TimeComplexity.lean`, and `README.md`).
-/

public section

namespace Papers.arxiv_2105_00126

open scoped Matrix

/-! ### 1. HIDD Toeplitz Matrices and State Update -/

section MatricesAndState

/-- State-transition matrix $\Phi(\tau) \in \mathbb{R}^{(n+1) \times (n+1)}$
(`conference_041818.tex:149–159`) constructed via `Matrix.toeplitz` with upper-triangular entry
$\tau^{j-i}/(j-i)!$ for $i \le j$ and $0$ below the diagonal. -/
noncomputable def hiddPhi (n : ℕ) (τ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.toeplitz (n + 1) fun k ↦
    if 0 ≤ k then τ ^ k.toNat / (k.toNat.factorial : ℝ) else 0

/-- Definitional unfolding of `hiddPhi`. -/
theorem hiddPhi_def (n : ℕ) (τ : ℝ) :
    hiddPhi n τ =
      Matrix.toeplitz (n + 1) (fun k ↦
        if 0 ≤ k then τ ^ k.toNat / (k.toNat.factorial : ℝ) else 0) := by rfl

/-- Entry evaluation for `hiddPhi`. -/
@[simp]
theorem hiddPhi_apply (n : ℕ) (τ : ℝ) (i j : Fin (n + 1)) :
    hiddPhi n τ i j =
      if (i : ℕ) ≤ (j : ℕ) then
        τ ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ)).factorial : ℝ)
      else 0 := by
  rw [hiddPhi, Matrix.toeplitz_apply]
  split_ifs with h1 h2 h2
  · rw [show ((j : ℤ) - (i : ℤ)).toNat = (j : ℕ) - (i : ℕ) by omega]
  · omega
  · omega
  · rfl

/-- Entries of `hiddPhi` strictly below the main diagonal vanish. -/
theorem hiddPhi_of_lt {n : ℕ} (τ : ℝ) {i j : Fin (n + 1)} (hij : j < i) :
    hiddPhi n τ i j = 0 := by
  simp [not_le.mpr hij]

/-- `hiddPhi n τ` is a Toeplitz matrix (`Matrix.IsToeplitz`). -/
theorem hiddPhi_isToeplitz (n : ℕ) (τ : ℝ) : (hiddPhi n τ).IsToeplitz :=
  Matrix.isToeplitz_toeplitz (n + 1) _

/-- `hiddPhi n τ` is upper-triangular `(0, n)`-banded (`Matrix.IsBanded 0 n`). -/
theorem hiddPhi_isBanded (n : ℕ) (τ : ℝ) : (hiddPhi n τ).IsBanded 0 n := by
  intro i j hgt
  rcases hgt with hlow | hup
  · exact hiddPhi_of_lt τ (by rw [Fin.lt_def]; omega)
  · exfalso; omega

/-- `hiddPhi n τ` is upper triangular (`BlockTriangular id`). -/
theorem hiddPhi_blockTriangular (n : ℕ) (τ : ℝ) : (hiddPhi n τ).BlockTriangular id :=
  fun _ _ hij ↦ hiddPhi_of_lt τ hij

/-- Every diagonal entry of `hiddPhi n τ` equals `1`. -/
theorem hiddPhi_diag (n : ℕ) (τ : ℝ) (i : Fin (n + 1)) : hiddPhi n τ i i = 1 := by simp

/-- Upper-triangular entries of `hiddPhi n τ` depend only on `(j : ℕ) - (i : ℕ)`. -/
theorem hiddPhi_eq_of_sub_eq {n : ℕ} (τ : ℝ) {i₁ j₁ i₂ j₂ : Fin (n + 1)}
    (h₁ : (i₁ : ℕ) ≤ (j₁ : ℕ)) (h₂ : (i₂ : ℕ) ≤ (j₂ : ℕ))
    (hsub : (j₁ : ℕ) - (i₁ : ℕ) = (j₂ : ℕ) - (i₂ : ℕ)) :
    hiddPhi n τ i₁ j₁ = hiddPhi n τ i₂ j₂ := by simp [h₁, h₂, hsub]

/-- Toeplitz shift-invariance of `hiddPhi n τ`: entry `(i, j)` depends only on
`(j : ℤ) - (i : ℤ)`. -/
theorem hiddPhi_toeplitz {n : ℕ} (τ : ℝ) {i₁ j₁ i₂ j₂ : Fin (n + 1)}
    (hsub : (j₁ : ℤ) - (i₁ : ℤ) = (j₂ : ℤ) - (i₂ : ℤ)) :
    hiddPhi n τ i₁ j₁ = hiddPhi n τ i₂ j₂ :=
  hiddPhi_isToeplitz n τ i₁ j₁ i₂ j₂ hsub

/-- Input matrix $B^\ast(\tau) \in \mathbb{R}^{(n+1) \times (n+1)}$
(`conference_041818.tex:160-170`) constructed via `Matrix.toeplitz` with upper-triangular entry
$\tau^{j-i+1}/(j-i+1)!$ for $i \le j$ and $0$ below the diagonal. -/
noncomputable def hiddBStar (n : ℕ) (τ : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.toeplitz (n + 1) fun k ↦
    if 0 ≤ k then τ ^ (k.toNat + 1) / ((k.toNat + 1).factorial : ℝ) else 0

/-- Definitional unfolding of `hiddBStar`. -/
theorem hiddBStar_def (n : ℕ) (τ : ℝ) :
    hiddBStar n τ =
      Matrix.toeplitz (n + 1) (fun k ↦
        if 0 ≤ k then τ ^ (k.toNat + 1) / ((k.toNat + 1).factorial : ℝ) else 0) := by rfl

/-- Entry evaluation for `hiddBStar`. -/
@[simp]
theorem hiddBStar_apply (n : ℕ) (τ : ℝ) (i j : Fin (n + 1)) :
    hiddBStar n τ i j =
      if (i : ℕ) ≤ (j : ℕ) then
        τ ^ ((j : ℕ) - (i : ℕ) + 1) / (((j : ℕ) - (i : ℕ) + 1).factorial : ℝ)
      else 0 := by
  rw [hiddBStar, Matrix.toeplitz_apply]
  split_ifs with h1 h2 h2
  · rw [show ((j : ℤ) - (i : ℤ)).toNat = (j : ℕ) - (i : ℕ) by omega]
  · omega
  · omega
  · rfl

/-- Entries of `hiddBStar` strictly below the main diagonal vanish. -/
theorem hiddBStar_of_lt {n : ℕ} (τ : ℝ) {i j : Fin (n + 1)} (hij : j < i) :
    hiddBStar n τ i j = 0 := by
  simp [not_le.mpr hij]

/-- `hiddBStar n τ` is a Toeplitz matrix (`Matrix.IsToeplitz`). -/
theorem hiddBStar_isToeplitz (n : ℕ) (τ : ℝ) : (hiddBStar n τ).IsToeplitz :=
  Matrix.isToeplitz_toeplitz (n + 1) _

/-- `hiddBStar n τ` is upper-triangular `(0, n)`-banded (`Matrix.IsBanded 0 n`). -/
theorem hiddBStar_isBanded (n : ℕ) (τ : ℝ) : (hiddBStar n τ).IsBanded 0 n := by
  intro i j hgt
  rcases hgt with hlow | hup
  · exact hiddBStar_of_lt τ (by rw [Fin.lt_def]; omega)
  · exfalso; omega

/-- `hiddBStar n τ` is upper triangular (`BlockTriangular id`). -/
theorem hiddBStar_blockTriangular (n : ℕ) (τ : ℝ) : (hiddBStar n τ).BlockTriangular id :=
  fun _ _ hij ↦ hiddBStar_of_lt τ hij

/-- Every diagonal entry of `hiddBStar n τ` equals `τ`. -/
theorem hiddBStar_diag (n : ℕ) (τ : ℝ) (i : Fin (n + 1)) : hiddBStar n τ i i = τ := by simp

/-- Upper-triangular entries of `hiddBStar n τ` depend only on `(j : ℕ) - (i : ℕ)`. -/
theorem hiddBStar_eq_of_sub_eq {n : ℕ} (τ : ℝ) {i₁ j₁ i₂ j₂ : Fin (n + 1)}
    (h₁ : (i₁ : ℕ) ≤ (j₁ : ℕ)) (h₂ : (i₂ : ℕ) ≤ (j₂ : ℕ))
    (hsub : (j₁ : ℕ) - (i₁ : ℕ) = (j₂ : ℕ) - (i₂ : ℕ)) :
    hiddBStar n τ i₁ j₁ = hiddBStar n τ i₂ j₂ := by simp [h₁, h₂, hsub]

/-- Toeplitz shift-invariance of `hiddBStar n τ`: entry `(i, j)` depends only on
`(j : ℤ) - (i : ℤ)`. -/
theorem hiddBStar_toeplitz {n : ℕ} (τ : ℝ) {i₁ j₁ i₂ j₂ : Fin (n + 1)}
    (hsub : (j₁ : ℤ) - (i₁ : ℤ) = (j₂ : ℤ) - (i₂ : ℤ)) :
    hiddBStar n τ i₁ j₁ = hiddBStar n τ i₂ j₂ :=
  hiddBStar_isToeplitz n τ i₁ j₁ i₂ j₂ hsub

/-- Implicit correction component $\Psi_{i,n}(\widetilde{\sigma}_{0,k+1})$
(`conference_041818.tex:145`). -/
noncomputable def hiddPsi (n : ℕ) (L : ℝ) (lam : Fin (n + 1) → ℝ)
    (σTilde ξ : ℝ) (i : Fin (n + 1)) : ℝ :=
  -lam ⟨n - (i : ℕ), by omega⟩ *
    L ^ (((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) *
    |σTilde| ^ (((n - (i : ℕ) : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ

/-- Definitional unfolding of `hiddPsi`. -/
theorem hiddPsi_def (n : ℕ) (L : ℝ) (lam : Fin (n + 1) → ℝ) (σTilde ξ : ℝ) :
    hiddPsi n L lam σTilde ξ = fun (i : Fin (n + 1)) ↦
      -lam ⟨n - (i : ℕ), by omega⟩ *
        L ^ (((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) *
        |σTilde| ^ (((n - (i : ℕ) : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ := by rfl

/-- Component evaluation of `hiddPsi`. -/
@[simp]
theorem hiddPsi_apply (n : ℕ) (L : ℝ) (lam : Fin (n + 1) → ℝ)
    (σTilde ξ : ℝ) (i : Fin (n + 1)) :
    hiddPsi n L lam σTilde ξ i =
      -lam ⟨n - (i : ℕ), by omega⟩ *
        L ^ (((i : ℕ) + 1 : ℝ) / ((n : ℝ) + 1)) *
        |σTilde| ^ (((n - (i : ℕ) : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ := by rfl

/-- One-step HIDD state update
$z_{k+1} = \Phi(\tau) z_k + B^\ast(\tau) v(\widetilde{\sigma}_{0,k+1})$
(`conference_041818.tex:141-147`). -/
noncomputable def hiddNextState (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (σTilde ξ : ℝ) : Fin (n + 1) → ℝ :=
  hiddPhi n τ *ᵥ z + hiddBStar n τ *ᵥ hiddPsi n L lam σTilde ξ

/-- Definitional unfolding of `hiddNextState`. -/
theorem hiddNextState_def (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ) (σTilde ξ : ℝ) :
    hiddNextState n τ L lam z σTilde ξ =
      hiddPhi n τ *ᵥ z + hiddBStar n τ *ᵥ hiddPsi n L lam σTilde ξ := by rfl

/-- Component evaluation of `hiddNextState`. -/
@[simp]
theorem hiddNextState_apply (n : ℕ) (τ L : ℝ) (lam z : Fin (n + 1) → ℝ)
    (σTilde ξ : ℝ) (i : Fin (n + 1)) :
    hiddNextState n τ L lam z σTilde ξ i =
      (hiddPhi n τ *ᵥ z) i + (hiddBStar n τ *ᵥ hiddPsi n L lam σTilde ξ) i := by rfl

end MatricesAndState

/-! ### 2. Switching Coefficients, Auxiliary Polynomials, and Unique Switching Pair -/

section SwitchingPair

/-- Polynomial coefficient $a_l = \frac{\tau^{n-l+1}}{(n-l+1)!} \lambda_l L^{\frac{n-l+1}{n+1}}$
(`conference_041818.tex:178`). -/
noncomputable def hiddCoeffA (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ)
    (l : Fin (n + 1)) : ℝ :=
  (τ ^ (n - (l : ℕ) + 1) / (((n - (l : ℕ) + 1).factorial : ℝ))) *
    lam l * L ^ (((n - (l : ℕ) + 1 : ℕ) : ℝ) / ((n : ℝ) + 1))

/-- Definitional unfolding of `hiddCoeffA`. -/
theorem hiddCoeffA_def (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ) :
    hiddCoeffA n τ L lam = fun (l : Fin (n + 1)) ↦
      (τ ^ (n - (l : ℕ) + 1) / (((n - (l : ℕ) + 1).factorial : ℝ))) *
        lam l * L ^ (((n - (l : ℕ) + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) := by rfl

/-- Component evaluation of `hiddCoeffA`. -/
@[simp]
theorem hiddCoeffA_apply (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ) (l : Fin (n + 1)) :
    hiddCoeffA n τ L lam l =
      (τ ^ (n - (l : ℕ) + 1) / (((n - (l : ℕ) + 1).factorial : ℝ))) *
        lam l * L ^ (((n - (l : ℕ) + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) := by rfl

/-- Every coefficient `hiddCoeffA n τ L lam l` is strictly positive for `0 < τ`, `0 < L`, and
positive gains `lam`. -/
theorem hiddCoeffA_pos {n : ℕ} {τ L : ℝ} {lam : Fin (n + 1) → ℝ}
    (hτ : 0 < τ) (hL : 0 < L) (hlam : ∀ j, 0 < lam j) (l : Fin (n + 1)) :
    0 < hiddCoeffA n τ L lam l := by
  rw [hiddCoeffA_apply]
  have hfac : (0 : ℝ) < (((n - (l : ℕ) + 1).factorial : ℕ) : ℝ) := by positivity
  exact mul_pos (mul_pos (div_pos (pow_pos hτ _) hfac) (hlam l)) (Real.rpow_pos_of_pos hL _)

/-- Every coefficient `hiddCoeffA n τ L lam l` is nonnegative for `0 ≤ τ`, `0 ≤ L`, and
nonnegative gains `lam`. -/
theorem hiddCoeffA_nonneg {n : ℕ} {τ L : ℝ} {lam : Fin (n + 1) → ℝ}
    (hτ : 0 ≤ τ) (hL : 0 ≤ L) (hlam : ∀ j, 0 ≤ lam j) (l : Fin (n + 1)) :
    0 ≤ hiddCoeffA n τ L lam l := by
  rw [hiddCoeffA_apply]
  exact mul_nonneg (mul_nonneg (div_nonneg (pow_nonneg hτ _) (by positivity)) (hlam l))
    (Real.rpow_nonneg hL _)

/-- Closed form of the zero-index coefficient $a_0 = \frac{\tau^{n+1}}{(n+1)!} \lambda_0 L$. -/
theorem hiddCoeffA_zero (n : ℕ) (τ L : ℝ) (lam : Fin (n + 1) → ℝ) :
    hiddCoeffA n τ L lam 0 = (τ ^ (n + 1) / ((n + 1).factorial : ℝ)) * lam 0 * L := by
  rw [hiddCoeffA_apply]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : (((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) = 1 := by
    push_cast
    exact div_self hn
  rw [Fin.val_zero, Nat.sub_zero, hexp, Real.rpow_one]

/-- Switching parameter $b_k = -\sigma_{0,k} - \sum_{l=1}^n \frac{\tau^l}{l!} z_{l,k}$
(`conference_041818.tex:179`). -/
noncomputable def hiddCoeffB (n : ℕ) (τ σ₀ : ℝ) (z : Fin (n + 1) → ℝ) : ℝ :=
  -σ₀ - ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
    (τ ^ (l : ℕ) / ((l : ℕ).factorial : ℝ)) * z l

/-- Definitional unfolding of `hiddCoeffB`. -/
theorem hiddCoeffB_def (n : ℕ) (τ σ₀ : ℝ) (z : Fin (n + 1) → ℝ) :
    hiddCoeffB n τ σ₀ z =
      -σ₀ - ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
        (τ ^ (l : ℕ) / ((l : ℕ).factorial : ℝ)) * z l := by rfl

/-- Evaluation of `hiddCoeffB`. -/
@[simp]
theorem hiddCoeffB_apply (n : ℕ) (τ σ₀ : ℝ) (z : Fin (n + 1) → ℝ) :
    hiddCoeffB n τ σ₀ z =
      -σ₀ - ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
        (τ ^ (l : ℕ) / ((l : ℕ).factorial : ℝ)) * z l := by rfl

/-- Monic auxiliary polynomial $p(r) = r^{n+1} + \sum_{l=1}^n a_l r^l + c_0$. -/
noncomputable def hiddPolyEval (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) : ℝ :=
  r ^ (n + 1) + (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * r ^ (l : ℕ)) + c₀

/-- Definitional unfolding of `hiddPolyEval`. -/
theorem hiddPolyEval_def (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ : ℝ) :
    hiddPolyEval n a c₀ = fun r ↦
      r ^ (n + 1) + (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * r ^ (l : ℕ)) + c₀ := by rfl

/-- Evaluation of `hiddPolyEval`. -/
@[simp]
theorem hiddPolyEval_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ r : ℝ) :
    hiddPolyEval n a c₀ r =
      r ^ (n + 1) + (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * r ^ (l : ℕ)) + c₀ := by rfl

/-- Auxiliary polynomial for the negative branch $b > a_0$ (`conference_041818.tex:189`). -/
noncomputable def hiddPolyNeg (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) : ℝ :=
  hiddPolyEval n a (-b + a 0) r

/-- Definitional unfolding of `hiddPolyNeg`. -/
theorem hiddPolyNeg_def (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) :
    hiddPolyNeg n a b = fun r ↦ hiddPolyEval n a (-b + a 0) r := by rfl

/-- Reduction of `hiddPolyNeg` to `hiddPolyEval`. -/
theorem hiddPolyNeg_eq_hiddPolyEval (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) :
    hiddPolyNeg n a b r = hiddPolyEval n a (-b + a 0) r := by rfl

/-- Expanded evaluation of `hiddPolyNeg`. -/
@[simp]
theorem hiddPolyNeg_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) :
    hiddPolyNeg n a b r =
      r ^ (n + 1) + (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * r ^ (l : ℕ)) +
        (-b + a 0) := by rfl

/-- Auxiliary polynomial for the positive branch $b < -a_0$ (`conference_041818.tex:198`). -/
noncomputable def hiddPolyPos (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) : ℝ :=
  hiddPolyEval n a (b + a 0) r

/-- Definitional unfolding of `hiddPolyPos`. -/
theorem hiddPolyPos_def (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) :
    hiddPolyPos n a b = fun r ↦ hiddPolyEval n a (b + a 0) r := by rfl

/-- Reduction of `hiddPolyPos` to `hiddPolyEval`. -/
theorem hiddPolyPos_eq_hiddPolyEval (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) :
    hiddPolyPos n a b r = hiddPolyEval n a (b + a 0) r := by rfl

/-- Expanded evaluation of `hiddPolyPos`. -/
@[simp]
theorem hiddPolyPos_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (b r : ℝ) :
    hiddPolyPos n a b r =
      r ^ (n + 1) + (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * r ^ (l : ℕ)) +
        (b + a 0) := by rfl

/-- Global continuity of `hiddPolyEval n a c₀`. -/
theorem continuous_hiddPolyEval (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ : ℝ) :
    Continuous (hiddPolyEval n a c₀) := by
  unfold hiddPolyEval
  fun_prop

/-- Continuity of `hiddPolyEval n a c₀` on `[0, ∞)`. -/
theorem continuousOn_hiddPolyEval_Ici (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ : ℝ) :
    ContinuousOn (hiddPolyEval n a c₀) (Set.Ici 0) :=
  (continuous_hiddPolyEval n a c₀).continuousOn

/-- Strict monotonicity of `hiddPolyEval n a c₀` on `[0, ∞)` when `∀ l ≠ 0, 0 ≤ a l`. -/
theorem strictMonoOn_hiddPolyEval {n : ℕ} {a : Fin (n + 1) → ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (c₀ : ℝ) :
    StrictMonoOn (hiddPolyEval n a c₀) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  simp only [hiddPolyEval_apply]
  have hpow : x ^ (n + 1) < y ^ (n + 1) := pow_lt_pow_left₀ hxy hx (Nat.succ_ne_zero n)
  have hsum :
      ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * x ^ (l : ℕ) ≤
        ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * y ^ (l : ℕ) :=
    Finset.sum_le_sum fun l hl ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le (l : ℕ))
        (ha l (Finset.ne_of_mem_erase hl))
  linarith

/-- Value of `hiddPolyEval n a c₀` at `0` equals `c₀`. -/
theorem hiddPolyEval_zero (n : ℕ) (a : Fin (n + 1) → ℝ) (c₀ : ℝ) :
    hiddPolyEval n a c₀ 0 = c₀ := by
  have hsum : ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * (0 : ℝ) ^ (l : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hl0 : (l : ℕ) ≠ 0 := Fin.val_ne_zero_iff.mpr (Finset.ne_of_mem_erase hl)
    simp [zero_pow hl0]
  simp [hiddPolyEval_apply, hsum]

/-- When `∀ l ≠ 0, 0 ≤ a l` and `c₀ < 0`, `hiddPolyEval n a c₀` has a unique positive root. -/
theorem existsUnique_pos_root_hiddPolyEval {n : ℕ} {a : Fin (n + 1) → ℝ} {c₀ : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hc₀ : c₀ < 0) :
    ∃! r₀ : ℝ, 0 < r₀ ∧ hiddPolyEval n a c₀ r₀ = 0 := by
  let R : ℝ := -c₀ + 1
  have hR_nonneg : 0 ≤ R := by dsimp [R]; linarith
  have hR_val : 0 < hiddPolyEval n a c₀ R := by
    rw [hiddPolyEval_apply]
    have hpow : R ≤ R ^ (n + 1) := le_self_pow₀ (by dsimp [R]; linarith) (Nat.succ_ne_zero n)
    have hsum : 0 ≤ ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * R ^ (l : ℕ) :=
      Finset.sum_nonneg fun l hl ↦
        mul_nonneg (ha l (Finset.ne_of_mem_erase hl)) (pow_nonneg hR_nonneg _)
    dsimp [R] at hpow ⊢; linarith
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc hR_nonneg
    (continuous_hiddPolyEval n a c₀).continuousOn
    (by rw [hiddPolyEval_zero]; exact ⟨hc₀.le, hR_val.le⟩)
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_mem.1 fun hzero ↦ by
    rw [← hzero, hiddPolyEval_zero] at hr₀_eq; linarith
  refine ⟨r₀, ⟨hr₀_pos, hr₀_eq⟩, fun r₁ ⟨hr₁_pos, hr₁_eq⟩ ↦
    (strictMonoOn_hiddPolyEval ha c₀).injOn hr₁_pos.le hr₀_pos.le (hr₁_eq.trans hr₀_eq.symm)⟩

/-- Existence and uniqueness of the positive root of `hiddPolyNeg n a b`
(Lemma 1, `conference_041818.tex:186-191`). -/
theorem existsUnique_pos_root_hiddPolyNeg {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : a 0 < b) :
    ∃! r₀ : ℝ, 0 < r₀ ∧ hiddPolyNeg n a b r₀ = 0 :=
  existsUnique_pos_root_hiddPolyEval ha (by linarith)

/-- Existence and uniqueness of the positive root of `hiddPolyPos n a b`
(Lemma 1, `conference_041818.tex:195-200`). -/
theorem existsUnique_pos_root_hiddPolyPos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : b < -a 0) :
    ∃! r₀ : ℝ, 0 < r₀ ∧ hiddPolyPos n a b r₀ = 0 :=
  existsUnique_pos_root_hiddPolyEval ha (by linarith)

/-- Witness existence packaging the unique positive root of `hiddPolyNeg n a b` when valid. -/
theorem hiddRootNeg_exists (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) :
    ∃ r₀ : ℝ,
      (((∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) ∧ a 0 < b) →
        0 < r₀ ∧ hiddPolyNeg n a b r₀ = 0) ∧
      (¬((∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) ∧ a 0 < b) → r₀ = 0) := by
  classical
  by_cases h : (∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) ∧ a 0 < b
  · obtain ⟨r₀, hr₀, _⟩ := existsUnique_pos_root_hiddPolyNeg h.1 h.2
    exact ⟨r₀, fun _ ↦ hr₀, fun hn ↦ False.elim (hn h)⟩
  · exact ⟨0, fun hp ↦ False.elim (h hp), fun _ ↦ rfl⟩

/-- Unique positive root of `hiddPolyNeg n a b` in Case 1 ($b > a_0$). -/
noncomputable def hiddRootNeg (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) : ℝ :=
  Classical.choose (hiddRootNeg_exists n a b)

/-- Definitional unfolding of `hiddRootNeg`. -/
theorem hiddRootNeg_def (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) :
    hiddRootNeg n a b = Classical.choose (hiddRootNeg_exists n a b) := by rfl

/-- Specification of `hiddRootNeg`: positivity and root property. -/
theorem hiddRootNeg_spec {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : a 0 < b) :
    0 < hiddRootNeg n a b ∧ hiddPolyNeg n a b (hiddRootNeg n a b) = 0 :=
  (Classical.choose_spec (hiddRootNeg_exists n a b)).1 ⟨ha, hb⟩

/-- Positivity of `hiddRootNeg n a b`. -/
theorem hiddRootNeg_pos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : a 0 < b) : 0 < hiddRootNeg n a b :=
  (hiddRootNeg_spec ha hb).1

/-- Root equation `hiddPolyNeg n a b (hiddRootNeg n a b) = 0`. -/
theorem hiddPolyNeg_hiddRootNeg {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : a 0 < b) :
    hiddPolyNeg n a b (hiddRootNeg n a b) = 0 :=
  (hiddRootNeg_spec ha hb).2

/-- Uniqueness of `hiddRootNeg`: any positive root of `hiddPolyNeg n a b` equals
`hiddRootNeg n a b`. -/
theorem hiddRootNeg_eq {n : ℕ} {a : Fin (n + 1) → ℝ} {b r : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : a 0 < b)
    (hrpos : 0 < r) (hroot : hiddPolyNeg n a b r = 0) :
    hiddRootNeg n a b = r :=
  (existsUnique_pos_root_hiddPolyNeg ha hb).unique (hiddRootNeg_spec ha hb) ⟨hrpos, hroot⟩

/-- Witness existence packaging the unique positive root of `hiddPolyPos n a b` when valid. -/
theorem hiddRootPos_exists (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) :
    ∃ r₀ : ℝ,
      (((∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) ∧ b < -a 0) →
        0 < r₀ ∧ hiddPolyPos n a b r₀ = 0) ∧
      (¬((∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) ∧ b < -a 0) → r₀ = 0) := by
  classical
  by_cases h : (∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) ∧ b < -a 0
  · obtain ⟨r₀, hr₀, _⟩ := existsUnique_pos_root_hiddPolyPos h.1 h.2
    exact ⟨r₀, fun _ ↦ hr₀, fun hn ↦ False.elim (hn h)⟩
  · exact ⟨0, fun hp ↦ False.elim (h hp), fun _ ↦ rfl⟩

/-- Unique positive root of `hiddPolyPos n a b` in Case 3 ($b < -a_0$). -/
noncomputable def hiddRootPos (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) : ℝ :=
  Classical.choose (hiddRootPos_exists n a b)

/-- Definitional unfolding of `hiddRootPos`. -/
theorem hiddRootPos_def (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) :
    hiddRootPos n a b = Classical.choose (hiddRootPos_exists n a b) := by rfl

/-- Specification of `hiddRootPos`: positivity and root property. -/
theorem hiddRootPos_spec {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : b < -a 0) :
    0 < hiddRootPos n a b ∧ hiddPolyPos n a b (hiddRootPos n a b) = 0 :=
  (Classical.choose_spec (hiddRootPos_exists n a b)).1 ⟨ha, hb⟩

/-- Positivity of `hiddRootPos n a b`. -/
theorem hiddRootPos_pos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : b < -a 0) : 0 < hiddRootPos n a b :=
  (hiddRootPos_spec ha hb).1

/-- Root equation `hiddPolyPos n a b (hiddRootPos n a b) = 0`. -/
theorem hiddPolyPos_hiddRootPos {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : b < -a 0) :
    hiddPolyPos n a b (hiddRootPos n a b) = 0 :=
  (hiddRootPos_spec ha hb).2

/-- Uniqueness of `hiddRootPos`: any positive root of `hiddPolyPos n a b` equals
`hiddRootPos n a b`. -/
theorem hiddRootPos_eq {n : ℕ} {a : Fin (n + 1) → ℝ} {b r : ℝ}
    (ha : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l) (hb : b < -a 0)
    (hrpos : 0 < r) (hroot : hiddPolyPos n a b r = 0) :
    hiddRootPos n a b = r :=
  (existsUnique_pos_root_hiddPolyPos ha hb).unique (hiddRootPos_spec ha hb) ⟨hrpos, hroot⟩

/-- Implicit error variable $\widetilde{\sigma}_{0,k+1}$ across the three switching regimes
(Lemma 1, `conference_041818.tex:184-201`). -/
noncomputable def hiddSigmaTilde (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) : ℝ :=
  if a 0 < b then -(hiddRootNeg n a b) ^ (n + 1)
  else if b < -a 0 then (hiddRootPos n a b) ^ (n + 1)
  else 0

/-- Definitional unfolding of `hiddSigmaTilde`. -/
theorem hiddSigmaTilde_def (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) :
    hiddSigmaTilde n a b =
      if a 0 < b then -(hiddRootNeg n a b) ^ (n + 1)
      else if b < -a 0 then (hiddRootPos n a b) ^ (n + 1)
      else 0 := by rfl

/-- Evaluation of `hiddSigmaTilde` in Case 1 ($a_0 < b$). -/
@[simp]
theorem hiddSigmaTilde_of_gt {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ} (hb : a 0 < b) :
    hiddSigmaTilde n a b = -(hiddRootNeg n a b) ^ (n + 1) := by
  simp [hiddSigmaTilde_def, hb]

/-- Evaluation of `hiddSigmaTilde` in Case 2 ($b \in [-a_0, a_0]$). -/
@[simp]
theorem hiddSigmaTilde_of_mem_Icc {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (hb : b ∈ Set.Icc (-a 0) (a 0)) : hiddSigmaTilde n a b = 0 := by
  simp [hiddSigmaTilde_def, not_lt.mpr hb.2, not_lt.mpr hb.1]

/-- Evaluation of `hiddSigmaTilde` in Case 3 ($b < -a_0$, assuming $0 \le a_0$). -/
@[simp]
theorem hiddSigmaTilde_of_lt {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha₀ : 0 ≤ a 0) (hb : b < -a 0) :
    hiddSigmaTilde n a b = (hiddRootPos n a b) ^ (n + 1) := by
  simp [hiddSigmaTilde_def, not_lt.mpr (by linarith : b ≤ a 0), hb]

/-- Switching selector $\xi_k \in \mathrm{sign}(\widetilde{\sigma}_{0,k+1})$ across the three
switching regimes (Lemma 1, `conference_041818.tex:184-201`). -/
noncomputable def hiddXi (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) : ℝ :=
  if a 0 < b then -1 else if b < -a 0 then 1 else -b / a 0

/-- Definitional unfolding of `hiddXi`. -/
theorem hiddXi_def (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ) :
    hiddXi n a b = if a 0 < b then -1 else if b < -a 0 then 1 else -b / a 0 := by rfl

/-- Evaluation of `hiddXi` in Case 1 ($a_0 < b$). -/
@[simp]
theorem hiddXi_of_gt {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ} (hb : a 0 < b) :
    hiddXi n a b = -1 := by simp [hiddXi_def, hb]

/-- Evaluation of `hiddXi` in Case 2 ($b \in [-a_0, a_0]$). -/
@[simp]
theorem hiddXi_of_mem_Icc {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (hb : b ∈ Set.Icc (-a 0) (a 0)) : hiddXi n a b = -b / a 0 := by
  simp [hiddXi_def, not_lt.mpr hb.2, not_lt.mpr hb.1]

/-- Evaluation of `hiddXi` in Case 3 ($b < -a_0$, assuming $0 \le a_0$). -/
@[simp]
theorem hiddXi_of_lt {n : ℕ} {a : Fin (n + 1) → ℝ} {b : ℝ}
    (ha₀ : 0 ≤ a 0) (hb : b < -a 0) : hiddXi n a b = 1 := by
  simp [hiddXi_def, not_lt.mpr (by linarith : b ≤ a 0), hb]

private theorem rpow_pow_succ_div (r : ℝ) (hr : 0 ≤ r) (n l : ℕ) :
    (r ^ (n + 1)) ^ ((l : ℝ) / ((n : ℝ) + 1)) = r ^ l := by
  rcases hr.eq_or_lt with rfl | hrpos
  · by_cases hl : l = 0
    · subst hl; simp
    · have hexp : ((l : ℝ) / ((n : ℝ) + 1)) ≠ 0 := by positivity
      simp [zero_pow hl, hexp]
  · rw [← Real.rpow_natCast r (n + 1), ← Real.rpow_mul hrpos.le]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hexp : (((n + 1 : ℕ) : ℝ) * ((l : ℝ) / ((n : ℝ) + 1))) = (l : ℝ) := by
      push_cast; field_simp [hn]
    rw [hexp, Real.rpow_natCast]

private theorem rpow_inv_succ_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hexp : 1 / ((n : ℝ) + 1) * ((n + 1 : ℕ) : ℝ) = 1 := by
    push_cast; exact div_mul_cancel₀ 1 hn
  rw [hexp, Real.rpow_one]

private theorem sum_zero_rpow_erase {n : ℕ} (a : Fin (n + 1) → ℝ) (ξ : ℝ) :
    ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
        a l * |(0 : ℝ)| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ = 0 := by
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl0 : 0 < (l : ℕ) :=
    Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr (Finset.ne_of_mem_erase hl))
  have hlpos : (0 : ℝ) < ((l : ℕ) : ℝ) / ((n : ℝ) + 1) := by positivity
  simp [abs_zero, Real.zero_rpow hlpos.ne']

/-- The pair `(hiddSigmaTilde n a b, hiddXi n a b)` satisfies both the implicit zero-th error
equation and the set-valued sign inclusion (Lemma 1, `conference_041818.tex:174-202`). -/
theorem hiddSigmaTilde_hiddXi_satisfies {n : ℕ} {a : Fin (n + 1) → ℝ} (b : ℝ)
    (ha₀ : 0 < a 0) (ha : ∀ l, 0 ≤ a l) :
    (hiddSigmaTilde n a b =
        -b - (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
            a l * |hiddSigmaTilde n a b| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) *
              hiddXi n a b) - a 0 * hiddXi n a b) ∧
      ((hiddSigmaTilde n a b < 0 ∧ hiddXi n a b = -1) ∨
        (hiddSigmaTilde n a b = 0 ∧ hiddXi n a b ∈ Set.Icc (-1) 1) ∨
        (0 < hiddSigmaTilde n a b ∧ hiddXi n a b = 1)) := by
  have ha_tail : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l := fun l _ ↦ ha l
  by_cases hgt : a 0 < b
  · have hrpos : 0 < hiddRootNeg n a b := hiddRootNeg_pos ha_tail hgt
    have hpoly : hiddPolyNeg n a b (hiddRootNeg n a b) = 0 := hiddPolyNeg_hiddRootNeg ha_tail hgt
    have hsum :
        ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
            a l * |-(hiddRootNeg n a b) ^ (n + 1)| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * (-1) =
          -∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * (hiddRootNeg n a b) ^ (l : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [abs_neg, abs_of_nonneg (pow_nonneg hrpos.le _), rpow_pow_succ_div _ hrpos.le n (l : ℕ)]
      ring
    rw [hiddSigmaTilde_of_gt hgt, hiddXi_of_gt hgt]
    refine ⟨?_, Or.inl ⟨neg_lt_zero.mpr (pow_pos hrpos _), rfl⟩⟩
    rw [hsum]; simp only [hiddPolyNeg_apply] at hpoly; linarith
  · by_cases hlt : b < -a 0
    · have hrpos : 0 < hiddRootPos n a b := hiddRootPos_pos ha_tail hlt
      have hpoly : hiddPolyPos n a b (hiddRootPos n a b) = 0 :=
        hiddPolyPos_hiddRootPos ha_tail hlt
      have hsum :
          ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
              a l * |(hiddRootPos n a b) ^ (n + 1)| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * 1 =
            ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * (hiddRootPos n a b) ^ (l : ℕ) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [abs_of_nonneg (pow_nonneg hrpos.le _), rpow_pow_succ_div _ hrpos.le n (l : ℕ), mul_one]
      rw [hiddSigmaTilde_of_lt ha₀.le hlt, hiddXi_of_lt ha₀.le hlt]
      refine ⟨?_, Or.inr (Or.inr ⟨pow_pos hrpos _, rfl⟩)⟩
      rw [hsum]; simp only [hiddPolyPos_apply] at hpoly; linarith
    · have hmem : b ∈ Set.Icc (-a 0) (a 0) := ⟨not_lt.mp hlt, not_lt.mp hgt⟩
      rw [hiddSigmaTilde_of_mem_Icc hmem, hiddXi_of_mem_Icc hmem, sum_zero_rpow_erase]
      refine ⟨by field_simp [ha₀.ne']; ring, Or.inr (Or.inl ⟨rfl,
        (le_div_iff₀ ha₀).mpr (by linarith [hmem.2]),
        (div_le_iff₀ ha₀).mpr (by linarith [hmem.1])⟩)⟩

/-- Any pair `(σTilde, ξ)` satisfying the implicit zero-th error equation and the set-valued sign
inclusion must equal `(hiddSigmaTilde n a b, hiddXi n a b)`
(Lemma 1, `conference_041818.tex:184`). -/
theorem eq_hiddSigmaTilde_hiddXi_of_implicit {n : ℕ} {a : Fin (n + 1) → ℝ} {b σTilde ξ : ℝ}
    (ha₀ : 0 < a 0) (ha : ∀ l, 0 ≤ a l)
    (heq : σTilde = -b - (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
        a l * |σTilde| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ) - a 0 * ξ)
    (hsign : (σTilde < 0 ∧ ξ = -1) ∨ (σTilde = 0 ∧ ξ ∈ Set.Icc (-1) 1) ∨
      (0 < σTilde ∧ ξ = 1)) :
    σTilde = hiddSigmaTilde n a b ∧ ξ = hiddXi n a b := by
  have ha_tail : ∀ l : Fin (n + 1), l ≠ 0 → 0 ≤ a l := fun l _ ↦ ha l
  rcases hsign with ⟨hσ, rfl⟩ | ⟨rfl, hξ⟩ | ⟨hσ, rfl⟩
  · let r : ℝ := (-σTilde) ^ (1 / ((n : ℝ) + 1))
    have hσneg : 0 < -σTilde := neg_pos.mpr hσ
    have hrpos : 0 < r := Real.rpow_pos_of_pos hσneg _
    have hrpow : r ^ (n + 1) = -σTilde := rpow_inv_succ_pow hσneg.le n
    have hsum :
        ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
            a l * |σTilde| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * (-1) =
          -∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * r ^ (l : ℕ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [abs_of_neg hσ, ← hrpow, rpow_pow_succ_div r hrpos.le n (l : ℕ)]; ring
    rw [hsum] at heq
    have hpoly : hiddPolyNeg n a b r = 0 := by rw [hiddPolyNeg_apply, hrpow]; linarith
    have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * r ^ (l : ℕ) :=
      Finset.sum_nonneg fun l hl ↦
        mul_nonneg (ha_tail l (Finset.ne_of_mem_erase hl)) (pow_nonneg hrpos.le _)
    have hgt : a 0 < b := by have := pow_pos hrpos (n + 1); linarith
    rw [hiddSigmaTilde_of_gt hgt, hiddXi_of_gt hgt, hiddRootNeg_eq ha_tail hgt hrpos hpoly, hrpow]
    exact ⟨by linarith, rfl⟩
  · rw [sum_zero_rpow_erase] at heq
    have hξeq : ξ = -b / a 0 := by field_simp [ha₀.ne']; linarith
    have hmem : b ∈ Set.Icc (-a 0) (a 0) :=
      ⟨by nlinarith [hξ.2, ha₀], by nlinarith [hξ.1, ha₀]⟩
    rw [hiddSigmaTilde_of_mem_Icc hmem, hiddXi_of_mem_Icc hmem]
    exact ⟨rfl, hξeq⟩
  · let r : ℝ := σTilde ^ (1 / ((n : ℝ) + 1))
    have hrpos : 0 < r := Real.rpow_pos_of_pos hσ _
    have hrpow : r ^ (n + 1) = σTilde := rpow_inv_succ_pow hσ.le n
    have hsum :
        ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
            a l * |σTilde| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * 1 =
          ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * r ^ (l : ℕ) := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [abs_of_pos hσ, ← hrpow, rpow_pow_succ_div r hrpos.le n (l : ℕ), mul_one]
    rw [hsum] at heq
    have hpoly : hiddPolyPos n a b r = 0 := by rw [hiddPolyPos_apply, hrpow]; linarith
    have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)), a l * r ^ (l : ℕ) :=
      Finset.sum_nonneg fun l hl ↦
        mul_nonneg (ha_tail l (Finset.ne_of_mem_erase hl)) (pow_nonneg hrpos.le _)
    have hlt : b < -a 0 := by have := pow_pos hrpos (n + 1); linarith
    rw [hiddSigmaTilde_of_lt ha₀.le hlt, hiddXi_of_lt ha₀.le hlt,
      hiddRootPos_eq ha_tail hlt hrpos hpoly, hrpow]
    exact ⟨rfl, rfl⟩

/-- Existence and uniqueness of the implicit pair solving the zero-th error equation
(Lemma 1, `conference_041818.tex:174-202`). -/
theorem existsUnique_hidd_implicit_pair {n : ℕ} {a : Fin (n + 1) → ℝ} (b : ℝ)
    (ha₀ : 0 < a 0) (ha : ∀ l, 0 ≤ a l) :
    ∃! p : ℝ × ℝ,
      (p.1 = -b - (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
          a l * |p.1| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * p.2) - a 0 * p.2) ∧
      ((p.1 < 0 ∧ p.2 = -1) ∨ (p.1 = 0 ∧ p.2 ∈ Set.Icc (-1) 1) ∨ (0 < p.1 ∧ p.2 = 1)) := by
  refine ⟨(hiddSigmaTilde n a b, hiddXi n a b), hiddSigmaTilde_hiddXi_satisfies b ha₀ ha, ?_⟩
  rintro ⟨σTilde, ξ⟩ ⟨heq, hsign⟩
  have h := eq_hiddSigmaTilde_hiddXi_of_implicit ha₀ ha heq hsign
  exact Prod.ext h.1 h.2

/-- Equivalence characterizing solutions `(σTilde, ξ)` of the implicit zero-th error equation. -/
theorem hidd_implicit_eq_iff {n : ℕ} {a : Fin (n + 1) → ℝ} {b σTilde ξ : ℝ}
    (ha₀ : 0 < a 0) (ha : ∀ l, 0 ≤ a l) :
    ((σTilde = -b - (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
        a l * |σTilde| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ) - a 0 * ξ) ∧
      ((σTilde < 0 ∧ ξ = -1) ∨ (σTilde = 0 ∧ ξ ∈ Set.Icc (-1) 1) ∨ (0 < σTilde ∧ ξ = 1))) ↔
      σTilde = hiddSigmaTilde n a b ∧ ξ = hiddXi n a b :=
  ⟨fun ⟨heq, hsign⟩ ↦ eq_hiddSigmaTilde_hiddXi_of_implicit ha₀ ha heq hsign,
   fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hiddSigmaTilde_hiddXi_satisfies b ha₀ ha⟩

/-- Exact algebraic link between component `0` of `hiddNextState`
(`conference_041818.tex:141-147`) and the implicit zero-th error equation
(`conference_041818.tex:174-202`). -/
theorem hiddNextState_zero_sub_eq_implicit (n : ℕ) (τ L σ₀ : ℝ) (lam z : Fin (n + 1) → ℝ)
    (σTilde ξ : ℝ) :
    hiddNextState n τ L lam z σTilde ξ 0 - (z 0 - σ₀) =
      -hiddCoeffB n τ σ₀ z -
        (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
          hiddCoeffA n τ L lam l * |σTilde| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ) -
        hiddCoeffA n τ L lam 0 * ξ := by
  rw [hiddNextState_apply, Matrix.mulVec, Matrix.mulVec]
  have hphi :
      (∑ j : Fin (n + 1), hiddPhi n τ 0 j * z j) =
        z 0 + ∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
          (τ ^ (l : ℕ) / ((l : ℕ).factorial : ℝ)) * z l := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    simp [hiddPhi_apply]
  have hpsi :
      (∑ j : Fin (n + 1), hiddBStar n τ 0 j * hiddPsi n L lam σTilde ξ j) =
        -(∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
            hiddCoeffA n τ L lam l * |σTilde| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ) -
          hiddCoeffA n τ L lam 0 * ξ := by
    let e : Fin (n + 1) ≃ Fin (n + 1) := Fin.revPerm
    rw [(Equiv.sum_comp e _).symm,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (n + 1)))]
    have he0 : e 0 = ⟨n, Nat.lt_succ_self n⟩ := by ext; simp [e]
    have h0 :
        hiddBStar n τ 0 (e 0) * hiddPsi n L lam σTilde ξ (e 0) =
          -hiddCoeffA n τ L lam 0 * ξ := by
      rw [he0, hiddBStar_apply, hiddPsi_apply, hiddCoeffA_zero]
      have hidx : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := by ext; simp
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      have hexp1 : (((n : ℝ) + 1) / ((n : ℝ) + 1)) = 1 := div_self hn
      rw [hidx]
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.sub_self, Nat.cast_zero,
        zero_div, Real.rpow_zero, mul_one]
      rw [hexp1, Real.rpow_one]
      ring
    have htail :
        (∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
            hiddBStar n τ 0 (e l) * hiddPsi n L lam σTilde ξ (e l)) =
          -(∑ l ∈ Finset.univ.erase (0 : Fin (n + 1)),
            hiddCoeffA n τ L lam l * |σTilde| ^ (((l : ℕ) : ℝ) / ((n : ℝ) + 1)) * ξ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hev : (e l : ℕ) = n - (l : ℕ) := by simp [e, Fin.val_rev]
      have hrev2 : n - (e l : ℕ) = (l : ℕ) := by omega
      have hidx : (⟨n - (e l : ℕ), by omega⟩ : Fin (n + 1)) = l := by ext; simp [hrev2]
      rw [hiddBStar_apply, hiddPsi_apply, hidx, hiddCoeffA_apply, hev]
      have hsub2 : n - (n - (l : ℕ)) = (l : ℕ) := by omega
      have hcast : (((n - (l : ℕ) : ℕ) : ℝ) + 1) = ((n - (l : ℕ) + 1 : ℕ) : ℝ) := by
        push_cast; rfl
      simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, Nat.sub_zero, hsub2, hcast]
      ring
    rw [h0, htail]; ring
  simp only [dotProduct] at hphi hpsi ⊢
  rw [hphi, hpsi, hiddCoeffB_apply]
  ring

/-- Grounded HIDD-parameter Lemma 1 (`conference_041818.tex:174-202`): given strictly positive
sampling step `τ`, Lipschitz constant `L`, and gains `lam`, there exists a unique implicit pair
`(σTilde, ξ)` solving the zero-th component update of `hiddNextState`
(`conference_041818.tex:141-147`) with the set-valued sign inclusion. -/
theorem existsUnique_hidd_implicit_pair_of_params {n : ℕ} {τ L : ℝ} (σ₀ : ℝ)
    {lam z : Fin (n + 1) → ℝ} (hτ : 0 < τ) (hL : 0 < L) (hlam : ∀ l, 0 < lam l) :
    ∃! p : ℝ × ℝ,
      p.1 = hiddNextState n τ L lam z p.1 p.2 0 - (z 0 - σ₀) ∧
      ((p.1 < 0 ∧ p.2 = -1) ∨ (p.1 = 0 ∧ p.2 ∈ Set.Icc (-1) 1) ∨ (0 < p.1 ∧ p.2 = 1)) := by
  have ha₀ : 0 < hiddCoeffA n τ L lam 0 := hiddCoeffA_pos hτ hL hlam 0
  have ha : ∀ l, 0 ≤ hiddCoeffA n τ L lam l := fun l ↦ (hiddCoeffA_pos hτ hL hlam l).le
  simpa only [hiddNextState_zero_sub_eq_implicit] using
    existsUnique_hidd_implicit_pair (hiddCoeffB n τ σ₀ z) ha₀ ha

/-- The Lemma 1 selector pair `(hiddSigmaTilde, hiddXi)` evaluated directly at `hiddCoeffA` and
`hiddCoeffB` satisfies the zero-th error equation of `hiddNextState` and the sign inclusion. -/
theorem hiddNextState_zero_sub_eq_hiddSigmaTilde {n : ℕ} {τ L : ℝ} (σ₀ : ℝ)
    {lam z : Fin (n + 1) → ℝ} (hτ : 0 < τ) (hL : 0 < L) (hlam : ∀ l, 0 < lam l) :
    let a := hiddCoeffA n τ L lam
    let b := hiddCoeffB n τ σ₀ z
    let σTilde := hiddSigmaTilde n a b
    let ξ := hiddXi n a b
    hiddNextState n τ L lam z σTilde ξ 0 - (z 0 - σ₀) = σTilde ∧
      ((σTilde < 0 ∧ ξ = -1) ∨ (σTilde = 0 ∧ ξ ∈ Set.Icc (-1) 1) ∨
        (0 < σTilde ∧ ξ = 1)) := by
  intro a b σTilde ξ
  have ha₀ : 0 < a 0 := hiddCoeffA_pos hτ hL hlam 0
  have ha : ∀ l, 0 ≤ a l := fun l ↦ (hiddCoeffA_pos hτ hL hlam l).le
  have hsat := hiddSigmaTilde_hiddXi_satisfies b ha₀ ha
  refine ⟨?_, hsat.2⟩
  rw [hiddNextState_zero_sub_eq_implicit]
  exact hsat.1.symm

end SwitchingPair

end Papers.arxiv_2105_00126

end
