module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Pandolfi, Kerstin Weinberg, Michael
   Ortiz, "A comparative accuracy and convergence study of eigenerosion and phase-field models
   of fracture", arXiv:2101.12520, https://arxiv.org/abs/2101.12520, DOI:
   https://doi.org/10.1016/j.cma.2021.114078. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BilinearQ1.Galerkin

import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Unconstrained Neumann 1D/2D $Q_1$ Basis and Cell Interpolation

Shared conforming unconstrained $P_1$/$Q_1$ cell-local basis functions, partial derivatives,
partition-of-unity properties, and edge evaluation identities on an `m × m` square grid
`[x₀, x₀ + m * h]^2` (`Fin (m + 1) × Fin (m + 1)` nodes) for Sections 4.1--4.2 of
`arXiv:2101.12520v1` under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12520

open Matrix Set

private lemma hasDerivAt_of_rem {f r : ℝ → ℝ} {x f' : ℝ}
    (hrem : ∀ t, f t - f x - (t - x) * f' = (t - x) * r t)
    (hr : Continuous r) (hrx : r x = 0) : HasDerivAt f f' x := by
  rw [hasDerivAt_iff_tendsto]
  have heq : ∀ t, ‖t - x‖⁻¹ * ‖f t - f x - (t - x) • f'‖ = |r t| := fun t ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hrem t, abs_mul]
    by_cases htx : t = x
    · simp [htx, hrx]
    · have ha : |t - x| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr htx)
      field_simp [ha]
  simp_rw [heq]
  exact (hr.abs.continuousAt (x := x)).tendsto.trans (by simp [hrx])

private lemma hasDerivAt_affine (c d x : ℝ) : HasDerivAt (fun t ↦ c * t + d) c x :=
  hasDerivAt_of_rem (r := fun _ ↦ 0) (fun _ ↦ by ring) continuous_const rfl

/-- Real symmetric matrices are Hermitian. -/
theorem isHerm_of_symm {α : Type*} {A : Matrix α α ℝ} (h : A.IsSymm) : A.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact h.eq

/-! ### 1. Cell-Local Unconstrained 1D $P_1$ Hats and Derivatives -/

section NeumannP1Basis

/-- Cell-local 1D $P_1$ hat function on cell `k : Fin m` for unconstrained node `i : Fin (m+1)`. -/
def cellHat1DNeumann {m : ℕ} (k : Fin m) (i : Fin (m + 1)) (x₀ h x : ℝ) : ℝ :=
  if i.1 = k.1 then (Matrix.gridNode1D x₀ h (k.1 + 1) - x) / h
  else if i.1 = k.1 + 1 then (x - Matrix.gridNode1D x₀ h k.1) / h else 0

/-- Definitional unfolding of `cellHat1DNeumann`. -/
theorem cellHat1DNeumann_def {m : ℕ} (k : Fin m) (i : Fin (m + 1)) (x₀ h x : ℝ) :
    cellHat1DNeumann k i x₀ h x =
      if i.1 = k.1 then (Matrix.gridNode1D x₀ h (k.1 + 1) - x) / h
      else if i.1 = k.1 + 1 then (x - Matrix.gridNode1D x₀ h k.1) / h else 0 := by rfl

/-- Constant cell-local derivative of `cellHat1DNeumann k i x₀ h` on cell `k : Fin m`. -/
def cellHatDeriv1DNeumann {m : ℕ} (k : Fin m) (i : Fin (m + 1)) (h : ℝ) : ℝ :=
  if i.1 = k.1 then -h⁻¹ else if i.1 = k.1 + 1 then h⁻¹ else 0

/-- Definitional unfolding of `cellHatDeriv1DNeumann`. -/
theorem cellHatDeriv1DNeumann_def {m : ℕ} (k : Fin m) (i : Fin (m + 1)) (h : ℝ) :
    cellHatDeriv1DNeumann k i h =
      if i.1 = k.1 then -h⁻¹ else if i.1 = k.1 + 1 then h⁻¹ else 0 := by rfl

/-- Linear-combination form of `cellHat1DNeumann` on endpoints `k.castSucc` and `k.succ`. -/
theorem cellHat1DNeumann_eq_comb {m : ℕ} (k : Fin m) (i : Fin (m + 1)) (x₀ h x : ℝ) :
    cellHat1DNeumann k i x₀ h x =
      (if i = k.castSucc then (1 : ℝ) else 0) * ((Matrix.gridNode1D x₀ h (k.1 + 1) - x) / h) +
      (if i = k.succ then 1 else 0) * ((x - Matrix.gridNode1D x₀ h k.1) / h) := by
  rw [cellHat1DNeumann_def]
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
  by_cases h1 : i = k.castSucc
  · simp [h1, hne]
  · by_cases h2 : i = k.succ
    · simp [h2, hne.symm]
    · simp [h1, h2, show i.1 ≠ k.1 from (h1 <| Fin.ext ·),
        show i.1 ≠ k.1 + 1 from (h2 <| Fin.ext ·)]

/-- Left cell endpoint evaluation of `cellHat1DNeumann`: equals `1` at `i = k.castSucc` and `0`
otherwise when `h ≠ 0`. -/
@[simp]
theorem cellHat1DNeumann_left {m : ℕ} (k : Fin m) (i : Fin (m + 1)) (x₀ : ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    cellHat1DNeumann k i x₀ h (Matrix.gridNode1D x₀ h k.1) =
      if i = k.castSucc then 1 else 0 := by
  rw [cellHat1DNeumann_eq_comb, Matrix.gridNode1D_succ]
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
  by_cases h1 : i = k.castSucc
  · simp [h1, hne, hh]
  · by_cases h2 : i = k.succ <;> simp [h1, h2, hne.symm]

/-- Right cell endpoint evaluation of `cellHat1DNeumann`: equals `1` at `i = k.succ` and `0`
otherwise when `h ≠ 0`. -/
@[simp]
theorem cellHat1DNeumann_right {m : ℕ} (k : Fin m) (i : Fin (m + 1)) (x₀ : ℝ) {h : ℝ}
    (hh : h ≠ 0) :
    cellHat1DNeumann k i x₀ h (Matrix.gridNode1D x₀ h (k.1 + 1)) =
      if i = k.succ then 1 else 0 := by
  rw [cellHat1DNeumann_eq_comb, Matrix.gridNode1D_succ]
  have hne : k.succ ≠ k.castSucc := (Fin.castSucc_lt_succ).ne.symm
  by_cases h2 : i = k.succ
  · simp [h2, hne, hh]
  · by_cases h1 : i = k.castSucc <;> simp [h1, h2, hne.symm]

/-- Exact global derivative of `cellHat1DNeumann k i x₀ h` at every `x : ℝ`. -/
theorem hasDerivAt_cellHat1DNeumann {m : ℕ} (k : Fin m) (i : Fin (m + 1)) (x₀ h x : ℝ) :
    HasDerivAt (cellHat1DNeumann k i x₀ h) (cellHatDeriv1DNeumann k i h) x := by
  rw [cellHatDeriv1DNeumann_def]
  split_ifs with h1 h2
  · rw [show cellHat1DNeumann k i x₀ h =
        fun t ↦ -h⁻¹ * t + Matrix.gridNode1D x₀ h (k.1 + 1) * h⁻¹ from
      funext fun t ↦ by simp only [cellHat1DNeumann_def, h1, ite_true]; ring]
    exact hasDerivAt_affine (-h⁻¹) (Matrix.gridNode1D x₀ h (k.1 + 1) * h⁻¹) x
  · rw [show cellHat1DNeumann k i x₀ h =
        fun t ↦ h⁻¹ * t + -(Matrix.gridNode1D x₀ h k.1 * h⁻¹) from
      funext fun t ↦ by simp [cellHat1DNeumann_def, h2]; ring]
    exact hasDerivAt_affine h⁻¹ (-(Matrix.gridNode1D x₀ h k.1 * h⁻¹)) x
  · rw [show cellHat1DNeumann k i x₀ h = fun _ ↦ 0 from
      funext fun t ↦ by simp [cellHat1DNeumann_def, h1, h2]]
    exact hasDerivAt_const x 0

/-- Continuity of `cellHat1DNeumann k i x₀ h` on `ℝ`. -/
theorem continuous_cellHat1DNeumann {m : ℕ} (k : Fin m) (i : Fin (m + 1)) (x₀ h : ℝ) :
    Continuous (cellHat1DNeumann k i x₀ h) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cellHat1DNeumann k i x₀ h x).continuousAt

/-- Partition of unity on every cell `k : Fin m`: when `h ≠ 0`, nodal hats sum to `1`. -/
theorem sum_cellHat1DNeumann_eq_one {m : ℕ} (k : Fin m) (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) (x : ℝ) :
    ∑ i : Fin (m + 1), cellHat1DNeumann k i x₀ h x = 1 := by
  simp_rw [cellHat1DNeumann_eq_comb, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, one_mul, Matrix.gridNode1D_succ]
  field_simp [hh]; ring

/-- Nodal derivatives on each cell `k : Fin m` sum to zero. -/
theorem sum_cellHatDeriv1DNeumann_eq_zero {m : ℕ} (k : Fin m) (h : ℝ) :
    ∑ i : Fin (m + 1), cellHatDeriv1DNeumann k i h = 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ ({k.castSucc, k.succ} : Finset _))]
  · rw [Finset.sum_pair (Fin.castSucc_lt_succ).ne]
    simp [cellHatDeriv1DNeumann_def]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [cellHatDeriv1DNeumann_def, show i.1 ≠ k.1 from (hi.1 <| Fin.ext ·),
      show i.1 ≠ k.1 + 1 from (hi.2 <| Fin.ext ·)]

end NeumannP1Basis

/-! ### 2. Scalar 2D $Q_1$ Cell Interpolation and Partial Derivatives -/

section NeumannQ1Cell

/-- Conforming $Q_1$ cell interpolation of `v` on cell `(k, l) : Fin m × Fin m`. -/
def q1NeumannCellEval {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ h x y : ℝ) : ℝ :=
  ∑ p, v p * (cellHat1DNeumann k p.1 x₀ h x * cellHat1DNeumann l p.2 x₀ h y)

/-- Definitional unfolding of `q1NeumannCellEval`. -/
theorem q1NeumannCellEval_def {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ h x y : ℝ) :
    q1NeumannCellEval k l v x₀ h x y =
      ∑ p, v p * (cellHat1DNeumann k p.1 x₀ h x * cellHat1DNeumann l p.2 x₀ h y) := by rfl

/-- Constant-in-`x` partial $x$-derivative of the $Q_1$ cell interpolant of `v`. -/
def q1NeumannCellDx {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ h y : ℝ) : ℝ :=
  ∑ p, v p * (cellHatDeriv1DNeumann k p.1 h * cellHat1DNeumann l p.2 x₀ h y)

/-- Definitional unfolding of `q1NeumannCellDx`. -/
theorem q1NeumannCellDx_def {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ h y : ℝ) :
    q1NeumannCellDx k l v x₀ h y =
      ∑ p, v p * (cellHatDeriv1DNeumann k p.1 h * cellHat1DNeumann l p.2 x₀ h y) := by rfl

/-- Constant-in-`y` partial $y$-derivative of the $Q_1$ cell interpolant of `v`. -/
def q1NeumannCellDy {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ h x : ℝ) : ℝ :=
  ∑ p, v p * (cellHat1DNeumann k p.1 x₀ h x * cellHatDeriv1DNeumann l p.2 h)

/-- Definitional unfolding of `q1NeumannCellDy`. -/
theorem q1NeumannCellDy_def {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ h x : ℝ) :
    q1NeumannCellDy k l v x₀ h x =
      ∑ p, v p * (cellHat1DNeumann k p.1 x₀ h x * cellHatDeriv1DNeumann l p.2 h) := by rfl

private lemma cellHatDeriv1DNeumann_mul_sum {m : ℕ} (k : Fin m) (h : ℝ) (f : Fin (m + 1) → ℝ) :
    ∑ i : Fin (m + 1), f i * cellHatDeriv1DNeumann k i h =
      (f k.succ - f k.castSucc) / h := by
  have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ).ne
  rw [← Finset.sum_subset (Finset.subset_univ ({k.castSucc, k.succ} : Finset _))]
  · rw [Finset.sum_pair hne]
    simp [cellHatDeriv1DNeumann_def, div_eq_mul_inv]; ring
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp [cellHatDeriv1DNeumann_def, show i.1 ≠ k.1 from (hi.1 <| Fin.ext ·),
      show i.1 ≠ k.1 + 1 from (hi.2 <| Fin.ext ·)]

/-- Evaluation of `q1NeumannCellDx` along the bottom cell edge `y = gridNode1D x₀ h l.1`. -/
theorem q1NeumannCellDx_left {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    q1NeumannCellDx k l v x₀ h (Matrix.gridNode1D x₀ h l.1) =
      (v (k.succ, l.castSucc) - v (k.castSucc, l.castSucc)) / h := by
  rw [q1NeumannCellDx_def, Fintype.sum_prod_type]
  simp_rw [cellHat1DNeumann_left l _ x₀ hh, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact cellHatDeriv1DNeumann_mul_sum k h (fun i ↦ v (i, l.castSucc))

/-- Evaluation of `q1NeumannCellDx` along the top cell edge `y = gridNode1D x₀ h (l.1 + 1)`. -/
theorem q1NeumannCellDx_right {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    q1NeumannCellDx k l v x₀ h (Matrix.gridNode1D x₀ h (l.1 + 1)) =
      (v (k.succ, l.succ) - v (k.castSucc, l.succ)) / h := by
  rw [q1NeumannCellDx_def, Fintype.sum_prod_type]
  simp_rw [cellHat1DNeumann_right l _ x₀ hh, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact cellHatDeriv1DNeumann_mul_sum k h (fun i ↦ v (i, l.succ))

/-- Evaluation of `q1NeumannCellDy` along the left cell edge `x = gridNode1D x₀ h k.1`. -/
theorem q1NeumannCellDy_left {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    q1NeumannCellDy k l v x₀ h (Matrix.gridNode1D x₀ h k.1) =
      (v (k.castSucc, l.succ) - v (k.castSucc, l.castSucc)) / h := by
  rw [q1NeumannCellDy_def, Fintype.sum_prod_type]
  simp_rw [cellHat1DNeumann_left k _ x₀ hh, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single_of_mem k.castSucc (Finset.mem_univ _)]
  · simp only [↓reduceIte]
    exact cellHatDeriv1DNeumann_mul_sum l h (fun j ↦ v (k.castSucc, j))
  · intro i _ hi; simp [hi]

/-- Evaluation of `q1NeumannCellDy` along the right cell edge `x = gridNode1D x₀ h (k.1 + 1)`. -/
theorem q1NeumannCellDy_right {m : ℕ} (k l : Fin m) (v : Fin (m + 1) × Fin (m + 1) → ℝ)
    (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    q1NeumannCellDy k l v x₀ h (Matrix.gridNode1D x₀ h (k.1 + 1)) =
      (v (k.succ, l.succ) - v (k.succ, l.castSucc)) / h := by
  rw [q1NeumannCellDy_def, Fintype.sum_prod_type]
  simp_rw [cellHat1DNeumann_right k _ x₀ hh, ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single_of_mem k.succ (Finset.mem_univ _)]
  · simp only [↓reduceIte]
    exact cellHatDeriv1DNeumann_mul_sum l h (fun j ↦ v (k.succ, j))
  · intro i _ hi; simp [hi]

end NeumannQ1Cell

end Papers.arxiv_2101_12520
