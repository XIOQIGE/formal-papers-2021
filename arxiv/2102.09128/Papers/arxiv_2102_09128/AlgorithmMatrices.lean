module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2102_09128.ExistenceUniqueness

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

import all Papers.arxiv_2102_09128.ExistenceUniqueness

/-!
# Section 4 Quartic Spline Parameterization and Canonical Matrices

This module formalizes under standard Lean axioms the quartic (`k = 2`) piecewise-polynomial
coefficient parameterization and canonical banded/tridiagonal matrices of Section 4
(`\eqref{fstar}`–`\eqref{b1}`, lines 616–731) of Cheng, Zhang, and Zhong (`arXiv:2102.09128v1`):

1. **Quartic spline parameterization**: `consVec`, `extSeq`, `quarticToSplineCoeffs`, and
   `quarticFullEquiv` embed `(a, b, c, d, e)` (with `a₀ = y₀` and `c₀ = 0`) into normalized
   Taylor coefficients `SplineCoeffs M 2`, with explicit formulas for cell values, derivatives,
   and cell averages.
2. **Canonical Section 4 matrices and boundary vectors**: `algMatA1`, `algMatB1`, `algMatT`,
   `algMatP`, `algMatQ`, `algMatR`, `embedZeroTop`, `algVecV1`, and `algVecV2`, together with
   row-by-row action identities.
3. **Negative definiteness and invertibility of `A₁`**: the discrete Dirichlet energy identity
   `algMatA1_neg_def` proving `-(x ⬝ᵥ algMatA1 M *ᵥ x) > 0` for nonzero `x`, yielding
   `isUnit_det_algMatA1` and `isUnit_algMatA1`.

## Main declarations

* `Papers.«arxiv-2102.09128».consVec`, `Papers.«arxiv-2102.09128».extSeq`,
  `Papers.«arxiv-2102.09128».quarticToSplineCoeffs`,
  `Papers.«arxiv-2102.09128».quarticFullEquiv`,
  `Papers.«arxiv-2102.09128».quarticToSplineCoeffs_injective`,
  `Papers.«arxiv-2102.09128».exists_quarticToSplineCoeffs_of_bc`,
  `Papers.«arxiv-2102.09128».splineCellPoly_quarticToSplineCoeffs`,
  `Papers.«arxiv-2102.09128».splineCellAvg_quarticToSplineCoeffs`
* `Papers.«arxiv-2102.09128».algMatA1`, `Papers.«arxiv-2102.09128».algMatB1`,
  `Papers.«arxiv-2102.09128».algMatT`, `Papers.«arxiv-2102.09128».algMatP`,
  `Papers.«arxiv-2102.09128».algMatQ`, `Papers.«arxiv-2102.09128».algMatR`,
  `Papers.«arxiv-2102.09128».embedZeroTop`, `Papers.«arxiv-2102.09128».algVecV1`,
  `Papers.«arxiv-2102.09128».algVecV2`
* `Papers.«arxiv-2102.09128».algMatA1_neg_def`,
  `Papers.«arxiv-2102.09128».algMatA1_dotProduct_neg`,
  `Papers.«arxiv-2102.09128».algMatA1_mulVec_injective`,
  `Papers.«arxiv-2102.09128».isUnit_det_algMatA1`,
  `Papers.«arxiv-2102.09128».isUnit_algMatA1`

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 4, `\eqref{fstar}`–`\eqref{b1}` (lines 616–731): `quarticToSplineCoeffs`,
    `algMatA1`, `algMatB1`, `algMatT`, `algMatP`, `algMatQ`, `algMatR`, `algVecV1`, `algVecV2`,
    and invertibility of `A₁`.

## Formalization notes

None in the matrix definitions themselves; note that `\eqref{b1}` (line 718) reuses the symbol
`R` for the `M × (M - 1)` difference matrix `T` already defined in `\eqref{d}` (line 656).
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Matrix Polynomial Topology

namespace Papers.arxiv_2102_09128

/-- Prepends scalar `x₀` to `v : Fin (M - 1) → ℝ` to form a vector in `Fin M → ℝ`. -/
@[expose] def consVec (M : ℕ) (x₀ : ℝ) (v : Fin (M - 1) → ℝ) : Fin M → ℝ :=
  fun r ↦ if h : r.val = 0 then x₀ else v ⟨r.val - 1, by omega⟩

theorem consVec_def (M : ℕ) (x₀ : ℝ) (v : Fin (M - 1) → ℝ) (r : Fin M) :
    consVec M x₀ v r = if h : r.val = 0 then x₀ else v ⟨r.val - 1, by omega⟩ := rfl

@[simp, grind =]
theorem consVec_zero {M : ℕ} (hM : 1 ≤ M) (x₀ : ℝ) (v : Fin (M - 1) → ℝ) :
    consVec M x₀ v ⟨0, hM⟩ = x₀ := by simp [consVec]

@[simp, grind =]
theorem consVec_succ {M : ℕ} (x₀ : ℝ) (v : Fin (M - 1) → ℝ) (r : Fin (M - 1)) :
    consVec M x₀ v ⟨r.val + 1, by omega⟩ = v r := by
  simp [consVec]

theorem consVec_add (M : ℕ) (x₀ y₀ : ℝ) (v w : Fin (M - 1) → ℝ) :
    consVec M x₀ v + consVec M y₀ w = consVec M (x₀ + y₀) (v + w) := by
  ext r; by_cases h : r.val = 0 <;> simp [consVec, h]

theorem consVec_sub (M : ℕ) (x₀ y₀ : ℝ) (v w : Fin (M - 1) → ℝ) :
    consVec M x₀ v - consVec M y₀ w = consVec M (x₀ - y₀) (v - w) := by
  ext r; by_cases h : r.val = 0 <;> simp [consVec, h]

theorem consVec_smul (M : ℕ) (a x₀ : ℝ) (v : Fin (M - 1) → ℝ) :
    a • consVec M x₀ v = consVec M (a * x₀) (a • v) := by
  ext r; by_cases h : r.val = 0 <;> simp [consVec, h]

/-- Boundary-extended sequence `vExt : ℕ → ℝ` with `vExt 0 = v₀`, `vExt (r + 1) = v r` for
`r < M - 1`, and `vExt i = vM` for `i ≥ M`. -/
@[expose] def extSeq (M : ℕ) (v₀ vM : ℝ) (v : Fin (M - 1) → ℝ) (i : ℕ) : ℝ :=
  if hi0 : i = 0 then v₀ else if hi : i < M then v ⟨i - 1, by omega⟩ else vM

theorem extSeq_zero (M : ℕ) (v₀ vM : ℝ) (v : Fin (M - 1) → ℝ) :
    extSeq M v₀ vM v 0 = v₀ := by
  unfold extSeq; split_ifs with h1 <;> [rfl; exact absurd rfl h1; exact absurd rfl h1]

theorem extSeq_pos_lt {M : ℕ} (v₀ vM : ℝ) (v : Fin (M - 1) → ℝ) {i : ℕ}
    (hi0 : i ≠ 0) (hi : i < M) :
    extSeq M v₀ vM v i = v ⟨i - 1, by omega⟩ := by
  unfold extSeq; split_ifs with h1
  · exact absurd h1 hi0
  · rfl

theorem extSeq_ge {M : ℕ} (v₀ vM : ℝ) (v : Fin (M - 1) → ℝ) {i : ℕ}
    (hi0 : i ≠ 0) (hi : M ≤ i) :
    extSeq M v₀ vM v i = vM := by
  unfold extSeq; split_ifs with h1 h2
  · exact absurd h1 hi0
  · exact absurd h2 (by omega)
  · rfl

theorem extSeq_succ_lt (M : ℕ) (v₀ vM : ℝ) (v : Fin (M - 1) → ℝ) (r : Fin (M - 1)) :
    extSeq M v₀ vM v (r.val + 1) = v r := by
  rw [extSeq_pos_lt v₀ vM v (Nat.succ_ne_zero r.val) (by omega)]
  rfl

theorem extSeq_self {M : ℕ} (hM : 1 ≤ M) (v₀ vM : ℝ) (v : Fin (M - 1) → ℝ) :
    extSeq M v₀ vM v M = vM :=
  extSeq_ge v₀ vM v (by omega) le_rfl

theorem extSeq_eq_consVec (M : ℕ) (v₀ vM : ℝ) (v : Fin (M - 1) → ℝ) (i : Fin M) :
    extSeq M v₀ vM v i.val = consVec M v₀ v i := by
  by_cases hi : i.val = 0
  · rw [hi, extSeq_zero]; simp [consVec, hi]
  · rw [extSeq_pos_lt v₀ vM v hi i.isLt]; simp [consVec, hi]

/-- Parameterization of `C^2`/Dirichlet-normalized quartic (`k = 2`) spline coefficients
`(a, b, c, d, e)` with `a₀ = y₀` and `c₀ = 0` inside `SplineCoeffs M 2`. -/
@[expose] def quarticToSplineCoeffs (M : ℕ) (y₀ : ℝ) (a : Fin (M - 1) → ℝ)
    (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ) : SplineCoeffs M 2 :=
  fun i r ↦
    match r with
    | ⟨0, _⟩ => consVec M y₀ a i
    | ⟨1, _⟩ => b i
    | ⟨2, _⟩ => 2 * consVec M 0 c i
    | ⟨3, _⟩ => 6 * d i
    | ⟨4, _⟩ => 24 * e i

theorem quarticToSplineCoeffs_def (M : ℕ) (y₀ : ℝ) (a : Fin (M - 1) → ℝ)
    (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ) (i : Fin M) (r : Fin 5) :
    quarticToSplineCoeffs M y₀ a b c d e i r =
      match r with
      | ⟨0, _⟩ => consVec M y₀ a i
      | ⟨1, _⟩ => b i
      | ⟨2, _⟩ => 2 * consVec M 0 c i
      | ⟨3, _⟩ => 6 * d i
      | ⟨4, _⟩ => 24 * e i := rfl

/-- Linear equivalence between full cellwise quartic coefficient tuples `(a, b, c, d, e)` and
normalized Taylor spline coefficients `SplineCoeffs M 2`. -/
def quarticFullEquiv (M : ℕ) :
    ((Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ) × (Fin M → ℝ)) ≃ₗ[ℝ]
      SplineCoeffs M 2 where
  toFun p i r :=
    match r with
    | ⟨0, _⟩ => p.1 i
    | ⟨1, _⟩ => p.2.1 i
    | ⟨2, _⟩ => 2 * p.2.2.1 i
    | ⟨3, _⟩ => 6 * p.2.2.2.1 i
    | ⟨4, _⟩ => 24 * p.2.2.2.2 i
  invFun coeff :=
    (fun i ↦ coeff i ⟨0, by decide⟩,
     fun i ↦ coeff i ⟨1, by decide⟩,
     fun i ↦ coeff i ⟨2, by decide⟩ / 2,
     fun i ↦ coeff i ⟨3, by decide⟩ / 6,
     fun i ↦ coeff i ⟨4, by decide⟩ / 24)
  map_add' p₁ p₂ := by
    ext i r
    fin_cases r <;> dsimp <;> ring
  map_smul' s p := by
    ext i r
    fin_cases r <;> dsimp <;> ring
  left_inv p := by
    rcases p with ⟨a, b, c, d, e⟩
    ext i <;> simp
  right_inv coeff := by
    ext i r
    fin_cases r <;> dsimp <;> ring

theorem quarticToSplineCoeffs_eq_quarticFullEquiv (M : ℕ) (y₀ : ℝ) (a : Fin (M - 1) → ℝ)
    (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ) :
    quarticToSplineCoeffs M y₀ a b c d e =
      quarticFullEquiv M (consVec M y₀ a, b, consVec M 0 c, d, e) := by
  ext i r
  fin_cases r <;> rfl

theorem quarticToSplineCoeffs_injective {M : ℕ} {y₀ : ℝ}
    {a₁ a₂ : Fin (M - 1) → ℝ} {b₁ b₂ : Fin M → ℝ} {c₁ c₂ : Fin (M - 1) → ℝ}
    {d₁ d₂ e₁ e₂ : Fin M → ℝ}
    (h : quarticToSplineCoeffs M y₀ a₁ b₁ c₁ d₁ e₁ =
      quarticToSplineCoeffs M y₀ a₂ b₂ c₂ d₂ e₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ := by
  refine ⟨funext fun r ↦ ?_, funext fun i ↦ ?_, funext fun r ↦ ?_,
      funext fun i ↦ ?_, funext fun i ↦ ?_⟩
  · have hr := congrFun (congrFun h ⟨r.val + 1, by omega⟩) ⟨0, by decide⟩
    simpa [quarticToSplineCoeffs] using hr
  · exact congrFun (congrFun h i) ⟨1, by decide⟩
  · have hr := congrFun (congrFun h ⟨r.val + 1, by omega⟩) ⟨2, by decide⟩
    simp only [quarticToSplineCoeffs, consVec_succ] at hr
    linarith
  · have hi := congrFun (congrFun h i) ⟨3, by decide⟩
    simp only [quarticToSplineCoeffs] at hi
    linarith
  · have hi := congrFun (congrFun h i) ⟨4, by decide⟩
    simp only [quarticToSplineCoeffs] at hi
    linarith

theorem exists_quarticToSplineCoeffs_of_bc {M : ℕ} (hM : 1 ≤ M) (y₀ : ℝ)
    (coeff : SplineCoeffs M 2) (h0 : coeff ⟨0, hM⟩ ⟨0, by decide⟩ = y₀)
    (h2 : coeff ⟨0, hM⟩ ⟨2, by decide⟩ = 0) :
    ∃ (a : Fin (M - 1) → ℝ) (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ),
      coeff = quarticToSplineCoeffs M y₀ a b c d e := by
  refine ⟨fun r ↦ coeff ⟨r.val + 1, by omega⟩ ⟨0, by decide⟩,
    fun i ↦ coeff i ⟨1, by decide⟩,
    fun r ↦ coeff ⟨r.val + 1, by omega⟩ ⟨2, by decide⟩ / 2,
    fun i ↦ coeff i ⟨3, by decide⟩ / 6,
    fun i ↦ coeff i ⟨4, by decide⟩ / 24, ?_⟩
  ext i r
  fin_cases r
  · by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hM⟩ := Fin.ext hi
      rw [hi0]; dsimp [quarticToSplineCoeffs]; rw [consVec_zero]; exact h0
    · dsimp [quarticToSplineCoeffs]
      let r₀ : Fin (M - 1) := ⟨i.val - 1, by omega⟩
      have hidx : i = ⟨r₀.val + 1, by omega⟩ := Fin.ext (by simp [r₀]; omega)
      conv_rhs => rw [hidx, consVec_succ]
      rw [← hidx]
  · rfl
  · by_cases hi : i.val = 0
    · have hi0 : i = ⟨0, hM⟩ := Fin.ext hi
      rw [hi0]; dsimp [quarticToSplineCoeffs]; rw [consVec_zero, mul_zero]; exact h2
    · dsimp [quarticToSplineCoeffs]
      let r₀ : Fin (M - 1) := ⟨i.val - 1, by omega⟩
      have hidx : i = ⟨r₀.val + 1, by omega⟩ := Fin.ext (by simp [r₀]; omega)
      conv_rhs => rw [hidx, consVec_succ]
      rw [← hidx]
      ring
  · dsimp [quarticToSplineCoeffs]; ring
  · dsimp [quarticToSplineCoeffs]; ring

theorem splineCellPoly_quarticToSplineCoeffs (M : ℕ) (y₀ : ℝ) (a : Fin (M - 1) → ℝ)
    (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ) (i : Fin M) (x : ℝ) :
    splineCellPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) i x =
      consVec M y₀ a i + b i * (x - coarseGrid M i.val) +
        consVec M 0 c i * (x - coarseGrid M i.val) ^ 2 +
        d i * (x - coarseGrid M i.val) ^ 3 + e i * (x - coarseGrid M i.val) ^ 4 := by
  change (∑ r : Fin 5, quarticToSplineCoeffs M y₀ a b c d e i r *
      (x - coarseGrid M i.val) ^ r.val / (r.val.factorial : ℝ)) = _
  rw [Fin.sum_univ_five]
  simp [quarticToSplineCoeffs, Nat.factorial]
  ring

theorem splineCellAvg_quarticToSplineCoeffs (M : ℕ) (y₀ : ℝ) (a : Fin (M - 1) → ℝ)
    (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ) (i : Fin M) :
    splineCellAvg M 2 (quarticToSplineCoeffs M y₀ a b c d e) i =
      consVec M y₀ a i + (coarseMesh M / 2) * b i +
        (coarseMesh M ^ 2 / 3) * consVec M 0 c i +
        (coarseMesh M ^ 3 / 4) * d i + (coarseMesh M ^ 4 / 5) * e i := by
  change (∑ r : Fin 5, quarticToSplineCoeffs M y₀ a b c d e i r *
      (coarseMesh M) ^ r.val / ((r.val + 1).factorial : ℝ)) = _
  rw [Fin.sum_univ_five]
  simp [quarticToSplineCoeffs, Nat.factorial]
  ring

theorem splineCellDerivPoly_quartic_left (M : ℕ) (y₀ : ℝ) (a : Fin (M - 1) → ℝ)
    (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ) (i : Fin M) (j : Fin 4) :
    splineCellDerivPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) i j.val
        (coarseGrid M i.val) =
      match j with
      | ⟨0, _⟩ => consVec M y₀ a i
      | ⟨1, _⟩ => b i
      | ⟨2, _⟩ => 2 * consVec M 0 c i
      | ⟨3, _⟩ => 6 * d i := by
  rw [splineCellDerivPoly_left]
  have hj5 : j.val < 2 * 2 + 1 := by omega
  simp only [hj5, ↓reduceDIte]
  fin_cases j <;> rfl

theorem splineCellDerivPoly_quartic_right (M : ℕ) (y₀ : ℝ) (a : Fin (M - 1) → ℝ)
    (b : Fin M → ℝ) (c : Fin (M - 1) → ℝ) (d e : Fin M → ℝ) (i : Fin M) (j : Fin 4) :
    splineCellDerivPoly M 2 (quarticToSplineCoeffs M y₀ a b c d e) i j.val
        (coarseGrid M (i.val + 1)) =
      let h := coarseMesh M
      match j with
      | ⟨0, _⟩ =>
          consVec M y₀ a i + b i * h + consVec M 0 c i * h ^ 2 + d i * h ^ 3 + e i * h ^ 4
      | ⟨1, _⟩ => b i + 2 * consVec M 0 c i * h + 3 * d i * h ^ 2 + 4 * e i * h ^ 3
      | ⟨2, _⟩ => 2 * consVec M 0 c i + 6 * d i * h + 12 * e i * h ^ 2
      | ⟨3, _⟩ => 6 * d i + 24 * e i * h := by
  change (∑ r : Fin 5,
      if j.val ≤ r.val then
        quarticToSplineCoeffs M y₀ a b c d e i r *
          (coarseGrid M (i.val + 1) - coarseGrid M i.val) ^ (r.val - j.val) /
          ((r.val - j.val).factorial : ℝ)
      else 0) = _
  rw [coarseGrid_succ_sub, Fin.sum_univ_five]
  fin_cases j <;> dsimp [quarticToSplineCoeffs] <;> simp [Nat.factorial] <;> ring

/-- Tridiagonal `(M - 1) × (M - 1)` second-difference matrix `A₁` with `-2` on the diagonal
and `1` on the superdiagonal and subdiagonal. -/
@[expose] def algMatA1 (M : ℕ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.of fun r s ↦
    if r.val = s.val then -2 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then 1 else 0

theorem algMatA1_apply (M : ℕ) (r s : Fin (M - 1)) :
    algMatA1 M r s =
      if r.val = s.val then -2 else if r.val + 1 = s.val ∨ s.val + 1 = r.val then 1 else 0 := rfl

/-- `(M - 1) × M` bidiagonal averaging matrix `B₁` with `1` at `s = r` and `s = r + 1`. -/
@[expose] def algMatB1 (M : ℕ) : Matrix (Fin (M - 1)) (Fin M) ℝ :=
  Matrix.of fun r s ↦ if s.val = r.val ∨ s.val = r.val + 1 then 1 else 0

/-- `M × (M - 1)` forward-minus-backward difference matrix `T` with `1` at `r = s` and
`-1` at `r = s + 1`. -/
@[expose] def algMatT (M : ℕ) : Matrix (Fin M) (Fin (M - 1)) ℝ :=
  Matrix.of fun r s ↦ if r.val = s.val then 1 else if r.val = s.val + 1 then -1 else 0

theorem algMatT_apply (M : ℕ) (r : Fin M) (s : Fin (M - 1)) :
    algMatT M r s = if r.val = s.val then 1 else if r.val = s.val + 1 then -1 else 0 := rfl

/-- `(M - 1) × (M - 1)` lower bidiagonal matrix `P` with `1` at `r = s` and `r = s + 1`. -/
@[expose] def algMatP (M : ℕ) : Matrix (Fin (M - 1)) (Fin (M - 1)) ℝ :=
  Matrix.of fun r s ↦ if r.val = s.val ∨ r.val = s.val + 1 then 1 else 0

/-- `(M - 1) × M` upper bidiagonal matrix `Q` with `2` at `s = r` and `1` at `s = r + 1`. -/
@[expose] def algMatQ (M : ℕ) : Matrix (Fin (M - 1)) (Fin M) ℝ :=
  Matrix.of fun r s ↦ if s.val = r.val then 2 else if s.val = r.val + 1 then 1 else 0

/-- `(M - 1) × M` upper bidiagonal matrix `R` with `3` at `s = r` and `1` at `s = r + 1`. -/
@[expose] def algMatR (M : ℕ) : Matrix (Fin (M - 1)) (Fin M) ℝ :=
  Matrix.of fun r s ↦ if s.val = r.val then 3 else if s.val = r.val + 1 then 1 else 0

/-- `M × (M - 1)` zero-prepended shift inclusion matrix mapping `v` to `(0, v)^T`. -/
@[expose] def embedZeroTop (M : ℕ) : Matrix (Fin M) (Fin (M - 1)) ℝ :=
  Matrix.of fun r s ↦ if r.val = s.val + 1 then 1 else 0

/-- Boundary vector `v₁ ∈ ℝ^{M - 1}` with `y₀` at index `0` and `y₁` at index `M - 2`
(summing to `y₀ + y₁` when `M = 2`). -/
@[expose] def algVecV1 (M : ℕ) (y₀ y₁ : ℝ) : Fin (M - 1) → ℝ :=
  fun r ↦ (if r.val = 0 then y₀ else 0) + (if r.val + 1 = M - 1 then y₁ else 0)

theorem algVecV1_def (M : ℕ) (y₀ y₁ : ℝ) (r : Fin (M - 1)) :
    algVecV1 M y₀ y₁ r =
      (if r.val = 0 then y₀ else 0) + (if r.val + 1 = M - 1 then y₁ else 0) := rfl

/-- Boundary vector `v₂ ∈ ℝ^M` with `y₀` at index `0` and `-y₁` at index `M - 1`
(equal to `y₀ - y₁` when `M = 1`). -/
@[expose] def algVecV2 (M : ℕ) (y₀ y₁ : ℝ) : Fin M → ℝ :=
  fun r ↦ (if r.val = 0 then y₀ else 0) - (if r.val + 1 = M then y₁ else 0)

theorem algVecV2_def (M : ℕ) (y₀ y₁ : ℝ) (r : Fin M) :
    algVecV2 M y₀ y₁ r =
      (if r.val = 0 then y₀ else 0) - (if r.val + 1 = M then y₁ else 0) := rfl

private lemma sum_fin_ite_eq {n : ℕ} (k : ℕ) (f : Fin n → ℝ) :
    (∑ s : Fin n, if s.val = k then f s else 0) = if hk : k < n then f ⟨k, hk⟩ else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro s _ hs
      have hne : s.val ≠ k := fun heq ↦ hs (Fin.ext heq)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : s.val ≠ k := by omega
    simp [hne]

private lemma sum_fin_ite_succ_eq {n : ℕ} (k : ℕ) (f : Fin n → ℝ) :
    (∑ s : Fin n, if s.val + 1 = k then f s else 0) =
      if hk : 0 < k ∧ k ≤ n then f ⟨k - 1, by omega⟩ else 0 := by
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k - 1, by omega⟩]
    · have hk1 : k - 1 + 1 = k := by omega
      simp [hk1]
    · intro s _ hs
      have hsval : s.val ≠ k - 1 := fun h ↦ hs (Fin.ext h)
      have hne : s.val + 1 ≠ k := by omega
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : s.val + 1 ≠ k := by omega
    simp [hne]

private lemma upperBidiag_mulVec_apply (M : ℕ) (w₀ w₁ : ℝ)
    (A : Matrix (Fin (M - 1)) (Fin M) ℝ)
    (hA : ∀ r s, A r s = if s.val = r.val then w₀ else if s.val = r.val + 1 then w₁ else 0)
    (v : Fin M → ℝ) (r : Fin (M - 1)) :
    (A *ᵥ v) r = w₀ * v ⟨r.val, by omega⟩ + w₁ * v ⟨r.val + 1, by omega⟩ := by
  rw [Matrix.mulVec_apply_eq_sum]
  have hsplit : ∀ s : Fin M, A r s * v s =
      (if s.val = r.val then w₀ * v s else 0) + (if s.val = r.val + 1 then w₁ * v s else 0) := by
    intro s; rw [hA r s]
    by_cases h1 : s.val = r.val
    · simp [h1]
    · by_cases h2 : s.val = r.val + 1 <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_ite_eq]
  have hlt1 : r.val < M := by omega
  have hlt2 : r.val + 1 < M := by omega
  simp [hlt1, hlt2]

theorem algMatB1_mulVec_apply (M : ℕ) (e : Fin M → ℝ) (r : Fin (M - 1)) :
    (algMatB1 M *ᵥ e) r = e ⟨r.val, by omega⟩ + e ⟨r.val + 1, by omega⟩ := by
  simpa using upperBidiag_mulVec_apply M 1 1 (algMatB1 M)
    (fun r s ↦ by
      simp only [algMatB1, Matrix.of_apply]
      by_cases h1 : s.val = r.val <;> by_cases h2 : s.val = r.val + 1 <;> simp [h1, h2]) e r

theorem algMatQ_mulVec_apply (M : ℕ) (d : Fin M → ℝ) (r : Fin (M - 1)) :
    (algMatQ M *ᵥ d) r = 2 * d ⟨r.val, by omega⟩ + d ⟨r.val + 1, by omega⟩ := by
  simpa using upperBidiag_mulVec_apply M 2 1 (algMatQ M)
    (fun r s ↦ by simp only [algMatQ, Matrix.of_apply]) d r

theorem algMatR_mulVec_apply (M : ℕ) (e : Fin M → ℝ) (r : Fin (M - 1)) :
    (algMatR M *ᵥ e) r = 3 * e ⟨r.val, by omega⟩ + e ⟨r.val + 1, by omega⟩ := by
  simpa using upperBidiag_mulVec_apply M 3 1 (algMatR M)
    (fun r s ↦ by simp only [algMatR, Matrix.of_apply]) e r

theorem algMatP_mulVec_apply (M : ℕ) (c : Fin (M - 1) → ℝ) (r : Fin (M - 1)) :
    (algMatP M *ᵥ c) r =
      consVec M 0 c ⟨r.val, by omega⟩ + consVec M 0 c ⟨r.val + 1, by omega⟩ := by
  rw [Matrix.mulVec_apply_eq_sum]
  have hsplit : ∀ s : Fin (M - 1), algMatP M r s * c s =
      (if s.val = r.val then c s else 0) + (if s.val + 1 = r.val then c s else 0) := by
    intro s; simp only [algMatP, Matrix.of_apply]
    by_cases h1 : r.val = s.val <;> by_cases h2 : r.val = s.val + 1 <;> simp [h1, h2, eq_comm]
  simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_ite_eq, sum_fin_ite_succ_eq]
  simp only [r.isLt, ↓reduceDIte, consVec_succ]
  by_cases hr0 : 0 < r.val
  · simp [consVec, hr0, hr0.ne', show r.val ≤ M - 1 by omega]; ring
  · have hz : r.val = 0 := by omega
    have hcr : c ⟨0, by omega⟩ = c r := congrArg c (Fin.ext hz.symm)
    simp [consVec, hz, hcr]

theorem embedZeroTop_mulVec_eq_consVec (M : ℕ) (v : Fin (M - 1) → ℝ) :
    embedZeroTop M *ᵥ v = consVec M 0 v := by
  ext r; rw [Matrix.mulVec_apply_eq_sum]
  have hsplit : ∀ s : Fin (M - 1), embedZeroTop M r s * v s =
      if s.val + 1 = r.val then v s else 0 := by
    intro s; simp only [embedZeroTop, Matrix.of_apply]
    by_cases h : r.val = s.val + 1 <;> simp [h, eq_comm]
  simp_rw [hsplit, sum_fin_ite_succ_eq]
  by_cases hr0 : r.val = 0
  · simp [consVec, hr0]
  · simp [consVec, hr0, Nat.pos_of_ne_zero hr0, show r.val ≤ M - 1 by omega]

theorem algMatT_mulVec_sub_algVecV2_apply {M : ℕ} (hM : 1 ≤ M) (v₀ vM : ℝ)
    (v : Fin (M - 1) → ℝ) (i : Fin M) :
    (algMatT M *ᵥ v - algVecV2 M v₀ vM) i =
      extSeq M v₀ vM v (i.val + 1) - extSeq M v₀ vM v i.val := by
  rw [Pi.sub_apply, Matrix.mulVec_apply_eq_sum]
  have hsplit : ∀ s : Fin (M - 1), algMatT M i s * v s =
      (if s.val = i.val then v s else 0) - (if s.val + 1 = i.val then v s else 0) := by
    intro s; simp only [algMatT, Matrix.of_apply]
    by_cases h1 : i.val = s.val <;> by_cases h2 : i.val = s.val + 1 <;> simp [h1, h2, eq_comm]
  simp_rw [hsplit, Finset.sum_sub_distrib, sum_fin_ite_eq, sum_fin_ite_succ_eq]
  have hright : (if hi : i.val < M - 1 then v ⟨i.val, hi⟩ else 0) +
      (if i.val + 1 = M then vM else 0) = extSeq M v₀ vM v (i.val + 1) := by
    split_ifs with h1 h2 h2
    · omega
    · rw [extSeq_pos_lt v₀ vM v (Nat.succ_ne_zero i.val) (by omega), add_zero]
      exact congrArg v (Fin.ext (Nat.succ_sub_one i.val).symm)
    · rw [extSeq_ge v₀ vM v (Nat.succ_ne_zero i.val) (by omega), zero_add]
    · omega
  have hleft : (if hi : 0 < i.val ∧ i.val ≤ M - 1 then v ⟨i.val - 1, by omega⟩ else 0) +
      (if i.val = 0 then v₀ else 0) = extSeq M v₀ vM v i.val := by
    split_ifs with h1 h2 h2
    · omega
    · rw [extSeq_pos_lt v₀ vM v (by omega) i.isLt, add_zero]
    · rw [h2, extSeq_zero, zero_add]
    · omega
  have hv2 : algVecV2 M v₀ vM i =
      (if i.val = 0 then v₀ else 0) - (if i.val + 1 = M then vM else 0) := rfl
  linarith

theorem algMatA1_mulVec_add_algVecV1_apply (M : ℕ) (v₀ vM : ℝ) (v : Fin (M - 1) → ℝ)
    (r : Fin (M - 1)) :
    (algMatA1 M *ᵥ v + algVecV1 M v₀ vM) r =
      extSeq M v₀ vM v r.val - 2 * extSeq M v₀ vM v (r.val + 1) +
        extSeq M v₀ vM v (r.val + 2) := by
  rw [Pi.add_apply, Matrix.mulVec_apply_eq_sum]
  have hsplit : ∀ s : Fin (M - 1), algMatA1 M r s * v s =
      (if s.val = r.val then (-2) * v s else 0) +
        (if s.val = r.val + 1 then v s else 0) +
        (if s.val + 1 = r.val then v s else 0) := by
    intro s; simp only [algMatA1, Matrix.of_apply]
    by_cases h1 : r.val = s.val <;> by_cases h2 : r.val + 1 = s.val <;>
      by_cases h3 : s.val + 1 = r.val <;> simp [h1, h2, h3, eq_comm] <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib, sum_fin_ite_eq, sum_fin_ite_succ_eq]
  have hdiag : (if hr : r.val < M - 1 then (-2) * v ⟨r.val, hr⟩ else 0) =
      -2 * extSeq M v₀ vM v (r.val + 1) := by
    rw [extSeq_succ_lt]; split_ifs with h1
    · rw [Fin.eta r h1]
    · exact absurd r.isLt h1
  have hsup : (if hr : r.val + 1 < M - 1 then v ⟨r.val + 1, hr⟩ else 0) +
      (if r.val + 1 = M - 1 then vM else 0) = extSeq M v₀ vM v (r.val + 2) := by
    split_ifs with h1 h2 h2
    · omega
    · rw [extSeq_pos_lt v₀ vM v (Nat.succ_ne_zero _) (by omega), add_zero]
      exact congrArg v (Fin.ext (Nat.succ_sub_one (r.val + 1)).symm)
    · rw [extSeq_ge v₀ vM v (Nat.succ_ne_zero _) (by omega), zero_add]
    · omega
  have hsub : (if hr : 0 < r.val ∧ r.val ≤ M - 1 then v ⟨r.val - 1, by omega⟩ else 0) +
      (if r.val = 0 then v₀ else 0) = extSeq M v₀ vM v r.val := by
    split_ifs with h1 h2 h2
    · omega
    · rw [extSeq_pos_lt v₀ vM v (by omega) (by omega), add_zero]
    · rw [h2, extSeq_zero, zero_add]
    · omega
  have hv1 : algVecV1 M v₀ vM r =
      (if r.val = 0 then v₀ else 0) + (if r.val + 1 = M - 1 then vM else 0) := rfl
  linarith

theorem algMatT_mulVec_apply {M : ℕ} (hM : 1 ≤ M) (c : Fin (M - 1) → ℝ) (i : Fin M) :
    (algMatT M *ᵥ c) i = extSeq M 0 0 c (i.val + 1) - extSeq M 0 0 c i.val := by
  have hv2 : algVecV2 M 0 0 = 0 := by ext r; simp [algVecV2]
  simpa [hv2] using algMatT_mulVec_sub_algVecV2_apply hM 0 0 c i

theorem algMatA1_mulVec_apply (M : ℕ) (c : Fin (M - 1) → ℝ) (r : Fin (M - 1)) :
    (algMatA1 M *ᵥ c) r =
      extSeq M 0 0 c r.val - 2 * extSeq M 0 0 c (r.val + 1) + extSeq M 0 0 c (r.val + 2) := by
  have hv1 : algVecV1 M 0 0 = 0 := by ext s; simp [algVecV1]
  simpa [hv1] using algMatA1_mulVec_add_algVecV1_apply M 0 0 c r

/-- Energy identity showing `-algMatA1 M` is positive definite for `2 ≤ M`:
`-(x ⬝ᵥ algMatA1 M *ᵥ x) = x₀² + ∑_{r} (x_{r+1} - x_r)² + x_{M-2}²`. -/
theorem algMatA1_neg_def {M : ℕ} (hM : 2 ≤ M) (x : Fin (M - 1) → ℝ) :
    -(x ⬝ᵥ (algMatA1 M *ᵥ x)) =
      x ⟨0, by omega⟩ ^ 2 +
        (∑ r : Fin (M - 2), (x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩) ^ 2) +
        x ⟨M - 2, by omega⟩ ^ 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, M = m + 2 := ⟨M - 2, by omega⟩
  let x' : Fin (m + 1) → ℝ := x
  have hrow : ∀ r : Fin (m + 1), x' r * (algMatA1 (m + 2) *ᵥ x') r = (-2) * x' r ^ 2 +
      (if hr : r.val + 1 < m + 1 then x' r * x' ⟨r.val + 1, hr⟩ else 0) +
      (if hr : 0 < r.val then x' r * x' ⟨r.val - 1, by omega⟩ else 0) := by
    intro r; rw [algMatA1_mulVec_apply, extSeq_succ_lt]
    have h2 : extSeq (m + 2) 0 0 x' (r.val + 2) =
        if hr : r.val + 1 < m + 1 then x' ⟨r.val + 1, hr⟩ else 0 := by
      split_ifs with hr
      · rw [extSeq_pos_lt (M := m + 2) 0 0 x' (by omega) (by omega)]; rfl
      · exact extSeq_ge (M := m + 2) 0 0 x' (by omega) (by omega)
    have h0 : extSeq (m + 2) 0 0 x' r.val =
        if hr : 0 < r.val then x' ⟨r.val - 1, by omega⟩ else 0 := by
      split_ifs with hr
      · exact extSeq_pos_lt (M := m + 2) 0 0 x' hr.ne' (by omega)
      · rw [show r.val = 0 by omega, extSeq_zero]
    rw [h2, h0]; split_ifs <;> ring
  have hdot : x' ⬝ᵥ (algMatA1 (m + 2) *ᵥ x') =
      -2 * (∑ r : Fin (m + 1), x' r ^ 2) + 2 * ∑ r : Fin m, x' r.castSucc * x' r.succ := by
    change (∑ r : Fin (m + 1), x' r * (algMatA1 (m + 2) *ᵥ x') r) = _
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsup : (∑ r : Fin (m + 1),
        if hr : r.val + 1 < m + 1 then x' r * x' ⟨r.val + 1, hr⟩ else 0) =
        ∑ r : Fin m, x' r.castSucc * x' r.succ := by
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte,
        add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : (r.castSucc).val + 1 < m + 1 := Nat.succ_lt_succ r.isLt
      split_ifs; rfl
    have hsub : (∑ r : Fin (m + 1),
        if hr : 0 < r.val then x' r * x' ⟨r.val - 1, by omega⟩ else 0) =
        ∑ r : Fin m, x' r.castSucc * x' r.succ := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hr : 0 < r.succ.val := Nat.succ_pos r.val
      split_ifs; rw [mul_comm]; rfl
    rw [hsup, hsub]; ring
  have hsq1 : x' 0 ^ 2 + (∑ r : Fin m, x' r.succ ^ 2) = ∑ r : Fin (m + 1), x' r ^ 2 :=
    (Fin.sum_univ_succ (fun r : Fin (m + 1) ↦ x' r ^ 2)).symm
  have hsq2 : (∑ r : Fin m, x' r.castSucc ^ 2) + x' (Fin.last m) ^ 2 =
      ∑ r : Fin (m + 1), x' r ^ 2 :=
    (Fin.sum_univ_castSucc (fun r : Fin (m + 1) ↦ x' r ^ 2)).symm
  have hexp : ∑ r : Fin m, (x' r.succ - x' r.castSucc) ^ 2 =
      (∑ r : Fin m, x' r.succ ^ 2) - 2 * (∑ r : Fin m, x' r.castSucc * x' r.succ) +
        ∑ r : Fin m, x' r.castSucc ^ 2 := by
    have hpt : ∀ r : Fin m, (x' r.succ - x' r.castSucc) ^ 2 =
        (x' r.succ ^ 2 - 2 * (x' r.castSucc * x' r.succ)) + x' r.castSucc ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change -(x' ⬝ᵥ algMatA1 (m + 2) *ᵥ x') =
    x' 0 ^ 2 + (∑ r : Fin m, (x' r.succ - x' r.castSucc) ^ 2) + x' (Fin.last m) ^ 2
  rw [hdot, hexp]; linarith [hsq1, hsq2]

/-- For every nonzero `x : Fin (M - 1) → ℝ`, `x ⬝ᵥ (algMatA1 M *ᵥ x) < 0`. -/
theorem algMatA1_dotProduct_neg {M : ℕ} {x : Fin (M - 1) → ℝ} (hx : x ≠ 0) :
    x ⬝ᵥ (algMatA1 M *ᵥ x) < 0 := by
  by_cases hM : 2 ≤ M
  · have hpos : 0 < -(x ⬝ᵥ (algMatA1 M *ᵥ x)) := by
      rw [algMatA1_neg_def hM]
      have hsum_nn : 0 ≤ ∑ r : Fin (M - 2),
          (x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hnn : 0 ≤ x ⟨0, by omega⟩ ^ 2 + (∑ r : Fin (M - 2),
          (x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩) ^ 2) + x ⟨M - 2, by omega⟩ ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _) hsum_nn) (sq_nonneg _)
      refine lt_of_le_of_ne hnn fun hzero ↦ hx (funext fun i ↦ ?_)
      have h0 : x ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp (by
        nlinarith [sq_nonneg (x ⟨M - 2, by omega⟩)])
      have hsum : ∑ r : Fin (M - 2), (x ⟨r.val + 1, by omega⟩ - x ⟨r.val, by omega⟩) ^ 2 = 0 := by
        nlinarith [sq_nonneg (x ⟨0, by omega⟩), sq_nonneg (x ⟨M - 2, by omega⟩)]
      have hstep : ∀ (n : ℕ) (hn : n < M - 1), x ⟨n, hn⟩ = 0 := by
        intro n; induction n with
        | zero => intro _; exact h0
        | succ n ih =>
          intro hn
          have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum
            ⟨n, by omega⟩ (Finset.mem_univ _)
          linarith [sq_eq_zero_iff.mp hterm, ih (by omega)]
      exact hstep i.val i.isLt
    linarith
  · exact absurd (funext fun i ↦ absurd i.isLt (by omega)) hx

theorem algMatA1_mulVec_injective (M : ℕ) : Function.Injective (algMatA1 M).mulVec := by
  intro x y hxy
  by_contra hne
  have hnz : x - y ≠ 0 := sub_ne_zero.mpr hne
  have hneg := algMatA1_dotProduct_neg hnz
  have hzero : algMatA1 M *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [hzero, dotProduct_zero] at hneg
  exact lt_irrefl 0 hneg

theorem det_algMatA1_ne_zero (M : ℕ) : (algMatA1 M).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact hx (algMatA1_mulVec_injective M (by simpa [Matrix.mulVec_zero] using hmul))

theorem isUnit_det_algMatA1 (M : ℕ) : IsUnit (algMatA1 M).det :=
  (det_algMatA1_ne_zero M).isUnit

theorem isUnit_algMatA1 (M : ℕ) : IsUnit (algMatA1 M) :=
  (Matrix.isUnit_iff_isUnit_det (algMatA1 M)).mpr (isUnit_det_algMatA1 M)

theorem algMatA1_mul_nonsing_inv (M : ℕ) : algMatA1 M * (algMatA1 M)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (algMatA1 M) (isUnit_det_algMatA1 M)

theorem nonsing_inv_mul_algMatA1 (M : ℕ) : (algMatA1 M)⁻¹ * algMatA1 M = 1 :=
  Matrix.nonsing_inv_mul (algMatA1 M) (isUnit_det_algMatA1 M)

end Papers.arxiv_2102_09128

end
