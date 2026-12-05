module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andronikos Paliathanasis, "Periodic solutions from Lie symmetries for the generalized Chen-Lee-Liu
equation", arXiv:2109.02060 (v1), https://arxiv.org/abs/2109.02060. Original paper copyright (c)
2021 Andronikos Paliathanasis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Singularity Analysis (WTC–Kruskal Painlevé Test) for the Madelung gCLL PDE

This module formalizes Section 4 (Singularity analysis) of Paliathanasis (`arXiv:2109.02060v1`)
for the Madelung hydrodynamic form of the generalized Chen–Lee–Liu (gCLL) evolution PDE system
`(gc.02)`–`(gc.03)` using canonical `PowerSeries ℂ` and `Matrix (Fin 2) (Fin 2) ℂ`.

## Main declarations

### Step 1: Dominant balance and leading-order coefficients
- `pde_leading_exponents_unique`: uniqueness of leading exponents `p = -1`, `q = -1`.
- `pde_leading_coeffs_iff`: exact characterization of the leading-order balance equations
  `u₀ = -(1/2) δ ρ₀` and `δ² ρ₀² = -φ_x²`.
- `pde_leading_coeffs_branches_iff`: explicit two-branch form
  `(ρ₀, u₀) = (±i φ_x / δ, ∓i φ_x / 2)`.
- `paper_pde_leading_coeffs_discrepancy`: explicit counterexample showing that the printed leading
  coefficients `ρ₀ = -φ_x² / δ²`, `u₀ = -φ_x² / 4` (which are `ρ₀²` and `u₀²`) violate both
  leading-order balance equations.

### Step 2: PDE resonance matrix and resonances `{-1, 2, 2, 3}`
- `pdeResonanceMatrix`: the `2 × 2` resonance matrix `M(s)` of the Madelung gCLL PDE.
- `det_pdeResonanceMatrix`: exact determinant factorization
  `-(1/4) δ² ρ₀² (s - 2)² (s + 1) (s - 3)`.
- `det_pdeResonanceMatrix_eq_zero_iff`: resonance indices `s ∈ {-1, 2, 3}`.
- `pdeResonanceMatrix_at_two_eq_zero`: full 2-dimensional kernel at the double resonance `s = 2`
  (both `ρ₂` and `u₂` are arbitrary).
- `pdeResonanceMatrix_at_three_mulVec_eq_zero_iff`: 1-dimensional kernel at `s = 3`
  (`b = -(1/2) δ a`, so `ρ₃` is arbitrary and `u₃` is determined by `ρ₃`).
- `det_pdeResonanceMatrix_ne_zero_of_ge_four`: invertibility for all integer `n ≥ 4`.

### Step 3: Kruskal formal Right Painlevé series and compatibility tests at `s = 2` and `s = 3`
- `psDeriv`: formal derivative of a complex power series.
- `pdeE1Op`, `pdeQuantumNum`, `pdeE2Op`: cleared formal `PowerSeries ℂ` operators for `(gc.02)` and
  `(gc.03)` in Kruskal variables `φ(t, x) = x - ψ(t)`.
- `coeff_zero_pdeE1Op`, `coeff_zero_pdeE2Op`: order-0 vanishing.
- `coeff_one_pdeE1Op`, `coeff_one_pdeE2Op`, `coeff_one_unique`: unique determination of
  `(ρ₁, u₁)`.
- `coeff_two_pdeE1Op`, `coeff_two_pdeE2Op`: identical compatibility at the double resonance
  `s = 2` for arbitrary `ρ₂, u₂ : ℂ`.
- `pdeU3`, `coeff_three_pdeE1Op`, `coeff_three_pdeE1Op_iff`, `coeff_three_pdeE2Op`: explicit
  formula for `u₃`, its uniqueness from `(gc.02)`, and identical compatibility at the resonance
  `s = 3` for arbitrary `ρ₂, u₂, ρ₃ : ℂ`.

## Source correspondence
- `sec4` (lines 509–551) and `ap3` (lines 675–692) of `draftCCL.tex` (`arXiv:2109.02060v1`),
  applied to `(gc.02)`–`(gc.03)` (lines 138–144).

## Formalization Notes
- In Section 4 (lines 526–527 of `draftCCL.tex`, `arXiv:2109.02060v1`), the displayed leading-order
  coefficients print `ρ₀ = -φ_x² / δ²` and `u₀ = -φ_x² / 4`, omitting the squares on `ρ₀²` and
  `u₀²`; see `paper_pde_leading_coeffs_discrepancy` and `pde_leading_coeffs_iff`.
-/

namespace Papers.arxiv_2109_02060

open PowerSeries

/-! ## Step 1: Dominant balance and leading-order coefficients -/

public section DominantBalance

/-- Balancing the dominant singular powers of `(ρ u)_x` with `(ρ²)_x` (`p + q - 1 = 2 p - 1`) and
of `u u_x` with the Bohm quantum potential derivative `Q(ρ)_x` (`2 q - 1 = -3`) uniquely determines
the leading-order exponents `p = -1` and `q = -1` (which also satisfy `p < 0` and `q < 0`). -/
theorem pde_leading_exponents_unique {p q : ℝ}
    (h1 : p + q - 1 = 2 * p - 1) (h2 : 2 * q - 1 = -3) :
    p = -1 ∧ q = -1 := by
  constructor <;> linarith

/-- The leading-order balance system for the Madelung gCLL PDE `(gc.02)`–`(gc.03)` with nonzero
leading amplitude `ρ₀` holds if and only if `u₀ = -(1/2) δ ρ₀` and `δ² ρ₀² = -φx²`. -/
theorem pde_leading_coeffs_iff {δ φx ρ₀ u₀ : ℂ} (hρ₀ : ρ₀ ≠ 0) :
    (ρ₀ * u₀ + (1 / 2 : ℂ) * δ * ρ₀ ^ 2 = 0 ∧
      -u₀ ^ 2 - 2 * δ * ρ₀ * u₀ + (3 / 4 : ℂ) * φx ^ 2 = 0) ↔
    (u₀ = -(1 / 2 : ℂ) * δ * ρ₀ ∧ δ ^ 2 * ρ₀ ^ 2 = -φx ^ 2) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hu₀ : u₀ = -(1 / 2 : ℂ) * δ * ρ₀ := by
      have hfac : ρ₀ * (u₀ + (1 / 2 : ℂ) * δ * ρ₀) = 0 := by linear_combination h1
      have hzero : u₀ + (1 / 2 : ℂ) * δ * ρ₀ = 0 := (mul_eq_zero.mp hfac).resolve_left hρ₀
      linear_combination hzero
    refine ⟨hu₀, ?_⟩
    rw [hu₀] at h2
    linear_combination (4 / 3 : ℂ) * h2
  · rintro ⟨hu₀, hsq⟩
    constructor
    · rw [hu₀]; ring
    · rw [hu₀]; linear_combination (3 / 4 : ℂ) * hsq

/-- Equivalent explicit two-branch form of the leading-order coefficients: for `δ ≠ 0` and
`ρ₀ ≠ 0`, the leading-order balance system holds if and only if
`(ρ₀, u₀) = ((i / δ) φx, -(i / 2) φx)` or `(ρ₀, u₀) = (-(i / δ) φx, (i / 2) φx)`. -/
theorem pde_leading_coeffs_branches_iff {δ φx ρ₀ u₀ : ℂ} (hδ : δ ≠ 0) (hρ₀ : ρ₀ ≠ 0) :
    (ρ₀ * u₀ + (1 / 2 : ℂ) * δ * ρ₀ ^ 2 = 0 ∧
      -u₀ ^ 2 - 2 * δ * ρ₀ * u₀ + (3 / 4 : ℂ) * φx ^ 2 = 0) ↔
    ((ρ₀ = (Complex.I / δ) * φx ∧ u₀ = -(Complex.I / 2) * φx) ∨
      (ρ₀ = -(Complex.I / δ) * φx ∧ u₀ = (Complex.I / 2) * φx)) := by
  rw [pde_leading_coeffs_iff hρ₀]
  constructor
  · rintro ⟨hu₀, hsq⟩
    have hfac : (δ * ρ₀ - Complex.I * φx) * (δ * ρ₀ + Complex.I * φx) = 0 := by
      linear_combination hsq - φx ^ 2 * Complex.I_sq
    rcases mul_eq_zero.mp hfac with hpos | hneg
    · left
      have hδρ : δ * ρ₀ = Complex.I * φx := sub_eq_zero.mp hpos
      refine ⟨?_, ?_⟩
      · field_simp [hδ]; linear_combination hδρ
      · rw [hu₀]; linear_combination -(1 / 2 : ℂ) * hδρ
    · right
      have hδρ : δ * ρ₀ = -(Complex.I * φx) := eq_neg_of_add_eq_zero_left hneg
      refine ⟨?_, ?_⟩
      · field_simp [hδ]; linear_combination hδρ
      · rw [hu₀]; linear_combination -(1 / 2 : ℂ) * hδρ
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨?_, ?_⟩
      · field_simp [hδ]
      · field_simp [hδ]; linear_combination φx ^ 2 * Complex.I_sq
    · refine ⟨?_, ?_⟩
      · field_simp [hδ]
      · field_simp [hδ]; linear_combination φx ^ 2 * Complex.I_sq

/-- Discrepancy witness for lines 526–527 of `draftCCL.tex` (`arXiv:2109.02060v1`): the displayed
formulas `ρ₀ = -(1 / δ²) φx²` and `u₀ = -(1 / 4) φx²` (which give `ρ₀²` and `u₀²` rather than
`ρ₀` and `u₀`) violate both leading-order balance equations already at `δ = 1`, `φx = 1`. -/
theorem paper_pde_leading_coeffs_discrepancy :
    let δ : ℂ := 1
    let φx : ℂ := 1
    let ρ₀ : ℂ := -(1 / δ ^ 2) * φx ^ 2
    let u₀ : ℂ := -(1 / 4 : ℂ) * φx ^ 2
    ρ₀ * u₀ + (1 / 2 : ℂ) * δ * ρ₀ ^ 2 ≠ 0 ∧
      -u₀ ^ 2 - 2 * δ * ρ₀ * u₀ + (3 / 4 : ℂ) * φx ^ 2 ≠ 0 := by
  norm_num

end DominantBalance

/-! ## Step 2: PDE resonance matrix and resonances `{-1, 2, 2, 3}` -/

public section ResonanceMatrix

/-- The `2 × 2` resonance matrix `M(s)` obtained by linearizing the dominant terms of the Madelung
gCLL PDE `(gc.02)`–`(gc.03)` around the leading-order singular solution
`ρ ~ ρ₀ φ⁻¹`, `u ~ u₀ φ⁻¹` with `u₀ = -(1/2) δ ρ₀` and `δ² ρ₀² = -φx²`. -/
noncomputable def pdeResonanceMatrix (δ ρ₀ φx s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => (s - 2) * ((1 / 2 : ℂ) * δ * ρ₀)
    | 0, 1 => (s - 2) * ρ₀
    | 1, 0 => (s - 2) * (-(1 / 2 : ℂ) * δ ^ 2 * ρ₀ + (φx ^ 2 / ρ₀) * (-s ^ 2 + 2 * s) / 4)
    | 1, 1 => (s - 2) * ((1 / 2 : ℂ) * δ * ρ₀)

/-- Entrywise unfolding of `pdeResonanceMatrix`. -/
theorem pdeResonanceMatrix_apply (δ ρ₀ φx s : ℂ) (i j : Fin 2) :
    pdeResonanceMatrix δ ρ₀ φx s i j =
      match i, j with
      | 0, 0 => (s - 2) * ((1 / 2 : ℂ) * δ * ρ₀)
      | 0, 1 => (s - 2) * ρ₀
      | 1, 0 => (s - 2) * (-(1 / 2 : ℂ) * δ ^ 2 * ρ₀ + (φx ^ 2 / ρ₀) * (-s ^ 2 + 2 * s) / 4)
      | 1, 1 => (s - 2) * ((1 / 2 : ℂ) * δ * ρ₀) := by
  rfl

/-- Exact determinant factorization of the PDE resonance matrix on the leading-order branch
`δ² ρ₀² = -φx²` (`ρ₀ ≠ 0`):
`det M(s) = -(1/4) δ² ρ₀² (s - 2)² (s + 1) (s - 3)`. -/
theorem det_pdeResonanceMatrix {δ ρ₀ φx : ℂ} (hρ₀ : ρ₀ ≠ 0) (hsq : δ ^ 2 * ρ₀ ^ 2 = -φx ^ 2)
    (s : ℂ) :
    Matrix.det (pdeResonanceMatrix δ ρ₀ φx s) =
      -(1 / 4 : ℂ) * δ ^ 2 * ρ₀ ^ 2 * (s - 2) ^ 2 * (s + 1) * (s - 3) := by
  rw [Matrix.det_fin_two]
  simp only [pdeResonanceMatrix_apply]
  have hφ : φx ^ 2 = -(δ ^ 2 * ρ₀ ^ 2) := by linear_combination hsq
  rw [hφ]
  field_simp [hρ₀]
  ring

/-- The resonances of the Madelung gCLL PDE are precisely `s ∈ {-1, 2, 3}` (with `s = 2` having
multiplicity 2 in `det M(s)`). -/
theorem det_pdeResonanceMatrix_eq_zero_iff {δ ρ₀ φx : ℂ}
    (hδ : δ ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hsq : δ ^ 2 * ρ₀ ^ 2 = -φx ^ 2) (s : ℂ) :
    Matrix.det (pdeResonanceMatrix δ ρ₀ φx s) = 0 ↔ s = -1 ∨ s = 2 ∨ s = 3 := by
  rw [det_pdeResonanceMatrix hρ₀ hsq s]
  have h4 : (-(1 / 4 : ℂ)) ≠ 0 := by norm_num
  constructor
  · intro h
    simp only [mul_eq_zero, sq_eq_zero_iff] at h
    rcases h with (((((h0 | hδ0) | hρ0) | h2) | h1) | h3)
    · exfalso; exact h4 h0
    · exfalso; exact hδ hδ0
    · exfalso; exact hρ₀ hρ0
    · right; left; exact sub_eq_zero.mp h2
    · left; exact eq_neg_of_add_eq_zero_left h1
    · right; right; exact sub_eq_zero.mp h3
  · rintro (rfl | rfl | rfl) <;> ring

/-- At the double resonance `s = 2`, the resonance matrix vanishes identically, giving a full
2-dimensional kernel (so both `ρ₂` and `u₂` are arbitrary resonance coefficients). -/
theorem pdeResonanceMatrix_at_two_eq_zero (δ ρ₀ φx : ℂ) :
    pdeResonanceMatrix δ ρ₀ φx 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pdeResonanceMatrix_apply]

/-- At the simple resonance `s = 3` on the leading-order branch `δ² ρ₀² = -φx²`, the kernel of
`M(3)` is the exact 1-dimensional line `b = -(1/2) δ a` (so `ρ₃` is arbitrary and `u₃` is uniquely
determined once `ρ₃` is chosen). -/
theorem pdeResonanceMatrix_at_three_mulVec_eq_zero_iff {δ ρ₀ φx : ℂ}
    (hρ₀ : ρ₀ ≠ 0) (hsq : δ ^ 2 * ρ₀ ^ 2 = -φx ^ 2) (a b : ℂ) :
    Matrix.mulVec (pdeResonanceMatrix δ ρ₀ φx 3) ![a, b] = 0 ↔ b = -(1 / 2 : ℂ) * δ * a := by
  have hφ : φx ^ 2 = -(δ ^ 2 * ρ₀ ^ 2) := by linear_combination hsq
  have hrow0 : Matrix.mulVec (pdeResonanceMatrix δ ρ₀ φx 3) ![a, b] 0 =
      ρ₀ * ((1 / 2 : ℂ) * δ * a + b) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pdeResonanceMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hrow1 : Matrix.mulVec (pdeResonanceMatrix δ ρ₀ φx 3) ![a, b] 1 =
      (1 / 2 : ℂ) * δ * ρ₀ * ((1 / 2 : ℂ) * δ * a + b) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pdeResonanceMatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hφ]
    field_simp [hρ₀]
    ring
  constructor
  · intro h
    have h0 : Matrix.mulVec (pdeResonanceMatrix δ ρ₀ φx 3) ![a, b] 0 = 0 := by
      rw [h]; rfl
    rw [hrow0] at h0
    have hlin : (1 / 2 : ℂ) * δ * a + b = 0 := (mul_eq_zero.mp h0).resolve_left hρ₀
    linear_combination hlin
  · intro hb
    ext i
    fin_cases i
    · change Matrix.mulVec (pdeResonanceMatrix δ ρ₀ φx 3) ![a, b] 0 = 0
      rw [hrow0, hb]; ring
    · change Matrix.mulVec (pdeResonanceMatrix δ ρ₀ φx 3) ![a, b] 1 = 0
      rw [hrow1, hb]; ring

/-- For every integer order `n ≥ 4`, the resonance matrix `M(n)` is invertible, so all higher
coefficients `(ρ_n, u_n)` of the formal Right Painlevé series are uniquely determined. -/
theorem det_pdeResonanceMatrix_ne_zero_of_ge_four {δ ρ₀ φx : ℂ}
    (hδ : δ ≠ 0) (hρ₀ : ρ₀ ≠ 0) (hsq : δ ^ 2 * ρ₀ ^ 2 = -φx ^ 2) {n : ℕ} (hn : 4 ≤ n) :
    Matrix.det (pdeResonanceMatrix δ ρ₀ φx (n : ℂ)) ≠ 0 := by
  intro hzero
  rw [det_pdeResonanceMatrix_eq_zero_iff hδ hρ₀ hsq] at hzero
  rcases hzero with h1 | h2 | h3
  · have hcast : ((n + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h1
    exact Nat.succ_ne_zero n (Nat.cast_eq_zero.mp hcast)
  · have hcast : (n : ℂ) = (2 : ℕ) := by simpa using h2
    have hn2 : n = 2 := Nat.cast_injective hcast
    omega
  · have hcast : (n : ℂ) = (3 : ℕ) := by simpa using h3
    have hn3 : n = 3 := Nat.cast_injective hcast
    omega

end ResonanceMatrix

/-! ## Step 3: Kruskal formal Right Painlevé series and compatibility tests -/

public section KruskalSeries

/-- Formal derivative of a complex power series, delegating directly to Mathlib's
`PowerSeries.derivative`. -/
noncomputable def psDeriv (F : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.derivative F

/-- Coefficient formula for `psDeriv`. -/
@[simp]
theorem coeff_psDeriv (F : PowerSeries ℂ) (n : ℕ) :
    coeff n (psDeriv F) = ((n + 1 : ℕ) : ℂ) * coeff (n + 1) F := by
  rw [psDeriv, coeff_derivative, mul_comm]
  push_cast
  rfl

/-- Cleared first Madelung gCLL equation `(gc.02)` multiplied by `φ³` in Kruskal coordinates
`φ(t, x) = x - ψ(t)` (`φ_x = 1`, `φ_t = -w`, `w = ψ'(t)`), with `ρ = φ⁻¹ R`, `u = φ⁻¹ U`, and
`R_t = Rt` (derivative at fixed `φ`). -/
noncomputable def pdeE1Op (δ w : ℂ) (R Rt U : PowerSeries ℂ) : PowerSeries ℂ :=
  let F₁ : PowerSeries ℂ := R * U + ((1 / 2 : ℂ) * δ) • R ^ 2
  X * (X * Rt + w • (R - X * psDeriv R)) + (X * psDeriv F₁ - (2 : ℂ) • F₁)

/-- Numerator `N_Q` of the Bohm quantum potential `Q(ρ) = ρ_x² / (8 ρ²) - ρ_{xx} / (4 ρ)` written
as `Q(φ⁻¹ R) = φ⁻² N_Q / (8 R²)`. -/
noncomputable def pdeQuantumNum (R : PowerSeries ℂ) : PowerSeries ℂ :=
  (X * psDeriv R - R) ^ 2 -
    (2 : ℂ) • (R * (X ^ 2 * psDeriv (psDeriv R) - (2 : ℂ) • (X * psDeriv R) + (2 : ℂ) • R))

/-- Cleared second Madelung gCLL equation `(gc.03)` multiplied by `8 R³ φ³` in Kruskal coordinates
`φ(t, x) = x - ψ(t)`, with `ρ = φ⁻¹ R`, `u = φ⁻¹ U`, and `U_t = Ut` (derivative at fixed `φ`). -/
noncomputable def pdeE2Op (δ w : ℂ) (R U Ut : PowerSeries ℂ) : PowerSeries ℂ :=
  let G₂ : PowerSeries ℂ := (1 / 2 : ℂ) • U ^ 2 + X * R + δ • (R * U)
  let NQ : PowerSeries ℂ := pdeQuantumNum R
  (8 : ℂ) • (R ^ 3 * (X * (X * Ut + w • (U - X * psDeriv U)) + (X * psDeriv G₂ - (2 : ℂ) • G₂))) +
    (X * (psDeriv NQ * R - (2 : ℂ) • (NQ * psDeriv R)) - (2 : ℂ) • (NQ * R))

/-- Explicit order-3 velocity coefficient `u₃` uniquely determined by the first PDE equation at
resonance `s = 3` in terms of the arbitrary resonance functions `ρ₂`, `u₂`, `ρ₃` and `w, w'`. -/
noncomputable def pdeU3 (δ w w' ρ₀ ρ₂ u₂ ρ₃ : ℂ) : ℂ :=
  -(1 / 2 : ℂ) * δ * ρ₃ +
    ρ₀ * ((1 + δ * w) * u₂ + (1 / 2 : ℂ) * δ * (1 + δ * w) * ρ₂ + δ * w')

end KruskalSeries

/-! ### Private coefficient extraction helpers for `PowerSeries ℂ` -/

section CoeffHelpers

private lemma coeff_X_mul_zero (F : PowerSeries ℂ) : coeff 0 (X * F) = 0 := by simp

private lemma coeff_X_mul_succ (F : PowerSeries ℂ) (n : ℕ) : coeff (n + 1) (X * F) = coeff n F := by
  simp

private lemma coeff_mul_zero (F G : PowerSeries ℂ) :
    coeff 0 (F * G) = coeff 0 F * coeff 0 G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]

private lemma coeff_mul_one (F G : PowerSeries ℂ) :
    coeff 1 (F * G) = coeff 0 F * coeff 1 G + coeff 1 F * coeff 0 G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private lemma coeff_mul_two (F G : PowerSeries ℂ) :
    coeff 2 (F * G) =
      coeff 0 F * coeff 2 G + coeff 1 F * coeff 1 G + coeff 2 F * coeff 0 G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  ring

private lemma coeff_mul_three (F G : PowerSeries ℂ) :
    coeff 3 (F * G) =
      coeff 0 F * coeff 3 G + coeff 1 F * coeff 2 G +
      coeff 2 F * coeff 1 G + coeff 3 F * coeff 0 G := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  ring

private lemma coeff_sq_zero (F : PowerSeries ℂ) :
    coeff 0 (F ^ 2) = coeff 0 F ^ 2 := by
  rw [sq, coeff_mul_zero, sq]

private lemma coeff_sq_one (F : PowerSeries ℂ) :
    coeff 1 (F ^ 2) = 2 * coeff 0 F * coeff 1 F := by
  rw [sq, coeff_mul_one]; ring

private lemma coeff_sq_two (F : PowerSeries ℂ) :
    coeff 2 (F ^ 2) = 2 * coeff 0 F * coeff 2 F + coeff 1 F ^ 2 := by
  rw [sq, coeff_mul_two]; ring

private lemma coeff_sq_three (F : PowerSeries ℂ) :
    coeff 3 (F ^ 2) = 2 * coeff 0 F * coeff 3 F + 2 * coeff 1 F * coeff 2 F := by
  rw [sq, coeff_mul_three]; ring

private lemma coeff_cube_zero (F : PowerSeries ℂ) :
    coeff 0 (F ^ 3) = coeff 0 F ^ 3 := by
  rw [pow_succ, coeff_mul_zero, coeff_sq_zero]; ring

private lemma coeff_cube_one (F : PowerSeries ℂ) :
    coeff 1 (F ^ 3) = 3 * coeff 0 F ^ 2 * coeff 1 F := by
  rw [pow_succ, coeff_mul_one, coeff_sq_zero, coeff_sq_one]; ring

private lemma coeff_cube_two (F : PowerSeries ℂ) :
    coeff 2 (F ^ 3) = 3 * coeff 0 F ^ 2 * coeff 2 F + 3 * coeff 0 F * coeff 1 F ^ 2 := by
  rw [pow_succ, coeff_mul_two, coeff_sq_zero, coeff_sq_one, coeff_sq_two]; ring

private lemma coeff_cube_three (F : PowerSeries ℂ) :
    coeff 3 (F ^ 3) =
      3 * coeff 0 F ^ 2 * coeff 3 F + 6 * coeff 0 F * coeff 1 F * coeff 2 F + coeff 1 F ^ 3 := by
  rw [pow_succ, coeff_mul_three, coeff_sq_zero, coeff_sq_one, coeff_sq_two, coeff_sq_three]; ring

private lemma coeff_X_mul_psDeriv_zero (F : PowerSeries ℂ) :
    coeff 0 (X * psDeriv F) = 0 := by
  simp

private lemma coeff_X_mul_psDeriv_one (F : PowerSeries ℂ) :
    coeff 1 (X * psDeriv F) = coeff 1 F := by
  simp

private lemma coeff_X_mul_psDeriv_two (F : PowerSeries ℂ) :
    coeff 2 (X * psDeriv F) = 2 * coeff 2 F := by
  rw [coeff_X_mul_succ, coeff_psDeriv]; norm_num

private lemma coeff_X_mul_psDeriv_three (F : PowerSeries ℂ) :
    coeff 3 (X * psDeriv F) = 3 * coeff 3 F := by
  rw [coeff_X_mul_succ, coeff_psDeriv]; norm_num

private lemma coeff_X_sq_mul_psDeriv2_zero (F : PowerSeries ℂ) :
    coeff 0 (X ^ 2 * psDeriv (psDeriv F)) = 0 := by
  rw [sq, mul_assoc, coeff_X_mul_zero]

private lemma coeff_X_sq_mul_psDeriv2_one (F : PowerSeries ℂ) :
    coeff 1 (X ^ 2 * psDeriv (psDeriv F)) = 0 := by
  rw [sq, mul_assoc, coeff_X_mul_succ, coeff_X_mul_zero]

private lemma coeff_X_sq_mul_psDeriv2_two (F : PowerSeries ℂ) :
    coeff 2 (X ^ 2 * psDeriv (psDeriv F)) = 2 * coeff 2 F := by
  rw [sq, mul_assoc, coeff_X_mul_succ, coeff_X_mul_succ, coeff_psDeriv, coeff_psDeriv]
  norm_num

private lemma coeff_X_sq_mul_psDeriv2_three (F : PowerSeries ℂ) :
    coeff 3 (X ^ 2 * psDeriv (psDeriv F)) = 6 * coeff 3 F := by
  rw [sq, mul_assoc, coeff_X_mul_succ, coeff_X_mul_succ, coeff_psDeriv, coeff_psDeriv]
  norm_num; ring

private lemma coeff_pdeQuantumNum_zero (R : PowerSeries ℂ) :
    coeff 0 (pdeQuantumNum R) = -3 * coeff 0 R ^ 2 := by
  rw [pdeQuantumNum, map_sub, map_smul, coeff_sq_zero, coeff_mul_zero, map_sub, map_add,
    map_sub, map_smul, map_smul, coeff_X_mul_psDeriv_zero, coeff_X_sq_mul_psDeriv2_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  ring

private lemma coeff_pdeQuantumNum_one (R : PowerSeries ℂ) :
    coeff 1 (pdeQuantumNum R) = -4 * coeff 0 R * coeff 1 R := by
  rw [pdeQuantumNum, map_sub, map_smul, coeff_sq_one, coeff_mul_one, map_sub, map_sub, map_add,
    map_sub, map_add, map_sub, map_smul, map_smul, map_smul, map_smul,
    coeff_X_mul_psDeriv_zero, coeff_X_mul_psDeriv_one,
    coeff_X_sq_mul_psDeriv2_zero, coeff_X_sq_mul_psDeriv2_one]
  simp only [smul_eq_mul]
  ring

private lemma coeff_pdeQuantumNum_two (R : PowerSeries ℂ) :
    coeff 2 (pdeQuantumNum R) = -6 * coeff 0 R * coeff 2 R := by
  rw [pdeQuantumNum, map_sub, map_smul, coeff_sq_two, coeff_mul_two]
  simp only [map_sub, map_add, map_smul, smul_eq_mul,
    coeff_X_mul_psDeriv_zero, coeff_X_mul_psDeriv_one, coeff_X_mul_psDeriv_two,
    coeff_X_sq_mul_psDeriv2_zero, coeff_X_sq_mul_psDeriv2_one, coeff_X_sq_mul_psDeriv2_two]
  ring

private lemma coeff_pdeQuantumNum_three (R : PowerSeries ℂ) :
    coeff 3 (pdeQuantumNum R) = -12 * coeff 0 R * coeff 3 R := by
  rw [pdeQuantumNum, map_sub, map_smul, coeff_sq_three, coeff_mul_three]
  simp only [map_sub, map_add, map_smul, smul_eq_mul,
    coeff_X_mul_psDeriv_zero, coeff_X_mul_psDeriv_one, coeff_X_mul_psDeriv_two,
    coeff_X_mul_psDeriv_three, coeff_X_sq_mul_psDeriv2_zero, coeff_X_sq_mul_psDeriv2_one,
    coeff_X_sq_mul_psDeriv2_two, coeff_X_sq_mul_psDeriv2_three]
  ring

private lemma coeff_E1_zero (δ w : ℂ) (R Rt U : PowerSeries ℂ) :
    coeff 0 (pdeE1Op δ w R Rt U) =
      -2 * (coeff 0 R * coeff 0 U + (1 / 2 : ℂ) * δ * coeff 0 R ^ 2) := by
  rw [pdeE1Op, map_add, coeff_X_mul_zero, map_sub, coeff_X_mul_psDeriv_zero, map_smul,
    map_add, coeff_mul_zero, map_smul, coeff_sq_zero]
  simp only [smul_eq_mul]
  ring

private lemma coeff_E1_one (δ w : ℂ) (R Rt U : PowerSeries ℂ) :
    coeff 1 (pdeE1Op δ w R Rt U) =
      w * coeff 0 R -
        (coeff 0 R * coeff 1 U + coeff 1 R * coeff 0 U + δ * coeff 0 R * coeff 1 R) := by
  rw [pdeE1Op, map_add, coeff_X_mul_succ, map_add, coeff_X_mul_zero, map_smul, map_sub,
    coeff_X_mul_psDeriv_zero, map_sub, coeff_X_mul_psDeriv_one, map_smul,
    map_add, coeff_mul_one, map_smul, coeff_sq_one]
  simp only [smul_eq_mul]
  ring

private lemma coeff_E1_two (δ w : ℂ) (R Rt U : PowerSeries ℂ) :
    coeff 2 (pdeE1Op δ w R Rt U) = coeff 0 Rt := by
  rw [pdeE1Op, map_add, coeff_X_mul_succ, map_add, coeff_X_mul_succ, map_smul, map_sub,
    coeff_X_mul_psDeriv_one, map_sub, coeff_X_mul_psDeriv_two, map_smul]
  simp only [smul_eq_mul]
  ring

private lemma coeff_E1_three (δ w : ℂ) (R Rt U : PowerSeries ℂ) :
    coeff 3 (pdeE1Op δ w R Rt U) =
      coeff 1 Rt - w * coeff 2 R +
        (coeff 0 R * coeff 3 U + coeff 1 R * coeff 2 U + coeff 2 R * coeff 1 U +
          coeff 3 R * coeff 0 U + δ * (coeff 0 R * coeff 3 R + coeff 1 R * coeff 2 R)) := by
  rw [pdeE1Op, map_add, coeff_X_mul_succ, map_add, coeff_X_mul_succ, map_smul, map_sub,
    coeff_X_mul_psDeriv_two, map_sub, coeff_X_mul_psDeriv_three, map_smul,
    map_add, coeff_mul_three, map_smul, coeff_sq_three]
  simp only [smul_eq_mul]
  ring

private noncomputable def pdeE2Inner (δ w : ℂ) (R U Ut : PowerSeries ℂ) : PowerSeries ℂ :=
  let G₂ : PowerSeries ℂ := (1 / 2 : ℂ) • U ^ 2 + X * R + δ • (R * U)
  X * (X * Ut + w • (U - X * psDeriv U)) + (X * psDeriv G₂ - (2 : ℂ) • G₂)

private noncomputable def pdeE2Quantum (R : PowerSeries ℂ) : PowerSeries ℂ :=
  let NQ : PowerSeries ℂ := pdeQuantumNum R
  X * (psDeriv NQ * R - (2 : ℂ) • (NQ * psDeriv R)) - (2 : ℂ) • (NQ * R)

private lemma pdeE2Op_eq (δ w : ℂ) (R U Ut : PowerSeries ℂ) :
    pdeE2Op δ w R U Ut = (8 : ℂ) • (R ^ 3 * pdeE2Inner δ w R U Ut) + pdeE2Quantum R :=
  rfl

private lemma coeff_E2Inner_zero (δ w : ℂ) (R U Ut : PowerSeries ℂ) :
    coeff 0 (pdeE2Inner δ w R U Ut) =
      -2 * ((1 / 2 : ℂ) * coeff 0 U ^ 2 + δ * coeff 0 R * coeff 0 U) := by
  rw [pdeE2Inner, map_add, coeff_X_mul_zero, map_sub, coeff_X_mul_psDeriv_zero, map_smul,
    map_add, map_add, map_smul, coeff_sq_zero, coeff_X_mul_zero, map_smul, coeff_mul_zero]
  simp only [smul_eq_mul]
  ring

private lemma coeff_E2Inner_one (δ w : ℂ) (R U Ut : PowerSeries ℂ) :
    coeff 1 (pdeE2Inner δ w R U Ut) =
      w * coeff 0 U -
        (coeff 0 U * coeff 1 U + coeff 0 R +
          δ * (coeff 0 R * coeff 1 U + coeff 1 R * coeff 0 U)) := by
  rw [pdeE2Inner, map_add, coeff_X_mul_succ, map_add, coeff_X_mul_zero, map_smul, map_sub,
    coeff_X_mul_psDeriv_zero, map_sub, coeff_X_mul_psDeriv_one, map_smul,
    map_add, map_add, map_smul, coeff_sq_one, coeff_X_mul_succ, map_smul, coeff_mul_one]
  simp only [smul_eq_mul]
  ring

private lemma coeff_E2Inner_two (δ w : ℂ) (R U Ut : PowerSeries ℂ) :
    coeff 2 (pdeE2Inner δ w R U Ut) = coeff 0 Ut := by
  rw [pdeE2Inner, map_add, coeff_X_mul_succ, map_add, coeff_X_mul_succ, map_smul, map_sub,
    coeff_X_mul_psDeriv_one, map_sub, coeff_X_mul_psDeriv_two, map_smul]
  simp only [smul_eq_mul]
  ring

private lemma coeff_E2Inner_three (δ w : ℂ) (R U Ut : PowerSeries ℂ) :
    coeff 3 (pdeE2Inner δ w R U Ut) =
      coeff 1 Ut - w * coeff 2 U +
        (coeff 0 U * coeff 3 U + coeff 1 U * coeff 2 U + coeff 2 R +
          δ * (coeff 0 R * coeff 3 U + coeff 1 R * coeff 2 U +
            coeff 2 R * coeff 1 U + coeff 3 R * coeff 0 U)) := by
  rw [pdeE2Inner, map_add, coeff_X_mul_succ, map_add, coeff_X_mul_succ, map_smul, map_sub,
    coeff_X_mul_psDeriv_two, map_sub, coeff_X_mul_psDeriv_three, map_smul,
    map_add, map_add, map_smul, coeff_sq_three, coeff_X_mul_succ, map_smul, coeff_mul_three]
  simp only [smul_eq_mul]
  ring

private lemma coeff_E2Quantum_zero (R : PowerSeries ℂ) :
    coeff 0 (pdeE2Quantum R) = 6 * coeff 0 R ^ 3 := by
  rw [pdeE2Quantum, map_sub, coeff_X_mul_zero, map_smul, coeff_mul_zero, coeff_pdeQuantumNum_zero]
  simp only [smul_eq_mul]
  ring

private lemma coeff_E2Quantum_one (R : PowerSeries ℂ) :
    coeff 1 (pdeE2Quantum R) = 16 * coeff 0 R ^ 2 * coeff 1 R := by
  rw [pdeE2Quantum, map_sub, coeff_X_mul_succ, map_sub, coeff_mul_zero, map_smul, coeff_mul_zero,
    map_smul, coeff_mul_one, coeff_psDeriv, coeff_psDeriv,
    coeff_pdeQuantumNum_zero, coeff_pdeQuantumNum_one]
  simp only [smul_eq_mul]
  norm_num
  ring

private lemma coeff_E2Quantum_two (R : PowerSeries ℂ) :
    coeff 2 (pdeE2Quantum R) = 18 * coeff 0 R ^ 2 * coeff 2 R + 12 * coeff 0 R * coeff 1 R ^ 2 := by
  rw [pdeE2Quantum, map_sub, coeff_X_mul_succ, map_sub, coeff_mul_one, map_smul, coeff_mul_one,
    map_smul, coeff_mul_two, coeff_psDeriv, coeff_psDeriv, coeff_psDeriv, coeff_psDeriv,
    coeff_pdeQuantumNum_zero, coeff_pdeQuantumNum_one, coeff_pdeQuantumNum_two]
  simp only [smul_eq_mul]
  norm_num
  ring

private lemma coeff_E2Quantum_three (R : PowerSeries ℂ) :
    coeff 3 (pdeE2Quantum R) =
      12 * coeff 0 R ^ 2 * coeff 3 R + 32 * coeff 0 R * coeff 1 R * coeff 2 R := by
  rw [pdeE2Quantum, map_sub, coeff_X_mul_succ, map_sub, coeff_mul_two, map_smul, coeff_mul_two,
    map_smul, coeff_mul_three, coeff_psDeriv, coeff_psDeriv, coeff_psDeriv, coeff_psDeriv,
    coeff_psDeriv, coeff_psDeriv,
    coeff_pdeQuantumNum_zero, coeff_pdeQuantumNum_one, coeff_pdeQuantumNum_two,
    coeff_pdeQuantumNum_three]
  simp only [smul_eq_mul]
  norm_num
  ring

private lemma coeff_E2_zero (δ w : ℂ) (R U Ut : PowerSeries ℂ) :
    coeff 0 (pdeE2Op δ w R U Ut) =
      8 * coeff 0 R ^ 3 * (-2 * ((1 / 2 : ℂ) * coeff 0 U ^ 2 + δ * coeff 0 R * coeff 0 U)) +
        6 * coeff 0 R ^ 3 := by
  rw [pdeE2Op_eq, map_add, map_smul, coeff_mul_zero, coeff_cube_zero,
    coeff_E2Inner_zero, coeff_E2Quantum_zero, smul_eq_mul]
  ring

private lemma coeff_E2_one (δ w : ℂ) (R U Ut : PowerSeries ℂ) :
    coeff 1 (pdeE2Op δ w R U Ut) =
      8 * coeff 0 R ^ 3 *
          (w * coeff 0 U -
            (coeff 0 U * coeff 1 U + coeff 0 R +
              δ * (coeff 0 R * coeff 1 U + coeff 1 R * coeff 0 U))) +
        24 * coeff 0 R ^ 2 * coeff 1 R *
          (-2 * ((1 / 2 : ℂ) * coeff 0 U ^ 2 + δ * coeff 0 R * coeff 0 U)) +
        16 * coeff 0 R ^ 2 * coeff 1 R := by
  rw [pdeE2Op_eq, map_add, map_smul, coeff_mul_one, coeff_cube_zero, coeff_cube_one,
    coeff_E2Inner_zero, coeff_E2Inner_one, coeff_E2Quantum_one, smul_eq_mul]
  ring

private lemma coeff_E2_two (δ w : ℂ) (R U Ut : PowerSeries ℂ) :
    coeff 2 (pdeE2Op δ w R U Ut) =
      8 * coeff 0 R ^ 3 * coeff 0 Ut +
        24 * coeff 0 R ^ 2 * coeff 1 R *
          (w * coeff 0 U -
            (coeff 0 U * coeff 1 U + coeff 0 R +
              δ * (coeff 0 R * coeff 1 U + coeff 1 R * coeff 0 U))) +
        8 * (3 * coeff 0 R ^ 2 * coeff 2 R + 3 * coeff 0 R * coeff 1 R ^ 2) *
          (-2 * ((1 / 2 : ℂ) * coeff 0 U ^ 2 + δ * coeff 0 R * coeff 0 U)) +
        18 * coeff 0 R ^ 2 * coeff 2 R + 12 * coeff 0 R * coeff 1 R ^ 2 := by
  rw [pdeE2Op_eq, map_add, map_smul, coeff_mul_two, coeff_cube_zero, coeff_cube_one,
    coeff_cube_two, coeff_E2Inner_zero, coeff_E2Inner_one, coeff_E2Inner_two,
    coeff_E2Quantum_two, smul_eq_mul]
  ring

private lemma coeff_E2_three (δ w : ℂ) (R U Ut : PowerSeries ℂ) :
    coeff 3 (pdeE2Op δ w R U Ut) =
      8 * coeff 0 R ^ 3 *
          (coeff 1 Ut - w * coeff 2 U +
            (coeff 0 U * coeff 3 U + coeff 1 U * coeff 2 U + coeff 2 R +
              δ * (coeff 0 R * coeff 3 U + coeff 1 R * coeff 2 U +
                coeff 2 R * coeff 1 U + coeff 3 R * coeff 0 U))) +
        24 * coeff 0 R ^ 2 * coeff 1 R * coeff 0 Ut +
        8 * (3 * coeff 0 R ^ 2 * coeff 2 R + 3 * coeff 0 R * coeff 1 R ^ 2) *
          (w * coeff 0 U -
            (coeff 0 U * coeff 1 U + coeff 0 R +
              δ * (coeff 0 R * coeff 1 U + coeff 1 R * coeff 0 U))) +
        8 * (3 * coeff 0 R ^ 2 * coeff 3 R + 6 * coeff 0 R * coeff 1 R * coeff 2 R +
            coeff 1 R ^ 3) *
          (-2 * ((1 / 2 : ℂ) * coeff 0 U ^ 2 + δ * coeff 0 R * coeff 0 U)) +
        (12 * coeff 0 R ^ 2 * coeff 3 R + 32 * coeff 0 R * coeff 1 R * coeff 2 R) := by
  rw [pdeE2Op_eq, map_add, map_smul, coeff_mul_three, coeff_cube_zero, coeff_cube_one,
    coeff_cube_two, coeff_cube_three, coeff_E2Inner_zero, coeff_E2Inner_one, coeff_E2Inner_two,
    coeff_E2Inner_three, coeff_E2Quantum_three, smul_eq_mul]
  ring

end CoeffHelpers

/-! ### Order 0, Order 1, and Resonance Compatibility Tests at `s = 2` and `s = 3` -/

public section CompatibilityTests

/-- Order-0 vanishing of the cleared first Madelung gCLL equation `(gc.02)` on the leading-order
branch `u₀ = -(1/2) δ ρ₀`. -/
theorem coeff_zero_pdeE1Op {δ w ρ₀ : ℂ} {R Rt U : PowerSeries ℂ}
    (hR0 : coeff 0 R = ρ₀) (hU0 : coeff 0 U = -(1 / 2 : ℂ) * δ * ρ₀) :
    coeff 0 (pdeE1Op δ w R Rt U) = 0 := by
  rw [coeff_E1_zero, hR0, hU0]
  ring

/-- Order-0 vanishing of the cleared second Madelung gCLL equation `(gc.03)` on the leading-order
branch `u₀ = -(1/2) δ ρ₀`, `δ² ρ₀² = -1` (Kruskal normalization `φ_x = 1`). -/
theorem coeff_zero_pdeE2Op {δ w ρ₀ : ℂ} {R U Ut : PowerSeries ℂ}
    (hρ₀ : δ ^ 2 * ρ₀ ^ 2 = -1)
    (hR0 : coeff 0 R = ρ₀) (hU0 : coeff 0 U = -(1 / 2 : ℂ) * δ * ρ₀) :
    coeff 0 (pdeE2Op δ w R U Ut) = 0 := by
  rw [coeff_E2_zero, hR0, hU0]
  linear_combination 6 * ρ₀ ^ 3 * hρ₀

/-- Order-1 vanishing of the cleared first Madelung gCLL equation `(gc.02)` for the unique order-1
coefficients `ρ₁ = (1 + δ w) / δ²` and `u₁ = (1/2) w - 1 / (2 δ)`. -/
theorem coeff_one_pdeE1Op {δ w ρ₀ : ℂ} {R Rt U : PowerSeries ℂ}
    (hδ : δ ≠ 0)
    (hR0 : coeff 0 R = ρ₀) (hU0 : coeff 0 U = -(1 / 2 : ℂ) * δ * ρ₀)
    (hR1 : coeff 1 R = (1 + δ * w) / δ ^ 2)
    (hU1 : coeff 1 U = (1 / 2 : ℂ) * w - 1 / (2 * δ)) :
    coeff 1 (pdeE1Op δ w R Rt U) = 0 := by
  rw [coeff_E1_one, hR0, hU0, hR1, hU1]
  field_simp [hδ]
  ring

/-- Order-1 vanishing of the cleared second Madelung gCLL equation `(gc.03)` for the unique order-1
coefficients `ρ₁ = (1 + δ w) / δ²` and `u₁ = (1/2) w - 1 / (2 δ)`. -/
theorem coeff_one_pdeE2Op {δ w ρ₀ : ℂ} {R U Ut : PowerSeries ℂ}
    (hδ : δ ≠ 0) (hρ₀ : δ ^ 2 * ρ₀ ^ 2 = -1)
    (hR0 : coeff 0 R = ρ₀) (hU0 : coeff 0 U = -(1 / 2 : ℂ) * δ * ρ₀)
    (hR1 : coeff 1 R = (1 + δ * w) / δ ^ 2)
    (hU1 : coeff 1 U = (1 / 2 : ℂ) * w - 1 / (2 * δ)) :
    coeff 1 (pdeE2Op δ w R U Ut) = 0 := by
  rw [coeff_E2_one, hR0, hU0, hR1, hU1]
  have hmul : 2 * δ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ)
  apply mul_left_cancel₀ hmul
  calc
    2 * δ ^ 2 * _ = (32 * ρ₀ ^ 2 + 32 * δ * w * ρ₀ ^ 2) * (δ ^ 2 * ρ₀ ^ 2 + 1) := by
      field_simp [hδ]; ring
    _ = 2 * δ ^ 2 * 0 := by
      linear_combination (32 * ρ₀ ^ 2 + 32 * δ * w * ρ₀ ^ 2) * hρ₀

/-- Uniqueness of the order-1 coefficients `(ρ₁, u₁)`: on the leading-order branch
`u₀ = -(1/2) δ ρ₀`, `δ² ρ₀² = -1` with `δ ≠ 0`, vanishing of both order-1 PDE equations holds if
and only if `coeff 1 R = (1 + δ w) / δ²` and `coeff 1 U = (1/2) w - 1 / (2 δ)`. -/
theorem coeff_one_unique {δ w ρ₀ : ℂ} {R Rt U Ut : PowerSeries ℂ}
    (hδ : δ ≠ 0) (hρ₀ : δ ^ 2 * ρ₀ ^ 2 = -1)
    (hR0 : coeff 0 R = ρ₀) (hU0 : coeff 0 U = -(1 / 2 : ℂ) * δ * ρ₀) :
    (coeff 1 (pdeE1Op δ w R Rt U) = 0 ∧ coeff 1 (pdeE2Op δ w R U Ut) = 0) ↔
      (coeff 1 R = (1 + δ * w) / δ ^ 2 ∧ coeff 1 U = (1 / 2 : ℂ) * w - 1 / (2 * δ)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hρ₀_ne : ρ₀ ≠ 0 := by
      intro hz; rw [hz] at hρ₀; norm_num at hρ₀
    rw [coeff_E1_one, hR0, hU0] at h1
    rw [coeff_E2_one, hR0, hU0] at h2
    have h1' : w - coeff 1 U - (1 / 2 : ℂ) * δ * coeff 1 R = 0 := by
      have hfac : ρ₀ * (w - coeff 1 U - (1 / 2 : ℂ) * δ * coeff 1 R) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.mp hfac).resolve_left hρ₀_ne
    have h2' : 6 * δ ^ 2 * coeff 1 R - 4 * δ * coeff 1 U - 4 * δ * w - 8 = 0 := by
      have hpol :
          δ ^ 4 * (8 * ρ₀ ^ 3 *
              (w * (-(1 / 2 : ℂ) * δ * ρ₀) -
                (-(1 / 2 : ℂ) * δ * ρ₀ * coeff 1 U + ρ₀ +
                  δ * (ρ₀ * coeff 1 U + coeff 1 R * (-(1 / 2 : ℂ) * δ * ρ₀)))) +
            24 * ρ₀ ^ 2 * coeff 1 R *
              (-2 * ((1 / 2 : ℂ) * (-(1 / 2 : ℂ) * δ * ρ₀) ^ 2 +
                δ * ρ₀ * (-(1 / 2 : ℂ) * δ * ρ₀))) +
            16 * ρ₀ ^ 2 * coeff 1 R) =
          6 * δ ^ 2 * coeff 1 R - 4 * δ * coeff 1 U - 4 * δ * w - 8 := by
        linear_combination
          (8 + 4 * δ * coeff 1 U + 4 * δ * w - 6 * δ ^ 2 * coeff 1 R - 8 * δ ^ 2 * ρ₀ ^ 2 -
            4 * δ ^ 3 * ρ₀ ^ 2 * coeff 1 U - 4 * δ ^ 3 * w * ρ₀ ^ 2 +
            22 * δ ^ 4 * ρ₀ ^ 2 * coeff 1 R) * hρ₀
      rw [← hpol, h2, mul_zero]
    have hR1 : coeff 1 R = (1 + δ * w) / δ ^ 2 := by
      have hlin : 8 * δ ^ 2 * coeff 1 R - 8 * (1 + δ * w) = 0 := by
        linear_combination h2' - 4 * δ * h1'
      field_simp [hδ]; linear_combination (1 / 8 : ℂ) * hlin
    have hU1 : coeff 1 U = (1 / 2 : ℂ) * w - 1 / (2 * δ) := by
      rw [hR1] at h1'; field_simp [hδ] at h1' ⊢; linear_combination -h1'
    exact ⟨hR1, hU1⟩
  · rintro ⟨hR1, hU1⟩
    exact ⟨coeff_one_pdeE1Op hδ hR0 hU0 hR1 hU1, coeff_one_pdeE2Op hδ hρ₀ hR0 hU0 hR1 hU1⟩

/-- Double-resonance `s = 2` compatibility test for the first Madelung gCLL equation `(gc.02)`:
with `coeff 0 Rt = 0` (since `ρ₀` is independent of `t` in Kruskal coordinates), `coeff 2 (pdeE1Op)`
vanishes identically for arbitrary `ρ₂ = coeff 2 R` and `u₂ = coeff 2 U`. -/
theorem coeff_two_pdeE1Op {δ w : ℂ} {R Rt U : PowerSeries ℂ}
    (hRt0 : coeff 0 Rt = 0) :
    coeff 2 (pdeE1Op δ w R Rt U) = 0 := by
  rw [coeff_E1_two, hRt0]

/-- Double-resonance `s = 2` compatibility test for the second Madelung gCLL equation `(gc.03)`:
on the order-0 and order-1 solution branch with `coeff 0 Ut = 0`, `coeff 2 (pdeE2Op)` vanishes
identically for arbitrary `ρ₂ = coeff 2 R` and `u₂ = coeff 2 U`. -/
theorem coeff_two_pdeE2Op {δ w ρ₀ : ℂ} {R U Ut : PowerSeries ℂ}
    (hδ : δ ≠ 0) (hρ₀ : δ ^ 2 * ρ₀ ^ 2 = -1)
    (hR0 : coeff 0 R = ρ₀) (hU0 : coeff 0 U = -(1 / 2 : ℂ) * δ * ρ₀)
    (hR1 : coeff 1 R = (1 + δ * w) / δ ^ 2)
    (hU1 : coeff 1 U = (1 / 2 : ℂ) * w - 1 / (2 * δ))
    (hUt0 : coeff 0 Ut = 0) :
    coeff 2 (pdeE2Op δ w R U Ut) = 0 := by
  rw [coeff_E2_two, hR0, hU0, hR1, hU1, hUt0]
  have hmul : 2 * δ ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hδ)
  apply mul_left_cancel₀ hmul
  calc
    2 * δ ^ 6 * _ =
        (24 * δ ^ 2 * ρ₀ + 48 * δ ^ 3 * w * ρ₀ + 24 * δ ^ 4 * w ^ 2 * ρ₀ +
          36 * δ ^ 6 * ρ₀ ^ 2 * coeff 2 R) * (δ ^ 2 * ρ₀ ^ 2 + 1) := by
      field_simp [hδ]; ring
    _ = 2 * δ ^ 6 * 0 := by
      linear_combination
        (24 * δ ^ 2 * ρ₀ + 48 * δ ^ 3 * w * ρ₀ + 24 * δ ^ 4 * w ^ 2 * ρ₀ +
          36 * δ ^ 6 * ρ₀ ^ 2 * coeff 2 R) * hρ₀

/-- Resonance `s = 3` solution of the first Madelung gCLL equation `(gc.02)`: setting
`coeff 3 U = pdeU3 δ w w' ρ₀ (coeff 2 R) (coeff 2 U) (coeff 3 R)` solves `coeff 3 (pdeE1Op) = 0`
identically for arbitrary `ρ₂`, `u₂`, `ρ₃`. -/
theorem coeff_three_pdeE1Op {δ w w' ρ₀ : ℂ} {R Rt U : PowerSeries ℂ}
    (hδ : δ ≠ 0) (hρ₀ : δ ^ 2 * ρ₀ ^ 2 = -1)
    (hR0 : coeff 0 R = ρ₀) (hU0 : coeff 0 U = -(1 / 2 : ℂ) * δ * ρ₀)
    (hR1 : coeff 1 R = (1 + δ * w) / δ ^ 2)
    (hU1 : coeff 1 U = (1 / 2 : ℂ) * w - 1 / (2 * δ))
    (hRt1 : coeff 1 Rt = w' / δ)
    (hU3 : coeff 3 U = pdeU3 δ w w' ρ₀ (coeff 2 R) (coeff 2 U) (coeff 3 R)) :
    coeff 3 (pdeE1Op δ w R Rt U) = 0 := by
  rw [coeff_E1_three, hR0, hU0, hR1, hU1, hRt1, hU3, pdeU3]
  field_simp [hδ]
  linear_combination
    (2 * (1 + δ * w) * coeff 2 U + δ * (1 + δ * w) * coeff 2 R + 2 * δ * w') * hρ₀

/-- Uniqueness of `u₃` at resonance `s = 3`: given arbitrary `ρ₂`, `u₂`, and `ρ₃`, the order-3
equation `coeff 3 (pdeE1Op) = 0` holds if and only if
`coeff 3 U = pdeU3 δ w w' ρ₀ (coeff 2 R) (coeff 2 U) (coeff 3 R)`. -/
theorem coeff_three_pdeE1Op_iff {δ w w' ρ₀ : ℂ} {R Rt U : PowerSeries ℂ}
    (hδ : δ ≠ 0) (hρ₀ : δ ^ 2 * ρ₀ ^ 2 = -1)
    (hR0 : coeff 0 R = ρ₀) (hU0 : coeff 0 U = -(1 / 2 : ℂ) * δ * ρ₀)
    (hR1 : coeff 1 R = (1 + δ * w) / δ ^ 2)
    (hU1 : coeff 1 U = (1 / 2 : ℂ) * w - 1 / (2 * δ))
    (hRt1 : coeff 1 Rt = w' / δ) :
    coeff 3 (pdeE1Op δ w R Rt U) = 0 ↔
      coeff 3 U = pdeU3 δ w w' ρ₀ (coeff 2 R) (coeff 2 U) (coeff 3 R) := by
  constructor
  · intro h
    have hρ₀_ne : ρ₀ ≠ 0 := by
      intro hz; rw [hz] at hρ₀; norm_num at hρ₀
    rw [coeff_E1_three, hR0, hU0, hR1, hU1, hRt1] at h
    have hdiff : ρ₀ * (coeff 3 U - pdeU3 δ w w' ρ₀ (coeff 2 R) (coeff 2 U) (coeff 3 R)) = 0 := by
      rw [pdeU3]
      have hmul : 2 * δ ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ)
      apply mul_left_cancel₀ hmul
      calc
        2 * δ ^ 2 * _ =
            2 * δ ^ 2 *
              (w' / δ - w * coeff 2 R +
                (ρ₀ * coeff 3 U + (1 + δ * w) / δ ^ 2 * coeff 2 U +
                  coeff 2 R * ((1 / 2 : ℂ) * w - 1 / (2 * δ)) +
                  coeff 3 R * (-(1 / 2 : ℂ) * δ * ρ₀) +
                  δ * (ρ₀ * coeff 3 R + (1 + δ * w) / δ ^ 2 * coeff 2 R))) -
            (2 * (1 + δ * w) * coeff 2 U + δ * (1 + δ * w) * coeff 2 R + 2 * δ * w') *
              (δ ^ 2 * ρ₀ ^ 2 + 1) := by
          field_simp [hδ]; ring
        _ = 2 * δ ^ 2 * 0 := by
          rw [h]
          linear_combination
            -(2 * (1 + δ * w) * coeff 2 U + δ * (1 + δ * w) * coeff 2 R + 2 * δ * w') * hρ₀
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hρ₀_ne)
  · exact coeff_three_pdeE1Op hδ hρ₀ hR0 hU0 hR1 hU1 hRt1

/-- Resonance `s = 3` compatibility test for the second Madelung gCLL equation `(gc.03)`:
with `coeff 3 U = pdeU3 δ w w' ρ₀ (coeff 2 R) (coeff 2 U) (coeff 3 R)`, `coeff 0 Ut = 0`, and
`coeff 1 Ut = w' / 2` (the time derivative of `u₁ = w / 2 - 1 / (2 δ)`), `coeff 3 (pdeE2Op)`
vanishes identically for arbitrary `ρ₂ = coeff 2 R`, `u₂ = coeff 2 U`, and `ρ₃ = coeff 3 R`. -/
theorem coeff_three_pdeE2Op {δ w w' ρ₀ : ℂ} {R U Ut : PowerSeries ℂ}
    (hδ : δ ≠ 0) (hρ₀ : δ ^ 2 * ρ₀ ^ 2 = -1)
    (hR0 : coeff 0 R = ρ₀) (hU0 : coeff 0 U = -(1 / 2 : ℂ) * δ * ρ₀)
    (hR1 : coeff 1 R = (1 + δ * w) / δ ^ 2)
    (hU1 : coeff 1 U = (1 / 2 : ℂ) * w - 1 / (2 * δ))
    (hUt0 : coeff 0 Ut = 0) (hUt1 : coeff 1 Ut = w' / 2)
    (hU3 : coeff 3 U = pdeU3 δ w w' ρ₀ (coeff 2 R) (coeff 2 U) (coeff 3 R)) :
    coeff 3 (pdeE2Op δ w R U Ut) = 0 := by
  rw [coeff_E2_three, hR0, hU0, hR1, hU1, hUt0, hUt1, hU3, pdeU3]
  have hmul : 2 * δ ^ 6 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hδ)
  apply mul_left_cancel₀ hmul
  set r2 := coeff 2 R
  set u2 := coeff 2 U
  set r3 := coeff 3 R
  calc
    2 * δ ^ 6 * _ =
        (64 * δ ^ 4 * ρ₀ * r2 + 8 * δ ^ 5 * ρ₀ ^ 3 * u2 + 64 * δ ^ 5 * w * ρ₀ * r2 +
          24 * δ ^ 6 * ρ₀ ^ 2 * r3 + 4 * δ ^ 6 * ρ₀ ^ 3 * r2 + 8 * δ ^ 6 * w' * ρ₀ ^ 3 +
          8 * δ ^ 6 * w * ρ₀ ^ 3 * u2 + 4 * δ ^ 7 * w * ρ₀ ^ 3 * r2) *
          (δ ^ 2 * ρ₀ ^ 2 + 1) := by
      field_simp [hδ]; ring
    _ = 2 * δ ^ 6 * 0 := by
      linear_combination
        (64 * δ ^ 4 * ρ₀ * r2 + 8 * δ ^ 5 * ρ₀ ^ 3 * u2 + 64 * δ ^ 5 * w * ρ₀ * r2 +
          24 * δ ^ 6 * ρ₀ ^ 2 * r3 + 4 * δ ^ 6 * ρ₀ ^ 3 * r2 + 8 * δ ^ 6 * w' * ρ₀ ^ 3 +
          8 * δ ^ 6 * w * ρ₀ ^ 3 * u2 + 4 * δ ^ 7 * w * ρ₀ ^ 3 * r2) * hρ₀

end CompatibilityTests

end Papers.arxiv_2109_02060
