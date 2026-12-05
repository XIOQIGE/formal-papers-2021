module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: María Ángeles García-Ferrero, David
   Gómez-Ullate, Robert Milson, and James Munday, "Exceptional Gegenbauer polynomials via
   isospectral deformation", arXiv:2110.04059 (v1), https://arxiv.org/abs/2110.04059.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiHilbertBasis
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux
public import PaperLib.FieldTheory.RatFunc.Derivative
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix Construction and Schur-Complement Equivalence for Second-Kind Gegenbauer Polynomials

Develops the algebraic matrix construction, permutation invariance, multi-step confluent Darboux
recursion, and Schur-complement equivalence (`Proposition 5.9`) for exceptional Gegenbauer
polynomials of the second kind associated with a positive half-integer parameter `α ∈ ℕ + 1/2`.

## Main declarations

* `IsPosHalfInt`, `isPosHalfInt_iff`, `IsPosHalfInt.pos`, `IsPosHalfInt.gt_neg_half`,
  `IsPosHalfInt.cast_floor_sub_half`, `isPosHalfInt_half`, `isPosHalfInt_three_halves`.
* `gegenbauerWeightPoly`, `gegenbauerWeightPoly_def`, `eval_gegenbauerWeightPoly_eq_rpow`,
  `gegenbauerAntiderivPoly`, `gegenbauerAntiderivPoly_def`, `gegenbauerAntiderivPoly_comm`,
  `eval_neg_one_gegenbauerAntiderivPoly`, `derivative_gegenbauerAntiderivPoly`,
  `eval_gegenbauerAntiderivPoly_eq_intervalIntegral`, `eval_one_gegenbauerAntiderivPoly`.
* `gegenbauerRMatrix`, `gegenbauerTauPoly`, `eval_neg_one_gegenbauerTauPoly`,
  `gegenbauerTauPoly_ne_zero`, `gegenbauerQVec`, `map_gegenbauerQVec_eq_det_smul_inv_mulVec`,
  `secondKindGegenbauerPoly`, `eval_neg_one_secondKindGegenbauerPoly`,
  `secondKindGegenbauerPoly_ne_zero`, `gegenbauerQVec_snoc_last_eq`,
  `gegenbauerTauPoly_comp_perm`, `gegenbauerQVec_comp_perm`,
  `secondKindGegenbauerPoly_comp_perm`.
* `gegenbauerRecRho`, `gegenbauerRecTau`, `gegenbauerRecPi`, `gegenbauerRecRho_eq_schur`,
  `algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau`,
  `algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi`.

## Source correspondence

* `arxiv-xgegen.tex` (`arXiv:2110.04059v1`):
  - `\label{eq:Rijdef}`: `IsPosHalfInt`, `gegenbauerWeightPoly`, `gegenbauerAntiderivPoly`,
    `eval_gegenbauerAntiderivPoly_eq_intervalIntegral`, `eval_one_gegenbauerAntiderivPoly`.
  - `\label{eq:cRalkl}`, `\label{eq:Cmidef}`:
    `gegenbauerRMatrix`, `gegenbauerTauPoly`, `gegenbauerQVec`,
    `map_gegenbauerQVec_eq_det_smul_inv_mulVec`, `secondKindGegenbauerPoly`,
    `gegenbauerQVec_snoc_last_eq`, `gegenbauerTauPoly_comp_perm`,
    `gegenbauerQVec_comp_perm`, `secondKindGegenbauerPoly_comp_perm`.
  - `\label{eq:taurec}`, `\label{eq:tpp}`: `gegenbauerRecTau`, `gegenbauerRecPi`,
    `gegenbauerRecRho`, `gegenbauerRecRho_eq_schur`,
    `algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau`,
    `algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi`.

## Formalization Notes

None in this module (see `SecondKindDegrees.lean` and `README.md#formalization-notes` for
`\label{prop:degPtau}`).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2110_04059

/-! ### Section 1: Positive half-integers and polynomial antiderivatives -/

/-- A real parameter `α` is a positive half-integer (`α ∈ ℕ + 1/2`) if `α = k + 1/2` for some
natural number `k`. -/
def IsPosHalfInt (α : ℝ) : Prop :=
  ∃ k : ℕ, α = (k : ℝ) + 1 / 2

@[simp, grind =]
theorem isPosHalfInt_iff {α : ℝ} :
    IsPosHalfInt α ↔ ∃ k : ℕ, α = (k : ℝ) + 1 / 2 := by
  rfl

/-- Every positive half-integer is strictly positive. -/
theorem IsPosHalfInt.pos {α : ℝ} (hα : IsPosHalfInt α) : 0 < α := by
  rcases hα with ⟨k, rfl⟩
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Every positive half-integer satisfies `-1 / 2 < α`. -/
theorem IsPosHalfInt.gt_neg_half {α : ℝ} (hα : IsPosHalfInt α) : -1 / 2 < α := by
  linarith [hα.pos]

/-- For a positive half-integer `α`, the natural floor `⌊α - 1 / 2⌋₊` casts back to `α - 1 / 2`. -/
theorem IsPosHalfInt.cast_floor_sub_half {α : ℝ} (hα : IsPosHalfInt α) :
    (⌊α - 1 / 2⌋₊ : ℝ) = α - 1 / 2 := by
  rcases hα with ⟨k, rfl⟩
  have hk : (k : ℝ) + 1 / 2 - 1 / 2 = (k : ℝ) := by ring
  rw [hk, Nat.floor_natCast]

/-- Concrete witness: `1 / 2` is a positive half-integer (`k = 0`). -/
theorem isPosHalfInt_half : IsPosHalfInt (1 / 2) :=
  ⟨0, by norm_num⟩

/-- Concrete witness: `3 / 2` is a positive half-integer (`k = 1`). -/
theorem isPosHalfInt_three_halves : IsPosHalfInt (3 / 2) :=
  ⟨1, by norm_num⟩

/-- Polynomial ultraspherical weight `(1 - X^2) ^ ⌊α - 1 / 2⌋₊` in `ℝ[X]`, which coincides with the
classical Gegenbauer weight `(1 - z^2) ^ (α - 1 / 2)` when `α` is a positive half-integer. -/
noncomputable def gegenbauerWeightPoly (α : ℝ) : ℝ[X] :=
  (1 - X ^ 2) ^ ⌊α - 1 / 2⌋₊

/-- Definitional expansion of `gegenbauerWeightPoly`. -/
theorem gegenbauerWeightPoly_def (α : ℝ) :
    gegenbauerWeightPoly α = (1 - X ^ 2) ^ ⌊α - 1 / 2⌋₊ := by
  rfl

@[simp, grind =]
theorem eval_gegenbauerWeightPoly (α : ℝ) (z : ℝ) :
    (gegenbauerWeightPoly α).eval z = (1 - z ^ 2) ^ ⌊α - 1 / 2⌋₊ := by
  simp [gegenbauerWeightPoly_def]

/-- When `α` is a positive half-integer, evaluating `gegenbauerWeightPoly α` at any real point `z`
equals the real power `(1 - z^2) ^ (α - 1 / 2)`. -/
theorem eval_gegenbauerWeightPoly_eq_rpow {α : ℝ} (hα : IsPosHalfInt α) (z : ℝ) :
    (gegenbauerWeightPoly α).eval z = (1 - z ^ 2) ^ (α - 1 / 2) := by
  rw [eval_gegenbauerWeightPoly, ← Real.rpow_natCast, hα.cast_floor_sub_half]

/-- Formal polynomial antiderivative `ρ_{i, j}^{(α)}(X) ∈ ℝ[X]` of
`C_i^{(α)}(X) C_j^{(α)}(X) (1 - X^2)^{⌊α - 1/2⌋₊}` normalized to vanish at `X = -1`. -/
noncomputable def gegenbauerAntiderivPoly (α : ℝ) (i j : ℕ) : ℝ[X] :=
  let F := polyAntideriv (gegenbauerPoly ℝ α i * gegenbauerPoly ℝ α j * gegenbauerWeightPoly α)
  F - C (F.eval (-1))

/-- Definitional expansion of `gegenbauerAntiderivPoly`. -/
theorem gegenbauerAntiderivPoly_def (α : ℝ) (i j : ℕ) :
    gegenbauerAntiderivPoly α i j =
      let F := polyAntideriv (gegenbauerPoly ℝ α i * gegenbauerPoly ℝ α j * gegenbauerWeightPoly α)
      F - C (F.eval (-1)) := by
  rfl

/-- Symmetry of `gegenbauerAntiderivPoly` in the degree indices `i` and `j`. -/
theorem gegenbauerAntiderivPoly_comm (α : ℝ) (i j : ℕ) :
    gegenbauerAntiderivPoly α i j = gegenbauerAntiderivPoly α j i := by
  simp only [gegenbauerAntiderivPoly_def, mul_comm (gegenbauerPoly ℝ α i)]

@[simp, grind =]
theorem eval_neg_one_gegenbauerAntiderivPoly (α : ℝ) (i j : ℕ) :
    (gegenbauerAntiderivPoly α i j).eval (-1) = 0 := by
  simp [gegenbauerAntiderivPoly_def]

@[simp, grind =]
theorem derivative_gegenbauerAntiderivPoly (α : ℝ) (i j : ℕ) :
    (gegenbauerAntiderivPoly α i j).derivative =
      gegenbauerPoly ℝ α i * gegenbauerPoly ℝ α j * gegenbauerWeightPoly α := by
  simp [gegenbauerAntiderivPoly_def]

/-- When `α` is a positive half-integer, `gegenbauerAntiderivPoly α i j` evaluated at `z` equals
the definite integral `∫ u in -1..z, C_i^{(α)}(u) C_j^{(α)}(u) (1 - u^2)^{α - 1/2}`. -/
theorem eval_gegenbauerAntiderivPoly_eq_intervalIntegral {α : ℝ} (hα : IsPosHalfInt α)
    (i j : ℕ) (z : ℝ) :
    (gegenbauerAntiderivPoly α i j).eval z =
      ∫ u in (-1 : ℝ)..z,
        (gegenbauerPoly ℝ α i).eval u * (gegenbauerPoly ℝ α j).eval u *
          (1 - u ^ 2) ^ (α - 1 / 2) := by
  set P := gegenbauerAntiderivPoly α i j
  have hderiv : ∀ u ∈ uIcc (-1 : ℝ) z,
      HasDerivAt (fun x ↦ P.eval x)
        ((gegenbauerPoly ℝ α i).eval u * (gegenbauerPoly ℝ α j).eval u *
          (1 - u ^ 2) ^ (α - 1 / 2)) u := by
    intro u _
    have hd := P.hasDerivAt u
    rwa [derivative_gegenbauerAntiderivPoly, eval_mul, eval_mul,
      eval_gegenbauerWeightPoly_eq_rpow hα] at hd
  have hint : IntervalIntegrable
      (fun u ↦ (gegenbauerPoly ℝ α i).eval u * (gegenbauerPoly ℝ α j).eval u *
        (1 - u ^ 2) ^ (α - 1 / 2)) volume (-1 : ℝ) z := by
    have hfun : (fun u ↦ (gegenbauerPoly ℝ α i).eval u * (gegenbauerPoly ℝ α j).eval u *
        (1 - u ^ 2) ^ (α - 1 / 2)) = fun u ↦ P.derivative.eval u := by
      ext u
      rw [derivative_gegenbauerAntiderivPoly, eval_mul, eval_mul,
        eval_gegenbauerWeightPoly_eq_rpow hα]
    rw [hfun]
    exact P.derivative.continuous.intervalIntegrable (-1 : ℝ) z
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [eval_neg_one_gegenbauerAntiderivPoly, sub_zero] at hftc
  exact hftc.symm

/-- Orthogonality evaluation at the right endpoint `z = 1` for a positive half-integer `α`:
`(gegenbauerAntiderivPoly α i j).eval 1` equals `gegenbauerNormSq α i` if `i = j` and `0`
otherwise. -/
theorem eval_one_gegenbauerAntiderivPoly {α : ℝ} (hα : IsPosHalfInt α) (i j : ℕ) :
    (gegenbauerAntiderivPoly α i j).eval 1 =
      if i = j then gegenbauerNormSq α i else 0 := by
  rw [eval_gegenbauerAntiderivPoly_eq_intervalIntegral hα]
  split_ifs with hij
  · subst hij
    rw [gegenbauerNormSq_def]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring
  · rw [← integral_gegenbauerPoly_mul_eq_zero hα.pos hij]
    exact intervalIntegral.integral_congr fun u _ ↦ by ring

/-! ### Section 2: Matrix construction of `τ`, `Q`, and second-kind polynomials -/

/-- The `n × n` polynomial matrix `ℛ_{m}^{(α)}(X; t)` with `(k, ℓ)` entry
`δ_{k, ℓ} + t_ℓ * ρ_{m_k, m_ℓ}^{(α)}(X)`. -/
noncomputable def gegenbauerRMatrix (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ[X] :=
  Matrix.of fun k ℓ ↦ (if k = ℓ then 1 else 0) + C (t ℓ) * gegenbauerAntiderivPoly α (m k) (m ℓ)

/-- Definitional expansion of `gegenbauerRMatrix`. -/
theorem gegenbauerRMatrix_def (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    gegenbauerRMatrix α m t =
      Matrix.of fun k ℓ ↦
        (if k = ℓ then 1 else 0) + C (t ℓ) * gegenbauerAntiderivPoly α (m k) (m ℓ) := by
  rfl

@[simp, grind =]
theorem gegenbauerRMatrix_apply (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (k ℓ : Fin n) :
    gegenbauerRMatrix α m t k ℓ =
      (if k = ℓ then 1 else 0) + C (t ℓ) * gegenbauerAntiderivPoly α (m k) (m ℓ) := by
  rfl

theorem map_evalRingHom_neg_one_gegenbauerRMatrix (α : ℝ) {n : ℕ} (m : Fin n → ℕ)
    (t : Fin n → ℝ) :
    (evalRingHom (-1 : ℝ)).mapMatrix (gegenbauerRMatrix α m t) = 1 := by
  ext k ℓ
  by_cases hk : k = ℓ <;> simp [hk, Matrix.one_apply]

@[simp]
theorem gegenbauerRMatrix_zero_params (α : ℝ) {n : ℕ} (m : Fin n → ℕ) :
    gegenbauerRMatrix α m 0 = 1 := by
  ext k ℓ
  simp [Matrix.one_apply]

/-- The Wronskian-type polynomial determinant `τ_{m}^{(α)}(X; t) = det ℛ_{m}^{(α)}(X; t)`. -/
noncomputable def gegenbauerTauPoly (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) : ℝ[X] :=
  (gegenbauerRMatrix α m t).det

/-- Definitional expansion of `gegenbauerTauPoly`. -/
theorem gegenbauerTauPoly_def (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    gegenbauerTauPoly α m t = (gegenbauerRMatrix α m t).det := by
  rfl

@[simp, grind =]
theorem eval_neg_one_gegenbauerTauPoly (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    (gegenbauerTauPoly α m t).eval (-1) = 1 := by
  change evalRingHom (-1 : ℝ) (gegenbauerRMatrix α m t).det = 1
  rw [RingHom.map_det, map_evalRingHom_neg_one_gegenbauerRMatrix, Matrix.det_one]

/-- `gegenbauerTauPoly α m t` is unconditionally nonzero for all `α`, `m`, and `t` since its value
at `-1` is `1`. -/
theorem gegenbauerTauPoly_ne_zero (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    gegenbauerTauPoly α m t ≠ 0 := by
  intro h
  have hev := eval_neg_one_gegenbauerTauPoly α m t
  rw [h, eval_zero] at hev
  exact zero_ne_one hev

@[simp, grind =]
theorem gegenbauerTauPoly_zero_steps (α : ℝ) (m : Fin 0 → ℕ) (t : Fin 0 → ℝ) :
    gegenbauerTauPoly α m t = 1 := by
  simp [gegenbauerTauPoly_def]

@[simp, grind =]
theorem gegenbauerTauPoly_zero_params (α : ℝ) {n : ℕ} (m : Fin n → ℕ) :
    gegenbauerTauPoly α m 0 = 1 := by
  simp [gegenbauerTauPoly_def]

/-- The `n`-tuple of auxiliary polynomials
`Q_{m}^{(α)}(X; t) = adjugate(ℛ_{m}^{(α)}(X; t)) * (C_{m_1}^{(α)}, ..., C_{m_n}^{(α)})^T`. -/
noncomputable def gegenbauerQVec (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    Fin n → ℝ[X] :=
  (gegenbauerRMatrix α m t).adjugate.mulVec (fun k ↦ gegenbauerPoly ℝ α (m k))

/-- Definitional expansion of `gegenbauerQVec`. -/
theorem gegenbauerQVec_def (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    gegenbauerQVec α m t =
      (gegenbauerRMatrix α m t).adjugate.mulVec (fun k ↦ gegenbauerPoly ℝ α (m k)) := by
  rfl

@[simp]
theorem eval_neg_one_gegenbauerQVec (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (k : Fin n) :
    (gegenbauerQVec α m t k).eval (-1) = (gegenbauerPoly ℝ α (m k)).eval (-1) := by
  have hadj : (evalRingHom (-1 : ℝ)).mapMatrix (gegenbauerRMatrix α m t).adjugate = 1 := by
    rw [RingHom.map_adjugate, map_evalRingHom_neg_one_gegenbauerRMatrix, Matrix.adjugate_one]
  have hmv : (evalRingHom (-1 : ℝ)) (gegenbauerQVec α m t k) =
      (((evalRingHom (-1 : ℝ)).mapMatrix (gegenbauerRMatrix α m t).adjugate).mulVec
        (fun ℓ ↦ (gegenbauerPoly ℝ α (m ℓ)).eval (-1))) k := by
    simp [gegenbauerQVec_def, Matrix.mulVec, dotProduct]
  change (evalRingHom (-1 : ℝ)) (gegenbauerQVec α m t k) = _
  rw [hmv, hadj, Matrix.one_mulVec]

/-- Over `RatFunc ℝ`, the matrix `ℛ_{m}^{(α)}` has unit determinant. -/
theorem isUnit_det_map_gegenbauerRMatrix (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    IsUnit ((algebraMap ℝ[X] (RatFunc ℝ)).mapMatrix (gegenbauerRMatrix α m t)).det := by
  rw [← RingHom.map_det, isUnit_iff_ne_zero]
  exact RatFunc.algebraMap_ne_zero (gegenbauerTauPoly_ne_zero α m t)

/-- Rational-function inverse form of `gegenbauerQVec`: embedding `gegenbauerQVec α m t` into
`RatFunc ℝ` equals `τ_{m}^{(α)} • (ℛ_{m}^{(α)})⁻¹ * (C_{m_1}^{(α)}, ..., C_{m_n}^{(α)})^T`. -/
theorem map_gegenbauerQVec_eq_det_smul_inv_mulVec (α : ℝ) {n : ℕ} (m : Fin n → ℕ)
    (t : Fin n → ℝ) :
    (fun k ↦ algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerQVec α m t k)) =
      algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α m t) •
        (((algebraMap ℝ[X] (RatFunc ℝ)).mapMatrix (gegenbauerRMatrix α m t))⁻¹.mulVec
          (fun k ↦ algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ α (m k)))) := by
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  set R_rat : Matrix (Fin n) (Fin n) (RatFunc ℝ) := φ.mapMatrix (gegenbauerRMatrix α m t)
  have hdet : R_rat.det = φ (gegenbauerTauPoly α m t) := (RingHom.map_det φ _).symm
  have hu : IsUnit R_rat.det := isUnit_det_map_gegenbauerRMatrix α m t
  have hadj : R_rat.det • R_rat⁻¹ = R_rat.adjugate := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
  have hmap_adj : φ.mapMatrix (gegenbauerRMatrix α m t).adjugate = R_rat.adjugate :=
    RingHom.map_adjugate φ (gegenbauerRMatrix α m t)
  funext k
  have hmv : φ (gegenbauerQVec α m t k) =
      ((φ.mapMatrix (gegenbauerRMatrix α m t).adjugate).mulVec
        (fun ℓ ↦ φ (gegenbauerPoly ℝ α (m ℓ)))) k := by
    simp [gegenbauerQVec_def, Matrix.mulVec, dotProduct]
  rw [hmv, hmap_adj, ← hadj, hdet, Matrix.smul_mulVec]

/-- The exceptional Gegenbauer polynomial of the second kind `C_{m; i}^{(α)}(X; t)`, defined as the
last component of `Q_{(m, i)}^{(α)}(X; (t, 0))`. -/
noncomputable def secondKindGegenbauerPoly (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i : ℕ) : ℝ[X] :=
  gegenbauerQVec α (Fin.snoc m i) (Fin.snoc t 0) (Fin.last n)

/-- Definitional expansion of `secondKindGegenbauerPoly`. -/
theorem secondKindGegenbauerPoly_def (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i : ℕ) :
    secondKindGegenbauerPoly α m t i =
      gegenbauerQVec α (Fin.snoc m i) (Fin.snoc t 0) (Fin.last n) := by
  rfl

@[simp, grind =]
theorem eval_neg_one_secondKindGegenbauerPoly (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i : ℕ) :
    (secondKindGegenbauerPoly α m t i).eval (-1) = (gegenbauerPoly ℝ α i).eval (-1) := by
  simp [secondKindGegenbauerPoly_def]

/-- When `α` is a positive half-integer, every second-kind exceptional Gegenbauer polynomial
`secondKindGegenbauerPoly α m t i` is nonzero for all `m`, `t`, and `i`. -/
theorem secondKindGegenbauerPoly_ne_zero {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (i : ℕ) :
    secondKindGegenbauerPoly α m t i ≠ 0 := by
  intro h0
  have hev := eval_neg_one_secondKindGegenbauerPoly α m t i
  rw [h0, eval_zero, gegenbauerPoly_eval_neg] at hev
  have hpos := eval_one_gegenbauerPoly_pos hα.pos i
  have hne : (-1 : ℝ) ^ i * (gegenbauerPoly ℝ α i).eval 1 ≠ 0 :=
    mul_ne_zero (pow_ne_zero i (by norm_num)) hpos.ne'
  exact hne hev.symm

@[simp, grind =]
theorem secondKindGegenbauerPoly_zero_steps (α : ℝ) (m : Fin 0 → ℕ) (t : Fin 0 → ℝ) (i : ℕ) :
    secondKindGegenbauerPoly α m t i = gegenbauerPoly ℝ α i := by
  rw [secondKindGegenbauerPoly_def, gegenbauerQVec_def, Matrix.adjugate_fin_one,
    Matrix.one_mulVec, Fin.snoc_last]

@[simp, grind =]
theorem secondKindGegenbauerPoly_zero_params (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (i : ℕ) :
    secondKindGegenbauerPoly α m 0 i = gegenbauerPoly ℝ α i := by
  have hsnoc : @Fin.snoc n (fun _ ↦ ℝ) 0 0 = 0 := by
    ext k
    exact Fin.lastCases (by simp) (fun j ↦ by simp) k
  rw [secondKindGegenbauerPoly_def, hsnoc, gegenbauerQVec_def, gegenbauerRMatrix_zero_params,
    Matrix.adjugate_one, Matrix.one_mulVec, Fin.snoc_last]

/-- Independence of the last deformation parameter `ti`: the `(n + 1)`-st entry of
`gegenbauerQVec α (Fin.snoc m i) (Fin.snoc t ti)` depends only on cofactors deleting the last
column and therefore equals `secondKindGegenbauerPoly α m t i` for every `ti : ℝ`. -/
theorem gegenbauerQVec_snoc_last_eq (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i : ℕ) (ti : ℝ) :
    gegenbauerQVec α (Fin.snoc m i) (Fin.snoc t ti) (Fin.last n) =
      secondKindGegenbauerPoly α m t i := by
  rw [secondKindGegenbauerPoly_def, gegenbauerQVec_def, gegenbauerQVec_def]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.adjugate_fin_succ_eq_det_submatrix]
  congr 2
  ext r ℓ
  simp [Fin.succAbove_last]

private lemma gegenbauerRMatrix_comp_perm (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    gegenbauerRMatrix α (m ∘ σ) (t ∘ σ) = (gegenbauerRMatrix α m t).submatrix σ σ := by
  ext k ℓ
  simp [σ.injective.eq_iff]

/-- Permutation invariance of `gegenbauerTauPoly` with respect to simultaneous permutations of the
index tuple `m` and parameter tuple `t`. -/
theorem gegenbauerTauPoly_comp_perm (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    gegenbauerTauPoly α (m ∘ σ) (t ∘ σ) = gegenbauerTauPoly α m t := by
  rw [gegenbauerTauPoly_def, gegenbauerRMatrix_comp_perm, Matrix.det_submatrix_equiv_self,
    ← gegenbauerTauPoly_def]

/-- Permutation equivariance of `gegenbauerQVec` with respect to simultaneous permutations of `m`
and `t`. -/
theorem gegenbauerQVec_comp_perm (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    gegenbauerQVec α (m ∘ σ) (t ∘ σ) = gegenbauerQVec α m t ∘ σ := by
  funext k
  rw [gegenbauerQVec_def, gegenbauerRMatrix_comp_perm, Matrix.adjugate_submatrix_equiv_self]
  simp only [Function.comp_apply, gegenbauerQVec_def, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply]
  exact Equiv.sum_comp σ fun ℓ ↦
    (gegenbauerRMatrix α m t).adjugate (σ k) ℓ * gegenbauerPoly ℝ α (m ℓ)

/-- Symmetry of `secondKindGegenbauerPoly` with respect to simultaneous permutations of `m` and
`t`. -/
theorem secondKindGegenbauerPoly_comp_perm (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    secondKindGegenbauerPoly α (m ∘ σ) (t ∘ σ) i = secondKindGegenbauerPoly α m t i := by
  let σ' : Equiv.Perm (Fin (n + 1)) :=
    finSuccEquivLast.trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)
  have hlast : σ' (Fin.last n) = Fin.last n := by simp [σ']
  have hcast : ∀ k : Fin n, σ' (Fin.castSucc k) = Fin.castSucc (σ k) := fun k ↦ by simp [σ']
  have hm : Fin.snoc (m ∘ σ) i = Fin.snoc m i ∘ σ' := by
    ext k
    exact Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [hcast]) k
  have ht : @Fin.snoc n (fun _ ↦ ℝ) (t ∘ σ) 0 = @Fin.snoc n (fun _ ↦ ℝ) t 0 ∘ σ' := by
    ext k
    exact Fin.lastCases (by simp [hlast]) (fun j ↦ by simp [hcast]) k
  rw [secondKindGegenbauerPoly_def, hm, ht, gegenbauerQVec_comp_perm, Function.comp_apply, hlast,
    ← secondKindGegenbauerPoly_def]

/-! ### Section 3: Multi-step confluent Darboux recursion and Schur-complement equivalence -/

/-- Recursive `n`-step confluent Darboux rational antiderivative `ρ̃_{n; i₁, i₂} ∈ RatFunc ℝ`. -/
noncomputable def gegenbauerRecRho (α : ℝ) :
    {n : ℕ} → (Fin n → ℕ) → (Fin n → ℝ) → ℕ → ℕ → RatFunc ℝ
  | 0, _, _, i₁, i₂ => algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerAntiderivPoly α i₁ i₂)
  | n + 1, m, t, i₁, i₂ =>
      let m' := Fin.init m
      let t' := Fin.init t
      let mj := m (Fin.last n)
      let tj := RatFunc.C (t (Fin.last n))
      gegenbauerRecRho α m' t' i₁ i₂ -
        tj * gegenbauerRecRho α m' t' i₁ mj * gegenbauerRecRho α m' t' i₂ mj /
          (1 + tj * gegenbauerRecRho α m' t' mj mj)

/-- Recursive `n`-step confluent Darboux denominator `τ̃_n ∈ RatFunc ℝ`. -/
noncomputable def gegenbauerRecTau (α : ℝ) :
    {n : ℕ} → (Fin n → ℕ) → (Fin n → ℝ) → RatFunc ℝ
  | 0, _, _ => 1
  | n + 1, m, t =>
      let m' := Fin.init m
      let t' := Fin.init t
      let mj := m (Fin.last n)
      let tj := RatFunc.C (t (Fin.last n))
      (1 + tj * gegenbauerRecRho α m' t' mj mj) * gegenbauerRecTau α m' t'

/-- Recursive `n`-step confluent Darboux eigenfunction `π̃_{n; i} ∈ RatFunc ℝ`. -/
noncomputable def gegenbauerRecPi (α : ℝ) :
    {n : ℕ} → (Fin n → ℕ) → (Fin n → ℝ) → ℕ → RatFunc ℝ
  | 0, _, _, i => algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ α i)
  | n + 1, m, t, i =>
      let m' := Fin.init m
      let t' := Fin.init t
      let mj := m (Fin.last n)
      let tj := RatFunc.C (t (Fin.last n))
      (1 + tj * gegenbauerRecRho α m' t' mj mj) * gegenbauerRecPi α m' t' i -
        tj * gegenbauerRecRho α m' t' i mj * gegenbauerRecPi α m' t' mj

@[simp, grind =]
theorem gegenbauerRecRho_zero (α : ℝ) (m : Fin 0 → ℕ) (t : Fin 0 → ℝ) (i₁ i₂ : ℕ) :
    gegenbauerRecRho α m t i₁ i₂ =
      algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerAntiderivPoly α i₁ i₂) := by
  rfl

theorem gegenbauerRecRho_succ (α : ℝ) {n : ℕ} (m : Fin (n + 1) → ℕ) (t : Fin (n + 1) → ℝ)
    (i₁ i₂ : ℕ) :
    gegenbauerRecRho α m t i₁ i₂ =
      let m' := Fin.init m
      let t' := Fin.init t
      let mj := m (Fin.last n)
      let tj := RatFunc.C (t (Fin.last n))
      gegenbauerRecRho α m' t' i₁ i₂ -
        tj * gegenbauerRecRho α m' t' i₁ mj * gegenbauerRecRho α m' t' i₂ mj /
          (1 + tj * gegenbauerRecRho α m' t' mj mj) := by
  rfl

@[simp]
theorem gegenbauerRecRho_snoc (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (mj : ℕ) (tj : ℝ) (i₁ i₂ : ℕ) :
    gegenbauerRecRho α (Fin.snoc m mj) (Fin.snoc t tj) i₁ i₂ =
      gegenbauerRecRho α m t i₁ i₂ -
        RatFunc.C tj * gegenbauerRecRho α m t i₁ mj * gegenbauerRecRho α m t i₂ mj /
          (1 + RatFunc.C tj * gegenbauerRecRho α m t mj mj) := by
  simp [gegenbauerRecRho_succ]

/-- Symmetry of `gegenbauerRecRho` in `i₁` and `i₂`. -/
theorem gegenbauerRecRho_comm (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) (i₁ i₂ : ℕ) :
    gegenbauerRecRho α m t i₁ i₂ = gegenbauerRecRho α m t i₂ i₁ := by
  induction n generalizing i₁ i₂ with
  | zero => simp [gegenbauerAntiderivPoly_comm]
  | succ n ih =>
    rw [gegenbauerRecRho_succ, gegenbauerRecRho_succ]
    dsimp only
    rw [ih (Fin.init m) (Fin.init t) i₁ i₂]
    ring

@[simp, grind =]
theorem gegenbauerRecTau_zero (α : ℝ) (m : Fin 0 → ℕ) (t : Fin 0 → ℝ) :
    gegenbauerRecTau α m t = 1 := by
  rfl

theorem gegenbauerRecTau_succ (α : ℝ) {n : ℕ} (m : Fin (n + 1) → ℕ) (t : Fin (n + 1) → ℝ) :
    gegenbauerRecTau α m t =
      (1 + RatFunc.C (t (Fin.last n)) *
          gegenbauerRecRho α (Fin.init m) (Fin.init t) (m (Fin.last n)) (m (Fin.last n))) *
        gegenbauerRecTau α (Fin.init m) (Fin.init t) := by
  rfl

@[simp]
theorem gegenbauerRecTau_snoc (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (mj : ℕ) (tj : ℝ) :
    gegenbauerRecTau α (Fin.snoc m mj) (Fin.snoc t tj) =
      (1 + RatFunc.C tj * gegenbauerRecRho α m t mj mj) * gegenbauerRecTau α m t := by
  simp [gegenbauerRecTau_succ]

@[simp, grind =]
theorem gegenbauerRecPi_zero (α : ℝ) (m : Fin 0 → ℕ) (t : Fin 0 → ℝ) (i : ℕ) :
    gegenbauerRecPi α m t i = algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerPoly ℝ α i) := by
  rfl

theorem gegenbauerRecPi_succ (α : ℝ) {n : ℕ} (m : Fin (n + 1) → ℕ) (t : Fin (n + 1) → ℝ)
    (i : ℕ) :
    gegenbauerRecPi α m t i =
      let m' := Fin.init m
      let t' := Fin.init t
      let mj := m (Fin.last n)
      let tj := RatFunc.C (t (Fin.last n))
      (1 + tj * gegenbauerRecRho α m' t' mj mj) * gegenbauerRecPi α m' t' i -
        tj * gegenbauerRecRho α m' t' i mj * gegenbauerRecPi α m' t' mj := by
  rfl

@[simp]
theorem gegenbauerRecPi_snoc (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (mj : ℕ) (tj : ℝ) (i : ℕ) :
    gegenbauerRecPi α (Fin.snoc m mj) (Fin.snoc t tj) i =
      (1 + RatFunc.C tj * gegenbauerRecRho α m t mj mj) * gegenbauerRecPi α m t i -
        RatFunc.C tj * gegenbauerRecRho α m t i mj * gegenbauerRecPi α m t mj := by
  simp [gegenbauerRecPi_succ]

section SchurEquivalence

private def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by rcases x with k | ⟨⟩ <;> simp
  right_inv x := Fin.lastCases (by simp) (fun k ↦ by simp) x

@[simp]
private lemma finSumUnitEquiv_inl {n : ℕ} (k : Fin n) :
    finSumUnitEquiv n (Sum.inl k) = Fin.castSucc k :=
  rfl

@[simp]
private lemma finSumUnitEquiv_inr (u : Unit) (n : ℕ) :
    finSumUnitEquiv n (Sum.inr u) = Fin.last n :=
  rfl

private noncomputable def schurQuad {n : ℕ} (A : Matrix (Fin n) (Fin n) (RatFunc ℝ))
    (u w : Fin n → RatFunc ℝ) : RatFunc ℝ :=
  dotProduct u (A⁻¹.mulVec w)

private lemma schurQuad_smul_right {n : ℕ} (A : Matrix (Fin n) (Fin n) (RatFunc ℝ))
    (u : Fin n → RatFunc ℝ) (r : RatFunc ℝ) (w : Fin n → RatFunc ℝ) :
    schurQuad A u (r • w) = r * schurQuad A u w := by
  rw [schurQuad, schurQuad, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

private lemma dotProduct_inv_submatrix_equiv {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁]
    [Fintype m₂] [DecidableEq m₂] (M : Matrix m₂ m₂ (RatFunc ℝ)) (e : m₁ ≃ m₂)
    (u w : m₂ → RatFunc ℝ) :
    dotProduct u (M⁻¹.mulVec w) =
      dotProduct (u ∘ e) (((M.submatrix e e)⁻¹).mulVec (w ∘ e)) := by
  rw [Matrix.inv_submatrix_equiv]
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e (fun x ↦ u x * ∑ y, M⁻¹ x y * w y)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  exact (Equiv.sum_comp e (fun y ↦ M⁻¹ (e x) y * w y)).symm

private lemma unit_row_mul_inv_mul_col {n : ℕ} (A : Matrix (Fin n) (Fin n) (RatFunc ℝ))
    (c b : Fin n → RatFunc ℝ) :
    ((Matrix.of fun (_ : Unit) ℓ ↦ c ℓ) * A⁻¹ * (Matrix.of fun k (_ : Unit) ↦ b k)) () () =
      schurQuad A c b := by
  have h1 : ((Matrix.of fun (_ : Unit) ℓ ↦ c ℓ) * A⁻¹ * (Matrix.of fun k (_ : Unit) ↦ b k)) () () =
      (((Matrix.of fun (_ : Unit) ℓ ↦ c ℓ) * (A⁻¹ * (Matrix.of fun k (_ : Unit) ↦ b k))).mulVec
        (fun _ : Unit ↦ 1)) () := by
    simp [Matrix.mul_assoc, Matrix.mulVec, dotProduct]
  rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hb : (Matrix.of fun k (_ : Unit) ↦ b k).mulVec (fun _ : Unit ↦ 1) = b := by
    ext k; simp [Matrix.mulVec, dotProduct]
  rw [hb]
  simp [schurQuad, Matrix.mulVec, dotProduct]

private lemma schurQuad_fromBlocks {n : ℕ} (A : Matrix (Fin n) (Fin n) (RatFunc ℝ))
    (b c : Fin n → RatFunc ℝ) (d : RatFunc ℝ)
    (hA : IsUnit A.det) (hs : d - schurQuad A c b ≠ 0)
    (u w : Fin n ⊕ Unit → RatFunc ℝ) :
    dotProduct u ((Matrix.fromBlocks A (Matrix.of fun k (_ : Unit) ↦ b k)
        (Matrix.of fun (_ : Unit) ℓ ↦ c ℓ) (Matrix.of fun (_ _ : Unit) ↦ d))⁻¹.mulVec w) =
      schurQuad A (u ∘ Sum.inl) (w ∘ Sum.inl) +
        (u (Sum.inr ()) - schurQuad A (u ∘ Sum.inl) b) *
          (d - schurQuad A c b)⁻¹ *
          (w (Sum.inr ()) - schurQuad A c (w ∘ Sum.inl)) := by
  set B : Matrix (Fin n) Unit (RatFunc ℝ) := Matrix.of fun k _ ↦ b k
  set C : Matrix Unit (Fin n) (RatFunc ℝ) := Matrix.of fun _ ℓ ↦ c ℓ
  set D : Matrix Unit Unit (RatFunc ℝ) := Matrix.of fun _ _ ↦ d
  rcases ((Matrix.isUnit_iff_isUnit_det A).mpr hA).nonempty_invertible with ⟨iA⟩
  set S : Matrix Unit Unit (RatFunc ℝ) := D - C * ⅟A * B
  have hS_entry : S () () = d - schurQuad A c b := by
    simp only [S, D, Matrix.invOf_eq_nonsing_inv, Matrix.sub_apply, Matrix.of_apply]
    congr 1; exact unit_row_mul_inv_mul_col A c b
  have hS_det : IsUnit S.det := by
    rw [Matrix.det_unique, hS_entry]; exact isUnit_iff_ne_zero.mpr hs
  rcases ((Matrix.isUnit_iff_isUnit_det S).mpr hS_det).nonempty_invertible with ⟨iS⟩
  let iM : Invertible (Matrix.fromBlocks A B C D) := Matrix.fromBlocks₁₁Invertible A B C D
  have hM_inv : (Matrix.fromBlocks A B C D)⁻¹ =
      Matrix.fromBlocks (A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹) (-(A⁻¹ * B * S⁻¹))
        (-(S⁻¹ * C * A⁻¹)) S⁻¹ := by
    rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
    simp only [S, Matrix.invOf_eq_nonsing_inv]
  set sinv : RatFunc ℝ := (d - schurQuad A c b)⁻¹
  have hS_inv_entry : S⁻¹ () () = sinv := by
    have h1 : S () () * S⁻¹ () () = 1 := by
      simpa [Matrix.mul_apply] using congrFun (congrFun (Matrix.mul_nonsing_inv S hS_det) ()) ()
    rw [hS_entry] at h1; exact eq_inv_of_mul_eq_one_right h1
  have hB_mv : ∀ y : Unit → RatFunc ℝ, B.mulVec y = y () • b := fun y ↦ by
    ext k; simp [B, Matrix.mulVec, dotProduct, mul_comm]
  have hC_mv : ∀ x : Fin n → RatFunc ℝ, C.mulVec x = fun _ ↦ dotProduct c x := fun x ↦ by
    ext ⟨⟩; simp [C, Matrix.mulVec, dotProduct]
  have hSinv_mv : ∀ y : Unit → RatFunc ℝ, S⁻¹.mulVec y = fun _ ↦ sinv * y () := fun y ↦ by
    ext ⟨⟩; simp [Matrix.mulVec, dotProduct, hS_inv_entry]
  set u₁ : Fin n → RatFunc ℝ := u ∘ Sum.inl
  set u₂ : RatFunc ℝ := u (Sum.inr ())
  set w₁ : Fin n → RatFunc ℝ := w ∘ Sum.inl
  set w₂ : RatFunc ℝ := w (Sum.inr ())
  have hw_eq : w = Sum.elim w₁ (fun _ ↦ w₂) := by ext x; rcases x with k | ⟨⟩ <;> rfl
  have hu_eq : u = Sum.elim u₁ (fun _ ↦ u₂) := by ext x; rcases x with k | ⟨⟩ <;> rfl
  have hsum_dot : ∀ (x₁ y₁ : Fin n → RatFunc ℝ) (x₂ y₂ : Unit → RatFunc ℝ),
      dotProduct (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) = dotProduct x₁ y₁ + dotProduct x₂ y₂ := by
    intro x₁ y₁ x₂ y₂; simp [dotProduct]
  rw [hM_inv, hw_eq, Matrix.fromBlocks_mulVec, hu_eq, hsum_dot]
  change dotProduct u₁ ((A⁻¹ + A⁻¹ * B * S⁻¹ * C * A⁻¹).mulVec w₁ +
        (-(A⁻¹ * B * S⁻¹)).mulVec (fun _ ↦ w₂)) +
      dotProduct (fun _ ↦ u₂)
        ((-(S⁻¹ * C * A⁻¹)).mulVec w₁ + S⁻¹.mulVec (fun _ ↦ w₂)) = _
  rw [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [hC_mv, hSinv_mv, hB_mv, hSinv_mv, hB_mv, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_neg, dotProduct_smul]
  simp only [dotProduct, Fintype.univ_punit, Finset.sum_singleton, Pi.add_apply, Pi.neg_apply,
    smul_eq_mul]
  change schurQuad A u₁ w₁ + sinv * schurQuad A c w₁ * schurQuad A u₁ b +
      -(sinv * w₂ * schurQuad A u₁ b) + u₂ * (-(sinv * schurQuad A c w₁) + sinv * w₂) =
    schurQuad A u₁ w₁ + (u₂ - schurQuad A u₁ b) * sinv * (w₂ - schurQuad A c w₁)
  ring

private lemma submatrix_map_gegenbauerRMatrix_succ (α : ℝ) {n : ℕ} (m : Fin (n + 1) → ℕ)
    (t : Fin (n + 1) → ℝ) :
    let φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
    let m' := Fin.init m
    let t' := Fin.init t
    let mj := m (Fin.last n)
    let tj := RatFunc.C (t (Fin.last n))
    (φ.mapMatrix (gegenbauerRMatrix α m t)).submatrix (finSumUnitEquiv n) (finSumUnitEquiv n) =
      Matrix.fromBlocks (φ.mapMatrix (gegenbauerRMatrix α m' t'))
        (Matrix.of fun k (_ : Unit) ↦ tj * φ (gegenbauerAntiderivPoly α (m' k) mj))
        (Matrix.of fun (_ : Unit) ℓ ↦ RatFunc.C (t' ℓ) * φ (gegenbauerAntiderivPoly α mj (m' ℓ)))
        (Matrix.of fun (_ _ : Unit) ↦ 1 + tj * φ (gegenbauerAntiderivPoly α mj mj)) := by
  intro φ m' t' mj tj
  ext x y
  rcases x with k | u <;> rcases y with ℓ | v
  · simp [φ, m', t', Fin.init, Fin.castSucc_inj]
  · simp [φ, m', mj, tj, Fin.init, Fin.castSucc_ne_last k]
  · simp [φ, m', t', mj, Fin.init, (Fin.castSucc_ne_last ℓ).symm]
  · simp [φ, mj, tj]

/-- Schur-complement representation of the recursive rational antiderivative `gegenbauerRecRho`:
`ρ̃_{n; i₁, i₂} = ρ_{i₁, i₂}^{(α)} - u(i₁)^T (ℛ_{m}^{(α)})⁻¹ w(i₂)` over `RatFunc ℝ`. -/
theorem gegenbauerRecRho_eq_schur (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i₁ i₂ : ℕ) :
    let φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
    let R_rat : Matrix (Fin n) (Fin n) (RatFunc ℝ) := φ.mapMatrix (gegenbauerRMatrix α m t)
    gegenbauerRecRho α m t i₁ i₂ =
      φ (gegenbauerAntiderivPoly α i₁ i₂) -
        dotProduct (fun ℓ ↦ RatFunc.C (t ℓ) * φ (gegenbauerAntiderivPoly α i₁ (m ℓ)))
          (R_rat⁻¹.mulVec (fun k ↦ φ (gegenbauerAntiderivPoly α (m k) i₂))) := by
  induction n generalizing i₁ i₂ with
  | zero => simp
  | succ n ih =>
    intro φ R_rat
    set m' := Fin.init m; set t' := Fin.init t
    set mj := m (Fin.last n); set tj := RatFunc.C (t (Fin.last n))
    set A : Matrix (Fin n) (Fin n) (RatFunc ℝ) := φ.mapMatrix (gegenbauerRMatrix α m' t')
    set b₀ : Fin n → RatFunc ℝ := fun k ↦ φ (gegenbauerAntiderivPoly α (m' k) mj)
    set b : Fin n → RatFunc ℝ := tj • b₀
    set c : Fin n → RatFunc ℝ := fun ℓ ↦ RatFunc.C (t' ℓ) * φ (gegenbauerAntiderivPoly α mj (m' ℓ))
    set d : RatFunc ℝ := 1 + tj * φ (gegenbauerAntiderivPoly α mj mj)
    have hA_det : IsUnit A.det := isUnit_det_map_gegenbauerRMatrix α m' t'
    rcases ((Matrix.isUnit_iff_isUnit_det A).mpr hA_det).nonempty_invertible with ⟨iA⟩
    have hsub := submatrix_map_gegenbauerRMatrix_succ α m t
    dsimp only at hsub
    have hd_sub : d - schurQuad A c b = 1 + tj * gegenbauerRecRho α m' t' mj mj := by
      rw [show b = tj • b₀ from rfl, schurQuad_smul_right, ih m' t' mj mj]
      dsimp only [d, schurQuad]; ring
    have hdet_eq : R_rat.det = A.det * (1 + tj * gegenbauerRecRho α m' t' mj mj) := by
      rw [← Matrix.det_submatrix_equiv_self (finSumUnitEquiv n) R_rat, hsub,
        Matrix.det_fromBlocks₁₁]
      congr 1
      rw [Matrix.det_unique, Matrix.invOf_eq_nonsing_inv, Matrix.sub_apply, Matrix.of_apply,
        unit_row_mul_inv_mul_col]
      exact hd_sub
    have hs_ne : d - schurQuad A c b ≠ 0 := by
      rw [hd_sub]; intro h0; rw [h0, mul_zero] at hdet_eq
      exact (isUnit_det_map_gegenbauerRMatrix α m t).ne_zero hdet_eq
    set u_full : Fin (n + 1) → RatFunc ℝ :=
      fun ℓ ↦ RatFunc.C (t ℓ) * φ (gegenbauerAntiderivPoly α i₁ (m ℓ))
    set w_full : Fin (n + 1) → RatFunc ℝ :=
      fun k ↦ φ (gegenbauerAntiderivPoly α (m k) i₂)
    set u₁ : Fin n → RatFunc ℝ := u_full ∘ finSumUnitEquiv n ∘ Sum.inl
    set w₁ : Fin n → RatFunc ℝ := w_full ∘ finSumUnitEquiv n ∘ Sum.inl
    rw [dotProduct_inv_submatrix_equiv R_rat (finSumUnitEquiv n) u_full w_full, hsub]
    change gegenbauerRecRho α m t i₁ i₂ = φ (gegenbauerAntiderivPoly α i₁ i₂) -
      dotProduct (u_full ∘ finSumUnitEquiv n)
        ((Matrix.fromBlocks A (Matrix.of fun k (_ : Unit) ↦ b k)
          (Matrix.of fun (_ : Unit) ℓ ↦ c ℓ) (Matrix.of fun (_ _ : Unit) ↦ d))⁻¹.mulVec
            (w_full ∘ finSumUnitEquiv n))
    rw [schurQuad_fromBlocks A b c d hA_det hs_ne, gegenbauerRecRho_succ]
    have ihm2 : gegenbauerRecRho α m' t' i₂ mj =
        φ (gegenbauerAntiderivPoly α mj i₂) - schurQuad A c w₁ := by
      rw [gegenbauerRecRho_comm α m' t' i₂ mj]; exact ih m' t' mj i₂
    have hw₁_eq : w₁ = fun k ↦ φ (gegenbauerAntiderivPoly α (m' k) i₂) := by
      ext k; simp [w₁, w_full, m', Fin.init]
    have hu₁_eq : u₁ = fun ℓ ↦ RatFunc.C (t' ℓ) * φ (gegenbauerAntiderivPoly α i₁ (m' ℓ)) := by
      ext ℓ; simp [u₁, u_full, t', m', Fin.init]
    change (let m' := Fin.init m; let t' := Fin.init t; let mj := m (Fin.last n)
        let tj := RatFunc.C (t (Fin.last n))
        gegenbauerRecRho α m' t' i₁ i₂ -
          tj * gegenbauerRecRho α m' t' i₁ mj * gegenbauerRecRho α m' t' i₂ mj /
            (1 + tj * gegenbauerRecRho α m' t' mj mj)) =
      φ (gegenbauerAntiderivPoly α i₁ i₂) -
        (schurQuad A u₁ w₁ + (tj * φ (gegenbauerAntiderivPoly α i₁ mj) - schurQuad A u₁ b) *
          (d - schurQuad A c b)⁻¹ * (φ (gegenbauerAntiderivPoly α mj i₂) - schurQuad A c w₁))
    dsimp only
    rw [show Fin.init m = m' from rfl, show Fin.init t = t' from rfl,
      show m (Fin.last n) = mj from rfl, show RatFunc.C (t (Fin.last n)) = tj from rfl,
      show schurQuad A u₁ b = tj * schurQuad A u₁ b₀ from schurQuad_smul_right A u₁ tj b₀,
      hd_sub, ih m' t' i₁ i₂, ih m' t' i₁ mj, ihm2, div_eq_mul_inv, ← hu₁_eq, ← hw₁_eq]
    dsimp only [schurQuad]
    ring

/-- Equivalence of the matrix determinant `gegenbauerTauPoly` and the recursive product
`gegenbauerRecTau` in `RatFunc ℝ`. -/
theorem algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau (α : ℝ) {n : ℕ} (m : Fin n → ℕ)
    (t : Fin n → ℝ) :
    algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α m t) = gegenbauerRecTau α m t := by
  induction n with
  | zero => simp
  | succ n ih =>
    set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
    set m' := Fin.init m; set t' := Fin.init t
    set mj := m (Fin.last n); set tj := RatFunc.C (t (Fin.last n))
    set R_rat := φ.mapMatrix (gegenbauerRMatrix α m t)
    set A := φ.mapMatrix (gegenbauerRMatrix α m' t')
    set b₀ : Fin n → RatFunc ℝ := fun k ↦ φ (gegenbauerAntiderivPoly α (m' k) mj)
    set c : Fin n → RatFunc ℝ := fun ℓ ↦ RatFunc.C (t' ℓ) * φ (gegenbauerAntiderivPoly α mj (m' ℓ))
    rcases ((Matrix.isUnit_iff_isUnit_det A).mpr
      (isUnit_det_map_gegenbauerRMatrix α m' t')).nonempty_invertible with ⟨iA⟩
    have hsub := submatrix_map_gegenbauerRMatrix_succ α m t
    dsimp only at hsub
    rw [show φ (gegenbauerTauPoly α m t) = R_rat.det from RingHom.map_det φ _,
      ← Matrix.det_submatrix_equiv_self (finSumUnitEquiv n) R_rat,
      hsub, Matrix.det_fromBlocks₁₁,
      gegenbauerRecTau_succ, ← ih m' t', show φ (gegenbauerTauPoly α m' t') = A.det from
        RingHom.map_det φ _, mul_comm A.det]
    congr 1
    rw [Matrix.det_unique, Matrix.invOf_eq_nonsing_inv, Matrix.sub_apply, Matrix.of_apply,
      unit_row_mul_inv_mul_col]
    change 1 + tj * φ (gegenbauerAntiderivPoly α mj mj) - schurQuad A c (tj • b₀) =
      1 + tj * gegenbauerRecRho α m' t' mj mj
    rw [schurQuad_smul_right, gegenbauerRecRho_eq_schur α m' t' mj mj]
    dsimp only [schurQuad]
    ring

/-- Every recursive denominator `gegenbauerRecTau α m t` is nonzero in `RatFunc ℝ`. -/
theorem gegenbauerRecTau_ne_zero (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    gegenbauerRecTau α m t ≠ 0 := by
  rw [← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau]
  exact RatFunc.algebraMap_ne_zero (gegenbauerTauPoly_ne_zero α m t)

/-- At every step, the multiplicative factor `1 + t_j * ρ̃_{n; m_j, m_j}` is nonzero in
`RatFunc ℝ`. -/
theorem one_add_mul_gegenbauerRecRho_ne_zero (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (mj : ℕ) (tj : ℝ) :
    1 + RatFunc.C tj * gegenbauerRecRho α m t mj mj ≠ 0 := by
  intro h0
  have htau := gegenbauerRecTau_ne_zero α (Fin.snoc m mj) (Fin.snoc t tj)
  rw [gegenbauerRecTau_snoc, h0, zero_mul] at htau
  exact htau rfl

private lemma algebraMap_secondKindGegenbauerPoly_eq_schur (α : ℝ) {k : ℕ} (mk : Fin k → ℕ)
    (tk : Fin k → ℝ) (j : ℕ) :
    let φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
    φ (secondKindGegenbauerPoly α mk tk j) =
      gegenbauerRecTau α mk tk *
        (φ (gegenbauerPoly ℝ α j) -
          schurQuad (φ.mapMatrix (gegenbauerRMatrix α mk tk))
            (fun ℓ ↦ RatFunc.C (tk ℓ) * φ (gegenbauerAntiderivPoly α j (mk ℓ)))
            (fun r ↦ φ (gegenbauerPoly ℝ α (mk r)))) := by
  intro φ
  rw [secondKindGegenbauerPoly_def]
  have hQ := congrFun (map_gegenbauerQVec_eq_det_smul_inv_mulVec α (Fin.snoc mk j)
    (@Fin.snoc k (fun _ ↦ ℝ) tk 0)) (Fin.last k)
  rw [hQ]
  set A : Matrix (Fin k) (Fin k) (RatFunc ℝ) := φ.mapMatrix (gegenbauerRMatrix α mk tk)
  set c_vec : Fin k → RatFunc ℝ :=
    fun ℓ ↦ RatFunc.C (tk ℓ) * φ (gegenbauerAntiderivPoly α j (mk ℓ))
  set C_blk : Matrix Unit (Fin k) (RatFunc ℝ) := Matrix.of fun _ ℓ ↦ c_vec ℓ
  set I_unit : Matrix Unit Unit (RatFunc ℝ) := 1
  set R_big : Matrix (Fin (k + 1)) (Fin (k + 1)) (RatFunc ℝ) :=
    φ.mapMatrix (gegenbauerRMatrix α (Fin.snoc mk j) (@Fin.snoc k (fun _ ↦ ℝ) tk 0))
  have hA_unit : IsUnit A :=
    (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_det_map_gegenbauerRMatrix α mk tk)
  have hsub : R_big.submatrix (finSumUnitEquiv k) (finSumUnitEquiv k) =
      Matrix.fromBlocks A 0 C_blk I_unit := by
    have h1 := submatrix_map_gegenbauerRMatrix_succ α (Fin.snoc mk j)
      (@Fin.snoc k (fun _ ↦ ℝ) tk 0)
    simp only [Fin.init_snoc, Fin.snoc_last, map_zero, zero_mul, add_zero] at h1
    rw [h1]; ext x y
    rcases x with r | ⟨⟩ <;> rcases y with s | ⟨⟩ <;> simp [A, C_blk, c_vec, I_unit, φ]
  have hinv_blk : (Matrix.fromBlocks A 0 C_blk I_unit)⁻¹ =
      Matrix.fromBlocks A⁻¹ 0 (-(C_blk * A⁻¹)) I_unit := by
    rw [Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff A C_blk I_unit (by simp [I_unit, hA_unit])]
    simp [I_unit]
  have hdet_big : φ (gegenbauerTauPoly α (Fin.snoc mk j) (@Fin.snoc k (fun _ ↦ ℝ) tk 0)) =
      gegenbauerRecTau α mk tk := by
    rw [algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, gegenbauerRecTau_snoc]; simp
  set v_big : Fin (k + 1) → RatFunc ℝ :=
    fun r ↦ φ (gegenbauerPoly ℝ α (@Fin.snoc k (fun _ ↦ ℕ) mk j r))
  have hlast_eq : (R_big⁻¹.mulVec v_big) (Fin.last k) =
      dotProduct (Pi.single (Fin.last k) 1) (R_big⁻¹.mulVec v_big) := by
    rw [single_dotProduct, one_mul]
  have hsingle : Pi.single (Fin.last k) (1 : RatFunc ℝ) ∘ finSumUnitEquiv k =
      Sum.elim (0 : Fin k → RatFunc ℝ) (fun _ : Unit ↦ (1 : RatFunc ℝ)) := by
    ext x; rcases x with r | ⟨⟩ <;> simp
  have hv_comp : v_big ∘ finSumUnitEquiv k =
      Sum.elim (fun r ↦ φ (gegenbauerPoly ℝ α (mk r))) (fun _ ↦ φ (gegenbauerPoly ℝ α j)) := by
    ext x; rcases x with r | ⟨⟩ <;> simp [v_big]
  have hsum_dot : ∀ (x₁ y₁ : Fin k → RatFunc ℝ) (x₂ y₂ : Unit → RatFunc ℝ),
      dotProduct (Sum.elim x₁ x₂) (Sum.elim y₁ y₂) = dotProduct x₁ y₁ + dotProduct x₂ y₂ := by
    intro x₁ y₁ x₂ y₂; simp [dotProduct]
  rw [Pi.smul_apply, smul_eq_mul, hdet_big, hlast_eq,
    dotProduct_inv_submatrix_equiv R_big (finSumUnitEquiv k), hsub, hinv_blk, hsingle, hv_comp,
    Matrix.fromBlocks_mulVec, hsum_dot, zero_dotProduct, zero_add]
  congr 1
  change dotProduct (fun _ : Unit ↦ (1 : RatFunc ℝ))
    ((-(C_blk * A⁻¹)).mulVec (fun r ↦ φ (gegenbauerPoly ℝ α (mk r))) +
      I_unit.mulVec (fun _ ↦ φ (gegenbauerPoly ℝ α j))) = _
  have hC_mul : (-(C_blk * A⁻¹)).mulVec (fun r ↦ φ (gegenbauerPoly ℝ α (mk r))) =
      fun _ : Unit ↦ -schurQuad A c_vec (fun r ↦ φ (gegenbauerPoly ℝ α (mk r))) := by
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]; ext ⟨⟩
    simp only [Pi.neg_apply, neg_inj, C_blk, schurQuad]; rfl
  rw [hC_mul, show I_unit = 1 from rfl, Matrix.one_mulVec]
  simp only [dotProduct, Fintype.univ_punit, Finset.sum_singleton, Pi.add_apply, one_mul]
  ring

/-- Equivalence of `secondKindGegenbauerPoly` and the recursive rational family `gegenbauerRecPi`
in `RatFunc ℝ`. -/
theorem algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi (α : ℝ) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (i : ℕ) :
    algebraMap ℝ[X] (RatFunc ℝ) (secondKindGegenbauerPoly α m t i) =
      gegenbauerRecPi α m t i := by
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  induction n generalizing i with
  | zero => simp [φ]
  | succ n ih =>
    set m' := Fin.init m; set t' := Fin.init t
    set mj := m (Fin.last n); set tj := RatFunc.C (t (Fin.last n))
    set A : Matrix (Fin n) (Fin n) (RatFunc ℝ) := φ.mapMatrix (gegenbauerRMatrix α m' t')
    set b₀ : Fin n → RatFunc ℝ := fun k ↦ φ (gegenbauerAntiderivPoly α (m' k) mj)
    set b : Fin n → RatFunc ℝ := tj • b₀
    set c : Fin n → RatFunc ℝ := fun ℓ ↦ RatFunc.C (t' ℓ) * φ (gegenbauerAntiderivPoly α mj (m' ℓ))
    set d : RatFunc ℝ := 1 + tj * φ (gegenbauerAntiderivPoly α mj mj)
    have hA_det : IsUnit A.det := isUnit_det_map_gegenbauerRMatrix α m' t'
    have hd_sub : d - schurQuad A c b = 1 + tj * gegenbauerRecRho α m' t' mj mj := by
      rw [show b = tj • b₀ from rfl, schurQuad_smul_right, gegenbauerRecRho_eq_schur α m' t' mj mj]
      dsimp only [d, schurQuad]; ring
    have hs_ne : d - schurQuad A c b ≠ 0 := by
      rw [hd_sub]; exact one_add_mul_gegenbauerRecRho_ne_zero α m' t' mj (t (Fin.last n))
    rw [algebraMap_secondKindGegenbauerPoly_eq_schur α m t i]
    set R_rat := φ.mapMatrix (gegenbauerRMatrix α m t)
    set u_full : Fin (n + 1) → RatFunc ℝ :=
      fun ℓ ↦ RatFunc.C (t ℓ) * φ (gegenbauerAntiderivPoly α i (m ℓ))
    set v_full : Fin (n + 1) → RatFunc ℝ := fun r ↦ φ (gegenbauerPoly ℝ α (m r))
    set u₁ : Fin n → RatFunc ℝ := u_full ∘ finSumUnitEquiv n ∘ Sum.inl
    set v₁ : Fin n → RatFunc ℝ := v_full ∘ finSumUnitEquiv n ∘ Sum.inl
    have hquad_eq : schurQuad R_rat u_full v_full =
        schurQuad A u₁ v₁ + (tj * gegenbauerRecRho α m' t' i mj) *
          (1 + tj * gegenbauerRecRho α m' t' mj mj)⁻¹ *
          (φ (gegenbauerPoly ℝ α mj) - schurQuad A c v₁) := by
      have hsub := submatrix_map_gegenbauerRMatrix_succ α m t
      dsimp only at hsub
      have hu₁_eq : u₁ = fun ℓ ↦ RatFunc.C (t' ℓ) * φ (gegenbauerAntiderivPoly α i (m' ℓ)) := by
        ext ℓ; simp [u₁, u_full, t', m', Fin.init]
      rw [schurQuad, dotProduct_inv_submatrix_equiv R_rat (finSumUnitEquiv n) u_full v_full, hsub]
      change dotProduct (u_full ∘ finSumUnitEquiv n)
        ((Matrix.fromBlocks A (Matrix.of fun k (_ : Unit) ↦ b k)
          (Matrix.of fun (_ : Unit) ℓ ↦ c ℓ) (Matrix.of fun (_ _ : Unit) ↦ d))⁻¹.mulVec
            (v_full ∘ finSumUnitEquiv n)) = _
      rw [schurQuad_fromBlocks A b c d hA_det hs_ne]
      change schurQuad A u₁ v₁ +
          (tj * φ (gegenbauerAntiderivPoly α i mj) - schurQuad A u₁ b) *
            (d - schurQuad A c b)⁻¹ * (φ (gegenbauerPoly ℝ α mj) - schurQuad A c v₁) = _
      rw [show schurQuad A u₁ b = tj * schurQuad A u₁ b₀ from schurQuad_smul_right A u₁ tj b₀,
        hd_sub, gegenbauerRecRho_eq_schur α m' t' i mj, ← hu₁_eq]
      dsimp only [schurQuad]
      ring
    have hpi_i : gegenbauerRecTau α m' t' * (φ (gegenbauerPoly ℝ α i) - schurQuad A u₁ v₁) =
        gegenbauerRecPi α m' t' i := by
      rw [← ih m' t' i, algebraMap_secondKindGegenbauerPoly_eq_schur α m' t' i]; rfl
    have hpi_mj : gegenbauerRecTau α m' t' * (φ (gegenbauerPoly ℝ α mj) - schurQuad A c v₁) =
        gegenbauerRecPi α m' t' mj := by
      rw [← ih m' t' mj, algebraMap_secondKindGegenbauerPoly_eq_schur α m' t' mj]; rfl
    have hs_ne' : 1 + tj * gegenbauerRecRho α m' t' mj mj ≠ 0 :=
      one_add_mul_gegenbauerRecRho_ne_zero α m' t' mj (t (Fin.last n))
    rw [hquad_eq, gegenbauerRecTau_succ, gegenbauerRecPi_succ]
    dsimp only
    rw [show Fin.init m = m' from rfl, show Fin.init t = t' from rfl,
      show m (Fin.last n) = mj from rfl, show RatFunc.C (t (Fin.last n)) = tj from rfl]
    field_simp [hs_ne']
    linear_combination (1 + tj * gegenbauerRecRho α m' t' mj mj) * hpi_i -
      tj * gegenbauerRecRho α m' t' i mj * hpi_mj

end SchurEquivalence

end Papers.arxiv_2110_04059
