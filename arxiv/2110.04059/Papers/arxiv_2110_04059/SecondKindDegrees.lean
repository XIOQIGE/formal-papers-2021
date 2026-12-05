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

public import Papers.arxiv_2110_04059.SecondKindMatrix

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integral Representation, Duplicate Reduction, and Degree Formulas for Second-Kind Polynomials

Develops the polynomial numerator and Wronskian derivative identity for the recursive confluent
Darboux antiderivative `gegenbauerRecRho`, its analytic integral representation on `[-1, 1]`,
duplicate-index reduction, exact degree and codimension formulas, unconditional degree injectivity
and finite codimension, and the zero-parameter counterexample for exceptional Gegenbauer
polynomials of the second kind.

## Main declarations

* `gegenbauerRhoNumPoly`, `gegenbauerRhoNumPoly_def`, `eval_neg_one_gegenbauerRhoNumPoly`,
  `algebraMap_gegenbauerRhoNumPoly_eq`, `gegenbauerRecRho_eq_div`, `deriv_gegenbauerRecRho`,
  `derivative_gegenbauerRhoNumPoly_wronskian`, `ratFunc_eval_div_algebraMap`,
  `eval_neg_one_gegenbauerRecRho`, `eval_gegenbauerRecRho_eq_intervalIntegral`.
* `gegenbauerTauPoly_snoc_snoc_same`, `secondKindGegenbauerPoly_snoc_snoc_same`.
* `gegenbauerTauPoly_init_of_last_eq_zero`, `secondKindGegenbauerPoly_init_of_last_eq_zero`,
  `secondKindGegenbauerPoly_mem_eq_eraseIdx`.
* `natDegree_gegenbauerTauPoly`, `natDegree_gegenbauerTauPoly_cast`,
  `natDegree_secondKindGegenbauerPoly`, `natDegree_secondKindGegenbauerPoly_cast`,
  `natDegree_gegenbauerTauPoly_of_injective`, `natDegree_secondKindGegenbauerPoly_of_injective`.
* `natCard_compl_range_natDegree_secondKindGegenbauerPoly`,
  `injective_natDegree_secondKindGegenbauerPoly`,
  `finite_compl_range_natDegree_secondKindGegenbauerPoly`.
* `not_printed_prop_degPtau_at_zero`.

## Source correspondence

* `arxiv-xgegen.tex` (`arXiv:2110.04059v1`):
  - `\label{eq:Rint}`: `gegenbauerRhoNumPoly`, `algebraMap_gegenbauerRhoNumPoly_eq`,
    `gegenbauerRecRho_eq_div`, `deriv_gegenbauerRecRho`,
    `derivative_gegenbauerRhoNumPoly_wronskian`, `eval_neg_one_gegenbauerRecRho`,
    `eval_gegenbauerRecRho_eq_intervalIntegral`.
  - `\label{prop:duplicates}`: `gegenbauerTauPoly_snoc_snoc_same`,
    `secondKindGegenbauerPoly_snoc_snoc_same`.
  - `\label{prop:degPtau}`:
    `secondKindGegenbauerPoly_mem_eq_eraseIdx`, `natDegree_gegenbauerTauPoly`,
    `natDegree_gegenbauerTauPoly_cast`, `natDegree_secondKindGegenbauerPoly`,
    `natDegree_secondKindGegenbauerPoly_cast`, `natDegree_gegenbauerTauPoly_of_injective`,
    `natDegree_secondKindGegenbauerPoly_of_injective`.
  - Remark 5.6 (codimension equals `deg τ`):
    `natCard_compl_range_natDegree_secondKindGegenbauerPoly`,
    `injective_natDegree_secondKindGegenbauerPoly`,
    `finite_compl_range_natDegree_secondKindGegenbauerPoly`.

## Formalization Notes

In `arXiv:2110.04059v1`, `\label{prop:degPtau}` (`\label{eq:degtau}` and `\label{eq:degPn}`)
states the degree formulas for `\tau_{\mathbf{m}}^{(\alpha)}` and `C_{\mathbf{m}; i}^{(\alpha)}`
without explicitly excluding zero deformation parameters `t_{m_j} = 0` (note that
`0 > -(\nu_{m_j}^{(\alpha)})^{-1}` lies strictly inside the admissible positivity range
`\label{eq:tconstraints}`). When `t_{m_j} = 0`, the `j`-th step leaves `\tau` and `C_i` unchanged
rather than raising degrees by `2 m_j + 2\alpha`; this is formalized by
`not_printed_prop_degPtau_at_zero`, with the sharp formulas given under `∀ j, t j ≠ 0` (and
unconditionally via filtering `t j ≠ 0` in `natDegree_gegenbauerTauPoly_of_injective` and
`natDegree_secondKindGegenbauerPoly_of_injective`).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Set
open scoped Matrix

namespace Papers.arxiv_2110_04059

/-! ### Section 1: Polynomial numerator, derivative identity, and integral representation -/

/-- Explicit polynomial numerator `S_{m; i₁, i₂}^{(α)}(X; t) ∈ ℝ[X]` of the rational function
`gegenbauerRecRho α m t i₁ i₂` over the denominator `gegenbauerTauPoly α m t`. -/
noncomputable def gegenbauerRhoNumPoly (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i₁ i₂ : ℕ) : ℝ[X] :=
  gegenbauerTauPoly α m t * gegenbauerAntiderivPoly α i₁ i₂ -
    dotProduct (fun ℓ ↦ C (t ℓ) * gegenbauerAntiderivPoly α i₁ (m ℓ))
      ((gegenbauerRMatrix α m t).adjugate.mulVec
        (fun k ↦ gegenbauerAntiderivPoly α (m k) i₂))

/-- Definitional expansion of `gegenbauerRhoNumPoly`. -/
theorem gegenbauerRhoNumPoly_def (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i₁ i₂ : ℕ) :
    gegenbauerRhoNumPoly α m t i₁ i₂ =
      gegenbauerTauPoly α m t * gegenbauerAntiderivPoly α i₁ i₂ -
        dotProduct (fun ℓ ↦ C (t ℓ) * gegenbauerAntiderivPoly α i₁ (m ℓ))
          ((gegenbauerRMatrix α m t).adjugate.mulVec
            (fun k ↦ gegenbauerAntiderivPoly α (m k) i₂)) := by
  rfl

/-- The polynomial numerator `gegenbauerRhoNumPoly α m t i₁ i₂` vanishes at `X = -1`. -/
@[simp, grind =]
theorem eval_neg_one_gegenbauerRhoNumPoly (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i₁ i₂ : ℕ) :
    (gegenbauerRhoNumPoly α m t i₁ i₂).eval (-1) = 0 := by
  rw [gegenbauerRhoNumPoly_def, eval_sub, eval_mul, eval_neg_one_gegenbauerAntiderivPoly,
    mul_zero, zero_sub, neg_eq_zero]
  simp only [dotProduct, Matrix.mulVec, eval_finsetSum, eval_mul,
    eval_neg_one_gegenbauerAntiderivPoly, mul_zero, Finset.sum_const_zero]

/-- `algebraMap (gegenbauerRhoNumPoly α m t i₁ i₂)` equals
`gegenbauerRecTau α m t * gegenbauerRecRho α m t i₁ i₂` in `RatFunc ℝ`. -/
theorem algebraMap_gegenbauerRhoNumPoly_eq (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i₁ i₂ : ℕ) :
    algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerRhoNumPoly α m t i₁ i₂) =
      gegenbauerRecTau α m t * gegenbauerRecRho α m t i₁ i₂ := by
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  set R_rat : Matrix (Fin n) (Fin n) (RatFunc ℝ) := φ.mapMatrix (gegenbauerRMatrix α m t)
  have hu : IsUnit R_rat.det := isUnit_det_map_gegenbauerRMatrix α m t
  have hadj : φ.mapMatrix (gegenbauerRMatrix α m t).adjugate = R_rat.det • R_rat⁻¹ := by
    rw [RingHom.map_adjugate, Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
  have hdet : R_rat.det = gegenbauerRecTau α m t := by
    rw [← RingHom.map_det, ← gegenbauerTauPoly_def,
      algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau]
  rw [gegenbauerRhoNumPoly_def, map_sub, map_mul,
    algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, gegenbauerRecRho_eq_schur, mul_sub]
  congr 1
  have hvec : (fun ℓ ↦ φ ((gegenbauerRMatrix α m t).adjugate.mulVec
        (fun k ↦ gegenbauerAntiderivPoly α (m k) i₂) ℓ)) =
      gegenbauerRecTau α m t •
        (R_rat⁻¹.mulVec (fun k ↦ φ (gegenbauerAntiderivPoly α (m k) i₂))) := by
    funext ℓ
    have hm : φ ((gegenbauerRMatrix α m t).adjugate.mulVec
          (fun k ↦ gegenbauerAntiderivPoly α (m k) i₂) ℓ) =
        ((φ.mapMatrix (gegenbauerRMatrix α m t).adjugate).mulVec
          (fun k ↦ φ (gegenbauerAntiderivPoly α (m k) i₂))) ℓ := by
      simp [Matrix.mulVec, dotProduct]
    rw [hm, hadj, hdet, Matrix.smul_mulVec]
  have hdot : φ (dotProduct (fun ℓ ↦ C (t ℓ) * gegenbauerAntiderivPoly α i₁ (m ℓ))
        ((gegenbauerRMatrix α m t).adjugate.mulVec
          (fun k ↦ gegenbauerAntiderivPoly α (m k) i₂))) =
      dotProduct (fun ℓ ↦ RatFunc.C (t ℓ) * φ (gegenbauerAntiderivPoly α i₁ (m ℓ)))
        (fun ℓ ↦ φ ((gegenbauerRMatrix α m t).adjugate.mulVec
          (fun k ↦ gegenbauerAntiderivPoly α (m k) i₂) ℓ)) := by
    simp [dotProduct, φ]
  rw [hdot, hvec, dotProduct_smul, smul_eq_mul]

/-- Quotient representation of `gegenbauerRecRho` as `gegenbauerRhoNumPoly / gegenbauerTauPoly` in
`RatFunc ℝ`. -/
theorem gegenbauerRecRho_eq_div (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i₁ i₂ : ℕ) :
    gegenbauerRecRho α m t i₁ i₂ =
      algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerRhoNumPoly α m t i₁ i₂) /
        algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerTauPoly α m t) := by
  rw [algebraMap_gegenbauerRhoNumPoly_eq, algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
    mul_div_cancel_left₀ _ (gegenbauerRecTau_ne_zero α m t)]

/-- Formal derivative identity for the recursive rational antiderivative `gegenbauerRecRho`:
`deriv (ρ̃_{n; i₁, i₂}) = π̃_{n; i₁} * π̃_{n; i₂} * W^{(α)} / τ̃_n^2` in `RatFunc ℝ`. -/
theorem deriv_gegenbauerRecRho (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i₁ i₂ : ℕ) :
    RatFunc.deriv (gegenbauerRecRho α m t i₁ i₂) =
      gegenbauerRecPi α m t i₁ * gegenbauerRecPi α m t i₂ *
        algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerWeightPoly α) /
        gegenbauerRecTau α m t ^ 2 := by
  induction n generalizing i₁ i₂ with
  | zero =>
    simp [RatFunc.deriv_algebraMap]
  | succ n ih =>
    set m' := Fin.init m
    set t' := Fin.init t
    set mj := m (Fin.last n)
    set tj := RatFunc.C (t (Fin.last n))
    set W := algebraMap ℝ[X] (RatFunc ℝ) (gegenbauerWeightPoly α)
    have hτ : gegenbauerRecTau α m' t' ≠ 0 := gegenbauerRecTau_ne_zero α m' t'
    have hs : 1 + tj * gegenbauerRecRho α m' t' mj mj ≠ 0 :=
      one_add_mul_gegenbauerRecRho_ne_zero α m' t' mj (t (Fin.last n))
    rw [gegenbauerRecRho_succ, gegenbauerRecPi_succ, gegenbauerRecPi_succ, gegenbauerRecTau_succ]
    dsimp only
    rw [show Fin.init m = m' from rfl, show Fin.init t = t' from rfl,
      show m (Fin.last n) = mj from rfl, show RatFunc.C (t (Fin.last n)) = tj from rfl]
    rw [RatFunc.deriv_sub, RatFunc.deriv_div', RatFunc.deriv_mul, RatFunc.deriv_mul,
      RatFunc.deriv_add, RatFunc.deriv_one, RatFunc.deriv_mul, RatFunc.deriv_C,
      ih m' t' i₁ i₂, ih m' t' i₁ mj, ih m' t' i₂ mj, ih m' t' mj mj]
    field_simp [hτ, hs]
    ring

/-- Polynomial Wronskian identity for `gegenbauerRhoNumPoly` and `gegenbauerTauPoly` in `ℝ[X]`:
`S' * τ - S * τ' = C_{m; i₁}^{(α)} * C_{m; i₂}^{(α)} * W^{(α)}`. -/
theorem derivative_gegenbauerRhoNumPoly_wronskian (α : ℝ) {n : ℕ} (m : Fin n → ℕ)
    (t : Fin n → ℝ) (i₁ i₂ : ℕ) :
    (gegenbauerRhoNumPoly α m t i₁ i₂).derivative * gegenbauerTauPoly α m t -
      gegenbauerRhoNumPoly α m t i₁ i₂ * (gegenbauerTauPoly α m t).derivative =
      secondKindGegenbauerPoly α m t i₁ * secondKindGegenbauerPoly α m t i₂ *
        gegenbauerWeightPoly α := by
  set S := gegenbauerRhoNumPoly α m t i₁ i₂
  set τ := gegenbauerTauPoly α m t
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  have h1 := deriv_gegenbauerRecRho α m t i₁ i₂
  rw [gegenbauerRecRho_eq_div, RatFunc.deriv_div,
    ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
    ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
    ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi] at h1
  have hden : φ (τ ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (gegenbauerTauPoly_ne_zero α m t))
  rw [← map_pow φ τ 2, div_eq_div_iff hden hden] at h1
  have hmul : φ (S.derivative * τ - S * τ.derivative) =
      φ (secondKindGegenbauerPoly α m t i₁ * secondKindGegenbauerPoly α m t i₂ *
        gegenbauerWeightPoly α) := by
    apply mul_right_cancel₀ hden
    simpa only [map_mul] using h1
  exact RatFunc.algebraMap_injective ℝ hmul

/-- Evaluation of a rational-function quotient `algebraMap p / algebraMap q` at a real point `z`
where `q.eval z ≠ 0`. -/
theorem ratFunc_eval_div_algebraMap {p q : ℝ[X]} {z : ℝ} (hq : q.eval z ≠ 0) :
    RatFunc.eval (RingHom.id ℝ) z
      (algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q) =
      p.eval z / q.eval z := by
  set f : RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ) p / algebraMap ℝ[X] (RatFunc ℝ) q
  have hq_ne : q ≠ 0 := fun h0 ↦ hq (by simp [h0])
  have hdvd : f.denom ∣ q := (RatFunc.denom_dvd hq_ne).mpr ⟨p, rfl⟩
  rcases hdvd with ⟨r, hr⟩
  have hden_ne : f.denom.eval z ≠ 0 := by
    intro h0
    apply hq
    rw [hr, eval_mul, h0, zero_mul]
  have hcross : f.num * q = p * f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq_ne).mpr rfl
  have heval := congrArg (eval z) hcross
  simp only [eval_mul] at heval
  change (f.num.eval₂ (RingHom.id ℝ) z) / (f.denom.eval₂ (RingHom.id ℝ) z) = p.eval z / q.eval z
  rw [eval₂_id, eval₂_id, div_eq_div_iff hden_ne hq]
  exact heval

/-- Initial value of `gegenbauerRecRho` at `z = -1`: evaluating `gegenbauerRecRho α m t i₁ i₂` at
`-1` yields `0` for all `α`, `m`, `t`, `i₁`, `i₂`. -/
@[simp, grind =]
theorem eval_neg_one_gegenbauerRecRho (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (i₁ i₂ : ℕ) :
    RatFunc.eval (RingHom.id ℝ) (-1) (gegenbauerRecRho α m t i₁ i₂) = 0 := by
  rw [gegenbauerRecRho_eq_div,
    ratFunc_eval_div_algebraMap (by simp : (gegenbauerTauPoly α m t).eval (-1) ≠ 0)]
  simp

/-- Analytic integral representation of `gegenbauerRecRho` on `[-1, 1]`: when `α` is a positive
half-integer and `gegenbauerTauPoly α m t` has no zeros on `[-1, 1]`, evaluating
`gegenbauerRecRho α m t i₁ i₂` at `z ∈ [-1, 1]` equals
`∫ u in -1..z, C_{m; i₁}^{(α)}(u) C_{m; i₂}^{(α)}(u) ((1 - u^2)^{α - 1/2} / τ_{m}^{(α)}(u)^2)`. -/
theorem eval_gegenbauerRecRho_eq_intervalIntegral {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ)
    (hτ : ∀ u ∈ Icc (-1 : ℝ) 1, (gegenbauerTauPoly α m t).eval u ≠ 0)
    (i₁ i₂ : ℕ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    RatFunc.eval (RingHom.id ℝ) z (gegenbauerRecRho α m t i₁ i₂) =
      ∫ u in (-1 : ℝ)..z,
        (secondKindGegenbauerPoly α m t i₁).eval u *
          (secondKindGegenbauerPoly α m t i₂).eval u *
          ((1 - u ^ 2) ^ (α - 1 / 2) / ((gegenbauerTauPoly α m t).eval u) ^ 2) := by
  set S := gegenbauerRhoNumPoly α m t i₁ i₂
  set τ := gegenbauerTauPoly α m t
  set g : ℝ → ℝ := fun u ↦ S.eval u / τ.eval u
  set g' : ℝ → ℝ := fun u ↦
    (secondKindGegenbauerPoly α m t i₁).eval u *
      (secondKindGegenbauerPoly α m t i₂).eval u *
      ((1 - u ^ 2) ^ (α - 1 / 2) / (τ.eval u) ^ 2)
  have huIcc_eq : uIcc (-1 : ℝ) z = Icc (-1 : ℝ) z := uIcc_of_le hz.1
  have hIcc_sub : Icc (-1 : ℝ) z ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc_right hz.2
  have hderiv : ∀ u ∈ uIcc (-1 : ℝ) z, HasDerivAt g (g' u) u := by
    intro u hu
    rw [huIcc_eq] at hu
    have hτu : τ.eval u ≠ 0 := hτ u (hIcc_sub hu)
    have hd := (S.hasDerivAt u).div (τ.hasDerivAt u) hτu
    have hw := congrArg (eval u) (derivative_gegenbauerRhoNumPoly_wronskian α m t i₁ i₂)
    simp only [eval_sub, eval_mul, eval_gegenbauerWeightPoly_eq_rpow hα] at hw
    have heq : (S.derivative.eval u * τ.eval u - S.eval u * τ.derivative.eval u) / τ.eval u ^ 2 =
        g' u := by
      dsimp only [S, τ, g']
      rw [hw, mul_div_assoc]
    rwa [heq] at hd
  have hcont : ContinuousOn g' (Icc (-1 : ℝ) z) := by
    have hnum : ContinuousOn
        (fun u ↦ (secondKindGegenbauerPoly α m t i₁ *
          secondKindGegenbauerPoly α m t i₂ * gegenbauerWeightPoly α).eval u)
        (Icc (-1 : ℝ) z) :=
      (Polynomial.continuous _).continuousOn
    have hden : ContinuousOn (fun u ↦ (τ.eval u) ^ 2) (Icc (-1 : ℝ) z) :=
      (τ.continuous.pow 2).continuousOn
    have hcongr : EqOn g'
        (fun u ↦ (secondKindGegenbauerPoly α m t i₁ *
          secondKindGegenbauerPoly α m t i₂ * gegenbauerWeightPoly α).eval u / (τ.eval u) ^ 2)
        (Icc (-1 : ℝ) z) := by
      intro u _
      simp only [eval_mul, eval_gegenbauerWeightPoly_eq_rpow hα, g', mul_div_assoc]
    exact (hnum.div hden fun u hu ↦ pow_ne_zero 2 (hτ u (hIcc_sub hu))).congr hcongr
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc hz.1)
  have hg_neg_one : g (-1) = 0 := by simp [g, S, τ]
  rw [gegenbauerRecRho_eq_div, ratFunc_eval_div_algebraMap (hτ z hz)]
  change g z = ∫ u in (-1 : ℝ)..z, g' u
  rw [hftc, hg_neg_one, sub_zero]

/-! ### Section 2: Reduction of duplicate indices -/

/-- Repeated application of a confluent Darboux step at the same index `j` adds the deformation
parameters in `gegenbauerTauPoly`: `τ_{(m, j, j)}((t, t_j, t_j')) = τ_{(m, j)}((t, t_j + t_j'))`.
-/
theorem gegenbauerTauPoly_snoc_snoc_same (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (j : ℕ) (tj tj' : ℝ) :
    gegenbauerTauPoly α (Fin.snoc (Fin.snoc m j) j) (Fin.snoc (Fin.snoc t tj) tj') =
      gegenbauerTauPoly α (Fin.snoc m j) (Fin.snoc t (tj + tj')) := by
  apply RatFunc.algebraMap_injective ℝ
  rw [algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
    algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
    gegenbauerRecTau_snoc, gegenbauerRecTau_snoc, gegenbauerRecTau_snoc, gegenbauerRecRho_snoc]
  have hs : 1 + RatFunc.C tj * gegenbauerRecRho α m t j j ≠ 0 :=
    one_add_mul_gegenbauerRecRho_ne_zero α m t j tj
  rw [map_add]
  apply mul_left_cancel₀ hs
  field_simp [hs]
  ring

/-- Repeated application of a confluent Darboux step at the same index `j` adds the deformation
parameters in `secondKindGegenbauerPoly`:
`C_{(m, j, j); i}((t, t_j, t_j')) = C_{(m, j); i}((t, t_j + t_j'))`. -/
theorem secondKindGegenbauerPoly_snoc_snoc_same (α : ℝ) {n : ℕ} (m : Fin n → ℕ)
    (t : Fin n → ℝ) (j : ℕ) (tj tj' : ℝ) (i : ℕ) :
    secondKindGegenbauerPoly α (Fin.snoc (Fin.snoc m j) j) (Fin.snoc (Fin.snoc t tj) tj') i =
      secondKindGegenbauerPoly α (Fin.snoc m j) (Fin.snoc t (tj + tj')) i := by
  apply RatFunc.algebraMap_injective ℝ
  rw [algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
    algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
    gegenbauerRecPi_snoc, gegenbauerRecPi_snoc, gegenbauerRecPi_snoc, gegenbauerRecPi_snoc,
    gegenbauerRecRho_snoc, gegenbauerRecRho_snoc]
  have hs : 1 + RatFunc.C tj * gegenbauerRecRho α m t j j ≠ 0 :=
    one_add_mul_gegenbauerRecRho_ne_zero α m t j tj
  rw [map_add]
  apply mul_left_cancel₀ hs
  field_simp [hs]
  ring

/-! ### Section 3: Degree formulas, codimension, and unconditional degree injectivity -/

section DegreeFormulas

private def finSumUnitEquiv (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last n)
  invFun := Fin.lastCases (Sum.inr ()) Sum.inl
  left_inv x := by rcases x with k | ⟨⟩ <;> simp
  right_inv x := Fin.lastCases (by simp) (fun k ↦ by simp) x

private lemma eval_gegenbauerRMatrix_zero_col {α : ℝ} {n : ℕ} (m : Fin (n + 1) → ℕ)
    (t : Fin (n + 1) → ℝ) (htn : t (Fin.last n) = 0) :
    gegenbauerRMatrix α m t =
      Matrix.reindex (finSumUnitEquiv n) (finSumUnitEquiv n)
        (Matrix.fromBlocks (gegenbauerRMatrix α (Fin.init m) (Fin.init t)) 0
          (Matrix.of fun (_ : Unit) (ℓ : Fin n) ↦
            C (t (Fin.castSucc ℓ)) *
              gegenbauerAntiderivPoly α (m (Fin.last n)) (m (Fin.castSucc ℓ)))
          1) := by
  ext x y
  refine Fin.lastCases ?_ (fun i ↦ ?_) x <;> refine Fin.lastCases ?_ (fun j ↦ ?_) y
  · simp [htn, Matrix.reindex_apply, Matrix.submatrix_apply, finSumUnitEquiv]
  · have hne : Fin.last n ≠ Fin.castSucc j := (Fin.castSucc_ne_last j).symm
    simp [hne, Matrix.reindex_apply, Matrix.submatrix_apply, finSumUnitEquiv]
  · have hne : Fin.castSucc i ≠ Fin.last n := Fin.castSucc_ne_last i
    simp [htn, hne, Matrix.reindex_apply, Matrix.submatrix_apply, finSumUnitEquiv]
  · simp [Fin.castSucc_inj, Matrix.reindex_apply, Matrix.submatrix_apply, finSumUnitEquiv,
      Fin.init]

/-- If the last deformation parameter `t (Fin.last n) = 0`, `gegenbauerTauPoly` reduces to the
initial `n`-tuple. -/
theorem gegenbauerTauPoly_init_of_last_eq_zero (α : ℝ) {n : ℕ} (m : Fin (n + 1) → ℕ)
    (t : Fin (n + 1) → ℝ) (htn : t (Fin.last n) = 0) :
    gegenbauerTauPoly α m t = gegenbauerTauPoly α (Fin.init m) (Fin.init t) := by
  rw [gegenbauerTauPoly_def, eval_gegenbauerRMatrix_zero_col m t htn,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_one₂₂]
  simp [gegenbauerTauPoly_def]

/-- If the last deformation parameter `t (Fin.last n) = 0`, `secondKindGegenbauerPoly` reduces to
the initial `n`-tuple. -/
theorem secondKindGegenbauerPoly_init_of_last_eq_zero (α : ℝ) {n : ℕ} (m : Fin (n + 1) → ℕ)
    (t : Fin (n + 1) → ℝ) (htn : t (Fin.last n) = 0) (i : ℕ) :
    secondKindGegenbauerPoly α m t i =
      secondKindGegenbauerPoly α (Fin.init m) (Fin.init t) i := by
  apply RatFunc.algebraMap_injective ℝ
  rw [algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
    algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi, gegenbauerRecPi_succ]
  simp [htn]

/-- For any index `k`, `C_{m; m_k}^{(α)}` equals the polynomial with the `k`-th step omitted:
`C_{m; m_k}^{(α)} = C_{(m_1, ..., \widehat{m_k}, ..., m_n); m_k}^{(α)}`. -/
theorem secondKindGegenbauerPoly_mem_eq_eraseIdx (α : ℝ) {n : ℕ} (m : Fin (n + 1) → ℕ)
    (t : Fin (n + 1) → ℝ) (k : Fin (n + 1)) :
    secondKindGegenbauerPoly α m t (m k) =
      secondKindGegenbauerPoly α (m ∘ k.succAbove) (t ∘ k.succAbove) (m k) := by
  let e : Fin (n + 1) ≃ Fin n ⊕ Unit := (finSuccEquiv' k).trans
    (Equiv.optionEquivSumPUnit (Fin n))
  let σ : Equiv.Perm (Fin (n + 1)) := (finSumUnitEquiv n).symm.trans e.symm
  have hσ_last : σ (Fin.last n) = k := by
    have h1 : (finSumUnitEquiv n).symm (Fin.last n) = Sum.inr () :=
      (finSumUnitEquiv n).symm_apply_eq.mpr rfl
    change (finSuccEquiv' k).symm ((Equiv.optionEquivSumPUnit (Fin n)).symm
      ((finSumUnitEquiv n).symm (Fin.last n))) = k
    rw [h1]
    simp
  have hσ_cast : ∀ j : Fin n, σ (Fin.castSucc j) = k.succAbove j := by
    intro j
    have h1 : (finSumUnitEquiv n).symm (Fin.castSucc j) = Sum.inl j :=
      (finSumUnitEquiv n).symm_apply_eq.mpr rfl
    change (finSuccEquiv' k).symm ((Equiv.optionEquivSumPUnit (Fin n)).symm
      ((finSumUnitEquiv n).symm (Fin.castSucc j))) = k.succAbove j
    rw [h1]
    simp
  have hinit_m : Fin.init (m ∘ σ) = m ∘ k.succAbove := by
    ext j
    simp [Fin.init, hσ_cast]
  have hinit_t : Fin.init (t ∘ σ) = t ∘ k.succAbove := by
    ext j
    simp [Fin.init, hσ_cast]
  have h_eq : secondKindGegenbauerPoly α m t (m k) =
      secondKindGegenbauerPoly α (m ∘ σ) (t ∘ σ) (m k) :=
    (secondKindGegenbauerPoly_comp_perm α m t σ (m k)).symm
  rw [h_eq]
  apply RatFunc.algebraMap_injective ℝ
  rw [algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
    algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi, gegenbauerRecPi_succ]
  dsimp only
  rw [hinit_m, hinit_t]
  simp_rw [Function.comp_apply, hσ_last]
  ring

private lemma wronskian_deg_top {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hp0 : 0 < p.natDegree)
    (hne : p.natDegree ≠ q.natDegree) :
    (p.derivative * q - p * q.derivative).natDegree = p.natDegree + q.natDegree - 1 ∧
      (p.derivative * q - p * q.derivative).leadingCoeff =
        ((p.natDegree : ℝ) - q.natDegree) * p.leadingCoeff * q.leadingCoeff := by
  have hpd_ne : p.derivative ≠ 0 := derivative_ne_zero.mpr hp0.ne'
  have h1_deg : (p.derivative * q).natDegree = p.natDegree + q.natDegree - 1 := by
    rw [natDegree_mul hpd_ne hq, natDegree_derivative]; omega
  by_cases hq0 : q.natDegree = 0
  · have hq_d0 : q.derivative = 0 := derivative_eq_zero.mpr hq0
    rw [hq_d0, mul_zero, sub_zero, h1_deg, leadingCoeff_mul, leadingCoeff_derivative, hq0]
    refine ⟨rfl, ?_⟩
    simp only [Nat.cast_zero, sub_zero]
    ring
  · have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero hq0
    have hqd_ne : q.derivative ≠ 0 := derivative_ne_zero.mpr hq_pos.ne'
    have h2_deg : (p * q.derivative).natDegree = p.natDegree + q.natDegree - 1 := by
      rw [natDegree_mul hp hqd_ne, natDegree_derivative]; omega
    have hdiff_ne : (p.derivative * q).leadingCoeff - (p * q.derivative).leadingCoeff ≠ 0 := by
      rw [leadingCoeff_mul, leadingCoeff_derivative, leadingCoeff_mul, leadingCoeff_derivative]
      have hnz : ((p.natDegree : ℝ) - q.natDegree) * p.leadingCoeff * q.leadingCoeff ≠ 0 :=
        mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hne))
          (leadingCoeff_ne_zero.mpr hp)) (leadingCoeff_ne_zero.mpr hq)
      convert hnz using 1; ring
    have hdeg' : (p.derivative * q).degree = (p * q.derivative).degree := by
      rw [degree_eq_natDegree (mul_ne_zero hpd_ne hq),
        degree_eq_natDegree (mul_ne_zero hp hqd_ne), h1_deg, h2_deg]
    have hadd_deg := degree_add_eq_of_leadingCoeff_add_ne_zero (p := p.derivative * q)
      (q := -(p * q.derivative)) (by rwa [leadingCoeff_neg, ← sub_eq_add_neg])
    rw [← sub_eq_add_neg, degree_neg, hdeg', max_self] at hadd_deg
    have hdeg_sub : (p.derivative * q - p * q.derivative).natDegree =
        p.natDegree + q.natDegree - 1 := by
      have h1 : (p.derivative * q - p * q.derivative).degree =
          (p.natDegree + q.natDegree - 1 : ℕ) :=
        hadd_deg.trans (by rw [degree_eq_natDegree (mul_ne_zero hp hqd_ne), h2_deg])
      exact natDegree_eq_of_degree_eq_some h1
    refine ⟨hdeg_sub, ?_⟩
    rw [← coeff_natDegree, hdeg_sub, coeff_sub]
    have hc1 : (p.derivative * q).coeff (p.natDegree + q.natDegree - 1) =
        (p.natDegree : ℝ) * p.leadingCoeff * q.leadingCoeff := by
      rw [← h1_deg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_derivative]; ring
    have hc2 : (p * q.derivative).coeff (p.natDegree + q.natDegree - 1) =
        (q.natDegree : ℝ) * p.leadingCoeff * q.leadingCoeff := by
      rw [← h2_deg, coeff_natDegree, leadingCoeff_mul, leadingCoeff_derivative]; ring
    rw [hc1, hc2]; ring

private lemma wronskian_degree_and_lc {S τ R : ℝ[X]} (hτ : τ ≠ 0)
    (hS_tau_eval : S.eval (-1) = 0 ∧ τ.eval (-1) = 1)
    (hw : S.derivative * τ - S * τ.derivative = R)
    (hR : R ≠ 0) (hR_deg : 2 * τ.natDegree < R.natDegree + 1) :
    S.natDegree = R.natDegree + 1 - τ.natDegree ∧
      S.leadingCoeff = R.leadingCoeff / (((R.natDegree + 1 : ℤ) - 2 * τ.natDegree : ℤ) *
        τ.leadingCoeff) := by
  have hτ_lc : τ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hτ
  have hS_ne : S ≠ 0 := fun h0 ↦ by
    rw [h0, derivative_zero, zero_mul] at hw
    exact hR (by simpa using hw.symm)
  have hS_pos : 0 < S.natDegree := by
    by_contra h0
    rcases natDegree_eq_zero.mp (by omega : S.natDegree = 0) with ⟨c, rfl⟩
    exact hS_ne (by simp [show c = 0 by simpa using hS_tau_eval.1])
  have hS_ne_tau : S.natDegree ≠ τ.natDegree := by
    intro heq
    set c := S.leadingCoeff / τ.leadingCoeff
    set S₁ := S - C c * τ
    have hS₁_ne : S₁ ≠ 0 := fun h0 ↦ by
      have hev := hS_tau_eval.1
      rw [sub_eq_zero.mp h0, eval_mul, eval_C, hS_tau_eval.2, mul_one] at hev
      exact leadingCoeff_ne_zero.mpr hS_ne ((div_eq_zero_iff.mp hev).resolve_right hτ_lc)
    have hw₁ : S₁.derivative * τ - S₁ * τ.derivative = R := by
      dsimp only [S₁]; rw [derivative_sub, derivative_C_mul]; linear_combination hw
    have hc_ne : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hS_ne) hτ_lc
    have hS₁_lt : S₁.natDegree < S.natDegree := by
      have hle : S₁.natDegree ≤ S.natDegree :=
        (natDegree_sub_le S (C c * τ)).trans (max_le le_rfl (by rw [natDegree_C_mul hc_ne, heq]))
      refine lt_of_le_of_ne hle fun h ↦ leadingCoeff_ne_zero.mpr hS₁_ne ?_
      rw [← coeff_natDegree, h]
      simp only [S₁, coeff_sub, coeff_C_mul, coeff_natDegree]
      rw [heq, coeff_natDegree]
      simp only [c, div_mul_cancel₀ _ hτ_lc, sub_self]
    by_cases h0 : S₁.natDegree = 0
    · have hτ_pos : 0 < τ.natDegree := by omega
      have hdeg := natDegree_mul hS₁_ne (derivative_ne_zero.mpr hτ_pos.ne')
      rw [h0, zero_add, natDegree_derivative] at hdeg
      rw [← hw₁, derivative_eq_zero.mpr h0, zero_mul, zero_sub, natDegree_neg, hdeg] at hR_deg
      omega
    · have htop := (wronskian_deg_top hS₁_ne hτ (Nat.pos_of_ne_zero h0) (by omega)).1
      rw [hw₁] at htop; omega
  obtain ⟨htop_deg, htop_lc⟩ := wronskian_deg_top hS_ne hτ hS_pos hS_ne_tau
  rw [hw] at htop_deg htop_lc
  have hdeg_out : S.natDegree = R.natDegree + 1 - τ.natDegree := by omega
  refine ⟨hdeg_out, ?_⟩
  have hdiff_cast : ((S.natDegree : ℝ) - τ.natDegree) =
      (((R.natDegree + 1 : ℤ) - 2 * τ.natDegree : ℤ) : ℝ) := by
    have hle : τ.natDegree ≤ R.natDegree + 1 := by omega
    rw [hdeg_out, Nat.cast_sub hle]; push_cast; ring
  have hden_ne : (((R.natDegree + 1 : ℤ) - 2 * τ.natDegree : ℤ) : ℝ) * τ.leadingCoeff ≠ 0 := by
    rw [← hdiff_cast]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hS_ne_tau)) hτ_lc
  rw [hdiff_cast] at htop_lc
  exact (eq_div_iff hden_ne).mpr (by linarith)

private lemma natDegree_gegenbauerWeightPoly_and_lc {α : ℝ} :
    (gegenbauerWeightPoly α).natDegree = 2 * ⌊α - 1 / 2⌋₊ ∧
      (gegenbauerWeightPoly α).leadingCoeff = (-1 : ℝ) ^ ⌊α - 1 / 2⌋₊ ∧
      gegenbauerWeightPoly α ≠ 0 := by
  set k := ⌊α - 1 / 2⌋₊
  have h1x : (1 - X ^ 2 : ℝ[X]) = -(X ^ 2 - 1) := by ring
  have hmon : (X ^ 2 - 1 : ℝ[X]).Monic := monic_X_pow_sub_C 1 (by decide)
  have hdeg1 : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
    rw [h1x, natDegree_neg, ← C_1, natDegree_X_pow_sub_C]
  have hlc1 : (1 - X ^ 2 : ℝ[X]).leadingCoeff = -1 := by
    rw [h1x, leadingCoeff_neg, hmon.leadingCoeff]
  have hne1 : ((1 - X ^ 2 : ℝ[X]).leadingCoeff) ^ k ≠ 0 := by
    rw [hlc1]; exact pow_ne_zero k (by norm_num)
  rw [gegenbauerWeightPoly_def]
  change ((1 - X ^ 2 : ℝ[X]) ^ k).natDegree = 2 * k ∧
    ((1 - X ^ 2 : ℝ[X]) ^ k).leadingCoeff = (-1 : ℝ) ^ k ∧
    (1 - X ^ 2 : ℝ[X]) ^ k ≠ 0
  refine ⟨by rw [natDegree_pow' hne1, hdeg1]; ring,
    by rw [leadingCoeff_pow' hne1, hlc1],
    fun h0 ↦ hne1 (by rw [← leadingCoeff_pow' hne1, h0, leadingCoeff_zero])⟩

private lemma natDegree_tau_pi_rho_of_inj_nonzero {α : ℝ} (hα : IsPosHalfInt α) :
    ∀ {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ),
      Function.Injective m → (∀ j, t j ≠ 0) →
      (gegenbauerTauPoly α m t).natDegree =
          ∑ j : Fin n, (2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1) ∧
        (∀ i : ℕ, (secondKindGegenbauerPoly α m t i).natDegree =
          (gegenbauerTauPoly α m t).natDegree + i -
            if i ∈ Set.range m then 2 * i + 2 * ⌊α - 1 / 2⌋₊ + 1 else 0) := by
  intro n
  induction n with
  | zero => intro m t _ _; exact ⟨by simp, fun i ↦ by simp [natDegree_gegenbauerPoly hα.pos]⟩
  | succ n ih =>
    intro m t hm ht
    set m' := Fin.init m; set t' := Fin.init t
    set μ := m (Fin.last n); set s := t (Fin.last n)
    have hm' : Function.Injective m' := fun x y hxy ↦ Fin.castSucc_injective n (hm hxy)
    have ht' : ∀ j : Fin n, t' j ≠ 0 := fun j ↦ ht j.castSucc
    have hs : s ≠ 0 := ht (Fin.last n)
    have hμ_notin : μ ∉ Set.range m' := fun ⟨j, hj⟩ ↦ Fin.castSucc_ne_last j (hm hj)
    obtain ⟨hdeg_tau', hdeg_pi'⟩ := ih m' t' hm' ht'
    set D : ℕ := (gegenbauerTauPoly α m' t').natDegree
    have hτ'_ne : gegenbauerTauPoly α m' t' ≠ 0 := gegenbauerTauPoly_ne_zero α m' t'
    obtain ⟨hW_deg, hW_lc, hW_ne⟩ := natDegree_gegenbauerWeightPoly_and_lc (α := α)
    have hS_step : ∀ a b : ℕ, a ∉ Set.range m' → b ∉ Set.range m' →
        (gegenbauerRhoNumPoly α m' t' a b).natDegree = D + a + b + 2 * ⌊α - 1 / 2⌋₊ + 1 ∧
          (gegenbauerRhoNumPoly α m' t' a b).leadingCoeff =
            (-1 : ℝ) ^ ⌊α - 1 / 2⌋₊ *
              (secondKindGegenbauerPoly α m' t' a).leadingCoeff *
              (secondKindGegenbauerPoly α m' t' b).leadingCoeff /
              (((a + b + 2 * ⌊α - 1 / 2⌋₊ + 1 : ℕ) : ℝ) *
                (gegenbauerTauPoly α m' t').leadingCoeff) ∧
          gegenbauerRhoNumPoly α m' t' a b ≠ 0 := by
      intro a b ha hb
      set Ca := secondKindGegenbauerPoly α m' t' a
      set Cb := secondKindGegenbauerPoly α m' t' b
      set W := gegenbauerWeightPoly α
      have hCa_ne := secondKindGegenbauerPoly_ne_zero hα m' t' a
      have hCb_ne := secondKindGegenbauerPoly_ne_zero hα m' t' b
      have hR_ne : Ca * Cb * W ≠ 0 := mul_ne_zero (mul_ne_zero hCa_ne hCb_ne) hW_ne
      have hCa_deg : Ca.natDegree = D + a := by simpa [D, ha] using hdeg_pi' a
      have hCb_deg : Cb.natDegree = D + b := by simpa [D, hb] using hdeg_pi' b
      have hR_deg : (Ca * Cb * W).natDegree = 2 * D + a + b + 2 * ⌊α - 1 / 2⌋₊ := by
        rw [natDegree_mul (mul_ne_zero hCa_ne hCb_ne) hW_ne, natDegree_mul hCa_ne hCb_ne,
          hCa_deg, hCb_deg, hW_deg]; ring
      have hR_lc : (Ca * Cb * W).leadingCoeff =
          (-1 : ℝ) ^ ⌊α - 1 / 2⌋₊ * Ca.leadingCoeff * Cb.leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_mul, hW_lc]; ring
      have hw := derivative_gegenbauerRhoNumPoly_wronskian α m' t' a b
      obtain ⟨hS_deg, hS_lc⟩ := wronskian_degree_and_lc hτ'_ne
        ⟨eval_neg_one_gegenbauerRhoNumPoly α m' t' a b, eval_neg_one_gegenbauerTauPoly α m' t'⟩
        hw hR_ne (by rw [hR_deg]; omega)
      have hz : ((2 * D + a + b + 2 * ⌊α - 1 / 2⌋₊ : ℕ) + 1 : ℤ) - 2 * (D : ℤ) =
          ((a + b + 2 * ⌊α - 1 / 2⌋₊ + 1 : ℕ) : ℤ) := by omega
      have hS_ne : gegenbauerRhoNumPoly α m' t' a b ≠ 0 := fun h0 ↦ by
        rw [h0, derivative_zero, zero_mul] at hw
        exact hR_ne (by simpa using hw.symm)
      refine ⟨by rw [hR_deg] at hS_deg; change _ = _ at hS_deg; omega, ?_, hS_ne⟩
      rw [hS_lc, hR_lc, hR_deg]; congr 2; rw [hz, Int.cast_natCast]
    have htau_eq : gegenbauerTauPoly α m t =
        gegenbauerTauPoly α m' t' + C s * gegenbauerRhoNumPoly α m' t' μ μ := by
      refine mul_right_cancel₀ hτ'_ne (RatFunc.algebraMap_injective ℝ ?_)
      simp only [map_mul, map_add, algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau]
      rw [gegenbauerRecTau_succ, gegenbauerRecRho_eq_div,
        ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau]
      rw [show Fin.init m = m' from rfl, show Fin.init t = t' from rfl,
        show m (Fin.last n) = μ from rfl, show t (Fin.last n) = s from rfl,
        ← RatFunc.algebraMap_C]
      field_simp [RatFunc.algebraMap_ne_zero hτ'_ne]
    obtain ⟨hSμμ_deg, hSμμ_lc, hSμμ_ne⟩ := hS_step μ μ hμ_notin hμ_notin
    have hCs_deg : (C s * gegenbauerRhoNumPoly α m' t' μ μ).natDegree =
        D + 2 * μ + 2 * ⌊α - 1 / 2⌋₊ + 1 := by rw [natDegree_C_mul hs, hSμμ_deg]; ring
    have hdeg_tau : (gegenbauerTauPoly α m t).natDegree =
        D + (2 * μ + 2 * ⌊α - 1 / 2⌋₊ + 1) := by
      rw [htau_eq, natDegree_add_eq_right_of_natDegree_lt (by rw [hCs_deg]; omega), hCs_deg]; ring
    have hdeg_tau_sum : (gegenbauerTauPoly α m t).natDegree =
        ∑ j : Fin (n + 1), (2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1) := by
      rw [hdeg_tau, Fin.sum_univ_castSucc, hdeg_tau']; rfl
    refine ⟨hdeg_tau_sum, fun i ↦ ?_⟩
    by_cases him : i ∈ Set.range m
    · rcases him with ⟨k, rfl⟩
      rw [secondKindGegenbauerPoly_mem_eq_eraseIdx α m t k]
      obtain ⟨hdeg_tau_er, hdeg_pi_er⟩ := ih (m ∘ k.succAbove) (t ∘ k.succAbove)
        (hm.comp Fin.succAbove_right_injective) (fun j ↦ ht (k.succAbove j))
      have hmk_notin : m k ∉ Set.range (m ∘ k.succAbove) :=
        fun ⟨j, hj⟩ ↦ Fin.succAbove_ne k j (hm hj)
      rw [hdeg_pi_er (m k)]
      simp only [hmk_notin, ↓reduceIte, Set.mem_range, exists_apply_eq_apply, tsub_zero]
      have hsum_split := Fin.sum_univ_succAbove
        (fun r : Fin (n + 1) ↦ 2 * m r + 2 * ⌊α - 1 / 2⌋₊ + 1) k
      rw [hdeg_tau_er] at *
      dsimp only [Function.comp_apply] at *
      omega
    · have hi_notin : i ∉ Set.range m' := fun ⟨j, hj⟩ ↦ him ⟨j.castSucc, hj⟩
      have hi_ne_μ : i ≠ μ := fun h ↦ him ⟨Fin.last n, h.symm⟩
      simp only [him, ↓reduceIte, tsub_zero]
      have hpi_rec : secondKindGegenbauerPoly α m t i * gegenbauerTauPoly α m' t' =
          (gegenbauerTauPoly α m' t' + C s * gegenbauerRhoNumPoly α m' t' μ μ) *
            secondKindGegenbauerPoly α m' t' i -
            C s * gegenbauerRhoNumPoly α m' t' i μ * secondKindGegenbauerPoly α m' t' μ := by
        apply RatFunc.algebraMap_injective ℝ
        simp only [map_sub, map_mul, map_add,
          algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi]
        rw [gegenbauerRecPi_succ]
        dsimp only
        rw [show Fin.init m = m' from rfl, show Fin.init t = t' from rfl,
          show m (Fin.last n) = μ from rfl, show t (Fin.last n) = s from rfl,
          gegenbauerRecRho_eq_div, gegenbauerRecRho_eq_div,
          ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
          ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
          ← RatFunc.algebraMap_C]
        field_simp [RatFunc.algebraMap_ne_zero hτ'_ne]
      obtain ⟨hSiμ_deg, hSiμ_lc, hSiμ_ne⟩ := hS_step i μ hi_notin hμ_notin
      set P₁ := gegenbauerTauPoly α m' t' * secondKindGegenbauerPoly α m' t' i
      set T₁ := gegenbauerRhoNumPoly α m' t' μ μ * secondKindGegenbauerPoly α m' t' i
      set T₂ := gegenbauerRhoNumPoly α m' t' i μ * secondKindGegenbauerPoly α m' t' μ
      set P₂ := C s * (T₁ - T₂)
      have hCμ_ne := secondKindGegenbauerPoly_ne_zero hα m' t' μ
      have hCi_ne := secondKindGegenbauerPoly_ne_zero hα m' t' i
      have hCμ_deg : (secondKindGegenbauerPoly α m' t' μ).natDegree = D + μ := by
        simpa [D, hμ_notin] using hdeg_pi' μ
      have hCi_deg : (secondKindGegenbauerPoly α m' t' i).natDegree = D + i := by
        simpa [D, hi_notin] using hdeg_pi' i
      have hT₁_deg : T₁.natDegree = 2 * D + 2 * μ + i + 2 * ⌊α - 1 / 2⌋₊ + 1 := by
        rw [natDegree_mul hSμμ_ne hCi_ne, hSμμ_deg, hCi_deg]; ring
      have hT₂_deg : T₂.natDegree = 2 * D + 2 * μ + i + 2 * ⌊α - 1 / 2⌋₊ + 1 := by
        rw [natDegree_mul hSiμ_ne hCμ_ne, hSiμ_deg, hCμ_deg]; ring
      have hT_lc_ne : T₁.leadingCoeff - T₂.leadingCoeff ≠ 0 := by
        dsimp only [T₁, T₂]
        rw [leadingCoeff_mul, leadingCoeff_mul, hSμμ_lc, hSiμ_lc]
        set d1 : ℕ := μ + μ + 2 * ⌊α - 1 / 2⌋₊ + 1
        set d2 : ℕ := i + μ + 2 * ⌊α - 1 / 2⌋₊ + 1
        have hd12 : (d1 : ℝ) ≠ d2 := by exact_mod_cast (by omega : d1 ≠ d2)
        have heq_num : (-1 : ℝ) ^ ⌊α - 1 / 2⌋₊ *
              (secondKindGegenbauerPoly α m' t' μ).leadingCoeff *
              (secondKindGegenbauerPoly α m' t' μ).leadingCoeff /
              ((d1 : ℝ) * (gegenbauerTauPoly α m' t').leadingCoeff) *
              (secondKindGegenbauerPoly α m' t' i).leadingCoeff -
            (-1 : ℝ) ^ ⌊α - 1 / 2⌋₊ *
              (secondKindGegenbauerPoly α m' t' i).leadingCoeff *
              (secondKindGegenbauerPoly α m' t' μ).leadingCoeff /
              ((d2 : ℝ) * (gegenbauerTauPoly α m' t').leadingCoeff) *
              (secondKindGegenbauerPoly α m' t' μ).leadingCoeff =
            (-1 : ℝ) ^ ⌊α - 1 / 2⌋₊ * (secondKindGegenbauerPoly α m' t' μ).leadingCoeff ^ 2 *
              (secondKindGegenbauerPoly α m' t' i).leadingCoeff * ((d1 : ℝ)⁻¹ - (d2 : ℝ)⁻¹) /
              (gegenbauerTauPoly α m' t').leadingCoeff := by ring
        rw [heq_num]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hCμ_ne))) (leadingCoeff_ne_zero.mpr hCi_ne))
          (fun h0 ↦ hd12 (inv_injective (sub_eq_zero.mp h0)))) (leadingCoeff_ne_zero.mpr hτ'_ne)
      have hT_deg : (T₁ - T₂).natDegree = 2 * D + 2 * μ + i + 2 * ⌊α - 1 / 2⌋₊ + 1 := by
        have hdeg' : T₁.degree = T₂.degree := by
          rw [degree_eq_natDegree (mul_ne_zero hSμμ_ne hCi_ne),
            degree_eq_natDegree (mul_ne_zero hSiμ_ne hCμ_ne), hT₁_deg, hT₂_deg]
        have h1 := degree_add_eq_of_leadingCoeff_add_ne_zero (p := T₁) (q := -T₂)
          (by rwa [leadingCoeff_neg, ← sub_eq_add_neg])
        rw [← sub_eq_add_neg, degree_neg, hdeg', max_self] at h1
        have h2 : (T₁ - T₂).degree = (2 * D + 2 * μ + i + 2 * ⌊α - 1 / 2⌋₊ + 1 : ℕ) :=
          h1.trans (by rw [degree_eq_natDegree (mul_ne_zero hSiμ_ne hCμ_ne), hT₂_deg])
        exact natDegree_eq_of_degree_eq_some h2
      have hP₂_deg : P₂.natDegree = 2 * D + 2 * μ + i + 2 * ⌊α - 1 / 2⌋₊ + 1 := by
        dsimp only [P₂]; rw [natDegree_C_mul hs, hT_deg]
      have hP₁_deg : P₁.natDegree ≤ 2 * D + i :=
        natDegree_mul_le.trans (by rw [hCi_deg]; omega)
      have hprod_deg : (secondKindGegenbauerPoly α m t i * gegenbauerTauPoly α m' t').natDegree =
          P₂.natDegree := by
        rw [show secondKindGegenbauerPoly α m t i * gegenbauerTauPoly α m' t' = P₁ + P₂ by
          rw [hpi_rec]; dsimp only [P₁, P₂, T₁, T₂]; ring,
          natDegree_add_eq_right_of_natDegree_lt (by omega)]
      rw [natDegree_mul (secondKindGegenbauerPoly_ne_zero hα m t i) hτ'_ne, hP₂_deg] at hprod_deg
      change (secondKindGegenbauerPoly α m t i).natDegree + D = _ at hprod_deg
      omega

/-- Degree formula for `gegenbauerTauPoly α m t` when `α` is a positive half-integer, `m` has
distinct entries, and all deformation parameters `t j` are nonzero:
`deg(τ_m^{(α)}) = ∑ j, (2 m_j + 2 ⌊α - 1/2⌋₊ + 1)`. -/
theorem natDegree_gegenbauerTauPoly {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ} (m : Fin n → ℕ)
    (t : Fin n → ℝ) (hm : Function.Injective m) (ht : ∀ j, t j ≠ 0) :
    (gegenbauerTauPoly α m t).natDegree =
      ∑ j : Fin n, (2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1) :=
  (natDegree_tau_pi_rho_of_inj_nonzero hα m t hm ht).1

/-- Real-cast degree formula for `gegenbauerTauPoly α m t` matching `2(m_1 + ... + m_n + α n)`. -/
theorem natDegree_gegenbauerTauPoly_cast {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ} (m : Fin n → ℕ)
    (t : Fin n → ℝ) (hm : Function.Injective m) (ht : ∀ j, t j ≠ 0) :
    ((gegenbauerTauPoly α m t).natDegree : ℝ) =
      2 * ((∑ j : Fin n, (m j : ℝ)) + α * (n : ℝ)) := by
  rw [natDegree_gegenbauerTauPoly hα m t hm ht]
  push_cast
  simp only [hα.cast_floor_sub_half, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Degree formula for `secondKindGegenbauerPoly α m t i` when `α` is a positive half-integer,
`m` has distinct entries, and all deformation parameters `t j` are nonzero. -/
theorem natDegree_secondKindGegenbauerPoly {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) (ht : ∀ j, t j ≠ 0)
    (i : ℕ) :
    (secondKindGegenbauerPoly α m t i).natDegree =
      (gegenbauerTauPoly α m t).natDegree + i -
        if i ∈ Set.range m then 2 * i + 2 * ⌊α - 1 / 2⌋₊ + 1 else 0 :=
  (natDegree_tau_pi_rho_of_inj_nonzero hα m t hm ht).2 i

/-- Real-cast degree formula for `secondKindGegenbauerPoly α m t i` matching
`2(m_1 + ... + m_n + α n) + i - 2 δ_{i, m} (i + α)`. -/
theorem natDegree_secondKindGegenbauerPoly_cast {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) (ht : ∀ j, t j ≠ 0)
    (i : ℕ) :
    ((secondKindGegenbauerPoly α m t i).natDegree : ℝ) =
      2 * ((∑ j : Fin n, (m j : ℝ)) + α * (n : ℝ)) + (i : ℝ) -
        2 * (if i ∈ Set.range m then 1 else 0) * ((i : ℝ) + α) := by
  classical
  rw [natDegree_secondKindGegenbauerPoly hα m t hm ht i]
  by_cases him : i ∈ Set.range m
  · have hle : 2 * i + 2 * ⌊α - 1 / 2⌋₊ + 1 ≤ (gegenbauerTauPoly α m t).natDegree + i := by
      rcases him with ⟨k, rfl⟩
      rw [natDegree_gegenbauerTauPoly hα m t hm ht]
      have hk := Finset.single_le_sum
        (fun j _ ↦ Nat.zero_le (2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1)) (Finset.mem_univ k)
      omega
    simp only [him, ↓reduceIte]
    rw [Nat.cast_sub hle, Nat.cast_add, natDegree_gegenbauerTauPoly_cast hα m t hm ht]
    push_cast; rw [hα.cast_floor_sub_half]; ring
  · simp only [him, ↓reduceIte, tsub_zero, mul_zero, zero_mul]
    push_cast; rw [natDegree_gegenbauerTauPoly_cast hα m t hm ht]

private lemma exists_perm_zero_drop {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    ∃ (k : ℕ) (m' : Fin k → ℕ) (t' : Fin k → ℝ) (e : {j : Fin n // t j ≠ 0} ≃ Fin k),
      (∀ r, m' (e r) = m r.1 ∧ t' (e r) = t r.1) ∧
      (∀ α : ℝ, gegenbauerTauPoly α m t = gegenbauerTauPoly α m' t' ∧
        ∀ i, secondKindGegenbauerPoly α m t i = secondKindGegenbauerPoly α m' t' i) := by
  induction n with
  | zero =>
    exact ⟨0, m, t, Equiv.equivOfIsEmpty _ _, fun r ↦ Fin.elim0 r.1, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
  | succ n ih =>
    by_cases hall : ∀ j : Fin (n + 1), t j ≠ 0
    · exact ⟨n + 1, m, t, Equiv.subtypeUnivEquiv hall, fun _ ↦ ⟨rfl, rfl⟩,
        fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
    · push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j₀ (Fin.last n)
      have hσ_last : (t ∘ σ) (Fin.last n) = 0 := by simp [σ, hj₀]
      obtain ⟨k, m', t', e1, he1, hpoly⟩ := ih (Fin.init (m ∘ σ)) (Fin.init (t ∘ σ))
      let e2 : {j : Fin (n + 1) // t j ≠ 0} ≃ {j : Fin n // Fin.init (t ∘ σ) j ≠ 0} :=
        { toFun := fun ⟨j, hj⟩ ↦ ⟨(σ.symm j).castLT (Fin.val_lt_last (fun h ↦ by
            have : σ (Fin.last n) = j := by rw [← h, Equiv.apply_symm_apply]
            exact hj (by simpa [σ, ← this] using hj₀))),
            by simpa [Fin.init] using hj⟩
          invFun := fun ⟨j, hj⟩ ↦ ⟨σ j.castSucc, hj⟩
          left_inv := fun ⟨j, _⟩ ↦ Subtype.ext (by simp)
          right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (Fin.ext (by simp)) }
      refine ⟨k, m', t', e2.trans e1, fun ⟨j, hj⟩ ↦ ?_, fun α ↦ ?_⟩
      · have h := he1 (e2 ⟨j, hj⟩)
        have he2_eq : σ ((e2 ⟨j, hj⟩).1.castSucc) = j := by simp [e2]
        exact ⟨by rw [Equiv.trans_apply, h.1]; change m (σ _) = m j; rw [he2_eq],
          by rw [Equiv.trans_apply, h.2]; change t (σ _) = t j; rw [he2_eq]⟩
      · refine ⟨?_, fun i ↦ ?_⟩
        · rw [← gegenbauerTauPoly_comp_perm α m t σ,
            gegenbauerTauPoly_init_of_last_eq_zero α (m ∘ σ) (t ∘ σ) hσ_last]
          exact (hpoly α).1
        · rw [← secondKindGegenbauerPoly_comp_perm α m t σ i,
            secondKindGegenbauerPoly_init_of_last_eq_zero α (m ∘ σ) (t ∘ σ) hσ_last i]
          exact (hpoly α).2 i

private lemma exists_perm_zero_drop_of_injective {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (hm : Function.Injective m) :
    ∃ (k : ℕ) (m' : Fin k → ℕ) (t' : Fin k → ℝ) (e : {j : Fin n // t j ≠ 0} ≃ Fin k),
      Function.Injective m' ∧ (∀ r : Fin k, t' r ≠ 0) ∧
      (∀ r, m' (e r) = m r.1 ∧ t' (e r) = t r.1) ∧
      (∀ α : ℝ, gegenbauerTauPoly α m t = gegenbauerTauPoly α m' t' ∧
        ∀ i, secondKindGegenbauerPoly α m t i = secondKindGegenbauerPoly α m' t' i) := by
  obtain ⟨k, m', t', e, he, hpoly⟩ := exists_perm_zero_drop m t
  have hm' : Function.Injective m' := fun x y hxy ↦ by
    have h1 := he (e.symm x)
    have h2 := he (e.symm y)
    simp only [Equiv.apply_symm_apply] at h1 h2
    exact e.symm.injective (Subtype.ext (hm (h1.1.symm.trans (hxy.trans h2.1))))
  have ht' : ∀ r : Fin k, t' r ≠ 0 := fun r ↦ by
    have h1 := he (e.symm r)
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1.2]
    exact (e.symm r).2
  exact ⟨k, m', t', e, hm', ht', he, hpoly⟩

/-- Unconditional degree formula for `gegenbauerTauPoly α m t` when `m` has distinct entries and
`t : Fin n → ℝ` is arbitrary (summing only over steps with `t j ≠ 0`). -/
theorem natDegree_gegenbauerTauPoly_of_injective {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) :
    (gegenbauerTauPoly α m t).natDegree =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ t j ≠ 0),
        (2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1) := by
  classical
  obtain ⟨k, m', t', e, hm', ht', he, hpoly⟩ := exists_perm_zero_drop_of_injective m t hm
  rw [(hpoly α).1, natDegree_gegenbauerTauPoly hα m' t' hm' ht']
  calc
    ∑ i : Fin k, (2 * m' i + 2 * ⌊α - 1 / 2⌋₊ + 1) =
        ∑ i : Fin k, (2 * m (e.symm i).1 + 2 * ⌊α - 1 / 2⌋₊ + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 := he (e.symm i); simp only [Equiv.apply_symm_apply] at h1; rw [h1.1]
    _ = ∑ x : {j : Fin n // t j ≠ 0}, (2 * m x.1 + 2 * ⌊α - 1 / 2⌋₊ + 1) :=
      Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl
    _ = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ t j ≠ 0),
        (2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1) :=
      (Finset.sum_subtype (Finset.univ.filter fun j : Fin n ↦ t j ≠ 0)
        (p := fun j : Fin n ↦ t j ≠ 0) (fun _ ↦ by simp)
        (fun j ↦ 2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1)).symm

/-- Unconditional degree formula for `secondKindGegenbauerPoly α m t i` when `m` has distinct
entries and `t : Fin n → ℝ` is arbitrary. -/
theorem natDegree_secondKindGegenbauerPoly_of_injective {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) (i : ℕ) :
    (secondKindGegenbauerPoly α m t i).natDegree =
      (gegenbauerTauPoly α m t).natDegree + i -
        if (∃ j : Fin n, m j = i ∧ t j ≠ 0) then 2 * i + 2 * ⌊α - 1 / 2⌋₊ + 1 else 0 := by
  classical
  obtain ⟨k, m', t', e, hm', ht', he, hpoly⟩ := exists_perm_zero_drop_of_injective m t hm
  rw [(hpoly α).2 i, (hpoly α).1, natDegree_secondKindGegenbauerPoly hα m' t' hm' ht' i]
  congr 1
  have hiff : i ∈ Set.range m' ↔ ∃ j : Fin n, m j = i ∧ t j ≠ 0 := by
    constructor
    · rintro ⟨r, rfl⟩
      have h1 := he (e.symm r); simp only [Equiv.apply_symm_apply] at h1
      exact ⟨(e.symm r).1, h1.1.symm, (e.symm r).2⟩
    · rintro ⟨j, rfl, hj⟩
      exact ⟨e ⟨j, hj⟩, (he ⟨j, hj⟩).1⟩
  simp [hiff]

private lemma natDegree_secondKindGegenbauerPoly_mem_lt_and_eq {α : ℝ} (hα : IsPosHalfInt α)
    {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) (ht : ∀ j, t j ≠ 0)
    (j : Fin n) :
    2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1 ≤ (gegenbauerTauPoly α m t).natDegree ∧
      (secondKindGegenbauerPoly α m t (m j)).natDegree < (gegenbauerTauPoly α m t).natDegree ∧
      (secondKindGegenbauerPoly α m t (m j)).natDegree =
        (gegenbauerTauPoly α m t).natDegree - (m j + 2 * ⌊α - 1 / 2⌋₊ + 1) := by
  have hle : 2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1 ≤ (gegenbauerTauPoly α m t).natDegree := by
    rw [natDegree_gegenbauerTauPoly hα m t hm ht]
    exact Finset.single_le_sum
      (fun r _ ↦ Nat.zero_le (2 * m r + 2 * ⌊α - 1 / 2⌋₊ + 1)) (Finset.mem_univ j)
  have hdeg := natDegree_secondKindGegenbauerPoly hα m t hm ht (m j)
  simp only [Set.mem_range, exists_apply_eq_apply, ↓reduceIte] at hdeg
  exact ⟨hle, by omega, by omega⟩

private lemma codimension_of_inj_nonzero {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) (ht : ∀ j, t j ≠ 0) :
    Nat.card (Set.univ \ Set.range (fun i : ℕ ↦ (secondKindGegenbauerPoly α m t i).natDegree) :
        Set ℕ) = (gegenbauerTauPoly α m t).natDegree := by
  set D := (gegenbauerTauPoly α m t).natDegree
  set d : ℕ → ℕ := fun i ↦ (secondKindGegenbauerPoly α m t i).natDegree
  have hd_eq := natDegree_secondKindGegenbauerPoly hα m t hm ht
  have hd_notin : ∀ i ∉ Set.range m, d i = D + i := fun i hi ↦ by simp [d, D, hd_eq i, hi]
  have hmem := natDegree_secondKindGegenbauerPoly_mem_lt_and_eq hα m t hm ht
  have hge_D : ∀ k : ℕ, D ≤ k → (k ∈ Set.range d ↔ (k - D) ∉ Set.range m) := fun k hk ↦ by
    constructor
    · rintro ⟨i, rfl⟩ ⟨j, hj⟩
      by_cases hi : i ∈ Set.range m
      · rcases hi with ⟨j', rfl⟩
        have hlt : d (m j') < D := (hmem j').2.1
        omega
      · have hdi : d i = D + i := hd_notin i hi
        change m j = d i - D at hj
        rw [hdi] at hj
        exact hi ⟨j, by omega⟩
    · intro hnot; exact ⟨k - D, by rw [hd_notin (k - D) hnot]; omega⟩
  have hlt_D : ∀ k : ℕ, k < D → (k ∈ Set.range d ↔ ∃ j : Fin n, d (m j) = k) := fun k hk ↦ by
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i ∈ Set.range m
      · rcases hi with ⟨j, rfl⟩; exact ⟨j, rfl⟩
      · rw [hd_notin i hi] at hk; omega
    · rintro ⟨j, rfl⟩; exact ⟨m j, rfl⟩
  have hinj_d_mem : Function.Injective (fun j : Fin n ↦ d (m j)) := fun j₁ j₂ heq ↦ by
    obtain ⟨h1_le, _, h1_eq⟩ := hmem j₁
    obtain ⟨h2_le, _, h2_eq⟩ := hmem j₂
    change d (m j₁) = d (m j₂) at heq
    rw [show d (m j₁) = D - (m j₁ + 2 * ⌊α - 1 / 2⌋₊ + 1) from h1_eq,
      show d (m j₂) = D - (m j₂ + 2 * ⌊α - 1 / 2⌋₊ + 1) from h2_eq] at heq
    exact hm (by omega)
  let A : Finset ℕ := Finset.range D \ Finset.image (fun j : Fin n ↦ d (m j)) Finset.univ
  let B : Finset ℕ := Finset.image (fun j : Fin n ↦ D + m j) Finset.univ
  have hsub_A : Finset.image (fun j : Fin n ↦ d (m j)) Finset.univ ⊆ Finset.range D :=
    fun _ hk ↦ let ⟨j, _, hj⟩ := Finset.mem_image.mp hk; hj ▸ Finset.mem_range.mpr (hmem j).2.1
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun k hkA hkB ↦ by
    rw [Finset.mem_sdiff, Finset.mem_range] at hkA
    rcases Finset.mem_image.mp hkB with ⟨j, _, rfl⟩; omega
  have hset_eq : (Set.univ \ Set.range d) = ((A ∪ B : Finset ℕ) : Set ℕ) := by
    ext k
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_union, A, B]
    by_cases hk : k < D
    · constructor
      · intro hnot; left; rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image]
        exact ⟨hk, fun ⟨j, _, hj⟩ ↦ hnot ((hlt_D k hk).mpr ⟨j, hj⟩)⟩
      · rintro (hkA | hkB)
        · rw [Finset.mem_sdiff, Finset.mem_image] at hkA
          rw [hlt_D k hk]; rintro ⟨j, hj⟩; exact hkA.2 ⟨j, Finset.mem_univ j, hj⟩
        · rcases Finset.mem_image.mp hkB with ⟨j, _, rfl⟩; omega
    · have hk_ge : D ≤ k := Nat.le_of_not_lt hk
      constructor
      · intro hnot; right; rw [hge_D k hk_ge] at hnot; push Not at hnot
        rcases hnot with ⟨j, hj⟩; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by omega⟩
      · rintro (hkA | hkB)
        · rw [Finset.mem_sdiff, Finset.mem_range] at hkA; omega
        · rcases Finset.mem_image.mp hkB with ⟨j, _, rfl⟩
          rw [hge_D (D + m j) (by omega)]; push Not; exact ⟨j, by omega⟩
  rw [hset_eq, Finset.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hsub_A, Finset.card_range,
    Finset.card_image_of_injective _ hinj_d_mem,
    Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ hm (by omega : m j₁ = m j₂)), Finset.card_fin]
  have hnD : n ≤ D := by
    dsimp only [D]; rw [natDegree_gegenbauerTauPoly hα m t hm ht]
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (f := fun _ ↦ 1)
      (g := fun j ↦ 2 * m j + 2 * ⌊α - 1 / 2⌋₊ + 1) (fun j _ ↦ by omega)
  omega

/-- **Codimension formula**: when `α` is a positive half-integer and `m` has distinct entries,
the number of missing degrees of `{C_{m; i}^{(α)}}_{i ∈ ℕ}` equals `deg(τ_m^{(α)})` (for every
parameter tuple `t : Fin n → ℝ`). -/
theorem natCard_compl_range_natDegree_secondKindGegenbauerPoly {α : ℝ} (hα : IsPosHalfInt α)
    {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) :
    Nat.card (Set.univ \ Set.range (fun i : ℕ ↦ (secondKindGegenbauerPoly α m t i).natDegree) :
        Set ℕ) = (gegenbauerTauPoly α m t).natDegree := by
  obtain ⟨k, m', t', _, hm', ht', _, hpoly⟩ := exists_perm_zero_drop_of_injective m t hm
  have hfun : (fun i : ℕ ↦ (secondKindGegenbauerPoly α m t i).natDegree) =
      fun i : ℕ ↦ (secondKindGegenbauerPoly α m' t' i).natDegree := by ext i; rw [(hpoly α).2 i]
  rw [hfun, (hpoly α).1]
  exact codimension_of_inj_nonzero hα m' t' hm' ht'

private theorem injective_natDegree_of_inj_nonzero {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) (hm : Function.Injective m) (ht : ∀ j, t j ≠ 0) :
    Function.Injective (fun i : ℕ ↦ (secondKindGegenbauerPoly α m t i).natDegree) := by
  set D := (gegenbauerTauPoly α m t).natDegree
  set d : ℕ → ℕ := fun i ↦ (secondKindGegenbauerPoly α m t i).natDegree
  have hd_eq := natDegree_secondKindGegenbauerPoly hα m t hm ht
  have hmem := natDegree_secondKindGegenbauerPoly_mem_lt_and_eq hα m t hm ht
  intro i₁ i₂ heq
  by_cases h1 : i₁ ∈ Set.range m <;> by_cases h2 : i₂ ∈ Set.range m
  · rcases h1 with ⟨j₁, rfl⟩; rcases h2 with ⟨j₂, rfl⟩
    obtain ⟨h1_le, _, h1_eq⟩ := hmem j₁
    obtain ⟨h2_le, _, h2_eq⟩ := hmem j₂
    change d (m j₁) = d (m j₂) at heq
    rw [show d (m j₁) = D - (m j₁ + 2 * ⌊α - 1 / 2⌋₊ + 1) from h1_eq,
      show d (m j₂) = D - (m j₂ + 2 * ⌊α - 1 / 2⌋₊ + 1) from h2_eq] at heq
    omega
  · rcases h1 with ⟨j₁, rfl⟩
    have hlt : d (m j₁) < D := (hmem j₁).2.1
    have : d i₂ = D + i₂ := by simp [d, D, hd_eq i₂, h2]
    change d (m j₁) = d i₂ at heq; omega
  · rcases h2 with ⟨j₂, rfl⟩
    have hlt : d (m j₂) < D := (hmem j₂).2.1
    have : d i₁ = D + i₁ := by simp [d, D, hd_eq i₁, h1]
    change d i₁ = d (m j₂) at heq; omega
  · have : d i₁ = D + i₁ := by simp [d, D, hd_eq i₁, h1]
    have : d i₂ = D + i₂ := by simp [d, D, hd_eq i₂, h2]
    change d i₁ = d i₂ at heq; omega

private lemma gegenbauerRecRho_comp_perm (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (a b : ℕ) :
    gegenbauerRecRho α (m ∘ σ) (t ∘ σ) a b = gegenbauerRecRho α m t a b := by
  set φ : ℝ[X] →+* RatFunc ℝ := algebraMap ℝ[X] (RatFunc ℝ)
  set R_rat := φ.mapMatrix (gegenbauerRMatrix α m t)
  rw [gegenbauerRecRho_eq_schur, gegenbauerRecRho_eq_schur]
  congr 1
  have hRσ : φ.mapMatrix (gegenbauerRMatrix α (m ∘ σ) (t ∘ σ)) = R_rat.submatrix σ σ := by
    ext k ℓ; simp [R_rat, σ.injective.eq_iff]
  rw [hRσ, Matrix.inv_submatrix_equiv]
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.submatrix_apply]
  calc
    ∑ k : Fin n, RatFunc.C (t (σ k)) * φ (gegenbauerAntiderivPoly α a (m (σ k))) *
        ∑ x : Fin n, R_rat⁻¹ (σ k) (σ x) * φ (gegenbauerAntiderivPoly α (m (σ x)) b) =
      ∑ k : Fin n, RatFunc.C (t (σ k)) * φ (gegenbauerAntiderivPoly α a (m (σ k))) *
        ∑ y : Fin n, R_rat⁻¹ (σ k) y * φ (gegenbauerAntiderivPoly α (m y) b) := by
      refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
      exact Equiv.sum_comp σ (fun y ↦ R_rat⁻¹ (σ k) y * φ (gegenbauerAntiderivPoly α (m y) b))
    _ = ∑ k : Fin n, RatFunc.C (t k) * φ (gegenbauerAntiderivPoly α a (m k)) *
        ∑ y : Fin n, R_rat⁻¹ k y * φ (gegenbauerAntiderivPoly α (m y) b) :=
      Equiv.sum_comp σ (fun k ↦ RatFunc.C (t k) * φ (gegenbauerAntiderivPoly α a (m k)) *
        ∑ y : Fin n, R_rat⁻¹ k y * φ (gegenbauerAntiderivPoly α (m y) b))

private lemma injective_snoc {k : ℕ} {f : Fin k → ℕ} {μ : ℕ}
    (hf : Function.Injective f) (hμ : μ ∉ Set.range f) :
    Function.Injective (Fin.snoc f μ) := by
  intro x y hxy
  revert hxy
  refine Fin.lastCases ?_ (fun x' ↦ ?_) x <;> refine Fin.lastCases ?_ (fun y' ↦ ?_) y
  · intro _; rfl
  · intro hxy; exfalso; exact hμ ⟨y', by simpa using hxy.symm⟩
  · intro hxy; exfalso; exact hμ ⟨x', by simpa using hxy⟩
  · intro hxy; simp only [Fin.snoc_castSucc] at hxy; exact congrArg Fin.castSucc (hf hxy)

private lemma exists_inj_reduction (α : ℝ) {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    ∃ (k : ℕ) (m' : Fin k → ℕ) (t' : Fin k → ℝ),
      Function.Injective m' ∧ (∀ r, t' r ≠ 0) ∧
      (∀ (a b : ℕ), gegenbauerRecRho α m t a b = gegenbauerRecRho α m' t' a b) ∧
      gegenbauerTauPoly α m t = gegenbauerTauPoly α m' t' ∧
      ∀ i, secondKindGegenbauerPoly α m t i = secondKindGegenbauerPoly α m' t' i := by
  induction n with
  | zero =>
    exact ⟨0, m, t, fun x ↦ Fin.elim0 x, fun x ↦ Fin.elim0 x, fun _ _ ↦ rfl, rfl, fun _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨k, m', t', hm', ht', hrho', htau', hpi'⟩ := ih (Fin.init m) (Fin.init t)
    set μ := m (Fin.last n); set s := t (Fin.last n)
    have hrho_rep : ∀ a b, gegenbauerRecRho α m t a b =
        gegenbauerRecRho α (Fin.snoc m' μ) (Fin.snoc t' s) a b := fun a b ↦ by
      rw [gegenbauerRecRho_succ, gegenbauerRecRho_snoc]; dsimp only
      rw [hrho', hrho', hrho', hrho']
    have htau_rep : gegenbauerTauPoly α m t =
        gegenbauerTauPoly α (Fin.snoc m' μ) (Fin.snoc t' s) := by
      apply RatFunc.algebraMap_injective ℝ
      rw [algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
        algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, gegenbauerRecTau_succ,
        gegenbauerRecTau_snoc, hrho', ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau,
        ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, htau']
    have hpi_rep : ∀ i, secondKindGegenbauerPoly α m t i =
        secondKindGegenbauerPoly α (Fin.snoc m' μ) (Fin.snoc t' s) i := fun i ↦ by
      apply RatFunc.algebraMap_injective ℝ
      rw [algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi, gegenbauerRecPi_succ,
        gegenbauerRecPi_snoc]
      dsimp only
      rw [hrho', hrho', ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
        ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi, hpi', hpi']
    by_cases hs : s = 0
    · refine ⟨k, m', t', hm', ht', fun a b ↦ by rw [hrho_rep, gegenbauerRecRho_snoc, hs]; simp,
        by rw [htau_rep, gegenbauerTauPoly_init_of_last_eq_zero α (Fin.snoc m' μ) (Fin.snoc t' s)
          (by simpa using hs), Fin.init_snoc, Fin.init_snoc],
        fun i ↦ by rw [hpi_rep, secondKindGegenbauerPoly_init_of_last_eq_zero α (Fin.snoc m' μ)
          (Fin.snoc t' s) (by simpa using hs) i, Fin.init_snoc, Fin.init_snoc]⟩
    · by_cases hmem : ∃ r₀ : Fin k, m' r₀ = μ
      · rcases hmem with ⟨r₀, hr₀⟩
        obtain ⟨k', hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos r₀).ne'
        subst hk
        let σ : Equiv.Perm (Fin (k' + 1)) := Equiv.swap r₀ (Fin.last k')
        have hσ_last : (m' ∘ σ) (Fin.last k') = μ := by simp [σ, hr₀]
        set m₀ := Fin.init (m' ∘ σ); set t₀ := Fin.init (t' ∘ σ)
        set s₀ := (t' ∘ σ) (Fin.last k')
        have hsnoc_m : Fin.snoc m₀ μ = m' ∘ σ := by
          ext x; refine Fin.lastCases ?_ (fun j ↦ by simp [m₀, Fin.init]) x
          simpa using hσ_last.symm
        have hsnoc_t : Fin.snoc t₀ s₀ = t' ∘ σ := by
          ext x; refine Fin.lastCases ?_ (fun j ↦ by simp [t₀, Fin.init]) x
          simp [s₀]
        have hm'σ : Function.Injective (m' ∘ σ) := hm'.comp σ.injective
        have hm₀ : Function.Injective m₀ := fun x y hxy ↦ Fin.castSucc_injective k' (hm'σ hxy)
        have hμ_notin : μ ∉ Set.range m₀ := fun ⟨j, hj⟩ ↦
          Fin.castSucc_ne_last j (hm'σ (hj.trans hσ_last.symm))
        have hrho_perm : ∀ a b, gegenbauerRecRho α m' t' a b =
            gegenbauerRecRho α (Fin.snoc m₀ μ) (Fin.snoc t₀ s₀) a b := fun a b ↦ by
          rw [hsnoc_m, hsnoc_t, gegenbauerRecRho_comp_perm]
        have htau_perm : gegenbauerTauPoly α m' t' =
            gegenbauerTauPoly α (Fin.snoc m₀ μ) (Fin.snoc t₀ s₀) := by
          rw [hsnoc_m, hsnoc_t, gegenbauerTauPoly_comp_perm]
        have hpi_perm : ∀ i, secondKindGegenbauerPoly α m' t' i =
            secondKindGegenbauerPoly α (Fin.snoc m₀ μ) (Fin.snoc t₀ s₀) i := fun i ↦ by
          rw [hsnoc_m, hsnoc_t, secondKindGegenbauerPoly_comp_perm]
        have hrho_dup : ∀ a b, gegenbauerRecRho α (Fin.snoc m' μ) (Fin.snoc t' s) a b =
            gegenbauerRecRho α (Fin.snoc m₀ μ) (Fin.snoc t₀ (s₀ + s)) a b := fun a b ↦ by
          have hs0 : 1 + RatFunc.C s₀ * gegenbauerRecRho α m₀ t₀ μ μ ≠ 0 :=
            one_add_mul_gegenbauerRecRho_ne_zero α m₀ t₀ μ s₀
          have hs0s : 1 + RatFunc.C (s₀ + s) * gegenbauerRecRho α m₀ t₀ μ μ ≠ 0 :=
            one_add_mul_gegenbauerRecRho_ne_zero α m₀ t₀ μ (s₀ + s)
          have hadd : RatFunc.C (s₀ + s) = RatFunc.C s₀ + RatFunc.C s := map_add _ _ _
          rw [gegenbauerRecRho_snoc, hrho_perm a b, hrho_perm a μ, hrho_perm b μ, hrho_perm μ μ]
          simp only [gegenbauerRecRho_snoc]
          rw [hadd] at hs0s ⊢
          set r_ab := gegenbauerRecRho α m₀ t₀ a b
          set r_aμ := gegenbauerRecRho α m₀ t₀ a μ
          set r_bμ := gegenbauerRecRho α m₀ t₀ b μ
          set r_μμ := gegenbauerRecRho α m₀ t₀ μ μ
          have hsub : 1 + RatFunc.C s * (r_μμ - RatFunc.C s₀ * r_μμ * r_μμ /
              (1 + RatFunc.C s₀ * r_μμ)) =
              (1 + (RatFunc.C s₀ + RatFunc.C s) * r_μμ) / (1 + RatFunc.C s₀ * r_μμ) := by
            rw [eq_div_iff hs0]
            calc
              (1 + RatFunc.C s *
                  (r_μμ - RatFunc.C s₀ * r_μμ * r_μμ / (1 + RatFunc.C s₀ * r_μμ))) *
                  (1 + RatFunc.C s₀ * r_μμ) =
                (1 + RatFunc.C s₀ * r_μμ) + RatFunc.C s *
                  ((r_μμ * (1 + RatFunc.C s₀ * r_μμ)) -
                    RatFunc.C s₀ * r_μμ * r_μμ / (1 + RatFunc.C s₀ * r_μμ) *
                      (1 + RatFunc.C s₀ * r_μμ)) := by ring
              _ = (1 + RatFunc.C s₀ * r_μμ) + RatFunc.C s *
                  ((r_μμ * (1 + RatFunc.C s₀ * r_μμ)) - RatFunc.C s₀ * r_μμ * r_μμ) := by
                rw [div_mul_cancel₀ _ hs0]
              _ = 1 + (RatFunc.C s₀ + RatFunc.C s) * r_μμ := by ring
          rw [hsub]
          have ha_red : r_aμ - RatFunc.C s₀ * r_aμ * r_μμ / (1 + RatFunc.C s₀ * r_μμ) =
              r_aμ / (1 + RatFunc.C s₀ * r_μμ) := by
            rw [eq_div_iff hs0, sub_mul, div_mul_cancel₀ _ hs0]; ring
          have hb_red : r_bμ - RatFunc.C s₀ * r_bμ * r_μμ / (1 + RatFunc.C s₀ * r_μμ) =
              r_bμ / (1 + RatFunc.C s₀ * r_μμ) := by
            rw [eq_div_iff hs0, sub_mul, div_mul_cancel₀ _ hs0]; ring
          rw [ha_red, hb_red]
          have hterm : RatFunc.C s * (r_aμ / (1 + RatFunc.C s₀ * r_μμ)) *
              (r_bμ / (1 + RatFunc.C s₀ * r_μμ)) /
              ((1 + (RatFunc.C s₀ + RatFunc.C s) * r_μμ) / (1 + RatFunc.C s₀ * r_μμ)) =
              RatFunc.C s * r_aμ * r_bμ /
                ((1 + RatFunc.C s₀ * r_μμ) * (1 + (RatFunc.C s₀ + RatFunc.C s) * r_μμ)) := by
            rw [eq_div_iff (mul_ne_zero hs0 hs0s), div_eq_mul_inv,
              mul_assoc _ ((1 + (RatFunc.C s₀ + RatFunc.C s) * r_μμ) /
                (1 + RatFunc.C s₀ * r_μμ))⁻¹]
            have hinv : ((1 + (RatFunc.C s₀ + RatFunc.C s) * r_μμ) /
                (1 + RatFunc.C s₀ * r_μμ))⁻¹ *
                ((1 + RatFunc.C s₀ * r_μμ) * (1 + (RatFunc.C s₀ + RatFunc.C s) * r_μμ)) =
                (1 + RatFunc.C s₀ * r_μμ) ^ 2 := by
              rw [inv_div, div_mul_eq_mul_div, div_eq_iff hs0s]; ring
            rw [hinv]; field_simp [hs0]
          rw [hterm, sub_sub]
          congr 1
          rw [div_add_div _ _ hs0 (mul_ne_zero hs0 hs0s), div_eq_div_iff
            (mul_ne_zero hs0 (mul_ne_zero hs0 hs0s)) hs0s]
          ring
        have htau_dup : gegenbauerTauPoly α (Fin.snoc m' μ) (Fin.snoc t' s) =
            gegenbauerTauPoly α (Fin.snoc m₀ μ) (Fin.snoc t₀ (s₀ + s)) := by
          apply RatFunc.algebraMap_injective ℝ
          rw [algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, gegenbauerRecTau_snoc,
            hrho_perm μ μ, ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, htau_perm,
            algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, ← gegenbauerRecTau_snoc,
            ← algebraMap_gegenbauerTauPoly_eq_gegenbauerRecTau, gegenbauerTauPoly_snoc_snoc_same]
        have hpi_dup : ∀ i, secondKindGegenbauerPoly α (Fin.snoc m' μ) (Fin.snoc t' s) i =
            secondKindGegenbauerPoly α (Fin.snoc m₀ μ) (Fin.snoc t₀ (s₀ + s)) i := fun i ↦ by
          apply RatFunc.algebraMap_injective ℝ
          rw [← secondKindGegenbauerPoly_snoc_snoc_same α m₀ t₀ μ s₀ s i,
            algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
            algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi, gegenbauerRecPi_snoc,
            gegenbauerRecPi_snoc, hrho_perm μ μ, hrho_perm i μ,
            ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi, hpi_perm i,
            ← algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi, hpi_perm μ,
            algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi,
            algebraMap_secondKindGegenbauerPoly_eq_gegenbauerRecPi]
        by_cases hsum0 : s₀ + s = 0
        · refine ⟨k', m₀, t₀, hm₀, fun r ↦ ht' (σ r.castSucc),
            fun a b ↦ by rw [hrho_rep, hrho_dup, gegenbauerRecRho_snoc, hsum0]; simp,
            by rw [htau_rep, htau_dup, gegenbauerTauPoly_init_of_last_eq_zero α (Fin.snoc m₀ μ)
              (Fin.snoc t₀ (s₀ + s)) (by simpa using hsum0), Fin.init_snoc, Fin.init_snoc],
            fun i ↦ by rw [hpi_rep, hpi_dup, secondKindGegenbauerPoly_init_of_last_eq_zero α
              (Fin.snoc m₀ μ) (Fin.snoc t₀ (s₀ + s)) (by simpa using hsum0) i, Fin.init_snoc,
              Fin.init_snoc]⟩
        · exact ⟨k' + 1, Fin.snoc m₀ μ, Fin.snoc t₀ (s₀ + s), injective_snoc hm₀ hμ_notin,
            Fin.lastCases (by simpa using hsum0) (fun j ↦ by
              simpa [t₀, Fin.init] using ht' (σ j.castSucc)),
            fun a b ↦ (hrho_rep a b).trans (hrho_dup a b), htau_rep.trans htau_dup,
            fun i ↦ (hpi_rep i).trans (hpi_dup i)⟩
      · exact ⟨k + 1, Fin.snoc m' μ, Fin.snoc t' s, injective_snoc hm' hmem,
          Fin.lastCases (by simpa using hs) (fun j ↦ by simpa using ht' j),
          hrho_rep, htau_rep, hpi_rep⟩

/-- Unconditional degree injectivity: for EVERY `α` with `IsPosHalfInt α` and EVERY arbitrary
tuple `m : Fin n → ℕ` (possibly with duplicates) and `t : Fin n → ℝ` (possibly with zeros), the
degrees `i ↦ (secondKindGegenbauerPoly α m t i).natDegree` are pairwise distinct. -/
theorem injective_natDegree_secondKindGegenbauerPoly {α : ℝ} (hα : IsPosHalfInt α) {n : ℕ}
    (m : Fin n → ℕ) (t : Fin n → ℝ) :
    Function.Injective (fun i : ℕ ↦ (secondKindGegenbauerPoly α m t i).natDegree) := by
  obtain ⟨k, m', t', hm', ht', _, _, hpi'⟩ := exists_inj_reduction α m t
  have hfun : (fun i : ℕ ↦ (secondKindGegenbauerPoly α m t i).natDegree) =
      fun i : ℕ ↦ (secondKindGegenbauerPoly α m' t' i).natDegree := by
    ext i; rw [hpi' i]
  rw [hfun]
  exact injective_natDegree_of_inj_nonzero hα m' t' hm' ht'

/-- Unconditional finite codimension: for EVERY `α` with `IsPosHalfInt α` and EVERY `m`, `t`, the
complement of the degree set `{deg C_{m; i}^{(α)} | i ∈ ℕ}` in `ℕ` is finite (in fact has
cardinality equal to `deg τ_m^{(α)}`). -/
theorem finite_compl_range_natDegree_secondKindGegenbauerPoly {α : ℝ} (hα : IsPosHalfInt α)
    {n : ℕ} (m : Fin n → ℕ) (t : Fin n → ℝ) :
    (Set.univ \ Set.range (fun i : ℕ ↦ (secondKindGegenbauerPoly α m t i).natDegree)).Finite := by
  obtain ⟨k, m', t', hm', ht', _, _, hpi'⟩ := exists_inj_reduction α m t
  have hfun : (fun i : ℕ ↦ (secondKindGegenbauerPoly α m t i).natDegree) =
      fun i : ℕ ↦ (secondKindGegenbauerPoly α m' t' i).natDegree := by
    ext i; rw [hpi' i]
  rw [hfun]
  set D := (gegenbauerTauPoly α m' t').natDegree
  have hsub : Set.univ \ Set.range (fun i : ℕ ↦ (secondKindGegenbauerPoly α m' t' i).natDegree) ⊆
      ↑(Finset.range D ∪ Finset.image (fun j : Fin k ↦ D + m' j) Finset.univ) := by
    intro d hd
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_range, not_exists] at hd
    simp only [Finset.coe_union, Finset.coe_range, Finset.coe_image, Finset.mem_coe,
      Finset.mem_univ, true_and, Set.mem_union, Set.mem_Iio, Set.mem_image]
    by_cases hlt : d < D
    · exact Or.inl hlt
    · right
      have hge : D ≤ d := Nat.le_of_not_lt hlt
      by_contra hnot
      have hnotin : (d - D) ∉ Set.range m' := by
        rintro ⟨j, hj⟩
        exact hnot ⟨j, by omega⟩
      have hdeg := natDegree_secondKindGegenbauerPoly hα m' t' hm' ht' (d - D)
      simp only [hnotin, ↓reduceIte, tsub_zero] at hdeg
      exact hd (d - D) (by omega)
  exact (Finset.finite_toSet _).subset hsub

/-- Erratum counterexample showing that the printed degree formulas fail at zero deformation
parameters even inside the admissible positivity interval `t_j > -(ν_{m_j}^{(α)})⁻¹`: for
`α = 1/2`, `n = 1`, `m = ![0]`, and `t = ![0]`, we have `-(ν_0^{(1/2)})⁻¹ < 0`, yet
`deg(τ) = 0 ≠ 1` and `deg(C_{![0]; 1}^{(1/2)}) = 1 ≠ 2`. -/
theorem not_printed_prop_degPtau_at_zero :
    let α : ℝ := 1 / 2
    let m : Fin 1 → ℕ := ![0]
    let t : Fin 1 → ℝ := ![0]
    IsPosHalfInt α ∧ Function.Injective m ∧
      (∀ j : Fin 1, -(gegenbauerNormSq α (m j))⁻¹ < t j) ∧
      (gegenbauerTauPoly α m t).natDegree ≠ 2 * 0 + 2 * ⌊α - 1 / 2⌋₊ + 1 ∧
      (secondKindGegenbauerPoly α m t 1).natDegree ≠
        (2 * 0 + 2 * ⌊α - 1 / 2⌋₊ + 1) + 1 := by
  intro α m t
  have hα : IsPosHalfInt α := isPosHalfInt_half
  have hm : Function.Injective m := fun a b _ ↦ Subsingleton.elim a b
  have ht_adm : ∀ j : Fin 1, -(gegenbauerNormSq α (m j))⁻¹ < t j := fun j ↦ by
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hpos := gegenbauerNormSq_pos hα.pos (m 0)
    have hneg : -(gegenbauerNormSq α (m 0))⁻¹ < 0 := neg_lt_zero.mpr (inv_pos.mpr hpos)
    simpa [t] using hneg
  have ht0 : t = 0 := by
    ext j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    simp [t]
  have htau_deg : (gegenbauerTauPoly α m t).natDegree = 0 := by
    rw [ht0, gegenbauerTauPoly_zero_params, natDegree_one]
  have hpi_deg : (secondKindGegenbauerPoly α m t 1).natDegree = 1 := by
    rw [ht0, secondKindGegenbauerPoly_zero_params, natDegree_gegenbauerPoly hα.pos 1]
  refine ⟨hα, hm, ht_adm, ?_, ?_⟩
  · rw [htau_deg]
    simp
  · rw [hpi_deg]
    simp

end DegreeFormulas

end Papers.arxiv_2110_04059
