module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengkun Zhu, Chuanzhong Li, Yang Chen,
   "Painlevé V for a Jacobi unitary ensemble with random singularities", arXiv:2103.07816
   (v1), https://arxiv.org/abs/2103.07816. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for the Singularly Perturbed Jacobi Ensemble (`arXiv:2103.07816v1`)

This module defines the core mathematical objects of Mengkun Zhu, Chuanzhong Li, and Yang Chen,
*Painlevé V for a Jacobi unitary ensemble with random singularities* (`arXiv:2103.07816v1`),
inside `namespace Papers.arxiv_2103_07816`:

## Main declarations

* `singularJacobiWeight`: the singularly perturbed Jacobi weight
  `w(z) = (1 - z^2)^α * exp (-t / (z^2 - k^2))`.
* `singularJacobiPotDeriv`, `singularJacobiKernel`: the external potential derivative
  `v'(z) = 2αz / (1 - z^2) - 2tz / (z^2 - k^2)^2` and its difference-quotient kernel
  `K(z, y) = (v'(z) - v'(y)) / (z - y)`.
* `subCoeffTwo`: the subleading even-weight polynomial coefficient `p(n, t) = [z^{n-2}] P_n(z; t)`.
* `auxR`, `auxA`, `auxLittleR`, `auxB`: the Section 3 auxiliary integrals `R_n, a_n, r_n, b_n`.
* `phiTransform`, `painleveVGamma`, `painleveVDelta`, `painleveVEps`, `painleveVEta`:
  the affine transform `Φ_n(t)` and the four Painlevé V parameter formulas of Theorem 2.1.
* `PainleveVOdeEq`, `SatisfiesPainleveVAt`, `satisfiesPainleveVAt_const_neg_one`:
  the fifth Painlevé differential equation predicate and an explicit non-vacuity witness.

## Source correspondence

`main.tex` (`arXiv:2103.07816v1`):
* Eq. (1.1) (`main.tex:88, 118`): `singularJacobiWeight`.
* Subleading expansion `P_n(z; t) = z^n + p(n, t) z^{n-2} + ...` (`main.tex:131`): `subCoeffTwo`.
* Potential `v(z) = -ln w(z)` and kernel (`main.tex:160-164`, Eqs. (2.3a)–(2.3b)):
  `singularJacobiPotDeriv`, `singularJacobiKernel`.
* Theorem 2.1 (`main.tex:171-185`): `auxR`, `phiTransform`, `painleveVGamma`, `painleveVDelta`,
  `painleveVEps`, `painleveVEta`, `PainleveVOdeEq`, `SatisfiesPainleveVAt`.
* Section 3 auxiliary quantities (`main.tex:200-203`): `auxR`, `auxA`, `auxLittleR`, `auxB`.

See `Papers/arxiv_2103_07816/README.md#formalization-notes` for formal disproofs of Theorem 2.1
and the refuted Section 3 identities (Eqs. (3.3), (3.4), (3.8), (3.12), (3.15), and (3.19)).
-/

public section

open MeasureTheory Set
open scoped Polynomial

namespace Papers.arxiv_2103_07816

/-! ### Weight, potential derivative, and difference-quotient kernel -/

/-- The singularly perturbed Jacobi weight `w(z) = (1 - z^2)^α * exp (-t / (z^2 - k^2))`
(`main.tex:88, 118`, Eq. (1.1)). -/
noncomputable def singularJacobiWeight (k α t z : ℝ) : ℝ :=
  (1 - z ^ 2) ^ α * Real.exp (-(t / (z ^ 2 - k ^ 2)))

theorem singularJacobiWeight_def (k α t : ℝ) :
    singularJacobiWeight k α t =
      fun z ↦ (1 - z ^ 2) ^ α * Real.exp (-(t / (z ^ 2 - k ^ 2))) := by
  rfl

@[simp, grind =]
theorem singularJacobiWeight_apply (k α t z : ℝ) :
    singularJacobiWeight k α t z =
      (1 - z ^ 2) ^ α * Real.exp (-(t / (z ^ 2 - k ^ 2))) := by
  rfl

/-- Evenness of `singularJacobiWeight` in `z`: `w(-z) = w(z)`. -/
theorem singularJacobiWeight_neg (k α t z : ℝ) :
    singularJacobiWeight k α t (-z) = singularJacobiWeight k α t z := by
  simp [singularJacobiWeight_apply]

/-- Nonnegativity of `singularJacobiWeight k α t` on `[-1, 1]`. -/
theorem singularJacobiWeight_nonneg (k α t : ℝ) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 ≤ singularJacobiWeight k α t z := by
  have h1z : 0 ≤ 1 - z ^ 2 := by
    nlinarith [hz.1, hz.2]
  exact mul_nonneg (Real.rpow_nonneg h1z α) (Real.exp_pos _).le

/-- Strict positivity of `singularJacobiWeight k α t` on `(-1, 1)`. -/
theorem singularJacobiWeight_pos (k α t : ℝ) {z : ℝ} (hz : z ∈ Ioo (-1 : ℝ) 1) :
    0 < singularJacobiWeight k α t z := by
  have h1z : 0 < 1 - z ^ 2 := by
    nlinarith [hz.1, hz.2]
  exact mul_pos (Real.rpow_pos_of_pos h1z α) (Real.exp_pos _)

/-- On `[-1, 1]` with `1 < |k|`, `k^2 - z^2` is strictly positive and the weight equals
`(1 - z^2)^α * exp (t / (k^2 - z^2))`. -/
theorem singularJacobiWeight_eq_exp_sub (k α t : ℝ) (hk : 1 < |k|) {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) :
    0 < k ^ 2 - z ^ 2 ∧
      singularJacobiWeight k α t z = (1 - z ^ 2) ^ α * Real.exp (t / (k ^ 2 - z ^ 2)) := by
  have hkz : z ^ 2 < k ^ 2 := by
    have hz1 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    have hk1 : (1 : ℝ) < k ^ 2 := by
      have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
      simpa [sq_abs] using habs
    linarith
  refine ⟨sub_pos.mpr hkz, ?_⟩
  rw [singularJacobiWeight_apply]
  congr 2
  have hneg : z ^ 2 - k ^ 2 = -(k ^ 2 - z ^ 2) := by ring
  rw [hneg, div_neg, neg_neg]

/-- Upper bound for `singularJacobiWeight` on `[-1, 1]` when `1 < |k|` and `0 ≤ α`. -/
theorem singularJacobiWeight_le_regular {k α : ℝ} (hk : 1 < |k|) (hα : 0 ≤ α) (t : ℝ)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    singularJacobiWeight k α t z ≤ Real.exp (|t| / (k ^ 2 - 1)) := by
  obtain ⟨_, heq⟩ := singularJacobiWeight_eq_exp_sub k α t hk hz
  rw [heq]
  have h1z_nonneg : 0 ≤ 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have h1z_le : 1 - z ^ 2 ≤ 1 := by nlinarith [sq_nonneg z]
  have hpow : (1 - z ^ 2) ^ α ≤ 1 := Real.rpow_le_one h1z_nonneg h1z_le hα
  have hk_gt : (1 : ℝ) < k ^ 2 := by
    have habs : (1 : ℝ) < |k| ^ 2 := by nlinarith
    simpa [sq_abs] using habs
  have hden_ge : k ^ 2 - 1 ≤ k ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have hden_pos : 0 < k ^ 2 - 1 := sub_pos.mpr hk_gt
  have hexp_arg : t / (k ^ 2 - z ^ 2) ≤ |t| / (k ^ 2 - 1) := by
    calc
      t / (k ^ 2 - z ^ 2) ≤ |t| / (k ^ 2 - z ^ 2) := by
        gcongr
        exact le_abs_self t
      _ ≤ |t| / (k ^ 2 - 1) := by
        exact div_le_div_of_nonneg_left (abs_nonneg t) hden_pos hden_ge
  have hexp : Real.exp (t / (k ^ 2 - z ^ 2)) ≤ Real.exp (|t| / (k ^ 2 - 1)) :=
    Real.exp_le_exp.mpr hexp_arg
  calc
    (1 - z ^ 2) ^ α * Real.exp (t / (k ^ 2 - z ^ 2))
        ≤ 1 * Real.exp (t / (k ^ 2 - z ^ 2)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = Real.exp (t / (k ^ 2 - z ^ 2)) := one_mul _
    _ ≤ Real.exp (|t| / (k ^ 2 - 1)) := hexp

/-- Derivative of the external potential `v(z) = -ln w(z)`:
`v'(z) = 2αz / (1 - z^2) - 2tz / (z^2 - k^2)^2`. -/
noncomputable def singularJacobiPotDeriv (k α t z : ℝ) : ℝ :=
  2 * α * z / (1 - z ^ 2) - 2 * t * z / (z ^ 2 - k ^ 2) ^ 2

theorem singularJacobiPotDeriv_def (k α t : ℝ) :
    singularJacobiPotDeriv k α t =
      fun z ↦ 2 * α * z / (1 - z ^ 2) - 2 * t * z / (z ^ 2 - k ^ 2) ^ 2 := by
  rfl

@[simp, grind =]
theorem singularJacobiPotDeriv_apply (k α t z : ℝ) :
    singularJacobiPotDeriv k α t z =
      2 * α * z / (1 - z ^ 2) - 2 * t * z / (z ^ 2 - k ^ 2) ^ 2 := by
  rfl

/-- Difference-quotient kernel `K(z, y) = (v'(z) - v'(y)) / (z - y)` written in pole-free
factored form (`main.tex:160-161`, Eqs. (2.3a)–(2.3b)). -/
noncomputable def singularJacobiKernel (k α t z y : ℝ) : ℝ :=
  2 * α * (1 + y * z) / ((1 - z ^ 2) * (1 - y ^ 2)) -
    2 * t * (k ^ 4 - y * z * (z ^ 2 + y * z + y ^ 2) + 2 * k ^ 2 * y * z) /
      ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2)

theorem singularJacobiKernel_def (k α t : ℝ) :
    singularJacobiKernel k α t =
      fun z y ↦
        2 * α * (1 + y * z) / ((1 - z ^ 2) * (1 - y ^ 2)) -
          2 * t * (k ^ 4 - y * z * (z ^ 2 + y * z + y ^ 2) + 2 * k ^ 2 * y * z) /
            ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2) := by
  rfl

@[simp, grind =]
theorem singularJacobiKernel_apply (k α t z y : ℝ) :
    singularJacobiKernel k α t z y =
      2 * α * (1 + y * z) / ((1 - z ^ 2) * (1 - y ^ 2)) -
        2 * t * (k ^ 4 - y * z * (z ^ 2 + y * z + y ^ 2) + 2 * k ^ 2 * y * z) /
          ((z ^ 2 - k ^ 2) ^ 2 * (y ^ 2 - k ^ 2) ^ 2) := by
  rfl

/-- Algebraic difference-quotient identity `K(z, y) * (z - y) = v'(z) - v'(y)` away from the
singular locus `{±1, ±k}`. -/
theorem singularJacobiKernel_mul_sub {k α t z y : ℝ}
    (hz1 : 1 - z ^ 2 ≠ 0) (hy1 : 1 - y ^ 2 ≠ 0)
    (hzk : z ^ 2 - k ^ 2 ≠ 0) (hyk : y ^ 2 - k ^ 2 ≠ 0) :
    singularJacobiKernel k α t z y * (z - y) =
      singularJacobiPotDeriv k α t z - singularJacobiPotDeriv k α t y := by
  simp only [singularJacobiKernel_apply, singularJacobiPotDeriv_apply]
  field_simp [hz1, hy1, hzk, hyk]
  ring

/-! ### Polynomial subleading coefficient and Section 3 auxiliary integrals -/

/-- The coefficient `p(n, t)` of `z^{n-2}` in `P_n(z; t) = z^n + p(n, t) z^{n-2} + ...`
(`main.tex:131`), equal to `0` for `n < 2` and `(P n).coeff (n - 2)` for `n ≥ 2`. -/
def subCoeffTwo (P : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  if n < 2 then 0 else (P n).coeff (n - 2)

theorem subCoeffTwo_def (P : ℕ → ℝ[X]) (n : ℕ) :
    subCoeffTwo P n = if n < 2 then 0 else (P n).coeff (n - 2) := by
  rfl

@[simp, grind =]
theorem subCoeffTwo_zero (P : ℕ → ℝ[X]) : subCoeffTwo P 0 = 0 := by
  rfl

@[simp, grind =]
theorem subCoeffTwo_one (P : ℕ → ℝ[X]) : subCoeffTwo P 1 = 0 := by
  rfl

@[simp, grind =]
theorem subCoeffTwo_add_two (P : ℕ → ℝ[X]) (n : ℕ) :
    subCoeffTwo P (n + 2) = (P (n + 2)).coeff n := by
  simp [subCoeffTwo_def]

/-- Auxiliary integral `R_n(t) = (2t / h_n) ∫_{-1}^1 (y^2 - k^2)^{-1} P_n(y)^2 w(y) dy`
(`main.tex:172, 200`). -/
noncomputable def auxR (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * t / h n *
    ∫ y in Icc (-1 : ℝ) 1,
      (1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y

theorem auxR_def (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) :
    auxR k α t P h n =
      2 * t / h n *
        ∫ y in Icc (-1 : ℝ) 1,
          (1 / (y ^ 2 - k ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y := by
  rfl

/-- Auxiliary integral `a_n(t) = (2α / h_n) ∫_{-1}^1 (1 - y^2)^{-1} P_n(y)^2 w(y) dy`
(`main.tex:201`). -/
noncomputable def auxA (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  2 * α / h n *
    ∫ y in Icc (-1 : ℝ) 1,
      (1 / (1 - y ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y

theorem auxA_def (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) :
    auxA k α t P h n =
      2 * α / h n *
        ∫ y in Icc (-1 : ℝ) 1,
          (1 / (1 - y ^ 2)) * ((P n).eval y) ^ 2 * singularJacobiWeight k α t y := by
  rfl

/-- Auxiliary integral
`r_n(t) = (2t / h_{n-1}) ∫_{-1}^1 y (y^2 - k^2)^{-1} P_n(y) P_{n-1}(y) w(y) dy` for `n ≥ 1`,
and `r_0(t) = 0` (`main.tex:202`). -/
noncomputable def auxLittleR (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else 2 * t / h (n - 1) *
    ∫ y in Icc (-1 : ℝ) 1,
      (y / (y ^ 2 - k ^ 2)) * (P n).eval y * (P (n - 1)).eval y *
        singularJacobiWeight k α t y

theorem auxLittleR_def (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) :
    auxLittleR k α t P h n =
      if n = 0 then 0
      else 2 * t / h (n - 1) *
        ∫ y in Icc (-1 : ℝ) 1,
          (y / (y ^ 2 - k ^ 2)) * (P n).eval y * (P (n - 1)).eval y *
            singularJacobiWeight k α t y := by
  rfl

@[simp, grind =]
theorem auxLittleR_zero (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) :
    auxLittleR k α t P h 0 = 0 := by
  rfl

@[simp, grind =]
theorem auxLittleR_succ (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) :
    auxLittleR k α t P h (n + 1) =
      2 * t / h n *
        ∫ y in Icc (-1 : ℝ) 1,
          (y / (y ^ 2 - k ^ 2)) * (P (n + 1)).eval y * (P n).eval y *
            singularJacobiWeight k α t y := by
  simp [auxLittleR_def]

/-- Auxiliary integral
`b_n(t) = (2α / h_{n-1}) ∫_{-1}^1 y (1 - y^2)^{-1} P_n(y) P_{n-1}(y) w(y) dy` for `n ≥ 1`,
and `b_0(t) = 0` (`main.tex:203`). -/
noncomputable def auxB (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else 2 * α / h (n - 1) *
    ∫ y in Icc (-1 : ℝ) 1,
      (y / (1 - y ^ 2)) * (P n).eval y * (P (n - 1)).eval y *
        singularJacobiWeight k α t y

theorem auxB_def (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) :
    auxB k α t P h n =
      if n = 0 then 0
      else 2 * α / h (n - 1) *
        ∫ y in Icc (-1 : ℝ) 1,
          (y / (1 - y ^ 2)) * (P n).eval y * (P (n - 1)).eval y *
            singularJacobiWeight k α t y := by
  rfl

@[simp, grind =]
theorem auxB_zero (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) :
    auxB k α t P h 0 = 0 := by
  rfl

@[simp, grind =]
theorem auxB_succ (k α t : ℝ) (P : ℕ → ℝ[X]) (h : ℕ → ℝ) (n : ℕ) :
    auxB k α t P h (n + 1) =
      2 * α / h n *
        ∫ y in Icc (-1 : ℝ) 1,
          (y / (1 - y ^ 2)) * (P (n + 1)).eval y * (P n).eval y *
            singularJacobiWeight k α t y := by
  simp [auxB_def]

/-! ### Affine transform Φ_n and the Painlevé V equation (Theorem 2.1) -/

/-- The affine transform `Φ_n(t) = (R_n(t) + 2n + 2α + 1) / (2n + 2α + 1)` (`main.tex:173`). -/
noncomputable def phiTransform (n : ℕ) (α : ℝ) (Rn : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Rn t + 2 * (n : ℝ) + 2 * α + 1) / (2 * (n : ℝ) + 2 * α + 1)

theorem phiTransform_def (n : ℕ) (α : ℝ) (Rn : ℝ → ℝ) :
    phiTransform n α Rn =
      fun t ↦ (Rn t + 2 * (n : ℝ) + 2 * α + 1) / (2 * (n : ℝ) + 2 * α + 1) := by
  rfl

@[simp, grind =]
theorem phiTransform_apply (n : ℕ) (α : ℝ) (Rn : ℝ → ℝ) (t : ℝ) :
    phiTransform n α Rn t =
      (Rn t + 2 * (n : ℝ) + 2 * α + 1) / (2 * (n : ℝ) + 2 * α + 1) := by
  rfl

/-- Claimed Painlevé V parameter `γ = (2n + 2α + 1)^2 / 8` (`main.tex:183`). -/
noncomputable def painleveVGamma (n : ℕ) (α : ℝ) : ℝ :=
  (2 * (n : ℝ) + 2 * α + 1) ^ 2 / 8

theorem painleveVGamma_def (n : ℕ) (α : ℝ) :
    painleveVGamma n α = (2 * (n : ℝ) + 2 * α + 1) ^ 2 / 8 := by
  rfl

/-- Claimed Painlevé V parameter `δ = -1 / 8` (`main.tex:183`). -/
noncomputable def painleveVDelta : ℝ :=
  -(1 / 8)

theorem painleveVDelta_def : painleveVDelta = -(1 / 8) := by
  rfl

/-- Claimed Painlevé V parameter `ε = -α / k^2` (`main.tex:183`). -/
noncomputable def painleveVEps (k α : ℝ) : ℝ :=
  -(α / k ^ 2)

theorem painleveVEps_def (k α : ℝ) : painleveVEps k α = -(α / k ^ 2) := by
  rfl

/-- Claimed Painlevé V parameter `η = -1 / (2 k^4)` (`main.tex:183`). -/
noncomputable def painleveVEta (k : ℝ) : ℝ :=
  -(1 / (2 * k ^ 4))

theorem painleveVEta_def (k : ℝ) : painleveVEta k = -(1 / (2 * k ^ 4)) := by
  rfl

/-- The pointwise Painlevé V differential equation equality at `t` (`main.tex:177-179`). -/
noncomputable def PainleveVOdeEq (γ δ ε η : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (deriv Φ) t =
    (3 * Φ t - 1) * (deriv Φ t) ^ 2 / (2 * Φ t * (Φ t - 1)) - deriv Φ t / t +
      (Φ t - 1) ^ 2 / t ^ 2 * (γ * Φ t + δ / Φ t) +
      ε * Φ t / t + η * Φ t * (Φ t + 1) / (Φ t - 1)

theorem painleveVOdeEq_def (γ δ ε η : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    PainleveVOdeEq γ δ ε η Φ t =
      (deriv (deriv Φ) t =
        (3 * Φ t - 1) * (deriv Φ t) ^ 2 / (2 * Φ t * (Φ t - 1)) - deriv Φ t / t +
          (Φ t - 1) ^ 2 / t ^ 2 * (γ * Φ t + δ / Φ t) +
          ε * Φ t / t + η * Φ t * (Φ t + 1) / (Φ t - 1)) := by
  rfl

@[simp, grind =]
theorem painleveVOdeEq_iff {γ δ ε η : ℝ} {Φ : ℝ → ℝ} {t : ℝ} :
    PainleveVOdeEq γ δ ε η Φ t ↔
      deriv (deriv Φ) t =
        (3 * Φ t - 1) * (deriv Φ t) ^ 2 / (2 * Φ t * (Φ t - 1)) - deriv Φ t / t +
          (Φ t - 1) ^ 2 / t ^ 2 * (γ * Φ t + δ / Φ t) +
          ε * Φ t / t + η * Φ t * (Φ t + 1) / (Φ t - 1) := by
  rfl

/-- Classical twice-differentiable satisfaction of the Painlevé V ODE at `t` with non-vanishing
denominators `t ≠ 0`, `Φ t ≠ 0`, and `Φ t ≠ 1`. -/
def SatisfiesPainleveVAt (γ δ ε η : ℝ) (Φ : ℝ → ℝ) (t : ℝ) : Prop :=
  t ≠ 0 ∧ Φ t ≠ 0 ∧ Φ t ≠ 1 ∧
    DifferentiableAt ℝ Φ t ∧ DifferentiableAt ℝ (deriv Φ) t ∧
    PainleveVOdeEq γ δ ε η Φ t

theorem satisfiesPainleveVAt_def (γ δ ε η : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    SatisfiesPainleveVAt γ δ ε η Φ t =
      (t ≠ 0 ∧ Φ t ≠ 0 ∧ Φ t ≠ 1 ∧
        DifferentiableAt ℝ Φ t ∧ DifferentiableAt ℝ (deriv Φ) t ∧
        PainleveVOdeEq γ δ ε η Φ t) := by
  rfl

@[simp, grind =]
theorem satisfiesPainleveVAt_iff {γ δ ε η : ℝ} {Φ : ℝ → ℝ} {t : ℝ} :
    SatisfiesPainleveVAt γ δ ε η Φ t ↔
      t ≠ 0 ∧ Φ t ≠ 0 ∧ Φ t ≠ 1 ∧
        DifferentiableAt ℝ Φ t ∧ DifferentiableAt ℝ (deriv Φ) t ∧
        PainleveVOdeEq γ δ ε η Φ t := by
  rfl

/-- Non-vacuity witness for `SatisfiesPainleveVAt`: the constant function `Φ ≡ -1` solves the
Painlevé V equation on `t > 0` whenever `γ + δ = 0` and `ε = 0` (e.g. `γ = 1/8, δ = -1/8, ε = 0`,
with arbitrary `η = 1`). -/
theorem satisfiesPainleveVAt_const_neg_one {t : ℝ} (ht : t ≠ 0) :
    SatisfiesPainleveVAt (1 / 8) (-(1 / 8)) 0 1 (fun _ ↦ (-1 : ℝ)) t := by
  refine ⟨ht, by norm_num, by norm_num, differentiableAt_const (-1), ?_, ?_⟩
  · have hderiv : deriv (fun _ : ℝ ↦ (-1 : ℝ)) = fun _ ↦ 0 := by
      ext x
      exact deriv_const x (-1)
    rw [hderiv]
    exact differentiableAt_const 0
  · rw [painleveVOdeEq_iff]
    have hderiv : deriv (fun _ : ℝ ↦ (-1 : ℝ)) = fun _ ↦ 0 := by
      ext x
      exact deriv_const x (-1)
    rw [hderiv]
    simp only [deriv_const]
    norm_num

end Papers.arxiv_2103_07816

end
