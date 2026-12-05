module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Chen, Bao-Feng Feng, "General
   bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions",
   arXiv:2111.05718 (v1), https://arxiv.org/abs/2111.05718. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05718.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Basic

import Papers.arxiv_2111_05718.Bilinearization
import Papers.arxiv_2111_05718.BrightReduction
import Papers.arxiv_2111_05718.DeterminantCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Bright Soliton Profiles, Amplitudes, and Monotonicity

This module formalizes the first part of Section 4.1 of Chen and Feng (`arXiv:2111.05718v1`,
`MTDarkBright20211108.tex:866-922`):
1. Soliton reparameterization `p_i = a_i + i b_i`, `ξ'_i = η_i + i θ_i`, and phase absorption.
2. Closed-form one-bright soliton tau functions `f, g, h` (`N = 1`) and nonvanishing `f ≠ 0`.
3. Squared moduli `|u|^2`, `|v|^2`, global amplitude upper bounds `A_u, A_v`, and
   amplitude-velocity monotonicity for `σ = 1` and `σ = -1` (Fig. 1).

The algebraic bright soliton limit (`a₁ → 0`, including the sign repair in Eq. (80)) and the
two-bright soliton (`N = 2`) expansion and bound state are formalized in
`BrightDynamicsAdvanced.lean`.

## Main declarations

* `Papers.arxiv_2111_05718.brightVelocity`, `Papers.arxiv_2111_05718.brightEta`,
  `Papers.arxiv_2111_05718.brightTheta`, `Papers.arxiv_2111_05718.brightDelta`
* `Papers.arxiv_2111_05718.multiBrightXi_reparametrize`,
  `Papers.arxiv_2111_05718.brightOneF_eq`, `Papers.arxiv_2111_05718.brightOneG_eq`,
  `Papers.arxiv_2111_05718.brightOneH_eq`, `Papers.arxiv_2111_05718.brightOneF_ne_zero`
* `Papers.arxiv_2111_05718.brightOne_normSq_u`, `Papers.arxiv_2111_05718.brightOne_normSq_v`,
  `Papers.arxiv_2111_05718.brightAmpU`, `Papers.arxiv_2111_05718.brightAmpV`,
  `Papers.arxiv_2111_05718.brightOne_amplitude_bounds`
* `Papers.arxiv_2111_05718.brightAmp_mono_sigma_pos`,
  `Papers.arxiv_2111_05718.brightAmp_mono_sigma_neg`

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - Lines 869--899 -> reparameterization, phase absorption, and `N = 1` tau functions
  - Lines 900--922 -> `brightOne_normSq_u`, `brightOne_normSq_v`, `brightOne_amplitude_bounds`,
    `brightAmp_mono_sigma_pos`, `brightAmp_mono_sigma_neg`

## Formalization notes

None in this portion of Section 4.1; see `BrightDynamicsAdvanced.lean` and
`Papers/arxiv_2111_05718/README.md` for Eq. (80).
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Matrix Filter
open scoped Topology

/-! ### 1. Bright soliton reparameterization -/

/-- Bright soliton velocity `κ = 1 / (a^2 + b^2)`. -/
@[expose] noncomputable def brightVelocity (a b : ℝ) : ℝ :=
  1 / (a ^ 2 + b ^ 2)

@[simp]
theorem brightVelocity_apply (a b : ℝ) :
    brightVelocity a b = 1 / (a ^ 2 + b ^ 2) := rfl

/-- Real envelope variable `η = a (x - (1 / (a^2 + b^2)) t) + η₀`. -/
@[expose] noncomputable def brightEta (a b η₀ x t : ℝ) : ℝ :=
  a * (x - brightVelocity a b * t) + η₀

@[simp]
theorem brightEta_apply (a b η₀ x t : ℝ) :
    brightEta a b η₀ x t = a * (x - brightVelocity a b * t) + η₀ := rfl

/-- Real carrier phase `θ = b (x + (1 / (a^2 + b^2)) t) + θ₀`. -/
@[expose] noncomputable def brightTheta (a b θ₀ x t : ℝ) : ℝ :=
  b * (x + brightVelocity a b * t) + θ₀

@[simp]
theorem brightTheta_apply (a b θ₀ x t : ℝ) :
    brightTheta a b θ₀ x t = b * (x + brightVelocity a b * t) + θ₀ := rfl

/-- Envelope shift constant `δ = (1 / 2) log (√(a^2 + b^2) / (4 a^2))`
(`MTDarkBright20211108.tex:905`). -/
@[expose] noncomputable def brightDelta (a b : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (Real.sqrt (a ^ 2 + b ^ 2) / (4 * a ^ 2))

@[simp]
theorem brightDelta_apply (a b : ℝ) :
    brightDelta a b = (1 / 2 : ℝ) * Real.log (Real.sqrt (a ^ 2 + b ^ 2) / (4 * a ^ 2)) := rfl

private lemma star_exp (z : ℂ) : star (Complex.exp z) = Complex.exp (star z) :=
  (Complex.exp_conj z).symm

private lemma star_ofReal (r : ℝ) : star (r : ℂ) = r := Complex.conj_ofReal r

private lemma star_I : star I = -I := Complex.conj_I

private lemma real_add_star_of_im (a b : ℝ) :
    ((a : ℂ) + I * (b : ℂ)) + star ((a : ℂ) + I * (b : ℂ)) = 2 * (a : ℂ) := by
  change _ + (starRingEnd ℂ) _ = _
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring

private lemma star_of_re_im (a b : ℝ) :
    star ((a : ℂ) + I * (b : ℂ)) = (a : ℂ) - I * (b : ℂ) := by
  change (starRingEnd ℂ) _ = _
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  ring

/-- For `a ≠ 0`, `exp (2 * brightDelta a b) = √(a^2 + b^2) / (4 a^2)`. -/
theorem exp_two_brightDelta {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Real.exp (2 * brightDelta a b) = Real.sqrt (a ^ 2 + b ^ 2) / (4 * a ^ 2) := by
  rw [brightDelta_apply, show 2 * ((1 / 2 : ℝ) * Real.log _) = Real.log _ by ring]
  exact Real.exp_log (div_pos (Real.sqrt_pos.mpr (by positivity)) (by positivity))

/-- Real/imaginary decomposition `ξ = η + i θ` of `multiBrightXi` under
`p = a + i b`, `ξ₀ = η₀ + i θ₀` (`\label{reparemeterrize01}`--`\label{reparemeterrize02}`). -/
theorem multiBrightXi_reparametrize {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (η₀ θ₀ x t : ℝ) :
    multiBrightXi ((a : ℂ) + I * (b : ℂ)) ((η₀ : ℂ) + I * (θ₀ : ℂ)) x t =
      (brightEta a b η₀ x t : ℂ) + I * (brightTheta a b θ₀ x t : ℂ) := by
  have hp : (a : ℂ) + I * (b : ℂ) ≠ 0 := by
    intro h
    have hre : a = 0 := by simpa using congrArg Complex.re h
    have him : b = 0 := by simpa using congrArg Complex.im h
    exact hab (by rw [hre, him]; norm_num)
  have habc : ((a ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hab
  have hinv : 1 / ((a : ℂ) + I * (b : ℂ)) =
      ((a : ℂ) - I * (b : ℂ)) / ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
    field_simp
    push_cast
    rw [show ((a : ℂ) + I * (b : ℂ)) * ((a : ℂ) - I * (b : ℂ)) =
        (a : ℂ) ^ 2 - I ^ 2 * (b : ℂ) ^ 2 by ring, I_sq]
    ring
  simp only [multiBrightXi_apply, brightEta_apply, brightTheta_apply, brightVelocity_apply]
  rw [hinv]
  push_cast
  field_simp
  ring

/-- Sum `ξ + ξ^* = 2 η` for `p = a + i b` and `ξ₀ = η₀ + i θ₀`. -/
theorem multiBrightXi_add_star {a b : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (η₀ θ₀ x t : ℝ) :
    multiBrightXi ((a : ℂ) + I * (b : ℂ)) ((η₀ : ℂ) + I * (θ₀ : ℂ)) x t +
      star (multiBrightXi ((a : ℂ) + I * (b : ℂ)) ((η₀ : ℂ) + I * (θ₀ : ℂ)) x t) =
      ((2 * brightEta a b η₀ x t : ℝ) : ℂ) := by
  rw [multiBrightXi_reparametrize hab]
  change _ + (starRingEnd ℂ) _ = _
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  push_cast
  ring

/-! ### 2. One-bright soliton tau functions and nonvanishing -/

private def equivOneBorder : (Fin 1 ⊕ Fin 1) ⊕ Fin 1 ≃ Fin 3 where
  toFun
    | Sum.inl (Sum.inl _) => 0
    | Sum.inl (Sum.inr _) => 1
    | Sum.inr _ => 2
  invFun
    | ⟨0, _⟩ => Sum.inl (Sum.inl 0)
    | ⟨1, _⟩ => Sum.inl (Sum.inr 0)
    | ⟨2, _⟩ => Sum.inr 0
  left_inv := by rintro ((x | x) | x) <;> fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private def equivTwoBlock1 : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun
    | ⟨0, _⟩ => Sum.inl 0
    | ⟨1, _⟩ => Sum.inr 0
  left_inv := by rintro (x | x) <;> fin_cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

/-- Closed-form one-bright soliton tau function `f` (`MTDarkBright20211108.tex:886`). -/
theorem brightOneF_eq (σ : ℝ) (p₁ α₁ ξ₁₀ : ℂ) (x t : ℝ) :
    multiBrightF 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      1 + (I * (σ : ℂ) * p₁ * (Complex.normSq α₁ : ℂ) / (p₁ + star p₁) ^ 2) *
        Complex.exp (multiBrightXi p₁ ξ₁₀ x t + star (multiBrightXi p₁ ξ₁₀ x t)) := by
  rw [multiBrightF_def, ← det_submatrix_equiv_self equivTwoBlock1.symm _, det_fin_two]
  have hns : (Complex.normSq α₁ : ℂ) = α₁ * star α₁ := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  simp only [submatrix_apply, equivTwoBlock1, Equiv.coe_fn_symm_mk, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, multiBrightMatA_apply,
    multiBrightMatB_apply, Matrix.one_apply, Matrix.neg_apply, ↓reduceIte, hns]
  rw [show star p₁ + p₁ = p₁ + star p₁ by ring]
  by_cases hp : p₁ + star p₁ = 0
  · change p₁ + (starRingEnd ℂ) p₁ = 0 at hp
    simp [hp]
  · field_simp; ring

/-- Closed-form one-bright soliton tau function `g` (`MTDarkBright20211108.tex:888`). -/
theorem brightOneG_eq (σ : ℝ) (p₁ α₁ ξ₁₀ : ℂ) (x t : ℝ) :
    multiBrightG 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      (I * star α₁ / p₁) * Complex.exp (multiBrightXi p₁ ξ₁₀ x t) := by
  rw [multiBrightG_def, ← det_submatrix_equiv_self equivOneBorder.symm _, det_fin_three]
  simp [equivOneBorder]
  ring

/-- Closed-form one-bright soliton tau function `h` (`MTDarkBright20211108.tex:890`). -/
theorem brightOneH_eq (σ : ℝ) (p₁ α₁ ξ₁₀ : ℂ) (x t : ℝ) :
    multiBrightH 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      star α₁ * Complex.exp (multiBrightXi p₁ ξ₁₀ x t) := by
  rw [multiBrightH_def, ← det_submatrix_equiv_self equivOneBorder.symm _, det_fin_three]
  simp [equivOneBorder]
  ring

/-- Reparameterized one-bright soliton tau function `f` (`\label{mt-bright-one-soliton1}`,
`MTDarkBright20211108.tex:894`). -/
theorem brightOneF_reparam_eq (σ : ℝ) {a₁ b₁ : ℝ} (hab : a₁ ^ 2 + b₁ ^ 2 ≠ 0)
    (η₁₀ θ₁₀ x t : ℝ) :
    multiBrightF 1 σ (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ)) (fun _ ↦ 1)
        (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t =
      1 + (I * (σ : ℂ) * ((a₁ : ℂ) + I * (b₁ : ℂ)) / (4 * (a₁ : ℂ) ^ 2)) *
        Complex.exp ((2 * brightEta a₁ b₁ η₁₀ x t : ℝ) : ℂ) := by
  rw [brightOneF_eq, multiBrightXi_add_star hab, real_add_star_of_im]
  simp only [Complex.normSq_one, ofReal_one, mul_one]
  ring

/-- Reparameterized one-bright soliton tau function `g` (`\label{mt-bright-one-soliton1}`,
`MTDarkBright20211108.tex:896`). -/
theorem brightOneG_reparam_eq (σ : ℝ) {a₁ b₁ : ℝ} (hab : a₁ ^ 2 + b₁ ^ 2 ≠ 0)
    (η₁₀ θ₁₀ x t : ℝ) :
    multiBrightG 1 σ (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ)) (fun _ ↦ 1)
        (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t =
      (I / ((a₁ : ℂ) + I * (b₁ : ℂ))) *
        Complex.exp ((brightEta a₁ b₁ η₁₀ x t : ℂ) + I * (brightTheta a₁ b₁ θ₁₀ x t : ℂ)) := by
  rw [brightOneG_eq, multiBrightXi_reparametrize hab]
  simp

/-- Reparameterized one-bright soliton tau function `h` (`\label{mt-bright-one-soliton1}`,
`MTDarkBright20211108.tex:898`). -/
theorem brightOneH_reparam_eq (σ : ℝ) {a₁ b₁ : ℝ} (hab : a₁ ^ 2 + b₁ ^ 2 ≠ 0)
    (η₁₀ θ₁₀ x t : ℝ) :
    multiBrightH 1 σ (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ)) (fun _ ↦ 1)
        (fun _ ↦ (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)) x t =
      Complex.exp ((brightEta a₁ b₁ η₁₀ x t : ℂ) + I * (brightTheta a₁ b₁ θ₁₀ x t : ℂ)) := by
  rw [brightOneH_eq, multiBrightXi_reparametrize hab]
  simp

/-- Absorption of the amplitude parameter `α₁ = exp (star ξtilde)` into the phase shift
`ξ₁₀ + ξtilde` (`MTDarkBright20211108.tex:869`). -/
theorem brightOne_absorb (σ : ℝ) (p₁ ξ₁₀ ξtilde : ℂ) (x t : ℝ) :
    let α₁ := Complex.exp (star ξtilde)
    multiBrightF 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      multiBrightF 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ + ξtilde) x t ∧
    multiBrightG 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      multiBrightG 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ + ξtilde) x t ∧
    multiBrightH 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      multiBrightH 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ + ξtilde) x t ∧
    multiBrightU 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      multiBrightU 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ + ξtilde) x t ∧
    multiBrightV 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      multiBrightV 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ + ξtilde) x t := by
  intro α₁
  have hstar_α : star α₁ = Complex.exp ξtilde := by
    dsimp only [α₁]; rw [star_exp, star_star]
  have hns_α : (Complex.normSq α₁ : ℂ) = Complex.exp (ξtilde + star ξtilde) := by
    rw [Complex.normSq_eq_conj_mul_self]
    change star α₁ * α₁ = _
    rw [hstar_α, ← Complex.exp_add]
  have hxi_shift : multiBrightXi p₁ (ξ₁₀ + ξtilde) x t = multiBrightXi p₁ ξ₁₀ x t + ξtilde := by
    simp only [multiBrightXi_apply]; ring
  have hf : multiBrightF 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      multiBrightF 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ + ξtilde) x t := by
    rw [brightOneF_eq, brightOneF_eq, hns_α, hxi_shift]
    simp only [Complex.normSq_one, ofReal_one, mul_one, star_add]
    have hexp_eq : Complex.exp (ξtilde + star ξtilde) *
        Complex.exp (multiBrightXi p₁ ξ₁₀ x t + star (multiBrightXi p₁ ξ₁₀ x t)) =
        Complex.exp (multiBrightXi p₁ ξ₁₀ x t + ξtilde +
          (star (multiBrightXi p₁ ξ₁₀ x t) + star ξtilde)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc 1 + I * (σ : ℂ) * p₁ * Complex.exp (ξtilde + star ξtilde) / (p₁ + star p₁) ^ 2 *
          Complex.exp (multiBrightXi p₁ ξ₁₀ x t + star (multiBrightXi p₁ ξ₁₀ x t))
        = 1 + I * (σ : ℂ) * p₁ / (p₁ + star p₁) ^ 2 *
            (Complex.exp (ξtilde + star ξtilde) *
              Complex.exp (multiBrightXi p₁ ξ₁₀ x t + star (multiBrightXi p₁ ξ₁₀ x t))) := by ring
      _ = _ := by rw [hexp_eq]
  have hg : multiBrightG 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      multiBrightG 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ + ξtilde) x t := by
    rw [brightOneG_eq, brightOneG_eq, hstar_α, hxi_shift, Complex.exp_add]
    simp only [star_one, mul_one]; ring
  have hh : multiBrightH 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      multiBrightH 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ + ξtilde) x t := by
    rw [brightOneH_eq, brightOneH_eq, hstar_α, hxi_shift, Complex.exp_add]
    simp only [star_one, one_mul]; ring
  have hfstar : multiBrightFStar 1 σ (fun _ ↦ p₁) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t =
      multiBrightFStar 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀ + ξtilde) x t := by
    rw [multiBrightFStar_eq_star_multiBrightF, multiBrightFStar_eq_star_multiBrightF, hf]
  refine ⟨hf, hg, hh, ?_, ?_⟩
  · rw [multiBrightU_apply, multiBrightU_apply, hg, hfstar]
  · rw [multiBrightV_apply, multiBrightV_apply, hh, hf]

/-- For `σ = 1 ∨ σ = -1`, `a₁ ≠ 0`, and `α₁ ≠ 0`, the one-bright soliton denominator `f`
never vanishes on `ℝ × ℝ`. -/
theorem brightOneF_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ : ℝ) {α₁ : ℂ} (hα₁ : α₁ ≠ 0) (ξ₁₀ : ℂ) (x t : ℝ) :
    multiBrightF 1 σ (fun _ ↦ (a₁ : ℂ) + I * (b₁ : ℂ)) (fun _ ↦ α₁) (fun _ ↦ ξ₁₀) x t ≠ 0 := by
  rw [brightOneF_eq, real_add_star_of_im]
  let ξ := multiBrightXi ((a₁ : ℂ) + I * (b₁ : ℂ)) ξ₁₀ x t
  have hexp : Complex.exp (ξ + star ξ) = ((Real.exp (2 * ξ.re) : ℝ) : ℂ) := by
    change Complex.exp (ξ + (starRingEnd ℂ) ξ) = _
    rw [Complex.add_conj, Complex.ofReal_exp]
  rw [hexp]
  have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁
  have hcoef : I * (σ : ℂ) * ((a₁ : ℂ) + I * (b₁ : ℂ)) * (Complex.normSq α₁ : ℂ) /
      (2 * (a₁ : ℂ)) ^ 2 =
      ((-σ * b₁ * Complex.normSq α₁ / (4 * a₁ ^ 2) : ℝ) : ℂ) +
        ((σ * Complex.normSq α₁ / (4 * a₁) : ℝ) : ℂ) * I := by
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  rw [hcoef]
  intro hz
  have him := congrArg Complex.im hz
  simp only [add_im, one_im, zero_add, zero_im, mul_im, ofReal_im, mul_zero, add_zero,
    ofReal_re, I_im, mul_one, I_re] at him
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hns_pos : 0 < Complex.normSq α₁ := Complex.normSq_pos.mpr hα₁
  have hexp_pos : 0 < Real.exp (2 * ξ.re) := Real.exp_pos (2 * ξ.re)
  have hmul_ne : (σ * Complex.normSq α₁ / (4 * a₁)) * Real.exp (2 * ξ.re) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hσ_ne hns_pos.ne') (mul_ne_zero four_ne_zero ha₁))
      hexp_pos.ne'
  exact hmul_ne him

/-! ### 3. Squared moduli `|u|^2`, `|v|^2`, amplitudes, and monotonicity -/

private lemma brightOne_den_factor {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ η₁ δ : ℝ)
    (hδ : Real.exp (2 * δ) = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let F := 1 + (I * (σ : ℂ) * p₁ / (4 * (a₁ : ℂ) ^ 2)) * Complex.exp ((2 * η₁ : ℝ) : ℂ)
    Complex.normSq F =
      2 * Real.exp (2 * η₁ + 2 * δ) *
        (Real.cosh (2 * η₁ + 2 * δ) - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) ∧
    0 < Real.cosh (2 * η₁ + 2 * δ) - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by
  intro p₁ F
  have hpos : 0 < a₁ ^ 2 + b₁ ^ 2 := by positivity
  have hrt_pos : 0 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt hpos.le
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ha₁c : (a₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha₁
  have hF_split : F =
      ((1 - σ * b₁ / (4 * a₁ ^ 2) * Real.exp (2 * η₁) : ℝ) : ℂ) +
        ((σ / (4 * a₁) * Real.exp (2 * η₁) : ℝ) : ℂ) * I := by
    dsimp only [F, p₁]
    rw [← Complex.ofReal_exp]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring
  have hF_ns : Complex.normSq F =
      1 - (σ * b₁ / (2 * a₁ ^ 2)) * Real.exp (2 * η₁) +
        ((a₁ ^ 2 + b₁ ^ 2) / (16 * a₁ ^ 4)) * Real.exp (2 * η₁) ^ 2 := by
    rw [hF_split, Complex.normSq_add_mul_I]
    calc (1 - σ * b₁ / (4 * a₁ ^ 2) * Real.exp (2 * η₁)) ^ 2 +
          (σ / (4 * a₁) * Real.exp (2 * η₁)) ^ 2
        = 1 - (σ * b₁ / (2 * a₁ ^ 2)) * Real.exp (2 * η₁) +
            σ ^ 2 * ((a₁ ^ 2 + b₁ ^ 2) / (16 * a₁ ^ 4)) * Real.exp (2 * η₁) ^ 2 := by
          field_simp; ring
      _ = _ := by rw [hσ_sq, one_mul]
  have h4δ : Real.exp (2 * δ) ^ 2 = (a₁ ^ 2 + b₁ ^ 2) / (16 * a₁ ^ 4) := by
    rw [hδ, div_pow, hsq]; ring
  have hcosh : Real.cosh (2 * η₁ + 2 * δ) =
      (Real.exp (2 * η₁) * Real.exp (2 * δ) + (Real.exp (2 * η₁) * Real.exp (2 * δ))⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_add, Real.exp_neg, Real.exp_add, mul_inv]
  have hmid : 2 * Real.exp (2 * η₁ + 2 * δ) * (σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) =
      (σ * b₁ / (2 * a₁ ^ 2)) * Real.exp (2 * η₁) := by
    rw [Real.exp_add, hδ]
    field_simp
    ring
  have hexp_η_ne : Real.exp (2 * η₁) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_δ_ne : Real.exp (2 * δ) ≠ 0 := (Real.exp_pos _).ne'
  have hns_eq : Complex.normSq F =
      2 * Real.exp (2 * η₁ + 2 * δ) *
        (Real.cosh (2 * η₁ + 2 * δ) - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) := by
    rw [hF_ns, ← h4δ, mul_sub, hmid, hcosh, Real.exp_add]
    field_simp
    ring
  have hden_pos : 0 < Real.cosh (2 * η₁ + 2 * δ) - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by
    have hlt : |σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)| < 1 := by
      rw [abs_div, abs_mul, abs_of_pos hrt_pos]
      have hs1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [hs1, one_mul, div_lt_one hrt_pos]
      have hsq_lt : b₁ ^ 2 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 := by
        rw [hsq]; linarith [sq_pos_iff.mpr ha₁]
      nlinarith [abs_nonneg b₁, sq_abs b₁]
    linarith [Real.one_le_cosh (2 * η₁ + 2 * δ), (abs_lt.mp hlt).2]
  exact ⟨hns_eq, hden_pos⟩

/-- Squared modulus `|u(x, t)|^2` of the bright one-soliton solution
(`MTDarkBright20211108.tex:902`). -/
theorem brightOne_normSq_u {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ η₁₀ θ₁₀ δ : ℝ)
    (hδ : Real.exp (2 * δ) = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) (x t : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let η₁ := brightEta a₁ b₁ η₁₀ x t
    Complex.normSq (multiBrightU 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀) x t) =
      (2 * a₁ ^ 2 / (Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) ^ 3) *
        (1 / (Real.cosh (2 * η₁ + 2 * δ) - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2))) := by
  intro p₁ ξ₁₀ η₁
  have hab : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := by positivity
  have hpos : 0 < a₁ ^ 2 + b₁ ^ 2 := by positivity
  have hrt_pos : 0 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt hpos.le
  rw [multiBrightU_apply, multiBrightFStar_eq_star_multiBrightF, Complex.normSq_div,
    Complex.star_def, Complex.normSq_conj, brightOneG_reparam_eq σ hab,
    brightOneF_reparam_eq σ hab]
  obtain ⟨hF_ns, hden_pos⟩ := brightOne_den_factor hσ ha₁ b₁ η₁ δ hδ
  have hG_ns : Complex.normSq ((I / p₁) *
      Complex.exp ((η₁ : ℂ) + I * (brightTheta a₁ b₁ θ₁₀ x t : ℂ))) =
      Real.exp (2 * η₁) / (a₁ ^ 2 + b₁ ^ 2) := by
    rw [Complex.normSq_mul, Complex.normSq_div, Complex.normSq_I, one_div]
    have hp_ns : Complex.normSq p₁ = a₁ ^ 2 + b₁ ^ 2 := by
      dsimp only [p₁]
      rw [Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      ring
    have hexp_ns : Complex.normSq (Complex.exp ((η₁ : ℂ) + I * (brightTheta a₁ b₁ θ₁₀ x t : ℂ))) =
        Real.exp (2 * η₁) := by
      rw [Complex.exp_add, Complex.normSq_mul, ← Complex.ofReal_exp, Complex.normSq_ofReal,
        Complex.normSq_eq_norm_sq, mul_comm I _, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
        ← Real.exp_add, two_mul]
    rw [hp_ns, hexp_ns, div_eq_mul_inv, mul_comm]
  rw [hG_ns, hF_ns, Real.exp_add, hδ]
  have hexp_ne : Real.exp (2 * η₁) ≠ 0 := (Real.exp_pos _).ne'
  have hden_ne : Real.cosh (2 * η₁ + 2 * δ) - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ≠ 0 :=
    hden_pos.ne'
  rw [show Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 3 =
      Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 * Real.sqrt (a₁ ^ 2 + b₁ ^ 2) by ring, hsq]
  field_simp
  ring

/-- Squared modulus `|v(x, t)|^2` of the bright one-soliton solution
(`MTDarkBright20211108.tex:903`). -/
theorem brightOne_normSq_v {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ η₁₀ θ₁₀ δ : ℝ)
    (hδ : Real.exp (2 * δ) = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2)) (x t : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let η₁ := brightEta a₁ b₁ η₁₀ x t
    Complex.normSq (multiBrightV 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀) x t) =
      (2 * a₁ ^ 2 / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) *
        (1 / (Real.cosh (2 * η₁ + 2 * δ) - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2))) := by
  intro p₁ ξ₁₀ η₁
  have hab : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := by positivity
  have hpos : 0 < a₁ ^ 2 + b₁ ^ 2 := by positivity
  have hrt_pos : 0 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [multiBrightV_apply, Complex.normSq_div, brightOneH_reparam_eq σ hab,
    brightOneF_reparam_eq σ hab]
  obtain ⟨hF_ns, hden_pos⟩ := brightOne_den_factor hσ ha₁ b₁ η₁ δ hδ
  have hH_ns : Complex.normSq (Complex.exp ((η₁ : ℂ) + I * (brightTheta a₁ b₁ θ₁₀ x t : ℂ))) =
      Real.exp (2 * η₁) := by
    rw [Complex.exp_add, Complex.normSq_mul, ← Complex.ofReal_exp, Complex.normSq_ofReal,
      Complex.normSq_eq_norm_sq, mul_comm I _, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one,
      ← Real.exp_add, two_mul]
  rw [hH_ns, hF_ns, Real.exp_add, hδ]
  have hexp_ne : Real.exp (2 * η₁) ≠ 0 := (Real.exp_pos _).ne'
  have hden_ne : Real.cosh (2 * η₁ + 2 * δ) - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ≠ 0 :=
    hden_pos.ne'
  field_simp
  ring

/-- Amplitude `A_u = √(2 (√κ₁ + σ b₁ κ₁))` of the `u`-component of a bright one-soliton
(`MTDarkBright20211108.tex:908`). -/
@[expose] noncomputable def brightAmpU (σ b₁ κ₁ : ℝ) : ℝ :=
  Real.sqrt (2 * (Real.sqrt κ₁ + σ * b₁ * κ₁))

@[simp]
theorem brightAmpU_apply (σ b₁ κ₁ : ℝ) :
    brightAmpU σ b₁ κ₁ = Real.sqrt (2 * (Real.sqrt κ₁ + σ * b₁ * κ₁)) := rfl

/-- Amplitude `A_v = √(2 (1 / √κ₁ + σ b₁))` of the `v`-component of a bright one-soliton
(`MTDarkBright20211108.tex:911`). -/
@[expose] noncomputable def brightAmpV (σ b₁ κ₁ : ℝ) : ℝ :=
  Real.sqrt (2 * (1 / Real.sqrt κ₁ + σ * b₁))

@[simp]
theorem brightAmpV_apply (σ b₁ κ₁ : ℝ) :
    brightAmpV σ b₁ κ₁ = Real.sqrt (2 * (1 / Real.sqrt κ₁ + σ * b₁)) := rfl

/-- Parameter expression for `brightAmpU` at `κ₁ = brightVelocity a₁ b₁`
(`MTDarkBright20211108.tex:908`). -/
theorem brightAmpU_eq_of_params (σ a₁ b₁ : ℝ) :
    brightAmpU σ b₁ (brightVelocity a₁ b₁) =
      Real.sqrt ((2 / (a₁ ^ 2 + b₁ ^ 2)) * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + σ * b₁)) := by
  rw [brightAmpU_apply, brightVelocity_apply]
  congr 1
  by_cases h0 : a₁ ^ 2 + b₁ ^ 2 = 0
  · simp [h0]
  · have hpos : 0 < a₁ ^ 2 + b₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hsq : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt hpos.le
    rw [one_div, Real.sqrt_inv]
    have hrt_ne : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    calc a₁ ^ 2 + b₁ ^ 2 + b₁ * Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * σ
        = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 + Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * (b₁ * σ) := by
          rw [hsq]; ring
      _ = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + b₁ * σ) := by ring

/-- Parameter expression for `brightAmpV` at `κ₁ = brightVelocity a₁ b₁`
(`MTDarkBright20211108.tex:911`). -/
theorem brightAmpV_eq_of_params (σ a₁ b₁ : ℝ) :
    brightAmpV σ b₁ (brightVelocity a₁ b₁) =
      Real.sqrt (2 * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + σ * b₁)) := by
  rw [brightAmpV_apply, brightVelocity_apply, Real.sqrt_div (by norm_num), Real.sqrt_one,
    one_div_one_div]

/-- Global amplitude upper bounds `‖u(x, t)‖ ≤ A_u` and `‖v(x, t)‖ ≤ A_v` with equality on the
crest `2 η₁ + 2 δ = 0` (`MTDarkBright20211108.tex:906-913`). -/
theorem brightOne_amplitude_bounds {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ η₁₀ θ₁₀ : ℝ) :
    let p₁ : ℂ := (a₁ : ℂ) + I * (b₁ : ℂ)
    let ξ₁₀ : ℂ := (η₁₀ : ℂ) + I * (θ₁₀ : ℂ)
    let u := multiBrightU 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀)
    let v := multiBrightV 1 σ (fun _ ↦ p₁) (fun _ ↦ 1) (fun _ ↦ ξ₁₀)
    let κ₁ := brightVelocity a₁ b₁
    let δ := brightDelta a₁ b₁
    (∀ x t : ℝ, ‖u x t‖ ≤ brightAmpU σ b₁ κ₁ ∧ ‖v x t‖ ≤ brightAmpV σ b₁ κ₁) ∧
    (∀ x t : ℝ, 2 * brightEta a₁ b₁ η₁₀ x t + 2 * δ = 0 →
      ‖u x t‖ = brightAmpU σ b₁ κ₁ ∧ ‖v x t‖ = brightAmpV σ b₁ κ₁) ∧
    (∃ x t : ℝ, ‖u x t‖ = brightAmpU σ b₁ κ₁ ∧ ‖v x t‖ = brightAmpV σ b₁ κ₁) := by
  intro p₁ ξ₁₀ u v κ₁ δ
  have hδ : Real.exp (2 * δ) = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) / (4 * a₁ ^ 2) :=
    exp_two_brightDelta ha₁ b₁
  have hpos : 0 < a₁ ^ 2 + b₁ ^ 2 := by positivity
  have hrt_pos : 0 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt hpos.le
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hconj_prod : (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - σ * b₁) *
      (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + σ * b₁) = a₁ ^ 2 := by
    calc (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - σ * b₁) * (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + σ * b₁)
        = Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 - σ ^ 2 * b₁ ^ 2 := by ring
      _ = (a₁ ^ 2 + b₁ ^ 2) - 1 * b₁ ^ 2 := by rw [hsq, hσ_sq]
      _ = a₁ ^ 2 := by ring
  have hsub_pos : 0 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - σ * b₁ := by
    have hlt : |σ * b₁| < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by
      have hs1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [abs_mul, hs1, one_mul]
      have hsq_lt : b₁ ^ 2 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 := by
        rw [hsq]; linarith [sq_pos_iff.mpr ha₁]
      nlinarith [abs_nonneg b₁, sq_abs b₁]
    linarith [(abs_lt.mp hlt).2]
  have hadd_pos : 0 < Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + σ * b₁ := by
    have ha_pos : 0 < a₁ ^ 2 := sq_pos_iff.mpr ha₁
    have hmul_pos : 0 < (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - σ * b₁) *
        (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + σ * b₁) := by rw [hconj_prod]; exact ha_pos
    exact pos_of_mul_pos_right hmul_pos hsub_pos.le
  have hone_sub_eq : 1 - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) =
      (Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - σ * b₁) / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by
    have hrt_ne : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ≠ 0 := hrt_pos.ne'
    field_simp
  have hone_sub_pos : 0 < 1 - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by
    rw [hone_sub_eq]; exact div_pos hsub_pos hrt_pos
  have hau_sq : brightAmpU σ b₁ κ₁ ^ 2 =
      (2 * a₁ ^ 2 / (Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) ^ 3) *
        (1 / (1 - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2))) := by
    rw [brightAmpU_eq_of_params, Real.sq_sqrt (by positivity), hone_sub_eq, one_div_div]
    set R := Real.sqrt (a₁ ^ 2 + b₁ ^ 2)
    have hsub_ne : R - σ * b₁ ≠ 0 := hsub_pos.ne'
    have hrt_ne : R ≠ 0 := hrt_pos.ne'
    have hpos_ne : a₁ ^ 2 + b₁ ^ 2 ≠ 0 := hpos.ne'
    rw [show R ^ 3 = R ^ 2 * R by ring, hsq]
    rw [show (2 / (a₁ ^ 2 + b₁ ^ 2)) * (R + σ * b₁) =
        (2 * (R + σ * b₁) * R / ((a₁ ^ 2 + b₁ ^ 2) * R)) by field_simp [hrt_ne, hpos_ne]]
    rw [show (2 * a₁ ^ 2 / ((a₁ ^ 2 + b₁ ^ 2) * R)) * (R / (R - σ * b₁)) =
        (2 * a₁ ^ 2 * R / ((a₁ ^ 2 + b₁ ^ 2) * R * (R - σ * b₁))) by
          field_simp [hsub_ne, hrt_ne, hpos_ne]]
    rw [div_eq_div_iff (by positivity) (by exact mul_ne_zero (by positivity) hsub_ne),
      ← hconj_prod]
    ring
  have hav_sq : brightAmpV σ b₁ κ₁ ^ 2 =
      (2 * a₁ ^ 2 / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) *
        (1 / (1 - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2))) := by
    rw [brightAmpV_eq_of_params, Real.sq_sqrt (by positivity), hone_sub_eq, one_div_div]
    set R := Real.sqrt (a₁ ^ 2 + b₁ ^ 2)
    have hsub_ne : R - σ * b₁ ≠ 0 := hsub_pos.ne'
    have hrt_ne : R ≠ 0 := hrt_pos.ne'
    rw [show (2 * a₁ ^ 2 / R) * (R / (R - σ * b₁)) =
        (2 * a₁ ^ 2 * R) / (R * (R - σ * b₁)) by field_simp [hsub_ne, hrt_ne]]
    rw [eq_div_iff (mul_ne_zero hrt_ne hsub_ne), ← hconj_prod]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro x t
    have hu_ns := brightOne_normSq_u hσ ha₁ b₁ η₁₀ θ₁₀ δ hδ x t
    have hv_ns := brightOne_normSq_v hσ ha₁ b₁ η₁₀ θ₁₀ δ hδ x t
    have hcosh_ge : 1 - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ≤
        Real.cosh (2 * brightEta a₁ b₁ η₁₀ x t + 2 * δ) -
          σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2) := by
      linarith [Real.one_le_cosh (2 * brightEta a₁ b₁ η₁₀ x t + 2 * δ)]
    have hinv_le : 1 / (Real.cosh (2 * brightEta a₁ b₁ η₁₀ x t + 2 * δ) -
          σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) ≤
        1 / (1 - σ * b₁ / Real.sqrt (a₁ ^ 2 + b₁ ^ 2)) :=
      one_div_le_one_div_of_le hone_sub_pos hcosh_ge
    have hu_sq_le : ‖u x t‖ ^ 2 ≤ brightAmpU σ b₁ κ₁ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      dsimp only [u]
      rw [hu_ns, hau_sq]
      exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    have hv_sq_le : ‖v x t‖ ^ 2 ≤ brightAmpV σ b₁ κ₁ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      dsimp only [v]
      rw [hv_ns, hav_sq]
      exact mul_le_mul_of_nonneg_left hinv_le (by positivity)
    exact ⟨(sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hu_sq_le,
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hv_sq_le⟩
  · intro x t hcrest
    have hu_ns := brightOne_normSq_u hσ ha₁ b₁ η₁₀ θ₁₀ δ hδ x t
    have hv_ns := brightOne_normSq_v hσ ha₁ b₁ η₁₀ θ₁₀ δ hδ x t
    dsimp only at hu_ns hv_ns
    rw [hcrest, Real.cosh_zero] at hu_ns hv_ns
    have hu_sq_eq : ‖u x t‖ ^ 2 = brightAmpU σ b₁ κ₁ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; dsimp only [u]; rw [hu_ns, hau_sq]
    have hv_sq_eq : ‖v x t‖ ^ 2 = brightAmpV σ b₁ κ₁ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; dsimp only [v]; rw [hv_ns, hav_sq]
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hu_sq_eq,
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hv_sq_eq⟩
  · refine ⟨(-δ - η₁₀) / a₁, 0, ?_⟩
    have hcrest : 2 * brightEta a₁ b₁ η₁₀ ((-δ - η₁₀) / a₁) 0 + 2 * δ = 0 := by
      simp only [brightEta_apply, mul_zero, sub_zero]
      field_simp
      ring
    have hu_ns := brightOne_normSq_u hσ ha₁ b₁ η₁₀ θ₁₀ δ hδ ((-δ - η₁₀) / a₁) 0
    have hv_ns := brightOne_normSq_v hσ ha₁ b₁ η₁₀ θ₁₀ δ hδ ((-δ - η₁₀) / a₁) 0
    dsimp only at hu_ns hv_ns
    rw [hcrest, Real.cosh_zero] at hu_ns hv_ns
    have hu_sq_eq : ‖u ((-δ - η₁₀) / a₁) 0‖ ^ 2 = brightAmpU σ b₁ κ₁ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; dsimp only [u]; rw [hu_ns, hau_sq]
    have hv_sq_eq : ‖v ((-δ - η₁₀) / a₁) 0‖ ^ 2 = brightAmpV σ b₁ κ₁ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]; dsimp only [v]; rw [hv_ns, hav_sq]
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hu_sq_eq,
      (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hv_sq_eq⟩

/-- Amplitude-velocity monotonicity for `σ = 1` and `b₁ > 0`: `A_u` is strictly increasing and
`A_v` is strictly decreasing on `(0, 1 / b₁^2)` (`MTDarkBright20211108.tex:913-915`,
Fig. 1(a)). -/
theorem brightAmp_mono_sigma_pos {b₁ : ℝ} (hb₁ : 0 < b₁) :
    StrictMonoOn (brightAmpU 1 b₁) (Set.Ioo 0 (1 / b₁ ^ 2)) ∧
    StrictAntiOn (brightAmpV 1 b₁) (Set.Ioo 0 (1 / b₁ ^ 2)) := by
  refine ⟨?_, ?_⟩
  · intro κ₁ hκ₁ κ₂ hκ₂ hlt
    have hκ₁_pos : 0 < κ₁ := hκ₁.1
    have hrt : Real.sqrt κ₁ < Real.sqrt κ₂ := Real.sqrt_lt_sqrt hκ₁_pos.le hlt
    have hmul : 1 * b₁ * κ₁ < 1 * b₁ * κ₂ := by nlinarith
    have hnonneg : 0 ≤ 2 * (Real.sqrt κ₁ + 1 * b₁ * κ₁) := by positivity
    rw [brightAmpU_apply, brightAmpU_apply]
    exact Real.sqrt_lt_sqrt hnonneg (by linarith)
  · intro κ₁ hκ₁ κ₂ hκ₂ hlt
    have hκ₁_pos : 0 < κ₁ := hκ₁.1
    have hrt1 : 0 < Real.sqrt κ₁ := Real.sqrt_pos.mpr hκ₁_pos
    have hrt : Real.sqrt κ₁ < Real.sqrt κ₂ := Real.sqrt_lt_sqrt hκ₁_pos.le hlt
    have hinv : 1 / Real.sqrt κ₂ < 1 / Real.sqrt κ₁ := one_div_lt_one_div_of_lt hrt1 hrt
    have hnonneg : 0 ≤ 2 * (1 / Real.sqrt κ₂ + 1 * b₁) := by positivity
    rw [brightAmpV_apply, brightAmpV_apply]
    exact Real.sqrt_lt_sqrt hnonneg (by linarith)

/-- Amplitude-velocity monotonicity for `σ = -1` and `b₁ > 0`: `A_u` increases on
`(0, 1 / (4 b₁^2)]` and decreases on `[1 / (4 b₁^2), 1 / b₁^2)`, while `A_v` decreases on
`(0, 1 / b₁^2)` (`MTDarkBright20211108.tex:914-915`, Fig. 1(b)). -/
theorem brightAmp_mono_sigma_neg {b₁ : ℝ} (hb₁ : 0 < b₁) :
    StrictMonoOn (brightAmpU (-1) b₁) (Set.Ioc 0 (1 / (4 * b₁ ^ 2))) ∧
    StrictAntiOn (brightAmpU (-1) b₁) (Set.Ico (1 / (4 * b₁ ^ 2)) (1 / b₁ ^ 2)) ∧
    StrictAntiOn (brightAmpV (-1) b₁) (Set.Ioo 0 (1 / b₁ ^ 2)) := by
  have hcomplete : ∀ κ : ℝ, 0 ≤ κ →
      2 * (Real.sqrt κ + (-1) * b₁ * κ) =
        1 / (2 * b₁) - 2 * b₁ * (Real.sqrt κ - 1 / (2 * b₁)) ^ 2 := fun κ hκ ↦ by
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt hκ
    have hb_ne : 2 * b₁ ≠ 0 := mul_ne_zero two_ne_zero hb₁.ne'
    nth_rw 2 [← hsq]
    rw [← hsq]
    field_simp
    ring
  have hsqrt_lt_inv : ∀ κ : ℝ, κ < 1 / b₁ ^ 2 → Real.sqrt κ < 1 / b₁ := fun κ hκ ↦ by
    rw [show 1 / b₁ ^ 2 = (1 / b₁) ^ 2 by ring] at hκ
    exact (Real.sqrt_lt' (by positivity)).mpr hκ
  have hsqrt_le_half : ∀ κ : ℝ, κ ≤ 1 / (4 * b₁ ^ 2) → Real.sqrt κ ≤ 1 / (2 * b₁) := fun κ hκ ↦ by
    rw [show 1 / (4 * b₁ ^ 2) = (1 / (2 * b₁)) ^ 2 by ring] at hκ
    exact (Real.sqrt_le_iff).mpr ⟨by positivity, hκ⟩
  have hhalf_le_sqrt : ∀ κ : ℝ, 1 / (4 * b₁ ^ 2) ≤ κ → 1 / (2 * b₁) ≤ Real.sqrt κ := fun κ hκ ↦ by
    rw [show 1 / (4 * b₁ ^ 2) = (1 / (2 * b₁)) ^ 2 by ring] at hκ
    exact Real.le_sqrt_of_sq_le hκ
  refine ⟨?_, ?_, ?_⟩
  · intro κ₁ hκ₁ κ₂ hκ₂ hlt
    have hκ₁_pos : 0 < κ₁ := hκ₁.1
    have hκ₂_pos : 0 < κ₂ := hκ₂.1
    have hs1_le : Real.sqrt κ₁ ≤ 1 / (2 * b₁) := hsqrt_le_half κ₁ hκ₁.2
    have hs2_le : Real.sqrt κ₂ ≤ 1 / (2 * b₁) := hsqrt_le_half κ₂ hκ₂.2
    have hrt : Real.sqrt κ₁ < Real.sqrt κ₂ := Real.sqrt_lt_sqrt hκ₁_pos.le hlt
    have hd_nonneg : 0 ≤ 1 / (2 * b₁) - Real.sqrt κ₂ := by linarith
    have hd_lt : 1 / (2 * b₁) - Real.sqrt κ₂ < 1 / (2 * b₁) - Real.sqrt κ₁ := by linarith
    have hsq_lt : (Real.sqrt κ₂ - 1 / (2 * b₁)) ^ 2 < (Real.sqrt κ₁ - 1 / (2 * b₁)) ^ 2 := by
      have h1 : (1 / (2 * b₁) - Real.sqrt κ₂) ^ 2 < (1 / (2 * b₁) - Real.sqrt κ₁) ^ 2 :=
        sq_lt_sq' (by linarith) hd_lt
      calc (Real.sqrt κ₂ - 1 / (2 * b₁)) ^ 2
          = (1 / (2 * b₁) - Real.sqrt κ₂) ^ 2 := by ring
        _ < (1 / (2 * b₁) - Real.sqrt κ₁) ^ 2 := h1
        _ = (Real.sqrt κ₁ - 1 / (2 * b₁)) ^ 2 := by ring
    have hnonneg : 0 ≤ 2 * (Real.sqrt κ₁ + (-1) * b₁ * κ₁) := by
      have hlt_inv : Real.sqrt κ₁ < 1 / b₁ := by
        have h12 : 1 / (2 * b₁) < 1 / b₁ := one_div_lt_one_div_of_lt hb₁ (by linarith)
        linarith
      have hb_lt : b₁ * Real.sqrt κ₁ < 1 := (lt_div_iff₀' hb₁).mp hlt_inv
      have hsq1 : Real.sqrt κ₁ ^ 2 = κ₁ := Real.sq_sqrt hκ₁_pos.le
      have hsub : 0 < 1 - b₁ * Real.sqrt κ₁ := by linarith
      have hmul : 0 < Real.sqrt κ₁ * (1 - b₁ * Real.sqrt κ₁) :=
        mul_pos (Real.sqrt_pos.mpr hκ₁_pos) hsub
      have heq : 2 * (Real.sqrt κ₁ + -1 * b₁ * κ₁) =
          2 * (Real.sqrt κ₁ * (1 - b₁ * Real.sqrt κ₁)) := by
        calc 2 * (Real.sqrt κ₁ + -1 * b₁ * κ₁)
            = 2 * (Real.sqrt κ₁ - b₁ * Real.sqrt κ₁ ^ 2) := by rw [hsq1]; ring
          _ = 2 * (Real.sqrt κ₁ * (1 - b₁ * Real.sqrt κ₁)) := by ring
      linarith
    rw [brightAmpU_apply, brightAmpU_apply]
    refine Real.sqrt_lt_sqrt hnonneg ?_
    rw [hcomplete κ₁ hκ₁_pos.le, hcomplete κ₂ hκ₂_pos.le]
    nlinarith
  · intro κ₁ hκ₁ κ₂ hκ₂ hlt
    have hκ₁_pos : 0 < κ₁ := lt_of_lt_of_le (by positivity) hκ₁.1
    have hκ₂_pos : 0 < κ₂ := lt_trans hκ₁_pos hlt
    have hs1_ge : 1 / (2 * b₁) ≤ Real.sqrt κ₁ := hhalf_le_sqrt κ₁ hκ₁.1
    have hs2_lt : Real.sqrt κ₂ < 1 / b₁ := hsqrt_lt_inv κ₂ hκ₂.2
    have hrt : Real.sqrt κ₁ < Real.sqrt κ₂ := Real.sqrt_lt_sqrt hκ₁_pos.le hlt
    have hd_nonneg : 0 ≤ Real.sqrt κ₁ - 1 / (2 * b₁) := by linarith
    have hd_lt : Real.sqrt κ₁ - 1 / (2 * b₁) < Real.sqrt κ₂ - 1 / (2 * b₁) := by linarith
    have hsq_lt : (Real.sqrt κ₁ - 1 / (2 * b₁)) ^ 2 < (Real.sqrt κ₂ - 1 / (2 * b₁)) ^ 2 :=
      sq_lt_sq' (by linarith) hd_lt
    have hnonneg : 0 ≤ 2 * (Real.sqrt κ₂ + (-1) * b₁ * κ₂) := by
      have hb_lt : b₁ * Real.sqrt κ₂ < 1 := (lt_div_iff₀' hb₁).mp hs2_lt
      have hsq2 : Real.sqrt κ₂ ^ 2 = κ₂ := Real.sq_sqrt hκ₂_pos.le
      have hsub : 0 < 1 - b₁ * Real.sqrt κ₂ := by linarith
      have hmul : 0 < Real.sqrt κ₂ * (1 - b₁ * Real.sqrt κ₂) :=
        mul_pos (Real.sqrt_pos.mpr hκ₂_pos) hsub
      have heq : 2 * (Real.sqrt κ₂ + -1 * b₁ * κ₂) =
          2 * (Real.sqrt κ₂ * (1 - b₁ * Real.sqrt κ₂)) := by
        calc 2 * (Real.sqrt κ₂ + -1 * b₁ * κ₂)
            = 2 * (Real.sqrt κ₂ - b₁ * Real.sqrt κ₂ ^ 2) := by rw [hsq2]; ring
          _ = 2 * (Real.sqrt κ₂ * (1 - b₁ * Real.sqrt κ₂)) := by ring
      linarith
    rw [brightAmpU_apply, brightAmpU_apply]
    refine Real.sqrt_lt_sqrt hnonneg ?_
    rw [hcomplete κ₁ hκ₁_pos.le, hcomplete κ₂ hκ₂_pos.le]
    nlinarith
  · intro κ₁ hκ₁ κ₂ hκ₂ hlt
    have hκ₁_pos : 0 < κ₁ := hκ₁.1
    have hκ₂_pos : 0 < κ₂ := hκ₂.1
    have hrt1 : 0 < Real.sqrt κ₁ := Real.sqrt_pos.mpr hκ₁_pos
    have hrt2 : 0 < Real.sqrt κ₂ := Real.sqrt_pos.mpr hκ₂_pos
    have hrt : Real.sqrt κ₁ < Real.sqrt κ₂ := Real.sqrt_lt_sqrt hκ₁_pos.le hlt
    have hs2_lt : Real.sqrt κ₂ < 1 / b₁ := hsqrt_lt_inv κ₂ hκ₂.2
    have hinv : 1 / Real.sqrt κ₂ < 1 / Real.sqrt κ₁ := one_div_lt_one_div_of_lt hrt1 hrt
    have hnonneg : 0 ≤ 2 * (1 / Real.sqrt κ₂ + (-1) * b₁) := by
      have hb_lt : b₁ < 1 / Real.sqrt κ₂ := (lt_one_div hrt2 hb₁).mp hs2_lt
      linarith
    rw [brightAmpV_apply, brightAmpV_apply]
    exact Real.sqrt_lt_sqrt hnonneg (by linarith)

end Papers.arxiv_2111_05718
