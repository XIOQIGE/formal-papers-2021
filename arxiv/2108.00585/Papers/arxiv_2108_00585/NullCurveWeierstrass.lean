module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Kanchev, Ognian Kassabov, Velichka
   Milousheva, "Explicit Solving of the System of Natural PDEs of Minimal Lorentz Surfaces in
   $\mathbb R^4_2$", arXiv:2108.00585v1, https://arxiv.org/abs/2108.00585. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00585.SpinorAction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Connected.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weierstrass Representation of Null Curves in $\mathbb{R}^4_2$

This module formalizes Section 5 of `arXiv:2108.00585v1` on the Weierstrass representation of
null curves in neutral 4-space $\mathbb{R}^4_2$:

1. The null direction vector `weierstrassDirVec g h = (gh + 1, gh - 1, h - g, h + g)`, the
   Weierstrass derivative formula `weierstrassNullDeriv f g h = f • weierstrassDirVec g h`, the
   inverse recovery formulas `weierstrassF`, `weierstrassG`, `weierstrassH`, and Proposition 5.1
   (forward extraction, uniqueness, and smooth reconstruction via `intervalIntegral`), together
   with Remark 5.1 showing that $\xi_1 - \xi_2 \neq 0$ can be arranged locally around any regular
   point by a proper orthochronous motion in `SO⁺(2,2,ℝ)`.
2. The spinor matrix of a Weierstrass curve (`spinorMat_weierstrassNullDeriv`) and Theorem 5.2
   characterizing proper motions `SO(2,2,ℝ)` (and proper orthochronous motions `SO⁺(2,2,ℝ)`)
   between two null curves in terms of real Möbius transformations of `(g, h)` and the scaling
   law for `f`.
3. Nondegeneracy (`r42Quad α'' = 4 f² g' h' ≠ 0 ↔ g' h' ≠ 0`, Proposition 5.3), the natural
   parameter Weierstrass representation (`f = ω₀ / (2 √|g' h'|)`, `ω₀ = ±1`, Proposition 5.4), the
   sign-flip orthochronous motion (`-I ∈ SO⁺(2,2,ℝ)`, Remark 5.2), and the Enneper-type null
   curves `enneperNullCurve ω₀ k l` with congruence to `enneperNullCurve 1 1 1` or
   `enneperNullCurve 1 1 (-1)` (Example 5.1).

## Main declarations

- `Papers.arxiv_2108_00585.weierstrassDirVec`, `weierstrassDirVecDeriv`,
  `weierstrassNullDeriv`, `weierstrassF`, `weierstrassG`, `weierstrassH`
- `Papers.arxiv_2108_00585.existsUnique_weierstrass_of_nullCurve`,
  `exists_nullCurve_of_weierstrass`, `exists_isSO22Plus_deriv_sub_ne_zero_nhds`,
  `exists_isSO22Plus_deriv_sub_ne_zero_pair_nhds`
- `Papers.arxiv_2108_00585.mobius`, `isSO22Plus_iff_mobius_weierstrass`,
  `isSO22_iff_mobius_weierstrass`
- `Papers.arxiv_2108_00585.r42Quad_second_deriv_weierstrassNullDeriv`,
  `nondegenerate_weierstrass_iff_on`, `weierstrassNatF`, `weierstrassNatNullDeriv`,
  `existsUnique_natParam_weierstrass_of_nullCurve`, `exists_natParam_nullCurve_of_weierstrass`
- `Papers.arxiv_2108_00585.isSO22Plus_neg_one`, `natParam_neg_omega_isSO22Plus_congruent`,
  `enneperNullCurve`, `enneperNullCurveDeriv`, `enneperNullCurve_isSO22_congruent`

## Source correspondence

- `main.tex` (`arXiv:2108.00585v1`), §5:
  - `(5.1)–(5.4)` & ``: `weierstrassDirVec`, `weierstrassNullDeriv`,
    `weierstrassF`, `weierstrassG`, `weierstrassH`, `existsUnique_weierstrass_of_nullCurve`,
    `exists_nullCurve_of_weierstrass`
  - ``: `exists_isSO22Plus_deriv_sub_ne_zero_nhds`
  - `(5.7)–(5.10)` & ``: `spinorMat_weierstrassNullDeriv`,
    `isSO22Plus_iff_mobius_weierstrass`, `isSO22_iff_mobius_weierstrass`
  - `(5.11)` & ``: `r42Quad_second_deriv_weierstrassNullDeriv`,
    `nondegenerate_weierstrass_iff_on`
  - `(5.12)–(5.13)` & ``: `weierstrassNatF`,
    `weierstrassNatNullDeriv`, `existsUnique_natParam_weierstrass_of_nullCurve`,
    `exists_natParam_nullCurve_of_weierstrass`
  - ``: `isSO22Plus_neg_one`,
    `natParam_neg_omega_isSO22Plus_congruent`
  - `(5.14)` & ``: `enneperNullCurve`, `enneperNullCurveDeriv`,
    `enneperNullCurve_isSO22_congruent`

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ContDiff Matrix Topology

namespace Papers.arxiv_2108_00585

/-! ### 1. Weierstrass Direction Vector and Recovery Formulas -/

section AlgebraicWeierstrass

/-- Normalized null direction vector `a = (g h + 1, g h - 1, h - g, h + g)` in $\mathbb{R}^4_2$. -/
def weierstrassDirVec (g h : ℝ) : Fin 4 → ℝ := ![g * h + 1, g * h - 1, h - g, h + g]

/-- Definitional unfolding of `weierstrassDirVec`. -/
theorem weierstrassDirVec_def (g h : ℝ) :
    weierstrassDirVec g h = ![g * h + 1, g * h - 1, h - g, h + g] := rfl

@[simp, grind =] theorem weierstrassDirVec_zero (g h : ℝ) :
    weierstrassDirVec g h 0 = g * h + 1 := rfl
@[simp, grind =] theorem weierstrassDirVec_one (g h : ℝ) :
    weierstrassDirVec g h 1 = g * h - 1 := rfl
@[simp, grind =] theorem weierstrassDirVec_two (g h : ℝ) :
    weierstrassDirVec g h 2 = h - g := rfl
@[simp, grind =] theorem weierstrassDirVec_three (g h : ℝ) :
    weierstrassDirVec g h 3 = h + g := rfl

/-- Formal derivative vector `a' = (g' h + g h', g' h + g h', h' - g', h' + g')` along `(g, h)`. -/
def weierstrassDirVecDeriv (g h g' h' : ℝ) : Fin 4 → ℝ :=
  ![g' * h + g * h', g' * h + g * h', h' - g', h' + g']

/-- Definitional unfolding of `weierstrassDirVecDeriv`. -/
theorem weierstrassDirVecDeriv_def (g h g' h' : ℝ) :
    weierstrassDirVecDeriv g h g' h' =
      ![g' * h + g * h', g' * h + g * h', h' - g', h' + g'] := rfl

@[simp, grind =] theorem weierstrassDirVecDeriv_zero (g h g' h' : ℝ) :
    weierstrassDirVecDeriv g h g' h' 0 = g' * h + g * h' := rfl
@[simp, grind =] theorem weierstrassDirVecDeriv_one (g h g' h' : ℝ) :
    weierstrassDirVecDeriv g h g' h' 1 = g' * h + g * h' := rfl
@[simp, grind =] theorem weierstrassDirVecDeriv_two (g h g' h' : ℝ) :
    weierstrassDirVecDeriv g h g' h' 2 = h' - g' := rfl
@[simp, grind =] theorem weierstrassDirVecDeriv_three (g h g' h' : ℝ) :
    weierstrassDirVecDeriv g h g' h' 3 = h' + g' := rfl

/-- Weierstrass tangent vector `f • (g h + 1, g h - 1, h - g, h + g)` for a null curve. -/
def weierstrassNullDeriv (f g h : ℝ) : Fin 4 → ℝ := f • weierstrassDirVec g h

/-- Definitional unfolding of `weierstrassNullDeriv`. -/
theorem weierstrassNullDeriv_def (f g h : ℝ) :
    weierstrassNullDeriv f g h = f • weierstrassDirVec g h := rfl

@[simp, grind =] theorem weierstrassNullDeriv_zero (f g h : ℝ) :
    weierstrassNullDeriv f g h 0 = f * (g * h + 1) := rfl
@[simp, grind =] theorem weierstrassNullDeriv_one (f g h : ℝ) :
    weierstrassNullDeriv f g h 1 = f * (g * h - 1) := rfl
@[simp, grind =] theorem weierstrassNullDeriv_two (f g h : ℝ) :
    weierstrassNullDeriv f g h 2 = f * (h - g) := rfl
@[simp, grind =] theorem weierstrassNullDeriv_three (f g h : ℝ) :
    weierstrassNullDeriv f g h 3 = f * (h + g) := rfl

/-- Every `weierstrassDirVec g h` is a null vector in $\mathbb{R}^4_2$. -/
@[grind =] theorem r42Quad_weierstrassDirVec (g h : ℝ) :
    r42Quad (weierstrassDirVec g h) = 0 := by
  simp only [r42Quad_apply, weierstrassDirVec_zero, weierstrassDirVec_one,
    weierstrassDirVec_two, weierstrassDirVec_three]
  ring

/-- Every `weierstrassNullDeriv f g h` is a null vector in $\mathbb{R}^4_2$. -/
@[grind =] theorem r42Quad_weierstrassNullDeriv (f g h : ℝ) :
    r42Quad (weierstrassNullDeriv f g h) = 0 := by
  rw [weierstrassNullDeriv_def, r42Quad_smul, r42Quad_weierstrassDirVec, mul_zero]

@[grind =] theorem weierstrassDirVec_sub_zero_one (g h : ℝ) :
    weierstrassDirVec g h 0 - weierstrassDirVec g h 1 = 2 := by
  simp only [weierstrassDirVec_zero, weierstrassDirVec_one]; ring

@[grind =] theorem weierstrassNullDeriv_sub_zero_one (f g h : ℝ) :
    weierstrassNullDeriv f g h 0 - weierstrassNullDeriv f g h 1 = 2 * f := by
  simp only [weierstrassNullDeriv_zero, weierstrassNullDeriv_one]; ring

theorem weierstrassNullDeriv_ne_zero_iff {f g h : ℝ} :
    weierstrassNullDeriv f g h ≠ 0 ↔ f ≠ 0 := by
  constructor
  · intro hne hf
    apply hne
    ext i
    fin_cases i <;> simp [hf]
  · intro hf h0
    have hsub := congrArg (fun v : Fin 4 → ℝ ↦ v 0 - v 1) h0
    simp only [Pi.zero_apply, sub_zero, weierstrassNullDeriv_sub_zero_one] at hsub
    exact hf (by linarith)

/-- Inner product of two Weierstrass direction vectors:
`⟨a(g₁, h₁), a(g₂, h₂)⟩ = -2 (g₁ - g₂) (h₁ - h₂)`. -/
theorem r42Inner_weierstrassDirVec (g₁ h₁ g₂ h₂ : ℝ) :
    r42Inner (weierstrassDirVec g₁ h₁) (weierstrassDirVec g₂ h₂) =
      -2 * (g₁ - g₂) * (h₁ - h₂) := by
  simp only [r42Inner_apply, weierstrassDirVec_zero, weierstrassDirVec_one,
    weierstrassDirVec_two, weierstrassDirVec_three]
  ring

/-- Inner product of two Weierstrass tangent vectors. -/
theorem r42Inner_weierstrassNullDeriv (f₁ g₁ h₁ f₂ g₂ h₂ : ℝ) :
    r42Inner (weierstrassNullDeriv f₁ g₁ h₁) (weierstrassNullDeriv f₂ g₂ h₂) =
      -2 * f₁ * f₂ * (g₁ - g₂) * (h₁ - h₂) := by
  rw [weierstrassNullDeriv_def, weierstrassNullDeriv_def, r42Inner_smul_left,
    r42Inner_smul_right, r42Inner_weierstrassDirVec]
  ring

/-- Orthogonality `⟨a, a'⟩ = 0` between `weierstrassDirVec` and `weierstrassDirVecDeriv`. -/
@[grind =] theorem r42Inner_weierstrassDirVec_deriv (g h g' h' : ℝ) :
    r42Inner (weierstrassDirVec g h) (weierstrassDirVecDeriv g h g' h') = 0 := by
  simp only [r42Inner_apply, weierstrassDirVec_zero, weierstrassDirVec_one,
    weierstrassDirVec_two, weierstrassDirVec_three, weierstrassDirVecDeriv_zero,
    weierstrassDirVecDeriv_one, weierstrassDirVecDeriv_two, weierstrassDirVecDeriv_three]
  ring

/-- Norm-squared formula `⟨a', a'⟩ = 4 g' h'` for `weierstrassDirVecDeriv`. -/
@[grind =] theorem r42Quad_weierstrassDirVecDeriv (g h g' h' : ℝ) :
    r42Quad (weierstrassDirVecDeriv g h g' h') = 4 * g' * h' := by
  simp only [r42Quad_apply, weierstrassDirVecDeriv_zero, weierstrassDirVecDeriv_one,
    weierstrassDirVecDeriv_two, weierstrassDirVecDeriv_three]
  ring

/-- Recovery formula for `f = (ξ₁ - ξ₂) / 2` from a tangent vector `ξ`. -/
noncomputable def weierstrassF (ξ : Fin 4 → ℝ) : ℝ := 2⁻¹ * (ξ 0 - ξ 1)

/-- Recovery formula for `g = (ξ₄ - ξ₃) / (ξ₁ - ξ₂)` from a tangent vector `ξ`. -/
noncomputable def weierstrassG (ξ : Fin 4 → ℝ) : ℝ := (ξ 3 - ξ 2) / (ξ 0 - ξ 1)

/-- Recovery formula for `h = (ξ₄ + ξ₃) / (ξ₁ - ξ₂)` from a tangent vector `ξ`. -/
noncomputable def weierstrassH (ξ : Fin 4 → ℝ) : ℝ := (ξ 3 + ξ 2) / (ξ 0 - ξ 1)

theorem weierstrassF_def (ξ : Fin 4 → ℝ) : weierstrassF ξ = 2⁻¹ * (ξ 0 - ξ 1) := rfl
theorem weierstrassG_def (ξ : Fin 4 → ℝ) :
    weierstrassG ξ = (ξ 3 - ξ 2) / (ξ 0 - ξ 1) := rfl
theorem weierstrassH_def (ξ : Fin 4 → ℝ) :
    weierstrassH ξ = (ξ 3 + ξ 2) / (ξ 0 - ξ 1) := rfl

@[simp, grind =] theorem weierstrassF_weierstrassNullDeriv (f g h : ℝ) :
    weierstrassF (weierstrassNullDeriv f g h) = f := by
  rw [weierstrassF_def, weierstrassNullDeriv_sub_zero_one]
  ring

@[simp] theorem weierstrassG_weierstrassNullDeriv {f : ℝ} (hf : f ≠ 0) (g h : ℝ) :
    weierstrassG (weierstrassNullDeriv f g h) = g := by
  rw [weierstrassG_def, weierstrassNullDeriv_sub_zero_one, weierstrassNullDeriv_three,
    weierstrassNullDeriv_two]
  field_simp [hf]
  ring

@[simp] theorem weierstrassH_weierstrassNullDeriv {f : ℝ} (hf : f ≠ 0) (g h : ℝ) :
    weierstrassH (weierstrassNullDeriv f g h) = h := by
  rw [weierstrassH_def, weierstrassNullDeriv_sub_zero_one, weierstrassNullDeriv_three,
    weierstrassNullDeriv_two]
  field_simp [hf]
  ring

/-- Pointwise Weierstrass reconstruction: if `⟨ξ, ξ⟩ = 0` and `ξ 0 - ξ 1 ≠ 0`, then
`weierstrassNullDeriv (weierstrassF ξ) (weierstrassG ξ) (weierstrassH ξ) = ξ`. -/
theorem weierstrassNullDeriv_recovery {ξ : Fin 4 → ℝ} (hnull : r42Quad ξ = 0)
    (hξ : ξ 0 - ξ 1 ≠ 0) :
    weierstrassNullDeriv (weierstrassF ξ) (weierstrassG ξ) (weierstrassH ξ) = ξ := by
  rw [r42Quad_apply] at hnull
  have hprod : (ξ 0 - ξ 1) * (ξ 0 + ξ 1) = (ξ 3 - ξ 2) * (ξ 3 + ξ 2) := by linarith
  ext i
  match i with
  | 0 =>
    rw [weierstrassNullDeriv_zero, weierstrassF_def, weierstrassG_def, weierstrassH_def]
    field_simp [hξ]
    linear_combination -hprod
  | 1 =>
    rw [weierstrassNullDeriv_one, weierstrassF_def, weierstrassG_def, weierstrassH_def]
    field_simp [hξ]
    linear_combination -hprod
  | 2 =>
    rw [weierstrassNullDeriv_two, weierstrassF_def, weierstrassG_def, weierstrassH_def]
    field_simp [hξ]
    ring
  | 3 =>
    rw [weierstrassNullDeriv_three, weierstrassF_def, weierstrassG_def, weierstrassH_def]
    field_simp [hξ]
    ring

/-- Pointwise uniqueness of Weierstrass parameters for a null vector `ξ` with `ξ 0 - ξ 1 ≠ 0`. -/
theorem weierstrassNullDeriv_eq_iff {ξ : Fin 4 → ℝ} (hnull : r42Quad ξ = 0)
    (hξ : ξ 0 - ξ 1 ≠ 0) (f g h : ℝ) :
    weierstrassNullDeriv f g h = ξ ↔
      f = weierstrassF ξ ∧ g = weierstrassG ξ ∧ h = weierstrassH ξ := by
  constructor
  · intro heq
    have hf : f = weierstrassF ξ := by rw [← heq, weierstrassF_weierstrassNullDeriv]
    have hf_ne : f ≠ 0 := fun h0 ↦ hξ <| by
      have hsub := congrArg (fun v : Fin 4 → ℝ ↦ v 0 - v 1) heq
      rw [weierstrassNullDeriv_sub_zero_one, h0, mul_zero] at hsub
      exact hsub.symm
    refine ⟨hf, ?_, ?_⟩
    · rw [← heq, weierstrassG_weierstrassNullDeriv hf_ne]
    · rw [← heq, weierstrassH_weierstrassNullDeriv hf_ne]
  · rintro ⟨rfl, rfl, rfl⟩
    exact weierstrassNullDeriv_recovery hnull hξ

end AlgebraicWeierstrass

/-! ### 2. Smoothness, Calculus, Proposition 5.1, and Remark 5.1 -/

section Prop51AndRemark51

private lemma contDiffOn_pi_fin4 {n : ℕ∞ω} {I : Set ℝ} {φ : ℝ → Fin 4 → ℝ}
    (h0 : ContDiffOn ℝ n (fun t ↦ φ t 0) I) (h1 : ContDiffOn ℝ n (fun t ↦ φ t 1) I)
    (h2 : ContDiffOn ℝ n (fun t ↦ φ t 2) I) (h3 : ContDiffOn ℝ n (fun t ↦ φ t 3) I) :
    ContDiffOn ℝ n φ I := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Smoothness of `weierstrassDirVec (g t) (h t)` on `I`. -/
theorem contDiffOn_weierstrassDirVec {n : ℕ∞ω} {I : Set ℝ} {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g I) (hh : ContDiffOn ℝ n h I) :
    ContDiffOn ℝ n (fun t ↦ weierstrassDirVec (g t) (h t)) I := by
  refine contDiffOn_pi_fin4 ?_ ?_ ?_ ?_
  · exact (hg.mul hh).add contDiffOn_const
  · exact (hg.mul hh).sub contDiffOn_const
  · exact hh.sub hg
  · exact hh.add hg

/-- Smoothness of `weierstrassNullDeriv (f t) (g t) (h t)` on `I`. -/
theorem contDiffOn_weierstrassNullDeriv {n : ℕ∞ω} {I : Set ℝ} {f g h : ℝ → ℝ}
    (hf : ContDiffOn ℝ n f I) (hg : ContDiffOn ℝ n g I) (hh : ContDiffOn ℝ n h I) :
    ContDiffOn ℝ n (fun t ↦ weierstrassNullDeriv (f t) (g t) (h t)) I :=
  hf.smul (contDiffOn_weierstrassDirVec hg hh)

/-- Smoothness of `weierstrassF (ξ t)` on `I`. -/
theorem contDiffOn_weierstrassF {n : ℕ∞ω} {I : Set ℝ} {ξ : ℝ → Fin 4 → ℝ}
    (hξ : ContDiffOn ℝ n ξ I) : ContDiffOn ℝ n (fun t ↦ weierstrassF (ξ t)) I := by
  have h0 : ContDiffOn ℝ n (fun t ↦ ξ t 0) I := (contDiffOn_pi.mp hξ) 0
  have h1 : ContDiffOn ℝ n (fun t ↦ ξ t 1) I := (contDiffOn_pi.mp hξ) 1
  exact contDiffOn_const.mul (h0.sub h1)

/-- Smoothness of `weierstrassG (ξ t)` on `I` when `ξ t 0 - ξ t 1 ≠ 0` on `I`. -/
theorem contDiffOn_weierstrassG {n : ℕ∞ω} {I : Set ℝ} {ξ : ℝ → Fin 4 → ℝ}
    (hξ : ContDiffOn ℝ n ξ I) (hne : ∀ t ∈ I, ξ t 0 - ξ t 1 ≠ 0) :
    ContDiffOn ℝ n (fun t ↦ weierstrassG (ξ t)) I := by
  have h0 : ContDiffOn ℝ n (fun t ↦ ξ t 0) I := (contDiffOn_pi.mp hξ) 0
  have h1 : ContDiffOn ℝ n (fun t ↦ ξ t 1) I := (contDiffOn_pi.mp hξ) 1
  have h2 : ContDiffOn ℝ n (fun t ↦ ξ t 2) I := (contDiffOn_pi.mp hξ) 2
  have h3 : ContDiffOn ℝ n (fun t ↦ ξ t 3) I := (contDiffOn_pi.mp hξ) 3
  exact (h3.sub h2).div (h0.sub h1) hne

/-- Smoothness of `weierstrassH (ξ t)` on `I` when `ξ t 0 - ξ t 1 ≠ 0` on `I`. -/
theorem contDiffOn_weierstrassH {n : ℕ∞ω} {I : Set ℝ} {ξ : ℝ → Fin 4 → ℝ}
    (hξ : ContDiffOn ℝ n ξ I) (hne : ∀ t ∈ I, ξ t 0 - ξ t 1 ≠ 0) :
    ContDiffOn ℝ n (fun t ↦ weierstrassH (ξ t)) I := by
  have h0 : ContDiffOn ℝ n (fun t ↦ ξ t 0) I := (contDiffOn_pi.mp hξ) 0
  have h1 : ContDiffOn ℝ n (fun t ↦ ξ t 1) I := (contDiffOn_pi.mp hξ) 1
  have h2 : ContDiffOn ℝ n (fun t ↦ ξ t 2) I := (contDiffOn_pi.mp hξ) 2
  have h3 : ContDiffOn ℝ n (fun t ↦ ξ t 3) I := (contDiffOn_pi.mp hξ) 3
  exact (h3.add h2).div (h0.sub h1) hne

/-- Derivative of `t ↦ weierstrassDirVec (g t) (h t)`. -/
theorem hasDerivAt_weierstrassDirVec {g h : ℝ → ℝ} {g' h' t : ℝ}
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ weierstrassDirVec (g s) (h s))
      (weierstrassDirVecDeriv (g t) (h t) g' h') t := by
  rw [hasDerivAt_pi]
  intro i
  match i with
  | 0 => exact (hg.mul hh).add_const 1
  | 1 => exact (hg.mul hh).sub_const 1
  | 2 => exact hh.sub hg
  | 3 => exact hh.add hg

/-- Derivative of `t ↦ weierstrassNullDeriv (f t) (g t) (h t)`. -/
theorem hasDerivAt_weierstrassNullDeriv {f g h : ℝ → ℝ} {f' g' h' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun s ↦ weierstrassNullDeriv (f s) (g s) (h s))
      (f' • weierstrassDirVec (g t) (h t) +
        f t • weierstrassDirVecDeriv (g t) (h t) g' h') t :=
  (hf.smul (hasDerivAt_weierstrassDirVec hg hh)).congr_deriv (add_comm _ _)

/-- Fundamental theorem of calculus on an open preconnected interval `I`: integrating a
continuous function `φ : ℝ → Fin 4 → ℝ` from `t₀ ∈ I` yields a differentiable antiderivative
with derivative `φ t` at every `t ∈ I`. -/
theorem hasDerivAt_intervalIntegral_of_continuousOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {φ : ℝ → Fin 4 → ℝ}
    (hcont : ContinuousOn φ I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ ∫ τ in t₀..s, φ τ) (φ t) t := by
  have hsub : Set.uIcc t₀ t ⊆ I := hI_conn.ordConnected.uIcc_subset ht₀ ht
  have hint : IntervalIntegrable φ MeasureTheory.volume t₀ t :=
    (hcont.mono hsub).intervalIntegrable
  have hmeas : StronglyMeasurableAtFilter φ (𝓝 t) MeasureTheory.volume :=
    hcont.stronglyMeasurableAtFilter hI_open t ht
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hcont.continuousAt (hI_open.mem_nhds ht))

/-- Integrating a `C^n` (`n : ℕ∞`) vector function on an open preconnected interval `I` yields a
`C^(n + 1)` function on `I` (and in particular `C^∞` when `n = ⊤`). -/
theorem contDiffOn_intervalIntegral_of_contDiffOn {n : ℕ∞} {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {φ : ℝ → Fin 4 → ℝ}
    (hφ : ContDiffOn ℝ (n : ℕ∞ω) φ I) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) (fun s ↦ ∫ τ in t₀..s, φ τ) I := by
  have hderiv : ∀ t ∈ I, HasDerivAt (fun s ↦ ∫ τ in t₀..s, φ τ) (φ t) t := fun t ht ↦
    hasDerivAt_intervalIntegral_of_continuousOn hI_open hI_conn ht₀ hφ.continuousOn ht
  have hdiff : DifferentiableOn ℝ (fun s ↦ ∫ τ in t₀..s, φ τ) I := fun t ht ↦
    (hderiv t ht).differentiableAt.differentiableWithinAt
  rw [contDiffOn_succ_iff_deriv_of_isOpen hI_open]
  refine ⟨hdiff, fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩
  exact hφ.congr fun t ht ↦ (hderiv t ht).deriv

/-- Smoothness (`C^∞`) of the interval integral of a `C^∞` function on an open preconnected
interval. -/
theorem contDiffOn_infty_intervalIntegral_of_contDiffOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {φ : ℝ → Fin 4 → ℝ}
    (hφ : ContDiffOn ℝ ∞ φ I) :
    ContDiffOn ℝ ∞ (fun s ↦ ∫ τ in t₀..s, φ τ) I := by
  have h := contDiffOn_intervalIntegral_of_contDiffOn (n := ⊤) hI_open hI_conn ht₀ hφ
  simpa using h

/-- Forward Weierstrass representation and uniqueness: if `α` is a smooth null curve on an open
set `I` whose tangent components satisfy `(deriv α t) 0 - (deriv α t) 1 ≠ 0`, then `deriv α` has
a unique Weierstrass representation `(f, g, h)` given by `weierstrassF`, `weierstrassG`,
`weierstrassH` of `deriv α`, with `f, g, h` smooth (`C^∞`) on `I` and `f t ≠ 0`. -/
theorem existsUnique_weierstrass_of_nullCurve {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Fin 4 → ℝ}
    (hα : ContDiffOn ℝ ∞ α I) (hnull : ∀ t ∈ I, r42Quad (deriv α t) = 0)
    (hξ : ∀ t ∈ I, deriv α t 0 - deriv α t 1 ≠ 0) :
    let f : ℝ → ℝ := fun t ↦ weierstrassF (deriv α t)
    let g : ℝ → ℝ := fun t ↦ weierstrassG (deriv α t)
    let h : ℝ → ℝ := fun t ↦ weierstrassH (deriv α t)
    ContDiffOn ℝ ∞ f I ∧ ContDiffOn ℝ ∞ g I ∧ ContDiffOn ℝ ∞ h I ∧
      (∀ t ∈ I, f t ≠ 0) ∧
      (∀ t ∈ I, deriv α t = weierstrassNullDeriv (f t) (g t) (h t)) ∧
      (∀ f₁ g₁ h₁ : ℝ → ℝ,
        (∀ t ∈ I, deriv α t = weierstrassNullDeriv (f₁ t) (g₁ t) (h₁ t)) →
        ∀ t ∈ I, f₁ t = f t ∧ g₁ t = g t ∧ h₁ t = h t) := by
  have hdα : ContDiffOn ℝ ∞ (deriv α) I := hα.deriv_of_isOpen hI (le_refl ∞)
  refine ⟨contDiffOn_weierstrassF hdα, contDiffOn_weierstrassG hdα hξ,
    contDiffOn_weierstrassH hdα hξ, ?_, ?_, ?_⟩
  · intro t ht hf0
    dsimp only at hf0
    rw [weierstrassF_def] at hf0
    exact hξ t ht (by linarith)
  · intro t ht
    exact (weierstrassNullDeriv_recovery (hnull t ht) (hξ t ht)).symm
  · intro f₁ g₁ h₁ hrep t ht
    exact (weierstrassNullDeriv_eq_iff (hnull t ht) (hξ t ht) (f₁ t) (g₁ t) (h₁ t)).mp
      (hrep t ht).symm

/-- Converse Weierstrass integration: any triple `(f, g, h)` of smooth (`C^∞`) real
functions on a nonempty open interval `I` with `f ≠ 0` integrates to a smooth null curve `α` on
`I` satisfying `deriv α t = weierstrassNullDeriv (f t) (g t) (h t)` and
`deriv α t 0 - deriv α t 1 ≠ 0`. -/
theorem exists_nullCurve_of_weierstrass {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {f g h : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f I) (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hf_ne : ∀ t ∈ I, f t ≠ 0) :
    ∃ α : ℝ → Fin 4 → ℝ, ContDiffOn ℝ ∞ α I ∧
      (∀ t ∈ I, r42Quad (deriv α t) = 0) ∧
      (∀ t ∈ I, deriv α t = weierstrassNullDeriv (f t) (g t) (h t)) ∧
      (∀ t ∈ I, deriv α t 0 - deriv α t 1 ≠ 0) := by
  let φ : ℝ → Fin 4 → ℝ := fun t ↦ weierstrassNullDeriv (f t) (g t) (h t)
  have hφ : ContDiffOn ℝ ∞ φ I := contDiffOn_weierstrassNullDeriv hf hg hh
  let α : ℝ → Fin 4 → ℝ := fun t ↦ ∫ τ in t₀..t, φ τ
  have hα : ContDiffOn ℝ ∞ α I :=
    contDiffOn_infty_intervalIntegral_of_contDiffOn hI_open hI_conn ht₀ hφ
  have hd : ∀ t ∈ I, deriv α t = φ t := fun t ht ↦
    (hasDerivAt_intervalIntegral_of_continuousOn hI_open hI_conn ht₀ hφ.continuousOn ht).deriv
  refine ⟨α, hα, ?_, hd, ?_⟩
  · intro t ht
    rw [hd t ht]
    exact r42Quad_weierstrassNullDeriv (f t) (g t) (h t)
  · intro t ht
    rw [hd t ht, weierstrassNullDeriv_sub_zero_one]
    exact mul_ne_zero two_ne_zero (hf_ne t ht)

/-- Linear matrix action on a curve commutes with differentiation. -/
theorem hasDerivAt_mulVec (A : Matrix (Fin 4) (Fin 4) ℝ) {α : ℝ → Fin 4 → ℝ}
    {α' : Fin 4 → ℝ} {t : ℝ} (h : HasDerivAt α α' t) :
    HasDerivAt (fun s ↦ A *ᵥ α s) (A *ᵥ α') t :=
  (A.mulVecLin.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t h

/-- Derivative of `t ↦ A *ᵥ α t` equals `A *ᵥ deriv α t` at differentiable points. -/
theorem deriv_mulVec (A : Matrix (Fin 4) (Fin 4) ℝ) {α : ℝ → Fin 4 → ℝ} {t : ℝ}
    (h : DifferentiableAt ℝ α t) :
    deriv (fun s ↦ A *ᵥ α s) t = A *ᵥ deriv α t :=
  (hasDerivAt_mulVec A h.hasDerivAt).deriv

/-- Derivative of `t ↦ A *ᵥ α t + v` equals `A *ᵥ deriv α t` at differentiable points. -/
theorem deriv_mulVec_add_const (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ)
    {α : ℝ → Fin 4 → ℝ} {t : ℝ} (h : DifferentiableAt ℝ α t) :
    deriv (fun s ↦ A *ᵥ α s + v) t = A *ᵥ deriv α t :=
  ((hasDerivAt_mulVec A h.hasDerivAt).add_const v).deriv

/-- At any point `t₀ ∈ I` where `deriv α t₀ ≠ 0` and `α` is `C¹` on an open set `I`, there exist
`A ∈ SO⁺(2,2,ℝ)` and an open neighborhood `U ⊆ I` of `t₀` on which the transformed curve `A *ᵥ α t`
satisfies `(deriv (A *ᵥ α) t) 0 - (deriv (A *ᵥ α) t) 1 ≠ 0`. -/
theorem exists_isSO22Plus_deriv_sub_ne_zero_nhds {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {α : ℝ → Fin 4 → ℝ} (hα : ContDiffOn ℝ 1 α I) (hne : deriv α t₀ ≠ 0) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (U : Set ℝ),
      IsSO22Plus A ∧ IsOpen U ∧ IsPreconnected U ∧ t₀ ∈ U ∧ U ⊆ I ∧
      ∀ t ∈ U, deriv (fun s ↦ A *ᵥ α s) t 0 - deriv (fun s ↦ A *ᵥ α s) t 1 ≠ 0 := by
  obtain ⟨A, hA, hsub₀⟩ := exists_isSO22Plus_sub_ne_zero hne
  have hcont_d : ContinuousOn (deriv α) I := hα.continuousOn_deriv_of_isOpen hI (le_refl 1)
  have hcont_lin : Continuous (fun v : Fin 4 → ℝ ↦ (A *ᵥ v) 0 - (A *ᵥ v) 1) := by
    have hcontA : Continuous (fun v : Fin 4 → ℝ ↦ A *ᵥ v) :=
      A.mulVecLin.toContinuousLinearMap.continuous
    exact (continuous_apply 0 |>.comp hcontA).sub (continuous_apply 1 |>.comp hcontA)
  have hcont_g : ContinuousAt (fun t ↦ (A *ᵥ deriv α t) 0 - (A *ᵥ deriv α t) 1) t₀ :=
    hcont_lin.continuousAt.comp (hcont_d.continuousAt (hI.mem_nhds ht₀))
  have hnhds : ∀ᶠ t in 𝓝 t₀, (A *ᵥ deriv α t) 0 - (A *ᵥ deriv α t) 1 ≠ 0 :=
    hcont_g.eventually_ne hsub₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hnhds.and (hI.mem_nhds ht₀))
  refine ⟨A, Metric.ball t₀ r, hA, Metric.isOpen_ball, (convex_ball t₀ r).isPreconnected,
    Metric.mem_ball_self hr_pos, fun t ht ↦ (hr_sub ht).2, fun t ht ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ α t :=
    (hα.differentiableOn (by simp)).differentiableAt (hI.mem_nhds (hr_sub ht).2)
  rw [deriv_mulVec A hdiff]
  exact (hr_sub ht).1

/-- Simultaneous local nonvanishing of the first-two-coordinate difference for a pair of curves `α₁`
at `t₁₀` and `α₂` at `t₂₀` using a single proper orthochronous motion `A ∈ SO⁺(2,2,ℝ)`. -/
theorem exists_isSO22Plus_deriv_sub_ne_zero_pair_nhds {I₁ I₂ : Set ℝ} (hI₁ : IsOpen I₁)
    (hI₂ : IsOpen I₂) {t₁₀ t₂₀ : ℝ} (ht₁₀ : t₁₀ ∈ I₁) (ht₂₀ : t₂₀ ∈ I₂)
    {α₁ α₂ : ℝ → Fin 4 → ℝ} (hα₁ : ContDiffOn ℝ 1 α₁ I₁) (hα₂ : ContDiffOn ℝ 1 α₂ I₂)
    (hne₁ : deriv α₁ t₁₀ ≠ 0) (hne₂ : deriv α₂ t₂₀ ≠ 0) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (U₁ U₂ : Set ℝ),
      IsSO22Plus A ∧ IsOpen U₁ ∧ IsPreconnected U₁ ∧ t₁₀ ∈ U₁ ∧ U₁ ⊆ I₁ ∧
      IsOpen U₂ ∧ IsPreconnected U₂ ∧ t₂₀ ∈ U₂ ∧ U₂ ⊆ I₂ ∧
      (∀ t₁ ∈ U₁, deriv (fun s ↦ A *ᵥ α₁ s) t₁ 0 - deriv (fun s ↦ A *ᵥ α₁ s) t₁ 1 ≠ 0) ∧
      (∀ t₂ ∈ U₂, deriv (fun s ↦ A *ᵥ α₂ s) t₂ 0 - deriv (fun s ↦ A *ᵥ α₂ s) t₂ 1 ≠ 0) := by
  obtain ⟨A, hA, hsub₁₀, hsub₂₀⟩ := exists_isSO22Plus_sub_ne_zero_pair hne₁ hne₂
  have hcont_lin : Continuous (fun v : Fin 4 → ℝ ↦ (A *ᵥ v) 0 - (A *ᵥ v) 1) := by
    have hcontA : Continuous (fun v : Fin 4 → ℝ ↦ A *ᵥ v) :=
      A.mulVecLin.toContinuousLinearMap.continuous
    exact (continuous_apply 0 |>.comp hcontA).sub (continuous_apply 1 |>.comp hcontA)
  have hcont₁ : ContinuousAt (fun t ↦ (A *ᵥ deriv α₁ t) 0 - (A *ᵥ deriv α₁ t) 1) t₁₀ :=
    hcont_lin.continuousAt.comp
      ((hα₁.continuousOn_deriv_of_isOpen hI₁ (le_refl 1)).continuousAt (hI₁.mem_nhds ht₁₀))
  have hcont₂ : ContinuousAt (fun t ↦ (A *ᵥ deriv α₂ t) 0 - (A *ᵥ deriv α₂ t) 1) t₂₀ :=
    hcont_lin.continuousAt.comp
      ((hα₂.continuousOn_deriv_of_isOpen hI₂ (le_refl 1)).continuousAt (hI₂.mem_nhds ht₂₀))
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    ((hcont₁.eventually_ne hsub₁₀).and (hI₁.mem_nhds ht₁₀))
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp
    ((hcont₂.eventually_ne hsub₂₀).and (hI₂.mem_nhds ht₂₀))
  refine ⟨A, Metric.ball t₁₀ r₁, Metric.ball t₂₀ r₂, hA,
    Metric.isOpen_ball, (convex_ball t₁₀ r₁).isPreconnected, Metric.mem_ball_self hr₁_pos,
    fun t ht ↦ (hr₁_sub ht).2,
    Metric.isOpen_ball, (convex_ball t₂₀ r₂).isPreconnected, Metric.mem_ball_self hr₂_pos,
    fun t ht ↦ (hr₂_sub ht).2, ?_, ?_⟩
  · intro t ht
    have hdiff : DifferentiableAt ℝ α₁ t :=
      (hα₁.differentiableOn (by simp)).differentiableAt (hI₁.mem_nhds (hr₁_sub ht).2)
    rw [deriv_mulVec A hdiff]
    exact (hr₁_sub ht).1
  · intro t ht
    have hdiff : DifferentiableAt ℝ α₂ t :=
      (hα₂.differentiableOn (by simp)).differentiableAt (hI₂.mem_nhds (hr₂_sub ht).2)
    rw [deriv_mulVec A hdiff]
    exact (hr₂_sub ht).1

end Prop51AndRemark51

/-! ### 3. Spinor Matrix Transformation and Theorem 5.2 -/

section Theorem52

/-- Spinor $2 \times 2$ matrix of a Weierstrass tangent vector `weierstrassNullDeriv f g h`. -/
@[simp] theorem spinorMat_weierstrassNullDeriv (f g h : ℝ) :
    spinorMat (weierstrassNullDeriv f g h) =
      !![2 * f * g, 2 * f * g * h; 2 * f, 2 * f * h] := by
  ext i j
  match i, j with
  | 0, 0 =>
    rw [spinorMat_zero_zero, weierstrassNullDeriv_two, weierstrassNullDeriv_three]
    dsimp; ring
  | 0, 1 =>
    rw [spinorMat_zero_one, weierstrassNullDeriv_zero, weierstrassNullDeriv_one]
    dsimp; ring
  | 1, 0 =>
    rw [spinorMat_one_zero, weierstrassNullDeriv_zero, weierstrassNullDeriv_one]
    dsimp; ring
  | 1, 1 =>
    rw [spinorMat_one_one, weierstrassNullDeriv_two, weierstrassNullDeriv_three]
    dsimp; ring

/-- Spinor matrix recovery formula for `weierstrassF`. -/
theorem weierstrassF_eq_spinorMat (ξ : Fin 4 → ℝ) :
    weierstrassF ξ = (1 / 2 : ℝ) * spinorMat ξ 1 0 := by
  rw [weierstrassF_def, spinorMat_one_zero]; ring

/-- Spinor matrix recovery formula for `weierstrassG`. -/
theorem weierstrassG_eq_spinorMat (ξ : Fin 4 → ℝ) :
    weierstrassG ξ = spinorMat ξ 0 0 / spinorMat ξ 1 0 := by
  rw [weierstrassG_def, spinorMat_zero_zero, spinorMat_one_zero]

/-- Spinor matrix recovery formula for `weierstrassH`. -/
theorem weierstrassH_eq_spinorMat (ξ : Fin 4 → ℝ) :
    weierstrassH ξ = spinorMat ξ 1 1 / spinorMat ξ 1 0 := by
  rw [weierstrassH_def, spinorMat_one_one, spinorMat_one_zero]

/-- Real Möbius (linear-fractional) transformation `(a x + b) / (c x + d)`. -/
noncomputable def mobius (a b c d x : ℝ) : ℝ := (a * x + b) / (c * x + d)

theorem mobius_def (a b c d x : ℝ) :
    mobius a b c d x = (a * x + b) / (c * x + d) := rfl

@[simp, grind =] theorem mobius_apply (a b c d x : ℝ) :
    mobius a b c d x = (a * x + b) / (c * x + d) := rfl

/-- Derivative formula for `t ↦ mobius a b c d (g t)` at a point where `c * g t + d ≠ 0`. -/
theorem hasDerivAt_mobius {a b c d : ℝ} {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t)
    (hden : c * g t + d ≠ 0) :
    HasDerivAt (fun s ↦ mobius a b c d (g s))
      ((a * d - b * c) * g' / (c * g t + d) ^ 2) t := by
  have hnum : HasDerivAt (fun s ↦ a * g s + b) (a * g') t := (hg.const_mul a).add_const b
  have hden' : HasDerivAt (fun s ↦ c * g s + d) (c * g') t := (hg.const_mul c).add_const d
  have hdiv := hnum.div hden' hden
  refine hdiv.congr_deriv ?_
  field_simp [hden]
  ring

theorem deriv_mobius {a b c d : ℝ} {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t)
    (hden : c * g t + d ≠ 0) :
    deriv (fun s ↦ mobius a b c d (g s)) t =
      (a * d - b * c) * deriv g t / (c * g t + d) ^ 2 :=
  (hasDerivAt_mobius hg.hasDerivAt hden).deriv

theorem contDiffOn_mobius {n : ℕ∞ω} {I : Set ℝ} {a b c d : ℝ} {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ n g I) (hden : ∀ t ∈ I, c * g t + d ≠ 0) :
    ContDiffOn ℝ n (fun t ↦ mobius a b c d (g t)) I :=
  ((contDiffOn_const.mul hg).add contDiffOn_const).div
    ((contDiffOn_const.mul hg).add contDiffOn_const) hden

/-- Left $2 \times 2$ spinor matrix `!![a₁, b₁; c₁, d₁]` corresponding to the Möbius coefficients
`(a₁, b₁, c₁, d₁)` of `g`. -/
def mobiusLeftMat (a₁ b₁ c₁ d₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a₁, b₁; c₁, d₁]

/-- Right $2 \times 2$ spinor matrix `!![a₂, -b₂; -c₂, d₂]` whose adjugate encodes the Möbius
coefficients `(a₂, b₂, c₂, d₂)` of `h`. -/
def mobiusRightMat (a₂ b₂ c₂ d₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a₂, -b₂; -c₂, d₂]

@[simp] theorem det_mobiusLeftMat (a₁ b₁ c₁ d₁ : ℝ) :
    (mobiusLeftMat a₁ b₁ c₁ d₁).det = a₁ * d₁ - b₁ * c₁ := by
  rw [mobiusLeftMat, Matrix.det_fin_two]; simp

@[simp] theorem det_mobiusRightMat (a₂ b₂ c₂ d₂ : ℝ) :
    (mobiusRightMat a₂ b₂ c₂ d₂).det = a₂ * d₂ - b₂ * c₂ := by
  rw [mobiusRightMat, Matrix.det_fin_two]; simp

/-- Spinor matrix product `mobiusLeftMat * S * adj(mobiusRightMat)` in explicit entries. -/
theorem spinorMat_mobius_product (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ f g h : ℝ) :
    mobiusLeftMat a₁ b₁ c₁ d₁ * spinorMat (weierstrassNullDeriv f g h) *
        Matrix.adjugate (mobiusRightMat a₂ b₂ c₂ d₂) =
      !![2 * f * (a₁ * g + b₁) * (c₂ * h + d₂), 2 * f * (a₁ * g + b₁) * (a₂ * h + b₂);
         2 * f * (c₁ * g + d₁) * (c₂ * h + d₂), 2 * f * (c₁ * g + d₁) * (a₂ * h + b₂)] := by
  rw [spinorMat_weierstrassNullDeriv, mobiusLeftMat, mobiusRightMat, Matrix.adjugate_fin_two]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Action of `spinorActionMatrix (mobiusLeftMat ...) (mobiusRightMat ...)` on a Weierstrass
null tangent vector. -/
theorem spinorActionMatrix_mulVec_weierstrassNullDeriv
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ f g h : ℝ) (hc₁ : c₁ * g + d₁ ≠ 0) (hc₂ : c₂ * h + d₂ ≠ 0) :
    spinorActionMatrix (mobiusLeftMat a₁ b₁ c₁ d₁) (mobiusRightMat a₂ b₂ c₂ d₂) *ᵥ
        weierstrassNullDeriv f g h =
      weierstrassNullDeriv (f * (c₁ * g + d₁) * (c₂ * h + d₂))
        (mobius a₁ b₁ c₁ d₁ g) (mobius a₂ b₂ c₂ d₂ h) := by
  apply spinorMatEquiv.injective
  simp only [spinorMatEquiv_apply]
  rw [spinorMat_spinorActionMatrix_mulVec, spinorMat_mobius_product, spinorMat_weierstrassNullDeriv]
  ext i j
  match i, j with
  | 0, 0 =>
    dsimp [mobius]
    rw [show 2 * (f * (c₁ * g + d₁) * (c₂ * h + d₂)) * ((a₁ * g + b₁) / (c₁ * g + d₁)) =
        2 * f * (c₂ * h + d₂) * ((c₁ * g + d₁) * ((a₁ * g + b₁) / (c₁ * g + d₁))) by ring,
      mul_div_cancel₀ _ hc₁]
    ring
  | 0, 1 =>
    dsimp [mobius]
    rw [show 2 * (f * (c₁ * g + d₁) * (c₂ * h + d₂)) * ((a₁ * g + b₁) / (c₁ * g + d₁)) *
          ((a₂ * h + b₂) / (c₂ * h + d₂)) =
        2 * f * ((c₁ * g + d₁) * ((a₁ * g + b₁) / (c₁ * g + d₁))) *
          ((c₂ * h + d₂) * ((a₂ * h + b₂) / (c₂ * h + d₂))) by ring,
      mul_div_cancel₀ _ hc₁, mul_div_cancel₀ _ hc₂]
  | 1, 0 =>
    dsimp
    ring
  | 1, 1 =>
    dsimp [mobius]
    rw [show 2 * (f * (c₁ * g + d₁) * (c₂ * h + d₂)) * ((a₂ * h + b₂) / (c₂ * h + d₂)) =
        2 * f * (c₁ * g + d₁) * ((c₂ * h + d₂) * ((a₂ * h + b₂) / (c₂ * h + d₂))) by ring,
      mul_div_cancel₀ _ hc₂]

/-- Non-vanishing of Möbius denominators implied by `fhat = f * (c₁ * g + d₁) * (c₂ * h + d₂)`
whenever `fhat ≠ 0`. -/
theorem mobius_denom_ne_zero_of_eq {fhat f c₁ g d₁ c₂ h d₂ : ℝ} (hfhat : fhat ≠ 0)
    (heq : fhat = f * (c₁ * g + d₁) * (c₂ * h + d₂)) :
    c₁ * g + d₁ ≠ 0 ∧ c₂ * h + d₂ ≠ 0 := by
  constructor
  · intro h0
    apply hfhat
    rw [heq, h0, mul_zero, zero_mul]
  · intro h0
    apply hfhat
    rw [heq, h0, mul_zero]

private lemma weierstrass_mobius_of_spinorActionMatrix {B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ}
    {f g h fhat ghat hhat : ℝ} (hfhat : fhat ≠ 0)
    (heq : spinorActionMatrix B₁ B₂ *ᵥ weierstrassNullDeriv f g h =
      weierstrassNullDeriv fhat ghat hhat) :
    let a₁ := B₁ 0 0
    let b₁ := B₁ 0 1
    let c₁ := B₁ 1 0
    let d₁ := B₁ 1 1
    let a₂ := B₂ 0 0
    let b₂ := -B₂ 0 1
    let c₂ := -B₂ 1 0
    let d₂ := B₂ 1 1
    a₁ * d₁ - b₁ * c₁ = B₁.det ∧ a₂ * d₂ - b₂ * c₂ = B₂.det ∧
      fhat = f * (c₁ * g + d₁) * (c₂ * h + d₂) ∧
      ghat = mobius a₁ b₁ c₁ d₁ g ∧ hhat = mobius a₂ b₂ c₂ d₂ h := by
  have hB₁ : B₁ = mobiusLeftMat (B₁ 0 0) (B₁ 0 1) (B₁ 1 0) (B₁ 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mobiusLeftMat]
  have hB₂ : B₂ = mobiusRightMat (B₂ 0 0) (-B₂ 0 1) (-B₂ 1 0) (B₂ 1 1) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mobiusRightMat]
  have hmat := congrArg spinorMat heq
  rw [spinorMat_spinorActionMatrix_mulVec] at hmat
  conv_lhs at hmat => rw [hB₁, hB₂, spinorMat_mobius_product]
  rw [spinorMat_weierstrassNullDeriv] at hmat
  have hs00 := congrFun (congrFun hmat 0) 0
  have hs10 := congrFun (congrFun hmat 1) 0
  have hs11 := congrFun (congrFun hmat 1) 1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at hs00 hs10 hs11
  have hf_eq : fhat = f * (B₁ 1 0 * g + B₁ 1 1) * (-B₂ 1 0 * h + B₂ 1 1) := by linarith
  have hden := mobius_denom_ne_zero_of_eq hfhat hf_eq
  have hf_ne : f ≠ 0 := fun h0 ↦ hfhat (by rw [hf_eq, h0, zero_mul, zero_mul])
  refine ⟨?_, ?_, hf_eq, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
  · rw [Matrix.det_fin_two]; ring
  · rw [mobius_def]
    have hfac : 2 * f * (-B₂ 1 0 * h + B₂ 1 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hf_ne) hden.2
    have hmul : 2 * f * (-B₂ 1 0 * h + B₂ 1 1) * ((B₁ 1 0 * g + B₁ 1 1) * ghat) =
        2 * f * (-B₂ 1 0 * h + B₂ 1 1) * (B₁ 0 0 * g + B₁ 0 1) := by
      calc 2 * f * (-B₂ 1 0 * h + B₂ 1 1) * ((B₁ 1 0 * g + B₁ 1 1) * ghat)
          = 2 * (f * (B₁ 1 0 * g + B₁ 1 1) * (-B₂ 1 0 * h + B₂ 1 1)) * ghat := by ring
        _ = 2 * fhat * ghat := by rw [← hf_eq]
        _ = 2 * f * (B₁ 0 0 * g + B₁ 0 1) * (-B₂ 1 0 * h + B₂ 1 1) := hs00.symm
        _ = 2 * f * (-B₂ 1 0 * h + B₂ 1 1) * (B₁ 0 0 * g + B₁ 0 1) := by ring
    exact (eq_div_iff hden.1).mpr ((mul_comm _ _).trans (mul_left_cancel₀ hfac hmul))
  · rw [mobius_def]
    have hfac : 2 * f * (B₁ 1 0 * g + B₁ 1 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hf_ne) hden.1
    have hmul : 2 * f * (B₁ 1 0 * g + B₁ 1 1) * ((-B₂ 1 0 * h + B₂ 1 1) * hhat) =
        2 * f * (B₁ 1 0 * g + B₁ 1 1) * (B₂ 0 0 * h + -B₂ 0 1) := by
      calc 2 * f * (B₁ 1 0 * g + B₁ 1 1) * ((-B₂ 1 0 * h + B₂ 1 1) * hhat)
          = 2 * (f * (B₁ 1 0 * g + B₁ 1 1) * (-B₂ 1 0 * h + B₂ 1 1)) * hhat := by ring
        _ = 2 * fhat * hhat := by rw [← hf_eq]
        _ = 2 * f * (B₁ 1 0 * g + B₁ 1 1) * (B₂ 0 0 * h + -B₂ 0 1) := hs11.symm
    exact (eq_div_iff hden.2).mpr ((mul_comm _ _).trans (mul_left_cancel₀ hfac hmul))

private lemma exists_affine_motion_of_deriv_eq {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {A : Matrix (Fin 4) (Fin 4) ℝ} {α αhat : ℝ → Fin 4 → ℝ}
    (hα : DifferentiableOn ℝ α I) (hαhat : DifferentiableOn ℝ αhat I)
    (hderiv : ∀ t ∈ I, deriv αhat t = A *ᵥ deriv α t) :
    ∃ v : Fin 4 → ℝ, ∀ t ∈ I, αhat t = A *ᵥ α t + v := by
  have hcomp : DifferentiableOn ℝ (fun t ↦ A *ᵥ α t) I := fun t ht ↦
    (hasDerivAt_mulVec A (hα.differentiableAt (hI_open.mem_nhds ht)).hasDerivAt).differentiableAt
      |>.differentiableWithinAt
  have heqOn : I.EqOn (deriv αhat) (deriv (fun t ↦ A *ᵥ α t)) := fun t ht ↦ by
    rw [deriv_mulVec A (hα.differentiableAt (hI_open.mem_nhds ht)), hderiv t ht]
  obtain ⟨v, hv⟩ := hI_open.exists_eq_add_of_deriv_eq hI_conn hαhat hcomp heqOn
  exact ⟨v, hv⟩

/-- Orthochronous Weierstrass congruence equivalence: two null curves given by Weierstrass
representations on an open interval `I` are related by a proper orthochronous motion in
`SO⁺(2,2,ℝ)` if and only if their Weierstrass functions satisfy Möbius transformations with
determinant `+1` and the corresponding scaling law for `f`. -/
theorem isSO22Plus_iff_mobius_weierstrass {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {α αhat : ℝ → Fin 4 → ℝ} {f g h fhat ghat hhat : ℝ → ℝ}
    (hα : DifferentiableOn ℝ α I) (hαhat : DifferentiableOn ℝ αhat I)
    (hfhat : ∀ t ∈ I, fhat t ≠ 0)
    (hrep : ∀ t ∈ I, deriv α t = weierstrassNullDeriv (f t) (g t) (h t))
    (hrephat : ∀ t ∈ I, deriv αhat t = weierstrassNullDeriv (fhat t) (ghat t) (hhat t)) :
    (∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ),
        IsSO22Plus A ∧ ∀ t ∈ I, αhat t = A *ᵥ α t + v) ↔
      (∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ,
        a₁ * d₁ - b₁ * c₁ = 1 ∧ a₂ * d₂ - b₂ * c₂ = 1 ∧
        ∀ t ∈ I,
          fhat t = f t * (c₁ * g t + d₁) * (c₂ * h t + d₂) ∧
          ghat t = mobius a₁ b₁ c₁ d₁ (g t) ∧
          hhat t = mobius a₂ b₂ c₂ d₂ (h t)) := by
  constructor
  · rintro ⟨A, v, hA, haff⟩
    obtain ⟨B₁, B₂, rfl⟩ := exists_spinor_pair_of_isSO22Plus hA
    refine ⟨(B₁ : Matrix (Fin 2) (Fin 2) ℝ) 0 0, (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 0 1,
      (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (B₁ : Matrix (Fin 2) (Fin 2) ℝ) 1 1,
      (B₂ : Matrix (Fin 2) (Fin 2) ℝ) 0 0, -(B₂ : Matrix (Fin 2) (Fin 2) ℝ) 0 1,
      -(B₂ : Matrix (Fin 2) (Fin 2) ℝ) 1 0, (B₂ : Matrix (Fin 2) (Fin 2) ℝ) 1 1, ?_, ?_, ?_⟩
    · have hd1 := B₁.det_coe
      rw [Matrix.det_fin_two] at hd1
      exact hd1
    · have hd2 := B₂.det_coe
      rw [Matrix.det_fin_two] at hd2
      linarith
    · intro t ht
      have hd_eq : spinorActionMatrix (B₁ : Matrix (Fin 2) (Fin 2) ℝ)
            (B₂ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ weierstrassNullDeriv (f t) (g t) (h t) =
          weierstrassNullDeriv (fhat t) (ghat t) (hhat t) := by
        have hcong : αhat =ᶠ[𝓝 t] fun s ↦
            spinorActionMatrix (B₁ : Matrix (Fin 2) (Fin 2) ℝ)
              (B₂ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ α s + v :=
          Filter.Eventually.mono (hI_open.mem_nhds ht) haff
        have hderiv : deriv αhat t =
            spinorActionMatrix (B₁ : Matrix (Fin 2) (Fin 2) ℝ)
              (B₂ : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ deriv α t := by
          rw [hcong.deriv_eq,
            deriv_mulVec_add_const _ v (hα.differentiableAt (hI_open.mem_nhds ht))]
        rw [← hrep t ht, ← hderiv, hrephat t ht]
      have hres := weierstrass_mobius_of_spinorActionMatrix (hfhat t ht) hd_eq
      exact ⟨hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
  · rintro ⟨a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, hd1, hd2, hmob⟩
    let B₁ : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
      ⟨mobiusLeftMat a₁ b₁ c₁ d₁, by simpa using hd1⟩
    let B₂ : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
      ⟨mobiusRightMat a₂ b₂ c₂ d₂, by simpa using hd2⟩
    let A := spinorActionMatrix (B₁ : Matrix (Fin 2) (Fin 2) ℝ) (B₂ : Matrix (Fin 2) (Fin 2) ℝ)
    have hderiv : ∀ t ∈ I, deriv αhat t = A *ᵥ deriv α t := by
      intro t ht
      rcases hmob t ht with ⟨hf_eq, hg_eq, hh_eq⟩
      have hden := mobius_denom_ne_zero_of_eq (hfhat t ht) hf_eq
      rw [hrephat t ht, hrep t ht, hf_eq, hg_eq, hh_eq]
      exact (spinorActionMatrix_mulVec_weierstrassNullDeriv
        a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ (f t) (g t) (h t) hden.1 hden.2).symm
    obtain ⟨v, hv⟩ := exists_affine_motion_of_deriv_eq hI_open hI_conn hα hαhat hderiv
    exact ⟨A, v, isSO22Plus_spinorActionMatrix B₁ B₂, hv⟩

/-- Proper-motion Weierstrass congruence equivalence: two null curves `α` and `αhat` given by
Weierstrass representations `(f, g, h)` and `(fhat, ghat, hhat)` on an open interval `I` are
related by a proper motion `αhat t = A *ᵥ α t + v` with `A ∈ SO(2,2,ℝ)` if and only if their
Weierstrass functions are related by Möbius transformations with `a₁ d₁ - b₁ c₁ = a₂ d₂ - b₂ c₂
= ±1` and the corresponding scaling law for `f`. -/
theorem isSO22_iff_mobius_weierstrass {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {α αhat : ℝ → Fin 4 → ℝ} {f g h fhat ghat hhat : ℝ → ℝ}
    (hα : DifferentiableOn ℝ α I) (hαhat : DifferentiableOn ℝ αhat I)
    (hfhat : ∀ t ∈ I, fhat t ≠ 0)
    (hrep : ∀ t ∈ I, deriv α t = weierstrassNullDeriv (f t) (g t) (h t))
    (hrephat : ∀ t ∈ I, deriv αhat t = weierstrassNullDeriv (fhat t) (ghat t) (hhat t)) :
    (∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ),
        IsSO22 A ∧ ∀ t ∈ I, αhat t = A *ᵥ α t + v) ↔
      (∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ,
        ((a₁ * d₁ - b₁ * c₁ = 1 ∧ a₂ * d₂ - b₂ * c₂ = 1) ∨
          (a₁ * d₁ - b₁ * c₁ = -1 ∧ a₂ * d₂ - b₂ * c₂ = -1)) ∧
        ∀ t ∈ I,
          fhat t = f t * (c₁ * g t + d₁) * (c₂ * h t + d₂) ∧
          ghat t = mobius a₁ b₁ c₁ d₁ (g t) ∧
          hhat t = mobius a₂ b₂ c₂ d₂ (h t)) := by
  constructor
  · rintro ⟨A, v, hA, haff⟩
    obtain ⟨B₁, B₂, hdet, rfl⟩ := exists_spinor_pair_of_isSO22 hA
    refine ⟨B₁ 0 0, B₁ 0 1, B₁ 1 0, B₁ 1 1, B₂ 0 0, -B₂ 0 1, -B₂ 1 0, B₂ 1 1, ?_, ?_⟩
    · rcases hdet with ⟨hd1, hd2⟩ | ⟨hd1, hd2⟩
      · left
        rw [Matrix.det_fin_two] at hd1 hd2
        exact ⟨hd1, by linarith⟩
      · right
        rw [Matrix.det_fin_two] at hd1 hd2
        exact ⟨hd1, by linarith⟩
    · intro t ht
      have hd_eq : spinorActionMatrix B₁ B₂ *ᵥ weierstrassNullDeriv (f t) (g t) (h t) =
          weierstrassNullDeriv (fhat t) (ghat t) (hhat t) := by
        have hcong : αhat =ᶠ[𝓝 t] fun s ↦ spinorActionMatrix B₁ B₂ *ᵥ α s + v :=
          Filter.Eventually.mono (hI_open.mem_nhds ht) haff
        have hderiv : deriv αhat t = spinorActionMatrix B₁ B₂ *ᵥ deriv α t := by
          rw [hcong.deriv_eq,
            deriv_mulVec_add_const _ v (hα.differentiableAt (hI_open.mem_nhds ht))]
        rw [← hrep t ht, ← hderiv, hrephat t ht]
      have hres := weierstrass_mobius_of_spinorActionMatrix (hfhat t ht) hd_eq
      exact ⟨hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
  · rintro ⟨a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, hdet, hmob⟩
    let B₁ := mobiusLeftMat a₁ b₁ c₁ d₁
    let B₂ := mobiusRightMat a₂ b₂ c₂ d₂
    let A := spinorActionMatrix B₁ B₂
    have hdetProd : B₁.det * B₂.det = 1 := by
      simp only [B₁, B₂, det_mobiusLeftMat, det_mobiusRightMat]
      rcases hdet with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> norm_num
    have hderiv : ∀ t ∈ I, deriv αhat t = A *ᵥ deriv α t := by
      intro t ht
      rcases hmob t ht with ⟨hf_eq, hg_eq, hh_eq⟩
      have hden := mobius_denom_ne_zero_of_eq (hfhat t ht) hf_eq
      rw [hrephat t ht, hrep t ht, hf_eq, hg_eq, hh_eq]
      exact (spinorActionMatrix_mulVec_weierstrassNullDeriv
        a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ (f t) (g t) (h t) hden.1 hden.2).symm
    obtain ⟨v, hv⟩ := exists_affine_motion_of_deriv_eq hI_open hI_conn hα hαhat hderiv
    exact ⟨A, v, isSO22_spinorActionMatrix hdetProd, hv⟩

end Theorem52

/-! ### 4. Nondegeneracy, Natural Parameter, Remark 5.2, and Example 5.1 -/

section NaturalParameterAndEnneper

/-- Second-derivative formula for a curve in Weierstrass representation. -/
theorem second_deriv_weierstrassNullDeriv {α : ℝ → Fin 4 → ℝ} {f g h : ℝ → ℝ} {t : ℝ}
    (hrep : ∀ᶠ s in 𝓝 t, deriv α s = weierstrassNullDeriv (f s) (g s) (h s))
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hh : DifferentiableAt ℝ h t) :
    deriv (deriv α) t =
      deriv f t • weierstrassDirVec (g t) (h t) +
        f t • weierstrassDirVecDeriv (g t) (h t) (deriv g t) (deriv h t) := by
  have hrep' : deriv α =ᶠ[𝓝 t] fun s ↦ weierstrassNullDeriv (f s) (g s) (h s) := hrep
  rw [hrep'.deriv_eq]
  exact (hasDerivAt_weierstrassNullDeriv hf.hasDerivAt hg.hasDerivAt hh.hasDerivAt).deriv

/-- Quadratic norm of the second derivative: `⟨α'', α''⟩ = 4 f² g' h'`. -/
theorem r42Quad_second_deriv_weierstrassNullDeriv {α : ℝ → Fin 4 → ℝ} {f g h : ℝ → ℝ} {t : ℝ}
    (hrep : ∀ᶠ s in 𝓝 t, deriv α s = weierstrassNullDeriv (f s) (g s) (h s))
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hh : DifferentiableAt ℝ h t) :
    r42Quad (deriv (deriv α) t) = 4 * f t ^ 2 * deriv g t * deriv h t := by
  rw [second_deriv_weierstrassNullDeriv hrep hf hg hh, r42Quad_add, r42Quad_smul,
    r42Quad_weierstrassDirVec, r42Inner_smul_left, r42Inner_smul_right,
    r42Inner_weierstrassDirVec_deriv, r42Quad_smul, r42Quad_weierstrassDirVecDeriv]
  ring

/-- Pointwise nondegeneracy criterion: `⟨α'', α''⟩ ≠ 0 ↔ g' h' ≠ 0` when `f ≠ 0`. -/
theorem r42Quad_second_deriv_ne_zero_iff {α : ℝ → Fin 4 → ℝ} {f g h : ℝ → ℝ} {t : ℝ}
    (hrep : ∀ᶠ s in 𝓝 t, deriv α s = weierstrassNullDeriv (f s) (g s) (h s))
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) (hh : DifferentiableAt ℝ h t)
    (hf_ne : f t ≠ 0) :
    r42Quad (deriv (deriv α) t) ≠ 0 ↔ deriv g t * deriv h t ≠ 0 := by
  rw [r42Quad_second_deriv_weierstrassNullDeriv hrep hf hg hh]
  have hfac : 4 * f t ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hf_ne)
  rw [show 4 * f t ^ 2 * deriv g t * deriv h t = (4 * f t ^ 2) * (deriv g t * deriv h t) by ring]
  exact mul_ne_zero_iff.trans (and_iff_right hfac)

/-- Interval nondegeneracy criterion: on an open set `I`, a Weierstrass null curve with `f ≠ 0` is
non-degenerate (`⟨α'', α''⟩ ≠ 0` everywhere on `I`) if and only if `g' h' ≠ 0` everywhere on `I`.
-/
theorem nondegenerate_weierstrass_iff_on {I : Set ℝ} (hI : IsOpen I) {α : ℝ → Fin 4 → ℝ}
    {f g h : ℝ → ℝ} (hrep : ∀ t ∈ I, deriv α t = weierstrassNullDeriv (f t) (g t) (h t))
    (hf : DifferentiableOn ℝ f I) (hg : DifferentiableOn ℝ g I) (hh : DifferentiableOn ℝ h I)
    (hf_ne : ∀ t ∈ I, f t ≠ 0) :
    (∀ t ∈ I, r42Quad (deriv (deriv α) t) ≠ 0) ↔ (∀ t ∈ I, deriv g t * deriv h t ≠ 0) := by
  refine ⟨fun hnd t ht ↦ ?_, fun hgh' t ht ↦ ?_⟩
  · exact (r42Quad_second_deriv_ne_zero_iff (Filter.Eventually.mono (hI.mem_nhds ht) hrep)
      (hf.differentiableAt (hI.mem_nhds ht)) (hg.differentiableAt (hI.mem_nhds ht))
      (hh.differentiableAt (hI.mem_nhds ht)) (hf_ne t ht)).mp (hnd t ht)
  · exact (r42Quad_second_deriv_ne_zero_iff (Filter.Eventually.mono (hI.mem_nhds ht) hrep)
      (hf.differentiableAt (hI.mem_nhds ht)) (hg.differentiableAt (hI.mem_nhds ht))
      (hh.differentiableAt (hI.mem_nhds ht)) (hf_ne t ht)).mpr (hgh' t ht)

/-- Canonical factor `f = ω₀ / (2 √|g' h'|)` in natural-parameter Weierstrass representation. -/
noncomputable def weierstrassNatF (ω₀ g' h' : ℝ) : ℝ := ω₀ / (2 * Real.sqrt |g' * h'|)

theorem weierstrassNatF_def (ω₀ g' h' : ℝ) :
    weierstrassNatF ω₀ g' h' = ω₀ / (2 * Real.sqrt |g' * h'|) := rfl

/-- Canonical Weierstrass tangent vector of a null curve parametrized by a natural parameter. -/
noncomputable def weierstrassNatNullDeriv (ω₀ : ℝ) (g h : ℝ → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  weierstrassNullDeriv (weierstrassNatF ω₀ (deriv g t) (deriv h t)) (g t) (h t)

theorem weierstrassNatNullDeriv_def (ω₀ : ℝ) (g h : ℝ → ℝ) (t : ℝ) :
    weierstrassNatNullDeriv ω₀ g h t =
      weierstrassNullDeriv (weierstrassNatF ω₀ (deriv g t) (deriv h t)) (g t) (h t) := rfl

theorem weierstrassNatNullDeriv_sub_zero_one (ω₀ : ℝ) (g h : ℝ → ℝ) (t : ℝ) :
    weierstrassNatNullDeriv ω₀ g h t 0 - weierstrassNatNullDeriv ω₀ g h t 1 =
      2 * weierstrassNatF ω₀ (deriv g t) (deriv h t) :=
  weierstrassNullDeriv_sub_zero_one _ (g t) (h t)

private lemma const_sign_of_continuousOn_ne_zero {I : Set ℝ} (hI : IsPreconnected I)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ I) (hne : ∀ t ∈ I, φ t ≠ 0) :
    (∀ t ∈ I, 0 < φ t) ∨ (∀ t ∈ I, φ t < 0) := by
  by_contra h
  push Not at h
  obtain ⟨⟨t₁, ht₁, hle⟩, ⟨t₂, ht₂, hge⟩⟩ := h
  have hlt1 : φ t₁ < 0 := lt_of_le_of_ne hle (hne t₁ ht₁)
  have hlt2 : 0 < φ t₂ := lt_of_le_of_ne hge (hne t₂ ht₂).symm
  obtain ⟨t, ht, hzero⟩ := hI.intermediate_value ht₁ ht₂ hcont ⟨hlt1.le, hlt2.le⟩
  exact hne t ht hzero

/-- Smoothness (`C^∞`) of `t ↦ weierstrassNatF ω₀ (deriv g t) (deriv h t)` on an open preconnected
interval `I` where `g' h' ≠ 0`. -/
theorem contDiffOn_weierstrassNatF {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {g h : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g I)
    (hh : ContDiffOn ℝ ∞ h I) (hgh' : ∀ t ∈ I, deriv g t * deriv h t ≠ 0) (ω₀ : ℝ) :
    ContDiffOn ℝ ∞ (fun t ↦ weierstrassNatF ω₀ (deriv g t) (deriv h t)) I := by
  have hprod : ContDiffOn ℝ ∞ (fun t ↦ deriv g t * deriv h t) I :=
    (hg.deriv_of_isOpen hI_open (le_refl ∞)).mul (hh.deriv_of_isOpen hI_open (le_refl ∞))
  have habs : ContDiffOn ℝ ∞ (fun t ↦ |deriv g t * deriv h t|) I := by
    rcases const_sign_of_continuousOn_ne_zero hI_conn hprod.continuousOn hgh' with hpos | hneg
    · exact hprod.congr fun t ht ↦ abs_of_pos (hpos t ht)
    · exact hprod.neg.congr fun t ht ↦ abs_of_neg (hneg t ht)
  have hsqrt : ContDiffOn ℝ ∞ (fun t ↦ Real.sqrt |deriv g t * deriv h t|) I :=
    habs.sqrt fun t ht ↦ abs_ne_zero.mpr (hgh' t ht)
  have hden : ∀ t ∈ I, 2 * Real.sqrt |deriv g t * deriv h t| ≠ 0 := fun t ht ↦
    mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hgh' t ht)))
  exact contDiffOn_const.div (contDiffOn_const.mul hsqrt) hden

theorem weierstrassNatF_ne_zero {ω₀ g' h' : ℝ} (hω : ω₀ = 1 ∨ ω₀ = -1) (hgh' : g' * h' ≠ 0) :
    weierstrassNatF ω₀ g' h' ≠ 0 := by
  rw [weierstrassNatF_def]
  have hω_ne : ω₀ ≠ 0 := by rcases hω with rfl | rfl <;> norm_num
  have hden : 2 * Real.sqrt |g' * h'| ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hgh'))
  exact div_ne_zero hω_ne hden

/-- Exact value of `4 * (weierstrassNatF ω₀ g' h') ^ 2 * g' * h'` when `ω₀ = ±1` and
`g' h' ≠ 0`. -/
theorem four_mul_weierstrassNatF_sq {ω₀ g' h' : ℝ} (hω : ω₀ = 1 ∨ ω₀ = -1) (hgh' : g' * h' ≠ 0) :
    4 * weierstrassNatF ω₀ g' h' ^ 2 * g' * h' = if 0 < g' * h' then 1 else -1 := by
  rw [weierstrassNatF_def]
  have hωsq : ω₀ ^ 2 = 1 := by rcases hω with rfl | rfl <;> norm_num
  have hsq : Real.sqrt |g' * h'| ^ 2 = |g' * h'| := Real.sq_sqrt (abs_nonneg _)
  have habs_ne : |g' * h'| ≠ 0 := abs_ne_zero.mpr hgh'
  have hcalc : 4 * (ω₀ / (2 * Real.sqrt |g' * h'|)) ^ 2 * g' * h' = (g' * h') / |g' * h'| := by
    rw [div_pow, mul_pow, hωsq, hsq]
    field_simp [habs_ne]
    ring
  rw [hcalc]
  split_ifs with hpos
  · rw [abs_of_pos hpos, div_self hgh']
  · have hneg : g' * h' < 0 := lt_of_le_of_ne (not_lt.mp hpos) hgh'
    rw [abs_of_neg hneg, div_neg, div_self hgh']

/-- Forward natural-parameter Weierstrass representation and uniqueness: a smooth null curve `α`
on a nonempty open interval `I` satisfying `(deriv α t) 0 - (deriv α t) 1 ≠ 0` and parametrized
by a natural parameter (`⟨α'', α''⟩ = ±1`) admits a unique natural Weierstrass representation
`(g, h, ω₀)` with `g, h` smooth (`C^∞`), `g' h' ≠ 0` on `I`, and `ω₀ = ±1`. -/
theorem existsUnique_natParam_weierstrass_of_nullCurve {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty) {α : ℝ → Fin 4 → ℝ}
    (hα : ContDiffOn ℝ ∞ α I) (hnull : ∀ t ∈ I, r42Quad (deriv α t) = 0)
    (hξ : ∀ t ∈ I, deriv α t 0 - deriv α t 1 ≠ 0)
    (hnat : ∀ t ∈ I, r42Quad (deriv (deriv α) t) = 1 ∨ r42Quad (deriv (deriv α) t) = -1) :
    let g : ℝ → ℝ := fun t ↦ weierstrassG (deriv α t)
    let h : ℝ → ℝ := fun t ↦ weierstrassH (deriv α t)
    ContDiffOn ℝ ∞ g I ∧ ContDiffOn ℝ ∞ h I ∧
      (∀ t ∈ I, deriv g t * deriv h t ≠ 0) ∧
      (∃ ω₀ : ℝ, (ω₀ = 1 ∨ ω₀ = -1) ∧
        ∀ t ∈ I, deriv α t = weierstrassNatNullDeriv ω₀ g h t) ∧
      (∀ g₁ h₁ : ℝ → ℝ, ∀ ω₁ : ℝ, (ω₁ = 1 ∨ ω₁ = -1) →
        (∀ t ∈ I, deriv α t = weierstrassNatNullDeriv ω₁ g₁ h₁ t) →
        (∀ t ∈ I, g₁ t = g t ∧ h₁ t = h t) ∧
          (∀ ω₀ : ℝ, (ω₀ = 1 ∨ ω₀ = -1) →
            (∀ t ∈ I, deriv α t = weierstrassNatNullDeriv ω₀ g h t) → ω₁ = ω₀)) := by
  obtain ⟨hf_cont, hg_cont, hh_cont, hf_ne, hrep, huniq⟩ :=
    existsUnique_weierstrass_of_nullCurve hI_open hα hnull hξ
  let f : ℝ → ℝ := fun t ↦ weierstrassF (deriv α t)
  let g : ℝ → ℝ := fun t ↦ weierstrassG (deriv α t)
  let h : ℝ → ℝ := fun t ↦ weierstrassH (deriv α t)
  have hf_diff : DifferentiableOn ℝ f I := hf_cont.differentiableOn (by simp)
  have hg_diff : DifferentiableOn ℝ g I := hg_cont.differentiableOn (by simp)
  have hh_diff : DifferentiableOn ℝ h I := hh_cont.differentiableOn (by simp)
  have hgh' : ∀ t ∈ I, deriv g t * deriv h t ≠ 0 := by
    refine (nondegenerate_weierstrass_iff_on hI_open hrep hf_diff hg_diff hh_diff hf_ne).mp ?_
    intro t ht
    rcases hnat t ht with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hfsq : ∀ t ∈ I, 4 * f t ^ 2 * |deriv g t * deriv h t| = 1 := by
    intro t ht
    have hq := r42Quad_second_deriv_weierstrassNullDeriv
      (Filter.Eventually.mono (hI_open.mem_nhds ht) hrep)
      (hf_diff.differentiableAt (hI_open.mem_nhds ht))
      (hg_diff.differentiableAt (hI_open.mem_nhds ht))
      (hh_diff.differentiableAt (hI_open.mem_nhds ht))
    rcases hnat t ht with h1 | hm1
    · have hpos : 0 < deriv g t * deriv h t := by
        have hmul : 4 * f t ^ 2 * (deriv g t * deriv h t) = 1 := by
          linarith [hq, h1]
        have h4 : 0 < 4 * f t ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (hf_ne t ht))
        exact pos_of_mul_pos_right (hmul.symm ▸ one_pos) h4.le
      rw [abs_of_pos hpos]
      linarith [hq, h1]
    · have hneg : deriv g t * deriv h t < 0 := by
        have hmul : 4 * f t ^ 2 * (deriv g t * deriv h t) = -1 := by
          linarith [hq, hm1]
        have h4 : 0 < 4 * f t ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero (hf_ne t ht))
        by_contra hge
        push Not at hge
        have : 0 ≤ 4 * f t ^ 2 * (deriv g t * deriv h t) := mul_nonneg h4.le hge
        linarith
      rw [abs_of_neg hneg]
      linarith [hq, hm1]
  have hf_abs : ∀ t ∈ I, f t = 1 / (2 * Real.sqrt |deriv g t * deriv h t|) ∨
      f t = -1 / (2 * Real.sqrt |deriv g t * deriv h t|) := by
    intro t ht
    have hden_pos : 0 < 2 * Real.sqrt |deriv g t * deriv h t| :=
      mul_pos two_pos (Real.sqrt_pos.mpr (abs_pos.mpr (hgh' t ht)))
    have hsq_eq : (f t * (2 * Real.sqrt |deriv g t * deriv h t|)) ^ 2 = 1 := by
      calc (f t * (2 * Real.sqrt |deriv g t * deriv h t|)) ^ 2
          = 4 * f t ^ 2 * Real.sqrt |deriv g t * deriv h t| ^ 2 := by ring
        _ = 4 * f t ^ 2 * |deriv g t * deriv h t| := by rw [Real.sq_sqrt (abs_nonneg _)]
        _ = 1 := hfsq t ht
    rcases sq_eq_one_iff.mp hsq_eq with h1 | hm1
    · left; exact (eq_div_iff hden_pos.ne').mpr h1
    · right; exact (eq_div_iff hden_pos.ne').mpr hm1
  have hω_ex : ∃ ω₀ : ℝ, (ω₀ = 1 ∨ ω₀ = -1) ∧
      ∀ t ∈ I, deriv α t = weierstrassNatNullDeriv ω₀ g h t := by
    rcases const_sign_of_continuousOn_ne_zero hI_conn hf_cont.continuousOn hf_ne with hpos | hneg
    · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
      rw [weierstrassNatNullDeriv_def, weierstrassNatF_def]
      rcases hf_abs t ht with h1 | hm1
      · rw [← h1]; exact hrep t ht
      · exfalso
        have hden_pos : 0 < 2 * Real.sqrt |deriv g t * deriv h t| :=
          mul_pos two_pos (Real.sqrt_pos.mpr (abs_pos.mpr (hgh' t ht)))
        have hlt : f t < 0 := by
          rw [hm1]; exact div_neg_of_neg_of_pos (by norm_num) hden_pos
        exact (hpos t ht).not_gt hlt
    · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
      rw [weierstrassNatNullDeriv_def, weierstrassNatF_def]
      rcases hf_abs t ht with h1 | hm1
      · exfalso
        have hden_pos : 0 < 2 * Real.sqrt |deriv g t * deriv h t| :=
          mul_pos two_pos (Real.sqrt_pos.mpr (abs_pos.mpr (hgh' t ht)))
        have hgt : 0 < f t := by
          rw [h1]; exact div_pos one_pos hden_pos
        exact (hneg t ht).not_gt hgt
      · rw [← hm1]; exact hrep t ht
  refine ⟨hg_cont, hh_cont, hgh', hω_ex, ?_⟩
  intro g₁ h₁ ω₁ hω₁ hrep₁
  have hug : ∀ t ∈ I, g₁ t = g t ∧ h₁ t = h t := by
    intro t ht
    have h1 := huniq (fun s ↦ weierstrassNatF ω₁ (deriv g₁ s) (deriv h₁ s)) g₁ h₁ hrep₁ t ht
    exact ⟨h1.2.1, h1.2.2⟩
  refine ⟨hug, fun ω₀ hω hrepω ↦ ?_⟩
  obtain ⟨t₀, ht₀⟩ := hI_ne
  have hf₁ := (huniq (fun s ↦ weierstrassNatF ω₁ (deriv g₁ s) (deriv h₁ s)) g₁ h₁ hrep₁ t₀ ht₀).1
  have hfω := (huniq (fun s ↦ weierstrassNatF ω₀ (deriv g s) (deriv h s)) g h hrepω t₀ ht₀).1
  have hg₁_eq : g₁ =ᶠ[𝓝 t₀] g :=
    Filter.Eventually.mono (hI_open.mem_nhds ht₀) fun s hs ↦ (hug s hs).1
  have hh₁_eq : h₁ =ᶠ[𝓝 t₀] h :=
    Filter.Eventually.mono (hI_open.mem_nhds ht₀) fun s hs ↦ (hug s hs).2
  have hdg : deriv g₁ t₀ = deriv g t₀ := hg₁_eq.deriv_eq
  have hdh : deriv h₁ t₀ = deriv h t₀ := hh₁_eq.deriv_eq
  have heq : weierstrassNatF ω₁ (deriv g t₀) (deriv h t₀) =
      weierstrassNatF ω₀ (deriv g t₀) (deriv h t₀) := by
    calc weierstrassNatF ω₁ (deriv g t₀) (deriv h t₀)
        = weierstrassNatF ω₁ (deriv g₁ t₀) (deriv h₁ t₀) := by rw [hdg, hdh]
      _ = weierstrassF (deriv α t₀) := hf₁
      _ = weierstrassNatF ω₀ (deriv g t₀) (deriv h t₀) := hfω.symm
  rw [weierstrassNatF_def, weierstrassNatF_def] at heq
  have hden : 2 * Real.sqrt |deriv g t₀ * deriv h t₀| ≠ 0 :=
    mul_ne_zero two_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hgh' t₀ ht₀)))
  exact (div_left_inj₀ hden).mp heq

/-- Converse natural-parameter Weierstrass integration: any pair `(g, h)` of smooth (`C^∞`) real
functions on a nonempty open interval `I` satisfying `g' h' ≠ 0` and sign `ω₀ = ±1` integrates to
a smooth null curve `α` on `I` parametrized by a natural parameter (`⟨α'', α''⟩ = ±1`) whose
tangent obeys the natural-parameter Weierstrass formula. -/
theorem exists_natParam_nullCurve_of_weierstrass {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {g h : ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g I) (hh : ContDiffOn ℝ ∞ h I)
    (hgh' : ∀ t ∈ I, deriv g t * deriv h t ≠ 0) {ω₀ : ℝ} (hω : ω₀ = 1 ∨ ω₀ = -1) :
    ∃ α : ℝ → Fin 4 → ℝ, ContDiffOn ℝ ∞ α I ∧
      (∀ t ∈ I, r42Quad (deriv α t) = 0) ∧
      (∀ t ∈ I, deriv α t = weierstrassNatNullDeriv ω₀ g h t) ∧
      (∀ t ∈ I, deriv α t 0 - deriv α t 1 ≠ 0) ∧
      (∀ t ∈ I, r42Quad (deriv (deriv α) t) = if 0 < deriv g t * deriv h t then 1 else -1) ∧
      (∀ t ∈ I, r42Quad (deriv (deriv α) t) = 1 ∨ r42Quad (deriv (deriv α) t) = -1) := by
  let f : ℝ → ℝ := fun t ↦ weierstrassNatF ω₀ (deriv g t) (deriv h t)
  have hf : ContDiffOn ℝ ∞ f I := contDiffOn_weierstrassNatF hI_open hI_conn hg hh hgh' ω₀
  have hf_ne : ∀ t ∈ I, f t ≠ 0 := fun t ht ↦ weierstrassNatF_ne_zero hω (hgh' t ht)
  obtain ⟨α, hα, hnull, hrep, hξ⟩ :=
    exists_nullCurve_of_weierstrass hI_open hI_conn ht₀ hf hg hh hf_ne
  have hnat_if : ∀ t ∈ I,
      r42Quad (deriv (deriv α) t) = if 0 < deriv g t * deriv h t then 1 else -1 := by
    intro t ht
    have hq := r42Quad_second_deriv_weierstrassNullDeriv
      (Filter.Eventually.mono (hI_open.mem_nhds ht) hrep)
      (hf.differentiableOn (by simp) |>.differentiableAt (hI_open.mem_nhds ht))
      (hg.differentiableOn (by simp) |>.differentiableAt (hI_open.mem_nhds ht))
      (hh.differentiableOn (by simp) |>.differentiableAt (hI_open.mem_nhds ht))
    rw [hq, four_mul_weierstrassNatF_sq hω (hgh' t ht)]
  refine ⟨α, hα, hnull, hrep, hξ, hnat_if, fun t ht ↦ ?_⟩
  rw [hnat_if t ht]
  split_ifs <;> simp

/-- `-1 : Matrix (Fin 4) (Fin 4) ℝ` lies in `SO⁺(2,2,ℝ)`. -/
theorem isSO22Plus_neg_one : IsSO22Plus (-1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  refine ⟨isSO22_neg_one, ?_⟩
  rw [posBlockDet_def]
  norm_num

/-- Changing `ω₀` to `-ω₀` negates `weierstrassNatNullDeriv`. -/
theorem neg_weierstrassNatNullDeriv (ω₀ : ℝ) (g h : ℝ → ℝ) (t : ℝ) :
    weierstrassNatNullDeriv (-ω₀) g h t =
      (-1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ weierstrassNatNullDeriv ω₀ g h t := by
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  ext i
  fin_cases i <;> simp [weierstrassNatNullDeriv_def, weierstrassNatF_def, neg_div]

/-- For fixed `(g, h)`, choosing `-ω₀` instead of `ω₀` produces a curve related by the proper
orthochronous motion `-I ∈ SO⁺(2,2,ℝ)`. -/
theorem natParam_neg_omega_isSO22Plus_congruent {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conn : IsPreconnected I) {α₁ α₂ : ℝ → Fin 4 → ℝ} {g h : ℝ → ℝ} {ω₀ : ℝ}
    (hα₁ : DifferentiableOn ℝ α₁ I) (hα₂ : DifferentiableOn ℝ α₂ I)
    (h₁ : ∀ t ∈ I, deriv α₁ t = weierstrassNatNullDeriv ω₀ g h t)
    (h₂ : ∀ t ∈ I, deriv α₂ t = weierstrassNatNullDeriv (-ω₀) g h t) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ),
      IsSO22Plus A ∧ ∀ t ∈ I, α₂ t = A *ᵥ α₁ t + v := by
  refine ⟨-1, ?_⟩
  obtain ⟨v, hv⟩ := exists_affine_motion_of_deriv_eq hI_open hI_conn hα₁ hα₂ fun t ht ↦ by
    rw [h₂ t ht, h₁ t ht, neg_weierstrassNatNullDeriv]
  exact ⟨v, isSO22Plus_neg_one, hv⟩

/-- Derivative of the Enneper-type null curve `α_{k,l}` with `g(t) = k t`, `h(t) = l t`. -/
noncomputable def enneperNullCurveDeriv (ω₀ k l t : ℝ) : Fin 4 → ℝ :=
  (ω₀ / (2 * Real.sqrt |k * l|)) •
    ![k * l * t ^ 2 + 1, k * l * t ^ 2 - 1, (l - k) * t, (l + k) * t]

/-- Explicit Enneper-type null curve `α_{k,l}` integrating `enneperNullCurveDeriv` with
`α_{k,l}(0) = 0`. -/
noncomputable def enneperNullCurve (ω₀ k l t : ℝ) : Fin 4 → ℝ :=
  (ω₀ / (2 * Real.sqrt |k * l|)) •
    ![k * l * t ^ 3 / 3 + t, k * l * t ^ 3 / 3 - t, (l - k) * t ^ 2 / 2, (l + k) * t ^ 2 / 2]

theorem enneperNullCurveDeriv_def (ω₀ k l t : ℝ) :
    enneperNullCurveDeriv ω₀ k l t =
      (ω₀ / (2 * Real.sqrt |k * l|)) •
        ![k * l * t ^ 2 + 1, k * l * t ^ 2 - 1, (l - k) * t, (l + k) * t] := rfl

theorem enneperNullCurve_def (ω₀ k l t : ℝ) :
    enneperNullCurve ω₀ k l t =
      (ω₀ / (2 * Real.sqrt |k * l|)) •
        ![k * l * t ^ 3 / 3 + t, k * l * t ^ 3 / 3 - t,
          (l - k) * t ^ 2 / 2, (l + k) * t ^ 2 / 2] := rfl

@[simp] theorem enneperNullCurve_at_zero (ω₀ k l : ℝ) : enneperNullCurve ω₀ k l 0 = 0 := by
  ext i; fin_cases i <;> simp [enneperNullCurve_def]

theorem contDiff_enneperNullCurve (ω₀ k l : ℝ) : ContDiff ℝ ∞ (enneperNullCurve ω₀ k l) := by
  rw [contDiff_pi]
  intro i
  match i with
  | 0 =>
    exact contDiff_const.mul
      (((contDiff_const.mul (contDiff_id.pow 3)).div_const 3).add contDiff_id)
  | 1 =>
    exact contDiff_const.mul
      (((contDiff_const.mul (contDiff_id.pow 3)).div_const 3).sub contDiff_id)
  | 2 => exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2)
  | 3 => exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).div_const 2)

theorem hasDerivAt_enneperNullCurve (ω₀ k l t : ℝ) :
    HasDerivAt (enneperNullCurve ω₀ k l) (enneperNullCurveDeriv ω₀ k l t) t := by
  have hpoly : HasDerivAt
      (fun s ↦ ![k * l * s ^ 3 / 3 + s, k * l * s ^ 3 / 3 - s,
        (l - k) * s ^ 2 / 2, (l + k) * s ^ 2 / 2])
      ![k * l * t ^ 2 + 1, k * l * t ^ 2 - 1, (l - k) * t, (l + k) * t] t := by
    rw [hasDerivAt_pi]
    intro i
    match i with
    | 0 =>
      have h := (((hasDerivAt_pow 3 t).const_mul (k * l)).div_const 3).add (hasDerivAt_id t)
      change HasDerivAt (fun s ↦ k * l * s ^ 3 / 3 + s) (k * l * t ^ 2 + 1) t
      exact h.congr_deriv (by ring)
    | 1 =>
      have h := (((hasDerivAt_pow 3 t).const_mul (k * l)).div_const 3).sub (hasDerivAt_id t)
      change HasDerivAt (fun s ↦ k * l * s ^ 3 / 3 - s) (k * l * t ^ 2 - 1) t
      exact h.congr_deriv (by ring)
    | 2 =>
      have h := ((hasDerivAt_pow 2 t).const_mul (l - k)).div_const 2
      change HasDerivAt (fun s ↦ (l - k) * s ^ 2 / 2) ((l - k) * t) t
      exact h.congr_deriv (by ring)
    | 3 =>
      have h := ((hasDerivAt_pow 2 t).const_mul (l + k)).div_const 2
      change HasDerivAt (fun s ↦ (l + k) * s ^ 2 / 2) ((l + k) * t) t
      exact h.congr_deriv (by ring)
  exact hpoly.const_smul (ω₀ / (2 * Real.sqrt |k * l|))

@[simp] theorem deriv_enneperNullCurve (ω₀ k l t : ℝ) :
    deriv (enneperNullCurve ω₀ k l) t = enneperNullCurveDeriv ω₀ k l t :=
  (hasDerivAt_enneperNullCurve ω₀ k l t).deriv

/-- Identification of `enneperNullCurveDeriv ω₀ k l t` with `weierstrassNatNullDeriv` for
`g(s) = k s`, `h(s) = l s`. -/
theorem enneperNullCurveDeriv_eq_weierstrassNatNullDeriv (ω₀ k l t : ℝ) :
    enneperNullCurveDeriv ω₀ k l t =
      weierstrassNatNullDeriv ω₀ (fun s ↦ k * s) (fun s ↦ l * s) t := by
  have hdg : deriv (fun s ↦ k * s) t = k := by simp
  have hdh : deriv (fun s ↦ l * s) t = l := by simp
  rw [weierstrassNatNullDeriv_def, weierstrassNatF_def, hdg, hdh, enneperNullCurveDeriv_def,
    weierstrassNullDeriv_def, weierstrassDirVec_def]
  ext i
  match i with
  | 0 => dsimp; ring
  | 1 => dsimp; ring
  | 2 => dsimp; ring
  | 3 => dsimp; ring

/-- `enneperNullCurve ω₀ k l` is a null curve in $\mathbb{R}^4_2$. -/
theorem r42Quad_deriv_enneperNullCurve (ω₀ k l t : ℝ) :
    r42Quad (deriv (enneperNullCurve ω₀ k l) t) = 0 := by
  rw [deriv_enneperNullCurve, enneperNullCurveDeriv_eq_weierstrassNatNullDeriv,
    weierstrassNatNullDeriv_def, r42Quad_weierstrassNullDeriv]

/-- `enneperNullCurve ω₀ k l` is parametrized by a natural parameter when `ω₀ = ±1`, `k ≠ 0`,
`l ≠ 0`: `⟨α''_{k,l}, α''_{k,l}⟩ = 1` if `k l > 0` and `-1` if `k l < 0`. -/
theorem r42Quad_second_deriv_enneperNullCurve {ω₀ k l : ℝ} (hω : ω₀ = 1 ∨ ω₀ = -1)
    (hk : k ≠ 0) (hl : l ≠ 0) (t : ℝ) :
    r42Quad (deriv (deriv (enneperNullCurve ω₀ k l)) t) = if 0 < k * l then 1 else -1 := by
  have hrep : ∀ s : ℝ, deriv (enneperNullCurve ω₀ k l) s =
      weierstrassNullDeriv (weierstrassNatF ω₀ k l) (k * s) (l * s) := by
    intro s
    rw [deriv_enneperNullCurve, enneperNullCurveDeriv_eq_weierstrassNatNullDeriv,
      weierstrassNatNullDeriv_def]
    have hdg : deriv (fun r ↦ k * r) s = k := by simp
    have hdh : deriv (fun r ↦ l * r) s = l := by simp
    rw [hdg, hdh]
  have hdg : deriv (fun r ↦ k * r) t = k := by simp
  have hdh : deriv (fun r ↦ l * r) t = l := by simp
  have hq := r42Quad_second_deriv_weierstrassNullDeriv (t := t)
    (Filter.Eventually.of_forall hrep) (differentiableAt_const _)
    ((differentiableAt_id).const_mul k) ((differentiableAt_id).const_mul l)
  rw [hq, hdg, hdh, four_mul_weierstrassNatF_sq hω (mul_ne_zero hk hl)]

private lemma enneper_linear_mobius_of_params {k l : ℝ} (l₀ a₁ d₁ a₂ d₂ : ℝ)
    (hl₀ : l₀ = 1 ∨ l₀ = -1) (hk : k ≠ 0) (hl : l ≠ 0)
    (hdet : (a₁ * d₁ = 1 ∧ a₂ * d₂ = 1) ∨ (a₁ * d₁ = -1 ∧ a₂ * d₂ = -1))
    (hk_eq : a₁ / d₁ = k) (hl_eq : a₂ * l₀ / d₂ = l)
    (hd_eq : d₁ * d₂ = (Real.sqrt |k * l|)⁻¹) :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, IsSO22 A ∧
      ∀ t : ℝ, enneperNullCurve 1 k l t = A *ᵥ enneperNullCurve 1 1 l₀ t := by
  have hα1 : DifferentiableOn ℝ (enneperNullCurve 1 1 l₀) Set.univ :=
    (contDiff_enneperNullCurve 1 1 l₀).differentiable (by simp) |>.differentiableOn
  have hαkl : DifferentiableOn ℝ (enneperNullCurve 1 k l) Set.univ :=
    (contDiff_enneperNullCurve 1 k l).differentiable (by simp) |>.differentiableOn
  have hfhat : ∀ t ∈ (Set.univ : Set ℝ), weierstrassNatF 1 k l ≠ 0 := fun _ _ ↦
    weierstrassNatF_ne_zero (Or.inl rfl) (mul_ne_zero hk hl)
  have hrep1 : ∀ t ∈ (Set.univ : Set ℝ), deriv (enneperNullCurve 1 1 l₀) t =
      weierstrassNullDeriv (weierstrassNatF 1 1 l₀) (1 * t) (l₀ * t) := by
    intro t _
    rw [deriv_enneperNullCurve, enneperNullCurveDeriv_eq_weierstrassNatNullDeriv,
      weierstrassNatNullDeriv_def]
    have hd1 : deriv (fun s : ℝ ↦ 1 * s) t = 1 := by simp
    have hdl0 : deriv (fun s : ℝ ↦ l₀ * s) t = l₀ := by simp
    rw [hd1, hdl0]
  have hrepkl : ∀ t ∈ (Set.univ : Set ℝ), deriv (enneperNullCurve 1 k l) t =
      weierstrassNullDeriv (weierstrassNatF 1 k l) (k * t) (l * t) := by
    intro t _
    rw [deriv_enneperNullCurve, enneperNullCurveDeriv_eq_weierstrassNatNullDeriv,
      weierstrassNatNullDeriv_def]
    have hdk : deriv (fun s ↦ k * s) t = k := by simp
    have hdl : deriv (fun s ↦ l * s) t = l := by simp
    rw [hdk, hdl]
  have hmob : ∃ a₁' b₁ c₁ d₁' a₂' b₂ c₂ d₂' : ℝ,
      ((a₁' * d₁' - b₁ * c₁ = 1 ∧ a₂' * d₂' - b₂ * c₂ = 1) ∨
        (a₁' * d₁' - b₁ * c₁ = -1 ∧ a₂' * d₂' - b₂ * c₂ = -1)) ∧
      ∀ t ∈ (Set.univ : Set ℝ),
        weierstrassNatF 1 k l =
            weierstrassNatF 1 1 l₀ * (c₁ * (1 * t) + d₁') * (c₂ * (l₀ * t) + d₂') ∧
          k * t = mobius a₁' b₁ c₁ d₁' (1 * t) ∧
          l * t = mobius a₂' b₂ c₂ d₂' (l₀ * t) := by
    refine ⟨a₁, 0, 0, d₁, a₂, 0, 0, d₂, ?_, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
    · simpa only [mul_zero, sub_zero] using hdet
    · rw [weierstrassNatF_def, weierstrassNatF_def]
      have habs : |(1 : ℝ) * l₀| = 1 := by rcases hl₀ with rfl | rfl <;> norm_num
      rw [habs, Real.sqrt_one, mul_one, zero_mul, zero_add, zero_mul, zero_add, one_div,
        mul_inv, ← hd_eq]
      ring
    · rw [mobius_def, ← hk_eq, zero_mul, zero_add, add_zero, one_mul]; ring
    · rw [mobius_def, ← hl_eq, zero_mul, zero_add, add_zero]; ring
  obtain ⟨A, v, hA, hv⟩ :=
    (isSO22_iff_mobius_weierstrass isOpen_univ isPreconnected_univ hα1 hαkl
      hfhat hrep1 hrepkl).mpr hmob
  have hv0 : v = 0 := by
    have h0 := hv 0 (Set.mem_univ 0)
    rw [enneperNullCurve_at_zero, enneperNullCurve_at_zero, Matrix.mulVec_zero, zero_add] at h0
    exact h0.symm
  exact ⟨A, hA, fun t ↦ by simpa [hv0] using hv t (Set.mem_univ t)⟩

private lemma enneper_neg_omega (k l t : ℝ) :
    enneperNullCurve (-1) k l t =
      (-1 : Matrix (Fin 4) (Fin 4) ℝ) *ᵥ enneperNullCurve 1 k l t := by
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]
  ext i
  simp only [enneperNullCurve_def, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_div]
  ring

/-- For any `k ≠ 0`, `l ≠ 0`, and `ω₀ = ±1`, the Enneper-type null curve `enneperNullCurve ω₀ k l`
is congruent via `SO(2,2,ℝ)` to `enneperNullCurve 1 1 1` when `0 < k * l` and to
`enneperNullCurve 1 1 (-1)` when `k * l < 0`. -/
theorem enneperNullCurve_isSO22_congruent {ω₀ k l : ℝ} (hω : ω₀ = 1 ∨ ω₀ = -1)
    (hk : k ≠ 0) (hl : l ≠ 0) :
    (0 < k * l → ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      IsSO22 A ∧ ∀ t : ℝ, enneperNullCurve ω₀ k l t = A *ᵥ enneperNullCurve 1 1 1 t) ∧
    (k * l < 0 → ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      IsSO22 A ∧ ∀ t : ℝ, enneperNullCurve ω₀ k l t = A *ᵥ enneperNullCurve 1 1 (-1) t) := by
  have hwrap : ∀ {l₀ : ℝ},
      (∃ A : Matrix (Fin 4) (Fin 4) ℝ,
        IsSO22 A ∧ ∀ t : ℝ, enneperNullCurve 1 k l t = A *ᵥ enneperNullCurve 1 1 l₀ t) →
      (∃ A : Matrix (Fin 4) (Fin 4) ℝ,
        IsSO22 A ∧ ∀ t : ℝ, enneperNullCurve ω₀ k l t = A *ᵥ enneperNullCurve 1 1 l₀ t) := by
    rintro l₀ ⟨A, hA, hcurve⟩
    rcases hω with rfl | rfl
    · exact ⟨A, hA, hcurve⟩
    · refine ⟨(-1) * A, isSO22_neg_one.mul hA, fun t ↦ ?_⟩
      rw [enneper_neg_omega, hcurve t, Matrix.mulVec_mulVec]
  constructor
  · intro hpos
    apply hwrap
    rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
    · have hl_neg : l < 0 := by
        rcases lt_or_gt_of_ne hl with hl_neg | hl_pos
        · exact hl_neg
        · exact False.elim (lt_asymm hpos (mul_neg_of_neg_of_pos hk_neg hl_pos))
      let s₁ := Real.sqrt (-k)
      let s₂ := Real.sqrt (-l)
      have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr (neg_pos.mpr hk_neg)
      have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr (neg_pos.mpr hl_neg)
      refine enneper_linear_mobius_of_params 1 (-s₁) s₁⁻¹ (-s₂) s₂⁻¹ (Or.inl rfl) hk hl
        (Or.inr ⟨by rw [neg_mul, mul_inv_cancel₀ hs1_pos.ne'],
          by rw [neg_mul, mul_inv_cancel₀ hs2_pos.ne']⟩) ?_ ?_ ?_
      · rw [div_inv_eq_mul, neg_mul, ← sq, Real.sq_sqrt (neg_pos.mpr hk_neg).le, neg_neg]
      · rw [mul_one, div_inv_eq_mul, neg_mul, ← sq, Real.sq_sqrt (neg_pos.mpr hl_neg).le, neg_neg]
      · have habs : |k * l| = (-k) * (-l) := by rw [abs_of_pos hpos]; ring
        rw [habs, Real.sqrt_mul (neg_pos.mpr hk_neg).le (-l), mul_inv]
    · have hl_pos : 0 < l := by
        rcases lt_or_gt_of_ne hl with hl_neg | hl_pos
        · exact False.elim (lt_asymm hpos (mul_neg_of_pos_of_neg hk_pos hl_neg))
        · exact hl_pos
      let s₁ := Real.sqrt k
      let s₂ := Real.sqrt l
      have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr hk_pos
      have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr hl_pos
      refine enneper_linear_mobius_of_params 1 s₁ s₁⁻¹ s₂ s₂⁻¹ (Or.inl rfl) hk hl
        (Or.inl ⟨mul_inv_cancel₀ hs1_pos.ne', mul_inv_cancel₀ hs2_pos.ne'⟩) ?_ ?_ ?_
      · rw [div_inv_eq_mul, ← sq, Real.sq_sqrt hk_pos.le]
      · rw [mul_one, div_inv_eq_mul, ← sq, Real.sq_sqrt hl_pos.le]
      · rw [abs_of_pos hpos, Real.sqrt_mul hk_pos.le l, mul_inv]
  · intro hneg
    apply hwrap
    rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
    · have hl_pos : 0 < l := by
        rcases lt_or_gt_of_ne hl with hl_neg | hl_pos
        · exact False.elim (lt_asymm hneg (mul_pos_of_neg_of_neg hk_neg hl_neg))
        · exact hl_pos
      let s₁ := Real.sqrt (-k)
      let s₂ := Real.sqrt l
      have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr (neg_pos.mpr hk_neg)
      have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr hl_pos
      refine enneper_linear_mobius_of_params (-1) (-s₁) s₁⁻¹ (-s₂) s₂⁻¹ (Or.inr rfl) hk hl
        (Or.inr ⟨by rw [neg_mul, mul_inv_cancel₀ hs1_pos.ne'],
          by rw [neg_mul, mul_inv_cancel₀ hs2_pos.ne']⟩) ?_ ?_ ?_
      · rw [div_inv_eq_mul, neg_mul, ← sq, Real.sq_sqrt (neg_pos.mpr hk_neg).le, neg_neg]
      · rw [neg_mul, mul_neg_one, neg_neg, div_inv_eq_mul, ← sq, Real.sq_sqrt hl_pos.le]
      · have habs : |k * l| = (-k) * l := by rw [abs_of_neg hneg]; ring
        rw [habs, Real.sqrt_mul (neg_pos.mpr hk_neg).le l, mul_inv]
    · have hl_neg : l < 0 := by
        rcases lt_or_gt_of_ne hl with hl_neg | hl_pos
        · exact hl_neg
        · exact False.elim (lt_asymm hneg (mul_pos hk_pos hl_pos))
      let s₁ := Real.sqrt k
      let s₂ := Real.sqrt (-l)
      have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr hk_pos
      have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr (neg_pos.mpr hl_neg)
      refine enneper_linear_mobius_of_params (-1) s₁ s₁⁻¹ s₂ s₂⁻¹ (Or.inr rfl) hk hl
        (Or.inl ⟨mul_inv_cancel₀ hs1_pos.ne', mul_inv_cancel₀ hs2_pos.ne'⟩) ?_ ?_ ?_
      · rw [div_inv_eq_mul, ← sq, Real.sq_sqrt hk_pos.le]
      · rw [mul_neg_one, div_inv_eq_mul, neg_mul, ← sq, Real.sq_sqrt (neg_pos.mpr hl_neg).le,
          neg_neg]
      · have habs : |k * l| = k * (-l) := by rw [abs_of_neg hneg]; ring
        rw [habs, Real.sqrt_mul hk_pos.le (-l), mul_inv]

end NaturalParameterAndEnneper

end Papers.arxiv_2108_00585

