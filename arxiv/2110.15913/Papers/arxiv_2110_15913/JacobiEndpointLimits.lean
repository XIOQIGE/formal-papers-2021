module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.AppendixBConnection
public import Papers.arxiv_2110_15913.JacobiCoeffs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Jacobi Endpoint Wronskian Limits and Direct Frobenius Boundary Behavior

This module formalizes under standard Lean axioms the Jacobi generalized endpoint boundary
functionals `\wti g(∓1)` and `{\wti g}'(∓1)`, their linearity and endpoint reflection identities,
and the direct endpoint Wronskian limits at `x = -1` and `x = +1` for the Jacobi Frobenius
solutions `y_{j,α,β,∓1}(z, ·)`.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`):
  - Section 6 (`(1114)`–`(1138)`): endpoint Wronskian functionals `jacobiWronskTildeNeg`,
    `jacobiWronskTildePrimeNeg`, `jacobiWronskTildePos`, `jacobiWronskTildePrimePos`.
  - Appendix C (`\lb{sC}`, lines 1668–1697, `(C.13)`): direct endpoint generalized boundary
    values of `jacobiY1Neg`, `jacobiY2ZeroNeg`, `jacobiY2Neg` at `x = -1` and of `jacobiY1Pos`,
    `jacobiY2ZeroPos`, `jacobiY2Pos` at `x = +1`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function Polynomial Set
open scoped ComplexConjugate ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Endpoint Wronskian Integrands, Functionals, and Reflection Symmetries -/
/-- Wronskian integrand `-W(u_{-1,α,β}(0), (y, p_{α,β} y'))(x)` whose `x ↓ -1` limit is
the left-endpoint generalized boundary value `\wti y(-1)`. -/
@[expose] def jacobiWronskIntegrandNeg (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) : ℂ :=
  -slWronskian (fun t ↦ (jacobiPrincipalNeg α β t : ℂ))
    (fun t ↦ (jacobiPrincipalNegQuasi α β t : ℂ)) y
    (fun t ↦ (jacobiP α β t : ℂ) * deriv y t) x
/-- Definitional unfolding of `jacobiWronskIntegrandNeg`. -/
theorem jacobiWronskIntegrandNeg_def (α β : ℝ) (y : ℝ → ℂ) :
    jacobiWronskIntegrandNeg α β y = fun x ↦ -slWronskian (fun t ↦ (jacobiPrincipalNeg α β t :
      ℂ)) (fun t ↦ (jacobiPrincipalNegQuasi α β t : ℂ)) y (fun t ↦ (jacobiP α β t : ℂ) * deriv
      y t) x := by rfl
/-- Pointwise evaluation of `jacobiWronskIntegrandNeg`. -/
@[simp, grind =]
theorem jacobiWronskIntegrandNeg_apply (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiWronskIntegrandNeg α β y x = (jacobiPrincipalNegQuasi α β x : ℂ) * y x -
      (jacobiPrincipalNeg α β x : ℂ) * ((jacobiP α β x : ℂ) * deriv y x) := by
  simp only [jacobiWronskIntegrandNeg, slWronskian_apply]; ring
/-- Wronskian integrand `W(û_{-1,α,β}(0), (y, p_{α,β} y'))(x)` whose `x ↓ -1` limit is
the left-endpoint generalized derivative `{\wti y}'(-1)`. -/
@[expose] def jacobiWronskPrimeIntegrandNeg (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) : ℂ :=
  slWronskian (fun t ↦ (jacobiNonprincipalNeg α β t : ℂ))
    (fun t ↦ (jacobiNonprincipalNegQuasi α β t : ℂ)) y
    (fun t ↦ (jacobiP α β t : ℂ) * deriv y t) x
/-- Definitional unfolding of `jacobiWronskPrimeIntegrandNeg`. -/
theorem jacobiWronskPrimeIntegrandNeg_def (α β : ℝ) (y : ℝ → ℂ) :
    jacobiWronskPrimeIntegrandNeg α β y = fun x ↦ slWronskian (fun t ↦ (jacobiNonprincipalNeg α
      β t : ℂ)) (fun t ↦ (jacobiNonprincipalNegQuasi α β t : ℂ)) y (fun t ↦ (jacobiP α β t : ℂ) *
      deriv y t) x := by rfl
/-- Pointwise evaluation of `jacobiWronskPrimeIntegrandNeg`. -/
@[simp, grind =]
theorem jacobiWronskPrimeIntegrandNeg_apply (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiWronskPrimeIntegrandNeg α β y x = (jacobiNonprincipalNeg α β x : ℂ) *
      ((jacobiP α β x : ℂ) * deriv y x) - (jacobiNonprincipalNegQuasi α β x : ℂ) * y x := by
  simp only [jacobiWronskPrimeIntegrandNeg, slWronskian_apply]
/-- Wronskian integrand `-W(u_{+1,α,β}(0), (y, p_{α,β} y'))(x)` whose `x ↑ 1` limit is
the right-endpoint generalized boundary value `\wti y(1)`. -/
@[expose] def jacobiWronskIntegrandPos (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) : ℂ :=
  -slWronskian (fun t ↦ (jacobiPrincipalPos α β t : ℂ))
    (fun t ↦ (jacobiPrincipalPosQuasi α β t : ℂ)) y
    (fun t ↦ (jacobiP α β t : ℂ) * deriv y t) x
/-- Definitional unfolding of `jacobiWronskIntegrandPos`. -/
theorem jacobiWronskIntegrandPos_def (α β : ℝ) (y : ℝ → ℂ) :
    jacobiWronskIntegrandPos α β y = fun x ↦ -slWronskian (fun t ↦ (jacobiPrincipalPos α β t :
      ℂ)) (fun t ↦ (jacobiPrincipalPosQuasi α β t : ℂ)) y (fun t ↦ (jacobiP α β t : ℂ) * deriv
      y t) x := by rfl
/-- Pointwise evaluation of `jacobiWronskIntegrandPos`. -/
@[simp, grind =]
theorem jacobiWronskIntegrandPos_apply (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiWronskIntegrandPos α β y x = (jacobiPrincipalPosQuasi α β x : ℂ) * y x -
      (jacobiPrincipalPos α β x : ℂ) * ((jacobiP α β x : ℂ) * deriv y x) := by
  simp only [jacobiWronskIntegrandPos, slWronskian_apply]; ring
/-- Wronskian integrand `W(û_{+1,α,β}(0), (y, p_{α,β} y'))(x)` whose `x ↑ 1` limit is
the right-endpoint generalized derivative `{\wti y}'(1)`. -/
@[expose] def jacobiWronskPrimeIntegrandPos (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) : ℂ :=
  slWronskian (fun t ↦ (jacobiNonprincipalPos α β t : ℂ))
    (fun t ↦ (jacobiNonprincipalPosQuasi α β t : ℂ)) y
    (fun t ↦ (jacobiP α β t : ℂ) * deriv y t) x
/-- Definitional unfolding of `jacobiWronskPrimeIntegrandPos`. -/
theorem jacobiWronskPrimeIntegrandPos_def (α β : ℝ) (y : ℝ → ℂ) :
    jacobiWronskPrimeIntegrandPos α β y = fun x ↦ slWronskian (fun t ↦ (jacobiNonprincipalPos α
      β t : ℂ)) (fun t ↦ (jacobiNonprincipalPosQuasi α β t : ℂ)) y (fun t ↦ (jacobiP α β t : ℂ) *
      deriv y t) x := by rfl
/-- Pointwise evaluation of `jacobiWronskPrimeIntegrandPos`. -/
@[simp, grind =]
theorem jacobiWronskPrimeIntegrandPos_apply (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiWronskPrimeIntegrandPos α β y x = (jacobiNonprincipalPos α β x : ℂ) *
      ((jacobiP α β x : ℂ) * deriv y x) - (jacobiNonprincipalPosQuasi α β x : ℂ) * y x := by
  simp only [jacobiWronskPrimeIntegrandPos, slWronskian_apply]
/-- Generalized boundary value `\wti y(-1)` at `x = -1`. -/
def jacobiWronskTildeNeg (α β : ℝ) (y : ℝ → ℂ) : ℂ :=
  limUnder (nhdsWithin (-1) (Set.Ioi (-1))) (jacobiWronskIntegrandNeg α β y)
/-- Definitional unfolding of `jacobiWronskTildeNeg`. -/
theorem jacobiWronskTildeNeg_def (α β : ℝ) (y : ℝ → ℂ) : jacobiWronskTildeNeg α β y =
    limUnder (nhdsWithin (-1) (Set.Ioi (-1))) (jacobiWronskIntegrandNeg α β y) := by rfl
/-- Generalized boundary derivative `{\wti y}'(-1)` at `x = -1`. -/
def jacobiWronskTildePrimeNeg (α β : ℝ) (y : ℝ → ℂ) : ℂ :=
  limUnder (nhdsWithin (-1) (Set.Ioi (-1))) (jacobiWronskPrimeIntegrandNeg α β y)
/-- Definitional unfolding of `jacobiWronskTildePrimeNeg`. -/
theorem jacobiWronskTildePrimeNeg_def (α β : ℝ) (y : ℝ → ℂ) : jacobiWronskTildePrimeNeg α β y =
    limUnder (nhdsWithin (-1) (Set.Ioi (-1))) (jacobiWronskPrimeIntegrandNeg α β y) := by rfl
/-- Generalized boundary value `\wti y(1)` at `x = +1`. -/
def jacobiWronskTildePos (α β : ℝ) (y : ℝ → ℂ) : ℂ :=
  limUnder (nhdsWithin 1 (Set.Iio 1)) (jacobiWronskIntegrandPos α β y)
/-- Definitional unfolding of `jacobiWronskTildePos`. -/
theorem jacobiWronskTildePos_def (α β : ℝ) (y : ℝ → ℂ) : jacobiWronskTildePos α β y =
    limUnder (nhdsWithin 1 (Set.Iio 1)) (jacobiWronskIntegrandPos α β y) := by rfl
/-- Generalized boundary derivative `{\wti y}'(1)` at `x = +1`. -/
def jacobiWronskTildePrimePos (α β : ℝ) (y : ℝ → ℂ) : ℂ :=
  limUnder (nhdsWithin 1 (Set.Iio 1)) (jacobiWronskPrimeIntegrandPos α β y)
/-- Definitional unfolding of `jacobiWronskTildePrimePos`. -/
theorem jacobiWronskTildePrimePos_def (α β : ℝ) (y : ℝ → ℂ) : jacobiWronskTildePrimePos α β y =
    limUnder (nhdsWithin 1 (Set.Iio 1)) (jacobiWronskPrimeIntegrandPos α β y) := by rfl
private lemma nhdsWithin_neg_one_Ioi_neBot : (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))).NeBot :=
  nhdsWithin_Ioi_neBot le_rfl
private lemma nhdsWithin_one_Iio_neBot : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot :=
  nhdsWithin_Iio_neBot le_rfl
/-- Uniqueness evaluation for `jacobiWronskTildeNeg`. -/
theorem jacobiWronskTildeNeg_eq_of_tendsto {α β : ℝ} {y : ℝ → ℂ} {L : ℂ} (hL : Tendsto
    (jacobiWronskIntegrandNeg α β y) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 L)) :
    jacobiWronskTildeNeg α β y = L :=
  have : (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))).NeBot := nhdsWithin_neg_one_Ioi_neBot
  hL.limUnder_eq
/-- Uniqueness evaluation for `jacobiWronskTildePrimeNeg`. -/
theorem jacobiWronskTildePrimeNeg_eq_of_tendsto {α β : ℝ} {y : ℝ → ℂ} {L : ℂ} (hL : Tendsto
    (jacobiWronskPrimeIntegrandNeg α β y) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 L)) :
    jacobiWronskTildePrimeNeg α β y = L :=
  have : (nhdsWithin (-1 : ℝ) (Set.Ioi (-1 : ℝ))).NeBot := nhdsWithin_neg_one_Ioi_neBot
  hL.limUnder_eq
/-- Uniqueness evaluation for `jacobiWronskTildePos`. -/
theorem jacobiWronskTildePos_eq_of_tendsto {α β : ℝ} {y : ℝ → ℂ} {L : ℂ} (hL : Tendsto
    (jacobiWronskIntegrandPos α β y) (nhdsWithin 1 (Set.Iio 1)) (𝓝 L)) :
    jacobiWronskTildePos α β y = L :=
  have : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot := nhdsWithin_one_Iio_neBot
  hL.limUnder_eq
/-- Uniqueness evaluation for `jacobiWronskTildePrimePos`. -/
theorem jacobiWronskTildePrimePos_eq_of_tendsto {α β : ℝ} {y : ℝ → ℂ} {L : ℂ} (hL : Tendsto
    (jacobiWronskPrimeIntegrandPos α β y) (nhdsWithin 1 (Set.Iio 1)) (𝓝 L)) :
    jacobiWronskTildePrimePos α β y = L :=
  have : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot := nhdsWithin_one_Iio_neBot
  hL.limUnder_eq
private lemma deriv_add_smul_Ioo (c₁ c₂ : ℂ) {y₁ y₂ : ℝ → ℂ} (hy₁ : DifferentiableOn ℝ y₁ (Set.Ioo
    (-1) 1)) (hy₂ : DifferentiableOn ℝ y₂ (Set.Ioo (-1) 1)) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    deriv (fun t ↦ c₁ * y₁ t + c₂ * y₂ t) x = c₁ * deriv y₁ x + c₂ * deriv y₂ x :=
  (((hy₁ x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.const_mul c₁ |>.add
    (((hy₂ x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt.const_mul c₂)).deriv
/-- Linearity of `jacobiWronskIntegrandNeg` on functions differentiable on `(-1, 1)`. -/
theorem jacobiWronskIntegrandNeg_add_smul (α β : ℝ) (c₁ c₂ : ℂ) {y₁ y₂ : ℝ → ℂ} (hy₁ :
    DifferentiableOn ℝ y₁ (Set.Ioo (-1) 1)) (hy₂ : DifferentiableOn ℝ y₂ (Set.Ioo (-1) 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) : jacobiWronskIntegrandNeg α β (fun t ↦ c₁ * y₁ t + c₂ * y₂ t) x =
    c₁ * jacobiWronskIntegrandNeg α β y₁ x + c₂ * jacobiWronskIntegrandNeg α β y₂ x := by
  simp only [jacobiWronskIntegrandNeg_apply, deriv_add_smul_Ioo c₁ c₂ hy₁ hy₂ hx]; ring
/-- Linearity of `jacobiWronskPrimeIntegrandNeg` on functions differentiable on `(-1, 1)`. -/
theorem jacobiWronskPrimeIntegrandNeg_add_smul (α β : ℝ) (c₁ c₂ : ℂ) {y₁ y₂ : ℝ → ℂ} (hy₁ :
    DifferentiableOn ℝ y₁ (Set.Ioo (-1) 1)) (hy₂ : DifferentiableOn ℝ y₂ (Set.Ioo (-1) 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) : jacobiWronskPrimeIntegrandNeg α β (fun t ↦ c₁ * y₁ t + c₂ * y₂ t)
    x = c₁ * jacobiWronskPrimeIntegrandNeg α β y₁ x + c₂ * jacobiWronskPrimeIntegrandNeg α β y₂ x
    := by simp only [jacobiWronskPrimeIntegrandNeg_apply, deriv_add_smul_Ioo c₁ c₂ hy₁ hy₂ hx]; ring
/-- Linearity of `jacobiWronskIntegrandPos` on functions differentiable on `(-1, 1)`. -/
theorem jacobiWronskIntegrandPos_add_smul (α β : ℝ) (c₁ c₂ : ℂ) {y₁ y₂ : ℝ → ℂ} (hy₁ :
    DifferentiableOn ℝ y₁ (Set.Ioo (-1) 1)) (hy₂ : DifferentiableOn ℝ y₂ (Set.Ioo (-1) 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) : jacobiWronskIntegrandPos α β (fun t ↦ c₁ * y₁ t + c₂ * y₂ t) x =
    c₁ * jacobiWronskIntegrandPos α β y₁ x + c₂ * jacobiWronskIntegrandPos α β y₂ x := by
  simp only [jacobiWronskIntegrandPos_apply, deriv_add_smul_Ioo c₁ c₂ hy₁ hy₂ hx]; ring
/-- Linearity of `jacobiWronskPrimeIntegrandPos` on functions differentiable on `(-1, 1)`. -/
theorem jacobiWronskPrimeIntegrandPos_add_smul (α β : ℝ) (c₁ c₂ : ℂ) {y₁ y₂ : ℝ → ℂ} (hy₁ :
    DifferentiableOn ℝ y₁ (Set.Ioo (-1) 1)) (hy₂ : DifferentiableOn ℝ y₂ (Set.Ioo (-1) 1)) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) : jacobiWronskPrimeIntegrandPos α β (fun t ↦ c₁ * y₁ t + c₂ * y₂ t)
    x = c₁ * jacobiWronskPrimeIntegrandPos α β y₁ x + c₂ * jacobiWronskPrimeIntegrandPos α β y₂ x
    := by simp only [jacobiWronskPrimeIntegrandPos_apply, deriv_add_smul_Ioo c₁ c₂ hy₁ hy₂ hx]; ring
/-- Reflection identity for `jacobiWronskIntegrandPos` in terms of `jacobiWronskIntegrandNeg`. -/
theorem jacobiWronskIntegrandPos_comp_neg (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiWronskIntegrandPos α β (fun t ↦ y (-t)) x =
      (if α < 0 then (1 : ℂ) else -1) * jacobiWronskIntegrandNeg β α y (-x) := by
  rw [jacobiWronskIntegrandPos_apply, jacobiWronskIntegrandNeg_apply, deriv_comp_neg,
    jacobiPrincipalPos_apply, jacobiPrincipalPosQuasi_apply, jacobiPrincipalNeg_apply,
    jacobiPrincipalNegQuasi_apply, jacobiP_neg]
  by_cases hα : α < 0
  · simp [hα]
  · simp only [hα, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one]; ring
/-- Reflection identity for `jacobiWronskPrimeIntegrandPos` via
`jacobiWronskPrimeIntegrandNeg`. -/
theorem jacobiWronskPrimeIntegrandPos_comp_neg (α β : ℝ) (y : ℝ → ℂ) (x : ℝ) :
    jacobiWronskPrimeIntegrandPos α β (fun t ↦ y (-t)) x =
      (if α < 0 then (-1 : ℂ) else 1) * jacobiWronskPrimeIntegrandNeg β α y (-x) := by
  rw [jacobiWronskPrimeIntegrandPos_apply, jacobiWronskPrimeIntegrandNeg_apply, deriv_comp_neg,
    jacobiNonprincipalPos_apply, jacobiNonprincipalPosQuasi_apply, jacobiNonprincipalNeg_apply,
    jacobiNonprincipalNegQuasi_apply, jacobiP_neg]
  by_cases hα : α < 0
  · simp only [hα, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero]; rw [jacobiP_neg]; ring
  · simp only [hα, ↓reduceIte, Complex.ofReal_neg]; rw [jacobiP_neg]; ring
private lemma tendsto_neg_Iio_one :
    Tendsto (fun x : ℝ ↦ -x) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin (-1) (Set.Ioi (-1))) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((tendsto_neg (1 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr (by linarith [mem_Iio.mp hx])
private lemma eventually_Ioo_nhdsWithin_neg_one :
    ∀ᶠ x : ℝ in nhdsWithin (-1) (Set.Ioi (-1)), x ∈ Set.Ioo (-1) 1 := by
  have h1 : Set.Iio (1 : ℝ) ∈ nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h1] with x hx1 hx2 using ⟨hx1, hx2⟩
/-- Reflection theorem for right-endpoint limits of `jacobiWronskIntegrandPos`. -/
theorem tendsto_jacobiWronskIntegrandPos_comp_neg {α β : ℝ} {y : ℝ → ℂ} {L : ℂ} (hL : Tendsto
    (jacobiWronskIntegrandNeg β α y) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 L)) : Tendsto
    (jacobiWronskIntegrandPos α β (fun t ↦ y (-t))) (nhdsWithin 1 (Set.Iio 1)) (𝓝 ((if α < 0 then
    (1 : ℂ) else -1) * L)) := by
  have hfn : jacobiWronskIntegrandPos α β (fun t ↦ y (-t)) = fun x ↦
      (if α < 0 then (1 : ℂ) else -1) * jacobiWronskIntegrandNeg β α y (-x) :=
    funext (jacobiWronskIntegrandPos_comp_neg α β y)
  rw [hfn]; exact tendsto_const_nhds.mul (hL.comp tendsto_neg_Iio_one)
/-- Reflection theorem for right-endpoint limits of `jacobiWronskPrimeIntegrandPos`. -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_comp_neg {α β : ℝ} {y : ℝ → ℂ} {L : ℂ} (hL : Tendsto
    (jacobiWronskPrimeIntegrandNeg β α y) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 L)) : Tendsto
    (jacobiWronskPrimeIntegrandPos α β (fun t ↦ y (-t))) (nhdsWithin 1 (Set.Iio 1)) (𝓝 ((if α < 0
    then (-1 : ℂ) else 1) * L)) := by
  have hfn : jacobiWronskPrimeIntegrandPos α β (fun t ↦ y (-t)) = fun x ↦
      (if α < 0 then (-1 : ℂ) else 1) * jacobiWronskPrimeIntegrandNeg β α y (-x) :=
    funext (jacobiWronskPrimeIntegrandPos_comp_neg α β y)
  rw [hfn]; exact tendsto_const_nhds.mul (hL.comp tendsto_neg_Iio_one)

/-! ### 2. Analytic and Asymptotic Helpers near `0` and `-1` -/
private lemma tendsto_rpow_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ t ^ q) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hc := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left
    (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ 𝓝 0)
  rwa [Real.zero_rpow hq.ne'] at hc
private lemma tendsto_one_add_nhdsWithin_neg_one :
    Tendsto (fun x : ℝ ↦ 1 + x) (nhdsWithin (-1) (Set.Ioi (-1))) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.add continuous_id).tendsto (-1)).mono_left nhdsWithin_le_nhds |>.trans_eq
      (by norm_num)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])
private lemma tendsto_half_one_add_nhdsWithin_neg_one : Tendsto (fun x : ℝ ↦ (1 + x) / 2)
    (nhdsWithin (-1) (Set.Ioi (-1))) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((((continuous_const.add continuous_id).div_const 2).tendsto (-1)).mono_left
      nhdsWithin_le_nhds |>.trans_eq (by norm_num)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])
private lemma tendsto_half_one_add_complex_zero :
    Tendsto (fun x : ℝ ↦ (((1 + x) / 2 : ℝ) : ℂ)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hr := tendsto_half_one_add_nhdsWithin_neg_one.mono_right nhdsWithin_le_nhds
  simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto
    0).comp hr
private lemma tendsto_one_add_complex_zero :
    Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hr := tendsto_one_add_nhdsWithin_neg_one.mono_right nhdsWithin_le_nhds
  simpa only [Function.comp_def, Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto
    0).comp hr
private lemma tendsto_one_sub_rpow_neg_one (q : ℝ) :
    Tendsto (fun x : ℝ ↦ (1 - x) ^ q) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (2 ^ q)) := by
  have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ q) (-1) :=
    (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl (by norm_num))
  simpa only [sub_neg_eq_add, one_add_one_eq_two] using hc.tendsto.mono_left nhdsWithin_le_nhds
private lemma tendsto_one_sub_cpow_neg_one (q : ℝ) : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^
    (q : ℂ)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 ((2 : ℂ) ^ (q : ℂ))) := by
  have hc := (Complex.continuous_ofReal.tendsto (2 ^ q)).comp (tendsto_one_sub_rpow_neg_one q)
  have h2q : ((2 ^ q : ℝ) : ℂ) = (2 : ℂ) ^ (q : ℂ) := by
    rw [Complex.ofReal_cpow two_pos.le, Complex.ofReal_ofNat]
  rw [h2q] at hc; refine hc.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
  dsimp only [Function.comp_apply]; rw [Complex.ofReal_cpow (sub_pos.mpr hx.2).le]
private lemma isBigO_half_one_add : (fun x : ℝ ↦ (((1 + x) / 2 : ℝ) : ℂ)) =O[nhdsWithin (-1)
    (Set.Ioi (-1))] (fun x : ℝ ↦ 1 + x) := by
  refine IsBigO.of_bound (1 / 2) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two, Real.norm_eq_abs]
  linarith [abs_nonneg (1 + x)]
private lemma isBigO_hgW10_sub_one (a b c : ℂ) : (fun x : ℝ ↦ hgW10 a b c ((1 + x) / 2) - 1)
    =O[nhdsWithin (-1) (Set.Ioi (-1))] (fun x : ℝ ↦ 1 + x) := by
  have hana : AnalyticAt ℂ (ordinaryHypergeometric (𝔸 := ℂ) a b c) 0 :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c 0 (by simp)
  have h0 : ordinaryHypergeometric (𝔸 := ℂ) a b c 0 = 1 := by simp
  have hbo0 : (fun t : ℂ ↦ ordinaryHypergeometric (𝔸 := ℂ) a b c t - 1) =O[𝓝 (0 : ℂ)] fun t ↦
      t - 0 := by simpa only [h0] using hana.differentiableAt.isBigO_sub
  have hbo := hbo0.congr' (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun t ↦
    sub_zero t)
  exact ((hbo.comp_tendsto tendsto_half_one_add_complex_zero).trans isBigO_half_one_add).congr'
    (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_apply]; rw [hgW10_apply])
    (Eventually.of_forall fun _ ↦ rfl)
private lemma isLittleO_log_half_one_add : (fun x : ℝ ↦ (Real.log ((1 + x) / 2) : ℂ))
    =o[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ (1 + x : ℝ)⁻¹ := by
  have h_comp := Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_inv_nhdsGT_zero.comp tendsto_half_one_add_nhdsWithin_neg_one)
  have h_inv_log : (fun x : ℝ ↦ (Real.log ((1 + x) / 2) : ℂ)) =O[nhdsWithin (-1) (Set.Ioi (-1))]
      fun x : ℝ ↦ Real.log (((1 + x) / 2)⁻¹) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [Complex.norm_real, Real.log_inv, norm_neg, one_mul]
  have h_scale : (fun x : ℝ ↦ (((1 + x) / 2)⁻¹ : ℝ)) =O[nhdsWithin (-1) (Set.Ioi (-1))]
      fun x : ℝ ↦ (1 + x : ℝ)⁻¹ := by
    refine IsBigO.of_bound 2 (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [show ((1 + x) / 2)⁻¹ = 2 * (1 + x)⁻¹ by field_simp, Real.norm_eq_abs, abs_mul,
      abs_of_pos two_pos, Real.norm_eq_abs]
  exact (h_inv_log.trans_isLittleO h_comp).trans_isBigO h_scale
private lemma tendsto_one_add_rpow_sub_one {q : ℝ} (hq : q < 1) :
    Tendsto (fun x : ℝ ↦ (1 + x) ^ (-q) * (1 + x)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hr := (tendsto_rpow_nhdsGT_zero (by linarith : 0 < 1 - q)).comp
    tendsto_one_add_nhdsWithin_neg_one
  refine hr.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
  change ((1 + x) ^ (1 - q)) = (1 + x) ^ (-q) * (1 + x)
  rw [show (1 - q : ℝ) = -q + 1 by ring, Real.rpow_add (by linarith [hx.1]), Real.rpow_one]
private lemma tendsto_log_mul_rpow_nhdsGT_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ Real.log t * t ^ q) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h_inv : Tendsto (fun t : ℝ ↦ -(Real.log (t⁻¹) / (t⁻¹) ^ q)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 0) := by
    have h0 := (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero.comp tendsto_inv_nhdsGT_zero
    simpa only [Function.comp_def, neg_zero] using h0.neg
  refine h_inv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Real.log_inv, Real.inv_rpow ht.le, div_inv_eq_mul, neg_mul, neg_neg]
private lemma tendsto_hgW10_zero (a b c : ℂ) : Tendsto (fun x : ℝ ↦ hgW10 a b c ((1 + x) / 2))
    (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
  have hana : ContinuousAt (ordinaryHypergeometric (𝔸 := ℂ) a b c) 0 :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c 0 (by simp)).continuousAt
  have h0 : ordinaryHypergeometric (𝔸 := ℂ) a b c 0 = 1 := by simp
  have ht := hana.tendsto.comp tendsto_half_one_add_complex_zero
  rw [h0] at ht; exact ht.congr fun x ↦ by dsimp only [Function.comp_apply]; rw [hgW10_apply]
private lemma tendsto_deriv_hgW10_comp_neg_one (a b c : ℂ) : Tendsto (deriv fun x : ℝ ↦ hgW10 a
    b c ((1 + x) / 2)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 ((1 / 2 : ℂ) * deriv
    (ordinaryHypergeometric a b c) 0)) := by
  have hana := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c).deriv 0 (by simp)
  refine ((hana.continuousAt.tendsto.comp tendsto_half_one_add_complex_zero).const_mul
    (1 / 2 : ℂ)).congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
  have hmem : (((1 + x) / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hx.1])]
    linarith [hx.2]
  have hd_hg := ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a b c _ hmem).differentiableAt
    ).hasDerivAt.comp_ofReal
  have haff : HasDerivAt (fun t : ℝ ↦ (1 + t) / 2) (1 / 2) x :=
    (((hasDerivAt_id x).const_add 1).div_const 2).congr_deriv (by ring)
  have hcomp_deriv := (hd_hg.scomp x haff).deriv; dsimp only [Function.comp_def] at hcomp_deriv ⊢
  rw [show (fun x : ℝ ↦ hgW10 a b c ((1 + x) / 2)) = fun t ↦ ordinaryHypergeometric a b c
    (((1 + t) / 2 : ℝ) : ℂ) by ext; rw [hgW10_apply], hcomp_deriv, Complex.real_smul]
  push_cast; ring
private lemma tendsto_jacobiP_neg_one (α : ℝ) {β : ℝ} (hβ : -1 < β) :
    Tendsto (fun x : ℝ ↦ (jacobiP α β x : ℂ)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hp2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (β + 1)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
    (tendsto_rpow_nhdsGT_zero (by linarith : 0 < β + 1)).comp
      tendsto_one_add_nhdsWithin_neg_one
  have hmul : Tendsto (fun x : ℝ ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1)) (nhdsWithin (-1)
      (Set.Ioi (-1))) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_sub_rpow_neg_one (α + 1)).mul hp2
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hmul
  rw [Complex.ofReal_zero] at hc
  exact hc.congr fun x ↦ by dsimp only [Function.comp_apply]; rw [jacobiP_apply]
private lemma ascPoch_norm_bd {z : ℂ} {M : ℝ} (hM1 : 1 ≤ M) (hz : ‖z‖ + 1 ≤ M) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval z‖ ≤ M ^ n * (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hzn : ‖z + (n : ℂ)‖ ≤ M * ((n : ℝ) + 1) := by
      have htri : ‖z + (n : ℂ)‖ ≤ ‖z‖ + (n : ℝ) := by
        simpa only [Complex.norm_natCast] using norm_add_le z (n : ℂ)
      linarith [mul_nonneg (show 0 ≤ M - 1 by linarith) (Nat.cast_nonneg (α := ℝ) n)]
    exact (mul_le_mul ih hzn (norm_nonneg _) (by positivity)).trans_eq (by push_cast; ring)
private lemma ascPoch_deriv_norm_bd {z : ℂ} {M : ℝ} (hM1 : 1 ≤ M) (hz : ‖z‖ + 1 ≤ M) (n : ℕ) :
    ‖(ascPochhammer ℂ n).derivative.eval z‖ ≤ (n : ℝ) * M ^ n * (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, derivative_mul, eval_add, eval_mul, eval_mul,
      derivative_add, derivative_X, derivative_natCast, add_zero, eval_one, mul_one,
      eval_add, eval_X, eval_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    have hzn : ‖z + (n : ℂ)‖ ≤ M * ((n : ℝ) + 1) := by
      have htri : ‖z + (n : ℂ)‖ ≤ ‖z‖ + (n : ℝ) := by
        simpa only [Complex.norm_natCast] using norm_add_le z (n : ℂ)
      linarith [mul_nonneg (show 0 ≤ M - 1 by linarith) (Nat.cast_nonneg (α := ℝ) n)]
    have h1 := mul_le_mul ih hzn (norm_nonneg _) (by positivity)
    have h2 : ‖(ascPochhammer ℂ n).eval z‖ ≤ M * (M ^ n * (n ! : ℝ)) := (ascPoch_norm_bd hM1 hz
      n).trans (le_mul_of_one_le_left (by positivity) hM1)
    have hnn : 0 ≤ (n : ℝ) * (M * (M ^ n * (n ! : ℝ))) := by positivity
    have hid : ((n : ℝ) + 1) * (M ^ n * M) * (((n : ℝ) + 1) * (n ! : ℝ)) = (n : ℝ) * M ^ n *
      (n ! : ℝ) * (M * ((n : ℝ) + 1)) + M * (M ^ n * (n ! : ℝ)) + (n : ℝ) * (M * (M ^ n * (n !
      : ℝ))) := by ring
    refine ((norm_add_le _ _).trans (by rw [norm_mul])).trans ?_; linarith
private lemma frobeniusLogCoeff_norm_bd (a b : ℂ) (M : ℝ) (hM1 : 1 ≤ M)
    (haM : ‖a‖ + 1 ≤ M) (hbM : ‖b‖ + 1 ≤ M) (n : ℕ) :
    ‖frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2)‖ ≤ 4 * (n : ℝ) * (M ^ 2) ^ n := by
  have hharm : ‖∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹‖ ≤ (n : ℝ) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]))
    rw [norm_inv, show (j : ℂ) + 1 = ((j + 1 : ℕ) : ℂ) by push_cast; rfl, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos j)
  rw [norm_div, norm_pow, Complex.norm_natCast, frobeniusLogCoeff_eq_poly_deriv]
  have hpow_id : (n : ℝ) * (M ^ n * (n ! : ℝ)) * (M ^ n * (n ! : ℝ)) =
      (n : ℝ) * (M ^ 2) ^ n * (n ! : ℝ) ^ 2 := by
    calc _ = (n : ℝ) * (M ^ n * M ^ n) * (n ! : ℝ) ^ 2 := by ring
      _ = _ := by rw [← mul_pow, ← sq]
  have ht1 : ‖(ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval b‖ ≤
      (n : ℝ) * (M ^ 2) ^ n * (n ! : ℝ) ^ 2 := by
    rw [norm_mul]; exact (mul_le_mul (ascPoch_deriv_norm_bd hM1 haM n) (ascPoch_norm_bd hM1 hbM n)
      (norm_nonneg _) (by positivity)).trans_eq (by rw [mul_assoc, ← hpow_id]; ring)
  have ht2 : ‖(ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval b‖ ≤
      (n : ℝ) * (M ^ 2) ^ n * (n ! : ℝ) ^ 2 := by
    rw [norm_mul]; exact (mul_le_mul (ascPoch_norm_bd hM1 haM n) (ascPoch_deriv_norm_bd hM1 hbM n)
      (norm_nonneg _) (by positivity)).trans_eq (by
        calc M ^ n * (n ! : ℝ) * ((n : ℝ) * M ^ n * (n ! : ℝ)) =
              (n : ℝ) * (M ^ n * (n ! : ℝ)) * (M ^ n * (n ! : ℝ)) := by ring
          _ = _ := hpow_id)
  have ht3 : ‖2 * (∑ j ∈ Finset.range n, ((j : ℂ) + 1)⁻¹) * (ascPochhammer ℂ n).eval a *
      (ascPochhammer ℂ n).eval b‖ ≤ 2 * (n : ℝ) * (M ^ 2) ^ n * (n ! : ℝ) ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hharm zero_le_two)
      (ascPoch_norm_bd hM1 haM n) (norm_nonneg _) (by positivity))
      (ascPoch_norm_bd hM1 hbM n) (norm_nonneg _) (by positivity)).trans_eq ?_
    calc 2 * (n : ℝ) * (M ^ n * (n ! : ℝ)) * (M ^ n * (n ! : ℝ)) =
          2 * ((n : ℝ) * (M ^ n * (n ! : ℝ)) * (M ^ n * (n ! : ℝ))) := by ring
      _ = 2 * ((n : ℝ) * (M ^ 2) ^ n * (n ! : ℝ) ^ 2) := by rw [hpow_id]
      _ = _ := by ring
  have hnum : ‖(ascPochhammer ℂ n).derivative.eval a * (ascPochhammer ℂ n).eval b +
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).derivative.eval b - 2 * (∑ j ∈ Finset.range
      n, ((j : ℂ) + 1)⁻¹) * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b‖ ≤ 4 * (n : ℝ)
      * (M ^ 2) ^ n * (n ! : ℝ) ^ 2 :=
    ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans (by linarith)
  exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by
    have hf : (n ! : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    field_simp [hf])
private lemma hasSum_nat_add_one_geom {r : ℝ} (hr0 : 0 ≤ r) (hr12 : r ≤ 1 / 2) :
    (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) ≤ 4 := by
  have hr1 : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; linarith
  have hh := hasSum_coe_mul_geometric_of_norm_lt_one hr1
  have heq : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) = (1 - r)⁻¹ ^ 2 := by
    rcases eq_or_ne r 0 with rfl | hr_ne
    · simp only [sub_zero, inv_one, one_pow]
      have h0 : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (0 : ℝ) ^ n) = Pi.single 0 (1 : ℝ) := by
        ext n; cases n <;> simp
      rw [h0, tsum_pi_single]
    · have hsum_shift : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) :=
        (summable_nat_add_iff 1).mpr hh.summable
      have hts := (hsum_shift.hasSum.tsum_eq.symm).trans
        (by simpa using hh.summable.sum_add_tsum_nat_add 1)
      have heq0 : r * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) = r / (1 - r) ^ 2 := by
        have hmul : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) =
            r * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) := by
          rw [← tsum_mul_left]; exact tsum_congr fun n ↦ by rw [pow_succ]; ring
        rw [← hmul, hts, hh.tsum_eq]
      exact mul_left_cancel₀ hr_ne (heq0.trans (by rw [div_eq_mul_inv, inv_pow]))
  rw [heq]; have hinv : (1 - r)⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by linarith) (by linarith)
  have hinv_nn : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith); nlinarith
private lemma isBigO_frobeniusLogSeries_local (a b : ℂ) : (fun x : ℝ ↦ ∑' n : ℕ,
    frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (((1 + x) / 2 : ℝ) : ℂ) ^ n) =O[nhdsWithin (-1)
    (Set.Ioi (-1))] (fun x : ℝ ↦ 1 + x) := by
  set M : ℝ := max 1 (max ‖a‖ ‖b‖ + 1); have hM1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have haM : ‖a‖ + 1 ≤ M := (add_le_add (le_max_left ‖a‖ ‖b‖) le_rfl).trans (le_max_right 1 _)
  have hbM : ‖b‖ + 1 ≤ M := (add_le_add (le_max_right ‖a‖ ‖b‖) le_rfl).trans (le_max_right 1 _)
  refine IsBigO.of_bound (8 * M ^ 2) ?_
  have hlt : Set.Iio (-1 + (M ^ 2)⁻¹) ∈ nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by linarith [inv_pos.mpr (sq_pos_of_pos hM_pos)]))
  filter_upwards [self_mem_nhdsWithin, hlt] with x hx1 hx2
  have hx_pos : 0 < (1 + x) / 2 := by linarith [mem_Ioi.mp hx1]
  have hx_ub : (1 + x) / 2 ≤ (2 * M ^ 2)⁻¹ := by
    have hx2' : 1 + x < (M ^ 2)⁻¹ := by linarith [mem_Iio.mp hx2]
    exact le_of_lt ((by linarith : (1 + x) / 2 < (M ^ 2)⁻¹ / 2).trans_eq
      (by field_simp [hM_pos.ne']))
  set ξ : ℝ := (1 + x) / 2; set r : ℝ := M ^ 2 * ξ; have hr_nn : 0 ≤ r := by positivity
  have hr_half : r ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hx_ub (by positivity)).trans_eq (by field_simp [hM_pos.ne'])
  have hnorm_r : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr_nn]; linarith
  have hsum_n : Summable (fun n : ℕ ↦ 4 * (n : ℝ) * r ^ n) :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one hnorm_r).summable.mul_left 4).congr
      fun n ↦ by ring
  have hbd : ∀ n : ℕ, ‖frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n‖ ≤
      4 * (n : ℝ) * r ^ n := fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
    exact (mul_le_mul_of_nonneg_right (frobeniusLogCoeff_norm_bd a b M hM1 haM hbM n)
      (pow_nonneg hx_pos.le n)).trans_eq (by dsimp only [r]; rw [mul_pow]; ring)
  have hsum_term : Summable (fun n : ℕ ↦
      ‖frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n‖) :=
    hsum_n.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have hsplit : (∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (ξ : ℂ) ^ n) =
      ∑' n : ℕ, frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) * (ξ : ℂ) ^ (n + 1) := by
    rw [← hsum_term.of_norm.sum_add_tsum_nat_add 1, Finset.sum_range_one, frobeniusLogCoeff_zero,
      zero_div, zero_mul, zero_add]
  have hbd1 : ∀ n : ℕ, ‖frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) *
      (ξ : ℂ) ^ (n + 1)‖ ≤ 4 * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) := fun n ↦ hbd (n + 1)
  have hsum1 : Summable (fun n : ℕ ↦ 4 * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum_n
  have hnorm_tail : ‖∑' n : ℕ, frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) *
        (ξ : ℂ) ^ (n + 1)‖ ≤ ξ * (4 * M ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) :=
    calc _ ≤ ∑' n : ℕ, ‖frobeniusLogCoeff a b (n + 1) / (((n + 1)! : ℂ) ^ 2) * (ξ : ℂ) ^ (n + 1)‖
        := norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hsum_term)
      _ ≤ ∑' n : ℕ, 4 * ((n + 1 : ℕ) : ℝ) * r ^ (n + 1) :=
          ((summable_nat_add_iff 1).mpr hsum_term).tsum_mono hsum1 hbd1
      _ = _ := by
          rw [← tsum_mul_left, ← tsum_mul_left]
          exact tsum_congr fun n ↦ by dsimp only [r]; rw [pow_succ]; ring
  rw [hsplit, show ‖1 + x‖ = 2 * ξ by
    dsimp only [ξ]; rw [Real.norm_of_nonneg (by linarith [mem_Ioi.mp hx1])]; ring]
  calc _ ≤ ξ * (4 * M ^ 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) := hnorm_tail
    _ ≤ ξ * (4 * M ^ 2 * 4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hasSum_nat_add_one_geom hr_nn hr_half) (by positivity)) hx_pos.le
    _ = 8 * M ^ 2 * (2 * ξ) := by ring
private lemma tendsto_hgW20Ln_div_log (a b : ℂ) :
    Tendsto (fun x : ℝ ↦ hgW20Ln a b ((1 + x) / 2) / (Real.log ((1 + x) / 2) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
  have hlog_inv : Tendsto (fun x : ℝ ↦ (Real.log ((1 + x) / 2) : ℂ)⁻¹)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hr := tendsto_inv_atBot_zero.comp
      (Real.tendsto_log_nhdsGT_zero.comp tendsto_half_one_add_nhdsWithin_neg_one)
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hr; rw [Complex.ofReal_zero] at hc
    exact hc.congr fun x ↦ by dsimp only [Function.comp_apply]; rw [Complex.ofReal_inv]
  have hseries_0 := (isBigO_frobeniusLogSeries_local a b).trans_tendsto
    (tendsto_one_add_nhdsWithin_neg_one.mono_right nhdsWithin_le_nhds)
  have hterm : Tendsto (fun x : ℝ ↦ (∑' n : ℕ, frobeniusLogCoeff a b n / ((n ! : ℂ) ^ 2) * (((1 +
      x) / 2 : ℝ) : ℂ) ^ n) / (Real.log ((1 + x) / 2) : ℂ)) (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 0) := by simpa only [div_eq_mul_inv, mul_zero] using hseries_0.mul hlog_inv
  have hadd := (tendsto_hgW10_zero a b 1).add hterm; rw [add_zero] at hadd; refine hadd.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
  have hlog_ne : (Real.log ((1 + x) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.log_ne_zero_of_pos_of_ne_one (by linarith [hx.1]) (by linarith [hx.2]))
  rw [hgW20Ln_apply, hgW10_apply]; field_simp [hlog_ne]
private lemma tendsto_hgW20Ln_sub_log (a b : ℂ) :
    Tendsto (fun x : ℝ ↦ hgW20Ln a b ((1 + x) / 2) - (Real.log ((1 + x) / 2) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ (hgW10 a b 1 ((1 + x) / 2) - 1) * (Real.log ((1 + x) / 2) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have h_eq : (fun x : ℝ ↦ (1 + x : ℝ) * (1 + x : ℝ)⁻¹) =ᶠ[
        nhdsWithin (-1) (Set.Ioi (-1))] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact mul_inv_cancel₀ (by linarith [mem_Ioi.mp hx])
    have h_oR : (fun x : ℝ ↦ (hgW10 a b 1 ((1 + x) / 2) - 1) * (Real.log ((1 + x) / 2) : ℂ))
        =o[nhdsWithin (-1) (Set.Ioi (-1))] fun _ : ℝ ↦ (1 : ℝ) :=
      ((isBigO_hgW10_sub_one a b 1).mul_isLittleO isLittleO_log_half_one_add).congr'
        (Eventually.of_forall fun _ ↦ rfl) h_eq
    have h_oC : (fun x : ℝ ↦ (hgW10 a b 1 ((1 + x) / 2) - 1) * (Real.log ((1 + x) / 2) : ℂ))
        =o[nhdsWithin (-1) (Set.Ioi (-1))] fun _ : ℝ ↦ (1 : ℂ) := h_oR.trans_isBigO
      (IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by rw [norm_one, norm_one, one_mul]))
    simpa only [div_one] using h_oC.tendsto_div_nhds_zero
  have h2 := (isBigO_frobeniusLogSeries_local a b).trans_tendsto
    (tendsto_one_add_nhdsWithin_neg_one.mono_right nhdsWithin_le_nhds)
  simpa only [zero_add] using (h1.add h2).congr fun x ↦ by rw [hgW20Ln_apply, hgW10_apply]; ring
private lemma tendsto_one_sub_cpow_add_one (α : ℝ) :
    Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 ((2 : ℂ) ^ ((α : ℂ) + 1))) := by
  simpa only [Complex.ofReal_add, Complex.ofReal_one] using tendsto_one_sub_cpow_neg_one (α + 1)
private lemma jacobiP_ofReal_Ioo (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : (jacobiP α β x : ℂ)
    = ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) := by
  rw [jacobiP_apply, Complex.ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr hx.2).le,
    Complex.ofReal_cpow (by linarith [hx.1]),
    show ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 by push_cast; rfl,
    show ((β + 1 : ℝ) : ℂ) = (β : ℂ) + 1 by push_cast; rfl]
/-! ### 3. Direct Endpoint Wronskian Limits (`(C.13)` at `x = -1` and Symmetric `x = +1`) -/
private lemma tendsto_jacobiY1Neg_neg_one (α β : ℝ) (z : ℂ) :
    Tendsto (jacobiY1Neg α β z) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) :=
  (tendsto_hgW10_zero (jacobiParamA α β (jacobiSigma α β z))
    (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))).congr fun x ↦ by
    rw [jacobiY1Neg_apply, hgW10_apply]
private lemma isBigO_one_sub_inv_jacobiY1Neg (α β : ℝ) (z : ℂ) :
    (fun x : ℝ ↦ 1 - (jacobiY1Neg α β z x)⁻¹) =O[nhdsWithin (-1) (Set.Ioi (-1))]
      fun x : ℝ ↦ 1 + x := by
  have hy1_O : (fun x : ℝ ↦ jacobiY1Neg α β z x - 1) =O[nhdsWithin (-1) (Set.Ioi (-1))]
      fun x : ℝ ↦ 1 + x := by
    simpa only [jacobiY1Neg_def, ← hgW10_apply] using isBigO_hgW10_sub_one
      (jacobiParamA α β (jacobiSigma α β z)) (jacobiParamA α β (-jacobiSigma α β z))
      (1 + (β : ℂ))
  rcases isBigO_iff.mp hy1_O with ⟨C, hC⟩
  obtain ⟨B, hB⟩ := ((tendsto_jacobiY1Neg_neg_one α β z).inv₀ one_ne_zero).norm.isBoundedUnder_le
  refine IsBigO.of_bound (max B 0 * max C 0) ?_
  filter_upwards [hC, hB, (tendsto_jacobiY1Neg_neg_one α β z).eventually
    (isOpen_ne.mem_nhds one_ne_zero)] with x hxC hxB hne
  rw [show 1 - (jacobiY1Neg α β z x)⁻¹ = (jacobiY1Neg α β z x)⁻¹ *
      (jacobiY1Neg α β z x - 1) by field_simp [hne], norm_mul]
  exact (mul_le_mul (hxB.trans (le_max_left B 0))
    (hxC.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _)))
    (norm_nonneg _) (le_max_right B 0)).trans_eq (by ring)
private lemma tendsto_deriv_jacobiY1Neg_neg_one (α β : ℝ) (z : ℂ) :
    Tendsto (deriv (jacobiY1Neg α β z)) (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 ((1 / 2 : ℂ) * deriv (ordinaryHypergeometric (jacobiParamA α β (jacobiSigma α β z))
        (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ))) 0)) := by
  have hfn : jacobiY1Neg α β z = fun x ↦ hgW10 (jacobiParamA α β (jacobiSigma α β z))
      (jacobiParamA α β (-jacobiSigma α β z)) (1 + (β : ℂ)) ((1 + x) / 2) := funext fun x ↦ by
    rw [jacobiY1Neg_apply, hgW10_apply]
  rw [hfn]; exact tendsto_deriv_hgW10_comp_neg_one _ _ (1 + (β : ℂ))
private lemma tendsto_one_add_mul_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) : Tendsto (fun x : ℝ ↦ ((1 + x
    : ℝ) : ℂ) * jacobiY2ZeroNeg α z x) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hdiv := tendsto_hgW20Ln_div_log (jacobiParamA α 0 (jacobiSigma α 0 z))
    (jacobiParamA α 0 (-jacobiSigma α 0 z))
  have hm := ((tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp
    tendsto_half_one_add_nhdsWithin_neg_one).const_mul (2 : ℝ); rw [mul_zero] at hm
  have hlog_mul : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) * (Real.log ((1 + x) / 2) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hc := (Complex.continuous_ofReal.tendsto 0).comp hm; rw [Complex.ofReal_zero] at hc
    refine hc.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x _
    dsimp only [Function.comp_apply]; rw [Real.rpow_one]; push_cast; ring
  have hmul : Tendsto (fun x : ℝ ↦ (hgW20Ln (jacobiParamA α 0 (jacobiSigma α 0 z))
      (jacobiParamA α 0 (-jacobiSigma α 0 z)) ((1 + x) / 2) / (Real.log ((1 + x) / 2) : ℂ)) *
      (((1 + x : ℝ) : ℂ) * (Real.log ((1 + x) / 2) : ℂ)))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    simpa only [mul_zero] using hdiv.mul hlog_mul
  refine hmul.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
  have hlog_ne : (Real.log ((1 + x) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.log_ne_zero_of_pos_of_ne_one (by linarith [hx.1]) (by linarith [hx.2]))
  rw [jacobiY2ZeroNeg_apply]; field_simp [hlog_ne]
private lemma tendsto_jacobiP_mul_deriv_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) :
    Tendsto (fun x : ℝ ↦ (jacobiP α 0 x : ℂ) * deriv (jacobiY2ZeroNeg α z) x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 ((2 : ℂ) ^ ((α : ℂ) + 1))) := by
  have hy1 := tendsto_jacobiY1Neg_neg_one α 0 z
  have hdy1 : Tendsto (deriv (jacobiY1Neg α 0 z)) (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 ((1 / 2 : ℂ) * deriv (ordinaryHypergeometric (jacobiParamA α 0 (jacobiSigma α 0 z))
        (jacobiParamA α 0 (-jacobiSigma α 0 z)) 1) 0)) := by
    simpa only [Complex.ofReal_zero, add_zero] using tendsto_deriv_jacobiY1Neg_neg_one α 0 z
  have hterm : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) *
      deriv (jacobiY1Neg α 0 z) x * jacobiY2ZeroNeg α z x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hmul := ((tendsto_one_sub_cpow_add_one α).mul hdy1).mul
      (tendsto_one_add_mul_jacobiY2ZeroNeg α z)
    rw [mul_zero] at hmul; exact hmul.congr fun x ↦ by ring
  have hnum := (tendsto_const_nhds (x := (2 : ℂ) ^ ((α : ℂ) + 1))).add hterm; rw [add_zero] at hnum
  have hdiv : Tendsto (fun x : ℝ ↦ ((2 : ℂ) ^ ((α : ℂ) + 1) + ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) *
      ((1 + x : ℝ) : ℂ) * deriv (jacobiY1Neg α 0 z) x * jacobiY2ZeroNeg α z x) / jacobiY1Neg α 0 z
      x) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 ((2 : ℂ) ^ ((α : ℂ) + 1))) := by
    have hd := (hnum.div hy1 one_ne_zero).congr fun _ ↦ rfl; rwa [div_one] at hd
  refine hdiv.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_neg_one,
    hy1.eventually (isOpen_ne.mem_nhds one_ne_zero)] with x hx hy1_ne
  have hW := wronskian_jacobiY1Neg_jacobiY2ZeroNeg α z hx
  rw [jacobiP_ofReal_Ioo α 0 hx, Complex.ofReal_zero, zero_add, Complex.cpow_one]
  exact (div_eq_iff hy1_ne).mpr (by linear_combination -hW)
private lemma tendsto_cpow_add_one_mul_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ0 : β ≠ 0) (z : ℂ) :
    Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * jacobiY2Neg α β z x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hhg := tendsto_hgW10_zero (jacobiParamA α (-β) (jacobiSigma α β z))
    (jacobiParamA α (-β) (-jacobiSigma α β z)) (1 - (β : ℂ))
  have hmul : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) * hgW10 (jacobiParamA α (-β) (jacobiSigma α β
      z)) (jacobiParamA α (-β) (-jacobiSigma α β z)) (1 - (β : ℂ)) ((1 + x) / 2))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    simpa only [zero_mul] using tendsto_one_add_complex_zero.mul hhg
  refine hmul.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
  have hx1 : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
  rw [jacobiY2Neg_of_ne_zero hβ0, hgW10_apply, ← mul_assoc, ← Complex.cpow_add _ _ hx1,
    show (β : ℂ) + 1 + -(β : ℂ) = 1 by ring, Complex.cpow_one]
private lemma tendsto_cpow_mul_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ0 : β ≠ 0) (z : ℂ) :
    Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (β : ℂ) * jacobiY2Neg α β z x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
  refine (tendsto_hgW10_zero (jacobiParamA α (-β) (jacobiSigma α β z))
    (jacobiParamA α (-β) (-jacobiSigma α β z)) (1 - (β : ℂ))).congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
  have hx1 : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
  rw [jacobiY2Neg_of_ne_zero hβ0, hgW10_apply, ← mul_assoc, ← Complex.cpow_add _ _ hx1,
    add_neg_cancel, Complex.cpow_zero, one_mul]
private lemma tendsto_jacobiP_mul_deriv_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ0 : β ≠ 0)
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    Tendsto (fun x : ℝ ↦ (jacobiP α β x : ℂ) * deriv (jacobiY2Neg α β z) x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1))) := by
  have hy1 := tendsto_jacobiY1Neg_neg_one α β z
  have hterm : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) *
      ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * deriv (jacobiY1Neg α β z) x * jacobiY2Neg α β z x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hmul := ((tendsto_one_sub_cpow_add_one α).mul
      (tendsto_deriv_jacobiY1Neg_neg_one α β z)).mul
      (tendsto_cpow_add_one_mul_jacobiY2Neg α hβ0 z)
    rw [mul_zero] at hmul; exact hmul.congr fun x ↦ by ring
  have hnum := (tendsto_const_nhds (x := -(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1))).add hterm
  rw [add_zero] at hnum
  have hdiv : Tendsto (fun x : ℝ ↦ (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) +
      ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
        deriv (jacobiY1Neg α β z) x * jacobiY2Neg α β z x) / jacobiY1Neg α β z x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1))) := by
    have hd := (hnum.div hy1 one_ne_zero).congr fun _ ↦ rfl; rwa [div_one] at hd
  refine hdiv.congr' ?_
  filter_upwards [eventually_Ioo_nhdsWithin_neg_one,
    hy1.eventually (isOpen_ne.mem_nhds one_ne_zero)] with x hx hy1_ne
  have hW := wronskian_jacobiY1Neg_jacobiY2Neg α hβ0
    (fun n ↦ by linarith [hβ.1, Nat.cast_nonneg (α := ℝ) n])
    (fun n ↦ by linarith [hβ.2, Nat.cast_nonneg (α := ℝ) n]) z hx
  rw [jacobiP_ofReal_Ioo α β hx]; exact (div_eq_iff hy1_ne).mpr (by linear_combination -hW)
private lemma tendsto_jacobiPrincipalNeg_zero (α : ℝ) {β : ℝ} (hβ0 : β < 0) :
    Tendsto (fun x : ℝ ↦ (jacobiPrincipalNeg α β x : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hint : MeasureTheory.IntegrableOn (fun t ↦ (jacobiP α β t)⁻¹) (Set.uIcc (-1 : ℝ) 0)
      MeasureTheory.volume := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact ((integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff α β).mpr hβ0).congr_set_ae
      MeasureTheory.Ioo_ae_eq_Icc.symm
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..x, (jacobiP α β t)⁻¹)
      (Set.uIcc (-1 : ℝ) 0) (-1) :=
    (intervalIntegral.continuousOn_primitive_interval hint) (-1) Set.left_mem_uIcc
  have h_eq : nhdsWithin (-1 : ℝ) (Set.Ioo (-1 : ℝ) 0) = nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    nhdsWithin_Ioo_eq_nhdsGT (by norm_num)
  have h_le : nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) ≤ nhdsWithin (-1 : ℝ) (Set.uIcc (-1 : ℝ) 0) := by
    rw [← h_eq, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self
  have hlim : Tendsto (fun x : ℝ ↦ (∫ t in (-1 : ℝ)..x, (jacobiP α β t)⁻¹ : ℝ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have h0 := hcont.tendsto.mono_left h_le; rwa [intervalIntegral.integral_same] at h0
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hlim; rw [Complex.ofReal_zero] at hc
  exact hc.congr fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [jacobiPrincipalNeg_apply, ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h]
private lemma tendsto_jacobiNonprincipalNeg_mul_jacobiP (α : ℝ) {β : ℝ} (hβ_nn : 0 ≤ β)
    (hβ_lt : β < 1) (y : ℝ → ℂ) {L : ℂ}
    (hdy : Tendsto (deriv y) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 L)) :
    Tendsto (fun x : ℝ ↦ (jacobiNonprincipalNeg α β x : ℂ) * ((jacobiP α β x : ℂ) * deriv y x))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have h1x : Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * deriv y x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 ((2 : ℂ) ^ ((α : ℂ) + 1) * L)) :=
    (tendsto_one_sub_cpow_add_one α).mul hdy
  by_cases hz0 : β = 0
  · subst hz0
    have hy2_div : Tendsto (fun x : ℝ ↦ (jacobiY2ZeroNeg α 0 x).re * (1 + x))
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      have hre := (Complex.continuous_re.tendsto 1).comp
        (tendsto_hgW20Ln_div_log (jacobiParamA α 0 (jacobiSigma α 0 0))
          (jacobiParamA α 0 (-jacobiSigma α 0 0)))
      have hm := ((tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp
        tendsto_half_one_add_nhdsWithin_neg_one).const_mul (2 : ℝ); rw [mul_zero] at hm
      have hlog1 : Tendsto (fun x : ℝ ↦ Real.log ((1 + x) / 2) * (1 + x))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
        hm.congr fun x ↦ by dsimp only [Function.comp_def]; rw [Real.rpow_one]; ring
      have hq : Tendsto (fun x : ℝ ↦ ((jacobiY2ZeroNeg α 0 x) / (Real.log ((1 + x) / 2) : ℂ)).re *
          (Real.log ((1 + x) / 2) * (1 + x))) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        simpa only [one_mul, Complex.one_re, mul_zero] using (hre.congr fun x ↦ by
          dsimp only [Function.comp_def]; rw [jacobiY2ZeroNeg_apply]).mul hlog1
      refine hq.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
      have hlog_ne : Real.log ((1 + x) / 2) ≠ 0 :=
        Real.log_ne_zero_of_pos_of_ne_one (by linarith [hx.1]) (by linarith [hx.2])
      rw [Complex.div_ofReal_re]; field_simp [hlog_ne]
    have hnp : Tendsto (fun x : ℝ ↦ (jacobiNonprincipalNeg α 0 x : ℂ) * ((1 + x : ℝ) : ℂ))
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      have hr : Tendsto (fun x : ℝ ↦ -(2 : ℝ) ^ (-α - 1) * ((jacobiY2ZeroNeg α 0 x).re * (1 + x)))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        simpa only [mul_zero] using hy2_div.const_mul (-(2 : ℝ) ^ (-α - 1))
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hr; rw [Complex.ofReal_zero] at hc
      refine hc.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x _
      dsimp only [Function.comp_apply]
      rw [jacobiNonprincipalNeg_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hβ_nn.not_gt,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; push_cast; ring
    have hmul : Tendsto (fun x : ℝ ↦ ((jacobiNonprincipalNeg α 0 x : ℂ) * ((1 + x : ℝ) : ℂ)) *
        (((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * deriv y x))
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by simpa only [zero_mul] using hnp.mul h1x
    refine hmul.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
    rw [jacobiP_ofReal_Ioo α 0 hx, Complex.ofReal_zero, zero_add, Complex.cpow_one]; ring
  · have hy2_bd : Tendsto (fun x : ℝ ↦ (jacobiNonprincipalNeg α β x : ℂ) *
        ((1 + x : ℝ) : ℂ) ^ (β : ℂ)) (nhdsWithin (-1) (Set.Ioi (-1)))
        (𝓝 (((2 : ℝ) ^ (-α - 1) * β⁻¹ : ℝ) : ℂ)) := by
      have hre := (Complex.continuous_re.tendsto 1).comp
        (tendsto_cpow_mul_jacobiY2Neg α hz0 0)
      have hr : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ (-α - 1) * β⁻¹ *
          (((1 + x : ℝ) : ℂ) ^ (β : ℂ) * jacobiY2Neg α β 0 x).re)
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 ((2 : ℝ) ^ (-α - 1) * β⁻¹)) := by
        simpa only [Complex.one_re, mul_one, Function.comp_apply] using
          hre.const_mul ((2 : ℝ) ^ (-α - 1) * β⁻¹)
      refine ((Complex.continuous_ofReal.tendsto _).comp hr).congr' ?_
      filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
      dsimp only [Function.comp_apply]
      rw [jacobiNonprincipalNeg_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hβ_nn.not_gt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hz0, ite_eq_left_iff.mpr fun h ↦ absurd hβ_lt h,
        jacobiY2Neg_zero_eq_ofReal_re α β hx, ← Complex.ofReal_cpow (by linarith [hx.1]),
        Complex.re_ofReal_mul, Complex.ofReal_re]; push_cast; ring
    have hrem : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) *
        (((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * deriv y x))
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      simpa only [zero_mul] using tendsto_one_add_complex_zero.mul h1x
    have hmul : Tendsto (fun x : ℝ ↦ ((jacobiNonprincipalNeg α β x : ℂ) *
        ((1 + x : ℝ) : ℂ) ^ (β : ℂ)) * (((1 + x : ℝ) : ℂ) *
        (((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * deriv y x)))
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      simpa only [mul_zero] using hy2_bd.mul hrem
    refine hmul.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
    have hca : ((1 + x : ℝ) : ℂ) ^ (β : ℂ) * ((1 + x : ℝ) : ℂ) =
        ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) := by
      rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (by linarith [hx.1])), Complex.cpow_one]
    rw [jacobiP_ofReal_Ioo α β hx]
    linear_combination
      (jacobiNonprincipalNeg α β x : ℂ) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * deriv y x * hca
/-- Left-endpoint generalized boundary value of `jacobiY1Neg α β z` at `x = -1`:
`1` for `β ∈ (-1, 0)` and `0` for `β ∈ [0, 1)`. -/
theorem tendsto_jacobiWronskIntegrandNeg_jacobiY1Neg (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) : Tendsto (jacobiWronskIntegrandNeg α β (jacobiY1Neg α β z))
    (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (if β < 0 then 1 else 0)) := by
  have hy1 := tendsto_jacobiY1Neg_neg_one α β z
  have hpdy : Tendsto (fun x : ℝ ↦ (jacobiP α β x : ℂ) * deriv (jacobiY1Neg α β z) x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_jacobiP_neg_one α hβ.1).mul (tendsto_deriv_jacobiY1Neg_neg_one α β z)
  by_cases hβ0 : β < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h]
    have hsub := ((tendsto_const_nhds (x := (1 : ℂ)).mul hy1).sub
      ((tendsto_jacobiPrincipalNeg_zero α hβ0).mul hpdy))
    rw [one_mul, zero_mul, sub_zero] at hsub; refine hsub.congr fun x ↦ ?_
    rw [jacobiWronskIntegrandNeg_apply, jacobiPrincipalNegQuasi_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h, Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0]
    have hsub := ((tendsto_const_nhds (x := (0 : ℂ)).mul hy1).sub
      (tendsto_const_nhds (x := (1 : ℂ)).mul hpdy))
    rw [zero_mul, one_mul, sub_zero] at hsub; refine hsub.congr fun x ↦ ?_
    simp only [jacobiWronskIntegrandNeg_apply, jacobiPrincipalNegQuasi_apply,
      jacobiPrincipalNeg_apply, hβ0, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one]
/-- Left-endpoint generalized derivative of `jacobiY1Neg α β z` at `x = -1`:
`0` for `β ∈ (-1, 0)` and `1` for `β ∈ [0, 1)`. -/
theorem tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY1Neg (α : ℝ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) : Tendsto (jacobiWronskPrimeIntegrandNeg α β (jacobiY1Neg α
    β z)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (if β < 0 then 0 else 1)) := by
  have hy1 := tendsto_jacobiY1Neg_neg_one α β z
  by_cases hβ0 : β < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h]
    have hpdy : Tendsto (fun x : ℝ ↦ (jacobiP α β x : ℂ) * deriv (jacobiY1Neg α β z) x)
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      simpa only [zero_mul] using
        (tendsto_jacobiP_neg_one α hβ.1).mul (tendsto_deriv_jacobiY1Neg_neg_one α β z)
    have hsub := ((tendsto_const_nhds (x := (1 : ℂ)).mul hpdy).sub
      (tendsto_const_nhds (x := (0 : ℂ)).mul hy1))
    rw [one_mul, zero_mul, sub_zero] at hsub; refine hsub.congr fun x ↦ ?_
    simp only [jacobiWronskPrimeIntegrandNeg_apply, jacobiNonprincipalNeg_apply,
      jacobiNonprincipalNegQuasi_apply, hβ0, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0]; have hβ_nn : 0 ≤ β := not_lt.mp hβ0
    have hsub := tendsto_jacobiNonprincipalNeg_mul_jacobiP α hβ_nn hβ.2 (jacobiY1Neg α β z)
      (tendsto_deriv_jacobiY1Neg_neg_one α β z)
    have htail : Tendsto (fun x : ℝ ↦ -(jacobiNonprincipalNegQuasi α β x : ℂ) *
        jacobiY1Neg α β z x) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
      refine hy1.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
      rw [jacobiNonprincipalNegQuasi_eq_neg_one α hβ_nn hx, Complex.ofReal_neg, Complex.ofReal_one,
        neg_neg, one_mul]
    have hadd := hsub.add htail; rw [zero_add] at hadd
    refine hadd.congr fun x ↦ ?_; rw [jacobiWronskPrimeIntegrandNeg_apply]; ring
/-- Left-endpoint generalized boundary value of `jacobiY2ZeroNeg α z` at `x = -1`: `-2^(α + 1)`. -/
theorem tendsto_jacobiWronskIntegrandNeg_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) :
    Tendsto (jacobiWronskIntegrandNeg α 0 (jacobiY2ZeroNeg α z))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (-((2 : ℂ) ^ ((α : ℂ) + 1)))) := by
  refine (tendsto_jacobiP_mul_deriv_jacobiY2ZeroNeg α z).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp only [jacobiWronskIntegrandNeg_apply, jacobiPrincipalNegQuasi_apply,
    jacobiPrincipalNeg_apply, lt_irrefl, ↓reduceIte, Complex.ofReal_zero, zero_mul, zero_sub,
    Complex.ofReal_one, one_mul]
/-- Left-endpoint generalized derivative of `jacobiY2ZeroNeg α z` at `x = -1`: `0`. -/
theorem tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandNeg α 0 (jacobiY2ZeroNeg α z))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hy2 := tendsto_jacobiP_mul_deriv_jacobiY2ZeroNeg α z
  let a := jacobiParamA α 0 (jacobiSigma α 0 z); let b := jacobiParamA α 0 (-jacobiSigma α 0 z)
  let a0 := jacobiParamA α 0 (jacobiSigma α 0 0); let b0 := jacobiParamA α 0 (-jacobiSigma α 0 0)
  have hdiff_log : Tendsto (fun x : ℝ ↦ jacobiY2ZeroNeg α z x - (Real.log ((1 + x) / 2) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
    (tendsto_hgW20Ln_sub_log a b).congr fun x ↦ by rw [jacobiY2ZeroNeg_apply]
  have hdiff_log0 : Tendsto (fun x : ℝ ↦ (jacobiY2ZeroNeg α 0 x).re - Real.log ((1 + x) / 2))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hre := (Complex.continuous_re.tendsto 0).comp (tendsto_hgW20Ln_sub_log a0 b0)
    rw [Complex.zero_re] at hre; refine hre.congr fun x ↦ ?_
    dsimp only [Function.comp_apply]; rw [Complex.sub_re, Complex.ofReal_re, jacobiY2ZeroNeg_apply]
  have hW : ∀ᶠ x : ℝ in nhdsWithin (-1) (Set.Ioi (-1)),
      1 - (2 : ℂ) ^ (-((α : ℂ) + 1)) * ((jacobiP α 0 x : ℂ) * deriv (jacobiY2ZeroNeg α z) x) =
        ((jacobiY1Neg α 0 z x)⁻¹ * (((2 : ℂ) ^ (-((α : ℂ) + 1)) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) +
          1) * deriv (jacobiY1Neg α 0 z) x) * ((1 + x : ℝ) : ℂ) * (-jacobiY2ZeroNeg α z x)) +
          (1 - (jacobiY1Neg α 0 z x)⁻¹)) := by
    filter_upwards [eventually_Ioo_nhdsWithin_neg_one,
      (tendsto_jacobiY1Neg_neg_one α 0 z).eventually (isOpen_ne.mem_nhds one_ne_zero)]
      with x hx hy1_ne
    have hW := wronskian_jacobiY1Neg_jacobiY2ZeroNeg α z hx
    have h2p : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1) = 1 := by
      rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
    rw [jacobiP_ofReal_Ioo α 0 hx, Complex.ofReal_zero, zero_add, Complex.cpow_one]
    field_simp [hy1_ne]; linear_combination -(2 : ℂ) ^ (-((α : ℂ) + 1)) * hW - h2p
  have hpart1 : Tendsto (fun x : ℝ ↦ (Real.log ((1 + x) / 2) : ℂ) * ((jacobiY1Neg α 0 z x)⁻¹ *
      (((2 : ℂ) ^ (-((α : ℂ) + 1)) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) *
        deriv (jacobiY1Neg α 0 z) x) * ((1 + x : ℝ) : ℂ) * (-jacobiY2ZeroNeg α z x))))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hlog_sq : Tendsto (fun x : ℝ ↦ (Real.log ((1 + x) / 2)) ^ 2 * (1 + x))
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      have hinv : Tendsto (fun t : ℝ ↦ (Real.log t) ^ 2 * t)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have h0 := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).pow
          (by norm_num : 0 < 2)).tendsto_div_nhds_zero
        refine (h0.comp tendsto_inv_nhdsGT_zero).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht; dsimp only [Function.comp_apply]
        rw [Real.log_inv, neg_sq, ← Real.rpow_natCast (t⁻¹ ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (inv_nonneg.mpr ht.le), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
          Real.rpow_one, div_inv_eq_mul]
      have hm := (hinv.comp tendsto_half_one_add_nhdsWithin_neg_one).const_mul (2 : ℝ)
      rw [mul_zero] at hm; exact hm.congr fun x ↦ by dsimp only [Function.comp_def]; ring
    have hmul : Tendsto (fun x : ℝ ↦ (Real.log ((1 + x) / 2) : ℂ) * ((1 + x : ℝ) : ℂ) *
        jacobiY2ZeroNeg α z x) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      have hc := (Complex.continuous_ofReal.tendsto 0).comp hlog_sq; rw [Complex.ofReal_zero] at hc
      have hprod := hc.mul (tendsto_hgW20Ln_div_log a b); rw [zero_mul] at hprod
      refine hprod.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
      have hlog_ne : (Real.log ((1 + x) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
        (Real.log_ne_zero_of_pos_of_ne_one (by linarith [hx.1]) (by linarith [hx.2]))
      dsimp only [Function.comp_apply]; rw [jacobiY2ZeroNeg_apply]; push_cast
      field_simp [hlog_ne]; ring
    have hdy1 : Tendsto (deriv (jacobiY1Neg α 0 z)) (nhdsWithin (-1) (Set.Ioi (-1)))
        (𝓝 ((1 / 2 : ℂ) * deriv (ordinaryHypergeometric a b 1) 0)) := by
      simpa only [Complex.ofReal_zero, add_zero] using tendsto_deriv_jacobiY1Neg_neg_one α 0 z
    have hcoeff := ((tendsto_jacobiY1Neg_neg_one α 0 z).inv₀ one_ne_zero).mul
      ((tendsto_const_nhds (x := (2 : ℂ) ^ (-((α : ℂ) + 1))).mul
        (tendsto_one_sub_cpow_add_one α)).mul hdy1)
    have hprod := (hcoeff.mul hmul).neg; rw [mul_zero, neg_zero] at hprod
    exact hprod.congr fun x ↦ by ring
  have hpart2 : Tendsto (fun x : ℝ ↦ (Real.log ((1 + x) / 2) : ℂ) *
      (1 - (jacobiY1Neg α 0 z x)⁻¹)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have h_eq : (fun x : ℝ ↦ (1 + x : ℝ)⁻¹ * (1 + x : ℝ)) =ᶠ[
        nhdsWithin (-1) (Set.Ioi (-1))] fun _ ↦ (1 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      exact inv_mul_cancel₀ (by linarith [mem_Ioi.mp hx])
    have h_oR : (fun x : ℝ ↦ (Real.log ((1 + x) / 2) : ℂ) * (1 - (jacobiY1Neg α 0 z x)⁻¹))
        =o[nhdsWithin (-1) (Set.Ioi (-1))] fun _ : ℝ ↦ (1 : ℝ) :=
      (isLittleO_log_half_one_add.mul_isBigO (isBigO_one_sub_inv_jacobiY1Neg α 0 z)).congr'
        (Eventually.of_forall fun _ ↦ rfl) h_eq
    have h_oC : (fun x : ℝ ↦ (Real.log ((1 + x) / 2) : ℂ) * (1 - (jacobiY1Neg α 0 z x)⁻¹))
        =o[nhdsWithin (-1) (Set.Ioi (-1))] fun _ : ℝ ↦ (1 : ℂ) := h_oR.trans_isBigO
      (IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by rw [norm_one, norm_one, one_mul]))
    simpa only [div_one] using h_oC.tendsto_div_nhds_zero
  have hcancel : Tendsto (fun x : ℝ ↦ -(2 : ℂ) ^ (-((α : ℂ) + 1)) * (Real.log ((1 + x) / 2) : ℂ) *
      ((jacobiP α 0 x : ℂ) * deriv (jacobiY2ZeroNeg α z) x) + (Real.log ((1 + x) / 2) : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hsum := hpart1.add hpart2; rw [add_zero] at hsum; refine hsum.congr' ?_
    filter_upwards [hW] with x hx
    rw [show -(2 : ℂ) ^ (-((α : ℂ) + 1)) * (Real.log ((1 + x) / 2) : ℂ) * ((jacobiP α 0 x : ℂ) *
      deriv (jacobiY2ZeroNeg α z) x) + (Real.log ((1 + x) / 2) : ℂ) = (Real.log ((1 + x) / 2) : ℂ)
      * (1 - (2 : ℂ) ^ (-((α : ℂ) + 1)) * ((jacobiP α 0 x : ℂ) * deriv (jacobiY2ZeroNeg α z) x))
      by ring, hx, mul_add]
  have hfirst : Tendsto (fun x : ℝ ↦
      (-(((2 : ℝ) ^ (-α - 1) : ℝ) : ℂ) * ((jacobiY2ZeroNeg α 0 x).re - Real.log ((1 + x) / 2))) *
        ((jacobiP α 0 x : ℂ) * deriv (jacobiY2ZeroNeg α z) x))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have hc := (((Complex.continuous_ofReal.tendsto 0).comp hdiff_log0).const_mul
      (-(((2 : ℝ) ^ (-α - 1) : ℝ) : ℂ))); rw [Complex.ofReal_zero, mul_zero] at hc
    simpa only [zero_mul] using
      (hc.congr fun x ↦ by dsimp only [Function.comp_apply]; push_cast; ring).mul hy2
  have htot := (hfirst.add hdiff_log).add hcancel; rw [add_zero, add_zero] at htot
  refine htot.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
  rw [jacobiWronskPrimeIntegrandNeg_apply, jacobiNonprincipalNegQuasi_eq_neg_one α le_rfl hx,
    jacobiNonprincipalNeg_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_cpow two_pos.le, Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_one,
    show -(α : ℂ) - (1 : ℂ) = -((α : ℂ) + 1) by ring]; ring
/-- Left-endpoint generalized boundary value of `jacobiY2Neg α β z` at `x = -1`:
`0` for `β ∈ (-1, 0)`, `-2^(α + 1)` for `β = 0`, and `β * 2^(α + 1)` for `β ∈ (0, 1)`. -/
theorem tendsto_jacobiWronskIntegrandNeg_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) : Tendsto (jacobiWronskIntegrandNeg α β (jacobiY2Neg α β z)) (nhdsWithin (-1)
    (Set.Ioi (-1))) (𝓝 (if β < 0 then (0 : ℂ) else if β = 0 then -((2 : ℂ) ^ ((α : ℂ) + 1)) else
    (β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1))) := by
  by_cases hβ0 : β < 0
  · have hz0 : β ≠ 0 := hβ0.ne; rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h]
    have hy2_0 : Tendsto (jacobiY2Neg α β z) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      have hr := (tendsto_rpow_nhdsGT_zero (by linarith : 0 < -β)).comp
        tendsto_one_add_nhdsWithin_neg_one
      have hp : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        have hc := (Complex.continuous_ofReal.tendsto 0).comp hr; rw [Complex.ofReal_zero] at hc
        refine hc.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
        dsimp only [Function.comp_apply]; rw [Complex.ofReal_cpow (by linarith [hx.1]),
          Complex.ofReal_neg]
      have hmul := hp.mul (tendsto_hgW10_zero (jacobiParamA α (-β) (jacobiSigma α β z))
        (jacobiParamA α (-β) (-jacobiSigma α β z)) (1 - (β : ℂ)))
      rw [zero_mul] at hmul; refine hmul.congr' ?_; filter_upwards [self_mem_nhdsWithin] with x _
      rw [jacobiY2Neg_of_ne_zero hz0, hgW10_apply]
    have hsub := (tendsto_const_nhds (x := (1 : ℂ)).mul hy2_0).sub
      ((tendsto_jacobiPrincipalNeg_zero α hβ0).mul (tendsto_jacobiP_mul_deriv_jacobiY2Neg α hz0 hβ
      z))
    rw [one_mul, zero_mul, sub_zero] at hsub; refine hsub.congr fun x ↦ ?_
    rw [jacobiWronskIntegrandNeg_apply, jacobiPrincipalNegQuasi_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h, Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0]
    by_cases hz0 : β = 0
    · subst hz0; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine (tendsto_jacobiWronskIntegrandNeg_jacobiY2ZeroNeg α z).congr fun x ↦ ?_
      rw [show jacobiY2Neg α 0 z = jacobiY2ZeroNeg α z from funext (jacobiY2Neg_zero α z)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz0]
      have hneg := (tendsto_jacobiP_mul_deriv_jacobiY2Neg α hz0 hβ z).neg
      rw [neg_mul, neg_neg] at hneg; refine hneg.congr fun x ↦ ?_
      simp only [jacobiWronskIntegrandNeg_apply, jacobiPrincipalNegQuasi_apply,
        jacobiPrincipalNeg_apply, hβ0, ↓reduceIte, Complex.ofReal_zero, zero_mul, zero_sub,
        Complex.ofReal_one, one_mul]
/-- Left-endpoint generalized derivative of `jacobiY2Neg α β z` at `x = -1`:
`-β * 2^(α + 1)` for `β ∈ (-1, 0)` and `0` for `β ∈ [0, 1)`. -/
theorem tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    (z : ℂ) : Tendsto (jacobiWronskPrimeIntegrandNeg α β (jacobiY2Neg α β z)) (nhdsWithin (-1)
    (Set.Ioi (-1))) (𝓝 (if β < 0 then -(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) else 0)) := by
  by_cases hβ0 : β < 0
  · have hz0 : β ≠ 0 := hβ0.ne; rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h]
    refine (tendsto_jacobiP_mul_deriv_jacobiY2Neg α hz0 hβ z).congr fun x ↦ ?_
    rw [jacobiWronskPrimeIntegrandNeg_apply, jacobiNonprincipalNeg_apply,
      jacobiNonprincipalNegQuasi_apply, ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h,
      ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h, Complex.ofReal_one, one_mul, Complex.ofReal_zero,
      zero_mul, sub_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0]
    by_cases hz0 : β = 0
    · subst hz0; refine (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2ZeroNeg α z).congr fun x ↦ ?_
      rw [show jacobiY2Neg α 0 z = jacobiY2ZeroNeg α z from funext (jacobiY2Neg_zero α z)]
    · have hβ_pos : 0 < β := lt_of_le_of_ne (not_lt.mp hβ0) (Ne.symm hz0)
      have hy2 := tendsto_jacobiP_mul_deriv_jacobiY2Neg α hz0 hβ z
      let a := jacobiParamA α (-β) (jacobiSigma α β z)
      let b := jacobiParamA α (-β) (-jacobiSigma α β z)
      let a0 := jacobiParamA α (-β) (jacobiSigma α β 0)
      let b0 := jacobiParamA α (-β) (-jacobiSigma α β 0)
      have hpow_O : (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ))) =O[nhdsWithin (-1) (Set.Ioi
          (-1))] fun x : ℝ ↦ (1 + x : ℝ) ^ (-β) := IsBigO.of_bound 1 (by
        filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
        rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (by linarith [hx.1]), Complex.norm_real,
          one_mul])
      have hrem_z : Tendsto (fun x : ℝ ↦ jacobiY2Neg α β z x - ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
        ((hpow_O.mul (isBigO_hgW10_sub_one a b (1 - (β : ℂ)))).trans_tendsto
          (tendsto_one_add_rpow_sub_one hβ.2)).congr' (by
            filter_upwards [self_mem_nhdsWithin] with x _
            rw [jacobiY2Neg_of_ne_zero hz0, hgW10_apply]; ring)
      have hrem_0 : Tendsto (fun x : ℝ ↦ (((2 : ℝ) ^ (-α - 1) * β⁻¹ : ℝ) : ℂ) *
          (((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
            (((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2)).re - 1 : ℝ) : ℂ)) *
            ((jacobiP α β x : ℂ) * deriv (jacobiY2Neg α β z) x))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        have hco : (fun x : ℝ ↦ (((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2)).re - 1 : ℝ) : ℂ))
            =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
          refine (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans
            (isBigO_hgW10_sub_one a0 b0 (1 - (β : ℂ)))
          rw [Complex.norm_real, one_mul, ← Complex.one_re, ← Complex.sub_re]
          exact Complex.abs_re_le_norm _
        have h0_t : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
            (((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2)).re - 1 : ℝ) : ℂ))
            (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
          (hpow_O.mul hco).trans_tendsto (tendsto_one_add_rpow_sub_one hβ.2)
        simpa only [mul_zero, zero_mul] using ((tendsto_const_nhds (x := (((2 : ℝ) ^ (-α - 1) * β⁻¹
          : ℝ) : ℂ))).mul h0_t).mul hy2
      have hW : ∀ᶠ x : ℝ in nhdsWithin (-1) (Set.Ioi (-1)),
          1 + (((2 : ℝ) ^ (-α - 1) * β⁻¹ : ℝ) : ℂ) *
            ((jacobiP α β x : ℂ) * deriv (jacobiY2Neg α β z) x) =
            (1 - (jacobiY1Neg α β z x)⁻¹) + (jacobiY1Neg α β z x)⁻¹ *
              ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) *
                ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * deriv (jacobiY1Neg α β z) x * jacobiY2Neg α
                β z x) := by
        filter_upwards [eventually_Ioo_nhdsWithin_neg_one,
          (tendsto_jacobiY1Neg_neg_one α β z).eventually (isOpen_ne.mem_nhds one_ne_zero)]
          with x hx hy1_ne
        have hW := wronskian_jacobiY1Neg_jacobiY2Neg α hz0
          (fun n ↦ by linarith [hβ.1, Nat.cast_nonneg (α := ℝ) n])
          (fun n ↦ by linarith [hβ.2, Nat.cast_nonneg (α := ℝ) n]) z hx
        have h2p : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1) = 1 := by
          rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
        have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0
        have hc : (((2 : ℝ) ^ (-α - 1) * β⁻¹ : ℝ) : ℂ) =
            (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ := by
          rw [Complex.ofReal_mul, Complex.ofReal_cpow two_pos.le, Complex.ofReal_inv,
            Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one,
            show -(α : ℂ) - 1 = -((α : ℂ) + 1) by ring]
        rw [jacobiP_ofReal_Ioo α β hx, hc]
        have hW_div : ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
            deriv (jacobiY2Neg α β z) x = (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) + ((1 - x : ℝ) : ℂ)
            ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * deriv (jacobiY1Neg α β z) x *
            jacobiY2Neg α β z x) * (jacobiY1Neg α β z x)⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hy1_ne]; linear_combination hW
        rw [mul_assoc, hW_div]
        have h1 : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1)) =
            -1 := by
          calc _ = -(((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
                ((β : ℂ)⁻¹ * (β : ℂ))) := by ring
            _ = -1 := by rw [h2p, inv_mul_cancel₀ hβc, mul_one]
        linear_combination (jacobiY1Neg α β z x)⁻¹ * h1
      have hp1 : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
          (1 - (jacobiY1Neg α β z x)⁻¹)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
        (hpow_O.mul (isBigO_one_sub_inv_jacobiY1Neg α β z)).trans_tendsto
          (tendsto_one_add_rpow_sub_one hβ.2)
      have hp2 : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
          ((jacobiY1Neg α β z x)⁻¹ * ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
            ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) *
              deriv (jacobiY1Neg α β z) x * jacobiY2Neg α β z x)))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        have h12 := (((tendsto_jacobiY1Neg_neg_one α β z).inv₀ one_ne_zero).mul
          ((tendsto_const_nhds (x := (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹)).mul
            (tendsto_one_sub_cpow_add_one α))).mul
          ((tendsto_deriv_jacobiY1Neg_neg_one α β z).mul (tendsto_cpow_mul_jacobiY2Neg α hz0 z))
        have hpow_1 : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
            ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)))
            (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
          have hc := (Complex.continuous_ofReal.tendsto 0).comp ((tendsto_rpow_nhdsGT_zero (by
            linarith [hβ.2] : 0 < 1 - β)).comp tendsto_one_add_nhdsWithin_neg_one)
          rw [Complex.ofReal_zero] at hc; refine hc.congr' ?_
          filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
          have hx1 : 0 < 1 + x := by linarith [hx.1]
          have hx1_ne : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx1.ne'
          dsimp only [Function.comp_apply]
          rw [Complex.ofReal_cpow hx1.le, mul_assoc, ← Complex.cpow_add _ _ hx1_ne,
            ← Complex.cpow_add _ _ hx1_ne]; push_cast; ring_nf
        have hmul0 := h12.mul hpow_1; rw [mul_zero] at hmul0; refine hmul0.congr' ?_
        filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
        have hx1_ne : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
        have hp_one : ((1 + x : ℝ) : ℂ) ^ (β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) = 1 := by
          rw [← Complex.cpow_add _ _ hx1_ne, add_neg_cancel, Complex.cpow_zero]
        linear_combination ((jacobiY1Neg α β z x)⁻¹ * (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
          ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * deriv (jacobiY1Neg α β z) x * jacobiY2Neg α β z x
          * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ))) * hp_one
      have hcancel : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * (1 + (((2 : ℝ) ^
          (-α - 1) * β⁻¹ : ℝ) : ℂ) * ((jacobiP α β x : ℂ) * deriv (jacobiY2Neg α β z) x)))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        have hsum := hp1.add hp2; rw [add_zero] at hsum; refine hsum.congr' ?_
        filter_upwards [hW] with x hx; rw [hx]; ring
      have hsum := (hrem_0.add hrem_z).add hcancel; rw [add_zero, add_zero] at hsum
      refine hsum.congr' ?_; filter_upwards [eventually_Ioo_nhdsWithin_neg_one] with x hx
      have hpow_re : ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) = (((1 + x) ^ (-β) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by linarith [hx.1]), Complex.ofReal_neg]
      have hre_val : (((jacobiY2Neg α β 0 x).re : ℂ)) = ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
          ((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2)).re : ℂ) := by
        rw [jacobiY2Neg_of_ne_zero hz0, ← hgW10_apply, hpow_re, Complex.re_ofReal_mul,
          Complex.ofReal_mul]
      rw [jacobiWronskPrimeIntegrandNeg_apply,
        jacobiNonprincipalNegQuasi_eq_neg_one α hβ_pos.le hx, jacobiNonprincipalNeg_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hβ0, ite_eq_right_iff.mpr fun h ↦ absurd h hz0,
        ite_eq_left_iff.mpr fun h ↦ absurd hβ.2 h, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_one, hre_val,
        jacobiY2Neg_of_ne_zero hz0, hgW10_apply, Complex.ofReal_mul]; ring

/-- Uniqueness evaluation for left-endpoint generalized boundary values of `jacobiY1Neg`. -/
theorem jacobiWronskTildeNeg_jacobiY1Neg (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildeNeg α β (jacobiY1Neg α β z) = if β < 0 then 1 else 0 :=
  jacobiWronskTildeNeg_eq_of_tendsto (tendsto_jacobiWronskIntegrandNeg_jacobiY1Neg α hβ z)
/-- Uniqueness evaluation for left-endpoint generalized derivative of `jacobiY1Neg`. -/
theorem jacobiWronskTildePrimeNeg_jacobiY1Neg (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ)
    : jacobiWronskTildePrimeNeg α β (jacobiY1Neg α β z) = if β < 0 then 0 else 1 :=
  jacobiWronskTildePrimeNeg_eq_of_tendsto (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY1Neg α hβ z)
/-- Uniqueness evaluation for left-endpoint generalized boundary value of `jacobiY2ZeroNeg`. -/
theorem jacobiWronskTildeNeg_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) :
    jacobiWronskTildeNeg α 0 (jacobiY2ZeroNeg α z) = -((2 : ℂ) ^ ((α : ℂ) + 1)) :=
  jacobiWronskTildeNeg_eq_of_tendsto (tendsto_jacobiWronskIntegrandNeg_jacobiY2ZeroNeg α z)
/-- Uniqueness evaluation for left-endpoint generalized derivative of `jacobiY2ZeroNeg`. -/
theorem jacobiWronskTildePrimeNeg_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) :
    jacobiWronskTildePrimeNeg α 0 (jacobiY2ZeroNeg α z) = 0 :=
  jacobiWronskTildePrimeNeg_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2ZeroNeg α z)
/-- Uniqueness evaluation for left-endpoint generalized boundary value of `jacobiY2Neg`. -/
theorem jacobiWronskTildeNeg_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ) :
    jacobiWronskTildeNeg α β (jacobiY2Neg α β z) =
      if β < 0 then (0 : ℂ) else if β = 0 then -((2 : ℂ) ^ ((α : ℂ) + 1)) else
        (β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) :=
  jacobiWronskTildeNeg_eq_of_tendsto (tendsto_jacobiWronskIntegrandNeg_jacobiY2Neg α hβ z)
/-- Uniqueness evaluation for left-endpoint generalized derivative of `jacobiY2Neg`. -/
theorem jacobiWronskTildePrimeNeg_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (z : ℂ)
    : jacobiWronskTildePrimeNeg α β (jacobiY2Neg α β z) =
      if β < 0 then -(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) else 0 :=
  jacobiWronskTildePrimeNeg_eq_of_tendsto (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2Neg α hβ z)
/-- Right-endpoint generalized boundary value of `jacobiY1Pos α β z` at `x = +1`. -/
theorem tendsto_jacobiWronskIntegrandPos_jacobiY1Pos {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ)
    (z : ℂ) : Tendsto (jacobiWronskIntegrandPos α β (jacobiY1Pos α β z))
    (nhdsWithin 1 (Set.Iio 1)) (𝓝 (if α < 0 then (1 : ℂ) else 0)) := by
  have hcomp := tendsto_jacobiWronskIntegrandPos_comp_neg (α := α) (β := β)
    (tendsto_jacobiWronskIntegrandNeg_jacobiY1Neg β hα z)
  rw [show (fun t ↦ jacobiY1Neg β α z (-t)) = jacobiY1Pos α β z from
    funext fun t ↦ (jacobiY1Pos_eq_jacobiY1Neg α β z t).symm] at hcomp
  convert hcomp using 2; split_ifs <;> ring
/-- Right-endpoint generalized derivative of `jacobiY1Pos α β z` at `x = +1`. -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Pos {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (β : ℝ) (z : ℂ) : Tendsto (jacobiWronskPrimeIntegrandPos α β (jacobiY1Pos α β z))
    (nhdsWithin 1 (Set.Iio 1)) (𝓝 (if α < 0 then (0 : ℂ) else 1)) := by
  have hcomp := tendsto_jacobiWronskPrimeIntegrandPos_comp_neg (α := α) (β := β)
    (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY1Neg β hα z)
  rw [show (fun t ↦ jacobiY1Neg β α z (-t)) = jacobiY1Pos α β z from
    funext fun t ↦ (jacobiY1Pos_eq_jacobiY1Neg α β z t).symm] at hcomp
  convert hcomp using 2; split_ifs <;> ring
/-- Right-endpoint generalized boundary value of `jacobiY2ZeroPos β z` at `x = +1`. -/
theorem tendsto_jacobiWronskIntegrandPos_jacobiY2ZeroPos (β : ℝ) (z : ℂ) :
    Tendsto (jacobiWronskIntegrandPos 0 β (jacobiY2ZeroPos β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 ((2 : ℂ) ^ ((β : ℂ) + 1))) := by
  have hcomp := tendsto_jacobiWronskIntegrandPos_comp_neg (α := 0) (β := β)
    (tendsto_jacobiWronskIntegrandNeg_jacobiY2ZeroNeg β z)
  rwa [show (fun t ↦ jacobiY2ZeroNeg β z (-t)) = jacobiY2ZeroPos β z from
    funext fun t ↦ (jacobiY2ZeroPos_eq_jacobiY2ZeroNeg β z t).symm,
    ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0), neg_one_mul, neg_neg] at hcomp
/-- Right-endpoint generalized derivative of `jacobiY2ZeroPos β z` at `x = +1`. -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2ZeroPos (β : ℝ) (z : ℂ) :
    Tendsto (jacobiWronskPrimeIntegrandPos 0 β (jacobiY2ZeroPos β z)) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 0) := by
  have hcomp := tendsto_jacobiWronskPrimeIntegrandPos_comp_neg (α := 0) (β := β)
    (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2ZeroNeg β z)
  rwa [show (fun t ↦ jacobiY2ZeroNeg β z (-t)) = jacobiY2ZeroPos β z from
    funext fun t ↦ (jacobiY2ZeroPos_eq_jacobiY2ZeroNeg β z t).symm, mul_zero] at hcomp
/-- Right-endpoint generalized boundary value of `jacobiY2Pos α β z` at `x = +1`. -/
theorem tendsto_jacobiWronskIntegrandPos_jacobiY2Pos {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ)
    (z : ℂ) : Tendsto (jacobiWronskIntegrandPos α β (jacobiY2Pos α β z))
    (nhdsWithin 1 (Set.Iio 1)) (𝓝 (if α < 0 then (0 : ℂ) else if α = 0 then
    (2 : ℂ) ^ ((β : ℂ) + 1) else -(α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1))) := by
  have hcomp := tendsto_jacobiWronskIntegrandPos_comp_neg (α := α) (β := β)
    (tendsto_jacobiWronskIntegrandNeg_jacobiY2Neg β hα z)
  rw [show (fun t ↦ jacobiY2Neg β α z (-t)) = jacobiY2Pos α β z from
    funext fun t ↦ (jacobiY2Pos_eq_jacobiY2Neg α β z t).symm] at hcomp
  convert hcomp using 2; split_ifs <;> ring
/-- Right-endpoint generalized derivative of `jacobiY2Pos α β z` at `x = +1`. -/
theorem tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2Pos {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1)
    (β : ℝ) (z : ℂ) : Tendsto (jacobiWronskPrimeIntegrandPos α β (jacobiY2Pos α β z))
    (nhdsWithin 1 (Set.Iio 1))
    (𝓝 (if α < 0 then (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1) else 0)) := by
  have hcomp := tendsto_jacobiWronskPrimeIntegrandPos_comp_neg (α := α) (β := β)
    (tendsto_jacobiWronskPrimeIntegrandNeg_jacobiY2Neg β hα z)
  rw [show (fun t ↦ jacobiY2Neg β α z (-t)) = jacobiY2Pos α β z from
    funext fun t ↦ (jacobiY2Pos_eq_jacobiY2Neg α β z t).symm] at hcomp
  convert hcomp using 2; split_ifs <;> ring
/-- Right-endpoint generalized boundary value `jacobiWronskTildePos` of `jacobiY1Pos`. -/
theorem jacobiWronskTildePos_jacobiY1Pos {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (z : ℂ) :
    jacobiWronskTildePos α β (jacobiY1Pos α β z) = if α < 0 then 1 else 0 :=
  jacobiWronskTildePos_eq_of_tendsto (tendsto_jacobiWronskIntegrandPos_jacobiY1Pos hα β z)
/-- Right-endpoint generalized derivative `jacobiWronskTildePrimePos` of `jacobiY1Pos`. -/
theorem jacobiWronskTildePrimePos_jacobiY1Pos {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (z : ℂ) :
    jacobiWronskTildePrimePos α β (jacobiY1Pos α β z) = if α < 0 then 0 else 1 :=
  jacobiWronskTildePrimePos_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY1Pos hα β z)
/-- Right-endpoint generalized boundary value `jacobiWronskTildePos` of `jacobiY2ZeroPos`. -/
theorem jacobiWronskTildePos_jacobiY2ZeroPos (β : ℝ) (z : ℂ) :
    jacobiWronskTildePos 0 β (jacobiY2ZeroPos β z) = (2 : ℂ) ^ ((β : ℂ) + 1) :=
  jacobiWronskTildePos_eq_of_tendsto (tendsto_jacobiWronskIntegrandPos_jacobiY2ZeroPos β z)
/-- Right-endpoint generalized derivative `jacobiWronskTildePrimePos` of `jacobiY2ZeroPos`. -/
theorem jacobiWronskTildePrimePos_jacobiY2ZeroPos (β : ℝ) (z : ℂ) :
    jacobiWronskTildePrimePos 0 β (jacobiY2ZeroPos β z) = 0 :=
  jacobiWronskTildePrimePos_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2ZeroPos β z)
/-- Right-endpoint generalized boundary value `jacobiWronskTildePos` of `jacobiY2Pos`. -/
theorem jacobiWronskTildePos_jacobiY2Pos {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (z : ℂ) :
    jacobiWronskTildePos α β (jacobiY2Pos α β z) =
      if α < 0 then (0 : ℂ) else if α = 0 then (2 : ℂ) ^ ((β : ℂ) + 1) else
        -(α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1) :=
  jacobiWronskTildePos_eq_of_tendsto (tendsto_jacobiWronskIntegrandPos_jacobiY2Pos hα β z)
/-- Right-endpoint generalized derivative `jacobiWronskTildePrimePos` of `jacobiY2Pos`. -/
theorem jacobiWronskTildePrimePos_jacobiY2Pos {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (z : ℂ) :
    jacobiWronskTildePrimePos α β (jacobiY2Pos α β z) =
      if α < 0 then (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1) else 0 :=
  jacobiWronskTildePrimePos_eq_of_tendsto (tendsto_jacobiWronskPrimeIntegrandPos_jacobiY2Pos hα β z)

end Papers.arxiv_2110_15913

end
