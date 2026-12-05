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

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Papers.arxiv_2110_15913.JacobiSymmetries
public import Papers.arxiv_2110_15913.OscillationTheory
public import Papers.arxiv_2110_15913.WeylAlternative

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Jacobi Sturm–Liouville Coefficients, Nonnegativity, `z = 0` Solutions, and Hilbert Basis

Jacobi Sturm–Liouville coefficients, operators, `C²` Carathéodory bridge, `T_{min,α,β} ≥ 0`,
`z = 0` endpoint `L²` classification, principal/nonprincipal pairs at `∓1`, and orthonormal Jacobi
`HilbertBasis` on `(-1, 1)` under standard Lean axioms.

## Source correspondence
* `main.tex` (`arXiv:2110.15913v1`), Section 5 (lines 1011–1103).

## Formalization notes
None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Polynomial Set
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap NNReal Real Topology

namespace Papers.arxiv_2110_15913
/-! ### 1. Jacobi Sturm–Liouville Coefficients, Operators, and `C²` Bridge -/
private lemma continuousOn_one_sub_mul_one_add_rpow (a b : ℝ) :
    ContinuousOn (fun t : ℝ ↦ (1 - t) ^ a * (1 + t) ^ b) (Set.Ioo (-1) 1) :=
  (((continuous_const.sub continuous_id).continuousOn (s := Set.Ioo (-1) 1)).rpow_const fun _ ht ↦
    Or.inl (sub_pos.mpr ht.2).ne').mul
    (((continuous_const.add continuous_id).continuousOn (s := Set.Ioo (-1) 1)).rpow_const
      fun t ht ↦ Or.inl (by change 1 + t ≠ 0; linarith [ht.1]))
/-- Principal Sturm–Liouville coefficient `p_{α,β}(x) = (1 - x)^(α + 1) * (1 + x)^(β + 1)`. -/
@[expose] def jacobiP (α β x : ℝ) : ℝ := (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1)
/-- Definitional unfolding of `jacobiP`. -/
theorem jacobiP_def (α β : ℝ) : jacobiP α β = fun x ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1) :=
  rfl
/-- Pointwise evaluation of `jacobiP`. -/
@[simp, grind =] theorem jacobiP_apply (α β x : ℝ) : jacobiP α β x = (1 - x) ^ (α + 1) * (1 + x)
  ^ (β + 1) := rfl
/-- Zero potential coefficient `q_{α,β}(x) = 0` for the Jacobi differential expression. -/
@[expose] def jacobiQ (_α _β _x : ℝ) : ℝ := 0
/-- Definitional unfolding of `jacobiQ`. -/
theorem jacobiQ_def (α β : ℝ) : jacobiQ α β = fun _ ↦ 0 := rfl
/-- Pointwise evaluation of `jacobiQ`. -/
@[simp, grind =] theorem jacobiQ_apply (α β x : ℝ) : jacobiQ α β x = 0 := rfl
/-- Weight coefficient `r_{α,β}(x) = (1 - x)^α * (1 + x)^β`. -/
@[expose] def jacobiR (α β x : ℝ) : ℝ := (1 - x) ^ α * (1 + x) ^ β
/-- Definitional unfolding of `jacobiR`. -/
theorem jacobiR_def (α β : ℝ) : jacobiR α β = fun x ↦ (1 - x) ^ α * (1 + x) ^ β := rfl
/-- Pointwise evaluation of `jacobiR`. -/
@[simp, grind =] theorem jacobiR_apply (α β x : ℝ) : jacobiR α β x = (1 - x) ^ α * (1 + x) ^ β :=
  rfl
/-- `jacobiR α β` coincides pointwise with `Polynomial.jacobiWeight α β`. -/
theorem jacobiR_eq_jacobiWeight (α β x : ℝ) : jacobiR α β x = Polynomial.jacobiWeight α β x :=
  (Polynomial.jacobiWeight_def α β x).symm
/-- Reflection symmetry `p_{α,β}(-x) = p_{β,α}(x)`. -/
theorem jacobiP_neg (α β x : ℝ) : jacobiP α β (-x) = jacobiP β α x := by
  simp only [jacobiP_apply, sub_neg_eq_add, ← sub_eq_add_neg]; ring
/-- Reflection symmetry `r_{α,β}(-x) = r_{β,α}(x)`. -/
theorem jacobiR_neg (α β x : ℝ) : jacobiR α β (-x) = jacobiR β α x := by
  simp only [jacobiR_apply, sub_neg_eq_add, ← sub_eq_add_neg]; ring
/-- Strict positivity of `jacobiP α β x` on `(-1, 1)`. -/
theorem jacobiP_pos (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : 0 < jacobiP α β x :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
    (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
/-- Nonzeroness of `jacobiP α β x` on `(-1, 1)`. -/
theorem jacobiP_ne_zero (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : jacobiP α β x ≠ 0 :=
  (jacobiP_pos α β hx).ne'
/-- Strict positivity of `jacobiR α β x` on `(-1, 1)`. -/
theorem jacobiR_pos (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : 0 < jacobiR α β x :=
  mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
    (Real.rpow_pos_of_pos (by linarith [hx.1]) _)
/-- Factorization `jacobiP α β x = (1 - x ^ 2) * jacobiR α β x` on `(-1, 1)`. -/
theorem jacobiP_eq_one_sub_sq_mul_jacobiR (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : jacobiP α
    β x = (1 - x ^ 2) * jacobiR α β x := by
  rw [jacobiP_apply, jacobiR_apply, Real.rpow_add_one (sub_pos.mpr hx.2).ne',
    Real.rpow_add_one (by linarith [hx.1])]; ring
/-- Continuity of `jacobiP α β` on `(-1, 1)`. -/
theorem continuousOn_jacobiP (α β : ℝ) : ContinuousOn (jacobiP α β) (Set.Ioo (-1) 1) :=
  continuousOn_one_sub_mul_one_add_rpow (α + 1) (β + 1)
/-- Continuity of `(jacobiP α β)⁻¹` on `(-1, 1)`. -/
theorem continuousOn_inv_jacobiP (α β : ℝ) : ContinuousOn (fun x ↦ (jacobiP α β x)⁻¹) (Set.Ioo
  (-1) 1) := (continuousOn_jacobiP α β).inv₀ fun _ hx ↦ jacobiP_ne_zero α β hx
/-- Continuity of `jacobiR α β` on `(-1, 1)`. -/
theorem continuousOn_jacobiR (α β : ℝ) : ContinuousOn (jacobiR α β) (Set.Ioo (-1) 1) :=
  continuousOn_one_sub_mul_one_add_rpow α β
/-- Verification of `Hypothesis2_1` for the Jacobi Sturm–Liouville coefficients on `(-1, 1)`. -/
theorem jacobiHyp2_1 (α β : ℝ) : Hypothesis2_1 ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β)
    (jacobiQ α β) (jacobiR α β) := by
  have hoo := openInterval_coe_coe (-1) 1; refine ⟨EReal.coe_lt_coe_iff.mpr (by norm_num),
    hoo ▸ (continuousOn_jacobiP α β).aestronglyMeasurable measurableSet_Ioo, ?_,
    hoo ▸ (continuousOn_jacobiR α β).locallyIntegrableOn measurableSet_Ioo, ?_,
    hoo ▸ (continuousOn_inv_jacobiP α β).locallyIntegrableOn measurableSet_Ioo,
    by rw [hoo, jacobiQ_def]; exact locallyIntegrableOn_const 0⟩
  · rw [hoo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using jacobiR_pos α β hx
  · rw [hoo]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using jacobiP_pos α β hx
/-- The weighted Jacobi Hilbert space `L²((-1, 1); r_{α,β} dx)`. -/
abbrev jacobiHilbert (α β : ℝ) : Type := SLHilbert ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR
  α β)
/-- Maximal Jacobi Sturm–Liouville operator `T_{max,α,β}` in `L²((-1, 1); r_{α,β} dx)`. -/
@[expose] def jacobiMaxOp (α β : ℝ) : jacobiHilbert α β →ₗ.[ℂ] jacobiHilbert α β := slMaxOp
  (jacobiHyp2_1 α β)
/-- Definitional unfolding of `jacobiMaxOp`. -/
theorem jacobiMaxOp_def (α β : ℝ) : jacobiMaxOp α β = slMaxOp (jacobiHyp2_1 α β) := rfl
/-- Preminimal Jacobi Sturm–Liouville operator `dotT_{min,α,β}` in `L²((-1, 1); r_{α,β} dx)`. -/
@[expose] def jacobiPreminOp (α β : ℝ) : jacobiHilbert α β →ₗ.[ℂ] jacobiHilbert α β := slPreminOp
  (jacobiHyp2_1 α β)
/-- Definitional unfolding of `jacobiPreminOp`. -/
theorem jacobiPreminOp_def (α β : ℝ) : jacobiPreminOp α β = slPreminOp (jacobiHyp2_1 α β) := rfl
/-- Minimal Jacobi Sturm–Liouville operator `T_{min,α,β}` in `L²((-1, 1); r_{α,β} dx)`. -/
@[expose] def jacobiMinOp (α β : ℝ) : jacobiHilbert α β →ₗ.[ℂ] jacobiHilbert α β := slMinOp
  (jacobiHyp2_1 α β)
/-- Definitional unfolding of `jacobiMinOp`. -/
theorem jacobiMinOp_def (α β : ℝ) : jacobiMinOp α β = slMinOp (jacobiHyp2_1 α β) := rfl
private lemma ac_sub_of_hasDerivAt_Icc {f g : ℝ → ℂ} {c d : ℝ} (hcd : c ≤ d) (hg : ContinuousOn g
    (Set.Icc c d)) (hdf : ∀ s ∈ Set.Icc c d, HasDerivAt f (g s) s) :
    AbsolutelyContinuousOnInterval f c d ∧ f d - f c = ∫ s in c..d, g s := by
  have hftc : ∀ t ∈ Set.Icc c d, f t = f c + ∫ s in c..t, g s := fun t ht ↦ by
    have hderiv : ∀ s ∈ Set.uIcc c t, HasDerivAt f (g s) s := fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; exact hdf s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((hg.mono (uIcc_of_le ht.1 ▸
      Icc_subset_Icc_right ht.2)).intervalIntegrable (μ := volume))]
    abel
  exact ⟨((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := f) hcd hg.integrableOn_Icc).mpr hftc).1,
    by have h := hftc d ⟨hcd, le_rfl⟩; linear_combination h⟩
private lemma continuousOn_jacobiDiffExpr (α β : ℝ) {y : ℝ → ℂ} (hy : ContDiffOn ℝ 2 y (Set.Ioo
    (-1) 1)) : ContinuousOn (jacobiDiffExpr α β y) (Set.Ioo (-1) 1) := by
  have hy1 := hy.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hy2 := (hy.deriv_of_isOpen isOpen_Ioo (m := 1) le_rfl).continuousOn_deriv_of_isOpen
    isOpen_Ioo le_rfl
  rw [show jacobiDiffExpr α β y = fun x ↦ -((1 - x ^ 2 : ℝ) : ℂ) * deriv (deriv y) x + ((α - β +
    (α + β + 2) * x : ℝ) : ℂ) * deriv y x from funext (jacobiDiffExpr_apply α β y)]
  exact (((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_id.pow 2))
    ).neg.continuousOn).mul hy2).add (((Complex.continuous_ofReal.comp (continuous_const.add
    (continuous_const.mul continuous_id))).continuousOn).mul hy1)
/-- `C²`-to-Carathéodory bridge for `jacobiDiffExpr α β y = g` on `(-1, 1)`. -/
theorem isSLQuasiSol_of_jacobiDiffExpr {α β : ℝ} {y g : ℝ → ℂ} (hy : ContDiffOn ℝ 2 y (Set.Ioo
    (-1) 1)) (hode : ∀ x ∈ Set.Ioo (-1) 1, jacobiDiffExpr α β y x = g x) : IsSLQuasiSol ((-1 : ℝ)
    : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β) y (fun x ↦ (jacobiP α β
    x : ℂ) * deriv y x) g := by
  have hoo := openInterval_coe_coe (-1) 1
  let y₁ : ℝ → ℂ := fun x ↦ (jacobiP α β x : ℂ) * deriv y x
  have hy0_cont : ContinuousOn y (openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)) := hoo ▸
    hy.continuousOn
  have hy1_cont : ContinuousOn y₁ (openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)) :=
    hoo ▸ (Complex.continuous_ofReal.comp_continuousOn (continuousOn_jacobiP α β)).mul
      (hy.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num))
  have hg_cont : ContinuousOn g (Set.Ioo (-1) 1) := (continuousOn_jacobiDiffExpr α β hy).congr
    fun x hx ↦ (hode x hx).symm
  refine ⟨⟨hy0_cont, hy1_cont, fun c d hc hd hcd ↦ ?_⟩, hoo ▸
    ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_jacobiR α β)).mul
    hg_cont).locallyIntegrableOn measurableSet_Ioo, fun c d hc hd hcd ↦ ?_⟩
  · rw [hoo] at hc hd; have hsub : Set.Icc c d ⊆ Set.Ioo (-1) 1 := Icc_subset_Ioo hc.1 hd.2
    refine ac_sub_of_hasDerivAt_Icc hcd
      ((((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_inv_jacobiP α β)).mono hsub).mul
        (hy1_cont.mono (hoo ▸ hsub))).congr fun _ _ ↦ by
          dsimp only [Pi.mul_apply, Function.comp_apply]; rw [Complex.ofReal_inv])
      fun s hs ↦ ?_
    have hs_oo := hsub hs; refine ((hy.differentiableOn (by norm_num) s hs_oo).differentiableAt
      (isOpen_Ioo.mem_nhds hs_oo)).hasDerivAt.congr_deriv ?_
    dsimp only [y₁]
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, inv_mul_cancel₀ (jacobiP_ne_zero
      α β hs_oo), Complex.ofReal_one, one_mul]
  · rw [hoo] at hc hd; have hsub : Set.Icc c d ⊆ Set.Ioo (-1) 1 := Icc_subset_Ioo hc.1 hd.2
    refine ac_sub_of_hasDerivAt_Icc hcd (((Complex.continuous_ofReal.comp_continuousOn
      continuousOn_const).mul (hy0_cont.mono (hoo ▸ hsub))).sub
      ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_jacobiR α β)).mono hsub |>.mul
      (hg_cont.mono hsub))) fun s hs ↦ ?_
    have hs_oo := hsub hs; have h1s : 0 < 1 - s := sub_pos.mpr hs_oo.2
    have hs1 : 0 < 1 + s := by linarith [hs_oo.1]
    have hp_diff : DifferentiableAt ℝ (fun u ↦ (jacobiP α β u : ℂ)) s :=
      ((((Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl h1s.ne')).comp s ((hasDerivAt_id
      s).const_sub 1)).mul ((Real.hasDerivAt_rpow_const (p := β + 1) (Or.inl hs1.ne')).comp s
      ((hasDerivAt_id s).const_add 1))).ofReal_comp).differentiableAt
    have hdy_diff : DifferentiableAt ℝ (deriv y) s := ((hy.deriv_of_isOpen isOpen_Ioo (m := 1)
      le_rfl).differentiableOn one_ne_zero s hs_oo).differentiableAt (isOpen_Ioo.mem_nhds hs_oo)
    have hdiv : g s = -(((1 - s) ^ (-α) * (1 + s) ^ (-β) : ℝ) : ℂ) * deriv y₁ s := by
      rw [← hode s hs_oo]; exact jacobiDiffExpr_eq_divergenceForm α β hy hs_oo
    have hprod : (jacobiR α β s : ℂ) * (((1 - s) ^ (-α) * (1 + s) ^ (-β) : ℝ) : ℂ) = 1 := by
      exact_mod_cast (by
        rw [jacobiR_apply, show (1 - s) ^ α * (1 + s) ^ β * ((1 - s) ^ (-α) * (1 + s) ^ (-β)) =
          ((1 - s) ^ α * (1 - s) ^ (-α)) * ((1 + s) ^ β * (1 + s) ^ (-β)) by ring,
          ← Real.rpow_add h1s, ← Real.rpow_add hs1, add_neg_cancel, add_neg_cancel,
          Real.rpow_zero, Real.rpow_zero, mul_one])
    refine (hp_diff.mul hdy_diff).hasDerivAt.congr_deriv ?_
    rw [jacobiQ_apply, Complex.ofReal_zero, zero_mul, zero_sub, hdiv]
    linear_combination -(deriv y₁ s) * hprod
/-- `jacobiY1Neg α β z` satisfies `IsSLQuasiSol` when `∀ n : ℕ, 1 + β + n ≠ 0`. -/
theorem isSLQuasiSol_jacobiY1Neg (α : ℝ) {β : ℝ} (hβ : ∀ n : ℕ, (1 + β : ℝ) + n ≠ 0) (z : ℂ) :
  IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β)
  (jacobiY1Neg α β z) (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiY1Neg α β z) x) (fun x ↦ z *
  jacobiY1Neg α β z x) := isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiY1Neg α β z).of_le
  le_top) fun _ hx ↦ jacobiDiffExpr_jacobiY1Neg α hβ z hx
/-- `jacobiY2ZeroNeg α z` satisfies `IsSLQuasiSol` for `(τ_{α,0} - z) y = 0`. -/
theorem isSLQuasiSol_jacobiY2ZeroNeg (α : ℝ) (z : ℂ) : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) :
  EReal) (jacobiP α 0) (jacobiQ α 0) (jacobiR α 0) (jacobiY2ZeroNeg α z) (fun x ↦ (jacobiP α 0 x
  : ℂ) * deriv (jacobiY2ZeroNeg α z) x) (fun x ↦ z * jacobiY2ZeroNeg α z x) :=
  isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiY2ZeroNeg α z).of_le le_top) fun _ hx ↦
  jacobiDiffExpr_jacobiY2ZeroNeg α z hx
/-- `jacobiY2Neg α β z` satisfies `IsSLQuasiSol` when `β = 0` or `∀ n : ℕ, 1 - β + n ≠ 0`. -/
theorem isSLQuasiSol_jacobiY2Neg (α : ℝ) {β : ℝ} (hβ : β = 0 ∨ ∀ n : ℕ, (1 - β : ℝ) + n ≠ 0) (z :
  ℂ) : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α
  β) (jacobiY2Neg α β z) (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiY2Neg α β z) x) (fun x ↦ z *
  jacobiY2Neg α β z x) := isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiY2Neg α β z).of_le
  le_top) fun _ hx ↦ jacobiDiffExpr_jacobiY2Neg α hβ z hx
/-- `jacobiY1Pos α β z` satisfies `IsSLQuasiSol` when `∀ n : ℕ, 1 + α + n ≠ 0`. -/
theorem isSLQuasiSol_jacobiY1Pos {α : ℝ} (hα : ∀ n : ℕ, (1 + α : ℝ) + n ≠ 0) (β : ℝ) (z : ℂ) :
  IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β)
  (jacobiY1Pos α β z) (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiY1Pos α β z) x) (fun x ↦ z *
  jacobiY1Pos α β z x) := isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiY1Pos α β z).of_le
  le_top) fun _ hx ↦ jacobiDiffExpr_jacobiY1Pos hα β z hx
/-- `jacobiY2ZeroPos β z` satisfies `IsSLQuasiSol` for `(τ_{0,β} - z) y = 0`. -/
theorem isSLQuasiSol_jacobiY2ZeroPos (β : ℝ) (z : ℂ) : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) :
  EReal) (jacobiP 0 β) (jacobiQ 0 β) (jacobiR 0 β) (jacobiY2ZeroPos β z) (fun x ↦ (jacobiP 0 β x
  : ℂ) * deriv (jacobiY2ZeroPos β z) x) (fun x ↦ z * jacobiY2ZeroPos β z x) :=
  isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiY2ZeroPos β z).of_le le_top) fun _ hx ↦
  jacobiDiffExpr_jacobiY2ZeroPos β z hx
/-- `jacobiY2Pos α β z` satisfies `IsSLQuasiSol` when `α = 0` or `∀ n : ℕ, 1 - α + n ≠ 0`. -/
theorem isSLQuasiSol_jacobiY2Pos {α : ℝ} (hα : α = 0 ∨ ∀ n : ℕ, (1 - α : ℝ) + n ≠ 0) (β : ℝ) (z :
  ℂ) : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α
  β) (jacobiY2Pos α β z) (fun x ↦ (jacobiP α β x : ℂ) * deriv (jacobiY2Pos α β z) x) (fun x ↦ z *
  jacobiY2Pos α β z x) := isSLQuasiSol_of_jacobiDiffExpr ((contDiffOn_jacobiY2Pos α β z).of_le
  le_top) fun _ hx ↦ jacobiDiffExpr_jacobiY2Pos hα β z hx
/-- Nonnegativity `(jacobiMinOp α β).IsNonnegative` for all `α, β ∈ ℝ`. -/
theorem isNonnegative_jacobiMinOp (α β : ℝ) : (jacobiMinOp α β).IsNonnegative := by
  rw [jacobiMinOp_def, slMinOp_def, LinearPMap.isNonnegative_closure_iff,
    LinearPMap.isNonnegative_iff]
  intro u
  let h := jacobiHyp2_1 α β; have hoo := openInterval_coe_coe (-1) 1
  let ⟨hu_max, c, d, hc, hd, hcd, hsupp⟩ := u.2; have hc_oo : c ∈ Set.Ioo (-1 : ℝ) 1 := hoo ▸ hc
  have hd_oo : d ∈ Set.Ioo (-1 : ℝ) 1 := hoo ▸ hd; let c' : ℝ := (-1 + c) / 2
  let d' : ℝ := (d + 1) / 2; have hc'c : c' < c := by dsimp [c']; linarith [hc_oo.1]
  have hdd' : d < d' := by dsimp [d']; linarith [hd_oo.2]
  have hc'd' : c' ≤ d' := hc'c.le.trans (hcd.trans hdd'.le)
  have hc'_mem : c' ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; exact ⟨by dsimp [c']; linarith [hc_oo.1], hc'c.trans hc_oo.2⟩
  have hd'_mem : d' ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; exact ⟨hd_oo.1.trans hdd', by dsimp [d']; linarith [hd_oo.2]⟩
  let u_max : (slMaxOp h).domain := ⟨(u : jacobiHilbert α β), hu_max⟩; let g₀ := slMaxRep0 h u_max
  let g₁ := slMaxRep1 h u_max; let Tu : jacobiHilbert α β := slPreminOp h u
  have hsol : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β)
    (jacobiR α β) g₀ g₁ Tu := isSLQuasiSol_slMaxRep h u_max
  have hcs := hsol.conj; have hsub_ab := Icc_subset_openInterval hc'_mem hd'_mem
  have hdcg₀ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun t ↦ conj (g₀ t)) hc'd'
    (integrableOn_inv_p_mul_cont h hcs.1.2.1 hc'_mem hd'_mem)).mpr fun t ht ↦ by
      rw [← (hcs.1.2.2 c' t hc'_mem (hsub_ab ht) ht.1).2]; abel
  have hdg₁ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := g₁) (g := fun t ↦ (jacobiQ α β t : ℂ) * g₀ t - (jacobiR α β t : ℂ) * Tu t) hc'd'
    ((integrableOn_q_mul_cont h hsol.1.1 hc'_mem hd'_mem).sub
      (hsol.2.1.integrableOn_compact_subset hsub_ab isCompact_Icc))).mpr fun t ht ↦ by
      rw [← (hsol.2.2 c' t hc'_mem (hsub_ab ht) ht.1).2]; abel
  have hprod_ac : AbsolutelyContinuousOnInterval (fun t ↦ conj (g₀ t) * g₁ t) c' d' :=
    (hdcg₀.1.smul hdg₁.1 : AbsolutelyContinuousOnInterval (fun t ↦ conj (g₀ t) • g₁ t) c' d')
  have hderiv_prod : ∀ᵐ t, t ∈ Set.uIoc c' d' → HasDerivAt (fun s ↦ conj (g₀ s) * g₁ s)
      (((jacobiP α β t)⁻¹ : ℂ) * (conj (g₁ t) * g₁ t) - (jacobiR α β t : ℂ) * conj (g₀ t) * Tu t)
      t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdcg₀.2,
      (ae_restrict_iff' measurableSet_Icc).mp hdg₁.2] with t ht1 ht2 hmem
    have hmem_cc := Ioc_subset_Icc_self (uIoc_of_le hc'd' ▸ hmem)
    refine ((ht1 hmem_cc).mul (ht2 hmem_cc)).congr_deriv ?_
    rw [jacobiQ_apply, Complex.ofReal_zero, zero_mul, zero_sub]; ring
  have hftc := hprod_ac.integral_eq_sub_of_ae_hasDerivAt hderiv_prod
  have hg₀_d' : g₀ d' = 0 := hsupp d' hd'_mem fun hm ↦ hdd'.not_ge hm.2
  have hg₀_c' : g₀ c' = 0 := hsupp c' hc'_mem fun hm ↦ hc'c.not_ge hm.1
  rw [hg₀_d', hg₀_c', map_zero, zero_mul, zero_mul, sub_zero] at hftc
  have hinner_eq : ⟪(u : jacobiHilbert α β), Tu⟫_ℂ =
      ∫ t in c'..d', (jacobiR α β t : ℂ) * conj (g₀ t) * Tu t := by
    have hg₀_mem := memLp_indicator_Icc_of_continuousOn h hc'_mem hd'_mem (hsol.1.1.mono hsub_ab)
    have hu_ind : (u : jacobiHilbert α β) = hg₀_mem.toLp ((Set.Icc c' d').indicator g₀) := by
      apply Lp.ext
      refine (slMaxRep0_ae_eq h u_max).symm.trans ((?_ : g₀ =ᵐ[slMeasure ((-1 : ℝ) : EReal) ((1 :
        ℝ) : EReal) (jacobiR α β)] (Set.Icc c' d').indicator g₀).trans hg₀_mem.coeFn_toLp.symm)
      rw [ae_slMeasure_eq h]
      filter_upwards [ae_restrict_mem
        (MeasurableSet.openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal))] with t htoo
      by_cases htm : t ∈ Set.Icc c' d'
      · rw [Set.indicator_of_mem htm]
      · rw [Set.indicator_of_notMem htm]
        exact hsupp t htoo fun hm ↦ htm ⟨hc'c.le.trans hm.1, hm.2.trans hdd'.le⟩
    rw [hu_ind, ← inner_conj_symm, inner_slHilbert_eq_integral_Icc h hc'_mem hd'_mem hc'd' Tu
      hg₀_mem, intervalIntegral.integral_of_le hc'd', ← integral_conj, ←
      intervalIntegral.integral_of_le hc'd']
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  have hi_p : IntervalIntegrable (fun t ↦ ((jacobiP α β t)⁻¹ : ℂ) * (conj (g₁ t) * g₁ t))
      volume c' d' := (intervalIntegrable_iff_integrableOn_Icc_of_le hc'd').mpr
    (integrableOn_inv_p_mul_cont h (hcs.1.2.1.mul hsol.1.2.1) hc'_mem hd'_mem)
  have hi_r : IntervalIntegrable (fun t ↦ (jacobiR α β t : ℂ) * conj (g₀ t) * Tu t)
      volume c' d' := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hc'd']
    have hrTu := integrableOn_r_mul_of_memLp_Icc h hc'_mem hd'_mem (Lp.memLp Tu)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcs.1.1.mono hsub_ab)
    refine (hrTu.norm.mul_const (max M 0)).mono' (((hrTu.aestronglyMeasurable).mul
        ((hcs.1.1.mono hsub_ab).aestronglyMeasurable measurableSet_Icc)).congr
        (Filter.Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [show (jacobiR α β t : ℂ) * conj (g₀ t) * Tu t =
      ((jacobiR α β t : ℂ) * Tu t) * conj (g₀ t) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)
  rw [intervalIntegral.integral_sub hi_p hi_r] at hftc
  have hint_eq : (∫ t in c'..d', (jacobiR α β t : ℂ) * conj (g₀ t) * Tu t) =
      Complex.ofReal (∫ t in c'..d', (jacobiP α β t)⁻¹ * ‖g₁ t‖ ^ 2) := by
    rw [show (∫ t in c'..d', (jacobiR α β t : ℂ) * conj (g₀ t) * Tu t) =
      ∫ t in c'..d', ((jacobiP α β t)⁻¹ : ℂ) * (conj (g₁ t) * g₁ t) by linear_combination -hftc,
      ← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [mul_comm (conj (g₁ t)) (g₁ t), Complex.mul_conj', Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_pow]
  change 0 ≤ RCLike.re ⟪(u : jacobiHilbert α β), Tu⟫_ℂ
  rw [hinner_eq, hint_eq, RCLike.re_to_complex, Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg hc'd' fun t ht ↦ mul_nonneg (inv_nonneg.mpr (jacobiP_pos
    α β ((hoo ▸ hsub_ab) ht)).le) (sq_nonneg _)

/-! ### 2. `z = 0` Fundamental System and Endpoint `L²` / Integrability Classification -/
/-- Second `z = 0` solution `∫_0^x (1 - t)^(-1 - α) * (1 + t)^(-1 - β) dt` of `τ_{α,β} y = 0`. -/
def jacobiZeroSol2 (α β x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, (1 - t) ^ (-1 - α) * (1 + t) ^ (-1 - β)
/-- Definitional unfolding of `jacobiZeroSol2`. -/
theorem jacobiZeroSol2_def (α β : ℝ) : jacobiZeroSol2 α β = fun x ↦ ∫ t in (0 : ℝ)..x, (1 - t) ^
    (-1 - α) * (1 + t) ^ (-1 - β) := by rfl
/-- Pointwise evaluation of `jacobiZeroSol2`. -/
@[simp, grind =] theorem jacobiZeroSol2_apply (α β x : ℝ) : jacobiZeroSol2 α β x = ∫ t in (0 :
    ℝ)..x, (1 - t) ^ (-1 - α) * (1 + t) ^ (-1 - β) := by rfl
/-- Value at the origin `jacobiZeroSol2 α β 0 = 0`. -/
theorem jacobiZeroSol2_zero (α β : ℝ) : jacobiZeroSol2 α β 0 = 0 := by
  simp [jacobiZeroSol2_apply]
/-- Reflection identity `jacobiZeroSol2 α β (-x) = -jacobiZeroSol2 β α x`. -/
theorem jacobiZeroSol2_neg (α β x : ℝ) : jacobiZeroSol2 α β (-x) = -jacobiZeroSol2 β α x
    := by
  rw [jacobiZeroSol2_apply, jacobiZeroSol2_apply, intervalIntegral.integral_symm (-x) 0]
  have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := x) (f := fun t : ℝ ↦ (1 -
    t) ^ (-1 - α) * (1 + t) ^ (-1 - β))
  rw [neg_zero] at hcomp; rw [← hcomp]; congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring
private lemma inv_jacobiP_eq (α β : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) : (jacobiP α β t)⁻¹ = (1
    - t) ^ (-1 - α) * (1 + t) ^ (-1 - β) := by
  rw [jacobiP_apply, mul_inv, ← Real.rpow_neg (sub_pos.mpr ht.2).le,
    ← Real.rpow_neg (by linarith [ht.1])]
  congr 2 <;> ring
/-- Derivative of `jacobiZeroSol2 α β` on `(-1, 1)` equals `(jacobiP α β x)⁻¹`. -/
theorem hasDerivAt_jacobiZeroSol2 (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : HasDerivAt
    (jacobiZeroSol2 α β) ((jacobiP α β x)⁻¹) x := by
  have hg_cont := continuousOn_one_sub_mul_one_add_rpow (-1 - α) (-1 - β)
  have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Ioo (-1) 1 := by
    rcases le_total 0 x with hle | hge
    · rw [uIcc_of_le hle]; exact Icc_subset_Ioo (by norm_num) hx.2
    · rw [uIcc_of_ge hge]; exact Icc_subset_Ioo hx.1 (by norm_num)
  exact (intervalIntegral.integral_hasDerivAt_right ((hg_cont.mono hsub).intervalIntegrable (μ :=
    volume)) (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
    (hg_cont.aestronglyMeasurable (μ := volume) measurableSet_Ioo) (isOpen_Ioo.mem_nhds hx))
    (hg_cont.continuousAt (isOpen_Ioo.mem_nhds hx))).congr_deriv (inv_jacobiP_eq α β hx).symm
/-- Constant function `1` is a Carathéodory solution of `τ_{α,β} y = 0` with `y^{[1]} = 0`. -/
theorem isSLQuasiSol_one_jacobi (α β : ℝ) : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
    (jacobiP α β) (jacobiQ α β) (jacobiR α β) (fun _ ↦ (1 : ℂ)) (fun _ ↦ (0 : ℂ)) (fun _ ↦ (0 :
    ℂ)) := by
  simpa [deriv_const] using isSLQuasiSol_of_jacobiDiffExpr (α := α) (β := β)
    (y := fun _ ↦ (1 : ℂ)) (g := fun _ ↦ (0 : ℂ)) contDiffOn_const
    fun _ _ ↦ by simp [jacobiDiffExpr_apply]
/-- `jacobiZeroSol2 α β` is a Carathéodory solution of `τ_{α,β} y = 0` with `y^{[1]} = 1`. -/
theorem isSLQuasiSol_jacobiZeroSol2 (α β : ℝ) : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal)
    (jacobiP α β) (jacobiQ α β) (jacobiR α β) (fun x ↦ (jacobiZeroSol2 α β x : ℂ)) (fun _ ↦ (1 :
    ℂ)) (fun _ ↦ (0 : ℂ)) := by
  have hoo := openInterval_coe_coe (-1) 1
  refine ⟨⟨hoo ▸ Complex.continuous_ofReal.comp_continuousOn fun _ hx ↦
      (hasDerivAt_jacobiZeroSol2 α β hx).continuousAt.continuousWithinAt,
    continuousOn_const, fun c d hc hd hcd ↦ ?_⟩,
    by simpa only [mul_zero] using locallyIntegrableOn_const (0 : ℂ), fun c d _ _ hcd ↦ ?_⟩
  · rw [hoo] at hc hd; have hsub : Set.Icc c d ⊆ Set.Ioo (-1) 1 := Icc_subset_Ioo hc.1 hd.2
    exact ac_sub_of_hasDerivAt_Icc hcd
      (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_inv_jacobiP α β)).mono hsub
        ).congr fun _ _ ↦ by simp [← Complex.ofReal_inv])
      fun s hs ↦ (hasDerivAt_jacobiZeroSol2 α β (hsub hs)).ofReal_comp.congr_deriv
        (by simp [← Complex.ofReal_inv])
  · exact ac_sub_of_hasDerivAt_Icc hcd (by simpa [jacobiQ_apply] using continuousOn_const)
      fun s _ ↦ by simpa [jacobiQ_apply] using hasDerivAt_const s (1 : ℂ)
private lemma integrableOn_Ioo_neg_one_zero_rpow_iff (α s : ℝ) : IntegrableOn (fun x : ℝ ↦ (1 -
    x) ^ α * (1 + x) ^ s) (Set.Ioo (-1) 0) volume ↔ -1 < s := by
  let f : ℝ → ℝ := fun u ↦ (2 - u) ^ α * u ^ s
  have hpre : (fun x : ℝ ↦ 1 + x) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (-1 : ℝ) 0 := by
    ext x; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hiff_shift : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ s)
      (Set.Ioo (-1) 0) volume ↔ IntegrableOn f (Set.Ioo 0 1) volume := by
    rw [← ((measurePreserving_add_left volume 1).integrableOn_comp_preimage (f := f) (s :=
      Set.Ioo 0 1) (measurableEmbedding_addLeft 1)), hpre]
    exact integrableOn_congr_fun
      (fun x _ ↦ congrArg₂ (· * ·) (congrArg (· ^ α) (by ring)) rfl) measurableSet_Ioo
  rw [hiff_shift, ← intervalIntegral.integrableOn_Ioo_rpow_iff (s := s) zero_lt_one]
  have h2u : ∀ p : ℝ, ContinuousOn (fun u : ℝ ↦ (2 - u) ^ p) (Set.Icc 0 1) := fun p ↦
    ((continuous_const.sub continuous_id).continuousOn (s := Set.Icc 0 1)).rpow_const fun u hu ↦
      Or.inl (by change 2 - u ≠ 0; linarith [hu.2])
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (h2u α)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (h2u (-α))
  have hus_m := (continuousOn_id.rpow_const (p := s) fun u (hu : u ∈ Set.Ioo 0 1) ↦ Or.inl
    hu.1.ne').aestronglyMeasurable (μ := volume) measurableSet_Ioo
  refine ⟨fun hf ↦ (hf.norm.mul_const (max M₂ 0)).mono' hus_m ?_, fun hg ↦ (hg.norm.mul_const
    (max M₁ 0)).mono' (((h2u α |>.mono Ioo_subset_Icc_self).aestronglyMeasurable (μ := volume)
    measurableSet_Ioo).mul hus_m) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [show u ^ s = (2 - u) ^ (-α) * f u by
      dsimp only [f]; rw [← mul_assoc, ← Real.rpow_add (by linarith [hu.2]), neg_add_cancel,
        Real.rpow_zero, one_mul], Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left ((hM₂ u (Ioo_subset_Icc_self hu)).trans (le_max_left M₂ 0))
      (abs_nonneg _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp only [f]; rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm |(2 - u) ^ α|]
    exact mul_le_mul_of_nonneg_left ((hM₁ u (Ioo_subset_Icc_self hu)).trans (le_max_left M₁ 0))
      (abs_nonneg _)
private lemma integrableOn_Ioo_zero_one_rpow_iff (s β : ℝ) : IntegrableOn (fun x : ℝ ↦ (1 - x) ^
    s * (1 + x) ^ β) (Set.Ioo 0 1) volume ↔ -1 < s := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioo (-1 : ℝ) 0 = Set.Ioo (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← integrableOn_Ioo_neg_one_zero_rpow_iff β s, ← ((Measure.measurePreserving_neg
    volume).integrableOn_comp_preimage (f := fun x : ℝ ↦ (1 - x) ^ β * (1 + x) ^ s) (s := Set.Ioo
    (-1) 0) (Homeomorph.neg ℝ).measurableEmbedding), hpre]
  exact integrableOn_congr_fun (fun x _ ↦ (mul_comm _ _).trans
      (congrArg₂ (· * ·) (congrArg (· ^ β) (by ring)) (congrArg (· ^ s) (by ring))))
    measurableSet_Ioo
private lemma integrableOn_Ioo_neg_one_c_rpow_iff {c : ℝ} (hc : c ∈ Set.Ioo (-1 : ℝ) 1) (α s : ℝ)
    : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ s) (Set.Ioo (-1) c) volume ↔ -1 < s := by
  rw [← integrableOn_Ioo_neg_one_zero_rpow_iff α s]
  have hcont := continuousOn_one_sub_mul_one_add_rpow α s
  have hjoin : ∀ {u v : ℝ}, -1 < u → u ≤ v → v < 1 → IntegrableOn (fun x : ℝ ↦ (1 - x) ^ α * (1 +
    x) ^ s) (Set.Ioo (-1) u) volume → IntegrableOn (fun x : ℝ ↦ (1 - x) ^ α * (1 + x) ^ s)
    (Set.Ioo (-1) v) volume := fun hu _ hv hiu ↦ (hiu.union ((hcont.mono (Icc_subset_Ioo hu
    hv)).integrableOn_Icc)).mono_set fun t ht ↦ (lt_or_ge t _).elim (fun hlt ↦ Or.inl ⟨ht.1,
    hlt⟩) (fun hge ↦ Or.inr ⟨hge, ht.2.le⟩)
  rcases le_total c 0 with hle | hge
  · exact ⟨hjoin hc.1 hle zero_lt_one, fun h ↦ h.mono_set (Ioo_subset_Ioo_right hle)⟩
  · exact ⟨fun h ↦ h.mono_set (Ioo_subset_Ioo_right hge), hjoin (by norm_num) hge hc.2⟩
/-- Left-endpoint integrability of `jacobiR α β` on `(-1, 0)` holds iff `-1 < β`. -/
theorem integrableOn_jacobiR_Ioo_neg_one_zero_iff (α β : ℝ) : IntegrableOn (jacobiR α β) (Set.Ioo
  (-1) 0) volume ↔ -1 < β := integrableOn_Ioo_neg_one_zero_rpow_iff α β
/-- Right-endpoint integrability of `jacobiR α β` on `(0, 1)` holds iff `-1 < α`. -/
theorem integrableOn_jacobiR_Ioo_zero_one_iff (α β : ℝ) : IntegrableOn (jacobiR α β) (Set.Ioo 0
  1) volume ↔ -1 < α := integrableOn_Ioo_zero_one_rpow_iff α β
/-- Left-endpoint integrability of `(jacobiP α β)⁻¹` on `(-1, 0)` holds iff `β < 0`. -/
theorem integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff (α β : ℝ) : IntegrableOn (fun x ↦ (jacobiP
    α β x)⁻¹) (Set.Ioo (-1) 0) volume ↔ β < 0 := by
  rw [integrableOn_congr_fun (s := Set.Ioo (-1) 0) (fun _ hx ↦ inv_jacobiP_eq α β ⟨hx.1,
    hx.2.trans zero_lt_one⟩) measurableSet_Ioo, integrableOn_Ioo_neg_one_zero_rpow_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Right-endpoint integrability of `(jacobiP α β)⁻¹` on `(0, 1)` holds iff `α < 0`. -/
theorem integrableOn_inv_jacobiP_Ioo_zero_one_iff (α β : ℝ) : IntegrableOn (fun x ↦ (jacobiP α β
    x)⁻¹) (Set.Ioo 0 1) volume ↔ α < 0 := by
  rw [integrableOn_congr_fun (s := Set.Ioo 0 1)
    (fun _ hx ↦ inv_jacobiP_eq α β ⟨(by norm_num : (-1 : ℝ) < 0).trans hx.1, hx.2⟩)
    measurableSet_Ioo, integrableOn_Ioo_zero_one_rpow_iff]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Left-endpoint quasi-regularity integrability criterion on `(-1, 0)`. -/
theorem integrableOn_jacobiCoeffs_Ioo_neg_one_zero_iff (α β : ℝ) : (IntegrableOn (fun x ↦
    (jacobiP α β x)⁻¹) (Set.Ioo (-1) 0) volume ∧ IntegrableOn (jacobiQ α β) (Set.Ioo (-1) 0)
    volume ∧ IntegrableOn (jacobiR α β) (Set.Ioo (-1) 0) volume) ↔ β ∈ Set.Ioo (-1) 0 := by
  rw [integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff, integrableOn_jacobiR_Ioo_neg_one_zero_iff,
    jacobiQ_def]
  simp only [integrableOn_zero (α := ℝ), true_and, Set.mem_Ioo, and_comm]
/-- Right-endpoint quasi-regularity integrability criterion on `(0, 1)`. -/
theorem integrableOn_jacobiCoeffs_Ioo_zero_one_iff (α β : ℝ) : (IntegrableOn (fun x ↦ (jacobiP α
    β x)⁻¹) (Set.Ioo 0 1) volume ∧ IntegrableOn (jacobiQ α β) (Set.Ioo 0 1) volume ∧ IntegrableOn
    (jacobiR α β) (Set.Ioo 0 1) volume) ↔ α ∈ Set.Ioo (-1) 0 := by
  rw [integrableOn_inv_jacobiP_Ioo_zero_one_iff, integrableOn_jacobiR_Ioo_zero_one_iff,
    jacobiQ_def]
  simp only [integrableOn_zero (α := ℝ), true_and, Set.mem_Ioo, and_comm]
private lemma memLp_slMeasure_Ioo_iff {a₀ b₀ α β : ℝ} (hsub : Set.Ioo a₀ b₀ ⊆ Set.Ioo (-1) 1) {u
    : ℝ → ℂ} (hu : ContinuousOn u (Set.Ioo a₀ b₀)) : MemLp u 2 (slMeasure (a₀ : EReal) (b₀ :
    EReal) (jacobiR α β)) ↔ IntegrableOn (fun x ↦ jacobiR α β x * ‖u x‖ ^ 2) (Set.Ioo a₀ b₀)
    volume := by
  have hoo := openInterval_coe_coe a₀ b₀
  have hrm : AEMeasurable (fun x ↦ ENNReal.ofReal (jacobiR α β x)) (volume.restrict (openInterval
    (a₀ : EReal) (b₀ : EReal))) := hoo ▸ ((continuousOn_jacobiR α β).mono
    hsub).aestronglyMeasurable measurableSet_Ioo |>.aemeasurable.ennreal_ofReal
  have hm_sl : AEStronglyMeasurable u (slMeasure (a₀ : EReal) (b₀ : EReal) (jacobiR α β)) := (hoo
    ▸ hu.aestronglyMeasurable measurableSet_Ioo).mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hm_sl, slMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hrm (Filter.Eventually.of_forall fun _ ↦
    ENNReal.ofReal_lt_top), IntegrableOn, hoo]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (jacobiR_pos α β (hsub hx)).le]
/-- Constant function `1` lies in `L²((-1, c); r_{α,β} dx)` near `-1` iff `-1 < β`. -/
theorem memL2NearLeft_one_jacobiR_iff (α β : ℝ) : MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) :
    EReal) (jacobiR α β) (fun _ ↦ (1 : ℂ)) ↔ -1 < β := by
  have h0 : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [openInterval_coe_coe]; norm_num
  rw [memL2NearLeft_iff_memLp (jacobiHyp2_1 α β) continuousOn_const h0, memLp_slMeasure_Ioo_iff
    (Ioo_subset_Ioo_right zero_le_one) continuousOn_const]
  simpa only [norm_one, one_pow, mul_one] using integrableOn_jacobiR_Ioo_neg_one_zero_iff α β
/-- Constant function `1` lies in `L²((c, 1); r_{α,β} dx)` near `+1` iff `-1 < α`. -/
theorem memL2NearRight_one_jacobiR_iff (α β : ℝ) : MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) :
    EReal) (jacobiR α β) (fun _ ↦ (1 : ℂ)) ↔ -1 < α := by
  have h0 : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [openInterval_coe_coe]; norm_num
  rw [memL2NearRight_iff_memLp (jacobiHyp2_1 α β) continuousOn_const h0,
    memLp_slMeasure_Ioo_iff (Ioo_subset_Ioo_left (by norm_num)) continuousOn_const]
  simpa only [norm_one, one_pow, mul_one] using integrableOn_jacobiR_Ioo_zero_one_iff α β
private lemma one_sub_rpow_bounds_near_neg_one (α : ℝ) : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ∈
    Set.Icc (-1 : ℝ) 0, c₁ ≤ (1 - t) ^ (-1 - α) ∧ (1 - t) ^ (-1 - α) ≤ c₂ := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (-1 - α)) (Set.Icc (-1) 0) :=
    ((continuous_const.sub continuous_id).continuousOn (s := Set.Icc (-1) 0)).rpow_const
      fun t ht ↦
      Or.inl (by change 1 - t ≠ 0; linarith [ht.2])
  obtain ⟨t₁, ht₁, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hcont
  obtain ⟨t₂, ht₂, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hcont
  exact ⟨(1 - t₁) ^ (-1 - α), (1 - t₂) ^ (-1 - α), Real.rpow_pos_of_pos (by linarith [ht₁.2]) _,
    Real.rpow_pos_of_pos (by linarith [ht₂.2]) _, fun t ht ↦ ⟨hmin ht, hmax ht⟩⟩
private lemma integral_one_add_rpow_ne_zero {γ : ℝ} (hγ : γ ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo (-1 :
    ℝ) 0) : ∫ t in x..(0 : ℝ), (1 + t) ^ (-1 - γ) = γ⁻¹ * ((1 + x) ^ (-γ) - 1) := by
  have hi : IntervalIntegrable (fun t ↦ (1 + t) ^ (-1 - γ)) volume x 0 :=
    ((continuous_const.add continuous_id).continuousOn.rpow_const fun t (ht : t ∈ Set.uIcc x 0) ↦
      Or.inl (by rw [uIcc_of_le hx.2.le] at ht; change 1 + t ≠ 0; linarith [hx.1, ht.1])
    ).intervalIntegrable (μ := volume)
  have hd : ∀ t ∈ Set.uIcc x 0,
      HasDerivAt (fun u ↦ -γ⁻¹ * (1 + u) ^ (-γ)) ((1 + t) ^ (-1 - γ)) t := fun t ht ↦ by
    rw [uIcc_of_le hx.2.le] at ht; have ht1 : 0 < 1 + t := by linarith [hx.1, ht.1]
    refine ((((Real.hasDerivAt_rpow_const (p := -γ) (Or.inl ht1.ne')).comp t ((hasDerivAt_id
      t).const_add 1)).const_mul (-γ⁻¹))).congr_deriv ?_
    rw [mul_one, show -γ - 1 = -1 - γ by ring]; field_simp [hγ]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, add_zero, Real.one_rpow]; ring
/-- `jacobiZeroSol2 α β` satisfies `MemL2NearLeft` near `-1` iff `β ∈ Set.Ioo (-1) 1`. -/
theorem memL2NearLeft_jacobiZeroSol2_iff (α β : ℝ) : MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) :
    EReal) (jacobiR α β) (fun x ↦ (jacobiZeroSol2 α β x : ℂ)) ↔ β ∈ Set.Ioo (-1) 1 := by
  have hoo := openInterval_coe_coe (-1) 1; have hu_cont := (isSLQuasiSol_jacobiZeroSol2 α β).1.1
  obtain ⟨c₁, c₂, hc₁, hc₂, hbds⟩ := one_sub_rpow_bounds_near_neg_one α
  have hi_one : ∀ {x : ℝ}, x ∈ Set.Ioo (-1 : ℝ) 0 → ∀ s : ℝ,
      IntervalIntegrable (fun t ↦ (1 + t) ^ (-1 - s)) volume x 0 := fun hx s ↦
    ((continuous_const.add continuous_id).continuousOn.rpow_const fun t (ht : t ∈ Set.uIcc _ 0) ↦
      Or.inl (by rw [uIcc_of_le hx.2.le] at ht; change 1 + t ≠ 0; linarith [hx.1, ht.1])
    ).intervalIntegrable (μ := volume)
  have hstep_int : ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
      c₁ * (∫ t in x..(0 : ℝ), (1 + t) ^ (-1 - β)) ≤ -jacobiZeroSol2 α β x ∧
        -jacobiZeroSol2 α β x ≤ c₂ * (∫ t in x..(0 : ℝ), (1 + t) ^ (-1 - β)) := fun x hx ↦ by
    rw [jacobiZeroSol2_apply, intervalIntegral.integral_symm x 0, neg_neg, ←
      intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    have hsub : Set.uIcc x 0 ⊆ Set.Ioo (-1) 1 := uIcc_of_le hx.2.le ▸ Icc_subset_Ioo hx.1
      zero_lt_one
    have hi_mid := ((continuousOn_one_sub_mul_one_add_rpow (-1 - α) (-1 - β)).mono hsub
      ).intervalIntegrable (μ := volume)
    exact ⟨intervalIntegral.integral_mono_on hx.2.le ((hi_one hx β).const_mul c₁) hi_mid
        fun t ht ↦ mul_le_mul_of_nonneg_right (hbds t ⟨hx.1.le.trans ht.1, ht.2⟩).1
          (Real.rpow_pos_of_pos (by linarith [hx.1, ht.1]) _).le,
      intervalIntegral.integral_mono_on hx.2.le hi_mid ((hi_one hx β).const_mul c₂)
        fun t ht ↦ mul_le_mul_of_nonneg_right (hbds t ⟨hx.1.le.trans ht.1, ht.2⟩).2
          (Real.rpow_pos_of_pos (by linarith [hx.1, ht.1]) _).le⟩
  let c_half : ℝ := -(1 / 2)
  have hc_half_oo : c_half ∈ Set.Ioo (-1 : ℝ) 1 := by dsimp [c_half]; constructor <;> norm_num
  have hsub_half : Set.Ioo (-1 : ℝ) c_half ⊆ Set.Ioo (-1) 1 :=
    Ioo_subset_Ioo_right (by dsimp [c_half]; norm_num)
  have hu_half := hu_cont.mono (hoo ▸ hsub_half)
  have hmul_rpow : ∀ {x : ℝ}, 0 < 1 + x → ∀ k s : ℝ,
      jacobiR α β x * (k ^ 2 * (1 + x) ^ (-2 * s)) =
        k ^ 2 * ((1 - x) ^ α * (1 + x) ^ (β - 2 * s)) := fun {x} hx1 k s ↦ by
    rw [jacobiR_apply, show (1 - x) ^ α * (1 + x) ^ β * (k ^ 2 * (1 + x) ^ (-2 * s)) =
      k ^ 2 * ((1 - x) ^ α * ((1 + x) ^ β * (1 + x) ^ (-2 * s))) by ring, ← Real.rpow_add hx1,
      show β + -2 * s = β - 2 * s by ring]
  rw [memL2NearLeft_iff_memLp (jacobiHyp2_1 α β) hu_cont (hoo.symm ▸ hc_half_oo),
    memLp_slMeasure_Ioo_iff hsub_half hu_half]
  constructor
  · intro hint
    have hlb_imp : ∀ s K : ℝ, 0 < K →
        (∀ x ∈ Set.Ioo (-1 : ℝ) c_half, K * (1 + x) ^ (-s) ≤ -jacobiZeroSol2 α β x) →
        -1 < β - 2 * s := fun s K hK hlb ↦ by
      refine (integrableOn_Ioo_neg_one_c_rpow_iff hc_half_oo α (β - 2 * s)).mp
        ((hint.const_mul (K ^ 2)⁻¹).mono' (((continuousOn_one_sub_mul_one_add_rpow α
          (β - 2 * s)).mono hsub_half).aestronglyMeasurable measurableSet_Ioo) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have h1x : 0 < 1 - x := by dsimp [c_half] at hx; linarith [hx.2]
      have hsq : K ^ 2 * (1 + x) ^ (-2 * s) ≤ ‖(jacobiZeroSol2 α β x : ℂ)‖ ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, show -2 * s = (-s) * (2 : ℝ) by ring,
          Real.rpow_mul hx1.le, Real.rpow_two, ← mul_pow, ← neg_sq (jacobiZeroSol2 α β x)]
        exact pow_le_pow_left₀ (mul_nonneg hK.le (Real.rpow_pos_of_pos hx1 _).le) (hlb x hx) 2
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos h1x _).le
        (Real.rpow_pos_of_pos hx1 _).le), show (1 - x) ^ α * (1 + x) ^ (β - 2 * s) =
          (K ^ 2)⁻¹ * (jacobiR α β x * (K ^ 2 * (1 + x) ^ (-2 * s))) by
          rw [hmul_rpow hx1 K s]; field_simp [hK.ne']]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsq (jacobiR_pos α β (hsub_half hx)).le) (by positivity)
    have hc_0 : c_half ∈ Set.Ioo (-1 : ℝ) 0 :=
      ⟨by dsimp [c_half]; norm_num, by dsimp [c_half]; norm_num⟩
    have hK₀ : 0 < c₁ * ∫ t in c_half..(0 : ℝ), (1 + t) ^ (-1 - β) :=
      mul_pos hc₁ (intervalIntegral.integral_pos hc_0.2
        ((continuous_const.add continuous_id).continuousOn.rpow_const fun t ht ↦
          Or.inl (by change 1 + t ≠ 0; linarith [hc_0.1, ht.1]))
        (fun t ht ↦ (Real.rpow_pos_of_pos (by linarith [hc_0.1, ht.1]) _).le)
        ⟨0, ⟨hc_0.2.le, le_rfl⟩, by simp⟩)
    refine ⟨by
      have h0 := hlb_imp 0 _ hK₀ fun x hx ↦ by
        have hx_0 : x ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hx.1, hx.2.trans hc_0.2⟩
        rw [neg_zero, Real.rpow_zero, mul_one]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ hc₁.le) (hstep_int x hx_0).1
        rw [← intervalIntegral.integral_add_adjacent_intervals (a := x) (b := c_half) (c := 0)
          ((hi_one hx_0 β).mono_set (uIcc_of_le hx.2.le ▸ uIcc_of_le hx_0.2.le ▸
            Icc_subset_Icc_right hc_0.2.le)) (hi_one hc_0 β)]
        have hnn : 0 ≤ ∫ t in x..c_half, (1 + t) ^ (-1 - β) :=
          intervalIntegral.integral_nonneg hx.2.le fun t ht ↦
            (Real.rpow_pos_of_pos (by linarith [hx.1, ht.1]) _).le
        linarith
      linarith, ?_⟩
    by_contra hβ_ge1
    have hβ1 : 1 ≤ β := le_of_not_gt hβ_ge1; have hβ_pos : 0 < β := by linarith
    have h1 := hlb_imp β (c₁ * (β⁻¹ * (1 / 2))) (by positivity) fun x hx ↦ by
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hx_0 : x ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hx.1, hx.2.trans hc_0.2⟩
      have h2le : (2 : ℝ) ≤ (1 + x) ^ (-β) :=
        ((by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hβ1 :
          (2 : ℝ) ≤ (2 : ℝ) ^ β).trans (Real.rpow_le_rpow two_pos.le
          ((le_inv_comm₀ two_pos hx1).mpr (by dsimp [c_half] at hx; linarith [hx.2]))
          hβ_pos.le)).trans_eq (by rw [Real.inv_rpow hx1.le, Real.rpow_neg hx1.le])
      refine le_trans ?_ (hstep_int x hx_0).1
      rw [integral_one_add_rpow_ne_zero hβ_pos.ne' hx_0, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hβ_pos.le)) hc₁.le
    linarith
  · rintro ⟨hβ_gt, hβ_lt⟩
    let γ : ℝ := (max β 0 + (1 + β) / 2) / 2
    have hm : max β 0 < (1 + β) / 2 := max_lt (by linarith) (by linarith)
    have hγ_pos : 0 < γ := by dsimp [γ]; linarith [le_max_right β 0]
    have hβγ : β < γ := by dsimp [γ]; linarith [le_max_left β 0]
    have hdom := (integrableOn_Ioo_neg_one_c_rpow_iff hc_half_oo α (β - 2 * γ)).mpr
      (by dsimp [γ]; linarith)
    refine (hdom.const_mul ((c₂ / γ) ^ 2)).mono' ((((continuousOn_jacobiR α β).mono
      hsub_half).mul (hu_half.norm.pow 2)).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_0 : x ∈ Set.Ioo (-1 : ℝ) 0 := ⟨hx.1, hx.2.trans (by dsimp [c_half]; norm_num)⟩
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hr_pos := jacobiR_pos α β (hsub_half hx); have hnonpos : 0 ≤ -jacobiZeroSol2 α β x :=
      (mul_nonneg hc₁.le (intervalIntegral.integral_nonneg hx_0.2.le fun t ht ↦
        (Real.rpow_pos_of_pos (by linarith [hx.1, ht.1]) _).le)).trans (hstep_int x hx_0).1
    have hint_le : (∫ t in x..(0 : ℝ), (1 + t) ^ (-1 - β)) ≤ γ⁻¹ * (1 + x) ^ (-γ) :=
      ((intervalIntegral.integral_mono_on hx_0.2.le (hi_one hx_0 β) (hi_one hx_0 γ) fun t ht ↦
        Real.rpow_le_rpow_of_exponent_ge (by linarith [hx.1, ht.1]) (by linarith [ht.2])
          (by linarith [hβγ])).trans_eq (integral_one_add_rpow_ne_zero hγ_pos.ne' hx_0)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hγ_pos.le))
    have habs : |jacobiZeroSol2 α β x| ≤ (c₂ / γ) * (1 + x) ^ (-γ) := by
      rw [abs_of_nonpos (by linarith)]
      exact (hstep_int x hx_0).2.trans
        ((mul_le_mul_of_nonneg_left hint_le hc₂.le).trans_eq (by ring))
    have hsq : |jacobiZeroSol2 α β x| ^ 2 ≤ (c₂ / γ) ^ 2 * (1 + x) ^ (-2 * γ) := by
      rw [show -2 * γ = (-γ) * (2 : ℝ) by ring, Real.rpow_mul hx1.le, Real.rpow_two, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [Real.norm_of_nonneg (mul_nonneg hr_pos.le (sq_nonneg _)), Complex.norm_real,
      Real.norm_eq_abs, ← hmul_rpow hx1 (c₂ / γ) γ]
    exact mul_le_mul_of_nonneg_left hsq hr_pos.le
/-- `jacobiZeroSol2 α β` satisfies `MemL2NearRight` near `+1` iff `α ∈ Set.Ioo (-1) 1`. -/
theorem memL2NearRight_jacobiZeroSol2_iff (α β : ℝ) : MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ)
    : EReal) (jacobiR α β) (fun x ↦ (jacobiZeroSol2 α β x : ℂ)) ↔ α ∈ Set.Ioo (-1) 1 := by
  rw [← memL2NearLeft_jacobiZeroSol2_iff β α]; constructor
  · rintro ⟨c, hc, hm⟩
    refine ⟨-c, by
      rw [openInterval_coe_coe] at hc ⊢; exact ⟨by linarith [hc.2], by linarith [hc.1]⟩, ?_⟩
    have hm' := hm.comp_measurePreserving (measurePreserving_neg_slMeasure (c : EReal) ((1 : ℝ) :
      EReal) (jacobiR α β))
    rw [← EReal.coe_neg, ← EReal.coe_neg,
      congrArg (slMeasure _ _) (funext (jacobiR_neg α β))] at hm'
    exact hm'.neg.ae_eq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.neg_apply, Function.comp_apply]; rw [jacobiZeroSol2_neg]; push_cast; ring)
  · rintro ⟨c, hc, hm⟩
    refine ⟨-c, by
      rw [openInterval_coe_coe] at hc ⊢; exact ⟨by linarith [hc.2], by linarith [hc.1]⟩, ?_⟩
    have hm' := hm.comp_measurePreserving (measurePreserving_neg_slMeasure ((-1 : ℝ) : EReal) (c
      : EReal) (jacobiR β α))
    rw [← EReal.coe_neg, ← EReal.coe_neg, neg_neg,
      congrArg (slMeasure _ _) (funext (jacobiR_neg β α))] at hm'
    exact hm'.neg.ae_eq (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.neg_apply, Function.comp_apply]; rw [jacobiZeroSol2_neg]; push_cast; ring)

/-! ### 3. Canonical `z = 0` Principal and Nonprincipal Solutions near `∓1` -/
/-- At `z = 0`, `jacobiY1Neg α β 0 x = 1` identically. -/
theorem jacobiY1Neg_zero_eq_one (α β x : ℝ) : jacobiY1Neg α β 0 x = 1 := by
  rw [jacobiY1Neg_apply, congrFun (ordinaryHypergeometric_eq_tsum _ _ _) _, tsum_eq_single 0]
  · simp
  · intro n hn
    have hzero : (ascPochhammer ℂ n).eval (jacobiParamA α β (jacobiSigma α β 0)) *
        (ascPochhammer ℂ n).eval (jacobiParamA α β (-jacobiSigma α β 0)) = 0 := by
      rw [ascPochhammer_jacobiParamA_mul_neg_jacobiSigma]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn)) (by simp)
    rw [smul_eq_mul, show (Nat.factorial n : ℂ)⁻¹ *
        (ascPochhammer ℂ n).eval (jacobiParamA α β (jacobiSigma α β 0)) *
        (ascPochhammer ℂ n).eval (jacobiParamA α β (-jacobiSigma α β 0)) *
        ((ascPochhammer ℂ n).eval (1 + (β : ℂ)))⁻¹ * (((1 + x) / 2 : ℝ) : ℂ) ^ n =
      (Nat.factorial n : ℂ)⁻¹ * ((ascPochhammer ℂ n).eval (jacobiParamA α β (jacobiSigma α β 0)) *
        (ascPochhammer ℂ n).eval (jacobiParamA α β (-jacobiSigma α β 0))) *
        ((ascPochhammer ℂ n).eval (1 + (β : ℂ)))⁻¹ * (((1 + x) / 2 : ℝ) : ℂ) ^ n by ring,
      hzero]
    ring
/-- At `z = 0`, `jacobiY1Pos α β 0 x = 1` identically. -/
theorem jacobiY1Pos_zero_eq_one (α β x : ℝ) : jacobiY1Pos α β 0 x = 1 := by
  rw [jacobiY1Pos_eq_jacobiY1Neg]; exact jacobiY1Neg_zero_eq_one β α (-x)
/-- Canonical `z = 0` principal solution `u_{-1,α,β}(0, x)` of `τ_{α,β} y = 0` near `x = -1`. -/
def jacobiPrincipalNeg (α β x : ℝ) : ℝ := if β < 0 then ∫ t in (-1 : ℝ)..x, (jacobiP α β t)⁻¹
  else 1
/-- Definitional unfolding of `jacobiPrincipalNeg`. -/
theorem jacobiPrincipalNeg_def (α β : ℝ) : jacobiPrincipalNeg α β = fun x ↦ if β < 0 then ∫ t in
    (-1 : ℝ)..x, (jacobiP α β t)⁻¹ else 1 := by rfl
/-- Pointwise evaluation of `jacobiPrincipalNeg`. -/
@[simp, grind =] theorem jacobiPrincipalNeg_apply (α β x : ℝ) : jacobiPrincipalNeg α β x = if β <
    0 then ∫ t in (-1 : ℝ)..x, (jacobiP α β t)⁻¹ else 1 := by rfl
/-- Quasi-derivative `u_{-1,α,β}^{[1]}(0, x)` of `jacobiPrincipalNeg α β`. -/
def jacobiPrincipalNegQuasi (_α β _x : ℝ) : ℝ := if β < 0 then 1 else 0
/-- Definitional unfolding of `jacobiPrincipalNegQuasi`. -/
theorem jacobiPrincipalNegQuasi_def (α β : ℝ) : jacobiPrincipalNegQuasi α β = fun _ ↦ if β < 0
    then 1 else 0 := by rfl
/-- Pointwise evaluation of `jacobiPrincipalNegQuasi`. -/
@[simp, grind =] theorem jacobiPrincipalNegQuasi_apply (α β x : ℝ) : jacobiPrincipalNegQuasi α β
    x = if β < 0 then 1 else 0 := by rfl
/-- Canonical `z = 0` nonprincipal solution `û_{-1,α,β}(0, x)` near `x = -1`. -/
def jacobiNonprincipalNeg (α β x : ℝ) : ℝ := if β < 0 then 1 else if β = 0 then -(2 : ℝ) ^ (-α -
  1) * (jacobiY2ZeroNeg α 0 x).re else if β < 1 then (2 : ℝ) ^ (-α - 1) * β⁻¹ * (jacobiY2Neg α β
  0 x).re else -jacobiZeroSol2 α β x
/-- Definitional unfolding of `jacobiNonprincipalNeg`. -/
theorem jacobiNonprincipalNeg_def (α β : ℝ) : jacobiNonprincipalNeg α β = fun x ↦ if β < 0 then 1
    else if β = 0 then -(2 : ℝ) ^ (-α - 1) * (jacobiY2ZeroNeg α 0 x).re else if β < 1 then (2 :
    ℝ) ^ (-α - 1) * β⁻¹ * (jacobiY2Neg α β 0 x).re else -jacobiZeroSol2 α β x := by rfl
/-- Pointwise evaluation of `jacobiNonprincipalNeg`. -/
@[simp, grind =] theorem jacobiNonprincipalNeg_apply (α β x : ℝ) : jacobiNonprincipalNeg α β x =
    if β < 0 then 1 else if β = 0 then -(2 : ℝ) ^ (-α - 1) * (jacobiY2ZeroNeg α 0 x).re else if β
    < 1 then (2 : ℝ) ^ (-α - 1) * β⁻¹ * (jacobiY2Neg α β 0 x).re else -jacobiZeroSol2 α β x := by
    rfl
/-- Quasi-derivative `û_{-1,α,β}^{[1]}(0, x)` of `jacobiNonprincipalNeg α β`. -/
def jacobiNonprincipalNegQuasi (α β x : ℝ) : ℝ := if β < 0 then 0 else if β = 0 then -(2 : ℝ) ^
  (-α - 1) * (jacobiP α 0 x * (deriv (jacobiY2ZeroNeg α 0) x).re) else if β < 1 then (2 : ℝ) ^
  (-α - 1) * β⁻¹ * (jacobiP α β x * (deriv (jacobiY2Neg α β 0) x).re) else -1
/-- Definitional unfolding of `jacobiNonprincipalNegQuasi`. -/
theorem jacobiNonprincipalNegQuasi_def (α β : ℝ) : jacobiNonprincipalNegQuasi α β = fun x ↦ if β
    < 0 then 0 else if β = 0 then -(2 : ℝ) ^ (-α - 1) * (jacobiP α 0 x * (deriv (jacobiY2ZeroNeg
    α 0) x).re) else if β < 1 then (2 : ℝ) ^ (-α - 1) * β⁻¹ * (jacobiP α β x * (deriv
    (jacobiY2Neg α β 0) x).re) else -1 := by rfl
/-- Pointwise evaluation of `jacobiNonprincipalNegQuasi`. -/
@[simp, grind =] theorem jacobiNonprincipalNegQuasi_apply (α β x : ℝ) :
    jacobiNonprincipalNegQuasi α β x = if β < 0 then 0 else if β = 0 then -(2 : ℝ) ^ (-α - 1) *
    (jacobiP α 0 x * (deriv (jacobiY2ZeroNeg α 0) x).re) else if β < 1 then (2 : ℝ) ^ (-α - 1) *
    β⁻¹ * (jacobiP α β x * (deriv (jacobiY2Neg α β 0) x).re) else -1 := by rfl
/-- Canonical `z = 0` principal solution `u_{+1,α,β}(0, x)` of `τ_{α,β} y = 0` near `x = +1`. -/
def jacobiPrincipalPos (α β x : ℝ) : ℝ := if α < 0 then -jacobiPrincipalNeg β α (-x) else 1
/-- Definitional unfolding of `jacobiPrincipalPos`. -/
theorem jacobiPrincipalPos_def (α β : ℝ) : jacobiPrincipalPos α β = fun x ↦ if α < 0 then
    -jacobiPrincipalNeg β α (-x) else 1 := by rfl
/-- Pointwise evaluation of `jacobiPrincipalPos`. -/
@[simp, grind =] theorem jacobiPrincipalPos_apply (α β x : ℝ) : jacobiPrincipalPos α β x = if α <
    0 then -jacobiPrincipalNeg β α (-x) else 1 := by rfl
/-- Quasi-derivative `u_{+1,α,β}^{[1]}(0, x)` of `jacobiPrincipalPos α β`. -/
def jacobiPrincipalPosQuasi (α _β _x : ℝ) : ℝ := if α < 0 then 1 else 0
/-- Definitional unfolding of `jacobiPrincipalPosQuasi`. -/
theorem jacobiPrincipalPosQuasi_def (α β : ℝ) : jacobiPrincipalPosQuasi α β = fun _ ↦ if α < 0
    then 1 else 0 := by rfl
/-- Pointwise evaluation of `jacobiPrincipalPosQuasi`. -/
@[simp, grind =] theorem jacobiPrincipalPosQuasi_apply (α β x : ℝ) : jacobiPrincipalPosQuasi α β
    x = if α < 0 then 1 else 0 := by rfl
/-- Canonical `z = 0` nonprincipal solution `û_{+1,α,β}(0, x)` near `x = +1`. -/
def jacobiNonprincipalPos (α β x : ℝ) : ℝ := if α < 0 then 1 else -jacobiNonprincipalNeg β α (-x)
/-- Definitional unfolding of `jacobiNonprincipalPos`. -/
theorem jacobiNonprincipalPos_def (α β : ℝ) : jacobiNonprincipalPos α β = fun x ↦ if α < 0 then 1
    else -jacobiNonprincipalNeg β α (-x) := by rfl
/-- Pointwise evaluation of `jacobiNonprincipalPos`. -/
@[simp, grind =] theorem jacobiNonprincipalPos_apply (α β x : ℝ) : jacobiNonprincipalPos α β x =
    if α < 0 then 1 else -jacobiNonprincipalNeg β α (-x) := by rfl
/-- Quasi-derivative `û_{+1,α,β}^{[1]}(0, x)` of `jacobiNonprincipalPos α β`. -/
def jacobiNonprincipalPosQuasi (α β x : ℝ) : ℝ := if α < 0 then 0 else jacobiNonprincipalNegQuasi
  β α (-x)
/-- Definitional unfolding of `jacobiNonprincipalPosQuasi`. -/
theorem jacobiNonprincipalPosQuasi_def (α β : ℝ) : jacobiNonprincipalPosQuasi α β = fun x ↦ if α
    < 0 then 0 else jacobiNonprincipalNegQuasi β α (-x) := by rfl
/-- Pointwise evaluation of `jacobiNonprincipalPosQuasi`. -/
@[simp, grind =] theorem jacobiNonprincipalPosQuasi_apply (α β x : ℝ) :
    jacobiNonprincipalPosQuasi α β x = if α < 0 then 0 else jacobiNonprincipalNegQuasi β α (-x)
    := by rfl
/-- Real-valuedness of `jacobiY2ZeroNeg α 0` on `(-1, 1)`. -/
theorem jacobiY2ZeroNeg_zero_eq_ofReal_re (α : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    jacobiY2ZeroNeg α 0 x = ((jacobiY2ZeroNeg α 0 x).re : ℂ) := by
  have hc := conj_jacobiY2ZeroNeg α 0 hx; rw [map_zero] at hc
  exact (Complex.conj_eq_iff_re.mp hc).symm
/-- Real-valuedness of `jacobiY2Neg α β 0` on `(-1, 1)`. -/
theorem jacobiY2Neg_zero_eq_ofReal_re (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : jacobiY2Neg α
    β 0 x = ((jacobiY2Neg α β 0 x).re : ℂ) := by
  have hc := conj_jacobiY2Neg α β 0 hx; rw [map_zero] at hc
  exact (Complex.conj_eq_iff_re.mp hc).symm
/-- Constant-value quasi-derivative `p(x) y_{2,α,0,-1}'(0, x) = 2^(α + 1)` on `(-1, 1)`. -/
theorem jacobiP_mul_deriv_jacobiY2ZeroNeg_zero (α : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    (jacobiP α 0 x : ℂ) * deriv (jacobiY2ZeroNeg α 0) x = (2 : ℂ) ^ ((α : ℂ) + 1) := by
  have hW := wronskian_jacobiY1Neg_jacobiY2ZeroNeg α 0 hx
  have hev : jacobiY1Neg α 0 0 =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := Filter.Eventually.of_forall
    (jacobiY1Neg_zero_eq_one α 0)
  rw [jacobiY1Neg_zero_eq_one α 0 x, hev.deriv_eq, deriv_const, one_mul, zero_mul, sub_zero] at hW
  have hp : (jacobiP α 0 x : ℂ) = ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) := by
    rw [jacobiP_apply, Complex.ofReal_mul, zero_add, Real.rpow_one, Complex.ofReal_cpow
      (sub_pos.mpr hx.2).le]; push_cast; rfl
  rwa [hp]
/-- Constant quasi-derivative `p(x) y_{2,α,β,-1}'(0, x) = -β 2^(α + 1)` on `(-1, 1)`. -/
theorem jacobiP_mul_deriv_jacobiY2Neg_zero (α : ℝ) {β : ℝ} (hβ0 : β ≠ 0) (hβ : β ∈ Set.Ioo (-1)
    1) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) : (jacobiP α β x : ℂ) * deriv (jacobiY2Neg α β 0) x =
    -(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) := by
  have hW := wronskian_jacobiY1Neg_jacobiY2Neg α hβ0
    (fun n ↦ by linarith [hβ.1, Nat.cast_nonneg (α := ℝ) n])
    (fun n ↦ by linarith [hβ.2, Nat.cast_nonneg (α := ℝ) n]) 0 hx
  have hev : jacobiY1Neg α β 0 =ᶠ[𝓝 x] fun _ ↦ (1 : ℂ) := Filter.Eventually.of_forall
    (jacobiY1Neg_zero_eq_one α β)
  rw [jacobiY1Neg_zero_eq_one α β x, hev.deriv_eq, deriv_const, one_mul, zero_mul, sub_zero] at hW
  have hp : (jacobiP α β x : ℂ) =
      ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) := by
    rw [jacobiP_apply, Complex.ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr hx.2).le,
      Complex.ofReal_cpow (by linarith [hx.1])]; push_cast; rfl
  rwa [hp]
private lemma two_cpow_add_one_eq_ofReal (α : ℝ) : (2 : ℂ) ^ ((α : ℂ) + 1) = (((2 : ℝ) ^ (α + 1)
    : ℝ) : ℂ) := by rw [Complex.ofReal_cpow two_pos.le]; push_cast; rfl
private lemma two_rpow_neg_mul_pos (α : ℝ) : (2 : ℝ) ^ (-α - 1) * (2 : ℝ) ^ (α + 1) = 1 := by
  rw [← Real.rpow_add two_pos, show -α - 1 + (α + 1) = 0 by ring, Real.rpow_zero]
/-- For `0 ≤ β`, `jacobiNonprincipalNegQuasi α β x = -1` on `(-1, 1)`. -/
theorem jacobiNonprincipalNegQuasi_eq_neg_one (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) {x : ℝ} (hx : x ∈
    Set.Ioo (-1) 1) : jacobiNonprincipalNegQuasi α β x = -1 := by
  rw [jacobiNonprincipalNegQuasi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hβ0)]
  split_ifs with h0 h1
  · subst h0; have hre := congrArg Complex.re (jacobiP_mul_deriv_jacobiY2ZeroNeg_zero α hx)
    rw [Complex.re_ofReal_mul, two_cpow_add_one_eq_ofReal, Complex.ofReal_re] at hre
    rw [hre, neg_mul, two_rpow_neg_mul_pos]
  · have hre := congrArg Complex.re (jacobiP_mul_deriv_jacobiY2Neg_zero α h0 ⟨by linarith, h1⟩ hx)
    rw [Complex.re_ofReal_mul, two_cpow_add_one_eq_ofReal, ← Complex.ofReal_neg, ←
      Complex.ofReal_mul, Complex.ofReal_re] at hre
    rw [hre, show (2 : ℝ) ^ (-α - 1) * β⁻¹ * (-β * (2 : ℝ) ^ (α + 1)) =
      -(((2 : ℝ) ^ (-α - 1) * (2 : ℝ) ^ (α + 1)) * (β⁻¹ * β)) by ring,
      two_rpow_neg_mul_pos, inv_mul_cancel₀ h0, mul_one]
  · rfl
/-- Decomposition of `jacobiPrincipalNeg α β` via `jacobiZeroSol2 α β` when `β < 0`. -/
theorem jacobiPrincipalNeg_eq_add_jacobiZeroSol2 (α : ℝ) {β : ℝ} (hβ : β < 0) {x : ℝ} (hx : x ∈
    Set.Ioo (-1) 1) : jacobiPrincipalNeg α β x = (∫ t in (-1 : ℝ)..0, (jacobiP α β t)⁻¹) +
    jacobiZeroSol2 α β x := by
  rw [jacobiPrincipalNeg_apply, ite_eq_left_iff.mpr fun h ↦ absurd hβ h, jacobiZeroSol2_apply]
  have h1 : IntervalIntegrable (fun t ↦ (jacobiP α β t)⁻¹) volume (-1) 0 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
      ((integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff α β).mpr hβ)
  have hsub : Set.uIcc (0 : ℝ) x ⊆ Set.Ioo (-1) 1 := by
    rcases le_total 0 x with hle | hge
    · rw [uIcc_of_le hle]; exact Icc_subset_Ioo (by norm_num) hx.2
    · rw [uIcc_of_ge hge]; exact Icc_subset_Ioo hx.1 (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 (((continuousOn_inv_jacobiP α β).mono
    hsub).intervalIntegrable (μ := volume))]
  exact congrArg _ (intervalIntegral.integral_congr fun t ht ↦ inv_jacobiP_eq α β (hsub ht))
private lemma isSLQuasiSol_congr_on {a b : EReal} {p q r : ℝ → ℝ} (_h : Hypothesis2_1 a b p q r)
    {g₀ g₁ f g₀' g₁' f' : ℝ → ℂ} (hg : IsSLQuasiSol a b p q r g₀ g₁ f) (h0 : EqOn g₀ g₀'
    (openInterval a b)) (h1 : EqOn g₁ g₁' (openInterval a b)) (hf : EqOn f f' (openInterval a b))
    : IsSLQuasiSol a b p q r g₀' g₁' f' := by
  refine ⟨⟨hg.1.1.congr h0.symm, hg.1.2.1.congr h1.symm, fun c d hc hd hcd ↦ ?_⟩, hg.2.1.congr
    ?_, fun c d hc hd hcd ↦ ?_⟩
  · have hsub := Icc_subset_openInterval hc hd; obtain ⟨hac, heq⟩ := hg.1.2.2 c d hc hd hcd
    exact ⟨hac.congr (fun t ht ↦ h0 (hsub (uIcc_of_le hcd ▸ ht))), by
      rw [← h0 hd, ← h0 hc, heq]; exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hcd] at ht; rw [h1 (hsub ht)]⟩
  · filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a b)] with t ht
    rw [hf ht]
  · have hsub := Icc_subset_openInterval hc hd; obtain ⟨hac, heq⟩ := hg.2.2 c d hc hd hcd
    exact ⟨hac.congr (fun t ht ↦ h1 (hsub (uIcc_of_le hcd ▸ ht))), by
      rw [← h1 hd, ← h1 hc, heq]; exact intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hcd] at ht; rw [h0 (hsub ht), hf (hsub ht)]⟩
private lemma exists_ne_zero_of_const_quasiDeriv {α β c : ℝ} {u₀ u₁ : ℝ → ℝ} (hc0 : c ≠ 0) (hsol
    : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β)
    (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ)) (fun _ ↦ 0)) (hu₁ : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, u₁ x
    = c) : ∃ x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal), u₀ x ≠ 0 := by
  by_contra hall; push Not at hall; have hoo := openInterval_coe_coe (-1) 1
  have hc : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by rw [hoo]; norm_num
  have hd : (1 / 2 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; norm_num
  have hsub : Set.Icc (0 : ℝ) (1 / 2) ⊆ Set.Ioo (-1) 1 := Icc_subset_Ioo (by norm_num)
    (by norm_num)
  have heq : (u₀ (1 / 2) : ℂ) - (u₀ 0 : ℂ) = ∫ t in (0 : ℝ)..(1 / 2), ((jacobiP α β t)⁻¹ : ℂ) *
      (u₁ t : ℂ) := (hsol.1.2.2 0 (1 / 2) hc hd (by norm_num)).2
  rw [hall _ hd, hall _ hc, sub_self, show (∫ t in (0 : ℝ)..(1 / 2), ((jacobiP α β t)⁻¹ : ℂ) *
      (u₁ t : ℂ)) = Complex.ofReal (c * ∫ t in (0 : ℝ)..(1 / 2), (jacobiP α β t)⁻¹) by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le (by norm_num)] at ht
    rw [hu₁ t (hsub ht), Complex.ofReal_mul, Complex.ofReal_inv, mul_comm]] at heq
  have hpos : 0 < ∫ t in (0 : ℝ)..(1 / 2), (jacobiP α β t)⁻¹ := intervalIntegral.integral_pos
    (by norm_num) ((continuousOn_inv_jacobiP α β).mono hsub) (fun t ht ↦ inv_nonneg.mpr
      (jacobiP_pos α β (hsub ⟨ht.1.le, ht.2⟩)).le) ⟨0, ⟨le_rfl, by norm_num⟩, inv_pos.mpr
      (jacobiP_pos α β (by norm_num))⟩
  exact mul_ne_zero hc0 hpos.ne' (Complex.ofReal_eq_zero.mp heq.symm)
private lemma isRealSLHomSol_one_congr (α β : ℝ) {u₀ u₁ : ℝ → ℝ} (h0 : ∀ x, u₀ x = 1)
    (h1 : ∀ x, u₁ x = 0) : IsRealSLHomSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β)
    (jacobiQ α β) (jacobiR α β) 0 u₀ u₁ := by
  rw [isRealSLHomSol_iff]; exact ⟨isSLQuasiSol_congr_on (jacobiHyp2_1 α β)
    (isSLQuasiSol_one_jacobi α β) (fun x _ ↦ by simp [h0 x]) (fun x _ ↦ by simp [h1 x])
    (fun _ _ ↦ by simp), 0, by rw [openInterval_coe_coe]; norm_num, by simp [h0 0]⟩
private lemma isRealSLHomSol_congr_jacobi {α β : ℝ} {u₀ u₁ v₀ v₁ : ℝ → ℝ} (hu : IsRealSLHomSol
    ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β) 0 u₀ u₁)
    (h0 : ∀ x, u₀ x = v₀ x) (h1 : ∀ x, u₁ x = v₁ x) : IsRealSLHomSol ((-1 : ℝ) : EReal) ((1 : ℝ)
    : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β) 0 v₀ v₁ := by
  rw [isRealSLHomSol_iff] at hu ⊢; obtain ⟨x, hx, hne⟩ := hu.2
  exact ⟨isSLQuasiSol_congr_on (jacobiHyp2_1 α β) hu.1 (fun t _ ↦ by simp [h0 t])
    (fun t _ ↦ by simp [h1 t]) (fun t _ ↦ by simp [h0 t]), x, hx, by rwa [← h0 x]⟩
/-- `(jacobiPrincipalNeg α β, jacobiPrincipalNegQuasi α β)` satisfies `IsRealSLHomSol` at `0`. -/
theorem isRealSLHomSol_jacobiPrincipalNeg (α β : ℝ) : IsRealSLHomSol ((-1 : ℝ) : EReal) ((1 : ℝ)
    : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β) 0 (jacobiPrincipalNeg α β)
    (jacobiPrincipalNegQuasi α β) := by
  by_cases hβ : β < 0
  · rw [isRealSLHomSol_iff]; have h := jacobiHyp2_1 α β
    have hsol : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β)
        (jacobiR α β) (fun t ↦ (jacobiPrincipalNeg α β t : ℂ))
        (fun t ↦ (jacobiPrincipalNegQuasi α β t : ℂ)) (fun _ ↦ 0) :=
      isSLQuasiSol_congr_on h
        (((isSLQuasiSol_one_jacobi α β).smul ((∫ t in (-1 : ℝ)..0, (jacobiP α β t)⁻¹ : ℝ) : ℂ)
          ).add h (isSLQuasiSol_jacobiZeroSol2 α β))
        (fun x hx ↦ by
          rw [openInterval_coe_coe] at hx
          rw [jacobiPrincipalNeg_eq_add_jacobiZeroSol2 α hβ hx, Complex.ofReal_add, mul_one])
        (fun _ _ ↦ by simp [hβ]) (fun _ _ ↦ by simp)
    exact ⟨isSLQuasiSol_congr_on h hsol (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp),
      exists_ne_zero_of_const_quasiDeriv one_ne_zero hsol fun _ _ ↦ by simp [hβ]⟩
  · exact isRealSLHomSol_one_congr α β (fun _ ↦ by simp [hβ]) (fun _ ↦ by simp [hβ])
/-- `(jacobiNonprincipalNeg α β, jacobiNonprincipalNegQuasi α β)` satisfies `IsRealSLHomSol`. -/
theorem isRealSLHomSol_jacobiNonprincipalNeg (α β : ℝ) : IsRealSLHomSol ((-1 : ℝ) : EReal) ((1 :
    ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β) 0 (jacobiNonprincipalNeg α β)
    (jacobiNonprincipalNegQuasi α β) := by
  by_cases hβ : β < 0
  · exact isRealSLHomSol_one_congr α β (fun _ ↦ by simp [hβ]) (fun _ ↦ by simp [hβ])
  · rw [isRealSLHomSol_iff]; have h := jacobiHyp2_1 α β; have hβ0 : 0 ≤ β := not_lt.mp hβ
    have h2c : (((2 : ℝ) ^ (-α - 1) : ℝ) : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) = 1 := by
      rw [two_cpow_add_one_eq_ofReal, ← Complex.ofReal_mul, two_rpow_neg_mul_pos,
        Complex.ofReal_one]
    have hsol : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β)
        (jacobiR α β) (fun t ↦ (jacobiNonprincipalNeg α β t : ℂ))
        (fun t ↦ (jacobiNonprincipalNegQuasi α β t : ℂ)) (fun _ ↦ 0) := by
      by_cases hz : β = 0
      · subst hz; refine isSLQuasiSol_congr_on h
          ((isSLQuasiSol_jacobiY2ZeroNeg α 0).smul ((-(2 : ℝ) ^ (-α - 1) : ℝ) : ℂ))
          (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ by simp)
        · rw [openInterval_coe_coe] at hx; conv_lhs => rw [jacobiY2ZeroNeg_zero_eq_ofReal_re α hx]
          rw [jacobiNonprincipalNeg_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hβ,
            ite_eq_left_iff.mpr fun h0 ↦ absurd rfl h0]; push_cast; ring
        · rw [openInterval_coe_coe] at hx; rw [jacobiNonprincipalNegQuasi_eq_neg_one α le_rfl hx,
            jacobiP_mul_deriv_jacobiY2ZeroNeg_zero α hx]; push_cast; linear_combination -h2c
      · by_cases h1 : β < 1
        · refine isSLQuasiSol_congr_on h ((isSLQuasiSol_jacobiY2Neg α
              (Or.inr fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]) 0).smul
              (((2 : ℝ) ^ (-α - 1) * β⁻¹ : ℝ) : ℂ))
            (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ by simp)
          · rw [openInterval_coe_coe] at hx; conv_lhs => rw [jacobiY2Neg_zero_eq_ofReal_re α β hx]
            rw [jacobiNonprincipalNeg_apply, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hβ,
              ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hz, ite_eq_left_iff.mpr fun h0 ↦ absurd h1
              h0]; push_cast; ring
          · rw [openInterval_coe_coe] at hx; rw [jacobiNonprincipalNegQuasi_eq_neg_one α hβ0 hx,
              jacobiP_mul_deriv_jacobiY2Neg_zero α hz ⟨by linarith, h1⟩ hx]
            have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz; push_cast
            rw [show (((2 : ℝ) ^ (-α - 1) : ℝ) : ℂ) * (β : ℂ)⁻¹ *
                (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1)) =
              -(((((2 : ℝ) ^ (-α - 1) : ℝ) : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
                ((β : ℂ)⁻¹ * (β : ℂ))) by ring, h2c, inv_mul_cancel₀ hβc, mul_one]
        · exact isSLQuasiSol_congr_on h ((isSLQuasiSol_jacobiZeroSol2 α β).smul (-1))
            (fun _ _ ↦ by simp [hβ, hz, h1]) (fun _ _ ↦ by simp [hβ, hz, h1]) (fun _ _ ↦ by simp)
    exact ⟨isSLQuasiSol_congr_on h hsol (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp),
      exists_ne_zero_of_const_quasiDeriv (by norm_num : (-1 : ℝ) ≠ 0) hsol fun _ hx ↦
        jacobiNonprincipalNegQuasi_eq_neg_one α hβ0 hx⟩
/-- Normalized Wronskian `W(û_{-1,α,β}(0), u_{-1,α,β}(0)) = 1` on `(-1, 1)` for all `α, β ∈ ℝ`. -/
theorem wronskian_jacobiNonprincipalNeg_jacobiPrincipalNeg (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo
    (-1) 1) : jacobiNonprincipalNeg α β x * jacobiPrincipalNegQuasi α β x -
    jacobiNonprincipalNegQuasi α β x * jacobiPrincipalNeg α β x = 1 := by
  by_cases hβ : β < 0
  · simp [hβ]
  · rw [jacobiPrincipalNeg_apply, jacobiPrincipalNegQuasi_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h hβ, ite_eq_right_iff.mpr fun h ↦ absurd h hβ,
      jacobiNonprincipalNegQuasi_eq_neg_one α (not_lt.mp hβ) hx]; ring
/-- Normalized Wronskian `W(û_{+1,α,β}(0), u_{+1,α,β}(0)) = 1` on `(-1, 1)` for all `α, β ∈ ℝ`. -/
theorem wronskian_jacobiNonprincipalPos_jacobiPrincipalPos (α β : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo
    (-1) 1) : jacobiNonprincipalPos α β x * jacobiPrincipalPosQuasi α β x -
    jacobiNonprincipalPosQuasi α β x * jacobiPrincipalPos α β x = 1 := by
  by_cases hα : α < 0
  · simp [hα]
  · have hmx : -x ∈ Set.Ioo (-1) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    rw [jacobiPrincipalPos_apply, jacobiPrincipalPosQuasi_apply,
      jacobiNonprincipalPosQuasi_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hα,
      ite_eq_right_iff.mpr fun h ↦ absurd h hα, ite_eq_right_iff.mpr fun h ↦ absurd h hα,
      jacobiNonprincipalNegQuasi_eq_neg_one β (not_lt.mp hα) hmx]; ring
private lemma isRealSLHomSol_reflect_jacobi {α β : ℝ} {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol ((-1 :
    ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP β α) (jacobiQ β α) (jacobiR β α) 0 u₀ u₁) :
    IsRealSLHomSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β)
    0 (fun x ↦ -u₀ (-x)) (fun x ↦ u₁ (-x)) := by
  have href := (hu.reflect (jacobiHyp2_1 β α)).const_mul (k := (-1 : ℝ)) (by norm_num)
  rw [show -((1 : ℝ) : EReal) = ((-1 : ℝ) : EReal) by rw [← EReal.coe_neg],
    show -((-1 : ℝ) : EReal) = ((1 : ℝ) : EReal) by rw [← EReal.coe_neg, neg_neg],
    show (fun x ↦ jacobiP β α (-x)) = jacobiP α β from funext (jacobiP_neg β α),
    show (fun x ↦ jacobiQ β α (-x)) = jacobiQ α β from rfl,
    show (fun x ↦ jacobiR β α (-x)) = jacobiR α β from funext (jacobiR_neg β α)] at href
  exact isRealSLHomSol_congr_jacobi href (fun _ ↦ by simp) (fun _ ↦ by simp)
/-- `(jacobiPrincipalPos α β, jacobiPrincipalPosQuasi α β)` satisfies `IsRealSLHomSol` at `0`. -/
theorem isRealSLHomSol_jacobiPrincipalPos (α β : ℝ) : IsRealSLHomSol ((-1 : ℝ) : EReal) ((1 : ℝ)
    : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β) 0 (jacobiPrincipalPos α β)
    (jacobiPrincipalPosQuasi α β) := by
  by_cases hα : α < 0
  · exact isRealSLHomSol_congr_jacobi
      (isRealSLHomSol_reflect_jacobi (isRealSLHomSol_jacobiPrincipalNeg β α))
      (fun _ ↦ by simp [hα]) (fun _ ↦ by simp [hα])
  · exact isRealSLHomSol_one_congr α β (fun _ ↦ by simp [hα]) (fun _ ↦ by simp [hα])
/-- `(jacobiNonprincipalPos α β, jacobiNonprincipalPosQuasi α β)` satisfies `IsRealSLHomSol`. -/
theorem isRealSLHomSol_jacobiNonprincipalPos (α β : ℝ) : IsRealSLHomSol ((-1 : ℝ) : EReal) ((1 :
    ℝ) : EReal) (jacobiP α β) (jacobiQ α β) (jacobiR α β) 0 (jacobiNonprincipalPos α β)
    (jacobiNonprincipalPosQuasi α β) := by
  by_cases hα : α < 0
  · exact isRealSLHomSol_one_congr α β (fun _ ↦ by simp [hα]) (fun _ ↦ by simp [hα])
  · exact isRealSLHomSol_congr_jacobi
      (isRealSLHomSol_reflect_jacobi (isRealSLHomSol_jacobiNonprincipalNeg β α))
      (fun _ ↦ by simp [hα]) (fun _ ↦ by simp [hα])

/-! ### 4. Orthonormal Jacobi Polynomial `HilbertBasis` in `jacobiHilbert α β` -/
private lemma slMeasure_jacobiR_eq_jacobiMeasure (α β : ℝ) : slMeasure ((-1 : ℝ) : EReal) ((1 :
    ℝ) : EReal) (jacobiR α β) = Polynomial.jacobiMeasure α β := by
  rw [slMeasure_def, openInterval_coe_coe, Polynomial.jacobiMeasure_def,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  congr 1; ext x; rw [jacobiR_eq_jacobiWeight]
private lemma exists_integrable_exp_slMeasure_jacobiR {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : ∃ a
    : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ((volume.restrict (openInterval ((-1
    : ℝ) : EReal) ((1 : ℝ) : EReal))).withDensity fun x ↦ ENNReal.ofReal (jacobiR α β x)) := by
  refine ⟨1, zero_lt_one, ?_⟩
  rw [← slMeasure_def, slMeasure_jacobiR_eq_jacobiMeasure]
  exact Polynomial.integrable_of_continuousOn_jacobiMeasure hα hβ (Real.continuous_exp.comp
    (continuous_const.mul continuous_abs)).continuousOn
/-- Orthonormal Jacobi polynomial `HilbertBasis` in `jacobiHilbert α β` (`-1 < α`, `-1 < β`). -/
def jacobiHilbertBasis {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    HilbertBasis ℕ ℂ (jacobiHilbert α β) :=
  let μ : Measure ℝ := volume.restrict (openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal))
  have hwnn : ∀ᵐ x ∂μ, 0 ≤ jacobiR α β x := by
    dsimp only [μ]; rw [openInterval_coe_coe]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx using (jacobiR_pos α β hx).le
  have hwm : AEMeasurable (jacobiR α β) μ := by
    dsimp only [μ]; rw [openInterval_coe_coe]
    exact (continuousOn_jacobiR α β).aestronglyMeasurable measurableSet_Ioo |>.aemeasurable
  have horth : ∀ m n : ℕ, (∫ x, (Polynomial.orthonormalJacobiPoly α β m).eval x *
      (Polynomial.orthonormalJacobiPoly α β n).eval x * jacobiR α β x ∂μ) =
        if m = n then (1 : ℝ) else 0 := fun m n ↦ by
    dsimp only [μ]; rw [openInterval_coe_coe, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      show (fun x : ℝ ↦ (Polynomial.orthonormalJacobiPoly α β m).eval x *
          (Polynomial.orthonormalJacobiPoly α β n).eval x * jacobiR α β x) =
        fun x ↦ Polynomial.jacobiWeight α β x * (Polynomial.orthonormalJacobiPoly α β m).eval x *
          (Polynomial.orthonormalJacobiPoly α β n).eval x from funext fun x ↦ by
        rw [jacobiR_eq_jacobiWeight]; ring]
    exact Polynomial.integral_orthonormalJacobiPoly_mul_intervalIntegral hα hβ m n
  have hdeg : ∀ n : ℕ, (Polynomial.orthonormalJacobiPoly α β n).degree = (n : WithBot ℕ) :=
    fun n ↦ by
      rw [Polynomial.degree_eq_natDegree (Polynomial.orthonormalJacobiPoly_ne_zero hα hβ n),
        Polynomial.natDegree_orthonormalJacobiPoly hα hβ n]
  have hexp := exists_integrable_exp_slMeasure_jacobiR hα hβ
  have hmem := TauCeti.memLp_two_bareNormalized (𝕜 := ℂ) hexp (Polynomial.orthonormalJacobiPoly α
    β) (fun _ ↦ 1)
  TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := ℂ) (μ := μ)
    (fun n x ↦ (Polynomial.orthonormalJacobiPoly α β n).eval x) (jacobiR α β) (fun _ ↦ 1) hwnn hwm
    (fun _ ↦ zero_lt_one) horth hmem (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot
      (𝕜 := ℂ) (μ := μ) (Polynomial.orthonormalJacobiPoly α β) (jacobiR α β) (fun _ ↦ 1) hdeg
      (fun _ ↦ zero_lt_one) hexp hmem)
/-- Almost-everywhere pointwise representative of `jacobiHilbertBasis hα hβ n`. -/
theorem coeFn_jacobiHilbertBasis {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ⇑(jacobiHilbertBasis hα hβ n) =ᵐ[slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α
    β)] fun x : ℝ ↦ (((Polynomial.orthonormalJacobiPoly α β n).eval x : ℝ) : ℂ) := by
  let μ : Measure ℝ := volume.restrict (openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal))
  have hmem := TauCeti.memLp_two_bareNormalized (𝕜 := ℂ)
    (exists_integrable_exp_slMeasure_jacobiR hα hβ) (Polynomial.orthonormalJacobiPoly α β)
    (fun _ ↦ 1)
  let bn : Lp ℂ 2 (μ.withDensity fun x ↦ ENNReal.ofReal (jacobiR α β x)) :=
    TauCeti.bareNormalizedLp (𝕜 := ℂ) (μ := μ) (fun k x ↦ (Polynomial.orthonormalJacobiPoly α β
    k).eval x) (jacobiR α β) (fun _ ↦ 1) hmem n
  have hcoe : (jacobiHilbertBasis hα hβ n : ℝ → ℂ) = (bn : ℝ → ℂ) := congrArg (fun v :
    jacobiHilbert α β ↦ (v : ℝ → ℂ)) (congrFun (TauCeti.coe_hilbertBasisOfWeightedMeasure _ _ _ _
    _ _ _ _ _) n)
  rw [hcoe]
  filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := ℂ) (fun k x ↦
    (Polynomial.orthonormalJacobiPoly α β k).eval x) (jacobiR α β) (fun _ ↦ 1) hmem n] with x hx
  rwa [Real.sqrt_one, div_one] at hx

end Papers.arxiv_2110_15913

end
