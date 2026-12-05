module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric T. Chung, Yalchin Efendiev, Wing Tat
   Leung, Wenyuan Li, "Contrast-independent partially explicit time discretizations for
   nonlinear multiscale problems", arXiv:2108.12580v1, https://arxiv.org/abs/2108.12580. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Problem Setting, Variational Derivatives, and Discretization Schemes (`arXiv:2108.12580v1`)

This module formalizes Section 2 (Problem Setting), the discretization schemes of Section 3
(Forward Euler and Backward Euler) and Section 4 (Partially explicit scheme with space splitting),
and the multiscale space constants (`γ`, `c̄`, `C₂(ξ)`, `C̄₂`, and subspace inverse-inequality
ratios) from:

* Eric T. Chung, Yalchin Efendiev, Wing Tat Leung, Wenyuan Li,
  *"Contrast-independent partially explicit time discretizations for nonlinear multiscale
  problems"*, `arXiv:2108.12580v1`.

## Main declarations

* `Papers.arxiv_2108_12580.varDeriv`: first variational derivative `f = δF / δu` defined as the
  Fréchet derivative `fderiv ℝ F : V → (V →L[ℝ] ℝ)`.
* `Papers.arxiv_2108_12580.varHessian`: second variational derivative `δ²F` defined as the
  second Fréchet derivative `fderiv ℝ (fderiv ℝ F) : V → (V →L[ℝ] V →L[ℝ] ℝ)`.
* `Papers.arxiv_2108_12580.varHessian_symm`: symmetry of `δ²F(u)(w, v) = δ²F(u)(v, w)` for
  `C²` energy functionals (`ContDiff ℝ 2 F`).
* `Papers.arxiv_2108_12580.affineSegment_eq_convexCombo`,
  `Papers.arxiv_2108_12580.convexCombo_mem`,
  `Papers.arxiv_2108_12580.exists_taylor_forward_lagrange`,
  `Papers.arxiv_2108_12580.exists_taylor_backward_lagrange`,
  `Papers.arxiv_2108_12580.exists_varDeriv_sub_eq_varHessian`: second-order Taylor expansions
  with Lagrange remainder and first-derivative mean-value theorem along segments
  `(1 - λ) • w + λ • u` with `λ ∈ (0, 1)`.
* `Papers.arxiv_2108_12580.IsSecondVarLowerBounded`,
  `Papers.arxiv_2108_12580.IsSecondVarL2LowerBounded`,
  `Papers.arxiv_2108_12580.IsSecondVarUpperBounded`,
  `Papers.arxiv_2108_12580.IsSecondVarL2UpperBounded`: Section 2 standing coercivity and
  boundedness assumptions on `δ²F` and `δ²G`.
* `Papers.arxiv_2108_12580.quadraticEnergy`: Section 2 & Section 4 Example 1 quadratic energy
  `F(u) = (1 / 2) * a(u, u)` with `δF/δu(u)(v) = a(u, v)` and `δ²F(u)(w, v) = a(w, v)`.
* `Papers.arxiv_2108_12580.pPowerEnergy`,
  `Papers.arxiv_2108_12580.hasFDerivAt_pPowerEnergy`,
  `Papers.arxiv_2108_12580.varDeriv_pPowerEnergy`: Section 2 Example 2 weighted integral
  `p`-power energy `F(u) = (1 / p) ∫_Ω κ(x) ‖∇u(x)‖^p dμ(x)` and its first variational derivative
  `(δF/δu(u), v) = ∫_Ω κ(x) ‖∇u(x)‖^{p-2} ⟪∇u(x), ∇v(x)⟫ dμ(x)` for `1 < p`.
* `Papers.arxiv_2108_12580.IsSemiDiscreteGalerkin`,
  `Papers.arxiv_2108_12580.IsForwardEulerStep`,
  `Papers.arxiv_2108_12580.IsBackwardEulerStep`,
  `Papers.arxiv_2108_12580.IsPartiallyExplicitStep`,
  `Papers.arxiv_2108_12580.IsPartiallyExplicitReactionStep`: weak formulations of the
  semi-discrete, forward Euler, backward Euler, and space-split partially explicit time
  discretizations.
* `Papers.arxiv_2108_12580.strengthenedCauchySchwarz`,
  `Papers.arxiv_2108_12580.infCoercivity`,
  `Papers.arxiv_2108_12580.mixedHessianNorm`,
  `Papers.arxiv_2108_12580.supMixedHessianNorm`,
  `Papers.arxiv_2108_12580.subspaceInverseRatio`: canonical supremum/infimum constants `γ`, `c̄`,
  `C₂(ξ)`, `C̄₂`, and `sup_{v₂ ∈ V_{H,2}} ‖v₂‖_V² / ‖v₂‖²` from Section 4.
-/

public section

namespace Papers.arxiv_2108_12580

open Set

open scoped InnerProductSpace

universe u v

/-! ### Section 2: Variational Derivatives and Line-Segment Taylor Remainder Theorems -/

section VariationalCalculus

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first variational derivative `δF / δu` of an energy functional `F : V → ℝ` at `u : V`,
represented canonically in `V* = (V →L[ℝ] ℝ)` by the Fréchet derivative `fderiv ℝ F u`
(`paper5.tex`, Section 2, lines 283–297). -/
noncomputable def varDeriv (F : V → ℝ) (u : V) : V →L[ℝ] ℝ :=
  fderiv ℝ F u

/-- Definitional unfolding of `varDeriv`. -/
theorem varDeriv_def (F : V → ℝ) (u : V) : varDeriv F u = fderiv ℝ F u := by
  rfl

/-- Evaluation of `varDeriv F u` on a test function `v : V`, corresponding to the duality pairing
`(f(u), v)_{V*, V}` (`paper5.tex`, Section 2, lines 294–297). -/
@[simp]
theorem varDeriv_apply (F : V → ℝ) (u v : V) : varDeriv F u v = fderiv ℝ F u v := by
  rfl

/-- The second variational derivative `δ²F(u)` of an energy functional `F : V → ℝ` at `u : V`,
represented canonically as the continuous bilinear form
`fderiv ℝ (fderiv ℝ F) u : V →L[ℝ] V →L[ℝ] ℝ` (`paper5.tex`, Section 2, lines 332–350). -/
noncomputable def varHessian (F : V → ℝ) (u : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ F) u

/-- Definitional unfolding of `varHessian`. -/
theorem varHessian_def (F : V → ℝ) (u : V) : varHessian F u = fderiv ℝ (fderiv ℝ F) u := by
  rfl

/-- Evaluation of `varHessian F u` on directions `w, v : V`, corresponding to `δ²F(u)(w, v)`. -/
@[simp]
theorem varHessian_apply (F : V → ℝ) (u w v : V) :
    varHessian F u w v = fderiv ℝ (fderiv ℝ F) u w v := by
  rfl

/-- By Schwarz's theorem (`ContDiffAt.isSymmSndFDerivAt`), the second variational derivative
`δ²F(u)` of a `C²` energy functional `F : V → ℝ` is symmetric:
`δ²F(u)(w, v) = δ²F(u)(v, w)`. -/
theorem varHessian_symm {F : V → ℝ} (hF : ContDiff ℝ 2 F) (u w v : V) :
    varHessian F u w v = varHessian F u v w :=
  (hF.contDiffAt.isSymmSndFDerivAt (by simp)) w v

private theorem hasDerivAt_affineSegment (u d : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ u + s • d) d t := by
  simpa using ((hasDerivAt_id t).smul_const d).const_add u

private theorem hasDerivAt_comp_affineSegment {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (u d : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (u + s • d)) (varDeriv F (u + t • d) d) t := by
  have hdiff : DifferentiableAt ℝ F (u + t • d) :=
    (hF.differentiable (by decide)).differentiableAt
  exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affineSegment u d t)

private theorem deriv_comp_affineSegment {F : V → ℝ} (hF : ContDiff ℝ 2 F) (u d : V) :
    deriv (fun s : ℝ ↦ F (u + s • d)) = fun t : ℝ ↦ varDeriv F (u + t • d) d := by
  ext t
  exact (hasDerivAt_comp_affineSegment hF u d t).deriv

private theorem hasDerivAt_varDeriv_affineSegment {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (u d v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ varDeriv F (u + s • d) v)
      (varHessian F (u + t • d) d v) t := by
  have hF' : ContDiff ℝ 1 (fderiv ℝ F) :=
    hF.fderiv_right (m := 1) (by norm_num)
  have hdiff' : DifferentiableAt ℝ (fderiv ℝ F) (u + t • d) :=
    (hF'.differentiable (by decide)).differentiableAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ F (u + s • d))
      (fderiv ℝ (fderiv ℝ F) (u + t • d) d) t :=
    hdiff'.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_affineSegment u d t)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp)

private theorem iteratedDeriv_two_comp_affineSegment {F : V → ℝ} (hF : ContDiff ℝ 2 F)
    (u d : V) (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ F (u + s • d)) t = varHessian F (u + t • d) d d := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_comp_affineSegment hF u d]
  exact (hasDerivAt_varDeriv_affineSegment hF u d d t).deriv

/-- Convex-combination identity along the segment between `w` and `u`:
`u + t • (w - u) = (1 - (1 - t)) • w + (1 - t) • u`. -/
theorem affineSegment_eq_convexCombo (u w : V) (t : ℝ) :
    u + t • (w - u) = (1 - (1 - t)) • w + (1 - t) • u := by
  module

/-- Convex-combination membership in a submodule `V_H : Submodule ℝ V`: if `w ∈ V_H` and `u ∈ V_H`,
then `(1 - λ) • w + λ • u ∈ V_H` for any `λ : ℝ`. -/
theorem convexCombo_mem {V_H : Submodule ℝ V} {w u : V} (hw : w ∈ V_H) (hu : u ∈ V_H) (lam : ℝ) :
    (1 - lam) • w + lam • u ∈ V_H :=
  V_H.add_mem (V_H.smul_mem (1 - lam) hw) (V_H.smul_mem lam hu)

/-- **Forward second-order Taylor expansion with Lagrange remainder** (`paper5.tex`, lines 405,
408, 501): for any `C²` functional `F : V → ℝ` and `u, w : V`, there exists `λ ∈ (0, 1)` such that
for `ξ = (1 - λ) • w + λ • u`,
`F w = F u + (δF/δu(u), w - u) + (1 / 2) * δ²F(ξ)(w - u, w - u)`. -/
theorem exists_taylor_forward_lagrange {F : V → ℝ} (hF : ContDiff ℝ 2 F) (u w : V) :
    ∃ lam ∈ Ioo (0 : ℝ) 1,
      let ξ := (1 - lam) • w + lam • u
      F w = F u + varDeriv F u (w - u) + (1 / 2 : ℝ) * varHessian F ξ (w - u) (w - u) := by
  let d := w - u
  let seg : ℝ → V := fun s ↦ u + s • d
  let f : ℝ → ℝ := fun s ↦ F (seg s)
  have hseg : ContDiff ℝ 2 seg :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hf : ContDiff ℝ 2 f := hF.comp hseg
  have h01 : (0 : ℝ) ≠ 1 := zero_ne_one
  obtain ⟨t, ht, hTay⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x₀ := 0) (x := 1) (n := 1)
      h01 hf.contDiffOn
  have ht' : t ∈ Ioo (0 : ℝ) 1 := by
    rwa [uIoo_of_le zero_le_one] at ht
  refine ⟨1 - t, ⟨sub_pos.mpr ht'.2, sub_lt_self 1 ht'.1⟩, ?_⟩
  have huIcc : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc h01
  have hEval : taylorWithinEval f 1 (uIcc (0 : ℝ) 1) 0 1 = F u + varDeriv F u d := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    have h0mem : (0 : ℝ) ∈ uIcc (0 : ℝ) 1 := left_mem_uIcc
    have hf1_at : ContDiffAt ℝ (0 + 1 : ℕ) f 0 := hf.contDiffAt.of_le (by norm_num)
    rw [iteratedDerivWithin_eq_iteratedDeriv huIcc hf1_at h0mem]
    rw [iteratedDeriv_one, deriv_comp_affineSegment hF u d]
    simp [f, seg]
  have hf1 : f 1 = F w := by
    simp [f, seg, d]
  have hIter2 : iteratedDeriv 2 f t = varHessian F ((1 - (1 - t)) • w + (1 - t) • u) d d := by
    rw [iteratedDeriv_two_comp_affineSegment hF u d t]
    dsimp [d]
    rw [affineSegment_eq_convexCombo]
  rw [hf1, hEval, hIter2] at hTay
  dsimp [d] at hTay ⊢
  linarith

/-- **Backward second-order Taylor expansion with Lagrange remainder** (`paper5.tex`, lines 381,
385, 498): for any `C²` functional `F : V → ℝ` and `u, w : V`, there exists `λ ∈ (0, 1)` such that
for `ξ = (1 - λ) • w + λ • u`,
`F u = F w - (δF/δu(w), w - u) + (1 / 2) * δ²F(ξ)(w - u, w - u)`. -/
theorem exists_taylor_backward_lagrange {F : V → ℝ} (hF : ContDiff ℝ 2 F) (u w : V) :
    ∃ lam ∈ Ioo (0 : ℝ) 1,
      let ξ := (1 - lam) • w + lam • u
      F u = F w - varDeriv F w (w - u) + (1 / 2 : ℝ) * varHessian F ξ (w - u) (w - u) := by
  obtain ⟨lam, hlam, hEq⟩ := exists_taylor_forward_lagrange hF w u
  refine ⟨1 - lam, ⟨sub_pos.mpr hlam.2, sub_lt_self 1 hlam.1⟩, ?_⟩
  have hξ : (1 - (1 - lam)) • w + (1 - lam) • u = (1 - lam) • u + lam • w := by
    module
  have hsub : u - w = -(w - u) := by abel
  dsimp only at hEq ⊢
  rw [hξ, hEq, hsub]
  simp only [map_neg, FunLike.coe_neg, Pi.neg_apply, neg_neg]
  ring

/-- **First-derivative Mean Value Theorem along a line segment** (`paper5.tex`, Section 4,
Lemma 4.2 proof, lines 565–570): for any `C²` functional `F : V → ℝ` and `u, w, v : V`, there
exists `λ ∈ (0, 1)` such that for `ξ = (1 - λ) • u + λ • w`,
`(δF/δu(u) - δF/δu(w), v) = δ²F(ξ)(u - w, v)`. -/
theorem exists_varDeriv_sub_eq_varHessian {F : V → ℝ} (hF : ContDiff ℝ 2 F) (u w v : V) :
    ∃ lam ∈ Ioo (0 : ℝ) 1,
      let ξ := (1 - lam) • u + lam • w
      varDeriv F u v - varDeriv F w v = varHessian F ξ (u - w) v := by
  let d := u - w
  let g : ℝ → ℝ := fun s ↦ varDeriv F (w + s • d) v
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (varHessian F (w + t • d) d v) t :=
    fun t ↦ hasDerivAt_varDeriv_affineSegment hF w d v t
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hMVT⟩ :=
    exists_hasDerivAt_eq_slope g (fun s ↦ varHessian F (w + s • d) d v) zero_lt_one
      hg_cont (fun t _ ↦ hg_deriv t)
  refine ⟨1 - t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, ?_⟩
  have hg1 : g 1 = varDeriv F u v := by simp [g, d]
  have hg0 : g 0 = varDeriv F w v := by simp [g]
  have hseg : w + t • d = (1 - (1 - t)) • u + (1 - t) • w := by
    dsimp [d]
    exact affineSegment_eq_convexCombo w u t
  rw [hg1, hg0, hseg, sub_zero, div_one] at hMVT
  exact hMVT.symm

end VariationalCalculus

/-! ### Section 2: Standing Coercivity and Boundedness Assumptions on `δ²F` and `δ²G` -/

section StandingAssumptions

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Standing coercivity assumption on `δ²F` (`paper5.tex`, Section 2, line 335):
`δ²F(u)(v, v) ≥ c(u) ‖v‖_V²` for all `u, v ∈ V` with `0 ≤ c(u)`. -/
def IsSecondVarLowerBounded (F : V → ℝ) (c : V → ℝ) : Prop :=
  (∀ u : V, 0 ≤ c u) ∧ ∀ u v : V, c u * ‖v‖ ^ 2 ≤ varHessian F u v v

/-- Unfolding lemma for `IsSecondVarLowerBounded`. -/
@[simp]
theorem isSecondVarLowerBounded_iff (F : V → ℝ) (c : V → ℝ) :
    IsSecondVarLowerBounded F c ↔
      (∀ u : V, 0 ≤ c u) ∧ ∀ u v : V, c u * ‖v‖ ^ 2 ≤ varHessian F u v v := by
  rfl

/-- Standing `L²` lower-bound assumption on `δ²G` (`paper5.tex`, Section 2, line 338):
`δ²G(u)(v, v) ≥ b(u) ‖v‖²` for all `u, v ∈ V` with `-b̲ ≤ b(u)`. -/
def IsSecondVarL2LowerBounded (ι : V →L[ℝ] H) (G : V → ℝ) (b : V → ℝ) (bUnder : ℝ) : Prop :=
  (∀ u : V, -bUnder ≤ b u) ∧ ∀ u v : V, b u * ‖ι v‖ ^ 2 ≤ varHessian G u v v

/-- Unfolding lemma for `IsSecondVarL2LowerBounded`. -/
@[simp]
theorem isSecondVarL2LowerBounded_iff (ι : V →L[ℝ] H) (G : V → ℝ) (b : V → ℝ) (bUnder : ℝ) :
    IsSecondVarL2LowerBounded ι G b bUnder ↔
      (∀ u : V, -bUnder ≤ b u) ∧ ∀ u v : V, b u * ‖ι v‖ ^ 2 ≤ varHessian G u v v := by
  rfl

/-- Standing boundedness assumption on `δ²F` (`paper5.tex`, Section 2, line 345):
`|δ²F(u)(w, v)| ≤ C(u) ‖v‖_V ‖w‖_V` for all `u, v, w ∈ V` with `0 < C(u)`. -/
def IsSecondVarUpperBounded (F : V → ℝ) (C : V → ℝ) : Prop :=
  (∀ u : V, 0 < C u) ∧ ∀ u w v : V, |varHessian F u w v| ≤ C u * ‖v‖ * ‖w‖

/-- Unfolding lemma for `IsSecondVarUpperBounded`. -/
@[simp]
theorem isSecondVarUpperBounded_iff (F : V → ℝ) (C : V → ℝ) :
    IsSecondVarUpperBounded F C ↔
      (∀ u : V, 0 < C u) ∧ ∀ u w v : V, |varHessian F u w v| ≤ C u * ‖v‖ * ‖w‖ := by
  rfl

/-- Standing `L²` boundedness assumption on `δ²G` (`paper5.tex`, Section 2, line 348):
`|δ²G(u)(w, v)| ≤ B ‖v‖_{L₂} ‖w‖_{L₂}` for all `u, v, w ∈ V` with `0 < B`. -/
def IsSecondVarL2UpperBounded (ι : V →L[ℝ] H) (G : V → ℝ) (B : ℝ) : Prop :=
  0 < B ∧ ∀ u w v : V, |varHessian G u w v| ≤ B * ‖ι v‖ * ‖ι w‖

/-- Unfolding lemma for `IsSecondVarL2UpperBounded`. -/
@[simp]
theorem isSecondVarL2UpperBounded_iff (ι : V →L[ℝ] H) (G : V → ℝ) (B : ℝ) :
    IsSecondVarL2UpperBounded ι G B ↔
      0 < B ∧ ∀ u w v : V, |varHessian G u w v| ≤ B * ‖ι v‖ * ‖ι w‖ := by
  rfl

end StandingAssumptions

/-! ### Section 2 & Section 4 Examples 1 and 2: Quadratic and `p`-Power Energies -/

section Examples

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Example 1** (`paper5.tex`, Section 2, lines 299–312, and Section 4, lines 594–610):
the quadratic diffusion energy functional `F(u) = (1 / 2) * a(u, u)` associated with a continuous
bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ` (representing `∫_Ω κ ∇u · ∇v`). -/
noncomputable def quadraticEnergy (a : V →L[ℝ] V →L[ℝ] ℝ) (u : V) : ℝ :=
  (1 / 2 : ℝ) * a u u

/-- Definitional unfolding of `quadraticEnergy`. -/
theorem quadraticEnergy_def (a : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    quadraticEnergy a u = (1 / 2 : ℝ) * a u u := by
  rfl

/-- Evaluation of `quadraticEnergy`. -/
@[simp]
theorem quadraticEnergy_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (u : V) :
    quadraticEnergy a u = (1 / 2 : ℝ) * a u u := by
  rfl

/-- The quadratic energy functional `F(u) = (1 / 2) * a(u, u)` is `C²` (`ContDiff ℝ 2`). -/
theorem contDiff_quadraticEnergy (a : V →L[ℝ] V →L[ℝ] ℝ) :
    ContDiff ℝ 2 (quadraticEnergy a) := by
  unfold quadraticEnergy
  exact contDiff_const.mul (a.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id))

/-- Fréchet derivative of `quadraticEnergy a` for a symmetric continuous bilinear form `a`:
`HasFDerivAt (quadraticEnergy a) (a u) u` (`paper5.tex`, lines 303 & 597). -/
theorem hasFDerivAt_quadraticEnergy (a : V →L[ℝ] V →L[ℝ] ℝ)
    (hsym : ∀ u v : V, a u v = a v u) (u : V) :
    HasFDerivAt (quadraticEnergy a) (a u) u := by
  have hbilin :
      HasFDerivAt (fun x : V ↦ a x x)
        ((a u).comp (ContinuousLinearMap.id ℝ V) + a.flip u) u :=
    a.hasFDerivAt.clm_apply (hasFDerivAt_id u)
  have hhalf :
      HasFDerivAt (quadraticEnergy a)
        ((1 / 2 : ℝ) • ((a u).comp (ContinuousLinearMap.id ℝ V) + a.flip u)) u :=
    hbilin.const_mul (1 / 2 : ℝ)
  convert hhalf using 1
  ext v
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.flip_apply, hsym v u, smul_eq_mul]
  ring

/-- The first variational derivative of `quadraticEnergy a` is
`varDeriv (quadraticEnergy a) u = a u` (`paper5.tex`, Section 2, line 303, and Section 4,
line 597). -/
@[simp]
theorem varDeriv_quadraticEnergy (a : V →L[ℝ] V →L[ℝ] ℝ)
    (hsym : ∀ u v : V, a u v = a v u) (u : V) :
    varDeriv (quadraticEnergy a) u = a u :=
  (hasFDerivAt_quadraticEnergy a hsym u).fderiv

/-- The second variational derivative of `quadraticEnergy a` is
`varHessian (quadraticEnergy a) u = a` for all `u ∈ V` (`paper5.tex`, Section 4, line 601). -/
@[simp]
theorem varHessian_quadraticEnergy (a : V →L[ℝ] V →L[ℝ] ℝ)
    (hsym : ∀ u v : V, a u v = a v u) (u : V) :
    varHessian (quadraticEnergy a) u = a := by
  rw [varHessian_def]
  have heq : fderiv ℝ (quadraticEnergy a) = a := by
    ext x v
    exact DFunLike.congr_fun (varDeriv_quadraticEnergy a hsym x) v
  rw [heq]
  exact a.fderiv

/-- **Example 2** (`paper5.tex`, Section 2, lines 314–327): the weighted `p`-power energy
functional `F(u) = (1 / p) ∫_Ω κ(x) ‖∇u(x)‖^p dμ(x)` on a measure space `(Ω, μ)` with
heterogeneous permeability `κ : Ω → ℝ` and pointwise continuous linear gradient operators
`grad : Ω → (V →L[ℝ] E)` into a real inner product space `E`. -/
noncomputable def pPowerEnergy {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : MeasureTheory.Measure Ω) (κ : Ω → ℝ) (grad : Ω → V →L[ℝ] E) (p : ℝ) (u : V) : ℝ :=
  (1 / p) * ∫ x, κ x * ‖grad x u‖ ^ p ∂μ

/-- Definitional unfolding of `pPowerEnergy`. -/
theorem pPowerEnergy_def {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : MeasureTheory.Measure Ω) (κ : Ω → ℝ) (grad : Ω → V →L[ℝ] E) (p : ℝ) (u : V) :
    pPowerEnergy μ κ grad p u = (1 / p) * ∫ x, κ x * ‖grad x u‖ ^ p ∂μ := by
  rfl

/-- Evaluation of `pPowerEnergy`. -/
@[simp]
theorem pPowerEnergy_apply {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : MeasureTheory.Measure Ω) (κ : Ω → ℝ) (grad : Ω → V →L[ℝ] E) (p : ℝ) (u : V) :
    pPowerEnergy μ κ grad p u = (1 / p) * ∫ x, κ x * ‖grad x u‖ ^ p ∂μ := by
  rfl

private theorem hasFDerivAt_pPowerIntegrand {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (T : V →L[ℝ] E) {p : ℝ} (hp : 1 < p) (u : V) :
    HasFDerivAt (fun w : V ↦ (1 / p) * (c * ‖T w‖ ^ p))
      ((c * ‖T u‖ ^ (p - 2)) • ((innerSL ℝ (T u)).comp T)) u := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans hp)
  have h1 : HasFDerivAt (fun w : V ↦ ‖T w‖ ^ p)
      (((p * ‖T u‖ ^ (p - 2)) • innerSL ℝ (T u)).comp T) u :=
    (hasFDerivAt_norm_rpow (T u) hp).comp u T.hasFDerivAt
  have h2 := (h1.const_mul c).const_mul (1 / p)
  convert h2 using 1
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul]
  field_simp [hp0]

private theorem norm_pPowerDerivIntegrand_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (T : V →L[ℝ] E) (p : ℝ) (u : V) :
    ‖(c * ‖T u‖ ^ (p - 2)) • ((innerSL ℝ (T u)).comp T)‖ ≤
      |c| * ‖T u‖ ^ (p - 1) * ‖T‖ := by
  by_cases hTu : T u = 0
  · simp only [hTu, map_zero, ContinuousLinearMap.zero_comp, smul_zero, norm_zero]
    positivity
  · have hpos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
    have hinner : ‖innerSL ℝ (T u)‖ ≤ ‖T u‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
      rw [innerSL_apply_apply, Real.norm_eq_abs]
      exact abs_real_inner_le_norm (T u) y
    calc
      ‖(c * ‖T u‖ ^ (p - 2)) • ((innerSL ℝ (T u)).comp T)‖
        = |c| * ‖T u‖ ^ (p - 2) * ‖(innerSL ℝ (T u)).comp T‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      _ ≤ |c| * ‖T u‖ ^ (p - 2) * (‖innerSL ℝ (T u)‖ * ‖T‖) := by
            gcongr
            exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ |c| * ‖T u‖ ^ (p - 2) * (‖T u‖ * ‖T‖) := by
            gcongr
      _ = |c| * (‖T u‖ ^ (p - 2) * ‖T u‖ ^ (1 : ℝ)) * ‖T‖ := by
            rw [Real.rpow_one]
            ring
      _ = |c| * ‖T u‖ ^ (p - 1) * ‖T‖ := by
            rw [← Real.rpow_add hpos]
            ring_nf

/-- **Fréchet derivative of Example 2 `p`-power energy** (`paper5.tex`, Section 2, lines 314–320):
for `1 < p`, under local measurability, integrability at `u₀`, and an `L¹` dominating bound on
`|κ(x)| ‖∇u(x)‖^{p-1} ‖∇_x‖`, `pPowerEnergy μ κ grad p` has Fréchet derivative
`∫_Ω (κ(x) ‖∇u₀(x)‖^{p-2}) • (⟪∇u₀(x), ∇_x ·⟫) dμ(x)` at `u₀`. -/
theorem hasFDerivAt_pPowerEnergy {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : MeasureTheory.Measure Ω} {κ : Ω → ℝ} {grad : Ω → V →L[ℝ] E} {p : ℝ} (hp : 1 < p)
    {u₀ : V} {s : Set V} (hs : s ∈ nhds u₀) {bound : Ω → ℝ}
    (hmeas : ∀ᶠ u in nhds u₀, MeasureTheory.AEStronglyMeasurable (fun x ↦ κ x * ‖grad x u‖ ^ p) μ)
    (hint : MeasureTheory.Integrable (fun x ↦ κ x * ‖grad x u₀‖ ^ p) μ)
    (hderiv_meas : MeasureTheory.AEStronglyMeasurable
      (fun x ↦ (κ x * ‖grad x u₀‖ ^ (p - 2)) • ((innerSL ℝ (grad x u₀)).comp (grad x))) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ u ∈ s, |κ x| * ‖grad x u‖ ^ (p - 1) * ‖grad x‖ ≤ bound x)
    (hbound_int : MeasureTheory.Integrable bound μ) :
    HasFDerivAt (pPowerEnergy μ κ grad p)
      (∫ x, (κ x * ‖grad x u₀‖ ^ (p - 2)) • ((innerSL ℝ (grad x u₀)).comp (grad x)) ∂μ) u₀ := by
  have heq : pPowerEnergy μ κ grad p =
      fun u ↦ ∫ x, (1 / p) * (κ x * ‖grad x u‖ ^ p) ∂μ := by
    ext u
    rw [pPowerEnergy_apply, MeasureTheory.integral_const_mul]
  rw [heq]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun u x ↦ (κ x * ‖grad x u‖ ^ (p - 2)) • ((innerSL ℝ (grad x u)).comp (grad x)))
    hs ?_ ?_ hderiv_meas ?_ hbound_int ?_
  · exact hmeas.mono fun u hu ↦ hu.const_mul (1 / p)
  · exact hint.const_mul (1 / p)
  · exact hbound.mono fun x hx u hu ↦
      (norm_pPowerDerivIntegrand_le (κ x) (grad x) p u).trans (hx u hu)
  · exact Filter.Eventually.of_forall fun x u _ ↦ hasFDerivAt_pPowerIntegrand (κ x) (grad x) hp u

/-- **First variational derivative of Example 2 `p`-power energy** (`paper5.tex`, Section 2,
line 318): for `1 < p`,
`(δF/δu(u₀), v) = ∫_Ω κ(x) ‖∇u₀(x)‖^{p-2} ⟪∇u₀(x), ∇v(x)⟫ dμ(x)`. -/
theorem varDeriv_pPowerEnergy {Ω : Type*} [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : MeasureTheory.Measure Ω} {κ : Ω → ℝ} {grad : Ω → V →L[ℝ] E} {p : ℝ} (hp : 1 < p)
    {u₀ : V} {s : Set V} (hs : s ∈ nhds u₀) {bound : Ω → ℝ}
    (hmeas : ∀ᶠ u in nhds u₀, MeasureTheory.AEStronglyMeasurable (fun x ↦ κ x * ‖grad x u‖ ^ p) μ)
    (hint : MeasureTheory.Integrable (fun x ↦ κ x * ‖grad x u₀‖ ^ p) μ)
    (hderiv_meas : MeasureTheory.AEStronglyMeasurable
      (fun x ↦ (κ x * ‖grad x u₀‖ ^ (p - 2)) • ((innerSL ℝ (grad x u₀)).comp (grad x))) μ)
    (hbound : ∀ᵐ x ∂μ, ∀ u ∈ s, |κ x| * ‖grad x u‖ ^ (p - 1) * ‖grad x‖ ≤ bound x)
    (hbound_int : MeasureTheory.Integrable bound μ) (v : V) :
    varDeriv (pPowerEnergy μ κ grad p) u₀ v =
      ∫ x, κ x * ‖grad x u₀‖ ^ (p - 2) * ⟪grad x u₀, grad x v⟫_ℝ ∂μ := by
  have hfd := hasFDerivAt_pPowerEnergy hp hs hmeas hint hderiv_meas hbound hbound_int
  have hu₀_mem : u₀ ∈ s := mem_of_mem_nhds hs
  have hderiv_int :
      MeasureTheory.Integrable
        (fun x ↦ (κ x * ‖grad x u₀‖ ^ (p - 2)) • ((innerSL ℝ (grad x u₀)).comp (grad x))) μ := by
    refine hbound_int.mono' hderiv_meas ?_
    exact hbound.mono fun x hx ↦
      (norm_pPowerDerivIntegrand_le (κ x) (grad x) p u₀).trans (hx u₀ hu₀_mem)
  rw [varDeriv_apply, hfd.fderiv, ContinuousLinearMap.integral_apply hderiv_int]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul]

end Examples

/-! ### Section 3 & Section 4: Time Discretization Schemes -/

section DiscretizationSchemes

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Semi-discrete finite element Galerkin formulation** (`paper5.tex`, Section 3, eq. (3.1),
line 359): `u_H ∈ V_H` with time derivative `u_{H,t}` satisfies
`(u_{H,t}, v) = -(f(u_H) + g(u_H), v)` for all `v ∈ V_H`. -/
def IsSemiDiscreteGalerkin (ι : V →L[ℝ] H) (F G : V → ℝ) (V_H : Submodule ℝ V)
    (u_H u_Ht : V) : Prop :=
  u_H ∈ V_H ∧ ∀ v ∈ V_H, ⟪ι u_Ht, ι v⟫_ℝ = -(varDeriv F u_H v + varDeriv G u_H v)

/-- Unfolding lemma for `IsSemiDiscreteGalerkin`. -/
@[simp]
theorem isSemiDiscreteGalerkin_iff (ι : V →L[ℝ] H) (F G : V → ℝ) (V_H : Submodule ℝ V)
    (u_H u_Ht : V) :
    IsSemiDiscreteGalerkin ι F G V_H u_H u_Ht ↔
      u_H ∈ V_H ∧ ∀ v ∈ V_H, ⟪ι u_Ht, ι v⟫_ℝ = -(varDeriv F u_H v + varDeriv G u_H v) := by
  rfl

/-- **Forward Euler time-stepping equation** (`paper5.tex`, Section 3, line 368):
`((u_H^{n+1} - u_H^n) / Δt, v) + (f(u_H^n) + g(u_H^n), v) = 0` for all `v ∈ V_H`. -/
def IsForwardEulerStep (ι : V →L[ℝ] H) (F G : V → ℝ) (V_H : Submodule ℝ V)
    (dt : ℝ) (u_curr u_next : V) : Prop :=
  u_curr ∈ V_H ∧ u_next ∈ V_H ∧
    ∀ v ∈ V_H,
      ⟪(dt⁻¹) • ι (u_next - u_curr), ι v⟫_ℝ + (varDeriv F u_curr v + varDeriv G u_curr v) = 0

/-- Unfolding lemma for `IsForwardEulerStep`. -/
@[simp]
theorem isForwardEulerStep_iff (ι : V →L[ℝ] H) (F G : V → ℝ) (V_H : Submodule ℝ V)
    (dt : ℝ) (u_curr u_next : V) :
    IsForwardEulerStep ι F G V_H dt u_curr u_next ↔
      u_curr ∈ V_H ∧ u_next ∈ V_H ∧
        ∀ v ∈ V_H,
          ⟪(dt⁻¹) • ι (u_next - u_curr), ι v⟫_ℝ +
            (varDeriv F u_curr v + varDeriv G u_curr v) = 0 := by
  rfl

/-- **Backward Euler time-stepping equation** (`paper5.tex`, Section 3, line 373):
`((u_H^{n+1} - u_H^n) / Δt, v) + (f(u_H^{n+1}) + g(u_H^{n+1}), v) = 0` for all `v ∈ V_H`. -/
def IsBackwardEulerStep (ι : V →L[ℝ] H) (F G : V → ℝ) (V_H : Submodule ℝ V)
    (dt : ℝ) (u_curr u_next : V) : Prop :=
  u_curr ∈ V_H ∧ u_next ∈ V_H ∧
    ∀ v ∈ V_H,
      ⟪(dt⁻¹) • ι (u_next - u_curr), ι v⟫_ℝ + (varDeriv F u_next v + varDeriv G u_next v) = 0

/-- Unfolding lemma for `IsBackwardEulerStep`. -/
@[simp]
theorem isBackwardEulerStep_iff (ι : V →L[ℝ] H) (F G : V → ℝ) (V_H : Submodule ℝ V)
    (dt : ℝ) (u_curr u_next : V) :
    IsBackwardEulerStep ι F G V_H dt u_curr u_next ↔
      u_curr ∈ V_H ∧ u_next ∈ V_H ∧
        ∀ v ∈ V_H,
          ⟪(dt⁻¹) • ι (u_next - u_curr), ι v⟫_ℝ +
            (varDeriv F u_next v + varDeriv G u_next v) = 0 := by
  rfl

/-- **Partially explicit scheme with space splitting** `V_H = V_{H,1} ⊕ V_{H,2}` (`paper5.tex`,
Section 4, lines 446–448):
* For all `v₁ ∈ V_{H,1}`:
  `((u_{H,1}^{n+1} - u_{H,1}^n)/Δt + (u_{H,2}^n - u_{H,2}^{n-1})/Δt, v₁) +`
  `(f(u_{H,1}^{n+1} + u_{H,2}^n) + g(u_{H,1}^n + u_{H,2}^n), v₁) = 0`,
* For all `v₂ ∈ V_{H,2}`:
  `((u_{H,1}^n - u_{H,1}^{n-1})/Δt + (u_{H,2}^{n+1} - u_{H,2}^n)/Δt, v₂) +`
  `(f(u_{H,1}^{n+1} + u_{H,2}^n) + g(u_{H,1}^n + u_{H,2}^n), v₂) = 0`. -/
def IsPartiallyExplicitStep (ι : V →L[ℝ] H) (F G : V → ℝ) (V₁ V₂ : Submodule ℝ V)
    (dt : ℝ) (u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V) : Prop :=
  u₁_prev ∈ V₁ ∧ u₁_curr ∈ V₁ ∧ u₁_next ∈ V₁ ∧
  u₂_prev ∈ V₂ ∧ u₂_curr ∈ V₂ ∧ u₂_next ∈ V₂ ∧
  (∀ v₁ ∈ V₁,
    ⟪(dt⁻¹) • ι (u₁_next - u₁_curr) + (dt⁻¹) • ι (u₂_curr - u₂_prev), ι v₁⟫_ℝ +
      (varDeriv F (u₁_next + u₂_curr) v₁ + varDeriv G (u₁_curr + u₂_curr) v₁) = 0) ∧
  (∀ v₂ ∈ V₂,
    ⟪(dt⁻¹) • ι (u₁_curr - u₁_prev) + (dt⁻¹) • ι (u₂_next - u₂_curr), ι v₂⟫_ℝ +
      (varDeriv F (u₁_next + u₂_curr) v₂ + varDeriv G (u₁_curr + u₂_curr) v₂) = 0)

/-- Unfolding lemma for `IsPartiallyExplicitStep`. -/
@[simp]
theorem isPartiallyExplicitStep_iff (ι : V →L[ℝ] H) (F G : V → ℝ) (V₁ V₂ : Submodule ℝ V)
    (dt : ℝ) (u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V) :
    IsPartiallyExplicitStep ι F G V₁ V₂ dt u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next ↔
      u₁_prev ∈ V₁ ∧ u₁_curr ∈ V₁ ∧ u₁_next ∈ V₁ ∧
      u₂_prev ∈ V₂ ∧ u₂_curr ∈ V₂ ∧ u₂_next ∈ V₂ ∧
      (∀ v₁ ∈ V₁,
        ⟪(dt⁻¹) • ι (u₁_next - u₁_curr) + (dt⁻¹) • ι (u₂_curr - u₂_prev), ι v₁⟫_ℝ +
          (varDeriv F (u₁_next + u₂_curr) v₁ + varDeriv G (u₁_curr + u₂_curr) v₁) = 0) ∧
      (∀ v₂ ∈ V₂,
        ⟪(dt⁻¹) • ι (u₁_curr - u₁_prev) + (dt⁻¹) • ι (u₂_next - u₂_curr), ι v₂⟫_ℝ +
          (varDeriv F (u₁_next + u₂_curr) v₂ + varDeriv G (u₁_curr + u₂_curr) v₂) = 0) := by
  rfl

/-- **Partially explicit scheme with partially explicit reaction** `g(u_{H,1}^{n+1} + u_{H,2}^n)`
(`paper5.tex`, Section 5.2, line 648, and Section 6.3, lines 1338–1346). -/
def IsPartiallyExplicitReactionStep (ι : V →L[ℝ] H) (F G : V → ℝ) (V₁ V₂ : Submodule ℝ V)
    (dt : ℝ) (u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V) : Prop :=
  u₁_prev ∈ V₁ ∧ u₁_curr ∈ V₁ ∧ u₁_next ∈ V₁ ∧
  u₂_prev ∈ V₂ ∧ u₂_curr ∈ V₂ ∧ u₂_next ∈ V₂ ∧
  (∀ v₁ ∈ V₁,
    ⟪(dt⁻¹) • ι (u₁_next - u₁_curr) + (dt⁻¹) • ι (u₂_curr - u₂_prev), ι v₁⟫_ℝ +
      (varDeriv F (u₁_next + u₂_curr) v₁ + varDeriv G (u₁_next + u₂_curr) v₁) = 0) ∧
  (∀ v₂ ∈ V₂,
    ⟪(dt⁻¹) • ι (u₁_curr - u₁_prev) + (dt⁻¹) • ι (u₂_next - u₂_curr), ι v₂⟫_ℝ +
      (varDeriv F (u₁_next + u₂_curr) v₂ + varDeriv G (u₁_next + u₂_curr) v₂) = 0)

/-- Unfolding lemma for `IsPartiallyExplicitReactionStep`. -/
@[simp]
theorem isPartiallyExplicitReactionStep_iff (ι : V →L[ℝ] H) (F G : V → ℝ) (V₁ V₂ : Submodule ℝ V)
    (dt : ℝ) (u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next : V) :
    IsPartiallyExplicitReactionStep ι F G V₁ V₂ dt
      u₁_prev u₁_curr u₁_next u₂_prev u₂_curr u₂_next ↔
      u₁_prev ∈ V₁ ∧ u₁_curr ∈ V₁ ∧ u₁_next ∈ V₁ ∧
      u₂_prev ∈ V₂ ∧ u₂_curr ∈ V₂ ∧ u₂_next ∈ V₂ ∧
      (∀ v₁ ∈ V₁,
        ⟪(dt⁻¹) • ι (u₁_next - u₁_curr) + (dt⁻¹) • ι (u₂_curr - u₂_prev), ι v₁⟫_ℝ +
          (varDeriv F (u₁_next + u₂_curr) v₁ + varDeriv G (u₁_next + u₂_curr) v₁) = 0) ∧
      (∀ v₂ ∈ V₂,
        ⟪(dt⁻¹) • ι (u₁_curr - u₁_prev) + (dt⁻¹) • ι (u₂_next - u₂_curr), ι v₂⟫_ℝ +
          (varDeriv F (u₁_next + u₂_curr) v₂ + varDeriv G (u₁_next + u₂_curr) v₂) = 0) := by
  rfl

end DiscretizationSchemes

/-! ### Section 4: Multiscale Space Constants (`γ`, `c̄`, `C₂(ξ)`, `C̄₂`, and Inverse Ratio) -/

section MultiscaleConstants

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **strengthened Cauchy–Schwarz constant** `γ` between subspaces `V_{H,1}` and `V_{H,2}`
(`paper5.tex`, Section 4, Lemma 4.1, line 461):
`γ = sup_{v₁ ∈ V_{H,1}, v₂ ∈ V_{H,2}} (v₁, v₂) / (‖v₁‖ ‖v₂‖)`. -/
noncomputable def strengthenedCauchySchwarz (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) : ℝ :=
  sSup {r : ℝ | ∃ v₁ ∈ V₁, ∃ v₂ ∈ V₂, r = ⟪ι v₁, ι v₂⟫_ℝ / (‖ι v₁‖ * ‖ι v₂‖)}

/-- Definitional unfolding of `strengthenedCauchySchwarz`. -/
theorem strengthenedCauchySchwarz_def (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    strengthenedCauchySchwarz ι V₁ V₂ =
      sSup {r : ℝ | ∃ v₁ ∈ V₁, ∃ v₂ ∈ V₂, r = ⟪ι v₁, ι v₂⟫_ℝ / (‖ι v₁‖ * ‖ι v₂‖)} := by
  rfl

private theorem zero_mem_strengthenedCauchySchwarzSet (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    (0 : ℝ) ∈ {r : ℝ | ∃ v₁ ∈ V₁, ∃ v₂ ∈ V₂, r = ⟪ι v₁, ι v₂⟫_ℝ / (‖ι v₁‖ * ‖ι v₂‖)} :=
  ⟨0, V₁.zero_mem, 0, V₂.zero_mem, by simp⟩

private theorem bddAbove_strengthenedCauchySchwarzSet (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    BddAbove {r : ℝ | ∃ v₁ ∈ V₁, ∃ v₂ ∈ V₂, r = ⟪ι v₁, ι v₂⟫_ℝ / (‖ι v₁‖ * ‖ι v₂‖)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨v₁, _, v₂, _, rfl⟩
  by_cases hdenom : ‖ι v₁‖ * ‖ι v₂‖ = 0
  · simp [hdenom]
  · have hpos : 0 < ‖ι v₁‖ * ‖ι v₂‖ :=
       lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hdenom)
    rw [div_le_one hpos]
    exact real_inner_le_norm (ι v₁) (ι v₂)

/-- The strengthened Cauchy–Schwarz constant `γ` is non-negative: `0 ≤ γ`. -/
theorem strengthenedCauchySchwarz_nonneg (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    0 ≤ strengthenedCauchySchwarz ι V₁ V₂ :=
  le_csSup (bddAbove_strengthenedCauchySchwarzSet ι V₁ V₂)
    (zero_mem_strengthenedCauchySchwarzSet ι V₁ V₂)

/-- The strengthened Cauchy–Schwarz constant `γ` satisfies `γ ≤ 1`. -/
theorem strengthenedCauchySchwarz_le_one (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V) :
    strengthenedCauchySchwarz ι V₁ V₂ ≤ 1 := by
  refine csSup_le ⟨0, zero_mem_strengthenedCauchySchwarzSet ι V₁ V₂⟩ ?_
  rintro r ⟨v₁, _, v₂, _, rfl⟩
  by_cases hdenom : ‖ι v₁‖ * ‖ι v₂‖ = 0
  · simp [hdenom]
  · have hpos : 0 < ‖ι v₁‖ * ‖ι v₂‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hdenom)
    rw [div_le_one hpos]
    exact real_inner_le_norm (ι v₁) (ι v₂)

/-- Strengthened Cauchy–Schwarz inequality for `v₁ ∈ V_{H,1}` and `v₂ ∈ V_{H,2}`:
`(v₁, v₂) ≤ γ ‖v₁‖ ‖v₂‖`. -/
theorem inner_le_strengthenedCauchySchwarz (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) :
    ⟪ι v₁, ι v₂⟫_ℝ ≤ strengthenedCauchySchwarz ι V₁ V₂ * (‖ι v₁‖ * ‖ι v₂‖) := by
  by_cases hdenom : ‖ι v₁‖ * ‖ι v₂‖ = 0
  · rcases mul_eq_zero.mp hdenom with h1 | h2
    · rw [norm_eq_zero] at h1
      simp [h1]
    · rw [norm_eq_zero] at h2
      simp [h2]
  · have hpos : 0 < ‖ι v₁‖ * ‖ι v₂‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hdenom)
    rw [← div_le_iff₀ hpos]
    exact le_csSup (bddAbove_strengthenedCauchySchwarzSet ι V₁ V₂) ⟨v₁, hv₁, v₂, hv₂, rfl⟩

/-- Two-sided strengthened Cauchy–Schwarz inequality for `v₁ ∈ V_{H,1}` and `v₂ ∈ V_{H,2}`:
`|(v₁, v₂)| ≤ γ ‖v₁‖ ‖v₂‖` (`paper5.tex`, Section 4, line 487). -/
theorem abs_inner_le_strengthenedCauchySchwarz (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) :
    |⟪ι v₁, ι v₂⟫_ℝ| ≤ strengthenedCauchySchwarz ι V₁ V₂ * (‖ι v₁‖ * ‖ι v₂‖) := by
  rw [abs_le]
  refine ⟨?_, inner_le_strengthenedCauchySchwarz ι V₁ V₂ hv₁ hv₂⟩
  have hneg := inner_le_strengthenedCauchySchwarz ι V₁ V₂ (V₁.neg_mem hv₁) hv₂
  rw [map_neg, inner_neg_left, norm_neg] at hneg
  linarith

/-- Sum-norm inequality under strengthened Cauchy–Schwarz (`paper5.tex`, Section 4, line 528):
for `v₁ ∈ V_{H,1}` and `v₂ ∈ V_{H,2}`,
`‖v₁ + v₂‖² ≤ (1 + γ) (‖v₁‖² + ‖v₂‖²)`. -/
theorem norm_add_sq_le_one_add_strengthenedCauchySchwarz (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V)
    {v₁ v₂ : V} (hv₁ : v₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) :
    ‖ι (v₁ + v₂)‖ ^ 2 ≤
      (1 + strengthenedCauchySchwarz ι V₁ V₂) * (‖ι v₁‖ ^ 2 + ‖ι v₂‖ ^ 2) := by
  have hγ0 : 0 ≤ strengthenedCauchySchwarz ι V₁ V₂ :=
    strengthenedCauchySchwarz_nonneg ι V₁ V₂
  have hcs := inner_le_strengthenedCauchySchwarz ι V₁ V₂ hv₁ hv₂
  have hsq : 0 ≤ (‖ι v₁‖ - ‖ι v₂‖) ^ 2 := sq_nonneg _
  rw [map_add, @norm_add_sq_real H]
  nlinarith

/-- Cross-term bound under strengthened Cauchy–Schwarz (`paper5.tex`, Section 4, lines 487–488):
for `v₁, w₁ ∈ V_{H,1}` and `v₂, w₂ ∈ V_{H,2}`,
`|(w₁, v₂) + (w₂, v₁)| ≤ (γ / 2) * (‖v₁‖² + ‖v₂‖² + ‖w₁‖² + ‖w₂‖²)`. -/
theorem abs_cross_inner_le_strengthenedCauchySchwarz (ι : V →L[ℝ] H) (V₁ V₂ : Submodule ℝ V)
    {v₁ w₁ v₂ w₂ : V} (hv₁ : v₁ ∈ V₁) (hw₁ : w₁ ∈ V₁) (hv₂ : v₂ ∈ V₂) (hw₂ : w₂ ∈ V₂) :
    |⟪ι w₁, ι v₂⟫_ℝ + ⟪ι w₂, ι v₁⟫_ℝ| ≤
      (strengthenedCauchySchwarz ι V₁ V₂ / 2) *
        (‖ι v₁‖ ^ 2 + ‖ι v₂‖ ^ 2 + ‖ι w₁‖ ^ 2 + ‖ι w₂‖ ^ 2) := by
  have hγ0 : 0 ≤ strengthenedCauchySchwarz ι V₁ V₂ :=
    strengthenedCauchySchwarz_nonneg ι V₁ V₂
  have h1 := abs_inner_le_strengthenedCauchySchwarz ι V₁ V₂ hw₁ hv₂
  have h2 := abs_inner_le_strengthenedCauchySchwarz ι V₁ V₂ hv₁ hw₂
  rw [real_inner_comm (ι v₁) (ι w₂)]
  have habs := abs_add_le ⟪ι w₁, ι v₂⟫_ℝ ⟪ι v₁, ι w₂⟫_ℝ
  have hsq1 : 0 ≤ (‖ι w₁‖ - ‖ι v₂‖) ^ 2 := sq_nonneg _
  have hsq2 : 0 ≤ (‖ι v₁‖ - ‖ι w₂‖) ^ 2 := sq_nonneg _
  nlinarith

/-- The **coercivity infimum** `c̄ = inf_{u ∈ V_H} c(u)` (`paper5.tex`, Section 4,
lines 461 & 547). -/
noncomputable def infCoercivity (V_H : Submodule ℝ V) (c : V → ℝ) : ℝ :=
  sInf (c '' (V_H : Set V))

/-- Definitional unfolding of `infCoercivity`. -/
theorem infCoercivity_def (V_H : Submodule ℝ V) (c : V → ℝ) :
    infCoercivity V_H c = sInf (c '' (V_H : Set V)) := by
  rfl

/-- If `0 ≤ c u` for all `u ∈ V`, then `c̄ = inf_{u ∈ V_H} c(u) ≤ c u` for every `u ∈ V_H`. -/
theorem infCoercivity_le (V_H : Submodule ℝ V) {c : V → ℝ} (hc : ∀ u : V, 0 ≤ c u)
    {u : V} (hu : u ∈ V_H) :
    infCoercivity V_H c ≤ c u := by
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu, rfl⟩
  rintro _ ⟨w, _, rfl⟩
  exact hc w

/-- If `0 ≤ c u` for all `u ∈ V`, then `0 ≤ c̄ = inf_{u ∈ V_H} c(u)`. -/
theorem infCoercivity_nonneg (V_H : Submodule ℝ V) {c : V → ℝ} (hc : ∀ u : V, 0 ≤ c u) :
    0 ≤ infCoercivity V_H c := by
  refine le_csInf ⟨c 0, 0, V_H.zero_mem, rfl⟩ ?_
  rintro _ ⟨w, _, rfl⟩
  exact hc w

/-- The **mixed second-variation norm** `C₂(ξ)` (`paper5.tex`, Section 4, Lemma 4.2, line 550):
`C₂(ξ) = sup_{v ∈ V_H, w ∈ V_{H,2}} δ²F(ξ)(w, v) / (‖v‖_V ‖w‖_V)`. -/
noncomputable def mixedHessianNorm (F : V → ℝ) (V_H V₂ : Submodule ℝ V) (ξ : V) : ℝ :=
  sSup {r : ℝ | ∃ v ∈ V_H, ∃ w ∈ V₂, r = varHessian F ξ w v / (‖v‖ * ‖w‖)}

/-- Definitional unfolding of `mixedHessianNorm`. -/
theorem mixedHessianNorm_def (F : V → ℝ) (V_H V₂ : Submodule ℝ V) (ξ : V) :
    mixedHessianNorm F V_H V₂ ξ =
      sSup {r : ℝ | ∃ v ∈ V_H, ∃ w ∈ V₂, r = varHessian F ξ w v / (‖v‖ * ‖w‖)} := by
  rfl

private theorem zero_mem_mixedHessianNormSet (F : V → ℝ) (V_H V₂ : Submodule ℝ V) (ξ : V) :
    (0 : ℝ) ∈ {r : ℝ | ∃ v ∈ V_H, ∃ w ∈ V₂, r = varHessian F ξ w v / (‖v‖ * ‖w‖)} :=
  ⟨0, V_H.zero_mem, 0, V₂.zero_mem, by simp⟩

private theorem bddAbove_mixedHessianNormSet {F : V → ℝ} {C : V → ℝ}
    (hF_upper : IsSecondVarUpperBounded F C) (V_H V₂ : Submodule ℝ V) (ξ : V) :
    BddAbove {r : ℝ | ∃ v ∈ V_H, ∃ w ∈ V₂, r = varHessian F ξ w v / (‖v‖ * ‖w‖)} := by
  refine ⟨C ξ, ?_⟩
  rintro r ⟨v, _, w, _, rfl⟩
  have hCpos : 0 ≤ C ξ := le_of_lt (hF_upper.1 ξ)
  by_cases hdenom : ‖v‖ * ‖w‖ = 0
  · simpa [hdenom] using hCpos
  · have hpos : 0 < ‖v‖ * ‖w‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hdenom)
    rw [div_le_iff₀ hpos, ← mul_assoc]
    exact (le_abs_self _).trans (hF_upper.2 ξ w v)

/-- Under the standing upper-bound assumption on `δ²F`, `0 ≤ C₂(ξ)`. -/
theorem mixedHessianNorm_nonneg {F : V → ℝ} {C : V → ℝ}
    (hF_upper : IsSecondVarUpperBounded F C) (V_H V₂ : Submodule ℝ V) (ξ : V) :
    0 ≤ mixedHessianNorm F V_H V₂ ξ :=
  le_csSup (bddAbove_mixedHessianNormSet hF_upper V_H V₂ ξ)
    (zero_mem_mixedHessianNormSet F V_H V₂ ξ)

/-- Under the standing upper-bound assumption on `δ²F`, `C₂(ξ) ≤ C(ξ)` (`paper5.tex`, line 550). -/
theorem mixedHessianNorm_le_of_upperBounded {F : V → ℝ} {C : V → ℝ}
    (hF_upper : IsSecondVarUpperBounded F C) (V_H V₂ : Submodule ℝ V) (ξ : V) :
    mixedHessianNorm F V_H V₂ ξ ≤ C ξ := by
  refine csSup_le ⟨0, zero_mem_mixedHessianNormSet F V_H V₂ ξ⟩ ?_
  rintro r ⟨v, _, w, _, rfl⟩
  have hCpos : 0 ≤ C ξ := le_of_lt (hF_upper.1 ξ)
  by_cases hdenom : ‖v‖ * ‖w‖ = 0
  · simpa [hdenom] using hCpos
  · have hpos : 0 < ‖v‖ * ‖w‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hdenom)
    rw [div_le_iff₀ hpos, ← mul_assoc]
    exact (le_abs_self _).trans (hF_upper.2 ξ w v)

/-- Bound on `δ²F(ξ)(w, v)` by `C₂(ξ) ‖v‖_V ‖w‖_V` for `v ∈ V_H` and `w ∈ V_{H,2}`
(`paper5.tex`, Section 4, Lemma 4.2 proof, line 571). -/
theorem varHessian_le_mixedHessianNorm {F : V → ℝ} {C : V → ℝ}
    (hF_upper : IsSecondVarUpperBounded F C) (V_H V₂ : Submodule ℝ V) (ξ : V)
    {v w : V} (hv : v ∈ V_H) (hw : w ∈ V₂) :
    varHessian F ξ w v ≤ mixedHessianNorm F V_H V₂ ξ * (‖v‖ * ‖w‖) := by
  by_cases hdenom : ‖v‖ * ‖w‖ = 0
  · rcases mul_eq_zero.mp hdenom with hv0 | hw0
    · rw [norm_eq_zero] at hv0
      simp [hv0]
    · rw [norm_eq_zero] at hw0
      simp [hw0]
  · have hpos : 0 < ‖v‖ * ‖w‖ :=
      lt_of_le_of_ne (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hdenom)
    rw [← div_le_iff₀ hpos]
    exact le_csSup (bddAbove_mixedHessianNormSet hF_upper V_H V₂ ξ) ⟨v, hv, w, hw, rfl⟩

/-- The **supremum mixed second-variation constant** `C̄₂ = sup_{ξ ∈ V_H} C₂(ξ)`
(`paper5.tex`, Section 4, Lemma 4.2, line 547). -/
noncomputable def supMixedHessianNorm (F : V → ℝ) (V_H V₂ : Submodule ℝ V) : ℝ :=
  sSup (mixedHessianNorm F V_H V₂ '' (V_H : Set V))

/-- Definitional unfolding of `supMixedHessianNorm`. -/
theorem supMixedHessianNorm_def (F : V → ℝ) (V_H V₂ : Submodule ℝ V) :
    supMixedHessianNorm F V_H V₂ = sSup (mixedHessianNorm F V_H V₂ '' (V_H : Set V)) := by
  rfl

/-- For every `ξ ∈ V_H`, `C₂(ξ) ≤ C̄₂` provided `C₂` is bounded above on `V_H`. -/
theorem mixedHessianNorm_le_supMixedHessianNorm (F : V → ℝ) (V_H V₂ : Submodule ℝ V)
    (hbdd : BddAbove (mixedHessianNorm F V_H V₂ '' (V_H : Set V)))
    {ξ : V} (hξ : ξ ∈ V_H) :
    mixedHessianNorm F V_H V₂ ξ ≤ supMixedHessianNorm F V_H V₂ :=
  le_csSup hbdd ⟨ξ, hξ, rfl⟩

/-- Non-negativity of `C̄₂ = sup_{ξ ∈ V_H} C₂(ξ)`. -/
theorem supMixedHessianNorm_nonneg {F : V → ℝ} {C : V → ℝ}
    (hF_upper : IsSecondVarUpperBounded F C) (V_H V₂ : Submodule ℝ V)
    (hbdd : BddAbove (mixedHessianNorm F V_H V₂ '' (V_H : Set V))) :
    0 ≤ supMixedHessianNorm F V_H V₂ :=
  (mixedHessianNorm_nonneg hF_upper V_H V₂ 0).trans
    (mixedHessianNorm_le_supMixedHessianNorm F V_H V₂ hbdd V_H.zero_mem)

/-- The **subspace inverse-inequality ratio** `sup_{w ∈ W} ‖w‖_V² / ‖w‖²`
(`paper5.tex`, Section 3, line 425, and Section 4, Lemma 4.2, line 544). -/
noncomputable def subspaceInverseRatio (ι : V →L[ℝ] H) (W : Submodule ℝ V) : ℝ :=
  sSup {r : ℝ | ∃ w ∈ W, r = ‖w‖ ^ 2 / ‖ι w‖ ^ 2}

/-- Definitional unfolding of `subspaceInverseRatio`. -/
theorem subspaceInverseRatio_def (ι : V →L[ℝ] H) (W : Submodule ℝ V) :
    subspaceInverseRatio ι W = sSup {r : ℝ | ∃ w ∈ W, r = ‖w‖ ^ 2 / ‖ι w‖ ^ 2} := by
  rfl

private theorem zero_mem_subspaceInverseRatioSet (ι : V →L[ℝ] H) (W : Submodule ℝ V) :
    (0 : ℝ) ∈ {r : ℝ | ∃ w ∈ W, r = ‖w‖ ^ 2 / ‖ι w‖ ^ 2} :=
  ⟨0, W.zero_mem, by simp⟩

/-- Non-negativity of `subspaceInverseRatio ι W` when bounded above. -/
theorem subspaceInverseRatio_nonneg (ι : V →L[ℝ] H) (W : Submodule ℝ V)
    (hbdd : BddAbove {r : ℝ | ∃ w ∈ W, r = ‖w‖ ^ 2 / ‖ι w‖ ^ 2}) :
    0 ≤ subspaceInverseRatio ι W :=
  le_csSup hbdd (zero_mem_subspaceInverseRatioSet ι W)

/-- Subspace inverse inequality: for every `w ∈ W`, if `ι` is injective on `W` and the ratio set is
bounded above, then `‖w‖_V² ≤ (subspaceInverseRatio ι W) * ‖w‖²`. -/
theorem norm_sq_le_subspaceInverseRatio_mul (ι : V →L[ℝ] H) (W : Submodule ℝ V)
    (hinj : ∀ w ∈ W, ι w = 0 → w = 0)
    (hbdd : BddAbove {r : ℝ | ∃ w ∈ W, r = ‖w‖ ^ 2 / ‖ι w‖ ^ 2})
    {w : V} (hw : w ∈ W) :
    ‖w‖ ^ 2 ≤ subspaceInverseRatio ι W * ‖ι w‖ ^ 2 := by
  by_cases hιw : ‖ι w‖ = 0
  · have hw0 : w = 0 := hinj w hw (norm_eq_zero.mp hιw)
    simp [hw0]
  · have hpos : 0 < ‖ι w‖ ^ 2 := sq_pos_of_ne_zero hιw
    rw [← div_le_iff₀ hpos]
    exact le_csSup hbdd ⟨w, hw, rfl⟩

end MultiscaleConstants

end Papers.arxiv_2108_12580
