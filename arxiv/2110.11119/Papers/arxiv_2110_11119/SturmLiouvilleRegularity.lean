module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.SturmLiouvilleForm

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.ChainRule
import TauCeti.Analysis.Sobolev.W1p.LevelSet
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Classical Eigenfunction Regularity and Ground-State Positivity

This module bootstraps weak variational eigenfunctions of `schrodingerForm V hV` to classical
$C^\infty([0, 1])$ solutions of the Neumann Sturm--Liouville problem
$\partial_{xx}^2 e - V e = -\mu e$ with $\partial_x e(0) = \partial_x e(1) = 0$, proves strict
positivity of nonzero nonnegative eigenfunctions via Sturm--Liouville Cauchy uniqueness, and
normalizes the raw spectral basis so that the ground-state eigenfunction is strictly positive on
`[0, 1]`, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2110_11119.primitive_eigen_eq_zero_at_one`
* `Papers.arxiv_2110_11119.classical_regularity_of_weak_eigen`
* `Papers.arxiv_2110_11119.nonneg_eigenfunc_strictly_pos`
* `Papers.arxiv_2110_11119.exists_spectral_normalized`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 4.1.3 `\label{sssHeig}`, Eq. (13) `\label{vpH}`, Eq. (16) `\label{e0>0}`:
  smoothness and Neumann boundary conditions for eigenfunctions, and strict positivity of $e_0$
  on $[0, 1]$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

open scoped Papers.arxiv_2110_11119

section WeakEigenRegularity

private lemma hasDerivWithinAt_integral_of_continuousOn {q : ℝ → ℝ}
    (hq : ContinuousOn q (Icc (0 : ℝ) 1)) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun t ↦ ∫ ξ in (0 : ℝ)..t, q ξ) (q x) (Icc (0 : ℝ) 1) x := by
  have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  refine intervalIntegral.integral_hasDerivWithinAt_right
    ((hq.intervalIntegrable_of_Icc zero_le_one).mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]
      exact Icc_subset_Icc_right hx.2))
    ⟨Icc (0 : ℝ) 1, self_mem_nhdsWithin, hq.aestronglyMeasurable measurableSet_Icc⟩ (hq x hx)

private lemma weak_eigen_intervalIntegral {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {μ : ℝ} {u : H1UnitInterval}
    (heig : ∀ w : H1UnitInterval,
      schrodingerForm V hV u w = μ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ)
    (w : H1UnitInterval) :
    (∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x) +
      ∫ x in (0 : ℝ)..1, (V x - μ) * evalH1 u (Set.projIcc 0 1 zero_le_one x) *
        evalH1 w (Set.projIcc 0 1 zero_le_one x) = 0 := by
  have h := heig w
  rw [schrodingerForm_apply] at h
  have hgrad : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ =
      ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x := by
    rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm])
  have hpot : ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x =
      ∫ x in (0 : ℝ)..1, V x * evalH1 u (Set.projIcc 0 1 zero_le_one x) *
        evalH1 w (Set.projIcc 0 1 zero_le_one x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_evalH1 u, value_ae_eq_evalH1 w] with x hxu hxw
    rw [hxu, hxw]
  have hinn : ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ =
      ∫ x in (0 : ℝ)..1, evalH1 u (Set.projIcc 0 1 zero_le_one x) *
        evalH1 w (Set.projIcc 0 1 zero_le_one x) := by
    rw [TauCeti.W1p.inner_value_eq_setIntegral, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [value_ae_eq_evalH1 u, value_ae_eq_evalH1 w] with x hxu hxw
    rw [hxu, hxw]
  have hc1 : IntervalIntegrable
      (fun x ↦ V x * evalH1 u (Set.projIcc 0 1 zero_le_one x) *
        evalH1 w (Set.projIcc 0 1 zero_le_one x)) volume 0 1 :=
    ((hV.continuousOn.mul ((evalH1 u).continuous.comp continuous_projIcc).continuousOn).mul
      ((evalH1 w).continuous.comp continuous_projIcc).continuousOn).intervalIntegrable_of_Icc
        zero_le_one
  have hc2 : IntervalIntegrable
      (fun x ↦ μ * (evalH1 u (Set.projIcc 0 1 zero_le_one x) *
        evalH1 w (Set.projIcc 0 1 zero_le_one x))) volume 0 1 :=
    (continuousOn_const.mul ((((evalH1 u).continuous.comp continuous_projIcc).mul
      ((evalH1 w).continuous.comp continuous_projIcc)).continuousOn)).intervalIntegrable_of_Icc
        zero_le_one
  have hdiff : ∫ x in (0 : ℝ)..1, (V x - μ) * evalH1 u (Set.projIcc 0 1 zero_le_one x) *
      evalH1 w (Set.projIcc 0 1 zero_le_one x) =
      (∫ x in (0 : ℝ)..1, V x * evalH1 u (Set.projIcc 0 1 zero_le_one x) *
        evalH1 w (Set.projIcc 0 1 zero_le_one x)) -
      μ * ∫ x in (0 : ℝ)..1, evalH1 u (Set.projIcc 0 1 zero_le_one x) *
        evalH1 w (Set.projIcc 0 1 zero_le_one x) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hc1 hc2]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hdiff, ← hgrad, ← hpot, ← hinn]
  linarith

/-- Vanishing of the integrated eigenvalue residual `∫₀¹ (V(x) - μ) u(x) dx = 0` for any weak
eigenfunction `u` of `schrodingerForm V hV` with eigenvalue `μ`. -/
theorem primitive_eigen_eq_zero_at_one {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {μ : ℝ} {u : H1UnitInterval}
    (heig : ∀ w : H1UnitInterval,
      schrodingerForm V hV u w = μ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ) :
    ∫ x in (0 : ℝ)..1, (V x - μ) * evalH1 u (Set.projIcc 0 1 zero_le_one x) = 0 := by
  have h := weak_eigen_intervalIntegral hV heig (TauCeti.W1p.const 1)
  have hgrad0 : ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient u x *
      TauCeti.W1p.gradient (TauCeti.W1p.const (1 : ℝ) : H1UnitInterval) x = 0 := by
    rw [TauCeti.W1p.gradient_const, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
    have hae : (fun x ↦ TauCeti.W1p.gradient u x * (0 : L2UnitInterval) x) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  rw [hgrad0, zero_add] at h
  simpa only [evalH1_const, ContinuousMap.const_apply, mul_one] using h

private lemma exists_h1_with_gradient_eq {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    ∃ u : H1UnitInterval,
      (∀ x : Icc (0 : ℝ) 1, evalH1 u x = ∫ ξ in (0 : ℝ)..x.val, f ξ) ∧
      (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f := by
  let F : ℝ → ℝ := fun x ↦ ∫ ξ in (0 : ℝ)..x, f ξ
  have hF_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (f x) (Icc (0 : ℝ) 1) x := fun x hx ↦
    hasDerivWithinAt_integral_of_continuousOn hf hx
  have hF_c1 : ContDiffOn ℝ 1 F (Icc (0 : ℝ) 1) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun x hx ↦ (hF_deriv x hx).differentiableWithinAt, by simp, ?_⟩
    rw [show ((0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiffOn_zero]
    exact hf.congr fun x hx ↦ (hF_deriv x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  obtain ⟨uF, huF_val, huF_grad⟩ := TauCeti.W1p.exists_of_contDiffOn_Icc zero_lt_one hF_c1
  refine ⟨uF, fun x ↦ evalH1_eq_of_continuousOn uF hF_c1.continuousOn huF_val x, ?_⟩
  filter_upwards [huF_grad, ae_restrict_mem measurableSet_Ioo] with x hgx hxI
  rw [hgx, ← derivWithin_of_mem_nhds (Icc_mem_nhds hxI.1 hxI.2)]
  exact (hF_deriv x (Ioo_subset_Icc_self hxI)).derivWithin
    (uniqueDiffOn_Icc zero_lt_one x (Ioo_subset_Icc_self hxI))

private lemma gradient_ae_eq_primitive_of_weak_eigen {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {μ : ℝ} {u : H1UnitInterval}
    (heig : ∀ w : H1UnitInterval,
      schrodingerForm V hV u w = μ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ) :
    let F : ℝ → ℝ := fun x ↦
      ∫ ξ in (0 : ℝ)..x, (V ξ - μ) * evalH1 u (Set.projIcc 0 1 zero_le_one ξ)
    (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] F := by
  intro F
  let q : ℝ → ℝ := fun x ↦ (V x - μ) * evalH1 u (Set.projIcc 0 1 zero_le_one x)
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) 1) :=
    (hV.continuousOn.sub continuousOn_const).mul
      ((evalH1 u).continuous.comp continuous_projIcc).continuousOn
  have hF1 : F 1 = 0 := primitive_eigen_eq_zero_at_one hV heig
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    fun x hx ↦ (hasDerivWithinAt_integral_of_continuousOn hq_cont hx).continuousWithinAt
  obtain ⟨uF, huF_rep, huF_grad_q⟩ := exists_h1_with_gradient_eq hq_cont
  have horth : ∀ w : H1UnitInterval,
      ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient u x - F x) * TauCeti.W1p.gradient w x = 0 := by
    intro w
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one uF w
    rw [TauCeti.W1p.intervalTraceL_apply] at hibp
    simp only [← evalH1_def] at hibp
    have hL : ∫ t in (0 : ℝ)..1,
        evalH1 uF (Set.projIcc 0 1 zero_le_one t) * TauCeti.W1p.gradient w t =
        ∫ t in (0 : ℝ)..1, F t * TauCeti.W1p.gradient w t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        rw [huF_rep, Set.projIcc_of_mem zero_le_one ht]
    have hR : ∫ t in (0 : ℝ)..1,
        TauCeti.W1p.gradient uF t * evalH1 w (Set.projIcc 0 1 zero_le_one t) =
        ∫ t in (0 : ℝ)..1, q t * evalH1 w (Set.projIcc 0 1 zero_le_one t) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [huF_grad_q] with t ht
      rw [ht]
    have hbd1 : evalH1 uF ⟨1, right_mem_Icc.2 zero_le_one⟩ = 0 := by
      rw [huF_rep]; exact hF1
    have hbd0 : evalH1 uF ⟨0, left_mem_Icc.2 zero_le_one⟩ = 0 := by
      rw [huF_rep]; exact intervalIntegral.integral_same
    rw [hL, hR, hbd1, hbd0, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
    have hint1 : IntervalIntegrable (fun x ↦ TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x)
        volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        ((Lp.memLp (TauCeti.W1p.gradient u)).integrable_mul (Lp.memLp (TauCeti.W1p.gradient w)))
    have hint2 : IntervalIntegrable (fun x ↦ F x * TauCeti.W1p.gradient w x) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        ((memLp_two_of_continuousOn hF_cont).integrable_mul (Lp.memLp (TauCeti.W1p.gradient w)))
    calc ∫ x in (0 : ℝ)..1, (TauCeti.W1p.gradient u x - F x) * TauCeti.W1p.gradient w x
        = (∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x) -
            ∫ x in (0 : ℝ)..1, F x * TauCeti.W1p.gradient w x := by
          rw [← intervalIntegral.integral_sub hint1 hint2]
          exact intervalIntegral.integral_congr fun x _ ↦ by ring
      _ = (∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient u x * TauCeti.W1p.gradient w x) +
            ∫ x in (0 : ℝ)..1, q x * evalH1 w (Set.projIcc 0 1 zero_le_one x) := by
          rw [hibp]; ring
      _ = 0 := weak_eigen_intervalIntegral hV heig w
  obtain ⟨wF, _, hwF_grad_F⟩ := exists_h1_with_gradient_eq hF_cont
  have hdiff_grad : (TauCeti.W1p.gradient (u - wF) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ TauCeti.W1p.gradient u x - F x := by
    rw [TauCeti.W1p.gradient_sub]
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient wF),
      hwF_grad_F] with x hsub hF
    rw [hsub, Pi.sub_apply, hF]
  have hsq0 : ∫ x in Ioo (0 : ℝ) 1, (TauCeti.W1p.gradient u x - F x) ^ 2 = 0 := by
    have h0 := horth (u - wF)
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h0
    refine (integral_congr_ae ?_).trans h0
    filter_upwards [hdiff_grad] with x hx
    rw [hx, sq]
  have hint_sq : Integrable (fun x ↦ (TauCeti.W1p.gradient u x - F x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hmem : MemLp (fun x ↦ TauCeti.W1p.gradient u x - F x) 2
        (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (Lp.memLp (TauCeti.W1p.gradient u)).sub (memLp_two_of_continuousOn hF_cont)
    simpa only [Real.norm_eq_abs, sq_abs] using hmem.norm.integrable_sq
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hsq0).mono
    fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

/-- Classical $C^\infty([0, 1])$ regularity, homogeneous Neumann boundary conditions, and pointwise
second-order Sturm--Liouville ODE for any weak eigenfunction `u` of `schrodingerForm V hV`. -/
theorem classical_regularity_of_weak_eigen {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {μ : ℝ} {u : H1UnitInterval}
    (heig : ∀ w : H1UnitInterval,
      schrodingerForm V hV u w = μ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ) :
    let e : ℝ → ℝ := fun x ↦ evalH1 u (Set.projIcc 0 1 zero_le_one x)
    ContDiffOn ℝ ∞ e (Icc (0 : ℝ) 1) ∧
    derivWithin e (Icc (0 : ℝ) 1) 0 = 0 ∧
    derivWithin e (Icc (0 : ℝ) 1) 1 = 0 ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin e (Icc (0 : ℝ) 1) x = ∫ ξ in (0 : ℝ)..x, (V ξ - μ) * e ξ) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt e (derivWithin e (Icc (0 : ℝ) 1) x) (Icc (0 : ℝ) 1) x ∧
      HasDerivWithinAt (derivWithin e (Icc (0 : ℝ) 1)) ((V x - μ) * e x) (Icc (0 : ℝ) 1) x) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (derivWithin e (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) x - V x * e x = -μ * e x) := by
  intro e
  let F : ℝ → ℝ := fun x ↦ ∫ ξ in (0 : ℝ)..x, (V ξ - μ) * e ξ
  have he_cont : ContinuousOn e (Icc (0 : ℝ) 1) :=
    ((evalH1 u).continuous.comp continuous_projIcc).continuousOn
  have hq_cont : ContinuousOn (fun ξ ↦ (V ξ - μ) * e ξ) (Icc (0 : ℝ) 1) :=
    (hV.continuousOn.sub continuousOn_const).mul he_cont
  have hF_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F ((V x - μ) * e x) (Icc (0 : ℝ) 1) x :=
    fun x hx ↦ hasDerivWithinAt_integral_of_continuousOn hq_cont hx
  have hF_cont : ContinuousOn F (Icc (0 : ℝ) 1) := fun x hx ↦ (hF_deriv x hx).continuousWithinAt
  have hgrad_ae := gradient_ae_eq_primitive_of_weak_eigen hV heig
  have he_eq : ∀ x ∈ Icc (0 : ℝ) 1, e x = e 0 + ∫ s in (0 : ℝ)..x, F s := by
    intro x hx
    have hftc := integral_gradient_eq_evalH1_sub u ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨x, hx⟩
    have hint_eq : ∫ s in (0 : ℝ)..x, TauCeti.W1p.gradient u s = ∫ s in (0 : ℝ)..x, F s := by
      rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hx.2)
        hgrad_ae)
    have he0 : e 0 = evalH1 u ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
      simp only [e, Set.projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)]
    have hex : e x = evalH1 u ⟨x, hx⟩ := by simp only [e, Set.projIcc_of_mem zero_le_one hx]
    linarith [hftc, hint_eq, he0, hex]
  have he_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt e (F x) (Icc (0 : ℝ) 1) x := fun x hx ↦ by
    have h1 : HasDerivWithinAt (fun t ↦ e 0 + ∫ s in (0 : ℝ)..t, F s) (F x) (Icc (0 : ℝ) 1) x := by
      simpa using (hasDerivWithinAt_integral_of_continuousOn hF_cont hx).const_add (e 0)
    exact h1.congr he_eq (he_eq x hx)
  have hde_eq : EqOn (derivWithin e (Icc (0 : ℝ) 1)) F (Icc (0 : ℝ) 1) := fun x hx ↦
    (he_deriv x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  have hde_deriv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (derivWithin e (Icc (0 : ℝ) 1)) ((V x - μ) * e x) (Icc (0 : ℝ) 1) x :=
    fun x hx ↦ (hF_deriv x hx).congr hde_eq (hde_eq hx)
  have hsmooth_nat : ∀ k : ℕ, ContDiffOn ℝ k e (Icc (0 : ℝ) 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · rw [Nat.cast_zero, contDiffOn_zero]; exact he_cont
      · rw [Nat.cast_one, show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
          contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
        refine ⟨fun x hx ↦ (he_deriv x hx).differentiableWithinAt, by simp, ?_⟩
        rw [Nat.cast_zero, contDiffOn_zero]; exact hF_cont.congr hde_eq
      · rw [show ((k + 2 : ℕ) : ℕ∞ω) = ((k + 1 : ℕ) : ℕ∞ω) + 1 from by push_cast; rfl,
          contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
        refine ⟨fun x hx ↦ (he_deriv x hx).differentiableWithinAt, by simp, ?_⟩
        rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 from by push_cast; rfl,
          contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
        refine ⟨fun x hx ↦ (hde_deriv x hx).differentiableWithinAt, by simp, ?_⟩
        exact (((hV.contDiffOn_nat k).sub contDiffOn_const).mul (ih k (by omega))).congr
          fun x hx ↦ (hde_deriv x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)
  refine ⟨contDiffOn_infty.mpr hsmooth_nat, ?_, ?_, fun x hx ↦ hde_eq hx, fun x hx ↦ ?_,
    fun x hx ↦ ?_⟩
  · rw [hde_eq (left_mem_Icc.2 zero_le_one)]; exact intervalIntegral.integral_same
  · rw [hde_eq (right_mem_Icc.2 zero_le_one)]; exact primitive_eigen_eq_zero_at_one hV heig
  · exact ⟨by rw [hde_eq hx]; exact he_deriv x hx, hde_deriv x hx⟩
  · rw [(hde_deriv x hx).derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]; ring

end WeakEigenRegularity

section GroundNormalization

private def absH1 (u : H1UnitInterval) : H1UnitInterval :=
  TauCeti.W1p.posPart ENNReal.ofNat_ne_top u + TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u)

private lemma value_absH1_ae (u : H1UnitInterval) :
    (TauCeti.W1p.value (absH1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ |TauCeti.W1p.value u x| := by
  filter_upwards [TauCeti.W1p.value_add_ae (TauCeti.W1p.posPart ENNReal.ofNat_ne_top u)
      (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u)),
    Lp.coeFn_posPart (TauCeti.W1p.value u), Lp.coeFn_posPart (TauCeti.W1p.value (-u)),
    TauCeti.W1p.value_neg_ae u] with x hxa hx1 hx2 hxn
  rw [absH1, hxa, Pi.add_apply, TauCeti.W1p.value_posPart, TauCeti.W1p.value_posPart, hx1, hx2,
    hxn, Pi.neg_apply]
  rcases le_total 0 (TauCeti.W1p.value u x) with h | h
  · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
  · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]

private lemma norm_value_absH1 (u : H1UnitInterval) :
    ‖TauCeti.W1p.value (absH1 u)‖ = ‖TauCeti.W1p.value u‖ := by
  have hsq : ‖TauCeti.W1p.value (absH1 u)‖ ^ 2 = ‖TauCeti.W1p.value u‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq,
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
    refine integral_congr_ae ?_
    filter_upwards [value_absH1_ae u] with x hx
    rw [hx, sq_abs]
  nlinarith [norm_nonneg (TauCeti.W1p.value (absH1 u)), norm_nonneg (TauCeti.W1p.value u)]

private lemma evalH1_absH1 (u : H1UnitInterval) (x : Icc (0 : ℝ) 1) :
    evalH1 (absH1 u) x = |evalH1 u x| := by
  have hc : ContinuousOn (fun t ↦ |evalH1 u (Set.projIcc 0 1 zero_le_one t)|) (Icc (0 : ℝ) 1) :=
    (continuous_abs.comp ((evalH1 u).continuous.comp continuous_projIcc)).continuousOn
  have hae : (TauCeti.W1p.value (absH1 u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t ↦ |evalH1 u (Set.projIcc 0 1 zero_le_one t)| := by
    filter_upwards [value_absH1_ae u, value_ae_eq_evalH1 u] with t ht1 ht2
    rw [ht1, ht2]
  simpa only [Set.projIcc_of_mem zero_le_one x.property] using
    evalH1_eq_of_continuousOn (absH1 u) hc hae x

private lemma schrodingerForm_absH1_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u : H1UnitInterval) :
    schrodingerForm V hV (absH1 u) (absH1 u) = schrodingerForm V hV u u := by
  rw [schrodingerForm_self_eq, schrodingerForm_self_eq]
  have hpot : ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value (absH1 u) x ^ 2 =
      ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [value_absH1_ae u] with x hx
    rw [hx, sq_abs]
  have hgrad : ‖TauCeti.W1p.gradient (absH1 u)‖ ^ 2 = ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hneg_grad : (TauCeti.W1p.gradient (-u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun x ↦ -(TauCeti.W1p.gradient u x) := by
      rw [TauCeti.W1p.gradient_neg]; exact Lp.coeFn_neg (TauCeti.W1p.gradient u)
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add
        (TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top u))
        (TauCeti.W1p.gradient (TauCeti.W1p.posPart ENNReal.ofNat_ne_top (-u))),
      TauCeti.W1p.gradient_posPart_ae ENNReal.ofNat_ne_top u,
      TauCeti.W1p.gradient_posPart_ae ENNReal.ofNat_ne_top (-u),
      TauCeti.W1p.value_neg_ae u, hneg_grad,
      TauCeti.W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u 0] with
      x hxa hxg1 hxg2 hnv hng hlv
    rw [absH1, TauCeti.W1p.gradient_add, hxa, Pi.add_apply, hxg1, hxg2]
    rcases lt_trichotomy (TauCeti.W1p.value u x) 0 with hlt | heq | hgt
    · have hpos_neg : 0 < TauCeti.W1p.value (-u) x := by rw [hnv, Pi.neg_apply]; linarith
      rw [Set.indicator_of_notMem (not_lt.mpr hlt.le), Set.indicator_of_mem hpos_neg, zero_add,
        hng, norm_neg]
    · have hnot1 : x ∉ {y | 0 < TauCeti.W1p.value u y} := by
        change ¬ (0 < TauCeti.W1p.value u x); linarith
      have hnot2 : x ∉ {y | 0 < TauCeti.W1p.value (-u) y} := by
        change ¬ (0 < TauCeti.W1p.value (-u) x); rw [hnv, Pi.neg_apply]; linarith
      rw [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2, add_zero, hlv heq]
    · have hnot2 : x ∉ {y | 0 < TauCeti.W1p.value (-u) y} := by
        change ¬ (0 < TauCeti.W1p.value (-u) x); rw [hnv, Pi.neg_apply]; linarith
      rw [Set.indicator_of_mem hgt, Set.indicator_of_notMem hnot2, add_zero]
  rw [hgrad, hpot]

/-- Any nonzero nonnegative weak eigenfunction `u` of `schrodingerForm V hV` is strictly positive
everywhere on `[0, 1]`. -/
theorem nonneg_eigenfunc_strictly_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {μ : ℝ} {u : H1UnitInterval} (hu_ne : u ≠ 0)
    (heig : ∀ w : H1UnitInterval,
      schrodingerForm V hV u w = μ * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ)
    (hnonneg : ∀ x : Icc (0 : ℝ) 1, 0 ≤ evalH1 u x) :
    ∀ x : Icc (0 : ℝ) 1, 0 < evalH1 u x := by
  let e : ℝ → ℝ := fun x ↦ evalH1 u (Set.projIcc 0 1 zero_le_one x)
  obtain ⟨_, hbc0, hbc1, _, hderiv, _⟩ := classical_regularity_of_weak_eigen hV heig
  have hsl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ (1 : ℝ)) (fun x ↦ μ - V x)
      e (derivWithin e (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    ODE.isSturmLiouvilleSolOn_iff.mpr fun x hx ↦
      ⟨zero_lt_one, by simpa only [div_one] using (hderiv x hx).1,
        (hderiv x hx).2.congr_deriv (by ring)⟩
  intro x
  by_contra hle
  have hx0 : e x.val = 0 := le_antisymm
    (by simpa only [e, Set.projIcc_of_mem zero_le_one x.property] using not_lt.mp hle)
    (by simpa only [e, Set.projIcc_of_mem zero_le_one x.property] using hnonneg x)
  have hdx0 : derivWithin e (Icc (0 : ℝ) 1) x.val = 0 := by
    rcases eq_or_lt_of_le x.property.1 with h0 | hpos
    · rw [← h0]; exact hbc0
    · rcases eq_or_lt_of_le x.property.2 with h1 | hlt
      · rw [h1]; exact hbc1
      · have hmin : IsLocalMin e x.val :=
          Filter.Eventually.mono (Ioo_mem_nhds hpos hlt) fun t ht ↦ by
            rw [hx0]
            simpa only [e, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self ht)] using
              hnonneg ⟨t, Ioo_subset_Icc_self ht⟩
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hpos hlt)]
        exact hmin.deriv_eq_zero
  have hzero := ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
    (continuousOn_const.sub hV.continuousOn) hsl x.property hx0 hdx0
  exact hu_ne <| evalH1_injective <| by
    ext y
    simpa only [e, Set.projIcc_of_mem zero_le_one y.property, map_zero, ContinuousMap.zero_apply]
      using (hzero y.val y.property).1

private lemma raw_ground_state_strictly_signed {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {basis : HilbertBasis ℕ ℝ L2UnitInterval} {eigval : ℕ → ℝ} {eigvec : ℕ → H1UnitInterval}
    (hmono : Monotone eigval)
    (hval : ∀ n, TauCeti.W1p.value (eigvec n) = basis n)
    (heig : ∀ (n : ℕ) (w : H1UnitInterval),
      schrodingerForm V hV (eigvec n) w =
        eigval n * ⟪TauCeti.W1p.value (eigvec n), TauCeti.W1p.value w⟫_ℝ) :
    (∀ x : Icc (0 : ℝ) 1, 0 < evalH1 (eigvec 0) x) ∨
    (∀ x : Icc (0 : ℝ) 1, evalH1 (eigvec 0) x < 0) := by
  have hrayleigh : ∀ w : H1UnitInterval,
      eigval 0 * ‖TauCeti.W1p.value w‖ ^ 2 ≤ schrodingerForm V hV w w := by
    intro w
    have hparseval : HasSum (fun n ↦ (basis.repr (TauCeti.W1p.value w) n) ^ 2)
        (‖TauCeti.W1p.value w‖ ^ 2) := by
      have h := basis.hasSum_inner_mul_inner (TauCeti.W1p.value w) (TauCeti.W1p.value w)
      simp only [real_inner_self_eq_norm_sq] at h
      exact h.congr_fun fun n ↦ by
        rw [HilbertBasis.repr_apply_apply, real_inner_comm (basis n), sq]
    have hfin : ∀ s : Finset ℕ,
        ∑ n ∈ s, eigval n * (basis.repr (TauCeti.W1p.value w) n) ^ 2 ≤
          schrodingerForm V hV w w := by
      intro s
      set p : H1UnitInterval := ∑ n ∈ s, basis.repr (TauCeti.W1p.value w) n • eigvec n
      have hnn : 0 ≤ schrodingerForm V hV (w - p) (w - p) :=
        (isCoercive_schrodingerForm hV).apply_self_nonneg _
      have hcross : schrodingerForm V hV p w =
          ∑ n ∈ s, eigval n * (basis.repr (TauCeti.W1p.value w) n) ^ 2 := by
        simp only [p, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [heig n w, hval n, ← HilbertBasis.repr_apply_apply]; ring
      have hself : schrodingerForm V hV p p =
          ∑ n ∈ s, eigval n * (basis.repr (TauCeti.W1p.value w) n) ^ 2 :=
        schrodingerForm_sum_eigen hV s eigval eigvec
          (fun n _ ↦ by
            rw [heig n (eigvec n), hval n, real_inner_self_eq_norm_sq, basis.orthonormal.1 n,
              one_pow, mul_one])
          (fun m _ n _ hmn ↦ by
            rw [heig m (eigvec n), hval m, hval n, basis.orthonormal.2 hmn, mul_zero]) _
      have hexp : schrodingerForm V hV (w - p) (w - p) =
          schrodingerForm V hV w w - 2 * schrodingerForm V hV p w + schrodingerForm V hV p p := by
        simp only [map_sub, sub_apply, schrodingerForm_symm hV w p]; ring
      linarith
    have hmul : HasSum (fun n ↦ eigval 0 * (basis.repr (TauCeti.W1p.value w) n) ^ 2)
        (eigval 0 * ‖TauCeti.W1p.value w‖ ^ 2) := hparseval.mul_left (eigval 0)
    exact le_of_tendsto hmul (Eventually.of_forall fun s ↦
      (Finset.sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_right (hmono (Nat.zero_le n)) (sq_nonneg _)).trans (hfin s))
  have hmin_eigen : ∀ u : H1UnitInterval,
      schrodingerForm V hV u u = eigval 0 * ‖TauCeti.W1p.value u‖ ^ 2 →
      ∀ w : H1UnitInterval,
        schrodingerForm V hV u w = eigval 0 * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ := by
    intro u hu w
    have hq : ∀ t : ℝ,
        0 ≤ 2 * t * (schrodingerForm V hV u w -
              eigval 0 * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ) +
            t ^ 2 * (schrodingerForm V hV w w - eigval 0 * ‖TauCeti.W1p.value w‖ ^ 2) := by
      intro t
      have hr := hrayleigh (u + t • w)
      have hL : ‖TauCeti.W1p.value (u + t • w)‖ ^ 2 =
          ‖TauCeti.W1p.value u‖ ^ 2 + 2 * t * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ +
            t ^ 2 * ‖TauCeti.W1p.value w‖ ^ 2 := by
        have hv : TauCeti.W1p.value (u + t • w) =
            TauCeti.W1p.value u + t • TauCeti.W1p.value w := by
          rw [← TauCeti.W1p.valueL_apply, map_add, map_smul, TauCeti.W1p.valueL_apply,
            TauCeti.W1p.valueL_apply]
        rw [hv, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right]; ring
      have hR : schrodingerForm V hV (u + t • w) (u + t • w) =
          schrodingerForm V hV u u + 2 * t * schrodingerForm V hV u w +
            t ^ 2 * schrodingerForm V hV w w := by
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul,
          schrodingerForm_symm hV w u]; ring
      rw [hL, hR] at hr; nlinarith
    set A : ℝ := schrodingerForm V hV u w - eigval 0 * ⟪TauCeti.W1p.value u, TauCeti.W1p.value w⟫_ℝ
    set B : ℝ := schrodingerForm V hV w w - eigval 0 * ‖TauCeti.W1p.value w‖ ^ 2
    have hA0 : A = 0 := by
      by_contra hne
      have hBp : 0 < B + 1 := by linarith [hrayleigh w]
      have ht := hq (-A / (B + 1))
      have hval_t : 2 * (-A / (B + 1)) * A + (-A / (B + 1)) ^ 2 * B =
          -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 := by field_simp [hBp.ne']; ring
      have hneg : -(A ^ 2 * (B + 2)) / (B + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hne) (by linarith)))
          (sq_pos_of_pos hBp)
      linarith
    exact sub_eq_zero.mp hA0
  have habs_min : schrodingerForm V hV (absH1 (eigvec 0)) (absH1 (eigvec 0)) =
      eigval 0 * ‖TauCeti.W1p.value (absH1 (eigvec 0))‖ ^ 2 := by
    rw [schrodingerForm_absH1_eq, norm_value_absH1, heig 0 (eigvec 0), real_inner_self_eq_norm_sq]
  have habs_ne : absH1 (eigvec 0) ≠ 0 := by
    intro h0
    have h1 : ‖TauCeti.W1p.value (absH1 (eigvec 0))‖ = 1 := by
      rw [norm_value_absH1, hval 0, basis.orthonormal.1 0]
    rw [h0, ← TauCeti.W1p.valueL_apply, map_zero, norm_zero] at h1
    norm_num at h1
  have habs_pos : ∀ x : Icc (0 : ℝ) 1, 0 < |evalH1 (eigvec 0) x| := fun x ↦ by
    rw [← evalH1_absH1]
    exact nonneg_eigenfunc_strictly_pos hV habs_ne (hmin_eigen _ habs_min)
      (fun y ↦ by rw [evalH1_absH1]; exact abs_nonneg _) x
  have hne0 : ∀ x : Icc (0 : ℝ) 1, evalH1 (eigvec 0) x ≠ 0 := fun x hx ↦
    lt_irrefl (0 : ℝ) (by simpa [hx] using habs_pos x)
  have hcont : ContinuousOn (fun t ↦ evalH1 (eigvec 0) (Set.projIcc 0 1 zero_le_one t))
      (Icc (0 : ℝ) 1) :=
    ((evalH1 (eigvec 0)).continuous.comp continuous_projIcc).continuousOn
  rcases lt_or_gt_of_ne (hne0 ⟨0, left_mem_Icc.2 zero_le_one⟩) with hneg | hpos0
  · right; intro x; by_contra hge
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc x.property.1
      (hcont.mono (Icc_subset_Icc_right x.property.2))
      ⟨by simpa [Set.projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)] using hneg.le,
       by simpa [Set.projIcc_of_mem zero_le_one x.property] using not_lt.mp hge⟩
    have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans x.property.2⟩
    exact hne0 ⟨c, hcI⟩ (by simpa [Set.projIcc_of_mem zero_le_one hcI] using hc0)
  · left; intro x; by_contra hle
    obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' x.property.1
      (hcont.mono (Icc_subset_Icc_right x.property.2))
      ⟨by simpa [Set.projIcc_of_mem zero_le_one x.property] using not_lt.mp hle,
       by simpa [Set.projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)] using hpos0.le⟩
    have hcI : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1, hc.2.trans x.property.2⟩
    exact hne0 ⟨c, hcI⟩ (by simpa [Set.projIcc_of_mem zero_le_one hcI] using hc0)

/-- Existence of a normalized orthonormal `L²(0, 1)` eigenbasis of `schrodingerForm V hV` whose
ground-state eigenfunction is strictly positive on `[0, 1]`. -/
theorem exists_spectral_normalized {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    ∃ (basis : HilbertBasis ℕ ℝ L2UnitInterval) (eigval : ℕ → ℝ) (eigvec : ℕ → H1UnitInterval),
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, TauCeti.W1p.value (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (w : H1UnitInterval),
        schrodingerForm V hV (eigvec n) w =
          eigval n * ⟪TauCeti.W1p.value (eigvec n), TauCeti.W1p.value w⟫_ℝ) ∧
      (∀ x : Icc (0 : ℝ) 1, 0 < evalH1 (eigvec 0) x) := by
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hval, heig⟩ := exists_spectral_raw hV
  rcases raw_ground_state_strictly_signed hV hmono hval heig with hpos0 | hneg0
  · exact ⟨basis, eigval, eigvec, hpos, hmono, htend, hval, heig, hpos0⟩
  · let sgn : ℕ → ℝ := fun n ↦ if n = 0 then -1 else 1
    have hsgn_sq (n : ℕ) : sgn n * sgn n = 1 := by by_cases h : n = 0 <;> simp [sgn, h]
    have hsgn_abs (n : ℕ) : |sgn n| = 1 := by by_cases h : n = 0 <;> simp [sgn, h]
    let vec' : ℕ → H1UnitInterval := fun n ↦ sgn n • eigvec n
    let b' : ℕ → L2UnitInterval := fun n ↦ sgn n • basis n
    have horth' : Orthonormal ℝ b' := ⟨fun n ↦ by
      simp [b', norm_smul, Real.norm_eq_abs, hsgn_abs, basis.orthonormal.1 n],
      fun m n hmn ↦ by simp [b', inner_smul_left, inner_smul_right, basis.orthonormal.2 hmn]⟩
    have hspan' : ⊤ ≤ (Submodule.span ℝ (Set.range b')).topologicalClosure := by
      have hle : Submodule.span ℝ (Set.range basis) ≤ Submodule.span ℝ (Set.range b') :=
        Submodule.span_le.mpr fun _ ⟨n, hn⟩ ↦ by
          rw [← hn]
          have hsmul : sgn n • b' n ∈ Submodule.span ℝ (Set.range b') :=
            Submodule.smul_mem _ (sgn n) (Submodule.subset_span ⟨n, rfl⟩)
          have hmem : basis n ∈ Submodule.span ℝ (Set.range b') := by
            simpa only [b', smul_smul, hsgn_sq n, one_smul] using hsmul
          exact hmem
      calc (⊤ : Submodule ℝ L2UnitInterval)
          = (Submodule.span ℝ (Set.range basis)).topologicalClosure := basis.dense_span.symm
        _ ≤ (Submodule.span ℝ (Set.range b')).topologicalClosure :=
            Submodule.topologicalClosure_mono hle
    let basis' : HilbertBasis ℕ ℝ L2UnitInterval := HilbertBasis.mk horth' hspan'
    refine ⟨basis', eigval, vec', hpos, hmono, htend, fun n ↦ ?_, fun n w ↦ ?_, fun x ↦ ?_⟩
    · simp only [basis', HilbertBasis.coe_mk, b', vec', ← hval n, ← TauCeti.W1p.valueL_apply,
        map_smul]
    · simp only [vec', map_smul, smul_apply, smul_eq_mul, heig n w, ← TauCeti.W1p.valueL_apply,
        inner_smul_left, RCLike.conj_to_real]; ring
    · have : evalH1 (vec' 0) x = -evalH1 (eigvec 0) x := by simp [vec', sgn]
      linarith [hneg0 x]

end GroundNormalization

end Papers.arxiv_2110_11119
