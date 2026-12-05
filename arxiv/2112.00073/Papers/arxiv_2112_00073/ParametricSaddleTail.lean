module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Tail Implicit Function Theorem for 1D Unstable Saddle Manifolds

This module proves local `C¹` parametric dependence on the asymptotic tail `(-∞, T₁]` for 1D
unstable saddle manifolds of nonautonomous scalar ODEs `y'(τ) = g p (xFlow τ) (y τ)`.

## Main declarations

* `eqOn_Icc_of_local_lip`: local uniqueness on compact intervals via Gronwall comparison.
* `contDiffAt_tail_unstable`: local `C¹` parameterization of the unstable tail in
  `BoundedContinuousFunction (Set.Iic T₁) ℝ` via the Banach-space implicit function theorem.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.6:
  smooth dependence of saddle manifolds on parameters in Propositions `\label{lambda c1 prop}`
  (Prop. 3.26) and `\label{E c1 prop}` (Prop. 3.27).
-/

public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Bounded Tail-Integral Linear Operator on `Set.Iic T →ᵇ ℝ` -/

private lemma tail_integrableOn_bcf {lam : ℝ} (hlam : 0 < lam) (T : ℝ)
    (ψ : BoundedContinuousFunction (Set.Iic T) ℝ) {τ : ℝ} (_hτ : τ ≤ T) :
    IntegrableOn (fun s ↦ Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩) (Set.Iic τ) := by
  refine ((integrableOn_exp_mul_Iic hlam τ).const_mul ‖ψ‖).mono' ?_ ?_
  · refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (ψ.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _)))
      |>.aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Iic]
    refine Eventually.of_forall fun s _ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm ‖ψ‖]
    have hbd : |ψ ⟨min s T, min_le_right s T⟩| ≤ ‖ψ‖ := by
      simpa only [Real.norm_eq_abs] using ψ.norm_coe_le_norm ⟨min s T, min_le_right s T⟩
    exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le

private lemma tail_integral_split_bcf {lam : ℝ} (hlam : 0 < lam) (T : ℝ)
    (ψ : BoundedContinuousFunction (Set.Iic T) ℝ) {τ : ℝ} (hτ : τ ≤ T) :
    (∫ s in Set.Iic τ, Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩) =
      (∫ s in Set.Iic T, Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩) +
        ∫ s in T..τ, Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩ := by
  have hdisj : Disjoint (Set.Iic τ) (Set.Ioc τ T) := Iic_disjoint_Ioc le_rfl
  have hunion : Set.Iic τ ∪ Set.Ioc τ T = Set.Iic T := Iic_union_Ioc_eq_Iic hτ
  have hi1 := tail_integrableOn_bcf hlam T ψ hτ
  have hi2 : IntegrableOn (fun s ↦ Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩)
      (Set.Ioc τ T) :=
    (tail_integrableOn_bcf hlam T ψ le_rfl).mono_set Ioc_subset_Iic_self
  have hu := setIntegral_union hdisj measurableSet_Ioc hi1 hi2
  rw [hunion, ← intervalIntegral.integral_of_le hτ] at hu
  have hsym := intervalIntegral.integral_symm (μ := volume)
    (f := fun s ↦ Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩) τ T
  linarith

private lemma tail_continuous_ext_bcf {lam : ℝ} (hlam : 0 < lam) (T : ℝ)
    (ψ : BoundedContinuousFunction (Set.Iic T) ℝ) :
    Continuous (fun t : Set.Iic T ↦
      Real.exp (-lam * (t : ℝ)) *
        ∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩) := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩
  let C : ℝ := ∫ s in Set.Iic T, f s
  have hfc : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (ψ.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _))
  have hG_cont : Continuous (fun r : ℝ ↦ Real.exp (-lam * r) * (C + ∫ s in T..r, f s)) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add (continuous_iff_continuousAt.mpr fun r ↦
        (hfc.integral_hasStrictDerivAt T r).hasDerivAt.continuousAt))
  refine (hG_cont.comp continuous_subtype_val).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [tail_integral_split_bcf hlam T ψ t.2]

private lemma tail_integral_bound_bcf {lam : ℝ} (hlam : 0 < lam) (T : ℝ)
    (ψ : BoundedContinuousFunction (Set.Iic T) ℝ) (t : Set.Iic T) :
    |Real.exp (-lam * (t : ℝ)) *
        ∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩| ≤
      (1 / lam) * ‖ψ‖ := by
  have hint := tail_integrableOn_bcf hlam T ψ t.2
  have hi_exp := (integrableOn_exp_mul_Iic hlam (t : ℝ)).const_mul ‖ψ‖
  have hnorm_le :
      ‖∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩‖ ≤
        ∫ s in Set.Iic (t : ℝ), ‖ψ‖ * Real.exp (lam * s) := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm hi_exp ?_)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm ‖ψ‖]
    have hbd : |ψ ⟨min s T, min_le_right s T⟩| ≤ ‖ψ‖ := by
      simpa only [Real.norm_eq_abs] using ψ.norm_coe_le_norm ⟨min s T, min_le_right s T⟩
    exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
  have hexp_int : (∫ s in Set.Iic (t : ℝ), ‖ψ‖ * Real.exp (lam * s)) =
      ‖ψ‖ * (Real.exp (lam * (t : ℝ)) / lam) := by
    rw [integral_const_mul, integral_exp_mul_Iic hlam (t : ℝ)]
  rw [Real.norm_eq_abs, hexp_int] at hnorm_le
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_mul : Real.exp (-lam * (t : ℝ)) * (‖ψ‖ * (Real.exp (lam * (t : ℝ)) / lam)) =
      (1 / lam) * ‖ψ‖ := by
    have h1 : Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (t : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (-lam * (t : ℝ)) * (‖ψ‖ * (Real.exp (lam * (t : ℝ)) / lam))
          = (Real.exp (-lam * (t : ℝ)) * Real.exp (lam * (t : ℝ))) * ((1 / lam) * ‖ψ‖) := by ring
      _ = (1 / lam) * ‖ψ‖ := by rw [h1, one_mul]
  calc
    Real.exp (-lam * (t : ℝ)) *
        |∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩|
        ≤ Real.exp (-lam * (t : ℝ)) * (‖ψ‖ * (Real.exp (lam * (t : ℝ)) / lam)) :=
          mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le
    _ = (1 / lam) * ‖ψ‖ := hexp_mul

private lemma tail_integral_bound_at {lam T M τ : ℝ} (hlam : 0 < lam)
    (ψ : BoundedContinuousFunction (Set.Iic T) ℝ) (hτ : τ ≤ T) (_hM : 0 ≤ M)
    (hbd : ∀ s ≤ τ, |ψ ⟨min s T, min_le_right s T⟩| ≤ M) :
    |Real.exp (-lam * τ) *
        ∫ s in Set.Iic τ, Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩| ≤
      M / lam := by
  have hint := tail_integrableOn_bcf hlam T ψ hτ
  have hi_exp := (integrableOn_exp_mul_Iic hlam τ).const_mul M
  have hnorm_le :
      ‖∫ s in Set.Iic τ, Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩‖ ≤
        ∫ s in Set.Iic τ, M * Real.exp (lam * s) := by
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae hint.norm hi_exp ?_)
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
    exact mul_le_mul_of_nonneg_left (hbd s (mem_Iic.mp hs)) (Real.exp_pos _).le
  have hexp_int : (∫ s in Set.Iic τ, M * Real.exp (lam * s)) =
      M * (Real.exp (lam * τ) / lam) := by
    rw [integral_const_mul, integral_exp_mul_Iic hlam τ]
  rw [Real.norm_eq_abs, hexp_int] at hnorm_le
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_mul : Real.exp (-lam * τ) * (M * (Real.exp (lam * τ) / lam)) = M / lam := by
    have h1 : Real.exp (-lam * τ) * Real.exp (lam * τ) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (-lam * τ) * (M * (Real.exp (lam * τ) / lam))
          = (Real.exp (-lam * τ) * Real.exp (lam * τ)) * (M / lam) := by ring
      _ = M / lam := by rw [h1, one_mul]
  calc
    Real.exp (-lam * τ) *
        |∫ s in Set.Iic τ, Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩|
        ≤ Real.exp (-lam * τ) * (M * (Real.exp (lam * τ) / lam)) :=
          mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le
    _ = M / lam := hexp_mul

private def tailOpFun {lam : ℝ} (hlam : 0 < lam) (T : ℝ)
    (ψ : BoundedContinuousFunction (Set.Iic T) ℝ) :
    BoundedContinuousFunction (Set.Iic T) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic T ↦
      Real.exp (-lam * (t : ℝ)) *
        ∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩)
    (tail_continuous_ext_bcf hlam T ψ)
    ((1 / lam) * ‖ψ‖)
    (fun t ↦ by simpa only [Real.norm_eq_abs] using tail_integral_bound_bcf hlam T ψ t)

private lemma tailOpFun_apply {lam : ℝ} (hlam : 0 < lam) (T : ℝ)
    (ψ : BoundedContinuousFunction (Set.Iic T) ℝ) (t : Set.Iic T) :
    tailOpFun hlam T ψ t =
      Real.exp (-lam * (t : ℝ)) *
        ∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩ := rfl

private def tailOp {lam : ℝ} (hlam : 0 < lam) (T : ℝ) :
    BoundedContinuousFunction (Set.Iic T) ℝ →L[ℝ] BoundedContinuousFunction (Set.Iic T) ℝ :=
  LinearMap.mkContinuous
    { toFun := tailOpFun hlam T
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext t
        simp only [FunLike.coe_add, Pi.add_apply, tailOpFun_apply]
        have hi1 := tail_integrableOn_bcf hlam T ψ₁ t.2
        have hi2 := tail_integrableOn_bcf hlam T ψ₂ t.2
        have hsum : (fun s ↦ Real.exp (lam * s) * (ψ₁ ⟨min s T, min_le_right s T⟩ +
            ψ₂ ⟨min s T, min_le_right s T⟩)) =
            (fun s ↦ Real.exp (lam * s) * ψ₁ ⟨min s T, min_le_right s T⟩ +
              Real.exp (lam * s) * ψ₂ ⟨min s T, min_le_right s T⟩) := by
          ext s; ring
        rw [hsum, integral_add hi1 hi2, mul_add]
      map_smul' := fun c ψ ↦ by
        ext t
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, tailOpFun_apply]
        have hmul : (fun s ↦ Real.exp (lam * s) * (c * ψ ⟨min s T, min_le_right s T⟩)) =
            fun s ↦ c * (Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩) := by
          ext s; ring
        rw [hmul, integral_const_mul]
        ring }
    (1 / lam)
    (fun ψ ↦ by
      change ‖tailOpFun hlam T ψ‖ ≤ (1 / lam) * ‖ψ‖
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
        (tail_continuous_ext_bcf hlam T ψ) (by positivity) _)

private lemma tailOp_apply {lam : ℝ} (hlam : 0 < lam) (T : ℝ)
    (ψ : BoundedContinuousFunction (Set.Iic T) ℝ) (t : Set.Iic T) :
    tailOp hlam T ψ t =
      Real.exp (-lam * (t : ℝ)) *
        ∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩ := rfl

private lemma norm_tailOp_le {lam : ℝ} (hlam : 0 < lam) (T : ℝ) :
    ‖tailOp hlam T‖ ≤ 1 / lam :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

private lemma tail_hasDerivAt_bcf {lam : ℝ} (hlam : 0 < lam) (T : ℝ)
    (ψ : BoundedContinuousFunction (Set.Iic T) ℝ) {τ : ℝ} (hτ : τ < T) :
    HasDerivAt (fun t ↦ tailOp hlam T ψ ⟨min t T, min_le_right t T⟩)
      (-lam * tailOp hlam T ψ ⟨τ, hτ.le⟩ + ψ ⟨τ, hτ.le⟩) τ := by
  let f : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * ψ ⟨min s T, min_le_right s T⟩
  let C : ℝ := ∫ s in Set.Iic T, f s
  let G : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * (C + ∫ s in T..t, f s)
  have hfc : Continuous f :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (ψ.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _))
  have hd_int : HasDerivAt (fun t ↦ C + ∫ s in T..t, f s) (f τ) τ := by
    simpa using (hfc.integral_hasStrictDerivAt T τ).hasDerivAt.const_add C
  have hd_exp : HasDerivAt (fun t ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * τ)) τ :=
    ((hasDerivAt_id τ).const_mul (-lam)).exp.congr_deriv (by simp [mul_comm])
  have hd_G : HasDerivAt G
      ((-lam * Real.exp (-lam * τ)) * (C + ∫ s in T..τ, f s) + Real.exp (-lam * τ) * f τ) τ :=
    hd_exp.mul hd_int
  have heq : G =ᶠ[𝓝 τ] fun t ↦ tailOp hlam T ψ ⟨min t T, min_le_right t T⟩ := by
    filter_upwards [Iio_mem_nhds hτ] with t ht
    have htle : t ≤ T := ht.le
    have hsub : (⟨min t T, min_le_right t T⟩ : Set.Iic T) = ⟨t, htle⟩ :=
      Subtype.ext (min_eq_left htle)
    dsimp only [G]
    rw [tailOp_apply, hsub, tail_integral_split_bcf hlam T ψ htle]
  have hd' := hd_G.congr_of_eventuallyEq heq.symm
  refine hd'.congr_deriv ?_
  rw [← tail_integral_split_bcf hlam T ψ hτ.le, tailOp_apply]
  have h1 : Real.exp (-lam * τ) * Real.exp (lam * τ) = 1 := by rw [← Real.exp_add]; simp
  have hmin : (⟨min τ T, min_le_right τ T⟩ : Set.Iic T) = ⟨τ, hτ.le⟩ :=
    Subtype.ext (min_eq_left hτ.le)
  dsimp only [f]
  rw [hmin]
  calc
    (-lam * Real.exp (-lam * τ)) * (∫ s in Set.Iic τ, Real.exp (lam * s) *
          ψ ⟨min s T, min_le_right s T⟩) +
        Real.exp (-lam * τ) * (Real.exp (lam * τ) * ψ ⟨τ, hτ.le⟩)
        = -lam * (Real.exp (-lam * τ) * ∫ s in Set.Iic τ, Real.exp (lam * s) *
            ψ ⟨min s T, min_le_right s T⟩) +
          (Real.exp (-lam * τ) * Real.exp (lam * τ)) * ψ ⟨τ, hτ.le⟩ := by ring
    _ = _ := by rw [h1, one_mul]

/-! ### 2. Uniqueness and Local `C¹` Parametric Manifold via Implicit Function Theorem -/

private lemma eq_zero_on_Iic_of_deriv_mul_nonpos {d d' : ℝ → ℝ} {T : ℝ}
    (hd_cont : ContinuousOn d (Set.Iic T))
    (hd_deriv : ∀ t < T, HasDerivAt d (d' t) t)
    (hd_bot : Tendsto d atBot (𝓝 0))
    (hnonpos : ∀ t < T, d t * d' t ≤ 0) :
    ∀ t ≤ T, d t = 0 := by
  have hsq_cont : ContinuousOn (fun t ↦ d t ^ 2) (Set.Iic T) := hd_cont.pow 2
  have hsq_anti : AntitoneOn (fun t ↦ d t ^ 2) (Set.Iic T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ 2 * (d t * d' t))
      (convex_Iic T) hsq_cont (fun t ht ↦ ?_)
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (hnonpos t (by rwa [interior_Iic] at ht)))
    rw [interior_Iic] at ht
    have h1 := ((hd_deriv t ht).pow 2).congr_deriv (by ring : 2 * d t ^ 1 * d' t = 2 * (d t * d' t))
    exact h1.hasDerivWithinAt
  have hsq_bot : Tendsto (fun t ↦ d t ^ 2) atBot (𝓝 0) := by simpa using hd_bot.pow 2
  intro t ht
  have hle : d t ^ 2 ≤ 0 := ge_of_tendsto hsq_bot
    ((eventually_le_atBot t).mono fun s hs ↦
      hsq_anti (mem_Iic.mpr (hs.trans ht)) (mem_Iic.mpr ht) hs)
  exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))

/-- Two scalar ODE solutions on `[a, b]` agreeing at `t₀ ∈ [a, b]` whose right-hand side is
Lipschitz along the trajectories coincide on `[a, b]`. -/
theorem eqOn_Icc_of_local_lip {F : ℝ → ℝ → ℝ} {a b t₀ K : ℝ}
    (ht₀ : t₀ ∈ Set.Icc a b)
    {y₁ y₂ : ℝ → ℝ}
    (hy₁_cont : ContinuousOn y₁ (Set.Icc a b))
    (hy₂_cont : ContinuousOn y₂ (Set.Icc a b))
    (hy₁_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt y₁ (F τ (y₁ τ)) τ)
    (hy₂_deriv : ∀ τ ∈ Set.Ioo a b, HasDerivAt y₂ (F τ (y₂ τ)) τ)
    (hinit : y₁ t₀ = y₂ t₀)
    (hlip : ∀ τ ∈ Set.Icc a b, |F τ (y₁ τ) - F τ (y₂ τ)| ≤ K * |y₁ τ - y₂ τ|) :
    ∀ τ ∈ Set.Icc a b, y₁ τ = y₂ τ := by
  have hfwd : ∀ (c d : ℝ) (g₁ g₂ : ℝ → ℝ) (F' : ℝ → ℝ → ℝ), c ≤ d →
      ContinuousOn g₁ (Set.Icc c d) → ContinuousOn g₂ (Set.Icc c d) →
      (∀ τ ∈ Set.Ioo c d, HasDerivAt g₁ (F' τ (g₁ τ)) τ) →
      (∀ τ ∈ Set.Ioo c d, HasDerivAt g₂ (F' τ (g₂ τ)) τ) →
      g₁ c = g₂ c →
      (∀ τ ∈ Set.Icc c d, |F' τ (g₁ τ) - F' τ (g₂ τ)| ≤ K * |g₁ τ - g₂ τ|) →
      ∀ τ ∈ Set.Icc c d, g₁ τ = g₂ τ := by
    intro c d g₁ g₂ F' _ hc₁ hc₂ hd₁ hd₂ hgc hlp τ hτ
    have hE_diff : ∀ t ∈ Set.Ioo c d,
        HasDerivAt (fun s ↦ (g₁ s - g₂ s) ^ 2)
          (2 * (g₁ t - g₂ t) * (F' t (g₁ t) - F' t (g₂ t))) t := fun t ht ↦
      (((hd₁ t ht).sub (hd₂ t ht)).fun_pow 2).congr_deriv (by simp only [Pi.sub_apply]; ring)
    have hz := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := 2 * K) (a := c) (b := d)
      ((hc₁.sub hc₂).pow 2) (fun t ht ↦ (hE_diff t ht).differentiableAt)
      (by simp [hgc]) (fun t _ ↦ sq_nonneg _)
      (fun t ht ↦ by
        change deriv (fun s ↦ (g₁ s - g₂ s) ^ 2) t ≤ 2 * K * (g₁ t - g₂ t) ^ 2
        rw [(hE_diff t ht).deriv]
        have htl := hlp t (Ioo_subset_Icc_self ht)
        calc
          2 * (g₁ t - g₂ t) * (F' t (g₁ t) - F' t (g₂ t))
              ≤ |2 * (g₁ t - g₂ t) * (F' t (g₁ t) - F' t (g₂ t))| := le_abs_self _
          _ = 2 * |g₁ t - g₂ t| * |F' t (g₁ t) - F' t (g₂ t)| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ ≤ 2 * |g₁ t - g₂ t| * (K * |g₁ t - g₂ t|) :=
                mul_le_mul_of_nonneg_left htl (by positivity)
          _ = 2 * K * (g₁ t - g₂ t) ^ 2 := by rw [← sq_abs]; ring)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hz hτ))
  intro τ hτ
  rcases le_total t₀ τ with hle | hle
  · refine hfwd t₀ b y₁ y₂ F ht₀.2 (hy₁_cont.mono (Set.Icc_subset_Icc_left ht₀.1))
      (hy₂_cont.mono (Set.Icc_subset_Icc_left ht₀.1))
      (fun s hs ↦ hy₁_deriv s ⟨ht₀.1.trans_lt hs.1, hs.2⟩)
      (fun s hs ↦ hy₂_deriv s ⟨ht₀.1.trans_lt hs.1, hs.2⟩) hinit
      (fun s hs ↦ hlip s ⟨ht₀.1.trans hs.1, hs.2⟩) τ ⟨hle, hτ.2⟩
  · have hrev := hfwd (-t₀) (-a) (fun s ↦ y₁ (-s)) (fun s ↦ y₂ (-s)) (fun s y ↦ -F (-s) y)
      (neg_le_neg ht₀.1)
      (hy₁_cont.comp continuous_neg.continuousOn fun s hs ↦
        ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩)
      (hy₂_cont.comp continuous_neg.continuousOn fun s hs ↦
        ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩)
      (fun s hs ↦ by
        have h := ((hy₁_deriv (-s) ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩).comp s
          (hasDerivAt_neg s))
        exact h.congr_deriv (by ring))
      (fun s hs ↦ by
        have h := ((hy₂_deriv (-s) ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩).comp s
          (hasDerivAt_neg s))
        exact h.congr_deriv (by ring))
      (by simp [hinit])
      (fun s hs ↦ by
        rw [neg_sub_neg, abs_sub_comm]
        exact hlip (-s) ⟨by linarith [hs.2], by linarith [hs.1, ht₀.2]⟩)
      (-τ) ⟨neg_le_neg hle, neg_le_neg hτ.1⟩
    simpa only [neg_neg] using hrev

/-- Local `C¹` parameterization of the asymptotic tail `(-∞, T₁]` of a 1D unstable saddle
manifold via the implicit function theorem on `BoundedContinuousFunction (Set.Iic T₁) ℝ`. -/
theorem contDiffAt_tail_unstable
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ U)
    {g : (ℝ × ℝ) → ℝ → ℝ → ℝ}
    (hg_smooth : ContDiff ℝ 2 (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2))
    {xFlow : ℝ → ℝ} {x₀ : ℝ}
    (hx_cont : Continuous xFlow) (hx_bot : Tendsto xFlow atBot (𝓝 x₀))
    {s₀ : ℝ × ℝ → ℝ} (hs₀_smooth : ContDiffOn ℝ 1 s₀ U)
    (hg_zero : ∀ p ∈ U, g p x₀ (s₀ p) = 0)
    (hg_neg : deriv (g p₀ x₀) (s₀ p₀) < 0)
    {y : (ℝ × ℝ) → ℝ → ℝ}
    (hy_deriv : ∀ p ∈ U, ∀ τ : ℝ, HasDerivAt (y p) (g p (xFlow τ) (y p τ)) τ)
    (hy_bot : ∀ p ∈ U, Tendsto (y p) atBot (𝓝 (s₀ p))) :
    ∃ T₁ : ℝ, T₁ < 0 ∧
      ∃ W : Set (ℝ × ℝ), IsOpen W ∧ p₀ ∈ W ∧ W ⊆ U ∧
        ∃ φ : (ℝ × ℝ) → BoundedContinuousFunction (Set.Iic T₁) ℝ,
          ContDiffOn ℝ 1 φ W ∧
          ∀ p ∈ W, ∀ t : Set.Iic T₁, y p (t : ℝ) = s₀ p + φ p t := by
  let G_all : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun q ↦ g q.1 q.2.1 q.2.2
  let DF := fderiv ℝ G_all
  have hDF_cont : Continuous DF := hg_smooth.continuous_fderiv (by decide)
  let dg_p : (ℝ × ℝ) → ℝ → ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p x y ↦
    (DF (p, (x, y))).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))
  let dg_y : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun p x y ↦
    DF (p, (x, y)) ((0, 0), ((0 : ℝ), (1 : ℝ)))
  have hdg_p_cont : Continuous (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ dg_p q.1 q.2.1 q.2.2) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) ((ℝ × ℝ) × ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ))).continuous.comp hDF_cont
  have hdg_y_cont : Continuous (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ dg_y q.1 q.2.1 q.2.2) :=
    hDF_cont.clm_apply continuous_const
  have hdg_y_eq : ∀ q : ℝ × ℝ, ∀ x y : ℝ, dg_y q x y = deriv (g q x) y := fun q x y ↦ by
    have hline : HasDerivAt (fun y' : ℝ ↦ (q, (x, y'))) ((0, 0), ((0 : ℝ), (1 : ℝ))) y :=
      (hasDerivAt_const y q).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have hcomp := (hg_smooth.differentiable (by decide) (q, (x, y))).hasFDerivAt.comp_hasDerivAt
      y hline
    exact hcomp.deriv.symm
  have hs₀_cd : DifferentiableOn ℝ s₀ U ∧ ContDiffOn ℝ 0 (fderiv ℝ s₀) U := by
    have h := (contDiffOn_succ_iff_fderiv_of_isOpen hU).mp
      (show ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) s₀ U from hs₀_smooth)
    exact ⟨h.1, h.2.2⟩
  have hs₀_cont : ContinuousAt s₀ p₀ :=
    (hs₀_cd.1.continuousOn).continuousAt (hU.mem_nhds hp₀)
  have hds₀_cont : ContinuousOn (fderiv ℝ s₀) U := contDiffOn_zero.mp hs₀_cd.2
  set lam : ℝ := -deriv (g p₀ x₀) (s₀ p₀)
  have hlam : 0 < lam := neg_pos.mpr hg_neg
  let h : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun p x w ↦ g p x (s₀ p + w) + lam * w
  let dh_p : (ℝ × ℝ) → ℝ → ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun p x w ↦
    dg_p p x (s₀ p + w) + dg_y p x (s₀ p + w) • fderiv ℝ s₀ p
  let dh_w : (ℝ × ℝ) → ℝ → ℝ → ℝ := fun p x w ↦ dg_y p x (s₀ p + w) + lam
  have hh_deriv_pw : ∀ p ∈ U, ∀ x w : ℝ,
      HasFDerivAt (fun qv : (ℝ × ℝ) × ℝ ↦ h qv.1 x qv.2)
        ((dh_p p x w).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
          (dh_w p x w) • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (p, w) := by
    intro p hp x w
    have hs_f : HasFDerivAt (fun qv : (ℝ × ℝ) × ℝ ↦ s₀ qv.1)
        ((fderiv ℝ s₀ p).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) (p, w) :=
      ((hs₀_cd.1 p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt.comp (p, w)
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
    have hw_f : HasFDerivAt (fun qv : (ℝ × ℝ) × ℝ ↦ qv.2)
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (p, w) :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt
    have hmap : HasFDerivAt (fun qv : (ℝ × ℝ) × ℝ ↦ (qv.1, (x, s₀ qv.1 + qv.2)))
        ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod
          ((0 : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ).prod
            ((fderiv ℝ s₀ p).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
              ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ))) (p, w) :=
      HasFDerivAt.prodMk (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).hasFDerivAt
        (HasFDerivAt.prodMk (hasFDerivAt_const x (p, w)) (hs_f.add hw_f))
    have hg_f := (hg_smooth.differentiable (by decide) (p, (x, s₀ p + w))).hasFDerivAt.comp
      (p, w) hmap
    have hlam_f : HasFDerivAt (fun qv : (ℝ × ℝ) × ℝ ↦ lam * qv.2)
        (lam • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ) (p, w) :=
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).hasFDerivAt.const_smul lam
    refine (hg_f.add hlam_f).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ⟨dp, dw⟩ ↦ ?_
    change DF (p, (x, s₀ p + w)) (dp, (0, fderiv ℝ s₀ p dp + dw)) + lam • dw =
      (DF (p, (x, s₀ p + w)) (dp, (0, 0)) +
        DF (p, (x, s₀ p + w)) ((0, 0), ((0 : ℝ), (1 : ℝ))) • fderiv ℝ s₀ p dp) +
      (DF (p, (x, s₀ p + w)) ((0, 0), ((0 : ℝ), (1 : ℝ))) + lam) • dw
    have hlin : (DF (p, (x, s₀ p + w))) (dp, (0, fderiv ℝ s₀ p dp + dw)) =
        (DF (p, (x, s₀ p + w))) (dp, (0, 0)) +
        (fderiv ℝ s₀ p dp + dw) • (DF (p, (x, s₀ p + w))) ((0, 0), ((0 : ℝ), (1 : ℝ))) := by
      have hdecomp : (dp, ((0 : ℝ), fderiv ℝ s₀ p dp + dw)) =
          (dp, (0, 0)) + (fderiv ℝ s₀ p dp + dw) • ((0, 0), ((0 : ℝ), (1 : ℝ))) := by
        ext <;> simp
      rw [hdecomp, map_add, map_smul]
    rw [hlin]
    simp only [smul_eq_mul]
    ring
  obtain ⟨r_u, hr_u, hball_U⟩ := Metric.isOpen_iff.mp hU p₀ hp₀
  have hdh_w_contAt : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ dh_w q.1 q.2.1 q.2.2)
      (p₀, (x₀, 0)) := by
    have hs_comp : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ s₀ q.1) (p₀, (x₀, 0)) :=
      hs₀_cont.comp continuousAt_fst
    have hw_comp : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ s₀ q.1 + q.2.2) (p₀, (x₀, 0)) :=
      hs_comp.add (continuous_snd.comp continuous_snd).continuousAt
    have harg : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ (q.1, (q.2.1, s₀ q.1 + q.2.2)))
        (p₀, (x₀, 0)) :=
      continuousAt_fst.prodMk ((continuous_fst.comp continuous_snd).continuousAt.prodMk hw_comp)
    exact (hdg_y_cont.continuousAt.comp harg).add continuousAt_const
  have hdh_w_zero : dh_w p₀ x₀ 0 = 0 := by
    dsimp only [dh_w]
    rw [add_zero, hdg_y_eq]
    dsimp [lam]; ring
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.continuousAt_iff.mp hdh_w_contAt (lam / 3) (by positivity)
  set δ₀ : ℝ := ρ₁ / 2
  have hδ₀ : 0 < δ₀ := half_pos hρ₁
  have hh0_contAt : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ h q.1 q.2 0) (p₀, x₀) := by
    have harg : ContinuousAt (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, (q.2, s₀ q.1 + 0))) (p₀, x₀) :=
      continuousAt_fst.prodMk (continuousAt_snd.prodMk
        ((hs₀_cont.comp continuousAt_fst).add continuousAt_const))
    exact ((hg_smooth.continuous.continuousAt.comp harg).add continuousAt_const)
  have hh0_zero : h p₀ x₀ 0 = 0 := by
    dsimp only [h]; rw [add_zero, mul_zero, add_zero]; exact hg_zero p₀ hp₀
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.continuousAt_iff.mp hh0_contAt ((lam / 3) * δ₀)
    (by positivity)
  set r_p : ℝ := min (r_u / 4) (min (ρ₁ / 2) (ρ₂ / 2))
  set η : ℝ := min (ρ₁ / 2) (ρ₂ / 2)
  have hr_p : 0 < r_p := by positivity
  have hη : 0 < η := by positivity
  have hclosed_U : Metric.closedBall p₀ r_p ⊆ U := by
    intro p hp
    exact hball_U ((Metric.mem_closedBall.mp hp).trans_lt (by
      dsimp only [r_p]; linarith [min_le_left (r_u / 4) (min (ρ₁ / 2) (ρ₂ / 2)), hr_u]))
  have hdh_w_bd : ∀ p ∈ Metric.closedBall p₀ r_p, ∀ x ∈ Set.Icc (x₀ - η) (x₀ + η),
      ∀ w ∈ Set.Icc (-δ₀) δ₀, |dh_w p x w| ≤ lam / 3 := by
    intro p hp x hx w hw
    have hp_d : dist p p₀ < ρ₁ := (Metric.mem_closedBall.mp hp).trans_lt (by
      dsimp only [r_p]; linarith [min_le_right (r_u / 4) (min (ρ₁ / 2) (ρ₂ / 2)),
        min_le_left (ρ₁ / 2) (ρ₂ / 2), hρ₁])
    have hx_d : dist x x₀ < ρ₁ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, min_le_left (ρ₁ / 2) (ρ₂ / 2), hρ₁]
    have hw_d : dist w 0 < ρ₁ := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      dsimp only [δ₀] at hw
      constructor <;> linarith [hw.1, hw.2, hρ₁]
    have h12 : dist (x, w) (x₀, (0 : ℝ)) < ρ₁ := by
      rw [Prod.dist_eq]
      exact max_lt hx_d hw_d
    have hlt := hball₁ (show dist (p, (x, w)) (p₀, (x₀, 0)) < ρ₁ by
      rw [Prod.dist_eq]; exact max_lt hp_d h12)
    rw [hdh_w_zero, Real.dist_eq, sub_zero] at hlt
    exact hlt.le
  have hh0_bd : ∀ p ∈ Metric.closedBall p₀ r_p, ∀ x ∈ Set.Icc (x₀ - η) (x₀ + η),
      |h p x 0| ≤ (lam / 3) * δ₀ := by
    intro p hp x hx
    have hp_d : dist p p₀ < ρ₂ := (Metric.mem_closedBall.mp hp).trans_lt (by
      dsimp only [r_p]; linarith [min_le_right (r_u / 4) (min (ρ₁ / 2) (ρ₂ / 2)),
        min_le_right (ρ₁ / 2) (ρ₂ / 2), hρ₂])
    have hx_d : dist x x₀ < ρ₂ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, min_le_right (ρ₁ / 2) (ρ₂ / 2), hρ₂]
    have hlt := hball₂ (show dist (p, x) (p₀, x₀) < ρ₂ by
      rw [Prod.dist_eq]; exact max_lt hp_d hx_d)
    rw [hh0_zero, Real.dist_eq, sub_zero] at hlt
    exact hlt.le
  have hh_lip_w : ∀ p ∈ Metric.closedBall p₀ r_p, ∀ x ∈ Set.Icc (x₀ - η) (x₀ + η),
      ∀ w₁ ∈ Set.Icc (-δ₀) δ₀, ∀ w₂ ∈ Set.Icc (-δ₀) δ₀,
      |h p x w₁ - h p x w₂| ≤ (lam / 3) * |w₁ - w₂| := by
    intro p hp x hx w₁ hw₁ w₂ hw₂
    have hpU : p ∈ U := hclosed_U hp
    have hd_w : ∀ v ∈ Set.Icc (-δ₀) δ₀, HasDerivAt (h p x) (dh_w p x v) v := fun v _ ↦ by
      have hc := ((hh_deriv_pw p hpU x v).comp v
        ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v))).hasDerivAt
      refine hc.congr_deriv ?_
      simp [ContinuousLinearMap.comp_apply]
    have hdiff_w : ∀ v ∈ Set.Icc (-δ₀) δ₀, DifferentiableAt ℝ (h p x) v := fun v hv ↦
      (hd_w v hv).differentiableAt
    have hnorm_w : ∀ v ∈ Set.Icc (-δ₀) δ₀, ‖deriv (h p x) v‖ ≤ lam / 3 := fun v hv ↦ by
      rw [(hd_w v hv).deriv, Real.norm_eq_abs]
      exact hdh_w_bd p hp x hx v hv
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-δ₀) δ₀).norm_image_sub_le_of_norm_deriv_le hdiff_w hnorm_w hw₂ hw₁
  have hh_bd : ∀ p ∈ Metric.closedBall p₀ r_p, ∀ x ∈ Set.Icc (x₀ - η) (x₀ + η),
      ∀ w ∈ Set.Icc (-δ₀) δ₀, |h p x w| ≤ (2 * lam / 3) * δ₀ := by
    intro p hp x hx w hw
    have hmvt := hh_lip_w p hp x hx w hw 0 ⟨by linarith [hδ₀], hδ₀.le⟩
    rw [sub_zero] at hmvt
    have hw_abs : |w| ≤ δ₀ := abs_le.mpr hw
    calc
      |h p x w| = |(h p x w - h p x 0) + h p x 0| := by ring_nf
      _ ≤ |h p x w - h p x 0| + |h p x 0| := abs_add_le _ _
      _ ≤ (lam / 3) * |w| + (lam / 3) * δ₀ := add_le_add hmvt (hh0_bd p hp x hx)
      _ ≤ (lam / 3) * δ₀ + (lam / 3) * δ₀ := by gcongr
      _ = (2 * lam / 3) * δ₀ := by ring
  obtain ⟨Tx, hTx⟩ := eventually_atBot.mp (hx_bot.eventually (Metric.closedBall_mem_nhds x₀ hη))
  obtain ⟨Ty, hTy⟩ := eventually_atBot.mp
    ((hy_bot p₀ hp₀).eventually (Metric.closedBall_mem_nhds (s₀ p₀) (half_pos hδ₀)))
  let T : ℝ := min (-1) (min Tx Ty)
  have hT_neg : T < 0 := (min_le_left _ _).trans_lt (by norm_num)
  have hx_Icc : ∀ t ≤ T, xFlow t ∈ Set.Icc (x₀ - η) (x₀ + η) := fun t ht ↦ by
    have hd := hTx t (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq, abs_le] at hd
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  let E := BoundedContinuousFunction (Set.Iic T) ℝ
  let s : Set ((ℝ × ℝ) × E) := Metric.ball p₀ r_p ×ˢ Metric.ball (0 : E) δ₀
  have hs_open : IsOpen s := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hK_comp : IsCompact
      (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) :=
    (isCompact_closedBall p₀ r_p).prod (isCompact_Icc.prod isCompact_Icc)
  have hK_ne :
      (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)).Nonempty :=
    ⟨(p₀, (x₀, 0)), Metric.mem_closedBall_self hr_p.le, ⟨by linarith, by linarith⟩,
      ⟨by linarith, hδ₀.le⟩⟩
  have hdh_p_contOn : ContinuousOn
      (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ dh_p q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) := by
    have hs_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ s₀ q.1)
        (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) :=
      (hs₀_cd.1.continuousOn.mono hclosed_U).comp continuousOn_fst fun q hq ↦ hq.1
    have hw_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ s₀ q.1 + q.2.2)
        (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) :=
      hs_c.add (continuous_snd.comp continuous_snd).continuousOn
    have harg : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ (q.1, (q.2.1, s₀ q.1 + q.2.2)))
        (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) :=
      continuousOn_fst.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk hw_c)
    have hp1 := hdg_p_cont.continuousOn.comp harg fun _ _ ↦ Set.mem_univ _
    have hy1 := hdg_y_cont.continuousOn.comp harg fun _ _ ↦ Set.mem_univ _
    have hds1 : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ fderiv ℝ s₀ q.1)
        (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) :=
      (hds₀_cont.mono hclosed_U).comp continuousOn_fst fun q hq ↦ hq.1
    exact hp1.add (hy1.smul hds1)
  have hdh_w_contOn : ContinuousOn
      (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ dh_w q.1 q.2.1 q.2.2)
      (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) := by
    have hs_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ s₀ q.1)
        (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) :=
      (hs₀_cd.1.continuousOn.mono hclosed_U).comp continuousOn_fst fun q hq ↦ hq.1
    have hw_c : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ s₀ q.1 + q.2.2)
        (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) :=
      hs_c.add (continuous_snd.comp continuous_snd).continuousOn
    have harg : ContinuousOn (fun q : (ℝ × ℝ) × ℝ × ℝ ↦ (q.1, (q.2.1, s₀ q.1 + q.2.2)))
        (Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀)) :=
      continuousOn_fst.prodMk ((continuous_fst.comp continuous_snd).continuousOn.prodMk hw_c)
    exact (hdg_y_cont.continuousOn.comp harg fun _ _ ↦ Set.mem_univ _).add continuousOn_const
  obtain ⟨q_max, _, hq_max⟩ := hK_comp.exists_isMaxOn hK_ne hdh_p_contOn.norm
  set M_p : ℝ := ‖dh_p q_max.1 q_max.2.1 q_max.2.2‖
  have hM_p_bd : ∀ q ∈ Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀),
      ‖dh_p q.1 q.2.1 q.2.2‖ ≤ M_p := fun q hq ↦ hq_max hq
  classical
  let nem : (ℝ × ℝ) × E → E := fun q ↦
    if hq : q ∈ s then
      BoundedContinuousFunction.ofNormedAddCommGroup
        (fun t : Set.Iic T ↦ h q.1 (xFlow (t : ℝ)) (q.2 t))
        (by
          have hp_c : Continuous (fun _ : Set.Iic T ↦ q.1) := continuous_const
          have hs_c : Continuous (fun _ : Set.Iic T ↦ s₀ q.1) := continuous_const
          have hx_c : Continuous (fun t : Set.Iic T ↦ xFlow (t : ℝ)) :=
            hx_cont.comp continuous_subtype_val
          have hu_c : Continuous (fun t : Set.Iic T ↦ q.2 t) := q.2.continuous
          have harg := hp_c.prodMk (hx_c.prodMk (hs_c.add hu_c))
          exact (hg_smooth.continuous.comp harg).add (continuous_const.mul hu_c))
        ((2 * lam / 3) * δ₀)
        (fun t ↦ by
          rw [Real.norm_eq_abs]
          have hq_p : q.1 ∈ Metric.closedBall p₀ r_p := Metric.ball_subset_closedBall hq.1
          have hq_u : q.2 t ∈ Set.Icc (-δ₀) δ₀ := by
            have hu := (q.2.norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hq.2).le
            rw [Real.norm_eq_abs, abs_le] at hu
            exact hu
          exact hh_bd q.1 hq_p (xFlow (t : ℝ)) (hx_Icc (t : ℝ) t.2) (q.2 t) hq_u)
    else 0
  have hnem_apply : ∀ {q : (ℝ × ℝ) × E}, q ∈ s → ∀ t : Set.Iic T,
      nem q t = h q.1 (xFlow (t : ℝ)) (q.2 t) := by
    intro q hq t
    dsimp only [nem]
    simp only [hq, ↓reduceDIte]
    rfl
  have hDnem_cont_pt : ∀ q ∈ s, ∀ dq : (ℝ × ℝ) × E,
      Continuous (fun t : Set.Iic T ↦
        dh_p q.1 (xFlow (t : ℝ)) (q.2 t) dq.1 +
          dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * dq.2 t) := by
    intro q hq dq
    have h1 : Continuous (fun t : Set.Iic T ↦ (q.1, (xFlow (t : ℝ), q.2 t))) :=
      continuous_const.prodMk ((hx_cont.comp continuous_subtype_val).prodMk q.2.continuous)
    have hsub : ∀ t : Set.Iic T, (q.1, (xFlow (t : ℝ), q.2 t)) ∈
        Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀) := by
      intro t
      have hu := (q.2.norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hq.2).le
      rw [Real.norm_eq_abs, abs_le] at hu
      exact ⟨Metric.ball_subset_closedBall hq.1, hx_Icc (t : ℝ) t.2, hu⟩
    have hp1 := hdh_p_contOn.comp_continuous h1 hsub
    have hw1 := hdh_w_contOn.comp_continuous h1 hsub
    exact (hp1.clm_apply continuous_const).add (hw1.mul dq.2.continuous)
  have hDnem_bd_pt : ∀ q ∈ s, ∀ (dq : (ℝ × ℝ) × E) (t : Set.Iic T),
      ‖dh_p q.1 (xFlow (t : ℝ)) (q.2 t) dq.1 +
          dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * dq.2 t‖ ≤
        (M_p + lam / 3) * ‖dq‖ := by
    intro q hq dq t
    have hu := (q.2.norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hq.2).le
    rw [Real.norm_eq_abs, abs_le] at hu
    have hmem : (q.1, (xFlow (t : ℝ), q.2 t)) ∈
        Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀) :=
      ⟨Metric.ball_subset_closedBall hq.1, hx_Icc (t : ℝ) t.2, hu⟩
    have hp_le := hM_p_bd _ hmem
    have hw_le := hdh_w_bd q.1 hmem.1 (xFlow (t : ℝ)) hmem.2.1 (q.2 t) hmem.2.2
    have h1 : ‖dh_p q.1 (xFlow (t : ℝ)) (q.2 t) dq.1‖ ≤ M_p * ‖dq.1‖ :=
      ((dh_p q.1 (xFlow (t : ℝ)) (q.2 t)).le_opNorm dq.1).trans
        (mul_le_mul_of_nonneg_right hp_le (norm_nonneg _))
    have h2 : ‖dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * dq.2 t‖ ≤ (lam / 3) * ‖dq.2‖ := by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hw_le
        (by simpa only [Real.norm_eq_abs] using dq.2.norm_coe_le_norm t)
        (abs_nonneg _) (by positivity)
    have hdq1 : ‖dq.1‖ ≤ ‖dq‖ := le_max_left _ _
    have hdq2 : ‖dq.2‖ ≤ ‖dq‖ := le_max_right _ _
    calc
      ‖dh_p q.1 (xFlow (t : ℝ)) (q.2 t) dq.1 +
          dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * dq.2 t‖
          ≤ ‖dh_p q.1 (xFlow (t : ℝ)) (q.2 t) dq.1‖ +
            ‖dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * dq.2 t‖ := norm_add_le _ _
      _ ≤ M_p * ‖dq.1‖ + (lam / 3) * ‖dq.2‖ := add_le_add h1 h2
      _ ≤ M_p * ‖dq‖ + (lam / 3) * ‖dq‖ :=
            add_le_add (mul_le_mul_of_nonneg_left hdq1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hdq2 (by positivity))
      _ = (M_p + lam / 3) * ‖dq‖ := by ring
  let DnemLin : (ℝ × ℝ) × E → ((ℝ × ℝ) × E →ₗ[ℝ] E) := fun q ↦
    if hq : q ∈ s then
      { toFun := fun dq ↦
          BoundedContinuousFunction.ofNormedAddCommGroup
            (fun t : Set.Iic T ↦
              dh_p q.1 (xFlow (t : ℝ)) (q.2 t) dq.1 +
                dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * dq.2 t)
            (hDnem_cont_pt q hq dq) ((M_p + lam / 3) * ‖dq‖) (hDnem_bd_pt q hq dq)
        map_add' := fun a b ↦ by ext t; simp [map_add, mul_add]; ring
        map_smul' := fun c a ↦ by ext t; simp [map_smul, smul_eq_mul]; ring }
    else 0
  let Dnem : (ℝ × ℝ) × E → ((ℝ × ℝ) × E →L[ℝ] E) := fun q ↦
    if hq : q ∈ s then
      (DnemLin q).mkContinuous (M_p + lam / 3) fun dq ↦ by
        dsimp only [DnemLin]
        simp only [hq, ↓reduceDIte]
        exact (BoundedContinuousFunction.norm_le
          (mul_nonneg (add_nonneg (norm_nonneg _) (by positivity)) (norm_nonneg _))).mpr
          fun t ↦ hDnem_bd_pt q hq dq t
    else 0
  have hDnem_apply : ∀ {q : (ℝ × ℝ) × E}, q ∈ s → ∀ (dq : (ℝ × ℝ) × E) (t : Set.Iic T),
      Dnem q dq t = dh_p q.1 (xFlow (t : ℝ)) (q.2 t) dq.1 +
        dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * dq.2 t := by
    intro q hq dq t
    dsimp only [Dnem, LinearMap.mkContinuous_apply, DnemLin]
    simp only [hq, ↓reduceDIte]
    rfl
  have hunif_p := hK_comp.uniformContinuousOn_of_continuous hdh_p_contOn
  have hunif_w := hK_comp.uniformContinuousOn_of_continuous hdh_w_contOn
  have hnem_deriv : ∀ q ∈ s, HasFDerivAt nem (Dnem q) q := by
    intro q hq
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.uniformContinuousOn_iff.mp hunif_p (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.uniformContinuousOn_iff.mp hunif_w (ε / 2) (half_pos hε)
    obtain ⟨ρ_q, hρ_q, hball_q⟩ := Metric.isOpen_iff.mp hs_open q hq
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds q (lt_min hρ_q (lt_min hδ₁ hδ₂)))
      fun q' hq' ↦ ?_
    have hq'_mem : q' ∈ s := hball_q ((Metric.mem_ball.mp hq').trans_le (min_le_left _ _))
    have hq'_d₁ : dist q' q < δ₁ :=
      (Metric.mem_ball.mp hq').trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hq'_d₂ : dist q' q < δ₂ :=
      (Metric.mem_ball.mp hq').trans_le ((min_le_right _ _).trans (min_le_right _ _))
    refine (BoundedContinuousFunction.norm_le (mul_nonneg hε.le (norm_nonneg _))).mpr fun t ↦ ?_
    rw [FunLike.coe_sub, FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply, hnem_apply hq'_mem t,
      hnem_apply hq t, hDnem_apply hq (q' - q) t, Real.norm_eq_abs]
    simp only [Prod.fst_sub, Prod.snd_sub, FunLike.coe_sub, Pi.sub_apply]
    let segP : ℝ → ℝ × ℝ := fun θ ↦ (1 - θ) • q.1 + θ • q'.1
    let segU : ℝ → ℝ := fun θ ↦ (1 - θ) * q.2 t + θ * q'.2 t
    have hseg_mem : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        (segP θ, (xFlow (t : ℝ), segU θ)) ∈
          Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀) := by
      intro θ hθ
      have hp_m : segP θ ∈ Metric.ball p₀ r_p :=
        (convex_ball p₀ r_p) hq.1 hq'_mem.1 (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
      have hu_m : |segU θ| ≤ δ₀ := by
        have h1 : |q.2 t| ≤ δ₀ := ((q.2.norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hq.2).le)
        have h2 : |q'.2 t| ≤ δ₀ :=
          ((q'.2.norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hq'_mem.2).le)
        calc
          |(1 - θ) * q.2 t + θ * q'.2 t| ≤ |(1 - θ) * q.2 t| + |θ * q'.2 t| := abs_add_le _ _
          _ = (1 - θ) * |q.2 t| + θ * |q'.2 t| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ.2), abs_of_nonneg hθ.1]
          _ ≤ (1 - θ) * δ₀ + θ * δ₀ :=
                add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hθ.2))
                  (mul_le_mul_of_nonneg_left h2 hθ.1)
          _ = δ₀ := by ring
      exact ⟨Metric.ball_subset_closedBall hp_m, hx_Icc (t : ℝ) t.2, abs_le.mp hu_m⟩
    have hseg_ftc :
        h q'.1 (xFlow (t : ℝ)) (q'.2 t) - h q.1 (xFlow (t : ℝ)) (q.2 t) =
          ∫ θ in (0 : ℝ)..1,
            (dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) (q'.1 - q.1) +
              dh_w (segP θ) (xFlow (t : ℝ)) (segU θ) * (q'.2 t - q.2 t)) := by
      have hderiv_seg : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
          HasDerivAt (fun τ ↦ h (segP τ) (xFlow (t : ℝ)) (segU τ))
            (dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) (q'.1 - q.1) +
              dh_w (segP θ) (xFlow (t : ℝ)) (segU θ) * (q'.2 t - q.2 t)) θ := by
        intro θ hθ
        have hp_u : segP θ ∈ U := hclosed_U (hseg_mem θ hθ).1
        have hline_p : HasDerivAt segP (q'.1 - q.1) θ := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) • q.1) (((0 : ℝ) - 1) • q.1) θ :=
            ((hasDerivAt_const θ 1).sub (hasDerivAt_id θ)).smul_const q.1
          have h2 : HasDerivAt (fun τ : ℝ ↦ τ • q'.1) ((1 : ℝ) • q'.1) θ :=
            (hasDerivAt_id θ).smul_const q'.1
          refine (h1.add h2).congr_deriv ?_
          simp only [zero_sub, neg_smul, one_smul]
          abel
        have hline_u : HasDerivAt segU (q'.2 t - q.2 t) θ := by
          have h1 : HasDerivAt (fun τ : ℝ ↦ (1 - τ) * q.2 t + τ * q'.2 t)
              (((0 : ℝ) - 1) * q.2 t + 1 * q'.2 t) θ :=
            (((hasDerivAt_const θ 1).sub (hasDerivAt_id θ)).mul_const _).add
              ((hasDerivAt_id θ).mul_const _)
          exact h1.congr_deriv (by ring)
        have hcomp :=
          ((hh_deriv_pw (segP θ) hp_u (xFlow (t : ℝ)) (segU θ)).comp θ
            (hline_p.hasFDerivAt.prodMk hline_u.hasFDerivAt)).hasDerivAt
        refine hcomp.congr_deriv ?_
        simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
      have hcont_int : ContinuousOn
          (fun θ ↦ dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) (q'.1 - q.1) +
            dh_w (segP θ) (xFlow (t : ℝ)) (segU θ) * (q'.2 t - q.2 t))
          (Set.Icc 0 1) := by
        have hmap : ContinuousOn (fun θ ↦ (segP θ, (xFlow (t : ℝ), segU θ))) (Set.Icc 0 1) :=
          ((((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).prodMk
            (continuous_const.prodMk
              (((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const)))).continuousOn
        have hp_c := hdh_p_contOn.comp hmap hseg_mem
        have hw_c := hdh_w_contOn.comp hmap hseg_mem
        exact (hp_c.clm_apply continuousOn_const).add (hw_c.mul continuousOn_const)
      have hit := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ ↦ hderiv_seg θ (uIcc_of_le (zero_le_one' ℝ) ▸ hθ))
        (hcont_int.intervalIntegrable_of_Icc (zero_le_one' ℝ))
      simpa [segP, segU] using hit.symm
    have hconst_int :
        dh_p q.1 (xFlow (t : ℝ)) (q.2 t) (q'.1 - q.1) +
          dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * (q'.2 t - q.2 t) =
          ∫ _ in (0 : ℝ)..1,
            (dh_p q.1 (xFlow (t : ℝ)) (q.2 t) (q'.1 - q.1) +
              dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * (q'.2 t - q.2 t)) := by
      simp
    rw [hseg_ftc, hconst_int]
    have hlin_sub : (∫ θ in (0 : ℝ)..1,
        (dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) (q'.1 - q.1) +
          dh_w (segP θ) (xFlow (t : ℝ)) (segU θ) * (q'.2 t - q.2 t))) -
        (∫ θ in (0 : ℝ)..1,
          (dh_p q.1 (xFlow (t : ℝ)) (q.2 t) (q'.1 - q.1) +
            dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * (q'.2 t - q.2 t))) =
        ∫ θ in (0 : ℝ)..1,
          ((dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t))
              (q'.1 - q.1) +
            (dh_w (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)) *
              (q'.2 t - q.2 t)) := by
      rw [← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        change (_ + _) - (_ + _) =
          (dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) (q'.1 - q.1) -
            dh_p q.1 (xFlow (t : ℝ)) (q.2 t) (q'.1 - q.1)) + _
        ring
      · have hmap : ContinuousOn (fun θ ↦ (segP θ, (xFlow (t : ℝ), segU θ))) (Set.Icc 0 1) :=
          ((((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const)).prodMk
            (continuous_const.prodMk
              (((continuous_const.sub continuous_id).mul continuous_const).add
                (continuous_id.mul continuous_const)))).continuousOn
        exact ((hdh_p_contOn.comp hmap hseg_mem).clm_apply continuousOn_const |>.add
          ((hdh_w_contOn.comp hmap hseg_mem).mul continuousOn_const)).intervalIntegrable_of_Icc
          (zero_le_one' ℝ)
      · exact intervalIntegrable_const
    rw [hlin_sub, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖q' - q‖)
      fun θ hθ ↦ ?_).trans (by simp)
    rw [uIoc_of_le (zero_le_one' ℝ)] at hθ
    have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hθ
    have hq_mem_K : (q.1, (xFlow (t : ℝ), q.2 t)) ∈
        Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀) := by
      have hu := (q.2.norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hq.2).le
      rw [Real.norm_eq_abs, abs_le] at hu
      exact ⟨Metric.ball_subset_closedBall hq.1, hx_Icc (t : ℝ) t.2, hu⟩
    have hdist_K : dist (segP θ, (xFlow (t : ℝ), segU θ)) (q.1, (xFlow (t : ℝ), q.2 t)) ≤
        dist q' q := by
      have hp_d : dist (segP θ) q.1 ≤ dist q'.1 q.1 := by
        rw [dist_eq_norm, dist_eq_norm]
        have heq : segP θ - q.1 = θ • (q'.1 - q.1) := by
          dsimp only [segP]; rw [sub_smul, one_smul]; ext <;> simp <;> ring
        rw [heq, norm_smul, Real.norm_of_nonneg hθ_icc.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ_icc.2
      have hu_d : dist (segU θ) (q.2 t) ≤ dist q'.2 q.2 := by
        rw [Real.dist_eq]
        have heq : segU θ - q.2 t = θ * (q'.2 t - q.2 t) := by dsimp only [segU]; ring
        rw [heq, abs_mul, abs_of_nonneg hθ_icc.1]
        refine (mul_le_of_le_one_left (abs_nonneg _) hθ_icc.2).trans ?_
        simpa only [Real.norm_eq_abs, dist_eq_norm, FunLike.coe_sub, Pi.sub_apply] using
          (q'.2 - q.2).norm_coe_le_norm t
      have h1 : dist (segP θ) q.1 ≤ dist q' q :=
        hp_d.trans (by rw [Prod.dist_eq]; exact le_max_left _ _)
      have h2 : dist (xFlow (t : ℝ), segU θ) (xFlow (t : ℝ), q.2 t) ≤ dist q' q := by
        rw [Prod.dist_eq, dist_self]
        exact max_le dist_nonneg (hu_d.trans (by rw [Prod.dist_eq]; exact le_max_right _ _))
      rw [Prod.dist_eq]
      exact max_le h1 h2
    have hp_lt : ‖dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t)‖ <
        ε / 2 := by
      simpa only [dist_eq_norm] using hd₁ _ (hseg_mem θ hθ_icc) _ hq_mem_K (hdist_K.trans_lt hq'_d₁)
    have hw_lt : |dh_w (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)| <
        ε / 2 := by
      simpa only [Real.dist_eq] using hd₂ _ (hseg_mem θ hθ_icc) _ hq_mem_K (hdist_K.trans_lt hq'_d₂)
    have hdp_n : ‖q'.1 - q.1‖ ≤ ‖q' - q‖ := norm_fst_le (q' - q)
    have hdu_n : |q'.2 t - q.2 t| ≤ ‖q' - q‖ := by
      simpa only [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply] using
        ((q'.2 - q.2).norm_coe_le_norm t).trans (norm_snd_le (q' - q))
    calc
      ‖(dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t)) (q'.1 - q.1) +
          (dh_w (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)) *
            (q'.2 t - q.2 t)‖
          ≤ ‖(dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t))
              (q'.1 - q.1)‖ +
            ‖(dh_w (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)) *
              (q'.2 t - q.2 t)‖ := norm_add_le _ _
      _ ≤ ‖dh_p (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t)‖ *
            ‖q'.1 - q.1‖ +
          |dh_w (segP θ) (xFlow (t : ℝ)) (segU θ) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)| *
            |q'.2 t - q.2 t| := by
            refine add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_
            rw [Real.norm_eq_abs, abs_mul]
      _ ≤ (ε / 2) * ‖q' - q‖ + (ε / 2) * ‖q' - q‖ := by
            gcongr
      _ = ε * ‖q' - q‖ := by ring
  have hDnem_cont : ContinuousOn Dnem s := by
    rw [Metric.continuousOn_iff]
    intro q hq ε hε
    obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.uniformContinuousOn_iff.mp hunif_p (ε / 4) (by linarith)
    obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.uniformContinuousOn_iff.mp hunif_w (ε / 4) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q' hq' hdist ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt
      (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dq ↦ ?_) (half_lt_self hε)
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ ?_
    rw [show ((Dnem q' - Dnem q) dq) t = Dnem q' dq t - Dnem q dq t from rfl,
      hDnem_apply hq' dq t, hDnem_apply hq dq t, Real.norm_eq_abs]
    have hu_q : q.2 t ∈ Set.Icc (-δ₀) δ₀ := by
      have hu := (q.2.norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hq.2).le
      rw [Real.norm_eq_abs, abs_le] at hu
      exact hu
    have hu_q' : q'.2 t ∈ Set.Icc (-δ₀) δ₀ := by
      have hu := (q'.2.norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hq'.2).le
      rw [Real.norm_eq_abs, abs_le] at hu
      exact hu
    have hq_mem_K : (q.1, (xFlow (t : ℝ), q.2 t)) ∈
        Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀) :=
      ⟨Metric.ball_subset_closedBall hq.1, hx_Icc (t : ℝ) t.2, hu_q⟩
    have hq'_mem_K : (q'.1, (xFlow (t : ℝ), q'.2 t)) ∈
        Metric.closedBall p₀ r_p ×ˢ (Set.Icc (x₀ - η) (x₀ + η) ×ˢ Set.Icc (-δ₀) δ₀) :=
      ⟨Metric.ball_subset_closedBall hq'.1, hx_Icc (t : ℝ) t.2, hu_q'⟩
    have hdist_K :
        dist (q'.1, (xFlow (t : ℝ), q'.2 t)) (q.1, (xFlow (t : ℝ), q.2 t)) ≤ dist q' q := by
      have hu_d : dist (q'.2 t) (q.2 t) ≤ dist q'.2 q.2 := by
        simpa only [Real.dist_eq, dist_eq_norm, FunLike.coe_sub, Pi.sub_apply] using
          (q'.2 - q.2).norm_coe_le_norm t
      have h1 : dist q'.1 q.1 ≤ dist q' q := by rw [Prod.dist_eq]; exact le_max_left _ _
      have h2 : dist (xFlow (t : ℝ), q'.2 t) (xFlow (t : ℝ), q.2 t) ≤ dist q' q := by
        rw [Prod.dist_eq, dist_self]
        exact max_le dist_nonneg (hu_d.trans (by rw [Prod.dist_eq]; exact le_max_right _ _))
      rw [Prod.dist_eq]
      exact max_le h1 h2
    have hp_lt :
        ‖dh_p q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t)‖ < ε / 4 := by
      simpa only [dist_eq_norm] using
        hd₁ _ hq'_mem_K _ hq_mem_K (hdist_K.trans_lt (hdist.trans_le (min_le_left _ _)))
    have hw_lt :
        |dh_w q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)| < ε / 4 := by
      simpa only [Real.dist_eq] using
        hd₂ _ hq'_mem_K _ hq_mem_K (hdist_K.trans_lt (hdist.trans_le (min_le_right _ _)))
    have hdp_n : ‖dq.1‖ ≤ ‖dq‖ := norm_fst_le dq
    have hdu_n : |dq.2 t| ≤ ‖dq‖ := by
      simpa only [Real.norm_eq_abs] using (dq.2.norm_coe_le_norm t).trans (norm_snd_le dq)
    have hdiff_eq :
        (dh_p q'.1 (xFlow (t : ℝ)) (q'.2 t) dq.1 +
            dh_w q'.1 (xFlow (t : ℝ)) (q'.2 t) * dq.2 t) -
          (dh_p q.1 (xFlow (t : ℝ)) (q.2 t) dq.1 +
            dh_w q.1 (xFlow (t : ℝ)) (q.2 t) * dq.2 t) =
          (dh_p q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t)) dq.1 +
            (dh_w q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)) *
              dq.2 t := by
      change (_ + _) - (_ + _) =
        (dh_p q'.1 (xFlow (t : ℝ)) (q'.2 t) dq.1 - dh_p q.1 (xFlow (t : ℝ)) (q.2 t) dq.1) + _
      ring
    rw [hdiff_eq]
    calc
      |(dh_p q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t)) dq.1 +
          (dh_w q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)) * dq.2 t|
          = ‖(dh_p q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t)) dq.1 +
              (dh_w q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)) *
                dq.2 t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖(dh_p q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t)) dq.1‖ +
            ‖(dh_w q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)) *
              dq.2 t‖ := norm_add_le _ _
      _ ≤ ‖dh_p q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_p q.1 (xFlow (t : ℝ)) (q.2 t)‖ * ‖dq.1‖ +
            |dh_w q'.1 (xFlow (t : ℝ)) (q'.2 t) - dh_w q.1 (xFlow (t : ℝ)) (q.2 t)| *
              |dq.2 t| := by
            refine add_le_add (ContinuousLinearMap.le_opNorm _ _) ?_
            rw [Real.norm_eq_abs, abs_mul]
      _ ≤ (ε / 4) * ‖dq‖ + (ε / 4) * ‖dq‖ := by gcongr
      _ = (ε / 2) * ‖dq‖ := by ring
  have hnem_cd : ContDiffOn ℝ 1 nem s := by
    rw [← zero_add (1 : WithTop ℕ∞),
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs_open.uniqueDiffOn]
    refine ⟨fun h0 ↦ absurd h0 (by simp), Dnem, contDiffOn_zero.mpr hDnem_cont, fun q hq ↦ ?_⟩
    exact (hnem_deriv q hq).hasFDerivWithinAt
  let F_map : (ℝ × ℝ) × E → E := fun q ↦ q.2 - tailOp hlam T (nem q)
  have hF_cd : ContDiffOn ℝ 1 F_map s :=
    contDiffOn_snd.sub ((tailOp hlam T).contDiff.contDiffOn.comp hnem_cd fun _ _ ↦ mem_univ _)
  have hy₀_cont : Continuous (fun t : Set.Iic T ↦ y p₀ (t : ℝ) - s₀ p₀) :=
    ((continuous_iff_continuousAt.mpr fun τ ↦ (hy_deriv p₀ hp₀ τ).continuousAt).comp
      continuous_subtype_val).sub continuous_const
  have hy₀_bd : ∀ t : Set.Iic T, ‖y p₀ (t : ℝ) - s₀ p₀‖ ≤ δ₀ / 2 := fun t ↦ by
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact hTy (t : ℝ) (t.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  let w₀ : E := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : Set.Iic T ↦ y p₀ (t : ℝ) - s₀ p₀) hy₀_cont (δ₀ / 2) hy₀_bd
  have hw₀_apply : ∀ t : Set.Iic T, w₀ t = y p₀ (t : ℝ) - s₀ p₀ := fun _ ↦ rfl
  have hw₀_norm : ‖w₀‖ ≤ δ₀ / 2 :=
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hy₀_bd
  have hw₀_ball : w₀ ∈ Metric.ball (0 : E) δ₀ := by
    rw [mem_ball_zero_iff]
    linarith [hw₀_norm, hδ₀]
  have hq₀_mem : (p₀, w₀) ∈ s := ⟨Metric.mem_ball_self hr_p, hw₀_ball⟩
  have hF_zero : F_map (p₀, w₀) = 0 := by
    set u : E := tailOp hlam T (nem (p₀, w₀))
    let d : ℝ → ℝ := fun τ ↦ w₀ ⟨min τ T, min_le_right τ T⟩ - u ⟨min τ T, min_le_right τ T⟩
    have hd_cont : Continuous d :=
      (w₀.continuous.sub u.continuous).comp
        (Continuous.subtype_mk (continuous_id.min continuous_const) _)
    have hd_deriv : ∀ τ < T, HasDerivAt d (-lam * d τ) τ := by
      intro τ hτ
      have hw_ev : (fun t ↦ y p₀ t - s₀ p₀) =ᶠ[𝓝 τ]
          (fun t ↦ w₀ ⟨min t T, min_le_right t T⟩) := by
        filter_upwards [Iio_mem_nhds hτ] with t ht
        have hmin : (⟨min t T, min_le_right t T⟩ : Set.Iic T) = ⟨t, ht.le⟩ :=
          Subtype.ext (min_eq_left ht.le)
        rw [hmin, hw₀_apply]
      have hw_d : HasDerivAt (fun t ↦ w₀ ⟨min t T, min_le_right t T⟩)
          (-lam * w₀ ⟨τ, hτ.le⟩ + nem (p₀, w₀) ⟨τ, hτ.le⟩) τ := by
        have hd0 := ((hy_deriv p₀ hp₀ τ).sub_const (s₀ p₀)).congr_of_eventuallyEq hw_ev.symm
        refine hd0.congr_deriv ?_
        rw [hnem_apply hq₀_mem ⟨τ, hτ.le⟩, hw₀_apply ⟨τ, hτ.le⟩]
        dsimp only [h]
        ring
      have hu_d := tail_hasDerivAt_bcf hlam T (nem (p₀, w₀)) hτ
      refine (hw_d.sub hu_d).congr_deriv ?_
      dsimp only [d]
      have hmin : (⟨min τ T, min_le_right τ T⟩ : Set.Iic T) = ⟨τ, hτ.le⟩ :=
        Subtype.ext (min_eq_left hτ.le)
      rw [hmin]
      ring
    let ψ : ℝ → ℝ := fun τ ↦ Real.exp (lam * τ) * d τ
    have hψ_cont : Continuous ψ :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hd_cont
    have hψ_deriv : ∀ τ < T, HasDerivAt ψ 0 τ := by
      intro τ hτ
      have he : HasDerivAt (fun t ↦ Real.exp (lam * t)) (lam * Real.exp (lam * τ)) τ :=
        ((hasDerivAt_id τ).const_mul lam).exp.congr_deriv (by simp [mul_comm])
      refine (he.mul (hd_deriv τ hτ)).congr_deriv ?_
      ring
    have hψ_anti : AntitoneOn ψ (Set.Iic T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic T) hψ_cont.continuousOn
        (fun τ hτ ↦ (hψ_deriv τ (by rwa [interior_Iic] at hτ)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    have hψ_mono : MonotoneOn ψ (Set.Iic T) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic T) hψ_cont.continuousOn
        (fun τ hτ ↦ (hψ_deriv τ (by rwa [interior_Iic] at hτ)).hasDerivWithinAt) (fun _ _ ↦ le_rfl)
    have hψ_const : ∀ τ ≤ T, ψ τ = ψ T := fun τ hτ ↦
      le_antisymm (hψ_mono hτ (mem_Iic.mpr le_rfl) hτ) (hψ_anti hτ (mem_Iic.mpr le_rfl) hτ)
    have hψ_bot : Tendsto ψ atBot (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hexp_bot : Tendsto (fun τ : ℝ ↦ Real.exp (lam * τ)) atBot (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atBot hlam tendsto_id)
      have hdiv : 0 < ε / (‖w₀ - u‖ + 1) := div_pos hε (by positivity)
      obtain ⟨S, hS⟩ := eventually_atBot.mp
        (hexp_bot.eventually (Metric.ball_mem_nhds 0 hdiv))
      refine eventually_atBot.mpr ⟨min S T, fun τ hτ ↦ ?_⟩
      have hτT : τ ≤ T := hτ.trans (min_le_right _ _)
      have hτS : τ ≤ S := hτ.trans (min_le_left _ _)
      have hexp_lt : Real.exp (lam * τ) < ε / (‖w₀ - u‖ + 1) := by
        have hb := hS τ hτS
        rwa [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at hb
      have hd_bd : |d τ| ≤ ‖w₀ - u‖ := by
        have := (w₀ - u).norm_coe_le_norm ⟨min τ T, min_le_right τ T⟩
        simpa only [Real.norm_eq_abs, FunLike.coe_sub, Pi.sub_apply] using this
      rw [Real.dist_eq, sub_zero]
      calc
        |ψ τ| = Real.exp (lam * τ) * |d τ| := by
          dsimp only [ψ]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ Real.exp (lam * τ) * (‖w₀ - u‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ < (ε / (‖w₀ - u‖ + 1)) * (‖w₀ - u‖ + 1) :=
          mul_lt_mul_of_pos_right hexp_lt (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hψT_zero : ψ T = 0 := tendsto_nhds_unique tendsto_const_nhds
      (hψ_bot.congr' ((eventually_le_atBot T).mono fun τ hτ ↦ hψ_const τ hτ))
    change w₀ - u = 0
    ext t
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_zero, Pi.zero_apply, sub_eq_zero]
    have hψt : ψ (t : ℝ) = 0 := (hψ_const (t : ℝ) t.2).trans hψT_zero
    have hdt : d (t : ℝ) = 0 := (mul_eq_zero.mp hψt).resolve_left (Real.exp_pos _).ne'
    have hsub : (⟨min (t : ℝ) T, min_le_right (t : ℝ) T⟩ : Set.Iic T) = t :=
      Subtype.ext (min_eq_left t.2)
    dsimp only [d] at hdt
    rw [hsub] at hdt
    exact sub_eq_zero.mp hdt
  have hF_deriv₀ : HasFDerivAt F_map
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E - (tailOp hlam T).comp (Dnem (p₀, w₀))) (p₀, w₀) :=
    (ContinuousLinearMap.snd ℝ (ℝ × ℝ) E).hasFDerivAt.sub
      ((tailOp hlam T).hasFDerivAt.comp (p₀, w₀) (hnem_deriv (p₀, w₀) hq₀_mem))
  let L_op : E →L[ℝ] E :=
    (tailOp hlam T).comp ((Dnem (p₀, w₀)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E))
  have hL_norm : ‖L_op‖ ≤ 1 / 3 := by
    have hdn_norm : ‖(Dnem (p₀, w₀)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E)‖ ≤ lam / 3 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dw ↦ ?_
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun t ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        hDnem_apply hq₀_mem ((0 : ℝ × ℝ), dw) t, map_zero, zero_add, Real.norm_eq_abs, abs_mul]
      have hw_mem : w₀ t ∈ Set.Icc (-δ₀) δ₀ := by
        have hu := (w₀.norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hw₀_ball).le
        rw [Real.norm_eq_abs, abs_le] at hu
        exact hu
      exact mul_le_mul (hdh_w_bd p₀ (Metric.mem_closedBall_self hr_p.le)
        (xFlow (t : ℝ)) (hx_Icc (t : ℝ) t.2) (w₀ t) hw_mem)
        (by simpa only [Real.norm_eq_abs] using dw.norm_coe_le_norm t)
        (abs_nonneg _) (by positivity)
    calc
      ‖L_op‖ ≤ ‖tailOp hlam T‖ * ‖(Dnem (p₀, w₀)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E)‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 / lam) * (lam / 3) :=
        mul_le_mul (norm_tailOp_le hlam T) hdn_norm (norm_nonneg _) (by positivity)
      _ = 1 / 3 := by field_simp [hlam.ne']
  have hderiv_inr :
      fderiv ℝ F_map (p₀, w₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) E =
        ContinuousLinearMap.id ℝ E - L_op := by
    rw [hF_deriv₀.fderiv]
    ext dw t
    simp [L_op]
  have hinv : (fderiv ℝ F_map (p₀, w₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) E).IsInvertible := by
    rw [hderiv_inr]
    refine ContinuousLinearMap.isInvertible_of_mul_norm_sub_lt (L := ContinuousLinearMap.id ℝ E)
      (C := 1) Function.surjective_id (fun x ↦ by simp) ?_
    rw [sub_sub_cancel_left, norm_neg, one_mul]
    linarith [hL_norm]
  have hF_at : ContDiffAt ℝ 1 F_map (p₀, w₀) := hF_cd.contDiffAt (hs_open.mem_nhds hq₀_mem)
  obtain ⟨U_imp, hU_imp_open, hp₀_imp, hφ_cd⟩ :=
    hF_cd.exists_isOpen_contDiffOn_implicitFunction hs_open hq₀_mem (by decide) hinv
  let φ : ℝ × ℝ → E :=
    (hF_cd.contDiffAt (hs_open.mem_nhds hq₀_mem)).implicitFunction (by decide) hinv
  have hφ_at : ∀ᶠ p in 𝓝 p₀, F_map (p, φ p) = 0 := by
    filter_upwards [(hF_cd.contDiffAt (hs_open.mem_nhds hq₀_mem)).eventually_apply_implicitFunction
      (by decide) hinv] with p hp
    exact hp.trans hF_zero
  have hφ_self : φ p₀ = w₀ :=
    (hF_cd.contDiffAt (hs_open.mem_nhds hq₀_mem)).implicitFunction_apply_self (by decide) hinv
  have hφ_contAt : ContinuousAt φ p₀ :=
    hφ_cd.continuousOn.continuousAt (hU_imp_open.mem_nhds hp₀_imp)
  have hφ_ball : ∀ᶠ p in 𝓝 p₀, φ p ∈ Metric.ball (0 : E) δ₀ :=
    hφ_contAt.eventually (Metric.isOpen_ball.mem_nhds (hφ_self ▸ hw₀_ball))
  have hall_nhds : ∀ᶠ p in 𝓝 p₀,
      p ∈ U_imp ∧ p ∈ Metric.ball p₀ r_p ∧ φ p ∈ Metric.ball (0 : E) δ₀ ∧ F_map (p, φ p) = 0 := by
    have hU_ev : ∀ᶠ p in 𝓝 p₀, p ∈ U_imp := hU_imp_open.mem_nhds hp₀_imp
    have hr_ev : ∀ᶠ p in 𝓝 p₀, p ∈ Metric.ball p₀ r_p :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_p)
    exact hU_ev.and (hr_ev.and (hφ_ball.and hφ_at))
  obtain ⟨ρ_W, hρ_W, hball_W⟩ := Metric.mem_nhds_iff.mp hall_nhds
  let W : Set (ℝ × ℝ) := Metric.ball p₀ ρ_W
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hp₀_W : p₀ ∈ W := Metric.mem_ball_self hρ_W
  have hW_U : W ⊆ U := fun p hp ↦ hclosed_U (Metric.ball_subset_closedBall (hball_W hp).2.1)
  refine ⟨T, hT_neg, W, hW_open, hp₀_W, hW_U, φ, hφ_cd.mono fun p hp ↦ (hball_W hp).1, ?_⟩
  intro p hp
  have hp_ball : p ∈ Metric.closedBall p₀ r_p := Metric.ball_subset_closedBall (hball_W hp).2.1
  have hpU : p ∈ U := hW_U hp
  have hq_mem : (p, φ p) ∈ s := ⟨(hball_W hp).2.1, (hball_W hp).2.2.1⟩
  have hfix : φ p = tailOp hlam T (nem (p, φ p)) := sub_eq_zero.mp (hball_W hp).2.2.2
  have hφ_le_δ : ∀ t : Set.Iic T, |φ p t| ≤ δ₀ := fun t ↦ by
    have hu := ((φ p).norm_coe_le_norm t).trans (mem_ball_zero_iff.mp hq_mem.2).le
    rwa [Real.norm_eq_abs] at hu
  have hφ_tendsto_raw : ∀ n : ℕ, ∃ S ≤ T,
      ∀ τ ≤ S, |φ p ⟨min τ T, min_le_right τ T⟩| ≤ (1 / 2 : ℝ) ^ n * δ₀ := by
    intro n
    induction n with
    | zero =>
      refine ⟨T, le_rfl, fun τ _ ↦ ?_⟩
      simpa using hφ_le_δ ⟨min τ T, min_le_right τ T⟩
    | succ n ih =>
      obtain ⟨S, hST, hS⟩ := ih
      set r : ℝ := (1 / 2 : ℝ) ^ n * δ₀
      have hr : 0 < r := by positivity
      have hx0_c : ContinuousAt (fun x ↦ h p x 0) x₀ := by
        have harg : ContinuousAt (fun x : ℝ ↦ (p, (x, s₀ p + 0))) x₀ :=
          continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
        exact (hg_smooth.continuous.continuousAt.comp harg).add continuousAt_const
      have hx0_z : h p x₀ 0 = 0 := by
        dsimp only [h]; rw [add_zero, mul_zero, add_zero]; exact hg_zero p hpU
      obtain ⟨S₁, hS₁⟩ := eventually_atBot.mp
        ((hx0_c.tendsto.comp hx_bot).eventually
          (Metric.ball_mem_nhds (h p x₀ 0) (by positivity : 0 < (lam / 12) * r)))
      refine ⟨min S S₁, (min_le_left S S₁).trans hST, fun τ hτ ↦ ?_⟩
      have hτT : τ ≤ T := hτ.trans ((min_le_left S S₁).trans hST)
      have hτS : τ ≤ S := hτ.trans (min_le_left S S₁)
      have hτS₁ : τ ≤ S₁ := hτ.trans (min_le_right S S₁)
      have h_sub_bd :
          ∀ s ≤ τ, |nem (p, φ p) ⟨min s T, min_le_right s T⟩| ≤ (5 * lam / 12) * r := by
        intro s hsτ
        have hsT : s ≤ T := hsτ.trans hτT
        have hsS : s ≤ S := hsτ.trans hτS
        have hsS₁ : s ≤ S₁ := hsτ.trans hτS₁
        have hmin_s : (⟨min s T, min_le_right s T⟩ : Set.Iic T) = ⟨s, hsT⟩ :=
          Subtype.ext (min_eq_left hsT)
        rw [hmin_s, hnem_apply hq_mem ⟨s, hsT⟩]
        have hlip := hh_lip_w p hp_ball (xFlow s) (hx_Icc s hsT)
          ((φ p) ⟨s, hsT⟩) (abs_le.mp (hφ_le_δ ⟨s, hsT⟩))
          0 ⟨by linarith [hδ₀], hδ₀.le⟩
        rw [sub_zero] at hlip
        have hφ_r : |(φ p) ⟨s, hsT⟩| ≤ r := by
          have := hS s hsS
          rwa [hmin_s] at this
        have h1 : |h p (xFlow s) ((φ p) ⟨s, hsT⟩) - h p (xFlow s) 0| ≤ (lam / 3) * r :=
          hlip.trans (mul_le_mul_of_nonneg_left hφ_r (by positivity))
        have h0_lt := hS₁ s hsS₁
        rw [Function.comp_apply, hx0_z, Real.dist_eq, sub_zero] at h0_lt
        calc
          |h p (xFlow s) ((φ p) ⟨s, hsT⟩)|
              = |(h p (xFlow s) ((φ p) ⟨s, hsT⟩) - h p (xFlow s) 0) + h p (xFlow s) 0| := by
                ring_nf
          _ ≤ |h p (xFlow s) ((φ p) ⟨s, hsT⟩) - h p (xFlow s) 0| + |h p (xFlow s) 0| :=
            abs_add_le _ _
          _ ≤ (lam / 3) * r + (lam / 12) * r := add_le_add h1 h0_lt.le
          _ = (5 * lam / 12) * r := by ring
      have hbd := tail_integral_bound_at hlam (nem (p, φ p)) hτT (by positivity) h_sub_bd
      have hmin_τ : (⟨min τ T, min_le_right τ T⟩ : Set.Iic T) = ⟨τ, hτT⟩ :=
        Subtype.ext (min_eq_left hτT)
      have heq_φ : φ p ⟨min τ T, min_le_right τ T⟩ =
          Real.exp (-lam * τ) *
            ∫ s in Set.Iic τ, Real.exp (lam * s) *
              nem (p, φ p) ⟨min s T, min_le_right s T⟩ := by
        conv_lhs => rw [hmin_τ, hfix, tailOp_apply]
      rw [← heq_φ] at hbd
      refine hbd.trans ?_
      have h5 : (5 * lam / 12) * r / lam = (5 / 12 : ℝ) * r := by field_simp [hlam.ne']
      rw [h5, pow_succ']
      dsimp only [r]
      linarith
  let y_cand : ℝ → ℝ := fun τ ↦ s₀ p + φ p ⟨min τ T, min_le_right τ T⟩
  have hy_cand_cont : Continuous y_cand :=
    continuous_const.add ((φ p).continuous.comp
      (Continuous.subtype_mk (continuous_id.min continuous_const) _))
  have hy_cand_bot : Tendsto y_cand atBot (𝓝 (s₀ p)) := by
    have hφ_bot : Tendsto (fun τ ↦ φ p ⟨min τ T, min_le_right τ T⟩) atBot (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hδ₀) (by norm_num : (1 / 2 : ℝ) < 1)
      obtain ⟨S, _, hS⟩ := hφ_tendsto_raw n
      refine eventually_atBot.mpr ⟨S, fun τ hτ ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hlt : (1 / 2 : ℝ) ^ n * δ₀ < ε := by
        calc
          (1 / 2 : ℝ) ^ n * δ₀ < (ε / δ₀) * δ₀ := mul_lt_mul_of_pos_right hn hδ₀
          _ = ε := div_mul_cancel₀ ε hδ₀.ne'
      exact (hS τ hτ).trans_lt hlt
    simpa only [y_cand, add_zero] using tendsto_const_nhds.add hφ_bot
  have hy_cand_deriv : ∀ τ < T, HasDerivAt y_cand (g p (xFlow τ) (y_cand τ)) τ := by
    intro τ hτ
    have hd_tail := tail_hasDerivAt_bcf hlam T (nem (p, φ p)) hτ
    have hd_ev : (fun t ↦ tailOp hlam T (nem (p, φ p)) ⟨min t T, min_le_right t T⟩) =
        fun t ↦ φ p ⟨min t T, min_le_right t T⟩ := by
      ext t; rw [← hfix]
    rw [hd_ev] at hd_tail
    refine (hd_tail.const_add (s₀ p)).congr_deriv ?_
    rw [← hfix, hnem_apply hq_mem ⟨τ, hτ.le⟩]
    dsimp only [y_cand, h]
    have hmin : (⟨min τ T, min_le_right τ T⟩ : Set.Iic T) = ⟨τ, hτ.le⟩ :=
      Subtype.ext (min_eq_left hτ.le)
    rw [hmin]
    ring
  obtain ⟨Tp_raw, hTp_raw⟩ := eventually_atBot.mp
    ((hy_bot p hpU).eventually (Metric.closedBall_mem_nhds (s₀ p) hδ₀))
  let Tp : ℝ := min T Tp_raw
  have hTp_le : Tp ≤ T := min_le_left _ _
  have hy_tail_eq : ∀ τ ≤ Tp, y p τ = y_cand τ := by
    intro τ hτ
    refine sub_eq_zero.mp (eq_zero_on_Iic_of_deriv_mul_nonpos (d := fun τ ↦ y p τ - y_cand τ)
      (d' := fun τ ↦ g p (xFlow τ) (y p τ) - g p (xFlow τ) (y_cand τ)) ?_
      (fun τ hτ ↦ (hy_deriv p hpU τ).sub (hy_cand_deriv τ (hτ.trans_le hTp_le)))
      (by simpa using (hy_bot p hpU).sub hy_cand_bot) (fun τ hτ ↦ ?_) τ hτ)
    · exact ((continuous_iff_continuousAt.mpr fun τ ↦
        (hy_deriv p hpU τ).continuousAt).sub hy_cand_cont).continuousOn
    · have hτT : τ ≤ T := hτ.le.trans hTp_le
      have hτTp : τ ≤ Tp_raw := hτ.le.trans (min_le_right _ _)
      have hy1_mem : y p τ - s₀ p ∈ Set.Icc (-δ₀) δ₀ := by
        have hd := hTp_raw τ hτTp
        rw [Real.dist_eq, abs_le] at hd
        exact hd
      have hy2_mem : y_cand τ - s₀ p ∈ Set.Icc (-δ₀) δ₀ := by
        dsimp only [y_cand]
        rw [add_sub_cancel_left]
        exact abs_le.mp (hφ_le_δ ⟨min τ T, min_le_right τ T⟩)
      have hmono : ∀ u v : ℝ, u - s₀ p ∈ Set.Icc (-δ₀) δ₀ → v - s₀ p ∈ Set.Icc (-δ₀) δ₀ →
          u ≤ v → g p (xFlow τ) v - g p (xFlow τ) u ≤ 0 := by
        intro u v hu hv huv
        rcases eq_or_lt_of_le huv with rfl | hlt
        · simp
        · have hdiff : Differentiable ℝ (g p (xFlow τ)) := by
            intro w
            change DifferentiableAt ℝ
              ((fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) ∘ fun z : ℝ ↦ (p, (xFlow τ, z))) w
            exact (hg_smooth.differentiable (by decide) (p, (xFlow τ, w))).comp w
              ((differentiableAt_const p).prodMk
                ((differentiableAt_const (xFlow τ)).prodMk differentiableAt_id))
          obtain ⟨ξ, hξ_mem, hξ_slope⟩ := exists_deriv_eq_slope (g p (xFlow τ)) hlt
            hdiff.continuous.continuousOn (fun w _ ↦ hdiff.differentiableAt.differentiableWithinAt)
          have hξ_mem' : ξ - s₀ p ∈ Set.Icc (-δ₀) δ₀ :=
            ⟨by linarith [hu.1, hξ_mem.1], by linarith [hv.2, hξ_mem.2]⟩
          have hd_neg : deriv (g p (xFlow τ)) ξ ≤ 0 := by
            rw [← hdg_y_eq]
            have hbd := hdh_w_bd p hp_ball (xFlow τ) (hx_Icc τ hτT) (ξ - s₀ p) hξ_mem'
            dsimp only [dh_w] at hbd
            rw [add_sub_cancel] at hbd
            linarith [(abs_le.mp hbd).2]
          have hprod := mul_nonpos_of_nonpos_of_nonneg hd_neg (sub_pos.mpr hlt).le
          rwa [hξ_slope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at hprod
      rcases le_total (y p τ) (y_cand τ) with hle | hle
      · have hg_ge : 0 ≤ g p (xFlow τ) (y p τ) - g p (xFlow τ) (y_cand τ) := by
          linarith [hmono (y p τ) (y_cand τ) hy1_mem hy2_mem hle]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hg_ge
      · have hg_le : g p (xFlow τ) (y p τ) - g p (xFlow τ) (y_cand τ) ≤ 0 :=
          hmono (y_cand τ) (y p τ) hy2_mem hy1_mem hle
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hg_le
  have hy_cont : Continuous (y p) :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hy_deriv p hpU τ).continuousAt
  have hy_mid_eq : ∀ τ ∈ Set.Icc Tp T, y p τ = y_cand τ := by
    let S_box : Set (ℝ × ℝ) :=
      (xFlow '' Set.Icc Tp T) ×ˢ (Set.Icc (sInf (y p '' Set.Icc Tp T ∪ y_cand '' Set.Icc Tp T))
        (sSup (y p '' Set.Icc Tp T ∪ y_cand '' Set.Icc Tp T)))
    let img := y p '' Set.Icc Tp T ∪ y_cand '' Set.Icc Tp T
    have himg_comp : IsCompact img :=
      (isCompact_Icc.image hy_cont).union (isCompact_Icc.image hy_cand_cont)
    have himg_ne : img.Nonempty := ⟨y p Tp, Or.inl ⟨Tp, ⟨le_rfl, hTp_le⟩, rfl⟩⟩
    obtain ⟨M_lo, hM_lo⟩ := himg_comp.bddBelow
    obtain ⟨M_hi, hM_hi⟩ := himg_comp.bddAbove
    have hK_box : IsCompact ((xFlow '' Set.Icc Tp T) ×ˢ Set.Icc M_lo M_hi) :=
      (isCompact_Icc.image hx_cont).prod isCompact_Icc
    have hK_box_ne : ((xFlow '' Set.Icc Tp T) ×ˢ Set.Icc M_lo M_hi).Nonempty :=
      ⟨(xFlow Tp, y p Tp), ⟨Tp, ⟨le_rfl, hTp_le⟩, rfl⟩,
        hM_lo (Or.inl ⟨Tp, ⟨le_rfl, hTp_le⟩, rfl⟩),
        hM_hi (Or.inl ⟨Tp, ⟨le_rfl, hTp_le⟩, rfl⟩)⟩
    have hdg_cont_box : ContinuousOn (fun xy : ℝ × ℝ ↦ dg_y p xy.1 xy.2)
        ((xFlow '' Set.Icc Tp T) ×ˢ Set.Icc M_lo M_hi) :=
      (hdg_y_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    obtain ⟨xy_max, _, hxy_max⟩ := hK_box.exists_isMaxOn hK_box_ne hdg_cont_box.norm
    set K_p : ℝ := ‖dg_y p xy_max.1 xy_max.2‖
    refine eqOn_Icc_of_local_lip (F := fun τ z ↦ g p (xFlow τ) z) (K := K_p)
      ⟨le_rfl, hTp_le⟩ hy_cont.continuousOn hy_cand_cont.continuousOn
      (fun τ _ ↦ hy_deriv p hpU τ) (fun τ hτ ↦ hy_cand_deriv τ hτ.2)
      (hy_tail_eq Tp le_rfl) (fun τ hτ ↦ ?_)
    have hx_mem : xFlow τ ∈ xFlow '' Set.Icc Tp T := ⟨τ, hτ, rfl⟩
    have h1_mem : y p τ ∈ Set.Icc M_lo M_hi :=
      ⟨hM_lo (Or.inl ⟨τ, hτ, rfl⟩), hM_hi (Or.inl ⟨τ, hτ, rfl⟩)⟩
    have h2_mem : y_cand τ ∈ Set.Icc M_lo M_hi :=
      ⟨hM_lo (Or.inr ⟨τ, hτ, rfl⟩), hM_hi (Or.inr ⟨τ, hτ, rfl⟩)⟩
    have hdiff : ∀ z ∈ Set.Icc M_lo M_hi, DifferentiableAt ℝ (g p (xFlow τ)) z := by
      intro z _
      change DifferentiableAt ℝ
        ((fun q : (ℝ × ℝ) × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2) ∘ fun w : ℝ ↦ (p, (xFlow τ, w))) z
      exact (hg_smooth.differentiable (by decide) (p, (xFlow τ, z))).comp z
        ((differentiableAt_const p).prodMk
          ((differentiableAt_const (xFlow τ)).prodMk differentiableAt_id))
    have hnorm : ∀ z ∈ Set.Icc M_lo M_hi, ‖deriv (g p (xFlow τ)) z‖ ≤ K_p := fun z hz ↦ by
      rw [← hdg_y_eq]
      exact hxy_max (a := (xFlow τ, z)) ⟨hx_mem, hz⟩
    simpa only [Real.norm_eq_abs] using
      (convex_Icc M_lo M_hi).norm_image_sub_le_of_norm_deriv_le hdiff hnorm h2_mem h1_mem
  intro t
  have heq_t : y p (t : ℝ) = y_cand (t : ℝ) := by
    by_cases hle : (t : ℝ) ≤ Tp
    · exact hy_tail_eq (t : ℝ) hle
    · exact hy_mid_eq (t : ℝ) ⟨(not_le.mp hle).le, t.2⟩
  dsimp only [y_cand] at heq_t
  rwa [show (⟨min (t : ℝ) T, min_le_right (t : ℝ) T⟩ : Set.Iic T) = t from
    Subtype.ext (min_eq_left t.2)] at heq_t

end

end Papers.arxiv_2112_00073
