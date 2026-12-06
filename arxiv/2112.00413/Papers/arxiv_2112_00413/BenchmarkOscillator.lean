module

/- Source paper attribution (adapted work):
   Title: A derivative-free approach to optimal control problems with a piecewise constant
          Mayer cost function
   Authors: Pierre-Yves Bouchet, Charles Audet, Loïc Bourdin
   Source: arXiv:2112.00413 (v1, 2021-12-01), https://arxiv.org/abs/2112.00413
   Copyright © 2021 GERAD, Bouchet, Audet, Bourdin
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
            legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Provided without warranties per Section 5 of CC BY 4.0.
   Modification notice: This Lean 4 module is an AI-generated formalization adapted from the
     source preprint; no endorsement by the original authors or GERAD is implied. -/
public import Papers.arxiv_2112_00413.ControlReformulation
public import Papers.arxiv_2112_00413.SmoothingAndRK4
public import PaperLib.Analysis.ODE.HarmonicOscillator

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc

/-!
# Continuous AC-to-ODE Bridges and Section 4.1 Truncated Harmonic Oscillator

Reusable AC-to-ODE and pointwise path-constraint lemmas for Section 4 Bolza problems together
with the complete formalization of the Section 4.1 truncated harmonic oscillator `(\mathcal{HO})`.

## Main declarations

- **Continuous AC-to-ODE & path-constraint bridges**: `ae_Icc_nonpos_iff_forall_Icc`,
  `hasDerivWithinAt_Icc_of_ac_ae_continuous`.
- **Harmonic oscillator**: `harmonicOscillatorBolza`,
  `harmonicOscillatorBolza_def`, `harmonicOscillatorUncontrolledSol`,
  `harmonicOscillator_uncontrolled_eqOn`, `harmonicOscillator_uncontrolled_cost_pos`,
  `harmonicOscillator_resonant_cost_neg`, `harmonicOscillatorDiscrete`,
  `harmonicOscillatorDiscrete_props`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2112.00413v1`):
- Section 4 notation (`lines 961–964`): `ae_Icc_nonpos_iff_forall_Icc`,
  `hasDerivWithinAt_Icc_of_ac_ae_continuous`.
- Section 4.1 (lines 973–1007): `harmonicOscillatorBolza`,
  `harmonicOscillatorUncontrolledSol`, `harmonicOscillator_uncontrolled_eqOn`,
  `harmonicOscillator_uncontrolled_cost_pos`, `harmonicOscillator_resonant_cost_neg`,
  `harmonicOscillatorDiscrete`, `harmonicOscillatorDiscrete_props`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00413

open Filter MeasureTheory Set
open scoped BigOperators

/-! ### 0. Continuous AC-to-ODE and Pointwise Interval Constraint Helpers -/

section ContinuousHelpers

/-- Along a continuous function `g` on `[0, T]` (`0 < T`), a.e. nonpositivity on `[0, T]` is
equivalent to pointwise nonpositivity on all of `[0, T]`. -/
theorem ae_Icc_nonpos_iff_forall_Icc {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    (∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), g t ≤ 0) ↔
      ∀ t ∈ Set.Icc 0 T, g t ≤ 0 := by
  refine ⟨fun hae t ht ↦ ?_, fun h ↦ ae_restrict_of_forall_mem measurableSet_Icc h⟩
  by_contra hgt; push Not at hgt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp (hg t ht) (g t) hgt
  have hpos_set : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ Metric.ball t δ ∩ Set.Icc 0 T := by
    rcases lt_or_eq_of_le ht.2 with htT | htT
    · refine ⟨t, min T (t + δ), lt_min htT (lt_add_of_pos_right t hδ), fun s hs ↦ ⟨?_, ?_, ?_⟩⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        linarith [hs.2, min_le_right T (t + δ)]
      · exact ht.1.trans hs.1.le
      · exact hs.2.le.trans (min_le_left _ _)
    · refine ⟨max 0 (t - δ), t, max_lt (by linarith) (sub_lt_self t hδ),
        fun s hs ↦ ⟨?_, ?_, ?_⟩⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
        linarith [hs.1, le_max_right (0 : ℝ) (t - δ)]
      · exact (le_max_left _ _).trans hs.1.le
      · rw [htT] at *; exact hs.2.le
  obtain ⟨a, b, hab, hsub⟩ := hpos_set
  have hmem : ∀ s ∈ Set.Ioo a b, 0 < g s := fun s hs ↦ by
    have hlt := hball (hsub hs).2 (hsub hs).1
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hzero : MeasureTheory.volume (Set.Ioo a b) = 0 := by
    rw [ae_restrict_iff' measurableSet_Icc] at hae
    have hsub0 : Set.Ioo a b ⊆ {s | s ∈ Set.Icc 0 T ∧ ¬ g s ≤ 0} := fun s hs ↦
      ⟨(hsub hs).2, not_le.mpr (hmem s hs)⟩
    have hsub_ae : {s | s ∈ Set.Icc 0 T ∧ ¬ g s ≤ 0} ⊆ {s | ¬ (s ∈ Set.Icc 0 T → g s ≤ 0)} :=
      fun _ hs h ↦ hs.2 (h hs.1)
    exact measure_mono_null (hsub0.trans hsub_ae) (ae_iff.mp hae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero
  linarith

/-- If `x : ℝ → ℝⁿ` is absolutely continuous on `[0, T]` (`0 ≤ T`), `v` is continuous on `[0, T]`,
and `HasDerivAt x (v t) t` holds a.e. on `[0, T]`, then `HasDerivWithinAt x (v t) (Icc 0 T) t`
holds at every `t ∈ [0, T]`. -/
theorem hasDerivWithinAt_Icc_of_ac_ae_continuous {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {x v : ℝ → EuclideanSpace ℝ (Fin n)}
    (hx_ac : AbsolutelyContinuousOnInterval x 0 T)
    (hv_cont : ContinuousOn v (Set.Icc 0 T))
    (hderiv : ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc 0 T), HasDerivAt x (v t) t) :
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (v t) (Set.Icc 0 T) t := by
  have hcoord : ∀ i : Fin n, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ x s i) (v t i) (Set.Icc 0 T) t := by
    intro i
    let xi : ℝ → ℝ := fun s ↦ x s i
    let vi : ℝ → ℝ := fun s ↦ v s i
    have hlip : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        simpa [Real.dist_eq, dist_eq_norm, one_mul] using PiLp.norm_apply_le (w₁ - w₂) i
    have hxi_ac : AbsolutelyContinuousOnInterval xi 0 T :=
      hlip.comp_absolutelyContinuousOnInterval hx_ac
    have hvi_cont : ContinuousOn vi (Set.Icc 0 T) :=
      (EuclideanSpace.proj i).continuous.comp_continuousOn hv_cont
    have hae_deriv : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Icc 0 T), deriv xi s = vi s := by
      filter_upwards [hderiv] with s hs
      exact ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt s hs).deriv
    let viExt : ℝ → ℝ := fun s ↦ vi (Set.projIcc 0 T hT s)
    have hviExt_cont : Continuous viExt := hvi_cont.domRestrict.comp continuous_projIcc
    let Fi : ℝ → ℝ := fun t ↦ xi 0 + ∫ s in (0 : ℝ)..t, viExt s
    have hEqOn : Set.EqOn Fi xi (Set.Icc 0 T) := fun t ht ↦ by
      have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]
        exact fun _ hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
      have hftc := (hxi_ac.mono hsub).integral_deriv_eq_sub
      have hIoc : Set.uIoc 0 t ⊆ Set.Icc 0 T := by
        rw [Set.uIoc_of_le ht.1]
        exact fun _ hs ↦ ⟨hs.1.le, hs.2.trans ht.2⟩
      have hae_t : ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.uIoc 0 t), deriv xi s = viExt s := by
        rw [ae_restrict_iff' measurableSet_Icc] at hae_deriv
        rw [ae_restrict_iff' measurableSet_uIoc]
        filter_upwards [hae_deriv] with s hs hsmem
        have hIcc : s ∈ Set.Icc 0 T := hIoc hsmem
        have hproj : (Set.projIcc 0 T hT s : ℝ) = s :=
          congrArg Subtype.val (Set.projIcc_of_mem hT hIcc)
        change deriv xi s = vi (Set.projIcc 0 T hT s : ℝ)
        rw [hproj]
        exact hs hIcc
      have hint_eq : (∫ s in (0 : ℝ)..t, deriv xi s) = ∫ s in (0 : ℝ)..t, viExt s :=
        intervalIntegral.integral_congr_ae (by
          rw [ae_restrict_iff' measurableSet_uIoc] at hae_t
          exact hae_t)
      dsimp only [Fi]
      rw [← hint_eq, hftc]
      ring
    intro t ht
    have hdFi : HasDerivAt Fi (viExt t) t := by
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hviExt_cont.intervalIntegrable 0 t)
        (hviExt_cont.stronglyMeasurable.stronglyMeasurableAtFilter)
        hviExt_cont.continuousAt
      simpa [Fi] using hd.const_add (xi 0)
    have hviExt_t : viExt t = vi t := by
      dsimp only [viExt]
      rw [congrArg Subtype.val (Set.projIcc_of_mem hT ht)]
    change HasDerivWithinAt xi (vi t) (Set.Icc 0 T) t
    rw [← hviExt_t]
    exact hdFi.hasDerivWithinAt.congr (fun s hs ↦ (hEqOn hs).symm) (hEqOn ht).symm
  intro t ht
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap
  have hpi : HasDerivWithinAt (fun s i ↦ x s i) (fun i ↦ v t i) (Set.Icc 0 T) t :=
    hasDerivWithinAt_pi.mpr fun i ↦ hcoord i t ht
  exact e.hasFDerivAt.comp_hasDerivWithinAt t hpi

end ContinuousHelpers

/-! ### 1. Truncated Harmonic Oscillator Problem -/

section HarmonicOscillator

/-- Continuous-time truncated harmonic oscillator optimal control problem `(\mathcal{HO})` with
horizon `T`, mass `M`, and spring stiffness `K`. -/
@[expose] noncomputable def harmonicOscillatorBolza (T M K : ℝ) :
    BolzaControlProblem 2 1 {T} 2 1 where
  horizon := T
  x₀ := WithLp.toLp 2 ![1, 0]
  mayer xAt :=
    let xT := xAt ⟨T, Finset.mem_coe.mpr (Finset.mem_singleton_self T)⟩
    (M / 2) * (xT 1) ^ 2 - (K / 2) * ((Int.floor (xT 0) : ℝ) ^ 2)
  lagrange _ _ u := (1 / T) * u 0
  dynamics _ x u := WithLp.toLp 2 ![x 1, (1 / M) * (-K * x 0 + u 0)]
  pathCon _ _ u := WithLp.toLp 2 ![-u 0, u 0 - 1]
  termCon _ := 0

theorem harmonicOscillatorBolza_def (T M K : ℝ) :
    harmonicOscillatorBolza T M K =
      { horizon := T
        x₀ := WithLp.toLp 2 ![1, 0]
        mayer := fun xAt ↦
          let xT := xAt ⟨T, Finset.mem_coe.mpr (Finset.mem_singleton_self T)⟩
          (M / 2) * (xT 1) ^ 2 - (K / 2) * ((Int.floor (xT 0) : ℝ) ^ 2)
        lagrange := fun _ _ u ↦ (1 / T) * u 0
        dynamics := fun _ x u ↦ WithLp.toLp 2 ![x 1, (1 / M) * (-K * x 0 + u 0)]
        pathCon := fun _ _ u ↦ WithLp.toLp 2 ![-u 0, u 0 - 1]
        termCon := fun _ ↦ 0 } := rfl

@[simp, grind =] theorem harmonicOscillatorBolza_horizon (T M K : ℝ) :
    (harmonicOscillatorBolza T M K).horizon = T := rfl

@[simp, grind =] theorem harmonicOscillatorBolza_x₀ (T M K : ℝ) :
    (harmonicOscillatorBolza T M K).x₀ = WithLp.toLp 2 ![1, 0] := rfl

@[simp, grind =] theorem harmonicOscillatorBolza_lagrange (T M K t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    (harmonicOscillatorBolza T M K).lagrange t x u = (1 / T) * u 0 := rfl

@[simp, grind =] theorem harmonicOscillatorBolza_dynamics (T M K t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    (harmonicOscillatorBolza T M K).dynamics t x u =
      WithLp.toLp 2 ![x 1, (1 / M) * (-K * x 0 + u 0)] := rfl

@[simp, grind =] theorem harmonicOscillatorBolza_pathCon (T M K t : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 1)) :
    (harmonicOscillatorBolza T M K).pathCon t x u = WithLp.toLp 2 ![-u 0, u 0 - 1] := rfl

@[simp, grind =] theorem harmonicOscillatorBolza_termCon (T M K : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (harmonicOscillatorBolza T M K).termCon x = 0 := rfl

private lemma harmonicOscillatorBolza_bolzaObj (T M K : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → EuclideanSpace ℝ (Fin 1)) :
    (harmonicOscillatorBolza T M K).bolzaObj x u =
      (M / 2) * (x T 1) ^ 2 - (K / 2) * ((Int.floor (x T 0) : ℝ) ^ 2) +
        ∫ t in (0 : ℝ)..T, (1 / T) * u t 0 := by
  rw [BolzaControlProblem.bolzaObj_apply]; rfl

/-- Exact analytic uncontrolled trajectory `(cos (ω t), -ω sin (ω t))` with `ω = √(K / M)`. -/
@[expose] noncomputable def harmonicOscillatorUncontrolledSol (M K t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let ω := Real.sqrt (K / M)
  WithLp.toLp 2 ![Real.cos (ω * t), -ω * Real.sin (ω * t)]

@[simp, grind =] theorem harmonicOscillatorUncontrolledSol_apply (M K t : ℝ) :
    harmonicOscillatorUncontrolledSol M K t =
      WithLp.toLp 2 ![Real.cos (Real.sqrt (K / M) * t),
        -Real.sqrt (K / M) * Real.sin (Real.sqrt (K / M) * t)] := rfl

private lemma harmonicOscillatorUncontrolledSol_paper (t : ℝ) :
    harmonicOscillatorUncontrolledSol 2 (1 / 2) t =
      WithLp.toLp 2 ![Real.cos (t / 2), -(1 / 2) * Real.sin (t / 2)] := by
  have hω : Real.sqrt ((1 / 2 : ℝ) / 2) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [harmonicOscillatorUncontrolledSol_apply, hω]
  congr 1; ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm]

private lemma cos_30_sin_30_bounds :
    (0 < Real.cos 30 ∧ Real.cos 30 < 0.16) ∧
      (0.98 ≤ -Real.sin 30 ∧ -Real.sin 30 ≤ 1) := by
  let θ : ℝ := 30 - 19 * Real.pi / 2
  have hθ_pos : 0 < θ := by have := Real.pi_lt_d4; dsimp only [θ]; linarith
  have hθ_lt : θ < 0.16 := by have := Real.pi_gt_d4; dsimp only [θ]; linarith
  have h30 : (30 : ℝ) = (θ + 3 * Real.pi / 2) + ((4 : ℕ) : ℝ) * (2 * Real.pi) := by
    dsimp only [θ]; push_cast; ring
  have hcos30 : Real.cos 30 = Real.sin θ := by
    rw [h30, Real.cos_add_nat_mul_two_pi, show θ + 3 * Real.pi / 2 =
      (θ - Real.pi / 2) + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_sub_pi_div_two]
  have hsin30 : Real.sin 30 = -Real.cos θ := by
    rw [h30, Real.sin_add_nat_mul_two_pi, show θ + 3 * Real.pi / 2 =
      (θ - Real.pi / 2) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_sub_pi_div_two]
  have hcosθ_ge : 0.98 ≤ Real.cos θ := by
    have := Real.one_sub_sq_div_two_le_cos (x := θ); nlinarith
  have hcosθ_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  refine ⟨?_, ?_⟩
  · rw [hcos30]
    exact ⟨Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.two_le_pi]),
      (Real.sin_lt hθ_pos).trans hθ_lt⟩
  · rw [hsin30, neg_neg]
    exact ⟨hcosθ_ge, hcosθ_le⟩

/-- Uniqueness of the uncontrolled trajectory for `harmonicOscillatorBolza`: for `0 ≤ T`, `0 < M`,
`0 < K`, any admissible pair `(X, 0)` coincides with `harmonicOscillatorUncontrolledSol M K`
on `[0, T]`. -/
theorem harmonicOscillator_uncontrolled_eqOn {T M K : ℝ} (hT : 0 ≤ T) (hM : 0 < M) (hK : 0 < K)
    {X : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hAdm : (harmonicOscillatorBolza T M K).IsAdmissible X 0) :
    Set.EqOn X (harmonicOscillatorUncontrolledSol M K) (Set.Icc 0 T) := by
  rw [BolzaControlProblem.isAdmissible_iff, harmonicOscillatorBolza_horizon] at hAdm
  rcases hAdm with ⟨hX_ac, _, hderiv, hX0, _, _⟩
  let ω : ℝ := Real.sqrt (K / M)
  have hω_sq : ω ^ 2 = K / M := Real.sq_sqrt (div_pos hK hM).le
  have hX_cont : ContinuousOn X (Set.Icc 0 T) := Set.uIcc_of_le hT ▸ hX_ac.continuousOn
  have hv_cont : ContinuousOn (fun t ↦ (harmonicOscillatorBolza T M K).dynamics t (X t) 0)
      (Set.Icc 0 T) := by
    have hcont_f : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦
        (harmonicOscillatorBolza T M K).dynamics 0 z 0) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
        fin_cases i
        · exact (EuclideanSpace.proj (1 : Fin 2)).continuous
        · exact continuous_const.mul
            ((continuous_const.mul (EuclideanSpace.proj (0 : Fin 2)).continuous).add
              continuous_const))
    exact hcont_f.comp_continuousOn hX_cont
  have hwd := hasDerivWithinAt_Icc_of_ac_ae_continuous hT hX_ac hv_cont
    (by simpa using hderiv)
  have hx00 : X 0 0 = 1 := by rw [hX0]; rfl
  have hx01 : X 0 1 = 0 := by rw [hX0]; rfl
  have hx_sol : PaperLib.ODE.IsForcedHarmonicSolOn (Set.Icc 0 T) ω 0 1 0 (fun t ↦ X t 0) := by
    rw [PaperLib.ODE.isForcedHarmonicSolOn_iff]
    refine ⟨⟨le_rfl, hT⟩, fun t ↦ X t 1, fun t ht ↦ ?_, fun t ht ↦ ?_, hx00, hx01⟩
    · have h0 := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t (hwd t ht)
      exact h0.congr_deriv (by
        change (harmonicOscillatorBolza T M K).dynamics t (X t) 0 0 = X t 1
        simp [harmonicOscillatorBolza_dynamics])
    · have h1 := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t (hwd t ht)
      refine h1.congr_deriv ?_
      change (harmonicOscillatorBolza T M K).dynamics t (X t) 0 1 =
        -ω ^ 2 * X t 0 - (0 : ℝ → ℝ) t
      simp only [harmonicOscillatorBolza_dynamics, Matrix.cons_val_one, Matrix.cons_val_zero,
        PiLp.zero_apply, add_zero, Pi.zero_apply, sub_zero]
      rw [neg_mul, hω_sq]; field_simp [hM.ne']
  have hcos_sol : PaperLib.ODE.IsForcedHarmonicSolOn (Set.Icc 0 T) ω 0 1 0
      (fun t ↦ Real.cos (ω * t)) := by
    rw [PaperLib.ODE.isForcedHarmonicSolOn_iff]
    refine ⟨⟨le_rfl, hT⟩, fun t ↦ -ω * Real.sin (ω * t), fun t _ ↦ ?_, fun t _ ↦ ?_,
      by simp, by simp⟩
    · have hd := (Real.hasDerivAt_cos (ω * t)).comp t ((hasDerivAt_id' t).const_mul ω)
      exact hd.hasDerivWithinAt.congr_deriv (by ring)
    · have hd := ((Real.hasDerivAt_sin (ω * t)).comp t
        ((hasDerivAt_id' t).const_mul ω)).const_mul (-ω)
      refine hd.hasDerivWithinAt.congr_deriv ?_; simp only [Pi.zero_apply, sub_zero]; ring
  have hEq0 : Set.EqOn (fun t ↦ X t 0) (fun t ↦ Real.cos (ω * t)) (Set.Icc 0 T) :=
    hx_sol.eqOn_Icc hcos_sol
  have hX1_eq : ∀ t ∈ Set.Icc 0 T, X t 1 = -ω * Real.sin (ω * t) := by
    intro t ht
    by_cases hT0 : T = 0
    · obtain rfl : t = 0 := by linarith [ht.1, ht.2]
      rw [hx01]; simp
    · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
      have hud := uniqueDiffOn_Icc hTpos
      have hd1 := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t (hwd t ht)
      have hd2 : HasDerivWithinAt (fun s ↦ Real.cos (ω * s)) (-ω * Real.sin (ω * t))
          (Set.Icc 0 T) t :=
        (((Real.hasDerivAt_cos (ω * t)).comp t
          ((hasDerivAt_id' t).const_mul ω)).hasDerivWithinAt).congr_deriv (by ring)
      have hd1' : HasDerivWithinAt (fun s ↦ Real.cos (ω * s)) (X t 1) (Set.Icc 0 T) t := by
        simpa using hd1.congr (fun s hs ↦ (hEq0 hs).symm) (hEq0 ht).symm
      exact (hd1'.derivWithin (hud t ht)).symm.trans (hd2.derivWithin (hud t ht))
  intro t ht
  ext i
  fin_cases i
  · exact hEq0 ht
  · exact hX1_eq t ht

/-- At the paper parameters `(T, M, K) = (60, 2, 1 / 2)`, `harmonicOscillatorUncontrolledSol` is
admissible, ends on plateau `0` (`0 < x(60) < 1`), and any admissible uncontrolled trajectory has
strictly positive Bolza cost. -/
theorem harmonicOscillator_uncontrolled_cost_pos :
    let P := harmonicOscillatorBolza 60 2 (1 / 2)
    P.IsAdmissible (harmonicOscillatorUncontrolledSol 2 (1 / 2)) 0 ∧
      ∀ X, P.IsAdmissible X 0 →
        Int.floor (X 60 0) = 0 ∧ 0 < P.bolzaObj X 0 := by
  dsimp only
  let P := harmonicOscillatorBolza 60 2 (1 / 2)
  have hAdm : P.IsAdmissible (harmonicOscillatorUncontrolledSol 2 (1 / 2)) 0 := by
    rw [BolzaControlProblem.isAdmissible_iff]
    have hcd : ContDiff ℝ 1 (harmonicOscillatorUncontrolledSol 2 (1 / 2)) := by
      let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
      have heq : harmonicOscillatorUncontrolledSol 2 (1 / 2) =
          fun t ↦ e ![Real.cos (t / 2), -(1 / 2) * Real.sin (t / 2)] := by
        funext t; exact harmonicOscillatorUncontrolledSol_paper t
      rw [heq]
      refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact (contDiff_id.div_const 2).cos
      · exact contDiff_const.mul ((contDiff_id.div_const 2).sin)
    refine ⟨hcd.contDiffOn.absolutelyContinuousOnInterval, MeasureTheory.memLp_top_const _,
      ae_of_all _ fun t ↦ ?_, by ext i; fin_cases i <;> simp [P],
      ae_of_all _ fun t i ↦ by fin_cases i <;> simp [P], fun j ↦ by simp [P]⟩
    have h0 : HasDerivAt (fun s ↦ Real.cos (s / 2)) (-(1 / 2) * Real.sin (t / 2)) t :=
      ((hasDerivAt_id' t).div_const 2).cos.congr_deriv (by ring)
    have h1 : HasDerivAt (fun s ↦ -(1 / 2) * Real.sin (s / 2))
        (-(1 / 4) * Real.cos (t / 2)) t :=
      (((hasDerivAt_id' t).div_const 2).sin.const_mul (-(1 / 2))).congr_deriv (by ring)
    have hsum : harmonicOscillatorUncontrolledSol 2 (1 / 2) = fun s ↦
        Real.cos (s / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-(1 / 2) * Real.sin (s / 2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      funext s; rw [harmonicOscillatorUncontrolledSol_paper]
      ext i; fin_cases i <;> simp [EuclideanSpace.single]
    have hdyn : P.dynamics t (harmonicOscillatorUncontrolledSol 2 (1 / 2) t)
        ((0 : ℝ → EuclideanSpace ℝ (Fin 1)) t) =
        (-(1 / 2) * Real.sin (t / 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-(1 / 4) * Real.cos (t / 2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      rw [Pi.zero_apply, harmonicOscillatorUncontrolledSol_paper]
      ext i; fin_cases i <;> simp [P, EuclideanSpace.single]; ring
    rw [hdyn, hsum]
    exact (h0.smul_const _).add (h1.smul_const _)
  refine ⟨hAdm, fun X hX ↦ ?_⟩
  have hEq := harmonicOscillator_uncontrolled_eqOn (by norm_num) (by norm_num) (by norm_num) hX
    ⟨by norm_num, le_rfl⟩
  rw [harmonicOscillatorUncontrolledSol_paper] at hEq
  have hX60_0 : X 60 0 = Real.cos 30 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq
    simpa [show (60 : ℝ) / 2 = 30 by norm_num] using h
  have hX60_1 : X 60 1 = -(1 / 2) * Real.sin 30 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hEq
    simpa [show (60 : ℝ) / 2 = 30 by norm_num] using h
  obtain ⟨⟨hcos_gt, hcos_lt⟩, ⟨hnsin_ge, _⟩⟩ := cos_30_sin_30_bounds
  have hfl0 : Int.floor (X 60 0) = 0 := by
    rw [hX60_0, Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hcos_gt.le, by norm_num; linarith⟩
  have hsin_nz : Real.sin 30 ≠ 0 := by linarith
  have hobj : P.bolzaObj X 0 = (X 60 1) ^ 2 := by
    rw [harmonicOscillatorBolza_bolzaObj]; simp [hfl0]
  refine ⟨hfl0, ?_⟩
  rw [hobj, hX60_1]
  exact sq_pos_of_ne_zero (mul_ne_zero (by norm_num) hsin_nz)

/-- Resonant forcing control `u*(t) = (1 - cos (t / 2)) / 2` and explicit resonant trajectory
`x*(t) = 1 - (t / 4) sin (t / 2)` demonstrating strictly negative Bolza cost (`bolzaObj < 0`)
and plateau `≥ 15` on `harmonicOscillatorBolza 60 2 (1 / 2)`. -/
theorem harmonicOscillator_resonant_cost_neg :
    let P := harmonicOscillatorBolza 60 2 (1 / 2)
    let xStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2
      ![1 - (t / 4) * Real.sin (t / 2),
        -(1 / 4) * Real.sin (t / 2) - (t / 8) * Real.cos (t / 2)]
    let uStar : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 ![(1 - Real.cos (t / 2)) / 2]
    P.IsAdmissible xStar uStar ∧ (15 : ℤ) ≤ Int.floor (xStar 60 0) ∧
      P.bolzaObj xStar uStar < 0 := by
  dsimp only
  let P := harmonicOscillatorBolza 60 2 (1 / 2)
  let xStar : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2
    ![1 - (t / 4) * Real.sin (t / 2),
      -(1 / 4) * Real.sin (t / 2) - (t / 8) * Real.cos (t / 2)]
  let uStar : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ WithLp.toLp 2 ![(1 - Real.cos (t / 2)) / 2]
  have hAdm : P.IsAdmissible xStar uStar := by
    rw [BolzaControlProblem.isAdmissible_iff]
    have hcd : ContDiff ℝ 1 xStar := by
      let e := (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
      have heq : xStar = fun t ↦ e ![1 - (t / 4) * Real.sin (t / 2),
          -(1 / 4) * Real.sin (t / 2) - (t / 8) * Real.cos (t / 2)] := rfl
      rw [heq]
      refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact contDiff_const.sub ((contDiff_id.div_const 4).mul (contDiff_id.div_const 2).sin)
      · exact (contDiff_const.mul (contDiff_id.div_const 2).sin).sub
          ((contDiff_id.div_const 8).mul (contDiff_id.div_const 2).cos)
    have hmem : MeasureTheory.MemLp uStar ⊤ (MeasureTheory.volume.restrict (Set.Icc 0 60)) := by
      refine MeasureTheory.memLp_top_of_bound ?_ 1 (ae_of_all _ fun t ↦ ?_)
      · refine Continuous.aestronglyMeasurable ?_
        let e := (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap
        exact e.continuous.comp (continuous_pi fun i ↦ by
          fin_cases i
          exact (continuous_const.sub
            (Real.continuous_cos.comp (continuous_id.div_const 2))).div_const 2)
      · have hle : |(1 - Real.cos (t / 2)) / 2| ≤ 1 := by
          have := Real.neg_one_le_cos (t / 2); have := Real.cos_le_one (t / 2)
          rw [abs_le]; constructor <;> linarith
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
        simp only [uStar, Matrix.cons_val_zero, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
        exact hle
    refine ⟨hcd.contDiffOn.absolutelyContinuousOnInterval, hmem, ae_of_all _ fun t ↦ ?_,
      by ext i; fin_cases i <;> simp [P, xStar], ae_of_all _ fun t i ↦ ?_,
      fun j ↦ by simp [P]⟩
    · have hd0 : HasDerivAt (fun s ↦ 1 - (s / 4) * Real.sin (s / 2))
          (-(1 / 4) * Real.sin (t / 2) - (t / 8) * Real.cos (t / 2)) t := by
        have hsin : HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
          ((hasDerivAt_id' t).div_const 2).sin
        have hmul := ((hasDerivAt_id' t).div_const 4).mul hsin
        exact (hmul.const_sub 1).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s ↦ -(1 / 4) * Real.sin (s / 2) - (s / 8) * Real.cos (s / 2))
          ((1 / 2) * (-(1 / 2) * (1 - (t / 4) * Real.sin (t / 2)) +
            (1 - Real.cos (t / 2)) / 2)) t := by
        have hsin : HasDerivAt (fun s ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
          ((hasDerivAt_id' t).div_const 2).sin
        have hcos : HasDerivAt (fun s ↦ Real.cos (s / 2)) (-Real.sin (t / 2) * (1 / 2)) t :=
          ((hasDerivAt_id' t).div_const 2).cos
        have hd_a := hsin.const_mul (-(1 / 4) : ℝ)
        have hd_b := ((hasDerivAt_id' t).div_const 8).mul hcos
        exact (hd_a.sub hd_b).congr_deriv (by ring)
      have hsum : xStar = fun s ↦ (1 - (s / 4) * Real.sin (s / 2)) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          (-(1 / 4) * Real.sin (s / 2) - (s / 8) * Real.cos (s / 2)) •
            EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        funext s; ext i; fin_cases i <;> simp [xStar, EuclideanSpace.single]
      have hdyn : P.dynamics t (xStar t) (uStar t) =
          (-(1 / 4) * Real.sin (t / 2) - (t / 8) * Real.cos (t / 2)) •
            EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          ((1 / 2) * (-(1 / 2) * (1 - (t / 4) * Real.sin (t / 2)) +
            (1 - Real.cos (t / 2)) / 2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [P, xStar, uStar, EuclideanSpace.single]
      rw [hdyn, hsum]
      exact (hd0.smul_const _).add (hd1.smul_const _)
    · have := Real.neg_one_le_cos (t / 2); have := Real.cos_le_one (t / 2)
      fin_cases i <;> simp [P, uStar] <;> linarith
  obtain ⟨⟨hcos_gt, hcos_lt⟩, ⟨hnsin_ge, _⟩⟩ := cos_30_sin_30_bounds
  have hx60 : (15.7 : ℝ) ≤ xStar 60 0 := by
    simp only [xStar, Matrix.cons_val_zero, show (60 : ℝ) / 2 = 30 by norm_num]
    linarith
  have hfl : (15 : ℤ) ≤ Int.floor (xStar 60 0) :=
    Int.le_floor.mpr (by exact_mod_cast le_trans (by norm_num) hx60)
  have hv60_abs : |xStar 60 1| ≤ 1.45 := by
    simp only [xStar, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      show (60 : ℝ) / 2 = 30 by norm_num]
    have hnsin_le : -Real.sin 30 ≤ 1 := by
      have := Real.neg_one_le_sin 30; linarith
    rw [abs_le]; constructor <;> linarith
  have hv60_sq : (xStar 60 1) ^ 2 ≤ 2.11 := by
    have h1 : |xStar 60 1| ^ 2 ≤ (1.45 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hv60_abs 2
    rw [sq_abs] at h1
    linarith
  have hint_cont : Continuous (fun t ↦ (1 / 60 : ℝ) * uStar t 0) :=
    continuous_const.mul ((continuous_const.sub (Real.continuous_cos.comp
      (continuous_id.div_const 2))).div_const 2)
  have hint_le : (∫ t in (0 : ℝ)..60, (1 / 60 : ℝ) * uStar t 0) ≤ 1 := by
    calc (∫ t in (0 : ℝ)..60, (1 / 60 : ℝ) * uStar t 0)
        ≤ ∫ _ in (0 : ℝ)..60, (1 / 60 : ℝ) := by
          refine intervalIntegral.integral_mono (by norm_num)
            (hint_cont.intervalIntegrable 0 60) intervalIntegrable_const fun t ↦ ?_
          have := Real.neg_one_le_cos (t / 2); simp [uStar]; linarith
      _ = 1 := by rw [intervalIntegral.integral_const]; norm_num
  have hfl_real : (15 : ℝ) ≤ (Int.floor (xStar 60 0) : ℝ) := by exact_mod_cast hfl
  have hfl_sq : (225 : ℝ) ≤ (Int.floor (xStar 60 0) : ℝ) ^ 2 := by nlinarith
  have hobj_lt : P.bolzaObj xStar uStar < 0 := by
    rw [harmonicOscillatorBolza_bolzaObj]
    linarith
  exact ⟨hAdm, hfl, hobj_lt⟩

/-- Discrete RK4 + left-rectangle harmonic oscillator problem `harmonicOscillatorDiscrete` on `N`
steps with Mayer node set `{N}`. -/
@[expose] noncomputable def harmonicOscillatorDiscrete (N : ℕ) (hN : 0 < N) (M K T : ℝ)
    (hT : 0 < T) :
    DiscreteControlProblem 2 1 N {N} (fun _ ↦ 2) 1 :=
  let P := harmonicOscillatorBolza T M K
  let mayerDisc := rk4MayerFromCont P N {N} hT hN fun t ht ↦
    ⟨N, Finset.mem_singleton_self N, by
      obtain rfl := Finset.mem_singleton.mp ht
      simp only [P, harmonicOscillatorBolza_horizon]
      exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne')⟩
  rk4Discretize P N {N} mayerDisc

/-- One-step RK4 Lipschitz stability bound and `R^{\{N\}}` coverage for
`harmonicOscillatorDiscrete`. -/
theorem harmonicOscillatorDiscrete_props (N : ℕ) (hN : 0 < N) (M K T : ℝ) (hT : 0 < T)
    (k : ℕ) (u : EuclideanSpace ℝ (Fin 1)) (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    (∀ idx ∈ ({N} : Finset ℕ), ∃ i : Fin 1, finalStateLambda N i = idx) ∧
      ‖(harmonicOscillatorDiscrete N hN M K T hT).dynamics k x₁ u -
          (harmonicOscillatorDiscrete N hN M K T hT).dynamics k x₂ u‖ ≤
        rk4StabilityPoly (|T / (N : ℝ)| * (1 + |K / M|)) * ‖x₁ - x₂‖ := by
  refine ⟨finalStateLambda_hΩ fun idx hidx ↦ Finset.mem_singleton.mp hidx, ?_⟩
  refine rk4Discretize_step_lipschitz (harmonicOscillatorBolza T M K) N {N} _ k u ?_ x₁ x₂
  intro t z₁ z₂
  have hsub : (harmonicOscillatorBolza T M K).dynamics t z₁ u -
      (harmonicOscillatorBolza T M K).dynamics t z₂ u =
      WithLp.toLp 2 ![z₁ 1 - z₂ 1, (-(K / M)) * (z₁ 0 - z₂ 0)] := by
    ext i; fin_cases i <;> simp; ring
  rw [hsub, EuclideanSpace.norm_eq]
  have hn0 : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 0
  have hn1 : |z₁ 1 - z₂ 1| ≤ ‖z₁ - z₂‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 1
  have hsq : ∑ i : Fin 2, ‖(WithLp.toLp 2 ![z₁ 1 - z₂ 1, (-(K / M)) * (z₁ 0 - z₂ 0)] :
      EuclideanSpace ℝ (Fin 2)) i‖ ^ 2 ≤ ((1 + |K / M|) * ‖z₁ - z₂‖) ^ 2 := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_mul, abs_neg]
    have h1 : |z₁ 1 - z₂ 1| ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hn1 2
    have h2 : (|K / M| * |z₁ 0 - z₂ 0|) ^ 2 ≤ (|K / M| * ‖z₁ - z₂‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hn0 (abs_nonneg _)) 2
    nlinarith [abs_nonneg (K / M), norm_nonneg (z₁ - z₂)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

end HarmonicOscillator

end Papers.arxiv_2112_00413
