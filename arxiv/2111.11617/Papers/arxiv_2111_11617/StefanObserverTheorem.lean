module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.BesselKernel
public import PaperLib.Analysis.PDE.Backstepping.EnergyEstimates
public import PaperLib.Analysis.PDE.OnePhaseStefan.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11617.StefanSystem
public import Papers.arxiv_2111_11617.StefanObserverModel
public import Papers.arxiv_2111_11617.StefanBacksteppingTarget
public import Papers.arxiv_2111_11617.StefanObserverStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Section 3.1.3 (Part 2): Total Lyapunov Decay, `H¹` Norm Equivalence, and Theorem 1

Formalizes the completion of Section 3.1.3 (`V = V₁ + V₂`) and Theorem 1
of Koga and Krstic (`arXiv:2111.11617v1`) under standard Lean axioms: moving-boundary differential
inequality and exponential decay for `stefanTargetV`, exact `H¹` norm equivalence between
`stefanTargetV` and `stefanErrorH1Norm`, exponential stability of `IsStefanObserverError`, the
direct plant-observer Theorem 1 (`theorem1_stefan_observer_exp_stable_of_plant`), and a joint
stationary eigenmode non-vacuity witness (`exists_nontrivial_stefan_plant_and_observer`).

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 3:
  Theorem `\label{ch34-observer}` and stability equations lines 529–537.

## Formalization Notes

* None in this module (depends on the sharp Agmon inequality
  `PDE.Backstepping.agmon_left_end_of_right_zero` proved and used in `StefanObserverStability`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open PDE.Backstepping PDE

namespace Papers.arxiv_2111_11617

/-! ### 1. Total Lyapunov Differential Inequality and Exponential Decay -/

private lemma continuousOn_stefanSlice' {s : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t b : ℝ}
    (ht : 0 ≤ t) (hb : b ≤ s t)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn (fun y ↦ f y t) (Set.Icc 0 b) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hy ↦ mem_stefanClosedDomain_iff.mpr ⟨ht, hy.1, hy.2.trans hb⟩

private lemma continuousOn_integral_upper_param'
    {P : Type*} [TopologicalSpace P] {S : Set P} {u : P → ℝ} {H : ℝ → P → ℝ}
    (hu_nn : ∀ p ∈ S, 0 ≤ u p) (hu_cont : ContinuousOn u S)
    (hH_cont : ContinuousOn (fun q : ℝ × P ↦ H q.1 q.2)
      {q : ℝ × P | q.2 ∈ S ∧ 0 ≤ q.1 ∧ q.1 ≤ u q.2}) :
    ContinuousOn (fun p ↦ ∫ y in (0 : ℝ)..u p, H y p) S := by
  have hH_tilde : Continuous (fun q : S × ℝ ↦ H (min (max q.2 0) (u q.1)) q.1.1) :=
    hH_cont.comp_continuous (((continuous_snd.max continuous_const).min
      (hu_cont.domRestrict.comp continuous_fst)).prodMk (continuous_subtype_val.comp
      continuous_fst)) fun ⟨⟨p, hp⟩, y⟩ ↦
        ⟨hp, le_min (le_max_right y 0) (hu_nn p hp), min_le_right _ _⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
    (μ := volume) (f := fun (p : S) (y : ℝ) ↦ H (min (max y 0) (u p)) p.1) hH_tilde
    hu_cont.domRestrict).congr fun ⟨p, hp⟩ ↦ intervalIntegral.integral_congr fun y hy ↦ ?_
  dsimp only [Set.domRestrict_apply] at hy
  rw [Set.uIcc_of_le (hu_nn p hp)] at hy; rw [max_eq_left hy.1, min_eq_left hy.2]

private lemma continuousOn_stefanTargetV {α lam : ℝ} {s : ℝ → ℝ} {u ux : ℝ → ℝ → ℝ}
    (hs_pos : ∀ t ≥ 0, 0 < s t) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (stefanClosedDomain s))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn (stefanTargetV α lam s u ux) (Set.Ici 0) := by
  have hw := continuousOn_stefanTargetState (α := α) (lam := lam) hs_cont hu_cont
  have hwx := continuousOn_stefanTargetStateDx (α := α) (lam := lam) hs_cont hu_cont hux_cont
  have h1 : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2)
      (Set.Ici 0) :=
    continuousOn_integral_upper_param' (fun t ht ↦ (hs_pos t ht).le) hs_cont
      ((hw.pow 2).mono fun _ hp ↦ mem_stefanClosedDomain_iff.mpr ⟨hp.1, hp.2.1, hp.2.2⟩)
  have h2 : ContinuousOn
      (fun t ↦ ∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2) (Set.Ici 0) :=
    continuousOn_integral_upper_param' (fun t ht ↦ (hs_pos t ht).le) hs_cont
      ((hwx.pow 2).mono fun _ hp ↦ mem_stefanClosedDomain_iff.mpr ⟨hp.1, hp.2.1, hp.2.2⟩)
  exact (((continuousOn_const (c := (1 / 2 : ℝ))).mul h1).add
    ((continuousOn_const (c := (1 / 2 : ℝ))).mul h2)).congr fun _ _ ↦ by
      simp only [stefanTargetV_def, stefanTargetV1_def, stefanTargetV2_def, Pi.add_apply,
        Pi.mul_apply]

/-- Exact moving-boundary time derivative of the total Lyapunov functional
`V(t) = V₁(t) + V₂(t)` for `t > 0`. -/
theorem stefanTargetV_hasDerivAt {α lam : ℝ} (hα : α ≠ 0) {s : ℝ → ℝ}
    {u ux uxx ut : ℝ → ℝ → ℝ} (hs_pos : ∀ t ≥ 0, 0 < s t)
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_diff : ∀ t > 0, DifferentiableAt ℝ s t)
    (herr : IsStefanObserverError α lam s u ux uxx ut) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stefanTargetV α lam s u ux)
      (-α * (∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2) -
        lam * (∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2) -
        deriv s t * (∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t *
          ∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (s t - x) (s t - y) * u y t) +
        (-α * (∫ x in (0 : ℝ)..s t, stefanTargetStateDxx α lam s u ux uxx x t ^ 2) -
          lam * (∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2) -
          (1 / 2 : ℝ) * deriv s t * stefanTargetStateDx α lam s u ux (s t) t ^ 2 +
          deriv s t * ∫ x in (0 : ℝ)..s t, stefanTargetStateDxx α lam s u ux uxx x t *
            ∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (s t - x) (s t - y) * u y t)) t := by
  have hd1 := stefanTargetV1_hasDerivAt hα hs_pos hs_cont hs_diff herr ht
  have hd2 := stefanTargetV2_hasDerivAt hα hs_pos hs_cont hs_diff herr ht
  exact (hd1.add hd2).congr_of_eventuallyEq
    (Eventually.of_forall fun τ ↦ stefanTargetV_def α lam s u ux τ)

/-- Total moving-boundary Lyapunov differential inequality (`root.tex:535`):
`V'(t) ≤ -(α / (4 s_r²) + λ) V(t) + a s'(t) V(t)` for all `t > 0` with `s(t) ≤ s_r` and
`s'(t) ≥ 0`. -/
theorem stefanTargetV_deriv_le {α lam sr : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hsr_pos : 0 < sr) :
    ∃ a > 0, ∀ {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ},
      (∀ τ ≥ 0, 0 < s τ) → ContinuousOn s (Set.Ici 0) →
      (∀ τ > 0, DifferentiableAt ℝ s τ) → IsStefanObserverError α lam s u ux uxx ut →
      ∀ {t : ℝ}, 0 < t → s t ≤ sr → 0 ≤ deriv s t →
        deriv (stefanTargetV α lam s u ux) t ≤
          -(α / (4 * sr ^ 2) + lam) * stefanTargetV α lam s u ux t +
            a * deriv s t * stefanTargetV α lam s u ux t := by
  obtain ⟨a₁, ha₁_pos, hV1⟩ := stefanTargetV1_deriv_le (α := α) (lam := lam) (sr := sr) hα
  obtain ⟨a₂, ha₂_pos, hV2⟩ :=
    stefanTargetV2_deriv_le (α := α) (lam := lam) (sr := sr) hα hlam hsr_pos
  set a : ℝ := max (a₁ + 2 * a₂) (lam * sr / (2 * α))
  have ha_pos : 0 < a := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨a, ha_pos, fun {s u ux uxx ut} hs_pos hs_cont hs_diff herr {t} ht hsr hd_nn ↦ ?_⟩
  have hd1 := stefanTargetV1_hasDerivAt hα.ne' hs_pos hs_cont hs_diff herr ht
  have hd2 := stefanTargetV2_hasDerivAt hα.ne' hs_pos hs_cont hs_diff herr ht
  have hdV : deriv (stefanTargetV α lam s u ux) t =
      deriv (stefanTargetV1 α lam s u) t + deriv (stefanTargetV2 α lam s u ux) t := by
    rw [show stefanTargetV α lam s u ux =
        stefanTargetV1 α lam s u + stefanTargetV2 α lam s u ux from
      funext fun τ ↦ stefanTargetV_def α lam s u ux τ,
      (hd1.add hd2).deriv, hd1.deriv, hd2.deriv]
  have hb1 := hV1 hs_pos hs_cont hs_diff herr ht hsr hd_nn
  have hb2 := hV2 hs_pos hs_cont hs_diff herr ht hsr hd_nn
  have hs_p : 0 < s t := hs_pos t ht.le
  let w := stefanTargetState α lam s u
  let wx := stefanTargetStateDx α lam s u ux
  let wxx := stefanTargetStateDxx α lam s u ux uxx
  have hw_s := continuousOn_stefanSlice' ht.le le_rfl
    (continuousOn_stefanTargetState (α := α) (lam := lam) hs_cont herr.u_cont)
  have hwx_s := continuousOn_stefanSlice' ht.le le_rfl
    (continuousOn_stefanTargetStateDx (α := α) (lam := lam) hs_cont herr.u_cont herr.ux_cont)
  have hwxx_s : ContinuousOn (fun x ↦ wxx x t) (Set.Icc 0 (s t)) := by
    have hu := continuousOn_stefanSlice' ht.le le_rfl herr.u_cont
    have hux := continuousOn_stefanSlice' ht.le le_rfl herr.ux_cont
    have huxx := continuousOn_stefanSlice' ht.le le_rfl herr.uxx_cont
    have hdu : Continuous (fun x ↦ goursatKernelDu (-(lam / α)) (s t - x) (s t - x)) :=
      (continuous_goursatKernelDu _).comp
        ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))
    have hKduu : Continuous (fun p : ℝ × ℝ ↦
        goursatKernelDuu (-(lam / α)) (s t - p.1) (s t - p.2)) :=
      (continuous_goursatKernelDuu _).comp
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
    have hiv : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x,
        goursatKernelDuu (-(lam / α)) (s t - x) (s t - y) * u y t) (Set.Icc 0 (s t)) :=
      continuousOn_integral_upper_param' (fun _ hx ↦ hx.1) continuousOn_id
        ((hKduu.comp continuous_swap).continuousOn.mul (hu.comp continuousOn_fst
          fun _ (hp : _ ∈ {q : ℝ × ℝ | q.2 ∈ Set.Icc 0 (s t) ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2}) ↦
            ⟨hp.2.1, hp.2.2.trans hp.1.2⟩))
    exact (((huxx.sub (((continuousOn_const (c := lam / (2 * α))).mul
      ((continuousOn_const (c := s t)).sub continuousOn_id)).mul hux)).add
      (((continuousOn_const (c := lam / (2 * α))).sub hdu.continuousOn).mul hu)).add hiv).congr
      fun _ _ ↦ by
        dsimp only [wxx, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]
        rw [stefanTargetStateDxx_def]
  set W : ℝ := ∫ x in (0 : ℝ)..s t, w x t ^ 2
  set Wx : ℝ := ∫ x in (0 : ℝ)..s t, wx x t ^ 2
  set Wxx : ℝ := ∫ x in (0 : ℝ)..s t, wxx x t ^ 2
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hWx_nn : 0 ≤ Wx := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hWxx_nn : 0 ≤ Wxx := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hs_sq : s t ^ 2 ≤ sr ^ 2 := by nlinarith
  have hp1 : W ≤ (sr ^ 2 / 2) * Wx := by
    have hp := poincare_of_right_zero hs_p.le hw_s hwx_s
      (fun x hx ↦ stefanTargetState_hasDerivAt_x herr ht hx)
      (stefanTargetState_bc_right herr ht.le)
    rw [sub_zero] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) hWx_nn)
  have hp2 : Wx ≤ (sr ^ 2 / 2) * Wxx := by
    have hp := poincare_of_left_zero hs_p.le hwx_s hwxx_s
      (fun x hx ↦ stefanTargetState_hasDerivAt_xx herr ht hx)
      (stefanTargetState_bc_left herr ht)
    rw [sub_zero] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) hWxx_nn)
  have hsr2 : 0 < 4 * sr ^ 2 := by positivity
  have hdiss1 : (α / (4 * sr ^ 2)) * ((1 / 2 : ℝ) * W) ≤ α * Wx := by
    have h1 : (α / (4 * sr ^ 2)) * ((1 / 2 : ℝ) * W) ≤
        (α / (4 * sr ^ 2)) * ((1 / 2 : ℝ) * ((sr ^ 2 / 2) * Wx)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp1 (by norm_num)) (by positivity)
    have h2 : (α / (4 * sr ^ 2)) * ((1 / 2 : ℝ) * ((sr ^ 2 / 2) * Wx)) = (α / 16) * Wx := by
      field_simp [hsr2.ne']; ring
    nlinarith
  have hdiss2 : (α / (4 * sr ^ 2)) * ((1 / 2 : ℝ) * Wx) ≤ α * Wxx := by
    have h1 : (α / (4 * sr ^ 2)) * ((1 / 2 : ℝ) * Wx) ≤
        (α / (4 * sr ^ 2)) * ((1 / 2 : ℝ) * ((sr ^ 2 / 2) * Wxx)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2 (by norm_num)) (by positivity)
    have h2 : (α / (4 * sr ^ 2)) * ((1 / 2 : ℝ) * ((sr ^ 2 / 2) * Wxx)) = (α / 16) * Wxx := by
      field_simp [hsr2.ne']; ring
    nlinarith
  have hdiss_lam : lam * ((1 / 2 : ℝ) * W + (1 / 2 : ℝ) * Wx) ≤ lam * W + lam * Wx := by
    nlinarith
  have hmov : a₁ * deriv s t * stefanTargetV1 α lam s u t +
      deriv s t * ((lam * sr / (4 * α)) * Wx + a₂ * W) ≤
      a * deriv s t * stefanTargetV α lam s u ux t := by
    have hV1_nn : 0 ≤ stefanTargetV1 α lam s u t := by
      rw [stefanTargetV1_def]; positivity
    have hV2_nn : 0 ≤ stefanTargetV2 α lam s u ux t := by
      rw [stefanTargetV2_def]; positivity
    have ha_l : a₁ + 2 * a₂ ≤ a := le_max_left _ _
    have ha_r : lam * sr / (2 * α) ≤ a := le_max_right _ _
    have hlin : a₁ * stefanTargetV1 α lam s u t +
        ((lam * sr / (4 * α)) * Wx + a₂ * W) =
        (a₁ + 2 * a₂) * stefanTargetV1 α lam s u t +
          (lam * sr / (2 * α)) * stefanTargetV2 α lam s u ux t := by
      rw [stefanTargetV1_def, stefanTargetV2_def]; dsimp only [W, Wx]; ring
    have hmul : a₁ * stefanTargetV1 α lam s u t +
        ((lam * sr / (4 * α)) * Wx + a₂ * W) ≤
        a * (stefanTargetV1 α lam s u t + stefanTargetV2 α lam s u ux t) := by
      rw [hlin]
      exact (add_le_add (mul_le_mul_of_nonneg_right ha_l hV1_nn)
        (mul_le_mul_of_nonneg_right ha_r hV2_nn)).trans_eq (by ring)
    have hscal := mul_le_mul_of_nonneg_left hmul hd_nn
    rw [stefanTargetV_def]; linarith
  rw [hdV, stefanTargetV_def, stefanTargetV1_def, stefanTargetV2_def] at *
  dsimp only [w, wx, wxx, W, Wx, Wxx] at hb1 hb2 hdiss1 hdiss2 hdiss_lam hmov ⊢
  linarith

/-- Exponential decay of the total moving-boundary Lyapunov functional `stefanTargetV` at rate
`α / (4 s_r²) + λ`. -/
theorem stefanTargetV_exp_decay {α lam sr : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hsr_pos : 0 < sr) :
    ∃ a > 0, ∀ {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ},
      (∀ t ≥ 0, 0 < s t ∧ s t ≤ sr) → ContinuousOn s (Set.Ici 0) →
      (∀ t > 0, DifferentiableAt ℝ s t) → (∀ t > 0, 0 ≤ deriv s t) →
      IsStefanObserverError α lam s u ux uxx ut →
      ∀ t ≥ 0,
        stefanTargetV α lam s u ux t ≤
          Real.exp (a * sr) * stefanTargetV α lam s u ux 0 *
            Real.exp (-(α / (4 * sr ^ 2) + lam) * t) := by
  obtain ⟨a, ha_pos, hderiv⟩ := stefanTargetV_deriv_le (α := α) (lam := lam) (sr := sr)
    hα hlam hsr_pos
  refine ⟨a, ha_pos, fun {s u ux uxx ut} hs_bds hs_cont hs_diff hs_nonneg herr t ht ↦ ?_⟩
  have hV_cont := continuousOn_stefanTargetV (α := α) (lam := lam)
    (fun τ hτ ↦ (hs_bds τ hτ).1) hs_cont herr.u_cont herr.ux_cont
  have hV0_nn : 0 ≤ stefanTargetV α lam s u ux 0 := by
    rw [stefanTargetV_def, stefanTargetV1_def, stefanTargetV2_def]
    have hs0 := (hs_bds 0 le_rfl).1.le
    exact add_nonneg
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hs0 fun _ _ ↦ sq_nonneg _))
      (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hs0 fun _ _ ↦ sq_nonneg _))
  exact exp_decay_of_hasDerivAt_le_moving_bdd
    (V' := deriv (stefanTargetV α lam s u ux)) (s' := deriv s) ha_pos.le hV0_nn
    (hs_bds 0 le_rfl).1.le hV_cont hs_cont
    (fun τ hτ ↦ (stefanTargetV_hasDerivAt hα.ne' (fun τ hτ ↦ (hs_bds τ hτ).1)
      hs_cont hs_diff herr hτ).deriv ▸
      stefanTargetV_hasDerivAt hα.ne' (fun τ hτ ↦ (hs_bds τ hτ).1) hs_cont hs_diff herr hτ)
    (fun τ hτ ↦ (hs_diff τ hτ).hasDerivAt)
    (fun τ hτ ↦ hderiv (fun τ hτ ↦ (hs_bds τ hτ).1) hs_cont hs_diff herr hτ
      (hs_bds τ hτ.le).2 (hs_nonneg τ hτ))
    ht (hs_bds t ht).2

/-! ### 2. Exact `H¹` Norm Equivalence and Theorem 1 -/

private lemma exists_h1_kernel_bounds (α lam sr : ℝ) :
    ∃ C_p C_q C_qu : ℝ, 0 ≤ C_p ∧ 0 ≤ C_q ∧ 0 ≤ C_qu ∧
      (∀ u ∈ Set.Icc 0 sr, ∀ v ∈ Set.Icc 0 sr, |goursatKernel (lam / α) u v| ≤ C_p) ∧
      (∀ u ∈ Set.Icc 0 sr, ∀ v ∈ Set.Icc 0 sr, |goursatKernel (-(lam / α)) u v| ≤ C_q) ∧
      (∀ u ∈ Set.Icc 0 sr, ∀ v ∈ Set.Icc 0 sr, |goursatKernelDu (-(lam / α)) u v| ≤ C_qu) := by
  have hS : IsCompact (Set.Icc 0 sr ×ˢ Set.Icc 0 sr) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mp, hMp⟩ := hS.exists_bound_of_continuousOn
    (continuous_goursatKernel (lam / α)).continuousOn
  obtain ⟨Mq, hMq⟩ := hS.exists_bound_of_continuousOn
    (continuous_goursatKernel (-(lam / α))).continuousOn
  obtain ⟨Mqu, hMqu⟩ := hS.exists_bound_of_continuousOn
    (continuous_goursatKernelDu (-(lam / α))).continuousOn
  exact ⟨max Mp 0, max Mq 0, max Mqu 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun u hu v hv ↦ (Real.norm_eq_abs _ ▸ hMp (u, v) ⟨hu, hv⟩).trans (le_max_left _ _),
    fun u hu v hv ↦ (Real.norm_eq_abs _ ▸ hMq (u, v) ⟨hu, hv⟩).trans (le_max_left _ _),
    fun u hu v hv ↦ (Real.norm_eq_abs _ ▸ hMqu (u, v) ⟨hu, hv⟩).trans (le_max_left _ _)⟩

private lemma integral_sq_shift_du_le {α lam sr s C_qu : ℝ} {u : ℝ → ℝ}
    (hs0 : 0 ≤ s) (hsr : s ≤ sr) (hCqu : 0 ≤ C_qu)
    (hu : ContinuousOn u (Set.Icc 0 s))
    (hbqu : ∀ a ∈ Set.Icc 0 sr, ∀ b ∈ Set.Icc 0 sr, |goursatKernelDu (-(lam / α)) a b| ≤ C_qu) :
    ∫ x in (0 : ℝ)..s,
      (∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s - x) (s - y) * u y) ^ 2 ≤
      C_qu ^ 2 * sr ^ 2 * ∫ x in (0 : ℝ)..s, u x ^ 2 := by
  let K : ℝ → ℝ → ℝ := fun x y ↦ goursatKernelDu (-(lam / α)) (s - x) (s - y)
  have hsr_nn : 0 ≤ sr := hs0.trans hsr
  have hK_c : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) :=
    (continuous_goursatKernelDu _).comp
      ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
  have hKu_c : ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.2)
      (Set.Icc 0 s ×ˢ Set.Icc 0 s) :=
    hK_c.continuousOn.mul (hu.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hlhs_c : ContinuousOn (fun x ↦ (∫ y in (0 : ℝ)..x, K x y * u y) ^ 2) (Set.Icc 0 s) :=
    (continuousOn_integral_upper_param' (fun _ (hx : _ ∈ Set.Icc 0 s) ↦ hx.1) continuousOn_id
      (hKu_c.comp continuous_swap.continuousOn
        fun _ (hp : _ ∈ {q : ℝ × ℝ | q.2 ∈ Set.Icc 0 s ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2}) ↦
          ⟨hp.1, ⟨hp.2.1, hp.2.2.trans hp.1.2⟩⟩)).pow 2
  set U : ℝ := ∫ x in (0 : ℝ)..s, u x ^ 2
  have hU_nn : 0 ≤ U := intervalIntegral.integral_nonneg hs0 fun _ _ ↦ sq_nonneg _
  have hpt : ∀ x ∈ Set.Icc 0 s,
      (∫ y in (0 : ℝ)..x, K x y * u y) ^ 2 ≤ C_qu ^ 2 * sr * U := fun x hx ↦ by
    have hKx : ContinuousOn (fun y ↦ K x y) (Set.Icc 0 x) :=
      (hK_c.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hux : ContinuousOn u (Set.Icc 0 x) := hu.mono (Set.Icc_subset_Icc_right hx.2)
    have hcs := sq_integral_mul_le_mul_integral_sq hx.1 hKx hux
    have hk_int : ∫ y in (0 : ℝ)..x, K x y ^ 2 ≤ C_qu ^ 2 * sr := by
      have hle := intervalIntegral.integral_mono_on hx.1
        ((hKx.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.1)
        intervalIntegrable_const fun y hy ↦ by
          change K x y ^ 2 ≤ C_qu ^ 2
          rw [sq_le_sq, abs_of_nonneg hCqu]
          exact hbqu (s - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
            (s - y) ⟨by linarith [hy.2, hx.2], by linarith [hy.1]⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      simp only [Pi.pow_apply] at hle
      exact hle.trans (by nlinarith [hx.2, hsr, sq_nonneg C_qu])
    have hu_int : ∫ y in (0 : ℝ)..x, u y ^ 2 ≤ U := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hux.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.1)
        (((hu.pow 2).mono (Set.Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc
          (μ := volume) hx.2)
      simp only [Pi.pow_apply] at hsp
      have hnn : 0 ≤ ∫ y in x..s, u y ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
      dsimp only [U]; linarith
    exact hcs.trans (mul_le_mul hk_int hu_int
      (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _) (by positivity))
  have hle := intervalIntegral.integral_mono_on hs0
    (hlhs_c.intervalIntegrable_of_Icc (μ := volume) hs0) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_right hsr (by positivity)).trans_eq (by ring))

/-- Exact `H¹` norm equivalence between `stefanTargetV` and `stefanErrorH1Norm` for every
classical solution of `IsStefanObserverError` satisfying `0 < s(t) ≤ s_r`. -/
theorem stefanTargetV_equiv_stefanErrorH1Norm {α lam sr : ℝ}
    (hα : 0 < α) (hlam : 0 < lam) (hsr_pos : 0 < sr) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ},
        (∀ t ≥ 0, 0 < s t) → ContinuousOn s (Set.Ici 0) →
        IsStefanObserverError α lam s u ux uxx ut →
        ∀ t ≥ 0, s t ≤ sr →
          stefanTargetV α lam s u ux t ≤ C₁ * stefanErrorH1Norm s u ux t ∧
          stefanErrorH1Norm s u ux t ≤ C₂ * stefanTargetV α lam s u ux t := by
  obtain ⟨C_p, C_q, C_qu, hCp, hCq, hCqu, hbp, hbq, hbqu⟩ := exists_h1_kernel_bounds α lam sr
  set K_p : ℝ := 2 * (1 + C_p ^ 2 * sr ^ 2)
  set K_q : ℝ := 2 * (1 + C_q ^ 2 * sr ^ 2)
  set K_dx : ℝ := 4 * ((lam / (2 * α)) ^ 2 * sr ^ 2 + C_qu ^ 2 * sr ^ 2)
  set C₁ : ℝ := 1 + (1 / 2 : ℝ) * (K_q + K_dx)
  set C₂ : ℝ := 2 * (K_p + 2 + K_dx * K_p)
  refine ⟨C₁, C₂, by positivity, by positivity, fun {s u ux uxx ut} hs_pos hs_cont herr t ht hsr ↦
    ?_⟩
  have hs_p : 0 < s t := hs_pos t ht
  have hu_s := continuousOn_stefanSlice' ht le_rfl herr.u_cont
  have hux_s := continuousOn_stefanSlice' ht le_rfl herr.ux_cont
  have hw_s := continuousOn_stefanSlice' ht le_rfl
    (continuousOn_stefanTargetState (α := α) (lam := lam) hs_cont herr.u_cont)
  have hwx_s := continuousOn_stefanSlice' ht le_rfl
    (continuousOn_stefanTargetStateDx (α := α) (lam := lam) hs_cont herr.u_cont herr.ux_cont)
  set U : ℝ := ∫ x in (0 : ℝ)..s t, u x t ^ 2
  set Ux : ℝ := ∫ x in (0 : ℝ)..s t, ux x t ^ 2
  set W : ℝ := ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2
  set Wx : ℝ := ∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2
  have hU_nn : 0 ≤ U := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hUx_nn : 0 ≤ Ux := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hs_sq : s t ^ 2 ≤ sr ^ 2 := by nlinarith
  have hI_qu : ∫ x in (0 : ℝ)..s t, (∫ y in (0 : ℝ)..x,
      goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t) ^ 2 ≤
      C_qu ^ 2 * sr ^ 2 * U :=
    integral_sq_shift_du_le hs_p.le hsr hCqu hu_s hbqu
  have hKc : ∀ σ, Continuous (fun p : ℝ × ℝ ↦ goursatKernel σ (s t - p.1) (s t - p.2)) :=
    fun σ ↦ (continuous_goursatKernel σ).comp
      ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
  have hW_le : W ≤ K_q * U := by
    have hvol := integral_sq_volterra_lower_le hs_p.le hCq hu_s (hKc (-(lam / α))).continuousOn
      fun x hx y hy ↦ hbq (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have heq : W = ∫ x in (0 : ℝ)..s t, (u x t + ∫ y in (0 : ℝ)..x,
        goursatKernel (-(lam / α)) (s t - x) (s t - y) * u y t) ^ 2 :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [stefanTargetState_def]
    rw [heq]
    exact hvol.trans (mul_le_mul_of_nonneg_right (by dsimp only [K_q]; nlinarith [sq_nonneg C_q])
      hU_nn)
  have hU_le : U ≤ K_p * W := by
    have hvol := integral_sq_volterra_lower_le hs_p.le hCp hw_s (hKc (lam / α)).continuousOn
      fun x hx y hy ↦ hbp (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have heq : U = ∫ x in (0 : ℝ)..s t, (stefanTargetState α lam s u x t + ∫ y in (0 : ℝ)..x,
        goursatKernel (lam / α) (s t - x) (s t - y) * stefanTargetState α lam s u y t) ^ 2 :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hs_p.le] at hx; rw [stefanTargetState_inv hs_p.le hu_s hx]
    rw [heq]
    exact hvol.trans (mul_le_mul_of_nonneg_right (by dsimp only [K_p]; nlinarith [sq_nonneg C_p])
      hW_nn)
  have hI_qu_c : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x,
      goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t) (Set.Icc 0 (s t)) := by
    have hKdu : Continuous (fun p : ℝ × ℝ ↦
        goursatKernelDu (-(lam / α)) (s t - p.1) (s t - p.2)) :=
      (continuous_goursatKernelDu _).comp
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
    exact continuousOn_integral_upper_param' (fun _ hx ↦ hx.1) continuousOn_id
      ((hKdu.comp continuous_swap).continuousOn.mul (hu_s.comp continuousOn_fst
        fun _ (hp : _ ∈ {q : ℝ × ℝ | q.2 ∈ Set.Icc 0 (s t) ∧ 0 ≤ q.1 ∧ q.1 ≤ q.2}) ↦
          ⟨hp.2.1, hp.2.2.trans hp.1.2⟩))
  have hlin_c : ContinuousOn (fun x ↦ (lam / (2 * α)) * (s t - x) * u x t) (Set.Icc 0 (s t)) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).mul hu_s
  have hlin_int : ∫ x in (0 : ℝ)..s t, ((lam / (2 * α)) * (s t - x) * u x t) ^ 2 ≤
      (lam / (2 * α)) ^ 2 * sr ^ 2 * U := by
    have hle := intervalIntegral.integral_mono_on hs_p.le
      ((hlin_c.pow 2).intervalIntegrable_of_Icc (μ := volume) hs_p.le)
      (((continuousOn_const (c := (lam / (2 * α)) ^ 2 * sr ^ 2)).mul
        (hu_s.pow 2)).intervalIntegrable_of_Icc (μ := volume) hs_p.le)
      fun x hx ↦ by
        have hsx_sq : (s t - x) ^ 2 ≤ sr ^ 2 := by nlinarith [hx.1, hx.2]
        dsimp only [Pi.pow_apply, Pi.mul_apply]
        rw [show ((lam / (2 * α)) * (s t - x) * u x t) ^ 2 =
            (lam / (2 * α)) ^ 2 * (s t - x) ^ 2 * u x t ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsx_sq (sq_nonneg _))
          (sq_nonneg _)
    simp only [Pi.mul_apply, Pi.pow_apply] at hle
    rw [intervalIntegral.integral_const_mul] at hle
    exact hle
  have h_res_sq : ∫ x in (0 : ℝ)..s t,
      ((lam / (2 * α)) * (s t - x) * u x t + ∫ y in (0 : ℝ)..x,
        goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t) ^ 2 ≤
      (1 / 2 : ℝ) * K_dx * U := by
    have hi1 : IntervalIntegrable (fun x ↦ 2 * ((lam / (2 * α)) * (s t - x) * u x t) ^ 2)
        volume 0 (s t) := (continuousOn_const.mul (hlin_c.pow 2)).intervalIntegrable_of_Icc hs_p.le
    have hi2 : IntervalIntegrable (fun x ↦ 2 * (∫ y in (0 : ℝ)..x,
        goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t) ^ 2) volume 0 (s t) :=
      (continuousOn_const.mul (hI_qu_c.pow 2)).intervalIntegrable_of_Icc hs_p.le
    have hle := intervalIntegral.integral_mono_on hs_p.le
      (((hlin_c.add hI_qu_c).pow 2).intervalIntegrable_of_Icc hs_p.le) (hi1.add hi2) fun x _ ↦
        by
          dsimp only [Pi.pow_apply, Pi.add_apply]
          nlinarith [sq_nonneg ((lam / (2 * α)) * (s t - x) * u x t -
            ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t)]
    simp only [Pi.pow_apply, Pi.add_apply] at hle
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hle
    dsimp only [K_dx]; linarith
  have hWx_le : Wx ≤ 2 * Ux + K_dx * U := by
    have hi1 : IntervalIntegrable (fun x ↦ 2 * ux x t ^ 2) volume 0 (s t) :=
      (continuousOn_const.mul (hux_s.pow 2)).intervalIntegrable_of_Icc hs_p.le
    have hi2 : IntervalIntegrable (fun x ↦ 2 * ((lam / (2 * α)) * (s t - x) * u x t +
        ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t) ^ 2)
        volume 0 (s t) :=
      (continuousOn_const.mul ((hlin_c.add hI_qu_c).pow 2)).intervalIntegrable_of_Icc hs_p.le
    have hle := intervalIntegral.integral_mono_on hs_p.le
      ((hwx_s.pow 2).intervalIntegrable_of_Icc hs_p.le) (hi1.add hi2) fun x _ ↦ by
        dsimp only [Pi.pow_apply]
        rw [stefanTargetStateDx_def]
        nlinarith [sq_nonneg (ux x t + ((lam / (2 * α)) * (s t - x) * u x t +
          ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t))]
    simp only [Pi.pow_apply] at hle
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hle
    dsimp only [Wx, Ux]; linarith
  have hUx_le : Ux ≤ 2 * Wx + K_dx * U := by
    have hi1 : IntervalIntegrable (fun x ↦ 2 * stefanTargetStateDx α lam s u ux x t ^ 2)
        volume 0 (s t) := (continuousOn_const.mul (hwx_s.pow 2)).intervalIntegrable_of_Icc hs_p.le
    have hi2 : IntervalIntegrable (fun x ↦ 2 * ((lam / (2 * α)) * (s t - x) * u x t +
        ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t) ^ 2)
        volume 0 (s t) :=
      (continuousOn_const.mul ((hlin_c.add hI_qu_c).pow 2)).intervalIntegrable_of_Icc hs_p.le
    have hle := intervalIntegral.integral_mono_on hs_p.le
      ((hux_s.pow 2).intervalIntegrable_of_Icc hs_p.le) (hi1.add hi2) fun x _ ↦ by
        dsimp only [Pi.pow_apply]
        have hid : ux x t = stefanTargetStateDx α lam s u ux x t +
            ((lam / (2 * α)) * (s t - x) * u x t +
              ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t) := by
          rw [stefanTargetStateDx_def]; ring
        rw [hid]
        nlinarith [sq_nonneg (stefanTargetStateDx α lam s u ux x t -
          ((lam / (2 * α)) * (s t - x) * u x t +
            ∫ y in (0 : ℝ)..x, goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t))]
    simp only [Pi.pow_apply] at hle
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hle
    dsimp only [Ux, Wx]; linarith
  have hKq_nn : 0 ≤ K_q := by dsimp only [K_q]; positivity
  have hKdx_nn : 0 ≤ K_dx := by dsimp only [K_dx]; positivity
  have hKp_nn : 0 ≤ K_p := by dsimp only [K_p]; positivity
  have hWx_nn : 0 ≤ Wx := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  constructor
  · rw [stefanTargetV_def, stefanTargetV1_def, stefanTargetV2_def, stefanErrorH1Norm_def]
    change (1 / 2 : ℝ) * W + (1 / 2 : ℝ) * Wx ≤ C₁ * (U + Ux)
    have hC1_eq : C₁ * (U + Ux) =
        ((1 / 2 : ℝ) * (K_q * U) + (1 / 2 : ℝ) * (K_dx * U) + Ux) +
          U + (1 / 2 : ℝ) * (K_q + K_dx) * Ux := by
      dsimp only [C₁]; ring
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * (K_q + K_dx) * Ux :=
      mul_nonneg (by positivity) hUx_nn
    linarith only [hW_le, hWx_le, hU_nn, hnonneg, hC1_eq]
  · rw [stefanErrorH1Norm_def, stefanTargetV_def, stefanTargetV1_def, stefanTargetV2_def]
    change U + Ux ≤ C₂ * ((1 / 2 : ℝ) * W + (1 / 2 : ℝ) * Wx)
    have hKdxU : K_dx * U ≤ K_dx * (K_p * W) := mul_le_mul_of_nonneg_left hU_le hKdx_nn
    have hW_tail : 0 ≤ 2 * W := by linarith only [hW_nn]
    have hWx_tail : 0 ≤ (K_p + K_dx * K_p) * Wx := mul_nonneg (by positivity) hWx_nn
    have hC2_eq : C₂ * ((1 / 2 : ℝ) * W + (1 / 2 : ℝ) * Wx) =
        (K_p * W + K_dx * (K_p * W) + 2 * W) + (2 * Wx + (K_p + K_dx * K_p) * Wx) := by
      dsimp only [C₂]; ring
    linarith only [hU_le, hUx_le, hKdxU, hW_tail, hWx_tail, hC2_eq]

/-- Exponential stability of the Stefan estimation error system:
for positive `(α, λ, s_r)`, there exists a uniform constant `M > 0` such that every classical
`C^{2,1}` solution of `IsStefanObserverError` with `0 < s(t) ≤ s_r` and `s'(t) ≥ 0` satisfies
`‖u(·, t)‖_{H¹(0, s(t))}^2 ≤ M ‖u(·, 0)‖_{H¹(0, s(0))}^2 exp(-(α/(4 s_r²) + λ) t)`. -/
theorem theorem1_stefan_observer_exp_stable
    {α lam sr : ℝ} (hα : 0 < α) (hlam : 0 < lam) (hsr_pos : 0 < sr) :
    ∃ M > 0, ∀ {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ},
      (∀ t ≥ 0, 0 < s t ∧ s t ≤ sr) →
      ContinuousOn s (Set.Ici 0) →
      (∀ t > 0, DifferentiableAt ℝ s t) →
      (∀ t > 0, 0 ≤ deriv s t) →
      IsStefanObserverError α lam s u ux uxx ut →
      ∀ t ≥ 0,
        stefanErrorH1Norm s u ux t ≤
          M * stefanErrorH1Norm s u ux 0 * Real.exp (-(α / (4 * sr ^ 2) + lam) * t) := by
  obtain ⟨a, ha_pos, hV_decay⟩ := stefanTargetV_exp_decay (α := α) (lam := lam) (sr := sr)
    hα hlam hsr_pos
  obtain ⟨C₁, C₂, hC₁, hC₂, hequiv⟩ := stefanTargetV_equiv_stefanErrorH1Norm
    (α := α) (lam := lam) (sr := sr) hα hlam hsr_pos
  set M : ℝ := C₁ * C₂ * Real.exp (a * sr)
  refine ⟨M, by positivity, fun {s u ux uxx ut} hs_bds hs_cont hs_diff hs_nonneg herr t ht ↦ ?_⟩
  have hup := (hequiv (fun τ hτ ↦ (hs_bds τ hτ).1) hs_cont herr 0 le_rfl (hs_bds 0 le_rfl).2).1
  have hlo := (hequiv (fun τ hτ ↦ (hs_bds τ hτ).1) hs_cont herr t ht (hs_bds t ht).2).2
  have hdec := hV_decay hs_bds hs_cont hs_diff hs_nonneg herr t ht
  have hexp_pos : 0 ≤ Real.exp (-(α / (4 * sr ^ 2) + lam) * t) := (Real.exp_pos _).le
  calc stefanErrorH1Norm s u ux t
      ≤ C₂ * stefanTargetV α lam s u ux t := hlo
    _ ≤ C₂ * (Real.exp (a * sr) * stefanTargetV α lam s u ux 0 *
          Real.exp (-(α / (4 * sr ^ 2) + lam) * t)) :=
        mul_le_mul_of_nonneg_left hdec hC₂.le
    _ ≤ C₂ * (Real.exp (a * sr) * (C₁ * stefanErrorH1Norm s u ux 0) *
          Real.exp (-(α / (4 * sr ^ 2) + lam) * t)) := by
        gcongr
    _ = M * stefanErrorH1Norm s u ux 0 * Real.exp (-(α / (4 * sr ^ 2) + lam) * t) := by
        dsimp only [M]; ring

/-- Theorem 1: for any classical Stefan plant
`IsOnePhaseStefanSolution` driven by a piecewise continuous wall heat flux `qc` satisfying the model
validity conditions `T ≥ Tm` (`SatisfiesTempValidity`) and `0 < s(t) < L`
(`SatisfiesInterfaceValidity L s`), and any moving-boundary backstepping observer `That`
(`IsStefanObserver`) with classical `C^{2,1}` estimation error `u = T - That`, the spatial `H¹`
estimation error `‖T(·, t) - T̂(·, t)‖_{H¹(0, s(t))}^2` decays exponentially at rate
`α / (4 L²) + λ` for all `t ≥ 0`. -/
theorem theorem1_stefan_observer_exp_stable_of_plant
    {α β k L lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hk : k ≠ 0) (hL : 0 < L) (hlam : 0 < lam) :
    ∃ M > 0, ∀ {Tm s₀ : ℝ} {T₀ qc s : ℝ → ℝ} {T That ux uxx ut : ℝ → ℝ → ℝ},
      IsOnePhaseStefanSolution α β k Tm s₀ T₀ qc T s →
      IsStefanObserver α k Tm lam qc T s That →
      IsPiecewiseContinuousOnIci qc →
      SatisfiesTempValidity Tm T s →
      SatisfiesInterfaceValidity L s →
      ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (stefanClosedDomain s) →
      ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (stefanClosedDomain s) →
      ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (stefanClosedDomain s) →
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun y ↦ T y t - That y t) (ux x t) x) →
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun y ↦ ux y t) (uxx x t) x) →
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ T x τ - That x τ) (ut x t) t) →
      (∃ uxt : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ uxt p.1 p.2) (stefanClosedDomain s) ∧
        ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ ux x τ) (uxt x t) t) →
      ∀ t ≥ 0,
        stefanErrorH1Norm s (fun x t ↦ T x t - That x t) ux t ≤
          M * stefanErrorH1Norm s (fun x t ↦ T x t - That x t) ux 0 *
            Real.exp (-(α / (4 * L ^ 2) + lam) * t) := by
  obtain ⟨M, hM_pos, hstab⟩ := theorem1_stefan_observer_exp_stable
    (α := α) (lam := lam) (sr := L) hα hlam hL
  refine ⟨M, hM_pos, fun {Tm s₀ T₀ qc s T That ux uxx ut} hsol hobs hqc htemp hvalid
      hux_cont huxx_cont hut_cont h_ux h_uxx h_ut h_uxt t ht ↦ ?_⟩
  have herr := isStefanObserverError_sub hk hsol hobs hqc hux_cont huxx_cont hut_cont
    h_ux h_uxx h_ut h_uxt
  rw [satisfiesTempValidity_iff] at htemp
  rw [satisfiesInterfaceValidity_iff] at hvalid
  have hs_bds : ∀ τ ≥ 0, 0 < s τ ∧ s τ ≤ L := fun τ hτ ↦ by
    refine ⟨hsol.s_pos hτ, ?_⟩
    rcases hτ.eq_or_lt with rfl | hτ_pos
    · have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
      have htend : Tendsto s (𝓝[>] 0) (𝓝 (s 0)) :=
        (hsol.continuousOn_s.continuousWithinAt le_rfl).mono_left
          (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
      exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun u hu ↦
        (hvalid u hu).2.le)
    · exact (hvalid τ hτ_pos).2.le
  have hs_nonneg : ∀ τ > 0, 0 ≤ deriv s τ := fun τ hτ ↦ by
    obtain ⟨Tx, _, _, _, _, _, _, _, hstefan, _⟩ := hsol.exists_derivatives
    have hsτ_pos : 0 < s τ := hsol.s_pos hτ.le
    have hT_ge : ∀ x ∈ Set.Icc 0 (s τ), Tm ≤ T x τ := fun x hx ↦ by
      have hne : (𝓝[Set.Ioo 0 (s τ)] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hsτ_pos.ne]; exact hx)
      exact ge_of_tendsto (((hsol.continuousOn_T_slice hτ.le).continuousWithinAt hx).mono_left
        (nhdsWithin_mono x Set.Ioo_subset_Icc_self))
        (eventually_nhdsWithin_of_forall fun y hy ↦ htemp τ hτ y hy)
    have hIcc_mem : Set.Icc 0 (s τ) ∈ nhdsWithin (s τ) (Set.Iic (s τ)) :=
      mem_of_superset (Ioc_mem_nhdsLE hsτ_pos) Set.Ioc_subset_Icc_self
    have hslope : Tendsto (slope (fun x ↦ T x τ) (s τ)) (𝓝[<] (s τ)) (𝓝 (Tx (s τ) τ)) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
        ((hstefan τ hτ.le).1.mono_of_mem_nhdsWithin hIcc_mem)
      have hset : Set.Iic (s τ) \ {s τ} = Set.Iio (s τ) := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff, Set.mem_Iio]
        exact ⟨fun h ↦ lt_of_le_of_ne h.1 h.2, fun h ↦ ⟨h.le, ne_of_lt h⟩⟩
      rwa [hset] at h1
    have hev : ∀ᶠ x in 𝓝[<] (s τ), slope (fun x ↦ T x τ) (s τ) x ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsLT hsτ_pos] with x hx
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (by rw [hsol.interface_eq hτ.le]; exact hT_ge x ⟨hx.1.le, hx.2.le⟩))
        (sub_neg.mpr hx.2).le
    have hTx_le : Tx (s τ) τ ≤ 0 := le_of_tendsto hslope hev
    rw [((hstefan τ hτ.le).2.hasDerivAt (Ici_mem_nhds hτ)).deriv]
    nlinarith
  exact hstab hs_bds hsol.continuousOn_s (fun _ hτ ↦ (hsol.hasDerivAt_s hτ).differentiableAt)
    hs_nonneg herr t ht

/-! ### 3. Joint Non-Vacuity Witness (Stationary Eigenmode) -/

private lemma stefan_integral_mul_deriv_sub {a b : ℝ} (hab : a ≤ b) {f f' g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (hg' : ContinuousOn g' (Set.Icc a b))
    (hdf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hdg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) :
    ∫ x in a..b, f x * g' x = f b * g b - f a * g a - ∫ x in a..b, f' x * g x := by
  have hi1 : IntervalIntegrable (fun x ↦ f' x * g x) volume a b :=
    (hf'.mul hg).intervalIntegrable_of_Icc (μ := volume) hab
  have hi2 : IntervalIntegrable (fun x ↦ f x * g' x) volume a b :=
    (hf.mul hg').intervalIntegrable_of_Icc (μ := volume) hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf.mul hg)
    (fun x hx ↦ (hdf x hx).fun_mul (hdg x hx)) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc; simp only [Pi.mul_apply] at hftc; linarith

private lemma stefan_hasDerivAt_shifted_volterra {s₀ x₀ : ℝ}
    {K Ku : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hKu : Continuous (fun p : ℝ × ℝ ↦ Ku p.1 p.2))
    (hdK : ∀ u v, HasDerivAt (fun ξ ↦ K ξ v) (Ku u v) u) (hf : Continuous f) :
    HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, K (s₀ - x) (s₀ - y) * f y)
      (K (s₀ - x₀) (s₀ - x₀) * f x₀ - ∫ y in (0 : ℝ)..x₀, Ku (s₀ - x₀) (s₀ - y) * f y) x₀ := by
  let G : ℝ → ℝ → ℝ := fun x y ↦ K (s₀ - x) (s₀ - y) * f y
  let Gx : ℝ → ℝ → ℝ := fun x y ↦ -Ku (s₀ - x) (s₀ - y) * f y
  have hshift : Continuous (fun p : ℝ × ℝ ↦ (s₀ - p.1, s₀ - p.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  have hG : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) :=
    (hK.comp hshift).mul (hf.comp continuous_snd)
  have hGx : Continuous (fun p : ℝ × ℝ ↦ Gx p.1 p.2) :=
    (hKu.comp hshift).neg.mul (hf.comp continuous_snd)
  have hd : ∀ x y, HasDerivAt (fun ξ ↦ G ξ y) (Gx x y) x := fun x y ↦
    (((hdK (s₀ - x) (s₀ - y)).comp x ((hasDerivAt_id' x).const_sub s₀)).mul_const (f y)
      ).congr_deriv (by simp only [Gx]; ring)
  set a : ℝ := min (x₀ - 2) (-1)
  have hsub :=
    (hasDerivAt_integral_upper_self (a := a) (x₀ := x₀) (δ := 1) one_pos
      (by dsimp only [a]; linarith [min_le_left (x₀ - 2) (-1)]) hG.continuousOn hGx.continuousOn
      (fun x y _ _ _ ↦ hd x y)).fun_sub
    (hasDerivAt_integral_param_const (a := a) (b := 0) (t₀ := x₀) (δ := 1)
      (by dsimp only [a]; linarith [min_le_right (x₀ - 2) (-1)]) one_pos
      (hG.comp continuous_swap).continuousOn (hGx.comp continuous_swap).continuousOn
      (fun y _ x _ ↦ hd x y))
  have hIntG : ∀ x u v : ℝ, IntervalIntegrable (fun y ↦ G x y) volume u v := fun x u v ↦
    (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u v
  have hIntGx : ∀ x u v : ℝ, IntervalIntegrable (fun y ↦ Gx x y) volume u v := fun x u v ↦
    (hGx.comp (continuous_const.prodMk continuous_id)).intervalIntegrable u v
  rw [show (fun x ↦ (∫ y in a..x, G x y) - ∫ y in a..0, G x y) =
      fun x ↦ ∫ y in (0 : ℝ)..x, G x y from funext fun x ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hIntG x a 0)
      (hIntG x 0 x)]; ring] at hsub
  refine hsub.congr_deriv ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hIntGx x₀ a 0) (hIntGx x₀ 0 x₀)]
  simp only [G, Gx, neg_mul, intervalIntegral.integral_neg]; ring

/-- Joint stationary eigenmode non-vacuity witness for
`theorem1_stefan_observer_exp_stable_of_plant`: on `(α, k, β, L, lam) = (1, 1, 1, 2, 1)` with
stationary plant `(T ≡ 0, s ≡ 1, T₀ ≡ 0, qc ≡ 0, Tm = 0)` and nontrivial observer
`That(x, t) = -exp(-μ t) ψ(x)`, all hypotheses of `theorem1_stefan_observer_exp_stable_of_plant`
hold jointly and the initial `H¹` estimation error is strictly positive. -/
theorem exists_nontrivial_stefan_plant_and_observer :
    ∃ (T₀ qc s : ℝ → ℝ) (T That ux uxx ut : ℝ → ℝ → ℝ),
      IsOnePhaseStefanSolution 1 1 1 0 1 T₀ qc T s ∧
      IsStefanObserver 1 1 0 1 qc T s That ∧
      IsPiecewiseContinuousOnIci qc ∧
      SatisfiesTempValidity 0 T s ∧
      SatisfiesInterfaceValidity 2 s ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (stefanClosedDomain s) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (stefanClosedDomain s) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ ut p.1 p.2) (stefanClosedDomain s) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun y ↦ T y t - That y t) (ux x t) x) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun y ↦ ux y t) (uxx x t) x) ∧
      (∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ T x τ - That x τ) (ut x t) t) ∧
      (∃ uxt : ℝ → ℝ → ℝ, ContinuousOn (fun p : ℝ × ℝ ↦ uxt p.1 p.2) (stefanClosedDomain s) ∧
        ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ ux x τ) (uxt x t) t) ∧
      0 < stefanErrorH1Norm s (fun x t ↦ T x t - That x t) ux 0 := by
  set kw : ℝ := Real.pi / 2
  set μ : ℝ := kw ^ 2 + 1
  let φ : ℝ → ℝ := fun x ↦ Real.cos (kw * x)
  let φ' : ℝ → ℝ := fun x ↦ -kw * Real.sin (kw * x)
  let φ'' : ℝ → ℝ := fun x ↦ -(kw ^ 2) * Real.cos (kw * x)
  let ψ : ℝ → ℝ := fun x ↦ φ x + ∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ y
  let ψ' : ℝ → ℝ := fun x ↦ φ' x + goursatKernel 1 (1 - x) (1 - x) * φ x -
    ∫ y in (0 : ℝ)..x, goursatKernelDu 1 (1 - x) (1 - y) * φ y
  let ψ'' : ℝ → ℝ := fun x ↦ φ'' x + (-(1 / 2 : ℝ) - goursatKernelDu 1 (1 - x) (1 - x)) * φ x +
    goursatKernel 1 (1 - x) (1 - x) * φ' x +
    ∫ y in (0 : ℝ)..x, goursatKernelDuu 1 (1 - x) (1 - y) * φ y
  have hφ_c : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hφ'_c : Continuous φ' :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hφ_d : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦
    ((Real.hasDerivAt_cos (kw * x)).comp x ((hasDerivAt_id' x).const_mul kw)).congr_deriv
      (by simp only [φ']; ring)
  have hφ'_d : ∀ x, HasDerivAt φ' (φ'' x) x := fun x ↦
    (((Real.hasDerivAt_sin (kw * x)).comp x ((hasDerivAt_id' x).const_mul kw)).const_mul
      (-kw)).congr_deriv (by simp only [φ'']; ring)
  have hψ_d : ∀ x, HasDerivAt ψ (ψ' x) x := fun x ↦
    ((hφ_d x).add (stefan_hasDerivAt_shifted_volterra (s₀ := 1)
      (continuous_goursatKernel 1) (continuous_goursatKernelDu 1)
      (hasDerivAt_goursatKernel_fst 1) hφ_c)).congr_deriv (by simp only [ψ']; ring)
  have hψ'_d : ∀ x, HasDerivAt ψ' (ψ'' x) x := fun x ↦ by
    have hdiag : HasDerivAt (fun ξ ↦ goursatKernel 1 (1 - ξ) (1 - ξ)) (-(1 / 2 : ℝ)) x := by
      rw [show (fun ξ ↦ goursatKernel 1 (1 - ξ) (1 - ξ)) = fun ξ ↦ (1 / 2 : ℝ) * (1 - ξ) from
        funext fun ξ ↦ goursatKernel_diag 1 (1 - ξ)]
      exact (((hasDerivAt_id' x).const_sub 1).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    exact (((hφ'_d x).add (hdiag.fun_mul (hφ_d x))).sub
      (stefan_hasDerivAt_shifted_volterra (s₀ := 1) (continuous_goursatKernelDu 1)
        (continuous_goursatKernelDuu 1) (hasDerivAt_goursatKernelDu_fst 1) hφ_c)).congr_deriv
      (by simp only [ψ'']; ring)
  have hψ_c : Continuous ψ := continuous_iff_continuousAt.mpr fun x ↦ (hψ_d x).continuousAt
  have hψ'_c : Continuous ψ' := continuous_iff_continuousAt.mpr fun x ↦ (hψ'_d x).continuousAt
  have hψ''_c : Continuous ψ'' := by
    have hshift : Continuous (fun p : ℝ × ℝ ↦ (1 - p.1, 1 - p.2)) :=
      (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
    have hdiagK : Continuous (fun x ↦ goursatKernel 1 (1 - x) (1 - x)) :=
      (continuous_goursatKernel 1).comp
        ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))
    have hdiagDu : Continuous (fun x ↦ goursatKernelDu 1 (1 - x) (1 - x)) :=
      (continuous_goursatKernelDu 1).comp
        ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))
    have hφ''_c : Continuous φ'' :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hint : Continuous (fun x ↦ ∫ y in (0 : ℝ)..x,
        goursatKernelDuu 1 (1 - x) (1 - y) * φ y) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (((continuous_goursatKernelDuu 1).comp hshift).mul (hφ_c.comp continuous_snd))
        continuous_id
    exact (((hφ''_c.add ((continuous_const.sub hdiagDu).mul hφ_c)).add (hdiagK.mul hφ'_c)).add
      hint)
  have hψ0 : ψ 0 = 1 := by simp [ψ, φ]
  have hψ1 : ψ 1 = 0 := by
    simp only [ψ, φ, kw, mul_one, Real.cos_pi_div_two, sub_self, zero_add]
    rw [show (fun y ↦ goursatKernel 1 0 (1 - y) * Real.cos (Real.pi / 2 * y)) = fun _ ↦ 0 from
      funext fun y ↦ by rw [goursatKernel_zero_left, zero_mul], intervalIntegral.integral_zero]
  have hψ'0 : ψ' 0 = (1 / 2 : ℝ) * ψ 0 := by
    simp only [ψ', ψ, φ', φ, sub_zero, intervalIntegral.integral_same, add_zero, mul_zero,
      Real.sin_zero, Real.cos_zero, mul_one, zero_add, goursatKernel_diag]
  have hψ_ode : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      ψ'' x - goursatKernelDv 1 (1 - x) 1 * ψ 0 = -μ * ψ x := fun x hx ↦ by
    have hK_snd : ∀ {K : ℝ → ℝ → ℝ}, Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2) →
        Continuous (fun y ↦ K (1 - x) (1 - y)) :=
      fun hK ↦ hK.comp (continuous_const.prodMk (continuous_const.sub continuous_id))
    have h1 := stefan_integral_mul_deriv_sub hx.1
      (hK_snd (continuous_goursatKernel 1)).continuousOn
      (hK_snd (continuous_goursatKernelDv 1)).neg.continuousOn hφ'_c.continuousOn
      (continuous_const.mul hφ_c).continuousOn
      (fun y _ ↦ ((hasDerivAt_goursatKernel_snd 1 (1 - x) (1 - y)).comp y
        ((hasDerivAt_id' y).const_sub 1)).congr_deriv (by simp only [Pi.neg_apply]; ring))
      (fun y _ ↦ hφ'_d y)
    have h2 := stefan_integral_mul_deriv_sub hx.1
      (hK_snd (continuous_goursatKernelDv 1)).continuousOn
      (hK_snd (continuous_goursatKernelDvv 1)).neg.continuousOn hφ_c.continuousOn
      hφ'_c.continuousOn
      (fun y _ ↦ ((hasDerivAt_goursatKernelDv_snd 1 (1 - x) (1 - y)).comp y
        ((hasDerivAt_id' y).const_sub 1)).congr_deriv (by simp only [Pi.neg_apply]; ring))
      (fun y _ ↦ hφ_d y)
    have hφ''_eq : ∀ y, φ'' y = -(kw ^ 2) * φ y := fun _ ↦ rfl
    have hibp : ∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ'' y =
        goursatKernel 1 (1 - x) (1 - x) * φ' x - goursatKernel 1 (1 - x) 1 * φ' 0 +
          goursatKernelDv 1 (1 - x) (1 - x) * φ x - goursatKernelDv 1 (1 - x) 1 * φ 0 +
          ∫ y in (0 : ℝ)..x, goursatKernelDvv 1 (1 - x) (1 - y) * φ y := by
      rw [show (∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ'' y) =
          ∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * (-(kw ^ 2) * φ y) from
        intervalIntegral.integral_congr fun y _ ↦ by rw [hφ''_eq y]]
      simp only [sub_zero, Pi.neg_apply, Pi.mul_apply, neg_mul, mul_neg,
        intervalIntegral.integral_neg] at h1 h2 ⊢
      linarith
    have hi1 : IntervalIntegrable (fun y ↦ goursatKernelDuu 1 (1 - x) (1 - y) * φ y)
        volume 0 x :=
      ((hK_snd (continuous_goursatKernelDuu 1)).continuousOn.mul
        hφ_c.continuousOn).intervalIntegrable_of_Icc hx.1
    have hi2 : IntervalIntegrable (fun y ↦ goursatKernelDvv 1 (1 - x) (1 - y) * φ y)
        volume 0 x :=
      ((hK_snd (continuous_goursatKernelDvv 1)).continuousOn.mul
        hφ_c.continuousOn).intervalIntegrable_of_Icc hx.1
    have hgoursat : (∫ y in (0 : ℝ)..x, goursatKernelDuu 1 (1 - x) (1 - y) * φ y) -
        (∫ y in (0 : ℝ)..x, goursatKernelDvv 1 (1 - x) (1 - y) * φ y) =
        -∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ y := by
      rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      linear_combination φ y * goursatKernel_goursat_pde 1 (1 - x) (1 - y)
    have hφ''_int : ∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ'' y =
        -(kw ^ 2) * ∫ y in (0 : ℝ)..x, goursatKernel 1 (1 - x) (1 - y) * φ y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by rw [hφ''_eq y]; ring
    have hφ0 : φ 0 = 1 := by simp [φ]
    have hφ'0 : φ' 0 = 0 := by simp [φ']
    rw [hψ0]
    simp only [ψ, ψ'', μ]
    rw [hφ''_eq x]
    rw [hφ0] at hibp
    linear_combination -hibp + hφ''_int + hgoursat -
      φ x * goursatKernelDu_add_Dv_diag 1 (1 - x) + goursatKernel 1 (1 - x) 1 * hφ'0
  let s : ℝ → ℝ := fun _ ↦ 1
  let qc : ℝ → ℝ := fun _ ↦ 0
  let T₀ : ℝ → ℝ := fun _ ↦ 0
  let T : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let That : ℝ → ℝ → ℝ := fun x t ↦ -Real.exp (-μ * t) * ψ x
  let ux : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * ψ' x
  let uxx : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * ψ'' x
  let ut : ℝ → ℝ → ℝ := fun x t ↦ -μ * Real.exp (-μ * t) * ψ x
  let uxt : ℝ → ℝ → ℝ := fun x t ↦ -μ * Real.exp (-μ * t) * ψ' x
  have hexp_c : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-μ * p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd)
  have hobs : IsStefanObserver 1 1 0 1 qc T s That :=
    { temp_cont := (hexp_c.neg.mul (hψ_c.comp continuous_fst)).continuousOn
      melting_bc := fun t _ ↦ by simp only [That, s, hψ1, mul_zero]
      observer_pde := fun t _ x hx ↦ by
        have hd1 : HasDerivAt (fun y ↦ That y t) (-Real.exp (-μ * t) * ψ' x) x :=
          ((hψ_d x).const_mul (-Real.exp (-μ * t))).congr_deriv (by ring)
        have hderiv_eq : deriv (fun y ↦ That y t) = fun y ↦ -Real.exp (-μ * t) * ψ' y :=
          funext fun y ↦ ((hψ_d y).const_mul (-Real.exp (-μ * t))).deriv
        have hd2 : HasDerivAt (deriv (fun y ↦ That y t)) (-Real.exp (-μ * t) * ψ'' x) x := by
          rw [hderiv_eq]; exact (hψ'_d x).const_mul _
        have hdt : HasDerivAt (fun τ ↦ That x τ) (μ * Real.exp (-μ * t) * ψ x) t :=
          (((((hasDerivAt_id' t).const_mul (-μ)).exp).mul_const
            (ψ x)).neg.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
              simp only [That, Pi.neg_apply]; ring)).congr_deriv (by ring)
        refine ⟨hd1.differentiableAt, hd2.differentiableAt, hdt.congr_deriv ?_⟩
        rw [hd2.deriv]
        have hp1 : stefanObserverGainP1 1 1 x 1 = goursatKernelDv 1 (1 - x) 1 := by
          rw [stefanObserverGainP1_def, goursatKernelDv_def,
            show (1 : ℝ) ^ 2 - (x - 1) ^ 2 = 1 ^ 2 - (1 - x) ^ 2 by ring]; simp
        have hode := hψ_ode x ⟨hx.1.le, hx.2.le⟩
        have hψ''_eq : ψ'' x = -μ * ψ x + goursatKernelDv 1 (1 - x) 1 * ψ 0 := by
          linarith only [hode]
        simp only [T, That, s, zero_sub, hp1]
        rw [hψ''_eq, hψ0]; ring
      observer_bc := fun t _ _ ↦ by
        have hd : HasDerivAt (fun x ↦ That x t) (-Real.exp (-μ * t) * ψ' 0) 0 :=
          ((hψ_d 0).const_mul (-Real.exp (-μ * t))).congr_deriv (by ring)
        refine hd.hasDerivWithinAt.congr_deriv ?_
        simp only [qc, neg_zero, zero_div, zero_add, stefanObserverGainP2_def, T, That, s, hψ'0]
        ring }
  have henergy : 0 < stefanErrorH1Norm s (fun x t ↦ T x t - That x t) ux 0 := by
    rw [stefanErrorH1Norm_def]
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..s 0, ux x 0 ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    have hint_eq : ∫ x in (0 : ℝ)..s 0, (T x 0 - That x 0) ^ 2 = ∫ x in (0 : ℝ)..1, ψ x ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by
        simp only [T, That, mul_zero, Real.exp_zero, neg_one_mul, zero_sub, neg_neg]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hψ_c.continuousAt (1 / 2) (by norm_num)
    set b := min (1 : ℝ) (δ / 2)
    have hb_pos : 0 < b := lt_min one_pos (half_pos hδ_pos)
    have hb_le : b ≤ 1 := min_le_left _ _
    have hψ2_c : Continuous (fun x ↦ ψ x ^ 2) := hψ_c.pow 2
    have hlo : ∫ x in (0 : ℝ)..b, (1 / 4 : ℝ) ≤ ∫ x in (0 : ℝ)..b, ψ x ^ 2 :=
      intervalIntegral.integral_mono_on hb_pos.le intervalIntegrable_const
        (hψ2_c.intervalIntegrable 0 b) fun x hx ↦ by
          have hcl := hδ (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
            exact lt_of_le_of_lt hx.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)))
          rw [hψ0, Real.dist_eq, abs_lt] at hcl; nlinarith
    have htail : 0 ≤ ∫ x in b..1, ψ x ^ 2 :=
      intervalIntegral.integral_nonneg hb_le fun _ _ ↦ sq_nonneg _
    have hsp := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hψ2_c.intervalIntegrable 0 b) (hψ2_c.intervalIntegrable b 1)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlo
    rw [hint_eq]; linarith
  refine ⟨T₀, qc, s, T, That, ux, uxx, ut, isOnePhaseStefanSolution_stationary 1 1 1 0 one_pos,
    hobs,
    isPiecewiseContinuousOnIci_const 0,
    satisfiesTempValidity_iff.mpr fun _ _ _ _ ↦ le_rfl,
    satisfiesInterfaceValidity_iff.mpr fun _ _ ↦ ⟨one_pos, one_lt_two⟩,
    (hexp_c.mul (hψ'_c.comp continuous_fst)).continuousOn,
    (hexp_c.mul (hψ''_c.comp continuous_fst)).continuousOn,
    ((continuous_const.mul hexp_c).mul (hψ_c.comp continuous_fst)).continuousOn,
    fun t _ x _ ↦ ((hψ_d x).const_mul (Real.exp (-μ * t))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by simp only [T, That]; ring),
    fun t _ x _ ↦ (hψ'_d x).const_mul (Real.exp (-μ * t)),
    fun t _ x _ ↦ (((((hasDerivAt_id' t).const_mul (-μ)).exp).mul_const
      (ψ x)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by simp only [T, That]; ring)).congr_deriv
      (by simp only [ut]; ring),
    ⟨uxt, ((continuous_const.mul hexp_c).mul (hψ'_c.comp continuous_fst)).continuousOn,
      fun t _ x _ ↦ ((((hasDerivAt_id' t).const_mul (-μ)).exp).mul_const (ψ' x)).congr_deriv
        (by simp only [uxt]; ring)⟩,
    henergy⟩

end Papers.arxiv_2111_11617

end

end
