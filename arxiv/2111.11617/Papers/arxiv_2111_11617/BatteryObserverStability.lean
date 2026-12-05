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
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11617.BatteryPositiveObserverModel
public import Papers.arxiv_2111_11617.BatteryPositiveTarget

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Section 5.3.2 (Part 2): Positive-Electrode Lyapunov Decay and Observer Stability

Formalizes the Lyapunov decay analysis and Theorem 3 (`Ch8:thm:main`) of Koga and Krstic
(`arXiv:2111.11617v1`) under standard Lean axioms, reusing the observer model from
`BatteryPositiveObserverModel` and the backstepping kernels and target system from
`BatteryPositiveTarget`.

## Main declarations

* `Papers.arxiv_2111_11617.batteryLyapunovW`: moving-boundary Lyapunov functional
  `W(t) = (1 / 2) ∫₀^{s(t)} w̃(x, t)² dx`.
* `Papers.arxiv_2111_11617.batteryLyapunovW_exp_decay`: differential inequality
  `W'(t) ≤ -(D / (4 Rₚ²) + λ) W(t) + a s'(t) W(t)` and exponential decay bound.
* `Papers.arxiv_2111_11617.theorem3_battery_observer_exp_stable`: exponential stability of
  any classical spherical estimation-error solution with `rₚ'(t) ≤ 0`.
* `Papers.arxiv_2111_11617.theorem3_battery_observer_exp_stable_of_plant`: exponential stability
  of the plant-minus-observer error `c_{s,+} - ĉ_{s,+}` under known moving interface `r̂ₚ = rₚ`
  and surface measurement `c_{ss,+}(t) = c_{s,+}(R_{p,+}, t)`.
* `Papers.arxiv_2111_11617.exists_nontrivial_batterySphericalError`: non-vacuity witness for
  `IsBatterySphericalError` with strictly positive initial energy.
* `Papers.arxiv_2111_11617.exists_nontrivial_battery_plant_and_observer`: joint non-vacuity
  witness on positive Table 3 LFP parameters satisfying `IsSPMBatterySolution`,
  `IsBatteryPosPlant`, `IsBatteryPosObserver`, and strictly positive initial error energy.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 5.3.1–5.3.2:
  Theorem `\label{Ch8:thm:main}` and Lyapunov stability `\eqref{Ch8:wlyap}`–line 1515.

## Formalization Notes

* None in this module (depends on the repaired exact gains `batteryGainP` and `batteryGainQ`
  defined and documented in `BatteryPositiveObserverModel`).
-/

public section

noncomputable section

open Filter MeasureTheory PDE.Backstepping Set Topology

namespace Papers.arxiv_2111_11617

/-! ### 1. Moving-Boundary Lyapunov Functional and Continuity/Kernel Helpers -/

/-- Moving-boundary Lyapunov functional `W(t) = (1 / 2) ∫₀^{s(t)} w̃(x, t)² dx`. -/
def batteryLyapunovW (D lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..(s t), batteryTargetW D lam s u x t ^ 2

/-- Definitional unfolding of `batteryLyapunovW`. -/
theorem batteryLyapunovW_def (D lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    batteryLyapunovW D lam s u t =
      (1 / 2) * ∫ x in (0 : ℝ)..(s t), batteryTargetW D lam s u x t ^ 2 := by rfl

private lemma hasDerivAt_const_sub_id (c x : ℝ) : HasDerivAt (fun y : ℝ ↦ c - y) (-1) x :=
  (hasDerivAt_id' x).const_sub c

private lemma hasDerivAt_sq_id (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  simpa only [sq] using ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).congr_deriv (by ring)

private lemma continuous_shift_pair (c : ℝ) {K : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ ↦ K (c - p.1) (c - p.2)) :=
  hK.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))

private lemma continuous_shift_snd (c x : ℝ) {K : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
    Continuous (fun y : ℝ ↦ K (c - x) (c - y)) :=
  hK.comp (continuous_const.prodMk (continuous_const.sub continuous_id))

private lemma continuous_shift_diag (c : ℝ) {K : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
    Continuous (fun x : ℝ ↦ K (c - x) (c - x)) :=
  hK.comp ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))

private lemma continuous_shift_pair_QDerivSum (D lam c : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ batteryKernelQDerivSum D lam (c - p.1) (c - p.2)) :=
  ((continuous_shift_pair c (continuous_goursatKernelDu (-(lam / D)))).add
    (continuous_shift_pair c (continuous_goursatKernelDv (-(lam / D))))).congr fun p ↦ by
      simp only [Pi.add_apply, batteryKernelQDerivSum_def]

private lemma integral_mul_deriv_eq_sub {a b : ℝ} (hab : a ≤ b) {f f' g g' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hf' : ContinuousOn f' (Set.Icc a b))
    (hg : ContinuousOn g (Set.Icc a b)) (hg' : ContinuousOn g' (Set.Icc a b))
    (hdf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hdg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) :
    ∫ x in a..b, f x * g' x = f b * g b - f a * g a - ∫ x in a..b, f' x * g x := by
  have hi1 : IntervalIntegrable (fun x ↦ f' x * g x) volume a b :=
    (hf'.mul hg).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun x ↦ f x * g' x) volume a b :=
    (hf.mul hg').intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf.mul hg)
    (fun x hx ↦ (hdf x hx).fun_mul (hdg x hx)) (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  simp only [Pi.mul_apply] at hftc; linarith

private lemma continuousOn_integral_upper_param
    {P : Type*} [TopologicalSpace P] {S : Set P} {u : P → ℝ} {H : ℝ → P → ℝ}
    (hu_nn : ∀ p ∈ S, 0 ≤ u p) (hu_cont : ContinuousOn u S)
    (hH_cont : ContinuousOn (fun q : ℝ × P ↦ H q.1 q.2)
      {q : ℝ × P | q.2 ∈ S ∧ 0 ≤ q.1 ∧ q.1 ≤ u q.2}) :
    ContinuousOn (fun p ↦ ∫ y in (0 : ℝ)..u p, H y p) S := by
  have hH_tilde : Continuous (fun q : S × ℝ ↦ H (min (max q.2 0) (u q.1)) q.1.1) :=
    hH_cont.comp_continuous (((continuous_snd.max continuous_const).min
      (hu_cont.domRestrict.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_fst))
      fun ⟨⟨p, hp⟩, y⟩ ↦ ⟨hp, le_min (le_max_right y 0) (hu_nn p hp), min_le_right _ _⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (0 : ℝ))
    (μ := volume) (f := fun (p : S) (y : ℝ) ↦ H (min (max y 0) (u p)) p.1)
    hH_tilde hu_cont.domRestrict).congr fun ⟨p, hp⟩ ↦
      intervalIntegral.integral_congr fun y hy ↦ ?_
  dsimp only [Set.domRestrict_apply] at hy
  rw [Set.uIcc_of_le (hu_nn p hp)] at hy; rw [max_eq_left hy.1, min_eq_left hy.2]

private lemma continuousOn_integral_lower_slice {s₀ : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc 0 s₀ ×ˢ Set.Icc 0 s₀)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, F x y) (Set.Icc 0 s₀) :=
  continuousOn_integral_upper_param (fun _ hx ↦ hx.1) continuousOn_id
    (hF.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.trans hq.1.2⟩)

private lemma exists_kernel_bounds (D Rp lam : ℝ) :
    ∃ C_p C_q C_qp : ℝ, 0 ≤ C_p ∧ 0 ≤ C_q ∧ 0 ≤ C_qp ∧
      (∀ x ∈ Set.Icc 0 Rp, ∀ y ∈ Set.Icc 0 Rp, |batteryKernelP D lam x y| ≤ C_p) ∧
      (∀ x ∈ Set.Icc 0 Rp, ∀ y ∈ Set.Icc 0 Rp, |batteryKernelQ D lam x y| ≤ C_q) ∧
      (∀ x ∈ Set.Icc 0 Rp, ∀ y ∈ Set.Icc 0 Rp, |batteryKernelQDerivSum D lam x y| ≤ C_qp) := by
  have hS : IsCompact (Set.Icc 0 Rp ×ˢ Set.Icc 0 Rp) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mp, hMp⟩ := hS.exists_bound_of_continuousOn
    (continuous_goursatKernel (lam / D)).continuousOn
  obtain ⟨Mq, hMq⟩ := hS.exists_bound_of_continuousOn
    (continuous_goursatKernel (-(lam / D))).continuousOn
  obtain ⟨Mqp, hMqp⟩ := hS.exists_bound_of_continuousOn ((continuous_goursatKernelDu
    (-(lam / D))).add (continuous_goursatKernelDv (-(lam / D)))).continuousOn
  refine ⟨max Mp 0, max Mq 0, max Mqp 0, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun x hx y hy ↦ by rw [batteryKernelP_def]; exact (hMp (x, y) ⟨hx, hy⟩).trans (le_max_left _ _),
    fun x hx y hy ↦ by rw [batteryKernelQ_def]; exact (hMq (x, y) ⟨hx, hy⟩).trans (le_max_left _ _),
    fun x hx y hy ↦ by
      rw [batteryKernelQDerivSum_def]; exact (hMqp (x, y) ⟨hx, hy⟩).trans (le_max_left _ _)⟩

/-! ### 2. Moving-Boundary Lyapunov Decay -/

private lemma batteryLyapunovW_hasDerivAt {D Rp lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hD : 0 < D) (hRp : 0 < Rp) (hsol : IsBatteryCartesianError D Rp lam s u)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (batteryLyapunovW D lam s u)
      (-D * (∫ x in (0 : ℝ)..(s t), batteryTargetWx D lam s u x t ^ 2) -
        lam * (∫ x in (0 : ℝ)..(s t), batteryTargetW D lam s u x t ^ 2) +
        deriv s t * ∫ x in (0 : ℝ)..(s t), batteryTargetW D lam s u x t *
          ∫ y in (0 : ℝ)..x, batteryKernelQDerivSum D lam (s t - x) (s t - y) *
            (batteryTargetW D lam s u y t +
              ∫ z in (0 : ℝ)..y,
                batteryKernelP D lam (s t - y) (s t - z) * batteryTargetW D lam s u z t)) t := by
  set δ := t / 2; have hδ : 0 < δ := half_pos ht
  have ht1 : 0 < t - δ := by dsimp only [δ]; linarith
  have hw_c := continuousOn_batteryTargetW_Icc ht1.le hsol (t₂ := t + δ)
  have hwt_c := continuousOn_batteryTargetWt_Icc hRp ht1 hsol (t₂ := t + δ)
  have hleib := hasDerivAt_integral_moving_upper (a := 0) (t₀ := t) (δ := δ) (s' := deriv s t)
    (F := fun x τ ↦ (1 / 2 : ℝ) * batteryTargetW D lam s u x τ ^ 2)
    (Ft := fun x τ ↦ batteryTargetW D lam s u x τ * batteryTargetWt D Rp lam s u x τ) hδ
    (fun τ hτ ↦ (hsol.interface_bounds τ (ht1.le.trans hτ.1)).1.le)
    (hsol.interface_cont.mono fun τ hτ ↦ ht1.le.trans hτ.1) (hsol.interface_diff t ht).hasDerivAt
    (continuousOn_const.mul (hw_c.pow 2)) (hw_c.mul hwt_c)
    (fun x τ hτ hx0 hxs ↦ ((hasDerivAt_batteryTargetW_t hRp hsol
      (lt_of_lt_of_le ht1 hτ.1.le) ⟨hx0, hxs⟩).pow 2 |>.const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring))
  rw [show (fun τ ↦ ∫ x in (0 : ℝ)..(s τ), (1 / 2 : ℝ) * batteryTargetW D lam s u x τ ^ 2) =
      batteryLyapunovW D lam s u from funext fun τ ↦ by
        rw [batteryLyapunovW_def, intervalIntegral.integral_const_mul],
    batteryTargetW_bc_moving hsol ht.le] at hleib
  simp only [sq, mul_zero, zero_add] at hleib
  have hs_pos : 0 < s t := (hsol.interface_bounds t ht.le).1
  have hu_s : ContinuousOn (fun y ↦ u y t) (Set.Icc 0 (s t)) :=
    hsol.state_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hy ↦ mem_batteryCartesianDomain.mpr ⟨ht.le, hy.1, hy.2⟩
  have hw_s : ContinuousOn (fun x ↦ batteryTargetW D lam s u x t) (Set.Icc 0 (s t)) :=
    hw_c.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hx ↦ ⟨⟨by linarith, by linarith⟩, hx.1, hx.2⟩
  have hwx_s := continuousOn_batteryTargetWx_slice hsol ht
  have hwxx_s := continuousOn_batteryTargetWxx_slice hsol ht
  have hq'_s : ContinuousOn
      (fun x ↦ ∫ y in (0 : ℝ)..x, batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t)
      (Set.Icc 0 (s t)) := continuousOn_integral_lower_slice
    ((continuous_shift_pair_QDerivSum D lam (s t)).continuousOn.mul
      (hu_s.comp continuousOn_snd fun _ hp ↦ hp.2))
  have hibp := integral_mul_deriv_eq_sub hs_pos.le hw_s hwx_s hwx_s hwxx_s
    (fun _ hx ↦ hasDerivAt_batteryTargetW_x hsol ht hx)
    (fun _ hx ↦ hasDerivAt_batteryTargetWx_x hsol ht hx)
  rw [batteryTargetW_bc_moving hsol ht.le, batteryTargetWx_zero hD hsol ht] at hibp
  simp only [zero_mul, mul_zero, sub_self, zero_sub] at hibp
  have hi1 : IntervalIntegrable (fun x ↦ D * (batteryTargetW D lam s u x t *
      batteryTargetWxx D lam s u x t)) volume 0 (s t) :=
    ((continuousOn_const (c := D)).mul (hw_s.mul hwxx_s)).intervalIntegrable_of_Icc hs_pos.le
  have hi2 : IntervalIntegrable (fun x ↦ lam * batteryTargetW D lam s u x t ^ 2) volume 0 (s t) :=
    ((continuousOn_const (c := lam)).mul (hw_s.pow 2)).intervalIntegrable_of_Icc hs_pos.le
  have hi3 : IntervalIntegrable (fun x ↦ deriv s t * (batteryTargetW D lam s u x t *
      ∫ y in (0 : ℝ)..x, batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t))
      volume 0 (s t) :=
    ((continuousOn_const (c := deriv s t)).mul (hw_s.mul hq'_s)).intervalIntegrable_of_Icc
      hs_pos.le
  refine hleib.congr_deriv ?_
  rw [show ∫ x in (0 : ℝ)..(s t),
        batteryTargetW D lam s u x t * batteryTargetWt D Rp lam s u x t =
      ∫ x in (0 : ℝ)..(s t),
        (D * (batteryTargetW D lam s u x t * batteryTargetWxx D lam s u x t) -
          lam * (batteryTargetW D lam s u x t ^ 2) + deriv s t * (batteryTargetW D lam s u x t *
            ∫ y in (0 : ℝ)..x, batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t)) from
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hs_pos.le] at hx; rw [batteryTargetWt_eq_pde hD hRp hsol ht hx]; ring,
    intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hibp,
    show (∫ x in (0 : ℝ)..(s t), batteryTargetWx D lam s u x t *
        batteryTargetWx D lam s u x t) = ∫ x in (0 : ℝ)..(s t), batteryTargetWx D lam s u x t ^ 2
      from intervalIntegral.integral_congr fun _ _ ↦ by ring,
    show (∫ x in (0 : ℝ)..(s t), batteryTargetW D lam s u x t *
          ∫ y in (0 : ℝ)..x, batteryKernelQDerivSum D lam (s t - x) (s t - y) * u y t) =
        ∫ x in (0 : ℝ)..(s t), batteryTargetW D lam s u x t *
          ∫ y in (0 : ℝ)..x, batteryKernelQDerivSum D lam (s t - x) (s t - y) *
            (batteryTargetW D lam s u y t + ∫ z in (0 : ℝ)..y,
              batteryKernelP D lam (s t - y) (s t - z) * batteryTargetW D lam s u z t) from
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hs_pos.le] at hx; congr 1
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [Set.uIcc_of_le hx.1] at hy; rw [batteryTargetW_inv (by rwa [Set.uIcc_of_le hs_pos.le])
          (by rw [Set.uIcc_of_le hs_pos.le]; exact ⟨hy.1, hy.2.trans hx.2⟩)]]
  ring

/-- Moving-boundary Lyapunov differential inequality and exponential decay for the backstepping
target state `w̃`, with decay rate `b = D / (4 Rₚ²) + λ` and explicit growth constant `a > 0`
depending only on `(D, Rₚ, λ)`. -/
theorem batteryLyapunovW_exp_decay {D Rp lam : ℝ} (hD : 0 < D) (hRp : 0 < Rp) (hlam : 0 < lam) :
    ∃ a > 0, ∀ (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ),
      (∀ t > 0, 0 ≤ deriv s t) →
      IsBatteryCartesianError D Rp lam s u →
      (∀ t > 0, ∃ W', HasDerivAt (batteryLyapunovW D lam s u) W' t ∧
        W' ≤ -(D / (4 * Rp ^ 2) + lam) * batteryLyapunovW D lam s u t +
          a * deriv s t * batteryLyapunovW D lam s u t) ∧
      (∀ t ≥ 0, batteryLyapunovW D lam s u t ≤
        Real.exp (a * Rp) * batteryLyapunovW D lam s u 0 *
          Real.exp (-(D / (4 * Rp ^ 2) + lam) * t)) := by
  obtain ⟨C_p, _, C_qp, hCp, _, hCqp, hbp, _, hbqp⟩ := exists_kernel_bounds D Rp lam
  set a : ℝ := 1 + 2 * C_qp ^ 2 * Rp ^ 2 * (1 + C_p ^ 2 * Rp ^ 2)
  have ha_pos : 0 < a := by positivity
  refine ⟨a, ha_pos, fun s u hs_nonneg hsol ↦ ?_⟩
  have hderiv_ineq : ∀ t > 0, ∃ W', HasDerivAt (batteryLyapunovW D lam s u) W' t ∧
      W' ≤ -(D / (4 * Rp ^ 2) + lam) * batteryLyapunovW D lam s u t +
        a * deriv s t * batteryLyapunovW D lam s u t := fun t ht ↦ by
    refine ⟨_, batteryLyapunovW_hasDerivAt hD hRp hsol ht, ?_⟩
    have hs_pos : 0 < s t := (hsol.interface_bounds t ht.le).1
    have hs_le : s t ≤ Rp := (hsol.interface_bounds t ht.le).2
    have hw_c : ContinuousOn (fun x ↦ batteryTargetW D lam s u x t) (Set.Icc 0 (s t)) :=
      (continuousOn_batteryTargetW_Icc ht.le hsol (t₂ := t)).comp
        (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨⟨le_rfl, le_rfl⟩, hx.1, hx.2⟩
    have hpoinc := poincare_of_right_zero hs_pos.le hw_c
      (continuousOn_batteryTargetWx_slice hsol ht)
      (fun _ hx ↦ hasDerivAt_batteryTargetW_x hsol ht hx) (batteryTargetW_bc_moving hsol ht.le)
    simp only [sub_zero] at hpoinc
    set Iw := ∫ x in (0 : ℝ)..(s t), batteryTargetW D lam s u x t ^ 2
    set Iwx := ∫ x in (0 : ℝ)..(s t), batteryTargetWx D lam s u x t ^ 2
    have hIw_nn : 0 ≤ Iw := intervalIntegral.integral_nonneg hs_pos.le fun _ _ ↦ sq_nonneg _
    have hIwx_nn : 0 ≤ Iwx := intervalIntegral.integral_nonneg hs_pos.le fun _ _ ↦ sq_nonneg _
    have hs_sq : s t ^ 2 ≤ Rp ^ 2 := by nlinarith
    have hdiss : -D * Iwx - lam * Iw ≤ -(D / (4 * Rp ^ 2) + lam) * ((1 / 2) * Iw) := by
      have hRp2 : 0 < Rp ^ 2 := sq_pos_of_pos hRp
      have hpoinc_Rp : Iw ≤ (Rp ^ 2 / 2) * Iwx :=
        hpoinc.trans (mul_le_mul_of_nonneg_right (by linarith) hIwx_nn)
      have h1 : (2 / Rp ^ 2) * Iw ≤ Iwx := by rw [div_mul_eq_mul_div, div_le_iff₀ hRp2]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hD.le
      have hc : D / (4 * Rp ^ 2) * (1 / 2) ≤ D * (2 / Rp ^ 2) := by
        field_simp [hRp2.ne']; linarith
      nlinarith
    set Kqp : ℝ → ℝ → ℝ := fun x y ↦ batteryKernelQDerivSum D lam (s t - x) (s t - y)
    set Kp : ℝ → ℝ → ℝ := fun y z ↦ batteryKernelP D lam (s t - y) (s t - z)
    set g : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, Kqp x y *
      (batteryTargetW D lam s u y t + ∫ z in (0 : ℝ)..y, Kp y z * batteryTargetW D lam s u z t)
    have hKqp_c : ContinuousOn (fun p : ℝ × ℝ ↦ Kqp p.1 p.2)
        (Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) :=
      (continuous_shift_pair_QDerivSum D lam (s t)).continuousOn
    have hKp_c : ContinuousOn (fun p : ℝ × ℝ ↦ Kp p.1 p.2)
        (Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) :=
      (continuous_shift_pair (s t) (continuous_goursatKernel _)).continuousOn.congr
        fun _ _ ↦ by dsimp only [Kp]; rw [batteryKernelP_def]
    have hdbl := integral_sq_double_volterra_lower_le hs_pos.le hCqp hCp hw_c hKqp_c hKp_c
      (fun x hx y hy ↦ hbqp (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
      (fun x hx y hy ↦ hbp (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    have hu1_c : ContinuousOn (fun y ↦ batteryTargetW D lam s u y t +
        ∫ z in (0 : ℝ)..y, Kp y z * batteryTargetW D lam s u z t) (Set.Icc 0 (s t)) :=
      hw_c.add (continuousOn_integral_lower_slice
        (F := fun y z ↦ Kp y z * batteryTargetW D lam s u z t)
        (hKp_c.mul (hw_c.comp continuousOn_snd
          fun _ (hp : _ ∈ Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) ↦ hp.2)))
    have hg_c : ContinuousOn g (Set.Icc 0 (s t)) := continuousOn_integral_lower_slice
      (F := fun x y ↦ Kqp x y * (batteryTargetW D lam s u y t +
        ∫ z in (0 : ℝ)..y, Kp y z * batteryTargetW D lam s u z t))
      (hKqp_c.mul (hu1_c.comp continuousOn_snd
        fun _ (hp : _ ∈ Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) ↦ hp.2))
    have hyoung := (le_abs_self _).trans (abs_integral_mul_le_young hs_pos.le one_pos hw_c hg_c)
    have hIg_le : ∫ x in (0 : ℝ)..(s t), g x ^ 2 ≤
        2 * C_qp ^ 2 * Rp ^ 2 * (1 + C_p ^ 2 * Rp ^ 2) * Iw :=
      hdbl.trans (mul_le_mul_of_nonneg_right (mul_le_mul (by nlinarith [sq_nonneg C_qp])
        (by nlinarith [sq_nonneg C_p]) (by positivity) (by positivity)) hIw_nn)
    have hcross : ∫ x in (0 : ℝ)..(s t), batteryTargetW D lam s u x t * g x ≤
        a * ((1 / 2) * Iw) := by dsimp only [a]; linarith
    have hmov := mul_le_mul_of_nonneg_left hcross (hs_nonneg t ht)
    rw [batteryLyapunovW_def]; linarith
  refine ⟨hderiv_ineq, fun t ht ↦ ?_⟩
  have hW_cont : ContinuousOn (batteryLyapunovW D lam s u) (Set.Ici 0) := fun t₀ ht₀ ↦ by
    have hIcc : ContinuousOn (fun τ ↦ ∫ x in (0 : ℝ)..s τ, batteryTargetW D lam s u x τ ^ 2)
        (Set.Icc 0 (t₀ + 1)) :=
      continuousOn_integral_upper_param (fun τ hτ ↦ (hsol.interface_bounds τ hτ.1).1.le)
        (hsol.interface_cont.mono fun _ hτ ↦ hτ.1)
        ((continuousOn_batteryTargetW_Icc le_rfl hsol (t₂ := t₀ + 1)).pow 2)
    exact ((((continuousOn_const (c := (1 / 2 : ℝ))).mul hIcc).congr fun τ _ ↦ by
      simp only [Pi.mul_apply, batteryLyapunovW_def]) t₀ ⟨ht₀, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Set.Iio (t₀ + 1), isOpen_Iio, show t₀ < t₀ + 1 by linarith,
        fun _ hτ ↦ ⟨hτ.2, hτ.1.le⟩⟩)
  have hW0_nn : 0 ≤ batteryLyapunovW D lam s u 0 := by
    rw [batteryLyapunovW_def]; exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (hsol.interface_bounds 0 le_rfl).1.le
        fun _ _ ↦ sq_nonneg _)
  exact exp_decay_of_hasDerivAt_le_moving_bdd
    (V' := deriv (batteryLyapunovW D lam s u)) (s' := deriv s) ha_pos.le hW0_nn
    (hsol.interface_bounds 0 le_rfl).1.le hW_cont hsol.interface_cont
    (fun τ hτ ↦ by obtain ⟨W', hW', _⟩ := hderiv_ineq τ hτ; rwa [hW'.deriv])
    (fun τ hτ ↦ (hsol.interface_diff τ hτ).hasDerivAt)
    (fun τ hτ ↦ by obtain ⟨W', hW', hineq⟩ := hderiv_ineq τ hτ; rwa [hW'.deriv])
    ht (hsol.interface_bounds t ht).2

/-! ### 3. Headline Positive-Electrode Observer Exponential Stability (Theorem 3) -/

/-- Exponential stability of the positive-electrode backstepping estimation error in the weighted
spherical `L²` norm (`Ch8:thm:main`): for positive `(D, Rₚ, λ)`, there exists a uniform constant
`M > 0` such that every classical spherical error solution with `rₚ'(t) ≤ 0` decays exponentially
with rate `D / (4 Rₚ²) + λ`. -/
theorem theorem3_battery_observer_exp_stable
    {D Rp lam : ℝ} (hD : 0 < D) (hRp : 0 < Rp) (hlam : 0 < lam) :
    ∃ M > 0, ∀ (rp : ℝ → ℝ) (ctilde : ℝ → ℝ → ℝ),
      (∀ t > 0, deriv rp t ≤ 0) →
      IsBatterySphericalError D Rp lam rp ctilde →
      ∀ t ≥ 0,
        ∫ r in rp t..Rp, r ^ 2 * ctilde r t ^ 2 ≤
          M * (∫ r in rp 0..Rp, r ^ 2 * ctilde r 0 ^ 2) *
            Real.exp (-(D / (4 * Rp ^ 2) + lam) * t) := by
  obtain ⟨a, _, hdecay⟩ := batteryLyapunovW_exp_decay hD hRp hlam
  obtain ⟨C_p, C_q, _, hCp, hCq, _, hbp, hbq, _⟩ := exists_kernel_bounds D Rp lam
  set M : ℝ := 4 * (1 + C_p ^ 2 * Rp ^ 2) * (1 + C_q ^ 2 * Rp ^ 2) * Real.exp (a * Rp)
  refine ⟨M, by positivity, fun rp ctilde hrp_noninc hsol t ht ↦ ?_⟩
  set s := batteryShellWidth Rp rp; set u := batteryCoordU Rp ctilde
  have hcart := isBatteryCartesianError_of_spherical hD hRp hsol
  have hs_nonneg : ∀ τ > 0, 0 ≤ deriv s τ := fun τ hτ ↦ by
    rw [show s = fun ξ ↦ Rp - rp ξ from funext fun ξ ↦ batteryShellWidth_def Rp rp ξ,
      deriv_const_sub Rp]
    linarith [hrp_noninc τ hτ]
  have hW_decay := (hdecay s u hs_nonneg hcart).2 t ht
  have hst_pos : 0 < s t := (hcart.interface_bounds t ht).1
  have hst_le : s t ≤ Rp := (hcart.interface_bounds t ht).2
  have hs0_pos : 0 < s 0 := (hcart.interface_bounds 0 le_rfl).1
  have hs0_le : s 0 ≤ Rp := (hcart.interface_bounds 0 le_rfl).2
  have hu_le_w : ∫ x in (0 : ℝ)..(s t), u x t ^ 2 ≤
      4 * (1 + C_p ^ 2 * Rp ^ 2) * batteryLyapunovW D lam s u t := by
    have hw_t : ContinuousOn (fun x ↦ batteryTargetW D lam s u x t) (Set.Icc 0 (s t)) :=
      (continuousOn_batteryTargetW_Icc ht hcart (t₂ := t)).comp
        (continuousOn_id.prodMk continuousOn_const) fun _ hx ↦ ⟨⟨le_rfl, le_rfl⟩, hx.1, hx.2⟩
    have hKp_c : ContinuousOn (fun p : ℝ × ℝ ↦ batteryKernelP D lam (s t - p.1) (s t - p.2))
        (Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) := (continuous_shift_pair (s t)
      (continuous_goursatKernel _)).continuousOn.congr fun _ _ ↦ by rw [batteryKernelP_def]
    have hvol := integral_sq_volterra_lower_le hst_pos.le hCp hw_t hKp_c fun x hx y hy ↦
      hbp (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hu_uIcc : ContinuousOn (fun y ↦ u y t) (Set.uIcc 0 (s t)) := by
      rw [Set.uIcc_of_le hst_pos.le]
      exact hcart.state_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hx ↦ mem_batteryCartesianDomain.mpr ⟨ht, hx.1, hx.2⟩
    rw [show ∫ x in (0 : ℝ)..(s t), u x t ^ 2 = ∫ x in (0 : ℝ)..(s t),
        (batteryTargetW D lam s u x t + ∫ y in (0 : ℝ)..x,
          batteryKernelP D lam (s t - x) (s t - y) * batteryTargetW D lam s u y t) ^ 2 from
      intervalIntegral.integral_congr fun x hx ↦ by rw [batteryTargetW_inv hu_uIcc hx],
      batteryLyapunovW_def]
    have hIw_nn : 0 ≤ ∫ x in (0 : ℝ)..(s t), batteryTargetW D lam s u x t ^ 2 :=
      intervalIntegral.integral_nonneg hst_pos.le fun _ _ ↦ sq_nonneg _
    have hst_sq : s t ^ 2 ≤ Rp ^ 2 := by nlinarith
    nlinarith [show 2 * (1 + C_p ^ 2 * s t ^ 2) ≤ 2 * (1 + C_p ^ 2 * Rp ^ 2) by
      nlinarith [sq_nonneg C_p]]
  have hW0_le_u0 : batteryLyapunovW D lam s u 0 ≤
      (1 + C_q ^ 2 * Rp ^ 2) * ∫ x in (0 : ℝ)..(s 0), u x 0 ^ 2 := by
    have hu_0 : ContinuousOn (fun x ↦ u x 0) (Set.Icc 0 (s 0)) :=
      hcart.state_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun _ hx ↦ mem_batteryCartesianDomain.mpr ⟨le_rfl, hx.1, hx.2⟩
    have hKq_c : ContinuousOn (fun p : ℝ × ℝ ↦ batteryKernelQ D lam (s 0 - p.1) (s 0 - p.2))
        (Set.Icc 0 (s 0) ×ˢ Set.Icc 0 (s 0)) := (continuous_shift_pair (s 0)
      (continuous_goursatKernel _)).continuousOn.congr fun _ _ ↦ by rw [batteryKernelQ_def]
    have hvol := integral_sq_volterra_lower_le hs0_pos.le hCq hu_0 hKq_c fun x hx y hy ↦
      hbq (s 0 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s 0 - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hIu0_nn : 0 ≤ ∫ x in (0 : ℝ)..(s 0), u x 0 ^ 2 :=
      intervalIntegral.integral_nonneg hs0_pos.le fun _ _ ↦ sq_nonneg _
    have hs0_sq : s 0 ^ 2 ≤ Rp ^ 2 := by nlinarith
    rw [batteryLyapunovW_def]; simp only [batteryTargetW_def] at hvol ⊢
    nlinarith [show 2 * (1 + C_q ^ 2 * s 0 ^ 2) ≤ 2 * (1 + C_q ^ 2 * Rp ^ 2) by
      nlinarith [sq_nonneg C_q]]
  rw [battery_weighted_l2_eq_cartesian Rp rp ctilde t,
    battery_weighted_l2_eq_cartesian Rp rp ctilde 0,
    ← show s t = Rp - rp t from batteryShellWidth_def Rp rp t,
    ← show s 0 = Rp - rp 0 from batteryShellWidth_def Rp rp 0]
  have hfac1 : 0 ≤ 4 * (1 + C_p ^ 2 * Rp ^ 2) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hW0_le_u0 (mul_nonneg hfac1 (by positivity :
    0 ≤ Real.exp (a * Rp) * Real.exp (-(D / (4 * Rp ^ 2) + lam) * t)))
  calc ∫ x in (0 : ℝ)..(s t), u x t ^ 2
      ≤ 4 * (1 + C_p ^ 2 * Rp ^ 2) * batteryLyapunovW D lam s u t := hu_le_w
    _ ≤ 4 * (1 + C_p ^ 2 * Rp ^ 2) * (Real.exp (a * Rp) *
          Real.exp (-(D / (4 * Rp ^ 2) + lam) * t)) * batteryLyapunovW D lam s u 0 := by
        linarith [mul_le_mul_of_nonneg_left hW_decay hfac1]
    _ ≤ M * (∫ x in (0 : ℝ)..(s 0), u x 0 ^ 2) * Real.exp (-(D / (4 * Rp ^ 2) + lam) * t) := by
        simp only [M] at hmul ⊢; linarith

/-- Exponential stability of the positive-electrode plant-minus-observer estimation error
`c_{s,+}(r, t) - ĉ_{s,+}(r, t)` under known moving interface `r̂ₚ(t) ≡ rₚ(t)` and measured surface
concentration `c_{ss,+}(t) = c_{s,+}(R_{p,+}, t)` (`Ch8:thm:main`). -/
theorem theorem3_battery_observer_exp_stable_of_plant
    {epsPos RpPos LPos DPos F cα cβ lam κ : ℝ}
    (hD : 0 < DPos) (hRp : 0 < RpPos) (hlam : 0 < lam)
    {I css rp : ℝ → ℝ} {cPos chatPos : ℝ → ℝ → ℝ}
    (hplant : IsBatteryPosPlant epsPos RpPos LPos DPos F cβ I rp cPos)
    (hobs : IsBatteryPosObserver epsPos RpPos LPos DPos F cα cβ κ I css rp
      (batteryGainP DPos RpPos lam) (batteryGainQ DPos RpPos lam) chatPos)
    (hcss : ∀ t > 0, css t = cPos RpPos t)
    (hrp_noninc : ∀ t > 0, deriv rp t ≤ 0) :
    ∃ M > 0, ∀ t ≥ 0,
      ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2 ≤
        M * (∫ r in rp 0..RpPos, r ^ 2 * (cPos r 0 - chatPos r 0) ^ 2) *
          Real.exp (-(DPos / (4 * RpPos ^ 2) + lam) * t) := by
  obtain ⟨M, hM_pos, hstab⟩ := theorem3_battery_observer_exp_stable hD hRp hlam
  exact ⟨M, hM_pos, hstab rp (fun r t ↦ cPos r t - chatPos r t) hrp_noninc
    (isBatterySphericalError_sub hplant hobs (fun _ _ ↦ rfl) hcss)⟩

/-! ### 4. Joint Non-Vacuity Witnesses -/

private lemma ibp_shifted_goursat {σ s x : ℝ} (hx0 : 0 ≤ x) {f f' f'' : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 x)) (hf' : ContinuousOn f' (Set.Icc 0 x))
    (hf'' : ContinuousOn f'' (Set.Icc 0 x))
    (hdf : ∀ y ∈ Set.Ioo 0 x, HasDerivAt f (f' y) y)
    (hdf' : ∀ y ∈ Set.Ioo 0 x, HasDerivAt f' (f'' y) y) :
    ∫ y in (0 : ℝ)..x, goursatKernel σ (s - x) (s - y) * f'' y =
      goursatKernel σ (s - x) (s - x) * f' x - goursatKernel σ (s - x) s * f' 0 +
      goursatKernelDv σ (s - x) (s - x) * f x - goursatKernelDv σ (s - x) s * f 0 +
      ∫ y in (0 : ℝ)..x, goursatKernelDvv σ (s - x) (s - y) * f y := by
  have h1 := integral_mul_deriv_eq_sub hx0
    (continuous_shift_snd s x (continuous_goursatKernel σ)).continuousOn
    (continuous_shift_snd s x (continuous_goursatKernelDv σ)).neg.continuousOn hf' hf''
    (fun y _ ↦ ((hasDerivAt_goursatKernel_snd σ (s - x) (s - y)).comp y
      (hasDerivAt_const_sub_id s y)).congr_deriv (by simp only [Pi.neg_apply]; ring)) hdf'
  have h2 := integral_mul_deriv_eq_sub hx0
    (continuous_shift_snd s x (continuous_goursatKernelDv σ)).continuousOn
    (continuous_shift_snd s x (continuous_goursatKernelDvv σ)).neg.continuousOn hf hf'
    (fun y _ ↦ ((hasDerivAt_goursatKernelDv_snd σ (s - x) (s - y)).comp y
      (hasDerivAt_const_sub_id s y)).congr_deriv (by simp only [Pi.neg_apply]; ring)) hdf
  simp only [sub_zero, Pi.neg_apply, neg_mul, intervalIntegral.integral_neg] at h1 h2; linarith

private lemma goursat_duu_sub_dvv_integral {σ s x : ℝ} (hx0 : 0 ≤ x) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 x)) :
    (∫ y in (0 : ℝ)..x, goursatKernelDuu σ (s - x) (s - y) * f y) -
      (∫ y in (0 : ℝ)..x, goursatKernelDvv σ (s - x) (s - y) * f y) =
      -σ * ∫ y in (0 : ℝ)..x, goursatKernel σ (s - x) (s - y) * f y := by
  have hi1 : IntervalIntegrable (fun y ↦ goursatKernelDuu σ (s - x) (s - y) * f y) volume 0 x :=
    ((continuous_shift_snd s x (continuous_goursatKernelDuu σ)).continuousOn.mul
      hf).intervalIntegrable_of_Icc hx0
  have hi2 : IntervalIntegrable (fun y ↦ goursatKernelDvv σ (s - x) (s - y) * f y) volume 0 x :=
    ((continuous_shift_snd s x (continuous_goursatKernelDvv σ)).continuousOn.mul
      hf).intervalIntegrable_of_Icc hx0
  rw [← intervalIntegral.integral_sub hi1 hi2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  linear_combination f y * goursatKernel_goursat_pde σ (s - x) (s - y)

private lemma hasDerivAt_shifted_volterra_smooth {s₀ x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {K Ku : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hKu : Continuous (fun p : ℝ × ℝ ↦ Ku p.1 p.2))
    (hdK : ∀ u v, HasDerivAt (fun ξ ↦ K ξ v) (Ku u v) u) (hf : Continuous f) :
    HasDerivAt (fun x ↦ ∫ y in (0 : ℝ)..x, K (s₀ - x) (s₀ - y) * f y)
      (K (s₀ - x₀) (s₀ - x₀) * f x₀ - ∫ y in (0 : ℝ)..x₀, Ku (s₀ - x₀) (s₀ - y) * f y) x₀ := by
  let G : ℝ → ℝ → ℝ := fun x y ↦ K (s₀ - x) (s₀ - y) * f y
  let Gx : ℝ → ℝ → ℝ := fun x y ↦ -Ku (s₀ - x) (s₀ - y) * f y
  have hG : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) :=
    (continuous_shift_pair s₀ hK).mul (hf.comp continuous_snd)
  have hGx : Continuous (fun p : ℝ × ℝ ↦ Gx p.1 p.2) :=
    (continuous_shift_pair s₀ hKu).neg.mul (hf.comp continuous_snd)
  have hd : ∀ x y, HasDerivAt (fun ξ ↦ G ξ y) (Gx x y) x := fun x y ↦
    (((hdK (s₀ - x) (s₀ - y)).comp x (hasDerivAt_const_sub_id s₀ x)).mul_const (f y)).congr_deriv
      (by simp only [Gx]; ring)
  have hsub :=
    (hasDerivAt_integral_upper_self (a := -1) (x₀ := x₀) (δ := 1) one_pos (by linarith)
      hG.continuousOn hGx.continuousOn (fun x y _ _ _ ↦ hd x y)).fun_sub
    (hasDerivAt_integral_param_const (a := -1) (b := 0) (t₀ := x₀) (δ := 1) (by norm_num)
      one_pos (hG.comp continuous_swap).continuousOn (hGx.comp continuous_swap).continuousOn
      (fun y _ x _ ↦ hd x y))
  have hIntG : ∀ x a b : ℝ, IntervalIntegrable (fun y ↦ G x y) volume a b := fun x a b ↦
    (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  have hIntGx : ∀ x a b : ℝ, IntervalIntegrable (fun y ↦ Gx x y) volume a b := fun x a b ↦
    (hGx.comp (continuous_const.prodMk continuous_id)).intervalIntegrable a b
  rw [show (fun x ↦ (∫ y in (-1 : ℝ)..x, G x y) - ∫ y in (-1 : ℝ)..0, G x y) =
      fun x ↦ ∫ y in (0 : ℝ)..x, G x y from funext fun x ↦ by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hIntG x (-1) 0) (hIntG x 0 x)]; ring]
    at hsub
  refine hsub.congr_deriv ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hIntGx x₀ (-1) 0) (hIntGx x₀ 0 x₀)]
  simp only [G, Gx, neg_mul, intervalIntegral.integral_neg]; ring

private lemma exists_battery_eigenmode
    {D Rp lam : ℝ} (hD : 0 < D) (hRp : 0 < Rp) (hlam : 0 < lam) :
    ∃ (rp : ℝ → ℝ) (ctilde : ℝ → ℝ → ℝ) (μ d0 : ℝ),
      rp = (fun _ ↦ Rp / 2) ∧ 0 < d0 ∧
      (∀ t, ctilde Rp t = Real.exp (-μ * t) * (1 / Rp)) ∧
      (∀ t, derivWithin (fun ρ ↦ ctilde ρ t) (Set.Icc (rp t) Rp) (rp t) =
        Real.exp (-μ * t) * d0) ∧
      (∀ t > 0, deriv rp t ≤ 0) ∧
      IsBatterySphericalError D Rp lam rp ctilde ∧
      0 < ∫ r in rp 0..Rp, r ^ 2 * ctilde r 0 ^ 2 := by
  set s₀ := Rp / 2; have hs₀_pos : 0 < s₀ := half_pos hRp
  have hlt : s₀ < Rp := by dsimp only [s₀]; linarith
  set σ := lam / D; set k : ℝ := Real.pi / (2 * s₀)
  have hk_pos : 0 < k := div_pos Real.pi_pos (by positivity)
  set μ := D * k ^ 2 + lam
  let φ : ℝ → ℝ := fun x ↦ Real.cos (k * x)
  let φ' : ℝ → ℝ := fun x ↦ -k * Real.sin (k * x)
  let φ'' : ℝ → ℝ := fun x ↦ -(k ^ 2) * Real.cos (k * x)
  let ψ : ℝ → ℝ := fun x ↦ φ x + ∫ y in (0 : ℝ)..x, goursatKernel σ (s₀ - x) (s₀ - y) * φ y
  let ψ' : ℝ → ℝ := fun x ↦ φ' x + goursatKernel σ (s₀ - x) (s₀ - x) * φ x -
    ∫ y in (0 : ℝ)..x, goursatKernelDu σ (s₀ - x) (s₀ - y) * φ y
  let ψ'' : ℝ → ℝ := fun x ↦ φ'' x + (-(σ / 2) - goursatKernelDu σ (s₀ - x) (s₀ - x)) * φ x +
    goursatKernel σ (s₀ - x) (s₀ - x) * φ' x +
    ∫ y in (0 : ℝ)..x, goursatKernelDuu σ (s₀ - x) (s₀ - y) * φ y
  have hφ_c : Continuous φ := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hφ'_c : Continuous φ' :=
    continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hφ_d : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦
    ((Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).congr_deriv
      (by simp only [φ']; ring)
  have hφ'_d : ∀ x, HasDerivAt φ' (φ'' x) x := fun x ↦
    (((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul
      (-k)).congr_deriv (by simp only [φ'']; ring)
  have hψ_d : ∀ x, 0 ≤ x → HasDerivAt ψ (ψ' x) x := fun x hx ↦
    ((hφ_d x).add (hasDerivAt_shifted_volterra_smooth hx (continuous_goursatKernel σ)
      (continuous_goursatKernelDu σ) (hasDerivAt_goursatKernel_fst σ) hφ_c)).congr_deriv
      (by simp only [ψ']; ring)
  have hψ'_d : ∀ x, 0 ≤ x → HasDerivAt ψ' (ψ'' x) x := fun x hx ↦ by
    have hdiag : HasDerivAt (fun ξ ↦ goursatKernel σ (s₀ - ξ) (s₀ - ξ)) (-(σ / 2)) x := by
      rw [show (fun ξ ↦ goursatKernel σ (s₀ - ξ) (s₀ - ξ)) = fun ξ ↦ (σ / 2) * (s₀ - ξ) from
        funext fun ξ ↦ goursatKernel_diag σ (s₀ - ξ)]
      exact ((hasDerivAt_const_sub_id s₀ x).const_mul (σ / 2)).congr_deriv (by ring)
    exact (((hφ'_d x).add (hdiag.fun_mul (hφ_d x))).sub
      (hasDerivAt_shifted_volterra_smooth hx (continuous_goursatKernelDu σ)
        (continuous_goursatKernelDuu σ) (hasDerivAt_goursatKernelDu_fst σ) hφ_c)).congr_deriv
      (by simp only [ψ'']; ring)
  have hψ_ode : ∀ x ∈ Set.Icc 0 s₀,
      D * ψ'' x - D * goursatKernelDv σ (s₀ - x) s₀ * ψ 0 = -μ * ψ x := fun x hx ↦ by
    have hibp := ibp_shifted_goursat (σ := σ) (s := s₀) (f := φ) (f' := φ') (f'' := φ'') hx.1
      hφ_c.continuousOn hφ'_c.continuousOn
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ -(k ^ 2)) (Set.Icc 0 x)).mul
        hφ_c.continuousOn) (fun y _ ↦ hφ_d y) (fun y _ ↦ hφ'_d y)
    have hgoursat := goursat_duu_sub_dvv_integral (σ := σ) (s := s₀) hx.1 hφ_c.continuousOn
    have hφ''_int : ∫ y in (0 : ℝ)..x, goursatKernel σ (s₀ - x) (s₀ - y) * φ'' y =
        -(k ^ 2) * ∫ y in (0 : ℝ)..x, goursatKernel σ (s₀ - x) (s₀ - y) * φ y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by simp only [φ, φ'']; ring
    have hφ'0 : φ' 0 = 0 := by simp [φ'];
    have hψ0' : ψ 0 = φ 0 := by simp [ψ]
    have hDσ : D * (lam / D) = lam := mul_div_cancel₀ lam hD.ne'
    rw [hψ0']; simp only [ψ, ψ'', φ'', μ] at hφ''_int ⊢
    linear_combination -D * hibp + D * hφ''_int + D * hgoursat -
      D * φ x * goursatKernelDu_add_Dv_diag σ (s₀ - x) + D * goursatKernel σ (s₀ - x) s₀ * hφ'0 -
      (φ x + ∫ y in (0 : ℝ)..x, goursatKernel σ (s₀ - x) (s₀ - y) * φ y) * hDσ
  let rp : ℝ → ℝ := fun _ ↦ s₀; let χ : ℝ → ℝ := fun r ↦ ψ (Rp - r) / r
  let χ' : ℝ → ℝ := fun r ↦ (-ψ' (Rp - r) * r - ψ (Rp - r)) / r ^ 2
  let χ'' : ℝ → ℝ := fun r ↦
    (ψ'' (Rp - r) * r ^ 2 + 2 * ψ' (Rp - r) * r + 2 * ψ (Rp - r)) / r ^ 3
  let ctilde : ℝ → ℝ → ℝ := fun r t ↦ Real.exp (-μ * t) * χ r
  have hψ_comp : ∀ r ∈ Set.Icc s₀ Rp, HasDerivAt (fun ρ ↦ ψ (Rp - ρ)) (-ψ' (Rp - r)) r :=
    fun r hr ↦ ((hψ_d (Rp - r) (sub_nonneg.mpr hr.2)).comp r
      (hasDerivAt_const_sub_id Rp r)).congr_deriv (by ring)
  have hχ_d : ∀ r ∈ Set.Icc s₀ Rp, HasDerivAt χ (χ' r) r := fun r hr ↦
    ((hψ_comp r hr).fun_div (hasDerivAt_id' r) (lt_of_lt_of_le hs₀_pos hr.1).ne').congr_deriv
      (by simp only [χ']; ring)
  have hχ'_d : ∀ r ∈ Set.Icc s₀ Rp, HasDerivAt χ' (χ'' r) r := fun r hr ↦ by
    have hr_pos : 0 < r := lt_of_lt_of_le hs₀_pos hr.1
    have h2 : HasDerivAt (fun ρ ↦ ψ' (Rp - ρ)) (-ψ'' (Rp - r)) r := ((hψ'_d (Rp - r)
      (sub_nonneg.mpr hr.2)).comp r (hasDerivAt_const_sub_id Rp r)).congr_deriv (by ring)
    have hnum : HasDerivAt (fun ρ ↦ -ψ' (Rp - ρ) * ρ - ψ (Rp - ρ))
        (- -ψ'' (Rp - r) * r + -ψ' (Rp - r) * 1 - -ψ' (Rp - r)) r :=
      (h2.neg.fun_mul (hasDerivAt_id' r)).fun_sub (hψ_comp r hr)
    refine (hnum.fun_div (hasDerivAt_sq_id r) (pow_ne_zero 2 hr_pos.ne')).congr_deriv ?_
    simp only [χ'']; field_simp [hr_pos.ne']; ring
  have hcr_eq : ∀ t, ∀ r ∈ Set.Icc s₀ Rp,
      derivWithin (fun ρ ↦ ctilde ρ t) (Set.Icc s₀ Rp) r = Real.exp (-μ * t) * χ' r :=
    fun t r hr ↦ ((hχ_d r hr).const_mul (Real.exp (-μ * t))).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hlt r hr)
  have hcrr_eq : ∀ t, ∀ r ∈ Set.Icc s₀ Rp,
      derivWithin (fun ρ ↦ derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc s₀ Rp) ρ)
        (Set.Icc s₀ Rp) r = Real.exp (-μ * t) * χ'' r := fun t r hr ↦
    ((((hχ'_d r hr).const_mul (Real.exp (-μ * t))).hasDerivWithinAt).congr
      (fun ρ hρ ↦ hcr_eq t ρ hρ) (hcr_eq t r hr)).derivWithin (uniqueDiffOn_Icc hlt r hr)
  have hψ_c : ContinuousOn ψ (Set.Icc 0 s₀) :=
    fun x hx ↦ (hψ_d x hx.1).continuousAt.continuousWithinAt
  have hψ'_c : ContinuousOn ψ' (Set.Icc 0 s₀) :=
    fun x hx ↦ (hψ'_d x hx.1).continuousAt.continuousWithinAt
  have hψ''_c : ContinuousOn ψ'' (Set.Icc 0 s₀) := (((continuous_const.mul hφ_c).continuousOn.add
    ((continuousOn_const.sub (continuous_shift_diag s₀
      (continuous_goursatKernelDu σ)).continuousOn).mul hφ_c.continuousOn)).add
      ((continuous_shift_diag s₀ (continuous_goursatKernel σ)).continuousOn.mul
        hφ'_c.continuousOn)).add (continuousOn_integral_lower_slice
          ((continuous_shift_pair s₀ (continuous_goursatKernelDuu σ)).mul
            (hφ_c.comp continuous_snd)).continuousOn)
  have hflip : MapsTo (fun r ↦ Rp - r) (Set.Icc s₀ Rp) (Set.Icc 0 s₀) := fun r hr ↦
    ⟨sub_nonneg.mpr hr.2, by dsimp only [s₀] at hr ⊢; linarith [hr.1]⟩
  have hsub : ContinuousOn (fun r ↦ Rp - r) (Set.Icc s₀ Rp) :=
    (continuous_const.sub continuous_id).continuousOn
  have hχ_c : ContinuousOn χ (Set.Icc s₀ Rp) :=
    fun r hr ↦ (hχ_d r hr).continuousAt.continuousWithinAt
  have hχ'_c : ContinuousOn χ' (Set.Icc s₀ Rp) :=
    fun r hr ↦ (hχ'_d r hr).continuousAt.continuousWithinAt
  have hχ''_c : ContinuousOn χ'' (Set.Icc s₀ Rp) :=
    ((((hψ''_c.comp hsub hflip).mul (continuousOn_id.pow 2)).add
      ((continuousOn_const.mul (hψ'_c.comp hsub hflip)).mul continuousOn_id)).add
      (continuousOn_const.mul (hψ_c.comp hsub hflip))).div (continuousOn_id.pow 3)
      fun r hr ↦ pow_ne_zero 3 (lt_of_lt_of_le hs₀_pos hr.1).ne'
  have hψ0 : ψ 0 = 1 := by simp [ψ, φ]
  have hκs : k * s₀ = Real.pi / 2 := by dsimp only [k]; field_simp [hs₀_pos.ne']
  have hψs : ψ s₀ = 0 := by
    simp only [ψ, φ, hκs, Real.cos_pi_div_two, sub_self, zero_add]
    rw [show (fun y ↦ goursatKernel σ 0 (s₀ - y) * Real.cos (k * y)) = fun _ ↦ 0 from
      funext fun y ↦ by rw [goursatKernel_zero_left, zero_mul], intervalIntegral.integral_zero]
  have hs1 : Rp - s₀ = s₀ := by dsimp only [s₀]; ring
  have hψ's_neg : ψ' s₀ < 0 := by
    have hσ_pos : 0 < σ := div_pos hlam hD
    have hint_nn : 0 ≤ ∫ y in (0 : ℝ)..s₀, goursatKernelDu σ 0 (s₀ - y) * φ y := by
      refine intervalIntegral.integral_nonneg hs₀_pos.le fun y hy ↦ ?_
      rw [goursatKernelDu_def]; simp only [zero_pow two_ne_zero, mul_zero, zero_mul, sub_zero]
      exact mul_nonneg (mul_nonneg hσ_pos.le (normalizedBesselI_pos_of_nonneg 1
        (mul_nonneg hσ_pos.le (sq_nonneg (s₀ - y)))).le) (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [mul_nonneg hk_pos.le hy.1, Real.pi_pos],
          by rw [← hκs]; exact mul_le_mul_of_nonneg_left hy.2 hk_pos.le⟩)
    rw [show ψ' s₀ = -k - ∫ y in (0 : ℝ)..s₀, goursatKernelDu σ 0 (s₀ - y) * φ y by
      simp only [ψ', φ', hκs, Real.sin_pi_div_two, sub_self, goursatKernel_zero_left, zero_mul,
        add_zero]; ring]
    linarith
  have hχ's_pos : 0 < χ' s₀ := by
    simp only [χ', hs1, hψs, sub_zero]
    rw [show (-ψ' s₀ * s₀) / s₀ ^ 2 = -ψ' s₀ / s₀ by field_simp [hs₀_pos.ne']]
    exact div_pos (neg_pos.mpr hψ's_neg) hs₀_pos
  set Ω_pos : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ rp p.2 ≤ p.1 ∧ p.1 ≤ Rp}
  have hexp_c : Continuous (fun p : ℝ × ℝ ↦ Real.exp (-μ * p.2)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_snd)
  refine ⟨rp, ctilde, μ, χ' s₀, rfl, hχ's_pos, fun _ ↦ by simp [ctilde, χ, hψ0],
      fun t ↦ hcr_eq t s₀ ⟨le_rfl, hlt.le⟩, fun _ _ ↦ by simp [rp], ?_, ?_⟩
  · refine
      { interface_bounds := fun _ _ ↦ ⟨hs₀_pos.le, hlt⟩, interface_cont := continuousOn_const
        interface_diff := fun _ _ ↦ differentiableAt_const s₀
        interface_deriv_cont :=
          (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ deriv_const _ _
        state_cont := hexp_c.continuousOn.mul (hχ_c.comp continuousOn_fst fun _ hp ↦ by
          have hp' := mem_batterySphericalDomain.mp hp; exact ⟨hp'.2.1, hp'.2.2⟩)
        state_diff_r := fun t _ r hr ↦
          ((hχ_d r hr).const_mul (Real.exp (-μ * t))).hasDerivWithinAt.differentiableWithinAt
        state_diff_rr := fun t _ r hr ↦ ((((hχ'_d r hr).const_mul
          (Real.exp (-μ * t))).hasDerivWithinAt).congr (fun ρ hρ ↦ hcr_eq t ρ hρ)
          (hcr_eq t r hr)).differentiableWithinAt
        deriv_r_cont := (hexp_c.continuousOn.mul (hχ'_c.comp continuousOn_fst fun _
          (hp : _ ∈ Ω_pos) ↦ ⟨hp.2.1, hp.2.2⟩)).congr fun p (hp : p ∈ Ω_pos) ↦
            hcr_eq p.2 p.1 ⟨hp.2.1, hp.2.2⟩
        deriv_rr_cont := (hexp_c.continuousOn.mul (hχ''_c.comp continuousOn_fst fun _
          (hp : _ ∈ Ω_pos) ↦ ⟨hp.2.1, hp.2.2⟩)).congr fun p (hp : p ∈ Ω_pos) ↦
            hcrr_eq p.2 p.1 ⟨hp.2.1, hp.2.2⟩
        pde := ?_, bc_interface := ?_, bc_surface := ?_ }
    · intro t _ r hr
      have hr_Icc : r ∈ Set.Icc s₀ Rp := ⟨hr.1.le, hr.2⟩
      have hr_pos : 0 < r := lt_of_lt_of_le hs₀_pos hr.1.le; have hr_gt : s₀ < r := hr.1
      have hflux : derivWithin
          (fun ρ ↦ ρ ^ 2 * derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc s₀ Rp) ρ)
          (Set.Icc s₀ Rp) r = Real.exp (-μ * t) * (r * ψ'' (Rp - r)) := by
        have hcr : HasDerivWithinAt (fun ρ ↦ derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc s₀ Rp) ρ)
            (Real.exp (-μ * t) * χ'' r) (Set.Icc s₀ Rp) r :=
          (((hχ'_d r hr_Icc).const_mul (Real.exp (-μ * t))).hasDerivWithinAt).congr
            (fun ρ hρ ↦ hcr_eq t ρ hρ) (hcr_eq t r hr_Icc)
        have hm := ((hasDerivAt_sq_id r).hasDerivWithinAt.fun_mul hcr).derivWithin
          (uniqueDiffOn_Icc hlt r hr_Icc)
        rw [hm, hcr_eq t r hr_Icc]; simp only [χ', χ'']; field_simp [hr_pos.ne']; ring
      have htime : HasDerivAt (fun τ ↦ ctilde r τ) (-μ * ctilde r t) t := by
        have hlin : HasDerivAt (fun τ ↦ -μ * τ) (-μ) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-μ)
        exact (hlin.exp.mul_const (χ r)).congr_deriv (by simp only [ctilde]; ring)
      refine htime.congr_deriv ?_; rw [hflux]
      have hP_eq : batteryGainP D Rp lam s₀ r =
          (Rp / r) * (D * goursatKernelDv σ (s₀ - (Rp - r)) s₀) := by
        have hbt := batteryTransformedGainP_eq_p_deriv (D := D) (Rp := Rp) (lam := lam)
          (st := s₀) (x := Rp - r) hRp (by dsimp only [s₀] at hr_gt ⊢; linarith) hlt.le
        rw [batteryTransformedGainP_def, show Rp - (Rp - r) = r by ring, hs1] at hbt
        field_simp [hRp.ne', hr_pos.ne'] at hbt ⊢; linarith
      have hode := hψ_ode (Rp - r) ⟨sub_nonneg.mpr hr.2, by dsimp only [s₀] at hr_gt ⊢; linarith⟩
      dsimp only [ctilde, χ, rp]; rw [hP_eq, sub_self]
      symm
      calc (D / r ^ 2) * (Real.exp (-μ * t) * (r * ψ'' (Rp - r))) -
              (Rp / r * (D * goursatKernelDv σ (s₀ - (Rp - r)) s₀)) *
                (Real.exp (-μ * t) * (ψ 0 / Rp))
          = (Real.exp (-μ * t) / r) *
              (D * ψ'' (Rp - r) - D * goursatKernelDv σ (s₀ - (Rp - r)) s₀ * ψ 0) := by
            field_simp [hRp.ne', hr_pos.ne']
        _ = (Real.exp (-μ * t) / r) * (-μ * ψ (Rp - r)) := by rw [hode]
        _ = -μ * (Real.exp (-μ * t) * (ψ (Rp - r) / r)) := by ring
    · intro t _; simp only [ctilde, rp, χ, hs1, hψs, zero_div, mul_zero]
    · intro t _; rw [hcr_eq t Rp ⟨hlt.le, le_rfl⟩]
      have hψ'0 : ψ' 0 = (σ / 2) * s₀ * ψ 0 := by
        simp only [ψ', ψ, φ', φ, sub_zero, intervalIntegral.integral_same, add_zero, mul_zero,
          Real.sin_zero, Real.cos_zero, mul_one, zero_add, goursatKernel_diag]
      simp only [ctilde, rp, χ, χ', sub_self, hψ'0, batteryGainQ_def]
      rw [hs1]; dsimp only [σ]; field_simp [hRp.ne', hD.ne']; ring
  · rw [battery_weighted_l2_eq_cartesian Rp rp ctilde 0,
      show Rp - rp 0 = s₀ from by dsimp only [rp, s₀]; ring,
      show (∫ x in (0 : ℝ)..s₀, batteryCoordU Rp ctilde x 0 ^ 2) = ∫ x in (0 : ℝ)..s₀, ψ x ^ 2
        from intervalIntegral.integral_congr fun x hx ↦ by
          rw [Set.uIcc_of_le hs₀_pos.le] at hx
          have hRx_pos : 0 < Rp - x := by dsimp only [s₀] at hx; linarith [hx.2]
          simp only [batteryCoordU_def, ctilde, χ, mul_zero, Real.exp_zero, one_mul,
            sub_sub_cancel]
          field_simp [hRx_pos.ne']]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hψ_c 0 ⟨le_rfl, hs₀_pos.le⟩) (1 / 2) (by norm_num)
    set b := min s₀ (δ / 2); have hb_pos : 0 < b := lt_min hs₀_pos (half_pos hδ_pos)
    have hb_le : b ≤ s₀ := min_le_left _ _
    have hint_ψ : ContinuousOn (fun x ↦ ψ x ^ 2) (Set.Icc 0 s₀) := hψ_c.pow 2
    have hlower : ∫ x in (0 : ℝ)..b, (1 / 4 : ℝ) ≤ ∫ x in (0 : ℝ)..b, ψ x ^ 2 :=
      intervalIntegral.integral_mono_on hb_pos.le intervalIntegrable_const
        ((hint_ψ.mono (Set.Icc_subset_Icc_right hb_le)).intervalIntegrable_of_Icc hb_pos.le)
        fun x hx ↦ by
          have hclose := hδ ⟨hx.1, hx.2.trans hb_le⟩ (by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
            exact lt_of_le_of_lt hx.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)))
          rw [hψ0, Real.dist_eq, abs_lt] at hclose; nlinarith
    have htail : 0 ≤ ∫ x in b..s₀, ψ x ^ 2 :=
      intervalIntegral.integral_nonneg hb_le fun _ _ ↦ sq_nonneg _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      ((hint_ψ.mono (Set.Icc_subset_Icc_right hb_le)).intervalIntegrable_of_Icc hb_pos.le)
      ((hint_ψ.mono (Set.Icc_subset_Icc_left hb_pos.le)).intervalIntegrable_of_Icc hb_le)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hlower; linarith

/-- Non-vacuity witness: for any positive `(D, Rₚ, λ)`, there exists a nontrivial classical
spherical estimation-error solution with nonincreasing core radius `rₚ(t) = Rₚ / 2` and strictly
positive initial weighted `L²` norm. -/
theorem exists_nontrivial_batterySphericalError
    {D Rp lam : ℝ} (hD : 0 < D) (hRp : 0 < Rp) (hlam : 0 < lam) :
    ∃ (rp : ℝ → ℝ) (ctilde : ℝ → ℝ → ℝ),
      (∀ t > 0, deriv rp t ≤ 0) ∧
      IsBatterySphericalError D Rp lam rp ctilde ∧
      0 < ∫ r in rp 0..Rp, r ^ 2 * ctilde r 0 ^ 2 := by
  obtain ⟨rp, ctilde, _, _, _, _, _, _, hnoninc, hsol, henergy⟩ :=
    exists_battery_eigenmode hD hRp hlam
  exact ⟨rp, ctilde, hnoninc, hsol, henergy⟩

private lemma batteryObserver_of_eigenmode
    {epsPos RpPos LPos DPos F cα cβ lam : ℝ} (hD : 0 < DPos) (hRp : 0 < RpPos) (hlam : 0 < lam) :
    ∃ (κ : ℝ) (chatPos : ℝ → ℝ → ℝ), 0 < κ ∧
      IsBatteryPosObserver epsPos RpPos LPos DPos F cα cβ κ (fun _ ↦ 0) (fun _ ↦ cβ)
        (fun _ ↦ RpPos / 2) (batteryGainP DPos RpPos lam) (batteryGainQ DPos RpPos lam)
        chatPos ∧
      0 < ∫ r in (RpPos / 2)..RpPos, r ^ 2 * (cβ - chatPos r 0) ^ 2 := by
  obtain ⟨rp, ctilde, μ, d0, hrp_eq, hd0_pos, hct_surf, hct_dr_rp, _, hsol, henergy⟩ :=
    exists_battery_eigenmode hD hRp hlam
  subst hrp_eq; set κ : ℝ := DPos * d0 * RpPos
  set chatPos : ℝ → ℝ → ℝ := fun r t ↦ cβ - ctilde r t
  have hIcc_lt : RpPos / 2 < RpPos := by linarith
  have hsub_r : ∀ t > 0, ∀ r ∈ Set.Icc (RpPos / 2) RpPos,
      derivWithin (fun ξ ↦ chatPos ξ t) (Set.Icc (RpPos / 2) RpPos) r =
        -derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (RpPos / 2) RpPos) r := fun t ht r hr ↦ by
    simpa [chatPos] using ((hasDerivWithinAt_const r (Set.Icc (RpPos / 2) RpPos) cβ).fun_sub
      (hsol.state_diff_r t ht r hr).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hIcc_lt r hr)
  have hsub_rr : ∀ t > 0, ∀ r ∈ Set.Icc (RpPos / 2) RpPos,
      derivWithin (fun ρ ↦ derivWithin (fun ξ ↦ chatPos ξ t) (Set.Icc (RpPos / 2) RpPos) ρ)
          (Set.Icc (RpPos / 2) RpPos) r =
        -derivWithin (fun ρ ↦ derivWithin (fun ξ ↦ ctilde ξ t) (Set.Icc (RpPos / 2) RpPos) ρ)
          (Set.Icc (RpPos / 2) RpPos) r := fun t ht r hr ↦ by
    rw [derivWithin_congr (fun ρ hρ ↦ hsub_r t ht ρ hρ) (hsub_r t ht r hr)]
    exact (hsol.state_diff_rr t ht r hr).hasDerivWithinAt.neg.derivWithin
      (uniqueDiffOn_Icc hIcc_lt r hr)
  refine ⟨κ, chatPos, by positivity, ?_, by simpa [chatPos] using henergy⟩
  refine
    { rphat_bounds := fun _ _ ↦ ⟨by positivity, hIcc_lt⟩, rphat_cont := continuousOn_const
      rphat_diff := fun _ _ ↦ differentiableAt_const _
      rphat_deriv_cont := (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ deriv_const _ _
      chatPos_cont := continuousOn_const.sub hsol.state_cont
      chatPos_diff_r := fun t ht r hr ↦
        (hasDerivWithinAt_const r _ cβ).differentiableWithinAt.sub (hsol.state_diff_r t ht r hr)
      chatPos_diff_rr := fun t ht r hr ↦ ((hsol.state_diff_rr t ht r hr).neg.congr
        (fun ρ hρ ↦ hsub_r t ht ρ hρ) (hsub_r t ht r hr))
      chatPos_deriv_r_cont := hsol.deriv_r_cont.neg.congr fun p hp ↦ hsub_r p.2 hp.1 p.1 hp.2
      chatPos_deriv_rr_cont := hsol.deriv_rr_cont.neg.congr fun p hp ↦ hsub_rr p.2 hp.1 p.1 hp.2
      chatPos_pde := ?_, chatPos_bc_int := fun t ht ↦ by
        dsimp only [chatPos]; rw [hsol.bc_interface t ht, sub_zero]
      chatPos_bc_surf := ?_, rphat_ode := ?_ }
  · intro t ht r hr
    have hr_Icc : r ∈ Set.Icc (RpPos / 2) RpPos := ⟨hr.1.le, hr.2⟩
    have hflux_neg : derivWithin (fun ρ ↦ ρ ^ 2 * derivWithin (fun ξ ↦ chatPos ξ t)
          (Set.Icc (RpPos / 2) RpPos) ρ) (Set.Icc (RpPos / 2) RpPos) r =
        -derivWithin (fun ρ ↦ ρ ^ 2 * derivWithin (fun ξ ↦ ctilde ξ t)
          (Set.Icc (RpPos / 2) RpPos) ρ) (Set.Icc (RpPos / 2) RpPos) r := by
      rw [derivWithin_congr (fun ρ hρ ↦ by rw [hsub_r t ht ρ hρ, mul_neg])
        (by rw [hsub_r t ht r hr_Icc, mul_neg])]
      exact ((hasDerivAt_sq_id r).differentiableAt.differentiableWithinAt.mul
        (hsol.state_diff_rr t ht r hr_Icc)).hasDerivWithinAt.neg.derivWithin
        (uniqueDiffOn_Icc hIcc_lt r hr_Icc)
    refine ((hasDerivAt_const t cβ).sub (hsol.pde t ht r hr)).congr_deriv ?_
    rw [hflux_neg]; simp only [chatPos, sub_sub_cancel]; ring
  · intro t ht; rw [hsub_r t ht RpPos ⟨hIcc_lt.le, le_rfl⟩]
    have hbc := hsol.bc_surface t ht
    simp only [chatPos, sub_sub_cancel, molarFluxPos_def, zero_div, neg_zero]
    linear_combination -hbc
  · intro t ht; have h1 := hsub_r t ht (RpPos / 2) ⟨le_rfl, hIcc_lt.le⟩
    rw [hct_dr_rp t] at h1; rw [deriv_const, mul_zero, h1]; dsimp only [chatPos]
    rw [sub_sub_cancel, hct_surf t]; simp only [κ]; field_simp [hRp.ne']; ring

/-- Joint non-vacuity witness on positive Table 3 LFP parameters: exhibits a concrete equilibrium
SPM plant (`IsSPMBatterySolution` and `IsBatteryPosPlant` with `I ≡ 0`, `cPos ≡ cβ`,
`rₚ ≡ R_{p,+}/2`) together with a positive interface gain `κ > 0` and nontrivial PDE-ODE observer
(`IsBatteryPosObserver`) satisfying all hypotheses of
`theorem3_battery_observer_exp_stable_of_plant` with strictly positive initial weighted `L²`
estimation error energy. -/
theorem exists_nontrivial_battery_plant_and_observer :
    ∃ (κ : ℝ) (chatPos : ℝ → ℝ → ℝ), 0 < κ ∧
      IsSPMBatterySolution 0.33 (50e-6) (11e-6) (9e-14)
        0.27 (74e-6) (52e-9) (8e-18) 96487 (0.048 * 20950) (0.892 * 20950)
        (fun _ ↦ 0) (fun _ ↦ 26e-9) (fun _ _ ↦ 13880) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ 0.892 * 20950) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      IsBatteryPosPlant 0.27 (52e-9) (74e-6) (8e-18) 96487 (0.892 * 20950)
        (fun _ ↦ 0) (fun _ ↦ 26e-9) (fun _ _ ↦ 0.892 * 20950) ∧
      IsBatteryPosObserver 0.27 (52e-9) (74e-6) (8e-18) 96487
        (0.048 * 20950) (0.892 * 20950) κ (fun _ ↦ 0) (fun _ ↦ 0.892 * 20950)
        (fun _ ↦ 26e-9) (batteryGainP (8e-18) (52e-9) 1) (batteryGainQ (8e-18) (52e-9) 1)
        chatPos ∧
      (∀ t > 0, (fun _ : ℝ ↦ (0.892 * 20950 : ℝ)) t =
        (fun _ _ : ℝ ↦ (0.892 * 20950 : ℝ)) (52e-9) t) ∧
      (∀ t > 0, deriv (fun _ : ℝ ↦ (26e-9 : ℝ)) t ≤ 0) ∧
      0 < ∫ r in (26e-9 : ℝ)..(52e-9 : ℝ),
        r ^ 2 * ((0.892 * 20950 : ℝ) - chatPos r 0) ^ 2 := by
  have hspm := exists_nontrivial_isSPMBatterySolution
  have hplant : IsBatteryPosPlant 0.27 (52e-9) (74e-6) (8e-18) 96487 (0.892 * 20950)
      (fun _ ↦ 0) (fun _ ↦ 26e-9) (fun _ _ ↦ 0.892 * 20950) :=
    isBatteryPosPlant_of_isSPMBatterySolution hspm (by norm_num) (fun _ _ ↦ by simp [deriv_const])
      ((continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ deriv_const _ _)
      (fun _ _ r _ ↦ (hasDerivWithinAt_const r _ (0 : ℝ)).differentiableWithinAt)
      continuousOn_const ((continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦
        (hasDerivWithinAt_const p.1 (Set.Icc (26e-9 : ℝ) (52e-9 : ℝ)) (0 : ℝ)).derivWithin
          (uniqueDiffOn_Icc (by norm_num) p.1 hp.2))
  obtain ⟨κ, chatPos, hκ_pos, hobs, henergy⟩ := batteryObserver_of_eigenmode
    (epsPos := 0.27) (RpPos := 52e-9) (LPos := 74e-6) (DPos := 8e-18) (F := 96487)
    (cα := 0.048 * 20950) (cβ := 0.892 * 20950) (lam := 1) (by norm_num) (by norm_num) one_pos
  rw [show ((52e-9 : ℝ) / 2) = 26e-9 by norm_num] at hobs henergy
  exact ⟨κ, chatPos, hκ_pos, hspm, hplant, hobs, fun _ _ ↦ rfl, fun _ _ ↦ by simp [deriv_const],
    henergy⟩

end Papers.arxiv_2111_11617

end

end
