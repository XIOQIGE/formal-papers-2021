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

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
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
# Section 3.1.3: Stefan Backstepping Observer Lyapunov Stability and Theorem 1

Formalizes Section 3.1.3 (`V = V₁ + V₂`) and Theorem 1 of Koga and
Krstic (`arXiv:2111.11617v1`) under standard Lean axioms: moving-boundary Lyapunov functionals
`stefanTargetV1`, `stefanTargetV2`, `stefanTargetV`, exact `L²`/`H¹` norm equivalence, exponential
decay of `stefanTargetV` and `stefanErrorH1Norm`, direct plant-observer Theorem 1, and a joint
non-vacuity witness.

## Source correspondence

* `root.tex` (`arXiv:2111.11617v1`), Section 3.1.3:
  Theorem `\label{ch34-observer}` and stability analysis lines 455–538.

## Formalization Notes

* `root.tex` line 525 states Agmon's inequality as `w(0, t)² ≤ 4 s_r ‖w‖²` (missing the
  derivative and with an extra factor of 4; the sharp inequality `w(0, t)² ≤ s_r ‖w_x‖²` gives
  the bound `(λ s_r / (4 α)) ‖w_x‖² ≤ (λ s_r / α) ‖w_x‖²`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open PDE.Backstepping PDE

namespace Papers.arxiv_2111_11617

/-! ### 1. Lyapunov Functionals and Spatial `H¹` Error Norm -/

/-- First moving-boundary Lyapunov term `V₁(t) = (1 / 2) ∫_0^{s(t)} w(x, t)² dx`. -/
def stefanTargetV1 (α lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2

/-- Definitional unfolding of `stefanTargetV1`. -/
theorem stefanTargetV1_def (α lam : ℝ) (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    stefanTargetV1 α lam s u t =
      (1 / 2) * ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2 := by rfl

/-- Second moving-boundary Lyapunov term `V₂(t) = (1 / 2) ∫_0^{s(t)} w_x(x, t)² dx`. -/
def stefanTargetV2 (α lam : ℝ) (s : ℝ → ℝ) (u ux : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2

/-- Definitional unfolding of `stefanTargetV2`. -/
theorem stefanTargetV2_def (α lam : ℝ) (s : ℝ → ℝ) (u ux : ℝ → ℝ → ℝ) (t : ℝ) :
    stefanTargetV2 α lam s u ux t =
      (1 / 2) * ∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2 := by rfl

/-- Total `H¹`-equivalent moving-boundary Lyapunov functional `V(t) = V₁(t) + V₂(t)`. -/
def stefanTargetV (α lam : ℝ) (s : ℝ → ℝ) (u ux : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  stefanTargetV1 α lam s u t + stefanTargetV2 α lam s u ux t

/-- Definitional unfolding of `stefanTargetV`. -/
theorem stefanTargetV_def (α lam : ℝ) (s : ℝ → ℝ) (u ux : ℝ → ℝ → ℝ) (t : ℝ) :
    stefanTargetV α lam s u ux t =
      stefanTargetV1 α lam s u t + stefanTargetV2 α lam s u ux t := by rfl

/-- Spatial `H¹` estimation-error norm squared: `∫_0^{s(t)} u² dx + ∫_0^{s(t)} u_x² dx`. -/
def stefanErrorH1Norm (s : ℝ → ℝ) (u ux : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..s t, u x t ^ 2) + ∫ x in (0 : ℝ)..s t, ux x t ^ 2

/-- Definitional unfolding of `stefanErrorH1Norm`. -/
theorem stefanErrorH1Norm_def (s : ℝ → ℝ) (u ux : ℝ → ℝ → ℝ) (t : ℝ) :
    stefanErrorH1Norm s u ux t =
      (∫ x in (0 : ℝ)..s t, u x t ^ 2) + ∫ x in (0 : ℝ)..s t, ux x t ^ 2 := by rfl

/-! ### 2. Private Continuity, Kernel, and Moving-Boundary Calculus Helpers -/

private lemma continuousOn_stefanSlice {s : ℝ → ℝ} {f : ℝ → ℝ → ℝ} {t b : ℝ}
    (ht : 0 ≤ t) (hb : b ≤
      s t) (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn (fun y ↦ f y t) (Set.Icc 0 b) :=
  hf.comp (continuousOn_id.prodMk continuousOn_const)
    fun _ hy ↦ mem_stefanClosedDomain_iff.mpr ⟨ht, hy.1, hy.2.trans hb⟩

private lemma continuousOn_stefan3 {s : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ f q.1 q.2.1)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
  hf.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn fun _ h ↦ h

private lemma continuousOn_integral_upper_param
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

private lemma continuousOn_integral_moving_stefan {s : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hs_pos : ∀ t ≥ 0, 0 < s t) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..s t, F x t) (Set.Ici 0) :=
  continuousOn_integral_upper_param (fun t ht ↦ (hs_pos t ht).le) hs_cont
    (hF.mono fun _ hp ↦ mem_stefanClosedDomain_iff.mpr ⟨hp.1, hp.2.1, hp.2.2⟩)

private lemma continuousOn_integral_lower_slice {b : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Set.Icc 0 b ×ˢ Set.Icc 0 b)) :
    ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x, F x y) (Set.Icc 0 b) :=
  continuousOn_integral_upper_param (fun _ hx ↦ hx.1) continuousOn_id
    (hF.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.trans hq.1.2⟩)

private lemma continuousOn_volterra_param {s : ℝ → ℝ} {K : ℝ × ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hK : Continuous K) (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s)) :
    ContinuousOn
      (fun q : ℝ × ℝ × ℝ ↦ ∫ y in (0 : ℝ)..q.1, K (q.2.2 - q.1, q.2.2 - y) * f y q.2.1)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
  continuousOn_integral_upper_param (fun _ hq ↦ (mem_stefanClosedDomain_iff.mp hq).2.1)
    continuous_fst.continuousOn <| (hK.comp (((continuous_snd.comp
      (continuous_snd.comp continuous_snd)).sub (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_fst))
      ).continuousOn.mul (hf.comp (continuous_fst.prodMk (continuous_fst.comp
        (continuous_snd.comp continuous_snd))).continuousOn fun _ hr ↦
          let ⟨ht, _, hxle⟩ := mem_stefanClosedDomain_iff.mp hr.1
          mem_stefanClosedDomain_iff.mpr ⟨ht, hr.2.1, hr.2.2.trans hxle⟩)

private lemma exists_uIcc_mvt {f f' : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.uIcc a b))
    (hfd : ∀ x ∈ Set.Ioo (min a b) (max a b), HasDerivAt f (f' x) x) :
    ∃ c ∈ Set.uIcc a b, f b - f a = f' c * (b - a) := by
  rcases lt_trichotomy a b with h | rfl | h
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' h (Set.uIcc_of_le h.le ▸ hf)
      fun x hx ↦ hfd x (by rwa [min_eq_left h.le, max_eq_right h.le])
    exact ⟨c, Set.uIcc_of_le h.le ▸ Set.Ioo_subset_Icc_self hc,
      by have hne := sub_ne_zero.mpr h.ne'; field_simp [hne] at he; linarith⟩
  · exact ⟨a, Set.left_mem_uIcc, by ring⟩
  · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' h (Set.uIcc_of_ge h.le ▸ hf)
      fun x hx ↦ hfd x (by rwa [min_eq_right h.le, max_eq_left h.le])
    exact ⟨c, Set.uIcc_of_ge h.le ▸ Set.Ioo_subset_Icc_self hc,
      by have hne := sub_ne_zero.mpr h.ne'; field_simp [hne] at he; linarith⟩

private lemma exists_nhd_lt_s {s : ℝ → ℝ} (hs_cont : ContinuousOn s (Set.Ici 0))
    {t x : ℝ} (ht : 0 < t) (hx : x < s t) :
    ∃ δ > 0, ∀ τ ∈ Set.Icc (t - δ) (t + δ), 0 < τ ∧ x < s τ := by
  obtain ⟨rs, hrs, hball⟩ := Metric.continuousAt_iff.mp (hs_cont.continuousAt (Ici_mem_nhds ht))
    ((s t - x) / 2) (half_pos (sub_pos.mpr hx))
  refine ⟨min (t / 2) (rs / 2), lt_min (half_pos ht) (half_pos hrs), fun τ hτ ↦ ⟨?_, ?_⟩⟩
  · linarith [hτ.1, min_le_left (t / 2) (rs / 2)]
  · have h1 : dist τ t < rs := (Real.dist_eq _ _ ▸ abs_le.mpr
      ⟨by linarith [hτ.1, min_le_right (t / 2) (rs / 2)],
       by linarith [hτ.2, min_le_right (t / 2) (rs / 2)]⟩).trans_lt (half_lt_self hrs)
    linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hball h1)).1]

private lemma hasDerivAt_integral_ball {c r : ℝ} (hr : 0 < r) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (c - r) (c + r))) :
    HasDerivAt (fun t ↦ ∫ τ in c..t, g τ) (g c) c := by
  let gt : ℝ → ℝ := fun τ ↦ g (min (max τ (c - r)) (c + r))
  have hgt : Continuous gt := hg.comp_continuous ((continuous_id.max continuous_const).min
    continuous_const) fun τ ↦ ⟨le_min (le_max_right τ _) (by linarith), min_le_right _ _⟩
  refine ((intervalIntegral.integral_hasDerivAt_right (hgt.intervalIntegrable c c)
    hgt.stronglyMeasurable.stronglyMeasurableAtFilter hgt.continuousAt).congr_deriv
    (by simp [gt, hr.le])).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (sub_lt_self c hr) (lt_add_of_pos_right c hr)] with t ht
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  have hτ' := Set.uIcc_subset_Icc ⟨sub_le_self c hr.le, le_add_of_nonneg_right hr.le⟩
    ⟨ht.1.le, ht.2.le⟩ hτ
  simp [gt, max_eq_left hτ'.1, min_eq_left hτ'.2]

private lemma hasDerivAt_of_integral_ball {c r : ℝ} (hr : 0 < r) {f g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (c - r) (c + r)))
    (heq : ∀ x ∈ Set.Ioo (c - r) (c + r), f x = f c + ∫ y in c..x, g y) :
    HasDerivAt f (g c) c :=
  ((hasDerivAt_integral_ball hr hg).const_add (f c)).congr_of_eventuallyEq
    (by filter_upwards [Ioo_mem_nhds (sub_lt_self c hr) (lt_add_of_pos_right c hr)]
      with x hx using heq x hx)

private lemma hasDerivAt_time_at_zero_of_Ioo {s : ℝ → ℝ} {f ft : ℝ → ℝ → ℝ}
    (hs_pos : ∀ t ≥ 0, 0 < s t) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s))
    (hft : ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 p.2) (stefanClosedDomain s))
    (hderiv : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ f x τ) (ft x t) t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) : HasDerivAt (fun τ ↦ f 0 τ) (ft 0 t₀) t₀ := by
  set m : ℝ := s t₀ / 2; have hm : 0 < m := half_pos (hs_pos t₀ ht₀.le)
  obtain ⟨δ, hδ, hδp⟩ := exists_nhd_lt_s hs_cont ht₀ (half_lt_self (hs_pos t₀ ht₀.le))
  have hbox : Set.Icc 0 m ×ˢ Set.Icc (t₀ - δ) (t₀ + δ) ⊆ stefanClosedDomain s := fun p ⟨hx, hτ⟩ ↦
    mem_stefanClosedDomain_iff.mpr ⟨(hδp p.2 hτ).1.le, hx.1, hx.2.trans (hδp p.2 hτ).2.le⟩
  have hmem : Set.Icc 0 m ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT hm) fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
  refine hasDerivAt_of_integral_ball hδ ((hft.mono hbox).comp (continuousOn_const.prodMk
    continuousOn_id) fun _ hτ ↦ ⟨⟨le_rfl, hm.le⟩, hτ⟩) fun t ht ↦ ?_
  have ht0 : t₀ ∈ Set.Icc (t₀ - δ) (t₀ + δ) := ⟨sub_le_self t₀ hδ.le, by linarith⟩
  have hsub := Set.uIcc_subset_Icc ht0 ⟨ht.1.le, ht.2.le⟩
  have hlim (τ) (hτ : τ ∈ Set.Icc (t₀ - δ) (t₀ + δ)) :
      Tendsto (fun x ↦ f x τ) (𝓝[>] 0) (𝓝 (f 0 τ)) :=
    (((hf.mono hbox).comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hx ↦ ⟨hx, hτ⟩).continuousWithinAt ⟨le_rfl, hm.le⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr hmem)
  have hrhs := ((intervalIntegral.continuousOn_integral_of_continuousOn (F := fun τ x ↦ ft x τ)
    ((hft.mono hbox).comp (continuousOn_snd.prodMk continuousOn_fst) fun _ hp ↦ ⟨hp.2, hp.1⟩)
    continuousOn_const continuousOn_const (fun _ _ ↦ ht0)
    fun _ _ ↦ ⟨ht.1.le, ht.2.le⟩).continuousWithinAt ⟨le_rfl, hm.le⟩).tendsto.mono_left
    (nhdsWithin_le_iff.mpr hmem)
  have hev : (fun x ↦ f x t - f x t₀) =ᶠ[𝓝[>] 0] fun x ↦ ∫ τ in t₀..t, ft x τ := by
    filter_upwards [Ioo_mem_nhdsGT hm] with x hx
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ hτ ↦ hderiv τ (hδp τ (hsub hτ)).1 x ⟨hx.1, hx.2.trans (hδp τ (hsub hτ)).2⟩)
      (((hft.mono hbox).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ hτ ↦ ⟨⟨hx.1.le, hx.2.le⟩, hsub hτ⟩).intervalIntegrable)).symm
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  linarith [tendsto_nhds_unique (((hlim t ⟨ht.1.le, ht.2.le⟩).sub (hlim t₀ ht0)).congr' hev) hrhs]

private lemma hasDerivAt_comp_snd_of_partial {G Gσ : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {t₀ s' d₁ δ η : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hs : HasDerivAt s s' t₀)
    (hG_t : HasDerivAt (fun t ↦ G t (s t₀)) d₁ t₀)
    (hG_σ : ∀ t ∈ Set.Ioo (t₀ - δ) (t₀ + δ), ∀ ξ ∈ Set.Ioo (s t₀ - η) (s t₀ + η),
      HasDerivAt (fun ζ ↦ G t ζ) (Gσ t ξ) ξ)
    (hGσ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ Gσ p.1 p.2) (t₀, s t₀)) :
    HasDerivAt (fun t ↦ G t (s t)) (d₁ + Gσ t₀ (s t₀) * s') t₀ := by
  suffices hdiff : HasDerivAt (fun t ↦ G t (s t) - G t (s t₀)) (Gσ t₀ (s t₀) * s') t₀ from
    (hG_t.add hdiff).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  rw [hasDerivAt_iff_tendsto_slope]
  have hmvt (t : ℝ) : ∃ ξ : ℝ,
      t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) → s t ∈ Set.Ioo (s t₀ - η) (s t₀ + η) →
      ξ ∈ Set.uIcc (s t₀) (s t) ∧ G t (s t) - G t (s t₀) = Gσ t ξ * (s t - s t₀) := by
    by_cases hc : t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) ∧ s t ∈ Set.Ioo (s t₀ - η) (s t₀ + η)
    · have hm : Set.uIcc (s t₀) (s t) ⊆ Set.Ioo (s t₀ - η) (s t₀ + η) := fun ζ hζ ↦
        ⟨lt_of_lt_of_le (lt_min (by linarith) hc.2.1) hζ.1,
         lt_of_le_of_lt hζ.2 (max_lt (by linarith) hc.2.2)⟩
      exact (exists_uIcc_mvt (fun ζ hζ ↦ (hG_σ t hc.1 ζ (hm hζ)).continuousAt.continuousWithinAt)
        fun ζ hζ ↦ hG_σ t hc.1 ζ (hm ⟨hζ.1.le, hζ.2.le⟩)).imp fun _ h _ _ ↦ h
    · exact ⟨s t₀, fun ht hst ↦ absurd ⟨ht, hst⟩ hc⟩
  choose ξ hξ using hmvt
  have hev : ∀ᶠ t in 𝓝[≠] t₀,
      t ∈ Set.Ioo (t₀ - δ) (t₀ + δ) ∧ s t ∈ Set.Ioo (s t₀ - η) (s t₀ + η) :=
    (Filter.Eventually.and (Ioo_mem_nhds (sub_lt_self t₀ hδ) (lt_add_of_pos_right t₀ hδ))
      (hs.continuousAt.eventually (Ioo_mem_nhds (sub_lt_self (s t₀) hη)
        (lt_add_of_pos_right (s t₀) hη)))).filter_mono nhdsWithin_le_nhds
  have hs_t := hs.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {t₀}ᶜ))
  have hξ_t : Tendsto ξ (𝓝[≠] t₀) (𝓝 (s t₀)) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [min_self] using (tendsto_const_nhds (x := s t₀)).min hs_t)
    (by simpa only [max_self] using (tendsto_const_nhds (x := s t₀)).max hs_t)
    (by filter_upwards [hev] with t ht using (hξ t ht.1 ht.2).1.1)
    (by filter_upwards [hev] with t ht using (hξ t ht.1 ht.2).1.2)
  refine ((hGσ_cont.tendsto.comp ((continuousAt_id.tendsto.mono_left
    nhdsWithin_le_nhds).prodMk_nhds hξ_t)).mul (hasDerivAt_iff_tendsto_slope.mp hs)).congr' ?_
  filter_upwards [hev] with t ht
  rw [slope_def_field, slope_def_field, sub_self, sub_zero, (hξ t ht.1 ht.2).2]
  dsimp only [Function.comp_apply, id_eq]; ring

private lemma hasDerivAt_goursatKernel_shift (σ x y S : ℝ) :
    HasDerivAt (fun z ↦ goursatKernel σ (z - x) (z - y))
      (goursatKernelDu σ (S - x) (S - y) + goursatKernelDv σ (S - x) (S - y)) S := by
  have harg : HasDerivAt (fun z ↦ σ * ((z - y) ^ 2 - (z - x) ^ 2))
      (σ * (2 * (S - y) - 2 * (S - x))) S :=
    (((((hasDerivAt_id S).sub_const y).pow 2).sub
      (((hasDerivAt_id S).sub_const x).pow 2)).const_mul σ).congr_deriv
      (by simp only [Nat.add_one_sub_one, pow_one, mul_one, id_eq, Nat.cast_ofNat])
  rw [show (fun z ↦ goursatKernel σ (z - x) (z - y)) = (fun z ↦ σ * (z - x)) *
      (normalizedBesselI 1 ∘ fun z ↦ σ * ((z - y) ^ 2 - (z - x) ^ 2))
      from funext fun z ↦ goursatKernel_def σ (z - x) (z - y)]
  refine ((((hasDerivAt_id S).sub_const x).const_mul σ).mul
    ((hasDerivAt_normalizedBesselI 1 _).comp S harg)).congr_deriv ?_
  rw [goursatKernelDu_def, goursatKernelDv_def]; simp only [Function.comp_apply, id_eq]; ring

private lemma hasDerivAt_volterra_shift_x {K K1 : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {S x : ℝ}
    (hx : x ∈ Set.Ioo 0 S) (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hK1 : Continuous (fun p : ℝ × ℝ ↦ K1 p.1 p.2))
    (hKd : ∀ u v : ℝ, HasDerivAt (fun ξ ↦ K ξ v) (K1 u v) u) (hf : ContinuousOn f (Set.Icc 0 S)) :
    HasDerivAt (fun ξ ↦ ∫ y in (0 : ℝ)..ξ, K (S - ξ) (S - y) * f y)
      (K (S - x) (S - x) * f x - ∫ y in (0 : ℝ)..x, K1 (S - x) (S - y) * f y) x :=
  let δ : ℝ := min (x / 2) ((S - x) / 2)
  let hf_R : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2)
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (x - δ) (x + δ) ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1} :=
    hf.comp continuousOn_snd fun _ hp ↦
      ⟨hp.2.1, hp.2.2.trans (by linarith [hp.1.2, min_le_right (x / 2) ((S - x) / 2), hx.2])⟩
  let hsub : Continuous (fun p : ℝ × ℝ ↦ (S - p.1, S - p.2)) :=
    (continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd)
  (hasDerivAt_integral_upper_self (a := 0) (x₀ := x) (δ := δ)
    (G := fun ξ y ↦ K (S - ξ) (S - y) * f y) (Gx := fun ξ y ↦ -K1 (S - ξ) (S - y) * f y)
    (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2))) hx.1 ((hK.comp hsub).continuousOn.mul
      hf_R) ((hK1.comp hsub).neg.continuousOn.mul hf_R) fun ξ y _ _ _ ↦
      (((hKd (S - ξ) (S - y)).comp ξ (by simpa using (hasDerivAt_id ξ).const_sub S)).mul_const
        (f y)).congr_deriv (by ring)).congr_deriv
    (by simp only [neg_mul, intervalIntegral.integral_neg]; ring)

private lemma hasDerivAt_volterra_shift_τ {K : ℝ → ℝ → ℝ} {s : ℝ → ℝ} {f ft : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
    (hs_pos : ∀ t ≥ 0, 0 < s t) (hs_cont : ContinuousOn s (Set.Ici 0))
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (stefanClosedDomain s))
    (hft : ContinuousOn (fun p : ℝ × ℝ ↦ ft p.1 p.2) (stefanClosedDomain s))
    (hd : ∀ t > 0, ∀ y ∈ Set.Ioo 0 (s t), HasDerivAt (fun r ↦ f y r) (ft y t) t)
    {τ x : ℝ} (hτ : 0 < τ) (hx : x ∈ Set.Ioo 0 (s τ)) (σ : ℝ) :
    HasDerivAt (fun r ↦ ∫ y in (0 : ℝ)..x, K (σ - x) (σ - y) * f y r)
      (∫ y in (0 : ℝ)..x, K (σ - x) (σ - y) * ft y τ) τ := by
  obtain ⟨δ, hδ, hbox_τ⟩ := exists_nhd_lt_s hs_cont hτ hx.2
  have hbox : Set.Icc 0 x ×ˢ Set.Icc (τ - δ) (τ + δ) ⊆ stefanClosedDomain s := fun p hp ↦
    mem_stefanClosedDomain_iff.mpr ⟨(hbox_τ p.2 hp.2).1.le, hp.1.1,
      hp.1.2.trans (hbox_τ p.2 hp.2).2.le⟩
  have hKc : Continuous (fun p : ℝ × ℝ ↦ K (σ - x) (σ - p.1)) :=
    hK.comp (continuous_const.prodMk (continuous_const.sub continuous_fst))
  refine hasDerivAt_integral_param_const (F := fun y r ↦ K (σ - x) (σ - y) * f y r)
    (Ft := fun y r ↦ K (σ - x) (σ - y) * ft y r) hx.1.le hδ (hKc.continuousOn.mul (hf.mono hbox))
    (hKc.continuousOn.mul (hft.mono hbox)) fun y hy r hr ↦ ?_
  have hrp := (hbox_τ r ⟨hr.1.le, hr.2.le⟩).1
  rcases hy.1.eq_or_lt with rfl | hy_pos
  · exact (hasDerivAt_time_at_zero_of_Ioo hs_pos hs_cont hf hft hd hrp).const_mul _
  · exact (hd r hrp y ⟨hy_pos, lt_of_le_of_lt hy.2 (hbox_τ r ⟨hr.1.le, hr.2.le⟩).2⟩).const_mul _

private lemma continuous_shift_pair (c : ℝ) {K : ℝ → ℝ → ℝ}
    (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ ↦ K (c - p.1) (c - p.2)) :=
  hK.comp ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))

private lemma continuous_stefanTargetKernelq (α lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ stefanTargetKernelq α lam p.1 p.2) := by
  simp only [stefanTargetKernelq_def]
  exact ((continuous_goursatKernelDu (-(lam / α))).add
    (continuous_goursatKernelDv (-(lam / α)))).neg

private lemma continuous_w_slice {α lam : ℝ} {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0))
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (stefanClosedDomain s))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ stefanTargetState α lam s u x t) (Set.Icc 0 (s t)) :=
  continuousOn_stefanSlice ht le_rfl (continuousOn_stefanTargetState hs_cont hu_cont)

private lemma continuous_wx_slice {α lam : ℝ} {s : ℝ → ℝ} {u ux : ℝ → ℝ → ℝ}
    (hs_cont : ContinuousOn s (Set.Ici 0))
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (stefanClosedDomain s))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (stefanClosedDomain s))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ stefanTargetStateDx α lam s u ux x t) (Set.Icc 0 (s t)) :=
  continuousOn_stefanSlice ht le_rfl (continuousOn_stefanTargetStateDx hs_cont hu_cont hux_cont)

private lemma continuous_wxx_slice {α lam : ℝ} {s : ℝ → ℝ} {u ux uxx : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (stefanClosedDomain s))
    (hux_cont : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (stefanClosedDomain s))
    (huxx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ uxx p.1 p.2) (stefanClosedDomain s))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ stefanTargetStateDxx α lam s u ux uxx x t) (Set.Icc 0 (s t)) := by
  have hu := continuousOn_stefanSlice ht le_rfl hu_cont
  have hux := continuousOn_stefanSlice ht le_rfl hux_cont
  have huxx := continuousOn_stefanSlice ht le_rfl huxx_cont
  have hd : Continuous (fun x ↦ goursatKernelDu (-(lam / α)) (s t - x) (s t - x)) :=
    (continuous_goursatKernelDu _).comp
      ((continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id))
  have hiv : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x,
      goursatKernelDuu (-(lam / α)) (s t - x) (s t - y) * u y t) (Set.Icc 0 (s t)) :=
    continuousOn_integral_lower_slice ((continuous_shift_pair (s t)
      (continuous_goursatKernelDuu _)).continuousOn.mul (hu.comp continuousOn_snd fun _ h ↦ h.2))
  exact (((huxx.sub (((continuousOn_const (c := lam / (2 * α))).mul
    ((continuousOn_const (c := s t)).sub continuousOn_id)).mul hux)).add
    (((continuousOn_const (c := lam / (2 * α))).sub hd.continuousOn).mul hu)).add hiv).congr
    fun _ _ ↦ by
      dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, id_eq]; rw [stefanTargetStateDxx_def]

private def stefanTargetKernelq1 (α lam u v : ℝ) : ℝ :=
  -(goursatKernelDuu (-(lam / α)) u v + goursatKernelDuv (-(lam / α)) u v)

private def stefanTargetKernelq11 (α lam u v : ℝ) : ℝ :=
  let σ : ℝ := -(lam / α)
  let θ : ℝ := σ * (v ^ 2 - u ^ 2)
  3 * σ ^ 2 * normalizedBesselI 2 θ -
    (6 * σ ^ 3 * u ^ 2 - 3 * σ ^ 3 * u * v) * normalizedBesselI 3 θ +
    (σ ^ 4 * u ^ 4 - σ ^ 4 * u ^ 3 * v) * normalizedBesselI 4 θ

private lemma continuous_stefanTargetKernelq1 (α lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ stefanTargetKernelq1 α lam p.1 p.2) :=
  ((continuous_goursatKernelDuu (-(lam / α))).add
    (continuous_goursatKernelDuv (-(lam / α)))).neg

private lemma continuous_stefanTargetKernelq11 (α lam : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ stefanTargetKernelq11 α lam p.1 p.2) := by
  have hθ : Continuous (fun p : ℝ × ℝ ↦ -(lam / α) * (p.2 ^ 2 - p.1 ^ 2)) :=
    continuous_const.mul ((continuous_snd.pow 2).sub (continuous_fst.pow 2))
  have hn2 := (continuous_normalizedBesselI 2).comp hθ
  have hn3 := (continuous_normalizedBesselI 3).comp hθ
  have hn4 := (continuous_normalizedBesselI 4).comp hθ
  have hc1 : Continuous (fun p : ℝ × ℝ ↦ 3 * (-(lam / α)) ^ 2 * normalizedBesselI 2
      (-(lam / α) * (p.2 ^ 2 - p.1 ^ 2))) := continuous_const.mul hn2
  have hc2 : Continuous (fun p : ℝ × ℝ ↦
      (6 * (-(lam / α)) ^ 3 * p.1 ^ 2 - 3 * (-(lam / α)) ^ 3 * p.1 * p.2) *
        normalizedBesselI 3 (-(lam / α) * (p.2 ^ 2 - p.1 ^ 2))) :=
    ((continuous_const.mul (continuous_fst.pow 2)).sub
      ((continuous_const.mul continuous_fst).mul continuous_snd)).mul hn3
  have hc3 : Continuous (fun p : ℝ × ℝ ↦
      ((-(lam / α)) ^ 4 * p.1 ^ 4 - (-(lam / α)) ^ 4 * p.1 ^ 3 * p.2) *
        normalizedBesselI 4 (-(lam / α) * (p.2 ^ 2 - p.1 ^ 2))) :=
    ((continuous_const.mul (continuous_fst.pow 4)).sub
      ((continuous_const.mul (continuous_fst.pow 3)).mul continuous_snd)).mul hn4
  exact (hc1.sub hc2).add hc3

private lemma hasDerivAt_stefanTargetKernelq_fst (α lam u v : ℝ) :
    HasDerivAt (fun x ↦ stefanTargetKernelq α lam x v) (stefanTargetKernelq1 α lam u v) u := by
  simpa only [stefanTargetKernelq_def, stefanTargetKernelq1] using
    (hasDerivAt_goursatKernelDu_add_Dv_fst (-(lam / α)) u v).fun_neg

private lemma hasDerivAt_stefanTargetKernelq1_fst (α lam u v : ℝ) :
    HasDerivAt (fun x ↦ stefanTargetKernelq1 α lam x v) (stefanTargetKernelq11 α lam u v) u := by
  let σ : ℝ := -(lam / α)
  have hp {n : ℕ} : HasDerivAt (fun x ↦ normalizedBesselI n (σ * (v ^ 2 - x ^ 2)))
      (-(σ * u) * normalizedBesselI (n + 1) (σ * (v ^ 2 - u ^ 2))) u := by
    have hph : HasDerivAt (fun x ↦ σ * (v ^ 2 - x ^ 2)) (σ * (0 - 2 * u)) u := by
      simpa using ((hasDerivAt_const u (v ^ 2)).sub (hasDerivAt_pow 2 u)).const_mul σ
    exact ((hasDerivAt_normalizedBesselI n (σ * (v ^ 2 - u ^ 2))).comp u hph).congr_deriv
      (by ring)
  have h1 : HasDerivAt (fun x : ℝ ↦ -3 * σ ^ 2 * x + σ ^ 2 * v) (-3 * σ ^ 2) u := by
    have h0 := ((hasDerivAt_id' u).const_mul (-3 * σ ^ 2)).add_const (σ ^ 2 * v)
    exact (h0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ σ ^ 3 * x ^ 3 - σ ^ 3 * x ^ 2 * v)
      (3 * σ ^ 3 * u ^ 2 - 2 * σ ^ 3 * u * v) u :=
    ((((hasDerivAt_pow 3 u).const_mul (σ ^ 3)).sub
      (((hasDerivAt_pow 2 u).const_mul (σ ^ 3)).mul_const v))).congr_deriv (by ring)
  have hsum : (fun x ↦ stefanTargetKernelq1 α lam x v) = fun x ↦
      -((-3 * σ ^ 2 * x + σ ^ 2 * v) * normalizedBesselI 2 (σ * (v ^ 2 - x ^ 2)) +
        (σ ^ 3 * x ^ 3 - σ ^ 3 * x ^ 2 * v) * normalizedBesselI 3 (σ * (v ^ 2 - x ^ 2))) := by
    ext x; simp only [stefanTargetKernelq1, goursatKernelDuu_def, goursatKernelDuv_def, σ]; ring
  rw [hsum]
  exact (((h1.mul hp).add (h2.mul hp)).neg).congr_deriv
    (by simp only [stefanTargetKernelq11, σ]; ring)

private lemma exists_stefan_pq_bounds (α lam sr : ℝ) :
    ∃ C_p C_q C_qu C_q1 C_q11 : ℝ,
      0 ≤ C_p ∧ 0 ≤ C_q ∧ 0 ≤ C_qu ∧ 0 ≤ C_q1 ∧ 0 ≤ C_q11 ∧
      (∀ u ∈ Set.Icc 0 sr, ∀ v ∈ Set.Icc 0 sr, |goursatKernel (lam / α) u v| ≤ C_p) ∧
      (∀ u ∈ Set.Icc 0 sr, ∀ v ∈ Set.Icc 0 sr, |stefanTargetKernelq α lam u v| ≤ C_q) ∧
      (∀ u ∈ Set.Icc 0 sr, ∀ v ∈ Set.Icc 0 sr, |goursatKernelDu (-(lam / α)) u v| ≤ C_qu) ∧
      (∀ u ∈ Set.Icc 0 sr, ∀ v ∈ Set.Icc 0 sr, |stefanTargetKernelq1 α lam u v| ≤ C_q1) ∧
      (∀ u ∈ Set.Icc 0 sr, ∀ v ∈ Set.Icc 0 sr, |stefanTargetKernelq11 α lam u v| ≤ C_q11) := by
  have hS : IsCompact (Set.Icc 0 sr ×ˢ Set.Icc 0 sr) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Mp, hMp⟩ := hS.exists_bound_of_continuousOn
    (continuous_goursatKernel (lam / α)).continuousOn
  obtain ⟨Mq, hMq⟩ := hS.exists_bound_of_continuousOn
    (continuous_stefanTargetKernelq α lam).continuousOn
  obtain ⟨Mqu, hMqu⟩ := hS.exists_bound_of_continuousOn
    (continuous_goursatKernelDu (-(lam / α))).continuousOn
  obtain ⟨Mq1, hMq1⟩ := hS.exists_bound_of_continuousOn
    (continuous_stefanTargetKernelq1 α lam).continuousOn
  obtain ⟨Mq11, hMq11⟩ := hS.exists_bound_of_continuousOn
    (continuous_stefanTargetKernelq11 α lam).continuousOn
  exact ⟨max Mp 0, max Mq 0, max Mqu 0, max Mq1 0, max Mq11 0,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    fun u hu v hv ↦ (Real.norm_eq_abs _ ▸ hMp (u, v) ⟨hu, hv⟩).trans (le_max_left _ _),
    fun u hu v hv ↦ (Real.norm_eq_abs _ ▸ hMq (u, v) ⟨hu, hv⟩).trans (le_max_left _ _),
    fun u hu v hv ↦ (Real.norm_eq_abs _ ▸ hMqu (u, v) ⟨hu, hv⟩).trans (le_max_left _ _),
    fun u hu v hv ↦ (Real.norm_eq_abs _ ▸ hMq1 (u, v) ⟨hu, hv⟩).trans (le_max_left _ _),
    fun u hu v hv ↦ (Real.norm_eq_abs _ ▸ hMq11 (u, v) ⟨hu, hv⟩).trans (le_max_left _ _)⟩

/-! ### 3. Time Derivative and Bound for `V₁` -/

/-- Exact moving-boundary time derivative of `stefanTargetV1` for `t > 0`. -/
theorem stefanTargetV1_hasDerivAt {α lam : ℝ} (hα : α ≠ 0) {s : ℝ → ℝ}
    {u ux uxx ut : ℝ → ℝ → ℝ} (hs_pos : ∀ t ≥ 0, 0 < s t)
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_diff : ∀ t > 0, DifferentiableAt ℝ s t)
    (herr : IsStefanObserverError α lam s u ux uxx ut) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stefanTargetV1 α lam s u)
      (-α * (∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2) -
        lam * (∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2) -
        deriv s t * ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t *
          ∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (s t - x) (s t - y) * u y t) t := by
  let G x τ σ := u x τ + ∫ y in (0 : ℝ)..x, goursatKernel (-(lam / α)) (σ - x) (σ - y) * u y τ
  let Gτ x τ σ := ut x τ + ∫ y in (0 : ℝ)..x, goursatKernel (-(lam / α)) (σ - x) (σ - y) * ut y τ
  let Gσ x τ σ := -∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (σ - x) (σ - y) * u y τ
  have hG_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ G q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
    (continuousOn_stefan3 herr.u_cont).add
      (continuousOn_volterra_param (continuous_goursatKernel _) herr.u_cont)
  have hGτ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Gτ q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
    (continuousOn_stefan3 herr.ut_cont).add
      (continuousOn_volterra_param (continuous_goursatKernel _) herr.ut_cont)
  have hGσ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ Gσ q.1 q.2.1 q.2.2)
      {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
    (continuousOn_volterra_param (continuous_stefanTargetKernelq α lam) herr.u_cont).neg
  have hdσ {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : x ∈ Set.Icc 0 (s τ)) (σ : ℝ) :
      HasDerivAt (fun ζ ↦ G x τ ζ) (Gσ x τ σ) σ := by
    have hf_x : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 τ) (Set.Icc 0 x ×ˢ Set.Icc (σ - 1) (σ + 1)) :=
      herr.u_cont.comp (continuousOn_fst.prodMk continuousOn_const)
        fun _ hp ↦ mem_stefanClosedDomain_iff.mpr ⟨hτ.le, hp.1.1, hp.1.2.trans hx.2⟩
    have hsub : Continuous (fun p : ℝ × ℝ ↦ (p.2 - x, p.2 - p.1)) :=
      (continuous_snd.sub continuous_const).prodMk (continuous_snd.sub continuous_fst)
    have hint := hasDerivAt_integral_param_const
      (F := fun y ζ ↦ goursatKernel (-(lam / α)) (ζ - x) (ζ - y) * u y τ)
      (Ft := fun y ζ ↦ -stefanTargetKernelq α lam (ζ - x) (ζ - y) * u y τ) hx.1 one_pos
      (((continuous_goursatKernel _).comp hsub).continuousOn.mul hf_x)
      (((continuous_stefanTargetKernelq α lam).neg.comp hsub).continuousOn.mul hf_x)
      fun y _ ζ _ ↦ ((hasDerivAt_goursatKernel_shift (-(lam / α)) x y ζ).mul_const (u y τ)
        ).congr_deriv (by rw [stefanTargetKernelq_def]; ring)
    exact (hint.const_add (u x τ)).congr_deriv
      (by simp only [Gσ, neg_mul, intervalIntegral.integral_neg])
  have hdτ {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : x ∈ Set.Ioo 0 (s τ)) (σ : ℝ) :
      HasDerivAt (fun r ↦ G x r σ) (Gτ x τ σ) τ :=
    (herr.has_ut τ hτ x hx).add (hasDerivAt_volterra_shift_τ (continuous_goursatKernel _)
      hs_pos hs_cont herr.u_cont herr.ut_cont herr.has_ut hτ hx σ)
  let J τ σ := (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..s τ, G x τ σ ^ 2
  let Jσ τ σ := ∫ x in (0 : ℝ)..s τ, G x τ σ * Gσ x τ σ
  have hJ_t : HasDerivAt (fun τ ↦ J τ (s t))
      (deriv s t * ((1 / 2 : ℝ) * G (s t) t (s t) ^ 2) +
        ∫ x in (0 : ℝ)..s t, G x t (s t) * Gτ x t (s t)) t := by
    have hm : Continuous (fun p : ℝ × ℝ ↦ (p.1, p.2, s t)) :=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have hbox : MapsTo (fun p : ℝ × ℝ ↦ (p.1, p.2, s t))
        {p : ℝ × ℝ | p.2 ∈ Set.Icc (t - t / 2) (t + t / 2) ∧ 0 ≤ p.1 ∧ p.1 ≤ s p.2}
        {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
      fun _ hp ↦ mem_stefanClosedDomain_iff.mpr ⟨by linarith [hp.1.1, ht], hp.2.1, hp.2.2⟩
    refine (hasDerivAt_integral_moving_upper (a := 0) (t₀ := t) (δ := t / 2) (s' := deriv s t)
      (F := fun x τ ↦ (1 / 2 : ℝ) * G x τ (s t) ^ 2)
      (Ft := fun x τ ↦ G x τ (s t) * Gτ x τ (s t)) (half_pos ht)
      (fun τ hτ ↦ (hs_pos τ (by linarith [hτ.1, ht])).le)
      (hs_cont.mono fun τ hτ ↦ Set.mem_Ici.mpr (by linarith [hτ.1, ht])) (hs_diff t ht).hasDerivAt
      ((continuousOn_const (c := (1 / 2 : ℝ))).mul ((hG_cont.comp hm.continuousOn hbox).pow 2))
      ((hG_cont.comp hm.continuousOn hbox).mul (hGτ_cont.comp hm.continuousOn hbox))
      fun x τ hτ hx0 hxs ↦ ?_).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
        simp only [J, intervalIntegral.integral_const_mul])
    have hτp : 0 < τ := by linarith [hτ.1, ht]
    refine (((?_ : HasDerivAt (fun r ↦ G x r (s t)) (Gτ x τ (s t)) τ).pow 2).const_mul
      (1 / 2 : ℝ)).congr_deriv (by ring)
    rcases hx0.eq_or_lt with rfl | hx_pos
    · exact hasDerivAt_time_at_zero_of_Ioo hs_pos hs_cont
        (hG_cont.comp hm.continuousOn fun _ hp ↦ hp)
        (hGτ_cont.comp hm.continuousOn fun _ hp ↦ hp) (fun r hr y hy ↦ hdτ hr hy (s t)) hτp
    · exact hdτ hτp ⟨hx_pos, hxs⟩ (s t)
  have hJ_σ : ∀ τ ∈ Set.Ioo (t - t / 2) (t + t / 2), ∀ ξ ∈ Set.Ioo (s t - 1) (s t + 1),
      HasDerivAt (fun ζ ↦ J τ ζ) (Jσ τ ξ) ξ := fun τ hτ ξ _ ↦ by
    have hτp : 0 < τ := by linarith [hτ.1, ht]
    have hm : Continuous (fun p : ℝ × ℝ ↦ (p.1, τ, p.2)) :=
      continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
    have hmap : MapsTo (fun p : ℝ × ℝ ↦ (p.1, τ, p.2))
        (Set.Icc 0 (s τ) ×ˢ Set.Icc (ξ - 1) (ξ + 1))
        {q : ℝ × ℝ × ℝ | (q.1, q.2.1) ∈ stefanClosedDomain s} :=
      fun _ hp ↦ mem_stefanClosedDomain_iff.mpr ⟨hτp.le, hp.1.1, hp.1.2⟩
    refine (hasDerivAt_integral_param_const (F := fun x ζ ↦ (1 / 2 : ℝ) * G x τ ζ ^ 2)
      (Ft := fun x ζ ↦ G x τ ζ * Gσ x τ ζ) (hs_pos τ hτp.le).le one_pos
      ((continuousOn_const (c := (1 / 2 : ℝ))).mul ((hG_cont.comp hm.continuousOn hmap).pow 2))
      ((hG_cont.comp hm.continuousOn hmap).mul (hGσ_cont.comp hm.continuousOn hmap))
      fun x hx ζ _ ↦ (((hdσ hτp hx ζ).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      ).congr_of_eventuallyEq (Eventually.of_forall fun ζ ↦ by
        simp only [J, intervalIntegral.integral_const_mul])
  have hJσ_cont : ContinuousAt (fun p : ℝ × ℝ ↦ Jσ p.1 p.2) (t, s t) :=
    (continuousOn_integral_upper_param (S := Set.Ioo (t - t / 2) (t + t / 2) ×ˢ Set.univ)
      (u := fun p : ℝ × ℝ ↦ s p.1) (H := fun x p ↦ G x p.1 p.2 * Gσ x p.1 p.2)
      (fun p hp ↦ (hs_pos p.1 (by linarith [hp.1.1, ht])).le)
      (hs_cont.comp continuousOn_fst fun _ hp ↦ Set.mem_Ici.mpr (by linarith [hp.1.1, ht]))
      ((hG_cont.mul hGσ_cont).mono fun _ hq ↦
        mem_stefanClosedDomain_iff.mpr ⟨by linarith [hq.1.1.1, ht], hq.2.1, hq.2.2⟩)).continuousAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨by linarith, by linarith⟩, trivial⟩)
  have hV1_eq : (fun τ ↦ J τ (s τ)) = stefanTargetV1 α lam s u := funext fun τ ↦ by
    simp only [J, stefanTargetV1_def, stefanTargetState_def]; rfl
  have hcomp := (hasDerivAt_comp_snd_of_partial (half_pos ht) one_pos (hs_diff t ht).hasDerivAt
    hJ_t hJ_σ hJσ_cont).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ (congrFun hV1_eq τ).symm)
  have hs_p : 0 < s t := hs_pos t ht.le
  let w := stefanTargetState α lam s u; let wx := stefanTargetStateDx α lam s u ux
  let wxx := stefanTargetStateDxx α lam s u ux uxx
  have hw_s := continuous_w_slice (α := α) (lam := lam) hs_cont herr.u_cont ht.le
  have hwx_s := continuous_wx_slice (α := α) (lam := lam) hs_cont herr.u_cont herr.ux_cont ht.le
  have hwxx_s := continuous_wxx_slice (α := α) (lam := lam) herr.u_cont herr.ux_cont herr.uxx_cont
    ht.le
  have hu_s := continuousOn_stefanSlice ht.le le_rfl herr.u_cont
  have hG_w : ∀ x, G x t (s t) = w x t := fun x ↦ by simp only [G, w, stefanTargetState_def]
  have hGτ_eq : ∀ x ∈ Set.Icc 0 (s t), Gτ x t (s t) = α * wxx x t - lam * w x t := by
    have hGτ_s : ContinuousOn (fun x ↦ Gτ x t (s t)) (Set.Icc 0 (s t)) :=
      hGτ_cont.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
        fun _ hx ↦ mem_stefanClosedDomain_iff.mpr ⟨ht.le, hx.1, hx.2⟩
    have hrhs_s : ContinuousOn (fun x ↦ α * wxx x t - lam * w x t) (Set.Icc 0 (s t)) :=
      (continuousOn_const.mul hwxx_s).sub (continuousOn_const.mul hw_s)
    intro x hx
    have hne : (𝓝[Set.Ioo 0 (s t)] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hs_p.ne]; exact hx)
    have hpde_sub : ∀ z ∈ Set.Ioo 0 (s t),
        Gτ z t (s t) = α * wxx z t - lam * w z t := fun z hz ↦ by
      obtain ⟨δz, hδz, hδzp⟩ := exists_nhd_lt_s hs_cont ht hz.2
      have hGσ_z : ContinuousAt (fun p : ℝ × ℝ ↦ Gσ z p.1 p.2) (t, s t) :=
        (hGσ_cont.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)).continuousOn
          fun p (hp : p ∈ Set.Ioo (t - δz) (t + δz) ×ˢ Set.univ) ↦
            let h := hδzp p.1 ⟨hp.1.1.le, hp.1.2.le⟩
            mem_stefanClosedDomain_iff.mpr ⟨h.1.le, hz.1.le, h.2.le⟩).continuousAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨sub_lt_self t hδz, lt_add_of_pos_right t hδz⟩,
            trivial⟩)
      have hw_d1 : HasDerivAt (fun τ ↦ stefanTargetState α lam s u z τ)
          (Gτ z t (s t) + Gσ z t (s t) * deriv s t) t :=
        (hasDerivAt_comp_snd_of_partial (G := fun τ σ ↦ G z τ σ)
          (Gσ := fun τ σ ↦ Gσ z τ σ) hδz one_pos (hs_diff t ht).hasDerivAt
          (hdτ ht hz (s t)) (fun τ hτ ξ _ ↦ let h := hδzp τ ⟨hτ.1.le, hτ.2.le⟩
            hdσ h.1 ⟨hz.1.le, h.2.le⟩ ξ) hGσ_z).congr_of_eventuallyEq
          (Eventually.of_forall fun τ ↦ by simp only [G, stefanTargetState_def])
      have hw_d2 := stefanTargetState_pde hα hs_pos hs_cont hs_diff herr ht hz
      have heq := hw_d1.unique hw_d2
      dsimp only [Gσ, w, wxx] at heq ⊢
      linear_combination heq
    exact tendsto_nhds_unique
      (((hGτ_s.continuousWithinAt hx).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self)).congr'
        (eventually_nhdsWithin_of_forall hpde_sub))
      ((hrhs_s.continuousWithinAt hx).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
  have hibp := intervalIntegral.integral_mul_deriv2_eq_of_nonneg hs_p.le hw_s hwx_s
    (fun x hx ↦ stefanTargetState_hasDerivAt_x herr ht hx)
    (fun x hx ↦ stefanTargetState_hasDerivAt_xx herr ht hx)
    (hwxx_s.intervalIntegrable_of_Icc hs_p.le)
  rw [stefanTargetState_bc_right herr ht.le, stefanTargetState_bc_left herr ht] at hibp
  simp only [zero_mul, mul_zero, sub_self, zero_sub] at hibp
  have hi_wxx : IntervalIntegrable (fun x ↦ α * (w x t * wxx x t)) volume 0 (s t) :=
    (continuousOn_const.mul (hw_s.mul hwxx_s)).intervalIntegrable_of_Icc hs_p.le
  have hi_w : IntervalIntegrable (fun x ↦ lam * w x t ^ 2) volume 0 (s t) :=
    (continuousOn_const.mul (hw_s.pow 2)).intervalIntegrable_of_Icc hs_p.le
  have hws : w (s t) t = 0 := stefanTargetState_bc_right herr ht.le
  refine hcomp.congr_deriv ?_
  rw [hG_w (s t), hws]
  simp only [Jσ, zero_pow two_ne_zero, mul_zero]
  rw [show ∫ x in (0 : ℝ)..s t, G x t (s t) * Gτ x t (s t) =
      ∫ x in (0 : ℝ)..s t, (α * (w x t * wxx x t) - lam * w x t ^ 2) from
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hs_p.le] at hx; rw [hG_w, hGτ_eq x hx]; ring,
    intervalIntegral.integral_sub hi_wxx hi_w, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  dsimp only [w, wxx]
  rw [hibp,
    show ∫ x in (0 : ℝ)..s t, G x t (s t) * Gσ x t (s t) =
      -∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t * ∫ y in (0 : ℝ)..x,
        stefanTargetKernelq α lam (s t - x) (s t - y) * u y t from by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ ↦ by
        dsimp only [Gσ]; rw [hG_w x]; dsimp only [w]; ring]
  ring

/-- Moving-boundary differential inequality for `V₁` (`root.tex:471`). -/
theorem stefanTargetV1_deriv_le {α lam sr : ℝ} (hα : 0 < α) :
    ∃ a₁ > 0, ∀ {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ},
      (∀ τ ≥ 0, 0 < s τ) → ContinuousOn s (Set.Ici 0) →
      (∀ τ > 0, DifferentiableAt ℝ s τ) → IsStefanObserverError α lam s u ux uxx ut →
      ∀ {t : ℝ}, 0 < t → s t ≤ sr → 0 ≤ deriv s t →
        deriv (stefanTargetV1 α lam s u) t ≤
          -α * (∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2) -
            lam * (∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2) +
            a₁ * deriv s t * stefanTargetV1 α lam s u t := by
  obtain ⟨C_p, C_q, _, _, _, hCp, hCq, _, _, _, hbp, hbq, _, _, _⟩ :=
    exists_stefan_pq_bounds α lam sr
  let a₁ : ℝ := 1 + 2 * C_q ^ 2 * sr ^ 2 * (1 + C_p ^ 2 * sr ^ 2)
  refine ⟨a₁, by positivity, fun {s u ux uxx ut} hs_pos hs_cont hs_diff herr {t} ht hsr hd_nn ↦ ?_⟩
  have hd := (stefanTargetV1_hasDerivAt hα.ne' hs_pos hs_cont hs_diff herr ht).deriv
  have hs_p : 0 < s t := hs_pos t ht.le
  let w := stefanTargetState α lam s u
  have hw_s := continuous_w_slice (α := α) (lam := lam) hs_cont herr.u_cont ht.le
  have hu_s := continuousOn_stefanSlice ht.le le_rfl herr.u_cont
  let Kp : ℝ → ℝ → ℝ := fun y z ↦ goursatKernel (lam / α) (s t - y) (s t - z)
  let Kq : ℝ → ℝ → ℝ := fun x y ↦ stefanTargetKernelq α lam (s t - x) (s t - y)
  have hKp_c : ContinuousOn (fun p : ℝ × ℝ ↦ Kp p.1 p.2) (Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) :=
    (continuous_shift_pair (s t) (continuous_goursatKernel _)).continuousOn
  have hKq_c : ContinuousOn (fun p : ℝ × ℝ ↦ Kq p.1 p.2) (Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) :=
    (continuous_shift_pair (s t) (continuous_stefanTargetKernelq α lam)).continuousOn
  have hdbl := integral_sq_double_volterra_lower_le hs_p.le hCq hCp hw_s hKq_c hKp_c
    (fun x hx y hy ↦ hbq (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (fun x hx y hy ↦ hbp (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  let g : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, Kq x y * u y t
  have hg_c : ContinuousOn g (Set.Icc 0 (s t)) :=
    continuousOn_integral_lower_slice (hKq_c.mul (hu_s.comp continuousOn_snd fun _ hp ↦ hp.2))
  have hg_eq : ∀ x ∈ Set.Icc 0 (s t), g x = ∫ y in (0 : ℝ)..x, Kq x y *
      (w y t + ∫ z in (0 : ℝ)..y, Kp y z * w z t) := fun x hx ↦
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le hx.1] at hy
      rw [stefanTargetState_inv hs_p.le hu_s ⟨hy.1, hy.2.trans hx.2⟩]
  have hyoung := (neg_le_abs _).trans (abs_integral_mul_le_young hs_p.le one_pos hw_s hg_c)
  have hIw_nn : 0 ≤ ∫ x in (0 : ℝ)..s t, w x t ^ 2 :=
    intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hs_sq : s t ^ 2 ≤ sr ^ 2 := by nlinarith
  have hg_int : ∫ x in (0 : ℝ)..s t, g x ^ 2 = ∫ x in (0 : ℝ)..s t, (∫ y in (0 : ℝ)..x, Kq x y *
      (w y t + ∫ z in (0 : ℝ)..y, Kp y z * w z t)) ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le hs_p.le] at hx; rw [hg_eq x hx]
  have hg_sq : ∫ x in (0 : ℝ)..s t, g x ^ 2 ≤
      2 * C_q ^ 2 * sr ^ 2 * (1 + C_p ^ 2 * sr ^ 2) * ∫ x in (0 : ℝ)..s t, w x t ^ 2 := by
    rw [hg_int]
    refine hdbl.trans (mul_le_mul_of_nonneg_right ?_ hIw_nn)
    exact mul_le_mul (by nlinarith [sq_nonneg C_q]) (by nlinarith [sq_nonneg C_p])
      (by positivity) (by positivity)
  have hcross : -(∫ x in (0 : ℝ)..s t, w x t * g x) ≤
      a₁ * stefanTargetV1 α lam s u t := by
    rw [stefanTargetV1_def]; dsimp only [a₁, w]; linarith
  have hmul := mul_le_mul_of_nonneg_left hcross hd_nn
  rw [hd]; dsimp only [g, Kq, w] at hmul; linarith

/-! ### 4. Time Derivative and Bound for `V₂` -/

/-- Exact moving-boundary time derivative of `stefanTargetV2` (`root.tex:479`) for `t > 0`. -/
theorem stefanTargetV2_hasDerivAt {α lam : ℝ} (hα : α ≠ 0) {s : ℝ → ℝ}
    {u ux uxx ut : ℝ → ℝ → ℝ} (hs_pos : ∀ t ≥ 0, 0 < s t)
    (hs_cont : ContinuousOn s (Set.Ici 0)) (hs_diff : ∀ t > 0, DifferentiableAt ℝ s t)
    (herr : IsStefanObserverError α lam s u ux uxx ut) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stefanTargetV2 α lam s u ux)
      (-α * (∫ x in (0 : ℝ)..s t, stefanTargetStateDxx α lam s u ux uxx x t ^ 2) -
        lam * (∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2) -
        (1 / 2 : ℝ) * deriv s t * stefanTargetStateDx α lam s u ux (s t) t ^ 2 +
        deriv s t * ∫ x in (0 : ℝ)..s t, stefanTargetStateDxx α lam s u ux uxx x t *
          ∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (s t - x) (s t - y) * u y t) t := by
  obtain ⟨uxt, huxt_cont, h_uxt⟩ := herr.has_uxt
  have hd_half := stefanTargetState_hasDerivAt_half_int_wx_sq (α := α) (lam := lam)
    hs_pos hs_cont hs_diff herr.u_cont herr.ux_cont herr.ut_cont huxt_cont herr.has_ut h_uxt ht
  have hs_p : 0 < s t := hs_pos t ht.le
  let w := stefanTargetState α lam s u; let wx := stefanTargetStateDx α lam s u ux
  let wxx := stefanTargetStateDxx α lam s u ux uxx
  let wt := stefanTargetStateWt α lam s u ux uxx
  let wxt := stefanTargetStateWxt α lam s u ut uxt
  have hw_s := continuous_w_slice (α := α) (lam := lam) hs_cont herr.u_cont ht.le
  have hwx_s := continuous_wx_slice (α := α) (lam := lam) hs_cont herr.u_cont herr.ux_cont ht.le
  have hwxx_s := continuous_wxx_slice (α := α) (lam := lam) herr.u_cont herr.ux_cont herr.uxx_cont
    ht.le
  have hu_s := continuousOn_stefanSlice ht.le le_rfl herr.u_cont
  have hut_s := continuousOn_stefanSlice ht.le le_rfl herr.ut_cont
  have huxt_s := continuousOn_stefanSlice ht.le le_rfl huxt_cont
  have hq_s : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x,
      stefanTargetKernelq α lam (s t - x) (s t - y) * u y t) (Set.Icc 0 (s t)) :=
    continuousOn_integral_lower_slice ((continuous_shift_pair (s t)
      (continuous_stefanTargetKernelq α lam)).continuousOn.mul (hu_s.comp continuousOn_snd
        fun _ hp ↦ hp.2))
  have hwt_s : ContinuousOn (fun x ↦ wt x t) (Set.Icc 0 (s t)) :=
    (((continuousOn_const (c := α)).mul hwxx_s).sub
      ((continuousOn_const (c := lam)).mul hw_s)).sub
      ((continuousOn_const (c := deriv s t)).mul hq_s) |>.congr fun _ _ ↦ by
        dsimp only [wt, Pi.sub_apply, Pi.mul_apply]; rw [stefanTargetStateWt_def]
  have hwxt_s : ContinuousOn (fun x ↦ wxt x t) (Set.Icc 0 (s t)) := by
    let K1 : ℝ → ℝ → ℝ := fun u v ↦
      goursatKernelDuu (-(lam / α)) u v + goursatKernelDuv (-(lam / α)) u v
    have hK1_c : Continuous (fun p : ℝ × ℝ ↦ K1 p.1 p.2) :=
      (continuous_goursatKernelDuu _).add (continuous_goursatKernelDuv _)
    have hq1_s : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x,
        K1 (s t - x) (s t - y) * u y t) (Set.Icc 0 (s t)) :=
      continuousOn_integral_lower_slice
        ((continuous_shift_pair (s t) hK1_c).continuousOn.mul
          (hu_s.comp continuousOn_snd
            fun _ (hp : _ ∈ Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) ↦ hp.2))
    have hdu_s : ContinuousOn (fun x ↦ ∫ y in (0 : ℝ)..x,
        goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * ut y t) (Set.Icc 0 (s t)) :=
      continuousOn_integral_lower_slice ((continuous_shift_pair (s t)
        (continuous_goursatKernelDu _)).continuousOn.mul (hut_s.comp continuousOn_snd
          fun _ (hp : _ ∈ Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) ↦ hp.2))
    exact (((huxt_s.sub ((continuousOn_const (c := lam / (2 * α))).mul
      (((continuousOn_const (c := deriv s t)).mul hu_s).add
        (((continuousOn_const (c := s t)).sub continuousOn_id).mul hut_s)))).sub
      ((continuousOn_const (c := deriv s t)).mul hq1_s)).sub hdu_s).congr fun _ _ ↦ by
        dsimp only [wxt, K1, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
        rw [stefanTargetStateWxt_def]
  have hibp1 := intervalIntegral.integral_deriv_mul_deriv_time_eq_of_nonneg hs_p.le hwx_s hwt_s
    (fun x hx ↦ stefanTargetState_hasDerivAt_xx herr ht hx)
    (fun x hx ↦ stefanTargetState_hasDerivAt_wt_x hα hs_cont herr huxt_cont h_uxt ht hx)
    (hwxx_s.intervalIntegrable_of_Icc hs_p.le) (hwxt_s.intervalIntegrable_of_Icc hs_p.le)
  have hibp2 := intervalIntegral.integral_mul_deriv2_eq_of_nonneg hs_p.le hw_s hwx_s
    (fun x hx ↦ stefanTargetState_hasDerivAt_x herr ht hx)
    (fun x hx ↦ stefanTargetState_hasDerivAt_xx herr ht hx)
    (hwxx_s.intervalIntegrable_of_Icc hs_p.le)
  have hwt_bd := stefanTargetState_wt_boundary hα hs_pos hs_cont hs_diff herr ht
  have hwx0 := stefanTargetState_bc_left herr ht
  have hws := stefanTargetState_bc_right herr ht.le
  have hi_wxx2 : IntervalIntegrable (fun x ↦ α * wxx x t ^ 2) volume 0 (s t) :=
    (continuousOn_const.mul (hwxx_s.pow 2)).intervalIntegrable_of_Icc hs_p.le
  have hi_wxxw : IntervalIntegrable (fun x ↦ lam * (w x t * wxx x t)) volume 0 (s t) :=
    (continuousOn_const.mul (hw_s.mul hwxx_s)).intervalIntegrable_of_Icc hs_p.le
  have hi_q : IntervalIntegrable (fun x ↦ deriv s t * (wxx x t * ∫ y in (0 : ℝ)..x,
      stefanTargetKernelq α lam (s t - x) (s t - y) * u y t)) volume 0 (s t) :=
    (continuousOn_const.mul (hwxx_s.mul hq_s)).intervalIntegrable_of_Icc hs_p.le
  have hsplit : ∫ x in (0 : ℝ)..s t, wxx x t * wt x t =
      α * (∫ x in (0 : ℝ)..s t, wxx x t ^ 2) -
        lam * (∫ x in (0 : ℝ)..s t, w x t * wxx x t) -
        deriv s t * ∫ x in (0 : ℝ)..s t, wxx x t * ∫ y in (0 : ℝ)..x,
          stefanTargetKernelq α lam (s t - x) (s t - y) * u y t := by
    rw [show (fun x ↦ wxx x t * wt x t) = fun x ↦ α * wxx x t ^ 2 - lam * (w x t * wxx x t) -
        deriv s t * (wxx x t * ∫ y in (0 : ℝ)..x,
          stefanTargetKernelq α lam (s t - x) (s t - y) * u y t) from
      funext fun x ↦ by simp only [wt, stefanTargetStateWt_def]; ring,
      intervalIntegral.integral_sub (hi_wxx2.sub hi_wxxw) hi_q,
      intervalIntegral.integral_sub hi_wxx2 hi_wxxw, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  refine (hd_half.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by
    simp only [stefanTargetV2_def])).congr_deriv ?_
  dsimp only [w, wx, wxx, wt, wxt] at hibp1 hibp2 hwt_bd hwx0 hws hsplit ⊢
  rw [hibp1, hwt_bd, hwx0, hsplit, hibp2, hws, hwx0]; ring

private lemma stefanTargetV2_psi_bd {α lam sr : ℝ} (hsr_pos : 0 < sr)
    {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ} (hs_p : 0 < s t) (hsr : s t ≤ sr)
    (hu_s : ContinuousOn (fun x ↦ u x t) (Set.Icc 0 (s t)))
    (hw_s : ContinuousOn (fun x ↦ stefanTargetState α lam s u x t) (Set.Icc 0 (s t)))
    {C_p C_q K_U : ℝ} (hCp : 0 ≤ C_p) (hCq : 0 ≤ C_q)
    (hKU : K_U = 2 * (1 + C_p ^ 2 * sr ^ 2))
    (hbp : ∀ a ∈ Set.Icc 0 sr, ∀ b ∈ Set.Icc 0 sr, |goursatKernel (lam / α) a b| ≤ C_p)
    (hbq : ∀ a ∈ Set.Icc 0 sr, ∀ b ∈ Set.Icc 0 sr, |stefanTargetKernelq α lam a b| ≤ C_q)
    (wx_s : ℝ) :
    wx_s * (∫ y in (0 : ℝ)..s t, stefanTargetKernelq α lam (s t - s t) (s t - y) * u y t) ≤
      (1 / 2 : ℝ) * wx_s ^ 2 +
        (1 / 2 : ℝ) * C_q ^ 2 * sr * K_U *
          ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2 := by
  set U : ℝ := ∫ x in (0 : ℝ)..s t, u x t ^ 2
  set W : ℝ := ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2
  set Ψs : ℝ := ∫ y in (0 : ℝ)..s t, stefanTargetKernelq α lam (s t - s t) (s t - y) * u y t
  have hU_nn : 0 ≤ U := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hU_le : U ≤ K_U * W := by
    have hKp_c : ContinuousOn (fun p : ℝ × ℝ ↦ goursatKernel (lam / α) (s t - p.1) (s t - p.2))
        (Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) :=
      (continuous_shift_pair (s t) (continuous_goursatKernel _)).continuousOn
    have hvol := integral_sq_volterra_lower_le hs_p.le hCp hw_s hKp_c fun x hx y hy ↦
      hbp (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [show U = ∫ x in (0 : ℝ)..s t, (stefanTargetState α lam s u x t + ∫ y in (0 : ℝ)..x,
        goursatKernel (lam / α) (s t - x) (s t - y) * stefanTargetState α lam s u y t) ^ 2 from
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hs_p.le] at hx; rw [stefanTargetState_inv hs_p.le hu_s hx]]
    refine hvol.trans (mul_le_mul_of_nonneg_right ?_ hW_nn)
    have hsq : s t ^ 2 ≤ sr ^ 2 := by nlinarith
    have hCp2 : C_p ^ 2 * s t ^ 2 ≤ C_p ^ 2 * sr ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg C_p)
    linarith only [hKU, hCp2]
  have hq_row_c : Continuous (fun y ↦ stefanTargetKernelq α lam 0 (s t - y)) :=
    (continuous_stefanTargetKernelq α lam).comp
      ((continuous_const (y := (0 : ℝ))).prodMk ((continuous_const (y := s t)).sub continuous_id))
  have hcs := sq_integral_mul_le_mul_integral_sq hs_p.le hq_row_c.continuousOn hu_s
  have hq_int : ∫ y in (0 : ℝ)..s t, stefanTargetKernelq α lam 0 (s t - y) ^ 2 ≤ C_q ^ 2 * sr := by
    have hle := intervalIntegral.integral_mono_on hs_p.le
      ((hq_row_c.continuousOn.pow 2).intervalIntegrable_of_Icc (μ := volume) hs_p.le)
      (intervalIntegrable_const (μ := volume)) fun y hy ↦ by
      change stefanTargetKernelq α lam 0 (s t - y) ^ 2 ≤ C_q ^ 2
      rw [sq_le_sq, abs_of_nonneg hCq]
      exact hbq 0 ⟨le_rfl, hsr_pos.le⟩ (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
    exact hle.trans ((mul_le_mul_of_nonneg_right hsr (sq_nonneg C_q)).trans_eq (mul_comm _ _))
  have hΨ_sq : Ψs ^ 2 ≤ C_q ^ 2 * sr * K_U * W := by
    have hid : Ψs = ∫ y in (0 : ℝ)..s t, stefanTargetKernelq α lam 0 (s t - y) * u y t := by
      simp only [Ψs, sub_self]
    rw [hid]
    calc (∫ y in (0 : ℝ)..s t, stefanTargetKernelq α lam 0 (s t - y) * u y t) ^ 2
        ≤ (∫ y in (0 : ℝ)..s t, stefanTargetKernelq α lam 0 (s t - y) ^ 2) * U := hcs
      _ ≤ (C_q ^ 2 * sr) * U := mul_le_mul_of_nonneg_right hq_int hU_nn
      _ ≤ (C_q ^ 2 * sr) * (K_U * W) := mul_le_mul_of_nonneg_left hU_le (by positivity)
      _ = C_q ^ 2 * sr * K_U * W := by ring
  have ham : wx_s * Ψs ≤ (1 / 2 : ℝ) * wx_s ^ 2 + (1 / 2 : ℝ) * Ψs ^ 2 := by
    linarith only [sq_nonneg (wx_s - Ψs)]
  linarith only [ham, hΨ_sq]

private lemma stefanTargetV2_remainder_bd {α lam sr : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {s : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t : ℝ} (hs_p : 0 < s t) (hsr : s t ≤ sr)
    (hu_s : ContinuousOn (fun x ↦ u x t) (Set.Icc 0 (s t)))
    (hw_s : ContinuousOn (fun x ↦ stefanTargetState α lam s u x t) (Set.Icc 0 (s t)))
    {C_p C_qu C_q1 C_q11 K_U C_c C_KR : ℝ}
    (hCp : 0 ≤ C_p) (hCqu : 0 ≤ C_qu) (hCq1 : 0 ≤ C_q1) (hCq11 : 0 ≤ C_q11)
    (hKU : K_U = 2 * (1 + C_p ^ 2 * sr ^ 2))
    (hCc : C_c = (lam / (2 * α)) ^ 2 * sr + C_q1)
    (hCKR : C_KR = (lam / (2 * α)) * C_qu + C_q11)
    (hbp : ∀ a ∈ Set.Icc 0 sr, ∀ b ∈ Set.Icc 0 sr, |goursatKernel (lam / α) a b| ≤ C_p)
    (hbqu : ∀ a ∈ Set.Icc 0 sr, ∀ b ∈ Set.Icc 0 sr, |goursatKernelDu (-(lam / α)) a b| ≤ C_qu)
    (hbq1 : ∀ a ∈ Set.Icc 0 sr, ∀ b ∈ Set.Icc 0 sr, |stefanTargetKernelq1 α lam a b| ≤ C_q1)
    (hbq11 : ∀ a ∈ Set.Icc 0 sr, ∀ b ∈ Set.Icc 0 sr, |stefanTargetKernelq11 α lam a b| ≤ C_q11) :
    let cR : ℝ → ℝ := fun a ↦ (lam / (2 * α)) ^ 2 * a - stefanTargetKernelq1 α lam a a
    let KR : ℝ → ℝ → ℝ := fun a b ↦
      (lam / (2 * α)) * goursatKernelDu (-(lam / α)) a b + stefanTargetKernelq11 α lam a b
    let R : ℝ → ℝ := fun x ↦ cR (s t - x) * u x t +
      ∫ y in (0 : ℝ)..x, KR (s t - x) (s t - y) * u y t
    ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t * R x ≤
      (1 / 2 + (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * K_U) *
        ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2 := by
  intro cR KR R
  set U : ℝ := ∫ x in (0 : ℝ)..s t, u x t ^ 2
  set W : ℝ := ∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2
  have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hKR_c : Continuous (fun p : ℝ × ℝ ↦ KR p.1 p.2) :=
    (continuous_const.mul (continuous_goursatKernelDu _)).add
      (continuous_stefanTargetKernelq11 α lam)
  have hcR_c : Continuous cR := (continuous_const.mul continuous_id).sub
    ((continuous_stefanTargetKernelq1 α lam).comp (continuous_id.prodMk continuous_id))
  have hR_s : ContinuousOn R (Set.Icc 0 (s t)) :=
    ((hcR_c.comp (continuous_const.sub continuous_id)).continuousOn.mul hu_s).add
      (continuousOn_integral_lower_slice ((continuous_shift_pair (s t) hKR_c).continuousOn.mul
        (hu_s.comp continuousOn_snd fun _ hp ↦ hp.2)))
  have hU_le : U ≤ K_U * W := by
    have hKp_c : ContinuousOn (fun p : ℝ × ℝ ↦ goursatKernel (lam / α) (s t - p.1) (s t - p.2))
        (Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) :=
      (continuous_shift_pair (s t) (continuous_goursatKernel _)).continuousOn
    have hvol := integral_sq_volterra_lower_le hs_p.le hCp hw_s hKp_c fun x hx y hy ↦
      hbp (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [show U = ∫ x in (0 : ℝ)..s t, (stefanTargetState α lam s u x t + ∫ y in (0 : ℝ)..x,
        goursatKernel (lam / α) (s t - x) (s t - y) * stefanTargetState α lam s u y t) ^ 2 from
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [Set.uIcc_of_le hs_p.le] at hx; rw [stefanTargetState_inv hs_p.le hu_s hx]]
    refine hvol.trans (mul_le_mul_of_nonneg_right ?_ hW_nn)
    have hsq : s t ^ 2 ≤ sr ^ 2 := by nlinarith
    have hCp2 : C_p ^ 2 * s t ^ 2 ≤ C_p ^ 2 * sr ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (sq_nonneg C_p)
    linarith only [hKU, hCp2]
  have hsr_nn : 0 ≤ sr := hs_p.le.trans hsr
  have hCc_nn : 0 ≤ C_c := by rw [hCc]; positivity
  have hCKR_nn : 0 ≤ C_KR := by rw [hCKR]; positivity
  have hyoung := (le_abs_self _).trans (abs_integral_mul_le_young hs_p.le one_pos hw_s hR_s)
  have hpt : ∀ x ∈ Set.Icc 0 (s t),
      R x ^ 2 ≤ 2 * C_c ^ 2 * u x t ^ 2 + 2 * C_KR ^ 2 * sr * U := fun x hx ↦ by
    have hcR_bd : |cR (s t - x)| ≤ C_c := by
      have h2 := hbq1 (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      calc |cR (s t - x)| ≤ |(lam / (2 * α)) ^ 2 * (s t - x)| +
            |stefanTargetKernelq1 α lam (s t - x) (s t - x)| := abs_sub _ _
        _ = (lam / (2 * α)) ^ 2 * |s t - x| +
            |stefanTargetKernelq1 α lam (s t - x) (s t - x)| := by rw [abs_mul, abs_pow, sq_abs]
        _ ≤ (lam / (2 * α)) ^ 2 * sr + C_q1 := by
              gcongr; rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
        _ = C_c := hCc.symm
    have hKR_bd : ∀ y ∈ Set.Icc 0 x, |KR (s t - x) (s t - y)| ≤ C_KR := fun y hy ↦ by
      have h1 := hbqu (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - y) ⟨by linarith [hy.2, hx.2], by linarith [hy.1]⟩
      have h2 := hbq11 (s t - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
        (s t - y) ⟨by linarith [hy.2, hx.2], by linarith [hy.1]⟩
      calc |KR (s t - x) (s t - y)| ≤ |(lam / (2 * α)) *
            goursatKernelDu (-(lam / α)) (s t - x) (s t - y)| +
            |stefanTargetKernelq11 α lam (s t - x) (s t - y)| := abs_add_le _ _
        _ = (lam / (2 * α)) * |goursatKernelDu (-(lam / α)) (s t - x) (s t - y)| +
            |stefanTargetKernelq11 α lam (s t - x) (s t - y)| := by
              rw [abs_mul, abs_of_nonneg (by positivity)]
        _ ≤ (lam / (2 * α)) * C_qu + C_q11 := by gcongr
        _ = C_KR := hCKR.symm
    have hu_sub : ContinuousOn (fun y ↦ u y t) (Set.Icc 0 x) :=
      hu_s.mono (Set.Icc_subset_Icc_right hx.2)
    have hK_sub : ContinuousOn (fun y ↦ KR (s t - x) (s t - y)) (Set.Icc 0 x) :=
      (hKR_c.comp (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn
    have hcs := sq_integral_mul_le_mul_integral_sq hx.1 hK_sub hu_sub
    have hk_int : ∫ y in (0 : ℝ)..x, KR (s t - x) (s t - y) ^ 2 ≤ C_KR ^ 2 * sr := by
      have hle := intervalIntegral.integral_mono_on hx.1
        ((hK_sub.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.1)
        (intervalIntegrable_const (μ := volume)) fun y hy ↦ by
          change KR (s t - x) (s t - y) ^ 2 ≤ C_KR ^ 2
          rw [sq_le_sq, abs_of_nonneg hCKR_nn]; exact hKR_bd y hy
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hle
      exact hle.trans ((mul_le_mul_of_nonneg_right (hx.2.trans hsr) (sq_nonneg _)).trans_eq
        (mul_comm _ _))
    have hu_int : ∫ y in (0 : ℝ)..x, u y t ^ 2 ≤ U := by
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        ((hu_sub.pow 2).intervalIntegrable_of_Icc (μ := volume) hx.1)
        (((hu_s.pow 2).mono (Set.Icc_subset_Icc_left hx.1)).intervalIntegrable_of_Icc
          (μ := volume) hx.2)
      simp only [Pi.pow_apply] at hsp
      have hnn : 0 ≤ ∫ y in x..s t, u y t ^ 2 :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ sq_nonneg _
      linarith only [hsp, hnn]
    have hint_sq : (∫ y in (0 : ℝ)..x, KR (s t - x) (s t - y) * u y t) ^ 2 ≤ C_KR ^ 2 * sr * U :=
      hcs.trans (mul_le_mul hk_int hu_int
        (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ sq_nonneg _) (by positivity))
    have h1_sq : (cR (s t - x) * u x t) ^ 2 ≤ C_c ^ 2 * u x t ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by rw [sq_le_sq, abs_of_nonneg hCc_nn]; exact hcR_bd)
        (sq_nonneg _)
    have hR_sum : R x ^ 2 ≤ 2 * (cR (s t - x) * u x t) ^ 2 +
        2 * (∫ y in (0 : ℝ)..x, KR (s t - x) (s t - y) * u y t) ^ 2 := by
      change (cR (s t - x) * u x t + ∫ y in (0 : ℝ)..x, KR (s t - x) (s t - y) * u y t) ^ 2 ≤ _
      linarith only [sq_nonneg (cR (s t - x) * u x t -
        ∫ y in (0 : ℝ)..x, KR (s t - x) (s t - y) * u y t)]
    linarith only [hR_sum, h1_sq, hint_sq]
  have hR_int : ∫ x in (0 : ℝ)..s t, R x ^ 2 ≤ 2 * (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * U := by
    have hi_u : IntervalIntegrable (fun x ↦ 2 * C_c ^ 2 * u x t ^ 2) volume 0 (s t) :=
      (continuousOn_const.mul (hu_s.pow 2)).intervalIntegrable_of_Icc hs_p.le
    have hle := intervalIntegral.integral_mono_on hs_p.le
      ((hR_s.pow 2).intervalIntegrable_of_Icc (μ := volume) hs_p.le)
      (hi_u.add (intervalIntegrable_const (μ := volume))) hpt
    rw [intervalIntegral.integral_add hi_u (intervalIntegrable_const (μ := volume)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero] at hle
    change ∫ x in (0 : ℝ)..s t, R x ^ 2 ≤
      2 * C_c ^ 2 * U + s t * (2 * C_KR ^ 2 * sr * U) at hle
    have hU_nn : 0 ≤ U := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
    have hs_sq : s t * (2 * C_KR ^ 2 * sr * U) ≤ sr * (2 * C_KR ^ 2 * sr * U) :=
      mul_le_mul_of_nonneg_right hsr (by positivity)
    have hlin : 2 * C_c ^ 2 * U + sr * (2 * C_KR ^ 2 * sr * U) =
        2 * (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * U := by ring
    linarith only [hle, hs_sq, hlin]
  have hR_W : ∫ x in (0 : ℝ)..s t, R x ^ 2 ≤ 2 * (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * K_U * W := by
    calc ∫ x in (0 : ℝ)..s t, R x ^ 2
        ≤ 2 * (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * U := hR_int
      _ ≤ 2 * (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * (K_U * W) :=
          mul_le_mul_of_nonneg_left hU_le (by positivity)
      _ = 2 * (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * K_U * W := by ring
  linarith only [hyoung, hR_W]

/-- Moving-boundary differential inequality for `V₂` (`root.tex:531`) via two IBPs and sharp
Agmon inequality `w(0, t)² ≤ s_r ‖w_x‖²`. -/
theorem stefanTargetV2_deriv_le {α lam sr : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hsr_pos : 0 < sr) :
    ∃ a₂ > 0, ∀ {s : ℝ → ℝ} {u ux uxx ut : ℝ → ℝ → ℝ},
      (∀ τ ≥ 0, 0 < s τ) → ContinuousOn s (Set.Ici 0) →
      (∀ τ > 0, DifferentiableAt ℝ s τ) → IsStefanObserverError α lam s u ux uxx ut →
      ∀ {t : ℝ}, 0 < t → s t ≤ sr → 0 ≤ deriv s t →
        deriv (stefanTargetV2 α lam s u ux) t ≤
          -α * (∫ x in (0 : ℝ)..s t, stefanTargetStateDxx α lam s u ux uxx x t ^ 2) -
            lam * (∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2) +
            deriv s t * ((lam * sr / (4 * α)) *
              (∫ x in (0 : ℝ)..s t, stefanTargetStateDx α lam s u ux x t ^ 2) +
              a₂ * (∫ x in (0 : ℝ)..s t, stefanTargetState α lam s u x t ^ 2)) := by
  obtain ⟨C_p, C_q, C_qu, C_q1, C_q11, hCp, hCq, hCqu, hCq1, hCq11,
    hbp, hbq, hbqu, hbq1, hbq11⟩ := exists_stefan_pq_bounds α lam sr
  set K_U : ℝ := 2 * (1 + C_p ^ 2 * sr ^ 2)
  set C_c : ℝ := (lam / (2 * α)) ^ 2 * sr + C_q1
  set C_KR : ℝ := (lam / (2 * α)) * C_qu + C_q11
  set a₂ : ℝ := (1 / 2 : ℝ) * C_q ^ 2 * sr * K_U +
    (1 / 2 + (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * K_U)
  refine ⟨a₂, by positivity, fun {s u ux uxx ut} hs_pos hs_cont hs_diff herr {t} ht hsr hd_nn ↦ ?_⟩
  have hd := (stefanTargetV2_hasDerivAt hα.ne' hs_pos hs_cont hs_diff herr ht).deriv
  have hs_p : 0 < s t := hs_pos t ht.le
  let w := stefanTargetState α lam s u; let wx := stefanTargetStateDx α lam s u ux
  let wxx := stefanTargetStateDxx α lam s u ux uxx
  have hw_s := continuous_w_slice (α := α) (lam := lam) hs_cont herr.u_cont ht.le
  have hwx_s := continuous_wx_slice (α := α) (lam := lam) hs_cont herr.u_cont herr.ux_cont ht.le
  have hwxx_s := continuous_wxx_slice (α := α) (lam := lam) herr.u_cont herr.ux_cont herr.uxx_cont
    ht.le
  have hu_s := continuousOn_stefanSlice ht.le le_rfl herr.u_cont
  have hux_s := continuousOn_stefanSlice ht.le le_rfl herr.ux_cont
  let Ψ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, stefanTargetKernelq α lam (s t - x) (s t - y) * u y t
  let Ψ' : ℝ → ℝ := fun x ↦ (lam / (2 * α)) * u x t -
    ∫ y in (0 : ℝ)..x, stefanTargetKernelq1 α lam (s t - x) (s t - y) * u y t
  let Ψ'' : ℝ → ℝ := fun x ↦ (lam / (2 * α)) * ux x t -
    stefanTargetKernelq1 α lam (s t - x) (s t - x) * u x t +
    ∫ y in (0 : ℝ)..x, stefanTargetKernelq11 α lam (s t - x) (s t - y) * u y t
  have hΨ_s : ContinuousOn Ψ (Set.Icc 0 (s t)) := continuousOn_integral_lower_slice
    ((continuous_shift_pair (s t) (continuous_stefanTargetKernelq α lam)).continuousOn.mul
      (hu_s.comp continuousOn_snd fun _ hp ↦ hp.2))
  have hΨ'_s : ContinuousOn Ψ' (Set.Icc 0 (s t)) :=
    (continuousOn_const.mul hu_s).sub (continuousOn_integral_lower_slice
      ((continuous_shift_pair (s t) (continuous_stefanTargetKernelq1 α lam)).continuousOn.mul
        (hu_s.comp continuousOn_snd fun _ hp ↦ hp.2)))
  have hΨ''_s : ContinuousOn Ψ'' (Set.Icc 0 (s t)) :=
    (((continuousOn_const.mul hux_s).sub (((continuous_stefanTargetKernelq1 α lam).comp
      ((continuous_const.sub continuous_id).prodMk
        (continuous_const.sub continuous_id))).continuousOn.mul hu_s)).add
      (continuousOn_integral_lower_slice
        ((continuous_shift_pair (s t) (continuous_stefanTargetKernelq11 α lam)).continuousOn.mul
          (hu_s.comp continuousOn_snd fun _ hp ↦ hp.2))))
  have hd_Ψ : ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt Ψ (Ψ' x) x := fun x hx ↦
    (hasDerivAt_volterra_shift_x hx (continuous_stefanTargetKernelq α lam)
      (continuous_stefanTargetKernelq1 α lam) (hasDerivAt_stefanTargetKernelq_fst α lam)
      hu_s).congr_deriv (by simp only [Ψ', stefanTargetKernelq_diag])
  have hd_Ψ' : ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt Ψ' (Ψ'' x) x := fun x hx ↦
    (((herr.has_ux t ht x hx).const_mul (lam / (2 * α))).sub (hasDerivAt_volterra_shift_x hx
      (continuous_stefanTargetKernelq1 α lam) (continuous_stefanTargetKernelq11 α lam)
      (hasDerivAt_stefanTargetKernelq1_fst α lam) hu_s)).congr_deriv (by simp only [Ψ'']; ring)
  have hibp1 := intervalIntegral.integral_deriv_mul_deriv_time_eq_of_nonneg hs_p.le hΨ_s hwx_s
    hd_Ψ (fun x hx ↦ stefanTargetState_hasDerivAt_xx herr ht hx)
    (hΨ'_s.intervalIntegrable_of_Icc hs_p.le) (hwxx_s.intervalIntegrable_of_Icc hs_p.le)
  have hibp2 := intervalIntegral.integral_deriv_mul_deriv_time_eq_of_nonneg hs_p.le hΨ'_s hw_s
    hd_Ψ' (fun x hx ↦ stefanTargetState_hasDerivAt_x herr ht hx)
    (hΨ''_s.intervalIntegrable_of_Icc hs_p.le) (hwx_s.intervalIntegrable_of_Icc hs_p.le)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨ'0 : Ψ' 0 = (lam / (2 * α)) * w 0 t := by simp [Ψ', w, stefanTargetState_def]
  have hwx0 := stefanTargetState_bc_left herr ht
  have hws := stefanTargetState_bc_right herr ht.le
  let cR : ℝ → ℝ := fun a ↦ (lam / (2 * α)) ^ 2 * a - stefanTargetKernelq1 α lam a a
  let KR : ℝ → ℝ → ℝ := fun a b ↦
    (lam / (2 * α)) * goursatKernelDu (-(lam / α)) a b + stefanTargetKernelq11 α lam a b
  let R : ℝ → ℝ := fun x ↦ cR (s t - x) * u x t +
    ∫ y in (0 : ℝ)..x, KR (s t - x) (s t - y) * u y t
  have hKR_c : Continuous (fun p : ℝ × ℝ ↦ KR p.1 p.2) :=
    (continuous_const.mul (continuous_goursatKernelDu _)).add
      (continuous_stefanTargetKernelq11 α lam)
  have hcR_c : Continuous cR := (continuous_const.mul continuous_id).sub
    ((continuous_stefanTargetKernelq1 α lam).comp (continuous_id.prodMk continuous_id))
  have hR_s : ContinuousOn R (Set.Icc 0 (s t)) :=
    ((hcR_c.comp (continuous_const.sub continuous_id)).continuousOn.mul hu_s).add
      (continuousOn_integral_lower_slice ((continuous_shift_pair (s t) hKR_c).continuousOn.mul
        (hu_s.comp continuousOn_snd fun _ hp ↦ hp.2)))
  have hftc_w : ∫ x in (0 : ℝ)..s t, w x t * wx x t = -(1 / 2 : ℝ) * w 0 t ^ 2 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs_p.le
      ((hw_s.pow 2).const_mul (1 / 2 : ℝ))
      (fun x hx ↦ (((stefanTargetState_hasDerivAt_x herr ht hx).pow 2).const_mul
        (1 / 2 : ℝ)).congr_deriv (by
          dsimp only [Pi.mul_apply]; rw [show w x t * wx x t = _ by rfl]; ring))
      ((hw_s.mul hwx_s).intervalIntegrable_of_Icc hs_p.le)
    simp only [Pi.mul_apply, Pi.pow_apply] at h1
    dsimp only [w] at h1 ⊢; rw [hws] at h1; linarith
  have hi_wwx : IntervalIntegrable (fun x ↦ (lam / (2 * α)) * (w x t * wx x t)) volume 0 (s t) :=
    (continuousOn_const.mul (hw_s.mul hwx_s)).intervalIntegrable_of_Icc hs_p.le
  have hi_wR : IntervalIntegrable (fun x ↦ w x t * R x) volume 0 (s t) :=
    (hw_s.mul hR_s).intervalIntegrable_of_Icc hs_p.le
  have hΦ_eq : ∫ x in (0 : ℝ)..s t, wxx x t * Ψ x =
      wx (s t) t * Ψ (s t) + (lam / (4 * α)) * w 0 t ^ 2 + ∫ x in (0 : ℝ)..s t, w x t * R x := by
    have hmul_comm1 : ∫ x in (0 : ℝ)..s t, wxx x t * Ψ x = ∫ x in (0 : ℝ)..s t, Ψ x * wxx x t :=
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    have hR_split (x : ℝ) (hx : x ∈ Set.Icc 0 (s t)) :
        ∫ y in (0 : ℝ)..x, KR (s t - x) (s t - y) * u y t =
          (lam / (2 * α)) * (∫ y in (0 : ℝ)..x,
            goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t) +
          ∫ y in (0 : ℝ)..x, stefanTargetKernelq11 α lam (s t - x) (s t - y) * u y t := by
      have hu_sub := hu_s.mono (Set.Icc_subset_Icc_right hx.2)
      have h1 : IntervalIntegrable (fun y ↦ (lam / (2 * α)) *
          (goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t)) volume 0 x :=
        (continuousOn_const.mul (((continuous_goursatKernelDu _).comp
          (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn.mul
            hu_sub)).intervalIntegrable_of_Icc hx.1
      have h2 : IntervalIntegrable (fun y ↦
          stefanTargetKernelq11 α lam (s t - x) (s t - y) * u y t) volume 0 x :=
        (((continuous_stefanTargetKernelq11 α lam).comp
          (continuous_const.prodMk (continuous_const.sub continuous_id))).continuousOn.mul
            hu_sub).intervalIntegrable_of_Icc hx.1
      calc ∫ y in (0 : ℝ)..x, KR (s t - x) (s t - y) * u y t
          = ∫ y in (0 : ℝ)..x, ((lam / (2 * α)) *
              (goursatKernelDu (-(lam / α)) (s t - x) (s t - y) * u y t) +
              stefanTargetKernelq11 α lam (s t - x) (s t - y) * u y t) :=
            intervalIntegral.integral_congr fun y _ ↦ by dsimp only [KR]; ring
        _ = _ := by
            rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
    have hmul_comm3 : ∫ x in (0 : ℝ)..s t, Ψ'' x * w x t =
        (lam / (2 * α)) * (∫ x in (0 : ℝ)..s t, w x t * wx x t) +
          ∫ x in (0 : ℝ)..s t, w x t * R x := by
      calc ∫ x in (0 : ℝ)..s t, Ψ'' x * w x t
          = ∫ x in (0 : ℝ)..s t, ((lam / (2 * α)) * (w x t * wx x t) + w x t * R x) :=
            intervalIntegral.integral_congr fun x hx ↦ by
              rw [Set.uIcc_of_le hs_p.le] at hx
              dsimp only [Ψ'', R, cR, w, wx]
              rw [hR_split x hx, stefanTargetStateDx_def]; ring
        _ = (lam / (2 * α)) * (∫ x in (0 : ℝ)..s t, w x t * wx x t) +
              ∫ x in (0 : ℝ)..s t, w x t * R x := by
            rw [intervalIntegral.integral_add hi_wwx hi_wR, intervalIntegral.integral_const_mul]
    dsimp only [w, wx, wxx] at hibp1 hibp2 hftc_w hmul_comm1 hmul_comm3 ⊢
    rw [hmul_comm1, hibp1, hΨ0, hwx0, hibp2, hws, hΨ'0, hmul_comm3, hftc_w]; ring
  set W : ℝ := ∫ x in (0 : ℝ)..s t, w x t ^ 2
  set Wx : ℝ := ∫ x in (0 : ℝ)..s t, wx x t ^ 2
  have hWx_nn : 0 ≤ Wx := intervalIntegral.integral_nonneg hs_p.le fun _ _ ↦ sq_nonneg _
  have hΨ_bd : wx (s t) t * Ψ (s t) ≤
      (1 / 2 : ℝ) * wx (s t) t ^ 2 + (1 / 2 : ℝ) * C_q ^ 2 * sr * K_U * W :=
    stefanTargetV2_psi_bd hsr_pos hs_p hsr hu_s hw_s hCp hCq rfl hbp hbq (wx (s t) t)
  have hagmon : (lam / (4 * α)) * w 0 t ^ 2 ≤ (lam * sr / (4 * α)) * Wx := by
    have hag := agmon_left_end_of_right_zero hs_p.le hw_s hwx_s
      (fun x hx ↦ stefanTargetState_hasDerivAt_x herr ht hx) (stefanTargetState_bc_right herr ht.le)
    rw [sub_zero] at hag
    have h1 : w 0 t ^ 2 ≤ sr * Wx := hag.trans (mul_le_mul_of_nonneg_right hsr hWx_nn)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ lam / (4 * α) by positivity)
    rwa [show (lam / (4 * α)) * (sr * Wx) = (lam * sr / (4 * α)) * Wx by ring] at h2
  have hR_bd : ∫ x in (0 : ℝ)..s t, w x t * R x ≤
      (1 / 2 + (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * K_U) * W :=
    stefanTargetV2_remainder_bd hα hlam hs_p hsr hu_s hw_s hCp hCqu hCq1 hCq11 rfl rfl rfl
      hbp hbqu hbq1 hbq11
  have hΦ_le : ∫ x in (0 : ℝ)..s t, wxx x t * Ψ x ≤
      (1 / 2 : ℝ) * wx (s t) t ^ 2 + (lam * sr / (4 * α)) * Wx + a₂ * W := by
    have hW_split : (1 / 2 : ℝ) * C_q ^ 2 * sr * K_U * W +
        (1 / 2 + (C_c ^ 2 + C_KR ^ 2 * sr ^ 2) * K_U) * W = a₂ * W := by
      dsimp only [a₂]; ring
    linarith only [hΦ_eq, hΨ_bd, hagmon, hR_bd, hW_split]
  have hmul := mul_le_mul_of_nonneg_left hΦ_le hd_nn
  have hderiv_eq : deriv (stefanTargetV2 α lam s u ux) t =
      -α * (∫ x in (0 : ℝ)..s t, wxx x t ^ 2) - lam * Wx -
        (1 / 2 : ℝ) * deriv s t * wx (s t) t ^ 2 +
        deriv s t * ∫ x in (0 : ℝ)..s t, wxx x t * Ψ x := hd
  linarith only [hderiv_eq, hmul]

end Papers.arxiv_2111_11617

end

end
