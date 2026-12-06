module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A M Ishtiaque Mahbub, Andreas A.
   Malikopoulos, "A Platoon Formation Framework in a Mixed Traffic Environment",
   arXiv:2103.03393, https://arxiv.org/abs/2103.03393. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2103_03393.Corridor

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Vehicle Platoon Formation Analysis and Transition Feasibility

Analytical characterization of buffer-zone entry speeds, CAV control sign conditions, the
unconstrained two-vehicle bang-coast transition law, and exact state, control, and control-zone
length feasibility bounds (`arXiv:2103.03393v2`, Section II and Sections III-A–III-B).

## Main declarations

- `Papers.arxiv_2103_03393.ovmSteadyStateSpeed_lt_vMax`: under exact delayed optimal-velocity
  car-following in steady state on `[t^b, t^c]`, the follower's speed at `t^c` equals the OVM
  equilibrium speed and is strictly less than `v_max`.
- `Papers.arxiv_2103_03393.lemma1_ovm_counterexample`: explicit two-vehicle steady-state
  trajectory satisfying the delayed OVM dynamics on `[t^b, t^c]` with `v_1(t^c) < v_max` and
  `v_2(t^c) < v_max`.
- `Papers.arxiv_2103_03393.entrySpeed_eq_vMax_of_twoMode`: inductive proof of
  `v_i(t^c) = v_max` for all `i ∈ {1, ..., N}` under the two-mode car-following model.
- `Papers.arxiv_2103_03393.no_platoonFormation_of_nonneg_control`: nonnegative CAV control
  `u_1(t) ≥ 0` on `[t^c, t^f]` prevents `δ_2(t)` from decreasing and rules out platoon formation.
- `Papers.arxiv_2103_03393.lemma2_part2_counterexample`: explicit trajectory showing that
  `u_1(t) < 0` on `[t^c, t^a]` followed by re-acceleration prevents `δ_2(t) ≤ 0` on `[t^c, t^f]`
  regardless of `L_c`.
- `Papers.arxiv_2103_03393.platoonTransition_of_neg_control`: negative CAV control on `[t^c, t^a]`
  followed by coasting at `v_1(t^a)` yields `v_1(t^a) < v_max`, a unique transition time
  `t^s > t^c` where `δ_2(t^s) = 0`, and admissible transition/stabilization for sufficiently large
  `L_c` and `t^f`.
- `Papers.arxiv_2103_03393.twoVehTransitionInput`,
  `Papers.arxiv_2103_03393.platoonGap_at_transition_twoVehicle`,
  `Papers.arxiv_2103_03393.existsUnique_transitionInput_twoVehicle`: unique unconstrained CAV
  deceleration `u_p = -2 * δ_2(t^c) / (τ^t)^2` and exact bang-coast trajectory realization.
- `Papers.arxiv_2103_03393.twoVehLowerBound`, `Papers.arxiv_2103_03393.twoVehPhi1`,
  `Papers.arxiv_2103_03393.twoVehPhi2`, `Papers.arxiv_2103_03393.twoVehUpperBound`,
  `Papers.arxiv_2103_03393.feasible_control_and_speed_iff_twoVehicle`,
  `Papers.arxiv_2103_03393.feasible_controlZone_length_iff_twoVehicle`,
  `Papers.arxiv_2103_03393.feasible_transitionDuration_iff_twoVehicle`: exact `↔` feasibility
  conditions on the two-vehicle transition duration `τ^t`.

## Source correspondence

- `LCSS_revision_FINAL.tex` (`arXiv:2103.03393v2`):
  - Section II: entry-speed analysis (Lemma 1).
  - Section III-A: CAV control sign characterization (Lemma 2) and unconstrained two-vehicle
    transition law (Theorem 1, (11)).
  - Section III-B: state/control bounds (Lemma 3, (12)), control-zone length bound (Lemma 4,
    (13)), and combined feasibility interval (Theorem 2, (15)).

## Formalization notes

Two statement discrepancies in Sections II and III-A of `LCSS_revision_FINAL.tex`
(`arXiv:2103.03393v2`) are formalized with compiling counterexamples (`lemma1_ovm_counterexample`,
`lemma2_part2_counterexample`) and repaired statements (`entrySpeed_eq_vMax_of_twoMode`,
`platoonTransition_of_neg_control`); see `README.md#formalization-notes`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2103_03393

/-! ### Private Calculus and Piecewise Helpers -/

private lemma ite_le_left {α : Type*} (a b : α) {t m : ℝ} (h : t ≤ m) :
    (if t ≤ m then a else b) = a := ite_eq_left h

private lemma ite_le_right {α : Type*} (a b : α) {t m : ℝ} (h : m < t) :
    (if t ≤ m then a else b) = b := ite_eq_right (not_le_of_gt h)

private lemma eq_of_hasDerivAt_zero_on_Icc {g : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hcont : ContinuousOn g (Icc c d)) (hderiv : ∀ t ∈ Ioo c d, HasDerivAt g 0 t) :
    g d = g c := by
  have hle : g c ≤ g d :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc c d) hcont
      (fun t ht ↦ (hderiv t ((interior_Icc (α := ℝ)) ▸ ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  have hge : g d ≤ g c :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c d) hcont
      (fun t ht ↦ (hderiv t ((interior_Icc (α := ℝ)) ▸ ht)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl) ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  exact le_antisymm hge hle

private lemma antitoneOn_vel_of_neg {p v u : ℝ → ℝ} {a b : ℝ}
    (h : DoubleIntegratorOn p v u a b) (hu : ∀ t ∈ Icc a b, u t < 0) :
    AntitoneOn v (Icc a b) := by
  classical
  rw [doubleIntegratorOn_iff] at h
  obtain ⟨_, _, hv_cont, F, hv_deriv⟩ := h
  intro x hx y hy hxy
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := F) (s := Icc a b)
    (Q := fun c d ↦ v d ≤ v c) (fun c d hcd hsub hdisj ↦ ?_)
    (fun _ _ _ _ _ _ h₁ h₂ ↦ h₂.trans h₁) hxy (Icc_subset_Icc hx.1 hy.2)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c d) (hv_cont.mono hsub)
    (f' := u) (fun t ht ↦ ?_) (fun t ht ↦ ?_) ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd
  · have ht' : t ∈ Ioo c d := (interior_Icc (α := ℝ)) ▸ ht
    have ht_ab : t ∈ Ioo a b :=
      ⟨(hsub ⟨le_rfl, hcd⟩).1.trans_lt ht'.1, ht'.2.trans_le (hsub ⟨hcd, le_rfl⟩).2⟩
    exact (hv_deriv t ⟨ht_ab, fun hF ↦ Set.disjoint_left.mp hdisj hF ht'⟩).hasDerivWithinAt
  · have ht' : t ∈ Ioo c d := (interior_Icc (α := ℝ)) ▸ ht
    have ht_ab : t ∈ Icc a b :=
      ⟨(hsub ⟨le_rfl, hcd⟩).1.trans ht'.1.le, ht'.2.le.trans (hsub ⟨hcd, le_rfl⟩).2⟩
    exact (hu t ht_ab).le

private lemma affine_hasDerivAt (a b c x : ℝ) :
    HasDerivAt (fun t ↦ a + b * (t - c)) b x := by
  simpa using ((hasDerivAt_id x).sub_const c).const_mul b |>.const_add a

private lemma continuousOn_affine (a b c : ℝ) (s : Set ℝ) :
    ContinuousOn (fun t ↦ a + b * (t - c)) s :=
  (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn

private lemma hasDerivWithinAt_left_of_doubleIntegrator {p v u : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (h : DoubleIntegratorOn p v u a b) :
    HasDerivWithinAt p (v b) (Iic b) b := by
  rw [doubleIntegratorOn_iff] at h
  obtain ⟨hp_cont, hp_deriv, hv_cont, _⟩ := h
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hv_cont b ⟨hab.le, le_rfl⟩) ε hε
  refine ⟨min δ (b - a), lt_min hδ_pos (sub_pos.mpr hab), fun x hx hdist ↦ ?_⟩
  have hxb : x < b := lt_of_le_of_ne hx.1 hx.2
  have hdist_ba : b - x < b - a := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxb)] at hdist
    exact lt_of_lt_of_le (by linarith) (min_le_right δ (b - a))
  have hax : a < x := by linarith
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope p v hxb
    (hp_cont.mono (Icc_subset_Icc hax.le le_rfl))
    (fun y hy ↦ hp_deriv y ⟨hax.trans hy.1, hy.2⟩)
  have hξ_Icc : ξ ∈ Icc a b := ⟨(hax.trans hξ_mem.1).le, hξ_mem.2.le⟩
  have hξ_dist : dist ξ b < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ_mem.2)]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxb)] at hdist
    exact lt_of_lt_of_le (by linarith [hξ_mem.1]) (min_le_left δ (b - a))
  have hflip : (p x - p b) / (x - b) = (p b - p x) / (b - x) := by
    field_simp [sub_ne_zero.mpr hxb.ne, sub_ne_zero.mpr hxb.ne.symm]
    ring
  rw [slope_def_field, hflip, ← hξ_eq]
  exact hδ hξ_Icc hξ_dist

private lemma continuousOn_Icc_glue {f g : ℝ → ℝ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hf : ContinuousOn f (Icc a m)) (hg : ContinuousOn g (Icc m b))
    (hfg : f m = g m) :
    ContinuousOn (fun t ↦ if t ≤ m then f t else g t) (Icc a b) := by
  let h : ℝ → ℝ := fun t ↦ if t ≤ m then f t else g t
  have hf_h : ContinuousOn h (Icc a m) :=
    hf.congr fun t ht ↦ ite_le_left (f t) (g t) ht.2
  have hg_h : ContinuousOn h (Icc m b) := by
    refine hg.congr fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · dsimp [h]
      rw [← heq]
      exact (ite_le_left (f m) (g m) le_rfl).trans hfg
    · exact ite_le_right (f t) (g t) hlt
  intro x hx
  rcases lt_trichotomy x m with hlt | heq | hgt
  · have hsub : Icc a b ∩ Iio m ⊆ Icc a m := fun y hy ↦ ⟨hy.1.1, hy.2.le⟩
    exact (hf_h x ⟨hx.1, hlt.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Iio_mem_nhds hlt)) hsub)
  · rw [heq]
    have hunion : Icc a b = Icc a m ∪ Icc m b := (Icc_union_Icc_eq_Icc ham hmb).symm
    rw [hunion]
    exact (hf_h m ⟨ham, le_rfl⟩).union (hg_h m ⟨le_rfl, hmb⟩)
  · have hsub : Icc a b ∩ Ioi m ⊆ Icc m b := fun y hy ↦ ⟨hy.2.le, hy.1.2⟩
    exact (hg_h x ⟨hgt.le, hx.2⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Icc a b) (Ioi_mem_nhds hgt)) hsub)

/-! ### 1. Entry Speed Under Delayed OVM vs. Two-Mode Car-Following -/

/-- Under exact delayed optimal-velocity car-following and steady-state flow on `[t^b, t^c]` with
`0 < ρ`, `0 ≤ η`, and `η < t^c - t^b`, the follower's speed at `t^c` equals the OVM equilibrium
speed at the steady-state gap and is strictly less than `v_max`
(Lemma 1 analysis, `LCSS_revision_FINAL.tex:267-275`). -/
theorem ovmSteadyStateSpeed_lt_vMax (c : MixedTrafficCorridor) {ρ η : ℝ}
    {p_prev p_curr v_prev v_curr u_prev u_curr : ℝ → ℝ}
    (hρ : 0 < ρ) (hη_nonneg : 0 ≤ η)
    (hη_lt : η < c.entryControlTime - c.entryBufferTime)
    (hdi_prev : DoubleIntegratorOn p_prev v_prev u_prev c.entryBufferTime c.entryControlTime)
    (hdi_curr : DoubleIntegratorOn p_curr v_curr u_curr c.entryBufferTime c.entryControlTime)
    (hovm : OVMFollowingOn c ρ η p_prev p_curr v_curr u_curr c.entryBufferTime c.entryControlTime)
    (hss : SteadyStateFlowOn c ρ p_prev p_curr v_prev v_curr c.entryBufferTime c.entryControlTime) :
    v_curr c.entryControlTime < c.vMax ∧
      ∃ c_gap : ℝ,
        (∀ t ∈ Icc c.entryBufferTime c.entryControlTime,
          platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr t = c_gap) ∧
        v_curr c.entryControlTime =
          ovmEquilibriumSpeed c.vMax c_gap
            (dynamicSpacing ρ c.standstillGap v_curr c.entryControlTime) := by
  let t_b := c.entryBufferTime
  let t_c := c.entryControlTime
  have ht_bc : t_b < t_c := c.entryBufferTime_lt_entryControlTime
  rw [steadyStateFlowOn_def] at hss
  obtain ⟨⟨c_gap, hgap⟩, hdv⟩ := hss
  rw [doubleIntegratorOn_iff] at hdi_prev hdi_curr
  obtain ⟨hp_prev_cont, hp_prev_deriv, _, _⟩ := hdi_prev
  obtain ⟨hp_curr_cont, hp_curr_deriv, hv_curr_cont, F, hv_curr_deriv⟩ := hdi_curr
  have hp_diff_const : ∀ t ∈ Icc t_b t_c, p_prev t - p_curr t = p_prev t_b - p_curr t_b := by
    intro t ht
    refine eq_of_hasDerivAt_zero_on_Icc ht.1
      ((hp_prev_cont.sub hp_curr_cont).mono (Icc_subset_Icc_right ht.2)) fun s hs ↦ ?_
    have hs_ab : s ∈ Ioo t_b t_c := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdv_s : v_curr s - v_prev s = 0 := hdv s (Ioo_subset_Icc_self hs_ab)
    have hsub := (hp_prev_deriv s hs_ab).sub (hp_curr_deriv s hs_ab)
    convert hsub using 1
    linarith
  have hv_const : ∀ t ∈ Icc t_b t_c, v_curr t = v_curr t_b := by
    intro t ht
    have hg1 := hgap t ht
    have hg0 := hgap t_b ⟨le_rfl, ht_bc.le⟩
    rw [platoonGap_apply] at hg1 hg0
    have hpd := hp_diff_const t ht
    have hmul : ρ * v_curr t = ρ * v_curr t_b := by linarith
    exact mul_left_cancel₀ hρ.ne' hmul
  have h_lo_lt : max t_b (t_b + η) < t_c := max_lt ht_bc (by linarith)
  obtain ⟨t₀, ht₀⟩ := ((Set.Ioo_infinite h_lo_lt).sdiff F.finite_toSet).nonempty
  simp only [Set.mem_sdiff, Set.mem_Ioo, max_lt_iff, Finset.mem_coe] at ht₀
  obtain ⟨⟨⟨htb_lt, htbh_lt⟩, htc_gt⟩, ht₀F⟩ := ht₀
  have ht₀_Ioo : t₀ ∈ Ioo t_b t_c := ⟨htb_lt, htc_gt⟩
  have ht₀_Icc : t₀ ∈ Icc t_b t_c := Ioo_subset_Icc_self ht₀_Ioo
  have ht₀_del_Icc : t₀ - η ∈ Icc t_b t_c := ⟨by linarith, by linarith⟩
  have hu_deriv : HasDerivAt v_curr (u_curr t₀) t₀ := hv_curr_deriv t₀ ⟨ht₀_Ioo, ht₀F⟩
  have hv_ev : v_curr =ᶠ[𝓝 t₀] fun _ ↦ v_curr t_b := by
    filter_upwards [Ioo_mem_nhds htb_lt htc_gt] with x hx
    exact hv_const x (Ioo_subset_Icc_self hx)
  have hu_zero : u_curr t₀ = 0 :=
    hu_deriv.unique ((hasDerivAt_const t₀ (v_curr t_b)).congr_of_eventuallyEq hv_ev)
  rw [ovmFollowingOn_def] at hovm
  have hovm_t₀ := hovm t₀ ht₀_Icc
  rw [hu_zero] at hovm_t₀
  have h_eq_del :
      ovmEquilibriumSpeed c.vMax
        (platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr (t₀ - η))
        (dynamicSpacing ρ c.standstillGap v_curr (t₀ - η)) = v_curr (t₀ - η) := by
    rcases mul_eq_zero.mp hovm_t₀.symm with hsens | hsub
    · exact False.elim (c.sensitivity_pos.ne' hsens)
    · exact sub_eq_zero.mp hsub
  have hv_del_tc : v_curr (t₀ - η) = v_curr t_c := by
    rw [hv_const (t₀ - η) ht₀_del_Icc, hv_const t_c ⟨ht_bc.le, le_rfl⟩]
  have hs_del_tc :
      dynamicSpacing ρ c.standstillGap v_curr (t₀ - η) =
        dynamicSpacing ρ c.standstillGap v_curr t_c := by
    rw [dynamicSpacing_apply, dynamicSpacing_apply, hv_del_tc]
  have hg_del :
      platoonGap c.vehLength ρ c.standstillGap p_prev p_curr v_curr (t₀ - η) = c_gap :=
    hgap (t₀ - η) ht₀_del_Icc
  have hv_eq_ovm :
      v_curr t_c =
        ovmEquilibriumSpeed c.vMax c_gap (dynamicSpacing ρ c.standstillGap v_curr t_c) := by
    rw [← hv_del_tc, ← h_eq_del, hg_del, hs_del_tc]
  refine ⟨?_, c_gap, hgap, hv_eq_ovm⟩
  rw [hv_eq_ovm]
  exact ovmEquilibriumSpeed_lt_vMax c.vMax_pos c_gap _

private lemma one_sub_tanh_eq (x : ℝ) :
    1 - Real.tanh x = 2 / (Real.exp (2 * x) + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp x + Real.exp (-x) := add_pos (Real.exp_pos x) (Real.exp_pos (-x))
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h2x : Real.exp (x * 2) = Real.exp x * Real.exp x := by rw [mul_two, Real.exp_add]
  have hcancel : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp [hpos.ne', hexp_pos.ne']
  rw [h2x]
  calc
    (Real.exp x + Real.exp (-x) - (Real.exp x - Real.exp (-x))) * (Real.exp x * Real.exp x + 1)
      = 2 * (Real.exp (-x) * Real.exp x) * Real.exp x + 2 * Real.exp (-x) := by ring
    _ = 2 * (Real.exp x + Real.exp (-x)) := by rw [hcancel]; ring

private lemma two_pow_lt_exp (n : ℕ) (hn : n ≠ 0) : (2 : ℝ) ^ n < Real.exp n := by
  have h2e : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hpow : (2 : ℝ) ^ n < (Real.exp 1) ^ n := pow_lt_pow_left₀ h2e (by norm_num) hn
  rwa [← Real.exp_nat_mul, mul_one] at hpow

/-- Explicit two-vehicle steady-state trajectory satisfying the delayed OVM dynamics on
`[t^b, t^c]` with positive platoon gap `δ_2(t^c) > 0` and both entry speeds strictly below
`v_max` (refutation of literal Lemma 1 under delayed OVM,
`LCSS_revision_FINAL.tex:267-275`). -/
theorem lemma1_ovm_counterexample :
    ∃ c : MixedTrafficCorridor, ∃ ρ₁ ρ₂ η₁ η₂ : ℝ, ∃ p₁ v₁ u₁ p₂ v₂ u₂ : ℝ → ℝ,
      0 < ρ₁ ∧ 0 < ρ₂ ∧
      0 ≤ η₁ ∧ η₁ ≤ c.maxDelay ∧
      0 ≤ η₂ ∧ η₂ ≤ c.maxDelay ∧
      DoubleIntegratorOn p₁ v₁ u₁ c.entryBufferTime c.entryControlTime ∧
      DoubleIntegratorOn p₂ v₂ u₂ c.entryBufferTime c.entryControlTime ∧
      StateControlBoundsOn c v₁ u₁ c.entryBufferTime c.entryControlTime ∧
      StateControlBoundsOn c v₂ u₂ c.entryBufferTime c.entryControlTime ∧
      OVMFreeFlowOn c ρ₁ η₁ v₁ u₁ c.entryBufferTime c.entryControlTime ∧
      OVMFollowingOn c ρ₂ η₂ p₁ p₂ v₂ u₂ c.entryBufferTime c.entryControlTime ∧
      SteadyStateFlowOn c ρ₂ p₁ p₂ v₁ v₂ c.entryBufferTime c.entryControlTime ∧
      0 < platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ c.entryControlTime ∧
      v₁ c.entryControlTime < c.vMax ∧
      v₂ c.entryControlTime < c.vMax := by
  have hexp44_gt : (1 : ℝ) < Real.exp 44 :=
    lt_trans (by norm_num) (two_pow_lt_exp 44 (by norm_num))
  have h_sub_22 := one_sub_tanh_eq 22
  have h_sub_42 := one_sub_tanh_eq 42
  have h_sub_50 := one_sub_tanh_eq 50
  norm_num at h_sub_22 h_sub_42 h_sub_50
  have htanh22_pos : (0 : ℝ) < Real.tanh 22 := by
    have hdiv : 2 / (Real.exp 44 + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have h_pos : (0 : ℝ) < 1 + Real.tanh 22 - Real.tanh 42 := by
    have h1 : Real.tanh 42 < 1 := (abs_lt.mp (Real.abs_tanh_lt_one 42)).2
    linarith
  have h_lt_50 : 1 + Real.tanh 22 - Real.tanh 42 < Real.tanh 50 := by
    have hexp40_gt : (3 : ℝ) < Real.exp 40 :=
      lt_trans (by norm_num) (two_pow_lt_exp 40 (by norm_num))
    have hexp56_gt : (3 : ℝ) < Real.exp 56 :=
      lt_trans (by norm_num) (two_pow_lt_exp 56 (by norm_num))
    have hexp84_gt : 2 * (Real.exp 44 + 1) < Real.exp 84 + 1 := by
      have h84 : Real.exp 84 = Real.exp 44 * Real.exp 40 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hexp100_gt : 2 * (Real.exp 44 + 1) < Real.exp 100 + 1 := by
      have h100 : Real.exp 100 = Real.exp 44 * Real.exp 56 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hd1 : 1 / (Real.exp 84 + 1) < 1 / (2 * (Real.exp 44 + 1)) :=
      one_div_lt_one_div_of_lt (by linarith) hexp84_gt
    have hd2 : 1 / (Real.exp 100 + 1) < 1 / (2 * (Real.exp 44 + 1)) :=
      one_div_lt_one_div_of_lt (by linarith) hexp100_gt
    have hhalf :
        1 / (2 * (Real.exp 44 + 1)) + 1 / (2 * (Real.exp 44 + 1)) = 1 / (Real.exp 44 + 1) := by
      field_simp; ring
    have hsum : 1 / (Real.exp 84 + 1) + 1 / (Real.exp 100 + 1) < 1 / (Real.exp 44 + 1) := by
      linarith
    rw [div_eq_mul_one_div] at h_sub_22 h_sub_42 h_sub_50
    linarith
  have hcont_tanh : ContinuousOn Real.tanh (Icc 0 50) := by
    have hcont : Continuous Real.tanh := by
      have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := by
        ext x
        exact Real.tanh_eq_sinh_div_cosh x
      rw [heq]
      exact Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne'
    exact hcont.continuousOn
  have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 50) hcont_tanh
    ⟨by simpa using h_pos.le, h_lt_50.le⟩
  obtain ⟨c_gap, hc_mem, hc_tanh⟩ := hivt
  have hc_pos : 0 < c_gap := by
    rcases eq_or_lt_of_le hc_mem.1 with h0 | hgt
    · rw [← h0, Real.tanh_zero] at hc_tanh
      linarith
    · exact hgt
  have htanh22_lt : Real.tanh 22 < 1 := (abs_lt.mp (Real.abs_tanh_lt_one 22)).2
  have htanh22_gt : -1 < Real.tanh 22 := (abs_lt.mp (Real.abs_tanh_lt_one 22)).1
  have hden_pos : 0 < 1 + Real.tanh 22 := by linarith
  have hden_lt : 1 + Real.tanh 22 < 2 := by linarith
  let vMaxVal : ℝ := 40 / (1 + Real.tanh 22)
  have hvMax_gt_20 : 20 < vMaxVal := by
    dsimp [vMaxVal]
    rw [lt_div_iff₀ hden_pos]
    linarith
  let c : MixedTrafficCorridor :=
    ⟨300, 1000, 0, 2, 10, 10, vMaxVal, -3, 2, 4, 2, 1, 1, 4,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by linarith,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let p₁ : ℝ → ℝ := fun t ↦ 20 * t + 100
  let v₁ : ℝ → ℝ := fun _ ↦ 20
  let u₁ : ℝ → ℝ := fun _ ↦ 0
  let p₂ : ℝ → ℝ := fun t ↦ 20 * t + 100 - c_gap - 46
  let v₂ : ℝ → ℝ := fun _ ↦ 20
  let u₂ : ℝ → ℝ := fun _ ↦ 0
  refine ⟨c, 1, 2, 1, 1, p₁, v₁, u₁, p₂, v₂, u₂, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine DoubleIntegratorOn.of_hasDerivAt (fun t _ ↦ ?_) (fun t _ ↦ hasDerivAt_const t 20)
    simpa [p₁] using ((hasDerivAt_id t).const_mul 20).add_const 100
  · refine DoubleIntegratorOn.of_hasDerivAt (fun t _ ↦ ?_) (fun t _ ↦ hasDerivAt_const t 20)
    have h : HasDerivAt (fun x : ℝ ↦ 20 * x + (100 - c_gap - 46)) 20 t := by
      simpa using ((hasDerivAt_id t).const_mul 20).add_const (100 - c_gap - 46)
    convert h using 1
    ext x
    ring
  · exact ⟨fun _ _ ↦ ⟨by norm_num, hvMax_gt_20.le⟩, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  · exact ⟨fun _ _ ↦ ⟨by norm_num, hvMax_gt_20.le⟩, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  · rw [ovmFreeFlowOn_def]
    intro t _
    rw [ovmFreeFlowSpeed_def, dynamicSpacing_apply]
    have h22 : (1 : ℝ) * 20 + 2 = 22 := by norm_num
    rw [h22]
    have hff : (vMaxVal / 2) * (1 + Real.tanh 22) = 20 := by
      dsimp [vMaxVal]
      field_simp [hden_pos.ne']
      ring
    change 0 = 1 * ((vMaxVal / 2) * (1 + Real.tanh 22) - 20)
    rw [hff]
    norm_num
  · rw [ovmFollowingOn_def]
    intro t _
    rw [ovmEquilibriumSpeed_def, platoonGap_apply, dynamicSpacing_apply]
    have hgap_eq :
        p₁ (t - 1) - p₂ (t - 1) - (2 * v₂ (t - 1) + 2) - 4 = c_gap := by
      dsimp [p₁, p₂, v₂]
      ring
    have h42 : (2 : ℝ) * v₂ (t - 1) + 2 = 42 := by
      dsimp [v₂]
      norm_num
    rw [hgap_eq, h42, hc_tanh]
    have heq20 : (vMaxVal / 2) * (1 + Real.tanh 22 - Real.tanh 42 + Real.tanh 42) = 20 := by
      have harg : 1 + Real.tanh 22 - Real.tanh 42 + Real.tanh 42 = 1 + Real.tanh 22 := by ring
      rw [harg]
      dsimp [vMaxVal]
      field_simp [hden_pos.ne']
      ring
    change 0 = 1 * ((vMaxVal / 2) * (1 + Real.tanh 22 - Real.tanh 42 + Real.tanh 42) - 20)
    rw [heq20]
    norm_num
  · rw [steadyStateFlowOn_def]
    refine ⟨⟨c_gap, fun t _ ↦ ?_⟩, fun t _ ↦ ?_⟩
    · rw [platoonGap_apply]
      dsimp [p₁, p₂, v₂, c]
      ring
    · dsimp [v₁, v₂]
      ring
  · rw [platoonGap_apply]
    have hgap_tc : p₁ c.entryControlTime - p₂ c.entryControlTime -
        (2 * v₂ c.entryControlTime + c.standstillGap) - c.vehLength = c_gap := by
      dsimp [p₁, p₂, v₂, c]
      ring
    rw [hgap_tc]
    exact hc_pos
  · exact hvMax_gt_20
  · exact hvMax_gt_20

/-- Under the two-mode car-following model on `[t^b, t^c]`, if `v_1(t^c) = v_max` and each
follower `i ∈ {2, ..., N}` travels either in decoupled free-flow mode (`δ_i(t) > 0`) or in
coupled following mode (`δ_i(t) ≤ 0`), then `v_i(t^c) = v_max` for every `i ∈ {1, ..., N}`
(amended Lemma 1, `LCSS_revision_FINAL.tex:267-275`;
Assumption 1, `LCSS_revision_FINAL.tex:244-246`). -/
theorem entrySpeed_eq_vMax_of_twoMode (c : MixedTrafficCorridor) (N : ℕ)
    (ρ : ℕ → ℝ) (p v : ℕ → ℝ → ℝ)
    (hv1 : v 1 c.entryControlTime = c.vMax)
    (htwo : ∀ i ∈ Finset.Icc 2 N,
      TwoModeFollowingOn c (ρ i) (p (i - 1)) (p i) (v (i - 1)) (v i)
        c.entryBufferTime c.entryControlTime)
    (hmode : ∀ i ∈ Finset.Icc 2 N,
      (∀ t ∈ Icc c.entryBufferTime c.entryControlTime,
        0 < platoonGap c.vehLength (ρ i) c.standstillGap (p (i - 1)) (p i) (v i) t) ∨
      (∀ t ∈ Icc c.entryBufferTime c.entryControlTime,
        platoonGap c.vehLength (ρ i) c.standstillGap (p (i - 1)) (p i) (v i) t ≤ 0)) :
    ∀ i ∈ Finset.Icc 1 N, v i c.entryControlTime = c.vMax := by
  have htc_mem : c.entryControlTime ∈ Icc c.entryBufferTime c.entryControlTime :=
    ⟨c.entryBufferTime_lt_entryControlTime.le, le_rfl⟩
  intro i hi
  rw [Finset.mem_Icc] at hi
  obtain ⟨hi1, hiN⟩ := hi
  induction i, hi1 using Nat.le_induction with
  | base => exact hv1
  | succ k hk1 ih =>
    have hkN : k ≤ N := Nat.le_of_succ_le hiN
    have h_ih : v k c.entryControlTime = c.vMax := ih hkN
    have hk_mem : k + 1 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by omega, hiN⟩
    have htwo_k := htwo (k + 1) hk_mem
    rw [twoModeFollowingOn_def] at htwo_k
    have hsub_eq : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsub_eq] at htwo_k
    rcases hmode (k + 1) hk_mem with hfree | hcoupled
    · exact htwo_k.1 hfree c.entryControlTime htc_mem
    · rw [hsub_eq] at hcoupled
      exact (htwo_k.2 hcoupled c.entryControlTime htc_mem).trans h_ih

/-- Under steady-state traffic flow (`SteadyStateFlowOn`, Assumption 1) and the two-mode
car-following model (`TwoModeFollowingOn`, Remark 1) on `[t^b, t^c]`, if `v_1(t^c) = v_max`
then `v_i(t^c) = v_max` for every `i ∈ {1, ..., N}` (amended Lemma 1,
`LCSS_revision_FINAL.tex:267-275`). -/
theorem entrySpeed_eq_vMax_of_steadyState_twoMode (c : MixedTrafficCorridor) (N : ℕ)
    (ρ : ℕ → ℝ) (p v : ℕ → ℝ → ℝ)
    (hv1 : v 1 c.entryControlTime = c.vMax)
    (htwo : ∀ i ∈ Finset.Icc 2 N,
      TwoModeFollowingOn c (ρ i) (p (i - 1)) (p i) (v (i - 1)) (v i)
        c.entryBufferTime c.entryControlTime)
    (hss : ∀ i ∈ Finset.Icc 2 N,
      SteadyStateFlowOn c (ρ i) (p (i - 1)) (p i) (v (i - 1)) (v i)
        c.entryBufferTime c.entryControlTime) :
    ∀ i ∈ Finset.Icc 1 N, v i c.entryControlTime = c.vMax := by
  refine entrySpeed_eq_vMax_of_twoMode c N ρ p v hv1 htwo fun i hi ↦ ?_
  obtain ⟨⟨c_gap, hgap⟩, _⟩ := hss i hi
  rcases lt_or_ge 0 c_gap with hpos | hnonpos
  · exact Or.inl fun t ht ↦ (hgap t ht).symm ▸ hpos
  · exact Or.inr fun t ht ↦ (hgap t ht).symm ▸ hnonpos

/-! ### 2. Nonnegative vs. Negative CAV Control -/

/-- If `2 ≤ N`, `0 < ρ_2`, `v_1(t^c) = v_2(t^c) = v_max`, `δ_2(t^c) > 0`, `v_2(t) ≤ v_max` on
`[t^c, t^f]`, and CAV 1 applies nonnegative acceleration `u_1(t) ≥ 0` on `[t^c, t^f]`, then the
platoon gap `δ_2(t)` is nondecreasing on `[t^c, t^f]` and no platoon formation can occur
(Lemma 2, part (i), `LCSS_revision_FINAL.tex:285-297`). -/
theorem no_platoonFormation_of_nonneg_control (c : MixedTrafficCorridor) (N : ℕ)
    (ρ : ℕ → ℝ) (p v u : ℕ → ℝ → ℝ)
    (hN : 2 ≤ N)
    (hρ2 : 0 < ρ 2)
    (hdi1 : DoubleIntegratorOn (p 1) (v 1) (u 1) c.entryControlTime c.exitControlTime)
    (hdi2 : DoubleIntegratorOn (p 2) (v 2) (u 2) c.entryControlTime c.exitControlTime)
    (hv1 : v 1 c.entryControlTime = c.vMax)
    (hv2 : v 2 c.entryControlTime = c.vMax)
    (hgap0 :
      0 < platoonGap c.vehLength (ρ 2) c.standstillGap (p 1) (p 2) (v 2) c.entryControlTime)
    (hv2_le : ∀ t ∈ Icc c.entryControlTime c.exitControlTime, v 2 t ≤ c.vMax)
    (hu1_nonneg : ∀ t ∈ Icc c.entryControlTime c.exitControlTime, 0 ≤ u 1 t) :
    (∀ t ∈ Icc c.entryControlTime c.exitControlTime,
      platoonGap c.vehLength (ρ 2) c.standstillGap (p 1) (p 2) (v 2) c.entryControlTime ≤
        platoonGap c.vehLength (ρ 2) c.standstillGap (p 1) (p 2) (v 2) t) ∧
      ∀ t_p, ¬ PlatoonFormation c N ρ p v u t_p := by
  let t_c := c.entryControlTime
  let t_f := c.exitControlTime
  have ht_cf : t_c ≤ t_f := c.entryControlTime_lt_exitControlTime.le
  have hv1_mono : MonotoneOn (v 1) (Icc t_c t_f) :=
    DoubleIntegratorOn.vel_mono_of_nonneg hdi1 (F₀ := ∅) fun t ht ↦
      hu1_nonneg t (Ioo_subset_Icc_self ht.1)
  have hp_diff_mono : MonotoneOn (fun t ↦ p 1 t - p 2 t) (Icc t_c t_f) := by
    have hdi1' := hdi1
    have hdi2' := hdi2
    rw [doubleIntegratorOn_iff] at hdi1' hdi2'
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t_c t_f)
      (hdi1'.1.sub hdi2'.1) (f' := fun t ↦ v 1 t - v 2 t) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht_Ioo : t ∈ Ioo t_c t_f := (interior_Icc (α := ℝ)) ▸ ht
      exact ((hdi1'.2.1 t ht_Ioo).sub (hdi2'.2.1 t ht_Ioo)).hasDerivWithinAt
    · have ht_Icc : t ∈ Icc t_c t_f := Ioo_subset_Icc_self ((interior_Icc (α := ℝ)) ▸ ht)
      have hv1_ge : c.vMax ≤ v 1 t := by
        rw [← hv1]
        exact hv1_mono ⟨le_rfl, ht_cf⟩ ht_Icc ht_Icc.1
      have hv2_t : v 2 t ≤ c.vMax := hv2_le t ht_Icc
      linarith
  have hgap_ge : ∀ t ∈ Icc t_c t_f,
      platoonGap c.vehLength (ρ 2) c.standstillGap (p 1) (p 2) (v 2) t_c ≤
        platoonGap c.vehLength (ρ 2) c.standstillGap (p 1) (p 2) (v 2) t := by
    intro t ht
    rw [platoonGap_apply, platoonGap_apply]
    have hp_le : p 1 t_c - p 2 t_c ≤ p 1 t - p 2 t :=
      hp_diff_mono ⟨le_rfl, ht_cf⟩ ht ht.1
    have hv_diff : 0 ≤ v 2 t_c - v 2 t := by
      rw [hv2]
      linarith [hv2_le t ht]
    have hρ_mul : 0 ≤ ρ 2 * (v 2 t_c - v 2 t) := mul_nonneg hρ2.le hv_diff
    linarith
  refine ⟨hgap_ge, fun t_p hpf ↦ ?_⟩
  rw [platoonFormation_def] at hpf
  obtain ⟨htp_mem, _, _, _, _, _, h_coupled⟩ := hpf
  have h2_mem : 2 ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  obtain ⟨c_2, hc2_nonpos, hgap_eq⟩ := h_coupled 2 h2_mem
  have htp_Icc : t_p ∈ Icc t_c t_f := ⟨htp_mem.1.le, htp_mem.2⟩
  have hgap_tp := hgap_eq t_p le_rfl
  have hgap_pos := lt_of_lt_of_le hgap0 (hgap_ge t_p htp_Icc)
  linarith

/-- Explicit counterexample showing that applying `u_1(t) < 0` on `[t^c, t^a]` (`t^c < t^a < t^f`)
followed by re-acceleration on `(t^a, 3]` back to `v_max` and coasting (`u_1(t) = 0`) for `t > 3`
keeps `δ_2(t) > 0` globally for all `t ≥ t^c`, satisfies all dynamics, state/control bounds, and
two-mode car-following assumptions on `[t^c, t^f]` for every `t^f > t^a`, and prevents
`PlatoonFormation` for every control-zone length `L_c > p_1(t^a) - p_1(t^c)` at the physically
coupled exit time `t^f > t^a` with `p_1(t^f) - p_1(t^c) = L_c`
(Lemma 2, part (ii), `LCSS_revision_FINAL.tex:285-297`). -/
theorem lemma2_part2_counterexample :
    ∃ c₀ : MixedTrafficCorridor, ∃ t_a ρ₂ : ℝ, ∃ p₁ v₁ u₁ p₂ v₂ u₂ : ℝ → ℝ,
      0 < ρ₂ ∧ c₀.entryControlTime < t_a ∧ t_a < c₀.exitControlTime ∧
      v₁ c₀.entryControlTime = c₀.vMax ∧ v₂ c₀.entryControlTime = c₀.vMax ∧
      0 < platoonGap c₀.vehLength ρ₂ c₀.standstillGap p₁ p₂ v₂ c₀.entryControlTime ∧
      (∀ t ∈ Icc c₀.entryControlTime t_a, u₁ t < 0) ∧
      (∀ t ≥ c₀.entryControlTime,
        0 < platoonGap c₀.vehLength ρ₂ c₀.standstillGap p₁ p₂ v₂ t) ∧
      (∀ t_f : ℝ, t_a < t_f →
        DoubleIntegratorOn p₁ v₁ u₁ c₀.entryControlTime t_f ∧
        DoubleIntegratorOn p₂ v₂ u₂ c₀.entryControlTime t_f ∧
        StateControlBoundsOn c₀ v₁ u₁ c₀.entryControlTime t_f ∧
        StateControlBoundsOn c₀ v₂ u₂ c₀.entryControlTime t_f ∧
        TwoModeFollowingOn c₀ ρ₂ p₁ p₂ v₁ v₂ c₀.entryControlTime t_f ∧
        (∀ t ∈ Icc c₀.entryControlTime t_f,
          0 < platoonGap c₀.vehLength ρ₂ c₀.standstillGap p₁ p₂ v₂ t)) ∧
      ∀ L_c : ℝ, ∀ hLc : 0 < L_c, p₁ t_a - p₁ c₀.entryControlTime < L_c →
        ∃ t_f : ℝ, ∃ htf : c₀.entryControlTime < t_f,
          t_a < t_f ∧ p₁ t_f - p₁ c₀.entryControlTime = L_c ∧
          let c : MixedTrafficCorridor :=
            { c₀ with controlLength := L_c, controlLength_pos := hLc,
                      exitControlTime := t_f, entryControlTime_lt_exitControlTime := htf }
          c.controlLength = L_c ∧ c.exitControlTime = t_f ∧
          DoubleIntegratorOn p₁ v₁ u₁ c.entryControlTime c.exitControlTime ∧
          DoubleIntegratorOn p₂ v₂ u₂ c.entryControlTime c.exitControlTime ∧
          StateControlBoundsOn c v₁ u₁ c.entryControlTime c.exitControlTime ∧
          StateControlBoundsOn c v₂ u₂ c.entryControlTime c.exitControlTime ∧
          TwoModeFollowingOn c ρ₂ p₁ p₂ v₁ v₂ c.entryControlTime c.exitControlTime ∧
          (∀ t ∈ Icc c.entryControlTime c.exitControlTime,
            0 < platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ t) ∧
          (∀ t_p : ℝ, ¬ PlatoonFormation c 2 (fun _ ↦ ρ₂) (fun i ↦ if i = 1 then p₁ else p₂)
            (fun i ↦ if i = 1 then v₁ else v₂) (fun i ↦ if i = 1 then u₁ else u₂) t_p) := by
  let c₀ : MixedTrafficCorridor :=
    ⟨100, 100, 0, 1, 3, 20, 30, -2, 2, 4, 2, 1, 0, 1,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  let q := bangCoastPos 2 3 (129.5 : ℝ) 29 1
  let w := bangCoastVel 2 3 29 1
  let a₁ := bangCoastControl 3 1
  let p₁ : ℝ → ℝ := fun t ↦ if t ≤ 2 then 100 + 30 * (t - 1) - (1 / 2) * (t - 1) ^ 2 else q t
  let v₁ : ℝ → ℝ := fun t ↦ if t ≤ 2 then 31 - t else w t
  let u₁ : ℝ → ℝ := fun t ↦ if t ≤ 2 then -1 else a₁ t
  let p₂ : ℝ → ℝ := fun t ↦ 50 + 30 * (t - 1)
  let v₂ : ℝ → ℝ := fun _ ↦ 30
  let u₂ : ℝ → ℝ := fun _ ↦ 0
  have hp₁_deriv : ∀ t, HasDerivAt p₁ (v₁ t) t := by
    intro t
    let f₁ : ℝ → ℝ := fun x ↦ 100 + 30 * (x - 1) - (1 / 2) * (x - 1) ^ 2
    have hf₁ : ∀ x, HasDerivAt f₁ (31 - x) x := fun x ↦ by
      have hm := (((hasDerivAt_id x).sub_const 1).pow 2).const_mul (1 / 2 : ℝ)
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at hm
      convert (affine_hasDerivAt 100 30 1 x).sub hm using 1; ring
    rcases lt_trichotomy t 2 with hlt | rfl | hgt
    · rw [show v₁ t = 31 - t from ite_le_left _ _ hlt.le]
      exact (hf₁ t).congr_of_eventuallyEq <| by
        filter_upwards [Iio_mem_nhds hlt] with x hx; exact ite_le_left _ _ hx.le
    · have hleft : HasDerivWithinAt p₁ 29 (Iic 2) 2 := by
        convert (hf₁ 2).hasDerivWithinAt.congr (f₁ := p₁)
          (fun x (hx : x ∈ Iic 2) ↦ ite_le_left (f₁ x) (q x) hx)
          (by norm_num [p₁, f₁]) using 1; norm_num
      have hright : HasDerivWithinAt p₁ 29 (Ici 2) 2 := by
        convert (hasDerivAt_bangCoastPos 2 3 129.5 29 1 2).hasDerivWithinAt.congr (f₁ := p₁)
          (fun x (hx : x ∈ Ici 2) ↦ by
            rcases eq_or_lt_of_le hx with rfl | h
            · norm_num [p₁, q, bangCoastPos_apply_le]
            · exact ite_le_right (f₁ x) (q x) h)
          (by norm_num [p₁, q, bangCoastPos_apply_le]) using 1; norm_num [w, bangCoastVel_apply_le]
      rw [show v₁ 2 = 29 by norm_num [v₁]]
      simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hleft.union hright
    · rw [show v₁ t = w t from ite_le_right _ _ hgt]
      exact (hasDerivAt_bangCoastPos 2 3 129.5 29 1 t).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds hgt] with x hx; exact ite_le_right _ _ hx
  have hv₁_cont : Continuous v₁ := continuous_if_le continuous_id continuous_const
    (continuous_const.sub continuous_id).continuousOn
    (continuous_bangCoastVel 2 3 29 1).continuousOn
    fun x hx ↦ by rw [hx]; norm_num [w, bangCoastVel_apply_le]
  have hv₁_deriv : ∀ t ∉ ({2, 3} : Finset ℝ), HasDerivAt v₁ (u₁ t) t := by
    intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    rcases lt_or_gt_of_ne ht.1 with hlt | hgt
    · rw [show u₁ t = -1 from ite_le_left _ _ hlt.le]
      exact HasDerivAt.congr_of_eventuallyEq (by simpa using (hasDerivAt_id t).const_sub 31) <| by
        filter_upwards [Iio_mem_nhds hlt] with x hx; exact ite_le_left _ _ hx.le
    · rw [show u₁ t = a₁ t from ite_le_right _ _ hgt]
      exact (hasDerivAt_bangCoastVel_of_ne 2 3 29 1 ht.2).congr_of_eventuallyEq <| by
        filter_upwards [Ioi_mem_nhds hgt] with x hx; exact ite_le_right _ _ hx
  have hdi1_all : ∀ b : ℝ, DoubleIntegratorOn p₁ v₁ u₁ c₀.entryControlTime b := fun b ↦
    ⟨fun t _ ↦ (hp₁_deriv t).continuousAt.continuousWithinAt, fun t _ ↦ hp₁_deriv t,
     hv₁_cont.continuousOn, ⟨{2, 3}, fun t ht ↦ hv₁_deriv t ht.2⟩⟩
  have hdi2_all : ∀ b : ℝ, DoubleIntegratorOn p₂ v₂ u₂ c₀.entryControlTime b := fun _ ↦
    DoubleIntegratorOn.of_hasDerivAt
      (fun t _ ↦ by simpa [p₂] using ((hasDerivAt_id t).sub_const 1).const_mul 30 |>.const_add 50)
      (fun t _ ↦ hasDerivAt_const t 30)
  have hgap_pos_ge : ∀ t ≥ c₀.entryControlTime,
      0 < platoonGap c₀.vehLength 1 c₀.standstillGap p₁ p₂ v₂ t := by
    intro t ht; change (1 : ℝ) ≤ t at ht
    rw [platoonGap_apply]; dsimp [p₁, q, p₂, v₂, c₀]; split_ifs with hle2
    · nlinarith [mul_nonneg (by linarith : 0 ≤ t - 1) (by linarith : 0 ≤ 2 - t)]
    · rcases le_or_gt t 3 with h3 | h3
      · rw [bangCoastPos_apply_le h3]; nlinarith [sq_nonneg (t - 3)]
      · rw [bangCoastPos_apply_gt h3]; linarith
  have hsc1_all : ∀ b : ℝ, StateControlBoundsOn c₀ v₁ u₁ c₀.entryControlTime b := fun b ↦
    ⟨fun t ht ↦ by
      change t ∈ Icc (1 : ℝ) b at ht; dsimp [v₁, w, c₀]; split_ifs
      · constructor <;> linarith [ht.1]
      · rcases le_or_gt t 3 with h3 | h3
        · rw [bangCoastVel_apply_le h3]; constructor <;> linarith
        · rw [bangCoastVel_apply_gt h3]; norm_num,
     fun t _ ↦ by
      dsimp [u₁, a₁, c₀]; split_ifs; · norm_num
      rcases le_or_gt t 3 with h3 | h3
      · rw [bangCoastControl_apply_le h3]; norm_num
      · rw [bangCoastControl_apply_gt h3]; norm_num⟩
  have hsc2_all : ∀ b : ℝ, StateControlBoundsOn c₀ v₂ u₂ c₀.entryControlTime b := fun _ ↦
    ⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have htm_for : ∀ (c : MixedTrafficCorridor) (b : ℝ), c.entryControlTime = 1 → c.vMax = 30 →
      c.vehLength = 4 → c.standstillGap = 2 → 1 ≤ b →
      TwoModeFollowingOn c 1 p₁ p₂ v₁ v₂ c.entryControlTime b := fun c b htc hv hl hs hb ↦
    ⟨fun _ t _ ↦ by dsimp [v₂]; rw [hv], fun hn ↦ by
      have h1 := hn 1 ⟨htc ▸ le_rfl, htc.symm ▸ hb⟩; have h2 := hgap_pos_ge 1 le_rfl
      change 0 < platoonGap 4 1 2 p₁ p₂ v₂ 1 at h2; rw [hl, hs] at h1; linarith⟩
  refine ⟨c₀, 2, 1, p₁, v₁, u₁, p₂, v₂, u₂, by norm_num, by norm_num, by norm_num,
    by norm_num [v₁, c₀], by norm_num [v₂, c₀], hgap_pos_ge 1 le_rfl, fun t ht ↦ by
      change t ∈ Icc (1 : ℝ) 2 at ht; rw [show u₁ t = -1 from ite_le_left _ _ ht.2]; norm_num,
    hgap_pos_ge, fun t_f htf ↦ ⟨hdi1_all t_f, hdi2_all t_f, hsc1_all t_f, hsc2_all t_f,
      htm_for c₀ t_f rfl rfl rfl rfl (by linarith), fun t ht ↦ hgap_pos_ge t ht.1⟩,
    fun L_c hLc hLc_gt ↦ ?_⟩
  rw [show p₁ 2 - p₁ c₀.entryControlTime = 59 / 2 by norm_num [p₁, c₀]] at hLc_gt
  have h_tf : ∃ t_f : ℝ, 2 < t_f ∧ p₁ t_f - p₁ c₀.entryControlTime = L_c := by
    by_cases h59 : L_c ≤ 59
    · have h29 : (29 : ℝ) < Real.sqrt (782 + 2 * L_c) := Real.lt_sqrt_of_sq_lt (by linarith)
      have h30 := Real.sqrt_le_left (by norm_num) |>.mpr (by linarith : 782 + 2 * L_c ≤ 30 ^ 2)
      refine ⟨-27 + Real.sqrt (782 + 2 * L_c), by linarith, ?_⟩
      dsimp [p₁, q, c₀]; rw [ite_le_right _ _ (by linarith),
        ite_le_left _ _ (by norm_num : (1 : ℝ) ≤ 2), bangCoastPos_apply_le (by linarith)]
      nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 782 + 2 * L_c)]
    · refine ⟨3 + (L_c - 59) / 30, by linarith, ?_⟩
      dsimp [p₁, q, c₀]; rw [ite_le_right _ _ (by linarith),
        ite_le_left _ _ (by norm_num : (1 : ℝ) ≤ 2), bangCoastPos_apply_gt (by linarith)]; linarith
  obtain ⟨t_f, htf2, hlen⟩ := h_tf
  have htf1 : c₀.entryControlTime < t_f := by change (1 : ℝ) < t_f; linarith
  let c : MixedTrafficCorridor :=
    { c₀ with controlLength := L_c, controlLength_pos := hLc,
              exitControlTime := t_f, entryControlTime_lt_exitControlTime := htf1 }
  refine ⟨t_f, htf1, htf2, hlen, rfl, rfl, hdi1_all t_f, hdi2_all t_f, hsc1_all t_f, hsc2_all t_f,
    htm_for c t_f rfl rfl rfl rfl (by linarith), fun t ht ↦ hgap_pos_ge t ht.1, fun t_p hpf ↦ ?_⟩
  rw [platoonFormation_def] at hpf
  obtain ⟨hm, _, _, _, _, _, hc⟩ := hpf; obtain ⟨c_2, hc2, hg⟩ := hc 2 (by decide)
  have hgp := hg t_p le_rfl; have hp := hgap_pos_ge t_p hm.1.le
  change platoonGap 4 1 2 p₁ p₂ v₂ t_p = c_2 at hgp; linarith

/-- Under strictly negative CAV acceleration `u_1(t) ∈ [u_min, 0)` on `[t^c, t^a]` (`t^c < t^a`)
with `v_1(t^a) ≥ v_min` followed by zero-acceleration coasting at `v_1(t^a)` for `t > t^a` while
HDV 2 cruises at `v_max`, we have `v_1(t^a) < v_max` and a unique transition time `t^s > t^c`
where `δ_2(t^s) = 0` (with `δ_2(t) > 0` on `[t^c, t^s)`), and for sufficiently large `L_c` and
`t^f`, both transition and stabilization complete within `[t^c, t^f]` and `L_c`
(amended Lemma 2, part (ii), `LCSS_revision_FINAL.tex:285-297`). -/
theorem platoonTransition_of_neg_control (c : MixedTrafficCorridor)
    {ρ₂ t_a : ℝ} {p₁ v₁ u₁ p₂ v₂ : ℝ → ℝ}
    (hta : c.entryControlTime < t_a)
    (hdi1 : DoubleIntegratorOn p₁ v₁ u₁ c.entryControlTime t_a)
    (hv1_tc : v₁ c.entryControlTime = c.vMax)
    (hv2_tc : v₂ c.entryControlTime = c.vMax)
    (hδ_pos :
      0 < platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ c.entryControlTime)
    (hu1 : ∀ t ∈ Icc c.entryControlTime t_a, c.uMin ≤ u₁ t ∧ u₁ t < 0)
    (hv1_ta : c.vMin ≤ v₁ t_a) :
    let p₁_ext : ℝ → ℝ := fun t ↦ if t ≤ t_a then p₁ t else p₁ t_a + v₁ t_a * (t - t_a)
    let v₁_ext : ℝ → ℝ := fun t ↦ if t ≤ t_a then v₁ t else v₁ t_a
    let u₁_ext : ℝ → ℝ := fun t ↦ if t ≤ t_a then u₁ t else 0
    let p₂_ext : ℝ → ℝ := fun t ↦ p₂ c.entryControlTime + c.vMax * (t - c.entryControlTime)
    let v₂_ext : ℝ → ℝ := fun _ ↦ c.vMax
    v₁ t_a < c.vMax ∧
      ∃ t_s : ℝ,
        c.entryControlTime < t_s ∧
        platoonGap c.vehLength ρ₂ c.standstillGap p₁_ext p₂_ext v₂_ext t_s = 0 ∧
        (∀ t', c.entryControlTime < t' →
          platoonGap c.vehLength ρ₂ c.standstillGap p₁_ext p₂_ext v₂_ext t' = 0 → t' = t_s) ∧
        (∀ t ∈ Ico c.entryControlTime t_s,
          0 < platoonGap c.vehLength ρ₂ c.standstillGap p₁_ext p₂_ext v₂_ext t) ∧
        (∀ L_c t_f : ℝ,
          p₁_ext (t_s + c.stabilizationDuration) - p₁ c.entryControlTime ≤ L_c →
          t_s + c.stabilizationDuration ≤ t_f →
          t_s ∈ Ioc c.entryControlTime t_f ∧
            t_s + c.stabilizationDuration ∈ Ioc c.entryControlTime t_f ∧
            p₁_ext (t_s + c.stabilizationDuration) - p₁_ext c.entryControlTime ≤ L_c ∧
            DoubleIntegratorOn p₁_ext v₁_ext u₁_ext c.entryControlTime t_f ∧
            StateControlBoundsOn c v₁_ext u₁_ext c.entryControlTime t_f) := by
  classical
  let t_c := c.entryControlTime
  have hv1_anti : AntitoneOn v₁ (Icc t_c t_a) :=
    antitoneOn_vel_of_neg hdi1 fun t ht ↦ (hu1 t ht).2
  have hdi1_copy := hdi1
  rw [doubleIntegratorOn_iff] at hdi1_copy
  obtain ⟨hp1_cont, hp1_deriv, hv1_cont, F, hv1_deriv⟩ := hdi1_copy
  have hv1_strict_sub : ∀ t ∈ Ioo t_c t_a, v₁ t < c.vMax := by
    let S := F.filter (fun x ↦ t_c < x ∧ x < t_a)
    have hd1 : ∃ d₁, t_c < d₁ ∧ d₁ ≤ t_a ∧ ∀ x ∈ Ioo t_c d₁, x ∉ (F : Set ℝ) := by
      by_cases hS : S.Nonempty
      · refine ⟨S.min' hS, ?_, ?_, fun x hx hxF ↦ ?_⟩
        · exact (Finset.mem_filter.mp (S.min'_mem hS)).2.1
        · exact (Finset.mem_filter.mp (S.min'_mem hS)).2.2.le
        · have hxS : x ∈ S := Finset.mem_filter.mpr
            ⟨hxF, hx.1, hx.2.trans (Finset.mem_filter.mp (S.min'_mem hS)).2.2⟩
          exact (Finset.min'_le S x hxS).not_gt hx.2
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        refine ⟨t_a, hta, le_rfl, fun x hx hxF ↦ ?_⟩
        have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxF, hx.1, hx.2⟩
        rw [hS] at hxS
        simp at hxS
    obtain ⟨d₁, htc_d1, hd1_ta, hdisj⟩ := hd1
    have hv1_santi : StrictAntiOn v₁ (Icc t_c d₁) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc t_c d₁)
        (hv1_cont.mono (Icc_subset_Icc_right hd1_ta)) (f' := u₁) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · have ht' : t ∈ Ioo t_c d₁ := (interior_Icc (α := ℝ)) ▸ ht
        exact (hv1_deriv t ⟨⟨ht'.1, ht'.2.trans_le hd1_ta⟩, hdisj t ht'⟩).hasDerivWithinAt
      · have ht' : t ∈ Ioo t_c d₁ := (interior_Icc (α := ℝ)) ▸ ht
        exact (hu1 t ⟨ht'.1.le, ht'.2.le.trans hd1_ta⟩).2
    intro t ht
    rcases lt_or_ge t d₁ with htd1 | hd1t
    · rw [← hv1_tc]
      exact hv1_santi ⟨le_rfl, htc_d1.le⟩ ⟨ht.1.le, htd1.le⟩ ht.1
    · have h1 : v₁ t ≤ v₁ d₁ := hv1_anti ⟨htc_d1.le, hd1_ta⟩ ⟨ht.1.le, ht.2.le⟩ hd1t
      have h2 : v₁ d₁ < v₁ t_c := hv1_santi ⟨le_rfl, htc_d1.le⟩ ⟨htc_d1.le, le_rfl⟩ htc_d1
      linarith [hv1_tc]
  have hv1_ta_lt : v₁ t_a < c.vMax := by
    obtain ⟨m, hm⟩ := exists_between hta
    have h1 : v₁ t_a ≤ v₁ m := hv1_anti ⟨hm.1.le, hm.2.le⟩ ⟨hta.le, le_rfl⟩ hm.2.le
    have h2 : v₁ m < c.vMax := hv1_strict_sub m hm
    exact h1.trans_lt h2
  let p₁_ext : ℝ → ℝ := fun t ↦ if t ≤ t_a then p₁ t else p₁ t_a + v₁ t_a * (t - t_a)
  let v₁_ext : ℝ → ℝ := fun t ↦ if t ≤ t_a then v₁ t else v₁ t_a
  let u₁_ext : ℝ → ℝ := fun t ↦ if t ≤ t_a then u₁ t else 0
  let p₂_ext : ℝ → ℝ := fun t ↦ p₂ t_c + c.vMax * (t - t_c)
  let v₂_ext : ℝ → ℝ := fun _ ↦ c.vMax
  have hp1_ext_deriv : ∀ t ∈ Ioi t_c, HasDerivAt p₁_ext (v₁_ext t) t := by
    intro t ht
    let f₂ : ℝ → ℝ := fun x ↦ p₁ t_a + v₁ t_a * (x - t_a)
    have hf₂ : ∀ x, HasDerivAt f₂ (v₁ t_a) x := fun x ↦ by
      simpa [f₂] using ((hasDerivAt_id x).sub_const t_a).const_mul (v₁ t_a) |>.const_add (p₁ t_a)
    rcases lt_trichotomy t t_a with hlt | heq | hgt
    · have h_ev : p₁_ext =ᶠ[𝓝 t] p₁ := by
        filter_upwards [Iio_mem_nhds hlt] with x hx
        exact ite_le_left (p₁ x) (f₂ x) hx.le
      have hv_eq : v₁_ext t = v₁ t := ite_le_left (v₁ t) (v₁ t_a) hlt.le
      rw [hv_eq]
      exact (hp1_deriv t ⟨ht, hlt⟩).congr_of_eventuallyEq h_ev
    · rw [heq]
      have hleft : HasDerivWithinAt p₁_ext (v₁ t_a) (Iic t_a) t_a := by
        refine (hasDerivWithinAt_left_of_doubleIntegrator hta hdi1).congr
          (fun x hx ↦ ite_le_left (p₁ x) (f₂ x) hx) ?_
        exact ite_le_left (p₁ t_a) (f₂ t_a) le_rfl
      have hright : HasDerivWithinAt p₁_ext (v₁ t_a) (Ici t_a) t_a := by
        refine (hf₂ t_a).hasDerivWithinAt.congr (fun x hx ↦ ?_) ?_
        · rcases eq_or_lt_of_le hx with rfl | hlt
          · simp [p₁_ext, f₂]
          · exact ite_le_right (p₁ x) (f₂ x) hlt
        · simp [p₁_ext, f₂]
      have hv_eq : v₁_ext t_a = v₁ t_a := ite_le_left (v₁ t_a) (v₁ t_a) le_rfl
      rw [hv_eq]
      have hunion := hleft.union hright
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    · have h_ev : p₁_ext =ᶠ[𝓝 t] f₂ := by
        filter_upwards [Ioi_mem_nhds hgt] with x hx
        exact ite_le_right (p₁ x) (f₂ x) hx
      have hv_eq : v₁_ext t = v₁ t_a := ite_le_right (v₁ t) (v₁ t_a) hgt
      rw [hv_eq]
      exact (hf₂ t).congr_of_eventuallyEq h_ev
  have hp1_ext_cont : ∀ b ≥ t_a, ContinuousOn p₁_ext (Icc t_c b) := fun b htb ↦
    continuousOn_Icc_glue hta.le htb hp1_cont (continuousOn_affine (p₁ t_a) (v₁ t_a) t_a _)
      (by simp)
  have hv1_ext_cont : ∀ b ≥ t_a, ContinuousOn v₁_ext (Icc t_c b) := fun b htb ↦
    continuousOn_Icc_glue hta.le htb hv1_cont continuousOn_const rfl
  let δ : ℝ → ℝ := platoonGap c.vehLength ρ₂ c.standstillGap p₁_ext p₂_ext v₂_ext
  have hδ_cont_Icc : ∀ b ≥ t_a, ContinuousOn δ (Icc t_c b) := by
    intro b htb
    have h_eq : EqOn δ (fun y ↦ p₁_ext y - p₂_ext y - (ρ₂ * c.vMax + c.standstillGap) -
        c.vehLength) (Icc t_c b) := fun y _ ↦ platoonGap_apply _ _ _ _ _ _ y
    exact ContinuousOn.congr ((((hp1_ext_cont b htb).sub
      (continuousOn_affine (p₂ t_c) c.vMax t_c _)).sub continuousOn_const).sub
      continuousOn_const) h_eq
  have hδ_deriv : ∀ t ∈ Ioi t_c, HasDerivAt δ (v₁_ext t - c.vMax) t := by
    intro t ht
    have hp2_d : HasDerivAt p₂_ext c.vMax t := affine_hasDerivAt (p₂ t_c) c.vMax t_c t
    have h_sub : HasDerivAt (fun x ↦ p₁_ext x - p₂_ext x - (ρ₂ * c.vMax + c.standstillGap) -
        c.vehLength) (v₁_ext t - c.vMax) t := by
      simpa using ((hp1_ext_deriv t ht).sub hp2_d).sub_const
        (ρ₂ * c.vMax + c.standstillGap) |>.sub_const c.vehLength
    refine h_sub.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)
    change platoonGap c.vehLength ρ₂ c.standstillGap p₁_ext p₂_ext v₂_ext x = _
    rw [platoonGap_apply]
  have hδ_santi : StrictAntiOn δ (Ici t_c) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici t_c) ?_
      (f' := fun t ↦ v₁_ext t - c.vMax) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · intro x hx
      let b := max t_a (x + 1)
      have hx_mem : x ∈ Icc t_c b := ⟨hx, le_trans (by linarith) (le_max_right _ _)⟩
      have hmem : Icc t_c b ∈ 𝓝[Ici t_c] x :=
        Filter.mem_of_superset (inter_mem_nhdsWithin (Ici t_c) (Iio_mem_nhds
          (lt_of_lt_of_le (lt_add_one x) (le_max_right t_a (x + 1)))))
          (fun y hy ↦ ⟨hy.1, hy.2.le⟩)
      exact (hδ_cont_Icc b (le_max_left _ _) x hx_mem).mono_of_mem_nhdsWithin hmem
    · have ht' : t ∈ Ioi t_c := (interior_Ici (α := ℝ)) ▸ ht
      exact (hδ_deriv t ht').hasDerivWithinAt
    · have ht' : t ∈ Ioi t_c := (interior_Ici (α := ℝ)) ▸ ht
      dsimp [v₁_ext]
      split_ifs with hle
      · rcases eq_or_lt_of_le hle with rfl | hlt
        · linarith [hv1_ta_lt]
        · linarith [hv1_strict_sub t ⟨ht', hlt⟩]
      · linarith [hv1_ta_lt]
  have hδ_tc : 0 < δ t_c := by
    have heq : δ t_c = platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ t_c := by
      change platoonGap c.vehLength ρ₂ c.standstillGap p₁_ext p₂_ext v₂_ext t_c = _
      rw [platoonGap_apply, platoonGap_apply, hv2_tc]
      have h1 : p₁_ext t_c = p₁ t_c := ite_le_left (p₁ t_c) _ hta.le
      have h2 : p₂_ext t_c = p₂ t_c := by simp [p₂_ext]
      rw [h1, h2]
    rw [heq]
    exact hδ_pos
  have hrate_pos : 0 < c.vMax - v₁ t_a := sub_pos.mpr hv1_ta_lt
  let T : ℝ := t_a + (max (δ t_a) 0 + 1) / (c.vMax - v₁ t_a)
  have hT_gt : t_a < T := by
    have hnum_pos : 0 < max (δ t_a) 0 + 1 := by linarith [le_max_right (δ t_a) 0]
    have hdiv_pos : 0 < (max (δ t_a) 0 + 1) / (c.vMax - v₁ t_a) := div_pos hnum_pos hrate_pos
    linarith
  have htc_T : t_c ≤ T := hta.le.trans hT_gt.le
  have hδ_T_neg : δ T < 0 := by
    have hp1_T : p₁_ext T = p₁ t_a + v₁ t_a * (T - t_a) :=
      ite_le_right (p₁ T) (p₁ t_a + v₁ t_a * (T - t_a)) hT_gt
    have hp1_ta : p₁_ext t_a = p₁ t_a :=
      ite_le_left (p₁ t_a) (p₁ t_a + v₁ t_a * (t_a - t_a)) le_rfl
    have hδ_formula : δ T = δ t_a - (c.vMax - v₁ t_a) * (T - t_a) := by
      change platoonGap c.vehLength ρ₂ c.standstillGap p₁_ext p₂_ext v₂_ext T =
        platoonGap c.vehLength ρ₂ c.standstillGap p₁_ext p₂_ext v₂_ext t_a - _
      rw [platoonGap_apply, platoonGap_apply, hp1_T, hp1_ta]
      dsimp [p₂_ext, v₂_ext]
      ring
    have hmul : (c.vMax - v₁ t_a) * (T - t_a) = max (δ t_a) 0 + 1 := by
      have hsub : T - t_a = (max (δ t_a) 0 + 1) / (c.vMax - v₁ t_a) := by
        dsimp [T]
        ring
      rw [hsub]
      exact mul_div_cancel₀ _ hrate_pos.ne'
    have hle_max : δ t_a ≤ max (δ t_a) 0 := le_max_left _ _
    linarith
  obtain ⟨t_s, hts_mem, hts_zero⟩ :=
    intermediate_value_Icc' htc_T (hδ_cont_Icc T hT_gt.le) ⟨hδ_T_neg.le, hδ_tc.le⟩
  have htc_ts : t_c < t_s := by
    rcases eq_or_lt_of_le hts_mem.1 with h_eq | hlt
    · rw [← h_eq] at hts_zero
      linarith
    · exact hlt
  refine ⟨hv1_ta_lt, t_s, htc_ts, hts_zero, ?_, ?_, ?_⟩
  · intro t' ht' hδ_t'
    rcases lt_trichotomy t' t_s with hlt | rfl | hgt
    · have h := hδ_santi ht'.le htc_ts.le hlt
      linarith
    · rfl
    · have h := hδ_santi htc_ts.le ht'.le hgt
      linarith
  · intro t ht
    rw [← hts_zero]
    exact hδ_santi ht.1 htc_ts.le ht.2
  · intro L_c t_f hLc htf
    set t_p := t_s + c.stabilizationDuration
    have hts_tp : t_s ≤ t_p := le_add_of_nonneg_right c.stabilizationDuration_nonneg
    have htc_tp : t_c < t_p := htc_ts.trans_le hts_tp
    have hp1_ext_tc : p₁_ext t_c = p₁ t_c :=
      ite_le_left (p₁ t_c) (p₁ t_a + v₁ t_a * (t_c - t_a)) hta.le
    have hdist_le : p₁_ext t_p - p₁_ext t_c ≤ L_c := by
      rw [hp1_ext_tc]
      exact hLc
    refine ⟨⟨htc_ts, hts_tp.trans htf⟩, ⟨htc_tp, htf⟩, hdist_le, ?_, ?_⟩
    · rcases le_or_gt t_f t_a with hfa | haf
      · have hdi_sub := hdi1.mono (Icc_subset_Icc_right hfa)
        rw [doubleIntegratorOn_iff] at hdi_sub ⊢
        obtain ⟨hp_c, hp_d, hv_c, F₀, hv_d⟩ := hdi_sub
        refine ⟨hp_c.congr fun t ht ↦ ite_le_left (p₁ t) _ (ht.2.trans hfa),
          fun t ht ↦ ?_,
          hv_c.congr fun t ht ↦ ite_le_left (v₁ t) _ (ht.2.trans hfa),
          ⟨F₀, fun t ht ↦ ?_⟩⟩
        · have hle : t ≤ t_a := ht.2.le.trans hfa
          have h_ev : p₁_ext =ᶠ[𝓝 t] p₁ := by
            filter_upwards [Iio_mem_nhds (ht.2.trans_le hfa)] with x hx
            exact ite_le_left (p₁ x) _ hx.le
          rw [ite_le_left (v₁ t) (v₁ t_a) hle]
          exact (hp_d t ht).congr_of_eventuallyEq h_ev
        · have hle : t ≤ t_a := ht.1.2.le.trans hfa
          have h_ev : v₁_ext =ᶠ[𝓝 t] v₁ := by
            filter_upwards [Iio_mem_nhds (ht.1.2.trans_le hfa)] with x hx
            exact ite_le_left (v₁ x) (v₁ t_a) hx.le
          rw [ite_le_left (u₁ t) 0 hle]
          exact (hv_d t ht).congr_of_eventuallyEq h_ev
      · rw [doubleIntegratorOn_iff]
        refine ⟨hp1_ext_cont t_f haf.le, fun t ht ↦ hp1_ext_deriv t ht.1,
          hv1_ext_cont t_f haf.le, ⟨insert t_a F, fun t ht ↦ ?_⟩⟩
        simp only [Set.mem_sdiff, Set.mem_Ioo, Finset.coe_insert, Set.mem_insert_iff,
          Finset.mem_coe, not_or] at ht
        obtain ⟨⟨ht1, ht2⟩, ht_ne, htF⟩ := ht
        rcases lt_or_gt_of_ne ht_ne with hlt | hgt
        · have h_ev : v₁_ext =ᶠ[𝓝 t] v₁ := by
            filter_upwards [Iio_mem_nhds hlt] with x hx
            exact ite_le_left (v₁ x) (v₁ t_a) hx.le
          rw [ite_le_left (u₁ t) 0 hlt.le]
          exact (hv1_deriv t ⟨⟨ht1, hlt⟩, htF⟩).congr_of_eventuallyEq h_ev
        · have h_ev : v₁_ext =ᶠ[𝓝 t] fun _ ↦ v₁ t_a := by
            filter_upwards [Ioi_mem_nhds hgt] with x hx
            exact ite_le_right (v₁ x) (v₁ t_a) hx
          rw [ite_le_right (u₁ t) 0 hgt]
          exact (hasDerivAt_const t (v₁ t_a)).congr_of_eventuallyEq h_ev
    · rw [stateControlBoundsOn_def]
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · change c.vMin ≤ v₁_ext t ∧ v₁_ext t ≤ c.vMax
        dsimp [v₁_ext]
        split_ifs with hle
        · have ht_ca : t ∈ Icc t_c t_a := ⟨ht.1, hle⟩
          have hlo : v₁ t_a ≤ v₁ t := hv1_anti ht_ca ⟨hta.le, le_rfl⟩ hle
          have hhi : v₁ t ≤ v₁ t_c := hv1_anti ⟨le_rfl, hta.le⟩ ht_ca ht.1
          exact ⟨hv1_ta.trans hlo, hhi.trans hv1_tc.le⟩
        · exact ⟨hv1_ta, hv1_ta_lt.le⟩
      · change c.uMin ≤ u₁_ext t ∧ u₁_ext t ≤ c.uMax
        dsimp [u₁_ext]
        split_ifs with hle
        · exact ⟨(hu1 t ⟨ht.1, hle⟩).1, (hu1 t ⟨ht.1, hle⟩).2.le.trans c.uMax_pos.le⟩
        · exact ⟨c.uMin_neg.le, c.uMax_pos.le⟩

/-! ### 3. Unconstrained Two-Vehicle CAV Control Law -/

/-- Unconstrained CAV deceleration `u_p = -2 * δ_2(t^c) / (τ^t)^2` achieving `δ_2(t^s) = 0` at
`t^s = t^c + τ^t`. -/
noncomputable def twoVehTransitionInput (δ₂_tc τ_t : ℝ) : ℝ :=
  -2 * δ₂_tc / τ_t ^ 2

theorem twoVehTransitionInput_def (δ₂_tc τ_t : ℝ) :
    twoVehTransitionInput δ₂_tc τ_t = -2 * δ₂_tc / τ_t ^ 2 := by rfl

@[simp]
theorem twoVehTransitionInput_zero_left (τ_t : ℝ) :
    twoVehTransitionInput 0 τ_t = 0 := by
  simp [twoVehTransitionInput_def]

@[simp]
theorem twoVehTransitionInput_neg_left (δ₂_tc τ_t : ℝ) :
    twoVehTransitionInput (-δ₂_tc) τ_t = -twoVehTransitionInput δ₂_tc τ_t := by
  rw [twoVehTransitionInput_def, twoVehTransitionInput_def]
  ring

@[simp]
theorem twoVehTransitionInput_mul_sq {δ₂_tc τ_t : ℝ} (hτ : τ_t ≠ 0) :
    twoVehTransitionInput δ₂_tc τ_t * τ_t ^ 2 = -2 * δ₂_tc := by
  rw [twoVehTransitionInput_def]
  have hsq : τ_t ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  field_simp [hsq]

private lemma twoVehTransitionInput_eq_iff {δ₂_tc τ_t u_p : ℝ} (hτ : τ_t ≠ 0) :
    u_p = twoVehTransitionInput δ₂_tc τ_t ↔ 2 * δ₂_tc + u_p * τ_t ^ 2 = 0 := by
  rw [twoVehTransitionInput_def]
  have hsq : τ_t ^ 2 ≠ 0 := pow_ne_zero 2 hτ
  constructor
  · rintro rfl
    field_simp [hsq]
    ring
  · intro h
    field_simp [hsq]
    linarith

/-- Kinematic identity relating the platoon gap at `t_s` to the initial platoon gap at `t_c`
when CAV 1 applies constant acceleration `u_p` almost everywhere on `(t_c, t_s)` and HDV 2 cruises
at constant speed `v_2(t_c) = v_1(t_c)`. -/
theorem platoonGap_at_transition_twoVehicle (c : MixedTrafficCorridor)
    {ρ₂ t_c t_s u_p : ℝ} {F₁ : Finset ℝ} {p₁ v₁ u₁ p₂ v₂ u₂ : ℝ → ℝ}
    (htc : t_c < t_s)
    (hdi1 : DoubleIntegratorOn p₁ v₁ u₁ t_c t_s)
    (hu1 : ∀ t ∈ Ioo t_c t_s \ (F₁ : Set ℝ), u₁ t = u_p)
    (hdi2 : DoubleIntegratorOn p₂ v₂ u₂ t_c t_s)
    (hv2 : ∀ t ∈ Icc t_c t_s, v₂ t = v₂ t_c)
    (hv12 : v₁ t_c = v₂ t_c) :
    2 * platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ t_s =
      2 * platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ t_c + u_p * (t_s - t_c) ^ 2 := by
  have hp1_ts : p₁ t_s = p₁ t_c + v₁ t_c * (t_s - t_c) + (1 / 2) * u_p * (t_s - t_c) ^ 2 :=
    DoubleIntegratorOn.pos_eq_of_const_acc hdi1 hu1 ⟨htc.le, le_rfl⟩
  have hp2_ts : p₂ t_s = p₂ t_c + v₂ t_c * (t_s - t_c) := by
    rw [doubleIntegratorOn_iff] at hdi2
    obtain ⟨hp2_cont, hp2_deriv, _, _⟩ := hdi2
    let q : ℝ → ℝ := fun t ↦ p₂ t - v₂ t_c * (t - t_c)
    have hq_cont : ContinuousOn q (Icc t_c t_s) :=
      hp2_cont.sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hq_deriv : ∀ t ∈ Ioo t_c t_s, HasDerivAt q 0 t := by
      intro t ht
      have hlin : HasDerivAt (fun x : ℝ ↦ v₂ t_c * (x - t_c)) (v₂ t_c) t := by
        simpa using ((hasDerivAt_id t).sub_const t_c).const_mul (v₂ t_c)
      have hvt : v₂ t = v₂ t_c := hv2 t (Ioo_subset_Icc_self ht)
      convert (hp2_deriv t ht).sub hlin using 1
      linarith
    have hq_eq := eq_of_hasDerivAt_zero_on_Icc htc.le hq_cont hq_deriv
    dsimp [q] at hq_eq
    linarith
  have hv2_ts : v₂ t_s = v₂ t_c := hv2 t_s ⟨htc.le, le_rfl⟩
  rw [platoonGap_apply, platoonGap_apply, hp1_ts, hp2_ts, hv2_ts, hv12]
  ring

/-- Existence and uniqueness of the unconstrained CAV deceleration `u_p = -2 * δ_2(t^c) / (τ^t)^2`
and verification that the induced bang-coast trajectory satisfies double-integrator dynamics and
closes the platoon gap to `0` at `t_s` while keeping `δ_2(t) > 0` on `[t_c, t_s)`
(Theorem 1, Eq. (11), `LCSS_revision_FINAL.tex:327-339`). -/
theorem existsUnique_transitionInput_twoVehicle (c : MixedTrafficCorridor)
    {ρ₂ t_c t_s t_f p₁_tc δ₂_tc v₁_tc v₂_tc : ℝ}
    (htc : t_c < t_s)
    (hδ : 0 < δ₂_tc)
    (hv1 : v₁_tc = c.vMax)
    (hv2 : v₂_tc = c.vMax) :
    let τ_t := t_s - t_c
    let p₂_tc := p₁_tc - δ₂_tc - (ρ₂ * v₂_tc + c.standstillGap) - c.vehLength
    (∃! u_p : ℝ, 2 * δ₂_tc + u_p * τ_t ^ 2 = 0) ∧
      twoVehTransitionInput δ₂_tc τ_t < 0 ∧
      (let u_p := twoVehTransitionInput δ₂_tc τ_t
       let p₁ := bangCoastPos t_c t_s p₁_tc v₁_tc u_p
       let v₁ := bangCoastVel t_c t_s v₁_tc u_p
       let u₁ := bangCoastControl t_s u_p
       let p₂ := fun t ↦ p₂_tc + v₂_tc * (t - t_c)
       let v₂ := fun _ : ℝ ↦ v₂_tc
       let u₂ := fun _ : ℝ ↦ (0 : ℝ)
       DoubleIntegratorOn p₁ v₁ u₁ t_c t_f ∧
         DoubleIntegratorOn p₂ v₂ u₂ t_c t_f ∧
         (∀ t ∈ Ico t_c t_s, 0 < platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ t) ∧
         platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ t_s = 0) := by
  intro τ_t p₂_tc
  have hτ_pos : 0 < τ_t := sub_pos.mpr htc
  have hτ_ne : τ_t ≠ 0 := hτ_pos.ne'
  have hup_neg : twoVehTransitionInput δ₂_tc τ_t < 0 := by
    rw [twoVehTransitionInput_def]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hτ_pos)
  refine ⟨⟨twoVehTransitionInput δ₂_tc τ_t, (twoVehTransitionInput_eq_iff hτ_ne).mp rfl,
    fun u hu ↦ (twoVehTransitionInput_eq_iff hτ_ne).mpr hu⟩, hup_neg, ?_⟩
  intro u_p p₁ v₁ u₁ p₂ v₂ u₂
  have hdi1 : DoubleIntegratorOn p₁ v₁ u₁ t_c t_f :=
    doubleIntegratorOn_bangCoast t_c t_s p₁_tc v₁_tc u_p t_c t_f
  have hdi2 : DoubleIntegratorOn p₂ v₂ u₂ t_c t_f := by
    refine DoubleIntegratorOn.of_hasDerivAt (fun t _ ↦ ?_) (fun t _ ↦ hasDerivAt_const t v₂_tc)
    simpa [p₂] using ((hasDerivAt_id t).sub_const t_c).const_mul v₂_tc |>.const_add p₂_tc
  have hgap_formula : ∀ t ≤ t_s,
      platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ t =
        δ₂_tc * (1 - ((t - t_c) / τ_t) ^ 2) := by
    intro t ht
    rw [platoonGap_apply]
    dsimp [p₁, p₂, v₂, p₂_tc]
    rw [bangCoastPos_apply_le ht]
    have hv12 : v₁_tc = v₂_tc := hv1.trans hv2.symm
    have hup_eq : u_p = -2 * δ₂_tc / τ_t ^ 2 := twoVehTransitionInput_def δ₂_tc τ_t
    rw [hv12, hup_eq]
    field_simp [hτ_ne]
    ring
  refine ⟨hdi1, hdi2, fun t ht ↦ ?_, ?_⟩
  · rw [hgap_formula t ht.2.le]
    have hratio_nonneg : 0 ≤ (t - t_c) / τ_t := div_nonneg (sub_nonneg.mpr ht.1) hτ_pos.le
    have hratio_lt : (t - t_c) / τ_t < 1 := (div_lt_one hτ_pos).mpr (sub_lt_sub_right ht.2 t_c)
    have hsq_lt : ((t - t_c) / τ_t) ^ 2 < 1 := by
      nlinarith
    exact mul_pos hδ (sub_pos.mpr hsq_lt)
  · rw [hgap_formula t_s le_rfl]
    have hratio_one : (t_s - t_c) / τ_t = 1 := div_self hτ_ne
    rw [hratio_one]
    norm_num

/-! ### 4. State, Control, and Control-Zone Feasibility Bounds -/

/-- Lower bound on the two-vehicle platoon transition duration `τ^t` imposed by CAV
deceleration and minimum speed constraints. -/
noncomputable def twoVehLowerBound (c : MixedTrafficCorridor) (δ₂_tc v₁_tc : ℝ) : ℝ :=
  max (Real.sqrt (-2 * δ₂_tc / c.uMin)) (2 * δ₂_tc / (v₁_tc - c.vMin))

theorem twoVehLowerBound_def (c : MixedTrafficCorridor) (δ₂_tc v₁_tc : ℝ) :
    twoVehLowerBound c δ₂_tc v₁_tc =
      max (Real.sqrt (-2 * δ₂_tc / c.uMin)) (2 * δ₂_tc / (v₁_tc - c.vMin)) := by rfl

/-- Auxiliary coefficient `φ_1` in the quadratic control-zone length bound for two vehicles. -/
noncomputable def twoVehPhi1 (c : MixedTrafficCorridor) (δ₂_tc v₁_tc : ℝ) : ℝ :=
  (c.controlLength + δ₂_tc - v₁_tc * c.stabilizationDuration) / v₁_tc

theorem twoVehPhi1_def (c : MixedTrafficCorridor) (δ₂_tc v₁_tc : ℝ) :
    twoVehPhi1 c δ₂_tc v₁_tc =
      (c.controlLength + δ₂_tc - v₁_tc * c.stabilizationDuration) / v₁_tc := by rfl

/-- Auxiliary coefficient `φ_2` in the quadratic control-zone length bound for two vehicles. -/
noncomputable def twoVehPhi2 (c : MixedTrafficCorridor) (δ₂_tc v₁_tc : ℝ) : ℝ :=
  2 * δ₂_tc * c.stabilizationDuration / v₁_tc

theorem twoVehPhi2_def (c : MixedTrafficCorridor) (δ₂_tc v₁_tc : ℝ) :
    twoVehPhi2 c δ₂_tc v₁_tc =
      2 * δ₂_tc * c.stabilizationDuration / v₁_tc := by rfl

/-- Upper bound on the two-vehicle platoon transition duration `τ^t` imposed by the control-zone
length `L_c`. -/
noncomputable def twoVehUpperBound (c : MixedTrafficCorridor) (δ₂_tc v₁_tc : ℝ) : ℝ :=
  (twoVehPhi1 c δ₂_tc v₁_tc +
    Real.sqrt (twoVehPhi1 c δ₂_tc v₁_tc ^ 2 + 4 * twoVehPhi2 c δ₂_tc v₁_tc)) / 2

theorem twoVehUpperBound_def (c : MixedTrafficCorridor) (δ₂_tc v₁_tc : ℝ) :
    twoVehUpperBound c δ₂_tc v₁_tc =
      (twoVehPhi1 c δ₂_tc v₁_tc +
        Real.sqrt (twoVehPhi1 c δ₂_tc v₁_tc ^ 2 + 4 * twoVehPhi2 c δ₂_tc v₁_tc)) / 2 :=
  by rfl

/-- Exact equivalence between the CAV control/speed bounds at `t^s = t^c + τ^t` and the lower
bound `twoVehLowerBound c δ₂_tc v₁_tc ≤ τ_t` for `τ_t > 0`
(Lemma 3, Eq. (12), `LCSS_revision_FINAL.tex:348-367`). -/
theorem feasible_control_and_speed_iff_twoVehicle (c : MixedTrafficCorridor)
    {δ₂_tc v₁_tc τ_t : ℝ}
    (hδ : 0 < δ₂_tc)
    (hv1_min : c.vMin < v₁_tc)
    (hv1_max : v₁_tc ≤ c.vMax)
    (hτ : 0 < τ_t) :
    let u_p := twoVehTransitionInput δ₂_tc τ_t
    (c.uMin ≤ u_p ∧ u_p ≤ c.uMax) ∧
      (c.vMin ≤ v₁_tc + u_p * τ_t ∧ v₁_tc + u_p * τ_t ≤ c.vMax) ↔
      twoVehLowerBound c δ₂_tc v₁_tc ≤ τ_t := by
  intro u_p
  have hτ_ne : τ_t ≠ 0 := hτ.ne'
  have hτ_sq : 0 < τ_t ^ 2 := sq_pos_of_pos hτ
  have hup_eq : u_p = -2 * δ₂_tc / τ_t ^ 2 := twoVehTransitionInput_def δ₂_tc τ_t
  have hup_neg : u_p < 0 := by
    rw [hup_eq]
    exact div_neg_of_neg_of_pos (by linarith) hτ_sq
  have hup_le_max : u_p ≤ c.uMax := (hup_neg.trans c.uMax_pos).le
  have hv_le_max : v₁_tc + u_p * τ_t ≤ c.vMax := by
    have hmul_neg : u_p * τ_t < 0 := mul_neg_of_neg_of_pos hup_neg hτ
    linarith
  have hu_iff : c.uMin ≤ u_p ↔ Real.sqrt (-2 * δ₂_tc / c.uMin) ≤ τ_t := by
    rw [Real.sqrt_le_iff]
    refine ⟨fun hu ↦ ⟨hτ.le, ?_⟩, fun ⟨_, hsq⟩ ↦ ?_⟩
    · rw [hup_eq] at hu
      have h1 : c.uMin * τ_t ^ 2 ≤ -2 * δ₂_tc := (le_div_iff₀ hτ_sq).mp hu
      have hneg_uMin : 0 < -c.uMin := neg_pos.mpr c.uMin_neg
      have hdiv : -2 * δ₂_tc / c.uMin = 2 * δ₂_tc / (-c.uMin) := by ring
      rw [hdiv, div_le_iff₀ hneg_uMin]
      linarith
    · have hneg_uMin : 0 < -c.uMin := neg_pos.mpr c.uMin_neg
      have hdiv : -2 * δ₂_tc / c.uMin = 2 * δ₂_tc / (-c.uMin) := by ring
      rw [hdiv, div_le_iff₀ hneg_uMin] at hsq
      rw [hup_eq, le_div_iff₀ hτ_sq]
      linarith
  have hv_iff : c.vMin ≤ v₁_tc + u_p * τ_t ↔ 2 * δ₂_tc / (v₁_tc - c.vMin) ≤ τ_t := by
    have hdiff_pos : 0 < v₁_tc - c.vMin := sub_pos.mpr hv1_min
    have hmul_eq : u_p * τ_t = -(2 * δ₂_tc / τ_t) := by
      rw [hup_eq]
      field_simp [hτ_ne]
    rw [hmul_eq, div_le_iff₀ hdiff_pos]
    constructor
    · intro hv
      have h1 : 2 * δ₂_tc / τ_t ≤ v₁_tc - c.vMin := by linarith
      have h2 : 2 * δ₂_tc ≤ (v₁_tc - c.vMin) * τ_t := (div_le_iff₀ hτ).mp h1
      linarith
    · intro hle
      have h1 : 2 * δ₂_tc / τ_t ≤ v₁_tc - c.vMin := (div_le_iff₀ hτ).mpr (by linarith)
      linarith
  rw [twoVehLowerBound_def, max_le_iff, ← hu_iff, ← hv_iff]
  exact ⟨fun ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hup_le_max⟩, ⟨h2, hv_le_max⟩⟩⟩

private lemma twoVeh_disc_pos (c : MixedTrafficCorridor) {δ₂_tc v₁_tc : ℝ}
    (hδ : 0 < δ₂_tc) (hv1 : 0 < v₁_tc) :
    0 < twoVehPhi1 c δ₂_tc v₁_tc ^ 2 + 4 * twoVehPhi2 c δ₂_tc v₁_tc := by
  rw [twoVehPhi1_def, twoVehPhi2_def]
  have h1 :
      ((c.controlLength + δ₂_tc - v₁_tc * c.stabilizationDuration) / v₁_tc) ^ 2 +
        4 * (2 * δ₂_tc * c.stabilizationDuration / v₁_tc) =
      ((c.controlLength + δ₂_tc - v₁_tc * c.stabilizationDuration) ^ 2 +
        8 * δ₂_tc * c.stabilizationDuration * v₁_tc) / v₁_tc ^ 2 := by
    field_simp [hv1.ne']
    ring
  rw [h1]
  refine div_pos ?_ (sq_pos_of_pos hv1)
  rcases eq_or_lt_of_le c.stabilizationDuration_nonneg with hτs | hτs
  · rw [← hτs]
    have hpos : 0 < c.controlLength + δ₂_tc := add_pos c.controlLength_pos hδ
    nlinarith
  · have hsq : 0 ≤ (c.controlLength + δ₂_tc - v₁_tc * c.stabilizationDuration) ^ 2 := sq_nonneg _
    have hprod : 0 < 8 * δ₂_tc * c.stabilizationDuration * v₁_tc := by positivity
    linarith

/-- Exact equivalence between the two-vehicle control-zone travel distance constraint
`p_1(t^p) - p_1(t^c) ≤ L_c` and the upper bound `τ_t ≤ twoVehUpperBound c δ₂_tc v₁_tc` for
`τ_t > 0` (Lemma 4, Eq. (13), `LCSS_revision_FINAL.tex:373-387`). -/
theorem feasible_controlZone_length_iff_twoVehicle (c : MixedTrafficCorridor)
    {δ₂_tc v₁_tc τ_t : ℝ}
    (hδ : 0 < δ₂_tc)
    (hv1 : 0 < v₁_tc)
    (hτ : 0 < τ_t) :
    let u_p := twoVehTransitionInput δ₂_tc τ_t
    v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 + (v₁_tc + u_p * τ_t) * c.stabilizationDuration ≤
      c.controlLength ↔ τ_t ≤ twoVehUpperBound c δ₂_tc v₁_tc := by
  intro u_p
  set φ₁ := twoVehPhi1 c δ₂_tc v₁_tc
  set φ₂ := twoVehPhi2 c δ₂_tc v₁_tc
  set D := φ₁ ^ 2 + 4 * φ₂
  have hD_pos : 0 < D := twoVeh_disc_pos c hδ hv1
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hφ₂_nonneg : 0 ≤ φ₂ := by
    dsimp [φ₂]
    rw [twoVehPhi2_def]
    exact div_nonneg (mul_nonneg (by linarith) c.stabilizationDuration_nonneg) hv1.le
  have h_quad_equiv :
      v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 + (v₁_tc + u_p * τ_t) * c.stabilizationDuration ≤
        c.controlLength ↔ τ_t ^ 2 - φ₁ * τ_t - φ₂ ≤ 0 := by
    have h_vτ : 0 < v₁_tc * τ_t := mul_pos hv1 hτ
    have h_id :
        v₁_tc * τ_t * (τ_t ^ 2 - φ₁ * τ_t - φ₂) =
          (v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 +
            (v₁_tc + u_p * τ_t) * c.stabilizationDuration - c.controlLength) * τ_t ^ 2 := by
      dsimp [φ₁, φ₂, u_p]
      rw [twoVehPhi1_def, twoVehPhi2_def, twoVehTransitionInput_def]
      field_simp [hv1.ne', hτ.ne']
      ring
    constructor
    · intro hle
      by_contra! hpos
      have h1 : 0 < v₁_tc * τ_t * (τ_t ^ 2 - φ₁ * τ_t - φ₂) := mul_pos h_vτ hpos
      rw [h_id] at h1
      have h2 :
          (v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 +
            (v₁_tc + u_p * τ_t) * c.stabilizationDuration - c.controlLength) * τ_t ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sq_nonneg τ_t)
      linarith
    · intro hquad
      by_contra! hgt
      have h1 :
          0 < (v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 +
            (v₁_tc + u_p * τ_t) * c.stabilizationDuration - c.controlLength) * τ_t ^ 2 :=
        mul_pos (sub_pos.mpr hgt) (sq_pos_of_pos hτ)
      rw [← h_id] at h1
      have h2 : v₁_tc * τ_t * (τ_t ^ 2 - φ₁ * τ_t - φ₂) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h_vτ.le hquad
      linarith
  have h_factor :
      τ_t ^ 2 - φ₁ * τ_t - φ₂ =
        (τ_t - (φ₁ - Real.sqrt D) / 2) * (τ_t - (φ₁ + Real.sqrt D) / 2) := by
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    calc
      τ_t ^ 2 - φ₁ * τ_t - φ₂
        = τ_t ^ 2 - φ₁ * τ_t + (φ₁ ^ 2 - (φ₁ ^ 2 + 4 * φ₂)) / 4 := by ring
      _ = τ_t ^ 2 - φ₁ * τ_t + (φ₁ ^ 2 - D) / 4 := rfl
      _ = τ_t ^ 2 - φ₁ * τ_t + (φ₁ ^ 2 - Real.sqrt D ^ 2) / 4 := by rw [hsq]
      _ = (τ_t - (φ₁ - Real.sqrt D) / 2) * (τ_t - (φ₁ + Real.sqrt D) / 2) := by ring
  have h_rminus_nonpos : (φ₁ - Real.sqrt D) / 2 ≤ 0 := by
    have hle : φ₁ ≤ Real.sqrt D := by
      rcases le_or_gt φ₁ 0 with hφ1 | hφ1
      · exact hφ1.trans hsqrt_pos.le
      · rw [← Real.sqrt_sq hφ1.le]
        exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have h_other_pos : 0 < τ_t - (φ₁ - Real.sqrt D) / 2 := by linarith
  rw [h_quad_equiv, h_factor, twoVehUpperBound_def]
  change (τ_t - (φ₁ - Real.sqrt D) / 2) * (τ_t - (φ₁ + Real.sqrt D) / 2) ≤ 0 ↔
    τ_t ≤ (φ₁ + Real.sqrt D) / 2
  constructor
  · intro hmul
    by_contra! hgt
    have hpos : 0 < (τ_t - (φ₁ - Real.sqrt D) / 2) * (τ_t - (φ₁ + Real.sqrt D) / 2) :=
      mul_pos h_other_pos (sub_pos.mpr hgt)
    linarith
  · intro hle
    exact mul_nonpos_of_nonneg_of_nonpos h_other_pos.le (sub_nonpos.mpr hle)

/-- Full equivalence between the two-vehicle transition-duration feasibility interval
`twoVehLowerBound c δ₂_tc v₁_tc ≤ τ_t ≤ twoVehUpperBound c δ₂_tc v₁_tc` and admissibility of the
bang-coast CAV trajectory (`StateControlBoundsOn` on `[t^c, t^p]`, control-zone distance `≤ L_c`,
and transition gap `δ_2(t^s) = 0`; Theorem 2, Eq. (15), `LCSS_revision_FINAL.tex:390-401`). -/
theorem feasible_transitionDuration_iff_twoVehicle (c : MixedTrafficCorridor)
    {ρ₂ p₁_tc δ₂_tc v₁_tc v₂_tc τ_t : ℝ}
    (hδ : 0 < δ₂_tc)
    (hv1 : v₁_tc = c.vMax)
    (hv2 : v₂_tc = c.vMax)
    (hτ : 0 < τ_t) :
    twoVehLowerBound c δ₂_tc v₁_tc ≤ τ_t ∧ τ_t ≤ twoVehUpperBound c δ₂_tc v₁_tc ↔
      let u_p := twoVehTransitionInput δ₂_tc τ_t
      let t_c := c.entryControlTime
      let t_s := t_c + τ_t
      let t_p := t_c + τ_t + c.stabilizationDuration
      let p₂_tc := p₁_tc - δ₂_tc - (ρ₂ * v₂_tc + c.standstillGap) - c.vehLength
      let p₁ := bangCoastPos t_c t_s p₁_tc v₁_tc u_p
      let v₁ := bangCoastVel t_c t_s v₁_tc u_p
      let u₁ := bangCoastControl t_s u_p
      let p₂ := fun t ↦ p₂_tc + v₂_tc * (t - t_c)
      let v₂ := fun _ : ℝ ↦ v₂_tc
      StateControlBoundsOn c v₁ u₁ t_c t_p ∧
        p₁ t_p - p₁ t_c ≤ c.controlLength ∧
        platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ t_s = 0 := by
  dsimp only
  set u_p := twoVehTransitionInput δ₂_tc τ_t
  set t_c := c.entryControlTime
  set t_s := t_c + τ_t
  set t_p := t_c + τ_t + c.stabilizationDuration
  set p₂_tc := p₁_tc - δ₂_tc - (ρ₂ * v₂_tc + c.standstillGap) - c.vehLength
  set p₁ := bangCoastPos t_c t_s p₁_tc v₁_tc u_p
  set v₁ := bangCoastVel t_c t_s v₁_tc u_p
  set u₁ := bangCoastControl t_s u_p
  set p₂ : ℝ → ℝ := fun t ↦ p₂_tc + v₂_tc * (t - t_c)
  set v₂ : ℝ → ℝ := fun _ ↦ v₂_tc
  have hv1_min : c.vMin < v₁_tc := hv1 ▸ c.vMin_lt_vMax
  have hv1_max : v₁_tc ≤ c.vMax := hv1 ▸ le_rfl
  have hv1_pos : 0 < v₁_tc := hv1 ▸ c.vMax_pos
  have h_lem3 := feasible_control_and_speed_iff_twoVehicle c hδ hv1_min hv1_max hτ
  have h_lem4 := feasible_controlZone_length_iff_twoVehicle c hδ hv1_pos hτ
  dsimp only at h_lem3 h_lem4
  have htc_ts : t_c ≤ t_s := le_add_of_nonneg_right hτ.le
  have hts_tp : t_s ≤ t_p := le_add_of_nonneg_right c.stabilizationDuration_nonneg
  have hup_neg : u_p < 0 := by
    dsimp [u_p]
    rw [twoVehTransitionInput_def]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hτ)
  have h_bounds_iff :
      (c.uMin ≤ u_p ∧ u_p ≤ c.uMax) ∧
        (c.vMin ≤ v₁_tc + u_p * τ_t ∧ v₁_tc + u_p * τ_t ≤ c.vMax) ↔
      StateControlBoundsOn c v₁ u₁ t_c t_p := by
    rw [stateControlBoundsOn_def]
    constructor
    · rintro ⟨⟨hu_min, hu_max⟩, ⟨hv_min, hv_max⟩⟩
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · dsimp [v₁]
        rcases le_or_gt t t_s with hle | hgt
        · rw [bangCoastVel_apply_le hle]
          have ht_sub_nonneg : 0 ≤ t - t_c := sub_nonneg.mpr ht.1
          have ht_sub_le : t - t_c ≤ τ_t := by
            dsimp [t_s] at hle
            linarith
          have hmul_ge : u_p * τ_t ≤ u_p * (t - t_c) :=
            mul_le_mul_of_nonpos_left ht_sub_le hup_neg.le
          have hmul_le : u_p * (t - t_c) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hup_neg.le ht_sub_nonneg
          exact ⟨by linarith, by linarith⟩
        · rw [bangCoastVel_apply_gt hgt]
          have hts_eq : t_s - t_c = τ_t := by
            dsimp [t_s]
            ring
          rw [hts_eq]
          exact ⟨hv_min, hv_max⟩
      · dsimp [u₁]
        rcases le_or_gt t t_s with hle | hgt
        · rw [bangCoastControl_apply_le hle]
          exact ⟨hu_min, hu_max⟩
        · rw [bangCoastControl_apply_gt hgt]
          exact ⟨c.uMin_neg.le, c.uMax_pos.le⟩
    · intro ⟨hv_b, hu_b⟩
      have htc_mem : t_c ∈ Icc t_c t_p := ⟨le_rfl, htc_ts.trans hts_tp⟩
      have hts_mem : t_s ∈ Icc t_c t_p := ⟨htc_ts, hts_tp⟩
      have hu_tc := hu_b t_c htc_mem
      have hv_ts := hv_b t_s hts_mem
      have hu1_tc : u₁ t_c = u_p := bangCoastControl_apply_le htc_ts
      have hv1_ts : v₁ t_s = v₁_tc + u_p * τ_t := by
        dsimp [v₁]
        rw [bangCoastVel_apply_le le_rfl]
        have hts_eq : t_s - t_c = τ_t := by
          dsimp [t_s]
          ring
        rw [hts_eq]
      rw [hu1_tc] at hu_tc
      rw [hv1_ts] at hv_ts
      exact ⟨hu_tc, hv_ts⟩
  have h_dist_eq :
      p₁ t_p - p₁ t_c =
        v₁_tc * τ_t + (1 / 2) * u_p * τ_t ^ 2 + (v₁_tc + u_p * τ_t) * c.stabilizationDuration := by
    dsimp [p₁]
    rw [bangCoastPos_apply_ge hts_tp, bangCoastPos_apply_le htc_ts]
    have h1 : t_s - t_c = τ_t := by
      dsimp [t_s]
      ring
    have h2 : t_p - t_s = c.stabilizationDuration := by
      dsimp [t_p, t_s]
      ring
    have h3 : t_c - t_c = 0 := sub_self t_c
    rw [h1, h2, h3]
    ring
  have h_gap_zero : platoonGap c.vehLength ρ₂ c.standstillGap p₁ p₂ v₂ t_s = 0 := by
    rw [platoonGap_apply]
    dsimp [p₁, p₂, v₂, p₂_tc]
    rw [bangCoastPos_apply_le le_rfl]
    have h1 : t_s - t_c = τ_t := by
      dsimp [t_s]
      ring
    have hv12 : v₁_tc = v₂_tc := hv1.trans hv2.symm
    have hup_eq : u_p = -2 * δ₂_tc / τ_t ^ 2 := twoVehTransitionInput_def δ₂_tc τ_t
    rw [h1, hv12, hup_eq]
    field_simp [hτ.ne']
    ring
  rw [← h_lem3, ← h_lem4, h_bounds_iff, h_dist_eq]
  exact ⟨fun ⟨hb, hd⟩ ↦ ⟨hb, hd, h_gap_zero⟩, fun ⟨hb, hd, _⟩ ↦ ⟨hb, hd⟩⟩

/-- Concrete non-vacuity sanity check verifying that the two-vehicle feasibility conditions hold
on `twoVehicleCorridor` with `δ_2(t^c) = 18`, `v_1(t^c) = v_2(t^c) = 30`, and `τ^t = 12`. -/
theorem twoVehicleCorridor_feasible_example :
    twoVehLowerBound twoVehicleCorridor 18 30 ≤ 12 ∧
      12 ≤ twoVehUpperBound twoVehicleCorridor 18 30 := by
  have h :=
    (feasible_transitionDuration_iff_twoVehicle twoVehicleCorridor (ρ₂ := 1) (p₁_tc := 100)
      (δ₂_tc := 18) (v₁_tc := 30) (v₂_tc := 30) (τ_t := 12)
      (by norm_num) rfl rfl (by norm_num)).mpr
  refine h ?_
  have hup : twoVehTransitionInput 18 12 = -1 / 4 := by
    rw [twoVehTransitionInput_def]; norm_num
  have ⟨htc, hvMin, hvMax, huMin, huMax, hLc, hlc, hs0, hmd, hrt⟩ :
      twoVehicleCorridor.entryControlTime = 10 ∧ twoVehicleCorridor.vMin = 24 ∧
        twoVehicleCorridor.vMax = 30 ∧ twoVehicleCorridor.uMin = -3 ∧
        twoVehicleCorridor.uMax = 2 ∧ twoVehicleCorridor.controlLength = 1000 ∧
        twoVehicleCorridor.vehLength = 4 ∧ twoVehicleCorridor.standstillGap = 2 ∧
        twoVehicleCorridor.maxDelay = 1 ∧ twoVehicleCorridor.responseTime = 4 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hstab : twoVehicleCorridor.stabilizationDuration = 5 := by
    rw [MixedTrafficCorridor.stabilizationDuration_def, hmd, hrt]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [stateControlBoundsOn_def]
    refine ⟨fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · rw [htc, hstab] at ht; rw [htc, hup, hvMin, hvMax]
      rcases le_or_gt t (10 + 12) with hle | hgt
      · rw [bangCoastVel_apply_le hle]; constructor <;> linarith [ht.1, ht.2]
      · rw [bangCoastVel_apply_gt hgt]; constructor <;> norm_num
    · rw [htc, hup, huMin, huMax]
      rcases le_or_gt t (10 + 12) with hle | hgt
      · rw [bangCoastControl_apply_le hle]; constructor <;> norm_num
      · rw [bangCoastControl_apply_gt hgt]; constructor <;> norm_num
  · rw [htc, hstab, hup, hLc, bangCoastPos_apply_ge (by norm_num),
      bangCoastPos_apply_le (by norm_num)]; norm_num
  · rw [platoonGap_apply, htc, hup, hlc, hs0, bangCoastPos_apply_le (by norm_num)]; norm_num

end Papers.arxiv_2103_03393
