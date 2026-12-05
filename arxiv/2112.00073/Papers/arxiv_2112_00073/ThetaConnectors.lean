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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2112_00073.CylinderConnectors
public import Papers.arxiv_2112_00073.CylinderFlows
public import Papers.arxiv_2112_00073.CylinderMonotonicity
public import Papers.arxiv_2112_00073.CylinderWinding
public import Papers.arxiv_2112_00073.DiracBoundStates
public import Papers.arxiv_2112_00073.DiracEquations
public import Papers.arxiv_2112_00073.ThetaHeteroclinic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Saddle Connectors and Spectral Parameter Eigenvalue Intervals for the `Θ` System

This module formalizes Proposition 3.8 through Theorem 3.12 of Section 3.4 of Kiessling, Ling,
and Tahvildar-Zadeh (2022), `arXiv:2112.00073`:

1. **Asymptotic slopes and uniqueness of `Θ`-saddle connectors (Proposition 3.8)**:
   `thetaSlope`, barrier slope comparisons at `S^-` (`τ → -∞`) and `S^+` (`τ → +∞`), and
   `unique_theta_saddle_connector` for all `N : ℤ`.
2. **Nonnegative winding numbers `N ≥ 0` (Propositions 3.9–3.11 and Theorem 3.12)**:
   explicit `E = 1` linear solutions (`sol_for_E_one_theta_pos`, `sol_for_E_one_theta_neg`),
   winding bounds `theta_winding_le_zero_pos`, `theta_winding_le_zero_neg` (with the repaired
   bound `λ > -1/2 + κ` for `κ < 0`), `theta_winding_ge_succ_pos`, `theta_winding_ge_succ_neg`,
   and `exists_unique_theta_connector_nonneg`.

## Main declarations

* `thetaSlope`, `unique_theta_saddle_connector`.
* `sol_for_E_one_theta_pos`, `sol_for_E_one_theta_neg`,
  `theta_winding_le_zero_pos`, `theta_winding_le_zero_neg`,
  `theta_winding_ge_succ_pos`, `theta_winding_ge_succ_neg`,
  `exists_unique_theta_connector_nonneg`.

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Section 3.4:
  Propositions `\label{unique theta prop}` (Prop. 3.8),
  `\label{sol for E = 1 and la = -1 + a prop}` (Prop. 3.9),
  `\label{pos wind num theta prop 1}` (Prop. 3.10),
  `\label{pos wind num theta prop 2}` (Prop. 3.11), and
  Theorem `\label{exist theta system saddle connectors thm}` (Thm. 3.12).
-/

public section

open Filter Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

/-! ### 1. Asymptotic Saddle Slopes and Uniqueness (Proposition 3.8) -/

/-- Characteristic slope `b` of the unstable manifold at `S^-` and stable manifold at `S^+`:
`(λ - a)/(1/2 + κ)` for `κ > 0`, and `(λ + a)/(1/2 - κ)` for `κ < 0`. -/
def thetaSlope (a κ lam : ℝ) : ℝ :=
  if 0 < κ then (lam - a) / (1 / 2 + κ) else (lam + a) / (1 / 2 - κ)

lemma thetaSlope_def (a κ lam : ℝ) :
    thetaSlope a κ lam =
      if 0 < κ then (lam - a) / (1 / 2 + κ) else (lam + a) / (1 / 2 - κ) := by rfl

lemma thetaSlope_pos (a : ℝ) {κ : ℝ} (hκ : 0 < κ) (lam : ℝ) :
    thetaSlope a κ lam = (lam - a) / (1 / 2 + κ) := by
  rw [thetaSlope_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hκ h

lemma thetaSlope_neg (a : ℝ) {κ : ℝ} (hκ : κ < 0) (lam : ℝ) :
    thetaSlope a κ lam = (lam + a) / (1 / 2 - κ) := by
  rw [thetaSlope_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hκ.le)

private lemma mem_thetaFlow_I (a E κ μ : ℝ) : μ ∈ (thetaFlow a E κ).I := by
  simp

private def thetaGap0 (a κ lam b : ℝ) : ℝ :=
  if 0 < κ then 2 * ((lam - a) - b * (1 / 2 + κ))
  else 2 * ((lam + a) - b * (1 / 2 - κ))

private lemma thetaGap0_neg_of_slope_lt {a κ lam b : ℝ} (hκ : κ ≠ 0)
    (hb : thetaSlope a κ lam < b) : thetaGap0 a κ lam b < 0 := by
  dsimp only [thetaGap0]
  split_ifs with hpos
  · rw [thetaSlope_pos a hpos] at hb
    have h1 : 0 < 1 / 2 + κ := by linarith
    have := (div_lt_iff₀ h1).mp hb
    linarith
  · have hneg : κ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hκ
    rw [thetaSlope_neg a hneg] at hb
    have h1 : 0 < 1 / 2 - κ := by linarith
    have := (div_lt_iff₀ h1).mp hb
    linarith

private lemma thetaGap0_pos_of_lt_slope {a κ lam b : ℝ} (hκ : κ ≠ 0)
    (hb : b < thetaSlope a κ lam) : 0 < thetaGap0 a κ lam b := by
  dsimp only [thetaGap0]
  split_ifs with hpos
  · rw [thetaSlope_pos a hpos] at hb
    have h1 : 0 < 1 / 2 + κ := by linarith
    have := (lt_div_iff₀ h1).mp hb
    linarith
  · have hneg : κ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hκ
    rw [thetaSlope_neg a hneg] at hb
    have h1 : 0 < 1 / 2 - κ := by linarith
    have := (lt_div_iff₀ h1).mp hb
    linarith

private lemma sin_pi_add_eq (x : ℝ) : Real.sin (Real.pi + x) = -Real.sin x := by
  rw [add_comm, Real.sin_add_pi]

private lemma cos_pi_add_eq (x : ℝ) : Real.cos (Real.pi + x) = -Real.cos x := by
  rw [add_comm, Real.cos_add_pi]

private lemma neg_of_tendsto_zero_of_deriv_neg_atBot {d d' : ℝ → ℝ} {T : ℝ}
    (hd_cont : Continuous d)
    (hd_deriv : ∀ τ : ℝ, HasDerivAt d (d' τ) τ)
    (hd_bot : Tendsto d atBot (𝓝 0))
    (hcross : ∀ τ ≤ T, 0 ≤ d τ → d' τ < 0) :
    ∀ τ ≤ T, d τ < 0 := by
  have hnonpos : ∀ τ ≤ T, d τ ≤ 0 := by
    intro τ₀ hτ₀
    by_contra hnot
    have hpos₀ : 0 < d τ₀ := not_le.mp hnot
    let S : Set ℝ := { t : ℝ | t ≤ τ₀ ∧ d t ≤ d τ₀ / 2 }
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hgt_all : ∀ t ≤ τ₀, d τ₀ / 2 < d t := by
        intro t ht
        by_contra hle_t
        have hmem : t ∈ S := ⟨ht, not_lt.mp hle_t⟩
        rw [hempty] at hmem
        exact hmem
      have hlim_ge : d τ₀ / 2 ≤ 0 :=
        ge_of_tendsto hd_bot ((eventually_le_atBot τ₀).mono fun t ht ↦ (hgt_all t ht).le)
      linarith
    have hS_closed : IsClosed S := isClosed_Iic.inter (isClosed_le hd_cont continuous_const)
    have hS_bdd : BddAbove S := ⟨τ₀, fun _ h ↦ h.1⟩
    set t₀ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_lt : t₀ < τ₀ := lt_of_le_of_ne ht₀_mem.1 fun heq ↦ by
      have h2 := ht₀_mem.2; rw [heq] at h2; linarith
    have hgt_ioc : ∀ t ∈ Set.Ioc t₀ τ₀, d τ₀ / 2 < d t := by
      intro t ht
      by_contra hle_t
      have hmem : t ∈ S := ⟨ht.2, not_lt.mp hle_t⟩
      have hsup := le_csSup hS_bdd hmem
      linarith [ht.1]
    have hdt₀_eq : d t₀ = d τ₀ / 2 := by
      have hge : d τ₀ / 2 ≤ d t₀ := by
        have htend : Tendsto d (𝓝[>] t₀) (𝓝 (d t₀)) := hd_cont.continuousAt.continuousWithinAt
        have hev : ∀ᶠ t in 𝓝[>] t₀, d τ₀ / 2 ≤ d t := by
          filter_upwards [Ioo_mem_nhdsGT ht₀_lt] with t ht
          exact (hgt_ioc t ⟨ht.1, ht.2.le⟩).le
        exact ge_of_tendsto htend hev
      exact le_antisymm ht₀_mem.2 hge
    have hd'_neg : d' t₀ < 0 := hcross t₀ (ht₀_lt.le.trans hτ₀) (by linarith)
    have hslope := hasDerivAt_iff_tendsto_slope.mp (hd_deriv t₀)
    have hev := (hslope.mono_left (nhdsWithin_mono t₀ fun _ h ↦
      (Set.mem_Ioi.mp h).ne')).eventually
      (Iio_mem_nhds (by linarith : d' t₀ < d' t₀ / 2))
    obtain ⟨t, hsl, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsGT ht₀_lt)).exists
    rw [slope_def_field, hdt₀_eq] at hsl
    have hlt_t : d t < d τ₀ / 2 := by
      have := mul_neg_of_neg_of_pos (hsl.trans (by linarith)) (sub_pos.mpr ht_ioo.1)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_ioo.1.ne')] at this
      linarith
    linarith [hgt_ioc t ⟨ht_ioo.1, ht_ioo.2.le⟩]
  intro τ₀ hτ₀
  refine lt_of_le_of_ne (hnonpos τ₀ hτ₀) fun heq₀ ↦ ?_
  have hd'_neg : d' τ₀ < 0 := hcross τ₀ hτ₀ (by linarith)
  have hslope := hasDerivAt_iff_tendsto_slope.mp (hd_deriv τ₀)
  have hev := (hslope.mono_left (nhdsWithin_mono τ₀ fun _ h ↦
    (Set.mem_Iio.mp h).ne)).eventually
    (Iio_mem_nhds (by linarith : d' τ₀ < d' τ₀ / 2))
  obtain ⟨t, hsl, ht_ioo⟩ := (hev.and (Ioo_mem_nhdsLT (by linarith : τ₀ - 1 < τ₀))).exists
  rw [slope_def_field, heq₀, sub_zero] at hsl
  have hpos_t : 0 < d t := by
    have := mul_pos_of_neg_of_neg (hsl.trans (by linarith)) (sub_neg.mpr ht_ioo.2)
    rwa [div_mul_cancel₀ _ (sub_ne_zero.mpr ht_ioo.2.ne)] at this
  linarith [hnonpos t (ht_ioo.2.le.trans hτ₀)]

private lemma pos_of_tendsto_zero_of_deriv_pos_atBot {d d' : ℝ → ℝ} {T : ℝ}
    (hd_cont : Continuous d)
    (hd_deriv : ∀ τ : ℝ, HasDerivAt d (d' τ) τ)
    (hd_bot : Tendsto d atBot (𝓝 0))
    (hcross : ∀ τ ≤ T, d τ ≤ 0 → 0 < d' τ) :
    ∀ τ ≤ T, 0 < d τ := by
  have hbot_neg : Tendsto (fun τ ↦ -d τ) atBot (𝓝 0) := by
    have h1 := hd_bot.neg
    rwa [neg_zero] at h1
  have h := neg_of_tendsto_zero_of_deriv_neg_atBot (d := fun τ ↦ -d τ)
    (d' := fun τ ↦ -d' τ) (T := T)
    (continuous_neg.comp hd_cont)
    (fun τ ↦ (hd_deriv τ).neg) hbot_neg
    (fun τ hτ hle ↦ by
      have h1 : d τ ≤ 0 := by linarith
      linarith [hcross τ hτ h1])
  intro τ hτ
  linarith [h τ hτ]

private lemma neg_of_tendsto_zero_of_deriv_pos_atTop {d d' : ℝ → ℝ} {T : ℝ}
    (hd_cont : Continuous d)
    (hd_deriv : ∀ τ : ℝ, HasDerivAt d (d' τ) τ)
    (hd_top : Tendsto d atTop (𝓝 0))
    (hcross : ∀ τ ≥ T, 0 ≤ d τ → 0 < d' τ) :
    ∀ τ ≥ T, d τ < 0 := by
  have h := neg_of_tendsto_zero_of_deriv_neg_atBot (d := fun s ↦ d (-s))
    (d' := fun s ↦ -d' (-s)) (T := -T)
    (hd_cont.comp continuous_neg)
    (fun s ↦ ((hd_deriv (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
    (hd_top.comp tendsto_neg_atBot_atTop)
    (fun s hs hle ↦ by
      have h1 := hcross (-s) (by linarith) hle
      linarith)
  intro τ hτ
  simpa using h (-τ) (by linarith)

private lemma pos_of_tendsto_zero_of_deriv_neg_atTop {d d' : ℝ → ℝ} {T : ℝ}
    (hd_cont : Continuous d)
    (hd_deriv : ∀ τ : ℝ, HasDerivAt d (d' τ) τ)
    (hd_top : Tendsto d atTop (𝓝 0))
    (hcross : ∀ τ ≥ T, d τ ≤ 0 → d' τ < 0) :
    ∀ τ ≥ T, 0 < d τ := by
  have h := pos_of_tendsto_zero_of_deriv_pos_atBot (d := fun s ↦ d (-s))
    (d' := fun s ↦ -d' (-s)) (T := -T)
    (hd_cont.comp continuous_neg)
    (fun s ↦ ((hd_deriv (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
    (hd_top.comp tendsto_neg_atBot_atTop)
    (fun s hs hle ↦ by
      have h1 := hcross (-s) (by linarith) hle
      linarith)
  intro τ hτ
  simpa using h (-τ) (by linarith)

private lemma tendsto_sin_mul_div_sin_nhdsGT_zero (b : ℝ) :
    Tendsto (fun θ : ℝ ↦ Real.sin (b * θ) / Real.sin θ) (𝓝[>] 0) (𝓝 b) := by
  have hlin : HasDerivAt (fun x : ℝ ↦ b * x) (b * 1) 0 := (hasDerivAt_id (0 : ℝ)).const_mul b
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.sin (b * x)) b 0 := by
    refine ((Real.hasDerivAt_sin (b * 0)).comp (0 : ℝ) hlin).congr_deriv ?_
    rw [mul_zero, Real.cos_zero]
    ring
  have hlim1 : Tendsto (fun θ : ℝ ↦ Real.sin (b * θ) / θ) (𝓝[>] 0) (𝓝 b) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd1).mono_left
      (nhdsWithin_mono 0 fun _ h ↦ (Set.mem_Ioi.mp h).ne')
    refine hs.congr fun θ ↦ ?_
    rw [slope_def_field, mul_zero, Real.sin_zero, sub_zero, sub_zero]
  have hd2 : HasDerivAt Real.sin 1 0 := by
    simpa [Real.cos_zero] using Real.hasDerivAt_sin 0
  have hlim2 : Tendsto (fun θ : ℝ ↦ Real.sin θ / θ) (𝓝[>] 0) (𝓝 1) := by
    have hs := (hasDerivAt_iff_tendsto_slope.mp hd2).mono_left
      (nhdsWithin_mono 0 fun _ h ↦ (Set.mem_Ioi.mp h).ne')
    refine hs.congr fun θ ↦ ?_
    rw [slope_def_field, Real.sin_zero, sub_zero, sub_zero]
  have hdiv : Tendsto (fun θ : ℝ ↦ (Real.sin (b * θ) / θ) / (Real.sin θ / θ)) (𝓝[>] 0)
      (𝓝 (b / 1)) :=
    hlim1.div hlim2 one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ0 : θ ≠ 0 := (Set.mem_Ioi.mp hθ).ne'
  field_simp [hθ0]

private lemma linear_ray_gap_near_zero {a E κ lam b : ℝ} (hκ : κ ≠ 0) :
    (thetaGap0 a κ lam b < 0 → ∃ δ > 0, ∀ θ ∈ Set.Ioo 0 δ,
      thetaFieldRHS a E κ lam θ (thetaSMinus κ (-lam) + b * θ) < b * Real.sin θ) ∧
    (0 < thetaGap0 a κ lam b → ∃ δ > 0, ∀ θ ∈ Set.Ioo 0 δ,
      b * Real.sin θ < thetaFieldRHS a E κ lam θ (thetaSMinus κ (-lam) + b * θ)) := by
  let σ : ℝ := if 0 < κ then 1 else -1
  let φ : ℝ → ℝ := fun θ ↦
    -2 * a * σ * Real.cos θ * Real.cos (b * θ) +
      2 * a * E * σ * Real.sin θ * Real.sin (b * θ) -
      2 * κ * σ * (Real.sin (b * θ) / Real.sin θ) + (2 * lam - b)
  have hid : ∀ θ : ℝ, Real.sin θ ≠ 0 →
      thetaFieldRHS a E κ lam θ (thetaSMinus κ (-lam) + b * θ) - b * Real.sin θ =
        Real.sin θ * φ θ := by
    intro θ hsin0
    dsimp only [σ, φ]
    split_ifs with hpos
    · rw [thetaSMinus_pos hpos, thetaFieldRHS_def, zero_add]
      field_simp [hsin0]
      ring
    · have hneg : κ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hκ
      rw [thetaSMinus_neg hneg, thetaFieldRHS_def, sin_pi_add_eq, cos_pi_add_eq]
      field_simp [hsin0]
      ring
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 (thetaGap0 a κ lam b)) := by
    have heq_lim : -2 * a * σ * 1 * 1 + 2 * a * E * σ * 0 * 0 - 2 * κ * σ * b + (2 * lam - b) =
        thetaGap0 a κ lam b := by
      dsimp only [σ, thetaGap0]
      split_ifs <;> ring
    rw [← heq_lim]
    have hc1 : Tendsto Real.cos (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using (Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hc2 : Tendsto (fun θ : ℝ ↦ Real.cos (b * θ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa [Function.comp_def] using ((Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hs1 : Tendsto Real.sin (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (Real.continuous_sin.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hs2 : Tendsto (fun θ : ℝ ↦ Real.sin (b * θ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [Function.comp_def] using ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hq := tendsto_sin_mul_div_sin_nhdsGT_zero b
    exact (((((tendsto_const_nhds.mul hc1).mul hc2).add
      (((tendsto_const_nhds.mul hs1).mul hs2))).sub (tendsto_const_nhds.mul hq)).add
      tendsto_const_nhds)
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hlim.eventually (Iio_mem_nhds hneg))
    refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun θ hθ ↦ ?_⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_le (min_le_right _ _))
    have hφ : φ θ < 0 := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
      exact hθ.2.trans_le (min_le_left _ _), hθ.1⟩
    nlinarith [hid θ hsin.ne']
  · obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhdsWithin_iff.mp (hlim.eventually (Ioi_mem_nhds hpos))
    refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun θ hθ ↦ ?_⟩
    have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_le (min_le_right _ _))
    have hφ : 0 < φ θ := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ.1]
      exact hθ.2.trans_le (min_le_left _ _), hθ.1⟩
    nlinarith [hid θ hsin.ne']

private lemma linear_ray_gap_near_pi {a E κ lam b : ℝ} (hκ : κ ≠ 0) (N : ℤ) :
    (thetaGap0 a κ lam b < 0 → ∃ δ > 0, ∀ u ∈ Set.Ioo 0 δ,
      thetaFieldRHS a E κ lam (Real.pi - u)
        (thetaSPlus κ (-lam) - 2 * Real.pi * N - b * u) < b * Real.sin u) ∧
    (0 < thetaGap0 a κ lam b → ∃ δ > 0, ∀ u ∈ Set.Ioo 0 δ,
      b * Real.sin u < thetaFieldRHS a E κ lam (Real.pi - u)
        (thetaSPlus κ (-lam) - 2 * Real.pi * N - b * u)) := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hper : ∀ (u y : ℝ),
      thetaFieldRHS a E κ lam (Real.pi - u) (y - 2 * Real.pi * N) =
        thetaFieldRHS a E κ lam (Real.pi - u) y := by
    intro u y
    have hp := (hreg.g_periodic (-lam) (mem_thetaFlow_I a E κ (-lam)) (Real.pi - u)).int_mul (-N) y
    rw [thetaFlow_g, thetaFlow_g, neg_neg] at hp
    have harg : y + ((-N : ℤ) : ℝ) * (2 * Real.pi) = y - 2 * Real.pi * N := by
      push_cast; ring
    rwa [harg] at hp
  have hid : ∀ u : ℝ,
      thetaFieldRHS a E κ lam (Real.pi - u) (thetaSPlus κ (-lam) - 2 * Real.pi * N - b * u) =
        thetaFieldRHS a E κ lam u (thetaSMinus κ (-lam) + b * u) := by
    intro u
    rw [show thetaSPlus κ (-lam) - 2 * Real.pi * N - b * u =
      (thetaSPlus κ (-lam) - b * u) - 2 * Real.pi * N by ring, hper]
    rcases hκ.lt_or_gt with hneg | hpos
    · rw [thetaSPlus_neg hneg, thetaSMinus_neg hneg, thetaFieldRHS_def, thetaFieldRHS_def,
        Real.sin_pi_sub, Real.cos_pi_sub, sin_pi_add_eq, cos_pi_add_eq, zero_sub,
        Real.cos_neg, Real.sin_neg]
      ring
    · rw [thetaSPlus_pos hpos, thetaSMinus_pos hpos, thetaFieldRHS_def, thetaFieldRHS_def,
        Real.sin_pi_sub, Real.cos_pi_sub, zero_add]
      have hcos : Real.cos (-Real.pi - b * u) = -Real.cos (b * u) := by
        rw [show -Real.pi - b * u = -(b * u) - Real.pi by ring, Real.cos_sub_pi, Real.cos_neg]
      have hsin : Real.sin (-Real.pi - b * u) = Real.sin (b * u) := by
        rw [show -Real.pi - b * u = -(b * u) - Real.pi by ring, Real.sin_sub_pi, Real.sin_neg,
          neg_neg]
      rw [hcos, hsin]
      ring
  obtain ⟨hneg0, hpos0⟩ := linear_ray_gap_near_zero (a := a) (E := E) (κ := κ) (lam := lam)
    (b := b) hκ
  refine ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := hneg0 hneg
    exact ⟨δ, hδ, fun u hu ↦ by rw [hid u]; exact hball u hu⟩
  · obtain ⟨δ, hδ, hball⟩ := hpos0 hpos
    exact ⟨δ, hδ, fun u hu ↦ by rw [hid u]; exact hball u hu⟩

private lemma dist_mem_Icc_lt {y₁ y₂ c δ : ℝ} (h₁ : dist y₁ c < δ) (h₂ : dist y₂ c < δ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc y₂ y₁) : dist ξ c < δ := by
  rw [Real.dist_eq] at h₁ h₂ ⊢
  exact abs_lt.mpr ⟨(abs_lt.mp h₂).1.trans_le (by linarith [hξ.1]),
    (by linarith [hξ.2] : ξ - c ≤ y₁ - c).trans_lt (abs_lt.mp h₁).2⟩

private lemma thetaFieldRHS_sub_nonpos_of_derivTheta_neg {a E κ : ℝ} (lam θ y₁ y₂ : ℝ)
    (hle : y₂ ≤ y₁)
    (hneg : ∀ ξ ∈ Set.Icc y₂ y₁, thetaFieldRHS_derivTheta a E κ θ ξ < 0) :
    thetaFieldRHS a E κ lam θ y₁ - thetaFieldRHS a E κ lam θ y₂ ≤ 0 := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope
      (fun y ↦ thetaFieldRHS a E κ lam θ y) hlt
      (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_thetaFieldRHS_theta_var a E κ lam θ y).continuousAt).continuousOn
      (fun y _ ↦
        (hasDerivAt_thetaFieldRHS_theta_var a E κ lam θ y).differentiableAt.differentiableWithinAt)
    have hder : deriv (fun y ↦ thetaFieldRHS a E κ lam θ y) ξ < 0 := by
      rw [deriv_thetaFieldRHS_theta_var]
      exact hneg ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
    have hslope : thetaFieldRHS a E κ lam θ y₁ - thetaFieldRHS a E κ lam θ y₂ =
        deriv (fun y ↦ thetaFieldRHS a E κ lam θ y) ξ * (y₁ - y₂) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [hslope]
    exact mul_nonpos_of_nonpos_of_nonneg hder.le (sub_pos.mpr hlt).le

private lemma thetaFieldRHS_sub_nonneg_of_derivTheta_pos {a E κ : ℝ} (lam θ y₁ y₂ : ℝ)
    (hle : y₂ ≤ y₁)
    (hpos : ∀ ξ ∈ Set.Icc y₂ y₁, 0 < thetaFieldRHS_derivTheta a E κ θ ξ) :
    0 ≤ thetaFieldRHS a E κ lam θ y₁ - thetaFieldRHS a E κ lam θ y₂ := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope
      (fun y ↦ thetaFieldRHS a E κ lam θ y) hlt
      (continuous_iff_continuousAt.mpr fun y ↦
        (hasDerivAt_thetaFieldRHS_theta_var a E κ lam θ y).continuousAt).continuousOn
      (fun y _ ↦
        (hasDerivAt_thetaFieldRHS_theta_var a E κ lam θ y).differentiableAt.differentiableWithinAt)
    have hder : 0 < deriv (fun y ↦ thetaFieldRHS a E κ lam θ y) ξ := by
      rw [deriv_thetaFieldRHS_theta_var]
      exact hpos ξ ⟨hξ_mem.1.le, hξ_mem.2.le⟩
    have hslope : thetaFieldRHS a E κ lam θ y₁ - thetaFieldRHS a E κ lam θ y₂ =
        deriv (fun y ↦ thetaFieldRHS a E κ lam θ y) ξ * (y₁ - y₂) := by
      rw [hξ, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
    rw [hslope]
    exact mul_nonneg hder.le (sub_pos.mpr hlt).le

/-- Upper linear slope comparison at `S^-` (`τ → -∞`): if `b > thetaSlope a κ lam`, then
`Θ^-_λ(τ) < s^- + b * θ(τ)` for sufficiently negative `τ`. -/
theorem unstableSaddleOrbit_lt_linear_atBot {a E κ lam b : ℝ} (hκ : κ ≠ 0)
    (hb : thetaSlope a κ lam < b) :
    ∃ T : ℝ, ∀ τ ≤ T,
      unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam) τ <
        thetaSMinus κ (-lam) + b * thetaOfTau τ := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  set ΘM := unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam)
  have hΘ_d := unstableSaddleOrbit_hasDerivAt hreg hx heq (mem_thetaFlow_I a E κ (-lam))
  have hΘ_bot := unstableSaddleOrbit_tendsto hreg hx heq (mem_thetaFlow_I a E κ (-lam))
  obtain ⟨δ₁, hδ₁, hray⟩ := (linear_ray_gap_near_zero (a := a) (E := E) (κ := κ) (lam := lam)
    (b := b) hκ).1 (thetaGap0_neg_of_slope_lt hκ hb)
  have hdy₀_neg : thetaFieldRHS_derivTheta a E κ 0 (thetaSMinus κ (-lam)) < 0 := by
    have h1 := heq.deriv_sMinus_neg (-lam) (mem_thetaFlow_I a E κ (-lam))
    rwa [thetaFlow_xMinus, deriv_thetaFlow_g_theta] at h1
  obtain ⟨δ₂, hδ₂, hdy_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_thetaFieldRHS_derivTheta a E κ).continuousAt (x := (0, thetaSMinus κ (-lam))))
    (-thetaFieldRHS_derivTheta a E κ 0 (thetaSMinus κ (-lam)) / 2) (by linarith)
  let L : ℝ → ℝ := fun τ ↦ thetaSMinus κ (-lam) + b * thetaOfTau τ
  have hL_bot : Tendsto L atBot (𝓝 (thetaSMinus κ (-lam))) := by
    have h0 := (tendsto_const_nhds (x := thetaSMinus κ (-lam))).add
      (tendsto_thetaOfTau_atBot.const_mul b)
    rwa [mul_zero, add_zero] at h0
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
    (tendsto_thetaOfTau_atBot.eventually (Metric.ball_mem_nhds 0 (lt_min hδ₁ hδ₂)))
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp
    (hΘ_bot.eventually (Metric.ball_mem_nhds (thetaSMinus κ (-lam)) hδ₂))
  obtain ⟨T₃, hT₃⟩ := eventually_atBot.mp
    (hL_bot.eventually (Metric.ball_mem_nhds (thetaSMinus κ (-lam)) hδ₂))
  refine ⟨min T₁ (min T₂ T₃), fun τ hτ ↦ ?_⟩
  have h1 := neg_of_tendsto_zero_of_deriv_neg_atBot (d := fun t ↦ ΘM t - L t)
    (d' := fun t ↦ thetaFieldRHS a E κ lam (thetaOfTau t) (ΘM t) - b * Real.sin (thetaOfTau t))
    (T := min T₁ (min T₂ T₃))
    ((continuous_iff_continuousAt.mpr fun t ↦ (hΘ_d t).continuousAt).sub
      (continuous_const.add (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_thetaOfTau t).continuousAt))))
    (fun t ↦ by
      have hd1 : HasDerivAt L (b * Real.sin (thetaOfTau t)) t := by
        simpa [L] using ((hasDerivAt_thetaOfTau t).const_mul b).const_add (thetaSMinus κ (-lam))
      have hd2 := hΘ_d t
      rw [thetaFlow_g, neg_neg] at hd2
      exact hd2.sub hd1)
    (by
      have h0 := hΘ_bot.sub hL_bot
      rwa [sub_self] at h0)
    (fun t ht hge ↦ by
      have hθ_dist : dist (thetaOfTau t) 0 < min δ₁ δ₂ := hT₁ t (ht.trans (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_pos (thetaOfTau_pos t)] at hθ_dist
      have hray_t : thetaFieldRHS a E κ lam (thetaOfTau t) (L t) < b * Real.sin (thetaOfTau t) :=
        hray (thetaOfTau t) ⟨thetaOfTau_pos t, hθ_dist.trans_le (min_le_left _ _)⟩
      have hdiff_y := thetaFieldRHS_sub_nonpos_of_derivTheta_neg (a := a) (E := E) (κ := κ)
        lam (thetaOfTau t) (ΘM t) (L t) (sub_nonneg.mp hge) fun ξ hξ ↦ by
          have hdξ := dist_mem_Icc_lt
            (hT₂ t (ht.trans ((min_le_right _ _).trans (min_le_left _ _))))
            (hT₃ t (ht.trans ((min_le_right _ _).trans (min_le_right _ _)))) hξ
          have hp_dist : dist (thetaOfTau t, ξ) (0, thetaSMinus κ (-lam)) < δ₂ := by
            rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (thetaOfTau_pos t)]
            exact max_lt (hθ_dist.trans_le (min_le_right _ _)) hdξ
          have hball := hdy_ball hp_dist
          rw [Real.dist_eq, abs_lt] at hball
          linarith
      linarith) τ hτ
  linarith

/-- Lower linear slope comparison at `S^-` (`τ → -∞`): if `b < thetaSlope a κ lam`, then
`s^- + b * θ(τ) < Θ^-_λ(τ)` for sufficiently negative `τ`. -/
theorem linear_lt_unstableSaddleOrbit_atBot {a E κ lam b : ℝ} (hκ : κ ≠ 0)
    (hb : b < thetaSlope a κ lam) :
    ∃ T : ℝ, ∀ τ ≤ T,
      thetaSMinus κ (-lam) + b * thetaOfTau τ <
        unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam) τ := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  set ΘM := unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam)
  have hΘ_d := unstableSaddleOrbit_hasDerivAt hreg hx heq (mem_thetaFlow_I a E κ (-lam))
  have hΘ_bot := unstableSaddleOrbit_tendsto hreg hx heq (mem_thetaFlow_I a E κ (-lam))
  obtain ⟨δ₁, hδ₁, hray⟩ := (linear_ray_gap_near_zero (a := a) (E := E) (κ := κ) (lam := lam)
    (b := b) hκ).2 (thetaGap0_pos_of_lt_slope hκ hb)
  have hdy₀_neg : thetaFieldRHS_derivTheta a E κ 0 (thetaSMinus κ (-lam)) < 0 := by
    have h1 := heq.deriv_sMinus_neg (-lam) (mem_thetaFlow_I a E κ (-lam))
    rwa [thetaFlow_xMinus, deriv_thetaFlow_g_theta] at h1
  obtain ⟨δ₂, hδ₂, hdy_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_thetaFieldRHS_derivTheta a E κ).continuousAt (x := (0, thetaSMinus κ (-lam))))
    (-thetaFieldRHS_derivTheta a E κ 0 (thetaSMinus κ (-lam)) / 2) (by linarith)
  let L : ℝ → ℝ := fun τ ↦ thetaSMinus κ (-lam) + b * thetaOfTau τ
  have hL_bot : Tendsto L atBot (𝓝 (thetaSMinus κ (-lam))) := by
    have h0 := (tendsto_const_nhds (x := thetaSMinus κ (-lam))).add
      (tendsto_thetaOfTau_atBot.const_mul b)
    rwa [mul_zero, add_zero] at h0
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp
    (tendsto_thetaOfTau_atBot.eventually (Metric.ball_mem_nhds 0 (lt_min hδ₁ hδ₂)))
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp
    (hΘ_bot.eventually (Metric.ball_mem_nhds (thetaSMinus κ (-lam)) hδ₂))
  obtain ⟨T₃, hT₃⟩ := eventually_atBot.mp
    (hL_bot.eventually (Metric.ball_mem_nhds (thetaSMinus κ (-lam)) hδ₂))
  refine ⟨min T₁ (min T₂ T₃), fun τ hτ ↦ ?_⟩
  have h1 := pos_of_tendsto_zero_of_deriv_pos_atBot (d := fun t ↦ ΘM t - L t)
    (d' := fun t ↦ thetaFieldRHS a E κ lam (thetaOfTau t) (ΘM t) - b * Real.sin (thetaOfTau t))
    (T := min T₁ (min T₂ T₃))
    ((continuous_iff_continuousAt.mpr fun t ↦ (hΘ_d t).continuousAt).sub
      (continuous_const.add (continuous_const.mul
        (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_thetaOfTau t).continuousAt))))
    (fun t ↦ by
      have hd1 : HasDerivAt L (b * Real.sin (thetaOfTau t)) t := by
        simpa [L] using ((hasDerivAt_thetaOfTau t).const_mul b).const_add (thetaSMinus κ (-lam))
      have hd2 := hΘ_d t
      rw [thetaFlow_g, neg_neg] at hd2
      exact hd2.sub hd1)
    (by
      have h0 := hΘ_bot.sub hL_bot
      rwa [sub_self] at h0)
    (fun t ht hle ↦ by
      have hθ_dist : dist (thetaOfTau t) 0 < min δ₁ δ₂ := hT₁ t (ht.trans (min_le_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_pos (thetaOfTau_pos t)] at hθ_dist
      have hray_t : b * Real.sin (thetaOfTau t) < thetaFieldRHS a E κ lam (thetaOfTau t) (L t) :=
        hray (thetaOfTau t) ⟨thetaOfTau_pos t, hθ_dist.trans_le (min_le_left _ _)⟩
      have hdiff_y := thetaFieldRHS_sub_nonpos_of_derivTheta_neg (a := a) (E := E) (κ := κ)
        lam (thetaOfTau t) (L t) (ΘM t) (sub_nonpos.mp hle) fun ξ hξ ↦ by
          have hdξ := dist_mem_Icc_lt
            (hT₃ t (ht.trans ((min_le_right _ _).trans (min_le_right _ _))))
            (hT₂ t (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))) hξ
          have hp_dist : dist (thetaOfTau t, ξ) (0, thetaSMinus κ (-lam)) < δ₂ := by
            rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos (thetaOfTau_pos t)]
            exact max_lt (hθ_dist.trans_le (min_le_right _ _)) hdξ
          have hball := hdy_ball hp_dist
          rw [Real.dist_eq, abs_lt] at hball
          linarith
      linarith) τ hτ
  linarith

private lemma connector_atTop_slope_bounds {a E κ lam b : ℝ} (hκ : κ ≠ 0) {N : ℤ}
    (hconn : IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
      (-lam) N) :
    let ΘM := unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam)
    let R : ℝ → ℝ := fun τ ↦
      (thetaSPlus κ (-lam) - 2 * Real.pi * N) - b * (Real.pi - thetaOfTau τ)
    (thetaSlope a κ lam < b → ∃ T : ℝ, ∀ τ ≥ T, R τ < ΘM τ) ∧
    (b < thetaSlope a κ lam → ∃ T : ℝ, ∀ τ ≥ T, ΘM τ < R τ) := by
  intro ΘM R
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  have hΘ_d := unstableSaddleOrbit_hasDerivAt hreg hx heq (mem_thetaFlow_I a E κ (-lam))
  have hΘ_top := (isSaddlesConnector_iff_tendsto_top hreg hx heq
    (mem_thetaFlow_I a E κ (-lam)) N).mp hconn
  have hdy₀_pos : 0 < thetaFieldRHS_derivTheta a E κ Real.pi
      (thetaSPlus κ (-lam) - 2 * Real.pi * N) := by
    have h1 := heq.deriv_sPlus_pos (-lam) (mem_thetaFlow_I a E κ (-lam))
    have hper := deriv_shift_periodic hreg (mem_thetaFlow_I a E κ (-lam)) Real.pi
      (thetaSPlus κ (-lam)) (-N)
    rw [show thetaSPlus κ (-lam) + 2 * Real.pi * (-N : ℤ) =
      thetaSPlus κ (-lam) - 2 * Real.pi * N by push_cast; ring] at hper
    rwa [thetaFlow_xPlus, ← hper, deriv_thetaFlow_g_theta] at h1
  obtain ⟨δ₂, hδ₂, hdy_ball⟩ := Metric.continuousAt_iff.mp
    ((continuous_thetaFieldRHS_derivTheta a E κ).continuousAt
      (x := (Real.pi, thetaSPlus κ (-lam) - 2 * Real.pi * N)))
    (thetaFieldRHS_derivTheta a E κ Real.pi (thetaSPlus κ (-lam) - 2 * Real.pi * N) / 2)
    (by linarith)
  have hR_top : Tendsto R atTop (𝓝 (thetaSPlus κ (-lam) - 2 * Real.pi * N)) := by
    have h1 : Tendsto (fun τ ↦ Real.pi - thetaOfTau τ) atTop (𝓝 0) := by
      have h0 := (tendsto_const_nhds (x := Real.pi)).sub tendsto_thetaOfTau_atTop
      rwa [sub_self] at h0
    have h2 := (tendsto_const_nhds (x := thetaSPlus κ (-lam) - 2 * Real.pi * N)).sub
      (h1.const_mul b)
    rwa [mul_zero, sub_zero] at h2
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨δ₁, hδ₁, hray⟩ := (linear_ray_gap_near_pi (a := a) (E := E) (κ := κ) (lam := lam)
      (b := b) hκ N).1 (thetaGap0_neg_of_slope_lt hκ hb)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (tendsto_thetaOfTau_atTop.eventually (Metric.ball_mem_nhds Real.pi (lt_min hδ₁ hδ₂)))
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      (hΘ_top.eventually (Metric.ball_mem_nhds (thetaSPlus κ (-lam) - 2 * Real.pi * N) hδ₂))
    obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp
      (hR_top.eventually (Metric.ball_mem_nhds (thetaSPlus κ (-lam) - 2 * Real.pi * N) hδ₂))
    refine ⟨max T₁ (max T₂ T₃), fun τ hτ ↦ ?_⟩
    have h1 := pos_of_tendsto_zero_of_deriv_neg_atTop (d := fun t ↦ ΘM t - R t)
      (d' := fun t ↦ thetaFieldRHS a E κ lam (thetaOfTau t) (ΘM t) - b * Real.sin (thetaOfTau t))
      (T := max T₁ (max T₂ T₃))
      ((continuous_iff_continuousAt.mpr fun t ↦ (hΘ_d t).continuousAt).sub
        (continuous_const.sub (continuous_const.mul
          (continuous_const.sub (continuous_iff_continuousAt.mpr fun t ↦
            (hasDerivAt_thetaOfTau t).continuousAt)))))
      (fun t ↦ by
        have hd1 : HasDerivAt R (b * Real.sin (thetaOfTau t)) t := by
          have := ((hasDerivAt_thetaOfTau t).const_sub Real.pi).const_mul b
          have := this.const_sub (thetaSPlus κ (-lam) - 2 * Real.pi * N)
          refine this.congr_deriv ?_; ring
        have hd2 := hΘ_d t
        rw [thetaFlow_g, neg_neg] at hd2
        exact hd2.sub hd1)
      (by
        have h0 := hΘ_top.sub hR_top
        rwa [sub_self] at h0)
      (fun t ht hle ↦ by
        have hθ_dist : dist (thetaOfTau t) Real.pi < min δ₁ δ₂ :=
          hT₁ t ((le_max_left _ _).trans ht)
        have hu_pos : 0 < Real.pi - thetaOfTau t := sub_pos.mpr (thetaOfTau_lt_pi t)
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (thetaOfTau_lt_pi t))] at hθ_dist
        have hray_t :
            thetaFieldRHS a E κ lam (thetaOfTau t) (R t) < b * Real.sin (thetaOfTau t) := by
          have hr := hray (Real.pi - thetaOfTau t) ⟨hu_pos, by linarith [min_le_left δ₁ δ₂]⟩
          rw [sub_sub_cancel, Real.sin_pi_sub] at hr
          exact hr
        have hdiff_y := thetaFieldRHS_sub_nonneg_of_derivTheta_pos (a := a) (E := E) (κ := κ)
          lam (thetaOfTau t) (R t) (ΘM t) (sub_nonpos.mp hle) fun ξ hξ ↦ by
            have hdξ := dist_mem_Icc_lt
              (hT₃ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht))
              (hT₂ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)) hξ
            have hp_dist : dist (thetaOfTau t, ξ)
                (Real.pi, thetaSPlus κ (-lam) - 2 * Real.pi * N) < δ₂ := by
              rw [Prod.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (thetaOfTau_lt_pi t))]
              exact max_lt (by linarith [min_le_right δ₁ δ₂]) hdξ
            have hball := hdy_ball hp_dist
            rw [Real.dist_eq, abs_lt] at hball
            linarith
        linarith) τ hτ
    linarith
  · obtain ⟨δ₁, hδ₁, hray⟩ := (linear_ray_gap_near_pi (a := a) (E := E) (κ := κ) (lam := lam)
      (b := b) hκ N).2 (thetaGap0_pos_of_lt_slope hκ hb)
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      (tendsto_thetaOfTau_atTop.eventually (Metric.ball_mem_nhds Real.pi (lt_min hδ₁ hδ₂)))
    obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
      (hΘ_top.eventually (Metric.ball_mem_nhds (thetaSPlus κ (-lam) - 2 * Real.pi * N) hδ₂))
    obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp
      (hR_top.eventually (Metric.ball_mem_nhds (thetaSPlus κ (-lam) - 2 * Real.pi * N) hδ₂))
    refine ⟨max T₁ (max T₂ T₃), fun τ hτ ↦ ?_⟩
    have h1 := neg_of_tendsto_zero_of_deriv_pos_atTop (d := fun t ↦ ΘM t - R t)
      (d' := fun t ↦ thetaFieldRHS a E κ lam (thetaOfTau t) (ΘM t) - b * Real.sin (thetaOfTau t))
      (T := max T₁ (max T₂ T₃))
      ((continuous_iff_continuousAt.mpr fun t ↦ (hΘ_d t).continuousAt).sub
        (continuous_const.sub (continuous_const.mul
          (continuous_const.sub (continuous_iff_continuousAt.mpr fun t ↦
            (hasDerivAt_thetaOfTau t).continuousAt)))))
      (fun t ↦ by
        have hd1 : HasDerivAt R (b * Real.sin (thetaOfTau t)) t := by
          have := ((hasDerivAt_thetaOfTau t).const_sub Real.pi).const_mul b
          have := this.const_sub (thetaSPlus κ (-lam) - 2 * Real.pi * N)
          refine this.congr_deriv ?_; ring
        have hd2 := hΘ_d t
        rw [thetaFlow_g, neg_neg] at hd2
        exact hd2.sub hd1)
      (by
        have h0 := hΘ_top.sub hR_top
        rwa [sub_self] at h0)
      (fun t ht hge ↦ by
        have hθ_dist : dist (thetaOfTau t) Real.pi < min δ₁ δ₂ :=
          hT₁ t ((le_max_left _ _).trans ht)
        have hu_pos : 0 < Real.pi - thetaOfTau t := sub_pos.mpr (thetaOfTau_lt_pi t)
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (thetaOfTau_lt_pi t))] at hθ_dist
        have hray_t :
            b * Real.sin (thetaOfTau t) < thetaFieldRHS a E κ lam (thetaOfTau t) (R t) := by
          have hr := hray (Real.pi - thetaOfTau t) ⟨hu_pos, by linarith [min_le_left δ₁ δ₂]⟩
          rw [sub_sub_cancel, Real.sin_pi_sub] at hr
          exact hr
        have hdiff_y := thetaFieldRHS_sub_nonneg_of_derivTheta_pos (a := a) (E := E) (κ := κ)
          lam (thetaOfTau t) (ΘM t) (R t) (sub_nonneg.mp hge) fun ξ hξ ↦ by
            have hdξ := dist_mem_Icc_lt
              (hT₂ t (((le_max_left _ _).trans (le_max_right _ _)).trans ht))
              (hT₃ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)) hξ
            have hp_dist : dist (thetaOfTau t, ξ)
                (Real.pi, thetaSPlus κ (-lam) - 2 * Real.pi * N) < δ₂ := by
              rw [Prod.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr (thetaOfTau_lt_pi t))]
              exact max_lt (by linarith [min_le_right δ₁ δ₂]) hdξ
            have hball := hdy_ball hp_dist
            rw [Real.dist_eq, abs_lt] at hball
            linarith
        linarith) τ hτ
    linarith

/-- Uniqueness of `Θ`-saddle connectors: if `W^-_λ` and `W^-_{λ'}` are both saddles connectors of
`thetaFlow` with the same winding number `N : ℤ`, then `lam = lam'`. -/
theorem unique_theta_saddle_connector {a E κ lam lam' : ℝ} (hκ : κ ≠ 0) {N : ℤ}
    (hconn : IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
      (-lam) N)
    (hconn' : IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
      (-lam') N) :
    lam = lam' := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  have hmono := thetaFlow_isMonotoneInParam a E κ
  suffices hnot_lt : ∀ l₁ l₂ : ℝ,
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-l₁) N →
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-l₂) N →
      l₁ < l₂ → False by
    rcases lt_trichotomy lam lam' with hlt | rfl | hgt
    · exact absurd hlt (hnot_lt lam lam' hconn hconn')
    · rfl
    · exact absurd hgt (hnot_lt lam' lam hconn' hconn)
  intro l₁ l₂ hc₁ hc₂ hlt
  have hsl_lt : thetaSlope a κ l₁ < thetaSlope a κ l₂ := by
    rw [thetaSlope_def, thetaSlope_def]
    split_ifs with hpos
    · exact div_lt_div_of_pos_right (by linarith) (by linarith)
    · have hneg : κ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hκ
      exact div_lt_div_of_pos_right (by linarith) (by linarith)
  set b : ℝ := (thetaSlope a κ l₁ + thetaSlope a κ l₂) / 2
  obtain ⟨T₁, hT₁⟩ := (connector_atTop_slope_bounds (a := a) (E := E) (κ := κ) (lam := l₁)
    (b := b) hκ hc₁).1 (by dsimp [b]; linarith)
  obtain ⟨T₂, hT₂⟩ := (connector_atTop_slope_bounds (a := a) (E := E) (κ := κ) (lam := l₂)
    (b := b) hκ hc₂).2 (by dsimp [b]; linarith)
  set T : ℝ := max T₁ T₂
  have h1 := hT₁ T (le_max_left _ _)
  have h2 := hT₂ T (le_max_right _ _)
  rw [thetaSPlus_def κ (-l₁)] at h1
  rw [thetaSPlus_def κ (-l₂)] at h2
  have hanti := antitoneOn_unstableSaddleOrbit hreg hx heq hmono T
    (mem_thetaFlow_I a E κ (-l₂)) (mem_thetaFlow_I a E κ (-l₁)) (by linarith)
  linarith

/-! ### 2. Barrier Helpers and Explicit `E = 1` Solutions (Proposition 3.9) -/

/-- Forward lower linear barrier bound on the `τ → +∞` limit of `unstableSaddleOrbit` for
`thetaFlow`. -/
lemma limUnder_ge_of_linear_lower_barrier {a E κ lam b c L_top : ℝ}
    (ha : 0 < a) (hκ : κ ≠ 0) (hb : b < thetaSlope a κ lam)
    (hc_bot : c = thetaSMinus κ (-lam))
    (hL_top : Tendsto (fun τ ↦ c + b * thetaOfTau τ) atTop (𝓝 L_top))
    (hbar : ∀ θ ∈ Set.Ioo 0 Real.pi,
      b * Real.sin θ < thetaFieldRHS a E κ lam θ (c + b * θ)) :
    L_top ≤ Filter.limUnder atTop
      (unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam)) := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ
  let ΘM := unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam)
  let L : ℝ → ℝ := fun τ ↦ c + b * thetaOfTau τ
  have hL_deriv : ∀ τ : ℝ, HasDerivAt L (b * Real.sin (thetaOfTau τ)) τ := fun τ ↦ by
    simpa [L] using ((hasDerivAt_thetaOfTau τ).const_mul b).const_add c
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun τ ↦ (hL_deriv τ).continuousAt
  have hΘ_deriv : ∀ τ : ℝ, HasDerivAt ΘM ((thetaFlow a E κ).g (-lam) (thetaOfTau τ) (ΘM τ)) τ :=
    unstableSaddleOrbit_hasDerivAt hreg hx heq (mem_thetaFlow_I a E κ (-lam))
  have hΘ_cont : Continuous ΘM := continuous_iff_continuousAt.mpr fun τ ↦ (hΘ_deriv τ).continuousAt
  obtain ⟨T₀, hT₀⟩ := linear_lt_unstableSaddleOrbit_atBot (a := a) (E := E) (κ := κ) (lam := lam)
    (b := b) hκ hb
  have hlt_all : ∀ τ : ℝ, L τ < ΘM τ := by
    intro τ
    by_cases hτ : τ ≤ T₀
    · dsimp only [L, ΘM]; rw [hc_bot]; exact hT₀ τ hτ
    · refine barrier_lt_of_deriv_gt (not_le.mp hτ).le hΘ_cont.continuousOn hL_cont.continuousOn
        (fun t _ ↦ hΘ_deriv t) (fun t _ ↦ hL_deriv t) (fun t _ heq_t ↦ ?_) ?_
      · rw [heq_t, thetaFlow_g, neg_neg]
        exact hbar (thetaOfTau t) (thetaOfTau_mem_Ioo t)
      · dsimp only [L, ΘM]; rw [hc_bot]; exact hT₀ T₀ le_rfl
  obtain ⟨hΘ_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hx heq hhet
    (mem_thetaFlow_I a E κ (-lam))
  exact le_of_tendsto_of_tendsto hL_top hΘ_top (Eventually.of_forall fun τ ↦ (hlt_all τ).le)

/-- Forward upper linear barrier bound on the `τ → +∞` limit of `unstableSaddleOrbit` for
`thetaFlow`. -/
lemma limUnder_le_of_linear_upper_barrier {a E κ lam b c L_top : ℝ}
    (ha : 0 < a) (hκ : κ ≠ 0) (hb : thetaSlope a κ lam < b)
    (hc_bot : c = thetaSMinus κ (-lam))
    (hL_top : Tendsto (fun τ ↦ c + b * thetaOfTau τ) atTop (𝓝 L_top))
    (hbar : ∀ θ ∈ Set.Ioo 0 Real.pi,
      thetaFieldRHS a E κ lam θ (c + b * θ) < b * Real.sin θ) :
    Filter.limUnder atTop
      (unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam)) ≤ L_top := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ
  let ΘM := unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-lam)
  let L : ℝ → ℝ := fun τ ↦ c + b * thetaOfTau τ
  have hL_deriv : ∀ τ : ℝ, HasDerivAt L (b * Real.sin (thetaOfTau τ)) τ := fun τ ↦ by
    simpa [L] using ((hasDerivAt_thetaOfTau τ).const_mul b).const_add c
  have hL_cont : Continuous L := continuous_iff_continuousAt.mpr fun τ ↦ (hL_deriv τ).continuousAt
  have hΘ_deriv : ∀ τ : ℝ, HasDerivAt ΘM ((thetaFlow a E κ).g (-lam) (thetaOfTau τ) (ΘM τ)) τ :=
    unstableSaddleOrbit_hasDerivAt hreg hx heq (mem_thetaFlow_I a E κ (-lam))
  have hΘ_cont : Continuous ΘM := continuous_iff_continuousAt.mpr fun τ ↦ (hΘ_deriv τ).continuousAt
  obtain ⟨T₀, hT₀⟩ := unstableSaddleOrbit_lt_linear_atBot (a := a) (E := E) (κ := κ) (lam := lam)
    (b := b) hκ hb
  have hlt_all : ∀ τ : ℝ, ΘM τ < L τ := by
    intro τ
    by_cases hτ : τ ≤ T₀
    · dsimp only [L, ΘM]; rw [hc_bot]; exact hT₀ τ hτ
    · refine barrier_gt_of_deriv_lt (not_le.mp hτ).le hΘ_cont.continuousOn hL_cont.continuousOn
        (fun t _ ↦ hΘ_deriv t) (fun t _ ↦ hL_deriv t) (fun t _ heq_t ↦ ?_) ?_
      · rw [heq_t, thetaFlow_g, neg_neg]
        exact hbar (thetaOfTau t) (thetaOfTau_mem_Ioo t)
      · dsimp only [L, ΘM]; rw [hc_bot]; exact hT₀ T₀ le_rfl
  obtain ⟨hΘ_top, _⟩ := unstableSaddleOrbit_tendsto_top hreg hx heq hhet
    (mem_thetaFlow_I a E κ (-lam))
  exact le_of_tendsto_of_tendsto hΘ_top hL_top (Eventually.of_forall fun τ ↦ (hlt_all τ).le)

/-- Strict winding-number step via connector uniqueness: if for every `l < B` the `τ → +∞` limit of
`Θ^-_l` lies strictly below `n^+ - 2π M`, then `M + 1 ≤ w_{-lam}` for every `lam < B`. -/
lemma windingNumber_ge_succ_of_limUnder_lt_nPlus {a E κ lam B : ℝ}
    (ha : 0 < a) (hκ : κ ≠ 0) (M : ℤ) (hlam : lam < B)
    (hlim : ∀ l < B,
      Filter.limUnder atTop
        (unstableSaddleOrbit (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (-l)) <
      thetaNPlus κ (-l) - 2 * Real.pi * M) :
    M + 1 ≤ windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  have hmono := thetaFlow_isMonotoneInParam a E κ
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ
  have hge_of_lt : ∀ l < B,
      M ≤ windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-l) :=
    fun l hl ↦ (le_windingNumber_iff hreg hx heq hhet (mem_thetaFlow_I a E κ (-l)) M).mpr
      (hlim l hl).le
  have hconn_of_eq : ∀ l < B,
      windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-l) = M →
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-l) M := by
    intro l hl hwl
    obtain ⟨hlim_top, hN_lim | hS_lim⟩ :=
      unstableSaddleOrbit_tendsto_top hreg hx heq hhet (mem_thetaFlow_I a E κ (-l))
    · exfalso
      have hlt_n := hlim l hl
      rw [windingNumber_def] at hwl
      rw [hN_lim, hwl] at hlt_n
      exact lt_irrefl _ hlt_n
    · refine (isSaddlesConnector_iff_tendsto_top hreg hx heq
        (mem_thetaFlow_I a E κ (-l)) M).mpr ?_
      rw [windingNumber_def] at hwl
      rwa [← hwl, ← hS_lim]
  have hge := hge_of_lt lam hlam
  suffices hne :
      windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) ≠ M by
    omega
  intro hwM
  set lam' : ℝ := (lam + B) / 2
  have hlam_lt : lam < lam' := by dsimp [lam']; linarith
  have hlam'_lt : lam' < B := by dsimp [lam']; linarith
  have hge' := hge_of_lt lam' hlam'_lt
  have hmon := windingNumber_monotoneOn hreg hx heq hmono hhet
    (mem_thetaFlow_I a E κ (-lam')) (mem_thetaFlow_I a E κ (-lam)) (by linarith)
  have hwM' :
      windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam') = M := by
    omega
  have heq_lams := unique_theta_saddle_connector hκ
    (hconn_of_eq lam hlam hwM) (hconn_of_eq lam' hlam'_lt hwM')
  linarith

/-- Subadditivity bound `|sin(k θ)| ≤ k |sin θ|` for natural multiples `k : ℕ`. -/
lemma abs_sin_nat_mul_le (k : ℕ) (θ : ℝ) :
    |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * |Real.sin θ| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have harg : (((k + 1 : ℕ) : ℝ)) * θ = (k : ℝ) * θ + θ := by push_cast; ring
    rw [harg, Real.sin_add]
    calc
      |Real.sin ((k : ℝ) * θ) * Real.cos θ + Real.cos ((k : ℝ) * θ) * Real.sin θ|
          ≤ |Real.sin ((k : ℝ) * θ) * Real.cos θ| + |Real.cos ((k : ℝ) * θ) * Real.sin θ| :=
            abs_add_le _ _
      _ = |Real.sin ((k : ℝ) * θ)| * |Real.cos θ| + |Real.cos ((k : ℝ) * θ)| * |Real.sin θ| := by
            rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((k : ℝ) * θ)| * 1 + 1 * |Real.sin θ| :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _))
      _ ≤ (k : ℝ) * |Real.sin θ| + |Real.sin θ| := by linarith
      _ = (((k + 1 : ℕ) : ℝ)) * |Real.sin θ| := by push_cast; ring

/-- Uniform bound on the `a`-dependent trigonometric terms of `thetaFieldRHS` over `(0, π) × ℝ`
when `0 < a` and `E ∈ [0, 1]`. -/
lemma abs_thetaFieldRHS_osc_le {a E θ : ℝ} (ha : 0 < a) (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (α : ℝ) :
    |-2 * a * Real.sin θ * Real.cos θ * Real.cos α +
      2 * a * E * Real.sin θ ^ 2 * Real.sin α| ≤ 4 * a * Real.sin θ := by
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have h1 : |-2 * a * Real.sin θ * Real.cos θ * Real.cos α| ≤ 2 * a * Real.sin θ := by
    rw [show -2 * a * Real.sin θ * Real.cos θ * Real.cos α =
        -(2 * a * Real.sin θ * Real.cos θ * Real.cos α) by ring,
      abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2 * a),
      abs_of_pos hsin_pos]
    calc
      2 * a * Real.sin θ * |Real.cos θ| * |Real.cos α|
          ≤ 2 * a * Real.sin θ * 1 * 1 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (by nlinarith))
              (Real.abs_cos_le_one α) (abs_nonneg _) (by nlinarith)
      _ = 2 * a * Real.sin θ := by ring
  have h2 : |2 * a * E * Real.sin θ ^ 2 * Real.sin α| ≤ 2 * a * Real.sin θ := by
    rw [sq, ← mul_assoc, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by linarith : 0 < 2 * a), abs_of_nonneg hE.1, abs_of_pos hsin_pos]
    calc
      2 * a * E * Real.sin θ * Real.sin θ * |Real.sin α|
          ≤ 2 * a * 1 * Real.sin θ * 1 * 1 :=
            mul_le_mul
              (mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hE.2 (by linarith)) hsin_pos.le)
                (Real.sin_le_one θ) hsin_pos.le (by nlinarith))
              (Real.abs_sin_le_one α) (abs_nonneg _) (by nlinarith)
      _ = 2 * a * Real.sin θ := by ring
  calc
    |-2 * a * Real.sin θ * Real.cos θ * Real.cos α +
        2 * a * E * Real.sin θ ^ 2 * Real.sin α|
        ≤ |-2 * a * Real.sin θ * Real.cos θ * Real.cos α| +
            |2 * a * E * Real.sin θ ^ 2 * Real.sin α| := abs_add_le _ _
    _ ≤ 2 * a * Real.sin θ + 2 * a * Real.sin θ := add_le_add h1 h2
    _ = 4 * a * Real.sin θ := by ring

/-- Explicit linear trajectory at `E = 1` and `λ = -1/2 - κ + a`: `Θ(τ) = -θ(τ)` solves the
`Θ`-system. -/
theorem sol_for_E_one_theta_pos (a κ : ℝ) (τ : ℝ) :
    HasDerivAt (fun t ↦ -thetaOfTau t)
      (thetaFieldRHS a 1 κ (-1 / 2 - κ + a) (thetaOfTau τ) (-thetaOfTau τ)) τ := by
  refine (hasDerivAt_thetaOfTau τ).neg.congr_deriv ?_
  have hcs := Real.sin_sq_add_cos_sq (thetaOfTau τ)
  rw [thetaFieldRHS_def, Real.cos_neg, Real.sin_neg]
  linear_combination 2 * a * Real.sin (thetaOfTau τ) * hcs

/-- Explicit linear trajectory at `E = 1` and `λ = -1/2 + κ - a`: `Θ(τ) = -θ(τ) + π` solves the
`Θ`-system. -/
theorem sol_for_E_one_theta_neg (a κ : ℝ) (τ : ℝ) :
    HasDerivAt (fun t ↦ -thetaOfTau t + Real.pi)
      (thetaFieldRHS a 1 κ (-1 / 2 + κ - a) (thetaOfTau τ) (-thetaOfTau τ + Real.pi)) τ := by
  have hd : HasDerivAt (fun t ↦ -thetaOfTau t + Real.pi) (-Real.sin (thetaOfTau τ)) τ := by
    simpa using (hasDerivAt_thetaOfTau τ).neg.add_const Real.pi
  refine hd.congr_deriv ?_
  have hcs := Real.sin_sq_add_cos_sq (thetaOfTau τ)
  have hcos : Real.cos (-thetaOfTau τ + Real.pi) = -Real.cos (thetaOfTau τ) := by
    rw [show -thetaOfTau τ + Real.pi = -(thetaOfTau τ) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_neg]
  have hsin : Real.sin (-thetaOfTau τ + Real.pi) = Real.sin (thetaOfTau τ) := by
    rw [show -thetaOfTau τ + Real.pi = -(thetaOfTau τ) + Real.pi by ring,
      Real.sin_add_pi, Real.sin_neg, neg_neg]
  rw [thetaFieldRHS_def, hcos, hsin]
  linear_combination -2 * a * Real.sin (thetaOfTau τ) * hcs

/-! ### 3. Nonnegative Winding Numbers (`N : ℕ`, Propositions 3.10–3.11 & Theorem 3.12) -/

/-- Upper winding bound for `κ > 0`: if `λ > -1/2 - κ + a`, then `w_{-λ} ≤ 0`. -/
theorem theta_winding_le_zero_pos {a E κ lam : ℝ} (ha : 0 < a) (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (hlam : -1 / 2 - κ + a < lam) :
    windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) ≤ 0 := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ.ne'
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ.ne'
  rw [windingNumber_le_iff hreg hx heq hhet (mem_thetaFlow_I a E κ (-lam)) 0]
  have hsp : thetaSPlus κ (-lam) - 2 * Real.pi * (0 : ℤ) = (0 : ℝ) + (-1 : ℝ) * Real.pi := by
    rw [thetaSPlus_pos hκ]; ring
  rw [hsp]
  refine limUnder_ge_of_linear_lower_barrier (a := a) (E := E) (κ := κ) (lam := lam)
    (c := 0) (b := -1) (L_top := (0 : ℝ) + (-1 : ℝ) * Real.pi) ha hκ.ne' ?_
    (thetaSMinus_pos hκ (-lam)).symm
    ((tendsto_const_nhds (x := (0 : ℝ))).add (tendsto_thetaOfTau_atTop.const_mul (-1)))
    (fun θ hθ ↦ ?_)
  · rw [thetaSlope_pos a hκ]
    have h1 : 0 < 1 / 2 + κ := by linarith
    rw [lt_div_iff₀ h1]
    linarith
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hcs := Real.sin_sq_add_cos_sq θ
    have hid : thetaFieldRHS a E κ lam θ (0 + -1 * θ) - -1 * Real.sin θ =
        2 * a * (1 - E) * Real.sin θ ^ 3 + 2 * (lam - (-1 / 2 - κ + a)) * Real.sin θ := by
      rw [thetaFieldRHS_def, zero_add, neg_one_mul, Real.cos_neg, Real.sin_neg]
      linear_combination -2 * a * Real.sin θ * hcs
    rw [← sub_pos, hid]
    have h1 : 0 ≤ 2 * a * (1 - E) * Real.sin θ ^ 3 :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith [hE.2])) (pow_nonneg hsin_pos.le 3)
    have h2 : 0 < 2 * (lam - (-1 / 2 - κ + a)) * Real.sin θ := by nlinarith
    linarith

/-- Upper winding bound for `κ < 0` under the repaired threshold `λ > -1/2 + κ`:
`w_{-λ} ≤ 0`. -/
theorem theta_winding_le_zero_neg {a E κ lam : ℝ} (ha : 0 < a) (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (hκ : κ < 0) (hlam : -1 / 2 + κ < lam) :
    windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) ≤ 0 := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ.ne
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ.ne
  rw [windingNumber_le_iff hreg hx heq hhet (mem_thetaFlow_I a E κ (-lam)) 0]
  have hsp : thetaSPlus κ (-lam) - 2 * Real.pi * (0 : ℤ) = Real.pi + (-1 : ℝ) * Real.pi := by
    rw [thetaSPlus_neg hκ]; ring
  rw [hsp]
  refine limUnder_ge_of_linear_lower_barrier (a := a) (E := E) (κ := κ) (lam := lam)
    (c := Real.pi) (b := -1) (L_top := Real.pi + (-1 : ℝ) * Real.pi) ha hκ.ne ?_
    (thetaSMinus_neg hκ (-lam)).symm
    ((tendsto_const_nhds (x := Real.pi)).add (tendsto_thetaOfTau_atTop.const_mul (-1)))
    (fun θ hθ ↦ ?_)
  · rw [thetaSlope_neg a hκ]
    have h1 : 0 < 1 / 2 - κ := by linarith
    rw [lt_div_iff₀ h1]
    linarith
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hid : thetaFieldRHS a E κ lam θ (Real.pi + -1 * θ) - -1 * Real.sin θ =
        2 * a * Real.sin θ * (Real.cos θ ^ 2 + E * Real.sin θ ^ 2) +
          2 * (lam + 1 / 2 - κ) * Real.sin θ := by
      rw [thetaFieldRHS_def, neg_one_mul, sin_pi_add_eq, cos_pi_add_eq,
        Real.sin_neg, Real.cos_neg]
      ring
    rw [← sub_pos, hid]
    have h1 : 0 ≤ 2 * a * Real.sin θ * (Real.cos θ ^ 2 + E * Real.sin θ ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) hsin_pos.le)
        (add_nonneg (sq_nonneg _) (mul_nonneg hE.1 (sq_nonneg _)))
    have h2 : 0 < 2 * (lam + 1 / 2 - κ) * Real.sin θ := by nlinarith
    linarith

/-- Lower winding bound for `κ > 0` and `N : ℕ`: if `λ < -(2N + 1)(1/2 + κ) - 2a`, then
`w_{-λ} ≥ N + 1`. -/
theorem theta_winding_ge_succ_pos {a E κ lam : ℝ} (ha : 0 < a) (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (hκ : 0 < κ) (N : ℕ) (hlam : lam < -(2 * (N : ℝ) + 1) * (1 / 2 + κ) - 2 * a) :
    (N : ℤ) + 1 ≤
      windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) := by
  refine windingNumber_ge_succ_of_limUnder_lt_nPlus ha hκ.ne' N hlam fun l hl ↦ ?_
  let k : ℕ := 2 * N + 1
  have hk_real : (k : ℝ) = 2 * (N : ℝ) + 1 := by dsimp [k]; push_cast; ring
  have hl' : l < -(k : ℝ) * (1 / 2 + κ) - 2 * a := by rw [hk_real]; exact hl
  have hlim_le := limUnder_le_of_linear_upper_barrier (a := a) (E := E) (κ := κ) (lam := l)
    (c := 0) (b := -(k : ℝ)) (L_top := (0 : ℝ) + -(k : ℝ) * Real.pi) ha hκ.ne'
    (by
      rw [thetaSlope_pos a hκ]
      have h1 : 0 < 1 / 2 + κ := by linarith
      rw [div_lt_iff₀ h1]
      linarith)
    (thetaSMinus_pos hκ (-l)).symm
    ((tendsto_const_nhds (x := (0 : ℝ))).add (tendsto_thetaOfTau_atTop.const_mul (-(k : ℝ))))
    (fun θ hθ ↦ ?_)
  · rw [thetaNPlus_pos hκ]
    have hL_eq : (0 : ℝ) + -(k : ℝ) * Real.pi = -Real.pi - 2 * Real.pi * ((N : ℤ) : ℝ) := by
      push_cast; rw [hk_real]; ring
    linarith [Real.pi_pos]
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hosc := (abs_le.mp (abs_thetaFieldRHS_osc_le ha hE hθ (-(k : ℝ) * θ))).2
    have hsin_k : |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * Real.sin θ := by
      simpa [abs_of_pos hsin_pos] using abs_sin_nat_mul_le k θ
    have hκ_term : -(2 * κ * ((k : ℝ) * Real.sin θ)) ≤ 2 * κ * Real.sin (-(k : ℝ) * θ) := by
      rw [show -(k : ℝ) * θ = -((k : ℝ) * θ) by ring, Real.sin_neg]
      nlinarith [(abs_le.mp hsin_k).2]
    have hl_term : 2 * l * Real.sin θ < (-(k : ℝ) * (1 + 2 * κ) - 4 * a) * Real.sin θ :=
      mul_lt_mul_of_pos_right (by linarith) hsin_pos
    rw [zero_add, thetaFieldRHS_def]
    linarith

/-- Lower winding bound for `κ < 0` and `N : ℕ`: if `λ < -(2N + 1)(1/2 - κ) - 2a`, then
`w_{-λ} ≥ N + 1`. -/
theorem theta_winding_ge_succ_neg {a E κ lam : ℝ} (ha : 0 < a) (hE : E ∈ Set.Icc (0 : ℝ) 1)
    (hκ : κ < 0) (N : ℕ) (hlam : lam < -(2 * (N : ℝ) + 1) * (1 / 2 - κ) - 2 * a) :
    (N : ℤ) + 1 ≤
      windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) (-lam) := by
  refine windingNumber_ge_succ_of_limUnder_lt_nPlus ha hκ.ne N hlam fun l hl ↦ ?_
  let k : ℕ := 2 * N + 1
  have hk_real : (k : ℝ) = 2 * (N : ℝ) + 1 := by dsimp [k]; push_cast; ring
  have hl' : l < -(k : ℝ) * (1 / 2 - κ) - 2 * a := by rw [hk_real]; exact hl
  have hlim_le := limUnder_le_of_linear_upper_barrier (a := a) (E := E) (κ := κ) (lam := l)
    (c := Real.pi) (b := -(k : ℝ)) (L_top := Real.pi + -(k : ℝ) * Real.pi) ha hκ.ne
    (by
      rw [thetaSlope_neg a hκ]
      have h1 : 0 < 1 / 2 - κ := by linarith
      rw [div_lt_iff₀ h1]
      linarith)
    (thetaSMinus_neg hκ (-l)).symm
    ((tendsto_const_nhds (x := Real.pi)).add (tendsto_thetaOfTau_atTop.const_mul (-(k : ℝ))))
    (fun θ hθ ↦ ?_)
  · rw [thetaNPlus_neg hκ]
    have hL_eq : Real.pi + -(k : ℝ) * Real.pi = -2 * Real.pi * ((N : ℤ) : ℝ) := by
      push_cast; rw [hk_real]; ring
    linarith [Real.pi_pos]
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    have hosc := (abs_le.mp (abs_thetaFieldRHS_osc_le ha hE hθ (Real.pi + -(k : ℝ) * θ))).2
    have hsin_k : |Real.sin ((k : ℝ) * θ)| ≤ (k : ℝ) * Real.sin θ := by
      simpa [abs_of_pos hsin_pos] using abs_sin_nat_mul_le k θ
    have hκ_term : 2 * κ * ((k : ℝ) * Real.sin θ) ≤
        2 * κ * Real.sin (Real.pi + -(k : ℝ) * θ) := by
      rw [sin_pi_add_eq, show -(k : ℝ) * θ = -((k : ℝ) * θ) by ring, Real.sin_neg, neg_neg]
      nlinarith [(abs_le.mp hsin_k).2]
    have hl_term : 2 * l * Real.sin θ < (-(k : ℝ) * (1 - 2 * κ) - 4 * a) * Real.sin θ :=
      mul_lt_mul_of_pos_right (by linarith) hsin_pos
    rw [thetaFieldRHS_def]
    nlinarith

/-- Existence, uniqueness, monotonicity, and spectral-interval bounds for `Θ`-saddle connectors
with nonnegative winding number `N : ℕ` (with the repaired lower bound `1/2 - κ ≤ -λ_N` when
`κ < 0`). -/
theorem exists_unique_theta_connector_nonneg {a E κ : ℝ} (ha : 0 < a)
    (hE : E ∈ Set.Icc (0 : ℝ) 1) (hκ : κ ≠ 0) :
    (∀ N : ℕ, ∃! lam_N : ℝ,
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
        (-lam_N) N) ∧
    (∀ (N : ℕ) {lam_N : ℝ},
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-lam_N) N →
      (0 < κ → 1 / 2 + κ - a ≤ -lam_N ∧ -lam_N ≤ (2 * (N : ℝ) + 1) * (1 / 2 + κ) + 2 * a) ∧
      (κ < 0 → 1 / 2 - κ ≤ -lam_N ∧ -lam_N ≤ (2 * (N : ℝ) + 1) * (1 / 2 - κ) + 2 * a)) ∧
    (∀ (N : ℕ) {lam_N lam_succ : ℝ},
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ) (-lam_N) N →
      IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
        (-lam_succ) ((N : ℤ) + 1) →
      lam_succ ≤ lam_N) := by
  have hreg := thetaFlow_isCylinderReg a E κ
  have hflow := thetaFlow_hasRightwardFlow a E κ
  have hx := thetaOfTau_isBaseFlow a E κ
  have heq := thetaFlow_hasCylinderEquilibria a E hκ
  have hmono := thetaFlow_isMonotoneInParam a E κ
  have hhet := thetaFlow_isHeteroclinic (E := E) ha hκ
  have hex_eps : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ lam_ε : ℝ,
        IsSaddlesConnector (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaSPlus κ)
          (-lam_ε) N ∧
        (0 < κ → 1 / 2 + κ - a - ε ≤ -lam_ε ∧
          -lam_ε ≤ (2 * (N : ℝ) + 1) * (1 / 2 + κ) + 2 * a + ε) ∧
        (κ < 0 → 1 / 2 - κ - ε ≤ -lam_ε ∧
          -lam_ε ≤ (2 * (N : ℝ) + 1) * (1 / 2 - κ) + 2 * a + ε) := by
    intro N ε hε
    rcases hκ.lt_or_gt with hneg | hpos
    · set muL : ℝ := 1 / 2 - κ - ε
      set muR : ℝ := (2 * (N : ℝ) + 1) * (1 / 2 - κ) + 2 * a + ε
      have hmu_lt : muL < muR := by
        dsimp [muL, muR]
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith
      have hwL :
          windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) muL ≤ N := by
        have h1 := theta_winding_le_zero_neg (a := a) (E := E) (κ := κ) (lam := -muL) ha hE hneg
          (by dsimp [muL]; linarith)
        rw [neg_neg] at h1
        have hN_nn : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
        omega
      have hwR : (N : ℤ) + 1 ≤
          windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) muR := by
        have h1 := theta_winding_ge_succ_neg (a := a) (E := E) (κ := κ) (lam := -muR) ha hE hneg N
          (by dsimp [muR]; linarith)
        rwa [neg_neg] at h1
      obtain ⟨μ, hμ_mem, hconn, _⟩ := prop_saddles_conn hreg hflow hx heq hmono hhet N
        (mem_thetaFlow_I a E κ muL) (mem_thetaFlow_I a E κ muR) hmu_lt hwL hwR
      refine ⟨-μ, by simpa using hconn, fun hp ↦ absurd hp (not_lt.mpr hneg.le), fun _ ↦ ?_⟩
      rw [neg_neg]
      exact ⟨hμ_mem.1, hμ_mem.2.le⟩
    · set muL : ℝ := 1 / 2 + κ - a - ε
      set muR : ℝ := (2 * (N : ℝ) + 1) * (1 / 2 + κ) + 2 * a + ε
      have hmu_lt : muL < muR := by
        dsimp [muL, muR]
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith
      have hwL :
          windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) muL ≤ N := by
        have h1 := theta_winding_le_zero_pos (a := a) (E := E) (κ := κ) (lam := -muL) ha hE hpos
          (by dsimp [muL]; linarith)
        rw [neg_neg] at h1
        have hN_nn : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
        omega
      have hwR : (N : ℤ) + 1 ≤
          windingNumber (thetaFlow a E κ) thetaOfTau (thetaSMinus κ) (thetaY0 κ) muR := by
        have h1 := theta_winding_ge_succ_pos (a := a) (E := E) (κ := κ) (lam := -muR) ha hE hpos N
          (by dsimp [muR]; linarith)
        rwa [neg_neg] at h1
      obtain ⟨μ, hμ_mem, hconn, _⟩ := prop_saddles_conn hreg hflow hx heq hmono hhet N
        (mem_thetaFlow_I a E κ muL) (mem_thetaFlow_I a E κ muR) hmu_lt hwL hwR
      refine ⟨-μ, by simpa using hconn, fun _ ↦ ?_, fun hn ↦ absurd hn (not_lt.mpr hpos.le)⟩
      rw [neg_neg]
      exact ⟨hμ_mem.1, hμ_mem.2.le⟩
  refine ⟨?_, ?_, ?_⟩
  · intro N
    obtain ⟨lam₁, hconn₁, _, _⟩ := hex_eps N 1 one_pos
    exact ⟨lam₁, hconn₁, fun lam' hconn' ↦ unique_theta_saddle_connector hκ hconn' hconn₁⟩
  · intro N lam_N hconn
    refine ⟨fun hpos ↦ ⟨?_, ?_⟩, fun hneg ↦ ⟨?_, ?_⟩⟩
    · by_contra hnot
      obtain ⟨l, hc, hb, _⟩ := hex_eps N ((1 / 2 + κ - a - -lam_N) / 2) (by linarith)
      linarith [(hb hpos).1, unique_theta_saddle_connector hκ hconn hc]
    · by_contra hnot
      obtain ⟨l, hc, hb, _⟩ :=
        hex_eps N ((-lam_N - ((2 * (N : ℝ) + 1) * (1 / 2 + κ) + 2 * a)) / 2) (by linarith)
      linarith [(hb hpos).2, unique_theta_saddle_connector hκ hconn hc]
    · by_contra hnot
      obtain ⟨l, hc, _, hb⟩ := hex_eps N ((1 / 2 - κ - -lam_N) / 2) (by linarith)
      linarith [(hb hneg).1, unique_theta_saddle_connector hκ hconn hc]
    · by_contra hnot
      obtain ⟨l, hc, _, hb⟩ :=
        hex_eps N ((-lam_N - ((2 * (N : ℝ) + 1) * (1 / 2 - κ) + 2 * a)) / 2) (by linarith)
      linarith [(hb hneg).2, unique_theta_saddle_connector hκ hconn hc]
  · intro N lam_N lam_succ hconnN hconnS
    have hwN := isSaddlesConnector_windingNumber_of_tendsto hreg hx heq
      (mem_thetaFlow_I a E κ (-lam_N)) hconnN
    have hwS := isSaddlesConnector_windingNumber_of_tendsto hreg hx heq
      (mem_thetaFlow_I a E κ (-lam_succ)) hconnS
    by_contra hnot
    have hmon := windingNumber_monotoneOn hreg hx heq hmono hhet
      (mem_thetaFlow_I a E κ (-lam_succ)) (mem_thetaFlow_I a E κ (-lam_N)) (by linarith)
    omega

end

end Papers.arxiv_2112_00073
