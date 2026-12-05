module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10537.ForwardCharacteristicDefs

import Mathlib.Topology.Order.LeftRight

/-!
# Right-Derivative Slope Limits along Monotone-Triangle Curves

Establishes the five regime slope limits and right-derivative equation
`HasDerivWithinAt X (velocity ... (X t) t) (Set.Ici t) t` for nonnegative curves with monotone
characteristic triangles (`arXiv:2104.10537v1`, Lemma `` (i)--(v)):
- `tendsto_slope_of_init_lt` (`F < G` with `0 < X t`),
- `tendsto_slope_of_bdry_lt` (`G < F` with `0 < X t`),
- `tendsto_slope_of_eq_of_ne_of_eventually_pos` / `tendsto_slope_of_eq_of_ne` (`F = G`,
  `(yMax, tauMax) ≠ (0, 0)`),
- `tendsto_slope_of_eq_of_zero` (`F = G` inside a rarefaction from the origin),
- `tendsto_slope_zero_of_init_lt` (`X t = 0`, `F(0, t) < G(0, t)`),
- `hasDerivWithinAt_velocity_of_monotoneOn_charTriangle`, `IsForwardCharCurve.hasDerivWithinAt`.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology NNReal

namespace Papers.arxiv_2104_10537

section CurveSlopes

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))
include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd

/-- Continuity of `X`, `F(X ·, ·)`, and `G(X ·, ·)` along a monotone-triangle curve on `[t, T]`. -/
theorem curve_nhdsGT_common {X : ℝ → ℝ} {t T : ℝ} (ht : 0 < t) (htT : t < T)
    (hX_nn : ∀ s ∈ Set.Icc t T, 0 ≤ X s)
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T)) :
    ContinuousOn X (Set.Icc t T) ∧ ContinuousWithinAt X (Set.Ici t) t ∧
      ContinuousWithinAt (fun s ↦ initPotential ρ₀ u₀ (X s) s) (Set.Icc t T) t ∧
      ContinuousWithinAt (fun s ↦ bdryPotential ρ_b u_b (X s) s) (Set.Icc t T) t ∧
      Tendsto (fun s ↦ (X s, s)) (𝓝[>] t) (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (X t, t)) := by
  obtain ⟨_, hK⟩ := exists_lipschitzOnWith_of_monotoneOn_charTriangle hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
    (fun s (hs : s ∈ Set.Icc t T) ↦ ht.trans_le hs.1) hX_nn hmono
  have hX_cont : ContinuousOn X (Set.Icc t T) := hK.continuousOn
  have hX_cwa : ContinuousWithinAt X (Set.Ici t) t :=
    (hX_cont t ⟨le_rfl, htT.le⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE htT) Set.Ico_subset_Icc_self)
  refine ⟨hX_cont, hX_cwa, ContinuousAt.comp_continuousWithinAt
      (g := fun p : ℝ × ℝ ↦ initPotential ρ₀ u₀ p.1 p.2) (f := fun s ↦ (X s, s))
      (continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).continuousAt
      ((hX_cont t ⟨le_rfl, htT.le⟩).prodMk continuousWithinAt_id),
    (ContinuousOn.comp (g := fun p : ℝ × ℝ ↦ bdryPotential ρ_b u_b p.1 p.2) (f := fun s ↦ (X s, s))
      (continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd)
      (hX_cont.prodMk continuousOn_id) fun s hs ↦ ⟨hX_nn s hs, (ht.trans_le hs.1).le⟩)
      t ⟨le_rfl, htT.le⟩,
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hX_cwa.tendsto.mono_left (nhdsWithin_mono t Set.Ioi_subset_Ici_self)).prodMk_nhds
        (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT htT] with s hs
  exact ⟨hX_nn s ⟨hs.1.le, hs.2⟩, (ht.trans hs.1).le⟩

omit hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
private lemma init_shock_step {x₁ t₁ x₂ t₂ y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂)
    (h1 : initPotentialFun ρ₀ u₀ y₁ x₁ t₁ = initPotential ρ₀ u₀ x₁ t₁)
    (h2 : initPotentialFun ρ₀ u₀ y₂ x₂ t₂ = initPotential ρ₀ u₀ x₂ t₂) :
    (t₂ - t₁) * (∫ η in y₁..y₂, u₀ η * ρ₀ η) ≤ (x₂ - x₁) * (∫ η in y₁..y₂, ρ₀ η) := by
  have hs {y : ℝ} (hy : 0 ≤ y) := initPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy
  have ht {y : ℝ} (hy : 0 ≤ y) := initPotentialFun_sub_time hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy
  have hu := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₂)
    (intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy₁)
  have hρ := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy₂)
    (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy₁)
  dsimp only [Pi.mul_apply] at hu
  have hm1 : (t₂ - t₁) * ∫ η in y₁..y₂, u₀ η * ρ₀ η =
      (t₂ - t₁) * (∫ η in (0 : ℝ)..y₂, u₀ η * ρ₀ η) -
        (t₂ - t₁) * (∫ η in (0 : ℝ)..y₁, u₀ η * ρ₀ η) := by rw [← hu]; ring
  have hm2 : (x₂ - x₁) * ∫ η in y₁..y₂, ρ₀ η =
      (x₂ - x₁) * (∫ η in (0 : ℝ)..y₂, ρ₀ η) - (x₂ - x₁) * (∫ η in (0 : ℝ)..y₁, ρ₀ η) := by
    rw [← hρ]; ring
  have hl₁ := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₁ x₂ t₂
  have hl₂ := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy₂ x₁ t₁
  linarith [hs hy₂ x₂ x₁ t₂, hs hy₁ x₂ x₁ t₂, ht hy₂ x₁ t₂ t₁, ht hy₁ x₁ t₂ t₁]

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd in
private lemma bdry_shock_step {x₁ t₁ x₂ t₂ τ₁ τ₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    (h1 : bdryPotentialFun ρ_b u_b τ₁ x₁ t₁ = bdryPotential ρ_b u_b x₁ t₁)
    (h2 : bdryPotentialFun ρ_b u_b τ₂ x₂ t₂ = bdryPotential ρ_b u_b x₂ t₂) :
    (x₂ - x₁) * (∫ η in τ₁..τ₂, ρ_b η * u_b η) ≤
      (t₂ - t₁) * (∫ η in τ₁..τ₂, ρ_b η * u_b η ^ 2) := by
  have hs {τ : ℝ} (hτ : 0 ≤ τ) := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd hτ
  have ht {τ : ℝ} (hτ : 0 ≤ τ) := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd hτ
  have h1i := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₂)
    (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ₁)
  have h2i := intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₂)
    (intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ₁)
  have hm1 : (x₂ - x₁) * ∫ η in τ₁..τ₂, ρ_b η * u_b η =
      (x₂ - x₁) * (∫ η in (0 : ℝ)..τ₂, ρ_b η * u_b η) -
        (x₂ - x₁) * (∫ η in (0 : ℝ)..τ₁, ρ_b η * u_b η) := by rw [← h1i]; ring
  have hm2 : (t₂ - t₁) * ∫ η in τ₁..τ₂, ρ_b η * u_b η ^ 2 =
      (t₂ - t₁) * (∫ η in (0 : ℝ)..τ₂, ρ_b η * u_b η ^ 2) -
        (t₂ - t₁) * (∫ η in (0 : ℝ)..τ₁, ρ_b η * u_b η ^ 2) := by rw [← h2i]; ring
  have hl₁ := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₂ hτ₁ t₂
  have hl₂ := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₁ hτ₂ t₁
  linarith [hs hτ₂ x₂ x₁ t₂, hs hτ₁ x₂ x₁ t₂, ht hτ₂ x₁ t₂ t₁, ht hτ₁ x₁ t₂ t₁]

omit hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd in
private lemma tendsto_yMin_yMax_along_curve {X : ℝ → ℝ} {t T δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hδT : t + δ ≤ T)
    (hp : Tendsto (fun s ↦ (X s, s)) (𝓝[>] t) (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (X t, t)))
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (hinit : ∀ s ∈ Set.Icc t (t + δ),
      0 < X s ∧ initPotential ρ₀ u₀ (X s) s < bdryPotential ρ_b u_b (X s) s) :
    (∀ s₁ s₂, t ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t + δ →
      yMin ρ₀ u₀ (X s₂) s₂ ≤ yMin ρ₀ u₀ (X s₁) s₁ ∧
        yMax ρ₀ u₀ (X s₁) s₁ ≤ yMax ρ₀ u₀ (X s₂) s₂) ∧
      Tendsto (fun s ↦ yMin ρ₀ u₀ (X s) s) (𝓝[>] t) (𝓝 (yMin ρ₀ u₀ (X t) t)) ∧
      Tendsto (fun s ↦ yMax ρ₀ u₀ (X s) s) (𝓝[>] t) (𝓝 (yMax ρ₀ u₀ (X t) t)) := by
  have hord : ∀ s₁ s₂, t ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t + δ →
      yMin ρ₀ u₀ (X s₂) s₂ ≤ yMin ρ₀ u₀ (X s₁) s₁ ∧
        yMax ρ₀ u₀ (X s₁) s₁ ≤ yMax ρ₀ u₀ (X s₂) s₂ := fun s₁ s₂ hs₁ h12 hs₂ ↦ by
    have h1 := hinit s₁ ⟨hs₁, h12.trans hs₂⟩; have h2 := hinit s₂ ⟨hs₁.trans h12, hs₂⟩
    have hsub := hmono ⟨hs₁, (h12.trans hs₂).trans hδT⟩ ⟨hs₁.trans h12, hs₂.trans hδT⟩ h12
    have h_of y (hy : (y, (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂) :
        yMin ρ₀ u₀ (X s₂) s₂ ≤ y ∧ y ≤ yMax ρ₀ u₀ (X s₂) s₂ := by
      obtain ⟨y₀, hy₀, u, v, _, _, huv, hq⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas
        hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd h2.1.ne' h2.2).mp hy
      simpa [← prod_combo_init_zero huv (ht.trans_le (hs₁.trans h12)) hq] using hy₀
    have hΔ₁ := charTriangle_of_init_lt_pos h1.1.ne' h1.2
    refine ⟨(h_of _ (hsub ?_)).1, (h_of _ (hsub ?_)).2⟩ <;>
      · dsimp only; rw [hΔ₁]; exact subset_convexHull ℝ _ (by simp)
  have hev := Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ))
  refine ⟨hord, tendsto_order.mpr ⟨fun a ha ↦ (hp.mono_right nhdsWithin_le_nhds).eventually
      (lowerSemicontinuous_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X t, t) a ha),
    fun b hb ↦ hev.mono fun s hs ↦ (hord t s le_rfl hs.1.le hs.2.le).1.trans_lt hb⟩,
    tendsto_order.mpr ⟨fun a ha ↦ hev.mono fun s hs ↦
      ha.trans_le (hord t s le_rfl hs.1.le hs.2.le).2,
    fun b hb ↦ (hp.mono_right nhdsWithin_le_nhds).eventually
      (upperSemicontinuous_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X t, t) b hb)⟩⟩

/-- Lemma `lem:curves` `(i)`: slope limit in `F(X t, t) < G(X t, t)` with `0 < X t`. -/
theorem tendsto_slope_of_init_lt {X : ℝ → ℝ} {t T : ℝ} (ht : 0 < t) (htT : t < T)
    (hX_nn : ∀ s ∈ Set.Icc t T, 0 ≤ X s)
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (hx_pos : 0 < X t) (hFG : initPotential ρ₀ u₀ (X t) t < bdryPotential ρ_b u_b (X t) t) :
    Tendsto (fun p : ℝ × ℝ ↦ (X p.2 - X p.1) / (p.2 - p.1))
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t))
      (𝓝 (velocity ρ₀ u₀ ρ_b u_b (X t) t)) := by
  obtain ⟨_, hX_cwa, hF_cwa, hG_cwa, hp_cwa⟩ := curve_nhdsGT_common hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono
  have hev_ge : ∀ᶠ s in 𝓝[≥] t,
      0 < X s ∧ initPotential ρ₀ u₀ (X s) s < bdryPotential ρ_b u_b (X s) s := by
    have hc := (hG_cwa.sub hF_cwa).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE htT) Set.Ico_subset_Icc_self)
    filter_upwards [hX_cwa.tendsto.eventually (lt_mem_nhds hx_pos),
      hc.tendsto.eventually (lt_mem_nhds (sub_pos.mpr hFG))] with s h1 h2 using ⟨h1, sub_pos.mp h2⟩
  obtain ⟨δ, hδ, hδT, hinit⟩ := exists_pos_forall_Icc_of_nhdsGE htT hev_ge
  obtain ⟨hord, hlim_min, hlim_max⟩ := tendsto_yMin_yMax_along_curve hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd ht hδ hδT hp_cwa hmono hinit
  have hX_gt := hX_cwa.tendsto.mono_left (nhdsWithin_mono t Set.Ioi_subset_Ici_self)
  have hid_gt : Tendsto (fun s : ℝ ↦ s) (𝓝[>] t) (𝓝 t) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hy0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
  have hY0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
  by_cases hshock : yMin ρ₀ u₀ (X t) t < yMax ρ₀ u₀ (X t) t
  · rw [velocity_of_init_lt_of_yMin_lt hx_pos.ne' hFG hshock]
    have hden_pos := initShock_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hshock
    have hFy := initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    have hFY := initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    have hρp {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :=
      intervalIntegral_ρ₀_pos hρ₀_meas hρ₀_pos hρ₀_bdd ha hab
    have hstep {x₁ t₁ x₂ t₂ y₁ y₂ : ℝ} :=
      init_shock_step hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (x₁ := x₁) (t₁ := t₁) (x₂ := x₂)
        (t₂ := t₂) (y₁ := y₁) (y₂ := y₂)
    have hratio {a b : ℝ × ℝ → ℝ}
        (ha : Tendsto a (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 (yMin ρ₀ u₀ (X t) t)))
        (hb : Tendsto b (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 (yMax ρ₀ u₀ (X t) t)))
        (ha0 : ∀ᶠ p in 𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t), 0 ≤ a p)
        (hb0 : ∀ᶠ p in 𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t), 0 ≤ b p) :=
      tendsto_integral_div_of_tendsto
        (fun _ hy ↦ intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy)
        (fun _ hy ↦ intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy) ha hb (hy0 _ _) (hY0 _ _)
        ha0 hb0 hden_pos.ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hratio (hlim_min.comp (tendsto_fst_charPair t)) (hlim_max.comp (tendsto_snd_charPair t))
        (Eventually.of_forall fun _ ↦ hy0 _ _) (Eventually.of_forall fun _ ↦ hY0 _ _))
      (hratio (hlim_min.comp (tendsto_snd_charPair t)) (hlim_max.comp (tendsto_fst_charPair t))
        (Eventually.of_forall fun _ ↦ hy0 _ _) (Eventually.of_forall fun _ ↦ hY0 _ _)) ?_ ?_ <;>
    · filter_upwards [eventually_charPair_lt hδ] with p ⟨ht1, h12, h2δ⟩
      dsimp only [Function.comp_apply, Pi.mul_apply, Pi.div_apply]
      have hp12 := hord t p.1 le_rfl ht1.le (h12.le.trans h2δ.le)
      have hp21 := hord t p.2 le_rfl (ht1.trans h12).le h2δ.le
      first
      | have hs := hstep (hy0 (X p.1) p.1) (hY0 (X p.2) p.2) (hFy (X p.1) p.1) (hFY (X p.2) p.2)
        rw [div_le_div_iff₀ (hρp (hy0 _ _) (hp12.1.trans_lt (hshock.trans_le hp21.2)))
          (sub_pos.mpr h12)]
        linarith
      | have hs := hstep (hy0 (X p.2) p.2) (hY0 (X p.1) p.1) (hFy (X p.2) p.2) (hFY (X p.1) p.1)
        rw [div_le_div_iff₀ (sub_pos.mpr h12)
          (hρp (hy0 _ _) (hp21.1.trans_lt (hshock.trans_le hp12.2)))]
        linarith
  · rw [velocity_of_init_lt_of_not_yMin_lt hx_pos.ne' hFG hshock]
    have hy_eq : yMax ρ₀ u₀ (X t) t = yMin ρ₀ u₀ (X t) t :=
      le_antisymm (not_lt.mp hshock) (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd _ _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by
        rw [← hy_eq]
        exact ((hX_gt.sub hlim_max).div hid_gt ht.ne').comp (tendsto_snd_charPair t))
      (((hX_gt.sub hlim_min).div hid_gt ht.ne').comp (tendsto_snd_charPair t)) ?_ ?_ <;>
    · filter_upwards [eventually_charPair_lt hδ] with p ⟨ht1, h12, h2δ⟩
      have h2T : p.2 ∈ Set.Icc t T := ⟨(ht1.trans h12).le, h2δ.le.trans hδT⟩
      have h2_init := hinit p.2 ⟨h2T.1, h2δ.le⟩
      obtain ⟨y₀, hy₀, u, v, _, _, huv, hq⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas
        hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd h2_init.1.ne' h2_init.2).mp
        (hmono ⟨ht1.le, (h12.le.trans h2δ.le).trans hδT⟩ h2T h12.le
          (self_mem_charTriangle ρ₀ u₀ ρ_b u_b (X p.1) p.1))
      rw [slope_init_combo huv h12 (ht.trans_le h2T.1) hq]
      dsimp only [Function.comp_apply, Pi.div_apply, Pi.sub_apply]
      exact div_le_div_of_nonneg_right (by first | linarith [hy₀.2] | linarith [hy₀.1])
        (ht.trans_le h2T.1).le

omit hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd in
private lemma tendsto_tauMin_tauMax_along_curve {X : ℝ → ℝ} {t T δ : ℝ} (hδ : 0 < δ)
    (hδT : t + δ ≤ T)
    (hp : Tendsto (fun s ↦ (X s, s)) (𝓝[>] t) (𝓝[Set.Ici 0 ×ˢ Set.Ici 0] (X t, t)))
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (hbdry : ∀ s ∈ Set.Icc t (t + δ),
      0 < X s ∧ bdryPotential ρ_b u_b (X s) s < initPotential ρ₀ u₀ (X s) s)
    (hpt : 0 ≤ X t ∧ 0 ≤ t) :
    (∀ s₁ s₂, t ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t + δ →
      tauMin ρ_b u_b (X s₂) s₂ ≤ tauMin ρ_b u_b (X s₁) s₁ ∧
        tauMax ρ_b u_b (X s₁) s₁ ≤ tauMax ρ_b u_b (X s₂) s₂) ∧
      Tendsto (fun s ↦ tauMin ρ_b u_b (X s) s) (𝓝[>] t) (𝓝 (tauMin ρ_b u_b (X t) t)) ∧
      Tendsto (fun s ↦ tauMax ρ_b u_b (X s) s) (𝓝[>] t) (𝓝 (tauMax ρ_b u_b (X t) t)) := by
  have hord : ∀ s₁ s₂, t ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t + δ →
      tauMin ρ_b u_b (X s₂) s₂ ≤ tauMin ρ_b u_b (X s₁) s₁ ∧
        tauMax ρ_b u_b (X s₁) s₁ ≤ tauMax ρ_b u_b (X s₂) s₂ := fun s₁ s₂ hs₁ h12 hs₂ ↦ by
    have h1 := hbdry s₁ ⟨hs₁, h12.trans hs₂⟩; have h2 := hbdry s₂ ⟨hs₁.trans h12, hs₂⟩
    have hsub := hmono ⟨hs₁, (h12.trans hs₂).trans hδT⟩ ⟨hs₁.trans h12, hs₂.trans hδT⟩ h12
    have h_of τ (hτ : ((0 : ℝ), τ) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂) :
        tauMin ρ_b u_b (X s₂) s₂ ≤ τ ∧ τ ≤ tauMax ρ_b u_b (X s₂) s₂ := by
      obtain ⟨τ₀, hτ₀, u, v, _, _, huv, hq⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd h2.1.le h2.2).mp hτ
      simpa [← prod_combo_bdry_zero huv h2.1 hq] using hτ₀
    have hΔ₁ := charTriangle_of_bdry_lt h1.2
    refine ⟨(h_of _ (hsub ?_)).1, (h_of _ (hsub ?_)).2⟩ <;>
      · dsimp only; rw [hΔ₁]; exact subset_convexHull ℝ _ (by simp)
  have hev := Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ))
  refine ⟨hord, tendsto_order.mpr ⟨fun a ha ↦ hp.eventually
      (lowerSemicontinuousOn_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        (X t, t) hpt a ha),
    fun b hb ↦ hev.mono fun s hs ↦ (hord t s le_rfl hs.1.le hs.2.le).1.trans_lt hb⟩,
    tendsto_order.mpr ⟨fun a ha ↦ hev.mono fun s hs ↦
      ha.trans_le (hord t s le_rfl hs.1.le hs.2.le).2,
    fun b hb ↦ hp.eventually (upperSemicontinuousOn_tauMax hρb_meas hub_meas hρb_pos hub_pos
      hρb_bdd hub_bdd (X t, t) hpt b hb)⟩⟩

/-- Lemma `lem:curves` `(ii)`: slope limit in `G(X t, t) < F(X t, t)` with `0 < X t`. -/
theorem tendsto_slope_of_bdry_lt {X : ℝ → ℝ} {t T : ℝ} (ht : 0 < t) (htT : t < T)
    (hX_nn : ∀ s ∈ Set.Icc t T, 0 ≤ X s)
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (hx_pos : 0 < X t) (hGF : bdryPotential ρ_b u_b (X t) t < initPotential ρ₀ u₀ (X t) t) :
    Tendsto (fun p : ℝ × ℝ ↦ (X p.2 - X p.1) / (p.2 - p.1))
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t))
      (𝓝 (velocity ρ₀ u₀ ρ_b u_b (X t) t)) := by
  obtain ⟨_, hX_cwa, hF_cwa, hG_cwa, hp_cwa⟩ := curve_nhdsGT_common hρ₀_meas hu₀_meas hρ₀_pos
    hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono
  have hev_ge : ∀ᶠ s in 𝓝[≥] t,
      0 < X s ∧ bdryPotential ρ_b u_b (X s) s < initPotential ρ₀ u₀ (X s) s := by
    have hc := (hF_cwa.sub hG_cwa).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ico_mem_nhdsGE htT) Set.Ico_subset_Icc_self)
    filter_upwards [hX_cwa.tendsto.eventually (lt_mem_nhds hx_pos),
      hc.tendsto.eventually (lt_mem_nhds (sub_pos.mpr hGF))] with s h1 h2 using ⟨h1, sub_pos.mp h2⟩
  obtain ⟨δ, hδ, hδT, hbdry⟩ := exists_pos_forall_Icc_of_nhdsGE htT hev_ge
  obtain ⟨hord, hlim_min, hlim_max⟩ := tendsto_tauMin_tauMax_along_curve hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd hδ hδT hp_cwa hmono hbdry ⟨hx_pos.le, ht.le⟩
  have hX_gt := hX_cwa.tendsto.mono_left (nhdsWithin_mono t Set.Ioi_subset_Ici_self)
  have hid_gt : Tendsto (fun s : ℝ ↦ s) (𝓝[>] t) (𝓝 t) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hτm {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :=
    tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx s
  have hτM {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :=
    tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx s
  by_cases hshock : tauMin ρ_b u_b (X t) t < tauMax ρ_b u_b (X t) t
  · rw [velocity_of_bdry_lt_of_tauMin_lt hx_pos.ne' hGF hshock]
    have hden_pos := bdryShock_denom_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
      hx_pos.le hshock
    have hGτ {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :=
      bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx s
    have hGT {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :=
      bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx s
    have hρp {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :=
      integral_rhob_mul_ub_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ha hab
    have hstep {x₁ t₁ x₂ t₂ τ₁ τ₂ : ℝ} :=
      bdry_shock_step hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x₁ := x₁) (t₁ := t₁)
        (x₂ := x₂) (t₂ := t₂) (τ₁ := τ₁) (τ₂ := τ₂)
    have hratio {a b : ℝ × ℝ → ℝ}
        (ha : Tendsto a (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 (tauMin ρ_b u_b (X t) t)))
        (hb : Tendsto b (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 (tauMax ρ_b u_b (X t) t)))
        (ha0 : ∀ᶠ p in 𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t), 0 ≤ a p)
        (hb0 : ∀ᶠ p in 𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t), 0 ≤ b p) :=
      tendsto_integral_div_of_tendsto
        (fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd hτ)
        (fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ)
        ha hb (hτm hx_pos.le t) (hτM hx_pos.le t) ha0 hb0 hden_pos.ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (hratio (hlim_min.comp (tendsto_snd_charPair t)) (hlim_max.comp (tendsto_fst_charPair t))
        ((eventually_charPair_lt hδ).mono fun _ hp ↦
          hτm (hbdry _ ⟨(hp.1.trans hp.2.1).le, hp.2.2.le⟩).1.le _)
        ((eventually_charPair_lt hδ).mono fun _ hp ↦
          hτM (hbdry _ ⟨hp.1.le, (hp.2.1.trans hp.2.2).le⟩).1.le _))
      (hratio (hlim_min.comp (tendsto_fst_charPair t)) (hlim_max.comp (tendsto_snd_charPair t))
        ((eventually_charPair_lt hδ).mono fun _ hp ↦
          hτm (hbdry _ ⟨hp.1.le, (hp.2.1.trans hp.2.2).le⟩).1.le _)
        ((eventually_charPair_lt hδ).mono fun _ hp ↦
          hτM (hbdry _ ⟨(hp.1.trans hp.2.1).le, hp.2.2.le⟩).1.le _)) ?_ ?_ <;>
    · filter_upwards [eventually_charPair_lt hδ] with p ⟨ht1, h12, h2δ⟩
      have h1x := (hbdry p.1 ⟨ht1.le, (h12.trans h2δ).le⟩).1.le
      have h2x := (hbdry p.2 ⟨(ht1.trans h12).le, h2δ.le⟩).1.le
      have hp12 := hord t p.1 le_rfl ht1.le (h12.le.trans h2δ.le)
      have hp21 := hord t p.2 le_rfl (ht1.trans h12).le h2δ.le
      dsimp only [Function.comp_apply, Pi.div_apply]
      first
      | have hs := hstep h2x h1x (hτm h2x p.2) (hτM h1x p.1) (hGτ h2x p.2) (hGT h1x p.1)
        rw [div_le_div_iff₀ (hρp (hτm h2x p.2) (hp21.1.trans_lt (hshock.trans_le hp12.2)))
          (sub_pos.mpr h12)]; linarith
      | have hs := hstep h1x h2x (hτm h1x p.1) (hτM h2x p.2) (hGτ h1x p.1) (hGT h2x p.2)
        rw [div_le_div_iff₀ (sub_pos.mpr h12)
          (hρp (hτm h1x p.1) (hp12.1.trans_lt (hshock.trans_le hp21.2)))]; linarith
  · rw [velocity_of_bdry_lt_of_not_tauMin_lt hx_pos.ne' hGF hshock]
    have hτ_eq : tauMax ρ_b u_b (X t) t = tauMin ρ_b u_b (X t) t :=
      le_antisymm (not_lt.mp hshock) (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
        hub_bdd hx_pos.le t)
    have hsub_ne := (sub_tauMin_pos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos ht).ne'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((hX_gt.div (hid_gt.sub hlim_min) hsub_ne).comp (tendsto_snd_charPair t))
      (by rw [← hτ_eq]; exact (hX_gt.div (hid_gt.sub hlim_max)
        (hτ_eq ▸ hsub_ne)).comp (tendsto_snd_charPair t)) ?_ ?_ <;>
    · filter_upwards [eventually_charPair_lt hδ] with p ⟨ht1, h12, h2δ⟩
      have h2T : p.2 ∈ Set.Icc t T := ⟨(ht1.trans h12).le, h2δ.le.trans hδT⟩
      have h2_b := hbdry p.2 ⟨h2T.1, h2δ.le⟩
      obtain ⟨τ₀, hτ₀, u, v, _, hv, huv, hq⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd h2_b.1.le h2_b.2).mp (hmono ⟨ht1.le, (h12.le.trans
          h2δ.le).trans hδT⟩ h2T h12.le (self_mem_charTriangle ρ₀ u₀ ρ_b u_b (X p.1) p.1))
      have hτM_lt := tauMax_lt_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
        h2_b.1 (ht.trans_le h2T.1)
      rw [slope_bdry_combo hv huv h12 (hτ₀.2.trans_lt hτM_lt) hq]
      dsimp only [Function.comp_apply, Pi.div_apply, Pi.sub_apply]
      first
      | exact div_le_div_of_nonneg_left h2_b.1.le (sub_pos.mpr (hτ₀.2.trans_lt hτM_lt))
          (by linarith [hτ₀.1])
      | exact div_le_div_of_nonneg_left h2_b.1.le (sub_pos.mpr hτM_lt) (by linarith [hτ₀.2])

private lemma eq_potential_of_eq_pos_along_curve {X : ℝ → ℝ} {t T δ : ℝ} (ht : 0 < t)
    (hδT : t + δ ≤ T)
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (heq : initPotential ρ₀ u₀ (X t) t = bdryPotential ρ_b u_b (X t) t)
    (hpos : ∀ s ∈ Set.Ioc t (t + δ), 0 < X s) :
    (∀ s ∈ Set.Icc t (t + δ), initPotential ρ₀ u₀ (X s) s = bdryPotential ρ_b u_b (X s) s) ∧
      (∀ s₁ s₂, t ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t + δ →
        yMax ρ₀ u₀ (X s₁) s₁ ≤ yMax ρ₀ u₀ (X s₂) s₂ ∧
          tauMax ρ_b u_b (X s₁) s₁ ≤ tauMax ρ_b u_b (X s₂) s₂) := by
  have hyM0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
  have hτM0 {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :=
    tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx s
  have h00_mem (s : ℝ) (hs : initPotential ρ₀ u₀ (X s) s = bdryPotential ρ_b u_b (X s) s) :
      ((0 : ℝ), (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X s) s := by
    rw [charTriangle_of_eq hs]; exact subset_convexHull ℝ _ (by simp)
  have heq_all : ∀ s ∈ Set.Icc t (t + δ),
      initPotential ρ₀ u₀ (X s) s = bdryPotential ρ_b u_b (X s) s := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hts; · exact heq
    have hxs := hpos s ⟨hts, hs.2⟩; have hs_pos := ht.trans hts
    have h00 := hmono ⟨le_rfl, (hts.le.trans hs.2).trans hδT⟩ ⟨hts.le, hs.2.trans hδT⟩ hts.le
      (h00_mem t heq)
    rcases lt_trichotomy (initPotential ρ₀ u₀ (X s) s) (bdryPotential ρ_b u_b (X s) s) with
      hF | hFeq | hG
    · obtain ⟨y₀, hy₀, _, _, _, _, huv, hq⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas
        hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hxs.ne' hF).mp h00
      have hym0 : yMin ρ₀ u₀ (X s) s = 0 := le_antisymm
        (hy₀.1.trans_eq (prod_combo_init_zero huv hs_pos hq).symm)
        (yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd _ _)
      have hF0 : initPotential ρ₀ u₀ (X s) s = 0 := by
        rw [← initPotentialFun_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X s) s, hym0,
          initPotentialFun_zero]
      linarith [bdryPotential_nonpos hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hxs.le s]
    · exact hFeq
    · obtain ⟨τ₀, hτ₀, _, _, _, _, huv, hq⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd hxs.le hG).mp h00
      have hτm0 : tauMin ρ_b u_b (X s) s = 0 := le_antisymm
        (hτ₀.1.trans_eq (prod_combo_bdry_zero huv hxs hq).symm)
        (tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hxs.le s)
      have hG0 : bdryPotential ρ_b u_b (X s) s = 0 := by
        rw [← bdryPotentialFun_tauMin hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hxs.le s,
          hτm0, bdryPotentialFun_zero]
      linarith [initPotential_nonpos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X s) s]
  refine ⟨heq_all, fun s₁ s₂ hs₁ h12 hs₂ ↦ ?_⟩
  rcases h12.eq_or_lt with rfl | h12_lt; · exact ⟨le_rfl, le_rfl⟩
  have hxs₂ := hpos s₂ ⟨hs₁.trans_lt h12_lt, hs₂⟩; have hs₂_pos := ht.trans (hs₁.trans_lt h12_lt)
  have hsub := hmono ⟨hs₁, (h12_lt.le.trans hs₂).trans hδT⟩
    ⟨hs₁.trans h12_lt.le, hs₂.trans hδT⟩ h12_lt.le
  have heq₁ := heq_all s₁ ⟨hs₁, h12_lt.le.trans hs₂⟩
  have heq₂ := heq_all s₂ ⟨hs₁.trans h12_lt.le, hs₂⟩
  have hsplit {q} (hq : q ∈ charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂) :=
    (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
      hρb_pos hub_pos hρb_bdd hub_bdd hxs₂.le hs₂_pos heq₂).mp hq
  have hy_mem : (yMax ρ₀ u₀ (X s₁) s₁, (0 : ℝ)) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂ :=
    hsub (by dsimp only; rw [charTriangle_of_eq heq₁]; exact subset_convexHull ℝ _ (by simp))
  have hτ_mem : ((0 : ℝ), tauMax ρ_b u_b (X s₁) s₁) ∈ charTriangle ρ₀ u₀ ρ_b u_b (X s₂) s₂ :=
    hsub (by dsimp only; rw [charTriangle_of_eq heq₁]; exact subset_convexHull ℝ _ (by simp))
  refine ⟨?_, ?_⟩
  · rcases hsplit hy_mem with ⟨y₀, hy₀, _, _, _, _, huv, hq⟩ | ⟨τ₀, hτ₀, u, v, hu, hv, _, hq⟩
    · exact (prod_combo_init_zero huv hs₂_pos hq) ▸ hy₀.2
    · have ht0 : u * s₂ + v * τ₀ = 0 := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).2
      have hu0 : u = 0 := le_antisymm (le_of_not_gt fun hu_pos ↦ by
        nlinarith [mul_pos hu_pos hs₂_pos, mul_nonneg hv hτ₀.1]) hu
      have hy0 : yMax ρ₀ u₀ (X s₁) s₁ = 0 := by
        simpa [Prod.smul_mk, smul_eq_mul, hu0] using (Prod.ext_iff.mp hq).1.symm
      exact hy0 ▸ hyM0 (X s₂) s₂
  · rcases hsplit hτ_mem with ⟨y₀, hy₀, u, v, hu, hv, _, hq⟩ | ⟨τ₀, hτ₀, _, _, _, _, huv, hq⟩
    · have hx0 : u * y₀ + v * X s₂ = 0 := by
        simpa [Prod.smul_mk, smul_eq_mul] using (Prod.ext_iff.mp hq).1
      have hv0 : v = 0 := le_antisymm (le_of_not_gt fun hv_pos ↦ by
        nlinarith [mul_pos hv_pos hxs₂, mul_nonneg hu hy₀.1]) hv
      have hτ0 : tauMax ρ_b u_b (X s₁) s₁ = 0 := by
        simpa [Prod.smul_mk, smul_eq_mul, hv0] using (Prod.ext_iff.mp hq).2.symm
      exact hτ0 ▸ hτM0 hxs₂.le s₂
    · exact (prod_combo_bdry_zero huv hxs₂ hq) ▸ hτ₀.2

/-- Lemma `lem:curves` `(iii)` when `0 < X s` near `t+` (covering interior & departure). -/
theorem tendsto_slope_of_eq_of_ne_of_eventually_pos {X : ℝ → ℝ} {t T : ℝ} (ht : 0 < t)
    (htT : t < T) (hX_nn : ∀ s ∈ Set.Icc t T, 0 ≤ X s)
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (heq : initPotential ρ₀ u₀ (X t) t = bdryPotential ρ_b u_b (X t) t)
    (hne : yMax ρ₀ u₀ (X t) t ≠ 0 ∨ tauMax ρ_b u_b (X t) t ≠ 0)
    (hpos_ev : ∀ᶠ s in 𝓝[>] t, 0 < X s) :
    Tendsto (fun p : ℝ × ℝ ↦ (X p.2 - X p.1) / (p.2 - p.1))
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t))
      (𝓝 (velocity ρ₀ u₀ ρ_b u_b (X t) t)) := by
  obtain ⟨_, _, _, _, hp_cwa⟩ := curve_nhdsGT_common hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono
  obtain ⟨δ, hδ, hδT, hpos⟩ := exists_pos_forall_Ioc_of_nhdsGT htT hpos_ev
  obtain ⟨heq_all, hord⟩ := eq_potential_of_eq_pos_along_curve hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
    hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hδT hmono heq hpos
  have hxt_nn := hX_nn t ⟨le_rfl, htT.le⟩
  have hev_i := Filter.eventually_mem_set.mpr (Ioo_mem_nhdsGT (lt_add_of_pos_right t hδ))
  have hlim_y : Tendsto (fun s ↦ yMax ρ₀ u₀ (X s) s) (𝓝[>] t) (𝓝 (yMax ρ₀ u₀ (X t) t)) :=
    tendsto_order.mpr
      ⟨fun a ha ↦ hev_i.mono fun s hs ↦ ha.trans_le (hord t s le_rfl hs.1.le hs.2.le).1,
       fun b hb ↦ (hp_cwa.mono_right nhdsWithin_le_nhds).eventually
         (upperSemicontinuous_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X t, t) b hb)⟩
  have hlim_τ : Tendsto (fun s ↦ tauMax ρ_b u_b (X s) s) (𝓝[>] t)
      (𝓝 (tauMax ρ_b u_b (X t) t)) :=
    tendsto_order.mpr
      ⟨fun a ha ↦ hev_i.mono fun s hs ↦ ha.trans_le (hord t s le_rfl hs.1.le hs.2.le).2,
       fun b hb ↦ hp_cwa.eventually (upperSemicontinuousOn_tauMax hρb_meas hub_meas hρb_pos hub_pos
         hρb_bdd hub_bdd (X t, t) ⟨hxt_nn, ht.le⟩ b hb)⟩
  have hvel : velocity ρ₀ u₀ ρ_b u_b (X t) t =
      ((∫ η in (0 : ℝ)..tauMax ρ_b u_b (X t) t, ρ_b η * u_b η ^ 2) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ (X t) t, u₀ η * ρ₀ η) /
      ((∫ η in (0 : ℝ)..tauMax ρ_b u_b (X t) t, ρ_b η * u_b η) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ (X t) t, ρ₀ η) := by
    rcases eq_or_ne (X t) 0 with hx0 | hx_ne
    · rw [hx0]; exact velocity_zero_of_eq_of_ne (hx0 ▸ heq) (hx0 ▸ hne)
    · exact velocity_of_eq_of_ne hx_ne heq hne
  rw [hvel]
  have hden_pos := equalPotential_denom_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hxt_nn hne
  have hy0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
  have hτ0 {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :=
    tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx s
  have hratio {τf yf : ℝ × ℝ → ℝ}
      (hτ : Tendsto τf (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 (tauMax ρ_b u_b (X t) t)))
      (hy : Tendsto yf (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 (yMax ρ₀ u₀ (X t) t)))
      (hτ0f : ∀ᶠ p in 𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t), 0 ≤ τf p)
      (hy0f : ∀ p, 0 ≤ yf p) :=
    ((tendsto_primitive_comp (fun _ h ↦ intervalIntegrable_zero_rhob_mul_ub_sq hρb_meas hub_meas
        hρb_bdd hub_bdd h) hτ (hτ0 hxt_nn t) hτ0f).add
      (tendsto_primitive_comp (fun _ h ↦ intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas
        hρ₀_bdd hu₀_bdd h) hy (hy0 _ _) (Eventually.of_forall hy0f))).div
    ((tendsto_primitive_comp (fun _ h ↦ intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas
        hρb_bdd hub_bdd h) hτ (hτ0 hxt_nn t) hτ0f).add
      (tendsto_primitive_comp (fun _ h ↦ intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd h) hy
        (hy0 _ _) (Eventually.of_forall hy0f))) hden_pos.ne'
  have hstep {x' t' x'' t'' τ y : ℝ} (hτ : 0 ≤ τ) (hy : 0 ≤ y) (hx' : 0 ≤ x') (hx'' : 0 ≤ x'')
      (he1 : initPotential ρ₀ u₀ x' t' = bdryPotential ρ_b u_b x' t')
      (he2 : initPotential ρ₀ u₀ x'' t'' = bdryPotential ρ_b u_b x'' t'')
      (hG₁ : bdryPotentialFun ρ_b u_b τ x' t' = bdryPotential ρ_b u_b x' t')
      (hF₂ : initPotentialFun ρ₀ u₀ y x'' t'' = initPotential ρ₀ u₀ x'' t'') :
      (t'' - t') * ((∫ η in (0 : ℝ)..τ, ρ_b η * u_b η ^ 2) + ∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η) ≤
        (x'' - x') * ((∫ η in (0 : ℝ)..τ, ρ_b η * u_b η) + ∫ η in (0 : ℝ)..y, ρ₀ η) := by
    have h1 := bdryPotentialFun_sub_space hρb_meas hub_meas hρb_bdd hub_bdd hτ x'' x' t''
    have h2 := bdryPotentialFun_sub_time hρb_meas hub_meas hρb_bdd hub_bdd hτ x' t'' t'
    have h3 := initPotentialFun_sub_space hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy x'' x' t''
    have h4 := initPotentialFun_sub_time hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hy x' t'' t'
    have hl₁ := bdryPotential_le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx'' hτ t''
    have hl₂ := initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hy x' t'
    linarith
  have hden_pair {s₁ s₂ : ℝ} (h1a : t < s₁) (h1b : s₁ < t + δ) (h2a : t < s₂)
      (h2b : s₂ < t + δ) :
      0 < (∫ η in (0 : ℝ)..tauMax ρ_b u_b (X s₁) s₁, ρ_b η * u_b η) +
        ∫ η in (0 : ℝ)..yMax ρ₀ u₀ (X s₂) s₂, ρ₀ η := by
    have hord1 := (hord t s₁ le_rfl h1a.le h1b.le).2
    have hord2 := (hord t s₂ le_rfl h2a.le h2b.le).1
    have hτt := hτ0 hxt_nn t; have hyt := hy0 (X t) t
    have ha₁ := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτt)
      (intervalIntegrable_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτt (hτt.trans hord1))
    have hnn₁ :=
      integral_rhob_mul_ub_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hτt hord1
    have ha₂ := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hyt)
      (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hyt (hyt.trans hord2))
    have hnn₂ : 0 ≤ ∫ η in yMax ρ₀ u₀ (X t) t..yMax ρ₀ u₀ (X s₂) s₂, ρ₀ η :=
      intervalIntegral.integral_nonneg hord2 fun η hη ↦ (hρ₀_pos η (hyt.trans hη.1)).le
    linarith
  have hGτ {x : ℝ} (hx : 0 ≤ x) (s : ℝ) :=
    bdryPotentialFun_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx s
  have hFy := initPotentialFun_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hratio (hlim_τ.comp (tendsto_fst_charPair t)) (hlim_y.comp (tendsto_snd_charPair t))
      ((eventually_charPair_lt hδ).mono fun _ hp ↦
        hτ0 (hpos _ ⟨hp.1, (hp.2.1.trans hp.2.2).le⟩).le _) (fun p ↦ hy0 _ _))
    (hratio (hlim_τ.comp (tendsto_snd_charPair t)) (hlim_y.comp (tendsto_fst_charPair t))
      ((eventually_charPair_lt hδ).mono fun _ hp ↦
        hτ0 (hpos _ ⟨hp.1.trans hp.2.1, hp.2.2.le⟩).le _) (fun p ↦ hy0 _ _)) ?_ ?_ <;>
  · filter_upwards [eventually_charPair_lt hδ] with p ⟨ht1, h12, h2δ⟩
    have h1x := (hpos p.1 ⟨ht1, (h12.trans h2δ).le⟩).le
    have h2x := (hpos p.2 ⟨ht1.trans h12, h2δ.le⟩).le
    dsimp only [Function.comp_apply, Pi.div_apply, Pi.add_apply, Pi.mul_apply]
    first
    | have hs := hstep (hτ0 h1x p.1) (hy0 (X p.2) p.2) h1x h2x
        (heq_all p.1 ⟨ht1.le, (h12.trans h2δ).le⟩) (heq_all p.2 ⟨(ht1.trans h12).le, h2δ.le⟩)
        (hGτ h1x p.1) (hFy (X p.2) p.2)
      rw [div_le_div_iff₀ (hden_pair ht1 (h12.trans h2δ) (ht1.trans h12) h2δ) (sub_pos.mpr h12)]
      linarith
    | have hs := hstep (hτ0 h2x p.2) (hy0 (X p.1) p.1) h2x h1x
        (heq_all p.2 ⟨(ht1.trans h12).le, h2δ.le⟩) (heq_all p.1 ⟨ht1.le, (h12.trans h2δ).le⟩)
        (hGτ h2x p.2) (hFy (X p.1) p.1)
      rw [div_le_div_iff₀ (sub_pos.mpr h12) (hden_pair (ht1.trans h12) h2δ ht1 (h12.trans h2δ))]
      linarith

/-- Lemma `lem:curves` `(iii)` for `0 < X t`. -/
theorem tendsto_slope_of_eq_of_ne {X : ℝ → ℝ} {t T : ℝ} (ht : 0 < t) (htT : t < T)
    (hX_nn : ∀ s ∈ Set.Icc t T, 0 ≤ X s)
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (hx_pos : 0 < X t) (heq : initPotential ρ₀ u₀ (X t) t = bdryPotential ρ_b u_b (X t) t)
    (hne : yMax ρ₀ u₀ (X t) t ≠ 0 ∨ tauMax ρ_b u_b (X t) t ≠ 0) :
    Tendsto (fun p : ℝ × ℝ ↦ (X p.2 - X p.1) / (p.2 - p.1))
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t))
      (𝓝 (velocity ρ₀ u₀ ρ_b u_b (X t) t)) := by
  have hX_cwa := (curve_nhdsGT_common hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono).2.1
  exact tendsto_slope_of_eq_of_ne_of_eventually_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono heq hne
    ((hX_cwa.tendsto.mono_left (nhdsWithin_mono t Set.Ioi_subset_Ici_self)).eventually
      (lt_mem_nhds hx_pos))

/-- Lemma `lem:curves` `(iv)`: when `F(X t, t) = G(X t, t)` and `yMax = tauMax = 0`, slopes
converge to `X t / t = velocity ρ₀ u₀ ρ_b u_b (X t) t`. -/
theorem tendsto_slope_of_eq_of_zero {X : ℝ → ℝ} {t T : ℝ} (ht : 0 < t) (htT : t < T)
    (hX_nn : ∀ s ∈ Set.Icc t T, 0 ≤ X s)
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (heq : initPotential ρ₀ u₀ (X t) t = bdryPotential ρ_b u_b (X t) t)
    (hy0 : yMax ρ₀ u₀ (X t) t = 0) (hτ0 : tauMax ρ_b u_b (X t) t = 0) :
    Tendsto (fun p : ℝ × ℝ ↦ (X p.2 - X p.1) / (p.2 - p.1))
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t))
      (𝓝 (velocity ρ₀ u₀ ρ_b u_b (X t) t)) := by
  have hx_pos : 0 < X t := (hX_nn t ⟨le_rfl, htT.le⟩).lt_of_ne' fun h0 ↦ by
    have hτ := tauMax_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le
    rw [h0, hτ] at hτ0; linarith
  rw [velocity_of_eq_of_zero hx_pos.ne' heq hy0 hτ0]
  obtain ⟨_, hX_cwa, _, _, hp_cwa⟩ := curve_nhdsGT_common hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono
  have hX_gt := hX_cwa.tendsto.mono_left (nhdsWithin_mono t Set.Ioi_subset_Ici_self)
  have hid_gt : Tendsto (fun s : ℝ ↦ s) (𝓝[>] t) (𝓝 t) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_y : Tendsto (fun s ↦ yMax ρ₀ u₀ (X s) s) (𝓝[>] t) (𝓝 0) := tendsto_order.mpr
    ⟨fun a ha ↦ Eventually.of_forall fun _ ↦
        ha.trans_le (yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd _ _),
      fun b hb ↦ (hp_cwa.mono_right nhdsWithin_le_nhds).eventually
        (upperSemicontinuous_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X t, t) b
          (by dsimp only; rwa [hy0]))⟩
  have hlim_τ : Tendsto (fun s ↦ tauMax ρ_b u_b (X s) s) (𝓝[>] t) (𝓝 0) := tendsto_order.mpr
    ⟨fun a ha ↦ (Filter.eventually_mem_set.mpr (Ioc_mem_nhdsGT htT)).mono fun s hs ↦
        ha.trans_le (tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          (hX_nn s ⟨hs.1.le, hs.2⟩) s),
      fun b hb ↦ hp_cwa.eventually
        (upperSemicontinuousOn_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          (X t, t) ⟨hx_pos.le, ht.le⟩ b (by dsimp only; rwa [hτ0]))⟩
  have hlo : Tendsto (fun p : ℝ × ℝ ↦ (X p.2 - yMax ρ₀ u₀ (X p.2) p.2) / p.2)
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 (X t / t)) := by
    have h := ((hX_gt.sub hlim_y).div hid_gt ht.ne').comp (tendsto_snd_charPair t)
    rw [sub_zero] at h; exact h
  have hhi : Tendsto (fun p : ℝ × ℝ ↦ X p.2 / (p.2 - tauMax ρ_b u_b (X p.2) p.2))
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 (X t / t)) := by
    have h := (hX_gt.div (hid_gt.sub hlim_τ) (sub_ne_zero.mpr ht.ne')).comp (tendsto_snd_charPair t)
    rw [sub_zero] at h; exact h
  obtain ⟨δ, hδ, hδT, hgood⟩ := exists_pos_forall_Ioc_of_nhdsGT htT
    ((hX_gt.eventually (lt_mem_nhds hx_pos)).and (hlim_τ.eventually (gt_mem_nhds ht)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_ <;>
  · filter_upwards [eventually_charPair_lt hδ] with p ⟨ht1, h12, h2δ⟩
    have h1T : p.1 ∈ Set.Icc t T := ⟨ht1.le, (h12.le.trans h2δ.le).trans hδT⟩
    have h2T : p.2 ∈ Set.Icc t T := ⟨(ht1.trans h12).le, h2δ.le.trans hδT⟩
    have hp2_pos : 0 < p.2 := ht.trans_le h2T.1
    obtain ⟨hx2_pos, hτ2_lt⟩ := hgood p.2 ⟨ht1.trans h12, h2δ.le⟩
    have hτM_lt : tauMax ρ_b u_b (X p.2) p.2 < p.2 := hτ2_lt.trans (ht1.trans h12)
    have hmem := hmono h1T h2T h12.le (self_mem_charTriangle ρ₀ u₀ ρ_b u_b (X p.1) p.1)
    have hyM0 := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd (X p.2) p.2
    have hτM0 :=
      tauMax_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx2_pos.le p.2
    have hinit_case {y₀ u v : ℝ} (hy0 : 0 ≤ y₀) (hyM : y₀ ≤ yMax ρ₀ u₀ (X p.2) p.2)
        (huv : u + v = 1) (hq : u • (y₀, (0 : ℝ)) + v • (X p.2, p.2) = (X p.1, p.1)) :
        (X p.2 - yMax ρ₀ u₀ (X p.2) p.2) / p.2 ≤ (X p.2 - X p.1) / (p.2 - p.1) ∧
          (X p.2 - X p.1) / (p.2 - p.1) ≤ X p.2 / (p.2 - tauMax ρ_b u_b (X p.2) p.2) := by
      rw [slope_init_combo huv h12 hp2_pos hq]
      exact ⟨div_le_div_of_nonneg_right (by linarith) hp2_pos.le,
        le_trans (div_le_div_of_nonneg_right (by linarith) hp2_pos.le)
          (div_le_div_of_nonneg_left hx2_pos.le (sub_pos.mpr hτM_lt) (by linarith))⟩
    have hbdry_case {τ₀ u v : ℝ} (hτ0 : 0 ≤ τ₀) (hτM : τ₀ ≤ tauMax ρ_b u_b (X p.2) p.2)
        (hv : 0 ≤ v) (huv : u + v = 1)
        (hq : u • (X p.2, p.2) + v • ((0 : ℝ), τ₀) = (X p.1, p.1)) :
        (X p.2 - yMax ρ₀ u₀ (X p.2) p.2) / p.2 ≤ (X p.2 - X p.1) / (p.2 - p.1) ∧
          (X p.2 - X p.1) / (p.2 - p.1) ≤ X p.2 / (p.2 - tauMax ρ_b u_b (X p.2) p.2) := by
      rw [slope_bdry_combo hv huv h12 (hτM.trans_lt hτM_lt) hq]
      exact ⟨le_trans (div_le_div_of_nonneg_right (by linarith) hp2_pos.le)
          (div_le_div_of_nonneg_left hx2_pos.le (sub_pos.mpr (hτM.trans_lt hτM_lt)) (by linarith)),
        div_le_div_of_nonneg_left hx2_pos.le (sub_pos.mpr hτM_lt) (by linarith)⟩
    have hres : (X p.2 - yMax ρ₀ u₀ (X p.2) p.2) / p.2 ≤ (X p.2 - X p.1) / (p.2 - p.1) ∧
        (X p.2 - X p.1) / (p.2 - p.1) ≤ X p.2 / (p.2 - tauMax ρ_b u_b (X p.2) p.2) := by
      rcases lt_trichotomy (initPotential ρ₀ u₀ (X p.2) p.2)
          (bdryPotential ρ_b u_b (X p.2) p.2) with hF | hFeq | hG
      · obtain ⟨y₀, hy₀, u, v, _, _, huv, hq⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas
          hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx2_pos.ne' hF).mp hmem
        exact hinit_case ((yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd _ _).trans hy₀.1)
          hy₀.2 huv hq
      · rcases (mem_charTriangle_of_eq_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
            hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx2_pos.le hp2_pos hFeq).mp hmem with
          ⟨y₀, hy₀, u, v, _, _, huv, hq⟩ | ⟨τ₀, hτ₀, u, v, _, hv, huv, hq⟩
        · exact hinit_case hy₀.1 hy₀.2 huv hq
        · exact hbdry_case hτ₀.1 hτ₀.2 hv huv hq
      · obtain ⟨τ₀, hτ₀, u, v, _, hv, huv, hq⟩ := (mem_charTriangle_of_bdry_lt_iff hρb_meas hub_meas
          hρb_pos hub_pos hρb_bdd hub_bdd hx2_pos.le hG).mp hmem
        exact hbdry_case ((tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
          hx2_pos.le p.2).trans hτ₀.1) hτ₀.2 hv huv hq
    first | exact hres.1 | exact hres.2

/-- Lemma `lem:curves` `(v)`: when `X t = 0`, `t > 0`, and `F(0, t) < G(0, t)`, `X` stays `0`
on `[t, t + δ]` and right difference quotients converge to `0 = velocity ρ₀ u₀ ρ_b u_b 0 t`. -/
theorem tendsto_slope_zero_of_init_lt {X : ℝ → ℝ} {t T : ℝ} (ht : 0 < t) (htT : t < T)
    (hX_nn : ∀ s ∈ Set.Icc t T, 0 ≤ X s)
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (hx0 : X t = 0) (hFG : initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t) :
    Tendsto (fun p : ℝ × ℝ ↦ (X p.2 - X p.1) / (p.2 - p.1))
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t))
      (𝓝 (velocity ρ₀ u₀ ρ_b u_b (X t) t)) := by
  rw [hx0, velocity_zero_of_init_lt hFG]
  obtain ⟨_, _, hF_cwa, hG_cwa, _⟩ := curve_nhdsGT_common hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono
  have hev_ge : ∀ᶠ s in 𝓝[≥] t, initPotential ρ₀ u₀ (X s) s < bdryPotential ρ_b u_b (X s) s :=
    (((hG_cwa.sub hF_cwa).mono_of_mem_nhdsWithin (Filter.mem_of_superset (Ico_mem_nhdsGE htT)
      Set.Ico_subset_Icc_self)).tendsto.eventually
        (lt_mem_nhds (sub_pos.mpr (by dsimp only; rw [hx0]; exact hFG)))).mono fun _ h ↦
          sub_pos.mp h
  obtain ⟨δ, hδ, hδT, hinit⟩ := exists_pos_forall_Icc_of_nhdsGE htT hev_ge
  have hX_zero : ∀ s ∈ Set.Icc t (t + δ), X s = 0 := fun s hs ↦ by
    rcases hs.1.eq_or_lt with rfl | hts; · exact hx0
    refine le_antisymm (le_of_not_gt fun hxs_pos ↦ ?_) (hX_nn s ⟨hs.1, hs.2.trans hδT⟩)
    obtain ⟨y₀, hy₀, u, v, hu, _, huv, hq⟩ := (mem_charTriangle_of_init_lt_pos_iff hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hxs_pos.ne' (hinit s hs)).mp (hmono ⟨le_rfl, htT.le⟩
        ⟨hs.1, hs.2.trans hδT⟩ hs.1 (self_mem_charTriangle _ _ _ _ _ _))
    rw [hx0] at hq
    obtain ⟨_, ht_eq, _, _⟩ := prod_combo_init huv (ht.trans hts) hq
    have hv_pos : 0 < v := by
      by_contra! hv0; nlinarith [mul_nonpos_of_nonpos_of_nonneg hv0 (ht.trans hts).le]
    nlinarith [mul_nonneg hu ((yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd _ _).trans
      hy₀.1), mul_pos hv_pos hxs_pos]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_charPair_lt hδ] with p ⟨ht1, h12, h2δ⟩
  rw [hX_zero p.1 ⟨ht1.le, (h12.le.trans h2δ.le)⟩,
    hX_zero p.2 ⟨(ht1.trans h12).le, h2δ.le⟩, sub_self, zero_div]

/-- Right-derivative ODE `HasDerivWithinAt X (velocity ... (X t) t) (Set.Ici t) t` across all
interior, initial-sticky, and boundary-departure regimes of Lemma `lem:curves`. -/
theorem hasDerivWithinAt_velocity_of_monotoneOn_charTriangle {X : ℝ → ℝ} {t T : ℝ} (ht : 0 < t)
    (htT : t < T) (hX_nn : ∀ s ∈ Set.Icc t T, 0 ≤ X s)
    (hmono : MonotoneOn (fun s ↦ charTriangle ρ₀ u₀ ρ_b u_b (X s) s) (Set.Icc t T))
    (hbranch : 0 < X t ∨ initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t ∨
      (initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t ∧ ∀ᶠ s in 𝓝[>] t, 0 < X s)) :
    HasDerivWithinAt X (velocity ρ₀ u₀ ρ_b u_b (X t) t) (Set.Ici t) t := by
  have hcwa := (curve_nhdsGT_common hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
    hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono).2.1
  refine hasDerivWithinAt_Ici_of_tendsto_charPair hcwa ?_
  have hpos_b (hx_pos : 0 < X t) : Tendsto (fun p : ℝ × ℝ ↦ (X p.2 - X p.1) / (p.2 - p.1))
      (𝓝[{p : ℝ × ℝ | t < p.1 ∧ p.1 < p.2}] (t, t)) (𝓝 (velocity ρ₀ u₀ ρ_b u_b (X t) t)) := by
    rcases lt_trichotomy (initPotential ρ₀ u₀ (X t) t) (bdryPotential ρ_b u_b (X t) t) with
      hF | hFeq | hG
    · exact tendsto_slope_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono hx_pos hF
    · by_cases hne : yMax ρ₀ u₀ (X t) t ≠ 0 ∨ tauMax ρ_b u_b (X t) t ≠ 0
      · exact tendsto_slope_of_eq_of_ne hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono hx_pos hFeq hne
      · push Not at hne
        exact tendsto_slope_of_eq_of_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
          hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono hFeq hne.1 hne.2
    · exact tendsto_slope_of_bdry_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas
        hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono hx_pos hG
  rcases hbranch with hx_pos | hF0 | ⟨hEq0, hpos_ev⟩
  · exact hpos_b hx_pos
  · rcases (hX_nn t ⟨le_rfl, htT.le⟩).eq_or_lt with hx0 | hx_pos
    · exact tendsto_slope_zero_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono hx0.symm hF0
    · exact hpos_b hx_pos
  · rcases (hX_nn t ⟨le_rfl, htT.le⟩).eq_or_lt with hx0 | hx_pos
    · have hτne : tauMax ρ_b u_b (X t) t ≠ 0 := by
        rw [← hx0, tauMax_zero_space hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le]
        exact ht.ne'
      exact tendsto_slope_of_eq_of_ne_of_eventually_pos hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht htT hX_nn hmono (hx0 ▸ hEq0)
        (Or.inr hτne) hpos_ev
    · exact hpos_b hx_pos

theorem IsForwardCharCurve.hasDerivWithinAt {x₁ t₁ : ℝ} {X : ℝ → ℝ}
    (hX : IsForwardCharCurve ρ₀ u₀ ρ_b u_b x₁ t₁ X) {t : ℝ} (ht₁ : 0 < t₁) (htt : t₁ ≤ t)
    (hbranch : 0 < X t ∨ initPotential ρ₀ u₀ 0 t < bdryPotential ρ_b u_b 0 t ∨
      (initPotential ρ₀ u₀ 0 t = bdryPotential ρ_b u_b 0 t ∧ ∀ᶠ s in 𝓝[>] t, 0 < X s)) :
    HasDerivWithinAt X (velocity ρ₀ u₀ ρ_b u_b (X t) t) (Set.Ici t) t :=
  hasDerivWithinAt_velocity_of_monotoneOn_charTriangle hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (ht₁.trans_le htt) (lt_add_one t)
    (fun _ hs ↦ hX.nonneg (htt.trans hs.1)) (hX.monotoneOn.mono fun _ hs ↦ htt.trans hs.1)
    hbranch

end CurveSlopes

end Papers.arxiv_2104_10537
