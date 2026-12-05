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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_10537.ActionIntervalCalculus
public import Papers.arxiv_2104_10537.EnergyPotential

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fubini Representation and Spatial Integral Identity for the Action Potential

This module develops the unified Fubini representation on $(0, \infty)^2$ for the kinetic-energy
action potential $H(x, t)$ (`` of `arXiv:2104.10537v1`), along with the
almost-everywhere characteristic level-set equivalences, joint Borel measurability, and the exact
spatial integral identity `\eqref{e3.24}` under standard Lean axioms.

By characterizing $\{\eta > 0 \mid X(\eta, t) < x\}$ and $\{\xi > 0 \mid x < Y(\xi, t)\}$ in terms
of `yMin` and `tauMin` away from the equal-potential boundary $x = l(t)$, we express $H(x, t)$
globally on any compact rectangle $(0, b_1] \times (0, b_2]$ via truncated characteristic curves
$\min(X(\eta, t) - x, 0)$ and $\max(Y(\xi, t) - x, 0)$, and prove
$-\int_{x_1}^{x_2} q(x, t)\,dx = H(x_2, t) - H(x_1, t)$ via Fubini's theorem.

## Main declarations

- `actionFubini`, `actionFubini_def`, `actionFubini_eq_branch`: unified Fubini action functional
  on $(0, \infty)^2$ and coincidence with both potential branches on $(0, b_1] \times (0, b_2]$.
- `initCharCurve_lt_iff_of_ne_equalLeft`, `lt_bdryCharCurve_iff_of_ne_equalLeft`: almost-everywhere
  exact interval characterizations of $\{\eta > 0 \mid X(\eta, t) < x\}$ and
  $\{\xi > 0 \mid x < Y(\xi, t)\}$ away from $x = l(t)$.
- `momentumPotential_eq_fubini_of_ne_equalLeft`,
  `two_mul_energyPotential_eq_fubini_of_ne_equalLeft`: Fubini-integral formulas for $q(x, t)$ and
  $2 E(x, t)$ away from $x = l(t)$.
- `neg_integral_momentumPotential_eq_actionFubini_sub`, `measurable_actionFubini`: spatial integral
  identity (`\eqref{e3.24}`) and joint Borel measurability on $\mathbb{R} \times \mathbb{R}$.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Lemma ``, `\eqref{e3.24}`, $H_x = -q$ (lines 1130--1193).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 1. Unified Fubini Action Functional and Characteristic Level Sets -/

/-- Unified Fubini action potential on `(0, ∞)^2` with upper cutoffs `(R₀, T₀)`. -/
noncomputable def actionFubini (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (R₀ T₀ x t : ℝ) : ℝ :=
  (∫ η in (0 : ℝ)..R₀, ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0) -
    ∫ ξ in (0 : ℝ)..T₀, ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0

/-- Unfolding equation for `actionFubini`. -/
theorem actionFubini_def (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (R₀ T₀ x t : ℝ) :
    actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ x t =
      (∫ η in (0 : ℝ)..R₀, ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0) -
        ∫ ξ in (0 : ℝ)..T₀,
          ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0 := by rfl

/-- If `x > 0`, `t > 0`, `F(x, t) ≤ G(x, t)`, and `η < yMin(x, t)`, then `X(η, t) ≤ x`. -/
theorem initCharCurve_le_of_init_le_lt_yMin {ρ₀ u₀ ρ_b u_b : ℝ → ℝ} {x t η : ℝ}
    (hx : 0 < x) (ht : 0 < t)
    (hle : initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t) (hη : η < yMin ρ₀ u₀ x t) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t ≤ x := by
  rw [initCharCurve_of_pos η ht, initCharRight_def]
  exact csInf_le (bddBelow_initUpperSet η t) (mem_initUpperSet_iff.mpr ⟨hx, hle, hη⟩)

/-- Dominated product-integrability helper for uncurried functions bounded by `C * |w q.2|`. -/
theorem integrable_uncurry_of_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [SFinite ν]
    {F : α → β → ℝ} {w : β → ℝ} {C : ℝ}
    (hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod ν))
    (hw_int : Integrable w ν)
    (hbound : ∀ᵐ q ∂(μ.prod ν), |F q.1 q.2| ≤ C * |w q.2|) :
    Integrable (Function.uncurry F) (μ.prod ν) := by
  have hm_bd : AEStronglyMeasurable (fun q : α × β ↦ C * |w q.2|) (μ.prod ν) :=
    (hw_int.1.norm.comp_snd.const_mul C).congr
      (Eventually.of_forall fun q ↦ by simp [Real.norm_eq_abs])
  have hC_int : Integrable (fun q : α × β ↦ C * |w q.2|) (μ.prod ν) := by
    refine (MeasureTheory.integrable_prod_iff hm_bd).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun _ ↦ hw_int.abs.const_mul C
    · simp only [Real.norm_eq_abs]
      exact integrable_const _
  exact hC_int.mono' hF_meas
    (hbound.mono fun q hq ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hq)

section FubiniActionCore

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- If `t > 0`, and either `G(x, t) < F(x, t)` or `yMin(x, t) ≤ η`, then `x ≤ X(η, t)`. -/
theorem le_initCharCurve_of_not_init_lt_yMin {x t η : ℝ} (ht : 0 < t)
    (hnot : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t ∨ yMin ρ₀ u₀ x t ≤ η) :
    x ≤ initCharCurve ρ₀ u₀ ρ_b u_b η t := by
  by_contra! hlt
  rw [initCharCurve_of_pos η ht] at hlt
  have hmem := mem_initUpperSet_of_initCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hlt
  rw [mem_initUpperSet_iff] at hmem
  rcases hnot with hGF | hy
  · exact hGF.not_ge hmem.2.1
  · exact hy.not_gt hmem.2.2

/-- Exact equivalence for `{η > 0 | X(η, t) < x}` whenever `x > 0`, `t > 0`, and
`x ≠ equalLeft t`. -/
theorem initCharCurve_lt_iff_of_ne_equalLeft {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hne : x ≠ equalLeft ρ₀ u₀ ρ_b u_b t) {η : ℝ} (_hη : 0 < η) :
    initCharCurve ρ₀ u₀ ρ_b u_b η t < x ↔
      initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t ∧ η < yMin ρ₀ u₀ x t := by
  constructor
  · intro hlt
    rw [initCharCurve_of_pos η ht] at hlt
    have hmem := mem_initUpperSet_of_initCharRight_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hlt
    exact (mem_initUpperSet_iff.mp hmem).2
  · rintro ⟨hle, hy⟩
    have hlt_FG : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t := by
      rcases hle.lt_or_eq with h | heq
      · exact h
      · exfalso
        have hxE : x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
          mem_equalPotentialSet_iff.mpr ⟨hx.le, heq⟩
        have hneE : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨x, hxE⟩
        by_cases hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty
        · have hy0 := (yMin_equalRight_eq_zero hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
            hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint).2 x hxE
          linarith
        · have hnot_lt : ¬ equalLeft ρ₀ u₀ ρ_b u_b t < equalRight ρ₀ u₀ ρ_b u_b t := fun h ↦
            hint ((interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
              hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mpr ⟨hneE, h⟩)
          have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hneE
          rw [hIcc] at hxE
          have : x = equalLeft ρ₀ u₀ ρ_b u_b t :=
            le_antisymm (hxE.2.trans (not_lt.mp hnot_lt)) hxE.1
          exact hne this
    have hcont : ContinuousAt
        (fun z ↦ bdryPotential ρ_b u_b z t - initPotential ρ₀ u₀ z t) x :=
      ((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hz ↦ ⟨hz, ht.le⟩) x hx.le).continuousAt (Ici_mem_nhds hx) |>.sub
        ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
          (continuous_id.prodMk continuous_const)).continuousAt
    have hev1 : ∀ᶠ z in 𝓝[<] x, initPotential ρ₀ u₀ z t ≤ bdryPotential ρ_b u_b z t :=
      (hcont.eventually (lt_mem_nhds (sub_pos.mpr hlt_FG))).filter_mono
        nhdsWithin_le_nhds |>.mono fun _ h ↦ (sub_pos.mp h).le
    have hev2 : ∀ᶠ z in 𝓝[<] x, η < yMin ρ₀ u₀ z t :=
      (tendsto_yMin_nhdsLT hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).eventually
        (lt_mem_nhds hy)
    obtain ⟨z, hzx, hz_fg, hz_y⟩ :=
      ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hx)).and (hev1.and hev2)).exists
    have hXz := initCharCurve_le_of_init_le_lt_yMin hzx.1 ht hz_fg hz_y
    exact hXz.trans_lt hzx.2

/-- If `x > 0`, `t > 0`, `G(x, t) ≤ F(x, t)`, and `ξ < tauMin(x, t)`, then `x ≤ Y(ξ, t)`. -/
theorem le_bdryCharCurve_of_bdry_le_lt_tauMin {x t ξ : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hle : bdryPotential ρ_b u_b x t ≤ initPotential ρ₀ u₀ x t)
    (hξ : ξ < tauMin ρ_b u_b x t) :
    x ≤ bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t := by
  have hτt : tauMin ρ_b u_b x t ≤ t :=
    (tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t).trans
      (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht.le)
  have hξt : ξ < t := hξ.trans_le hτt
  rw [bdryCharCurve_of_lt hξt, bdryCharLeft_def]
  exact le_csSup (bddAbove_bdryLowerSet hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ξ ht.le)
    (mem_bdryLowerSet_iff.mpr ⟨hx.le, hle, hξ⟩)

/-- If `x > 0`, `t > 0`, and either `F(x, t) < G(x, t)` or `tauMin(x, t) ≤ ξ`, then
`Y(ξ, t) ≤ x`. -/
theorem bdryCharCurve_le_of_not_bdry_lt_tauMin {x t ξ : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hnot : initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t ∨ tauMin ρ_b u_b x t ≤ ξ) :
    bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t ≤ x := by
  rcases le_or_gt t ξ with htξ | hξt
  · rw [bdryCharCurve_of_le ξ htξ]; exact hx.le
  · by_contra! hlt
    rw [bdryCharCurve_of_lt hξt] at hlt
    have hmem := mem_bdryLowerSet_of_lt_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hx.le hlt
    rw [mem_bdryLowerSet_iff] at hmem
    rcases hnot with hFG | hτ
    · exact hFG.not_ge hmem.2.1
    · exact hτ.not_gt hmem.2.2

/-- Exact equivalence for `{ξ > 0 | x < Y(ξ, t)}` whenever `x > 0`, `t > 0`, and
`x ≠ equalLeft t`. -/
theorem lt_bdryCharCurve_iff_of_ne_equalLeft {x t : ℝ} (hx : 0 < x) (ht : 0 < t)
    (hne : x ≠ equalLeft ρ₀ u₀ ρ_b u_b t) {ξ : ℝ} (_hξ : 0 < ξ) :
    x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t ↔
      bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t ∧ ξ < tauMin ρ_b u_b x t := by
  constructor
  · intro hlt
    have hξt : ξ < t := by
      by_contra! htξ
      rw [bdryCharCurve_of_le ξ htξ] at hlt
      exact hx.not_gt hlt
    rw [bdryCharCurve_of_lt hξt] at hlt
    have hmem := mem_bdryLowerSet_of_lt_bdryCharLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hx.le hlt
    rw [mem_bdryLowerSet_iff] at hmem
    refine ⟨?_, hmem.2.2⟩
    rcases hmem.2.1.lt_or_eq with h | heq
    · exact h
    · exfalso
      have hxE : x ∈ equalPotentialSet ρ₀ u₀ ρ_b u_b t :=
        mem_equalPotentialSet_iff.mpr ⟨hx.le, heq.symm⟩
      have hneE : (equalPotentialSet ρ₀ u₀ ρ_b u_b t).Nonempty := ⟨x, hxE⟩
      have hIcc := equalPotentialSet_eq_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
        hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le hneE
      rw [hIcc] at hxE
      have hx_gt : equalLeft ρ₀ u₀ ρ_b u_b t < x := lt_of_le_of_ne hxE.1 hne.symm
      have hint : (interior (equalPotentialSet ρ₀ u₀ ρ_b u_b t)).Nonempty :=
        (interior_equalPotentialSet_nonempty_iff hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht.le).mpr
          ⟨hneE, hx_gt.trans_le hxE.2⟩
      have hτ0 := (tauMin_eq_zero_and_tauMax_eq_zero_on_Ioc_equalPotentialSet hρ₀_meas hu₀_meas
        hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht hint
        x ⟨hx_gt, hxE.2⟩).1
      linarith [hmem.2.2]
  · rintro ⟨hlt_GF, hτ⟩
    have hcont : ContinuousAt
        (fun z ↦ initPotential ρ₀ u₀ z t - bdryPotential ρ_b u_b z t) x :=
      ((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
        (continuous_id.prodMk continuous_const)).continuousAt.sub
        (((continuousOn_bdryPotential hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
          (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hz ↦ ⟨hz, ht.le⟩) x hx.le).continuousAt (Ici_mem_nhds hx))
    have hev1 : ∀ᶠ z in 𝓝[>] x, bdryPotential ρ_b u_b z t ≤ initPotential ρ₀ u₀ z t :=
      (hcont.eventually (lt_mem_nhds (sub_pos.mpr hlt_GF))).filter_mono
        nhdsWithin_le_nhds |>.mono fun _ h ↦ (sub_pos.mp h).le
    have hev2 : ∀ᶠ z in 𝓝[>] x, ξ < tauMin ρ_b u_b z t :=
      (tendsto_tauMin_nhdsGT hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le
        ht.le).eventually (lt_mem_nhds hτ)
    obtain ⟨z, hxz, hz_gf, hz_τ⟩ :=
      ((eventually_mem_set.mpr self_mem_nhdsWithin).and (hev1.and hev2)).exists
    have hz_pos : 0 < z := hx.trans hxz
    have hz_le := le_bdryCharCurve_of_bdry_le_lt_tauMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hz_pos ht hz_gf hz_τ
    exact hxz.trans_le hz_le

omit hρb_meas hub_meas hρb_pos hub_pos hρb_bdd in
/-- Cutoff bound `yMax x t ≤ b₁ + velocitySupBound u₀ u_b * b₂` on `[0, b₁] × [0, b₂]`. -/
theorem yMax_le_cutoff_of_mem_box {x t b₁ b₂ : ℝ} (hx0 : 0 ≤ x) (hxb : x ≤ b₁)
    (ht0 : 0 ≤ t) (htb : t ≤ b₂) :
    yMax ρ₀ u₀ x t ≤ b₁ + velocitySupBound u₀ u_b * b₂ := by
  obtain ⟨hV1, hu₀_le, _⟩ := velocitySupBound_spec hu₀_bdd hub_bdd
  have hV_nn : 0 ≤ velocitySupBound u₀ u_b := zero_le_one.trans hV1
  have hsub := initArgmin_subset_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hu₀_le x t
    (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t)
  rw [Set.mem_Icc, abs_of_nonneg ht0, max_eq_right (add_nonneg hx0 (mul_nonneg ht0 hV_nn))]
    at hsub
  calc
    yMax ρ₀ u₀ x t ≤ x + t * velocitySupBound u₀ u_b := hsub.2
    _ ≤ b₁ + b₂ * velocitySupBound u₀ u_b := add_le_add hxb (mul_le_mul_of_nonneg_right htb hV_nn)
    _ = b₁ + velocitySupBound u₀ u_b * b₂ := by ring

private lemma intervalIntegrable_initActionTrunc {x t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun η ↦ ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0)
      volume a b := by
  have hm_X := measurable_initCharCurve_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hm : Measurable (fun η ↦ ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0) :=
    (hρ₀_meas.mul hu₀_meas).mul ((hm_X.sub measurable_const).min measurable_const)
  refine ((intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd ha hb).norm.const_mul
    |x|).mono_fun' hm.aestronglyMeasurable ?_
  filter_upwards with η
  have hX_nn : 0 ≤ initCharCurve ρ₀ u₀ ρ_b u_b η t := initCharCurve_nonneg η t
  have hmin_bd : |min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0| ≤ |x| := by
    refine abs_le.mpr ⟨le_min ?_ (neg_nonpos.mpr (abs_nonneg x)),
      (min_le_right _ _).trans (abs_nonneg x)⟩
    linarith [neg_le_neg (le_abs_self x)]
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (ρ₀ η) (u₀ η)]
  exact (mul_le_mul_of_nonneg_left hmin_bd (abs_nonneg _)).trans_eq (mul_comm _ _)

private lemma intervalIntegrable_bdryActionTrunc {x t a b : ℝ} (ht : 0 ≤ t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun ξ ↦ ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0)
      volume a b := by
  have hm_Y := measurable_ite_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hm : Measurable (fun ξ ↦
      if 0 ≤ ξ then
        ρ_b ξ * u_b ξ ^ 2 * max ((if 0 ≤ ξ then bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t else 0) - x) 0
      else 0) :=
    Measurable.ite measurableSet_Ici
      ((hρb_meas.mul (hub_meas.pow_const 2)).mul ((hm_Y.sub measurable_const).max measurable_const))
      measurable_const
  set C := max |x| |bdryCharCurve ρ₀ u₀ ρ_b u_b 0 t - x|
  refine ((intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd ha hb).norm.const_mul
    C).mono_fun' ?_ ?_
  · refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
    have hξ0 : 0 ≤ ξ := (le_min ha hb).trans (Set.uIoc_subset_uIcc hξ).1
    simp [hξ0]
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with ξ hξ
    have hξ0 : 0 ≤ ξ := (le_min ha hb).trans (Set.uIoc_subset_uIcc hξ).1
    have hanti := antitone_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht
    have hY_le := hanti hξ0
    have hmax_bd : |max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0| ≤ C := by
      refine abs_le.mpr ⟨(neg_nonpos.mpr (le_max_of_le_left (abs_nonneg x))).trans
        (le_max_right _ _), max_le ?_ (le_max_of_le_left (abs_nonneg x))⟩
      linarith [hY_le, le_abs_self (bdryCharCurve ρ₀ u₀ ρ_b u_b 0 t - x),
        le_max_right |x| |bdryCharCurve ρ₀ u₀ ρ_b u_b 0 t - x|]
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hmax_bd (abs_nonneg _)).trans_eq (mul_comm _ _)

/-- Exact branch representation of `actionFubini` on `(0, b₁] × (0, b₂]` whenever `b₁ + V * b₂ ≤ R₀`
and `b₂ ≤ T₀`. -/
theorem actionFubini_eq_branch {b₁ b₂ R₀ T₀ x t : ℝ} (hx : 0 < x) (hxb : x ≤ b₁)
    (ht : 0 < t) (htb : t ≤ b₂)
    (hR₀ : b₁ + velocitySupBound u₀ u_b * b₂ ≤ R₀) (hT₀ : b₂ ≤ T₀) :
    actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ x t =
      if initPotential ρ₀ u₀ x t ≤ bdryPotential ρ_b u_b x t then
        ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - x)
      else
        -∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) := by
  have hy0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hy_ub : yMin ρ₀ u₀ x t ≤ R₀ :=
    (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).trans
      ((yMax_le_cutoff_of_mem_box hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hub_bdd hx.le hxb
        ht.le htb).trans hR₀)
  have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hτ_ub : tauMin ρ_b u_b x t ≤ T₀ :=
    ((tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t).trans
      (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht.le)).trans
      (htb.trans hT₀)
  have hR₀_nn : 0 ≤ R₀ := hy0.trans hy_ub
  have hT₀_nn : 0 ≤ T₀ := hτ0.trans hτ_ub
  rw [actionFubini_def]
  split_ifs with hle
  · have hinit_eq : (∫ η in (0 : ℝ)..R₀,
        ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0) =
        ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
          ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) := by
      have ha1 := intervalIntegrable_initActionTrunc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x := x) (t := t) le_rfl hy0
      have ha2 := intervalIntegrable_initActionTrunc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x := x) (t := t) hy0 hR₀_nn
      rw [← intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
      have hpart1 : (∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
          ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0) =
          ∫ η in (0 : ℝ)..yMin ρ₀ u₀ x t,
            ρ₀ η * u₀ η * (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) := by
        rw [intervalIntegral.integral_of_le hy0, intervalIntegral.integral_of_le hy0,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun η hη ↦ ?_
        have hX := initCharCurve_le_of_init_le_lt_yMin hx ht hle hη.2
        rw [min_eq_left (sub_nonpos.mpr hX)]
      have hpart2 : (∫ η in yMin ρ₀ u₀ x t..R₀,
          ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0) = 0 := by
        rw [intervalIntegral.integral_of_le hy_ub]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ ?_
        have hX := le_initCharCurve_of_not_init_lt_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht (Or.inr hη.1.le)
        rw [min_eq_right (sub_nonneg.mpr hX), mul_zero]
      rw [hpart1, hpart2, add_zero]
    have hbdry_zero : (∫ ξ in (0 : ℝ)..T₀,
        ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0) = 0 := by
      rw [intervalIntegral.integral_of_le hT₀_nn]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
      have hY_le : bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t ≤ x := by
        rcases hle.lt_or_eq with hlt | heq
        · exact bdryCharCurve_le_of_not_bdry_lt_tauMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht (Or.inl hlt)
        · by_cases hlt_max : ξ < tauMax ρ_b u_b x t
          · exact (bdryCharCurve_eq_of_eq_mem_Ioo hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
              hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht heq ⟨hξ.1, hlt_max⟩).le
          · exact bdryCharCurve_le_of_not_bdry_lt_tauMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
              hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht
              (Or.inr ((tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
                hx.le t).trans (not_lt.mp hlt_max)))
      rw [max_eq_right (sub_nonpos.mpr hY_le), mul_zero]
    rw [hinit_eq, hbdry_zero, sub_zero]
  · have hlt_GF : bdryPotential ρ_b u_b x t < initPotential ρ₀ u₀ x t := lt_of_not_ge hle
    have hinit_zero : (∫ η in (0 : ℝ)..R₀,
        ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x) 0) = 0 := by
      rw [intervalIntegral.integral_of_le hR₀_nn]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun η _ ↦ ?_
      have hX := le_initCharCurve_of_not_init_lt_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (η := η) ht (Or.inl hlt_GF)
      rw [min_eq_right (sub_nonneg.mpr hX), mul_zero]
    have hbdry_eq : (∫ ξ in (0 : ℝ)..T₀,
        ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0) =
        ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) := by
      have ha1 := intervalIntegrable_bdryActionTrunc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x := x) ht.le le_rfl hτ0
      have ha2 := intervalIntegrable_bdryActionTrunc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x := x) ht.le hτ0 hT₀_nn
      rw [← intervalIntegral.integral_add_adjacent_intervals ha1 ha2]
      have hpart1 : (∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
          ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0) =
          ∫ ξ in (0 : ℝ)..tauMin ρ_b u_b x t,
            ρ_b ξ * u_b ξ ^ 2 * (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) := by
        rw [intervalIntegral.integral_of_le hτ0, intervalIntegral.integral_of_le hτ0,
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun ξ hξ ↦ ?_
        have hY := le_bdryCharCurve_of_bdry_le_lt_tauMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hlt_GF.le hξ.2
        rw [max_eq_left (sub_nonneg.mpr hY)]
      have hpart2 : (∫ ξ in tauMin ρ_b u_b x t..T₀,
          ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x) 0) = 0 := by
        rw [intervalIntegral.integral_of_le hτ_ub]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
        have hY := bdryCharCurve_le_of_not_bdry_lt_tauMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
          hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht (Or.inr hξ.1.le)
        rw [max_eq_right (sub_nonpos.mpr hY), mul_zero]
      rw [hpart1, hpart2, add_zero]
    rw [hinit_zero, hbdry_eq, zero_sub]

end FubiniActionCore

/-! ### 2. Fubini Spatial Integral Identity (`\eqref{e3.24}`) and Borel Measurability -/

section FubiniSpatialIdentity

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- Fubini-integral representation of `momentumPotential` for `0 < x ≤ b₁`, `t > 0`, and
`x ≠ equalLeft t`. -/
theorem momentumPotential_eq_fubini_of_ne_equalLeft {b₁ R₀ T₀ x t : ℝ} (hx : 0 < x)
    (hxb : x ≤ b₁) (ht : 0 < t) (hne : x ≠ equalLeft ρ₀ u₀ ρ_b u_b t)
    (hR₀ : b₁ + velocitySupBound u₀ u_b * t ≤ R₀) (hT₀ : t ≤ T₀) :
    momentumPotential ρ₀ u₀ ρ_b u_b x t =
      (∫ η in (0 : ℝ)..R₀,
          ρ₀ η * u₀ η * (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0)) -
        ∫ ξ in (0 : ℝ)..T₀,
          ρ_b ξ * u_b ξ ^ 2 * (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0) := by
  have hy0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hy_ub : yMin ρ₀ u₀ x t ≤ R₀ :=
    (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).trans
      ((yMax_le_cutoff_of_mem_box hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hub_bdd hx.le hxb
        ht.le le_rfl).trans hR₀)
  have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hτ_ub : tauMin ρ_b u_b x t ≤ T₀ :=
    ((tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t).trans
      (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht.le)).trans hT₀
  have hR₀_nn : 0 ≤ R₀ := hy0.trans hy_ub
  have hT₀_nn : 0 ≤ T₀ := hτ0.trans hτ_ub
  rw [intervalIntegral.integral_of_le hR₀_nn, intervalIntegral.integral_of_le hT₀_nn,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rcases le_or_gt (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hle | hlt
  · rw [momentumPotential_of_pos_of_le hx hle, intervalIntegral.integral_of_le hy0,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hinit : (∫ η in Set.Ioo (0 : ℝ) R₀,
        ρ₀ η * u₀ η * (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0)) =
        ∫ η in Set.Ioo (0 : ℝ) (yMin ρ₀ u₀ x t), ρ₀ η * u₀ η := by
      have hind : ∀ η ∈ Set.Ioo (0 : ℝ) R₀,
          ρ₀ η * u₀ η * (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0) =
            (Set.Ioo (0 : ℝ) (yMin ρ₀ u₀ x t)).indicator (fun η ↦ ρ₀ η * u₀ η) η := by
        intro η hη
        rcases lt_or_ge η (yMin ρ₀ u₀ x t) with hlt_y | hge_y
        · have hc := (initCharCurve_lt_iff_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hne hη.1).mpr
            ⟨hle, hlt_y⟩
          simp [hc, Set.mem_Ioo, hη.1, hlt_y]
        · have hX := le_initCharCurve_of_not_init_lt_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht (Or.inr hge_y)
          simp [not_lt.mpr hX, not_lt.mpr hge_y]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hind,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hy_ub)]
    have hbdry : (∫ ξ in Set.Ioo (0 : ℝ) T₀,
        ρ_b ξ * u_b ξ ^ 2 * (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0)) = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
      have hnot : ¬ (x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) := fun hlt_Y ↦ by
        have hmem := (lt_bdryCharCurve_iff_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hne hξ.1).mp hlt_Y
        exact hmem.1.not_ge hle
      simp [hnot]
    rw [hinit, hbdry, sub_zero]
  · rw [momentumPotential_of_bdry_lt hx.le hlt, intervalIntegral.integral_of_le hτ0,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hinit : (∫ η in Set.Ioo (0 : ℝ) R₀,
        ρ₀ η * u₀ η * (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0)) = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ ?_
      have hnot : ¬ (initCharCurve ρ₀ u₀ ρ_b u_b η t < x) := fun hlt_X ↦ by
        have hmem := (initCharCurve_lt_iff_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hne hη.1).mp hlt_X
        exact hlt.not_ge hmem.1
      simp [hnot]
    have hbdry : (∫ ξ in Set.Ioo (0 : ℝ) T₀,
        ρ_b ξ * u_b ξ ^ 2 * (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0)) =
        ∫ ξ in Set.Ioo (0 : ℝ) (tauMin ρ_b u_b x t), ρ_b ξ * u_b ξ ^ 2 := by
      have hind : ∀ ξ ∈ Set.Ioo (0 : ℝ) T₀,
          ρ_b ξ * u_b ξ ^ 2 * (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0) =
            (Set.Ioo (0 : ℝ) (tauMin ρ_b u_b x t)).indicator (fun ξ ↦ ρ_b ξ * u_b ξ ^ 2) ξ := by
        intro ξ hξ
        rcases lt_or_ge ξ (tauMin ρ_b u_b x t) with hlt_τ | hge_τ
        · have hc := (lt_bdryCharCurve_iff_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hne hξ.1).mpr
            ⟨hlt, hlt_τ⟩
          simp [hc, Set.mem_Ioo, hξ.1, hlt_τ]
        · have hY := bdryCharCurve_le_of_not_bdry_lt_tauMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht (Or.inr hge_τ)
          simp [not_lt.mpr hY, not_lt.mpr hge_τ]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hind,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hτ_ub)]
    rw [hinit, hbdry, zero_sub]

/-- Fubini-integral representation of `2 * energyPotential` for `0 < x ≤ b₁`, `t > 0`, and
`x ≠ equalLeft t`. -/
theorem two_mul_energyPotential_eq_fubini_of_ne_equalLeft {b₁ R₀ T₀ x t : ℝ} (hx : 0 < x)
    (hxb : x ≤ b₁) (ht : 0 < t) (hne : x ≠ equalLeft ρ₀ u₀ ρ_b u_b t)
    (hR₀ : b₁ + velocitySupBound u₀ u_b * t ≤ R₀) (hT₀ : t ≤ T₀) :
    2 * energyPotential ρ₀ u₀ ρ_b u_b x t =
      (∫ η in (0 : ℝ)..R₀,
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t *
            (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0)) -
        ∫ ξ in (0 : ℝ)..T₀,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
            (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0) := by
  have hy0 := yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t
  have hy_ub : yMin ρ₀ u₀ x t ≤ R₀ :=
    (yMin_le_yMax hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t).trans
      ((yMax_le_cutoff_of_mem_box hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hub_bdd hx.le hxb
        ht.le le_rfl).trans hR₀)
  have hτ0 := tauMin_nonneg hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t
  have hτ_ub : tauMin ρ_b u_b x t ≤ T₀ :=
    ((tauMin_le_tauMax hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le t).trans
      (tauMax_le_self hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le ht.le)).trans hT₀
  have hR₀_nn : 0 ≤ R₀ := hy0.trans hy_ub
  have hT₀_nn : 0 ≤ T₀ := hτ0.trans hτ_ub
  rw [intervalIntegral.integral_of_le hR₀_nn, intervalIntegral.integral_of_le hT₀_nn,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rcases le_or_gt (initPotential ρ₀ u₀ x t) (bdryPotential ρ_b u_b x t) with hle | hlt
  · rw [energyPotential_of_pos_of_le hx hle, show (2 : ℝ) * ((1 / 2) * _) = _ by ring,
      intervalIntegral.integral_of_le hy0, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hinit : (∫ η in Set.Ioo (0 : ℝ) R₀,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t *
          (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0)) =
        ∫ η in Set.Ioo (0 : ℝ) (yMin ρ₀ u₀ x t),
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t := by
      have hind : ∀ η ∈ Set.Ioo (0 : ℝ) R₀,
          ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t *
            (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0) =
            (Set.Ioo (0 : ℝ) (yMin ρ₀ u₀ x t)).indicator
              (fun η ↦ ρ₀ η * u₀ η *
                velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t) η := by
        intro η hη
        rcases lt_or_ge η (yMin ρ₀ u₀ x t) with hlt_y | hge_y
        · have hc := (initCharCurve_lt_iff_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hne hη.1).mpr
            ⟨hle, hlt_y⟩
          simp [hc, Set.mem_Ioo, hη.1, hlt_y]
        · have hX := le_initCharCurve_of_not_init_lt_yMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
            hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd ht (Or.inr hge_y)
          simp [not_lt.mpr hX, not_lt.mpr hge_y]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hind,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hy_ub)]
    have hbdry : (∫ ξ in Set.Ioo (0 : ℝ) T₀,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
          (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0)) = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
      have hnot : ¬ (x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) := fun hlt_Y ↦ by
        have hmem := (lt_bdryCharCurve_iff_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hne hξ.1).mp hlt_Y
        exact hmem.1.not_ge hle
      simp [hnot]
    rw [hinit, hbdry, sub_zero]
  · rw [energyPotential_of_bdry_lt hx.le hlt, show (2 : ℝ) * (-(1 / 2) * _) = -_ by ring,
      intervalIntegral.integral_of_le hτ0, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hinit : (∫ η in Set.Ioo (0 : ℝ) R₀,
        ρ₀ η * u₀ η * velocity ρ₀ u₀ ρ_b u_b (initCharCurve ρ₀ u₀ ρ_b u_b η t) t *
          (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0)) = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun η hη ↦ ?_
      have hnot : ¬ (initCharCurve ρ₀ u₀ ρ_b u_b η t < x) := fun hlt_X ↦ by
        have hmem := (initCharCurve_lt_iff_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
          hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hne hη.1).mp hlt_X
        exact hlt.not_ge hmem.1
      simp [hnot]
    have hbdry : (∫ ξ in Set.Ioo (0 : ℝ) T₀,
        ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
          (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0)) =
        ∫ ξ in Set.Ioo (0 : ℝ) (tauMin ρ_b u_b x t),
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t := by
      have hind : ∀ ξ ∈ Set.Ioo (0 : ℝ) T₀,
          ρ_b ξ * u_b ξ ^ 2 * velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t *
            (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0) =
            (Set.Ioo (0 : ℝ) (tauMin ρ_b u_b x t)).indicator
              (fun ξ ↦ ρ_b ξ * u_b ξ ^ 2 *
                velocity ρ₀ u₀ ρ_b u_b (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) t) ξ := by
        intro ξ hξ
        rcases lt_or_ge ξ (tauMin ρ_b u_b x t) with hlt_τ | hge_τ
        · have hc := (lt_bdryCharCurve_iff_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht hne hξ.1).mpr
            ⟨hlt, hlt_τ⟩
          simp [hc, Set.mem_Ioo, hξ.1, hlt_τ]
        · have hY := bdryCharCurve_le_of_not_bdry_lt_tauMin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
            hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx ht (Or.inr hge_τ)
          simp [not_lt.mpr hY, not_lt.mpr hge_τ]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hind,
        MeasureTheory.setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_right hτ_ub)]
    rw [hinit, hbdry, zero_sub]

/-- Spatial integral identity (`\eqref{e3.24}`): for all `0 < x₁ ≤ x₂`, `t > 0`, and upper cutoffs
`R₀ ≥ x₂ + V * t`, `T₀ ≥ t`,
`-∫ x in x₁..x₂, q(x, t) = actionFubini R₀ T₀ x₂ t - actionFubini R₀ T₀ x₁ t`. -/
theorem neg_integral_momentumPotential_eq_actionFubini_sub {x₁ x₂ t R₀ T₀ : ℝ}
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) (ht : 0 < t)
    (hR₀ : x₂ + velocitySupBound u₀ u_b * t ≤ R₀) (hT₀ : t ≤ T₀) :
    -(∫ x in x₁..x₂, momentumPotential ρ₀ u₀ ρ_b u_b x t) =
      actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ x₂ t - actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ x₁ t := by
  have hV_nn : 0 ≤ velocitySupBound u₀ u_b :=
    zero_le_one.trans (velocitySupBound_spec hu₀_bdd hub_bdd).1
  have hx₂ : 0 < x₂ := hx₁.trans_le hx₁₂
  have hR₀_nn : 0 ≤ R₀ := le_trans (by positivity) hR₀
  have hT₀_nn : 0 ≤ T₀ := ht.le.trans hT₀
  let μ := volume.restrict (Set.Ioc x₁ x₂)
  let ν₁ := volume.restrict (Set.Ioc (0 : ℝ) R₀)
  let ν₂ := volume.restrict (Set.Ioc (0 : ℝ) T₀)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure ν₁ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have : IsFiniteMeasure ν₂ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let f₁ : ℝ → ℝ → ℝ := fun x η ↦
    -(ρ₀ η * u₀ η * (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0))
  let f₂ : ℝ → ℝ → ℝ := fun x ξ ↦
    ρ_b ξ * u_b ξ ^ 2 * (if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0)
  have hm_X := measurable_initCharCurve_space hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hm_Y := measurable_ite_bdryCharCurve_param hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t
  have hf₁_meas : Measurable (Function.uncurry f₁) :=
    (((hρ₀_meas.mul hu₀_meas).comp measurable_snd).mul (Measurable.ite
      (measurableSet_lt (hm_X.comp measurable_snd) measurable_fst) measurable_const
      measurable_const)).neg
  have hf₁_w : Integrable (fun η ↦ ρ₀ η * u₀ η) ν₁ :=
    (intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd le_rfl hR₀_nn).1.congr_fun
      (fun η _ ↦ mul_comm _ _) measurableSet_Ioc
  have hf₁_int : Integrable (Function.uncurry f₁) (μ.prod ν₁) := by
    refine integrable_uncurry_of_bound hf₁_meas.aestronglyMeasurable hf₁_w (C := 1) ?_
    refine Eventually.of_forall fun ⟨x, η⟩ ↦ ?_
    dsimp only [f₁]
    rw [abs_neg, abs_mul, one_mul]
    have hif : |if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_left hif (abs_nonneg _)).trans_eq (mul_one _)
  have hf₂_meas : AEStronglyMeasurable (Function.uncurry f₂) (μ.prod ν₂) := by
    let g₂ : ℝ × ℝ → ℝ := fun q ↦
      ρ_b q.2 * u_b q.2 ^ 2 *
        (if q.1 < (if 0 ≤ q.2 then bdryCharCurve ρ₀ u₀ ρ_b u_b q.2 t else 0) then 1 else 0)
    have hg₂ : Measurable g₂ :=
      ((hρb_meas.mul (hub_meas.pow_const 2)).comp measurable_snd).mul
        (Measurable.ite (measurableSet_lt measurable_fst (hm_Y.comp measurable_snd))
          measurable_const measurable_const)
    have hae : ∀ᵐ q ∂(μ.prod ν₂), q.2 ∈ Set.Ioc 0 T₀ := by
      have hprod : ∀ᵐ q ∂((volume.prod volume).restrict (Set.Ioc x₁ x₂ ×ˢ Set.Ioc 0 T₀)),
          q ∈ Set.Ioc x₁ x₂ ×ˢ Set.Ioc 0 T₀ :=
        ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
      have heq_m : μ.prod ν₂ = (volume.prod volume).restrict (Set.Ioc x₁ x₂ ×ˢ Set.Ioc 0 T₀) := by
        dsimp only [μ, ν₂]
        rw [Measure.prod_restrict]
      rw [heq_m]
      exact hprod.mono fun _ hq ↦ hq.2
    refine hg₂.aestronglyMeasurable.congr ?_
    filter_upwards [hae] with q hq
    dsimp only [Function.uncurry, g₂, f₂]
    have h0 : (if 0 ≤ q.2 then bdryCharCurve ρ₀ u₀ ρ_b u_b q.2 t else 0) =
        bdryCharCurve ρ₀ u₀ ρ_b u_b q.2 t := by simp [hq.1.le]
    rw [h0]
  have hf₂_w : Integrable (fun ξ ↦ ρ_b ξ * u_b ξ ^ 2) ν₂ :=
    (intervalIntegrable_rhob_mul_ub_sq hρb_meas hub_meas hρb_bdd hub_bdd le_rfl hT₀_nn).1
  have hf₂_int : Integrable (Function.uncurry f₂) (μ.prod ν₂) := by
    refine integrable_uncurry_of_bound hf₂_meas hf₂_w (C := 1) ?_
    refine Eventually.of_forall fun ⟨x, ξ⟩ ↦ ?_
    dsimp only [f₂]
    rw [abs_mul, one_mul]
    have hif : |if x < bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t then (1 : ℝ) else 0| ≤ 1 := by
      split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_left hif (abs_nonneg _)).trans_eq (mul_one _)
  have hne_ae : ∀ᵐ x ∂μ, x ≠ equalLeft ρ₀ u₀ ρ_b u_b t :=
    ae_restrict_of_ae (MeasureTheory.ae_iff.mpr (by simp [ne_eq]))
  have hrew_neg : -(∫ x in x₁..x₂, momentumPotential ρ₀ u₀ ρ_b u_b x t) =
      ∫ x, ((∫ η, f₁ x η ∂ν₁) + (∫ ξ, f₂ x ξ ∂ν₂)) ∂μ := by
    rw [intervalIntegral.integral_of_le hx₁₂, ← MeasureTheory.integral_neg]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_ae] with x hx hne
    have hm := momentumPotential_eq_fubini_of_ne_equalLeft hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (hx₁.trans hx.1) hx.2 ht hne hR₀ hT₀
    rw [hm, intervalIntegral.integral_of_le hR₀_nn, intervalIntegral.integral_of_le hT₀_nn]
    have hneg1 : (∫ η, f₁ x η ∂ν₁) =
        -∫ η in Set.Ioc (0 : ℝ) R₀,
          ρ₀ η * u₀ η * (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0) := by
      dsimp only [f₁, ν₁]
      exact MeasureTheory.integral_neg _
    rw [hneg1]
    dsimp only [f₂, ν₂]
    ring
  have hf₁_left : Integrable (fun x ↦ ∫ η, f₁ x η ∂ν₁) μ := hf₁_int.integral_prod_left
  have hf₂_left : Integrable (fun x ↦ ∫ ξ, f₂ x ξ ∂ν₂) μ := hf₂_int.integral_prod_left
  have hswap₁ : (∫ x, (∫ η, f₁ x η ∂ν₁) ∂μ) = ∫ η, (∫ x, f₁ x η ∂μ) ∂ν₁ :=
    MeasureTheory.integral_integral_swap hf₁_int
  have hswap₂ : (∫ x, (∫ ξ, f₂ x ξ ∂ν₂) ∂μ) = ∫ ξ, (∫ x, f₂ x ξ ∂μ) ∂ν₂ :=
    MeasureTheory.integral_integral_swap hf₂_int
  rw [hrew_neg, MeasureTheory.integral_add hf₁_left hf₂_left, hswap₁, hswap₂]
  have h1 : (∫ η, (∫ x, f₁ x η ∂μ) ∂ν₁) =
      (∫ η in (0 : ℝ)..R₀, ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x₂) 0) -
        ∫ η in (0 : ℝ)..R₀, ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x₁) 0 := by
    have heq : ∀ η : ℝ, (∫ x, f₁ x η ∂μ) =
        ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x₂) 0 -
          ρ₀ η * u₀ η * min (initCharCurve ρ₀ u₀ ρ_b u_b η t - x₁) 0 := fun η ↦ by
      dsimp only [f₁]
      simp_rw [show ∀ x : ℝ,
          -(ρ₀ η * u₀ η * (if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0)) =
            (ρ₀ η * u₀ η) * -(if initCharCurve ρ₀ u₀ ρ_b u_b η t < x then (1 : ℝ) else 0)
          by intro x; ring]
      change (∫ x in Set.Ioc x₁ x₂, _) = _
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hx₁₂,
        intervalIntegral_neg_indicator_lt_eq x₁ x₂ (initCharCurve ρ₀ u₀ ρ_b u_b η t) hx₁₂]
      ring
    simp_rw [heq]
    have hi2 := (intervalIntegrable_initActionTrunc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x := x₂) (t := t) le_rfl hR₀_nn).1
    have hi1 := (intervalIntegrable_initActionTrunc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x := x₁) (t := t) le_rfl hR₀_nn).1
    rw [MeasureTheory.integral_sub hi2 hi1, intervalIntegral.integral_of_le hR₀_nn,
      intervalIntegral.integral_of_le hR₀_nn]
  have h2 : (∫ ξ, (∫ x, f₂ x ξ ∂μ) ∂ν₂) =
      (∫ ξ in (0 : ℝ)..T₀, ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x₁) 0) -
        ∫ ξ in (0 : ℝ)..T₀, ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x₂) 0 := by
    have heq : ∀ ξ : ℝ, (∫ x, f₂ x ξ ∂μ) =
        ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x₁) 0 -
          ρ_b ξ * u_b ξ ^ 2 * max (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t - x₂) 0 := fun ξ ↦ by
      dsimp only [f₂]
      change (∫ x in Set.Ioc x₁ x₂, _) = _
      rw [MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hx₁₂,
        intervalIntegral_indicator_gt_eq x₁ x₂ (bdryCharCurve ρ₀ u₀ ρ_b u_b ξ t) hx₁₂]
      ring
    simp_rw [heq]
    have hi1 := (intervalIntegrable_bdryActionTrunc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x := x₁) ht.le le_rfl hT₀_nn).1
    have hi2 := (intervalIntegrable_bdryActionTrunc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd (x := x₂) ht.le le_rfl hT₀_nn).1
    rw [MeasureTheory.integral_sub hi1 hi2, intervalIntegral.integral_of_le hT₀_nn,
      intervalIntegral.integral_of_le hT₀_nn]
  rw [h1, h2, actionFubini_def, actionFubini_def]
  ring

/-- Joint Borel measurability of `actionFubini R₀ T₀` on `ℝ × ℝ` for nonnegative cutoffs
`R₀, T₀ ≥ 0`. -/
theorem measurable_actionFubini {R₀ T₀ : ℝ} (hR₀ : 0 ≤ R₀) (hT₀ : 0 ≤ T₀) :
    Measurable fun p : ℝ × ℝ ↦ actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ p.1 p.2 := by
  have hm_X := measurable_initCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas
    hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  have hm_Y := measurable_ite_bdryCharCurve_prod hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd
  let f₁ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    ρ₀ q.1 * u₀ q.1 * min (initCharCurve ρ₀ u₀ ρ_b u_b q.1 q.2.2 - q.2.1) 0
  have hf₁ : Measurable f₁ :=
    ((hρ₀_meas.mul hu₀_meas).comp measurable_fst).mul
      ((((hm_X.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).sub
        (measurable_fst.comp measurable_snd))).min measurable_const)
  have hm₁ : Measurable fun p : ℝ × ℝ ↦ ∫ η in Set.Ioc (0 : ℝ) R₀, f₁ (η, p) :=
    hf₁.stronglyMeasurable.integral_prod_left'.measurable
  let f₂ : ℝ × (ℝ × ℝ) → ℝ := fun q ↦
    ρ_b q.1 * u_b q.1 ^ 2 *
      max ((if 0 ≤ q.1 then bdryCharCurve ρ₀ u₀ ρ_b u_b q.1 q.2.2 else 0) - q.2.1) 0
  have hf₂ : Measurable f₂ :=
    ((hρb_meas.mul (hub_meas.pow_const 2)).comp measurable_fst).mul
      ((((hm_Y.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).sub
        (measurable_fst.comp measurable_snd))).max measurable_const)
  have hm₂ : Measurable fun p : ℝ × ℝ ↦ ∫ ξ in Set.Ioc (0 : ℝ) T₀, f₂ (ξ, p) :=
    hf₂.stronglyMeasurable.integral_prod_left'.measurable
  have heq : (fun p : ℝ × ℝ ↦ actionFubini ρ₀ u₀ ρ_b u_b R₀ T₀ p.1 p.2) =
      fun p : ℝ × ℝ ↦
        (∫ η in Set.Ioc (0 : ℝ) R₀, f₁ (η, p)) - ∫ ξ in Set.Ioc (0 : ℝ) T₀, f₂ (ξ, p) := by
    ext p
    rw [actionFubini_def, intervalIntegral.integral_of_le hR₀,
      intervalIntegral.integral_of_le hT₀]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun ξ hξ ↦ ?_
    simp [f₂, hξ.1.le]
  rw [heq]
  exact hm₁.sub hm₂

end FubiniSpatialIdentity

end Papers.arxiv_2104_10537
