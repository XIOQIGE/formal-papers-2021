module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative
public import Papers.arxiv_2101_05532.SupercriticalFlow

import Papers.arxiv_2101_05532.ChartInstability
import Papers.arxiv_2101_05532.ChartStability
import Papers.arxiv_2101_05532.ChartU1Equilibria
import Papers.arxiv_2101_05532.SupercriticalConvergence
import Papers.arxiv_2101_05532.SupercriticalTraps

/-!
# Supercritical Basins, Upper-Hemisphere Trichotomy, and Stable-Manifold Separation

Open-upper-hemisphere $\omega$-limit trichotomy (`basinP1`, `stableManifoldP0`, `basinNegP3`),
openness of the two basins, and topological separation of `upperHemisphere` by $W^s(P_0)$ in the
supercritical regime ($k_2 e_T < k_0$, `arXiv:2101.05532v1`, §6 Remark, lines 740--742, parts
(a) and (c)).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.basinP1`,
  `Papers.arxiv_2101_05532.ReactionRates.basinNegP3`,
  `Papers.arxiv_2101_05532.ReactionRates.stableManifoldP0`.
* `Papers.arxiv_2101_05532.ReactionRates.sphere_upper_hemisphere_trichotomy`: part (a).
* `Papers.arxiv_2101_05532.ReactionRates.isOpen_basinP1_upperHemisphere`,
  `Papers.arxiv_2101_05532.ReactionRates.isOpen_basinNegP3_upperHemisphere`,
  `Papers.arxiv_2101_05532.ReactionRates.stableManifoldP0_separates_basins`: part (c).

## Source correspondence

* `openMM1.tex` §6, Remark (lines 740--742): parts (a) and (c).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

/-! ### 1. Supercritical Basins and Forward/Backward Flow Invariance -/

/-- Basin of attraction of `equatorP1` in `upperHemisphere`. -/
def basinP1 (r : ReactionRates) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X ∈ upperHemisphere | Tendsto (r.sphereSol X) atTop (𝓝 equatorP1)}

/-- Basin of attraction of `-equatorP3` in `upperHemisphere`. -/
def basinNegP3 (r : ReactionRates) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X ∈ upperHemisphere | Tendsto (r.sphereSol X) atTop (𝓝 (-equatorP3))}

/-- Stable manifold $W^s(P_0)$ in `upperHemisphere`. -/
def stableManifoldP0 (r : ReactionRates) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X ∈ upperHemisphere | Tendsto (r.sphereSol X) atTop (𝓝 (liftUpperHemisphere r.stationaryPt))}

theorem mem_basinP1_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ r.basinP1 ↔ X ∈ upperHemisphere ∧ Tendsto (r.sphereSol X) atTop (𝓝 equatorP1) := by rfl

theorem mem_basinNegP3_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ r.basinNegP3 ↔ X ∈ upperHemisphere ∧ Tendsto (r.sphereSol X) atTop (𝓝 (-equatorP3)) := by
  rfl

theorem mem_stableManifoldP0_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ r.stableManifoldP0 ↔ X ∈ upperHemisphere ∧
      Tendsto (r.sphereSol X) atTop (𝓝 (liftUpperHemisphere r.stationaryPt)) := by rfl

lemma sphereField_eq_shift (r : ReactionRates) {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ∀ σ, HasDerivAt γ₁ (r.sphereField (γ₁ σ)) σ)
    (h₂ : ∀ σ, HasDerivAt γ₂ (r.sphereField (γ₂ σ)) σ)
    {σ₁ σ₂ : ℝ} (heq : γ₁ σ₁ = γ₂ σ₂) (σ : ℝ) : γ₁ σ = γ₂ (σ + (σ₂ - σ₁)) := by
  obtain ⟨γ₀, _, _, _, huniq⟩ := r.existsUnique_globalSolution_sphereField (γ₁ σ₁)
  have hd₁ : ∀ s, HasDerivAt (fun t ↦ γ₁ (t + σ₁)) (r.sphereField (γ₁ (s + σ₁))) s := fun s ↦
    ((h₁ (s + σ₁)).scomp s ((hasDerivAt_id' s).add_const σ₁)).congr_deriv (one_smul _ _)
  have hd₂ : ∀ s, HasDerivAt (fun t ↦ γ₂ (t + σ₂)) (r.sphereField (γ₂ (s + σ₂))) s := fun s ↦
    ((h₂ (s + σ₂)).scomp s ((hasDerivAt_id' s).add_const σ₂)).congr_deriv (one_smul _ _)
  have h12 :=
    congrFun ((huniq _ (by simp) hd₁).trans (huniq _ (by simp [heq]) hd₂).symm) (σ - σ₁)
  rwa [sub_add_cancel, show σ - σ₁ + σ₂ = σ + (σ₂ - σ₁) by ring] at h12

lemma sphereField_eq_lift_of_hit (r : ReactionRates) {x₀ : ℝ × ℝ} (hf : r.field x₀ = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ σ, HasDerivAt γ (r.sphereField (γ σ)) σ)
    {σ₁ : ℝ} (h1 : γ σ₁ = liftUpperHemisphere x₀) (σ : ℝ) : γ σ = liftUpperHemisphere x₀ := by
  have hy : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt (fun _ ↦ x₀) (r.field x₀) univ u :=
    fun u _ ↦ hf ▸ hasDerivWithinAt_const u univ x₀
  have hsm := ((r.hasDerivWithinAt_liftUpperHemisphere_of_field hy
    (mem_univ (0 : ℝ))).hasDerivAt univ_mem).unique (hasDerivAt_const 0 _)
  have hz := (smul_eq_zero.mp hsm).resolve_left (Real.sqrt_pos.mpr (by positivity)).ne'
  exact r.sphereField_eq_shift (σ₂ := 0) hγ (fun s ↦ hz.symm ▸ hasDerivAt_const s _) h1 σ

private lemma sphereSol_tendsto_iff {r : ReactionRates} {X L : EuclideanSpace ℝ (Fin 3)}
    (t : ℝ) :
    Tendsto (r.sphereSol (r.sphereSol X t)) atTop (𝓝 L) ↔ Tendsto (r.sphereSol X) atTop (𝓝 L) := by
  have heq : r.sphereSol (r.sphereSol X t) = fun s ↦ r.sphereSol X (s + t) :=
    funext fun s ↦ (r.sphereSol_add X s t).symm
  rw [heq]
  refine ⟨fun h ↦ (h.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -t)))).congr
      (fun u ↦ by simp),
    fun h ↦ h.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := t)))⟩

theorem sphereSol_mem_basinP1_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ upperHemisphere) (t : ℝ) : r.sphereSol X t ∈ r.basinP1 ↔ X ∈ r.basinP1 := by
  simp only [mem_basinP1_iff, r.sphereSol_mem_upperHemisphere hX t, true_and, hX,
    r.sphereSol_tendsto_iff t]

theorem sphereSol_mem_basinNegP3_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ upperHemisphere) (t : ℝ) : r.sphereSol X t ∈ r.basinNegP3 ↔ X ∈ r.basinNegP3 := by
  simp only [mem_basinNegP3_iff, r.sphereSol_mem_upperHemisphere hX t, true_and, hX,
    r.sphereSol_tendsto_iff t]

theorem sphereSol_mem_stableManifoldP0_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ upperHemisphere) (t : ℝ) :
    r.sphereSol X t ∈ r.stableManifoldP0 ↔ X ∈ r.stableManifoldP0 := by
  simp only [mem_stableManifoldP0_iff, r.sphereSol_mem_upperHemisphere hX t, true_and, hX,
    r.sphereSol_tendsto_iff t]

theorem lift_stationaryPt_mem_stableManifoldP0 {r : ReactionRates} (_ : r.IsNonneg)
    (hgen : r.IsGeneric) : liftUpperHemisphere r.stationaryPt ∈ r.stableManifoldP0 := by
  have hf0 : r.field r.stationaryPt = 0 := by
    rw [← mem_stationarySet_iff_field, r.stationarySet_eq_singleton_of_isGeneric hgen]; simp
  refine ⟨liftUpperHemisphere_mem_upperHemisphere _, tendsto_const_nhds.congr fun t ↦ ?_⟩
  exact (r.sphereField_eq_lift_of_hit hf0 (r.hasDerivAt_sphereSol _) (r.sphereSol_zero _) t).symm

/-! ### 2. Basin Entry Lemmas and Open-Upper-Hemisphere Trichotomy (Part a) -/

lemma tendsto_sphereSol_equatorP1_of_le_eT {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hX₀ : X₀ ∈ upperHemisphere) (hc₀ : (centralProj X₀).2 ≤ r.eT) :
    X₀ ∈ r.basinP1 := by
  obtain ⟨x, hx, _, _, _, hP1⟩ := r.tendsto_equatorP1_of_le_eT hr hgen hcap hc₀
  let γ := r.sphereSol X₀
  have hX₀' := mem_upperHemisphere_iff.mp hX₀
  obtain ⟨T, _, _, hT_top, hγ_eq⟩ := r.sphere_eq_lift_reparam_Ici hx
    ((r.sphereSol_zero X₀).symm ▸ (liftUpperHemisphere_centralProj hX₀'.1 hX₀'.2).symm)
    (fun σ _ ↦ (r.hasDerivAt_sphereSol X₀ σ).hasDerivWithinAt)
  exact ⟨hX₀, (hP1.comp hT_top).congr'
    (eventually_ge_atTop 0 |>.mono fun σ hσ ↦ (hγ_eq σ hσ).symm)⟩

private lemma sphereSol_upperHemisphere_data {r : ReactionRates} {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hX₀ : X₀ ∈ upperHemisphere) :
    (∀ σ, r.sphereSol X₀ σ ∈ poincareSphere) ∧
    (∀ σ, 0 < r.sphereSol X₀ σ 2) ∧
    (∀ σ, HasDerivAt (fun s ↦ centralProj (r.sphereSol X₀ s))
      ((r.sphereSol X₀ σ 2) • r.field (centralProj (r.sphereSol X₀ σ))) σ) := by
  have hS : ∀ σ, r.sphereSol X₀ σ ∈ poincareSphere :=
    r.sphereSol_mem_poincareSphere (mem_upperHemisphere_iff.mp hX₀).1
  have h2 : ∀ σ, 0 < r.sphereSol X₀ σ 2 := fun σ ↦
    (mem_upperHemisphere_iff.mp (r.sphereSol_mem_upperHemisphere hX₀ σ)).2
  refine ⟨hS, h2, fun σ ↦
    (r.hasDerivWithinAt_centralProj_of_sphereField (fun s _ ↦ hS s) (fun s _ ↦ (h2 s).ne')
      (fun s _ ↦ (r.hasDerivAt_sphereSol X₀ s).hasDerivWithinAt) (mem_univ σ)).hasDerivAt
      univ_mem⟩

private lemma eventually_lt_of_deriv_neg_at_zero {f : ℝ → ℝ} {a d : ℝ}
    (hf : HasDerivAt f d 0) (hf0 : f 0 = a) (hd : d < 0) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), f σ < a := by
  have hslope := ((hasDerivAt_iff_tendsto_slope.mp hf).mono_left
    (nhdsWithin_mono (0 : ℝ) fun _ (hx : _ ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hx)).eventually
    (Iio_mem_nhds hd)
  filter_upwards [hslope, eventually_mem_nhdsWithin] with σ hlt (hσ : 0 < σ)
  have hsub : f σ - f 0 < 0 := by
    have hm := mul_neg_of_pos_of_neg hσ hlt
    simp only [slope_def_field, sub_zero] at hm
    rwa [mul_div_cancel₀ _ hσ.ne'] at hm
  linarith

private lemma eventually_gt_of_deriv_pos_at_zero {f : ℝ → ℝ} {a d : ℝ}
    (hf : HasDerivAt f d 0) (hf0 : f 0 = a) (hd : 0 < d) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), a < f σ := by
  have hev := eventually_lt_of_deriv_neg_at_zero (a := -a) hf.neg (by simp [hf0])
    (neg_lt_zero.mpr hd)
  exact hev.mono fun x hx ↦ by dsimp at hx; linarith

lemma tendsto_sphereSol_equatorP1_of_se {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hX₀ : X₀ ∈ upperHemisphere)
    (hse : (r.stationaryPt.1 ≤ (centralProj X₀).1 ∧ r.eT < (centralProj X₀).2 ∧
        (centralProj X₀).2 < r.stationaryPt.2) ∨
      (r.stationaryPt.1 < (centralProj X₀).1 ∧ (centralProj X₀).2 = r.stationaryPt.2)) :
    X₀ ∈ r.basinP1 := by
  obtain ⟨hk1, _, _, _, _, hc_gt, _, _, _, _, hc_id⟩ := supercritical_saddle_data hr hgen hcap
  obtain ⟨hS, h2, hy_d⟩ := r.sphereSol_upperHemisphere_data hX₀
  let γ := r.sphereSol X₀
  let y : ℝ → ℝ × ℝ := fun σ ↦ centralProj (γ σ)
  have hfrom : ∀ {σ₀ : ℝ}, r.stationaryPt.1 ≤ (y σ₀).1 → r.eT < (y σ₀).2 →
      (y σ₀).2 < r.stationaryPt.2 → X₀ ∈ r.basinP1 := fun {σ₀} hs₀ hc_g hc_l ↦ by
    obtain ⟨x, hx, _, _, hP1⟩ := exists_globalForward_of_seTrap hr hgen hcap hs₀ hc_g hc_l
    obtain ⟨T, _, _, hT_top, hγ_eq⟩ := r.sphere_eq_lift_reparam_Ici (γ := fun t ↦ γ (t + σ₀)) hx
      (by simpa [zero_add] using (liftUpperHemisphere_centralProj (hS σ₀) (h2 σ₀)).symm)
      fun σ _ ↦
        (((r.hasDerivAt_sphereSol X₀ (σ + σ₀)).scomp σ
          ((hasDerivAt_id' σ).add_const σ₀)).congr_deriv (one_smul _ _)).hasDerivWithinAt
    have hlim : Tendsto (fun t ↦ γ (t + σ₀)) atTop (𝓝 equatorP1) :=
      (hP1.comp hT_top).congr' (eventually_ge_atTop 0 |>.mono fun σ hσ ↦ (hγ_eq σ hσ).symm)
    exact ⟨hX₀, (hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -σ₀)))).congr
      fun t ↦ by simp [γ]⟩
  rcases hse with ⟨hs₀, hc_g, hc_l⟩ | ⟨hs₀, hc_eq⟩
  · exact hfrom (σ₀ := 0) (by simpa [y, γ, r.sphereSol_zero] using hs₀)
      (by simpa [y, γ, r.sphereSol_zero] using hc_g)
      (by simpa [y, γ, r.sphereSol_zero] using hc_l)
  · have hy0 : y 0 = centralProj X₀ := by dsimp only [y, γ]; rw [r.sphereSol_zero]
    have h1d : HasDerivAt (fun σ ↦ (y σ).1) (γ 0 2 * r.sDot (y 0).1 (y 0).2) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hy_d 0)).congr_deriv
        (by rw [field_apply]; rfl)
    have h2d : HasDerivAt (fun σ ↦ (y σ).2) (γ 0 2 * r.cDot (y 0).1 (y 0).2) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hy_d 0)).congr_deriv
        (by rw [field_apply]; rfl)
    have hcd0 : r.cDot (y 0).1 (y 0).2 < 0 := by
      rw [hc_id, hy0, hc_eq, sub_self, mul_zero, zero_sub, neg_lt_zero]
      exact mul_pos (mul_pos hk1 (sub_pos.mpr hc_gt)) (sub_pos.mpr hs₀)
    have hev_c := eventually_lt_of_deriv_neg_at_zero h2d (by rw [hy0, hc_eq])
      (mul_neg_of_pos_of_neg (h2 0) hcd0)
    have hev_s : ∀ᶠ σ in 𝓝[>] (0 : ℝ), r.stationaryPt.1 < (y σ).1 :=
      (h1d.continuousAt.continuousWithinAt.tendsto.eventually
        (Ioi_mem_nhds (by rwa [hy0] : r.stationaryPt.1 < (y 0).1)))
    have hev_e : ∀ᶠ σ in 𝓝[>] (0 : ℝ), r.eT < (y σ).2 :=
      (h2d.continuousAt.continuousWithinAt.tendsto.eventually
        (Ioi_mem_nhds (by rwa [hy0, hc_eq] : r.eT < (y 0).2)))
    have hall : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        0 < σ ∧ r.stationaryPt.1 < (y σ).1 ∧ r.eT < (y σ).2 ∧ (y σ).2 < r.stationaryPt.2 :=
      eventually_mem_nhdsWithin.and (hev_s.and (hev_e.and hev_c))
    obtain ⟨σ₀, _, hs0, hc0, hc1⟩ := hall.exists
    exact hfrom hs0.le hc0 hc1

lemma tendsto_sphereSol_negP3_of_nw {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hX₀ : X₀ ∈ upperHemisphere)
    (hnw : ((centralProj X₀).1 < r.stationaryPt.1 ∧ r.stationaryPt.2 < (centralProj X₀).2) ∨
      ((centralProj X₀).1 = r.stationaryPt.1 ∧ r.stationaryPt.2 < (centralProj X₀).2) ∨
      ((centralProj X₀).1 < r.stationaryPt.1 ∧ (centralProj X₀).2 = r.stationaryPt.2)) :
    X₀ ∈ r.basinNegP3 := by
  obtain ⟨hk1, _, _, _, _, hc_gt, _, _, hb1_le, hs_id, hc_id⟩ :=
    supercritical_saddle_data hr hgen hcap
  obtain ⟨hS, h2, hy_d⟩ := r.sphereSol_upperHemisphere_data hX₀
  let γ := r.sphereSol X₀
  let y : ℝ → ℝ × ℝ := fun σ ↦ centralProj (γ σ)
  have hfrom : ∀ {σ₀ : ℝ}, (y σ₀).1 < r.stationaryPt.1 → r.stationaryPt.2 < (y σ₀).2 →
      X₀ ∈ r.basinNegP3 := fun {σ₀} hs₀ hc₀ ↦ by
    have hd_sh : ∀ σ, HasDerivAt (fun t ↦ γ (t + σ₀)) (r.sphereField (γ (σ + σ₀))) σ := fun σ ↦
      ((r.hasDerivAt_sphereSol X₀ (σ + σ₀)).scomp σ
        ((hasDerivAt_id' σ).add_const σ₀)).congr_deriv (one_smul _ _)
    obtain ⟨_, hlim⟩ := tendsto_neg_equatorP3_of_nwTrap hr hgen hcap hd_sh
      (fun s ↦ hS (s + σ₀)) (fun s ↦ h2 (s + σ₀))
      (by simpa [y, zero_add] using hs₀) (by simpa [y, zero_add] using hc₀)
    exact ⟨hX₀, (hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -σ₀)))).congr
      fun t ↦ by simp [γ]⟩
  have hy0 : y 0 = centralProj X₀ := by dsimp only [y, γ]; rw [r.sphereSol_zero]
  have h1d : HasDerivAt (fun σ ↦ (y σ).1) (γ 0 2 * r.sDot (y 0).1 (y 0).2) 0 :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hy_d 0)).congr_deriv
      (by rw [field_apply]; rfl)
  have h2d : HasDerivAt (fun σ ↦ (y σ).2) (γ 0 2 * r.cDot (y 0).1 (y 0).2) 0 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (hy_d 0)).congr_deriv
      (by rw [field_apply]; rfl)
  rcases hnw with ⟨hs₀, hc₀⟩ | ⟨hs_eq, hc₀⟩ | ⟨hs₀, hc_eq⟩
  · exact hfrom (by rwa [hy0]) (by rwa [hy0])
  · have hsd0' : γ 0 2 * r.sDot (y 0).1 (y 0).2 < 0 := by
      have hlin := hs_id (y 0).1 (y 0).2
      rw [hy0, hs_eq, sub_self, mul_zero, sub_zero] at hlin
      exact mul_neg_of_pos_of_neg (h2 0) (by rw [hy0, hs_eq, hlin]; nlinarith)
    have hev_s := eventually_lt_of_deriv_neg_at_zero h1d (by rw [hy0, hs_eq]) hsd0'
    have hev_c : ∀ᶠ σ in 𝓝[>] (0 : ℝ), r.stationaryPt.2 < (y σ).2 :=
      h2d.continuousAt.continuousWithinAt.tendsto.eventually (Ioi_mem_nhds (by rwa [hy0]))
    have hall : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        0 < σ ∧ (y σ).1 < r.stationaryPt.1 ∧ r.stationaryPt.2 < (y σ).2 :=
      eventually_mem_nhdsWithin.and (hev_s.and hev_c)
    obtain ⟨σ₀, _, hs0, hc0⟩ := hall.exists
    exact hfrom hs0 hc0
  · have hcd0' : 0 < γ 0 2 * r.cDot (y 0).1 (y 0).2 := by
      have hlin := hc_id (y 0).1 (y 0).2
      rw [hy0, hc_eq, sub_self, mul_zero, zero_sub] at hlin
      exact mul_pos (h2 0) (by rw [hy0, hc_eq, hlin]; nlinarith [mul_pos hk1 (sub_pos.mpr hc_gt)])
    have hev_c := eventually_gt_of_deriv_pos_at_zero h2d (by rw [hy0, hc_eq]) hcd0'
    have hev_s : ∀ᶠ σ in 𝓝[>] (0 : ℝ), (y σ).1 < r.stationaryPt.1 :=
      h1d.continuousAt.continuousWithinAt.tendsto.eventually (Iio_mem_nhds (by rwa [hy0]))
    have hall : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        0 < σ ∧ (y σ).1 < r.stationaryPt.1 ∧ r.stationaryPt.2 < (y σ).2 :=
      eventually_mem_nhdsWithin.and (hev_s.and hev_c)
    obtain ⟨σ₀, _, hs0, hc0⟩ := hall.exists
    exact hfrom hs0 hc0

private lemma tendsto_of_monotoneOn_Ici {f : ℝ → ℝ} (hmono : MonotoneOn f (Ici 0))
    {B : ℝ} (hbdd : ∀ u ≥ 0, f u ≤ B) :
    Tendsto f atTop (𝓝 (⨆ x : ℝ, f (max x 0))) := by
  have hm : Monotone (fun x : ℝ ↦ f (max x 0)) := fun a b hab ↦
    hmono (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hba : BddAbove (range (fun x : ℝ ↦ f (max x 0))) :=
    ⟨B, forall_mem_range.mpr fun x ↦ hbdd (max x 0) (le_max_right x 0)⟩
  exact (tendsto_atTop_ciSup hm hba).congr'
    (eventually_ge_atTop 0 |>.mono fun x hx ↦ by simp [max_eq_left hx])

private lemma tendsto_of_antitoneOn_Ici {f : ℝ → ℝ} (hanti : AntitoneOn f (Ici 0))
    {A : ℝ} (hbdd : ∀ u ≥ 0, A ≤ f u) :
    Tendsto f atTop (𝓝 (⨅ x : ℝ, f (max x 0))) := by
  have ha : Antitone (fun x : ℝ ↦ f (max x 0)) := fun a b hab ↦
    hanti (le_max_right a 0) (le_max_right b 0) (max_le_max hab le_rfl)
  have hbb : BddBelow (range (fun x : ℝ ↦ f (max x 0))) :=
    ⟨A, forall_mem_range.mpr fun x ↦ hbdd (max x 0) (le_max_right x 0)⟩
  exact (tendsto_atTop_ciInf ha hbb).congr'
    (eventually_ge_atTop 0 |>.mono fun x hx ↦ by simp [max_eq_left hx])

private lemma centralProj_sphereSol_ne_stationaryPt {r : ReactionRates}
    (hf0 : r.field r.stationaryPt = 0) {X₀ : EuclideanSpace ℝ (Fin 3)}
    (hX₀ : X₀ ∈ upperHemisphere) (hne : centralProj X₀ ≠ r.stationaryPt) (σ : ℝ) :
    centralProj (r.sphereSol X₀ σ) ≠ r.stationaryPt := fun heq ↦ by
  have hS : r.sphereSol X₀ σ ∈ poincareSphere :=
    r.sphereSol_mem_poincareSphere (mem_upperHemisphere_iff.mp hX₀).1 σ
  have h2 : 0 < (r.sphereSol X₀ σ) 2 :=
    (mem_upperHemisphere_iff.mp (r.sphereSol_mem_upperHemisphere hX₀ σ)).2
  have hhit : r.sphereSol X₀ σ = liftUpperHemisphere r.stationaryPt := by
    rw [← liftUpperHemisphere_centralProj hS h2, heq]
  have h0 := r.sphereField_eq_lift_of_hit hf0 (r.hasDerivAt_sphereSol X₀) hhit 0
  rw [r.sphereSol_zero] at h0
  exact hne (by simp [h0])

/-- **§6 Remark (part a) — Open-upper-hemisphere $\omega$-limit trichotomy**: under nonnegative
generic parameters in the supercritical regime ($k_2 e_T < k_0$), every point $X_0$ in
`upperHemisphere` belongs to `basinP1`, `stableManifoldP0`, or `basinNegP3`, and these three
sets are pairwise disjoint. -/
theorem sphere_upper_hemisphere_trichotomy {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    r.basinP1 ∪ r.stableManifoldP0 ∪ r.basinNegP3 = upperHemisphere ∧
    Disjoint r.basinP1 r.stableManifoldP0 ∧
    Disjoint r.basinP1 r.basinNegP3 ∧
    Disjoint r.stableManifoldP0 r.basinNegP3 := by
  obtain ⟨_, hk2, _, _, _, hc_gt, hf0, _, _, _, _⟩ := supercritical_saddle_data hr hgen hcap
  have hunion : r.basinP1 ∪ r.stableManifoldP0 ∪ r.basinNegP3 = upperHemisphere := by
    refine Subset.antisymm (fun _ hX ↦ by rcases hX with (h | h) | h <;> exact h.1)
      fun X₀ hX₀ ↦ ?_
    set s₀ := (centralProj X₀).1; set c₀ := (centralProj X₀).2
    by_cases hle_eT : c₀ ≤ r.eT
    · exact Or.inl (Or.inl (r.tendsto_sphereSol_equatorP1_of_le_eT hr hgen hcap hX₀ hle_eT))
    push Not at hle_eT
    by_cases hse : (r.stationaryPt.1 ≤ s₀ ∧ c₀ < r.stationaryPt.2) ∨
        (r.stationaryPt.1 < s₀ ∧ c₀ = r.stationaryPt.2)
    · rcases hse with ⟨hs, hc⟩ | ⟨hs, hc⟩
      · exact Or.inl (Or.inl (r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap hX₀
          (Or.inl ⟨hs, hle_eT, hc⟩)))
      · exact Or.inl (Or.inl (r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap hX₀
          (Or.inr ⟨hs, hc⟩)))
    by_cases hnw : (s₀ < r.stationaryPt.1 ∧ r.stationaryPt.2 < c₀) ∨
        (s₀ = r.stationaryPt.1 ∧ r.stationaryPt.2 < c₀) ∨
        (s₀ < r.stationaryPt.1 ∧ c₀ = r.stationaryPt.2)
    · exact Or.inr (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap hX₀ hnw)
    by_cases hp0 : centralProj X₀ = r.stationaryPt
    · have hX_eq : X₀ = liftUpperHemisphere r.stationaryPt := by
        have hX₀' := mem_upperHemisphere_iff.mp hX₀
        rw [← liftUpperHemisphere_centralProj hX₀'.1 hX₀'.2, hp0]
      exact Or.inl (Or.inr (hX_eq ▸ r.lift_stationaryPt_mem_stableManifoldP0 hr hgen))
    obtain ⟨hS, h2, hy_d⟩ := r.sphereSol_upperHemisphere_data hX₀
    let γ := r.sphereSol X₀
    let y : ℝ → ℝ × ℝ := fun σ ↦ centralProj (γ σ)
    have hy0 : y 0 = centralProj X₀ := by dsimp only [y, γ]; rw [r.sphereSol_zero]
    have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun σ ↦ (hy_d σ).continuousAt
    have hsum_d : ∀ σ, HasDerivAt (fun s ↦ (y s).1 + (y s).2)
        (γ σ 2 * (r.k0 - r.k2 * (y σ).2)) σ := fun σ ↦ by
      have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hy_d σ)
      have h2' := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt σ (hy_d σ)
      refine (h1.add h2').congr_deriv ?_
      simp only [field_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [← mul_add, r.sDot_add_cDot]
    rcases le_or_gt r.stationaryPt.2 c₀ with hc_ge | hc_lt
    · have hc_gt0 : r.stationaryPt.2 < c₀ := lt_of_le_of_ne hc_ge fun heq ↦ by
        rcases lt_trichotomy s₀ r.stationaryPt.1 with hlt | heqs | hgt
        · exact hnw (Or.inr (Or.inr ⟨hlt, heq.symm⟩))
        · exact hp0 (Prod.ext heqs heq.symm)
        · exact hse (Or.inr ⟨hgt, heq.symm⟩)
      have hs_gt0 : r.stationaryPt.1 < s₀ := lt_of_not_ge fun hle ↦
        hnw ((le_iff_lt_or_eq.mp hle).elim
          (fun hlt ↦ Or.inl ⟨hlt, hc_gt0⟩) (fun heq ↦ Or.inr (Or.inl ⟨heq, hc_gt0⟩)))
      by_cases hexit : ∃ σ > 0, (y σ).1 ≤ r.stationaryPt.1 ∨ (y σ).2 ≤ r.stationaryPt.2
      · obtain ⟨σ, hσ, hbad⟩ := hexit
        let B : Set ℝ := Icc 0 σ ∩ {u | (y u).1 ≤ r.stationaryPt.1 ∨ (y u).2 ≤ r.stationaryPt.2}
        have hB_cl : IsClosed B := isClosed_Icc.inter <|
          (isClosed_le (continuous_fst.comp hy_cont) continuous_const).union
          (isClosed_le (continuous_snd.comp hy_cont) continuous_const)
        obtain ⟨σ₁, hσ₁B, hσ₁_pos, hlt⟩ := first_hit_closed_Icc hB_cl inter_subset_left
          (fun h ↦ by rcases h.2 with h1 | h2 <;> [linarith [hy0 ▸ h1]; linarith [hy0 ▸ h2]])
          ⟨σ, ⟨hσ.le, le_rfl⟩, hbad⟩
        have hstay_ge : ∀ u ∈ Ico 0 σ₁,
            r.stationaryPt.1 < (y u).1 ∧ r.stationaryPt.2 < (y u).2 := fun u hu ↦ by
          by_contra hnot
          refine hlt u hu ⟨⟨hu.1, hu.2.le.trans hσ₁B.1.2⟩, ?_⟩
          by_cases h1 : (y u).1 ≤ r.stationaryPt.1
          · exact Or.inl h1
          · exact Or.inr (le_of_not_gt fun h2 ↦ hnot ⟨lt_of_not_ge h1, h2⟩)
        have hge_s : r.stationaryPt.1 ≤ (y σ₁).1 :=
          ge_of_tendsto ((continuous_fst.comp hy_cont).continuousAt.mono_left
            (nhdsWithin_le_nhds (s := Iio σ₁)))
            (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hσ₁_pos)
              fun u hu1 hu2 ↦ (hstay_ge u ⟨hu1.le, hu2⟩).1.le)
        have hge_c : r.stationaryPt.2 ≤ (y σ₁).2 :=
          ge_of_tendsto ((continuous_snd.comp hy_cont).continuousAt.mono_left
            (nhdsWithin_le_nhds (s := Iio σ₁)))
            (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hσ₁_pos)
              fun u hu1 hu2 ↦ (hstay_ge u ⟨hu1.le, hu2⟩).2.le)
        have hne_P0 : y σ₁ ≠ r.stationaryPt :=
          r.centralProj_sphereSol_ne_stationaryPt hf0 hX₀ hp0 σ₁
        have hU₁ : γ σ₁ ∈ upperHemisphere := r.sphereSol_mem_upperHemisphere hX₀ σ₁
        rcases hσ₁B.2 with hs_le | hc_le
        · have hs_eq : (y σ₁).1 = r.stationaryPt.1 := le_antisymm hs_le hge_s
          have hc_gt1 : r.stationaryPt.2 < (y σ₁).2 :=
            lt_of_le_of_ne hge_c fun heq ↦ hne_P0 (Prod.ext hs_eq heq.symm)
          exact Or.inr ((r.sphereSol_mem_basinNegP3_iff hX₀ σ₁).mp <|
            r.tendsto_sphereSol_negP3_of_nw hr hgen hcap hU₁ (Or.inr (Or.inl ⟨hs_eq, hc_gt1⟩)))
        · have hc_eq : (y σ₁).2 = r.stationaryPt.2 := le_antisymm hc_le hge_c
          have hs_gt1 : r.stationaryPt.1 < (y σ₁).1 :=
            lt_of_le_of_ne hge_s fun heq ↦ hne_P0 (Prod.ext heq.symm hc_eq)
          exact Or.inl (Or.inl ((r.sphereSol_mem_basinP1_iff hX₀ σ₁).mp <|
            r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap hU₁ (Or.inr ⟨hs_gt1, hc_eq⟩)))
      · push Not at hexit
        have hstay_all : ∀ u ≥ 0, r.stationaryPt.1 < (y u).1 ∧ r.stationaryPt.2 < (y u).2 :=
          fun u hu ↦ (eq_or_lt_of_le hu).elim (fun h ↦ h ▸ hy0 ▸ ⟨hs_gt0, hc_gt0⟩) fun hgt ↦
            hexit u hgt
        have hanti : AntitoneOn (fun u ↦ (y u).1 + (y u).2) (Ici 0) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
            (fun u _ ↦ (hsum_d u).continuousAt.continuousWithinAt)
            (fun u _ ↦ (hsum_d u).hasDerivWithinAt.mono interior_subset) fun u hu ↦ by
              have hc := (hstay_all u (interior_subset hu)).2
              rw [stationaryPt_snd, div_lt_iff₀ hk2] at hc
              exact mul_nonpos_of_nonneg_of_nonpos (h2 u).le (by linarith)
        have hsum_lim := tendsto_of_antitoneOn_Ici hanti fun u hu ↦
          add_le_add (hstay_all u hu).1.le (hstay_all u hu).2.le
        let K : Set (ℝ × ℝ) := Icc r.stationaryPt.1 (s₀ + c₀ - r.stationaryPt.2) ×ˢ
          Icc r.stationaryPt.2 (s₀ + c₀ - r.stationaryPt.1)
        have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
        have hyK : ∀ u ≥ 0, y u ∈ K := fun u hu ↦ by
          have hle := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
          dsimp only at hle; rw [hy0] at hle
          exact ⟨⟨(hstay_all u hu).1.le, by linarith [(hstay_all u hu).2]⟩,
            ⟨(hstay_all u hu).2.le, by linarith [(hstay_all u hu).1]⟩⟩
        exact Or.inl (Or.inr ⟨hX₀, tendsto_stationaryPt_of_compact_orbit hr hgen hcap
          (r.hasDerivAt_sphereSol X₀) hS h2 hK hyK hsum_lim⟩)
    · have hs_lt0 : s₀ < r.stationaryPt.1 :=
        lt_of_not_ge fun hs_ge ↦ hse (Or.inl ⟨hs_ge, hc_lt⟩)
      by_cases hexit :
          ∃ σ > 0, r.stationaryPt.1 ≤ (y σ).1 ∨ r.stationaryPt.2 ≤ (y σ).2 ∨ (y σ).2 ≤ r.eT
      · obtain ⟨σ, hσ, hbad⟩ := hexit
        let B : Set ℝ := Icc 0 σ ∩
          {u | r.stationaryPt.1 ≤ (y u).1 ∨ r.stationaryPt.2 ≤ (y u).2 ∨ (y u).2 ≤ r.eT}
        have hB_cl : IsClosed B := isClosed_Icc.inter <|
          (isClosed_le (continuous_const : Continuous (fun _ : ℝ ↦ r.stationaryPt.1))
            (continuous_fst.comp hy_cont)).union
            ((isClosed_le (continuous_const : Continuous (fun _ : ℝ ↦ r.stationaryPt.2))
              (continuous_snd.comp hy_cont)).union
            (isClosed_le (continuous_snd.comp hy_cont)
              (continuous_const : Continuous (fun _ : ℝ ↦ r.eT))))
        obtain ⟨σ₁, hσ₁B, hσ₁_pos, hlt⟩ := first_hit_closed_Icc hB_cl inter_subset_left
          (fun h ↦ by rcases h.2 with h1 | h2 | h3 <;>
            [linarith [hy0 ▸ h1]; linarith [hy0 ▸ h2]; linarith [hy0 ▸ h3]])
          ⟨σ, ⟨hσ.le, le_rfl⟩, hbad⟩
        have hstay_in : ∀ u ∈ Ico 0 σ₁,
            (y u).1 < r.stationaryPt.1 ∧ r.eT < (y u).2 ∧ (y u).2 < r.stationaryPt.2 :=
          fun u hu ↦ by
            by_contra hnot
            refine hlt u hu ⟨⟨hu.1, hu.2.le.trans hσ₁B.1.2⟩, ?_⟩
            by_cases h1 : r.stationaryPt.1 ≤ (y u).1
            · exact Or.inl h1
            · by_cases h2' : r.stationaryPt.2 ≤ (y u).2
              · exact Or.inr (Or.inl h2')
              · exact Or.inr (Or.inr (le_of_not_gt fun h3 ↦
                  hnot ⟨lt_of_not_ge h1, h3, lt_of_not_ge h2'⟩))
        have hle_s : (y σ₁).1 ≤ r.stationaryPt.1 :=
          le_of_tendsto ((continuous_fst.comp hy_cont).continuousAt.mono_left
            (nhdsWithin_le_nhds (s := Iio σ₁)))
            (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hσ₁_pos)
              fun u hu1 hu2 ↦ (hstay_in u ⟨hu1.le, hu2⟩).1.le)
        have hle_c : (y σ₁).2 ≤ r.stationaryPt.2 :=
          le_of_tendsto ((continuous_snd.comp hy_cont).continuousAt.mono_left
            (nhdsWithin_le_nhds (s := Iio σ₁)))
            (eventually_nhdsWithin_iff.mpr <| Filter.eventually_of_mem (Ioi_mem_nhds hσ₁_pos)
              fun u hu1 hu2 ↦ (hstay_in u ⟨hu1.le, hu2⟩).2.2.le)
        have hne_P0 : y σ₁ ≠ r.stationaryPt :=
          r.centralProj_sphereSol_ne_stationaryPt hf0 hX₀ hp0 σ₁
        have hU₁ : γ σ₁ ∈ upperHemisphere := r.sphereSol_mem_upperHemisphere hX₀ σ₁
        by_cases hce : (y σ₁).2 ≤ r.eT
        · exact Or.inl (Or.inl ((r.sphereSol_mem_basinP1_iff hX₀ σ₁).mp <|
            r.tendsto_sphereSol_equatorP1_of_le_eT hr hgen hcap hU₁ hce))
        · push Not at hce
          rcases hσ₁B.2 with hs_ge | hc_ge | hc_le
          · have hs_eq : (y σ₁).1 = r.stationaryPt.1 := le_antisymm hle_s hs_ge
            have hc_lt1 : (y σ₁).2 < r.stationaryPt.2 :=
              lt_of_le_of_ne hle_c fun heq ↦ hne_P0 (Prod.ext hs_eq heq)
            exact Or.inl (Or.inl ((r.sphereSol_mem_basinP1_iff hX₀ σ₁).mp <|
              r.tendsto_sphereSol_equatorP1_of_se hr hgen hcap hU₁
                (Or.inl ⟨hs_eq.ge, hce, hc_lt1⟩)))
          · have hc_eq : (y σ₁).2 = r.stationaryPt.2 := le_antisymm hle_c hc_ge
            have hs_lt1 : (y σ₁).1 < r.stationaryPt.1 :=
              lt_of_le_of_ne hle_s fun heq ↦ hne_P0 (Prod.ext heq hc_eq)
            exact Or.inr ((r.sphereSol_mem_basinNegP3_iff hX₀ σ₁).mp <|
              r.tendsto_sphereSol_negP3_of_nw hr hgen hcap hU₁ (Or.inr (Or.inr ⟨hs_lt1, hc_eq⟩)))
          · exact absurd hc_le (not_le_of_gt hce)
      · push Not at hexit
        have hstay_all : ∀ u ≥ 0,
            (y u).1 < r.stationaryPt.1 ∧ r.eT < (y u).2 ∧ (y u).2 < r.stationaryPt.2 :=
          fun u hu ↦ (eq_or_lt_of_le hu).elim (fun h ↦ h ▸ hy0 ▸ ⟨hs_lt0, hle_eT, hc_lt⟩)
            fun hgt ↦ ⟨(hexit u hgt).1, (hexit u hgt).2.2, (hexit u hgt).2.1⟩
        have hmono : MonotoneOn (fun u ↦ (y u).1 + (y u).2) (Ici 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
            (fun u _ ↦ (hsum_d u).continuousAt.continuousWithinAt)
            (fun u _ ↦ (hsum_d u).hasDerivWithinAt.mono interior_subset) fun u hu ↦ by
              have hc := (hstay_all u (interior_subset hu)).2.2
              rw [stationaryPt_snd, lt_div_iff₀ hk2] at hc
              exact mul_nonneg (h2 u).le (by linarith)
        have hsum_lim := tendsto_of_monotoneOn_Ici hmono fun u hu ↦
          add_le_add (hstay_all u hu).1.le (hstay_all u hu).2.2.le
        let K : Set (ℝ × ℝ) :=
          Icc (s₀ + c₀ - r.stationaryPt.2) r.stationaryPt.1 ×ˢ Icc r.eT r.stationaryPt.2
        have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
        have hyK : ∀ u ≥ 0, y u ∈ K := fun u hu ↦ by
          have hle := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu) hu
          dsimp only at hle; rw [hy0] at hle
          exact ⟨⟨by linarith [(hstay_all u hu).2.2], (hstay_all u hu).1.le⟩,
            ⟨(hstay_all u hu).2.1.le, (hstay_all u hu).2.2.le⟩⟩
        exact Or.inl (Or.inr ⟨hX₀, tendsto_stationaryPt_of_compact_orbit hr hgen hcap
          (r.hasDerivAt_sphereSol X₀) hS h2 hK hyK hsum_lim⟩)
  have h10 : Disjoint r.basinP1 r.stableManifoldP0 :=
    disjoint_left.mpr fun X h1 h0 ↦ by
      have heq := tendsto_nhds_unique h1.2 h0.2
      linarith [congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) heq,
        equatorP1_two, liftUpperHemisphere_two_pos r.stationaryPt]
  have h13 : Disjoint r.basinP1 r.basinNegP3 :=
    disjoint_left.mpr fun X h1 h3 ↦ by
      have heq := tendsto_nhds_unique h1.2 h3.2
      have h0 := congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 0) heq
      simp only [equatorP1_zero, PiLp.neg_apply, equatorP3_zero] at h0
      have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
      linarith
  have h03 : Disjoint r.stableManifoldP0 r.basinNegP3 :=
    disjoint_left.mpr fun X h0 h3 ↦ by
      have heq := tendsto_nhds_unique h0.2 h3.2
      have h2 := congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) heq
      simp only [PiLp.neg_apply, equatorP3_two, neg_zero] at h2
      linarith [liftUpperHemisphere_two_pos r.stationaryPt]
  exact ⟨hunion, h10, h13, h03⟩

/-! ### 3. Basin Openness and Separation by $W^s(P_0)$ (Part c) -/

private lemma isOpen_basin_of_asympStable {r : ReactionRates} {L : EuclideanSpace ℝ (Fin 3)}
    (hstab : IsSphereAsymptoticallyStableOn r.sphereField poincareSphere L) :
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      {X ∈ upperHemisphere | Tendsto (r.sphereSol X) atTop (𝓝 L)}) := by
  obtain ⟨_, δ, hδ, hattr⟩ := (isSphereAsymptoticallyStableOn_def _ _ _).mp hstab
  refine isOpen_iff_forall_mem_open.mpr fun X₀ hX₀ ↦ ?_
  obtain ⟨T, hT⟩ := (hX₀.2.eventually (ball_mem_nhds L (half_pos hδ))).exists
  obtain ⟨η, hη, hcont⟩ := Metric.continuousOn_iff.mp (r.continuous_sphereSol_at T) X₀.1
    (mem_upperHemisphere_iff.mp X₀.2).1 (δ / 2) (half_pos hδ)
  refine ⟨Subtype.val ⁻¹' ball X₀.1 η, fun X hX ↦ ⟨X.2, ?_⟩,
    isOpen_ball.preimage continuous_subtype_val, by simpa using hη⟩
  have hdist : ‖r.sphereSol X.1 T - L‖ < δ := by
    rw [← dist_eq_norm]
    exact ((dist_triangle _ (r.sphereSol X₀.1 T) _).trans_lt
      (add_lt_add (hcont X.1 (mem_upperHemisphere_iff.mp X.2).1 hX) hT)).trans_eq (add_halves δ)
  have hat := hattr (fun t ↦ r.sphereSol X.1 (t + T))
    (fun t ↦ ((r.hasDerivAt_sphereSol X.1 (t + T)).scomp t
      ((hasDerivAt_id' t).add_const T)).congr_deriv (one_smul _ _))
    (by simpa using r.sphereSol_mem_poincareSphere (mem_upperHemisphere_iff.mp X.2).1 T)
    (by simpa using hdist)
  exact (hat.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -T)))).congr
    fun u ↦ by simp

/-- In the supercritical regime ($k_2 e_T < k_0$) under nonnegative generic parameters, `basinP1`
is open in `upperHemisphere`. -/
theorem isOpen_basinP1_upperHemisphere {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (_ : r.k2 * r.eT < r.k0) :
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1) :=
  r.isOpen_basin_of_asympStable
    (isSphereAsymptoticallyStableOn_equatorP1_of_supercritical hr hgen ‹_›)

/-- In the supercritical regime ($k_2 e_T < k_0$) under nonnegative generic parameters,
`basinNegP3` is open in `upperHemisphere`. -/
theorem isOpen_basinNegP3_upperHemisphere {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (_ : r.k2 * r.eT < r.k0) :
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinNegP3) :=
  r.isOpen_basin_of_asympStable (isSphereAsymptoticallyStableOn_antipode_P3 hr hgen)

/-- **§6 Remark (part c) — Topological separation by $W^s(P_0)$**: in `upperHemisphere`,
the basins `basinP1` and `basinNegP3` are nonempty, disjoint, open, and separated, their union is
`upperHemisphere \ stableManifoldP0`, `stableManifoldP0` is closed in `upperHemisphere`, and every
continuous path in `upperHemisphere` from `basinP1` to `basinNegP3` meets `stableManifoldP0`. -/
theorem stableManifoldP0_separates_basins {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) :
    r.basinP1.Nonempty ∧ r.basinNegP3.Nonempty ∧ r.stableManifoldP0.Nonempty ∧
    upperHemisphere \ r.stableManifoldP0 = r.basinP1 ∪ r.basinNegP3 ∧
    Disjoint r.basinP1 r.basinNegP3 ∧
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1) ∧
    IsOpen ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinNegP3) ∧
    IsClosed ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      r.stableManifoldP0) ∧
    Disjoint (closure ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1))
      ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinNegP3) ∧
    Disjoint ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1)
      (closure ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinNegP3)) ∧
    ∀ p : ℝ → EuclideanSpace ℝ (Fin 3),
      ContinuousOn p (Icc 0 1) → MapsTo p (Icc 0 1) upperHemisphere →
      p 0 ∈ r.basinP1 → p 1 ∈ r.basinNegP3 →
      ∃ t ∈ Ioo (0 : ℝ) 1, p t ∈ r.stableManifoldP0 := by
  obtain ⟨hunion, h10, h13, h03⟩ := r.sphere_upper_hemisphere_trichotomy hr hgen hcap
  have hne1 : r.basinP1.Nonempty :=
    ⟨liftUpperHemisphere (0, r.eT), r.tendsto_sphereSol_equatorP1_of_le_eT hr hgen hcap
      (liftUpperHemisphere_mem_upperHemisphere _) (by simp)⟩
  have hne3 : r.basinNegP3.Nonempty :=
    ⟨liftUpperHemisphere (r.stationaryPt.1 - 1, r.stationaryPt.2 + 1),
      r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (liftUpperHemisphere_mem_upperHemisphere _)
        (Or.inl ⟨by simp, by simp⟩)⟩
  have hne0 : r.stableManifoldP0.Nonempty :=
    ⟨liftUpperHemisphere r.stationaryPt, r.lift_stationaryPt_mem_stableManifoldP0 hr hgen⟩
  have hdiff : upperHemisphere \ r.stableManifoldP0 = r.basinP1 ∪ r.basinNegP3 := by
    ext X; constructor
    · rintro ⟨hX, hn0⟩
      rw [← hunion] at hX
      rcases hX with (h1 | h0) | h3
      · exact Or.inl h1
      · exact absurd h0 hn0
      · exact Or.inr h3
    · rintro (h1 | h3)
      · exact ⟨h1.1, disjoint_left.mp h10 h1⟩
      · exact ⟨h3.1, disjoint_right.mp h03 h3⟩
  have ho1 := r.isOpen_basinP1_upperHemisphere hr hgen hcap
  have ho3 := r.isOpen_basinNegP3_upperHemisphere hr hgen hcap
  have hpre_d : Disjoint ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1)
      ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinNegP3) :=
    h13.preimage Subtype.val
  have hcl0 : IsClosed
      ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.stableManifoldP0) := by
    have heq : (Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.stableManifoldP0 =
        (((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1) ∪
          ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinNegP3))ᶜ := by
      ext x; simp only [mem_compl_iff, mem_union, mem_preimage]
      constructor
      · rintro hx (h1 | h3)
        · exact disjoint_left.mp h10 h1 hx
        · exact disjoint_right.mp h03 h3 hx
      · intro hnot
        let X := x.1
        have hx : X ∈ upperHemisphere := x.2
        rw [← hunion] at hx
        rcases hx with (h1 | h0) | h3
        · exact absurd (Or.inl h1) hnot
        · exact h0
        · exact absurd (Or.inr h3) hnot
    rw [heq]; exact (ho1.union ho3).isClosed_compl
  have hsep1 : Disjoint
      (closure ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1))
      ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinNegP3) :=
    disjoint_compl_left.mono_left
      (closure_minimal hpre_d.subset_compl_right ho3.isClosed_compl)
  have hsep2 : Disjoint
      ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1)
      (closure ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinNegP3)) :=
    disjoint_compl_right.mono_right
      (closure_minimal hpre_d.subset_compl_left ho1.isClosed_compl)
  refine ⟨hne1, hne3, hne0, hdiff, h13, ho1, ho3, hcl0, hsep1, hsep2,
    fun p hp hmaps hp0 hp1 ↦ ?_⟩
  by_contra hno; push Not at hno
  let q : Icc (0 : ℝ) 1 → upperHemisphere := fun t ↦ ⟨p t.1, hmaps t.2⟩
  have hq_cont : Continuous q := hp.domRestrict.subtype_mk _
  let V₁ : Set (Icc (0 : ℝ) 1) :=
    q ⁻¹' ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinP1)
  let V₂ : Set (Icc (0 : ℝ) 1) :=
    q ⁻¹' ((Subtype.val : upperHemisphere → EuclideanSpace ℝ (Fin 3)) ⁻¹' r.basinNegP3)
  have hV₁ : IsOpen V₁ := ho1.preimage hq_cont
  have hV₂ : IsOpen V₂ := ho3.preimage hq_cont
  have hcover : (univ : Set (Icc (0 : ℝ) 1)) ⊆ V₁ ∪ V₂ := fun t _ ↦ by
    have ht := hmaps t.2; rw [← hunion] at ht
    rcases ht with (h1 | h0) | h3
    · exact Or.inl h1
    · exfalso
      rcases eq_or_lt_of_le t.2.1 with h0' | h0'
      · exact disjoint_left.mp h10 (h0' ▸ hp0) (by simpa [q] using h0)
      · rcases eq_or_lt_of_le t.2.2 with h1' | h1'
        · exact disjoint_left.mp h03 h0 (h1'.symm ▸ hp1)
        · exact hno t.1 ⟨h0', h1'⟩ h0
    · exact Or.inr h3
  have hdisj : V₁ ∩ V₂ = ∅ := by
    ext t; simp only [V₁, V₂, mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false]
    intro ⟨h1, h2⟩; exact disjoint_left.mp h13 h1 h2
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp
    (isConnected_Icc zero_le_one).isPreconnected
  have hneV1 : (univ ∩ V₁).Nonempty := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, trivial, hp0⟩
  have hneV2 : (univ ∩ V₂).Nonempty := ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, trivial, hp1⟩
  exact (isPreconnected_iff_subset_of_disjoint.mp PreconnectedSpace.isPreconnected_univ
    V₁ V₂ hV₁ hV₂ hcover (by simpa using hdisj)).elim
    (fun hsub ↦ let ⟨t, _, ht⟩ := hneV2; disjoint_left.mp h13 (hsub trivial) ht)
    (fun hsub ↦ let ⟨t, _, ht⟩ := hneV1; disjoint_left.mp h13 ht (hsub trivial))

end ReactionRates

end Papers.arxiv_2101_05532
