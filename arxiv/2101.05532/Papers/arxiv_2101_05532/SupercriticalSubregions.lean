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

public import Mathlib.Dynamics.OmegaLimit
public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative
public import Papers.arxiv_2101_05532.SupercriticalBasins
public import Papers.arxiv_2101_05532.SupercriticalFlow

import Papers.arxiv_2101_05532.SupercriticalPortrait
import Papers.arxiv_2101_05532.SupercriticalStableManifold
import Papers.arxiv_2101_05532.SupercriticalTraps

/-!
# Supercritical $P_1$-Basin Subregions, Partition by $\gamma_0$, and Upper $\alpha$-Limit

Subregion definitions (`basinP1Upper` and `basinP1Lower`) of `basinP1` in the supercritical regime
$k_2 e_T < k_0$ (`arXiv:2101.05532v1`, §6 Remark, lines 740--742):
1. Every distinguished heteroclinic trajectory $\gamma_0 : P_0 \to P_1$ lies strictly inside
   $\{s > \widehat{s},\; c < \widehat{c}\}$.
2. `basinP1Upper`, `Set.range γ₀`, and `basinP1Lower` form a pairwise disjoint partition of
   `basinP1`.
3. Every trajectory in `basinP1Upper` converges to `equatorP2` as $t \to -\infty$ with
   `atBot` $\omega$-limit set `{equatorP2}` (with `c(t) → +∞`).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.basinP1Upper`,
  `Papers.arxiv_2101_05532.ReactionRates.basinP1Lower`.
* `ReactionRates.centralProj_trajectory_stationaryPt_to_equatorP1_mem_seBox`.
* `Papers.arxiv_2101_05532.ReactionRates.basinP1_subregions_partition`.
* `Papers.arxiv_2101_05532.ReactionRates.omegaLimit_atBot_eq_equatorP2_of_mem_basinP1Upper`.

## Source correspondence

* `openMM1.tex` §6, Remark (lines 740--742): subregions of `basinP1`, partition by $\gamma_0$,
  and $\{P_2\}$ $\alpha$-limit on the upper subregion.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function Matrix MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

lemma continuous_centralProj_of_upperHemisphere {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hU : ∀ t : ℝ, γ t ∈ upperHemisphere) (hcont : Continuous γ) :
    Continuous (fun t ↦ centralProj (γ t)) := by
  have hc (i : Fin 3) : Continuous (fun t ↦ γ t i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp hcont
  have heq : (fun t ↦ centralProj (γ t)) = fun t ↦ (γ t 0 / γ t 2, γ t 1 / γ t 2) :=
    funext fun t ↦ centralProj_def _
  rw [heq]
  exact ((hc 0).div (hc 2) fun t ↦ (mem_upperHemisphere_iff.mp (hU t)).2.ne').prodMk
    ((hc 1).div (hc 2) fun t ↦ (mem_upperHemisphere_iff.mp (hU t)).2.ne')

lemma continuousAt_centralProj {X : EuclideanSpace ℝ (Fin 3)} (h2 : X 2 ≠ 0) :
    ContinuousAt centralProj X := by
  have hc (i : Fin 3) : ContinuousAt (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y i) X :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.continuousAt
  rw [show centralProj = fun Y : EuclideanSpace ℝ (Fin 3) ↦ (Y 0 / Y 2, Y 1 / Y 2) from
    funext centralProj_def]
  exact ((hc 0).div (hc 2) h2).prodMk ((hc 1).div (hc 2) h2)

namespace ReactionRates

/-! ### 1. Subregion Definitions, Distinguished Orbit Box, and Set Partition -/

/-- Upper subregion of `basinP1` above the distinguished trajectory $\gamma_0 : P_0 \to P_1$,
consisting of trajectories in `basinP1` that enter $\{s > \widehat{s},\; c > \widehat{c}\}$. -/
def basinP1Upper (r : ReactionRates) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X ∈ r.basinP1 | ∃ t : ℝ, r.stationaryPt.1 < (centralProj (r.sphereSol X t)).1 ∧
    r.stationaryPt.2 < (centralProj (r.sphereSol X t)).2}

theorem basinP1Upper_def (r : ReactionRates) :
    r.basinP1Upper = {X ∈ r.basinP1 | ∃ t : ℝ,
      r.stationaryPt.1 < (centralProj (r.sphereSol X t)).1 ∧
      r.stationaryPt.2 < (centralProj (r.sphereSol X t)).2} := by rfl

@[simp, grind =]
theorem mem_basinP1Upper_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ r.basinP1Upper ↔ X ∈ r.basinP1 ∧ ∃ t : ℝ,
      r.stationaryPt.1 < (centralProj (r.sphereSol X t)).1 ∧
      r.stationaryPt.2 < (centralProj (r.sphereSol X t)).2 := by rfl

/-- Lower subregion of `basinP1` below the distinguished trajectory $\gamma_0 : P_0 \to P_1$,
consisting of trajectories in `basinP1` staying in $\{c < \widehat{c}\}$ without converging to
`liftUpperHemisphere r.stationaryPt` as $t \to -\infty$. -/
def basinP1Lower (r : ReactionRates) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X ∈ r.basinP1 | (∀ t : ℝ, (centralProj (r.sphereSol X t)).2 < r.stationaryPt.2) ∧
    ¬ Tendsto (r.sphereSol X) atBot (𝓝 (liftUpperHemisphere r.stationaryPt))}

theorem basinP1Lower_def (r : ReactionRates) :
    r.basinP1Lower = {X ∈ r.basinP1 |
      (∀ t : ℝ, (centralProj (r.sphereSol X t)).2 < r.stationaryPt.2) ∧
      ¬ Tendsto (r.sphereSol X) atBot (𝓝 (liftUpperHemisphere r.stationaryPt))} := by rfl

@[simp, grind =]
theorem mem_basinP1Lower_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ r.basinP1Lower ↔ X ∈ r.basinP1 ∧
      (∀ t : ℝ, (centralProj (r.sphereSol X t)).2 < r.stationaryPt.2) ∧
      ¬ Tendsto (r.sphereSol X) atBot (𝓝 (liftUpperHemisphere r.stationaryPt)) := by rfl

private lemma tendsto_sphereSol_atBot_add_iff {r : ReactionRates}
    {X L : EuclideanSpace ℝ (Fin 3)} (t : ℝ) :
    Tendsto (fun s ↦ r.sphereSol X (s + t)) atBot (𝓝 L) ↔
      Tendsto (r.sphereSol X) atBot (𝓝 L) :=
  ⟨fun h ↦ (h.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := -t)))).congr
      (fun u ↦ by simp),
    fun h ↦ h.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := t)))⟩

theorem sphereSol_mem_basinP1Upper_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ upperHemisphere) (t : ℝ) : r.sphereSol X t ∈ r.basinP1Upper ↔ X ∈ r.basinP1Upper := by
  simp only [mem_basinP1Upper_iff, r.sphereSol_mem_basinP1_iff hX t]
  refine and_congr_right fun _ ↦ ⟨fun ⟨u, hu⟩ ↦ ⟨u + t, ?_⟩, fun ⟨s, hs⟩ ↦ ⟨s - t, ?_⟩⟩
  · simpa [r.sphereSol_add] using hu
  · simpa [← r.sphereSol_add, sub_add_cancel] using hs

theorem sphereSol_mem_basinP1Lower_iff {r : ReactionRates} {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ upperHemisphere) (t : ℝ) : r.sphereSol X t ∈ r.basinP1Lower ↔ X ∈ r.basinP1Lower := by
  simp only [mem_basinP1Lower_iff, r.sphereSol_mem_basinP1_iff hX t]
  refine and_congr_right fun _ ↦ and_congr ?_ (not_congr ?_)
  · refine ⟨fun h s ↦ ?_, fun h u ↦ ?_⟩
    · simpa [← r.sphereSol_add, sub_add_cancel] using h (s - t)
    · simpa [r.sphereSol_add] using h (u + t)
  · have heq : r.sphereSol (r.sphereSol X t) = fun s ↦ r.sphereSol X (s + t) :=
      funext fun s ↦ (r.sphereSol_add X s t).symm
    rw [heq, r.tendsto_sphereSol_atBot_add_iff]

lemma centralProj_hasDerivAt_of_upperHemisphere {r : ReactionRates}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hU : ∀ t : ℝ, γ t ∈ upperHemisphere)
    (hd : ∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) (t : ℝ) :
    HasDerivAt (fun s ↦ centralProj (γ s)) ((γ t 2) • r.field (centralProj (γ t))) t :=
  (r.hasDerivWithinAt_centralProj_of_sphereField
    (fun s _ ↦ (mem_upperHemisphere_iff.mp (hU s)).1)
    (fun s _ ↦ (mem_upperHemisphere_iff.mp (hU s)).2.ne')
    (fun s _ ↦ (hd s).hasDerivWithinAt) (mem_univ t)).hasDerivAt univ_mem

private lemma exists_gt_stationaryPt_of_c_ge {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {X : EuclideanSpace ℝ (Fin 3)}
    (hX1 : X ∈ r.basinP1) {t₀ : ℝ}
    (hc_ge : r.stationaryPt.2 ≤ (centralProj (r.sphereSol X t₀)).2) :
    ∃ t : ℝ, r.stationaryPt.1 < (centralProj (r.sphereSol X t)).1 ∧
      r.stationaryPt.2 < (centralProj (r.sphereSol X t)).2 := by
  obtain ⟨hk1, _, _, _, _, hc_gt, _, _, _, _, hc_id⟩ := supercritical_saddle_data hr hgen hcap
  have htrich := r.sphere_upper_hemisphere_trichotomy hr hgen hcap
  obtain ⟨hX1_U, _⟩ := mem_basinP1_iff.mp hX1
  let γ := r.sphereSol X
  have hU : ∀ t, γ t ∈ upperHemisphere := fun t ↦ r.sphereSol_mem_upperHemisphere hX1_U t
  have hmem1 : ∀ t, γ t ∈ r.basinP1 := fun t ↦ (r.sphereSol_mem_basinP1_iff hX1_U t).mpr hX1
  have hnot3 : ∀ t, γ t ∉ r.basinNegP3 := fun t h3 ↦ disjoint_left.mp htrich.2.2.1 (hmem1 t) h3
  have hnot0 : ∀ t, γ t ∉ r.stableManifoldP0 :=
    fun t h0 ↦ disjoint_left.mp htrich.2.1 (hmem1 t) h0
  rcases eq_or_lt_of_le hc_ge with hc_eq | hc_gt'
  · rcases lt_trichotomy (centralProj (γ t₀)).1 r.stationaryPt.1 with hs_lt | hs_eq | hs_gt
    · exact absurd (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hU t₀)
        (Or.inr (Or.inr ⟨hs_lt, hc_eq.symm⟩))) (hnot3 t₀)
    · exfalso
      have hP0 : γ t₀ = liftUpperHemisphere r.stationaryPt := by
        have hUt := mem_upperHemisphere_iff.mp (hU t₀)
        rw [← liftUpperHemisphere_centralProj hUt.1 hUt.2, Prod.ext hs_eq hc_eq.symm]
      exact hnot0 t₀ (hP0 ▸ r.lift_stationaryPt_mem_stableManifoldP0 hr hgen)
    · have hyd := centralProj_hasDerivAt_of_upperHemisphere hU (r.hasDerivAt_sphereSol X) t₀
      have h1d := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hyd
      have h2d := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t₀ hyd).congr_deriv
        (by simp only [ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_eq_mul, field_apply]; rfl)
      have hcd_neg : r.cDot (centralProj (γ t₀)).1 (centralProj (γ t₀)).2 < 0 := by
        rw [hc_id, ← hc_eq, sub_self, mul_zero, zero_sub, neg_lt_zero]
        exact mul_pos (mul_pos hk1 (sub_pos.mpr hc_gt)) (sub_pos.mpr hs_gt)
      have hsl := ((hasDerivAt_iff_tendsto_slope.mp h2d).mono_left
        (nhdsWithin_mono t₀ fun _ (hx : _ ∈ Iio t₀) ↦ ne_of_lt hx)).eventually
        (Iio_mem_nhds (mul_neg_of_pos_of_neg (mem_upperHemisphere_iff.mp (hU t₀)).2 hcd_neg))
      have hs_cont := (h1d.continuousAt.continuousWithinAt (s := Iio t₀)).tendsto.eventually
        (Ioi_mem_nhds hs_gt)
      obtain ⟨t₁, hslope, hs1, ht1⟩ := (hsl.and (hs_cont.and eventually_mem_nhdsWithin)).exists
      dsimp only [γ, Function.comp_def] at hslope hs1
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at hslope hs1
      rw [slope_def_field, ← hc_eq] at hslope
      have hm := mul_pos_of_neg_of_neg hslope (sub_neg.mpr (ht1 : t₁ < t₀))
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ht1 : t₁ < t₀).ne), sub_pos] at hm
      exact ⟨t₁, hs1, hm⟩
  · rcases le_or_gt (centralProj (γ t₀)).1 r.stationaryPt.1 with hs_le | hs_gt
    · rcases eq_or_lt_of_le hs_le with hs_eq | hs_lt
      · exact absurd (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hU t₀)
          (Or.inr (Or.inl ⟨hs_eq, hc_gt'⟩))) (hnot3 t₀)
      · exact absurd (r.tendsto_sphereSol_negP3_of_nw hr hgen hcap (hU t₀)
          (Or.inl ⟨hs_lt, hc_gt'⟩)) (hnot3 t₀)
    · exact ⟨t₀, hs_gt, hc_gt'⟩

/-- Every supercritical heteroclinic trajectory connecting `liftUpperHemisphere r.stationaryPt` as
$t \to -\infty$ to `equatorP1` as $t \to +\infty$ remains strictly inside the southeast open
quadrant $\{s > \widehat{s},\; c < \widehat{c}\}$ for all $t \in \mathbb{R}$. -/
theorem centralProj_trajectory_stationaryPt_to_equatorP1_mem_seBox {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hU : ∀ t : ℝ, γ t ∈ upperHemisphere)
    (hd : ∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t)
    (hbot : Tendsto γ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)))
    (htop : Tendsto γ atTop (𝓝 equatorP1)) :
    ∀ t : ℝ, r.stationaryPt.1 < (centralProj (γ t)).1 ∧
      (centralProj (γ t)).2 < r.stationaryPt.2 := by
  obtain ⟨_, hk2, _, _, _, _, _, _, _, _, _⟩ := supercritical_saddle_data hr hgen hcap
  have hsol : ∀ t : ℝ, r.sphereSol (γ 0) t = γ t := fun t ↦ by
    simpa using (r.eq_sphereSol_of_hasDerivAt hd (t₀ := 0) t).symm
  have h01 : γ 0 ∈ r.basinP1 := mem_basinP1_iff.mpr ⟨hU 0, htop.congr fun t ↦ (hsol t).symm⟩
  have hc_lt : ∀ t : ℝ, (centralProj (γ t)).2 < r.stationaryPt.2 := fun t ↦ by
    by_contra hge; push Not at hge
    obtain ⟨t₁, hs1, hc1⟩ := r.exists_gt_stationaryPt_of_c_ge hr hgen hcap h01 (t₀ := t)
      (by simpa [hsol t] using hge)
    have htrich := r.sphere_upper_hemisphere_trichotomy hr hgen hcap
    have hnot3 : ∀ s, γ s ∉ r.basinNegP3 := fun s h3 ↦
      disjoint_left.mp htrich.2.2.1 ((hsol s ▸ (r.sphereSol_mem_basinP1_iff (hU 0) s).mpr h01)) h3
    obtain ⟨_, hP2_bot, _, _⟩ := r.tendsto_equatorP2_atBot_of_gt_stationaryPt hr hgen hcap hd hU
      hnot3 (by simpa [hsol t₁] using hs1) (by simpa [hsol t₁] using hc1)
    have heq := tendsto_nhds_unique hP2_bot hbot
    linarith [congrArg (fun Y : EuclideanSpace ℝ (Fin 3) ↦ Y 2) heq,
      equatorP2_two, liftUpperHemisphere_two_pos r.stationaryPt]
  have hsum_d : ∀ t : ℝ, HasDerivAt (fun s ↦ (centralProj (γ s)).1 + (centralProj (γ s)).2)
      (γ t 2 * (r.k0 - r.k2 * (centralProj (γ t)).2)) t := fun t ↦ by
    have hyd := centralProj_hasDerivAt_of_upperHemisphere hU hd t
    have h1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyd
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyd
    refine (h1.add h2).congr_deriv ?_
    simp only [field_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [← mul_add, r.sDot_add_cDot]
  have hstrict : StrictMono (fun t ↦ (centralProj (γ t)).1 + (centralProj (γ t)).2) :=
    strictMono_of_deriv_pos fun t ↦ by
      rw [(hsum_d t).deriv]
      have hct := hc_lt t; rw [stationaryPt_snd, lt_div_iff₀ hk2] at hct
      exact mul_pos (mem_upperHemisphere_iff.mp (hU t)).2 (by linarith)
  have hsum_bot : Tendsto (fun t ↦ (centralProj (γ t)).1 + (centralProj (γ t)).2) atBot
      (𝓝 (r.stationaryPt.1 + r.stationaryPt.2)) := by
    have hcp := ((continuousAt_centralProj
      (liftUpperHemisphere_two_pos r.stationaryPt).ne').tendsto.comp hbot)
    rw [centralProj_liftUpperHemisphere] at hcp
    exact (continuous_fst.add continuous_snd).continuousAt.tendsto.comp hcp
  intro t
  have hle_prev : r.stationaryPt.1 + r.stationaryPt.2 ≤
      (centralProj (γ (t - 1))).1 + (centralProj (γ (t - 1))).2 :=
    le_of_tendsto hsum_bot (eventually_le_atBot (t - 1) |>.mono fun u hu ↦
      hstrict.monotone hu)
  have hgt_sum : r.stationaryPt.1 + r.stationaryPt.2 <
      (centralProj (γ t)).1 + (centralProj (γ t)).2 :=
    hle_prev.trans_lt (hstrict (by linarith))
  exact ⟨by linarith [hc_lt t], hc_lt t⟩

/-- Exact set-theoretic partition of `basinP1` by any distinguished heteroclinic trajectory
`γ₀ : P₀ → P₁` into `basinP1Upper`, `Set.range γ₀`, and `basinP1Lower`. -/
theorem basinP1_subregions_partition {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k2 * r.eT < r.k0) {γ₀ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hU : ∀ t : ℝ, γ₀ t ∈ upperHemisphere)
    (hd : ∀ t : ℝ, HasDerivAt γ₀ (r.sphereField (γ₀ t)) t)
    (hbot : Tendsto γ₀ atBot (𝓝 (liftUpperHemisphere r.stationaryPt)))
    (htop : Tendsto γ₀ atTop (𝓝 equatorP1)) :
    r.basinP1Upper ∪ r.basinP1Lower = r.basinP1 \ Set.range γ₀ ∧
      r.basinP1Upper ∪ Set.range γ₀ ∪ r.basinP1Lower = r.basinP1 ∧
      Disjoint r.basinP1Upper r.basinP1Lower ∧
      Disjoint r.basinP1Upper (Set.range γ₀) ∧
      Disjoint r.basinP1Lower (Set.range γ₀) := by
  have hbox := r.centralProj_trajectory_stationaryPt_to_equatorP1_mem_seBox hr hgen hcap hU hd
    hbot htop
  have hγ₀_sol : ∀ τ s : ℝ, r.sphereSol (γ₀ τ) s = γ₀ (s + τ) := fun τ s ↦
    (r.eq_sphereSol_of_hasDerivAt hd s).symm
  have hγ₀_sub : Set.range γ₀ ⊆ r.basinP1 := by
    rintro _ ⟨τ, rfl⟩
    exact mem_basinP1_iff.mpr ⟨hU τ, (htop.comp (tendsto_id.atTop_add tendsto_const_nhds)).congr
      fun s ↦ (hγ₀_sol τ s).symm⟩
  have hdisj_ul : Disjoint r.basinP1Upper r.basinP1Lower :=
    disjoint_left.mpr fun _ ⟨_, t, _, hct⟩ ⟨_, hc_all, _⟩ ↦ (hc_all t).not_ge hct.le
  have hdisj_u0 : Disjoint r.basinP1Upper (Set.range γ₀) :=
    disjoint_left.mpr fun _ ⟨_, t, _, hct⟩ ⟨τ, hτ⟩ ↦ by
      rw [← hτ, hγ₀_sol τ t] at hct
      exact (hbox (t + τ)).2.not_ge hct.le
  have hdisj_l0 : Disjoint r.basinP1Lower (Set.range γ₀) :=
    disjoint_left.mpr fun _ ⟨_, _, hnb⟩ ⟨τ, hτ⟩ ↦ hnb <| by
      rw [← hτ]
      exact (hbot.comp (tendsto_id.atBot_add tendsto_const_nhds)).congr fun s ↦ (hγ₀_sol τ s).symm
  have hunion : r.basinP1Upper ∪ r.basinP1Lower = r.basinP1 \ Set.range γ₀ := by
    refine Subset.antisymm (fun X hX ↦ ?_) fun X ⟨hX1, hX_n0⟩ ↦ ?_
    · rcases hX with h | h
      · exact ⟨h.1, disjoint_left.mp hdisj_u0 h⟩
      · exact ⟨h.1, disjoint_left.mp hdisj_l0 h⟩
    · by_cases hex : ∃ t : ℝ, r.stationaryPt.2 ≤ (centralProj (r.sphereSol X t)).2
      · obtain ⟨t, ht⟩ := hex
        exact Or.inl ⟨hX1, r.exists_gt_stationaryPt_of_c_ge hr hgen hcap hX1 ht⟩
      · push Not at hex
        by_cases hlim : Tendsto (r.sphereSol X) atBot (𝓝 (liftUpperHemisphere r.stationaryPt))
        · exfalso
          obtain ⟨_, _, _, _, _, _, _, huniq⟩ :=
            r.existsUnique_trajectory_stationaryPt_to_equatorP1 hr hgen hcap
          obtain ⟨_, hX1_top⟩ := mem_basinP1_iff.mp hX1
          obtain ⟨τ₀, hτ₀, _⟩ := huniq γ₀ hd hbot htop
          obtain ⟨τ₁, hτ₁, _⟩ := huniq (r.sphereSol X) (r.hasDerivAt_sphereSol X) hlim hX1_top
          have h1a := hτ₁ 0; rw [zero_add, r.sphereSol_zero] at h1a
          have h1b := hτ₀ (τ₁ - τ₀); rw [sub_add_cancel] at h1b
          exact hX_n0 ⟨τ₁ - τ₀, (h1a.trans h1b.symm).symm⟩
        · exact Or.inr ⟨hX1, hex, hlim⟩
  have hfull : r.basinP1Upper ∪ Set.range γ₀ ∪ r.basinP1Lower = r.basinP1 := by
    ext X; constructor
    · rintro ((h | h) | h)
      · exact h.1
      · exact hγ₀_sub h
      · exact h.1
    · intro hX
      by_cases h0 : X ∈ Set.range γ₀
      · exact Or.inl (Or.inr h0)
      · have hmem : X ∈ r.basinP1Upper ∪ r.basinP1Lower := hunion ▸ ⟨hX, h0⟩
        exact hmem.elim (fun h ↦ Or.inl (Or.inl h)) Or.inr
  exact ⟨hunion, hfull, hdisj_ul, hdisj_u0, hdisj_l0⟩

/-- Every point in `basinP1Upper` converges to `equatorP2` as $t \to -\infty$ with
$c(t) \to +\infty$, so its `atBot` $\omega$-limit set equals `{equatorP2}`. -/
theorem omegaLimit_atBot_eq_equatorP2_of_mem_basinP1Upper {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) (hcap : r.k2 * r.eT < r.k0) {X : EuclideanSpace ℝ (Fin 3)}
    (hX : X ∈ r.basinP1Upper) :
    Tendsto (r.sphereSol X) atBot (𝓝 equatorP2) ∧
      Tendsto (fun t ↦ (centralProj (r.sphereSol X t)).2) atBot atTop ∧
      omegaLimit atBot (fun t Y ↦ r.sphereSol Y t) {X} = {equatorP2} := by
  obtain ⟨hX1, t₀, hs₀, hc₀⟩ := mem_basinP1Upper_iff.mp hX
  obtain ⟨hX1_U, _⟩ := mem_basinP1_iff.mp hX1
  have htrich := r.sphere_upper_hemisphere_trichotomy hr hgen hcap
  have hnot3 : ∀ t : ℝ, r.sphereSol X t ∉ r.basinNegP3 := fun t h3 ↦
    disjoint_left.mp htrich.2.2.1 ((r.sphereSol_mem_basinP1_iff hX1_U t).mpr hX1) h3
  obtain ⟨_, hP2_bot, hc_bot, hOmega⟩ := r.tendsto_equatorP2_atBot_of_gt_stationaryPt hr hgen hcap
    (r.hasDerivAt_sphereSol X) (fun t ↦ r.sphereSol_mem_upperHemisphere hX1_U t) hnot3 hs₀ hc₀
  exact ⟨hP2_bot, hc_bot, r.sphereSol_zero X ▸ hOmega⟩

end ReactionRates

end Papers.arxiv_2101_05532
