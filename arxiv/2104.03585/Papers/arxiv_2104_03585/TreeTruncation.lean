module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios N. Nikolidakis, Andreas G.
   Tolias, "An alternative approach to sharp $L^1$ estimates for the dyadic maximal operator",
   arXiv:2104.03585 (v2), https://arxiv.org/abs/2104.03585. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2104_03585.Trees

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Crossing and Superlevel Integral Lemmas and Tree Truncation

This module formalizes the auxiliary lemmas and level-$n$ tree truncation used in Section 4 of
Nikolidakis–Tolias (`arXiv:2104.03585v2`, lines 496–619, 629–632, 676–713):

* `Papers.arxiv_2104_03585.exists_crossing_of_monotone`: existence of $u \ge 0$ with
  $g_1(u) \le k \le g_2(u)$ for antitone right- and left-continuous functions (`Lemma \ref{lem1}`).
* `Papers.arxiv_2104_03585.setLIntegral_le_of_subset_superlevel`,
  `Papers.arxiv_2104_03585.setLIntegral_ofReal_le_of_subset_superlevel`, and
  `Papers.arxiv_2104_03585.setIntegral_le_of_subset_superlevel`: rearrangement-style comparison
  $\int_K g\,d\mu \le \int_D g\,d\mu$ on arbitrary measure spaces whenever
  $\{g > u\} \subseteq D \subseteq \{g \ge u\}$ and $\mu(K) = \mu(D)$ (`Lemma \ref{lem2}`).
* `Papers.arxiv_2104_03585.treeTrunc`: level-$n$ conditional expectation
  $\phi_n = \sum_{I \in \mathcal{T}_{(n)}} \mathrm{Av}_I(\phi)\mathbf{1}_I$, satisfying
  $\mu$-a.e. attainment (`Eq. (123)`) and a.e. convergence $\mathcal{M}_{\mathcal{T}}\phi_n \to
  \mathcal{M}_{\mathcal{T}}\phi$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2104_03585

section Section4Lemmas

/-- Crossing lemma for antitone right- and left-continuous functions (`Lemma \ref{lem1}`,
Section 4, lines 496–503 of `arXiv:2104.03585v2`). -/
theorem exists_crossing_of_monotone {g₁ g₂ : ℝ → ℝ} {k : ℝ}
    (_hg₁_anti : AntitoneOn g₁ (Ici 0))
    (_hg₂_anti : AntitoneOn g₂ (Ici 0))
    (hle : ∀ t : ℝ, 0 ≤ t → g₁ t ≤ g₂ t)
    (hg₁_right : ∀ t : ℝ, 0 ≤ t → ContinuousWithinAt g₁ (Ici t) t)
    (hg₂_left : ∀ t : ℝ, 0 < t → ContinuousWithinAt g₂ (Iic t) t)
    (hg₂_lim : Tendsto g₂ atTop (𝓝 0))
    (hg₂_zero : g₂ 0 = 1)
    (hk0 : 0 < k) (hk1 : k ≤ 1) :
    ∃ u : ℝ, 0 ≤ u ∧ g₁ u ≤ k ∧ k ≤ g₂ u := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ k ≤ g₂ t}
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, by rw [hg₂_zero]; exact hk1⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.1 hg₂_lim).2 k hk0)
    refine ⟨max R 0, fun t ht ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have htR : R ≤ t := (le_max_left R 0).trans hgt.le
    exact not_lt_of_ge ht.2 (hR t htR)
  set u := sSup S
  have hu0 : 0 ≤ u := le_csSup hS_bdd h0S
  have hgu2 : k ≤ g₂ u := by
    rcases eq_or_lt_of_le hu0 with h0 | hpos
    · rw [← h0, hg₂_zero]; exact hk1
    · have hex : ∀ n : ℕ, ∃ t ∈ S, u - 1 / ((n : ℝ) + 1) < t := fun n ↦
        exists_lt_of_lt_csSup hS_ne (by linarith [show 0 < 1 / ((n : ℝ) + 1) by positivity])
      choose seq hseqS hseq_gt using hex
      have hseq_le : ∀ n : ℕ, seq n ≤ u := fun n ↦ le_csSup hS_bdd (hseqS n)
      have htend_u : Tendsto seq atTop (𝓝 u) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (g := fun n : ℕ ↦ u - 1 / ((n : ℝ) + 1)) (h := fun _ ↦ u) ?_ tendsto_const_nhds
          (fun n ↦ (hseq_gt n).le) hseq_le
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have htend_Iic : Tendsto seq atTop (𝓝[≤] u) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq htend_u
          (Eventually.of_forall hseq_le)
      exact ge_of_tendsto' ((hg₂_left u hpos).tendsto.comp htend_Iic) fun n ↦ (hseqS n).2
  refine ⟨u, hu0, ?_, hgu2⟩
  by_contra hgt
  push Not at hgt
  have hnhds := (tendsto_order.1 (hg₁_right u hu0)).1 k hgt
  obtain ⟨U, hU_open, huU, hU_sub⟩ := mem_nhdsWithin.mp hnhds
  obtain ⟨r, hr0, hr_ball⟩ := Metric.isOpen_iff.mp hU_open u huU
  set t₀ : ℝ := u + r / 2
  have ht₀_gt : u < t₀ := by dsimp [t₀]; linarith
  have ht₀_mem : t₀ ∈ U ∩ Ici u := by
    refine ⟨hr_ball ?_, ht₀_gt.le⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp [t₀]
    constructor <;> linarith
  have hk_lt_g₁ : k < g₁ t₀ := hU_sub ht₀_mem
  have ht₀S : t₀ ∈ S := ⟨hu0.trans ht₀_gt.le, (hk_lt_g₁.trans_le (hle t₀ (hu0.trans ht₀_gt.le))).le⟩
  exact not_lt_of_ge (le_csSup hS_bdd ht₀S) ht₀_gt

/-- Superlevel integral comparison (`Lemma \ref{lem2}`, Section 4, lines 514–518 of
`arXiv:2104.03585v2`) on an arbitrary measure space without finite-measure or integrability
assumptions: for any measurable $g : X \to [0, \infty]$ and $u \in [0, \infty]$ with
$\{g > u\} \subseteq D \subseteq \{g \ge u\}$ and $\mu(K) = \mu(D)$,
$\int_K g\,d\mu \le \int_D g\,d\mu$. -/
theorem setLIntegral_le_of_subset_superlevel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ≥0∞} (hg_meas : Measurable g)
    {u : ℝ≥0∞} {D K : Set X}
    (hD_meas : MeasurableSet D)
    (hV₁_sub : {x : X | u < g x} ⊆ D)
    (hD_sub : D ⊆ {x : X | u ≤ g x})
    (hK_meas : MeasurableSet K)
    (hK_vol : μ K = μ D) :
    ∫⁻ x in K, g x ∂μ ≤ ∫⁻ x in D, g x ∂μ := by
  let V₁ : Set X := {x : X | u < g x}
  have hV₁_meas : MeasurableSet V₁ := measurableSet_lt measurable_const hg_meas
  by_cases hD_top : ∫⁻ x in D, g x ∂μ = ⊤
  · rw [hD_top]; exact le_top
  rcases eq_or_ne u 0 with rfl | hu0
  · have hK_split : ∫⁻ x in K, g x ∂μ =
        ∫⁻ x in K ∩ V₁, g x ∂μ + ∫⁻ x in K \ V₁, g x ∂μ := by
      have h1 := lintegral_add_measure (f := g) (μ := μ.restrict (K ∩ V₁))
        (ν := μ.restrict (K \ V₁))
      rwa [← Measure.restrict_union disjoint_inf_sdiff (hK_meas.diff hV₁_meas),
        inter_union_sdiff] at h1
    have hKV₁_zero : ∫⁻ x in K \ V₁, g x ∂μ = 0 := by
      refine setLIntegral_eq_zero (hK_meas.diff hV₁_meas) fun x hx ↦ ?_
      exact nonpos_iff_eq_zero.mp (not_lt.mp hx.2)
    rw [hK_split, hKV₁_zero, add_zero]
    exact (lintegral_mono_set inter_subset_right).trans (lintegral_mono_set hV₁_sub)
  rcases eq_or_ne u ⊤ with rfl | hu_top
  · have hD_top' : ∫⁻ x in D, g x ∂μ = ⊤ * μ D := by
      rw [← setLIntegral_const]
      exact setLIntegral_congr_fun hD_meas fun x hx ↦ top_le_iff.mp (hD_sub hx)
    have hμD_zero : μ D = 0 := by
      by_contra hne0
      rw [ENNReal.top_mul hne0] at hD_top'
      exact hD_top hD_top'
    have hμK_zero : μ K = 0 := hK_vol.trans hμD_zero
    rw [setLIntegral_measure_zero K g hμK_zero]
    exact zero_le
  have hμD_ne_top : μ D ≠ ⊤ := by
    intro htop
    have hle_top : ⊤ ≤ ∫⁻ x in D, g x ∂μ := by
      calc (⊤ : ℝ≥0∞) = u * μ D := by rw [htop, ENNReal.mul_top hu0]
        _ = ∫⁻ _ in D, u ∂μ := (setLIntegral_const D u).symm
        _ ≤ ∫⁻ x in D, g x ∂μ := setLIntegral_mono_ae' hD_meas
            (Eventually.of_forall fun x hx ↦ hD_sub hx)
    exact hD_top (top_le_iff.mp hle_top)
  have hμK_ne_top : μ K ≠ ⊤ := hK_vol ▸ hμD_ne_top
  have hμKV₁_ne_top : μ (K ∩ V₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hμK_ne_top (measure_mono inter_subset_left)
  have hD_split : ∫⁻ x in D, g x ∂μ = ∫⁻ x in V₁, g x ∂μ + ∫⁻ x in D \ V₁, g x ∂μ := by
    have h1 := lintegral_add_measure (f := g) (μ := μ.restrict V₁) (ν := μ.restrict (D \ V₁))
    rwa [← Measure.restrict_union disjoint_sdiff_self_right (hD_meas.diff hV₁_meas),
      union_sdiff_cancel hV₁_sub] at h1
  have hK_split : ∫⁻ x in K, g x ∂μ =
      ∫⁻ x in K ∩ V₁, g x ∂μ + ∫⁻ x in K \ V₁, g x ∂μ := by
    have h1 := lintegral_add_measure (f := g) (μ := μ.restrict (K ∩ V₁))
      (ν := μ.restrict (K \ V₁))
    rwa [← Measure.restrict_union disjoint_inf_sdiff (hK_meas.diff hV₁_meas),
      inter_union_sdiff] at h1
  have hV₁_split : ∫⁻ x in V₁, g x ∂μ =
      ∫⁻ x in K ∩ V₁, g x ∂μ + ∫⁻ x in V₁ \ K, g x ∂μ := by
    have hdisj : Disjoint (K ∩ V₁) (V₁ \ K) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
    have h1 := lintegral_add_measure (f := g) (μ := μ.restrict (K ∩ V₁))
      (ν := μ.restrict (V₁ \ K))
    have hunion : (K ∩ V₁) ∪ (V₁ \ K) = V₁ := by
      ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
    rwa [← Measure.restrict_union hdisj (hV₁_meas.diff hK_meas), hunion] at h1
  have h1_bound : u * μ (D \ V₁) ≤ ∫⁻ x in D \ V₁, g x ∂μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono_ae' (hD_meas.diff hV₁_meas)
      (Eventually.of_forall fun x hx ↦ hD_sub hx.1)
  have h2_bound : u * μ (V₁ \ K) ≤ ∫⁻ x in V₁ \ K, g x ∂μ := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono_ae' (hV₁_meas.diff hK_meas)
      (Eventually.of_forall fun x hx ↦ (hx.1 : u < g x).le)
  have h3_bound : ∫⁻ x in K \ V₁, g x ∂μ ≤ u * μ (K \ V₁) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono_ae' (hK_meas.diff hV₁_meas)
      (Eventually.of_forall fun x hx ↦ not_lt.mp hx.2)
  have hm_D : μ D = μ (K ∩ V₁) + μ (V₁ \ K) + μ (D \ V₁) := by
    have hDV₁ : μ D = μ V₁ + μ (D \ V₁) := by
      rw [← measure_union disjoint_sdiff_self_right (hD_meas.diff hV₁_meas),
        union_sdiff_cancel hV₁_sub]
    have hV₁K : μ V₁ = μ (K ∩ V₁) + μ (V₁ \ K) := by
      have hdisj : Disjoint (K ∩ V₁) (V₁ \ K) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
      have hunion : (K ∩ V₁) ∪ (V₁ \ K) = V₁ := by
        ext x; simp only [mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
      rw [← measure_union hdisj (hV₁_meas.diff hK_meas), hunion]
    rw [hDV₁, hV₁K]
  have hm_K : μ K = μ (K ∩ V₁) + μ (K \ V₁) := by
    rw [← measure_union disjoint_inf_sdiff (hK_meas.diff hV₁_meas), inter_union_sdiff]
  have hm_sdiff_eq : μ (K \ V₁) = μ (V₁ \ K) + μ (D \ V₁) := by
    have hsum_eq : μ (K ∩ V₁) + μ (K \ V₁) = μ (K ∩ V₁) + (μ (V₁ \ K) + μ (D \ V₁)) := by
      rw [← hm_K, hK_vol, hm_D, add_assoc]
    exact (ENNReal.add_right_inj hμKV₁_ne_top).mp hsum_eq
  calc ∫⁻ x in K, g x ∂μ
      = ∫⁻ x in K ∩ V₁, g x ∂μ + ∫⁻ x in K \ V₁, g x ∂μ := hK_split
    _ ≤ ∫⁻ x in K ∩ V₁, g x ∂μ + u * μ (K \ V₁) := add_le_add le_rfl h3_bound
    _ = ∫⁻ x in K ∩ V₁, g x ∂μ + (u * μ (V₁ \ K) + u * μ (D \ V₁)) := by
        rw [hm_sdiff_eq, mul_add]
    _ ≤ ∫⁻ x in K ∩ V₁, g x ∂μ + (∫⁻ x in V₁ \ K, g x ∂μ + ∫⁻ x in D \ V₁, g x ∂μ) :=
        add_le_add le_rfl (add_le_add h2_bound h1_bound)
    _ = ∫⁻ x in D, g x ∂μ := by rw [hD_split, hV₁_split, add_assoc]

/-- Real-valued superlevel integral comparison (`Lemma \ref{lem2}`, Section 4,
lines 514–518 of `arXiv:2104.03585v2`) in $\mathbb{R}_{\ge 0}\infty$ without finite-measure,
integrability, or global nonnegativity assumptions (only `0 ≤ u`). -/
theorem setLIntegral_ofReal_le_of_subset_superlevel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg_meas : Measurable g)
    {u : ℝ} (hu : 0 ≤ u) {D K : Set X}
    (hD_meas : MeasurableSet D)
    (hV₁_sub : {x : X | u < g x} ⊆ D)
    (hD_sub : D ⊆ {x : X | u ≤ g x})
    (hK_meas : MeasurableSet K)
    (hK_vol : μ K = μ D) :
    ∫⁻ x in K, ENNReal.ofReal (g x) ∂μ ≤ ∫⁻ x in D, ENNReal.ofReal (g x) ∂μ := by
  refine setLIntegral_le_of_subset_superlevel (ENNReal.measurable_ofReal.comp hg_meas)
    (u := ENNReal.ofReal u) hD_meas ?_ ?_ hK_meas hK_vol
  · intro x hx
    simp only [mem_ofPred_eq, Function.comp_apply] at hx
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu] at hx
    exact hV₁_sub hx
  · intro x hx
    exact ENNReal.ofReal_le_ofReal (hD_sub hx)

/-- Bochner-integral specialization of `setLIntegral_ofReal_le_of_subset_superlevel`
(`Lemma \ref{lem2}`, Section 4, lines 514–518 of `arXiv:2104.03585v2`) for a nonnegative
measurable function integrable on $D$, without finite-measure assumptions on $\mu$. -/
theorem setIntegral_le_of_subset_superlevel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x)
    {D K : Set X} (hg_intD : IntegrableOn g D μ)
    {u : ℝ} (hu : 0 ≤ u)
    (hD_meas : MeasurableSet D)
    (hV₁_sub : {x : X | u < g x} ⊆ D)
    (hD_sub : D ⊆ {x : X | u ≤ g x})
    (hK_meas : MeasurableSet K)
    (hK_vol : μ K = μ D) :
    ∫ x in K, g x ∂μ ≤ ∫ x in D, g x ∂μ := by
  have hle := setLIntegral_ofReal_le_of_subset_superlevel hg_meas hu hD_meas
    hV₁_sub hD_sub hK_meas hK_vol
  have hboch_D := ofReal_integral_eq_lintegral_ofReal hg_intD (Eventually.of_forall hg_nn)
  have hfin_K : HasFiniteIntegral g (μ.restrict K) := by
    change ∫⁻ x in K, ‖g x‖ₑ ∂μ < ⊤
    simp_rw [Real.eNorm_of_nonneg (hg_nn _)]
    exact hle.trans_lt (hboch_D ▸ ENNReal.ofReal_lt_top)
  have hg_intK : IntegrableOn g K μ := ⟨hg_meas.aestronglyMeasurable, hfin_K⟩
  have hboch_K := ofReal_integral_eq_lintegral_ofReal hg_intK (Eventually.of_forall hg_nn)
  have hofReal_le : ENNReal.ofReal (∫ x in K, g x ∂μ) ≤ ENNReal.ofReal (∫ x in D, g x ∂μ) := by
    rw [hboch_K, hboch_D]; exact hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (setIntegral_nonneg hD_meas fun x _ ↦ hg_nn x)).mp hofReal_le

/-- Endpoint monotonicity in the essential infimum variable (`main.tex` lines 599–601):
for $0 \le M_2 < f_i < M$, $(f_i - M_2)\log\frac{M - M_2}{f_i - M_2} \le f_i\log\frac{M}{f_i}$. -/
lemma entropyRatio_le_zero_endpoint {M fᵢ M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hfᵢ : M₂ < fᵢ) (hM : fᵢ < M) :
    (fᵢ - M₂) * Real.log ((M - M₂) / (fᵢ - M₂)) ≤ fᵢ * Real.log (M / fᵢ) := by
  have hfᵢ_pos : 0 < fᵢ := lt_of_le_of_lt hM₂ hfᵢ
  have hM_pos : 0 < M := lt_trans hfᵢ_pos hM
  have h1 : Real.log ((M - M₂) / (fᵢ - M₂)) =
      Real.log (M / fᵢ) + Real.log (((M - M₂) * fᵢ) / ((fᵢ - M₂) * M)) := by
    rw [← Real.log_mul (div_pos hM_pos hfᵢ_pos).ne'
      (div_pos (mul_pos (by linarith) hfᵢ_pos) (mul_pos (by linarith) hM_pos)).ne']
    congr 1
    field_simp [hfᵢ_pos.ne', hM_pos.ne', (show fᵢ - M₂ ≠ 0 by linarith)]
  have hlog_cross :
      Real.log (((M - M₂) * fᵢ) / ((fᵢ - M₂) * M)) ≤
        ((M - M₂) * fᵢ) / ((fᵢ - M₂) * M) - 1 :=
    Real.log_le_sub_one_of_pos
      (div_pos (mul_pos (by linarith) hfᵢ_pos) (mul_pos (by linarith) hM_pos))
  have hlog_mf : 1 - fᵢ / M ≤ Real.log (M / fᵢ) := by
    have h2 := Real.log_le_sub_one_of_pos (div_pos hfᵢ_pos hM_pos)
    have hinv : Real.log (fᵢ / M) = -Real.log (M / fᵢ) := by
      rw [← inv_div, Real.log_inv]
    linarith
  have hmul1 :
      (fᵢ - M₂) * Real.log (((M - M₂) * fᵢ) / ((fᵢ - M₂) * M)) ≤ M₂ * (1 - fᵢ / M) := by
    calc (fᵢ - M₂) * Real.log (((M - M₂) * fᵢ) / ((fᵢ - M₂) * M))
        ≤ (fᵢ - M₂) * (((M - M₂) * fᵢ) / ((fᵢ - M₂) * M) - 1) :=
          mul_le_mul_of_nonneg_left hlog_cross (by linarith)
      _ = M₂ * (1 - fᵢ / M) := by
          field_simp [hM_pos.ne', (show fᵢ - M₂ ≠ 0 by linarith)]
          ring
  have hmul2 : M₂ * (1 - fᵢ / M) ≤ M₂ * Real.log (M / fᵢ) :=
    mul_le_mul_of_nonneg_left hlog_mf hM₂
  rw [h1]
  linarith

/-- Countable Jensen inequality for $h_0(t) = t \log(M / t)$ ($h_0(0) = 0$) on $[0, M]$
(`main.tex` lines 653–674). -/
lemma tsum_mul_log_div_le {ι : Type*}
    {w t : ι → ℝ} {M : ℝ} (hM : 0 < M)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : Summable w) (hw_one : ∑' i, w i = 1)
    (ht_nn : ∀ i, 0 ≤ t i) (ht_le : ∀ i, t i ≤ M)
    {t₀ : ℝ} (ht₀_pos : 0 < t₀) (ht₀_eq : ∑' i, w i * t i = t₀) :
    ∑' i, w i * (if t i ≤ 0 then 0 else t i * Real.log (M / t i)) ≤
      t₀ * Real.log (M / t₀) := by
  let h₀ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else x * Real.log (M / x)
  let c : ℝ := Real.log (M / t₀) - 1
  have htan : ∀ i : ι, h₀ (t i) ≤ t₀ * Real.log (M / t₀) + c * (t i - t₀) := by
    intro i
    by_cases hti : t i ≤ 0
    · have hti0 : t i = 0 := le_antisymm hti (ht_nn i)
      simp only [h₀, hti0, le_rfl, ↓reduceIte, c]
      linarith
    · push Not at hti
      simp only [h₀, not_le.mpr hti, ↓reduceIte, c]
      have hsplit : Real.log (M / t i) = Real.log (M / t₀) + Real.log (t₀ / t i) := by
        rw [← Real.log_mul (div_pos hM ht₀_pos).ne' (div_pos ht₀_pos hti).ne']
        congr 1; field_simp [ht₀_pos.ne', hti.ne']
      have hlog : Real.log (t₀ / t i) ≤ t₀ / t i - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ht₀_pos hti)
      have hmul : t i * Real.log (t₀ / t i) ≤ t₀ - t i := by
        calc t i * Real.log (t₀ / t i)
            ≤ t i * (t₀ / t i - 1) := mul_le_mul_of_nonneg_left hlog hti.le
          _ = t₀ - t i := by field_simp [hti.ne']
      rw [hsplit]
      linarith
  have hwt_sum : Summable (fun i ↦ w i * t i) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw_nn i) (ht_nn i))
      (fun i ↦ mul_le_mul_of_nonneg_left (ht_le i) (hw_nn i)) (hw_sum.mul_right M)
  have hwh_sum : Summable (fun i ↦ w i * h₀ (t i)) := by
    have hle_rhs : ∀ i, w i * h₀ (t i) ≤
        w i * (t₀ * Real.log (M / t₀) - c * t₀) + c * (w i * t i) := fun i ↦ by
      have h1 := mul_le_mul_of_nonneg_left (htan i) (hw_nn i)
      linarith
    exact Summable.of_nonneg_of_le
      (fun i ↦ mul_nonneg (hw_nn i) (by
        dsimp [h₀]; split_ifs with h
        · exact le_rfl
        · push Not at h
          exact mul_nonneg h.le (Real.log_nonneg ((one_le_div h).mpr (ht_le i)))))
      hle_rhs
      ((hw_sum.mul_right _).add (hwt_sum.mul_left _))
  have hrhs_sum : Summable (fun i ↦ w i * (t₀ * Real.log (M / t₀) + c * (t i - t₀))) := by
    have heq : (fun i ↦ w i * (t₀ * Real.log (M / t₀) + c * (t i - t₀))) =
        fun i ↦ w i * (t₀ * Real.log (M / t₀) - c * t₀) + c * (w i * t i) := by
      ext i; ring
    rw [heq]
    exact (hw_sum.mul_right _).add (hwt_sum.mul_left _)
  calc ∑' i, w i * h₀ (t i)
      ≤ ∑' i, w i * (t₀ * Real.log (M / t₀) + c * (t i - t₀)) :=
        hwh_sum.tsum_le_tsum (fun i ↦ mul_le_mul_of_nonneg_left (htan i) (hw_nn i)) hrhs_sum
    _ = ∑' i, (w i * (t₀ * Real.log (M / t₀) - c * t₀) + c * (w i * t i)) :=
        tsum_congr fun i ↦ by ring
    _ = (∑' i, w i) * (t₀ * Real.log (M / t₀) - c * t₀) + c * ∑' i, w i * t i := by
        rw [Summable.tsum_add (hw_sum.mul_right _) (hwt_sum.mul_left _),
          tsum_mul_right, tsum_mul_left]
    _ = t₀ * Real.log (M / t₀) := by rw [hw_one, ht₀_eq]; ring

/-- Monotonicity of $h_1(t) = t + t\log(Mk / t)$ on $(0, Mk]$ (`main.tex` lines 678–682). -/
lemma add_mul_log_div_mono {A t f : ℝ} (ht : 0 < t) (htf : t ≤ f) (hfA : f ≤ A) :
    t + t * Real.log (A / t) ≤ f + f * Real.log (A / f) := by
  have hf : 0 < f := lt_of_lt_of_le ht htf
  have hA : 0 < A := lt_of_lt_of_le hf hfA
  have hsplit : Real.log (A / t) = Real.log (A / f) + Real.log (f / t) := by
    rw [← Real.log_mul (div_pos hA hf).ne' (div_pos hf ht).ne']
    congr 1; field_simp [hf.ne', ht.ne']
  have hlog1 : Real.log (f / t) ≤ f / t - 1 := Real.log_le_sub_one_of_pos (div_pos hf ht)
  have hmul1 : t * Real.log (f / t) ≤ f - t := by
    calc t * Real.log (f / t)
        ≤ t * (f / t - 1) := mul_le_mul_of_nonneg_left hlog1 ht.le
      _ = f - t := by field_simp [ht.ne']
  have hlog2 : 0 ≤ (f - t) * Real.log (A / f) :=
    mul_nonneg (sub_nonneg.mpr htf) (Real.log_nonneg ((one_le_div hf).mpr hfA))
  rw [hsplit]
  linarith

end Section4Lemmas

section TreeTruncation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] [IsAtomless μ]

lemma MeasurableTree.level_nonempty (T : MeasurableTree μ) (n : ℕ) : (T.level n).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hu := T.sUnion_level n
  rw [hemp, sUnion_empty] at hu
  let _ : Nonempty X := nonempty_of_isProbabilityMeasure μ
  exact Set.empty_ne_univ hu

/-- Level-$n$ conditional expectation
$\phi_n = \sum_{I \in \mathcal{T}_{(n)}} \mathrm{Av}_I(\phi) \mathbf{1}_I$
(`main.tex` Section 4 Remark, lines 581–589). -/
noncomputable def treeTrunc (T : MeasurableTree μ) (ϕ : X → ℝ) (n : ℕ) (x : X) : ℝ :=
  let seqI := ((T.level_countable n).exists_eq_range (T.level_nonempty n)).choose
  ∑' k : ℕ, ((seqI k) \ ⋃ r < k, seqI r).indicator
    (fun _ ↦ (μ (seqI k)).toReal⁻¹ * ∫ u in seqI k, ϕ u ∂μ) x

theorem treeTrunc_def (T : MeasurableTree μ) (ϕ : X → ℝ) (n : ℕ) (x : X) :
    treeTrunc T ϕ n x =
      let seqI := ((T.level_countable n).exists_eq_range (T.level_nonempty n)).choose
      ∑' k : ℕ, ((seqI k) \ ⋃ r < k, seqI r).indicator
        (fun _ ↦ (μ (seqI k)).toReal⁻¹ * ∫ u in seqI k, ϕ u ∂μ) x := rfl

/-- The $\mu$-null set of all pairwise intersections of almost disjoint tree elements. -/
def treeOverlapNull (T : MeasurableTree μ) : Set X :=
  ⋃ A ∈ T.sets, ⋃ B ∈ T.sets, ⋃ (_ : AEDisjoint μ A B), (A ∩ B)

lemma measurableSet_treeOverlapNull (T : MeasurableTree μ) :
    MeasurableSet (treeOverlapNull T) :=
  MeasurableSet.biUnion T.sets_countable fun _ hA ↦
    MeasurableSet.biUnion T.sets_countable fun _ hB ↦
      MeasurableSet.iUnion fun _ ↦ (T.measurableSet hA).inter (T.measurableSet hB)

lemma measure_treeOverlapNull (T : MeasurableTree μ) :
    μ (treeOverlapNull T) = 0 := by
  dsimp only [treeOverlapNull]
  rw [measure_biUnion_null_iff T.sets_countable]
  intro A _
  rw [measure_biUnion_null_iff T.sets_countable]
  intro B _
  rw [measure_iUnion_null_iff]
  intro hdisj
  exact hdisj

lemma unique_level_mem_of_notMem_treeOverlapNull {T : MeasurableTree μ}
    {x : X} (hx : x ∉ treeOverlapNull T) {m : ℕ} {I₁ I₂ : Set X}
    (hI₁ : I₁ ∈ T.level m) (hx₁ : x ∈ I₁)
    (hI₂ : I₂ ∈ T.level m) (hx₂ : x ∈ I₂) :
    I₁ = I₂ := by
  by_contra hne
  apply hx
  refine mem_iUnion.mpr ⟨I₁, mem_iUnion.mpr ⟨T.level_subset_sets m hI₁, ?_⟩⟩
  refine mem_iUnion.mpr ⟨I₂, mem_iUnion.mpr ⟨T.level_subset_sets m hI₂, ?_⟩⟩
  exact mem_iUnion.mpr ⟨T.level_pairwise_aeDisjoint m hI₁ hI₂ hne, ⟨hx₁, hx₂⟩⟩

/-- Properties of the level-$n$ tree truncation $\phi_n$: measurability, bounds, preservation of
averages on tree sets of level $\le n$, $\mu$-a.e. attainment of $\mathcal{M}_{\mathcal{T}}\phi_n$
(`Eq. (123)`), and $\mu$-a.e. convergence $\mathcal{M}_{\mathcal{T}}\phi_n \to
\mathcal{M}_{\mathcal{T}}\phi$ (`main.tex` lines 576–589). -/
theorem treeTrunc_properties (T : MeasurableTree μ) {ϕ : X → ℝ} {M : ℝ}
    (hϕ_meas : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x) (hϕ_le : ∀ x, ϕ x ≤ M) :
    (∀ n, Measurable (treeTrunc T ϕ n)) ∧
    (∀ n x, 0 ≤ treeTrunc T ϕ n x) ∧
    (∀ n x, treeTrunc T ϕ n x ≤ M) ∧
    (∀ n, ∫ x, treeTrunc T ϕ n x ∂μ = ∫ x, ϕ x ∂μ) ∧
    (∀ n, ∀ x ∉ treeOverlapNull T, ∃ I ∈ T.sets, x ∈ I ∧
      dyadicTreeMaximalReal T (treeTrunc T ϕ n) x =
        (μ I).toReal⁻¹ * ∫ u in I, treeTrunc T ϕ n u ∂μ) ∧
    (∀ x ∉ treeOverlapNull T, Tendsto (fun n ↦ dyadicTreeMaximalReal T (treeTrunc T ϕ n) x)
      atTop (𝓝 (dyadicTreeMaximalReal T ϕ x))) := by
  have hϕ_int : Integrable ϕ μ :=
    Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hϕ_meas.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hϕ_nn x)]; exact hϕ_le x)
  have havg_bound : ∀ {I : Set X}, I ∈ T.sets →
      0 ≤ (μ I).toReal⁻¹ * ∫ u in I, ϕ u ∂μ ∧
      (μ I).toReal⁻¹ * ∫ u in I, ϕ u ∂μ ≤ M := by
    intro I hI
    have hI_meas := T.measurableSet hI
    have hI_pos := T.pos_measure I hI
    have hI_fin := measure_ne_top μ I
    have htoReal_pos : 0 < (μ I).toReal := ENNReal.toReal_pos hI_pos.ne' hI_fin
    refine ⟨mul_nonneg (inv_nonneg.mpr htoReal_pos.le)
      (setIntegral_nonneg hI_meas fun _ _ ↦ hϕ_nn _), ?_⟩
    rw [inv_mul_le_iff₀ htoReal_pos]
    have hconst : ∫ _ in I, M ∂μ = (μ I).toReal * M := by
      rw [setIntegral_const, smul_eq_mul]; rfl
    rw [← hconst]
    exact setIntegral_mono_on hϕ_int.integrableOn (integrableOn_const (by simp)) hI_meas
      fun x _ ↦ hϕ_le x
  let seq : (n : ℕ) → ℕ → Set X := fun n ↦
    ((T.level_countable n).exists_eq_range (T.level_nonempty n)).choose
  have hseq_range : ∀ n, T.level n = range (seq n) := fun n ↦
    ((T.level_countable n).exists_eq_range (T.level_nonempty n)).choose_spec
  have hseq_mem : ∀ n k, seq n k ∈ T.level n := fun n k ↦ by
    rw [hseq_range n]; exact mem_range_self k
  let piece : (n : ℕ) → ℕ → Set X := fun n k ↦ (seq n k) \ ⋃ r < k, seq n r
  let isFirst : ℕ → ℕ → Prop := fun n k ↦ ∀ r < k, seq n r ≠ seq n k
  have hpiece_empty_of_not_first : ∀ n k, ¬ isFirst n k → piece n k = ∅ := by
    intro n k hnot
    simp only [isFirst, not_forall, not_not] at hnot
    obtain ⟨r, hr, hreq⟩ := hnot
    ext x
    simp only [piece, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false, iff_false, not_and, not_not]
    intro hxk
    exact ⟨r, hr, hreq.symm ▸ hxk⟩
  have hpiece_meas : ∀ n k, MeasurableSet (piece n k) := fun n k ↦
    (T.measurableSet (T.level_subset_sets n (hseq_mem n k))).diff
      (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦
        T.measurableSet (T.level_subset_sets n (hseq_mem n r)))
  have hpiece_disj : ∀ n, Pairwise (Function.onFun Disjoint (piece n)) := by
    intro n k₁ k₂ hne
    wlog hlt : k₁ < k₂ generalizing k₁ k₂
    · exact (this (k₁ := k₂) (k₂ := k₁) hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    refine disjoint_iff_inter_eq_empty.mpr ?_
    ext x
    simp only [piece, mem_inter_iff, Set.mem_sdiff, mem_iUnion, mem_empty_iff_false, iff_false]
    rintro ⟨⟨hx1, _⟩, ⟨_, hnot⟩⟩
    exact hnot ⟨k₁, hlt, hx1⟩
  have hpiece_iUnion : ∀ n, (⋃ k : ℕ, piece n k) = univ := by
    intro n
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hxU : x ∈ ⋃₀ (T.level n) := T.sUnion_level n ▸ mem_univ x
    rw [hseq_range n] at hxU
    obtain ⟨_, ⟨k, rfl⟩, hxk⟩ := mem_sUnion.mp hxU
    classical
    have hex : ∃ r : ℕ, x ∈ seq n r := ⟨k, hxk⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro r hr
    exact Nat.find_min hex hr
  have hpiece_ae : ∀ n k, isFirst n k → piece n k =ᵐ[μ] seq n k := by
    intro n k hk_first
    rw [ae_eq_set]
    refine ⟨measure_mono_null (sdiff_eq_empty.mpr sdiff_subset ▸ Subset.rfl) measure_empty, ?_⟩
    have hsub : seq n k \ piece n k ⊆ ⋃ r ∈ {r : ℕ | r < k}, (seq n k ∩ seq n r) := by
      rintro x ⟨hxk, hnot⟩
      simp only [piece, Set.mem_sdiff, mem_iUnion, not_and, not_not] at hnot
      obtain ⟨r, hr, hxr⟩ := hnot hxk
      exact mem_iUnion.mpr ⟨r, mem_iUnion.mpr ⟨hr, ⟨hxk, hxr⟩⟩⟩
    refine measure_mono_null hsub ?_
    rw [measure_biUnion_null_iff (to_countable _)]
    intro r hr
    exact T.level_pairwise_aeDisjoint n (hseq_mem n k) (hseq_mem n r) (Ne.symm (hk_first r hr))
  have htrunc_eq : ∀ n x, treeTrunc T ϕ n x =
      ∑' k : ℕ, (piece n k).indicator
        (fun _ ↦ (μ (seq n k)).toReal⁻¹ * ∫ u in seq n k, ϕ u ∂μ) x := fun _ _ ↦ rfl
  have htrunc_at : ∀ n k {x : X}, x ∈ piece n k →
      treeTrunc T ϕ n x = (μ (seq n k)).toReal⁻¹ * ∫ u in seq n k, ϕ u ∂μ := by
    intro n k x hx
    rw [htrunc_eq n x, tsum_eq_single k (fun r hr ↦ indicator_of_notMem
      (fun hxr ↦ disjoint_left.mp (hpiece_disj n hr) hxr hx) _), indicator_of_mem hx]
  have htrunc_meas : ∀ n, Measurable (treeTrunc T ϕ n) := by
    intro n
    refine measurable_of_tendsto_metrizable
      (f := fun K : ℕ ↦ fun x ↦ ∑ k ∈ Finset.range K, (piece n k).indicator
        (fun _ ↦ (μ (seq n k)).toReal⁻¹ * ∫ u in seq n k, ϕ u ∂μ) x)
      (fun K ↦ Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator (hpiece_meas n k))
      (tendsto_pi_nhds.mpr fun x ↦ ?_)
    obtain ⟨k₀, hxk₀⟩ := mem_iUnion.mp (hpiece_iUnion n ▸ mem_univ x)
    refine Summable.tendsto_sum_tsum_nat (summable_of_ne_finset_zero (s := Finset.range (k₀ + 1))
      fun k hk ↦ ?_)
    rw [Finset.mem_range, not_lt] at hk
    exact indicator_of_notMem (fun hxk ↦ disjoint_left.mp (hpiece_disj n (by omega)) hxk hxk₀) _
  have htrunc_nn : ∀ n x, 0 ≤ treeTrunc T ϕ n x := by
    intro n x
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hpiece_iUnion n ▸ mem_univ x)
    rw [htrunc_at n k hxk]
    exact (havg_bound (T.level_subset_sets n (hseq_mem n k))).1
  have htrunc_le : ∀ n x, treeTrunc T ϕ n x ≤ M := by
    intro n x
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hpiece_iUnion n ▸ mem_univ x)
    rw [htrunc_at n k hxk]
    exact (havg_bound (T.level_subset_sets n (hseq_mem n k))).2
  have htrunc_int : ∀ n, Integrable (treeTrunc T ϕ n) μ := fun n ↦
    Integrable.mono' (g := fun _ ↦ M) (integrable_const M) (htrunc_meas n).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (htrunc_nn n x)]; exact htrunc_le n x)
  have havg_eq_le : ∀ n {I : Set X}, (∃ m ≤ n, I ∈ T.level m) →
      ∫ u in I, treeTrunc T ϕ n u ∂μ = ∫ u in I, ϕ u ∂μ := by
    intro n I ⟨m, hmn, hIlev⟩
    let K_sub : Set ℕ := {k : ℕ | isFirst n k ∧ seq n k ⊆ I}
    have hI_ae : I =ᵐ[μ] ⋃ k : K_sub, piece n k.1 := by
      have hsub1 : (⋃ k : K_sub, piece n k.1) ⊆ I :=
        iUnion_subset fun k ↦ sdiff_subset.trans k.2.2
      have hsub2 : I ⊆ (⋃ k : K_sub, piece n k.1) ∪
          ⋃ k ∈ {k : ℕ | ¬ seq n k ⊆ I}, (I ∩ seq n k) := by
        intro x hxI
        obtain ⟨k, hxk⟩ := mem_iUnion.mp (hpiece_iUnion n ▸ mem_univ x)
        have hk_first : isFirst n k := by
          by_contra hnot
          rw [hpiece_empty_of_not_first n k hnot] at hxk
          exact hxk
        by_cases hkI : seq n k ⊆ I
        · exact Or.inl (mem_iUnion.mpr ⟨⟨k, ⟨hk_first, hkI⟩⟩, hxk⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hkI, ⟨hxI, hxk.1⟩⟩⟩)
      have hnull : μ (⋃ k ∈ {k : ℕ | ¬ seq n k ⊆ I}, (I ∩ seq n k)) = 0 := by
        rw [measure_biUnion_null_iff (to_countable _)]
        intro k hk
        by_contra hnd
        exact hk (T.subset_of_level_le_of_not_aeDisjoint hmn hIlev (hseq_mem n k) hnd)
      have hsdiff_sub : I \ ⋃ k : K_sub, piece n k.1 ⊆
          ⋃ k ∈ {k : ℕ | ¬ seq n k ⊆ I}, (I ∩ seq n k) := by
        intro x ⟨hxI, hnot⟩
        rcases hsub2 hxI with h1 | h2
        · exact (hnot h1).elim
        · exact h2
      rw [ae_eq_set]
      exact ⟨measure_mono_null hsdiff_sub hnull,
        measure_mono_null (sdiff_eq_empty.mpr hsub1).subset measure_empty⟩
    have hdisj_K : Pairwise (Function.onFun Disjoint fun k : K_sub ↦ piece n k.1) :=
      fun a b hab ↦ hpiece_disj n (fun h ↦ hab (Subtype.ext h))
    have hmeas_K : ∀ k : K_sub, MeasurableSet (piece n k.1) := fun k ↦ hpiece_meas n k.1
    rw [setIntegral_congr_set hI_ae,
      integral_iUnion hmeas_K hdisj_K (htrunc_int n).integrableOn]
    have hterm : ∀ k : K_sub,
        ∫ u in piece n k.1, treeTrunc T ϕ n u ∂μ = ∫ u in seq n k.1, ϕ u ∂μ := by
      intro k
      have hcongr : EqOn (treeTrunc T ϕ n)
          (fun _ ↦ (μ (seq n k.1)).toReal⁻¹ * ∫ u in seq n k.1, ϕ u ∂μ) (piece n k.1) :=
        fun _ hx ↦ htrunc_at n k.1 hx
      rw [setIntegral_congr_fun (hpiece_meas n k.1) hcongr, setIntegral_const, smul_eq_mul,
        Measure.real, measure_congr (hpiece_ae n k.1 k.2.1)]
      have hk_sets := T.level_subset_sets n (hseq_mem n k.1)
      have hpos := ENNReal.toReal_pos (T.pos_measure _ hk_sets).ne' (measure_ne_top μ _)
      field_simp [hpos.ne']
    simp_rw [hterm]
    have hI_ae2 : I =ᵐ[μ] ⋃ k : K_sub, seq n k.1 :=
      hI_ae.trans (EventuallyEqSet.countable_iUnion fun k ↦ hpiece_ae n k.1 k.2.1)
    have hdisj_K2 : Pairwise (Function.onFun (AEDisjoint μ) fun k : K_sub ↦ seq n k.1) := by
      intro a b hab
      have hne_idx : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
      have hne_set : seq n a.1 ≠ seq n b.1 := by
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · exact b.2.1 a.1 hlt
        · exact (hne_idx heq).elim
        · exact (a.2.1 b.1 hgt).symm
      exact T.level_pairwise_aeDisjoint n (hseq_mem n a.1) (hseq_mem n b.1) hne_set
    have hmeas_K2 : ∀ k : K_sub, MeasurableSet (seq n k.1) := fun k ↦
      T.measurableSet (T.level_subset_sets n (hseq_mem n k.1))
    rw [setIntegral_congr_set hI_ae2,
      integral_iUnion_ae (fun k ↦ (hmeas_K2 k).nullMeasurableSet) hdisj_K2 hϕ_int.integrableOn]
  have havg_eq_gt : ∀ n {J : Set X}, (∃ m, n ≤ m ∧ J ∈ T.level m) →
      ∃ I ∈ T.level n, J ⊆ I ∧
        (μ J).toReal⁻¹ * ∫ u in J, treeTrunc T ϕ n u ∂μ =
          (μ I).toReal⁻¹ * ∫ u in I, ϕ u ∂μ := by
    intro n J ⟨m, hnm, hJlev⟩
    have hJ := T.level_subset_sets m hJlev
    have hJ_pos := T.pos_measure J hJ
    have hJ_U : J ⊆ ⋃ k : ℕ, piece n k := (hpiece_iUnion n).symm ▸ subset_univ J
    have hex_k : ∃ k : ℕ, 0 < μ (J ∩ piece n k) := by
      by_contra hall
      push Not at hall
      have hzero : μ J = 0 := by
        rw [← inter_eq_left.mpr hJ_U, inter_iUnion]
        exact measure_iUnion_null fun k ↦ nonpos_iff_eq_zero.mp (hall k)
      exact hJ_pos.ne' hzero
    obtain ⟨k, hk_pos⟩ := hex_k
    have hk_first : isFirst n k := by
      by_contra hnot
      rw [hpiece_empty_of_not_first n k hnot, inter_empty, measure_empty] at hk_pos
      exact lt_irrefl _ hk_pos
    have hnd : ¬ AEDisjoint μ (seq n k) J := by
      rw [AEDisjoint, inter_comm]
      exact fun h0 ↦ hk_pos.ne' (nonpos_iff_eq_zero.mp
        ((measure_mono (inter_subset_inter Subset.rfl sdiff_subset)).trans h0.le))
    have hJ_sub_I : J ⊆ seq n k :=
      T.subset_of_level_le_of_not_aeDisjoint hnm (hseq_mem n k) hJlev hnd
    refine ⟨seq n k, hseq_mem n k, hJ_sub_I, ?_⟩
    have hJ_ae_piece : J ∩ piece n k =ᵐ[μ] J := by
      have h1 : J ∩ piece n k =ᵐ[μ] J ∩ seq n k :=
        EventuallyEqSet.inter EventuallyEqSet.rfl (hpiece_ae n k hk_first)
      rwa [inter_eq_left.mpr hJ_sub_I] at h1
    have hcongr : EqOn (treeTrunc T ϕ n)
        (fun _ ↦ (μ (seq n k)).toReal⁻¹ * ∫ u in seq n k, ϕ u ∂μ) (J ∩ piece n k) :=
      fun _ hx ↦ htrunc_at n k hx.2
    rw [← setIntegral_congr_set hJ_ae_piece,
      setIntegral_congr_fun ((T.measurableSet hJ).inter (hpiece_meas n k)) hcongr,
      setIntegral_const, smul_eq_mul, Measure.real, measure_congr hJ_ae_piece]
    have hJ_toReal := ENNReal.toReal_pos hJ_pos.ne' (measure_ne_top μ J)
    field_simp [hJ_toReal.ne']
  have htrunc_total : ∀ n, ∫ x, treeTrunc T ϕ n x ∂μ = ∫ x, ϕ x ∂μ := by
    intro n
    rw [← setIntegral_univ, ← setIntegral_univ (f := ϕ)]
    exact havg_eq_le n ⟨0, Nat.zero_le n, by simp [T.level_zero]⟩
  have havg_ennreal : ∀ (ψ : X → ℝ) (hψm : Measurable ψ) (hψnn : ∀ x, 0 ≤ ψ x)
      (hψle : ∀ x, ψ x ≤ M) {I : Set X} (hI : I ∈ T.sets),
      ((μ I)⁻¹ * ∫⁻ u in I, ‖ψ u‖ₑ ∂μ).toReal = (μ I).toReal⁻¹ * ∫ u in I, ψ u ∂μ := by
    intro ψ hψm hψnn hψle I hI
    have hψ_int : Integrable ψ μ :=
      Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hψm.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (hψnn x)]; exact hψle x)
    have hI_meas := T.measurableSet hI
    have hlint : ∫⁻ u in I, ‖ψ u‖ₑ ∂μ = ENNReal.ofReal (∫ u in I, ψ u ∂μ) := by
      rw [setLIntegral_congr_fun hI_meas (fun u _ ↦ Real.eNorm_of_nonneg (hψnn u)),
        ← ofReal_integral_eq_lintegral_ofReal hψ_int.integrableOn (Eventually.of_forall hψnn)]
    rw [hlint, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (setIntegral_nonneg hI_meas fun u _ ↦ hψnn u)]
  have hex_anc : ∀ (x : X) (m : ℕ), ∃ I ∈ T.level m, x ∈ I := fun x m ↦ by
    obtain ⟨I, hIm, hxI⟩ := mem_sUnion.mp (T.sUnion_level m ▸ mem_univ x)
    exact ⟨I, hIm, hxI⟩
  let anc : X → ℕ → Set X := fun x m ↦ (hex_anc x m).choose
  have hanc_lev : ∀ x m, anc x m ∈ T.level m := fun x m ↦ (hex_anc x m).choose_spec.1
  have hanc_mem : ∀ x m, x ∈ anc x m := fun x m ↦ (hex_anc x m).choose_spec.2
  have hanc_sets : ∀ x m, anc x m ∈ T.sets := fun x m ↦ T.level_subset_sets m (hanc_lev x m)
  have hmax_char : ∀ (ψ : X → ℝ) (hψm : Measurable ψ) (hψnn : ∀ x, 0 ≤ ψ x)
      (hψle : ∀ x, ψ x ≤ M) {x : X} (hx : x ∉ treeOverlapNull T),
      dyadicTreeMaximalReal T ψ x =
        ⨆ m : ℕ, (μ (anc x m)).toReal⁻¹ * ∫ u in anc x m, ψ u ∂μ := by
    intro ψ hψm hψnn hψle x hx
    have hbdd_sup :
        BddAbove (range fun m : ℕ ↦ (μ (anc x m)).toReal⁻¹ * ∫ u in anc x m, ψ u ∂μ) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨m, rfl⟩
      have hψ_int : Integrable ψ μ :=
        Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hψm.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hψnn y)]; exact hψle y)
      have hpos := ENNReal.toReal_pos (T.pos_measure _ (hanc_sets x m)).ne' (measure_ne_top μ _)
      rw [inv_mul_le_iff₀ hpos]
      have hconst : ∫ _ in anc x m, M ∂μ = (μ (anc x m)).toReal * M := by
        rw [setIntegral_const, smul_eq_mul]; rfl
      rw [← hconst]
      exact setIntegral_mono_on hψ_int.integrableOn (integrableOn_const (by simp))
        (T.measurableSet (hanc_sets x m)) fun y _ ↦ hψle y
    refine le_antisymm ?_ ?_
    · have hM_lt : dyadicTreeMaximal T ψ x < ⊤ :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ψ x).trans_lt
          ((essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
            dsimp only; rw [Real.eNorm_of_nonneg (hψnn y)]
            exact ENNReal.ofReal_le_ofReal (hψle y))).trans_lt ENNReal.ofReal_lt_top)
      have hnonneg_sup : 0 ≤ ⨆ m : ℕ, (μ (anc x m)).toReal⁻¹ * ∫ u in anc x m, ψ u ∂μ :=
        (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
          (setIntegral_nonneg (T.measurableSet (hanc_sets x 0)) fun _ _ ↦ hψnn _)).trans
          (le_ciSup hbdd_sup 0)
      rw [dyadicTreeMaximalReal_def]
      refine ENNReal.toReal_le_of_le_ofReal hnonneg_sup ?_
      rw [dyadicTreeMaximal_def]
      refine iSup₂_le fun I hI ↦ iSup_le fun hxI ↦ ?_
      have hI_ex := hI
      rw [T.sets_eq_iUnion_level', mem_iUnion] at hI_ex
      obtain ⟨m, hIlev⟩ := hI_ex
      have hIeq : I = anc x m :=
        unique_level_mem_of_notMem_treeOverlapNull hx hIlev hxI (hanc_lev x m) (hanc_mem x m)
      have hval_le : (μ I).toReal⁻¹ * ∫ u in I, ψ u ∂μ ≤
          ⨆ m : ℕ, (μ (anc x m)).toReal⁻¹ * ∫ u in anc x m, ψ u ∂μ := by
        rw [hIeq]
        exact le_ciSup hbdd_sup m
      have hψ_int : Integrable ψ μ :=
        Integrable.mono' (g := fun _ ↦ M) (integrable_const M) hψm.aestronglyMeasurable
          (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hψnn y)]; exact hψle y)
      have hfin_avg : (μ I)⁻¹ * ∫⁻ u in I, ‖ψ u‖ₑ ∂μ ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (T.pos_measure I hI).ne')
          ((setLIntegral_le_lintegral I _).trans_lt hψ_int.2).ne
      rw [← ENNReal.ofReal_toReal hfin_avg]
      exact (ENNReal.ofReal_le_ofReal_iff hnonneg_sup).mpr
        ((havg_ennreal ψ hψm hψnn hψle hI).symm ▸ hval_le)
    · refine ciSup_le fun m ↦ ?_
      rw [← havg_ennreal ψ hψm hψnn hψle (hanc_sets x m)]
      have hM_lt : dyadicTreeMaximal T ψ x < ⊤ :=
        (dyadicTreeMaximal_le_eLpNormEssSup T ψ x).trans_lt
          ((essSup_le_of_ae_le (ENNReal.ofReal M) (Eventually.of_forall fun y ↦ by
            dsimp only; rw [Real.eNorm_of_nonneg (hψnn y)]
            exact ENNReal.ofReal_le_ofReal (hψle y))).trans_lt ENNReal.ofReal_lt_top)
      exact ENNReal.toReal_mono hM_lt.ne (avg_le_dyadicTreeMaximal (hanc_sets x m) (hanc_mem x m))
  have htrunc_chain : ∀ (n : ℕ) {x : X} (hx : x ∉ treeOverlapNull T) (m : ℕ),
      (μ (anc x m)).toReal⁻¹ * ∫ u in anc x m, treeTrunc T ϕ n u ∂μ =
        (μ (anc x (min m n))).toReal⁻¹ * ∫ u in anc x (min m n), ϕ u ∂μ := by
    intro n x hx m
    by_cases hmn : m ≤ n
    · rw [min_eq_left hmn, havg_eq_le n ⟨m, hmn, hanc_lev x m⟩]
    · push Not at hmn
      rw [min_eq_right hmn.le]
      obtain ⟨I, hIlev, hsub, havg⟩ := havg_eq_gt n ⟨m, hmn.le, hanc_lev x m⟩
      have hIeq : I = anc x n :=
        unique_level_mem_of_notMem_treeOverlapNull hx hIlev (hsub (hanc_mem x m))
          (hanc_lev x n) (hanc_mem x n)
      rwa [hIeq] at havg
  refine ⟨htrunc_meas, htrunc_nn, htrunc_le, htrunc_total, ?_, ?_⟩
  · intro n x hx
    let S_n : Finset ℝ := (Finset.range (n + 1)).image
      fun m ↦ (μ (anc x m)).toReal⁻¹ * ∫ u in anc x m, ϕ u ∂μ
    have hS_ne : S_n.Nonempty :=
      ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
    obtain ⟨m₀, hm₀_mem, hm₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S_n hS_ne)
    have hm₀_le : m₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm₀_mem)
    refine ⟨anc x m₀, hanc_sets x m₀, hanc_mem x m₀, ?_⟩
    rw [hmax_char (treeTrunc T ϕ n) (htrunc_meas n) (htrunc_nn n) (htrunc_le n) hx,
      havg_eq_le n ⟨m₀, hm₀_le, hanc_lev x m₀⟩]
    refine le_antisymm (ciSup_le fun m ↦ ?_) ?_
    · rw [htrunc_chain n hx m, hm₀_eq]
      exact Finset.le_max' S_n _ (Finset.mem_image.mpr
        ⟨min m n, Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right m n)), rfl⟩)
    · have h1 := htrunc_chain n hx m₀
      rw [min_eq_left hm₀_le] at h1
      rw [← h1]
      exact le_ciSup
        (f := fun m : ℕ ↦ (μ (anc x m)).toReal⁻¹ * ∫ u in anc x m, treeTrunc T ϕ n u ∂μ)
        ⟨M, by
          rintro _ ⟨m, rfl⟩
          dsimp only
          rw [htrunc_chain n hx m]
          exact (havg_bound (hanc_sets x (min m n))).2⟩ m₀
  · intro x hx
    let a : ℕ → ℝ := fun m ↦ (μ (anc x m)).toReal⁻¹ * ∫ u in anc x m, ϕ u ∂μ
    let b : ℕ → ℝ := fun n ↦ dyadicTreeMaximalReal T (treeTrunc T ϕ n) x
    have ha_bdd : BddAbove (range a) :=
      ⟨M, by rintro _ ⟨m, rfl⟩; exact (havg_bound (hanc_sets x m)).2⟩
    have hb_eq : ∀ n : ℕ, b n = ⨆ m : ℕ, a (min m n) := fun n ↦ by
      dsimp only [b]
      rw [hmax_char (treeTrunc T ϕ n) (htrunc_meas n) (htrunc_nn n) (htrunc_le n) hx]
      exact iSup_congr fun m ↦ htrunc_chain n hx m
    have hb_le_sup : ∀ n : ℕ, b n ≤ ⨆ m : ℕ, a m := fun n ↦ by
      rw [hb_eq n]
      exact ciSup_le fun m ↦ le_ciSup ha_bdd (min m n)
    rw [hmax_char ϕ hϕ_meas hϕ_nn hϕ_le hx]
    refine tendsto_order.2
      ⟨fun y hy ↦ ?_, fun y hy ↦ Eventually.of_forall fun n ↦ (hb_le_sup n).trans_lt hy⟩
    obtain ⟨m₀, hm₀⟩ := (lt_ciSup_iff ha_bdd).mp hy
    refine eventually_atTop.mpr ⟨m₀, fun n hn ↦ hm₀.trans_le ?_⟩
    change a m₀ ≤ b n
    rw [hb_eq n]
    have hbdd_n : BddAbove (range fun k : ℕ ↦ a (min k n)) :=
      ⟨M, by rintro _ ⟨k, rfl⟩; exact (havg_bound (hanc_sets x (min k n))).2⟩
    calc a m₀ = a (min m₀ n) := by rw [min_eq_left hn]
      _ ≤ ⨆ k : ℕ, a (min k n) := le_ciSup hbdd_n m₀

end TreeTruncation

end Papers.arxiv_2104_03585
