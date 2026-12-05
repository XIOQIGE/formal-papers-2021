module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.ChoquetDominance
public import Papers.arxiv_2109_10612.OrliczRiskConvergence
public import PaperLib.MeasureTheory.Measure.AtomlessTransport

/-!
# Orlicz Regularity, Ando's Criterion, and Weak* Topology Coincidence for Core Scenario Sets

This module formalizes the Orlicz-space and weak*-topology properties of the Schmeidler core
scenario set $\mathcal{S}_f$ from Section 4 (`line 316`) of Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

1. **Core membership of `distortionDeriv f`**: On $((0, 1), m)$, the right-derivative
   `distortionDeriv f` belongs to $\mathcal{S}_f$ (`distortionDeriv_mem_choquetScenarioSet`).
2. **Orlicz regularity**: `choquetScenarioSet_inOrlicz_of_memOrlicz` and
   `choquetScenarioSet_inOrlicz_iff` establish that if $f' \in L^\Phi(0, 1)$ then
   $\mathcal{S}_f \subset L^\Phi(P)$, and conversely on an atomless probability space
   $(\Omega, \mathcal{F}, P)$, $\mathcal{S}_f \subset L^\Phi(P)$ implies $f' \in L^\Phi(0, 1)$.
3. **Ando's criterion (`choquetScenarioSet_satisfiesAndo`)**: Whenever $f' \in L^\Phi(0, 1)$,
   $\mathcal{S}_f$ automatically satisfies Ando's modular decay condition
   $\lim_{\lambda \to \infty} \sup_{h \in \mathcal{S}_f} \lambda \mathbb{E}[\Phi(h/\lambda)] = 0$.
4. **Coincidence of weak topologies (`weakStar_tendsto_iff_weakL1_tendsto_on_choquetScenarioSet`)**:
   When $f' \in L^\Phi(0, 1)$, convergence along any filter in $\mathcal{S}_f$ with respect to
   $\sigma(L^\Phi, L^\Psi)$ coincides with convergence with respect to $\sigma(L^1, L^\infty)$.

## Main declarations

* `Papers.«arxiv-2109.10612».distortionDeriv_mem_choquetScenarioSet`
* `Papers.«arxiv-2109.10612».choquetScenarioSet_inOrlicz_of_memOrlicz`
* `Papers.«arxiv-2109.10612».choquetScenarioSet_inOrlicz_iff`
* `Papers.«arxiv-2109.10612».choquetScenarioSet_satisfiesAndo`
* `Papers.«arxiv-2109.10612».weakStar_tendsto_iff_weakL1_tendsto_on_choquetScenarioSet`

## Source correspondence

* `main.tex`, Section 4 (`line 316`).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section ChoquetOrliczAndo

/-- On `((0, 1), unitProbMeasure)`, the right-derivative `distortionDeriv f` belongs to the
Schmeidler core `choquetScenarioSet unitProbMeasure hf`. -/
theorem distortionDeriv_mem_choquetScenarioSet {f : ℝ → ℝ} (hf : IsConvexDistortion f) :
    distortionDeriv f ∈ (choquetScenarioSet unitProbMeasure hf).densities := by
  rw [mem_choquetScenarioSet_iff_without_nonneg unitProbMeasure hf]
  refine ⟨hf.integrable_distortionDeriv_unit, hf.integral_distortionDeriv_unit, fun B hB ↦ ?_⟩
  have hcompl : (∫ t in B, distortionDeriv f t ∂unitProbMeasure) +
      ∫ t in Bᶜ, distortionDeriv f t ∂unitProbMeasure = 1 := by
    rw [MeasureTheory.integral_add_compl hB hf.integrable_distortionDeriv_unit,
      hf.integral_distortionDeriv_unit]
  let u : ℝ := 1 - unitProbMeasure.real Bᶜ
  have hu : u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr measureReal_le_one,
    sub_le_self 1 measureReal_nonneg⟩
  have hBc_mass : unitProbMeasure.real Bᶜ ≤ 1 - u := by dsimp only [u]; linarith
  have hBc_le := hf.setIntegral_distortionDeriv_le_one_sub hB.compl hu hBc_mass
  have hu_eq : u = unitProbMeasure.real B := by
    have h1 : unitProbMeasure.real B + unitProbMeasure.real Bᶜ = 1 := by
      rw [← measureReal_union disjoint_compl_right hB.compl, union_compl_self, probReal_univ]
    dsimp only [u]; linarith
  rw [hu_eq] at hBc_le
  linarith

/-- Modular dominance for `h ∈ choquetScenarioSet P hf`: if `Φ (k * distortionDeriv f ·)` is
integrable on `(0, 1)` for `k : ℝ`, then `Φ (k * h ·)` is integrable on `Ω` and
`∫ ω, Φ (k * h ω) ∂P ≤ ∫ t, Φ (k * distortionDeriv f t) ∂unitProbMeasure`. -/
theorem integrable_and_integral_comp_youngPhi_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    {h : Ω → ℝ} (hh : h ∈ (choquetScenarioSet P hf).densities) (k : ℝ)
    (hint_f' : Integrable (fun t ↦ Φ (k * distortionDeriv f t)) unitProbMeasure) :
    Integrable (fun ω ↦ Φ (k * h ω)) P ∧
      ∫ ω, Φ (k * h ω) ∂P ≤ ∫ t, Φ (k * distortionDeriv f t) ∂unitProbMeasure := by
  let g : ℝ → ℝ := fun x ↦ Φ (k * x)
  have hg_conv : ConvexOn ℝ (Ici (0 : ℝ)) g := by
    refine ⟨convex_Ici (0 : ℝ), fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [g, smul_eq_mul]
    have hmul : k * (a * x + b * y) = a * (k * x) + b * (k * y) := by ring
    rw [hmul]
    simpa [smul_eq_mul] using hΦ.convexOn.2 (mem_univ (k * x)) (mem_univ (k * y)) ha hb hab
  exact integral_comp_le_of_mem_choquetScenarioSet hf hh hg_conv hint_f'

/-- **Delbaen Section 4 (`line 316`, sufficiency of $f' \in L^\Phi(0, 1)$)**:
If `distortionDeriv f ∈ L^\Phi(0, 1)`, then `choquetScenarioSet P hf` is contained in
$L^\Phi(P)$. -/
theorem choquetScenarioSet_inOrlicz_of_memOrlicz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hf' : MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure) :
    (choquetScenarioSet P hf).InOrlicz Φ := by
  rw [ScenarioSet.inOrlicz_iff]
  intro h hh
  obtain ⟨k, hk, hint_f'⟩ := exists_integrable_mul_of_memOrlicz hΦ hf'
  have hh_m : AEStronglyMeasurable h P :=
    ((choquetScenarioSet P hf).mem_L1 h hh).aestronglyMeasurable
  exact memOrlicz_of_integrable_mul hΦ hh_m hk
    (integrable_and_integral_comp_youngPhi_le hf hΦ hh k hint_f').1

/-- **Delbaen Section 4 (`line 316`, equivalence
$\mathcal{S}_f \subset L^\Phi \iff f' \in L^\Phi$)**:
On an atomless probability space `(Ω, P)`, `choquetScenarioSet P hf` lies in $L^\Phi(P)$ if and
only if `distortionDeriv f` lies in $L^\Phi(0, 1)$. -/
theorem choquetScenarioSet_inOrlicz_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) :
    (choquetScenarioSet P hf).InOrlicz Φ ↔
      MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure := by
  refine ⟨fun hS ↦ ?_, choquetScenarioSet_inOrlicz_of_memOrlicz hf hΦ⟩
  rw [ScenarioSet.inOrlicz_iff] at hS
  obtain ⟨U, hU, -, hU_map⟩ := IsAtomless.exists_uniform_Ioo P
  rw [← unitProbMeasure_def] at hU_map
  let h₀ : Ω → ℝ := distortionDeriv f ∘ U
  have hh₀_nn : ∀ᵐ ω ∂P, 0 ≤ h₀ ω :=
    Eventually.of_forall fun ω ↦ hf.distortionDeriv_nonneg (U ω)
  have hh₀_mem : h₀ ∈ (choquetScenarioSet P hf).densities := by
    rw [mem_choquetScenarioSet_iff_convex_dominance hf hh₀_nn]
    intro β _ hβ_f
    rw [← hU_map] at hβ_f ⊢
    have hβ_h : Integrable (fun ω ↦ β (distortionDeriv f (U ω))) P :=
      (integrable_map_measure hβ_f.1 hU.aemeasurable).mp hβ_f
    have hmap_int : ∫ t, β (distortionDeriv f t) ∂(P.map U) =
        ∫ ω, β (distortionDeriv f (U ω)) ∂P :=
      integral_map hU.aemeasurable hβ_f.1
    dsimp only [h₀, Function.comp_def]
    exact ⟨hβ_h, hmap_int.symm.le⟩
  have hh₀_orlicz : MemOrlicz (toYoungFunction Φ) (distortionDeriv f ∘ U) P :=
    hS h₀ hh₀_mem
  exact (memOrlicz_comp_map_iff hU hU_map hΦ hf.measurable_distortionDeriv).mp hh₀_orlicz

/-- **Delbaen Section 4 (`line 316`, Ando's criterion for $\mathcal{S}_f$)**:
Whenever `distortionDeriv f ∈ L^\Phi(0, 1)`, the Schmeidler core `choquetScenarioSet P hf`
automatically satisfies Ando's modular decay criterion `SatisfiesAndoCondition P Φ`. -/
theorem choquetScenarioSet_satisfiesAndo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ → ℝ} (hf : IsConvexDistortion f)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hf' : MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure) :
    SatisfiesAndoCondition P Φ (choquetScenarioSet P hf).densities := by
  obtain ⟨k₀, hk₀, hint_f'⟩ := exists_integrable_mul_of_memOrlicz hΦ hf'
  let S := choquetScenarioSet P hf
  rw [satisfiesAndoCondition_def]
  have hS_mem : ∀ h ∈ S.densities, MemOrlicz (toYoungFunction Φ) h P := by
    have h1 := choquetScenarioSet_inOrlicz_of_memOrlicz (P := P) hf hΦ hf'
    rw [ScenarioSet.inOrlicz_iff] at h1
    exact h1
  refine ⟨hS_mem, fun ε hε ↦ ?_⟩
  let g_dom : ℝ → ℝ := fun t ↦ (1 / k₀) * Φ (k₀ * distortionDeriv f t)
  have hg_dom_int : Integrable g_dom unitProbMeasure := hint_f'.const_mul (1 / k₀)
  have hpoint_tend : ∀ t : ℝ,
      Tendsto (fun lam : ℝ ↦ lam * Φ (distortionDeriv f t / lam)) atTop (𝓝 0) := by
    intro t
    let x : ℝ := distortionDeriv f t
    rcases eq_or_lt_of_le (hf.distortionDeriv_nonneg t) with hx0 | hx_pos
    · have heq : (fun lam : ℝ ↦ lam * Φ (distortionDeriv f t / lam)) = fun _ ↦ 0 := by
        ext lam
        change lam * Φ (x / lam) = 0
        have hx0' : x = 0 := hx0.symm
        rw [hx0', zero_div, hΦ.map_zero, mul_zero]
      rw [heq]
      exact tendsto_const_nhds
    · have hsl_tend : Tendsto (fun u : ℝ ↦ Φ u / u) (𝓝[>] 0) (𝓝 0) :=
        (MeasureTheory.isNFunction_iff.mp hΦ).2.2.2.1
      have hdiv_tend : Tendsto (fun lam : ℝ ↦ x / lam) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
        exact div_pos hx_pos hlam
      have hcomp := hsl_tend.comp hdiv_tend
      have hmul_tend := hcomp.const_mul x
      rw [mul_zero] at hmul_tend
      refine hmul_tend.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      dsimp only [Function.comp_def]
      change x * (Φ (x / lam) / (x / lam)) = lam * Φ (x / lam)
      field_simp [hx_pos.ne', hlam.ne']
      exact mul_div_cancel_left₀ _ hx_pos.ne'
  have hmeas_lam : ∀ lam : ℝ,
      AEStronglyMeasurable (fun t ↦ lam * Φ (distortionDeriv f t / lam)) unitProbMeasure := by
    intro lam
    have hcont : Continuous (fun t ↦ lam * Φ (t / lam)) :=
      continuous_const.mul (hΦ.continuous.comp (continuous_id.div_const lam))
    exact hcont.comp_aestronglyMeasurable hf.measurable_distortionDeriv.aestronglyMeasurable
  have hbound_dom : ∀ᶠ lam : ℝ in atTop, ∀ᵐ t ∂unitProbMeasure,
      ‖lam * Φ (distortionDeriv f t / lam)‖ ≤ g_dom t := by
    filter_upwards [eventually_ge_atTop (1 / k₀)] with lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le (one_div_pos.mpr hk₀) hlam
    refine Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg hlam_pos.le (hΦ.nonneg _))]
    let u : ℝ := 1 / (k₀ * lam)
    have hu_nn : 0 ≤ u := by positivity
    have hu_le1 : u ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 := (div_le_iff₀ hk₀).mp hlam
      linarith
    have harg : distortionDeriv f t / lam = u * (k₀ * distortionDeriv f t) := by
      dsimp only [u]
      field_simp [hk₀.ne', hlam_pos.ne']
    have hconv := hΦ.convexOn.2 (mem_univ (k₀ * distortionDeriv f t)) (mem_univ (0 : ℝ))
      hu_nn (sub_nonneg.mpr hu_le1) (add_sub_cancel _ _)
    simp only [smul_eq_mul, hΦ.map_zero, mul_zero, add_zero] at hconv
    rw [harg]
    calc lam * Φ (u * (k₀ * distortionDeriv f t))
        ≤ lam * (u * Φ (k₀ * distortionDeriv f t)) :=
          mul_le_mul_of_nonneg_left hconv hlam_pos.le
      _ = g_dom t := by
          dsimp only [u, g_dom]
          field_simp [hk₀.ne', hlam_pos.ne']
  have hunit_tend :
      Tendsto (fun lam : ℝ ↦ lam * ∫ t, Φ (distortionDeriv f t / lam) ∂unitProbMeasure)
        atTop (𝓝 0) := by
    have h0 : ∫ _ : ℝ, (0 : ℝ) ∂unitProbMeasure = 0 := integral_zero ℝ ℝ
    have ht := tendsto_integral_filter_of_dominated_convergence g_dom
      (Eventually.of_forall hmeas_lam) hbound_dom hg_dom_int
      (Eventually.of_forall hpoint_tend)
    rw [h0] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
    exact integral_const_mul lam _
  rw [Metric.tendsto_atTop] at hunit_tend
  obtain ⟨L₁, hL₁⟩ := hunit_tend ε hε
  refine ⟨max L₁ (1 / k₀), by positivity, fun lam hlam h hh ↦ ?_⟩
  have hlam_L₁ : L₁ ≤ lam := (le_max_left _ _).trans hlam
  have hlam_k₀ : 1 / k₀ ≤ lam := (le_max_right _ _).trans hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le (one_div_pos.mpr hk₀) hlam_k₀
  have hinv_pos : 0 < 1 / lam := one_div_pos.mpr hlam_pos
  have hinv_le : 1 / lam ≤ k₀ := by
    rw [div_le_iff₀ hlam_pos]
    have h1 := (div_le_iff₀ hk₀).mp hlam_k₀
    linarith
  have hint_lam_f' : Integrable (fun t ↦ Φ (distortionDeriv f t / lam)) unitProbMeasure := by
    have heq : (fun t ↦ Φ (distortionDeriv f t / lam)) =
        fun t ↦ Φ ((1 / lam) * distortionDeriv f t) := by
      ext t; ring_nf
    rw [heq]
    refine hint_f'.mono'
      ((hΦ.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        hf.measurable_distortionDeriv.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (hΦ.nonneg _)]
    exact hΦ.strictMonoOn_Ici.monotoneOn
      (mul_nonneg hinv_pos.le (hf.distortionDeriv_nonneg t))
      (mul_nonneg hk₀.le (hf.distortionDeriv_nonneg t))
      (mul_le_mul_of_nonneg_right hinv_le (hf.distortionDeriv_nonneg t))
  have heq_h : (fun ω ↦ Φ (h ω / lam)) = fun ω ↦ Φ ((1 / lam) * h ω) := by
    ext ω; ring_nf
  have heq_f : (fun t ↦ Φ (distortionDeriv f t / lam)) =
      fun t ↦ Φ ((1 / lam) * distortionDeriv f t) := by
    ext t; ring_nf
  have hdom := integrable_and_integral_comp_youngPhi_le hf hΦ hh (1 / lam) (heq_f ▸ hint_lam_f')
  have hint_h : Integrable (fun ω ↦ Φ (h ω / lam)) P := by
    rw [heq_h]; exact hdom.1
  have hle_unit : lam * ∫ ω, Φ (h ω / lam) ∂P ≤
      lam * ∫ t, Φ (distortionDeriv f t / lam) ∂unitProbMeasure := by
    rw [heq_h, heq_f]
    exact mul_le_mul_of_nonneg_left hdom.2 hlam_pos.le
  have hunit_small := hL₁ lam hlam_L₁
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (mul_nonneg hlam_pos.le (integral_nonneg fun _ ↦ hΦ.nonneg _))] at hunit_small
  exact ⟨hint_h, hle_unit.trans hunit_small.le⟩

/-- **Delbaen Section 4 (`line 316`, coincidence of $\sigma(L^\Phi, L^\Psi)$ and
$\sigma(L^1, L^\infty)$ on $\mathcal{S}_f$)**:
When `distortionDeriv f ∈ L^\Phi(0, 1)`, convergence along any filter `l` of densities in
`choquetScenarioSet P hf` against all `η ∈ L^\Psi(P)` is equivalent to convergence against
all `g ∈ L^\infty(P)`. -/
theorem weakStar_tendsto_iff_weakL1_tendsto_on_choquetScenarioSet {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : ℝ → ℝ} (hf : IsConvexDistortion f) {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ)
    (hf' : MemOrlicz (toYoungFunction Φ) (distortionDeriv f) unitProbMeasure)
    {l : Filter ι} {h : ι → Ω → ℝ} {h₀ : Ω → ℝ}
    (hh : ∀ i, h i ∈ (choquetScenarioSet P hf).densities)
    (hh₀ : h₀ ∈ (choquetScenarioSet P hf).densities) :
    (∀ η : Ω → ℝ, MemOrlicz (toYoungFunction (nComplement Φ)) η P →
      Tendsto (fun i ↦ ∫ ω, h i ω * η ω ∂P) l (𝓝 (∫ ω, h₀ ω * η ω ∂P))) ↔
    (∀ g : Ω → ℝ, MemLp g ⊤ P →
      Tendsto (fun i ↦ ∫ ω, h i ω * g ω ∂P) l (𝓝 (∫ ω, h₀ ω * g ω ∂P))) := by
  let Ψ := nComplement Φ
  have hΨ : IsNFunction Ψ := hΦ.nComplement
  have hS_orlicz : (choquetScenarioSet P hf).InOrlicz Φ :=
    choquetScenarioSet_inOrlicz_of_memOrlicz (P := P) hf hΦ hf'
  have hS_mem : ∀ g ∈ (choquetScenarioSet P hf).densities, MemOrlicz (toYoungFunction Φ) g P := by
    have h1 := hS_orlicz
    rw [ScenarioSet.inOrlicz_iff] at h1
    exact h1
  have hando : SatisfiesAndoCondition P Φ (choquetScenarioSet P hf).densities :=
    choquetScenarioSet_satisfiesAndo (P := P) hf hΦ hf'
  obtain ⟨R, hR⟩ := (choquetScenarioSet P hf).bddAbove_luxemburgNorm_of_inOrlicz hΦ hS_orlicz
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := by positivity
  refine ⟨fun hws g hg ↦ ?_, fun hL1 η hη ↦ ?_⟩
  · exact hws g ((memSmallOrlicz_of_memLp_top hΨ hg).memOrlicz hΨ)
  · obtain ⟨c, hc, hint_η⟩ := exists_integrable_mul_of_memOrlicz hΨ hη
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [satisfiesAndoCondition_def] at hando
    obtain ⟨Λ, hΛ, hΛ_bound⟩ := hando.2 (c * (ε / 8)) (by positivity)
    let lam : ℝ := max Λ (2 * R₀)
    have hlam_pos : 0 < lam := by positivity
    have h2R₀_le : 2 * R₀ ≤ lam := le_max_right _ _
    have hlam_ge_Λ : Λ ≤ lam := le_max_left _ _
    let trunc : ℕ → Ω → ℝ := fun N ω ↦ max (-(N : ℝ)) (min (N : ℝ) (η ω))
    have htrunc_memLp : ∀ N : ℕ, MemLp (trunc N) ⊤ P := by
      intro N
      have hm : AEStronglyMeasurable (trunc N) P :=
        aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hη.aestronglyMeasurable)
      refine memLp_top_of_bound hm (N : ℝ) (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hdiff_bound : ∀ N : ℕ, ∀ ω : Ω, |η ω - trunc N ω| ≤ |η ω| := by
      intro N ω
      dsimp only [trunc]
      rcases lt_or_ge (η ω) (-(N : ℝ)) with hlt | hge
      · have hmin : min (N : ℝ) (η ω) = η ω :=
          min_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) N])
        rw [hmin, max_eq_left hlt.le, abs_of_neg (by linarith),
          abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) N])]
        linarith [Nat.cast_nonneg (α := ℝ) N]
      · rcases le_or_gt (η ω) (N : ℝ) with hle | hgt
        · rw [min_eq_right hle, max_eq_right hge, sub_self, abs_zero]
          exact abs_nonneg _
        · have hmin : min (N : ℝ) (η ω) = (N : ℝ) := min_eq_left hgt.le
          have hmax : max (-(N : ℝ)) (N : ℝ) = (N : ℝ) :=
            max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) N])
          rw [hmin, hmax, abs_of_pos (by linarith),
            abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) N])]
          linarith [Nat.cast_nonneg (α := ℝ) N]
    have htail_tend :
        Tendsto (fun N : ℕ ↦ ∫ ω, Ψ (c * |η ω - trunc N ω|) ∂P) atTop (𝓝 0) := by
      have h0 : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := integral_zero Ω ℝ
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ Ψ (c * η ω))
        (fun N ↦ (hΨ.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          ((hη.aestronglyMeasurable.sub (htrunc_memLp N).aestronglyMeasurable).norm))
        hint_η
        (fun N ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ ?_)
      · rw [Real.norm_of_nonneg (hΨ.nonneg _), ← hΨ.abs (c * η ω), abs_mul, abs_of_pos hc]
        exact hΨ.strictMonoOn_Ici.monotoneOn
          (mul_nonneg hc.le (abs_nonneg _)) (mul_nonneg hc.le (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hdiff_bound N ω) hc.le)
      · obtain ⟨N₀, hN₀⟩ := exists_nat_ge |η ω|
        have hev : ∀ᶠ N : ℕ in atTop, Ψ (c * |η ω - trunc N ω|) = 0 := by
          filter_upwards [eventually_ge_atTop N₀] with N hN
          have habs : |η ω| ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr hN)
          obtain ⟨hlo, hhi⟩ := abs_le.mp habs
          have htr : trunc N ω = η ω := by
            dsimp only [trunc]
            rw [min_eq_right hhi, max_eq_right hlo]
          simp [htr, hΨ.map_zero]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    rw [Metric.tendsto_atTop] at htail_tend
    obtain ⟨N, hN⟩ := htail_tend ((c / lam) * (ε / 8)) (by positivity)
    have htail_N := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun _ ↦ hΨ.nonneg _)] at htail_N
    have hunif_tail : ∀ g ∈ (choquetScenarioSet P hf).densities,
        |∫ ω, g ω * (η ω - trunc N ω) ∂P| ≤ ε / 4 := by
      intro g hg
      have hg_orlicz := hS_mem g hg
      have hdiff_orlicz : MemOrlicz (toYoungFunction Ψ) (fun ω ↦ η ω - trunc N ω) P :=
        hη.sub hΨ.isYoungFunction ((memSmallOrlicz_of_memLp_top hΨ (htrunc_memLp N)).memOrlicz hΨ)
      have hprod_int : Integrable (fun ω ↦ g ω * (η ω - trunc N ω)) P :=
        (integrable_mul_of_memOrlicz_nComplement hΦ hg_orlicz hdiff_orlicz).1
      have hg_norm_le : luxemburgNorm Φ g P ≤ R₀ :=
        (hR (mem_range_self (⟨g, hg⟩ : (choquetScenarioSet P hf).densities))).trans
          (le_max_left R 1)
      have hphi_int : Integrable (fun ω ↦ Φ (g ω / lam)) P :=
        (integrable_and_le_of_luxemburgNorm_le hΦ hg_orlicz hR₀ hg_norm_le h2R₀_le).1
      have hpsi_int : Integrable (fun ω ↦ Ψ (c * |η ω - trunc N ω|)) P := by
        refine hint_η.mono'
          ((hΨ.continuous.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
            ((hη.aestronglyMeasurable.sub (htrunc_memLp N).aestronglyMeasurable).norm))
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (hΨ.nonneg _), ← hΨ.abs (c * η ω), abs_mul, abs_of_pos hc]
        exact hΨ.strictMonoOn_Ici.monotoneOn
          (mul_nonneg hc.le (abs_nonneg _)) (mul_nonneg hc.le (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hdiff_bound N ω) hc.le)
      have hpt_y : ∀ ω : Ω, |g ω * (η ω - trunc N ω)| ≤
          (lam / c) * Φ (g ω / lam) + (lam / c) * Ψ (c * |η ω - trunc N ω|) := by
        intro ω
        have h2 : |g ω * (η ω - trunc N ω)| =
            (lam / c) * |(g ω / lam) * (c * |η ω - trunc N ω|)| := by
          rw [abs_mul, abs_mul, abs_div, abs_of_pos hlam_pos, abs_mul, abs_of_pos hc, abs_abs]
          field_simp [hlam_pos.ne', hc.ne']
        have h3 : |(g ω / lam) * (c * |η ω - trunc N ω|)| ≤
            Φ (g ω / lam) + Ψ (c * |η ω - trunc N ω|) :=
          abs_mul_le_add_nComplement hΦ (g ω / lam) (c * |η ω - trunc N ω|)
        rw [h2]
        calc (lam / c) * |(g ω / lam) * (c * |η ω - trunc N ω|)|
            ≤ (lam / c) * (Φ (g ω / lam) + Ψ (c * |η ω - trunc N ω|)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ = (lam / c) * Φ (g ω / lam) + (lam / c) * Ψ (c * |η ω - trunc N ω|) := by ring
      have hphi_bound : lam * ∫ ω, Φ (g ω / lam) ∂P ≤ c * (ε / 8) :=
        (hΛ_bound lam hlam_ge_Λ g hg).2
      calc |∫ ω, g ω * (η ω - trunc N ω) ∂P|
          ≤ ∫ ω, ‖g ω * (η ω - trunc N ω)‖ ∂P :=
            by simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ g ω * (η ω - trunc N ω))
        _ ≤ ∫ ω, ((lam / c) * Φ (g ω / lam) + (lam / c) * Ψ (c * |η ω - trunc N ω|)) ∂P := by
            refine integral_mono hprod_int.norm
              ((hphi_int.const_mul _).add (hpsi_int.const_mul _)) fun ω ↦ ?_
            simpa only [Real.norm_eq_abs] using hpt_y ω
        _ = (1 / c) * (lam * ∫ ω, Φ (g ω / lam) ∂P) +
              (lam / c) * ∫ ω, Ψ (c * |η ω - trunc N ω|) ∂P := by
            rw [integral_add (hphi_int.const_mul _) (hpsi_int.const_mul _),
              MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
            ring
        _ ≤ (1 / c) * (c * (ε / 8)) + (lam / c) * ((c / lam) * (ε / 8)) :=
            add_le_add (mul_le_mul_of_nonneg_left hphi_bound (by positivity))
              (mul_le_mul_of_nonneg_left htail_N.le (by positivity))
        _ = ε / 4 := by
            field_simp [hc.ne', hlam_pos.ne']
            ring
    have htr_tend := hL1 (trunc N) (htrunc_memLp N)
    rw [Metric.tendsto_nhds] at htr_tend
    filter_upwards [htr_tend (ε / 2) (half_pos hε)] with i hi
    have hsplit_i : ∫ ω, h i ω * η ω ∂P =
        (∫ ω, h i ω * trunc N ω ∂P) + ∫ ω, h i ω * (η ω - trunc N ω) ∂P := by
      have hi_orlicz := hS_mem (h i) (hh i)
      have htr_orlicz : MemOrlicz (toYoungFunction Ψ) (trunc N) P :=
        (memSmallOrlicz_of_memLp_top hΨ (htrunc_memLp N)).memOrlicz hΨ
      have hdiff_orlicz : MemOrlicz (toYoungFunction Ψ) (fun ω ↦ η ω - trunc N ω) P :=
        hη.sub hΨ.isYoungFunction htr_orlicz
      have hi1 := (integrable_mul_of_memOrlicz_nComplement hΦ hi_orlicz htr_orlicz).1
      have hi2 := (integrable_mul_of_memOrlicz_nComplement hΦ hi_orlicz hdiff_orlicz).1
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; ring
    have hsplit_0 : ∫ ω, h₀ ω * η ω ∂P =
        (∫ ω, h₀ ω * trunc N ω ∂P) + ∫ ω, h₀ ω * (η ω - trunc N ω) ∂P := by
      have h0_orlicz := hS_mem h₀ hh₀
      have htr_orlicz : MemOrlicz (toYoungFunction Ψ) (trunc N) P :=
        (memSmallOrlicz_of_memLp_top hΨ (htrunc_memLp N)).memOrlicz hΨ
      have hdiff_orlicz : MemOrlicz (toYoungFunction Ψ) (fun ω ↦ η ω - trunc N ω) P :=
        hη.sub hΨ.isYoungFunction htr_orlicz
      have h01 := (integrable_mul_of_memOrlicz_nComplement hΦ h0_orlicz htr_orlicz).1
      have h02 := (integrable_mul_of_memOrlicz_nComplement hΦ h0_orlicz hdiff_orlicz).1
      rw [← integral_add h01 h02]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; ring
    rw [Real.dist_eq] at hi ⊢
    rw [hsplit_i, hsplit_0]
    have htri : |((∫ ω, h i ω * trunc N ω ∂P) + ∫ ω, h i ω * (η ω - trunc N ω) ∂P) -
        ((∫ ω, h₀ ω * trunc N ω ∂P) + ∫ ω, h₀ ω * (η ω - trunc N ω) ∂P)| ≤
        |∫ ω, h i ω * trunc N ω ∂P - ∫ ω, h₀ ω * trunc N ω ∂P| +
        (|∫ ω, h i ω * (η ω - trunc N ω) ∂P| + |∫ ω, h₀ ω * (η ω - trunc N ω) ∂P|) := by
      have heq : ((∫ ω, h i ω * trunc N ω ∂P) + ∫ ω, h i ω * (η ω - trunc N ω) ∂P) -
          ((∫ ω, h₀ ω * trunc N ω ∂P) + ∫ ω, h₀ ω * (η ω - trunc N ω) ∂P) =
          (∫ ω, h i ω * trunc N ω ∂P - ∫ ω, h₀ ω * trunc N ω ∂P) +
          ((∫ ω, h i ω * (η ω - trunc N ω) ∂P) - ∫ ω, h₀ ω * (η ω - trunc N ω) ∂P) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)
    have hb1 := hunif_tail (h i) (hh i)
    have hb2 := hunif_tail h₀ hh₀
    linarith

end ChoquetOrliczAndo

end Papers.arxiv_2109_10612
