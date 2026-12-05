module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.AndoCompactness

/-!
# Law of Large Numbers for Risk Measures on $L^\Psi$ under Ando's Criterion

This module formalizes Proposition 2 (`lines 283–294`) and Theorem 3 (`lines 303–309`) of
Freddy Delbaen's *Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

* **Proposition 2 (`ScenarioSet.tendsto_sup_integral_abs_sub_of_ando`,
  `ScenarioSet.tendsto_lawRisk_of_ando`)**: If $\mathcal{S} \subset L^\Phi$ satisfies Ando's
  criterion, $\mu_n \to \mu$ weak* on $\mathbb{R}$, and
  $\int_{\mathbb{R}} \Psi(kx)\,\mu_n(dx) \to \int_{\mathbb{R}} \Psi(kx)\,\mu(dx) < \infty$ for
  some $k > 0$, then $\sup_{h \in \mathcal{S}} \mathbb{E}[|h| \, |q_n \circ U - q \circ U|] \to 0$
  and $\rho(\mu_n) \to \rho(\mu)$.
* **Theorem 3 (`ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_orlicz`)**: If
  $\mathcal{S} \subset L^\Phi$ is law invariant and satisfies Ando's criterion, and
  $\xi \in L^\Psi$, then for an i.i.d. sequence $(\xi_n)_{n \ge 1}$ with law $\mu$, the empirical
  risk $\rho(\mu_N)$ converges almost surely to $\rho(\mu)$.

## Main declarations

* `Papers.«arxiv-2109.10612».ScenarioSet.tendsto_sup_integral_abs_sub_of_ando`
* `Papers.«arxiv-2109.10612».ScenarioSet.tendsto_lawRisk_of_ando`
* `Papers.«arxiv-2109.10612».ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_orlicz`

## Source correspondence

* `main.tex`, Section 3 (`lines 282–309`): Proposition 2 and
  Theorem 3.

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section Proposition2AndTheorem3

/-- **Delbaen Section 3, Proposition 2 (`lines 283–294`, uniform $L^1(\mathcal{S})$ bound)**:
If $\mathcal{S} \subset L^\Phi$ satisfies Ando's condition, $\mu_n \to \mu$ weak* on $\mathbb{R}$,
and $\int_{\mathbb{R}} \Psi(kx)\,\mu_n(dx) \to \int_{\mathbb{R}} \Psi(kx)\,\mu(dx) < \infty$ for
some $k > 0$, then for any uniform $U : \Omega \to (0, 1)$ under $\mathbb{P}$,
$\sup_{h \in \mathcal{S}} \mathbb{E}[|h| \, |q_n \circ U - q \circ U|] \to 0$. -/
theorem ScenarioSet.tendsto_sup_integral_abs_sub_of_ando {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (S : ScenarioSet Ω P)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hS : S.InOrlicz Φ)
    (hando : SatisfiesAndoCondition P Φ S.densities)
    {U : Ω → ℝ} (hU : Measurable U) (hU_map : P.map U = unitProbMeasure)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (htend : Tendsto μs atTop (𝓝 μ)) {k : ℝ} (hk : 0 < k)
    (hint_μ : Integrable (fun x ↦ nComplement Φ (k * x)) (μ : Measure ℝ))
    (hint_μs : ∀ᶠ n in atTop, Integrable (fun x ↦ nComplement Φ (k * x)) (μs n : Measure ℝ))
    (htend_int : Tendsto (fun n ↦ ∫ x, nComplement Φ (k * x) ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, nComplement Φ (k * x) ∂(μ : Measure ℝ)))) :
    Tendsto (fun n ↦ sSup ((fun h ↦ ∫ ω, |h ω| *
      |(μs n : Measure ℝ).quantile (U ω) - (μ : Measure ℝ).quantile (U ω)| ∂P) '' S.densities))
      atTop (𝓝 0) := by
  let Ψ := nComplement Φ
  have hΨ : IsNFunction Ψ := hΦ.nComplement
  let q : ℝ → ℝ := (μ : Measure ℝ).quantile
  let qn : ℕ → ℝ → ℝ := fun n ↦ (μs n : Measure ℝ).quantile
  have hq_meas : Measurable q := Measure.measurable_quantile _
  have hqn_meas : ∀ n, Measurable (qn n) := fun n ↦ Measure.measurable_quantile _
  have hmp_q : MeasurePreserving q unitProbMeasure (μ : Measure ℝ) := by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hmp_qn : ∀ n, MeasurePreserving (qn n) unitProbMeasure (μs n : Measure ℝ) := fun n ↦ by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hae_q := tendsto_quantile_ae_of_tendsto htend
  let c : ℝ := k / 2
  have hc : 0 < c := half_pos hk
  have hk_eq : ∀ x : ℝ, Ψ (k * x) = Ψ (2 * c * x) := fun x ↦ by
    dsimp only [c]; ring_nf
  have hpsi_mod_zero :
      Tendsto (fun n ↦ ∫ u, Ψ (c * |qn n u - q u|) ∂unitProbMeasure) atTop (𝓝 0) := by
    let f : ℕ → ℝ → ℝ := fun n u ↦ Ψ (2 * c * qn n u)
    let g : ℝ → ℝ := fun u ↦ Ψ (2 * c * q u)
    have hc2 : Continuous (fun x : ℝ ↦ Ψ (2 * c * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    have hg_int : Integrable g unitProbMeasure := by
      refine ((hmp_q.integrable_comp hc2.aestronglyMeasurable).mpr ?_)
      change Integrable (fun x ↦ Ψ (k * x)) (μ : Measure ℝ) at hint_μ
      simpa only [hk_eq] using hint_μ
    have hf_ev_int : ∀ᶠ n in atTop, Integrable (f n) unitProbMeasure := by
      filter_upwards [hint_μs] with n hn
      refine ((hmp_qn n).integrable_comp hc2.aestronglyMeasurable).mpr ?_
      change Integrable (fun x ↦ Ψ (k * x)) (μs n : Measure ℝ) at hn
      simpa only [hk_eq] using hn
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hf_ev_int
    have hf_shift_int : ∀ m, Integrable (f (m + N₀)) unitProbMeasure := fun m ↦
      hN₀ (m + N₀) (Nat.le_add_left N₀ m)
    have hf_shift_tend : Tendsto (fun m ↦ ∫ u, f (m + N₀) u ∂unitProbMeasure) atTop
        (𝓝 (∫ u, g u ∂unitProbMeasure)) := by
      have h0 := htend_int.comp (tendsto_add_atTop_nat N₀)
      change Tendsto (fun m ↦ ∫ x, Ψ (k * x) ∂(μs (m + N₀) : Measure ℝ)) atTop
        (𝓝 (∫ x, Ψ (k * x) ∂(μ : Measure ℝ))) at h0
      simp_rw [hk_eq] at h0
      rw [← hmp_q.map_eq, integral_map hq_meas.aemeasurable hc2.aestronglyMeasurable] at h0
      refine h0.congr' (Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_def]
      rw [← (hmp_qn (m + N₀)).map_eq,
        integral_map (hqn_meas (m + N₀)).aemeasurable hc2.aestronglyMeasurable]
    have hscheffe := tendsto_integral_abs_sub_zero_of_ae_tendsto_of_nonneg
      hf_shift_int hg_int
      (fun m ↦ Eventually.of_forall fun u ↦ hΨ.nonneg _)
      (by
        filter_upwards [hae_q] with u hu
        exact hΨ.continuous.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (hu.comp (tendsto_add_atTop_nat N₀))))
      hf_shift_tend
    let h : ℕ → ℝ → ℝ := fun m u ↦ Ψ (c * |qn (m + N₀) u - q u|)
    let G : ℕ → ℝ → ℝ := fun m u ↦ |f (m + N₀) u - g u| + 2 * g u
    let G₀ : ℝ → ℝ := fun u ↦ 2 * g u
    have hh_meas : ∀ m, AEStronglyMeasurable (h m) unitProbMeasure := fun m ↦
      (hΨ.continuous.measurable.comp
        (measurable_const.mul ((hqn_meas (m + N₀)).sub hq_meas).norm)).aestronglyMeasurable
    have hG_int : ∀ m, Integrable (G m) unitProbMeasure := fun m ↦
      ((hf_shift_int m).sub hg_int).abs.add (hg_int.const_mul 2)
    have hG₀_int : Integrable G₀ unitProbMeasure := hg_int.const_mul 2
    have hG_tend : Tendsto (fun m ↦ ∫ u, G m u ∂unitProbMeasure) atTop
        (𝓝 (∫ u, G₀ u ∂unitProbMeasure)) := by
      have hsum : Tendsto
          (fun m ↦ (∫ u, |f (m + N₀) u - g u| ∂unitProbMeasure) +
            ∫ u, 2 * g u ∂unitProbMeasure) atTop
          (𝓝 (0 + ∫ u, 2 * g u ∂unitProbMeasure)) :=
        hscheffe.add tendsto_const_nhds
      rw [zero_add] at hsum
      refine hsum.congr fun m ↦ ?_
      exact (integral_add ((hf_shift_int m).sub hg_int).abs (hg_int.const_mul 2)).symm
    have h_le_G : ∀ m, ∀ᵐ u ∂unitProbMeasure, h m u ≤ G m u := by
      intro m
      refine Eventually.of_forall fun u ↦ ?_
      have h1 : Ψ (c * |qn (m + N₀) u - q u|) ≤
          Ψ (2 * c * qn (m + N₀) u) + Ψ (2 * c * q u) := by
        have htri : c * |qn (m + N₀) u - q u| ≤ 2 * c * max |qn (m + N₀) u| |q u| := by
          have hab : |qn (m + N₀) u - q u| ≤ 2 * max |qn (m + N₀) u| |q u| := by
            have ht := abs_sub (qn (m + N₀) u) (q u)
            linarith [le_max_left |qn (m + N₀) u| |q u|, le_max_right |qn (m + N₀) u| |q u|]
          calc c * |qn (m + N₀) u - q u|
              ≤ c * (2 * max |qn (m + N₀) u| |q u|) := mul_le_mul_of_nonneg_left hab hc.le
            _ = 2 * c * max |qn (m + N₀) u| |q u| := by ring
        have hm := hΨ.strictMonoOn_Ici.monotoneOn (mul_nonneg hc.le (abs_nonneg _))
          (mul_nonneg (by positivity) (le_max_of_le_left (abs_nonneg _))) htri
        rcases lt_or_ge |qn (m + N₀) u| |q u| with hlt | hge
        · rw [max_eq_right hlt.le] at hm
          have habs_q : Ψ (2 * c * |q u|) = Ψ (2 * c * q u) := by
            rw [← hΨ.abs (2 * c * q u), abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
          rw [habs_q] at hm
          linarith [hΨ.nonneg (2 * c * qn (m + N₀) u)]
        · rw [max_eq_left hge] at hm
          have habs_qn : Ψ (2 * c * |qn (m + N₀) u|) = Ψ (2 * c * qn (m + N₀) u) := by
            rw [← hΨ.abs (2 * c * qn (m + N₀) u), abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
          rw [habs_qn] at hm
          linarith [hΨ.nonneg (2 * c * q u)]
      have h2 : f (m + N₀) u + g u ≤ |f (m + N₀) u - g u| + 2 * g u := by
        rcases lt_or_ge (f (m + N₀) u) (g u) with hlt | hle
        · rw [abs_of_neg (sub_neg.mpr hlt)]; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith
      exact h1.trans h2
    have hG_ae : ∀ᵐ u ∂unitProbMeasure, Tendsto (fun m ↦ G m u) atTop (𝓝 (G₀ u)) := by
      filter_upwards [hae_q] with u hu
      have hfu : Tendsto (fun m ↦ f (m + N₀) u) atTop (𝓝 (g u)) :=
        hΨ.continuous.continuousAt.tendsto.comp
          (tendsto_const_nhds.mul (hu.comp (tendsto_add_atTop_nat N₀)))
      have habs_tend : Tendsto (fun m ↦ |f (m + N₀) u - g u|) atTop (𝓝 0) := by
        simpa using (hfu.sub_const (g u)).abs
      simpa [G, G₀] using habs_tend.add tendsto_const_nhds
    have hh_ae : ∀ᵐ u ∂unitProbMeasure, Tendsto (fun m ↦ h m u) atTop (𝓝 0) := by
      filter_upwards [hae_q] with u hu
      have hsub : Tendsto (fun m ↦ c * |qn (m + N₀) u - q u|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ qn (m + N₀) u - q u) atTop (𝓝 0) := by
          have h0 := (hu.comp (tendsto_add_atTop_nat N₀)).sub_const ((μ : Measure ℝ).quantile u)
          rw [sub_self] at h0
          exact h0
        simpa using h1.abs.const_mul c
      rw [← hΨ.map_zero]
      exact hΨ.continuous.continuousAt.tendsto.comp hsub
    have hshift_zero := tendsto_integral_zero_of_ae_tendsto_of_le_tendsto hh_meas hG_int hG₀_int
      (fun m ↦ Eventually.of_forall fun u ↦ hΨ.nonneg _) h_le_G hh_ae hG_ae hG_tend
    have hiff := tendsto_add_atTop_iff_nat
      (f := fun n ↦ ∫ u, Ψ (c * |qn n u - q u|) ∂unitProbMeasure) (l := 𝓝 0) N₀
    exact hiff.mp hshift_zero
  have hS_mem := S.inOrlicz_iff.mp hS
  obtain ⟨R, hR⟩ := S.bddAbove_luxemburgNorm_of_inOrlicz hΦ hS
  let R₀ : ℝ := max R 1
  have hR₀ : 0 < R₀ := by positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [satisfiesAndoCondition_def] at hando
  obtain ⟨Λ, hΛ, hΛ_bound⟩ := hando.2 (c * (ε / 4)) (by positivity)
  let lam : ℝ := max Λ (2 * R₀)
  have hlam_pos : 0 < lam := by positivity
  have h2R₀_le : 2 * R₀ ≤ lam := le_max_right _ _
  have hscale_pos : 0 < lam / c := div_pos hlam_pos hc
  have hdiff_int_ev : ∀ᶠ n in atTop,
      Integrable (fun ω ↦ Ψ (c * |qn n (U ω) - q (U ω)|)) P := by
    have hc_cont : Continuous (fun x : ℝ ↦ Ψ (2 * c * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    have hq_int : Integrable (fun u ↦ Ψ (2 * c * q u)) unitProbMeasure := by
      refine (hmp_q.integrable_comp hc_cont.aestronglyMeasurable).mpr ?_
      change Integrable (fun x ↦ Ψ (k * x)) (μ : Measure ℝ) at hint_μ
      simpa only [hk_eq] using hint_μ
    filter_upwards [hint_μs] with n hn
    have hqn_int : Integrable (fun u ↦ Ψ (2 * c * qn n u)) unitProbMeasure := by
      refine ((hmp_qn n).integrable_comp hc_cont.aestronglyMeasurable).mpr ?_
      change Integrable (fun x ↦ Ψ (k * x)) (μs n : Measure ℝ) at hn
      simpa only [hk_eq] using hn
    have hunit_int : Integrable (fun u ↦ Ψ (c * |qn n u - q u|)) unitProbMeasure := by
      have hm : AEStronglyMeasurable (fun u ↦ Ψ (c * |qn n u - q u|)) unitProbMeasure :=
        (hΨ.continuous.measurable.comp
          (measurable_const.mul ((hqn_meas n).sub hq_meas).norm)).aestronglyMeasurable
      refine (hqn_int.add hq_int).mono' hm (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (hΨ.nonneg _)]
      have htri : c * |qn n u - q u| ≤ 2 * c * max |qn n u| |q u| := by
        have hab := abs_sub (qn n u) (q u)
        have hmx : |qn n u| + |q u| ≤ 2 * max |qn n u| |q u| := by
          linarith [le_max_left |qn n u| |q u|, le_max_right |qn n u| |q u|]
        calc c * |qn n u - q u| ≤ c * (2 * max |qn n u| |q u|) :=
              mul_le_mul_of_nonneg_left (hab.trans hmx) hc.le
          _ = 2 * c * max |qn n u| |q u| := by ring
      have hm2 := hΨ.strictMonoOn_Ici.monotoneOn (mul_nonneg hc.le (abs_nonneg _))
        (mul_nonneg (by positivity) (le_max_of_le_left (abs_nonneg _))) htri
      dsimp only [Pi.add_apply]
      rcases lt_or_ge |qn n u| |q u| with hlt | hge
      · rw [max_eq_right hlt.le] at hm2
        have habs_q : Ψ (2 * c * |q u|) = Ψ (2 * c * q u) := by
          rw [← hΨ.abs (2 * c * q u), abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
        rw [habs_q] at hm2
        linarith [hΨ.nonneg (2 * c * qn n u)]
      · rw [max_eq_left hge] at hm2
        have habs_qn : Ψ (2 * c * |qn n u|) = Ψ (2 * c * qn n u) := by
          rw [← hΨ.abs (2 * c * qn n u), abs_mul, abs_of_pos (by positivity : 0 < 2 * c)]
        rw [habs_qn] at hm2
        linarith [hΨ.nonneg (2 * c * q u)]
    have hmp_U : MeasurePreserving U P unitProbMeasure := ⟨hU, hU_map⟩
    exact (hmp_U.integrable_comp
      (hΨ.continuous.measurable.comp
        (measurable_const.mul ((hqn_meas n).sub hq_meas).norm)).aestronglyMeasurable).mpr hunit_int
  have hev := ((hpsi_mod_zero.const_mul (lam / c)).eventually
    (gt_mem_nhds (by simp only [mul_zero]; positivity : lam / c * 0 < ε / 4))).and hdiff_int_ev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hmod_lt, hint_diff⟩ := hN n hn
  have hint_diff_eq : ∫ ω, Ψ (c * |qn n (U ω) - q (U ω)|) ∂P =
      ∫ u, Ψ (c * |qn n u - q u|) ∂unitProbMeasure := by
    rw [← hU_map]
    exact (integral_map hU.aemeasurable
      (hΨ.continuous.measurable.comp
        (measurable_const.mul ((hqn_meas n).sub hq_meas).norm)).aestronglyMeasurable).symm
  have hmem_diff : MemOrlicz (toYoungFunction Ψ) (fun ω ↦ |qn n (U ω) - q (U ω)|) P := by
    refine memOrlicz_of_integrable_mul hΨ
      (((hqn_meas n).sub hq_meas).norm.comp hU).aestronglyMeasurable hc ?_
    simpa only [abs_abs] using hint_diff
  have hunif_bound : ∀ h ∈ S.densities,
      ∫ ω, |h ω| * |qn n (U ω) - q (U ω)| ∂P ≤ ε / 2 := by
    intro h hh
    have hnorm_h : luxemburgNorm Φ h P ≤ R₀ :=
      (hR (mem_range_self (⟨h, hh⟩ : S.densities))).trans (le_max_left R 1)
    have hint_h := (integrable_and_le_of_luxemburgNorm_le hΦ (hS_mem h hh) hR₀ hnorm_h h2R₀_le).1
    have hmod_h : (lam / c) * ∫ ω, Φ (h ω / lam) ∂P ≤ ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm (ε / 4) c]
      exact (hΛ_bound lam (le_max_left _ _) h hh).2
    have hint_prod : Integrable (fun ω ↦ |h ω| * |qn n (U ω) - q (U ω)|) P := by
      have habs_h : MemOrlicz (toYoungFunction Φ) (fun ω ↦ |h ω|) P := by
        rw [memOrlicz_iff]
        refine ⟨(hS_mem h hh).aestronglyMeasurable.norm, ?_⟩
        have heq : (fun ω ↦ ‖|h ω|‖₊) = fun ω ↦ ‖h ω‖₊ := by ext ω; simp
        simpa [eLuxemburgNorm_def, heq] using (hS_mem h hh).eLuxemburgNorm_lt_top
      exact (integrable_mul_of_memOrlicz_nComplement hΦ habs_h hmem_diff).1
    have hpt : ∀ ω, |h ω| * |qn n (U ω) - q (U ω)| ≤
        (lam / c) * Φ (h ω / lam) + (lam / c) * Ψ (c * |qn n (U ω) - q (U ω)|) := by
      intro ω
      have hy := abs_mul_le_add_nComplement hΦ (|h ω| / lam) (c * |qn n (U ω) - q (U ω)|)
      have hmul : |h ω| * |qn n (U ω) - q (U ω)| =
          (lam / c) * |(|h ω| / lam) * (c * |qn n (U ω) - q (U ω)|)| := by
        rw [abs_mul, abs_div, abs_of_pos hlam_pos, abs_mul, abs_of_pos hc, abs_abs, abs_abs]
        field_simp [hlam_pos.ne', hc.ne']
      rw [hmul, ← hΦ.abs (h ω / lam), abs_div, abs_of_pos hlam_pos]
      calc (lam / c) * |(|h ω| / lam) * (c * |qn n (U ω) - q (U ω)|)|
          ≤ (lam / c) * (Φ (|h ω| / lam) + Ψ (c * |qn n (U ω) - q (U ω)|)) :=
            mul_le_mul_of_nonneg_left hy hscale_pos.le
        _ = (lam / c) * Φ (|h ω| / lam) + (lam / c) * Ψ (c * |qn n (U ω) - q (U ω)|) := by ring
    calc ∫ ω, |h ω| * |qn n (U ω) - q (U ω)| ∂P
        ≤ ∫ ω, ((lam / c) * Φ (h ω / lam) +
            (lam / c) * Ψ (c * |qn n (U ω) - q (U ω)|)) ∂P :=
          integral_mono hint_prod ((hint_h.const_mul _).add (hint_diff.const_mul _)) hpt
      _ = (lam / c) * ∫ ω, Φ (h ω / lam) ∂P +
            (lam / c) * ∫ ω, Ψ (c * |qn n (U ω) - q (U ω)|) ∂P := by
          rw [integral_add (hint_h.const_mul _) (hint_diff.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ ε / 4 + ε / 4 := by linarith [hint_diff_eq ▸ hmod_lt]
      _ = ε / 2 := by linarith
  have hbdd : BddAbove ((fun h ↦ ∫ ω, |h ω| * |qn n (U ω) - q (U ω)| ∂P) '' S.densities) := by
    refine ⟨ε / 2, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact hunif_bound h hh
  have hsup_nonneg :
      0 ≤ sSup ((fun h ↦ ∫ ω, |h ω| * |qn n (U ω) - q (U ω)| ∂P) '' S.densities) := by
    obtain ⟨h₀, hh₀⟩ := S.nonempty
    exact le_trans (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (le_csSup hbdd ⟨h₀, hh₀, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  have hsup_le : sSup ((fun h ↦ ∫ ω, |h ω| * |qn n (U ω) - q (U ω)| ∂P) '' S.densities) ≤ ε / 2 :=
    csSup_le (S.nonempty.image _) (by rintro _ ⟨h, hh, rfl⟩; exact hunif_bound h hh)
  exact hsup_le.trans_lt (half_lt_self hε)

/-- **Delbaen Section 3, Proposition 2 (`lines 283–294`)**: Under Ando's criterion on
$\mathcal{S} \subset L^\Phi$, weak* convergence $\mu_n \to \mu$ together with
$\int_{\mathbb{R}} \Psi(kx)\,\mu_n(dx) \to \int_{\mathbb{R}} \Psi(kx)\,\mu(dx) < \infty$ for a
single $k > 0$ implies $\rho(\mu_n) \to \rho(\mu)$. -/
theorem ScenarioSet.tendsto_lawRisk_of_ando {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] (S : ScenarioSet Ω P)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hS : S.InOrlicz Φ) (hlaw : S.IsLawInvariant)
    (hando : SatisfiesAndoCondition P Φ S.densities)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (htend : Tendsto μs atTop (𝓝 μ)) {k : ℝ} (hk : 0 < k)
    (hint_μ : Integrable (fun x ↦ nComplement Φ (k * x)) (μ : Measure ℝ))
    (hint_μs : ∀ᶠ n in atTop, Integrable (fun x ↦ nComplement Φ (k * x)) (μs n : Measure ℝ))
    (htend_int : Tendsto (fun n ↦ ∫ x, nComplement Φ (k * x) ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, nComplement Φ (k * x) ∂(μ : Measure ℝ)))) :
    Tendsto (fun n ↦ S.lawRisk (μs n)) atTop (𝓝 (S.lawRisk μ)) := by
  obtain ⟨U, hU, _, hU_map⟩ := IsAtomless.exists_uniform_Ioo P
  rw [← unitProbMeasure_def] at hU_map
  have hsup_zero := S.tendsto_sup_integral_abs_sub_of_ando hΦ hS hando hU hU_map htend hk
    hint_μ hint_μs htend_int
  let Ψ := nComplement Φ
  have hΨ : IsNFunction Ψ := hΦ.nComplement
  let q : ℝ → ℝ := (μ : Measure ℝ).quantile
  let qn : ℕ → ℝ → ℝ := fun n ↦ (μs n : Measure ℝ).quantile
  have hq_meas : Measurable q := Measure.measurable_quantile _
  have hqn_meas : ∀ n, Measurable (qn n) := fun n ↦ Measure.measurable_quantile _
  have hmp_q : MeasurePreserving q unitProbMeasure (μ : Measure ℝ) := by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hmp_qn : ∀ n, MeasurePreserving (qn n) unitProbMeasure (μs n : Measure ℝ) := fun n ↦ by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hmem_q : MemOrlicz (toYoungFunction Ψ) (q ∘ U) P := by
    rw [memOrlicz_comp_map_iff hU hU_map hΨ hq_meas]
    have hc_cont : Continuous (fun x : ℝ ↦ Ψ (k * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    have hq_int : Integrable (fun u ↦ Ψ (k * q u)) unitProbMeasure :=
      (hmp_q.integrable_comp hc_cont.aestronglyMeasurable).mpr hint_μ
    exact memOrlicz_of_integrable_mul hΨ hq_meas.aestronglyMeasurable hk hq_int
  have hmem_qn_ev : ∀ᶠ n in atTop, MemOrlicz (toYoungFunction Ψ) (qn n ∘ U) P := by
    filter_upwards [hint_μs] with n hn
    rw [memOrlicz_comp_map_iff hU hU_map hΨ (hqn_meas n)]
    have hc_cont : Continuous (fun x : ℝ ↦ Ψ (k * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    have hqn_int : Integrable (fun u ↦ Ψ (k * qn n u)) unitProbMeasure :=
      ((hmp_qn n).integrable_comp hc_cont.aestronglyMeasurable).mpr hn
    exact memOrlicz_of_integrable_mul hΨ (hqn_meas n).aestronglyMeasurable hk hqn_int
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hmem_qn_ev
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.tendsto_atTop] at hsup_zero
  obtain ⟨N₁, hN₁⟩ := hsup_zero ε hε
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  have hmem_qn := hN₀ n ((le_max_left _ _).trans hn)
  have hsup_lt := hN₁ n ((le_max_right _ _).trans hn)
  let B : ℝ := sSup ((fun h ↦ ∫ ω, |h ω| * |qn n (U ω) - q (U ω)| ∂P) '' S.densities)
  have hS_mem := S.inOrlicz_iff.mp hS
  have hbdd_abs : BddAbove
      ((fun h ↦ ∫ ω, |h ω| * |qn n (U ω) - q (U ω)| ∂P) '' S.densities) := by
    obtain ⟨R, hR⟩ := S.bddAbove_luxemburgNorm_of_inOrlicz hΦ hS
    let R₀ : ℝ := max R 1
    refine ⟨2 * R₀ * luxemburgNorm Ψ (fun ω ↦ |qn n (U ω) - q (U ω)|) P, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have habs_h : MemOrlicz (toYoungFunction Φ) (fun ω ↦ |h ω|) P := by
      rw [memOrlicz_iff]
      refine ⟨(hS_mem h hh).aestronglyMeasurable.norm, ?_⟩
      have heq : (fun ω ↦ ‖|h ω|‖₊) = fun ω ↦ ‖h ω‖₊ := by ext ω; simp
      simpa [eLuxemburgNorm_def, heq] using (hS_mem h hh).eLuxemburgNorm_lt_top
    have habs_d : MemOrlicz (toYoungFunction Ψ) (fun ω ↦ |qn n (U ω) - q (U ω)|) P := by
      have hsub := hmem_qn.sub hΨ.isYoungFunction hmem_q
      rw [memOrlicz_iff]
      refine ⟨hsub.aestronglyMeasurable.norm, ?_⟩
      have heq : (fun ω ↦ ‖|qn n (U ω) - q (U ω)|‖₊) = fun ω ↦ ‖(qn n ∘ U - q ∘ U) ω‖₊ := by
        ext ω; simp [Function.comp_def]
      simpa [eLuxemburgNorm_def, heq] using hsub.eLuxemburgNorm_lt_top
    have hhol := (integrable_mul_of_memOrlicz_nComplement hΦ habs_h habs_d).2
    have hnn : 0 ≤ ∫ ω, |h ω| * |qn n (U ω) - q (U ω)| ∂P :=
      integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [abs_of_nonneg hnn] at hhol
    have hnorm_abs : luxemburgNorm Φ (fun ω ↦ |h ω|) P = luxemburgNorm Φ h P := by
      simp [luxemburgNorm_def, eLuxemburgNorm_def]
    rw [hnorm_abs] at hhol
    have hnorm_le : luxemburgNorm Φ h P ≤ R₀ :=
      (hR (mem_range_self (⟨h, hh⟩ : S.densities))).trans (le_max_left R 1)
    exact hhol.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm_le zero_le_two) (luxemburgNorm_nonneg _ _ _))
  have hB_nonneg : 0 ≤ B := by
    obtain ⟨h₀, hh₀⟩ := S.nonempty
    exact le_trans (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (le_csSup hbdd_abs ⟨h₀, hh₀, rfl⟩)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hB_nonneg] at hsup_lt
  have hdiff_le : ∀ η₁ η₂ : Ω → ℝ, MemOrlicz (toYoungFunction Ψ) η₁ P →
      MemOrlicz (toYoungFunction Ψ) η₂ P →
      (∀ h ∈ S.densities, ∫ ω, |h ω| * |η₁ ω - η₂ ω| ∂P ≤ B) →
      S.risk η₁ ≤ S.risk η₂ + B := by
    intro η₁ η₂ hη₁ hη₂ hB_all
    rw [S.risk_def]
    refine csSup_le (S.nonempty.image _) ?_
    rintro _ ⟨h, hh, rfl⟩
    have hi1 := (integrable_mul_of_memOrlicz_nComplement hΦ (hS_mem h hh) hη₁).1
    have hi2 := (integrable_mul_of_memOrlicz_nComplement hΦ (hS_mem h hh) hη₂).1
    have hbdd_r2 : BddAbove ((fun g ↦ ∫ ω, η₂ ω * g ω ∂P) '' S.densities) := by
      obtain ⟨R, hR⟩ := S.bddAbove_luxemburgNorm_of_inOrlicz hΦ hS
      refine ⟨2 * max R 1 * luxemburgNorm Ψ η₂ P, ?_⟩
      rintro _ ⟨g, hg, rfl⟩
      dsimp only
      have hhol := (integrable_mul_of_memOrlicz_nComplement hΦ (hS_mem g hg) hη₂).2
      have hcomm : ∫ ω, η₂ ω * g ω ∂P = ∫ ω, g ω * η₂ ω ∂P := by
        congr 1 with ω; ring
      rw [hcomm]
      have hnl : luxemburgNorm Φ g P ≤ max R 1 :=
        (hR (mem_range_self (⟨g, hg⟩ : S.densities))).trans (le_max_left R 1)
      exact (le_abs_self _).trans (hhol.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnl zero_le_two) (luxemburgNorm_nonneg _ _ _)))
    have hr2_le : ∫ ω, η₂ ω * h ω ∂P ≤ S.risk η₂ := by
      rw [S.risk_def]
      exact le_csSup hbdd_r2 ⟨h, hh, rfl⟩
    have hsplit : ∫ ω, η₁ ω * h ω ∂P =
        (∫ ω, η₂ ω * h ω ∂P) + ∫ ω, (η₁ ω - η₂ ω) * h ω ∂P := by
      rw [← integral_add]
      · congr 1 with ω; ring
      · have heq : (fun ω ↦ η₂ ω * h ω) = fun ω ↦ h ω * η₂ ω := by ext ω; ring
        rw [heq]; exact hi2
      · have heq : (fun ω ↦ (η₁ ω - η₂ ω) * h ω) = fun ω ↦ h ω * η₁ ω - h ω * η₂ ω := by
          ext ω; ring
        rw [heq]; exact hi1.sub hi2
    have hdiff_abs : ∫ ω, (η₁ ω - η₂ ω) * h ω ∂P ≤ ∫ ω, |h ω| * |η₁ ω - η₂ ω| ∂P := by
      calc ∫ ω, (η₁ ω - η₂ ω) * h ω ∂P
          ≤ |∫ ω, (η₁ ω - η₂ ω) * h ω ∂P| := le_abs_self _
        _ ≤ ∫ ω, ‖(η₁ ω - η₂ ω) * h ω‖ ∂P := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (μ := P) (fun ω ↦ (η₁ ω - η₂ ω) * h ω)
        _ = ∫ ω, |h ω| * |η₁ ω - η₂ ω| ∂P := by
            congr 1 with ω; rw [Real.norm_eq_abs, abs_mul, mul_comm]
    linarith [hB_all h hh]
  have hB_qn_q : ∀ h ∈ S.densities,
      ∫ ω, |h ω| * |(qn n ∘ U) ω - (q ∘ U) ω| ∂P ≤ B := fun h hh ↦
    le_csSup hbdd_abs ⟨h, hh, rfl⟩
  have hB_q_qn : ∀ h ∈ S.densities,
      ∫ ω, |h ω| * |(q ∘ U) ω - (qn n ∘ U) ω| ∂P ≤ B := by
    intro h hh
    have heq : (fun ω ↦ |h ω| * |(q ∘ U) ω - (qn n ∘ U) ω|) =
        fun ω ↦ |h ω| * |(qn n ∘ U) ω - (q ∘ U) ω| := by
      ext ω; rw [abs_sub_comm]
    rw [heq]; exact hB_qn_q h hh
  rw [Real.dist_eq, S.lawRisk_eq_risk_quantile_comp hlaw hU hU_map (μs n),
    S.lawRisk_eq_risk_quantile_comp hlaw hU hU_map μ, abs_lt]
  have h1 := hdiff_le (qn n ∘ U) (q ∘ U) hmem_qn hmem_q hB_qn_q
  have h2 := hdiff_le (q ∘ U) (qn n ∘ U) hmem_q hmem_qn hB_q_qn
  exact ⟨by linarith, by linarith⟩

/-- **Delbaen Section 3, Theorem 3 (`lines 303–309`)**: Suppose $\mathcal{S} \subset L^\Phi$ is
law invariant and satisfies Ando's criterion, and let $\xi \in L^\Psi$. If $(\xi_n)_{n \ge 1}$ is
an i.i.d. sequence with the same law $\mu$ as $\xi$, then for $\mathbb{P}$-almost every $\omega$,
the empirical risk $\rho(\mu_N(\omega))$ converges to $\rho(\mu)$. -/
theorem ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_orlicz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] (S : ScenarioSet Ω P)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hS : S.InOrlicz Φ) (hlaw : S.IsLawInvariant)
    (hando : SatisfiesAndoCondition P Φ S.densities)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ)
    (hξ_orlicz : MemOrlicz (toYoungFunction (nComplement Φ)) ξ P)
    {ξs : ℕ → Ω → ℝ} (hξs_meas : ∀ n, Measurable (ξs n))
    (hξs_map : ∀ n, P.map (ξs n) = P.map ξ)
    (hξs_indep : Pairwise fun i j ↦ IndepFun (ξs i) (ξs j) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ S.lawRisk (TauCeti.Probability.empiricalMeasure (fun i ↦ ξs i ω) N))
      atTop (𝓝 (S.lawRisk (mapProbMeasure P hξ_meas))) := by
  let Ψ := nComplement Φ
  have hΨ : IsNFunction Ψ := hΦ.nComplement
  obtain ⟨k, hk_pos, hpsi_ξ_int⟩ := exists_integrable_mul_of_memOrlicz hΨ hξ_orlicz
  have hweak_ae := ae_tendsto_empiricalMeasure_of_pairwise_indep hξ_meas hξs_meas hξs_map hξs_indep
  have hpsi_g_meas : Measurable (fun x : ℝ ↦ Ψ (k * x)) :=
    hΨ.continuous.measurable.comp (measurable_const.mul measurable_id)
  have hpsi_map_int : Integrable (fun x : ℝ ↦ nComplement Φ (k * x))
      (mapProbMeasure P hξ_meas : Measure ℝ) := by
    rw [coe_mapProbMeasure]
    exact (integrable_map_measure hpsi_g_meas.aestronglyMeasurable hξ_meas.aemeasurable).mpr
      hpsi_ξ_int
  have hpsi_slln := ae_tendsto_integral_empiricalMeasure hξ_meas hξs_meas hξs_map hξs_indep
    hpsi_g_meas hpsi_ξ_int
  filter_upwards [hweak_ae, hpsi_slln] with ω hweak hpsi_tend
  rw [← coe_mapProbMeasure P hξ_meas] at hpsi_tend
  exact S.tendsto_lawRisk_of_ando hΦ hS hlaw hando hweak hk_pos hpsi_map_int
    (Eventually.of_forall fun N ↦ integrable_empiricalMeasure hpsi_g_meas) hpsi_tend

end Proposition2AndTheorem3

end Papers.arxiv_2109_10612
