module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Freddy Delbaen, "Law of Large Numbers for
   Risk Measures", arXiv:2109.10612, https://arxiv.org/abs/2109.10612. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2109_10612.PortmanteauQuantile
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.StrongLaw

/-!
# Quantile Convergence and Strong Law of Large Numbers in $M^\Psi$ and $L^1$

This module formalizes Section 2 (`lines 255–273`) of Freddy Delbaen's
*Law of Large Numbers for Risk Measures* (`arXiv:2109.10612`):

* Scheffé's lemma and dominated convergence for weak*-convergent laws (`line 261`).
* **Proposition 1** (`lines 255–261`) and **Remark 1** (`line 262`): If $\mu_n \to \mu$ weak* and
  $\int_{\mathbb{R}} \Psi(kx)\,\mu_n(dx) \to \int_{\mathbb{R}} \Psi(kx)\,\mu(dx) < \infty$ for
  every $k > 0$, then $\|q_n - q\|_\Psi \to 0$ and hence $\rho(\mu_n) \to \rho(\mu)$.
* **Theorem 1** (`lines 267–270`): For an i.i.d. sequence $(\xi_n)_{n \ge 1}$ with law $\mu$ and
  $\xi \in M^\Psi$, the empirical risk $\rho(\mu_N)$ converges almost surely to $\rho(\mu)$.
* **Remark 2** (`lines 272–273`): The $L^1$ / tail-expectation strong law when
  $\mathcal{S} \subset L^\infty$ and $\xi \in L^1$.

## Main declarations

* `Papers.«arxiv-2109.10612».tendsto_integral_abs_sub_zero_of_ae_tendsto_of_nonneg`
* `Papers.«arxiv-2109.10612».tendsto_integral_zero_of_ae_tendsto_of_le_tendsto`
* `Papers.«arxiv-2109.10612».tendsto_integral_of_tendsto_of_dom`
* `Papers.«arxiv-2109.10612».tendsto_luxemburgNorm_quantile_of_tendsto`
* `Papers.«arxiv-2109.10612».ScenarioSet.tendsto_lawRisk_of_tendsto_integral_youngPsi`
* `Papers.«arxiv-2109.10612».ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_smallOrlicz`
* `Papers.«arxiv-2109.10612».ScenarioSet.ae_tendsto_lawRisk_empiricalMeasure_L1`

## Source correspondence

* `main.tex`, Section 2 (`lines 255–273`).

## Formalization notes

None.
-/

public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2109_10612

section ScheffeAndProposition1

/-- **Scheffé's lemma (`line 261`)**: If $f_n \ge 0$, $f_n \to g$ almost everywhere, and
$\int f_n\,d\mu \to \int g\,d\mu$ with $g \in L^1(\mu)$, then $\int |f_n - g|\,d\mu \to 0$. -/
theorem tendsto_integral_abs_sub_zero_of_ae_tendsto_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ}
    (hf_int : ∀ n, Integrable (f n) μ) (hg_int : Integrable g μ)
    (hf_nonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ f n x)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hint_tend : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun n ↦ ∫ x, |f n x - g x| ∂μ) atTop (𝓝 0) := by
  have hg_nonneg : ∀ᵐ x ∂μ, 0 ≤ g x := by
    have hall : ∀ᵐ x ∂μ, ∀ n, 0 ≤ f n x := ae_all_iff.mpr hf_nonneg
    filter_upwards [hall, hae] with x hx_nn hx_tend
    exact ge_of_tendsto' hx_tend hx_nn
  let posDiff : ℕ → α → ℝ := fun n x ↦ max (g x - f n x) 0
  have hpos_meas : ∀ n, AEStronglyMeasurable (posDiff n) μ := fun n ↦
    (hg_int.1.sub (hf_int n).1).sup aestronglyMeasurable_const
  have hpos_bound : ∀ n, ∀ᵐ x ∂μ, ‖posDiff n x‖ ≤ g x := by
    intro n
    filter_upwards [hf_nonneg n, hg_nonneg] with x hfx hgx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) hgx
  have hpos_ae : ∀ᵐ x ∂μ, Tendsto (fun n ↦ posDiff n x) atTop (𝓝 0) := by
    filter_upwards [hae] with x hx
    have hsub : Tendsto (fun n ↦ g x - f n x) atTop (𝓝 0) := by
      simpa using Tendsto.sub (tendsto_const_nhds (x := g x)) hx
    simpa [posDiff] using Tendsto.max hsub (tendsto_const_nhds (x := (0 : ℝ)))
  have hpos_tend : Tendsto (fun n ↦ ∫ x, posDiff n x ∂μ) atTop (𝓝 0) := by
    have h0 : ∫ x, (0 : ℝ) ∂μ = 0 := integral_zero α ℝ
    rw [← h0]
    exact tendsto_integral_of_dominated_convergence g hpos_meas hg_int hpos_bound hpos_ae
  have hpos_int : ∀ n, Integrable (posDiff n) μ := fun n ↦
    hg_int.mono' (hpos_meas n) (hpos_bound n)
  have hdiff_tend : Tendsto (fun n ↦ ∫ x, (f n x - g x) ∂μ) atTop (𝓝 0) := by
    have h := hint_tend.sub_const (∫ x, g x ∂μ)
    rw [sub_self] at h
    refine h.congr fun n ↦ ?_
    exact (integral_sub (hf_int n) hg_int).symm
  have hcomb : Tendsto
      (fun n ↦ (∫ x, (f n x - g x) ∂μ) + 2 * ∫ x, posDiff n x ∂μ) atTop (𝓝 0) := by
    simpa using hdiff_tend.add (hpos_tend.const_mul 2)
  refine hcomb.congr fun n ↦ ?_
  have hmul2 : 2 * ∫ x, posDiff n x ∂μ = ∫ x, 2 * posDiff n x ∂μ :=
    (integral_const_mul 2 _).symm
  have hadd : (∫ x, (f n x - g x) ∂μ) + ∫ x, 2 * posDiff n x ∂μ =
      ∫ x, ((f n x - g x) + 2 * posDiff n x) ∂μ :=
    (integral_add ((hf_int n).sub hg_int) ((hpos_int n).const_mul 2)).symm
  rw [hmul2, hadd]
  congr 1 with x
  dsimp only [posDiff]
  rcases lt_or_ge (f n x) (g x) with hlt | hle
  · rw [abs_of_neg (sub_neg.mpr hlt), max_eq_left (sub_nonneg.mpr (le_of_lt hlt))]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]
    ring

/-- Generalized dominated convergence to zero: if $0 \le h_m \le G_m$ a.e., $h_m \to 0$ a.e.,
$G_m \to G_0$ a.e., and $\int G_m\,d\mu \to \int G_0\,d\mu$, then $\int h_m\,d\mu \to 0$. -/
theorem tendsto_integral_zero_of_ae_tendsto_of_le_tendsto {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h G : ℕ → α → ℝ} {G₀ : α → ℝ}
    (hh_meas : ∀ m, AEStronglyMeasurable (h m) μ)
    (hG_int : ∀ m, Integrable (G m) μ) (hG₀_int : Integrable G₀ μ)
    (hh_nonneg : ∀ m, ∀ᵐ x ∂μ, 0 ≤ h m x)
    (hh_le_G : ∀ m, ∀ᵐ x ∂μ, h m x ≤ G m x)
    (hh_ae : ∀ᵐ x ∂μ, Tendsto (fun m ↦ h m x) atTop (𝓝 0))
    (hG_ae : ∀ᵐ x ∂μ, Tendsto (fun m ↦ G m x) atTop (𝓝 (G₀ x)))
    (hG_tend : Tendsto (fun m ↦ ∫ x, G m x ∂μ) atTop (𝓝 (∫ x, G₀ x ∂μ))) :
    Tendsto (fun m ↦ ∫ x, h m x ∂μ) atTop (𝓝 0) := by
  have hh_int : ∀ m, Integrable (h m) μ := fun m ↦
    (hG_int m).mono' (hh_meas m) (by
      filter_upwards [hh_nonneg m, hh_le_G m] with x h0 hle
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact hle)
  have hint_h_nn : ∀ m, 0 ≤ ∫ x, h m x ∂μ := fun m ↦ integral_nonneg_of_ae (hh_nonneg m)
  have hint_h_le_G : ∀ m, ∫ x, h m x ∂μ ≤ ∫ x, G m x ∂μ := fun m ↦
    integral_mono_ae (hh_int m) (hG_int m) (hh_le_G m)
  have hint_G₀_nn : 0 ≤ ∫ x, G₀ x ∂μ :=
    ge_of_tendsto' hG_tend fun m ↦ (hint_h_nn m).trans (hint_h_le_G m)
  by_cases hG₀_zero : ∫ x, G₀ x ∂μ = 0
  · rw [hG₀_zero] at hG_tend
    exact squeeze_zero hint_h_nn hint_h_le_G hG_tend
  · have hG₀_pos : 0 < ∫ x, G₀ x ∂μ := lt_of_le_of_ne hint_G₀_nn (Ne.symm hG₀_zero)
    let D : ℕ → α → ℝ := fun m x ↦ (hG_int m).1.mk (G m) x - (hh_int m).1.mk (h m) x
    have hD_meas : ∀ m, Measurable (D m) := fun m ↦
      (hG_int m).1.measurable_mk.sub (hh_int m).1.measurable_mk
    have hD_ae_eq : ∀ m, D m =ᵐ[μ] fun x ↦ G m x - h m x := fun m ↦
      (hG_int m).1.ae_eq_mk.symm.sub (hh_int m).1.ae_eq_mk.symm
    have hD_nonneg : ∀ m, ∀ᵐ x ∂μ, 0 ≤ D m x := by
      intro m
      filter_upwards [hD_ae_eq m, hh_le_G m] with x hDx hle
      rw [hDx]
      exact sub_nonneg.mpr hle
    have hD_ae_tend : ∀ᵐ x ∂μ, Tendsto (fun m ↦ D m x) atTop (𝓝 (G₀ x)) := by
      have hall := ae_all_iff.mpr hD_ae_eq
      filter_upwards [hall, hG_ae, hh_ae] with x hx hGx hhx
      have h1 : Tendsto (fun m ↦ G m x - h m x) atTop (𝓝 (G₀ x)) := by
        simpa using hGx.sub hhx
      exact h1.congr fun m ↦ (hx m).symm
    have hfatou : ∫⁻ x, ENNReal.ofReal (G₀ x) ∂μ ≤
        liminf (fun m ↦ ∫⁻ x, ENNReal.ofReal (D m x) ∂μ) atTop := by
      calc ∫⁻ x, ENNReal.ofReal (G₀ x) ∂μ
          = ∫⁻ x, liminf (fun m ↦ ENNReal.ofReal (D m x)) atTop ∂μ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hD_ae_tend] with x hx
            exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq).symm
        _ ≤ liminf (fun m ↦ ∫⁻ x, ENNReal.ofReal (D m x) ∂μ) atTop :=
            lintegral_liminf_le fun m ↦ ENNReal.measurable_ofReal.comp (hD_meas m)
    have hD_lint : ∀ m, ∫⁻ x, ENNReal.ofReal (D m x) ∂μ =
        ENNReal.ofReal ((∫ x, G m x ∂μ) - ∫ x, h m x ∂μ) := by
      intro m
      have hD_int : Integrable (D m) μ := ((hG_int m).sub (hh_int m)).congr (hD_ae_eq m).symm
      rw [← ofReal_integral_eq_lintegral_ofReal hD_int (hD_nonneg m),
        integral_congr_ae (hD_ae_eq m), integral_sub (hG_int m) (hh_int m)]
    have hG₀_nonneg : ∀ᵐ x ∂μ, 0 ≤ G₀ x := by
      have hG_nn : ∀ m, ∀ᵐ x ∂μ, 0 ≤ G m x := fun m ↦ by
        filter_upwards [hh_nonneg m, hh_le_G m] with x h1 h2
        exact h1.trans h2
      have hall_G := ae_all_iff.mpr hG_nn
      filter_upwards [hall_G, hG_ae] with x hGx hGt
      exact ge_of_tendsto' hGt hGx
    rw [← ofReal_integral_eq_lintegral_ofReal hG₀_int hG₀_nonneg] at hfatou
    simp_rw [hD_lint] at hfatou
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hnot
    push Not at hnot
    let δ := min (ε / 2) ((∫ x, G₀ x ∂μ) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hG₀_pos)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hG_tend.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ_pos))))
    have hfreq : ∃ᶠ m in atTop,
        ENNReal.ofReal ((∫ x, G m x ∂μ) - ∫ x, h m x ∂μ) ≤
          ENNReal.ofReal (∫ x, G₀ x ∂μ - δ / 2) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨m, hmN, hhm⟩ := hnot (max N N₁)
      refine ⟨m, (le_max_left N N₁).trans hmN, ?_⟩
      have hGm := hN₁ m ((le_max_right N N₁).trans hmN)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hint_h_nn m)] at hhm
      have hδ_le_ε : δ ≤ ε / 2 := min_le_left _ _
      refine ENNReal.ofReal_le_ofReal ?_
      linarith
    have hliminf_le : liminf (fun m ↦ ENNReal.ofReal ((∫ x, G m x ∂μ) - ∫ x, h m x ∂μ)) atTop ≤
        ENNReal.ofReal (∫ x, G₀ x ∂μ - δ / 2) :=
      Filter.liminf_le_of_frequently_le hfreq (by isBoundedDefault)
    have hlt_strict : ENNReal.ofReal (∫ x, G₀ x ∂μ - δ / 2) < ENNReal.ofReal (∫ x, G₀ x ∂μ) := by
      refine (ENNReal.ofReal_lt_ofReal_iff hG₀_pos).mpr ?_
      linarith
    exact not_lt.mpr (hfatou.trans hliminf_le) hlt_strict

/-- If $\mu_n \to \mu$ weak*, $0 \le f(x) \le g(x)$ with $f, g$ continuous, $g \in L^1(\mu)$,
$g \in L^1(\mu_n)$ eventually, and $\int g\,d\mu_n \to \int g\,d\mu$, then
$\int f\,d\mu_n \to \int f\,d\mu$. -/
theorem tendsto_integral_of_tendsto_of_dom {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (htend : Tendsto μs atTop (𝓝 μ))
    {f g : ℝ → ℝ} (hf_cont : Continuous f) (hg_cont : Continuous g)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_le_g : ∀ x, f x ≤ g x)
    (hg_int_μ : Integrable g (μ : Measure ℝ))
    (hg_int_μs : ∀ᶠ n in atTop, Integrable g (μs n : Measure ℝ))
    (hg_tend : Tendsto (fun n ↦ ∫ x, g x ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, g x ∂(μ : Measure ℝ)))) :
    Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x, f x ∂(μ : Measure ℝ))) := by
  let q : ℝ → ℝ := (μ : Measure ℝ).quantile
  let qn : ℕ → ℝ → ℝ := fun n ↦ (μs n : Measure ℝ).quantile
  have hq_meas : Measurable q := Measure.measurable_quantile _
  have hqn_meas : ∀ n, Measurable (qn n) := fun n ↦ Measure.measurable_quantile _
  have hmp_q : MeasurePreserving q unitProbMeasure (μ : Measure ℝ) := by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hmp_qn : ∀ n, MeasurePreserving (qn n) unitProbMeasure (μs n : Measure ℝ) := fun n ↦ by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hae_q := tendsto_quantile_ae_of_tendsto htend
  have hgq_int : Integrable (fun u ↦ g (q u)) unitProbMeasure :=
    (hmp_q.integrable_comp hg_cont.aestronglyMeasurable).mpr hg_int_μ
  have hfq_int : Integrable (fun u ↦ f (q u)) unitProbMeasure :=
    hgq_int.mono' (hf_cont.measurable.comp hq_meas).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]; exact hf_le_g _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hg_int_μs
  have hgqn_int : ∀ m, Integrable (fun u ↦ g (qn (m + N₀) u)) unitProbMeasure := fun m ↦
    ((hmp_qn (m + N₀)).integrable_comp hg_cont.aestronglyMeasurable).mpr
      (hN₀ (m + N₀) (Nat.le_add_left N₀ m))
  have hfqn_int : ∀ m, Integrable (fun u ↦ f (qn (m + N₀) u)) unitProbMeasure := fun m ↦
    (hgqn_int m).mono' (hf_cont.measurable.comp (hqn_meas (m + N₀))).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg _)]; exact hf_le_g _)
  let h : ℕ → ℝ → ℝ := fun m u ↦ |f (qn (m + N₀) u) - f (q u)|
  let G : ℕ → ℝ → ℝ := fun m u ↦ g (qn (m + N₀) u) + g (q u)
  let G₀ : ℝ → ℝ := fun u ↦ 2 * g (q u)
  have hh_meas : ∀ m, AEStronglyMeasurable (h m) unitProbMeasure := fun m ↦
    ((hfqn_int m).sub hfq_int).norm.1
  have hG_int : ∀ m, Integrable (G m) unitProbMeasure := fun m ↦ (hgqn_int m).add hgq_int
  have hG₀_int : Integrable G₀ unitProbMeasure := hgq_int.const_mul 2
  have hG_tend : Tendsto (fun m ↦ ∫ u, G m u ∂unitProbMeasure) atTop
      (𝓝 (∫ u, G₀ u ∂unitProbMeasure)) := by
    have h0 : Tendsto (fun m ↦ ∫ u, g (qn (m + N₀) u) ∂unitProbMeasure) atTop
        (𝓝 (∫ u, g (q u) ∂unitProbMeasure)) := by
      have h1 := hg_tend.comp (tendsto_add_atTop_nat N₀)
      rw [← hmp_q.map_eq, integral_map hq_meas.aemeasurable hg_cont.aestronglyMeasurable] at h1
      refine h1.congr' (Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_def]
      rw [← (hmp_qn (m + N₀)).map_eq,
        integral_map (hqn_meas (m + N₀)).aemeasurable hg_cont.aestronglyMeasurable]
    have hsum : Tendsto
        (fun m ↦ (∫ u, g (qn (m + N₀) u) ∂unitProbMeasure) + ∫ u, g (q u) ∂unitProbMeasure)
        atTop (𝓝 ((∫ u, g (q u) ∂unitProbMeasure) + ∫ u, g (q u) ∂unitProbMeasure)) :=
      h0.add tendsto_const_nhds
    have hG₀_eq : ∫ u, G₀ u ∂unitProbMeasure =
        (∫ u, g (q u) ∂unitProbMeasure) + ∫ u, g (q u) ∂unitProbMeasure := by
      dsimp only [G₀]
      rw [integral_const_mul, two_mul]
    rw [hG₀_eq]
    refine hsum.congr fun m ↦ ?_
    exact (integral_add (hgqn_int m) hgq_int).symm
  have hh_le_G : ∀ m, ∀ᵐ u ∂unitProbMeasure, h m u ≤ G m u := by
    intro m
    refine Eventually.of_forall fun u ↦ ?_
    have ha := hf_nonneg (qn (m + N₀) u)
    have hb := hf_nonneg (q u)
    have hga := hf_le_g (qn (m + N₀) u)
    have hgb := hf_le_g (q u)
    dsimp only [h, G]
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hh_ae : ∀ᵐ u ∂unitProbMeasure, Tendsto (fun m ↦ h m u) atTop (𝓝 0) := by
    filter_upwards [hae_q] with u hu
    have hfu : Tendsto (fun m ↦ f (qn (m + N₀) u)) atTop (𝓝 (f (q u))) :=
      hf_cont.continuousAt.tendsto.comp (hu.comp (tendsto_add_atTop_nat N₀))
    simpa [h] using (hfu.sub_const (f (q u))).abs
  have hG_ae : ∀ᵐ u ∂unitProbMeasure, Tendsto (fun m ↦ G m u) atTop (𝓝 (G₀ u)) := by
    filter_upwards [hae_q] with u hu
    have hgu : Tendsto (fun m ↦ g (qn (m + N₀) u)) atTop (𝓝 (g (q u))) :=
      hg_cont.continuousAt.tendsto.comp (hu.comp (tendsto_add_atTop_nat N₀))
    have hsum := hgu.add (tendsto_const_nhds (x := g (q u)))
    convert hsum using 2
    dsimp only [G₀]; ring
  have hshift_zero := tendsto_integral_zero_of_ae_tendsto_of_le_tendsto hh_meas hG_int hG₀_int
    (fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _) hh_le_G hh_ae hG_ae hG_tend
  have hdiff_zero : Tendsto
      (fun m ↦ ∫ u, f (qn (m + N₀) u) ∂unitProbMeasure - ∫ u, f (q u) ∂unitProbMeasure)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hshift_zero
    rw [Real.norm_eq_abs, ← integral_sub (hfqn_int m) hfq_int]
    exact abs_integral_le_integral_abs
  have hshift_tend : Tendsto (fun m ↦ ∫ u, f (qn (m + N₀) u) ∂unitProbMeasure) atTop
      (𝓝 (∫ u, f (q u) ∂unitProbMeasure)) := by
    simpa using hdiff_zero.add (tendsto_const_nhds (x := ∫ u, f (q u) ∂unitProbMeasure))
  have hiff := tendsto_add_atTop_iff_nat (f := fun n ↦ ∫ u, f (qn n u) ∂unitProbMeasure)
    (l := 𝓝 (∫ u, f (q u) ∂unitProbMeasure)) N₀
  have horig : Tendsto (fun n ↦ ∫ u, f (qn n u) ∂unitProbMeasure) atTop
      (𝓝 (∫ u, f (q u) ∂unitProbMeasure)) := hiff.mp hshift_tend
  rw [← hmp_q.map_eq, integral_map hq_meas.aemeasurable hf_cont.aestronglyMeasurable]
  refine horig.congr fun n ↦ ?_
  rw [← (hmp_qn n).map_eq, integral_map (hqn_meas n).aemeasurable hf_cont.aestronglyMeasurable]

private lemma young_abs_sub_le_two_mul {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ) (k a b : ℝ) (hk : 0 ≤ k) :
    Ψ (k * |a - b|) ≤ Ψ (2 * k * a) + Ψ (2 * k * b) := by
  have hk2 : 0 ≤ 2 * k := by linarith
  have h1 : k * |a - b| ≤ 2 * k * max |a| |b| := by
    have hab : |a - b| ≤ 2 * max |a| |b| := by
      have htri : |a - b| ≤ |a| + |b| := abs_sub a b
      linarith [le_max_left |a| |b|, le_max_right |a| |b|]
    calc k * |a - b|
        ≤ k * (2 * max |a| |b|) := mul_le_mul_of_nonneg_left hab hk
      _ = 2 * k * max |a| |b| := by ring
  have h2 : Ψ (k * |a - b|) ≤ Ψ (2 * k * max |a| |b|) :=
    hΨ.strictMonoOn_Ici.monotoneOn (mul_nonneg hk (abs_nonneg _))
      (mul_nonneg hk2 (le_max_of_le_left (abs_nonneg _))) h1
  have h3 : Ψ (2 * k * max |a| |b|) ≤ Ψ (2 * k * a) + Ψ (2 * k * b) := by
    rcases lt_or_ge |a| |b| with hlt | hge
    · rw [max_eq_right (le_of_lt hlt), ← hΨ.abs (2 * k * b), abs_mul, abs_of_nonneg hk2]
      linarith [hΨ.nonneg (2 * k * a)]
    · rw [max_eq_left hge, ← hΨ.abs (2 * k * a), abs_mul, abs_of_nonneg hk2]
      linarith [hΨ.nonneg (2 * k * b)]
  exact h2.trans h3

/-- **Delbaen Section 2, Proposition 1 & Remark 1 (`lines 255–262`)**: If $\mu_n \to \mu$ weak* on
$\mathbb{R}$ and for every $k > 0$, $\int_{\mathbb{R}} \Psi(kx)\,\mu_n(dx) \to
\int_{\mathbb{R}} \Psi(kx)\,\mu(dx) < \infty$, then $\|q_n - q\|_\Psi \to 0$ on $((0, 1), m)$. -/
theorem tendsto_luxemburgNorm_quantile_of_tendsto {Ψ : ℝ → ℝ} (hΨ : IsNFunction Ψ)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (htend : Tendsto μs atTop (𝓝 μ))
    (hint_μ : ∀ k : ℝ, 0 < k → Integrable (fun x ↦ Ψ (k * x)) (μ : Measure ℝ))
    (hint_μs : ∀ k : ℝ, 0 < k → ∀ᶠ n in atTop, Integrable (fun x ↦ Ψ (k * x)) (μs n : Measure ℝ))
    (htend_int : ∀ k : ℝ, 0 < k →
      Tendsto (fun n ↦ ∫ x, Ψ (k * x) ∂(μs n : Measure ℝ)) atTop
        (𝓝 (∫ x, Ψ (k * x) ∂(μ : Measure ℝ)))) :
    Tendsto (fun n ↦ luxemburgNorm Ψ
      ((μs n : Measure ℝ).quantile - (μ : Measure ℝ).quantile) unitProbMeasure)
      atTop (𝓝 0) := by
  let q : ℝ → ℝ := (μ : Measure ℝ).quantile
  let qn : ℕ → ℝ → ℝ := fun n ↦ (μs n : Measure ℝ).quantile
  have hq_meas : Measurable q := Measure.measurable_quantile _
  have hqn_meas : ∀ n, Measurable (qn n) := fun n ↦ Measure.measurable_quantile _
  have hmp_q : MeasurePreserving q unitProbMeasure (μ : Measure ℝ) := by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hmp_qn : ∀ n, MeasurePreserving (qn n) unitProbMeasure (μs n : Measure ℝ) := fun n ↦ by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hae_q := tendsto_quantile_ae_of_tendsto htend
  have hmod_zero : ∀ k : ℝ, 0 < k →
      Tendsto (fun n ↦ ∫ u, Ψ (k * |qn n u - q u|) ∂unitProbMeasure) atTop (𝓝 0) := by
    intro k hk
    have hk2 : 0 < 2 * k := by positivity
    let f : ℕ → ℝ → ℝ := fun n u ↦ Ψ (2 * k * qn n u)
    let g : ℝ → ℝ := fun u ↦ Ψ (2 * k * q u)
    have hc2 : Continuous (fun x : ℝ ↦ Ψ (2 * k * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    have hg_int : Integrable g unitProbMeasure :=
      (hmp_q.integrable_comp hc2.aestronglyMeasurable).mpr (hint_μ (2 * k) hk2)
    have hf_ev_int : ∀ᶠ n in atTop, Integrable (f n) unitProbMeasure := by
      filter_upwards [hint_μs (2 * k) hk2] with n hn
      exact ((hmp_qn n).integrable_comp hc2.aestronglyMeasurable).mpr hn
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hf_ev_int
    have hf_shift_int : ∀ m, Integrable (f (m + N₀)) unitProbMeasure := fun m ↦
      hN₀ (m + N₀) (Nat.le_add_left N₀ m)
    have hf_shift_tend : Tendsto (fun m ↦ ∫ u, f (m + N₀) u ∂unitProbMeasure) atTop
        (𝓝 (∫ u, g u ∂unitProbMeasure)) := by
      have h0 := (htend_int (2 * k) hk2).comp (tendsto_add_atTop_nat N₀)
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
    let h : ℕ → ℝ → ℝ := fun m u ↦ Ψ (k * |qn (m + N₀) u - q u|)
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
      have h1 := young_abs_sub_le_two_mul hΨ k (qn (m + N₀) u) (q u) hk.le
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
      have hsub : Tendsto (fun m ↦ k * |qn (m + N₀) u - q u|) atTop (𝓝 0) := by
        have h1 : Tendsto (fun m ↦ qn (m + N₀) u - q u) atTop (𝓝 0) := by
          have h0 := (hu.comp (tendsto_add_atTop_nat N₀)).sub_const ((μ : Measure ℝ).quantile u)
          rw [sub_self] at h0
          exact h0
        simpa using h1.abs.const_mul k
      rw [← hΨ.map_zero]
      exact hΨ.continuous.continuousAt.tendsto.comp hsub
    have hshift_zero := tendsto_integral_zero_of_ae_tendsto_of_le_tendsto hh_meas hG_int hG₀_int
      (fun m ↦ Eventually.of_forall fun u ↦ hΨ.nonneg _) h_le_G hh_ae hG_ae hG_tend
    have hiff := tendsto_add_atTop_iff_nat
      (f := fun n ↦ ∫ u, Ψ (k * |qn n u - q u|) ∂unitProbMeasure) (l := 𝓝 0) N₀
    exact hiff.mp hshift_zero
  rw [Metric.tendsto_atTop]
  intro ε hε
  let c : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
  have hc_pos : 0 < c := half_pos hε
  have hk_pos : 0 < (c : ℝ)⁻¹ := inv_pos.mpr hc_pos
  have hk2_pos : 0 < 2 * (c : ℝ)⁻¹ := by positivity
  have hint_ev : ∀ᶠ n in atTop,
      Integrable (fun u ↦ Ψ ((c : ℝ)⁻¹ * |qn n u - q u|)) unitProbMeasure := by
    have hc_cont : Continuous (fun x : ℝ ↦ Ψ (2 * (c : ℝ)⁻¹ * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    have hq_int : Integrable (fun u ↦ Ψ (2 * (c : ℝ)⁻¹ * q u)) unitProbMeasure :=
      (hmp_q.integrable_comp hc_cont.aestronglyMeasurable).mpr (hint_μ (2 * (c : ℝ)⁻¹) hk2_pos)
    filter_upwards [hint_μs (2 * (c : ℝ)⁻¹) hk2_pos] with n hn
    have hqn_int : Integrable (fun u ↦ Ψ (2 * (c : ℝ)⁻¹ * qn n u)) unitProbMeasure :=
      ((hmp_qn n).integrable_comp hc_cont.aestronglyMeasurable).mpr hn
    have hmeas : AEStronglyMeasurable (fun u ↦ Ψ ((c : ℝ)⁻¹ * |qn n u - q u|)) unitProbMeasure :=
      (hΨ.continuous.measurable.comp
        (measurable_const.mul ((hqn_meas n).sub hq_meas).norm)).aestronglyMeasurable
    refine (hqn_int.add hq_int).mono' hmeas (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hΨ.nonneg _)]
    exact young_abs_sub_le_two_mul hΨ (c : ℝ)⁻¹ (qn n u) (q u) hk_pos.le
  have hev := ((hmod_zero (c : ℝ)⁻¹ hk_pos).eventually (gt_mem_nhds zero_lt_one)).and hint_ev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hmod_lt, hint_diff⟩ := hN n hn
  have hmeas_diff : Measurable (qn n - q) := (hqn_meas n).sub hq_meas
  have hcongr : (fun u ↦ (toYoungFunction Ψ (‖(qn n - q) u‖₊ / c)).toReal) =
      fun u ↦ Ψ ((c : ℝ)⁻¹ * |qn n u - q u|) := by
    ext u
    rw [toYoungFunction_apply, ENNReal.toReal_ofReal (hΨ.nonneg _), NNReal.coe_div,
      coe_nnNorm, Real.norm_eq_abs, div_eq_inv_mul, Pi.sub_apply]
  have hint_ty : Integrable (fun u ↦ (toYoungFunction Ψ (‖(qn n - q) u‖₊ / c)).toReal)
      unitProbMeasure := by
    rw [hcongr]; exact hint_diff
  have hlint_eq : ∫⁻ u, toYoungFunction Ψ (‖(qn n - q) u‖₊ / c) ∂unitProbMeasure =
      ∫⁻ u, ENNReal.ofReal (toYoungFunction Ψ (‖(qn n - q) u‖₊ / c)).toReal ∂unitProbMeasure :=
    lintegral_congr fun u ↦ (ENNReal.ofReal_toReal (by
      rw [toYoungFunction_apply]; exact ENNReal.ofReal_ne_top)).symm
  have hlint_le : ∫⁻ u, toYoungFunction Ψ (‖(qn n - q) u‖₊ / c) ∂unitProbMeasure ≤ 1 := by
    rw [hlint_eq, ← ofReal_integral_eq_lintegral_ofReal hint_ty
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
      ENNReal.ofReal_le_one, hcongr]
    exact hmod_lt.le
  have helux_le : eLuxemburgNorm (toYoungFunction Ψ) (qn n - q) unitProbMeasure ≤ (c : ℝ≥0∞) :=
    (eLuxemburgNorm_le_coe_iff hΨ.isYoungFunction hmeas_diff.aestronglyMeasurable hc_pos).mpr
      hlint_le
  have hlux_le : luxemburgNorm Ψ (qn n - q) unitProbMeasure ≤ ε / 2 := by
    rw [luxemburgNorm_def]
    calc (eLuxemburgNorm (toYoungFunction Ψ) (qn n - q) unitProbMeasure).toReal
        ≤ ((c : ℝ≥0∞)).toReal := ENNReal.toReal_mono ENNReal.coe_ne_top helux_le
      _ = ε / 2 := rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (luxemburgNorm_nonneg _ _ _)]
  exact hlux_le.trans_lt (half_lt_self hε)

/-- Helper for empirical measures: any measurable function on `ℝ` is integrable against a finite
empirical measure `(empiricalMeasure x n : Measure ℝ)`. -/
theorem integrable_empiricalMeasure {x : ℕ → ℝ} {n : ℕ} {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f (TauCeti.Probability.empiricalMeasure x n : Measure ℝ) := by
  let M : ℝ := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖f (x i)‖
  refine Integrable.of_bound hf.aestronglyMeasurable M ?_
  rw [ae_iff, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_eq_zero]
  change ((TauCeti.Probability.empiricalMeasure x n : Measure ℝ) {a | ¬‖f a‖ ≤ M}).toReal ≤ 0
  simp only [not_le]
  rw [TauCeti.Probability.empiricalMeasure_apply_toReal (measurableSet_lt measurable_const hf.norm)]
  suffices hsum : ∑ i ∈ Finset.range (n + 1),
      ({y | M < ‖f y‖} : Set ℝ).indicator (1 : ℝ → ℝ) (x i) = 0 by
    rw [hsum, mul_zero]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [indicator_of_notMem]
  simp only [mem_ofPred_eq, not_lt]
  exact Finset.le_sup' (fun j ↦ ‖f (x j)‖) hi

/-- Pushforward of a probability measure along a measurable real random variable as a
`ProbabilityMeasure ℝ`. -/
@[expose]
def mapProbMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : Measurable ξ) : ProbabilityMeasure ℝ :=
  ⟨P.map ξ, ⟨by rw [Measure.map_apply hξ MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩

/-- The underlying measure of `mapProbMeasure P hξ` is `P.map ξ`. -/
@[simp]
theorem coe_mapProbMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ : Measurable ξ) :
    (mapProbMeasure P hξ : Measure ℝ) = P.map ξ :=
  rfl

/-- Helper for Glivenko–Cantelli: empirical measures of pairwise independent identically
distributed real random variables converge weak* to the common distribution almost surely. -/
theorem ae_tendsto_empiricalMeasure_of_pairwise_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ} (hξ_meas : Measurable ξ)
    {ξs : ℕ → Ω → ℝ} (hξs_meas : ∀ n, Measurable (ξs n))
    (hξs_map : ∀ n, P.map (ξs n) = P.map ξ)
    (hξs_indep : Pairwise fun i j ↦ IndepFun (ξs i) (ξs j) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ TauCeti.Probability.empiricalMeasure (fun i ↦ ξs i ω) N) atTop
        (𝓝 (mapProbMeasure P hξ_meas)) := by
  let μ : ProbabilityMeasure ℝ := mapProbMeasure P hξ_meas
  filter_upwards [tendsto_kolmogorovSmirnovDist_empiricalMeasure_ae hξs_meas hξs_map hξs_indep]
    with ω hks_ω
  refine tendsto_of_forall_continuousAt_cdf_tendsto fun x _ ↦ ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hks_ω.eventually (Metric.ball_mem_nhds 0 hε))
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (kolmogorovSmirnovDist_nonneg _ _)] at h1
  rw [Real.dist_eq]
  exact (abs_cdf_sub_le_kolmogorovSmirnovDist
    (TauCeti.Probability.empiricalMeasure (fun i ↦ ξs i ω) n : Measure ℝ)
    (μ : Measure ℝ) x).trans_lt h1

/-- Helper for the Strong Law of Large Numbers on empirical measures: for any measurable
function `g : ℝ → ℝ` with `g ∘ ξ ∈ L¹(P)`, we have `∫ x, g x dμ_N(ω) → ∫ x, g x d(P.map ξ)`
almost surely. -/
theorem ae_tendsto_integral_empiricalMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} (hξ_meas : Measurable ξ)
    {ξs : ℕ → Ω → ℝ} (hξs_meas : ∀ n, Measurable (ξs n))
    (hξs_map : ∀ n, P.map (ξs n) = P.map ξ)
    (hξs_indep : Pairwise fun i j ↦ IndepFun (ξs i) (ξs j) P)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_int : Integrable (fun ω ↦ g (ξ ω)) P) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦
        ∫ x, g x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ ξs i ω) N : Measure ℝ))
        atTop (𝓝 (∫ x, g x ∂(P.map ξ))) := by
  let Y : ℕ → Ω → ℝ := fun i ω ↦ g (ξs i ω)
  have hY_map : ∀ i, P.map (Y i) = P.map (fun ω ↦ g (ξ ω)) := by
    intro i
    change P.map (g ∘ ξs i) = P.map (g ∘ ξ)
    rw [← Measure.map_map hg_meas (hξs_meas i), ← Measure.map_map hg_meas hξ_meas, hξs_map i]
  have hY0_int : Integrable (Y 0) P :=
    (integrable_map_measure hg_meas.aestronglyMeasurable (hξs_meas 0).aemeasurable).mp
      (by rw [hξs_map 0]; exact (integrable_map_measure hg_meas.aestronglyMeasurable
        hξ_meas.aemeasurable).mpr hg_int)
  have hY_indep : Pairwise fun i j ↦ IndepFun (Y i) (Y j) P := fun i j hij ↦
    (hξs_indep hij).comp hg_meas hg_meas
  have hY_ident : ∀ i, IdentDistrib (Y i) (Y 0) P P := fun i ↦
    { aemeasurable_fst := (hg_meas.comp (hξs_meas i)).aemeasurable
      aemeasurable_snd := (hg_meas.comp (hξs_meas 0)).aemeasurable
      map_eq := (hY_map i).trans (hY_map 0).symm }
  have hsl := ProbabilityTheory.strong_law_ae Y hY0_int hY_indep hY_ident
  have hmean_eq : ∫ ω, Y 0 ω ∂P = ∫ x, g x ∂(P.map ξ) := by
    have h1 : ∫ ω, Y 0 ω ∂P = ∫ y, y ∂(P.map (Y 0)) :=
      (integral_map (hg_meas.comp (hξs_meas 0)).aemeasurable aestronglyMeasurable_id).symm
    have h2 : ∫ x, g x ∂(P.map ξ) = ∫ y, y ∂(P.map (fun ω ↦ g (ξ ω))) := by
      rw [integral_map hξ_meas.aemeasurable hg_meas.aestronglyMeasurable]
      exact (integral_map (hg_meas.comp hξ_meas).aemeasurable aestronglyMeasurable_id).symm
    rw [h1, h2, hY_map 0]
  rw [hmean_eq] at hsl
  filter_upwards [hsl] with ω hω
  have hsucc : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (N + 1), Y i ω)
      atTop (𝓝 (∫ x, g x ∂(P.map ξ))) :=
    hω.comp (tendsto_add_atTop_nat 1)
  refine hsucc.congr fun N ↦ ?_
  rw [TauCeti.Probability.integral_empiricalMeasure hg_meas.stronglyMeasurable]

namespace ScenarioSet

/-- **Delbaen Section 2, Proposition 1 (`lines 255–257`)**: Under the hypotheses of Proposition 1,
$\rho(\mu_n) \to \rho(\mu)$ for any law-invariant risk measure $\rho$ with $\mathcal{S} \subset
L^\Phi$. -/
theorem tendsto_lawRisk_of_tendsto_integral_youngPsi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] (S : ScenarioSet Ω P)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hS : S.InOrlicz Φ) (hlaw : S.IsLawInvariant)
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (htend : Tendsto μs atTop (𝓝 μ))
    (hint_μ : ∀ k : ℝ, 0 < k → Integrable (fun x ↦ nComplement Φ (k * x)) (μ : Measure ℝ))
    (hint_μs : ∀ k : ℝ, 0 < k →
      ∀ᶠ n in atTop, Integrable (fun x ↦ nComplement Φ (k * x)) (μs n : Measure ℝ))
    (htend_int : ∀ k : ℝ, 0 < k →
      Tendsto (fun n ↦ ∫ x, nComplement Φ (k * x) ∂(μs n : Measure ℝ)) atTop
        (𝓝 (∫ x, nComplement Φ (k * x) ∂(μ : Measure ℝ)))) :
    Tendsto (fun n ↦ S.lawRisk (μs n)) atTop (𝓝 (S.lawRisk μ)) := by
  let Ψ := nComplement Φ
  have hΨ : IsNFunction Ψ := hΦ.nComplement
  have hmp_q : MeasurePreserving (μ : Measure ℝ).quantile unitProbMeasure (μ : Measure ℝ) := by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hq_mem : MemOrlicz (toYoungFunction Ψ) (μ : Measure ℝ).quantile unitProbMeasure := by
    have hc : Continuous (fun x : ℝ ↦ Ψ (1 * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    have hint1 : Integrable (fun u ↦ Ψ (1 * (μ : Measure ℝ).quantile u)) unitProbMeasure :=
      (hmp_q.integrable_comp hc.aestronglyMeasurable).mpr (hint_μ 1 zero_lt_one)
    refine memOrlicz_of_integrable_mul hΨ (Measure.measurable_quantile _).aestronglyMeasurable
      zero_lt_one ?_
    simpa [one_mul] using hint1
  have hqn_ev_mem : ∀ᶠ n in atTop,
      MemOrlicz (toYoungFunction Ψ) (μs n : Measure ℝ).quantile unitProbMeasure := by
    filter_upwards [hint_μs 1 zero_lt_one] with n hn
    have hmp_qn : MeasurePreserving (μs n : Measure ℝ).quantile unitProbMeasure
        (μs n : Measure ℝ) := by
      rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
    have hc : Continuous (fun x : ℝ ↦ Ψ (1 * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    have hint1 : Integrable (fun u ↦ Ψ (1 * (μs n : Measure ℝ).quantile u)) unitProbMeasure :=
      (hmp_qn.integrable_comp hc.aestronglyMeasurable).mpr hn
    refine memOrlicz_of_integrable_mul hΨ (Measure.measurable_quantile _).aestronglyMeasurable
      zero_lt_one ?_
    simpa [one_mul] using hint1
  have hnorm_tend := tendsto_luxemburgNorm_quantile_of_tendsto hΨ htend hint_μ hint_μs htend_int
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero'
    (g := fun n ↦ 2 * S.orliczSupNorm Φ *
      luxemburgNorm Ψ ((μs n : Measure ℝ).quantile - (μ : Measure ℝ).quantile) unitProbMeasure)
    (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ?_
  · filter_upwards [hqn_ev_mem] with n hn
    rw [Real.dist_eq]
    exact S.abs_lawRisk_sub_le_quantile hΦ hS hlaw (μs n) μ hn hq_mem
  · simpa using hnorm_tend.const_mul (2 * S.orliczSupNorm Φ)

/-- **Delbaen Section 2, Theorem 1 (`lines 267–270`)**: Strong Law of Large Numbers for a
law-invariant risk measure with $\mathcal{S} \subset L^\Phi$ and $\xi \in M^\Psi$. For an i.i.d.
sequence $(\xi_n)_{n \ge 0}$ with law $\mu$, the empirical risk $\rho(\mu_N)$ converges almost
surely to $\rho(\mu)$. -/
theorem ae_tendsto_lawRisk_empiricalMeasure_smallOrlicz {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] (S : ScenarioSet Ω P)
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) (hS : S.InOrlicz Φ) (hlaw : S.IsLawInvariant)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ)
    (hξ_small : MemSmallOrlicz (nComplement Φ) ξ P)
    {ξs : ℕ → Ω → ℝ} (hξs_meas : ∀ n, Measurable (ξs n))
    (hξs_map : ∀ n, P.map (ξs n) = P.map ξ)
    (hξs_indep : Pairwise fun i j ↦ IndepFun (ξs i) (ξs j) P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun N : ℕ ↦ S.lawRisk (TauCeti.Probability.empiricalMeasure (fun i ↦ ξs i ω) N))
        atTop
        (𝓝 (S.lawRisk (mapProbMeasure P hξ_meas))) := by
  let Ψ := nComplement Φ
  have hΨ : IsNFunction Ψ := hΦ.nComplement
  let μ : ProbabilityMeasure ℝ := mapProbMeasure P hξ_meas
  have hweak_ae := ae_tendsto_empiricalMeasure_of_pairwise_indep hξ_meas hξs_meas hξs_map hξs_indep
  have hslln_K : ∀ K : ℕ, ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦
        ∫ x, Ψ (((K + 1 : ℕ) : ℝ) * x)
          ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ ξs i ω) N : Measure ℝ))
        atTop (𝓝 (∫ x, Ψ (((K + 1 : ℕ) : ℝ) * x) ∂(μ : Measure ℝ))) := by
    intro K
    let cK : ℝ := (K + 1 : ℕ)
    have hc_cont : Continuous (fun x : ℝ ↦ Ψ (cK * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    exact ae_tendsto_integral_empiricalMeasure hξ_meas hξs_meas hξs_map hξs_indep
      hc_cont.measurable (hξ_small.integrable_mul (by positivity))
  filter_upwards [hweak_ae, ae_all_iff.mpr hslln_K] with ω hweak hK_ω
  let μN : ℕ → ProbabilityMeasure ℝ := fun N ↦
    TauCeti.Probability.empiricalMeasure (fun i ↦ ξs i ω) N
  have hint_μ_all : ∀ k : ℝ, 0 < k → Integrable (fun x ↦ Ψ (k * x)) (μ : Measure ℝ) := by
    intro k hk
    have hc : Continuous (fun x : ℝ ↦ Ψ (k * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    exact (integrable_map_measure hc.aestronglyMeasurable hξ_meas.aemeasurable).mpr
      (hξ_small.integrable_mul hk)
  have hint_μN_all : ∀ k : ℝ, 0 < k →
      ∀ᶠ n in atTop, Integrable (fun x ↦ Ψ (k * x)) (μN n : Measure ℝ) := by
    intro k _
    have hc : Continuous (fun x : ℝ ↦ Ψ (k * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    exact Eventually.of_forall fun _ ↦ integrable_empiricalMeasure hc.measurable
  have htend_int_all : ∀ k : ℝ, 0 < k →
      Tendsto (fun n ↦ ∫ x, Ψ (k * x) ∂(μN n : Measure ℝ)) atTop
        (𝓝 (∫ x, Ψ (k * x) ∂(μ : Measure ℝ))) := by
    intro k hk
    obtain ⟨K, hK⟩ := exists_nat_gt k
    let cK : ℝ := (K + 1 : ℕ)
    have hk_le : k ≤ cK := by dsimp only [cK]; push_cast; linarith
    have hc_k : Continuous (fun x : ℝ ↦ Ψ (k * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    have hc_K : Continuous (fun x : ℝ ↦ Ψ (cK * x)) :=
      hΨ.continuous.comp (continuous_const.mul continuous_id')
    refine tendsto_integral_of_tendsto_of_dom hweak hc_k hc_K
      (fun x ↦ hΨ.nonneg _)
      (fun x ↦ ?_)
      (hint_μ_all cK (by positivity))
      (hint_μN_all cK (by positivity))
      (hK_ω K)
    rw [← hΨ.abs (k * x), ← hΨ.abs (cK * x), abs_mul, abs_mul,
      abs_of_pos hk, abs_of_pos (by positivity : 0 < cK)]
    exact hΨ.strictMonoOn_Ici.monotoneOn (mul_nonneg hk.le (abs_nonneg _))
      (mul_nonneg (by positivity) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hk_le (abs_nonneg _))
  exact S.tendsto_lawRisk_of_tendsto_integral_youngPsi hΦ hS hlaw hweak hint_μ_all hint_μN_all
    htend_int_all

/-- **Delbaen Section 2, Remark 2 (`lines 272–273`)**: The $L^1$ / tail-expectation Strong Law of
Large Numbers. When $\mathcal{S} \subset L^\infty$ has uniform essential supremum bound `M` and
$\xi \in L^1$, the empirical risk $\rho(\mu_N)$ converges almost surely to $\rho(\mu)$. -/
theorem ae_tendsto_lawRisk_empiricalMeasure_L1 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsAtomless P] (S : ScenarioSet Ω P)
    {M : ℝ} (hS_bdd : ∀ h ∈ S.densities, ∀ᵐ ω ∂P, |h ω| ≤ M)
    (hlaw : S.IsLawInvariant)
    {ξ : Ω → ℝ} (hξ_meas : Measurable ξ) (hξ_int : Integrable ξ P)
    {ξs : ℕ → Ω → ℝ} (hξs_meas : ∀ n, Measurable (ξs n))
    (hξs_map : ∀ n, P.map (ξs n) = P.map ξ)
    (hξs_indep : Pairwise fun i j ↦ IndepFun (ξs i) (ξs j) P) :
    ∀ᵐ ω ∂P,
      Tendsto
        (fun N : ℕ ↦ S.lawRisk (TauCeti.Probability.empiricalMeasure (fun i ↦ ξs i ω) N))
        atTop
        (𝓝 (S.lawRisk (mapProbMeasure P hξ_meas))) := by
  let μ : ProbabilityMeasure ℝ := mapProbMeasure P hξ_meas
  have hweak_ae := ae_tendsto_empiricalMeasure_of_pairwise_indep hξ_meas hξs_meas hξs_map hξs_indep
  have habs_slln := ae_tendsto_integral_empiricalMeasure hξ_meas hξs_meas hξs_map hξs_indep
    (g := fun x : ℝ ↦ |x|) continuous_abs.measurable hξ_int.norm
  obtain ⟨U, hU, _, hU_map⟩ := IsAtomless.exists_uniform_Ioo P
  rw [← unitProbMeasure_def] at hU_map
  filter_upwards [hweak_ae, habs_slln] with ω hweak habs_tend
  let μN : ℕ → ProbabilityMeasure ℝ := fun N ↦
    TauCeti.Probability.empiricalMeasure (fun i ↦ ξs i ω) N
  let q : ℝ → ℝ := (μ : Measure ℝ).quantile
  let qn : ℕ → ℝ → ℝ := fun N ↦ (μN N : Measure ℝ).quantile
  have hq_meas : Measurable q := Measure.measurable_quantile _
  have hqn_meas : ∀ N, Measurable (qn N) := fun N ↦ Measure.measurable_quantile _
  have hmp_q : MeasurePreserving q unitProbMeasure (μ : Measure ℝ) := by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have hmp_qn : ∀ N, MeasurePreserving (qn N) unitProbMeasure (μN N : Measure ℝ) := fun N ↦ by
    rw [unitProbMeasure_def]; exact Measure.measurePreserving_quantile _
  have habs_μ_int : Integrable (fun x : ℝ ↦ |x|) (μ : Measure ℝ) :=
    (integrable_map_measure continuous_abs.aestronglyMeasurable hξ_meas.aemeasurable).mpr
      hξ_int.norm
  have hq_abs_int : Integrable (fun u ↦ |q u|) unitProbMeasure :=
    (hmp_q.integrable_comp continuous_abs.aestronglyMeasurable).mpr habs_μ_int
  have hq_int : Integrable q unitProbMeasure :=
    (hmp_q.integrable_comp aestronglyMeasurable_id).mpr
      ((integrable_map_measure aestronglyMeasurable_id hξ_meas.aemeasurable).mpr hξ_int)
  have hqn_abs_int : ∀ N, Integrable (fun u ↦ |qn N u|) unitProbMeasure := fun N ↦
    ((hmp_qn N).integrable_comp continuous_abs.aestronglyMeasurable).mpr
      (integrable_empiricalMeasure continuous_abs.measurable)
  have hqn_int : ∀ N, Integrable (qn N) unitProbMeasure := fun N ↦
    ((hmp_qn N).integrable_comp aestronglyMeasurable_id).mpr
      (integrable_empiricalMeasure measurable_id)
  have hae_q := tendsto_quantile_ae_of_tendsto hweak
  have hl1_diff_zero : Tendsto (fun N ↦ ∫ u, |qn N u - q u| ∂unitProbMeasure) atTop (𝓝 0) := by
    refine tendsto_integral_zero_of_ae_tendsto_of_le_tendsto
      (fun N ↦ ((hqn_meas N).sub hq_meas).norm.aestronglyMeasurable)
      (fun N ↦ (hqn_abs_int N).add hq_abs_int)
      (hq_abs_int.const_mul 2)
      (fun _ ↦ Eventually.of_forall fun _ ↦ abs_nonneg _)
      (fun _ ↦ Eventually.of_forall fun u ↦ abs_sub _ _)
      (by
        filter_upwards [hae_q] with u hu
        have h0 : Tendsto (fun N ↦ qn N u - q u) atTop (𝓝 0) := by
          have h1 := hu.sub_const (q u)
          rw [sub_self] at h1
          exact h1
        simpa only [abs_zero] using h0.abs)
      (by
        filter_upwards [hae_q] with u hu
        have h1 : Tendsto (fun N ↦ |qn N u| + |q u|) atTop (𝓝 (2 * |q u|)) := by
          have h2 : Tendsto (fun N ↦ |qn N u| + |q u|) atTop (𝓝 (|q u| + |q u|)) :=
            hu.abs.add (tendsto_const_nhds (x := |q u|))
          convert h2 using 2; ring
        exact h1)
      (by
        have h0 : Tendsto (fun N ↦ ∫ u, |qn N u| ∂unitProbMeasure) atTop
            (𝓝 (∫ u, |q u| ∂unitProbMeasure)) := by
          have h1 : Tendsto (fun N ↦ ∫ x, |x| ∂(μN N : Measure ℝ)) atTop
              (𝓝 (∫ x, |x| ∂(μ : Measure ℝ))) := habs_tend
          rw [← hmp_q.map_eq, integral_map hq_meas.aemeasurable continuous_abs.aestronglyMeasurable]
            at h1
          refine h1.congr' (Eventually.of_forall fun N ↦ ?_)
          rw [← (hmp_qn N).map_eq,
            integral_map (hqn_meas N).aemeasurable continuous_abs.aestronglyMeasurable]
        have hsum : Tendsto
            (fun N ↦ (∫ u, |qn N u| ∂unitProbMeasure) + ∫ u, |q u| ∂unitProbMeasure) atTop
            (𝓝 ((∫ u, |q u| ∂unitProbMeasure) + ∫ u, |q u| ∂unitProbMeasure)) :=
          h0.add (tendsto_const_nhds (x := ∫ u, |q u| ∂unitProbMeasure))
        have h2_eq : ∫ x, 2 * |q x| ∂unitProbMeasure =
            (∫ u, |q u| ∂unitProbMeasure) + ∫ u, |q u| ∂unitProbMeasure := by
          rw [integral_const_mul, two_mul]
        rw [h2_eq]
        refine hsum.congr fun N ↦ ?_
        exact (integral_add (hqn_abs_int N) hq_abs_int).symm)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero'
    (g := fun N ↦ M * ∫ u, |qn N u - q u| ∂unitProbMeasure)
    (Eventually.of_forall fun _ ↦ dist_nonneg)
    (Eventually.of_forall fun N ↦ ?_)
    (by simpa using hl1_diff_zero.const_mul M)
  rw [Real.dist_eq, S.lawRisk_eq_risk_quantile_comp hlaw hU hU_map (μN N),
    S.lawRisk_eq_risk_quantile_comp hlaw hU hU_map μ]
  have hcomp_qn : Integrable (qn N ∘ U) P := by
    have hmp_U : MeasurePreserving U P unitProbMeasure := ⟨hU, hU_map⟩
    exact (hmp_U.integrable_comp (hqn_meas N).aestronglyMeasurable).mpr (hqn_int N)
  have hcomp_q : Integrable (q ∘ U) P := by
    have hmp_U : MeasurePreserving U P unitProbMeasure := ⟨hU, hU_map⟩
    exact (hmp_U.integrable_comp hq_meas.aestronglyMeasurable).mpr hq_int
  have hbound := S.abs_risk_sub_le_L1 hS_bdd hcomp_qn hcomp_q
  have hint_eq : ∫ ω', |(qn N ∘ U) ω' - (q ∘ U) ω'| ∂P = ∫ u, |qn N u - q u| ∂unitProbMeasure := by
    rw [← hU_map]
    exact (integral_map hU.aemeasurable
      (continuous_abs.measurable.comp ((hqn_meas N).sub hq_meas)).aestronglyMeasurable).symm
  rwa [hint_eq] at hbound

end ScenarioSet

end ScheffeAndProposition1

end Papers.arxiv_2109_10612
