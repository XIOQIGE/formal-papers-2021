module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xinyue Pei, Yingyang Chen, Miaowen Wen, Hua Yu, Erdal Panayirci, H. Vincent Poor,
"Next-Generation Multiple Access Based on NOMA with Power Level Modulation",
arXiv:2107.12668 (v1), https://arxiv.org/abs/2107.12668.
Original paper copyright (c) 2021 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12668.AchievableRate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic

/-!
# Achievable Rate Bounds, Gibbs Nonnegativity, and High-SNR Limits for PS-NOMA

This module formalizes the relative-entropy bridges, Gibbs nonnegativity theorems, finite-alphabet
saturation upper bounds, high-SNR saturation limits ($N_0 \to 0^+$), and zero-channel baselines for
downlink power-selection non-orthogonal multiple access (PS-NOMA) from X. Pei, Y. Chen, M. Wen,
H. Yu, E. Panayirci, and H. V. Poor, *"Next-Generation Multiple Access Based on NOMA with Power
Level Modulation"*, `arXiv:2107.12668v1`, Section III-A and Section IV-B, under standard Lean
axioms.

Building on `Papers.arxiv_2107_12668.AchievableRate` and `TauCeti.boltzmannEntropy`, we connect
Lebesgue differential and relative entropies of positive densities on $\mathbb{C}$ to
`TauCeti.boltzmannEntropy`, prove Gibbs nonnegativity of all four mutual information functionals
$\mathrm{I}(s_B; y \mid \mathrm{PL})$, $\mathrm{I}(\mathrm{PL}; y)$,
$\mathrm{I}(s_B, \mathrm{PL}; y)$, and $\mathrm{I}(s_A; y_A \mid \mathrm{PL})$, establish the
Section IV-B finite-alphabet saturation ceilings ($\log_2(M_B)$, $\log_2(N)$ with $1$ bps/Hz at
$N = 2$, $\log_2(N M_B)$, and $\log_2(M_A)$), derive Gaussian scale-invariance
$\mathcal{N}_c(0, N_0) = (\sqrt{N_0}\,\cdot)_*\mathcal{N}_c(0, 1)$ together with exact high-SNR
limits as $N_0 \to 0^+$ via dominated convergence, and verify that all four achievable rates
vanish at zero channel gain ($h = 0$).

## Main declarations

* `Papers.arxiv_2107_12668.boltzmannEntropy_withDensity_eq_mul_integral_logb`,
  `Papers.arxiv_2107_12668.boltzmannEntropy_withDensity_eq_mul_integral_logb_div`,
  `Papers.arxiv_2107_12668.integral_mul_logb_div_nonneg`,
  `Papers.arxiv_2107_12668.miSymbolBGivenPL_nonneg`,
  `Papers.arxiv_2107_12668.miPL_nonneg`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_nonneg`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL_nonneg`:
  exact bridges connecting Lebesgue differential and relative entropies on $\mathbb{C}$ to
  `TauCeti.boltzmannEntropy`, together with Gibbs nonnegativity of all four mutual informations.
* `Papers.arxiv_2107_12668.miSymbolBGivenPL_le_logb_two`,
  `Papers.arxiv_2107_12668.miPL_le_logb_two`,
  `Papers.arxiv_2107_12668.miPL_two_le_one`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_le_logb_two`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL_le_logb_two`:
  finite-alphabet saturation upper bounds for all four achievable rate functionals.
* `Papers.arxiv_2107_12668.complexGaussian1D_zero_eq_map_sqrt_mul`,
  `Papers.arxiv_2107_12668.tendsto_miSymbolAGivenPL_nhdsGT_zero`,
  `Papers.arxiv_2107_12668.tendsto_miSymbolBGivenPL_nhdsGT_zero`,
  `Papers.arxiv_2107_12668.tendsto_miPL_nhdsGT_zero`,
  `Papers.arxiv_2107_12668.tendsto_miPL_two_nhdsGT_zero`,
  `Papers.arxiv_2107_12668.tendsto_miJointSymbolBPL_nhdsGT_zero`:
  scale invariance of $\mathcal{N}_c(0, N_0)$ and exact high-SNR saturation limits as
  $N_0 \to 0^+$.
* `Papers.arxiv_2107_12668.expKernelSumA_zero_channel`,
  `Papers.arxiv_2107_12668.expKernelSumAB_zero_channel`,
  `Papers.arxiv_2107_12668.expKernelSumABL_zero_channel`,
  `Papers.arxiv_2107_12668.expKernelSumSicA_zero_channel`,
  `Papers.arxiv_2107_12668.miSymbolBGivenPL_zero_channel`,
  `Papers.arxiv_2107_12668.miPL_zero_channel`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_zero_channel`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL_zero_channel`:
  exact vanishing of all four mutual information functionals at zero channel gain $h = 0$.

## Source correspondence

* Section III-A, Equations (13)–(14) and (20)–(25) nonnegativity (`xypei_noma_sm_jsac.tex`,
  lines 315–375):
  `Papers.arxiv_2107_12668.boltzmannEntropy_withDensity_eq_mul_integral_logb`,
  `Papers.arxiv_2107_12668.boltzmannEntropy_withDensity_eq_mul_integral_logb_div`,
  `Papers.arxiv_2107_12668.integral_mul_logb_div_nonneg`,
  `Papers.arxiv_2107_12668.miSymbolBGivenPL_nonneg`,
  `Papers.arxiv_2107_12668.miPL_nonneg`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_nonneg`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL_nonneg`.
* Section IV-B (`xypei_noma_sm_jsac.tex`, lines 768–781):
  `Papers.arxiv_2107_12668.miSymbolBGivenPL_le_logb_two`,
  `Papers.arxiv_2107_12668.miPL_le_logb_two`,
  `Papers.arxiv_2107_12668.miPL_two_le_one`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_le_logb_two`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL_le_logb_two`,
  `Papers.arxiv_2107_12668.tendsto_miSymbolAGivenPL_nhdsGT_zero`,
  `Papers.arxiv_2107_12668.tendsto_miSymbolBGivenPL_nhdsGT_zero`,
  `Papers.arxiv_2107_12668.tendsto_miPL_nhdsGT_zero`,
  `Papers.arxiv_2107_12668.tendsto_miPL_two_nhdsGT_zero`,
  `Papers.arxiv_2107_12668.tendsto_miJointSymbolBPL_nhdsGT_zero`,
  `Papers.arxiv_2107_12668.miSymbolBGivenPL_zero_channel`,
  `Papers.arxiv_2107_12668.miPL_zero_channel`,
  `Papers.arxiv_2107_12668.miJointSymbolBPL_zero_channel`,
  `Papers.arxiv_2107_12668.miSymbolAGivenPL_zero_channel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_12668

open MeasureTheory ProbabilityTheory Complex Filter Topology TauCeti InformationTheory
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal

/-! ### Boltzmann Relative-Entropy Bridge and Gibbs Nonnegativity -/

/-- Differential-entropy bridge to `TauCeti.boltzmannEntropy`: for any nonnegative measurable
density $p : \mathbb{C} \to \mathbb{R}$ such that $y \mapsto p(y)\log_2 p(y)$ is Lebesgue
integrable, the Boltzmann entropy of `volume.withDensity (ENNReal.ofReal ∘ p)` with respect to
Lebesgue measure on $\mathbb{C}$ equals $(\log 2)\int_{\mathbb{C}} p(y)\log_2 p(y)\,dy$. -/
theorem boltzmannEntropy_withDensity_eq_mul_integral_logb {p : ℂ → ℝ}
    (hp_meas : Measurable p) (hp_nn : ∀ y, 0 ≤ p y)
    (hp_int : Integrable (fun y : ℂ ↦ p y * Real.logb 2 (p y)) (volume : Measure ℂ)) :
    TauCeti.boltzmannEntropy (volume : Measure ℂ)
        ((volume : Measure ℂ).withDensity fun y ↦ ENNReal.ofReal (p y)) =
      ((Real.log 2 * ∫ y : ℂ, p y * Real.logb 2 (p y) : ℝ) : EReal) := by
  let f : ℂ → ℝ≥0 := fun y ↦ Real.toNNReal (p y)
  have hf_meas : Measurable f := hp_meas.real_toNNReal
  have hdens : (fun y : ℂ ↦ ENNReal.ofReal (p y)) = fun y ↦ (f y : ℝ≥0∞) := by
    funext y; rfl
  have hval (y : ℂ) : (f y : ℝ) * Real.log (f y : ℝ) =
      Real.log 2 * (p y * Real.logb 2 (p y)) := by
    simp only [f, Real.coe_toNNReal _ (hp_nn y), Real.logb]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    field_simp [hlog2]
  rw [hdens, TauCeti.boltzmannEntropy_withDensity hf_meas.aemeasurable]
  simp_rw [hval]
  rw [TauCeti.potentialEnergy_of_integrable (hp_int.const_mul (Real.log 2)), integral_const_mul]

/-- Relative-entropy bridge to `TauCeti.boltzmannEntropy`: for measurable Lebesgue densities
$p, q : \mathbb{C} \to \mathbb{R}$ with $p \ge 0$, $q > 0$, $q$ Lebesgue integrable, and
$y \mapsto p(y)\log_2(p(y)/q(y))$ Lebesgue integrable, the Boltzmann entropy of
`volume.withDensity (ENNReal.ofReal ∘ p)` relative to `volume.withDensity (ENNReal.ofReal ∘ q)`
equals $(\log 2)\int_{\mathbb{C}} p(y)\log_2(p(y)/q(y))\,dy$. -/
theorem boltzmannEntropy_withDensity_eq_mul_integral_logb_div {p q : ℂ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_nn : ∀ y, 0 ≤ p y) (hq_pos : ∀ y, 0 < q y)
    (hq_int : Integrable q (volume : Measure ℂ))
    (hkl_int : Integrable (fun y : ℂ ↦ p y * Real.logb 2 (p y / q y)) (volume : Measure ℂ)) :
    TauCeti.boltzmannEntropy
        ((volume : Measure ℂ).withDensity fun y ↦ ENNReal.ofReal (q y))
        ((volume : Measure ℂ).withDensity fun y ↦ ENNReal.ofReal (p y)) =
      ((Real.log 2 * ∫ y : ℂ, p y * Real.logb 2 (p y / q y) : ℝ) : EReal) := by
  let m : Measure ℂ := (volume : Measure ℂ).withDensity fun y ↦ ENNReal.ofReal (q y)
  have hq_fin : ∫⁻ y : ℂ, ENNReal.ofReal (q y) ≠ ∞ :=
    ((hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun y ↦ (hq_pos y).le)).mp hq_int.hasFiniteIntegral).ne
  have : IsFiniteMeasure m := isFiniteMeasure_withDensity hq_fin
  let r : ℂ → ℝ≥0 := fun y ↦ Real.toNNReal (p y / q y)
  have hr_meas : Measurable r := (hp_meas.div hq_meas).real_toNNReal
  have hmul : (fun y : ℂ ↦ ENNReal.ofReal (p y)) =
      (fun y : ℂ ↦ ENNReal.ofReal (q y)) * (fun y : ℂ ↦ (r y : ℝ≥0∞)) := by
    funext y
    dsimp [r]
    rw [← ENNReal.ofReal_coe_nnreal,
      Real.coe_toNNReal _ (div_nonneg (hp_nn y) (hq_pos y).le),
      ← ENNReal.ofReal_mul (hq_pos y).le, mul_div_cancel₀ _ (hq_pos y).ne']
  have hwd : (volume : Measure ℂ).withDensity (fun y ↦ ENNReal.ofReal (p y)) =
      m.withDensity (fun y ↦ (r y : ℝ≥0∞)) := by
    rw [hmul, MeasureTheory.withDensity_mul (volume : Measure ℂ)
      hq_meas.ennreal_ofReal hr_meas.coe_nnreal_ennreal]
  rw [hwd, TauCeti.boltzmannEntropy_withDensity (m := m) hr_meas.aemeasurable]
  have hlt : ∀ᵐ y : ℂ ∂(volume : Measure ℂ), ENNReal.ofReal (q y) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hsmul : (fun y : ℂ ↦ (ENNReal.ofReal (q y)).toReal • ((r y : ℝ) * Real.log (r y : ℝ))) =
      fun y : ℂ ↦ Real.log 2 * (p y * Real.logb 2 (p y / q y)) := by
    funext y
    have hdiv_nn : 0 ≤ p y / q y := div_nonneg (hp_nn y) (hq_pos y).le
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hq_pos y).le, Real.coe_toNNReal _ hdiv_nn, Real.logb]
    field_simp [(hq_pos y).ne', hlog2]
  have hint_m : Integrable (fun y : ℂ ↦ (r y : ℝ) * Real.log (r y : ℝ)) m := by
    rw [integrable_withDensity_iff_integrable_smul' hq_meas.ennreal_ofReal hlt, hsmul]
    exact hkl_int.const_mul (Real.log 2)
  rw [TauCeti.potentialEnergy_of_integrable hint_m,
    integral_withDensity_eq_integral_toReal_smul hq_meas.ennreal_ofReal hlt]
  simp_rw [funext_iff.mp hsmul]
  rw [integral_const_mul]

/-- Gibbs inequality for positive unit-integral Lebesgue densities on $\mathbb{C}$: if
$p, q : \mathbb{C} \to \mathbb{R}$ are strictly positive, Lebesgue integrable with unit integral,
and $y \mapsto p(y)\log_2(p(y)/q(y))$ is Lebesgue integrable, then
$0 \le \int_{\mathbb{C}} p(y)\log_2(p(y)/q(y))\,dy$. -/
theorem integral_mul_logb_div_nonneg {p q : ℂ → ℝ}
    (hp_pos : ∀ y, 0 < p y) (hq_pos : ∀ y, 0 < q y)
    (hp_int : Integrable p (volume : Measure ℂ)) (hq_int : Integrable q (volume : Measure ℂ))
    (hp_one : (∫ y : ℂ, p y) = 1) (hq_one : (∫ y : ℂ, q y) = 1)
    (hkl_int : Integrable (fun y : ℂ ↦ p y * Real.logb 2 (p y / q y)) (volume : Measure ℂ)) :
    0 ≤ ∫ y : ℂ, p y * Real.logb 2 (p y / q y) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpt (y : ℂ) : (Real.log 2)⁻¹ * (p y - q y) ≤ p y * Real.logb 2 (p y / q y) := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos y) (hp_pos y))
    have hinv : Real.log (q y / p y) = -Real.log (p y / q y) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    have hmul := mul_le_mul_of_nonneg_left (neg_le.mp hlog) (hp_pos y).le
    have hsub : p y * -(q y / p y - 1) = p y - q y := by
      field_simp [(hp_pos y).ne']; ring
    rw [hsub] at hmul
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hlog2.le)
    rwa [show (Real.log 2)⁻¹ * (p y * Real.log (p y / q y)) =
      p y * Real.logb 2 (p y / q y) by simp only [Real.logb]; ring] at hdiv
  have hmono := integral_mono ((hp_int.sub hq_int).const_mul (Real.log 2)⁻¹) hkl_int hpt
  simp only [Pi.sub_apply] at hmono
  rw [integral_const_mul, integral_sub hp_int hq_int, hp_one, hq_one, sub_self, mul_zero] at hmono
  exact hmono

/-- Gibbs nonnegativity $0 \le \mathrm{I}(s_B; y \mid \mathrm{PL})$ for $M_A > 0$ and $N_0 > 0$. -/
theorem miSymbolBGivenPL_nonneg {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hN0 : 0 < N0) :
    0 ≤ miSymbolBGivenPL (M_A := M_A) (M_B := M_B) pA h N0 := by
  rw [miSymbolBGivenPL_def, condDiffEntropyLevel_def, condDiffEntropySymbolLevel_def]
  have hlev (l : Fin N) :
      condDiffEntropyGivenLevel (M_A := M_A) (M_B := M_B) pA h N0 l =
        -(M_B : ℝ)⁻¹ * ∑ kB : Fin M_B,
          ∫ y : ℂ, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
            Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y) := by
    rw [condDiffEntropyGivenLevel_def]
    have heq (y : ℂ) : condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
          Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y) =
        (M_B : ℝ)⁻¹ * ∑ kB : Fin M_B, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
          Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y) := by
      rw [condLevelPDF_eq_avg_condLevelSymbolPDF, mul_assoc, Finset.sum_mul]
    simp_rw [heq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun kB _ ↦
      integrable_condLevelSymbolPDF_mul_of_shifted pA h hN0 kB l _ fun kA ↦
        integrable_logb_condLevelPDF_receivedSignal pA h hN0 kA kB l, neg_mul]
  simp_rw [hlev, condDiffEntropyGivenSymbolLevel_def, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hcomb :
      (N : ℝ)⁻¹ * (-(M_B : ℝ)⁻¹ * ∑ kB : Fin M_B, ∑ l : Fin N,
          ∫ y : ℂ, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
            Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y)) -
        ((N : ℝ) * (M_B : ℝ))⁻¹ * ∑ kB : Fin M_B, ∑ l : Fin N,
          -∫ y : ℂ, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
            Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y) =
      ((N : ℝ) * (M_B : ℝ))⁻¹ * ∑ kB : Fin M_B, ∑ l : Fin N,
        ((∫ y : ℂ, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
            Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y)) -
          (∫ y : ℂ, condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
            Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y))) := by
    simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_inv_rev]; ring
  rw [hcomb]
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun kB _ ↦ Finset.sum_nonneg fun l _ ↦ ?_)
  have hint_p := integrable_condLevelSymbolPDF_mul_logb (M_A := M_A) pA h hN0 kB l
  have hint_q := integrable_condLevelSymbolPDF_mul_of_shifted pA h hN0 kB l
    (fun y ↦ Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y))
    (fun kA ↦ integrable_logb_condLevelPDF_receivedSignal pA h hN0 kA kB l)
  have hkl_eq : (fun y : ℂ ↦ condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
        Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y /
          condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y)) =
      fun y : ℂ ↦ condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
          Real.logb 2 (condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y) -
        condLevelSymbolPDF (M_A := M_A) pA h N0 kB l y *
          Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y) := by
    funext y
    rw [Real.logb_div (condLevelSymbolPDF_pos hMA hN0 kB l y).ne'
      (condLevelPDF_pos hMA kB.pos hN0 l y).ne', mul_sub]
  rw [← integral_sub hint_p hint_q, ← hkl_eq]
  exact integral_mul_logb_div_nonneg (condLevelSymbolPDF_pos hMA hN0 kB l)
    (condLevelPDF_pos hMA kB.pos hN0 l) (integrable_condLevelSymbolPDF pA h hN0 kB l)
    (integrable_condLevelPDF pA h hN0 l) (integral_condLevelSymbolPDF pA h hMA hN0 kB l)
    (integral_condLevelPDF pA h hMA kB.pos hN0 l) (hkl_eq.symm ▸ hint_p.sub hint_q)

/-- Gibbs nonnegativity $0 \le \mathrm{I}(\mathrm{PL}; y)$ for $M_A > 0$, $M_B > 0$, and
$N_0 > 0$. -/
theorem miPL_nonneg {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN0 : 0 < N0) :
    0 ≤ miPL (M_A := M_A) (M_B := M_B) pA h N0 := by
  rw [miPL_def, marginalDiffEntropy_def, condDiffEntropyLevel_def]
  have hmarg :
      (∫ y : ℂ, marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y *
          Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y)) =
        (N : ℝ)⁻¹ * ∑ l : Fin N,
          ∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
            Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y) := by
    have heq (y : ℂ) : marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y *
          Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y) =
        (N : ℝ)⁻¹ * ∑ l : Fin N, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
          Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y) := by
      rw [marginalOutputPDF_eq_avg_condLevelPDF, mul_assoc, Finset.sum_mul]
    simp_rw [heq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun l _ ↦
      integrable_condLevelPDF_mul_of_shifted pA h hN0 l _ fun kA kB ↦
        integrable_logb_marginalOutputPDF_receivedSignal pA h hN0 kA kB l]
  rw [hmarg]
  simp_rw [condDiffEntropyGivenLevel_def]
  have hcomb :
      -((N : ℝ)⁻¹ * ∑ l : Fin N,
          ∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
            Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y)) -
        (N : ℝ)⁻¹ * ∑ l : Fin N,
          -∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
            Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y) =
      (N : ℝ)⁻¹ * ∑ l : Fin N,
        ((∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
            Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y)) -
          (∫ y : ℂ, condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
            Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y))) := by
    simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib]; ring
  rw [hcomb]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ ↦ ?_)
  have hint_p := integrable_condLevelPDF_mul_logb (M_A := M_A) (M_B := M_B) pA h hN0 l
  have hint_q := integrable_condLevelPDF_mul_of_shifted pA h hN0 l
    (fun y ↦ Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y))
    (fun kA kB ↦ integrable_logb_marginalOutputPDF_receivedSignal pA h hN0 kA kB l)
  have hkl_eq : (fun y : ℂ ↦ condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
        Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y /
          marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y)) =
      fun y : ℂ ↦ condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
          Real.logb 2 (condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y) -
        condLevelPDF (M_A := M_A) (M_B := M_B) pA h N0 l y *
          Real.logb 2 (marginalOutputPDF (M_A := M_A) (M_B := M_B) pA h N0 y) := by
    funext y
    rw [Real.logb_div (condLevelPDF_pos hMA hMB hN0 l y).ne'
      (marginalOutputPDF_pos hMA hMB l.pos hN0 y).ne', mul_sub]
  rw [← integral_sub hint_p hint_q, ← hkl_eq]
  exact integral_mul_logb_div_nonneg (condLevelPDF_pos hMA hMB hN0 l)
    (marginalOutputPDF_pos hMA hMB l.pos hN0) (integrable_condLevelPDF pA h hN0 l)
    (integrable_marginalOutputPDF pA h hN0) (integral_condLevelPDF pA h hMA hMB hN0 l)
    (integral_marginalOutputPDF pA h hMA hMB l.pos hN0) (hkl_eq.symm ▸ hint_p.sub hint_q)

/-- Gibbs nonnegativity $0 \le \mathrm{I}(s_B, \mathrm{PL}; y)$ for $M_A > 0$, $M_B > 0$, and
$N_0 > 0$. -/
theorem miJointSymbolBPL_nonneg {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN0 : 0 < N0) :
    0 ≤ miJointSymbolBPL (M_A := M_A) (M_B := M_B) pA h N0 := by
  rw [miJointSymbolBPL_eq_add]
  exact add_nonneg (miSymbolBGivenPL_nonneg pA h hMA hN0) (miPL_nonneg pA h hMA hMB hN0)

/-- Gibbs nonnegativity $0 \le \mathrm{I}(s_A; y_A \mid \mathrm{PL})$ for $N_0 > 0$. -/
theorem miSymbolAGivenPL_nonneg {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hN0 : 0 < N0) :
    0 ≤ miSymbolAGivenPL (M_A := M_A) pA hA N0 := by
  rw [miSymbolAGivenPL_def, sicCondDiffEntropyLevel_def, sicCondDiffEntropySymbolLevel_def]
  have hlev (l : Fin N) :
      sicCondDiffEntropyGivenLevel (M_A := M_A) pA hA N0 l =
        -(M_A : ℝ)⁻¹ * ∑ kA : Fin M_A,
          ∫ y : ℂ, sicAwgnConditionalPDF pA hA N0 kA l y *
            Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y) := by
    rw [sicCondDiffEntropyGivenLevel_def]
    have heq (y : ℂ) : sicCondLevelPDF (M_A := M_A) pA hA N0 l y *
          Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y) =
        (M_A : ℝ)⁻¹ * ∑ kA : Fin M_A, sicAwgnConditionalPDF pA hA N0 kA l y *
          Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y) := by
      rw [sicCondLevelPDF_def, mul_assoc, Finset.sum_mul]
    have hint (kA : Fin M_A) :
        Integrable (fun y : ℂ ↦ sicAwgnConditionalPDF pA hA N0 kA l y *
          Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y)) (volume : Measure ℂ) := by
      simp_rw [sicAwgnConditionalPDF_def]
      exact (integrable_complexGaussianDensity_mul_iff
        (hA * alphaA pA l * (pamPoint M_A kA : ℂ)) hN0 _).mpr
        (integrable_logb_sicCondLevelPDF_shifted pA hA hN0 kA l)
    simp_rw [heq]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun kA _ ↦ hint kA, neg_mul]
  simp_rw [hlev, sicCondDiffEntropyGivenSymbolLevel_def, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have hcomb :
      (N : ℝ)⁻¹ * (-(M_A : ℝ)⁻¹ * ∑ kA : Fin M_A, ∑ l : Fin N,
          ∫ y : ℂ, sicAwgnConditionalPDF pA hA N0 kA l y *
            Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y)) -
        ((N : ℝ) * (M_A : ℝ))⁻¹ * ∑ kA : Fin M_A, ∑ l : Fin N,
          -∫ y : ℂ, sicAwgnConditionalPDF pA hA N0 kA l y *
            Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l y) =
      ((N : ℝ) * (M_A : ℝ))⁻¹ * ∑ kA : Fin M_A, ∑ l : Fin N,
        ((∫ y : ℂ, sicAwgnConditionalPDF pA hA N0 kA l y *
            Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l y)) -
          (∫ y : ℂ, sicAwgnConditionalPDF pA hA N0 kA l y *
            Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y))) := by
    simp only [Finset.sum_neg_distrib, Finset.sum_sub_distrib, mul_inv_rev]; ring
  rw [hcomb]
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun kA _ ↦ Finset.sum_nonneg fun l _ ↦ ?_)
  have hint_p : Integrable (fun y : ℂ ↦ sicAwgnConditionalPDF pA hA N0 kA l y *
      Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l y)) (volume : Measure ℂ) := by
    simp_rw [sicAwgnConditionalPDF_def]
    exact (integrable_complexGaussianDensity_mul_iff
      (hA * alphaA pA l * (pamPoint M_A kA : ℂ)) hN0 _).mpr
      (by simpa only [← sicAwgnConditionalPDF_def] using
        integrable_logb_sicAwgnConditionalPDF_shifted pA hA hN0 kA l)
  have hint_q : Integrable (fun y : ℂ ↦ sicAwgnConditionalPDF pA hA N0 kA l y *
      Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y)) (volume : Measure ℂ) := by
    simp_rw [sicAwgnConditionalPDF_def]
    exact (integrable_complexGaussianDensity_mul_iff
      (hA * alphaA pA l * (pamPoint M_A kA : ℂ)) hN0 _).mpr
      (integrable_logb_sicCondLevelPDF_shifted pA hA hN0 kA l)
  have hkl_eq : (fun y : ℂ ↦ sicAwgnConditionalPDF pA hA N0 kA l y *
        Real.logb 2
          (sicAwgnConditionalPDF pA hA N0 kA l y / sicCondLevelPDF (M_A := M_A) pA hA N0 l y)) =
      fun y : ℂ ↦ sicAwgnConditionalPDF pA hA N0 kA l y *
          Real.logb 2 (sicAwgnConditionalPDF pA hA N0 kA l y) -
        sicAwgnConditionalPDF pA hA N0 kA l y *
          Real.logb 2 (sicCondLevelPDF (M_A := M_A) pA hA N0 l y) := by
    funext y
    rw [Real.logb_div (sicAwgnConditionalPDF_pos hN0 kA l y).ne'
      (sicCondLevelPDF_pos kA.pos hN0 l y).ne', mul_sub]
  rw [← integral_sub hint_p hint_q, ← hkl_eq]
  exact integral_mul_logb_div_nonneg (sicAwgnConditionalPDF_pos hN0 kA l)
    (sicCondLevelPDF_pos kA.pos hN0 l) (integrable_sicAwgnConditionalPDF pA hA hN0 kA l)
    (integrable_sicCondLevelPDF pA hA hN0 l) (integral_sicAwgnConditionalPDF pA hA hN0 kA l)
    (integral_sicCondLevelPDF pA hA kA.pos hN0 l) (hkl_eq.symm ▸ hint_p.sub hint_q)

/-! ### Finite-Alphabet Saturation Upper Bounds, High-SNR Limits, and Zero-Channel Baselines -/

/-- Finite-alphabet saturation upper bound $\mathrm{I}(s_B; y \mid \mathrm{PL}) \le \log_2(M_B)$
for $M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$. -/
theorem miSymbolBGivenPL_le_logb_two {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    miSymbolBGivenPL (M_A := M_A) (M_B := M_B) pA h N0 ≤ Real.logb 2 (M_B : ℝ) := by
  rw [miSymbolBGivenPL_eq pA h hMA hMB hN hN0, sub_le_self_iff]
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun kA _ ↦ Finset.sum_nonneg fun kB _ ↦ Finset.sum_nonneg fun l _ ↦
      integral_nonneg fun n ↦ Real.logb_nonneg one_lt_two
        (one_le_expKernelSumAB_div_expKernelSumA pA h N0 kA kB l n))

/-- Finite-alphabet saturation upper bound $\mathrm{I}(\mathrm{PL}; y) \le \log_2(N)$ for
$M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$. -/
theorem miPL_le_logb_two {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    miPL (M_A := M_A) (M_B := M_B) pA h N0 ≤ Real.logb 2 (N : ℝ) := by
  rw [miPL_eq pA h hMA hMB hN hN0]
  refine add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
  refine Finset.sum_nonpos fun kA _ ↦ Finset.sum_nonpos fun kB _ ↦ Finset.sum_nonpos fun l _ ↦ ?_
  rw [← neg_nonneg, ← integral_neg]
  refine integral_nonneg fun n ↦ ?_
  simp only [Pi.zero_apply, neg_nonneg]
  exact Real.logb_nonpos one_lt_two
    (expKernelSumAB_div_expKernelSumABL_pos pA h N0 kA kB l n).le
    (expKernelSumAB_div_expKernelSumABL_le_one pA h N0 kA kB l n)

/-- For $N = 2$ power levels with $M_A > 0$, $M_B > 0$, and $N_0 > 0$, the power-level mutual
information $\mathrm{I}(\mathrm{PL}; y)$ is bounded above by $1$ bit per channel use. -/
theorem miPL_two_le_one {M_A M_B : ℕ} (pA : Fin 2 → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN0 : 0 < N0) :
    miPL (M_A := M_A) (M_B := M_B) pA h N0 ≤ 1 := by
  have hle := miPL_le_logb_two pA h hMA hMB (by decide) hN0
  have hlog : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    push_cast; exact Real.logb_self_eq_one one_lt_two
  linarith

/-- Finite-alphabet saturation upper bound $\mathrm{I}(s_B, \mathrm{PL}; y) \le \log_2(N M_B)$ for
$M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$. -/
theorem miJointSymbolBPL_le_logb_two {N M_A M_B : ℕ} (pA : Fin N → ℝ) (h : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    miJointSymbolBPL (M_A := M_A) (M_B := M_B) pA h N0 ≤
      Real.logb 2 ((N : ℝ) * (M_B : ℝ)) := by
  rw [miJointSymbolBPL_eq_add,
    Real.logb_mul (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr hMB.ne')]
  linarith [miSymbolBGivenPL_le_logb_two pA h hMA hMB hN hN0,
    miPL_le_logb_two pA h hMA hMB hN hN0]

/-- Finite-alphabet saturation upper bound $\mathrm{I}(s_A; y_A \mid \mathrm{PL}) \le \log_2(M_A)$
for $M_A > 0$, $N > 0$, and $N_0 > 0$. -/
theorem miSymbolAGivenPL_le_logb_two {N M_A : ℕ} (pA : Fin N → ℝ) (hA : ℂ) {N0 : ℝ}
    (hMA : 0 < M_A) (hN : 0 < N) (hN0 : 0 < N0) :
    miSymbolAGivenPL (M_A := M_A) pA hA N0 ≤ Real.logb 2 (M_A : ℝ) := by
  rw [miSymbolAGivenPL_eq pA hA hMA hN hN0, sub_le_self_iff]
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun kA _ ↦ Finset.sum_nonneg fun l _ ↦
      integral_nonneg fun nA ↦ Real.logb_nonneg one_lt_two
        (one_le_expKernelSumSicA_div pA hA N0 kA l nA))

/-- Scale-invariance representation of the centered complex Gaussian measure: for $N_0 \ge 0$,
$\mathcal{N}_c(0, N_0)$ is the pushforward of $\mathcal{N}_c(0, 1)$ under
$z \mapsto \sqrt{N_0}\,z$. -/
theorem complexGaussian1D_zero_eq_map_sqrt_mul {N0 : ℝ} (hN0 : 0 ≤ N0) :
    complexGaussian1D 0 N0 =
      (complexGaussian1D 0 1).map (fun z : ℂ ↦ (Real.sqrt N0 : ℂ) * z) := by
  rw [map_const_mul_complexGaussian1D (Real.sqrt N0 : ℂ) 0 zero_le_one]
  simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hN0]

private lemma tendsto_integral_logb_expSum_div_nhdsGT_zero {ι : Type*} [Fintype ι]
    (i₀ : ι) (δ : ι → ℂ) (hδ₀ : δ i₀ = 0) (hδ_ne : ∀ i, i ≠ i₀ → δ i ≠ 0) :
    Tendsto
      (fun N0 : ℝ ↦
        ∫ n, Real.logb 2
          ((∑ i : ι, Real.exp (-‖δ i + n‖ ^ 2 / N0)) / Real.exp (-‖n‖ ^ 2 / N0))
          ∂complexGaussian1D 0 N0)
      (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → ℂ → ℝ := fun N0 z ↦
    Real.logb 2 ((∑ i : ι, Real.exp (-‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0)) /
      Real.exp (-‖z‖ ^ 2))
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨i₀⟩)
  have hnorm_sq_mul {N0 : ℝ} (hN0 : 0 < N0) (z : ℂ) :
      -‖(Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0 = -‖z‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hN0.le]
    field_simp [hN0.ne']
  have hratio_lb {N0 : ℝ} (hN0 : 0 < N0) (z : ℂ) :
      1 ≤ (∑ i : ι, Real.exp (-‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0)) /
        Real.exp (-‖z‖ ^ 2) := by
    rw [one_le_div (Real.exp_pos _)]
    have hi₀ := Finset.single_le_sum
      (f := fun i : ι ↦ Real.exp (-‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i₀)
    simpa only [hδ₀, zero_add, hnorm_sq_mul hN0 z] using hi₀
  have hF_cont {N0 : ℝ} (hN0 : 0 < N0) : Continuous (F N0) := by
    simp only [F, Real.logb]
    refine (Real.continuousOn_log.comp_continuous ?_ fun z ↦
      (lt_of_lt_of_le zero_lt_one (hratio_lb hN0 z)).ne').div_const _
    exact (by fun_prop : Continuous fun z : ℂ ↦
        ∑ i : ι, Real.exp (-‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0)).div (by fun_prop)
      fun _ ↦ Real.exp_ne_zero _
  have htransfer :
      (fun N0 : ℝ ↦
        ∫ n, Real.logb 2
          ((∑ i : ι, Real.exp (-‖δ i + n‖ ^ 2 / N0)) / Real.exp (-‖n‖ ^ 2 / N0))
          ∂complexGaussian1D 0 N0) =ᶠ[𝓝[>] 0]
      fun N0 : ℝ ↦ ∫ z, F N0 z ∂complexGaussian1D 0 1 := by
    filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
    have hcont_orig : Continuous (fun n : ℂ ↦ Real.logb 2
        ((∑ i : ι, Real.exp (-‖δ i + n‖ ^ 2 / N0)) / Real.exp (-‖n‖ ^ 2 / N0))) := by
      simp only [Real.logb]
      refine (Real.continuousOn_log.comp_continuous ?_ fun n ↦ ?_).div_const _
      · exact (by fun_prop : Continuous fun n : ℂ ↦
            ∑ i : ι, Real.exp (-‖δ i + n‖ ^ 2 / N0)).div (by fun_prop)
          fun _ ↦ Real.exp_ne_zero _
      · refine (div_pos (lt_of_lt_of_le (Real.exp_pos (-‖n‖ ^ 2 / N0)) ?_) (Real.exp_pos _)).ne'
        have hi₀ := Finset.single_le_sum
          (f := fun i : ι ↦ Real.exp (-‖δ i + n‖ ^ 2 / N0))
          (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ i₀)
        simpa only [hδ₀, zero_add] using hi₀
    rw [complexGaussian1D_zero_eq_map_sqrt_mul hN0.le,
      integral_map (by fun_prop) hcont_orig.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [F]
    rw [hnorm_sq_mul hN0 z]
  refine Tendsto.congr' htransfer.symm ?_
  let bound : ℂ → ℝ := fun z ↦ Real.logb 2 (Fintype.card ι : ℝ) + ‖z‖ ^ 2 / Real.log 2
  have hbound_int : Integrable bound (complexGaussian1D 0 1) :=
    (integrable_const _).add ((integrable_norm_sq_complexGaussian1D 0 1).div_const _)
  have hzero_int : (0 : ℝ) = ∫ _z : ℂ, (0 : ℝ) ∂complexGaussian1D 0 1 := by simp
  conv_rhs => rw [hzero_int]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    (eventually_nhdsWithin_of_forall fun N0 (hN0 : 0 < N0) ↦ (hF_cont hN0).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun N0 (hN0 : 0 < N0) ↦
      Filter.Eventually.of_forall fun z ↦ ?_)
    hbound_int (Filter.Eventually.of_forall fun z ↦ ?_)
  · have hnn : 0 ≤ F N0 z := Real.logb_nonneg one_lt_two (hratio_lb hN0 z)
    rw [Real.norm_of_nonneg hnn]
    have hsum_le :
        (∑ i : ι, Real.exp (-‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0)) ≤ (Fintype.card ι : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hN0.le)).trans_eq (by simp)
    have hr_le :
        (∑ i : ι, Real.exp (-‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0)) / Real.exp (-‖z‖ ^ 2) ≤
          (Fintype.card ι : ℝ) * Real.exp (‖z‖ ^ 2) := by
      calc
        (∑ i : ι, Real.exp (-‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0)) / Real.exp (-‖z‖ ^ 2)
          ≤ (Fintype.card ι : ℝ) / Real.exp (-‖z‖ ^ 2) :=
            div_le_div_of_nonneg_right hsum_le (Real.exp_pos (-‖z‖ ^ 2)).le
        _ = (Fintype.card ι : ℝ) * Real.exp (‖z‖ ^ 2) := by
            rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    have hlog := Real.logb_le_logb_of_le one_lt_two
      (lt_of_lt_of_le zero_lt_one (hratio_lb hN0 z)) hr_le
    have hexp_log : Real.logb 2 (Real.exp (‖z‖ ^ 2)) = ‖z‖ ^ 2 / Real.log 2 := by
      rw [Real.logb, Real.log_exp]
    rw [Real.logb_mul hcard_pos.ne' (Real.exp_ne_zero _), hexp_log] at hlog
    exact hlog
  · classical
    have hsum_lim :
        Tendsto (fun N0 : ℝ ↦
          (∑ i : ι, Real.exp (-‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0)) / Real.exp (-‖z‖ ^ 2))
          (𝓝[>] 0) (𝓝 (∑ i : ι, if i = i₀ then (1 : ℝ) else 0)) := by
      have hrewrite :
          (fun N0 : ℝ ↦
            (∑ i : ι, Real.exp (-‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0)) /
              Real.exp (-‖z‖ ^ 2)) =
          fun N0 : ℝ ↦
            ∑ i : ι, Real.exp (‖z‖ ^ 2 - ‖δ i + (Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0) := by
        funext N0
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.exp_sub]; congr 1; ring
      rw [hrewrite]
      refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        simp only [↓reduceIte]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
        rw [hδ₀, zero_add]
        have hsq : ‖(Real.sqrt N0 : ℂ) * z‖ ^ 2 / N0 = ‖z‖ ^ 2 := by
          have := hnorm_sq_mul hN0 z
          rw [neg_div] at this
          linarith
        rw [hsq, sub_self, Real.exp_zero]
      · simp only [hi, ↓reduceIte]
        have hδ_pos : 0 < ‖δ i‖ ^ 2 / 2 := by
          have := norm_pos_iff.mpr (hδ_ne i hi); positivity
        have hupper_lim :
            Tendsto (fun N0 : ℝ ↦ Real.exp (2 * ‖z‖ ^ 2 - (‖δ i‖ ^ 2 / 2) * N0⁻¹))
              (𝓝[>] 0) (𝓝 0) := by
          have hexp_eq :
              (fun N0 : ℝ ↦ Real.exp (2 * ‖z‖ ^ 2 - (‖δ i‖ ^ 2 / 2) * N0⁻¹)) =
                fun N0 : ℝ ↦
                  Real.exp (2 * ‖z‖ ^ 2) * Real.exp (-((‖δ i‖ ^ 2 / 2) * N0⁻¹)) := by
            funext N0; rw [Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
          rw [hexp_eq]
          have hatBot :
              Tendsto (fun N0 : ℝ ↦ -((‖δ i‖ ^ 2 / 2) * N0⁻¹)) (𝓝[>] 0) atBot :=
            tendsto_neg_atTop_atBot.comp
              (Filter.Tendsto.const_mul_atTop hδ_pos tendsto_inv_nhdsGT_zero)
          simpa using (Real.tendsto_exp_atBot.comp hatBot).const_mul (Real.exp (2 * ‖z‖ ^ 2))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
          (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _) ?_
        filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
        refine Real.exp_le_exp.mpr ?_
        let v : ℂ := (Real.sqrt N0 : ℂ) * z
        have hv : ‖v‖ ^ 2 = N0 * ‖z‖ ^ 2 := by
          simp only [v, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, Real.sq_sqrt hN0.le]
        have htri : ‖δ i‖ ≤ ‖δ i + v‖ + ‖v‖ := by simpa using norm_sub_le (δ i + v) v
        have hsq1 : ‖δ i‖ ^ 2 ≤ 2 * ‖δ i + v‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
          have := pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith [sq_nonneg (‖δ i + v‖ - ‖v‖)]
        have hdiv : (‖δ i‖ ^ 2 - 2 * (N0 * ‖z‖ ^ 2)) / (2 * N0) ≤ ‖δ i + v‖ ^ 2 / N0 := by
          rw [hv] at hsq1
          rw [div_le_div_iff₀ (by positivity) hN0]
          nlinarith
        have hsplit : (‖δ i‖ ^ 2 - 2 * (N0 * ‖z‖ ^ 2)) / (2 * N0) =
            (‖δ i‖ ^ 2 / 2) * N0⁻¹ - ‖z‖ ^ 2 := by
          field_simp [hN0.ne']
        rw [hsplit] at hdiv
        linarith
    have hsum_eq : (∑ i : ι, if i = i₀ then (1 : ℝ) else 0) = 1 := by simp
    rw [hsum_eq] at hsum_lim
    have hlog_cont : ContinuousAt (Real.logb 2) 1 := by
      unfold Real.logb
      exact (Real.continuousAt_log one_ne_zero).div_const _
    simpa [F, Function.comp_def, Real.logb_one] using hlog_cont.tendsto.comp hsum_lim

/-- High-SNR saturation limit for near user $U_A$: when $h_A \ne 0$, $M_A \ge 2$, $N > 0$, and
$p_A(l) > 0$ for every power level $l$, the post-SIC achievable rate
$\mathrm{I}(s_A; y_A \mid \mathrm{PL})$ converges to $\log_2(M_A)$ as $N_0 \to 0^+$. -/
theorem tendsto_miSymbolAGivenPL_nhdsGT_zero {N M_A : ℕ} {pA : Fin N → ℝ} {hA : ℂ}
    (hhA : hA ≠ 0) (hMA : 2 ≤ M_A) (hN : 0 < N) (hp : ∀ l, 0 < pA l) :
    Tendsto (fun N0 : ℝ ↦ miSymbolAGivenPL (M_A := M_A) pA hA N0)
      (𝓝[>] 0) (𝓝 (Real.logb 2 (M_A : ℝ))) := by
  have hMA_pos : 0 < M_A := by omega
  have heq : (fun N0 : ℝ ↦ miSymbolAGivenPL (M_A := M_A) pA hA N0) =ᶠ[𝓝[>] 0]
      fun N0 : ℝ ↦ Real.logb 2 (M_A : ℝ) -
        ((M_A : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ l : Fin N,
            ∫ nA, Real.logb 2 (expKernelSumSicA pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0))
              ∂complexGaussian1D 0 N0 := by
    filter_upwards [self_mem_nhdsWithin] with N0 hN0
    exact miSymbolAGivenPL_eq pA hA hMA_pos hN hN0
  refine Tendsto.congr' heq.symm ?_
  suffices hsum :
      Tendsto (fun N0 : ℝ ↦ ∑ kA : Fin M_A, ∑ l : Fin N,
        ∫ nA, Real.logb 2 (expKernelSumSicA pA hA N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0))
          ∂complexGaussian1D 0 N0) (𝓝[>] 0) (𝓝 0) by
    simpa using tendsto_const_nhds.sub (hsum.const_mul (((M_A : ℝ) * (N : ℝ))⁻¹))
  conv_rhs => rw [show (0 : ℝ) = ∑ _kA : Fin M_A, ∑ _l : Fin N, (0 : ℝ) by simp]
  refine tendsto_finsetSum Finset.univ fun kA _ ↦
    tendsto_finsetSum Finset.univ fun l _ ↦ by
      have halpha : alphaA pA l ≠ 0 := fun hzero ↦
        (Real.sqrt_pos.mpr (hp l)).ne' ((norm_alphaA pA l).symm.trans (by simp [hzero]))
      simpa only [expKernelSumSicA_def] using
        tendsto_integral_logb_expSum_div_nhdsGT_zero kA
          (fun iA : Fin M_A ↦ hA * alphaA pA l * ((pamPoint M_A kA : ℂ) - (pamPoint M_A iA : ℂ)))
          (by simp)
          (fun iA hiA ↦ mul_ne_zero (mul_ne_zero hhA halpha) (sub_ne_zero.mpr fun heq ↦
            hiA ((strictMono_pamPoint hMA).injective (Complex.ofReal_inj.mp heq)).symm))

private lemma tendsto_integral_logb_expKernelSumA_div_nhdsGT_zero {N M_A M_B : ℕ}
    {pA : Fin N → ℝ} {h : ℂ} (hh : h ≠ 0)
    (hinj : Function.Injective
      (fun x : Fin M_A × Fin M_B × Fin N ↦ superimposedSymbol pA x.1 x.2.1 x.2.2))
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Tendsto (fun N0 : ℝ ↦
      ∫ n, Real.logb 2 (expKernelSumA pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0))
        ∂complexGaussian1D 0 N0) (𝓝[>] 0) (𝓝 0) := by
  simpa only [expKernelSumA_def] using
    tendsto_integral_logb_expSum_div_nhdsGT_zero kA
      (fun iA : Fin M_A ↦ h * superimposedSymbol pA kA kB l - h * superimposedSymbol pA iA kB l)
      (by simp)
      (fun iA hiA ↦ by
        rw [← mul_sub]
        exact mul_ne_zero hh (sub_ne_zero.mpr fun heq ↦
          hiA (congrArg Prod.fst (@hinj (kA, kB, l) (iA, kB, l) heq)).symm))

private lemma tendsto_integral_logb_expKernelSumAB_div_nhdsGT_zero {N M_A M_B : ℕ}
    {pA : Fin N → ℝ} {h : ℂ} (hh : h ≠ 0)
    (hinj : Function.Injective
      (fun x : Fin M_A × Fin M_B × Fin N ↦ superimposedSymbol pA x.1 x.2.1 x.2.2))
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Tendsto (fun N0 : ℝ ↦
      ∫ n, Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0))
        ∂complexGaussian1D 0 N0) (𝓝[>] 0) (𝓝 0) := by
  have hsum_eq (N0 : ℝ) (n : ℂ) :
      expKernelSumAB pA h N0 kA kB l n =
        ∑ p : Fin M_A × Fin M_B, Real.exp
          (-‖(h * superimposedSymbol pA kA kB l - h * superimposedSymbol pA p.1 p.2 l) +
            n‖ ^ 2 / N0) := by
    rw [expKernelSumAB_def, ← Fintype.sum_prod_type']
  simp_rw [hsum_eq]
  exact tendsto_integral_logb_expSum_div_nhdsGT_zero (kA, kB)
    (fun p : Fin M_A × Fin M_B ↦
      h * superimposedSymbol pA kA kB l - h * superimposedSymbol pA p.1 p.2 l)
    (by simp)
    (fun p hp ↦ by
      rw [← mul_sub]
      exact mul_ne_zero hh (sub_ne_zero.mpr fun heq ↦ by
        have hinj_eq := @hinj (kA, kB, l) (p.1, p.2, l) heq
        exact hp (Prod.ext (congrArg Prod.fst hinj_eq).symm
          (congrArg (Prod.fst ∘ Prod.snd) hinj_eq).symm)))

private lemma tendsto_integral_logb_expKernelSumABL_div_nhdsGT_zero {N M_A M_B : ℕ}
    {pA : Fin N → ℝ} {h : ℂ} (hh : h ≠ 0)
    (hinj : Function.Injective
      (fun x : Fin M_A × Fin M_B × Fin N ↦ superimposedSymbol pA x.1 x.2.1 x.2.2))
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    Tendsto (fun N0 : ℝ ↦
      ∫ n, Real.logb 2 (expKernelSumABL pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0))
        ∂complexGaussian1D 0 N0) (𝓝[>] 0) (𝓝 0) := by
  have hsum_eq (N0 : ℝ) (n : ℂ) :
      expKernelSumABL pA h N0 kA kB l n =
        ∑ x : Fin M_A × Fin M_B × Fin N, Real.exp
          (-‖(h * superimposedSymbol pA kA kB l - h * superimposedSymbol pA x.1 x.2.1 x.2.2) +
            n‖ ^ 2 / N0) := by
    rw [expKernelSumABL_def]
    calc
      ∑ iA : Fin M_A, ∑ iB : Fin M_B, ∑ ll : Fin N,
          Real.exp (-‖h * superimposedSymbol pA kA kB l -
            h * superimposedSymbol pA iA iB ll + n‖ ^ 2 / N0)
        = ∑ iA : Fin M_A, ∑ p : Fin M_B × Fin N,
            Real.exp (-‖h * superimposedSymbol pA kA kB l -
              h * superimposedSymbol pA iA p.1 p.2 + n‖ ^ 2 / N0) :=
          Finset.sum_congr rfl fun iA _ ↦
            (Fintype.sum_prod_type' fun iB ll ↦ Real.exp (-‖h * superimposedSymbol pA kA kB l -
              h * superimposedSymbol pA iA iB ll + n‖ ^ 2 / N0)).symm
      _ = ∑ x : Fin M_A × Fin M_B × Fin N, Real.exp
            (-‖(h * superimposedSymbol pA kA kB l - h * superimposedSymbol pA x.1 x.2.1 x.2.2) +
              n‖ ^ 2 / N0) :=
          (Fintype.sum_prod_type' fun iA (p : Fin M_B × Fin N) ↦
            Real.exp (-‖h * superimposedSymbol pA kA kB l -
              h * superimposedSymbol pA iA p.1 p.2 + n‖ ^ 2 / N0)).symm
  simp_rw [hsum_eq]
  exact tendsto_integral_logb_expSum_div_nhdsGT_zero (kA, kB, l)
    (fun x : Fin M_A × Fin M_B × Fin N ↦
      h * superimposedSymbol pA kA kB l - h * superimposedSymbol pA x.1 x.2.1 x.2.2)
    (by simp)
    (fun x hx ↦ by
      rw [← mul_sub]
      exact mul_ne_zero hh (sub_ne_zero.mpr fun heq ↦ hx (@hinj (kA, kB, l) x heq).symm))

/-- High-SNR saturation limit for $\mathrm{I}(s_B; y \mid \mathrm{PL})$: when $h \ne 0$,
$M_A > 0$, $M_B > 0$, $N > 0$, and the superimposed constellation map
$(k_A, k_B, l) \mapsto s_C(k_A, k_B, l)$ is injective, $\mathrm{I}(s_B; y \mid \mathrm{PL})$
converges to $\log_2(M_B)$ as $N_0 \to 0^+$. -/
theorem tendsto_miSymbolBGivenPL_nhdsGT_zero {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ}
    (hh : h ≠ 0) (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N)
    (hinj : Function.Injective
      (fun x : Fin M_A × Fin M_B × Fin N ↦ superimposedSymbol pA x.1 x.2.1 x.2.2)) :
    Tendsto (fun N0 : ℝ ↦ miSymbolBGivenPL (M_A := M_A) (M_B := M_B) pA h N0)
      (𝓝[>] 0) (𝓝 (Real.logb 2 (M_B : ℝ))) := by
  have heq : (fun N0 : ℝ ↦ miSymbolBGivenPL (M_A := M_A) (M_B := M_B) pA h N0) =ᶠ[𝓝[>] 0]
      fun N0 : ℝ ↦ Real.logb 2 (M_B : ℝ) -
        ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
            ∫ n, Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n)
              ∂complexGaussian1D 0 N0 := by
    filter_upwards [self_mem_nhdsWithin] with N0 hN0
    exact miSymbolBGivenPL_eq pA h hMA hMB hN hN0
  refine Tendsto.congr' heq.symm ?_
  suffices hsum :
      Tendsto (fun N0 : ℝ ↦ ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
        ∫ n, Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n)
          ∂complexGaussian1D 0 N0) (𝓝[>] 0) (𝓝 0) by
    simpa using tendsto_const_nhds.sub (hsum.const_mul (((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹))
  conv_rhs => rw [show (0 : ℝ) = ∑ _kA : Fin M_A, ∑ _kB : Fin M_B, ∑ _l : Fin N, (0 : ℝ) by simp]
  refine tendsto_finsetSum Finset.univ fun kA _ ↦
    tendsto_finsetSum Finset.univ fun kB _ ↦
      tendsto_finsetSum Finset.univ fun l _ ↦ by
        have hsplit :
            (fun N0 : ℝ ↦
              ∫ n, Real.logb 2
                (expKernelSumAB pA h N0 kA kB l n / expKernelSumA pA h N0 kA kB l n)
                ∂complexGaussian1D 0 N0) =ᶠ[𝓝[>] 0]
            fun N0 : ℝ ↦
              (∫ n, Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0))
                  ∂complexGaussian1D 0 N0) -
                (∫ n, Real.logb 2 (expKernelSumA pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0))
                  ∂complexGaussian1D 0 N0) := by
          filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
          have hintA : Integrable
              (fun n ↦ Real.logb 2 (expKernelSumA pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0)))
              (complexGaussian1D 0 N0) :=
            integrable_logb_one_le_div_exp (Nat.cast_pos.mpr kA.pos)
              (continuous_expKernelSumA pA h N0 kA kB l) (by fun_prop)
              (expKernelSumA_le_cast pA h hN0.le kA kB l) (fun _ ↦ le_rfl)
              (fun n ↦ (one_le_div (Real.exp_pos _)).mpr
                (exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l n))
          have hintAB : Integrable
              (fun n ↦ Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0)))
              (complexGaussian1D 0 N0) :=
            integrable_logb_one_le_div_exp
              (mul_pos (Nat.cast_pos.mpr kA.pos) (Nat.cast_pos.mpr kB.pos))
              (continuous_expKernelSumAB pA h N0 kA kB l) (by fun_prop)
              (expKernelSumAB_le_cast pA h hN0.le kA kB l) (fun _ ↦ le_rfl)
              (fun n ↦ (one_le_div (Real.exp_pos _)).mpr
                ((exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l n).trans
                  (expKernelSumA_le_expKernelSumAB pA h N0 kA kB l n)))
          rw [← integral_sub hintAB hintA]
          refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
          dsimp only
          rw [Real.logb_div (expKernelSumAB_pos pA h N0 kA kB l n).ne'
              (expKernelSumA_pos pA h N0 kA kB l n).ne',
            Real.logb_div (expKernelSumAB_pos pA h N0 kA kB l n).ne' (Real.exp_ne_zero _),
            Real.logb_div (expKernelSumA_pos pA h N0 kA kB l n).ne' (Real.exp_ne_zero _)]
          ring
        refine Tendsto.congr' hsplit.symm ?_
        simpa using (tendsto_integral_logb_expKernelSumAB_div_nhdsGT_zero hh hinj kA kB l).sub
          (tendsto_integral_logb_expKernelSumA_div_nhdsGT_zero hh hinj kA kB l)

/-- High-SNR saturation limit for $\mathrm{I}(\mathrm{PL}; y)$: when $h \ne 0$, $M_A > 0$,
$M_B > 0$, $N > 0$, and the superimposed constellation map
$(k_A, k_B, l) \mapsto s_C(k_A, k_B, l)$ is injective, $\mathrm{I}(\mathrm{PL}; y)$ converges to
$\log_2(N)$ as $N_0 \to 0^+$. -/
theorem tendsto_miPL_nhdsGT_zero {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ}
    (hh : h ≠ 0) (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N)
    (hinj : Function.Injective
      (fun x : Fin M_A × Fin M_B × Fin N ↦ superimposedSymbol pA x.1 x.2.1 x.2.2)) :
    Tendsto (fun N0 : ℝ ↦ miPL (M_A := M_A) (M_B := M_B) pA h N0)
      (𝓝[>] 0) (𝓝 (Real.logb 2 (N : ℝ))) := by
  have heq : (fun N0 : ℝ ↦ miPL (M_A := M_A) (M_B := M_B) pA h N0) =ᶠ[𝓝[>] 0]
      fun N0 : ℝ ↦ Real.logb 2 (N : ℝ) +
        ((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹ *
          ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
            ∫ n, Real.logb 2
              (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n)
              ∂complexGaussian1D 0 N0 := by
    filter_upwards [self_mem_nhdsWithin] with N0 hN0
    exact miPL_eq pA h hMA hMB hN hN0
  refine Tendsto.congr' heq.symm ?_
  suffices hsum :
      Tendsto (fun N0 : ℝ ↦ ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N,
        ∫ n, Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n)
          ∂complexGaussian1D 0 N0) (𝓝[>] 0) (𝓝 0) by
    simpa using tendsto_const_nhds.add (hsum.const_mul (((M_A : ℝ) * (M_B : ℝ) * (N : ℝ))⁻¹))
  conv_rhs => rw [show (0 : ℝ) = ∑ _kA : Fin M_A, ∑ _kB : Fin M_B, ∑ _l : Fin N, (0 : ℝ) by simp]
  refine tendsto_finsetSum Finset.univ fun kA _ ↦
    tendsto_finsetSum Finset.univ fun kB _ ↦
      tendsto_finsetSum Finset.univ fun l _ ↦ by
        have hsplit :
            (fun N0 : ℝ ↦
              ∫ n, Real.logb 2
                (expKernelSumAB pA h N0 kA kB l n / expKernelSumABL pA h N0 kA kB l n)
                ∂complexGaussian1D 0 N0) =ᶠ[𝓝[>] 0]
            fun N0 : ℝ ↦
              (∫ n, Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0))
                  ∂complexGaussian1D 0 N0) -
                (∫ n, Real.logb 2 (expKernelSumABL pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0))
                  ∂complexGaussian1D 0 N0) := by
          filter_upwards [self_mem_nhdsWithin] with N0 (hN0 : 0 < N0)
          have hintAB : Integrable
              (fun n ↦ Real.logb 2 (expKernelSumAB pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0)))
              (complexGaussian1D 0 N0) :=
            integrable_logb_one_le_div_exp
              (mul_pos (Nat.cast_pos.mpr kA.pos) (Nat.cast_pos.mpr kB.pos))
              (continuous_expKernelSumAB pA h N0 kA kB l) (by fun_prop)
              (expKernelSumAB_le_cast pA h hN0.le kA kB l) (fun _ ↦ le_rfl)
              (fun n ↦ (one_le_div (Real.exp_pos _)).mpr
                ((exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l n).trans
                  (expKernelSumA_le_expKernelSumAB pA h N0 kA kB l n)))
          have hintABL : Integrable
              (fun n ↦ Real.logb 2 (expKernelSumABL pA h N0 kA kB l n / Real.exp (-‖n‖ ^ 2 / N0)))
              (complexGaussian1D 0 N0) :=
            integrable_logb_one_le_div_exp
              (mul_pos (mul_pos (Nat.cast_pos.mpr kA.pos) (Nat.cast_pos.mpr kB.pos))
                (Nat.cast_pos.mpr l.pos))
              (continuous_expKernelSumABL pA h N0 kA kB l) (by fun_prop)
              (expKernelSumABL_le_cast pA h hN0.le kA kB l) (fun _ ↦ le_rfl)
              (fun n ↦ (one_le_div (Real.exp_pos _)).mpr
                (((exp_neg_norm_sq_le_expKernelSumA pA h N0 kA kB l n).trans
                  (expKernelSumA_le_expKernelSumAB pA h N0 kA kB l n)).trans
                  (expKernelSumAB_le_expKernelSumABL pA h N0 kA kB l n)))
          rw [← integral_sub hintAB hintABL]
          refine integral_congr_ae (Filter.Eventually.of_forall fun n ↦ ?_)
          dsimp only
          rw [Real.logb_div (expKernelSumAB_pos pA h N0 kA kB l n).ne'
              (expKernelSumABL_pos pA h N0 kA kB l n).ne',
            Real.logb_div (expKernelSumAB_pos pA h N0 kA kB l n).ne' (Real.exp_ne_zero _),
            Real.logb_div (expKernelSumABL_pos pA h N0 kA kB l n).ne' (Real.exp_ne_zero _)]
          ring
        refine Tendsto.congr' hsplit.symm ?_
        simpa using (tendsto_integral_logb_expKernelSumAB_div_nhdsGT_zero hh hinj kA kB l).sub
          (tendsto_integral_logb_expKernelSumABL_div_nhdsGT_zero hh hinj kA kB l)

/-- For $N = 2$ power levels with $h \ne 0$, $M_A > 0$, $M_B > 0$, and injective superimposed
constellation, $\mathrm{I}(\mathrm{PL}; y)$ converges to $1$ bit per channel use as
$N_0 \to 0^+$. -/
theorem tendsto_miPL_two_nhdsGT_zero {M_A M_B : ℕ} {pA : Fin 2 → ℝ} {h : ℂ}
    (hh : h ≠ 0) (hMA : 0 < M_A) (hMB : 0 < M_B)
    (hinj : Function.Injective
      (fun x : Fin M_A × Fin M_B × Fin 2 ↦ superimposedSymbol pA x.1 x.2.1 x.2.2)) :
    Tendsto (fun N0 : ℝ ↦ miPL (M_A := M_A) (M_B := M_B) pA h N0) (𝓝[>] 0) (𝓝 1) := by
  have hlog : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    push_cast; exact Real.logb_self_eq_one one_lt_two
  simpa only [hlog] using tendsto_miPL_nhdsGT_zero hh hMA hMB (by decide) hinj

/-- High-SNR saturation limit for $\mathrm{I}(s_B, \mathrm{PL}; y)$: when $h \ne 0$, $M_A > 0$,
$M_B > 0$, $N > 0$, and the superimposed constellation map
$(k_A, k_B, l) \mapsto s_C(k_A, k_B, l)$ is injective, $\mathrm{I}(s_B, \mathrm{PL}; y)$ converges
to $\log_2(N M_B)$ as $N_0 \to 0^+$. -/
theorem tendsto_miJointSymbolBPL_nhdsGT_zero {N M_A M_B : ℕ} {pA : Fin N → ℝ} {h : ℂ}
    (hh : h ≠ 0) (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N)
    (hinj : Function.Injective
      (fun x : Fin M_A × Fin M_B × Fin N ↦ superimposedSymbol pA x.1 x.2.1 x.2.2)) :
    Tendsto (fun N0 : ℝ ↦ miJointSymbolBPL (M_A := M_A) (M_B := M_B) pA h N0)
      (𝓝[>] 0) (𝓝 (Real.logb 2 ((N : ℝ) * (M_B : ℝ)))) := by
  simp_rw [miJointSymbolBPL_eq_add]
  have hadd := (tendsto_miSymbolBGivenPL_nhdsGT_zero hh hMA hMB hN hinj).add
    (tendsto_miPL_nhdsGT_zero hh hMA hMB hN hinj)
  have hlog : Real.logb 2 (M_B : ℝ) + Real.logb 2 (N : ℝ) =
      Real.logb 2 ((N : ℝ) * (M_B : ℝ)) := by
    rw [Real.logb_mul (Nat.cast_ne_zero.mpr hN.ne') (Nat.cast_ne_zero.mpr hMB.ne'), add_comm]
  rwa [hlog] at hadd

/-- At zero channel gain $h = 0$, `expKernelSumA` reduces to $M_A \exp(-|n|^2 / N_0)$. -/
@[simp]
theorem expKernelSumA_zero_channel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumA pA 0 N0 kA kB l n = (M_A : ℝ) * Real.exp (-‖n‖ ^ 2 / N0) := by
  simp [expKernelSumA_def]

/-- At zero channel gain $h = 0$, `expKernelSumAB` reduces to $M_A M_B \exp(-|n|^2 / N_0)$. -/
@[simp]
theorem expKernelSumAB_zero_channel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumAB pA 0 N0 kA kB l n = (M_A : ℝ) * (M_B : ℝ) * Real.exp (-‖n‖ ^ 2 / N0) := by
  simp [expKernelSumAB_def, mul_assoc]

/-- At zero channel gain $h = 0$, `expKernelSumABL` reduces to $M_A M_B N \exp(-|n|^2 / N_0)$. -/
@[simp]
theorem expKernelSumABL_zero_channel {N M_A M_B : ℕ} (pA : Fin N → ℝ) (N0 : ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
    expKernelSumABL pA 0 N0 kA kB l n =
      (M_A : ℝ) * (M_B : ℝ) * (N : ℝ) * Real.exp (-‖n‖ ^ 2 / N0) := by
  simp [expKernelSumABL_def, mul_assoc]

/-- At zero channel gain $h_A = 0$, `expKernelSumSicA` reduces to $M_A \exp(-|n_A|^2 / N_0)$. -/
@[simp]
theorem expKernelSumSicA_zero_channel {N M_A : ℕ} (pA : Fin N → ℝ) (N0 : ℝ)
    (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
    expKernelSumSicA pA 0 N0 kA l nA = (M_A : ℝ) * Real.exp (-‖nA‖ ^ 2 / N0) := by
  simp [expKernelSumSicA_def]

/-- At zero channel gain $h = 0$ with $M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$, the
conditional mutual information $\mathrm{I}(s_B; y \mid \mathrm{PL})$ vanishes. -/
theorem miSymbolBGivenPL_zero_channel {N M_A M_B : ℕ} (pA : Fin N → ℝ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    miSymbolBGivenPL (M_A := M_A) (M_B := M_B) pA 0 N0 = 0 := by
  rw [miSymbolBGivenPL_eq pA 0 hMA hMB hN hN0]
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMA.ne'
  have hMB0 : (M_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMB.ne'
  have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hratio (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
      expKernelSumAB pA 0 N0 kA kB l n / expKernelSumA pA 0 N0 kA kB l n = (M_B : ℝ) := by
    rw [expKernelSumAB_zero_channel, expKernelSumA_zero_channel]
    have hexp : Real.exp (-‖n‖ ^ 2 / N0) ≠ 0 := Real.exp_ne_zero _
    field_simp [hMA0, hexp]
  simp only [hratio, integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMA0, hMB0, hN0']
  ring

/-- At zero channel gain $h = 0$ with $M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$, the
power-level mutual information $\mathrm{I}(\mathrm{PL}; y)$ vanishes. -/
theorem miPL_zero_channel {N M_A M_B : ℕ} (pA : Fin N → ℝ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    miPL (M_A := M_A) (M_B := M_B) pA 0 N0 = 0 := by
  rw [miPL_eq pA 0 hMA hMB hN hN0]
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMA.ne'
  have hMB0 : (M_B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMB.ne'
  have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hratio (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) (n : ℂ) :
      expKernelSumAB pA 0 N0 kA kB l n / expKernelSumABL pA 0 N0 kA kB l n = (N : ℝ)⁻¹ := by
    rw [expKernelSumAB_zero_channel, expKernelSumABL_zero_channel]
    have hexp : Real.exp (-‖n‖ ^ 2 / N0) ≠ 0 := Real.exp_ne_zero _
    field_simp [hMA0, hMB0, hN0', hexp]
  simp only [hratio, Real.logb_inv, integral_const, probReal_univ, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMA0, hMB0, hN0']
  ring

/-- At zero channel gain $h = 0$ with $M_A > 0$, $M_B > 0$, $N > 0$, and $N_0 > 0$, the joint
mutual information $\mathrm{I}(s_B, \mathrm{PL}; y)$ vanishes. -/
theorem miJointSymbolBPL_zero_channel {N M_A M_B : ℕ} (pA : Fin N → ℝ) {N0 : ℝ}
    (hMA : 0 < M_A) (hMB : 0 < M_B) (hN : 0 < N) (hN0 : 0 < N0) :
    miJointSymbolBPL (M_A := M_A) (M_B := M_B) pA 0 N0 = 0 := by
  rw [miJointSymbolBPL_eq_add, miSymbolBGivenPL_zero_channel pA hMA hMB hN hN0,
    miPL_zero_channel pA hMA hMB hN hN0, add_zero]

/-- At zero channel gain $h_A = 0$ with $M_A > 0$, $N > 0$, and $N_0 > 0$, the near-user post-SIC
achievable rate $\mathrm{I}(s_A; y_A \mid \mathrm{PL})$ vanishes. -/
theorem miSymbolAGivenPL_zero_channel {N M_A : ℕ} (pA : Fin N → ℝ) {N0 : ℝ}
    (hMA : 0 < M_A) (hN : 0 < N) (hN0 : 0 < N0) :
    miSymbolAGivenPL (M_A := M_A) pA 0 N0 = 0 := by
  rw [miSymbolAGivenPL_eq pA 0 hMA hN hN0]
  have hMA0 : (M_A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hMA.ne'
  have hN0' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hratio (kA : Fin M_A) (l : Fin N) (nA : ℂ) :
      expKernelSumSicA pA 0 N0 kA l nA / Real.exp (-‖nA‖ ^ 2 / N0) = (M_A : ℝ) := by
    rw [expKernelSumSicA_zero_channel]
    exact mul_div_cancel_right₀ (M_A : ℝ) (Real.exp_ne_zero _)
  simp only [hratio, integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMA0, hN0']
  ring

end Papers.arxiv_2107_12668
