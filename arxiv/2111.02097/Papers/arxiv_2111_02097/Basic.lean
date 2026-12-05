module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Lauber Bonomo, Arnab Pal, Shlomi
   Reuveni, "Mitigating long queues and waiting times with service resetting", arXiv:2111.02097
   (v1), https://arxiv.org/abs/2111.02097, DOI: https://doi.org/10.1093/pnasnexus/pgac070.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.PollaczekKhinchin
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Moments.Variance

/-!
# Coefficient of Variation and $M/G/1$ Queue Preliminaries

This module formalizes the foundational observables and $M/G/1$ queueing identities of Section 2
of Bonomo, Pal, and Reuveni (`arXiv:2111.02097v1`), built on the canonical survival function
`ProbabilityTheory.survivalFun` and tail-integral expectation
`ProbabilityTheory.integral_survivalFun_Ioi_zero_eq_integral` from
`PaperLib.Statistics.Survival.Defs`:

1. **Squared coefficient of variation**: `coeffVarSq μ = Var[id; μ] / (∫ x, x ∂μ) ^ 2` and the
   second-moment decomposition $\mathbb{E}[S^2] = \langle S \rangle^2 (CV^2 + 1)$.
2. **Pollaczek–Khinchin mean queue length and waiting time**: `mg1MeanQueueLength lam μS` via
   Little's law $\langle N \rangle = \lambda \langle T \rangle$, the exact Pollaczek–Khinchin
   expressions in terms of $\rho = \lambda \langle S \rangle$ and $CV^2$, strict monotonicity in
   $\rho \in [0, 1)$ and $CV^2$, divergence as $\rho \to 1^-$, and comparison against the
   $M/M/1$ benchmark ($CV = 1$) across the regimes $CV < 1$ and $CV > 1$.

## Main declarations

* `Papers.arxiv_2111_02097.coeffVarSq`: squared coefficient of variation
  $CV^2 = \mathrm{Var}(Z) / \langle Z \rangle^2$.
* `Papers.arxiv_2111_02097.mg1MeanQueueLength`: stationary mean number of jobs
  $\langle N \rangle = \lambda \langle T \rangle$ in an $M/G/1$ queue.
* `Papers.arxiv_2111_02097.mg1MeanQueueLength_eq_pollaczekKhinchin`: Pollaczek–Khinchin mean
  queue length formula in terms of $\rho$ and $CV^2$.
* `Papers.arxiv_2111_02097.mg1MeanResponseTime_eq_pollaczekKhinchin`: Pollaczek–Khinchin mean
  sojourn/waiting time formula in terms of $\mu = 1 / \langle S \rangle$, $\rho$, and $CV^2$.
* `Papers.arxiv_2111_02097.pkQueueLengthFn_strictMono_rho`,
  `Papers.arxiv_2111_02097.tendsto_pkQueueLengthFn_atTop_one`,
  `Papers.arxiv_2111_02097.pkQueueLengthFn_strictMono_coeffVarSq`,
  `Papers.arxiv_2111_02097.mg1MeanQueueLength_lt_mm1_of_coeffVarSq_lt_one`,
  `Papers.arxiv_2111_02097.mm1_lt_mg1MeanQueueLength_of_one_lt_coeffVarSq`.

## Source correspondence

Corresponds to Section 2 (``, Eqs. `\eqref{PK-1}`, `\eqref{PK-2}`) of
`arXivSubmission.tex` (`arXiv:2111.02097v1`), reusing
`ProbabilityTheory.survivalFun` and `ProbabilityTheory.integral_survivalFun_Ioi_zero_eq_integral`
for Section 1 (`arXivSubmission.tex:192`) and Appendix A (`\eqref{integral formula}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Papers.arxiv_2111_02097

/-! ### 1. Squared Coefficient of Variation -/

/-- The squared coefficient of variation $CV^2 = \mathrm{Var}(Z) / \langle Z \rangle^2$ of a
real-valued law `μ`. -/
def coeffVarSq (μ : Measure ℝ) : ℝ :=
  Var[id; μ] / (∫ x, x ∂μ) ^ 2

/-- Definitional unfolding of `coeffVarSq`. -/
lemma coeffVarSq_def (μ : Measure ℝ) :
    coeffVarSq μ = Var[id; μ] / (∫ x, x ∂μ) ^ 2 := rfl

/-- The squared coefficient of variation is always nonnegative. -/
lemma coeffVarSq_nonneg (μ : Measure ℝ) : 0 ≤ coeffVarSq μ :=
  div_nonneg (variance_nonneg id μ) (sq_nonneg _)

/-- **Second-moment decomposition**: for a probability measure `μ` with finite second moment and
nonzero mean $\langle S \rangle \neq 0$,
$\mathbb{E}[S^2] = \langle S \rangle^2 (CV^2 + 1)$. -/
theorem integral_sq_eq_sq_mul_coeffVarSq_add_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ ≠ 0) :
    ∫ x, x ^ 2 ∂μ = (∫ x, x ∂μ) ^ 2 * (coeffVarSq μ + 1) := by
  have hvar : Var[id; μ] = (∫ x, x ^ 2 ∂μ) - (∫ x, x ∂μ) ^ 2 := variance_eq_sub h2
  rw [coeffVarSq_def, hvar]
  have hsq : (∫ x, x ∂μ) ^ 2 ≠ 0 := pow_ne_zero 2 hmean
  field_simp [hsq]
  ring

/-! ### 2. Pollaczek–Khinchin Mean Queue Length and Waiting Time -/

/-- The stationary mean number of jobs $\langle N \rangle = \lambda \langle T \rangle$ in an
$M/G/1$ queue with arrival rate `lam` and service-time distribution `μS` (by Little's law). -/
def mg1MeanQueueLength (lam : ℝ) (μS : Measure ℝ) : ℝ :=
  lam * mg1MeanResponseTime lam μS

/-- Definitional unfolding of `mg1MeanQueueLength`. -/
lemma mg1MeanQueueLength_def (lam : ℝ) (μS : Measure ℝ) :
    mg1MeanQueueLength lam μS = lam * mg1MeanResponseTime lam μS := rfl

/-- **Little's law for the stationary $M/G/1$ queue**: under subcritical traffic intensity
$\rho < 1$, nonnegative service times, and $S \in L^2(\mu_S)$, the stationary mean sojourn time
$\int w\,\pi_W(\mathrm{d}w) + \int s\,\mu_S(\mathrm{d}s)$ multiplied by $\lambda$ equals
`mg1MeanQueueLength lam μS`. -/
theorem mg1MeanQueueLength_eq_littles_law {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hsupp : μS (Set.Iio 0) = 0) {lam : ℝ} (hlam : 0 < lam) (hS2 : MemLp id 2 μS)
    (hrho : mg1TrafficIntensity lam μS < 1) :
    lam * ((∫ w, w ∂(mg1StationaryWait lam μS)) + (∫ s, s ∂μS)) =
      mg1MeanQueueLength lam μS := by
  rw [integral_id_add_mg1StationaryWait hsupp hlam hS2 hrho, mg1MeanQueueLength_def]

/-- **Pollaczek–Khinchin mean queue length formula (Eq. `\eqref{PK-1}`, first form)**:
$\langle N \rangle = \rho + \frac{\rho^2}{2(1-\rho)}(CV^2 + 1)$, where
$\rho = \lambda \langle S \rangle$ and $CV^2 = \mathrm{Var}(S) / \langle S \rangle^2$. -/
theorem mg1MeanQueueLength_eq_pollaczekKhinchin_add {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : ∫ s, s ∂μS ≠ 0) (lam : ℝ) :
    mg1MeanQueueLength lam μS =
      mg1TrafficIntensity lam μS +
        (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) *
          (coeffVarSq μS + 1) := by
  rw [mg1MeanQueueLength_def, mg1MeanResponseTime_def, mg1MeanWaitFormula_def,
    mg1TrafficIntensity_def, integral_sq_eq_sq_mul_coeffVarSq_add_one hS2 hmean]
  ring

/-- **Pollaczek–Khinchin mean queue length formula (Eq. `\eqref{PK-1}`, canonical form)**:
$\langle N \rangle = \frac{\rho}{1-\rho} + \frac{\rho^2}{2(1-\rho)}(CV^2 - 1)$. -/
theorem mg1MeanQueueLength_eq_pollaczekKhinchin {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : ∫ s, s ∂μS ≠ 0) {lam : ℝ}
    (hrho1 : mg1TrafficIntensity lam μS ≠ 1) :
    mg1MeanQueueLength lam μS =
      mg1TrafficIntensity lam μS / (1 - mg1TrafficIntensity lam μS) +
        (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) *
          (coeffVarSq μS - 1) := by
  rw [mg1MeanQueueLength_eq_pollaczekKhinchin_add hS2 hmean lam]
  have hne : 1 - mg1TrafficIntensity lam μS ≠ 0 := sub_ne_zero.mpr hrho1.symm
  field_simp [hne]
  ring

/-- **Pollaczek–Khinchin mean waiting/sojourn time formula (Eq. `\eqref{PK-2}`)**:
with service rate $\mu = 1 / \langle S \rangle$,
$\langle T \rangle = \frac{1/\mu}{1-\rho} + \frac{\rho/\mu}{2(1-\rho)}(CV^2 - 1)$. -/
theorem mg1MeanResponseTime_eq_pollaczekKhinchin {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : ∫ s, s ∂μS ≠ 0) {lam : ℝ}
    (hrho1 : mg1TrafficIntensity lam μS ≠ 1) :
    mg1MeanResponseTime lam μS =
      (1 / (1 / ∫ s, s ∂μS)) / (1 - mg1TrafficIntensity lam μS) +
        (mg1TrafficIntensity lam μS / (1 / ∫ s, s ∂μS)) /
          (2 * (1 - mg1TrafficIntensity lam μS)) * (coeffVarSq μS - 1) := by
  rw [mg1MeanResponseTime_def, mg1MeanWaitFormula_def, mg1TrafficIntensity_def,
    integral_sq_eq_sq_mul_coeffVarSq_add_one hS2 hmean]
  have hne : 1 - lam * ∫ s, s ∂μS ≠ 0 := sub_ne_zero.mpr hrho1.symm
  simp only [one_div, inv_inv]
  field_simp [hne]
  ring

/-! ### 3. Monotonicity and Fluctuation Regimes of the Pollaczek–Khinchin Formula -/

/-- The Pollaczek–Khinchin mean queue length function
$N_{\mathrm{PK}}(\rho, cv^2) = \frac{\rho}{1 - \rho} + \frac{\rho^2}{2(1 - \rho)}(cv^2 - 1)$. -/
def pkQueueLengthFn (rho cvSq : ℝ) : ℝ :=
  rho / (1 - rho) + rho ^ 2 / (2 * (1 - rho)) * (cvSq - 1)

/-- Definitional unfolding of `pkQueueLengthFn`. -/
lemma pkQueueLengthFn_def (rho cvSq : ℝ) :
    pkQueueLengthFn rho cvSq = rho / (1 - rho) + rho ^ 2 / (2 * (1 - rho)) * (cvSq - 1) := rfl

/-- `pkQueueLengthFn` matches `mg1MeanQueueLength` for any service law with finite second moment
and nonzero mean. -/
theorem mg1MeanQueueLength_eq_pkQueueLengthFn {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : ∫ s, s ∂μS ≠ 0) {lam : ℝ}
    (hrho1 : mg1TrafficIntensity lam μS ≠ 1) :
    mg1MeanQueueLength lam μS = pkQueueLengthFn (mg1TrafficIntensity lam μS) (coeffVarSq μS) :=
  mg1MeanQueueLength_eq_pollaczekKhinchin hS2 hmean hrho1

/-- **Strict monotonicity in traffic intensity $\rho \in [0, 1)$**: for fixed $cv^2 \ge 0$,
$N_{\mathrm{PK}}(\rho, cv^2)$ is strictly increasing on $[0, 1)$. -/
theorem pkQueueLengthFn_strictMono_rho {cvSq : ℝ} (hcv : 0 ≤ cvSq) :
    StrictMonoOn (fun rho ↦ pkQueueLengthFn rho cvSq) (Set.Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  dsimp only
  have h1 : 0 < 1 - r₁ := sub_pos.mpr hr₁.2
  have h2 : 0 < 1 - r₂ := sub_pos.mpr hr₂.2
  rw [pkQueueLengthFn_def, pkQueueLengthFn_def]
  have hdiff :
      (r₂ / (1 - r₂) + r₂ ^ 2 / (2 * (1 - r₂)) * (cvSq - 1)) -
        (r₁ / (1 - r₁) + r₁ ^ 2 / (2 * (1 - r₁)) * (cvSq - 1)) =
      (r₂ - r₁) * (2 + (cvSq - 1) * (r₁ + r₂ - r₁ * r₂)) /
        (2 * (1 - r₁) * (1 - r₂)) := by
    field_simp [h1.ne', h2.ne']
    ring
  rw [← sub_pos, hdiff]
  have hr12_nonneg : 0 ≤ r₁ + r₂ - r₁ * r₂ := by nlinarith [hr₁.1, hr₂.1, hr₁.2, hr₂.2]
  have hr12_le_one : r₁ + r₂ - r₁ * r₂ ≤ 1 := by nlinarith [hr₁.1, hr₂.1, hr₁.2, hr₂.2]
  have hfactor : 0 < 2 + (cvSq - 1) * (r₁ + r₂ - r₁ * r₂) := by
    have : 2 + (cvSq - 1) * (r₁ + r₂ - r₁ * r₂) =
        (2 - (r₁ + r₂ - r₁ * r₂)) + cvSq * (r₁ + r₂ - r₁ * r₂) := by ring
    rw [this]
    have hmul : 0 ≤ cvSq * (r₁ + r₂ - r₁ * r₂) := mul_nonneg hcv hr12_nonneg
    linarith
  exact div_pos (mul_pos (sub_pos.mpr hlt) hfactor) (by positivity)

/-- **Heavy-traffic blowup ($\rho \to 1^-$)**: for any $cv^2 \ge 0$,
$N_{\mathrm{PK}}(\rho, cv^2) \to +\infty$ as $\rho \to 1^-$. -/
theorem tendsto_pkQueueLengthFn_atTop_one {cvSq : ℝ} (hcv : 0 ≤ cvSq) :
    Tendsto (fun rho ↦ pkQueueLengthFn rho cvSq) (𝓝[<] 1) atTop := by
  rw [tendsto_atTop]
  intro B
  have hsub : Tendsto (fun rho : ℝ ↦ 1 - rho) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous (fun rho : ℝ ↦ 1 - rho) := continuous_const.sub continuous_id
      have h0 : (1 : ℝ) - 1 = 0 := sub_self 1
      rw [← h0]
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with rho hrho
      exact sub_pos.mpr hrho
  have hinv : Tendsto (fun rho : ℝ ↦ (1 - rho)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hlower : ∀ᶠ rho in 𝓝[<] 1, (1 / 2 : ℝ) * (1 - rho)⁻¹ - 1 ≤ pkQueueLengthFn rho cvSq := by
    have hev0 : ∀ᶠ rho in 𝓝[<] 1, (0 : ℝ) < rho :=
      (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).eventually
        (Ioi_mem_nhds zero_lt_one)
    filter_upwards [eventually_mem_nhdsWithin, hev0] with rho hrho1 hrho0
    have h1 : 0 < 1 - rho := sub_pos.mpr hrho1
    rw [pkQueueLengthFn_def]
    have hid :
        rho / (1 - rho) + rho ^ 2 / (2 * (1 - rho)) * (cvSq - 1) -
          ((1 / 2 : ℝ) * (1 - rho)⁻¹ - 1) =
        (1 - rho ^ 2 + cvSq * rho ^ 2) / (2 * (1 - rho)) := by
      field_simp [h1.ne']
      ring
    rw [← sub_nonneg, hid]
    have hsq : rho ^ 2 ≤ 1 := by nlinarith [hrho0.le, hrho1.le]
    exact div_nonneg (by positivity) (by positivity)
  have hbound : ∀ᶠ rho in 𝓝[<] 1, B ≤ (1 / 2 : ℝ) * (1 - rho)⁻¹ - 1 := by
    have hlim : Tendsto (fun rho : ℝ ↦ (1 / 2 : ℝ) * (1 - rho)⁻¹ - 1) (𝓝[<] 1) atTop := by
      simpa [sub_eq_add_neg] using
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hinv |>.atTop_add
          (tendsto_const_nhds (x := (-1 : ℝ)))
    exact (tendsto_atTop.mp hlim) B
  filter_upwards [hlower, hbound] with rho hl hb
  exact hb.trans hl

/-- **Strict monotonicity in $CV^2$**: for $\rho \in (0, 1)$, $N_{\mathrm{PK}}(\rho, cv^2)$ is
strictly increasing in $cv^2$. -/
theorem pkQueueLengthFn_strictMono_coeffVarSq {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    StrictMono (fun cvSq ↦ pkQueueLengthFn rho cvSq) := by
  intro c₁ c₂ hlt
  dsimp only
  rw [pkQueueLengthFn_def, pkQueueLengthFn_def]
  have h1 : 0 < 1 - rho := sub_pos.mpr hrho1
  have hcoeff : 0 < rho ^ 2 / (2 * (1 - rho)) := by positivity
  linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hlt 1) hcoeff]

/-- **Low-variability regime ($CV < 1$, i.e. $CV^2 < 1$)**: when $0 < \rho < 1$ and $CV^2 < 1$,
the mean queue length is strictly smaller than the $M/M/1$ value $\frac{\rho}{1 - \rho}$. -/
theorem mg1MeanQueueLength_lt_mm1_of_coeffVarSq_lt_one {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : ∫ s, s ∂μS ≠ 0) {lam : ℝ}
    (hrho0 : 0 < mg1TrafficIntensity lam μS) (hrho1 : mg1TrafficIntensity lam μS < 1)
    (hcv : coeffVarSq μS < 1) :
    mg1MeanQueueLength lam μS <
      mg1TrafficIntensity lam μS / (1 - mg1TrafficIntensity lam μS) := by
  rw [mg1MeanQueueLength_eq_pollaczekKhinchin hS2 hmean hrho1.ne]
  have h1 : 0 < 1 - mg1TrafficIntensity lam μS := sub_pos.mpr hrho1
  have hcoeff : 0 < (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) := by
    positivity
  have hneg : (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) *
      (coeffVarSq μS - 1) < 0 :=
    mul_neg_of_pos_of_neg hcoeff (sub_neg.mpr hcv)
  linarith

/-- **High-variability regime ($CV > 1$, i.e. $CV^2 > 1$)**: when $0 < \rho < 1$ and $1 < CV^2$,
the mean queue length is strictly larger than the $M/M/1$ value $\frac{\rho}{1 - \rho}$. -/
theorem mm1_lt_mg1MeanQueueLength_of_one_lt_coeffVarSq {μS : Measure ℝ} [IsProbabilityMeasure μS]
    (hS2 : MemLp id 2 μS) (hmean : ∫ s, s ∂μS ≠ 0) {lam : ℝ}
    (hrho0 : 0 < mg1TrafficIntensity lam μS) (hrho1 : mg1TrafficIntensity lam μS < 1)
    (hcv : 1 < coeffVarSq μS) :
    mg1TrafficIntensity lam μS / (1 - mg1TrafficIntensity lam μS) <
      mg1MeanQueueLength lam μS := by
  rw [mg1MeanQueueLength_eq_pollaczekKhinchin hS2 hmean hrho1.ne]
  have h1 : 0 < 1 - mg1TrafficIntensity lam μS := sub_pos.mpr hrho1
  have hcoeff : 0 < (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) := by
    positivity
  have hpos : 0 < (mg1TrafficIntensity lam μS) ^ 2 / (2 * (1 - mg1TrafficIntensity lam μS)) *
      (coeffVarSq μS - 1) :=
    mul_pos hcoeff (sub_pos.mpr hcv)
  linarith

end Papers.arxiv_2111_02097
