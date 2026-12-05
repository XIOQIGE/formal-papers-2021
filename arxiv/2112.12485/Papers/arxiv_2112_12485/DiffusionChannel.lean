module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roya Paridar, Nader Mokari, Eduard
   Jorswieck, Mohammad Reza Javan, "On the Reception Process of Molecular Communication-Based
   Drug Delivery", arXiv:2112.12485 (v1), https://arxiv.org/abs/2112.12485. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2112_12485.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# BCSK Transmitter Waveform and 3D Free-Diffusion Channel Analysis

Formalization of Section II and Section III.B.1 of Paridar, Mokari, Jorswieck, and Javan
(`arXiv:2112.12485v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_12485.bcskWaveform_periodic`,
  `Papers.arxiv_2112_12485.bcskWaveform_at_boundary`,
  `Papers.arxiv_2112_12485.bcskWaveform_nonneg`,
  `Papers.arxiv_2112_12485.bcskWaveform_le`: $T_s$-periodicity, slot-boundary zeros, and
  range bounds for `bcskWaveform`.
- `Papers.arxiv_2112_12485.integral_diffusionImpulseResponse_Ioc`,
  `Papers.arxiv_2112_12485.diffusionConcentration_eq_inv_dt_mul_integral`: exact integral
  evaluation of the 3D free-diffusion impulse response via `TauCeti.Real.erfc`.
- `Papers.arxiv_2112_12485.diffusionConcentration_pos`,
  `Papers.arxiv_2112_12485.tendsto_diffusionConcentration_atTop`: positivity and steady-state
  convergence of `diffusionConcentration` to `enterRate`.
- `Papers.arxiv_2112_12485.enterRate_strictMono_Q`,
  `Papers.arxiv_2112_12485.enterRate_strictAnti_R`: monotonicity of the steady-state arrival
  rate $\lambda$ in $Q$ and $R$.

## Source correspondence

Compiled source `Queuing_theory.tex` (`arXiv:2112.12485v1`):
- Section II, Eq. `\eqref{eq:BCSK}`: `bcskWaveform_periodic`,
  `bcskWaveform_at_boundary`, `bcskWaveform_nonneg`, `bcskWaveform_le`.
- Section III.B.1, Eqs. `\eqref{eq:impulse}`, `\eqref{eq:concentraion}`,
  `\eqref{eq:concentraion2}`, `\eqref{eq:entering_rate}`:
  `integral_diffusionImpulseResponse_Ioc`, `diffusionConcentration_eq_inv_dt_mul_integral`,
  `diffusionConcentration_pos`, `tendsto_diffusionConcentration_atTop`,
  `enterRate_strictMono_Q`, `enterRate_strictAnti_R`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_12485

open Filter MeasureTheory Topology

/-! ### Section II: BCSK Transmitter Waveform Properties -/

/-- For $t \ge 0$, the BCSK transmitter pulse train is $T_s$-periodic:
$Q_{TX}(t + T_s) = Q_{TX}(t)$. -/
theorem bcskWaveform_periodic {Q Ts t : ℝ} (ht : 0 ≤ t) :
    bcskWaveform Q Ts (t + Ts) = bcskWaveform Q Ts t := by
  by_cases h : ∃ j : ℕ, (j : ℝ) * Ts < t ∧ t < ((j + 1 : ℕ) : ℝ) * Ts
  · rcases h with ⟨j, hj₁, hj₂⟩
    have hj₁' : ((j + 1 : ℕ) : ℝ) * Ts < t + Ts := by push_cast; linarith
    have hj₂' : t + Ts < ((j + 1 + 1 : ℕ) : ℝ) * Ts := by
      push_cast at hj₂ ⊢
      linarith
    rw [bcskWaveform_of_slot (j + 1) hj₁' hj₂', bcskWaveform_of_slot j hj₁ hj₂]
  · have hnot : ∀ j : ℕ, ¬((j : ℝ) * Ts < t ∧ t < ((j + 1 : ℕ) : ℝ) * Ts) := not_exists.mp h
    have hnot' : ∀ k : ℕ, ¬((k : ℝ) * Ts < t + Ts ∧ t + Ts < ((k + 1 : ℕ) : ℝ) * Ts) := by
      intro k ⟨hk₁, hk₂⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul] at hk₁ hk₂
        linarith
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        have hj₁ : (j : ℝ) * Ts < t := by push_cast at hk₁; linarith
        have hj₂ : t < ((j + 1 : ℕ) : ℝ) * Ts := by push_cast at hk₂ ⊢; linarith
        exact hnot j ⟨hj₁, hj₂⟩
    rw [bcskWaveform_of_not_slot hnot', bcskWaveform_of_not_slot hnot]

/-- At every slot boundary $t = j T_s$ ($j \in \mathbb{N}_0$, $T_s > 0$), the BCSK waveform
vanishes: $Q_{TX}(j T_s) = 0$. -/
theorem bcskWaveform_at_boundary (Q : ℝ) {Ts : ℝ} (hTs : 0 < Ts) (j : ℕ) :
    bcskWaveform Q Ts ((j : ℝ) * Ts) = 0 := by
  refine bcskWaveform_of_not_slot fun k ⟨hk₁, hk₂⟩ ↦ ?_
  have hlt₁ : (k : ℝ) < (j : ℝ) := (mul_lt_mul_iff_left₀ hTs).mp hk₁
  have hlt₂ : (j : ℝ) < ((k + 1 : ℕ) : ℝ) := (mul_lt_mul_iff_left₀ hTs).mp hk₂
  have hnat₁ : k < j := Nat.cast_lt.mp hlt₁
  have hnat₂ : j < k + 1 := Nat.cast_lt.mp hlt₂
  omega

/-- The BCSK waveform is nonnegative everywhere whenever $Q \ge 0$. -/
theorem bcskWaveform_nonneg {Q Ts : ℝ} (hQ : 0 ≤ Q) (t : ℝ) :
    0 ≤ bcskWaveform Q Ts t := by
  by_cases h : ∃ j : ℕ, (j : ℝ) * Ts < t ∧ t < ((j + 1 : ℕ) : ℝ) * Ts
  · rcases h with ⟨j, hj₁, hj₂⟩
    rw [bcskWaveform_of_slot j hj₁ hj₂]
    exact hQ
  · rw [bcskWaveform_of_not_slot (not_exists.mp h)]

/-- The BCSK waveform is bounded above by $Q$ everywhere whenever $Q \ge 0$. -/
theorem bcskWaveform_le {Q Ts : ℝ} (hQ : 0 ≤ Q) (t : ℝ) :
    bcskWaveform Q Ts t ≤ Q := by
  by_cases h : ∃ j : ℕ, (j : ℝ) * Ts < t ∧ t < ((j + 1 : ℕ) : ℝ) * Ts
  · rcases h with ⟨j, hj₁, hj₂⟩
    rw [bcskWaveform_of_slot j hj₁ hj₂]
  · rw [bcskWaveform_of_not_slot (not_exists.mp h)]
    exact hQ

/-! ### Section III.B.1: 3D Free-Diffusion Integral and Steady-State Enter Rate -/

private lemma hasDerivAt_erfc_inv_sqrt {D r τ : ℝ} (hD : 0 < D) (hr : 0 < r) (hτ : 0 < τ) :
    HasDerivAt (fun s ↦ TauCeti.Real.erfc (r / Real.sqrt (4 * D * s)))
      ((4 * D * r / (Real.sqrt Real.pi * Real.sqrt (4 * D * τ) ^ 3)) *
        Real.exp (-(r ^ 2) / (4 * D * τ))) τ := by
  have h4Dτ_pos : 0 < 4 * D * τ := by positivity
  have hsq_pos : 0 < Real.sqrt (4 * D * τ) := Real.sqrt_pos.mpr h4Dτ_pos
  have h1 : HasDerivAt (fun s ↦ 4 * D * s) (4 * D) τ := by
    simpa using (hasDerivAt_id τ).const_mul (4 * D)
  have h2 : HasDerivAt (fun s ↦ Real.sqrt (4 * D * s))
      ((1 / (2 * Real.sqrt (4 * D * τ))) * (4 * D)) τ :=
    (Real.hasDerivAt_sqrt h4Dτ_pos.ne').comp τ h1
  have h3 : HasDerivAt (fun s ↦ (Real.sqrt (4 * D * s))⁻¹)
      (-((1 / (2 * Real.sqrt (4 * D * τ))) * (4 * D)) / Real.sqrt (4 * D * τ) ^ 2) τ :=
    h2.inv hsq_pos.ne'
  have h4 : HasDerivAt (fun s ↦ r / Real.sqrt (4 * D * s))
      (r * (-((1 / (2 * Real.sqrt (4 * D * τ))) * (4 * D)) / Real.sqrt (4 * D * τ) ^ 2)) τ := by
    simpa only [div_eq_mul_inv] using h3.const_mul r
  have h5 := (TauCeti.Real.hasDerivAt_erfc (r / Real.sqrt (4 * D * τ))).comp τ h4
  have harg : -((r / Real.sqrt (4 * D * τ)) ^ 2) = -(r ^ 2) / (4 * D * τ) := by
    rw [div_pow, Real.sq_sqrt h4Dτ_pos.le]
    ring
  change HasDerivAt (TauCeti.Real.erfc ∘ fun s ↦ r / Real.sqrt (4 * D * s)) _ τ
  convert h5 using 1
  rw [harg]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq_ne : Real.sqrt (4 * D * τ) ≠ 0 := hsq_pos.ne'
  field_simp

private lemma hasDerivAt_diffusionAntideriv {Q D r τ : ℝ} (hD : 0 < D) (hr : 0 < r) (hτ : 0 < τ) :
    HasDerivAt
      (fun s ↦ Q / (4 * Real.pi * D * r) * TauCeti.Real.erfc (r / Real.sqrt (4 * D * s)))
      (diffusionImpulseResponse Q D τ r) τ := by
  have h := (hasDerivAt_erfc_inv_sqrt hD hr hτ).const_mul (Q / (4 * Real.pi * D * r))
  convert h using 1
  rw [diffusionImpulseResponse_apply]
  have h4Dτ_pos : 0 < 4 * D * τ := by positivity
  have hden : (4 * Real.pi * D * τ) ^ ((3 : ℝ) / 2) =
      Real.pi * Real.sqrt Real.pi * Real.sqrt (4 * D * τ) ^ 3 := by
    have hpow : (4 * Real.pi * D * τ) ^ ((3 : ℝ) / 2) =
        ((4 * Real.pi * D * τ) ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow, ← Real.sqrt_eq_rpow]
    have hmul : 4 * Real.pi * D * τ = Real.pi * (4 * D * τ) := by ring
    rw [hmul, Real.sqrt_mul Real.pi_pos.le, mul_pow]
    have hpi3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
      calc
        Real.sqrt Real.pi ^ 3 = Real.sqrt Real.pi ^ 2 * Real.sqrt Real.pi := by ring
        _ = Real.pi * Real.sqrt Real.pi := by rw [Real.sq_sqrt Real.pi_pos.le]
    rw [hpi3]
  rw [hden]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq_ne : Real.sqrt (4 * D * τ) ≠ 0 := (Real.sqrt_pos.mpr h4Dτ_pos).ne'
  have hD_ne : D ≠ 0 := hD.ne'
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp

private lemma tendsto_diffusionAntideriv_nhdsGT_zero {Q D r : ℝ} (hD : 0 < D) (hr : 0 < r) :
    Tendsto
      (fun s ↦ Q / (4 * Real.pi * D * r) * TauCeti.Real.erfc (r / Real.sqrt (4 * D * s)))
      (𝓝[>] 0) (nhds 0) := by
  have h0 : Tendsto (fun s : ℝ ↦ 4 * D * s) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).const_mul (4 * D)
  have h2 : Tendsto (fun s : ℝ ↦ Real.sqrt (4 * D * s)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
        simpa using Real.continuous_sqrt.tendsto 0
      exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.comp h0)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Real.sqrt_pos.mpr (mul_pos (by positivity) hs)
  have h3 : Tendsto (fun s : ℝ ↦ r / Real.sqrt (4 * D * s)) (𝓝[>] 0) atTop := by
    have hinv := Filter.Tendsto.const_mul_atTop hr (tendsto_inv_nhdsGT_zero.comp h2)
    simpa only [div_eq_mul_inv, Function.comp_apply] using hinv
  have h4 := TauCeti.Real.tendsto_erfc_atTop.comp h3
  have h5 := h4.const_mul (Q / (4 * Real.pi * D * r))
  simpa only [Function.comp_apply, mul_zero] using h5

private lemma continuousAt_diffusionAntideriv {Q D r τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) :
    ContinuousAt
      (fun s ↦ Q / (4 * Real.pi * D * r) * TauCeti.Real.erfc (r / Real.sqrt (4 * D * s))) τ := by
  have h4Dτ_pos : 0 < 4 * D * τ := by positivity
  have hsq_ne : Real.sqrt (4 * D * τ) ≠ 0 := (Real.sqrt_pos.mpr h4Dτ_pos).ne'
  have h1 : ContinuousAt (fun s ↦ 4 * D * s) τ := (continuous_const.mul continuous_id).continuousAt
  have h2 : ContinuousAt (fun s ↦ Real.sqrt (4 * D * s)) τ :=
    Real.continuous_sqrt.continuousAt.comp h1
  have h3 : ContinuousAt (fun s ↦ r / Real.sqrt (4 * D * s)) τ :=
    continuousAt_const.div h2 hsq_ne
  exact continuousAt_const.mul (TauCeti.Real.continuous_erfc.continuousAt.comp h3)

/-- Exact evaluation of the 3D free-diffusion impulse response integral (`\eqref{eq:concentraion}`
to `\eqref{eq:concentraion2}`): for $D, r, t > 0$,
$\int_0^t h(\tau, r)\,d\tau = \frac{Q}{4\pi D r}\mathrm{erfc}\!\left(\frac{r}{\sqrt{4Dt}}\right)$.
-/
theorem integral_diffusionImpulseResponse_Ioc {Q D r t : ℝ} (hD : 0 < D) (hr : 0 < r) (ht : 0 < t) :
    ∫ τ in Set.Ioc 0 t, diffusionImpulseResponse Q D τ r =
      Q / (4 * Real.pi * D * r) * TauCeti.Real.erfc (r / Real.sqrt (4 * D * t)) := by
  let F : ℝ → ℝ := fun s ↦
    Q / (4 * Real.pi * D * r) * TauCeti.Real.erfc (r / Real.sqrt (4 * D * s))
  let G₁ : ℝ → ℝ := fun s ↦
    1 / (4 * Real.pi * D * r) * TauCeti.Real.erfc (r / Real.sqrt (4 * D * s))
  let F₁ : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else G₁ s
  have hF₁_cont : ContinuousOn F₁ (Set.Icc 0 t) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have hF₁0 : F₁ 0 = 0 := by simp [F₁]
      rw [ContinuousWithinAt, hF₁0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hdist⟩ :=
        Metric.tendsto_nhdsWithin_nhds.mp (tendsto_diffusionAntideriv_nhdsGT_zero (Q := 1) hD hr)
          ε hε
      refine ⟨δ, hδ, fun x hx hxd ↦ ?_⟩
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · simpa [F₁] using hε
      · have hF₁x : F₁ x = G₁ x := ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hx_pos h))
        rw [hF₁x]
        exact hdist hx_pos hxd
    · have hev : F₁ =ᶠ[𝓝 s] G₁ := by
        filter_upwards [Ioi_mem_nhds hs_pos] with x hx
        exact ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hx h))
      exact ((continuousAt_diffusionAntideriv (Q := 1) hD hs_pos).congr hev.symm).continuousWithinAt
  have hF₁_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt F₁ (diffusionImpulseResponse 1 D s r) s := by
    intro s hs
    have hev : F₁ =ᶠ[𝓝 s] G₁ := by
      filter_upwards [Ioi_mem_nhds hs.1] with x hx
      exact ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le_of_gt hx h))
    exact (hasDerivAt_diffusionAntideriv (Q := 1) hD hr hs.1).congr_of_eventuallyEq hev
  have h_nonneg : ∀ s ∈ Set.Ioo 0 t, 0 ≤ diffusionImpulseResponse 1 D s r := by
    intro s hs
    rw [diffusionImpulseResponse_apply]
    have hs_pos : 0 < s := hs.1
    exact mul_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
      (Real.exp_pos _).le
  have hint₁ : IntegrableOn (fun s ↦ diffusionImpulseResponse 1 D s r) (Set.Ioc 0 t) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hF₁_cont hF₁_deriv h_nonneg
  have hintQ : IntervalIntegrable (fun s ↦ diffusionImpulseResponse Q D s r) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    have hscale : (fun s ↦ diffusionImpulseResponse Q D s r) =
        fun s ↦ Q * diffusionImpulseResponse 1 D s r := by
      ext s
      simp only [diffusionImpulseResponse_apply]
      ring
    rw [hscale]
    exact hint₁.const_mul Q
  have hb : Tendsto F (𝓝[<] t) (nhds (F t)) :=
    (continuousAt_diffusionAntideriv hD ht).continuousWithinAt
  rw [← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
      (fun s hs ↦ hasDerivAt_diffusionAntideriv hD hr hs.1) hintQ
      (tendsto_diffusionAntideriv_nhdsGT_zero hD hr) hb,
    sub_zero]

/-- Relationship between the closed-form continuous-release concentration
(`\eqref{eq:concentraion2}`) and the time-averaged impulse response integral
(`\eqref{eq:concentraion}`): $c(r, t) = \frac{1}{\Delta t} \int_0^t h(\tau, r)\,d\tau$. -/
theorem diffusionConcentration_eq_inv_dt_mul_integral {Q D r t : ℝ} (dt : ℝ)
    (hD : 0 < D) (hr : 0 < r) (ht : 0 < t) :
    diffusionConcentration Q D dt r t =
      dt⁻¹ * ∫ τ in Set.Ioc 0 t, diffusionImpulseResponse Q D τ r := by
  rw [integral_diffusionImpulseResponse_Ioc hD hr ht, diffusionConcentration_apply]
  ring

/-- Positivity of the continuous-release ligand concentration $c(r, t) > 0$ for
$Q, D, \Delta t, r > 0$. -/
theorem diffusionConcentration_pos {Q D dt r : ℝ}
    (hQ : 0 < Q) (hD : 0 < D) (hdt : 0 < dt) (hr : 0 < r) (t : ℝ) :
    0 < diffusionConcentration Q D dt r t := by
  rw [diffusionConcentration_apply]
  exact mul_pos (by positivity) (TauCeti.Real.erfc_pos _)

/-- Steady-state concentration limit (`\eqref{eq:entering_rate}`): as $t \to \infty$,
$c(R, t) \to \lambda = \frac{Q}{4\pi D R \Delta t}$. -/
theorem tendsto_diffusionConcentration_atTop {Q D dt R : ℝ} (hD : 0 < D) :
    Tendsto (fun t ↦ diffusionConcentration Q D dt R t) atTop (nhds (enterRate Q D R dt)) := by
  simp only [diffusionConcentration_apply, enterRate_apply]
  have h1 : Tendsto (fun t : ℝ ↦ 4 * D * t) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) tendsto_id
  have h2 : Tendsto (fun t : ℝ ↦ Real.sqrt (4 * D * t)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp h1
  have h3 : Tendsto (fun t : ℝ ↦ R / Real.sqrt (4 * D * t)) atTop (nhds 0) := by
    have hinv := (tendsto_inv_atTop_zero.comp h2).const_mul R
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using hinv
  have h4 : Tendsto (fun t : ℝ ↦ TauCeti.Real.erfc (R / Real.sqrt (4 * D * t))) atTop (nhds 1) := by
    have hc : Tendsto (fun t : ℝ ↦ TauCeti.Real.erfc (R / Real.sqrt (4 * D * t)))
        atTop (nhds (TauCeti.Real.erfc 0)) :=
      TauCeti.Real.continuous_erfc.continuousAt.tendsto.comp h3
    rwa [TauCeti.Real.erfc_zero] at hc
  have h5 := h4.const_mul (Q / (dt * 4 * Real.pi * D * R))
  have hlim : Q / (dt * 4 * Real.pi * D * R) * 1 = Q / (4 * Real.pi * D * R * dt) := by ring
  rw [hlim] at h5
  exact h5

/-- The steady-state enter rate $\lambda(Q)$ is strictly increasing in the released molecule count
$Q$ when $D, R, \Delta t > 0$. -/
theorem enterRate_strictMono_Q {D R dt : ℝ} (hD : 0 < D) (hR : 0 < R) (hdt : 0 < dt) :
    StrictMono (fun Q ↦ enterRate Q D R dt) := by
  intro Q₁ Q₂ hQ
  simp only [enterRate_apply]
  exact div_lt_div_of_pos_right hQ (by positivity)

/-- The steady-state enter rate $\lambda(R)$ is strictly decreasing in the transmitter-receiver
distance $R > 0$ when $Q, D, \Delta t > 0$. -/
theorem enterRate_strictAnti_R {Q D dt : ℝ} (hQ : 0 < Q) (hD : 0 < D) (hdt : 0 < dt) :
    StrictAntiOn (fun R ↦ enterRate Q D R dt) (Set.Ioi 0) := by
  intro R₁ hR₁ R₂ hR₂ hR
  simp only [Set.mem_Ioi] at hR₁ hR₂
  simp only [enterRate_apply]
  have hden : 4 * Real.pi * D * R₁ * dt < 4 * Real.pi * D * R₂ * dt := by
    have hpiD : 0 < 4 * Real.pi * D := by positivity
    nlinarith [mul_pos hpiD hdt]
  exact div_lt_div_of_pos_left hQ (by positivity) hden

end Papers.arxiv_2112_12485
