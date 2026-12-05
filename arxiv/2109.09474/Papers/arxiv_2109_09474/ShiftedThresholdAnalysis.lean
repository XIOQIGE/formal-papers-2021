module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Narayanan Moothedath, Jaya Prakash
   Champati, James Gross, "Energy Efficient Sampling Policies for Edge Computing Feedback
   Systems", arXiv:2109.09474 (v1), https://arxiv.org/abs/2109.09474, DOI:
   https://doi.org/10.1109/TMC.2022.3165852. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09474.RayleighAlgorithm

/-!
# Minimum Event-Time Threshold Analysis and Shifted VAS Witness

Formalization of the minimum time threshold $t_{\min}$ offset analysis and shifted Rayleigh TTE
model from Sections 4.1 and 5.1 of Vishnu Narayanan Moothedath, Jaya Prakash Champati, and James
Gross, *"Energy Efficient Sampling Policies for Edge Computing Feedback Systems"*
(`arXiv:2109.09474v1`).

## Main declarations

* `Papers.arxiv_2109_09474.sampleCount_shift_add`,
  `Papers.arxiv_2109_09474.waitTime_shift_add`,
  `Papers.arxiv_2109_09474.energyPenalty_shift_add_eq`: invariance of sample count, wait time,
  and energy penalty when shifting both the TTE $t \mapsto t_{\min} + t$ and the initial offset
  $\delta \ge t_{\min} + T_s$ by $t_{\min}$.
* `Papers.arxiv_2109_09474.energyPenalty_shift_add_lt_of_offset_le`: strict suboptimality of
  policies with $\delta \le t_{\min}$ under any positive TTE shifted by $t_{\min}$.
* `Papers.arxiv_2109_09474.vasMinDelay`,
  `Papers.arxiv_2109_09474.vas_shifted_offset_strict_improvement`: minimum user response time
  $t_{\min} = 0.5\,\mathrm{s}$ for the video analytics system (VAS) in Table I and joint
  non-vacuity witness for the shifted Rayleigh TTE distribution.

## Source correspondence

* Section 4.1 (`sec:analysis2`, minimum event-time threshold $t_{\min}$):
  `sampleCount_shift_add`, `waitTime_shift_add`, `energyPenalty_shift_add_eq`,
  `energyPenalty_shift_add_lt_of_offset_le`.
* Section 5.1 (`prelim`, `tab:Example`, shifted VAS Rayleigh distribution):
  `vasMinDelay`, `vas_shifted_offset_strict_improvement`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2109_09474

/-! ### Minimum Time Threshold Reduction for Shifted TTE Distributions -/

/-- Shifting both the TTE $t \mapsto t_{\min} + t$ and an offset $\delta \ge t_{\min} + T_s$ by
$t_{\min}$ leaves `sampleCount` invariant. -/
theorem sampleCount_shift_add (tMin Ts δ : ℝ) (hTs : 0 < Ts) (hpolicy : Ts ≤ δ)
    (hle : tMin + Ts ≤ δ) (t : ℝ) :
    sampleCount ⟨Ts, δ, hTs, hpolicy⟩ (tMin + t) =
      sampleCount ⟨Ts, δ - tMin, hTs, by linarith⟩ t := by
  simp only [sampleCount_def]
  congr 2
  ring_nf

/-- Shifting both the TTE $t \mapsto t_{\min} + t$ and an offset $\delta \ge t_{\min} + T_s$ by
$t_{\min}$ leaves `waitTime` invariant. -/
theorem waitTime_shift_add (tMin Ts δ : ℝ) (hTs : 0 < Ts) (hpolicy : Ts ≤ δ)
    (hle : tMin + Ts ≤ δ) (t : ℝ) :
    waitTime ⟨Ts, δ, hTs, hpolicy⟩ (tMin + t) =
      waitTime ⟨Ts, δ - tMin, hTs, by linarith⟩ t := by
  rw [waitTime_def, waitTime_def, sampleCount_shift_add tMin Ts δ hTs hpolicy hle t]
  ring

/-- For any policy $\pi = (T_s, \delta)$ with $\delta \ge t_{\min} + T_s$, the expected energy
penalty under a shifted TTE $t_{\min} + T$ equals that of $(T_s, \delta - t_{\min})$ under $T$.
-/
theorem energyPenalty_shift_add_eq (α β tMin Ts δ : ℝ) (hTs : 0 < Ts) (hpolicy : Ts ≤ δ)
    (hle : tMin + Ts ≤ δ) {Ω : Type*} [MeasurableSpace Ω] (T : Ω → ℝ) (P : Measure Ω) :
    energyPenalty α β ⟨Ts, δ, hTs, hpolicy⟩ (fun ω ↦ tMin + T ω) P =
      energyPenalty α β ⟨Ts, δ - tMin, hTs, by linarith⟩ T P := by
  simp only [energyPenalty_def]
  congr 1
  · congr 1
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [sampleCount_shift_add tMin Ts δ hTs hpolicy hle (T ω)]
  · congr 1
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    exact waitTime_shift_add tMin Ts δ hTs hpolicy hle (T ω)

private lemma sampleCount_offset_add_nat_mul (π : SamplingPolicy) (m : ℕ) (t : ℝ)
    (hm_lt : ((m - 1 : ℕ) : ℝ) < (t - π.offset) / π.Ts) :
    let π' : SamplingPolicy :=
      ⟨π.Ts, π.offset + (m : ℝ) * π.Ts, π.ts_pos, by
        exact le_add_of_le_of_nonneg π.ts_le_offset (mul_nonneg (Nat.cast_nonneg m) π.ts_pos.le)⟩
    sampleCount π' t + m = sampleCount π t ∧ waitTime π' t = waitTime π t := by
  intro π'
  set x : ℝ := (t - π.offset) / π.Ts
  have hx_nonneg : 0 ≤ x := le_trans (Nat.cast_nonneg _) hm_lt.le
  have hceil_ge : (m : ℤ) ≤ ⌈x⌉ := by
    rcases eq_or_ne m 0 with rfl | _hm0
    · exact Int.ceil_nonneg hx_nonneg
    · have hlt_int : (((m : ℤ) - 1 : ℤ) : ℝ) < x := by
        have hcast : (((m : ℤ) - 1 : ℤ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ))
        rw [hcast]
        exact hm_lt
      have hlt_ceil : (m : ℤ) - 1 < ⌈x⌉ := Int.lt_ceil.mpr hlt_int
      omega
  have hsub_eq : (t - (π.offset + (m : ℝ) * π.Ts)) / π.Ts = x - (m : ℝ) := by
    dsimp only [x]
    field_simp [π.ts_pos.ne']
    ring
  have hceil_sub : ⌈x - (m : ℝ)⌉ = ⌈x⌉ - (m : ℤ) := by
    refine Int.ceil_eq_iff.2 ⟨?_, ?_⟩
    · have h1 : (((⌈x⌉ - 1 : ℤ) : ℝ)) < x := Int.lt_ceil.1 (sub_one_lt ⌈x⌉)
      push_cast at h1 ⊢
      linarith
    · have h2 : x ≤ (⌈x⌉ : ℝ) := Int.le_ceil x
      push_cast
      linarith
  have htoNat_sub : Int.toNat ⌈x - (m : ℝ)⌉ = Int.toNat ⌈x⌉ - m := by
    rw [hceil_sub]
    omega
  have hsc : sampleCount π' t + m = sampleCount π t := by
    rw [sampleCount_def, sampleCount_def]
    change Int.toNat ⌈(t - (π.offset + (m : ℝ) * π.Ts)) / π.Ts⌉ + 1 + m = Int.toNat ⌈x⌉ + 1
    rw [hsub_eq, htoNat_sub]
    omega
  refine ⟨hsc, ?_⟩
  rw [waitTime_def, waitTime_def]
  change ((sampleCount π' t - 1 : ℕ) : ℝ) * π.Ts + (π.offset + (m : ℝ) * π.Ts) - t =
    ((sampleCount π t - 1 : ℕ) : ℝ) * π.Ts + π.offset - t
  have hsc_pos : 1 ≤ sampleCount π' t := sampleCount_pos π' t
  have hcast : ((sampleCount π t - 1 : ℕ) : ℝ) =
      ((sampleCount π' t - 1 : ℕ) : ℝ) + (m : ℝ) := by
    exact_mod_cast (by omega : sampleCount π t - 1 = sampleCount π' t - 1 + m)
  rw [hcast]
  ring

/-- Strict suboptimality of policies with $\delta \le t_{\min}$ when the TTE is shifted by a
minimum threshold $t_{\min}$ (`tMin + T` with `T > 0` a.s.): advancing the initial offset past
$t_{\min}$ by an integer number of sampling periods leaves wait time invariant a.s. while strictly
reducing sample count and energy penalty by $m \alpha > 0$. -/
theorem energyPenalty_shift_add_lt_of_offset_le {α β tMin : ℝ} (hα : 0 < α)
    {Ω : Type*} [MeasurableSpace Ω] {T : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hTpos : ∀ᵐ ω ∂P, 0 < T ω)
    (π : SamplingPolicy) (hle : π.offset ≤ tMin)
    (hS : Integrable (fun ω ↦ (sampleCount π (tMin + T ω) : ℝ)) P) :
    ∃ π' : SamplingPolicy, tMin < π'.offset ∧
      energyPenalty α β π' (fun ω ↦ tMin + T ω) P <
        energyPenalty α β π (fun ω ↦ tMin + T ω) P := by
  let q : ℝ := (tMin - π.offset) / π.Ts
  have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hle) π.ts_pos.le
  let m : ℕ := Int.toNat ⌊q⌋ + 1
  have hm_pos : 1 ≤ m := Nat.succ_pos _
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (⌊q⌋ : ℝ) := by
    have h1 : m - 1 = Int.toNat ⌊q⌋ := by omega
    rw [h1, ← Int.cast_natCast, Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq_nn)]
  have hm_real : (m : ℝ) = (⌊q⌋ : ℝ) + 1 := by
    have h1 : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : m = m - 1 + 1)
    rw [h1, hm_cast]
  let π' : SamplingPolicy :=
    ⟨π.Ts, π.offset + (m : ℝ) * π.Ts, π.ts_pos, by
      exact le_add_of_le_of_nonneg π.ts_le_offset (mul_nonneg (Nat.cast_nonneg m) π.ts_pos.le)⟩
  have hoff_gt : tMin < π'.offset := by
    have hlt : q < (m : ℝ) := by
      rw [hm_real]
      exact Int.lt_floor_add_one q
    rw [div_lt_iff₀ π.ts_pos] at hlt
    change tMin < π.offset + (m : ℝ) * π.Ts
    linarith
  have hae_pair : ∀ᵐ ω ∂P,
      sampleCount π' (tMin + T ω) + m = sampleCount π (tMin + T ω) ∧
        waitTime π' (tMin + T ω) = waitTime π (tMin + T ω) := by
    filter_upwards [hTpos] with ω hω
    have hlt : ((m - 1 : ℕ) : ℝ) < (tMin + T ω - π.offset) / π.Ts := by
      rw [hm_cast]
      have hfloor : (⌊q⌋ : ℝ) ≤ q := Int.floor_le q
      have hq_lt : q < (tMin + T ω - π.offset) / π.Ts := by
        dsimp only [q]
        exact div_lt_div_of_pos_right (by linarith) π.ts_pos
      exact hfloor.trans_lt hq_lt
    exact sampleCount_offset_add_nat_mul π m (tMin + T ω) hlt
  have hae_S : (fun ω ↦ (sampleCount π' (tMin + T ω) : ℝ)) =ᵐ[P]
      fun ω ↦ (sampleCount π (tMin + T ω) : ℝ) - (m : ℝ) := by
    filter_upwards [hae_pair] with ω hω
    have hle_sc : m ≤ sampleCount π (tMin + T ω) := by omega
    have hsub : sampleCount π' (tMin + T ω) = sampleCount π (tMin + T ω) - m := by omega
    rw [hsub, Nat.cast_sub hle_sc]
  have hae_W : (fun ω ↦ waitTime π' (tMin + T ω)) =ᵐ[P]
      fun ω ↦ waitTime π (tMin + T ω) := by
    filter_upwards [hae_pair] with ω hω
    exact hω.2
  have hE_S : ∫ ω, (sampleCount π' (tMin + T ω) : ℝ) ∂P =
      (∫ ω, (sampleCount π (tMin + T ω) : ℝ) ∂P) - (m : ℝ) := by
    rw [integral_congr_ae hae_S, integral_sub hS (integrable_const (m : ℝ)), integral_const,
      probReal_univ, one_smul]
  have hE_W : ∫ ω, waitTime π' (tMin + T ω) ∂P = ∫ ω, waitTime π (tMin + T ω) ∂P :=
    integral_congr_ae hae_W
  refine ⟨π', hoff_gt, ?_⟩
  rw [energyPenalty_def, energyPenalty_def, hE_S, hE_W]
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  nlinarith

/-! ### Shifted VAS Minimum-Threshold Witness -/

/-- Minimum human response time $t_{\min} = 0.5\,\mathrm{s}$ for the video analytics system
(VAS) in Table I. -/
noncomputable def vasMinDelay : ℝ :=
  1 / 2

/-- Definitional expansion of `vasMinDelay`. -/
theorem vasMinDelay_def : vasMinDelay = 1 / 2 :=
  rfl

/-- Joint non-vacuity witness for the shifted VAS Rayleigh TTE distribution $t_{\min} + T$
($t_{\min} = 0.5\,\mathrm{s}$, $T \sim \mathrm{Rayleigh}(\mathrm{vasScale})$): any policy with
$\delta \le t_{\min}$ is strictly improved by advancing the initial offset past $t_{\min}$, and
the shifted two-step offset policy $(T_{\mathrm{opt}}, t_{\min} + 2 T_{\mathrm{opt}})$ strictly
improves `systemEnergyPenalty` over every shifted policy $(T_s, t_{\min} + \delta_0)$ with
$\delta_0 \ge T_s > 0$ (and in particular over every shifted periodic policy
$(T_s, t_{\min} + T_s)$). -/
theorem vas_shifted_offset_strict_improvement :
    let Topt := rayleighOptInterval vasSystemParams.sampleWeight
      vasSystemParams.waitWeight vasScale
    let hTopt := rayleighOptInterval_pos vasSystemParams.sampleWeight_pos
      vasSystemParams.waitWeight_pos vasScale_pos
    let πShift : SamplingPolicy :=
      ⟨Topt, vasMinDelay + 2 * Topt, hTopt, by rw [vasMinDelay_def]; linarith⟩
    vasMinDelay < πShift.offset ∧
    (∀ π : SamplingPolicy, π.offset ≤ vasMinDelay →
      ∃ π' : SamplingPolicy, vasMinDelay < π'.offset ∧
        systemEnergyPenalty vasSystemParams π' (fun x ↦ vasMinDelay + x)
          (rayleighMeasure vasScale) <
        systemEnergyPenalty vasSystemParams π (fun x ↦ vasMinDelay + x)
          (rayleighMeasure vasScale)) ∧
    (∀ Ts : ℝ, (hTs : 0 < Ts) →
      systemEnergyPenalty vasSystemParams πShift (fun x ↦ vasMinDelay + x)
          (rayleighMeasure vasScale) <
        systemEnergyPenalty vasSystemParams
          ⟨Ts, vasMinDelay + Ts, hTs, by rw [vasMinDelay_def]; linarith⟩
          (fun x ↦ vasMinDelay + x) (rayleighMeasure vasScale)) := by
  intro Topt hTopt πShift
  have hprob : IsProbabilityMeasure (rayleighMeasure vasScale) :=
    isProbabilityMeasure_rayleighMeasure vasScale_pos
  have hLaw_id : HasLaw id (rayleighMeasure vasScale) (rayleighMeasure vasScale) := HasLaw.id
  have hShift_meas : Measurable (fun x : ℝ ↦ vasMinDelay + x) :=
    measurable_const.add measurable_id
  have hShift_pos : ∀ᵐ x ∂rayleighMeasure vasScale, 0 < vasMinDelay + x := by
    filter_upwards [ae_pos_rayleighMeasure vasScale] with x hx
    rw [vasMinDelay_def]
    linarith
  have hLaw_shift : HasLaw (fun x : ℝ ↦ vasMinDelay + x)
      ((rayleighMeasure vasScale).map (fun x : ℝ ↦ vasMinDelay + x))
      (rayleighMeasure vasScale) :=
    ⟨hShift_meas.aemeasurable, rfl⟩
  have hmap_pos : ∀ᵐ y ∂((rayleighMeasure vasScale).map (fun x : ℝ ↦ vasMinDelay + x)), 0 < y :=
    (ae_map_iff hShift_meas.aemeasurable measurableSet_Ioi).2 hShift_pos
  have hint_id : Integrable (fun x : ℝ ↦ vasMinDelay + x) (rayleighMeasure vasScale) :=
    (integrable_const vasMinDelay).add (integrable_id_rayleighMeasure vasScale)
  have hoff_gt : vasMinDelay < πShift.offset := by
    dsimp only [πShift]
    linarith
  refine ⟨hoff_gt, ?_, ?_⟩
  · intro π hle
    have hS := integrable_sampleCount_of_integrable_of_ae_pos π hLaw_shift hmap_pos hint_id
    exact energyPenalty_shift_add_lt_of_offset_le vasSystemParams.sampleWeight_pos
      (ae_pos_rayleighMeasure vasScale) π hle hS
  · intro Ts hTs
    have h_unshifted := vas_strict_offset_improvement_at_opt
    let πOpt2 : SamplingPolicy := ⟨Topt, 2 * Topt, hTopt, by linarith⟩
    have hpen_opt2 :
        systemEnergyPenalty vasSystemParams πOpt2 id (rayleighMeasure vasScale) <
          systemEnergyPenalty vasSystemParams (SamplingPolicy.periodic Topt hTopt)
            id (rayleighMeasure vasScale) :=
      h_unshifted.2.1
    have hE_shift :
        systemEnergyPenalty vasSystemParams πShift (fun x ↦ vasMinDelay + x)
            (rayleighMeasure vasScale) =
          systemEnergyPenalty vasSystemParams πOpt2 id (rayleighMeasure vasScale) := by
      have hsub : vasMinDelay + 2 * Topt - vasMinDelay = 2 * Topt := by ring
      have heq := energyPenalty_shift_add_eq vasSystemParams.sampleWeight
        vasSystemParams.waitWeight vasMinDelay Topt (vasMinDelay + 2 * Topt) hTopt
        (by rw [vasMinDelay_def]; linarith) (by linarith) id (rayleighMeasure vasScale)
      simpa [systemEnergyPenalty_def, πShift, πOpt2, hsub] using heq
    have hE_per_shift :
        systemEnergyPenalty vasSystemParams
            ⟨Ts, vasMinDelay + Ts, hTs, by rw [vasMinDelay_def]; linarith⟩
            (fun x ↦ vasMinDelay + x) (rayleighMeasure vasScale) =
          systemEnergyPenalty vasSystemParams (SamplingPolicy.periodic Ts hTs)
            id (rayleighMeasure vasScale) := by
      have hsub : vasMinDelay + Ts - vasMinDelay = Ts := by ring
      have heq := energyPenalty_shift_add_eq vasSystemParams.sampleWeight
        vasSystemParams.waitWeight vasMinDelay Ts (vasMinDelay + Ts) hTs
        (by rw [vasMinDelay_def]; linarith) le_rfl id (rayleighMeasure vasScale)
      have hper_eq : (⟨Ts, Ts, hTs, le_rfl⟩ : SamplingPolicy) =
          SamplingPolicy.periodic Ts hTs := by
        ext <;> simp
      simpa [systemEnergyPenalty_def, hper_eq, hsub] using heq
    have hper_le :
        systemEnergyPenalty vasSystemParams (SamplingPolicy.periodic Topt hTopt)
            id (rayleighMeasure vasScale) ≤
          systemEnergyPenalty vasSystemParams (SamplingPolicy.periodic Ts hTs)
            id (rayleighMeasure vasScale) := by
      rw [systemEnergyPenalty_def, systemEnergyPenalty_def]
      exact energyPenalty_rayleighMeasure_periodic_ge
        vasSystemParams.sampleWeight_pos vasSystemParams.waitWeight_pos hLaw_id Ts hTs
    linarith

end Papers.arxiv_2109_09474
