module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Non-Parametric Quickest Mean Change Detection", arXiv:2108.11348 (v1),
   https://arxiv.org/abs/2108.11348. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11348.MCTFalseAlarm

import PaperLib.Probability.Concentration.Hoeffding
import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Shift Dominance, Finite Post-Change Stopping, and Non-Stationary Wald Inequality

This module formalizes the structural `ν = 1` worst-case change-point reduction (Section IV) and
Appendix Lemmas 3.4 (`\label{sprt-finite}`) and 3.5 (`\label{walds_non_stat}`) from Yuchen Liang
and Venugopal V. Veeravalli, *Non-Parametric Quickest Mean Change Detection* (`arXiv:2108.11348v1`).

## Main declarations

- `postChangeDelay_cusumStoppingTime_le_shift`, `condDelayEssSup_cusumStoppingTime_le_arl_one`,
  `wadd_stationary_cusumStoppingTime_eq_arl_one`, `wadd_stationary_cusumRule_eq_arl_one`,
  `wadd_stationary_mctRule_eq_arl_one`, `expected_postChangeDelay_le_wadd`: shift-dominance and
  exact reduction of stationary Lorden `WADD` to change-point `ν = 1` (Section IV, line 781).
- `mctIncrement_iIndepFun`, `mctIncrement_ae_mem_Icc`, `mctIncrement_integral_eq`: shared MCT
  increment independence, `[0, 1]`-bounded support, and expectation laws under `ν = 1`.
- `oneSidedExitTime`, `mctRule_le_oneSidedExitTime`, `oneSidedExitTime_prob_gt_le`,
  `sprt_finite_oneSidedExitTime`, `sprt_finite`: Appendix Lemma 3.4 (`\label{sprt-finite}`).
- `walds_non_stat`: Appendix Lemma 3.5 (`\label{walds_non_stat}`).

## Source correspondence

From `amain.tex` (`arXiv:2108.11348v1`):

- Section III-C.2 Lemma 3.4 (`\label{sprt-finite}`, lines 683–686, 1046–1072):
  `oneSidedExitTime`, `oneSidedExitTime_prob_gt_le`, `sprt_finite_oneSidedExitTime`, `sprt_finite`.
- Section III-C.2 Lemma 3.5 (`\label{walds_non_stat}`, lines 688–694, 1074–1089):
  `walds_non_stat`.
- Section IV (lines 781, 819): `wadd_stationary_cusumRule_eq_arl_one`,
  `wadd_stationary_mctRule_eq_arl_one`, `expected_postChangeDelay_le_wadd`.

## Formalization Notes

None in this module (`walds_non_stat` makes explicit the integrability and uniform `L¹` bound
tacit in Section III-C's `[0, 1]`-bounded setting).
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_11348

private lemma coe_nat_eq_some : ∀ n : ℕ, (n : WithTop ℕ) = WithTop.some n
  | 0 => rfl
  | k + 1 => by rw [Nat.cast_succ, coe_nat_eq_some k]; rfl

/-! ### Shift dominance and `ν = 1` worst-case change-point -/

section ShiftDominance

private lemma cusumProcess_shift_le (g : ℝ → ℝ) (ν j : ℕ) (ω : ℕ → ℝ) :
    cusumProcess (fun n (ω' : ℕ → ℝ) ↦ g (ω' n)) j (fun k ↦ ω (ν - 1 + k)) ≤
      cusumProcess (fun n (ω' : ℕ → ℝ) ↦ g (ω' n)) (ν - 1 + j) ω := by
  induction j with
  | zero =>
    simpa only [Nat.add_zero, cusumProcess_zero] using
      cusumProcess_nonneg (fun n (ω' : ℕ → ℝ) ↦ g (ω' n)) (ν - 1) ω
  | succ j ih =>
    rw [← Nat.add_assoc, cusumProcess_succ, cusumProcess_succ]
    refine max_le_max ?_ le_rfl
    have hadd := add_le_add ih (le_refl (g (ω (ν - 1 + j))))
    simpa only [Nat.add_assoc] using hadd

/-- Pointwise shift-dominance for any coordinate-increment CuSum stopping rule: for any
`1 ≤ ν`, the post-change delay at `ν` is at most the stopping time evaluated on the shifted path
`j ↦ ω (ν - 1 + j)`. -/
theorem postChangeDelay_cusumStoppingTime_le_shift {g : ℝ → ℝ} (b : ℝ)
    (ν : ℕ) (hν : 1 ≤ ν) (ω : ℕ → ℝ) :
    postChangeDelay ν (cusumStoppingTime (fun n (ω' : ℕ → ℝ) ↦ g (ω' n)) b) ω ≤
      ENat.toENNReal
        (cusumStoppingTime (fun n (ω' : ℕ → ℝ) ↦ g (ω' n)) b (fun j ↦ ω (ν - 1 + j))) := by
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω' ↦ g (ω' n)
  let τ := cusumStoppingTime Z b
  let ω' : ℕ → ℝ := fun j ↦ ω (ν - 1 + j)
  change postChangeDelay ν τ ω ≤ ENat.toENNReal (τ ω')
  have hle_shift : ∀ k : ℕ, τ ω' = (k : WithTop ℕ) → τ ω ≤ ((ν - 1 + k : ℕ) : WithTop ℕ) := by
    intro k hk
    have hne : τ ω' ≠ ⊤ := by rw [hk]; exact WithTop.coe_ne_top
    have hge : b ≤ stoppedValue (cusumProcess Z) τ ω' :=
      stoppedValue_cusumProcess_ge_of_ne_top hne
    have hk_ge : b ≤ cusumProcess Z k ω' := by
      have hstopped : stoppedValue (cusumProcess Z) τ ω' = cusumProcess Z k ω' := by
        change cusumProcess Z (τ ω').untopA ω' = cusumProcess Z k ω'
        rw [hk]; rfl
      rwa [← hstopped]
    rw [cusumStoppingTime_le_iff]
    exact ⟨ν - 1 + k, le_rfl, hk_ge.trans (cusumProcess_shift_le g ν k ω)⟩
  cases hτ : τ ω with
  | top =>
    have hτ_top : τ ω = ⊤ := hτ
    rw [postChangeDelay_top hτ_top]
    cases hτ' : τ ω' with
    | top => exact le_of_eq ENat.toENNReal_top.symm
    | coe k =>
      have hk : τ ω' = (k : WithTop ℕ) := hτ'.trans (coe_nat_eq_some k).symm
      have hle := hle_shift k hk
      rw [hτ_top, top_le_iff] at hle
      exact absurd hle WithTop.coe_ne_top
  | coe m =>
    have hm : τ ω = (m : WithTop ℕ) := hτ.trans (coe_nat_eq_some m).symm
    rw [postChangeDelay_coe hm]
    cases hτ' : τ ω' with
    | top => exact le_trans le_top (le_of_eq ENat.toENNReal_top.symm)
    | coe k =>
      have hk : τ ω' = (k : WithTop ℕ) := hτ'.trans (coe_nat_eq_some k).symm
      have hle' : (m : WithTop ℕ) ≤ ((ν - 1 + k : ℕ) : WithTop ℕ) := hm ▸ hle_shift k hk
      have hle : m ≤ ν - 1 + k := Nat.cast_le.mp hle'
      have hcast : ENat.toENNReal (WithTop.some k : ℕ∞) = (k : ℝ≥0∞) := by
        change ENat.toENNReal (k : ℕ∞) = (k : ℝ≥0∞)
        exact ENat.toENNReal_coe k
      change ((m + 1 - ν : ℕ) : ℝ≥0∞) ≤ ENat.toENNReal (WithTop.some k : ℕ∞)
      rw [hcast, Nat.cast_le]
      omega

/-- For any coordinate-increment CuSum rule and any `ν ≥ 1`, the conditional expected
post-change delay at `ν` is bounded above by the `ν = 1` ARL under the shifted post-change
law `j ↦ P₁ (ν - 1 + j)`. -/
theorem condDelayEssSup_cusumStoppingTime_le_arl_one {g : ℝ → ℝ} (hg : Measurable g)
    (b : ℝ) (P₀ P₁ : ℕ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)]
    {ν : ℕ} (hν : 1 ≤ ν) :
    condDelayEssSup P₀ P₁ ν (cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ g (ω n)) b) ≤
      arl (changePointMeasure P₀ (fun j ↦ P₁ (ν - 1 + j)) 1)
        (cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ g (ω n)) b) := by
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ g (ω n)
  let τ := cusumStoppingTime Z b
  let P := changePointMeasure P₀ P₁ ν
  let φ : (ℕ → ℝ) → (ℕ → ℝ) := fun ω j ↦ ω (ν - 1 + j)
  have hτ_st : IsStoppingTime obsFiltration τ :=
    isStoppingTime_cusumStoppingTime
      (fun n ↦ hg.stronglyMeasurable.comp_measurable (measurable_obsFiltration_succ n)) b
  have hτ_enn : Measurable fun ω : ℕ → ℝ ↦ ENat.toENNReal (τ ω) :=
    (measurable_of_countable _).comp hτ_st.measurable'
  have hφ_meas : Measurable φ := Measurable.of_eval fun j ↦ measurable_pi_apply (ν - 1 + j)
  have hmap_eq : P.map φ = changePointMeasure P₀ (fun j ↦ P₁ (ν - 1 + j)) 1 := by
    have hprob : ∀ t : ℕ, IsProbabilityMeasure (if t + 1 < ν then P₀ t else P₁ t) := fun t ↦ by
      split_ifs <;> infer_instance
    rw [show P = Measure.infinitePi (fun t ↦ if t + 1 < ν then P₀ t else P₁ t) from
        changePointMeasure_def P₀ P₁ ν,
      Measure.map_infinitePi_infinitePi_of_inj (f := fun j ↦ ν - 1 + j)
        (fun _ _ h ↦ Nat.add_left_cancel h),
      changePointMeasure_one]
    congr 1; funext j
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hindep :
      Indep (obsFiltration (ν - 1)) (MeasurableSpace.comap φ inferInstance) P := by
    let m : ℕ → MeasurableSpace (ℕ → ℝ) := fun k ↦
      MeasurableSpace.comap (fun ω : ℕ → ℝ ↦ ω k) inferInstance
    have hm_le : ∀ k : ℕ, m k ≤ MeasurableSpace.pi := fun k ↦ (measurable_pi_apply k).comap_le
    have hm_ind : iIndep m P :=
      (iIndepFun_iff_iIndep _ _ _).mp (iIndepFun_changePointMeasure P₀ P₁ ν)
    have hdisj := indep_iSup_of_disjoint hm_le hm_ind (Set.Iio_disjoint_Ici (a := ν - 1) le_rfl)
    have hobs_le : obsFiltration (ν - 1) ≤ ⨆ k ∈ Iio (ν - 1), m k := by
      rw [obsFiltration_def, prefixFiltration_def]
      exact iSup_le fun k ↦ iSup_le fun hk ↦ le_iSup₂ (f := fun k _ ↦ m k) k hk
    have htail_le : MeasurableSpace.comap φ inferInstance ≤ ⨆ k ∈ Ici (ν - 1), m k := by
      change MeasurableSpace.comap φ MeasurableSpace.pi ≤ ⨆ k ∈ Ici (ν - 1), m k
      rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
      refine iSup_le fun j ↦ ?_
      rw [MeasurableSpace.comap_comp]
      exact le_iSup₂ (f := fun k _ ↦ m k) (ν - 1 + j) (Nat.le_add_right _ _)
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hdisj htail_le) hobs_le
  rw [condDelayEssSup_def]
  refine iSup₂_le fun A hA ↦ iSup_le fun hPA ↦ ?_
  have hA_amb : MeasurableSet A := obsFiltration.le (ν - 1) A hA
  have hprod : ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * ENat.toENNReal (τ (φ ω)) ∂P =
      (∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P) *
        ∫⁻ ω, ENat.toENNReal (τ (φ ω)) ∂P :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (obsFiltration.le (ν - 1)) hφ_meas.comap_le hindep
      (measurable_const.indicator hA) (hτ_enn.comp (Measurable.of_comap_le le_rfl))
  have h_shift_arl : ∫⁻ ω, ENat.toENNReal (τ (φ ω)) ∂P =
      arl (changePointMeasure P₀ (fun j ↦ P₁ (ν - 1 + j)) 1) τ := by
    rw [arl_def, ← hmap_eq, lintegral_map hτ_enn hφ_meas]
  have h_le_prod : ∫⁻ ω in A, postChangeDelay ν τ ω ∂P ≤
      P A * arl (changePointMeasure P₀ (fun j ↦ P₁ (ν - 1 + j)) 1) τ := by
    calc ∫⁻ ω in A, postChangeDelay ν τ ω ∂P
        ≤ ∫⁻ ω in A, ENat.toENNReal (τ (φ ω)) ∂P :=
          setLIntegral_mono (hτ_enn.comp hφ_meas) fun ω _ ↦
            postChangeDelay_cusumStoppingTime_le_shift b ν hν ω
      _ = ∫⁻ ω, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * ENat.toENNReal (τ (φ ω)) ∂P := by
          rw [← lintegral_indicator hA_amb]
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : ω ∈ A <;> simp [hω]
      _ = P A * arl (changePointMeasure P₀ (fun j ↦ P₁ (ν - 1 + j)) 1) τ := by
          rw [hprod, lintegral_indicator hA_amb, setLIntegral_one, h_shift_arl]
  exact (ENNReal.div_le_iff hPA (measure_ne_top P A)).mpr (by rwa [mul_comm])

/-- Exact worst-case change-point reduction to `ν = 1` (Section IV, line 781): for any
stationary pair `(P₀, P₁)` and any coordinate-increment CuSum stopping rule,
`WADD(P₀, P₁, τ) = 𝔼_1^{P₀, P₁}[τ]`. -/
theorem wadd_stationary_cusumStoppingTime_eq_arl_one {g : ℝ → ℝ} (hg : Measurable g)
    (b : ℝ) (P₀ P₁ : Measure ℝ) [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] :
    wadd (fun _ ↦ P₀) (fun _ ↦ P₁)
        (cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ g (ω n)) b) =
      arl (changePointMeasure (fun _ ↦ P₀) (fun _ ↦ P₁) 1)
        (cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ g (ω n)) b) := by
  refine le_antisymm ?_ (arl_one_le_wadd _ _ _)
  rw [wadd_def]
  exact iSup₂_le fun ν hν ↦ condDelayEssSup_cusumStoppingTime_le_arl_one hg b _ _ hν

/-- Section IV `ν = 1` worst-case reduction specialized to CuSum (`cusumRule`). -/
theorem wadd_stationary_cusumRule_eq_arl_one (tP₀ tP₁ : Measure ℝ) (b : ℝ)
    (P₀ P₁ : Measure ℝ) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    wadd (fun _ ↦ P₀) (fun _ ↦ P₁) (cusumRule tP₀ tP₁ b) =
      arl (changePointMeasure (fun _ ↦ P₀) (fun _ ↦ P₁) 1) (cusumRule tP₀ tP₁ b) := by
  rw [cusumRule_def]
  exact wadd_stationary_cusumStoppingTime_eq_arl_one (measurable_llr tP₁ tP₀) b P₀ P₁

/-- Section IV `ν = 1` worst-case reduction specialized to the MCT rule (`mctRule`). -/
theorem wadd_stationary_mctRule_eq_arl_one (μ₀ η b : ℝ)
    (P₀ P₁ : Measure ℝ) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] :
    wadd (fun _ ↦ P₀) (fun _ ↦ P₁) (mctRule μ₀ η b) =
      arl (changePointMeasure (fun _ ↦ P₀) (fun _ ↦ P₁) 1) (mctRule μ₀ η b) := by
  have heq : mctRule μ₀ η b =
      cusumStoppingTime (fun n (ω : ℕ → ℝ) ↦ (fun x : ℝ ↦ x - (μ₀ + η) / 2) (ω n)) b := by
    rw [mctRule_def]
    congr 1; funext n ω
    exact mctIncrement_apply μ₀ η n ω
  rw [heq]
  exact wadd_stationary_cusumStoppingTime_eq_arl_one
    (measurable_id.sub measurable_const) b P₀ P₁

/-- Unconditional expected post-change delay at any fixed change-point `ν ≥ 1` lower-bounds
`wadd P₀ P₁ τ` (Section IV, line 819 for `scanRule`). -/
theorem expected_postChangeDelay_le_wadd (P₀ P₁ : ℕ → Measure ℝ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)]
    {ν : ℕ} (hν : 1 ≤ ν) (τ : (ℕ → ℝ) → WithTop ℕ) :
    ∫⁻ ω, postChangeDelay ν τ ω ∂changePointMeasure P₀ P₁ ν ≤ wadd P₀ P₁ τ :=
  (lintegral_postChangeDelay_le_condDelayEssSup P₀ P₁ ν τ).trans
    (condDelayEssSup_le_wadd P₀ P₁ hν τ)

end ShiftDominance

/-! ### Shared MCT increment independence, boundedness, and mean helpers -/

section MCTHelpers

/-- Under `changePointMeasure P₀ P₁ 1`, the centered MCT increments `mctIncrement μ₀ η` are
mutually independent. -/
theorem mctIncrement_iIndepFun (P₀ P₁ : ℕ → Measure ℝ) (μ₀ η : ℝ)
    [∀ t, IsProbabilityMeasure (P₀ t)] [∀ t, IsProbabilityMeasure (P₁ t)] :
    iIndepFun (mctIncrement μ₀ η) (changePointMeasure P₀ P₁ 1) := by
  have heq : mctIncrement μ₀ η = fun k ω ↦ (fun x : ℝ ↦ x - (μ₀ + η) / 2) (ω k) := by
    funext k ω; exact mctIncrement_apply μ₀ η k ω
  rw [heq]
  exact (iIndepFun_changePointMeasure P₀ P₁ 1).comp
    (fun _ x ↦ x - (μ₀ + η) / 2) (fun _ ↦ measurable_id.sub measurable_const)

/-- Under `changePointMeasure P₀ P₁ 1` with `P₁ t ∈ boundedMeanThresholdClass η`, each increment
`mctIncrement μ₀ η k` lies almost surely in `Icc (-((μ₀ + η) / 2)) (1 - (μ₀ + η) / 2)`. -/
theorem mctIncrement_ae_mem_Icc {P₀ P₁ : ℕ → Measure ℝ} {μ₀ η : ℝ}
    [∀ t, IsProbabilityMeasure (P₀ t)] (hP₁ : ∀ t, P₁ t ∈ boundedMeanThresholdClass η) (k : ℕ) :
    ∀ᵐ ω ∂changePointMeasure P₀ P₁ 1,
      mctIncrement μ₀ η k ω ∈ Icc (-((μ₀ + η) / 2)) (1 - (μ₀ + η) / 2) := by
  have _ : ∀ t, IsProbabilityMeasure (P₁ t) :=
    fun t ↦ (mem_boundedMeanThresholdClass_iff.mp (hP₁ t)).1
  have hsupp := (mem_boundedMeanThresholdClass_iff.mp (hP₁ k)).2.1
  have hmap : (changePointMeasure P₀ P₁ 1).map (fun ω : ℕ → ℝ ↦ ω k) = P₁ k := by
    simp [map_eval_changePointMeasure]
  have hae_coord : ∀ᵐ ω ∂changePointMeasure P₀ P₁ 1, ω k ∈ Icc (0 : ℝ) 1 := by
    rw [← hmap] at hsupp
    exact ae_of_ae_map (measurable_pi_apply k).aemeasurable hsupp
  filter_upwards [hae_coord] with ω hω
  rw [mctIncrement_apply]
  exact ⟨by linarith [hω.1], by linarith [hω.2]⟩

/-- Expectation of `mctIncrement μ₀ η k` under `changePointMeasure P₀ P₁ 1`. -/
theorem mctIncrement_integral_eq {P₀ P₁ : ℕ → Measure ℝ} {μ₀ η : ℝ}
    [∀ t, IsProbabilityMeasure (P₀ t)] (hP₁ : ∀ t, P₁ t ∈ boundedMeanThresholdClass η) (k : ℕ) :
    ∫ ω, mctIncrement μ₀ η k ω ∂changePointMeasure P₀ P₁ 1 = (∫ x, x ∂P₁ k) - (μ₀ + η) / 2 := by
  have _ : ∀ t, IsProbabilityMeasure (P₁ t) :=
    fun t ↦ (mem_boundedMeanThresholdClass_iff.mp (hP₁ t)).1
  have hmap : (changePointMeasure P₀ P₁ 1).map (fun ω : ℕ → ℝ ↦ ω k) = P₁ k := by
    simp [map_eval_changePointMeasure]
  have hint_id : Integrable (fun x : ℝ ↦ x) (P₁ k) :=
    (mem_meanThresholdClass_iff.mp
      (boundedMeanThresholdClass_subset_meanThresholdClass η (hP₁ k))).2.1
  have hint_eq : ∫ ω, (fun x : ℝ ↦ x - (μ₀ + η) / 2) (ω k) ∂changePointMeasure P₀ P₁ 1 =
      ∫ x, x - (μ₀ + η) / 2 ∂P₁ k := by
    rw [← hmap, integral_map (measurable_pi_apply k).aemeasurable
      ((measurable_id' : Measurable fun x : ℝ ↦ x).sub measurable_const).aestronglyMeasurable]
  calc ∫ ω, mctIncrement μ₀ η k ω ∂changePointMeasure P₀ P₁ 1
      = ∫ ω, (fun x : ℝ ↦ x - (μ₀ + η) / 2) (ω k) ∂changePointMeasure P₀ P₁ 1 := by
          simp_rw [mctIncrement_apply]
    _ = ∫ x, x - (μ₀ + η) / 2 ∂P₁ k := hint_eq
    _ = (∫ x, x ∂P₁ k) - (μ₀ + η) / 2 := by
        rw [integral_sub hint_id (integrable_const _), integral_const, probReal_univ,
          smul_eq_mul, one_mul]

end MCTHelpers

/-! ### Appendix Lemma 3.4 (`\label{sprt-finite}`): Finite expected post-change delay of MCT -/

section Lemma34

/-- Supplementary one-sided exit time `τ̄'(b) = inf {t ≥ 1 : S_t ≥ b}` used in the Appendix
proof of Lemma 3.4 (`\label{sprt-finite}`, line 1049). -/
noncomputable def oneSidedExitTime (μ₀ η b : ℝ) (ω : ℕ → ℝ) : WithTop ℕ :=
  sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 ≤ t ∧ b ≤ mctPartialSum μ₀ η t ω})

/-- Definitional formula for `oneSidedExitTime`. -/
theorem oneSidedExitTime_def (μ₀ η b : ℝ) (ω : ℕ → ℝ) :
    oneSidedExitTime μ₀ η b ω =
      sInf ((Nat.cast : ℕ → WithTop ℕ) '' {t : ℕ | 1 ≤ t ∧ b ≤ mctPartialSum μ₀ η t ω}) := by
  rfl

/-- `oneSidedExitTime` is always at least `1`. -/
theorem one_le_oneSidedExitTime (μ₀ η b : ℝ) (ω : ℕ → ℝ) :
    (1 : WithTop ℕ) ≤ oneSidedExitTime μ₀ η b ω := by
  rw [oneSidedExitTime_def]
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  exact Nat.cast_le.mpr ht.1

/-- Characterization of `oneSidedExitTime μ₀ η b ω ≤ n`. -/
theorem oneSidedExitTime_le_iff {μ₀ η b : ℝ} {n : ℕ} {ω : ℕ → ℝ} :
    oneSidedExitTime μ₀ η b ω ≤ (n : WithTop ℕ) ↔
      ∃ t, 1 ≤ t ∧ t ≤ n ∧ b ≤ mctPartialSum μ₀ η t ω := by
  classical
  rw [oneSidedExitTime_def]
  let S : Set ℕ := {t : ℕ | 1 ≤ t ∧ b ≤ mctPartialSum μ₀ η t ω}
  change sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) ≤ (n : WithTop ℕ) ↔
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ b ≤ mctPartialSum μ₀ η t ω
  constructor
  · intro hle
    by_cases hne : S.Nonempty
    · have hmem := Nat.sInf_mem hne
      have h_eq : sInf ((Nat.cast : ℕ → WithTop ℕ) '' S) = ((sInf S : ℕ) : WithTop ℕ) := by
        refine le_antisymm (sInf_le (Set.mem_image_of_mem _ hmem)) (le_sInf ?_)
        rintro _ ⟨t, ht, rfl⟩
        exact Nat.cast_le.mpr (Nat.sInf_le ht)
      rw [h_eq, Nat.cast_le] at hle
      exact ⟨_, hmem.1, hle, hmem.2⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Set.image_empty, sInf_empty, top_le_iff] at hle
      exact absurd hle WithTop.coe_ne_top
  · rintro ⟨t, ht1, htn, hge⟩
    have htS : t ∈ S := ⟨ht1, hge⟩
    exact (sInf_le (Set.mem_image_of_mem (Nat.cast : ℕ → WithTop ℕ) htS)).trans
      (Nat.cast_le.mpr htn)

/-- `oneSidedExitTime μ₀ η b` is an `obsFiltration`-stopping time. -/
theorem isStoppingTime_oneSidedExitTime (μ₀ η b : ℝ) :
    IsStoppingTime obsFiltration (oneSidedExitTime μ₀ η b) := by
  intro n
  have hset : {ω : ℕ → ℝ | oneSidedExitTime μ₀ η b ω ≤ (n : WithTop ℕ)} =
      ⋃ t ∈ Finset.Icc 1 n, {ω | b ≤ mctPartialSum μ₀ η t ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, oneSidedExitTime_le_iff, Set.mem_iUnion, Finset.mem_Icc,
      exists_prop, and_assoc]
  change MeasurableSet[obsFiltration n]
    {ω : ℕ → ℝ | oneSidedExitTime μ₀ η b ω ≤ (n : WithTop ℕ)}
  rw [hset]
  refine Finset.measurableSet_biUnion _ fun t ht ↦ ?_
  have htn : t ≤ n := (Finset.mem_Icc.mp ht).2
  have hmS : Measurable[obsFiltration n] (mctPartialSum μ₀ η t) := by
    have heq : mctPartialSum μ₀ η t = fun ω ↦ ∑ k ∈ Finset.range t, (ω k - (μ₀ + η) / 2) :=
      funext (mctPartialSum_apply μ₀ η t)
    rw [heq]
    exact Finset.measurable_sum (Finset.range t) fun k hk ↦
      (measurable_obsFiltration_of_lt ((Finset.mem_range.mp hk).trans_le htn)).sub
        measurable_const
  exact measurableSet_Ici.preimage hmS

/-- Pointwise comparison `mctRule μ₀ η b ω ≤ oneSidedExitTime μ₀ η b ω`. -/
theorem mctRule_le_oneSidedExitTime (μ₀ η b : ℝ) (ω : ℕ → ℝ) :
    mctRule μ₀ η b ω ≤ oneSidedExitTime μ₀ η b ω := by
  rw [oneSidedExitTime_def]
  refine le_sInf ?_
  rintro _ ⟨t, ht, rfl⟩
  rw [mctRule_def, cusumStoppingTime_le_iff]
  refine ⟨t, le_rfl, le_trans ht.2 ?_⟩
  rw [mctPartialSum_def, partialSumProcess_def]
  exact sum_range_le_cusumProcess (mctIncrement μ₀ η) t ω

/-- Hoeffding tail bound on `oneSidedExitTime`: whenever `0 < b`, `μ₀ < η`,
`∀ t, P₁ t ∈ boundedMeanThresholdClass η`, and `b < t * deltaGap μ₀ η`,
`P.real {ω | t < oneSidedExitTime μ₀ η b ω} ≤ exp (-2 * (t * Δ - b)^2 / t)`. -/
theorem oneSidedExitTime_prob_gt_le {μ₀ η b : ℝ} {P₀ P₁ : ℕ → Measure ℝ}
    [∀ t, IsProbabilityMeasure (P₀ t)]
    (hP₁ : ∀ t, P₁ t ∈ boundedMeanThresholdClass η)
    (hη : μ₀ < η) (hb : 0 < b) {t : ℕ}
    (ht : b < (t : ℝ) * deltaGap μ₀ η) :
    let P := changePointMeasure P₀ P₁ 1
    P.real {ω | (t : WithTop ℕ) < oneSidedExitTime μ₀ η b ω} ≤
      Real.exp (-2 * ((t : ℝ) * deltaGap μ₀ η - b) ^ 2 / t) := by
  have _ : ∀ k, IsProbabilityMeasure (P₁ k) :=
    fun k ↦ (mem_boundedMeanThresholdClass_iff.mp (hP₁ k)).1
  let P := changePointMeasure P₀ P₁ 1
  let Δ := deltaGap μ₀ η
  have hΔ : 0 < Δ := by dsimp [Δ]; rw [deltaGap_def]; linarith
  have ht_pos : 1 ≤ t := by
    by_contra hle
    have ht0 : t = 0 := by omega
    rw [ht0, Nat.cast_zero, zero_mul] at ht
    linarith
  have hmean_ge : ∀ k : ℕ, Δ ≤ ∫ ω, mctIncrement μ₀ η k ω ∂P := fun k ↦ by
    rw [mctIncrement_integral_eq hP₁ k]
    dsimp [Δ]; rw [deltaGap_def]
    linarith [(mem_boundedMeanThresholdClass_iff.mp (hP₁ k)).2.2]
  have hsub_set : {ω | (t : WithTop ℕ) < oneSidedExitTime μ₀ η b ω} ⊆
      {ω | ∑ k ∈ Finset.range t, (mctIncrement μ₀ η k ω - ∫ ω', mctIncrement μ₀ η k ω' ∂P) ≤
        -((t : ℝ) * Δ - b)} := by
    intro ω hω
    have hS_lt : mctPartialSum μ₀ η t ω < b := by
      by_contra hge
      push Not at hge
      exact hω.not_ge (oneSidedExitTime_le_iff.mpr ⟨t, ht_pos, le_rfl, hge⟩)
    have hsum_mean : (t : ℝ) * Δ ≤
        ∑ k ∈ Finset.range t, ∫ ω', mctIncrement μ₀ η k ω' ∂P := by
      calc (t : ℝ) * Δ = ∑ _k ∈ Finset.range t, Δ := by simp
        _ ≤ ∑ k ∈ Finset.range t, ∫ ω', mctIncrement μ₀ η k ω' ∂P :=
            Finset.sum_le_sum fun k _ ↦ hmean_ge k
    have hsum_Z : ∑ k ∈ Finset.range t, mctIncrement μ₀ η k ω = mctPartialSum μ₀ η t ω := by
      rw [mctPartialSum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ mctIncrement_apply μ₀ η k ω
    change ∑ k ∈ Finset.range t, (mctIncrement μ₀ η k ω - ∫ ω', mctIncrement μ₀ η k ω' ∂P) ≤
      -((t : ℝ) * Δ - b)
    rw [Finset.sum_sub_distrib, hsum_Z]
    linarith
  have hhoeff := hoeffding_sum_sub_integral_le_neg_le (s := Finset.range t)
    (mctIncrement_iIndepFun P₀ P₁ μ₀ η)
    (fun k _ ↦ (measurable_mctIncrement μ₀ η k).aemeasurable)
    (fun k _ ↦ mctIncrement_ae_mem_Icc hP₁ k)
    (by linarith : -((μ₀ + η) / 2) ≤ 1 - (μ₀ + η) / 2)
    (by linarith : 0 ≤ (t : ℝ) * Δ - b)
  refine (measureReal_mono hsub_set (measure_ne_top _ _)).trans (hhoeff.trans_eq ?_)
  have hdiff : (1 - (μ₀ + η) / 2 - -((μ₀ + η) / 2)) ^ 2 = (1 : ℝ) := by ring
  rw [hdiff, Finset.card_range, mul_one]

/-- **Appendix Lemma 3.4 (`sprt_finite` for `oneSidedExitTime`)**: under
`∀ t, P₁ t ∈ boundedMeanThresholdClass η` and `μ₀ < η`, for any `0 < b`,
`𝔼_1^{P₀, P₁}[τ̄'(b)] < ∞`. -/
theorem sprt_finite_oneSidedExitTime {μ₀ η b : ℝ} {P₀ P₁ : ℕ → Measure ℝ}
    [∀ t, IsProbabilityMeasure (P₀ t)]
    (hP₁ : ∀ t, P₁ t ∈ boundedMeanThresholdClass η)
    (hη : μ₀ < η) (hb : 0 < b) :
    arl (changePointMeasure P₀ P₁ 1) (oneSidedExitTime μ₀ η b) ≠ ⊤ := by
  have _ : ∀ k, IsProbabilityMeasure (P₁ k) :=
    fun k ↦ (mem_boundedMeanThresholdClass_iff.mp (hP₁ k)).1
  let P := changePointMeasure P₀ P₁ 1
  let Δ := deltaGap μ₀ η
  have hΔ : 0 < Δ := by dsimp [Δ]; rw [deltaGap_def]; linarith
  let t₀ : ℕ := Nat.ceil (2 * b / Δ) + 1
  let r : ℝ := Real.exp (-(Δ ^ 2 / 2))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have htail : ∀ t : ℕ, t₀ ≤ t →
      P {ω | (t : WithTop ℕ) < oneSidedExitTime μ₀ η b ω} ≤ ENNReal.ofReal (r ^ t) := by
    intro t ht
    have ht_pos : 1 ≤ t := (by omega : 1 ≤ t₀).trans ht
    have ht_real_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht_pos
    have ht_ge : 2 * b / Δ ≤ t :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : t₀ - 1 ≤ t))
    have h2b : 2 * b ≤ (t : ℝ) * Δ := (div_le_iff₀ hΔ).mp ht_ge
    have hprob := oneSidedExitTime_prob_gt_le (P₀ := P₀) (P₁ := P₁) hP₁ hη hb
      (by linarith : b < (t : ℝ) * Δ)
    have hhalf : (t : ℝ) * Δ / 2 ≤ (t : ℝ) * Δ - b := by linarith
    have hexp_le : -2 * ((t : ℝ) * Δ - b) ^ 2 / t ≤ -(Δ ^ 2 / 2) * t := by
      have hsq : ((t : ℝ) * Δ / 2) ^ 2 ≤ ((t : ℝ) * Δ - b) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hhalf 2
      rw [div_le_iff₀ ht_real_pos]
      nlinarith
    have hle_r : Real.exp (-2 * ((t : ℝ) * Δ - b) ^ 2 / t) ≤ r ^ t := by
      rw [show r ^ t = Real.exp (-(Δ ^ 2 / 2) * t) by
        dsimp [r]; rw [← Real.exp_nat_mul]; ring_nf]
      exact Real.exp_le_exp.mpr hexp_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact ENNReal.ofReal_le_ofReal (hprob.trans hle_r)
  have hsplit : ∀ t : ℕ, P {ω | (t : WithTop ℕ) < oneSidedExitTime μ₀ η b ω} ≤
      (if t < t₀ then (1 : ℝ≥0∞) else 0) + (ENNReal.ofReal r) ^ t := fun t ↦ by
    by_cases hlt : t < t₀
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_add, ← ENNReal.ofReal_pow hr_pos.le]
      exact htail t (not_lt.mp hlt)
  rw [arl_def, lintegral_toENNReal_eq_tsum_measure_gt P
    (isStoppingTime_oneSidedExitTime μ₀ η b).measurable']
  have hsum_le : ∑' t : ℕ, P {ω | (t : WithTop ℕ) < oneSidedExitTime μ₀ η b ω} ≤
      (∑' t : ℕ, if t < t₀ then (1 : ℝ≥0∞) else 0) + ∑' t : ℕ, (ENNReal.ofReal r) ^ t := by
    rw [← tsum_add]
    exact tsum_le_tsum hsplit
  have hfin1 : (∑' t : ℕ, if t < t₀ then (1 : ℝ≥0∞) else 0) < ⊤ := by
    have heq : (∑' t : ℕ, if t < t₀ then (1 : ℝ≥0∞) else 0) = (t₀ : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range t₀)]
      · refine (Finset.sum_congr rfl fun k hk ↦
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hk) h).trans ?_
        simp
      · intro k hk; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by simpa using hk)
    rw [heq]; exact ENNReal.natCast_lt_top t₀
  have hfin2 : (∑' t : ℕ, (ENNReal.ofReal r) ^ t) < ⊤ := by
    rw [ENNReal.tsum_geometric, lt_top_iff_ne_top, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hr_lt1)).ne'
  exact (hsum_le.trans_lt (ENNReal.add_lt_top.mpr ⟨hfin1, hfin2⟩)).ne

/-- **Appendix Lemma 3.4 (`sprt_finite`)**: under `∀ t, P₁ t ∈ boundedMeanThresholdClass η` and
`μ₀ < η`, for any `0 < b`, `𝔼_1^{P₀, P₁}[τ(b)] < ∞`, `τ(b) < ⊤` almost surely, and
`(τ(b) ·).untopA` is `ℙ_1^{P₀, P₁}`-integrable. -/
theorem sprt_finite {μ₀ η b : ℝ} {P₀ P₁ : ℕ → Measure ℝ}
    [∀ t, IsProbabilityMeasure (P₀ t)]
    (hP₁ : ∀ t, P₁ t ∈ boundedMeanThresholdClass η)
    (hη : μ₀ < η) (hb : 0 < b) :
    let P := changePointMeasure P₀ P₁ 1
    arl P (mctRule μ₀ η b) ≠ ⊤ ∧ (∀ᵐ ω ∂P, mctRule μ₀ η b ω ≠ ⊤) ∧
      Integrable (fun ω ↦ ((mctRule μ₀ η b ω).untopA : ℝ)) P := by
  have _ : ∀ k, IsProbabilityMeasure (P₁ k) :=
    fun k ↦ (mem_boundedMeanThresholdClass_iff.mp (hP₁ k)).1
  let P := changePointMeasure P₀ P₁ 1
  have harl_ne_top : arl P (mctRule μ₀ η b) ≠ ⊤ := by
    have hle : arl P (mctRule μ₀ η b) ≤ arl P (oneSidedExitTime μ₀ η b) := by
      rw [arl_def, arl_def]
      exact lintegral_mono fun ω ↦ ENat.toENNReal_mono (mctRule_le_oneSidedExitTime μ₀ η b ω)
    exact ne_top_of_le_ne_top (sprt_finite_oneSidedExitTime hP₁ hη hb) hle
  have harl_lt : ∫⁻ ω, ENat.toENNReal (mctRule μ₀ η b ω) ∂P ≠ ⊤ := by
    simpa only [arl_def] using harl_ne_top
  have hae : ∀ᵐ ω ∂P, mctRule μ₀ η b ω ≠ ⊤ :=
    (isStoppingTime_mctRule μ₀ η b).ae_ne_top_of_lintegral_toENNReal_ne_top harl_lt
  have hm_untop : Measurable fun ω ↦ (mctRule μ₀ η b ω).untopA :=
    (isStoppingTime_mctRule μ₀ η b).measurable'.untopA
  have hm : Measurable fun ω ↦ ((mctRule μ₀ η b ω).untopA : ℝ) :=
    measurable_from_nat.comp hm_untop
  have hint : Integrable (fun ω ↦ ((mctRule μ₀ η b ω).untopA : ℝ)) P := by
    refine ⟨hm.stronglyMeasurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)).mpr ?_⟩
    have hcongr : (fun ω ↦ ENNReal.ofReal ((mctRule μ₀ η b ω).untopA : ℝ)) =ᵐ[P]
        fun ω ↦ ENat.toENNReal (mctRule μ₀ η b ω) := by
      filter_upwards [hae] with ω hω
      cases hτ : mctRule μ₀ η b ω with
      | top => exact absurd hτ hω
      | coe k =>
        have h1 : ((WithTop.some k : WithTop ℕ).untopA : ℝ) = (k : ℝ) := rfl
        have h2 : ENat.toENNReal (WithTop.some k : ℕ∞) = (k : ℝ≥0∞) := by
          change ENat.toENNReal (k : ℕ∞) = (k : ℝ≥0∞)
          exact ENat.toENNReal_coe k
        change ENNReal.ofReal ((WithTop.some k : WithTop ℕ).untopA : ℝ) =
          ENat.toENNReal (WithTop.some k : ℕ∞)
        rw [h1, h2, ENNReal.ofReal_natCast]
    rw [lintegral_congr_ae hcongr]
    exact lt_top_iff_ne_top.mpr harl_lt
  exact ⟨harl_ne_top, hae, hint⟩

end Lemma34

/-! ### Appendix Lemma 3.5 (`\label{walds_non_stat}`): Non-stationary Wald lower inequality -/

section Lemma35

/-- **Appendix Lemma 3.5 (`walds_non_stat`)**: if `Z : ℕ → Ω → ℝ` are independent integrable
variables under a probability measure `P` with `Δ ≤ ∫ ω, Z k ω ∂P` and uniform `L¹` bound
`∀ k, ∫ ω, |Z k ω| ∂P ≤ C`, and `T` is a stopping time for `prefixFiltration Z hZ_meas` with
`𝔼[T] < ∞`, then `S_T` is `P`-integrable and `Δ * 𝔼[T] ≤ 𝔼[S_T]`. -/
theorem walds_non_stat {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k)) (hindep : iIndepFun Z P)
    (hZ_int : ∀ k, Integrable (Z k) P) {Δ : ℝ} (hmean : ∀ k, Δ ≤ ∫ ω, Z k ω ∂P)
    (hbdd : ∃ C : ℝ, ∀ k, ∫ ω, |Z k ω| ∂P ≤ C) {T : Ω → WithTop ℕ}
    (hT : IsStoppingTime (prefixFiltration Z hZ_meas) T)
    (hT_int : ∫⁻ ω, ENat.toENNReal (T ω) ∂P ≠ ⊤) :
    Integrable (stoppedValue (partialSumProcess Z) T) P ∧
      Δ * (∫⁻ ω, ENat.toENNReal (T ω) ∂P).toReal ≤
        ∫ ω, stoppedValue (partialSumProcess Z) T ω ∂P := by
  let ℱ := prefixFiltration Z hZ_meas
  rcases hbdd with ⟨C, hC_bdd⟩
  have hC_nn : 0 ≤ C := (integral_nonneg fun _ ↦ abs_nonneg _).trans (hC_bdd 0)
  have hZ_sm : ∀ k, StronglyMeasurable[ℱ (k + 1)] (Z k) :=
    fun k ↦ (measurable_prefixFiltration_succ Z hZ_meas k).stronglyMeasurable
  have hindep_F : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (Z k) inferInstance) P :=
    hindep.indep_prefixFiltration hZ_meas
  have hcond_abs : ∀ k, P[fun ω ↦ |Z k ω| | ℱ k] ≤ᵐ[P] fun _ ↦ C := fun k ↦ by
    filter_upwards [condExp_comp_of_indep hZ_sm hindep_F (fun x ↦ |x|) measurable_norm k] with
      ω hω
    exact hω.trans_le (hC_bdd k)
  have hS_int : Integrable (stoppedValue (partialSumProcess Z) T) P :=
    integrable_stoppedValue_partialSumProcess hZ_sm hZ_int ⟨C, hC_nn, hcond_abs⟩ hT hT_int
  have hcond_mean : ∀ k, (fun _ : Ω ↦ Δ) ≤ᵐ[P] P[Z k | ℱ k] := fun k ↦ by
    filter_upwards [condExp_comp_of_indep hZ_sm hindep_F id measurable_id k] with ω hω
    exact (hmean k).trans_eq hω.symm
  have hsub := submartingale_partialSumProcess_sub_mul hZ_sm hZ_int hcond_mean
  let G : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ, {ω' | (k : WithTop ℕ) < T ω'}.indicator
    (fun ω' ↦ ENNReal.ofReal |Z k ω'|) ω
  have hMk : ∀ k : ℕ, MeasurableSet {ω | (k : WithTop ℕ) < T ω} :=
    fun k ↦ ℱ.le k _ (hT.measurableSet_gt k)
  have hfk_meas : ∀ k : ℕ, Measurable (fun ω ↦ {ω' | (k : WithTop ℕ) < T ω'}.indicator
      (fun ω' ↦ ENNReal.ofReal |Z k ω'|) ω) := fun k ↦
    (ENNReal.measurable_ofReal.comp (hZ_meas k).norm).indicator (hMk k)
  have hG_meas : Measurable G := Measurable.tsum hfk_meas
  have hG_step : ∀ k : ℕ, ∫⁻ ω, {ω' | (k : WithTop ℕ) < T ω'}.indicator
      (fun ω' ↦ ENNReal.ofReal |Z k ω'|) ω ∂P ≤
        ENNReal.ofReal C * P {ω | (k : WithTop ℕ) < T ω} := fun k ↦ by
    have habs_int : Integrable (fun ω ↦ |Z k ω|) P := (hZ_int k).abs
    rw [lintegral_indicator (hMk k),
      ← ofReal_integral_eq_lintegral_ofReal habs_int.integrableOn
        (ae_of_all _ fun _ ↦ abs_nonneg _)]
    have hset : ∫ ω in {ω | (k : WithTop ℕ) < T ω}, |Z k ω| ∂P ≤
        C * P.real {ω | (k : WithTop ℕ) < T ω} := by
      calc ∫ ω in {ω | (k : WithTop ℕ) < T ω}, |Z k ω| ∂P
          = ∫ ω in {ω | (k : WithTop ℕ) < T ω}, P[fun ω' ↦ |Z k ω'| | ℱ k] ω ∂P :=
            (setIntegral_condExp (ℱ.le k) habs_int (hT.measurableSet_gt k)).symm
        _ ≤ ∫ ω in {ω | (k : WithTop ℕ) < T ω}, C ∂P :=
            setIntegral_mono_ae integrable_condExp.integrableOn
              (integrableOn_const (measure_ne_top _ _)) (hcond_abs k)
        _ = C * P.real {ω | (k : WithTop ℕ) < T ω} := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc ENNReal.ofReal (∫ ω in {ω | (k : WithTop ℕ) < T ω}, |Z k ω| ∂P)
        ≤ ENNReal.ofReal (C * P.real {ω | (k : WithTop ℕ) < T ω}) := ENNReal.ofReal_le_ofReal hset
      _ = ENNReal.ofReal C * P {ω | (k : WithTop ℕ) < T ω} := by
          rw [ENNReal.ofReal_mul hC_nn, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hG_lt : ∫⁻ ω, G ω ∂P < ⊤ := by
    have hlint_le : ∫⁻ ω, G ω ∂P ≤ ENNReal.ofReal C * ∫⁻ ω, ENat.toENNReal (T ω) ∂P := by
      rw [lintegral_tsum fun k ↦ (hfk_meas k).aemeasurable,
        lintegral_toENNReal_eq_tsum_measure_gt P hT.measurable', ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum hG_step
    exact lt_of_le_of_lt hlint_le
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hT_int))
  have hG_dom : ∀ (N : ℕ) ω,
      ENNReal.ofReal |stoppedValue (partialSumProcess Z) (fun ω' ↦ min (T ω') (N : WithTop ℕ)) ω| ≤
        G ω := by
    intro N ω
    have hm_top : min (T ω) (N : WithTop ℕ) ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    lift min (T ω) (N : WithTop ℕ) to ℕ using hm_top with m hm
    have hm_le_T : (m : WithTop ℕ) ≤ T ω := le_of_eq_of_le hm (min_le_left _ _)
    have hval : stoppedValue (partialSumProcess Z) (fun ω' ↦ min (T ω') (N : WithTop ℕ)) ω =
        partialSumProcess Z m ω := by
      change partialSumProcess Z (min (T ω) (N : WithTop ℕ)).untopA ω = partialSumProcess Z m ω
      rw [← hm]; rfl
    rw [hval]
    calc ENNReal.ofReal |partialSumProcess Z m ω|
        ≤ ENNReal.ofReal (∑ k ∈ Finset.range m, |Z k ω|) :=
          ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ k ∈ Finset.range m, ENNReal.ofReal |Z k ω| :=
          ENNReal.ofReal_sum_of_nonneg fun k _ ↦ abs_nonneg _
      _ = ∑ k ∈ Finset.range m, {ω' | (k : WithTop ℕ) < T ω'}.indicator
            (fun ω' ↦ ENNReal.ofReal |Z k ω'|) ω := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_mem : ω ∈ {ω' | (k : WithTop ℕ) < T ω'} :=
            lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hk)) hm_le_T
          exact (Set.indicator_of_mem hk_mem (fun ω' ↦ ENNReal.ofReal |Z k ω'|)).symm
      _ ≤ G ω := sum_le_tsum (Finset.range m)
  have hae_G := ae_lt_top hG_meas hG_lt.ne
  have hg_int := integrable_toReal_of_lintegral_ne_top hG_meas.aemeasurable hG_lt.ne
  have hF_meas : ∀ N : ℕ,
      AEStronglyMeasurable
        (stoppedValue (partialSumProcess Z) (fun ω ↦ min (T ω) (N : WithTop ℕ))) P :=
    fun N ↦ (integrable_stoppedValue ℕ (hT.min_const N) (integrable_partialSumProcess hZ_int)
      fun _ ↦ min_le_right _ _).aestronglyMeasurable
  have hlhs := tendsto_integral_of_dominated_convergence (fun ω ↦ (G ω).toReal) hF_meas hg_int
    (fun N ↦ by
      filter_upwards [hae_G] with ω hGω
      rw [Real.norm_eq_abs, ← ENNReal.ofReal_le_iff_le_toReal hGω.ne]
      exact hG_dom N ω)
    (hT.ae_tendsto_stoppedValue_min_atTop (partialSumProcess Z) hT_int)
  have hle_N : ∀ N : ℕ,
      Δ * (∫⁻ ω, ENat.toENNReal (min (T ω) (N : WithTop ℕ)) ∂P).toReal ≤
        ∫ ω, stoppedValue (partialSumProcess Z) (fun ω' ↦ min (T ω') (N : WithTop ℕ)) ω ∂P := by
    intro N
    have hopt := hsub.expected_stoppedValue_mono (isStoppingTime_const ℱ 0) (hT.min_const N)
      (fun _ ↦ _root_.zero_le) (fun _ ↦ min_le_right _ _)
    simp only [stoppedValue_const, partialSumProcess_zero, Nat.cast_zero, zero_mul, sub_zero,
      integral_zero] at hopt
    obtain ⟨hcast_int, hcast_eq⟩ :=
      (hT.min_const N).integral_untopA_eq_toReal_lintegral_of_le (P := P) (fun _ ↦ min_le_right _ _)
    have hSN_int :
        Integrable (stoppedValue (partialSumProcess Z) (fun ω ↦ min (T ω) (N : WithTop ℕ))) P :=
      integrable_stoppedValue ℕ (hT.min_const N) (integrable_partialSumProcess hZ_int)
        fun _ ↦ min_le_right _ _
    have hcast_eq' : ∫ ω, ((min (T ω) (N : WithTop ℕ)).untopA : ℝ) ∂P =
        (∫⁻ ω, ENat.toENNReal (min (T ω) (N : WithTop ℕ)) ∂P).toReal := hcast_eq
    have hopt' : 0 ≤ ∫ ω,
        (stoppedValue (partialSumProcess Z) (fun ω' ↦ min (T ω') (N : WithTop ℕ)) ω -
          ((min (T ω) (N : WithTop ℕ)).untopA : ℝ) * Δ) ∂P := hopt
    have hsub_eq := integral_sub (f := stoppedValue (partialSumProcess Z)
        (fun ω ↦ min (T ω) (N : WithTop ℕ)))
      (g := fun ω ↦ ((min (T ω) (N : WithTop ℕ)).untopA : ℝ) * Δ)
      hSN_int (hcast_int.mul_const Δ)
    rw [hsub_eq, integral_mul_const, hcast_eq'] at hopt'
    linarith
  have hrhs := (tendsto_const_nhds (x := Δ)).mul (hT.tendsto_toReal_lintegral_min_toENNReal hT_int)
  exact ⟨hS_int, le_of_tendsto_of_tendsto' hrhs hlhs hle_N⟩

end Lemma35

end Papers.arxiv_2108_11348
