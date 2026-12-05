module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saswata Paul, Stacy Patterson, Carlos
   Varela, "Formal Guarantees of Timely Progress for Distributed Knowledge Propagation",
   arXiv:2110.12587, https://arxiv.org/abs/2110.12587, DOI: https://doi.org/10.4204/EPTCS.348.5.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12587.KnowledgeAndTAP
public import Papers.arxiv_2110_12587.MTRDelay
public import Papers.arxiv_2110_12587.MM1Processing
public import Papers.arxiv_2110_12587.TimelyProgress

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Concrete Intended-Domain Witnesses and Joint Non-Vacuity

Constructs non-degenerate intended-domain witnesses jointly inhabiting every model and main
theorem of the formalization of `arXiv:2110.12587`:

1. **Epistemic model witness**: a 2-world, 2-agent reflexive Kripke model (`Fin 2` worlds,
   `Fin 2` agents) where two distinct atoms separate the worlds while $E^2 \phi$ holds at world
   `0`, confirming non-vacuity of `epistemic_E2_implies_knows_and_knows_E`.
2. **TAP execution witnesses**: a valid completed `TAPState (Fin 2)` over `R = 2` replicas
   (`N_M = 8` exchanged messages) attaining $E^2 \phi$, alongside a valid Phase-1-only
   incomplete state demonstrating sharpness of `TAPState.IsComplete`.
3. **M/M/1 steady-state benchmark**: concrete verification at $(\lambda_a, \mu_s) = (1/2, 1)$
   giving $N_q = 1$, $T_p = 2$, and $\lambda_{P_m} = 1/2$.
4. **Joint microscopic TAP + MTR + M/M/1 probability-space witness**: constructs the genuine
   product probability space for `R = 2` replicas (`N_M = 8` TAP messages), `M = 3` MTR paths,
   $\lambda_{\mathrm{MTR}} = 1/2$, $\lambda_a = 1/2$, and $\mu_s = 1$, proving all hypotheses of
   `tap_timely_progress_bound_from_microscopic_model` simultaneously and verifying that the
   resulting timely progress lower bound at $(x, y) = (1, 1)$ lies strictly inside $(0, 1)$.

## Main results

- `Papers.arxiv_2110_12587.epistemic_twoAgent_witness`
- `Papers.arxiv_2110_12587.tap_complete_twoReplicas_witness`
- `Papers.arxiv_2110_12587.tap_incomplete_phase1_witness`
- `Papers.arxiv_2110_12587.mm1_half_one_benchmark`
- `Papers.arxiv_2110_12587.microscopic_timely_progress_witness`
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12587

open Cslib Cslib.Logic.Modal MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

/-! ### 1. Epistemic and TAP Protocol Witnesses ($R = 2$, $N_M = 8$) -/

section ProtocolWitnesses

/-- A concrete two-world, two-agent reflexive epistemic model where atom `0` ($\phi$) holds at
both worlds while atom `1` holds only at world `0` (so the two worlds are distinguishable). -/
def twoAgentEpistemicModel : Model (Fin 2) (PFunctor.linear.{0, 0} (Fin 2)) (Fin 2) where
  r _ _ _ := True
  v w a := if a = 0 then True else w = 0

/-- Concrete non-vacuity witness for `epistemic_E2_implies_knows_and_knows_E` on a nontrivial
2-agent, 2-world reflexive epistemic model (`agents = [0, 1]`). -/
theorem epistemic_twoAgent_witness :
    let m := twoAgentEpistemicModel
    let agents : List (Fin 2) := [0, 1]
    let φ : Proposition (PFunctor.linear.{0, 0} (Fin 2)) (Fin 2) := .atom 0
    let ψ : Proposition (PFunctor.linear.{0, 0} (Fin 2)) (Fin 2) := .atom 1
    Satisfies m 0 ψ ∧ ¬ Satisfies m 1 ψ ∧
      Satisfies m 0 (everyoneKnowsTwice agents φ) ∧
      (∀ i ∈ agents,
        Satisfies m 0 (epistemicKnows i φ) ∧
          Satisfies m 0 (epistemicKnows i (everyoneKnows agents φ))) := by
  intro m agents φ ψ
  have hE : ∀ w : Fin 2, Satisfies m w (everyoneKnows agents φ) := by
    intro w
    rw [satisfies_everyoneKnows_iff]
    intro i _
    rw [satisfies_epistemicKnows_iff]
    intro w' _
    simp [m, twoAgentEpistemicModel, φ, Satisfies]
  have hE2 : Satisfies m 0 (everyoneKnowsTwice agents φ) := by
    rw [satisfies_everyoneKnowsTwice_iff]
    intro i _
    rw [satisfies_epistemicKnows_iff]
    intro w' _
    exact hE w'
  have hconcl := epistemic_E2_implies_knows_and_knows_E (fun _ _ ↦ trivial) hE2
  refine ⟨by simp [m, twoAgentEpistemicModel, ψ, Satisfies],
    by simp [m, twoAgentEpistemicModel, ψ, Satisfies], hE2, hconcl.1⟩

/-- Concrete completed TAP execution state over `Fin 2` ($R = 2$ replicas, $N_M = 8$ messages). -/
def completeTAPStateTwoReplicas : TAPState (Fin 2) where
  sentLearn := Set.univ
  recvLearn := Set.univ
  replicaKnowsPhi := Set.univ
  sentLearnt := Set.univ
  recvLearnt := Set.univ
  sentAllKnow := Set.univ
  recvAllKnow := Set.univ
  replicaKnowsEPhi := Set.univ
  sentAck := Set.univ
  recvAck := Set.univ
  propagatorKnowsE2Phi := true

/-- Concrete non-vacuity witness for TAP completion over `R = 2` replicas: `IsValid`,
`IsComplete`, safe knowledge attainment, and exact message count `card = 8`. -/
theorem tap_complete_twoReplicas_witness :
    let s := completeTAPStateTwoReplicas
    s.IsValid ∧ s.IsComplete ∧
      (∀ r, r ∈ s.replicaKnowsPhi) ∧ (∀ r, r ∈ s.replicaKnowsEPhi) ∧
      s.exchangedMessages.card = 8 := by
  intro s
  have hv : s.IsValid :=
    ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl,
      fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, fun _ ↦ ⟨fun _ _ ↦ trivial, fun _ ↦ trivial⟩,
      fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, ⟨fun _ _ ↦ trivial, fun _ ↦ rfl⟩⟩
  have hc : s.IsComplete := (TAPState.isComplete_iff s).mpr rfl
  have hsafe := hv.safe_knowledge_of_complete hc
  have hcard : s.exchangedMessages.card = 8 := by
    simpa using hv.card_exchangedMessages_of_complete hc
  exact ⟨hv, hc, hsafe.1, hsafe.2.1, hcard⟩

/-- Concrete Phase-1-only TAP state over `Fin 2` where replica `0` has learned $\phi$ and sent
`learnt`, while replica `1` has not yet received `learn`. Demonstrates sharpness of `IsComplete`. -/
def partialTAPStateTwoReplicas : TAPState (Fin 2) where
  sentLearn := Set.univ
  recvLearn := {0}
  replicaKnowsPhi := {0}
  sentLearnt := {0}
  recvLearnt := {0}
  sentAllKnow := ∅
  recvAllKnow := ∅
  replicaKnowsEPhi := ∅
  sentAck := ∅
  recvAck := ∅
  propagatorKnowsE2Phi := false

/-- Sharpness witness: `partialTAPStateTwoReplicas` satisfies `IsValid` while `¬ IsComplete`
and `0 ∈ replicaKnowsPhi`, `1 ∉ replicaKnowsPhi`. -/
theorem tap_incomplete_phase1_witness :
    let s := partialTAPStateTwoReplicas
    s.IsValid ∧ ¬ s.IsComplete ∧ (0 : Fin 2) ∈ s.replicaKnowsPhi ∧
      (1 : Fin 2) ∉ s.replicaKnowsPhi := by
  intro s
  have hv : s.IsValid := by
    refine ⟨Set.subset_univ _, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl,
      fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, ?_, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, ?_⟩
    · intro _
      refine ⟨False.elim, fun hall ↦ ?_⟩
      have h1 : (1 : Fin 2) = 0 := hall 1
      exact absurd h1 (by decide)
    · exact ⟨fun h ↦ Bool.noConfusion h, fun hall ↦ False.elim (hall 0)⟩
  exact ⟨hv, fun hc ↦ Bool.noConfusion ((TAPState.isComplete_iff s).mp hc), rfl,
    fun h : (1 : Fin 2) = 0 ↦ absurd h (by decide)⟩

end ProtocolWitnesses

/-! ### 2. M/M/1 Steady-State Benchmark at $(\lambda_a, \mu_s) = (1/2, 1)$ -/

section MM1Benchmark

/-- Concrete benchmark for Section 3.2 at $(\lambda_a, \mu_s) = (1/2, 1)$:
$N_q = \lambda_a / (\mu_s - \lambda_a) = 1$, $T_p = 1 / (\mu_s - \lambda_a) = 2$,
$\lambda_{P_m} = \mu_s - \lambda_a = 1/2$, and Little's identity $N_q = \lambda_a T_p$. -/
theorem mm1_half_one_benchmark :
    let lamA : ℝ≥0 := ⟨1 / 2, by norm_num⟩
    let muS : ℝ≥0 := ⟨1, by norm_num⟩
    (∑' n : ℕ, (n : ℝ) * mm1QueueLengthPMF (1 / 2) 1 n) = 1 ∧
      (∫ k : ℕ, (k : ℝ) ∂geometricMeasure
        (mm1IdleProb lamA muS (by change (1 / 2 : ℝ) ≤ 1; norm_num))) = 1 ∧
      (∫ x, x ∂mm1SojournLaw (1 / 2) 1) = 2 ∧
      (1 : ℝ) = (1 / 2 : ℝ) * 2 := by
  intro lamA muS
  have hlam : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hmu : (1 / 2 : ℝ) < 1 := by norm_num
  have hlam' : (0 : ℝ≥0) < lamA := by
    change (0 : ℝ) < 1 / 2
    norm_num
  have hmu' : lamA < muS := by
    change (1 / 2 : ℝ) < 1
    norm_num
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [mm1_mean_queue_length_tsum hlam hmu]
    norm_num
  · rw [mm1_stationary_queue_length_integral hlam' hmu']
    change (1 / 2 : ℝ) / (1 - 1 / 2) = 1
    norm_num
  · rw [mm1_stationary_sojourn_mean_eq hlam hmu]
    norm_num

end MM1Benchmark

/-! ### 3. Joint Microscopic TAP + MTR + M/M/1 Product-Space Witness -/

section MicroscopicWitness

/-- Concrete probability space for the microscopic TAP + MTR + M/M/1 witness with `R = 2`
replicas (`8` TAP messages) and `M = 3` MTR delivery paths. -/
abbrev WitnessSpace : Type :=
  (TAPMessage (Fin 2) → Fin 3 → ℝ) × (TAPMessage (Fin 2) → ℝ × ℝ)

/-- Canonical product probability measure on `WitnessSpace` with $\lambda_{\mathrm{MTR}} = 1/2$,
$\lambda_a = 1/2$, and $\mu_s = 1$: independent i.i.d. $\mathrm{Exp}(1/2)$ inter-meeting times
across all $8 \times 3 = 24$ message-path pairs, independent of i.i.d. stationary M/M/1
`(mm1WaitingLaw (1/2) 1).prod (expMeasure 1)` pairs across all `8` messages. -/
def witnessMeasure : Measure WitnessSpace :=
  (Measure.pi fun _ : TAPMessage (Fin 2) ↦ Measure.pi fun _ : Fin 3 ↦ expMeasure (1 / 2)).prod
    (Measure.pi fun _ : TAPMessage (Fin 2) ↦ (mm1WaitingLaw (1 / 2) 1).prod (expMeasure 1))

private lemma isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  have _ : IsProbabilityMeasure (expMeasure (1 / 2)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have _ : IsProbabilityMeasure (mm1WaitingLaw (1 / 2) 1) :=
    isProbabilityMeasure_mm1WaitingLaw (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  unfold witnessMeasure
  infer_instance

private lemma iIndepFun_comp_measurePreserving {Ω₁ Ω₂ ι : Type*} {β : ι → Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [∀ i, MeasurableSpace (β i)]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {g : Ω₁ → Ω₂} (hg : MeasurePreserving g P₁ P₂)
    {X : ∀ i, Ω₂ → β i} (hX_meas : ∀ i, Measurable (X i)) (hX : iIndepFun X P₂) :
    iIndepFun (fun i ω ↦ X i (g ω)) P₁ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX ⊢
  intro s sets hsets
  have hpre (i : ι) : (fun ω ↦ X i (g ω)) ⁻¹' sets i = g ⁻¹' (X i ⁻¹' sets i) := rfl
  simp_rw [hpre, ← Set.preimage_iInter₂]
  have hm (i : ι) (hi : i ∈ s) : MeasurableSet (X i ⁻¹' sets i) := (hX_meas i) (hsets i hi)
  rw [hg.measure_preimage (Finset.measurableSet_biInter s hm).nullMeasurableSet, hX s hsets]
  exact Finset.prod_congr rfl fun i hi ↦ (hg.measure_preimage (hm i hi).nullMeasurableSet).symm

/-- **Joint intended-domain non-vacuity witness for the end-to-end Timely Progress Guarantee
(`tap_timely_progress_bound_from_microscopic_model`)**: instantiates `R = 2` replicas (`N_M = 8`
messages), `M = 3` MTR delivery paths, $\lambda_{\mathrm{MTR}} = 1/2$ ($\lambda_{D_m} = 3/2$),
$\lambda_a = 1/2$, and $\mu_s = 1$ ($\lambda_{P_m} = 1/2$) on `WitnessSpace` with
`witnessMeasure`, proving all microscopic independence and distributional hypotheses jointly and
showing that at $(x, y) = (1, 1)$ the bound is strictly positive, strictly less than `1`, and
valid for the worst-case propagation time $T_S$. -/
theorem microscopic_timely_progress_witness :
    let P := witnessMeasure
    let interMeeting : TAPMessage (Fin 2) → Fin 3 → WitnessSpace → ℝ := fun m j ω ↦ ω.1 m j
    let waitTime : TAPMessage (Fin 2) → WitnessSpace → ℝ := fun m ω ↦ (ω.2 m).1
    let serviceTime : TAPMessage (Fin 2) → WitnessSpace → ℝ := fun m ω ↦ (ω.2 m).2
    let lb : ℝ := erlangCDF 8 (3 / 2) 1 * erlangCDF 8 (1 / 2) 1
    IsProbabilityMeasure P ∧
      0 < lb ∧ lb < 1 ∧
      lb ≤ P.real {ω | worstCaseProgressTime
        (fun m ↦ mtrDeliveryDelay (interMeeting m))
        (fun m ω ↦ waitTime m ω + serviceTime m ω) ω ≤ 2} := by
  intro P interMeeting waitTime serviceTime lb
  have _ : IsProbabilityMeasure (expMeasure (1 / 2)) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  have _ : IsProbabilityMeasure (mm1WaitingLaw (1 / 2) 1) :=
    isProbabilityMeasure_mm1WaitingLaw (by norm_num) (by norm_num)
  have _ : IsProbabilityMeasure (expMeasure 1) :=
    isProbabilityMeasure_expMeasure zero_lt_one
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_witnessMeasure
  let μD : Measure (TAPMessage (Fin 2) → Fin 3 → ℝ) :=
    Measure.pi fun _ : TAPMessage (Fin 2) ↦ Measure.pi fun _ : Fin 3 ↦ expMeasure (1 / 2)
  let μP : Measure (TAPMessage (Fin 2) → ℝ × ℝ) :=
    Measure.pi fun _ : TAPMessage (Fin 2) ↦ (mm1WaitingLaw (1 / 2) 1).prod (expMeasure 1)
  have _ : IsProbabilityMeasure μD := inferInstance
  have _ : IsProbabilityMeasure μP := inferInstance
  have hmp_fst : MeasurePreserving Prod.fst P μD := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd P μP := measurePreserving_snd
  have hmp_Dmsg (m : TAPMessage (Fin 2)) :
      MeasurePreserving (fun ω : WitnessSpace ↦ ω.1 m) P
        (Measure.pi fun _ : Fin 3 ↦ expMeasure (1 / 2)) :=
    (measurePreserving_eval (fun _ : TAPMessage (Fin 2) ↦
      Measure.pi fun _ : Fin 3 ↦ expMeasure (1 / 2)) m).comp hmp_fst
  have hmp_Pmsg (m : TAPMessage (Fin 2)) :
      MeasurePreserving (fun ω : WitnessSpace ↦ ω.2 m) P
        ((mm1WaitingLaw (1 / 2) 1).prod (expMeasure 1)) :=
    (measurePreserving_eval (fun _ : TAPMessage (Fin 2) ↦
      (mm1WaitingLaw (1 / 2) 1).prod (expMeasure 1)) m).comp hmp_snd
  have hMTR_indep : ∀ m, iIndepFun (interMeeting m) P := by
    intro m
    have hpi : iIndepFun (fun (j : Fin 3) (v : Fin 3 → ℝ) ↦ v j)
        (Measure.pi fun _ : Fin 3 ↦ expMeasure (1 / 2)) :=
      iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable
    exact iIndepFun_comp_measurePreserving (hmp_Dmsg m) (fun j ↦ measurable_pi_apply j) hpi
  have hMTR_law : ∀ m j, HasLaw (interMeeting m j) (expMeasure (1 / 2)) P := fun m j ↦
    ((measurePreserving_eval (fun _ : Fin 3 ↦ expMeasure (1 / 2)) j).comp (hmp_Dmsg m)).hasLaw
  have hmin_meas : Measurable (fun v : Fin 3 → ℝ ↦
      Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦ v j) := by
    have heq : (fun v : Fin 3 → ℝ ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦ v j) =
        fun v ↦ min (v 0) (min (v 1) (v 2)) := by
      ext v
      have hfin : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      simp [hfin, Finset.inf'_insert]
    rw [heq]
    exact (measurable_pi_apply 0).min ((measurable_pi_apply 1).min (measurable_pi_apply 2))
  have hTD_indep : iIndepFun (fun m ↦ mtrDeliveryDelay (interMeeting m)) P := by
    have hpi : iIndepFun
        (fun (m : TAPMessage (Fin 2)) (u : TAPMessage (Fin 2) → Fin 3 → ℝ) ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦ u m j) μD :=
      iIndepFun_pi (X := fun _ (v : Fin 3 → ℝ) ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦ v j)
        fun _ ↦ hmin_meas.aemeasurable
    have hcomp := iIndepFun_comp_measurePreserving hmp_fst
      (fun m ↦ hmin_meas.comp (measurable_pi_apply m)) hpi
    have heq : (fun m ω ↦ mtrDeliveryDelay (interMeeting m) ω) =
        fun m ω ↦ ((fun v : Fin 3 → ℝ ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦ v j) ∘ fun u ↦ u m) ω.1 := by
      ext m ω
      exact mtrDeliveryDelay_eq_inf' (interMeeting m) ω
    rw [show (fun m ↦ mtrDeliveryDelay (interMeeting m)) = _ from heq]
    exact hcomp
  have hW_law : ∀ m, HasLaw (waitTime m) (mm1WaitingLaw (1 / 2) 1) P := fun m ↦
    (measurePreserving_fst.comp (hmp_Pmsg m)).hasLaw
  have hS_law : ∀ m, HasLaw (serviceTime m) (expMeasure 1) P := fun m ↦
    (measurePreserving_snd.comp (hmp_Pmsg m)).hasLaw
  have hWS_indep : ∀ m, IndepFun (waitTime m) (serviceTime m) P := fun m ↦
    (indepFun_iff_hasLaw_prodMk_prod (hW_law m) (hS_law m)).mpr (hmp_Pmsg m).hasLaw
  have hTP_indep : iIndepFun (fun m ω ↦ waitTime m ω + serviceTime m ω) P := by
    have hpi : iIndepFun
        (fun (m : TAPMessage (Fin 2)) (u : TAPMessage (Fin 2) → ℝ × ℝ) ↦
          (u m).1 + (u m).2) μP :=
      iIndepFun_pi (X := fun _ (p : ℝ × ℝ) ↦ p.1 + p.2)
        fun _ ↦ (measurable_fst.add measurable_snd).aemeasurable
    exact iIndepFun_comp_measurePreserving hmp_snd
      (fun m ↦ (measurable_fst.add measurable_snd).comp (measurable_pi_apply m)) hpi
  have hfst_snd : IndepFun Prod.fst Prod.snd P :=
    (indepFun_iff_hasLaw_prodMk_prod hmp_fst.hasLaw hmp_snd.hasLaw).mpr HasLaw.id
  have hFamily_indep : IndepFun
      (fun ω m ↦ mtrDeliveryDelay (interMeeting m) ω)
      (fun ω m ↦ waitTime m ω + serviceTime m ω) P := by
    have hf1 : Measurable (fun (u : TAPMessage (Fin 2) → Fin 3 → ℝ) (m : TAPMessage (Fin 2)) ↦
        Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦ u m j) :=
      measurable_pi_iff.mpr fun m ↦ hmin_meas.comp (measurable_pi_apply m)
    have hf2 : Measurable (fun (u : TAPMessage (Fin 2) → ℝ × ℝ) (m : TAPMessage (Fin 2)) ↦
        (u m).1 + (u m).2) :=
      measurable_pi_iff.mpr fun m ↦
        (measurable_fst.add measurable_snd).comp (measurable_pi_apply m)
    have heq1 : (fun ω m ↦ mtrDeliveryDelay (interMeeting m) ω) =
        (fun (u : TAPMessage (Fin 2) → Fin 3 → ℝ) (m : TAPMessage (Fin 2)) ↦
          Finset.univ.inf' Finset.univ_nonempty fun j : Fin 3 ↦ u m j) ∘ Prod.fst := by
      ext ω m
      exact mtrDeliveryDelay_eq_inf' (interMeeting m) ω
    rw [heq1]
    exact hfst_snd.comp hf1 hf2
  have hbound := tap_timely_progress_bound_from_microscopic_model
    interMeeting waitTime serviceTime (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hMTR_indep hMTR_law hTD_indep hWS_indep hW_law hS_law hTP_indep hFamily_indep 1 1
  have hcardR : 4 * Fintype.card (Fin 2) = 8 := by decide
  have hcardM : (Fintype.card (Fin 3) : ℝ) = 3 := by norm_num
  have hrateD : (1 / 2 : ℝ) * (Fintype.card (Fin 3) : ℝ) = 3 / 2 := by rw [hcardM]; norm_num
  have hrateP : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hone : (1 : ℝ) + 1 = 2 := by norm_num
  rw [hcardR, hrateD, hrateP, hone] at hbound
  have hpos1 : 0 < erlangCDF 8 (3 / 2) 1 := erlangCDF_pos (by norm_num) (by norm_num) zero_lt_one
  have hpos2 : 0 < erlangCDF 8 (1 / 2) 1 := erlangCDF_pos (by norm_num) (by norm_num) zero_lt_one
  have hlt1 : erlangCDF 8 (3 / 2) 1 < 1 := erlangCDF_lt_one (by norm_num) (by norm_num) 1
  have hlt2 : erlangCDF 8 (1 / 2) 1 < 1 := erlangCDF_lt_one (by norm_num) (by norm_num) 1
  refine ⟨hP, mul_pos hpos1 hpos2, ?_, hbound⟩
  calc lb = erlangCDF 8 (3 / 2) 1 * erlangCDF 8 (1 / 2) 1 := rfl
    _ < 1 * 1 := mul_lt_mul'' hlt1 hlt2 hpos1.le hpos2.le
    _ = 1 := one_mul 1

end MicroscopicWitness

end Papers.arxiv_2110_12587

end
