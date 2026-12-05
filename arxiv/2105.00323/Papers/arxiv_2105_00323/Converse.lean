module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Vahid, Shih-Chun Lin, I-Hsiang
   Wang, Yi-Chun Lai, "Content Delivery over Broadcast Erasure Channels with Distributed Random
   Cache", arXiv:2105.00323 (v1), https://arxiv.org/abs/2105.00323, DOI:
   https://doi.org/10.1109/JSAIT.2021.3126622. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00323.ConverseEntropy
public import Papers.arxiv_2105_00323.RateRegions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Converse Proofs and Capacity Outer Bounds for Broadcast Erasure Channels with Random Cache

This module formalizes the operational converse proofs of the no-CSIT non-blind capacity region
$\mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}}$ and the delayed-CSIT non-blind
capacity outer bound of Alireza Vahid, Shih-Chun Lin,
I-Hsiang Wang, and Yi-Chun Lai, *"Content Delivery over Broadcast Erasure Channels with
Distributed Random Cache"* (`arXiv:2105.00323v1`), proved directly for the operational capacity
regions `operationalCapacityNoCSITNonBlind` and `operationalCapacityDelayedCSITNonBlind` using
standard Lean axioms.

## Main declarations

- **Deterministic channel output zero conditional entropy**:
  `condEntropyRVReal_rx1OutputRV_given_msgs_state`, `condEntropyRVReal_rx1_rx2_given_msgs_state`.
- **Single-user broadcast erasure channel outer bounds**:
  `rx1_rate_le_of_mem_operationalCapacityDelayedCSITNonBlind`,
  `rx2_rate_le_of_mem_operationalCapacityDelayedCSITNonBlind`.
- **No-CSIT bound B2**:
  `condEntropyRVReal_uncachedW2_given_rx1_msg1_le_rx2`, `finite_bound_B2_noCSITNonBlind`,
  `converse_bound_B2_noCSITNonBlind`.
- **No-CSIT leakage lemma, bound B1, and Theorem 1 converse**:
  `leakage_lemma_noCSIT`, `finite_bound_B1_noCSITNonBlind`, `converse_bound_B1_noCSITNonBlind`,
  `converse_operationalCapacityNoCSITNonBlind`.
- **Delayed-CSIT leakage lemma and Lemma 1 converse**:
  `leakage_lemma_delayedCSIT`, `finite_bound_delayedCSIT_1`, `converse_bound_delayedCSIT_1`,
  `converse_operationalCapacityDelayedCSITNonBlind`.

## Source correspondence

In `main.tex`:
- `\label{Eq:Deterministic}`: `condEntropyRVReal_rx1OutputRV_given_msgs_state`,
  `condEntropyRVReal_rx1_rx2_given_msgs_state`.
- `\label{Eq:StrongerRxDecodes}`, `\label{Eq:ConverseBoundN}` (bound B2):
  `condEntropyRVReal_uncachedW2_given_rx1_msg1_le_rx2`, `finite_bound_B2_noCSITNonBlind`,
  `converse_bound_B2_noCSITNonBlind`.
- `\label{Lemma:Leakage_BIC_No}`, `\label{Eq:ConverseBoundN}` (bound B1),
  `\label{THM:Capacity_Out_BIC_No}`: `leakage_lemma_noCSIT`, `finite_bound_B1_noCSITNonBlind`,
  `converse_bound_B1_noCSITNonBlind`, `converse_operationalCapacityNoCSITNonBlind`.
- `\label{LEM:Capacity_Out_BIC_Delayed}`, `\label{Eq:Capacity_Out_BIC_Delayed}`:
  `rx1_rate_le_of_mem_operationalCapacityDelayedCSITNonBlind`,
  `rx2_rate_le_of_mem_operationalCapacityDelayedCSITNonBlind`, `leakage_lemma_delayedCSIT`,
  `finite_bound_delayedCSIT_1`, `converse_bound_delayedCSIT_1`,
  `converse_operationalCapacityDelayedCSITNonBlind`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

/-! ### 1. Chain-rule helpers and deterministic channel outputs -/

section DeterministicAndHelpers

private lemma condEntropyRVReal_add_swap {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVReal U W P + condEntropyRVReal V (fun ω ↦ (U ω, W ω)) P =
      condEntropyRVReal V W P + condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
  have hcomm : condEntropyRVReal (fun ω ↦ (V ω, U ω)) W P =
      condEntropyRVReal (fun ω ↦ (U ω, V ω)) W P := by
    change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, V ω)) W P = _
    exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hU.prodMk hV) hW
  linarith [condEntropyRVReal_prod_left hV hU hW, condEntropyRVReal_prod_left hU hV hW]

private lemma condEntropyRVReal_eq_add_of_det {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hzero : condEntropyRVReal V (fun ω ↦ (U ω, W ω)) P = 0) :
    condEntropyRVReal U W P =
      condEntropyRVReal V W P + condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P := by
  linarith [condEntropyRVReal_add_swap hU hV hW]

private lemma condEntropyRVReal_le_of_det {Ω X Y Z : Type*} [MeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hzero : condEntropyRVReal V (fun ω ↦ (U ω, W ω)) P = 0) :
    condEntropyRVReal V W P ≤ condEntropyRVReal U W P := by
  linarith [condEntropyRVReal_eq_add_of_det hU hV hW hzero,
    condEntropyRVReal_nonneg U (fun ω ↦ (V ω, W ω)) P]

private lemma limit_of_finite_linear_bound {m₁ m₂ : ℕ → ℕ} {err₁ err₂ : ℕ → ℝ}
    {R : ℝ × ℝ} {a b C c₁ c₂ : ℝ}
    (hR₁ : Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1))
    (hR₂ : Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2))
    (herr₁ : Filter.Tendsto err₁ Filter.atTop (nhds 0))
    (herr₂ : Filter.Tendsto err₂ Filter.atTop (nhds 0))
    (hfin : ∀ n : ℕ, a * (m₁ n : ℝ) + b * (m₂ n : ℝ) ≤
      (n : ℝ) * C + c₁ * ((m₁ n : ℝ) * err₁ n + 1) + c₂ * ((m₂ n : ℝ) * err₂ n + 1)) :
    a * R.1 + b * R.2 ≤ C := by
  have h1n : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlhs : Filter.Tendsto
      (fun n : ℕ ↦ a * ((m₁ n : ℝ) / (n : ℝ)) + b * ((m₂ n : ℝ) / (n : ℝ)))
      Filter.atTop (nhds (a * R.1 + b * R.2)) :=
    (hR₁.const_mul a).add (hR₂.const_mul b)
  have hrhs : Filter.Tendsto
      (fun n : ℕ ↦ C + c₁ * (((m₁ n : ℝ) / (n : ℝ)) * err₁ n + (1 : ℝ) / (n : ℝ)) +
        c₂ * (((m₂ n : ℝ) / (n : ℝ)) * err₂ n + (1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds C) := by
    have h1 := ((hR₁.mul herr₁).add h1n).const_mul c₁
    have h2 := ((hR₂.mul herr₂).add h1n).const_mul c₂
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds.add h1).add h2
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv := div_le_div_of_nonneg_right (hfin n) hn_pos.le
  have hl : (a * (m₁ n : ℝ) + b * (m₂ n : ℝ)) / (n : ℝ) =
      a * ((m₁ n : ℝ) / (n : ℝ)) + b * ((m₂ n : ℝ) / (n : ℝ)) := by
    rw [add_div, mul_div_assoc, mul_div_assoc]
  have hr : ((n : ℝ) * C + c₁ * ((m₁ n : ℝ) * err₁ n + 1) + c₂ * ((m₂ n : ℝ) * err₂ n + 1)) /
      (n : ℝ) =
      C + c₁ * (((m₁ n : ℝ) / (n : ℝ)) * err₁ n + (1 : ℝ) / (n : ℝ)) +
        c₂ * (((m₂ n : ℝ) / (n : ℝ)) * err₂ n + (1 : ℝ) / (n : ℝ)) := by
    rw [add_div, add_div, mul_div_cancel_left₀ C hn_pos.ne', mul_div_assoc, mul_div_assoc,
      add_div, add_div, mul_div_right_comm, mul_div_right_comm]
  linarith

/-- Receiver 1's channel output $Y_1^n$ is a deterministic function of $(W_1, W_2, G^n)$, so its
conditional Shannon entropy $H(Y_1^n \mid W_1, W_2, G^n)$ vanishes. -/
theorem condEntropyRVReal_rx1OutputRV_given_msgs_state {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (P : Measure (JointChannelSample n m₁ m₂)) [IsProbabilityMeasure P] :
    condEntropyRVReal (rx1OutputRV enc)
      (fun ω ↦ (msg1RV ω, msg2RV ω, stateRV ω)) P = 0 := by
  let g : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ → Fin n → ZMod 2 :=
    fun z ↦ blockErasureOutput z.2.2.s₁ (enc.transmittedWord z.1 z.2.1 z.2.2)
  have hEq : rx1OutputRV enc = g ∘ fun ω ↦ (msg1RV ω, msg2RV ω, stateRV ω) := by
    ext ω t; simp [g]
  rw [hEq]
  exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable

/-- The joint channel output $(Y_1^n, Y_2^n)$ is a deterministic function of $(W_1, W_2, G^n)$, so
its conditional Shannon entropy $H((Y_1^n, Y_2^n) \mid W_1, W_2, G^n)$ vanishes. -/
theorem condEntropyRVReal_rx1_rx2_given_msgs_state {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (P : Measure (JointChannelSample n m₁ m₂)) [IsProbabilityMeasure P] :
    condEntropyRVReal (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
      (fun ω ↦ (msg1RV ω, msg2RV ω, stateRV ω)) P = 0 := by
  let g : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ →
      (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    fun z ↦ (blockErasureOutput z.2.2.s₁ (enc.transmittedWord z.1 z.2.1 z.2.2),
      blockErasureOutput z.2.2.s₂ (enc.transmittedWord z.1 z.2.1 z.2.2))
  have hEq : (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω)) =
      g ∘ fun ω ↦ (msg1RV ω, msg2RV ω, stateRV ω) := by
    ext ω t <;> simp [g]
  rw [hEq]
  exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable

private lemma condEntropyRVReal_rx1_given_uncachedW1_split {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (P : Measure (JointChannelSample n m₁ m₂)) [IsProbabilityMeasure P] :
    condEntropyRVReal (rx1OutputRV enc)
      (fun ω ↦ (uncachedW1AtRx2RV ω, cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P = 0 := by
  let g : (Fin m₁ → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) ×
      GlobalStateCache n m₁ m₂ → Fin n → ZMod 2 :=
    fun z ↦ blockErasureOutput z.2.2.2.s₁ (enc.transmittedWord (z.2.1 + z.1) z.2.2.1 z.2.2.2)
  have hEq : rx1OutputRV enc =
      g ∘ fun ω ↦ (uncachedW1AtRx2RV ω, cachedW1AtRx2RV ω, msg2RV ω, stateRV ω) := by
    ext ω t; simp [g, cachedMsg_add_uncachedMsg]
  rw [hEq]
  exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable

private lemma condEntropyRVReal_rx1_rx2_given_uncachedW1_split {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (P : Measure (JointChannelSample n m₁ m₂)) [IsProbabilityMeasure P] :
    condEntropyRVReal (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
      (fun ω ↦ (uncachedW1AtRx2RV ω, cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P = 0 := by
  let g : (Fin m₁ → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) ×
      GlobalStateCache n m₁ m₂ → (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
    fun z ↦ (blockErasureOutput z.2.2.2.s₁ (enc.transmittedWord (z.2.1 + z.1) z.2.2.1 z.2.2.2),
      blockErasureOutput z.2.2.2.s₂ (enc.transmittedWord (z.2.1 + z.1) z.2.2.1 z.2.2.2))
  have hEq : (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω)) =
      g ∘ fun ω ↦ (uncachedW1AtRx2RV ω, cachedW1AtRx2RV ω, msg2RV ω, stateRV ω) := by
    ext ω t <;> simp [g, cachedMsg_add_uncachedMsg]
  rw [hEq]
  exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable

private lemma condEntropyRVReal_rx1_given_stronger_split {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (P : Measure (JointChannelSample n m₁ m₂)) [IsProbabilityMeasure P] :
    condEntropyRVReal (rx1OutputRV enc)
      (fun ω ↦ ((uncachedW2AtRx1RV ω, msg1RV ω), cachedW2AtRx1RV ω, stateRV ω)) P = 0 := by
  let g : ((Fin m₂ → ZMod 2) × (Fin m₁ → ZMod 2)) ×
      ((Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂) → Fin n → ZMod 2 :=
    fun z ↦ blockErasureOutput z.2.2.s₁ (enc.transmittedWord z.1.2 (z.2.1 + z.1.1) z.2.2)
  have hEq : rx1OutputRV enc =
      g ∘ fun ω ↦ ((uncachedW2AtRx1RV ω, msg1RV ω), cachedW2AtRx1RV ω, stateRV ω) := by
    ext ω t; simp [g, cachedMsg_add_uncachedMsg]
  rw [hEq]
  exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable

private lemma condEntropyRVReal_msg2_eq_sub_add {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (P : Measure (JointChannelSample n m₁ m₂)) [IsProbabilityMeasure P] :
    condEntropyRVReal msg2RV (fun ω ↦ (cachedW1AtRx2RV ω, stateRV ω)) P =
      condEntropyRVReal (rx2OutputRV enc) (fun ω ↦ (cachedW1AtRx2RV ω, stateRV ω)) P -
        condEntropyRVReal (rx2OutputRV enc)
          (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P +
        condEntropyRVReal msg2RV (fun ω ↦ (rx2OutputRV enc ω, cachedW1AtRx2RV ω, stateRV ω)) P := by
  have hswap := condEntropyRVReal_add_swap (U := msg2RV) (V := rx2OutputRV enc)
    (W := fun ω ↦ (cachedW1AtRx2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hcond : condEntropyRVReal (rx2OutputRV enc)
      (fun ω ↦ (msg2RV ω, cachedW1AtRx2RV ω, stateRV ω)) P =
      condEntropyRVReal (rx2OutputRV enc)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P :=
    condEntropyRVReal_congr_right_mutual (P := P) (rx2OutputRV enc)
      (fun q : (Fin m₂ → ZMod 2) × (Fin m₁ → ZMod 2) × GlobalStateCache n m₁ m₂ ↦
        (q.2.1, q.1, q.2.2)) (fun _ ↦ rfl)
      (fun r ↦ (r.2.1, r.1, r.2.2)) (fun _ ↦ rfl)
  linarith

end DeterministicAndHelpers

/-! ### 2. Single-user broadcast erasure channel outer bounds -/

section SingleUserOuterBounds

private lemma finite_bound_rx1_delayedCSITNonBlind {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    (m₁ : ℝ) ≤ (n : ℝ) * (1 - δ₁) +
      ((m₁ : ℝ) * rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 + 1) := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  have hmsg := condEntropyRVReal_msg1_given_msg2_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hchain := condEntropyRVReal_eq_add_of_det (U := msg1RV) (V := rx1OutputRV enc)
    (W := fun ω ↦ (msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
    (condEntropyRVReal_rx1OutputRV_given_msgs_state enc P)
  have hcap := condEntropyRVReal_rx1OutputRV_le enc msg2RV
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hfano := fano_rx1_fullW2_condEntropyRVReal enc dec
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hmul : (m₁ : ℝ) * Real.log 2 ≤
      ((n : ℝ) * (1 - δ₁) +
        ((m₁ : ℝ) * rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 + 1)) * Real.log 2 := by
    linarith [Real.binEntropy_le_log_two (p := rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)]
  exact le_of_mul_le_mul_right hmul (Real.log_pos one_lt_two)

/-- Single-user erasure-channel outer bound for receiver 1: every rate pair in
`operationalCapacityDelayedCSITNonBlind` satisfies $R_1 \le 1 - \delta_1$. -/
theorem rx1_rate_le_of_mem_operationalCapacityDelayedCSITNonBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1} {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) :
    R.1 ≤ 1 - δ₁ := by
  rw [operationalCapacityDelayedCSITNonBlind_def] at hR
  have hcl : IsClosed {P : ℝ × ℝ | P.1 ≤ 1 - δ₁} := isClosed_le continuous_fst continuous_const
  refine closure_minimal ?_ hcl hR
  rintro P ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩
  have hlim := limit_of_finite_linear_bound (a := 1) (b := 0) (C := 1 - δ₁) (c₁ := 1) (c₂ := 0)
    hR₁ hR₂ herr₁ herr₂ fun n ↦ by
      have hfin := finite_bound_rx1_delayedCSITNonBlind (enc n) (dec n)
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      linarith
  simpa using hlim

/-- Single-user erasure-channel outer bound for receiver 2: every rate pair in
`operationalCapacityDelayedCSITNonBlind` satisfies $R_2 \le 1 - \delta_2$. -/
theorem rx2_rate_le_of_mem_operationalCapacityDelayedCSITNonBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1} {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) :
    R.2 ≤ 1 - δ₂ :=
  rx1_rate_le_of_mem_operationalCapacityDelayedCSITNonBlind
    (swap_mem_operationalCapacityDelayedCSITNonBlind hR)

end SingleUserOuterBounds

/-! ### 3. No-CSIT bound B2 -/

section NoCSITBoundB2

/-- **Stronger-receiver decoding inequality via OR-coupled virtual channel**: for any
`NoCSITNonBlindEncoder` and $0 \le \delta_1 \le \delta_2
\le 1$, conditioning the uncached message $\bar{W}_{2|1}$ on receiver 1's output and $(W_1,
W_{2|1}, G^n)$ yields conditional entropy at most receiver 2's residual entropy
$H(W_2 \mid Y_2^n, W_{1|2}, G^n)$. -/
theorem condEntropyRVReal_uncachedW2_given_rx1_msg1_le_rx2 {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal uncachedW2AtRx1RV
        (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω,
          msg1RV ω, cachedW2AtRx1RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      condEntropyRVReal msg2RV
        (fun ω ↦ (rx2OutputRV enc.toDelayedCSITNonBlindEncoder ω,
          cachedW1AtRx2RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  let P_j := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  let p_v : PMF (VirtualChannelSample n m₁ m₂) :=
    pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
      (pProd (iidBernoulliPMF n δ₂ (hδ₁0.trans h12) hδ₂1)
        (iidBernoulliPMF n (virtualTildeParam δ₁ δ₂)
          (virtualTildeParam_nonneg hδ₁0) (virtualTildeParam_le_one h12)))
  let P_v := p_v.toMeasure
  let X_enc : MsgCache m₁ m₂ → Fin n → ZMod 2 :=
    fun a ↦ enc.transmittedWord a.1 a.2.1 a.2.2.1 a.2.2.2
  let F₁ : MsgCache m₁ m₂ → (Fin n → Bool) →
      (Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) ×
        (Fin m₂ → Bool) × (Fin m₁ → Bool) :=
    fun a s₁ ↦ (blockErasureOutput s₁ (X_enc a), a.1, cachedMsg a.2.2.1 a.2.1, a.2.2.1, a.2.2.2)
  let V_rx2 : MsgCache m₁ m₂ × (Fin n → Bool) →
      (Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → Bool) × (Fin m₁ → Bool) × (Fin n → Bool) :=
    fun z ↦ (blockErasureOutput z.2 (X_enc z.1), cachedMsg z.1.2.2.2 z.1.1,
      z.1.2.2.1, z.1.2.2.2, z.2)
  have hlhs_eq : condEntropyRVReal uncachedW2AtRx1RV
        (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω,
          msg1RV ω, cachedW2AtRx1RV ω, stateRV ω)) P_j =
      condEntropyRVReal (fun ω : VirtualChannelSample n m₁ m₂ ↦ uncachedMsg ω.1.2.2.1 ω.1.2.1)
        (fun ω ↦ (F₁ ω.1 (virtualS1 ω), ω.2)) P_v := by
    refine (condEntropyRVReal_congr_right_mutual (P := P_j) uncachedW2AtRx1RV
      (V₂ := fun ω ↦ ((F₁ (ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂) ω.2.2.s₁, ω.2.2.s₁), ω.2.2.s₂))
      (fun q : (Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) ×
          GlobalStateCache n m₁ m₂ ↦
        (((q.1, q.2.1, q.2.2.1, q.2.2.2.e₁, q.2.2.2.e₂), q.2.2.2.s₁), q.2.2.2.s₂))
      (fun _ ↦ by simp [F₁, X_enc])
      (fun r ↦ (r.1.1.1, r.1.1.2.1, r.1.1.2.2.1,
        ⟨r.1.2, r.2, r.1.1.2.2.2.1, r.1.1.2.2.2.2⟩))
      (fun ⟨_, _, ⟨_, _, _, _⟩⟩ ↦ by simp [F₁, X_enc])).trans ?_
    refine (condEntropyRVReal_congr P_j
      (U₂ := fun ω : JointChannelSample n m₁ m₂ ↦ uncachedMsg ω.2.2.e₁ ω.2.1)
      (fun ω ↦ by simp) (fun _ ↦ rfl)).trans ?_
    rw [condEntropyRVReal_joint_rx1_drop_s2 δ₁ δ₂ ε₁ ε₂
      hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      (fun z ↦ uncachedMsg z.1.2.2.1 z.1.2.1) (fun z ↦ (F₁ z.1 z.2, z.2))]
    have hmap1 : p_v.map (fun ω ↦ (ω.1, virtualS1 ω)) =
        pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
          (iidBernoulliPMF n δ₁ hδ₁0 (h12.trans hδ₂1)) := by
      let gOr (pq : (Fin n → Bool) × (Fin n → Bool)) (t : Fin n) : Bool := pq.1 t || pq.2 t
      have hfn : (fun ω : VirtualChannelSample n m₁ m₂ ↦ (ω.1, virtualS1 ω)) =
          fun ab ↦ (ab.1, gOr ab.2) := by
        funext ω; ext <;> simp [gOr, virtualS1_apply]
      rw [hfn, pProd_map_snd]
      congr 1
      simp only [iidBernoulliPMF_def]
      exact pmf_pi_or_coupling hδ₁0 h12 hδ₂1
    have hv : condEntropyRVReal
          (fun z : MsgCache m₁ m₂ × (Fin n → Bool) ↦ uncachedMsg z.1.2.2.1 z.1.2.1)
          (fun z ↦ (F₁ z.1 z.2, z.2))
          (pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
            (iidBernoulliPMF n δ₁ hδ₁0 (h12.trans hδ₂1))).toMeasure =
        condEntropyRVReal (fun ω : VirtualChannelSample n m₁ m₂ ↦ uncachedMsg ω.1.2.2.1 ω.1.2.1)
          (fun ω ↦ (F₁ ω.1 (virtualS1 ω), virtualS1 ω)) P_v := by
      refine (condEntropyRVReal_eq_of_pmf_map_eq ?_).symm
      rw [← hmap1, PMF.map_comp]; rfl
    have hfac := condEntropyRVReal_indep_factor_right
      (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
      (pProd (iidBernoulliPMF n δ₂ (hδ₁0.trans h12) hδ₂1)
        (iidBernoulliPMF n (virtualTildeParam δ₁ δ₂)
          (virtualTildeParam_nonneg hδ₁0) (virtualTildeParam_le_one h12)))
      (fun a : MsgCache m₁ m₂ ↦ uncachedMsg a.2.2.1 a.2.1)
      (fun pq : (Fin n → Bool) × (Fin n → Bool) ↦ fun t ↦ pq.1 t || pq.2 t) F₁
    refine hv.trans ((condEntropyRVReal_congr P_v (fun _ ↦ rfl) fun ω ↦ by
      simp [virtualS1_def]).trans (hfac.symm.trans ?_))
    exact condEntropyRVReal_congr P_v (fun _ ↦ rfl) fun ω ↦ by simp [virtualS1_def]
  have hrhs_eq : condEntropyRVReal msg2RV
        (fun ω ↦ (rx2OutputRV enc.toDelayedCSITNonBlindEncoder ω,
          cachedW1AtRx2RV ω, stateRV ω)) P_j =
      condEntropyRVReal (fun ω : VirtualChannelSample n m₁ m₂ ↦ ω.1.2.1)
        (fun ω ↦ V_rx2 (ω.1, ω.2.1)) P_v := by
    refine (condEntropyRVReal_congr_right_mutual (P := P_j) msg2RV
      (V₂ := fun ω ↦ (V_rx2 ((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₂), ω.2.2.s₁))
      (fun q : (Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × GlobalStateCache n m₁ m₂ ↦
        ((q.1, q.2.1, q.2.2.e₁, q.2.2.e₂, q.2.2.s₂), q.2.2.s₁))
      (fun _ ↦ by simp [V_rx2, X_enc])
      (fun r ↦ (r.1.1, r.1.2.1, ⟨r.2, r.1.2.2.2.2, r.1.2.2.1, r.1.2.2.2.1⟩))
      (fun ⟨_, _, ⟨_, _, _, _⟩⟩ ↦ by simp [V_rx2, X_enc])).trans ?_
    refine (condEntropyRVReal_congr P_j
      (U₂ := fun ω : JointChannelSample n m₁ m₂ ↦ ω.2.1)
      (fun ω ↦ by simp) (fun _ ↦ rfl)).trans ?_
    rw [condEntropyRVReal_joint_rx2_drop_s1 δ₁ δ₂ ε₁ ε₂
      hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      (fun z ↦ z.1.2.1) V_rx2]
    have hmap2 : p_v.map (fun ω ↦ (ω.1, ω.2.1)) =
        pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
          (iidBernoulliPMF n δ₂ (hδ₁0.trans h12) hδ₂1) := by
      rw [pProd_map_snd, pProd_map_fst]
    refine (condEntropyRVReal_eq_of_pmf_map_eq ?_).symm
    rw [← hmap2, PMF.map_comp]; rfl
  rw [hlhs_eq, hrhs_eq]
  let h_emul : ((Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) ×
      (Fin m₂ → Bool) × (Fin m₁ → Bool)) × ((Fin n → Bool) × (Fin n → Bool)) →
      (Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → Bool) × (Fin m₁ → Bool) × (Fin n → Bool) :=
    fun q ↦ (blockErasureOutput q.2.1 q.1.1, cachedMsg q.1.2.2.2.2 q.1.2.1,
      q.1.2.2.2.1, q.1.2.2.2.2, q.2.1)
  have hcomp : (fun ω : VirtualChannelSample n m₁ m₂ ↦ V_rx2 (ω.1, ω.2.1)) =
      h_emul ∘ fun ω ↦ (F₁ ω.1 (virtualS1 ω), ω.2) := by
    ext ω
    · simp only [V_rx2, h_emul, F₁, Function.comp_apply, blockErasureOutput_apply, virtualS1_apply]
      cases ω.2.1 _ <;> cases ω.2.2 _ <;> simp
    · rfl
    · rfl
    · rfl
    · rfl
  have hstep1 : condEntropyRVReal
        (fun ω : VirtualChannelSample n m₁ m₂ ↦ uncachedMsg ω.1.2.2.1 ω.1.2.1)
        (fun ω ↦ (F₁ ω.1 (virtualS1 ω), ω.2)) P_v ≤
      condEntropyRVReal
        (fun ω : VirtualChannelSample n m₁ m₂ ↦ uncachedMsg ω.1.2.2.1 ω.1.2.1)
        (fun ω ↦ V_rx2 (ω.1, ω.2.1)) P_v := by
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hdet : condEntropyRVReal
      (fun ω : VirtualChannelSample n m₁ m₂ ↦ uncachedMsg ω.1.2.2.1 ω.1.2.1)
      (fun ω ↦ (ω.1.2.1, V_rx2 (ω.1, ω.2.1))) P_v = 0 := by
    let g : (Fin m₂ → ZMod 2) × ((Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → Bool) ×
        (Fin m₁ → Bool) × (Fin n → Bool)) → Fin m₂ → ZMod 2 :=
      fun z ↦ uncachedMsg z.2.2.2.1 z.1
    change condEntropyRVReal (g ∘ fun ω ↦ (ω.1.2.1, V_rx2 (ω.1, ω.2.1)))
      (fun ω ↦ (ω.1.2.1, V_rx2 (ω.1, ω.2.1))) P_v = 0
    exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable
  exact hstep1.trans (condEntropyRVReal_le_of_det
    (U := fun ω : VirtualChannelSample n m₁ m₂ ↦ ω.1.2.1)
    (V := fun ω : VirtualChannelSample n m₁ m₂ ↦ uncachedMsg ω.1.2.2.1 ω.1.2.1)
    (W := fun ω : VirtualChannelSample n m₁ m₂ ↦ V_rx2 (ω.1, ω.2.1)) (P := P_v)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable hdet)

/-- **Finite-blocklength no-CSIT bound B2**: for any `NoCSITNonBlindEncoder`,
`NoCSITBlockDecoder`, and
$0 \le \delta_1 \le \delta_2 \le 1$,
$$m_1 + \epsilon_1 m_2 \le n (1 - \delta_1) + (m_1 \lambda_1 + 1) + (m_2 \lambda_2 + 1).$$ -/
theorem finite_bound_B2_noCSITNonBlind {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂) (dec : NoCSITBlockDecoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    (m₁ : ℝ) + ε₁ * (m₂ : ℝ) ≤
      (n : ℝ) * (1 - δ₁) +
        ((m₁ : ℝ) * rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 + 1) +
        ((m₂ : ℝ) * rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 + 1) := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  have hchain_lhs := condEntropyRVReal_prod_left (U := uncachedW2AtRx1RV) (V := msg1RV)
    (W := fun ω ↦ (cachedW2AtRx1RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hm1 := condEntropyRVReal_msg1_given_cachedW2_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hm2u := condEntropyRVReal_uncachedW2_given_msg1_cachedW2_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hdet := condEntropyRVReal_eq_add_of_det
    (U := fun ω ↦ (uncachedW2AtRx1RV ω, msg1RV ω))
    (V := rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
    (W := fun ω ↦ (cachedW2AtRx1RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
    (condEntropyRVReal_rx1_given_stronger_split enc.toDelayedCSITNonBlindEncoder P)
  have hchain_rem := condEntropyRVReal_prod_left (U := uncachedW2AtRx1RV) (V := msg1RV)
    (W := fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω, cachedW2AtRx1RV ω, stateRV ω))
    (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hswap_rem : condEntropyRVReal uncachedW2AtRx1RV
        (fun ω ↦ (msg1RV ω, rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω,
          cachedW2AtRx1RV ω, stateRV ω)) P =
      condEntropyRVReal uncachedW2AtRx1RV
        (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω,
          msg1RV ω, cachedW2AtRx1RV ω, stateRV ω)) P :=
    condEntropyRVReal_congr_right_mutual (P := P) uncachedW2AtRx1RV
      (fun q : (Fin m₁ → ZMod 2) × (Fin n → ZMod 2) × (Fin m₂ → ZMod 2) ×
          GlobalStateCache n m₁ m₂ ↦ (q.2.1, q.1, q.2.2)) (fun _ ↦ rfl)
      (fun r ↦ (r.2.1, r.1, r.2.2)) (fun _ ↦ rfl)
  have hcap := condEntropyRVReal_rx1OutputRV_le enc.toDelayedCSITNonBlindEncoder cachedW2AtRx1RV
    δ₁ δ₂ ε₁ ε₂ hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hstrong := condEntropyRVReal_uncachedW2_given_rx1_msg1_le_rx2 enc
    hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hfano1 := fano_rx1_cached_condEntropyRVReal enc.toDelayedCSITNonBlindEncoder
    dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hfano2 := fano_rx2_cached_condEntropyRVReal enc.toDelayedCSITNonBlindEncoder
    dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hmul : ((m₁ : ℝ) + ε₁ * (m₂ : ℝ)) * Real.log 2 ≤
      ((n : ℝ) * (1 - δ₁) +
        ((m₁ : ℝ) * rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 + 1) +
        ((m₂ : ℝ) * rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 + 1)) * Real.log 2 := by
    linarith [Real.binEntropy_le_log_two (p := rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder
        dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
        hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1),
      Real.binEntropy_le_log_two (p := rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder
        dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
        hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)]
  exact le_of_mul_le_mul_right hmul (Real.log_pos one_lt_two)

/-- **Asymptotic no-CSIT converse bound B2**: for
$0 \le \delta_1 \le \delta_2 \le 1$, every rate pair in `operationalCapacityNoCSITNonBlind`
satisfies $R_1 + \epsilon_1 R_2 \le 1 - \delta_1$. -/
theorem converse_bound_B2_noCSITNonBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1}
    (h12 : δ₁ ≤ δ₂) {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) :
    R.1 + ε₁ * R.2 ≤ 1 - δ₁ := by
  rw [operationalCapacityNoCSITNonBlind_def] at hR
  have hcl : IsClosed {P : ℝ × ℝ | P.1 + ε₁ * P.2 ≤ 1 - δ₁} :=
    isClosed_le (continuous_fst.add (continuous_const.mul continuous_snd)) continuous_const
  refine closure_minimal ?_ hcl hR
  rintro P ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩
  have hlim := limit_of_finite_linear_bound (a := 1) (b := ε₁) (C := 1 - δ₁) (c₁ := 1) (c₂ := 1)
    hR₁ hR₂ herr₁ herr₂ fun n ↦ by
      have hfin := finite_bound_B2_noCSITNonBlind (enc n) (dec n)
        hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      linarith
  simpa using hlim

end NoCSITBoundB2

/-! ### 4. No-CSIT leakage lemma, bound B1, and Theorem 1 converse -/

section NoCSITConverse

/-- **No-CSIT leakage inequality**: for any
`NoCSITNonBlindEncoder` and $0 \le \delta_1 \le \delta_2 < 1$,
$$\beta_1^{\mathrm{no}}(\delta_1, \delta_2, \epsilon_2)\, H(Y_1^n \mid W_2, G^n) \le
  H(Y_2^n \mid W_{1|2}, W_2, G^n) + H(W_1 \mid Y_1^n, W_2, G^n).$$ -/
theorem leakage_lemma_noCSIT {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    betaNo1 δ₁ δ₂ ε₂ *
        condEntropyRVReal (rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
          (fun ω ↦ (msg2RV ω, stateRV ω))
          (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
            hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      condEntropyRVReal (rx2OutputRV enc.toDelayedCSITNonBlindEncoder)
          (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
          (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
            hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure +
        condEntropyRVReal msg1RV
          (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω, msg2RV ω, stateRV ω))
          (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 (h12.trans_lt hδ₂1).le
            (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  have hdiv := noCSIT_output_condEntropyRVReal_div_le enc hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hsplit := condEntropyRVReal_eq_add_of_det (U := uncachedW1AtRx2RV)
    (V := rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
    (W := fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
    (condEntropyRVReal_rx1_given_uncachedW1_split enc.toDelayedCSITNonBlindEncoder P)
  have hunc := condEntropyRVReal_uncachedW1_given_cachedW1_msg2_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hm1 := condEntropyRVReal_msg1_given_msg2_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  rw [← hm1] at hunc
  have hdet_y1 := condEntropyRVReal_le_of_det (U := msg1RV)
    (V := rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
    (W := fun ω ↦ (msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
    (condEntropyRVReal_rx1OutputRV_given_msgs_state enc.toDelayedCSITNonBlindEncoder P)
  have hrem_det : condEntropyRVReal uncachedW1AtRx2RV
      (fun ω ↦ (msg1RV ω, rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω,
        cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P = 0 := by
    let g : (Fin m₁ → ZMod 2) × (Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) ×
        GlobalStateCache n m₁ m₂ → Fin m₁ → ZMod 2 :=
      fun z ↦ uncachedMsg z.2.2.2.2.e₂ z.1
    have hEq : uncachedW1AtRx2RV = g ∘ fun ω ↦ (msg1RV ω,
        rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω,
        cachedW1AtRx2RV ω, msg2RV ω, stateRV ω) := by
      ext ω i; simp [g]
    rw [hEq]
    exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable
  have hrem1 := condEntropyRVReal_le_of_det (U := msg1RV) (V := uncachedW1AtRx2RV)
    (W := fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω,
      cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable hrem_det
  have hrem2 : condEntropyRVReal msg1RV
        (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω,
          cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P ≤
      condEntropyRVReal msg1RV
        (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω, msg2RV ω, stateRV ω)) P := by
    let drop : (Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) ×
        GlobalStateCache n m₁ m₂ →
        (Fin n → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ :=
      fun q ↦ (q.1, q.2.2)
    exact condEntropyRVReal_le_comp_right (h := drop) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hrem_le := hrem1.trans hrem2
  have hr_nn : 0 ≤ (1 - δ₂) / (1 - δ₁) :=
    div_nonneg (sub_pos.mpr hδ₂1).le (sub_pos.mpr (h12.trans_lt hδ₂1)).le
  have hr_le : (1 - δ₂) / (1 - δ₁) ≤ 1 :=
    (div_le_one (sub_pos.mpr (h12.trans_lt hδ₂1))).mpr (by linarith)
  have hstep : ε₂ * condEntropyRVReal (rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
        (fun ω ↦ (msg2RV ω, stateRV ω)) P -
      condEntropyRVReal msg1RV
        (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω, msg2RV ω, stateRV ω)) P ≤
      condEntropyRVReal (rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P := by
    have hmul := mul_le_mul_of_nonneg_left hdet_y1 hε₂0
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hstep hr_nn
  have hnn_fano := condEntropyRVReal_nonneg msg1RV
    (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω, msg2RV ω, stateRV ω)) P
  have hcoeff := mul_le_mul_of_nonneg_right hr_le hnn_fano
  rw [betaNo1_of_le h12 (h12.trans_lt hδ₂1)]
  have hcomm : (1 - δ₂) / (1 - δ₁) * (ε₂ * condEntropyRVReal
      (rx1OutputRV enc.toDelayedCSITNonBlindEncoder) (fun ω ↦ (msg2RV ω, stateRV ω)) P) =
      ε₂ * ((1 - δ₂) / (1 - δ₁)) * condEntropyRVReal
      (rx1OutputRV enc.toDelayedCSITNonBlindEncoder) (fun ω ↦ (msg2RV ω, stateRV ω)) P := by ring
  linarith

/-- **Finite-blocklength no-CSIT bound B1**: for any
`NoCSITNonBlindEncoder`, `NoCSITBlockDecoder`, and $0 \le \delta_1 \le \delta_2 < 1$,
$$\beta_1^{\mathrm{no}} m_1 + m_2 \le n (1 - \delta_2) + 2 (m_1 \lambda_1 + 1) +
  (m_2 \lambda_2 + 1).$$ -/
theorem finite_bound_B1_noCSITNonBlind {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂) (dec : NoCSITBlockDecoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    betaNo1 δ₁ δ₂ ε₂ * (m₁ : ℝ) + (m₂ : ℝ) ≤
      (n : ℝ) * (1 - δ₂) +
        2 * ((m₁ : ℝ) * rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1) +
        ((m₂ : ℝ) * rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1) := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  have hm1 := condEntropyRVReal_msg1_given_msg2_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hm2 := condEntropyRVReal_msg2_given_cachedW1_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hchain1 := condEntropyRVReal_eq_add_of_det (U := msg1RV)
    (V := rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
    (W := fun ω ↦ (msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
    (condEntropyRVReal_rx1OutputRV_given_msgs_state enc.toDelayedCSITNonBlindEncoder P)
  have hchain2 := condEntropyRVReal_msg2_eq_sub_add enc.toDelayedCSITNonBlindEncoder P
  have hleak := leakage_lemma_noCSIT enc hδ₁0 h12 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hcap2 := condEntropyRVReal_rx2OutputRV_le enc.toDelayedCSITNonBlindEncoder cachedW1AtRx2RV
    δ₁ δ₂ ε₁ ε₂ hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hfano1 := fano_rx1_fullW2_condEntropyRVReal enc.toDelayedCSITNonBlindEncoder
    dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hfano2 := fano_rx2_cached_condEntropyRVReal enc.toDelayedCSITNonBlindEncoder
    dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hb_le : betaNo1 δ₁ δ₂ ε₂ ≤ 1 := by
    rw [betaNo1_def]
    calc
      ε₂ * min ((1 - δ₂) / (1 - δ₁)) 1 ≤ ε₂ * 1 :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hε₂0
      _ ≤ 1 := by linarith
  have hnn_f1 := condEntropyRVReal_nonneg msg1RV
    (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω, msg2RV ω, stateRV ω)) P
  have hbmul := mul_le_mul_of_nonneg_right hb_le hnn_f1
  have hmul : (betaNo1 δ₁ δ₂ ε₂ * (m₁ : ℝ) + (m₂ : ℝ)) * Real.log 2 ≤
      ((n : ℝ) * (1 - δ₂) +
        2 * ((m₁ : ℝ) * rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1) +
        ((m₂ : ℝ) * rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1)) *
        Real.log 2 := by
    have h1 : betaNo1 δ₁ δ₂ ε₂ * (m₁ : ℝ) * Real.log 2 =
        betaNo1 δ₁ δ₂ ε₂ * condEntropyRVReal (rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
          (fun ω ↦ (msg2RV ω, stateRV ω)) P +
        betaNo1 δ₁ δ₂ ε₂ * condEntropyRVReal msg1RV
          (fun ω ↦ (rx1OutputRV enc.toDelayedCSITNonBlindEncoder ω, msg2RV ω, stateRV ω)) P := by
      rw [mul_assoc, ← hm1, hchain1, mul_add]
    have hbin1 := Real.binEntropy_le_log_two (p := rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder
      dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
      hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
    have hbin2 := Real.binEntropy_le_log_two (p := rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder
      dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
      hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
    have hstep : betaNo1 δ₁ δ₂ ε₂ * (m₁ : ℝ) * Real.log 2 + (m₂ : ℝ) * Real.log 2 ≤
        (n : ℝ) * (1 - δ₂) * Real.log 2 +
          2 * (Real.log 2 + rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder
            dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
            hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 *
            ((m₁ : ℝ) * Real.log 2)) +
          (Real.log 2 + rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder
            dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
            hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 *
            ((m₂ : ℝ) * Real.log 2)) := by
      linarith
    have hrhs : (n : ℝ) * (1 - δ₂) * Real.log 2 +
        2 * (Real.log 2 + rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 *
          ((m₁ : ℝ) * Real.log 2)) +
        (Real.log 2 + rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder
          dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 *
          ((m₂ : ℝ) * Real.log 2)) =
        ((n : ℝ) * (1 - δ₂) +
          2 * ((m₁ : ℝ) * rx1AvgErrorProb enc.toDelayedCSITNonBlindEncoder
            dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
            hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1) +
          ((m₂ : ℝ) * rx2AvgErrorProb enc.toDelayedCSITNonBlindEncoder
            dec.toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂
            hδ₁0 (h12.trans_lt hδ₂1).le (hδ₁0.trans h12) hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1)) *
          Real.log 2 := by ring
    rw [add_mul]
    linarith
  exact le_of_mul_le_mul_right hmul (Real.log_pos one_lt_two)

/-- **Asymptotic no-CSIT converse bound B1**: for
$0 \le \delta_1 \le \delta_2 < 1$, every rate pair in `operationalCapacityNoCSITNonBlind`
satisfies $\beta_1^{\mathrm{no}}(\delta_1, \delta_2, \epsilon_2) R_1 + R_2 \le 1 - \delta_2$. -/
theorem converse_bound_B1_noCSITNonBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1}
    (h12 : δ₁ ≤ δ₂) (hδ₂lt : δ₂ < 1) {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) :
    betaNo1 δ₁ δ₂ ε₂ * R.1 + R.2 ≤ 1 - δ₂ := by
  rw [operationalCapacityNoCSITNonBlind_def] at hR
  have hcl : IsClosed {P : ℝ × ℝ | betaNo1 δ₁ δ₂ ε₂ * P.1 + P.2 ≤ 1 - δ₂} :=
    isClosed_le ((continuous_const.mul continuous_fst).add continuous_snd) continuous_const
  refine closure_minimal ?_ hcl hR
  rintro P ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩
  have hlim := limit_of_finite_linear_bound (a := betaNo1 δ₁ δ₂ ε₂) (b := 1) (C := 1 - δ₂)
    (c₁ := 2) (c₂ := 1) hR₁ hR₂ herr₁ herr₂ fun n ↦ by
      have hfin := finite_bound_B1_noCSITNonBlind (enc n) (dec n)
        hδ₁0 h12 hδ₂lt hε₁0 hε₁1 hε₂0 hε₂1
      linarith
  simpa using hlim

/-- **Converse of the no-CSIT non-blind capacity region**:
for all $0 \le \delta_1 < 1$, $0 \le \delta_2 < 1$, and $\epsilon_1, \epsilon_2 \in [0, 1]$,
$$\mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}} \subseteq
  \mathrm{nonBlindNNCapacityRegion}\;\delta_1\;\delta_2\;\epsilon_1\;\epsilon_2.$$ -/
theorem converse_operationalCapacityNoCSITNonBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      nonBlindNNCapacityRegion δ₁ δ₂ ε₁ ε₂ := by
  have hle_case : ∀ {a₁ a₂ e₁ e₂ : ℝ} (ha₁0 : 0 ≤ a₁) (ha₁1 : a₁ < 1) (ha₂0 : 0 ≤ a₂)
      (ha₂1 : a₂ < 1) (he₁0 : 0 ≤ e₁) (he₁1 : e₁ ≤ 1) (he₂0 : 0 ≤ e₂) (he₂1 : e₂ ≤ 1),
      a₁ ≤ a₂ →
      operationalCapacityNoCSITNonBlind a₁ a₂ e₁ e₂
          ha₁0 ha₁1.le ha₂0 ha₂1.le he₁0 he₁1 he₂0 he₂1 ⊆
        nonBlindNNCapacityRegion a₁ a₂ e₁ e₂ := by
    intro a₁ a₂ e₁ e₂ ha₁0 ha₁1 ha₂0 ha₂1 he₁0 he₁1 he₂0 he₂1 h12 R hR
    have hnn := nonneg_of_mem_operationalCapacityDelayedCSITNonBlind
      (operationalCapacityNoCSITNonBlind_subset_delayedCSITNonBlind a₁ a₂ e₁ e₂
        ha₁0 ha₁1.le ha₂0 ha₂1.le he₁0 he₁1 he₂0 he₂1 hR)
    have hB1 := converse_bound_B1_noCSITNonBlind h12 ha₂1 hR
    have hB2 := converse_bound_B2_noCSITNonBlind h12 hR
    rw [nonBlindNNCapacityRegion_eq_simplified_of_le h12 ha₂1, mem_nonBlindNNSimplifiedRegion_iff]
    rw [betaNo1_of_le h12 ha₁1] at hB1
    exact ⟨hnn.1, hnn.2, hB1, hB2⟩
  rcases le_total δ₁ δ₂ with h12 | h21
  · exact hle_case hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 h12
  · intro R hR
    have hSwap := hle_case hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1 h21
      (swap_mem_operationalCapacityNoCSITNonBlind hR)
    simpa only [Prod.swap_swap] using swap_mem_nonBlindNNCapacityRegion hSwap

end NoCSITConverse

/-! ### 5. Delayed-CSIT leakage lemma and Lemma 1 converse -/

section DelayedCSITConverse

/-- **Delayed-CSIT leakage inequality**: for any
`DelayedCSITNonBlindEncoder` and $0 \le \delta_1 < 1$, $0 \le \delta_2 < 1$,
$$\beta_1^{\mathrm{delayed}}(\delta_1, \delta_2, \epsilon_2)\,
    H\bigl((Y_1^n, Y_2^n) \;\big|\; W_2, G^n\bigr) \le
  H(Y_2^n \mid W_{1|2}, W_2, G^n) + H(W_1 \mid Y_1^n, W_2, G^n).$$ -/
theorem leakage_lemma_delayedCSIT {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    betaDelayed1 δ₁ δ₂ ε₂ *
        condEntropyRVReal (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
          (fun ω ↦ (msg2RV ω, stateRV ω))
          (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      condEntropyRVReal (rx2OutputRV enc)
          (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
          (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure +
        condEntropyRVReal msg1RV
          (fun ω ↦ (rx1OutputRV enc ω, msg2RV ω, stateRV ω))
          (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  have hdiv := delayedCSIT_joint_output_condEntropyRVReal_le enc
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hsplit := condEntropyRVReal_eq_add_of_det (U := uncachedW1AtRx2RV)
    (V := fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
    (W := fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
    (condEntropyRVReal_rx1_rx2_given_uncachedW1_split enc P)
  have hunc := condEntropyRVReal_uncachedW1_given_cachedW1_msg2_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hm1 := condEntropyRVReal_msg1_given_msg2_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  rw [← hm1] at hunc
  have hdet_y := condEntropyRVReal_le_of_det (U := msg1RV)
    (V := fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
    (W := fun ω ↦ (msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
    (condEntropyRVReal_rx1_rx2_given_msgs_state enc P)
  have hrem_det : condEntropyRVReal uncachedW1AtRx2RV
      (fun ω ↦ (msg1RV ω, (rx1OutputRV enc ω, rx2OutputRV enc ω),
        cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P = 0 := by
    let g : (Fin m₁ → ZMod 2) × ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ×
        (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ → Fin m₁ → ZMod 2 :=
      fun z ↦ uncachedMsg z.2.2.2.2.e₂ z.1
    have hEq : uncachedW1AtRx2RV = g ∘ fun ω ↦ (msg1RV ω, (rx1OutputRV enc ω, rx2OutputRV enc ω),
        cachedW1AtRx2RV ω, msg2RV ω, stateRV ω) := by
      ext ω i; simp [g]
    rw [hEq]
    exact condEntropyRVReal_comp_self Measurable.of_discrete Measurable.of_discrete.aemeasurable
  have hrem1 := condEntropyRVReal_le_of_det (U := msg1RV) (V := uncachedW1AtRx2RV)
    (W := fun ω ↦ ((rx1OutputRV enc ω, rx2OutputRV enc ω),
      cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable hrem_det
  have hrem2 : condEntropyRVReal msg1RV
        (fun ω ↦ ((rx1OutputRV enc ω, rx2OutputRV enc ω),
          cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P ≤
      condEntropyRVReal msg1RV (fun ω ↦ (rx1OutputRV enc ω, msg2RV ω, stateRV ω)) P := by
    let drop : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) × (Fin m₁ → ZMod 2) ×
        (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ →
        (Fin n → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ :=
      fun q ↦ (q.1.1, q.2.2)
    exact condEntropyRVReal_le_comp_right (h := drop) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hrem_le := hrem1.trans hrem2
  have hd_pos : 0 < 1 - δ₁ * δ₂ := by nlinarith
  have hr_nn : 0 ≤ (1 - δ₂) / (1 - δ₁ * δ₂) := div_nonneg (sub_pos.mpr hδ₂1).le hd_pos.le
  have hr_le : (1 - δ₂) / (1 - δ₁ * δ₂) ≤ 1 := (div_le_one hd_pos).mpr (by nlinarith)
  have hstep : ε₂ * condEntropyRVReal (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
        (fun ω ↦ (msg2RV ω, stateRV ω)) P -
      condEntropyRVReal msg1RV (fun ω ↦ (rx1OutputRV enc ω, msg2RV ω, stateRV ω)) P ≤
      condEntropyRVReal (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P := by
    have hmul := mul_le_mul_of_nonneg_left hdet_y hε₂0
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hstep hr_nn
  have hnn_fano := condEntropyRVReal_nonneg msg1RV
    (fun ω ↦ (rx1OutputRV enc ω, msg2RV ω, stateRV ω)) P
  have hcoeff := mul_le_mul_of_nonneg_right hr_le hnn_fano
  rw [betaDelayed1_def]
  have hcomm : (1 - δ₂) / (1 - δ₁ * δ₂) * (ε₂ * condEntropyRVReal
      (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω)) (fun ω ↦ (msg2RV ω, stateRV ω)) P) =
      ε₂ * ((1 - δ₂) / (1 - δ₁ * δ₂)) * condEntropyRVReal
      (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω)) (fun ω ↦ (msg2RV ω, stateRV ω)) P := by ring
  linarith

/-- **Finite-blocklength delayed-CSIT slanted outer bound**: for any `DelayedCSITNonBlindEncoder`,
`DelayedCSITBlockDecoder`, and $0 \le \delta_1, \delta_2 < 1$,
$$\beta_1^{\mathrm{delayed}} m_1 + m_2 \le n (1 - \delta_2) + 2 (m_1 \lambda_1 + 1) +
  (m_2 \lambda_2 + 1).$$ -/
theorem finite_bound_delayedCSIT_1 {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    betaDelayed1 δ₁ δ₂ ε₂ * (m₁ : ℝ) + (m₂ : ℝ) ≤
      (n : ℝ) * (1 - δ₂) +
        2 * ((m₁ : ℝ) * rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1) +
        ((m₂ : ℝ) * rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1) := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  have hm1 := condEntropyRVReal_msg1_given_msg2_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hm2 := condEntropyRVReal_msg2_given_cachedW1_state (n := n) (m₁ := m₁) (m₂ := m₂)
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hchain1 := condEntropyRVReal_eq_add_of_det (U := msg1RV)
    (V := fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
    (W := fun ω ↦ (msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
    (condEntropyRVReal_rx1_rx2_given_msgs_state enc P)
  have hdrop_y2 : condEntropyRVReal msg1RV
        (fun ω ↦ ((rx1OutputRV enc ω, rx2OutputRV enc ω), msg2RV ω, stateRV ω)) P ≤
      condEntropyRVReal msg1RV (fun ω ↦ (rx1OutputRV enc ω, msg2RV ω, stateRV ω)) P := by
    let drop : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) × (Fin m₂ → ZMod 2) ×
        GlobalStateCache n m₁ m₂ →
        (Fin n → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ :=
      fun q ↦ (q.1.1, q.2)
    exact condEntropyRVReal_le_comp_right (h := drop) Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have hchain2 := condEntropyRVReal_msg2_eq_sub_add enc P
  have hleak := leakage_lemma_delayedCSIT enc hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  have hcap2 := condEntropyRVReal_rx2OutputRV_le enc cachedW1AtRx2RV
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hfano1 := fano_rx1_fullW2_condEntropyRVReal enc dec
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hfano2 := fano_rx2_cached_condEntropyRVReal enc dec
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1
  have hb_nn := betaDelayed1_nonneg hδ₁0 hδ₁1 hδ₂1.le hε₂0
  have hb_le : betaDelayed1 δ₁ δ₂ ε₂ ≤ 1 := by
    rw [betaDelayed1_def]
    have hd_pos : 0 < 1 - δ₁ * δ₂ := by nlinarith
    have hr_le : (1 - δ₂) / (1 - δ₁ * δ₂) ≤ 1 := (div_le_one hd_pos).mpr (by nlinarith)
    calc
      ε₂ * ((1 - δ₂) / (1 - δ₁ * δ₂)) ≤ ε₂ * 1 := mul_le_mul_of_nonneg_left hr_le hε₂0
      _ ≤ 1 := by linarith
  have hnn_f1 := condEntropyRVReal_nonneg msg1RV
    (fun ω ↦ (rx1OutputRV enc ω, msg2RV ω, stateRV ω)) P
  have hbdrop := mul_le_mul_of_nonneg_left hdrop_y2 hb_nn
  have hbmul := mul_le_mul_of_nonneg_right hb_le hnn_f1
  have hmul : (betaDelayed1 δ₁ δ₂ ε₂ * (m₁ : ℝ) + (m₂ : ℝ)) * Real.log 2 ≤
      ((n : ℝ) * (1 - δ₂) +
        2 * ((m₁ : ℝ) * rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1) +
        ((m₂ : ℝ) * rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1)) * Real.log 2 := by
    have h1 : betaDelayed1 δ₁ δ₂ ε₂ * (m₁ : ℝ) * Real.log 2 =
        betaDelayed1 δ₁ δ₂ ε₂ *
          condEntropyRVReal (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
            (fun ω ↦ (msg2RV ω, stateRV ω)) P +
        betaDelayed1 δ₁ δ₂ ε₂ *
          condEntropyRVReal msg1RV
            (fun ω ↦ ((rx1OutputRV enc ω, rx2OutputRV enc ω), msg2RV ω, stateRV ω)) P := by
      rw [mul_assoc, ← hm1, hchain1, mul_add]
    have hbin1 := Real.binEntropy_le_log_two (p := rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
    have hbin2 := Real.binEntropy_le_log_two (p := rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1)
    have hstep : betaDelayed1 δ₁ δ₂ ε₂ * (m₁ : ℝ) * Real.log 2 + (m₂ : ℝ) * Real.log 2 ≤
        (n : ℝ) * (1 - δ₂) * Real.log 2 +
          2 * (Real.log 2 + rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 * ((m₁ : ℝ) * Real.log 2)) +
          (Real.log 2 + rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 * ((m₂ : ℝ) * Real.log 2)) := by
      linarith
    have hrhs : (n : ℝ) * (1 - δ₂) * Real.log 2 +
        2 * (Real.log 2 + rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 * ((m₁ : ℝ) * Real.log 2)) +
        (Real.log 2 + rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 * ((m₂ : ℝ) * Real.log 2)) =
        ((n : ℝ) * (1 - δ₂) +
          2 * ((m₁ : ℝ) * rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1) +
          ((m₂ : ℝ) * rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 + 1)) * Real.log 2 := by ring
    rw [add_mul]
    linarith
  exact le_of_mul_le_mul_right hmul (Real.log_pos one_lt_two)

/-- **Asymptotic delayed-CSIT slanted outer bound**:
for $0 \le \delta_1 < 1$ and $0 \le \delta_2 < 1$, every rate pair in
`operationalCapacityDelayedCSITNonBlind` satisfies
$\beta_1^{\mathrm{delayed}}(\delta_1, \delta_2, \epsilon_2) R_1 + R_2 \le 1 - \delta_2$. -/
theorem converse_bound_delayedCSIT_1 {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1}
    (hδ₁lt : δ₁ < 1) (hδ₂lt : δ₂ < 1) {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) :
    betaDelayed1 δ₁ δ₂ ε₂ * R.1 + R.2 ≤ 1 - δ₂ := by
  rw [operationalCapacityDelayedCSITNonBlind_def] at hR
  have hcl : IsClosed {P : ℝ × ℝ | betaDelayed1 δ₁ δ₂ ε₂ * P.1 + P.2 ≤ 1 - δ₂} :=
    isClosed_le ((continuous_const.mul continuous_fst).add continuous_snd) continuous_const
  refine closure_minimal ?_ hcl hR
  rintro P ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩
  have hlim := limit_of_finite_linear_bound (a := betaDelayed1 δ₁ δ₂ ε₂) (b := 1) (C := 1 - δ₂)
    (c₁ := 2) (c₂ := 1) hR₁ hR₂ herr₁ herr₂ fun n ↦ by
      have hfin := finite_bound_delayedCSIT_1 (enc n) (dec n)
        hδ₁0 hδ₁lt hδ₂0 hδ₂lt hε₁0 hε₁1 hε₂0 hε₂1
      linarith
  simpa using hlim

/-- **Delayed-CSIT capacity outer bound**: for all $0 \le \delta_1 < 1$, $0 \le \delta_2 < 1$, and
$\epsilon_1, \epsilon_2 \in [0, 1]$,
$$\mathcal{C}_{\mathrm{DD}}^{\mathrm{non\text{-}blind}} \subseteq
  \mathrm{delayedCSITOuterRegion}\;\delta_1\;\delta_2\;\epsilon_1\;\epsilon_2.$$ -/
theorem converse_operationalCapacityDelayedCSITNonBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      delayedCSITOuterRegion δ₁ δ₂ ε₁ ε₂ := by
  intro R hR
  have hnn := nonneg_of_mem_operationalCapacityDelayedCSITNonBlind hR
  have h1 := rx1_rate_le_of_mem_operationalCapacityDelayedCSITNonBlind hR
  have h2 := rx2_rate_le_of_mem_operationalCapacityDelayedCSITNonBlind hR
  have hB1 := converse_bound_delayedCSIT_1 hδ₁1 hδ₂1 hR
  have hB2 := converse_bound_delayedCSIT_1 hδ₂1 hδ₁1
    (swap_mem_operationalCapacityDelayedCSITNonBlind hR)
  rw [betaDelayed1_swap, Prod.fst_swap, Prod.snd_swap] at hB2
  rw [mem_delayedCSITOuterRegion_iff]
  exact ⟨hnn.1, h1, hnn.2, h2, hB1, hB2⟩

end DelayedCSITConverse

end Papers.arxiv_2105_00323

end
