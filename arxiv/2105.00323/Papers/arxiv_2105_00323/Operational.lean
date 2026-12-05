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

public import Papers.arxiv_2105_00323.Decoders

/-!
# Channel Random Variables, Fano Conditional Entropy Bridges, and Operational Capacity Regions

This module formalizes the finite-blocklength channel random variables on `JointChannelSample`,
the conditional Shannon entropy Fano bounds connecting `condEntropyRVReal` on
`(jointChannelPMF ...).toMeasure` directly to `rx1AvgErrorProb` and `rx2AvgErrorProb`, and the
Section II (`\label{Section:Problem_BIC}`, lines 309–310) operational achievability predicates
`IsAchievable*` and operational capacity regions `operationalCapacity*` across the NN / DN / DD
feedback and Blind / Semi-Blind / Non-Blind transmitter hierarchy.

## Main declarations

- **Channel random variables on `JointChannelSample`**:
  `msg1RV`, `msg2RV`, `stateRV`, `cachedW1AtRx2RV`, `uncachedW1AtRx2RV`, `cachedW2AtRx1RV`,
  `uncachedW2AtRx1RV`, `txWordRV`, `rx1OutputRV`, `rx2OutputRV`.
- **Direct Fano conditional entropy bounds on `(jointChannelPMF ...).toMeasure`**:
  `fano_rx1_cached_condEntropyRVReal`, `fano_rx1_fullW2_condEntropyRVReal`,
  `fano_rx2_cached_condEntropyRVReal`.
- **Operational achievability and operational capacity regions**:
  `IsAchievable*`, `operationalCapacity*`, `(0, 0)` achievability, coordinate nonnegativity,
  hierarchy inclusions, and receiver-swap symmetries.

## Source correspondence

In `main.tex`:
- `\label{Section:Problem_BIC}` (lines 302–310): `IsAchievable*`, `operationalCapacity*`.
- `\label{Section:Converse_BIC}` (lines 553, 578, 611) and `\label{LEM:Capacity_Out_BIC_Delayed}`:
  `fano_rx1_cached_condEntropyRVReal`, `fano_rx1_fullW2_condEntropyRVReal`,
  `fano_rx2_cached_condEntropyRVReal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

/-! ### 1. Finite-blocklength channel random variables and Fano bounds -/

section ChannelRVsAndFano

/-- Message 1 random variable $W_1(\omega) \in \mathbb{F}_2^{m_1}$. -/
def msg1RV {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : Fin m₁ → ZMod 2 := ω.1

lemma msg1RV_def {n m₁ m₂ : ℕ} : (msg1RV : JointChannelSample n m₁ m₂ → _) = fun ω ↦ ω.1 := by rfl

@[simp, grind =]
theorem msg1RV_apply {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : msg1RV ω = ω.1 := by rfl

/-- Message 2 random variable $W_2(\omega) \in \mathbb{F}_2^{m_2}$. -/
def msg2RV {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : Fin m₂ → ZMod 2 := ω.2.1

lemma msg2RV_def {n m₁ m₂ : ℕ} :
    (msg2RV : JointChannelSample n m₁ m₂ → _) = fun ω ↦ ω.2.1 := by rfl

@[simp, grind =]
theorem msg2RV_apply {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : msg2RV ω = ω.2.1 := by rfl

/-- Global channel state and cache realization random variable $G^n(\omega)$. -/
def stateRV {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : GlobalStateCache n m₁ m₂ := ω.2.2

lemma stateRV_def {n m₁ m₂ : ℕ} :
    (stateRV : JointChannelSample n m₁ m₂ → _) = fun ω ↦ ω.2.2 := by rfl

@[simp, grind =]
theorem stateRV_apply {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : stateRV ω = ω.2.2 := by rfl

/-- Cached component $W_{1|2}(\omega) = E_2(\omega) W_1(\omega)$. -/
def cachedW1AtRx2RV {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : Fin m₁ → ZMod 2 :=
  cachedMsg ω.2.2.e₂ ω.1

lemma cachedW1AtRx2RV_def {n m₁ m₂ : ℕ} :
    (cachedW1AtRx2RV : JointChannelSample n m₁ m₂ → _) = fun ω ↦ cachedMsg ω.2.2.e₂ ω.1 := by rfl

@[simp, grind =]
theorem cachedW1AtRx2RV_apply {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) :
    cachedW1AtRx2RV ω = cachedMsg ω.2.2.e₂ ω.1 := by rfl

/-- Uncached component $\bar{W}_{1|2}(\omega) = (1 - E_2(\omega)) W_1(\omega)$. -/
def uncachedW1AtRx2RV {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : Fin m₁ → ZMod 2 :=
  uncachedMsg ω.2.2.e₂ ω.1

lemma uncachedW1AtRx2RV_def {n m₁ m₂ : ℕ} :
    (uncachedW1AtRx2RV : JointChannelSample n m₁ m₂ → _) = fun ω ↦ uncachedMsg ω.2.2.e₂ ω.1 := by
  rfl

@[simp, grind =]
theorem uncachedW1AtRx2RV_apply {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) :
    uncachedW1AtRx2RV ω = uncachedMsg ω.2.2.e₂ ω.1 := by rfl

/-- Cached component $W_{2|1}(\omega) = E_1(\omega) W_2(\omega)$. -/
def cachedW2AtRx1RV {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : Fin m₂ → ZMod 2 :=
  cachedMsg ω.2.2.e₁ ω.2.1

lemma cachedW2AtRx1RV_def {n m₁ m₂ : ℕ} :
    (cachedW2AtRx1RV : JointChannelSample n m₁ m₂ → _) = fun ω ↦ cachedMsg ω.2.2.e₁ ω.2.1 := by rfl

@[simp, grind =]
theorem cachedW2AtRx1RV_apply {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) :
    cachedW2AtRx1RV ω = cachedMsg ω.2.2.e₁ ω.2.1 := by rfl

/-- Uncached component $\bar{W}_{2|1}(\omega) = (1 - E_1(\omega)) W_2(\omega)$. -/
def uncachedW2AtRx1RV {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) : Fin m₂ → ZMod 2 :=
  uncachedMsg ω.2.2.e₁ ω.2.1

lemma uncachedW2AtRx1RV_def {n m₁ m₂ : ℕ} :
    (uncachedW2AtRx1RV : JointChannelSample n m₁ m₂ → _) = fun ω ↦ uncachedMsg ω.2.2.e₁ ω.2.1 := by
  rfl

@[simp, grind =]
theorem uncachedW2AtRx1RV_apply {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) :
    uncachedW2AtRx1RV ω = uncachedMsg ω.2.2.e₁ ω.2.1 := by rfl

/-- Transmitted codeword random variable $X^n(\omega)$ induced by `enc`. -/
def txWordRV {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (ω : JointChannelSample n m₁ m₂) : Fin n → ZMod 2 :=
  enc.transmittedWord ω.1 ω.2.1 ω.2.2

lemma txWordRV_def {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂) :
    txWordRV enc = fun ω ↦ enc.transmittedWord ω.1 ω.2.1 ω.2.2 := by rfl

@[simp, grind =]
theorem txWordRV_apply {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (ω : JointChannelSample n m₁ m₂) :
    txWordRV enc ω = enc.transmittedWord ω.1 ω.2.1 ω.2.2 := by rfl

/-- Receiver 1 output random variable $Y_1^n(\omega) = S_1^n(\omega) X^n(\omega)$. -/
def rx1OutputRV {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (ω : JointChannelSample n m₁ m₂) : Fin n → ZMod 2 :=
  blockErasureOutput ω.2.2.s₁ (txWordRV enc ω)

lemma rx1OutputRV_def {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂) :
    rx1OutputRV enc = fun ω ↦ blockErasureOutput ω.2.2.s₁ (txWordRV enc ω) := by rfl

@[simp, grind =]
theorem rx1OutputRV_apply {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (ω : JointChannelSample n m₁ m₂) :
    rx1OutputRV enc ω = blockErasureOutput ω.2.2.s₁ (enc.transmittedWord ω.1 ω.2.1 ω.2.2) := by rfl

/-- Receiver 2 output random variable $Y_2^n(\omega) = S_2^n(\omega) X^n(\omega)$. -/
def rx2OutputRV {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (ω : JointChannelSample n m₁ m₂) : Fin n → ZMod 2 :=
  blockErasureOutput ω.2.2.s₂ (txWordRV enc ω)

lemma rx2OutputRV_def {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂) :
    rx2OutputRV enc = fun ω ↦ blockErasureOutput ω.2.2.s₂ (txWordRV enc ω) := by rfl

@[simp, grind =]
theorem rx2OutputRV_apply {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (ω : JointChannelSample n m₁ m₂) :
    rx2OutputRV enc ω = blockErasureOutput ω.2.2.s₂ (enc.transmittedWord ω.1 ω.2.1 ω.2.2) := by rfl

theorem cachedW1AtRx2RV_add_uncachedW1AtRx2RV {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) :
    cachedW1AtRx2RV ω + uncachedW1AtRx2RV ω = msg1RV ω :=
  cachedMsg_add_uncachedMsg ω.2.2.e₂ ω.1

theorem cachedW2AtRx1RV_add_uncachedW2AtRx1RV {n m₁ m₂ : ℕ} (ω : JointChannelSample n m₁ m₂) :
    cachedW2AtRx1RV ω + uncachedW2AtRx1RV ω = msg2RV ω :=
  cachedMsg_add_uncachedMsg ω.2.2.e₁ ω.2.1

private lemma two_le_card_fin_zmod2 {m : ℕ} (hm : 1 ≤ m) :
    2 ≤ Fintype.card (Fin m → ZMod 2) := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  calc
    2 = 2 ^ 1 := (pow_one 2).symm
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm

private lemma log_card_fin_zmod2 (m : ℕ) :
    Real.log (Fintype.card (Fin m → ZMod 2)) = (m : ℝ) * Real.log 2 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- **Direct Fano bound at receiver 1 given $(Y_1^n, W_{2|1}, G^n)$** on
`(jointChannelPMF ...).toMeasure` (valid for all $m_1 \in \mathbb{N}$):
$$H(W_1 \mid Y_1^n, W_{2|1}, G^n) \le h_e(\lambda_{1,n}) + \lambda_{1,n}\, m_1 \ln 2.$$ -/
theorem fano_rx1_cached_condEntropyRVReal {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal msg1RV
      (fun ω ↦ (rx1OutputRV enc ω, cachedW2AtRx1RV ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      Real.binEntropy
        (rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) +
        rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 *
          ((m₁ : ℝ) * Real.log 2) := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
  · have hconst : (msg1RV : JointChannelSample n 0 m₂ → Fin 0 → ZMod 2) = fun _ ↦ 0 := by
      ext ω i; exact i.elim0
    rw [hconst, condEntropyRVReal_const_left 0 Measurable.of_discrete.aemeasurable, Nat.cast_zero,
      zero_mul, mul_zero, add_zero]
    exact Real.binEntropy_nonneg
      (rx1AvgErrorProb_nonneg enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
      (rx1AvgErrorProb_le_one enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
  · let gHat : (Fin n → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ →
        (Fin m₁ → ZMod 2) :=
      fun v ↦ dec.decode₁ v.1 v.2.2.s₁ v.2.2.s₂ v.2.1 v.2.2.e₁ v.2.2.e₂
    have hf := condEntropyRVReal_le_binEntropy_add_mul_log (two_le_card_fin_zmod2 hm₁)
      (U := msg1RV) (V := fun ω ↦ (rx1OutputRV enc ω, cachedW2AtRx1RV ω, stateRV ω)) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (gHat := gHat) Measurable.of_discrete
    have hset : {ω : JointChannelSample n m₁ m₂ |
        gHat (rx1OutputRV enc ω, cachedW2AtRx1RV ω, stateRV ω) ≠ msg1RV ω} =
        {ω | dec.estimateW1 (enc.transmittedWord ω.1 ω.2.1 ω.2.2) ω.2.1 ω.2.2 ≠ ω.1} := by
      ext ω; simp [gHat, DelayedCSITBlockDecoder.estimateW1_def]
    rw [hset, measureReal_error_rx1_eq_rx1AvgErrorProb] at hf
    have hc2 : (2 : ℝ) ≤ Fintype.card (Fin m₁ → ZMod 2) :=
      Nat.ofNat_le_cast.mpr (two_le_card_fin_zmod2 hm₁)
    have hlog : Real.log ((Fintype.card (Fin m₁ → ZMod 2) : ℝ) - 1) ≤ (m₁ : ℝ) * Real.log 2 := by
      rw [← log_card_fin_zmod2]
      exact Real.log_le_log (by linarith) (by linarith)
    have herr0 := rx1AvgErrorProb_nonneg enc dec δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    exact hf.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlog herr0) _)

/-- **Direct Fano bound at receiver 1 given $(Y_1^n, W_2, G^n)$** (`\label{Section:Converse_BIC}`,
lines 578 and 611):
$$H(W_1 \mid Y_1^n, W_2, G^n) \le h_e(\lambda_{1,n}) + \lambda_{1,n}\, m_1 \ln 2.$$ -/
theorem fano_rx1_fullW2_condEntropyRVReal {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal msg1RV
      (fun ω ↦ (rx1OutputRV enc ω, msg2RV ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      Real.binEntropy
        (rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) +
        rx1AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 *
          ((m₁ : ℝ) * Real.log 2) := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  let proj : (Fin n → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ →
      (Fin n → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ :=
    fun v ↦ (v.1, cachedMsg v.2.2.e₁ v.2.1, v.2.2)
  have hle := condEntropyRVReal_le_comp_right (U := msg1RV)
    (V := fun ω ↦ (rx1OutputRV enc ω, msg2RV ω, stateRV ω)) (P := P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    (h := proj) Measurable.of_discrete
  have hcomp : (proj ∘ fun ω : JointChannelSample n m₁ m₂ ↦
      (rx1OutputRV enc ω, msg2RV ω, stateRV ω)) =
      fun ω ↦ (rx1OutputRV enc ω, cachedW2AtRx1RV ω, stateRV ω) := by
    ext ω <;> simp [proj]
  rw [hcomp] at hle
  exact hle.trans (fano_rx1_cached_condEntropyRVReal enc dec δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)

/-- **Direct Fano bound at receiver 2 given $(Y_2^n, W_{1|2}, G^n)$** on
`(jointChannelPMF ...).toMeasure` (valid for all $m_2 \in \mathbb{N}$):
$$H(W_2 \mid Y_2^n, W_{1|2}, G^n) \le h_e(\lambda_{2,n}) + \lambda_{2,n}\, m_2 \ln 2.$$ -/
theorem fano_rx2_cached_condEntropyRVReal {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (dec : DelayedCSITBlockDecoder n m₁ m₂)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal msg2RV
      (fun ω ↦ (rx2OutputRV enc ω, cachedW1AtRx2RV ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      Real.binEntropy
        (rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) +
        rx2AvgErrorProb enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 *
          ((m₂ : ℝ) * Real.log 2) := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · have hconst : (msg2RV : JointChannelSample n m₁ 0 → Fin 0 → ZMod 2) = fun _ ↦ 0 := by
      ext ω i; exact i.elim0
    rw [hconst, condEntropyRVReal_const_left 0 Measurable.of_discrete.aemeasurable, Nat.cast_zero,
      zero_mul, mul_zero, add_zero]
    exact Real.binEntropy_nonneg
      (rx2AvgErrorProb_nonneg enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
      (rx2AvgErrorProb_le_one enc dec δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
  · let gHat : (Fin n → ZMod 2) × (Fin m₁ → ZMod 2) × GlobalStateCache n m₁ m₂ →
        (Fin m₂ → ZMod 2) :=
      fun v ↦ dec.decode₂ v.1 v.2.2.s₁ v.2.2.s₂ v.2.1 v.2.2.e₁ v.2.2.e₂
    have hf := condEntropyRVReal_le_binEntropy_add_mul_log (two_le_card_fin_zmod2 hm₂)
      (U := msg2RV) (V := fun ω ↦ (rx2OutputRV enc ω, cachedW1AtRx2RV ω, stateRV ω)) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (gHat := gHat) Measurable.of_discrete
    have hset : {ω : JointChannelSample n m₁ m₂ |
        gHat (rx2OutputRV enc ω, cachedW1AtRx2RV ω, stateRV ω) ≠ msg2RV ω} =
        {ω | dec.estimateW2 (enc.transmittedWord ω.1 ω.2.1 ω.2.2) ω.1 ω.2.2 ≠ ω.2.1} := by
      ext ω; simp [gHat, DelayedCSITBlockDecoder.estimateW2_def]
    rw [hset, measureReal_error_rx2_eq_rx2AvgErrorProb] at hf
    have hc2 : (2 : ℝ) ≤ Fintype.card (Fin m₂ → ZMod 2) :=
      Nat.ofNat_le_cast.mpr (two_le_card_fin_zmod2 hm₂)
    have hlog : Real.log ((Fintype.card (Fin m₂ → ZMod 2) : ℝ) - 1) ≤ (m₂ : ℝ) * Real.log 2 := by
      rw [← log_card_fin_zmod2]
      exact Real.log_le_log (by linarith) (by linarith)
    have herr0 := rx2AvgErrorProb_nonneg enc dec δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    exact hf.trans (add_le_add_right (mul_le_mul_of_nonneg_left hlog herr0) _)

end ChannelRVsAndFano

/-! ### 2. Section II operational achievability and operational capacity regions -/

section OperationalCapacity

/-- Swapping receivers in a `NoCSITBlindEncoder`. -/
def NoCSITBlindEncoder.swap {n m₁ m₂ : ℕ} (enc : NoCSITBlindEncoder n m₁ m₂) :
    NoCSITBlindEncoder n m₂ m₁ where
  encode t w₂ w₁ := enc.encode t w₁ w₂

@[simp, grind =]
theorem NoCSITBlindEncoder.transmittedWord_swap {n m₁ m₂ : ℕ} (enc : NoCSITBlindEncoder n m₁ m₂)
    (w₂ : Fin m₂ → ZMod 2) (w₁ : Fin m₁ → ZMod 2) :
    enc.swap.transmittedWord w₂ w₁ = enc.transmittedWord w₁ w₂ := by
  ext t; simp [NoCSITBlindEncoder.swap]

/-- Swapping `NoCSITSemiBlindRx1Encoder` into a `NoCSITSemiBlindRx2Encoder` on swapped messages. -/
def NoCSITSemiBlindRx1Encoder.swapToRx2 {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx1Encoder n m₂ m₁) : NoCSITSemiBlindRx2Encoder n m₁ m₂ where
  encode t w₁c w₁u w₂ e₂ := enc.encode t w₂ w₁c w₁u e₂

@[simp, grind =]
theorem NoCSITSemiBlindRx1Encoder.transmittedWord_swapToRx2 {n m₁ m₂ : ℕ}
    (enc : NoCSITSemiBlindRx1Encoder n m₂ m₁) (w₁ : Fin m₁ → ZMod 2) (w₂ : Fin m₂ → ZMod 2)
    (e₂ : Fin m₁ → Bool) :
    enc.swapToRx2.transmittedWord w₁ w₂ e₂ = enc.transmittedWord w₂ w₁ e₂ := by
  ext t; simp [NoCSITSemiBlindRx1Encoder.swapToRx2]

/-- Congruence for `rx1AvgErrorProb` when two encoder/decoder pairs produce identical receiver-1
estimates on all `(w₁, w₂, g)`. -/
theorem rx1AvgErrorProb_congr {n m₁ m₂ : ℕ}
    {enc₁ enc₂ : DelayedCSITNonBlindEncoder n m₁ m₂}
    {dec₁ dec₂ : DelayedCSITBlockDecoder n m₁ m₂}
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (h : ∀ w₁ w₂ g, dec₁.estimateW1 (enc₁.transmittedWord w₁ w₂ g) w₂ g =
      dec₂.estimateW1 (enc₂.transmittedWord w₁ w₂ g) w₂ g) :
    rx1AvgErrorProb enc₁ dec₁ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      rx1AvgErrorProb enc₂ dec₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  simp only [rx1AvgErrorProb_def, rx1CondErrorProb_def, rx1ErrorIndicator_def]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [h w.1 w.2 g]

/-- Congruence for `rx2AvgErrorProb` when two encoder/decoder pairs produce identical receiver-2
estimates on all `(w₁, w₂, g)`. -/
theorem rx2AvgErrorProb_congr {n m₁ m₂ : ℕ}
    {enc₁ enc₂ : DelayedCSITNonBlindEncoder n m₁ m₂}
    {dec₁ dec₂ : DelayedCSITBlockDecoder n m₁ m₂}
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (h : ∀ w₁ w₂ g, dec₁.estimateW2 (enc₁.transmittedWord w₁ w₂ g) w₁ g =
      dec₂.estimateW2 (enc₂.transmittedWord w₁ w₂ g) w₁ g) :
    rx2AvgErrorProb enc₁ dec₁ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      rx2AvgErrorProb enc₂ dec₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  simp only [rx2AvgErrorProb_def, rx2CondErrorProb_def, rx2ErrorIndicator_def]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun g _ ↦ ?_
  rw [h w.1 w.2 g]

/-- **Operational achievability under NN-blind** (`\label{Section:Problem_BIC}`, lines 309–310). -/
@[expose]
def IsAchievableNoCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, NoCSITBlindEncoder n (m₁ n) (m₂ n))
    (dec : ∀ n, NoCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational achievability under NN-semi-blind knowing $E_2$**. -/
@[expose]
def IsAchievableNoCSITSemiBlindRx2 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, NoCSITSemiBlindRx2Encoder n (m₁ n) (m₂ n))
    (dec : ∀ n, NoCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb (enc n).toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
        (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb (enc n).toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
        (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational achievability under NN-semi-blind knowing $E_1$**. -/
@[expose]
def IsAchievableNoCSITSemiBlindRx1 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, NoCSITSemiBlindRx1Encoder n (m₁ n) (m₂ n))
    (dec : ∀ n, NoCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb (enc n).toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
        (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb (enc n).toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
        (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational achievability under NN-non-blind**. -/
@[expose]
def IsAchievableNoCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, NoCSITNonBlindEncoder n (m₁ n) (m₂ n))
    (dec : ∀ n, NoCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational achievability under DN-blind**. -/
@[expose]
def IsAchievableOneSidedDelayedCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, OneSidedDelayedCSITBlindEncoder n (m₁ n) (m₂ n))
    (dec : ∀ n, OneSidedDelayedCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb
        (enc n).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
        (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb
        (enc n).toDelayedCSITBlindEncoder.toDelayedCSITNonBlindEncoder
        (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational achievability under DN-semi-blind** (`\label{THM:Capacity_Out_BIC_Delayed}`
Case B). -/
@[expose]
def IsAchievableOneSidedDelayedCSITSemiBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, OneSidedDelayedCSITSemiBlindEncoder n (m₁ n) (m₂ n))
    (dec : ∀ n, OneSidedDelayedCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb
        (enc n).toOneSidedDelayedCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
        (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb
        (enc n).toOneSidedDelayedCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
        (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational achievability under DN-non-blind** (`\label{THM:Capacity_Out_BIC_Delayed}`
Case C). -/
@[expose]
def IsAchievableOneSidedDelayedCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, OneSidedDelayedCSITNonBlindEncoder n (m₁ n) (m₂ n))
    (dec : ∀ n, OneSidedDelayedCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational achievability under DD-blind** (`\label{THM:Capacity_Out_BIC_Delayed}` Case A). -/
@[expose]
def IsAchievableDelayedCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, DelayedCSITBlindEncoder n (m₁ n) (m₂ n))
    (dec : ∀ n, DelayedCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n)
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n)
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational achievability under DD-semi-blind knowing $E_2$**
(`\label{THM:Capacity_Out_BIC_Delayed}` Case B). -/
@[expose]
def IsAchievableDelayedCSITSemiBlindRx2 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, DelayedCSITSemiBlindRx2Encoder n (m₁ n) (m₂ n))
    (dec : ∀ n, DelayedCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n)
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb (enc n).toDelayedCSITNonBlindEncoder (dec n)
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational achievability under DD-non-blind**. -/
@[expose]
def IsAchievableDelayedCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) (R : ℝ × ℝ) : Prop :=
  ∃ (m₁ m₂ : ℕ → ℕ) (enc : ∀ n, DelayedCSITNonBlindEncoder n (m₁ n) (m₂ n))
    (dec : ∀ n, DelayedCSITBlockDecoder n (m₁ n) (m₂ n)),
    Filter.Tendsto (fun n : ℕ ↦ (m₁ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.1) ∧
    Filter.Tendsto (fun n : ℕ ↦ (m₂ n : ℝ) / (n : ℝ)) Filter.atTop (nhds R.2) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx1AvgErrorProb (enc n) (dec n)
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun n : ℕ ↦
      rx2AvgErrorProb (enc n) (dec n)
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) Filter.atTop (nhds 0)

/-- **Operational capacity region $\mathcal{C}_{\mathrm{NN}}^{\mathrm{blind}}$**. -/
def operationalCapacityNoCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure {R | IsAchievableNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityNoCSITBlind_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableNoCSITBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- **Operational capacity region $\mathcal{C}_{\mathrm{NN}}^{\mathrm{semi\text{-}blind}}$**
knowing $E_2$. -/
def operationalCapacityNoCSITSemiBlindRx2 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure
    {R | IsAchievableNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityNoCSITSemiBlindRx2_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- **Operational capacity region $\mathcal{C}_{\mathrm{NN}}^{\mathrm{semi\text{-}blind}}$**
knowing $E_1$. -/
def operationalCapacityNoCSITSemiBlindRx1 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure
    {R | IsAchievableNoCSITSemiBlindRx1 δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityNoCSITSemiBlindRx1_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITSemiBlindRx1 δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableNoCSITSemiBlindRx1 δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- **Operational capacity region $\mathcal{C}_{\mathrm{NN}}^{\mathrm{non\text{-}blind}}$**. -/
def operationalCapacityNoCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure {R | IsAchievableNoCSITNonBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityNoCSITNonBlind_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- **Operational capacity region $\mathcal{C}_{\mathrm{DN}}^{\mathrm{blind}}$**. -/
def operationalCapacityOneSidedDelayedCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure {R | IsAchievableOneSidedDelayedCSITBlind δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityOneSidedDelayedCSITBlind_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableOneSidedDelayedCSITBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- **Operational capacity region $\mathcal{C}_{\mathrm{DN}}^{\mathrm{semi\text{-}blind}}$**. -/
def operationalCapacityOneSidedDelayedCSITSemiBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure {R | IsAchievableOneSidedDelayedCSITSemiBlind δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityOneSidedDelayedCSITSemiBlind_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITSemiBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableOneSidedDelayedCSITSemiBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- **Operational capacity region $\mathcal{C}_{\mathrm{DN}}^{\mathrm{non\text{-}blind}}$**. -/
def operationalCapacityOneSidedDelayedCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure {R | IsAchievableOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityOneSidedDelayedCSITNonBlind_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- **Operational capacity region $\mathcal{C}_{\mathrm{DD}}^{\mathrm{blind}}$**. -/
def operationalCapacityDelayedCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure {R | IsAchievableDelayedCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityDelayedCSITBlind_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityDelayedCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableDelayedCSITBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- **Operational capacity region $\mathcal{C}_{\mathrm{DD}}^{\mathrm{semi\text{-}blind}}$**
knowing $E_2$. -/
def operationalCapacityDelayedCSITSemiBlindRx2 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure {R | IsAchievableDelayedCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityDelayedCSITSemiBlindRx2_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityDelayedCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableDelayedCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- **Operational capacity region $\mathcal{C}_{\mathrm{DD}}^{\mathrm{non\text{-}blind}}$**. -/
def operationalCapacityDelayedCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) : Set (ℝ × ℝ) :=
  closure {R | IsAchievableDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R}

lemma operationalCapacityDelayedCSITNonBlind_def (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      closure {R | IsAchievableDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 R} := by rfl

/-- Zero rate pair $(0, 0)$ is operationally achievable under NN-blind. -/
theorem isAchievableNoCSITBlind_zero (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    IsAchievableNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (0, 0) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ default, fun _ ↦ default, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · have hz : ∀ n : ℕ, rx1AvgErrorProb
        (default : NoCSITBlindEncoder n 0 0).toDelayedCSITNonBlindEncoder
        (default : NoCSITBlockDecoder n 0 0).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 = 0 :=
      fun n ↦ rx1AvgErrorProb_eq_zero_of_estimateW1 _ _ δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 fun _ _ _ ↦ by ext i; exact i.elim0
    simp [hz]
  · have hz : ∀ n : ℕ, rx2AvgErrorProb
        (default : NoCSITBlindEncoder n 0 0).toDelayedCSITNonBlindEncoder
        (default : NoCSITBlockDecoder n 0 0).toDelayedCSITBlockDecoder
        δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 = 0 :=
      fun n ↦ rx2AvgErrorProb_eq_zero_of_estimateW2 _ _ δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 fun _ _ _ ↦ by ext i; exact i.elim0
    simp [hz]

theorem zero_mem_operationalCapacityNoCSITBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    ((0 : ℝ), (0 : ℝ)) ∈
      operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  subset_closure
    (isAchievableNoCSITBlind_zero δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)

/-- Every rate pair in `operationalCapacityDelayedCSITNonBlind` has nonnegative coordinates. -/
theorem nonneg_of_mem_operationalCapacityDelayedCSITNonBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1} {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) :
    0 ≤ R.1 ∧ 0 ≤ R.2 := by
  have hcl : IsClosed {P : ℝ × ℝ | 0 ≤ P.1 ∧ 0 ≤ P.2} :=
    (isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd)
  refine closure_minimal ?_ hcl hR
  rintro P ⟨m₁, m₂, _, _, hR₁, hR₂, _, _⟩
  exact ⟨ge_of_tendsto' hR₁ fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    ge_of_tendsto' hR₂ fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩

/-! ### 3. Hierarchy inclusions and receiver-swap symmetries -/

theorem operationalCapacityNoCSITBlind_subset_semiBlindRx2 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  refine closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toNoCSITSemiBlindRx2Encoder, dec, hR₁, hR₂, ?_, ?_⟩
  · convert herr₁ using 2 with n
    exact rx1AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp
  · convert herr₂ using 2 with n
    exact rx2AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp

theorem operationalCapacityNoCSITBlind_subset_semiBlindRx1 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityNoCSITSemiBlindRx1 δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  refine closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toNoCSITSemiBlindRx1Encoder, dec, hR₁, hR₂, ?_, ?_⟩
  · convert herr₁ using 2 with n
    exact rx1AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp
  · convert herr₂ using 2 with n
    exact rx2AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp

theorem operationalCapacityNoCSITSemiBlindRx2_subset_nonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toNoCSITNonBlindEncoder, dec, hR₁, hR₂, herr₁, herr₂⟩

theorem operationalCapacityNoCSITSemiBlindRx1_subset_nonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITSemiBlindRx1 δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toNoCSITNonBlindEncoder, dec, hR₁, hR₂, herr₁, herr₂⟩

theorem operationalCapacityNoCSITNonBlind_subset_oneSidedNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  refine closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toOneSidedDelayedCSITNonBlindEncoder,
      fun n ↦ (dec n).toOneSidedDelayedCSITBlockDecoder, hR₁, hR₂, ?_, ?_⟩
  · convert herr₁ using 2 with n
    exact rx1AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp
  · convert herr₂ using 2 with n
    exact rx2AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp

theorem operationalCapacityNoCSITBlind_subset_oneSidedBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityOneSidedDelayedCSITBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  refine closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toOneSidedDelayedCSITBlindEncoder,
      fun n ↦ (dec n).toOneSidedDelayedCSITBlockDecoder, hR₁, hR₂, ?_, ?_⟩
  · convert herr₁ using 2 with n
    exact rx1AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp
  · convert herr₂ using 2 with n
    exact rx2AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp

theorem operationalCapacityOneSidedBlind_subset_oneSidedSemiBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityOneSidedDelayedCSITSemiBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  refine closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toOneSidedDelayedCSITSemiBlindEncoder, dec, hR₁, hR₂, ?_, ?_⟩
  · convert herr₁ using 2 with n
    exact rx1AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp
  · convert herr₂ using 2 with n
    exact rx2AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp

theorem operationalCapacityOneSidedSemiBlind_subset_delayedSemiBlindRx2 (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITSemiBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityDelayedCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  refine closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toDelayedCSITSemiBlindRx2Encoder,
      fun n ↦ (dec n).toDelayedCSITBlockDecoder, hR₁, hR₂, ?_, ?_⟩
  · convert herr₁ using 2 with n
    exact rx1AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp
  · convert herr₂ using 2 with n
    exact rx2AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp

theorem operationalCapacityOneSidedSemiBlind_subset_oneSidedNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITSemiBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toOneSidedDelayedCSITNonBlindEncoder, dec, hR₁, hR₂, herr₁, herr₂⟩

theorem operationalCapacityOneSidedNonBlind_subset_delayedCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityOneSidedDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toDelayedCSITNonBlindEncoder,
      fun n ↦ (dec n).toDelayedCSITBlockDecoder, hR₁, hR₂, herr₁, herr₂⟩

theorem operationalCapacityNoCSITNonBlind_subset_delayedCSITNonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  (operationalCapacityNoCSITNonBlind_subset_oneSidedNonBlind δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).trans
    (operationalCapacityOneSidedNonBlind_subset_delayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)

theorem operationalCapacityDelayedCSITBlind_subset_nonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityDelayedCSITBlind δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toDelayedCSITNonBlindEncoder, dec, hR₁, hR₂, herr₁, herr₂⟩

theorem operationalCapacityDelayedCSITSemiBlindRx2_subset_nonBlind (δ₁ δ₂ ε₁ ε₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    operationalCapacityDelayedCSITSemiBlindRx2 δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ⊆
      operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 :=
  closure_mono fun _ ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩ ↦
    ⟨m₁, m₂, fun n ↦ (enc n).toDelayedCSITNonBlindEncoder, dec, hR₁, hR₂, herr₁, herr₂⟩

/-- Receiver-swap symmetry for `operationalCapacityDelayedCSITNonBlind`. -/
theorem swap_mem_operationalCapacityDelayedCSITNonBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1} {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityDelayedCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) :
    R.swap ∈ operationalCapacityDelayedCSITNonBlind δ₂ δ₁ ε₂ ε₁
      hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1 := by
  refine closure_minimal ?_ (isClosed_closure.preimage continuous_swap) hR
  rintro P ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩
  refine subset_closure ⟨m₂, m₁, fun n ↦ (enc n).swap, fun n ↦ (dec n).swap, hR₂, hR₁, ?_, ?_⟩
  · simp_rw [rx1AvgErrorProb_swap]; exact herr₂
  · simp_rw [rx2AvgErrorProb_swap]; exact herr₁

/-- Receiver-swap symmetry for `operationalCapacityNoCSITNonBlind`. -/
theorem swap_mem_operationalCapacityNoCSITNonBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1} {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityNoCSITNonBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) :
    R.swap ∈ operationalCapacityNoCSITNonBlind δ₂ δ₁ ε₂ ε₁
      hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1 := by
  refine closure_minimal ?_ (isClosed_closure.preimage continuous_swap) hR
  rintro P ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩
  refine subset_closure ⟨m₂, m₁, fun n ↦ (enc n).swap, fun n ↦ (dec n).swap, hR₂, hR₁, ?_, ?_⟩
  · convert herr₂ using 2 with n
    rw [← rx1AvgErrorProb_swap (enc n).toDelayedCSITNonBlindEncoder
      (dec n).toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1]
    exact rx1AvgErrorProb_congr δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1
      fun w₂ w₁ g ↦ by simp
  · convert herr₁ using 2 with n
    rw [← rx2AvgErrorProb_swap (enc n).toDelayedCSITNonBlindEncoder
      (dec n).toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1]
    exact rx2AvgErrorProb_congr δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1
      fun w₂ w₁ g ↦ by simp

/-- Receiver-swap symmetry mapping `operationalCapacityNoCSITSemiBlindRx2` to
`operationalCapacityNoCSITSemiBlindRx1`. -/
theorem swap_mem_operationalCapacityNoCSITSemiBlindRx1 {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1} {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityNoCSITSemiBlindRx2 δ₂ δ₁ ε₂ ε₁
      hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1) :
    R.swap ∈ operationalCapacityNoCSITSemiBlindRx1 δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 := by
  refine closure_minimal ?_ (isClosed_closure.preimage continuous_swap) hR
  rintro P ⟨m₂, m₁, enc, dec, hR₂, hR₁, herr₂, herr₁⟩
  refine subset_closure
    ⟨m₁, m₂, fun n ↦ (enc n).swapToRx1, fun n ↦ (dec n).swap, hR₁, hR₂, ?_, ?_⟩
  · convert herr₁ using 2 with n
    rw [← rx1AvgErrorProb_swap
      (enc n).toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
      (dec n).toDelayedCSITBlockDecoder δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1]
    exact rx1AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp
  · convert herr₂ using 2 with n
    rw [← rx2AvgErrorProb_swap
      (enc n).toNoCSITNonBlindEncoder.toDelayedCSITNonBlindEncoder
      (dec n).toDelayedCSITBlockDecoder δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1]
    exact rx2AvgErrorProb_congr δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      fun w₁ w₂ g ↦ by simp

/-- Receiver-swap symmetry for `operationalCapacityNoCSITBlind`. -/
theorem swap_mem_operationalCapacityNoCSITBlind {δ₁ δ₂ ε₁ ε₂ : ℝ}
    {hδ₁0 : 0 ≤ δ₁} {hδ₁1 : δ₁ ≤ 1} {hδ₂0 : 0 ≤ δ₂} {hδ₂1 : δ₂ ≤ 1}
    {hε₁0 : 0 ≤ ε₁} {hε₁1 : ε₁ ≤ 1} {hε₂0 : 0 ≤ ε₂} {hε₂1 : ε₂ ≤ 1} {R : ℝ × ℝ}
    (hR : R ∈ operationalCapacityNoCSITBlind δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1) :
    R.swap ∈ operationalCapacityNoCSITBlind δ₂ δ₁ ε₂ ε₁
      hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1 := by
  refine closure_minimal ?_ (isClosed_closure.preimage continuous_swap) hR
  rintro P ⟨m₁, m₂, enc, dec, hR₁, hR₂, herr₁, herr₂⟩
  refine subset_closure ⟨m₂, m₁, fun n ↦ (enc n).swap, fun n ↦ (dec n).swap, hR₂, hR₁, ?_, ?_⟩
  · convert herr₂ using 2 with n
    rw [← rx1AvgErrorProb_swap (enc n).toDelayedCSITNonBlindEncoder
      (dec n).toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1]
    exact rx1AvgErrorProb_congr δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1
      fun w₂ w₁ g ↦ by simp
  · convert herr₁ using 2 with n
    rw [← rx2AvgErrorProb_swap (enc n).toDelayedCSITNonBlindEncoder
      (dec n).toDelayedCSITBlockDecoder δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1]
    exact rx2AvgErrorProb_congr δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1
      fun w₂ w₁ g ↦ by simp

end OperationalCapacity

end Papers.arxiv_2105_00323

end
