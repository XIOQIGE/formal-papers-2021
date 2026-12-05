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

public import Papers.arxiv_2105_00323.ConverseEntropyBase

import Papers.arxiv_2105_00323.Concentration
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Message Conditional Entropies and Output-Entropy Scaling Inequalities

This module builds on `ConverseEntropyBase` to prove exact message and uncached-message
conditional entropy identities, per-receiver output capacity upper
bounds, Appendix A no-CSIT output-entropy scaling, and delayed-CSIT causal joint-output scaling
for `arXiv:2105.00323v1`.

## Main declarations

- **Message, side-information, and per-receiver output entropies**:
  `condEntropyRVReal_msg1_given_fn`, `condEntropyRVReal_msg1_given_msg2_state`,
  `condEntropyRVReal_msg1_given_cachedW2_state`, `condEntropyRVReal_msg2_given_cachedW1_state`,
  `condEntropyRVReal_rx1OutputRV_le`, `condEntropyRVReal_rx2OutputRV_le`,
  `condEntropyRVReal_uncachedW1_given_cachedW1_msg2_state`,
  `condEntropyRVReal_uncachedW2_given_msg1_cachedW2_state`.
- **No-CSIT and delayed-CSIT output-entropy scaling**:
  `noCSIT_output_condEntropyRVReal_mul_le`, `noCSIT_output_condEntropyRVReal_div_le`,
  `delayedCSIT_joint_output_condEntropyRVReal_mul_le`,
  `delayedCSIT_joint_output_condEntropyRVReal_le`.
-/

public section

namespace Papers.arxiv_2105_00323

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

/-! ### 1. Message & side-information conditional entropies and per-receiver capacity bounds -/

section MessageAndReceiverEntropy

private lemma condEntropyRVReal_uniform_pProd {B Y : Type*}
    [Finite B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (m : ℕ) (pB : PMF B) (f : B → Y) :
    condEntropyRVReal (fun ab : (Fin m → ZMod 2) × B ↦ ab.1)
        (fun ab : (Fin m → ZMod 2) × B ↦ f ab.2)
        (pProd (PMF.uniformFintype (Fin m → ZMod 2)) pB).toMeasure =
      (m : ℝ) * Real.log 2 := by
  have h1 : condEntropyRVReal (fun ab : (Fin m → ZMod 2) × B ↦ ab.1)
        (fun ab : (Fin m → ZMod 2) × B ↦ f ab.2)
        (pProd (PMF.uniformFintype (Fin m → ZMod 2)) pB).toMeasure =
      condEntropyRVReal Prod.fst Prod.snd
        (pProd (PMF.uniformFintype (Fin m → ZMod 2)) (pB.map f)).toMeasure := by
    refine condEntropyRVReal_eq_of_pmf_map_eq ?_
    rw [← pProd_map_snd _ pB f, PMF.map_comp]; rfl
  rw [h1]
  let P₁ : Measure ((Fin m → ZMod 2) × Y) :=
    (pProd (PMF.uniformFintype (Fin m → ZMod 2)) (pB.map f)).toMeasure
  refine (condEntropyRVReal_congr_right_mutual (P := P₁) Prod.fst (V₂ := fun ab ↦ ((), ab.2))
      (fun y : Y ↦ ((), y)) (fun _ ↦ rfl) Prod.snd (fun _ ↦ rfl)).trans ?_
  dsimp only [P₁]
  rw [show (Prod.fst : (Fin m → ZMod 2) × Y → _) = fun ab ↦ id ab.1 from rfl,
    condEntropyRVReal_indep_drop_right (PMF.uniformFintype (Fin m → ZMod 2))
      (pB.map f) id (fun _ ↦ ()),
    condEntropyRVReal_const_right () Measurable.of_discrete.aemeasurable,
    shannonEntropyRVReal_toMeasure_eq_pmf, PMF.map_id,
    (pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl,
    Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

/-- Message-1 conditional entropy $H(W_1 \mid f(W_2, G^n)) = m_1 \ln 2$ on `jointChannelPMF`. -/
theorem condEntropyRVReal_msg1_given_fn {n m₁ m₂ : ℕ} {Y : Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ → Y)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal msg1RV (fun ω ↦ f ω.2)
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      (m₁ : ℝ) * Real.log 2 := by
  let pB := pProd (PMF.uniformFintype (Fin m₂ → ZMod 2))
    (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
  have heq : jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 =
      pProd (PMF.uniformFintype (Fin m₁ → ZMod 2)) pB := by
    ext ⟨w₁, w₂, g⟩; simp [jointChannelPMF_apply, pB, pProd_apply, PMF.uniformFintype_apply]
  rw [msg1RV_def, heq]
  exact condEntropyRVReal_uniform_pProd m₁ pB f

/-- Message-1 conditional entropy $H(W_1 \mid W_2, G^n) = m_1 \ln 2$ on `jointChannelPMF`. -/
theorem condEntropyRVReal_msg1_given_msg2_state {n m₁ m₂ : ℕ}
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal msg1RV (fun ω ↦ (msg2RV ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      (m₁ : ℝ) * Real.log 2 := by
  simp only [msg2RV_apply, stateRV_apply, Prod.mk.eta]
  exact condEntropyRVReal_msg1_given_fn id δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

/-- Message-1 conditional entropy $H(W_1 \mid W_{2|1}, G^n) = m_1 \ln 2$ on `jointChannelPMF`. -/
theorem condEntropyRVReal_msg1_given_cachedW2_state {n m₁ m₂ : ℕ}
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal msg1RV (fun ω ↦ (cachedW2AtRx1RV ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      (m₁ : ℝ) * Real.log 2 := by
  simp only [cachedW2AtRx1RV_apply, stateRV_apply]
  exact condEntropyRVReal_msg1_given_fn (fun p ↦ (cachedMsg p.2.e₁ p.1, p.2))
    δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

/-- Message-2 conditional entropy $H(W_2 \mid W_{1|2}, G^n) = m_2 \ln 2$ on `jointChannelPMF`. -/
theorem condEntropyRVReal_msg2_given_cachedW1_state {n m₁ m₂ : ℕ}
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal msg2RV (fun ω ↦ (cachedW1AtRx2RV ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      (m₂ : ℝ) * Real.log 2 := by
  let pB := pProd (PMF.uniformFintype (Fin m₁ → ZMod 2))
    (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
  let e : JointChannelSample n m₁ m₂ ≃
      (Fin m₂ → ZMod 2) × ((Fin m₁ → ZMod 2) × GlobalStateCache n m₁ m₂) :=
    { toFun := fun ω ↦ (ω.2.1, (ω.1, ω.2.2)), invFun := fun z ↦ (z.2.1, z.1, z.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hU : (msg2RV : JointChannelSample n m₁ m₂ → Fin m₂ → ZMod 2) = fun ω ↦ (e ω).1 := by
    ext ω; simp only [e, Equiv.coe_fn_mk, msg2RV_apply]
  have hV : (fun ω : JointChannelSample n m₁ m₂ ↦ (cachedW1AtRx2RV ω, stateRV ω)) =
      fun ω ↦ (cachedMsg (e ω).2.2.e₂ (e ω).2.1, (e ω).2.2) := by
    ext ω <;> simp only [e, Equiv.coe_fn_mk, cachedW1AtRx2RV_apply, stateRV_apply]
  rw [hU, hV]
  refine (condEntropyRVReal_of_equiv e
    (p₁ := jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
    (p₂ := pProd (PMF.uniformFintype (Fin m₂ → ZMod 2)) pB)
    (fun ⟨_, ⟨_, _⟩⟩ ↦ by
      simp only [e, Equiv.coe_fn_symm_mk, jointChannelPMF_apply, pB, pProd_apply,
        PMF.uniformFintype_apply]; ac_rfl)
    (fun ab ↦ ab.1) (fun ab ↦ (cachedMsg ab.2.2.e₂ ab.2.1, ab.2.2))).trans ?_
  exact condEntropyRVReal_uniform_pProd m₂ pB fun p ↦ (cachedMsg p.2.e₂ p.1, p.2)

private lemma sum_jointChannelPMF_state_fn {n m₁ m₂ : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ}
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    (φ : GlobalStateCache n m₁ m₂ → ℝ) :
    ∑ ω : JointChannelSample n m₁ m₂,
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 ω).toReal * φ ω.2.2 =
      ∑ g : GlobalStateCache n m₁ m₂,
        (globalStateCachePMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 g).toReal * φ g := by
  have hc₁ : ((Fintype.card (Fin m₁ → ZMod 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc₂ : ((Fintype.card (Fin m₂ → ZMod 2) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, jointChannelPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  simp only [mul_assoc, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_left_comm ((Fintype.card (Fin m₂ → ZMod 2) : ℝ)⁻¹), inv_mul_cancel_left₀ hc₁,
    inv_mul_cancel_left₀ hc₂]

/-- Per-receiver output entropy capacity bound at receiver 1:
$$H(Y_1^n \mid Z, G^n) \le n (1 - \delta_1) \ln 2.$$ -/
theorem condEntropyRVReal_rx1OutputRV_le {n m₁ m₂ : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (Z : JointChannelSample n m₁ m₂ → α)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal (rx1OutputRV enc) (fun ω ↦ (Z ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      (n : ℝ) * (1 - δ₁) * Real.log 2 := by
  let p := jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  rw [rx1OutputRV_def]
  refine condEntropyRVReal_blockErasureOutput_le p (fun ω ↦ ω.2.2.s₁) (txWordRV enc)
    (fun ω ↦ (Z ω, stateRV ω)) (fun q ↦ q.2.s₁) (fun _ ↦ by simp) fun t ↦ ?_
  rw [sum_jointChannelPMF_state_fn hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    (fun g ↦ if g.s₁ t then 1 else 0),
    sum_globalStateCachePMF_eq (F := fun s₁ _ _ _ ↦ if s₁ t then 1 else 0)]
  have hs₁ (s₁ : Fin n → Bool) :
      ∑ s₂, (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1 s₂).toReal *
        ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
          ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
            (if s₁ t then (1 : ℝ) else 0) = if s₁ t then 1 else 0 := by
    simp_rw [← Finset.sum_mul, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1).sum_toReal_eq_one,
      (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one,
      (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1).sum_toReal_eq_one, one_mul]
  simp_rw [hs₁, sum_iidBernoulliPMF_coord hδ₁0 hδ₁1 t (fun b ↦ if b then 1 else 0)]; simp

/-- Per-receiver output entropy capacity bound at receiver 2:
$$H(Y_2^n \mid Z, G^n) \le n (1 - \delta_2) \ln 2.$$ -/
theorem condEntropyRVReal_rx2OutputRV_le {n m₁ m₂ : ℕ} {α : Type*}
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (Z : JointChannelSample n m₁ m₂ → α)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal (rx2OutputRV enc) (fun ω ↦ (Z ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      (n : ℝ) * (1 - δ₂) * Real.log 2 := by
  let p := jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  rw [rx2OutputRV_def]
  refine condEntropyRVReal_blockErasureOutput_le p (fun ω ↦ ω.2.2.s₂) (txWordRV enc)
    (fun ω ↦ (Z ω, stateRV ω)) (fun q ↦ q.2.s₂) (fun _ ↦ by simp) fun t ↦ ?_
  rw [sum_jointChannelPMF_state_fn hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    (fun g ↦ if g.s₂ t then 1 else 0),
    sum_globalStateCachePMF_eq (F := fun _ s₂ _ _ ↦ if s₂ t then 1 else 0)]
  have hs₂ (s₂ : Fin n → Bool) :
      ∑ e₁, (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1 e₁).toReal *
        ∑ e₂, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1 e₂).toReal *
          (if s₂ t then (1 : ℝ) else 0) = if s₂ t then 1 else 0 := by
    simp_rw [← Finset.sum_mul, (iidBernoulliPMF m₁ ε₂ hε₂0 hε₂1).sum_toReal_eq_one,
      (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one, one_mul]
  simp_rw [hs₂, sum_iidBernoulliPMF_coord hδ₂0 hδ₂1 t (fun b ↦ if b then 1 else 0)]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero]
  rw [← Finset.sum_mul, (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1).sum_toReal_eq_one, one_mul]

/-- Uncached message-1 conditional entropy identity:
$$H(\bar{W}_{1|2} \mid W_{1|2}, W_2, G^n) = \epsilon_2 m_1 \ln 2.$$ -/
theorem condEntropyRVReal_uncachedW1_given_cachedW1_msg2_state {n m₁ m₂ : ℕ}
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal uncachedW1AtRx2RV
      (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      ε₂ * ((m₁ : ℝ) * Real.log 2) := by
  let p := jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  let P := p.toMeasure
  let Z : JointChannelSample n m₁ m₂ → (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ :=
    fun ω ↦ (msg2RV ω, stateRV ω)
  have hsum_pair : condEntropyRVReal (fun ω ↦ (uncachedW1AtRx2RV ω, cachedW1AtRx2RV ω)) Z P =
      (m₁ : ℝ) * Real.log 2 := by
    let Φ : (Fin m₁ → ZMod 2) × ((Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂) →
        ((Fin m₁ → ZMod 2) × (Fin m₁ → ZMod 2)) ×
          ((Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂) :=
      fun q ↦ ((uncachedMsg q.2.2.e₂ q.1, cachedMsg q.2.2.e₂ q.1), q.2)
    have hΦ : Function.Injective Φ := fun ⟨w, z⟩ ⟨w', z'⟩ h ↦ by
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      rcases Prod.mk.inj h1 with ⟨hu, hc⟩
      subst h2
      exact Prod.ext (by rw [← cachedMsg_add_uncachedMsg z.2.e₂ w, hc, hu,
        cachedMsg_add_uncachedMsg]) rfl
    have hj : shannonEntropyRVReal (fun ω ↦ ((uncachedW1AtRx2RV ω, cachedW1AtRx2RV ω), Z ω)) P =
        shannonEntropyRVReal (fun ω ↦ (msg1RV ω, Z ω)) P := by
      rw [shannonEntropyRVReal_toMeasure_eq_pmf, shannonEntropyRVReal_toMeasure_eq_pmf,
        show (p.map fun ω ↦ ((uncachedW1AtRx2RV ω, cachedW1AtRx2RV ω), Z ω)) =
          (p.map fun ω ↦ (msg1RV ω, Z ω)).map Φ by rw [PMF.map_comp]; ext; simp [Φ, Z],
        pmfShannonEntropyReal_map_of_injective _ hΦ]
    have h1 := shannonEntropyRVReal_prod_eq_right
      (U := fun ω ↦ (uncachedW1AtRx2RV ω, cachedW1AtRx2RV ω)) (V := Z) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have h2 := shannonEntropyRVReal_prod_eq_right (U := msg1RV) (V := Z) (P := P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have hm := condEntropyRVReal_msg1_given_msg2_state (n := n) (m₁ := m₁) (m₂ := m₂)
      δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    linarith
  have he2 (ℓ : Fin m₁) (φ : Bool → ℝ) :
      ∑ ω : JointChannelSample n m₁ m₂, (p ω).toReal * φ (ω.2.2.e₂ ℓ) =
        (1 - ε₂) * φ true + ε₂ * φ false := by
    rw [sum_jointChannelPMF_state_fn hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1 (fun g ↦ φ (g.e₂ ℓ)),
      sum_globalStateCachePMF_eq (F := fun _ _ _ e₂ ↦ φ (e₂ ℓ))]
    simp_rw [sum_iidBernoulliPMF_coord hε₂0 hε₂1 ℓ φ, ← Finset.sum_mul,
      (iidBernoulliPMF m₂ ε₁ hε₁0 hε₁1).sum_toReal_eq_one,
      (iidBernoulliPMF n δ₂ hδ₂0 hδ₂1).sum_toReal_eq_one,
      (iidBernoulliPMF n δ₁ hδ₁0 hδ₁1).sum_toReal_eq_one, one_mul]
  have hcached_le : condEntropyRVReal cachedW1AtRx2RV Z P ≤
      (m₁ : ℝ) * (1 - ε₂) * Real.log 2 := by
    rw [show (cachedW1AtRx2RV : JointChannelSample n m₁ m₂ → _) =
      fun ω ↦ blockErasureOutput ω.2.2.e₂ (msg1RV ω) by ext ω ℓ; simp [cachedMsg_apply]]
    exact condEntropyRVReal_blockErasureOutput_le p (fun ω ↦ ω.2.2.e₂) msg1RV Z
      (fun z ↦ z.2.e₂) (fun _ ↦ by simp [Z])
      fun ℓ ↦ by simpa using he2 ℓ (fun b ↦ if b then 1 else 0)
  have huncached_le : condEntropyRVReal uncachedW1AtRx2RV Z P ≤
      (m₁ : ℝ) * ε₂ * Real.log 2 := by
    rw [show (uncachedW1AtRx2RV : JointChannelSample n m₁ m₂ → _) =
      fun ω ↦ blockErasureOutput (fun ℓ ↦ !(ω.2.2.e₂ ℓ)) (msg1RV ω) by
      ext ω ℓ; simp [uncachedMsg_apply]]
    exact condEntropyRVReal_blockErasureOutput_le p (fun ω ℓ ↦ !(ω.2.2.e₂ ℓ)) msg1RV Z
      (fun z ℓ ↦ !(z.2.e₂ ℓ)) (fun _ ↦ by simp [Z]) fun ℓ ↦ by
      simpa using he2 ℓ (fun b ↦ if !b then 1 else 0)
  have hchain := condEntropyRVReal_prod_left (U := uncachedW1AtRx2RV) (V := cachedW1AtRx2RV)
    (W := Z) (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hdrop := condEntropyRVReal_prod_right_le (U := uncachedW1AtRx2RV) (V := cachedW1AtRx2RV)
    (W := Z) (P := P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  change condEntropyRVReal uncachedW1AtRx2RV (fun ω ↦ (cachedW1AtRx2RV ω, Z ω)) P = _
  linarith

/-- Uncached message-2 conditional entropy identity:
$$H(\bar{W}_{2|1} \mid W_1, W_{2|1}, G^n) = \epsilon_1 m_2 \ln 2.$$ -/
theorem condEntropyRVReal_uncachedW2_given_msg1_cachedW2_state {n m₁ m₂ : ℕ}
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    condEntropyRVReal uncachedW2AtRx1RV
      (fun ω ↦ (msg1RV ω, cachedW2AtRx1RV ω, stateRV ω))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      ε₁ * ((m₂ : ℝ) * Real.log 2) := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  let eSample : JointChannelSample n m₁ m₂ ≃ JointChannelSample n m₂ m₁ :=
    { toFun := fun ω ↦ (ω.2.1, ω.1, ω.2.2.swap), invFun := fun ω ↦ (ω.2.1, ω.1, ω.2.2.swap)
      left_inv := fun ⟨_, _, _⟩ ↦ by simp, right_inv := fun ⟨_, _, _⟩ ↦ by simp }
  have hU : (uncachedW2AtRx1RV : JointChannelSample n m₁ m₂ → Fin m₂ → ZMod 2) =
      fun ω ↦ uncachedW1AtRx2RV (eSample ω) := by
    ext ω ℓ; simp [eSample]
  rw [hU]
  refine (condEntropyRVReal_congr_right_mutual (P := P)
      (fun ω ↦ uncachedW1AtRx2RV (eSample ω))
      (V₂ := fun ω ↦ (cachedW1AtRx2RV (eSample ω), msg2RV (eSample ω), stateRV (eSample ω)))
      (fun q : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ ↦
        (q.2.1, q.1, q.2.2.swap)) (fun _ ↦ by simp [eSample])
      (fun r ↦ (r.2.1, r.1, r.2.2.swap)) (fun _ ↦ by simp [eSample])).trans ?_
  rw [condEntropyRVReal_of_equiv eSample
      (p₁ := jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1)
      (p₂ := jointChannelPMF n m₂ m₁ δ₂ δ₁ ε₂ ε₁ hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1)
      (fun ⟨_, _, _⟩ ↦ by
        simp only [eSample, Equiv.coe_fn_symm_mk]
        rw [jointChannelPMF_apply, jointChannelPMF_apply]
        dsimp only
        rw [globalStateCachePMF_swap, GlobalStateCache.swap_swap]
        ac_rfl)
      uncachedW1AtRx2RV (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))]
  exact condEntropyRVReal_uncachedW1_given_cachedW1_msg2_state δ₂ δ₁ ε₂ ε₁
    hδ₂0 hδ₂1 hδ₁0 hδ₁1 hε₂0 hε₂1 hε₁0 hε₁1

end MessageAndReceiverEntropy

/-! ### 2. Appendix A no-CSIT scaling and delayed-CSIT causal joint-output scaling -/

section OutputEntropyScaling

private lemma singleRx_output_condEntropy_eq_sum {A Z : Type*}
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {n : ℕ} (pA : PMF A) (X_enc : A → Fin n → ZMod 2) (W_side : A → Z)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    condEntropyRVReal
        (fun z : A × (Fin n → Bool) ↦ blockErasureOutput z.2 (X_enc z.1))
        (fun z : A × (Fin n → Bool) ↦ (W_side z.1, z.2))
        (pProd pA (iidBernoulliPMF n δ hδ0 hδ1)).toMeasure =
      ∑ t : Fin n, (1 - δ) * condEntropyRVReal
        (fun ar : A × ({ℓ : Fin n // ℓ ≠ t} → Bool) ↦ X_enc ar.1 t)
        (fun ar : A × ({ℓ : Fin n // ℓ ≠ t} → Bool) ↦
          (fun j : {ℓ : Fin n // ℓ < t} ↦
            erasureSymbol (ar.2 ⟨j.1, j.2.ne⟩) (X_enc ar.1 j.1), W_side ar.1, ar.2))
        (pProd pA
          (PMF.pi fun _ : {ℓ : Fin n // ℓ ≠ t} ↦ bernoulliBoolPMF δ hδ0 hδ1)).toMeasure := by
  let P_in := (pProd pA (iidBernoulliPMF n δ hδ0 hδ1)).toMeasure
  rw [show (fun z : A × (Fin n → Bool) ↦ blockErasureOutput z.2 (X_enc z.1)) =
      fun z t ↦ erasureSymbol (z.2 t) (X_enc z.1 t) by ext z t; simp]
  refine (condEntropyRVReal_pi_fin_const P_in (fun z t ↦ erasureSymbol (z.2 t) (X_enc z.1 t))
      (fun z ↦ (W_side z.1, z.2))).trans ?_
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  let pR := PMF.pi fun _ : {ℓ : Fin n // ℓ ≠ t} ↦ bernoulliBoolPMF δ hδ0 hδ1
  let pB := bernoulliBoolPMF δ hδ0 hδ1
  let e_t : A × (Fin n → Bool) ≃ (A × ({ℓ : Fin n // ℓ ≠ t} → Bool)) × Bool :=
    { toFun := fun z ↦ ((z.1, (splitCoordEquiv t z.2).1), (splitCoordEquiv t z.2).2)
      invFun := fun arb ↦ (arb.1.1, (splitCoordEquiv t).symm (arb.1.2, arb.2))
      left_inv := fun ⟨_, s⟩ ↦ Prod.ext rfl (Equiv.symm_apply_apply (splitCoordEquiv t) s)
      right_inv := fun ⟨⟨_, r⟩, b⟩ ↦ by simp only [Equiv.apply_symm_apply] }
  refine (condEntropyRVReal_congr_right_mutual (P := P_in)
      (fun z : A × (Fin n → Bool) ↦ erasureSymbol (z.2 t) (X_enc z.1 t))
      (V₂ := fun z ↦ ((fun j : {ℓ : Fin n // ℓ < t} ↦
          erasureSymbol (z.2 j.1) (X_enc z.1 j.1), W_side z.1, (splitCoordEquiv t z.2).1),
        (splitCoordEquiv t z.2).2))
      (fun q : ({ℓ : Fin n // ℓ < t} → ZMod 2) × Z × (Fin n → Bool) ↦
        ((q.1, q.2.1, (splitCoordEquiv t q.2.2).1), (splitCoordEquiv t q.2.2).2)) (fun _ ↦ rfl)
      (fun r ↦ (r.1.1, r.1.2.1, (splitCoordEquiv t).symm (r.1.2.2, r.2)))
      (fun z ↦ by simp only [Prod.mk.eta, Equiv.symm_apply_apply])).trans ?_
  have hU : (fun z : A × (Fin n → Bool) ↦ erasureSymbol (z.2 t) (X_enc z.1 t)) =
      fun z ↦ erasureSymbol (e_t z).2 (X_enc (e_t z).1.1 t) := by
    ext z; simp [e_t]
  have hV : (fun z : A × (Fin n → Bool) ↦ ((fun j : {ℓ : Fin n // ℓ < t} ↦
        erasureSymbol (z.2 j.1) (X_enc z.1 j.1), W_side z.1, (splitCoordEquiv t z.2).1),
        (splitCoordEquiv t z.2).2)) =
      fun z ↦ ((fun j : {ℓ : Fin n // ℓ < t} ↦
        erasureSymbol ((e_t z).1.2 ⟨j.1, j.2.ne⟩) (X_enc (e_t z).1.1 j.1),
        W_side (e_t z).1.1, (e_t z).1.2), (e_t z).2) := by
    ext z <;> simp [e_t]
  rw [hU, hV, condEntropyRVReal_of_equiv e_t (p₂ := pProd (pProd pA pR) pB)
      (fun ⟨⟨a, r⟩, b⟩ ↦ by
        simp only [e_t, Equiv.coe_fn_symm_mk, pProd_apply]
        rw [iidBernoulliPMF_splitCoord hδ0 hδ1 t (r, b), pProd_apply, mul_assoc])
      (fun ω ↦ erasureSymbol ω.2 (X_enc ω.1.1 t))
      (fun ω ↦ ((fun j : {ℓ : Fin n // ℓ < t} ↦
        erasureSymbol (ω.1.2 ⟨j.1, j.2.ne⟩) (X_enc ω.1.1 j.1),
        W_side ω.1.1, ω.1.2), ω.2)),
    condEntropyRVReal_indep_active (pProd pA pR) pB (fun ar ↦ X_enc ar.1 t)
      (fun ar ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
        erasureSymbol (ar.2 ⟨j.1, j.2.ne⟩) (X_enc ar.1 j.1), W_side ar.1, ar.2))
      id erasureSymbol (fun s hs x ↦ by subst hs; simp)
      (fun s hs x₁ x₂ hx ↦ by subst hs; simpa using hx)]
  dsimp only [pR]; simp [pB, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ1)]

/-- **Appendix A virtual-channel output-entropy scaling**: for any `enc : NoCSITNonBlindEncoder
n m₁ m₂` and
$0 \le \delta_1 \le \delta_2 \le 1$,
$$(1 - \delta_2)\, H(Y_1^n \mid W_{1|2}, W_2, G^n) \le
  (1 - \delta_1)\, H(Y_2^n \mid W_{1|2}, W_2, G^n).$$ -/
theorem noCSIT_output_condEntropyRVReal_mul_le {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    (1 - δ₂) * condEntropyRVReal (rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      (1 - δ₁) * condEntropyRVReal (rx2OutputRV enc.toDelayedCSITNonBlindEncoder)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  let P_j := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  let pMsg := msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1
  let X_enc : MsgCache m₁ m₂ → Fin n → ZMod 2 :=
    fun a ↦ enc.transmittedWord a.1 a.2.1 a.2.2.1 a.2.2.2
  let W_side : MsgCache m₁ m₂ → MsgCache m₁ m₂ :=
    fun a ↦ (cachedMsg a.2.2.2 a.1, a.2.1, a.2.2.1, a.2.2.2)
  have hrx1 : condEntropyRVReal (rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P_j =
      condEntropyRVReal (fun z : MsgCache m₁ m₂ × (Fin n → Bool) ↦
          blockErasureOutput z.2 (X_enc z.1)) (fun z ↦ (W_side z.1, z.2))
        (pProd pMsg (iidBernoulliPMF n δ₁ hδ₁0 (h12.trans hδ₂1))).toMeasure := by
    refine (condEntropyRVReal_congr_right_mutual (P := P_j)
        (rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
        (V₂ := fun ω ↦ ((W_side (ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₁), ω.2.2.s₂))
        (fun q : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ ↦
          (((q.1, q.2.1, q.2.2.e₁, q.2.2.e₂), q.2.2.s₁), q.2.2.s₂))
        (fun _ ↦ by simp [W_side])
        (fun r ↦ (r.1.1.1, r.1.1.2.1, ⟨r.1.2, r.2, r.1.1.2.2.1, r.1.1.2.2.2⟩))
        (fun ⟨_, _, ⟨_, _, _, _⟩⟩ ↦ by simp [W_side])).trans ?_
    have hU : rx1OutputRV enc.toDelayedCSITNonBlindEncoder =
        fun ω ↦ blockErasureOutput ω.2.2.s₁ (X_enc (ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂)) := by
      ext ω; simp [X_enc]
    rw [hU]
    exact condEntropyRVReal_joint_rx1_drop_s2 δ₁ δ₂ ε₁ ε₂
      hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      (fun z ↦ blockErasureOutput z.2 (X_enc z.1)) (fun z ↦ (W_side z.1, z.2))
  have hrx2 : condEntropyRVReal (rx2OutputRV enc.toDelayedCSITNonBlindEncoder)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) P_j =
      condEntropyRVReal (fun z : MsgCache m₁ m₂ × (Fin n → Bool) ↦
          blockErasureOutput z.2 (X_enc z.1)) (fun z ↦ (W_side z.1, z.2))
        (pProd pMsg (iidBernoulliPMF n δ₂ (hδ₁0.trans h12) hδ₂1)).toMeasure := by
    refine (condEntropyRVReal_congr_right_mutual (P := P_j)
        (rx2OutputRV enc.toDelayedCSITNonBlindEncoder)
        (V₂ := fun ω ↦ ((W_side (ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂), ω.2.2.s₂), ω.2.2.s₁))
        (fun q : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂ ↦
          (((q.1, q.2.1, q.2.2.e₁, q.2.2.e₂), q.2.2.s₂), q.2.2.s₁))
        (fun _ ↦ by simp [W_side])
        (fun r ↦ (r.1.1.1, r.1.1.2.1, ⟨r.2, r.1.2, r.1.1.2.2.1, r.1.1.2.2.2⟩))
        (fun ⟨_, _, ⟨_, _, _, _⟩⟩ ↦ by simp [W_side])).trans ?_
    have hU : rx2OutputRV enc.toDelayedCSITNonBlindEncoder =
        fun ω ↦ blockErasureOutput ω.2.2.s₂ (X_enc (ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂)) := by
      ext ω; simp [X_enc]
    rw [hU]
    exact condEntropyRVReal_joint_rx2_drop_s1 δ₁ δ₂ ε₁ ε₂
      hδ₁0 (h12.trans hδ₂1) (hδ₁0.trans h12) hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
      (fun z ↦ blockErasureOutput z.2 (X_enc z.1)) (fun z ↦ (W_side z.1, z.2))
  rw [hrx1, hrx2]
  rw [singleRx_output_condEntropy_eq_sum, singleRx_output_condEntropy_eq_sum]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [← mul_assoc, ← mul_assoc, mul_comm (1 - δ₂) (1 - δ₁)]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (sub_nonneg.mpr (h12.trans hδ₂1)) (sub_nonneg.mpr hδ₂1))
  let p₂ := PMF.pi fun _ : {ℓ : Fin n // ℓ ≠ t} ↦ bernoulliBoolPMF δ₂ (hδ₁0.trans h12) hδ₂1
  let pT := PMF.pi fun _ : {ℓ : Fin n // ℓ ≠ t} ↦ bernoulliBoolPMF (virtualTildeParam δ₁ δ₂)
    (virtualTildeParam_nonneg hδ₁0) (virtualTildeParam_le_one h12)
  let F_t (a : MsgCache m₁ m₂) (r : {ℓ : Fin n // ℓ ≠ t} → Bool) :=
    (fun j : {ℓ : Fin n // ℓ < t} ↦ erasureSymbol (r ⟨j.1, j.2.ne⟩) (X_enc a j.1), W_side a)
  let gOr (pq : ({ℓ : Fin n // ℓ ≠ t} → Bool) × ({ℓ : Fin n // ℓ ≠ t} → Bool)) ℓ := pq.1 ℓ || pq.2 ℓ
  have hlift {pR : PMF ({ℓ : Fin n // ℓ ≠ t} → Bool)}
      (g : (({ℓ : Fin n // ℓ ≠ t} → Bool) × ({ℓ : Fin n // ℓ ≠ t} → Bool)) →
        ({ℓ : Fin n // ℓ ≠ t} → Bool)) (hg : (pProd p₂ pT).map g = pR) :
      condEntropyRVReal (fun ar : MsgCache m₁ m₂ × ({ℓ : Fin n // ℓ ≠ t} → Bool) ↦ X_enc ar.1 t)
        (fun ar ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
          erasureSymbol (ar.2 ⟨j.1, j.2.ne⟩) (X_enc ar.1 j.1), W_side ar.1, ar.2))
        (pProd pMsg pR).toMeasure =
      condEntropyRVReal (fun ab : MsgCache m₁ m₂ × _ ↦ X_enc ab.1 t)
        (fun ab ↦ (F_t ab.1 (g ab.2), ab.2)) (pProd pMsg (pProd p₂ pT)).toMeasure := by
    refine (condEntropyRVReal_congr_right_mutual (P := (pProd pMsg pR).toMeasure)
        (fun ar : MsgCache m₁ m₂ × _ ↦ X_enc ar.1 t)
        (V₂ := fun ar ↦ ((fun j : {ℓ : Fin n // ℓ < t} ↦
          erasureSymbol (ar.2 ⟨j.1, j.2.ne⟩) (X_enc ar.1 j.1), W_side ar.1), ar.2))
        (fun q : ({ℓ : Fin n // ℓ < t} → ZMod 2) × MsgCache m₁ m₂ × _ ↦ ((q.1, q.2.1), q.2.2))
        (fun _ ↦ rfl) (fun r ↦ (r.1.1, r.1.2, r.2)) (fun _ ↦ rfl)).trans ?_
    rw [condEntropyRVReal_indep_factor_right pMsg (pProd p₂ pT) (fun a ↦ X_enc a t) g F_t]
    refine condEntropyRVReal_eq_of_pmf_map_eq ?_
    rw [← hg, ← pProd_map_snd pMsg (pProd p₂ pT) g, PMF.map_comp]; rfl
  rw [hlift gOr (pmf_pi_or_coupling hδ₁0 h12 hδ₂1), hlift Prod.fst (pProd_map_fst p₂ pT)]
  let h_emul (q : (({ℓ : Fin n // ℓ < t} → ZMod 2) × MsgCache m₁ m₂) ×
      (({ℓ : Fin n // ℓ ≠ t} → Bool) × ({ℓ : Fin n // ℓ ≠ t} → Bool))) :=
    ((fun j : {ℓ : Fin n // ℓ < t} ↦ erasureSymbol (q.2.1 ⟨j.1, j.2.ne⟩) (q.1.1 j), q.1.2), q.2)
  rw [show (fun ab : MsgCache m₁ m₂ × _ ↦ (F_t ab.1 ab.2.1, ab.2)) =
    h_emul ∘ fun ab ↦ (F_t ab.1 (gOr ab.2), ab.2) by ext ab <;> simp [h_emul, F_t, gOr]]
  exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete

/-- Divided form of Eq. (21) when $\delta_1 \le \delta_2 < 1$. -/
theorem noCSIT_output_condEntropyRVReal_div_le {n m₁ m₂ : ℕ}
    (enc : NoCSITNonBlindEncoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    ((1 - δ₂) / (1 - δ₁)) * condEntropyRVReal (rx1OutputRV enc.toDelayedCSITNonBlindEncoder)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 (le_of_lt (h12.trans_lt hδ₂1)) (hδ₁0.trans h12) (le_of_lt hδ₂1)
          hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      condEntropyRVReal (rx2OutputRV enc.toDelayedCSITNonBlindEncoder)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 (le_of_lt (h12.trans_lt hδ₂1)) (hδ₁0.trans h12) (le_of_lt hδ₂1)
          hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr (h12.trans_lt hδ₂1)), mul_comm _ (1 - δ₁)]
  exact noCSIT_output_condEntropyRVReal_mul_le enc hδ₁0 h12 (le_of_lt hδ₂1) hε₁0 hε₁1 hε₂0 hε₂1

private abbrev DelayedRest (n m₁ m₂ : ℕ) (t : Fin n) :=
  MsgCache m₁ m₂ × (({ℓ : Fin n // ℓ ≠ t} → Bool) × ({ℓ : Fin n // ℓ ≠ t} → Bool))

private def delayedXLe {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (t u : Fin n) (hu : u ≤ t) (r : DelayedRest n m₁ m₂ t) : ZMod 2 :=
  enc.encode u (cachedMsg r.1.2.2.2 r.1.1) (uncachedMsg r.1.2.2.2 r.1.1)
    (cachedMsg r.1.2.2.1 r.1.2.1) (uncachedMsg r.1.2.2.1 r.1.2.1) r.1.2.2.1 r.1.2.2.2
    (fun ℓ ↦ r.2.1 ⟨ℓ.1, (ℓ.2.trans_le hu).ne⟩) (fun ℓ ↦ r.2.2 ⟨ℓ.1, (ℓ.2.trans_le hu).ne⟩)

private def delayedHRest {n m₁ m₂ : ℕ} (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    (t : Fin n) (r : DelayedRest n m₁ m₂ t) :=
  (fun j : {ℓ : Fin n // ℓ < t} ↦
    (erasureSymbol (r.2.1 ⟨j.1, j.2.ne⟩) (delayedXLe enc t j.1 j.2.le r),
     erasureSymbol (r.2.2 ⟨j.1, j.2.ne⟩) (delayedXLe enc t j.1 j.2.le r)),
    (cachedMsg r.1.2.2.2 r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2), r.2)

private noncomputable def delayedStepPRest (n m₁ m₂ : ℕ) (t : Fin n)
    (δ₁ δ₂ ε₁ ε₂ : ℝ) (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    PMF (DelayedRest n m₁ m₂ t) :=
  pProd (msgCachePMF m₁ m₂ ε₁ ε₂ hε₁0 hε₁1 hε₂0 hε₂1)
    (pProd (PMF.pi fun _ : {ℓ : Fin n // ℓ ≠ t} ↦ bernoulliBoolPMF δ₁ hδ₁0 hδ₁1)
      (PMF.pi fun _ : {ℓ : Fin n // ℓ ≠ t} ↦ bernoulliBoolPMF δ₂ hδ₂0 hδ₂1))

private noncomputable def delayedStepPS (δ₁ δ₂ : ℝ)
    (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1) : PMF (Bool × Bool) :=
  pProd (bernoulliBoolPMF δ₁ hδ₁0 hδ₁1) (bernoulliBoolPMF δ₂ hδ₂0 hδ₂1)

private lemma delayedCSIT_step_active {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (t : Fin n)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1)
    {α : Type} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (active : Bool × Bool → Bool) (f : Bool × Bool → ZMod 2 → α)
    (hconst : ∀ s, active s = false → ∀ x, f s x = f s 0)
    (hinj : ∀ s, active s = true → Function.Injective (f s)) :
    condEntropyRVReal
      (fun ω ↦ f (ω.2.2.s₁ t, ω.2.2.s₂ t) (enc.transmittedWord ω.1 ω.2.1 ω.2.2 t))
      (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
        (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
        (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)))
      (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
        hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure =
      (∑ s : Bool × Bool,
        if active s then (delayedStepPS δ₁ δ₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 s).toReal else 0) *
        condEntropyRVReal (delayedXLe enc t t le_rfl) (delayedHRest enc t)
          (delayedStepPRest n m₁ m₂ t δ₁ δ₂ ε₁ ε₂
            hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  let p := jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  let pS := delayedStepPS δ₁ δ₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1
  let pRest := delayedStepPRest n m₁ m₂ t δ₁ δ₂ ε₁ ε₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
  let eSplit : JointChannelSample n m₁ m₂ ≃ DelayedRest n m₁ m₂ t × (Bool × Bool) :=
    { toFun := fun ω ↦ (((ω.1, ω.2.1, ω.2.2.e₁, ω.2.2.e₂),
        ((splitCoordEquiv t ω.2.2.s₁).1, (splitCoordEquiv t ω.2.2.s₂).1)),
        ((splitCoordEquiv t ω.2.2.s₁).2, (splitCoordEquiv t ω.2.2.s₂).2))
      invFun := fun rb ↦ (rb.1.1.1, rb.1.1.2.1,
        ⟨(splitCoordEquiv t).symm (rb.1.2.1, rb.2.1),
         (splitCoordEquiv t).symm (rb.1.2.2, rb.2.2), rb.1.1.2.2.1, rb.1.1.2.2.2⟩)
      left_inv := fun ⟨_, _, ⟨s₁, s₂, _, _⟩⟩ ↦
        Prod.ext rfl (Prod.ext rfl (GlobalStateCache.ext
          (Equiv.symm_apply_apply _ s₁) (Equiv.symm_apply_apply _ s₂) rfl rfl))
      right_inv := fun ⟨⟨⟨_, _, _, _⟩, ⟨r₁, r₂⟩⟩, ⟨b₁, b₂⟩⟩ ↦ by
        simp only [Equiv.apply_symm_apply] }
  have hU : (fun ω : JointChannelSample n m₁ m₂ ↦
        f (ω.2.2.s₁ t, ω.2.2.s₂ t) (enc.transmittedWord ω.1 ω.2.1 ω.2.2 t)) =
      fun ω ↦ f (eSplit ω).2 (delayedXLe enc t t le_rfl (eSplit ω).1) := by
    ext ω
    simp only [eSplit, Equiv.coe_fn_mk, delayedXLe, splitCoordEquiv_apply,
      DelayedCSITNonBlindEncoder.transmittedWord_apply, statePrefix_def]
  have hH_rx (ω : JointChannelSample n m₁ m₂) :
      (delayedHRest enc t (eSplit ω).1).1 =
        fun j : {ℓ : Fin n // ℓ < t} ↦ (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1) := by
    ext j <;> simp only [delayedHRest, eSplit, Equiv.coe_fn_mk, splitCoordEquiv_apply,
      delayedXLe, rx1OutputRV_apply, rx2OutputRV_apply, blockErasureOutput_apply,
      DelayedCSITNonBlindEncoder.transmittedWord_apply, statePrefix_def]
  have hsplit : condEntropyRVReal
        (fun ω ↦ f (ω.2.2.s₁ t, ω.2.2.s₂ t) (enc.transmittedWord ω.1 ω.2.1 ω.2.2 t))
        (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
          (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
          (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) p.toMeasure =
      condEntropyRVReal (fun z : DelayedRest n m₁ m₂ t × (Bool × Bool) ↦
          f z.2 (delayedXLe enc t t le_rfl z.1))
        (fun z ↦ (delayedHRest enc t z.1, z.2)) (pProd pRest pS).toMeasure := by
    rw [hU]
    refine (condEntropyRVReal_congr_right_mutual (P := p.toMeasure) _
        (V₂ := fun ω ↦ (delayedHRest enc t (eSplit ω).1, (eSplit ω).2))
        (fun q : ({ℓ : Fin n // ℓ < t} → ZMod 2 × ZMod 2) ×
          ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂) ↦
          ((q.1, (q.2.1, q.2.2.1, q.2.2.2.e₁, q.2.2.2.e₂),
            ((splitCoordEquiv t q.2.2.2.s₁).1, (splitCoordEquiv t q.2.2.2.s₂).1)),
            ((splitCoordEquiv t q.2.2.2.s₁).2, (splitCoordEquiv t q.2.2.2.s₂).2)))
        (fun ω ↦ by
          simp only [delayedHRest, eSplit, Equiv.coe_fn_mk, cachedW1AtRx2RV_apply, msg2RV_apply,
            stateRV_apply]
          exact Prod.ext (Prod.ext (by simpa [delayedHRest, eSplit] using hH_rx ω) rfl) rfl)
        (fun z ↦ (z.1.1, (z.1.2.1.1, z.1.2.1.2.1,
          ⟨(splitCoordEquiv t).symm (z.1.2.2.1, z.2.1),
           (splitCoordEquiv t).symm (z.1.2.2.2, z.2.2),
           z.1.2.1.2.2.1, z.1.2.1.2.2.2⟩)))
        (fun ω ↦ by
          have h1 := hH_rx ω
          simp only [delayedHRest, eSplit, Equiv.coe_fn_mk, cachedW1AtRx2RV_apply, msg2RV_apply,
            stateRV_apply] at h1 ⊢
          exact Prod.ext h1.symm (Prod.ext rfl (Prod.ext rfl
            (GlobalStateCache.ext (Equiv.symm_apply_apply _ _).symm
              (Equiv.symm_apply_apply _ _).symm rfl rfl))))).trans ?_
    refine condEntropyRVReal_of_equiv eSplit (p₂ := pProd pRest pS) ?_
      (fun z ↦ f z.2 (delayedXLe enc t t le_rfl z.1)) (fun z ↦ (delayedHRest enc t z.1, z.2))
    intro ⟨⟨⟨_, _, _, _⟩, ⟨r₁, r₂⟩⟩, ⟨b₁, b₂⟩⟩
    simp only [p, pRest, delayedStepPRest, pS, delayedStepPS, msgCachePMF_apply, eSplit,
      Equiv.coe_fn_symm_mk, jointChannelPMF_apply, globalStateCachePMF_apply, pProd_apply,
      PMF.uniformFintype_apply, iidBernoulliPMF_splitCoord hδ₁0 hδ₁1 t (r₁, b₁),
      iidBernoulliPMF_splitCoord hδ₂0 hδ₂1 t (r₂, b₂)]
    ac_rfl
  rw [hsplit]
  exact condEntropyRVReal_indep_active pRest pS (delayedXLe enc t t le_rfl)
    (delayedHRest enc t) active f hconst hinj

private lemma delayedCSIT_step_le {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂) (t : Fin n)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
      hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
    (1 - δ₂) * condEntropyRVReal (fun ω ↦ (rx1OutputRV enc ω t, rx2OutputRV enc ω t))
        (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
          (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
          (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P ≤
      (1 - δ₁ * δ₂) * condEntropyRVReal (fun ω ↦ rx2OutputRV enc ω t)
        (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦ rx2OutputRV enc ω j.1,
          (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P := by
  intro P
  have h12 := delayedCSIT_step_active enc t hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    (fun b ↦ b.1 || b.2) (fun b x ↦ (erasureSymbol b.1 x, erasureSymbol b.2 x))
    (fun ⟨b₁, b₂⟩ hb x ↦ by
      cases b₁ <;> cases b₂
      · simp only [erasureSymbol_false]
      · simp only [Bool.or_true, Bool.true_eq_false] at hb
      · simp only [Bool.true_or, Bool.true_eq_false] at hb
      · simp only [Bool.true_or, Bool.true_eq_false] at hb)
    (fun ⟨b₁, b₂⟩ hb x₁ x₂ hx ↦ by
      cases b₁ <;> cases b₂
      · simp only [Bool.or_false, Bool.false_eq_true] at hb
      · simpa only [erasureSymbol_true] using (Prod.mk.inj hx).2
      · simpa only [erasureSymbol_true] using (Prod.mk.inj hx).1
      · simpa only [erasureSymbol_true] using (Prod.mk.inj hx).1)
  have h2 := delayedCSIT_step_active enc t hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1
    Prod.snd (fun b x ↦ erasureSymbol b.2 x)
    (fun ⟨_, b₂⟩ hb x ↦ by subst hb; simp)
    (fun ⟨_, b₂⟩ hb x₁ x₂ hx ↦ by subst hb; simpa using hx)
  have hp12 : (∑ s : Bool × Bool,
      if (s.1 || s.2) then (delayedStepPS δ₁ δ₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 s).toReal else 0) =
      1 - δ₁ * δ₂ := by
    simp [delayedStepPS, Fintype.sum_prod_type, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁1),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₂1), ENNReal.toReal_ofReal hδ₁0,
      ENNReal.toReal_ofReal hδ₂0]; ring
  have hp2 : (∑ s : Bool × Bool,
      if s.2 then (delayedStepPS δ₁ δ₂ hδ₁0 hδ₁1 hδ₂0 hδ₂1 s).toReal else 0) = 1 - δ₂ := by
    simp [delayedStepPS, Fintype.sum_prod_type, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁1),
      ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₂1), ENNReal.toReal_ofReal hδ₁0]; ring
  have hproj : condEntropyRVReal (fun ω ↦ rx2OutputRV enc ω t)
      (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
        (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
        (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P ≤
      condEntropyRVReal (fun ω ↦ rx2OutputRV enc ω t)
        (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦ rx2OutputRV enc ω j.1,
          (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P := by
    let hDrop : (({ℓ : Fin n // ℓ < t} → ZMod 2 × ZMod 2) ×
          ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂)) →
        ({ℓ : Fin n // ℓ < t} → ZMod 2) ×
          ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2) × GlobalStateCache n m₁ m₂) :=
      fun q ↦ (fun j ↦ (q.1 j).2, q.2)
    have hcomp : (fun ω : JointChannelSample n m₁ m₂ ↦
          (fun j : {ℓ : Fin n // ℓ < t} ↦ rx2OutputRV enc ω j.1,
            (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) =
        hDrop ∘ fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
          (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
          (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)) := rfl
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete
  have heq12 : condEntropyRVReal (fun ω ↦ (rx1OutputRV enc ω t, rx2OutputRV enc ω t))
      (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
        (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
        (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P =
      (1 - δ₁ * δ₂) * condEntropyRVReal (delayedXLe enc t t le_rfl) (delayedHRest enc t)
        (delayedStepPRest n m₁ m₂ t δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
    let U₂ := fun ω : JointChannelSample n m₁ m₂ ↦
      (fun b x ↦ (erasureSymbol b.1 x, erasureSymbol b.2 x))
        (ω.2.2.s₁ t, ω.2.2.s₂ t) (enc.transmittedWord ω.1 ω.2.1 ω.2.2 t)
    have hU : ∀ ω, (rx1OutputRV enc ω t, rx2OutputRV enc ω t) = U₂ ω := fun ω ↦ by
      simp [U₂]
    rw [condEntropyRVReal_congr (U₂ := U₂)
      (V₂ := fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
        (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
        (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P hU (fun _ ↦ rfl)]
    exact h12.trans (by rw [hp12])
  have heq2 : condEntropyRVReal (fun ω ↦ rx2OutputRV enc ω t)
      (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
        (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
        (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P =
      (1 - δ₂) * condEntropyRVReal (delayedXLe enc t t le_rfl) (delayedHRest enc t)
        (delayedStepPRest n m₁ m₂ t δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
    let U₂ := fun ω : JointChannelSample n m₁ m₂ ↦
      (fun (b : Bool × Bool) x ↦ erasureSymbol b.2 x)
        (ω.2.2.s₁ t, ω.2.2.s₂ t) (enc.transmittedWord ω.1 ω.2.1 ω.2.2 t)
    have hU : ∀ ω, rx2OutputRV enc ω t = U₂ ω := fun ω ↦ by simp [U₂]
    rw [condEntropyRVReal_congr (U₂ := U₂)
      (V₂ := fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
        (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
        (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P hU (fun _ ↦ rfl)]
    exact h2.trans (by rw [hp2])
  have hprod_nn : 0 ≤ 1 - δ₁ * δ₂ := by nlinarith
  calc
    (1 - δ₂) * condEntropyRVReal (fun ω ↦ (rx1OutputRV enc ω t, rx2OutputRV enc ω t))
        (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
          (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
          (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P =
        (1 - δ₁ * δ₂) * condEntropyRVReal (fun ω ↦ rx2OutputRV enc ω t)
          (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦
            (rx1OutputRV enc ω j.1, rx2OutputRV enc ω j.1),
            (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P := by
      rw [heq12, heq2]; ring
    _ ≤ (1 - δ₁ * δ₂) * condEntropyRVReal (fun ω ↦ rx2OutputRV enc ω t)
        (fun ω ↦ (fun j : {ℓ : Fin n // ℓ < t} ↦ rx2OutputRV enc ω j.1,
          (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))) P :=
      mul_le_mul_of_nonneg_left hproj hprod_nn

/-- **Delayed-CSIT causal joint-output scaling**: for any
causal encoder `enc : DelayedCSITNonBlindEncoder n m₁ m₂` and $0 \le \delta_1, \delta_2 \le 1$,
$$(1 - \delta_2)\, H(Y_1^n, Y_2^n \mid W_{1|2}, W_2, G^n) \le
  (1 - \delta_1 \delta_2)\, H(Y_2^n \mid W_{1|2}, W_2, G^n).$$ -/
theorem delayedCSIT_joint_output_condEntropyRVReal_mul_le {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ ≤ 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ ≤ 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    (1 - δ₂) * condEntropyRVReal
        (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      (1 - δ₁ * δ₂) * condEntropyRVReal (rx2OutputRV enc)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  let P := (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
    hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1).toMeasure
  let W₀ (ω : JointChannelSample n m₁ m₂) := (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω)
  let ePair : ((Fin n → ZMod 2) × (Fin n → ZMod 2)) ≃ᵐ (Fin n → ZMod 2 × ZMod 2) :=
    ⟨{ toFun := fun pq t ↦ (pq.1 t, pq.2 t)
       invFun := fun f ↦ (fun t ↦ (f t).1, fun t ↦ (f t).2)
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl },
      Measurable.of_discrete, Measurable.of_discrete⟩
  rw [← condEntropyRVReal_comp_equiv_left ePair Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable,
    show (ePair ∘ fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω)) =
      fun ω t ↦ (rx1OutputRV enc ω t, rx2OutputRV enc ω t) from rfl,
    condEntropyRVReal_pi_fin_const P
      (fun ω t ↦ (rx1OutputRV enc ω t, rx2OutputRV enc ω t)) W₀,
    condEntropyRVReal_pi_fin_const P (rx2OutputRV enc) W₀,
    Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ ↦
    delayedCSIT_step_le enc t hδ₁0 hδ₁1 hδ₂0 hδ₂1 hε₁0 hε₁1 hε₂0 hε₂1

/-- Divided form of the delayed-CSIT causal joint-output scaling inequality when $0 \le \delta_1
< 1$ and $0 \le \delta_2 < 1$. -/
theorem delayedCSIT_joint_output_condEntropyRVReal_le {n m₁ m₂ : ℕ}
    (enc : DelayedCSITNonBlindEncoder n m₁ m₂)
    {δ₁ δ₂ ε₁ ε₂ : ℝ} (hδ₁0 : 0 ≤ δ₁) (hδ₁1 : δ₁ < 1) (hδ₂0 : 0 ≤ δ₂) (hδ₂1 : δ₂ < 1)
    (hε₁0 : 0 ≤ ε₁) (hε₁1 : ε₁ ≤ 1) (hε₂0 : 0 ≤ ε₂) (hε₂1 : ε₂ ≤ 1) :
    ((1 - δ₂) / (1 - δ₁ * δ₂)) * condEntropyRVReal
        (fun ω ↦ (rx1OutputRV enc ω, rx2OutputRV enc ω))
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure ≤
      condEntropyRVReal (rx2OutputRV enc)
        (fun ω ↦ (cachedW1AtRx2RV ω, msg2RV ω, stateRV ω))
        (jointChannelPMF n m₁ m₂ δ₁ δ₂ ε₁ ε₂
          hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1).toMeasure := by
  have hd : 0 < 1 - δ₁ * δ₂ := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hd, mul_comm _ (1 - δ₁ * δ₂)]
  exact delayedCSIT_joint_output_condEntropyRVReal_mul_le enc
    hδ₁0 hδ₁1.le hδ₂0 hδ₂1.le hε₁0 hε₁1 hε₂0 hε₂1

end OutputEntropyScaling

end Papers.arxiv_2105_00323

end
