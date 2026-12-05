module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Kang Huang, Daniel E.
   Quevedo, Branka Vucetic, Yonghui Li, Wanchun Liu, "Deep Reinforcement Learning for Wireless
   Scheduling in Distributed Networked Control", arXiv:2109.12562 (v5),
   https://arxiv.org/abs/2109.12562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_12562.ClosedLoop
public import Papers.arxiv_2109_12562.StabilityDefs
public import Papers.arxiv_2109_12562.StabilitySufficiency
public import Papers.arxiv_2109_12562.StabilitySufficiencyAux
public import Papers.arxiv_2109_12562.StabilitySufficiencyTerms

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.Integration

/-!
# Stabilizability Sufficiency Main Proof (Theorem 1(a))

Completes the geometric cycle tail bound, the mean-square stability proof for
`persistentPolicy`, and Theorem 1(a) (`stabilizability_sufficient` and
`stabilizability_sufficient_exists`) of `arXiv:2109.12562v5` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2109.12562».isMeanSquareStable_persistentPolicy`
- `Papers.«arxiv-2109.12562».stabilizability_sufficient`
- `Papers.«arxiv-2109.12562».stabilizability_sufficient_exists`

## Source correspondence

- `Manuscript.tex` (`arXiv:2109.12562v5`):
  - Section III (Theorem 1(a), Eq. (13), lines 392–415): `stabilizability_sufficient`,
    `stabilizability_sufficient_exists`, `isMeanSquareStable_persistentPolicy` (self-contained proof
    for arbitrary $v_i \ge 1$; detailed proof deferred to [28] in `Manuscript.tex:414`).
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Topology

namespace Papers.arxiv_2109_12562

/-! ### Phase sum bounds (`none`, `reset`, `first_wait`, `two_wait`) -/

private lemma pers_none_bound {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) (m : Fin net.M) (i : Fin net.N) (him : i ∈ F m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) (r₁ : ℝ) (hr₁_gt1 : 1 < r₁) (r₀2 r₀ : ℝ)
    (hr₀2_gt1 : 1 < r₀2) (hr₀_sq : r₀ ^ 2 = r₀2)
    (Wmax : ℝ) (hWmax_ge1 : 1 ≤ Wmax)
    (W : PersistentFreqState (plantList net F m).length (maxWait net) → ℝ)
    (hW_le_max : ∀ st, W st ≤ Wmax)
    (hnoHit_le : ∀ (a d : ℕ) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net)),
      P.real {ω | noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω)
        (fun t j ↦ R.chC m j t ω) = true} ≤ W st₀ * (r₁⁻¹) ^ d)
    (Col : ℝ) (hCol_pos : Col > 0)
    (hCol_le : ∀ k : ℕ,
      ∫ ω, openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ⬝ᵥ
        openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ∂P ≤
        Col * (r₀ ^ 2) ^ (k + 1))
    (q : ℝ) (hq_def : q = r₀2 / r₁) (hq_nn : 0 ≤ q) (hq_lt1 : q < 1)
    (E_none : Set Ω)
    (hE_eq : E_none = {ω | lastTrueOpt (fun r ↦ persGamma net F m i him
      (fun a j ↦ R.chS m j a ω) (fun a j ↦ R.chC m j a ω) r) k = none})
    (hE_fac : ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
      MeasurableSet A ∧ E_none = (fun ω (idx : chanTimeRangeIndices net 0 k) ↦
        localShockFun R idx.1 ω) ⁻¹' A)
    (hE_null : NullMeasurableSet E_none P) :
    let π := (persistentPolicy net F hF).toCausalPolicy
    ∫ ω in E_none, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
      Wmax * Col * r₀2 := by
  have := R.hProb
  intro π
  let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr him)
  let X_ol ω := openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k
  have h_eq : ∀ ω ∈ E_none, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω =
      X_ol ω ⬝ᵥ X_ol ω := fun ω hω ↦ by
    rw [hE_eq] at hω
    have hno := (lastTrueOpt_none_iff _ k).mp hω
    rw [clPlant_eq_openLoopPlant_of_no_gamma π R xhat0 buf0 i ω fun t ht ↦ by
      rw [clGamma_eq_persGamma net F hF R xhat0 buf0 him t ω, hno t ht]]
  have hset_eq : ∫ ω in E_none, clPlant π R xhat0 buf0 i k ω ⬝ᵥ
        clPlant π R xhat0 buf0 i k ω ∂P = ∫ ω in E_none, X_ol ω ⬝ᵥ X_ol ω ∂P :=
    setIntegral_congr_ae₀ hE_null (Eventually.of_forall h_eq)
  obtain ⟨f, hf, hf_eq⟩ := openLoop_fromPrefix R buf0 i k
  have hG_fac : ∃ g : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → ℝ,
      Measurable g ∧ ∀ ω, X_ol ω ⬝ᵥ X_ol ω = g (fun idx ↦ localShockFun R idx.1 ω) := by
    refine ⟨fun p ↦ f p ⬝ᵥ f p, ?_, fun ω ↦ by dsimp only [X_ol]; rw [hf_eq ω]⟩
    simp only [dotProduct]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp hf).mul ((measurable_pi_apply j).comp hf)
  have hE_sub : E_none ⊆ {ω | noHitFrom net F m i 0 k ⟨⟨0, hlen⟩, .uplink⟩
      (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) = true} := by
    intro ω hω; rw [hE_eq] at hω
    rw [Set.mem_ofPred_eq, noHitFrom_iff]; intro t ht
    have hno := (lastTrueOpt_none_iff _ k).mp hω t ht
    simpa [persGamma_apply, zero_add] using hno
  have hP_none : P.real E_none ≤ Wmax * (r₁⁻¹) ^ k :=
    (measureReal_mono hE_sub (measure_ne_top P _)).trans
      ((hnoHit_le 0 k ⟨⟨0, hlen⟩, .uplink⟩).trans
        (mul_le_mul_of_nonneg_right (hW_le_max _) (by positivity)))
  rw [hset_eq, setIntegral_eq_measureReal_mul_chan_data R k hE_fac hG_fac]
  have hint_nn : 0 ≤ ∫ ω, X_ol ω ⬝ᵥ X_ol ω ∂P :=
    integral_nonneg fun _ ↦ dotProduct_self_star_nonneg _
  have hmul : P.real E_none * ∫ ω, X_ol ω ⬝ᵥ X_ol ω ∂P ≤
      (Wmax * (r₁⁻¹) ^ k) * (Col * (r₀ ^ 2) ^ (k + 1)) :=
    mul_le_mul hP_none (hCol_le k) hint_nn (by positivity)
  have hpow_le : (r₁⁻¹) ^ k * (r₀ ^ 2) ^ (k + 1) ≤ r₀2 := by
    rw [hr₀_sq, pow_succ', mul_left_comm, ← mul_pow,
      show r₁⁻¹ * r₀2 = q by rw [hq_def, div_eq_mul_inv, mul_comm]]
    exact mul_le_of_le_one_right (zero_le_one.trans hr₀2_gt1.le) (pow_le_one₀ hq_nn hq_lt1.le)
  calc P.real E_none * ∫ ω, X_ol ω ⬝ᵥ X_ol ω ∂P
      ≤ (Wmax * (r₁⁻¹) ^ k) * (Col * (r₀ ^ 2) ^ (k + 1)) := hmul
    _ = Wmax * Col * ((r₁⁻¹) ^ k * (r₀ ^ 2) ^ (k + 1)) := by ring
    _ ≤ Wmax * Col * r₀2 := mul_le_mul_of_nonneg_left hpow_le
        (mul_nonneg (zero_le_one.trans hWmax_ge1) hCol_pos.le)

private lemma pers_reset_sum_bound {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) (m : Fin net.M) (i : Fin net.N) (him : i ∈ F m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) (r₁ : ℝ) (hr₁_gt1 : 1 < r₁) (r₀2 r₀ : ℝ) (hr₀_sq : r₀ ^ 2 = r₀2)
    (Wmax : ℝ) (hWmax_ge1 : 1 ≤ Wmax)
    (W : PersistentFreqState (plantList net F m).length (maxWait net) → ℝ)
    (hW_le_max : ∀ st, W st ≤ Wmax)
    (hW_target : W ⟨plantListIdx net F m i him, .downlink⟩ = 1)
    (hnoHit_le : ∀ (a d : ℕ) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net)),
      P.real {ω | noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω)
        (fun t j ↦ R.chC m j t ω) = true} ≤ W st₀ * (r₁⁻¹) ^ d)
    (ζe : ℝ) (hζe_pos : ζe > 0)
    (htr_e : ∀ k : ℕ, (lyapIter (net.plants i).A (net.plants i).Qw k
      (net.plants i).steadyErrCov).trace < ζe * (r₀ ^ 2) ^ (k + 1))
    (q : ℝ) (hq_def : q = r₀2 / r₁) (hq_nn : 0 ≤ q)
    (hsum1 : Summable (fun d : ℕ ↦ (d : ℝ) * q ^ d))
    (S_reset : Finset (Fin k × Fin k))
    (hS_eq : S_reset = Finset.univ.filter fun p : Fin k × Fin k ↦
      p.1.1 < p.2.1 ∧ p.2.1 + (net.plants i).v ≤ k)
    (hE_fac : ∀ p ∈ S_reset,
      ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
        MeasurableSet A ∧
        {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
            (fun a j ↦ R.chC m j a ω) r) k = some p.2.1 ∧
          lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
            (fun a j ↦ R.chC m j a ω) r) p.2.1 = some p.1.1} =
          (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A)
    (hE_null : ∀ p ∈ S_reset, NullMeasurableSet
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = some p.1.1} P) :
    let π := (persistentPolicy net F hF).toCausalPolicy
    let E_reset : Fin k × Fin k → Set Ω := fun p ↦
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = some p.1.1}
    ∑ p ∈ S_reset, ∫ ω in E_reset p,
        clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
      Wmax * r₁ ^ 2 * ζe * r₀2 * ∑' d : ℕ, (d : ℝ) * q ^ d := by
  have := R.hProb
  intro π E_reset
  let Pl := net.plants i
  have hterm : ∀ p ∈ S_reset,
      ∫ ω in E_reset p, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
        Wmax * r₁ ^ 2 * ζe * r₀2 * q ^ (k - p.1.1) := by
    intro p hp
    have hp' := hp; rw [hS_eq, Finset.mem_filter] at hp'
    obtain ⟨_, hst, htv⟩ := hp'
    let s := p.1.1; let t := p.2.1
    let X_fwd ω := shockFreeFwd Pl (clSensorErr π R xhat0 buf0 i s) (R.w i) s (k - s) ω
    have h_eq : ∀ ω ∈ E_reset p, clPlant π R xhat0 buf0 i k ω = X_fwd ω := by
      intro ω ⟨hgt, hls⟩
      obtain ⟨_, hγt, hnoγ⟩ := (lastTrueOpt_some_iff _ k t).mp hgt
      obtain ⟨_, hβs, hnoβ⟩ := (lastTrueOpt_some_iff _ t s).mp hls
      dsimp only [X_fwd, Pl]
      rw [clPlant_eq_plantState, shockFreeFwd_eq_sum, clSensorErr_eq_sensorError,
        Nat.add_sub_of_le (hst.le.trans p.2.isLt.le)]
      exact plantState_reset_of_downlink (net.plants i) (R.x0 i ω)
        (R.x0 i ω - R.es0 i ω) (xhat0 i) (buf0 i) (fun r ↦ R.w i r ω) (fun r ↦ R.v i r ω)
        (fun r ↦ clBeta π R xhat0 buf0 i r ω) (fun r ↦ clGamma π R xhat0 buf0 i r ω)
        (fun r ↦ clControl π R xhat0 buf0 i r ω)
        (fun r ↦ (clControl_eq_appliedControl π R xhat0 buf0 i r ω).trans
          (by simp_rw [clRemoteEst_eq_remoteEstimate]))
        hst (by rw [clBeta_eq_persBeta net F hF R xhat0 buf0 him s ω]; exact hβs)
        (fun r h1 h2 ↦ by rw [clBeta_eq_persBeta net F hF R xhat0 buf0 him r ω]; exact hnoβ r h1 h2)
        (by rw [clGamma_eq_persGamma net F hF R xhat0 buf0 him t ω]; exact hγt)
        htv (fun r h1 h2 ↦ by
          rw [clGamma_eq_persGamma net F hF R xhat0 buf0 him r ω]; exact hnoγ r h1 h2)
    have hset_eq : ∫ ω in E_reset p, clPlant π R xhat0 buf0 i k ω ⬝ᵥ
          clPlant π R xhat0 buf0 i k ω ∂P = ∫ ω in E_reset p, X_fwd ω ⬝ᵥ X_fwd ω ∂P :=
      setIntegral_congr_ae₀ (hE_null p hp) (Eventually.of_forall fun ω hω ↦ by rw [h_eq ω hω])
    obtain ⟨⟨fX, hfX, hfX_eq⟩, _, hX_int_bd⟩ := shockFreeFwd_clSensorErr_data π R xhat0 buf0 i
      (hst.le.trans p.2.isLt.le) le_rfl (r₀ := r₀) (ζe := ζe) htr_e
    have hX_fac : ∃ f : ((idx : dataShockIndices net k) → WncsShockType net idx.1) → ℝ,
        Measurable f ∧ ∀ ω, X_fwd ω ⬝ᵥ X_fwd ω = f (fun idx ↦ localShockFun R idx.1 ω) := by
      refine ⟨fun q ↦ fX q ⬝ᵥ fX q, ?_, fun ω ↦ by
        dsimp only [X_fwd, Pl]; have hfx := hfX_eq ω; dsimp only at hfx; rw [hfx]⟩
      simp only [dotProduct]
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp hfX).mul ((measurable_pi_apply j).comp hfX)
    have hP_le : P.real (E_reset p) ≤ Wmax * r₁ ^ 2 * (r₁⁻¹) ^ (k - s) :=
      twoStep_noHit_prob_le F m i him hr₁_gt1 R W hW_le_max hW_target hnoHit_le hst p.2.isLt
        (fun _ hω ↦ hω)
    rw [hset_eq, setIntegral_eq_measureReal_mul_chan_data R k (hE_fac p hp) hX_fac]
    have hint_nn : 0 ≤ ∫ ω, X_fwd ω ⬝ᵥ X_fwd ω ∂P :=
      integral_nonneg fun _ ↦ dotProduct_self_star_nonneg _
    have hq_eq : (r₁⁻¹) ^ (k - s) * (r₀ ^ 2) ^ (k - s + 1) = r₀2 * q ^ (k - s) := by
      rw [hr₀_sq, pow_succ', mul_left_comm, ← mul_pow,
        show r₁⁻¹ * r₀2 = q by rw [hq_def, div_eq_mul_inv, mul_comm]]
    have hr₀2_nn : 0 ≤ r₀2 := hr₀_sq ▸ sq_nonneg r₀
    calc P.real (E_reset p) * ∫ ω, X_fwd ω ⬝ᵥ X_fwd ω ∂P
        ≤ (Wmax * r₁ ^ 2 * (r₁⁻¹) ^ (k - s)) * (ζe * (r₀ ^ 2) ^ (k - s + 1)) :=
          mul_le_mul hP_le hX_int_bd hint_nn (by positivity)
      _ = Wmax * r₁ ^ 2 * ζe * ((r₁⁻¹) ^ (k - s) * (r₀ ^ 2) ^ (k - s + 1)) := by ring
      _ = Wmax * r₁ ^ 2 * ζe * r₀2 * q ^ (k - s) := by rw [hq_eq]; ring
  let c0 : ℝ := Wmax * r₁ ^ 2 * ζe * r₀2
  have hc0_nn : 0 ≤ c0 := mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hWmax_ge1)
    (sq_nonneg r₁)) hζe_pos.le) (hr₀_sq ▸ sq_nonneg r₀)
  calc ∑ p ∈ S_reset, ∫ ω in E_reset p, clPlant π R xhat0 buf0 i k ω ⬝ᵥ
        clPlant π R xhat0 buf0 i k ω ∂P
      ≤ ∑ p ∈ S_reset, c0 * q ^ (k - p.1.1) := Finset.sum_le_sum hterm
    _ ≤ ∑ s : Fin k, ∑ _t ∈ (Finset.univ.filter fun t : Fin k ↦ s.1 < t.1),
        c0 * q ^ (k - s.1) := by
          have hsub : S_reset ⊆ (Finset.univ : Finset (Fin k × Fin k)).filter
              fun p ↦ p.1.1 < p.2.1 := fun p hp ↦ by
            rw [hS_eq, Finset.mem_filter] at hp; rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hp.2.1⟩
          refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
            ?_
          rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
          refine Finset.sum_congr rfl fun s _ ↦ by rw [Finset.sum_filter]
    _ ≤ ∑ s : Fin k, ((k - s.1 : ℕ) : ℝ) * (c0 * q ^ (k - s.1)) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (show (Finset.univ.filter fun t : Fin k ↦ s.1 < t.1).card ≤ k - s.1 by
            have hcard : (Finset.univ.filter fun t : Fin k ↦ s.1 < t.1).card ≤
                (Finset.Ioo s.1 k).card := by
              refine Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ ?_)
                (fun a _ b _ h ↦ Fin.ext h)
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              exact Finset.mem_Ioo.mpr ⟨ht, t.isLt⟩
            exact hcard.trans (by simp))
    _ ≤ ∑ d ∈ Finset.range (k + 1), c0 * ((d : ℝ) * q ^ d) := by
          have hfin : ∑ s : Fin k, ((k - s.1 : ℕ) : ℝ) * (c0 * q ^ (k - s.1)) =
              ∑ s : Fin k, c0 * (((k - s.1 : ℕ) : ℝ) * q ^ (k - s.1)) :=
            Finset.sum_congr rfl fun s _ ↦ by ring
          rw [hfin, ← Finset.mul_sum, ← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hc0_nn
          rw [← Finset.sum_image (f := fun d : ℕ ↦ (d : ℝ) * q ^ d)
              (g := fun s : Fin k ↦ k - s.1) fun s₁ _ s₂ _ h ↦ Fin.ext (by dsimp only at h; omega)]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun s _ ↦ Finset.mem_range.mpr (by omega))
            fun d _ _ ↦ by positivity
    _ ≤ c0 * ∑' d : ℕ, (d : ℝ) * q ^ d := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hsum1.sum_le_tsum (Finset.range (k + 1))
            (fun d _ ↦ by positivity)) hc0_nn

private lemma pers_first_wait_sum_bound {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) (m : Fin net.M) (i : Fin net.N) (him : i ∈ F m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) (r₁ : ℝ) (hr₁_gt1 : 1 < r₁) (r₀2 r₀ : ℝ)
    (hr₀_ge1 : 1 ≤ r₀) (hr₀_sq : r₀ ^ 2 = r₀2)
    (Wmax : ℝ) (hWmax_ge1 : 1 ≤ Wmax)
    (W : PersistentFreqState (plantList net F m).length (maxWait net) → ℝ)
    (hW_le_max : ∀ st, W st ≤ Wmax)
    (hnoHit_le : ∀ (a d : ℕ) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net)),
      P.real {ω | noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω)
        (fun t j ↦ R.chC m j t ω) = true} ≤ W st₀ * (r₁⁻¹) ^ d)
    (Col : ℝ) (hCol_pos : Col > 0)
    (hCol_le : ∀ k : ℕ,
      ∫ ω, openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ⬝ᵥ
        openLoopPlant (net.plants i) (R.x0 i ω) (buf0 i) (fun t ↦ R.w i t ω) k ∂P ≤
        Col * (r₀ ^ 2) ^ (k + 1))
    (ζe : ℝ) (hζe_pos : ζe > 0)
    (htr_e : ∀ k : ℕ, (lyapIter (net.plants i).A (net.plants i).Qw k
      (net.plants i).steadyErrCov).trace < ζe * (r₀ ^ 2) ^ (k + 1))
    (Cw : ℝ) (hCw_pos : Cw > 0)
    (hCw_le : ∀ t' k' : ℕ, t' ≤ k' → k' - t' < (net.plants i).v →
      ∫ ω, (∑ q ∈ Finset.range (k' - t'), (net.plants i).A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ
        (∑ q ∈ Finset.range (k' - t'), (net.plants i).A ^ q *ᵥ R.w i (k' - 1 - q) ω) ∂P ≤ Cw)
    (CM : ℝ) (hCM_nn : 0 ≤ CM)
    (hM_le : ∀ {d : ℕ}, d < (net.plants i).v →
      normSqMat ((net.plants i).phi ^ d) ≤ CM ∧
      normSqMat ((net.plants i).A ^ d - (net.plants i).phi ^ d) ≤ CM)
    (q : ℝ) (hq_def : q = r₀2 / r₁) (hq_nn : 0 ≤ q) (hq_lt1 : q < 1)
    (S_first : Finset (Fin k × Fin k))
    (hS_eq : S_first = Finset.univ.filter fun p : Fin k × Fin k ↦
      p.1.1 < p.2.1 ∧ k < p.2.1 + (net.plants i).v)
    (hE_fac : ∀ p ∈ S_first,
      ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
        MeasurableSet A ∧
        {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
            (fun a j ↦ R.chC m j a ω) r) k = some p.2.1 ∧
          lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
            (fun a j ↦ R.chC m j a ω) r) p.2.1 = none ∧
          lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
            (fun a j ↦ R.chC m j a ω) r) p.2.1 = some p.1.1} =
          (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A)
    (hE_null : ∀ p ∈ S_first, NullMeasurableSet
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.1 ∧
        lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = none ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = some p.1.1} P) :
    let π := (persistentPolicy net F hF).toCausalPolicy
    let E_first : Fin k × Fin k → Set Ω := fun p ↦
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.1 ∧
        lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = none ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.1 = some p.1.1}
    ∑ p ∈ S_first, ∫ ω in E_first p,
        clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
      ((net.plants i).v : ℝ) * (Wmax * (3 * CM * Col * r₀2 + 3 * CM * ζe * r₀2 + 3 * Cw)) := by
  have := R.hProb
  intro π E_first
  let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr him)
  let Cwait₁ : ℝ := 3 * CM * Col * r₀2 + 3 * CM * ζe * r₀2 + 3 * Cw
  have hr₀2_nn : 0 ≤ r₀2 := hr₀_sq ▸ sq_nonneg r₀
  have hCwait₁_nn : 0 ≤ Cwait₁ :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCM_nn) hCol_pos.le)
      hr₀2_nn) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCM_nn) hζe_pos.le) hr₀2_nn))
      (mul_nonneg (by norm_num) hCw_pos.le)
  have hterm_first : ∀ p ∈ S_first,
      ∫ ω in E_first p, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
        P.real (E_first p) * (Cwait₁ * (r₀ ^ 2) ^ p.2.1) := by
    intro p hp
    have hp' := hp; rw [hS_eq, Finset.mem_filter] at hp'
    exact first_wait_term_bound F hF m i him R hInit xhat0 buf0 k r₀2 r₀ hr₀_ge1 hr₀_sq
      Col hCol_le ζe hζe_pos htr_e Cw hCw_pos hCw_le CM hM_le hp'.2.1 hp'.2.2
      (hE_fac p hp) (hE_null p hp)
  have hsum_t : ∑ p ∈ S_first, ∫ ω in E_first p,
        clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ k < t.1 + (net.plants i).v),
        ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < t.1),
          P.real (E_first (s, t)) * (Cwait₁ * (r₀ ^ 2) ^ t.1) := by
    calc ∑ p ∈ S_first, ∫ ω in E_first p,
          clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P
        ≤ ∑ p ∈ S_first, P.real (E_first p) * (Cwait₁ * (r₀ ^ 2) ^ p.2.1) :=
          Finset.sum_le_sum hterm_first
      _ = ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ k < t.1 + (net.plants i).v),
            ∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < t.1),
              P.real (E_first (s, t)) * (Cwait₁ * (r₀ ^ 2) ^ t.1) := by
          rw [hS_eq, Finset.sum_filter, Finset.sum_filter, ← Finset.univ_product_univ,
            Finset.sum_product_right]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          split_ifs with ht
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            dsimp only; by_cases hs : s.1 < t.1 <;> simp [hs, ht]
          · refine Finset.sum_eq_zero fun s _ ↦ ?_
            dsimp only; exact ite_eq_right_iff.mpr fun h1 ↦ absurd h1.2 ht
  have ht_bound : ∀ t ∈ Finset.univ.filter (fun t : Fin k ↦ k < t.1 + (net.plants i).v),
      (∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < t.1),
        P.real (E_first (s, t))) * (Cwait₁ * (r₀ ^ 2) ^ t.1) ≤ Wmax * Cwait₁ := by
    intro t ht
    let T : Finset (Fin k) := Finset.univ.filter fun s : Fin k ↦ s.1 < t.1
    have hdisj_s : Set.PairwiseDisjoint (T : Set (Fin k)) fun s ↦ E_first (s, t) := by
      intro s₁ _ s₂ _ hne; rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2; exact hne (Fin.ext (Option.some.inj (h1.2.2.symm.trans h2.2.2)))
    have h_sub : (⋃ s ∈ T, E_first (s, t)) ⊆
        {ω | noHitFrom net F m i 0 t.1 ⟨⟨0, hlen⟩, .uplink⟩
          (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) = true} := by
      intro ω hω; obtain ⟨s, _, _, h2, _⟩ := Set.mem_iUnion₂.mp hω
      rw [Set.mem_ofPred_eq, noHitFrom_iff]; intro r hr
      have hno := (lastTrueOpt_none_iff _ t.1).mp h2 r hr
      simpa [persGamma_apply, zero_add] using hno
    have hnull_E : ∀ s ∈ T, NullMeasurableSet (E_first (s, t)) P := fun s hs ↦ by
      rw [Finset.mem_filter] at hs ht
      exact hE_null (s, t) (by rw [hS_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hs.2, ht.2⟩)
    have hsum_prob : ∑ s ∈ T, P.real (E_first (s, t)) = P.real (⋃ s ∈ T, E_first (s, t)) := by
      symm; simp only [Measure.real, ← ENNReal.toReal_sum (fun s _ ↦ measure_ne_top P _)]
      congr 1; exact measure_biUnion_finset₀ hdisj_s.aedisjoint hnull_E
    have hP_nohit : P.real (⋃ s ∈ T, E_first (s, t)) ≤ Wmax * (r₁⁻¹) ^ t.1 :=
      (measureReal_mono h_sub (measure_ne_top P _)).trans
        ((hnoHit_le 0 t.1 ⟨⟨0, hlen⟩, .uplink⟩).trans
          (mul_le_mul_of_nonneg_right (hW_le_max _) (by positivity)))
    have hr_le : (r₁⁻¹) ^ t.1 * (r₀ ^ 2) ^ t.1 ≤ 1 := by
      rw [hr₀_sq, ← mul_pow, show r₁⁻¹ * r₀2 = q by rw [hq_def, div_eq_mul_inv, mul_comm]]
      exact pow_le_one₀ hq_nn hq_lt1.le
    have hWmax_nn : 0 ≤ Wmax := zero_le_one.trans hWmax_ge1
    calc (∑ s ∈ T, P.real (E_first (s, t))) * (Cwait₁ * (r₀ ^ 2) ^ t.1)
        = P.real (⋃ s ∈ T, E_first (s, t)) * (Cwait₁ * (r₀ ^ 2) ^ t.1) := by rw [hsum_prob]
      _ ≤ (Wmax * (r₁⁻¹) ^ t.1) * (Cwait₁ * (r₀ ^ 2) ^ t.1) :=
          mul_le_mul_of_nonneg_right hP_nohit (mul_nonneg hCwait₁_nn (pow_nonneg (by positivity) _))
      _ = Wmax * Cwait₁ * ((r₁⁻¹) ^ t.1 * (r₀ ^ 2) ^ t.1) := by ring
      _ ≤ Wmax * Cwait₁ * 1 := mul_le_mul_of_nonneg_left hr_le (mul_nonneg hWmax_nn hCwait₁_nn)
      _ = Wmax * Cwait₁ := mul_one _
  have hcard_t : (Finset.univ.filter fun t : Fin k ↦ k < t.1 + (net.plants i).v).card ≤
      (net.plants i).v := by
    have hle : (Finset.univ.filter fun t : Fin k ↦ k < t.1 + (net.plants i).v).card ≤
        (Finset.Ico (k + 1 - (net.plants i).v) (k + 1)).card := by
      refine Finset.card_le_card_of_injOn Fin.val (fun t ht ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact Finset.mem_Ico.mpr ⟨by omega, t.isLt.trans (Nat.lt_succ_self k)⟩
    exact hle.trans (by rw [Nat.card_Ico]; omega)
  calc ∑ p ∈ S_first, ∫ ω in E_first p,
        clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P
      ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin k ↦ k < t.1 + (net.plants i).v),
          (∑ s ∈ Finset.univ.filter (fun s : Fin k ↦ s.1 < t.1),
            P.real (E_first (s, t))) * (Cwait₁ * (r₀ ^ 2) ^ t.1) := by
        refine hsum_t.trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_); rw [Finset.sum_mul]
    _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin k ↦ k < t.1 + (net.plants i).v),
          Wmax * Cwait₁ := Finset.sum_le_sum ht_bound
    _ ≤ ((net.plants i).v : ℝ) * (Wmax * Cwait₁) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_t)
          (mul_nonneg (zero_le_one.trans hWmax_ge1) hCwait₁_nn)

private lemma pers_two_wait_sum_bound {net : WncsNetwork} (F : Fin net.M → Finset (Fin net.N))
    (hF : IsUnstablePartition net F) (m : Fin net.M) (i : Fin net.N) (him : i ∈ F m)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    (k : ℕ) (r₁ : ℝ) (hr₁_gt1 : 1 < r₁) (r₀2 r₀ : ℝ) (hr₀_ge1 : 1 ≤ r₀) (hr₀_sq : r₀ ^ 2 = r₀2)
    (Wmax : ℝ) (hWmax_ge1 : 1 ≤ Wmax)
    (W : PersistentFreqState (plantList net F m).length (maxWait net) → ℝ)
    (hW_le_max : ∀ st, W st ≤ Wmax)
    (hW_target : W ⟨plantListIdx net F m i him, .downlink⟩ = 1)
    (hnoHit_le : ∀ (a d : ℕ) (st₀ : PersistentFreqState (plantList net F m).length (maxWait net)),
      P.real {ω | noHitFrom net F m i a d st₀ (fun t j ↦ R.chS m j t ω)
        (fun t j ↦ R.chC m j t ω) = true} ≤ W st₀ * (r₁⁻¹) ^ d)
    (ζe : ℝ) (hζe_pos : ζe > 0)
    (htr_e : ∀ k : ℕ, (lyapIter (net.plants i).A (net.plants i).Qw k
      (net.plants i).steadyErrCov).trace < ζe * (r₀ ^ 2) ^ (k + 1))
    (Cw : ℝ) (hCw_pos : Cw > 0)
    (hCw_le : ∀ t' k' : ℕ, t' ≤ k' → k' - t' < (net.plants i).v →
      ∫ ω, (∑ q ∈ Finset.range (k' - t'), (net.plants i).A ^ q *ᵥ R.w i (k' - 1 - q) ω) ⬝ᵥ
        (∑ q ∈ Finset.range (k' - t'), (net.plants i).A ^ q *ᵥ R.w i (k' - 1 - q) ω) ∂P ≤ Cw)
    (CM : ℝ) (hCM_nn : 0 ≤ CM)
    (hM_le : ∀ {d : ℕ}, d < (net.plants i).v →
      normSqMat ((net.plants i).phi ^ d) ≤ CM ∧
      normSqMat ((net.plants i).A ^ d - (net.plants i).phi ^ d) ≤ CM)
    (q : ℝ) (hq_def : q = r₀2 / r₁) (hq_nn : 0 ≤ q)
    (hsum2 : Summable (fun d : ℕ ↦ (d : ℝ) ^ 2 * q ^ d))
    (S_two : Finset ((Fin k × Fin k) × (Fin k × Fin k)))
    (hS_eq : S_two = Finset.univ.filter fun p : (Fin k × Fin k) × (Fin k × Fin k) ↦
      p.1.1.1 < p.1.2.1 ∧ p.1.2.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 ∧
        k < p.2.2.1 + (net.plants i).v)
    (hE_fac : ∀ p ∈ S_two,
      ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
        MeasurableSet A ∧
        {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
            (fun a j ↦ R.chC m j a ω) r) k = some p.2.2.1 ∧
          lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
            (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.1.2.1 ∧
          lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
            (fun a j ↦ R.chC m j a ω) r) p.1.2.1 = some p.1.1.1 ∧
          lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
            (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.2.1.1} =
          (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A)
    (hE_null : ∀ p ∈ S_two, NullMeasurableSet
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.2.1 ∧
        lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.1.2.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.1.2.1 = some p.1.1.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.2.1.1} P) :
    let π := (persistentPolicy net F hF).toCausalPolicy
    let E_two : (Fin k × Fin k) × (Fin k × Fin k) → Set Ω := fun p ↦
      {ω | lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) k = some p.2.2.1 ∧
        lastTrueOpt (fun r ↦ persGamma net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.1.2.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.1.2.1 = some p.1.1.1 ∧
        lastTrueOpt (fun r ↦ persBeta net F m i him (fun a j ↦ R.chS m j a ω)
          (fun a j ↦ R.chC m j a ω) r) p.2.2.1 = some p.2.1.1}
    ∑ p ∈ S_two, ∫ ω in E_two p,
        clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
      ((net.plants i).v : ℝ) * (Wmax * r₁ ^ 2 * (6 * CM * ζe * r₀2 + 3 * Cw)) *
        ∑' d : ℕ, (d : ℝ) ^ 2 * q ^ d := by
  intro π E_two
  let Cwait₂ : ℝ := 6 * CM * ζe * r₀2 + 3 * Cw
  let c2 : ℝ := Wmax * r₁ ^ 2 * Cwait₂
  have hr₀2_nn : 0 ≤ r₀2 := hr₀_sq ▸ sq_nonneg r₀
  have hCwait₂_nn : 0 ≤ Cwait₂ := add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    hCM_nn) hζe_pos.le) hr₀2_nn) (mul_nonneg (by norm_num) hCw_pos.le)
  have hc2_nn : 0 ≤ c2 :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hWmax_ge1) (sq_nonneg r₁)) hCwait₂_nn
  have hterm_two : ∀ p ∈ S_two,
      ∫ ω in E_two p, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P ≤
        c2 * q ^ (p.2.2.1 - p.1.1.1) := by
    intro p hp
    have hp' := hp; rw [hS_eq, Finset.mem_filter] at hp'
    obtain ⟨hsPtP, htPs, hst, htv⟩ := hp'.2
    exact two_step_term_bound F hF m i him R xhat0 buf0 k r₁ hr₁_gt1 r₀2 r₀ hr₀_ge1 hr₀_sq
      Wmax W hW_le_max hW_target hnoHit_le ζe hζe_pos htr_e Cw hCw_pos hCw_le CM hM_le
      q hq_def hq_nn hsPtP htPs hst htv (hE_fac p hp) (hE_null p hp)
  calc ∑ p ∈ S_two, ∫ ω in E_two p,
        clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P
      ≤ ∑ p ∈ S_two, c2 * q ^ (p.2.2.1 - p.1.1.1) := Finset.sum_le_sum hterm_two
    _ ≤ ((net.plants i).v : ℝ) * c2 * ∑' d : ℕ, (d : ℝ) ^ 2 * q ^ d := by
        rw [hS_eq]
        exact sum_two_nest_bound k (net.plants i).v c2 q hc2_nn hq_nn hsum2

/-! ### Main Stability Sufficiency Theorem (`Theorem 1(a)`) -/

private lemma exists_bound_clPlant_unstable {net : WncsNetwork}
    (F : Fin net.M → Finset (Fin net.N)) (hF : IsUnstablePartition net F)
    (hbound : ∀ m, (F m).Nonempty → blockRhoMax net (F m) * blockXiBarMax net m (F m) < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ)
    {i : Fin net.N} (hi_unst : i ∈ unstablePlants net) :
    ∃ C : ℝ, ∀ k : ℕ,
      ∫ ω, clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ⬝ᵥ
        clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ∂P ≤ C := by
  classical
  have := R.hProb
  obtain ⟨m, _, him⟩ := Finset.mem_biUnion.mp (((isUnstablePartition_iff net F).mp hF).2 ▸ hi_unst)
  let Pl := net.plants i
  have : Nonempty (Fin Pl.n) := Fin.pos_iff_nonempty.mp Pl.hn
  let π := (persistentPolicy net F hF).toCausalPolicy
  let ρmax2 : ℝ := blockRhoMax net (F m)
  let ξ : ℝ := blockXiBarMax net m (F m)
  have hρ_ge1 : 1 ≤ plantSpectralRadius Pl := (mem_unstablePlants net i).mp hi_unst
  have hρmax_ge1 : 1 ≤ ρmax2 := (one_le_pow₀ hρ_ge1).trans (le_blockRhoMax him)
  have hξ_nn : 0 ≤ ξ := blockXiBarMax_nonneg net m (F m)
  have hprod_lt1 : ρmax2 * ξ < 1 := hbound m ⟨i, him⟩
  let r₁ : ℝ := (ρmax2 + (if ξ = 0 then ρmax2 + 1 else ξ⁻¹)) / 2
  have hr₁_gt_ρ : ρmax2 < r₁ := by
    dsimp only [r₁]; split_ifs with hξ
    · linarith
    · have hξ_pos : 0 < ξ := lt_of_le_of_ne hξ_nn (Ne.symm hξ)
      have hlt : ρmax2 < ξ⁻¹ := by
        rw [← one_div, lt_div_iff₀ hξ_pos]; linarith [mul_comm ρmax2 ξ]
      linarith
  have hr₁_gt1 : 1 < r₁ := lt_of_le_of_lt hρmax_ge1 hr₁_gt_ρ
  have hr₁ξ : r₁ * ξ < 1 := by
    dsimp only [r₁]; split_ifs with hξ
    · simp [hξ]
    · have hprod : ((ρmax2 + ξ⁻¹) / 2) * ξ = (ρmax2 * ξ + 1) / 2 := by
        rw [div_mul_eq_mul_div, add_mul, inv_mul_cancel₀ hξ]
      rw [hprod]; linarith
  let r₀2 : ℝ := (ρmax2 + r₁) / 2
  let r₀ : ℝ := Real.sqrt r₀2
  have hr₀2_gt : ρmax2 < r₀2 := by dsimp only [r₀2]; linarith
  have hr₀2_lt : r₀2 < r₁ := by dsimp only [r₀2]; linarith
  have hr₀2_gt1 : 1 < r₀2 := lt_of_le_of_lt hρmax_ge1 hr₀2_gt
  have hr₀_ge1 : 1 ≤ r₀ := Real.one_le_sqrt.mpr hr₀2_gt1.le
  have hr₀_sq : r₀ ^ 2 = r₀2 := Real.sq_sqrt (zero_le_one.trans hr₀2_gt1.le)
  have hr₀_gt_ρ : plantSpectralRadius Pl < r₀ := by
    have hsq : plantSpectralRadius Pl ^ 2 < r₀ ^ 2 :=
      (le_blockRhoMax him).trans_lt (hr₀2_gt.trans_eq hr₀_sq.symm)
    nlinarith [plantSpectralRadius_nonneg Pl, zero_le_one.trans hr₀_ge1]
  obtain ⟨W, hW_ge1, hW_target, hnoHit_le⟩ := cyc_lyap_bound net F m i him
    (fun j hj ↦ max_le (le_blockXiBarMax_left hj) (le_blockXiBarMax_right hj)) hr₁_gt1 hr₁ξ R
  let hlen := List.length_pos_of_mem ((mem_plantList_iff net F m i).mpr him)
  let idx_i := plantListIdx net F m i him
  have hidx_i : (plantList net F m)[idx_i] = i := plantList_getElem_plantListIdx net F m i him
  let Wmax : ℝ := Finset.univ.sup' ⟨⟨idx_i, .uplink⟩, Finset.mem_univ _⟩ W
  have hW_le_max : ∀ st, W st ≤ Wmax := fun st ↦ Finset.le_sup' W (Finset.mem_univ st)
  have hWmax_ge1 : 1 ≤ Wmax :=
    (hW_ge1 ⟨idx_i, .uplink⟩).trans (hW_le_max ⟨idx_i, .uplink⟩)
  obtain ⟨Col, hCol_pos, hCol_le⟩ := openLoop_secondMoment_le R hInit buf0 i hr₀_ge1 hr₀_gt_ρ
  have hρ_mat : matSpectralRadius Pl.A < r₀ := by rwa [← plantSpectralRadius_apply]
  obtain ⟨ζe, hζe_pos, htr_e⟩ := trace_lyapIter_lt_of_ge_one Pl.A Pl.Qw Pl.steadyErrCov
    Pl.posSemidef_steadyErrCov Pl.hQw r₀ hr₀_ge1 hρ_mat
  obtain ⟨_, _, Cw, hCw_pos, hCw_le⟩ := wTail_prop R i (t := 0) (k := 0) le_rfl Pl.hv
  let CM : ℝ := ∑ d ∈ Finset.range Pl.v,
    (normSqMat (Pl.phi ^ d) + normSqMat (Pl.A ^ d - Pl.phi ^ d))
  have hM_le : ∀ {d : ℕ}, d < Pl.v →
      normSqMat (Pl.phi ^ d) ≤ CM ∧ normSqMat (Pl.A ^ d - Pl.phi ^ d) ≤ CM := by
    intro d hd
    have hd_le := Finset.single_le_sum (f := fun x ↦ normSqMat (Pl.phi ^ x) +
        normSqMat (Pl.A ^ x - Pl.phi ^ x))
      (fun _ _ ↦ add_nonneg (normSqMat_nonneg _) (normSqMat_nonneg _))
      (Finset.mem_range.mpr hd)
    exact ⟨(le_add_of_nonneg_right (normSqMat_nonneg _)).trans hd_le,
      (le_add_of_nonneg_left (normSqMat_nonneg _)).trans hd_le⟩
  have hCM_nn : 0 ≤ CM :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (normSqMat_nonneg _) (normSqMat_nonneg _)
  let q : ℝ := r₀2 / r₁
  have hq_nn : 0 ≤ q := div_nonneg (zero_le_one.trans hr₀2_gt1.le) (zero_le_one.trans hr₁_gt1.le)
  have hq_lt1 : q < 1 := (div_lt_one (zero_lt_one.trans hr₁_gt1)).mpr hr₀2_lt
  have hnorm_q : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq_nn] using hq_lt1
  have hsum1 : Summable (fun d : ℕ ↦ (d : ℝ) * q ^ d) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_q
  have hsum2 : Summable (fun d : ℕ ↦ (d : ℝ) ^ 2 * q ^ d) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 2 hnorm_q
  refine ⟨Wmax * Col * r₀2 + Wmax * r₁ ^ 2 * ζe * r₀2 * (∑' d : ℕ, (d : ℝ) * q ^ d) +
    (Pl.v : ℝ) * (Wmax * (3 * CM * Col * r₀2 + 3 * CM * ζe * r₀2 + 3 * Cw)) +
    (Pl.v : ℝ) * (Wmax * r₁ ^ 2 * (6 * CM * ζe * r₀2 + 3 * Cw)) *
      (∑' d : ℕ, (d : ℝ) ^ 2 * q ^ d), fun k ↦ ?_⟩
  let β_fn : Ω → ℕ → Bool := fun ω t ↦ persBeta net F m i him (fun r j ↦ R.chS m j r ω)
    (fun r j ↦ R.chC m j r ω) t
  let γ_fn : Ω → ℕ → Bool := fun ω t ↦ persGamma net F m i him (fun r j ↦ R.chS m j r ω)
    (fun r j ↦ R.chC m j r ω) t
  have hγ_none_fac : ∀ t ≤ k,
      ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
        MeasurableSet A ∧ {ω | lastTrueOpt (γ_fn ω) t = none} =
          (fun ω (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ⁻¹' A := by
    intro t ht
    have hEq : {ω | lastTrueOpt (γ_fn ω) t = none} =
        ⋂ r ∈ Finset.range t, ({ω | γ_fn ω r = true} : Set Ω)ᶜ := by
      ext ω; simp [lastTrueOpt_none_iff]
    choose A_r hAr_m hAr_eq using fun r (hr : r ∈ Finset.range t) ↦
      chan_last_factor_step F m i him R k true ((Finset.mem_range.mp hr).trans_le ht)
    refine ⟨⋂ (r : ℕ) (hr : r ∈ Finset.range t), (A_r r hr)ᶜ,
      MeasurableSet.iInter fun r ↦ MeasurableSet.iInter fun hr ↦ (hAr_m r hr).compl, ?_⟩
    rw [hEq]; ext ω
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_preimage, Finset.mem_range]
    refine forall₂_congr fun r hr ↦ ?_
    have hAr := hAr_eq r (Finset.mem_range.mpr hr)
    simp only [ite_true] at hAr
    change ¬ (γ_fn ω r = true) ↔
      (fun (idx : chanTimeRangeIndices net 0 k) ↦ localShockFun R idx.1 ω) ∉
        A_r r (Finset.mem_range.mpr hr)
    exact not_congr (Set.ext_iff.mp hAr ω)
  have chan_inter_fac : ∀ {E₁ E₂ : Set Ω},
      (∃ A, MeasurableSet A ∧ E₁ = (fun ω (idx : chanTimeRangeIndices net 0 k) ↦
        localShockFun R idx.1 ω) ⁻¹' A) →
      (∃ A, MeasurableSet A ∧ E₂ = (fun ω (idx : chanTimeRangeIndices net 0 k) ↦
        localShockFun R idx.1 ω) ⁻¹' A) →
      ∃ A, MeasurableSet A ∧ E₁ ∩ E₂ = (fun ω (idx : chanTimeRangeIndices net 0 k) ↦
        localShockFun R idx.1 ω) ⁻¹' A := by
    rintro E₁ E₂ ⟨A₁, h1, rfl⟩ ⟨A₂, h2, rfl⟩; exact ⟨A₁ ∩ A₂, h1.inter h2, rfl⟩
  let E_none : Set Ω := {ω | lastTrueOpt (γ_fn ω) k = none}
  let E_reset (p : Fin k × Fin k) : Set Ω :=
    {ω | lastTrueOpt (γ_fn ω) k = some p.2.1 ∧ lastTrueOpt (β_fn ω) p.2.1 = some p.1.1}
  let E_first (p : Fin k × Fin k) : Set Ω :=
    {ω | lastTrueOpt (γ_fn ω) k = some p.2.1 ∧ lastTrueOpt (γ_fn ω) p.2.1 = none ∧
      lastTrueOpt (β_fn ω) p.2.1 = some p.1.1}
  let E_two (p : (Fin k × Fin k) × (Fin k × Fin k)) : Set Ω :=
    {ω | lastTrueOpt (γ_fn ω) k = some p.2.2.1 ∧
      lastTrueOpt (γ_fn ω) p.2.2.1 = some p.1.2.1 ∧
      lastTrueOpt (β_fn ω) p.1.2.1 = some p.1.1.1 ∧
      lastTrueOpt (β_fn ω) p.2.2.1 = some p.2.1.1}
  let S_reset : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun p : Fin k × Fin k ↦ p.1.1 < p.2.1 ∧ p.2.1 + Pl.v ≤ k
  let S_first : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun p : Fin k × Fin k ↦ p.1.1 < p.2.1 ∧ k < p.2.1 + Pl.v
  let S_two : Finset ((Fin k × Fin k) × (Fin k × Fin k)) :=
    Finset.univ.filter fun p : (Fin k × Fin k) × (Fin k × Fin k) ↦
      p.1.1.1 < p.1.2.1 ∧ p.1.2.1 < p.2.1.1 ∧ p.2.1.1 < p.2.2.1 ∧ k < p.2.2.1 + Pl.v
  let tag : Unit ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ ((Fin k × Fin k) × (Fin k × Fin k)) →
      Set Ω
    | Sum.inl () => E_none
    | Sum.inr (Sum.inl p) => E_reset p
    | Sum.inr (Sum.inr (Sum.inl p)) => E_first p
    | Sum.inr (Sum.inr (Sum.inr p)) => E_two p
  let idxSet : Finset (Unit ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕
      ((Fin k × Fin k) × (Fin k × Fin k))) :=
    {Sum.inl ()} ∪ (S_reset.image (fun p ↦ Sum.inr (Sum.inl p)) ∪
      (S_first.image (fun p ↦ Sum.inr (Sum.inr (Sum.inl p))) ∪
      S_two.image (fun p ↦ Sum.inr (Sum.inr (Sum.inr p)))))
  have htag_fac : ∀ a ∈ idxSet,
      ∃ A : Set ((idx : chanTimeRangeIndices net 0 k) → WncsShockType net idx.1),
        MeasurableSet A ∧ tag a = (fun ω (idx : chanTimeRangeIndices net 0 k) ↦
          localShockFun R idx.1 ω) ⁻¹' A := by
    intro a ha
    rcases a with ⟨⟩ | p | p | p
    · exact hγ_none_fac k le_rfl
    · have hp : p ∈ S_reset := by simpa [idxSet] using ha
      rw [Finset.mem_filter] at hp
      exact chan_inter_fac (lastTrueOpt_some_chan_fac F m i him R k true le_rfl p.2.isLt)
        (lastTrueOpt_some_chan_fac F m i him R k false p.2.isLt.le hp.2.1)
    · have hp : p ∈ S_first := by simpa [idxSet] using ha
      rw [Finset.mem_filter] at hp
      exact chan_inter_fac (lastTrueOpt_some_chan_fac F m i him R k true le_rfl p.2.isLt)
        (chan_inter_fac (hγ_none_fac p.2.1 p.2.isLt.le)
          (lastTrueOpt_some_chan_fac F m i him R k false p.2.isLt.le hp.2.1))
    · have hp : p ∈ S_two := by simpa [idxSet] using ha
      rw [Finset.mem_filter] at hp
      exact chan_inter_fac (lastTrueOpt_some_chan_fac F m i him R k true le_rfl p.2.2.isLt)
        (chan_inter_fac
          (lastTrueOpt_some_chan_fac F m i him R k true p.2.2.isLt.le
            (hp.2.2.1.trans hp.2.2.2.1))
          (chan_inter_fac
            (lastTrueOpt_some_chan_fac F m i him R k false
              ((hp.2.2.1.trans hp.2.2.2.1).le.trans p.2.2.isLt.le) hp.2.1)
            (lastTrueOpt_some_chan_fac F m i him R k false p.2.2.isLt.le hp.2.2.2.1)))
  have htag_null : ∀ a ∈ idxSet, NullMeasurableSet (tag a) P :=
    fun a ha ↦ nullMeasurableSet_chan (htag_fac a ha)
  have htag_disj : Set.PairwiseDisjoint (idxSet : Set _) tag := by
    intro a ha b hb hab; rw [Function.onFun, Set.disjoint_left]
    intro ω hωa hωb
    rcases a with ⟨⟩ | p | p | p <;> rcases b with ⟨⟩ | q | q | q
    · exact hab rfl
    · simp only [tag, E_none, E_reset, Set.mem_ofPred_eq] at hωa hωb; rw [hωa] at hωb; cases hωb.1
    · simp only [tag, E_none, E_first, Set.mem_ofPred_eq] at hωa hωb; rw [hωa] at hωb; cases hωb.1
    · simp only [tag, E_none, E_two, Set.mem_ofPred_eq] at hωa hωb; rw [hωa] at hωb; cases hωb.1
    · simp only [tag, E_none, E_reset, Set.mem_ofPred_eq] at hωa hωb; rw [hωb] at hωa; cases hωa.1
    · simp only [tag, E_reset, Set.mem_ofPred_eq] at hωa hωb
      have h2 := Option.some.inj (hωa.1.symm.trans hωb.1)
      rw [h2] at hωa; have h1 := Option.some.inj (hωa.2.symm.trans hωb.2)
      exact hab (congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    · have hp : p ∈ S_reset := by simpa [idxSet] using ha
      have hq : q ∈ S_first := by simpa [idxSet] using hb
      rw [Finset.mem_filter] at hp hq
      simp only [tag, E_reset, E_first, Set.mem_ofPred_eq] at hωa hωb
      have h2 := Option.some.inj (hωa.1.symm.trans hωb.1); omega
    · have hp : p ∈ S_reset := by simpa [idxSet] using ha
      have hq : q ∈ S_two := by simpa [idxSet] using hb
      rw [Finset.mem_filter] at hp hq
      simp only [tag, E_reset, E_two, Set.mem_ofPred_eq] at hωa hωb
      have h2 := Option.some.inj (hωa.1.symm.trans hωb.1); omega
    · simp only [tag, E_none, E_first, Set.mem_ofPred_eq] at hωa hωb; rw [hωb] at hωa; cases hωa.1
    · have hp : p ∈ S_first := by simpa [idxSet] using ha
      have hq : q ∈ S_reset := by simpa [idxSet] using hb
      rw [Finset.mem_filter] at hp hq
      simp only [tag, E_first, E_reset, Set.mem_ofPred_eq] at hωa hωb
      have h2 := Option.some.inj (hωa.1.symm.trans hωb.1); omega
    · simp only [tag, E_first, Set.mem_ofPred_eq] at hωa hωb
      have h2 := Option.some.inj (hωa.1.symm.trans hωb.1)
      rw [h2] at hωa; have h1 := Option.some.inj (hωa.2.2.symm.trans hωb.2.2)
      exact hab (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inl) (Prod.ext (Fin.ext h1) (Fin.ext h2)))
    · simp only [tag, E_first, E_two, Set.mem_ofPred_eq] at hωa hωb
      have h2 := Option.some.inj (hωa.1.symm.trans hωb.1)
      rw [← h2, hωa.2.1] at hωb; cases hωb.2.1
    · simp only [tag, E_none, E_two, Set.mem_ofPred_eq] at hωa hωb; rw [hωb] at hωa; cases hωa.1
    · have hp : p ∈ S_two := by simpa [idxSet] using ha
      have hq : q ∈ S_reset := by simpa [idxSet] using hb
      rw [Finset.mem_filter] at hp hq
      simp only [tag, E_two, E_reset, Set.mem_ofPred_eq] at hωa hωb
      have h2 := Option.some.inj (hωa.1.symm.trans hωb.1); omega
    · simp only [tag, E_two, E_first, Set.mem_ofPred_eq] at hωa hωb
      have h2 := Option.some.inj (hωa.1.symm.trans hωb.1)
      rw [h2, hωb.2.1] at hωa; cases hωa.2.1
    · simp only [tag, E_two, Set.mem_ofPred_eq] at hωa hωb
      have h22 := Option.some.inj (hωa.1.symm.trans hωb.1); rw [h22] at hωa
      have h12 := Option.some.inj (hωa.2.1.symm.trans hωb.2.1); rw [h12] at hωa
      have h11 := Option.some.inj (hωa.2.2.1.symm.trans hωb.2.2.1)
      have h21 := Option.some.inj (hωa.2.2.2.symm.trans hωb.2.2.2)
      exact hab (congrArg (Sum.inr ∘ Sum.inr ∘ Sum.inr) (Prod.ext
        (Prod.ext (Fin.ext h11) (Fin.ext h12)) (Prod.ext (Fin.ext h21) (Fin.ext h22))))
  have huniv : Set.univ ⊆ ⋃ a ∈ idxSet, tag a := by
    intro ω _
    cases hgk : lastTrueOpt (γ_fn ω) k with
    | none => exact Set.mem_iUnion₂.mpr ⟨Sum.inl (), by simp [idxSet], hgk⟩
    | some t =>
      obtain ⟨htk, hγt, _⟩ := (lastTrueOpt_some_iff _ _ _).mp hgk
      have hst_down : freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩ (fun r j ↦ R.chS m j r ω)
          (fun r j ↦ R.chC m j r ω) t = ⟨idx_i, .downlink⟩ := by
        have ht' := hγt; simp only [γ_fn, persGamma_apply, decide_eq_true_eq] at ht'
        exact congrArg₂ PersistentFreqState.mk
          (Fin.ext ((nodup_plantList net F m).getElem_inj_iff.mp (ht'.1.trans hidx_i.symm))) ht'.2.1
      obtain ⟨s₀, hs₀t, hβs₀, _⟩ :=
        persDownlink_has_uplink net F m i him (fun r j ↦ R.chS m j r ω)
          (fun r j ↦ R.chC m j r ω) t hst_down
      have hβ_ne : ((Finset.range t).filter fun r ↦ β_fn ω r = true).Nonempty :=
        ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs₀t, hβs₀⟩⟩
      let s := ((Finset.range t).filter fun r ↦ β_fn ω r = true).max' hβ_ne
      have hls : lastTrueOpt (β_fn ω) t = some s := lastTrueOpt_eq_some_max' (β_fn ω) hβ_ne
      obtain ⟨hst, _, _⟩ := (lastTrueOpt_some_iff _ _ _).mp hls
      by_cases htv : t + Pl.v ≤ k
      · refine Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inl (⟨s, hst.trans htk⟩, ⟨t, htk⟩)), ?_, ?_⟩
        · simp only [idxSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            reduceCtorEq, false_or]
          exact Or.inl ⟨⟨⟨s, hst.trans htk⟩, ⟨t, htk⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, htv⟩, rfl⟩
        · exact ⟨hgk, hls⟩
      · cases hgt : lastTrueOpt (γ_fn ω) t with
        | none =>
          refine Set.mem_iUnion₂.mpr
            ⟨Sum.inr (Sum.inr (Sum.inl (⟨s, hst.trans htk⟩, ⟨t, htk⟩))), ?_, ⟨hgk, hgt, hls⟩⟩
          simp only [idxSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            reduceCtorEq, false_or]
          exact Or.inr (Or.inl ⟨⟨⟨s, hst.trans htk⟩, ⟨t, htk⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst, Nat.lt_of_not_le htv⟩, rfl⟩)
        | some tPrev =>
          obtain ⟨htPrev_lt, hγ_tPrev, _⟩ := (lastTrueOpt_some_iff _ _ _).mp hgt
          have hst_prev : freqRunFrom net F m ⟨⟨0, hlen⟩, .uplink⟩
              (fun r j ↦ R.chS m j r ω) (fun r j ↦ R.chC m j r ω) tPrev = ⟨idx_i, .downlink⟩ := by
            have ht' := hγ_tPrev; simp only [γ_fn, persGamma_apply, decide_eq_true_eq] at ht'
            exact congrArg₂ PersistentFreqState.mk
              (Fin.ext ((nodup_plantList net F m).getElem_inj_iff.mp (ht'.1.trans hidx_i.symm)))
              ht'.2.1
          obtain ⟨sPrev₀, hsPrev₀, hβ_sPrev₀, _⟩ :=
            persDownlink_has_uplink net F m i him (fun r j ↦ R.chS m j r ω)
              (fun r j ↦ R.chC m j r ω) tPrev hst_prev
          have hβp_ne : ((Finset.range tPrev).filter fun r ↦ β_fn ω r = true).Nonempty :=
            ⟨sPrev₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsPrev₀, hβ_sPrev₀⟩⟩
          let sPrev := ((Finset.range tPrev).filter fun r ↦ β_fn ω r = true).max' hβp_ne
          have hlsp : lastTrueOpt (β_fn ω) tPrev = some sPrev :=
            lastTrueOpt_eq_some_max' (β_fn ω) hβp_ne
          obtain ⟨hsPrev_lt, _, _⟩ := (lastTrueOpt_some_iff _ _ _).mp hlsp
          have hs_gt_tPrev : tPrev < s := by
            by_contra hle
            have hle' : s ≤ tPrev := by omega
            obtain ⟨s', hs't, hβs', _, _, hstay_s'⟩ :=
              persDownlink_has_uplink net F m i him (fun r j ↦ R.chS m j r ω)
                (fun r j ↦ R.chC m j r ω) t hst_down
            have hs'_le : s' ≤ s := Finset.le_max' _ s'
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs't, hβs'⟩)
            have hs'_lt : s' < tPrev := by
              refine lt_of_le_of_ne (hs'_le.trans hle') fun heq ↦ ?_
              have hup := hβs'; rw [heq] at hup
              simp only [persBeta_apply, decide_eq_true_eq] at hup
              have ⟨_, h2, _⟩ := hup; rw [hst_prev] at h2; cases h2
            have hc_false := (hstay_s' tPrev hs'_lt htPrev_lt).2
            have hc_true : R.chC m i tPrev ω = true := by
              have hgp := hγ_tPrev
              simp only [γ_fn, persGamma_apply, decide_eq_true_eq] at hgp
              exact hgp.2.2
            rw [hc_false] at hc_true; cases hc_true
          refine Set.mem_iUnion₂.mpr ⟨Sum.inr (Sum.inr (Sum.inr
            ((⟨sPrev, hsPrev_lt.trans (htPrev_lt.trans htk)⟩, ⟨tPrev, htPrev_lt.trans htk⟩),
              (⟨s, hst.trans htk⟩, ⟨t, htk⟩)))), ?_, ⟨hgk, hgt, hlsp, hls⟩⟩
          simp only [idxSet, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
            reduceCtorEq, false_or]
          exact Or.inr (Or.inr ⟨_,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsPrev_lt, hs_gt_tPrev, hst,
              Nat.lt_of_not_le htv⟩, rfl⟩)
  have hint_cl := integrable_clPlant_dotProduct π R hInit xhat0 buf0 i k
  rw [integral_eq_sum_setIntegral_univ htag_null htag_disj huniv hint_cl]
  have hsum_split : ∑ a ∈ idxSet, ∫ ω in tag a, clPlant π R xhat0 buf0 i k ω ⬝ᵥ
        clPlant π R xhat0 buf0 i k ω ∂P =
      (∫ ω in E_none, clPlant π R xhat0 buf0 i k ω ⬝ᵥ clPlant π R xhat0 buf0 i k ω ∂P) +
      (∑ p ∈ S_reset, ∫ ω in E_reset p, clPlant π R xhat0 buf0 i k ω ⬝ᵥ
        clPlant π R xhat0 buf0 i k ω ∂P) +
      (∑ p ∈ S_first, ∫ ω in E_first p, clPlant π R xhat0 buf0 i k ω ⬝ᵥ
        clPlant π R xhat0 buf0 i k ω ∂P) +
      (∑ p ∈ S_two, ∫ ω in E_two p, clPlant π R xhat0 buf0 i k ω ⬝ᵥ
        clPlant π R xhat0 buf0 i k ω ∂P) := by
    have hdisj0 : Disjoint ({Sum.inl ()} : Finset
        (Unit ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ ((Fin k × Fin k) × (Fin k × Fin k))))
        (S_reset.image (fun p ↦ Sum.inr (Sum.inl p)) ∪
        (S_first.image (fun p ↦ Sum.inr (Sum.inr (Sum.inl p))) ∪
        S_two.image (fun p ↦ Sum.inr (Sum.inr (Sum.inr p))))) := by simp
    have hdisj1 : Disjoint (S_reset.image (fun p ↦ (Sum.inr (Sum.inl p) :
          Unit ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ ((Fin k × Fin k) × (Fin k × Fin k)))))
        (S_first.image (fun p ↦ Sum.inr (Sum.inr (Sum.inl p))) ∪
        S_two.image (fun p ↦ Sum.inr (Sum.inr (Sum.inr p)))) := by
      simp [Finset.disjoint_left]
    have hdisj2 : Disjoint (S_first.image (fun p ↦ (Sum.inr (Sum.inr (Sum.inl p)) :
          Unit ⊕ (Fin k × Fin k) ⊕ (Fin k × Fin k) ⊕ ((Fin k × Fin k) × (Fin k × Fin k)))))
        (S_two.image (fun p ↦ Sum.inr (Sum.inr (Sum.inr p)))) := by
      simp [Finset.disjoint_left]
    dsimp only [idxSet]
    rw [Finset.sum_union hdisj0, Finset.sum_singleton, Finset.sum_union hdisj1,
      Finset.sum_union hdisj2, Finset.sum_image (fun _ _ _ _ h ↦ by simpa using h),
      Finset.sum_image (fun _ _ _ _ h ↦ by simpa using h),
      Finset.sum_image (fun _ _ _ _ h ↦ by simpa using h)]
    ring
  rw [hsum_split]
  have hB₀ := pers_none_bound F hF m i him R xhat0 buf0 k r₁ hr₁_gt1 r₀2 r₀ hr₀2_gt1 hr₀_sq
    Wmax hWmax_ge1 W hW_le_max hnoHit_le Col hCol_pos hCol_le q rfl hq_nn hq_lt1
    E_none rfl (htag_fac (Sum.inl ()) (by simp [idxSet]))
    (htag_null (Sum.inl ()) (by simp [idxSet]))
  have hB₁ := pers_reset_sum_bound F hF m i him R xhat0 buf0 k r₁ hr₁_gt1 r₀2 r₀ hr₀_sq
    Wmax hWmax_ge1 W hW_le_max hW_target hnoHit_le ζe hζe_pos htr_e q rfl hq_nn hsum1 S_reset rfl
    (fun p hp ↦ htag_fac (Sum.inr (Sum.inl p)) (by
      simp only [idxSet, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl ⟨p, hp, rfl⟩)))
    (fun p hp ↦ htag_null (Sum.inr (Sum.inl p)) (by
      simp only [idxSet, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inl ⟨p, hp, rfl⟩)))
  have hB₂ := pers_first_wait_sum_bound F hF m i him R hInit xhat0 buf0 k r₁ hr₁_gt1 r₀2 r₀
    hr₀_ge1 hr₀_sq Wmax hWmax_ge1 W hW_le_max hnoHit_le Col hCol_pos hCol_le ζe hζe_pos htr_e Cw
    hCw_pos hCw_le CM hCM_nn hM_le q rfl hq_nn hq_lt1 S_first rfl
    (fun p hp ↦ htag_fac (Sum.inr (Sum.inr (Sum.inl p))) (by
      simp only [idxSet, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))))
    (fun p hp ↦ htag_null (Sum.inr (Sum.inr (Sum.inl p))) (by
      simp only [idxSet, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr (Or.inl ⟨p, hp, rfl⟩))))
  have hB₃ := pers_two_wait_sum_bound F hF m i him R xhat0 buf0 k r₁ hr₁_gt1 r₀2 r₀ hr₀_ge1 hr₀_sq
    Wmax hWmax_ge1 W hW_le_max hW_target hnoHit_le ζe hζe_pos htr_e Cw hCw_pos hCw_le
    CM hCM_nn hM_le q rfl hq_nn hsum2 S_two rfl
    (fun p hp ↦ htag_fac (Sum.inr (Sum.inr (Sum.inr p))) (by
      simp only [idxSet, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩))))
    (fun p hp ↦ htag_null (Sum.inr (Sum.inr (Sum.inr p))) (by
      simp only [idxSet, Finset.mem_union, Finset.mem_image]
      exact Or.inr (Or.inr (Or.inr ⟨p, hp, rfl⟩))))
  exact add_le_add (add_le_add (add_le_add hB₀ hB₁) hB₂) hB₃

/-- Any unstable-plant partition `F` with `blockRhoMax net (F m) * blockXiBarMax net m (F m) < 1`
on all nonempty blocks is mean-square stabilized by `persistentPolicy net F hF`. -/
theorem isMeanSquareStable_persistentPolicy {net : WncsNetwork}
    (F : Fin net.M → Finset (Fin net.N)) (hF : IsUnstablePartition net F)
    (hbound : ∀ m, (F m).Nonempty →
      blockRhoMax net (F m) * blockXiBarMax net m (F m) < 1)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P)
    (hInit : HasBoundedInitEnergy R)
    (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
    (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ) :
    IsMeanSquareStable (fun i ↦ (net.plants i).n) P
      (fun i k ω ↦ clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω) := by
  have := R.hProb
  rw [isMeanSquareStable_iff_exists_bound]
  intro i
  refine ⟨fun k ↦ integrable_clPlant_dotProduct _ R hInit xhat0 buf0 i k, ?_⟩
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ k : ℕ,
      ∫ ω, clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ⬝ᵥ
        clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ∂P ≤ C := by
    by_cases hi : i ∈ unstablePlants net
    · exact exists_bound_clPlant_unstable F hF hbound R hInit xhat0 buf0 hi
    · exact exists_bound_clPlant_stable F hF R hInit xhat0 buf0 hi
  have hC_nn : 0 ≤ C := (integral_nonneg fun ω ↦ dotProduct_self_star_nonneg _).trans (hC 0)
  refine ⟨C, fun K hK ↦ ?_⟩
  have hsum : ∑ k ∈ Finset.Icc 1 K,
      ∫ ω, clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ⬝ᵥ
        clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ∂P ≤
      (K : ℝ) * C := by
    calc ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ⬝ᵥ
            clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ∂P
        ≤ ∑ _k ∈ Finset.Icc 1 K, C := Finset.sum_le_sum fun k _ ↦ hC k
      _ = (K : ℝ) * C := by simp [Finset.sum_const, Nat.card_Icc]
  calc (K : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ⬝ᵥ
          clPlant (persistentPolicy net F hF).toCausalPolicy R xhat0 buf0 i k ω ∂P
      ≤ (K : ℝ)⁻¹ * ((K : ℝ) * C) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg K))
    _ = C := by
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_mul]

/-- **Theorem 1(a)** (Section III, Eq. (13), sufficiency): if `stabilityIndex net < 1`,
there exists a finite-state stationary deterministic policy (`persistentPolicy`) that mean-square
stabilizes `net` under every stochastic realization satisfying Assumption 1 and all initial
estimates and control buffers. -/
theorem stabilizability_sufficient {net : WncsNetwork} (hκ : stabilityIndex net < 1) :
    ∃ (S : Type) (_ : Fintype S) (π : StationaryDetPolicy net S),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P),
        HasBoundedInitEnergy R →
        ∀ (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
          (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ),
          IsMeanSquareStable (fun i ↦ (net.plants i).n) P
            (fun i k ω ↦ clPlant π.toCausalPolicy R xhat0 buf0 i k ω) := by
  obtain ⟨F, hF, hbound⟩ := (stabilityIndex_lt_one_iff net).mp hκ
  exact ⟨PersistentState net F, inferInstance, persistentPolicy net F hF,
    fun R hInit xhat0 buf0 ↦ isMeanSquareStable_persistentPolicy F hF hbound R hInit xhat0 buf0⟩

/-- Existential formulation of Theorem 1(a) matching `Manuscript.tex:395–399` (Eq. (13))
without exposing a `Fintype` witness. -/
theorem stabilizability_sufficient_exists {net : WncsNetwork} (hκ : stabilityIndex net < 1) :
    ∃ (S : Type) (π : StationaryDetPolicy net S),
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (R : WncsRealization net Ω P),
        HasBoundedInitEnergy R →
        ∀ (xhat0 : (i : Fin net.N) → Fin (net.plants i).n → ℝ)
          (buf0 : (i : Fin net.N) → Fin (net.plants i).v → Fin (net.plants i).m → ℝ),
          IsMeanSquareStable (fun i ↦ (net.plants i).n) P
            (fun i k ω ↦ clPlant π.toCausalPolicy R xhat0 buf0 i k ω) := by
  obtain ⟨S, _, π, hstab⟩ := stabilizability_sufficient hκ
  exact ⟨S, π, fun R hInit xhat0 buf0 ↦ hstab R hInit xhat0 buf0⟩

end Papers.arxiv_2109_12562
