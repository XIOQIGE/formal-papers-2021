module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghana Bande, Akshayaa Magesh, Venugopal
   V. Veeravalli, "Dynamic Spectrum Access using Stochastic Multi-User Bandits",
   arXiv:2101.04388 (v1), https://arxiv.org/abs/2101.04388. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2101_04388.AllocationPhase
public import Papers.arxiv_2101_04388.Concentration
public import Papers.arxiv_2101_04388.DecentralizedPolicy
public import Papers.arxiv_2101_04388.EpochSchedule
public import Papers.arxiv_2101_04388.RegretNonnegativity
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-!
# Static Expected System Regret Bounds (Section IV, Theorem 1)

This module proves end-to-end expected system regret upper bounds for the stochastic multi-user
bandit policy `decentralizedPolicyReward` (Algorithms 1–3) on a probability space $(\Omega, P)$,
together with logarithmic asymptotic order $O(\log T)$ and time-averaged sub-linearity
$\lim_{T \to \infty} \frac{1}{T}\mathbb{E}[R(T)] = 0$, from Section IV of Meghana Bande,
Akshayaa Magesh, and Venugopal V. Veeravalli, *Dynamic Spectrum Access using Stochastic Multi-User
Bandits* (`arXiv:2101.04388v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.04388».eq_kStar_of_unique_optimal_le_delta_min`: unique optimal configuration
  recovery when reward estimates are $\Delta$-accurate across all attainable occupancies
  $1 \le n \le \min(N, K)$.
* `Papers.«arxiv-2101.04388».theorem1_stochasticIntervalRegret_le_two_sided_logb2` and
  `Papers.«arxiv-2101.04388».theorem1_stochasticExpectedRegret_le_two_sided_logb2`: end-to-end
  Theorem 1 expected system regret upper bounds on arbitrary slot intervals $[t_0, t_0 + T)$ and
  $[0, T)$ under cumulative across-epoch estimation ($S_0 \ge T_0$), valid for all
  $T \in \mathbb{N}$ without callback hypotheses.
* `Papers.«arxiv-2101.04388».theorem1_stochasticExpectedRegret_le_logb2_of_shifted`: end-to-end
  Theorem 1 variant recovering the $\frac{2 K^2 M N}{e - 2}$ allocation series constant when
  $(1 + \ln 2) T_0 \le S_0$.
* `Papers.«arxiv-2101.04388».staticTotalRegretBoundLog2_isBigO_log`,
  `Papers.«arxiv-2101.04388».decentralizedPolicy_stochasticExpectedRegret_isBigO_log`,
  `Papers.«arxiv-2101.04388».tendsto_staticTotalRegretBoundTwoSidedLog2_div_atTop`, and
  `Papers.«arxiv-2101.04388».tendsto_decentralizedPolicy_regret_div_atTop_zero`: $O(\log T)$
  asymptotic order and end-to-end sub-linear expected regret.

## Source correspondence

* Section IV (`ref.tex`, `\label{sec:anal}`, `\label{regret}`, lines 165–190).

## Formalization notes

* In Section IV (`ref.tex`, lines 174 and 181–183), the $2^\ell$ allocation schedule implies a
  base-$2$ logarithm $\log_2 T$ (`completedEpochs_succ_le_logb_two`), and two-sided Hoeffding
  concentration with $S_0 \ge T_0$ yields allocation constant $\frac{4 K^2 M N}{e - 2}$
  (`theorem1_stochasticExpectedRegret_le_two_sided_logb2`), while $(1 + \ln 2) T_0 \le S_0$ yields
  $\frac{2 K^2 M N}{e - 2}$ (`theorem1_stochasticExpectedRegret_le_logb2_of_shifted`). See
  `StaticRegretCounterexample` for the companion natural-logarithm bandit counterexample.
-/

public section

namespace Papers.arxiv_2101_04388

open Filter MeasureTheory
open scoped Topology

/-! ### Attainable-Occupancy Optimal Recovery and Slot-Slice Bounds -/

/-- Optimal-configuration recovery requiring $\Delta$-accurate estimates only on occupancies
$1 \le n \le \min(N, K)$ attainable by $K$ users. -/
theorem eq_kStar_of_unique_optimal_le_delta_min {M N K : ℕ} {μ μHat : Fin M → ℕ → ℝ}
    {kStar kHat : Fin M → ℕ} {J2 δ : ℝ} (hK : K ≤ M * N)
    (hkStar : IsOptimalConfig K μ kStar)
    (hUnique : ∀ k : Fin M → ℕ, IsOptimalConfig K μ k → k = kStar)
    (hkHat : IsOptimalConfig K μHat kHat)
    (hμ_cap : ∀ m n, N + 1 ≤ n → μ m n = 0)
    (hμHat_cap : ∀ m n, N + 1 ≤ n → μHat m n = 0)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (hJ : J2 < systemReward μ kStar) (hδ : 0 ≤ δ)
    (hδ_le : δ ≤ rewardGapDelta M N (systemReward μ kStar) J2)
    (hEst : ∀ m : Fin M, ∀ n : ℕ, 1 ≤ n → n ≤ min N K → |μHat m n - μ m n| ≤ δ) :
    kHat = kStar := by
  let μHat' : Fin M → ℕ → ℝ := fun m n ↦
    if n ≤ N then (if n ≤ K then μHat m n else μ m n) else 0
  have hRewEq : ∀ {k : Fin M → ℕ}, IsFeasibleConfig K k →
      systemReward μHat' k = systemReward μHat k := by
    intro k hk
    rw [systemReward_def, systemReward_def]
    refine Finset.sum_congr rfl (fun m _ ↦ ?_)
    have hkK := hk.le_users m
    dsimp only [μHat']
    split_ifs with hN_le
    · rfl
    · rw [hμHat_cap m (k m) (by omega), mul_zero]
  have hkHat' : IsOptimalConfig K μHat' kHat := by
    rw [isOptimalConfig_iff]
    refine ⟨hkHat.isFeasibleConfig, fun k hk ↦ ?_⟩
    rw [hRewEq hk, hRewEq hkHat.isFeasibleConfig]
    exact hkHat.systemReward_le hk
  refine eq_kStar_of_unique_optimal_le_delta hK hkStar hUnique hkHat' hμ_cap
    (fun m n hn ↦ by
      dsimp only [μHat']
      exact ite_eq_right_iff.mpr (fun hle ↦ False.elim (by omega)))
    hGap hJ hδ hδ_le ?_
  intro m n hn1 hnN
  dsimp only [μHat']
  rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hnN))]
  split_ifs with hnK
  · exact hEst m n hn1 (le_min hnN hnK)
  · simpa using hδ

private lemma integrable_of_aemeasurable_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : AEMeasurable f P) (hBdd : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f P := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (hBdd ω).1]
  exact (hBdd ω).2

private lemma card_filter_estSlice_le (t₀ T estSlots m : ℕ) :
    ((Finset.Ico t₀ (t₀ + T)).filter (fun t ↦
      completedEpochs estSlots (t - t₀) = m ∧ (t - t₀) - epochOffset estSlots m < estSlots)).card ≤
      estSlots := by
  refine (Finset.card_le_card_of_injOn (fun t ↦ (t - t₀) - epochOffset estSlots m)
    (fun t ht ↦ Finset.mem_coe.mpr
      (Finset.mem_range.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2.2)) ?_).trans_eq
    (Finset.card_range estSlots)
  intro t₁ ht₁ t₂ ht₂ hEq
  dsimp only at hEq
  have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp ht₁)
  have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp ht₂)
  have ht₁_ge := (Finset.mem_Ico.mp h1.1).1
  have ht₂_ge := (Finset.mem_Ico.mp h2.1).1
  have hOff1 := (completedEpochs_eq_iff.mp h1.2.1).1
  have hOff2 := (completedEpochs_eq_iff.mp h2.2.1).1
  omega

private lemma card_filter_allocSlice_le (t₀ T estSlots m : ℕ) :
    ((Finset.Ico t₀ (t₀ + T)).filter (fun t ↦
      completedEpochs estSlots (t - t₀) = m ∧
        estSlots ≤ (t - t₀) - epochOffset estSlots m)).card ≤ 2 ^ (m + 1) := by
  refine (Finset.card_le_card_of_injOn (fun t ↦ (t - t₀) - (epochOffset estSlots m + estSlots))
    (fun t ht ↦ ?_) ?_).trans_eq (Finset.card_range (2 ^ (m + 1)))
  · rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht) with ⟨_, hm, _⟩
    have hlt := (completedEpochs_eq_iff.mp hm).2
    rw [epochOffset_succ] at hlt
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    dsimp only
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  · intro t₁ ht₁ t₂ ht₂ hEq
    dsimp only at hEq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht₁) with ⟨hI1, hm1, hge1⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp ht₂) with ⟨hI2, hm2, hge2⟩
    have := (Finset.mem_Ico.mp hI1).1
    have := (Finset.mem_Ico.mp hI2).1
    have := (completedEpochs_eq_iff.mp hm1).1
    have := (completedEpochs_eq_iff.mp hm2).1
    omega

/-! ### End-to-End Theorem 1 Regret Proofs -/

private lemma two_pow_mul_exp_neg_eq (ℓ : ℕ) :
    (2 : ℝ) ^ ℓ * Real.exp (-(ℓ : ℝ)) = (2 / Real.exp 1) ^ ℓ := by
  rw [div_pow, Real.exp_neg, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv]

private lemma interval_regret_core_bound
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K M N : ℕ} (S0 Tx t₀ T : ℕ)
    (hK_pos : 1 ≤ K) (hK : K ≤ M * N) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (hUnique : ∀ k : Fin M → ℕ, IsOptimalConfig K μ k → k = kStar)
    {J2 cTail : ℝ} (hcTail : 1 ≤ cTail) (hJ : J2 < systemReward μ kStar)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t ∈ Finset.Ico t₀ (t₀ + T), ∀ (j : Fin K) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n)
    (hTail : ∀ ℓ : ℕ, 1 ≤ ℓ →
      (∀ (j : Fin K) (m : Fin M) (n : Fin (min N K)) (s : ℕ), s < ℓ * S0 →
        policySampleSlot t₀ (activeEstSlots K M N S0)
          (userEstBlockIdx (M := M) (N := N) j m n).1 S0 s ∈ Finset.Ico t₀ (t₀ + T)) →
      ∀ (j : Fin K) (m : Fin M) (n : Fin (min N K)),
        P.real {ω | rewardGapDelta M N (systemReward μ kStar) J2 <
          |policyEmpiricalMean Y t₀ N S0 j ℓ ω m (n.1 + 1) - μ m (n.1 + 1)|} ≤
          cTail * Real.exp (-(ℓ : ℝ))) :
    stochasticIntervalRegret P μ kStar (Finset.Ico t₀ (t₀ + T))
        (decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0) ≤
      (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (S0 : ℝ) * Real.logb 2 (T : ℝ) +
        2 * cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2) := by
  set rPol := decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0
  set Δ := rewardGapDelta M N (systemReward μ kStar) J2
  have hΔ_pos : 0 < Δ := rewardGapDelta_pos (by omega) (by omega) hJ
  have he_sub_pos : 0 < Real.exp 1 - 2 := by have := Real.exp_one_gt_two; linarith
  have he_sub_lt_one : Real.exp 1 - 2 < 1 := by have := Real.exp_one_lt_d9; linarith
  have hr_nonneg : ∀ t ∈ Finset.Ico t₀ (t₀ + T), ∀ j : Fin K, 0 ≤ ∫ ω, rPol t j ω ∂P :=
    fun t _ j ↦ integral_nonneg (fun ω ↦ (decentralizedPolicyReward_mem_Icc Y hBdd
      t₀ S0 Tx hK hM hS0 t j ω).1)
  rcases T with _ | _ | T'
  · simp only [Nat.add_zero, Finset.Ico_self, stochasticIntervalRegret_empty, Nat.cast_zero,
      Real.logb_zero, mul_zero, zero_add]
    positivity
  · simp only [Nat.cast_one, Real.logb_one, mul_zero, zero_add]
    have hCard1 : (Finset.Ico t₀ (t₀ + 1)).card = 1 := by simp
    have h1 := stochasticIntervalRegret_le_card_mul_users P hμ hkStar
      (Finset.Ico t₀ (t₀ + 1)) rPol hr_nonneg
    rw [hCard1, Nat.cast_one, one_mul] at h1
    have hK1 : (1 : ℝ) ≤ (K : ℝ) := Nat.one_le_cast.mpr hK_pos
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hKsq : (K : ℝ) ≤ (K : ℝ) ^ 2 := by nlinarith
    have hMN : (2 : ℝ) ≤ (M : ℝ) * (N : ℝ) := by nlinarith
    have hcK : (K : ℝ) ≤ cTail * (K : ℝ) ^ 2 := by nlinarith
    have hNum : (K : ℝ) ≤ 2 * cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) := by
      have : 2 * (cTail * (K : ℝ) ^ 2) * 2 ≤ 2 * (cTail * (K : ℝ) ^ 2) * ((M : ℝ) * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hMN (by positivity)
      linarith
    have hDiv : 2 * cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) ≤
        2 * cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2) :=
      le_div_self (by positivity) he_sub_pos he_sub_lt_one.le
    exact h1.trans (hNum.trans hDiv)
  · set T := T' + 2
    have hT2 : 2 ≤ T := by omega
    set estSlots := activeEstSlots K M N S0
    have hEst2 : 2 ≤ estSlots := two_le_activeEstSlots hK_pos hM hN hS0
    set L := completedEpochs estSlots T
    have hL_log : ((L + 1 : ℕ) : ℝ) ≤ Real.logb 2 (T : ℝ) := by
      push_cast; exact completedEpochs_succ_le_logb_two hEst2 hT2
    let estSlice (m : ℕ) : Finset ℕ := (Finset.Ico t₀ (t₀ + T)).filter (fun t ↦
      completedEpochs estSlots (t - t₀) = m ∧ (t - t₀) - epochOffset estSlots m < estSlots)
    let allocSlice (m : ℕ) : Finset ℕ := (Finset.Ico t₀ (t₀ + T)).filter (fun t ↦
      completedEpochs estSlots (t - t₀) = m ∧ estSlots ≤ (t - t₀) - epochOffset estSlots m)
    have hBiUnion : Finset.Ico t₀ (t₀ + T) =
        (Finset.range (L + 1)).biUnion (fun m ↦ estSlice m ∪ allocSlice m) := by
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_union, estSlice, allocSlice,
        Finset.mem_filter]
      constructor
      · intro ht
        have ht_lt : t - t₀ < epochOffset estSlots (L + 1) := by
          have := (Finset.mem_Ico.mp ht).2
          have : T < epochOffset estSlots (L + 1) := lt_epochOffset_completedEpochs_succ estSlots T
          omega
        have hm_lt : completedEpochs estSlots (t - t₀) < L + 1 := by
          by_contra hge
          have hOff := (epochOffset_mono estSlots (Nat.le_of_not_lt hge)).trans
            (epochOffset_completedEpochs_le estSlots (t - t₀))
          omega
        refine ⟨completedEpochs estSlots (t - t₀), hm_lt, ?_⟩
        by_cases hv : (t - t₀) - epochOffset estSlots (completedEpochs estSlots (t - t₀)) <
            estSlots
        · exact Or.inl ⟨ht, rfl, hv⟩
        · exact Or.inr ⟨ht, rfl, Nat.le_of_not_lt hv⟩
      · rintro ⟨_, _, ⟨ht, _, _⟩ | ⟨ht, _, _⟩⟩ <;> exact ht
    have hPairDisj : ((Finset.range (L + 1) : Set ℕ)).PairwiseDisjoint
        (fun m ↦ estSlice m ∪ allocSlice m) := by
      intro m₁ _ m₂ _ hne
      change Disjoint (estSlice m₁ ∪ allocSlice m₁) (estSlice m₂ ∪ allocSlice m₂)
      rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      have hm1 : completedEpochs estSlots (t - t₀) = m₁ := by
        rcases Finset.mem_union.mp ht₁ with h | h <;> exact (Finset.mem_filter.mp h).2.1
      have hm2 : completedEpochs estSlots (t - t₀) = m₂ := by
        rcases Finset.mem_union.mp ht₂ with h | h <;> exact (Finset.mem_filter.mp h).2.1
      exact hne (hm1.symm.trans hm2)
    rw [hBiUnion, stochasticIntervalRegret_biUnion P μ kStar _ _ hPairDisj]
    have hSplitSlice : ∀ m ∈ Finset.range (L + 1),
        stochasticIntervalRegret P μ kStar (estSlice m ∪ allocSlice m) rPol =
          stochasticIntervalRegret P μ kStar (estSlice m) rPol +
            stochasticIntervalRegret P μ kStar (allocSlice m) rPol := by
      intro m _
      refine stochasticIntervalRegret_union P μ kStar ?_ rPol
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      have h1 := (Finset.mem_filter.mp ht1).2.2
      have h2 := (Finset.mem_filter.mp ht2).2.2
      omega
    rw [Finset.sum_congr rfl hSplitSlice, Finset.sum_add_distrib]
    have hEstTerm : ∀ m ∈ Finset.range (L + 1),
        stochasticIntervalRegret P μ kStar (estSlice m) rPol ≤
          (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (S0 : ℝ) := by
      intro m _
      have h1 := stochasticIntervalRegret_le_card_mul_users P hμ hkStar (estSlice m) rPol
        (fun t ht ↦ hr_nonneg t (Finset.mem_filter.mp ht).1)
      have hCard : ((estSlice m).card : ℝ) ≤ (K : ℝ) * (M : ℝ) * (N : ℝ) * (S0 : ℝ) := by
        have hc := (card_filter_estSlice_le t₀ T estSlots m).trans (activeEstSlots_le K M N S0)
        exact_mod_cast hc
      exact h1.trans ((mul_le_mul_of_nonneg_right hCard (Nat.cast_nonneg K)).trans_eq (by ring))
    have hEstTotal : ∑ m ∈ Finset.range (L + 1),
        stochasticIntervalRegret P μ kStar (estSlice m) rPol ≤
          (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (S0 : ℝ) * Real.logb 2 (T : ℝ) := by
      calc ∑ m ∈ Finset.range (L + 1), stochasticIntervalRegret P μ kStar (estSlice m) rPol
          ≤ ∑ _m ∈ Finset.range (L + 1), (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (S0 : ℝ) :=
            Finset.sum_le_sum hEstTerm
        _ = (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (S0 : ℝ) * ((L + 1 : ℕ) : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (S0 : ℝ) * Real.logb 2 (T : ℝ) :=
            mul_le_mul_of_nonneg_left hL_log (by positivity)
    have hAllocTerm : ∀ m ∈ Finset.range (L + 1),
        stochasticIntervalRegret P μ kStar (allocSlice m) rPol ≤
          cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (2 / Real.exp 1) ^ (m + 1) := by
      intro m _
      rcases (allocSlice m).eq_empty_or_nonempty with hEmpty | ⟨t_wit, ht_wit⟩
      · rw [hEmpty, stochasticIntervalRegret_empty]; positivity
      · rcases Finset.mem_filter.mp ht_wit with ⟨ht_wit_Ico, _, ht_wit_ge⟩
        have ht_wit_bounds := Finset.mem_Ico.mp ht_wit_Ico
        have hSamplesInIco : ∀ (j : Fin K) (ch : Fin M) (n : Fin (min N K)) (s : ℕ),
            s < (m + 1) * S0 →
              policySampleSlot t₀ estSlots (userEstBlockIdx (M := M) (N := N) j ch n).1 S0 s ∈
                Finset.Ico t₀ (t₀ + T) := by
          intro j ch n s hs
          rw [Finset.mem_Ico, policySampleSlot_def]
          have hdiv_le : s / S0 ≤ m :=
            Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hS0).mpr hs)
          have hOff_le : epochOffset estSlots (s / S0) ≤ epochOffset estSlots m :=
            epochOffset_mono estSlots hdiv_le
          have hBlkLt := (userEstBlockIdx (M := M) (N := N) j ch n).2
          have hmod : s % S0 < S0 := Nat.mod_lt s hS0
          have hInEst : (userEstBlockIdx (M := M) (N := N) j ch n).1 * S0 + s % S0 < estSlots := by
            have hle := Nat.mul_le_mul_right S0 (Nat.succ_le_of_lt hBlkLt)
            rw [← activeEstSlots_def] at hle
            change ((userEstBlockIdx (M := M) (N := N) j ch n).1 + 1) * S0 ≤ estSlots at hle
            rw [Nat.add_one_mul] at hle
            omega
          omega
        let μHatPad : Fin K → Fin M → Fin N → Ω → ℝ := fun j ch n ω ↦
          if n.1 + 1 ≤ K then
            policyEmpiricalMean Y t₀ N S0 j (m + 1) ω ch (n.1 + 1)
          else μ ch (n.1 + 1)
        let badEvent : Set Ω := {ω | ∃ j : Fin K, ∃ ch : Fin M, ∃ n : Fin N,
          Δ < |μHatPad j ch n ω - μ ch (n.1 + 1)|}
        have hBadProb : P.real badEvent ≤
            (K : ℝ) * (M : ℝ) * (N : ℝ) * (cTail * Real.exp (-((m + 1 : ℕ) : ℝ))) := by
          refine measureReal_exists_est_error_gt_le P μ μHatPad Δ _ (fun j ch n ↦ ?_)
          dsimp only [μHatPad]
          split_ifs with hnK
          · exact hTail (m + 1) (Nat.succ_pos m) hSamplesInIco j ch ⟨n.1, lt_min n.2 hnK⟩
          · rw [show {ω : Ω | Δ < |μ ch (n.1 + 1) - μ ch (n.1 + 1)|} = ∅ by
              ext ω; simp [not_lt.mpr hΔ_pos.le]]
            rw [measureReal_empty]; positivity
        let B' : Set Ω := toMeasurable P badEvent
        have hB'_meas : MeasurableSet B' := measurableSet_toMeasurable P badEvent
        have hB'_prob : P.real B' = P.real badEvent := by
          simp [B', Measure.real, measure_toMeasurable]
        have hSlotBound : ∀ t ∈ allocSlice m,
            systemReward μ kStar - ∑ j : Fin K, ∫ ω, rPol t j ω ∂P ≤ (K : ℝ) * P.real B' := by
          intro t ht
          rcases Finset.mem_filter.mp ht with ⟨htIco, hmEp, hv_ge⟩
          set v := (t - t₀) - epochOffset estSlots m
          let aStar : Fin K → Fin M :=
            roundRobinProfile (orderedActionProfile kStar hkStar.isFeasibleConfig.sum_eq)
              Tx (v - estSlots)
          have hOccStar : channelOccupancy aStar = kStar := by simp [aStar]
          have hOptEq : systemReward μ kStar =
              ∑ j : Fin K, ∫ ω, Y t j (aStar j) (kStar (aStar j)) ω ∂P := by
            rw [← hOccStar, ← sum_user_mean_reward_eq_systemReward]
            refine Finset.sum_congr rfl (fun j _ ↦ (hMean t htIco j (aStar j) _ ?_).symm)
            rw [channelOccupancy_def]
            exact Finset.card_pos.mpr ⟨j, by simp⟩
          rw [hOptEq, ← Finset.sum_sub_distrib]
          have hUserBound : ∀ j : Fin K,
              (∫ ω, Y t j (aStar j) (kStar (aStar j)) ω ∂P) - (∫ ω, rPol t j ω ∂P) ≤
                P.real B' := by
            intro j
            have hIntY := integrable_of_aemeasurable_mem_Icc
              (hMeas t j (aStar j) (kStar (aStar j))) (hBdd t j (aStar j) (kStar (aStar j)))
            have hIntR := integrable_of_aemeasurable_mem_Icc
              (aemeasurable_decentralizedPolicyReward Y hMeas t₀ S0 Tx hK hM hS0 t j)
              (decentralizedPolicyReward_mem_Icc Y hBdd t₀ S0 Tx hK hM hS0 t j)
            rw [← integral_sub hIntY hIntR, ← integral_indicator_one hB'_meas]
            refine integral_mono (hIntY.sub hIntR)
              ((integrable_const (1 : ℝ)).indicator hB'_meas) (fun ω ↦ ?_)
            by_cases hωB' : ω ∈ B'
            · rw [Set.indicator_of_mem hωB', Pi.one_apply]
              have hY1 := (hBdd t j (aStar j) (kStar (aStar j)) ω).2
              have hR0 := (decentralizedPolicyReward_mem_Icc Y hBdd t₀ S0 Tx hK hM hS0 t j ω).1
              linarith
            · rw [Set.indicator_of_notMem hωB']
              have hωNotBad : ω ∉ badEvent := fun hIn ↦ hωB' (subset_toMeasurable P badEvent hIn)
              have hAllK : ∀ j' : Fin K,
                  chooseOptimalConfig (N := N)
                    (policyEmpiricalMean Y t₀ N S0 j' (m + 1) ω) hK = kStar := by
                intro j'
                refine eq_kStar_of_unique_optimal_le_delta_min hK hkStar hUnique
                  (isOptimalConfig_chooseOptimalConfig (N := N) _ hK) hμ.eq_zero_of_ge
                  (fun ch n hn ↦ by
                    rw [policyEmpiricalMean_def]
                    exact dite_eq_right_iff.mpr (fun hc ↦ False.elim (by omega)))
                  hGap hJ hΔ_pos.le le_rfl (fun ch n hn1 hnMin ↦ ?_)
                by_contra hGt
                push Not at hGt
                apply hωNotBad
                refine ⟨j', ch, ⟨n - 1, by omega⟩, ?_⟩
                dsimp only [μHatPad]
                have hnK : (n - 1) + 1 ≤ K := by omega
                rw [ite_eq_left_iff.mpr (fun hnot ↦ False.elim (hnot hnK))]
                simpa [show n - 1 + 1 = n by omega] using hGt
              have hActEq : decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω = aStar := by
                ext j'
                rw [decentralizedPolicyAction_def]
                dsimp only
                split_ifs with hv_lt
                · exfalso
                  change (t - t₀) - epochOffset estSlots (completedEpochs estSlots (t - t₀)) <
                    estSlots at hv_lt
                  rw [hmEp] at hv_lt
                  omega
                · have h1 : completedEpochs (activeEstSlots K M N S0) (t - t₀) = m := hmEp
                  have h2 : chooseOptimalConfig (N := N)
                      (policyEmpiricalMean Y t₀ N S0 j'
                        (completedEpochs (activeEstSlots K M N S0) (t - t₀) + 1) ω) hK = kStar := by
                    rw [h1]; exact hAllK j'
                  have h3 : (t - t₀) - epochOffset (activeEstSlots K M N S0)
                        (completedEpochs (activeEstSlots K M N S0) (t - t₀)) -
                        activeEstSlots K M N S0 = v - estSlots := by
                    change (t - t₀) - epochOffset estSlots (completedEpochs estSlots (t - t₀)) -
                      estSlots = v - estSlots
                    rw [hmEp]
                  have hOrd : ∀ (k₁ : Fin M → ℕ) (hk₁ : ∑ ch : Fin M, k₁ ch = K),
                      k₁ = kStar → orderedActionProfile k₁ hk₁ =
                        orderedActionProfile kStar hkStar.isFeasibleConfig.sum_eq := by
                    rintro _ _ rfl; rfl
                  rw [hOrd _ _ h2, h3]
              have hR_eq : decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j ω =
                  Y t j (aStar j) (kStar (aStar j)) ω := by
                rw [decentralizedPolicyReward_def, hActEq]
                dsimp only
                rw [hOccStar]
              change Y t j (aStar j) (kStar (aStar j)) ω -
                decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j ω ≤ 0
              rw [hR_eq, sub_self]
          calc ∑ j : Fin K, ((∫ ω, Y t j (aStar j) (kStar (aStar j)) ω ∂P) -
                ∫ ω, rPol t j ω ∂P)
              ≤ ∑ _j : Fin K, P.real B' := Finset.sum_le_sum (fun j _ ↦ hUserBound j)
            _ = (K : ℝ) * P.real B' := by simp
        rw [stochasticIntervalRegret_eq_sum_sub]
        have hCardLe : ((allocSlice m).card : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast card_filter_allocSlice_le t₀ T estSlots m
        calc ∑ t ∈ allocSlice m, (systemReward μ kStar - ∑ j : Fin K, ∫ ω, rPol t j ω ∂P)
            ≤ ∑ _t ∈ allocSlice m, (K : ℝ) * P.real B' := Finset.sum_le_sum hSlotBound
          _ = ((allocSlice m).card : ℝ) * ((K : ℝ) * P.real badEvent) := by
              rw [Finset.sum_const, nsmul_eq_mul, hB'_prob]
          _ ≤ (2 : ℝ) ^ (m + 1) *
                ((K : ℝ) * ((K : ℝ) * (M : ℝ) * (N : ℝ) *
                  (cTail * Real.exp (-((m + 1 : ℕ) : ℝ))))) := by
              refine mul_le_mul hCardLe
                (mul_le_mul_of_nonneg_left hBadProb (Nat.cast_nonneg K))
                (mul_nonneg (Nat.cast_nonneg K) measureReal_nonneg) (by positivity)
          _ = cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) *
                ((2 : ℝ) ^ (m + 1) * Real.exp (-((m + 1 : ℕ) : ℝ))) := by ring
          _ = cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (2 / Real.exp 1) ^ (m + 1) := by
              rw [two_pow_mul_exp_neg_eq]
    have hAllocTotal : ∑ m ∈ Finset.range (L + 1),
        stochasticIntervalRegret P μ kStar (allocSlice m) rPol ≤
          2 * cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2) := by
      have hBij : ∑ m ∈ Finset.range (L + 1),
            cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (2 / Real.exp 1) ^ (m + 1) =
          cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) *
            ∑ ℓ ∈ Finset.Icc 1 (L + 1), (2 / Real.exp 1) ^ ℓ := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ ↦ m + 1)
          (fun m hm ↦ Finset.mem_Icc.mpr
            ⟨Nat.succ_pos m, Nat.succ_le_of_lt (Finset.mem_range.mp hm)⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun ℓ hℓ ↦ ⟨ℓ - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hℓ; omega),
            by have := (Finset.mem_Icc.mp hℓ).1; omega⟩)
          (fun _ _ ↦ rfl)
      calc ∑ m ∈ Finset.range (L + 1), stochasticIntervalRegret P μ kStar (allocSlice m) rPol
          ≤ ∑ m ∈ Finset.range (L + 1),
              cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (2 / Real.exp 1) ^ (m + 1) :=
            Finset.sum_le_sum hAllocTerm
        _ = cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) *
              ∑ ℓ ∈ Finset.Icc 1 (L + 1), (2 / Real.exp 1) ^ ℓ := hBij
        _ ≤ cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (2 / (Real.exp 1 - 2)) :=
            mul_le_mul_of_nonneg_left (sum_two_div_exp_one_pow_le (L + 1)) (by positivity)
        _ = 2 * cTail * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2) := by ring
    exact add_le_add hEstTotal hAllocTotal

private lemma policySampleSlot_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K M N : ℕ} (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (t₀ S0 : ℕ) (hS0 : 1 ≤ S0) (j : Fin K) (m : Fin M) (n : Fin (min N K)) :
    ProbabilityTheory.iIndepFun
      (fun s ω ↦ Y (policySampleSlot t₀ (activeEstSlots K M N S0)
        (userEstBlockIdx (M := M) (N := N) j m n).1 S0 s) j m (n.1 + 1) ω) P := by
  have hBlk : ((userEstBlockIdx (M := M) (N := N) j m n).1 + 1) * S0 ≤ activeEstSlots K M N S0 := by
    rw [activeEstSlots_def]
    exact Nat.mul_le_mul_right S0 (Nat.succ_le_of_lt (userEstBlockIdx j m n).2)
  have hInj := (policySampleSlot_strictMono (t₀ := t₀) hS0 hBlk).injective
  let nFinN : Fin N := ⟨n.1, n.2.trans_le (Nat.min_le_left N K)⟩
  exact (hIndep.precomp hInj).comp
    (fun _ (tbl : Fin K → Fin M → Fin N → ℝ) ↦ tbl j m nFinN) (fun _ ↦ by fun_prop)

/-- **End-to-end Theorem 1 on an arbitrary slot interval $[t_0, t_0 + T)$** (two-sided Hoeffding
concentration with cumulative across-epoch estimation): for all $T \in \mathbb{N}$ and any slot-wise
independent $[0, 1]$-valued reward environment `Y` with mean table $\mu$, executing
`decentralizedPolicyReward` starting at $t_0$ with per-block sample size $S_0 \ge T_0 =
\frac{1}{2\Delta^2}$ incurs expected system regret at most
`staticTotalRegretBoundTwoSidedLog2 K M N S0 T`. -/
theorem theorem1_stochasticIntervalRegret_le_two_sided_logb2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K M N : ℕ} (S0 Tx t₀ T : ℕ)
    (hK_pos : 1 ≤ K) (hK : K ≤ M * N) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (hUnique : ∀ k : Fin M → ℕ, IsOptimalConfig K μ k → k = kStar)
    {J2 : ℝ} (hJ : J2 < systemReward μ kStar)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (hSample : estimationSampleSize (rewardGapDelta M N (systemReward μ kStar) J2) ≤ (S0 : ℝ))
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t ∈ Finset.Ico t₀ (t₀ + T), ∀ (j : Fin K) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    stochasticIntervalRegret P μ kStar (Finset.Ico t₀ (t₀ + T))
        (decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0) ≤
      staticTotalRegretBoundTwoSidedLog2 K M N (S0 : ℝ) (T : ℝ) := by
  have hCore := interval_regret_core_bound P S0 Tx t₀ T hK_pos hK hM hN hS0 hμ hkStar hUnique
    (cTail := 2) (by norm_num) hJ hGap Y hMeas hBdd hMean (fun ℓ hℓ hInIco j m n ↦ ?_)
  · simpa [staticTotalRegretBoundTwoSidedLog2_def, mul_assoc] using (hCore.trans_eq (by ring))
  · have hnCond : 1 ≤ n.1 + 1 ∧ n.1 + 1 ≤ min N K := ⟨Nat.succ_pos _, Nat.succ_le_of_lt n.2⟩
    have hEmpEq : ∀ ω, policyEmpiricalMean Y t₀ N S0 j ℓ ω m (n.1 + 1) =
        empiricalMeanReward (fun s ω' ↦ Y (policySampleSlot t₀ (activeEstSlots K M N S0)
          (userEstBlockIdx (M := M) (N := N) j m n).1 S0 s) j m (n.1 + 1) ω') (ℓ * S0) ω := by
      intro ω; rw [policyEmpiricalMean_def]
      split_ifs
      have hnEq : (⟨n.1 + 1 - 1, by omega⟩ : Fin (min N K)) = n := by ext; simp
      dsimp only; rw [hnEq]
    simp_rw [hEmpEq]
    exact lemma1_two_sided_cumulative_epoch_tail_bound P (Nat.mul_pos hℓ hS0)
      (rewardGapDelta_pos (by omega) (by omega) hJ)
      (by push_cast; exact mul_le_mul_of_nonneg_left hSample (Nat.cast_nonneg ℓ))
      (policySampleSlot_iIndepFun Y hIndep t₀ S0 hS0 j m n)
      (fun s _ ↦ hMeas _ j m (n.1 + 1))
      (fun s _ ↦ Filter.Eventually.of_forall (hBdd _ j m (n.1 + 1)))
      (fun s hs ↦ hMean _ (hInIco j m n s hs) j m (n.1 + 1) (Nat.succ_pos _))

/-- **End-to-end Theorem 1 over horizon $T$ starting at $t_0 = 0$** (two-sided Hoeffding
concentration): `stochasticExpectedRegret` of `decentralizedPolicyReward` is bounded above by
`staticTotalRegretBoundTwoSidedLog2 K M N S0 T` for every $T \in \mathbb{N}$. -/
theorem theorem1_stochasticExpectedRegret_le_two_sided_logb2
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K M N : ℕ} (S0 Tx T : ℕ)
    (hK_pos : 1 ≤ K) (hK : K ≤ M * N) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (hUnique : ∀ k : Fin M → ℕ, IsOptimalConfig K μ k → k = kStar)
    {J2 : ℝ} (hJ : J2 < systemReward μ kStar)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (hSample : estimationSampleSize (rewardGapDelta M N (systemReward μ kStar) J2) ≤ (S0 : ℝ))
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t < T, ∀ (j : Fin K) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    stochasticExpectedRegret P μ kStar T
        (decentralizedPolicyReward Y 0 N S0 Tx hK hM hS0) ≤
      staticTotalRegretBoundTwoSidedLog2 K M N (S0 : ℝ) (T : ℝ) := by
  have h := theorem1_stochasticIntervalRegret_le_two_sided_logb2 P S0 Tx 0 T hK_pos hK hM hN hS0
    hμ hkStar hUnique hJ hGap hSample Y hIndep hMeas hBdd
    (fun t ht ↦ hMean t (by simpa using ht))
  rw [zero_add, Nat.Ico_zero_eq_range, stochasticIntervalRegret_def, Finset.card_range,
    ← stochasticExpectedRegret_def] at h
  exact h

/-- **Shifted-budget variant of end-to-end Theorem 1** recovering the $\frac{2 K^2 M N}{e - 2}$
allocation constant via `lemma1_two_sided_shifted_epoch_tail_bound` when $(1 + \ln 2) T_0 \le
S_0$. -/
theorem theorem1_stochasticExpectedRegret_le_logb2_of_shifted
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K M N : ℕ} (S0 Tx T : ℕ)
    (hK_pos : 1 ≤ K) (hK : K ≤ M * N) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (hUnique : ∀ k : Fin M → ℕ, IsOptimalConfig K μ k → k = kStar)
    {J2 : ℝ} (hJ : J2 < systemReward μ kStar)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (hSample : (1 + Real.log 2) *
      estimationSampleSize (rewardGapDelta M N (systemReward μ kStar) J2) ≤ (S0 : ℝ))
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t < T, ∀ (j : Fin K) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    stochasticExpectedRegret P μ kStar T
        (decentralizedPolicyReward Y 0 N S0 Tx hK hM hS0) ≤
      (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * (S0 : ℝ) * Real.logb 2 (T : ℝ) +
        2 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2) := by
  have hCore := interval_regret_core_bound P S0 Tx 0 T hK_pos hK hM hN hS0 hμ hkStar hUnique
    (cTail := 1) le_rfl hJ hGap Y hMeas hBdd
    (fun t ht ↦ hMean t (by simpa using ht)) (fun ℓ hℓ hInIco j m n ↦ ?_)
  · rw [zero_add, Nat.Ico_zero_eq_range, stochasticIntervalRegret_def, Finset.card_range,
      ← stochasticExpectedRegret_def, mul_one] at hCore
    exact hCore
  · have hnCond : 1 ≤ n.1 + 1 ∧ n.1 + 1 ≤ min N K := ⟨Nat.succ_pos _, Nat.succ_le_of_lt n.2⟩
    have hEmpEq : ∀ ω, policyEmpiricalMean Y 0 N S0 j ℓ ω m (n.1 + 1) =
        empiricalMeanReward (fun s ω' ↦ Y (policySampleSlot 0 (activeEstSlots K M N S0)
          (userEstBlockIdx (M := M) (N := N) j m n).1 S0 s) j m (n.1 + 1) ω') (ℓ * S0) ω := by
      intro ω; rw [policyEmpiricalMean_def]
      split_ifs
      have hnEq : (⟨n.1 + 1 - 1, by omega⟩ : Fin (min N K)) = n := by ext; simp
      dsimp only; rw [hnEq]
    simp_rw [hEmpEq]
    rw [one_mul]
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := Nat.one_le_cast.mpr hℓ
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hT0_nonneg := estimationSampleSize_nonneg
      (rewardGapDelta M N (systemReward μ kStar) J2)
    have hShifted : ((ℓ : ℝ) + Real.log 2) *
        estimationSampleSize (rewardGapDelta M N (systemReward μ kStar) J2) ≤
        ((ℓ * S0 : ℕ) : ℝ) := by
      push_cast
      calc ((ℓ : ℝ) + Real.log 2) *
            estimationSampleSize (rewardGapDelta M N (systemReward μ kStar) J2)
          ≤ ((ℓ : ℝ) * (1 + Real.log 2)) *
            estimationSampleSize (rewardGapDelta M N (systemReward μ kStar) J2) :=
            mul_le_mul_of_nonneg_right (by nlinarith) hT0_nonneg
        _ = (ℓ : ℝ) * ((1 + Real.log 2) *
            estimationSampleSize (rewardGapDelta M N (systemReward μ kStar) J2)) := by ring
        _ ≤ (ℓ : ℝ) * (S0 : ℝ) := mul_le_mul_of_nonneg_left hSample (Nat.cast_nonneg ℓ)
    exact lemma1_two_sided_shifted_epoch_tail_bound P (Nat.mul_pos hℓ hS0)
      (rewardGapDelta_pos (by omega) (by omega) hJ) hShifted
      (policySampleSlot_iIndepFun Y hIndep 0 S0 hS0 j m n)
      (fun s _ ↦ hMeas _ j m (n.1 + 1))
      (fun s _ ↦ Filter.Eventually.of_forall (hBdd _ j m (n.1 + 1)))
      (fun s hs ↦ hMean _ (by simpa using hInIco j m n s hs) j m (n.1 + 1) (Nat.succ_pos _))

/-! ### Logarithmic Asymptotics $O(\log T)$ and Sub-Linearity -/

/-- **Logarithmic asymptotic order $O(\log T)$** of `staticTotalRegretBoundLog2`. -/
theorem staticTotalRegretBoundLog2_isBigO_log (K M N : ℕ) (Δ : ℝ) :
    staticTotalRegretBoundLog2 K M N Δ =O[atTop] Real.log := by
  set A : ℝ := (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (2 * Δ ^ 2) / Real.log 2
  set B : ℝ := 2 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2)
  refine Asymptotics.IsBigO.of_bound (|A| + |B|) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have hlog1 : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) hT
  have hlog0 : 0 ≤ Real.log T := zero_le_one.trans hlog1
  rw [staticTotalRegretBoundLog2_def, Real.logb, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hlog0, show (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (2 * Δ ^ 2) *
      (Real.log T / Real.log 2) + B = A * Real.log T + B by dsimp [A]; ring]
  calc |A * Real.log T + B| ≤ |A| * Real.log T + |B| * 1 := by
        simpa [abs_mul, abs_of_nonneg hlog0] using abs_add_le (A * Real.log T) B
    _ ≤ |A| * Real.log T + |B| * Real.log T :=
        add_le_add_right (mul_le_mul_of_nonneg_left hlog1 (abs_nonneg B)) _
    _ = (|A| + |B|) * Real.log T := by ring

/-- **Logarithmic asymptotic order $O(\log T)$** of `staticTotalRegretBoundTwoSidedLog2`. -/
theorem staticTotalRegretBoundTwoSidedLog2_isBigO_log (K M N : ℕ) (S0 : ℝ) :
    staticTotalRegretBoundTwoSidedLog2 K M N S0 =O[atTop] Real.log := by
  set A : ℝ := (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * S0 / Real.log 2
  set B : ℝ := 4 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2)
  refine Asymptotics.IsBigO.of_bound (|A| + |B|) ?_
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have hlog1 : 1 ≤ Real.log T := by simpa using Real.log_le_log (Real.exp_pos 1) hT
  have hlog0 : 0 ≤ Real.log T := zero_le_one.trans hlog1
  rw [staticTotalRegretBoundTwoSidedLog2_def, Real.logb, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hlog0, show (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * S0 *
      (Real.log T / Real.log 2) + B = A * Real.log T + B by dsimp [A]; ring]
  calc |A * Real.log T + B| ≤ |A| * Real.log T + |B| * 1 := by
        simpa [abs_mul, abs_of_nonneg hlog0] using abs_add_le (A * Real.log T) B
    _ ≤ |A| * Real.log T + |B| * Real.log T :=
        add_le_add_right (mul_le_mul_of_nonneg_left hlog1 (abs_nonneg B)) _
    _ = (|A| + |B|) * Real.log T := by ring

/-- **Sub-linearity of `staticTotalRegretBoundTwoSidedLog2`**:
$\lim_{T \to \infty} \mathrm{staticTotalRegretBoundTwoSidedLog2}(K, M, N, S_0, T) / T = 0$. -/
theorem tendsto_staticTotalRegretBoundTwoSidedLog2_div_atTop (K M N : ℕ) (S0 : ℝ) :
    Tendsto (fun T : ℝ ↦ staticTotalRegretBoundTwoSidedLog2 K M N S0 T / T) atTop (𝓝 0) := by
  set A : ℝ := (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) * S0 / Real.log 2
  set B : ℝ := 4 * (K : ℝ) ^ 2 * (M : ℝ) * (N : ℝ) / (Real.exp 1 - 2)
  have hLogDiv : Tendsto (fun T : ℝ ↦ Real.log T / T) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hComb := (hLogDiv.const_mul A).add (tendsto_inv_atTop_zero.const_mul B)
  simp only [mul_zero, add_zero] at hComb
  refine hComb.congr (fun T ↦ ?_)
  rw [staticTotalRegretBoundTwoSidedLog2_def, Real.logb]; dsimp [A, B]; ring

/-- **End-to-end logarithmic asymptotic order $O(\log T)$** for the actual expected system regret
`stochasticExpectedRegret` of `decentralizedPolicyReward` over integer horizons $T \to \infty$. -/
theorem decentralizedPolicy_stochasticExpectedRegret_isBigO_log
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K M N : ℕ} (S0 Tx : ℕ)
    (hK_pos : 1 ≤ K) (hK : K ≤ M * N) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (hUnique : ∀ k : Fin M → ℕ, IsOptimalConfig K μ k → k = kStar)
    {J2 : ℝ} (hJ : J2 < systemReward μ kStar)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (hSample : estimationSampleSize (rewardGapDelta M N (systemReward μ kStar) J2) ≤ (S0 : ℝ))
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ (t : ℕ) (j : Fin K) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    (fun T : ℕ ↦ stochasticExpectedRegret P μ kStar T
      (decentralizedPolicyReward Y 0 N S0 Tx hK hM hS0)) =O[atTop]
      (fun T : ℕ ↦ Real.log (T : ℝ)) := by
  have hBoundO : (fun T : ℕ ↦ staticTotalRegretBoundTwoSidedLog2 K M N (S0 : ℝ) (T : ℝ)) =O[atTop]
      (fun T : ℕ ↦ Real.log (T : ℝ)) :=
    (staticTotalRegretBoundTwoSidedLog2_isBigO_log K M N (S0 : ℝ)).comp_tendsto
      tendsto_natCast_atTop_atTop
  refine Asymptotics.IsBigO.trans ?_ hBoundO
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hNonneg : 0 ≤ stochasticExpectedRegret P μ kStar T
      (decentralizedPolicyReward Y 0 N S0 Tx hK hM hS0) :=
    stochasticExpectedRegret_decentralizedPolicyReward_nonneg P S0 Tx T hK hM hS0 hμ hkStar
      Y hIndep hMeas hBdd (fun t _ ↦ hMean t)
  have hLe : stochasticExpectedRegret P μ kStar T
      (decentralizedPolicyReward Y 0 N S0 Tx hK hM hS0) ≤
    staticTotalRegretBoundTwoSidedLog2 K M N (S0 : ℝ) (T : ℝ) :=
    theorem1_stochasticExpectedRegret_le_two_sided_logb2 P S0 Tx T hK_pos hK hM hN hS0
      hμ hkStar hUnique hJ hGap hSample Y hIndep hMeas hBdd (fun t _ ↦ hMean t)
  rw [Real.norm_of_nonneg hNonneg, Real.norm_of_nonneg (hNonneg.trans hLe), one_mul]
  exact hLe

/-- **End-to-end sub-linear expected regret** $\lim_{T \to \infty}
\frac{1}{T} \mathbb{E}[R(T)] = 0$ for `decentralizedPolicyReward` over integer horizons
$T \to \infty$. -/
theorem tendsto_decentralizedPolicy_regret_div_atTop_zero
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K M N : ℕ} (S0 Tx : ℕ)
    (hK_pos : 1 ≤ K) (hK : K ≤ M * N) (hM : 2 ≤ M) (hN : 1 ≤ N) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (hUnique : ∀ k : Fin M → ℕ, IsOptimalConfig K μ k → k = kStar)
    {J2 : ℝ} (hJ : J2 < systemReward μ kStar)
    (hGap : ∀ k : Fin M → ℕ, IsFeasibleConfig K k → ¬IsOptimalConfig K μ k →
      systemReward μ k ≤ J2)
    (hSample : estimationSampleSize (rewardGapDelta M N (systemReward μ kStar) J2) ≤ (S0 : ℝ))
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun t ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ Y t j m (n.1 + 1) ω) P)
    (hMeas : ∀ t' j' m' n', AEMeasurable (Y t' j' m' n') P)
    (hBdd : ∀ t' j' m' n' ω', Y t' j' m' n' ω' ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ (t : ℕ) (j : Fin K) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    Tendsto (fun T : ℕ ↦ stochasticExpectedRegret P μ kStar T
      (decentralizedPolicyReward Y 0 N S0 Tx hK hM hS0) / (T : ℝ)) atTop (𝓝 0) := by
  have hUpper : Tendsto (fun T : ℕ ↦
      staticTotalRegretBoundTwoSidedLog2 K M N (S0 : ℝ) (T : ℝ) / (T : ℝ)) atTop (𝓝 0) :=
    (tendsto_staticTotalRegretBoundTwoSidedLog2_div_atTop K M N (S0 : ℝ)).comp
      tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Filter.Eventually.of_forall (fun T ↦ div_nonneg
      (stochasticExpectedRegret_decentralizedPolicyReward_nonneg P S0 Tx T hK hM hS0 hμ hkStar
        Y hIndep hMeas hBdd (fun t _ ↦ hMean t)) (Nat.cast_nonneg T))) ?_
  filter_upwards [eventually_gt_atTop 0] with T _
  exact div_le_div_of_nonneg_right
    (theorem1_stochasticExpectedRegret_le_two_sided_logb2 P S0 Tx T hK_pos hK hM hN hS0
      hμ hkStar hUnique hJ hGap hSample Y hIndep hMeas hBdd (fun t _ ↦ hMean t))
    (Nat.cast_nonneg T)

end Papers.arxiv_2101_04388
