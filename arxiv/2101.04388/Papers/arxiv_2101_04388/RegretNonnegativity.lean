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

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2101_04388.Concentration
public import Papers.arxiv_2101_04388.DecentralizedPolicy
public import Papers.arxiv_2101_04388.EpochSchedule
public import Papers.arxiv_2101_04388.SystemModel
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Expected System Regret Non-Negativity for Causal Decentralized Policies

This module establishes that under an independent bandit reward process `Y` whose channel mean
rewards satisfy `IsChannelMeanReward N μ` and optimal configuration `IsOptimalConfig K μ kStar`,
the per-slot and cumulative expected system regrets of `decentralizedPolicyReward` are genuinely
non-negative (`0 ≤ stochasticIntervalRegret` and `0 ≤ stochasticExpectedRegret`).

At any time slot $t \ge t_0$, `decentralizedPolicyAction` depends only on estimation observations
from strictly earlier slots $s < t$, so its action-profile indicator is independent of the current
slot's active reward vector $Y_t$ (`1 ≤ n ≤ N`), while overloaded channels (`N + 1 ≤ n`) have
almost-surely zero reward. Conditioning on the realized action profile `a : Fin K → Fin M` bounds
each slot's expected total user reward by `systemReward μ kStar`.

## Main declarations

* `Papers.«arxiv-2101.04388».sum_integral_decentralizedPolicyReward_le_systemReward`: per-slot
  expected reward bound $\sum_j \mathbb{E}[r_{t, j}] \le J_1$ for $t \ge t_0$.
* `Papers.«arxiv-2101.04388».stochasticIntervalRegret_decentralizedPolicyReward_nonneg`:
  non-negativity $0 \le \mathrm{stochasticIntervalRegret}$ over any $S \subseteq [t_0, \infty)$.
* `Papers.«arxiv-2101.04388».stochasticExpectedRegret_decentralizedPolicyReward_nonneg`:
  non-negativity $0 \le \mathrm{stochasticExpectedRegret}$ for `decentralizedPolicyReward` started
  at $t_0 = 0$.

## Source correspondence

* Section II (`ref.tex`, eq. (1), lines 92–95) and Section III–IV (`ref.tex`, Algorithms 1–3,
  lines 108–190).
-/

public section

namespace Papers.arxiv_2101_04388

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private lemma integrable_of_aemeasurable_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : AEMeasurable f P) (hBdd : ∀ ω, f ω ∈ Set.Icc (0 : ℝ) 1) :
    Integrable f P := by
  refine (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun ω ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (hBdd ω).1]
  exact (hBdd ω).2

private lemma integrable_finset_sum_apply
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ S, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, f i ω) P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma integral_finset_sum_apply
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} (S : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ S, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ S, f i ω ∂P = ∑ i ∈ S, ∫ ω, f i ω ∂P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum_apply s f (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hEq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hEq, integral_add ha_int hs_int, Finset.sum_insert ha,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma policySampleSlot_lt_of_allocation
    {t₀ K M N S0 t : ℕ} (hS0 : 1 ≤ S0) (ht₀ : t₀ ≤ t)
    (hv : ¬(t - t₀ - epochOffset (activeEstSlots K M N S0)
      (completedEpochs (activeEstSlots K M N S0) (t - t₀)) < activeEstSlots K M N S0))
    (j : Fin K) (m : Fin M) (nFin : Fin (min N K))
    (s : ℕ) (hs : s < (completedEpochs (activeEstSlots K M N S0) (t - t₀) + 1) * S0) :
    policySampleSlot t₀ (activeEstSlots K M N S0)
      (userEstBlockIdx (M := M) (N := N) j m nFin).1 S0 s < t := by
  set estSlots := activeEstSlots K M N S0
  set u := t - t₀
  set mEp := completedEpochs estSlots u
  set blk := (userEstBlockIdx (M := M) (N := N) j m nFin).1
  have hdiv_le : s / S0 ≤ mEp :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hS0).mpr hs)
  have hOff_le : epochOffset estSlots (s / S0) ≤ epochOffset estSlots mEp :=
    epochOffset_mono estSlots hdiv_le
  have hmod : s % S0 < S0 := Nat.mod_lt s hS0
  have hblk_lt : blk < (activeEstBlocks K M N).length :=
    (userEstBlockIdx (M := M) (N := N) j m nFin).2
  have hInEst : blk * S0 + s % S0 < estSlots := by
    have h1 : (blk + 1) * S0 ≤ estSlots := by
      rw [show estSlots = (activeEstBlocks K M N).length * S0 from activeEstSlots_def K M N S0]
      exact Nat.mul_le_mul_right S0 (Nat.succ_le_of_lt hblk_lt)
    have h2 : (blk + 1) * S0 = blk * S0 + S0 := Nat.succ_mul blk S0
    omega
  have hu_ge : epochOffset estSlots mEp + estSlots ≤ u := by
    have hOff_u : epochOffset estSlots mEp ≤ u := epochOffset_completedEpochs_le estSlots u
    omega
  rw [policySampleSlot_def]
  omega

private lemma decentralizedPolicyAction_historyFactor
    {Ω₁ Ω₂ : Type*} {K M N : ℕ}
    (Y₁ : ℕ → Fin K → Fin M → ℕ → Ω₁ → ℝ)
    (Y₂ : ℕ → Fin K → Fin M → ℕ → Ω₂ → ℝ)
    (t₀ S0 Tx : ℕ) (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    {t : ℕ} (ht₀ : t₀ ≤ t) {ω₁ : Ω₁} {ω₂ : Ω₂}
    (hHist : ∀ (s : ℕ) (j : Fin K) (m : Fin M) (n : Fin N),
      s < t → Y₁ s j m (n.1 + 1) ω₁ = Y₂ s j m (n.1 + 1) ω₂) :
    decentralizedPolicyAction Y₁ t₀ N S0 Tx hK hM hS0 t ω₁ =
      decentralizedPolicyAction Y₂ t₀ N S0 Tx hK hM hS0 t ω₂ := by
  ext j
  rw [decentralizedPolicyAction_def, decentralizedPolicyAction_def]
  dsimp only
  split_ifs with hv
  · rfl
  · have hEmpEq : policyEmpiricalMean Y₁ t₀ N S0 j
        (completedEpochs (activeEstSlots K M N S0) (t - t₀) + 1) ω₁ =
      policyEmpiricalMean Y₂ t₀ N S0 j
        (completedEpochs (activeEstSlots K M N S0) (t - t₀) + 1) ω₂ := by
      ext m n
      rw [policyEmpiricalMean_def, policyEmpiricalMean_def]
      split_ifs with hn
      · rw [empiricalMeanReward_def, empiricalMeanReward_def]
        congr 1
        refine Finset.sum_congr rfl (fun s hs ↦ ?_)
        have hlt := policySampleSlot_lt_of_allocation hS0 ht₀ hv j m ⟨n - 1, by omega⟩ s
          (Finset.mem_range.mp hs)
        have hnN : n - 1 < N := by have := hn.2.trans (Nat.min_le_left N K); omega
        simpa [Nat.sub_add_cancel hn.1] using hHist _ j m ⟨n - 1, hnN⟩ hlt
      · rfl
    rw [hEmpEq]

/-- **Per-slot expected reward upper bound** $\sum_{j=1}^K \mathbb{E}[r_{t, j}] \le J_1$:
for any slot $t \ge t_0$, the expected total user reward collected by `decentralizedPolicyReward`
never exceeds the optimal feasible system reward `systemReward μ kStar`. -/
theorem sum_integral_decentralizedPolicyReward_le_systemReward
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K M N : ℕ} (t₀ S0 Tx : ℕ)
    (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun s ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ Y s j m (n.1 + 1) ω) P)
    (hMeas : ∀ s j m n, AEMeasurable (Y s j m n) P)
    (hBdd : ∀ s j m n ω, Y s j m n ω ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (ht₀ : t₀ ≤ t)
    (hMean_t : ∀ (j : Fin K) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    ∑ j : Fin K, ∫ ω, decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j ω ∂P ≤
      systemReward μ kStar := by
  classical
  let Y' : ℕ → Fin K → Fin M → ℕ → Ω → ℝ := fun s j m n ↦
    if 1 ≤ n ∧ n ≤ N then (hMeas s j m n).mk (Y s j m n) else Y s j m n
  have hMeasY' : ∀ (s : ℕ) (j : Fin K) (m : Fin M) (n : ℕ),
      1 ≤ n → n ≤ N → Measurable (Y' s j m n) := by
    intro s j m n hn1 hnN
    have hc : 1 ≤ n ∧ n ≤ N := ⟨hn1, hnN⟩
    simpa [Y', hc] using (hMeas s j m n).measurable_mk
  have haeY' : ∀ (s : ℕ) (j : Fin K) (m : Fin M) (n : Fin N),
      (fun ω ↦ Y s j m (n.1 + 1) ω) =ᵐ[P] (fun ω ↦ Y' s j m (n.1 + 1) ω) := by
    intro s j m n
    have hc : 1 ≤ n.1 + 1 ∧ n.1 + 1 ≤ N := ⟨Nat.succ_pos _, Nat.succ_le_of_lt n.2⟩
    simpa [Y', hc] using (hMeas s j m (n.1 + 1)).ae_eq_mk
  let F' : ℕ → Ω → Fin K → Fin M → Fin N → ℝ :=
    fun s ω j m n ↦ Y' s j m (n.1 + 1) ω
  have hF'_meas : ∀ s, Measurable (F' s) := fun s ↦
    Measurable.of_eval (fun j : Fin K ↦ Measurable.of_eval (fun m : Fin M ↦
      Measurable.of_eval (fun n : Fin N ↦
        hMeasY' s j m (n.1 + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt n.2))))
  have hIndep' : ProbabilityTheory.iIndepFun F' P := by
    refine (ProbabilityTheory.iIndepFun_congr ?_).mp hIndep
    intro s
    have hAll : ∀ᵐ ω ∂P, ∀ (j : Fin K) (m : Fin M) (n : Fin N),
        Y s j m (n.1 + 1) ω = Y' s j m (n.1 + 1) ω := by
      rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro m; rw [ae_all_iff]; exact haeY' s j m
    filter_upwards [hAll] with ω hω
    ext j m n
    exact hω j m n
  let Hist := Finset.range t → Fin K → Fin M → Fin N → ℝ
  let extendHist : ℕ → Fin K → Fin M → ℕ → Hist → ℝ :=
    fun s j m n h ↦
      if hs : s < t then
        if hn : 1 ≤ n ∧ n ≤ N then h ⟨s, Finset.mem_range.mpr hs⟩ j m ⟨n - 1, by omega⟩
        else 0
      else 0
  let φ : Hist → Fin K → Fin M :=
    fun h ↦ decentralizedPolicyAction extendHist t₀ N S0 Tx hK hM hS0 t h
  let gHist : Ω → Hist := fun ω i ↦ F' i.1 ω
  have hgHist_meas : Measurable gHist :=
    Measurable.of_eval (fun i : Finset.range t ↦ hF'_meas i.1)
  have hExtendMeas : ∀ s' j' m' n', AEMeasurable (extendHist s' j' m' n') (P.map gHist) := by
    intro s' j' m' n'
    by_cases hs : s' < t
    · by_cases hn : 1 ≤ n' ∧ n' ≤ N
      · have hEq : extendHist s' j' m' n' =
            fun h : Hist ↦ h ⟨s', Finset.mem_range.mpr hs⟩ j' m' ⟨n' - 1, by omega⟩ := by
          ext h; simp [extendHist, hs, hn]
        rw [hEq]
        exact ((measurable_pi_apply _).comp
          ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp
            (measurable_pi_apply _)))).aemeasurable
      · have hEq : extendHist s' j' m' n' = fun _ ↦ 0 := by ext h; simp [extendHist, hs, hn]
        rw [hEq]; exact aemeasurable_const
    · have hEq : extendHist s' j' m' n' = fun _ ↦ 0 := by ext h; simp [extendHist, hs]
      rw [hEq]; exact aemeasurable_const
  have hFibNull : ∀ a : Fin K → Fin M, NullMeasurableSet {h : Hist | φ h = a} (P.map gHist) :=
    fun a ↦ nullMeasurableSet_decentralizedPolicyAction_eq extendHist hExtendMeas
      t₀ S0 Tx hK hM hS0 t a
  let act' : Ω → Fin K → Fin M :=
    fun ω ↦ decentralizedPolicyAction Y' t₀ N S0 Tx hK hM hS0 t ω
  have hact'_factor : act' = φ ∘ gHist := by
    funext ω
    exact decentralizedPolicyAction_historyFactor Y' extendHist
      t₀ S0 Tx hK hM hS0 ht₀ (ω₁ := ω) (ω₂ := gHist ω)
      (fun s j' m' n' hs ↦ by
        have hc : 1 ≤ n'.1 + 1 ∧ n'.1 + 1 ≤ N := ⟨Nat.succ_pos _, Nat.succ_le_of_lt n'.2⟩
        simp [extendHist, gHist, F', hs, hc])
  have hact_ae : (fun ω ↦ decentralizedPolicyAction Y t₀ N S0 Tx hK hM hS0 t ω) =ᵐ[P] act' := by
    have hHistAE : ∀ᵐ ω ∂P, ∀ i : Finset.range t, ∀ (j : Fin K) (m : Fin M) (n : Fin N),
        Y i.1 j m (n.1 + 1) ω = Y' i.1 j m (n.1 + 1) ω := by
      rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro m
      rw [ae_all_iff]; exact haeY' i.1 j m
    filter_upwards [hHistAE] with ω hω
    exact decentralizedPolicyAction_historyFactor Y Y' t₀ S0 Tx hK hM hS0 ht₀
      (fun s j m n hs ↦ hω ⟨s, Finset.mem_range.mpr hs⟩ j m n)
  have hIndepHist : gHist ⟂ᵢ[P] F' t := by
    have hDisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp
    have hFin := hIndep'.indepFun_finset (Finset.range t) {t} hDisj hF'_meas
    let ψ : (({t} : Finset ℕ) → Fin K → Fin M → Fin N → ℝ) → Fin K → Fin M → Fin N → ℝ :=
      fun g ↦ g ⟨t, Finset.mem_singleton_self t⟩
    have hψ_meas : Measurable ψ := measurable_pi_apply _
    have hComp := hFin.comp measurable_id hψ_meas
    simpa [Function.comp_def, gHist, ψ] using hComp
  let S_meas : (Fin K → Fin M) → Set Hist := fun a ↦ toMeasurable (P.map gHist) {h | φ h = a}
  have hS_meas : ∀ a, MeasurableSet (S_meas a) := fun a ↦ measurableSet_toMeasurable _ _
  have hPre_ae : ∀ a : Fin K → Fin M,
      (gHist ⁻¹' S_meas a : Set Ω) =ᵐ[P] {ω | act' ω = a} := by
    intro a
    have hae_map : S_meas a =ᵐ[P.map gHist] {h : Hist | φ h = a} :=
      NullMeasurableSet.toMeasurable_ae_eq (hFibNull a)
    have hae_pull : (gHist ⁻¹' S_meas a : Set Ω) =ᵐ[P] gHist ⁻¹' {h : Hist | φ h = a} :=
      ae_of_ae_map hgHist_meas.aemeasurable hae_map
    have hPreEq : gHist ⁻¹' {h : Hist | φ h = a} = {ω | act' ω = a} := by
      ext ω; simp [hact'_factor, Function.comp_apply]
    rwa [hPreEq] at hae_pull
  have hUserInt : ∀ j : Fin K,
      ∫ ω, decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j ω ∂P ≤
        ∑ a : Fin K → Fin M,
          P.real (gHist ⁻¹' S_meas a) * μ (a j) (channelOccupancy a (a j)) := by
    intro j
    have hDecompAE : decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j =ᵐ[P]
        fun ω ↦ ∑ a : Fin K → Fin M,
          (gHist ⁻¹' S_meas a).indicator (Y t j (a j) (channelOccupancy a (a j))) ω := by
      have hAllPre : ∀ᵐ ω ∂P, ∀ a : Fin K → Fin M,
          (ω ∈ gHist ⁻¹' S_meas a ↔ act' ω = a) := by
        rw [ae_all_iff]
        intro a
        filter_upwards [hPre_ae a] with ω hω
        exact hω
      filter_upwards [hact_ae, hAllPre] with ω hω hiff
      rw [Finset.sum_eq_single (act' ω)]
      · have hm : ω ∈ gHist ⁻¹' S_meas (act' ω) := (hiff (act' ω)).mpr rfl
        simp [decentralizedPolicyReward_def, hω, hm]
      · intro b _ hb
        have hnm : ω ∉ gHist ⁻¹' S_meas b := fun hm ↦ hb ((hiff b).mp hm).symm
        exact Set.indicator_of_notMem hnm _
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hIntTerm : ∀ a : Fin K → Fin M,
        Integrable ((gHist ⁻¹' S_meas a).indicator
          (Y t j (a j) (channelOccupancy a (a j)))) P := by
      intro a
      have hSetMeas : MeasurableSet (gHist ⁻¹' S_meas a) := hgHist_meas (hS_meas a)
      exact integrable_of_aemeasurable_mem_Icc
        ((hMeas t j (a j) (channelOccupancy a (a j))).indicator hSetMeas)
        (fun ω ↦ by
          by_cases h : ω ∈ gHist ⁻¹' S_meas a
          · simpa [h] using hBdd t j (a j) (channelOccupancy a (a j)) ω
          · simp [h])
    rw [integral_congr_ae hDecompAE, integral_finset_sum_apply Finset.univ _ (fun a _ ↦ hIntTerm a)]
    refine Finset.sum_le_sum (fun a _ ↦ ?_)
    set occ := channelOccupancy a (a j)
    have hocc1 : 1 ≤ occ := by
      change 1 ≤ channelOccupancy a (a j)
      rw [channelOccupancy_def]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
    have hSetMeas : MeasurableSet (gHist ⁻¹' S_meas a) := hgHist_meas (hS_meas a)
    by_cases hoccN : occ ≤ N
    · let nFin : Fin N := ⟨occ - 1, by omega⟩
      have hIndA : ((gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ))) ⟂ᵢ[P]
          (fun ω ↦ Y' t j (a j) occ ω) := by
        let f₁ : Hist → ℝ := (S_meas a).indicator (fun _ ↦ (1 : ℝ))
        let f₂ : (Fin K → Fin M → Fin N → ℝ) → ℝ := fun g ↦ g j (a j) nFin
        have hf₁ : Measurable f₁ := measurable_const.indicator (hS_meas a)
        have hf₂ : Measurable f₂ :=
          (measurable_pi_apply nFin).comp
            ((measurable_pi_apply (a j)).comp (measurable_pi_apply j))
        have hComp := hIndepHist.comp hf₁ hf₂
        have hEq1 : f₁ ∘ gHist = (gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ)) := by
          ext ω
          by_cases h : gHist ω ∈ S_meas a
          · have h' : ω ∈ gHist ⁻¹' S_meas a := h
            simp [f₁, Function.comp_apply, h, h']
          · have h' : ω ∉ gHist ⁻¹' S_meas a := h
            simp [f₁, Function.comp_apply, h, h']
        have hEq2 : f₂ ∘ F' t = fun ω ↦ Y' t j (a j) occ ω := by
          ext ω; simp [f₂, F', nFin, Nat.sub_add_cancel hocc1]
        rwa [hEq1, hEq2] at hComp
      have hProdAE : ((gHist ⁻¹' S_meas a).indicator (Y t j (a j) occ)) =ᵐ[P]
          fun ω ↦ (gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ)) ω *
            Y' t j (a j) occ ω := by
        filter_upwards [haeY' t j (a j) nFin] with ω hω
        have hYeq : Y t j (a j) occ ω = Y' t j (a j) occ ω := by
          simpa [nFin, Nat.sub_add_cancel hocc1] using hω
        by_cases h : ω ∈ gHist ⁻¹' S_meas a <;> simp [h, hYeq]
      rw [integral_congr_ae hProdAE,
        hIndA.integral_fun_mul_eq_mul_integral
          (measurable_const.indicator hSetMeas).aestronglyMeasurable
          (hMeasY' t j (a j) occ hocc1 hoccN).aestronglyMeasurable]
      have hIntInd : ∫ ω, (gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P =
          P.real (gHist ⁻¹' S_meas a) := by
        rw [integral_indicator_const _ hSetMeas, smul_eq_mul, mul_one]
      have hIntY' : ∫ ω, Y' t j (a j) occ ω ∂P = μ (a j) occ := by
        have hY_ae : Y' t j (a j) occ =ᵐ[P] Y t j (a j) occ := by
          filter_upwards [haeY' t j (a j) nFin] with ω hω
          simpa [nFin, Nat.sub_add_cancel hocc1] using hω.symm
        rw [integral_congr_ae hY_ae, hMean_t j (a j) occ hocc1]
      rw [hIntInd, hIntY']
    · have hoccGe : N + 1 ≤ occ := by omega
      have hμ0 : μ (a j) occ = 0 := hμ.eq_zero_of_ge (a j) hoccGe
      have hIntY : Integrable (Y t j (a j) occ) P :=
        integrable_of_aemeasurable_mem_Icc (hMeas t j (a j) occ) (hBdd t j (a j) occ)
      have hLe : ∀ ω, (gHist ⁻¹' S_meas a).indicator (Y t j (a j) occ) ω ≤
          Y t j (a j) occ ω := by
        intro ω
        by_cases h : ω ∈ gHist ⁻¹' S_meas a
        · simp [h]
        · simpa [h] using (hBdd t j (a j) occ ω).1
      calc ∫ ω, (gHist ⁻¹' S_meas a).indicator (Y t j (a j) occ) ω ∂P
          ≤ ∫ ω, Y t j (a j) occ ω ∂P :=
            integral_mono_ae (hIntTerm a) hIntY (Filter.Eventually.of_forall hLe)
        _ = μ (a j) occ := hMean_t j (a j) occ hocc1
        _ = P.real (gHist ⁻¹' S_meas a) * μ (a j) occ := by rw [hμ0, mul_zero]
  have hSumProb : ∑ a : Fin K → Fin M, P.real (gHist ⁻¹' S_meas a) = 1 := by
    have hAllPre : ∀ᵐ ω ∂P, ∀ a : Fin K → Fin M,
        (ω ∈ gHist ⁻¹' S_meas a ↔ act' ω = a) := by
      rw [ae_all_iff]
      intro a
      filter_upwards [hPre_ae a] with ω hω
      exact hω
    have hSumOneAE : (fun ω ↦ ∑ a : Fin K → Fin M,
        (gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ)) ω) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hAllPre] with ω hiff
      rw [Finset.sum_eq_single (act' ω)]
      · have hm : ω ∈ gHist ⁻¹' S_meas (act' ω) := (hiff (act' ω)).mpr rfl
        simp [hm]
      · intro b _ hb
        have hnm : ω ∉ gHist ⁻¹' S_meas b := fun hm ↦ hb ((hiff b).mp hm).symm
        exact Set.indicator_of_notMem hnm _
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hIntInd : ∀ a : Fin K → Fin M,
        Integrable ((gHist ⁻¹' S_meas a).indicator (fun _ : Ω ↦ (1 : ℝ))) P :=
      fun a ↦ (integrable_const (1 : ℝ)).indicator (hgHist_meas (hS_meas a))
    have hIntEq := integral_congr_ae hSumOneAE
    rw [integral_finset_sum_apply Finset.univ _ (fun a _ ↦ hIntInd a),
      integral_const, probReal_univ, one_smul] at hIntEq
    rw [← hIntEq]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    rw [integral_indicator_const _ (hgHist_meas (hS_meas a)), smul_eq_mul, mul_one]
  calc ∑ j : Fin K, ∫ ω, decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0 t j ω ∂P
      ≤ ∑ j : Fin K, ∑ a : Fin K → Fin M,
          P.real (gHist ⁻¹' S_meas a) * μ (a j) (channelOccupancy a (a j)) :=
        Finset.sum_le_sum (fun j _ ↦ hUserInt j)
    _ = ∑ a : Fin K → Fin M,
          P.real (gHist ⁻¹' S_meas a) * (∑ j : Fin K, μ (a j) (channelOccupancy a (a j))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun a _ ↦ ?_)
        rw [Finset.mul_sum]
    _ = ∑ a : Fin K → Fin M,
          P.real (gHist ⁻¹' S_meas a) * systemReward μ (channelOccupancy a) := by
        refine Finset.sum_congr rfl (fun a _ ↦ ?_)
        rw [sum_user_mean_reward_eq_systemReward]
    _ ≤ ∑ a : Fin K → Fin M, P.real (gHist ⁻¹' S_meas a) * systemReward μ kStar := by
        refine Finset.sum_le_sum (fun a _ ↦ ?_)
        exact mul_le_mul_of_nonneg_left
          (hkStar.systemReward_le (isFeasibleConfig_channelOccupancy a)) measureReal_nonneg
    _ = (∑ a : Fin K → Fin M, P.real (gHist ⁻¹' S_meas a)) * systemReward μ kStar := by
        rw [← Finset.sum_mul]
    _ = systemReward μ kStar := by rw [hSumProb, one_mul]

/-- **Interval expected regret non-negativity** $0 \le \mathrm{stochasticIntervalRegret}$ for
`decentralizedPolicyReward` over any finite slot set $S \subseteq [t_0, \infty)$. -/
theorem stochasticIntervalRegret_decentralizedPolicyReward_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K M N : ℕ} (t₀ S0 Tx : ℕ) (S : Finset ℕ)
    (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0) (hS : ∀ t ∈ S, t₀ ≤ t)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun s ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ Y s j m (n.1 + 1) ω) P)
    (hMeas : ∀ s j m n, AEMeasurable (Y s j m n) P)
    (hBdd : ∀ s j m n ω, Y s j m n ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t ∈ S, ∀ (j : Fin K) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    0 ≤ stochasticIntervalRegret P μ kStar S
      (decentralizedPolicyReward Y t₀ N S0 Tx hK hM hS0) := by
  rw [stochasticIntervalRegret_eq_sum_sub]
  refine Finset.sum_nonneg (fun t ht ↦ sub_nonneg.mpr ?_)
  exact sum_integral_decentralizedPolicyReward_le_systemReward P t₀ S0 Tx hK hM hS0 hμ hkStar
    Y hIndep hMeas hBdd (hS t ht) (hMean t ht)

/-- **Expected system regret non-negativity** $0 \le \mathrm{stochasticExpectedRegret}$ for
`decentralizedPolicyReward` started at $t_0 = 0$ over any horizon $T \in \mathbb{N}$. -/
theorem stochasticExpectedRegret_decentralizedPolicyReward_nonneg
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {K M N : ℕ} (S0 Tx T : ℕ)
    (hK : K ≤ M * N) (hM : 2 ≤ M) (hS0 : 1 ≤ S0)
    {μ : Fin M → ℕ → ℝ} (hμ : IsChannelMeanReward N μ)
    {kStar : Fin M → ℕ} (hkStar : IsOptimalConfig K μ kStar)
    (Y : ℕ → Fin K → Fin M → ℕ → Ω → ℝ)
    (hIndep : ProbabilityTheory.iIndepFun
      (fun s ω (j : Fin K) (m : Fin M) (n : Fin N) ↦ Y s j m (n.1 + 1) ω) P)
    (hMeas : ∀ s j m n, AEMeasurable (Y s j m n) P)
    (hBdd : ∀ s j m n ω, Y s j m n ω ∈ Set.Icc (0 : ℝ) 1)
    (hMean : ∀ t < T, ∀ (j : Fin K) (m : Fin M) (n : ℕ), 1 ≤ n →
      ∫ ω, Y t j m n ω ∂P = μ m n) :
    0 ≤ stochasticExpectedRegret P μ kStar T
      (decentralizedPolicyReward Y 0 N S0 Tx hK hM hS0) := by
  have hEq : stochasticExpectedRegret P μ kStar T
      (decentralizedPolicyReward Y 0 N S0 Tx hK hM hS0) =
    stochasticIntervalRegret P μ kStar (Finset.range T)
      (decentralizedPolicyReward Y 0 N S0 Tx hK hM hS0) := by
    rw [stochasticExpectedRegret_def, stochasticIntervalRegret_def, Finset.card_range]
  rw [hEq]
  exact stochasticIntervalRegret_decentralizedPolicyReward_nonneg P 0 S0 Tx (Finset.range T)
    hK hM hS0 (fun _ _ ↦ Nat.zero_le _) hμ hkStar Y hIndep hMeas hBdd
    (fun t ht ↦ hMean t (Finset.mem_range.mp ht))

end Papers.arxiv_2101_04388
