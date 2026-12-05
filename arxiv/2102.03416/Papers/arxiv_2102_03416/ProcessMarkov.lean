module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03416.ProcessMeasurability

import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Pathwise Regularity and Deterministic-Time Markov Splitting for `neuronProcess`

This module establishes sample-path regularity (`ae_nonexplosive_neuronGraphicalMeasure`,
`ae_noArrival_at_neuronGraphicalMeasure`, `ae_pairwiseDistinct_clockArrivalTime`) and the
deterministic-time Markov splitting identities `ae_neuronProcess_eq_neuronBefore` and
`ae_neuronProcess_add_eq_neuronRestart` for the full-graph spiking neuron process.

## Main declarations

* `Papers.«arxiv-2102.03416».ae_nonexplosive_neuronGraphicalMeasure`,
  `Papers.«arxiv-2102.03416».ae_noArrival_at_neuronGraphicalMeasure`,
  `Papers.«arxiv-2102.03416».ae_pairwiseDistinct_clockArrivalTime`: almost-sure non-explosion,
  zero probability of hitting a fixed time, and almost-sure pairwise distinctness of all clock
  arrivals.
* `Papers.«arxiv-2102.03416».mem_boxSpikeEvents_le_iff`: characterization of `boxSpikeEvents`
  under nonexplosive clock streams.
* `Papers.«arxiv-2102.03416».ae_neuronProcess_eq_neuronBefore`,
  `Papers.«arxiv-2102.03416».ae_neuronProcess_add_eq_neuronRestart`: deterministic-time Markov
  splitting identities for `neuronProcess`.

## Source correspondence

* `main.tex`: Section `\label{SEC2}` (Markovian graphical
  construction and time-splitting properties of $\xi_t$).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

section RegularityAndMarkov

private lemma strictMono_streamArrival_of_pos {rate : ℝ} (hr : 0 < rate) {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k) : StrictMono fun n ↦ streamArrival rate n w :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [streamArrival_def, ite_eq_left hr, streamArrival_def, ite_eq_left hr,
      streamPartialSum_succ (n + 1)]
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (lt_max_of_lt_left (hpos (n + 1)))) hr

private lemma streamPartialSum_eq_finsetSum (n : ℕ) (w : ℕ → ℝ) :
    streamPartialSum n w = ∑ k ∈ Finset.range n, max (w k) 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

/-- Almost surely under `neuronGraphicalMeasure V`, every clock stream has nonexplosive arrival
times. -/
theorem ae_nonexplosive_neuronGraphicalMeasure {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ∀ i : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hmp := measurePreserving_eval_infinitePi
    (fun _ : NeuronClockIndex V ↦ poissonStreamMeasure) i
  exact neuronGraphicalMeasure_def V ▸ hmp.quasiMeasurePreserving.ae
    ae_tendsto_arrival_streamCoord_atTop

/-- Almost surely under `neuronGraphicalMeasure V`, no spike clock (and, when `0 < γ`, no leak
clock) arrives at a fixed time `s : ℝ`. -/
theorem ae_noArrival_at_neuronGraphicalMeasure {V : Type*} [Countable V]
    (γ s : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      (∀ (i : V) (n : ℕ), streamArrival 1 n (ω (.inl i)) ≠ s) ∧
      (0 < γ → ∀ (i : V) (k n : ℕ), streamArrival γ n (ω (.inr (i, k))) ≠ s) := by
  have hsp : ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ∀ (i : V) (n : ℕ), streamArrival 1 n (ω (.inl i)) ≠ s :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun n ↦ by
      have hmp := measurePreserving_eval_infinitePi
        (fun _ : NeuronClockIndex V ↦ poissonStreamMeasure) (.inl i)
      have hmeas : MeasurableSet {w : ℕ → ℝ | streamArrival 1 n w = s} :=
        (measurable_streamArrival 1 n) (measurableSet_singleton s)
      rw [ae_iff, show {ω : NeuronClockSample V | ¬ streamArrival 1 n (ω (.inl i)) ≠ s} =
          (fun ω ↦ ω (.inl i)) ⁻¹' {w | streamArrival 1 n w = s} from by ext ω; simp,
        neuronGraphicalMeasure_def, hmp.measure_preimage hmeas.nullMeasurableSet]
      exact poissonStreamMeasure_streamArrival_eq_zero one_pos n s
  have hlk : ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      0 < γ → ∀ (i : V) (k n : ℕ), streamArrival γ n (ω (.inr (i, k))) ≠ s := by
    by_cases hpos : 0 < γ
    · refine (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦ ?_).mono
        fun _ h _ ↦ h
      have hmp := measurePreserving_eval_infinitePi
        (fun _ : NeuronClockIndex V ↦ poissonStreamMeasure) (.inr (i, k))
      have hmeas : MeasurableSet {w : ℕ → ℝ | streamArrival γ n w = s} :=
        (measurable_streamArrival γ n) (measurableSet_singleton s)
      rw [ae_iff, show {ω : NeuronClockSample V | ¬ streamArrival γ n (ω (.inr (i, k))) ≠ s} =
          (fun ω ↦ ω (.inr (i, k))) ⁻¹' {w | streamArrival γ n w = s} from by ext ω; simp,
        neuronGraphicalMeasure_def, hmp.measure_preimage hmeas.nullMeasurableSet]
      exact poissonStreamMeasure_streamArrival_eq_zero hpos n s
    · exact ae_of_all _ fun _ hlt ↦ absurd hlt hpos
  exact hsp.and hlk

private lemma ae_ne_of_infinitePi_null {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {i₁ i₂ : ι} (hne : i₁ ≠ i₂) {f₁ f₂ : α → ℝ}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hnull : ∀ c : ℝ, μ {a | f₂ a = c} = 0) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ι ↦ μ), f₁ (ω i₁) ≠ f₂ (ω i₂) := by
  let S : Set (α × α) := {p | f₁ p.1 = f₂ p.2}
  have hS : MeasurableSet S := measurableSet_eq_fun (hf₁.comp measurable_fst)
    (hf₂.comp measurable_snd)
  rw [ae_iff, show {ω : ι → α | ¬ f₁ (ω i₁) ≠ f₂ (ω i₂)} = (fun ω : ι → α ↦ (ω i₁, ω i₂)) ⁻¹' S
      from by ext; simp [S],
    ← Measure.map_apply ((measurable_pi_apply i₁).prodMk (measurable_pi_apply i₂)) hS,
    Measure.infinitePi_map_eval_prod hne, Measure.prod_apply hS]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS)).mpr (ae_of_all _ fun a₁ ↦ ?_)
  dsimp only [Pi.zero_apply]
  rw [show Prod.mk a₁ ⁻¹' S = {a₂ | f₂ a₂ = f₁ a₁} from by ext; simp [S, eq_comm]]
  exact hnull (f₁ a₁)

private lemma clockRate_pos {V : Type*} {γ : ℝ} (hγ : 0 < γ) (c : NeuronClockIndex V) :
    0 < match c with | .inl _ => (1 : ℝ) | .inr _ => γ := by
  cases c <;> [exact one_pos; exact hγ]

/-- Almost surely under `neuronGraphicalMeasure V` when `0 < γ`, all clock arrival times are
pairwise distinct across `(c, n) : NeuronClockIndex V × ℕ`. -/
theorem ae_pairwiseDistinct_clockArrivalTime {V : Type*} [Countable V]
    {γ : ℝ} (hγ : 0 < γ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ∀ p q : NeuronClockIndex V × ℕ, p ≠ q →
        clockArrivalTime γ ω p ≠ clockArrivalTime γ ω q := by
  have hall : ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ p q : NeuronClockIndex V × ℕ,
      p.1 ≠ q.1 → clockArrivalTime γ ω p ≠ clockArrivalTime γ ω q := by
    refine ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun q ↦ ?_
    by_cases hne : p.1 = q.1
    · exact ae_of_all _ fun _ h ↦ absurd hne h
    · let r₁ : ℝ := match p.1 with | .inl _ => 1 | .inr _ => γ
      let r₂ : ℝ := match q.1 with | .inl _ => 1 | .inr _ => γ
      have hcr : ∀ (ω : NeuronClockSample V) (r : NeuronClockIndex V × ℕ),
          clockArrivalTime γ ω r =
            streamArrival (match r.1 with | .inl _ => 1 | .inr _ => γ) r.2 (ω r.1) := by
        intro ω r; rcases r with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
      have hne_ae : ∀ᵐ ω ∂(neuronGraphicalMeasure V),
          streamArrival r₁ p.2 (ω p.1) ≠ streamArrival r₂ q.2 (ω q.1) := by
        rw [neuronGraphicalMeasure_def]
        exact ae_ne_of_infinitePi_null hne (measurable_streamArrival r₁ p.2)
          (measurable_streamArrival r₂ q.2)
          (poissonStreamMeasure_streamArrival_eq_zero (clockRate_pos hγ q.1) q.2)
      filter_upwards [hne_ae] with ω hω _
      rw [hcr ω p, hcr ω q]
      exact hω
  filter_upwards [ae_mem_goodNeuronSample, hall] with ω hgood hdiff ⟨c₁, n₁⟩ ⟨c₂, n₂⟩ hne
  by_cases hc : c₁ = c₂
  · subst hc
    have hn : n₁ ≠ n₂ := fun h ↦ hne (congrArg (Prod.mk c₁) h)
    have hpos : ∀ k, 0 < ω c₁ k := (mem_goodNeuronSample_iff.mp hgood).1 c₁
    rcases c₁ with i | ⟨i, k⟩
    · simp only [clockArrivalTime_inl]
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact (strictMono_streamArrival_of_pos one_pos hpos hlt).ne
      · exact (strictMono_streamArrival_of_pos one_pos hpos hgt).ne'
    · simp only [clockArrivalTime_inr]
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact (strictMono_streamArrival_of_pos hγ hpos hlt).ne
      · exact (strictMono_streamArrival_of_pos hγ hpos hgt).ne'
  · exact hdiff (c₁, n₁) (c₂, n₂) hc

private lemma streamArrival_streamBefore_eq_of_le {r : ℝ} (hr : 0 < r) {s t : ℝ}
    (hts : t ≤ s) {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    renewalCountNat streamCoord (r * t).toNNReal (streamBefore (r * s).toNNReal w) =
      renewalCountNat streamCoord (r * t).toNNReal w ∧
    ∀ n < renewalCountNat streamCoord (r * t).toNNReal w,
      streamArrival r n (streamBefore (r * s).toNNReal w) = streamArrival r n w := by
  let a : ℝ≥0 := (r * s).toNNReal
  let b : ℝ≥0 := (r * t).toNNReal
  have hba : b ≤ a := Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hts hr.le)
  let N := renewalCountNat streamCoord a w
  have hpart_lt (n : ℕ) (hn : n < N) :
      streamPartialSum (n + 1) (streamBefore a w) = streamPartialSum (n + 1) w := by
    rw [streamPartialSum_eq_finsetSum, streamPartialSum_eq_finsetSum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := lt_of_lt_of_le (Finset.mem_range.mp hk) hn
    simp [streamBefore_apply, N, hkN, streamCoord_apply, Real.coe_toNNReal']
  have hpart_ge (n : ℕ) (hn : N ≤ n) :
      (a : ℝ) + 1 ≤ streamPartialSum (n + 1) (streamBefore a w) := by
    rw [streamPartialSum_eq_finsetSum]
    have hmem : N ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    have hle : max (streamBefore a w N) 0 ≤
        ∑ k ∈ Finset.range (n + 1), max (streamBefore a w k) 0 :=
      Finset.single_le_sum (fun _ _ ↦ le_max_right _ 0) hmem
    have hval : streamBefore a w N = (a : ℝ) + 1 := by simp [streamBefore_apply, N]
    rw [hval] at hle
    exact (le_max_left _ _).trans hle
  have hlim_bef : Tendsto (fun n ↦ arrival streamCoord n (streamBefore a w)) atTop atTop := by
    have hge (n : ℕ) (hn : N ≤ n) :
        (a : ℝ) + 1 + ((n - N : ℕ) : ℝ) * ((a : ℝ) + 1) ≤
          (arrival streamCoord (n + 1) (streamBefore a w) : ℝ) := by
      rw [coe_arrival_streamCoord, streamPartialSum_eq_finsetSum]
      have hsub : Finset.Ico N (n + 1) ⊆ Finset.range (n + 1) := by
        intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; exact hk.2
      have hterm : ∀ k ∈ Finset.Ico N (n + 1),
          (a : ℝ) + 1 ≤ max (streamBefore a w k) 0 := fun k hk ↦ by
        have hkN : ¬ k < renewalCountNat streamCoord a w := not_lt.mpr (Finset.mem_Ico.mp hk).1
        rw [streamBefore_apply, ite_eq_right hkN]
        exact le_max_left ((a : ℝ) + 1) 0
      calc (a : ℝ) + 1 + ((n - N : ℕ) : ℝ) * ((a : ℝ) + 1)
          = ((n + 1 - N : ℕ) : ℝ) * ((a : ℝ) + 1) := by
            have h1 : n + 1 - N = 1 + (n - N) := by omega
            rw [h1]; push_cast; ring
        _ = ∑ _k ∈ Finset.Ico N (n + 1), ((a : ℝ) + 1) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico N (n + 1), max (streamBefore a w k) 0 := Finset.sum_le_sum hterm
        _ ≤ ∑ k ∈ Finset.range (n + 1), max (streamBefore a w k) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_right _ 0
    refine tendsto_atTop.mpr fun C ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_ge (C : ℝ)
    refine Filter.eventually_atTop.mpr ⟨N + K + 1, fun m hm ↦ ?_⟩
    cases m with
    | zero => omega
    | succ n =>
      have hn : N ≤ n := by omega
      have hreal : (C : ℝ) ≤ (arrival streamCoord (n + 1) (streamBefore a w) : ℝ) := by
        have h1 : (K : ℝ) ≤ ((n - N : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ n - N)
        have ha1 : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [NNReal.coe_nonneg a]
        nlinarith [hge n hn]
      exact_mod_cast hreal
  have hnb_le : renewalCountNat streamCoord b w ≤ N := by
    by_contra hgt
    have hlt : N < renewalCountNat streamCoord b w := not_le.mp hgt
    have harr := (le_renewalCountNat_iff hlim).mp (Nat.succ_le_of_lt hlt)
    have hgt' := harr.trans hba
    have hN : N + 1 ≤ N := (le_renewalCountNat_iff hlim).mpr hgt'
    omega
  have hcount : renewalCountNat streamCoord b (streamBefore a w) =
      renewalCountNat streamCoord b w := by
    refine le_antisymm ?_ ?_
    · refine Nat.le_of_not_lt fun hlt ↦ ?_
      have harr := (le_renewalCountNat_iff hlim_bef).mp (Nat.succ_le_of_lt hlt)
      by_cases hltN : renewalCountNat streamCoord b w < N
      · have h1 : (arrival streamCoord (renewalCountNat streamCoord b w + 1)
            (streamBefore a w) : ℝ) ≤ (b : ℝ) := by exact_mod_cast harr
        rw [coe_arrival_streamCoord, hpart_lt _ hltN, ← coe_arrival_streamCoord] at h1
        have hsucc : renewalCountNat streamCoord b w + 1 ≤ renewalCountNat streamCoord b w :=
          (le_renewalCountNat_iff hlim).mpr (by exact_mod_cast h1)
        omega
      · have hge := hpart_ge _ (not_lt.mp hltN)
        have h1 : (arrival streamCoord (renewalCountNat streamCoord b w + 1)
            (streamBefore a w) : ℝ) ≤ (b : ℝ) := by exact_mod_cast harr
        rw [coe_arrival_streamCoord] at h1
        have hba_r : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
        linarith
    · refine (Nat.eq_zero_or_pos (renewalCountNat streamCoord b w)).elim
        (fun h0 ↦ h0 ▸ Nat.zero_le _) fun hpos ↦ ?_
      have hpred : (renewalCountNat streamCoord b w - 1) + 1 ≤ renewalCountNat streamCoord b w :=
        by omega
      have harr := (le_renewalCountNat_iff hlim).mp hpred
      have hltN : renewalCountNat streamCoord b w - 1 < N := by omega
      have h1 : (arrival streamCoord ((renewalCountNat streamCoord b w - 1) + 1)
          (streamBefore a w) : ℝ) ≤ (b : ℝ) := by
        rw [coe_arrival_streamCoord, hpart_lt _ hltN, ← coe_arrival_streamCoord]
        exact_mod_cast harr
      have h2 := (le_renewalCountNat_iff hlim_bef).mpr (by exact_mod_cast h1)
      omega
  refine ⟨hcount, fun n hn ↦ ?_⟩
  rw [streamArrival_def, ite_eq_left hr, streamArrival_def, ite_eq_left hr,
    hpart_lt n (hn.trans_le hnb_le)]

private lemma sort_eq_sort_of_imp {α : Type*} (lo₁ lo₂ : LinearOrder α) (E : Finset α)
    (hord : ∀ a ∈ E, ∀ b ∈ E, lo₁.le a b → lo₂.le a b) :
    (let _ := lo₁; E.sort (· ≤ ·)) = (let _ := lo₂; E.sort (· ≤ ·)) := by
  let L₁ : List α := by let _ := lo₁; exact E.sort (· ≤ ·)
  let L₂ : List α := by let _ := lo₂; exact E.sort (· ≤ ·)
  have hnd₁ : L₁.Nodup := by let _ := lo₁; exact E.sort_nodup (· ≤ ·)
  have hnd₂ : L₂.Nodup := by let _ := lo₂; exact E.sort_nodup (· ≤ ·)
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun x ↦ by
    have hm1 : x ∈ L₁ ↔ x ∈ E := by let _ := lo₁; exact E.mem_sort (· ≤ ·)
    have hm2 : x ∈ L₂ ↔ x ∈ E := by let _ := lo₂; exact E.mem_sort (· ≤ ·)
    exact hm1.trans hm2.symm
  have hpair₁ : L₁.Pairwise lo₂.le := by
    have hp1 : L₁.Pairwise lo₁.le := by let _ := lo₁; exact E.pairwise_sort (· ≤ ·)
    refine hp1.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have haE : a ∈ E := by let _ := lo₁; exact (E.mem_sort (· ≤ ·)).mp ha
    have hbE : b ∈ E := by let _ := lo₁; exact (E.mem_sort (· ≤ ·)).mp hb
    exact hord a haE b hbE hab
  have hpair₂ : L₂.Pairwise lo₂.le := by let _ := lo₂; exact E.pairwise_sort (· ≤ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ lo₂.le_antisymm _ _ h1 h2) hpair₁ hpair₂

private lemma boxNeuronProcess_neuronBefore_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) {_γ : ℝ} (s : ℝ≥0) {t : ℝ} (hts : t ≤ s)
    (W : Finset V) (η : NeuronConfig V) {ω : NeuronClockSample V}
    (hlim : ∀ i : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop) :
    boxNeuronProcess G w _γ W η (neuronBefore _γ s ω) t = boxNeuronProcess G w _γ W η ω t := by
  have hsp : boxSpikeEvents W (neuronBefore _γ s ω) t = boxSpikeEvents W ω t := by
    ext p
    simp only [mem_boxSpikeEvents_iff, neuronBefore_inl]
    constructor
    · rintro ⟨i, hi, n, hn, rfl, h0, hle⟩
      have heq := streamArrival_streamBefore_eq_of_le one_pos hts (hlim (.inl i))
      simp only [one_mul] at heq
      rw [heq.1] at hn
      rw [heq.2 n hn] at h0 hle
      exact ⟨i, hi, n, hn, rfl, h0, hle⟩
    · rintro ⟨i, hi, n, hn, rfl, h0, hle⟩
      have heq := streamArrival_streamBefore_eq_of_le one_pos hts (hlim (.inl i))
      simp only [one_mul] at heq
      refine ⟨i, hi, n, heq.1 ▸ hn, rfl, ?_, ?_⟩ <;> rwa [heq.2 n hn]
  have hlk : boxLeakEvents G w _γ W η (neuronBefore _γ s ω) t = boxLeakEvents G w _γ W η ω t := by
    by_cases hpos : 0 < _γ
    · ext p
      simp only [mem_boxLeakEvents_iff G w, hsp, neuronBefore_inr]
      constructor
      · rintro ⟨i, hi, k, hk, n, hn, rfl, h0, hle⟩
        have heq := streamArrival_streamBefore_eq_of_le hpos hts (hlim (.inr (i, k)))
        rw [heq.1] at hn
        rw [heq.2 n hn] at h0 hle
        exact ⟨i, hi, k, hk, n, hn, rfl, h0, hle⟩
      · rintro ⟨i, hi, k, hk, n, hn, rfl, h0, hle⟩
        have heq := streamArrival_streamBefore_eq_of_le hpos hts (hlim (.inr (i, k)))
        refine ⟨i, hi, k, hk, n, heq.1 ▸ hn, rfl, ?_, ?_⟩ <;> rwa [heq.2 n hn]
    · have hempty1 : boxLeakEvents G w _γ W η (neuronBefore _γ s ω) t = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨_, _, _, _, _, _, _, h0, _⟩ := (mem_boxLeakEvents_iff G w).mp hp
        rw [streamArrival_def, ite_eq_right hpos] at h0; linarith
      have hempty2 : boxLeakEvents G w _γ W η ω t = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        obtain ⟨_, _, _, _, _, _, _, h0, _⟩ := (mem_boxLeakEvents_iff G w).mp hp
        rw [streamArrival_def, ite_eq_right hpos] at h0; linarith
      rw [hempty1, hempty2]
  let E := boxSpikeEvents W ω t ∪ boxLeakEvents G w _γ W η ω t
  have hkey : ∀ p ∈ E, neuronEventKey _γ (neuronBefore _γ s ω) p = neuronEventKey _γ ω p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpL
    · obtain ⟨i, _, n, hn, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
      have heq := streamArrival_streamBefore_eq_of_le one_pos hts (hlim (.inl i))
      simp only [one_mul] at heq
      have h1 : neuronEventKey _γ (neuronBefore _γ s ω) (.inl i, n) =
          toLex (streamArrival 1 n (neuronBefore _γ s ω (.inl i)),
            toLex (false, toLex (i, toLex (0, n)))) := rfl
      have h2 : neuronEventKey _γ ω (.inl i, n) =
          toLex (streamArrival 1 n (ω (.inl i)), toLex (false, toLex (i, toLex (0, n)))) := rfl
      rw [h1, h2, neuronBefore_inl, heq.2 n hn]
    · obtain ⟨i, _, k, _, n, hn, rfl, h0, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      have hpos : 0 < _γ := by
        by_contra hnp
        rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      have heq := streamArrival_streamBefore_eq_of_le hpos hts (hlim (.inr (i, k)))
      have h1 : neuronEventKey _γ (neuronBefore _γ s ω) (.inr (i, k), n) =
          toLex (streamArrival _γ n (neuronBefore _γ s ω (.inr (i, k))),
            toLex (true, toLex (i, toLex (k, n)))) := rfl
      have h2 : neuronEventKey _γ ω (.inr (i, k), n) =
          toLex (streamArrival _γ n (ω (.inr (i, k))),
            toLex (true, toLex (i, toLex (k, n)))) := rfl
      rw [h1, h2, neuronBefore_inr, heq.2 n hn]
  have hsort :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) :=
         neuronEventLinearOrder _γ (neuronBefore _γ s ω)
       E.sort (· ≤ ·)) =
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder _γ ω
       E.sort (· ≤ ·)) := by
    refine sort_eq_sort_of_imp (neuronEventLinearOrder _γ (neuronBefore _γ s ω))
      (neuronEventLinearOrder _γ ω) E fun a ha b hb hab ↦ ?_
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    change neuronEventKey _γ ω a ≤ neuronEventKey _γ ω b
    rw [← hkey a ha, ← hkey b hb]
    exact hab
  rw [boxNeuronProcess_def, boxNeuronProcess_def, hsp, hlk]
  change (let _ := neuronEventLinearOrder _γ (neuronBefore _γ s ω); E.sort (· ≤ ·)).foldl _ η =
    (let _ := neuronEventLinearOrder _γ ω; E.sort (· ≤ ·)).foldl _ η
  rw [hsort]

/-- Almost surely, `neuronProcess` at any time `t ≤ s` depends only on `neuronBefore γ s ω`. -/
theorem ae_neuronProcess_eq_neuronBefore {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) (t : ℝ), t ≤ s →
      neuronProcess G w γ η (neuronBefore γ s ω) t = neuronProcess G w γ η ω t := by
  filter_upwards [ae_nonexplosive_neuronGraphicalMeasure] with ω hlim η t hts
  have hbox (n : ℕ) :
      boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η (neuronBefore γ s ω) t =
        boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t :=
    boxNeuronProcess_neuronBefore_eq G w ⟨s, hs⟩ hts _ η hlim
  rw [neuronProcess_def, neuronProcess_def]
  dsimp only
  by_cases h : ∃ N : ℕ, ∀ n ≥ N,
      boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t =
        boxNeuronProcess G w γ (canonExhaustion V N ∪ η.support) η ω t
  · have h₁ : ∃ N : ℕ, ∀ n ≥ N,
        boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η (neuronBefore γ s ω) t =
          boxNeuronProcess G w γ (canonExhaustion V N ∪ η.support) η (neuronBefore γ s ω) t := by
      simpa only [hbox] using h
    rw [dite_eq_left h₁, dite_eq_left h, hbox]
    let m := max h₁.choose h.choose
    have hm1 : boxNeuronProcess G w γ (canonExhaustion V m ∪ η.support) η ω t =
        boxNeuronProcess G w γ (canonExhaustion V h₁.choose ∪ η.support) η ω t := by
      rw [← hbox, h₁.choose_spec m (le_max_left _ _), hbox]
    exact hm1.symm.trans (h.choose_spec m (le_max_right _ _))
  · have h₁ : ¬ ∃ N : ℕ, ∀ n ≥ N,
        boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η (neuronBefore γ s ω) t =
          boxNeuronProcess G w γ (canonExhaustion V N ∪ η.support) η (neuronBefore γ s ω) t := by
      simpa only [hbox] using h
    rw [dite_eq_right h₁, dite_eq_right h]

private lemma finset_sort_eq_filter_of_subset' {α : Type*} (lo : LinearOrder α)
    {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) [DecidablePred (· ∈ E₁)] :
    E₁.sort (· ≤ ·) = (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁)) := by
  let l := (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁))
  have hnodup : l.Nodup := (E₂.sort_nodup (· ≤ ·)).filter _
  have hpair : l.Pairwise (· ≤ ·) := (E₂.pairwise_sort (· ≤ ·)).filter _
  have htoFin : l.toFinset = E₁ := by
    classical
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  have hsort : l.toFinset.sort (· ≤ ·) = l := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rwa [htoFin] at hsort

private lemma finset_sort_split_filter {α : Type*} (lo : LinearOrder α)
    (E : Finset α) (p : α → Prop) [DecidablePred p]
    (hlt : ∀ a ∈ E, ∀ b ∈ E, p a → ¬ p b → lo.lt a b) :
    E.sort (· ≤ ·) = (E.filter p).sort (· ≤ ·) ++ (E.filter fun a ↦ ¬ p a).sort (· ≤ ·) := by
  classical
  let L := (E.filter p).sort (· ≤ ·) ++ (E.filter fun a ↦ ¬ p a).sort (· ≤ ·)
  have hdisj : ∀ a ∈ (E.filter p).sort (· ≤ ·),
      ∀ b ∈ (E.filter fun a ↦ ¬ p a).sort (· ≤ ·), a ≠ b := by
    intro a ha b hb hab
    subst hab
    have h1 := ((E.filter p).mem_sort (· ≤ ·)).mp ha
    have h2 := ((E.filter fun a ↦ ¬ p a).mem_sort (· ≤ ·)).mp hb
    rw [Finset.mem_filter] at h1 h2
    exact h2.2 h1.2
  have hnd : L.Nodup := List.nodup_append.mpr
    ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, hdisj⟩
  have hpair : L.Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, ?_⟩
    intro a ha b hb
    have ha' := Finset.mem_filter.mp (((E.filter p).mem_sort (· ≤ ·)).mp ha)
    have hb' := Finset.mem_filter.mp (((E.filter fun a ↦ ¬ p a).mem_sort (· ≤ ·)).mp hb)
    exact (hlt a ha'.1 b hb'.1 ha'.2 hb'.2).le
  have hto : L.toFinset = E := by
    ext x
    simp only [L, List.mem_toFinset, List.mem_append, Finset.mem_sort, Finset.mem_filter]
    tauto
  conv_lhs => rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpair

private lemma count_isLeft_sort {V : Type*} [DecidableEq V]
    (lo : LinearOrder (NeuronClockIndex V × ℕ)) (S L : Finset (NeuronClockIndex V × ℕ))
    (hS : ∀ p ∈ S, p.1.isLeft = true) (hL : ∀ p ∈ L, p.1.isLeft = false) :
    (((S ∪ L).sort (· ≤ ·)).filter fun p ↦ p.1.isLeft).length = S.card := by
  have hfilter : (((S ∪ L).sort (· ≤ ·)).filter fun p ↦ p.1.isLeft).Perm
      ((S ∪ L).toList.filter fun p ↦ p.1.isLeft) := (Finset.sort_perm_toList _ _).filter _
  rw [hfilter.length_eq]
  have hfnodup := (Finset.nodup_toList (S ∪ L)).filter fun p ↦ p.1.isLeft
  have heq : ((S ∪ L).toList.filter fun p ↦ p.1.isLeft).toFinset = S := by
    ext p; simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_union]
    exact ⟨fun ⟨hp, _⟩ ↦ hp.elim id fun h ↦ by have := hL p h; simp_all,
      fun hpS ↦ ⟨Or.inl hpS, hS p hpS⟩⟩
  rw [← List.toFinset_card_of_nodup hfnodup, heq]

private lemma foldl_filter_of_noop_leak {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (W : Finset V)
    (q : NeuronClockIndex V × ℕ → Bool) (K : ℕ) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      totalPotential ξ + lambdaSup G w * ((l.filter fun p ↦ q p && p.1.isLeft).length) ≤ K →
      (∀ p ∈ l, q p = false → ∃ (i : V) (k n : ℕ), p = (.inr (i, k), n) ∧ K ≤ k) →
      l.foldl (applyBoxEvent G w W) ξ = (l.filter q).foldl (applyBoxEvent G w W) ξ
  | [], _, _, _ => rfl
  | p :: l, ξ, hpot, hnoop => by
    by_cases hqp : q p = true
    · simp only [List.filter_cons, hqp, ↓reduceIte, List.foldl_cons]
      have hpot' : totalPotential (applyBoxEvent G w W ξ p) +
          lambdaSup G w * (l.filter fun r ↦ q r && r.1.isLeft).length ≤ K := by
        rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
        · have hsp : ((Sum.inl i, n) :: l).filter (fun r ↦ q r && r.1.isLeft) =
              (Sum.inl i, n) :: l.filter (fun r ↦ q r && r.1.isLeft) := by
            simp [hqp, show (Sum.inl i : NeuronClockIndex V).isLeft = true from rfl]
          simp only [applyBoxEvent_inl]
          have h1 := totalPotential_spikeJumpOn_le G w W i ξ
          have hlen : (((Sum.inl i, n) :: l).filter (fun r ↦ q r && r.1.isLeft)).length =
              (l.filter (fun r ↦ q r && r.1.isLeft)).length + 1 := by rw [hsp]; simp
          rw [hlen] at hpot
          nlinarith
        · have hsp : ((Sum.inr (i, k), n) :: l).filter (fun r ↦ q r && r.1.isLeft) =
              l.filter (fun r ↦ q r && r.1.isLeft) := by
            simp [hqp, show (Sum.inr (i, k) : NeuronClockIndex V).isLeft = false from rfl]
          rw [hsp] at hpot
          exact (Nat.add_le_add_right (totalPotential_leakJump_le i k ξ) _).trans hpot
      exact foldl_filter_of_noop_leak G w W q K l _ hpot'
        fun r hr ↦ hnoop r (List.mem_cons_of_mem _ hr)
    · have hqf : q p = false := Bool.eq_false_iff.mpr hqp
      obtain ⟨i, k, n, rfl, hk⟩ := hnoop p List.mem_cons_self hqf
      have hsp : ((Sum.inr (i, k), n) :: l).filter (fun r ↦ q r && r.1.isLeft) =
          l.filter (fun r ↦ q r && r.1.isLeft) := by
        simp [hqf]
      rw [hsp] at hpot
      have hξk : ξ i ≤ k :=
        (apply_le_totalPotential ξ i).trans ((Nat.le_add_right _ _).trans (hpot.trans hk))
      simp only [List.foldl_cons, applyBoxEvent_inr, leakJump_of_le i hξk, List.filter_cons, hqp,
        Bool.false_eq_true, ↓reduceIte]
      exact foldl_filter_of_noop_leak G w W q K l ξ hpot
        fun r hr ↦ hnoop r (List.mem_cons_of_mem _ hr)

private lemma foldl_map_applyBoxEvent {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V)
    (f : NeuronClockIndex V × ℕ → NeuronClockIndex V × ℕ) (hf : ∀ p, (f p).1 = p.1) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      (l.map f).foldl (applyBoxEvent G w W) ξ = l.foldl (applyBoxEvent G w W) ξ
  | [], _ => rfl
  | p :: l, ξ => by
    have hstep : applyBoxEvent G w W ξ (f p) = applyBoxEvent G w W ξ p := by
      have hf' : (f p).1 = p.1 := hf p
      rcases h1 : f p with ⟨c', n'⟩
      rcases p with ⟨c, n⟩
      have hc : c' = c := by rw [h1] at hf'; exact hf'
      subst c'
      rcases c with i | ⟨i, k⟩
      · rw [applyBoxEvent_inl, applyBoxEvent_inl]
      · rw [applyBoxEvent_inr, applyBoxEvent_inr]
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep]
    exact foldl_map_applyBoxEvent G w W f hf l _

private lemma tendsto_arrival_streamRestart_atTop {a : ℝ≥0} {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    Tendsto (fun n ↦ arrival streamCoord n (streamRestart a w)) atTop atTop := by
  have hpart (n : ℕ) : arrival streamCoord (n + 1) (streamRestart a w) =
      arrival (renewalRestart streamCoord a) (n + 1) w := by
    simp only [arrival_def, streamCoord_apply, streamRestart_apply, Real.toNNReal_coe]
  refine tendsto_atTop.mpr fun B ↦ ?_
  let N := renewalCountNat streamCoord a w
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hlim (a + B))
  refine Filter.eventually_atTop.mpr ⟨M + 1, fun m hm ↦ ?_⟩
  cases m with
  | zero => omega
  | succ n =>
    rw [hpart n]
    have hadd := add_arrival_renewalRestart hlim a n
    have hge : a + B ≤ arrival streamCoord (N + n + 1) w := hM (N + n + 1) (by omega)
    dsimp only [N] at hge
    rw [← hadd] at hge
    exact le_of_add_le_add_left hge

private lemma add_streamArrival_streamRestart_eq {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) (n : ℕ) :
    s + streamArrival r n (streamRestart (r * s).toNNReal w) =
      streamArrival r (renewalCountNat streamCoord (r * s).toNNReal w + n) w := by
  let t : ℝ≥0 := (r * s).toNNReal
  have ht_coe : (t : ℝ) = r * s := Real.coe_toNNReal (r * s) (mul_nonneg hr.le hs)
  have hpart : streamPartialSum (n + 1) (streamRestart t w) =
      (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ) := by
    rw [streamPartialSum_eq_finsetSum]
    simp only [arrival_def, NNReal.coe_sum, streamRestart_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ max_eq_left (NNReal.coe_nonneg _)
  rw [streamArrival_def, ite_eq_left hr, streamArrival_def, ite_eq_left hr, hpart]
  have hadd := congrArg NNReal.toReal (add_arrival_renewalRestart hlim t n)
  simp only [NNReal.coe_add, ht_coe, coe_arrival_streamCoord] at hadd
  rw [show s + (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ) / r =
      (r * s + (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ)) / r by field_simp,
    hadd]

private lemma sort_eq_map_of_order {α β : Type*} (lo₁ : LinearOrder α)
    (lo₂ : LinearOrder β) (E₁ : Finset α) (E₂ : Finset β) (f : α → β)
    (hf : Function.Injective f) (himg : ∀ b, b ∈ E₂ ↔ ∃ a ∈ E₁, f a = b)
    (hord : ∀ a ∈ E₁, ∀ b ∈ E₁, lo₁.le a b ↔ lo₂.le (f a) (f b)) :
    (let _ := lo₁; E₁.sort (· ≤ ·)).map f = (let _ := lo₂; E₂.sort (· ≤ ·)) := by
  let L₁ : List β := (let _ := lo₁; E₁.sort (· ≤ ·)).map f
  let L₂ : List β := by let _ := lo₂; exact E₂.sort (· ≤ ·)
  have hnd₁ : L₁.Nodup := by let _ := lo₁; exact (E₁.sort_nodup (· ≤ ·)).map hf
  have hnd₂ : L₂.Nodup := by let _ := lo₂; exact E₂.sort_nodup (· ≤ ·)
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun b ↦ by
    simp only [L₁, L₂, List.mem_map]
    have hm1 : ∀ a : α, a ∈ (let _ := lo₁; E₁.sort (· ≤ ·)) ↔ a ∈ E₁ := fun a ↦ by
      let _ := lo₁; exact E₁.mem_sort (· ≤ ·)
    have hm2 : b ∈ (let _ := lo₂; E₂.sort (· ≤ ·)) ↔ b ∈ E₂ := by
      let _ := lo₂; exact E₂.mem_sort (· ≤ ·)
    simp_rw [hm1, hm2]
    exact (himg b).symm
  have hpair₁ : L₁.Pairwise lo₂.le := by
    rw [List.pairwise_map]
    have hp1 : (let _ := lo₁; E₁.sort (· ≤ ·)).Pairwise lo₁.le := by
      let _ := lo₁; exact E₁.pairwise_sort (· ≤ ·)
    refine hp1.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have haE : a ∈ E₁ := by let _ := lo₁; exact (E₁.mem_sort (· ≤ ·)).mp ha
    have hbE : b ∈ E₁ := by let _ := lo₁; exact (E₁.mem_sort (· ≤ ·)).mp hb
    exact (hord a haE b hbE).mp hab
  have hpair₂ : L₂.Pairwise lo₂.le := by let _ := lo₂; exact E₂.pairwise_sort (· ≤ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ lo₂.le_antisymm _ _ h1 h2) hpair₁ hpair₂

/-- Under a nonexplosive graphical sample, membership in `boxSpikeEvents` reduces to `0 < τ ≤ t`. -/
theorem mem_boxSpikeEvents_le_iff {V : Type*} [DecidableEq V] {W : Finset V}
    {ω : NeuronClockSample V} {t : ℝ}
    (hlim : ∀ c : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    {p : NeuronClockIndex V × ℕ} :
    p ∈ boxSpikeEvents W ω t ↔
      ∃ i ∈ W, ∃ n : ℕ, p = (.inl i, n) ∧
        0 < streamArrival 1 n (ω (.inl i)) ∧ streamArrival 1 n (ω (.inl i)) ≤ t := by
  constructor
  · intro hp
    obtain ⟨i, hi, n, _, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hp
    exact ⟨i, hi, n, rfl, h0, hle⟩
  · rintro ⟨i, hi, n, rfl, h0, hle⟩
    have ht0 : 0 ≤ t := h0.le.trans hle
    have harr : arrival streamCoord (n + 1) (ω (.inl i)) ≤ t.toNNReal := by
      have : (arrival streamCoord (n + 1) (ω (.inl i)) : ℝ) ≤ (t.toNNReal : ℝ) := by
        rw [coe_arrival_streamCoord, Real.coe_toNNReal t ht0]
        rw [streamArrival_def, ite_eq_left one_pos, div_one] at hle
        exact hle
      exact_mod_cast this
    exact mem_boxSpikeEvents_iff.mpr
      ⟨i, hi, n, Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inl i))).mpr harr),
        rfl, h0, hle⟩

private lemma boxNeuronProcess_add_eq_neuronRestart {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] {γ s t : ℝ} (hγ : 0 ≤ γ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (W : Finset V) (η : NeuronConfig V) {ω : NeuronClockSample V}
    (hpos : ∀ (c : NeuronClockIndex V) (k : ℕ), 0 < ω c k)
    (hlim : ∀ c : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) :
    boxNeuronProcess G w γ W η ω (s + t) =
      boxNeuronProcess G w γ W (boxNeuronProcess G w γ W η ω s) (neuronRestart γ s ω) t := by
  classical
  let E_st := boxSpikeEvents W ω (s + t) ∪ boxLeakEvents G w γ W η ω (s + t)
  let E_s := boxSpikeEvents W ω s ∪ boxLeakEvents G w γ W η ω s
  let η_s := boxNeuronProcess G w γ W η ω s
  let S_s := boxSpikeEvents W ω s
  let S_st := boxSpikeEvents W ω (s + t)
  let S_r := boxSpikeEvents W (neuronRestart γ s ω) t
  let L_r := boxLeakEvents G w γ W η_s (neuronRestart γ s ω) t
  let E_r := S_r ∪ L_r
  let K_s := totalPotential η + lambdaSup G w * S_s.card
  let K_st := totalPotential η + lambdaSup G w * S_st.card
  let K_r := totalPotential η_s + lambdaSup G w * S_r.card
  let E_le := E_st.filter fun p ↦ clockArrivalTime γ ω p ≤ s
  let E_gt := E_st.filter fun p ↦ s < clockArrivalTime γ ω p
  have hSsub : S_s ⊆ S_st := fun p hp ↦ by
    obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hp
    exact (mem_boxSpikeEvents_le_iff hlim).mpr
      ⟨i, hi, n, rfl, h0, hle.trans (le_add_of_nonneg_right ht)⟩
  have hK_le : K_s ≤ K_st :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card hSsub)) _
  have hsplit :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_st.sort (· ≤ ·)) =
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_le.sort (· ≤ ·) ++ E_gt.sort (· ≤ ·)) := by
    let lo := neuronEventLinearOrder γ ω
    have heq := finset_sort_split_filter lo E_st (fun p ↦ clockArrivalTime γ ω p ≤ s)
      fun a _ b _ ha hb ↦ by
        rw [not_le] at hb
        let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
        have hlt_arr : clockArrivalTime γ ω a < clockArrivalTime γ ω b := lt_of_le_of_lt ha hb
        have hlt_key : neuronEventKey γ ω a < neuronEventKey γ ω b := by
          rcases a with ⟨ca, na⟩; rcases b with ⟨cb, nb⟩
          rcases ca with ia | ⟨ia, ka⟩ <;> rcases cb with ib | ⟨ib, kb⟩ <;>
            exact Prod.Lex.lt_iff.mpr (Or.inl hlt_arr)
        refine lt_of_le_of_ne hlt_key.le fun h ↦ ?_
        have hab : a = b := injective_neuronEventKey γ ω h
        subst hab; linarith
    have hgt_eq : E_st.filter (fun p ↦ ¬ clockArrivalTime γ ω p ≤ s) = E_gt := by
      ext p; simp [E_gt, not_le]
    rwa [hgt_eq] at heq
  have hEs_sub : E_s ⊆ E_le := by
    intro p hp
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hp with hpS | hpL
    · obtain ⟨i, hi, n, _, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
      exact ⟨Finset.mem_union_left _ (hSsub hpS), hle⟩
    · obtain ⟨i, hi, k, hk, n, _, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      have hposγ : 0 < γ := by
        by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      have hle' : streamArrival γ n (ω (.inr (i, k))) ≤ s + t :=
        hle.trans (le_add_of_nonneg_right ht)
      have harr : arrival streamCoord (n + 1) (ω (.inr (i, k))) ≤ (γ * (s + t)).toNNReal := by
        have : (arrival streamCoord (n + 1) (ω (.inr (i, k))) : ℝ) ≤
            ((γ * (s + t)).toNNReal : ℝ) := by
          rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hγ (add_nonneg hs ht))]
          rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle'
          nlinarith
        exact_mod_cast this
      exact ⟨Finset.mem_union_right _
        ((mem_boxLeakEvents_iff G w).mpr
          ⟨i, hi, k, hk.trans_le hK_le, n,
            Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr),
            rfl, h0, hle'⟩),
        hle⟩
  have hprefix :
      (let _ := neuronEventLinearOrder γ ω; (E_le.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η) =
        η_s := by
    let lo := neuronEventLinearOrder γ ω
    let q : NeuronClockIndex V × ℕ → Bool := fun p ↦ decide (p ∈ E_s)
    have hsf := finset_sort_eq_filter_of_subset' lo hEs_sub
    have hpot_le : totalPotential η +
        lambdaSup G w * ((E_le.sort (· ≤ ·)).filter fun p ↦ q p && p.1.isLeft).length ≤ K_s := by
      have hflt : (E_le.sort (· ≤ ·)).filter (fun p ↦ q p && p.1.isLeft) =
          (E_s.sort (· ≤ ·)).filter (fun p ↦ p.1.isLeft) := by
        calc (E_le.sort (· ≤ ·)).filter (fun p ↦ q p && p.1.isLeft)
            = ((E_le.sort (· ≤ ·)).filter q).filter (fun p ↦ p.1.isLeft) := by
              clear hsf hEs_sub hsplit
              induction (E_le.sort (· ≤ ·)) with
              | nil => rfl
              | cons a l ih =>
                by_cases ha : q a = true <;> by_cases hl : a.1.isLeft = true <;>
                  simp [ha, hl, ih]
          _ = (E_s.sort (· ≤ ·)).filter (fun p ↦ p.1.isLeft) := by
              dsimp only [q]; rw [← hsf]
      rw [hflt, count_isLeft_sort lo S_s (boxLeakEvents G w γ W η ω s)
        (fun p hp ↦ by obtain ⟨i, _, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hp; rfl)
        (fun p hp ↦ by obtain ⟨i, _, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hp; rfl)]
    have hnoop : ∀ p ∈ E_le.sort (· ≤ ·), q p = false →
        ∃ (i : V) (k n : ℕ), p = (.inr (i, k), n) ∧ K_s ≤ k := by
      intro p hp hqf
      rw [Finset.mem_sort, Finset.mem_filter] at hp
      have hpnot : p ∉ E_s := by simpa [q] using hqf
      rcases Finset.mem_union.mp hp.1 with hpS | hpL
      · obtain ⟨i, hi, n, rfl, h0, _⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
        exact absurd (Finset.mem_union_left _
          ((mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hp.2⟩)) hpnot
      · obtain ⟨i, hi, k, _, n, _, rfl, h0, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
        have hposγ : 0 < γ := by
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
        refine ⟨i, k, n, rfl, ?_⟩
        by_contra hltK
        have hk' : k < K_s := Nat.lt_of_not_le hltK
        have harr : arrival streamCoord (n + 1) (ω (.inr (i, k))) ≤ (γ * s).toNNReal := by
          have : (arrival streamCoord (n + 1) (ω (.inr (i, k))) : ℝ) ≤
              ((γ * s).toNNReal : ℝ) := by
            rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hγ hs)]
            have hle_s : streamArrival γ n (ω (.inr (i, k))) ≤ s := hp.2
            rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle_s
            linarith
          exact_mod_cast this
        exact hpnot (Finset.mem_union_right _ ((mem_boxLeakEvents_iff G w).mpr
          ⟨i, hi, k, hk', n,
            Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr),
            rfl, h0, hp.2⟩))
    have heq := foldl_filter_of_noop_leak G w W q K_s (E_le.sort (· ≤ ·)) η hpot_le hnoop
    dsimp only [q] at heq
    rw [heq, ← hsf]
    rfl
  let mapEv : NeuronClockIndex V × ℕ → NeuronClockIndex V × ℕ
    | (.inl i, n) => (.inl i, renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n)
    | (.inr (i, k), n) =>
      (.inr (i, k), renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n)
  have hmap_fst (p : NeuronClockIndex V × ℕ) : (mapEv p).1 = p.1 := by
    rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
  have hmap_inj : Function.Injective mapEv := by
    rintro ⟨c₁, n₁⟩ ⟨c₂, n₂⟩ h
    rcases c₁ with i₁ | ⟨i₁, k₁⟩ <;> rcases c₂ with i₂ | ⟨i₂, k₂⟩
    · simp only [mapEv, Prod.mk.injEq, Sum.inl.injEq] at h
      rcases h with ⟨rfl, hn⟩; congr 1; omega
    · simp only [mapEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [mapEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [mapEv, Prod.mk.injEq, Sum.inr.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hn⟩; congr 1; omega
  have hlim_r (c : NeuronClockIndex V) :
      Tendsto (fun n ↦ arrival streamCoord n (neuronRestart γ s ω c)) atTop atTop := by
    rcases c with i | ⟨i, k⟩
    · exact tendsto_arrival_streamRestart_atTop (hlim (.inl i))
    · exact tendsto_arrival_streamRestart_atTop (hlim (.inr (i, k)))
  have hSr_img : S_r.image mapEv = S_st.filter fun p ↦ s < clockArrivalTime γ ω p := by
    ext p
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨c, n⟩, hr, rfl⟩
      obtain ⟨i, hi, n', hEq, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim_r).mp hr
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rw [neuronRestart_inl] at h0 hle
      have hadd := add_streamArrival_streamRestart_eq one_pos hs (hlim (.inl i)) n
      simp only [one_mul] at hadd
      have h0' : 0 < streamArrival 1
          (renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n) (ω (.inl i)) := by
        rw [← hadd]; exact add_pos_of_nonneg_of_pos hs h0
      have hs' : s < streamArrival 1
          (renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n) (ω (.inl i)) := by
        rw [← hadd]; linarith
      have hle' : streamArrival 1
          (renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n) (ω (.inl i)) ≤ s + t := by
        rw [← hadd]; linarith
      exact ⟨(mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, _, rfl, h0', hle'⟩, hs'⟩
    · rintro ⟨hp, hgt⟩
      obtain ⟨i, hi, m, rfl, _, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hp
      have hm_ge : renewalCountNat streamCoord s.toNNReal (ω (.inl i)) ≤ m := by
        by_contra hlt
        have hm1 : m + 1 ≤ renewalCountNat streamCoord s.toNNReal (ω (.inl i)) :=
          Nat.succ_le_of_lt (not_le.mp hlt)
        have harr := (le_renewalCountNat_iff (hlim (.inl i))).mp hm1
        have hle_s : streamArrival 1 m (ω (.inl i)) ≤ s := by
          rw [streamArrival_def, ite_eq_left one_pos, div_one, ← coe_arrival_streamCoord]
          have : (arrival streamCoord (m + 1) (ω (.inl i)) : ℝ) ≤ (s.toNNReal : ℝ) := by
            exact_mod_cast harr
          rwa [Real.coe_toNNReal s hs] at this
        rw [clockArrivalTime_inl] at hgt
        linarith
      let n := m - renewalCountNat streamCoord s.toNNReal (ω (.inl i))
      have hadd := add_streamArrival_streamRestart_eq one_pos hs (hlim (.inl i)) n
      simp only [one_mul] at hadd
      have hm_eq : renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n = m :=
        Nat.add_sub_of_le hm_ge
      rw [hm_eq] at hadd
      rw [clockArrivalTime_inl] at hgt
      have h0' : 0 < streamArrival 1 n (neuronRestart γ s ω (.inl i)) := by
        rw [neuronRestart_inl]; linarith
      have hle' : streamArrival 1 n (neuronRestart γ s ω (.inl i)) ≤ t := by
        rw [neuronRestart_inl]; linarith
      exact ⟨(.inl i, n), (mem_boxSpikeEvents_le_iff hlim_r).mpr ⟨i, hi, n, rfl, h0', hle'⟩,
        by simp [mapEv, hm_eq]⟩
  have hSr_card : S_s.card + S_r.card = S_st.card := by
    have hSs_eq : S_s = S_st.filter fun p ↦ clockArrivalTime γ ω p ≤ s := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · intro hp
        obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hp
        exact ⟨hSsub hp, hle⟩
      · rintro ⟨hp, hle⟩
        obtain ⟨i, hi, n, rfl, h0, _⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hp
        exact (mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle⟩
    have hnot : S_st.filter (fun p ↦ ¬ clockArrivalTime γ ω p ≤ s) =
        S_st.filter fun p ↦ s < clockArrivalTime γ ω p := by
      ext p; simp [not_le]
    rw [← Finset.card_image_of_injective S_r hmap_inj, hSr_img, hSs_eq, ← hnot]
    exact Finset.card_filter_add_card_filter_not (s := S_st)
      (p := fun p ↦ clockArrivalTime γ ω p ≤ s)
  have hKr_le : K_r ≤ K_st := by
    have hηs := totalPotential_boxNeuronProcess_le G w γ W η ω s
    dsimp only [K_r, K_st, K_s] at hηs ⊢
    nlinarith [hSr_card]
  have hEr_sub : E_r.image mapEv ⊆ E_gt := by
    intro q hq
    rw [Finset.mem_image] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hp with hpS | hpL
    · have hm : mapEv p ∈ S_r.image mapEv := Finset.mem_image_of_mem mapEv hpS
      rw [hSr_img, Finset.mem_filter] at hm
      exact ⟨Finset.mem_union_left _ hm.1, hm.2⟩
    · obtain ⟨i, hi, k, hk, n, _, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      have hposγ : 0 < γ := by
        by_contra hnp
        rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      have hadd := add_streamArrival_streamRestart_eq hposγ hs (hlim (.inr (i, k))) n
      have h0' : 0 < streamArrival γ
          (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n)
          (ω (.inr (i, k))) := by
        rw [← hadd]; exact add_pos_of_nonneg_of_pos hs h0
      have hs' : s < streamArrival γ
          (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n)
          (ω (.inr (i, k))) := by
        rw [neuronRestart_inr] at h0; rw [← hadd]; linarith
      have hle' : streamArrival γ
          (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n)
          (ω (.inr (i, k))) ≤ s + t := by
        rw [neuronRestart_inr] at hle; rw [← hadd]; linarith
      have harr : arrival streamCoord
          (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n + 1)
          (ω (.inr (i, k))) ≤ (γ * (s + t)).toNNReal := by
        have : (arrival streamCoord
            (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n + 1)
            (ω (.inr (i, k))) : ℝ) ≤ ((γ * (s + t)).toNNReal : ℝ) := by
          rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hγ (add_nonneg hs ht))]
          rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle'
          nlinarith
        exact_mod_cast this
      exact ⟨Finset.mem_union_right _ ((mem_boxLeakEvents_iff G w).mpr
        ⟨i, hi, k, hk.trans_le hKr_le, _,
          Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr),
          rfl, h0', hle'⟩), hs'⟩
  have hadd_arr (p : NeuronClockIndex V × ℕ) (hp : p ∈ E_r) :
      clockArrivalTime γ ω (mapEv p) = s + clockArrivalTime γ (neuronRestart γ s ω) p := by
    rcases Finset.mem_union.mp hp with hpS | hpL
    · obtain ⟨i, _, n, _, rfl, _, _⟩ := mem_boxSpikeEvents_iff.mp hpS
      simpa [one_mul, mapEv] using
        (add_streamArrival_streamRestart_eq one_pos hs (hlim (.inl i)) n).symm
    · obtain ⟨i, _, k, _, n, _, rfl, h0, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      have hposγ : 0 < γ := by
        by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      simpa [mapEv] using (add_streamArrival_streamRestart_eq hposγ hs (hlim (.inr (i, k))) n).symm
  have hord : ∀ a ∈ E_r, ∀ b ∈ E_r,
      (neuronEventLinearOrder γ (neuronRestart γ s ω)).le a b ↔
        (neuronEventLinearOrder γ ω).le (mapEv a) (mapEv b) := by
    intro a ha b hb
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    change neuronEventKey γ (neuronRestart γ s ω) a ≤ neuronEventKey γ (neuronRestart γ s ω) b ↔
      neuronEventKey γ ω (mapEv a) ≤ neuronEventKey γ ω (mapEv b)
    have hkey_le (ω' : NeuronClockSample V) (p q : NeuronClockIndex V × ℕ) :
        neuronEventKey γ ω' p ≤ neuronEventKey γ ω' q ↔
          clockArrivalTime γ ω' p < clockArrivalTime γ ω' q ∨
            (clockArrivalTime γ ω' p = clockArrivalTime γ ω' q ∧
              (match p.1 with
              | .inl i => toLex (false, toLex (i, toLex (0, p.2)))
              | .inr (i, k) => toLex (true, toLex (i, toLex (k, p.2)))) ≤
              (match q.1 with
              | .inl i => toLex (false, toLex (i, toLex (0, q.2)))
              | .inr (i, k) => toLex (true, toLex (i, toLex (k, q.2))))) := by
      have h1 : neuronEventKey γ ω' p = toLex (clockArrivalTime γ ω' p,
          match p.1 with
          | .inl i => toLex (false, toLex (i, toLex (0, p.2)))
          | .inr (i, k) => toLex (true, toLex (i, toLex (k, p.2)))) := by
        rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
      have h2 : neuronEventKey γ ω' q = toLex (clockArrivalTime γ ω' q,
          match q.1 with
          | .inl i => toLex (false, toLex (i, toLex (0, q.2)))
          | .inr (i, k) => toLex (true, toLex (i, toLex (k, q.2)))) := by
        rcases q with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
      rw [h1, h2]
      exact Prod.Lex.toLex_le_toLex
    rw [hkey_le _ a b, hkey_le _ (mapEv a) (mapEv b), hadd_arr a ha, hadd_arr b hb]
    by_cases hcab : a.1 = b.1
    · rcases a with ⟨ca, na⟩; rcases b with ⟨cb, nb⟩
      dsimp only at hcab
      subst hcab
      have hposγ_if : ∀ i k, (.inr (i, k) : NeuronClockIndex V) = ca → 0 < γ := by
        intro i k hca
        rcases Finset.mem_union.mp ha with haS | haL
        · obtain ⟨_, _, _, _, hEq, _⟩ := mem_boxSpikeEvents_iff.mp haS
          rw [← hca] at hEq; cases (Prod.mk.inj hEq).1
        · obtain ⟨_, _, _, _, _, _, _, h0, _⟩ := (mem_boxLeakEvents_iff G w).mp haL
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      have hr : 0 < match ca with | .inl _ => (1 : ℝ) | .inr _ => γ := by
        rcases ca with i | ⟨i, k⟩
        · exact one_pos
        · exact hposγ_if i k rfl
      have hcmp (n₁ n₂ : ℕ) (h12 : n₁ < n₂)
          (h1 : (ca, n₁) ∈ E_r) (h2 : (ca, n₂) ∈ E_r) :
          clockArrivalTime γ (neuronRestart γ s ω) (ca, n₁) <
            clockArrivalTime γ (neuronRestart γ s ω) (ca, n₂) := by
        have hlt_orig : clockArrivalTime γ ω (mapEv (ca, n₁)) <
            clockArrivalTime γ ω (mapEv (ca, n₂)) := by
          rcases ca with i | ⟨i, k⟩
          · exact strictMono_streamArrival_of_pos one_pos (hpos (.inl i))
              (Nat.add_lt_add_left h12 _)
          · exact strictMono_streamArrival_of_pos hr (hpos (.inr (i, k)))
              (Nat.add_lt_add_left h12 _)
        rw [hadd_arr (ca, n₁) h1, hadd_arr (ca, n₂) h2] at hlt_orig
        linarith
      rcases lt_trichotomy na nb with hlt | rfl | hgt
      · have hc := hcmp na nb hlt ha hb
        simp [hc, hc.ne, add_lt_add_iff_left]
      · simp
      · have hc := hcmp nb na hgt hb ha
        simp [hc.not_gt, hc.ne', add_lt_add_iff_left]
    · have htag_iff :
          ((match a.1 with
            | .inl i => toLex (false, toLex (i, toLex (0, a.2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, a.2)))) ≤
            (match b.1 with
            | .inl i => toLex (false, toLex (i, toLex (0, b.2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, b.2))))) ↔
          ((match (mapEv a).1 with
            | .inl i => toLex (false, toLex (i, toLex (0, (mapEv a).2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, (mapEv a).2)))) ≤
            (match (mapEv b).1 with
            | .inl i => toLex (false, toLex (i, toLex (0, (mapEv b).2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, (mapEv b).2))))) := by
        rcases a with ⟨ca, na⟩; rcases b with ⟨cb, nb⟩
        rcases ca with ia | ⟨ia, ka⟩ <;> rcases cb with ib | ⟨ib, kb⟩ <;> simp only [mapEv]
        · have hne : ia ≠ ib := fun h ↦ hcab (congrArg Sum.inl h)
          simp only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, false_and, false_or, true_and,
            hne]
        · simp [Prod.Lex.toLex_le_toLex]
        · simp [Prod.Lex.toLex_le_toLex]
        · have hne : (ia, ka) ≠ (ib, kb) := fun h ↦ hcab (congrArg Sum.inr h)
          by_cases hia : ia = ib
          · subst hia
            have hkne : ka ≠ kb := fun h ↦ hne (congrArg (Prod.mk ia) h)
            simp [Prod.Lex.toLex_le_toLex, hkne]
          · simp [Prod.Lex.toLex_le_toLex, hia]
      simp only [add_lt_add_iff_left, add_left_cancel_iff, htag_iff]
  have hsuffix :
      (let _ := neuronEventLinearOrder γ ω; (E_gt.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η_s) =
        boxNeuronProcess G w γ W η_s (neuronRestart γ s ω) t := by
    let lo := neuronEventLinearOrder γ ω
    let q : NeuronClockIndex V × ℕ → Bool := fun p ↦ decide (p ∈ E_r.image mapEv)
    have hsf := finset_sort_eq_filter_of_subset' lo hEr_sub
    have hmap_sort := sort_eq_map_of_order (neuronEventLinearOrder γ (neuronRestart γ s ω)) lo
      E_r (E_r.image mapEv) mapEv hmap_inj (fun b ↦ Finset.mem_image) hord
    have hpot_le : totalPotential η_s +
        lambdaSup G w * ((E_gt.sort (· ≤ ·)).filter fun p ↦ q p && p.1.isLeft).length ≤ K_r := by
      have hflt : (E_gt.sort (· ≤ ·)).filter (fun p ↦ q p && p.1.isLeft) =
          ((let _ := neuronEventLinearOrder γ (neuronRestart γ s ω);
            E_r.sort (· ≤ ·)).map mapEv).filter (fun p ↦ p.1.isLeft) := by
        calc (E_gt.sort (· ≤ ·)).filter (fun p ↦ q p && p.1.isLeft)
            = ((E_gt.sort (· ≤ ·)).filter q).filter (fun p ↦ p.1.isLeft) := by
              clear hsf hEr_sub hmap_sort hsplit
              induction (E_gt.sort (· ≤ ·)) with
              | nil => rfl
              | cons a l ih =>
                by_cases ha : q a = true <;> by_cases hl : a.1.isLeft = true <;>
                  simp [ha, hl, ih]
          _ = ((E_r.image mapEv).sort (· ≤ ·)).filter (fun p ↦ p.1.isLeft) := by
              dsimp only [q]; rw [← hsf]
          _ = ((let _ := neuronEventLinearOrder γ (neuronRestart γ s ω);
                E_r.sort (· ≤ ·)).map mapEv).filter (fun p ↦ p.1.isLeft) := by rw [← hmap_sort]
      have hlen :
          (((let _ := neuronEventLinearOrder γ (neuronRestart γ s ω);
            E_r.sort (· ≤ ·)).map mapEv).filter (fun p ↦ p.1.isLeft)).length =
          ((let _ := neuronEventLinearOrder γ (neuronRestart γ s ω);
            E_r.sort (· ≤ ·)).filter (fun p ↦ p.1.isLeft)).length := by
        clear hsf hEr_sub hmap_sort hsplit
        induction (let _ := neuronEventLinearOrder γ (neuronRestart γ s ω); E_r.sort (· ≤ ·)) with
        | nil => rfl
        | cons a l ih =>
          simp only [List.map_cons, List.filter_cons, hmap_fst a]
          cases ha : a.1.isLeft <;> simp [ih]
      rw [hflt, hlen]
      dsimp only [E_r]
      rw [count_isLeft_sort (neuronEventLinearOrder γ (neuronRestart γ s ω)) S_r L_r
        (fun p hp ↦ by obtain ⟨i, _, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hp; rfl)
        (fun p hp ↦ by obtain ⟨i, _, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hp; rfl)]
    have hnoop : ∀ p ∈ E_gt.sort (· ≤ ·), q p = false →
        ∃ (i : V) (k n : ℕ), p = (.inr (i, k), n) ∧ K_r ≤ k := by
      intro p hp hqf
      rw [Finset.mem_sort, Finset.mem_filter] at hp
      have hpnot : p ∉ E_r.image mapEv := by simpa [q] using hqf
      rcases Finset.mem_union.mp hp.1 with hpS | hpL
      · have hmem : p ∈ S_r.image mapEv := by
          rw [hSr_img, Finset.mem_filter]
          exact ⟨hpS, hp.2⟩
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨a, ha, rfl⟩
        exact absurd (Finset.mem_image_of_mem mapEv (Finset.mem_union_left _ ha)) hpnot
      · obtain ⟨i, hi, k, _, m, _, rfl, h0, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
        have hposγ : 0 < γ := by
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
        refine ⟨i, k, m, rfl, ?_⟩
        by_contra hltK
        have hk' : k < K_r := Nat.lt_of_not_le hltK
        let N := renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k)))
        have hm_ge : N ≤ m := by
          by_contra hlt
          have hm1 : m + 1 ≤ N := Nat.succ_le_of_lt (not_le.mp hlt)
          have harr := (le_renewalCountNat_iff (hlim (.inr (i, k)))).mp hm1
          have hle_s : streamArrival γ m (ω (.inr (i, k))) ≤ s := by
            rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ, ← coe_arrival_streamCoord]
            have : (arrival streamCoord (m + 1) (ω (.inr (i, k))) : ℝ) ≤
                ((γ * s).toNNReal : ℝ) := by
              exact_mod_cast harr
            rw [Real.coe_toNNReal _ (mul_nonneg hγ hs)] at this
            linarith
          have hgt_s : s < streamArrival γ m (ω (.inr (i, k))) := hp.2
          linarith
        let n := m - N
        have hadd := add_streamArrival_streamRestart_eq hposγ hs (hlim (.inr (i, k))) n
        have hm_eq : N + n = m := Nat.add_sub_of_le hm_ge
        dsimp only [N] at hm_eq
        rw [hm_eq] at hadd
        have hgt_s : s < streamArrival γ m (ω (.inr (i, k))) := hp.2
        have h0' : 0 < streamArrival γ n (neuronRestart γ s ω (.inr (i, k))) := by
          rw [neuronRestart_inr]; linarith
        have hle' : streamArrival γ n (neuronRestart γ s ω (.inr (i, k))) ≤ t := by
          rw [neuronRestart_inr]; linarith
        have harr : arrival streamCoord (n + 1) (neuronRestart γ s ω (.inr (i, k))) ≤
            (γ * t).toNNReal := by
          have : (arrival streamCoord (n + 1) (neuronRestart γ s ω (.inr (i, k))) : ℝ) ≤
              ((γ * t).toNNReal : ℝ) := by
            rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hγ ht)]
            rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle'
            linarith
          exact_mod_cast this
        have hmem_L : (.inr (i, k), n) ∈ L_r := (mem_boxLeakEvents_iff G w).mpr
          ⟨i, hi, k, hk', n,
            Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim_r (.inr (i, k)))).mpr harr),
            rfl, h0', hle'⟩
        have hmap_eq : mapEv (.inr (i, k), n) = (.inr (i, k), m) := by
          simp [mapEv, hm_eq]
        exact hpnot (hmap_eq ▸ Finset.mem_image_of_mem mapEv (Finset.mem_union_right _ hmem_L))
    have heq := foldl_filter_of_noop_leak G w W q K_r (E_gt.sort (· ≤ ·)) η_s hpot_le hnoop
    dsimp only [q] at heq
    rw [heq, ← hsf, ← hmap_sort, foldl_map_applyBoxEvent G w W mapEv hmap_fst]
    rfl
  rw [boxNeuronProcess_def]
  change (let _ := neuronEventLinearOrder γ ω; E_st.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η =
    boxNeuronProcess G w γ W η_s (neuronRestart γ s ω) t
  rw [hsplit, List.foldl_append, hprefix, hsuffix]

/-- Almost surely under `neuronGraphicalMeasure V`, `neuronProcess` satisfies the deterministic-time
Markov restart identity at time `s + t` simultaneously for all `η : NeuronConfig V`. -/
theorem ae_neuronProcess_add_eq_neuronRestart {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) {γ s t : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s)
    (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ η : NeuronConfig V,
      neuronProcess G w γ η ω (s + t) =
        neuronProcess G w γ (neuronProcess G w γ η ω s) (neuronRestart γ s ω) t := by
  have hreg : ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ω ∈ GoodNeuronSample V ∧
      ∀ (η : NeuronConfig V) (T : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ u ≤ T,
        boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω u =
          neuronProcess G w γ η ω u :=
    ae_mem_goodNeuronSample.and (ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ)
  have hreg_r := (measurePreserving_neuronRestart (V := V) γ s).quasiMeasurePreserving.ae hreg
  filter_upwards [hreg, hreg_r] with ω ⟨hgood, hstab⟩ ⟨_, hstab_r⟩ η
  let η_s := neuronProcess G w γ η ω s
  obtain ⟨N₁, hN₁⟩ := hstab η (s + t)
  obtain ⟨N₂, hN₂⟩ := hstab_r η_s t
  obtain ⟨N₃, hN₃⟩ := exists_subset_canonExhaustion (η.support ∪ η_s.support)
  let N := max (max N₁ N₂) N₃
  let W := canonExhaustion V N
  have hsub1 : η.support ⊆ W :=
    Finset.subset_union_left.trans (hN₃.trans (canonExhaustion_mono V (le_max_right _ _)))
  have hsub2 : η_s.support ⊆ W :=
    Finset.subset_union_right.trans (hN₃.trans (canonExhaustion_mono V (le_max_right _ _)))
  have hW1 : canonExhaustion V N ∪ η.support = W := Finset.union_eq_left.mpr hsub1
  have hW2 : canonExhaustion V N ∪ η_s.support = W := Finset.union_eq_left.mpr hsub2
  have h1 : boxNeuronProcess G w γ W η ω (s + t) = neuronProcess G w γ η ω (s + t) := by
    rw [← hW1]
    exact hN₁ N ((le_max_left N₁ N₂).trans (le_max_left _ _)) (s + t) le_rfl
  have h2 : boxNeuronProcess G w γ W η ω s = η_s := by
    rw [← hW1]
    exact hN₁ N ((le_max_left N₁ N₂).trans (le_max_left _ _)) s (le_add_of_nonneg_right ht)
  have h3 : boxNeuronProcess G w γ W η_s (neuronRestart γ s ω) t =
      neuronProcess G w γ η_s (neuronRestart γ s ω) t := by
    rw [← hW2]
    exact hN₂ N ((le_max_right N₁ N₂).trans (le_max_left _ _)) t le_rfl
  rw [← h1, ← h3, ← h2]
  exact boxNeuronProcess_add_eq_neuronRestart G w hγ hs ht W η
    (mem_goodNeuronSample_iff.mp hgood).1 (mem_goodNeuronSample_iff.mp hgood).2.1

end RegularityAndMarkov

end Papers.arxiv_2102_03416
