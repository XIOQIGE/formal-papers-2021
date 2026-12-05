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

public import Papers.arxiv_2102_03416.BinaryProcess

import Mathlib.Data.Finsupp.Encodable
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Markov Restart, Survival Events, Critical Parameters, and Subgraph Dominance for `η_t`

This module proves Markov restart, right-continuity, and zero absorption for `etaProcess`, defines
its survival events and critical leakage parameters `γ₁` and `γ₂`, proves the comparisons
`γ₁ ≤ γ_l` and `γ₂ ≤ γ_g`, and proves subgraph embedding monotonicity along `ι : H ↪g G`.

## Main declarations

* `Papers.«arxiv-2102.03416».ae_etaProcess_add_eq_neuronRestart`,
  `Papers.«arxiv-2102.03416».ae_rightContinuous_etaProcess`,
  `Papers.«arxiv-2102.03416».ae_etaProcess_eq_zero_of_le`: Markov restart, right-continuity, and
  zero absorption for `etaProcess`.
* `Papers.«arxiv-2102.03416».etaGlobalSurvivalEvent`,
  `Papers.«arxiv-2102.03416».etaLocalSurvivalEvent`,
  `Papers.«arxiv-2102.03416».probEtaGlobalSurvival`,
  `Papers.«arxiv-2102.03416».probEtaLocalSurvival`,
  `Papers.«arxiv-2102.03416».gammaEtaLocal`, `Papers.«arxiv-2102.03416».gammaEtaGlobal`,
  `Papers.«arxiv-2102.03416».gammaEtaLocal_le_gammaLocal`,
  `Papers.«arxiv-2102.03416».gammaEtaGlobal_le_gammaGlobal`: survival probabilities, critical values
  $\gamma_1, \gamma_2$, and comparisons with $\gamma_l, \gamma_g$.
* `Papers.«arxiv-2102.03416».ae_etaProcess_comap_le`,
  `Papers.«arxiv-2102.03416».probEtaLocalSurvival_le_of_embedding`: subgraph embedding monotonicity.

## Source correspondence

* `main.tex`: Section `\label{SEC3}` (coupling `\eqref{d1}`,
  Proposition `\label{Prop3}`, `Application`, and Proposition `\label{prop4}` subgraph comparison).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

section EtaProperties

private lemma finset_sort_split_filter_eta {α : Type*} (lo : LinearOrder α)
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

private lemma sort_eq_map_of_order' {α β : Type*} (lo₁ : LinearOrder α) (lo₂ : LinearOrder β)
    (E₁ : Finset α) (E₂ : Finset β) (f : α → β) (hf : Function.Injective f)
    (himg : ∀ b, b ∈ E₂ ↔ ∃ a ∈ E₁, f a = b)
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

private lemma foldl_map_applyEtaBoxEvent {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (W : Finset V) (f : NeuronClockIndex V × ℕ → NeuronClockIndex V × ℕ)
    (hf : ∀ p, (f p).1 = p.1) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (η : NeuronConfig V),
      (l.map f).foldl (applyEtaBoxEvent G W) η = l.foldl (applyEtaBoxEvent G W) η
  | [], _ => rfl
  | p :: l, η => by
    have hstep : applyEtaBoxEvent G W η (f p) = applyEtaBoxEvent G W η p := by
      have hf' : (f p).1 = p.1 := hf p
      rcases h1 : f p with ⟨c', n'⟩
      rcases p with ⟨c, n⟩
      have hc : c' = c := by rw [h1] at hf'; exact hf'
      subst c'
      rcases c with i | ⟨i, k⟩ <;> simp
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep]
    exact foldl_map_applyEtaBoxEvent G W f hf l _

private lemma streamPartialSum_eq_finsetSum' (n : ℕ) (w : ℕ → ℝ) :
    streamPartialSum n w = ∑ k ∈ Finset.range n, max (w k) 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [Finset.sum_range_succ, ih]

private lemma tendsto_arrival_streamRestart_atTop' {a : ℝ≥0} {w : ℕ → ℝ}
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

private lemma add_streamArrival_streamRestart_eq' {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) (n : ℕ) :
    s + streamArrival r n (streamRestart (r * s).toNNReal w) =
      streamArrival r (renewalCountNat streamCoord (r * s).toNNReal w + n) w := by
  let t : ℝ≥0 := (r * s).toNNReal
  have ht_coe : (t : ℝ) = r * s := Real.coe_toNNReal (r * s) (mul_nonneg hr.le hs)
  have hpart : streamPartialSum (n + 1) (streamRestart t w) =
      (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ) := by
    rw [streamPartialSum_eq_finsetSum']
    simp only [arrival_def, NNReal.coe_sum, streamRestart_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ max_eq_left (NNReal.coe_nonneg _)
  rw [streamArrival_def, ite_eq_left hr, streamArrival_def, ite_eq_left hr, hpart]
  have hadd := congrArg NNReal.toReal (add_arrival_renewalRestart hlim t n)
  simp only [NNReal.coe_add, ht_coe, coe_arrival_streamCoord] at hadd
  rw [show s + (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ) / r =
      (r * s + (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ)) / r by field_simp, hadd]

private lemma strictMono_streamArrival_of_pos' {rate : ℝ} (hr : 0 < rate) {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k) : StrictMono fun n ↦ streamArrival rate n w :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [streamArrival_def, ite_eq_left hr, streamArrival_def, ite_eq_left hr,
      streamPartialSum_succ (n + 1)]
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (lt_max_of_lt_left (hpos (n + 1)))) hr

private lemma etaBoxProcess_add_eq_neuronRestart {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] {γ s t : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) (ht : 0 ≤ t) (W : Finset V)
    (η : NeuronConfig V) {ω : NeuronClockSample V}
    (hpos : ∀ (c : NeuronClockIndex V) (k : ℕ), 0 < ω c k)
    (hlim : ∀ c : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop) :
    etaBoxProcess G γ W η ω (s + t) =
      etaBoxProcess G γ W (etaBoxProcess G γ W η ω s) (neuronRestart γ s ω) t := by
  classical
  let E_st := boxSpikeEvents W ω (s + t) ∪ etaBoxLeakEvents γ W ω (s + t)
  let E_s := boxSpikeEvents W ω s ∪ etaBoxLeakEvents γ W ω s
  let η_s := etaBoxProcess G γ W η ω s
  let E_r := boxSpikeEvents W (neuronRestart γ s ω) t ∪
    etaBoxLeakEvents γ W (neuronRestart γ s ω) t
  let E_le := E_st.filter fun p ↦ clockArrivalTime γ ω p ≤ s
  let E_gt := E_st.filter fun p ↦ s < clockArrivalTime γ ω p
  have hsplit :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_st.sort (· ≤ ·)) =
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_le.sort (· ≤ ·) ++ E_gt.sort (· ≤ ·)) := by
    let lo := neuronEventLinearOrder γ ω
    have heq := finset_sort_split_filter_eta lo E_st (fun p ↦ clockArrivalTime γ ω p ≤ s)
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
  have hEle_eq : E_le = E_s := by
    ext p
    simp only [E_le, E_st, E_s, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpS | hpL, hle⟩
      · obtain ⟨i, hi, n, rfl, h0, _⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
        exact Or.inl ((mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle⟩)
      · obtain ⟨i, hi, n, rfl, h0, _⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hpL
        exact Or.inr ((mem_etaBoxLeakEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle⟩)
    · rintro (hpS | hpL)
      · obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
        exact ⟨Or.inl ((mem_boxSpikeEvents_le_iff hlim).mpr
          ⟨i, hi, n, rfl, h0, hle.trans (le_add_of_nonneg_right ht)⟩), hle⟩
      · obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hpL
        exact ⟨Or.inr ((mem_etaBoxLeakEvents_le_iff hlim).mpr
          ⟨i, hi, n, rfl, h0, hle.trans (le_add_of_nonneg_right ht)⟩), hle⟩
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
    rcases c with i | ⟨i, k⟩ <;> exact tendsto_arrival_streamRestart_atTop' (hlim _)
  have hEr_img : ∀ b, b ∈ E_gt ↔ ∃ a ∈ E_r, mapEv a = b := by
    intro q
    simp only [E_gt, E_st, E_r, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hqS | hqL, hgt⟩
      · obtain ⟨i, hi, m, rfl, _, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hqS
        have hm_ge : renewalCountNat streamCoord s.toNNReal (ω (.inl i)) ≤ m := by
          by_contra hlt
          have harr := (le_renewalCountNat_iff (hlim (.inl i))).mp
            (Nat.succ_le_of_lt (not_le.mp hlt))
          have hle_s : streamArrival 1 m (ω (.inl i)) ≤ s := by
            rw [streamArrival_def, ite_eq_left one_pos, div_one, ← coe_arrival_streamCoord]
            have : (arrival streamCoord (m + 1) (ω (.inl i)) : ℝ) ≤ (s.toNNReal : ℝ) := by
              exact_mod_cast harr
            rwa [Real.coe_toNNReal s hs] at this
          rw [clockArrivalTime_inl] at hgt; linarith
        let n := m - renewalCountNat streamCoord s.toNNReal (ω (.inl i))
        have hadd := add_streamArrival_streamRestart_eq' one_pos hs (hlim (.inl i)) n
        simp only [one_mul] at hadd
        have hm_eq : renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n = m :=
          Nat.add_sub_of_le hm_ge
        rw [hm_eq] at hadd; rw [clockArrivalTime_inl] at hgt
        exact ⟨(.inl i, n), Or.inl ((mem_boxSpikeEvents_le_iff hlim_r).mpr
          ⟨i, hi, n, rfl, by rw [neuronRestart_inl]; linarith,
            by rw [neuronRestart_inl]; linarith⟩), by simp [mapEv, hm_eq]⟩
      · obtain ⟨i, hi, m, rfl, h0, hle⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hqL
        have hposγ : 0 < γ := by
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
        have hm_ge : renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, 0))) ≤ m := by
          by_contra hlt
          have harr := (le_renewalCountNat_iff (hlim (.inr (i, 0)))).mp
            (Nat.succ_le_of_lt (not_le.mp hlt))
          have hle_s : streamArrival γ m (ω (.inr (i, 0))) ≤ s := by
            rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ, ← coe_arrival_streamCoord]
            have : (arrival streamCoord (m + 1) (ω (.inr (i, 0))) : ℝ) ≤
                ((γ * s).toNNReal : ℝ) := by exact_mod_cast harr
            rw [Real.coe_toNNReal _ (mul_nonneg hγ hs)] at this; linarith
          rw [clockArrivalTime_inr] at hgt; linarith
        let n := m - renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, 0)))
        have hadd := add_streamArrival_streamRestart_eq' hposγ hs (hlim (.inr (i, 0))) n
        have hm_eq : renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, 0))) + n = m :=
          Nat.add_sub_of_le hm_ge
        rw [hm_eq] at hadd; rw [clockArrivalTime_inr] at hgt
        exact ⟨(.inr (i, 0), n), Or.inr ((mem_etaBoxLeakEvents_le_iff hlim_r).mpr
          ⟨i, hi, n, rfl, by rw [neuronRestart_inr]; linarith,
            by rw [neuronRestart_inr]; linarith⟩), by simp [mapEv, hm_eq]⟩
    · rintro ⟨p, hpS | hpL, rfl⟩
      · obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim_r).mp hpS
        rw [neuronRestart_inl] at h0 hle
        have hadd := add_streamArrival_streamRestart_eq' one_pos hs (hlim (.inl i)) n
        simp only [one_mul] at hadd
        exact ⟨Or.inl ((mem_boxSpikeEvents_le_iff hlim).mpr
          ⟨i, hi, _, rfl, by rw [← hadd]; linarith, by rw [← hadd]; linarith⟩),
          by rw [clockArrivalTime_inl, ← hadd]; linarith⟩
      · obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_etaBoxLeakEvents_le_iff hlim_r).mp hpL
        rw [neuronRestart_inr] at h0 hle
        have hposγ : 0 < γ := by
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
        have hadd := add_streamArrival_streamRestart_eq' hposγ hs (hlim (.inr (i, 0))) n
        exact ⟨Or.inr ((mem_etaBoxLeakEvents_le_iff hlim).mpr
          ⟨i, hi, _, rfl, by rw [← hadd]; linarith, by rw [← hadd]; linarith⟩),
          by rw [clockArrivalTime_inr, ← hadd]; linarith⟩
  have hadd_arr (p : NeuronClockIndex V × ℕ) (hp : p ∈ E_r) :
      clockArrivalTime γ ω (mapEv p) = s + clockArrivalTime γ (neuronRestart γ s ω) p := by
    rcases Finset.mem_union.mp hp with hpS | hpL
    · obtain ⟨i, _, n, _, rfl, _, _⟩ := mem_boxSpikeEvents_iff.mp hpS
      simpa [one_mul, mapEv] using
        (add_streamArrival_streamRestart_eq' one_pos hs (hlim (.inl i)) n).symm
    · obtain ⟨i, _, n, _, rfl, h0, _⟩ := mem_etaBoxLeakEvents_iff.mp hpL
      have hposγ : 0 < γ := by
        by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      simpa [mapEv] using (add_streamArrival_streamRestart_eq' hposγ hs (hlim (.inr (i, 0))) n).symm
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
      rw [h1, h2]; exact Prod.Lex.toLex_le_toLex
    rw [hkey_le _ a b, hkey_le _ (mapEv a) (mapEv b), hadd_arr a ha, hadd_arr b hb]
    by_cases hcab : a.1 = b.1
    · rcases a with ⟨ca, na⟩; rcases b with ⟨cb, nb⟩; dsimp only at hcab; subst hcab
      have hposγ_if : ∀ i k, (.inr (i, k) : NeuronClockIndex V) = ca → 0 < γ := by
        intro i k hca
        rcases Finset.mem_union.mp ha with haS | haL
        · obtain ⟨_, _, _, _, hEq, _⟩ := mem_boxSpikeEvents_iff.mp haS
          rw [← hca] at hEq; cases (Prod.mk.inj hEq).1
        · obtain ⟨_, _, _, _, _, h0, _⟩ := mem_etaBoxLeakEvents_iff.mp haL
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      have hr : 0 < match ca with | .inl _ => (1 : ℝ) | .inr _ => γ := by
        rcases ca with i | ⟨i, k⟩
        · exact one_pos
        · exact hposγ_if i k rfl
      have hcmp (n₁ n₂ : ℕ) (h12 : n₁ < n₂) (h1 : (ca, n₁) ∈ E_r) (h2 : (ca, n₂) ∈ E_r) :
          clockArrivalTime γ (neuronRestart γ s ω) (ca, n₁) <
            clockArrivalTime γ (neuronRestart γ s ω) (ca, n₂) := by
        have hlt_orig : clockArrivalTime γ ω (mapEv (ca, n₁)) <
            clockArrivalTime γ ω (mapEv (ca, n₂)) := by
          rcases ca with i | ⟨i, k⟩
          · exact strictMono_streamArrival_of_pos' one_pos (hpos (.inl i))
              (Nat.add_lt_add_left h12 _)
          · exact strictMono_streamArrival_of_pos' hr (hpos (.inr (i, k)))
              (Nat.add_lt_add_left h12 _)
        rw [hadd_arr (ca, n₁) h1, hadd_arr (ca, n₂) h2] at hlt_orig; linarith
      rcases lt_trichotomy na nb with hlt | rfl | hgt
      · have hc := hcmp na nb hlt ha hb; simp [hc, hc.ne, add_lt_add_iff_left]
      · simp
      · have hc := hcmp nb na hgt hb ha; simp [hc.not_gt, hc.ne', add_lt_add_iff_left]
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
          · subst hia; have hkne : ka ≠ kb := fun h ↦ hne (congrArg (Prod.mk ia) h)
            simp [Prod.Lex.toLex_le_toLex, hkne]
          · simp [Prod.Lex.toLex_le_toLex, hia]
      simp only [add_lt_add_iff_left, add_left_cancel_iff, htag_iff]
  have hmap_sort := sort_eq_map_of_order' (neuronEventLinearOrder γ (neuronRestart γ s ω))
    (neuronEventLinearOrder γ ω) E_r E_gt mapEv hmap_inj hEr_img hord
  have hηs : (let _ := neuronEventLinearOrder γ ω;
      (E_s.sort (· ≤ ·)).foldl (applyEtaBoxEvent G W) η) = η_s :=
    (etaBoxProcess_def G γ W η ω s).symm
  rw [etaBoxProcess_def]
  change (let _ := neuronEventLinearOrder γ ω; E_st.sort (· ≤ ·)).foldl
    (applyEtaBoxEvent G W) η = etaBoxProcess G γ W η_s (neuronRestart γ s ω) t
  rw [hsplit, List.foldl_append, hEle_eq, hηs, ← hmap_sort,
    foldl_map_applyEtaBoxEvent G W mapEv hmap_fst, ← etaBoxProcess_def]

/-- Almost surely, `etaProcess` satisfies the deterministic-time Markov restart identity at `s + t`.
-/
theorem ae_etaProcess_add_eq_neuronRestart {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    {γ s t : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ η : NeuronConfig V,
      etaProcess G γ η ω (s + t) =
        etaProcess G γ (etaProcess G γ η ω s) (neuronRestart γ s ω) t := by
  have hreg : ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ω ∈ GoodNeuronSample V ∧
      ∀ (η : NeuronConfig V) (T : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ u ≤ T,
        etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω u = etaProcess G γ η ω u :=
    ae_mem_goodNeuronSample.and (ae_forall_eventually_etaBoxProcess_eq_etaProcess G hdeg γ)
  have hreg_r := (measurePreserving_neuronRestart (V := V) γ s).quasiMeasurePreserving.ae hreg
  filter_upwards [hreg, hreg_r] with ω ⟨hgood, hstab⟩ ⟨_, hstab_r⟩ η
  let η_s := etaProcess G γ η ω s
  obtain ⟨N₁, hN₁⟩ := hstab η (s + t)
  obtain ⟨N₂, hN₂⟩ := hstab_r η_s t
  obtain ⟨N₃, hN₃⟩ := exists_subset_canonExhaustion (η.support ∪ η_s.support)
  let N := max (max N₁ N₂) N₃
  let W := canonExhaustion V N
  have hW1 : canonExhaustion V N ∪ η.support = W := Finset.union_eq_left.mpr
    (Finset.subset_union_left.trans (hN₃.trans (canonExhaustion_mono V (le_max_right _ _))))
  have hW2 : canonExhaustion V N ∪ η_s.support = W := Finset.union_eq_left.mpr
    (Finset.subset_union_right.trans (hN₃.trans (canonExhaustion_mono V (le_max_right _ _))))
  have h1 : etaBoxProcess G γ W η ω (s + t) = etaProcess G γ η ω (s + t) := by
    rw [← hW1]; exact hN₁ N ((le_max_left N₁ N₂).trans (le_max_left _ _)) (s + t) le_rfl
  have h2 : etaBoxProcess G γ W η ω s = η_s := by
    rw [← hW1]
    exact hN₁ N ((le_max_left N₁ N₂).trans (le_max_left _ _)) s (le_add_of_nonneg_right ht)
  have h3 : etaBoxProcess G γ W η_s (neuronRestart γ s ω) t =
      etaProcess G γ η_s (neuronRestart γ s ω) t := by
    rw [← hW2]; exact hN₂ N ((le_max_right N₁ N₂).trans (le_max_left _ _)) t le_rfl
  rw [← h1, ← h3, ← h2]
  exact etaBoxProcess_add_eq_neuronRestart G hγ hs ht W η
    (mem_goodNeuronSample_iff.mp hgood).1 (mem_goodNeuronSample_iff.mp hgood).2.1

/-- Almost surely, `t ↦ etaProcess G γ η ω t` is right-continuous (locally constant on the right)
simultaneously for all `η` and `t₀ ≥ 0`. -/
theorem ae_rightContinuous_etaProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) (t₀ : ℝ), 0 ≤ t₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc t₀ (t₀ + δ),
        etaProcess G γ η ω t = etaProcess G γ η ω t₀ := by
  classical
  filter_upwards [ae_mem_goodNeuronSample,
    ae_forall_eventually_etaBoxProcess_eq_etaProcess G hdeg γ] with ω hgood hstab η t₀ ht₀
  have hlim := (mem_goodNeuronSample_iff.mp hgood).2.1
  obtain ⟨N, hN⟩ := hstab η (t₀ + 1)
  let W := canonExhaustion V N ∪ η.support
  let E := boxSpikeEvents W ω (t₀ + 1) ∪ etaBoxLeakEvents γ W ω (t₀ + 1)
  let S := (E.image (clockArrivalTime γ ω)).filter fun τ ↦ t₀ < τ
  let δ : ℝ := if hS : S.Nonempty then min 1 ((S.min' hS - t₀) / 2) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hS
    · exact lt_min one_pos (div_pos (sub_pos.mpr (Finset.mem_filter.mp (S.min'_mem hS)).2) two_pos)
    · exact one_pos
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]; split_ifs with hS <;> [exact min_le_left _ _; exact le_rfl]
  refine ⟨δ, hδ_pos, fun t ⟨ht1, ht2⟩ ↦ ?_⟩
  have ht_le1 : t ≤ t₀ + 1 := by linarith
  have ht₀_le1 : t₀ ≤ t₀ + 1 := le_add_of_nonneg_right zero_le_one
  rw [← hN N le_rfl t ht_le1, ← hN N le_rfl t₀ ht₀_le1]
  have hno_hit (p : NeuronClockIndex V × ℕ) (hp : p ∈ E) :
      clockArrivalTime γ ω p ≤ t → clockArrivalTime γ ω p ≤ t₀ := by
    intro hpt
    by_contra hgt
    have hgt' : t₀ < clockArrivalTime γ ω p := not_le.mp hgt
    have hmemS : clockArrivalTime γ ω p ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp, hgt'⟩
    have hS : S.Nonempty := ⟨_, hmemS⟩
    have hmin_le : S.min' hS ≤ clockArrivalTime γ ω p := S.min'_le _ hmemS
    have hδ_bound : δ ≤ (S.min' hS - t₀) / 2 := by
      dsimp only [δ]; rw [dite_eq_left hS]; exact min_le_right _ _
    have hmem_min := (Finset.mem_filter.mp (S.min'_mem hS)).2
    linarith
  have hsp : boxSpikeEvents W ω t = boxSpikeEvents W ω t₀ := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hp
      have hpE : (.inl i, n) ∈ E := Finset.mem_union_left _
        ((mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle.trans ht_le1⟩)
      exact (mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hno_hit _ hpE hle⟩
    · intro hp
      obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hp
      exact (mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle.trans ht1⟩
  have hlk : etaBoxLeakEvents γ W ω t = etaBoxLeakEvents γ W ω t₀ := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hp
      have hpE : (.inr (i, 0), n) ∈ E := Finset.mem_union_right _
        ((mem_etaBoxLeakEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle.trans ht_le1⟩)
      exact (mem_etaBoxLeakEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hno_hit _ hpE hle⟩
    · intro hp
      obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hp
      exact (mem_etaBoxLeakEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle.trans ht1⟩
  rw [etaBoxProcess_def, etaBoxProcess_def, hsp, hlk]

private lemma foldl_applyEtaBoxEvent_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (W : Finset V) (l : List (NeuronClockIndex V × ℕ)) :
    l.foldl (applyEtaBoxEvent G W) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
    · rw [List.foldl_cons, applyEtaBoxEvent_inl, etaSpikeJumpOn_of_eq_zero G W (by simp), ih]
    · rw [List.foldl_cons, applyEtaBoxEvent_inr, leakJump_of_le i (Nat.zero_le k), ih]

private lemma etaBoxProcess_eq_zero_of_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    {ω : NeuronClockSample V}
    (hlim : ∀ c : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    {t s : ℝ} (hts : t ≤ s) (h0 : etaBoxProcess G γ W η ω t = 0) :
    etaBoxProcess G γ W η ω s = 0 := by
  classical
  let E_t := boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t
  let E_s := boxSpikeEvents W ω s ∪ etaBoxLeakEvents γ W ω s
  let E_le := E_s.filter fun p ↦ clockArrivalTime γ ω p ≤ t
  let E_gt := E_s.filter fun p ↦ t < clockArrivalTime γ ω p
  have hsplit :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_s.sort (· ≤ ·)) =
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_le.sort (· ≤ ·) ++ E_gt.sort (· ≤ ·)) := by
    let lo := neuronEventLinearOrder γ ω
    have heq := finset_sort_split_filter_eta lo E_s (fun p ↦ clockArrivalTime γ ω p ≤ t)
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
    have hgt_eq : E_s.filter (fun p ↦ ¬ clockArrivalTime γ ω p ≤ t) = E_gt := by
      ext p; simp [E_gt, not_le]
    rwa [hgt_eq] at heq
  have hEle_eq : E_le = E_t := by
    ext p
    simp only [E_le, E_s, E_t, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpS | hpL, hle⟩
      · obtain ⟨i, hi, n, rfl, h0p, _⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
        exact Or.inl ((mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0p, hle⟩)
      · obtain ⟨i, hi, n, rfl, h0p, _⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hpL
        exact Or.inr ((mem_etaBoxLeakEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0p, hle⟩)
    · rintro (hpS | hpL)
      · obtain ⟨i, hi, n, rfl, h0p, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
        exact ⟨Or.inl ((mem_boxSpikeEvents_le_iff hlim).mpr
          ⟨i, hi, n, rfl, h0p, hle.trans hts⟩), hle⟩
      · obtain ⟨i, hi, n, rfl, h0p, hle⟩ := (mem_etaBoxLeakEvents_le_iff hlim).mp hpL
        exact ⟨Or.inr ((mem_etaBoxLeakEvents_le_iff hlim).mpr
          ⟨i, hi, n, rfl, h0p, hle.trans hts⟩), hle⟩
  rw [etaBoxProcess_def]
  change (let _ := neuronEventLinearOrder γ ω; E_s.sort (· ≤ ·)).foldl (applyEtaBoxEvent G W) η = 0
  rw [hsplit, List.foldl_append, hEle_eq]
  have hpref : (let _ := neuronEventLinearOrder γ ω;
      (E_t.sort (· ≤ ·)).foldl (applyEtaBoxEvent G W) η) = 0 :=
    (etaBoxProcess_def G γ W η ω t).symm.trans h0
  rw [hpref, foldl_applyEtaBoxEvent_zero]

/-- Almost surely, `0` is an absorbing state for `etaProcess`. -/
theorem ae_etaProcess_eq_zero_of_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) {t s : ℝ}, t ≤ s →
      etaProcess G γ η ω t = 0 → etaProcess G γ η ω s = 0 := by
  filter_upwards [ae_nonexplosive_neuronGraphicalMeasure,
    ae_forall_eventually_etaBoxProcess_eq_etaProcess G hdeg γ] with ω hlim hstab η t s hts h0
  obtain ⟨N, hN⟩ := hstab η s
  rw [← hN N le_rfl s le_rfl]
  exact etaBoxProcess_eq_zero_of_le G γ _ η hlim hts ((hN N le_rfl t hts).trans h0)

end EtaProperties

/-! ### Survival events, critical values `γ₁, γ₂`, and embedding monotonicity -/

section SurvivalAndEmbeddings

private lemma measureReal_mono_ae_fin' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s₁ s₂ : Set α} (h : s₁ ≤ᵐ[μ] s₂) : μ.real s₁ ≤ μ.real s₂ :=
  ENNReal.toReal_mono (measure_ne_top μ s₂) (measure_mono_ae h)

/-- Global survival event `{ω | ∀ t ≥ 0, 1 ≤ |η_t^{η, γ}|}` for `etaProcess`. -/
def etaGlobalSurvivalEvent {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) : Set (NeuronClockSample V) :=
  {ω | ∀ t : ℝ, 0 ≤ t → 1 ≤ totalPotential (etaProcess G γ η ω t)}

/-- Definitional expansion of `etaGlobalSurvivalEvent`. -/
theorem etaGlobalSurvivalEvent_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) :
    etaGlobalSurvivalEvent G γ η =
      {ω | ∀ t : ℝ, 0 ≤ t → 1 ≤ totalPotential (etaProcess G γ η ω t)} := by
  unfold etaGlobalSurvivalEvent; rfl

/-- Membership characterization for `etaGlobalSurvivalEvent`. -/
theorem mem_etaGlobalSurvivalEvent_iff {V : Type*} [DecidableEq V] [Countable V]
    {G : SimpleGraph V} [G.LocallyFinite] {γ : ℝ} {η : NeuronConfig V}
    {ω : NeuronClockSample V} :
    ω ∈ etaGlobalSurvivalEvent G γ η ↔
      ∀ t : ℝ, 0 ≤ t → 1 ≤ totalPotential (etaProcess G γ η ω t) := Iff.rfl

/-- Local survival event `{ω | η_t^{η, γ}(o) ≥ 1 i.o.}` for `etaProcess`. -/
def etaLocalSurvivalEvent {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) (o : V) : Set (NeuronClockSample V) :=
  {ω | ∀ t₀ : ℝ, ∃ t₁ : ℝ, t₀ < t₁ ∧ 1 ≤ etaProcess G γ η ω t₁ o}

/-- Definitional expansion of `etaLocalSurvivalEvent`. -/
theorem etaLocalSurvivalEvent_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) (o : V) :
    etaLocalSurvivalEvent G γ η o =
      {ω | ∀ t₀ : ℝ, ∃ t₁ : ℝ, t₀ < t₁ ∧ 1 ≤ etaProcess G γ η ω t₁ o} := by
  unfold etaLocalSurvivalEvent; rfl

/-- Membership characterization for `etaLocalSurvivalEvent`. -/
theorem mem_etaLocalSurvivalEvent_iff {V : Type*} [DecidableEq V] [Countable V]
    {G : SimpleGraph V} [G.LocallyFinite] {γ : ℝ} {η : NeuronConfig V} {o : V}
    {ω : NeuronClockSample V} :
    ω ∈ etaLocalSurvivalEvent G γ η o ↔
      ∀ t₀ : ℝ, ∃ t₁ : ℝ, t₀ < t₁ ∧ 1 ≤ etaProcess G γ η ω t₁ o := Iff.rfl

/-- Almost surely, local survival of `etaProcess` implies global survival. -/
theorem etaLocalSurvivalEvent_subset_etaGlobalSurvivalEvent {V : Type*} [DecidableEq V]
    [Countable V] (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V) (o : V) :
    etaLocalSurvivalEvent G γ η o ≤ᵐ[neuronGraphicalMeasure V]
      etaGlobalSurvivalEvent G γ η := by
  filter_upwards [ae_etaProcess_eq_zero_of_le G hdeg γ] with ω hzero hloc t ht
  obtain ⟨t₁, ht₁, ho⟩ := hloc t
  by_contra hlt
  have htp : totalPotential (etaProcess G γ η ω t) = 0 := by omega
  have h1 := hzero η ht₁.le (totalPotential_eq_zero_iff.mp htp)
  have ho0 : etaProcess G γ η ω t₁ o = 0 := by rw [h1]; rfl
  omega

/-- `etaGlobalSurvivalEvent` is null-measurable under `neuronGraphicalMeasure V`. -/
theorem nullMeasurableSet_etaGlobalSurvivalEvent {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (γ : ℝ) (η : NeuronConfig V) :
    NullMeasurableSet (etaGlobalSurvivalEvent G γ η) (neuronGraphicalMeasure V) := by
  let E : Set (NeuronClockSample V) :=
    ⋂ n : ℕ, {ω | 1 ≤ totalPotential (etaProcess G γ η ω (n : ℝ))}
  have hE_meas : MeasurableSet E := MeasurableSet.iInter fun n ↦
    measurableSet_le measurable_const (measurable_totalPotential_etaProcess G γ η (n : ℝ))
  have hae : etaGlobalSurvivalEvent G γ η =ᵐ[neuronGraphicalMeasure V] E := by
    filter_upwards [ae_etaProcess_eq_zero_of_le G hdeg γ] with ω hzero
    simp only [mem_etaGlobalSurvivalEvent_iff, E, Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h n ↦ h n (Nat.cast_nonneg n), fun h t _ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge t
    by_contra hlt
    have htp : totalPotential (etaProcess G γ η ω t) = 0 := by omega
    have hn0 := hzero η hn (totalPotential_eq_zero_iff.mp htp)
    have hn1 := h n; rw [hn0, totalPotential_zero] at hn1; omega
  exact hE_meas.nullMeasurableSet.congr hae.symm

/-- `etaLocalSurvivalEvent` is null-measurable under `neuronGraphicalMeasure V`. -/
theorem nullMeasurableSet_etaLocalSurvivalEvent {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (γ : ℝ) (η : NeuronConfig V) (o : V) :
    NullMeasurableSet (etaLocalSurvivalEvent G γ η o) (neuronGraphicalMeasure V) := by
  let E : Set (NeuronClockSample V) :=
    ⋂ N : ℕ, ⋃ q : {q : ℚ // (N : ℝ) < (q : ℝ)},
      {ω | 1 ≤ etaProcess G γ η ω (q.1 : ℝ) o}
  have hE_meas : MeasurableSet E := MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun q ↦
    measurableSet_le measurable_const (measurable_etaProcess_apply G γ η (q.1 : ℝ) o)
  have hae : etaLocalSurvivalEvent G γ η o =ᵐ[neuronGraphicalMeasure V] E := by
    filter_upwards [ae_rightContinuous_etaProcess G hdeg γ] with ω hrc
    simp only [mem_etaLocalSurvivalEvent_iff, E, Set.mem_iInter, Set.mem_iUnion, Subtype.exists,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h N
      obtain ⟨t₁, ht₁, ho⟩ := h (N : ℝ)
      obtain ⟨δ, hδ, hconst⟩ := hrc η t₁ ((Nat.cast_nonneg N).trans ht₁.le)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t₁ hδ)
      refine ⟨q, ht₁.trans hq1, ?_⟩
      rwa [hconst (q : ℝ) ⟨hq1.le, hq2.le⟩]
    · intro h t₀
      obtain ⟨N, hN⟩ := exists_nat_ge t₀
      obtain ⟨q, hNq, hq⟩ := h N
      exact ⟨(q : ℝ), hN.trans_lt hNq, hq⟩
  exact hE_meas.nullMeasurableSet.congr hae.symm

/-- Global survival probability `ℙ(|η_t^{e_o, γ}| ≥ 1, ∀ t ≥ 0)` for `etaProcess`. -/
def probEtaGlobalSurvival {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (o : V) : ℝ :=
  (neuronGraphicalMeasure V).real (etaGlobalSurvivalEvent G γ (unitConfig o))

/-- Definitional expansion of `probEtaGlobalSurvival`. -/
theorem probEtaGlobalSurvival_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (o : V) :
    probEtaGlobalSurvival G γ o =
      (neuronGraphicalMeasure V).real (etaGlobalSurvivalEvent G γ (unitConfig o)) := by
  unfold probEtaGlobalSurvival; rfl

/-- Local survival probability `ℙ(η_t^{e_o, γ}(o) ≥ 1 i.o.)` for `etaProcess`. -/
def probEtaLocalSurvival {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (o : V) : ℝ :=
  (neuronGraphicalMeasure V).real (etaLocalSurvivalEvent G γ (unitConfig o) o)

/-- Definitional expansion of `probEtaLocalSurvival`. -/
theorem probEtaLocalSurvival_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (o : V) :
    probEtaLocalSurvival G γ o =
      (neuronGraphicalMeasure V).real (etaLocalSurvivalEvent G γ (unitConfig o) o) := by
  unfold probEtaLocalSurvival; rfl

/-- Local survival probability never exceeds global survival probability for `etaProcess`. -/
theorem probEtaLocalSurvival_le_probEtaGlobalSurvival {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ)
    (o : V) :
    probEtaLocalSurvival G γ o ≤ probEtaGlobalSurvival G γ o := by
  rw [probEtaLocalSurvival_def, probEtaGlobalSurvival_def]
  exact measureReal_mono_ae_fin'
    (etaLocalSurvivalEvent_subset_etaGlobalSurvivalEvent G hdeg γ (unitConfig o) o)

/-- Critical leakage parameter `γ₁ := sup {γ ≥ 0 : ℙ(η_t^{e_o, γ}(o) ≥ 1 i.o.) > 0}`. -/
def gammaEtaLocal {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (o : V) : ℝ :=
  sSup {γ : ℝ | 0 ≤ γ ∧ 0 < probEtaLocalSurvival G γ o}

/-- Definitional expansion of `gammaEtaLocal`. -/
theorem gammaEtaLocal_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (o : V) :
    gammaEtaLocal G o = sSup {γ : ℝ | 0 ≤ γ ∧ 0 < probEtaLocalSurvival G γ o} := by
  unfold gammaEtaLocal; rfl

/-- Critical leakage parameter `γ₂ := sup {γ ≥ 0 : ℙ(|η_t^{e_o, γ}| ≥ 1, ∀ t ≥ 0) > 0}`. -/
def gammaEtaGlobal {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (o : V) : ℝ :=
  sSup {γ : ℝ | 0 ≤ γ ∧ 0 < probEtaGlobalSurvival G γ o}

/-- Definitional expansion of `gammaEtaGlobal`. -/
theorem gammaEtaGlobal_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (o : V) :
    gammaEtaGlobal G o = sSup {γ : ℝ | 0 ≤ γ ∧ 0 < probEtaGlobalSurvival G γ o} := by
  unfold gammaEtaGlobal; rfl

/-- Pointwise survival probability comparison `ℙ(|η_t^{e_o}| ≥ 1) ≤ ℙ_w(|ξ_t^{e_o}| ≥ 1)`
(`main.tex:378`). -/
theorem prob_etaTotalPotential_ge_one_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ)
    {η ξ : NeuronConfig V} (h1 : ∀ i, η i ≤ 1) (hηξ : η ≤ ξ) {t : ℝ} (ht : 0 ≤ t) :
    (neuronGraphicalMeasure V).real {ω | 1 ≤ totalPotential (etaProcess G γ η ω t)} ≤
      (neuronGraphicalMeasure V).real {ω | 1 ≤ totalPotential (neuronProcess G w γ ξ ω t)} := by
  refine measureReal_mono_ae_fin' ?_
  filter_upwards [ae_etaProcess_le_neuronProcess G w γ] with ω hω hge
  exact hge.trans (totalPotential_le_of_le (hω h1 hηξ t ht))

/-- Global survival comparison `probEtaGlobalSurvival G γ o ≤ probGlobalSurvival G w γ o`
(`main.tex:382-383`). -/
theorem probEtaGlobalSurvival_le_probGlobalSurvival {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ)
    (o : V) :
    probEtaGlobalSurvival G γ o ≤ probGlobalSurvival G w γ o := by
  rw [probEtaGlobalSurvival_def, probGlobalSurvival_def]
  refine measureReal_mono_ae_fin' ?_
  filter_upwards [ae_etaProcess_le_neuronProcess G w γ] with ω hω hsurv
  rw [mem_etaGlobalSurvivalEvent_iff] at hsurv
  rw [mem_neuronGlobalSurvivalEvent_iff]
  intro t ht
  have h1 : ∀ i, unitConfig o i ≤ 1 := fun i ↦ by rw [unitConfig_apply]; split_ifs <;> omega
  exact (hsurv t ht).trans (totalPotential_le_of_le (hω h1 le_rfl t ht))

/-- Local survival comparison `probEtaLocalSurvival G γ o ≤ probLocalSurvival G w γ o`. -/
theorem probEtaLocalSurvival_le_probLocalSurvival {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ)
    (o : V) :
    probEtaLocalSurvival G γ o ≤ probLocalSurvival G w γ o := by
  rw [probEtaLocalSurvival_def, probLocalSurvival_def]
  refine measureReal_mono_ae_fin' ?_
  filter_upwards [ae_etaProcess_le_neuronProcess G w γ] with ω hω hloc
  rw [mem_etaLocalSurvivalEvent_iff] at hloc
  rw [mem_neuronLocalSurvivalEvent_iff]
  intro t₀
  obtain ⟨t₁, ht₁, ho⟩ := hloc (max t₀ 0)
  have h1 : ∀ i, unitConfig o i ≤ 1 := fun i ↦ by rw [unitConfig_apply]; split_ifs <;> omega
  exact ⟨t₁, (le_max_left _ _).trans_lt ht₁,
    ho.trans (hω h1 le_rfl t₁ ((le_max_right _ _).trans ht₁.le) o)⟩

/-- Critical value comparison `γ₁ ≤ γ_l` (`main.tex:450`). -/
theorem gammaEtaLocal_le_gammaLocal {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (o : V)
    (hne : {γ : ℝ | 0 ≤ γ ∧ 0 < probEtaLocalSurvival G γ o}.Nonempty)
    (hbdd : BddAbove {γ : ℝ | 0 ≤ γ ∧ 0 < probLocalSurvival G w γ o}) :
    gammaEtaLocal G o ≤ gammaLocal G w o := by
  rw [gammaEtaLocal_def, gammaLocal_def]
  exact csSup_le_csSup hbdd hne fun γ ⟨hγ, hpos⟩ ↦
    ⟨hγ, hpos.trans_le (probEtaLocalSurvival_le_probLocalSurvival G w γ o)⟩

/-- Critical value comparison `γ₂ ≤ γ_g` (`main.tex:450`). -/
theorem gammaEtaGlobal_le_gammaGlobal {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (o : V)
    (hne : {γ : ℝ | 0 ≤ γ ∧ 0 < probEtaGlobalSurvival G γ o}.Nonempty)
    (hbdd : BddAbove {γ : ℝ | 0 ≤ γ ∧ 0 < probGlobalSurvival G w γ o}) :
    gammaEtaGlobal G o ≤ gammaGlobal G w o := by
  rw [gammaEtaGlobal_def, gammaGlobal_def]
  exact csSup_le_csSup hbdd hne fun γ ⟨hγ, hpos⟩ ↦
    ⟨hγ, hpos.trans_le (probEtaGlobalSurvival_le_probGlobalSurvival G w γ o)⟩

private lemma etaSpikeJumpOn_mapDomain_embedding {W V : Type*} [DecidableEq W] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V} [H.LocallyFinite] [G.LocallyFinite]
    (ι : H ↪g G) (W₀ : Finset W) (u : W) {η : NeuronConfig W} (hsupp : η.support ⊆ W₀) :
    (etaSpikeJumpOn H W₀ u η).mapDomain ι =
      etaSpikeJumpOn G (W₀.image ι) (ι u) (η.mapDomain ι) := by
  ext v
  by_cases hv : ∃ w : W, ι w = v
  · obtain ⟨w, rfl⟩ := hv
    have hinj : InjOn ι (Set.univ : Set W) := fun _ _ _ _ h ↦ ι.injective h
    rw [Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj (Set.mem_univ w),
      etaSpikeJumpOn_apply, etaSpikeJumpOn_apply,
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj (Set.mem_univ u),
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj (Set.mem_univ w)]
    have hmem_box : ι u ∈ W₀.image ι ↔ u ∈ W₀ := ι.injective.mem_finset_image
    have hmem_nbr : ι w ∈ W₀.image ι ∩ G.neighborFinset (ι u) ↔
        w ∈ W₀ ∩ H.neighborFinset u := by
      simp only [Finset.mem_inter, ι.injective.mem_finset_image, SimpleGraph.mem_neighborFinset,
        ι.map_rel_iff]
    simp only [hmem_box, ι.injective.eq_iff, hmem_nbr]
  · have hnotin : v ∉ Set.range ι := fun ⟨w, hw⟩ ↦ hv ⟨w, hw⟩
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin]
    have hsupp_img : (η.mapDomain ι).support ⊆ W₀.image ι :=
      Finsupp.mapDomain_support.trans (Finset.image_subset_image hsupp)
    symm
    refine Finsupp.notMem_support_iff.mp fun hmem ↦ hnotin ?_
    have hvW := support_etaSpikeJumpOn_subset G (ι u) hsupp_img hmem
    rcases Finset.mem_image.mp hvW with ⟨w, _, hw⟩
    exact ⟨w, hw⟩

private lemma leakJump_mapDomain_embedding {W V : Type*}
    {f : W → V} (hf : Function.Injective f) (u : W) (k : ℕ) (η : NeuronConfig W) :
    (leakJump u k η).mapDomain f = leakJump (f u) k (η.mapDomain f) := by
  classical
  ext v
  by_cases hv : ∃ w : W, f w = v
  · obtain ⟨w, rfl⟩ := hv
    have hinj : InjOn f (Set.univ : Set W) := fun _ _ _ _ h ↦ hf h
    rw [Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj (Set.mem_univ w),
      leakJump_apply, leakJump_apply,
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj (Set.mem_univ u),
      Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj (Set.mem_univ w)]
    simp only [hf.eq_iff]
  · have hnotin : v ∉ Set.range f := fun ⟨w, hw⟩ ↦ hv ⟨w, hw⟩
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnotin]
    symm
    refine Finsupp.notMem_support_iff.mp fun hmem ↦ hnotin ?_
    have hsup := Finsupp.mapDomain_support (f := f) (s := η)
      (support_leakJump_subset (f u) k (η.mapDomain f) hmem)
    rcases Finset.mem_image.mp hsup with ⟨w, _, hw⟩
    exact ⟨w, hw⟩

private lemma etaBoxProcess_mapDomain_embedding {W V : Type*} [DecidableEq W] [DecidableEq V]
    {H : SimpleGraph W} {G : SimpleGraph V} [H.LocallyFinite] [G.LocallyFinite]
    (ι : H ↪g G) (γ : ℝ) (W₀ : Finset W) {η : NeuronConfig W} (hsupp : η.support ⊆ W₀)
    (ω : NeuronClockSample V) (t : ℝ)
    (hdiff : ∀ p ∈ boxSpikeEvents (W₀.image ι) ω t ∪ etaBoxLeakEvents γ (W₀.image ι) ω t,
      ∀ q ∈ boxSpikeEvents (W₀.image ι) ω t ∪ etaBoxLeakEvents γ (W₀.image ι) ω t,
      p ≠ q → clockArrivalTime γ ω p ≠ clockArrivalTime γ ω q) :
    (etaBoxProcess H γ W₀ η (comapNeuronSample ι ω) t).mapDomain ι =
      etaBoxProcess G γ (W₀.image ι) (η.mapDomain ι) ω t := by
  let E₁ := boxSpikeEvents W₀ (comapNeuronSample ι ω) t ∪
    etaBoxLeakEvents γ W₀ (comapNeuronSample ι ω) t
  let E₂ := boxSpikeEvents (W₀.image ι) ω t ∪ etaBoxLeakEvents γ (W₀.image ι) ω t
  let mapEv : NeuronClockIndex W × ℕ → NeuronClockIndex V × ℕ
    | (.inl u, n) => (.inl (ι u), n)
    | (.inr (u, k), n) => (.inr (ι u, k), n)
  have hmap_inj : Function.Injective mapEv := by
    rintro ⟨c₁, n₁⟩ ⟨c₂, n₂⟩ h
    rcases c₁ with u₁ | ⟨u₁, k₁⟩ <;> rcases c₂ with u₂ | ⟨u₂, k₂⟩
    · simp only [mapEv, Prod.mk.injEq, Sum.inl.injEq] at h
      rcases h with ⟨hu, rfl⟩; rw [ι.injective hu]
    · simp only [mapEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [mapEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [mapEv, Prod.mk.injEq, Sum.inr.injEq] at h
      rcases h with ⟨⟨hu, rfl⟩, rfl⟩; rw [ι.injective hu]
  have harr_eq (p : NeuronClockIndex W × ℕ) :
      clockArrivalTime γ (comapNeuronSample ι ω) p = clockArrivalTime γ ω (mapEv p) := by
    rcases p with ⟨c, n⟩; rcases c with u | ⟨u, k⟩ <;> rfl
  have himg : ∀ b, b ∈ E₂ ↔ ∃ a ∈ E₁, mapEv a = b := by
    intro b
    simp only [E₂, E₁, Finset.mem_union, mem_boxSpikeEvents_iff, mem_etaBoxLeakEvents_iff]
    constructor
    · rintro (⟨v, hv, n, hn, rfl, h0, hle⟩ | ⟨v, hv, n, hn, rfl, h0, hle⟩)
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨(.inl u, n), Or.inl ⟨u, hu, n, hn, rfl, h0, hle⟩, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact ⟨(.inr (u, 0), n), Or.inr ⟨u, hu, n, hn, rfl, h0, hle⟩, rfl⟩
    · rintro ⟨a, haS | haL, rfl⟩
      · obtain ⟨u, hu, n, hn, rfl, h0, hle⟩ := haS
        exact Or.inl ⟨ι u, Finset.mem_image_of_mem _ hu, n, hn, rfl, h0, hle⟩
      · obtain ⟨u, hu, n, hn, rfl, h0, hle⟩ := haL
        exact Or.inr ⟨ι u, Finset.mem_image_of_mem _ hu, n, hn, rfl, h0, hle⟩
  have hord : ∀ a ∈ E₁, ∀ b ∈ E₁,
      (neuronEventLinearOrder γ (comapNeuronSample ι ω)).le a b ↔
        (neuronEventLinearOrder γ ω).le (mapEv a) (mapEv b) := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab; simp
    · have hne_map : mapEv a ≠ mapEv b := fun h ↦ hab (hmap_inj h)
      have ha2 : mapEv a ∈ E₂ := (himg (mapEv a)).mpr ⟨a, ha, rfl⟩
      have hb2 : mapEv b ∈ E₂ := (himg (mapEv b)).mpr ⟨b, hb, rfl⟩
      have hne_arr : clockArrivalTime γ ω (mapEv a) ≠ clockArrivalTime γ ω (mapEv b) :=
        hdiff (mapEv a) ha2 (mapEv b) hb2 hne_map
      have hlt_iff (p q : NeuronClockIndex W × ℕ)
          (hpq : clockArrivalTime γ ω (mapEv p) ≠ clockArrivalTime γ ω (mapEv q)) :
          ((neuronEventLinearOrder γ (comapNeuronSample ι ω)).le p q ↔
            clockArrivalTime γ ω (mapEv p) < clockArrivalTime γ ω (mapEv q)) ∧
          ((neuronEventLinearOrder γ ω).le (mapEv p) (mapEv q) ↔
            clockArrivalTime γ ω (mapEv p) < clockArrivalTime γ ω (mapEv q)) := by
        let _ : LinearOrder W := WellOrderingRel.isWellOrder.linearOrder
        let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
        have h1 : ∀ (x : NeuronClockIndex W × ℕ),
            ∃ tx, neuronEventKey γ (comapNeuronSample ι ω) x =
              toLex (clockArrivalTime γ ω (mapEv x), tx) := fun x ↦ by
          rcases x with ⟨cx, nx⟩; rcases cx with ux | ⟨ux, kx⟩
          · exact ⟨_, by rw [← harr_eq (.inl ux, nx)]; rfl⟩
          · exact ⟨_, by rw [← harr_eq (.inr (ux, kx), nx)]; rfl⟩
        have h2 : ∀ (y : NeuronClockIndex V × ℕ),
            ∃ ty, neuronEventKey γ ω y = toLex (clockArrivalTime γ ω y, ty) := fun y ↦ by
          rcases y with ⟨cy, ny⟩; rcases cy with vy | ⟨vy, ky⟩ <;> exact ⟨_, rfl⟩
        obtain ⟨tx1, hx1⟩ := h1 p; obtain ⟨tx2, hx2⟩ := h1 q
        obtain ⟨ty1, hy1⟩ := h2 (mapEv p); obtain ⟨ty2, hy2⟩ := h2 (mapEv q)
        refine ⟨?_, ?_⟩
        · change neuronEventKey γ (comapNeuronSample ι ω) p ≤
            neuronEventKey γ (comapNeuronSample ι ω) q ↔ _
          rw [hx1, hx2, Prod.Lex.toLex_le_toLex]
          exact ⟨fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ absurd heq hpq, Or.inl⟩
        · change neuronEventKey γ ω (mapEv p) ≤ neuronEventKey γ ω (mapEv q) ↔ _
          rw [hy1, hy2, Prod.Lex.toLex_le_toLex]
          exact ⟨fun h ↦ h.elim id fun ⟨heq, _⟩ ↦ absurd heq hpq, Or.inl⟩
      exact (hlt_iff a b hne_arr).1.trans (hlt_iff a b hne_arr).2.symm
  have hsort := sort_eq_map_of_order' (neuronEventLinearOrder γ (comapNeuronSample ι ω))
    (neuronEventLinearOrder γ ω) E₁ E₂ mapEv hmap_inj himg hord
  rw [etaBoxProcess_def, etaBoxProcess_def]
  change ((let _ := neuronEventLinearOrder γ (comapNeuronSample ι ω); E₁.sort (· ≤ ·)).foldl
    (applyEtaBoxEvent H W₀) η).mapDomain ι =
    (let _ := neuronEventLinearOrder γ ω; E₂.sort (· ≤ ·)).foldl
      (applyEtaBoxEvent G (W₀.image ι)) (η.mapDomain ι)
  rw [← hsort]
  have hfold : ∀ (l : List (NeuronClockIndex W × ℕ)) (ξ : NeuronConfig W), ξ.support ⊆ W₀ →
      (l.foldl (applyEtaBoxEvent H W₀) ξ).mapDomain ι =
        (l.map mapEv).foldl (applyEtaBoxEvent G (W₀.image ι)) (ξ.mapDomain ι) := by
    intro l
    induction l with
    | nil => exact fun _ _ ↦ rfl
    | cons p l ih =>
      intro ξ hξ
      simp only [List.foldl_cons, List.map_cons]
      rcases p with ⟨c, n⟩; rcases c with u | ⟨u, k⟩
      · dsimp only [mapEv]
        rw [applyEtaBoxEvent_inl, applyEtaBoxEvent_inl,
          ← etaSpikeJumpOn_mapDomain_embedding ι W₀ u hξ]
        exact ih _ (support_etaSpikeJumpOn_subset H u hξ)
      · dsimp only [mapEv]
        rw [applyEtaBoxEvent_inr, applyEtaBoxEvent_inr,
          ← leakJump_mapDomain_embedding ι.injective u k ξ]
        exact ih _ ((support_leakJump_subset u k ξ).trans hξ)
  exact hfold _ η hsupp

private lemma ae_pairwiseDistinct_etaBox {V : Type*} [DecidableEq V] [Countable V] (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (W : Finset V) (t : ℝ)
      (p q : NeuronClockIndex V × ℕ),
      p ∈ boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t →
      q ∈ boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t →
      p ≠ q → clockArrivalTime γ ω p ≠ clockArrivalTime γ ω q := by
  by_cases hγ : 0 < γ
  · filter_upwards [ae_pairwiseDistinct_clockArrivalTime hγ] with ω hdist _ _ p q _ _ hpq
    exact hdist p q hpq
  · filter_upwards [ae_mem_goodNeuronSample] with ω hgood W t p q hp hq hpq
    have hle : γ ≤ 0 := not_lt.mp hγ
    rw [etaBoxLeakEvents_eq_empty_of_nonpos_rate hle, Finset.union_empty] at hp hq
    obtain ⟨i₁, _, n₁, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hp
    obtain ⟨i₂, _, n₂, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hq
    by_cases hi : i₁ = i₂
    · subst hi
      have hn : n₁ ≠ n₂ := fun h ↦ hpq (congrArg (Prod.mk (Sum.inl i₁)) h)
      have hpos := (mem_goodNeuronSample_iff.mp hgood).1 (.inl i₁)
      simp only [clockArrivalTime_inl]
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact (strictMono_streamArrival_of_pos' one_pos hpos hlt).ne
      · exact (strictMono_streamArrival_of_pos' one_pos hpos hgt).ne'
    · exact (mem_goodNeuronSample_iff.mp hgood).2.2 i₁ i₂ n₁ n₂ hi

/-- Subgraph embedding monotonicity for `etaProcess`: for any graph embedding `ι : H ↪g G` into a
bounded-degree graph `G`, almost surely under `neuronGraphicalMeasure V` we have
`etaProcess H γ (unitConfig u₀) (comapNeuronSample ι ω) t u ≤`
`etaProcess G γ (unitConfig (ι u₀)) ω t (ι u)`
for all `t ≥ 0` and `u : W`. -/
theorem ae_etaProcess_comap_le {W V : Type*} [DecidableEq W] [Countable W]
    [DecidableEq V] [Countable V] {H : SimpleGraph W} {G : SimpleGraph V}
    [H.LocallyFinite] [G.LocallyFinite] (ι : H ↪g G) {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (u₀ : W) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ t : ℝ, 0 ≤ t → ∀ u : W,
      etaProcess H γ (unitConfig u₀) (comapNeuronSample ι ω) t u ≤
        etaProcess G γ (unitConfig (ι u₀)) ω t (ι u) := by
  have hdegH : ∀ u : W, H.degree u ≤ Δ := fun u ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    calc (H.neighborFinset u).card
        = ((H.neighborFinset u).image ι).card :=
          (Finset.card_image_of_injective _ ι.injective).symm
      _ ≤ (G.neighborFinset (ι u)).card := by
          refine Finset.card_le_card fun v hv ↦ ?_
          rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          exact (G.mem_neighborFinset _ _).mpr
            (ι.map_rel_iff.mpr ((H.mem_neighborFinset _ _).mp hw))
      _ = G.degree (ι u) := G.card_neighborFinset_eq_degree _
      _ ≤ Δ := hdeg (ι u)
  have hH_stab := (measurePreserving_comapNeuronSample ι.injective).quasiMeasurePreserving.ae
    (ae_forall_eventually_etaBoxProcess_eq_etaProcess H hdegH γ)
  filter_upwards [hH_stab, ae_forall_eventually_etaBoxProcess_eq_etaProcess G hdeg γ,
    ae_pairwiseDistinct_etaBox γ] with ω hH hG hdist t _ u
  obtain ⟨N₁, hN₁⟩ := hH (unitConfig u₀) t
  obtain ⟨N₂, hN₂⟩ := hG (unitConfig (ι u₀)) t
  let W₀ := canonExhaustion W N₁ ∪ (unitConfig u₀).support
  obtain ⟨N₃, hN₃⟩ := exists_subset_canonExhaustion (W₀.image ι)
  let N := max N₂ N₃
  have hL : etaBoxProcess H γ W₀ (unitConfig u₀) (comapNeuronSample ι ω) t =
      etaProcess H γ (unitConfig u₀) (comapNeuronSample ι ω) t := hN₁ N₁ le_rfl t le_rfl
  have hR : etaBoxProcess G γ (canonExhaustion V N ∪ (unitConfig (ι u₀)).support)
      (unitConfig (ι u₀)) ω t = etaProcess G γ (unitConfig (ι u₀)) ω t :=
    hN₂ N (le_max_left _ _) t le_rfl
  rw [← hL, ← hR]
  have hmap := etaBoxProcess_mapDomain_embedding ι γ W₀ Finset.subset_union_right ω t
    fun p hp q hq hpq ↦ hdist (W₀.image ι) t p q hp hq hpq
  have hu_eq : etaBoxProcess H γ W₀ (unitConfig u₀) (comapNeuronSample ι ω) t u =
      etaBoxProcess G γ (W₀.image ι) (unitConfig (ι u₀)) ω t (ι u) := by
    have h1 := congrArg (fun ξ : NeuronConfig V ↦ ξ (ι u)) hmap
    have hinj : InjOn ι (Set.univ : Set W) := fun _ _ _ _ h ↦ ι.injective h
    rw [Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _) hinj (Set.mem_univ u),
      unitConfig_def, Finsupp.mapDomain_single, ← unitConfig_def] at h1
    exact h1
  rw [hu_eq]
  have hbox : W₀.image ι ⊆ canonExhaustion V N ∪ (unitConfig (ι u₀)).support :=
    (hN₃.trans (canonExhaustion_mono V (le_max_right _ _))).trans Finset.subset_union_left
  have h1 : ∀ v : V, unitConfig (ι u₀) v ≤ 1 := fun v ↦ by
    rw [unitConfig_apply]; split_ifs <;> omega
  have hsupp : (unitConfig (ι u₀)).support ⊆ W₀.image ι := by
    rw [support_unitConfig, Finset.singleton_subset_iff]
    exact Finset.mem_image_of_mem ι (Finset.mem_union_right _ (by simp))
  exact etaBoxProcess_mono_box G γ hbox h1 hsupp ω t (ι u)

/-- Subgraph embedding monotonicity for local survival probability of `etaProcess`. -/
theorem probEtaLocalSurvival_le_of_embedding {W V : Type*} [DecidableEq W] [Countable W]
    [DecidableEq V] [Countable V] {H : SimpleGraph W} {G : SimpleGraph V}
    [H.LocallyFinite] [G.LocallyFinite] (ι : H ↪g G) {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (u₀ : W) :
    probEtaLocalSurvival H γ u₀ ≤ probEtaLocalSurvival G γ (ι u₀) := by
  have hdegH : ∀ u : W, H.degree u ≤ Δ := fun u ↦ by
    rw [← H.card_neighborFinset_eq_degree]
    calc (H.neighborFinset u).card
        = ((H.neighborFinset u).image ι).card :=
          (Finset.card_image_of_injective _ ι.injective).symm
      _ ≤ (G.neighborFinset (ι u)).card := by
          refine Finset.card_le_card fun v hv ↦ ?_
          rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
          exact (G.mem_neighborFinset _ _).mpr
            (ι.map_rel_iff.mpr ((H.mem_neighborFinset _ _).mp hw))
      _ = G.degree (ι u) := G.card_neighborFinset_eq_degree _
      _ ≤ Δ := hdeg (ι u)
  rw [probEtaLocalSurvival_def, probEtaLocalSurvival_def]
  have hmp := measurePreserving_comapNeuronSample ι.injective
  have hmeas := nullMeasurableSet_etaLocalSurvivalEvent H hdegH γ (unitConfig u₀) u₀
  rw [measureReal_def, ← hmp.measure_preimage hmeas, ← measureReal_def]
  refine measureReal_mono_ae_fin' ?_
  filter_upwards [ae_etaProcess_comap_le ι hdeg γ u₀] with ω hω hloc
  simp only [Set.mem_preimage, mem_etaLocalSurvivalEvent_iff] at hloc ⊢
  intro t₀
  obtain ⟨t₁, ht₁, ho⟩ := hloc (max t₀ 0)
  exact ⟨t₁, (le_max_left _ _).trans_lt ht₁,
    ho.trans (hω t₁ ((le_max_right _ _).trans ht₁.le) u₀)⟩

end SurvivalAndEmbeddings

end Papers.arxiv_2102_03416
