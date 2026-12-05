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

public import Papers.arxiv_2102_03416.ProcessMarkov

/-!
# Sample-Path Right-Continuity, Zero Absorption, Survival Events, and Critical Leakage

This module proves right-continuity and zero absorption of `neuronProcess`, defines the global
and local survival events along with their null-measurability and limiting survival probability, and
defines the critical leakage values `gammaLocal` and `gammaGlobal`.

## Main declarations

* `Papers.«arxiv-2102.03416».ae_rightContinuous_neuronProcess`,
  `Papers.«arxiv-2102.03416».ae_neuronProcess_eq_zero_of_le`: sample-path right-continuity and
  absorption at `0`.
* `Papers.«arxiv-2102.03416».neuronGlobalSurvivalEvent`,
  `Papers.«arxiv-2102.03416».neuronLocalSurvivalEvent`,
  `Papers.«arxiv-2102.03416».tendsto_prob_totalPotential_ge_one_atTop`: survival events,
  null-measurability, and limiting survival probability formula.
* `Papers.«arxiv-2102.03416».probLocalSurvival`, `Papers.«arxiv-2102.03416».probGlobalSurvival`,
  `Papers.«arxiv-2102.03416».gammaLocal`, `Papers.«arxiv-2102.03416».gammaGlobal`,
  `Papers.«arxiv-2102.03416».gammaLocal_le_gammaGlobal_of_bddAbove`: survival probabilities and
  critical leakage parameters $\gamma_l \le \gamma_g$.

## Source correspondence

* `main.tex`: Section `\label{SEC2}` (survival events and
  critical values $\gamma_l$, $\gamma_g$).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

section ContinuityAndAbsorption

/-- Almost surely, `t ↦ neuronProcess G w γ η ω t` is right-continuous (locally constant on the
right) simultaneously for all `η : NeuronConfig V` and all `t₀ ≥ 0`. -/
theorem ae_rightContinuous_neuronProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) (t₀ : ℝ), 0 ≤ t₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc t₀ (t₀ + δ),
        neuronProcess G w γ η ω t = neuronProcess G w γ η ω t₀ := by
  classical
  filter_upwards [ae_mem_goodNeuronSample,
    ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ] with ω hgood hstab η t₀ ht₀
  have hlim := (mem_goodNeuronSample_iff.mp hgood).2.1
  obtain ⟨N, hN⟩ := hstab η (t₀ + 1)
  let W := canonExhaustion V N ∪ η.support
  let E := boxSpikeEvents W ω (t₀ + 1) ∪ boxLeakEvents G w γ W η ω (t₀ + 1)
  let S := (E.image (clockArrivalTime γ ω)).filter fun τ ↦ t₀ < τ
  let δ : ℝ := if hS : S.Nonempty then min 1 ((S.min' hS - t₀) / 2) else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hS
    · have hmem := Finset.mem_filter.mp (S.min'_mem hS)
      exact lt_min one_pos (div_pos (sub_pos.mpr hmem.2) two_pos)
    · exact one_pos
  have hδ_le : δ ≤ 1 := by
    dsimp only [δ]
    split_ifs with hS
    · exact min_le_left _ _
    · exact le_rfl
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
  have hlk : boxLeakEvents G w γ W η ω t = boxLeakEvents G w γ W η ω t₀ := by
    ext p
    simp only [mem_boxLeakEvents_iff G w, hsp]
    constructor
    · rintro ⟨i, hi, k, hk, n, _, rfl, h0, hle⟩
      have hposγ : 0 < γ := by
        by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      have hle1 : streamArrival γ n (ω (.inr (i, k))) ≤ t₀ + 1 := hle.trans ht_le1
      have hk1 : k < totalPotential η + lambdaSup G w * (boxSpikeEvents W ω (t₀ + 1)).card := by
        refine hk.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) _)
        intro q hq
        obtain ⟨j, hj, m, rfl, hq0, hqle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hq
        exact (mem_boxSpikeEvents_le_iff hlim).mpr ⟨j, hj, m, rfl, hq0, hqle.trans ht₀_le1⟩
      have harr1 : arrival streamCoord (n + 1) (ω (.inr (i, k))) ≤
          (γ * (t₀ + 1)).toNNReal := by
        have : (arrival streamCoord (n + 1) (ω (.inr (i, k))) : ℝ) ≤
            ((γ * (t₀ + 1)).toNNReal : ℝ) := by
          rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hposγ.le (by linarith))]
          rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle1
          linarith
        exact_mod_cast this
      have hpE : (.inr (i, k), n) ∈ E := Finset.mem_union_right _
        ((mem_boxLeakEvents_iff G w).mpr ⟨i, hi, k, hk1, n,
          Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr1),
          rfl, h0, hle1⟩)
      have hle0 := hno_hit _ hpE hle
      have harr0 : arrival streamCoord (n + 1) (ω (.inr (i, k))) ≤ (γ * t₀).toNNReal := by
        have : (arrival streamCoord (n + 1) (ω (.inr (i, k))) : ℝ) ≤ ((γ * t₀).toNNReal : ℝ) := by
          rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hposγ.le ht₀)]
          rw [clockArrivalTime_inr, streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle0
          linarith
        exact_mod_cast this
      exact ⟨i, hi, k, hk, n,
        Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr0),
        rfl, h0, hle0⟩
    · rintro ⟨i, hi, k, hk, n, _, rfl, h0, hle⟩
      have hposγ : 0 < γ := by
        by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      have hle' := hle.trans ht1
      have harr : arrival streamCoord (n + 1) (ω (.inr (i, k))) ≤ (γ * t).toNNReal := by
        have : (arrival streamCoord (n + 1) (ω (.inr (i, k))) : ℝ) ≤ ((γ * t).toNNReal : ℝ) := by
          rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hposγ.le (ht₀.trans ht1))]
          rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle'
          linarith
        exact_mod_cast this
      exact ⟨i, hi, k, hk, n,
        Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr),
        rfl, h0, hle'⟩
  rw [boxNeuronProcess_def, boxNeuronProcess_def, hsp, hlk]

private lemma finset_sort_eq_filter_of_subset'' {α : Type*} (lo : LinearOrder α)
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

private lemma finset_sort_split_filter' {α : Type*} (lo : LinearOrder α)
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

private lemma count_isLeft_sort' {V : Type*} [DecidableEq V]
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

private lemma foldl_filter_of_noop_leak' {V : Type*} [DecidableEq V] (G : SimpleGraph V)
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
      exact foldl_filter_of_noop_leak' G w W q K l _ hpot'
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
      exact foldl_filter_of_noop_leak' G w W q K l ξ hpot
        fun r hr ↦ hnoop r (List.mem_cons_of_mem _ hr)

private lemma foldl_applyBoxEvent_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V) (l : List (NeuronClockIndex V × ℕ)) :
    l.foldl (applyBoxEvent G w W) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
    · rw [List.foldl_cons, applyBoxEvent_inl, spikeJumpOn_of_eq_zero G w W (by simp), ih]
    · rw [List.foldl_cons, applyBoxEvent_inr, leakJump_of_le i (Nat.zero_le k), ih]

private lemma boxNeuronProcess_eq_zero_of_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ) (W : Finset V)
    (η : NeuronConfig V) {ω : NeuronClockSample V}
    (hlim : ∀ c : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    {t s : ℝ} (hts : t ≤ s) (h0 : boxNeuronProcess G w γ W η ω t = 0) :
    boxNeuronProcess G w γ W η ω s = 0 := by
  classical
  let E_t := boxSpikeEvents W ω t ∪ boxLeakEvents G w γ W η ω t
  let E_s := boxSpikeEvents W ω s ∪ boxLeakEvents G w γ W η ω s
  let S_t := boxSpikeEvents W ω t
  let K_t := totalPotential η + lambdaSup G w * S_t.card
  let E_le := E_s.filter fun p ↦ clockArrivalTime γ ω p ≤ t
  let E_gt := E_s.filter fun p ↦ t < clockArrivalTime γ ω p
  have hSsub : S_t ⊆ boxSpikeEvents W ω s := fun p hp ↦ by
    obtain ⟨i, hi, n, rfl, h0p, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hp
    exact (mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0p, hle.trans hts⟩
  have hEt_sub : E_t ⊆ E_le := fun p hp ↦ by
    rw [Finset.mem_filter]
    rcases Finset.mem_union.mp hp with hpS | hpL
    · obtain ⟨i, hi, n, _, rfl, _, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
      exact ⟨Finset.mem_union_left _ (hSsub hpS), hle⟩
    · obtain ⟨i, hi, k, hk, n, hn, rfl, h0p, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      have hposγ : 0 < γ := by
        by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0p; linarith
      have hK_le : K_t ≤ totalPotential η + lambdaSup G w * (boxSpikeEvents W ω s).card :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card hSsub)) _
      have hnn := hn.trans_le (monotone_renewalCountNat streamCoord _
        (Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hts hposγ.le)))
      exact ⟨Finset.mem_union_right _
        ((mem_boxLeakEvents_iff G w).mpr ⟨i, hi, k, hk.trans_le hK_le, n, hnn,
          rfl, h0p, hle.trans hts⟩),
        hle⟩
  have hsplit :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_s.sort (· ≤ ·)) =
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_le.sort (· ≤ ·) ++ E_gt.sort (· ≤ ·)) := by
    let lo := neuronEventLinearOrder γ ω
    have heq := finset_sort_split_filter' lo E_s (fun p ↦ clockArrivalTime γ ω p ≤ t)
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
  let lo := neuronEventLinearOrder γ ω
  let q : NeuronClockIndex V × ℕ → Bool := fun p ↦ decide (p ∈ E_t)
  have hsf := finset_sort_eq_filter_of_subset'' lo hEt_sub
  have hpot_le : totalPotential η +
      lambdaSup G w * ((E_le.sort (· ≤ ·)).filter fun p ↦ q p && p.1.isLeft).length ≤ K_t := by
    have hflt : (E_le.sort (· ≤ ·)).filter (fun p ↦ q p && p.1.isLeft) =
        (E_t.sort (· ≤ ·)).filter (fun p ↦ p.1.isLeft) := by
      calc (E_le.sort (· ≤ ·)).filter (fun p ↦ q p && p.1.isLeft)
          = ((E_le.sort (· ≤ ·)).filter q).filter (fun p ↦ p.1.isLeft) := by
            clear hsf hEt_sub hsplit
            induction (E_le.sort (· ≤ ·)) with
            | nil => rfl
            | cons a l ih =>
              by_cases ha : q a = true <;> by_cases hl : a.1.isLeft = true <;>
                simp [ha, hl, ih]
        _ = (E_t.sort (· ≤ ·)).filter (fun p ↦ p.1.isLeft) := by
            dsimp only [q]; rw [← hsf]
    rw [hflt, count_isLeft_sort' lo S_t (boxLeakEvents G w γ W η ω t)
      (fun p hp ↦ by obtain ⟨i, _, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hp; rfl)
      (fun p hp ↦ by obtain ⟨i, _, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hp; rfl)]
  have hnoop : ∀ p ∈ E_le.sort (· ≤ ·), q p = false →
      ∃ (i : V) (k n : ℕ), p = (.inr (i, k), n) ∧ K_t ≤ k := by
    intro p hp hqf
    rw [Finset.mem_sort, Finset.mem_filter] at hp
    have hpnot : p ∉ E_t := by simpa [q] using hqf
    rcases Finset.mem_union.mp hp.1 with hpS | hpL
    · obtain ⟨i, hi, n, rfl, h0p, _⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
      exact absurd (Finset.mem_union_left _
        ((mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0p, hp.2⟩)) hpnot
    · obtain ⟨i, hi, k, _, n, _, rfl, h0p, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      have hposγ : 0 < γ := by
        by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0p; linarith
      refine ⟨i, k, n, rfl, ?_⟩
      by_contra hltK
      have hk' : k < K_t := Nat.lt_of_not_le hltK
      have hle_t : streamArrival γ n (ω (.inr (i, k))) ≤ t := hp.2
      have ht0 : 0 ≤ t := h0p.le.trans hle_t
      have harr : arrival streamCoord (n + 1) (ω (.inr (i, k))) ≤ (γ * t).toNNReal := by
        have : (arrival streamCoord (n + 1) (ω (.inr (i, k))) : ℝ) ≤ ((γ * t).toNNReal : ℝ) := by
          rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hposγ.le ht0)]
          rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle_t
          linarith
        exact_mod_cast this
      exact hpnot (Finset.mem_union_right _ ((mem_boxLeakEvents_iff G w).mpr
        ⟨i, hi, k, hk', n,
          Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr),
          rfl, h0p, hp.2⟩))
  have hpref : (let _ := neuronEventLinearOrder γ ω;
      (E_le.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η) = 0 := by
    have heq := foldl_filter_of_noop_leak' G w W q K_t (E_le.sort (· ≤ ·)) η hpot_le hnoop
    dsimp only [q] at heq
    rw [heq, ← hsf]
    exact h0
  rw [boxNeuronProcess_def]
  change (let _ := neuronEventLinearOrder γ ω; E_s.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η = 0
  rw [hsplit, List.foldl_append, hpref, foldl_applyBoxEvent_zero]

/-- Almost surely, `0` is an absorbing state for `neuronProcess`: once `neuronProcess ... t = 0`,
it remains `0` for all `s ≥ t`. -/
theorem ae_neuronProcess_eq_zero_of_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) {t s : ℝ}, t ≤ s →
      neuronProcess G w γ η ω t = 0 → neuronProcess G w γ η ω s = 0 := by
  filter_upwards [ae_nonexplosive_neuronGraphicalMeasure,
    ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ] with
      ω hlim hstab η t s hts h0
  obtain ⟨N, hN⟩ := hstab η s
  rw [← hN N le_rfl s le_rfl]
  exact boxNeuronProcess_eq_zero_of_le G w γ _ η hlim hts
    ((hN N le_rfl t hts).trans h0)

end ContinuityAndAbsorption

section SurvivalAndCriticalPoints

private lemma measureReal_mono_ae_fin {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {s₁ s₂ : Set α} (h : s₁ ≤ᵐ[μ] s₂) : μ.real s₁ ≤ μ.real s₂ :=
  ENNReal.toReal_mono (measure_ne_top μ s₂) (measure_mono_ae h)

/-- Global survival event `{ω | ∀ t ≥ 0, 1 ≤ |ξ_t^{η,γ}|}` on the graphical probability space. -/
def neuronGlobalSurvivalEvent {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (η : NeuronConfig V) : Set (NeuronClockSample V) :=
  {ω | ∀ t : ℝ, 0 ≤ t → 1 ≤ totalPotential (neuronProcess G w γ η ω t)}

/-- Definitional expansion of `neuronGlobalSurvivalEvent`. -/
theorem neuronGlobalSurvivalEvent_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (η : NeuronConfig V) :
    neuronGlobalSurvivalEvent G w γ η =
      {ω | ∀ t : ℝ, 0 ≤ t → 1 ≤ totalPotential (neuronProcess G w γ η ω t)} := by
  unfold neuronGlobalSurvivalEvent; rfl

/-- Membership characterization for `neuronGlobalSurvivalEvent`. -/
theorem mem_neuronGlobalSurvivalEvent_iff {V : Type*} [DecidableEq V] [Countable V]
    {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℕ} {γ : ℝ} {η : NeuronConfig V}
    {ω : NeuronClockSample V} :
    ω ∈ neuronGlobalSurvivalEvent G w γ η ↔
      ∀ t : ℝ, 0 ≤ t → 1 ≤ totalPotential (neuronProcess G w γ η ω t) := by
  unfold neuronGlobalSurvivalEvent; rfl

/-- Local survival event `{ω | ξ_t^{η,γ}(o) ≥ 1 i.o.}` on the graphical probability space. -/
def neuronLocalSurvivalEvent {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (η : NeuronConfig V) (o : V) :
    Set (NeuronClockSample V) :=
  {ω | ∀ t₀ : ℝ, ∃ t₁ : ℝ, t₀ < t₁ ∧ 1 ≤ neuronProcess G w γ η ω t₁ o}

/-- Definitional expansion of `neuronLocalSurvivalEvent`. -/
theorem neuronLocalSurvivalEvent_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (η : NeuronConfig V) (o : V) :
    neuronLocalSurvivalEvent G w γ η o =
      {ω | ∀ t₀ : ℝ, ∃ t₁ : ℝ, t₀ < t₁ ∧ 1 ≤ neuronProcess G w γ η ω t₁ o} := by
  unfold neuronLocalSurvivalEvent; rfl

/-- Membership characterization for `neuronLocalSurvivalEvent`. -/
theorem mem_neuronLocalSurvivalEvent_iff {V : Type*} [DecidableEq V] [Countable V]
    {G : SimpleGraph V} [G.LocallyFinite] {w : V → V → ℕ} {γ : ℝ} {η : NeuronConfig V} {o : V}
    {ω : NeuronClockSample V} :
    ω ∈ neuronLocalSurvivalEvent G w γ η o ↔
      ∀ t₀ : ℝ, ∃ t₁ : ℝ, t₀ < t₁ ∧ 1 ≤ neuronProcess G w γ η ω t₁ o := by
  unfold neuronLocalSurvivalEvent; rfl

/-- Almost surely, local survival implies global survival. -/
theorem neuronLocalSurvivalEvent_subset_neuronGlobalSurvivalEvent {V : Type*} [DecidableEq V]
    [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ)
    [IsValidWeightMatrix G w] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ)
    (η : NeuronConfig V) (o : V) :
    neuronLocalSurvivalEvent G w γ η o ≤ᵐ[neuronGraphicalMeasure V]
      neuronGlobalSurvivalEvent G w γ η := by
  filter_upwards [ae_neuronProcess_eq_zero_of_le G w hdeg γ] with ω hzero hloc t ht
  obtain ⟨t₁, ht₁, ho⟩ := hloc t
  by_contra hlt
  have htp : totalPotential (neuronProcess G w γ η ω t) = 0 := by omega
  have h1 := hzero η ht₁.le (totalPotential_eq_zero_iff.mp htp)
  have ho0 : neuronProcess G w γ η ω t₁ o = 0 := by rw [h1]; rfl
  omega

/-- Almost surely, global survival is equivalent to survival at all integer times `n : ℕ`. -/
theorem ae_iff_neuronGlobalSurvivalEvent_nat {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ω ∈ neuronGlobalSurvivalEvent G w γ η ↔
        ∀ n : ℕ, 1 ≤ totalPotential (neuronProcess G w γ η ω (n : ℝ)) := by
  filter_upwards [ae_neuronProcess_eq_zero_of_le G w hdeg γ] with ω hzero
  refine ⟨fun h n ↦ h n (Nat.cast_nonneg n), fun h t _ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge t
  by_contra hlt
  have htp : totalPotential (neuronProcess G w γ η ω t) = 0 := by omega
  have hn0 := hzero η hn (totalPotential_eq_zero_iff.mp htp)
  have hn1 := h n
  rw [hn0, totalPotential_zero] at hn1
  omega

/-- `neuronGlobalSurvivalEvent` is null-measurable under `neuronGraphicalMeasure V`. -/
theorem nullMeasurableSet_neuronGlobalSurvivalEvent {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V) :
    NullMeasurableSet (neuronGlobalSurvivalEvent G w γ η) (neuronGraphicalMeasure V) := by
  let E : Set (NeuronClockSample V) :=
    ⋂ n : ℕ, {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω (n : ℝ))}
  have hE_meas : MeasurableSet E := MeasurableSet.iInter fun n ↦
    measurableSet_le measurable_const (measurable_totalPotential_neuronProcess G w γ η (n : ℝ))
  have hae : neuronGlobalSurvivalEvent G w γ η =ᵐ[neuronGraphicalMeasure V] E := by
    filter_upwards [ae_iff_neuronGlobalSurvivalEvent_nat G w hdeg γ η] with ω hω
    simpa only [E, Set.mem_iInter, Set.mem_ofPred_eq, propext_iff] using propext hω
  exact hE_meas.nullMeasurableSet.congr hae.symm

/-- Almost surely, local survival at `o` is equivalent to visiting `o` at arbitrarily large rational
times. -/
theorem ae_iff_neuronLocalSurvivalEvent_rat {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V) (o : V) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ω ∈ neuronLocalSurvivalEvent G w γ η o ↔
        ∀ N : ℕ, ∃ q : ℚ, (N : ℝ) < (q : ℝ) ∧ 1 ≤ neuronProcess G w γ η ω (q : ℝ) o := by
  filter_upwards [ae_rightContinuous_neuronProcess G w hdeg γ] with ω hrc
  constructor
  · intro h N
    obtain ⟨t₁, ht₁, ho⟩ := h (N : ℝ)
    have ht₁0 : 0 ≤ t₁ := (Nat.cast_nonneg N).trans ht₁.le
    obtain ⟨δ, hδ, hconst⟩ := hrc η t₁ ht₁0
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right t₁ hδ)
    refine ⟨q, ht₁.trans hq1, ?_⟩
    rwa [hconst (q : ℝ) ⟨hq1.le, hq2.le⟩]
  · intro h t₀
    obtain ⟨N, hN⟩ := exists_nat_ge t₀
    obtain ⟨q, hNq, hq⟩ := h N
    exact ⟨(q : ℝ), hN.trans_lt hNq, hq⟩

/-- `neuronLocalSurvivalEvent` is null-measurable under `neuronGraphicalMeasure V`. -/
theorem nullMeasurableSet_neuronLocalSurvivalEvent {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V) (o : V) :
    NullMeasurableSet (neuronLocalSurvivalEvent G w γ η o) (neuronGraphicalMeasure V) := by
  let E : Set (NeuronClockSample V) :=
    ⋂ N : ℕ, ⋃ q : {q : ℚ // (N : ℝ) < (q : ℝ)},
      {ω | 1 ≤ neuronProcess G w γ η ω (q.1 : ℝ) o}
  have hE_meas : MeasurableSet E := MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun q ↦
    measurableSet_le measurable_const (measurable_neuronProcess_apply G w γ η (q.1 : ℝ) o)
  have hae : neuronLocalSurvivalEvent G w γ η o =ᵐ[neuronGraphicalMeasure V] E := by
    filter_upwards [ae_iff_neuronLocalSurvivalEvent_rat G w hdeg γ η o] with ω hω
    refine hω.trans ?_
    simp only [E, Set.mem_iInter, Set.mem_iUnion, Subtype.exists, Set.mem_ofPred_eq, exists_prop]
  exact hE_meas.nullMeasurableSet.congr hae.symm

/-- For `t ≤ s`, `ℙ(|ξ_s| ≥ 1) ≤ ℙ(|ξ_t| ≥ 1)`. -/
theorem prob_totalPotential_ge_one_anti {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V) {t s : ℝ} (hts : t ≤ s) :
    (neuronGraphicalMeasure V).real {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω s)} ≤
      (neuronGraphicalMeasure V).real {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω t)} := by
  refine measureReal_mono_ae_fin ?_
  filter_upwards [ae_neuronProcess_eq_zero_of_le G w hdeg γ] with ω hzero hs
  by_contra hlt
  have htp : totalPotential (neuronProcess G w γ η ω t) = 0 := by omega
  have hs0 := hzero η hts (totalPotential_eq_zero_iff.mp htp)
  rw [hs0, totalPotential_zero] at hs
  omega

/-- Exact limiting identity `lim_{t → ∞} ℙ(|ξ_t| ≥ 1) = ℙ(|ξ_t| ≥ 1, ∀ t ≥ 0)`. -/
theorem tendsto_prob_totalPotential_ge_one_atTop {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V) :
    Tendsto (fun t : ℝ ↦
      (neuronGraphicalMeasure V).real {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω t)})
      atTop (𝓝 ((neuronGraphicalMeasure V).real (neuronGlobalSurvivalEvent G w γ η))) := by
  let μ := neuronGraphicalMeasure V
  let E (n : ℕ) : Set (NeuronClockSample V) :=
    {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω (n : ℝ))}
  let F (n : ℕ) : Set (NeuronClockSample V) := ⋂ k ≤ n, E k
  have hF_meas (n : ℕ) : MeasurableSet (F n) := MeasurableSet.iInter fun k ↦
    MeasurableSet.iInter fun _ ↦
      measurableSet_le measurable_const (measurable_totalPotential_neuronProcess G w γ η (k : ℝ))
  have hF_anti : Antitone F := fun m n hmn ω hω ↦ by
    simp only [F, Set.mem_iInter] at hω ⊢
    exact fun k hk ↦ hω k (hk.trans hmn)
  have hF_eq_E (n : ℕ) : F n =ᵐ[μ] E n := by
    filter_upwards [ae_neuronProcess_eq_zero_of_le G w hdeg γ] with ω hzero
    refine ⟨fun h ↦ (Set.mem_iInter.mp (Set.mem_iInter.mp h n) le_rfl), fun hn ↦ ?_⟩
    simp only [F, Set.mem_iInter]
    intro k hk
    by_contra hlt
    have hk_lt : totalPotential (neuronProcess G w γ η ω (k : ℝ)) < 1 := by
      simpa only [E, Set.mem_ofPred_eq, not_le] using hlt
    have htp : totalPotential (neuronProcess G w γ η ω (k : ℝ)) = 0 := by omega
    have hn0 := hzero η (Nat.cast_le.mpr hk) (totalPotential_eq_zero_iff.mp htp)
    have hn1 : 1 ≤ totalPotential (neuronProcess G w γ η ω (n : ℝ)) := hn
    rw [hn0, totalPotential_zero] at hn1
    omega
  have hsurv_eq : neuronGlobalSurvivalEvent G w γ η =ᵐ[μ] ⋂ n : ℕ, F n := by
    filter_upwards [ae_iff_neuronGlobalSurvivalEvent_nat G w hdeg γ η] with ω hω
    refine hω.trans ?_
    simp only [F, Set.mem_iInter]
    exact ⟨fun h _ k _ ↦ h k, fun h n ↦ h n n le_rfl⟩
  have hlim_F : Tendsto (fun n : ℕ ↦ μ (F n)) atTop (𝓝 (μ (⋂ n : ℕ, F n))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (hF_meas n).nullMeasurableSet) hF_anti
      ⟨0, measure_ne_top _ _⟩
  have hlim_nat : Tendsto (fun n : ℕ ↦
      μ.real {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω (n : ℝ))})
      atTop (𝓝 (μ.real (neuronGlobalSurvivalEvent G w γ η))) := by
    have hreal : Tendsto (fun n : ℕ ↦ μ.real (F n)) atTop (𝓝 (μ.real (⋂ n : ℕ, F n))) :=
      (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp hlim_F
    rw [measureReal_congr hsurv_eq]
    exact hreal.congr fun n ↦ measureReal_congr (hF_eq_E n)
  let u (t : ℝ) : ℝ := μ.real {ω | 1 ≤ totalPotential (neuronProcess G w γ η ω t)}
  have hfloor : Tendsto (fun t : ℝ ↦ u (Nat.floor t : ℕ)) atTop
      (𝓝 (μ.real (neuronGlobalSurvivalEvent G w γ η))) :=
    hlim_nat.comp tendsto_nat_floor_atTop
  have hceil : Tendsto (fun t : ℝ ↦ u (Nat.ceil t : ℕ)) atTop
      (𝓝 (μ.real (neuronGlobalSurvivalEvent G w γ η))) :=
    hlim_nat.comp tendsto_nat_ceil_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hceil hfloor ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨0, fun t _ ↦ ?_⟩
    exact prob_totalPotential_ge_one_anti G w hdeg γ η (Nat.le_ceil t)
  · refine Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    exact prob_totalPotential_ge_one_anti G w hdeg γ η (Nat.floor_le ht)

/-- Local survival probability `ℙ_w(ξ_t^{e_o, γ}(o) ≥ 1 i.o.)`. -/
def probLocalSurvival {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (o : V) : ℝ :=
  (neuronGraphicalMeasure V).real (neuronLocalSurvivalEvent G w γ (unitConfig o) o)

/-- Definitional expansion of `probLocalSurvival`. -/
theorem probLocalSurvival_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (o : V) :
    probLocalSurvival G w γ o =
      (neuronGraphicalMeasure V).real (neuronLocalSurvivalEvent G w γ (unitConfig o) o) := by
  unfold probLocalSurvival; rfl

/-- Global survival probability `ℙ_w(|ξ_t^{e_o, γ}| ≥ 1, ∀ t ≥ 0)`. -/
def probGlobalSurvival {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (o : V) : ℝ :=
  (neuronGraphicalMeasure V).real (neuronGlobalSurvivalEvent G w γ (unitConfig o))

/-- Definitional expansion of `probGlobalSurvival`. -/
theorem probGlobalSurvival_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (o : V) :
    probGlobalSurvival G w γ o =
      (neuronGraphicalMeasure V).real (neuronGlobalSurvivalEvent G w γ (unitConfig o)) := by
  unfold probGlobalSurvival; rfl

/-- Local survival probability is always at most global survival probability. -/
theorem probLocalSurvival_le_probGlobalSurvival {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (o : V) :
    probLocalSurvival G w γ o ≤ probGlobalSurvival G w γ o := by
  rw [probLocalSurvival_def, probGlobalSurvival_def]
  exact measureReal_mono_ae_fin
    (neuronLocalSurvivalEvent_subset_neuronGlobalSurvivalEvent G w hdeg γ (unitConfig o) o)

/-- Critical leakage parameter `γ_l := sup {γ ≥ 0 : ℙ_w(ξ_t^{e_o, γ}(o) ≥ 1 i.o.) > 0}`. -/
def gammaLocal {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (o : V) : ℝ :=
  sSup {γ : ℝ | 0 ≤ γ ∧ 0 < probLocalSurvival G w γ o}

/-- Definitional expansion of `gammaLocal`. -/
theorem gammaLocal_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (o : V) :
    gammaLocal G w o = sSup {γ : ℝ | 0 ≤ γ ∧ 0 < probLocalSurvival G w γ o} := by
  unfold gammaLocal; rfl

/-- Critical leakage parameter `γ_g := sup {γ ≥ 0 : ℙ_w(|ξ_t^{e_o, γ}| ≥ 1, ∀ t ≥ 0) > 0}`. -/
def gammaGlobal {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (o : V) : ℝ :=
  sSup {γ : ℝ | 0 ≤ γ ∧ 0 < probGlobalSurvival G w γ o}

/-- Definitional expansion of `gammaGlobal`. -/
theorem gammaGlobal_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (o : V) :
    gammaGlobal G w o = sSup {γ : ℝ | 0 ≤ γ ∧ 0 < probGlobalSurvival G w γ o} := by
  unfold gammaGlobal; rfl

/-- Local survival critical value never exceeds global survival critical value whenever the
global-survival set is bounded above and local survival is nonempty. -/
theorem gammaLocal_le_gammaGlobal_of_bddAbove {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (o : V)
    (hne : {γ : ℝ | 0 ≤ γ ∧ 0 < probLocalSurvival G w γ o}.Nonempty)
    (hbdd : BddAbove {γ : ℝ | 0 ≤ γ ∧ 0 < probGlobalSurvival G w γ o}) :
    gammaLocal G w o ≤ gammaGlobal G w o := by
  refine csSup_le_csSup hbdd hne fun γ ⟨hγ, hpos⟩ ↦
    ⟨hγ, hpos.trans_le (probLocalSurvival_le_probGlobalSurvival G w hdeg γ o)⟩

end SurvivalAndCriticalPoints

end Papers.arxiv_2102_03416
