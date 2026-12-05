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

public import Papers.arxiv_2102_03416.SpikePaths

import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Excess.Memoryless

/-!
# Borel–Cantelli Non-Explosion and Full-Graph Spiking Neuron Process

This module proves almost-sure non-explosion of spike propagation on countable graphs of uniformly
bounded degree and constructs the canonical full-graph continuous-time spiking neuron process
`Papers.«arxiv-2102.03416».neuronProcess` as the stabilized limit of finite-box simulators
`Papers.«arxiv-2102.03416».boxNeuronProcess` along `canonExhaustion`.

## Main declarations

* `Papers.«arxiv-2102.03416».GoodNeuronSample`,
  `Papers.«arxiv-2102.03416».ae_mem_goodNeuronSample`: full-measure graphical sample event with
  positive increments, nonexplosive clocks, and pairwise distinct spike arrivals.
* `Papers.«arxiv-2102.03416».ae_finite_spikeReach`: almost-sure finiteness of spike-reachable
  vertices on bounded-degree graphs.
* `Papers.«arxiv-2102.03416».canonExhaustion`, `Papers.«arxiv-2102.03416».neuronProcess`: canonical
  exhaustion and full-graph spiking neuron process.
* `Papers.«arxiv-2102.03416».ae_eventually_boxNeuronProcess_eq_neuronProcess`,
  `Papers.«arxiv-2102.03416».ae_tendsto_neuronProcess_eq`,
  `Papers.«arxiv-2102.03416».ae_neuronProcess_mono_init`: almost-sure box stabilization,
  initial-configuration monotonicity, and total-potential spike bounds.

## Source correspondence

* `main.tex` (`\label{SEC2}`): Harris graphical non-explosion
  argument and full-graph process existence on countable bounded-degree graphs.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

/-! ### Borel–Cantelli non-explosion and canonical full-graph process `neuronProcess` -/

section NonExplosionAndProcess

private def ballFinset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (A : Finset V) : ℕ → Finset V
  | 0 => A
  | R + 1 => ballFinset G A R ∪ (ballFinset G A R).biUnion fun v ↦ G.neighborFinset v

private lemma subset_ballFinset_mono {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (A : Finset V) : Monotone (ballFinset G A) :=
  monotone_nat_of_le_succ fun _ ↦ Finset.subset_union_left

private lemma mem_ballFinset_of_isSpikeChain {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {A : Finset V} {ω : NeuronClockSample V} {s t : ℝ} :
    ∀ (R : ℕ) (L : List V) (u v : V),
      L.length ≤ R + 1 → L.head? = some u → u ∈ A → L.getLast? = some v →
      IsSpikeChain G ω s t L → v ∈ ballFinset G A R := by
  intro R
  induction R with
  | zero =>
    intro L u v hlen hhead hu hlast hchain
    cases L with
    | nil => exact False.elim ((isSpikeChain_nil G ω s t).mp hchain)
    | cons a L' =>
      cases L' with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hhead; subst hlast; exact hu
      | cons _ _ => simp at hlen
  | succ R ih =>
    intro L u v hlen hhead hu hlast hchain
    rcases L with _ | ⟨a, L'⟩
    · exact False.elim ((isSpikeChain_nil G ω s t).mp hchain)
    · by_cases hlen1 : (a :: L').length ≤ 1
      · cases L' with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst hhead; subst hlast
          exact subset_ballFinset_mono G A (Nat.zero_le (R + 1)) hu
        | cons _ _ => simp at hlen1
      · have hne : L' ≠ [] := by intro h; subst h; simp at hlen1
        rcases List.eq_nil_or_concat' L' with rfl | ⟨L₀, b, hLb⟩
        · exact absurd rfl hne
        have hfull : a :: L' = (a :: L₀) ++ [b] := by simp [hLb]
        have hlast_b : (a :: L').getLast? = some b := by
          rw [hfull, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
          simp
        have hvb : b = v := by rw [hlast_b] at hlast; exact Option.some.inj hlast
        subst hvb
        have hpre_chain : IsSpikeChain G ω s t (a :: L₀) := by
          have := isSpikeChain_take hchain (k := (a :: L₀).length) (by simp)
            (by rw [hfull]; simp)
          simpa [hfull] using this
        have hL₀_ne : a :: L₀ ≠ [] := List.cons_ne_nil _ _
        have hget : ∃ w₀ : V, (a :: L₀).getLast? = some w₀ :=
          ⟨(a :: L₀).getLast hL₀_ne, List.getLast?_eq_some_getLast hL₀_ne⟩
        obtain ⟨w₀, hw₀⟩ := hget
        have hw₀_ball : w₀ ∈ ballFinset G A R := by
          refine ih (a :: L₀) u w₀ ?_ ?_ hu hw₀ hpre_chain
          · rw [hfull, List.length_append, List.length_singleton] at hlen; omega
          · simpa [hfull] using hhead
        have hadj_bw : G.Adj w₀ b := by
          clear ih hu hhead hlast hlast_b hpre_chain hw₀_ball hlen hlen1 hLb hne
          have hsub : ∀ (p : List V) (s₁ : ℝ), p ≠ [] →
              IsSpikeChain G ω s₁ t (p ++ [b]) → p.getLast? = some w₀ → G.Adj w₀ b := by
            intro p
            induction p with
            | nil => intro _ hp; exact absurd rfl hp
            | cons x p ihp =>
              intro s₁ _ hch hgl
              cases p with
              | nil =>
                simp only [List.getLast?_singleton, Option.some.injEq] at hgl
                subst hgl
                rcases (isSpikeChain_cons_cons G ω s₁ t x b []).mp hch with
                  ⟨_, _, _, _, _, hadj, _⟩
                exact hadj
              | cons y p' =>
                rcases (isSpikeChain_cons_cons G ω s₁ t x y (p' ++ [b])).mp hch with
                  ⟨_, _, _, _, _, _, _, hr⟩
                exact ihp _ (List.cons_ne_nil _ _) hr (by simpa using hgl)
          exact hsub (a :: L₀) s (List.cons_ne_nil _ _) (hfull ▸ hchain) hw₀
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w₀, hw₀_ball, (G.mem_neighborFinset w₀ b).mpr hadj_bw⟩)

private lemma adj_of_isSpikeChain_append_singleton {V : Type*} {G : SimpleGraph V}
    {ω : NeuronClockSample V} {t : ℝ} :
    ∀ (p : List V) (s : ℝ) {w b : V}, p ≠ [] →
      IsSpikeChain G ω s t (p ++ [b]) → p.getLast? = some w → G.Adj w b := by
  intro p
  induction p with
  | nil => intro _ _ _ hp; exact absurd rfl hp
  | cons x p ihp =>
    intro s w b _ hch hgl
    cases p with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hgl
      subst hgl
      rcases (isSpikeChain_cons_cons G ω s t x b []).mp hch with ⟨_, _, _, _, _, hadj, _⟩
      exact hadj
    | cons y p' =>
      rcases (isSpikeChain_cons_cons G ω s t x y (p' ++ [b])).mp hch with
        ⟨_, _, _, _, _, _, _, hr⟩
      exact ihp _ (List.cons_ne_nil _ _) hr (by simpa using hgl)

private def walkRevFinset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (A : Finset V) : ℕ → Finset (List V)
  | 0 => A.image fun u ↦ [u]
  | R + 1 =>
    (walkRevFinset G A R).biUnion fun p ↦
      match p with
      | [] => ∅
      | u :: _ => (G.neighborFinset u).image fun w ↦ w :: p

private lemma card_walkRevFinset_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (A : Finset V) {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (R : ℕ) :
    (walkRevFinset G A R).card ≤ A.card * Δ ^ R := by
  induction R with
  | zero => simpa [walkRevFinset] using Finset.card_image_le
  | succ R ih =>
    let stepCard (p : List V) : ℕ :=
      match p with
      | [] => 0
      | u :: _ => ((G.neighborFinset u).image fun w ↦ w :: p).card
    have hstep (p : List V) : stepCard p ≤ Δ := by
      cases p with
      | nil => simp [stepCard]
      | cons u _ =>
        exact Finset.card_image_le.trans
          (by rw [G.card_neighborFinset_eq_degree]; exact hdeg u)
    calc (walkRevFinset G A (R + 1)).card
        ≤ ∑ p ∈ walkRevFinset G A R, stepCard p := by
          rw [walkRevFinset]
          refine Finset.card_biUnion_le.trans_eq ?_
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          cases p <;> simp [stepCard]
      _ ≤ ∑ _p ∈ walkRevFinset G A R, Δ := Finset.sum_le_sum fun p _ ↦ hstep p
      _ = (walkRevFinset G A R).card * Δ := by simp
      _ ≤ (A.card * Δ ^ R) * Δ := Nat.mul_le_mul_right Δ ih
      _ = A.card * Δ ^ (R + 1) := by rw [pow_succ, mul_assoc]

private lemma length_mem_walkRevFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {A : Finset V} :
    ∀ {R : ℕ} {p : List V}, p ∈ walkRevFinset G A R → p.length = R + 1 := by
  intro R
  induction R with
  | zero =>
    intro p hp
    simp only [walkRevFinset, Finset.mem_image] at hp
    rcases hp with ⟨u, _, rfl⟩; rfl
  | succ R ih =>
    intro p hp
    rw [walkRevFinset, Finset.mem_biUnion] at hp
    rcases hp with ⟨q, hq, hpq⟩
    cases q with
    | nil => simp at hpq
    | cons u rest =>
      simp only [Finset.mem_image] at hpq
      rcases hpq with ⟨w, _, rfl⟩
      simp [ih hq]

private lemma reverse_mem_walkRevFinset_of_isSpikeChain {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [G.LocallyFinite] {A : Finset V} {ω : NeuronClockSample V} {t : ℝ} :
    ∀ (R : ℕ) (L : List V) (s : ℝ) (u : V),
      L.length = R + 1 → L.head? = some u → u ∈ A → IsSpikeChain G ω s t L →
      L.reverse ∈ walkRevFinset G A R := by
  intro R
  induction R with
  | zero =>
    intro L s u hlen hhead hu _
    cases L with
    | nil => simp at hlen
    | cons a L' =>
      cases L' with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
        simpa [walkRevFinset] using hu
      | cons _ _ => simp at hlen
  | succ R ih =>
    intro L s u hlen hhead hu hchain
    have hne : L ≠ [] := by intro h; subst h; simp at hlen
    rcases List.eq_nil_or_concat' L with rfl | ⟨L₀, b, hLb⟩
    · exact absurd rfl hne
    have hL₀_len : L₀.length = R + 1 := by
      rw [hLb, List.length_append, List.length_singleton] at hlen; exact Nat.succ_inj.mp hlen
    have hL₀_ne : L₀ ≠ [] := by intro h; rw [h] at hL₀_len; simp at hL₀_len
    have hL₀_head : L₀.head? = some u := by
      cases L₀ with
      | nil => exact absurd rfl hL₀_ne
      | cons a _ => simpa [hLb] using hhead
    have hL₀_chain : IsSpikeChain G ω s t L₀ := by
      have := isSpikeChain_take hchain (k := L₀.length) (by omega)
        (by rw [hLb, List.length_append]; omega)
      simpa [hLb] using this
    have hrev_mem := ih L₀ s u hL₀_len hL₀_head hu hL₀_chain
    obtain ⟨w₀, tail, hw₀_rev⟩ : ∃ w₀ tail, L₀.reverse = w₀ :: tail := by
      cases hr : L₀.reverse with
      | nil => exact absurd (congrArg List.length hr) (by simp [hL₀_len])
      | cons w₀ tail => exact ⟨w₀, tail, rfl⟩
    have hL₀_split : L₀ = tail.reverse ++ [w₀] := by
      simpa [hw₀_rev] using (List.reverse_reverse L₀).symm
    have hw₀_last : L₀.getLast? = some w₀ := by
      rw [hL₀_split, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      simp
    have hadj_w₀b : G.Adj w₀ b :=
      adj_of_isSpikeChain_append_singleton L₀ s hL₀_ne (hLb ▸ hchain) hw₀_last
    rw [hLb, List.reverse_append, List.reverse_singleton, List.singleton_append, hw₀_rev,
      walkRevFinset, Finset.mem_biUnion]
    exact ⟨w₀ :: tail, hw₀_rev ▸ hrev_mem,
      Finset.mem_image.mpr ⟨b, (G.mem_neighborFinset w₀ b).mpr hadj_w₀b, rfl⟩⟩

private def ChainAt : (R : ℕ) → ℝ → ℝ → (Fin R → (ℕ → ℝ)) → Prop
  | 0, s, t, _ => s ≤ t
  | R + 1, s, t, w =>
    ∃ (n : ℕ) (τ : ℝ), s < τ ∧ τ ≤ t ∧ streamArrival 1 n (w 0) = τ ∧
      ChainAt R τ t (fun k ↦ w k.succ)

private lemma chainAt_mono_left :
    ∀ (R : ℕ) {s₁ s₂ t : ℝ} {w : Fin R → (ℕ → ℝ)},
      s₁ ≤ s₂ → ChainAt R s₂ t w → ChainAt R s₁ t w
  | 0, _, _, _, _, hs, h => hs.trans h
  | _ + 1, _, _, _, _, hs, ⟨n, τ, hsτ, hτt, harr, hrest⟩ =>
    ⟨n, τ, lt_of_le_of_lt hs hsτ, hτt, harr, hrest⟩

private lemma measurableSet_chainAt_prod (R : ℕ) (t : ℝ) :
    MeasurableSet {p : ℝ × (Fin R → (ℕ → ℝ)) | ChainAt R p.1 t p.2} := by
  induction R with
  | zero =>
    change MeasurableSet {p : ℝ × (Fin 0 → (ℕ → ℝ)) | p.1 ≤ t}
    exact measurableSet_le measurable_fst measurable_const
  | succ R ih =>
    have heq : {p : ℝ × (Fin (R + 1) → (ℕ → ℝ)) | ChainAt (R + 1) p.1 t p.2} =
        ⋃ n : ℕ, {p : ℝ × (Fin (R + 1) → (ℕ → ℝ)) | p.1 < streamArrival 1 n (p.2 0)} ∩
          {p | streamArrival 1 n (p.2 0) ≤ t} ∩
          {p | ChainAt R (streamArrival 1 n (p.2 0)) t (fun k ↦ p.2 k.succ)} := by
      ext ⟨s, w⟩
      simp only [Set.mem_ofPred_eq, ChainAt, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun ⟨n, τ, h1, h2, h3, h4⟩ ↦ ⟨n, ⟨⟨h3 ▸ h1, h3 ▸ h2⟩, h3 ▸ h4⟩⟩,
        fun ⟨n, ⟨h1, h2⟩, h4⟩ ↦ ⟨n, streamArrival 1 n (w 0), h1, h2, rfl, h4⟩⟩
    rw [heq]
    refine MeasurableSet.iUnion fun n ↦ ?_
    have ha : Measurable fun p : ℝ × (Fin (R + 1) → (ℕ → ℝ)) ↦ streamArrival 1 n (p.2 0) :=
      (measurable_streamArrival 1 n).comp ((measurable_pi_apply 0).comp measurable_snd)
    have hmap : Measurable fun p : ℝ × (Fin (R + 1) → (ℕ → ℝ)) ↦
        (streamArrival 1 n (p.2 0), fun k : Fin R ↦ p.2 k.succ) :=
      ha.prodMk (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k.succ).comp measurable_snd)
    exact ((measurableSet_lt measurable_fst ha).inter (measurableSet_le ha measurable_const)).inter
      (hmap ih)

private lemma measurableSet_chainAt (R : ℕ) (s t : ℝ) :
    MeasurableSet {w : Fin R → (ℕ → ℝ) | ChainAt R s t w} :=
  (measurable_const.prodMk measurable_id) (measurableSet_chainAt_prod R t)

private lemma measure_chainAt_le :
    ∀ (R : ℕ) {s t : ℝ}, 0 ≤ s → s ≤ t →
      (Measure.pi fun _ : Fin R ↦ poissonStreamMeasure) {w | ChainAt R s t w} ≤
        ENNReal.ofReal ((t - s) ^ R / (R.factorial : ℝ)) := by
  intro R
  induction R with
  | zero =>
    intro s t _ hst
    simp only [ChainAt, hst, Set.ofPred_true, pow_zero, Nat.factorial_zero, Nat.cast_one,
      div_one, ENNReal.ofReal_one]
    exact measure_mono (Set.subset_univ _) |>.trans (by simp)
  | succ R ih =>
    intro s t hs hst
    let μR : Measure (Fin R → (ℕ → ℝ)) := Measure.pi fun _ : Fin R ↦ poissonStreamMeasure
    let μR1 : Measure (Fin (R + 1) → (ℕ → ℝ)) :=
      Measure.pi fun _ : Fin (R + 1) ↦ poissonStreamMeasure
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (R + 1) ↦ (ℕ → ℝ)) 0
    have hmp : MeasurePreserving e μR1 (poissonStreamMeasure.prod μR) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (R + 1) ↦ poissonStreamMeasure) 0
    let S : Set (Fin (R + 1) → (ℕ → ℝ)) := {w | ChainAt (R + 1) s t w}
    have hS : MeasurableSet S := measurableSet_chainAt (R + 1) s t
    have hprod : μR1 S =
        ∫⁻ w₀, μR (Prod.mk w₀ ⁻¹' (e.symm ⁻¹' S)) ∂poissonStreamMeasure := by
      rw [← hmp.symm.measure_preimage hS.nullMeasurableSet,
        Measure.prod_apply (e.symm.measurable hS)]
    let X : (ℕ → ℝ) → ℝ := fun w₀ ↦ (renewalExcess streamCoord s.toNNReal w₀ : ℝ)
    have hind_sc : iIndepFun streamCoord poissonStreamMeasure := by
      let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
      rw [poissonStreamMeasure_def]
      exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)
    have hX_law : HasLaw X (expMeasure (1 : ℝ≥0)) poissonStreamMeasure :=
      hasLaw_renewalExcess_expMeasure measurable_streamCoord hind_sc
        (fun k ↦ by
          let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) :=
            isProbabilityMeasure_expMeasure one_pos
          have hev : HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) poissonStreamMeasure :=
            ⟨(measurable_pi_apply k).aemeasurable, by
              rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]⟩
          exact hev.congr <|
            (ae_pos_of_hasLaw_expMeasure hev).mono fun w hw ↦ Real.coe_toNNReal (w k) hw.le)
        s.toNNReal
    let u : ℝ := t - s
    have hu : 0 ≤ u := sub_nonneg.mpr hst
    let g : ℝ → ℝ≥0∞ :=
      Set.indicator (Set.Ioc 0 u) fun x ↦ ENNReal.ofReal ((u - x) ^ R / (R.factorial : ℝ))
    have hg_meas : Measurable g :=
      (ENNReal.measurable_ofReal.comp
        (((measurable_const.sub measurable_id).pow_const R).div_const _)).indicator
        measurableSet_Ioc
    have hbound_ae :
        (fun w₀ ↦ μR (Prod.mk w₀ ⁻¹' (e.symm ⁻¹' S))) ≤ᵐ[poissonStreamMeasure]
          fun w₀ ↦ g (X w₀) := by
      filter_upwards [ae_tendsto_arrival_streamCoord_atTop] with w₀ hlim
      let N := renewalCountNat streamCoord s.toNNReal w₀
      have hs_coe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs
      have hX_pos : 0 < X w₀ := renewalExcess_pos hlim s.toNNReal
      have hX_eq : s + X w₀ = streamArrival 1 N w₀ := by
        have hadd := congrArg NNReal.toReal (add_renewalExcess hlim s.toNNReal)
        simp only [NNReal.coe_add, hs_coe, coe_arrival_streamCoord] at hadd
        simp only [X, streamArrival_def, one_pos, ↓reduceIte, div_one]
        exact hadd
      have hpre_eq : Prod.mk w₀ ⁻¹' (e.symm ⁻¹' S) =
          {ws : Fin R → (ℕ → ℝ) | s + X w₀ ≤ t ∧ ChainAt R (s + X w₀) t ws} := by
        ext ws
        simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, ChainAt]
        have hw₀_0 : e.symm (w₀, ws) 0 = w₀ := by
          have := congrArg Prod.fst (e.apply_symm_apply (w₀, ws))
          simp [e]
        have hws_tail : (fun k : Fin R ↦ e.symm (w₀, ws) k.succ) = ws := by
          have := congrArg Prod.snd (e.apply_symm_apply (w₀, ws))
          simp [e]
        rw [hw₀_0, hws_tail]
        constructor
        · rintro ⟨n, τ, hsτ, hτt, rfl, hrest⟩
          have hNn : N ≤ n := by
            by_contra hlt
            have hle : n + 1 ≤ N := Nat.lt_of_not_ge hlt
            have harr_le := arrival_renewalCountNat_le hlim s.toNNReal
            have h1 : arrival streamCoord (n + 1) w₀ ≤ s.toNNReal :=
              (monotone_arrival streamCoord w₀ hle).trans harr_le
            have h2 : streamArrival 1 n w₀ ≤ s := by
              rw [streamArrival_def, ite_eq_left one_pos, div_one, ← coe_arrival_streamCoord,
                ← hs_coe]
              exact_mod_cast h1
            linarith
          have hle_arr : s + X w₀ ≤ streamArrival 1 n w₀ :=
            hX_eq ▸ monotone_streamArrival 1 w₀ hNn
          exact ⟨hle_arr.trans hτt, chainAt_mono_left R hle_arr hrest⟩
        · rintro ⟨hle_t, hrest⟩
          refine ⟨N, s + X w₀, ?_, hle_t, hX_eq.symm, hrest⟩
          linarith
      rw [hpre_eq]
      by_cases hXt : X w₀ ≤ u
      · have hmem : X w₀ ∈ Set.Ioc 0 u := ⟨hX_pos, hXt⟩
        simp only [g, Set.indicator_of_mem hmem]
        have hsX : s + X w₀ ≤ t := by dsimp [u] at hXt; linarith
        have hih := ih (hs.trans (le_add_of_nonneg_right hX_pos.le)) hsX
        have hset : {ws : Fin R → (ℕ → ℝ) | s + X w₀ ≤ t ∧ ChainAt R (s + X w₀) t ws} =
            {ws : Fin R → (ℕ → ℝ) | ChainAt R (s + X w₀) t ws} := by
          ext ws; simp [hsX]
        rw [hset]
        simpa only [u, show t - (s + X w₀) = t - s - X w₀ by ring] using hih
      · have hnot : X w₀ ∉ Set.Ioc 0 u := fun h ↦ hXt h.2
        simp only [g, Set.indicator_of_notMem hnot]
        have hempty : {ws : Fin R → (ℕ → ℝ) | s + X w₀ ≤ t ∧ ChainAt R (s + X w₀) t ws} = ∅ := by
          ext ws; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hle, _⟩; dsimp [u] at hXt; linarith
        rw [hempty, measure_empty]
    calc μR1 S
        = ∫⁻ w₀, μR (Prod.mk w₀ ⁻¹' (e.symm ⁻¹' S)) ∂poissonStreamMeasure := hprod
      _ ≤ ∫⁻ w₀, g (X w₀) ∂poissonStreamMeasure := lintegral_mono_ae hbound_ae
      _ = ∫⁻ x, g x ∂(expMeasure (1 : ℝ≥0)) := hX_law.lintegral_comp hg_meas.aemeasurable
      _ = ∫⁻ x, exponentialPDF 1 x * g x ∂volume := by
          rw [expMeasure_eq_withDensity]
          have hpdf_m : Measurable (exponentialPDF 1) := by
            simp_rw [funext (exponentialPDF_eq 1)]
            exact ENNReal.measurable_ofReal.comp
              (Measurable.ite measurableSet_Ici
                (measurable_const.mul (measurable_const.mul measurable_id).neg.exp)
                measurable_const)
          exact lintegral_withDensity_eq_lintegral_mul volume hpdf_m hg_meas
      _ ≤ ∫⁻ x, g x ∂volume := by
          refine lintegral_mono fun x ↦ ?_
          have hpdf_le : exponentialPDF 1 x ≤ 1 := by
            by_cases hx : 0 ≤ x
            · rw [exponentialPDF_of_nonneg hx, one_mul, ENNReal.ofReal_le_one]
              exact Real.exp_le_one_iff.mpr (by linarith)
            · rw [exponentialPDF_of_neg (not_le.mp hx)]; exact zero_le_one
          calc exponentialPDF 1 x * g x ≤ 1 * g x := by gcongr
            _ = g x := one_mul _
      _ = ∫⁻ x in Set.Ioc 0 u, ENNReal.ofReal ((u - x) ^ R / (R.factorial : ℝ)) := by
          exact lintegral_indicator measurableSet_Ioc _
      _ = ENNReal.ofReal (∫ x in Set.Ioc 0 u, (u - x) ^ R / (R.factorial : ℝ)) := by
          have hint : IntegrableOn (fun x : ℝ ↦ (u - x) ^ R / (R.factorial : ℝ)) (Set.Ioc 0 u) :=
            (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          exact (ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_mem measurableSet_Ioc |>.mono
            fun x hx ↦ div_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) R) (Nat.cast_nonneg _))).symm
      _ = ENNReal.ofReal ((t - s) ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
          congr 1
          have push_cast_eq : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; ring
          rw [← intervalIntegral.integral_of_le hu, intervalIntegral.integral_div,
            intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ y ^ R) u, sub_self, sub_zero,
            integral_pow, zero_pow (Nat.succ_ne_zero R), sub_zero, Nat.factorial_succ,
            Nat.cast_mul, div_div, mul_comm ((R : ℝ) + 1) _, ← push_cast_eq]
          simp [u, push_cast_eq, mul_comm]

/-- Good graphical sample event: every clock has strictly positive increments, nonexplosive partial
sums, and pairwise distinct arrival times across distinct spike clocks. -/
def GoodNeuronSample (V : Type*) : Set (NeuronClockSample V) :=
  {ω | (∀ (i : NeuronClockIndex V) (k : ℕ), 0 < ω i k) ∧
    (∀ i : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop) ∧
    (∀ (x y : V) (n₁ n₂ : ℕ), x ≠ y →
      streamArrival 1 n₁ (ω (.inl x)) ≠ streamArrival 1 n₂ (ω (.inl y)))}

/-- Definitional expansion of `GoodNeuronSample`. -/
theorem goodNeuronSample_def (V : Type*) :
    GoodNeuronSample V =
      {ω | (∀ (i : NeuronClockIndex V) (k : ℕ), 0 < ω i k) ∧
        (∀ i : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop) ∧
        (∀ (x y : V) (n₁ n₂ : ℕ), x ≠ y →
          streamArrival 1 n₁ (ω (.inl x)) ≠ streamArrival 1 n₂ (ω (.inl y)))} := by
  unfold GoodNeuronSample; rfl

/-- Membership characterization for `GoodNeuronSample`. -/
theorem mem_goodNeuronSample_iff {V : Type*} {ω : NeuronClockSample V} :
    ω ∈ GoodNeuronSample V ↔
      (∀ (i : NeuronClockIndex V) (k : ℕ), 0 < ω i k) ∧
        (∀ i : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop) ∧
        (∀ (x y : V) (n₁ n₂ : ℕ), x ≠ y →
          streamArrival 1 n₁ (ω (.inl x)) ≠ streamArrival 1 n₂ (ω (.inl y))) := by
  unfold GoodNeuronSample; rfl

private lemma ae_ne_of_infinitePi_null' {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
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

/-- Almost every sample under `neuronGraphicalMeasure V` belongs to `GoodNeuronSample V`. -/
theorem ae_mem_goodNeuronSample {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ω ∈ GoodNeuronSample V := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have hpos : ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ∀ (i : NeuronClockIndex V) (k : ℕ), 0 < ω i k := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ ?_
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : NeuronClockIndex V ↦ poissonStreamMeasure) i
    have hk : ∀ᵐ w ∂poissonStreamMeasure, 0 < w k := by
      have hmap : poissonStreamMeasure.map (fun w : ℕ → ℝ ↦ w k) = expMeasure 1 := by
        rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]
      exact ae_of_ae_map (measurable_pi_apply k).aemeasurable (hmap ▸ ae_pos_expMeasure 1)
    exact (neuronGraphicalMeasure_def V ▸ hmp.quasiMeasurePreserving.ae hk)
  have hlim : ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ∀ i : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω i)) atTop atTop := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hmp := measurePreserving_eval_infinitePi
      (fun _ : NeuronClockIndex V ↦ poissonStreamMeasure) i
    exact neuronGraphicalMeasure_def V ▸ hmp.quasiMeasurePreserving.ae
      ae_tendsto_arrival_streamCoord_atTop
  have hdisj : ∀ᵐ ω ∂(neuronGraphicalMeasure V),
      ∀ (x y : V) (n₁ n₂ : ℕ), x ≠ y →
        streamArrival 1 n₁ (ω (.inl x)) ≠ streamArrival 1 n₂ (ω (.inl y)) := by
    refine ae_all_iff.mpr fun x ↦ ae_all_iff.mpr fun y ↦ ae_all_iff.mpr fun n₁ ↦
      ae_all_iff.mpr fun n₂ ↦ ?_
    by_cases hxy : x = y
    · exact ae_of_all _ fun _ hne ↦ absurd hxy hne
    · rw [neuronGraphicalMeasure_def]
      exact (ae_ne_of_infinitePi_null' (by simpa using hxy) (measurable_streamArrival 1 n₁)
        (measurable_streamArrival 1 n₂)
        (poissonStreamMeasure_streamArrival_eq_zero one_pos n₂)).mono fun _ hω _ ↦ hω
  filter_upwards [hpos, hlim, hdisj] with ω h1 h2 h3
  exact mem_goodNeuronSample_iff.mpr ⟨h1, h2, h3⟩

private lemma measurePreserving_proj_walk {V : Type*} {R : ℕ} (u : Fin R → V)
    (hu : Function.Injective u) :
    MeasurePreserving (fun (ω : NeuronClockSample V) (k : Fin R) ↦ ω (.inl (u k)))
      (neuronGraphicalMeasure V) (Measure.pi fun _ : Fin R ↦ poissonStreamMeasure) := by
  let proj : NeuronClockSample V → (Fin R → (ℕ → ℝ)) := fun ω k ↦ ω (.inl (u k))
  refine ⟨measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Sum.inl (u k)), ?_⟩
  refine (Measure.pi_eq fun E hE ↦ ?_).symm
  rw [Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (Sum.inl (u k)))
    (MeasurableSet.univ_pi hE)]
  classical
  let idx : Fin R → NeuronClockIndex V := fun k ↦ .inl (u k)
  have hidx : Function.Injective idx := fun _ _ h ↦ hu (Sum.inl.inj h)
  let I : Finset (NeuronClockIndex V) := Finset.univ.image idx
  let E' (c : NeuronClockIndex V) : Set (ℕ → ℝ) :=
    if hc : ∃ k : Fin R, idx k = c then E hc.choose else Set.univ
  have hE'm : ∀ c ∈ I, MeasurableSet (E' c) := fun c _ ↦ by
    dsimp [E']; split_ifs with hc <;> [exact hE hc.choose; exact MeasurableSet.univ]
  have hpre : proj ⁻¹' Set.univ.pi E = (I : Set (NeuronClockIndex V)).pi E' := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      I, Finset.mem_image, proj, E']
    constructor
    · rintro h c ⟨k, _, rfl⟩
      have hc : ∃ k', idx k' = idx k := ⟨k, rfl⟩
      rw [dite_eq_left hc, hidx hc.choose_spec]
      exact h k
    · intro h k
      have hc : ∃ k', idx k' = idx k := ⟨k, rfl⟩
      have hk := h (idx k) ⟨k, Finset.mem_univ k, rfl⟩
      rwa [dite_eq_left hc, hidx hc.choose_spec] at hk
  rw [hpre, neuronGraphicalMeasure_def, Measure.infinitePi_pi _ hE'm]
  rw [Finset.prod_image (fun a _ b _ h ↦ hidx h)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  dsimp [E']
  have hc : ∃ k', idx k' = idx k := ⟨k, rfl⟩
  rw [dite_eq_left hc, hidx hc.choose_spec]

private lemma chainAt_of_nodup_isSpikeChain {V : Type*} {G : SimpleGraph V}
    {ω : NeuronClockSample V}
    (hdisj : ∀ (x y : V) (n₁ n₂ : ℕ), x ≠ y →
      streamArrival 1 n₁ (ω (.inl x)) ≠ streamArrival 1 n₂ (ω (.inl y))) :
    ∀ (R : ℕ) (L : List V) (s t : ℝ),
      L.Nodup → ∀ (hlen : L.length = R + 1), IsSpikeChain G ω s t L →
      (s = 0 ∨ ∃ x, x ∉ L ∧ ∃ n : ℕ, streamArrival 1 n (ω (.inl x)) = s) →
      ChainAt R s t (fun k : Fin R ↦ ω (.inl (L[k.1]'(by omega)))) := by
  intro R
  induction R with
  | zero =>
    intro L s t _ hlen hchain _
    cases L with
    | nil => simp at hlen
    | cons a L' =>
      cases L' with
      | nil => exact (isSpikeChain_singleton G ω s t a).mp hchain
      | cons _ _ => simp at hlen
  | succ R ih =>
    intro L s t hnd hlen hchain hs
    cases L with
    | nil => simp at hlen
    | cons a L' =>
      cases L' with
      | nil => simp at hlen
      | cons b vs =>
        rcases (isSpikeChain_cons_cons G ω s t a b vs).mp hchain with
          ⟨n, τ, hτ0, hsτ, hτt, hadj, harr, hr⟩
        have hlt : s < τ := by
          rcases hs with rfl | ⟨x, hx, m, hm⟩
          · exact hτ0
          · have hxa : x ≠ a := fun heq ↦ hx (heq ▸ List.mem_cons_self)
            exact lt_of_le_of_ne hsτ
              (fun hEq ↦ hdisj x a m n hxa (hm.trans (hEq.trans harr.symm)))
        have hnd' : (b :: vs).Nodup := (List.nodup_cons.mp hnd).2
        have ha_notMem : a ∉ b :: vs := (List.nodup_cons.mp hnd).1
        have hlen' : (b :: vs).length = R + 1 := Nat.succ_inj.mp hlen
        refine ⟨n, τ, hlt, hτt, harr, ?_⟩
        exact ih (b :: vs) τ t hnd' hlen' hr (Or.inr ⟨a, ha_notMem, n, harr⟩)

/-- Almost surely under `neuronGraphicalMeasure V`, on any countable locally finite graph of
uniformly bounded degree `∀ v, G.degree v ≤ Δ`, the set of vertices reachable from a finite seed
`A` by a `HasSpikePath` in `(0, t]` is finite. -/
theorem ae_finite_spikeReach {V : Type*} [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (A : Finset V) (t : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), {v : V | ∃ u ∈ A, HasSpikePath G ω 0 u t v}.Finite := by
  by_cases ht : t < 0
  · refine ae_of_all _ fun ω ↦ ?_
    have hempty : {v : V | ∃ u ∈ A, HasSpikePath G ω 0 u t v} = ∅ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, _, hp⟩
      linarith [hp.le]
    rw [hempty]; exact Set.finite_empty
  have ht0 : 0 ≤ t := not_lt.mp ht
  classical
  let nodupWalks (R : ℕ) : Finset (List V) := (walkRevFinset G A R).filter List.Nodup
  let BadEvent (R : ℕ) : Set (NeuronClockSample V) :=
    ⋃ p ∈ nodupWalks R,
      {ω | ∃ hp : p.length = R + 1,
        ChainAt R 0 t fun k : Fin R ↦
          ω (.inl (p.reverse[k.1]'(by rw [List.length_reverse, hp]; omega)))}
  have hbad_le (R : ℕ) :
      (neuronGraphicalMeasure V) (BadEvent R) ≤
        ENNReal.ofReal ((A.card : ℝ) * (((Δ : ℝ) * t) ^ R / (R.factorial : ℝ))) := by
    have hterm (p : List V) (hp_mem : p ∈ nodupWalks R) :
        (neuronGraphicalMeasure V)
          {ω | ∃ hp : p.length = R + 1,
            ChainAt R 0 t fun k : Fin R ↦
              ω (.inl (p.reverse[k.1]'(by rw [List.length_reverse, hp]; omega)))} ≤
          ENNReal.ofReal (t ^ R / (R.factorial : ℝ)) := by
      have hp_walk : p ∈ walkRevFinset G A R := (Finset.mem_filter.mp hp_mem).1
      have hp_nd : p.Nodup := (Finset.mem_filter.mp hp_mem).2
      have hlen_p : p.length = R + 1 := length_mem_walkRevFinset hp_walk
      have hnd_rev : p.reverse.Nodup := List.nodup_reverse.mpr hp_nd
      let u : Fin R → V := fun k ↦ p.reverse[k.1]'(by rw [List.length_reverse, hlen_p]; omega)
      have hu_inj : Function.Injective u := by
        intro i j hij
        have hget := List.nodup_iff_injective_get.mp hnd_rev
          (a₁ := ⟨i.1, by rw [List.length_reverse, hlen_p]; omega⟩)
          (a₂ := ⟨j.1, by rw [List.length_reverse, hlen_p]; omega⟩) hij
        exact Fin.ext (Fin.mk.inj hget)
      let proj : NeuronClockSample V → (Fin R → (ℕ → ℝ)) := fun ω k ↦ ω (.inl (u k))
      have hmp := measurePreserving_proj_walk u hu_inj
      have hmeas := measurableSet_chainAt R 0 t
      have hpre :
          {ω : NeuronClockSample V | ∃ hp : p.length = R + 1,
            ChainAt R 0 t fun k : Fin R ↦
              ω (.inl (p.reverse[k.1]'(by rw [List.length_reverse, hp]; omega)))} =
          proj ⁻¹' {w | ChainAt R 0 t w} := by
        ext ω
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hlen_p, h⟩⟩
      rw [hpre, hmp.measure_preimage hmeas.nullMeasurableSet]
      exact (measure_chainAt_le R le_rfl ht0).trans_eq (by rw [sub_zero])
    calc (neuronGraphicalMeasure V) (BadEvent R)
        ≤ ∑ p ∈ nodupWalks R,
            (neuronGraphicalMeasure V)
              {ω | ∃ hp : p.length = R + 1,
                ChainAt R 0 t fun k : Fin R ↦
                  ω (.inl (p.reverse[k.1]'(by rw [List.length_reverse, hp]; omega)))} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ nodupWalks R, ENNReal.ofReal (t ^ R / (R.factorial : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((nodupWalks R).card : ℝ≥0∞) * ENNReal.ofReal (t ^ R / (R.factorial : ℝ)) := by simp
      _ ≤ ((A.card * Δ ^ R : ℕ) : ℝ≥0∞) * ENNReal.ofReal (t ^ R / (R.factorial : ℝ)) := by
          gcongr
          exact (Finset.card_filter_le _ _).trans (card_walkRevFinset_le G A hdeg R)
      _ = ENNReal.ofReal ((A.card : ℝ) * (((Δ : ℝ) * t) ^ R / (R.factorial : ℝ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          push_cast
          rw [mul_pow]
          ring
  have hsum_ne_top : ∑' R : ℕ, (neuronGraphicalMeasure V) (BadEvent R) ≠ ⊤ := by
    have hsum_real : Summable fun R : ℕ ↦ (A.card : ℝ) * (((Δ : ℝ) * t) ^ R / (R.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial ((Δ : ℝ) * t)).mul_left (A.card : ℝ)
    have htsum_ne : ∑' R : ℕ, ENNReal.ofReal
        ((A.card : ℝ) * (((Δ : ℝ) * t) ^ R / (R.factorial : ℝ))) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun R ↦ mul_nonneg (Nat.cast_nonneg _)
          (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) ht0) R) (Nat.cast_nonneg _)))
        hsum_real]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hbad_le)
  filter_upwards [ae_eventually_notMem hsum_ne_top, ae_mem_goodNeuronSample] with ω hnot hgood
  rw [Filter.eventually_atTop] at hnot
  obtain ⟨R, hR⟩ := hnot
  have hnotR := hR R le_rfl
  refine (ballFinset G A R).finite_toSet.subset fun v ⟨u, huA, hp⟩ ↦ ?_
  obtain ⟨L, hnd, hhead, hlast, hchain⟩ := exists_nodup_isSpikeChain_of_hasSpikePath hp
  have hlen_le : L.length ≤ R + 1 := by
    by_contra hgt
    have hge : R + 1 ≤ L.length := by omega
    let L' := L.take (R + 1)
    have hL'_len : L'.length = R + 1 := by simp [L', hge]
    have hL'_nd : L'.Nodup := hnd.take
    have hL'_chain : IsSpikeChain G ω 0 t L' := isSpikeChain_take hchain (by omega) hge
    have hL'_head : L'.head? = some u := by
      cases L with
      | nil => simp at hhead
      | cons a _ => simpa [L'] using hhead
    have hrev_walk : L'.reverse ∈ nodupWalks R :=
      Finset.mem_filter.mpr
        ⟨reverse_mem_walkRevFinset_of_isSpikeChain R L' 0 u hL'_len hL'_head huA hL'_chain,
          List.nodup_reverse.mpr hL'_nd⟩
    have hrev_len : L'.reverse.length = R + 1 := by rw [List.length_reverse, hL'_len]
    have hch_at := chainAt_of_nodup_isSpikeChain ((mem_goodNeuronSample_iff.mp hgood).2.2)
      R L' 0 t hL'_nd hL'_len hL'_chain (Or.inl rfl)
    refine hnotR (Set.mem_iUnion₂.mpr ⟨L'.reverse, hrev_walk, hrev_len, ?_⟩)
    simp only [List.reverse_reverse]
    exact hch_at
  exact mem_ballFinset_of_isSpikeChain R L u v hlen_le hhead huA hlast hchain

/-- Canonical monotone finite exhaustion of any countable vertex type `V`. -/
def canonExhaustion (V : Type*) [DecidableEq V] [Countable V] (n : ℕ) : Finset V :=
  (Finset.range n).biUnion fun k ↦ ((Encodable.ofCountable V).decode k).toFinset

/-- Definitional expansion of `canonExhaustion`. -/
theorem canonExhaustion_def (V : Type*) [DecidableEq V] [Countable V] (n : ℕ) :
    canonExhaustion V n =
      (Finset.range n).biUnion fun k ↦ ((Encodable.ofCountable V).decode k).toFinset := by
  unfold canonExhaustion; rfl

/-- `canonExhaustion V` is monotone in `n`. -/
theorem canonExhaustion_mono (V : Type*) [DecidableEq V] [Countable V] :
    Monotone (canonExhaustion V) := by
  intro m n hmn v hv
  simp only [canonExhaustion, Finset.mem_biUnion, Finset.mem_range, Option.mem_toFinset] at hv ⊢
  obtain ⟨k, hk, hdec⟩ := hv
  exact ⟨k, hk.trans_le hmn, hdec⟩

/-- Every vertex `v : V` eventually lies in `canonExhaustion V n`. -/
theorem exists_mem_canonExhaustion {V : Type*} [DecidableEq V] [Countable V] (v : V) :
    ∃ n : ℕ, v ∈ canonExhaustion V n := by
  let e := Encodable.ofCountable V
  refine ⟨e.encode v + 1, Finset.mem_biUnion.mpr ⟨e.encode v,
    Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
  simp [e]

/-- Any finite set `F : Finset V` is eventually contained in `canonExhaustion V N`. -/
theorem exists_subset_canonExhaustion {V : Type*} [DecidableEq V] [Countable V] (F : Finset V) :
    ∃ N : ℕ, F ⊆ canonExhaustion V N := by
  classical
  have hmem : ∀ v ∈ F, ∃ n : ℕ, v ∈ canonExhaustion V n :=
    fun v _ ↦ exists_mem_canonExhaustion v
  choose idx hidx using hmem
  refine ⟨F.attach.sup fun v ↦ idx v.1 v.2, fun v hv ↦ ?_⟩
  exact canonExhaustion_mono V
    (Finset.le_sup (f := fun x : ↥F ↦ idx x.1 x.2) (Finset.mem_attach F ⟨v, hv⟩))
    (hidx v hv)

/-- Canonical full-graph spiking neuron process `ξ_t^{η, γ}` on a countable locally finite graph,
equal to the stabilized finite-box approximation along `canonExhaustion V n ∪ η.support`. -/
def neuronProcess {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → V → ℕ) (γ : ℝ) (η : NeuronConfig V) (ω : NeuronClockSample V) (t : ℝ) :
    NeuronConfig V :=
  let B (n : ℕ) := boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t
  @dite _ (∃ N : ℕ, ∀ n ≥ N, B n = B N) (Classical.propDecidable _) (fun h ↦ B h.choose) (fun _ ↦ η)

/-- Definitional expansion of `neuronProcess`. -/
theorem neuronProcess_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (η : NeuronConfig V) (ω : NeuronClockSample V)
    (t : ℝ) :
    neuronProcess G w γ η ω t =
      let B (n : ℕ) := boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t
      @dite _ (∃ N : ℕ, ∀ n ≥ N, B n = B N) (Classical.propDecidable _)
        (fun h ↦ B h.choose) (fun _ ↦ η) := by
  unfold neuronProcess; rfl

/-- For `t ≤ 0`, `neuronProcess` equals the initial configuration `η` everywhere. -/
theorem neuronProcess_of_nonpos {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (η : NeuronConfig V) (ω : NeuronClockSample V)
    {t : ℝ} (ht : t ≤ 0) : neuronProcess G w γ η ω t = η := by
  dsimp only [neuronProcess]
  have hconst : ∀ n : ℕ, boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t = η :=
    fun n ↦ boxNeuronProcess_of_nonpos G w γ _ η ω ht
  have hex : ∃ N : ℕ, ∀ n ≥ N,
      boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t =
        boxNeuronProcess G w γ (canonExhaustion V N ∪ η.support) η ω t :=
    ⟨0, fun n _ ↦ by rw [hconst n, hconst 0]⟩
  rw [dite_eq_left hex, hconst]

/-- At `t = 0`, `neuronProcess` equals `η` everywhere. -/
@[simp]
theorem neuronProcess_zero {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (η : NeuronConfig V) (ω : NeuronClockSample V) :
    neuronProcess G w γ η ω 0 = η :=
  neuronProcess_of_nonpos G w γ η ω le_rfl

private lemma boxNeuronProcess_zero_init {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (ω : NeuronClockSample V)
    (t : ℝ) : boxNeuronProcess G w γ W 0 ω t = 0 := by
  rw [boxNeuronProcess_def]
  have hfold : ∀ l : List (NeuronClockIndex V × ℕ),
      l.foldl (applyBoxEvent G w W) (0 : NeuronConfig V) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      rcases p with ⟨c, n⟩
      rcases c with i | ⟨i, k⟩
      · rw [List.foldl_cons, applyBoxEvent_inl, spikeJumpOn_of_eq_zero G w W (by simp), ih]
      · rw [List.foldl_cons, applyBoxEvent_inr, leakJump_of_le i (Nat.zero_le k), ih]
  exact hfold _

/-- Starting from `0`, `neuronProcess` stays `0` everywhere. -/
@[simp]
theorem neuronProcess_zero_init {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (ω : NeuronClockSample V) (t : ℝ) :
    neuronProcess G w γ 0 ω t = 0 := by
  dsimp only [neuronProcess]
  have h0 : ∀ n : ℕ,
      boxNeuronProcess G w γ (canonExhaustion V n ∪ (0 : NeuronConfig V).support) 0 ω t = 0 :=
    fun n ↦ boxNeuronProcess_zero_init G w γ _ ω t
  have hex : ∃ N : ℕ, ∀ n ≥ N,
      boxNeuronProcess G w γ (canonExhaustion V n ∪ (0 : NeuronConfig V).support) 0 ω t =
        boxNeuronProcess G w γ (canonExhaustion V N ∪ (0 : NeuronConfig V).support) 0 ω t :=
    ⟨0, fun n _ ↦ by rw [h0 n, h0 0]⟩
  rw [dite_eq_left hex, h0]

private lemma neuronProcess_eq_of_spikeReach {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ)
    {F : Finset V} {η : NeuronConfig V} {ω : NeuronClockSample V} {t : ℝ}
    (hreach : ∀ v, (∃ u ∈ η.support, HasSpikePath G ω 0 u t v) → v ∈ F) :
    let K₁ := F ∪ F.biUnion fun v ↦ G.neighborFinset v
    neuronProcess G w γ η ω t = boxNeuronProcess G w γ K₁ η ω t ∧
      ∀ W : Finset V, K₁ ⊆ W →
        boxNeuronProcess G w γ W η ω t = boxNeuronProcess G w γ K₁ η ω t := by
  intro K₁
  have hstab : ∀ W : Finset V, K₁ ⊆ W →
      boxNeuronProcess G w γ W η ω t = boxNeuronProcess G w γ K₁ η ω t :=
    fun W hKW ↦ boxNeuronProcess_eq_of_spikeReach G w γ hreach hKW
  obtain ⟨N₀, hN₀⟩ := exists_subset_canonExhaustion K₁
  have hB : ∀ n ≥ N₀, boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t =
      boxNeuronProcess G w γ K₁ η ω t := fun n hn ↦
    hstab _ (hN₀.trans ((canonExhaustion_mono V hn).trans Finset.subset_union_left))
  have hex : ∃ N : ℕ, ∀ n ≥ N,
      boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t =
        boxNeuronProcess G w γ (canonExhaustion V N ∪ η.support) η ω t :=
    ⟨N₀, fun n hn ↦ (hB n hn).trans (hB N₀ le_rfl).symm⟩
  refine ⟨?_, hstab⟩
  dsimp only [neuronProcess]
  rw [dite_eq_left hex]
  let m := max hex.choose N₀
  exact (hex.choose_spec m (le_max_left _ _)).symm.trans (hB m (le_max_right _ _))

/-- Almost surely under `neuronGraphicalMeasure V`, on any bounded-degree graph, the finite-box
approximations stabilize simultaneously for all `t ≤ T` to `neuronProcess`. -/
theorem ae_eventually_boxNeuronProcess_eq_neuronProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V) (T : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T,
      boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t =
        neuronProcess G w γ η ω t := by
  filter_upwards [ae_finite_spikeReach G hdeg η.support (max T 0)] with ω hfin
  let F := hfin.toFinset ∪ η.support
  let K₁ := F ∪ F.biUnion fun v ↦ G.neighborFinset v
  obtain ⟨N, hN⟩ := exists_subset_canonExhaustion K₁
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have hreach : ∀ v, (∃ u ∈ η.support, HasSpikePath G ω 0 u t v) → v ∈ F := by
    rintro v ⟨u, hu, hp⟩
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr
      ⟨u, hu, hp.mono_right (ht.trans (le_max_left T 0))⟩)
  obtain ⟨hnp, hstab⟩ := neuronProcess_eq_of_spikeReach G w γ hreach
  rw [hnp, hstab _ (hN.trans ((canonExhaustion_mono V hn).trans Finset.subset_union_left))]

/-- Almost surely under `neuronGraphicalMeasure V`, `boxNeuronProcess` along any monotone covering
exhaustion `W` eventually equals `neuronProcess G w γ η ω t` simultaneously for all `t ≤ T`. -/
theorem ae_tendsto_neuronProcess_eq {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V)
    (W : ℕ → Finset V) (hW_mono : Monotone W) (hW_cov : ∀ v : V, ∃ n, v ∈ W n) (T : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T,
      boxNeuronProcess G w γ (W n ∪ η.support) η ω t = neuronProcess G w γ η ω t := by
  filter_upwards [ae_finite_spikeReach G hdeg η.support (max T 0)] with ω hfin
  let F := hfin.toFinset ∪ η.support
  let K₁ := F ∪ F.biUnion fun v ↦ G.neighborFinset v
  have hmem : ∀ v ∈ K₁, ∃ n, v ∈ W n := fun v _ ↦ hW_cov v
  choose idx hidx using hmem
  let N : ℕ := K₁.attach.sup fun v ↦ idx v.1 v.2
  have hKN : K₁ ⊆ W N := fun v hv ↦
    hW_mono (Finset.le_sup (f := fun x : ↥K₁ ↦ idx x.1 x.2) (Finset.mem_attach K₁ ⟨v, hv⟩))
      (hidx v hv)
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have hreach : ∀ v, (∃ u ∈ η.support, HasSpikePath G ω 0 u t v) → v ∈ F := by
    rintro v ⟨u, hu, hp⟩
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr
      ⟨u, hu, hp.mono_right (ht.trans (le_max_left T 0))⟩)
  obtain ⟨hnp, hstab⟩ := neuronProcess_eq_of_spikeReach G w γ hreach
  rw [hnp, hstab _ (hKN.trans ((hW_mono hn).trans Finset.subset_union_left))]

/-- Simultaneous non-explosion event across all initial configurations and integer horizons. -/
theorem ae_forall_eventually_boxNeuronProcess_eq_neuronProcess {V : Type*} [DecidableEq V]
    [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ)
    [IsValidWeightMatrix G w] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) (T : ℝ),
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T,
        boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t =
          neuronProcess G w γ η ω t := by
  have hall : ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) (k : ℕ),
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ (k : ℝ),
        boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t =
          neuronProcess G w γ η ω t :=
    ae_all_iff.mpr fun η ↦ ae_all_iff.mpr fun k ↦
      ae_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ η (k : ℝ)
  filter_upwards [hall] with ω hω η T
  obtain ⟨k, hk⟩ := exists_nat_ge T
  obtain ⟨N, hN⟩ := hω η k
  exact ⟨N, fun n hn t ht ↦ hN n hn t (ht.trans hk)⟩

/-- Monotonicity of `neuronProcess` in the initial configuration whenever both finite-box
approximations stabilize. -/
theorem neuronProcess_mono_init {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ)
    {η₁ η₂ : NeuronConfig V} (hη : η₁ ≤ η₂) (ω : NeuronClockSample V) (t : ℝ)
    (h₁ : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      boxNeuronProcess G w γ (canonExhaustion V n ∪ η₁.support) η₁ ω t =
        neuronProcess G w γ η₁ ω t)
    (h₂ : ∃ N₂ : ℕ, ∀ n ≥ N₂,
      boxNeuronProcess G w γ (canonExhaustion V n ∪ η₂.support) η₂ ω t =
        neuronProcess G w γ η₂ ω t) :
    neuronProcess G w γ η₁ ω t ≤ neuronProcess G w γ η₂ ω t := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  let N := max N₁ N₂
  rw [← hN₁ N (le_max_left _ _), ← hN₂ N (le_max_right _ _)]
  have hsupp : η₁.support ⊆ η₂.support := Finsupp.support_mono hη
  have hbox : canonExhaustion V N ∪ η₁.support ⊆ canonExhaustion V N ∪ η₂.support :=
    Finset.union_subset_union_right hsupp
  exact (boxNeuronProcess_mono_box G w γ hbox Finset.subset_union_right ω t).trans
    (boxNeuronProcess_mono_init G w γ _ hη ω t)

/-- Almost-sure initial-configuration monotonicity of `neuronProcess` simultaneously for all
configurations and times. -/
theorem ae_neuronProcess_mono_init {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] {Δ : ℕ}
    (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ ⦃η₁ η₂ : NeuronConfig V⦄, η₁ ≤ η₂ → ∀ t : ℝ,
      neuronProcess G w γ η₁ ω t ≤ neuronProcess G w γ η₂ ω t := by
  filter_upwards [ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ] with
      ω hω η₁ η₂ hη t
  obtain ⟨N₁, hN₁⟩ := hω η₁ t
  obtain ⟨N₂, hN₂⟩ := hω η₂ t
  exact neuronProcess_mono_init G w γ hη ω t
    ⟨N₁, fun n hn ↦ hN₁ n hn t le_rfl⟩ ⟨N₂, fun n hn ↦ hN₂ n hn t le_rfl⟩

/-- Almost surely, every finite-box simulator with `η.support ⊆ W` is dominated by `neuronProcess`.
-/
theorem ae_boxNeuronProcess_le_neuronProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) (W : Finset V) (t : ℝ),
      η.support ⊆ W → boxNeuronProcess G w γ W η ω t ≤ neuronProcess G w γ η ω t := by
  filter_upwards [ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ] with
      ω hω η W t hsupp
  obtain ⟨N₁, hN₁⟩ := exists_subset_canonExhaustion W
  obtain ⟨N₂, hN₂⟩ := hω η t
  let N := max N₁ N₂
  rw [← hN₂ N (le_max_right _ _) t le_rfl]
  exact boxNeuronProcess_mono_box G w γ
    (hN₁.trans ((canonExhaustion_mono V (le_max_left _ _)).trans Finset.subset_union_left))
    hsupp ω t

/-- Almost surely, `totalPotential (neuronProcess G w γ η ω t)` is bounded by
`totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card` for a stabilizing finite box `W`.
-/
theorem ae_totalPotential_neuronProcess_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w]
    {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) (η : NeuronConfig V) (t : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∃ W : Finset V, η.support ⊆ W ∧
      totalPotential (neuronProcess G w γ η ω t) ≤
        totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card := by
  filter_upwards [ae_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ η t] with ω ⟨N, hN⟩
  refine ⟨canonExhaustion V N ∪ η.support, Finset.subset_union_right, ?_⟩
  rw [← hN N le_rfl t le_rfl]
  exact totalPotential_boxNeuronProcess_le G w γ _ η ω t

end NonExplosionAndProcess

end Papers.arxiv_2102_03416
