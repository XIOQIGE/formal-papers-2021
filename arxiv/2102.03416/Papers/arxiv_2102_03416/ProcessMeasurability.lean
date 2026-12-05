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

public import Papers.arxiv_2102_03416.Process

import Mathlib.Data.Finsupp.Encodable

/-!
# Measurability of Finite-Box and Full-Graph Spiking Neuron Processes

This module establishes measurability of event indicators, configuration-level events, and
arbitrary observables evaluated on `boxNeuronProcess` and `neuronProcess`.

## Main declarations

* `Papers.«arxiv-2102.03416».measurableSet_eq_boxNeuronProcess`,
  `Papers.«arxiv-2102.03416».measurableSet_eq_neuronProcess`: measurability of point events
  `{ω | boxNeuronProcess ... = ξ}` and `{ω | neuronProcess ... = ξ}`.
* `Papers.«arxiv-2102.03416».measurable_comp_boxNeuronProcess`,
  `Papers.«arxiv-2102.03416».measurable_comp_neuronProcess`: measurability of arbitrary
  observables `f (boxNeuronProcess ...)` and `f (neuronProcess ...)` on countable graphs.
* `Papers.«arxiv-2102.03416».measurable_neuronProcess_apply`,
  `Papers.«arxiv-2102.03416».measurable_totalPotential_neuronProcess`: measurability of vertex
  potentials and total potential.

## Source correspondence

* `main.tex` (`\label{SEC2}`): measurability of the graphical
  spiking neuron process and finite-box approximations.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

section Measurability

private lemma neuronEventLinearOrder_le_iff {V : Type*} (γ : ℝ) (ω : NeuronClockSample V)
    (p q : NeuronClockIndex V × ℕ) :
    (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω; p ≤ q) ↔
      let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
      neuronEventKey γ ω p ≤ neuronEventKey γ ω q :=
  Iff.rfl

private lemma measurableSet_neuronEventKey_le {V : Type*} (γ : ℝ)
    (p q : NeuronClockIndex V × ℕ) :
    MeasurableSet {ω : NeuronClockSample V |
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
      p ≤ q} := by
  let tag : NeuronClockIndex V × ℕ → Bool ×ₗ (V ×ₗ (ℕ ×ₗ ℕ))
    | (.inl i, n) => toLex (false, toLex (i, toLex (0, n)))
    | (.inr (i, k), n) => toLex (true, toLex (i, toLex (k, n)))
  have hle_iff (ω : NeuronClockSample V) :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω; p ≤ q) ↔
        clockArrivalTime γ ω p < clockArrivalTime γ ω q ∨
          (clockArrivalTime γ ω p = clockArrivalTime γ ω q ∧
            let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
            tag p ≤ tag q) := by
    rw [neuronEventLinearOrder_le_iff γ ω p q]
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    have hkey (r : NeuronClockIndex V × ℕ) :
        neuronEventKey γ ω r = toLex (clockArrivalTime γ ω r, tag r) := by
      rcases r with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
    rw [hkey p, hkey q]
    exact Prod.Lex.toLex_le_toLex
  have hmeas_arr (r : NeuronClockIndex V × ℕ) :
      Measurable fun ω : NeuronClockSample V ↦ clockArrivalTime γ ω r := by
    rcases r with ⟨c, n⟩
    rcases c with i | ⟨i, k⟩
    · exact (measurable_streamArrival 1 n).comp (measurable_pi_apply (Sum.inl i))
    · exact (measurable_streamArrival γ n).comp (measurable_pi_apply (Sum.inr (i, k)))
  have heq : {ω : NeuronClockSample V |
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω; p ≤ q} =
      {ω | clockArrivalTime γ ω p < clockArrivalTime γ ω q} ∪
        ({ω | clockArrivalTime γ ω p = clockArrivalTime γ ω q} ∩
          {ω | let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
               tag p ≤ tag q}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]; exact hle_iff ω
  exact (congrArg MeasurableSet heq).mpr ((measurableSet_lt (hmeas_arr p) (hmeas_arr q)).union
    ((measurableSet_eq_fun (hmeas_arr p) (hmeas_arr q)).inter (MeasurableSet.const _)))

private lemma measurableSet_mem_boxSpikeEvents {V : Type*} [DecidableEq V] (W : Finset V)
    (t : ℝ) (i : ↥W) (n : ℕ) :
    MeasurableSet {ω : NeuronClockSample V | (.inl i.1, n) ∈ boxSpikeEvents W ω t} := by
  have heq : {ω : NeuronClockSample V | (.inl i.1, n) ∈ boxSpikeEvents W ω t} =
      {ω | n < renewalCountNat streamCoord t.toNNReal (ω (.inl i.1))} ∩
        {ω | 0 < streamArrival 1 n (ω (.inl i.1))} ∩
        {ω | streamArrival 1 n (ω (.inl i.1)) ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_boxSpikeEvents_iff, Set.mem_inter_iff]
    constructor
    · rintro ⟨j, _, m, hm, hEq, h0, hle⟩
      have h1 : j = i.1 := (Sum.inl.inj (Prod.mk.inj hEq).1).symm
      have h2 : m = n := (Prod.mk.inj hEq).2.symm
      subst h1; subst h2; exact ⟨⟨hm, h0⟩, hle⟩
    · rintro ⟨⟨hm, h0⟩, hle⟩
      exact ⟨i.1, i.2, n, hm, rfl, h0, hle⟩
  rw [heq]
  have hrc : Measurable fun ω : NeuronClockSample V ↦
      renewalCountNat streamCoord t.toNNReal (ω (.inl i.1)) :=
    (measurable_renewalCountNat measurable_streamCoord t.toNNReal).comp
      (measurable_pi_apply (Sum.inl i.1))
  have har : Measurable fun ω : NeuronClockSample V ↦ streamArrival 1 n (ω (.inl i.1)) :=
    (measurable_streamArrival 1 n).comp (measurable_pi_apply (Sum.inl i.1))
  exact ((measurableSet_lt measurable_const hrc).inter
    (measurableSet_lt measurable_const har)).inter (measurableSet_le har measurable_const)

private lemma measurable_card_boxSpikeEvents {V : Type*} [DecidableEq V] (W : Finset V) (t : ℝ) :
    Measurable fun ω : NeuronClockSample V ↦ (boxSpikeEvents W ω t).card := by
  let _ : Countable (↥W × ℕ) := inferInstance
  let _ : Countable (Finset (↥W × ℕ)) := inferInstance
  have hmeas_eq (S : Finset (↥W × ℕ)) :
      MeasurableSet {ω : NeuronClockSample V |
        ∀ p : ↥W × ℕ, p ∈ S ↔ (.inl p.1.1, p.2) ∈ boxSpikeEvents W ω t} := by
    have heq : {ω : NeuronClockSample V |
        ∀ p : ↥W × ℕ, p ∈ S ↔ (.inl p.1.1, p.2) ∈ boxSpikeEvents W ω t} =
        ⋂ p : ↥W × ℕ, if p ∈ S then
          {ω | (.inl p.1.1, p.2) ∈ boxSpikeEvents W ω t}
        else {ω | (.inl p.1.1, p.2) ∈ boxSpikeEvents W ω t}ᶜ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact forall_congr' fun p ↦ by by_cases hp : p ∈ S <;> simp [hp]
    rw [heq]
    exact MeasurableSet.iInter fun p ↦ by
      split_ifs
      · exact measurableSet_mem_boxSpikeEvents W t p.1 p.2
      · exact (measurableSet_mem_boxSpikeEvents W t p.1 p.2).compl
  have hsing (m : ℕ) :
      MeasurableSet ((fun ω : NeuronClockSample V ↦ (boxSpikeEvents W ω t).card) ⁻¹' {m}) := by
    have heq : (fun ω : NeuronClockSample V ↦ (boxSpikeEvents W ω t).card) ⁻¹' {m} =
        ⋃ S : {S : Finset (↥W × ℕ) // S.card = m},
          {ω : NeuronClockSample V |
            ∀ p : ↥W × ℕ, p ∈ S.1 ↔ (.inl p.1.1, p.2) ∈ boxSpikeEvents W ω t} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
        Subtype.exists]
      constructor
      · intro hm
        classical
        let S₀ : Finset (↥W × ℕ) :=
          (boxSpikeEvents W ω t).attach.image fun q ↦
            have hmem := mem_boxSpikeEvents_iff.mp q.2
            (⟨hmem.choose, hmem.choose_spec.1⟩, hmem.choose_spec.2.choose)
        have hS₀_iff (p : ↥W × ℕ) : p ∈ S₀ ↔ (.inl p.1.1, p.2) ∈ boxSpikeEvents W ω t := by
          simp only [S₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
          constructor
          · rintro ⟨q, hq, hEq⟩
            have hmem := mem_boxSpikeEvents_iff.mp hq
            have hq_eq := hmem.choose_spec.2.choose_spec.2.1
            have hp1 : p.1.1 = hmem.choose := congrArg (fun x : ↥W × ℕ ↦ x.1.1) hEq.symm
            have hp2 : p.2 = hmem.choose_spec.2.choose := congrArg Prod.snd hEq.symm
            rw [hp1, hp2, ← hq_eq]; exact hq
          · intro hp
            refine ⟨(.inl p.1.1, p.2), hp, ?_⟩
            have hmem := mem_boxSpikeEvents_iff.mp hp
            have hq_eq := hmem.choose_spec.2.choose_spec.2.1
            have h1 : hmem.choose = p.1.1 := Sum.inl.inj (Prod.mk.inj hq_eq).1.symm
            have h2 : hmem.choose_spec.2.choose = p.2 := (Prod.mk.inj hq_eq).2.symm
            ext <;> [exact h1; exact h2]
        have hS₀_card : S₀.card = (boxSpikeEvents W ω t).card := by
          refine Finset.card_bij (fun p _ ↦ (.inl p.1.1, p.2))
            (fun p hp ↦ (hS₀_iff p).mp hp)
            (fun p₁ _ p₂ _ h ↦ by
              ext
              · exact Sum.inl.inj (Prod.mk.inj h).1
              · exact (Prod.mk.inj h).2)
            (fun q hq ↦ by
              obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hq
              exact ⟨(⟨i, hi⟩, n), (hS₀_iff (⟨i, hi⟩, n)).mpr hq, rfl⟩)
        exact ⟨S₀, hS₀_card.trans hm, hS₀_iff⟩
      · rintro ⟨S, hScard, hiff⟩
        rw [← hScard]
        symm
        refine Finset.card_bij (fun (p : ↥W × ℕ) _ ↦ (Sum.inl p.1.1, p.2))
          (fun p hp ↦ (hiff p).mp hp)
          (fun p₁ _ p₂ _ h ↦ by
            ext
            · exact Sum.inl.inj (Prod.mk.inj h).1
            · exact (Prod.mk.inj h).2)
          (fun q hq ↦ by
            obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hq
            exact ⟨(⟨i, hi⟩, n), (hiff (⟨i, hi⟩, n)).mpr hq, rfl⟩)
    rw [heq]
    exact MeasurableSet.iUnion fun S ↦ hmeas_eq S.1
  intro s _
  have huniv : (fun ω : NeuronClockSample V ↦ (boxSpikeEvents W ω t).card) ⁻¹' s =
      ⋃ m : {m : ℕ // m ∈ s},
        (fun ω : NeuronClockSample V ↦ (boxSpikeEvents W ω t).card) ⁻¹' {m.1} := by
    ext ω; simp
  rw [huniv]
  exact MeasurableSet.iUnion fun m ↦ hsing m.1

private lemma measurableSet_mem_boxLeakEvents {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (t : ℝ) (i : ↥W) (k n : ℕ) :
    MeasurableSet {ω : NeuronClockSample V | (.inr (i.1, k), n) ∈ boxLeakEvents G w γ W η ω t} := by
  have heq : {ω : NeuronClockSample V | (.inr (i.1, k), n) ∈ boxLeakEvents G w γ W η ω t} =
      {ω | k < totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card} ∩
        {ω | n < renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i.1, k)))} ∩
        {ω | 0 < streamArrival γ n (ω (.inr (i.1, k)))} ∩
        {ω | streamArrival γ n (ω (.inr (i.1, k))) ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_boxLeakEvents_iff G w, Set.mem_inter_iff]
    constructor
    · rintro ⟨j, _, k', hk', m, hm, hEq, h0, hle⟩
      have h1 : (j, k') = (i.1, k) := (Sum.inr.inj (Prod.mk.inj hEq).1).symm
      have h2 : m = n := (Prod.mk.inj hEq).2.symm
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      subst h2
      exact ⟨⟨⟨hk', hm⟩, h0⟩, hle⟩
    · rintro ⟨⟨⟨hk', hm⟩, h0⟩, hle⟩
      exact ⟨i.1, i.2, k, hk', n, hm, rfl, h0, hle⟩
  rw [heq]
  have hk_meas : Measurable fun ω : NeuronClockSample V ↦
      totalPotential η + lambdaSup G w * (boxSpikeEvents W ω t).card :=
    measurable_const.add (measurable_const.mul (measurable_card_boxSpikeEvents W t))
  have hrc : Measurable fun ω : NeuronClockSample V ↦
      renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i.1, k))) :=
    (measurable_renewalCountNat measurable_streamCoord (γ * t).toNNReal).comp
      (measurable_pi_apply (Sum.inr (i.1, k)))
  have har : Measurable fun ω : NeuronClockSample V ↦
      streamArrival γ n (ω (.inr (i.1, k))) :=
    (measurable_streamArrival γ n).comp (measurable_pi_apply (Sum.inr (i.1, k)))
  exact (((measurableSet_lt measurable_const hk_meas).inter
    (measurableSet_lt measurable_const hrc)).inter
    (measurableSet_lt measurable_const har)).inter (measurableSet_le har measurable_const)

private lemma exists_list_map_eq {α β : Type*} (f : α → β) :
    ∀ s : List β, (∀ p ∈ s, ∃ c : α, f c = p) → ∃ l : List α, l.map f = s
  | [], _ => ⟨[], rfl⟩
  | p :: ps, h => by
    obtain ⟨c, hc⟩ := h p List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_list_map_eq f ps fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    exact ⟨c :: l', by simp [hc, hl']⟩

private lemma measurableSet_list_biInter {α β : Type*} [MeasurableSpace α]
    (s : List β) (P : β → Set α) (hP : ∀ b ∈ s, MeasurableSet (P b)) :
    MeasurableSet (⋂ b ∈ s, P b) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have heq : (⋂ b ∈ (a :: s), P b) = P a ∩ ⋂ b ∈ s, P b := by
      ext x; simp
    rw [heq]
    exact (hP a List.mem_cons_self).inter (ih fun b hb ↦ hP b (List.mem_cons_of_mem _ hb))

private lemma list_pairwise_map_le {α β : Type*} (lo : LinearOrder β) (f : α → β) (l : List α) :
    (l.map f).Pairwise (· ≤ ·) ↔ l.Pairwise (fun a b ↦ f a ≤ f b) :=
  List.pairwise_map

private lemma sort_eq_map_of_list {α β : Type*} (lo : LinearOrder β)
    (E : Finset β) (f : α → β) (hf : Function.Injective f) (l : List α)
    (hnd : l.Nodup) (hin : ∀ c ∈ l, f c ∈ E) (hout : ∀ p ∈ E, ∃ c ∈ l, f c = p)
    (hpair : l.Pairwise fun c₁ c₂ ↦ f c₁ ≤ f c₂) :
    E.sort (· ≤ ·) = l.map f := by
  classical
  have hnd' : (l.map f).Nodup := hnd.map hf
  have hpair' : (l.map f).Pairwise (· ≤ ·) := (list_pairwise_map_le lo f l).mpr hpair
  have hto : (l.map f).toFinset = E := by
    ext p
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨c, hc, hfc⟩ ↦ hfc ▸ hin c hc, hout p⟩
  rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) hnd').mpr hpair'

/-- For every finite box `W`, initial state `η`, parameters `(γ, t)`, and target configuration `ξ`,
the event `{ω | boxNeuronProcess G w γ W η ω t = ξ}` is measurable. -/
theorem measurableSet_eq_boxNeuronProcess {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V) (η : NeuronConfig V)
    (t : ℝ) (ξ : NeuronConfig V) :
    MeasurableSet {ω : NeuronClockSample V | boxNeuronProcess G w γ W η ω t = ξ} := by
  let C := (↥W × ℕ) ⊕ (↥W × ℕ × ℕ)
  let _ : Countable C := inferInstance
  let _ : Countable (List C) := inferInstance
  let toEv : C → NeuronClockIndex V × ℕ
    | .inl (i, n) => (.inl i.1, n)
    | .inr (i, k, n) => (.inr (i.1, k), n)
  have htoEv_inj : Function.Injective toEv := by
    intro a b h
    rcases a with ⟨i₁, n₁⟩ | ⟨i₁, k₁, n₁⟩ <;> rcases b with ⟨i₂, n₂⟩ | ⟨i₂, k₂, n₂⟩
    · simp only [toEv, Sum.inl.injEq, Prod.mk.injEq, Subtype.coe_inj] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [toEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [toEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [toEv, Sum.inr.injEq, Prod.mk.injEq, Subtype.coe_inj] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  let E (ω : NeuronClockSample V) := boxSpikeEvents W ω t ∪ boxLeakEvents G w γ W η ω t
  let SortMatch (l : List C) : Set (NeuronClockSample V) :=
    {ω | l.Nodup ∧ (∀ c ∈ l, toEv c ∈ E ω) ∧ (∀ c : C, toEv c ∈ E ω → c ∈ l) ∧
      l.Pairwise fun c₁ c₂ ↦
        let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
        toEv c₁ ≤ toEv c₂}
  have hSortMatch_meas (l : List C) : MeasurableSet (SortMatch l) := by
    have hmem_meas (c : C) : MeasurableSet {ω : NeuronClockSample V | toEv c ∈ E ω} := by
      rcases c with ⟨i, n⟩ | ⟨i, k, n⟩
      · have : {ω | toEv (.inl (i, n)) ∈ E ω} = {ω | (.inl i.1, n) ∈ boxSpikeEvents W ω t} := by
          ext ω; simp only [Set.mem_ofPred_eq, E, Finset.mem_union, toEv]
          constructor
          · intro h
            rcases h with hS | hL
            · exact hS
            · obtain ⟨_, _, _, _, _, _, hEq, _⟩ := (mem_boxLeakEvents_iff G w).mp hL
              cases hEq
          · exact Or.inl
        rw [this]; exact measurableSet_mem_boxSpikeEvents W t i n
      · have : {ω | toEv (.inr (i, k, n)) ∈ E ω} =
            {ω | (.inr (i.1, k), n) ∈ boxLeakEvents G w γ W η ω t} := by
          ext ω; simp only [Set.mem_ofPred_eq, E, Finset.mem_union, toEv]
          constructor
          · intro h
            rcases h with hS | hL
            · obtain ⟨_, _, _, _, hEq, _⟩ := mem_boxSpikeEvents_iff.mp hS
              cases hEq
            · exact hL
          · exact Or.inr
        rw [this]; exact measurableSet_mem_boxLeakEvents G w γ W η t i k n
    have hpair_meas : MeasurableSet {ω : NeuronClockSample V |
        l.Pairwise fun c₁ c₂ ↦
          let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
          toEv c₁ ≤ toEv c₂} := by
      induction l with
      | nil => simp
      | cons a l' ih =>
        have : {ω : NeuronClockSample V |
            (a :: l').Pairwise fun c₁ c₂ ↦
              let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
              toEv c₁ ≤ toEv c₂} =
            (⋂ b ∈ l', {ω |
              let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
              toEv a ≤ toEv b}) ∩
            {ω | l'.Pairwise fun c₁ c₂ ↦
              let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
              toEv c₁ ≤ toEv c₂} := by
          ext ω; simp only [Set.mem_ofPred_eq, List.pairwise_cons, Set.mem_inter_iff,
            Set.mem_iInter]
        rw [this]
        exact (measurableSet_list_biInter l' _ fun b _ ↦
          measurableSet_neuronEventKey_le γ (toEv a) (toEv b)).inter ih
    have heq : SortMatch l =
        {ω | l.Nodup} ∩ (⋂ c ∈ l, {ω | toEv c ∈ E ω}) ∩
          (⋂ c : C, {ω | toEv c ∈ E ω → c ∈ l}) ∩
          {ω | l.Pairwise fun c₁ c₂ ↦
            let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
            toEv c₁ ≤ toEv c₂} := by
      ext ω; simp [SortMatch, and_assoc]
    rw [heq]
    refine (((MeasurableSet.const _).inter
      (measurableSet_list_biInter l _ fun c _ ↦ hmem_meas c)).inter
      (MeasurableSet.iInter fun c ↦ ?_)).inter hpair_meas
    by_cases hcl : c ∈ l
    · have : {ω : NeuronClockSample V | toEv c ∈ E ω → c ∈ l} = Set.univ := by
        ext ω; simp [hcl]
      rw [this]; exact MeasurableSet.univ
    · have : {ω : NeuronClockSample V | toEv c ∈ E ω → c ∈ l} =
          {ω : NeuronClockSample V | toEv c ∈ E ω}ᶜ := by
        ext ω; simp [hcl]
      rw [this]; exact (hmem_meas c).compl
  have hbox_eq : {ω : NeuronClockSample V | boxNeuronProcess G w γ W η ω t = ξ} =
      ⋃ l : {l : List C // (l.map toEv).foldl (applyBoxEvent G w W) η = ξ},
        SortMatch l.1 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hξ
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
      have hin_range : ∀ p ∈ (E ω).sort (· ≤ ·), ∃ c : C, toEv c = p := by
        intro p hp
        rcases Finset.mem_union.mp ((Finset.mem_sort _).mp hp) with hpS | hpL
        · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
          exact ⟨.inl (⟨i, hi⟩, n), rfl⟩
        · obtain ⟨i, hi, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
          exact ⟨.inr (⟨i, hi⟩, k, n), rfl⟩
      obtain ⟨l, hl⟩ := exists_list_map_eq toEv ((E ω).sort (· ≤ ·)) hin_range
      refine ⟨l, ?_, ?_⟩
      · rw [boxNeuronProcess_def] at hξ
        rwa [hl]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · exact ((hl ▸ (E ω).sort_nodup (· ≤ ·)) : (l.map toEv).Nodup).of_map _
        · intro c hc
          rw [← Finset.mem_sort (· ≤ ·), ← hl]
          exact List.mem_map_of_mem hc
        · intro c hc
          rw [← Finset.mem_sort (· ≤ ·), ← hl, List.mem_map] at hc
          obtain ⟨c', hc', heq⟩ := hc
          rwa [htoEv_inj heq] at hc'
        · have hp := (E ω).pairwise_sort (· ≤ ·)
          rw [← hl] at hp
          exact (list_pairwise_map_le (neuronEventLinearOrder γ ω) toEv l).mp hp
    · rintro ⟨l, hfold, hnd, hin, hout, hpair⟩
      have hsort := sort_eq_map_of_list (neuronEventLinearOrder γ ω) (E ω) toEv htoEv_inj l hnd hin
        (fun p hp ↦ by
          rcases Finset.mem_union.mp hp with hpS | hpL
          · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
            exact ⟨.inl (⟨i, hi⟩, n), hout _ hp, rfl⟩
          · obtain ⟨i, hi, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL
            exact ⟨.inr (⟨i, hi⟩, k, n), hout _ hp, rfl⟩)
        hpair
      rw [boxNeuronProcess_def]
      dsimp only
      rwa [hsort]
  rw [hbox_eq]
  exact MeasurableSet.iUnion fun l ↦ hSortMatch_meas l.1

/-- For every target configuration `ξ : NeuronConfig V`, `{ω | neuronProcess G w γ η ω t = ξ}`
is measurable. -/
theorem measurableSet_eq_neuronProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ)
    (η : NeuronConfig V) (t : ℝ) (ξ : NeuronConfig V) :
    MeasurableSet {ω : NeuronClockSample V | neuronProcess G w γ η ω t = ξ} := by
  classical
  let B (n : ℕ) (ω : NeuronClockSample V) :=
    boxNeuronProcess G w γ (canonExhaustion V n ∪ η.support) η ω t
  let Stab (ω : NeuronClockSample V) : Prop := ∃ N : ℕ, ∀ n ≥ N, B n ω = B N ω
  have hB_meas (n : ℕ) (ζ : NeuronConfig V) : MeasurableSet {ω | B n ω = ζ} :=
    measurableSet_eq_boxNeuronProcess G w γ _ η t ζ
  have hB_eq_meas (m n : ℕ) : MeasurableSet {ω | B m ω = B n ω} := by
    have : {ω | B m ω = B n ω} = ⋃ ζ : NeuronConfig V, ({ω | B m ω = ζ} ∩ {ω | B n ω = ζ}) := by
      ext ω; simp [eq_comm]
    rw [this]; exact MeasurableSet.iUnion fun ζ ↦ (hB_meas m ζ).inter (hB_meas n ζ)
  have hStab_meas : MeasurableSet {ω | Stab ω} := by
    have : {ω | Stab ω} = ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), {ω | B n ω = B N ω} := by
      ext ω; simp [Stab]
    rw [this]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      hB_eq_meas n N
  have hStab_lim : {ω | Stab ω ∧ neuronProcess G w γ η ω t = ξ} =
      {ω | Stab ω} ∩ ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), {ω | B n ω = ξ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hS, hξ⟩
      refine ⟨hS, hS.choose, fun n hn ↦ ?_⟩
      have hnp : neuronProcess G w γ η ω t = B hS.choose ω := by
        rw [neuronProcess_def]; exact dite_eq_left hS
      rw [← hξ, hnp]
      exact hS.choose_spec n hn
    · rintro ⟨hS, N, hN⟩
      refine ⟨hS, ?_⟩
      have hnp : neuronProcess G w γ η ω t = B hS.choose ω := by
        rw [neuronProcess_def]; exact dite_eq_left hS
      let m := max hS.choose N
      rw [hnp, ← hS.choose_spec m (le_max_left _ _), hN m (le_max_right _ _)]
  have heq : {ω | neuronProcess G w γ η ω t = ξ} =
      ({ω | Stab ω} ∩ ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), {ω | B n ω = ξ}) ∪
        ({ω | Stab ω}ᶜ ∩ {ω | η = ξ}) := by
    ext ω
    by_cases hS : Stab ω
    · have h1 : ω ∈ {ω | Stab ω ∧ neuronProcess G w γ η ω t = ξ} ↔
          neuronProcess G w γ η ω t = ξ := by simp [hS]
      simp only [Set.mem_ofPred_eq]
      rw [← h1, hStab_lim]
      simp [hS]
    · have hnp : neuronProcess G w γ η ω t = η := by
        rw [neuronProcess_def]; exact dite_eq_right hS
      simp [hS, hnp]
  rw [heq]
  exact (hStab_meas.inter (MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ hB_meas n ξ)).union
    (hStab_meas.compl.inter (MeasurableSet.const _))

/-- Any observable evaluated on `boxNeuronProcess` is measurable on countable graphs. -/
theorem measurable_comp_boxNeuronProcess {V β : Type*} [DecidableEq V] [Countable V]
    [MeasurableSpace β] (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ)
    (W : Finset V) (η : NeuronConfig V) (t : ℝ) (f : NeuronConfig V → β) :
    Measurable fun ω : NeuronClockSample V ↦ f (boxNeuronProcess G w γ W η ω t) := by
  intro s _
  have heq : (fun ω ↦ f (boxNeuronProcess G w γ W η ω t)) ⁻¹' s =
      ⋃ ξ : {ξ : NeuronConfig V // f ξ ∈ s},
        {ω : NeuronClockSample V | boxNeuronProcess G w γ W η ω t = ξ.1} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion fun ξ ↦ measurableSet_eq_boxNeuronProcess G w γ W η t ξ.1

/-- Any observable evaluated on `neuronProcess` is measurable on countable graphs. -/
theorem measurable_comp_neuronProcess {V β : Type*} [DecidableEq V] [Countable V]
    [MeasurableSpace β] (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ)
    (η : NeuronConfig V) (t : ℝ) (f : NeuronConfig V → β) :
    Measurable fun ω : NeuronClockSample V ↦ f (neuronProcess G w γ η ω t) := by
  intro s _
  have heq : (fun ω ↦ f (neuronProcess G w γ η ω t)) ⁻¹' s =
      ⋃ ξ : {ξ : NeuronConfig V // f ξ ∈ s},
        {ω : NeuronClockSample V | neuronProcess G w γ η ω t = ξ.1} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion fun ξ ↦ measurableSet_eq_neuronProcess G w γ η t ξ.1

/-- Coordinate potential `ω ↦ neuronProcess G w γ η ω t v` is measurable. -/
theorem measurable_neuronProcess_apply {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ)
    (η : NeuronConfig V) (t : ℝ) (v : V) :
    Measurable fun ω : NeuronClockSample V ↦ neuronProcess G w γ η ω t v :=
  measurable_comp_neuronProcess G w γ η t fun ξ ↦ ξ v

/-- Total potential `ω ↦ totalPotential (neuronProcess G w γ η ω t)` is measurable. -/
theorem measurable_totalPotential_neuronProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ)
    (η : NeuronConfig V) (t : ℝ) :
    Measurable fun ω : NeuronClockSample V ↦ totalPotential (neuronProcess G w γ η ω t) :=
  measurable_comp_neuronProcess G w γ η t totalPotential

end Measurability

end Papers.arxiv_2102_03416
