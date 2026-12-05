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

public import Papers.arxiv_2102_03416.Model

/-!
# Chronological Spike Paths, Loop-Erasure, and Finite-Box Stabilization

This module defines chronological spike-propagation paths `HasSpikePath` and vertex-chain paths
`IsSpikeChain` on the graphical Poisson representation, proves loop-erasure to vertex-simple chains,
and establishes exact stabilization of `boxNeuronProcess` once a box contains all spike-reachable
vertices and their neighbors.

## Main declarations

* `Papers.«arxiv-2102.03416».HasSpikePath`: chronological sequence of positive-time spike arrivals
  along graph edges.
* `Papers.«arxiv-2102.03416».IsSpikeChain`,
  `Papers.«arxiv-2102.03416».exists_nodup_isSpikeChain_of_hasSpikePath`: explicit vertex-list form
  and loop-erasure to vertex-simple chains.
* `Papers.«arxiv-2102.03416».exists_hasSpikePath_of_mem_support_boxNeuronProcess`,
  `Papers.«arxiv-2102.03416».boxNeuronProcess_eq_of_spikeReach`: spike-reachability support bound
  and exact finite-box stabilization.

## Source correspondence

* `main.tex` (`\label{SEC2}`): Harris-style chronological paths
  of influence and finite-box propagation cutoff.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

section SpikePaths

/-- A chronological sequence of positive-time spike clock arrivals `streamArrival 1 n (ω (.inl x))`
in `(0, s₂] ∩ [s₁, s₂]` along edges of `G` from `u` at time `s₁` to `v` at time `s₂`. -/
inductive HasSpikePath {V : Type*} (G : SimpleGraph V) (ω : NeuronClockSample V) :
    ℝ → V → ℝ → V → Prop where
  /-- Zero-step persistence from `s₁` to `s₂` (`s₁ ≤ s₂`) at the same vertex. -/
  | refl {s₁ s₂ : ℝ} (u : V) (h : s₁ ≤ s₂) : HasSpikePath G ω s₁ u s₂ u
  /-- Single spike transmission along `G.Adj u w` at positive arrival time `τ ∈ [s₁, s₂]`. -/
  | step {s₁ τ s₂ : ℝ} {u w v : V} (n : ℕ) (hτ0 : 0 < τ) (hsτ : s₁ ≤ τ) (hτs : τ ≤ s₂)
      (hadj : G.Adj u w) (harr : streamArrival 1 n (ω (.inl u)) = τ)
      (hrest : HasSpikePath G ω τ w s₂ v) : HasSpikePath G ω s₁ u s₂ v

/-- Every spike path from `(s₁, u)` to `(s₂, v)` satisfies `s₁ ≤ s₂`. -/
theorem HasSpikePath.le {V : Type*} {G : SimpleGraph V} {ω : NeuronClockSample V}
    {s₁ s₂ : ℝ} {u v : V} (hp : HasSpikePath G ω s₁ u s₂ v) : s₁ ≤ s₂ := by
  induction hp with
  | refl _ h => exact h
  | step _ _ hsτ _ _ _ _ ih => exact hsτ.trans ih

/-- Lower-time antitonicity of `HasSpikePath`. -/
theorem HasSpikePath.mono_left {V : Type*} {G : SimpleGraph V} {ω : NeuronClockSample V}
    {s₁' s₁ s₂ : ℝ} {u v : V} (hs : s₁' ≤ s₁) (hp : HasSpikePath G ω s₁ u s₂ v) :
    HasSpikePath G ω s₁' u s₂ v := by
  cases hp with
  | refl _ h => exact .refl u (hs.trans h)
  | step n hτ0 hsτ hτs hadj harr hrest =>
    exact .step n hτ0 (hs.trans hsτ) hτs hadj harr hrest

/-- Transitivity of `HasSpikePath`. -/
theorem HasSpikePath.trans {V : Type*} {G : SimpleGraph V} {ω : NeuronClockSample V}
    {s₁ s₂ s₃ : ℝ} {u w v : V}
    (hp₁ : HasSpikePath G ω s₁ u s₂ w) (hp₂ : HasSpikePath G ω s₂ w s₃ v) :
    HasSpikePath G ω s₁ u s₃ v := by
  induction hp₁ with
  | refl _ _ => exact hp₂.mono_left (by assumption)
  | step n hτ0 hsτ hτs hadj harr _ ih =>
    exact .step n hτ0 hsτ (hτs.trans hp₂.le) hadj harr (ih hp₂)

/-- Upper-time monotonicity of `HasSpikePath`. -/
theorem HasSpikePath.mono_right {V : Type*} {G : SimpleGraph V} {ω : NeuronClockSample V}
    {s₁ s₂ s₂' : ℝ} {u v : V} (hs : s₂ ≤ s₂') (hp : HasSpikePath G ω s₁ u s₂ v) :
    HasSpikePath G ω s₁ u s₂' v :=
  hp.trans (.refl v hs)

/-- Explicit vertex-list form of a chronological spike path on `[s₁, s₂]`. -/
def IsSpikeChain {V : Type*} (G : SimpleGraph V) (ω : NeuronClockSample V) :
    ℝ → ℝ → List V → Prop
  | _, _, [] => False
  | s₁, s₂, [_] => s₁ ≤ s₂
  | s₁, s₂, u :: w :: vs =>
    ∃ (n : ℕ) (τ : ℝ), 0 < τ ∧ s₁ ≤ τ ∧ τ ≤ s₂ ∧ G.Adj u w ∧
      streamArrival 1 n (ω (.inl u)) = τ ∧ IsSpikeChain G ω τ s₂ (w :: vs)

/-- Characterization of `IsSpikeChain` on the empty list. -/
@[simp]
theorem isSpikeChain_nil {V : Type*} (G : SimpleGraph V) (ω : NeuronClockSample V)
    (s₁ s₂ : ℝ) : IsSpikeChain G ω s₁ s₂ [] ↔ False := Iff.rfl

/-- Characterization of `IsSpikeChain` on a singleton list. -/
@[simp]
theorem isSpikeChain_singleton {V : Type*} (G : SimpleGraph V) (ω : NeuronClockSample V)
    (s₁ s₂ : ℝ) (u : V) : IsSpikeChain G ω s₁ s₂ [u] ↔ s₁ ≤ s₂ := Iff.rfl

/-- Characterization of `IsSpikeChain` on a list of length at least two. -/
theorem isSpikeChain_cons_cons {V : Type*} (G : SimpleGraph V) (ω : NeuronClockSample V)
    (s₁ s₂ : ℝ) (u w : V) (vs : List V) :
    IsSpikeChain G ω s₁ s₂ (u :: w :: vs) ↔
      ∃ (n : ℕ) (τ : ℝ), 0 < τ ∧ s₁ ≤ τ ∧ τ ≤ s₂ ∧ G.Adj u w ∧
        streamArrival 1 n (ω (.inl u)) = τ ∧ IsSpikeChain G ω τ s₂ (w :: vs) :=
  Iff.rfl

/-- Every `IsSpikeChain` from `s₁` to `s₂` satisfies `s₁ ≤ s₂`. -/
theorem isSpikeChain_le {V : Type*} {G : SimpleGraph V} {ω : NeuronClockSample V}
    {s₁ s₂ : ℝ} {L : List V} (h : IsSpikeChain G ω s₁ s₂ L) : s₁ ≤ s₂ := by
  induction L generalizing s₁ with
  | nil => exact False.elim h
  | cons a L ih =>
    cases L with
    | nil => exact h
    | cons b vs =>
      rcases h with ⟨_, _, _, hsτ, _, _, _, hr⟩
      exact hsτ.trans (ih hr)

private lemma isSpikeChain_mono_left {V : Type*} {G : SimpleGraph V} {ω : NeuronClockSample V}
    {s₁' s₁ s₂ : ℝ} {L : List V} (hs : s₁' ≤ s₁) (h : IsSpikeChain G ω s₁ s₂ L) :
    IsSpikeChain G ω s₁' s₂ L := by
  cases L with
  | nil => exact False.elim h
  | cons a L =>
    cases L with
    | nil => exact hs.trans h
    | cons b vs =>
      rcases h with ⟨n, τ, hτ0, hsτ, hτs, hadj, harr, hr⟩
      exact ⟨n, τ, hτ0, hs.trans hsτ, hτs, hadj, harr, hr⟩

/-- Taking a non-empty prefix of an `IsSpikeChain` preserves `IsSpikeChain`. -/
theorem isSpikeChain_take {V : Type*} {G : SimpleGraph V} {ω : NeuronClockSample V}
    {s₁ s₂ : ℝ} {L : List V} (h : IsSpikeChain G ω s₁ s₂ L) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ L.length) :
    IsSpikeChain G ω s₁ s₂ (L.take k) := by
  induction L generalizing s₁ k with
  | nil => exact False.elim h
  | cons a L ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        simp only [List.take_succ_cons, List.take_zero]
        exact isSpikeChain_le h
      | succ m' =>
        cases L with
        | nil =>
          simp only [List.length_cons, List.length_nil] at hk2
          omega
        | cons b vs =>
          rcases h with ⟨n, τ, hτ0, hsτ, hτs, hadj, harr, hr⟩
          simp only [List.take_succ_cons]
          refine ⟨n, τ, hτ0, hsτ, hτs, hadj, harr, ?_⟩
          exact ih hr (by omega) (Nat.le_of_succ_le_succ hk2)

private lemma isSpikeChain_append_drop {V : Type*} {G : SimpleGraph V} {ω : NeuronClockSample V}
    {s₁ s₂ : ℝ} {p q : List V} {x : V}
    (h : IsSpikeChain G ω s₁ s₂ (p ++ x :: q)) :
    ∃ τ : ℝ, s₁ ≤ τ ∧ IsSpikeChain G ω τ s₂ (x :: q) ∧
      (∀ (r : List V), IsSpikeChain G ω τ s₂ (x :: r) → IsSpikeChain G ω s₁ s₂ (p ++ x :: r)) := by
  induction p generalizing s₁ with
  | nil =>
    exact ⟨s₁, le_rfl, h, fun _ hr ↦ hr⟩
  | cons a p ih =>
    cases p with
    | nil =>
      rcases h with ⟨n, τ, hτ0, hsτ, hτs, hadj, harr, hr⟩
      refine ⟨τ, hsτ, hr, fun r hxr ↦ ?_⟩
      exact ⟨n, τ, hτ0, hsτ, hτs, hadj, harr, hxr⟩
    | cons b p' =>
      rcases h with ⟨n, τ, hτ0, hsτ, hτs, hadj, harr, hr⟩
      obtain ⟨τ', hτ', hq, hrec⟩ := ih hr
      refine ⟨τ', hsτ.trans hτ', hq, fun r hxr ↦ ?_⟩
      exact ⟨n, τ, hτ0, hsτ, hτs, hadj, harr, hrec r hxr⟩

private lemma exists_isSpikeChain_of_hasSpikePath {V : Type*} {G : SimpleGraph V}
    {ω : NeuronClockSample V} {s₁ s₂ : ℝ} {u v : V} (hp : HasSpikePath G ω s₁ u s₂ v) :
    ∃ L : List V, L.head? = some u ∧ L.getLast? = some v ∧ IsSpikeChain G ω s₁ s₂ L := by
  induction hp with
  | refl u h => exact ⟨[u], rfl, rfl, h⟩
  | @step s₁ τ s₂ u w v n hτ0 hsτ hτs hadj harr hrest ih =>
    obtain ⟨L, hhead, hlast, hchain⟩ := ih
    cases L with
    | nil => simp at hhead
    | cons a L' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨u :: a :: L', rfl, ?_, ⟨n, τ, hτ0, hsτ, hτs, hadj, harr, hchain⟩⟩
      simpa using hlast

private lemma exists_nodup_isSpikeChain_of_isSpikeChain {V : Type*} {G : SimpleGraph V}
    {ω : NeuronClockSample V} {s₁ s₂ : ℝ} :
    ∀ (N : ℕ) (L : List V), L.length ≤ N → IsSpikeChain G ω s₁ s₂ L →
      ∃ L' : List V, L'.Nodup ∧ L'.head? = L.head? ∧ L'.getLast? = L.getLast? ∧
        IsSpikeChain G ω s₁ s₂ L' := by
  intro N
  induction N with
  | zero =>
    intro L hlen hchain
    cases L with
    | nil => exact False.elim hchain
    | cons _ _ => simp at hlen
  | succ N ih =>
    intro L hlen hchain
    by_cases hnd : L.Nodup
    · exact ⟨L, hnd, rfl, rfl, hchain⟩
    · classical
      have hrep : ∃ p m q : List V, ∃ x : V, L = p ++ x :: m ++ x :: q := by
        clear ih hlen hchain
        induction L with
        | nil => exact absurd List.nodup_nil hnd
        | cons a L ihL =>
          rw [List.nodup_cons] at hnd
          by_cases ha : a ∈ L
          · obtain ⟨m, q, rfl⟩ := List.mem_iff_append.mp ha
            exact ⟨[], m, q, a, rfl⟩
          · obtain ⟨p, m, q, x, rfl⟩ := ihL (fun h ↦ hnd ⟨ha, h⟩)
            exact ⟨a :: p, m, q, x, by simp⟩
      obtain ⟨p, m, q, x, rfl⟩ := hrep
      have hch1 : IsSpikeChain G ω s₁ s₂ (p ++ x :: (m ++ x :: q)) := by
        simpa [List.append_assoc] using hchain
      obtain ⟨τ₁, hτ₁, hmid, hrec⟩ := isSpikeChain_append_drop hch1
      have hmid' : IsSpikeChain G ω τ₁ s₂ ((x :: m) ++ x :: q) := by
        simpa [List.append_assoc] using hmid
      obtain ⟨τ₂, hτ₂, htail, _⟩ := isSpikeChain_append_drop hmid'
      have hshort : IsSpikeChain G ω s₁ s₂ (p ++ x :: q) :=
        hrec q (isSpikeChain_mono_left hτ₂ htail)
      have hlen' : (p ++ x :: q).length ≤ N := by
        simp only [List.length_append, List.length_cons] at hlen ⊢
        omega
      obtain ⟨L', hnd', hhead', hlast', hchain'⟩ := ih (p ++ x :: q) hlen' hshort
      refine ⟨L', hnd', ?_, ?_, hchain'⟩
      · rw [hhead']
        cases p with
        | nil => rfl
        | cons _ _ => rfl
      · rw [hlast']
        have hnn1 : x :: q ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_append_of_ne_nil _ hnn1,
          List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]

/-- Every `HasSpikePath` admits a vertex-simple (`Nodup`) `IsSpikeChain` witness. -/
theorem exists_nodup_isSpikeChain_of_hasSpikePath {V : Type*} {G : SimpleGraph V}
    {ω : NeuronClockSample V} {s₁ s₂ : ℝ} {u v : V} (hp : HasSpikePath G ω s₁ u s₂ v) :
    ∃ L : List V, L.Nodup ∧ L.head? = some u ∧ L.getLast? = some v ∧
      IsSpikeChain G ω s₁ s₂ L := by
  obtain ⟨L, hhead, hlast, hchain⟩ := exists_isSpikeChain_of_hasSpikePath hp
  obtain ⟨L', hnd', hhead', hlast', hchain'⟩ :=
    exists_nodup_isSpikeChain_of_isSpikeChain L.length L le_rfl hchain
  exact ⟨L', hnd', hhead'.trans hhead, hlast'.trans hlast, hchain'⟩

private lemma foldl_applyBoxEvent_spikeReach {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V) (η : NeuronConfig V)
    (ω : NeuronClockSample V) (γ t : ℝ) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V) (s : ℝ),
      0 ≤ s → s ≤ t →
      l.Pairwise (fun p q ↦ clockArrivalTime γ ω p ≤ clockArrivalTime γ ω q) →
      (∀ p ∈ l, s ≤ clockArrivalTime γ ω p ∧ 0 < clockArrivalTime γ ω p ∧
        clockArrivalTime γ ω p ≤ t) →
      (∀ x ∈ ξ.support, ∃ u ∈ η.support, HasSpikePath G ω 0 u s x) →
      ∀ x ∈ (l.foldl (applyBoxEvent G w W) ξ).support,
        ∃ u ∈ η.support, HasSpikePath G ω 0 u t x := by
  intro l
  induction l with
  | nil =>
    intro ξ s _ hst _ _ hξ x hx
    obtain ⟨u, hu, hp⟩ := hξ x hx
    exact ⟨u, hu, hp.mono_right hst⟩
  | cons p l ih =>
    intro ξ s hs hst hpair hbounds hξ x hx
    have hp_b := hbounds p List.mem_cons_self
    have hp_pair := (List.pairwise_cons.mp hpair).1
    have hξ' : ∀ y ∈ (applyBoxEvent G w W ξ p).support,
        ∃ u ∈ η.support, HasSpikePath G ω 0 u (clockArrivalTime γ ω p) y := by
      intro y hy
      rcases p with ⟨c, n⟩
      rcases c with i | ⟨i, k⟩
      · simp only [applyBoxEvent_inl] at hy
        rw [Finsupp.mem_support_iff, spikeJumpOn_apply] at hy
        by_cases hi : i ∈ W ∧ 1 ≤ ξ i
        · simp only [hi, and_self, ↓reduceIte] at hy
          by_cases hyi : y = i
          · subst hyi; simp at hy
          · simp only [hyi, ↓reduceIte] at hy
            by_cases hym : y ∈ W ∩ G.neighborFinset i
            · obtain ⟨u, hu, hpi⟩ := hξ i (Finsupp.mem_support_iff.mpr (by omega))
              have hadj : G.Adj i y := (G.mem_neighborFinset i y).mp (Finset.mem_inter.mp hym).2
              exact ⟨u, hu, hpi.trans (.step n hp_b.2.1 hp_b.1 le_rfl hadj rfl
                (.refl y le_rfl))⟩
            · simp only [hym, ↓reduceIte] at hy
              obtain ⟨u, hu, hpy⟩ := hξ y (Finsupp.mem_support_iff.mpr hy)
              exact ⟨u, hu, hpy.mono_right hp_b.1⟩
        · simp only [hi, ↓reduceIte] at hy
          obtain ⟨u, hu, hpy⟩ := hξ y (Finsupp.mem_support_iff.mpr hy)
          exact ⟨u, hu, hpy.mono_right hp_b.1⟩
      · simp only [applyBoxEvent_inr] at hy
        obtain ⟨u, hu, hpy⟩ := hξ y (support_leakJump_subset i k ξ hy)
        exact ⟨u, hu, hpy.mono_right hp_b.1⟩
    exact ih (applyBoxEvent G w W ξ p) (clockArrivalTime γ ω p) hp_b.2.1.le hp_b.2.2
      (List.pairwise_cons.mp hpair).2
      (fun q hq ↦ ⟨hp_pair q hq, (hbounds q (List.mem_cons_of_mem _ hq)).2⟩)
      hξ' x hx

private lemma pairwise_clockArrivalTime_sort {V : Type*} (γ : ℝ) (ω : NeuronClockSample V)
    (E : Finset (NeuronClockIndex V × ℕ)) :
    let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
    (E.sort (· ≤ ·)).Pairwise (fun p q ↦ clockArrivalTime γ ω p ≤ clockArrivalTime γ ω q) := by
  intro _
  classical
  refine (E.pairwise_sort (· ≤ ·)).imp ?_
  intro p q hpq
  let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  change neuronEventKey γ ω p ≤ neuronEventKey γ ω q at hpq
  rcases p with ⟨c₁, n₁⟩; rcases q with ⟨c₂, n₂⟩
  rcases c₁ with i₁ | ⟨i₁, k₁⟩ <;> rcases c₂ with i₂ | ⟨i₂, k₂⟩ <;>
    exact (Prod.Lex.toLex_le_toLex.mp hpq).elim le_of_lt (fun h ↦ le_of_eq h.1)

/-- Every vertex in `(boxNeuronProcess G w γ W η ω t).support` (`0 ≤ t`) is reachable by a
`HasSpikePath` in `(0, t]` from some vertex in `η.support`. -/
theorem exists_hasSpikePath_of_mem_support_boxNeuronProcess {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) (γ : ℝ) (W : Finset V)
    (η : NeuronConfig V) (ω : NeuronClockSample V) {t : ℝ} (ht : 0 ≤ t) {v : V}
    (hv : v ∈ (boxNeuronProcess G w γ W η ω t).support) :
    ∃ u ∈ η.support, HasSpikePath G ω 0 u t v := by
  rw [boxNeuronProcess_def] at hv
  refine foldl_applyBoxEvent_spikeReach G w W η ω γ t _ η 0 le_rfl ht
    (pairwise_clockArrivalTime_sort γ ω _) ?_ (fun x hx ↦ ⟨x, hx, .refl x le_rfl⟩) v hv
  intro p hp
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  have hpE := (Finset.mem_sort _).mp hp
  rcases Finset.mem_union.mp hpE with hpS | hpL
  · obtain ⟨i, _, n, _, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
    exact ⟨h0.le, h0, hle⟩
  · obtain ⟨i, _, k, _, n, _, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
    exact ⟨h0.le, h0, hle⟩

private lemma finset_sort_eq_filter_of_subset {α : Type*} [DecidableEq α] (lo : LinearOrder α)
    {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) :
    E₁.sort (· ≤ ·) = (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁)) := by
  let l := (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁))
  have hnodup : l.Nodup := (E₂.sort_nodup (· ≤ ·)).filter _
  have hpair : l.Pairwise (· ≤ ·) := (E₂.pairwise_sort (· ≤ ·)).filter _
  have htoFin : l.toFinset = E₁ := by
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  have hsort : l.toFinset.sort (· ≤ ·) = l := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rwa [htoFin] at hsort

private def spikeCountList {V : Type*} (l : List (NeuronClockIndex V × ℕ)) : ℕ :=
  (l.filter fun p ↦ p.1.isLeft).length

private lemma spikeCountList_sort_union {V : Type*} [DecidableEq V]
    (lo : LinearOrder (NeuronClockIndex V × ℕ)) (S L : Finset (NeuronClockIndex V × ℕ))
    (hS : ∀ p ∈ S, p.1.isLeft = true) (hL : ∀ p ∈ L, p.1.isLeft = false) :
    spikeCountList ((S ∪ L).sort (· ≤ ·)) = S.card := by
  have hfilter : (((S ∪ L).sort (· ≤ ·)).filter fun p ↦ p.1.isLeft).Perm
      ((S ∪ L).toList.filter fun p ↦ p.1.isLeft) := (Finset.sort_perm_toList _ _).filter _
  rw [spikeCountList, hfilter.length_eq]
  have hfnodup := (Finset.nodup_toList (S ∪ L)).filter fun p ↦ p.1.isLeft
  have heq : ((S ∪ L).toList.filter fun p ↦ p.1.isLeft).toFinset = S := by
    ext p; simp only [List.mem_toFinset, List.mem_filter, Finset.mem_toList, Finset.mem_union]
    exact ⟨fun ⟨hp, _⟩ ↦ hp.elim id fun h ↦ by have := hL p h; simp_all,
      fun hpS ↦ ⟨Or.inl hpS, hS p hpS⟩⟩
  rw [← List.toFinset_card_of_nodup hfnodup, heq]

/-- Whenever a finite vertex set `F` contains `η.support` and all vertices reachable from
`η.support` by a `HasSpikePath` in `(0, t]`, `boxNeuronProcess` stabilizes on every box `W`
containing `F ∪ F.biUnion fun v ↦ G.neighborFinset v`. -/
theorem boxNeuronProcess_eq_of_spikeReach {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ)
    {F W : Finset V} {η : NeuronConfig V} {ω : NeuronClockSample V} {t : ℝ}
    (hreach : ∀ v, (∃ u ∈ η.support, HasSpikePath G ω 0 u t v) → v ∈ F)
    (hKW : F ∪ F.biUnion (fun v ↦ G.neighborFinset v) ⊆ W) :
    boxNeuronProcess G w γ W η ω t =
      boxNeuronProcess G w γ (F ∪ F.biUnion fun v ↦ G.neighborFinset v) η ω t := by
  by_cases ht : t ≤ 0
  · rw [boxNeuronProcess_of_nonpos G w γ W η ω ht,
      boxNeuronProcess_of_nonpos G w γ _ η ω ht]
  have htpos : 0 ≤ t := (not_le.mp ht).le
  let K₁ := F ∪ F.biUnion fun v ↦ G.neighborFinset v
  change boxNeuronProcess G w γ W η ω t = boxNeuronProcess G w γ K₁ η ω t
  symm
  rw [boxNeuronProcess_def, boxNeuronProcess_def]
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  let S₁ := boxSpikeEvents K₁ ω t
  let S₂ := boxSpikeEvents W ω t
  let E₁ := S₁ ∪ boxLeakEvents G w γ K₁ η ω t
  let E₂ := S₂ ∪ boxLeakEvents G w γ W η ω t
  let B₁ := totalPotential η + lambdaSup G w * S₁.card
  have hSsub : S₁ ⊆ S₂ := boxSpikeEvents_subset_of_subset hKW ω t
  have hB_le : B₁ ≤ totalPotential η + lambdaSup G w * S₂.card :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.card_le_card hSsub)) _
  have hEsub : E₁ ⊆ E₂ := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpS | hpL
    · exact Finset.mem_union_left _ (hSsub hpS)
    · obtain ⟨i, hi, k, hk, n, hn, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      exact Finset.mem_union_right _ ((mem_boxLeakEvents_iff G w).mpr
        ⟨i, hKW hi, k, hk.trans_le hB_le, n, hn, rfl, h0, hle⟩)
  let q : NeuronClockIndex V × ℕ → Bool := fun p ↦ decide (p ∈ E₁)
  change (E₁.sort (· ≤ ·)).foldl (applyBoxEvent G w K₁) η =
    (E₂.sort (· ≤ ·)).foldl (applyBoxEvent G w W) η
  rw [finset_sort_eq_filter_of_subset (neuronEventLinearOrder γ ω) hEsub]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V) (s : ℝ),
      0 ≤ s → s ≤ t →
      l.Pairwise (fun p q ↦ clockArrivalTime γ ω p ≤ clockArrivalTime γ ω q) →
      (∀ p ∈ l, s ≤ clockArrivalTime γ ω p ∧ 0 < clockArrivalTime γ ω p ∧
        clockArrivalTime γ ω p ≤ t) →
      (∀ x ∈ ξ.support, ∃ u ∈ η.support, HasSpikePath G ω 0 u s x) →
      totalPotential ξ + lambdaSup G w * spikeCountList (l.filter q) ≤ B₁ →
      (∀ p ∈ l, q p = true → match p.1 with
        | .inl i => i ∈ K₁
        | .inr (i, k) => i ∈ K₁ ∧ k < B₁) →
      (∀ p ∈ l, q p = false → match p.1 with
        | .inl i => i ∈ W ∧ i ∉ K₁
        | .inr (i, k) => i ∈ W ∧ (i ∉ K₁ ∨ B₁ ≤ k)) →
      (l.filter q).foldl (applyBoxEvent G w K₁) ξ = l.foldl (applyBoxEvent G w W) ξ := by
    intro l
    induction l with
    | nil => exact fun _ _ _ _ _ _ _ _ _ _ ↦ rfl
    | cons p l ih =>
      intro ξ s hs hst hpair hbounds hξ hpot hin hout
      have hp_b := hbounds p List.mem_cons_self
      have hp_pair := (List.pairwise_cons.mp hpair).1
      have hξ_sub : ξ.support ⊆ F := fun x hx ↦ by
        obtain ⟨u, hu, hp⟩ := hξ x hx
        exact hreach x ⟨u, hu, hp.mono_right hst⟩
      by_cases hqp : q p = true
      · simp only [List.filter_cons, hqp, ↓reduceIte, List.foldl_cons] at hpot ⊢
        have hp_in := hin p List.mem_cons_self hqp
        rcases p with ⟨c, n⟩
        rcases c with i | ⟨i, k⟩
        · dsimp only at hp_in
          have hjump : spikeJumpOn G w K₁ i ξ = spikeJumpOn G w W i ξ := by
            by_cases h1 : 1 ≤ ξ i
            · have hiF : i ∈ F := hξ_sub (Finsupp.mem_support_iff.mpr (by omega))
              have hNK : G.neighborFinset i ⊆ K₁ := fun j hj ↦
                Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiF, hj⟩)
              have hNW : G.neighborFinset i ⊆ W := hNK.trans hKW
              rw [spikeJumpOn_eq_spikeJump G w (Finset.mem_union_left _ hiF) hNK ξ,
                spikeJumpOn_eq_spikeJump G w (hKW (Finset.mem_union_left _ hiF)) hNW ξ]
            · have h0 : ξ i = 0 := by omega
              rw [spikeJumpOn_of_eq_zero G w K₁ h0, spikeJumpOn_of_eq_zero G w W h0]
          rw [applyBoxEvent_inl, applyBoxEvent_inl, hjump]
          have hξ' : ∀ y ∈ (spikeJumpOn G w W i ξ).support,
              ∃ u ∈ η.support, HasSpikePath G ω 0 u (clockArrivalTime γ ω (.inl i, n)) y := by
            intro y hy
            rw [Finsupp.mem_support_iff, spikeJumpOn_apply] at hy
            by_cases hi : i ∈ W ∧ 1 ≤ ξ i
            · simp only [hi, and_self, ↓reduceIte] at hy
              by_cases hyi : y = i
              · subst hyi; simp at hy
              · simp only [hyi, ↓reduceIte] at hy
                by_cases hym : y ∈ W ∩ G.neighborFinset i
                · obtain ⟨u, hu, hpi⟩ := hξ i (Finsupp.mem_support_iff.mpr (by omega))
                  have hadj : G.Adj i y := (G.mem_neighborFinset i y).mp (Finset.mem_inter.mp hym).2
                  exact ⟨u, hu, hpi.trans (.step n hp_b.2.1 hp_b.1 le_rfl hadj rfl
                    (.refl y le_rfl))⟩
                · simp only [hym, ↓reduceIte] at hy
                  obtain ⟨u, hu, hpy⟩ := hξ y (Finsupp.mem_support_iff.mpr hy)
                  exact ⟨u, hu, hpy.mono_right hp_b.1⟩
            · simp only [hi, ↓reduceIte] at hy
              obtain ⟨u, hu, hpy⟩ := hξ y (Finsupp.mem_support_iff.mpr hy)
              exact ⟨u, hu, hpy.mono_right hp_b.1⟩
          have hsc : spikeCountList ((.inl i, n) :: l.filter q) =
              spikeCountList (l.filter q) + 1 := by
            simp [spikeCountList, show (Sum.inl i : NeuronClockIndex V).isLeft = true from rfl]
          rw [hsc] at hpot
          have hpot' : totalPotential (spikeJumpOn G w W i ξ) +
              lambdaSup G w * spikeCountList (l.filter q) ≤ B₁ := by
            have hup := totalPotential_spikeJumpOn_le G w W i ξ
            nlinarith
          exact ih (spikeJumpOn G w W i ξ) (clockArrivalTime γ ω (.inl i, n))
            hp_b.2.1.le hp_b.2.2 (List.pairwise_cons.mp hpair).2
            (fun r hr ↦ ⟨hp_pair r hr, (hbounds r (List.mem_cons_of_mem _ hr)).2⟩)
            hξ' hpot' (fun r hr ↦ hin r (List.mem_cons_of_mem _ hr))
            (fun r hr ↦ hout r (List.mem_cons_of_mem _ hr))
        · have hsc : spikeCountList ((.inr (i, k), n) :: l.filter q) =
              spikeCountList (l.filter q) := by
            simp [spikeCountList,
              show (Sum.inr (i, k) : NeuronClockIndex V).isLeft = false from rfl]
          rw [hsc] at hpot
          have hξ' : ∀ y ∈ (leakJump i k ξ).support,
              ∃ u ∈ η.support,
                HasSpikePath G ω 0 u (clockArrivalTime γ ω (.inr (i, k), n)) y := by
            intro y hy
            obtain ⟨u, hu, hpy⟩ := hξ y (support_leakJump_subset i k ξ hy)
            exact ⟨u, hu, hpy.mono_right hp_b.1⟩
          exact ih (leakJump i k ξ) (clockArrivalTime γ ω (.inr (i, k), n))
            hp_b.2.1.le hp_b.2.2 (List.pairwise_cons.mp hpair).2
            (fun r hr ↦ ⟨hp_pair r hr, (hbounds r (List.mem_cons_of_mem _ hr)).2⟩)
            hξ' ((Nat.add_le_add_right (totalPotential_leakJump_le i k ξ) _).trans hpot)
            (fun r hr ↦ hin r (List.mem_cons_of_mem _ hr))
            (fun r hr ↦ hout r (List.mem_cons_of_mem _ hr))
      · have hqfalse : q p = false := Bool.eq_false_iff.mpr hqp
        simp only [List.filter_cons, hqp, Bool.false_eq_true, ↓reduceIte, List.foldl_cons] at hpot ⊢
        have hp_out := hout p List.mem_cons_self hqfalse
        have hnoop : applyBoxEvent G w W ξ p = ξ := by
          rcases p with ⟨c, n⟩
          rcases c with i | ⟨i, k⟩
          · obtain ⟨_, hiK⟩ := hp_out
            have hi0 : ξ i = 0 := Finsupp.notMem_support_iff.mp fun h ↦
              hiK (Finset.mem_union_left _ (hξ_sub h))
            rw [applyBoxEvent_inl, spikeJumpOn_of_eq_zero G w W hi0]
          · obtain ⟨_, hcase⟩ := hp_out
            have hik : ξ i ≤ k := hcase.elim
              (fun hiK ↦ by
                have hi0 : ξ i = 0 := Finsupp.notMem_support_iff.mp fun h ↦
                  hiK (Finset.mem_union_left _ (hξ_sub h))
                omega)
              (fun hk ↦ (apply_le_totalPotential ξ i).trans
                (le_trans (Nat.le_add_right _ _) (hpot.trans hk)))
            rw [applyBoxEvent_inr, leakJump_of_le i hik]
        rw [hnoop]
        have hξ' : ∀ y ∈ ξ.support,
            ∃ u ∈ η.support, HasSpikePath G ω 0 u (clockArrivalTime γ ω p) y := fun y hy ↦ by
          obtain ⟨u, hu, hpy⟩ := hξ y hy
          exact ⟨u, hu, hpy.mono_right hp_b.1⟩
        exact ih ξ (clockArrivalTime γ ω p) hp_b.2.1.le hp_b.2.2
          (List.pairwise_cons.mp hpair).2
          (fun r hr ↦ ⟨hp_pair r hr, (hbounds r (List.mem_cons_of_mem _ hr)).2⟩)
          hξ' hpot (fun r hr ↦ hin r (List.mem_cons_of_mem _ hr))
          (fun r hr ↦ hout r (List.mem_cons_of_mem _ hr))
  refine hfold (E₂.sort (· ≤ ·)) η 0 le_rfl htpos (pairwise_clockArrivalTime_sort γ ω E₂) ?_
    (fun x hx ↦ ⟨x, hx, .refl x le_rfl⟩) ?_ ?_ ?_
  · intro p hp
    have hpE := (E₂.mem_sort (· ≤ ·)).mp hp
    rcases Finset.mem_union.mp hpE with hpS | hpL
    · obtain ⟨i, _, n, _, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
      exact ⟨h0.le, h0, hle⟩
    · obtain ⟨i, _, k, _, n, _, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      exact ⟨h0.le, h0, hle⟩
  · rw [← finset_sort_eq_filter_of_subset (neuronEventLinearOrder γ ω) hEsub]
    rw [spikeCountList_sort_union (neuronEventLinearOrder γ ω) S₁ _
      (fun p hp ↦ by obtain ⟨i, _, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hp; rfl)
      (fun p hp ↦ by obtain ⟨i, _, k, _, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hp; rfl)]
  · intro p _ hqp
    rcases Finset.mem_union.mp (of_decide_eq_true hqp) with hpS | hpL
    · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS; exact hi
    · obtain ⟨i, hi, k, hk, n, _, rfl, _⟩ := (mem_boxLeakEvents_iff G w).mp hpL; exact ⟨hi, hk⟩
  · intro p hp hpq
    have hpE₂ : p ∈ E₂ := (E₂.mem_sort (· ≤ ·)).mp hp
    have hpnot : p ∉ E₁ := fun hmem ↦ by simp [q, hmem] at hpq
    rcases Finset.mem_union.mp hpE₂ with hpS | hpL
    · obtain ⟨i, hi2, n, hn, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
      exact ⟨hi2, fun hi1 ↦ hpnot (Finset.mem_union_left _
        (mem_boxSpikeEvents_iff.mpr ⟨i, hi1, n, hn, rfl, h0, hle⟩))⟩
    · obtain ⟨i, hi2, k, _, n, hn, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
      refine ⟨hi2, ?_⟩
      by_cases hi1 : i ∈ K₁
      · right; by_contra hlt
        exact hpnot (Finset.mem_union_right _
          ((mem_boxLeakEvents_iff G w).mpr
            ⟨i, hi1, k, Nat.lt_of_not_le hlt, n, hn, rfl, h0, hle⟩))
      · exact Or.inl hi1

end SpikePaths
end Papers.arxiv_2102_03416
