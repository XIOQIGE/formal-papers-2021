module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Vujanic, Andrew Hill,
   "Computationally Efficient Dynamic Traffic Optimization Of Railway Systems",
   arXiv:2105.03924, https://arxiv.org/abs/2105.03924. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03924.SafeStates

import Mathlib.Tactic.Linarith

/-!
# Continuous-Time State Evolution

Formalization of continuous-time system state evolution over elapsed time `Δt ≥ 0` under a
feasible schedule `sol` in Vujanic–Hill, *Computationally Efficient Dynamic Traffic Optimization
Of Railway Systems* (`arXiv:2105.03924`).

## Main declarations

- `Papers.arxiv_2105_03924.inTransitAt`: predicate characterizing active edge transit at `Δt`.
- `Papers.arxiv_2105_03924.completedStages`: count of stages completed by elapsed time `Δt`.
- `Papers.arxiv_2105_03924.evolveState`: evolved system state at elapsed time `Δt`.
- `Papers.arxiv_2105_03924.evolveState_valid`: physical validity of `evolveState` (`Δt ≥ 0`).
- `Papers.arxiv_2105_03924.evolveState_nonRegressive`: non-regressiveness of `evolveState`.
- `Papers.arxiv_2105_03924.evolveState_at_zero`: identity behavior of `evolveState` at `Δt = 0`.

## Source correspondence

- `main.tex`, Section 4.1 (``):
  continuous-time state progression in the proof of Theorem 1 (``).
-/

@[expose] public section

namespace Papers.arxiv_2105_03924

/-- Predicate holding when train `i` is actively transiting stage `k < f i` at elapsed time
`Δt`. -/
def inTransitAt {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (hf : IsHorizonFor paths x f) (sol : Schedule I N E) (Δt : ℝ)
    (i : I) (k : ℕ) : Prop :=
  ∃ hk : k < f i,
    have hk' : x.posIdx i + k < paths.len i := by
      have := (hf i).1; rw [remLen_def] at this; omega
    (if k = 0 ∧ x.atNode i = false then 0 ≤ Δt else sol.y i k < Δt) ∧
      Δt < sol.y i k + stageTravelTime paths x i k hk'

/-- Number of stages `k < f i` whose scheduled arrival time is at or before `Δt`. -/
noncomputable def completedStages {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (hf : IsHorizonFor paths x f) (sol : Schedule I N E) (Δt : ℝ) (i : I) : ℕ := by
  classical
  exact ((Finset.range (f i)).filter (fun k ↦
    ∃ hk : k < f i,
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hf i).1; rw [remLen_def] at this; omega
      sol.y i k + stageTravelTime paths x i k hk' ≤ Δt)).card

private lemma sol_y_add_dur_le_of_lt {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {i : I} {a b : ℕ} (hab : a < b) (hb : b < f i)
    (ha' : x.posIdx i + a < paths.len i) :
    sol.y i a + stageTravelTime paths x i a ha' ≤ sol.y i b := by
  have hdiff : ∀ d, a + 1 + d < f i → sol.y i (a + 1) ≤ sol.y i (a + 1 + d) := by
    intro d
    induction d with
    | zero => intro _; exact le_rfl
    | succ d ih =>
      intro hd1
      have hd : a + 1 + d < f i := by omega
      have hd' : x.posIdx i + (a + 1 + d) < paths.len i := by
        have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
      have hseq : sol.y i (a + 1 + d) + stageTravelTime paths x i (a + 1 + d) hd' ≤
          sol.y i (a + 1 + (d + 1)) := by
        simpa only [Nat.add_assoc] using hsol.sequentiality i (a + 1 + d) hd1
      have hpos := stageTravelTime_pos hx hd'
      linarith [ih hd]
  have hseq0 := hsol.sequentiality i a (by omega)
  have hmono := hdiff (b - (a + 1)) (by omega)
  have heq : a + 1 + (b - (a + 1)) = b := by omega
  rw [heq] at hmono
  linarith

private lemma inTransitAt_inj {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} {i : I} {k₁ k₂ : ℕ}
    (h1 : inTransitAt paths x f hsol.horizon_valid sol Δt i k₁)
    (h2 : inTransitAt paths x f hsol.horizon_valid sol Δt i k₂) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exfalso
    rcases h1 with ⟨hk1, _, hlt1⟩
    rcases h2 with ⟨hk2, hlo2, _⟩
    have hne : ¬ (k₂ = 0 ∧ x.atNode i = false) := fun h ↦ by omega
    simp only [hne, ↓reduceIte] at hlo2
    have ha' : x.posIdx i + k₁ < paths.len i := by
      have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
    have hle := sol_y_add_dur_le_of_lt hx hsol hlt hk2 ha'
    linarith
  · rfl
  · exfalso
    rcases h1 with ⟨hk1, hlo1, _⟩
    rcases h2 with ⟨hk2, _, hlt2⟩
    have hne : ¬ (k₁ = 0 ∧ x.atNode i = false) := fun h ↦ by omega
    simp only [hne, ↓reduceIte] at hlo1
    have ha' : x.posIdx i + k₂ < paths.len i := by
      have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
    have hle := sol_y_add_dur_le_of_lt hx hsol hgt hk1 ha'
    linarith

private lemma completedStages_le {I N E : Type*} {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) (x : SystemState I) (f : I → ℕ)
    (hf : IsHorizonFor paths x f) (sol : Schedule I N E) (Δt : ℝ) (i : I) :
    completedStages paths x f hf sol Δt i ≤ f i := by
  classical
  unfold completedStages
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range (f i))

private lemma completedStages_filter_eq_range {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    (Δt : ℝ) (i : I) :
    let S := (Finset.range (f i)).filter (fun k ↦
      ∃ hk : k < f i,
        have hk' : x.posIdx i + k < paths.len i := by
          have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
        sol.y i k + stageTravelTime paths x i k hk' ≤ Δt)
    S = Finset.range (completedStages paths x f hsol.horizon_valid sol Δt i) := by
  classical
  intro S
  have hS_down : ∀ k ∈ S, ∀ m < k, m ∈ S := by
    intro k hk m hmk
    have hk_mem := Finset.mem_filter.mp hk
    obtain ⟨hkf, hle⟩ := hk_mem.2
    have hmf : m < f i := lt_trans hmk hkf
    have hm' : x.posIdx i + m < paths.len i := by
      have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
    have hk' : x.posIdx i + k < paths.len i := by
      have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
    have h1 := sol_y_add_dur_le_of_lt hx hsol hmk hkf hm'
    have hpos := stageTravelTime_pos hx hk'
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmf, ⟨hmf, ?_⟩⟩
    linarith
  have hsub : S ⊆ Finset.range S.card := by
    intro k hk
    rw [Finset.mem_range]
    by_contra hge
    have hle : S.card ≤ k := Nat.le_of_not_lt hge
    have hr_sub : Finset.range (k + 1) ⊆ S := fun m hm ↦ by
      rw [Finset.mem_range] at hm
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · exact hS_down k hk m hlt
      · exact hk
    have hcard := Finset.card_le_card hr_sub
    rw [Finset.card_range] at hcard
    omega
  have hS_eq : S = Finset.range S.card :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])
  simpa [completedStages] using hS_eq

private lemma completedStages_mem_lt {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} {i : I} {k : ℕ}
    (hk : k < completedStages paths x f hsol.horizon_valid sol Δt i) :
    ∃ hkf : k < f i,
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
      sol.y i k + stageTravelTime paths x i k hk' ≤ Δt := by
  classical
  have hfilt := completedStages_filter_eq_range hx hsol Δt i
  have hmem : k ∈ Finset.range (completedStages paths x f hsol.horizon_valid sol Δt i) :=
    Finset.mem_range.mpr hk
  rw [← hfilt] at hmem
  exact (Finset.mem_filter.mp hmem).2

private lemma completedStages_notMem_ge {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    {paths : TrainPaths I N E net} {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} {i : I} {k : ℕ}
    (hge : completedStages paths x f hsol.horizon_valid sol Δt i ≤ k) (hkf : k < f i) :
    have hk' : x.posIdx i + k < paths.len i := by
      have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
    Δt < sol.y i k + stageTravelTime paths x i k hk' := by
  classical
  have hfilt := completedStages_filter_eq_range hx hsol Δt i
  have hnmem : k ∉ Finset.range (completedStages paths x f hsol.horizon_valid sol Δt i) := by
    rw [Finset.mem_range]; omega
  rw [← hfilt, Finset.mem_filter] at hnmem
  by_contra hle
  exact hnmem ⟨Finset.mem_range.mpr hkf, ⟨hkf, not_lt.mp hle⟩⟩

/-- Continuous-time state evolution from `x` under feasible schedule `sol` at elapsed time
`Δt`. -/
noncomputable def evolveState {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) (Δt : ℝ) :
    SystemState I where
  posIdx i := by
    classical
    exact if hex : ∃ k, inTransitAt paths x f hsol.horizon_valid sol Δt i k then
      x.posIdx i + Classical.choose hex
    else
      x.posIdx i + completedStages paths x f hsol.horizon_valid sol Δt i
  atNode i := by
    classical
    exact if ∃ k, inTransitAt paths x f hsol.horizon_valid sol Δt i k then false else true
  edgeFrac i := by
    classical
    exact if hex : ∃ k, inTransitAt paths x f hsol.horizon_valid sol Δt i k then
      let k := Classical.choose hex
      have hk : k < f i := (Classical.choose_spec hex).1
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
      (if k = 0 then x.edgeFrac i else 0) +
        (Δt - sol.y i k) / paths.travelTime i (paths.edgeAt i (x.posIdx i + k) hk')
    else 0
  slot i := by
    classical
    exact if ∃ k, inTransitAt paths x f hsol.horizon_valid sol Δt i k then 0
    else
      let k₀ := completedStages paths x f hsol.horizon_valid sol Δt i
      if k₀ = 0 then x.slot i
      else
        let n := paths.nodeAt i (x.posIdx i + k₀)
        if hex : ∃ l, l < net.slotCount n ∧ sol.zSlot i n l = true then
          Classical.choose hex
        else 0

lemma evolveState_posIdx_ge {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) (Δt : ℝ) (i : I) :
    x.posIdx i ≤ (evolveState paths hsol Δt).posIdx i := by
  classical
  dsimp only [evolveState]
  split_ifs <;> omega

lemma evolveState_posIdx_le {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) (Δt : ℝ) (i : I) :
    (evolveState paths hsol Δt).posIdx i ≤ x.posIdx i + f i := by
  classical
  dsimp only [evolveState]
  split_ifs with hex
  · have := (Classical.choose_spec hex).1; omega
  · have := completedStages_le paths x f hsol.horizon_valid sol Δt i; omega

/-- Characterization of an evolved train currently on an edge (`atNode i = false`). -/
lemma evolveState_onEdge_spec {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} {f : I → ℕ} {M : ℝ}
    {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol) {Δt : ℝ} {i : I}
    (hat : (evolveState paths hsol Δt).atNode i = false) :
    let k := (evolveState paths hsol Δt).posIdx i - x.posIdx i
    ∃ hk : k < f i,
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
      (if k = 0 ∧ x.atNode i = false then 0 ≤ Δt else sol.y i k < Δt) ∧
      Δt < sol.y i k + stageTravelTime paths x i k hk' ∧
      (evolveState paths hsol Δt).edgeFrac i =
        (if k = 0 then x.edgeFrac i else 0) +
          (Δt - sol.y i k) / paths.travelTime i (paths.edgeAt i (x.posIdx i + k) hk') := by
  classical
  have hex : ∃ k, inTransitAt paths x f hsol.horizon_valid sol Δt i k := by
    by_contra hnone
    have : (evolveState paths hsol Δt).atNode i = true := by simp [evolveState, hnone]
    rw [hat] at this; cases this
  have hpos : (evolveState paths hsol Δt).posIdx i - x.posIdx i = Classical.choose hex := by
    simp [evolveState, hex]
  have hspec := Classical.choose_spec hex
  have hefrac : (evolveState paths hsol Δt).edgeFrac i =
      (if Classical.choose hex = 0 then x.edgeFrac i else 0) +
        (Δt - sol.y i (Classical.choose hex)) /
          paths.travelTime i (paths.edgeAt i (x.posIdx i + Classical.choose hex) (by
            have := (hsol.horizon_valid i).1; have := hspec.1; rw [remLen_def] at *; omega)) := by
    simp [evolveState, hex]
  rcases hspec with ⟨hk, h1, h2⟩
  refine ⟨by rw [hpos]; exact hk, ?_, ?_, ?_⟩
  · simpa only [hpos] using h1
  · simpa only [hpos] using h2
  · simpa only [hpos] using hefrac

/-- Characterization of an evolved train currently dwelling at a node (`atNode i = true`). -/
lemma evolveState_atNode_spec {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {i : I} (hat : (evolveState paths hsol Δt).atNode i = true) :
    let k₀ := (evolveState paths hsol Δt).posIdx i - x.posIdx i
    k₀ = completedStages paths x f hsol.horizon_valid sol Δt i ∧ k₀ ≤ f i ∧
      (evolveState paths hsol Δt).edgeFrac i = 0 ∧
      (k₀ = 0 → x.atNode i = true ∧ (evolveState paths hsol Δt).slot i = x.slot i) ∧
      (k₀ < f i → Δt ≤ sol.y i k₀) ∧
      (0 < k₀ → ∃ hk' : x.posIdx i + (k₀ - 1) < paths.len i,
        sol.y i (k₀ - 1) + stageTravelTime paths x i (k₀ - 1) hk' ≤ Δt) ∧
      (net.isTerminal ((evolveState paths hsol Δt).currentNode paths i) = false →
        (evolveState paths hsol Δt).slot i <
          net.slotCount ((evolveState paths hsol Δt).currentNode paths i) ∧
        sol.zSlot i ((evolveState paths hsol Δt).currentNode paths i)
          ((evolveState paths hsol Δt).slot i) = true) := by
  classical
  have hnone : ¬ ∃ k, inTransitAt paths x f hsol.horizon_valid sol Δt i k := by
    intro hex
    have : (evolveState paths hsol Δt).atNode i = false := by simp [evolveState, hex]
    rw [hat] at this; cases this
  set k₀ := completedStages paths x f hsol.horizon_valid sol Δt i
  have hpos : (evolveState paths hsol Δt).posIdx i - x.posIdx i = k₀ := by
    simp [evolveState, hnone, k₀]
  have hk₀_le : k₀ ≤ f i := completedStages_le paths x f hsol.horizon_valid sol Δt i
  have hefrac : (evolveState paths hsol Δt).edgeFrac i = 0 := by simp [evolveState, hnone]
  have hk₀_zero : k₀ = 0 → x.atNode i = true ∧ (evolveState paths hsol Δt).slot i = x.slot i := by
    intro hk0
    have hatx : x.atNode i = true := by
      by_contra hxnode
      have hx_false : x.atNode i = false := Bool.eq_false_iff.mpr hxnode
      have hfi_pos : 0 < f i := (hsol.horizon_valid i).2 hx_false
      have hnot := completedStages_notMem_ge hx hsol (by rw [← hk0]) hfi_pos
      exact hnone ⟨0, hfi_pos, by simp [hx_false, hΔt, hnot]⟩
    have hsl : (evolveState paths hsol Δt).slot i = x.slot i := by
      simp [evolveState, hnone, k₀, hk0]
    exact ⟨hatx, hsl⟩
  have hk₀_lt : k₀ < f i → Δt ≤ sol.y i k₀ := by
    intro hlt
    have hnot := completedStages_notMem_ge hx hsol le_rfl hlt
    have hn_in : ¬ inTransitAt paths x f hsol.horizon_valid sol Δt i k₀ := fun h ↦ hnone ⟨k₀, h⟩
    by_contra hgt
    push Not at hgt
    by_cases h0 : k₀ = 0 ∧ x.atNode i = false
    · exact absurd (hk₀_zero h0.1).1 (by simp [h0.2])
    · refine hn_in ⟨hlt, ?_, hnot⟩
      simp [h0, hgt]
  have hk₀_prev : 0 < k₀ → ∃ hk' : x.posIdx i + (k₀ - 1) < paths.len i,
      sol.y i (k₀ - 1) + stageTravelTime paths x i (k₀ - 1) hk' ≤ Δt := by
    intro hpos0
    obtain ⟨hkf, hle⟩ := completedStages_mem_lt hx hsol (Nat.sub_lt hpos0 Nat.one_pos)
    have hk' : x.posIdx i + (k₀ - 1) < paths.len i := by
      have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
    exact ⟨hk', hle⟩
  have hslot_spec : net.isTerminal ((evolveState paths hsol Δt).currentNode paths i) = false →
      (evolveState paths hsol Δt).slot i <
        net.slotCount ((evolveState paths hsol Δt).currentNode paths i) ∧
      sol.zSlot i ((evolveState paths hsol Δt).currentNode paths i)
        ((evolveState paths hsol Δt).slot i) = true := by
    intro hnt
    have hnode : (evolveState paths hsol Δt).currentNode paths i =
        paths.nodeAt i (x.posIdx i + k₀) := by
      simp [SystemState.currentNode_def, evolveState, hnone, k₀]
    rw [hnode] at hnt ⊢
    by_cases hk0 : k₀ = 0
    · obtain ⟨hatx, hsl⟩ := hk₀_zero hk0
      have hn0 : paths.nodeAt i (x.posIdx i + k₀) = x.currentNode paths i := by
        simp [hk0, SystemState.currentNode_def]
      rw [hsl, hn0]
      rw [hn0] at hnt
      exact ⟨(hx.atNode_spec i hatx).2 hnt, hsol.init_slot i hatx hnt⟩
    · have hex_l : ∃ l, l < net.slotCount (paths.nodeAt i (x.posIdx i + k₀)) ∧
          sol.zSlot i (paths.nodeAt i (x.posIdx i + k₀)) l = true :=
        ExistsUnique.exists (hsol.slot_unique i k₀ hk₀_le hnt)
      have hsl : (evolveState paths hsol Δt).slot i = Classical.choose hex_l := by
        simp [evolveState, hnone, k₀, hk0, hex_l]
      rw [hsl]
      exact Classical.choose_spec hex_l
  refine ⟨hpos, ?_, hefrac, ?_, ?_, ?_, hslot_spec⟩
  · simpa only [hpos] using hk₀_le
  · simpa only [hpos] using hk₀_zero
  · simpa only [hpos] using hk₀_lt
  · simpa only [hpos] using hk₀_prev

/-- Any future departure stage `r > 0` after the evolved position starts strictly after `Δt`. -/
lemma evolveState_lt_y_of_pos {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) {i : I} {r : ℕ} (hr_pos : 0 < r)
    (hr_lt : ((evolveState paths hsol Δt).posIdx i - x.posIdx i) + r < f i) :
    Δt < sol.y i (((evolveState paths hsol Δt).posIdx i - x.posIdx i) + r) := by
  set x' := evolveState paths hsol Δt
  set r₀ := x'.posIdx i - x.posIdx i
  have hr₀_lt : r₀ < f i := by omega
  have hr₀' : x.posIdx i + r₀ < paths.len i := by
    have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
  have hdur : Δt < sol.y i r₀ + stageTravelTime paths x i r₀ hr₀' := by
    cases hat : x'.atNode i
    · exact (evolveState_onEdge_spec paths hsol hat).2.2.1
    · obtain ⟨hk0_eq, _, _, _, hk0_lt, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hat
      have hpos := stageTravelTime_pos hx hr₀'
      linarith [hk0_lt hr₀_lt]
  have hseq := sol_y_add_dur_le_of_lt hx hsol (by omega : r₀ < r₀ + r) hr_lt hr₀'
  linarith

private lemma evolveState_slots_disjoint_lt {I N E : Type*} [LinearOrder I]
    {net : RailwayNetwork N E} (paths : TrainPaths I N E net) {x : SystemState I}
    (hx : IsValidState paths x) {f : I → ℕ} {M : ℝ} {sol : Schedule I N E}
    (hsol : IsFeasibleSchedule paths x f M sol) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {i j : I} (hij : i < j)
    (hi : (evolveState paths hsol Δt).atNode i = true)
    (hj : (evolveState paths hsol Δt).atNode j = true)
    (hnode : (evolveState paths hsol Δt).currentNode paths i =
      (evolveState paths hsol Δt).currentNode paths j)
    (hnt : net.isTerminal ((evolveState paths hsol Δt).currentNode paths i) = false)
    (hslot : (evolveState paths hsol Δt).slot i = (evolveState paths hsol Δt).slot j) :
    False := by
  set x' := evolveState paths hsol Δt
  obtain ⟨_, k₀i_le, _, hk0i_zero, hk0i_lt, hk0i_prev, hsi⟩ :=
    evolveState_atNode_spec paths hx hsol hΔt hi
  obtain ⟨_, k₀j_le, _, hk0j_zero, hk0j_lt, hk0j_prev, hsj⟩ :=
    evolveState_atNode_spec paths hx hsol hΔt hj
  obtain ⟨hl_lt, hzi⟩ := hsi hnt
  obtain ⟨_, hzj⟩ := hsj (by rw [← hnode]; exact hnt)
  rw [← hnode, ← hslot] at hzj
  set k₀i := x'.posIdx i - x.posIdx i
  set k₀j := x'.posIdx j - x.posIdx j
  have hgi : x.posIdx i ≤ x'.posIdx i := evolveState_posIdx_ge paths hsol Δt i
  have hgj : x.posIdx j ≤ x'.posIdx j := evolveState_posIdx_ge paths hsol Δt j
  have hni_eq : paths.nodeAt i (x.posIdx i + k₀i) = x'.currentNode paths i := by
    dsimp only [k₀i]; rw [Nat.add_sub_cancel' hgi, SystemState.currentNode_def]
  have hnj_eq : paths.nodeAt j (x.posIdx j + k₀j) = x'.currentNode paths j := by
    dsimp only [k₀j]; rw [Nat.add_sub_cancel' hgj, SystemState.currentNode_def]
  have hn_eq : paths.nodeAt j (x.posIdx j + k₀j) = paths.nodeAt i (x.posIdx i + k₀i) := by
    rw [hni_eq, hnj_eq, hnode]
  rw [← hni_eq] at hnt hl_lt hzi hzj
  change sol.zSlot i (paths.nodeAt i (x.posIdx i + k₀i)) (x'.slot i) = true at hzi
  change x'.slot i < net.slotCount (paths.nodeAt i (x.posIdx i + k₀i)) at hl_lt
  rcases lt_or_eq_of_le k₀i_le with hki_lt | hki_eq
  · rcases lt_or_eq_of_le k₀j_le with hkj_lt | hkj_eq
    · rcases Nat.eq_zero_or_pos k₀i with hki0 | hki_pos <;>
          rcases Nat.eq_zero_or_pos k₀j with hkj0 | hkj_pos
      · exact hx.slots_disjoint i j hij.ne (hk0i_zero hki0).1 (hk0j_zero hkj0).1
          (by simpa [SystemState.currentNode_def, hki0, hkj0] using hn_eq.symm)
          (by simpa [hki0, SystemState.currentNode_def] using hnt)
          (by rw [← (hk0i_zero hki0).2, ← (hk0j_zero hkj0).2, hslot])
      · have hnil := hsol.node_init_left i j hij (hk0i_zero hki0).1
          (by simpa [SystemState.currentNode_def, hki0] using hnt) k₀j hkj_pos hkj_lt
          (by simpa [SystemState.currentNode_def, hki0] using hn_eq) (x'.slot i)
          (by simpa [SystemState.currentNode_def, hki0] using hl_lt)
          (by simpa [SystemState.currentNode_def, hki0] using hzi)
          (by simpa [SystemState.currentNode_def, hki0] using hzj)
        obtain ⟨hk', hprev⟩ := hk0j_prev hkj_pos
        have hpos := stageTravelTime_pos hx hk'
        have := hk0i_lt hki_lt
        rw [hki0] at this
        linarith
      · rw [← hn_eq] at hnt hl_lt hzi hzj
        have hnir := hsol.node_init_right i j hij (hk0j_zero hkj0).1
          (by simpa [SystemState.currentNode_def, hkj0] using hnt) k₀i hki_pos
          hki_lt (by simpa [SystemState.currentNode_def, hkj0] using hn_eq.symm) (x'.slot i)
          (by simpa [SystemState.currentNode_def, hkj0] using hl_lt)
          (by simpa [SystemState.currentNode_def, hkj0] using hzi)
          (by simpa [SystemState.currentNode_def, hkj0] using hzj)
        obtain ⟨hk', hprev⟩ := hk0i_prev hki_pos
        have hpos := stageTravelTime_pos hx hk'
        have := hk0j_lt hkj_lt
        rw [hkj0] at this
        linarith
      · have hnc := hsol.node_conflicts i j hij k₀i hki_pos hki_lt k₀j hkj_pos hkj_lt hn_eq hnt
          (x'.slot i) hl_lt
        cases hzn : sol.zNode i j (paths.nodeAt i (x.posIdx i + k₀i))
        · simp only [hzi, hzj, hzn, boolToReal_def, Bool.false_eq_true, ↓reduceIte, sub_self,
            mul_zero, sub_zero] at hnc
          obtain ⟨hk', hprev⟩ := hk0i_prev hki_pos
          have hpos := stageTravelTime_pos hx hk'
          linarith [hk0j_lt hkj_lt]
        · simp only [hzi, hzj, hzn, boolToReal_def, ↓reduceIte, sub_self,
            mul_zero, sub_zero] at hnc
          obtain ⟨hk', hprev⟩ := hk0j_prev hkj_pos
          have hpos := stageTravelTime_pos hx hk'
          linarith [hk0i_lt hki_lt]
    · rcases Nat.eq_zero_or_pos (f j) with hfj0 | hfj_pos
      · have hkj0 : k₀j = 0 := by omega
        rcases Nat.eq_zero_or_pos k₀i with hki0 | hki_pos
        · exact hx.slots_disjoint i j hij.ne (hk0i_zero hki0).1 (hk0j_zero hkj0).1
            (by simpa [SystemState.currentNode_def, hki0, hkj0] using hn_eq.symm)
            (by simpa [hki0, SystemState.currentNode_def] using hnt)
            (by rw [← (hk0i_zero hki0).2, ← (hk0j_zero hkj0).2, hslot])
        · rw [← hn_eq] at hnt hl_lt hzi hzj
          have hnir := hsol.node_init_right i j hij (hk0j_zero hkj0).1
            (by simpa [SystemState.currentNode_def, hkj0] using hnt) k₀i hki_pos
            hki_lt (by simpa [SystemState.currentNode_def, hkj0] using hn_eq.symm) (x'.slot i)
            (by simpa [SystemState.currentNode_def, hkj0] using hl_lt)
            (by simpa [SystemState.currentNode_def, hkj0] using hzi)
            (by simpa [SystemState.currentNode_def, hkj0] using hzj)
          omega
      · have hntr := hsol.node_term_right i j hij hfj_pos
          (by rw [← hkj_eq, hn_eq]; exact hnt) k₀i hki_lt
          (by rw [← hkj_eq]; exact hn_eq.symm) (x'.slot i)
          (by rw [← hkj_eq, hn_eq]; exact hl_lt)
          (by rw [← hkj_eq, hn_eq]; exact hzi) (by rw [← hkj_eq, hn_eq]; exact hzj)
        obtain ⟨hk', hprev⟩ := hk0j_prev (by omega)
        have hpos := stageTravelTime_pos hx hk'
        have hlt_prev : sol.y j (k₀j - 1) < Δt := by linarith
        rw [hkj_eq] at hlt_prev
        linarith [hk0i_lt hki_lt]
  · rcases lt_or_eq_of_le k₀j_le with hkj_lt | hkj_eq
    · rcases Nat.eq_zero_or_pos (f i) with hfi0 | hfi_pos
      · have hki0 : k₀i = 0 := by omega
        rcases Nat.eq_zero_or_pos k₀j with hkj0 | hkj_pos
        · exact hx.slots_disjoint i j hij.ne (hk0i_zero hki0).1 (hk0j_zero hkj0).1
            (by simpa [SystemState.currentNode_def, hki0, hkj0] using hn_eq.symm)
            (by simpa [hki0, SystemState.currentNode_def] using hnt)
            (by rw [← (hk0i_zero hki0).2, ← (hk0j_zero hkj0).2, hslot])
        · have hnil := hsol.node_init_left i j hij (hk0i_zero hki0).1
            (by simpa [SystemState.currentNode_def, hki0] using hnt) k₀j hkj_pos hkj_lt
            (by simpa [SystemState.currentNode_def, hki0] using hn_eq) (x'.slot i)
            (by simpa [SystemState.currentNode_def, hki0] using hl_lt)
            (by simpa [SystemState.currentNode_def, hki0] using hzi)
            (by simpa [SystemState.currentNode_def, hki0] using hzj)
          omega
      · have hntl := hsol.node_term_left i j hij hfi_pos (by rw [← hki_eq]; exact hnt)
          k₀j hkj_lt (by rw [← hki_eq]; exact hn_eq) (x'.slot i)
          (by rw [← hki_eq]; exact hl_lt) (by rw [← hki_eq]; exact hzi)
          (by rw [← hki_eq]; exact hzj)
        obtain ⟨hk', hprev⟩ := hk0i_prev (by omega)
        have hpos := stageTravelTime_pos hx hk'
        have hlt_prev : sol.y i (k₀i - 1) < Δt := by linarith
        rw [hki_eq] at hlt_prev
        linarith [hk0j_lt hkj_lt]
    · exact hsol.node_term_both i j hij (by rw [← hki_eq, ← hkj_eq]; exact hn_eq)
        (by rw [← hki_eq]; exact hnt) (x'.slot i) (by rw [← hki_eq]; exact hl_lt)
        ⟨by rw [← hki_eq]; exact hzi, by rw [← hki_eq]; exact hzj⟩

private lemma evolveState_edges_disjoint_lt {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I}
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} {i j : I} (hij : i < j)
    (hi : (evolveState paths hsol Δt).atNode i = false)
    (hj : (evolveState paths hsol Δt).atNode j = false)
    (hi_len : (evolveState paths hsol Δt).posIdx i < paths.len i)
    (hj_len : (evolveState paths hsol Δt).posIdx j < paths.len j) {e : E}
    (hc : paths.edgesConflict i ((evolveState paths hsol Δt).posIdx i) hi_len
      j ((evolveState paths hsol Δt).posIdx j) hj_len e) :
    False := by
  set x' := evolveState paths hsol Δt
  obtain ⟨hki, hloi, hlti, _⟩ := evolveState_onEdge_spec paths hsol hi
  obtain ⟨hkj, hloj, hltj, _⟩ := evolveState_onEdge_spec paths hsol hj
  set ki := x'.posIdx i - x.posIdx i
  set kj := x'.posIdx j - x.posIdx j
  have hgi := evolveState_posIdx_ge paths hsol Δt i
  have hgj := evolveState_posIdx_ge paths hsol Δt j
  have hpi : x.posIdx i + ki = x'.posIdx i := Nat.add_sub_cancel' hgi
  have hpj : x.posIdx j + kj = x'.posIdx j := Nat.add_sub_cancel' hgj
  have hki' : x.posIdx i + ki < paths.len i := by omega
  have hkj' : x.posIdx j + kj < paths.len j := by omega
  have hc' : paths.edgesConflict i (x.posIdx i + ki) hki' j (x.posIdx j + kj) hkj' e := by
    rw [TrainPaths.edgesConflict_iff]
    have hce := (TrainPaths.edgesConflict_iff paths).mp hc
    refine ⟨?_, ?_, ?_⟩
    · simp only [TrainPaths.edgeAt_def, hpi]; exact hce.1
    · simp only [TrainPaths.edgeAt_def, hpj]; exact hce.2.1
    · rcases hce.2.2 with hd | ⟨h1, h2⟩
      · exact Or.inl hd
      · right; simp only [hpi, hpj]; exact ⟨h1, h2⟩
  obtain ⟨hec1, hec2⟩ := hsol.edge_conflicts i j hij ki hki kj hkj e hc'
  have hyi_le : sol.y i ki ≤ Δt := by
    by_cases h0 : ki = 0 ∧ x.atNode i = false
    · rw [h0.1, hsol.init_y0 i h0.2 (by omega)]
      simp only [h0, and_self, ↓reduceIte] at hloi; exact hloi
    · simp only [h0, ↓reduceIte] at hloi; exact hloi.le
  have hyj_le : sol.y j kj ≤ Δt := by
    by_cases h0 : kj = 0 ∧ x.atNode j = false
    · rw [h0.1, hsol.init_y0 j h0.2 (by omega)]
      simp only [h0, and_self, ↓reduceIte] at hloj; exact hloj
    · simp only [h0, ↓reduceIte] at hloj; exact hloj.le
  cases hz : sol.zEdge i j e
  · simp only [hz, boolToReal_def, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero] at hec1
    linarith
  · simp only [hz, boolToReal_def, ↓reduceIte, sub_self, mul_zero, sub_zero] at hec2
    linarith

private lemma onEdge_frac_bounds {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} {i : I} (k : ℕ) (hk : k < f i) (hk' : x.posIdx i + k < paths.len i)
    (hlo : if k = 0 ∧ x.atNode i = false then 0 ≤ Δt else sol.y i k < Δt)
    (hhi : Δt < sol.y i k + stageTravelTime paths x i k hk') :
    0 ≤ (if k = 0 then x.edgeFrac i else 0) +
        (Δt - sol.y i k) / paths.travelTime i (paths.edgeAt i (x.posIdx i + k) hk') ∧
      (if k = 0 then x.edgeFrac i else 0) +
        (Δt - sol.y i k) / paths.travelTime i (paths.edgeAt i (x.posIdx i + k) hk') < 1 := by
  have htt : 0 < paths.travelTime i (paths.edgeAt i (x.posIdx i + k) hk') :=
    paths.travelTime_pos i _
  rcases k with _ | k
  · simp only [Nat.add_zero] at htt ⊢
    simp only [↓reduceIte]
    cases hatx : x.atNode i
    · have hxef := (hx.onEdge_spec i hatx).2
      have hy0 : sol.y i 0 = 0 := hsol.init_y0 i hatx hk
      simp only [hatx, and_self, ↓reduceIte] at hlo
      rw [stageTravelTime_zero] at hhi
      refine ⟨add_nonneg hxef.1 (div_nonneg (by linarith) htt.le), ?_⟩
      have hdiv : (Δt - sol.y i 0) / paths.travelTime i (paths.edgeAt i (x.posIdx i) hk') <
          1 - x.edgeFrac i := by
        rw [div_lt_iff₀ htt]; linarith
      linarith
    · have hxef := (hx.atNode_spec i hatx).1
      simp only [hatx, Bool.true_eq_false, and_false, ↓reduceIte] at hlo
      rw [stageTravelTime_zero, hxef, sub_zero, mul_one] at hhi
      rw [hxef, zero_add]
      exact ⟨div_nonneg (sub_nonneg.mpr hlo.le) htt.le, (div_lt_one htt).mpr (by linarith)⟩
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
    have hne : ¬ (k + 1 = 0 ∧ x.atNode i = false) := fun h ↦ absurd h.1 (Nat.succ_ne_zero k)
    simp only [hne, ↓reduceIte] at hlo
    rw [stageTravelTime_of_pos paths x i (Nat.succ_pos k) hk'] at hhi
    exact ⟨div_nonneg (sub_nonneg.mpr hlo.le) htt.le, (div_lt_one htt).mpr (by linarith)⟩

/-- State `evolveState paths hsol Δt` is physically valid whenever `x` is valid and `0 ≤ Δt`. -/
theorem evolveState_valid {I N E : Type*} [LinearOrder I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    IsValidState paths (evolveState paths hsol Δt) where
  posIdx_le i := by
    have h1 := evolveState_posIdx_le paths hsol Δt i
    have h2 := (hsol.horizon_valid i).1
    have h3 := hx.posIdx_le i
    rw [remLen_def] at h2
    omega
  atNode_spec i hat := by
    obtain ⟨_, _, hefrac, _, _, _, hslot⟩ := evolveState_atNode_spec paths hx hsol hΔt hat
    exact ⟨hefrac, fun hn ↦ (hslot hn).1⟩
  onEdge_spec i hat := by
    obtain ⟨hk, hlo, hhi, hefrac⟩ := evolveState_onEdge_spec paths hsol hat
    have hgi := evolveState_posIdx_ge paths hsol Δt i
    have hpi : x.posIdx i + ((evolveState paths hsol Δt).posIdx i - x.posIdx i) =
        (evolveState paths hsol Δt).posIdx i := Nat.add_sub_cancel' hgi
    have hk' : x.posIdx i + ((evolveState paths hsol Δt).posIdx i - x.posIdx i) < paths.len i := by
      have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
    have hbounds := onEdge_frac_bounds paths hx hsol
      ((evolveState paths hsol Δt).posIdx i - x.posIdx i) hk hk' hlo hhi
    rw [← hefrac] at hbounds
    exact ⟨hpi ▸ hk', hbounds.1, hbounds.2⟩
  slots_disjoint i j hij hi hj hnode hnt hslot := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact evolveState_slots_disjoint_lt paths hx hsol hΔt hlt hi hj hnode hnt hslot
    · exact evolveState_slots_disjoint_lt paths hx hsol hΔt hgt hj hi hnode.symm
        (hnode ▸ hnt) hslot.symm
  edges_disjoint i j hi hj hij e hc := by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact evolveState_edges_disjoint_lt paths hsol hlt hi hj _ _ hc
    · exact evolveState_edges_disjoint_lt paths hsol hgt hj hi _ _
        ((TrainPaths.edgesConflict_symm paths).mp hc)

/-- State `evolveState paths hsol Δt` is non-regressive with respect to `x` for `0 ≤ Δt`. -/
theorem evolveState_nonRegressive {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    NonRegressiveState x (evolveState paths hsol Δt) := by
  intro i
  refine ⟨evolveState_posIdx_ge paths hsol Δt i, fun heq hxat ↦ ?_⟩
  have hx'at : (evolveState paths hsol Δt).atNode i = false := by
    by_contra hnt
    have hat : (evolveState paths hsol Δt).atNode i = true := Bool.eq_true_of_not_eq_false hnt
    obtain ⟨_, _, _, hk0_zero, _, _, _⟩ := evolveState_atNode_spec paths hx hsol hΔt hat
    have hk0 : (evolveState paths hsol Δt).posIdx i - x.posIdx i = 0 := by omega
    rw [(hk0_zero hk0).1] at hxat
    cases hxat
  obtain ⟨hk, _, _, hefrac⟩ := evolveState_onEdge_spec paths hsol hx'at
  have hk0 : (evolveState paths hsol Δt).posIdx i - x.posIdx i = 0 := by omega
  have hy0 := hsol.init_y0 i hxat (by omega)
  have hk' : x.posIdx i + 0 < paths.len i := by
    have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
  have htt : 0 < paths.travelTime i (paths.edgeAt i (x.posIdx i + 0) hk') :=
    paths.travelTime_pos i _
  refine ⟨hx'at, ?_⟩
  rw [hefrac]
  simp only [hk0, ↓reduceIte, hy0, sub_zero]
  exact le_add_of_nonneg_right (div_nonneg hΔt htt.le)

/-- At `Δt = 0`, `evolveState` leaves position, node/edge status, edge fraction, and occupied
slots of node-dwelling trains unchanged. -/
theorem evolveState_at_zero {I N E : Type*} [LT I] {net : RailwayNetwork N E}
    (paths : TrainPaths I N E net) {x : SystemState I} (hx : IsValidState paths x)
    {f : I → ℕ} {M : ℝ} {sol : Schedule I N E} (hsol : IsFeasibleSchedule paths x f M sol)
    (i : I) :
    (evolveState paths hsol 0).posIdx i = x.posIdx i ∧
      (evolveState paths hsol 0).atNode i = x.atNode i ∧
      (evolveState paths hsol 0).edgeFrac i = x.edgeFrac i ∧
      (x.atNode i = true → (evolveState paths hsol 0).slot i = x.slot i) := by
  classical
  cases hxat : x.atNode i
  · have hfi : 0 < f i := (hsol.horizon_valid i).2 hxat
    have hk' : x.posIdx i + 0 < paths.len i := by
      have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
    have hdur : 0 < stageTravelTime paths x i 0 hk' := stageTravelTime_pos hx hk'
    have hy0 := hsol.init_y0 i hxat hfi
    have htr0 : inTransitAt paths x f hsol.horizon_valid sol 0 i 0 :=
      ⟨hfi, by simp [hxat, hy0, hdur]⟩
    have hex : ∃ k, inTransitAt paths x f hsol.horizon_valid sol 0 i k := ⟨0, htr0⟩
    have hk_eq : Classical.choose hex = 0 :=
      inTransitAt_inj hx hsol (Classical.choose_spec hex) htr0
    have hpos : (evolveState paths hsol 0).posIdx i = x.posIdx i := by
      simp [evolveState, hex, hk_eq]
    have hat : (evolveState paths hsol 0).atNode i = false := by
      simp [evolveState, hex]
    have hef : (evolveState paths hsol 0).edgeFrac i = x.edgeFrac i := by
      simp [evolveState, hex, hk_eq, hy0]
    exact ⟨hpos, hat, hef, fun h ↦ by cases h⟩
  · have hnone : ¬ ∃ k, inTransitAt paths x f hsol.horizon_valid sol 0 i k := by
      rintro ⟨k, hk, hlo, _⟩
      have hne : ¬ (k = 0 ∧ x.atNode i = false) := fun h ↦ by simp [hxat] at h
      simp only [hne, ↓reduceIte] at hlo
      linarith [hsol.y_nonneg i k hk]
    have hcomp0 : completedStages paths x f hsol.horizon_valid sol 0 i = 0 := by
      unfold completedStages
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro k _ ⟨hk, hle⟩
      have hk' : x.posIdx i + k < paths.len i := by
        have := (hsol.horizon_valid i).1; rw [remLen_def] at this; omega
      have hdur := stageTravelTime_pos hx hk'
      linarith [hsol.y_nonneg i k hk]
    have hpos : (evolveState paths hsol 0).posIdx i = x.posIdx i := by
      simp [evolveState, hnone, hcomp0]
    have hat : (evolveState paths hsol 0).atNode i = true := by
      simp [evolveState, hnone]
    have hef : (evolveState paths hsol 0).edgeFrac i = x.edgeFrac i := by
      simp [evolveState, hnone, (hx.atNode_spec i hxat).1]
    have hsl : (evolveState paths hsol 0).slot i = x.slot i := by
      simp [evolveState, hnone, hcomp0]
    exact ⟨hpos, hat, hef, fun _ ↦ hsl⟩

end Papers.arxiv_2105_03924
