module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jérôme Leroux, "State Complexity of
   Protocols With Leaders", arXiv:2109.15171, https://arxiv.org/abs/2109.15171. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_15171.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Section 4 Examples: Protocols With Small State Count

This module formalizes the two examples from Section 4 (`sec:complexity`, `main.tex:186-212`) of
Jérôme Leroux, *"State Complexity of Protocols With Leaders"* (`arXiv:2109.15171`):

* Example 1 (`example1Protocol`): a 2-state leaderless conservative protocol of exact
  interaction-width `n` stably computing the counting predicate `φ_{i ≥ n}`.
* Example 2 (`example2Protocol`): a 6-state conservative protocol of interaction-width at most `2`
  and `n` leaders stably computing `φ_{i ≥ n}`.

These concrete protocols also serve as intended-domain non-vacuity witnesses for `thm:main` and
`cor:main`.
-/

public section

namespace Papers.arxiv_2109_15171

/-! ### Example 1 (`main.tex:186-188`): 2-State Leaderless Conservative Protocol of Width `n` -/

/-- State set `{i, p}` of the 2-state leaderless protocol in Example 1 (`main.tex:186-188`). -/
inductive TwoState : Type
  | init : TwoState
  | acc : TwoState
  deriving DecidableEq, Repr

instance : Fintype TwoState where
  elems := {.init, .acc}
  complete x := by cases x <;> simp

/-- Cardinality of `TwoState` is `2`. -/
theorem card_twoState : Fintype.card TwoState = 2 := by
  decide

/-- The 2-state leaderless conservative protocol of Example 1 (`main.tex:186-188`) for threshold
`n`, where `α →* β` iff `∃ m, β + m • i = α + m • p ∧ (m = 0 ∨ |α| ≥ n)`. -/
@[expose]
noncomputable def example1Protocol (n : ℕ) : Protocol TwoState where
  rel α β :=
    ∃ m : ℕ, β + m • singleConfig TwoState.init = α + m • singleConfig TwoState.acc ∧
      (m = 0 ∨ n ≤ configSize α)
  rel_refl α := ⟨0, by simp, Or.inl rfl⟩
  rel_trans := by
    intro α β γ ⟨m₁, h₁, hc₁⟩ ⟨m₂, h₂, hc₂⟩
    have hsz : configSize α = configSize β := by
      have h := congr_arg configSize h₁
      simp only [configSize_add, configSize_smul, configSize_singleConfig, mul_one] at h
      omega
    refine ⟨m₁ + m₂, ?_, ?_⟩
    · funext x
      have hx₁ := congr_fun h₁ x
      have hx₂ := congr_fun h₂ x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx₁ hx₂ ⊢
      have hm1 : (m₁ + m₂) * singleConfig TwoState.init x =
          m₁ * singleConfig TwoState.init x + m₂ * singleConfig TwoState.init x := by ring
      have hm2 : (m₁ + m₂) * singleConfig TwoState.acc x =
          m₁ * singleConfig TwoState.acc x + m₂ * singleConfig TwoState.acc x := by ring
      omega
    · rcases hc₁ with rfl | hle
      · rcases hc₂ with rfl | hle₂
        · exact Or.inl rfl
        · exact Or.inr (hsz ▸ hle₂)
      · exact Or.inr hle
  rel_add := by
    rw [isAdditive_iff]
    intro α β ρ ⟨m, hm, hc⟩
    refine ⟨m, ?_, ?_⟩
    · funext x
      have hx := congr_fun hm x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx ⊢
      omega
    · rcases hc with rfl | hle
      · exact Or.inl rfl
      · exact Or.inr (le_trans hle (by rw [configSize_add]; exact Nat.le_add_right _ _))
  leader := 0
  initial := {TwoState.init}
  output
    | TwoState.init => Output.zero
    | TwoState.acc => Output.one

/-- Example 1 protocol is leaderless. -/
theorem example1Protocol_isLeaderless (n : ℕ) : (example1Protocol n).IsLeaderless := by
  rw [Protocol.isLeaderless_iff, Protocol.leaderCount_eq]
  exact configSize_zero

/-- Example 1 protocol is conservative. -/
theorem example1Protocol_isConservative (n : ℕ) : (example1Protocol n).IsConservative := by
  rw [Protocol.isConservative_iff]
  intro α β ⟨m, hm, _⟩
  have h := congr_arg configSize hm
  simp only [configSize_add, configSize_smul, configSize_singleConfig, mul_one] at h
  omega

/-- Helper: sum over `TwoState` expands to `init + acc`. -/
private theorem configSize_twoState (α : TwoState → ℕ) :
    configSize α = α TwoState.init + α TwoState.acc := by
  rw [configSize_eq_sum]
  have huniv : (Finset.univ : Finset TwoState) = {TwoState.init, TwoState.acc} := rfl
  rw [huniv, Finset.sum_pair (by decide)]

/-- Example 1 protocol stably computes `φ_{i ≥ n}` for every positive `n`. -/
theorem example1Protocol_stablyComputes {n : ℕ} (hn : 0 < n) :
    (example1Protocol n).StablyComputes
      (countingPredicate (example1Protocol n).initial TwoState.init (Set.mem_singleton _) n) := by
  rw [Protocol.stablyComputes_iff]
  intro ρ α hreach
  have hinit_sz : configSize (extendConfig (example1Protocol n).initial ρ) =
      ρ ⟨TwoState.init, rfl⟩ := by
    rw [configSize_twoState,
      extendConfig_of_mem ρ (show TwoState.init ∈ (example1Protocol n).initial from rfl),
      extendConfig_of_not_mem ρ (by decide : TwoState.acc ∉ ({TwoState.init} : Set TwoState))]
    omega
  have hα_sz : configSize α = ρ ⟨TwoState.init, rfl⟩ := by
    have hc := Protocol.isConservative_iff.mp (example1Protocol_isConservative n) _ _ hreach
    rw [show (example1Protocol n).leader = 0 from rfl, zero_add] at hc
    omega
  by_cases hlt : ρ ⟨TwoState.init, rfl⟩ < n
  · have hpred : countingPredicate (example1Protocol n).initial TwoState.init
        (Set.mem_singleton _) n ρ = false := countingPredicate_eq_false_iff.mpr hlt
    rw [hpred]
    refine ⟨α, (example1Protocol n).rel_refl α, isOutputStable_false_iff.mpr ?_⟩
    rw [isZeroStable_iff]
    intro β hαβ
    have h0β : (example1Protocol n).rel (extendConfig (example1Protocol n).initial ρ) β := by
      have h0α : (example1Protocol n).rel (extendConfig (example1Protocol n).initial ρ) α := by
        simpa [example1Protocol] using hreach
      exact (example1Protocol n).rel_trans h0α hαβ
    rcases h0β with ⟨m, hm, hc⟩
    have hm0 : m = 0 := hc.resolve_right (by omega)
    subst hm0
    have hβeq : β = extendConfig (example1Protocol n).initial ρ := by simpa using hm
    subst hβeq
    intro j hj
    rcases mem_configOutput_iff.mp hj with ⟨p, hp, rfl⟩
    cases p with
    | init => exact Set.mem_singleton _
    | acc =>
      rw [extendConfig_of_not_mem ρ
        (by decide : TwoState.acc ∉ ({TwoState.init} : Set TwoState))] at hp
      omega
  · push Not at hlt
    have hpred : countingPredicate (example1Protocol n).initial TwoState.init
        (Set.mem_singleton _) n ρ = true := countingPredicate_eq_true_iff.mpr hlt
    rw [hpred]
    let β : TwoState → ℕ := (ρ ⟨TwoState.init, rfl⟩) • singleConfig TwoState.acc
    refine ⟨β, ?_, isOutputStable_true_iff.mpr ?_⟩
    · refine ⟨α TwoState.init, ?_, Or.inr (by omega)⟩
      have hsumα : α TwoState.init + α TwoState.acc = ρ ⟨TwoState.init, rfl⟩ := by
        rw [← configSize_twoState, hα_sz]
      funext x
      cases x with
      | init =>
        simp [β, singleConfig_ne, singleConfig_self]
      | acc =>
        simp only [β, Pi.add_apply, Pi.smul_apply, smul_eq_mul, singleConfig_self,
          singleConfig_ne (by decide : TwoState.acc ≠ TwoState.init), mul_one, mul_zero, add_zero]
        omega
    · rw [isOneStable_iff]
      intro γ hβγ
      rcases hβγ with ⟨m, hm, _⟩
      have hm0 : m = 0 := by
        have hi := congr_fun hm TwoState.init
        simp [β, singleConfig_self, singleConfig_ne] at hi
        omega
      subst hm0
      have hγeq : γ = β := by simpa using hm
      subst hγeq
      ext j
      simp only [mem_configOutput_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨p, hp, rfl⟩
        cases p with
        | init =>
          simp [β, singleConfig_ne] at hp
        | acc => rfl
      · rintro rfl
        refine ⟨TwoState.acc, ?_, rfl⟩
        simp only [β, Pi.smul_apply, smul_eq_mul, singleConfig_self, mul_one]
        omega

/-- Example 1 protocol has exact interaction-width `n` for every positive `n`. -/
theorem example1Protocol_interactionWidth {n : ℕ} (hn : 0 < n) :
    (example1Protocol n).interactionWidth = (n : ℕ∞) := by
  have hle : (example1Protocol n).interactionWidth ≤ (n : ℕ∞) := by
    rw [Protocol.interactionWidth_eq, interactionWidth_le_iff, hasWidthBound_iff]
    intro α β ⟨m, hm, hc⟩
    induction m generalizing α with
    | zero =>
      have hαβ : α = β := by simpa using hm.symm
      subst hαβ
      exact ⟨[], by simp, ReachWord.refl α⟩
    | succ m ih =>
      have hge : n ≤ configSize α := hc.resolve_left (Nat.succ_ne_zero m)
      have hαi : 0 < α TwoState.init := by
        have hi := congr_fun hm TwoState.init
        simp [singleConfig_self, singleConfig_ne] at hi
        omega
      let α' : TwoState → ℕ := fun x ↦
        match x with
        | TwoState.init => α TwoState.init - 1
        | TwoState.acc => α TwoState.acc + 1
      have hα'i : α' TwoState.init = α TwoState.init - 1 := rfl
      have hα'a : α' TwoState.acc = α TwoState.acc + 1 := rfl
      have hsumα := configSize_twoState α
      have hrest_sz : n - 1 ≤ α' TwoState.init + α TwoState.acc := by omega
      let c₁ := min (n - 1) (α' TwoState.init)
      let c₂ := (n - 1) - c₁
      let ρ₀ : TwoState → ℕ := fun x ↦ match x with | TwoState.init => c₁ | TwoState.acc => c₂
      have hρ₀_sz : configSize ρ₀ = n - 1 := by
        rw [configSize_twoState]
        change c₁ + c₂ = n - 1
        omega
      let t : Transition TwoState :=
        ⟨ρ₀ + singleConfig TwoState.init, ρ₀ + singleConfig TwoState.acc⟩
      have ht_rel : (example1Protocol n).rel t.src t.tgt := by
        refine ⟨1, ?_, Or.inr ?_⟩
        · funext x
          simp only [t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul]
          omega
        · simp only [t, configSize_add, configSize_singleConfig, hρ₀_sz]
          omega
      have ht_width : t.width ≤ n := by
        rw [Transition.width_eq]
        simp only [t, configSize_add, configSize_singleConfig, hρ₀_sz]
        omega
      have hstep : Step t α α' := by
        rw [step_iff]
        refine ⟨fun x ↦ α x - t.src x, ?_, ?_⟩
        · funext x
          cases x with
          | init =>
            simp only [t, ρ₀, Pi.add_apply, singleConfig_self]
            omega
          | acc =>
            simp only [t, ρ₀, Pi.add_apply,
              singleConfig_ne (by decide : TwoState.acc ≠ TwoState.init)]
            omega
        · funext x
          cases x with
          | init =>
            simp only [t, ρ₀, Pi.add_apply, singleConfig_self,
              singleConfig_ne (by decide : TwoState.init ≠ TwoState.acc), hα'i]
            omega
          | acc =>
            simp only [t, ρ₀, Pi.add_apply, singleConfig_self,
              singleConfig_ne (by decide : TwoState.acc ≠ TwoState.init), hα'a]
            omega
      have hα'β : β + m • singleConfig TwoState.init = α' + m • singleConfig TwoState.acc := by
        funext x
        have hx := congr_fun hm x
        cases x with
        | init =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, singleConfig_self,
            singleConfig_ne (by decide : TwoState.init ≠ TwoState.acc), hα'i] at hx ⊢
          omega
        | acc =>
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, singleConfig_self,
            singleConfig_ne (by decide : TwoState.acc ≠ TwoState.init), hα'a] at hx ⊢
          omega
      have hszα' : n ≤ configSize α' := by
        have hsum₂ := configSize_twoState α'
        omega
      rcases ih α' hα'β (Or.inr hszα') with ⟨σ, hσ, hreach⟩
      refine ⟨t :: σ, ?_, reachWord_cons_iff.mpr ⟨α', hstep, hreach⟩⟩
      intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | htail
      · exact ⟨ht_rel, ht_width⟩
      · exact hσ t' htail
  apply le_antisymm hle
  by_contra hlt
  push Not at hlt
  have hbound : HasWidthBound (example1Protocol n).rel (n - 1) := by
    rw [← interactionWidth_le_iff]
    rw [Protocol.interactionWidth_eq] at hlt hle
    have hfin : HasFiniteWidth (example1Protocol n).rel :=
      hasFiniteWidth_iff.mpr ⟨n, interactionWidth_le_iff.mp hle⟩
    rw [← coe_finiteWidth hfin, Nat.cast_lt] at hlt
    rw [← coe_finiteWidth hfin, Nat.cast_le]
    omega
  let α₀ : TwoState → ℕ := n • singleConfig TwoState.init
  let β₀ : TwoState → ℕ := (n - 1) • singleConfig TwoState.init + singleConfig TwoState.acc
  have hrel0 : (example1Protocol n).rel α₀ β₀ := by
    refine ⟨1, ?_, Or.inr ?_⟩
    · funext x
      cases x with
      | init =>
        simp only [α₀, β₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          singleConfig_self, singleConfig_ne (by decide : TwoState.init ≠ TwoState.acc)]
        omega
      | acc =>
        simp [α₀, β₀, singleConfig_self, singleConfig_ne]
    · simp [α₀, configSize_smul]
  rcases hasWidthBound_iff.mp hbound α₀ β₀ hrel0 with ⟨σ, hσ, hreach⟩
  have hne : α₀ ≠ β₀ := by
    intro heq
    have ha := congr_fun heq TwoState.acc
    simp [α₀, β₀, singleConfig_self, singleConfig_ne] at ha
  have hsame : ∀ σ : List (Transition TwoState),
      (∀ t ∈ σ, (example1Protocol n).rel t.src t.tgt ∧ t.width ≤ n - 1) →
      ∀ α β, ReachWord σ α β → α = β := by
    intro σ hσ'
    induction σ with
    | nil =>
      intro α β hr
      exact reachWord_nil_iff.mp hr
    | cons t σ ih =>
      intro α β hr
      rw [reachWord_cons_iff] at hr
      rcases hr with ⟨γ, hstep, hrest⟩
      rcases step_iff.mp hstep with ⟨ρ, rfl, rfl⟩
      rcases (hσ' t (List.mem_cons_self ..)).1 with ⟨m, hm, hcm⟩
      have hw : t.width ≤ n - 1 := (hσ' t (List.mem_cons_self ..)).2
      rw [Transition.width_eq] at hw
      have hsrc_lt : configSize t.src < n := by
        have := le_trans (le_max_left (configSize t.src) (configSize t.tgt)) hw
        omega
      have hm0 : m = 0 := hcm.resolve_right (by omega)
      subst hm0
      have ht_eq : t.tgt = t.src := by simpa using hm
      rw [ht_eq] at hrest
      exact ih (fun t' ht' ↦ hσ' t' (List.mem_cons_of_mem _ ht')) _ _ hrest
  exact hne (hsame σ hσ α₀ β₀ hreach)

/-! ### Example 2 (`main.tex:191-212`): 6-State Conservative Protocol of Width `≤ 2` -/

/-- State set `{i, ī, p, p̄, q, q̄}` of the 6-state protocol in Example 2 (`main.tex:191-212`). -/
inductive SixState : Type
  | i : SixState
  | iBar : SixState
  | p : SixState
  | pBar : SixState
  | q : SixState
  | qBar : SixState
  deriving DecidableEq, Repr

instance : Fintype SixState where
  elems := {.i, .iBar, .p, .pBar, .q, .qBar}
  complete x := by cases x <;> simp

/-- Cardinality of `SixState` is `6`. -/
theorem card_sixState : Fintype.card SixState = 6 := by
  decide

/-- The 7 transitions of Example 2 (`main.tex:192-210`). -/
private noncomputable def ex2Transitions : List (Transition SixState) :=
  [ ⟨singleConfig .i + singleConfig .iBar, singleConfig .p + singleConfig .q⟩,
    ⟨singleConfig .pBar + singleConfig .i, singleConfig .p + singleConfig .i⟩,
    ⟨singleConfig .p + singleConfig .iBar, singleConfig .pBar + singleConfig .iBar⟩,
    ⟨singleConfig .qBar + singleConfig .i, singleConfig .q + singleConfig .i⟩,
    ⟨singleConfig .q + singleConfig .iBar, singleConfig .qBar + singleConfig .iBar⟩,
    ⟨singleConfig .p + singleConfig .qBar, singleConfig .p + singleConfig .q⟩,
    ⟨singleConfig .q + singleConfig .pBar, singleConfig .q + singleConfig .p⟩ ]

/-- The Petri net `T` of Example 2 (`main.tex:192-210`). -/
noncomputable def example2Net : PetriNet SixState where
  transitions := {t | t ∈ ex2Transitions}
  finite := List.finite_toSet ex2Transitions

/-- The 6-state conservative protocol of Example 2 (`main.tex:191-212`) with `n` leaders in
`ī` and interaction-width at most `2`. -/
@[expose]
noncomputable def example2Protocol (n : ℕ) : Protocol SixState where
  rel := example2Net.Reachable
  rel_refl := example2Net.reachable_refl
  rel_trans h₁ h₂ := example2Net.reachable_trans h₁ h₂
  rel_add := example2Net.reachable_isAdditive
  leader := n • singleConfig SixState.iBar
  initial := {SixState.i}
  output
    | SixState.i => Output.one
    | SixState.p => Output.one
    | SixState.q => Output.one
    | SixState.iBar => Output.zero
    | SixState.pBar => Output.zero
    | SixState.qBar => Output.zero

/-- Number of leaders in Example 2 protocol is `n`. -/
theorem example2Protocol_leaderCount (n : ℕ) : (example2Protocol n).leaderCount = n := by
  rw [Protocol.leaderCount_eq]
  simp [example2Protocol, configSize_smul]

/-- Every transition in `example2Net` has interaction-width `2` and preserves agent count. -/
private theorem ex2_transition_props {t : Transition SixState} (ht : t ∈ example2Net.transitions) :
    t.width ≤ 2 ∧ configSize t.src = configSize t.tgt := by
  change t ∈ ex2Transitions at ht
  simp only [ex2Transitions, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Transition.width_eq]

/-- Example 2 protocol is conservative. -/
theorem example2Protocol_isConservative (n : ℕ) : (example2Protocol n).IsConservative := by
  rw [Protocol.isConservative_iff]
  intro α β hreach
  rcases PetriNet.reachable_iff.mp hreach with ⟨σ, hσ, hrun⟩
  clear hreach
  induction σ generalizing α with
  | nil =>
    rw [reachWord_nil_iff] at hrun
    rw [hrun]
  | cons t σ ih =>
    rw [reachWord_cons_iff] at hrun
    rcases hrun with ⟨γ, hstep, hrest⟩
    rcases step_iff.mp hstep with ⟨ρ, rfl, rfl⟩
    have hcons := (ex2_transition_props (hσ t (List.mem_cons_self ..))).2
    have h1 : configSize (t.src + ρ) = configSize (t.tgt + ρ) := by
      simp [hcons]
    exact h1.trans (ih (t.tgt + ρ) (fun t' ht' ↦ hσ t' (List.mem_cons_of_mem _ ht')) hrest)

/-- Example 2 protocol has interaction-width at most `2`. -/
theorem example2Protocol_width_le_two (n : ℕ) :
    (example2Protocol n).interactionWidth ≤ 2 := by
  rw [Protocol.interactionWidth_eq, show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) by rfl, interactionWidth_le_iff]
  exact example2Net.reachable_hasWidthBound fun t ht ↦ (ex2_transition_props ht).1

/-- Evaluation helper for `singleConfig` on `SixState`. -/
private theorem singleConfig_sixState (a b : SixState) :
    singleConfig a b = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst h; simp
  · simp [h]

/-- Single-step invariants of `example2Net`: balance `ī - i` is preserved, and `ī < n` implies
either `ī > 0` or `p > 0 ∧ q > 0`. -/
private theorem ex2_step_invariants {n : ℕ} {t : Transition SixState}
    (ht : t ∈ example2Net.transitions) {α β : SixState → ℕ} (hstep : Step t α β) :
    ((β .iBar : ℤ) - (β .i : ℤ) = (α .iBar : ℤ) - (α .i : ℤ)) ∧
    ((α .iBar < n → 0 < α .iBar ∨ (0 < α .p ∧ 0 < α .q)) →
      β .iBar < n → 0 < β .iBar ∨ (0 < β .p ∧ 0 < β .q)) := by
  rcases step_iff.mp hstep with ⟨ρ, rfl, rfl⟩
  change t ∈ ex2Transitions at ht
  simp only [ex2Transitions, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Pi.add_apply, singleConfig_sixState, reduceCtorEq, ↓reduceIte]
      exact ⟨by first | trivial | omega, fun h1 h2 ↦ by omega⟩

/-- Fire a single transition from `ex2Transitions` in `example2Net`. -/
private theorem ex2_fire_mem {t : Transition SixState} (ht : t ∈ ex2Transitions)
    {α β : SixState → ℕ} (hstep : Step t α β) :
    example2Net.Reachable α β :=
  PetriNet.reachable_iff.mpr ⟨[t], by simp [example2Net, ht], ReachWord.single hstep⟩

/-- Helper: fire a 2-agent transition `(a + c, b + c)` with catalyst `c` `k` times. -/
private theorem ex2_catalytic_loop {a b c : SixState} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ht : (⟨singleConfig a + singleConfig c, singleConfig b + singleConfig c⟩ :
      Transition SixState) ∈ ex2Transitions) :
    ∀ (k : ℕ) (α : SixState → ℕ), k ≤ α a → 0 < α c →
      ∃ β : SixState → ℕ, example2Net.Reachable α β ∧
        β a = α a - k ∧ β b = α b + k ∧ ∀ x, x ≠ a → x ≠ b → β x = α x := by
  intro k
  induction k with
  | zero =>
    intro α _ _
    exact ⟨α, example2Net.reachable_refl α, by omega, by omega, fun _ _ _ ↦ rfl⟩
  | succ k ih =>
    intro α hka hc
    let t : Transition SixState :=
      ⟨singleConfig a + singleConfig c, singleConfig b + singleConfig c⟩
    have hle : t.src ≤ α := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [t, singleConfig_self, singleConfig_ne hac]; omega
      · by_cases hxc : x = c
        · subst hxc; simp [t, singleConfig_self, singleConfig_ne (Ne.symm hac)]; omega
        · simp [t, singleConfig_ne hxa, singleConfig_ne hxc]
    let α₁ : SixState → ℕ := fun x ↦ α x - t.src x + t.tgt x
    have hstep : Step t α α₁ := step_of_src_le hle
    have hα₁a : α₁ a = α a - 1 := by
      simp [α₁, t, singleConfig_self, singleConfig_ne hac, singleConfig_ne hab]
    have hα₁b : α₁ b = α b + 1 := by
      simp only [α₁, t, Pi.add_apply, singleConfig_self, singleConfig_ne (Ne.symm hab),
        singleConfig_ne hbc]
      omega
    have hα₁c : α₁ c = α c := by
      simp only [α₁, t, Pi.add_apply, singleConfig_self, singleConfig_ne (Ne.symm hac),
        singleConfig_ne (Ne.symm hbc)]
      omega
    have hα₁other : ∀ x, x ≠ a → x ≠ b → α₁ x = α x := by
      intro x hxa hxb
      by_cases hxc : x = c
      · subst hxc; exact hα₁c
      · simp [α₁, t, singleConfig_ne hxa, singleConfig_ne hxb, singleConfig_ne hxc]
    rcases ih α₁ (by omega) (by omega) with ⟨β, hreach, hβa, hβb, hβother⟩
    refine ⟨β, example2Net.reachable_trans (ex2_fire_mem ht hstep) hreach, ?_, ?_, ?_⟩
    · omega
    · omega
    · intro x hxa hxb
      rw [hβother x hxa hxb, hα₁other x hxa hxb]

/-- Helper: fire `tInit = (i + ī, p + q)` `k` times when `k ≤ min (α i) (α ī)`. -/
private theorem ex2_init_loop :
    ∀ (k : ℕ) (α : SixState → ℕ), k ≤ α .i → k ≤ α .iBar →
      ∃ β : SixState → ℕ, example2Net.Reachable α β ∧
        β .i = α .i - k ∧ β .iBar = α .iBar - k := by
  intro k
  induction k with
  | zero =>
    intro α _ _
    exact ⟨α, example2Net.reachable_refl α, by omega, by omega⟩
  | succ k ih =>
    intro α hi hiBar
    let t : Transition SixState :=
      ⟨singleConfig .i + singleConfig .iBar, singleConfig .p + singleConfig .q⟩
    have ht : t ∈ ex2Transitions := List.mem_cons_self ..
    have hle : t.src ≤ α := by
      intro x
      cases x <;> simp [t] <;> omega
    let α₁ : SixState → ℕ := fun x ↦ α x - t.src x + t.tgt x
    have hstep : Step t α α₁ := step_of_src_le hle
    have hα₁i : α₁ .i = α .i - 1 := by
      simp [α₁, t]
    have hα₁iBar : α₁ .iBar = α .iBar - 1 := by
      simp [α₁, t]
    rcases ih α₁ (by omega) (by omega) with ⟨β, hreach, hβi, hβiBar⟩
    exact ⟨β, example2Net.reachable_trans (ex2_fire_mem ht hstep) hreach, by omega, by omega⟩

/-- Helper: if `β i = β p = β q = 0`, then `β` is `0`-output stable in Example 2. -/
private theorem ex2_zeroStable_of_vanish {n : ℕ} {β : SixState → ℕ}
    (hi : β .i = 0) (hp : β .p = 0) (hq : β .q = 0) :
    IsZeroStable (example2Protocol n).rel (example2Protocol n).output β := by
  have hdead : ∀ γ, example2Net.Reachable β γ → γ = β := by
    intro γ hreach
    rcases PetriNet.reachable_iff.mp hreach with ⟨σ, hσ, hrun⟩
    cases σ with
    | nil => exact (reachWord_nil_iff.mp hrun).symm
    | cons t σ =>
      rw [reachWord_cons_iff] at hrun
      rcases hrun with ⟨_, hstep, _⟩
      have hle := hstep.src_le
      have ht := hσ t (List.mem_cons_self ..)
      change t ∈ ex2Transitions at ht
      simp only [ex2Transitions, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have := hle .i; simp [hi] at this
      · have := hle .i; simp [hi] at this
      · have := hle .p; simp [hp] at this
      · have := hle .i; simp [hi] at this
      · have := hle .q; simp [hq] at this
      · have := hle .p; simp [hp] at this
      · have := hle .q; simp [hq] at this
  rw [isZeroStable_iff]
  intro γ hβγ
  rw [hdead γ hβγ]
  intro j hj
  rcases mem_configOutput_iff.mp hj with ⟨s, hs, rfl⟩
  cases s with
  | i => omega
  | p => omega
  | q => omega
  | iBar => exact Set.mem_singleton _
  | pBar => exact Set.mem_singleton _
  | qBar => exact Set.mem_singleton _

/-- Helper: if `β ī = β p̄ = β q̄ = 0` and `0 < |β|`, then `β` is `1`-output stable. -/
private theorem ex2_oneStable_of_vanish {n : ℕ} {β : SixState → ℕ}
    (hiBar : β .iBar = 0) (hpBar : β .pBar = 0) (hqBar : β .qBar = 0)
    (hpos : 0 < configSize β) :
    IsOneStable (example2Protocol n).rel (example2Protocol n).output β := by
  have hinv : ∀ γ, example2Net.Reachable β γ →
      γ .iBar = 0 ∧ γ .pBar = 0 ∧ γ .qBar = 0 := by
    intro γ hreach
    rcases PetriNet.reachable_iff.mp hreach with ⟨σ, hσ, hrun⟩
    have hstep_inv : ∀ {t : Transition SixState}, t ∈ example2Net.transitions →
        ∀ {μ ν : SixState → ℕ}, Step t μ ν →
        (μ .iBar = 0 ∧ μ .pBar = 0 ∧ μ .qBar = 0) →
        (ν .iBar = 0 ∧ ν .pBar = 0 ∧ ν .qBar = 0) := by
      intro t ht μ ν hstep ⟨h1, h2, h3⟩
      rcases step_iff.mp hstep with ⟨ρ, hμ, hν⟩
      change t ∈ ex2Transitions at ht
      simp only [ex2Transitions, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (have hi' := congr_fun hμ .iBar; have hp' := congr_fun hμ .pBar
         have hq' := congr_fun hμ .qBar; have hi'' := congr_fun hν .iBar
         have hp'' := congr_fun hν .pBar; have hq'' := congr_fun hν .qBar
         simp [h1, h2, h3] at hi' hp' hq' hi'' hp'' hq''
         omega)
    clear hpos hreach
    induction σ generalizing β with
    | nil =>
      rw [reachWord_nil_iff] at hrun
      subst hrun
      exact ⟨hiBar, hpBar, hqBar⟩
    | cons t σ ih =>
      rw [reachWord_cons_iff] at hrun
      rcases hrun with ⟨μ, hstep, hrest⟩
      rcases hstep_inv (hσ t (List.mem_cons_self ..)) hstep ⟨hiBar, hpBar, hqBar⟩ with ⟨h1, h2, h3⟩
      exact ih h1 h2 h3 (fun t' ht' ↦ hσ t' (List.mem_cons_of_mem _ ht')) hrest
  rw [isOneStable_iff]
  intro γ hβγ
  rcases hinv γ hβγ with ⟨h1, h2, h3⟩
  have hsz : 0 < configSize γ := by
    rw [← Protocol.isConservative_iff.mp (example2Protocol_isConservative n) β γ hβγ]
    exact hpos
  ext j
  simp only [mem_configOutput_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    cases s with
    | i | p | q => rfl
    | iBar | pBar | qBar => omega
  · rintro rfl
    by_contra hnone
    push Not at hnone
    have hzero : ∀ s : SixState, γ s = 0 := by
      intro s
      cases s with
      | i => exact Nat.eq_zero_of_not_pos fun h ↦ hnone .i h rfl
      | p => exact Nat.eq_zero_of_not_pos fun h ↦ hnone .p h rfl
      | q => exact Nat.eq_zero_of_not_pos fun h ↦ hnone .q h rfl
      | iBar => exact h1
      | pBar => exact h2
      | qBar => exact h3
    have hsz0 : configSize γ = 0 := by simp [configSize_eq_sum, hzero]
    omega

/-- Example 2 protocol stably computes `φ_{i ≥ n}` for every positive `n`. -/
theorem example2Protocol_stablyComputes {n : ℕ} (hn : 0 < n) :
    (example2Protocol n).StablyComputes
      (countingPredicate (example2Protocol n).initial SixState.i (Set.mem_singleton _) n) := by
  rw [Protocol.stablyComputes_iff]
  intro ρ α hreach
  let α₀ : SixState → ℕ :=
    (example2Protocol n).leader + extendConfig (example2Protocol n).initial ρ
  have hα₀_i : α₀ .i = ρ ⟨SixState.i, rfl⟩ := by
    have h1 : extendConfig (example2Protocol n).initial ρ SixState.i = ρ ⟨SixState.i, rfl⟩ :=
      extendConfig_of_mem ρ (show SixState.i ∈ (example2Protocol n).initial from rfl)
    change (example2Protocol n).leader SixState.i +
      extendConfig (example2Protocol n).initial ρ SixState.i = ρ ⟨SixState.i, rfl⟩
    rw [h1, show (example2Protocol n).leader = n • singleConfig SixState.iBar from rfl]
    simp
  have hα₀_iBar : α₀ .iBar = n := by
    have h1 : extendConfig (example2Protocol n).initial ρ SixState.iBar = 0 :=
      extendConfig_of_not_mem ρ (by decide : SixState.iBar ∉ ({SixState.i} : Set SixState))
    change (example2Protocol n).leader SixState.iBar +
      extendConfig (example2Protocol n).initial ρ SixState.iBar = n
    rw [h1, show (example2Protocol n).leader = n • singleConfig SixState.iBar from rfl]
    simp
  have hα₀_sz : 0 < configSize α₀ := by
    have := le_configSize α₀ .iBar
    omega
  -- First fire `tInit` `min (α i) (α ī)` times to reach `α₁` with `α₁ i = 0 ∨ α₁ ī = 0`.
  rcases ex2_init_loop (min (α .i) (α .iBar)) α (min_le_left _ _) (min_le_right _ _) with
    ⟨α₁, hαα₁, hα₁i, hα₁iBar⟩
  have hα₀α₁ : example2Net.Reachable α₀ α₁ := example2Net.reachable_trans hreach hαα₁
  -- Propagate the two invariants from `α₀` to `α₁`.
  have hinv_reach : ∀ {μ ν : SixState → ℕ}, example2Net.Reachable μ ν →
      ((ν .iBar : ℤ) - (ν .i : ℤ) = (μ .iBar : ℤ) - (μ .i : ℤ)) ∧
      ((μ .iBar < n → 0 < μ .iBar ∨ (0 < μ .p ∧ 0 < μ .q)) →
        ν .iBar < n → 0 < ν .iBar ∨ (0 < ν .p ∧ 0 < ν .q)) := by
    intro μ ν hμν
    rcases PetriNet.reachable_iff.mp hμν with ⟨σ, hσ, hrun⟩
    clear hμν
    induction σ generalizing μ with
    | nil =>
      rw [reachWord_nil_iff] at hrun
      subst hrun
      exact ⟨rfl, id⟩
    | cons t σ ih =>
      rw [reachWord_cons_iff] at hrun
      rcases hrun with ⟨δ, hstep, hrest⟩
      have h1 := ex2_step_invariants (n := n) (hσ t (List.mem_cons_self ..)) hstep
      have h2 := ih (fun t' ht' ↦ hσ t' (List.mem_cons_of_mem _ ht')) hrest
      exact ⟨h2.1.trans h1.1, fun hμ ↦ h2.2 (h1.2 hμ)⟩
  have hinv₁ := hinv_reach hα₀α₁
  have hbal : (α₁ .iBar : ℤ) - (α₁ .i : ℤ) = (n : ℤ) - (ρ ⟨SixState.i, rfl⟩ : ℤ) := by
    rw [hinv₁.1, hα₀_iBar, hα₀_i]
  have hzero_or : α₁ .i = 0 ∨ α₁ .iBar = 0 := by omega
  have hsz₁ : 0 < configSize α₁ := by
    rw [← Protocol.isConservative_iff.mp (example2Protocol_isConservative n) α₀ α₁ hα₀α₁]
    exact hα₀_sz
  by_cases hlt : ρ ⟨SixState.i, rfl⟩ < n
  · -- Case 1: `ρ(i) < n`, so `α₁(ī) > 0` and `α₁(i) = 0`.
    have hpred : countingPredicate (example2Protocol n).initial SixState.i
        (Set.mem_singleton _) n ρ = false := countingPredicate_eq_false_iff.mpr hlt
    rw [hpred]
    have hiBar_pos : 0 < α₁ .iBar := by omega
    have hi_zero : α₁ .i = 0 := by omega
    have ht_pBar : (⟨singleConfig .p + singleConfig .iBar,
        singleConfig .pBar + singleConfig .iBar⟩ : Transition SixState) ∈ ex2Transitions := by
      simp [ex2Transitions]
    have ht_qBar : (⟨singleConfig .q + singleConfig .iBar,
        singleConfig .qBar + singleConfig .iBar⟩ : Transition SixState) ∈ ex2Transitions := by
      simp [ex2Transitions]
    rcases ex2_catalytic_loop (by decide) (by decide) (by decide) ht_pBar (α₁ .p) α₁ (le_refl _)
      hiBar_pos with ⟨α₂, h₁₂, h₂p, _, h₂other⟩
    have h₂iBar : 0 < α₂ .iBar := by rw [h₂other .iBar (by decide) (by decide)]; exact hiBar_pos
    have h₂i : α₂ .i = 0 := by rw [h₂other .i (by decide) (by decide)]; exact hi_zero
    rcases ex2_catalytic_loop (by decide) (by decide) (by decide) ht_qBar (α₂ .q) α₂ (le_refl _)
      h₂iBar with ⟨β, h₂β, hβq, _, hβother⟩
    refine ⟨β, example2Net.reachable_trans hαα₁ (example2Net.reachable_trans h₁₂ h₂β),
      isOutputStable_false_iff.mpr ?_⟩
    apply ex2_zeroStable_of_vanish
    · rw [hβother .i (by decide) (by decide)]; exact h₂i
    · rw [hβother .p (by decide) (by decide)]; omega
    · omega
  · -- Cases 2 & 3: `ρ(i) ≥ n`, so `α₁(ī) = 0`.
    push Not at hlt
    have hpred : countingPredicate (example2Protocol n).initial SixState.i
        (Set.mem_singleton _) n ρ = true := countingPredicate_eq_true_iff.mpr hlt
    rw [hpred]
    have hiBar_zero : α₁ .iBar = 0 := by omega
    by_cases hi_pos : 0 < α₁ .i
    · -- Case 2: `α₁(i) > 0`, use `i` as catalyst via `t_p` and `t_q`.
      have ht_p : (⟨singleConfig .pBar + singleConfig .i,
          singleConfig .p + singleConfig .i⟩ : Transition SixState) ∈ ex2Transitions := by
        simp [ex2Transitions]
      have ht_q : (⟨singleConfig .qBar + singleConfig .i,
          singleConfig .q + singleConfig .i⟩ : Transition SixState) ∈ ex2Transitions := by
        simp [ex2Transitions]
      rcases ex2_catalytic_loop (by decide) (by decide) (by decide) ht_p (α₁ .pBar) α₁ (le_refl _)
        hi_pos with ⟨α₂, h₁₂, h₂pBar, _, h₂other⟩
      have h₂i : 0 < α₂ .i := by rw [h₂other .i (by decide) (by decide)]; exact hi_pos
      have h₂iBar : α₂ .iBar = 0 := by rw [h₂other .iBar (by decide) (by decide)]; exact hiBar_zero
      rcases ex2_catalytic_loop (by decide) (by decide) (by decide) ht_q (α₂ .qBar) α₂ (le_refl _)
        h₂i with ⟨β, h₂β, hβqBar, _, hβother⟩
      have h₁β : example2Net.Reachable α₁ β := example2Net.reachable_trans h₁₂ h₂β
      refine ⟨β, example2Net.reachable_trans hαα₁ h₁β, isOutputStable_true_iff.mpr ?_⟩
      apply ex2_oneStable_of_vanish
      · rw [hβother .iBar (by decide) (by decide)]; exact h₂iBar
      · rw [hβother .pBar (by decide) (by decide)]; omega
      · omega
      · rw [← Protocol.isConservative_iff.mp (example2Protocol_isConservative n) α₁ β h₁β]
        exact hsz₁
    · -- Case 3: `α₁(i) = 0` and `α₁(ī) = 0`, so invariant yields `0 < α₁ p` and `0 < α₁ q`.
      have hpq : 0 < α₁ .p ∧ 0 < α₁ .q := by
        have h := hinv₁.2 (fun hlt₀ ↦ by omega) (by omega)
        exact h.resolve_left (by omega)
      have ht_pBarQ : (⟨singleConfig .pBar + singleConfig .q,
          singleConfig .p + singleConfig .q⟩ : Transition SixState) ∈ ex2Transitions := by
        have : (⟨singleConfig .pBar + singleConfig .q, singleConfig .p + singleConfig .q⟩ :
            Transition SixState) =
            ⟨singleConfig .q + singleConfig .pBar, singleConfig .q + singleConfig .p⟩ := by
          ext s <;> simp [add_comm]
        rw [this]
        simp [ex2Transitions]
      have ht_qBarP : (⟨singleConfig .qBar + singleConfig .p,
          singleConfig .q + singleConfig .p⟩ : Transition SixState) ∈ ex2Transitions := by
        have : (⟨singleConfig .qBar + singleConfig .p, singleConfig .q + singleConfig .p⟩ :
            Transition SixState) =
            ⟨singleConfig .p + singleConfig .qBar, singleConfig .p + singleConfig .q⟩ := by
          ext s <;> simp [add_comm]
        rw [this]
        simp [ex2Transitions]
      rcases ex2_catalytic_loop (by decide) (by decide) (by decide) ht_pBarQ (α₁ .pBar) α₁
        (le_refl _) hpq.2 with ⟨α₂, h₁₂, h₂pBar, h₂p, h₂other⟩
      have h₂iBar : α₂ .iBar = 0 := by rw [h₂other .iBar (by decide) (by decide)]; exact hiBar_zero
      have h₂p_pos : 0 < α₂ .p := by omega
      rcases ex2_catalytic_loop (by decide) (by decide) (by decide) ht_qBarP (α₂ .qBar) α₂
        (le_refl _) h₂p_pos with ⟨β, h₂β, hβqBar, _, hβother⟩
      have h₁β : example2Net.Reachable α₁ β := example2Net.reachable_trans h₁₂ h₂β
      refine ⟨β, example2Net.reachable_trans hαα₁ h₁β, isOutputStable_true_iff.mpr ?_⟩
      apply ex2_oneStable_of_vanish
      · rw [hβother .iBar (by decide) (by decide)]; exact h₂iBar
      · rw [hβother .pBar (by decide) (by decide)]; omega
      · omega
      · rw [← Protocol.isConservative_iff.mp (example2Protocol_isConservative n) α₁ β h₁β]
        exact hsz₁

end Papers.arxiv_2109_15171
