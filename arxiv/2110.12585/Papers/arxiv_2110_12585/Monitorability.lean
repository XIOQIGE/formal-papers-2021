module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angelo Ferrando and Rafael C. Cardoso, "Towards Partial Monitoring: It is Always too Soon to
Give Up", arXiv:2110.12585 (v1), https://arxiv.org/abs/2110.12585 (EPTCS 348, 2021, pp. 38-53,
DOI: 10.4204/EPTCS.348.3). Original paper copyright (c) 2021 Angelo Ferrando and Rafael C.
Cardoso, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Logic.Temporal.Monitorability

/-!
# Monitorability Hierarchy and Moore-Machine Partial Monitoring

This module establishes the general monitorability and partial-monitoring results from Sections 2–4
of Ferrando and Cardoso (`arXiv:2110.12585v1`), connecting single-event LTL properties, standard
three-valued monitors, Pnueli–Zaks monitorability classes, four-valued partial monitors,
Bauer–Leucker–Schallhart Moore-machine synthesis, computable backward-reachability partial-monitor
conversion, and actual operation-count bounds.

## Main declarations

- `Papers.arxiv_2110_12585.Formula.standardEventMonitor`,
  `Papers.arxiv_2110_12585.Formula.partialEventMonitor`: standard three-valued and four-valued
  partial monitors for single-event LTL formulas `φ : LTL.Formula α`.
- `Papers.arxiv_2110_12585.Formula.mooreEventMonitor`,
  `Papers.arxiv_2110_12585.Formula.partialMooreEventMonitor`: synthesized finite-state
  three-valued and four-valued Moore machines for single-event LTL formulas, with exactness
  theorems (`mooreEventMonitor_output_eval`, `partialMooreEventMonitor_output_eval`).
- `Papers.arxiv_2110_12585.monitorability_hierarchy`: full inclusion and partition summary for
  `Safe`, `CoSafe`, `∀_PZ`, `∃_PZ`, and `NonMonitorable`.
- `Papers.arxiv_2110_12585.exists_strict_hierarchy_witnesses`: concrete LTL formulas on a
  two-letter alphabet proving strictness of `Safe ⊂ ∀_PZ`, `CoSafe ⊂ ∀_PZ`, `∀_PZ ⊂ ∃_PZ`,
  `Safe ∩ CoSafe ≠ ∅`, `Safe \ CoSafe ≠ ∅`, `CoSafe \ Safe ≠ ∅`, and `NonMonitorable ≠ ∅`.
- `Papers.arxiv_2110_12585.Formula.partialMooreEventMonitor_computable_eq`,
  `Papers.arxiv_2110_12585.Formula.mooreEventMonitor_backwardReach_steps_le`: computable
  backward-reachability synthesis of `Formula.partialMooreEventMonitor φ` and actual
  operation-count bound bounded doubly exponentially in `φ.size` and `Fintype.card α`.

## Source correspondence

- `fmas-monitorability.tex`, Section 2 (`\label{sec:preliminaries}`), Definition 1
  (`\label{rv-def}`), Figure 1 (`\label{fsm-steps-fig}`):
  `Formula.standardEventMonitor`, `Formula.mooreEventMonitor`,
  `Formula.mooreEventMonitor_output_eval`.
- `fmas-monitorability.tex`, Section 3 (`\label{sec:monitorability}`), Definitions 2–6
  (`\label{def:monitorable}`, `\label{def:existentially-monitorable}`,
  `\label{def:universally-monitorable}`, `\label{def:safety}`, `\label{def:cosafety}`),
  Figure 5 (`\label{fig:hierarchy}`):
  `monitorability_hierarchy`, `exists_strict_hierarchy_witnesses`.
- `fmas-monitorability.tex`, Section 4 (`\label{sec:partial-monitoring}`), Definition 7
  (`\label{rv-def-partial}`), reachability post-processing and complexity discussion:
  `Formula.partialEventMonitor`, `Formula.partialMooreEventMonitor`,
  `Formula.partialMooreEventMonitor_output_eval`,
  `Formula.partialMooreEventMonitor_computable_eq`,
  `Formula.mooreEventMonitor_backwardReach_steps_le`.
-/

@[expose] public section

namespace Papers.arxiv_2110_12585

open LTL

universe u

section EventMonitors

variable {α : Type u}

/-- Standard three-valued monitor `Mon_φ : α* → 𝔹₃` for a single-event LTL formula `φ`. -/
noncomputable def Formula.standardEventMonitor (φ : Formula α) : List α → MonitorVerdict3 :=
  standardMonitor (Formula.eventLanguage φ)

/-- Definitional unfolding of `Papers.arxiv_2110_12585.Formula.standardEventMonitor`. -/
lemma Formula.standardEventMonitor_def (φ : Formula α) (σ : List α) :
    Formula.standardEventMonitor φ σ = standardMonitor (Formula.eventLanguage φ) σ := rfl

/-- Four-valued partial monitor `Mon_φ : α* → 𝔹₄` for a single-event LTL formula `φ`. -/
noncomputable def Formula.partialEventMonitor (φ : Formula α) : List α → MonitorVerdict4 :=
  partialMonitor (Formula.eventLanguage φ)

/-- Definitional unfolding of `Papers.arxiv_2110_12585.Formula.partialEventMonitor`. -/
lemma Formula.partialEventMonitor_def (φ : Formula α) (σ : List α) :
    Formula.partialEventMonitor φ σ = partialMonitor (Formula.eventLanguage φ) σ := rfl

/-- Synthesized finite-state three-valued Moore machine for a single-event LTL formula `φ`. -/
noncomputable def Formula.mooreEventMonitor [DecidableEq α] (φ : Formula α) :
    TauCeti.DFAO α (Set (Formula.TableauState φ) × Set (Formula.TableauState φ.neg))
      MonitorVerdict3 :=
  φ.mooreMonitor Eq

/-- Definitional unfolding of `Papers.arxiv_2110_12585.Formula.mooreEventMonitor`. -/
lemma Formula.mooreEventMonitor_def [DecidableEq α] (φ : Formula α) :
    Formula.mooreEventMonitor φ = φ.mooreMonitor Eq := rfl

/-- Synthesized finite-state four-valued partial Moore machine for a single-event LTL formula `φ`
obtained via reachability post-processing on `Formula.mooreEventMonitor φ`. -/
noncomputable def Formula.partialMooreEventMonitor [DecidableEq α] (φ : Formula α) :
    TauCeti.DFAO α (Set (Formula.TableauState φ) × Set (Formula.TableauState φ.neg))
      MonitorVerdict4 :=
  φ.partialMooreMonitor Eq

/-- Definitional unfolding of `Papers.arxiv_2110_12585.Formula.partialMooreEventMonitor`. -/
lemma Formula.partialMooreEventMonitor_def [DecidableEq α] (φ : Formula α) :
    Formula.partialMooreEventMonitor φ = φ.partialMooreMonitor Eq := rfl

/-- Exact correctness of the synthesized three-valued Moore machine for single-event LTL. -/
theorem Formula.mooreEventMonitor_output_eval [DecidableEq α] (φ : Formula α) (σ : List α) :
    (Formula.mooreEventMonitor φ).output ((Formula.mooreEventMonitor φ).eval σ) =
      Formula.standardEventMonitor φ σ :=
  φ.mooreMonitor_output_eval Eq σ

/-- Exact correctness of the synthesized four-valued partial Moore machine for single-event LTL. -/
theorem Formula.partialMooreEventMonitor_output_eval [DecidableEq α] (φ : Formula α) (σ : List α) :
    (Formula.partialMooreEventMonitor φ).output ((Formula.partialMooreEventMonitor φ).eval σ) =
      Formula.partialEventMonitor φ σ :=
  φ.partialMooreMonitor_output_eval Eq σ

end EventMonitors

/-! ### Monitorability hierarchy and strict separation -/

section Hierarchy

variable {α : Type u}

/-- Summary of the Pnueli–Zaks monitorability hierarchy:
`Safe ⊆ ∀_PZ`, `CoSafe ⊆ ∀_PZ`, `∀_PZ ⊆ ∃_PZ`, and `NonMonitorable = (∃_PZ)ᶜ`. -/
theorem monitorability_hierarchy (L : Set (ℕ → α)) :
    (IsSafetyProperty L → IsUniversallyPZMonitorable L) ∧
    (IsCoSafetyProperty L → IsUniversallyPZMonitorable L) ∧
    (IsUniversallyPZMonitorable L → IsExistentiallyPZMonitorable L) ∧
    (IsNonMonitorable L ↔ ¬ IsExistentiallyPZMonitorable L) :=
  ⟨IsSafetyProperty.isUniversallyPZMonitorable,
   IsCoSafetyProperty.isUniversallyPZMonitorable,
   IsUniversallyPZMonitorable.isExistentiallyPZMonitorable,
   isNonMonitorable_iff_not_existentiallyPZMonitorable L⟩

/-- A formula `□ (atom true)` on `Bool` is a safety property that is not co-safety. -/
private lemma always_true_safety_not_cosafety :
    IsSafetyProperty (Formula.eventLanguage (Formula.atom true).always) ∧
    ¬ IsCoSafetyProperty (Formula.eventLanguage (Formula.atom true).always) := by
  constructor
  · intro u hu
    simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_always,
      Formula.satisfiesEvent_atom, suffix_apply, zero_add] at hu
    push Not at hu
    obtain ⟨k, hk⟩ := hu
    refine ⟨k + 1, fun v hv => ?_⟩
    simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_always,
      Formula.satisfiesEvent_atom, suffix_apply, zero_add] at hv
    have hk_eq := hv k
    have hlt : k < (take u (k + 1)).length := by simp
    rw [concat_get_of_lt hlt, getElem_take] at hk_eq
    exact hk hk_eq
  · intro hco
    have hall : (fun _ : ℕ => true) ∈ Formula.eventLanguage (Formula.atom true).always := by
      simp
    obtain ⟨n, hgood⟩ := hco (fun _ => true) hall
    have hv := hgood (fun _ => false)
    simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_always,
      Formula.satisfiesEvent_atom, suffix_apply, zero_add] at hv
    have hfalse := hv n
    have hle : (take (fun _ : ℕ => true) n).length ≤ n := by simp
    rw [concat_get_of_le hle] at hfalse
    exact Bool.noConfusion hfalse

/-- A formula `◇ (atom true)` on `Bool` is a co-safety property that is not safety. -/
private lemma eventually_true_cosafety_not_safety :
    IsCoSafetyProperty (Formula.eventLanguage (Formula.atom true).eventually) ∧
    ¬ IsSafetyProperty (Formula.eventLanguage (Formula.atom true).eventually) := by
  constructor
  · intro u hu
    simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
      Formula.satisfiesEvent_atom, suffix_apply, zero_add] at hu
    obtain ⟨k, hk⟩ := hu
    refine ⟨k + 1, fun v => ?_⟩
    simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
      Formula.satisfiesEvent_atom, suffix_apply, zero_add]
    refine ⟨k, ?_⟩
    have hlt : k < (take u (k + 1)).length := by simp
    rw [concat_get_of_lt hlt, getElem_take]
    exact hk
  · intro hsafe
    have hnone : (fun _ : ℕ => false) ∉ Formula.eventLanguage (Formula.atom true).eventually := by
      simp
    obtain ⟨n, hbad⟩ := hsafe (fun _ => false) hnone
    apply hbad (fun _ => true)
    simp only [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_eventually,
      Formula.satisfiesEvent_atom, suffix_apply, zero_add]
    exact ⟨n, by rw [concat_get_of_le (by simp)]⟩

/-- The formula `□ ◇ (atom true)` on `Bool` is non-monitorable (`∉ ∃_PZ`). -/
private lemma always_eventually_true_nonmonitorable :
    IsNonMonitorable (Formula.eventLanguage (Formula.atom true).eventually.always) := by
  intro σ ⟨τ, hdec⟩
  rcases hdec with hgood | hbad
  · have hv := hgood (fun _ => false)
    rw [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_def,
      Formula.satisfies_always_eventually] at hv
    obtain ⟨j, hj, hjtrue⟩ := hv (σ ++ τ).length
    simp only [Formula.satisfies_atom, suffix_apply, zero_add] at hjtrue
    rw [concat_get_of_le hj] at hjtrue
    exact Bool.noConfusion hjtrue
  · apply hbad (fun _ => true)
    rw [Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_def,
      Formula.satisfies_always_eventually]
    intro i
    refine ⟨max i (σ ++ τ).length, le_max_left _ _, ?_⟩
    simp only [Formula.satisfies_atom, suffix_apply, zero_add]
    rw [concat_get_of_le (le_max_right _ _)]

/-- The formula `(atom true ∧ ◇ (atom true)) ∨ (atom false ∧ □ ◇ (atom true))` on `Bool` lies in
`∃_PZ \ ∀_PZ` (strictly partially monitorable). -/
private lemma strictly_partial_witness :
    let φ : Formula Bool :=
      ((Formula.atom true).and (Formula.atom true).eventually).or
      ((Formula.atom false).and (Formula.atom true).eventually.always)
    IsExistentiallyPZMonitorable (Formula.eventLanguage φ) ∧
    ¬ IsUniversallyPZMonitorable (Formula.eventLanguage φ) := by
  intro φ
  constructor
  · refine ⟨[true], [], ?_⟩
    left
    intro u
    simp only [φ, List.append_nil, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
      Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, Formula.satisfiesEvent_eventually,
      concat_cons_zero, suffix_apply, zero_add]
    exact Or.inl ⟨trivial, 0, by simp⟩
  · intro huniv
    obtain ⟨τ, hdec⟩ := huniv [false]
    rcases hdec with hgood | hbad
    · have hv := hgood (fun _ => false)
      simp only [φ, List.singleton_append, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
        Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, concat_cons_zero] at hv
      rcases hv with ⟨hfalse, _⟩ | ⟨_, hgf⟩
      · exact Bool.noConfusion hfalse
      · rw [Formula.satisfiesEvent_def, Formula.satisfies_always_eventually] at hgf
        obtain ⟨j, hj, hjtrue⟩ := hgf (false :: τ).length
        simp only [Formula.satisfies_atom, suffix_apply, zero_add] at hjtrue
        rw [concat_get_of_le hj] at hjtrue
        exact Bool.noConfusion hjtrue
    · apply hbad (fun _ => true)
      simp only [φ, List.singleton_append, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
        Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, concat_cons_zero]
      right
      refine ⟨trivial, ?_⟩
      rw [Formula.satisfiesEvent_def, Formula.satisfies_always_eventually]
      intro i
      refine ⟨max i (false :: τ).length, le_max_left _ _, ?_⟩
      simp only [Formula.satisfies_atom, suffix_apply, zero_add]
      rw [concat_get_of_le (le_max_right _ _)]

/-- Concrete LTL witnesses over `Bool` establishing non-emptiness and strict separation of all six
regions in the monitorability hierarchy: `Safe ∩ CoSafe`, `Safe \ CoSafe`, `CoSafe \ Safe`,
`∀_PZ \ (Safe ∪ CoSafe)`, `∃_PZ \ ∀_PZ`, and `NonMonitorable`. -/
theorem exists_strict_hierarchy_witnesses :
    (∃ φ : Formula Bool,
      IsSafetyProperty (Formula.eventLanguage φ) ∧
      IsCoSafetyProperty (Formula.eventLanguage φ)) ∧
    (∃ φ : Formula Bool,
      IsSafetyProperty (Formula.eventLanguage φ) ∧
      ¬ IsCoSafetyProperty (Formula.eventLanguage φ)) ∧
    (∃ φ : Formula Bool,
      IsCoSafetyProperty (Formula.eventLanguage φ) ∧
      ¬ IsSafetyProperty (Formula.eventLanguage φ)) ∧
    (∃ φ : Formula Bool,
      IsUniversallyPZMonitorable (Formula.eventLanguage φ) ∧
      ¬ IsSafetyProperty (Formula.eventLanguage φ) ∧
      ¬ IsCoSafetyProperty (Formula.eventLanguage φ)) ∧
    (∃ φ : Formula Bool,
      IsExistentiallyPZMonitorable (Formula.eventLanguage φ) ∧
      ¬ IsUniversallyPZMonitorable (Formula.eventLanguage φ)) ∧
    (∃ φ : Formula Bool,
      IsNonMonitorable (Formula.eventLanguage φ)) := by
  refine ⟨⟨Formula.top, ?_, ?_⟩,
    ⟨(Formula.atom true).always, always_true_safety_not_cosafety⟩,
    ⟨(Formula.atom true).eventually, eventually_true_cosafety_not_safety⟩,
    ⟨((Formula.atom true).and (Formula.atom true).next.always).or
      ((Formula.atom false).and (Formula.atom true).next.eventually), ?_⟩,
    ⟨_, strictly_partial_witness⟩,
    ⟨(Formula.atom true).eventually.always, always_eventually_true_nonmonitorable⟩⟩
  · intro u hu
    simp at hu
  · intro u _
    exact ⟨0, fun _ => trivial⟩
  · set ψ : Formula Bool :=
      ((Formula.atom true).and (Formula.atom true).next.always).or
      ((Formula.atom false).and (Formula.atom true).next.eventually)
    refine ⟨?_, ?_, ?_⟩
    · intro σ
      cases σ with
      | nil =>
        refine ⟨[true, false], Or.inr ?_⟩
        intro u hsat
        simp only [ψ, List.nil_append, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
          Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, Formula.satisfiesEvent_always,
          Formula.satisfiesEvent_next, concat_cons_zero] at hsat
        rcases hsat with ⟨_, hall⟩ | ⟨hf, _⟩
        · have h0 := hall 0
          simp only [suffix_zero, suffix_concat_cons, concat_cons_zero] at h0
          exact Bool.noConfusion h0
        · exact Bool.noConfusion hf
      | cons a xs =>
        cases a with
        | true =>
          refine ⟨[false], Or.inr ?_⟩
          intro u hsat
          simp only [ψ, List.cons_append, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom, Formula.satisfiesEvent_always,
            Formula.satisfiesEvent_next, concat_cons_zero] at hsat
          rcases hsat with ⟨_, hall⟩ | ⟨hf, _⟩
          · have hxs := hall xs.length
            simp only [suffix_apply, zero_add] at hxs
            rw [show 1 + xs.length = xs.length + 1 from Nat.add_comm _ _, concat_cons_succ,
              concat_append, concat_get_of_le (le_refl _), Nat.sub_self, concat_cons_zero] at hxs
            exact Bool.noConfusion hxs
          · exact Bool.noConfusion hf
        | false =>
          refine ⟨[true], Or.inl ?_⟩
          intro u
          simp only [ψ, List.cons_append, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
            Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
            Formula.satisfiesEvent_eventually, Formula.satisfiesEvent_next, concat_cons_zero]
          right
          refine ⟨trivial, xs.length, ?_⟩
          simp only [suffix_apply, zero_add]
          rw [show 1 + xs.length = xs.length + 1 from Nat.add_comm _ _, concat_cons_succ,
            concat_append, concat_get_of_le (le_refl _), Nat.sub_self, concat_cons_zero]
    · intro hsafe
      have hviol : (fun _ : ℕ => false) ∉ Formula.eventLanguage ψ := by
        simp [ψ]
      obtain ⟨n, hbad⟩ := hsafe (fun _ => false) hviol
      apply hbad (fun _ => true)
      cases n with
      | zero =>
        simp only [ψ, take_zero, concat_nil, Formula.mem_eventLanguage_iff,
          Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
          Formula.satisfiesEvent_always, Formula.satisfiesEvent_next, suffix_apply, zero_add]
        exact Or.inl ⟨trivial, fun _ => trivial⟩
      | succ k =>
        have htake : take (fun _ : ℕ => false) (k + 1) =
            false :: take (fun _ : ℕ => false) k := by
          apply List.ext_getElem
          · simp
          · intro i h₁ h₂
            cases i <;> simp
        rw [htake]
        simp only [ψ, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
          Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
          Formula.satisfiesEvent_eventually, Formula.satisfiesEvent_next, concat_cons_zero]
        right
        refine ⟨trivial, k, ?_⟩
        simp only [suffix_apply, zero_add]
        rw [show 1 + k = k + 1 from Nat.add_comm _ _, concat_cons_succ,
          concat_get_of_le (by simp)]
    · intro hco
      have hsat : (fun _ : ℕ => true) ∈ Formula.eventLanguage ψ := by
        simp [ψ]
      obtain ⟨n, hgood⟩ := hco (fun _ => true) hsat
      have hv := hgood (fun _ => false)
      cases n with
      | zero =>
        simp only [ψ, take_zero, concat_nil, Formula.mem_eventLanguage_iff,
          Formula.satisfiesEvent_or, Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
          Formula.satisfiesEvent_eventually, Formula.satisfiesEvent_next, suffix_apply,
          zero_add] at hv
        rcases hv with ⟨hf, _⟩ | ⟨_, k, hkf⟩
        · exact Bool.noConfusion hf
        · exact Bool.noConfusion hkf
      | succ k =>
        have htake : take (fun _ : ℕ => true) (k + 1) =
            true :: take (fun _ : ℕ => true) k := by
          apply List.ext_getElem
          · simp
          · intro i h₁ h₂
            cases i <;> simp
        rw [htake] at hv
        simp only [ψ, Formula.mem_eventLanguage_iff, Formula.satisfiesEvent_or,
          Formula.satisfiesEvent_and, Formula.satisfiesEvent_atom,
          Formula.satisfiesEvent_always, Formula.satisfiesEvent_next, concat_cons_zero] at hv
        rcases hv with ⟨_, hall⟩ | ⟨hf, _⟩
        · have hk := hall k
          simp only [suffix_apply, zero_add] at hk
          rw [show 1 + k = k + 1 from Nat.add_comm _ _, concat_cons_succ,
            concat_get_of_le (by simp)] at hk
          exact Bool.noConfusion hk
        · exact Bool.noConfusion hf

/-- Over any finite event alphabet `α`, the computable backward-reachability conversion on
`Formula.mooreEventMonitor φ` equals `Formula.partialMooreEventMonitor φ`. -/
theorem Formula.partialMooreEventMonitor_computable_eq [Fintype α] [DecidableEq α]
    (φ : Formula α) : by
    classical
    exact toPartialMooreMonitorComputable (Formula.mooreEventMonitor φ) =
      Formula.partialMooreEventMonitor φ := by
  classical
  rw [Formula.partialMooreEventMonitor_def, Formula.mooreEventMonitor_def,
    LTL.Formula.partialMooreMonitor_def, toPartialMooreMonitorComputable_eq]

/-- Actual step-count and exactness theorem for backward-reachability partial-monitor synthesis on
the synthesized LTL Moore machine `Formula.mooreEventMonitor φ`: given duplicate-free
enumerations `qs` of
its state space and `as` of the finite alphabet `α`, `backwardReachCounted` computes the exact set
of states reaching `{⊤, ⊥}` while executing `N ^ 2 + N * E` state/edge inspections, bounded doubly
exponentially in `φ.size` and `Fintype.card α`. -/
theorem Formula.mooreEventMonitor_backwardReach_steps_le [Fintype α] [DecidableEq α]
    (φ : Formula α) : by
    classical
    let Q := Set (Formula.TableauState φ) × Set (Formula.TableauState φ.neg)
    let M := Formula.mooreEventMonitor φ
    let T : Finset Q := Finset.univ.filter (fun q => (M.output q).isDecisive = true)
    let qs : List Q := Finset.univ.toList
    let as : List α := Finset.univ.toList
    let B : ℕ :=
      2 ^ (2 ^ (2 * φ.size) * (2 * φ.size + 1)) *
      2 ^ (2 ^ (2 * (1 + φ.size)) * (2 * (1 + φ.size) + 1))
    exact
      ((∀ q : Q, q ∈ (M.backwardReachCounted T qs as qs.length).1 ↔
          ∃ q' : Q, M.Reachable q q' ∧ M.output q' ∈ MonitorVerdict3.decisiveSet) ∧
       (M.backwardReachCounted T qs as qs.length).2 =
          Fintype.card Q ^ 2 + Fintype.card Q * (Fintype.card Q * Fintype.card α) ∧
       (M.backwardReachCounted T qs as qs.length).2 ≤
          B ^ 2 + B * (B * Fintype.card α)) := by
  classical
  set Q := Set (Formula.TableauState φ) × Set (Formula.TableauState φ.neg)
  set M := Formula.mooreEventMonitor φ
  set T : Finset Q := Finset.univ.filter (fun q => (M.output q).isDecisive = true)
  set qs : List Q := Finset.univ.toList
  set as : List α := Finset.univ.toList
  set B : ℕ :=
    2 ^ (2 ^ (2 * φ.size) * (2 * φ.size + 1)) *
    2 ^ (2 ^ (2 * (1 + φ.size)) * (2 * (1 + φ.size) + 1))
  have hqs_len : qs.length = Fintype.card Q := by
    simp [qs]
  have has_len : as.length = Fintype.card α := by
    simp [as]
  have hqs_mem : ∀ q : Q, q ∈ qs := fun q => Finset.mem_toList.mpr (Finset.mem_univ q)
  have has_mem : ∀ a : α, a ∈ as := fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  have hN_le_B : Fintype.card Q ≤ B := by
    have hcard := LTL.Formula.natCard_mooreMonitor_states_le φ
    rwa [Nat.card_eq_fintype_card] at hcard
  have hsteps_eq : (M.backwardReachCounted T qs as qs.length).2 =
      Fintype.card Q ^ 2 + Fintype.card Q * (Fintype.card Q * Fintype.card α) := by
    rw [M.backwardReachCounted_snd_eq T qs as, hqs_len, has_len]
  refine ⟨?_, hsteps_eq, ?_⟩
  · intro q
    rw [M.backwardReachCounted_fst_eq_backwardReachSet T hqs_mem has_mem, hqs_len,
      M.mem_backwardReachSet_card_iff]
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
      MonitorVerdict3.isDecisive_eq_true_iff, and_comm]
  · rw [hsteps_eq]
    have hpow : Fintype.card Q ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hN_le_B 2
    have hmul1 : Fintype.card Q * Fintype.card α ≤ B * Fintype.card α :=
      Nat.mul_le_mul_right _ hN_le_B
    have hmul2 : Fintype.card Q * (Fintype.card Q * Fintype.card α) ≤ B * (B * Fintype.card α) :=
      Nat.mul_le_mul hN_le_B hmul1
    exact Nat.add_le_add hpow hmul2

end Hierarchy

end Papers.arxiv_2110_12585
