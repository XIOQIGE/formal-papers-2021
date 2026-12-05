module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Nur Cakir, Mehwish Saleemi,
   Karl-Heinz Zimmermann, "On the Theory of Stochastic Automata", arXiv:2103.14423 (v1),
   https://arxiv.org/abs/2103.14423. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2103_14423.StrongReduction

/-!
# Observability and Determinism of Stochastic Automata

This module formalizes Chapter 7 ("Observability and Determinism") of Cakir, Saleemi, and
Zimmermann, *On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, lines 2736–3073):
observability (`IsObservableWith`, `IsObservable`, `extendObsMap`), Lemma ``,
word-level observability, state-equivalence transfer along nonzero emissions with sharpness
witness, state-determined automata and Lemma ``, output-determined automata with
Lemma `` and quotient-reduction closure, determined automata with Lemma
``, equivalence with observable + output-determined, coincidence of reducedness and
minimality, and all four Chapter 7 worked examples.

## Main declarations

- `StochasticAutomaton.IsObservableWith`, `StochasticAutomaton.IsObservable`,
  `StochasticAutomaton.extendObsMap`, `StochasticAutomaton.isObservable_iff_unique_nonzero`,
  `StochasticAutomaton.isObservable_iff_card_nonzero_le_one`,
  `StochasticAutomaton.IsObservableWith.wordProb_ne_zero_imp`,
  `StochasticAutomaton.IsObservableWith.stateEquiv_next`,
  `StochasticAutomaton.observable_next_not_stateEquiv_of_zero_emission`,
  `StochasticAutomaton.exampleObsA`.
- `StochasticAutomaton.IsStateDeterminedWith`, `StochasticAutomaton.IsStateDetermined`,
  `StochasticAutomaton.isStateDetermined_iff_existsUnique_inputMatrix_eq_one`,
  `StochasticAutomaton.isStateDetermined_iff_card_inputMatrix_eq_one`,
  `StochasticAutomaton.IsStateDetermined.isObservable`, `StochasticAutomaton.exampleStateDetA`.
- `StochasticAutomaton.IsOutputDeterminedWith`, `StochasticAutomaton.IsOutputDetermined`,
  `StochasticAutomaton.isOutputDeterminedWith_iff`, `StochasticAutomaton.isOutputDetermined_iff`,
  `StochasticAutomaton.IsOutputDetermined.reduce`,
  `StochasticAutomaton.exists_isReduced_isOutputDetermined_sEquiv`,
  `StochasticAutomaton.exampleOutputDetA`.
- `StochasticAutomaton.IsDeterminedWith`, `StochasticAutomaton.IsDetermined`,
  `StochasticAutomaton.isDetermined_iff_stepMatrix`,
  `StochasticAutomaton.isDetermined_iff_isObservable_and_isOutputDetermined`,
  `StochasticAutomaton.isReduced_iff_isMinimal_of_isDetermined`,
  `StochasticAutomaton.exampleDetObsA`, `StochasticAutomaton.exampleDetB`,
  `StochasticAutomaton.exampleDetObsA_automatonEquiv_B`,
  `StochasticAutomaton.exampleDetObsA_not_sEquiv_B`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 7, lines 2736–3073):
  - Observability, `\gamma` extension, Lemma `` (L2740–2772): `IsObservableWith`,
    `IsObservable`, `extendObsMap`, `isObservable_iff_unique_nonzero`,
    `isObservable_iff_card_nonzero_le_one`.
  - Word observability & equivalence transfer Props. (L2775–2824):
    `IsObservableWith.wordProb_ne_zero_imp`, `IsObservableWith.stateEquiv_next`,
    `observable_next_not_stateEquiv_of_zero_emission`.
  - Example Fig. `` (L2827–2853): `exampleObsA`, `exampleObsA_isObservable`,
    `exampleObsA_isReduced`, `exampleObsA_not_isMinimal`.
  - State-determined, Lemma ``, Remark, Example (L2870–2907):
    `IsStateDeterminedWith`, `IsStateDetermined`,
    `isStateDetermined_iff_existsUnique_inputMatrix_eq_one`,
    `isStateDetermined_iff_card_inputMatrix_eq_one`, `IsStateDetermined.isObservable`,
    `exampleStateDetA`.
  - Output-determined, Lemma ``, reduction Prop., Example (L2925–2982):
    `IsOutputDeterminedWith`, `IsOutputDetermined`, `isOutputDeterminedWith_iff`,
    `isOutputDetermined_iff`, `IsOutputDetermined.reduce`,
    `exists_isReduced_isOutputDetermined_sEquiv`, `exampleOutputDetA`.
  - Determined, Lemma ``, Propositions, Example (L3000–3072): `IsDeterminedWith`,
    `IsDetermined`, `isDetermined_iff_stepMatrix`,
    `isDetermined_iff_isObservable_and_isOutputDetermined`,
    `isReduced_iff_isMinimal_of_isDetermined`, `exampleDetObsA`, `exampleDetB`.

## Formalization Notes

- Chapter 7, Proposition (lines 2795–2824, `arXiv:2103.14423v1`): line 2798 writes
  `p_A(b, s' \mid a, s) \ne 0` with `s' \in S_B`, whereas the proof (lines 2806–2813) uses
  `s \cdot \eta_A(b \mid a) = p_A(b, \gamma_A(b, a, s) \mid a, s) \ne 0`.
  `IsObservableWith.stateEquiv_next` formalizes `A.stepResultVector b a s \ne 0`, and
  `observable_next_not_stateEquiv_of_zero_emission` verifies that the hypothesis is necessary.
- Chapter 7, Example (lines 3040–3072, `arXiv:2103.14423v1`): line 3057 calls `B` "the associated
  reduced stochastic automaton" of `A`. In fact `A` (`exampleDetObsA`) is already reduced
  (`exampleDetObsA_isReduced`), and `B` (`exampleDetB`) is the minimal equivalent automaton
  (`exampleDetObsA_automatonEquiv_B`, `exampleDetB_isMinimal`), not `S`-equivalent to `A`
  (`exampleDetObsA_not_sEquiv_B`), because state `s_3` of `A` is equivalent to `(1/2, 1/2, 0)`.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2103_14423

namespace StochasticAutomaton

section Observability

variable {S S₁ S₂ α Ω : Type*}

/-- Extension of an observability transition map `\gamma : \Omega \to \alpha \to S \to S` to pairs
of output and input words `(y, x)` (``–``). -/
def extendObsMap (γ : Ω → α → S → S) : List Ω → List α → S → S
  | [], [], s => s
  | b :: y, a :: x, s => extendObsMap γ y x (γ b a s)
  | _, _, s => s

@[simp] theorem extendObsMap_nil_nil (γ : Ω → α → S → S) (s : S) :
    extendObsMap γ [] [] s = s := rfl

@[simp] theorem extendObsMap_cons_cons (γ : Ω → α → S → S) (b : Ω) (y : List Ω) (a : α)
    (x : List α) (s : S) :
    extendObsMap γ (b :: y) (a :: x) s = extendObsMap γ y x (γ b a s) := rfl

@[simp] theorem extendObsMap_nil_cons (γ : Ω → α → S → S) (a : α) (x : List α) (s : S) :
    extendObsMap γ [] (a :: x) s = s := rfl

@[simp] theorem extendObsMap_cons_nil (γ : Ω → α → S → S) (b : Ω) (y : List Ω) (s : S) :
    extendObsMap γ (b :: y) [] s = s := rfl

variable [Fintype S] [Fintype S₁] [Fintype S₂] [Fintype Ω]

private theorem isReduced_of_stepResult_inj {A : StochasticAutomaton S α Ω} (b : Ω) (a : α)
    (hinj : Function.Injective fun s : S ↦ A.stepResultVector b a s) : A.IsReduced :=
  fun s₁ s₂ hs ↦ hinj (by simpa [resultVector_singleton] using hs [b] [a])

/-- A stochastic automaton `A` is observable with transition map `\gamma : \Omega \to \alpha \to S
\to S` if every nonzero transition `p(b, s' \mid a, s) \ne 0` enters state `s' = \gamma(b, a, s)`.
-/
def IsObservableWith (A : StochasticAutomaton S α Ω) (γ : Ω → α → S → S) : Prop :=
  ∀ (a : α) (b : Ω) (s s' : S), A.p b s' a s ≠ 0 → s' = γ b a s

theorem isObservableWith_def (A : StochasticAutomaton S α Ω) (γ : Ω → α → S → S) :
    A.IsObservableWith γ ↔ ∀ (a : α) (b : Ω) (s s' : S), A.p b s' a s ≠ 0 → s' = γ b a s :=
  Iff.rfl

/-- A stochastic automaton `A` is observable if there exists a next-state map
`\gamma : \Omega \to \alpha \to S \to S` witnessing `A.IsObservableWith \gamma`. -/
def IsObservable (A : StochasticAutomaton S α Ω) : Prop :=
  ∃ γ : Ω → α → S → S, A.IsObservableWith γ

theorem isObservable_def (A : StochasticAutomaton S α Ω) :
    A.IsObservable ↔ ∃ γ : Ω → α → S → S, A.IsObservableWith γ := Iff.rfl

/-- Lemma `` (uniqueness form): `A` is observable if and only if every row of each
substochastic matrix `P(b \mid a)` contains at most one nonzero entry. -/
theorem isObservable_iff_unique_nonzero (A : StochasticAutomaton S α Ω) :
    A.IsObservable ↔
      ∀ (a : α) (b : Ω) (s s₁ s₂ : S),
        A.stepMatrix b a s s₁ ≠ 0 → A.stepMatrix b a s s₂ ≠ 0 → s₁ = s₂ := by
  classical
  refine ⟨fun ⟨γ, hγ⟩ a b s s₁ s₂ h₁ h₂ ↦ (hγ a b s s₁ h₁).trans (hγ a b s s₂ h₂).symm, fun h ↦ ?_⟩
  refine ⟨fun b a s ↦ if hex : ∃ u : S, A.p b u a s ≠ 0 then Classical.choose hex
    else A.nonempty.some, fun a b s s' hs' ↦ ?_⟩
  have hex : ∃ u : S, A.p b u a s ≠ 0 := ⟨s', hs'⟩
  dsimp only
  rw [dite_eq_left hex]
  exact h a b s s' (Classical.choose hex) hs' (Classical.choose_spec hex)

/-- Lemma `` (row-cardinality form): `A` is observable if and only if for all `a, b, s`
the set of nonzero entries in row `s` of `P(b \mid a)` has cardinality at most `1`. -/
theorem isObservable_iff_card_nonzero_le_one (A : StochasticAutomaton S α Ω) :
    A.IsObservable ↔
      ∀ (a : α) (b : Ω) (s : S), ({ s' : S | A.stepMatrix b a s s' ≠ 0 }).ncard ≤ 1 := by
  rw [isObservable_iff_unique_nonzero]
  refine forall₃_congr fun a b s ↦ ?_
  rw [Set.ncard_le_one_iff (Set.toFinite _)]
  rfl

theorem IsObservableWith.p_eq_zero_of_ne {A : StochasticAutomaton S α Ω} {γ : Ω → α → S → S}
    (hγ : A.IsObservableWith γ) {a : α} {b : Ω} {s s' : S} (hne : s' ≠ γ b a s) :
    A.p b s' a s = 0 :=
  by_contra fun hp ↦ hne (hγ a b s s' hp)

theorem IsObservableWith.stepResultVector_eq {A : StochasticAutomaton S α Ω} {γ : Ω → α → S → S}
    (hγ : A.IsObservableWith γ) (b : Ω) (a : α) (s : S) :
    A.stepResultVector b a s = A.p b (γ b a s) a s := by
  rw [stepResultVector_apply, Finset.sum_eq_single (γ b a s)]
  · exact fun s' _ hne ↦ hγ.p_eq_zero_of_ne hne
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem IsObservableWith.resultVector_cons_cons_apply {A : StochasticAutomaton S α Ω}
    {γ : Ω → α → S → S} (hγ : A.IsObservableWith γ) (b : Ω) (y : List Ω) (a : α) (x : List α)
    (s : S) :
    A.resultVector (b :: y) (a :: x) s =
      A.stepResultVector b a s * A.resultVector y x (γ b a s) := by
  rw [A.resultVector_cons_cons_apply, Finset.sum_eq_single (γ b a s), hγ.stepResultVector_eq]
  · intro t _ hne; rw [hγ.p_eq_zero_of_ne hne, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Proposition (Chapter 7, lines 2775–2793): for an observable automaton with map `\gamma`,
every nonzero extended word transition `p(y, s' \mid x, s) \ne 0` enters `s' = \gamma(y, x, s)`. -/
theorem IsObservableWith.wordProb_ne_zero_imp {A : StochasticAutomaton S α Ω} {γ : Ω → α → S → S}
    (hγ : A.IsObservableWith γ) (y : List Ω) (x : List α) (s s' : S)
    (h : A.wordProb y s' x s ≠ 0) :
    s' = extendObsMap γ y x s := by
  classical
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil =>
      rw [wordProb_nil_nil] at h
      by_contra hne
      rw [extendObsMap_nil_nil] at hne
      exact h (by simp [Ne.symm hne])
    | cons _ _ => simp at h
  | cons b y' ih =>
    cases x with
    | nil => simp at h
    | cons a x' =>
      rw [wordProb_cons_cons] at h
      obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      rw [extendObsMap_cons_cons, ← hγ a b s t (left_ne_zero_of_mul ht)]
      exact ih x' t (right_ne_zero_of_mul ht)

/-- Proposition (Chapter 7, lines 2795–2824): if `A` and `B` are observable with maps `\gamma_A`
and `\gamma_B`, `s \in S_A` and `s' \in S_B` are equivalent, and `s` emits `b` on input `a` with
nonzero probability (`A.stepResultVector b a s \ne 0`, equivalently `A.p b (\gamma_A b a s) a s
\ne 0`), then `\gamma_A(b, a, s)` and `\gamma_B(b, a, s')` are equivalent. -/
theorem IsObservableWith.stateEquiv_next {A : StochasticAutomaton S₁ α Ω}
    {B : StochasticAutomaton S₂ α Ω} {γA : Ω → α → S₁ → S₁} {γB : Ω → α → S₂ → S₂}
    (hA : A.IsObservableWith γA) (hB : B.IsObservableWith γB) {s : S₁} {s' : S₂}
    (heq : A.StateEquiv B s s') {a : α} {b : Ω} (hne : A.stepResultVector b a s ≠ 0) :
    A.StateEquiv B (γA b a s) (γB b a s') := by
  have hstep : A.stepResultVector b a s = B.stepResultVector b a s' := by
    simpa [resultVector_singleton] using heq [b] [a]
  intro y x
  have hby := heq (b :: y) (a :: x)
  rw [hA.resultVector_cons_cons_apply, hB.resultVector_cons_cons_apply, ← hstep] at hby
  exact mul_left_cancel₀ hne hby

/-- Sharpness witness for the Proposition at lines 2795–2824: when `A.stepResultVector b a s = 0`,
two observability maps `\gamma_A, \gamma_B` on equivalent states `s, s'` can map `(b, a, s)` and
`(b, a, s')` to non-equivalent states. -/
theorem observable_next_not_stateEquiv_of_zero_emission :
    ∃ (A : StochasticAutomaton (Fin 2) Unit Bool)
      (γA γB : Bool → Unit → Fin 2 → Fin 2),
      A.IsObservableWith γA ∧ A.IsObservableWith γB ∧
      A.StateEquiv A 0 0 ∧ A.stepResultVector true () 0 = 0 ∧
      ¬ A.StateEquiv A (γA true () 0) (γB true () 0) := by
  let A : StochasticAutomaton (Fin 2) Unit Bool :=
    { nonempty := ⟨0⟩
      p b s' _ s := match b, s, s' with | false, 0, 0 => 1 | true, 1, 1 => 1 | _, _, _ => 0
      nonneg b s' _ s := by cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
      sum_prob _ s := by fin_cases s <;> simp }
  let γA : Bool → Unit → Fin 2 → Fin 2 := fun _ _ s ↦ s
  let γB : Bool → Unit → Fin 2 → Fin 2 := fun b _ s ↦ if b = true ∧ s = 0 then 1 else s
  refine ⟨A, γA, γB, ?_, ?_, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro _ b s s' hp
    cases b <;> fin_cases s <;> fin_cases s' <;> simp [A, γA] at hp ⊢
  · intro _ b s s' hp
    cases b <;> fin_cases s <;> fin_cases s' <;> simp [A, γB] at hp ⊢
  · simp [A, stepResultVector_apply]
  · intro h
    have h0 := h [false] [()]
    simp [A, γA, γB, resultVector_cons_cons_apply] at h0

/-- Three-state observable, reduced, non-minimal automaton from Example Fig. ``
(Chapter 7, lines 2827–2853). -/
noncomputable def exampleObsA : StochasticAutomaton (Fin 3) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 1 => 1 / 2
    | false, 1, 1 => 1 / 3
    | false, 2, 1 => 5 / 12
    | true, 0, 1 => 1 / 2
    | true, 1, 1 => 2 / 3
    | true, 2, 1 => 7 / 12
    | _, _, _ => 0
  nonneg b s' _ s := by cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by fin_cases s <;> simp [Fin.sum_univ_three] <;> norm_num

@[simp]
theorem exampleObsA_p (b : Bool) (s' : Fin 3) (a : Unit) (s : Fin 3) :
    exampleObsA.p b s' a s =
      match b, s, s' with
      | false, 0, 1 => 1 / 2
      | false, 1, 1 => 1 / 3
      | false, 2, 1 => 5 / 12
      | true, 0, 1 => 1 / 2
      | true, 1, 1 => 2 / 3
      | true, 2, 1 => 7 / 12
      | _, _, _ => 0 := rfl

theorem exampleObsA_isObservable : exampleObsA.IsObservable :=
  ⟨fun _ _ _ ↦ 1, fun _ b s s' hp ↦ by
    cases b <;> fin_cases s <;> fin_cases s' <;> simp at hp ⊢⟩

theorem exampleObsA_isReduced : exampleObsA.IsReduced := by
  refine isReduced_of_stepResult_inj false () fun s₁ s₂ h ↦ ?_
  fin_cases s₁ <;> fin_cases s₂ <;> first
    | rfl
    | (simp only [stepResultVector_apply, Fin.sum_univ_three, exampleObsA_p] at h; norm_num at h)

private theorem not_isMinimal_of_third_eq_avg {A : StochasticAutomaton (Fin 3) α Ω}
    (havg : ∀ (y : List Ω) (x : List α),
      A.resultVector y x 2 = (1 / 2 : ℝ) * A.resultVector y x 0 +
        (1 / 2 : ℝ) * A.resultVector y x 1) :
    ¬ A.IsMinimal := by
  intro hmin
  let π : StateDistribution (Fin 3) :=
    { toFun := ![1 / 2, 1 / 2, 0]
      nonneg := fun s ↦ by fin_cases s <;> norm_num
      sum_eq_one := by simp [Fin.sum_univ_three]; norm_num }
  have heq : A.DistEquiv A (StateDistribution.single (2 : Fin 3)) π := fun y x ↦ by
    rw [distResult_single, distResult_def, Fin.sum_univ_three]
    change A.resultVector y x 2 = (1 / 2 : ℝ) * A.resultVector y x 0 +
      (1 / 2 : ℝ) * A.resultVector y x 1 + 0 * A.resultVector y x 2
    linarith [havg y x]
  have h0 := congrArg (fun d : StateDistribution (Fin 3) ↦ d 0) (hmin 2 π heq)
  simp [π] at h0

/-- Example Fig. `` (lines 2850–2852): `exampleObsA` is not minimal, since state `2`
(`s_3`) is equivalent to the state distribution `(1/2, 1/2, 0)`. -/
theorem exampleObsA_not_isMinimal : ¬ exampleObsA.IsMinimal :=
  not_isMinimal_of_third_eq_avg fun y x ↦ by
    cases y with
    | nil =>
      cases x with
      | nil => simp; norm_num
      | cons _ _ => simp
    | cons b y' =>
      cases x with
      | nil => simp
      | cons a x' =>
        rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply,
          resultVector_cons_cons_apply]
        cases b <;> simp [Fin.sum_univ_three] <;> ring

end Observability

section StateDetermined

variable {S α Ω : Type*} [Fintype S] [Fintype Ω]

/-- A stochastic automaton `A` is state-determined with transition function
`\delta : \alpha \to S \to S` if `\sum_{b \in \Omega} p(b, \delta(a, s) \mid a, s) = 1` for all
`a, s`. -/
def IsStateDeterminedWith (A : StochasticAutomaton S α Ω) (δ : α → S → S) : Prop :=
  ∀ (a : α) (s : S), ∑ b : Ω, A.p b (δ a s) a s = 1

theorem isStateDeterminedWith_def (A : StochasticAutomaton S α Ω) (δ : α → S → S) :
    A.IsStateDeterminedWith δ ↔ ∀ (a : α) (s : S), ∑ b : Ω, A.p b (δ a s) a s = 1 := Iff.rfl

/-- A stochastic automaton `A` is state-determined if there exists `\delta : \alpha \to S \to S`
with `A.IsStateDeterminedWith \delta`. -/
def IsStateDetermined (A : StochasticAutomaton S α Ω) : Prop :=
  ∃ δ : α → S → S, A.IsStateDeterminedWith δ

theorem isStateDetermined_def (A : StochasticAutomaton S α Ω) :
    A.IsStateDetermined ↔ ∃ δ : α → S → S, A.IsStateDeterminedWith δ := Iff.rfl

theorem IsStateDeterminedWith.p_eq_zero_of_ne {A : StochasticAutomaton S α Ω} {δ : α → S → S}
    (hδ : A.IsStateDeterminedWith δ) {a : α} {s s' : S} (hne : s' ≠ δ a s) (b : Ω) :
    A.p b s' a s = 0 := by
  classical
  have htot : ∑ t : S, ∑ b' : Ω, A.p b' t a s = 1 := by
    rw [Finset.sum_comm]; exact A.sum_prob a s
  have hsplit := Finset.add_sum_erase Finset.univ (fun t : S ↦ ∑ b' : Ω, A.p b' t a s)
    (Finset.mem_univ (δ a s))
  rw [htot, hδ a s] at hsplit
  have hrest : ∑ t ∈ Finset.univ.erase (δ a s), ∑ b' : Ω, A.p b' t a s = 0 := by linarith
  have hs'0 : ∑ b' : Ω, A.p b' s' a s = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
      Finset.sum_nonneg fun b' _ ↦ A.nonneg b' t a s).1 hrest s'
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ s'⟩)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ A.nonneg b' s' a s).1
    hs'0 b (Finset.mem_univ b)

/-- Lemma `` (unique-entry form): `A` is state-determined if and only if for each
input `a` and state `s`, row `s` of `P(a) = \sum_b P(b \mid a)` contains a unique entry `1`. -/
theorem isStateDetermined_iff_existsUnique_inputMatrix_eq_one (A : StochasticAutomaton S α Ω) :
    A.IsStateDetermined ↔ ∀ (a : α) (s : S), ∃! s' : S, A.inputMatrix a s s' = 1 := by
  refine ⟨fun ⟨δ, hδ⟩ a s ↦ ⟨δ a s, by simpa [inputMatrix_apply] using hδ a s, fun s' hs' ↦ ?_⟩,
    fun h ↦ ?_⟩
  · by_contra hne
    dsimp only at hs'
    rw [inputMatrix_apply] at hs'
    have h0 : ∑ b : Ω, A.p b s' a s = 0 :=
      Finset.sum_eq_zero fun b _ ↦ hδ.p_eq_zero_of_ne hne b
    linarith
  · choose δ hδ using fun a s ↦ (h a s).exists
    exact ⟨δ, fun a s ↦ by simpa [inputMatrix_apply] using hδ a s⟩

/-- Lemma `` (cardinality form): `A` is state-determined if and only if for each `a, s`
the set of `1`-entries in row `s` of `P(a)` has cardinality `1`. -/
theorem isStateDetermined_iff_card_inputMatrix_eq_one (A : StochasticAutomaton S α Ω) :
    A.IsStateDetermined ↔
      ∀ (a : α) (s : S), ({ s' : S | A.inputMatrix a s s' = 1 }).ncard = 1 := by
  rw [isStateDetermined_iff_existsUnique_inputMatrix_eq_one]
  refine forall₂_congr fun a s ↦ ?_
  rw [Set.ncard_eq_one]
  refine ⟨fun ⟨s', hs', huniq⟩ ↦ ⟨s', Set.ext fun t ↦ ⟨fun ht ↦ huniq t ht, fun ht ↦ ht ▸ hs'⟩⟩,
    fun ⟨s', hs'⟩ ↦ ⟨s', ?_, fun t ht ↦ ?_⟩⟩
  · have : s' ∈ ({s'} : Set S) := rfl
    rwa [← hs'] at this
  · have : t ∈ ({s'} : Set S) := hs' ▸ ht
    exact this

/-- Remark (Chapter 7, lines 2884–2885): a state-determined automaton with transition map `\delta`
is observable with output-independent map `\gamma(b, a, s) = \delta(a, s)`. -/
theorem IsStateDeterminedWith.isObservableWith {A : StochasticAutomaton S α Ω} {δ : α → S → S}
    (hδ : A.IsStateDeterminedWith δ) :
    A.IsObservableWith (fun _ a s ↦ δ a s) :=
  fun _ b _ _ hp ↦ by_contra fun hne ↦ hp (hδ.p_eq_zero_of_ne hne b)

/-- Remark (Chapter 7, lines 2884–2885): every state-determined stochastic automaton is observable.
-/
theorem IsStateDetermined.isObservable {A : StochasticAutomaton S α Ω} (h : A.IsStateDetermined) :
    A.IsObservable := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨fun _ a s ↦ δ a s, hδ.isObservableWith⟩

/-- Two-state state-determined, strongly reduced stochastic automaton from Chapter 7
(lines 2886–2907). -/
noncomputable def exampleStateDetA : StochasticAutomaton (Fin 2) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 1 | true, 1, 1 => 1 / 3
    | false, 1, 1 | true, 0, 1 => 2 / 3
    | _, _, _ => 0
  nonneg b s' _ s := by cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by fin_cases s <;> simp <;> norm_num

@[simp]
theorem exampleStateDetA_p (b : Bool) (s' : Fin 2) (a : Unit) (s : Fin 2) :
    exampleStateDetA.p b s' a s =
      match b, s, s' with
      | false, 0, 1 | true, 1, 1 => 1 / 3
      | false, 1, 1 | true, 0, 1 => 2 / 3
      | _, _, _ => 0 := rfl

theorem exampleStateDetA_isStateDetermined : exampleStateDetA.IsStateDetermined :=
  ⟨fun _ _ ↦ 1, fun _ s ↦ by fin_cases s <;> simp <;> norm_num⟩

theorem exampleStateDetA_isStronglyReduced : exampleStateDetA.IsStronglyReduced := by
  refine exampleStateDetA.isStronglyReduced_of_isReduced_card_two (by simp)
    (isReduced_of_stepResult_inj false () fun s₁ s₂ h ↦ ?_)
  fin_cases s₁ <;> fin_cases s₂ <;> first
    | rfl
    | (simp only [stepResultVector_apply, Fin.sum_univ_two, exampleStateDetA_p] at h
       norm_num at h)

end StateDetermined

section OutputDetermined

universe u
variable {S : Type u} {α Ω : Type*} [Fintype S] [Fintype Ω]

/-- A stochastic automaton `A` is output-determined with output function
`\lambda : \alpha \to S \to \Omega` if `\sum_{s' \in S} p(\lambda(a, s), s' \mid a, s) = 1` for
all `a, s`. -/
def IsOutputDeterminedWith (A : StochasticAutomaton S α Ω) (lam : α → S → Ω) : Prop :=
  ∀ (a : α) (s : S), ∑ s' : S, A.p (lam a s) s' a s = 1

theorem isOutputDeterminedWith_def (A : StochasticAutomaton S α Ω) (lam : α → S → Ω) :
    A.IsOutputDeterminedWith lam ↔ ∀ (a : α) (s : S), ∑ s' : S, A.p (lam a s) s' a s = 1 := Iff.rfl

/-- A stochastic automaton `A` is output-determined if there exists `\lambda : \alpha \to S \to
\Omega` with `A.IsOutputDeterminedWith \lambda`. -/
def IsOutputDetermined (A : StochasticAutomaton S α Ω) : Prop :=
  ∃ lam : α → S → Ω, A.IsOutputDeterminedWith lam

theorem isOutputDetermined_def (A : StochasticAutomaton S α Ω) :
    A.IsOutputDetermined ↔ ∃ lam : α → S → Ω, A.IsOutputDeterminedWith lam := Iff.rfl

theorem IsOutputDeterminedWith.p_eq_zero_of_ne {A : StochasticAutomaton S α Ω} {lam : α → S → Ω}
    (hlam : A.IsOutputDeterminedWith lam) {a : α} {b : Ω} {s : S} (hne : b ≠ lam a s) (s' : S) :
    A.p b s' a s = 0 := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ (fun b' : Ω ↦ ∑ t : S, A.p b' t a s)
    (Finset.mem_univ (lam a s))
  rw [A.sum_prob a s, hlam a s] at hsplit
  have hrest : ∑ b' ∈ Finset.univ.erase (lam a s), ∑ t : S, A.p b' t a s = 0 := by linarith
  have hb0 : ∑ t : S, A.p b t a s = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦
      Finset.sum_nonneg fun t _ ↦ A.nonneg b' t a s).1 hrest b
      (Finset.mem_erase.2 ⟨hne, Finset.mem_univ b⟩)
  exact (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ A.nonneg b t a s).1 hb0 s' (Finset.mem_univ s')

/-- Lemma `` (fixed output map): `A` is output-determined with `\lambda` if and only
if row `s` of `P(\lambda(a, s) \mid a)` sums to `1` for every `a, s`. -/
theorem isOutputDeterminedWith_iff (A : StochasticAutomaton S α Ω) (lam : α → S → Ω) :
    A.IsOutputDeterminedWith lam ↔ ∀ (a : α) (s : S), ∑ s' : S, A.stepMatrix (lam a s) a s s' = 1 :=
  Iff.rfl

/-- Lemma ``: `A` is output-determined if and only if for every `a, s` there is an
output symbol `b` whose matrix `P(b \mid a)` has row `s` summing to `1`. -/
theorem isOutputDetermined_iff (A : StochasticAutomaton S α Ω) :
    A.IsOutputDetermined ↔ ∀ (a : α) (s : S), ∃ b : Ω, ∑ s' : S, A.stepMatrix b a s s' = 1 := by
  refine ⟨fun ⟨lam, hlam⟩ a s ↦ ⟨lam a s, hlam a s⟩, fun h ↦ ?_⟩
  choose lam hlam using h
  exact ⟨lam, hlam⟩

/-- Equivalent states of an output-determined automaton emit the same deterministic output on every
input symbol (used in the reduction Proposition, lines 2951–2956). -/
theorem IsOutputDeterminedWith.eq_of_stateEquiv {A : StochasticAutomaton S α Ω} {lam : α → S → Ω}
    (hlam : A.IsOutputDeterminedWith lam) {s t : S} (heq : A.StateEquiv A s t) (a : α) :
    lam a s = lam a t := by
  by_contra hne
  have h1 := heq [lam a s] [a]
  rw [resultVector_singleton, stepResultVector_apply, hlam a s, stepResultVector_apply] at h1
  have h0 : ∑ s' : S, A.p (lam a s) s' a t = 0 :=
    Finset.sum_eq_zero fun s' _ ↦ hlam.p_eq_zero_of_ne hne s'
  linarith

/-- Proposition (Chapter 7, lines 2942–2958): the quotient reduction `A.reduce` of an
output-determined stochastic automaton is output-determined. -/
theorem IsOutputDetermined.reduce {A : StochasticAutomaton S α Ω} (h : A.IsOutputDetermined) :
    A.reduce.IsOutputDetermined := by
  classical
  obtain ⟨lam, hlam⟩ := h
  refine ⟨fun a q ↦ lam a q.rep, fun a q ↦ ?_⟩
  simp_rw [reduce_p]
  calc ∑ q' : ReducedState A,
          ∑ s' : S, (if ReducedState.mk A s' = q' then A.p (lam a q.rep) s' a q.rep else 0)
      = ∑ s' : S, ∑ q' : ReducedState A,
          (if q' = ReducedState.mk A s' then A.p (lam a q.rep) s' a q.rep else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun q' _ ↦ by simp only [eq_comm]
    _ = ∑ s' : S, A.p (lam a q.rep) s' a q.rep := by simp
    _ = 1 := hlam a q.rep

/-- Proposition (Chapter 7, lines 2942–2958): every output-determined stochastic automaton is
`S`-equivalent to an output-determined reduced stochastic automaton. -/
theorem exists_isReduced_isOutputDetermined_sEquiv {A : StochasticAutomaton S α Ω}
    (h : A.IsOutputDetermined) :
    ∃ (S' : Type u) (_ : Fintype S') (B : StochasticAutomaton S' α Ω),
      B.IsReduced ∧ B.IsOutputDetermined ∧ A.SEquiv B :=
  ⟨ReducedState A, A.instFintypeReducedState, A.reduce, A.isReduced_reduce, h.reduce,
    A.sEquiv_reduce⟩

/-- Two-state output-determined, strongly reduced stochastic automaton from Chapter 7
(lines 2960–2982). -/
noncomputable def exampleOutputDetA : StochasticAutomaton (Fin 2) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 0 => 1 / 3
    | false, 0, 1 => 2 / 3
    | true, 1, 0 | true, 1, 1 => 1 / 2
    | _, _, _ => 0
  nonneg b s' _ s := by cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by fin_cases s <;> simp <;> norm_num

@[simp]
theorem exampleOutputDetA_p (b : Bool) (s' : Fin 2) (a : Unit) (s : Fin 2) :
    exampleOutputDetA.p b s' a s =
      match b, s, s' with
      | false, 0, 0 => 1 / 3
      | false, 0, 1 => 2 / 3
      | true, 1, 0 | true, 1, 1 => 1 / 2
      | _, _, _ => 0 := rfl

theorem exampleOutputDetA_isOutputDetermined : exampleOutputDetA.IsOutputDetermined :=
  ⟨fun _ s ↦ if s = 0 then false else true, fun _ s ↦ by fin_cases s <;> simp <;> norm_num⟩

theorem exampleOutputDetA_isStronglyReduced : exampleOutputDetA.IsStronglyReduced := by
  refine exampleOutputDetA.isStronglyReduced_of_isReduced_card_two (by simp)
    (isReduced_of_stepResult_inj false () fun s₁ s₂ h ↦ ?_)
  fin_cases s₁ <;> fin_cases s₂ <;> first
    | rfl
    | (simp only [stepResultVector_apply, Fin.sum_univ_two, exampleOutputDetA_p] at h
       norm_num at h)

end OutputDetermined

section Determined

variable {S α Ω : Type*} [Fintype S] [Fintype Ω]

/-- A stochastic automaton `A` is determined with transition map `\delta : \alpha \to S \to S` and
output map `\lambda : \alpha \to S \to \Omega` if `p(\lambda(a, s), \delta(a, s) \mid a, s) = 1`
for all `a, s`. -/
def IsDeterminedWith (A : StochasticAutomaton S α Ω) (δ : α → S → S) (lam : α → S → Ω) : Prop :=
  ∀ (a : α) (s : S), A.p (lam a s) (δ a s) a s = 1

theorem isDeterminedWith_def (A : StochasticAutomaton S α Ω) (δ : α → S → S) (lam : α → S → Ω) :
    A.IsDeterminedWith δ lam ↔ ∀ (a : α) (s : S), A.p (lam a s) (δ a s) a s = 1 := Iff.rfl

/-- A stochastic automaton `A` is determined if there exist `\delta` and `\lambda` witnessing
`A.IsDeterminedWith \delta \lambda`. -/
def IsDetermined (A : StochasticAutomaton S α Ω) : Prop :=
  ∃ (δ : α → S → S) (lam : α → S → Ω), A.IsDeterminedWith δ lam

theorem isDetermined_def (A : StochasticAutomaton S α Ω) :
    A.IsDetermined ↔ ∃ (δ : α → S → S) (lam : α → S → Ω), A.IsDeterminedWith δ lam := Iff.rfl

theorem IsDeterminedWith.isOutputDeterminedWith {A : StochasticAutomaton S α Ω}
    {δ : α → S → S} {lam : α → S → Ω} (h : A.IsDeterminedWith δ lam) :
    A.IsOutputDeterminedWith lam := fun a s ↦ by
  have hle : ∑ s' : S, A.p (lam a s) s' a s ≤ 1 :=
    (Finset.single_le_sum (fun b _ ↦ Finset.sum_nonneg fun s' _ ↦ A.nonneg b s' a s)
      (Finset.mem_univ (lam a s))).trans_eq (A.sum_prob a s)
  have hge : 1 ≤ ∑ s' : S, A.p (lam a s) s' a s := by
    rw [← h a s]
    exact Finset.single_le_sum (fun s' _ ↦ A.nonneg (lam a s) s' a s) (Finset.mem_univ (δ a s))
  linarith

theorem IsDeterminedWith.isStateDeterminedWith {A : StochasticAutomaton S α Ω}
    {δ : α → S → S} {lam : α → S → Ω} (h : A.IsDeterminedWith δ lam) :
    A.IsStateDeterminedWith δ := fun a s ↦ by
  have htot : ∑ t : S, ∑ b : Ω, A.p b t a s = 1 := by
    rw [Finset.sum_comm]; exact A.sum_prob a s
  have hle : ∑ b : Ω, A.p b (δ a s) a s ≤ 1 :=
    (Finset.single_le_sum (fun t _ ↦ Finset.sum_nonneg fun b _ ↦ A.nonneg b t a s)
      (Finset.mem_univ (δ a s))).trans_eq htot
  have hge : 1 ≤ ∑ b : Ω, A.p b (δ a s) a s := by
    rw [← h a s]
    exact Finset.single_le_sum (fun b _ ↦ A.nonneg b (δ a s) a s) (Finset.mem_univ (lam a s))
  linarith

theorem IsDeterminedWith.p_eq_zero_of_ne {A : StochasticAutomaton S α Ω}
    {δ : α → S → S} {lam : α → S → Ω} (h : A.IsDeterminedWith δ lam)
    {a : α} {b : Ω} {s s' : S} (hne : b ≠ lam a s ∨ s' ≠ δ a s) :
    A.p b s' a s = 0 := by
  rcases hne with hb | hs'
  · exact h.isOutputDeterminedWith.p_eq_zero_of_ne hb s'
  · exact h.isStateDeterminedWith.p_eq_zero_of_ne hs' b

/-- Lemma ``: `A` is determined if and only if for all `a, b, s`, every entry of row
`s` of `P(b \mid a)` is `0` or `1`, and at most one entry is `1`. -/
theorem isDetermined_iff_stepMatrix (A : StochasticAutomaton S α Ω) :
    A.IsDetermined ↔
      ∀ (a : α) (b : Ω) (s : S),
        (∀ s' : S, A.stepMatrix b a s s' = 0 ∨ A.stepMatrix b a s s' = 1) ∧
          ({ s' : S | A.stepMatrix b a s s' = 1 }).ncard ≤ 1 := by
  refine ⟨fun ⟨δ, lam, h⟩ a b s ↦ ⟨fun s' ↦ ?_, ?_⟩, fun h ↦ ?_⟩
  · by_cases hpair : b = lam a s ∧ s' = δ a s
    · exact Or.inr (by rw [stepMatrix_apply, hpair.1, hpair.2, h a s])
    · rw [not_and_or] at hpair
      exact Or.inl (h.p_eq_zero_of_ne hpair)
  · rw [Set.ncard_le_one_iff (Set.toFinite _)]
    intro s₁ s₂ h₁ h₂
    simp only [Set.mem_ofPred_eq, stepMatrix_apply] at h₁ h₂
    exact (h.isStateDeterminedWith.isObservableWith a b s s₁ (by linarith)).trans
      (h.isStateDeterminedWith.isObservableWith a b s s₂ (by linarith)).symm
  · have hex : ∀ (a : α) (s : S), ∃ p : S × Ω, A.p p.2 p.1 a s = 1 := fun a s ↦ by
      have hsum : ∑ b : Ω, ∑ s' : S, A.p b s' a s ≠ 0 := by rw [A.sum_prob a s]; norm_num
      obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      obtain ⟨s', _, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
      exact ⟨(s', b), ((h a b s).1 s').resolve_left hs'⟩
    choose f hf using hex
    exact ⟨fun a s ↦ (f a s).1, fun a s ↦ (f a s).2, hf⟩

/-- Proposition (Chapter 7, lines 3013–3019): a stochastic automaton is determined if and only if
it is both observable and output-determined. -/
theorem isDetermined_iff_isObservable_and_isOutputDetermined (A : StochasticAutomaton S α Ω) :
    A.IsDetermined ↔ A.IsObservable ∧ A.IsOutputDetermined := by
  refine ⟨fun ⟨δ, lam, h⟩ ↦
      ⟨⟨fun _ a s ↦ δ a s, h.isStateDeterminedWith.isObservableWith⟩,
       ⟨lam, h.isOutputDeterminedWith⟩⟩,
    fun ⟨⟨γ, hγ⟩, ⟨lam, hlam⟩⟩ ↦ ⟨fun a s ↦ γ (lam a s) a s, lam, fun a s ↦ ?_⟩⟩
  rw [← hγ.stepResultVector_eq, stepResultVector_apply]
  exact hlam a s

private def detNextState (δ : α → S → S) : List α → S → S
  | [], s => s
  | a :: x, s => detNextState δ x (δ a s)

private def detOutWord (δ : α → S → S) (lam : α → S → Ω) : List α → S → List Ω
  | [], _ => []
  | a :: x, s => lam a s :: detOutWord δ lam x (δ a s)

omit [Fintype S] [Fintype Ω] in
private theorem detOutWord_length (δ : α → S → S) (lam : α → S → Ω) (x : List α) (s : S) :
    (detOutWord δ lam x s).length = x.length := by
  induction x generalizing s with
  | nil => rfl
  | cons a x' ih => simp [detOutWord, ih]

private theorem IsDeterminedWith.wordProb_det {A : StochasticAutomaton S α Ω}
    {δ : α → S → S} {lam : α → S → Ω} (h : A.IsDeterminedWith δ lam) (x : List α) (s : S) :
    A.wordProb (detOutWord δ lam x s) (detNextState δ x s) x s = 1 := by
  classical
  induction x generalizing s with
  | nil => simp [detOutWord, detNextState]
  | cons a x' ih =>
    simp only [detOutWord, detNextState, wordProb_cons_cons]
    rw [Finset.sum_eq_single (δ a s)]
    · rw [h a s, one_mul, ih]
    · intro t _ hne; rw [h.p_eq_zero_of_ne (Or.inr hne), zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim

private theorem IsDeterminedWith.resultVector_eq_ite {A : StochasticAutomaton S α Ω}
    {δ : α → S → S} {lam : α → S → Ω} (h : A.IsDeterminedWith δ lam)
    (y : List Ω) (x : List α) (s : S) :
    A.resultVector y x s = by classical exact if y = detOutWord δ lam x s then 1 else 0 := by
  classical
  have h1 : A.resultVector (detOutWord δ lam x s) x s = 1 := by
    have hle := A.resultVector_le_one (detOutWord δ lam x s) x s
    have hge : 1 ≤ A.resultVector (detOutWord δ lam x s) x s := by
      rw [resultVector_apply, ← h.wordProb_det x s]
      exact Finset.single_le_sum (f := fun s' ↦ A.wordProb (detOutWord δ lam x s) s' x s)
        (fun s' _ ↦ A.wordProb_nonneg _ s' x s) (Finset.mem_univ (detNextState δ x s))
    linarith
  split_ifs with hy
  · rw [hy, h1]
  · by_cases hlen : x.length = y.length
    · let y₀ : { l : List Ω // l.length = x.length } :=
        ⟨detOutWord δ lam x s, detOutWord_length δ lam x s⟩
      have htot := congrFun (A.sum_resultVector_eq_one x) s
      simp only [Finset.sum_apply] at htot
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun l : { l : List Ω // l.length = x.length } ↦ A.resultVector l.1 x s)
        (Finset.mem_univ y₀)
      rw [htot, show A.resultVector y₀.1 x s = 1 from h1] at hsplit
      have hrest : ∑ l ∈ Finset.univ.erase y₀, A.resultVector l.1 x s = 0 := by linarith
      have hyne : (⟨y, hlen.symm⟩ : { l : List Ω // l.length = x.length }) ≠ y₀ :=
        fun heq ↦ hy (congrArg Subtype.val heq)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ A.resultVector_nonneg l.1 x s).1 hrest
        ⟨y, hlen.symm⟩ (Finset.mem_erase.2 ⟨hyne, Finset.mem_univ _⟩)
    · exact A.resultVector_of_length_ne hlen ▸ rfl

/-- Proposition (Chapter 7, lines 3021–3038): a determined stochastic automaton is reduced if and
only if it is minimal. -/
theorem isReduced_iff_isMinimal_of_isDetermined {A : StochasticAutomaton S α Ω}
    (hdet : A.IsDetermined) :
    A.IsReduced ↔ A.IsMinimal := by
  classical
  refine ⟨fun hRed s π hπ ↦ ?_, fun hMin ↦ hMin.isReduced⟩
  obtain ⟨δ, lam, h⟩ := hdet
  have hzero : ∀ t : S, t ≠ s → π t = 0 := fun t hne ↦ by
    by_contra ht
    have hState : A.StateEquiv A t s := fun y x ↦ by
      let y₀ := detOutWord δ lam x s
      have hdist := hπ y₀ x
      rw [distResult_single, distResult_def] at hdist
      have hy₀s : A.resultVector y₀ x s = 1 := by simpa [y₀] using h.resultVector_eq_ite y₀ x s
      rw [hy₀s] at hdist
      have hgap : ∑ u : S, π u * (1 - A.resultVector y₀ x u) = 0 := by
        calc ∑ u : S, π u * (1 - A.resultVector y₀ x u)
            = ∑ u : S, π u - ∑ u : S, π u * A.resultVector y₀ x u := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun u _ ↦ by ring
          _ = 1 - 1 := by rw [π.coe_sum_eq_one, ← hdist]
          _ = 0 := sub_self 1
      have htgap : π t * (1 - A.resultVector y₀ x t) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
          mul_nonneg (π.coe_nonneg u) (sub_nonneg.2 (A.resultVector_le_one y₀ x u))).1
          hgap t (Finset.mem_univ t)
      have hy₀t : A.resultVector y₀ x t = 1 := by
        have := (mul_eq_zero.1 htgap).resolve_left ht; linarith
      have hout : detOutWord δ lam x t = y₀ := by
        have hite := h.resultVector_eq_ite y₀ x t
        rw [hy₀t] at hite
        by_contra hne_out
        have : y₀ ≠ detOutWord δ lam x t := Ne.symm hne_out
        simp [this] at hite
      rw [h.resultVector_eq_ite y x t, h.resultVector_eq_ite y x s, hout]
    exact hne (hRed t s hState)
  apply DFunLike.ext
  intro t
  rw [StateDistribution.single_apply]
  split_ifs with hts
  · subst hts
    have hsum := π.coe_sum_eq_one
    rw [Finset.sum_eq_single t] at hsum
    · exact hsum
    · exact fun u _ hu ↦ hzero u hu
    · intro hm; exact (hm (Finset.mem_univ t)).elim
  · exact hzero t hts

/-- Three-state observable, reduced, non-minimal stochastic automaton `A` from the Chapter 7 final
example (lines 3040–3072). -/
noncomputable def exampleDetObsA : StochasticAutomaton (Fin 3) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 0 | true, 1, 1 => 1
    | false, 2, 0 | true, 2, 1 => 1 / 2
    | _, _, _ => 0
  nonneg b s' _ s := by cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by fin_cases s <;> simp [Fin.sum_univ_three]; norm_num

@[simp]
theorem exampleDetObsA_p (b : Bool) (s' : Fin 3) (a : Unit) (s : Fin 3) :
    exampleDetObsA.p b s' a s =
      match b, s, s' with
      | false, 0, 0 | true, 1, 1 => 1
      | false, 2, 0 | true, 2, 1 => 1 / 2
      | _, _, _ => 0 := rfl

/-- Two-state determined, minimal stochastic automaton `B` equivalent to `exampleDetObsA` from the
Chapter 7 final example (lines 3057–3072). -/
noncomputable def exampleDetB : StochasticAutomaton (Fin 2) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 0 | true, 1, 1 => 1
    | _, _, _ => 0
  nonneg b s' _ s := by cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by fin_cases s <;> simp

@[simp]
theorem exampleDetB_p (b : Bool) (s' : Fin 2) (a : Unit) (s : Fin 2) :
    exampleDetB.p b s' a s =
      match b, s, s' with
      | false, 0, 0 | true, 1, 1 => 1
      | _, _, _ => 0 := rfl

theorem exampleDetObsA_isObservable : exampleDetObsA.IsObservable :=
  ⟨fun b _ _ ↦ if b = false then 0 else 1, fun _ b s s' hp ↦ by
    cases b <;> fin_cases s <;> fin_cases s' <;> simp at hp ⊢⟩

theorem exampleDetObsA_isReduced : exampleDetObsA.IsReduced := by
  refine isReduced_of_stepResult_inj false () fun s₁ s₂ h ↦ ?_
  fin_cases s₁ <;> fin_cases s₂ <;> first
    | rfl
    | (simp only [stepResultVector_apply, Fin.sum_univ_three, exampleDetObsA_p] at h
       norm_num at h)

theorem exampleDetB_isDetermined : exampleDetB.IsDetermined :=
  ⟨fun _ s ↦ s, fun _ s ↦ if s = 0 then false else true, fun _ s ↦ by fin_cases s <;> simp⟩

theorem exampleDetB_isReduced : exampleDetB.IsReduced := by
  refine isReduced_of_stepResult_inj false () fun s₁ s₂ h ↦ ?_
  fin_cases s₁ <;> fin_cases s₂ <;> first
    | rfl
    | (simp only [stepResultVector_apply, Fin.sum_univ_two, exampleDetB_p] at h; norm_num at h)

theorem exampleDetB_isMinimal : exampleDetB.IsMinimal :=
  (isReduced_iff_isMinimal_of_isDetermined exampleDetB_isDetermined).1 exampleDetB_isReduced

private theorem exampleDetObsA_resultVector_rel (y : List Bool) (x : List Unit) :
    exampleDetObsA.resultVector y x 0 = exampleDetB.resultVector y x 0 ∧
      exampleDetObsA.resultVector y x 1 = exampleDetB.resultVector y x 1 ∧
      exampleDetObsA.resultVector y x 2 =
        (1 / 2 : ℝ) * exampleDetB.resultVector y x 0 +
          (1 / 2 : ℝ) * exampleDetB.resultVector y x 1 := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => refine ⟨by simp, by simp, by simp; norm_num⟩
    | cons _ _ => exact ⟨by simp, by simp, by simp⟩
  | cons b y' ih =>
    cases x with
    | nil => exact ⟨by simp, by simp, by simp⟩
    | cons a x' =>
      obtain ⟨h0, h1, _⟩ := ih x'
      refine ⟨?_, ?_, ?_⟩
      · rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply]
        cases b <;> simp [Fin.sum_univ_three, Fin.sum_univ_two, h0]
      · rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply]
        cases b <;> simp [Fin.sum_univ_three, Fin.sum_univ_two, h1]
      · rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply,
          resultVector_cons_cons_apply]
        cases b <;> simp [Fin.sum_univ_three, Fin.sum_univ_two, h0, h1]

theorem exampleDetObsA_not_isMinimal : ¬ exampleDetObsA.IsMinimal :=
  not_isMinimal_of_third_eq_avg fun y x ↦ by
    obtain ⟨h0, h1, h2⟩ := exampleDetObsA_resultVector_rel y x; linarith

/-- Example (Chapter 7, lines 3040–3072): `exampleDetObsA` and `exampleDetB` are equivalent
automata (since `s_1 \equiv t_1`, `s_2 \equiv t_2`, and `s_3 \equiv (1/2, 1/2)` in `B`). -/
theorem exampleDetObsA_automatonEquiv_B : exampleDetObsA.AutomatonEquiv exampleDetB := by
  rw [automatonEquiv_iff_covers, covers_iff_forall_state, covers_iff_forall_state]
  refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
  · fin_cases t
    · exact ⟨StateDistribution.single 0, fun y x ↦ by
        simp [(exampleDetObsA_resultVector_rel y x).1]⟩
    · exact ⟨StateDistribution.single 1, fun y x ↦ by
        simp [(exampleDetObsA_resultVector_rel y x).2.1]⟩
  · fin_cases s
    · exact ⟨StateDistribution.single 0, fun y x ↦ by
        simp [(exampleDetObsA_resultVector_rel y x).1]⟩
    · exact ⟨StateDistribution.single 1, fun y x ↦ by
        simp [(exampleDetObsA_resultVector_rel y x).2.1]⟩
    · let π : StateDistribution (Fin 2) :=
        { toFun := ![1 / 2, 1 / 2]
          nonneg := fun u ↦ by fin_cases u <;> norm_num
          sum_eq_one := by simp; norm_num }
      refine ⟨π, fun y x ↦ ?_⟩
      rw [distResult_single, distResult_def, Fin.sum_univ_two]
      exact (exampleDetObsA_resultVector_rel y x).2.2.symm

/-- Disproof witnessing the source erratum at line 3057: `exampleDetObsA` and `exampleDetB` are
not `S`-equivalent, since state `2` (`s_3`) of `exampleDetObsA` emits `b` with probability `1/2`,
whereas states `0` and `1` of `exampleDetB` emit `b` with probabilities `1` and `0`. -/
theorem exampleDetObsA_not_sEquiv_B : ¬ exampleDetObsA.SEquiv exampleDetB := by
  intro h
  obtain ⟨t, ht⟩ := (sEquiv_iff exampleDetObsA exampleDetB).1 h |>.1 2
  have hval := ht [false] [()]
  fin_cases t <;>
    simp [resultVector_cons_cons_apply, Fin.sum_univ_three, Fin.sum_univ_two] at hval

end Determined

end StochasticAutomaton

end Papers.arxiv_2103_14423
