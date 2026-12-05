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

public import Papers.arxiv_2103_14423.Coverings
public import Papers.arxiv_2103_14423.Observability

/-!
# Stochastic Mealy and Moore Automata

This module formalizes Chapter 8 ("Stochastic Mealy and Moore Automata") of Cakir, Saleemi, and
Zimmermann, *On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, lines 3076–3246):

- **Stochastic Mealy automata (`IsMealyWith`, `IsMealy`)**: independence factorization
  `p(b, s' \mid a, s) = p_1(b \mid a, s) \cdot p_2(s' \mid a, s)`, marginal characterization
  (`isMealy_iff_mul_marginals`), inclusion of state-determined and output-determined automata
  (`IsStateDetermined.isMealy`, `IsOutputDetermined.isMealy`), equivalence of observability and
  state-determinism for Mealy automata (`isObservable_iff_isStateDetermined_of_isMealy`), closure
  under quotient reduction (`IsMealy.reduce`, `exists_isReduced_isMealy_sEquiv`), and the Chapter 8
  worked example (`exampleMealyA`).
- **Stochastic Moore automata (`IsMooreWith`, `IsMoore`)**: factorization
  `p(b, s' \mid a, s) = \mu(b \mid s') \cdot p'(s' \mid a, s)`, universality theorem constructing
  an `S`-equivalent stochastic Moore automaton (`mooreAutomaton`) via an `S`-epimorphism
  (`isMoore_mooreAutomaton`, `isSEpi_mooreAutomaton_snd`, `sEquiv_mooreAutomaton`,
  `exists_isMoore_sEquiv`, `exists_isMoore_sEquiv_of_nonempty_input`), and the closing remark
  separating Mealy automata from general stochastic automata (`exists_not_isMealy`,
  `exampleDetObsA_not_sEquiv_isMealy`).

## Main declarations

- `StochasticAutomaton.IsMealyWith`, `StochasticAutomaton.IsMealy`,
  `StochasticAutomaton.isMealy_iff_mul_marginals`,
  `StochasticAutomaton.IsStateDetermined.isMealy`,
  `StochasticAutomaton.IsOutputDetermined.isMealy`,
  `StochasticAutomaton.isObservable_iff_isStateDetermined_of_isMealy`,
  `StochasticAutomaton.IsMealy.reduce`,
  `StochasticAutomaton.exists_isReduced_isMealy_sEquiv`,
  `StochasticAutomaton.mealy_reduce_p₂_rep_dependent`,
  `StochasticAutomaton.exampleMealyA`.
- `StochasticAutomaton.IsMooreWith`, `StochasticAutomaton.IsMoore`,
  `StochasticAutomaton.mooreAutomaton`, `StochasticAutomaton.isMoore_mooreAutomaton`,
  `StochasticAutomaton.isSEpi_mooreAutomaton_snd`,
  `StochasticAutomaton.sEquiv_mooreAutomaton`,
  `StochasticAutomaton.exists_isMoore_sEquiv`,
  `StochasticAutomaton.nonempty_output_of_nonempty_input`,
  `StochasticAutomaton.exists_isMoore_sEquiv_of_nonempty_input`,
  `StochasticAutomaton.exists_not_isMealy`,
  `StochasticAutomaton.exampleDetObsA_not_isMealy`,
  `StochasticAutomaton.exampleDetObsA_not_sEquiv_isMealy`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 8, lines 3076–3246):
  - Stochastic Mealy definition (L3082–3091): `IsMealyWith`, `IsMealy`,
    `isMealy_iff_mul_marginals`.
  - Proposition 1 (L3093–3109): `IsStateDetermined.isMealy`, `IsOutputDetermined.isMealy`.
  - Proposition 2 (L3111–3127): `isObservable_iff_isStateDetermined_of_isMealy`.
  - Proposition 3 (L3129–3151): `IsMealy.reduce`, `exists_isReduced_isMealy_sEquiv`,
    `mealy_reduce_p₂_rep_dependent`.
  - Example (L3153–3183): `exampleMealyA`, `exampleMealyA_isMealy`,
    `exampleMealyA_stepMatrix_false`, `exampleMealyA_stepMatrix_true`,
    `exampleMealyA_inputMatrix`.
  - Stochastic Moore definition (L3186–3193): `IsMooreWith`, `IsMoore`.
  - Theorem (L3199–3240): `mooreAutomaton`, `isMoore_mooreAutomaton`,
    `isSEpi_mooreAutomaton_snd`, `sEquiv_mooreAutomaton`, `exists_isMoore_sEquiv`,
    `nonempty_output_of_nonempty_input`, `exists_isMoore_sEquiv_of_nonempty_input`.
  - Closing Remark (L3245): `exists_not_isMealy`, `exampleDetObsA_not_isMealy`,
    `exampleDetObsA_not_sEquiv_isMealy`.

## Formalization Notes

- Chapter 8, Proposition 3 proof (lines 3143–3149, `arXiv:2103.14423v1`): line 3147 asserts that
  both `p_{1,B}(b \mid a, Z_i) = p_{1,A}(b \mid a, z_i)` and
  `p_{2,B}(Z_j \mid a, Z_i) = \sum_{z \in Z_j} p_{2,A}(z \mid a, z_i)` are independent of the
  chosen representative `z_i \in Z_i` (also writing `y` for `a` in lines 3144, 3146, 3149). While
  `p_{1,A}(b \mid a, z_i)` is indeed representative-independent (`IsMealyWith.p₁_eq_of_stateEquiv`),
  `\sum_{z \in Z_j} p_{2,A}(z \mid a, z_i)` can depend on the choice of `z_i \in Z_i` when
  equivalence-class result vectors are linearly dependent (`mealy_reduce_p₂_rep_dependent`). Fixing
  a representative `q.rep` for each class `q` yields a valid reduced `S`-equivalent stochastic
  Mealy automaton `A.reduce`, so Proposition 3 itself holds unconditionally (`IsMealy.reduce`,
  `exists_isReduced_isMealy_sEquiv`).
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2103_14423

namespace StochasticAutomaton

section StochasticMealy

universe u
variable {S : Type u} {α Ω : Type*} [Fintype S] [Fintype Ω]

/-- A stochastic automaton `A` is a stochastic Mealy automaton with conditional output distribution
`p₁(· \mid a, s)` and state transition distribution `p₂(· \mid a, s)` if
`p(b, s' \mid a, s) = p₁(b \mid a, s) \cdot p₂(s' \mid a, s)` for all `a, b, s, s'`. -/
def IsMealyWith (A : StochasticAutomaton S α Ω)
    (p₁ : Ω → α → S → ℝ) (p₂ : S → α → S → ℝ) : Prop :=
  (∀ b a s, 0 ≤ p₁ b a s) ∧
  (∀ a s, ∑ b : Ω, p₁ b a s = 1) ∧
  (∀ s' a s, 0 ≤ p₂ s' a s) ∧
  (∀ a s, ∑ s' : S, p₂ s' a s = 1) ∧
  ∀ a b s s', A.p b s' a s = p₁ b a s * p₂ s' a s

theorem isMealyWith_def (A : StochasticAutomaton S α Ω)
    (p₁ : Ω → α → S → ℝ) (p₂ : S → α → S → ℝ) :
    A.IsMealyWith p₁ p₂ ↔
      (∀ b a s, 0 ≤ p₁ b a s) ∧
      (∀ a s, ∑ b : Ω, p₁ b a s = 1) ∧
      (∀ s' a s, 0 ≤ p₂ s' a s) ∧
      (∀ a s, ∑ s' : S, p₂ s' a s = 1) ∧
      ∀ a b s s', A.p b s' a s = p₁ b a s * p₂ s' a s := Iff.rfl

/-- A stochastic automaton `A` is a stochastic Mealy automaton if its one-step transition
probabilities factor as independent conditional output and state distributions. -/
def IsMealy (A : StochasticAutomaton S α Ω) : Prop :=
  ∃ p₁ p₂, A.IsMealyWith p₁ p₂

theorem isMealy_def (A : StochasticAutomaton S α Ω) :
    A.IsMealy ↔ ∃ p₁ p₂, A.IsMealyWith p₁ p₂ := Iff.rfl

theorem IsMealyWith.eq_stepResultVector {A : StochasticAutomaton S α Ω}
    {p₁ : Ω → α → S → ℝ} {p₂ : S → α → S → ℝ} (h : A.IsMealyWith p₁ p₂)
    (b : Ω) (a : α) (s : S) :
    p₁ b a s = A.stepResultVector b a s := by
  obtain ⟨_, _, _, hp₂_sum, hfac⟩ := h
  rw [stepResultVector_apply]
  calc p₁ b a s = p₁ b a s * ∑ s' : S, p₂ s' a s := by rw [hp₂_sum a s, mul_one]
    _ = ∑ s' : S, p₁ b a s * p₂ s' a s := Finset.mul_sum _ _ _
    _ = ∑ s' : S, A.p b s' a s := Finset.sum_congr rfl fun s' _ ↦ (hfac a b s s').symm

theorem IsMealyWith.eq_inputMatrix {A : StochasticAutomaton S α Ω}
    {p₁ : Ω → α → S → ℝ} {p₂ : S → α → S → ℝ} (h : A.IsMealyWith p₁ p₂)
    (s' : S) (a : α) (s : S) :
    p₂ s' a s = A.inputMatrix a s s' := by
  obtain ⟨_, hp₁_sum, _, _, hfac⟩ := h
  rw [inputMatrix_apply]
  calc p₂ s' a s = (∑ b : Ω, p₁ b a s) * p₂ s' a s := by rw [hp₁_sum a s, one_mul]
    _ = ∑ b : Ω, p₁ b a s * p₂ s' a s := Finset.sum_mul _ _ _
    _ = ∑ b : Ω, A.p b s' a s := Finset.sum_congr rfl fun b _ ↦ (hfac a b s s').symm

/-- Marginal characterization of stochastic Mealy automata: `A` is Mealy if and only if
`p(b, s' \mid a, s) = \eta(b \mid a)(s) \cdot P(a)_{s, s'}` for all `a, b, s, s'`. -/
theorem isMealy_iff_mul_marginals (A : StochasticAutomaton S α Ω) :
    A.IsMealy ↔ ∀ a b s s', A.p b s' a s = A.stepResultVector b a s * A.inputMatrix a s s' := by
  refine ⟨fun ⟨p₁, p₂, h⟩ a b s s' ↦ ?_, fun h ↦ ?_⟩
  · rw [← h.eq_stepResultVector b a s, ← h.eq_inputMatrix s' a s]
    exact h.2.2.2.2 a b s s'
  · refine ⟨fun b a s ↦ A.stepResultVector b a s, fun s' a s ↦ A.inputMatrix a s s', ?_, ?_, ?_,
      ?_, h⟩
    · intro b a s
      dsimp only
      rw [stepResultVector_apply]
      exact Finset.sum_nonneg fun s' _ ↦ A.nonneg b s' a s
    · intro a s
      simp_rw [stepResultVector_apply]
      exact A.sum_prob a s
    · intro s' a s
      dsimp only
      rw [inputMatrix_apply]
      exact Finset.sum_nonneg fun b _ ↦ A.nonneg b s' a s
    · intro a s
      simp_rw [inputMatrix_apply]
      rw [Finset.sum_comm]
      exact A.sum_prob a s

/-- In a stochastic Mealy automaton, the conditional output probability `p₁(b \mid a, s)` depends
only on the equivalence class of `s`. -/
theorem IsMealyWith.p₁_eq_of_stateEquiv {A : StochasticAutomaton S α Ω}
    {p₁ : Ω → α → S → ℝ} {p₂ : S → α → S → ℝ} (h : A.IsMealyWith p₁ p₂)
    {s₁ s₂ : S} (heq : A.StateEquiv A s₁ s₂) (b : Ω) (a : α) :
    p₁ b a s₁ = p₁ b a s₂ := by
  rw [h.eq_stepResultVector, h.eq_stepResultVector]
  simpa [resultVector_singleton] using heq [b] [a]

/-- In a stochastic Mealy automaton, two-step output probabilities factor as the first-step output
probability times the expected second-step output probability over the next state. -/
theorem IsMealyWith.resultVector_two {A : StochasticAutomaton S α Ω}
    {p₁ : Ω → α → S → ℝ} {p₂ : S → α → S → ℝ} (h : A.IsMealyWith p₁ p₂)
    (b₁ b₂ : Ω) (a₁ a₂ : α) (s : S) :
    A.resultVector [b₁, b₂] [a₁, a₂] s =
      p₁ b₁ a₁ s * ∑ s' : S, p₂ s' a₁ s * A.stepResultVector b₂ a₂ s' := by
  rw [resultVector_cons_cons_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [resultVector_singleton, h.2.2.2.2 a₁ b₁ s s', mul_assoc]

/-- Proposition 1, part 1 (Chapter 8, lines 3093–3103): every state-determined stochastic automaton
is a stochastic Mealy automaton. -/
theorem IsStateDetermined.isMealy {A : StochasticAutomaton S α Ω}
    (h : A.IsStateDetermined) : A.IsMealy := by
  classical
  obtain ⟨δ, hδ⟩ := (isStateDetermined_def A).1 h
  refine ⟨fun b a s ↦ A.p b (δ a s) a s, fun s' a s ↦ if s' = δ a s then 1 else 0,
    fun b a s ↦ A.nonneg b (δ a s) a s, fun a s ↦ hδ a s, fun s' a s ↦ ?_,
    fun a s ↦ by simp, fun a b s s' ↦ ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · by_cases hs : s' = δ a s
    · subst hs; simp
    · simp [hs, hδ.p_eq_zero_of_ne hs b]

/-- Proposition 1, part 2 (Chapter 8, lines 3095–3109): every output-determined stochastic automaton
is a stochastic Mealy automaton. -/
theorem IsOutputDetermined.isMealy {A : StochasticAutomaton S α Ω}
    (h : A.IsOutputDetermined) : A.IsMealy := by
  classical
  obtain ⟨lam, hlam⟩ := (isOutputDetermined_def A).1 h
  refine ⟨fun b a s ↦ if b = lam a s then 1 else 0, fun s' a s ↦ A.p (lam a s) s' a s,
    fun b a s ↦ ?_, fun a s ↦ by simp, fun s' a s ↦ A.nonneg (lam a s) s' a s,
    fun a s ↦ hlam a s, fun a b s s' ↦ ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · by_cases hb : b = lam a s
    · subst hb; simp
    · simp [hb, hlam.p_eq_zero_of_ne hb s']

/-- Proposition 2 (Chapter 8, lines 3111–3127): a stochastic Mealy automaton is observable if and
only if it is state-determined. -/
theorem isObservable_iff_isStateDetermined_of_isMealy {A : StochasticAutomaton S α Ω}
    (hM : A.IsMealy) : A.IsObservable ↔ A.IsStateDetermined := by
  refine ⟨fun hObs ↦ ?_, IsStateDetermined.isObservable⟩
  obtain ⟨p₁, p₂, hp₁_nonneg, hp₁_sum, hp₂_nonneg, hp₂_sum, hfac⟩ := hM
  obtain ⟨γ, hγ⟩ := (isObservable_def A).1 hObs
  have hex : ∀ a s, ∃ s' : S, ∑ b : Ω, A.p b s' a s = 1 := fun a s ↦ by
    have hne : ∑ b : Ω, p₁ b a s ≠ 0 := by rw [hp₁_sum a s]; exact one_ne_zero
    obtain ⟨b₀, _, hb₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨γ b₀ a s, ?_⟩
    have hp₂_zero : ∀ s' : S, s' ≠ γ b₀ a s → p₂ s' a s = 0 := fun s' hs' ↦ by
      by_contra hne2
      have hne_p : A.p b₀ s' a s ≠ 0 := by
        rw [hfac a b₀ s s']
        exact mul_ne_zero hb₀ hne2
      exact hs' (hγ a b₀ s s' hne_p)
    have hp₂_one : p₂ (γ b₀ a s) a s = 1 := by
      have hsum := hp₂_sum a s
      rw [Finset.sum_eq_single (γ b₀ a s) (fun s' _ hs' ↦ hp₂_zero s' hs')
        (fun hmem ↦ (hmem (Finset.mem_univ _)).elim)] at hsum
      exact hsum
    calc ∑ b : Ω, A.p b (γ b₀ a s) a s
        = ∑ b : Ω, p₁ b a s * p₂ (γ b₀ a s) a s :=
          Finset.sum_congr rfl fun b _ ↦ hfac a b s (γ b₀ a s)
      _ = ∑ b : Ω, p₁ b a s := by simp [hp₂_one]
      _ = 1 := hp₁_sum a s
  choose δ hδ using hex
  exact ⟨δ, hδ⟩

/-- Proposition 3 (Chapter 8, lines 3129–3151): the quotient reduction `A.reduce` of a stochastic
Mealy automaton is a stochastic Mealy automaton. -/
theorem IsMealy.reduce {A : StochasticAutomaton S α Ω} (hM : A.IsMealy) :
    A.reduce.IsMealy := by
  classical
  obtain ⟨p₁, p₂, hp₁_nonneg, hp₁_sum, hp₂_nonneg, hp₂_sum, hfac⟩ := hM
  refine ⟨fun b a q ↦ p₁ b a q.rep,
    fun q' a q ↦ ∑ s' : S, if ReducedState.mk A s' = q' then p₂ s' a q.rep else 0,
    fun b a q ↦ hp₁_nonneg b a q.rep, fun a q ↦ hp₁_sum a q.rep, fun q' a q ↦ ?_,
    fun a q ↦ ?_, fun a b q q' ↦ ?_⟩
  · refine Finset.sum_nonneg fun s' _ ↦ ?_
    split_ifs
    · exact hp₂_nonneg s' a q.rep
    · exact le_rfl
  · calc ∑ q' : ReducedState A,
            ∑ s' : S, (if ReducedState.mk A s' = q' then p₂ s' a q.rep else 0)
        = ∑ s' : S, ∑ q' : ReducedState A,
            (if q' = ReducedState.mk A s' then p₂ s' a q.rep else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
          simp only [eq_comm]
      _ = ∑ s' : S, p₂ s' a q.rep := by simp
      _ = 1 := hp₂_sum a q.rep
  · rw [reduce_p, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    split_ifs
    · exact hfac a b q.rep s'
    · rw [mul_zero]

/-- Proposition 3 (Chapter 8, lines 3129–3151): every stochastic Mealy automaton is `S`-equivalent
to a reduced stochastic Mealy automaton. -/
theorem exists_isReduced_isMealy_sEquiv {A : StochasticAutomaton S α Ω} (hM : A.IsMealy) :
    ∃ (S' : Type u) (_ : Fintype S') (B : StochasticAutomaton S' α Ω),
      B.IsReduced ∧ B.IsMealy ∧ A.SEquiv B :=
  ⟨ReducedState A, A.instFintypeReducedState, A.reduce, A.isReduced_reduce, hM.reduce,
    A.sEquiv_reduce⟩

/-- Counterexample witnessing the proof-step erratum at line 3147 of `arXiv:2103.14423v1`: there
exists a stochastic Mealy automaton with equivalent states `s₁, s₂` and a singleton equivalence
class `{t}` whose summed transition probability `\sum_{z \equiv t} p_2(z \mid a, s_i)` differs for
`s₁` and `s₂`. -/
theorem mealy_reduce_p₂_rep_dependent :
    ∃ (A : StochasticAutomaton (Fin 5) Unit Bool)
      (p₁ : Bool → Unit → Fin 5 → ℝ) (p₂ : Fin 5 → Unit → Fin 5 → ℝ)
      (s₁ s₂ t : Fin 5),
      A.IsMealyWith p₁ p₂ ∧ A.StateEquiv A s₁ s₂ ∧
      (∀ z : Fin 5, A.StateEquiv A z t ↔ z = t) ∧
      p₂ t () s₁ ≠ p₂ t () s₂ := by
  let p₁ : Bool → Unit → Fin 5 → ℝ := fun b _ s ↦
    match b, s with
    | false, 0 => 1
    | true, 0 => 0
    | false, 1 => 0
    | true, 1 => 1
    | false, 2 => 1 / 2
    | true, 2 => 1 / 2
    | false, 3 => 1 / 3
    | true, 3 => 2 / 3
    | false, 4 => 1 / 3
    | true, 4 => 2 / 3
  let p₂ : Fin 5 → Unit → Fin 5 → ℝ := fun s' _ s ↦
    match s, s' with
    | 0, 0 | 1, 0 | 2, 0 | 3, 2 => 1
    | 4, 0 | 4, 1 => 1 / 2
    | _, _ => 0
  have hp₁_nonneg : ∀ b a s, 0 ≤ p₁ b a s := fun b _ s ↦ by
    cases b <;> fin_cases s <;> norm_num [p₁]
  have hp₁_sum : ∀ a s, ∑ b : Bool, p₁ b a s = 1 := fun _ s ↦ by
    fin_cases s <;> simp [p₁] <;> norm_num
  have hp₂_nonneg : ∀ s' a s, 0 ≤ p₂ s' a s := fun s' _ s ↦ by
    fin_cases s <;> fin_cases s' <;> norm_num [p₂]
  have hp₂_sum : ∀ a s, ∑ s' : Fin 5, p₂ s' a s = 1 := fun _ s ↦ by
    fin_cases s <;> simp [Fin.sum_univ_five, p₂]; norm_num
  let A : StochasticAutomaton (Fin 5) Unit Bool :=
    { nonempty := ⟨0⟩
      p := fun b s' a s ↦ p₁ b a s * p₂ s' a s
      nonneg := fun b s' a s ↦ mul_nonneg (hp₁_nonneg b a s) (hp₂_nonneg s' a s)
      sum_prob := fun a s ↦ by
        simp_rw [← Finset.mul_sum, hp₂_sum a s, mul_one]
        exact hp₁_sum a s }
  have hAp : ∀ b s' a s, A.p b s' a s = p₁ b a s * p₂ s' a s := fun _ _ _ _ ↦ rfl
  have hM : A.IsMealyWith p₁ p₂ := ⟨hp₁_nonneg, hp₁_sum, hp₂_nonneg, hp₂_sum, fun _ _ _ _ ↦ rfl⟩
  have h2 : ∀ y x, A.resultVector y x 2 =
      (1 / 2) * A.resultVector y x 0 + (1 / 2) * A.resultVector y x 1 := fun y x ↦ by
    cases y with
    | nil => cases x <;> simp; norm_num
    | cons b y' =>
      cases x with
      | nil => simp
      | cons a x' =>
        simp only [resultVector_cons_cons_apply, Fin.sum_univ_five, hAp]
        cases b <;> simp [p₁, p₂]
  refine ⟨A, p₁, p₂, 3, 4, 2, hM, ?_, ?_, by norm_num [p₂]⟩
  · intro y x
    cases y with
    | nil => cases x <;> simp
    | cons b y' =>
      cases x with
      | nil => simp
      | cons a x' =>
        simp only [resultVector_cons_cons_apply, Fin.sum_univ_five, hAp]
        rw [h2 y' x']
        cases b <;> simp [p₁, p₂] <;> ring
  · intro z
    refine ⟨fun hz ↦ ?_, fun hzt ↦ hzt ▸ fun _ _ ↦ rfl⟩
    have hstep := hz [false] [()]
    simp only [resultVector_singleton] at hstep
    rw [← hM.eq_stepResultVector, ← hM.eq_stepResultVector] at hstep
    fin_cases z <;> simp [p₁] at hstep ⊢

/-- Output conditional probabilities `p₁(b \mid a, s)` for the Chapter 8 Mealy example
(lines 3153–3183). -/
noncomputable def exampleMealyP₁ (b : Bool) (_ : Unit) (s : Fin 2) : ℝ :=
  match b, s with
  | false, 0 => 1 / 2
  | true, 0 => 1 / 2
  | false, 1 => 1 / 4
  | true, 1 => 3 / 4

/-- State transition conditional probabilities `p₂(s' \mid a, s)` for the Chapter 8 Mealy example
(lines 3153–3183). -/
noncomputable def exampleMealyP₂ (s' : Fin 2) (_ : Unit) (s : Fin 2) : ℝ :=
  match s, s' with
  | 0, 0 => 1 / 3
  | 0, 1 => 2 / 3
  | 1, 0 => 1 / 5
  | 1, 1 => 4 / 5

/-- Two-state stochastic Mealy automaton `A` from the Chapter 8 worked example
(lines 3153–3183). -/
noncomputable def exampleMealyA : StochasticAutomaton (Fin 2) Unit Bool where
  nonempty := ⟨0⟩
  p b s' a s := exampleMealyP₁ b a s * exampleMealyP₂ s' a s
  nonneg b s' _ s := by
    cases b <;> fin_cases s <;> fin_cases s' <;> norm_num [exampleMealyP₁, exampleMealyP₂]
  sum_prob _ s := by
    fin_cases s <;> simp [Fin.sum_univ_two, exampleMealyP₁, exampleMealyP₂] <;> norm_num

@[simp]
theorem exampleMealyA_p (b : Bool) (s' : Fin 2) (a : Unit) (s : Fin 2) :
    exampleMealyA.p b s' a s = exampleMealyP₁ b a s * exampleMealyP₂ s' a s := rfl

theorem exampleMealyA_isMealyWith :
    exampleMealyA.IsMealyWith exampleMealyP₁ exampleMealyP₂ := by
  refine ⟨fun b _ s ↦ ?_, fun _ s ↦ ?_, fun s' _ s ↦ ?_, fun _ s ↦ ?_, fun _ _ _ _ ↦ rfl⟩
  · cases b <;> fin_cases s <;> norm_num [exampleMealyP₁]
  · fin_cases s <;> simp [exampleMealyP₁] <;> norm_num
  · fin_cases s <;> fin_cases s' <;> norm_num [exampleMealyP₂]
  · fin_cases s <;> simp [Fin.sum_univ_two, exampleMealyP₂] <;> norm_num

theorem exampleMealyA_isMealy : exampleMealyA.IsMealy :=
  ⟨exampleMealyP₁, exampleMealyP₂, exampleMealyA_isMealyWith⟩

/-- Substochastic transition matrix `P(b \mid a)` in the Chapter 8 Mealy example
(lines 3165–3168). -/
theorem exampleMealyA_stepMatrix_false :
    exampleMealyA.stepMatrix false () = ![![1 / 6, 1 / 3], ![1 / 20, 1 / 5]] := by
  ext s s'
  fin_cases s <;> fin_cases s' <;>
    simp [stepMatrix_apply, exampleMealyP₁, exampleMealyP₂] <;> norm_num

/-- Substochastic transition matrix `P(c \mid a)` in the Chapter 8 Mealy example
(lines 3170–3173). -/
theorem exampleMealyA_stepMatrix_true :
    exampleMealyA.stepMatrix true () = ![![1 / 6, 1 / 3], ![3 / 20, 3 / 5]] := by
  ext s s'
  fin_cases s <;> fin_cases s' <;>
    simp [stepMatrix_apply, exampleMealyP₁, exampleMealyP₂] <;> norm_num

/-- Stochastic transition matrix `P(a)` in the Chapter 8 Mealy example (lines 3177–3180). -/
theorem exampleMealyA_inputMatrix :
    exampleMealyA.inputMatrix () = ![![1 / 3, 2 / 3], ![1 / 5, 4 / 5]] := by
  ext s s'
  fin_cases s <;> fin_cases s' <;>
    simp [inputMatrix_apply, exampleMealyP₁, exampleMealyP₂] <;> norm_num

end StochasticMealy

section StochasticMoore

variable {S α Ω : Type*} [Fintype S] [Fintype Ω]

/-- A stochastic automaton `A` is a stochastic Moore automaton with state-output distribution
`\mu(· \mid s')` and state transition distribution `p'(· \mid a, s)` if
`p(b, s' \mid a, s) = \mu(b \mid s') \cdot p'(s' \mid a, s)` for all `a, b, s, s'`. -/
def IsMooreWith (A : StochasticAutomaton S α Ω)
    (μ : Ω → S → ℝ) (p' : S → α → S → ℝ) : Prop :=
  (∀ b s, 0 ≤ μ b s) ∧
  (∀ s, ∑ b : Ω, μ b s = 1) ∧
  (∀ s' a s, 0 ≤ p' s' a s) ∧
  (∀ a s, ∑ s' : S, p' s' a s = 1) ∧
  ∀ a b s s', A.p b s' a s = μ b s' * p' s' a s

theorem isMooreWith_def (A : StochasticAutomaton S α Ω)
    (μ : Ω → S → ℝ) (p' : S → α → S → ℝ) :
    A.IsMooreWith μ p' ↔
      (∀ b s, 0 ≤ μ b s) ∧
      (∀ s, ∑ b : Ω, μ b s = 1) ∧
      (∀ s' a s, 0 ≤ p' s' a s) ∧
      (∀ a s, ∑ s' : S, p' s' a s = 1) ∧
      ∀ a b s s', A.p b s' a s = μ b s' * p' s' a s := Iff.rfl

/-- A stochastic automaton `A` is a stochastic Moore automaton if its transition probabilities
factor as `\mu(b \mid s') \cdot p'(s' \mid a, s)` for conditional distributions `\mu` and `p'`. -/
def IsMoore (A : StochasticAutomaton S α Ω) : Prop :=
  ∃ μ p', A.IsMooreWith μ p'

theorem isMoore_def (A : StochasticAutomaton S α Ω) :
    A.IsMoore ↔ ∃ μ p', A.IsMooreWith μ p' := Iff.rfl

theorem IsMooreWith.eq_inputMatrix {A : StochasticAutomaton S α Ω}
    {μ : Ω → S → ℝ} {p' : S → α → S → ℝ} (h : A.IsMooreWith μ p')
    (s' : S) (a : α) (s : S) :
    p' s' a s = A.inputMatrix a s s' := by
  obtain ⟨_, hμ_sum, _, _, hfac⟩ := h
  rw [inputMatrix_apply]
  calc p' s' a s = (∑ b : Ω, μ b s') * p' s' a s := by rw [hμ_sum s', one_mul]
    _ = ∑ b : Ω, μ b s' * p' s' a s := Finset.sum_mul _ _ _
    _ = ∑ b : Ω, A.p b s' a s := Finset.sum_congr rfl fun b _ ↦ (hfac a b s s').symm

/-- Associated stochastic Moore automaton `B` on state space `\Omega \times S` constructed in the
proof of the Chapter 8 Moore universality theorem (lines 3205–3239). -/
noncomputable def mooreAutomaton [Nonempty Ω] (A : StochasticAutomaton S α Ω) :
    StochasticAutomaton (Ω × S) α Ω where
  nonempty := ⟨(‹Nonempty Ω›.some, A.nonempty.some)⟩
  p b₂ s₁' a s₀' := by
    classical
    exact if s₁'.1 = b₂ then A.p s₁'.1 s₁'.2 a s₀'.2 else 0
  nonneg b₂ s₁' a s₀' := by
    classical
    split_ifs
    · exact A.nonneg s₁'.1 s₁'.2 a s₀'.2
    · exact le_rfl
  sum_prob a s₀' := by
    classical
    simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ b₂ : Ω,
        ∑ b₁ : Ω, ∑ s₁ : S, (if b₁ = b₂ then A.p b₁ s₁ a s₀'.2 else 0) =
          ∑ s₁ : S, A.p b₂ s₁ a s₀'.2 := fun b₂ ↦ by
      calc ∑ b₁ : Ω, ∑ s₁ : S, (if b₁ = b₂ then A.p b₁ s₁ a s₀'.2 else 0)
          = ∑ b₁ : Ω, (if b₁ = b₂ then ∑ s₁ : S, A.p b₁ s₁ a s₀'.2 else 0) :=
            Finset.sum_congr rfl fun b₁ _ ↦ by split_ifs <;> simp
        _ = ∑ s₁ : S, A.p b₂ s₁ a s₀'.2 := by simp
    simp_rw [hinner]
    exact A.sum_prob a s₀'.2

@[simp]
theorem mooreAutomaton_p [Nonempty Ω] [DecidableEq Ω] (A : StochasticAutomaton S α Ω)
    (b₂ : Ω) (s₁' : Ω × S) (a : α) (s₀' : Ω × S) :
    A.mooreAutomaton.p b₂ s₁' a s₀' = if s₁'.1 = b₂ then A.p s₁'.1 s₁'.2 a s₀'.2 else 0 := by
  simp only [mooreAutomaton]
  split_ifs <;> rfl

theorem mooreAutomaton_p_eq [Nonempty Ω] (A : StochasticAutomaton S α Ω)
    (b : Ω) (s₁ : S) (a : α) (s₀' : Ω × S) :
    A.mooreAutomaton.p b (b, s₁) a s₀' = A.p b s₁ a s₀'.2 := by
  classical
  simp

theorem mooreAutomaton_p_ne [Nonempty Ω] (A : StochasticAutomaton S α Ω)
    {b₁ b₂ : Ω} (hne : b₁ ≠ b₂) (s₁ : S) (a : α) (s₀' : Ω × S) :
    A.mooreAutomaton.p b₂ (b₁, s₁) a s₀' = 0 := by
  classical
  simp [hne]

/-- Explicit deterministic-output Moore factorization of `A.mooreAutomaton` (lines 3215–3228). -/
theorem isMooreWith_mooreAutomaton [Nonempty Ω] [DecidableEq Ω] (A : StochasticAutomaton S α Ω) :
    A.mooreAutomaton.IsMooreWith
      (fun b₂ s₁' ↦ if s₁'.1 = b₂ then 1 else 0)
      (fun s₁' a s₀' ↦ A.p s₁'.1 s₁'.2 a s₀'.2) := by
  refine ⟨fun b₂ s₁' ↦ ?_, fun s₁' ↦ ?_, fun s₁' a s₀' ↦ A.nonneg s₁'.1 s₁'.2 a s₀'.2,
    fun a s₀' ↦ ?_, fun a b₂ s₀' s₁' ↦ ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp [eq_comm]
  · rw [Fintype.sum_prod_type]
    exact A.sum_prob a s₀'.2
  · rw [mooreAutomaton_p]
    dsimp only
    split_ifs <;> simp

/-- `A.mooreAutomaton` is a stochastic Moore automaton. -/
theorem isMoore_mooreAutomaton [Nonempty Ω] (A : StochasticAutomaton S α Ω) :
    A.mooreAutomaton.IsMoore := by
  classical
  exact ⟨_, _, A.isMooreWith_mooreAutomaton⟩

/-- The projection `Prod.snd : \Omega \times S \to S` is an `S`-epimorphism from `A.mooreAutomaton`
onto `A` (lines 3230–3239). -/
theorem isSEpi_mooreAutomaton_snd [Nonempty Ω] (A : StochasticAutomaton S α Ω) :
    A.mooreAutomaton.IsSEpi A Prod.snd := by
  classical
  refine ⟨?_, fun s ↦ ⟨(‹Nonempty Ω›.some, s), rfl⟩⟩
  rw [isSHom_iff]
  intro a b₂ s₀' s₁'
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  calc A.p b₂ s₁'.2 a s₀'.2
      = ∑ b₁ : Ω, (if b₁ = b₂ then A.p b₁ s₁'.2 a s₀'.2 else 0) := by simp
    _ = ∑ b₁ : Ω, ∑ s₁ : S,
          if s₁ = s₁'.2 then (if b₁ = b₂ then A.p b₁ s₁ a s₀'.2 else 0) else 0 := by
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        simp
    _ = ∑ b₁ : Ω, ∑ s₁ : S,
          if s₁ = s₁'.2 then A.mooreAutomaton.p b₂ (b₁, s₁) a s₀' else 0 := by
        refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
        simp

/-- Every stochastic automaton `A` over a nonempty output alphabet is `S`-equivalent to
`A.mooreAutomaton`. -/
theorem sEquiv_mooreAutomaton [Nonempty Ω] (A : StochasticAutomaton S α Ω) :
    A.SEquiv A.mooreAutomaton :=
  A.isSEpi_mooreAutomaton_snd.sEquiv.symm

/-- Theorem (Chapter 8, lines 3199–3240): every stochastic automaton over a nonempty output
alphabet is `S`-equivalent to a stochastic Moore automaton. -/
theorem exists_isMoore_sEquiv [Nonempty Ω] (A : StochasticAutomaton S α Ω) :
    ∃ B : StochasticAutomaton (Ω × S) α Ω, B.IsMoore ∧ A.SEquiv B :=
  ⟨A.mooreAutomaton, A.isMoore_mooreAutomaton, A.sEquiv_mooreAutomaton⟩

/-- Whenever the input alphabet `\alpha` is nonempty, the normalization axiom of a stochastic
automaton forces the output alphabet `\Omega` to be nonempty. -/
theorem nonempty_output_of_nonempty_input [Nonempty α] (A : StochasticAutomaton S α Ω) :
    Nonempty Ω := by
  have hne : ∑ b : Ω, ∑ s' : S, A.p b s' ‹Nonempty α›.some A.nonempty.some ≠ 0 := by
    rw [A.sum_prob]
    exact one_ne_zero
  obtain ⟨b, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨b⟩

/-- Corollary of the Chapter 8 Moore universality theorem under a nonempty input alphabet. -/
theorem exists_isMoore_sEquiv_of_nonempty_input [Nonempty α] (A : StochasticAutomaton S α Ω) :
    ∃ B : StochasticAutomaton (Ω × S) α Ω, B.IsMoore ∧ A.SEquiv B := by
  have : Nonempty Ω := A.nonempty_output_of_nonempty_input
  exact A.exists_isMoore_sEquiv

/-- Closing Remark (Chapter 8, line 3245): there exists a two-state stochastic automaton that is
not a stochastic Mealy automaton, because its successor state and emitted output are correlated. -/
theorem exists_not_isMealy : ∃ A : StochasticAutomaton (Fin 2) Unit Bool, ¬ A.IsMealy := by
  let A : StochasticAutomaton (Fin 2) Unit Bool :=
    { nonempty := ⟨0⟩
      p b s' _ _ :=
        match b, s' with
        | false, 0 | true, 1 => 1 / 2
        | _, _ => 0
      nonneg b s' _ _ := by cases b <;> fin_cases s' <;> norm_num
      sum_prob _ _ := by simp [Fin.sum_univ_two]; norm_num }
  refine ⟨A, fun hM ↦ ?_⟩
  have h := (isMealy_iff_mul_marginals A).1 hM () false 0 0
  simp [A, stepResultVector_apply, inputMatrix_apply, Fin.sum_univ_two] at h

/-- `exampleDetObsA` from Chapter 7 is not a stochastic Mealy automaton. -/
theorem exampleDetObsA_not_isMealy : ¬ exampleDetObsA.IsMealy := by
  intro hM
  have h := (isMealy_iff_mul_marginals exampleDetObsA).1 hM () false 2 0
  simp [stepResultVector_apply, inputMatrix_apply, Fin.sum_univ_three] at h

/-- Closing Remark (Chapter 8, line 3245, strong `S`-equivalence form): no stochastic Mealy
automaton (over any finite state space) is `S`-equivalent to `exampleDetObsA`, because any state
of a stochastic Mealy automaton induces a rank-1 product distribution on two-step outputs, whereas
state `2` of `exampleDetObsA` emits `[false, false]` and `[true, true]` with probability `1/2`
each. -/
theorem exampleDetObsA_not_sEquiv_isMealy {S' : Type*} [Fintype S']
    (B : StochasticAutomaton S' Unit Bool) (hB : B.IsMealy) :
    ¬ exampleDetObsA.SEquiv B := by
  intro hEq
  obtain ⟨p₁, p₂, hM⟩ := hB
  obtain ⟨t, ht⟩ := ((sEquiv_iff exampleDetObsA B).1 hEq).1 2
  have hff : B.resultVector [false, false] [(), ()] t = 1 / 2 := by
    rw [← ht [false, false] [() , ()]]
    simp [resultVector_cons_cons_apply, Fin.sum_univ_three]
  have htt : B.resultVector [true, true] [(), ()] t = 1 / 2 := by
    rw [← ht [true, true] [(), ()]]
    simp [resultVector_cons_cons_apply, Fin.sum_univ_three]
  have hft : B.resultVector [false, true] [(), ()] t = 0 := by
    rw [← ht [false, true] [(), ()]]
    simp [resultVector_cons_cons_apply, Fin.sum_univ_three]
  have htf : B.resultVector [true, false] [(), ()] t = 0 := by
    rw [← ht [true, false] [(), ()]]
    simp [resultVector_cons_cons_apply, Fin.sum_univ_three]
  have hdet :
      B.resultVector [false, false] [(), ()] t * B.resultVector [true, true] [(), ()] t =
        B.resultVector [false, true] [(), ()] t * B.resultVector [true, false] [(), ()] t := by
    rw [hM.resultVector_two, hM.resultVector_two, hM.resultVector_two, hM.resultVector_two]
    ring
  rw [hff, htt, hft, htf] at hdet
  norm_num at hdet

end StochasticMoore

end StochasticAutomaton

end Papers.arxiv_2103_14423
