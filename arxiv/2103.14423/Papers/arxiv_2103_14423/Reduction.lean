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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2103_14423.Equivalence

import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Reduction, Finite-Length Equivalence, and Isomorphism of Stochastic Automata

This module formalizes the first half of Chapter 4 ("Reduction") of Cakir, Saleemi, and
Zimmermann, *On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`):

- **Reduced stochastic automata (`StochasticAutomaton.IsReduced`)**: automata having no two
  distinct equivalent states.
- **Uniqueness of state cardinality (`StochasticAutomaton.card_eq_of_isReduced_of_sEquiv`)**:
  any two reduced, `S`-equivalent stochastic automata have the same number of states, canonically
  bijected via state equivalence (`StochasticAutomaton.equivOfIsReducedOfSEquiv`).
- **Quotient reduction (`StochasticAutomaton.reduce`)**: construction of a reduced stochastic
  automaton `S`-equivalent to any given stochastic automaton via equivalence classes of states
  (`StochasticAutomaton.isReduced_reduce`, `StochasticAutomaton.sEquiv_reduce`,
  `StochasticAutomaton.exists_isReduced_sEquiv`).
- **Bounded-length equivalence (`StochasticAutomaton.kDistEquiv_iff_distEquiv`)**: ascending
  chain `V_0 ≤ V_1 ≤ ... ≤ V_A` of subspaces spanned by result vectors, showing two state
  distributions of an `n`-state automaton are equivalent if and only if they are
  `(n - 1)`-equivalent, together with the `(m + n - 1)`-equivalence corollary for two automata
  via direct sum (`StochasticAutomaton.disjointUnion`) and the tightness family
  `StochasticAutomaton.exampleTightBound`.
- **Automaton isomorphism (`StochasticAutomaton.AutomatonIso`)**: state bijections preserving
  transition probabilities, and the 4-state reduction example with two non-isomorphic 3-state
  reduced forms (`exampleRedA`, `exampleRedB`, `exampleRedB'`).

## Main declarations

- `StochasticAutomaton.IsReduced`, `StochasticAutomaton.equivOfIsReducedOfSEquiv`,
  `StochasticAutomaton.card_eq_of_isReduced_of_sEquiv`.
- `StochasticAutomaton.ReducedState`, `StochasticAutomaton.reduce`,
  `StochasticAutomaton.isReduced_reduce`, `StochasticAutomaton.sEquiv_reduce`,
  `StochasticAutomaton.exists_isReduced_sEquiv`.
- `StochasticAutomaton.resultSubspace`, `StochasticAutomaton.fullResultSubspace`,
  `StochasticAutomaton.resultSubspace_eq_full`,
  `StochasticAutomaton.kDistEquiv_iff_distEquiv`,
  `StochasticAutomaton.kStateEquiv_iff_stateEquiv`,
  `StochasticAutomaton.disjointUnion`,
  `StochasticAutomaton.kDistEquiv_iff_distEquiv_add`,
  `StochasticAutomaton.exampleTightBound`.
- `StochasticAutomaton.AutomatonIso`, `StochasticAutomaton.AutomatonIso.sEquiv`,
  `StochasticAutomaton.exampleRedA`, `StochasticAutomaton.exampleRedB`,
  `StochasticAutomaton.exampleRedB'`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 4, lines 1487–1830):
  - Reduced automaton definition (line 1490): `StochasticAutomaton.IsReduced`.
  - Proposition ``: `StochasticAutomaton.equivOfIsReducedOfSEquiv`,
    `StochasticAutomaton.card_eq_of_isReduced_of_sEquiv`.
  - Theorem ``: `StochasticAutomaton.reduce`,
    `StochasticAutomaton.isReduced_reduce`, `StochasticAutomaton.sEquiv_reduce`,
    `StochasticAutomaton.exists_isReduced_sEquiv`.
  - Proposition ``: `StochasticAutomaton.kDistEquiv_iff_distEquiv`,
    `StochasticAutomaton.kStateEquiv_iff_stateEquiv`.
  - Corollary (line 1590): `StochasticAutomaton.disjointUnion`,
    `StochasticAutomaton.kDistEquiv_iff_distEquiv_add`.
  - Tightness Example (line 1606): `StochasticAutomaton.exampleTightBound`,
    `StochasticAutomaton.exampleTightBound_tight`.
  - Example `` and Automaton Isomorphism (lines 1635–1830):
    `StochasticAutomaton.AutomatonIso`, `StochasticAutomaton.exampleRedA`,
    `StochasticAutomaton.exampleRedB`, `StochasticAutomaton.exampleRedB'`,
    `StochasticAutomaton.exampleRedB_not_iso_B'`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2103_14423

namespace StochasticAutomaton

section Reduced

variable {S S₁ S₂ α Ω : Type*} [Fintype S] [Fintype S₁] [Fintype S₂] [Fintype Ω]

/-- A stochastic automaton `A` is reduced if no two distinct states of `A` are equivalent. -/
def IsReduced (A : StochasticAutomaton S α Ω) : Prop :=
  ∀ s₁ s₂ : S, A.StateEquiv A s₁ s₂ → s₁ = s₂

theorem isReduced_def (A : StochasticAutomaton S α Ω) :
    A.IsReduced ↔ ∀ s₁ s₂ : S, A.StateEquiv A s₁ s₂ → s₁ = s₂ :=
  Iff.rfl

theorem isReduced_iff_injective (A : StochasticAutomaton S α Ω) :
    A.IsReduced ↔ Function.Injective (fun s : S ↦ fun y x ↦ A.resultVector y x s) := by
  refine ⟨fun h s₁ s₂ hs ↦ h s₁ s₂ fun y x ↦ congrFun (congrFun hs y) x, fun h s₁ s₂ hs ↦ ?_⟩
  apply h
  ext y x
  exact hs y x

/-- Canonical state-equivalence bijection between two reduced `S`-equivalent stochastic
automata. -/
noncomputable def equivOfIsReducedOfSEquiv
    (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (hA : A.IsReduced) (hB : B.IsReduced) (hAB : A.SEquiv B) : S₁ ≃ S₂ :=
  let h12 : ∀ s₁ : S₁, ∃ s₂ : S₂, A.StateEquiv B s₁ s₂ := ((sEquiv_iff A B).1 hAB).1
  let h21 : ∀ s₂ : S₂, ∃ s₁ : S₁, A.StateEquiv B s₁ s₂ := ((sEquiv_iff A B).1 hAB).2
  { toFun := fun s₁ ↦ Classical.choose (h12 s₁)
    invFun := fun s₂ ↦ Classical.choose (h21 s₂)
    left_inv := fun s₁ ↦ by
      have ha := Classical.choose_spec (h12 s₁)
      have hb := Classical.choose_spec (h21 (Classical.choose (h12 s₁)))
      exact (hA s₁ _ fun y x ↦ (ha y x).trans (hb y x).symm).symm
    right_inv := fun s₂ ↦ by
      have hb := Classical.choose_spec (h21 s₂)
      have ha := Classical.choose_spec (h12 (Classical.choose (h21 s₂)))
      exact hB (Classical.choose (h12 (Classical.choose (h21 s₂)))) s₂
        fun y x ↦ (ha y x).symm.trans (hb y x) }

theorem equivOfIsReducedOfSEquiv_stateEquiv
    (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (hA : A.IsReduced) (hB : B.IsReduced) (hAB : A.SEquiv B) (s₁ : S₁) :
    A.StateEquiv B s₁ (equivOfIsReducedOfSEquiv A B hA hB hAB s₁) :=
  Classical.choose_spec ((sEquiv_iff A B).1 hAB |>.1 s₁)

/-- Proposition ``: if `A` and `B` are reduced and `S`-equivalent stochastic
automata, then their state sets have the same cardinality. -/
theorem card_eq_of_isReduced_of_sEquiv
    {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    (hA : A.IsReduced) (hB : B.IsReduced) (hAB : A.SEquiv B) :
    Fintype.card S₁ = Fintype.card S₂ :=
  Fintype.card_congr (equivOfIsReducedOfSEquiv A B hA hB hAB)

end Reduced

section QuotientReduction

universe u
variable {S : Type u} {α Ω : Type*} [Fintype S] [Fintype Ω]

/-- State-equivalence setoid on `S` induced by a stochastic automaton `A`. -/
def stateSetoid (A : StochasticAutomaton S α Ω) : Setoid S where
  r := A.StateEquiv A
  iseqv := A.equivalence_stateEquiv

/-- State set of the reduced quotient automaton of `A`, consisting of state-equivalence
classes. -/
def ReducedState (A : StochasticAutomaton S α Ω) : Type u :=
  Quotient A.stateSetoid

noncomputable instance instFintypeReducedState (A : StochasticAutomaton S α Ω) :
    Fintype (ReducedState A) := by
  have : Finite (ReducedState A) := Finite.of_surjective _ Quotient.mk_surjective
  exact Fintype.ofFinite _

/-- Canonical quotient projection from `S` to `ReducedState A`. -/
def ReducedState.mk (A : StochasticAutomaton S α Ω) (s : S) : ReducedState A :=
  Quotient.mk A.stateSetoid s

/-- Chosen representative state in `S` for an equivalence class `q : ReducedState A`. -/
noncomputable def ReducedState.rep {A : StochasticAutomaton S α Ω} (q : ReducedState A) : S :=
  Quotient.out q

@[simp]
theorem ReducedState.mk_rep {A : StochasticAutomaton S α Ω} (q : ReducedState A) :
    ReducedState.mk A q.rep = q :=
  Quotient.out_eq q

theorem ReducedState.stateEquiv_rep {A : StochasticAutomaton S α Ω} (s : S) :
    A.StateEquiv A s (ReducedState.mk A s).rep :=
  (Quotient.eq.1 (Quotient.out_eq (ReducedState.mk A s))).symm

/-- Quotient reduced stochastic automaton `B` obtained by identifying equivalent states of `A`. -/
noncomputable def reduce (A : StochasticAutomaton S α Ω) :
    StochasticAutomaton (ReducedState A) α Ω where
  nonempty := ⟨ReducedState.mk A A.nonempty.some⟩
  p b q' a q := by
    classical
    exact ∑ s' : S, if ReducedState.mk A s' = q' then A.p b s' a q.rep else 0
  nonneg b q' a q := by
    classical
    refine Finset.sum_nonneg fun s' _ ↦ ?_
    split_ifs
    · exact A.nonneg b s' a q.rep
    · exact le_rfl
  sum_prob a q := by
    classical
    calc ∑ b : Ω, ∑ q' : ReducedState A, ∑ s' : S,
            (if ReducedState.mk A s' = q' then A.p b s' a q.rep else 0)
        = ∑ b : Ω, ∑ s' : S, ∑ q' : ReducedState A,
            (if q' = ReducedState.mk A s' then A.p b s' a q.rep else 0) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
          simp only [eq_comm]
      _ = ∑ b : Ω, ∑ s' : S, A.p b s' a q.rep := by simp
      _ = 1 := A.sum_prob a q.rep

@[simp]
theorem reduce_p (A : StochasticAutomaton S α Ω) [DecidableEq (ReducedState A)]
    (b : Ω) (q' : ReducedState A) (a : α) (q : ReducedState A) :
    A.reduce.p b q' a q =
      ∑ s' : S, if ReducedState.mk A s' = q' then A.p b s' a q.rep else 0 := by
  simp only [reduce]
  congr 1
  ext s'
  split_ifs <;> rfl

/-- Result vectors of `A.reduce` agree with those of `A` evaluated at class representatives. -/
theorem resultVector_reduce (A : StochasticAutomaton S α Ω) (y : List Ω) (x : List α)
    (q : ReducedState A) :
    A.reduce.resultVector y x q = A.resultVector y x q.rep := by
  classical
  induction y generalizing x q with
  | nil =>
    cases x with
    | nil => simp
    | cons a x' => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply]
      simp only [reduce_p]
      calc ∑ q' : ReducedState A,
              (∑ s' : S, if ReducedState.mk A s' = q' then A.p b s' a q.rep else 0) *
                A.reduce.resultVector y' x' q'
          = ∑ q' : ReducedState A, ∑ s' : S,
              (if ReducedState.mk A s' = q' then A.p b s' a q.rep else 0) *
                A.resultVector y' x' q'.rep := by
            refine Finset.sum_congr rfl fun q' _ ↦ ?_
            rw [ih x' q', Finset.sum_mul]
        _ = ∑ q' : ReducedState A, ∑ s' : S,
              if ReducedState.mk A s' = q' then
                A.p b s' a q.rep * A.resultVector y' x' s' else 0 := by
            refine Finset.sum_congr rfl fun q' _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
            split_ifs with h
            · subst h
              rw [ReducedState.stateEquiv_rep s' y' x']
            · simp
        _ = ∑ s' : S, ∑ q' : ReducedState A,
              if q' = ReducedState.mk A s' then
                A.p b s' a q.rep * A.resultVector y' x' s' else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
            simp only [eq_comm]
        _ = ∑ s' : S, A.p b s' a q.rep * A.resultVector y' x' s' := by simp

/-- The quotient automaton `A.reduce` is reduced. -/
theorem isReduced_reduce (A : StochasticAutomaton S α Ω) : A.reduce.IsReduced := by
  intro q₁ q₂ hq
  have hrep : A.StateEquiv A q₁.rep q₂.rep := by
    intro y x
    have h := hq y x
    rwa [resultVector_reduce, resultVector_reduce] at h
  have hmk : ReducedState.mk A q₁.rep = ReducedState.mk A q₂.rep := Quotient.sound hrep
  simpa using hmk

/-- The quotient automaton `A.reduce` is `S`-equivalent to `A`. -/
theorem sEquiv_reduce (A : StochasticAutomaton S α Ω) : A.SEquiv A.reduce := by
  rw [sEquiv_iff]
  refine ⟨fun s ↦ ⟨ReducedState.mk A s, fun y x ↦ ?_⟩, fun q ↦ ⟨q.rep, fun y x ↦ ?_⟩⟩
  · rw [resultVector_reduce]
    exact ReducedState.stateEquiv_rep s y x
  · rw [resultVector_reduce]

/-- Theorem ``: every stochastic automaton is `S`-equivalent to a reduced
stochastic automaton. -/
theorem exists_isReduced_sEquiv (A : StochasticAutomaton S α Ω) :
    ∃ (S' : Type u) (_ : Fintype S') (B : StochasticAutomaton S' α Ω),
      B.IsReduced ∧ A.SEquiv B :=
  ⟨ReducedState A, A.instFintypeReducedState, A.reduce, A.isReduced_reduce, A.sEquiv_reduce⟩

end QuotientReduction

section LiftSum

/-- Lift a state distribution on `S₁` to the left summand of `S₁ ⊕ S₂`. -/
def liftSumLeft {S₁ : Type*} [Fintype S₁] (S₂ : Type*) [Fintype S₂]
    (π₁ : StateDistribution S₁) : StateDistribution (S₁ ⊕ S₂) where
  toFun
    | Sum.inl s₁ => π₁ s₁
    | Sum.inr _ => 0
  nonneg s := by
    cases s
    · exact π₁.coe_nonneg _
    · exact le_rfl
  sum_eq_one := by
    simp [Fintype.sum_sum_type]

/-- Lift a state distribution on `S₂` to the right summand of `S₁ ⊕ S₂`. -/
def liftSumRight (S₁ : Type*) [Fintype S₁] {S₂ : Type*} [Fintype S₂]
    (π₂ : StateDistribution S₂) : StateDistribution (S₁ ⊕ S₂) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr s₂ => π₂ s₂
  nonneg s := by
    cases s
    · exact le_rfl
    · exact π₂.coe_nonneg _
  sum_eq_one := by
    simp [Fintype.sum_sum_type]

end LiftSum

section BoundedEquivalence

variable {S S₁ S₂ α Ω : Type*} [Fintype S] [Fintype S₁] [Fintype S₂] [Fintype Ω]

/-- Vector subspace `V_k` of `S → ℝ` generated by result vectors `\eta(y ∣ x)` with
`|x| = |y| ≤ k`. -/
noncomputable def resultSubspace (A : StochasticAutomaton S α Ω) (k : ℕ) :
    Submodule ℝ (S → ℝ) :=
  Submodule.span ℝ
    { v : S → ℝ | ∃ (y : List Ω) (x : List α), x.length = y.length ∧ x.length ≤ k ∧
      v = A.resultVector y x }

/-- Full result subspace `V_A` of `S → ℝ` generated by all result vectors `\eta(y ∣ x)`. -/
noncomputable def fullResultSubspace (A : StochasticAutomaton S α Ω) :
    Submodule ℝ (S → ℝ) :=
  Submodule.span ℝ { v : S → ℝ | ∃ (y : List Ω) (x : List α), v = A.resultVector y x }

theorem resultVector_mem_resultSubspace (A : StochasticAutomaton S α Ω) {k : ℕ}
    {y : List Ω} {x : List α} (hlen : x.length = y.length) (hk : x.length ≤ k) :
    A.resultVector y x ∈ A.resultSubspace k :=
  Submodule.subset_span ⟨y, x, hlen, hk, rfl⟩

theorem resultVector_mem_fullResultSubspace (A : StochasticAutomaton S α Ω)
    (y : List Ω) (x : List α) :
    A.resultVector y x ∈ A.fullResultSubspace :=
  Submodule.subset_span ⟨y, x, rfl⟩

theorem resultSubspace_mono (A : StochasticAutomaton S α Ω) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    A.resultSubspace k₁ ≤ A.resultSubspace k₂ := by
  refine Submodule.span_le.2 ?_
  rintro v ⟨y, x, hlen, hx, rfl⟩
  exact A.resultVector_mem_resultSubspace hlen (hx.trans hk)

theorem resultSubspace_le_full (A : StochasticAutomaton S α Ω) (k : ℕ) :
    A.resultSubspace k ≤ A.fullResultSubspace := by
  refine Submodule.span_le.2 ?_
  rintro v ⟨y, x, _, _, rfl⟩
  exact A.resultVector_mem_fullResultSubspace y x

theorem one_le_finrank_resultSubspace_zero (A : StochasticAutomaton S α Ω) :
    1 ≤ Module.finrank ℝ (A.resultSubspace 0) := by
  have hmem : (fun _ : S ↦ (1 : ℝ)) ∈ A.resultSubspace 0 := by
    rw [← A.resultVector_nil_nil]
    exact A.resultVector_mem_resultSubspace rfl le_rfl
  have hne : (⟨fun _ : S ↦ (1 : ℝ), hmem⟩ : A.resultSubspace 0) ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : A.resultSubspace 0 ↦ x.1 A.nonempty.some) h
    simp at h0
  exact Nat.succ_le_of_lt (Module.finrank_pos_iff.2 (nontrivial_iff_exists_ne 0 |>.2 ⟨_, hne⟩))

private theorem resultSubspace_succ_eq_of_eq (A : StochasticAutomaton S α Ω) {j : ℕ}
    (hj : A.resultSubspace j = A.resultSubspace (j + 1)) :
    A.resultSubspace (j + 1) = A.resultSubspace (j + 2) := by
  refine le_antisymm (A.resultSubspace_mono (Nat.le_succ _)) (Submodule.span_le.2 ?_)
  rintro v ⟨y, x, hlen, hx, rfl⟩
  rcases Nat.lt_or_eq_of_le hx with hlt | heq
  · exact A.resultVector_mem_resultSubspace hlen (Nat.lt_succ_iff.1 hlt)
  · cases x with
    | nil => simp at heq
    | cons a x' =>
      cases y with
      | nil => simp at hlen
      | cons b y' =>
        have hlen' : x'.length = y'.length := by simpa using hlen
        have hx' : x'.length ≤ j + 1 := by
          simp only [List.length_cons] at heq
          omega
        have hmem : A.resultVector y' x' ∈ A.resultSubspace j := by
          rw [hj]
          exact A.resultVector_mem_resultSubspace hlen' hx'
        let T : (S → ℝ) →ₗ[ℝ] (S → ℝ) := Matrix.mulVecLin (A.stepMatrix b a)
        have hmap : Submodule.map T (A.resultSubspace j) ≤ A.resultSubspace (j + 1) := by
          dsimp [resultSubspace]
          rw [Submodule.map_span_le]
          rintro u ⟨y₀, x₀, hlen₀, hx₀, rfl⟩
          change (A.stepMatrix b a) *ᵥ A.resultVector y₀ x₀ ∈ A.resultSubspace (j + 1)
          rw [← A.resultVector_cons_cons]
          exact A.resultVector_mem_resultSubspace (by simpa using hlen₀) (by simp; omega)
        have hT : T (A.resultVector y' x') = A.resultVector (b :: y') (a :: x') :=
          (A.resultVector_cons_cons b y' a x').symm
        rw [← hT]
        exact hmap (Submodule.mem_map_of_mem hmem)

private theorem resultSubspace_add_eq_of_eq (A : StochasticAutomaton S α Ω) {j : ℕ}
    (hj : A.resultSubspace j = A.resultSubspace (j + 1)) :
    ∀ l : ℕ, A.resultSubspace (j + l) = A.resultSubspace j
  | 0 => rfl
  | 1 => hj.symm
  | l + 2 => by
    have ih₁ := A.resultSubspace_add_eq_of_eq hj (l + 1)
    have ih₀ := A.resultSubspace_add_eq_of_eq hj l
    have hstep : A.resultSubspace (j + l) = A.resultSubspace (j + l + 1) :=
      ih₀.trans ih₁.symm
    have hnext := A.resultSubspace_succ_eq_of_eq hstep
    simpa [Nat.add_assoc] using hnext.symm.trans ih₁

/-- Stabilization of the ascending chain `V_0 ≤ V_1 ≤ ...`: `V_{n - 1} = V_A`, where
`n = Fintype.card S`. -/
theorem resultSubspace_eq_full (A : StochasticAutomaton S α Ω) :
    A.resultSubspace (Fintype.card S - 1) = A.fullResultSubspace := by
  set n := Fintype.card S
  have hn : 1 ≤ n := Fintype.card_pos_iff.2 A.nonempty
  have hstab : A.resultSubspace (n - 1) = A.resultSubspace n := by
    by_contra hne
    have hstrict : ∀ k ≤ n - 1, A.resultSubspace k < A.resultSubspace (k + 1) := by
      intro k hk
      refine lt_of_le_of_ne (A.resultSubspace_mono (Nat.le_succ k)) fun heq ↦ hne ?_
      have h1 : A.resultSubspace (n - 1) = A.resultSubspace k := by
        simpa [Nat.add_sub_of_le hk] using A.resultSubspace_add_eq_of_eq heq (n - 1 - k)
      have h2 : A.resultSubspace n = A.resultSubspace k := by
        have hkn : k ≤ n := hk.trans (Nat.sub_le n 1)
        simpa [Nat.add_sub_of_le hkn] using A.resultSubspace_add_eq_of_eq heq (n - k)
      exact h1.trans h2.symm
    have hrank : ∀ k ≤ n, 1 + k ≤ Module.finrank ℝ (A.resultSubspace k) := by
      intro k hk
      induction k with
      | zero => simpa using A.one_le_finrank_resultSubspace_zero
      | succ k' ih =>
        have hk'1 : k' ≤ n - 1 := by omega
        have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict k' hk'1)
        have ih' := ih (by omega)
        omega
    have htop : Module.finrank ℝ (A.resultSubspace n) ≤ n := by
      simpa [n] using Submodule.finrank_le (A.resultSubspace n)
    have hbot := hrank n le_rfl
    omega
  have hstab' : A.resultSubspace (n - 1) = A.resultSubspace ((n - 1) + 1) := by
    simpa [Nat.sub_add_cancel hn] using hstab
  refine le_antisymm (A.resultSubspace_le_full _) (Submodule.span_le.2 ?_)
  rintro v ⟨y, x, rfl⟩
  by_cases hlen : x.length = y.length
  · by_cases hx : x.length ≤ n - 1
    · exact A.resultVector_mem_resultSubspace hlen hx
    · have hge : n - 1 ≤ x.length := by omega
      have hmem : A.resultVector y x ∈ A.resultSubspace x.length :=
        A.resultVector_mem_resultSubspace hlen le_rfl
      have heq : A.resultSubspace x.length = A.resultSubspace (n - 1) := by
        simpa [Nat.add_sub_of_le hge] using
          A.resultSubspace_add_eq_of_eq hstab' (x.length - (n - 1))
      rwa [heq] at hmem
  · rw [A.resultVector_of_length_ne hlen]
    exact Submodule.zero_mem _

/-- Proposition ``: two state distributions of an `n`-state stochastic
automaton are equivalent if and only if they are `(n - 1)`-equivalent. -/
theorem kDistEquiv_iff_distEquiv (A : StochasticAutomaton S α Ω)
    (π₁ π₂ : StateDistribution S) :
    A.KDistEquiv A (Fintype.card S - 1) π₁ π₂ ↔ A.DistEquiv A π₁ π₂ := by
  refine ⟨fun h y x ↦ ?_, fun h y x _ _ ↦ h y x⟩
  let φ : (S → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ s : S, (π₁ s - π₂ s) * v s
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ by ring }
  have hker : A.resultSubspace (Fintype.card S - 1) ≤ LinearMap.ker φ := by
    dsimp [resultSubspace]
    rw [Submodule.span_le]
    rintro v ⟨y', x', hlen', hx', rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change ∑ s : S, (π₁ s - π₂ s) * A.resultVector y' x' s = 0
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (h y' x' hlen' hx')
  rw [A.resultSubspace_eq_full] at hker
  have hmem := hker (A.resultVector_mem_fullResultSubspace y x)
  rw [LinearMap.mem_ker] at hmem
  change ∑ s : S, (π₁ s - π₂ s) * A.resultVector y x s = 0 at hmem
  simp_rw [sub_mul, Finset.sum_sub_distrib] at hmem
  exact sub_eq_zero.1 hmem

/-- Specialization of Proposition `` to individual states: two states of an
`n`-state stochastic automaton are equivalent if and only if they are `(n - 1)`-equivalent. -/
theorem kStateEquiv_iff_stateEquiv (A : StochasticAutomaton S α Ω) (s₁ s₂ : S) :
    A.KStateEquiv A (Fintype.card S - 1) s₁ s₂ ↔ A.StateEquiv A s₁ s₂ := by
  rw [kStateEquiv_iff_kDistEquiv_single, stateEquiv_iff_distEquiv_single]
  exact A.kDistEquiv_iff_distEquiv (StateDistribution.single s₁) (StateDistribution.single s₂)

/-- Direct sum (block-diagonal disjoint union) of two stochastic automata over the same input
and output alphabets. -/
def disjointUnion (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) :
    StochasticAutomaton (S₁ ⊕ S₂) α Ω where
  nonempty := ⟨Sum.inl A.nonempty.some⟩
  p b s' a s :=
    match s, s' with
    | Sum.inl s₁, Sum.inl s₁' => A.p b s₁' a s₁
    | Sum.inr s₂, Sum.inr s₂' => B.p b s₂' a s₂
    | _, _ => 0
  nonneg b s' a s := by
    cases s <;> cases s'
    · exact A.nonneg b _ a _
    · exact le_rfl
    · exact le_rfl
    · exact B.nonneg b _ a _
  sum_prob a s := by
    cases s with
    | inl s₁ =>
      simp only [Fintype.sum_sum_type, Finset.sum_const_zero, add_zero]
      exact A.sum_prob a s₁
    | inr s₂ =>
      simp only [Fintype.sum_sum_type, Finset.sum_const_zero, zero_add]
      exact B.sum_prob a s₂

@[simp]
theorem disjointUnion_p_inl_inl (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (b : Ω) (s₁' : S₁) (a : α) (s₁ : S₁) :
    (A.disjointUnion B).p b (Sum.inl s₁') a (Sum.inl s₁) = A.p b s₁' a s₁ := rfl

@[simp]
theorem disjointUnion_p_inl_inr (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (b : Ω) (s₂' : S₂) (a : α) (s₁ : S₁) :
    (A.disjointUnion B).p b (Sum.inr s₂') a (Sum.inl s₁) = 0 := rfl

@[simp]
theorem disjointUnion_p_inr_inl (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (b : Ω) (s₁' : S₁) (a : α) (s₂ : S₂) :
    (A.disjointUnion B).p b (Sum.inl s₁') a (Sum.inr s₂) = 0 := rfl

@[simp]
theorem disjointUnion_p_inr_inr (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω)
    (b : Ω) (s₂' : S₂) (a : α) (s₂ : S₂) :
    (A.disjointUnion B).p b (Sum.inr s₂') a (Sum.inr s₂) = B.p b s₂' a s₂ := rfl

@[simp]
theorem disjointUnion_resultVector_inl (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (y : List Ω) (x : List α) (s₁ : S₁) :
    (A.disjointUnion B).resultVector y x (Sum.inl s₁) = A.resultVector y x s₁ := by
  induction y generalizing x s₁ with
  | nil =>
    cases x with
    | nil => simp
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      simp only [resultVector_cons_cons_apply, Fintype.sum_sum_type, disjointUnion_p_inl_inl,
        disjointUnion_p_inl_inr, zero_mul, Finset.sum_const_zero, add_zero, ih]

@[simp]
theorem disjointUnion_resultVector_inr (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (y : List Ω) (x : List α) (s₂ : S₂) :
    (A.disjointUnion B).resultVector y x (Sum.inr s₂) = B.resultVector y x s₂ := by
  induction y generalizing x s₂ with
  | nil =>
    cases x with
    | nil => simp
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      simp only [resultVector_cons_cons_apply, Fintype.sum_sum_type, disjointUnion_p_inr_inl,
        disjointUnion_p_inr_inr, zero_mul, Finset.sum_const_zero, zero_add, ih]

@[simp]
theorem distResult_disjointUnion_liftSumLeft (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (π₁ : StateDistribution S₁) (y : List Ω) (x : List α) :
    (A.disjointUnion B).distResult (liftSumLeft S₂ π₁) y x = A.distResult π₁ y x := by
  simp [distResult_def, liftSumLeft, Fintype.sum_sum_type]

@[simp]
theorem distResult_disjointUnion_liftSumRight (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (π₂ : StateDistribution S₂) (y : List Ω) (x : List α) :
    (A.disjointUnion B).distResult (liftSumRight S₁ π₂) y x = B.distResult π₂ y x := by
  simp [distResult_def, liftSumRight, Fintype.sum_sum_type]

/-- Corollary (line 1590): a state distribution of an `m`-state automaton `A` is equivalent to a
state distribution of an `n`-state automaton `B` if and only if they are `(m + n - 1)`-equivalent.
-/
theorem kDistEquiv_iff_distEquiv_add (A : StochasticAutomaton S₁ α Ω)
    (B : StochasticAutomaton S₂ α Ω) (π₁ : StateDistribution S₁) (π₂ : StateDistribution S₂) :
    A.KDistEquiv B (Fintype.card S₁ + Fintype.card S₂ - 1) π₁ π₂ ↔ A.DistEquiv B π₁ π₂ := by
  have h1 : A.KDistEquiv B (Fintype.card S₁ + Fintype.card S₂ - 1) π₁ π₂ ↔
      (A.disjointUnion B).KDistEquiv (A.disjointUnion B)
        (Fintype.card (S₁ ⊕ S₂) - 1) (liftSumLeft S₂ π₁) (liftSumRight S₁ π₂) := by
    rw [kDistEquiv_def, kDistEquiv_def, Fintype.card_sum]
    simp
  have h2 : A.DistEquiv B π₁ π₂ ↔
      (A.disjointUnion B).DistEquiv (A.disjointUnion B)
        (liftSumLeft S₂ π₁) (liftSumRight S₁ π₂) := by
    rw [distEquiv_def, distEquiv_def]
    simp
  rw [h1, h2]
  exact (A.disjointUnion B).kDistEquiv_iff_distEquiv _ _

/-- Tightness family `A_n` on `n` states (`n ≥ 1`) over `α = Bool` (`a = false, b = true`) and
`Ω = Bool` (`c = false, d = true`), where states `0` and `1` are `(n - 2)`-equivalent but not
`(n - 1)`-equivalent when `n ≥ 2`. -/
def exampleTightBound (n : ℕ) (hn : 1 ≤ n) : StochasticAutomaton (Fin n) Bool Bool where
  nonempty := ⟨⟨0, hn⟩⟩
  p b s' a s :=
    if h : s.1 + 1 < n then
      if b = false ∧ s'.1 = s.1 + 1 then 1 else 0
    else
      if s'.1 = 0 ∧ b = a then 1 else 0
  nonneg b s' a s := by
    split_ifs <;> norm_num
  sum_prob a s := by
    by_cases h : s.1 + 1 < n
    · simp only [h, ↓reduceDIte]
      rw [Fintype.sum_bool]
      have h1 : (∑ s' : Fin n, if false = false ∧ s'.1 = s.1 + 1 then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨s.1 + 1, h⟩]
        · simp
        · intro s' _ hs'
          have hne : s'.1 ≠ s.1 + 1 := fun heq ↦ hs' (Fin.ext heq)
          simp [hne]
        · simp
      have h2 : (∑ s' : Fin n, if true = false ∧ s'.1 = s.1 + 1 then (1 : ℝ) else 0) = 0 := by
        simp
      rw [h2, h1]
      norm_num
    · simp only [h, ↓reduceDIte]
      rw [Fintype.sum_bool]
      cases a
      · have h1 :
            (∑ s' : Fin n, if s'.1 = 0 ∧ (false : Bool) = false then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp
          · intro s' _ hs'
            have hne : s'.1 ≠ 0 := fun heq ↦ hs' (Fin.ext heq)
            simp [hne]
          · simp
        have h2 :
            (∑ s' : Fin n, if s'.1 = 0 ∧ (true : Bool) = false then (1 : ℝ) else 0) = 0 := by
          simp
        rw [h2, h1]
        norm_num
      · have h1 :
            (∑ s' : Fin n, if s'.1 = 0 ∧ (false : Bool) = true then (1 : ℝ) else 0) = 0 := by
          simp
        have h2 :
            (∑ s' : Fin n, if s'.1 = 0 ∧ (true : Bool) = true then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨0, hn⟩]
          · simp
          · intro s' _ hs'
            have hne : s'.1 ≠ 0 := fun heq ↦ hs' (Fin.ext heq)
            simp [hne]
          · simp
        rw [h2, h1]
        norm_num

private theorem exampleTightBound_resultVector_lt {n : ℕ} (hn : 1 ≤ n)
    (y x : List Bool) (s : Fin n) (hs : s.1 + x.length < n) :
    (exampleTightBound n hn).resultVector y x s =
      if y = List.replicate x.length false then 1 else 0 := by
  induction x generalizing y s with
  | nil =>
    cases y with
    | nil => simp
    | cons b y' => simp
  | cons a x' ih =>
    cases y with
    | nil => simp
    | cons b y' =>
      have hs1 : s.1 + 1 < n := by simp at hs; omega
      have hs' : (s.1 + 1) + x'.length < n := by simp at hs; omega
      rw [resultVector_cons_cons_apply]
      have hterm : ∀ t : Fin n,
          (exampleTightBound n hn).p b t a s * (exampleTightBound n hn).resultVector y' x' t =
            if b = false ∧ t.1 = s.1 + 1 then
              (exampleTightBound n hn).resultVector y' x' ⟨s.1 + 1, hs1⟩
            else 0 := by
        intro t
        simp only [exampleTightBound, hs1, ↓reduceDIte]
        split_ifs with h
        · obtain ⟨rfl, ht⟩ := h
          have hteq : t = ⟨s.1 + 1, hs1⟩ := Fin.ext ht
          rw [hteq, one_mul]
        · rw [zero_mul]
      simp_rw [hterm]
      by_cases hb : b = false
      · subst hb
        have hsum : (∑ t : Fin n,
            if (false : Bool) = false ∧ t.1 = s.1 + 1 then
              (exampleTightBound n hn).resultVector y' x' ⟨s.1 + 1, hs1⟩
            else 0) = (exampleTightBound n hn).resultVector y' x' ⟨s.1 + 1, hs1⟩ := by
          rw [Finset.sum_eq_single ⟨s.1 + 1, hs1⟩]
          · simp
          · intro t _ ht
            have hne : t.1 ≠ s.1 + 1 := fun heq ↦ ht (Fin.ext heq)
            simp [hne]
          · simp
        rw [hsum, ih y' ⟨s.1 + 1, hs1⟩ hs']
        simp [List.replicate_succ]
      · have hbf : b = true := by cases b <;> simp_all
        subst hbf
        simp [List.replicate_succ]

private theorem exampleTightBound_wordProb_shift {n : ℕ} (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 + m < n) (s' : Fin n) :
    (exampleTightBound n hn).wordProb
        (List.replicate m false) s' (List.replicate m true) ⟨1, by omega⟩ =
      if s'.1 = 1 + m then 1 else 0 := by
  induction m generalizing s' with
  | zero =>
    simp [Fin.ext_iff, eq_comm]
  | succ m' ih =>
    rw [List.replicate_succ', List.replicate_succ',
      (exampleTightBound n hn).wordProb_append_singleton]
    have hm' : 1 + m' < n := by omega
    have hprev : ∀ t : Fin n,
        (exampleTightBound n hn).wordProb
            (List.replicate m' false) t (List.replicate m' true) ⟨1, by omega⟩ *
          (exampleTightBound n hn).p false s' true t =
          if t.1 = 1 + m' then
            (exampleTightBound n hn).p false s' true ⟨1 + m', hm'⟩
          else 0 := by
      intro t
      rw [ih hm' t]
      split_ifs with ht
      · have hteq : t = ⟨1 + m', hm'⟩ := Fin.ext ht
        rw [hteq, one_mul]
      · rw [zero_mul]
    simp_rw [hprev]
    have hsum : (∑ t : Fin n,
        if t.1 = 1 + m' then
          (exampleTightBound n hn).p false s' true ⟨1 + m', hm'⟩
        else 0) = (exampleTightBound n hn).p false s' true ⟨1 + m', hm'⟩ := by
      rw [Finset.sum_eq_single ⟨1 + m', hm'⟩]
      · simp
      · intro t _ ht
        have hne : t.1 ≠ 1 + m' := fun heq ↦ ht (Fin.ext heq)
        simp [hne]
      · simp
    rw [hsum]
    dsimp only [exampleTightBound]
    rw [dite_eq_left (by omega)]
    simp [Nat.add_assoc]

private theorem exampleTightBound_resultVector_last_true {n : ℕ} (hn : 1 ≤ n) :
    (exampleTightBound n hn).resultVector [true] [true]
        ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 := by
  rw [resultVector_cons_cons_apply]
  have hnotlt : ¬ (n - 1 + 1 < n) := by omega
  have hterm : ∀ t : Fin n,
      (exampleTightBound n hn).p true t true ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ *
        (exampleTightBound n hn).resultVector [] [] t =
        if t.1 = 0 then 1 else 0 := by
    intro t
    simp only [exampleTightBound, hnotlt, ↓reduceDIte, resultVector_nil_nil, mul_one, and_true]
  simp_rw [hterm]
  rw [Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro t _ ht
    have hne : t.1 ≠ 0 := fun heq ↦ ht (Fin.ext heq)
    simp [hne]
  · simp

/-- Tightness of Proposition ``: in `exampleTightBound n` (`n ≥ 2`), states
`0` and `1` are `(n - 2)`-equivalent (`KStateEquiv`) but not `(n - 1)`-equivalent. -/
theorem exampleTightBound_tight {n : ℕ} (hn : 2 ≤ n) :
    (exampleTightBound n (by omega)).KStateEquiv (exampleTightBound n (by omega))
        (n - 2) ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      ¬ (exampleTightBound n (by omega)).KStateEquiv (exampleTightBound n (by omega))
        (n - 1) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let A := exampleTightBound n (by omega)
  refine ⟨fun y x hlen hk ↦ ?_, fun h ↦ ?_⟩
  · have h0 : (0 : ℕ) + x.length < n := by omega
    have h1 : (1 : ℕ) + x.length < n := by omega
    rw [exampleTightBound_resultVector_lt (by omega) y x ⟨0, by omega⟩ h0,
      exampleTightBound_resultVector_lt (by omega) y x ⟨1, by omega⟩ h1]
  · let x := List.replicate (n - 2) true ++ [true]
    let y := List.replicate (n - 2) false ++ [true]
    have hlen : x.length = y.length := by simp [x, y]
    have hk : x.length ≤ n - 1 := by simp [x]; omega
    have hxy := h y x hlen hk
    have h0 : (0 : ℕ) + x.length < n := by simp [x]; omega
    rw [exampleTightBound_resultVector_lt (by omega) y x ⟨0, by omega⟩ h0] at hxy
    have hyne : y ≠ List.replicate x.length false := by
      intro heq
      have hmem : true ∈ y := by simp [y]
      have hmem' : true ∈ List.replicate x.length false := heq ▸ hmem
      simp at hmem'
    simp only [hyne, ↓reduceIte] at hxy
    have h1 : A.resultVector y x ⟨1, by omega⟩ = 1 := by
      have hlen2 : (List.replicate (n - 2) true).length =
          (List.replicate (n - 2) false).length := by simp
      rw [A.resultVector_append_apply hlen2]
      have hm2 : 1 + (n - 2) < n := by omega
      have hwp : ∀ t : Fin n,
          A.wordProb (List.replicate (n - 2) false) t (List.replicate (n - 2) true)
              ⟨1, by omega⟩ * A.resultVector [true] [true] t =
            if t.1 = 1 + (n - 2) then A.resultVector [true] [true] t else 0 := by
        intro t
        rw [exampleTightBound_wordProb_shift (by omega) (n - 2) hm2 t]
        split_ifs
        · exact one_mul _
        · exact zero_mul _
      simp_rw [hwp]
      have hn1eq : 1 + (n - 2) = n - 1 := by omega
      rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩]
      · simp only [hn1eq, ↓reduceIte]
        exact exampleTightBound_resultVector_last_true (by omega)
      · intro t _ ht
        have htval : t.1 ≠ n - 1 := fun hval ↦ ht (Fin.ext hval)
        have hne : t.1 ≠ 1 + (n - 2) := by omega
        simp [hne]
      · simp
    rw [h1] at hxy
    norm_num at hxy

end BoundedEquivalence

section Isomorphism

variable {S₁ S₂ S₃ α Ω : Type*} [Fintype S₁] [Fintype S₂] [Fintype S₃] [Fintype Ω]

/-- An isomorphism between stochastic automata `A` and `B` is a state bijection `e : S₁ ≃ S₂`
preserving all one-step conditional transition probabilities. -/
@[ext]
structure AutomatonIso (A : StochasticAutomaton S₁ α Ω) (B : StochasticAutomaton S₂ α Ω) where
  /-- Underlying state bijection. -/
  toEquiv : S₁ ≃ S₂
  /-- Preservation of transition probabilities. -/
  map_p : ∀ b s' a s, B.p b (toEquiv s') a (toEquiv s) = A.p b s' a s

namespace AutomatonIso

/-- Identity isomorphism on a stochastic automaton. -/
def refl (A : StochasticAutomaton S₁ α Ω) : AutomatonIso A A where
  toEquiv := Equiv.refl S₁
  map_p _ _ _ _ := rfl

/-- Inverse of a stochastic automaton isomorphism. -/
def symm {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    (e : AutomatonIso A B) : AutomatonIso B A where
  toEquiv := e.toEquiv.symm
  map_p b s' a s := by
    have h := e.map_p b (e.toEquiv.symm s') a (e.toEquiv.symm s)
    simpa using h.symm

/-- Composition of two stochastic automaton isomorphisms. -/
def trans {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    {C : StochasticAutomaton S₃ α Ω} (e₁ : AutomatonIso A B) (e₂ : AutomatonIso B C) :
    AutomatonIso A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_p b s' a s := by
    simp only [Equiv.trans_apply]
    exact (e₂.map_p b (e₁.toEquiv s') a (e₁.toEquiv s)).trans (e₁.map_p b s' a s)

theorem resultVector_eq {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    (e : AutomatonIso A B) (y : List Ω) (x : List α) (s : S₁) :
    B.resultVector y x (e.toEquiv s) = A.resultVector y x s := by
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil => simp
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply]
      refine (Fintype.sum_equiv e.toEquiv
        (fun s' ↦ A.p b s' a s * A.resultVector y' x' s')
        (fun t' ↦ B.p b t' a (e.toEquiv s) * B.resultVector y' x' t')
        fun s' ↦ ?_).symm
      rw [e.map_p, ih x' s']

/-- Isomorphic stochastic automata are `S`-equivalent. -/
theorem sEquiv {A : StochasticAutomaton S₁ α Ω} {B : StochasticAutomaton S₂ α Ω}
    (e : AutomatonIso A B) : A.SEquiv B := by
  rw [sEquiv_iff]
  refine ⟨fun s₁ ↦ ⟨e.toEquiv s₁, fun y x ↦ (e.resultVector_eq y x s₁).symm⟩,
    fun s₂ ↦ ⟨e.toEquiv.symm s₂, fun y x ↦ ?_⟩⟩
  have h := e.resultVector_eq y x (e.toEquiv.symm s₂)
  simpa using h.symm

end AutomatonIso

/-- Four-state stochastic automaton from Example `` (`\alpha = Unit`,
`\Omega = Bool`). -/
noncomputable def exampleRedA : StochasticAutomaton (Fin 4) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 2 => 1 / 6
    | false, 0, 3 => 1 / 6
    | false, 1, 2 => 1 / 3
    | false, 1, 3 => 1 / 3
    | false, 2, 0 => 1 / 4
    | false, 2, 1 => 1 / 4
    | false, 3, 3 => 1 / 2
    | true, 0, 2 => 1 / 3
    | true, 0, 3 => 1 / 3
    | true, 1, 2 => 1 / 6
    | true, 1, 3 => 1 / 6
    | true, 2, 0 => 1 / 4
    | true, 2, 1 => 1 / 4
    | true, 3, 3 => 1 / 2
    | _, _, _ => 0
  nonneg b s' _ s := by
    cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by
    fin_cases s <;> simp [Fin.sum_univ_four] <;> norm_num

@[simp]
theorem exampleRedA_p (b : Bool) (s' : Fin 4) (a : Unit) (s : Fin 4) :
    exampleRedA.p b s' a s =
      match b, s, s' with
      | false, 0, 2 => 1 / 6
      | false, 0, 3 => 1 / 6
      | false, 1, 2 => 1 / 3
      | false, 1, 3 => 1 / 3
      | false, 2, 0 => 1 / 4
      | false, 2, 1 => 1 / 4
      | false, 3, 3 => 1 / 2
      | true, 0, 2 => 1 / 3
      | true, 0, 3 => 1 / 3
      | true, 1, 2 => 1 / 6
      | true, 1, 3 => 1 / 6
      | true, 2, 0 => 1 / 4
      | true, 2, 1 => 1 / 4
      | true, 3, 3 => 1 / 2
      | _, _, _ => 0 := rfl

/-- First 3-state reduced quotient automaton `B` (using representative `s_3`) from
Example ``. -/
noncomputable def exampleRedB : StochasticAutomaton (Fin 3) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 2 => 1 / 3
    | false, 1, 2 => 2 / 3
    | false, 2, 0 => 1 / 4
    | false, 2, 1 => 1 / 4
    | true, 0, 2 => 2 / 3
    | true, 1, 2 => 1 / 3
    | true, 2, 0 => 1 / 4
    | true, 2, 1 => 1 / 4
    | _, _, _ => 0
  nonneg b s' _ s := by
    cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by
    fin_cases s <;> simp [Fin.sum_univ_three] <;> norm_num

@[simp]
theorem exampleRedB_p (b : Bool) (s' : Fin 3) (a : Unit) (s : Fin 3) :
    exampleRedB.p b s' a s =
      match b, s, s' with
      | false, 0, 2 => 1 / 3
      | false, 1, 2 => 2 / 3
      | false, 2, 0 => 1 / 4
      | false, 2, 1 => 1 / 4
      | true, 0, 2 => 2 / 3
      | true, 1, 2 => 1 / 3
      | true, 2, 0 => 1 / 4
      | true, 2, 1 => 1 / 4
      | _, _, _ => 0 := rfl

/-- Second 3-state reduced quotient automaton `B'` (using representative `s_4`) from
Example ``. -/
noncomputable def exampleRedB' : StochasticAutomaton (Fin 3) Unit Bool where
  nonempty := ⟨0⟩
  p b s' _ s :=
    match b, s, s' with
    | false, 0, 2 => 1 / 3
    | false, 1, 2 => 2 / 3
    | false, 2, 2 => 1 / 2
    | true, 0, 2 => 2 / 3
    | true, 1, 2 => 1 / 3
    | true, 2, 2 => 1 / 2
    | _, _, _ => 0
  nonneg b s' _ s := by
    cases b <;> fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by
    fin_cases s <;> simp [Fin.sum_univ_three] <;> norm_num

@[simp]
theorem exampleRedB'_p (b : Bool) (s' : Fin 3) (a : Unit) (s : Fin 3) :
    exampleRedB'.p b s' a s =
      match b, s, s' with
      | false, 0, 2 => 1 / 3
      | false, 1, 2 => 2 / 3
      | false, 2, 2 => 1 / 2
      | true, 0, 2 => 2 / 3
      | true, 1, 2 => 1 / 3
      | true, 2, 2 => 1 / 2
      | _, _, _ => 0 := rfl

private theorem exampleRedB_resultVector_eq_B' (y : List Bool) (x : List Unit) :
    exampleRedB.resultVector y x = exampleRedB'.resultVector y x ∧
      2 * exampleRedB.resultVector y x 2 =
        exampleRedB.resultVector y x 0 + exampleRedB.resultVector y x 1 := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil =>
      refine ⟨rfl, ?_⟩
      simp
      norm_num
    | cons _ _ =>
      refine ⟨rfl, ?_⟩
      simp
  | cons b y' ih =>
    cases x with
    | nil =>
      refine ⟨rfl, ?_⟩
      simp
    | cons a x' =>
      obtain ⟨ihEq, ihLin⟩ := ih x'
      have hvec : exampleRedB.resultVector (b :: y') (a :: x') =
          exampleRedB'.resultVector (b :: y') (a :: x') := by
        ext s
        rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply, ihEq]
        cases b <;> fin_cases s <;> simp [Fin.sum_univ_three] <;> linarith [ihEq ▸ ihLin]
      refine ⟨hvec, ?_⟩
      rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply, resultVector_cons_cons_apply]
      cases b <;> simp [Fin.sum_univ_three] <;> linarith

private theorem exampleRedA_resultVector_eq_B' (y : List Bool) (x : List Unit) (s : Fin 4) :
    exampleRedA.resultVector y x s =
      exampleRedB'.resultVector y x
        (match s with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2) := by
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil => simp
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      have hrel := (exampleRedB_resultVector_eq_B' y' x').1 ▸
        (exampleRedB_resultVector_eq_B' y' x').2
      rw [resultVector_cons_cons_apply, resultVector_cons_cons_apply]
      cases b <;> fin_cases s <;>
        simp [Fin.sum_univ_four, Fin.sum_univ_three, ih x'] <;> linarith

/-- The reduced quotient `exampleRedB` is reduced and `S`-equivalent to `exampleRedA`. -/
theorem exampleRedB_isReduced_and_sEquiv :
    exampleRedB.IsReduced ∧ exampleRedA.SEquiv exampleRedB := by
  have hsEq : exampleRedA.SEquiv exampleRedB := by
    rw [sEquiv_iff]
    refine ⟨fun s ↦ ⟨match s with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2, fun y x ↦ ?_⟩,
      fun t ↦ ⟨match t with | 0 => 0 | 1 => 1 | 2 => 2, fun y x ↦ ?_⟩⟩
    · rw [exampleRedA_resultVector_eq_B' y x s, (exampleRedB_resultVector_eq_B' y x).1]
    · fin_cases t <;>
        simp [exampleRedA_resultVector_eq_B' y x, (exampleRedB_resultVector_eq_B' y x).1]
  refine ⟨fun s₁ s₂ hs ↦ ?_, hsEq⟩
  fin_cases s₁ <;> fin_cases s₂ <;>
    first
    | rfl
    | ( have h := hs [false] [()]
        simp only [resultVector_cons_cons_apply, resultVector_nil_nil, mul_one,
          Fin.sum_univ_three, exampleRedB_p] at h
        norm_num at h )

/-- The reduced quotient `exampleRedB'` is reduced and `S`-equivalent to `exampleRedA`. -/
theorem exampleRedB'_isReduced_and_sEquiv :
    exampleRedB'.IsReduced ∧ exampleRedA.SEquiv exampleRedB' := by
  have hsEq : exampleRedA.SEquiv exampleRedB' := by
    rw [sEquiv_iff]
    refine ⟨fun s ↦ ⟨match s with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2, fun y x ↦ ?_⟩,
      fun t ↦ ⟨match t with | 0 => 0 | 1 => 1 | 2 => 2, fun y x ↦ ?_⟩⟩
    · exact exampleRedA_resultVector_eq_B' y x s
    · fin_cases t <;> simp [exampleRedA_resultVector_eq_B' y x]
  refine ⟨fun s₁ s₂ hs ↦ ?_, hsEq⟩
  fin_cases s₁ <;> fin_cases s₂ <;>
    first
    | rfl
    | ( have h := hs [false] [()]
        simp only [resultVector_cons_cons_apply, resultVector_nil_nil, mul_one,
          Fin.sum_univ_three, exampleRedB'_p] at h
        norm_num at h )

/-- `exampleRedB` and `exampleRedB'` are non-isomorphic despite being reduced and
`S`-equivalent. -/
theorem exampleRedB_not_iso_B' : IsEmpty (AutomatonIso exampleRedB exampleRedB') := by
  refine ⟨fun e ↦ ?_⟩
  have hp := e.map_p false 0 () 2
  simp only [exampleRedB_p] at hp
  obtain ⟨x0, hx0⟩ : ∃ x0, e.toEquiv 0 = x0 := ⟨_, rfl⟩
  obtain ⟨x2, hx2⟩ : ∃ x2, e.toEquiv 2 = x2 := ⟨_, rfl⟩
  rw [hx0, hx2] at hp
  fin_cases x0 <;> fin_cases x2 <;> simp only [exampleRedB'_p] at hp <;> norm_num at hp

end Isomorphism

end StochasticAutomaton

end Papers.arxiv_2103_14423
