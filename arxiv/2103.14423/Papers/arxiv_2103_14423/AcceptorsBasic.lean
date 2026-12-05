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

public import Mathlib.Computability.DFA
public import Mathlib.Computability.MyhillNerode
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Papers.arxiv_2103_14423.Equivalence

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stochastic Acceptors: Basic Theory, Examples, and Zero-Stochastic Languages

This module formalizes the first part of Chapter 9 ("Stochastic Acceptors") of Cakir, Saleemi,
and Zimmermann, *On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`, lines 4438–4708):
stochastic acceptors on canonical row-stochastic transition matrices
(`ProbabilityTheory.IsStochasticMatrix`), extended word transition probabilities and matrices,
deterministic acceptors and cut-point languages, worked Chapter 9 examples, stochastic and regular
language classes, and the powerset construction proving that every `0`-stochastic language is
regular.

## Main declarations

- `StochasticAcceptor`, `isStochasticMatrix_fin2`, `StochasticAcceptor.finalVec`,
  `StochasticAcceptor.finalSet`, `StochasticAcceptor.reindex`.
- `StochasticAcceptor.wordProb`, `StochasticAcceptor.sum_wordProb_eq_one`,
  `StochasticAcceptor.wordProb_append`, `StochasticAcceptor.wordMatrix`,
  `StochasticAcceptor.wordMatrix_append`, `StochasticAcceptor.wordMatrix_eq_prod_map`,
  `StochasticAcceptor.acceptProb`, `StochasticAcceptor.acceptedLanguage`,
  `StochasticAcceptor.IsDeterministic`, `StochasticAcceptor.ofDFA`.
- `exampleAcceptor`, `parityAcceptor`, `exampleSA0`, `exampleSA0_acceptedLanguage_isRegular`.
- `IsLambdaStochastic`, `IsStochasticLanguage`, `IsLambdaRegular`, `IsRegularAcceptor`,
  `isRegularAcceptor_iff_isRegular`, `Language.IsRegular.isStochasticLanguage`.
- `StochasticAcceptor.powersetDFA`, `StochasticAcceptor.powersetAcceptor`,
  `isRegular_acceptedLanguage_zero`, `IsLambdaStochastic.isRegular_zero`,
  `exampleSA0_powerset`, `exists_singleInit_deterministic_of_isDeterministic`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 9, lines 4438–4708):
  - Definition, extended probabilities (``–``),
    ``, ``, ``:
    `StochasticAcceptor`, `wordProb`, `sum_wordProb_eq_one`, `wordProb_append`, `wordMatrix`,
    `wordMatrix_append`, `wordMatrix_eq_prod_map`, `acceptProb`.
  - Worked & parity examples, cut-point languages, Example ``, language classes:
    `exampleAcceptor`, `exampleAcceptor_acceptProb_len3`, `IsDeterministic`, `parityAcceptor`,
    `parityAcceptor_acceptProb_len3`, `acceptedLanguage`, `acceptedLanguage_one_eq_zero`,
    `exampleSA0`, `exampleSA0_acceptedLanguage`, `exampleSA0_acceptedLanguage_isRegular`,
    `IsLambdaStochastic`, `IsStochasticLanguage`, `IsLambdaRegular`, `IsRegularAcceptor`,
    `isRegularAcceptor_iff_isRegular`.
  - Propositions `` and ``: `powersetDFA`, `powersetAcceptor`,
    `isLambdaRegular_zero_acceptedLanguage_zero`, `isRegular_acceptedLanguage_zero`,
    `IsLambdaStochastic.isRegular_zero`, `exampleSA0_powerset`,
    `exists_singleInit_deterministic_of_isDeterministic`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace Papers.arxiv_2103_14423

/-- A stochastic acceptor `A = (S, α, P, \pi, f)` with a nonempty finite state set `S`, input
alphabet `α`, row-stochastic transition matrices `P(a)`, initial distribution `\pi`, and Boolean
final-state vector `f`. -/
@[ext]
structure StochasticAcceptor (S α : Type*) [Fintype S] where
  /-- Nonemptiness of the finite state set `S`. -/
  nonempty : Nonempty S
  /-- Transition probability matrix `P(a)` for each input symbol `a : α`. -/
  P : α → Matrix S S ℝ
  /-- Each transition matrix `P(a)` is row-stochastic. -/
  stochastic : ∀ a : α, IsStochasticMatrix (P a)
  /-- Initial state distribution `\pi`. -/
  init : StateDistribution S
  /-- Final state indicator `f : S → Bool`. -/
  final : S → Bool

/-- A `2 × 2` real matrix with nonnegative entries and row sums equal to `1` is row-stochastic. -/
theorem isStochasticMatrix_fin2 (M : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : 0 ≤ M 0 0) (h01 : 0 ≤ M 0 1) (hr0 : M 0 0 + M 0 1 = 1)
    (h10 : 0 ≤ M 1 0) (h11 : 0 ≤ M 1 1) (hr1 : M 1 0 + M 1 1 = 1) :
    IsStochasticMatrix M := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> assumption
  · fin_cases i <;> simp [Fin.sum_univ_two, hr0, hr1]

namespace StochasticAcceptor

section Basic

variable {S α : Type*} [Fintype S] (A : StochasticAcceptor S α)

/-- Final state indicator as a real-valued column vector `f : S → ℝ`. -/
def finalVec (s : S) : ℝ := if A.final s then 1 else 0

@[simp] theorem finalVec_apply (s : S) : A.finalVec s = if A.final s then 1 else 0 := rfl
theorem finalVec_nonneg (s : S) : 0 ≤ A.finalVec s := by
  rw [finalVec_apply]; split_ifs <;> norm_num

/-- Every entry of the final-state indicator vector is at most `1`. -/
theorem finalVec_le_one (s : S) : A.finalVec s ≤ 1 := by
  rw [finalVec_apply]; split_ifs <;> norm_num

/-- Set of accepting states `F = \{s \in S \mid f(s) = \mathrm{true}\}`. -/
def finalSet : Set S := { s | A.final s = true }

@[simp] theorem mem_finalSet (s : S) : s ∈ A.finalSet ↔ A.final s = true := Iff.rfl
@[simp] theorem P_nonneg (a : α) (s s' : S) : 0 ≤ A.P a s s' := (A.stochastic a).1 s s'
@[simp] theorem sum_P_eq_one (a : α) (s : S) : ∑ s' : S, A.P a s s' = 1 := (A.stochastic a).2 s

/-- Every one-step transition probability is at most `1`. -/
theorem P_le_one (a : α) (s s' : S) : A.P a s s' ≤ 1 :=
  (A.sum_P_eq_one a s) ▸
    Finset.single_le_sum (fun t _ ↦ A.P_nonneg a s t) (Finset.mem_univ s')

/-- Reindex the state set of a stochastic acceptor along an equivalence `e : S ≃ S'`. -/
noncomputable def reindex {S' : Type*} [Fintype S'] (e : S ≃ S') :
    StochasticAcceptor S' α where
  nonempty := ⟨e A.nonempty.some⟩
  P a := Matrix.of fun s₁ s₂ ↦ A.P a (e.symm s₁) (e.symm s₂)
  stochastic a := ⟨fun s₁ s₂ ↦ A.P_nonneg a (e.symm s₁) (e.symm s₂), fun s₁ ↦ by
    simp only [Matrix.of_apply]
    rw [Fintype.sum_equiv e.symm _ (fun s' ↦ A.P a (e.symm s₁) s') (fun _ ↦ rfl)]
    exact A.sum_P_eq_one a (e.symm s₁)⟩
  init :=
    { toFun := fun s' ↦ A.init (e.symm s')
      nonneg := fun s' ↦ A.init.coe_nonneg (e.symm s')
      sum_eq_one := by
        rw [Fintype.sum_equiv e.symm _ (fun s ↦ A.init s) (fun _ ↦ rfl)]
        exact A.init.coe_sum_eq_one }
  final s' := A.final (e.symm s')

@[simp] theorem reindex_P {S' : Type*} [Fintype S'] (e : S ≃ S') (a : α) (s₁ s₂ : S') :
    (A.reindex e).P a s₁ s₂ = A.P a (e.symm s₁) (e.symm s₂) := rfl
@[simp] theorem reindex_init {S' : Type*} [Fintype S'] (e : S ≃ S') (s' : S') :
    (A.reindex e).init s' = A.init (e.symm s') := rfl
@[simp] theorem reindex_final {S' : Type*} [Fintype S'] (e : S ≃ S') (s' : S') :
    (A.reindex e).final s' = A.final (e.symm s') := rfl

end Basic

section WordProb

variable {S α : Type*} [Fintype S] (A : StochasticAcceptor S α)

/-- Extended conditional transition probability `\hat{p}(s' \mid x, s)` of reaching state `s'`
from state `s` after reading input word `x`. -/
noncomputable def wordProb (s' : S) : List α → S → ℝ
  | [], s => by classical exact if s = s' then 1 else 0
  | a :: x, s => ∑ t : S, A.P a s t * wordProb s' x t

@[simp] theorem wordProb_nil [DecidableEq S] (s' s : S) :
    A.wordProb s' [] s = if s = s' then 1 else 0 := by classical simp [wordProb]
@[simp] theorem wordProb_cons (s' : S) (a : α) (x : List α) (s : S) :
    A.wordProb s' (a :: x) s = ∑ t : S, A.P a s t * A.wordProb s' x t := rfl
theorem wordProb_singleton (s' : S) (a : α) (s : S) :
    A.wordProb s' [a] s = A.P a s s' := by classical rw [wordProb_cons]; simp
@[simp] theorem wordProb_nonneg (s' : S) (x : List α) (s : S) : 0 ≤ A.wordProb s' x s := by
  classical induction x generalizing s with
  | nil => rw [wordProb_nil]; split_ifs <;> norm_num
  | cons a x' ih =>
    rw [wordProb_cons]
    exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (A.P_nonneg a s t) (ih t)

/-- Normalization of extended word transition probabilities: `∑ s', \hat{p}(s' \mid x, s) = 1`. -/
@[simp] theorem sum_wordProb_eq_one (x : List α) (s : S) : ∑ s' : S, A.wordProb s' x s = 1 := by
  classical induction x generalizing s with
  | nil => simp
  | cons a x' ih =>
    simp only [wordProb_cons]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ih, mul_one, A.sum_P_eq_one]

/-- Every extended word transition probability is at most `1`. -/
theorem wordProb_le_one (s' : S) (x : List α) (s : S) : A.wordProb s' x s ≤ 1 :=
  (A.sum_wordProb_eq_one x s) ▸
    Finset.single_le_sum (fun t _ ↦ A.wordProb_nonneg t x s) (Finset.mem_univ s')

/-- Chapman–Kolmogorov concatenation identity:
`p(s' \mid x x', s) = ∑ t, p(t \mid x, s) * p(s' \mid x', t)`. -/
theorem wordProb_append (s' : S) (x x' : List α) (s : S) :
    A.wordProb s' (x ++ x') s = ∑ t : S, A.wordProb t x s * A.wordProb s' x' t := by
  classical induction x generalizing s with
  | nil => simp
  | cons a x₀ ih =>
    simp only [List.cons_append, wordProb_cons, ih]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

end WordProb

section WordMatrix

variable {S α : Type*} [Fintype S] (A : StochasticAcceptor S α)

/-- Word transition matrix `P(x)` whose `(s, s')`-entry is `\hat{p}(s' \mid x, s)`. -/
noncomputable def wordMatrix (x : List α) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ A.wordProb s' x s

theorem wordMatrix_apply (x : List α) (s s' : S) :
    A.wordMatrix x s s' = A.wordProb s' x s := rfl
@[simp] theorem wordMatrix_nil [DecidableEq S] : A.wordMatrix [] = 1 := by
  ext s s'; rw [wordMatrix_apply, wordProb_nil, Matrix.one_apply]
@[simp] theorem wordMatrix_cons (a : α) (x : List α) :
    A.wordMatrix (a :: x) = A.P a * A.wordMatrix x := by
  ext s s'; simp [wordMatrix_apply, Matrix.mul_apply]
theorem wordMatrix_singleton (a : α) : A.wordMatrix [a] = A.P a := by
  ext s s'; rw [wordMatrix_apply, wordProb_singleton]

/-- Every word transition matrix `P(x)` is row-stochastic. -/
theorem wordMatrix_mem_stochastic (x : List α) : IsStochasticMatrix (A.wordMatrix x) :=
  ⟨fun s s' ↦ A.wordProb_nonneg s' x s, fun s ↦ A.sum_wordProb_eq_one x s⟩

/-- Multiplicative law for word transition matrices: `P(x x') = P(x) * P(x')`. -/
theorem wordMatrix_append (x x' : List α) :
    A.wordMatrix (x ++ x') = A.wordMatrix x * A.wordMatrix x' := by
  ext s s'; simp [wordMatrix_apply, Matrix.mul_apply, A.wordProb_append]

/-- Product representation `P(x_1 \dots x_k) = P(x_1) \cdots P(x_k)`. -/
theorem wordMatrix_eq_prod_map [DecidableEq S] (x : List α) :
    A.wordMatrix x = (x.map A.P).prod := by
  induction x with
  | nil => simp
  | cons a x' ih => simp [ih]

@[simp]
theorem reindex_wordMatrix {S' : Type*} [Fintype S'] (e : S ≃ S') (x : List α) (s₁ s₂ : S') :
    (A.reindex e).wordMatrix x s₁ s₂ = A.wordMatrix x (e.symm s₁) (e.symm s₂) := by
  induction x generalizing s₁ s₂ with
  | nil => classical simp [wordMatrix_apply]
  | cons a x' ih =>
    simp only [wordMatrix_cons, Matrix.mul_apply, reindex_P]
    exact Fintype.sum_equiv e.symm
      (fun t ↦ A.P a (e.symm s₁) (e.symm t) * (A.reindex e).wordMatrix x' t s₂)
      (fun t ↦ A.P a (e.symm s₁) t * A.wordMatrix x' t (e.symm s₂)) (fun t ↦ by rw [ih])

/-- Acceptance probability `\pi P(x) f` of input word `x` in stochastic acceptor `A`. -/
noncomputable def acceptProb (x : List α) : ℝ :=
  ∑ s : S, A.init s * ∑ s' : S, A.wordMatrix x s s' * A.finalVec s'

theorem acceptProb_def (x : List α) :
    A.acceptProb x = ∑ s : S, A.init s * ∑ s' : S, A.wordMatrix x s s' * A.finalVec s' := rfl
theorem acceptProb_apply (x : List α) :
    A.acceptProb x = ∑ s : S, A.init s * ∑ s' : S, A.wordProb s' x s * A.finalVec s' := rfl
theorem acceptProb_eq_dotProduct (x : List α) :
    A.acceptProb x = A.init ⬝ᵥ (A.wordMatrix x *ᵥ A.finalVec) := rfl

@[simp] theorem acceptProb_nil : A.acceptProb [] = ∑ s : S, A.init s * A.finalVec s := by
  classical
  rw [acceptProb_def, wordMatrix_nil]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg (A.init s * ·) ?_
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Factorization of acceptance probability on concatenated words `x ++ x'`. -/
theorem acceptProb_append (x x' : List α) :
    A.acceptProb (x ++ x') =
      ∑ t : S, (∑ s : S, A.init s * A.wordMatrix x s t) *
        (∑ s' : S, A.wordMatrix x' t s' * A.finalVec s') := by
  rw [acceptProb_def, A.wordMatrix_append]
  calc ∑ s : S, A.init s * ∑ s' : S, (A.wordMatrix x * A.wordMatrix x') s s' * A.finalVec s'
      = ∑ s : S, ∑ s' : S, ∑ t : S,
          A.init s * A.wordMatrix x s t * (A.wordMatrix x' t s' * A.finalVec s') := by
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    _ = ∑ s : S, ∑ t : S, ∑ s' : S,
          A.init s * A.wordMatrix x s t * (A.wordMatrix x' t s' * A.finalVec s') :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ t : S, ∑ s : S, ∑ s' : S,
          A.init s * A.wordMatrix x s t * (A.wordMatrix x' t s' * A.finalVec s') := Finset.sum_comm
    _ = ∑ t : S, (∑ s : S, A.init s * A.wordMatrix x s t) *
          (∑ s' : S, A.wordMatrix x' t s' * A.finalVec s') := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

@[simp] theorem acceptProb_nonneg (x : List α) : 0 ≤ A.acceptProb x :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (A.init.coe_nonneg s)
    (Finset.sum_nonneg fun s' _ ↦ mul_nonneg (A.wordProb_nonneg s' x s) (A.finalVec_nonneg s'))

/-- Every acceptance probability lies in `[0, 1]`. -/
theorem acceptProb_le_one (x : List α) : A.acceptProb x ≤ 1 := by
  rw [acceptProb_def]
  have hle : ∑ s : S, A.init s * ∑ s' : S, A.wordMatrix x s s' * A.finalVec s' ≤
      ∑ s : S, A.init s * ∑ s' : S, A.wordMatrix x s s' * (1 : ℝ) :=
    Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun s' _ ↦
        mul_le_mul_of_nonneg_left (A.finalVec_le_one s') (A.wordProb_nonneg s' x s))
      (A.init.coe_nonneg s)
  have h1 : ∑ s : S, A.init s * ∑ s' : S, A.wordMatrix x s s' * (1 : ℝ) = 1 := by
    simp_rw [mul_one, wordMatrix_apply, A.sum_wordProb_eq_one, mul_one, A.init.coe_sum_eq_one]
  exact hle.trans_eq h1

@[simp]
theorem reindex_acceptProb {S' : Type*} [Fintype S'] (e : S ≃ S') (x : List α) :
    (A.reindex e).acceptProb x = A.acceptProb x := by
  simp only [acceptProb_def, reindex_init, reindex_wordMatrix, finalVec_apply, reindex_final]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦
    congrArg _ (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl)

end WordMatrix

section Languages

variable {S α : Type*} [Fintype S] (A : StochasticAcceptor S α)

/-- Language `L_{A, \lambda} = \{x \in \alpha^* \mid \pi P(x) f > \lambda\}` accepted by `A`
with cut point `\lambda`. -/
def acceptedLanguage (lam : ℝ) : Language α := { x | lam < A.acceptProb x }

@[simp] theorem mem_acceptedLanguage (lam : ℝ) (x : List α) :
    x ∈ A.acceptedLanguage lam ↔ lam < A.acceptProb x := Iff.rfl

/-- For cut point `1`, the accepted language `L_{A, 1}` is always empty (`0 : Language α`). -/
@[simp] theorem acceptedLanguage_one_eq_zero : A.acceptedLanguage 1 = 0 := by
  ext x; rw [mem_acceptedLanguage, Language.zero_def]
  exact ⟨fun hlt ↦ (not_lt.2 (A.acceptProb_le_one x)) hlt, False.elim⟩

@[simp]
theorem reindex_acceptedLanguage {S' : Type*} [Fintype S'] (e : S ≃ S') (lam : ℝ) :
    (A.reindex e).acceptedLanguage lam = A.acceptedLanguage lam := by
  ext x; rw [mem_acceptedLanguage, mem_acceptedLanguage, A.reindex_acceptProb e x]

end Languages

section Deterministic

variable {S α : Type*} [Fintype S] (A : StochasticAcceptor S α)

/-- A stochastic acceptor is deterministic if each transition matrix `P(a)` has a unique entry
equal to `1` in every row. -/
def IsDeterministic : Prop := ∀ a : α, ∀ s : S, ∃! s' : S, A.P a s s' = 1

theorem isDeterministic_iff [DecidableEq S] :
    A.IsDeterministic ↔
      ∃ δ : S → α → S, ∀ a : α, ∀ s s' : S, A.P a s s' = if s' = δ s a then 1 else 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨δ, hδ⟩ a s ↦ ⟨δ s a, by simp [hδ], fun t ht ↦ ?_⟩⟩
  · choose δ hδ using fun s a ↦ (h a s).exists; refine ⟨δ, fun a s s' ↦ ?_⟩
    by_cases hs' : s' = δ s a
    · simp [hs', hδ s a]
    · simp only [hs', ↓reduceIte]
      have hsum : ∑ t : S, A.P a s t = 1 := A.sum_P_eq_one a s
      have hsplit : ∑ t : S, A.P a s t =
          A.P a s (δ s a) + ∑ t ∈ Finset.univ.erase (δ s a), A.P a s t :=
        (Finset.add_sum_erase Finset.univ (fun t ↦ A.P a s t) (Finset.mem_univ (δ s a))).symm
      have hzero : ∑ t ∈ Finset.univ.erase (δ s a), A.P a s t = 0 := by linarith [hδ s a]
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ A.P_nonneg a s t)).1 hzero s'
        (Finset.mem_erase.2 ⟨hs', Finset.mem_univ s'⟩)
  · simp only [hδ a s t] at ht; split_ifs at ht with heq
    · exact heq
    · norm_num at ht

/-- Determinism is preserved under reindexing of the state set. -/
theorem IsDeterministic.reindex {A : StochasticAcceptor S α} {S' : Type*} [Fintype S']
    (e : S ≃ S') (h : A.IsDeterministic) : (A.reindex e).IsDeterministic := by
  intro a s'; obtain ⟨t, ht, huniq⟩ := h a (e.symm s')
  exact ⟨e t, by simpa using ht, fun u hu ↦
    ((Equiv.eq_symm_apply e).1 (huniq (e.symm u) (by simpa using hu)).symm).symm⟩

/-- Construct a deterministic stochastic acceptor from a finite-state `DFA`. -/
noncomputable def ofDFA {σ : Type*} [Fintype σ] (M : DFA α σ) : StochasticAcceptor σ α := by
  classical
  exact
    { nonempty := ⟨M.start⟩
      P a := Matrix.of fun s s' ↦ if s' = M.step s a then 1 else 0
      stochastic a := ⟨fun s s' ↦ by simp only [Matrix.of_apply]; split_ifs <;> norm_num,
        fun s ↦ by simp⟩
      init := StateDistribution.single M.start
      final s := decide (s ∈ M.accept) }

/-- The stochastic acceptor built from a `DFA` is deterministic. -/
theorem ofDFA_isDeterministic {σ : Type*} [Fintype σ] (M : DFA α σ) :
    (ofDFA M).IsDeterministic := by
  classical rw [isDeterministic_iff]; exact ⟨M.step, fun _ _ _ ↦ rfl⟩

@[simp] theorem ofDFA_init {σ : Type*} [Fintype σ] (M : DFA α σ) :
    (ofDFA M).init = StateDistribution.single M.start := rfl

/-- The word transition matrix of `ofDFA M` is the indicator of `M.evalFrom`. -/
theorem ofDFA_wordMatrix {σ : Type*} [Fintype σ] [DecidableEq σ] (M : DFA α σ) (x : List α)
    (s s' : σ) :
    (ofDFA M).wordMatrix x s s' = if s' = M.evalFrom s x then 1 else 0 := by
  classical induction x generalizing s with
  | nil =>
    simp only [wordMatrix_nil, Matrix.one_apply, DFA.evalFrom_nil]
    by_cases h : s' = s
    · simp [h]
    · simp [h, Ne.symm h]
  | cons a x' ih =>
    simp only [wordMatrix_cons, Matrix.mul_apply, ih, DFA.evalFrom_cons]
    have hP : ∀ t : σ, (ofDFA M).P a s t = if t = M.step s a then 1 else 0 :=
      fun t ↦ by classical simp [ofDFA]
    simp only [hP, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases h : s' = M.evalFrom (M.step s a) x' <;> simp [h]

@[simp]
theorem ofDFA_acceptProb {σ : Type*} [Fintype σ] (M : DFA α σ) (x : List α) :
    (ofDFA M).acceptProb x = by classical exact if x ∈ M.accepts then 1 else 0 := by
  classical
  simp only [acceptProb_def, ofDFA_wordMatrix, finalVec_apply, DFA.mem_accepts, DFA.eval,
    ofDFA_init, StateDistribution.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  by_cases h : M.evalFrom M.start x ∈ M.accept <;> simp [ofDFA, h]

/-- For every cut point `\lambda \in [0, 1)`, `ofDFA M` recognizes `M.accepts`. -/
theorem ofDFA_acceptedLanguage {σ : Type*} [Fintype σ] (M : DFA α σ) {lam : ℝ}
    (h0 : 0 ≤ lam) (h1 : lam < 1) :
    (ofDFA M).acceptedLanguage lam = M.accepts := by
  classical ext x; rw [mem_acceptedLanguage, ofDFA_acceptProb]
  split_ifs with hx
  · exact iff_of_true h1 hx
  · exact iff_of_false (not_lt.2 h0) hx

end Deterministic

end StochasticAcceptor

section ExamplesCh9

/-- Two-state stochastic acceptor over `Bool` (`false` = `a`, `true` = `b`) from Chapter 9. -/
noncomputable def exampleAcceptor : StochasticAcceptor (Fin 2) Bool where
  nonempty := ⟨0⟩
  P b :=
    if b then Matrix.of ![![(1 / 4 : ℝ), 3 / 4], ![1 / 8, 7 / 8]]
    else Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]]
  stochastic b := by
    cases b <;> exact isStochasticMatrix_fin2 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  init := StateDistribution.single 0
  final s := s == 1

@[simp] theorem exampleAcceptor_P (b : Bool) :
    exampleAcceptor.P b =
      if b then Matrix.of ![![(1 / 4 : ℝ), 3 / 4], ![1 / 8, 7 / 8]]
      else Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]] := rfl
@[simp] theorem exampleAcceptor_init : exampleAcceptor.init = StateDistribution.single 0 := rfl
@[simp] theorem exampleAcceptor_final (s : Fin 2) : exampleAcceptor.final s = (s == 1) := rfl

/-- Acceptance probabilities for all eight length-3 words in `exampleAcceptor`. -/
theorem exampleAcceptor_acceptProb_len3 :
    exampleAcceptor.acceptProb [false, false, false] = 7 / 8 ∧
    exampleAcceptor.acceptProb [true, false, false] = 15 / 16 ∧
    exampleAcceptor.acceptProb [false, false, true] = 27 / 32 ∧
    exampleAcceptor.acceptProb [true, false, true] = 55 / 64 ∧
    exampleAcceptor.acceptProb [false, true, false] = 29 / 32 ∧
    exampleAcceptor.acceptProb [true, true, false] = 59 / 64 ∧
    exampleAcceptor.acceptProb [false, true, true] = 109 / 128 ∧
    exampleAcceptor.acceptProb [true, true, true] = 219 / 256 := by
  simp only [StochasticAcceptor.acceptProb_def, StochasticAcceptor.wordMatrix_cons,
    StochasticAcceptor.wordMatrix_nil, Matrix.mul_one, exampleAcceptor_P, exampleAcceptor_init,
    StochasticAcceptor.finalVec_apply, exampleAcceptor_final]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Fin.sum_univ_two, Matrix.mul_apply, StateDistribution.single_apply,
        Fin.isValue]; norm_num

/-- Two-state parity deterministic acceptor over `Bool` (`false` = `a`, `true` = `b`). -/
noncomputable def parityAcceptor : StochasticAcceptor (Fin 2) Bool where
  nonempty := ⟨0⟩
  P b := if b then Matrix.of ![![(0 : ℝ), 1], ![1, 0]] else Matrix.of ![![(1 : ℝ), 0], ![0, 1]]
  stochastic b := by
    cases b <;> exact isStochasticMatrix_fin2 _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  init := StateDistribution.single 0
  final s := s == 1

/-- The parity acceptor `parityAcceptor` is deterministic. -/
theorem parityAcceptor_isDeterministic : parityAcceptor.IsDeterministic := by
  rw [StochasticAcceptor.isDeterministic_iff]
  refine ⟨fun s b ↦ if b then 1 - s else s, fun b s s' ↦ ?_⟩
  cases b <;> fin_cases s <;> fin_cases s' <;> simp [parityAcceptor]

/-- Acceptance probabilities for all eight length-3 words in `parityAcceptor`. -/
theorem parityAcceptor_acceptProb_len3 :
    parityAcceptor.acceptProb [false, false, false] = 0 ∧
    parityAcceptor.acceptProb [true, false, false] = 1 ∧
    parityAcceptor.acceptProb [false, false, true] = 1 ∧
    parityAcceptor.acceptProb [true, false, true] = 0 ∧
    parityAcceptor.acceptProb [false, true, false] = 1 ∧
    parityAcceptor.acceptProb [true, true, false] = 0 ∧
    parityAcceptor.acceptProb [false, true, true] = 0 ∧
    parityAcceptor.acceptProb [true, true, true] = 1 := by
  simp only [StochasticAcceptor.acceptProb_def, StochasticAcceptor.wordMatrix_cons,
    StochasticAcceptor.wordMatrix_nil, Matrix.mul_one, parityAcceptor,
    StochasticAcceptor.finalVec_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply, StateDistribution.single_apply]

/-- Unary two-state stochastic acceptor with `P(a) = [[1/2, 1/2], [0, 1]]`, `\pi = (1, 0)`, and
`f = (0, 1)^T`. -/
noncomputable def exampleSA0 : StochasticAcceptor (Fin 2) Unit where
  nonempty := ⟨0⟩
  P _ := Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]]
  stochastic _ := isStochasticMatrix_fin2 _ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  init := StateDistribution.single 0
  final s := s == 1

@[simp] theorem exampleSA0_P (u : Unit) :
    exampleSA0.P u = Matrix.of ![![(1 / 2 : ℝ), 1 / 2], ![0, 1]] := rfl
@[simp] theorem exampleSA0_init : exampleSA0.init = StateDistribution.single 0 := rfl
@[simp] theorem exampleSA0_final (s : Fin 2) : exampleSA0.final s = (s == 1) := rfl

/-- Closed-form transition matrix `P(a^k)` for `exampleSA0`. -/
theorem exampleSA0_wordMatrix (k : ℕ) :
    exampleSA0.wordMatrix (List.replicate k ()) =
      Matrix.of ![![(1 / 2 : ℝ) ^ k, 1 - (1 / 2 : ℝ) ^ k], ![0, 1]] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [List.replicate_succ, StochasticAcceptor.wordMatrix_cons, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Acceptance probability of `a^k` in `exampleSA0` equals `1 - 1 / 2^k`. -/
theorem exampleSA0_acceptProb (k : ℕ) :
    exampleSA0.acceptProb (List.replicate k ()) = 1 - (1 / 2 : ℝ) ^ k := by
  rw [StochasticAcceptor.acceptProb_def, exampleSA0_wordMatrix]
  simp [StateDistribution.single_apply]

/-- For `1 - 1 / 2^l \le \lambda < 1 - 1 / 2^{l+1}`, `exampleSA0` accepts all words of length
strictly greater than `l`. -/
theorem exampleSA0_acceptedLanguage {lam : ℝ} {l : ℕ}
    (hl1 : 1 - (1 / 2 : ℝ) ^ l ≤ lam) (hl2 : lam < 1 - (1 / 2 : ℝ) ^ (l + 1)) :
    exampleSA0.acceptedLanguage lam = ({ x : List Unit | l < x.length } : Language Unit) := by
  ext x; have hx : x = List.replicate x.length () := List.eq_replicate_of_mem fun _ _ ↦ rfl
  change lam < exampleSA0.acceptProb x ↔ l < x.length
  rw [hx, exampleSA0_acceptProb, List.length_replicate]
  refine ⟨fun hlt ↦ by_contra fun hle ↦ ?_, fun hk ↦ ?_⟩
  · have hpow : (1 / 2 : ℝ) ^ l ≤ (1 / 2 : ℝ) ^ x.length := by
      simpa only [one_div, inv_pow] using
        inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ x.length)
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_not_gt hle))
    linarith
  · have hpow : (1 / 2 : ℝ) ^ x.length ≤ (1 / 2 : ℝ) ^ (l + 1) := by
      simpa only [one_div, inv_pow] using
        inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (l + 1))
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
    linarith

/-- For every real cut point `\lambda`, the language recognized by `exampleSA0` is regular. -/
theorem exampleSA0_acceptedLanguage_isRegular (lam : ℝ) :
    (exampleSA0.acceptedLanguage lam).IsRegular := by
  rcases lt_or_ge lam 0 with hneg | h0
  · refine Language.isRegular_iff.{0, 0}.mpr ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), Set.univ⟩, ?_⟩
    ext x
    simp only [DFA.mem_accepts, Set.mem_univ, StochasticAcceptor.mem_acceptedLanguage, true_iff]
    exact hneg.trans_le (exampleSA0.acceptProb_nonneg x)
  · rcases le_or_gt 1 lam with hge1 | hlt
    · refine Language.isRegular_iff.{0, 0}.mpr ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), ∅⟩, ?_⟩
      ext x
      simp only [DFA.mem_accepts, Set.mem_empty_iff_false, StochasticAcceptor.mem_acceptedLanguage,
        false_iff, not_lt]
      exact (exampleSA0.acceptProb_le_one x).trans hge1
    · obtain ⟨k, hk⟩ :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).eventually
          (gt_mem_nhds (sub_pos.2 hlt)) |>.exists
      let P : ℕ → Prop := fun m ↦ lam < 1 - (1 / 2 : ℝ) ^ m
      have hP : ∃ m : ℕ, P m := ⟨k, by dsimp [P]; linarith⟩
      classical obtain ⟨m₀, hm₀, hm₀_min⟩ : ∃ m₀ : ℕ, P m₀ ∧ ∀ n < m₀, ¬ P n :=
        ⟨Nat.find hP, Nat.find_spec hP, fun n hn ↦ Nat.find_min hP hn⟩
      have hm₀_pos : 0 < m₀ := by
        by_contra hz
        rw [Nat.eq_zero_of_not_pos hz] at hm₀
        dsimp [P] at hm₀; norm_num at hm₀; linarith
      obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hm₀_pos.ne'
      subst hl
      have hle : 1 - (1 / 2 : ℝ) ^ l ≤ lam := not_lt.1 (hm₀_min l (Nat.lt_succ_self l))
      rw [exampleSA0_acceptedLanguage hle hm₀]
      let M : DFA Unit (Fin (l + 2)) :=
        { step := fun s _ ↦ if h : s.val < l + 1 then ⟨s.val + 1, Nat.succ_lt_succ h⟩ else s
          start := 0, accept := { ⟨l + 1, Nat.lt_succ_self (l + 1)⟩ } }
      have hstep : ∀ s : Fin (l + 2), (M.step s ()).val = min (s.val + 1) (l + 1) := fun s ↦ by
        dsimp [M]; split_ifs with hlt_s
        · exact (min_eq_left (Nat.succ_le_of_lt hlt_s)).symm
        · have hs : s.val = l + 1 := by omega
          rw [hs]; exact (min_eq_right (Nat.le_succ _)).symm
      have heval : ∀ x : List Unit, (M.eval x).val = min x.length (l + 1) := fun x ↦ by
        induction x using List.reverseRecOn with
        | nil => simp [M]
        | append_singleton x' _ ih =>
          rw [DFA.eval_append_singleton, hstep, ih, List.length_append, List.length_singleton]
          omega
      refine Language.isRegular_iff.{0, 0}.mpr ⟨Fin (l + 2), inferInstance, M, ?_⟩
      ext x; change (M.eval x ∈ M.accept) ↔ l < x.length
      simp only [M, Set.mem_singleton_iff, Fin.ext_iff, heval x]; omega

end ExamplesCh9

section LanguageClasses

/-- A language `L` is `\lambda`-stochastic (`0 \le \lambda \le 1`) if `L = L_{A, \lambda}` for
some stochastic acceptor `A`. -/
def IsLambdaStochastic {α : Type*} (lam : ℝ) (L : Language α) : Prop :=
  0 ≤ lam ∧ lam ≤ 1 ∧
    ∃ (S : Type) (_ : Fintype S) (A : StochasticAcceptor S α), A.acceptedLanguage lam = L

/-- A language `L` is stochastic if it is `\lambda`-stochastic for some cut point `\lambda`. -/
def IsStochasticLanguage {α : Type*} (L : Language α) : Prop :=
  ∃ lam : ℝ, IsLambdaStochastic lam L

/-- A language `L` is `\lambda`-regular (`0 \le \lambda \le 1`) if `L = L_{A, \lambda}` for some
deterministic stochastic acceptor `A`. -/
def IsLambdaRegular {α : Type*} (lam : ℝ) (L : Language α) : Prop :=
  0 ≤ lam ∧ lam ≤ 1 ∧
    ∃ (S : Type) (_ : Fintype S) (A : StochasticAcceptor S α),
      A.IsDeterministic ∧ A.acceptedLanguage lam = L

/-- A language `L` is acceptor-regular if it is `\lambda`-regular for some cut point `\lambda`. -/
def IsRegularAcceptor {α : Type*} (L : Language α) : Prop :=
  ∃ lam : ℝ, IsLambdaRegular lam L

/-- Universe-polymorphic characterization of `IsLambdaStochastic`. -/
theorem isLambdaStochastic_iff {α : Type*} (lam : ℝ) (L : Language α) :
    IsLambdaStochastic lam L ↔
      0 ≤ lam ∧ lam ≤ 1 ∧
        ∃ (S : Type*) (_ : Fintype S) (A : StochasticAcceptor S α),
          A.acceptedLanguage lam = L :=
  ⟨fun ⟨h0, h1, S, hfin, A, hA⟩ ↦
    let _ := hfin
    ⟨h0, h1, ULift S, inferInstance, A.reindex Equiv.ulift.symm, by simpa using hA⟩,
   fun ⟨h0, h1, S, hfin, A, hA⟩ ↦
    let _ := hfin
    ⟨h0, h1, Fin (Fintype.card S), inferInstance, A.reindex (Fintype.equivFin S),
      by simpa using hA⟩⟩

/-- Universe-polymorphic characterization of `IsLambdaRegular`. -/
theorem isLambdaRegular_iff {α : Type*} (lam : ℝ) (L : Language α) :
    IsLambdaRegular lam L ↔
      0 ≤ lam ∧ lam ≤ 1 ∧
        ∃ (S : Type*) (_ : Fintype S) (A : StochasticAcceptor S α),
          A.IsDeterministic ∧ A.acceptedLanguage lam = L :=
  ⟨fun ⟨h0, h1, S, hfin, A, hdet, hA⟩ ↦
    let _ := hfin
    ⟨h0, h1, ULift S, inferInstance, A.reindex Equiv.ulift.symm, hdet.reindex Equiv.ulift.symm,
      by simpa using hA⟩,
   fun ⟨h0, h1, S, hfin, A, hdet, hA⟩ ↦
    let _ := hfin
    ⟨h0, h1, Fin (Fintype.card S), inferInstance, A.reindex (Fintype.equivFin S),
      hdet.reindex (Fintype.equivFin S), by simpa using hA⟩⟩

/-- Every `\lambda`-regular language is `\lambda`-stochastic. -/
theorem IsLambdaRegular.isLambdaStochastic {α : Type*} {lam : ℝ} {L : Language α}
    (h : IsLambdaRegular lam L) : IsLambdaStochastic lam L :=
  ⟨h.1, h.2.1, let ⟨S, hfin, A, _, hA⟩ := h.2.2; ⟨S, hfin, A, hA⟩⟩

/-- Every acceptor-regular language is a stochastic language. -/
theorem IsRegularAcceptor.isStochasticLanguage {α : Type*} {L : Language α}
    (h : IsRegularAcceptor L) : IsStochasticLanguage L :=
  let ⟨lam, hlam⟩ := h; ⟨lam, hlam.isLambdaStochastic⟩

/-- Every deterministic acceptor recognizes a regular language in the sense of `Language.IsRegular`
for every cut point `\lambda`. -/
theorem StochasticAcceptor.IsDeterministic.isRegular {S α : Type*} [Fintype S]
    {A : StochasticAcceptor S α} (hdet : A.IsDeterministic) (lam : ℝ) :
    (A.acceptedLanguage lam).IsRegular := by
  classical
  obtain ⟨δ, hδ⟩ := (A.isDeterministic_iff).1 hdet
  have hmat : ∀ (x : List α) (s s' : S),
      A.wordMatrix x s s' = if s' = List.foldl δ s x then 1 else 0 := by
    intro x; induction x with
    | nil =>
      intro s s'; simp only [StochasticAcceptor.wordMatrix_nil, Matrix.one_apply, List.foldl_nil]
      by_cases h : s' = s
      · simp [h]
      · simp [h, Ne.symm h]
    | cons a x' ih =>
      intro s s'
      simp only [StochasticAcceptor.wordMatrix_cons, Matrix.mul_apply, hδ, ih, List.foldl_cons,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      by_cases h : s' = List.foldl δ (δ s a) x' <;> simp [h]
  let M : DFA α (S → S) :=
    { step := fun f a s ↦ δ (f s) a, start := id
      accept := { f : S → S | lam < ∑ s : S, A.init s * A.finalVec (f s) } }
  have heval : ∀ (f : S → S) (x : List α), M.evalFrom f x = fun s ↦ List.foldl δ (f s) x := by
    intro f x; induction x generalizing f with
    | nil => rfl
    | cons a x' ih => simp only [DFA.evalFrom_cons, ih, List.foldl_cons]; rfl
  refine Language.isRegular_iff.mpr ⟨S → S, inferInstance, M, ?_⟩
  ext x; simp only [DFA.mem_accepts, DFA.eval, heval, StochasticAcceptor.mem_acceptedLanguage,
    StochasticAcceptor.acceptProb_def, hmat]
  simp only [M, Set.mem_ofPred_eq, id_eq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- A language is `\lambda`-regular for some `0 \le \lambda \le 1` if and only if it is regular
in the sense of `Language.IsRegular`. -/
theorem isRegularAcceptor_iff_isRegular {α : Type*} (L : Language α) :
    IsRegularAcceptor L ↔ L.IsRegular := by
  refine ⟨fun ⟨lam, _, _, S, _, A, hdet, hA⟩ ↦ hA ▸ hdet.isRegular lam, fun hreg ↦ ?_⟩
  obtain ⟨σ, hfin, M, rfl⟩ := Language.isRegular_iff.{_, 0}.1 hreg
  refine ⟨0, ?_⟩; rw [isLambdaRegular_iff]
  exact ⟨le_rfl, zero_le_one, σ, hfin, StochasticAcceptor.ofDFA M,
    StochasticAcceptor.ofDFA_isDeterministic M,
    StochasticAcceptor.ofDFA_acceptedLanguage M le_rfl zero_lt_one⟩

/-- Every regular language is a stochastic language. -/
theorem Language.IsRegular.isStochasticLanguage {α : Type*} {L : Language α}
    (h : L.IsRegular) : IsStochasticLanguage L :=
  ((isRegularAcceptor_iff_isRegular L).2 h).isStochasticLanguage

end LanguageClasses

section ZeroStochasticAndDeterministic

variable {S α : Type*} [Fintype S] (A : StochasticAcceptor S α)

/-- Powerset deterministic finite automaton `DFA α (Finset S)` associated with `A` for cut point
`0`. -/
noncomputable def StochasticAcceptor.powersetDFA : DFA α (Finset S) where
  step R a := by classical exact Finset.univ.filter fun s' ↦ ∃ s ∈ R, A.P a s s' ≠ 0
  start := by classical exact Finset.univ.filter fun s ↦ A.init s ≠ 0
  accept := { R : Finset S | ∃ s ∈ R, A.final s = true }

@[simp] theorem StochasticAcceptor.mem_powersetDFA_step (R : Finset S) (a : α) (s' : S) :
    s' ∈ A.powersetDFA.step R a ↔ ∃ s ∈ R, A.P a s s' ≠ 0 := by
  classical simp [StochasticAcceptor.powersetDFA]
@[simp] theorem StochasticAcceptor.mem_powersetDFA_start (s : S) :
    s ∈ A.powersetDFA.start ↔ A.init s ≠ 0 := by
  classical simp [StochasticAcceptor.powersetDFA]
@[simp] theorem StochasticAcceptor.mem_powersetDFA_accept (R : Finset S) :
    R ∈ A.powersetDFA.accept ↔ ∃ s ∈ R, A.final s = true := Iff.rfl

/-- Reachability characterization of the powerset automaton `A.powersetDFA`. -/
theorem StochasticAcceptor.mem_powersetDFA_evalFrom (R : Finset S) (x : List α) (s' : S) :
    s' ∈ A.powersetDFA.evalFrom R x ↔ ∃ s ∈ R, A.wordMatrix x s s' ≠ 0 := by
  classical induction x generalizing R with
  | nil => simp [StochasticAcceptor.wordMatrix_apply]
  | cons a x' ih =>
    simp only [DFA.evalFrom_cons, ih, StochasticAcceptor.mem_powersetDFA_step,
      StochasticAcceptor.wordMatrix_cons, Matrix.mul_apply]
    refine ⟨fun ⟨t, ⟨s, hs, hP⟩, hW⟩ ↦ ⟨s, hs, fun heq ↦ mul_ne_zero hP hW ?_⟩,
      fun ⟨s, hs, hsum⟩ ↦ ?_⟩
    · exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        mul_nonneg (A.P_nonneg a s u) (A.wordProb_nonneg s' x' u)).1 heq t (Finset.mem_univ t)
    · by_contra hno; push Not at hno; apply hsum
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases hP : A.P a s t = 0
      · simp [hP]
      · simp [hno t ⟨s, hs, hP⟩]

/-- The powerset DFA `A.powersetDFA` accepts exactly `L_{A, 0}`. -/
theorem StochasticAcceptor.powersetDFA_accepts :
    A.powersetDFA.accepts = A.acceptedLanguage 0 := by
  ext x; simp only [DFA.mem_accepts, DFA.eval, StochasticAcceptor.mem_powersetDFA_accept,
    StochasticAcceptor.mem_powersetDFA_evalFrom, StochasticAcceptor.mem_powersetDFA_start,
    StochasticAcceptor.mem_acceptedLanguage, StochasticAcceptor.acceptProb_def]
  refine ⟨fun ⟨s', ⟨s, hs, hW⟩, hf⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · have hi : 0 < A.init s := lt_of_le_of_ne (A.init.coe_nonneg s) (Ne.symm hs)
    have hw : 0 < A.wordMatrix x s s' := lt_of_le_of_ne (A.wordProb_nonneg s' x s) (Ne.symm hW)
    have hterm : 0 < A.init s * (A.wordMatrix x s s' * A.finalVec s') := by
      rw [A.finalVec_apply, hf]; simp [mul_pos hi hw]
    have hle1 : A.wordMatrix x s s' * A.finalVec s' ≤
        ∑ s₂ : S, A.wordMatrix x s s₂ * A.finalVec s₂ :=
      Finset.single_le_sum (fun s₂ _ ↦
        mul_nonneg (A.wordProb_nonneg s₂ x s) (A.finalVec_nonneg s₂)) (Finset.mem_univ s')
    have hle2 : A.init s * ∑ s₂ : S, A.wordMatrix x s s₂ * A.finalVec s₂ ≤
        ∑ s₁ : S, A.init s₁ * ∑ s₂ : S, A.wordMatrix x s₁ s₂ * A.finalVec s₂ :=
      Finset.single_le_sum (fun s₁ _ ↦ mul_nonneg (A.init.coe_nonneg s₁)
        (Finset.sum_nonneg fun s₂ _ ↦ mul_nonneg (A.wordProb_nonneg s₂ x s₁)
          (A.finalVec_nonneg s₂))) (Finset.mem_univ s)
    linarith [mul_le_mul_of_nonneg_left hle1 (A.init.coe_nonneg s)]
  · by_contra hno; push Not at hno
    have hzero : ∑ s : S, A.init s * ∑ s' : S, A.wordMatrix x s s' * A.finalVec s' = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hi : A.init s = 0
      · simp [hi]
      · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun s' _ ↦ ?_)
        by_cases hw : A.wordMatrix x s s' = 0
        · simp [hw]
        · rw [A.finalVec_apply]; split_ifs with hf
          · exact (hno s' ⟨s, hi, hw⟩ hf).elim
          · simp
    linarith

/-- Powerset deterministic stochastic acceptor `B` over `Finset S` realizing `L_{A, 0}`. -/
noncomputable def StochasticAcceptor.powersetAcceptor : StochasticAcceptor (Finset S) α :=
  StochasticAcceptor.ofDFA A.powersetDFA

/-- The powerset acceptor `A.powersetAcceptor` is deterministic. -/
theorem StochasticAcceptor.powersetAcceptor_isDeterministic :
    A.powersetAcceptor.IsDeterministic :=
  StochasticAcceptor.ofDFA_isDeterministic A.powersetDFA

@[simp]
theorem StochasticAcceptor.powersetAcceptor_acceptedLanguage_zero :
    A.powersetAcceptor.acceptedLanguage 0 = A.acceptedLanguage 0 := by
  ext x; rw [StochasticAcceptor.mem_acceptedLanguage, StochasticAcceptor.powersetAcceptor,
    StochasticAcceptor.ofDFA_acceptProb, ← A.powersetDFA_accepts, DFA.mem_accepts]
  split_ifs with hx
  · exact iff_of_true zero_lt_one hx
  · exact iff_of_false (lt_irrefl 0) hx

/-- For every stochastic acceptor `A`, `L_{A, 0}` is `0`-regular. -/
theorem isLambdaRegular_zero_acceptedLanguage_zero :
    IsLambdaRegular 0 (A.acceptedLanguage 0) := by
  rw [isLambdaRegular_iff]
  exact ⟨le_rfl, zero_le_one, Finset S, inferInstance, A.powersetAcceptor,
    A.powersetAcceptor_isDeterministic, A.powersetAcceptor_acceptedLanguage_zero⟩

/-- Every `0`-stochastic language `L_{A, 0}` is regular. -/
theorem isRegular_acceptedLanguage_zero : (A.acceptedLanguage 0).IsRegular :=
  Language.isRegular_iff.mpr ⟨Finset S, inferInstance, A.powersetDFA, A.powersetDFA_accepts⟩

/-- Every `0`-stochastic language is regular. -/
theorem IsLambdaStochastic.isRegular_zero {α : Type*} {L : Language α}
    (h : IsLambdaStochastic 0 L) : L.IsRegular := by
  obtain ⟨_, _, S, _, A, rfl⟩ := h; exact isRegular_acceptedLanguage_zero A

/-- Worked powerset automaton example for `exampleSA0`: `L_{A, 0} = \{a^k \mid k \ge 1\}`,
start state `{0}`, all four subset transitions on `Finset (Fin 2)`, and exact accepting state set
`\{\{1\}, \{0, 1\}\}`. -/
theorem exampleSA0_powerset :
    exampleSA0.acceptedLanguage 0 = ({ x : List Unit | 1 ≤ x.length } : Language Unit) ∧
    exampleSA0.powersetDFA.start = {0} ∧
    exampleSA0.powersetDFA.step ∅ () = ∅ ∧
    exampleSA0.powersetDFA.step {0} () = {0, 1} ∧
    exampleSA0.powersetDFA.step {1} () = {1} ∧
    exampleSA0.powersetDFA.step {0, 1} () = {0, 1} ∧
    exampleSA0.powersetDFA.accept = {({1} : Finset (Fin 2)), ({0, 1} : Finset (Fin 2))} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exampleSA0_acceptedLanguage (l := 0) (by norm_num) (by norm_num)]
    ext x; simp [Nat.succ_le_iff]
  · ext s; fin_cases s <;> simp [StateDistribution.single_apply]
  · ext s; simp
  · ext s; fin_cases s <;> simp
  · ext s; fin_cases s <;> simp
  · ext s; fin_cases s <;> simp
  · ext R
    simp only [StochasticAcceptor.mem_powersetDFA_accept, exampleSA0_final, beq_iff_eq,
      exists_eq_right, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h1 ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
    by_cases h0 : (0 : Fin 2) ∈ R
    · right; ext s; fin_cases s <;> simp [h0, h1]
    · left; ext s; fin_cases s <;> simp [h0, h1]

/-- Every language accepted by a deterministic acceptor `A` at cut point `\lambda` is equal to
`L_{B, 0}` for a deterministic acceptor `B` whose initial distribution is concentrated on a single
state. -/
theorem exists_singleInit_deterministic_of_isDeterministic
    (hdet : A.IsDeterministic) (lam : ℝ) :
    ∃ (S' : Type) (_ : Fintype S') (B : StochasticAcceptor S' α),
      B.IsDeterministic ∧ (∃ s₀ : S', B.init = StateDistribution.single s₀) ∧
        A.acceptedLanguage lam = B.acceptedLanguage 0 := by
  obtain ⟨σ, hfin, M, hM⟩ := Language.isRegular_iff.{_, 0}.1 (hdet.isRegular lam)
  refine ⟨σ, hfin, StochasticAcceptor.ofDFA M, StochasticAcceptor.ofDFA_isDeterministic M,
    ⟨M.start, rfl⟩, ?_⟩
  rw [← hM, StochasticAcceptor.ofDFA_acceptedLanguage M le_rfl zero_lt_one]

end ZeroStochasticAndDeterministic

end Papers.arxiv_2103_14423
