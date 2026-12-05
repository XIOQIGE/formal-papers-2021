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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Stochastic Automata: Definitions, Word Probabilities, and Transition Matrices

This module formalizes Chapter 2 ("Stochastic Automata") of Cakir, Saleemi, and Zimmermann,
*On the Theory of Stochastic Automata* (`arXiv:2103.14423v1`):

- **Stochastic automata (`StochasticAutomaton`)**: quadruples `(S, α, Ω, p)` with a nonempty finite
  state set `S`, input alphabet `α`, finite output alphabet `Ω`, and normalized nonnegative
  one-step conditional probabilities `p(b, s' ∣ a, s)`.
- **Extended word transition probabilities (`StochasticAutomaton.wordProb`)**: recursive extension
  `\hat{p}(y, s' ∣ x, s)` to input words `x : List α` and output words `y : List Ω`, verification
  that `\hat{p}(·, · ∣ x, s)` is a probability distribution on `List Ω × S` (`hasSum_wordProb`,
  `tsum_wordProb_eq_one`, `sum_wordProb_eq_one`), and the Chapman–Kolmogorov concatenation law
  (`wordProb_append`).
- **Substochastic and stochastic transition matrices**: one-step substochastic matrices
  `stepMatrix` (`P(b ∣ a)`), word transition matrices `wordMatrix` (`P(y ∣ x)`), multiplicative
  concatenation law (`wordMatrix_append`), unique characterization of a stochastic automaton by
  its substochastic matrix family (`equivSubstochasticMatrices`), and row-stochasticity of the
  marginal transition matrix `wordInputMatrix` (`P(x) = ∑ y, P(y ∣ x)`).
- **Worked examples**: the two-state transducer from Chapter 2 with closed-form powers `P(a^k)`
  and the Binary Symmetric Channel (`binarySymmetricChannel`).

## Main declarations

- `StochasticAutomaton`, `StochasticAutomaton.wordProb`, `StochasticAutomaton.hasSum_wordProb`,
  `StochasticAutomaton.sum_wordProb_eq_one`, `StochasticAutomaton.tsum_wordProb_eq_one`,
  `StochasticAutomaton.wordProb_append`.
- `StochasticAutomaton.stepMatrix`, `StochasticAutomaton.wordMatrix`,
  `StochasticAutomaton.wordMatrix_append`, `StochasticAutomaton.inputMatrix`,
  `StochasticAutomaton.wordInputMatrix`, `StochasticAutomaton.wordInputMatrix_mem_rowStochastic`,
  `StochasticAutomaton.equivSubstochasticMatrices`.

## Source correspondence

- `main.tex` (`arXiv:2103.14423v1`, Chapter 2):
  - Definition of stochastic automaton (``): `StochasticAutomaton`.
  - Extended transition probabilities (``–``):
    `StochasticAutomaton.wordProb`.
  - Proposition `` (``):
    `StochasticAutomaton.hasSum_wordProb`, `StochasticAutomaton.sum_wordProb_eq_one`,
    `StochasticAutomaton.tsum_wordProb_eq_one`.
  - Proposition ``: `StochasticAutomaton.wordProb_append`.
  - Proposition `` (``):
    `StochasticAutomaton.wordMatrix_append`, `StochasticAutomaton.wordMatrix_eq_prod_zipWith`.
  - Unlabelled Proposition (line 989): `StochasticAutomaton.equivSubstochasticMatrices`,
    `StochasticAutomaton.wordInputMatrix_mem_rowStochastic`.
  - Examples (lines 1008 and ``): `exampleTwoState`, `binarySymmetricChannel`,
    `arbitrarilyVaryingChannel`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2103_14423

/-- A stochastic automaton (transducer) `A = (S, α, Ω, p)` with a nonempty finite state set `S`,
input alphabet `α`, finite output alphabet `Ω`, and conditional transition probabilities
`p b s' a s = p(b, s' ∣ a, s)`. -/
@[ext]
structure StochasticAutomaton (S α Ω : Type*) [Fintype S] [Fintype Ω] where
  /-- Nonemptiness of the finite state set `S`. -/
  nonempty : Nonempty S
  /-- One-step conditional probability `p(b, s' ∣ a, s)` of emitting `b` and entering `s'` from
  state `s` on input `a`. -/
  p : Ω → S → α → S → ℝ
  /-- All transition probabilities are nonnegative. -/
  nonneg : ∀ b s' a s, 0 ≤ p b s' a s
  /-- For every input symbol `a` and current state `s`, the transition probabilities sum to `1`. -/
  sum_prob : ∀ a s, ∑ b : Ω, ∑ s' : S, p b s' a s = 1

namespace StochasticAutomaton

/-- `Fintype` instance on words of fixed length over a finite alphabet. -/
scoped instance instFintypeLengthSubtype (Ω : Type*) [Fintype Ω] :
    ∀ k : ℕ, Fintype { y : List Ω // y.length = k }
  | 0 =>
    { elems := {⟨[], rfl⟩}
      complete := fun ⟨y, hy⟩ ↦ by cases y with | nil => simp | cons _ _ => simp at hy }
  | k + 1 =>
    let _ := instFintypeLengthSubtype Ω k
    Fintype.ofEquiv (Ω × { y : List Ω // y.length = k })
      { toFun := fun ⟨b, ⟨y', hy'⟩⟩ ↦ ⟨b :: y', by simp [hy']⟩
        invFun := fun ⟨y, hy⟩ ↦ match y, hy with
          | b :: y', hy => (b, ⟨y', by simpa using hy⟩)
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨y, hy⟩ ↦ by cases y with | nil => simp at hy | cons _ _ => rfl }

section WordProb

variable {S α Ω : Type*} [Fintype S] [Fintype Ω] (A : StochasticAutomaton S α Ω)

/-- Extended conditional probability `\hat{p}(y, s' ∣ x, s)` of emitting output word `y` and
reaching state `s'` when starting in state `s` and reading input word `x`. -/
noncomputable def wordProb (A : StochasticAutomaton S α Ω) :
    List Ω → S → List α → S → ℝ
  | [], s', [], s => by classical exact if s = s' then 1 else 0
  | b :: y, s', a :: x, s => ∑ t : S, A.p b t a s * wordProb A y s' x t
  | _, _, _, _ => 0

@[simp]
theorem wordProb_nil_nil [DecidableEq S] (s s' : S) :
    A.wordProb [] s' [] s = if s = s' then 1 else 0 := by
  classical
  simp [wordProb]

@[simp]
theorem wordProb_nil_cons (s' : S) (a : α) (x : List α) (s : S) :
    A.wordProb [] s' (a :: x) s = 0 := rfl

@[simp]
theorem wordProb_cons_nil (b : Ω) (y : List Ω) (s' s : S) :
    A.wordProb (b :: y) s' [] s = 0 := rfl

@[simp]
theorem wordProb_cons_cons (b : Ω) (y : List Ω) (s' : S) (a : α) (x : List α) (s : S) :
    A.wordProb (b :: y) s' (a :: x) s = ∑ t : S, A.p b t a s * A.wordProb y s' x t := rfl

/-- If `x` and `y` have different lengths, then `\hat{p}(y, s' ∣ x, s) = 0`. -/
theorem wordProb_of_length_ne {x : List α} {y : List Ω} (h : x.length ≠ y.length) (s' s : S) :
    A.wordProb y s' x s = 0 := by
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil => exact (h rfl).elim
    | cons a x' => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      simp only [wordProb_cons_cons]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [ih (fun heq ↦ h (by simp [heq])) t, mul_zero]

/-- Right-concatenation recurrence
`\hat{p}(yb, s' ∣ xa, s) = ∑ t, \hat{p}(y, t ∣ x, s) * p(b, s' ∣ a, t)`. -/
theorem wordProb_append_singleton (y : List Ω) (b : Ω) (s' : S) (x : List α) (a : α) (s : S) :
    A.wordProb (y ++ [b]) s' (x ++ [a]) s =
      ∑ t : S, A.wordProb y t x s * A.p b s' a t := by
  classical
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil => simp
    | cons a' x' =>
      simp only [List.nil_append, List.cons_append, wordProb_cons_cons, wordProb_nil_cons,
        zero_mul, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : (x' ++ [a]).length ≠ ([] : List Ω).length := by simp
      rw [A.wordProb_of_length_ne hne, mul_zero]
  | cons b' y' ih =>
    cases x with
    | nil =>
      simp only [List.cons_append, List.nil_append, wordProb_cons_cons, wordProb_cons_nil,
        zero_mul, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : ([] : List α).length ≠ (y' ++ [b]).length := by simp
      rw [A.wordProb_of_length_ne hne, mul_zero]
    | cons a' x' =>
      simp only [List.cons_append, wordProb_cons_cons, ih]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

/-- Every extended transition probability `\hat{p}(y, s' ∣ x, s)` is nonnegative. -/
@[simp]
theorem wordProb_nonneg (y : List Ω) (s' : S) (x : List α) (s : S) :
    0 ≤ A.wordProb y s' x s := by
  classical
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil =>
      rw [wordProb_nil_nil]
      split_ifs <;> norm_num
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      simp only [wordProb_cons_cons]
      exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (A.nonneg b t a s) (ih x' t)

/-- Every extended transition probability `\hat{p}(y, s' ∣ x, s)` is at most `1`. -/
theorem wordProb_le_one (y : List Ω) (s' : S) (x : List α) (s : S) :
    A.wordProb y s' x s ≤ 1 := by
  classical
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil =>
      rw [wordProb_nil_nil]
      split_ifs <;> norm_num
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      simp only [wordProb_cons_cons]
      calc ∑ t : S, A.p b t a s * A.wordProb y' s' x' t
          ≤ ∑ t : S, A.p b t a s * 1 := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (ih x' t) (A.nonneg b t a s)
        _ ≤ ∑ b' : Ω, ∑ t : S, A.p b' t a s := by
            simp only [mul_one]
            exact Finset.single_le_sum
              (fun b' _ ↦ Finset.sum_nonneg fun t _ ↦ A.nonneg b' t a s) (Finset.mem_univ b)
        _ = 1 := A.sum_prob a s

/-- For each `(x, s)`, the extended probabilities `\hat{p}(y, s' ∣ x, s)` sum to `1` over all
output words `y` of length `x.length` and all states `s'`. -/
theorem sum_wordProb_eq_one (x : List α) (s : S) :
    ∑ y : { y : List Ω // y.length = x.length }, ∑ s' : S, A.wordProb y.1 s' x s = 1 := by
  classical
  induction x generalizing s with
  | nil =>
    let _ : Unique { y : List Ω // y.length = ([] : List α).length } :=
      { default := ⟨[], rfl⟩
        uniq := fun ⟨y, hy⟩ ↦ by cases y with | nil => rfl | cons _ _ => simp at hy }
    have hdef : (default : { y : List Ω // y.length = ([] : List α).length }) = ⟨[], rfl⟩ :=
      Subsingleton.elim _ _
    rw [Fintype.sum_unique, hdef]
    simp
  | cons a x' ih =>
    let e : Ω × { y' : List Ω // y'.length = x'.length } ≃
        { y : List Ω // y.length = (a :: x').length } :=
      { toFun := fun ⟨b, ⟨y', hy'⟩⟩ ↦ ⟨b :: y', by simp [hy']⟩
        invFun := fun ⟨y, hy⟩ ↦ match y, hy with
          | b :: y', hy => (b, ⟨y', by simpa using hy⟩)
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨y, hy⟩ ↦ by cases y with | nil => simp at hy | cons _ _ => rfl }
    have hsplit :
        (∑ y : { y : List Ω // y.length = (a :: x').length },
            ∑ s' : S, A.wordProb y.1 s' (a :: x') s) =
          ∑ p : Ω × { y' : List Ω // y'.length = x'.length },
            ∑ s' : S, A.wordProb (p.1 :: p.2.1) s' (a :: x') s :=
      (Fintype.sum_equiv e
        (fun p ↦ ∑ s' : S, A.wordProb (p.1 :: p.2.1) s' (a :: x') s)
        (fun y ↦ ∑ s' : S, A.wordProb y.1 s' (a :: x') s)
        (fun ⟨_, ⟨_, _⟩⟩ ↦ rfl)).symm
    rw [hsplit, Fintype.sum_prod_type]
    simp only [wordProb_cons_cons]
    calc ∑ b : Ω, ∑ y' : { y' : List Ω // y'.length = x'.length },
            ∑ s' : S, ∑ t : S, A.p b t a s * A.wordProb y'.1 s' x' t
        = ∑ b : Ω, ∑ y' : { y' : List Ω // y'.length = x'.length },
            ∑ t : S, ∑ s' : S, A.p b t a s * A.wordProb y'.1 s' x' t := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun y' _ ↦ Finset.sum_comm
      _ = ∑ b : Ω, ∑ t : S, ∑ y' : { y' : List Ω // y'.length = x'.length },
            ∑ s' : S, A.p b t a s * A.wordProb y'.1 s' x' t := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = ∑ b : Ω, ∑ t : S, A.p b t a s *
            ∑ y' : { y' : List Ω // y'.length = x'.length }, ∑ s' : S, A.wordProb y'.1 s' x' t := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ b : Ω, ∑ t : S, A.p b t a s := by
          simp_rw [ih, mul_one]
      _ = 1 := A.sum_prob a s

/-- For each `(x, s)`, `\hat{p}(·, · ∣ x, s)` is a discrete probability distribution on
`List Ω × S` with total sum `1`. -/
theorem hasSum_wordProb (x : List α) (s : S) :
    HasSum (fun q : List Ω × S ↦ A.wordProb q.1 q.2 x s) 1 := by
  classical
  let f : ({ y : List Ω // y.length = x.length } × S) → List Ω × S := fun q ↦ (q.1.1, q.2)
  have hfin : (Finset.univ.image f : Finset (List Ω × S)).sum
      (fun q ↦ A.wordProb q.1 q.2 x s) = 1 := by
    rw [Finset.sum_image]
    · rw [Fintype.sum_prod_type]
      exact A.sum_wordProb_eq_one x s
    · intro q₁ _ q₂ _ hq
      exact Prod.ext
        (Subtype.ext (congrArg (fun p : List Ω × S ↦ p.1) hq))
        (congrArg (fun p : List Ω × S ↦ p.2) hq)
  rw [← hfin]
  refine hasSum_sum_of_ne_finset_zero fun q hq ↦ ?_
  have hlen : x.length ≠ q.1.length := by
    intro heq
    apply hq
    exact Finset.mem_image.mpr ⟨(⟨q.1, heq.symm⟩, q.2), Finset.mem_univ _, rfl⟩
  exact A.wordProb_of_length_ne hlen q.2 s

/-- The `tsum` over all output words `y : List Ω` and states `s' : S` of `\hat{p}(y, s' ∣ x, s)`
equals `1`. -/
theorem tsum_wordProb_eq_one (x : List α) (s : S) :
    ∑' q : List Ω × S, A.wordProb q.1 q.2 x s = 1 :=
  (A.hasSum_wordProb x s).tsum_eq

/-- Chapman–Kolmogorov concatenation identity: for `|x| = |y|`,
`\hat{p}(yy', s' ∣ xx', s) = ∑ t, \hat{p}(y, t ∣ x, s) * \hat{p}(y', s' ∣ x', t)`. -/
theorem wordProb_append {x x' : List α} {y y' : List Ω}
    (hlen : x.length = y.length) (s s' : S) :
    A.wordProb (y ++ y') s' (x ++ x') s =
      ∑ t : S, A.wordProb y t x s * A.wordProb y' s' x' t := by
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil =>
      classical
      simp
    | cons _ _ => simp at hlen
  | cons b y₀ ih =>
    cases x with
    | nil => simp at hlen
    | cons a x₀ =>
      have hlen₀ : x₀.length = y₀.length := by simpa using hlen
      simp only [List.cons_append, wordProb_cons_cons, ih hlen₀]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

end WordProb

section Matrices

variable {S α Ω : Type*} [Fintype S] [Fintype Ω] (A : StochasticAutomaton S α Ω)

/-- One-step substochastic transition matrix `P(b ∣ a)` indexed by `S × S`. -/
def stepMatrix (b : Ω) (a : α) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ A.p b s' a s

@[simp]
theorem stepMatrix_apply (b : Ω) (a : α) (s s' : S) :
    A.stepMatrix b a s s' = A.p b s' a s := rfl

/-- Extended word transition matrix `P(y ∣ x)` indexed by `S × S`. -/
noncomputable def wordMatrix (y : List Ω) (x : List α) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ A.wordProb y s' x s

@[simp]
theorem wordMatrix_apply (y : List Ω) (x : List α) (s s' : S) :
    A.wordMatrix y x s s' = A.wordProb y s' x s := rfl

@[simp]
theorem wordMatrix_nil_nil [DecidableEq S] : A.wordMatrix [] [] = 1 := by
  ext s s'
  simp [Matrix.one_apply]

/-- If `|x| ≠ |y|`, then `P(y ∣ x) = 0`. -/
theorem wordMatrix_of_length_ne {x : List α} {y : List Ω} (h : x.length ≠ y.length) :
    A.wordMatrix y x = 0 := by
  ext s s'
  simp [A.wordProb_of_length_ne h]

/-- Multiplicative concatenation law `P(yy' ∣ xx') = P(y ∣ x) * P(y' ∣ x')` when `|x| = |y|`. -/
theorem wordMatrix_append {x x' : List α} {y y' : List Ω} (hlen : x.length = y.length) :
    A.wordMatrix (y ++ y') (x ++ x') = A.wordMatrix y x * A.wordMatrix y' x' := by
  ext s s'
  simp [Matrix.mul_apply, A.wordProb_append hlen]

/-- Right-extension formula `P(yb ∣ xa) = P(y ∣ x) * P(b ∣ a)`. -/
theorem wordMatrix_append_singleton (x : List α) (y : List Ω) (b : Ω) (a : α) :
    A.wordMatrix (y ++ [b]) (x ++ [a]) = A.wordMatrix y x * A.stepMatrix b a := by
  ext s s'
  simp [Matrix.mul_apply, A.wordProb_append_singleton]

/-- Left-extension formula `P(by ∣ ax) = P(b ∣ a) * P(y ∣ x)`. -/
theorem wordMatrix_cons_cons (b : Ω) (y : List Ω) (a : α) (x : List α) :
    A.wordMatrix (b :: y) (a :: x) = A.stepMatrix b a * A.wordMatrix y x := by
  ext s s'
  simp [Matrix.mul_apply]

/-- Product representation `P(y₁...yₖ ∣ x₁...xₖ) = P(y₁ ∣ x₁) * ... * P(yₖ ∣ xₖ)`. -/
theorem wordMatrix_eq_prod_zipWith [DecidableEq S] {y : List Ω} {x : List α}
    (hlen : y.length = x.length) :
    A.wordMatrix y x = (List.zipWith (fun b a ↦ A.stepMatrix b a) y x).prod := by
  classical
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons b y' ih =>
    cases x with
    | nil => simp at hlen
    | cons a x' =>
      have hlen' : y'.length = x'.length := by simpa using hlen
      rw [List.zipWith_cons_cons, List.prod_cons, wordMatrix_cons_cons, ih hlen']

/-- Single-input stochastic transition matrix `P(a) = ∑ b, P(b ∣ a)`. -/
def inputMatrix (a : α) : Matrix S S ℝ :=
  ∑ b : Ω, A.stepMatrix b a

@[simp]
theorem inputMatrix_apply (a : α) (s s' : S) :
    A.inputMatrix a s s' = ∑ b : Ω, A.p b s' a s := by
  simp only [inputMatrix, Matrix.sum_apply, stepMatrix_apply]

/-- For each input symbol `a`, `P(a)` is row-stochastic. -/
theorem inputMatrix_mem_rowStochastic [DecidableEq S] (a : α) :
    A.inputMatrix a ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [inputMatrix_apply]
    exact Finset.sum_nonneg fun b _ ↦ A.nonneg b s' a s
  · simp_rw [inputMatrix_apply]
    rw [Finset.sum_comm]
    exact A.sum_prob a s

/-- Word-input transition matrix `P(x) = ∑_{|y| = |x|} P(y ∣ x)`. -/
noncomputable def wordInputMatrix (x : List α) : Matrix S S ℝ :=
  ∑ y : { y : List Ω // y.length = x.length }, A.wordMatrix y.1 x

@[simp]
theorem wordInputMatrix_apply (x : List α) (s s' : S) :
    A.wordInputMatrix x s s' =
      ∑ y : { y : List Ω // y.length = x.length }, A.wordProb y.1 s' x s := by
  simp only [wordInputMatrix, Matrix.sum_apply, wordMatrix_apply]

@[simp]
theorem wordInputMatrix_nil [DecidableEq S] : A.wordInputMatrix [] = 1 := by
  let _ : Unique { y : List Ω // y.length = ([] : List α).length } :=
    { default := ⟨[], rfl⟩
      uniq := fun ⟨y, hy⟩ ↦ by cases y with | nil => rfl | cons _ _ => simp at hy }
  have hdef : (default : { y : List Ω // y.length = ([] : List α).length }) = ⟨[], rfl⟩ :=
    Subsingleton.elim _ _
  simp [wordInputMatrix, hdef]

theorem wordInputMatrix_cons (a : α) (x : List α) :
    A.wordInputMatrix (a :: x) = A.inputMatrix a * A.wordInputMatrix x := by
  let e : Ω × { y' : List Ω // y'.length = x.length } ≃
      { y : List Ω // y.length = (a :: x).length } :=
    { toFun := fun ⟨b, ⟨y', hy'⟩⟩ ↦ ⟨b :: y', by simp [hy']⟩
      invFun := fun ⟨y, hy⟩ ↦ match y, hy with
        | b :: y', hy => (b, ⟨y', by simpa using hy⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨y, hy⟩ ↦ by cases y with | nil => simp at hy | cons _ _ => rfl }
  have hsplit :
      (∑ y : { y : List Ω // y.length = (a :: x).length }, A.wordMatrix y.1 (a :: x)) =
        ∑ p : Ω × { y' : List Ω // y'.length = x.length },
          A.wordMatrix (p.1 :: p.2.1) (a :: x) :=
    (Fintype.sum_equiv e
      (fun p ↦ A.wordMatrix (p.1 :: p.2.1) (a :: x))
      (fun y ↦ A.wordMatrix y.1 (a :: x))
      (fun ⟨_, ⟨_, _⟩⟩ ↦ rfl)).symm
  unfold wordInputMatrix
  rw [hsplit, Fintype.sum_prod_type]
  simp_rw [wordMatrix_cons_cons, ← Finset.mul_sum, ← Finset.sum_mul, inputMatrix]

/-- For every input word `x : List α`, the matrix `P(x) = ∑_{y ∈ Ω^*} P(y ∣ x)` is
row-stochastic. -/
theorem wordInputMatrix_mem_rowStochastic [DecidableEq S] (x : List α) :
    A.wordInputMatrix x ∈ Matrix.rowStochastic ℝ S := by
  induction x with
  | nil =>
    rw [wordInputMatrix_nil]
    exact (Matrix.rowStochastic ℝ S).one_mem
  | cons a x' ih =>
    rw [wordInputMatrix_cons]
    exact (Matrix.rowStochastic ℝ S).mul_mem (A.inputMatrix_mem_rowStochastic a) ih

/-- Infinite-sum form `∑' y : List Ω, P(y ∣ x) = P(x)`. -/
theorem tsum_wordMatrix_eq_wordInputMatrix (x : List α) :
    ∑' y : List Ω, A.wordMatrix y x = A.wordInputMatrix x := by
  classical
  let f : { y : List Ω // y.length = x.length } → List Ω := Subtype.val
  have hsum : (Finset.univ.image f : Finset (List Ω)).sum (fun y ↦ A.wordMatrix y x) =
      A.wordInputMatrix x := by
    rw [Finset.sum_image]
    · simp [wordInputMatrix, f]
    · intro y₁ _ y₂ _ hy
      exact Subtype.ext hy
  rw [← hsum]
  refine tsum_eq_sum fun y hy ↦ ?_
  have hlen : x.length ≠ y.length := by
    intro heq
    apply hy
    exact Finset.mem_image.mpr ⟨⟨y, heq.symm⟩, Finset.mem_univ _, rfl⟩
  exact A.wordMatrix_of_length_ne hlen

end Matrices

/-- Each stochastic automaton is uniquely characterized by its family of substochastic matrices
`{ P(b ∣ a) ∣ a ∈ α, b ∈ Ω }` whose `Ω`-sums are row-stochastic. -/
def equivSubstochasticMatrices (S α Ω : Type*) [Fintype S] [Fintype Ω] [DecidableEq S]
    [Nonempty S] :
    StochasticAutomaton S α Ω ≃
      { M : Ω → α → Matrix S S ℝ //
        (∀ b a s s', 0 ≤ M b a s s') ∧ ∀ a, ∑ b : Ω, M b a ∈ Matrix.rowStochastic ℝ S } where
  toFun A :=
    ⟨A.stepMatrix,
      fun b a s s' ↦ A.nonneg b s' a s,
      fun a ↦ A.inputMatrix_mem_rowStochastic a⟩
  invFun M :=
    { nonempty := ‹Nonempty S›
      p := fun b s' a s ↦ M.1 b a s s'
      nonneg := fun b s' a s ↦ M.2.1 b a s s'
      sum_prob := fun a s ↦ by
        have h := (Matrix.mem_rowStochastic_iff_sum.1 (M.2.2 a)).2 s
        simp only [Matrix.sum_apply] at h
        rw [Finset.sum_comm]
        exact h }
  left_inv A := by ext; rfl
  right_inv M := by
    ext b a s s'
    rfl

@[simp]
theorem equivSubstochasticMatrices_apply {S α Ω : Type*} [Fintype S] [Fintype Ω] [DecidableEq S]
    [Nonempty S] (A : StochasticAutomaton S α Ω) :
    (equivSubstochasticMatrices S α Ω A).1 = A.stepMatrix := rfl

@[simp]
theorem equivSubstochasticMatrices_symm_apply {S α Ω : Type*} [Fintype S] [Fintype Ω]
    [DecidableEq S] [Nonempty S]
    (M : { M : Ω → α → Matrix S S ℝ //
      (∀ b a s s', 0 ≤ M b a s s') ∧ ∀ a, ∑ b : Ω, M b a ∈ Matrix.rowStochastic ℝ S })
    (b : Ω) (s' : S) (a : α) (s : S) :
    ((equivSubstochasticMatrices S α Ω).symm M).p b s' a s = M.1 b a s s' := rfl

section Examples

/-- Two-state stochastic transducer over `α = Unit` (`{a}`) and `Ω = Unit` (`{b}`) with
transition matrix `[[2/3, 1/3], [0, 1]]` from Chapter 2. -/
noncomputable def exampleTwoState : StochasticAutomaton (Fin 2) Unit Unit where
  nonempty := ⟨0⟩
  p _ s' _ s :=
    if s = 0 then (if s' = 0 then (2 : ℝ) / 3 else 1 / 3)
    else (if s' = 0 then 0 else 1)
  nonneg _ s' _ s := by
    fin_cases s <;> fin_cases s' <;> norm_num
  sum_prob _ s := by
    fin_cases s <;> norm_num

@[simp]
theorem exampleTwoState_p (b : Unit) (s' : Fin 2) (a : Unit) (s : Fin 2) :
    exampleTwoState.p b s' a s =
      if s = 0 then (if s' = 0 then (2 : ℝ) / 3 else 1 / 3)
      else (if s' = 0 then 0 else 1) := rfl

/-- Closed-form transition matrix `P(a^k)` for `exampleTwoState`. -/
theorem exampleTwoState_wordMatrix (k : ℕ) :
    exampleTwoState.wordMatrix (List.replicate k ()) (List.replicate k ()) =
      Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (2 / 3 : ℝ) ^ k else 1 - (2 / 3 : ℝ) ^ k)
        else (if j = 0 then 0 else 1) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [List.replicate_succ, StochasticAutomaton.wordMatrix_cons_cons, ih]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring

/-- Binary Symmetric Channel (BSC) with crossover probability `p ∈ [0, 1]`, modeled as a
one-state stochastic automaton over binary alphabets `Bool`. -/
def binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    StochasticAutomaton Unit Bool Bool where
  nonempty := ⟨()⟩
  p b _ a _ := if a = b then 1 - p else p
  nonneg b _ a _ := by
    split_ifs
    · linarith
    · exact hp0
  sum_prob a _ := by
    cases a <;> simp

@[simp]
theorem binarySymmetricChannel_p (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Bool) (s' : Unit) (a : Bool) (s : Unit) :
    (binarySymmetricChannel p hp0 hp1).p b s' a s = if a = b then 1 - p else p := rfl

/-- Arbitrarily Varying Channel (AVC) with channel emission probabilities `p'(b ∣ a, s)` and
state transition probabilities `p''(s' ∣ s)`. -/
def arbitrarilyVaryingChannel {S α Ω : Type*} [Fintype S] [Fintype Ω] [Nonempty S]
    (pEmit : Ω → α → S → ℝ) (hEmitNonneg : ∀ b a s, 0 ≤ pEmit b a s)
    (hEmitSum : ∀ a s, ∑ b : Ω, pEmit b a s = 1)
    (pState : S → S → ℝ) (hStateNonneg : ∀ s' s, 0 ≤ pState s' s)
    (hStateSum : ∀ s, ∑ s' : S, pState s' s = 1) :
    StochasticAutomaton S α Ω where
  nonempty := ‹Nonempty S›
  p b s' a s := pEmit b a s * pState s' s
  nonneg b s' a s := mul_nonneg (hEmitNonneg b a s) (hStateNonneg s' s)
  sum_prob a s := by
    simp_rw [← Finset.mul_sum, hStateSum s, mul_one, hEmitSum a s]

@[simp]
theorem arbitrarilyVaryingChannel_p {S α Ω : Type*} [Fintype S] [Fintype Ω] [Nonempty S]
    (pEmit : Ω → α → S → ℝ) (hEmitNonneg : ∀ b a s, 0 ≤ pEmit b a s)
    (hEmitSum : ∀ a s, ∑ b : Ω, pEmit b a s = 1)
    (pState : S → S → ℝ) (hStateNonneg : ∀ s' s, 0 ≤ pState s' s)
    (hStateSum : ∀ s, ∑ s' : S, pState s' s = 1) (b : Ω) (s' : S) (a : α) (s : S) :
    (arbitrarilyVaryingChannel pEmit hEmitNonneg hEmitSum
      pState hStateNonneg hStateSum).p b s' a s = pEmit b a s * pState s' s := rfl

end Examples

end StochasticAutomaton

end Papers.arxiv_2103_14423
