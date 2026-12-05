module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Kumar Patel, Prashant Tiwari,
   "Diophantine Equation with Balancing-like Sequences Associated to the Pillai-Tijdeman-type
   Problem", arXiv:2105.15127, https://arxiv.org/abs/2105.15127. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.BalancingSequence.Basic
public import PaperLib.NumberTheory.Diophantine.BalancingSequence.Binet

/-!
# Definitions and Solution Classification for `arXiv:2105.15127`

This module defines the Diophantine equations, coefficient height, net-coefficient reduction,
sporadic index bounds, and parametric solution families studied by Patel and Tiwari
(`arXiv:2105.15127`), together with Section 1 recalls and real-logarithm conversion lemmas
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_15127.lemma_1_1_gcd`: recall of Lemma 1.1,
  $\gcd(x_m(A), x_n(A)) = x_{\gcd(m, n)}(A)$ for $A \ge 2$.
* `Papers.arxiv_2105_15127.eq1_lower_bound`,
  `Papers.arxiv_2105_15127.eq1_upper_bound_repaired`: recalls of the lower bound
  $\gamma(A)^{n-2} \le x_n(A)$ and repaired upper bound $x_n(A) < \gamma(A)^n$ for
  Equation `\label{eq1}`.
* `Papers.arxiv_2105_15127.coeffBound`: maximum absolute value
  $X = \max(|C_1|, |C_2|, |C_3|, |C_4|, |C_5|, |C_6|)$ of six integer coefficients.
* `Papers.arxiv_2105_15127.netCoeff`: net integer coefficient at index $n$ after combining
  the six terms of Equation `\label{eq2}`.
* `Papers.arxiv_2105_15127.IsPaperSolution`: predicate expressing the six-term balancing-like
  Diophantine equation $C_1 x_{n_1} + C_2 x_{n_2} + C_3 x_{n_3} = C_4 x_{n_4} + C_5 x_{n_5} +
  C_6 x_{n_6}$ with $n_1 > n_2 > n_3 \ge 0$, $n_4 > n_5 > n_6 \ge 0$, and
  $C_1 x_{n_1} \ne C_4 x_{n_4}$.
* `Papers.arxiv_2105_15127.isPaperSolution_nondegenerate_witness`: explicit intended-domain
  witness inhabiting `IsPaperSolution` with $A \ge 3$ and $C_1 C_2 C_3 C_4 \ne 0$.
* `Papers.arxiv_2105_15127.IsSortedSixTermEq`: predicate expressing the normalized homogeneous
  equation $\sum_{r=1}^6 A_r x_{m_r} = 0$ with $m_1 > m_2 \ge m_3 \ge m_4 \ge m_5 \ge m_6 \ge 0$
  and $A_1 \ne 0$.
* `Papers.arxiv_2105_15127.IsReducedSixTermEq`: faithful reduction predicate linking a sorted
  six-term homogeneous equation $(A_1, \dots, A_6; m_1, \dots, m_6)$ back to
  $(C_1, \dots, C_6; n_1, \dots, n_6)$ via `netCoeff`, $m_1 = \max(n_1, n_4)$, $|A_r| \le 2 X$,
  zero-padding equivalences, and index support inclusion.
* `Papers.arxiv_2105_15127.IsSporadicSolution`: explicit sporadic logarithmic upper bounds on
  $(m_1, \dots, m_6)$ from Theorem 1.2(i), with $1 \le X$ and
  $m_6 \le \log(12 X) / \log \psi$.
* `Papers.arxiv_2105_15127.IsParametricThreeTerm`,
  `Papers.arxiv_2105_15127.IsParametricFourTerm`,
  `Papers.arxiv_2105_15127.IsParametricFiveTerm`,
  `Papers.arxiv_2105_15127.IsParametricSixTerm`: parametric solution families arising from
  vanishing partial sums of powers of $\gamma(A)$, guarded by $1 \le X$ (with $m_6 = 0$ directly
  in `IsParametricFiveTerm`).
* `Papers.arxiv_2105_15127.natCast_le_log_div_log_minBalancingRoot_of_pow_le`: conversion from
  power inequalities $\gamma(A)^d \le B$ ($A \ge 3$) to $d \le \log B / \log \psi$.

## Source correspondence

* `main.tex` (`arXiv:2105.15127`):
  Section 1 Lemma 1.1 (`\label{lm}`, `lemma_1_1_gcd`), Equation `\label{eq1}` (`eq1_lower_bound`,
  `eq1_upper_bound_repaired`), Equation `\label{eq2}` (`IsPaperSolution`), Theorem 1.2
  (`\label{th:1}`; `coeffBound`, Equation `\label{e1}` / `\label{eqn8}` via `IsSortedSixTermEq`
  and `IsReducedSixTermEq`, `IsSporadicSolution`, `IsParametricFiveTerm`, `IsParametricSixTerm`),
  and intermediate parametric families in the proof of Theorem 1.2 (`\label{th:1}`;
  `IsParametricThreeTerm`, `IsParametricFourTerm`).

## Formalization Notes

* In Section 1, Equation `\label{eq1}` (`main.tex:56-58`), the upper bound $x_n \le \gamma^{n-1}$
  fails for all $A \ge 3$ and $n \ge 2$; `eq1_upper_bound_repaired` recalls the sharp bound
  $x_n(A) < \gamma(A)^n$.
* In Theorem 1.2 (`\label{th:1}`, `arXiv:2105.15127`), item~(ii) lists only the 5-term
  (`IsParametricFiveTerm`) and 6-term (`IsParametricSixTerm`) parametric families, omitting the
  3-term (`IsParametricThreeTerm`) and 4-term (`IsParametricFourTerm`) parametric families
  derived in the proof of Theorem 1.2 (`main.tex:267,272,310,317`). Moreover, at
  `main.tex:267,272` and `main.tex:310,317`, vanishing of the 3-term or 4-term leading sum only
  forces the remaining tail $A_4 x_{m_4} + A_5 x_{m_5} + A_6 x_{m_6} = 0$ or
  $A_5 x_{m_5} + A_6 x_{m_6} = 0$ to vanish, rather than forcing $m_4 = m_5 = m_6 = 0$ or
  $m_5 = m_6 = 0$ whenever the tail terms cancel nontrivially. `IsParametricThreeTerm` and
  `IsParametricFourTerm` therefore record the exact vanishing-tail equation, whereas in
  `IsParametricFiveTerm` the single-term tail $A_6 x_{m_6} = 0$ (together with canonical
  zero-padding $A_6 = 0 \to m_6 = 0$) genuinely forces $m_6 = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2105_15127

open Int Real PaperLib.Int PaperLib.Real

/-! ### Section 1 recalls: strong divisibility and Binet growth bounds -/

/-- Recall of Lemma 1.1: the balancing-like sequence $\{x_n(A)\}$ satisfies
$\gcd(x_m(A), x_n(A)) = x_{\gcd(m, n)}(A)$ for every $A \ge 2$ and $m, n \in \mathbb{N}$. -/
theorem lemma_1_1_gcd {A : ℤ} (hA : 2 ≤ A) (m n : ℕ) :
    (Int.gcd (balancingLikeSeq A m) (balancingLikeSeq A n) : ℤ) =
      balancingLikeSeq A (Nat.gcd m n) :=
  natCast_gcd_balancingLikeSeq hA m n

/-- Recall of the lower bound in Equation `\label{eq1}`: $\gamma(A)^{n - 2} \le x_n(A)$ for
every $A \ge 3$ and $n \ge 1$. -/
theorem eq1_lower_bound {A : ℤ} (hA : 3 ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    balancingRoot A ^ ((n : ℤ) - 2) ≤ (balancingLikeSeq A n : ℝ) :=
  balancingRoot_zpow_sub_two_le_balancingLikeSeq hA hn

/-- Recall of the repaired upper bound for Equation `\label{eq1}`: $x_n(A) < \gamma(A)^n$ for
every $A \ge 3$ and $n \ge 1$. -/
theorem eq1_upper_bound_repaired {A : ℤ} (hA : 3 ≤ A) {n : ℕ} (hn : 1 ≤ n) :
    (balancingLikeSeq A n : ℝ) < balancingRoot A ^ n :=
  balancingLikeSeq_lt_balancingRoot_pow hA hn

/-! ### Coefficient height and Diophantine equations -/

/-- Maximum absolute value $X = \max(|C_1|, |C_2|, |C_3|, |C_4|, |C_5|, |C_6|)$ of six integer
coefficients. -/
def coeffBound (C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) : ℤ :=
  max (max (max |C₁| |C₂|) (max |C₃| |C₄|)) (max |C₅| |C₆|)

/-- Definitional formula for `coeffBound`. -/
theorem coeffBound_def (C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) :
    coeffBound C₁ C₂ C₃ C₄ C₅ C₆ =
      max (max (max |C₁| |C₂|) (max |C₃| |C₄|)) (max |C₅| |C₆|) := rfl

/-- `coeffBound` is always nonnegative. -/
theorem coeffBound_nonneg (C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) :
    0 ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ := by
  unfold coeffBound
  exact le_trans (abs_nonneg C₁)
    (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))

/-- Individual absolute-value bounds $|C_i| \le \mathrm{coeffBound}(C_1, \dots, C_6)$. -/
theorem abs_le_coeffBound (C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) :
    |C₁| ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ ∧
      |C₂| ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ ∧
      |C₃| ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ ∧
      |C₄| ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ ∧
      |C₅| ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ ∧
      |C₆| ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ := by
  unfold coeffBound
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- If $C_1 \ne 0$, then $1 \le \mathrm{coeffBound}(C_1, \dots, C_6)$. -/
theorem one_le_coeffBound_of_ne_zero {C₁ : ℤ} (hC₁ : C₁ ≠ 0) (C₂ C₃ C₄ C₅ C₆ : ℤ) :
    1 ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ := by
  have h1 : 1 ≤ |C₁| := Int.one_le_abs hC₁
  have h2 := (abs_le_coeffBound C₁ C₂ C₃ C₄ C₅ C₆).1
  omega

/-- Net integer coefficient at index $n$ obtained by moving all six terms of Equation `\label{eq2}`
to one side and combining equal indices. -/
def netCoeff (C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) (n₁ n₂ n₃ n₄ n₅ n₆ n : ℕ) : ℤ :=
  (if n₁ = n then C₁ else 0) + (if n₂ = n then C₂ else 0) + (if n₃ = n then C₃ else 0) -
    (if n₄ = n then C₄ else 0) - (if n₅ = n then C₅ else 0) - (if n₆ = n then C₆ else 0)

/-- Definitional formula for `netCoeff`. -/
theorem netCoeff_def (C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) (n₁ n₂ n₃ n₄ n₅ n₆ n : ℕ) :
    netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n =
      (if n₁ = n then C₁ else 0) + (if n₂ = n then C₂ else 0) + (if n₃ = n then C₃ else 0) -
        (if n₄ = n then C₄ else 0) - (if n₅ = n then C₅ else 0) - (if n₆ = n then C₆ else 0) :=
  rfl

/-- Predicate expressing that $(n_1, n_2, n_3, n_4, n_5, n_6)$ solves the six-term balancing-like
Diophantine equation $C_1 x_{n_1}(A) + C_2 x_{n_2}(A) + C_3 x_{n_3}(A) =
C_4 x_{n_4}(A) + C_5 x_{n_5}(A) + C_6 x_{n_6}(A)$ with $n_1 > n_2 > n_3 \ge 0$,
$n_4 > n_5 > n_6 \ge 0$, and $C_1 x_{n_1}(A) \ne C_4 x_{n_4}(A)$. -/
def IsPaperSolution (A : ℤ) (C₁ C₂ C₃ C₄ C₅ C₆ : ℤ)
    (n₁ n₂ n₃ n₄ n₅ n₆ : ℕ) : Prop :=
  n₃ < n₂ ∧ n₂ < n₁ ∧ n₆ < n₅ ∧ n₅ < n₄ ∧
    C₁ * balancingLikeSeq A n₁ ≠ C₄ * balancingLikeSeq A n₄ ∧
    C₁ * balancingLikeSeq A n₁ + C₂ * balancingLikeSeq A n₂ + C₃ * balancingLikeSeq A n₃ =
      C₄ * balancingLikeSeq A n₄ + C₅ * balancingLikeSeq A n₅ + C₆ * balancingLikeSeq A n₆

/-- Unfolding characterization of `IsPaperSolution`. -/
@[simp, grind =]
theorem isPaperSolution_iff (A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) (n₁ n₂ n₃ n₄ n₅ n₆ : ℕ) :
    IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ ↔
      n₃ < n₂ ∧ n₂ < n₁ ∧ n₆ < n₅ ∧ n₅ < n₄ ∧
        C₁ * balancingLikeSeq A n₁ ≠ C₄ * balancingLikeSeq A n₄ ∧
        C₁ * balancingLikeSeq A n₁ + C₂ * balancingLikeSeq A n₂ + C₃ * balancingLikeSeq A n₃ =
          C₄ * balancingLikeSeq A n₄ + C₅ * balancingLikeSeq A n₅ + C₆ * balancingLikeSeq A n₆ :=
  Iff.rfl

/-- Intended-domain non-vacuity witness inhabiting `IsPaperSolution` with $A = 3 \ge 3$ and
$C_1 C_2 C_3 C_4 \ne 0$: $2 x_3(3) - x_2(3) - x_1(3) = x_3(3) + x_2(3) + x_1(3)$. -/
theorem isPaperSolution_nondegenerate_witness :
    3 ≤ (3 : ℤ) ∧ (2 : ℤ) * (-1) * (-1) * 1 ≠ 0 ∧
      IsPaperSolution 3 2 (-1) (-1) 1 1 1 3 2 1 3 2 1 := by
  refine ⟨by omega, by omega, ?_⟩
  simp [IsPaperSolution, balancingLikeSeq_one]

/-- Normalized homogeneous six-term equation
$A_1 x_{m_1}(A) + A_2 x_{m_2}(A) + A_3 x_{m_3}(A) + A_4 x_{m_4}(A) + A_5 x_{m_5}(A) +
A_6 x_{m_6}(A) = 0$ with $m_1 > m_2 \ge m_3 \ge m_4 \ge m_5 \ge m_6 \ge 0$ and $A_1 \ne 0$. -/
def IsSortedSixTermEq (A : ℤ) (A₁ A₂ A₃ A₄ A₅ A₆ : ℤ)
    (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) : Prop :=
  m₆ ≤ m₅ ∧ m₅ ≤ m₄ ∧ m₄ ≤ m₃ ∧ m₃ ≤ m₂ ∧ m₂ < m₁ ∧ A₁ ≠ 0 ∧
    A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ + A₃ * balancingLikeSeq A m₃ +
      A₄ * balancingLikeSeq A m₄ + A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0

/-- Unfolding characterization of `IsSortedSixTermEq`. -/
@[simp, grind =]
theorem isSortedSixTermEq_iff (A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) :
    IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆ ↔
      m₆ ≤ m₅ ∧ m₅ ≤ m₄ ∧ m₄ ≤ m₃ ∧ m₃ ≤ m₂ ∧ m₂ < m₁ ∧ A₁ ≠ 0 ∧
        A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ + A₃ * balancingLikeSeq A m₃ +
          A₄ * balancingLikeSeq A m₄ + A₅ * balancingLikeSeq A m₅ +
          A₆ * balancingLikeSeq A m₆ = 0 :=
  Iff.rfl

/-- Faithful reduction predicate linking a sorted homogeneous six-term equation
`(A₁, ..., A₆; m₁, ..., m₆)` back to the original Equation `\label{eq2}` data
`(C₁, ..., C₆; n₁, ..., n₆)`: it records `IsSortedSixTermEq`, $m_1 = \max(n_1, n_4)$,
$|A_r| \le 2 X$, zero-padding equivalences $m_r = 0 \leftrightarrow A_r = 0$ for $r \ge 2$,
support inclusion in $\{0, n_1, \dots, n_6\}$, and exact agreement with `netCoeff` at every
positive index $n \ge 1$. -/
def IsReducedSixTermEq (A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) (n₁ n₂ n₃ n₄ n₅ n₆ : ℕ)
    (A₁ A₂ A₃ A₄ A₅ A₆ : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) : Prop :=
  IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆ ∧
    m₁ = max n₁ n₄ ∧
    let X := coeffBound C₁ C₂ C₃ C₄ C₅ C₆
    |A₁| ≤ 2 * X ∧ |A₂| ≤ 2 * X ∧ |A₃| ≤ 2 * X ∧
      |A₄| ≤ 2 * X ∧ |A₅| ≤ 2 * X ∧ |A₆| ≤ 2 * X ∧
      (m₂ = 0 ↔ A₂ = 0) ∧ (m₃ = 0 ↔ A₃ = 0) ∧ (m₄ = 0 ↔ A₄ = 0) ∧
      (m₅ = 0 ↔ A₅ = 0) ∧ (m₆ = 0 ↔ A₆ = 0) ∧
      m₂ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
      m₃ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
      m₄ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
      m₅ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
      m₆ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
      ∀ n : ℕ, 1 ≤ n →
        (if m₁ = n then A₁ else 0) + (if m₂ = n then A₂ else 0) +
          (if m₃ = n then A₃ else 0) + (if m₄ = n then A₄ else 0) +
          (if m₅ = n then A₅ else 0) + (if m₆ = n then A₆ else 0) =
          netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n

/-- Unfolding characterization of `IsReducedSixTermEq`. -/
@[simp, grind =]
theorem isReducedSixTermEq_iff (A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ) (n₁ n₂ n₃ n₄ n₅ n₆ : ℕ)
    (A₁ A₂ A₃ A₄ A₅ A₆ : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) :
    IsReducedSixTermEq A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆ ↔
      IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆ ∧
        m₁ = max n₁ n₄ ∧
        let X := coeffBound C₁ C₂ C₃ C₄ C₅ C₆
        |A₁| ≤ 2 * X ∧ |A₂| ≤ 2 * X ∧ |A₃| ≤ 2 * X ∧
          |A₄| ≤ 2 * X ∧ |A₅| ≤ 2 * X ∧ |A₆| ≤ 2 * X ∧
          (m₂ = 0 ↔ A₂ = 0) ∧ (m₃ = 0 ↔ A₃ = 0) ∧ (m₄ = 0 ↔ A₄ = 0) ∧
          (m₅ = 0 ↔ A₅ = 0) ∧ (m₆ = 0 ↔ A₆ = 0) ∧
          m₂ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
          m₃ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
          m₄ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
          m₅ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
          m₆ ∈ ({0, n₁, n₂, n₃, n₄, n₅, n₆} : Finset ℕ) ∧
          ∀ n : ℕ, 1 ≤ n →
            (if m₁ = n then A₁ else 0) + (if m₂ = n then A₂ else 0) +
              (if m₃ = n then A₃ else 0) + (if m₄ = n then A₄ else 0) +
              (if m₅ = n then A₅ else 0) + (if m₆ = n then A₆ else 0) =
              netCoeff C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ n :=
  Iff.rfl

/-! ### Sporadic and parametric solution families -/

/-- Sporadic index bounds from Theorem 1.2(i): $1 \le X$ and
$m_1 \ge m_2 \ge m_3 \ge m_4 \ge m_5 \ge m_6$ bounded explicitly by
$\log(12 X) / \log \psi$, $\log(1000 X^3) / \log \psi$, $\log(123000 X^5) / \log \psi$,
$\log(17700000 X^7) / \log \psi$, $\log(4530000000 X^9) / \log \psi$, and
$\log(99660000000 X^{10}) / \log \psi$. -/
def IsSporadicSolution (X : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) : Prop :=
  1 ≤ X ∧
    m₆ ≤ m₅ ∧ m₅ ≤ m₄ ∧ m₄ ≤ m₃ ∧ m₃ ≤ m₂ ∧ m₂ ≤ m₁ ∧
    (m₆ : ℝ) ≤ Real.log (12 * (X : ℝ)) / Real.log minBalancingRoot ∧
    (m₅ : ℝ) ≤ Real.log (1000 * (X : ℝ) ^ 3) / Real.log minBalancingRoot ∧
    (m₄ : ℝ) ≤ Real.log (123000 * (X : ℝ) ^ 5) / Real.log minBalancingRoot ∧
    (m₃ : ℝ) ≤ Real.log (17700000 * (X : ℝ) ^ 7) / Real.log minBalancingRoot ∧
    (m₂ : ℝ) ≤ Real.log (4530000000 * (X : ℝ) ^ 9) / Real.log minBalancingRoot ∧
    (m₁ : ℝ) ≤ Real.log (99660000000 * (X : ℝ) ^ 10) / Real.log minBalancingRoot

/-- Unfolding characterization of `IsSporadicSolution`. -/
@[simp, grind =]
theorem isSporadicSolution_iff (X : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) :
    IsSporadicSolution X m₁ m₂ m₃ m₄ m₅ m₆ ↔
      1 ≤ X ∧
        m₆ ≤ m₅ ∧ m₅ ≤ m₄ ∧ m₄ ≤ m₃ ∧ m₃ ≤ m₂ ∧ m₂ ≤ m₁ ∧
        (m₆ : ℝ) ≤ Real.log (12 * (X : ℝ)) / Real.log minBalancingRoot ∧
        (m₅ : ℝ) ≤ Real.log (1000 * (X : ℝ) ^ 3) / Real.log minBalancingRoot ∧
        (m₄ : ℝ) ≤ Real.log (123000 * (X : ℝ) ^ 5) / Real.log minBalancingRoot ∧
        (m₃ : ℝ) ≤ Real.log (17700000 * (X : ℝ) ^ 7) / Real.log minBalancingRoot ∧
        (m₂ : ℝ) ≤ Real.log (4530000000 * (X : ℝ) ^ 9) / Real.log minBalancingRoot ∧
        (m₁ : ℝ) ≤ Real.log (99660000000 * (X : ℝ) ^ 10) / Real.log minBalancingRoot :=
  Iff.rfl

/-- Three-term parametric family $(m_1, m_2, m_3) = (m_3 + j, m_3 + i, m_3)$ with $1 \le X$,
$A_1 \gamma(A)^j + A_2 \gamma(A)^i + A_3 = 0$, and vanishing tail
$A_4 x_{m_4}(A) + A_5 x_{m_5}(A) + A_6 x_{m_6}(A) = 0$ (in particular $m_4 = m_5 = m_6 = 0$
whenever the tail does not cancel nontrivially), derived in the proof of Theorem 1.2
(`\label{th:1}`, `main.tex:267,272`). -/
def IsParametricThreeTerm (A : ℤ) (A₁ A₂ A₃ A₄ A₅ A₆ : ℤ) (X : ℤ)
    (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) : Prop :=
  1 ≤ X ∧
    A₄ * balancingLikeSeq A m₄ + A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0 ∧
    ∃ i j : ℕ,
      m₂ = m₃ + i ∧ m₁ = m₃ + j ∧
      (i : ℝ) ≤ 2 * Real.log (16 * (X : ℝ)) / Real.log minBalancingRoot ∧
      (j : ℝ) ≤ Real.log (5632 * (X : ℝ) ^ 3) / Real.log minBalancingRoot ∧
      (A₁ : ℝ) * balancingRoot A ^ j + (A₂ : ℝ) * balancingRoot A ^ i + (A₃ : ℝ) = 0

/-- Unfolding characterization of `IsParametricThreeTerm`. -/
@[simp, grind =]
theorem isParametricThreeTerm_iff (A A₁ A₂ A₃ A₄ A₅ A₆ X : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) :
    IsParametricThreeTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ ↔
      1 ≤ X ∧
        A₄ * balancingLikeSeq A m₄ + A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0 ∧
        ∃ i j : ℕ,
          m₂ = m₃ + i ∧ m₁ = m₃ + j ∧
          (i : ℝ) ≤ 2 * Real.log (16 * (X : ℝ)) / Real.log minBalancingRoot ∧
          (j : ℝ) ≤ Real.log (5632 * (X : ℝ) ^ 3) / Real.log minBalancingRoot ∧
          (A₁ : ℝ) * balancingRoot A ^ j + (A₂ : ℝ) * balancingRoot A ^ i + (A₃ : ℝ) = 0 :=
  Iff.rfl

/-- Four-term parametric family $(m_1, m_2, m_3, m_4) = (m_4 + k, m_4 + j, m_4 + i, m_4)$ with
$1 \le X$, $A_1 \gamma(A)^k + A_2 \gamma(A)^j + A_3 \gamma(A)^i + A_4 = 0$, and vanishing tail
$A_5 x_{m_5}(A) + A_6 x_{m_6}(A) = 0$ (in particular $m_5 = m_6 = 0$ whenever the tail does not
cancel nontrivially), derived in the proof of Theorem 1.2 (`\label{th:1}`, `main.tex:310,317`). -/
def IsParametricFourTerm (A : ℤ) (A₁ A₂ A₃ A₄ A₅ A₆ : ℤ) (X : ℤ)
    (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) : Prop :=
  1 ≤ X ∧
    A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0 ∧
    ∃ i j k : ℕ,
      m₃ = m₄ + i ∧ m₂ = m₄ + j ∧ m₁ = m₄ + k ∧
      (i : ℝ) ≤ 2 * Real.log (12 * (X : ℝ)) / Real.log minBalancingRoot ∧
      (j : ℝ) ≤ Real.log (36864 * (X : ℝ) ^ 4) / Real.log minBalancingRoot ∧
      (k : ℝ) ≤ Real.log (811008 * (X : ℝ) ^ 5) / Real.log minBalancingRoot ∧
      (A₁ : ℝ) * balancingRoot A ^ k + (A₂ : ℝ) * balancingRoot A ^ j +
        (A₃ : ℝ) * balancingRoot A ^ i + (A₄ : ℝ) = 0

/-- Unfolding characterization of `IsParametricFourTerm`. -/
@[simp, grind =]
theorem isParametricFourTerm_iff (A A₁ A₂ A₃ A₄ A₅ A₆ X : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) :
    IsParametricFourTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ ↔
      1 ≤ X ∧
        A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0 ∧
        ∃ i j k : ℕ,
          m₃ = m₄ + i ∧ m₂ = m₄ + j ∧ m₁ = m₄ + k ∧
          (i : ℝ) ≤ 2 * Real.log (12 * (X : ℝ)) / Real.log minBalancingRoot ∧
          (j : ℝ) ≤ Real.log (36864 * (X : ℝ) ^ 4) / Real.log minBalancingRoot ∧
          (k : ℝ) ≤ Real.log (811008 * (X : ℝ) ^ 5) / Real.log minBalancingRoot ∧
          (A₁ : ℝ) * balancingRoot A ^ k + (A₂ : ℝ) * balancingRoot A ^ j +
            (A₃ : ℝ) * balancingRoot A ^ i + (A₄ : ℝ) = 0 :=
  Iff.rfl

/-- Five-term parametric family
$(m_1, m_2, m_3, m_4, m_5, m_6) = (m_5 + l, m_5 + k, m_5 + j, m_5 + i, m_5, 0)$ with $1 \le X$ and
$A_1 \gamma(A)^l + A_2 \gamma(A)^k + A_3 \gamma(A)^j + A_4 \gamma(A)^i + A_5 = 0$ from
Theorem 1.2(ii) (`\label{th:1}`, `main.tex:90-97`). -/
def IsParametricFiveTerm (A : ℤ) (A₁ A₂ A₃ A₄ A₅ : ℤ) (X : ℤ)
    (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) : Prop :=
  1 ≤ X ∧
    m₆ = 0 ∧
    ∃ i j k l : ℕ,
      m₄ = m₅ + i ∧ m₃ = m₅ + j ∧ m₂ = m₅ + k ∧ m₁ = m₅ + l ∧
      (i : ℝ) ≤ Real.log (130 * (X : ℝ) ^ 2) / Real.log minBalancingRoot ∧
      (j : ℝ) ≤ Real.log (18500 * (X : ℝ) ^ 4) / Real.log minBalancingRoot ∧
      (k : ℝ) ≤ Real.log (4720000 * (X : ℝ) ^ 6) / Real.log minBalancingRoot ∧
      (l : ℝ) ≤ Real.log (104000000 * (X : ℝ) ^ 7) / Real.log minBalancingRoot ∧
      (A₁ : ℝ) * balancingRoot A ^ l + (A₂ : ℝ) * balancingRoot A ^ k +
        (A₃ : ℝ) * balancingRoot A ^ j + (A₄ : ℝ) * balancingRoot A ^ i + (A₅ : ℝ) = 0

/-- Unfolding characterization of `IsParametricFiveTerm`. -/
@[simp, grind =]
theorem isParametricFiveTerm_iff (A A₁ A₂ A₃ A₄ A₅ X : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) :
    IsParametricFiveTerm A A₁ A₂ A₃ A₄ A₅ X m₁ m₂ m₃ m₄ m₅ m₆ ↔
      1 ≤ X ∧
        m₆ = 0 ∧
        ∃ i j k l : ℕ,
          m₄ = m₅ + i ∧ m₃ = m₅ + j ∧ m₂ = m₅ + k ∧ m₁ = m₅ + l ∧
          (i : ℝ) ≤ Real.log (130 * (X : ℝ) ^ 2) / Real.log minBalancingRoot ∧
          (j : ℝ) ≤ Real.log (18500 * (X : ℝ) ^ 4) / Real.log minBalancingRoot ∧
          (k : ℝ) ≤ Real.log (4720000 * (X : ℝ) ^ 6) / Real.log minBalancingRoot ∧
          (l : ℝ) ≤ Real.log (104000000 * (X : ℝ) ^ 7) / Real.log minBalancingRoot ∧
          (A₁ : ℝ) * balancingRoot A ^ l + (A₂ : ℝ) * balancingRoot A ^ k +
            (A₃ : ℝ) * balancingRoot A ^ j + (A₄ : ℝ) * balancingRoot A ^ i + (A₅ : ℝ) = 0 :=
  Iff.rfl

/-- Six-term parametric family
$(m_1, m_2, m_3, m_4, m_5, m_6) = (m_6 + m, m_6 + l, m_6 + k, m_6 + j, m_6 + i, m_6)$ with
$1 \le X$ and
$A_1 \gamma(A)^m + A_2 \gamma(A)^l + A_3 \gamma(A)^k + A_4 \gamma(A)^j + A_5 \gamma(A)^i +
A_6 = 0$ from Theorem 1.2(ii) (`\label{th:1}`, `main.tex:98-109`). -/
def IsParametricSixTerm (A : ℤ) (A₁ A₂ A₃ A₄ A₅ A₆ : ℤ) (X : ℤ)
    (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) : Prop :=
  1 ≤ X ∧
    ∃ i j k l m : ℕ,
      m₅ = m₆ + i ∧ m₄ = m₆ + j ∧ m₃ = m₆ + k ∧ m₂ = m₆ + l ∧ m₁ = m₆ + m ∧
      (i : ℝ) ≤ Real.log (80 * (X : ℝ) ^ 2) / Real.log minBalancingRoot ∧
      (j : ℝ) ≤ Real.log (10300 * (X : ℝ) ^ 4) / Real.log minBalancingRoot ∧
      (k : ℝ) ≤ Real.log (1485000 * (X : ℝ) ^ 6) / Real.log minBalancingRoot ∧
      (l : ℝ) ≤ Real.log (377500000 * (X : ℝ) ^ 8) / Real.log minBalancingRoot ∧
      (m : ℝ) ≤ Real.log (8305000000 * (X : ℝ) ^ 9) / Real.log minBalancingRoot ∧
      (A₁ : ℝ) * balancingRoot A ^ m + (A₂ : ℝ) * balancingRoot A ^ l +
        (A₃ : ℝ) * balancingRoot A ^ k + (A₄ : ℝ) * balancingRoot A ^ j +
        (A₅ : ℝ) * balancingRoot A ^ i + (A₆ : ℝ) = 0

/-- Unfolding characterization of `IsParametricSixTerm`. -/
@[simp, grind =]
theorem isParametricSixTerm_iff (A A₁ A₂ A₃ A₄ A₅ A₆ X : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ) :
    IsParametricSixTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ ↔
      1 ≤ X ∧
        ∃ i j k l m : ℕ,
          m₅ = m₆ + i ∧ m₄ = m₆ + j ∧ m₃ = m₆ + k ∧ m₂ = m₆ + l ∧ m₁ = m₆ + m ∧
          (i : ℝ) ≤ Real.log (80 * (X : ℝ) ^ 2) / Real.log minBalancingRoot ∧
          (j : ℝ) ≤ Real.log (10300 * (X : ℝ) ^ 4) / Real.log minBalancingRoot ∧
          (k : ℝ) ≤ Real.log (1485000 * (X : ℝ) ^ 6) / Real.log minBalancingRoot ∧
          (l : ℝ) ≤ Real.log (377500000 * (X : ℝ) ^ 8) / Real.log minBalancingRoot ∧
          (m : ℝ) ≤ Real.log (8305000000 * (X : ℝ) ^ 9) / Real.log minBalancingRoot ∧
          (A₁ : ℝ) * balancingRoot A ^ m + (A₂ : ℝ) * balancingRoot A ^ l +
            (A₃ : ℝ) * balancingRoot A ^ k + (A₄ : ℝ) * balancingRoot A ^ j +
            (A₅ : ℝ) * balancingRoot A ^ i + (A₆ : ℝ) = 0 :=
  Iff.rfl

/-! ### Real-logarithm conversion helpers -/

/-- For $A \ge 3$, $d \in \mathbb{N}$, and $B > 0$, $\gamma(A)^d \le B$ implies
$d \le \log B / \log \psi$. -/
theorem natCast_le_log_div_log_minBalancingRoot_of_pow_le {A : ℤ} (hA : 3 ≤ A) (d : ℕ) {B : ℝ}
    (hpow : balancingRoot A ^ d ≤ B) :
    (d : ℝ) ≤ Real.log B / Real.log minBalancingRoot := by
  have hψ_gt1 : 1 < minBalancingRoot := one_lt_minBalancingRoot
  have hψ_pos : 0 < minBalancingRoot := by linarith
  have hlogψ : 0 < Real.log minBalancingRoot := log_minBalancingRoot_pos
  have hψ_pow_le : minBalancingRoot ^ d ≤ B :=
    (pow_le_pow_left₀ hψ_pos.le (minBalancingRoot_le_balancingRoot hA) d).trans hpow
  have hψ_pow_pos : 0 < minBalancingRoot ^ d := pow_pos hψ_pos d
  rw [le_div_iff₀ hlogψ]
  have hlog_le : Real.log (minBalancingRoot ^ d) ≤ Real.log B :=
    Real.log_le_log hψ_pow_pos hψ_pow_le
  rwa [Real.log_pow] at hlog_le

/-- For $A \ge 3$, $d \in \mathbb{N}$, and $B > 0$, $\gamma(A)^d < B$ implies
$d < \log B / \log \psi$. -/
theorem natCast_lt_log_div_log_minBalancingRoot_of_pow_lt {A : ℤ} (hA : 3 ≤ A) (d : ℕ) {B : ℝ}
    (hpow : balancingRoot A ^ d < B) :
    (d : ℝ) < Real.log B / Real.log minBalancingRoot := by
  have hψ_gt1 : 1 < minBalancingRoot := one_lt_minBalancingRoot
  have hψ_pos : 0 < minBalancingRoot := by linarith
  have hlogψ : 0 < Real.log minBalancingRoot := log_minBalancingRoot_pos
  have hψ_pow_lt : minBalancingRoot ^ d < B :=
    (pow_le_pow_left₀ hψ_pos.le (minBalancingRoot_le_balancingRoot hA) d).trans_lt hpow
  have hψ_pow_pos : 0 < minBalancingRoot ^ d := pow_pos hψ_pos d
  rw [lt_div_iff₀ hlogψ]
  have hlog_lt : Real.log (minBalancingRoot ^ d) < Real.log B :=
    Real.log_lt_log hψ_pow_pos hψ_pow_lt
  rwa [Real.log_pow] at hlog_lt

/-- Monotonicity helper: if $0 < B_1 \le B_2$, then
$\log B_1 / \log \psi \le \log B_2 / \log \psi$. -/
theorem log_div_log_minBalancingRoot_mono {B₁ B₂ : ℝ} (hB₁ : 0 < B₁) (hB : B₁ ≤ B₂) :
    Real.log B₁ / Real.log minBalancingRoot ≤ Real.log B₂ / Real.log minBalancingRoot :=
  div_le_div_of_nonneg_right (Real.log_le_log hB₁ hB) log_minBalancingRoot_pos.le

end Papers.arxiv_2105_15127
