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

public import Papers.arxiv_2105_15127.EliminationSteps
import Mathlib.Data.Finset.Prod

/-!
# Classification of Solutions for `arXiv:2105.15127` (Theorem 1.2)

This module combines the inductive Binet and Galois-norm elimination steps from
`Papers.arxiv_2105_15127.EliminationSteps` to prove, under standard Lean axioms, the complete
classification of solutions into sporadic and parametric families (`classify_sortedSixTermEq` and
`main_theorem_repaired`), establishes the original-index sporadic bounds and finiteness of sporadic
solutions (`sporadic_original_indices_le_of_reduced`, `sporadic_paperSolution_finite`), exhibits a
genuine `IsPaperSolution` counterexample (`theorem_1_2_counterexample`) showing why the 3-term and
4-term parametric families derived in the proof must be included in Theorem 1.2(ii), and
verifies intended-domain non-vacuity of all five classification branches
(`classify_branches_nonvacuous`).

## Main declarations

* `Papers.arxiv_2105_15127.classify_sortedSixTermEq`: full classification for sorted six-term
  equations with $|A_i| \le 2 X$, $X \ge 1$, and zero-padding $A_6 = 0 \to m_6 = 0$, recovering
  the exact $m_6 \le \log(12 X) / \log \psi$ sporadic bound in all early-stopping and final
  branches and proving $m_6 = 0$ directly inside `IsParametricFiveTerm`.
* `Papers.arxiv_2105_15127.sporadic_original_indices_le_of_reduced`: upper bounds on all six
  original indices $(n_1, \dots, n_6)$ from `IsPaperSolution`, `IsReducedSixTermEq`, and
  `IsSporadicSolution`.
* `Papers.arxiv_2105_15127.sporadic_paperSolution_finite`: finiteness of the set of sporadic
  solutions $(A, n_1, \dots, n_6)$ for fixed coefficients $(C_1, \dots, C_6)$ with
  $C_1 C_2 C_3 C_4 \ne 0$ (Theorem 1.2(i)).
* `Papers.arxiv_2105_15127.theorem_1_2_counterexample`: explicit 3-term parametric
  `IsPaperSolution` witness at $A = 3$ with $(n_1, \dots, n_6) = (102, 101, 100, 5, 4, 3)$ not
  covered by Theorem 1.2(i) or the two families listed in Theorem 1.2(ii), and with nonzero tail
  indices $(m_4, m_5, m_6) = (5, 4, 3)$.
* `Papers.arxiv_2105_15127.classify_branches_nonvacuous`: intended-domain non-vacuity witnesses
  at $A = 3$ for all five branches of `classify_sortedSixTermEq`.
* `Papers.arxiv_2105_15127.main_theorem_repaired`: complete repaired Theorem 1.2
  linking every solution of Equation `\label{eq2}` with $A \ge 3$ and $C_1 C_2 C_3 C_4 \ne 0$ via
  `IsReducedSixTermEq` to the sporadic family or one of the four parametric families (with
  $m_6 = 0$ directly inside `IsParametricFiveTerm`).

## Source correspondence

* `main.tex` (`arXiv:2105.15127`):
  Theorem 1.2 (`\label{th:1}`, lines 73–113) and Section 2 (lines 211–447).

## Formalization Notes

* In Theorem 1.2 (`\label{th:1}`, `main.tex`, lines 88–110),
  item~(ii) states that parametric solutions have only the 5-term form `(m_5 + l, m_5 + k,
  m_5 + j, m_5 + i, m_5, 0)` or the 6-term form `(m_6 + m, m_6 + l, m_6 + k, m_6 + j, m_6 + i,
  m_6)`, omitting the 3-term family `(m_3 + j, m_3 + i, m_3, 0, 0, 0)` (line 272) and the 4-term
  family `(m_4 + k, m_4 + j, m_4 + i, m_4, 0, 0)` (line 317) constructed in the proof, and
  asserting zero tails in the 3-term and 4-term cases even when the remaining terms cancel
  nontrivially. For $A = 3$, the identities $x_{102}(3) - 3 x_{101}(3) + x_{100}(3) = 0$ and
  $x_5(3) - 3 x_4(3) + x_3(3) = 0$ yield an `IsPaperSolution` with
  $(C_1, \dots, C_6) = (1, -3, 1, -1, 3, -1)$ and $(n_1, \dots, n_6) = (102, 101, 100, 5, 4, 3)$
  outside Theorem 1.2(i) and both families stated in Theorem 1.2(ii), with
  $(m_4, m_5, m_6) = (5, 4, 3) \ne (0, 0, 0)$ (`theorem_1_2_counterexample`). Including
  `IsParametricThreeTerm` and `IsParametricFourTerm` yields `main_theorem_repaired`.
-/

public section

namespace Papers.arxiv_2105_15127

open Int Real PaperLib.Int PaperLib.Real

/-! ### Vanishing-prefix and power-bound helpers for the main classification -/

private lemma shift_factor_identity {r m : ℕ} (hmr : m ≤ r) (A : ℤ) :
    balancingRoot A ^ r - balancingConj A ^ r =
      balancingRoot A ^ m * balancingRoot A ^ (r - m) - balancingConj A ^ r := by
  rw [← pow_add, Nat.add_sub_cancel' hmr]

private lemma conj_pow_eq_conj_mul_pow {r m : ℕ} (hmr : m ≤ r) (A : ℤ) :
    balancingConj A ^ r = balancingConj A ^ m * balancingConj A ^ (r - m) := by
  rw [← pow_add, Nat.add_sub_cancel' hmr]

private lemma prefix3_vanish_imp_tail {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ} (hm32 : m₃ ≤ m₂) (hm21 : m₂ ≤ m₁)
    (heq : A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ + A₃ * balancingLikeSeq A m₃ +
      A₄ * balancingLikeSeq A m₄ + A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0)
    (hroot : (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₃) +
      (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₃) + (A₃ : ℝ) = 0) :
    A₄ * balancingLikeSeq A m₄ + A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0 := by
  let c : Fin 3 → ℤ := ![A₁, A₂, A₃]
  let e : Fin 3 → ℕ := ![m₁ - m₃, m₂ - m₃, 0]
  have hSγ0 : ∑ r : Fin 3, (c r : ℝ) * balancingRoot A ^ e r = 0 := by
    simpa [c, e, Fin.sum_univ_three] using hroot
  have hSδ0 : ∑ r : Fin 3, (c r : ℝ) * balancingConj A ^ e r = 0 :=
    (sum_balancingRoot_pow_eq_zero_iff hA c e).mp hSγ0
  have hSδ_eq : (A₁ : ℝ) * balancingConj A ^ (m₁ - m₃) +
      (A₂ : ℝ) * balancingConj A ^ (m₂ - m₃) + (A₃ : ℝ) = 0 := by
    simpa [c, e, Fin.sum_univ_three] using hSδ0
  have h1 := shift_factor_identity (hm32.trans hm21) A
  have h2 := shift_factor_identity hm32 A
  have hd1 := conj_pow_eq_conj_mul_pow (hm32.trans hm21) A
  have hd2 := conj_pow_eq_conj_mul_pow hm32 A
  have hbinet3 :
      (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
        (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
        (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) = 0 := by
    linear_combination (A₁ : ℝ) * h1 + (A₂ : ℝ) * h2 - (A₁ : ℝ) * hd1 - (A₂ : ℝ) * hd2 +
      balancingRoot A ^ m₃ * hroot - balancingConj A ^ m₃ * hSδ_eq
  have hsq_sum :
      Real.sqrt ((A : ℝ) ^ 2 - 4) *
        (((A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ +
          A₃ * balancingLikeSeq A m₃ : ℤ) : ℝ)) = 0 := by
    push_cast
    have hb (a : ℤ) (n : ℕ) :
        Real.sqrt ((A : ℝ) ^ 2 - 4) * ((a : ℝ) * (balancingLikeSeq A n : ℝ)) =
          (a : ℝ) * (balancingRoot A ^ n - balancingConj A ^ n) := by
      rw [← mul_left_comm, sqrt_mul_cast_balancingLikeSeq (by omega) n]
    linear_combination hbinet3 + hb A₁ m₁ + hb A₂ m₂ + hb A₃ m₃
  have hcast0 :
      ((A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ +
        A₃ * balancingLikeSeq A m₃ : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hsq_sum).resolve_left (sqrt_sq_sub_four_pos hA).ne'
  have hint0 :
      A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ + A₃ * balancingLikeSeq A m₃ = 0 := by
    exact_mod_cast hcast0
  linarith

private lemma prefix4_vanish_imp_tail {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ} (hm43 : m₄ ≤ m₃) (hm32 : m₃ ≤ m₂) (hm21 : m₂ ≤ m₁)
    (heq : A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ + A₃ * balancingLikeSeq A m₃ +
      A₄ * balancingLikeSeq A m₄ + A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0)
    (hroot : (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₄) + (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₄) +
      (A₃ : ℝ) * balancingRoot A ^ (m₃ - m₄) + (A₄ : ℝ) = 0) :
    A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0 := by
  let c : Fin 4 → ℤ := ![A₁, A₂, A₃, A₄]
  let e : Fin 4 → ℕ := ![m₁ - m₄, m₂ - m₄, m₃ - m₄, 0]
  have hSγ0 : ∑ r : Fin 4, (c r : ℝ) * balancingRoot A ^ e r = 0 := by
    simpa [c, e, Fin.sum_univ_four] using hroot
  have hSδ0 : ∑ r : Fin 4, (c r : ℝ) * balancingConj A ^ e r = 0 :=
    (sum_balancingRoot_pow_eq_zero_iff hA c e).mp hSγ0
  have hSδ_eq : (A₁ : ℝ) * balancingConj A ^ (m₁ - m₄) + (A₂ : ℝ) * balancingConj A ^ (m₂ - m₄) +
      (A₃ : ℝ) * balancingConj A ^ (m₃ - m₄) + (A₄ : ℝ) = 0 := by
    simpa [c, e, Fin.sum_univ_four] using hSδ0
  have h1 := shift_factor_identity (hm43.trans (hm32.trans hm21)) A
  have h2 := shift_factor_identity (hm43.trans hm32) A
  have h3 := shift_factor_identity hm43 A
  have hd1 := conj_pow_eq_conj_mul_pow (hm43.trans (hm32.trans hm21)) A
  have hd2 := conj_pow_eq_conj_mul_pow (hm43.trans hm32) A
  have hd3 := conj_pow_eq_conj_mul_pow hm43 A
  have hbinet4 :
      (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
        (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
        (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
        (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) = 0 := by
    linear_combination (A₁ : ℝ) * h1 + (A₂ : ℝ) * h2 + (A₃ : ℝ) * h3 -
      (A₁ : ℝ) * hd1 - (A₂ : ℝ) * hd2 - (A₃ : ℝ) * hd3 +
      balancingRoot A ^ m₄ * hroot - balancingConj A ^ m₄ * hSδ_eq
  have hsq_sum :
      Real.sqrt ((A : ℝ) ^ 2 - 4) *
        (((A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ +
          A₃ * balancingLikeSeq A m₃ + A₄ * balancingLikeSeq A m₄ : ℤ) : ℝ)) = 0 := by
    push_cast
    have hb (a : ℤ) (n : ℕ) :
        Real.sqrt ((A : ℝ) ^ 2 - 4) * ((a : ℝ) * (balancingLikeSeq A n : ℝ)) =
          (a : ℝ) * (balancingRoot A ^ n - balancingConj A ^ n) := by
      rw [← mul_left_comm, sqrt_mul_cast_balancingLikeSeq (by omega) n]
    linear_combination hbinet4 + hb A₁ m₁ + hb A₂ m₂ + hb A₃ m₃ + hb A₄ m₄
  have hcast0 :
      ((A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ +
        A₃ * balancingLikeSeq A m₃ + A₄ * balancingLikeSeq A m₄ : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hsq_sum).resolve_left (sqrt_sq_sub_four_pos hA).ne'
  have hint0 :
      A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ +
        A₃ * balancingLikeSeq A m₃ + A₄ * balancingLikeSeq A m₄ = 0 := by
    exact_mod_cast hcast0
  linarith

private lemma prefix5_vanish_imp_tail {A A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} (hA : 3 ≤ A)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ} (hm54 : m₅ ≤ m₄) (hm43 : m₄ ≤ m₃) (hm32 : m₃ ≤ m₂) (hm21 : m₂ ≤ m₁)
    (heq : A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ + A₃ * balancingLikeSeq A m₃ +
      A₄ * balancingLikeSeq A m₄ + A₅ * balancingLikeSeq A m₅ + A₆ * balancingLikeSeq A m₆ = 0)
    (hroot : (A₁ : ℝ) * balancingRoot A ^ (m₁ - m₅) + (A₂ : ℝ) * balancingRoot A ^ (m₂ - m₅) +
      (A₃ : ℝ) * balancingRoot A ^ (m₃ - m₅) + (A₄ : ℝ) * balancingRoot A ^ (m₄ - m₅) +
      (A₅ : ℝ) = 0) :
    A₆ * balancingLikeSeq A m₆ = 0 := by
  let c : Fin 5 → ℤ := ![A₁, A₂, A₃, A₄, A₅]
  let e : Fin 5 → ℕ := ![m₁ - m₅, m₂ - m₅, m₃ - m₅, m₄ - m₅, 0]
  have hSγ0 : ∑ r : Fin 5, (c r : ℝ) * balancingRoot A ^ e r = 0 := by
    simpa [c, e, Fin.sum_univ_five] using hroot
  have hSδ0 : ∑ r : Fin 5, (c r : ℝ) * balancingConj A ^ e r = 0 :=
    (sum_balancingRoot_pow_eq_zero_iff hA c e).mp hSγ0
  have hSδ_eq : (A₁ : ℝ) * balancingConj A ^ (m₁ - m₅) + (A₂ : ℝ) * balancingConj A ^ (m₂ - m₅) +
      (A₃ : ℝ) * balancingConj A ^ (m₃ - m₅) + (A₄ : ℝ) * balancingConj A ^ (m₄ - m₅) +
      (A₅ : ℝ) = 0 := by
    simpa [c, e, Fin.sum_univ_five] using hSδ0
  have h1 := shift_factor_identity (hm54.trans (hm43.trans (hm32.trans hm21))) A
  have h2 := shift_factor_identity (hm54.trans (hm43.trans hm32)) A
  have h3 := shift_factor_identity (hm54.trans hm43) A
  have h4 := shift_factor_identity hm54 A
  have hd1 := conj_pow_eq_conj_mul_pow (hm54.trans (hm43.trans (hm32.trans hm21))) A
  have hd2 := conj_pow_eq_conj_mul_pow (hm54.trans (hm43.trans hm32)) A
  have hd3 := conj_pow_eq_conj_mul_pow (hm54.trans hm43) A
  have hd4 := conj_pow_eq_conj_mul_pow hm54 A
  have hbinet5 :
      (A₁ : ℝ) * (balancingRoot A ^ m₁ - balancingConj A ^ m₁) +
        (A₂ : ℝ) * (balancingRoot A ^ m₂ - balancingConj A ^ m₂) +
        (A₃ : ℝ) * (balancingRoot A ^ m₃ - balancingConj A ^ m₃) +
        (A₄ : ℝ) * (balancingRoot A ^ m₄ - balancingConj A ^ m₄) +
        (A₅ : ℝ) * (balancingRoot A ^ m₅ - balancingConj A ^ m₅) = 0 := by
    linear_combination (A₁ : ℝ) * h1 + (A₂ : ℝ) * h2 + (A₃ : ℝ) * h3 + (A₄ : ℝ) * h4 -
      (A₁ : ℝ) * hd1 - (A₂ : ℝ) * hd2 - (A₃ : ℝ) * hd3 - (A₄ : ℝ) * hd4 +
      balancingRoot A ^ m₅ * hroot - balancingConj A ^ m₅ * hSδ_eq
  have hsq_sum :
      Real.sqrt ((A : ℝ) ^ 2 - 4) *
        (((A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ +
          A₃ * balancingLikeSeq A m₃ + A₄ * balancingLikeSeq A m₄ +
          A₅ * balancingLikeSeq A m₅ : ℤ) : ℝ)) = 0 := by
    push_cast
    have hb (a : ℤ) (n : ℕ) :
        Real.sqrt ((A : ℝ) ^ 2 - 4) * ((a : ℝ) * (balancingLikeSeq A n : ℝ)) =
          (a : ℝ) * (balancingRoot A ^ n - balancingConj A ^ n) := by
      rw [← mul_left_comm, sqrt_mul_cast_balancingLikeSeq (by omega) n]
    linear_combination hbinet5 + hb A₁ m₁ + hb A₂ m₂ + hb A₃ m₃ + hb A₄ m₄ + hb A₅ m₅
  have hcast0 :
      ((A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ +
        A₃ * balancingLikeSeq A m₃ + A₄ * balancingLikeSeq A m₄ +
        A₅ * balancingLikeSeq A m₅ : ℤ) : ℝ) = 0 :=
    (mul_eq_zero.mp hsq_sum).resolve_left (sqrt_sq_sub_four_pos hA).ne'
  have hint0 :
      A₁ * balancingLikeSeq A m₁ + A₂ * balancingLikeSeq A m₂ +
        A₃ * balancingLikeSeq A m₃ + A₄ * balancingLikeSeq A m₄ +
        A₅ * balancingLikeSeq A m₅ = 0 := by
    exact_mod_cast hcast0
  linarith

private lemma const_mul_pow_le_of_one_le {X : ℝ} (hX : 1 ≤ X) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hc : c₁ ≤ c₂) {a b : ℕ} (hab : a ≤ b) :
    c₁ * X ^ a ≤ c₂ * X ^ b :=
  mul_le_mul hc (pow_le_pow_right₀ hX hab) (pow_nonneg (by linarith) a) (hc₁.trans hc)

private lemma mul_pow_bound_le {γ X : ℝ} (c₁ c₂ c₃ : ℝ) {d₁ d₂ a b : ℕ} (hγ : 0 ≤ γ) (hX : 1 ≤ X)
    (hd : d₁ ≤ d₂) (h1 : γ ^ d₁ ≤ c₁ * X ^ a) (h2 : γ ^ (d₂ - d₁) ≤ c₂ * X ^ b)
    (hc : 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ * c₂ ≤ c₃) :
    γ ^ d₂ ≤ c₃ * X ^ (a + b) := by
  rcases hc with ⟨hc₁, hc₂, hc3⟩
  have hX0 : 0 ≤ X := by linarith
  have hsplit : γ ^ d₂ = γ ^ d₁ * γ ^ (d₂ - d₁) := by
    rw [← pow_add, Nat.add_sub_cancel' hd]
  rw [hsplit, pow_add]
  calc γ ^ d₁ * γ ^ (d₂ - d₁)
      ≤ (c₁ * X ^ a) * (c₂ * X ^ b) :=
        mul_le_mul h1 h2 (pow_nonneg hγ _) (mul_nonneg hc₁ (pow_nonneg hX0 a))
    _ = (c₁ * c₂) * (X ^ a * X ^ b) := by ring
    _ ≤ c₃ * (X ^ a * X ^ b) :=
        mul_le_mul_of_nonneg_right hc3 (mul_nonneg (pow_nonneg hX0 a) (pow_nonneg hX0 b))

private lemma sporadic_of_pow_bounds {A X : ℤ} (hA : 3 ≤ A) (hX : 1 ≤ X)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hm65 : m₆ ≤ m₅) (hm54 : m₅ ≤ m₄) (hm43 : m₄ ≤ m₃) (hm32 : m₃ ≤ m₂) (hm21 : m₂ ≤ m₁)
    (hb6 : balancingRoot A ^ m₆ ≤ 12 * (X : ℝ))
    (hb5 : balancingRoot A ^ m₅ ≤ 1000 * (X : ℝ) ^ 3)
    (hb4 : balancingRoot A ^ m₄ ≤ 123000 * (X : ℝ) ^ 5)
    (hb3 : balancingRoot A ^ m₃ ≤ 17700000 * (X : ℝ) ^ 7)
    (hb2 : balancingRoot A ^ m₂ ≤ 4530000000 * (X : ℝ) ^ 9)
    (hb1 : balancingRoot A ^ m₁ ≤ 99660000000 * (X : ℝ) ^ 10) :
    IsSporadicSolution X m₁ m₂ m₃ m₄ m₅ m₆ :=
  ⟨hX, hm65, hm54, hm43, hm32, hm21,
    natCast_le_log_div_log_minBalancingRoot_of_pow_le hA m₆ hb6,
    natCast_le_log_div_log_minBalancingRoot_of_pow_le hA m₅ hb5,
    natCast_le_log_div_log_minBalancingRoot_of_pow_le hA m₄ hb4,
    natCast_le_log_div_log_minBalancingRoot_of_pow_le hA m₃ hb3,
    natCast_le_log_div_log_minBalancingRoot_of_pow_le hA m₂ hb2,
    natCast_le_log_div_log_minBalancingRoot_of_pow_le hA m₁ hb1⟩

private lemma sporadic_or_param6_of_early_bounds {A A₁ A₂ A₃ A₄ A₅ A₆ X : ℤ}
    (hA : 3 ≤ A) (hX : 1 ≤ X) {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hsol : IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆)
    (hc₁ : |(A₁ : ℝ)| ≤ 2 * (X : ℝ)) (hc₂ : |(A₂ : ℝ)| ≤ 2 * (X : ℝ))
    (hc₃ : |(A₃ : ℝ)| ≤ 2 * (X : ℝ)) (hc₄ : |(A₄ : ℝ)| ≤ 2 * (X : ℝ))
    (hc₅ : |(A₅ : ℝ)| ≤ 2 * (X : ℝ)) (hc₆ : |(A₆ : ℝ)| ≤ 2 * (X : ℝ))
    (hb5 : balancingRoot A ^ m₅ ≤ 80 * (X : ℝ) ^ 2)
    (hb4 : balancingRoot A ^ m₄ ≤ 10300 * (X : ℝ) ^ 4)
    (hb3 : balancingRoot A ^ m₃ ≤ 1485000 * (X : ℝ) ^ 6)
    (hb2 : balancingRoot A ^ m₂ ≤ 377500000 * (X : ℝ) ^ 8)
    (hb1 : balancingRoot A ^ m₁ ≤ 8305000000 * (X : ℝ) ^ 9) :
    IsSporadicSolution X m₁ m₂ m₃ m₄ m₅ m₆ ∨
      IsParametricSixTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ := by
  obtain ⟨hm65, hm54, hm43, hm32, hm21, _, _⟩ := id hsol
  have hX_real : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hY : (1 : ℝ) ≤ 2 * (X : ℝ) := by linarith
  have hγ_gt1 : 1 < balancingRoot A := one_lt_balancingRoot hA
  have hsub_pow {r : ℕ} : balancingRoot A ^ (r - m₆) ≤ balancingRoot A ^ r :=
    pow_le_pow_right₀ hγ_gt1.le (Nat.sub_le r m₆)
  rcases step_m6_final hA hsol hY hc₁ hc₂ hc₃ hc₄ hc₅ hc₆ with hroot6 | hm6_small
  · right
    refine ⟨hX, m₅ - m₆, m₄ - m₆, m₃ - m₆, m₂ - m₆, m₁ - m₆,
      (Nat.add_sub_cancel' hm65).symm, (Nat.add_sub_cancel' (hm65.trans hm54)).symm,
      (Nat.add_sub_cancel' (hm65.trans (hm54.trans hm43))).symm,
      (Nat.add_sub_cancel' (hm65.trans (hm54.trans (hm43.trans hm32)))).symm,
      (Nat.add_sub_cancel'
        (hm65.trans (hm54.trans (hm43.trans (hm32.trans hm21.le))))).symm,
      natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₅ - m₆) (hsub_pow.trans hb5),
      natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₄ - m₆) (hsub_pow.trans hb4),
      natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₃ - m₆) (hsub_pow.trans hb3),
      natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₂ - m₆) (hsub_pow.trans hb2),
      natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₁ - m₆) (hsub_pow.trans hb1),
      hroot6⟩
  · left
    refine sporadic_of_pow_bounds hA hX hm65 hm54 hm43 hm32 hm21.le
      (by linarith)
      (hb5.trans (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
      (hb4.trans (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
      (hb3.trans (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
      (hb2.trans (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
      (hb1.trans (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))

private lemma natCast_le_log_div_of_three_pow_le {d : ℕ} {B : ℝ}
    (hB : (3 : ℝ) ^ d ≤ B) :
    (d : ℝ) ≤ Real.log B / Real.log minBalancingRoot := by
  have hγ_pos : 0 < balancingRoot 3 := balancingRoot_pos (by omega)
  have hγ_lt3 : balancingRoot 3 < 3 := by
    simpa using balancingRoot_lt_cast (A := 3) (by omega)
  exact natCast_le_log_div_log_minBalancingRoot_of_pow_le (by omega) d
    ((pow_le_pow_left₀ hγ_pos.le hγ_lt3.le d).trans hB)

/-! ### Complete classification and repaired Theorem 1.2 -/

/-- Complete classification of solutions to the normalized sorted six-term equation
`IsSortedSixTermEq` with $A \ge 3$, $|A_i| \le 2 X$ ($X \ge 1$), and canonical zero-padding
$A_6 = 0 \to m_6 = 0$. -/
theorem classify_sortedSixTermEq {A A₁ A₂ A₃ A₄ A₅ A₆ X : ℤ} (hA : 3 ≤ A) (hX : 1 ≤ X)
    {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hsol : IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆)
    (hc₁ : |A₁| ≤ 2 * X) (hc₂ : |A₂| ≤ 2 * X) (hc₃ : |A₃| ≤ 2 * X)
    (hc₄ : |A₄| ≤ 2 * X) (hc₅ : |A₅| ≤ 2 * X) (hc₆ : |A₆| ≤ 2 * X)
    (hA₆ : A₆ = 0 → m₆ = 0) :
    IsSporadicSolution X m₁ m₂ m₃ m₄ m₅ m₆ ∨
      IsParametricThreeTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ ∨
      IsParametricFourTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ ∨
      IsParametricFiveTerm A A₁ A₂ A₃ A₄ A₅ X m₁ m₂ m₃ m₄ m₅ m₆ ∨
      IsParametricSixTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ := by
  obtain ⟨hm65, hm54, hm43, hm32, hm21, _, heq⟩ := id hsol
  let Y : ℝ := 2 * (X : ℝ)
  have hX_real : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hY : 1 ≤ Y := by dsimp only [Y]; linarith
  have hγ_gt1 : 1 < balancingRoot A := one_lt_balancingRoot hA
  have hγ_pos : 0 < balancingRoot A := balancingRoot_pos hA
  have hc₁' : |(A₁ : ℝ)| ≤ Y := by dsimp only [Y]; rw [← Int.cast_abs]; exact_mod_cast hc₁
  have hc₂' : |(A₂ : ℝ)| ≤ Y := by dsimp only [Y]; rw [← Int.cast_abs]; exact_mod_cast hc₂
  have hc₃' : |(A₃ : ℝ)| ≤ Y := by dsimp only [Y]; rw [← Int.cast_abs]; exact_mod_cast hc₃
  have hc₄' : |(A₄ : ℝ)| ≤ Y := by dsimp only [Y]; rw [← Int.cast_abs]; exact_mod_cast hc₄
  have hc₅' : |(A₅ : ℝ)| ≤ Y := by dsimp only [Y]; rw [← Int.cast_abs]; exact_mod_cast hc₅
  have hc₆' : |(A₆ : ℝ)| ≤ Y := by dsimp only [Y]; rw [← Int.cast_abs]; exact_mod_cast hc₆
  have hd12 : balancingRoot A ^ (m₁ - m₂) ≤ 22 * (X : ℝ) ^ 1 := by
    have h := (gap_m1_m2_bound hA hsol hY hc₁' hc₂' hc₃' hc₄' hc₅' hc₆').1
    dsimp only [Y] at h; linarith [pow_one (X : ℝ)]
  have hpow_mono {a b : ℕ} (hab : a ≤ b) : balancingRoot A ^ a ≤ balancingRoot A ^ b :=
    pow_le_pow_right₀ hγ_gt1.le hab
  -- Step 2: m₂ vs m₂ - m₃
  rcases step_m2_m3 hA hsol hY hc₁' hc₂' hc₃' hc₄' hc₅' hc₆' with hm2_small | hd23_raw
  · have hm2_le : balancingRoot A ^ m₂ ≤ 6 * (X : ℝ) ^ 1 := by
      dsimp only [Y] at hm2_small; linarith [pow_one (X : ℝ)]
    have hm1_le : balancingRoot A ^ m₁ ≤ 132 * (X : ℝ) ^ 2 :=
      mul_pow_bound_le 22 6 132 hγ_pos.le hX_real (Nat.sub_le m₁ m₂) hd12
        (by simpa only [Nat.sub_sub_self hm21.le] using hm2_le) (by norm_num)
    rcases sporadic_or_param6_of_early_bounds hA hX hsol hc₁' hc₂' hc₃' hc₄' hc₅' hc₆'
        (((hpow_mono (hm54.trans (hm43.trans hm32))).trans hm2_le).trans
          (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
        (((hpow_mono (hm43.trans hm32)).trans hm2_le).trans
          (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
        (((hpow_mono hm32).trans hm2_le).trans
          (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
        (hm2_le.trans
          (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
        (hm1_le.trans
          (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))) with
        hspor | hp6
    · exact Or.inl hspor
    · exact Or.inr (Or.inr (Or.inr (Or.inr hp6)))
  · have hd23 : balancingRoot A ^ (m₂ - m₃) ≤ 256 * (X : ℝ) ^ 2 := by
      dsimp only [Y] at hd23_raw
      linarith [show 64 * (2 * (X : ℝ)) ^ 2 = 256 * (X : ℝ) ^ 2 by ring]
    have hd13 : balancingRoot A ^ (m₁ - m₃) ≤ 5632 * (X : ℝ) ^ 3 :=
      mul_pow_bound_le 22 256 5632 hγ_pos.le hX_real (by omega : m₁ - m₂ ≤ m₁ - m₃) hd12
        (by simpa [show m₁ - m₃ - (m₁ - m₂) = m₂ - m₃ by omega] using hd23) (by norm_num)
    -- Step 3: 3-term parametric or m₃ or m₃ - m₄
    rcases step_m3_m4 hA hsol hY hc₁' hc₂' hc₃' hc₄' hc₅' hc₆' with hroot3 | hm3_small | hd34_raw
    · right; left
      refine ⟨hX, prefix3_vanish_imp_tail hA hm32 hm21.le heq hroot3, m₂ - m₃, m₁ - m₃,
        (Nat.add_sub_cancel' hm32).symm, (Nat.add_sub_cancel' (hm32.trans hm21.le)).symm,
        ?_, natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₁ - m₃) hd13, hroot3⟩
      have hi_sq : balancingRoot A ^ (m₂ - m₃) ≤ (16 * (X : ℝ)) ^ 2 := by
        linarith [show (16 * (X : ℝ)) ^ 2 = 256 * (X : ℝ) ^ 2 by ring]
      have hlog := natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₂ - m₃) hi_sq
      have hlog_sq : Real.log ((16 * (X : ℝ)) ^ 2) = 2 * Real.log (16 * (X : ℝ)) :=
        Real.log_pow (16 * (X : ℝ)) 2
      rw [hlog_sq] at hlog
      exact hlog
    · have hm3_le : balancingRoot A ^ m₃ ≤ 10 * (X : ℝ) ^ 1 := by
        dsimp only [Y] at hm3_small; linarith [pow_one (X : ℝ)]
      have hm2_le : balancingRoot A ^ m₂ ≤ 2560 * (X : ℝ) ^ 3 :=
        mul_pow_bound_le 256 10 2560 hγ_pos.le hX_real (Nat.sub_le m₂ m₃) hd23
          (by simpa only [Nat.sub_sub_self hm32] using hm3_le) (by norm_num)
      have hm1_le : balancingRoot A ^ m₁ ≤ 56320 * (X : ℝ) ^ 4 :=
        mul_pow_bound_le 22 2560 56320 hγ_pos.le hX_real (Nat.sub_le m₁ m₂) hd12
          (by simpa only [Nat.sub_sub_self hm21.le] using hm2_le) (by norm_num)
      rcases sporadic_or_param6_of_early_bounds hA hX hsol hc₁' hc₂' hc₃' hc₄' hc₅' hc₆'
          (((hpow_mono (hm54.trans hm43)).trans hm3_le).trans
            (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
          (((hpow_mono hm43).trans hm3_le).trans
            (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
          (hm3_le.trans
            (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
          (hm2_le.trans
            (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
          (hm1_le.trans
            (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))) with
          hspor | hp6
      · exact Or.inl hspor
      · exact Or.inr (Or.inr (Or.inr (Or.inr hp6)))
    · have hd34 : balancingRoot A ^ (m₃ - m₄) ≤ 144 * (X : ℝ) ^ 2 := by
        dsimp only [Y] at hd34_raw
        linarith [show 36 * (2 * (X : ℝ)) ^ 2 = 144 * (X : ℝ) ^ 2 by ring]
      have hd24 : balancingRoot A ^ (m₂ - m₄) ≤ 36864 * (X : ℝ) ^ 4 :=
        mul_pow_bound_le 256 144 36864 hγ_pos.le hX_real (by omega : m₂ - m₃ ≤ m₂ - m₄) hd23
          (by simpa [show m₂ - m₄ - (m₂ - m₃) = m₃ - m₄ by omega] using hd34) (by norm_num)
      have hd14 : balancingRoot A ^ (m₁ - m₄) ≤ 811008 * (X : ℝ) ^ 5 :=
        mul_pow_bound_le 22 36864 811008 hγ_pos.le hX_real (by omega : m₁ - m₂ ≤ m₁ - m₄) hd12
          (by simpa [show m₁ - m₄ - (m₁ - m₂) = m₂ - m₄ by omega] using hd24) (by norm_num)
      -- Step 4: 4-term parametric or m₄ or m₄ - m₅
      rcases step_m4_m5 hA hsol hY hc₁' hc₂' hc₃' hc₄' hc₅' hc₆' with hroot4 | hm4_small | hd45_raw
      · right; right; left
        refine ⟨hX, prefix4_vanish_imp_tail hA hm43 hm32 hm21.le heq hroot4,
          m₃ - m₄, m₂ - m₄, m₁ - m₄,
          (Nat.add_sub_cancel' hm43).symm, (Nat.add_sub_cancel' (hm43.trans hm32)).symm,
          (Nat.add_sub_cancel' (hm43.trans (hm32.trans hm21.le))).symm,
          ?_,
          natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₂ - m₄) hd24,
          natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₁ - m₄) hd14,
          hroot4⟩
        have hi_sq : balancingRoot A ^ (m₃ - m₄) ≤ (12 * (X : ℝ)) ^ 2 := by
          linarith [show (12 * (X : ℝ)) ^ 2 = 144 * (X : ℝ) ^ 2 by ring]
        have hlog := natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₃ - m₄) hi_sq
        have hlog_sq : Real.log ((12 * (X : ℝ)) ^ 2) = 2 * Real.log (12 * (X : ℝ)) :=
          Real.log_pow (12 * (X : ℝ)) 2
        rw [hlog_sq] at hlog
        exact hlog
      · have hm4_le : balancingRoot A ^ m₄ ≤ 12 * (X : ℝ) ^ 1 := by
          dsimp only [Y] at hm4_small; linarith [pow_one (X : ℝ)]
        have hm3_le : balancingRoot A ^ m₃ ≤ 1728 * (X : ℝ) ^ 3 :=
          mul_pow_bound_le 144 12 1728 hγ_pos.le hX_real (Nat.sub_le m₃ m₄) hd34
            (by simpa only [Nat.sub_sub_self hm43] using hm4_le) (by norm_num)
        have hm2_le : balancingRoot A ^ m₂ ≤ 442368 * (X : ℝ) ^ 5 :=
          mul_pow_bound_le 256 1728 442368 hγ_pos.le hX_real (Nat.sub_le m₂ m₃) hd23
            (by simpa only [Nat.sub_sub_self hm32] using hm3_le) (by norm_num)
        have hm1_le : balancingRoot A ^ m₁ ≤ 9732096 * (X : ℝ) ^ 6 :=
          mul_pow_bound_le 22 442368 9732096 hγ_pos.le hX_real (Nat.sub_le m₁ m₂) hd12
            (by simpa only [Nat.sub_sub_self hm21.le] using hm2_le) (by norm_num)
        rcases sporadic_or_param6_of_early_bounds hA hX hsol hc₁' hc₂' hc₃' hc₄' hc₅' hc₆'
            (((hpow_mono hm54).trans hm4_le).trans
              (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
            (hm4_le.trans
              (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
            (hm3_le.trans
              (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
            (hm2_le.trans
              (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
            (hm1_le.trans
              (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))) with
            hspor | hp6
        · exact Or.inl hspor
        · exact Or.inr (Or.inr (Or.inr (Or.inr hp6)))
      · have hd45 : balancingRoot A ^ (m₄ - m₅) ≤ 128 * (X : ℝ) ^ 2 := by
          dsimp only [Y] at hd45_raw
          linarith [show 32 * (2 * (X : ℝ)) ^ 2 = 128 * (X : ℝ) ^ 2 by ring]
        have hd35 : balancingRoot A ^ (m₃ - m₅) ≤ 18432 * (X : ℝ) ^ 4 :=
          mul_pow_bound_le 144 128 18432 hγ_pos.le hX_real (by omega : m₃ - m₄ ≤ m₃ - m₅) hd34
            (by simpa [show m₃ - m₅ - (m₃ - m₄) = m₄ - m₅ by omega] using hd45) (by norm_num)
        have hd25 : balancingRoot A ^ (m₂ - m₅) ≤ 4718592 * (X : ℝ) ^ 6 :=
          mul_pow_bound_le 256 18432 4718592 hγ_pos.le hX_real (by omega : m₂ - m₃ ≤ m₂ - m₅) hd23
            (by simpa [show m₂ - m₅ - (m₂ - m₃) = m₃ - m₅ by omega] using hd35) (by norm_num)
        have hd15 : balancingRoot A ^ (m₁ - m₅) ≤ 103809024 * (X : ℝ) ^ 7 :=
          mul_pow_bound_le 22 4718592 103809024 hγ_pos.le hX_real
            (by omega : m₁ - m₂ ≤ m₁ - m₅) hd12
            (by simpa [show m₁ - m₅ - (m₁ - m₂) = m₂ - m₅ by omega] using hd25) (by norm_num)
        -- Step 5: 5-term parametric or m₅ or m₅ - m₆
        rcases step_m5_m6 hA hsol hY hc₁' hc₂' hc₃' hc₄' hc₅' hc₆' with
            hroot5 | hm5_small | hd56_raw
        · right; right; right; left
          have hm6_zero : m₆ = 0 := by
            rcases mul_eq_zero.mp (prefix5_vanish_imp_tail hA hm54 hm43 hm32 hm21.le heq hroot5)
                with h0 | hseq
            · exact hA₆ h0
            · exact (balancingLikeSeq_eq_zero_iff (by omega) m₆).mp hseq
          refine ⟨hX, hm6_zero,
            m₄ - m₅, m₃ - m₅, m₂ - m₅, m₁ - m₅,
            (Nat.add_sub_cancel' hm54).symm, (Nat.add_sub_cancel' (hm54.trans hm43)).symm,
            (Nat.add_sub_cancel' (hm54.trans (hm43.trans hm32))).symm,
            (Nat.add_sub_cancel' (hm54.trans (hm43.trans (hm32.trans hm21.le)))).symm,
            natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₄ - m₅)
              (hd45.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))),
            natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₃ - m₅)
              (hd35.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))),
            natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₂ - m₅)
              (hd25.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))),
            natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₁ - m₅)
              (hd15.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))),
            hroot5⟩
        · have hm5_le : balancingRoot A ^ m₅ ≤ 16 * (X : ℝ) ^ 1 := by
            dsimp only [Y] at hm5_small; linarith [pow_one (X : ℝ)]
          have hm4_le : balancingRoot A ^ m₄ ≤ 2048 * (X : ℝ) ^ 3 :=
            mul_pow_bound_le 128 16 2048 hγ_pos.le hX_real (Nat.sub_le m₄ m₅) hd45
              (by simpa only [Nat.sub_sub_self hm54] using hm5_le) (by norm_num)
          have hm3_le : balancingRoot A ^ m₃ ≤ 294912 * (X : ℝ) ^ 5 :=
            mul_pow_bound_le 144 2048 294912 hγ_pos.le hX_real (Nat.sub_le m₃ m₄) hd34
              (by simpa only [Nat.sub_sub_self hm43] using hm4_le) (by norm_num)
          have hm2_le : balancingRoot A ^ m₂ ≤ 75497472 * (X : ℝ) ^ 7 :=
            mul_pow_bound_le 256 294912 75497472 hγ_pos.le hX_real (Nat.sub_le m₂ m₃) hd23
              (by simpa only [Nat.sub_sub_self hm32] using hm3_le) (by norm_num)
          have hm1_le : balancingRoot A ^ m₁ ≤ 1660944384 * (X : ℝ) ^ 8 :=
            mul_pow_bound_le 22 75497472 1660944384 hγ_pos.le hX_real (Nat.sub_le m₁ m₂) hd12
              (by simpa only [Nat.sub_sub_self hm21.le] using hm2_le) (by norm_num)
          rcases sporadic_or_param6_of_early_bounds hA hX hsol hc₁' hc₂' hc₃' hc₄' hc₅' hc₆'
              (hm5_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
              (hm4_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
              (hm3_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
              (hm2_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
              (hm1_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))) with
              hspor | hp6
          · exact Or.inl hspor
          · exact Or.inr (Or.inr (Or.inr (Or.inr hp6)))
        · have hd56 : balancingRoot A ^ (m₅ - m₆) ≤ 80 * (X : ℝ) ^ 2 := by
            dsimp only [Y] at hd56_raw
            linarith [show 20 * (2 * (X : ℝ)) ^ 2 = 80 * (X : ℝ) ^ 2 by ring]
          have hd46 : balancingRoot A ^ (m₄ - m₆) ≤ 10240 * (X : ℝ) ^ 4 :=
            mul_pow_bound_le 128 80 10240 hγ_pos.le hX_real (by omega : m₄ - m₅ ≤ m₄ - m₆) hd45
              (by simpa [show m₄ - m₆ - (m₄ - m₅) = m₅ - m₆ by omega] using hd56) (by norm_num)
          have hd36 : balancingRoot A ^ (m₃ - m₆) ≤ 1474560 * (X : ℝ) ^ 6 :=
            mul_pow_bound_le 144 10240 1474560 hγ_pos.le hX_real
              (by omega : m₃ - m₄ ≤ m₃ - m₆) hd34
              (by simpa [show m₃ - m₆ - (m₃ - m₄) = m₄ - m₆ by omega] using hd46) (by norm_num)
          have hd26 : balancingRoot A ^ (m₂ - m₆) ≤ 377487360 * (X : ℝ) ^ 8 :=
            mul_pow_bound_le 256 1474560 377487360 hγ_pos.le hX_real
              (by omega : m₂ - m₃ ≤ m₂ - m₆) hd23
              (by simpa [show m₂ - m₆ - (m₂ - m₃) = m₃ - m₆ by omega] using hd36) (by norm_num)
          have hd16 : balancingRoot A ^ (m₁ - m₆) ≤ 8304721920 * (X : ℝ) ^ 9 :=
            mul_pow_bound_le 22 377487360 8304721920 hγ_pos.le hX_real
              (by omega : m₁ - m₂ ≤ m₁ - m₆) hd12
              (by simpa [show m₁ - m₆ - (m₁ - m₂) = m₂ - m₆ by omega] using hd26) (by norm_num)
          -- Step 6: 6-term parametric or final sporadic bounds
          rcases step_m6_final hA hsol hY hc₁' hc₂' hc₃' hc₄' hc₅' hc₆' with
              hroot6 | hm6_small
          · right; right; right; right
            refine ⟨hX, m₅ - m₆, m₄ - m₆, m₃ - m₆, m₂ - m₆, m₁ - m₆,
              (Nat.add_sub_cancel' hm65).symm, (Nat.add_sub_cancel' (hm65.trans hm54)).symm,
              (Nat.add_sub_cancel' (hm65.trans (hm54.trans hm43))).symm,
              (Nat.add_sub_cancel' (hm65.trans (hm54.trans (hm43.trans hm32)))).symm,
              (Nat.add_sub_cancel'
                (hm65.trans (hm54.trans (hm43.trans (hm32.trans hm21.le))))).symm,
              natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₅ - m₆) hd56,
              natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₄ - m₆)
                (hd46.trans
                  (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))),
              natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₃ - m₆)
                (hd36.trans
                  (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))),
              natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₂ - m₆)
                (hd26.trans
                  (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))),
              natCast_le_log_div_log_minBalancingRoot_of_pow_le hA (m₁ - m₆)
                (hd16.trans
                  (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega))),
              hroot6⟩
          · left
            have hm6_le : balancingRoot A ^ m₆ ≤ 12 * (X : ℝ) ^ 1 := by
              dsimp only [Y] at hm6_small; linarith [pow_one (X : ℝ)]
            have hm5_le : balancingRoot A ^ m₅ ≤ 960 * (X : ℝ) ^ 3 :=
              mul_pow_bound_le 80 12 960 hγ_pos.le hX_real (Nat.sub_le m₅ m₆) hd56
                (by simpa only [Nat.sub_sub_self hm65] using hm6_le) (by norm_num)
            have hm4_le : balancingRoot A ^ m₄ ≤ 122880 * (X : ℝ) ^ 5 :=
              mul_pow_bound_le 128 960 122880 hγ_pos.le hX_real (Nat.sub_le m₄ m₅) hd45
                (by simpa only [Nat.sub_sub_self hm54] using hm5_le) (by norm_num)
            have hm3_le : balancingRoot A ^ m₃ ≤ 17694720 * (X : ℝ) ^ 7 :=
              mul_pow_bound_le 144 122880 17694720 hγ_pos.le hX_real (Nat.sub_le m₃ m₄) hd34
                (by simpa only [Nat.sub_sub_self hm43] using hm4_le) (by norm_num)
            have hm2_le : balancingRoot A ^ m₂ ≤ 4529848320 * (X : ℝ) ^ 9 :=
              mul_pow_bound_le 256 17694720 4529848320 hγ_pos.le hX_real (Nat.sub_le m₂ m₃) hd23
                (by simpa only [Nat.sub_sub_self hm32] using hm3_le) (by norm_num)
            have hm1_le : balancingRoot A ^ m₁ ≤ 99656663040 * (X : ℝ) ^ 10 :=
              mul_pow_bound_le 22 4529848320 99656663040 hγ_pos.le hX_real (Nat.sub_le m₁ m₂) hd12
                (by simpa only [Nat.sub_sub_self hm21.le] using hm2_le) (by norm_num)
            refine sporadic_of_pow_bounds hA hX hm65 hm54 hm43 hm32 hm21.le
              (by linarith [pow_one (X : ℝ)])
              (hm5_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
              (hm4_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
              (hm3_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
              (hm2_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))
              (hm1_le.trans
                (const_mul_pow_le_of_one_le hX_real (by norm_num) (by norm_num) (by omega)))

/-! ### Original-index sporadic bounds and finiteness (Theorem 1.2(i)) -/

/-- If a solution of Equation `\label{eq2}` reduces via `IsReducedSixTermEq` to a sporadic
solution `IsSporadicSolution X m₁ m₂ m₃ m₄ m₅ m₆`, then every original index $n_1, \dots, n_6$
is bounded above by $m_1$ and hence by $\log(99660000000 X^{10}) / \log \psi$. -/
theorem sporadic_original_indices_le_of_reduced {A C₁ C₂ C₃ C₄ C₅ C₆ X : ℤ}
    {n₁ n₂ n₃ n₄ n₅ n₆ : ℕ} {A₁ A₂ A₃ A₄ A₅ A₆ : ℤ} {m₁ m₂ m₃ m₄ m₅ m₆ : ℕ}
    (hsol : IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆)
    (hred : IsReducedSixTermEq A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆
      A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆)
    (hspor : IsSporadicSolution X m₁ m₂ m₃ m₄ m₅ m₆) :
    let B := Real.log (99660000000 * (X : ℝ) ^ 10) / Real.log minBalancingRoot
    n₁ ≤ m₁ ∧ n₂ ≤ m₁ ∧ n₃ ≤ m₁ ∧ n₄ ≤ m₁ ∧ n₅ ≤ m₁ ∧ n₆ ≤ m₁ ∧
      (n₁ : ℝ) ≤ B ∧ (n₂ : ℝ) ≤ B ∧ (n₃ : ℝ) ≤ B ∧
      (n₄ : ℝ) ≤ B ∧ (n₅ : ℝ) ≤ B ∧ (n₆ : ℝ) ≤ B := by
  dsimp only
  obtain ⟨hn32, hn21, hn65, hn54, _, _⟩ := hsol
  have hm1_eq : m₁ = max n₁ n₄ := hred.2.1
  have hn1 : n₁ ≤ m₁ := by rw [hm1_eq]; exact le_max_left n₁ n₄
  have hn2 : n₂ ≤ m₁ := by omega
  have hn3 : n₃ ≤ m₁ := by omega
  have hn4 : n₄ ≤ m₁ := by rw [hm1_eq]; exact le_max_right n₁ n₄
  have hn5 : n₅ ≤ m₁ := by omega
  have hn6 : n₆ ≤ m₁ := by omega
  have hm1_le : (m₁ : ℝ) ≤
      Real.log (99660000000 * (X : ℝ) ^ 10) / Real.log minBalancingRoot :=
    hspor.2.2.2.2.2.2.2.2.2.2.2
  have hcast {n : ℕ} (hn : n ≤ m₁) :
      (n : ℝ) ≤ Real.log (99660000000 * (X : ℝ) ^ 10) / Real.log minBalancingRoot :=
    (Nat.cast_le.mpr hn).trans hm1_le
  exact ⟨hn1, hn2, hn3, hn4, hn5, hn6,
    hcast hn1, hcast hn2, hcast hn3, hcast hn4, hcast hn5, hcast hn6⟩

/-- **Finiteness of sporadic solutions (Theorem 1.2(i))**: For fixed coefficients
$(C_1, \dots, C_6)$ with $C_1 C_2 C_3 C_4 \ne 0$, there are only finitely many tuples
$(A, n_1, n_2, n_3, n_4, n_5, n_6)$ with $A \ge 3$ solving Equation `\label{eq2}` whose reduced
six-term equation lies in the sporadic family. -/
theorem sporadic_paperSolution_finite (C₁ C₂ C₃ C₄ C₅ C₆ : ℤ)
    (hC : C₁ * C₂ * C₃ * C₄ ≠ 0) :
    Set.Finite
      { p : ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ |
        3 ≤ p.1 ∧
          IsPaperSolution p.1 C₁ C₂ C₃ C₄ C₅ C₆
            p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2 ∧
          ∃ A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆,
            IsReducedSixTermEq p.1 C₁ C₂ C₃ C₄ C₅ C₆
              p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2
              A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆ ∧
            IsSporadicSolution (coeffBound C₁ C₂ C₃ C₄ C₅ C₆) m₁ m₂ m₃ m₄ m₅ m₆ } := by
  let X := coeffBound C₁ C₂ C₃ C₄ C₅ C₆
  let B : ℝ := Real.log (99660000000 * (X : ℝ) ^ 10) / Real.log minBalancingRoot
  let N : ℕ := Nat.ceil B
  let box : Finset (ℤ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
    Finset.Icc 3 (308 * X) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ Finset.range (N + 1) ×ˢ
      Finset.range (N + 1)
  refine box.finite_toSet.subset ?_
  rintro ⟨A, n₁, n₂, n₃, n₄, n₅, n₆⟩ ⟨hA, hsol, A₁, A₂, A₃, A₄, A₅, A₆, m₁, m₂, m₃, m₄, m₅, m₆,
    hred, hspor⟩
  have hA_lt : A < 308 * X := coeff_bound_of_paperSolution hA hC hsol
  obtain ⟨_, _, _, _, _, _, hb1, hb2, hb3, hb4, hb5, hb6⟩ :=
    sporadic_original_indices_le_of_reduced hsol hred hspor
  have hmem {n : ℕ} (hn : (n : ℝ) ≤ B) : n ∈ Finset.range (N + 1) := by
    rw [Finset.mem_range]
    have hle : n ≤ N := Nat.cast_le.mp (hn.trans (Nat.le_ceil B))
    omega
  simp only [box, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨hA, hA_lt.le⟩, hmem hb1, hmem hb2, hmem hb3, hmem hb4, hmem hb5, hmem hb6⟩

/-! ### Counterexample to literal Theorem 1.2(ii) and branch non-vacuity witnesses -/

/-- **Counterexample to the literal statement of Theorem 1.2(ii) (`\label{th:1}`,
`arXiv:2105.15127`, Section 1)**: At $A = 3$, the identities
$x_{102}(3) - 3 x_{101}(3) + x_{100}(3) = 0$ and $x_5(3) - 3 x_4(3) + x_3(3) = 0$ yield a
genuine `IsPaperSolution` with $(C_1, \dots, C_6) = (1, -3, 1, -1, 3, -1)$,
$(n_1, \dots, n_6) = (102, 101, 100, 5, 4, 3)$, and reduced form
$(A_1, \dots, A_6) = (1, -3, 1, 1, -3, 1)$, $(m_1, \dots, m_6) = (102, 101, 100, 5, 4, 3)$ at
$X = 3$ ($3 \le A \le 308 X$). It satisfies neither the sporadic bounds of Theorem 1.2(i) nor
either of the two parametric families (`IsParametricFiveTerm`, `IsParametricSixTerm`) listed in
Theorem 1.2(ii), and its tail indices $(m_4, m_5, m_6) = (5, 4, 3)$ are nonzero, because it lies
in the omitted 3-term parametric family `IsParametricThreeTerm`. -/
theorem theorem_1_2_counterexample :
    let A : ℤ := 3
    let C₁ : ℤ := 1; let C₂ : ℤ := -3; let C₃ : ℤ := 1
    let C₄ : ℤ := -1; let C₅ : ℤ := 3; let C₆ : ℤ := -1
    let n₁ : ℕ := 102; let n₂ : ℕ := 101; let n₃ : ℕ := 100
    let n₄ : ℕ := 5; let n₅ : ℕ := 4; let n₆ : ℕ := 3
    let A₁ : ℤ := 1; let A₂ : ℤ := -3; let A₃ : ℤ := 1
    let A₄ : ℤ := 1; let A₅ : ℤ := -3; let A₆ : ℤ := 1
    let m₁ : ℕ := 102; let m₂ : ℕ := 101; let m₃ : ℕ := 100
    let m₄ : ℕ := 5; let m₅ : ℕ := 4; let m₆ : ℕ := 3
    let X : ℤ := coeffBound C₁ C₂ C₃ C₄ C₅ C₆
    3 ≤ A ∧ A ≤ 308 * X ∧ C₁ * C₂ * C₃ * C₄ ≠ 0 ∧
      IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆ ∧
      IsReducedSixTermEq A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆
        A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆ ∧
      IsSortedSixTermEq A A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆ ∧
      ¬ IsSporadicSolution X m₁ m₂ m₃ m₄ m₅ m₆ ∧
      ¬ IsParametricFiveTerm A A₁ A₂ A₃ A₄ A₅ X m₁ m₂ m₃ m₄ m₅ m₆ ∧
      ¬ IsParametricSixTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ ∧
      ¬ (m₄ = 0 ∧ m₅ = 0 ∧ m₆ = 0) := by
  dsimp only
  have hX : coeffBound 1 (-3) 1 (-1) 3 (-1) = 3 := by simp [coeffBound_def]
  have hrec1 :
      balancingLikeSeq 3 102 - 3 * balancingLikeSeq 3 101 + balancingLikeSeq 3 100 = 0 := by
    have h := balancingLikeSeq_add_two 3 100
    linarith
  have hrec2 : balancingLikeSeq 3 5 - 3 * balancingLikeSeq 3 4 + balancingLikeSeq 3 3 = 0 := by
    have h := balancingLikeSeq_add_two 3 3
    linarith
  have hx102_pos : 0 < balancingLikeSeq 3 102 := balancingLikeSeq_pos (by omega) (by omega)
  have hx5_pos : 0 < balancingLikeSeq 3 5 := balancingLikeSeq_pos (by omega) (by omega)
  have hsort : IsSortedSixTermEq 3 1 (-3) 1 1 (-3) 1 102 101 100 5 4 3 := by
    simp only [isSortedSixTermEq_iff]
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
    linarith
  have hred : IsReducedSixTermEq 3 1 (-3) 1 (-1) 3 (-1) 102 101 100 5 4 3
      1 (-3) 1 1 (-3) 1 102 101 100 5 4 3 := by
    refine ⟨hsort, by omega, by rw [hX]; norm_num, by rw [hX]; norm_num, by rw [hX]; norm_num,
      by rw [hX]; norm_num, by rw [hX]; norm_num, by rw [hX]; norm_num,
      by omega, by omega, by omega, by omega, by omega,
      by simp, by simp, by simp, by simp, by simp, ?_⟩
    intro n _
    rw [netCoeff_def]
    split_ifs <;> omega
  have hψ_gt2 : (2 : ℝ) < minBalancingRoot := two_lt_minBalancingRoot
  have hlogψ_pos : 0 < Real.log minBalancingRoot := log_minBalancingRoot_pos
  have h2_pow100 : (99660000000 : ℝ) * 3 ^ 10 < minBalancingRoot ^ 100 := by
    have h1 : (99660000000 : ℝ) * 3 ^ 10 < 2 ^ 100 := by norm_num
    have h2 : (2 : ℝ) ^ 100 < minBalancingRoot ^ 100 :=
      pow_lt_pow_left₀ hψ_gt2 (by norm_num) (by norm_num)
    linarith
  have h2_pow99 : (8305000000 : ℝ) * 3 ^ 9 < minBalancingRoot ^ 99 := by
    have h1 : (8305000000 : ℝ) * 3 ^ 9 < 2 ^ 99 := by norm_num
    have h2 : (2 : ℝ) ^ 99 < minBalancingRoot ^ 99 :=
      pow_lt_pow_left₀ hψ_gt2 (by norm_num) (by norm_num)
    linarith
  refine ⟨by omega, by rw [hX]; omega, by omega, ?_, hred, hsort, ?_, ?_, ?_, by omega⟩
  · refine ⟨by omega, by omega, by omega, by omega, by linarith, by linarith⟩
  · rintro ⟨_, _, _, _, _, _, _, _, _, _, _, hm1⟩
    rw [hX] at hm1
    have hlog : Real.log ((99660000000 : ℝ) * ((3 : ℤ) : ℝ) ^ 10) <
        Real.log (minBalancingRoot ^ 100) :=
      Real.log_lt_log (by positivity) (by push_cast; exact h2_pow100)
    rw [Real.log_pow] at hlog
    have hdiv : Real.log ((99660000000 : ℝ) * ((3 : ℤ) : ℝ) ^ 10) / Real.log minBalancingRoot <
        (100 : ℕ) := by
      rw [div_lt_iff₀ hlogψ_pos]
      simpa [mul_comm] using hlog
    linarith
  · rintro ⟨_, h6, _⟩
    omega
  · rintro ⟨_, i, j, k, l, m, _, _, _, _, hm1, _, _, _, _, hm_bound, _⟩
    have hm_eq : m = 99 := by omega
    rw [hX, hm_eq] at hm_bound
    have hlog : Real.log ((8305000000 : ℝ) * ((3 : ℤ) : ℝ) ^ 9) <
        Real.log (minBalancingRoot ^ 99) :=
      Real.log_lt_log (by positivity) (by push_cast; exact h2_pow99)
    rw [Real.log_pow] at hlog
    have hdiv : Real.log ((8305000000 : ℝ) * ((3 : ℤ) : ℝ) ^ 9) / Real.log minBalancingRoot <
        (99 : ℕ) := by
      rw [div_lt_iff₀ hlogψ_pos]
      simpa [mul_comm] using hlog
    linarith

/-- Intended-domain non-vacuity witnesses at $A = 3$ for all five classification branches of
`classify_sortedSixTermEq`:
1. Strictly sporadic witness `(1, -2, -2, 0, 0, 0)` on `(3, 2, 1, 0, 0, 0)` arising via
   `IsReducedSixTermEq` from `IsPaperSolution 3 2 (-1) (-1) 1 1 1 3 2 1 3 2 1` (and outside all
   four parametric families).
2. 3-term parametric witness `(1, -3, 1, 1, -3, 1)` on `(102, 101, 100, 5, 4, 3)` at $X = 3$.
3. 4-term parametric witness `(1, -2, -2, 1, 1, -7)` on `(103, 102, 101, 100, 4, 2)` at $X = 4$.
4. 5-term parametric witness `(1, -3, 2, -3, 1, 0)` on `(104, 103, 102, 101, 100, 0)` at $X = 2$.
5. 6-term parametric witness `(1, -3, 3, -5, -1, 1)` on `(105, 104, 103, 102, 101, 100)` at $X = 3$.
-/
theorem classify_branches_nonvacuous :
    (3 ≤ (3 : ℤ) ∧ (2 : ℤ) * (-1) * (-1) * 1 ≠ 0 ∧
      IsPaperSolution 3 2 (-1) (-1) 1 1 1 3 2 1 3 2 1 ∧
      IsReducedSixTermEq 3 2 (-1) (-1) 1 1 1 3 2 1 3 2 1 1 (-2) (-2) 0 0 0 3 2 1 0 0 0 ∧
      IsSortedSixTermEq 3 1 (-2) (-2) 0 0 0 3 2 1 0 0 0 ∧
      IsSporadicSolution (coeffBound 2 (-1) (-1) 1 1 1) 3 2 1 0 0 0 ∧
      ¬ IsParametricThreeTerm 3 1 (-2) (-2) 0 0 0 (coeffBound 2 (-1) (-1) 1 1 1) 3 2 1 0 0 0 ∧
      ¬ IsParametricFourTerm 3 1 (-2) (-2) 0 0 0 (coeffBound 2 (-1) (-1) 1 1 1) 3 2 1 0 0 0 ∧
      ¬ IsParametricFiveTerm 3 1 (-2) (-2) 0 0 (coeffBound 2 (-1) (-1) 1 1 1) 3 2 1 0 0 0 ∧
      ¬ IsParametricSixTerm 3 1 (-2) (-2) 0 0 0 (coeffBound 2 (-1) (-1) 1 1 1) 3 2 1 0 0 0) ∧
    (3 ≤ (3 : ℤ) ∧ 1 ≤ (3 : ℤ) ∧
      IsSortedSixTermEq 3 1 (-3) 1 1 (-3) 1 102 101 100 5 4 3 ∧
      IsParametricThreeTerm 3 1 (-3) 1 1 (-3) 1 3 102 101 100 5 4 3) ∧
    (3 ≤ (3 : ℤ) ∧ 1 ≤ (4 : ℤ) ∧
      IsSortedSixTermEq 3 1 (-2) (-2) 1 1 (-7) 103 102 101 100 4 2 ∧
      IsParametricFourTerm 3 1 (-2) (-2) 1 1 (-7) 4 103 102 101 100 4 2) ∧
    (3 ≤ (3 : ℤ) ∧ 1 ≤ (2 : ℤ) ∧
      IsSortedSixTermEq 3 1 (-3) 2 (-3) 1 0 104 103 102 101 100 0 ∧
      IsParametricFiveTerm 3 1 (-3) 2 (-3) 1 2 104 103 102 101 100 0) ∧
    (3 ≤ (3 : ℤ) ∧ 1 ≤ (3 : ℤ) ∧
      IsSortedSixTermEq 3 1 (-3) 3 (-5) (-1) 1 105 104 103 102 101 100 ∧
      IsParametricSixTerm 3 1 (-3) 3 (-5) (-1) 1 3 105 104 103 102 101 100) := by
  have hγ_sq : balancingRoot 3 ^ 2 - 3 * balancingRoot 3 + 1 = 0 := by
    simpa using balancingRoot_sq_sub (A := 3) (by omega)
  have hγ_pos : 0 < balancingRoot 3 := balancingRoot_pos (by omega)
  have hγ_lt3 : balancingRoot 3 < 3 := by
    simpa using balancingRoot_lt_cast (A := 3) (by omega)
  have hspor_poly_ne : balancingRoot 3 ^ 2 - 2 * balancingRoot 3 - 2 ≠ 0 := by linarith
  have hspor_poly3_ne :
      balancingRoot 3 ^ 3 - 2 * balancingRoot 3 ^ 2 - 2 * balancingRoot 3 ≠ 0 := by
    have hfac :
        balancingRoot 3 ^ 3 - 2 * balancingRoot 3 ^ 2 - 2 * balancingRoot 3 =
          balancingRoot 3 * (balancingRoot 3 ^ 2 - 2 * balancingRoot 3 - 2) := by ring
    rw [hfac]
    exact mul_ne_zero hγ_pos.ne' hspor_poly_ne
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Branch 1: strictly sporadic witness
    obtain ⟨hA3, hC, hsol⟩ := isPaperSolution_nondegenerate_witness
    have hX2 : coeffBound 2 (-1) (-1) 1 1 1 = 2 := by simp [coeffBound_def]
    have hsort : IsSortedSixTermEq 3 1 (-2) (-2) 0 0 0 3 2 1 0 0 0 := by
      simp [isSortedSixTermEq_iff, balancingLikeSeq_one]
    have hred : IsReducedSixTermEq 3 2 (-1) (-1) 1 1 1 3 2 1 3 2 1
        1 (-2) (-2) 0 0 0 3 2 1 0 0 0 := by
      refine ⟨hsort, by omega, by rw [hX2]; norm_num, by rw [hX2]; norm_num, by rw [hX2]; norm_num,
        by rw [hX2]; norm_num, by rw [hX2]; norm_num, by rw [hX2]; norm_num,
        by omega, by omega, by omega, by omega, by omega,
        by simp, by simp, by simp, by simp, by simp, ?_⟩
      intro n _
      rw [netCoeff_def]
      split_ifs <;> omega
    refine ⟨hA3, hC, hsol, hred, hsort, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hX2]
      refine ⟨by omega, by omega, by omega, by omega, by omega, by omega,
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num)⟩
    · rintro ⟨_, _, i, j, hi, hj, _, _, hpoly⟩
      have hi1 : i = 1 := by omega
      have hj2 : j = 2 := by omega
      subst hi1; subst hj2
      push_cast at hpoly
      apply hspor_poly_ne
      linarith
    · rintro ⟨_, _, i, j, k, hi, hj, hk, _, _, _, hpoly⟩
      have hi1 : i = 1 := by omega
      have hj2 : j = 2 := by omega
      have hk3 : k = 3 := by omega
      subst hi1; subst hj2; subst hk3
      push_cast at hpoly
      apply hspor_poly3_ne
      linarith
    · rintro ⟨_, _, i, j, k, l, hi, hj, hk, hl, _, _, _, _, hpoly⟩
      have hj1 : j = 1 := by omega
      have hk2 : k = 2 := by omega
      have hl3 : l = 3 := by omega
      subst hj1; subst hk2; subst hl3
      push_cast at hpoly
      apply hspor_poly3_ne
      linarith
    · rintro ⟨_, i, j, k, l, m, hi, hj, hk, hl, hm, _, _, _, _, _, hpoly⟩
      have hk1 : k = 1 := by omega
      have hl2 : l = 2 := by omega
      have hm3 : m = 3 := by omega
      subst hk1; subst hl2; subst hm3
      push_cast at hpoly
      apply hspor_poly3_ne
      linarith
  · -- Branch 2: 3-term parametric witness
    have hrec1 :
        balancingLikeSeq 3 102 - 3 * balancingLikeSeq 3 101 + balancingLikeSeq 3 100 = 0 := by
      have h := balancingLikeSeq_add_two 3 100; linarith
    have hrec2 : balancingLikeSeq 3 5 - 3 * balancingLikeSeq 3 4 + balancingLikeSeq 3 3 = 0 := by
      have h := balancingLikeSeq_add_two 3 3; linarith
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [isSortedSixTermEq_iff]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by linarith⟩
    · refine ⟨by omega, by linarith, 1, 2, by omega, by omega, ?_, ?_, ?_⟩
      · have hlog : ((1 : ℕ) : ℝ) ≤
            Real.log ((16 * ((3 : ℤ) : ℝ)) ^ 2) / Real.log minBalancingRoot :=
          natCast_le_log_div_of_three_pow_le (by norm_num)
        rw [Real.log_pow] at hlog
        simpa using hlog
      · exact natCast_le_log_div_of_three_pow_le (by norm_num)
      · push_cast; linarith
  · -- Branch 3: 4-term parametric witness
    have hrec1 :
        balancingLikeSeq 3 103 - 3 * balancingLikeSeq 3 102 + balancingLikeSeq 3 101 = 0 := by
      have h := balancingLikeSeq_add_two 3 101; linarith
    have hrec2 :
        balancingLikeSeq 3 102 - 3 * balancingLikeSeq 3 101 + balancingLikeSeq 3 100 = 0 := by
      have h := balancingLikeSeq_add_two 3 100; linarith
    have htail : balancingLikeSeq 3 4 - 7 * balancingLikeSeq 3 2 = 0 := by
      have h1 : balancingLikeSeq 3 1 = 1 := balancingLikeSeq_one 3
      have h2 : balancingLikeSeq 3 2 = 3 := balancingLikeSeq_two 3
      have h3 : balancingLikeSeq 3 3 = 3 * balancingLikeSeq 3 2 - balancingLikeSeq 3 1 :=
        balancingLikeSeq_add_two 3 1
      have h4 : balancingLikeSeq 3 4 = 3 * balancingLikeSeq 3 3 - balancingLikeSeq 3 2 :=
        balancingLikeSeq_add_two 3 2
      omega
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [isSortedSixTermEq_iff]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by linarith⟩
    · refine ⟨by omega, by linarith, 1, 2, 3, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
      · have hlog : ((1 : ℕ) : ℝ) ≤
            Real.log ((12 * ((4 : ℤ) : ℝ)) ^ 2) / Real.log minBalancingRoot :=
          natCast_le_log_div_of_three_pow_le (by norm_num)
        rw [Real.log_pow] at hlog
        simpa using hlog
      · exact natCast_le_log_div_of_three_pow_le (by norm_num)
      · exact natCast_le_log_div_of_three_pow_le (by norm_num)
      · push_cast
        linear_combination (balancingRoot 3 + 1) * hγ_sq
  · -- Branch 4: 5-term parametric witness
    have hrec1 :
        balancingLikeSeq 3 104 - 3 * balancingLikeSeq 3 103 + balancingLikeSeq 3 102 = 0 := by
      have h := balancingLikeSeq_add_two 3 102; linarith
    have hrec2 :
        balancingLikeSeq 3 102 - 3 * balancingLikeSeq 3 101 + balancingLikeSeq 3 100 = 0 := by
      have h := balancingLikeSeq_add_two 3 100; linarith
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [isSortedSixTermEq_iff]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by linarith⟩
    · refine ⟨by omega, rfl, 1, 2, 3, 4, by omega, by omega, by omega, by omega,
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num), ?_⟩
      push_cast
      linear_combination (balancingRoot 3 ^ 2 + 1) * hγ_sq
  · -- Branch 5: 6-term parametric witness
    have hrec1 :
        balancingLikeSeq 3 105 - 3 * balancingLikeSeq 3 104 + balancingLikeSeq 3 103 = 0 := by
      have h := balancingLikeSeq_add_two 3 103; linarith
    have hrec2 :
        balancingLikeSeq 3 103 - 3 * balancingLikeSeq 3 102 + balancingLikeSeq 3 101 = 0 := by
      have h := balancingLikeSeq_add_two 3 101; linarith
    have hrec3 :
        balancingLikeSeq 3 102 - 3 * balancingLikeSeq 3 101 + balancingLikeSeq 3 100 = 0 := by
      have h := balancingLikeSeq_add_two 3 100; linarith
    refine ⟨by omega, by omega, ?_, ?_⟩
    · simp only [isSortedSixTermEq_iff]
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by linarith⟩
    · refine ⟨by omega, 1, 2, 3, 4, 5, by omega, by omega, by omega, by omega, by omega,
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num),
        natCast_le_log_div_of_three_pow_le (by norm_num), ?_⟩
      push_cast
      linear_combination (balancingRoot 3 ^ 3 + 2 * balancingRoot 3 + 1) * hγ_sq

/-- **Repaired Theorem 1.2 (`\label{th:1}`, `arXiv:2105.15127`, Section 1)**: For any integer
$A \ge 3$ and any solution of Equation `\label{eq2}` with $C_1 C_2 C_3 C_4 \ne 0$, we have
$A < 308 X$ and the faithfully reduced equation (`IsReducedSixTermEq`) belongs to the sporadic
family or one of the four parametric families (`IsParametricThreeTerm`, `IsParametricFourTerm`,
`IsParametricFiveTerm` with $m_6 = 0$, or `IsParametricSixTerm`). -/
theorem main_theorem_repaired {A C₁ C₂ C₃ C₄ C₅ C₆ : ℤ} (hA : 3 ≤ A)
    (hC : C₁ * C₂ * C₃ * C₄ ≠ 0) {n₁ n₂ n₃ n₄ n₅ n₆ : ℕ}
    (hsol : IsPaperSolution A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆) :
    let X := coeffBound C₁ C₂ C₃ C₄ C₅ C₆
    A < 308 * X ∧
      ∃ (A₁ A₂ A₃ A₄ A₅ A₆ : ℤ) (m₁ m₂ m₃ m₄ m₅ m₆ : ℕ),
        IsReducedSixTermEq A C₁ C₂ C₃ C₄ C₅ C₆ n₁ n₂ n₃ n₄ n₅ n₆
          A₁ A₂ A₃ A₄ A₅ A₆ m₁ m₂ m₃ m₄ m₅ m₆ ∧
          (IsSporadicSolution X m₁ m₂ m₃ m₄ m₅ m₆ ∨
            IsParametricThreeTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ ∨
            IsParametricFourTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆ ∨
            IsParametricFiveTerm A A₁ A₂ A₃ A₄ A₅ X m₁ m₂ m₃ m₄ m₅ m₆ ∨
            IsParametricSixTerm A A₁ A₂ A₃ A₄ A₅ A₆ X m₁ m₂ m₃ m₄ m₅ m₆) := by
  dsimp only
  have hC₁ : C₁ ≠ 0 := by intro h; simp [h] at hC
  have hX : 1 ≤ coeffBound C₁ C₂ C₃ C₄ C₅ C₆ :=
    one_le_coeffBound_of_ne_zero hC₁ C₂ C₃ C₄ C₅ C₆
  refine ⟨coeff_bound_of_paperSolution hA hC hsol, ?_⟩
  obtain ⟨A₁, A₂, A₃, A₄, A₅, A₆, m₁, m₂, m₃, m₄, m₅, m₆, hred⟩ :=
    exists_sortedSixTermEq_of_paperSolution hA hC hsol
  obtain ⟨hsort, _, hc1, hc2, hc3, hc4, hc5, hc6, _, _, _, _, hm6_iff, _⟩ := id hred
  exact ⟨A₁, A₂, A₃, A₄, A₅, A₆, m₁, m₂, m₃, m₄, m₅, m₆, hred,
    classify_sortedSixTermEq hA hX hsort hc1 hc2 hc3 hc4 hc5 hc6 hm6_iff.mpr⟩

end Papers.arxiv_2105_15127
