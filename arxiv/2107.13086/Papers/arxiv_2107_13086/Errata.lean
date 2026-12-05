module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Martin Lind,
"A sharp estimate of the discrepancy of a certain numerical sequence",
arXiv:2107.13086v1, https://arxiv.org/abs/2107.13086.
Original paper copyright (c) 2021 Martin Lind, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2107_13086.BlockDiscrepancy

/-!
# Exact Full-Block Star Discrepancy Identities and Statement Discrepancies

This module records exact evaluations, strict inequalities, and concrete counterexamples clarifying
the full-block star discrepancy formulas in Martin Lind, *"A sharp estimate of the discrepancy of a
certain numerical sequence"* (`arXiv:2107.13086v1`, <https://arxiv.org/abs/2107.13086>).

For every integer $N \ge 2$, the $(N - 1)$-term interior grid $\xi = \{j / N\}_{j=1}^{N-1}$
(`uniformInteriorBlock N`) satisfies $D_{N-1}^*(\xi) = 1 / N < 1 / (N - 1)$, and for every prime
$p$, the prime-inverse block $E_p = \{\overline{j} / p\}_{j=1}^{p-1}$ (`primeInvBlock p`) satisfies
$D_{p-1}^*(E_p) = 1 / p$ and $(p - 1) D_{p-1}^*(E_p) = (p - 1) / p < 1$.

## Main declarations

* `Papers.arxiv_2107_13086.finStarDiscrepancy_uniformInteriorBlock_two`,
  `Papers.arxiv_2107_13086.finStarDiscrepancy_uniformInteriorBlock_two_ne`:
  exact value $D_1^*(\{1/2\}) = 1/2$ and concrete counterexample at $N = 2$ showing
  $D_{2-1}^*(\{j/2\}_{j=1}^{2-1}) \ne 1 / (2 - 1)$.
* `Papers.arxiv_2107_13086.finStarDiscrepancy_uniformInteriorBlock_three`,
  `Papers.arxiv_2107_13086.finStarDiscrepancy_uniformInteriorBlock_three_ne`:
  exact value $D_2^*(\{1/3, 2/3\}) = 1/3$ and concrete odd-prime counterexample at $N = 3$ showing
  $D_{3-1}^*(\{j/3\}_{j=1}^{3-1}) \ne 1 / (3 - 1)$.
* `Papers.arxiv_2107_13086.finStarDiscrepancy_uniformInteriorBlock_lt_inv_pred`,
  `Papers.arxiv_2107_13086.finStarDiscrepancy_uniformInteriorBlock_ne_inv_pred`:
  strict inequality $D_{N-1}^*(\{j/N\}_{j=1}^{N-1}) < 1 / (N - 1)$ and non-equality for all
  $N \ge 2$.
* `Papers.arxiv_2107_13086.finStarDiscrepancy_primeInvBlock_length`,
  `Papers.arxiv_2107_13086.mul_finStarDiscrepancy_primeInvBlock_lt_one`,
  `Papers.arxiv_2107_13086.mul_finStarDiscrepancy_primeInvBlock_ne_one`,
  `Papers.arxiv_2107_13086.mul_finStarDiscrepancy_primeInvBlock_two_ne_one`,
  `Papers.arxiv_2107_13086.mul_finStarDiscrepancy_primeInvBlock_three_ne_one`:
  exact identity $D_{p-1}^*(E_p) = 1 / p$, strict inequality $(p - 1) D_{p-1}^*(E_p) < 1$, and
  universal and concrete ($p = 2, 3$) refutations of $(p - 1) D_{p-1}^*(E_p) = 1$.

## Source correspondence

* `main.tex` (`arXiv:2107.13086v1`), Section 2, lines 165–169,
  Equation `(6)` (`\label{minimalDisc}`):
  `finStarDiscrepancy_uniformInteriorBlock_two`,
  `finStarDiscrepancy_uniformInteriorBlock_two_ne`,
  `finStarDiscrepancy_uniformInteriorBlock_three`,
  `finStarDiscrepancy_uniformInteriorBlock_three_ne`,
  `finStarDiscrepancy_uniformInteriorBlock_lt_inv_pred`,
  `finStarDiscrepancy_uniformInteriorBlock_ne_inv_pred`.
* `main.tex` (`arXiv:2107.13086v1`), Section 4, line 319:
  `finStarDiscrepancy_primeInvBlock_length`,
  `mul_finStarDiscrepancy_primeInvBlock_lt_one`,
  `mul_finStarDiscrepancy_primeInvBlock_ne_one`,
  `mul_finStarDiscrepancy_primeInvBlock_two_ne_one`,
  `mul_finStarDiscrepancy_primeInvBlock_three_ne_one`.

## Formalization notes

* In `arXiv:2107.13086v1`, Section 2, lines 165–169 (Equation `(6)`, `\label{minimalDisc}`), the
  star discrepancy of $\xi = \{j / N\}_{j=1}^{N-1}$ is stated as $D_{N-1}^*(\xi) = 1 / (N - 1)$,
  and Section 4, line 319 applies this to the prime-inverse block $E_{p_j}$ to write
  $(p_j - 1) D_{p_j - 1}^*(E_{p_j}) = 1$. For every integer $N \ge 2$, the exact star discrepancy
  is $D_{N-1}^*(\xi) = 1 / N < 1 / (N - 1)$ (`finStarDiscrepancy_uniformInteriorBlock`,
  `finStarDiscrepancy_uniformInteriorBlock_lt_inv_pred`), and for every prime $p$,
  $D_{p-1}^*(E_p) = 1 / p$ (`finStarDiscrepancy_primeInvBlock_length`) and
  $(p - 1) D_{p-1}^*(E_p) = (p - 1) / p < 1$ (`mul_finStarDiscrepancy_primeInvBlock_eq`,
  `mul_finStarDiscrepancy_primeInvBlock_lt_one`). Because $(p_j - 1) D_{p_j - 1}^*(E_{p_j}) \le 1$
  still holds (`mul_finStarDiscrepancy_primeInvBlock_le_one`), the upper-bound proof in Section 4
  is unaffected.
-/

public section

namespace Papers.arxiv_2107_13086

/-! ### 1. Concrete Counterexamples for `uniformInteriorBlock` ($N = 2$ and $N = 3$) -/

/-- The $1$-element uniform interior block $\{1/2\}$ for $N = 2$ has exact star discrepancy
$1 / 2$. -/
theorem finStarDiscrepancy_uniformInteriorBlock_two :
    finStarDiscrepancy (uniformInteriorBlock 2) 1 = 1 / 2 := by
  have h := finStarDiscrepancy_uniformInteriorBlock (N := 2) le_rfl
  norm_num at h ⊢
  exact h

/-- Counterexample at $N = 2$ to the equality $D_{N-1}^*(\{j/N\}_{j=1}^{N-1}) = 1 / (N - 1)$:
the left-hand side equals $1 / 2$, whereas the right-hand side equals $1$. -/
theorem finStarDiscrepancy_uniformInteriorBlock_two_ne :
    finStarDiscrepancy (uniformInteriorBlock 2) (2 - 1) ≠ 1 / ((2 : ℝ) - 1) := by
  rw [show (2 : ℕ) - 1 = 1 from rfl, finStarDiscrepancy_uniformInteriorBlock_two]
  norm_num

/-- The $2$-element uniform interior block $\{1/3, 2/3\}$ for $N = 3$ has exact star discrepancy
$1 / 3$. -/
theorem finStarDiscrepancy_uniformInteriorBlock_three :
    finStarDiscrepancy (uniformInteriorBlock 3) 2 = 1 / 3 := by
  have h := finStarDiscrepancy_uniformInteriorBlock (N := 3) (by omega)
  norm_num at h ⊢
  exact h

/-- Counterexample at $N = 3$ to the equality $D_{N-1}^*(\{j/N\}_{j=1}^{N-1}) = 1 / (N - 1)$:
the left-hand side equals $1 / 3$, whereas the right-hand side equals $1 / 2$. -/
theorem finStarDiscrepancy_uniformInteriorBlock_three_ne :
    finStarDiscrepancy (uniformInteriorBlock 3) (3 - 1) ≠ 1 / ((3 : ℝ) - 1) := by
  rw [show (3 : ℕ) - 1 = 2 from rfl, finStarDiscrepancy_uniformInteriorBlock_three]
  norm_num

/-! ### 2. Strict Inequality and General Refutation for `uniformInteriorBlock` ($N \ge 2$) -/

/-- Strict upper bound $D_{N-1}^*(\{j/N\}_{j=1}^{N-1}) < 1 / (N - 1)$ for every integer
$N \ge 2$. -/
theorem finStarDiscrepancy_uniformInteriorBlock_lt_inv_pred {N : ℕ} (hN : 2 ≤ N) :
    finStarDiscrepancy (uniformInteriorBlock N) (N - 1) < 1 / ((N : ℝ) - 1) := by
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [finStarDiscrepancy_uniformInteriorBlock hN]
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- For every integer $N \ge 2$, the star discrepancy $D_{N-1}^*(\{j/N\}_{j=1}^{N-1})$ is
distinct from $1 / (N - 1)$. -/
theorem finStarDiscrepancy_uniformInteriorBlock_ne_inv_pred {N : ℕ} (hN : 2 ≤ N) :
    finStarDiscrepancy (uniformInteriorBlock N) (N - 1) ≠ 1 / ((N : ℝ) - 1) :=
  (finStarDiscrepancy_uniformInteriorBlock_lt_inv_pred hN).ne

/-! ### 3. Prime-Inverse Block $E_p$ Full-Length Discrepancy and Strict Bound $< 1$ -/

/-- Exact full-block star discrepancy $D_{p-1}^*(E_p) = 1 / p$ of the prime-inverse block
$E_p = \{\overline{j} / p\}_{j=1}^{p-1}$ for every prime $p$. -/
theorem finStarDiscrepancy_primeInvBlock_length {p : ℕ} (hp : p.Prime) :
    finStarDiscrepancy (primeInvBlock p) (p - 1) = 1 / (p : ℝ) := by
  have hperm := finStarDiscrepancy_perm_length (primeInvBlock_perm_uniformInteriorBlock hp)
  rw [length_primeInvBlock, length_uniformInteriorBlock] at hperm
  rw [hperm, finStarDiscrepancy_uniformInteriorBlock hp.two_le]

/-- Strict inequality $(p - 1) D_{p-1}^*(E_p) < 1$ for the prime-inverse block $E_p$ at every
prime $p$. -/
theorem mul_finStarDiscrepancy_primeInvBlock_lt_one {p : ℕ} (hp : p.Prime) :
    ((p - 1 : ℕ) : ℝ) * finStarDiscrepancy (primeInvBlock p) (p - 1) < 1 := by
  rw [mul_finStarDiscrepancy_primeInvBlock_eq hp]
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  exact (div_lt_one hp_pos).mpr (by linarith)

/-- For every prime $p$, the unnormalized full-block star discrepancy $(p - 1) D_{p-1}^*(E_p)$ is
distinct from $1$. -/
theorem mul_finStarDiscrepancy_primeInvBlock_ne_one {p : ℕ} (hp : p.Prime) :
    ((p - 1 : ℕ) : ℝ) * finStarDiscrepancy (primeInvBlock p) (p - 1) ≠ 1 :=
  (mul_finStarDiscrepancy_primeInvBlock_lt_one hp).ne

/-- Concrete prime counterexample at $p = 2$ showing $(2 - 1) D_{2-1}^*(E_2) \ne 1$. -/
theorem mul_finStarDiscrepancy_primeInvBlock_two_ne_one :
    ((2 - 1 : ℕ) : ℝ) * finStarDiscrepancy (primeInvBlock 2) (2 - 1) ≠ 1 :=
  mul_finStarDiscrepancy_primeInvBlock_ne_one Nat.prime_two

/-- Concrete odd-prime counterexample at $p = 3$ showing $(3 - 1) D_{3-1}^*(E_3) \ne 1$. -/
theorem mul_finStarDiscrepancy_primeInvBlock_three_ne_one :
    ((3 - 1 : ℕ) : ℝ) * finStarDiscrepancy (primeInvBlock 3) (3 - 1) ≠ 1 :=
  mul_finStarDiscrepancy_primeInvBlock_ne_one Nat.prime_three

end Papers.arxiv_2107_13086
