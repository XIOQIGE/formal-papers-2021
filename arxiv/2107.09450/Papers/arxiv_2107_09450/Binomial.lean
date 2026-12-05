module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Teeradej Kittipassorn and Boonpipop Sirirojrattana, "Monochromatic Edges in Complete Multipartite
Hypergraphs", arXiv:2107.09450v1 (2021-07-20), https://arxiv.org/abs/2107.09450. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Optimization.Combinatorial.Equipartition
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binomial Convexity Inequalities for Multipartite Hypergraph Colorings

Discrete convexity inequalities and extremal characterizations for sums of binomial coefficients,
used to analyze monochromatic edges in colorings of complete multipartite uniform hypergraphs.

## Main declarations

- `choose_lt_choose_of_lt`: strict monotonicity of $n \mapsto \binom{n}{r}$ for $1 \le r \le b$ and
  $a < b$.
- `choose_add_choose_le`, `choose_add_choose_lt`, `choose_add_choose_eq_iff`,
  `choose_add_choose_eq_iff_pos`, `choose_add_choose_le_of_bounds`,
  `choose_add_choose_lt_of_bounds`, `prop4_equality_counterexample_r_one`: two-term discrete
  convexity of binomial coefficients, full equality characterizations, unsorted forms, and sharpness
  at $r = 1$.
- `sum_choose_le_of_isBalancedOn`, `sum_choose_eq_of_isBalancedOn_iff`, `isMin_sum_choose_iff`,
  `card_mul_choose_le_sum_choose`, `card_mul_choose_eq_sum_choose_iff`,
  `prop5_counterexample_r_zero`, `prop5_counterexample_r_one`: minimization of
  $\sum_{i \in s} \binom{x_i}{r}$ at fixed sum via `Optimization.IsBalancedOn` tuples,
  divisible-sum specialization, and sharpness at $r \in \{0, 1\}$.
- `AtMostOneNonzero`, `atMostOneNonzero_def`, `atMostOneNonzero_iff`, `sum_choose_le_choose_sum`,
  `sum_choose_eq_choose_sum_iff`, `isMax_sum_choose_iff`, `prop6_counterexample_r_zero`,
  `prop6_counterexample_r_one`: maximization of $\sum_{i \in s} \binom{x_i}{r}$ at fixed sum via
  concentrated tuples and sharpness at $r \in \{0, 1\}$.
- `two_mul_choose_three_sub_eq_int`: exact integer identity relating
  $\binom{n}{3} - \binom{t}{3} - \binom{n - t}{3}$ to $t (n - t) (n - 2)$.

## Source correspondence

Formalizes Section "Properties of binomial coefficients" of Teeradej Kittipassorn and Boonpipop
Sirirojrattana, *Monochromatic Edges in Complete Multipartite Hypergraphs*, `arXiv:2107.09450v1`
(`main.tex`, lines 170–186):
- Proposition 4 (line 172): `choose_add_choose_le`, `choose_add_choose_eq_iff`,
  `choose_add_choose_lt`, `choose_add_choose_eq_iff_pos`, `choose_add_choose_le_of_bounds`,
  `choose_add_choose_lt_of_bounds`.
- Proposition 5 (line 177): `sum_choose_le_of_isBalancedOn`, `sum_choose_eq_of_isBalancedOn_iff`,
  `isMin_sum_choose_iff`, `card_mul_choose_le_sum_choose`, `card_mul_choose_eq_sum_choose_iff`
  (over `Optimization.IsBalancedOn` from `PaperLib.Optimization.Combinatorial.Equipartition`).
- Proposition 6 (line 181): `AtMostOneNonzero`, `sum_choose_le_choose_sum`,
  `sum_choose_eq_choose_sum_iff`, `isMax_sum_choose_iff`.

## Formalization Notes

1. In Proposition 4 (`main.tex` line 172), the paper states that equality in
   $\binom{a}{r} + \binom{b}{r} \le \binom{c}{r} + \binom{d}{r}$ holds for any positive integer $r$
   if and only if $(a = c \land b = d)$ or $d < r$. At $r = 1$, $\binom{n}{1} = n$, so equality
   holds whenever $a + b = c + d$; `prop4_equality_counterexample_r_one` witnesses this at
   $(a, b, c, d, r) = (1, 1, 0, 2, 1)$. The paper's characterization holds for $r \ge 2$
   (`choose_add_choose_eq_iff`), and `choose_add_choose_eq_iff_pos` records the complete $r \ge 1$
   characterization.
2. In Propositions 5 and 6 (`main.tex` lines 177 and 181), the paper states the "if and only if"
   extremal characterizations for any non-negative integer $r$. For $r \in \{0, 1\}$,
   $\sum_{i \in s} \binom{x_i}{r}$ is constant across all tuples with fixed sum, so every tuple is
   both minimizing and maximizing; `prop5_counterexample_r_zero`, `prop5_counterexample_r_one`,
   `prop6_counterexample_r_zero`, and `prop6_counterexample_r_one` witness this on `Fin 2`. The
   stated characterizations hold for $r \ge 2$ (`isMin_sum_choose_iff`, `isMax_sum_choose_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2107_09450

/-! ### Strict Monotonicity and Telescoping Identity -/

private lemma choose_add_eq_choose_add_sum (m k r' : ℕ) :
    (m + k).choose (r' + 1) = m.choose (r' + 1) + ∑ j ∈ Finset.range k, (m + j).choose r' := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.choose_succ_succ, ih, Finset.sum_range_succ]
    omega

/-- Strict monotonicity of binomial coefficients: if $1 \le r \le b$ and $a < b$, then
$\binom{a}{r} < \binom{b}{r}$. -/
theorem choose_lt_choose_of_lt {a b r : ℕ} (hr : 1 ≤ r) (hab : a < b) (hb : r ≤ b) :
    a.choose r < b.choose r := by
  cases r with
  | zero => omega
  | succ r' =>
    cases b with
    | zero => omega
    | succ b' =>
      rw [Nat.choose_succ_succ b' r']
      have hle : a.choose (r' + 1) ≤ b'.choose (r' + 1) := Nat.choose_le_choose (r' + 1) (by omega)
      have hpos : 0 < b'.choose r' := Nat.choose_pos (by omega)
      exact Nat.lt_of_le_of_lt hle (Nat.lt_add_of_pos_left hpos)

/-! ### Two-Term Binomial Convexity -/

/-- Two-term discrete convexity of binomial coefficients: for $c \le a \le b \le d$ with
$a + b \le c + d$ and $1 \le r$, one has
$\binom{a}{r} + \binom{b}{r} \le \binom{c}{r} + \binom{d}{r}$. -/
theorem choose_add_choose_le {a b c d r : ℕ} (hr : 1 ≤ r) (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) (hsum : a + b ≤ c + d) :
    a.choose r + b.choose r ≤ c.choose r + d.choose r := by
  cases r with
  | zero => omega
  | succ r' =>
    set k := a - c
    have ha : a = c + k := by omega
    have hbk : b + k ≤ d := by
      have : b ≤ d := hbd
      omega
    have h1 := choose_add_eq_choose_add_sum c k r'
    have h2 := choose_add_eq_choose_add_sum b k r'
    have hsum_le :
        ∑ j ∈ Finset.range k, (c + j).choose r' ≤ ∑ j ∈ Finset.range k, (b + j).choose r' :=
      Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose r' (by omega)
    have hmono : (b + k).choose (r' + 1) ≤ d.choose (r' + 1) :=
      Nat.choose_le_choose (r' + 1) hbk
    rw [ha]
    omega

/-- Strict two-term discrete convexity of binomial coefficients: for $2 \le r$,
$c \le a \le b \le d$, $a + b \le c + d$, $(a, b) \neq (c, d)$, and $r \le d$, one has
$\binom{a}{r} + \binom{b}{r} < \binom{c}{r} + \binom{d}{r}$. -/
theorem choose_add_choose_lt {a b c d r : ℕ} (hr : 2 ≤ r) (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) (hsum : a + b ≤ c + d) (hne : ¬(a = c ∧ b = d)) (hd : r ≤ d) :
    a.choose r + b.choose r < c.choose r + d.choose r := by
  cases r with
  | zero => omega
  | succ r' =>
    set k := a - c
    have ha : a = c + k := by omega
    have hbk : b + k ≤ d := by omega
    have h1 := choose_add_eq_choose_add_sum c k r'
    have h2 := choose_add_eq_choose_add_sum b k r'
    have hsum_le :
        ∑ j ∈ Finset.range k, (c + j).choose r' ≤ ∑ j ∈ Finset.range k, (b + j).choose r' :=
      Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose r' (by omega)
    rcases lt_or_eq_of_le hbk with hlt | heq
    · have hstrict : (b + k).choose (r' + 1) < d.choose (r' + 1) :=
        choose_lt_choose_of_lt (by omega) hlt hd
      rw [ha]
      omega
    · have hkpos : 1 ≤ k := by
        by_contra hk0
        exact hne ⟨by omega, by omega⟩
      have hsum_lt :
          ∑ j ∈ Finset.range k, (c + j).choose r' < ∑ j ∈ Finset.range k, (b + j).choose r' := by
        refine Finset.sum_lt_sum (fun j _ ↦ Nat.choose_le_choose r' (by omega))
          ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
        exact choose_lt_choose_of_lt (by omega) (by omega) (by omega)
      rw [ha, ← heq]
      omega

/-- Equality characterization in the two-term binomial convexity inequality for $2 \le r$: under
$c \le a \le b \le d$ and $a + b \le c + d$, one has
$\binom{a}{r} + \binom{b}{r} = \binom{c}{r} + \binom{d}{r}$ if and only if $(a = c \land b = d)$ or
$d < r$. -/
theorem choose_add_choose_eq_iff {a b c d r : ℕ} (hr : 2 ≤ r) (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) (hsum : a + b ≤ c + d) :
    a.choose r + b.choose r = c.choose r + d.choose r ↔ (a = c ∧ b = d) ∨ d < r := by
  constructor
  · intro heq
    by_contra h
    have hne : ¬(a = c ∧ b = d) := fun h1 ↦ h (Or.inl h1)
    have hd : r ≤ d := by
      by_contra hlt
      exact h (Or.inr (by omega))
    exact absurd heq (ne_of_lt (choose_add_choose_lt hr hca hab hbd hsum hne hd))
  · rintro (⟨rfl, rfl⟩ | hlt)
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega : a < r),
        Nat.choose_eq_zero_of_lt (by omega : b < r),
        Nat.choose_eq_zero_of_lt (by omega : c < r),
        Nat.choose_eq_zero_of_lt hlt]

/-- Complete equality characterization in the two-term binomial convexity inequality for all
$1 \le r$: under $c \le a \le b \le d$ and $a + b \le c + d$, equality holds if and only if
$(a = c \land b = d)$, or $d < r$, or ($r = 1$ and $a + b = c + d$). -/
theorem choose_add_choose_eq_iff_pos {a b c d r : ℕ} (hr : 1 ≤ r) (hca : c ≤ a) (hab : a ≤ b)
    (hbd : b ≤ d) (hsum : a + b ≤ c + d) :
    a.choose r + b.choose r = c.choose r + d.choose r ↔
      (a = c ∧ b = d) ∨ d < r ∨ (r = 1 ∧ a + b = c + d) := by
  rcases eq_or_lt_of_le hr with rfl | hgt
  · simp only [Nat.choose_one_right, true_and]
    constructor
    · intro h
      exact Or.inr (Or.inr h)
    · rintro (⟨rfl, rfl⟩ | hlt | h)
      · rfl
      · omega
      · exact h
  · have hr2 : 2 ≤ r := by omega
    rw [choose_add_choose_eq_iff hr2 hca hab hbd hsum]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h | h | ⟨rfl, _⟩)
      · exact Or.inl h
      · exact Or.inr h
      · omega

/-- Unsorted two-term discrete convexity of binomial coefficients: for $c \le a, b \le d$ with
$a + b \le c + d$ and $1 \le r$, one has
$\binom{a}{r} + \binom{b}{r} \le \binom{c}{r} + \binom{d}{r}$. -/
theorem choose_add_choose_le_of_bounds {a b c d r : ℕ} (hr : 1 ≤ r) (hca : c ≤ a) (hcb : c ≤ b)
    (had : a ≤ d) (hbd : b ≤ d) (hsum : a + b ≤ c + d) :
    a.choose r + b.choose r ≤ c.choose r + d.choose r := by
  rcases le_total a b with hab | hba
  · exact choose_add_choose_le hr hca hab hbd hsum
  · rw [add_comm (a.choose r)]
    exact choose_add_choose_le hr hcb hba had (by omega)

/-- Unsorted strict two-term discrete convexity of binomial coefficients: for $2 \le r$,
$c \le a, b \le d$, $a + b \le c + d$, $\{a, b\} \neq \{c, d\}$, and $r \le d$, one has
$\binom{a}{r} + \binom{b}{r} < \binom{c}{r} + \binom{d}{r}$. -/
theorem choose_add_choose_lt_of_bounds {a b c d r : ℕ} (hr : 2 ≤ r) (hca : c ≤ a) (hcb : c ≤ b)
    (had : a ≤ d) (hbd : b ≤ d) (hsum : a + b ≤ c + d)
    (hne : ¬((a = c ∧ b = d) ∨ (b = c ∧ a = d))) (hd : r ≤ d) :
    a.choose r + b.choose r < c.choose r + d.choose r := by
  rcases le_total a b with hab | hba
  · exact choose_add_choose_lt hr hca hab hbd hsum (fun h ↦ hne (Or.inl h)) hd
  · rw [add_comm (a.choose r)]
    exact choose_add_choose_lt hr hcb hba had (by omega) (fun h ↦ hne (Or.inr h)) hd

/-- Counterexample at $r = 1$ showing that equality in the two-term binomial convexity inequality
can hold with $(a, b) \neq (c, d)$ and $r \le d$ when $a + b = c + d$, witnessed by
$(a, b, c, d, r) = (1, 1, 0, 2, 1)$. -/
theorem prop4_equality_counterexample_r_one :
    1 ≤ 1 ∧ 0 ≤ 1 ∧ 1 ≤ 1 ∧ 1 ≤ 2 ∧ 1 + 1 ≤ 0 + 2 ∧
      Nat.choose 1 1 + Nat.choose 1 1 = Nat.choose 0 1 + Nat.choose 2 1 ∧
      ¬((1 = 0 ∧ 1 = 2) ∨ 2 < 1) := by
  decide

/-! ### Minimization of Sums of Binomial Coefficients via Balanced Tuples -/

private lemma tangent_le_choose (q n r' : ℕ) :
    (q.choose (r' + 1) : ℤ) + ((n : ℤ) - (q : ℤ)) * (q.choose r' : ℤ) ≤
      (n.choose (r' + 1) : ℤ) := by
  rcases le_or_gt q n with hqn | hnq
  · set k := n - q
    have hnk : n = q + k := by omega
    have htel := choose_add_eq_choose_add_sum q k r'
    have hsum : k * q.choose r' ≤ ∑ j ∈ Finset.range k, (q + j).choose r' := by
      calc k * q.choose r'
          = ∑ _j ∈ Finset.range k, q.choose r' := by simp
        _ ≤ ∑ j ∈ Finset.range k, (q + j).choose r' :=
            Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose r' (Nat.le_add_right q j)
    have hnat : q.choose (r' + 1) + k * q.choose r' ≤ n.choose (r' + 1) := by
      rw [hnk, htel]
      omega
    have hcast :
        (q.choose (r' + 1) : ℤ) + (k : ℤ) * (q.choose r' : ℤ) ≤ (n.choose (r' + 1) : ℤ) := by
      exact_mod_cast hnat
    have hkZ : (k : ℤ) = (n : ℤ) - (q : ℤ) := by omega
    rw [← hkZ]
    exact hcast
  · set k := q - n
    have hqk : q = n + k := by omega
    have htel := choose_add_eq_choose_add_sum n k r'
    have hsum : ∑ j ∈ Finset.range k, (n + j).choose r' ≤ k * q.choose r' := by
      calc ∑ j ∈ Finset.range k, (n + j).choose r'
          ≤ ∑ _j ∈ Finset.range k, q.choose r' :=
            Finset.sum_le_sum fun j hj ↦
              Nat.choose_le_choose r' (by have := Finset.mem_range.mp hj; omega)
        _ = k * q.choose r' := by simp
    have hnat : q.choose (r' + 1) ≤ n.choose (r' + 1) + k * q.choose r' := by
      calc q.choose (r' + 1)
          = (n + k).choose (r' + 1) := by rw [hqk]
        _ = n.choose (r' + 1) + ∑ j ∈ Finset.range k, (n + j).choose r' := htel
        _ ≤ n.choose (r' + 1) + k * q.choose r' := Nat.add_le_add_left hsum _
    have hcast :
        (q.choose (r' + 1) : ℤ) ≤ (n.choose (r' + 1) : ℤ) + (k : ℤ) * (q.choose r' : ℤ) := by
      exact_mod_cast hnat
    have hkZ : (n : ℤ) - (q : ℤ) = -(k : ℤ) := by omega
    rw [hkZ]
    linarith

private lemma tangent_lt_choose_of_ge_add_two {q n r' : ℕ} (hr' : 1 ≤ r') (hq : q + 2 ≤ n)
    (hn : r' + 1 ≤ n) :
    (q.choose (r' + 1) : ℤ) + ((n : ℤ) - (q : ℤ)) * (q.choose r' : ℤ) <
      (n.choose (r' + 1) : ℤ) := by
  set k := n - q
  have hnk : n = q + k := by omega
  have htel := choose_add_eq_choose_add_sum q k r'
  have hsum : k * q.choose r' < ∑ j ∈ Finset.range k, (q + j).choose r' := by
    calc k * q.choose r'
        = ∑ _j ∈ Finset.range k, q.choose r' := by simp
      _ < ∑ j ∈ Finset.range k, (q + j).choose r' := by
          refine Finset.sum_lt_sum
            (fun j _ ↦ Nat.choose_le_choose r' (Nat.le_add_right q j))
            ⟨k - 1, Finset.mem_range.mpr (by omega), ?_⟩
          exact choose_lt_choose_of_lt hr' (by omega) (by omega)
  have hnat : q.choose (r' + 1) + k * q.choose r' < n.choose (r' + 1) := by
    rw [hnk, htel]
    omega
  have hcast :
      (q.choose (r' + 1) : ℤ) + (k : ℤ) * (q.choose r' : ℤ) < (n.choose (r' + 1) : ℤ) := by
    exact_mod_cast hnat
  have hkZ : (k : ℤ) = (n : ℤ) - (q : ℤ) := by omega
  rw [← hkZ]
  exact hcast

private lemma tangent_lt_choose_of_lt {q n r' : ℕ} (hr' : 1 ≤ r') (hnq : n < q) (hq : r' ≤ q) :
    (q.choose (r' + 1) : ℤ) + ((n : ℤ) - (q : ℤ)) * (q.choose r' : ℤ) <
      (n.choose (r' + 1) : ℤ) := by
  set k := q - n
  have hqk : q = n + k := by omega
  have htel := choose_add_eq_choose_add_sum n k r'
  have hsum : ∑ j ∈ Finset.range k, (n + j).choose r' < k * q.choose r' := by
    calc ∑ j ∈ Finset.range k, (n + j).choose r'
        < ∑ _j ∈ Finset.range k, q.choose r' := by
          refine Finset.sum_lt_sum
            (fun j hj ↦ Nat.choose_le_choose r' (by have := Finset.mem_range.mp hj; omega))
            ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          exact choose_lt_choose_of_lt hr' (by omega) hq
      _ = k * q.choose r' := by simp
  have hnat : q.choose (r' + 1) < n.choose (r' + 1) + k * q.choose r' := by
    calc q.choose (r' + 1)
        = (n + k).choose (r' + 1) := by rw [hqk]
      _ = n.choose (r' + 1) + ∑ j ∈ Finset.range k, (n + j).choose r' := htel
      _ < n.choose (r' + 1) + k * q.choose r' := Nat.add_lt_add_left hsum _
  have hcast :
      (q.choose (r' + 1) : ℤ) < (n.choose (r' + 1) : ℤ) + (k : ℤ) * (q.choose r' : ℤ) := by
    exact_mod_cast hnat
  have hkZ : (n : ℤ) - (q : ℤ) = -(k : ℤ) := by omega
  rw [hkZ]
  linarith

private lemma tangent_eq_choose_of_mem_pair {q n r' : ℕ} (h1 : q ≤ n) (h2 : n ≤ q + 1) :
    (q.choose (r' + 1) : ℤ) + ((n : ℤ) - (q : ℤ)) * (q.choose r' : ℤ) =
      (n.choose (r' + 1) : ℤ) := by
  rcases (by omega : n = q ∨ n = q + 1) with rfl | rfl
  · simp
  · rw [Nat.choose_succ_succ]
    push_cast
    ring

private lemma sum_tangent_eq_sum_choose {ι : Type*} {s : Finset ι} {x y : ι → ℕ} {q r' : ℕ}
    (hq : ∀ i ∈ s, q ≤ y i ∧ y i ≤ q + 1) (hsum : ∑ i ∈ s, y i = ∑ i ∈ s, x i) :
    ∑ i ∈ s, ((q.choose (r' + 1) : ℤ) + ((x i : ℤ) - (q : ℤ)) * (q.choose r' : ℤ)) =
      ∑ i ∈ s, ((y i).choose (r' + 1) : ℤ) := by
  have hsumZ : (∑ i ∈ s, (x i : ℤ)) = ∑ i ∈ s, (y i : ℤ) := by
    have hcast : ((∑ i ∈ s, x i : ℕ) : ℤ) = ((∑ i ∈ s, y i : ℕ) : ℤ) := by
      exact_mod_cast hsum.symm
    simpa only [Nat.cast_sum] using hcast
  have hlin (z : ι → ℕ) :
      ∑ i ∈ s, ((q.choose (r' + 1) : ℤ) + ((z i : ℤ) - (q : ℤ)) * (q.choose r' : ℤ)) =
        (s.card : ℤ) * (q.choose (r' + 1) : ℤ) +
          ((∑ i ∈ s, (z i : ℤ)) - (s.card : ℤ) * (q : ℤ)) * (q.choose r' : ℤ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
      Finset.sum_sub_distrib]
  rw [hlin x, hsumZ, ← hlin y]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact tangent_eq_choose_of_mem_pair (hq i hi).1 (hq i hi).2

/-- Any balanced family minimizes the sum of binomial coefficients among all families with the
same sum over `s`. -/
theorem sum_choose_le_of_isBalancedOn {ι : Type*} {s : Finset ι} {x y : ι → ℕ} {r : ℕ}
    (hy : Optimization.IsBalancedOn s y) (hsum : ∑ i ∈ s, y i = ∑ i ∈ s, x i) :
    ∑ i ∈ s, (y i).choose r ≤ ∑ i ∈ s, (x i).choose r := by
  cases r with
  | zero => simp
  | succ r' =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    let φ : ℕ → ℤ := fun k ↦ (k.choose (r' + 1) : ℤ)
    have hconv : Optimization.IsDiscreteConvexNat φ := fun k ↦ by
      have h1 : φ (k + 1) - φ k = (k.choose r' : ℤ) := by
        dsimp only [φ]; rw [Nat.choose_succ_succ]; push_cast; ring
      have h2 : φ (k + 2) - φ (k + 1) = ((k + 1).choose r' : ℤ) := by
        dsimp only [φ]; rw [Nat.choose_succ_succ (k + 1) r']; push_cast; ring
      rw [h1, h2]
      exact_mod_cast Nat.choose_le_choose r' (Nat.le_succ k)
    have hycost := hy.sum_eq_equipartitionCost rfl hs.card_pos hsum φ
    have hle := hconv.equipartitionCost_le_sum hs x rfl rfl
    rw [← hycost] at hle
    have hcast : ((∑ i ∈ s, (y i).choose (r' + 1) : ℕ) : ℤ) ≤
        ((∑ i ∈ s, (x i).choose (r' + 1) : ℕ) : ℤ) := by
      simpa only [φ, Nat.cast_sum] using hle
    exact_mod_cast hcast

/-- Equality characterization for sums of binomial coefficients against a balanced family with the
same sum when $2 \le r$: equality holds if and only if `x` is balanced on `s` or every entry of `x`
on `s` is strictly less than $r$. -/
theorem sum_choose_eq_of_isBalancedOn_iff {ι : Type*} {s : Finset ι} {x y : ι → ℕ} {r : ℕ}
    (hr : 2 ≤ r) (hy : Optimization.IsBalancedOn s y) (hsum : ∑ i ∈ s, y i = ∑ i ∈ s, x i) :
    ∑ i ∈ s, (x i).choose r = ∑ i ∈ s, (y i).choose r ↔
      Optimization.IsBalancedOn s x ∨ ∀ i ∈ s, x i < r := by
  constructor
  · intro heq
    by_contra h
    have hnbal : ¬Optimization.IsBalancedOn s x := fun h1 ↦ h (Or.inl h1)
    have hnotlt : ¬∀ i ∈ s, x i < r := fun h2 ↦ h (Or.inr h2)
    push Not at hnotlt
    obtain ⟨i₀, hi₀, hxi₀⟩ := hnotlt
    have hs : s.Nonempty := ⟨i₀, hi₀⟩
    cases r with
    | zero => omega
    | succ r' =>
      have hr' : 1 ≤ r' := by omega
      obtain ⟨j₀, hj₀, hmin⟩ := s.exists_min_image y hs
      set q := y j₀
      have hq : ∀ i ∈ s, q ≤ y i ∧ y i ≤ q + 1 :=
        fun i hi ↦ ⟨hmin i hi, Optimization.isBalancedOn_iff.mp hy i hi j₀ hj₀⟩
      have hex : ∃ k ∈ s,
          (q.choose (r' + 1) : ℤ) + ((x k : ℤ) - (q : ℤ)) * (q.choose r' : ℤ) <
            ((x k).choose (r' + 1) : ℤ) := by
        by_cases hhigh : ∃ j ∈ s, q + 2 ≤ x j
        · obtain ⟨j, hj, hxj⟩ := hhigh
          by_cases hjr : r' + 1 ≤ x j
          · exact ⟨j, hj, tangent_lt_choose_of_ge_add_two hr' hxj hjr⟩
          · exact ⟨i₀, hi₀, tangent_lt_choose_of_ge_add_two hr' (by omega) hxi₀⟩
        · push Not at hhigh
          have hlow : ∃ j ∈ s, x j < q := by
            by_contra hge
            push Not at hge
            apply hnbal
            rw [Optimization.isBalancedOn_iff]
            intro i hi j hj
            have hi1 := hhigh i hi
            have hj1 := hge j hj
            omega
          obtain ⟨j, hj, hxj⟩ := hlow
          have hi0_le := hhigh i₀ hi₀
          exact ⟨j, hj, tangent_lt_choose_of_lt hr' hxj (by omega)⟩
      have hstrict :
          ∑ i ∈ s, ((q.choose (r' + 1) : ℤ) + ((x i : ℤ) - (q : ℤ)) * (q.choose r' : ℤ)) <
            ∑ i ∈ s, ((x i).choose (r' + 1) : ℤ) :=
        Finset.sum_lt_sum (fun i _ ↦ tangent_le_choose q (x i) r') hex
      rw [sum_tangent_eq_sum_choose hq hsum] at hstrict
      have heqZ :
          ∑ i ∈ s, ((x i).choose (r' + 1) : ℤ) = ∑ i ∈ s, ((y i).choose (r' + 1) : ℤ) := by
        have hcast : ((∑ i ∈ s, (x i).choose (r' + 1) : ℕ) : ℤ) =
            ((∑ i ∈ s, (y i).choose (r' + 1) : ℕ) : ℤ) := by
          exact_mod_cast heq
        simpa only [Nat.cast_sum] using hcast
      omega
  · rintro (hxbal | hxlt)
    · exact le_antisymm (sum_choose_le_of_isBalancedOn hxbal hsum.symm)
        (sum_choose_le_of_isBalancedOn hy hsum)
    · have hx0 : ∑ i ∈ s, (x i).choose r = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.choose_eq_zero_of_lt (hxlt i hi)
      have hle := sum_choose_le_of_isBalancedOn (r := r) hy hsum
      omega

/-- Characterization of minimizers of $\sum_{i \in s} \binom{x_i}{r}$ at fixed sum on a nonempty
finite set `s` for $2 \le r$: `x` minimizes the sum if and only if `x` is balanced on `s` or every
entry of `x` on `s` is strictly less than $r$. -/
theorem isMin_sum_choose_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x : ι → ℕ} {r : ℕ}
    (hr : 2 ≤ r) :
    (∀ y : ι → ℕ, (∑ i ∈ s, y i = ∑ i ∈ s, x i) →
      ∑ i ∈ s, (x i).choose r ≤ ∑ i ∈ s, (y i).choose r) ↔
      Optimization.IsBalancedOn s x ∨ ∀ i ∈ s, x i < r := by
  constructor
  · intro hmin
    obtain ⟨y, hybal, hysum⟩ := Optimization.exists_isBalancedOn_sum_eq hs (∑ i ∈ s, x i)
    have heq : ∑ i ∈ s, (x i).choose r = ∑ i ∈ s, (y i).choose r :=
      le_antisymm (hmin y hysum) (sum_choose_le_of_isBalancedOn hybal hysum)
    exact (sum_choose_eq_of_isBalancedOn_iff hr hybal hysum).mp heq
  · rintro (hxbal | hxlt) y hysum
    · exact sum_choose_le_of_isBalancedOn hxbal hysum.symm
    · have hx0 : ∑ i ∈ s, (x i).choose r = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Nat.choose_eq_zero_of_lt (hxlt i hi)
      omega

/-- Divisible-sum specialization of balanced minimization: if $\sum_{i \in s} x_i = |s| \cdot q$,
then $|s| \cdot \binom{q}{r} \le \sum_{i \in s} \binom{x_i}{r}$. -/
theorem card_mul_choose_le_sum_choose {ι : Type*} {s : Finset ι} {x : ι → ℕ} {q r : ℕ}
    (hsum : ∑ i ∈ s, x i = s.card * q) :
    s.card * q.choose r ≤ ∑ i ∈ s, (x i).choose r := by
  have hybal : Optimization.IsBalancedOn s (fun _ ↦ q) := by
    rw [Optimization.isBalancedOn_iff]
    intro _ _ _ _
    omega
  have hysum : ∑ _i ∈ s, q = ∑ i ∈ s, x i := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, hsum]
  have h := sum_choose_le_of_isBalancedOn (r := r) hybal hysum
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using h

/-- Equality characterization in the divisible-sum binomial lower bound for $2 \le r$: if
$\sum_{i \in s} x_i = |s| \cdot q$, then $\sum_{i \in s} \binom{x_i}{r} = |s| \cdot \binom{q}{r}$
if and only if every entry equals $q$ on `s` or every entry is strictly less than $r$ on `s`. -/
theorem card_mul_choose_eq_sum_choose_iff {ι : Type*} {s : Finset ι} {x : ι → ℕ} {q r : ℕ}
    (hr : 2 ≤ r) (hsum : ∑ i ∈ s, x i = s.card * q) :
    ∑ i ∈ s, (x i).choose r = s.card * q.choose r ↔ (∀ i ∈ s, x i = q) ∨ ∀ i ∈ s, x i < r := by
  have hybal : Optimization.IsBalancedOn s (fun _ ↦ q) := by
    rw [Optimization.isBalancedOn_iff]
    intro _ _ _ _
    omega
  have hysum : ∑ _i ∈ s, q = ∑ i ∈ s, x i := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, hsum]
  have heq := sum_choose_eq_of_isBalancedOn_iff hr hybal hysum
  simp only [Finset.sum_const, Nat.nsmul_eq_mul] at heq
  rw [heq]
  have hbal_iff : Optimization.IsBalancedOn s x ↔ ∀ i ∈ s, x i = q := by
    constructor
    · intro hbal i hi
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsum_lt : ∑ j ∈ s, x j < ∑ _j ∈ s, q := by
          refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨i, hi, hlt⟩
          have := Optimization.isBalancedOn_iff.mp hbal j hj i hi
          omega
        rw [Finset.sum_const, Nat.nsmul_eq_mul] at hsum_lt
        omega
      · have hsum_lt : ∑ _j ∈ s, q < ∑ j ∈ s, x j := by
          refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨i, hi, hgt⟩
          have := Optimization.isBalancedOn_iff.mp hbal i hi j hj
          omega
        rw [Finset.sum_const, Nat.nsmul_eq_mul] at hsum_lt
        omega
    · intro hall
      rw [Optimization.isBalancedOn_iff]
      intro i hi j hj
      rw [hall i hi, hall j hj]
      omega
  rw [hbal_iff]

/-- Counterexample at $r = 0$ on `Fin 2` with `x = ![0, 2]` showing that a non-balanced tuple with
an entry at least $r$ still minimizes $\sum_i \binom{x_i}{0}$ at fixed sum. -/
theorem prop5_counterexample_r_zero :
    (∀ y : Fin 2 → ℕ,
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), y i =
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![0, 2] : Fin 2 → ℕ) i) →
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), ((![0, 2] : Fin 2 → ℕ) i).choose 0 ≤
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), (y i).choose 0) ∧
    ¬(Optimization.IsBalancedOn (Finset.univ : Finset (Fin 2)) ![0, 2] ∨
      ∀ i ∈ (Finset.univ : Finset (Fin 2)), (![0, 2] : Fin 2 → ℕ) i < 0) := by
  constructor
  · intro y _
    simp
  · rintro (hbal | hlt)
    · have h := Optimization.isBalancedOn_iff.mp hbal 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
      simp at h
    · have h := hlt 1 (Finset.mem_univ _)
      simp at h

/-- Counterexample at $r = 1$ on `Fin 2` with `x = ![0, 2]` showing that a non-balanced tuple with
an entry at least $r$ still minimizes $\sum_i \binom{x_i}{1}$ at fixed sum. -/
theorem prop5_counterexample_r_one :
    (∀ y : Fin 2 → ℕ,
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), y i =
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![0, 2] : Fin 2 → ℕ) i) →
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), ((![0, 2] : Fin 2 → ℕ) i).choose 1 ≤
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), (y i).choose 1) ∧
    ¬(Optimization.IsBalancedOn (Finset.univ : Finset (Fin 2)) ![0, 2] ∨
      ∀ i ∈ (Finset.univ : Finset (Fin 2)), (![0, 2] : Fin 2 → ℕ) i < 1) := by
  constructor
  · intro y hy
    simp only [Nat.choose_one_right, hy, le_refl]
  · rintro (hbal | hlt)
    · have h := Optimization.isBalancedOn_iff.mp hbal 1 (Finset.mem_univ _) 0 (Finset.mem_univ _)
      simp at h
    · have h := hlt 1 (Finset.mem_univ _)
      simp at h

/-! ### Maximization of Sums of Binomial Coefficients via Concentrated Tuples -/

/-- A family `x : ι → ℕ` has at most one nonzero entry on `s` if any two indices in `s` where `x`
is nonzero must be equal. -/
def AtMostOneNonzero {ι : Type*} (s : Finset ι) (x : ι → ℕ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, x i ≠ 0 → x j ≠ 0 → i = j

/-- Definitional unfolding of `AtMostOneNonzero`. -/
theorem atMostOneNonzero_def {ι : Type*} (s : Finset ι) (x : ι → ℕ) :
    AtMostOneNonzero s x = (∀ i ∈ s, ∀ j ∈ s, x i ≠ 0 → x j ≠ 0 → i = j) :=
  rfl

/-- Characterization of `AtMostOneNonzero` in terms of pairs of nonzero entries. -/
@[grind =]
theorem atMostOneNonzero_iff {ι : Type*} {s : Finset ι} {x : ι → ℕ} :
    AtMostOneNonzero s x ↔ ∀ i ∈ s, ∀ j ∈ s, x i ≠ 0 → x j ≠ 0 → i = j :=
  Iff.rfl

private lemma choose_add_choose_le_choose_add {a b r : ℕ} (hr : 1 ≤ r) :
    a.choose r + b.choose r ≤ (a + b).choose r := by
  have h := choose_add_choose_le_of_bounds hr (Nat.zero_le a) (Nat.zero_le b)
    (Nat.le_add_right a b) (Nat.le_add_left b a) (by omega)
  rwa [Nat.choose_eq_zero_of_lt (by omega : 0 < r), zero_add] at h

/-- Superadditivity of binomial coefficients over a finite set for $1 \le r$:
$\sum_{i \in s} \binom{x_i}{r} \le \binom{\sum_{i \in s} x_i}{r}$. -/
theorem sum_choose_le_choose_sum {ι : Type*} (s : Finset ι) (x : ι → ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ i ∈ s, (x i).choose r ≤ (∑ i ∈ s, x i).choose r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Nat.add_le_add_left ih _) (choose_add_choose_le_choose_add hr)

/-- Equality characterization in binomial superadditivity for $2 \le r$:
$\sum_{i \in s} \binom{x_i}{r} = \binom{\sum_{i \in s} x_i}{r}$ if and only if at most one entry of
`x` on `s` is nonzero or $\sum_{i \in s} x_i < r$. -/
theorem sum_choose_eq_choose_sum_iff {ι : Type*} (s : Finset ι) (x : ι → ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ∑ i ∈ s, (x i).choose r = (∑ i ∈ s, x i).choose r ↔
      AtMostOneNonzero s x ∨ ∑ i ∈ s, x i < r := by
  classical
  constructor
  · intro heq
    by_contra h
    have hnotone : ¬AtMostOneNonzero s x := fun h1 ↦ h (Or.inl h1)
    have hge : r ≤ ∑ i ∈ s, x i := by
      by_contra hlt
      exact h (Or.inr (by omega))
    rw [atMostOneNonzero_iff] at hnotone
    push Not at hnotone
    obtain ⟨i, hi, j, hj, hxi, hxj, hij⟩ := hnotone
    set s' := s.erase i
    have his' : i ∉ s' := Finset.notMem_erase i s
    have hjs' : j ∈ s' := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    have hsplit_val : ∑ k ∈ s, x k = x i + ∑ k ∈ s', x k := by
      rw [← Finset.add_sum_erase s x hi]
    have hsplit_choose : ∑ k ∈ s, (x k).choose r = (x i).choose r + ∑ k ∈ s', (x k).choose r := by
      rw [← Finset.add_sum_erase s (fun k ↦ (x k).choose r) hi]
    have hrest_pos : 0 < ∑ k ∈ s', x k := by
      have hle : x j ≤ ∑ k ∈ s', x k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hjs'
      omega
    have hrest_le : ∑ k ∈ s', (x k).choose r ≤ (∑ k ∈ s', x k).choose r :=
      sum_choose_le_choose_sum s' x (by omega)
    have hstrict :
        (x i).choose r + (∑ k ∈ s', x k).choose r <
          Nat.choose 0 r + (x i + ∑ k ∈ s', x k).choose r := by
      refine choose_add_choose_lt_of_bounds hr (Nat.zero_le _) (Nat.zero_le _)
        (Nat.le_add_right _ _) (Nat.le_add_left _ _) (by omega) ?_ (by omega)
      rintro (⟨h0, _⟩ | ⟨h0, _⟩)
      · exact hxi h0
      · omega
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < r), zero_add, ← hsplit_val] at hstrict
    omega
  · rintro (hone | hlt)
    · by_cases hzero : ∀ i ∈ s, x i = 0
      · have hs0 : ∑ i ∈ s, x i = 0 := Finset.sum_eq_zero hzero
        have hc0 : ∑ i ∈ s, (x i).choose r = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hzero i hi, Nat.choose_eq_zero_of_lt (by omega : 0 < r)]
        rw [hs0, hc0, Nat.choose_eq_zero_of_lt (by omega : 0 < r)]
      · push Not at hzero
        obtain ⟨i₀, hi₀, hxi₀⟩ := hzero
        have hother : ∀ i ∈ s, i ≠ i₀ → x i = 0 := by
          intro i hi hne
          by_contra hxi
          exact hne (atMostOneNonzero_iff.mp hone i hi i₀ hi₀ hxi hxi₀)
        have hsum_val : ∑ i ∈ s, x i = x i₀ :=
          Finset.sum_eq_single i₀ hother (fun h ↦ absurd hi₀ h)
        have hsum_choose : ∑ i ∈ s, (x i).choose r = (x i₀).choose r :=
          Finset.sum_eq_single i₀
            (fun i hi hne ↦ by rw [hother i hi hne, Nat.choose_eq_zero_of_lt (by omega : 0 < r)])
            (fun h ↦ absurd hi₀ h)
        rw [hsum_val, hsum_choose]
    · have hle := sum_choose_le_choose_sum s x (by omega : 1 ≤ r)
      have h0 : (∑ i ∈ s, x i).choose r = 0 := Nat.choose_eq_zero_of_lt hlt
      omega

/-- Characterization of maximizers of $\sum_{i \in s} \binom{x_i}{r}$ at fixed sum on a nonempty
finite set `s` for $2 \le r$: `x` maximizes the sum if and only if at most one entry of `x` on `s`
is nonzero or $\sum_{i \in s} x_i < r$. -/
theorem isMax_sum_choose_iff {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x : ι → ℕ} {r : ℕ}
    (hr : 2 ≤ r) :
    (∀ y : ι → ℕ, (∑ i ∈ s, y i = ∑ i ∈ s, x i) →
      ∑ i ∈ s, (y i).choose r ≤ ∑ i ∈ s, (x i).choose r) ↔
      AtMostOneNonzero s x ∨ ∑ i ∈ s, x i < r := by
  classical
  constructor
  · intro hmax
    obtain ⟨i₀, hi₀⟩ := hs
    let y : ι → ℕ := fun i ↦ if i = i₀ then ∑ j ∈ s, x j else 0
    have hysum : ∑ i ∈ s, y i = ∑ j ∈ s, x j := by
      have h1 : ∑ i ∈ s, y i = y i₀ :=
        Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [y, hne]) (fun h ↦ absurd hi₀ h)
      simpa [y] using h1
    have hychoose : ∑ i ∈ s, (y i).choose r = (∑ j ∈ s, x j).choose r := by
      have h1 : ∑ i ∈ s, (y i).choose r = (y i₀).choose r :=
        Finset.sum_eq_single i₀
          (fun i _ hne ↦ by simp [y, hne, Nat.choose_eq_zero_of_lt (by omega : 0 < r)])
          (fun h ↦ absurd hi₀ h)
      simpa [y] using h1
    have hge : (∑ j ∈ s, x j).choose r ≤ ∑ i ∈ s, (x i).choose r := by
      rw [← hychoose]
      exact hmax y hysum
    have hle : ∑ i ∈ s, (x i).choose r ≤ (∑ j ∈ s, x j).choose r :=
      sum_choose_le_choose_sum s x (by omega)
    exact (sum_choose_eq_choose_sum_iff s x hr).mp (le_antisymm hle hge)
  · intro hx y hysum
    have heq := (sum_choose_eq_choose_sum_iff s x hr).mpr hx
    calc ∑ i ∈ s, (y i).choose r
        ≤ (∑ i ∈ s, y i).choose r := sum_choose_le_choose_sum s y (by omega)
      _ = (∑ i ∈ s, x i).choose r := by rw [hysum]
      _ = ∑ i ∈ s, (x i).choose r := heq.symm

/-- Counterexample at $r = 0$ on `Fin 2` with `x = ![1, 1]` showing that a tuple with two nonzero
entries and sum at least $r$ still maximizes $\sum_i \binom{x_i}{0}$ at fixed sum. -/
theorem prop6_counterexample_r_zero :
    (∀ y : Fin 2 → ℕ,
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), y i =
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![1, 1] : Fin 2 → ℕ) i) →
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (y i).choose 0 ≤
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), ((![1, 1] : Fin 2 → ℕ) i).choose 0) ∧
    ¬(AtMostOneNonzero (Finset.univ : Finset (Fin 2)) ![1, 1] ∨
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![1, 1] : Fin 2 → ℕ) i < 0) := by
  constructor
  · intro y _
    simp
  · rintro (hone | hlt)
    · have h := atMostOneNonzero_iff.mp hone 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
        (by simp) (by simp)
      exact absurd h (by decide)
    · simp at hlt

/-- Counterexample at $r = 1$ on `Fin 2` with `x = ![1, 1]` showing that a tuple with two nonzero
entries and sum at least $r$ still maximizes $\sum_i \binom{x_i}{1}$ at fixed sum. -/
theorem prop6_counterexample_r_one :
    (∀ y : Fin 2 → ℕ,
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), y i =
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![1, 1] : Fin 2 → ℕ) i) →
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (y i).choose 1 ≤
        ∑ i ∈ (Finset.univ : Finset (Fin 2)), ((![1, 1] : Fin 2 → ℕ) i).choose 1) ∧
    ¬(AtMostOneNonzero (Finset.univ : Finset (Fin 2)) ![1, 1] ∨
      ∑ i ∈ (Finset.univ : Finset (Fin 2)), (![1, 1] : Fin 2 → ℕ) i < 1) := by
  constructor
  · intro y hy
    simp only [Nat.choose_one_right, hy, le_refl]
  · rintro (hone | hlt)
    · have h := atMostOneNonzero_iff.mp hone 0 (Finset.mem_univ _) 1 (Finset.mem_univ _)
        (by simp) (by simp)
      exact absurd h (by decide)
    · simp at hlt

/-! ### Exact Cubic Binomial Identity -/

private lemma two_mul_choose_two_eq_int (m : ℕ) :
    2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

private lemma six_mul_choose_three_eq_int (m : ℕ) :
    6 * (m.choose 3 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) * ((m : ℤ) - 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ]
    have h2 := two_mul_choose_two_eq_int m
    push_cast
    linarith

/-- Exact integer identity for $3$-uniform monochromatic-edge counts: for $t \le n$,
$2 \left(\binom{n}{3} - \binom{t}{3} - \binom{n - t}{3}\right) = t (n - t) (n - 2)$. -/
theorem two_mul_choose_three_sub_eq_int {n t : ℕ} (ht : t ≤ n) :
    2 * ((n.choose 3 : ℤ) - (t.choose 3 : ℤ) - ((n - t).choose 3 : ℤ)) =
      (t : ℤ) * ((n - t : ℕ) : ℤ) * ((n : ℤ) - 2) := by
  apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
  have hn := six_mul_choose_three_eq_int n
  have ht3 := six_mul_choose_three_eq_int t
  have hs3 := six_mul_choose_three_eq_int (n - t)
  have hsub : ((n - t : ℕ) : ℤ) = (n : ℤ) - (t : ℤ) := by omega
  rw [hsub] at hs3 ⊢
  have halg :
      (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) - (t : ℤ) * ((t : ℤ) - 1) * ((t : ℤ) - 2) -
          ((n : ℤ) - (t : ℤ)) * ((n : ℤ) - (t : ℤ) - 1) * ((n : ℤ) - (t : ℤ) - 2) =
        3 * ((t : ℤ) * ((n : ℤ) - (t : ℤ)) * ((n : ℤ) - 2)) := by
    ring
  linarith

end Papers.arxiv_2107_09450
