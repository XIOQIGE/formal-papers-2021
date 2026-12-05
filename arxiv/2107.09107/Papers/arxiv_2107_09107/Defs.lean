module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Marie de Koninck, Nicolas Doyon, and
   William Verreault, "Repetitions of multinomial coefficients and a generalization of Singmaster's
   conjecture", arXiv:2107.09107 (v1), https://arxiv.org/abs/2107.09107 (Integers 21 (2021), A34).
   Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Singmaster
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multinomial Multiplicity Function and Elementary Upper Bounds

This module formalizes the foundational definitions, structural identities, and elementary
multiplicity bounds for $k$-term multinomial coefficients
$$\binom{m}{m_1, \ldots, m_k} = \frac{m!}{m_1! \cdots m_k!}, \qquad m = \sum_{i=1}^k m_i,$$
and their repetition count
$N_k(a) = \#\{\mathbf{m} \in \mathbb{N}^k : \binom{m}{m_1,\ldots,m_k} = a\}$ from de Koninck,
Doyon, and Verreault, *Repetitions of multinomial coefficients and a generalization of
Singmaster's conjecture* (`arXiv:2107.09107v1`).

## Main declarations

- `multinomialSet`, `multinomialFinset`, `multinomialMultiplicity`, together with
  `multinomialSet_def`, `mem_multinomialSet`, `multinomialFinset_def`,
  `coe_multinomialFinset_of_one_lt`, `mem_multinomialFinset_of_one_lt`,
  `finite_multinomialSet_of_one_lt`, `multinomialMultiplicity_def`,
  `multinomialMultiplicity_eq_card_multinomialFinset`, `encard_multinomialSet_of_one_lt`,
  `multinomialMultiplicity_zero`, `multinomialMultiplicity_zero_dim`, and
  `multinomialMultiplicity_one_dim`: solution set, finset, and multiplicity $N_k(a)$.
- `multinomial_univ_mul_prod_factorial`, `choose_le_multinomial_univ`,
  `multinomial_eq_one_iff`, `sum_le_multinomial_of_one_lt`: factorial identity, binomial
  slice bound, characterization of multinomial value $1$, and sum bound $\sum_i m_i \le a$.
- `multinomialMultiplicity_two_eq_pascalMultiplicity`, `multinomialMultiplicity_two_3003`,
  `infinite_setOf_six_le_multinomialMultiplicity_two`, `multinomial_snoc`,
  `multinomial_snoc_zero`, `multinomialMultiplicity_le_succ`,
  `isBigO_multinomialMultiplicity_two_one_iff_singmasterConjecture`,
  `isBigO_multinomialMultiplicity_one_mono`: bridge $N_2(a) = N(a)$ and simplex monotonicity.
- `twoSupportTuple`, `twoSupportTuple_def`, `twoSupportTuple_apply`,
  `sum_twoSupportTuple`, `multinomial_twoSupportTuple`,
  `multinomial_twoSupportTuple_sub_one`, `infinite_multinomialSet_one`,
  `encard_multinomialSet_one`, `multinomialMultiplicity_one_right`,
  `multinomialMultiplicity_two_arg`, `mul_sub_one_le_multinomialMultiplicity`,
  `multinomialMultiplicity_lt_mul_sub_one_iff`: values at $a = 1, 2$ and $N_k(a) \ge k(k - 1)$.
- `multinomial_comp_equiv`, `multinomial_update_succ`, `strictMono_multinomial_update`,
  `subsingleton_multinomial_update_eq`, `ncard_multinomial_update_eq_le_one`,
  `two_pow_le_multinomial_of_le_other`, `le_log_two_of_le_other_of_multinomial_le`,
  `sum_pow_le_multinomial_mul_pow`, `div_pow_le_multinomial`,
  `multinomialMultiplicity_le_mul_log_pow`, `isBigO_multinomialMultiplicity_log_pow`:
  coordinate monotonicity, power lower bound, and $N_k(a) = O((\log a)^{k - 1})$.

## Source correspondence

Source file: `main.tex` (`arXiv:2107.09107v1`):

- Section 1 (lines 128--147) and Section 3 (lines 514--521): `multinomialSet`,
  `multinomialFinset`, `multinomialMultiplicity`,
  `multinomialMultiplicity_two_eq_pascalMultiplicity`, `multinomialMultiplicity_two_3003`,
  `infinite_setOf_six_le_multinomialMultiplicity_two`, `multinomial_snoc_zero`,
  `multinomialMultiplicity_le_succ`,
  `isBigO_multinomialMultiplicity_two_one_iff_singmasterConjecture`,
  `isBigO_multinomialMultiplicity_one_mono`.
- Remark 1 (`\label{rem:1}`, lines 154--156): `twoSupportTuple`,
  `multinomial_twoSupportTuple_sub_one`, `infinite_multinomialSet_one`,
  `encard_multinomialSet_one`, `multinomialMultiplicity_one_right`,
  `multinomialMultiplicity_two_arg`, `mul_sub_one_le_multinomialMultiplicity`,
  `multinomialMultiplicity_lt_mul_sub_one_iff`.
- Equation `\label{eq:4}` (line 189): `two_pow_le_multinomial_of_le_other`,
  `le_log_two_of_le_other_of_multinomial_le`.
- Proposition 1 (`\label{thm:2}`, lines 238--266) and `\label{eq:20}` (line 252):
  `multinomial_update_succ`, `strictMono_multinomial_update`,
  `subsingleton_multinomial_update_eq`, `ncard_multinomial_update_eq_le_one`,
  `multinomialMultiplicity_le_mul_log_pow`, `isBigO_multinomialMultiplicity_log_pow`.
- Lemma 2 (`\label{lem:1}`, lines 279--300): `sum_pow_le_multinomial_mul_pow`,
  `div_pow_le_multinomial`.

## Formalization Notes

None.
-/

@[expose] public section

open Nat
open scoped BigOperators

namespace Papers.arxiv_2107_09107

/-! ### 1. Core multinomial multiplicity definitions and finiteness -/

/-- The set of $k$-tuples $m : \mathrm{Fin}\, k \to \mathbb{N}$ whose multinomial coefficient
$\binom{\sum_i m_i}{m_0, \ldots, m_{k-1}}$ equals $a$. -/
def multinomialSet (k a : ℕ) : Set (Fin k → ℕ) :=
  {m : Fin k → ℕ | Nat.multinomial Finset.univ m = a}

/-- Unfolding identity for `Nat.multinomialSet`. -/
theorem multinomialSet_def (k a : ℕ) :
    multinomialSet k a = {m : Fin k → ℕ | Nat.multinomial Finset.univ m = a} :=
  rfl

/-- Membership characterization for `Nat.multinomialSet`. -/
@[simp, grind =]
theorem mem_multinomialSet {k a : ℕ} {m : Fin k → ℕ} :
    m ∈ multinomialSet k a ↔ Nat.multinomial Finset.univ m = a :=
  Iff.rfl

/-- Computable finset of $k$-tuples in $\{0, \ldots, a\}^k$ whose multinomial coefficient equals
$a$; coincides with `Nat.multinomialSet k a` whenever $1 < a$. -/
def multinomialFinset (k a : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic a).filter
    (fun m ↦ Nat.multinomial Finset.univ m = a)

/-- Unfolding identity for `Nat.multinomialFinset`. -/
theorem multinomialFinset_def (k a : ℕ) :
    multinomialFinset k a =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.Iic a).filter
        (fun m ↦ Nat.multinomial Finset.univ m = a) :=
  rfl

/-- Factorial identity $\binom{\sum_i m_i}{m_0, \ldots, m_{k-1}} \prod_i m_i! = (\sum_i m_i)!$ for
multinomial coefficients over `Fin k`. -/
theorem multinomial_univ_mul_prod_factorial {k : ℕ} (m : Fin k → ℕ) :
    Nat.multinomial Finset.univ m * ∏ i, (m i).factorial = (∑ i, m i).factorial := by
  rw [mul_comm, Nat.multinomial_spec]

private lemma multinomial_univ_eq_choose_mul_erase {k : ℕ} (m : Fin k → ℕ) (j : Fin k) :
    Nat.multinomial Finset.univ m =
      (∑ i, m i).choose (m j) * Nat.multinomial (Finset.univ.erase j) m := by
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ j)]
  rw [Nat.multinomial_insert (Finset.notMem_erase j Finset.univ),
    Finset.add_sum_erase _ _ (Finset.mem_univ j)]

/-- Every single-coordinate binomial slice $\binom{\sum_i m_i}{m_j}$ bounds the full multinomial
coefficient $\binom{\sum_i m_i}{m_0, \ldots, m_{k-1}}$ from below. -/
theorem choose_le_multinomial_univ {k : ℕ} (m : Fin k → ℕ) (j : Fin k) :
    (∑ i, m i).choose (m j) ≤ Nat.multinomial Finset.univ m := by
  rw [multinomial_univ_eq_choose_mul_erase m j]
  exact Nat.le_mul_of_pos_right _ (Nat.multinomial_pos _ _)

/-- A $k$-term multinomial coefficient equals $1$ if and only if at most one coordinate of $m$ is
nonzero. -/
theorem multinomial_eq_one_iff {k : ℕ} {m : Fin k → ℕ} :
    Nat.multinomial Finset.univ m = 1 ↔ ∀ i j : Fin k, i ≠ j → m i = 0 ∨ m j = 0 := by
  constructor
  · intro hm i j hij
    by_contra hne
    push Not at hne
    rcases hne with ⟨hmi, hmj⟩
    have hsum : m i + m j ≤ ∑ l, m l :=
      (Finset.sum_pair (f := m) hij) ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ {i, j})
    have hch : ∑ l, m l ≤ (∑ l, m l).choose (m i) :=
      le_choose_of_one_le_of_lt (Nat.pos_of_ne_zero hmi) (by omega)
    have hle : (∑ l, m l).choose (m i) ≤ 1 := hm ▸ choose_le_multinomial_univ m i
    omega
  · intro h
    by_cases hall : ∀ i : Fin k, m i = 0
    · have hspec := multinomial_univ_mul_prod_factorial m
      simp only [hall, Finset.sum_const_zero, Nat.factorial_zero, Finset.prod_const_one,
        mul_one] at hspec
      exact hspec
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hsingle : m = Pi.single i₀ (m i₀) := by
        ext j
        by_cases hj : j = i₀
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj, (h i₀ j (Ne.symm hj)).resolve_left hi₀]
      rw [hsingle, Nat.multinomial_single]

/-- Whenever a $k$-term multinomial coefficient strictly exceeds $1$, the coordinate sum
$\sum_i m_i$ is at most the multinomial coefficient itself. -/
theorem sum_le_multinomial_of_one_lt {k : ℕ} {m : Fin k → ℕ}
    (hm : 1 < Nat.multinomial Finset.univ m) :
    ∑ i, m i ≤ Nat.multinomial Finset.univ m := by
  have hne1 : ¬ ∀ i j : Fin k, i ≠ j → m i = 0 ∨ m j = 0 :=
    mt multinomial_eq_one_iff.mpr (Nat.ne_of_gt hm)
  push Not at hne1
  rcases hne1 with ⟨i, j, hij, hmi, hmj⟩
  have hsum : m i + m j ≤ ∑ l, m l :=
    (Finset.sum_pair (f := m) hij) ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ {i, j})
  exact (le_choose_of_one_le_of_lt (Nat.pos_of_ne_zero hmi) (by omega)).trans
    (choose_le_multinomial_univ m i)

/-- For every integer $a > 1$, the coercion of `Nat.multinomialFinset k a` to a set equals
`Nat.multinomialSet k a`. -/
theorem coe_multinomialFinset_of_one_lt {k a : ℕ} (ha : 1 < a) :
    (multinomialFinset k a : Set (Fin k → ℕ)) = multinomialSet k a := by
  ext m
  simp only [multinomialFinset_def, Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_Iic, mem_multinomialSet]
  exact ⟨And.right, fun hm ↦ ⟨fun i ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
      (hm ▸ sum_le_multinomial_of_one_lt (hm.symm ▸ ha)), hm⟩⟩

/-- Membership characterization for `Nat.multinomialFinset` when $1 < a$. -/
@[simp, grind =]
theorem mem_multinomialFinset_of_one_lt {k a : ℕ} (ha : 1 < a) {m : Fin k → ℕ} :
    m ∈ multinomialFinset k a ↔ Nat.multinomial Finset.univ m = a := by
  rw [← Finset.mem_coe, coe_multinomialFinset_of_one_lt ha, mem_multinomialSet]

/-- For every integer $a > 1$, the set `Nat.multinomialSet k a` is finite. -/
theorem finite_multinomialSet_of_one_lt {k a : ℕ} (ha : 1 < a) :
    (multinomialSet k a).Finite := by
  rw [← coe_multinomialFinset_of_one_lt ha]
  exact Finset.finite_toSet _

/-- The $k$-term multinomial multiplicity function $N_k(a)$, defined as the cardinality of
`Nat.multinomialSet k a`. -/
noncomputable def multinomialMultiplicity (k a : ℕ) : ℕ :=
  (multinomialSet k a).ncard

/-- Unfolding identity for `Nat.multinomialMultiplicity`. -/
theorem multinomialMultiplicity_def (k a : ℕ) :
    multinomialMultiplicity k a = (multinomialSet k a).ncard :=
  rfl

/-- For $a > 1$, `Nat.multinomialMultiplicity k a` equals the cardinality of the computable finset
`Nat.multinomialFinset k a`. -/
theorem multinomialMultiplicity_eq_card_multinomialFinset {k a : ℕ} (ha : 1 < a) :
    multinomialMultiplicity k a = (multinomialFinset k a).card := by
  rw [multinomialMultiplicity_def, ← coe_multinomialFinset_of_one_lt ha, Set.ncard_coe_finset]

/-- For $a > 1$, the extended cardinality of `Nat.multinomialSet k a` agrees with
`Nat.multinomialMultiplicity k a`. -/
theorem encard_multinomialSet_of_one_lt {k a : ℕ} (ha : 1 < a) :
    (multinomialSet k a).encard = multinomialMultiplicity k a := by
  rw [multinomialMultiplicity_def, (finite_multinomialSet_of_one_lt ha).cast_ncard_eq]

/-- No multinomial coefficient equals $0$: $N_k(0) = 0$ for all $k$. -/
@[simp, grind =]
theorem multinomialMultiplicity_zero (k : ℕ) : multinomialMultiplicity k 0 = 0 := by
  rw [multinomialMultiplicity_def]
  have hemp : multinomialSet k 0 = ∅ := by
    ext m; simp [Nat.ne_of_gt (Nat.multinomial_pos Finset.univ m)]
  rw [hemp, Set.ncard_empty]

/-- For $a > 1$, there are no $0$-term multinomial coefficients equal to $a$: $N_0(a) = 0$. -/
theorem multinomialMultiplicity_zero_dim {a : ℕ} (ha : 1 < a) :
    multinomialMultiplicity 0 a = 0 := by
  rw [multinomialMultiplicity_def]
  have hemp : multinomialSet 0 a = ∅ := by ext m; simp [Nat.ne_of_lt ha]
  rw [hemp, Set.ncard_empty]

/-- For $a > 1$, there are no $1$-term multinomial coefficients equal to $a$: $N_1(a) = 0$. -/
theorem multinomialMultiplicity_one_dim {a : ℕ} (ha : 1 < a) :
    multinomialMultiplicity 1 a = 0 := by
  rw [multinomialMultiplicity_def]
  have hemp : multinomialSet 1 a = ∅ := by ext m; simp [Nat.ne_of_lt ha]
  rw [hemp, Set.ncard_empty]

/-! ### 2. Infinitude at $a = 1$, agreement $N_2(a) = N(a)$, and simplex monotonicity -/

/-- For every $k \ge 1$, infinitely many $k$-tuples have multinomial coefficient equal to $1$. -/
theorem infinite_multinomialSet_one {k : ℕ} (hk : 1 ≤ k) :
    (multinomialSet k 1).Infinite := by
  let i₀ : Fin k := ⟨0, hk⟩
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ Pi.single i₀ n)
    (fun n₁ n₂ h ↦ by simpa using congrFun h i₀) (fun n ↦ by simp [Nat.multinomial_single])

/-- For every $k \ge 1$, `Nat.multinomialSet k 1` has infinite extended cardinality $\top$. -/
theorem encard_multinomialSet_one {k : ℕ} (hk : 1 ≤ k) :
    (multinomialSet k 1).encard = ⊤ :=
  (infinite_multinomialSet_one hk).encard_eq

/-- Because `Nat.multinomialSet k 1` is infinite for $k \ge 1$, its `Set.ncard`-based multiplicity
`Nat.multinomialMultiplicity k 1` evaluates to $0$. -/
@[simp, grind =]
theorem multinomialMultiplicity_one_right {k : ℕ} (hk : 1 ≤ k) :
    multinomialMultiplicity k 1 = 0 := by
  rw [multinomialMultiplicity_def]
  exact (infinite_multinomialSet_one hk).ncard

/-- The $2$-term multinomial multiplicity $N_2(a)$ coincides with Singmaster's interior binomial
multiplicity $N(a)$ for every natural number $a$. -/
theorem multinomialMultiplicity_two_eq_pascalMultiplicity (a : ℕ) :
    multinomialMultiplicity 2 a = pascalMultiplicity a := by
  rcases a with _ | _ | b
  · simp
  · simp
  · rw [multinomialMultiplicity_def, pascalMultiplicity_def]
    have hbin : ∀ m : Fin 2 → ℕ, Nat.multinomial Finset.univ m = (m 0 + m 1).choose (m 0) := by
      intro m
      have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by ext x; fin_cases x <;> simp
      rw [huniv, Nat.binomial_eq_choose (by decide : (0 : Fin 2) ≠ 1)]
    refine Set.BijOn.ncard_eq (f := fun m : Fin 2 → ℕ ↦ (m 0 + m 1, m 0)) ⟨?_, ?_, ?_⟩
    · intro m hm
      rw [mem_multinomialSet, hbin] at hm
      rw [mem_pascalPairSet]
      dsimp only
      have hm0 : m 0 ≠ 0 := fun h0 ↦ by rw [h0, Nat.choose_zero_right] at hm; omega
      have hm1 : m 1 ≠ 0 := fun h1 ↦ by rw [h1, add_zero, Nat.choose_self] at hm; omega
      exact ⟨by omega, by omega, hm⟩
    · intro m₁ _ m₂ _ heq
      simp only [Prod.mk.injEq] at heq
      exact funext (Fin.forall_fin_two.mpr ⟨heq.2, by omega⟩)
    · rintro ⟨n, r⟩ hp
      rw [mem_pascalPairSet] at hp
      rcases hp with ⟨_, hrn, hch⟩
      refine ⟨![r, n - r], ?_, by simp [Nat.add_sub_of_le hrn.le]⟩
      rw [mem_multinomialSet, hbin]
      simpa [Nat.add_sub_of_le hrn.le] using hch

/-- Eight $2$-term multinomial coefficients equal $3003$: $N_2(3003) = 8$. -/
theorem multinomialMultiplicity_two_3003 : multinomialMultiplicity 2 3003 = 8 := by
  rw [multinomialMultiplicity_two_eq_pascalMultiplicity, pascalMultiplicity_3003]

/-- Infinitely many integers $a > 1$ admit at least six representations as $2$-term multinomial
coefficients. -/
theorem infinite_setOf_six_le_multinomialMultiplicity_two :
    {a : ℕ | 1 < a ∧ 6 ≤ multinomialMultiplicity 2 a}.Infinite := by
  refine infinite_setOf_six_le_pascalMultiplicity.mono fun a ha ↦ ?_
  simp only [Set.mem_ofPred_eq] at ha ⊢
  rw [multinomialMultiplicity_two_eq_pascalMultiplicity]
  refine ⟨?_, ha⟩
  by_contra hle
  interval_cases a <;> simp_all

/-- Splitting off the last coordinate of a $(k + 1)$-tuple factors its multinomial coefficient as
$\binom{\sum_i m_i + \ell}{\ell}$ times the $k$-term multinomial coefficient of $m$. -/
theorem multinomial_snoc {k : ℕ} (m : Fin k → ℕ) (last : ℕ) :
    Nat.multinomial Finset.univ (Fin.snoc m last) =
      (∑ i, m i + last).choose last * Nat.multinomial Finset.univ m := by
  let v : Fin (k + 1) → ℕ := Fin.snoc m last
  have hsum : ∑ i : Fin (k + 1), v i = ∑ i, m i + last := by
    simp [v, Fin.sum_univ_castSucc]
  have hprod : ∏ i : Fin (k + 1), (v i).factorial = (∏ i, (m i).factorial) * last.factorial := by
    simp [v, Fin.prod_univ_castSucc]
  have hpos : 0 < ∏ i : Fin (k + 1), (v i).factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  change Nat.multinomial Finset.univ v * ∏ i, (v i).factorial = _
  rw [multinomial_univ_mul_prod_factorial, hsum, hprod,
    ← Nat.add_choose_mul_factorial_mul_factorial (∑ i, m i) last,
    ← multinomial_univ_mul_prod_factorial m]
  ring

/-- Appending a zero coordinate preserves the multinomial coefficient, embedding Pascal's
$k$-simplex into Pascal's $(k + 1)$-simplex. -/
theorem multinomial_snoc_zero {k : ℕ} (m : Fin k → ℕ) :
    Nat.multinomial Finset.univ (Fin.snoc m 0) = Nat.multinomial Finset.univ m := by
  simp [multinomial_snoc]

/-- For every $a > 1$, the multinomial multiplicity $N_k(a)$ is nondecreasing in dimension $k$. -/
theorem multinomialMultiplicity_le_succ {k a : ℕ} (ha : 1 < a) :
    multinomialMultiplicity k a ≤ multinomialMultiplicity (k + 1) a := by
  rw [multinomialMultiplicity_def, multinomialMultiplicity_def]
  refine Set.ncard_le_ncard_of_injOn (fun m : Fin k → ℕ ↦ Fin.snoc m 0)
    (fun m hm ↦ by simpa [multinomial_snoc_zero] using hm)
    (fun m₁ _ m₂ _ heq ↦ funext fun i ↦ by simpa using congrFun heq i.castSucc)
    (finite_multinomialSet_of_one_lt ha)

private lemma multinomialMultiplicity_mono_left {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hle : k₁ ≤ k₂)
    (a : ℕ) : multinomialMultiplicity k₁ a ≤ multinomialMultiplicity k₂ a := by
  rcases a with _ | _ | b
  · simp
  · rw [multinomialMultiplicity_one_right hk₁, multinomialMultiplicity_one_right (hk₁.trans hle)]
  · induction k₂, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (multinomialMultiplicity_le_succ (by omega))

/-- Boundedness $N_2(a) = O(1)$ as $a \to \infty$ is equivalent to `Nat.SingmasterConjecture`. -/
theorem isBigO_multinomialMultiplicity_two_one_iff_singmasterConjecture :
    ((fun a : ℕ ↦ (multinomialMultiplicity 2 a : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) ↔
      SingmasterConjecture := by
  rw [singmasterConjecture_iff]
  constructor
  · intro h
    rw [Asymptotics.isBigO_iff] at h
    rcases h with ⟨c, hc⟩
    rw [Filter.eventually_atTop] at hc
    rcases hc with ⟨N, hN⟩
    obtain ⟨K, hK⟩ := exists_nat_ge c
    let M := (Finset.range N).sup pascalMultiplicity
    refine ⟨max M K, fun a ↦ ?_⟩
    by_cases ha : a < N
    · exact (Finset.le_sup (f := pascalMultiplicity) (Finset.mem_range.mpr ha)).trans
        (le_max_left _ _)
    · have hbound := hN a (by omega)
      rw [multinomialMultiplicity_two_eq_pascalMultiplicity,
        Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one] at hbound
      have haK : pascalMultiplicity a ≤ K := by exact_mod_cast hbound.trans hK
      exact haK.trans (le_max_right _ _)
  · rintro ⟨C, hC⟩
    refine Asymptotics.IsBigO.of_bound (C : ℝ) (Filter.Eventually.of_forall fun a ↦ ?_)
    rw [multinomialMultiplicity_two_eq_pascalMultiplicity,
      Real.norm_of_nonneg (Nat.cast_nonneg _), norm_one, mul_one]
    exact_mod_cast hC a

/-- Monotonicity of bounded multinomial multiplicity across dimensions: if $2 \le k_1 \le k_2$ and
$N_{k_2}(a) = O(1)$, then $N_{k_1}(a) = O(1)$. -/
theorem isBigO_multinomialMultiplicity_one_mono {k₁ k₂ : ℕ} (hk₁ : 2 ≤ k₁) (hle : k₁ ≤ k₂)
    (h : (fun a : ℕ ↦ (multinomialMultiplicity k₂ a : ℝ)) =O[Filter.atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) :
    (fun a : ℕ ↦ (multinomialMultiplicity k₁ a : ℝ)) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.trans ?_ h
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun a ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast multinomialMultiplicity_mono_left (Nat.one_le_of_lt hk₁) hle a

/-! ### 3. Two-support tuples, $N_k(2) = \binom{k}{2}$, and the $k(k - 1)$ lower bound -/

/-- The $k$-tuple taking value $u$ at coordinate $i$, value $v$ at coordinate $j$ (when $j \ne i$),
and $0$ elsewhere. -/
def twoSupportTuple (k : ℕ) (i j : Fin k) (u v : ℕ) : Fin k → ℕ :=
  fun l ↦ if l = i then u else if l = j then v else 0

/-- Unfolding identity for `Nat.twoSupportTuple`. -/
theorem twoSupportTuple_def (k : ℕ) (i j : Fin k) (u v : ℕ) :
    twoSupportTuple k i j u v = fun l ↦ if l = i then u else if l = j then v else 0 :=
  rfl

/-- Coordinate evaluation of `Nat.twoSupportTuple`. -/
@[simp, grind =]
theorem twoSupportTuple_apply (k : ℕ) (i j : Fin k) (u v : ℕ) (l : Fin k) :
    twoSupportTuple k i j u v l = if l = i then u else if l = j then v else 0 :=
  rfl

/-- For distinct coordinates $i \ne j$, the sum of entries of `Nat.twoSupportTuple k i j u v`
equals $u + v$. -/
theorem sum_twoSupportTuple {k : ℕ} {i j : Fin k} (hij : i ≠ j) (u v : ℕ) :
    ∑ l, twoSupportTuple k i j u v l = u + v := by
  rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin k))), Finset.sum_pair hij]
  · simp [hij.symm]
  · intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    simp [hl.1, hl.2]

/-- For distinct coordinates $i \ne j$, the multinomial coefficient of
`Nat.twoSupportTuple k i j u v` equals $\binom{u + v}{u}$. -/
theorem multinomial_twoSupportTuple {k : ℕ} {i j : Fin k} (hij : i ≠ j) (u v : ℕ) :
    Nat.multinomial Finset.univ (twoSupportTuple k i j u v) = (u + v).choose u := by
  have heq : Nat.multinomial ({i, j} : Finset (Fin k)) (twoSupportTuple k i j u v) =
      Nat.multinomial Finset.univ (twoSupportTuple k i j u v) := by
    refine Nat.multinomial_congr_of_sdiff (Finset.subset_univ _) (fun l hl ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      not_or, true_and] at hl
    simp [hl.1, hl.2]
  rw [← heq, Nat.binomial_eq_choose hij]
  simp [hij.symm]

/-- For distinct coordinates $i \ne j$ and $a \ge 1$, the tuple with entries $a - 1$ at $i$, $1$ at
$j$, and $0$ elsewhere has multinomial coefficient $a$. -/
theorem multinomial_twoSupportTuple_sub_one {k a : ℕ} {i j : Fin k} (hij : i ≠ j) (ha : 1 ≤ a) :
    Nat.multinomial Finset.univ (twoSupportTuple k i j (a - 1) 1) = a := by
  rw [multinomial_twoSupportTuple hij, Nat.sub_add_cancel ha, Nat.choose_symm ha,
    Nat.choose_one_right]

/-- For every $k \in \mathbb{N}$, the integer $2$ occurs $\binom{k}{2}$ times as a $k$-term
multinomial coefficient: $N_k(2) = \binom{k}{2}$. -/
theorem multinomialMultiplicity_two_arg {k : ℕ} :
    multinomialMultiplicity k 2 = k.choose 2 := by
  rw [multinomialMultiplicity_eq_card_multinomialFinset (by decide : 1 < 2)]
  have hcard : (Finset.powersetCard 2 (Finset.univ : Finset (Fin k))).card = k.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hstruct : ∀ m : Fin k → ℕ, Nat.multinomial Finset.univ m = 2 →
      ∑ l, m l = 2 ∧ ∀ l, m l = 0 ∨ m l = 1 := by
    intro m hm
    have hsum_le : ∑ l, m l ≤ 2 := hm ▸ sum_le_multinomial_of_one_lt (hm.symm ▸ by decide)
    have hspec := multinomial_univ_mul_prod_factorial m
    rw [hm] at hspec
    have hsum2 : ∑ l, m l = 2 := by
      have hne0 : ∑ l, m l ≠ 0 := fun h0 ↦ by rw [h0, Nat.factorial_zero] at hspec; omega
      have hne1 : ∑ l, m l ≠ 1 := fun h1 ↦ by rw [h1, Nat.factorial_one] at hspec; omega
      omega
    rw [hsum2, show (2 : ℕ).factorial = 2 by decide] at hspec
    have hprod1 : ∏ l, (m l).factorial = 1 := by omega
    rw [Finset.prod_eq_one_iff] at hprod1
    refine ⟨hsum2, fun l ↦ ?_⟩
    have hle : m l ≤ 2 :=
      hsum2 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
    have hfl := hprod1 l (Finset.mem_univ l)
    interval_cases m l <;> simp_all
  rw [← hcard]
  refine Finset.card_bij (fun m _ ↦ Finset.univ.filter (fun l ↦ m l = 1))
    (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) (fun S hS ↦ ?_)
  · rw [mem_multinomialFinset_of_one_lt (by decide : 1 < 2)] at hm
    rcases hstruct m hm with ⟨hsum2, h01⟩
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_filter, ← hsum2]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rcases h01 l with h | h <;> simp [h]
  · rw [mem_multinomialFinset_of_one_lt (by decide : 1 < 2)] at hm₁ hm₂
    ext l
    have hiff : m₁ l = 1 ↔ m₂ l = 1 := by
      simpa [Finset.mem_filter] using Finset.ext_iff.mp heq l
    rcases (hstruct m₁ hm₁).2 l with h1 | h1 <;>
      rcases (hstruct m₂ hm₂).2 l with h2 | h2 <;> omega
  · rw [Finset.mem_powersetCard] at hS
    refine ⟨fun l ↦ if l ∈ S then 1 else 0, ?_, by ext l; simp⟩
    rw [mem_multinomialFinset_of_one_lt (by decide : 1 < 2)]
    have hspec := multinomial_univ_mul_prod_factorial (fun l : Fin k ↦ if l ∈ S then 1 else 0)
    have hsum : (∑ l : Fin k, if l ∈ S then 1 else 0) = 2 := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, hS.2]
    have hprod : (∏ l : Fin k, (if l ∈ S then 1 else 0).factorial) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> rfl
    rw [hsum, hprod, mul_one] at hspec
    exact hspec

/-- For every $k \ge 2$ and $a > 2$, there are at least $k(k - 1)$ representations of $a$ as a
$k$-term multinomial coefficient, given by permutations of $(a - 1, 1, 0, \ldots, 0)$. -/
theorem mul_sub_one_le_multinomialMultiplicity {k a : ℕ} (hk : 2 ≤ k) (ha : 2 < a) :
    k * (k - 1) ≤ multinomialMultiplicity k a := by
  rw [multinomialMultiplicity_eq_card_multinomialFinset (by omega : 1 < a)]
  have hoff : (Finset.univ : Finset (Fin k)).offDiag.card = k * (k - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    set r := k - 1
    have hr : k = r + 1 := (Nat.sub_add_cancel (Nat.one_le_of_lt hk)).symm
    rw [hr, show (r + 1) * (r + 1) = r * (r + 1) + (r + 1) by ring, Nat.add_sub_cancel, mul_comm]
  rw [← hoff]
  refine Finset.card_le_card_of_injOn (fun p : Fin k × Fin k ↦ twoSupportTuple k p.1 p.2 (a - 1) 1)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_offDiag] at hp
    rw [Finset.mem_coe, mem_multinomialFinset_of_one_lt (by omega : 1 < a)]
    exact multinomial_twoSupportTuple_sub_one hp.2.2 (by omega)
  · rw [Finset.mem_coe, Finset.mem_offDiag] at hp₁ hp₂
    have hi : p₁.1 = p₂.1 := by
      have h1 := congrFun heq p₁.1
      simp only [twoSupportTuple_apply, ↓reduceIte] at h1
      split_ifs at h1 with h12 <;> first | exact h12 | omega
    have hj : p₁.2 = p₂.2 := by
      have h2 := congrFun heq p₁.2
      have hne1 : p₁.2 ≠ p₁.1 := hp₁.2.2.symm
      have hne2 : p₁.2 ≠ p₂.1 := hi ▸ hne1
      simp only [twoSupportTuple_apply, hne1, hne2, ↓reduceIte] at h2
      split_ifs at h2 with h22
      exact h22
    exact Prod.ext hi hj

/-- For $k \ge 2$ and $a > 1$, the inequality $N_k(a) < k(k - 1)$ holds if and only if $a = 2$. -/
theorem multinomialMultiplicity_lt_mul_sub_one_iff {k a : ℕ} (hk : 2 ≤ k) (ha : 1 < a) :
    multinomialMultiplicity k a < k * (k - 1) ↔ a = 2 := by
  constructor
  · intro hlt
    by_contra hne
    exact absurd (mul_sub_one_le_multinomialMultiplicity hk (by omega)) (not_le_of_gt hlt)
  · rintro rfl
    rw [multinomialMultiplicity_two_arg, Nat.choose_two_right]
    exact Nat.div_lt_self (Nat.mul_pos (by omega) (by omega)) (by decide)

/-! ### 4. Permutation invariance, coordinate monotonicity, power bound, and $O((\log a)^{k-1})$ -/

/-- Permuting the coordinates of $m : \mathrm{Fin}\, k \to \mathbb{N}$ leaves its multinomial
coefficient unchanged. -/
theorem multinomial_comp_equiv {k : ℕ} (σ : Equiv.Perm (Fin k)) (m : Fin k → ℕ) :
    Nat.multinomial Finset.univ (m ∘ σ) = Nat.multinomial Finset.univ m := by
  have hsum : ∑ i, (m ∘ σ) i = ∑ i, m i := Equiv.sum_comp σ m
  have hprod : ∏ i, ((m ∘ σ) i).factorial = ∏ i, (m i).factorial :=
    Equiv.prod_comp σ fun n ↦ (m n).factorial
  have hpos : 0 < ∏ i, (m i).factorial := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [← hprod, multinomial_univ_mul_prod_factorial, hprod, multinomial_univ_mul_prod_factorial,
    hsum]

/-- Incrementing coordinate $j$ of $m$ by $1$ multiplies the multinomial coefficient by
$(\sum_i m_i + 1) / (m_j + 1)$, expressed in multiplication form without division. -/
theorem multinomial_update_succ {k : ℕ} (m : Fin k → ℕ) (j : Fin k) :
    Nat.multinomial Finset.univ (Function.update m j (m j + 1)) * (m j + 1) =
      (∑ i, m i + 1) * Nat.multinomial Finset.univ m := by
  have hpos : 0 < ∏ i, (m i).factorial := Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have hsum : ∑ i, Function.update m j (m j + 1) i = ∑ i, m i + 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    have herase : ∑ i ∈ Finset.univ.erase j, Function.update m j (m j + 1) i =
        ∑ i ∈ Finset.univ.erase j, m i :=
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    rw [herase, add_right_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hprod : ∏ i, (Function.update m j (m j + 1) i).factorial =
      (m j + 1) * ∏ i, (m i).factorial := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self, Nat.factorial_succ]
    have herase : ∏ i ∈ Finset.univ.erase j, (Function.update m j (m j + 1) i).factorial =
        ∏ i ∈ Finset.univ.erase j, (m i).factorial :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [herase, mul_assoc, Finset.mul_prod_erase Finset.univ (fun i ↦ (m i).factorial)
      (Finset.mem_univ j)]
  calc
    Nat.multinomial Finset.univ (Function.update m j (m j + 1)) * (m j + 1) *
        ∏ i, (m i).factorial
        = Nat.multinomial Finset.univ (Function.update m j (m j + 1)) *
            ∏ i, (Function.update m j (m j + 1) i).factorial := by rw [mul_assoc, ← hprod]
    _ = (∑ i, m i + 1).factorial := by rw [multinomial_univ_mul_prod_factorial, hsum]
    _ = (∑ i, m i + 1) * (∑ i, m i).factorial := Nat.factorial_succ _
    _ = (∑ i, m i + 1) * Nat.multinomial Finset.univ m * ∏ i, (m i).factorial := by
        rw [← multinomial_univ_mul_prod_factorial, mul_assoc]

/-- Whenever some other coordinate $j \ne i$ satisfies $m_j > 0$, the multinomial coefficient is
strictly increasing as a function of the $i$-th coordinate. -/
theorem strictMono_multinomial_update {k : ℕ} {m : Fin k → ℕ} {i j : Fin k} (hij : i ≠ j)
    (hmj : 0 < m j) :
    StrictMono (fun t ↦ Nat.multinomial Finset.univ (Function.update m i t)) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  set m' := Function.update m i t
  have hstep : Nat.multinomial Finset.univ (Function.update m i (t + 1)) * (t + 1) =
      (∑ l, m' l + 1) * Nat.multinomial Finset.univ m' := by
    have hupd : Function.update m' i (m' i + 1) = Function.update m i (t + 1) := by simp [m']
    simpa [hupd, m'] using multinomial_update_succ m' i
  have hsum : t + m j ≤ ∑ l, m' l := by
    have hp : m' i + m' j = t + m j := by simp [m', hij.symm]
    rw [← hp, ← Finset.sum_pair hij]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ {i, j})
  have hlt : Nat.multinomial Finset.univ m' * (t + 1) <
      Nat.multinomial Finset.univ (Function.update m i (t + 1)) * (t + 1) := by
    rw [hstep, mul_comm (Nat.multinomial Finset.univ m')]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.multinomial_pos _ _)
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- For $a > 1$ and fixed values of all coordinates except $i$, at most one value of the $i$-th
coordinate yields multinomial coefficient $a$. -/
theorem subsingleton_multinomial_update_eq {k a : ℕ} (ha : 1 < a) (m : Fin k → ℕ) (i : Fin k) :
    {t : ℕ | Nat.multinomial Finset.univ (Function.update m i t) = a}.Subsingleton := by
  intro t₁ ht₁ t₂ ht₂
  simp only [Set.mem_ofPred_eq] at ht₁ ht₂
  have hex : ∃ j : Fin k, i ≠ j ∧ 0 < m j := by
    by_contra hno
    push Not at hno
    have h1 : Nat.multinomial Finset.univ (Function.update m i t₁) = 1 := by
      refine multinomial_eq_one_iff.mpr fun u v huv ↦ ?_
      by_cases hui : u = i
      · right
        have hvi : i ≠ v := fun h ↦ huv (hui.trans h)
        simp [Function.update_of_ne hvi.symm, Nat.eq_zero_of_le_zero (hno v hvi)]
      · left
        simp [Function.update_of_ne hui, Nat.eq_zero_of_le_zero (hno u (Ne.symm hui))]
    omega
  rcases hex with ⟨j, hij, hmj⟩
  exact (strictMono_multinomial_update hij hmj).injective (ht₁.trans ht₂.symm)

/-- Cardinality form of unique coordinate recovery: for $a > 1$, the set of values of the $i$-th
coordinate yielding multinomial coefficient $a$ has `Set.ncard` at most $1$. -/
theorem ncard_multinomial_update_eq_le_one {k a : ℕ} (ha : 1 < a) (m : Fin k → ℕ) (i : Fin k) :
    {t : ℕ | Nat.multinomial Finset.univ (Function.update m i t) = a}.ncard ≤ 1 := by
  rcases (subsingleton_multinomial_update_eq ha m i).eq_empty_or_singleton with h | ⟨t, h⟩ <;>
    simp [h]

/-- Exponential lower bound $2^{m_i} \le \binom{\sum_l m_l}{m_0, \ldots, m_{k-1}}$ whenever $m_i$
is at most another coordinate $m_j$ ($i \ne j$). -/
theorem two_pow_le_multinomial_of_le_other {k : ℕ} {m : Fin k → ℕ} {i j : Fin k} (hij : i ≠ j)
    (hle : m i ≤ m j) :
    2 ^ m i ≤ Nat.multinomial Finset.univ m := by
  have hsum : 2 * m i ≤ ∑ l, m l :=
    (by omega : 2 * m i ≤ m i + m j).trans
      ((Finset.sum_pair (f := m) hij) ▸ Finset.sum_le_sum_of_subset (Finset.subset_univ {i, j}))
  exact (two_pow_le_choose_two_mul (m i)).trans
    ((Nat.choose_le_choose (m i) hsum).trans (choose_le_multinomial_univ m i))

/-- Base-$2$ logarithmic upper bound $m_i \le \lfloor \log_2 M \rfloor$ on any coordinate dominated
by another coordinate $m_j$ ($i \ne j$) when the multinomial coefficient is at most $M \ge 1$. -/
theorem le_log_two_of_le_other_of_multinomial_le {k M : ℕ} {m : Fin k → ℕ} {i j : Fin k}
    (hM : 1 ≤ M) (hij : i ≠ j) (hle : m i ≤ m j) (hm : Nat.multinomial Finset.univ m ≤ M) :
    m i ≤ Nat.log 2 M :=
  (Nat.le_log_iff_pow_le (by decide : 1 < 2) (Nat.ne_of_gt hM)).mpr
    ((two_pow_le_multinomial_of_le_other hij hle).trans hm)

/-- Cleared-denominator power bound $(\sum_i m_i)^{m_j} \le \binom{\sum_i m_i}{m_0, \ldots, m_{k-1}}
\cdot m_j^{m_j}$ for every coordinate $j$. -/
theorem sum_pow_le_multinomial_mul_pow {k : ℕ} (m : Fin k → ℕ) (j : Fin k) :
    (∑ i, m i) ^ m j ≤ Nat.multinomial Finset.univ m * m j ^ m j := by
  set S := ∑ i ∈ Finset.univ.erase j, m i
  suffices ∀ t : ℕ, (S + t) ^ t ≤
      Nat.multinomial Finset.univ (Function.update m j t) * t ^ t by
    have hsum : S + m j = ∑ i, m i := by
      rw [add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simpa [hsum, Function.update_eq_self] using this (m j)
  intro t
  induction t with
  | zero => simp [Nat.one_le_iff_ne_zero, Nat.ne_of_gt (Nat.multinomial_pos _ _)]
  | succ t ih =>
    have hpos : 0 < t ^ t := by
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · simp
      · exact Nat.pow_pos ht
    have hsum_t : ∑ i, Function.update m j t i = S + t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self, add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
    have hstep : (S + t + 1) * Nat.multinomial Finset.univ (Function.update m j t) =
        Nat.multinomial Finset.univ (Function.update m j (t + 1)) * (t + 1) := by
      have h := multinomial_update_succ (Function.update m j t) j
      simp only [Function.update_self, Function.update_idem] at h
      rw [hsum_t] at h
      exact h.symm
    have hmul_pow : (S + t + 1) ^ t * t ^ t ≤ (S + t) ^ t * (t + 1) ^ t := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left (by nlinarith) t
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc
      (S + (t + 1)) ^ (t + 1) * t ^ t
          = (S + t + 1) * ((S + t + 1) ^ t * t ^ t) := by rw [← add_assoc, _root_.pow_succ']; ring
      _ ≤ (S + t + 1) * ((S + t) ^ t * (t + 1) ^ t) := Nat.mul_le_mul_left _ hmul_pow
      _ = (S + t + 1) * (S + t) ^ t * (t + 1) ^ t := by ring
      _ ≤ (S + t + 1) * (Nat.multinomial Finset.univ (Function.update m j t) * t ^ t) *
            (t + 1) ^ t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ih)
      _ = ((S + t + 1) * Nat.multinomial Finset.univ (Function.update m j t)) *
            (t + 1) ^ t * t ^ t := by ring
      _ = Nat.multinomial Finset.univ (Function.update m j (t + 1)) * (t + 1) ^ (t + 1) *
            t ^ t := by rw [hstep, _root_.pow_succ']; ring

/-- Real-valued ratio lower bound $(\frac{\sum_i m_i}{m_j})^{m_j} \le
\binom{\sum_i m_i}{m_0, \ldots, m_{k-1}}$ for every coordinate $j$ with $m_j \ge 1$. -/
theorem div_pow_le_multinomial {k : ℕ} (m : Fin k → ℕ) (j : Fin k) (hmj : 1 ≤ m j) :
    (((∑ i, m i : ℕ) : ℝ) / (m j : ℝ)) ^ m j ≤ (Nat.multinomial Finset.univ m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m j : ℝ) := by positivity
  rw [div_pow, div_le_iff₀ (pow_pos hm_pos (m j))]
  exact_mod_cast sum_pow_le_multinomial_mul_pow m j

/-- Quantitative upper bound $N_k(a) \le k (\lfloor \log_2 a \rfloor + 1)^{k - 1}$ for all $k \ge 2$
and $a > 1$. -/
theorem multinomialMultiplicity_le_mul_log_pow {k a : ℕ} (hk : 2 ≤ k) (ha : 1 < a) :
    multinomialMultiplicity k a ≤ k * (Nat.log 2 a + 1) ^ (k - 1) := by
  rw [multinomialMultiplicity_eq_card_multinomialFinset ha]
  let F : Fin k → Finset (Fin k → ℕ) :=
    fun j ↦ (multinomialFinset k a).filter (fun m ↦ ∀ i : Fin k, m i ≤ m j)
  have hcov : multinomialFinset k a ⊆ Finset.univ.biUnion F := by
    intro m hm
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rcases Finset.exists_max_image Finset.univ m hne with ⟨j, _, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨hm, fun i ↦ hj i (Finset.mem_univ i)⟩⟩
  have hFj : ∀ j : Fin k, (F j).card ≤ (Nat.log 2 a + 1) ^ (k - 1) := by
    intro j
    let s := (Finset.univ : Finset (Fin k)).erase j
    let T : Finset ({i : Fin k // i ∈ s} → ℕ) :=
      Fintype.piFinset fun _ ↦ Finset.Iic (Nat.log 2 a)
    have hTcard : T.card = (Nat.log 2 a + 1) ^ (k - 1) := by
      dsimp only [T, s]
      rw [Fintype.card_piFinset, Finset.prod_const, Nat.card_Iic, Finset.card_univ,
        Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        Fintype.card_fin]
    rw [← hTcard]
    refine Finset.card_le_card_of_injOn (fun m (i : {i : Fin k // i ∈ s}) ↦ m i.1)
      (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_)
    · rw [Finset.mem_coe, Finset.mem_filter, mem_multinomialFinset_of_one_lt ha] at hm
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun i ↦ Finset.mem_Iic.mpr (le_log_two_of_le_other_of_multinomial_le (by omega)
        (Finset.mem_erase.mp i.2).1 (hm.2 i.1) hm.1.le)
    · rw [Finset.mem_coe, Finset.mem_filter, mem_multinomialFinset_of_one_lt ha] at hm₁ hm₂
      have hoff : ∀ i : Fin k, i ≠ j → m₁ i = m₂ i := fun i hij ↦
        congrFun heq ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩
      have hupd2 : Function.update m₁ j (m₂ j) = m₂ := by
        ext i; by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij, hoff i hij]
      have h1 : m₁ j ∈ {t : ℕ | Nat.multinomial Finset.univ (Function.update m₁ j t) = a} := by
        simpa [Function.update_eq_self] using hm₁.1
      have h2 : m₂ j ∈ {t : ℕ | Nat.multinomial Finset.univ (Function.update m₁ j t) = a} := by
        simpa [hupd2] using hm₂.1
      rw [← hupd2, ← subsingleton_multinomial_update_eq ha m₁ j h1 h2, Function.update_eq_self]
  calc
    (multinomialFinset k a).card ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hcov
    _ ≤ ∑ j : Fin k, (F j).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, (Nat.log 2 a + 1) ^ (k - 1) := Finset.sum_le_sum fun j _ ↦ hFj j
    _ = k * (Nat.log 2 a + 1) ^ (k - 1) := by simp

/-- Logarithmic asymptotic upper bound $N_k(a) = O((\log a)^{k - 1})$ as $a \to \infty$ for every
fixed dimension $k \ge 2$. -/
theorem isBigO_multinomialMultiplicity_log_pow {k : ℕ} (hk : 2 ≤ k) :
    (fun a : ℕ ↦ (multinomialMultiplicity k a : ℝ)) =O[Filter.atTop]
      (fun a : ℕ ↦ (Real.log (a : ℝ)) ^ (k - 1)) := by
  refine Asymptotics.IsBigO.of_bound ((k : ℝ) * (2 / Real.log 2) ^ (k - 1)) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℕ)] with a ha
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_ge : Real.log (2 : ℝ) ≤ Real.log (a : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast ha)
  have hlog_nn : 0 ≤ Real.log (a : ℝ) := le_trans hlog2_pos.le hlog_ge
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (pow_nonneg hlog_nn _)]
  have hpow2 : ((2 ^ Nat.log 2 a : ℕ) : ℝ) ≤ (a : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : a ≠ 0)
  have hlog_nat : (Nat.log 2 a : ℝ) * Real.log 2 ≤ Real.log (a : ℝ) := by
    simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log (by positivity) hpow2
  have h1 : (Nat.log 2 a : ℝ) ≤ Real.log (a : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_nat
  have h2 : (1 : ℝ) ≤ Real.log (a : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlog_ge
  have heq : 2 / Real.log 2 * Real.log (a : ℝ) = 2 * (Real.log (a : ℝ) / Real.log 2) := by ring
  have hbase : (Nat.log 2 a : ℝ) + 1 ≤ 2 / Real.log 2 * Real.log (a : ℝ) := by linarith
  have hpow : ((Nat.log 2 a : ℝ) + 1) ^ (k - 1) ≤
      (2 / Real.log 2) ^ (k - 1) * (Real.log (a : ℝ)) ^ (k - 1) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase (k - 1)
  have hN : (multinomialMultiplicity k a : ℝ) ≤ (k : ℝ) * ((Nat.log 2 a : ℝ) + 1) ^ (k - 1) := by
    exact_mod_cast multinomialMultiplicity_le_mul_log_pow hk (by omega : 1 < a)
  exact (hN.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg k))).trans_eq (by ring)

end Papers.arxiv_2107_09107
