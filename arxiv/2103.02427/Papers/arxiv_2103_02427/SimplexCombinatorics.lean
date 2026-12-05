module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Galamo Monkam, "The generalization of
   Schr\"oder's theorem (1871): The multinomial theorem for formal power series under
   composition", arXiv:2103.02427 (v1), https://arxiv.org/abs/2103.02427. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02427.Defs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Combinatorial Identities for Simplex Sums and Decreasing Index Chains

This module formalizes the combinatorial identities used in the multinomial theorem for formal
power series under composition and its specialization to Schröder's theorem.

## Main declarations

* `Papers.arxiv_2103_02427.risingFactorialSum_mul`:
  $(\alpha + 1) \sum_{p=1}^n \prod_{j=0}^{\alpha-1} (p + j) = \prod_{j=0}^{\alpha} (n + j)$,
  together with zero-indexed, field-division, and factorial-binomial versions.
* `Papers.arxiv_2103_02427.nestedRangeSum_aux_const_one`:
  closed form $\binom{m + \alpha}{\alpha}$ for the $\alpha$-fold nested sum of $1$ with slack $m$.
* `Papers.arxiv_2103_02427.nestedRangeSum_const_one`:
  $\alpha$-fold nested sum of $1$ equals $\binom{n}{\alpha}$ over any semiring.
* `Papers.arxiv_2103_02427.simplexTuples`:
  flat `Finset (Fin α → ℕ)` of simplex tuples $\sum_m i_m + \alpha \le n$, with equivalence to
  `nestedRangeSum`.
* `Papers.arxiv_2103_02427.IsStrictDecrChain`,
  `Papers.arxiv_2103_02427.decreasingChain_gap_le`,
  `Papers.arxiv_2103_02427.decreasingChain_gap_sharp`:
  bounds on strictly decreasing chains $k = j_0 > j_1 > \cdots > j_{\alpha-1} \ge 2$,
  establishing $j_{m-1} - j_m \le k - \alpha$ and sharpness.

## Source correspondence

* `main.tex` (`arXiv:2103.02427v1`):
  - Section 6.0, Theorem 6.0.2 (``, `main.tex:361-368`): rising factorial sum.
  - Section 6.0, Lemma 6.0.1 (``, `main.tex:339-356, 400-450`) and Section 9.1
    (`main.tex:816-831`): $\alpha$-fold nested sum of $1$ equals $\binom{n}{\alpha}$.
  - Section 7.1 (`main.tex:558-582`): flat vs. nested representation of simplex sums.
  - Section 8.2, Lemma 8.2.1 (``, `main.tex:713-717`) and Remark 8.2.2
    (`main.tex:743-745`): decreasing-chain gap bound $j_{m-1} - j_m \le k - \alpha$ and sharpness.

## Formalization Notes

None in the statements formalized here. In the proof display of Lemma 6.0.1 (`main.tex:447`),
the descending numerator $n(n-1)\cdots(n-\alpha+1)$ is written with a sign typo as
$n(n+1)\cdots(n-\alpha+1)$; the surrounding steps (`main.tex:445, 449`) and the lemma itself
are correct.
-/

public section

namespace Papers.arxiv_2103_02427

open scoped BigOperators Nat

section RisingFactorialSum

private lemma prod_range_add_eq_ascFactorial (p α : ℕ) :
    (∏ j ∈ Finset.range α, (p + j)) = p.ascFactorial α := by
  induction α with
  | zero => simp
  | succ α ih =>
    rw [Finset.prod_range_succ, ih, Nat.ascFactorial_succ, mul_comm]

private lemma prod_range_add_one_eq_factorial_mul_choose (m α : ℕ) :
    (∏ j ∈ Finset.range α, (m + 1 + j)) = α ! * (m + α).choose α := by
  rw [prod_range_add_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]

private lemma sum_range_succ_eq_sum_Icc {R : Type*} [AddCommMonoid R]
    (n : ℕ) (f : ℕ → R) :
    ∑ p ∈ Finset.range n, f (p + 1) = ∑ p ∈ Finset.Icc 1 n, f p := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]

/-- Rising factorial summation identity:
$(\alpha + 1) \sum_{p=1}^{n} \prod_{j=0}^{\alpha - 1} (p + j) =
\prod_{j=0}^{\alpha} (n + j)$. -/
theorem risingFactorialSum_mul (α n : ℕ) :
    (α + 1) * ∑ p ∈ Finset.Icc 1 n, ∏ j ∈ Finset.range α, (p + j) =
      ∏ j ∈ Finset.range (α + 1), (n + j) := by
  induction n with
  | zero =>
    have hIcc : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.sum_empty, mul_zero, Finset.prod_range_succ', add_zero, mul_zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]
    have hL :
        ∏ j ∈ Finset.range (α + 1), (n + j) =
          (∏ j ∈ Finset.range α, (n + 1 + j)) * n := by
      rw [Finset.prod_range_succ', add_zero]
      refine congrArg (· * n) (Finset.prod_congr rfl fun j _ ↦ ?_)
      omega
    have hR :
        ∏ j ∈ Finset.range (α + 1), (n + 1 + j) =
          (∏ j ∈ Finset.range α, (n + 1 + j)) * (n + 1 + α) :=
      Finset.prod_range_succ _ α
    rw [hL, hR]
    ring

/-- Zero-indexed form of the rising factorial summation identity:
$(\alpha + 1) \sum_{p=0}^{n-1} \prod_{j=0}^{\alpha - 1} (p + 1 + j) =
\prod_{j=0}^{\alpha} (n + j)$. -/
theorem risingFactorialSum_mul_zeroIndexed (α n : ℕ) :
    (α + 1) * ∑ p ∈ Finset.range n, ∏ j ∈ Finset.range α, (p + 1 + j) =
      ∏ j ∈ Finset.range (α + 1), (n + j) := by
  have hsum :
      ∑ p ∈ Finset.range n, ∏ j ∈ Finset.range α, (p + 1 + j) =
        ∑ p ∈ Finset.Icc 1 n, ∏ j ∈ Finset.range α, (p + j) := by
    simpa [add_assoc] using
      sum_range_succ_eq_sum_Icc n (fun p ↦ ∏ j ∈ Finset.range α, (p + j))
  rw [hsum, risingFactorialSum_mul]

/-- Field division form of the rising factorial summation identity over a characteristic zero
field:
$\sum_{p=1}^n \prod_{j=0}^{\alpha - 1} (p + j) =
\frac{\prod_{j=0}^{\alpha} (n + j)}{\alpha + 1}$. -/
theorem risingFactorialSum_div {K : Type*} [Field K] [CharZero K] (α n : ℕ) :
    (∑ p ∈ Finset.Icc 1 n, ∏ j ∈ Finset.range α, ((p + j : ℕ) : K)) =
      (∏ j ∈ Finset.range (α + 1), ((n + j : ℕ) : K)) / ((α + 1 : ℕ) : K) := by
  have hcast :
      ((α + 1 : ℕ) : K) * ∑ p ∈ Finset.Icc 1 n, ∏ j ∈ Finset.range α, ((p + j : ℕ) : K) =
        ∏ j ∈ Finset.range (α + 1), ((n + j : ℕ) : K) := by
    exact_mod_cast risingFactorialSum_mul α n
  have hne : ((α + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero α)
  exact (eq_div_iff hne).mpr (by rw [mul_comm, hcast])

/-- Factorial-binomial form of the rising factorial summation identity:
$\sum_{p=1}^n \prod_{j=0}^{\alpha - 1} (p + j) = \alpha! \binom{n + \alpha}{\alpha + 1}$. -/
theorem risingFactorialSum_eq_factorial_mul_choose (α n : ℕ) :
    ∑ p ∈ Finset.Icc 1 n, ∏ j ∈ Finset.range α, (p + j) =
      α ! * (n + α).choose (α + 1) := by
  apply Nat.mul_left_cancel (Nat.succ_pos α)
  rw [risingFactorialSum_mul, prod_range_add_eq_ascFactorial,
    Nat.ascFactorial_eq_factorial_mul_choose' n (α + 1)]
  have hsub : n + (α + 1) - 1 = n + α := by omega
  rw [hsub, Nat.factorial_succ, Nat.succ_eq_add_one]
  ring

end RisingFactorialSum

section NestedRangeSumConstOne

/-- Rising-factorial identity for the $\alpha$-fold nested sum of $1$ with remaining slack $m$:
$\alpha! \cdot \mathrm{nestedRangeSumAux}\,\alpha\,(\lambda \_ \mapsto 1)\,m =
\prod_{j=0}^{\alpha - 1} (m + 1 + j)$. -/
theorem nestedRangeSum_aux_const_one_mul_factorial (α m : ℕ) :
    α ! * nestedRangeSumAux (R := ℕ) α (fun _ ↦ 1) m =
      ∏ j ∈ Finset.range α, (m + 1 + j) := by
  induction α generalizing m with
  | zero => simp
  | succ α ih =>
    rw [Nat.factorial_succ, nestedRangeSumAux_succ, mul_assoc, Finset.mul_sum]
    have hcongr :
        ∑ i₀ ∈ Finset.range (m + 1),
          α ! * nestedRangeSumAux (R := ℕ) α (fun _ ↦ 1) (m - i₀) =
          ∑ i₀ ∈ Finset.range (m + 1),
            ∏ j ∈ Finset.range α, (m - i₀ + 1 + j) :=
      Finset.sum_congr rfl fun i₀ _ ↦ ih (m - i₀)
    rw [hcongr]
    have hreflect :
        ∑ i₀ ∈ Finset.range (m + 1), ∏ j ∈ Finset.range α, (m - i₀ + 1 + j) =
          ∑ p ∈ Finset.range (m + 1), ∏ j ∈ Finset.range α, (p + 1 + j) := by
      simpa [Nat.add_sub_cancel] using
        Finset.sum_range_reflect (fun p ↦ ∏ j ∈ Finset.range α, (p + 1 + j)) (m + 1)
    rw [hreflect, risingFactorialSum_mul_zeroIndexed]

/-- Closed form for the $\alpha$-fold nested sum of $1$ with slack $m$:
$\mathrm{nestedRangeSumAux}\,\alpha\,(\lambda \_ \mapsto 1)\,m = \binom{m + \alpha}{\alpha}$. -/
theorem nestedRangeSum_aux_const_one (α m : ℕ) :
    nestedRangeSumAux (R := ℕ) α (fun _ ↦ 1) m = (m + α).choose α := by
  apply Nat.mul_left_cancel (Nat.factorial_pos α)
  rw [nestedRangeSum_aux_const_one_mul_factorial, prod_range_add_one_eq_factorial_mul_choose]

/-- Natural-number form of the combinatorial lemma: the $\alpha$-fold nested simplex sum of $1$
up to $n$ equals $\binom{n}{\alpha}$ for all $\alpha, n \in \mathbb{N}$. -/
theorem nestedRangeSum_const_one_nat (α n : ℕ) :
    nestedRangeSum (R := ℕ) (fun _ : Fin α → ℕ ↦ 1) n = n.choose α := by
  by_cases hα : α ≤ n
  · rw [nestedRangeSum_of_le _ hα, nestedRangeSum_aux_const_one, Nat.sub_add_cancel hα]
  · rw [nestedRangeSum_of_lt _ (Nat.lt_of_not_ge hα),
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hα)]

private lemma nestedRangeSumAux_natCast {R : Type*} [Semiring R]
    {α : ℕ} (g : (Fin α → ℕ) → ℕ) (m : ℕ) :
    nestedRangeSumAux α (fun i ↦ (g i : R)) m =
      ((nestedRangeSumAux α g m : ℕ) : R) := by
  induction α generalizing m with
  | zero => simp
  | succ α ih =>
    simp only [nestedRangeSumAux_succ, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i₀ _ ↦ ih (fun tail ↦ g (Fin.cons i₀ tail)) (m - i₀)

/-- Cast compatibility for `nestedRangeSum` from `ℕ` to any semiring `R`. -/
lemma nestedRangeSum_natCast {R : Type*} [Semiring R]
    {α : ℕ} (g : (Fin α → ℕ) → ℕ) (n : ℕ) :
    nestedRangeSum (fun i ↦ (g i : R)) n = ((nestedRangeSum g n : ℕ) : R) := by
  by_cases hα : α ≤ n
  · rw [nestedRangeSum_of_le _ hα, nestedRangeSum_of_le _ hα, nestedRangeSumAux_natCast]
  · rw [nestedRangeSum_of_lt _ (Nat.lt_of_not_ge hα),
      nestedRangeSum_of_lt _ (Nat.lt_of_not_ge hα), Nat.cast_zero]

/-- Combinatorial lemma over any semiring `R`: the $\alpha$-fold nested simplex sum of $1$
equals $(\binom{n}{\alpha} : R)$. -/
theorem nestedRangeSum_const_one {R : Type*} [Semiring R] (α n : ℕ) :
    nestedRangeSum (fun _ : Fin α → ℕ ↦ (1 : R)) n = (n.choose α : R) := by
  have h := nestedRangeSum_natCast (R := R) (fun _ : Fin α → ℕ ↦ 1) n
  simp only [Nat.cast_one] at h
  rw [h, nestedRangeSum_const_one_nat]

/-- The $\alpha = 1$ base case of the combinatorial lemma:
$\sum_{i_0=0}^{n-1} 1 = (n : R)$. -/
theorem nestedRangeSum_const_one_one {R : Type*} [Semiring R] (n : ℕ) :
    nestedRangeSum (fun _ : Fin 1 → ℕ ↦ (1 : R)) n = (n : R) := by
  rw [nestedRangeSum_const_one, Nat.choose_one_right]

end NestedRangeSumConstOne

section SimplexTuples

/-- The finite set of integer simplex tuples $i : \mathrm{Fin}\,\alpha \to \mathbb{N}$
satisfying $\sum_{m=0}^{\alpha - 1} i_m + \alpha \le n$. -/
def simplexTuples (α n : ℕ) : Finset (Fin α → ℕ) :=
  (Fintype.piFinset fun _ : Fin α ↦ Finset.range (n - α + 1)).filter
    fun i ↦ (∑ m : Fin α, i m) + α ≤ n

/-- Membership characterization for `simplexTuples`:
$i \in \mathrm{simplexTuples}\,\alpha\,n \iff \sum_{m=0}^{\alpha-1} i_m + \alpha \le n$. -/
@[simp]
theorem mem_simplexTuples_iff (α n : ℕ) (i : Fin α → ℕ) :
    i ∈ simplexTuples α n ↔ (∑ m : Fin α, i m) + α ≤ n := by
  simp only [simplexTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun m ↦ ?_, h⟩
    have hm : i m ≤ ∑ k : Fin α, i k :=
      Finset.single_le_sum (fun k _ ↦ Nat.zero_le (i k)) (Finset.mem_univ m)
    omega

private def prefixTupleSum {α : ℕ} (i : Fin α → ℕ) (r : ℕ) : ℕ :=
  ∑ k : Fin α, if k.1 < r then i k else 0

private lemma prefixTupleSum_zero {α : ℕ} (i : Fin α → ℕ) :
    prefixTupleSum i 0 = 0 := by
  simp [prefixTupleSum]

private lemma prefixTupleSum_succ {α : ℕ} (i : Fin α → ℕ) {r : ℕ} (hr : r < α) :
    prefixTupleSum i (r + 1) = prefixTupleSum i r + i ⟨r, hr⟩ := by
  rw [prefixTupleSum, prefixTupleSum]
  have hsplit :
      (fun k : Fin α ↦ if k.1 < r + 1 then i k else 0) =
        fun k : Fin α ↦
          (if k.1 < r then i k else 0) + if k = ⟨r, hr⟩ then i k else 0 := by
    ext k
    by_cases hlt : k.1 < r
    · have hne : k ≠ ⟨r, hr⟩ := by
        intro heq
        subst heq
        exact Nat.lt_irrefl r hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : k = ⟨r, hr⟩
      · subst heq
        simp
      · have hval : k.1 ≠ r := fun h ↦ heq (Fin.ext h)
        have hnot : ¬ k.1 < r + 1 := by omega
        simp [hlt, heq, hnot]
  rw [hsplit, Finset.sum_add_distrib]
  simp

private lemma prefixTupleSum_full {α : ℕ} (i : Fin α → ℕ) :
    prefixTupleSum i α = ∑ k : Fin α, i k := by
  simp [prefixTupleSum]

/-- Prefix-bound characterization of `simplexTuples`:
$i \in \mathrm{simplexTuples}\,\alpha\,n$ if and only if $\alpha \le n$ and for every
$m \in \mathrm{Fin}\,\alpha$, $i_m \le n - \alpha - \sum_{k < m} i_k$. -/
theorem mem_simplexTuples_iff_prefix (α n : ℕ) (i : Fin α → ℕ) :
    i ∈ simplexTuples α n ↔
      α ≤ n ∧ ∀ m : Fin α, i m ≤ n - α - ∑ k : Fin α, if k < m then i k else 0 := by
  rw [mem_simplexTuples_iff]
  constructor
  · intro h
    refine ⟨by omega, fun m ↦ ?_⟩
    have hsplit :
        (∑ k : Fin α, if k < m then i k else 0) + i m ≤ ∑ k : Fin α, i k := by
      have hsub :
          (∑ k : Fin α, if k < m then i k else 0) + i m =
            ∑ k : Fin α, if k ≤ m then i k else 0 := by
        have hf :
            (fun k : Fin α ↦ if k ≤ m then i k else 0) =
              fun k : Fin α ↦
                (if k < m then i k else 0) + if k = m then i k else 0 := by
          ext k
          by_cases hlt : k < m
          · have hne : k ≠ m := ne_of_lt hlt
            simp [hlt, le_of_lt hlt, hne]
          · by_cases heq : k = m
            · subst heq
              simp
            · have hnot : ¬ k ≤ m := fun hle ↦ hlt (lt_of_le_of_ne hle heq)
              simp [hlt, heq, hnot]
        rw [hf, Finset.sum_add_distrib]
        simp
      rw [hsub]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      split_ifs <;> omega
    omega
  · rintro ⟨hα, hpref⟩
    have hbound : ∀ r ≤ α, prefixTupleSum i r ≤ n - α := by
      intro r hr
      induction r with
      | zero =>
        rw [prefixTupleSum_zero]
        exact Nat.zero_le _
      | succ r ih =>
        have hr_lt : r < α := Nat.lt_of_succ_le hr
        have ih' := ih (Nat.le_of_lt hr_lt)
        have hm := hpref ⟨r, hr_lt⟩
        have hsum_eq :
            (∑ k : Fin α, if k < ⟨r, hr_lt⟩ then i k else 0) = prefixTupleSum i r := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Fin.lt_def]
        rw [hsum_eq] at hm
        rw [prefixTupleSum_succ i hr_lt]
        omega
    have hfull := hbound α le_rfl
    rw [prefixTupleSum_full] at hfull
    omega

/-- At $\alpha = 0$, `simplexTuples 0 n` is the singleton `{Fin.elim0}`. -/
@[simp]
theorem simplexTuples_zero (n : ℕ) :
    simplexTuples 0 n = {Fin.elim0} := by
  ext i
  rw [mem_simplexTuples_iff, Finset.mem_singleton]
  constructor
  · intro _
    exact Subsingleton.elim i Fin.elim0
  · intro _
    simp

/-- When $n < \alpha$, `simplexTuples α n` is empty. -/
theorem simplexTuples_eq_empty {α n : ℕ} (h : n < α) :
    simplexTuples α n = ∅ := by
  ext i
  simp [mem_simplexTuples_iff]
  omega

/-- Equivalence between the nested simplex sum `nestedRangeSum g n` and the flat sum over
`simplexTuples α n`. -/
theorem nestedRangeSum_eq_sum_simplexTuples {R : Type*} [AddCommMonoid R]
    (α n : ℕ) (g : (Fin α → ℕ) → R) :
    nestedRangeSum g n = ∑ i ∈ simplexTuples α n, g i := by
  induction α generalizing n with
  | zero =>
    rw [nestedRangeSum_of_le _ (Nat.zero_le _), nestedRangeSumAux_zero,
      simplexTuples_zero, Finset.sum_singleton]
  | succ α ih =>
    rw [nestedRangeSum_succ]
    have hih :
        ∑ i₀ ∈ Finset.range (n - α),
          nestedRangeSum (fun tail ↦ g (Fin.cons i₀ tail)) (n - i₀ - 1) =
          ∑ i₀ ∈ Finset.range (n - α),
            ∑ tail ∈ simplexTuples α (n - i₀ - 1), g (Fin.cons i₀ tail) :=
      Finset.sum_congr rfl fun i₀ _ ↦ ih (n - i₀ - 1) (fun tail ↦ g (Fin.cons i₀ tail))
    rw [hih, Finset.sum_sigma']
    refine Finset.sum_bij'
      (fun p _ ↦ Fin.cons p.1 p.2)
      (fun i _ ↦ ⟨i 0, Fin.tail i⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
      rw [Finset.mem_range] at hp1
      rw [mem_simplexTuples_iff] at hp2 ⊢
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro i hi
      rw [mem_simplexTuples_iff, Fin.sum_univ_succ] at hi
      rw [Finset.mem_sigma, Finset.mem_range, mem_simplexTuples_iff]
      dsimp only [Fin.tail]
      exact ⟨by omega, by omega⟩
    · intro p _
      ext <;> simp
    · intro i _
      exact Fin.cons_self_tail i
    · intro _ _
      rfl

/-- Cardinality of `simplexTuples α n`: $\binom{n}{\alpha}$. -/
theorem simplexTuples_card (α n : ℕ) :
    (simplexTuples α n).card = n.choose α := by
  rw [Finset.card_eq_sum_ones, ← nestedRangeSum_eq_sum_simplexTuples,
    nestedRangeSum_const_one_nat]

end SimplexTuples

section DecreasingChains

/-- A strictly decreasing chain $k = j_0 > j_1 > \cdots > j_{\alpha - 1} \ge 2$ of length
$\alpha$. -/
def IsStrictDecrChain (k α : ℕ) (j : Fin α → ℕ) : Prop :=
  (∀ h : 0 < α, j ⟨0, h⟩ = k) ∧ StrictAnti j ∧ ∀ m : Fin α, 2 ≤ j m

/-- Equivalence characterizing `IsStrictDecrChain`. -/
lemma isStrictDecrChain_iff {k α : ℕ} {j : Fin α → ℕ} :
    IsStrictDecrChain k α j ↔
      (∀ h : 0 < α, j ⟨0, h⟩ = k) ∧ StrictAnti j ∧ ∀ m : Fin α, 2 ≤ j m :=
  Iff.rfl

/-- Head condition $j_0 = k$ for a strictly decreasing chain of positive length. -/
lemma IsStrictDecrChain.head {k α : ℕ} {j : Fin α → ℕ}
    (hj : IsStrictDecrChain k α j) (h : 0 < α) : j ⟨0, h⟩ = k :=
  hj.1 h

/-- Strict monotonicity (decreasing) of a chain. -/
lemma IsStrictDecrChain.strictAnti {k α : ℕ} {j : Fin α → ℕ}
    (hj : IsStrictDecrChain k α j) : StrictAnti j :=
  hj.2.1

/-- Lower endpoint bound $2 \le j_m$ for all entries of a chain. -/
lemma IsStrictDecrChain.two_le {k α : ℕ} {j : Fin α → ℕ}
    (hj : IsStrictDecrChain k α j) (m : Fin α) : 2 ≤ j m :=
  hj.2.2 m

/-- Lower bound for entries of a strictly decreasing chain with $j_m \ge 2$:
$j_m \ge \alpha - m + 1$ for every $m \in \mathrm{Fin}\,\alpha$. -/
theorem decreasingChain_lower_bound {α : ℕ} {j : Fin α → ℕ}
    (hanti : StrictAnti j) (hge2 : ∀ m : Fin α, 2 ≤ j m) (m : Fin α) :
    α - m.1 + 1 ≤ j m := by
  have hgen : ∀ d (m : Fin α), α - 1 - m.1 = d → α - m.1 + 1 ≤ j m := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have hlast : m.1 = α - 1 := by omega
      have h2 := hge2 m
      omega
    | succ d ih =>
      intro m hm
      have hm_lt : m.1 + 1 < α := by omega
      let m' : Fin α := ⟨m.1 + 1, hm_lt⟩
      have hm'_eq : α - 1 - m'.1 = d := by
        change α - 1 - (m.1 + 1) = d
        omega
      have ih' := ih m' hm'_eq
      have hstep : j m' < j m := hanti (by simp [m', Fin.lt_def])
      change α - (m.1 + 1) + 1 ≤ j m' at ih'
      omega
  exact hgen (α - 1 - m.1) m rfl

/-- Upper bound for entries of a strictly decreasing chain starting at $j_0 = k$:
$j_m + m \le k$, hence $j_m \le k - m$. -/
lemma decreasingChain_add_le {k α : ℕ} {j : Fin α → ℕ}
    (hj0 : ∀ h : 0 < α, j ⟨0, h⟩ = k) (hanti : StrictAnti j) (m : Fin α) :
    j m + m.1 ≤ k := by
  have hgen : ∀ i (hi : i < α), j ⟨i, hi⟩ + i ≤ k := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [add_zero, hj0 hi]
    | succ i ih =>
      intro hi
      have hi0 : i < α := Nat.lt_of_succ_lt hi
      have ih' := ih hi0
      have hstep : j ⟨i + 1, hi⟩ < j ⟨i, hi0⟩ := hanti (by simp [Fin.lt_def])
      omega
  exact hgen m.1 m.2

/-- Upper bound for entries of a strictly decreasing chain starting at $j_0 = k$:
$j_m \le k - m$ for every $m \in \mathrm{Fin}\,\alpha$. -/
theorem decreasingChain_upper_bound {k α : ℕ} {j : Fin α → ℕ}
    (hj0 : ∀ h : 0 < α, j ⟨0, h⟩ = k) (hanti : StrictAnti j) (m : Fin α) :
    j m ≤ k - m.1 := by
  have h := decreasingChain_add_le hj0 hanti m
  omega

/-- Lower bound via `IsStrictDecrChain`: $\alpha - m + 1 \le j_m$. -/
lemma IsStrictDecrChain.lower_bound {k α : ℕ} {j : Fin α → ℕ}
    (hj : IsStrictDecrChain k α j) (m : Fin α) : α - m.1 + 1 ≤ j m :=
  decreasingChain_lower_bound hj.strictAnti hj.two_le m

/-- Upper bound via `IsStrictDecrChain`: $j_m \le k - m$. -/
lemma IsStrictDecrChain.upper_bound {k α : ℕ} {j : Fin α → ℕ}
    (hj : IsStrictDecrChain k α j) (m : Fin α) : j m ≤ k - m.1 :=
  decreasingChain_upper_bound hj.head hj.strictAnti m

/-- Every tail entry ($m \ge 1$) of a chain lies in $[2, k - 1]$. -/
lemma IsStrictDecrChain.mem_Icc {k α : ℕ} {j : Fin α → ℕ}
    (hj : IsStrictDecrChain k α j) {m : Fin α} (hm : 1 ≤ m.1) :
    j m ∈ Finset.Icc 2 (k - 1) := by
  rw [Finset.mem_Icc]
  have hup := hj.upper_bound m
  exact ⟨hj.two_le m, by omega⟩

/-- Gap bound for strictly decreasing chains: for $1 \le m < \alpha$,
$j_{m-1} - j_m \le k - \alpha$. -/
theorem decreasingChain_gap_le {k α : ℕ} {j : Fin α → ℕ}
    (hj : IsStrictDecrChain k α j) {m : ℕ} (hm1 : 1 ≤ m) (hmα : m < α) :
    j ⟨m - 1, by omega⟩ - j ⟨m, hmα⟩ ≤ k - α := by
  have hα_pos : 0 < α := by omega
  have hk_lb : α + 1 ≤ k := by
    have h0 := hj.lower_bound ⟨0, hα_pos⟩
    rw [hj.head hα_pos] at h0
    simpa using h0
  have hup := decreasingChain_add_le hj.head hj.strictAnti ⟨m - 1, by omega⟩
  have hlo := hj.lower_bound ⟨m, hmα⟩
  dsimp only at hup hlo
  omega

/-- Direct gap bound without packaging `IsStrictDecrChain`: for $2 \le \alpha$ and
$1 \le m < \alpha$, if $j_0 = k$, $j$ is strictly decreasing, and $j_r \ge 2$ for all $r$,
then $j_{m-1} - j_m \le k - \alpha$. -/
theorem decreasingChain_gap_le' {k α : ℕ} {j : Fin α → ℕ}
    (hα : 2 ≤ α) (hj0 : j ⟨0, by omega⟩ = k) (hanti : StrictAnti j)
    (hge2 : ∀ m : Fin α, 2 ≤ j m) {m : ℕ} (hm1 : 1 ≤ m) (hmα : m < α) :
    j ⟨m - 1, by omega⟩ - j ⟨m, hmα⟩ ≤ k - α :=
  decreasingChain_gap_le ⟨fun _ ↦ hj0, hanti, hge2⟩ hm1 hmα

/-- Sharpness of the chain gap bound: for $2 \le \alpha \le k - 1$, the sequence
$(k, \alpha, \alpha - 1, \dots, 2)$ is a strictly decreasing chain achieving
$j_0 - j_1 = k - \alpha$. -/
theorem decreasingChain_gap_sharp {k α : ℕ} (hα : 2 ≤ α) (hαk : α ≤ k - 1) :
    ∃ j : Fin α → ℕ, IsStrictDecrChain k α j ∧
      j ⟨0, by omega⟩ - j ⟨1, by omega⟩ = k - α := by
  let j : Fin α → ℕ := fun m ↦ if m.1 = 0 then k else α - m.1 + 1
  refine ⟨j, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro h
    simp [j]
  · intro a b hab
    change j b < j a
    have hab' : a.1 < b.1 := hab
    by_cases ha0 : a.1 = 0
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [j, ha0, ↓reduceIte, hb0]
      omega
    · have hb0 : b.1 ≠ 0 := by omega
      simp only [j, ha0, ↓reduceIte, hb0]
      have hb_lt : b.1 < α := b.2
      omega
  · intro m
    by_cases hm0 : m.1 = 0
    · simp only [j, hm0, ↓reduceIte]
      omega
    · simp only [j, hm0, ↓reduceIte]
      have hm_lt : m.1 < α := m.2
      omega
  · simp only [j, ↓reduceIte, Nat.one_ne_zero]
    omega

end DecreasingChains

end Papers.arxiv_2103_02427
