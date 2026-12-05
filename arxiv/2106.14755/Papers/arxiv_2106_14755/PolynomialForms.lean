module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Brown, "Counting Divisions of a
   $2\times n$ Rectangular Grid", arXiv:2106.14755, https://arxiv.org/abs/2106.14755. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14755.Recursion
public import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Forms, Exact Degrees, and Leading Coefficients for $d_k(n)$ and $s_k(n)$

This module formalizes Section 3 (``) and resolves the Section 4
leading-coefficient monotonicity conjecture of Jacob Brown, *Counting Divisions of a $2\times n$
Rectangular Grid* (`arXiv:2106.14755`), under standard Lean axioms.

## Main declarations
- `faulhaber_sum_Icc`: Faulhaber's Bernoulli-number power-sum formula (`main.tex:195`).
- `faulhaberPoly`, `sumPoly`: polynomial operator mapping $P \in \mathbb{Q}[X]$ to the unique
  polynomial representing $\sum_{j=1}^{n-1} P(j)$ for $n \ge 1$, increasing degree by $1$ and
  dividing the leading coefficient by $\deg P + 1$.
- `sepDivisionCount_eq_sum_add_init`, `divisionCount_eq_sum_add_init`, `sepDivisionCount_eq_sum`,
  `divisionCount_eq_sum`, `sep_summation_counterexample_two`, `div_summation_counterexample_two`:
  telescoping summation identities for $s_k(n)$ and $d_k(n)$ (``,
  ``), together with boundary counterexamples at $k = 2$.
- `sepPoly`, `divPoly`, `eval_sepPoly`, `eval_divPoly`, `degree_sepPoly`, `degree_divPoly`,
  `natDegree_sepPoly`, `natDegree_divPoly`, `existsUnique_poly_sepDivisionCount`,
  `existsUnique_poly_divisionCount`: Theorem 3 (`main.tex:231–256`) establishing polynomiality,
  exact degrees $2k - 3$ ($k \ge 2$) and $2k - 2$ ($k \ge 1$), and uniqueness.
- `leadingCoeff_sepPoly`, `leadingCoeff_divPoly`, `leadingCoeff_divPoly_strictAnti`,
  `leadingCoeff_divPoly_values`: exact leading coefficients $\frac{2^{2k-3}}{(2k-3)!}$ and
  $\frac{2^{2k-2}}{(2k-2)!}$, proving strict monotonic decrease of $\mathrm{lc}(d_k)$ for $k \ge 2$
  (`main.tex:274`).
- `eq_of_degree_le_of_eval_eq_on_finset`: interpolation uniqueness on $d + 1$ points
  (`main.tex:258`).

## Source correspondence
- `main.tex` (`arXiv:2106.14755`), Section 3 (lines 190–259) and
  Section 4 (line 274).

## Formalization Notes
- `main.tex:212` (``) and `main.tex:226` (``):
  telescoping Theorems 1 and 2 stops at $n = 1$ with boundary terms $s_k(1)$ and $d_k(1)$, which
  equal $1$ at $k = 2$ (`sep_summation_counterexample_two`, `div_summation_counterexample_two`) and
  vanish for all $k \ge 3$ (`sepDivisionCount_eq_sum`, `divisionCount_eq_sum`).
-/

public section

namespace Papers.arxiv_2106_14755

section FaulhaberAndSumPoly

/-- Faulhaber's power-sum formula: for all $n, p \in \mathbb{N}$,
$\sum_{k=1}^n k^p = \frac{1}{p+1} \sum_{j=0}^p (-1)^j \binom{p+1}{j} B_j n^{p+1-j}$,
where $B_j$ is the $j$-th Bernoulli number (`bernoulli`, with $B_1 = -1/2$). -/
theorem faulhaber_sum_Icc (n p : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℚ) ^ p =
      (1 / (p + 1 : ℚ)) *
        ∑ j ∈ Finset.range (p + 1),
          (-1 : ℚ) ^ j * ((p + 1).choose j : ℚ) * bernoulli j * (n : ℚ) ^ (p + 1 - j) := by
  have hIcc : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
  rw [hIcc, sum_Ico_pow n p, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bernoulli'_eq_bernoulli j]
  ring

/-- Polynomial in $\mathbb{Q}[X]$ whose value at $n \ge 1$ equals $\sum_{j=1}^{n-1} j^p$. -/
noncomputable def faulhaberPoly (p : ℕ) : Polynomial ℚ :=
  if p = 0 then Polynomial.X - Polynomial.C 1
  else
    Polynomial.C (1 / (p + 1 : ℚ)) *
      (Polynomial.bernoulli (p + 1) - Polynomial.C (bernoulli (p + 1)))

/-- Definitional unfolding of `faulhaberPoly`. -/
lemma faulhaberPoly_def (p : ℕ) :
    faulhaberPoly p =
      if p = 0 then Polynomial.X - Polynomial.C 1
      else
        Polynomial.C (1 / (p + 1 : ℚ)) *
          (Polynomial.bernoulli (p + 1) - Polynomial.C (bernoulli (p + 1))) := by rfl

/-- Evaluation of `faulhaberPoly p` at any integer $n \ge 1$ gives $\sum_{j=1}^{n-1} j^p$. -/
theorem eval_faulhaberPoly (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (faulhaberPoly p).eval (n : ℚ) = ∑ j ∈ Finset.Ico 1 n, (j : ℚ) ^ p := by
  rw [faulhaberPoly_def]
  split_ifs with hp
  · subst hp
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, pow_zero,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub hn, Nat.cast_one]
  · have hp1 : (p + 1 : ℚ) ≠ 0 := by positivity
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      ← Polynomial.sum_range_pow_eq_bernoulli_sub n p]
    have hsplit : Finset.range n = insert 0 (Finset.Ico 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow hp, zero_add]
    field_simp [hp1]

private lemma coeff_faulhaberPoly_top (p : ℕ) :
    (faulhaberPoly p).coeff (p + 1) = 1 / (p + 1 : ℚ) := by
  rw [faulhaberPoly_def]
  split_ifs with hp
  · subst hp
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C]
    norm_num
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_bernoulli,
      Polynomial.coeff_C]
    simp

private lemma coeff_faulhaberPoly_of_gt {p i : ℕ} (hi : p + 1 < i) :
    (faulhaberPoly p).coeff i = 0 := by
  rw [faulhaberPoly_def]
  have hi0 : i ≠ 0 := by omega
  have hi1 : 1 ≠ i := by omega
  split_ifs with hp
  · subst hp
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    simp [hi0, hi1]
  · have hnotle : ¬ i ≤ p + 1 := by omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_bernoulli,
      Polynomial.coeff_C]
    simp [hnotle, hi0]

/-- `faulhaberPoly p` has exact `degree` equal to $p + 1$. -/
theorem degree_faulhaberPoly (p : ℕ) : (faulhaberPoly p).degree = (p + 1 : ℕ) := by
  refine le_antisymm (Polynomial.degree_le_of_natDegree_le ?_) ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun i hi ↦ coeff_faulhaberPoly_of_gt hi
  · refine Polynomial.le_degree_of_ne_zero ?_
    rw [coeff_faulhaberPoly_top]
    positivity

/-- `faulhaberPoly p` has `natDegree` equal to $p + 1$. -/
theorem natDegree_faulhaberPoly (p : ℕ) : (faulhaberPoly p).natDegree = p + 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_faulhaberPoly p)

/-- `faulhaberPoly p` has leading coefficient $\frac{1}{p+1}$. -/
theorem leadingCoeff_faulhaberPoly (p : ℕ) :
    (faulhaberPoly p).leadingCoeff = 1 / (p + 1 : ℚ) := by
  rw [Polynomial.leadingCoeff, natDegree_faulhaberPoly, coeff_faulhaberPoly_top]

/-- Polynomial summation operator mapping $P(X) = \sum_i c_i X^i$ to
$\sum_i c_i \mathrm{faulhaberPoly}(i)$, representing $\sum_{j=1}^{n-1} P(j)$ for $n \ge 1$. -/
noncomputable def sumPoly (P : Polynomial ℚ) : Polynomial ℚ :=
  P.sum fun i c ↦ Polynomial.C c * faulhaberPoly i

/-- Definitional unfolding of `sumPoly`. -/
lemma sumPoly_def (P : Polynomial ℚ) :
    sumPoly P = P.sum fun i c ↦ Polynomial.C c * faulhaberPoly i := by rfl

/-- Evaluation of `sumPoly P` at any integer $n \ge 1$ equals $\sum_{j=1}^{n-1} P(j)$. -/
theorem eval_sumPoly (P : Polynomial ℚ) {n : ℕ} (hn : 1 ≤ n) :
    (sumPoly P).eval (n : ℚ) = ∑ j ∈ Finset.Ico 1 n, P.eval (j : ℚ) := by
  rw [sumPoly_def, Polynomial.sum_def]
  change (Polynomial.evalRingHom (n : ℚ)) _ = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    eval_faulhaberPoly _ hn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (i : ℕ) :
    (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

private lemma coeff_sumPoly_top {P : Polynomial ℚ} (hP : P ≠ 0) :
    (sumPoly P).coeff (P.natDegree + 1) = P.leadingCoeff / (P.natDegree + 1 : ℚ) := by
  rw [sumPoly_def, Polynomial.sum_def, coeff_finset_sum]
  have hmem : P.natDegree ∈ P.support :=
    Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  rw [Finset.sum_eq_single P.natDegree]
  · rw [Polynomial.coeff_C_mul, coeff_faulhaberPoly_top, Polynomial.leadingCoeff]
    ring
  · intro b hb hne
    have hblt : b < P.natDegree := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp b hb) hne
    rw [Polynomial.coeff_C_mul, coeff_faulhaberPoly_of_gt (by omega), mul_zero]
  · intro hnot
    exact absurd hmem hnot

private lemma coeff_sumPoly_of_gt {P : Polynomial ℚ} {i : ℕ} (hi : P.natDegree + 1 < i) :
    (sumPoly P).coeff i = 0 := by
  rw [sumPoly_def, Polynomial.sum_def, coeff_finset_sum]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have hble : b ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp b hb
  rw [Polynomial.coeff_C_mul, coeff_faulhaberPoly_of_gt (by omega), mul_zero]

/-- For $P \ne 0$, `sumPoly P` has exact `degree` equal to `P.natDegree + 1`. -/
theorem degree_sumPoly {P : Polynomial ℚ} (hP : P ≠ 0) :
    (sumPoly P).degree = (P.natDegree + 1 : ℕ) := by
  refine le_antisymm (Polynomial.degree_le_of_natDegree_le ?_) ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun i hi ↦ coeff_sumPoly_of_gt hi
  · refine Polynomial.le_degree_of_ne_zero ?_
    rw [coeff_sumPoly_top hP]
    exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP) (by positivity)

/-- For $P \ne 0$, `sumPoly P` has `natDegree` equal to `P.natDegree + 1`. -/
theorem natDegree_sumPoly {P : Polynomial ℚ} (hP : P ≠ 0) :
    (sumPoly P).natDegree = P.natDegree + 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_sumPoly hP)

/-- For $P \ne 0$, `sumPoly P` has leading coefficient `P.leadingCoeff / (P.natDegree + 1)`. -/
theorem leadingCoeff_sumPoly {P : Polynomial ℚ} (hP : P ≠ 0) :
    (sumPoly P).leadingCoeff = P.leadingCoeff / (P.natDegree + 1 : ℚ) := by
  rw [Polynomial.leadingCoeff, natDegree_sumPoly hP, coeff_sumPoly_top hP]

end FaulhaberAndSumPoly

section SummationIdentities

/-- General telescoping identity for $s_k(n)$ ($k \ge 2$, $n \ge 1$), retaining the boundary
term $s_k(1)$. -/
theorem sepDivisionCount_eq_sum_add_init {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    sepDivisionCount k n =
      sepDivisionCount k 1 +
        ∑ j ∈ Finset.Ico 1 n, (divisionCount (k - 2) j + 2 * divisionCount (k - 1) j) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, sepDivisionCount_succ hm hk, ih]
    omega

/-- General telescoping identity for $d_k(n)$ ($k \ge 2$, $n \ge 1$), retaining the boundary
term $d_k(1)$. -/
theorem divisionCount_eq_sum_add_init {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    divisionCount k n =
      divisionCount k 1 +
        ∑ j ∈ Finset.Ico 1 n,
          (divisionCount (k - 2) j + 3 * divisionCount (k - 1) j + 2 * sepDivisionCount k j) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, divisionCount_succ hm hk, ih]
    omega

/-- For all $k \ge 3$ and $n \ge 1$,
$s_k(n) = \sum_{j=1}^{n-1} (d_{k-2}(j) + 2 d_{k-1}(j))$. -/
theorem sepDivisionCount_eq_sum {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    sepDivisionCount k n =
      ∑ j ∈ Finset.Ico 1 n, (divisionCount (k - 2) j + 2 * divisionCount (k - 1) j) := by
  rw [sepDivisionCount_eq_sum_add_init (by omega) hn,
    sepDivisionCount_eq_zero_of_gt (by omega : 2 * 1 < k), zero_add]

/-- For all $k \ge 3$ and $n \ge 1$,
$d_k(n) = \sum_{j=1}^{n-1} (d_{k-2}(j) + 3 d_{k-1}(j) + 2 s_k(j))$. -/
theorem divisionCount_eq_sum {k n : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) :
    divisionCount k n =
      ∑ j ∈ Finset.Ico 1 n,
        (divisionCount (k - 2) j + 3 * divisionCount (k - 1) j + 2 * sepDivisionCount k j) := by
  rw [divisionCount_eq_sum_add_init (by omega) hn,
    divisionCount_eq_zero_of_gt (by omega : 2 * 1 < k), zero_add]

/-- At $k = 2, n = 1$, $s_2(1) = 1$ whereas the empty sum $\sum_{j=1}^0 (d_0(j) + 2 d_1(j))$
equals $0$, showing that `sepDivisionCount_eq_sum` requires $k \ge 3$. -/
theorem sep_summation_counterexample_two :
    sepDivisionCount 2 1 ≠
      ∑ j ∈ Finset.Ico 1 1, (divisionCount 0 j + 2 * divisionCount 1 j) := by
  rw [sepDivisionCount_two_one]
  simp

/-- At $k = 2, n = 1$, $d_2(1) = 1$ whereas the empty sum
$\sum_{j=1}^0 (d_0(j) + 3 d_1(j) + 2 s_2(j))$ equals $0$, showing that `divisionCount_eq_sum`
requires $k \ge 3$. -/
theorem div_summation_counterexample_two :
    divisionCount 2 1 ≠
      ∑ j ∈ Finset.Ico 1 1,
        (divisionCount 0 j + 3 * divisionCount 1 j + 2 * sepDivisionCount 2 j) := by
  rw [divisionCount_two_one]
  simp

end SummationIdentities

section Theorem3Polynomials

private noncomputable def sepDivPolyPair : ℕ → Polynomial ℚ × Polynomial ℚ
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (2 * Polynomial.X - 1, 2 * Polynomial.X ^ 2 - Polynomial.X)
  | k + 3 =>
    let p1 := (sepDivPolyPair (k + 1)).2
    let p2 := (sepDivPolyPair (k + 2)).2
    let sk := sumPoly (p1 + 2 * p2)
    let dk := sumPoly (p1 + 3 * p2 + 2 * sk)
    (sk, dk)

/-- The canonical polynomial $s_k(X) \in \mathbb{Q}[X]$ agreeing with `sepDivisionCount k n` for
all $n \ge 1$. -/
noncomputable def sepPoly (k : ℕ) : Polynomial ℚ := (sepDivPolyPair k).1

/-- The canonical polynomial $d_k(X) \in \mathbb{Q}[X]$ agreeing with `divisionCount k n` for
all $n \ge 1$. -/
noncomputable def divPoly (k : ℕ) : Polynomial ℚ := (sepDivPolyPair k).2

/-- Value of `sepPoly` at $k = 0$. -/
@[simp] lemma sepPoly_zero : sepPoly 0 = 0 := by rfl

/-- Value of `sepPoly` at $k = 1$. -/
@[simp] lemma sepPoly_one : sepPoly 1 = 0 := by rfl

/-- Value of `sepPoly` at $k = 2$. -/
@[simp] lemma sepPoly_two : sepPoly 2 = 2 * Polynomial.X - 1 := by rfl

/-- Value of `divPoly` at $k = 0$. -/
@[simp] lemma divPoly_zero : divPoly 0 = 0 := by rfl

/-- Value of `divPoly` at $k = 1$. -/
@[simp] lemma divPoly_one : divPoly 1 = 1 := by rfl

/-- Value of `divPoly` at $k = 2$. -/
@[simp] lemma divPoly_two : divPoly 2 = 2 * Polynomial.X ^ 2 - Polynomial.X := by rfl

/-- Recursive step for `sepPoly (k + 3)`. -/
lemma sepPoly_add_three (k : ℕ) :
    sepPoly (k + 3) = sumPoly (divPoly (k + 1) + 2 * divPoly (k + 2)) := by rfl

/-- Recursive step for `divPoly (k + 3)`. -/
lemma divPoly_add_three (k : ℕ) :
    divPoly (k + 3) =
      sumPoly (divPoly (k + 1) + 3 * divPoly (k + 2) + 2 * sepPoly (k + 3)) := by rfl

private theorem eval_sepPoly_and_divPoly :
    ∀ k : ℕ, ∀ {n : ℕ}, 1 ≤ n →
      (sepPoly k).eval (n : ℚ) = (sepDivisionCount k n : ℚ) ∧
        (divPoly k).eval (n : ℚ) = (divisionCount k n : ℚ)
  | 0, n, hn => by
    simp [sepDivisionCount_zero, divisionCount_zero hn]
  | 1, n, hn => by
    simp [sepDivisionCount_one, divisionCount_one hn]
  | 2, n, hn => by
    constructor
    · simp only [sepPoly_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, Polynomial.eval_one]
      rw [sepDivisionCount_two hn, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one]
    · simp only [divPoly_two, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_pow, Polynomial.eval_X]
      have hle : n ≤ 2 * n ^ 2 := by nlinarith
      rw [divisionCount_two hn, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  | k + 3, n, hn => by
    have ih1 := fun {m : ℕ} (hm : 1 ≤ m) ↦ eval_sepPoly_and_divPoly (k + 1) hm
    have ih2 := fun {m : ℕ} (hm : 1 ≤ m) ↦ eval_sepPoly_and_divPoly (k + 2) hm
    have hsk : ∀ {m : ℕ}, 1 ≤ m →
        (sepPoly (k + 3)).eval (m : ℚ) = (sepDivisionCount (k + 3) m : ℚ) := by
      intro m hm
      rw [sepPoly_add_three, eval_sumPoly _ hm, sepDivisionCount_eq_sum (by omega) hm,
        Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
        (ih1 hj1).2, (ih2 hj1).2]
      push_cast
      rfl
    refine ⟨hsk hn, ?_⟩
    rw [divPoly_add_three, eval_sumPoly _ hn, divisionCount_eq_sum (by omega) hn, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
      (ih1 hj1).2, (ih2 hj1).2, hsk hj1]
    push_cast
    rfl

/-- For every $k$ and every $n \ge 1$, `sepPoly k` evaluates at $n$ to $s_k(n)$. -/
theorem eval_sepPoly {k n : ℕ} (hn : 1 ≤ n) :
    (sepPoly k).eval (n : ℚ) = (sepDivisionCount k n : ℚ) :=
  (eval_sepPoly_and_divPoly k hn).1

/-- For every $k$ and every $n \ge 1$, `divPoly k` evaluates at $n$ to $d_k(n)$. -/
theorem eval_divPoly {k n : ℕ} (hn : 1 ≤ n) :
    (divPoly k).eval (n : ℚ) = (divisionCount k n : ℚ) :=
  (eval_sepPoly_and_divPoly k hn).2

private lemma degree_and_lc_add_of_lt {P Q : Polynomial ℚ} (hlt : P.degree < Q.degree) :
    (P + Q).degree = Q.degree ∧ (P + Q).leadingCoeff = Q.leadingCoeff :=
  ⟨Polynomial.degree_add_eq_right_of_degree_lt hlt, Polynomial.leadingCoeff_add_of_degree_lt hlt⟩

private lemma degree_nsmul_pos {c : ℚ} (hc : c ≠ 0) (P : Polynomial ℚ) :
    (Polynomial.C c * P).degree = P.degree ∧
      (Polynomial.C c * P).leadingCoeff = c * P.leadingCoeff := by
  refine ⟨Polynomial.degree_C_mul hc, ?_⟩
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]

private lemma two_mul_eq_C_mul (P : Polynomial ℚ) : 2 * P = Polynomial.C 2 * P := by
  simp [Polynomial.C_ofNat]

private lemma three_mul_eq_C_mul (P : Polynomial ℚ) : 3 * P = Polynomial.C 3 * P := by
  simp [Polynomial.C_ofNat]

private lemma two_mul_pow_div_factorial_div (m : ℕ) :
    2 * ((2 : ℚ) ^ m / (m.factorial : ℚ)) / (m + 1 : ℚ) =
      (2 : ℚ) ^ (m + 1) / ((m + 1).factorial : ℚ) := by
  rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_div_assoc', div_div, mul_comm (m.factorial : ℚ)]

private theorem sepPoly_and_divPoly_deg_lc :
    ∀ k : ℕ,
      (2 ≤ k → (sepPoly k).degree = ((2 * k - 3 : ℕ) : WithBot ℕ) ∧
        (sepPoly k).leadingCoeff = (2 : ℚ) ^ (2 * k - 3) / ((2 * k - 3).factorial : ℚ)) ∧
      (1 ≤ k → (divPoly k).degree = ((2 * k - 2 : ℕ) : WithBot ℕ) ∧
        (divPoly k).leadingCoeff = (2 : ℚ) ^ (2 * k - 2) / ((2 * k - 2).factorial : ℚ))
  | 0 => ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  | 1 => ⟨fun h ↦ by omega, fun _ ↦ by simp [divPoly_one]⟩
  | 2 => by
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · rw [sepPoly_two]
      have h2X : (2 * Polynomial.X - 1 : Polynomial ℚ) =
          Polynomial.C 2 * Polynomial.X - Polynomial.C 1 := by
        simp [Polynomial.C_ofNat]
      have hc1 : (2 * Polynomial.X - 1 : Polynomial ℚ).coeff 1 = 2 := by
        rw [h2X, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          Polynomial.coeff_C]
        norm_num
      have hgt : ∀ i, 1 < i → (2 * Polynomial.X - 1 : Polynomial ℚ).coeff i = 0 := by
        intro i hi
        rw [h2X, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X,
          Polynomial.coeff_C]
        simp [show i ≠ 0 by omega, show 1 ≠ i by omega]
      have hdeg : (2 * Polynomial.X - 1 : Polynomial ℚ).degree = ((1 : ℕ) : WithBot ℕ) :=
        le_antisymm
          (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt))
          (Polynomial.le_degree_of_ne_zero (by rw [hc1]; norm_num))
      have hnd : (2 * Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 :=
        Polynomial.natDegree_eq_of_degree_eq_some hdeg
      refine ⟨hdeg, ?_⟩
      rw [Polynomial.leadingCoeff, hnd, hc1]
      norm_num [Nat.factorial]
    · rw [divPoly_two]
      have h2X2 : (2 * Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ) =
          Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.X := by
        simp [Polynomial.C_ofNat]
      have hc2 : (2 * Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ).coeff 2 = 2 := by
        rw [h2X2, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X]
        norm_num
      have hgt : ∀ i, 2 < i → (2 * Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ).coeff i = 0 := by
        intro i hi
        rw [h2X2, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X]
        simp [show i ≠ 2 by omega, show 1 ≠ i by omega]
      have hdeg : (2 * Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ).degree =
          ((2 : ℕ) : WithBot ℕ) :=
        le_antisymm
          (Polynomial.degree_le_of_natDegree_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hgt))
          (Polynomial.le_degree_of_ne_zero (by rw [hc2]; norm_num))
      have hnd : (2 * Polynomial.X ^ 2 - Polynomial.X : Polynomial ℚ).natDegree = 2 :=
        Polynomial.natDegree_eq_of_degree_eq_some hdeg
      refine ⟨hdeg, ?_⟩
      rw [Polynomial.leadingCoeff, hnd, hc2]
      norm_num [Nat.factorial]
  | k + 3 => by
    obtain ⟨_, hd1⟩ := sepPoly_and_divPoly_deg_lc (k + 1)
    obtain ⟨_, hd2⟩ := sepPoly_and_divPoly_deg_lc (k + 2)
    obtain ⟨hdeg1, hlc1⟩ := hd1 (by omega)
    obtain ⟨hdeg2, hlc2⟩ := hd2 (by omega)
    have hk1_eq : 2 * (k + 1) - 2 = 2 * k := by omega
    have hk2_eq : 2 * (k + 2) - 2 = 2 * k + 2 := by omega
    have hk3s_eq : 2 * (k + 3) - 3 = 2 * k + 3 := by omega
    have hk3d_eq : 2 * (k + 3) - 2 = 2 * k + 4 := by omega
    rw [hk1_eq] at hdeg1 hlc1
    rw [hk2_eq] at hdeg2 hlc2
    have h2m := degree_nsmul_pos (c := 2) (by norm_num) (divPoly (k + 2))
    rw [← two_mul_eq_C_mul] at h2m
    have hlt1 : (divPoly (k + 1)).degree < (2 * divPoly (k + 2)).degree := by
      rw [hdeg1, h2m.1, hdeg2]
      exact WithBot.coe_lt_coe.mpr (show 2 * k < 2 * k + 2 by omega)
    obtain ⟨hdeg_in1, hlc_in1⟩ := degree_and_lc_add_of_lt hlt1
    rw [h2m.1, hdeg2] at hdeg_in1
    rw [h2m.2, hlc2] at hlc_in1
    have hne_in1 : divPoly (k + 1) + 2 * divPoly (k + 2) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hdeg_in1
      exact WithBot.bot_ne_coe hdeg_in1
    have hnd_in1 : (divPoly (k + 1) + 2 * divPoly (k + 2)).natDegree = 2 * k + 2 :=
      Polynomial.natDegree_eq_of_degree_eq_some hdeg_in1
    have hs_deg : (sepPoly (k + 3)).degree = ((2 * k + 3 : ℕ) : WithBot ℕ) := by
      rw [sepPoly_add_three, degree_sumPoly hne_in1, hnd_in1]
    have hs_lc : (sepPoly (k + 3)).leadingCoeff =
        (2 : ℚ) ^ (2 * k + 3) / ((2 * k + 3).factorial : ℚ) := by
      rw [sepPoly_add_three, leadingCoeff_sumPoly hne_in1, hlc_in1, hnd_in1]
      exact two_mul_pow_div_factorial_div (2 * k + 2)
    -- Now divPoly (k + 3)
    have h3m := degree_nsmul_pos (c := 3) (by norm_num) (divPoly (k + 2))
    rw [← three_mul_eq_C_mul] at h3m
    have hlt2 : (divPoly (k + 1)).degree < (3 * divPoly (k + 2)).degree := by
      rw [hdeg1, h3m.1, hdeg2]
      exact WithBot.coe_lt_coe.mpr (show 2 * k < 2 * k + 2 by omega)
    obtain ⟨hdeg_mid, _⟩ := degree_and_lc_add_of_lt hlt2
    rw [h3m.1, hdeg2] at hdeg_mid
    have h2s := degree_nsmul_pos (c := 2) (by norm_num) (sepPoly (k + 3))
    rw [← two_mul_eq_C_mul] at h2s
    have hlt3 : (divPoly (k + 1) + 3 * divPoly (k + 2)).degree < (2 * sepPoly (k + 3)).degree := by
      rw [hdeg_mid, h2s.1, hs_deg]
      exact WithBot.coe_lt_coe.mpr (show 2 * k + 2 < 2 * k + 3 by omega)
    obtain ⟨hdeg_in2, hlc_in2⟩ := degree_and_lc_add_of_lt hlt3
    rw [h2s.1, hs_deg] at hdeg_in2
    rw [h2s.2, hs_lc] at hlc_in2
    have hne_in2 : divPoly (k + 1) + 3 * divPoly (k + 2) + 2 * sepPoly (k + 3) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hdeg_in2
      exact WithBot.bot_ne_coe hdeg_in2
    have hnd_in2 :
        (divPoly (k + 1) + 3 * divPoly (k + 2) + 2 * sepPoly (k + 3)).natDegree = 2 * k + 3 :=
      Polynomial.natDegree_eq_of_degree_eq_some hdeg_in2
    have hd_deg : (divPoly (k + 3)).degree = ((2 * k + 4 : ℕ) : WithBot ℕ) := by
      rw [divPoly_add_three, degree_sumPoly hne_in2, hnd_in2]
    have hd_lc : (divPoly (k + 3)).leadingCoeff =
        (2 : ℚ) ^ (2 * k + 4) / ((2 * k + 4).factorial : ℚ) := by
      rw [divPoly_add_three, leadingCoeff_sumPoly hne_in2, hlc_in2, hnd_in2]
      exact two_mul_pow_div_factorial_div (2 * k + 3)
    rw [hk3s_eq, hk3d_eq]
    exact ⟨fun _ ↦ ⟨hs_deg, hs_lc⟩, fun _ ↦ ⟨hd_deg, hd_lc⟩⟩

/-- For every $k \ge 2$, `sepPoly k` has exact degree $2k - 3$. -/
theorem degree_sepPoly {k : ℕ} (hk : 2 ≤ k) :
    (sepPoly k).degree = ((2 * k - 3 : ℕ) : WithBot ℕ) :=
  ((sepPoly_and_divPoly_deg_lc k).1 hk).1

/-- For every $k \ge 1$, `divPoly k` has exact degree $2k - 2$. -/
theorem degree_divPoly {k : ℕ} (hk : 1 ≤ k) :
    (divPoly k).degree = ((2 * k - 2 : ℕ) : WithBot ℕ) :=
  ((sepPoly_and_divPoly_deg_lc k).2 hk).1

/-- `natDegree` form of `degree_sepPoly`: for $k \ge 2$, `(sepPoly k).natDegree = 2k - 3`. -/
theorem natDegree_sepPoly {k : ℕ} (hk : 2 ≤ k) : (sepPoly k).natDegree = 2 * k - 3 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_sepPoly hk)

/-- `natDegree` form of `degree_divPoly`: for $k \ge 1$, `(divPoly k).natDegree = 2k - 2`. -/
theorem natDegree_divPoly {k : ℕ} (hk : 1 ≤ k) : (divPoly k).natDegree = 2 * k - 2 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_divPoly hk)

/-- Exact leading coefficient of $s_k(n)$ for $k \ge 2$:
$\mathrm{lc}(s_k) = \frac{2^{2k-3}}{(2k-3)!}$. -/
theorem leadingCoeff_sepPoly {k : ℕ} (hk : 2 ≤ k) :
    (sepPoly k).leadingCoeff = (2 : ℚ) ^ (2 * k - 3) / ((2 * k - 3).factorial : ℚ) :=
  ((sepPoly_and_divPoly_deg_lc k).1 hk).2

/-- Exact leading coefficient of $d_k(n)$ for $k \ge 1$:
$\mathrm{lc}(d_k) = \frac{2^{2k-2}}{(2k-2)!}$. -/
theorem leadingCoeff_divPoly {k : ℕ} (hk : 1 ≤ k) :
    (divPoly k).leadingCoeff = (2 : ℚ) ^ (2 * k - 2) / ((2 * k - 2).factorial : ℚ) :=
  ((sepPoly_and_divPoly_deg_lc k).2 hk).2

/-- Two rational polynomials of degree at most $d$ that agree on at least $d + 1$ points are
equal. -/
theorem eq_of_degree_le_of_eval_eq_on_finset {P Q : Polynomial ℚ} {d : ℕ} {S : Finset ℚ}
    (hP : P.degree ≤ d) (hQ : Q.degree ≤ d) (hcard : d + 1 ≤ S.card)
    (heq : ∀ x ∈ S, P.eval x = Q.eval x) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (P - Q).degree ≤ d := le_trans (Polynomial.degree_sub_le P Q) (max_le hP hQ)
  have hnd : (P - Q).natDegree ≤ d := Polynomial.natDegree_le_of_degree_le hdeg
  have hsub_roots : S.val ≤ (P - Q).roots :=
    (Multiset.le_iff_subset S.nodup).mpr fun x hx ↦
      (Polynomial.mem_roots hsub).mpr (by simp [Polynomial.IsRoot, heq x hx])
  have hrcard : S.card ≤ (P - Q).roots.card := Multiset.card_le_card hsub_roots
  have hbound : (P - Q).roots.card ≤ (P - Q).natDegree := Polynomial.card_roots' (P - Q)
  omega

private lemma eq_of_eval_eq_forall_pos {P Q : Polynomial ℚ}
    (h : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℚ) = Q.eval (n : ℚ)) : P = Q := by
  let d := max P.natDegree Q.natDegree
  let S : Finset ℚ := (Finset.Icc 1 (d + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  apply eq_of_degree_le_of_eval_eq_on_finset (d := d) (S := S)
  · exact le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr (le_max_left _ _))
  · exact le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr (le_max_right _ _))
  · simp [S]
  · intro x hx
    simp only [S, Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨n, ⟨hn1, _⟩, rfl⟩
    exact h n hn1

/-- For every $k \ge 2$, there exists a unique polynomial $P \in \mathbb{Q}[X]$ agreeing with
$s_k(n)$ for all $n \ge 1$, and $P$ has exact degree $2k - 3$. -/
theorem existsUnique_poly_sepDivisionCount {k : ℕ} (hk : 2 ≤ k) :
    ∃! P : Polynomial ℚ, P.degree = ((2 * k - 3 : ℕ) : WithBot ℕ) ∧
      ∀ n : ℕ, 1 ≤ n → (sepDivisionCount k n : ℚ) = P.eval (n : ℚ) := by
  refine ⟨sepPoly k, ⟨degree_sepPoly hk, fun n hn ↦ (eval_sepPoly (k := k) hn).symm⟩, ?_⟩
  rintro Q ⟨_, hQ⟩
  apply eq_of_eval_eq_forall_pos
  intro n hn
  rw [← hQ n hn, ← eval_sepPoly (k := k) hn]

/-- For every $k \ge 1$, there exists a unique polynomial $P \in \mathbb{Q}[X]$ agreeing with
$d_k(n)$ for all $n \ge 1$, and $P$ has exact degree $2k - 2$. -/
theorem existsUnique_poly_divisionCount {k : ℕ} (hk : 1 ≤ k) :
    ∃! P : Polynomial ℚ, P.degree = ((2 * k - 2 : ℕ) : WithBot ℕ) ∧
      ∀ n : ℕ, 1 ≤ n → (divisionCount k n : ℚ) = P.eval (n : ℚ) := by
  refine ⟨divPoly k, ⟨degree_divPoly hk, fun n hn ↦ (eval_divPoly (k := k) hn).symm⟩, ?_⟩
  rintro Q ⟨_, hQ⟩
  apply eq_of_eval_eq_forall_pos
  intro n hn
  rw [← hQ n hn, ← eval_divPoly (k := k) hn]

end Theorem3Polynomials

section LeadingCoefficientConjecture

/-- For all $k \ge 2$, the leading coefficients of $d_k(n)$ are strictly decreasing:
$\mathrm{lc}(d_{k+1}) < \mathrm{lc}(d_k)$. -/
theorem leadingCoeff_divPoly_strictAnti {k : ℕ} (hk : 2 ≤ k) :
    (divPoly (k + 1)).leadingCoeff < (divPoly k).leadingCoeff := by
  rw [leadingCoeff_divPoly (by omega), leadingCoeff_divPoly (by omega)]
  set m := 2 * k - 2 with hm_def
  have hm2 : 2 ≤ m := by omega
  have hnext : 2 * (k + 1) - 2 = m + 2 := by omega
  rw [hnext]
  have hfac_pos : (0 : ℚ) < (m.factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hfac_ne : (m.factorial : ℚ) ≠ 0 := hfac_pos.ne'
  have hpow_pos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  have hprod_gt : (4 : ℚ) < ((m + 1 : ℚ) * (m + 2 : ℚ)) := by
    have hm_rat : (2 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm2
    nlinarith
  have hprod_pos : (0 : ℚ) < (m + 1 : ℚ) * (m + 2 : ℚ) := by linarith
  have hstep : (2 : ℚ) ^ (m + 2) / ((m + 2).factorial : ℚ) =
      ((2 : ℚ) ^ m / (m.factorial : ℚ)) * (4 / ((m + 1 : ℚ) * (m + 2 : ℚ))) := by
    have hm1 : (m + 1 : ℚ) ≠ 0 := by positivity
    have hm2' : (m + 2 : ℚ) ≠ 0 := by positivity
    rw [pow_add, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp [hfac_ne, hm1, hm2']
    ring
  rw [hstep]
  have hratio_lt : 4 / ((m + 1 : ℚ) * (m + 2 : ℚ)) < 1 :=
    (div_lt_one hprod_pos).mpr hprod_gt
  have hpos_base : 0 < (2 : ℚ) ^ m / (m.factorial : ℚ) := div_pos hpow_pos hfac_pos
  nlinarith

/-- Explicit leading coefficients of $d_k(n)$ for $k = 1, 2, 3, 4, 5$:
$\mathrm{lc}(d_1) = 1$, $\mathrm{lc}(d_2) = 2$, $\mathrm{lc}(d_3) = \frac{2}{3}$,
$\mathrm{lc}(d_4) = \frac{4}{45}$, and $\mathrm{lc}(d_5) = \frac{2}{315}$. -/
theorem leadingCoeff_divPoly_values :
    (divPoly 1).leadingCoeff = 1 ∧
      (divPoly 2).leadingCoeff = 2 ∧
      (divPoly 3).leadingCoeff = 2 / 3 ∧
      (divPoly 4).leadingCoeff = 4 / 45 ∧
      (divPoly 5).leadingCoeff = 2 / 315 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [leadingCoeff_divPoly (by omega)]
      norm_num [Nat.factorial]

end LeadingCoefficientConjecture

end Papers.arxiv_2106_14755
