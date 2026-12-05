module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiaowei Wang, "On Some Integral Representation Of \zeta(n) Involving Nielsen's Generalized
Polylogarithms And The Related Partition Problem", arXiv:2101.03421,
https://arxiv.org/abs/2101.03421. Original paper copyright (c) 2021 Xiaowei Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Tactic.FieldSimp

/-!
# Binomial Expansion of Symmetric Difference Polynomials and Partition Coefficients

Formalization of the algebraic and combinatorial core of Section 3 of
`Integral_Representation_zeta.tex` (`arXiv:2101.03421`,
lines 226–430), together with explicit evaluation formulas used in Section 4 and Section 5.

## Main declarations

* **Symmetric difference polynomials**:
  `Papers.«arxiv-2101.03421».symmetricDiffPoly`, `Papers.«arxiv-2101.03421».symmetricDiffPoly_def`,
  `Papers.«arxiv-2101.03421».symmetricDiffPoly_symm`,
  `Papers.«arxiv-2101.03421».isHomogeneous_symmetricDiffPoly`,
  `Papers.«arxiv-2101.03421».symmetricDiffPoly_eq_sum`.
* **Product expansion coefficients and index sets**:
  `Papers.«arxiv-2101.03421».binomIndexSet`, `Papers.«arxiv-2101.03421».binomIndexSet_def`,
  `Papers.«arxiv-2101.03421».mem_binomIndexSet`,
  `Papers.«arxiv-2101.03421».coeff_prod_symmetricDiffPoly_pow`,
  `Papers.«arxiv-2101.03421».coeff_prod_symmetricDiffPoly_pow_eq_zero`,
  `Papers.«arxiv-2101.03421».unrepairedBinomIndexSet`,
  `Papers.«arxiv-2101.03421».lemma2_unrepaired_counterexample`.
* **Partition binomial and rational coefficients**:
  `Papers.«arxiv-2101.03421».partSize`, `Papers.«arxiv-2101.03421».partSizeMult`,
  `Papers.«arxiv-2101.03421».partBinomCoeff`, `Papers.«arxiv-2101.03421».partBinomCoeff_def`,
  `Papers.«arxiv-2101.03421».intCast_partBinomCoeff`,
  `Papers.«arxiv-2101.03421».partBinomCoeff_eq_binomIndexSum`,
  `Papers.«arxiv-2101.03421».partBinomCoeff_eq_zero_of_lt`,
  `Papers.«arxiv-2101.03421».partBinomCoeff_eq_zero_of_gt`,
  `Papers.«arxiv-2101.03421».partBinomCoeff_symm`,
  `Papers.«arxiv-2101.03421».partitionCoeff`, `Papers.«arxiv-2101.03421».partitionCoeff_def`,
  `Papers.«arxiv-2101.03421».partitionCoeff_eq_binomIndexSum`,
  `Papers.«arxiv-2101.03421».partitionCoeff_eq_factorial_form`.
* **Explicit evaluations and statement discrepancy witnesses**:
  `Papers.«arxiv-2101.03421».partitionCoeff_one_part`,
  `Papers.«arxiv-2101.03421».partitionCoeff_two_distinct_parts_two`,
  `Papers.«arxiv-2101.03421».partitionCoeff_two_equal_parts_two`,
  `Papers.«arxiv-2101.03421».unrepairedInnerSumCoeff`,
  `Papers.«arxiv-2101.03421».unrepairedThm8IndexSet`,
  `Papers.«arxiv-2101.03421».unrepairedBoundBSubOneCoeff`,
  `Papers.«arxiv-2101.03421».thm8_inner_sum_counterexample`,
  `Papers.«arxiv-2101.03421».thm8_bound_b_sub_one_counterexample`,
  `Papers.«arxiv-2101.03421».thm8_bound_b_sub_one_counterexample_le`.

## Source correspondence

* Lines 226–236: `Papers.«arxiv-2101.03421».symmetricDiffPoly`,
  `Papers.«arxiv-2101.03421».isHomogeneous_symmetricDiffPoly`.
* Lines 299–331 (Lemma 2): `Papers.«arxiv-2101.03421».binomIndexSet`,
  `Papers.«arxiv-2101.03421».coeff_prod_symmetricDiffPoly_pow`,
  `Papers.«arxiv-2101.03421».coeff_prod_symmetricDiffPoly_pow_eq_zero`,
  `Papers.«arxiv-2101.03421».lemma2_unrepaired_counterexample`.
* Lines 332–340 ($C_b(X)$): `Papers.«arxiv-2101.03421».partBinomCoeff`,
  `Papers.«arxiv-2101.03421».partBinomCoeff_eq_zero_of_lt`,
  `Papers.«arxiv-2101.03421».partBinomCoeff_eq_zero_of_gt`,
  `Papers.«arxiv-2101.03421».partBinomCoeff_symm`,
  `Papers.«arxiv-2101.03421».partBinomCoeff_eq_binomIndexSum`.
* Lines 391, 400–430 (Theorem 8): `Papers.«arxiv-2101.03421».partitionCoeff`,
  `Papers.«arxiv-2101.03421».partitionCoeff_eq_binomIndexSum`,
  `Papers.«arxiv-2101.03421».partitionCoeff_eq_factorial_form`,
  `Papers.«arxiv-2101.03421».thm8_inner_sum_counterexample`,
  `Papers.«arxiv-2101.03421».thm8_bound_b_sub_one_counterexample`,
  `Papers.«arxiv-2101.03421».thm8_bound_b_sub_one_counterexample_le`.
* Lines 473–474, 487–488, Section 5: `Papers.«arxiv-2101.03421».partitionCoeff_one_part`,
  `Papers.«arxiv-2101.03421».partitionCoeff_two_distinct_parts_two`,
  `Papers.«arxiv-2101.03421».partitionCoeff_two_equal_parts_two`.

## Formalization notes

Three statement discrepancies in `arXiv:2101.03421` (lines 299–430) are documented and repaired:

1. **Index upper bound in Lemma 2 (lines 310 and 321)**: $\mathfrak{S}(\mu)$ is stated with
   $1 \le \ell_{ji} \le n_j$, whereas the binomial expansion of $P_{n_j}$ ranges over
   $1 \le \ell_{ji} \le n_j - 1$. The sharp repaired version uses `1 ≤ ℓ j i ≤ n j - 1`, and
   `Papers.«arxiv-2101.03421».lemma2_unrepaired_counterexample` witnesses the discrepancy at $K =
   1$, $n_0 = 2$,
   $k_0 = 2$, $\lambda = 1$, $\mu = 3$ (true coefficient $0$, unrepaired sum $4$).
2. **Sum placement in Theorem 8 (lines 404 and 408)**: $\sum_{\ell \in \mathfrak{S}(b)}$ is
   written inside $\prod_{j=1}^J$ instead of outside the product over $j$. The repaired statements
   place the sum over `binomIndexSet` outside the product over $j$, and
   `Papers.«arxiv-2101.03421».thm8_inner_sum_counterexample` witnesses the discrepancy at $N = 7$,
   $b = 4$,
   $X = \{3, 4\}$ (true value $-5/2$, inner-sum formula $-5$).
3. **Index bound in Theorem 8 (line 412)**: $\mathfrak{S}(b)$ is stated with $1 \le \ell \le b - 1$
   (and omits `= b`) rather than $1 \le \ell_{ji} \le n_j - 1$ with $\sum_{j,i} \ell_{ji} = b$.
   `Papers.«arxiv-2101.03421».thm8_bound_b_sub_one_counterexample` witnesses this at $b = 1$, $N =
   3$, $X = \{3\}$ (true value $1$, $b - 1$ bound gives $0$), and
   `Papers.«arxiv-2101.03421».thm8_bound_b_sub_one_counterexample_le` witnesses it with
   nondegenerate $a = b = 2$, $1 \le b - 1$, and $\|X\| \le b \le N - \|X\|$ at $N = 4$, $b = 2$,
   (true value $-3/2$, $b - 1$ bound gives $0$).
-/

@[expose] public section

namespace Papers.arxiv_2101_03421

section SymmetricDiffPoly

/-- The symmetric difference polynomial `P_n(x, y) = (x + y)^n - x^n - y^n` in `ℤ[X 0, X 1]`. -/
noncomputable def symmetricDiffPoly (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (MvPolynomial.X 0 + MvPolynomial.X 1) ^ n - MvPolynomial.X 0 ^ n - MvPolynomial.X 1 ^ n

/-- Definitional unfolding of `symmetricDiffPoly`. -/
theorem symmetricDiffPoly_def (n : ℕ) :
    symmetricDiffPoly n =
      (MvPolynomial.X 0 + MvPolynomial.X 1) ^ n - MvPolynomial.X 0 ^ n - MvPolynomial.X 1 ^ n :=
  rfl

@[simp]
theorem symmetricDiffPoly_zero : symmetricDiffPoly 0 = -1 := by
  rw [symmetricDiffPoly_def]
  simp

@[simp]
theorem symmetricDiffPoly_one : symmetricDiffPoly 1 = 0 := by
  rw [symmetricDiffPoly_def]
  simp

/-- `symmetricDiffPoly n` is invariant under swapping the two variables `X 0` and `X 1`. -/
theorem symmetricDiffPoly_symm (n : ℕ) :
    MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (symmetricDiffPoly n) = symmetricDiffPoly n := by
  rw [symmetricDiffPoly_def]
  simp only [map_sub, map_pow, map_add, MvPolynomial.rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  ring

/-- `symmetricDiffPoly n` is homogeneous of total degree `n`. -/
theorem isHomogeneous_symmetricDiffPoly (n : ℕ) :
    (symmetricDiffPoly n).IsHomogeneous n := by
  rw [symmetricDiffPoly_def]
  have hx : (MvPolynomial.X (R := ℤ) (0 : Fin 2) + MvPolynomial.X 1).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X ℤ 0).add (MvPolynomial.isHomogeneous_X ℤ 1)
  have hxn : ((MvPolynomial.X (R := ℤ) (0 : Fin 2) + MvPolynomial.X 1) ^ n).IsHomogeneous n := by
    simpa only [one_mul] using hx.pow n
  have hx0 : (MvPolynomial.X (R := ℤ) (0 : Fin 2) ^ n).IsHomogeneous n :=
    MvPolynomial.isHomogeneous_X_pow 0 n
  have hx1 : (MvPolynomial.X (R := ℤ) (1 : Fin 2) ^ n).IsHomogeneous n :=
    MvPolynomial.isHomogeneous_X_pow 1 n
  exact (hxn.sub hx0).sub hx1

/-- For `2 ≤ n`, `symmetricDiffPoly n` equals the interior binomial sum
`∑ l ∈ Finset.Icc 1 (n - 1), C (n.choose l : ℤ) * X 0 ^ (n - l) * X 1 ^ l`. -/
theorem symmetricDiffPoly_eq_sum {n : ℕ} (hn : 2 ≤ n) :
    symmetricDiffPoly n =
      ∑ l ∈ Finset.Icc 1 (n - 1),
        MvPolynomial.C (n.choose l : ℤ) *
          MvPolynomial.X 0 ^ (n - l) * MvPolynomial.X 1 ^ l := by
  rw [symmetricDiffPoly_def]
  have hpow : (MvPolynomial.X (R := ℤ) 0 + MvPolynomial.X 1) ^ n =
      ∑ l ∈ Finset.range (n + 1),
        MvPolynomial.X 1 ^ l * MvPolynomial.X 0 ^ (n - l) *
          (n.choose l : MvPolynomial (Fin 2) ℤ) := by
    rw [add_comm, add_pow]
  rw [hpow, Finset.sum_range_succ]
  have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
    ext l
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp)]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self]
  have hsub : (MvPolynomial.X (R := ℤ) 0 ^ n +
      ∑ l ∈ Finset.Icc 1 (n - 1),
        MvPolynomial.X 1 ^ l * MvPolynomial.X 0 ^ (n - l) *
          (n.choose l : MvPolynomial (Fin 2) ℤ)) +
      MvPolynomial.X 1 ^ n - MvPolynomial.X 0 ^ n - MvPolynomial.X 1 ^ n =
      ∑ l ∈ Finset.Icc 1 (n - 1),
        MvPolynomial.X 1 ^ l * MvPolynomial.X 0 ^ (n - l) *
          (n.choose l : MvPolynomial (Fin 2) ℤ) := by
    ring
  rw [hsub]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← MvPolynomial.C_eq_natCast]
  ring

end SymmetricDiffPoly

section LemmaTwo

private lemma fin_two_finsupp_eq_iff (a₁ b₁ a₂ b₂ : ℕ) :
    Finsupp.single (0 : Fin 2) a₁ + Finsupp.single 1 b₁ =
      Finsupp.single 0 a₂ + Finsupp.single 1 b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · intro h
    have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
    have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma fin_two_finsupp_degree (a b : ℕ) :
    (Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b).degree = a + b := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  simp

private lemma fin_two_term_eq_monomial (c : ℤ) (a b : ℕ) :
    MvPolynomial.C c * MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X 1 ^ b =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) c := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]

private lemma fin_two_term_mul_coeff (c₁ c₂ : ℤ) (a₁ b₁ a₂ b₂ lam mu : ℕ) :
    ((MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) ^ a₁ * MvPolynomial.X 1 ^ b₁) *
      (MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ a₂ * MvPolynomial.X 1 ^ b₂)).coeff
        (Finsupp.single 0 lam + Finsupp.single 1 mu) =
      if a₁ + a₂ = lam ∧ b₁ + b₂ = mu then c₁ * c₂ else 0 := by
  have hmul :
      (MvPolynomial.C c₁ * MvPolynomial.X (0 : Fin 2) ^ a₁ * MvPolynomial.X 1 ^ b₁) *
        (MvPolynomial.C c₂ * MvPolynomial.X (0 : Fin 2) ^ a₂ * MvPolynomial.X 1 ^ b₂) =
        MvPolynomial.C (c₁ * c₂) * MvPolynomial.X (0 : Fin 2) ^ (a₁ + a₂) *
          MvPolynomial.X 1 ^ (b₁ + b₂) := by
    rw [map_mul]
    ring
  rw [hmul, fin_two_term_eq_monomial, MvPolynomial.coeff_monomial]
  simp only [fin_two_finsupp_eq_iff]

/-- Computable finset of index families `ℓ : (j : Fin K) → Fin (k j) → ℕ` with
`1 ≤ ℓ j i ≤ n j - 1` and total sum `∑ j, ∑ i, ℓ j i = mu`. -/
def binomIndexSet {K : ℕ} (n k : Fin K → ℕ) (mu : ℕ) :
    Finset ((j : Fin K) → Fin (k j) → ℕ) :=
  (Fintype.piFinset fun j : Fin K ↦
    Fintype.piFinset fun _ : Fin (k j) ↦ Finset.Icc 1 (n j - 1)).filter
    fun ℓ ↦ ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i = mu

/-- Definitional unfolding of `binomIndexSet`. -/
theorem binomIndexSet_def {K : ℕ} (n k : Fin K → ℕ) (mu : ℕ) :
    binomIndexSet n k mu =
      (Fintype.piFinset fun j : Fin K ↦
        Fintype.piFinset fun _ : Fin (k j) ↦ Finset.Icc 1 (n j - 1)).filter
        fun ℓ ↦ ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i = mu :=
  rfl

@[simp, grind =]
theorem mem_binomIndexSet {K : ℕ} {n k : Fin K → ℕ} {mu : ℕ}
    {ℓ : (j : Fin K) → Fin (k j) → ℕ} :
    ℓ ∈ binomIndexSet n k mu ↔
      (∀ j i, 1 ≤ ℓ j i ∧ ℓ j i ≤ n j - 1) ∧ ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i = mu := by
  simp only [binomIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

/-- If `mu < ∑ j, k j`, then `binomIndexSet n k mu` is empty. -/
theorem binomIndexSet_eq_empty_of_lt {K : ℕ} {n k : Fin K → ℕ} {mu : ℕ}
    (hmu : mu < ∑ j, k j) : binomIndexSet n k mu = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ℓ hℓ
  rw [mem_binomIndexSet] at hℓ
  have hle : ∑ j : Fin K, k j ≤ ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      k j = ∑ _ : Fin (k j), 1 := by simp
      _ ≤ ∑ i : Fin (k j), ℓ j i := Finset.sum_le_sum fun i _ ↦ (hℓ.1 j i).1
  omega

/-- If `∑ j, (n j - 1) * k j < mu`, then `binomIndexSet n k mu` is empty. -/
theorem binomIndexSet_eq_empty_of_gt {K : ℕ} {n k : Fin K → ℕ} {mu : ℕ}
    (hmu : ∑ j, (n j - 1) * k j < mu) : binomIndexSet n k mu = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ℓ hℓ
  rw [mem_binomIndexSet] at hℓ
  have hle : ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i ≤ ∑ j : Fin K, (n j - 1) * k j := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      ∑ i : Fin (k j), ℓ j i ≤ ∑ _ : Fin (k j), (n j - 1) :=
        Finset.sum_le_sum fun i _ ↦ (hℓ.1 j i).2
      _ = (n j - 1) * k j := by simp [mul_comm]
  omega

/-- Coefficient of `x ^ lam * y ^ mu` in `∏ j : Fin K, symmetricDiffPoly (n j) ^ k j` when
`∀ j, 2 ≤ n j` and `lam + mu = ∑ j, n j * k j`. -/
theorem coeff_prod_symmetricDiffPoly_pow {K : ℕ} (n k : Fin K → ℕ) (lam mu : ℕ)
    (hn : ∀ j, 2 ≤ n j) (hsum : lam + mu = ∑ j, n j * k j) :
    (∏ j : Fin K, symmetricDiffPoly (n j) ^ (k j)).coeff
        (Finsupp.single 0 lam + Finsupp.single 1 mu) =
      ∑ ℓ ∈ binomIndexSet n k mu,
        ∏ j : Fin K, ∏ i : Fin (k j), ((n j).choose (ℓ j i) : ℤ) := by
  have hexp : ∏ j : Fin K, symmetricDiffPoly (n j) ^ (k j) =
      ∑ ℓ ∈ Fintype.piFinset (fun j : Fin K ↦
          Fintype.piFinset fun _ : Fin (k j) ↦ Finset.Icc 1 (n j - 1)),
        MvPolynomial.monomial
          (Finsupp.single 0 (∑ j : Fin K, ∑ i : Fin (k j), (n j - ℓ j i)) +
            Finsupp.single 1 (∑ j : Fin K, ∑ i : Fin (k j), ℓ j i))
          (∏ j : Fin K, ∏ i : Fin (k j), ((n j).choose (ℓ j i) : ℤ)) := by
    have hpow : ∀ j : Fin K, symmetricDiffPoly (n j) ^ (k j) =
        ∑ g ∈ Fintype.piFinset (fun _ : Fin (k j) ↦ Finset.Icc 1 (n j - 1)),
          ∏ i : Fin (k j),
            (MvPolynomial.C ((n j).choose (g i) : ℤ) *
              MvPolynomial.X 0 ^ (n j - g i) * MvPolynomial.X 1 ^ g i) := by
      intro j
      calc
        symmetricDiffPoly (n j) ^ (k j) =
            ∏ _ : Fin (k j), symmetricDiffPoly (n j) := by simp
        _ = ∏ _ : Fin (k j), ∑ l ∈ Finset.Icc 1 (n j - 1),
              MvPolynomial.C ((n j).choose l : ℤ) *
                MvPolynomial.X 0 ^ (n j - l) * MvPolynomial.X 1 ^ l := by
          refine Finset.prod_congr rfl fun _ _ ↦ symmetricDiffPoly_eq_sum (hn j)
        _ = _ := Finset.prod_univ_sum _ _
    simp_rw [hpow, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C, Finset.prod_pow_eq_pow_sum]
    exact fin_two_term_eq_monomial _ _ _
  rw [hexp, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  rw [binomIndexSet_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [Fintype.mem_piFinset] at hℓ
  have hdeg : (∑ j : Fin K, ∑ i : Fin (k j), (n j - ℓ j i)) +
      (∑ j : Fin K, ∑ i : Fin (k j), ℓ j i) = ∑ j : Fin K, n j * k j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    calc
      ∑ i : Fin (k j), (n j - ℓ j i + ℓ j i) = ∑ _ : Fin (k j), n j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hli := (Fintype.mem_piFinset.mp (hℓ j) i)
        rw [Finset.mem_Icc] at hli
        omega
      _ = n j * k j := by simp [mul_comm]
  simp only [fin_two_finsupp_eq_iff]
  by_cases hmu : ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i = mu
  · have hlam : ∑ j : Fin K, ∑ i : Fin (k j), (n j - ℓ j i) = lam := by omega
    simp [hlam, hmu]
  · simp [hmu]

/-- Off-degree and boundary vanishing of coefficients in
`∏ j : Fin K, symmetricDiffPoly (n j) ^ k j` when `1 ≤ K`, `∀ j, 2 ≤ n j`, `∀ j, 1 ≤ k j`,
and either `lam + mu ≠ ∑ j, n j * k j` or `lam * mu = 0`. -/
theorem coeff_prod_symmetricDiffPoly_pow_eq_zero {K : ℕ} (n k : Fin K → ℕ) (lam mu : ℕ)
    (hK : 1 ≤ K) (hn : ∀ j, 2 ≤ n j) (hk : ∀ j, 1 ≤ k j)
    (h : lam + mu ≠ ∑ j, n j * k j ∨ lam * mu = 0) :
    (∏ j : Fin K, symmetricDiffPoly (n j) ^ (k j)).coeff
        (Finsupp.single 0 lam + Finsupp.single 1 mu) = 0 := by
  by_cases hsum : lam + mu = ∑ j, n j * k j
  · have hmul : lam * mu = 0 := h.resolve_left (not_not.mpr hsum)
    rw [coeff_prod_symmetricDiffPoly_pow n k lam mu hn hsum]
    have hk_pos : 1 ≤ ∑ j : Fin K, k j := by
      have h0 : (⟨0, hK⟩ : Fin K) ∈ Finset.univ := Finset.mem_univ _
      exact (hk ⟨0, hK⟩).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0)
    rcases mul_eq_zero.mp hmul with rfl | rfl
    · have hgt : ∑ j : Fin K, (n j - 1) * k j < mu := by
        have hlt_j : ∀ j : Fin K, (n j - 1) * k j + k j = n j * k j := fun j ↦ by
          have := hn j
          calc
            (n j - 1) * k j + k j = (n j - 1 + 1) * k j := by ring
            _ = n j * k j := by rw [Nat.sub_add_cancel (by omega)]
        have htot : ∑ j : Fin K, (n j - 1) * k j + ∑ j : Fin K, k j = ∑ j : Fin K, n j * k j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ hlt_j j
        omega
      rw [binomIndexSet_eq_empty_of_gt hgt, Finset.sum_empty]
    · rw [binomIndexSet_eq_empty_of_lt (by omega), Finset.sum_empty]
  · have hhom : (∏ j : Fin K, symmetricDiffPoly (n j) ^ (k j)).IsHomogeneous
        (∑ j : Fin K, n j * k j) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦ (isHomogeneous_symmetricDiffPoly (n j)).pow _
    exact hhom.coeff_eq_zero (by rw [fin_two_finsupp_degree]; exact hsum)

/-- Unrepaired index set using the upper bound `1 ≤ ℓ j i ≤ n j` instead of `n j - 1`. -/
def unrepairedBinomIndexSet {K : ℕ} (n k : Fin K → ℕ) (mu : ℕ) :
    Finset ((j : Fin K) → Fin (k j) → ℕ) :=
  (Fintype.piFinset fun j : Fin K ↦
    Fintype.piFinset fun _ : Fin (k j) ↦ Finset.Icc 1 (n j)).filter
    fun ℓ ↦ ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i = mu

/-- Definitional unfolding of `unrepairedBinomIndexSet`. -/
theorem unrepairedBinomIndexSet_def {K : ℕ} (n k : Fin K → ℕ) (mu : ℕ) :
    unrepairedBinomIndexSet n k mu =
      (Fintype.piFinset fun j : Fin K ↦
        Fintype.piFinset fun _ : Fin (k j) ↦ Finset.Icc 1 (n j)).filter
        fun ℓ ↦ ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i = mu :=
  rfl

@[simp, grind =]
theorem mem_unrepairedBinomIndexSet {K : ℕ} {n k : Fin K → ℕ} {mu : ℕ}
    {ℓ : (j : Fin K) → Fin (k j) → ℕ} :
    ℓ ∈ unrepairedBinomIndexSet n k mu ↔
      (∀ j i, 1 ≤ ℓ j i ∧ ℓ j i ≤ n j) ∧ ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i = mu := by
  simp only [unrepairedBinomIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]

/-- Counterexample showing that using `1 ≤ ℓ j i ≤ n j` fails for `K = 1`, `n 0 = 2`,
`k 0 = 2`, `lam = 1`, `mu = 3`: the true coefficient is `0`, while the unrepaired sum is `4`. -/
theorem lemma2_unrepaired_counterexample :
    let n : Fin 1 → ℕ := fun _ ↦ 2
    let k : Fin 1 → ℕ := fun _ ↦ 2
    (∀ j, 2 ≤ n j) ∧ (∀ j, 1 ≤ k j) ∧ (1 + 3 = ∑ j, n j * k j) ∧ (1 * 3 ≠ 0) ∧
      (∏ j : Fin 1, symmetricDiffPoly (n j) ^ (k j)).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 3) = 0 ∧
      (∑ ℓ ∈ unrepairedBinomIndexSet n k 3,
        ∏ j : Fin 1, ∏ i : Fin (k j), ((n j).choose (ℓ j i) : ℤ)) = 4 := by
  intro n k
  refine ⟨fun _ ↦ by decide, fun _ ↦ by decide, by decide, by decide, ?_, by decide⟩
  rw [coeff_prod_symmetricDiffPoly_pow n k 1 3 (fun _ ↦ by decide) (by decide)]
  decide

end LemmaTwo

section PartitionCoeffs

/-- Ordered distinct part sizes of a partition `X : Nat.Partition N`, indexed by
`Fin X.parts.toFinset.card`. -/
def partSize {N : ℕ} (X : Nat.Partition N) : Fin X.parts.toFinset.card → ℕ :=
  X.parts.toFinset.orderEmbOfFin rfl

/-- Definitional unfolding of `partSize`. -/
theorem partSize_def {N : ℕ} (X : Nat.Partition N) :
    partSize X = X.parts.toFinset.orderEmbOfFin rfl :=
  rfl

/-- Multiplicity of the `j`-th distinct part size in `X : Nat.Partition N`. -/
def partSizeMult {N : ℕ} (X : Nat.Partition N) (j : Fin X.parts.toFinset.card) : ℕ :=
  X.parts.count (partSize X j)

/-- Definitional unfolding of `partSizeMult`. -/
theorem partSizeMult_def {N : ℕ} (X : Nat.Partition N) (j : Fin X.parts.toFinset.card) :
    partSizeMult X j = X.parts.count (partSize X j) :=
  rfl

/-- Each `partSize X j` belongs to `X.parts`. -/
theorem partSize_mem {N : ℕ} {X : Nat.Partition N} (j : Fin X.parts.toFinset.card) :
    partSize X j ∈ X.parts :=
  Multiset.mem_toFinset.mp (Finset.orderEmbOfFin_mem X.parts.toFinset rfl j)

/-- Every distinct part size of `X` has multiplicity at least `1`. -/
theorem partSizeMult_pos {N : ℕ} {X : Nat.Partition N} (j : Fin X.parts.toFinset.card) :
    1 ≤ partSizeMult X j :=
  Multiset.count_pos.mpr (partSize_mem j)

private lemma prod_parts_eq_prod_partSize {α : Type*} [CommMonoid α] {N : ℕ}
    (X : Nat.Partition N) (f : ℕ → ℕ → α) :
    ∏ m ∈ X.parts.toFinset, f m (X.parts.count m) =
      ∏ j : Fin X.parts.toFinset.card, f (partSize X j) (partSizeMult X j) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ X.parts.toFinset rfl]
  rw [Finset.prod_map]
  rfl

private lemma sum_parts_eq_sum_partSize {α : Type*} [AddCommMonoid α] {N : ℕ}
    (X : Nat.Partition N) (f : ℕ → ℕ → α) :
    ∑ m ∈ X.parts.toFinset, f m (X.parts.count m) =
      ∑ j : Fin X.parts.toFinset.card, f (partSize X j) (partSizeMult X j) := by
  conv_lhs => rw [← Finset.map_orderEmbOfFin_univ X.parts.toFinset rfl]
  rw [Finset.sum_map]
  rfl

/-- The sum of the multiplicities of the distinct part sizes equals `X.parts.card`. -/
theorem sum_partSizeMult {N : ℕ} (X : Nat.Partition N) :
    ∑ j : Fin X.parts.toFinset.card, partSizeMult X j = X.parts.card := by
  rw [← sum_parts_eq_sum_partSize X (fun _ c ↦ c), Multiset.toFinset_sum_count_eq]

/-- The weighted sum of distinct part sizes times their multiplicities equals `N`. -/
theorem sum_partSize_mul_partSizeMult {N : ℕ} (X : Nat.Partition N) :
    ∑ j : Fin X.parts.toFinset.card, partSize X j * partSizeMult X j = N := by
  rw [← sum_parts_eq_sum_partSize X (fun m c ↦ m * c)]
  conv_rhs => rw [← X.parts_sum]
  rw [Finset.sum_multiset_count]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [smul_eq_mul, mul_comm]

/-- Partition binomial coefficient `C_b(X)`, defined as the nonnegative integer coefficient of
`x ^ (N - b) * y ^ b` in `∏ n ∈ X.parts.toFinset, P_n ^ (X.parts.count n)`. -/
noncomputable def partBinomCoeff (b : ℕ) {N : ℕ} (X : Nat.Partition N) : ℕ :=
  ((∏ n ∈ X.parts.toFinset, symmetricDiffPoly n ^ (X.parts.count n)).coeff
    (Finsupp.single 0 (N - b) + Finsupp.single 1 b)).toNat

/-- Definitional unfolding of `partBinomCoeff`. -/
theorem partBinomCoeff_def (b : ℕ) {N : ℕ} (X : Nat.Partition N) :
    partBinomCoeff b X =
      ((∏ n ∈ X.parts.toFinset, symmetricDiffPoly n ^ (X.parts.count n)).coeff
        (Finsupp.single 0 (N - b) + Finsupp.single 1 b)).toNat :=
  rfl

private lemma coeff_prod_partition_nonneg {N : ℕ} (X : Nat.Partition N) (d : Fin 2 →₀ ℕ) :
    0 ≤ (∏ n ∈ X.parts.toFinset, symmetricDiffPoly n ^ (X.parts.count n)).coeff d := by
  by_cases h1 : 1 ∈ X.parts
  · have h1fin : 1 ∈ X.parts.toFinset := Multiset.mem_toFinset.mpr h1
    have hc : X.parts.count 1 ≠ 0 := Nat.ne_of_gt (Multiset.count_pos.mpr h1)
    rw [← Finset.mul_prod_erase _ _ h1fin, symmetricDiffPoly_one, zero_pow hc, zero_mul,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · have h2 : ∀ j, 2 ≤ partSize X j := fun j ↦ by
      have hmem := partSize_mem j
      have hpos := X.parts_pos hmem
      have hne : partSize X j ≠ 1 := fun heq ↦ h1 (heq ▸ hmem)
      omega
    rw [prod_parts_eq_prod_partSize X (fun m c ↦ symmetricDiffPoly m ^ c)]
    by_cases hdeg : d.degree = N
    · have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by
        ext i
        fin_cases i <;> simp
      have hsum : d 0 + d 1 = ∑ j, partSize X j * partSizeMult X j := by
        rw [sum_partSize_mul_partSizeMult, ← hdeg, Finsupp.degree_eq_sum, Fin.sum_univ_two]
      rw [hd, coeff_prod_symmetricDiffPoly_pow (partSize X) (partSizeMult X) (d 0) (d 1) h2 hsum]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        Finset.prod_nonneg fun _ _ ↦ Int.natCast_nonneg _
    · have hhom : (∏ j : Fin X.parts.toFinset.card,
          symmetricDiffPoly (partSize X j) ^ partSizeMult X j).IsHomogeneous
            (∑ j, partSize X j * partSizeMult X j) :=
        MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦
          (isHomogeneous_symmetricDiffPoly (partSize X j)).pow _
      rw [sum_partSize_mul_partSizeMult X] at hhom
      rw [hhom.coeff_eq_zero hdeg]

/-- `partBinomCoeff b X` cast to `ℤ` equals the corresponding multivariate polynomial
coefficient. -/
theorem intCast_partBinomCoeff (b : ℕ) {N : ℕ} (X : Nat.Partition N) :
    (partBinomCoeff b X : ℤ) =
      (∏ n ∈ X.parts.toFinset, symmetricDiffPoly n ^ (X.parts.count n)).coeff
        (Finsupp.single 0 (N - b) + Finsupp.single 1 b) := by
  rw [partBinomCoeff_def]
  exact Int.toNat_of_nonneg (coeff_prod_partition_nonneg X _)

private theorem partBinomCoeff_eq_binomIndexSum_of_two_le (b : ℕ) {N : ℕ} {X : Nat.Partition N}
    (hX : ∀ n ∈ X.parts, 2 ≤ n) :
    partBinomCoeff b X =
      ∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) b,
        ∏ j : Fin X.parts.toFinset.card, ∏ i : Fin (partSizeMult X j),
          (partSize X j).choose (ℓ j i) := by
  have hn : ∀ j, 2 ≤ partSize X j := fun j ↦ hX (partSize X j) (partSize_mem j)
  rw [← Int.natCast_inj, intCast_partBinomCoeff,
    prod_parts_eq_prod_partSize X (fun m c ↦ symmetricDiffPoly m ^ c)]
  by_cases hb : b ≤ N
  · have hsum : (N - b) + b = ∑ j, partSize X j * partSizeMult X j := by
      rw [sum_partSize_mul_partSizeMult, Nat.sub_add_cancel hb]
    rw [coeff_prod_symmetricDiffPoly_pow (partSize X) (partSizeMult X) (N - b) b hn hsum]
    push_cast
    rfl
  · have hdeg : (Finsupp.single (0 : Fin 2) (N - b) + Finsupp.single 1 b).degree ≠ N := by
      rw [fin_two_finsupp_degree]; omega
    have hhom : (∏ j : Fin X.parts.toFinset.card,
        symmetricDiffPoly (partSize X j) ^ partSizeMult X j).IsHomogeneous
          (∑ j, partSize X j * partSizeMult X j) :=
      MvPolynomial.IsHomogeneous.prod _ _ _ fun j _ ↦
        (isHomogeneous_symmetricDiffPoly (partSize X j)).pow _
    rw [sum_partSize_mul_partSizeMult X] at hhom
    have hle : ∑ j : Fin X.parts.toFinset.card, (partSize X j - 1) * partSizeMult X j ≤
        ∑ j : Fin X.parts.toFinset.card, partSize X j * partSizeMult X j :=
      Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    rw [sum_partSize_mul_partSizeMult X] at hle
    rw [hhom.coeff_eq_zero hdeg, binomIndexSet_eq_empty_of_gt (by omega), Finset.sum_empty]
    rfl

/-- Explicit index-set sum formula for `partBinomCoeff b X`. -/
theorem partBinomCoeff_eq_binomIndexSum (b : ℕ) {N : ℕ} (X : Nat.Partition N) :
    partBinomCoeff b X =
      ∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) b,
        ∏ j : Fin X.parts.toFinset.card, ∏ i : Fin (partSizeMult X j),
          (partSize X j).choose (ℓ j i) := by
  by_cases h1 : 1 ∈ X.parts
  · have h1fin : 1 ∈ X.parts.toFinset := Multiset.mem_toFinset.mpr h1
    have hc : X.parts.count 1 ≠ 0 := Nat.ne_of_gt (Multiset.count_pos.mpr h1)
    have hzero : partBinomCoeff b X = 0 := by
      rw [← Int.natCast_inj, intCast_partBinomCoeff, ← Finset.mul_prod_erase _ _ h1fin,
        symmetricDiffPoly_one, zero_pow hc, zero_mul, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply]
      rfl
    have hempty : binomIndexSet (partSize X) (partSizeMult X) b = ∅ := by
      obtain ⟨j, hj⟩ : ∃ j : Fin X.parts.toFinset.card, partSize X j = 1 := by
        have hmem : (1 : ℕ) ∈ Finset.map (X.parts.toFinset.orderEmbOfFin rfl).toEmbedding
            Finset.univ := by simpa [Finset.map_orderEmbOfFin_univ] using h1fin
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
        exact ⟨j, hj⟩
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      rw [mem_binomIndexSet] at hℓ
      have hle := hℓ.1 j ⟨0, partSizeMult_pos j⟩
      omega
    rw [hzero, hempty, Finset.sum_empty]
  · refine partBinomCoeff_eq_binomIndexSum_of_two_le b fun n hn ↦ ?_
    have hpos := X.parts_pos hn
    have hne : n ≠ 1 := fun h ↦ h1 (h ▸ hn)
    omega

/-- If every part of `X` has size at least `2` and `b < X.parts.card`, then
`partBinomCoeff b X = 0`. -/
theorem partBinomCoeff_eq_zero_of_lt {b N : ℕ} {X : Nat.Partition N}
    (hX : ∀ n ∈ X.parts, 2 ≤ n) (hb : b < X.parts.card) : partBinomCoeff b X = 0 := by
  rw [partBinomCoeff_eq_binomIndexSum_of_two_le b hX,
    binomIndexSet_eq_empty_of_lt (by rw [sum_partSizeMult]; exact hb), Finset.sum_empty]

/-- If every part of `X` has size at least `2` and `N - X.parts.card < b`, then
`partBinomCoeff b X = 0`. -/
theorem partBinomCoeff_eq_zero_of_gt {b N : ℕ} {X : Nat.Partition N}
    (hX : ∀ n ∈ X.parts, 2 ≤ n) (hb : N - X.parts.card < b) : partBinomCoeff b X = 0 := by
  rw [partBinomCoeff_eq_binomIndexSum_of_two_le b hX]
  have hadd : ∑ j : Fin X.parts.toFinset.card, (partSize X j - 1) * partSizeMult X j +
      ∑ j : Fin X.parts.toFinset.card, partSizeMult X j =
      ∑ j : Fin X.parts.toFinset.card, partSize X j * partSizeMult X j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 := hX (partSize X j) (partSize_mem j)
    rw [← add_one_mul, Nat.sub_add_cancel (by omega)]
  rw [sum_partSizeMult, sum_partSize_mul_partSizeMult] at hadd
  rw [binomIndexSet_eq_empty_of_gt (by omega), Finset.sum_empty]

/-- Symmetry of the partition binomial coefficient: `C_b(X) = C_{N - b}(X)` when `b ≤ N`. -/
theorem partBinomCoeff_symm {b N : ℕ} {X : Nat.Partition N} (hb : b ≤ N) :
    partBinomCoeff b X = partBinomCoeff (N - b) X := by
  rw [← Int.natCast_inj, intCast_partBinomCoeff, intCast_partBinomCoeff, Nat.sub_sub_self hb]
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let P : MvPolynomial (Fin 2) ℤ :=
    ∏ n ∈ X.parts.toFinset, symmetricDiffPoly n ^ (X.parts.count n)
  have hren : MvPolynomial.rename e P = P := by
    simp only [P, map_prod, map_pow]
    exact Finset.prod_congr rfl fun n _ ↦ by rw [symmetricDiffPoly_symm]
  have hcoeff := MvPolynomial.coeff_rename_mapDomain e e.injective P
    (Finsupp.single 0 (N - b) + Finsupp.single 1 b)
  rw [hren] at hcoeff
  have hmap : (Finsupp.single (0 : Fin 2) (N - b) + Finsupp.single 1 b).mapDomain e =
      Finsupp.single 0 b + Finsupp.single 1 (N - b) := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    simp only [e, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  rw [hmap] at hcoeff
  exact hcoeff.symm

/-- Rational coefficient `c_b(X)` in the partition expansion of `Lz(N - b, b)`. -/
noncomputable def partitionCoeff (b : ℕ) {N : ℕ} (X : Nat.Partition N) : ℚ :=
  (-1 : ℚ) ^ (N + X.parts.card) * (partBinomCoeff b X : ℚ) *
    ∏ n ∈ X.parts.toFinset, ((X.parts.count n).factorial * n ^ (X.parts.count n) : ℚ)⁻¹

/-- Definitional unfolding of `partitionCoeff`. -/
theorem partitionCoeff_def (b : ℕ) {N : ℕ} (X : Nat.Partition N) :
    partitionCoeff b X =
      (-1 : ℚ) ^ (N + X.parts.card) * (partBinomCoeff b X : ℚ) *
        ∏ n ∈ X.parts.toFinset, ((X.parts.count n).factorial * n ^ (X.parts.count n) : ℚ)⁻¹ :=
  rfl

/-- Binomial index-sum formula for `partitionCoeff b X` with the sum over `binomIndexSet`
outside the product over distinct parts. -/
theorem partitionCoeff_eq_binomIndexSum (b : ℕ) {N : ℕ} (X : Nat.Partition N) :
    partitionCoeff b X =
      (-1 : ℚ) ^ (N + X.parts.card) *
        (∏ j : Fin X.parts.toFinset.card,
          ((partSizeMult X j).factorial * partSize X j ^ partSizeMult X j : ℚ)⁻¹) *
        ∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) b,
          ∏ j : Fin X.parts.toFinset.card, ∏ i : Fin (partSizeMult X j),
            ((partSize X j).choose (ℓ j i) : ℚ) := by
  rw [partitionCoeff_def, partBinomCoeff_eq_binomIndexSum b X,
    prod_parts_eq_prod_partSize X (fun m c ↦ ((c.factorial : ℚ) * (m : ℚ) ^ c)⁻¹)]
  push_cast
  ring

/-- Factorial-ratio formula for `partitionCoeff b X`. -/
theorem partitionCoeff_eq_factorial_form (b : ℕ) {N : ℕ} (X : Nat.Partition N) :
    partitionCoeff b X =
      (-1 : ℚ) ^ (N + X.parts.card) *
        (∏ j : Fin X.parts.toFinset.card, ((partSizeMult X j).factorial : ℚ)⁻¹) *
        ∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) b,
          ∏ j : Fin X.parts.toFinset.card, ∏ i : Fin (partSizeMult X j),
            (((partSize X j - 1).factorial : ℚ) /
              ((ℓ j i).factorial * (partSize X j - ℓ j i).factorial : ℚ)) := by
  rw [partitionCoeff_eq_binomIndexSum b X]
  have hprod_split :
      (∏ j : Fin X.parts.toFinset.card,
          ((partSizeMult X j).factorial * partSize X j ^ partSizeMult X j : ℚ)⁻¹) =
        (∏ j : Fin X.parts.toFinset.card, ((partSizeMult X j).factorial : ℚ)⁻¹) *
          (∏ j : Fin X.parts.toFinset.card, (partSize X j ^ partSizeMult X j : ℚ)⁻¹) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [mul_inv]
  rw [hprod_split, mul_assoc ((-1 : ℚ) ^ (N + X.parts.card)),
    mul_assoc (∏ j : Fin X.parts.toFinset.card, ((partSizeMult X j).factorial : ℚ)⁻¹)
      (∏ j : Fin X.parts.toFinset.card, (partSize X j ^ partSizeMult X j : ℚ)⁻¹),
    mul_assoc ((-1 : ℚ) ^ (N + X.parts.card))]
  congr 1; congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rw [mem_binomIndexSet] at hℓ
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hpow_inv : (partSize X j ^ partSizeMult X j : ℚ)⁻¹ =
      ∏ _ : Fin (partSizeMult X j), (partSize X j : ℚ)⁻¹ := by simp
  rw [hpow_inv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hli := hℓ.1 j i
  have hnj2 : 2 ≤ partSize X j := by omega
  have hfact_id : (partSize X j).choose (ℓ j i) *
      ((ℓ j i).factorial * (partSize X j - ℓ j i).factorial) =
      partSize X j * (partSize X j - 1).factorial := by
    rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega),
      Nat.mul_factorial_pred (by omega)]
  have hcast : ((partSize X j).choose (ℓ j i) : ℚ) *
      ((ℓ j i).factorial * (partSize X j - ℓ j i).factorial : ℚ) =
      (partSize X j : ℚ) * ((partSize X j - 1).factorial : ℚ) := by exact_mod_cast hfact_id
  have hnj_ne : (partSize X j : ℚ) ≠ 0 := by positivity
  have hden_ne : ((ℓ j i).factorial * (partSize X j - ℓ j i).factorial : ℚ) ≠ 0 := by positivity
  rw [inv_mul_eq_div, div_eq_div_iff hnj_ne hden_ne]
  linarith

end PartitionCoeffs

section EvaluationHelpers

/-- Evaluation of `partitionCoeff b` on the single-part partition `Nat.Partition.indiscrete N`
for `2 ≤ N` and `1 ≤ b ≤ N - 1`. -/
theorem partitionCoeff_one_part {N : ℕ} (b : ℕ) (hN : 2 ≤ N) (hb1 : 1 ≤ b) (hb2 : b ≤ N - 1) :
    partitionCoeff b (Nat.Partition.indiscrete N) =
      (-1 : ℚ) ^ (N + 1) * (N.choose b : ℚ) / N := by
  have hparts : (Nat.Partition.indiscrete N).parts = {N} :=
    Nat.Partition.indiscrete_parts (by omega)
  have hcard : (Nat.Partition.indiscrete N).parts.card = 1 := by
    rw [hparts, Multiset.card_singleton]
  have hfin : (Nat.Partition.indiscrete N).parts.toFinset = {N} := by
    rw [hparts, Multiset.toFinset_singleton]
  have hcnt : (Nat.Partition.indiscrete N).parts.count N = 1 := by
    rw [hparts, Multiset.count_singleton_self]
  have hbinom : partBinomCoeff b (Nat.Partition.indiscrete N) = N.choose b := by
    rw [← Int.natCast_inj, intCast_partBinomCoeff, hfin, Finset.prod_singleton, hcnt, pow_one,
      symmetricDiffPoly_eq_sum hN, MvPolynomial.coeff_sum]
    have hcoeff_term : ∀ l ∈ Finset.Icc 1 (N - 1),
        (MvPolynomial.C (N.choose l : ℤ) * MvPolynomial.X (0 : Fin 2) ^ (N - l) *
            MvPolynomial.X 1 ^ l).coeff (Finsupp.single 0 (N - b) + Finsupp.single 1 b) =
          if l = b then (N.choose l : ℤ) else 0 := fun l _ ↦ by
      rw [fin_two_term_eq_monomial, MvPolynomial.coeff_monomial]
      simp only [fin_two_finsupp_eq_iff]
      by_cases hl : l = b
      · subst hl; simp
      · simp [hl]
    rw [Finset.sum_congr rfl hcoeff_term, Finset.sum_ite_eq']
    simp [Finset.mem_Icc, hb1, hb2]
  rw [partitionCoeff_def, hcard, hfin, Finset.prod_singleton, hcnt, hbinom]
  simp only [Nat.factorial_one, pow_one, Nat.cast_one, one_mul]
  rw [div_eq_mul_inv]

private lemma coeff_two_symmetricDiffPoly_mul (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (symmetricDiffPoly p * symmetricDiffPoly q).coeff
      (Finsupp.single 0 (p + q - 2) + Finsupp.single 1 2) = (p * q : ℤ) := by
  rw [symmetricDiffPoly_eq_sum hp, symmetricDiffPoly_eq_sum hq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have h1p : 1 ∈ Finset.Icc 1 (p - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h1q : 1 ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single 1]
    · have h11 : p - 1 + (q - 1) = p + q - 2 ∧ 1 + 1 = 2 := by omega
      rw [fin_two_term_mul_coeff]; simp [h11]
    · intro l₂ hl₂ _; rw [Finset.mem_Icc] at hl₂
      rw [fin_two_term_mul_coeff, ite_eq_right_iff]; rintro ⟨_, hl⟩; omega
    · intro h; exact absurd h1q h
  · intro l₁ hl₁ _; rw [Finset.mem_Icc] at hl₁
    refine Finset.sum_eq_zero fun l₂ hl₂ ↦ ?_
    rw [Finset.mem_Icc] at hl₂
    rw [fin_two_term_mul_coeff, ite_eq_right_iff]; rintro ⟨_, hl⟩; omega
  · intro h; exact absurd h1p h

/-- Evaluation of `partitionCoeff 2` on a two-part partition `{p, q}` with distinct parts
`p ≠ q` and `p, q ≥ 2`. -/
theorem partitionCoeff_two_distinct_parts_two {N p q : ℕ} {X : Nat.Partition N}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : p ≠ q) (hparts : X.parts = {p, q}) :
    partitionCoeff 2 X = (-1 : ℚ) ^ N := by
  have hN : N = p + q := by
    rw [← X.parts_sum, hparts, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  have hcard : X.parts.card = 2 := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  have hfin : X.parts.toFinset = {p, q} := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton]
  have hcnt_p : X.parts.count p = 1 := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.count_cons_self, Multiset.count_singleton]
    simp [hpq]
  have hcnt_q : X.parts.count q = 1 := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.count_cons_of_ne hpq.symm,
      Multiset.count_singleton_self]
  have hbinom : partBinomCoeff 2 X = p * q := by
    rw [← Int.natCast_inj, intCast_partBinomCoeff, hfin, Finset.prod_pair hpq, hcnt_p, hcnt_q,
      pow_one, pow_one, hN]
    exact coeff_two_symmetricDiffPoly_mul p q hp hq
  rw [partitionCoeff_def, hcard, hfin, Finset.prod_pair hpq, hcnt_p, hcnt_q, hbinom]
  have hpow : (-1 : ℚ) ^ (N + 2) = (-1 : ℚ) ^ N := by rw [pow_add]; norm_num
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  rw [hpow]
  simp only [Nat.factorial_one, pow_one, Nat.cast_one, one_mul, Nat.cast_mul]
  field_simp

/-- Evaluation of `partitionCoeff 2` on a two-part partition `{n, n}` with `2 ≤ n`. -/
theorem partitionCoeff_two_equal_parts_two {N n : ℕ} {X : Nat.Partition N}
    (hn : 2 ≤ n) (hparts : X.parts = {n, n}) :
    partitionCoeff 2 X = 1 / 2 := by
  have hN : N = n + n := by
    rw [← X.parts_sum, hparts, Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]
  have hcard : X.parts.card = 2 := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton]
  have hfin : X.parts.toFinset = {n} := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
      Finset.insert_eq_of_mem (Finset.mem_singleton_self n)]
  have hcnt : X.parts.count n = 2 := by
    rw [hparts, Multiset.insert_eq_cons, Multiset.count_cons_self, Multiset.count_singleton_self]
  have hbinom : partBinomCoeff 2 X = n * n := by
    rw [← Int.natCast_inj, intCast_partBinomCoeff, hfin, Finset.prod_singleton, hcnt, sq, hN]
    exact coeff_two_symmetricDiffPoly_mul n n hn hn
  rw [partitionCoeff_def, hcard, hfin, Finset.prod_singleton, hcnt, hbinom, hN]
  have hpow : (-1 : ℚ) ^ (n + n + 2) = 1 := by
    rw [show n + n + 2 = 2 * (n + 1) by ring, pow_mul]; norm_num
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rw [hpow, one_mul]
  simp only [Nat.factorial_two, Nat.cast_ofNat, Nat.cast_mul]
  field_simp

end EvaluationHelpers

section TheoremEightCounterexamples

/-- Unrepaired partition-coefficient formula placing `∑ ℓ ∈ binomIndexSet` inside `∏ j` rather
than outside. -/
noncomputable def unrepairedInnerSumCoeff (b : ℕ) {N : ℕ} (X : Nat.Partition N) : ℚ :=
  let n := partSize X
  let k := partSizeMult X
  (-1 : ℚ) ^ (N + X.parts.card) *
    ∏ j : Fin X.parts.toFinset.card,
      ((k j).factorial * n j ^ k j : ℚ)⁻¹ *
        ∑ ℓ ∈ binomIndexSet n k b, ∏ i : Fin (k j), ((n j).choose (ℓ j i) : ℚ)

/-- Definitional unfolding of `unrepairedInnerSumCoeff`. -/
theorem unrepairedInnerSumCoeff_def (b : ℕ) {N : ℕ} (X : Nat.Partition N) :
    unrepairedInnerSumCoeff b X =
      (-1 : ℚ) ^ (N + X.parts.card) *
        ∏ j : Fin X.parts.toFinset.card,
          ((partSizeMult X j).factorial * partSize X j ^ partSizeMult X j : ℚ)⁻¹ *
            ∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) b,
              ∏ i : Fin (partSizeMult X j), ((partSize X j).choose (ℓ j i) : ℚ) :=
  rfl

/-- Unrepaired index set using the uniform bound `1 ≤ ℓ j i ≤ b - 1` instead of `n j - 1`. -/
def unrepairedThm8IndexSet {K : ℕ} (k : Fin K → ℕ) (b : ℕ) :
    Finset ((j : Fin K) → Fin (k j) → ℕ) :=
  (Fintype.piFinset fun j : Fin K ↦
    Fintype.piFinset fun _ : Fin (k j) ↦ Finset.Icc 1 (b - 1)).filter
    fun ℓ ↦ ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i = b

/-- Definitional unfolding of `unrepairedThm8IndexSet`. -/
theorem unrepairedThm8IndexSet_def {K : ℕ} (k : Fin K → ℕ) (b : ℕ) :
    unrepairedThm8IndexSet k b =
      (Fintype.piFinset fun j : Fin K ↦
        Fintype.piFinset fun _ : Fin (k j) ↦ Finset.Icc 1 (b - 1)).filter
        fun ℓ ↦ ∑ j : Fin K, ∑ i : Fin (k j), ℓ j i = b :=
  rfl

/-- Unrepaired formula using `unrepairedThm8IndexSet` (bound `1 ≤ ℓ ≤ b - 1`). -/
noncomputable def unrepairedBoundBSubOneCoeff (b : ℕ) {N : ℕ} (X : Nat.Partition N) : ℚ :=
  let n := partSize X
  let k := partSizeMult X
  (-1 : ℚ) ^ (N + X.parts.card) *
    (∏ j : Fin X.parts.toFinset.card, ((k j).factorial * n j ^ k j : ℚ)⁻¹) *
    ∑ ℓ ∈ unrepairedThm8IndexSet k b,
      ∏ j : Fin X.parts.toFinset.card, ∏ i : Fin (k j), ((n j).choose (ℓ j i) : ℚ)

/-- Definitional unfolding of `unrepairedBoundBSubOneCoeff`. -/
theorem unrepairedBoundBSubOneCoeff_def (b : ℕ) {N : ℕ} (X : Nat.Partition N) :
    unrepairedBoundBSubOneCoeff b X =
      (-1 : ℚ) ^ (N + X.parts.card) *
        (∏ j : Fin X.parts.toFinset.card,
          ((partSizeMult X j).factorial * partSize X j ^ partSizeMult X j : ℚ)⁻¹) *
        ∑ ℓ ∈ unrepairedThm8IndexSet (partSizeMult X) b,
          ∏ j : Fin X.parts.toFinset.card, ∏ i : Fin (partSizeMult X j),
            ((partSize X j).choose (ℓ j i) : ℚ) :=
  rfl

private lemma fin_sum_of_card_eq_one {M : Type*} [AddCommMonoid M] {k : ℕ} (hk : k = 1)
    (f : Fin k → M) : ∑ i : Fin k, f i = f ⟨0, hk ▸ Nat.zero_lt_one⟩ := by
  subst hk; exact Fin.sum_univ_one f

private lemma fin_prod_of_card_eq_one {M : Type*} [CommMonoid M] {k : ℕ} (hk : k = 1)
    (f : Fin k → M) : ∏ i : Fin k, f i = f ⟨0, hk ▸ Nat.zero_lt_one⟩ := by
  subst hk; exact Fin.prod_univ_one f

/-- Counterexample showing the inner-sum mistake disagrees with `partitionCoeff` at `N = 7`,
`b = 4`, `X = {3, 4}`: `partitionCoeff 4 X = -5 / 2`, whereas `unrepairedInnerSumCoeff 4 X = -5`. -/
theorem thm8_inner_sum_counterexample :
    ∃ (X : Nat.Partition 7),
      (∀ m ∈ X.parts, 2 ≤ m) ∧
      X.parts.card ≤ 4 ∧ 4 ≤ 7 - X.parts.card ∧ 7 - 4 ≤ 4 ∧
      partitionCoeff 4 X = -5 / 2 ∧
      unrepairedInnerSumCoeff 4 X = -5 ∧
      unrepairedInnerSumCoeff 4 X ≠ partitionCoeff 4 X := by
  let X : Nat.Partition 7 := ⟨{3, 4}, by simp, by decide⟩
  have hcard : X.parts.card = 2 := by decide
  have hfin : X.parts.toFinset = {3, 4} := by decide
  have hcnt3 : X.parts.count 3 = 1 := by decide
  have hcnt4 : X.parts.count 4 = 1 := by decide
  have hfin_card : X.parts.toFinset.card = 2 := by rw [hfin]; decide
  let j0 : Fin X.parts.toFinset.card := ⟨0, by omega⟩
  let j1 : Fin X.parts.toFinset.card := ⟨1, by omega⟩
  have hj_ne : j0 ≠ j1 := by simp [j0, j1, Fin.ext_iff]
  have hn_lt : partSize X j0 < partSize X j1 :=
    (X.parts.toFinset.orderEmbOfFin rfl).lt_iff_lt.mpr (by simp [j0, j1])
  have hmem0 : partSize X j0 ∈ ({3, 4} : Finset ℕ) :=
    hfin ▸ Multiset.mem_toFinset.mpr (partSize_mem j0)
  have hmem1 : partSize X j1 ∈ ({3, 4} : Finset ℕ) :=
    hfin ▸ Multiset.mem_toFinset.mpr (partSize_mem j1)
  have ⟨hn0, hn1⟩ : partSize X j0 = 3 ∧ partSize X j1 = 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem0 hmem1; omega
  have hk0 : partSizeMult X j0 = 1 := by rw [partSizeMult_def, hn0, hcnt3]
  have hk1 : partSizeMult X j1 = 1 := by rw [partSizeMult_def, hn1, hcnt4]
  have huniv : (Finset.univ : Finset (Fin X.parts.toFinset.card)) = {j0, j1} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
      Fin.ext_iff, j0, j1]; omega
  let pairs := (Finset.Icc 1 2 ×ˢ Finset.Icc 1 3).filter fun ab : ℕ × ℕ ↦ ab.1 + ab.2 = 4
  have hbij : ∀ (g : (ℕ × ℕ) → ℕ),
      (∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) 4,
        g (ℓ j0 ⟨0, hk0 ▸ Nat.zero_lt_one⟩, ℓ j1 ⟨0, hk1 ▸ Nat.zero_lt_one⟩)) =
        ∑ ab ∈ pairs, g ab := by
    intro g
    refine Finset.sum_bij
      (fun ℓ _ ↦ (ℓ j0 ⟨0, hk0 ▸ Nat.zero_lt_one⟩, ℓ j1 ⟨0, hk1 ▸ Nat.zero_lt_one⟩))
      (fun ℓ hℓ ↦ ?_) (fun ℓ₁ _ ℓ₂ _ heq ↦ ?_) (fun ab hab ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_binomIndexSet] at hℓ
      have h0 := hn0 ▸ hℓ.1 j0 ⟨0, hk0 ▸ Nat.zero_lt_one⟩
      have h1 := hn1 ▸ hℓ.1 j1 ⟨0, hk1 ▸ Nat.zero_lt_one⟩
      have hsum4 := hℓ.2
      rw [huniv, Finset.sum_pair hj_ne, fin_sum_of_card_eq_one hk0,
        fin_sum_of_card_eq_one hk1] at hsum4
      simp [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, h0, h1, hsum4]
    · ext j i
      rcases (by simp only [Fin.ext_iff, j0, j1]; omega : j = j0 ∨ j = j1) with rfl | rfl
      · rw [show i = ⟨0, hk0 ▸ Nat.zero_lt_one⟩ from Fin.ext (by have := i.2; omega)]
        exact congrArg Prod.fst heq
      · rw [show i = ⟨0, hk1 ▸ Nat.zero_lt_one⟩ from Fin.ext (by have := i.2; omega)]
        exact congrArg Prod.snd heq
    · simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hab
      refine ⟨fun j _ ↦ if j = j0 then ab.1 else ab.2, ?_, by simp [hj_ne.symm]⟩
      rw [mem_binomIndexSet]
      refine ⟨fun j i ↦ ?_, ?_⟩
      · split_ifs with h
        · subst h; rw [hn0]; exact hab.1.1
        · have hj : j = j1 := by simp only [Fin.ext_iff, j0, j1] at h ⊢; omega
          subst hj; rw [hn1]; exact hab.1.2
      · rw [huniv, Finset.sum_pair hj_ne, fin_sum_of_card_eq_one hk0,
          fin_sum_of_card_eq_one hk1]
        simp [hj_ne.symm, hab.2]
  have hpart_val : partitionCoeff 4 X = -5 / 2 := by
    have hbinom : partBinomCoeff 4 X = 30 := by
      rw [partBinomCoeff_eq_binomIndexSum]
      have hterm : ∀ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) 4,
          (∏ j, ∏ i : Fin (partSizeMult X j), (partSize X j).choose (ℓ j i)) =
            (3 : ℕ).choose (ℓ j0 ⟨0, hk0 ▸ Nat.zero_lt_one⟩) *
              (4 : ℕ).choose (ℓ j1 ⟨0, hk1 ▸ Nat.zero_lt_one⟩) := fun ℓ _ ↦ by
        rw [huniv, Finset.prod_pair hj_ne, fin_prod_of_card_eq_one hk0,
          fin_prod_of_card_eq_one hk1, hn0, hn1]
      rw [Finset.sum_congr rfl hterm,
        hbij (fun ab : ℕ × ℕ ↦ (3 : ℕ).choose ab.1 * (4 : ℕ).choose ab.2)]
      decide
    rw [partitionCoeff_def, hcard, hfin, Finset.prod_pair (by decide), hcnt3, hcnt4, hbinom]
    norm_num
  have hunrep_val : unrepairedInnerSumCoeff 4 X = -5 := by
    have hsum0 : (∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) 4,
        ∏ i : Fin (partSizeMult X j0), ((partSize X j0).choose (ℓ j0 i) : ℚ)) = 6 := by
      have hnat : (∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) 4,
          (3 : ℕ).choose (ℓ j0 ⟨0, hk0 ▸ Nat.zero_lt_one⟩)) = 6 := by
        rw [hbij (fun ab : ℕ × ℕ ↦ (3 : ℕ).choose ab.1)]; decide
      rw [Finset.sum_congr rfl fun ℓ _ ↦ by rw [fin_prod_of_card_eq_one hk0, hn0],
        ← Nat.cast_sum, hnat]; norm_num
    have hsum1 : (∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) 4,
        ∏ i : Fin (partSizeMult X j1), ((partSize X j1).choose (ℓ j1 i) : ℚ)) = 10 := by
      have hnat : (∑ ℓ ∈ binomIndexSet (partSize X) (partSizeMult X) 4,
          (4 : ℕ).choose (ℓ j1 ⟨0, hk1 ▸ Nat.zero_lt_one⟩)) = 10 := by
        rw [hbij (fun ab : ℕ × ℕ ↦ (4 : ℕ).choose ab.2)]; decide
      rw [Finset.sum_congr rfl fun ℓ _ ↦ by rw [fin_prod_of_card_eq_one hk1, hn1],
        ← Nat.cast_sum, hnat]; norm_num
    rw [unrepairedInnerSumCoeff_def, hcard, huniv, Finset.prod_pair hj_ne, hsum0, hsum1,
      hk0, hk1, hn0, hn1]
    norm_num
  exact ⟨X, by simp [X], by decide, by decide, by decide, hpart_val, hunrep_val,
    by rw [hpart_val, hunrep_val]; norm_num⟩

/-- Counterexample showing the `1 ≤ ℓ ≤ b - 1` index bound disagrees with `partitionCoeff`
at `b = 1`, `N = 3`, `X = Nat.Partition.indiscrete 3`: `partitionCoeff 1 X = 1`, whereas
`unrepairedBoundBSubOneCoeff 1 X = 0`. -/
theorem thm8_bound_b_sub_one_counterexample :
    let X : Nat.Partition 3 := Nat.Partition.indiscrete 3
    (∀ m ∈ X.parts, 2 ≤ m) ∧
      X.parts.card ≤ 1 ∧ 1 ≤ 3 - X.parts.card ∧
      partitionCoeff 1 X = 1 ∧
      unrepairedBoundBSubOneCoeff 1 X = 0 ∧
      unrepairedBoundBSubOneCoeff 1 X ≠ partitionCoeff 1 X := by
  intro X
  have hparts : X.parts = {3} := Nat.Partition.indiscrete_parts (by decide)
  have hpart : partitionCoeff 1 X = 1 := by
    rw [show X = Nat.Partition.indiscrete 3 from rfl,
      partitionCoeff_one_part 1 (by decide) (by decide) (by decide)]
    norm_num
  have hunrep : unrepairedBoundBSubOneCoeff 1 X = 0 := by
    rw [unrepairedBoundBSubOneCoeff_def]
    have hempty : unrepairedThm8IndexSet (partSizeMult X) 1 = ∅ := by
      have hcard : X.parts.toFinset.card = 1 := by simp [hparts]
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      rw [unrepairedThm8IndexSet_def, Finset.mem_filter, Fintype.mem_piFinset] at hℓ
      have j0 : Fin X.parts.toFinset.card := ⟨0, by omega⟩
      have hmem := Fintype.mem_piFinset.mp (hℓ.1 j0) ⟨0, partSizeMult_pos j0⟩
      rw [Finset.mem_Icc] at hmem
      omega
    rw [hempty, Finset.sum_empty, mul_zero]
  refine ⟨fun m hm ↦ ?_, ?_, ?_, hpart, hunrep, by rw [hpart, hunrep]; norm_num⟩
  · rw [hparts, Multiset.mem_singleton] at hm; omega
  · rw [hparts, Multiset.card_singleton]
  · rw [hparts, Multiset.card_singleton]; decide

/-- Counterexample with nondegenerate $a = b = 2$, $1 \le b - 1$, and $\|X\| \le b \le N - \|X\|$
showing the `1 ≤ ℓ ≤ b - 1` index bound disagrees with `partitionCoeff` at $N = 4$, $b = 2$,
$X = \mathrm{indiscrete}\,4$: `partitionCoeff 2 X = -3 / 2`, whereas
`unrepairedBoundBSubOneCoeff 2 X = 0`. -/
theorem thm8_bound_b_sub_one_counterexample_le :
    let X : Nat.Partition 4 := Nat.Partition.indiscrete 4
    (∀ m ∈ X.parts, 2 ≤ m) ∧
      X.parts.card ≤ 2 ∧ 2 ≤ 4 - X.parts.card ∧ 4 - 2 ≤ 2 ∧ 1 ≤ 2 - 1 ∧
      partitionCoeff 2 X = -3 / 2 ∧
      unrepairedBoundBSubOneCoeff 2 X = 0 ∧
      unrepairedBoundBSubOneCoeff 2 X ≠ partitionCoeff 2 X := by
  intro X
  have hparts : X.parts = {4} := Nat.Partition.indiscrete_parts (by decide)
  have hpart : partitionCoeff 2 X = -3 / 2 := by
    rw [show X = Nat.Partition.indiscrete 4 from rfl,
      partitionCoeff_one_part 2 (by decide) (by decide) (by decide),
      show Nat.choose 4 2 = 6 by decide]
    norm_num
  have hunrep : unrepairedBoundBSubOneCoeff 2 X = 0 := by
    rw [unrepairedBoundBSubOneCoeff_def]
    have hempty : unrepairedThm8IndexSet (partSizeMult X) 2 = ∅ := by
      have hcard : X.parts.toFinset.card = 1 := by simp [hparts]
      have hsum_mult : ∑ j : Fin X.parts.toFinset.card, partSizeMult X j = 1 := by
        rw [sum_partSizeMult, hparts, Multiset.card_singleton]
      let j0 : Fin X.parts.toFinset.card := ⟨0, hcard ▸ Nat.zero_lt_one⟩
      have hk0 : partSizeMult X j0 = 1 := by
        simpa [fin_sum_of_card_eq_one hcard, j0] using hsum_mult
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ℓ hℓ
      rw [unrepairedThm8IndexSet_def, Finset.mem_filter, Fintype.mem_piFinset] at hℓ
      have hmem := Fintype.mem_piFinset.mp (hℓ.1 j0) ⟨0, hk0 ▸ Nat.zero_lt_one⟩
      rw [Finset.mem_Icc] at hmem
      have hsum2 := hℓ.2
      rw [fin_sum_of_card_eq_one hcard] at hsum2
      dsimp only [j0] at hmem hk0 ⊢
      rw [fin_sum_of_card_eq_one hk0] at hsum2
      omega
    rw [hempty, Finset.sum_empty, mul_zero]
  refine ⟨fun m hm ↦ ?_, ?_, ?_, by decide, by decide, hpart, hunrep,
    by rw [hpart, hunrep]; norm_num⟩
  · rw [hparts, Multiset.mem_singleton] at hm; omega
  · rw [hparts, Multiset.card_singleton]; decide
  · rw [hparts, Multiset.card_singleton]; decide

end TheoremEightCounterexamples

end Papers.arxiv_2101_03421
