module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael Fuchs, Hexuan Liu, Guan-Ru Yu,
"A Short Note on the Exact Counting of Tree-Child Networks", arXiv:2110.03842 (v1),
https://arxiv.org/abs/2110.03842. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Probability.GeneratingFunction.HarperDarroch

/-!
# Generating Polynomials of One-Component Tree-Child Networks

This module defines and analyzes the reticulation-count generating polynomial
$$P_n(X) = \sum_{k=0}^{n-1} \frac{n!}{(n-k)!} \binom{n-1}{k} X^k \in \mathbb{R}[X]$$
associated with one-component tree-child networks with $n$ leaves (after factoring out the
$k$-independent phylogenetic tree factor $(2n-3)!!$).

We establish its coefficient formulas and positivity, prove its exact identification with the
reciprocal generalized Laguerre polynomial $L_{n-1}^{(1)}$ of parameter $\alpha = 1$, deduce that
$P_n(X)$ splits into linear factors over $\mathbb{R}$, derive the exact polynomial mean and
variance formulas via the generalized Laguerre differential equation and three-term recurrence at
$X = -1$, and prove the quantitative lower bound $\sigma^2(P_n) \ge \sqrt{n} / 27$ for all
$n \ge 2$, establishing that $\sigma^2(P_n) \to \infty$ as $n \to \infty$.

## Main declarations

* `otcGenPoly`, `otcGenPoly_def`: the generating polynomial
  $P_n(X) = \sum_{k < n} (n)_k \binom{n-1}{k} X^k \in \mathbb{R}[X]$.
* `coeff_otcGenPoly`, `coeff_otcGenPoly_nonneg`, `coeff_zero_otcGenPoly`,
  `eval_one_otcGenPoly_pos`: coefficient formulas, nonnegativity, unit constant term for
  $n \ge 1$, and strict positivity at $X = 1$.
* `coeff_otcGenPoly_eq_factorial_mul_coeff_genLaguerre`,
  `otcGenPoly_eq_genLaguerreReciprocalPoly`, `eval_otcGenPoly_eq_eval_genLaguerre`,
  `eval_one_otcGenPoly`: exact identities linking `otcGenPoly n` to
  `Polynomial.genLaguerre ℝ 1 (n - 1)` and `Polynomial.genLaguerreReciprocalPoly 1 (n - 1)`.
* `splits_otcGenPoly`, `splits_otcGenPoly_of_one_le`: real-rootedness (`Polynomial.Splits`) of
  `otcGenPoly n`.
* `div_mul_sqrt_le_polyVariance_otcGenPoly`, `tendsto_polyVariance_otcGenPoly`: explicit
  $\sqrt{n} / 27$ variance lower bound for $n \ge 2$ and divergence
  `ProbabilityTheory.polyVariance (otcGenPoly n) → ∞` as $n \to \infty$.
* `otcGenPoly_one`, `otcGenPoly_two`, `polyMean_otcGenPoly_two`,
  `polyVariance_otcGenPoly_two`: concrete evaluations at $n = 1$ and $n = 2$.

## Source correspondence

* `bij-OTCs.tex` (Section 3, lines 218--235):
  - Corollary on exact counting of $\mathcal{OTC}_{n,k}$ (lines 218--223): `otcGenPoly`,
    `coeff_otcGenPoly`.
  - Central limit theorem for the random reticulation count $R_n$ via Harper's real-root method
    and unbounded variance growth (lines 228--235): `otcGenPoly_eq_genLaguerreReciprocalPoly`,
    `splits_otcGenPoly`, `div_mul_sqrt_le_polyVariance_otcGenPoly`,
    `tendsto_polyVariance_otcGenPoly`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_03842

open Finset Filter Polynomial ProbabilityTheory
open scoped Nat Topology

/-! ### Section 1: Generating Polynomial Definition, Coefficients, and Positivity -/

/-- The reticulation-count generating polynomial
$$P_n(X) = \sum_{k=0}^{n-1} \frac{n!}{(n-k)!} \binom{n-1}{k} X^k \in \mathbb{R}[X]$$
for one-component tree-child networks on $n$ leaves, after factoring out the $k$-independent
double-factorial factor $(2n - 3)!!$. -/
noncomputable def otcGenPoly (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range n, C ((n.descFactorial k * (n - 1).choose k : ℕ) : ℝ) * X ^ k

/-- Unfolding formula for `otcGenPoly`. -/
theorem otcGenPoly_def (n : ℕ) :
    otcGenPoly n =
      ∑ k ∈ range n, C ((n.descFactorial k * (n - 1).choose k : ℕ) : ℝ) * X ^ k :=
  rfl

/-- At $n = 0$, `otcGenPoly 0` is the zero polynomial. -/
@[simp, grind =]
theorem otcGenPoly_zero : otcGenPoly 0 = 0 := by
  simp [otcGenPoly_def]

/-- Closed-form $X^k$-coefficient of `otcGenPoly n`. -/
@[simp, grind =]
theorem coeff_otcGenPoly (n k : ℕ) :
    (otcGenPoly n).coeff k =
      if k < n then ((n.descFactorial k * (n - 1).choose k : ℕ) : ℝ) else 0 := by
  rw [otcGenPoly_def, finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [ite_eq_left hk, sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk.symm]
    · intro hnot
      exact absurd (mem_range.mpr hk) hnot
  · rw [ite_eq_right hk]
    refine sum_eq_zero fun j hj ↦ ?_
    have hkj : k ≠ j := by
      have := mem_range.mp hj
      omega
    simp [hkj]

/-- Every coefficient of `otcGenPoly n` is nonnegative. -/
theorem coeff_otcGenPoly_nonneg (n k : ℕ) : 0 ≤ (otcGenPoly n).coeff k := by
  rw [coeff_otcGenPoly]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

/-- For $1 \le n$, the constant term of `otcGenPoly n` is $1$. -/
theorem coeff_zero_otcGenPoly {n : ℕ} (hn : 1 ≤ n) : (otcGenPoly n).coeff 0 = 1 := by
  have hpos : 0 < n := hn
  rw [coeff_otcGenPoly, ite_eq_left hpos]
  simp

/-- For $1 \le n$, `otcGenPoly n` evaluates strictly positively at $X = 1$. -/
theorem eval_one_otcGenPoly_pos {n : ℕ} (hn : 1 ≤ n) : 0 < (otcGenPoly n).eval 1 := by
  rw [otcGenPoly_def, eval_finsetSum]
  refine sum_pos' (fun k _ ↦ ?_) ⟨0, mem_range.mpr hn, ?_⟩
  · simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
    exact Nat.cast_nonneg _
  · simp

/-! ### Section 2: Generalized Laguerre Identification and Real-Rootedness -/

private lemma ascPochhammer_eval_two (i : ℕ) :
    (ascPochhammer ℝ i).eval (1 + 1) = ((i + 1)! : ℝ) := by
  induction i with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_right, eval_mul, eval_add, eval_X, eval_natCast, ih,
      Nat.factorial_succ (j + 1)]
    push_cast
    ring

private lemma descFactorial_succ_mul_choose_mul_factorial_sub (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    (m + 1).descFactorial k * m.choose k * (m - k)! = m ! * (m + 1).choose k := by
  have h1 : (m + 1).descFactorial k = k ! * (m + 1).choose k :=
    Nat.descFactorial_eq_factorial_mul_choose (m + 1) k
  have h2 : m.choose k * k ! * (m - k)! = m ! :=
    Nat.choose_mul_factorial_mul_factorial hk
  calc (m + 1).descFactorial k * m.choose k * (m - k)!
      = (m.choose k * k ! * (m - k)!) * (m + 1).choose k := by rw [h1]; ring
    _ = m ! * (m + 1).choose k := by rw [h2]

private lemma coeff_otcGenPoly_succ_eq_genLaguerre (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    (otcGenPoly (m + 1)).coeff k =
      (m ! : ℝ) * ((-1 : ℝ) ^ (m - k) * (genLaguerre ℝ 1 m).coeff (m - k)) := by
  have hk_lt : k < m + 1 := Nat.lt_succ_of_le hk
  have hsub_le : m - k ≤ m := Nat.sub_le m k
  have hsub_sub : m - (m - k) = k := Nat.sub_sub_self hk
  have harg : (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  have hfac_ne : ((m - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnat : (((m + 1).descFactorial k * m.choose k : ℕ) : ℝ) * ((m - k)! : ℝ) =
      (m ! : ℝ) * ((m + 1).choose k : ℝ) := by
    exact_mod_cast descFactorial_succ_mul_choose_mul_factorial_sub m hk
  have hpow : (-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ (m - k) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [coeff_otcGenPoly, ite_eq_left hk_lt, Nat.add_sub_cancel, coeff_genLaguerre_of_le ℝ 1 hsub_le,
    hsub_sub, harg, Ring.choose_natCast]
  field_simp [hfac_ne]
  calc (((m + 1).descFactorial k * m.choose k : ℕ) : ℝ) * ((m - k)! : ℝ)
      = (m ! : ℝ) * ((m + 1).choose k : ℝ) := hnat
    _ = (m ! : ℝ) * (((-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ (m - k)) *
          ((m + 1).choose k : ℝ)) := by rw [hpow, one_mul]
    _ = (m ! : ℝ) * ((-1 : ℝ) ^ (m - k)) ^ 2 * ((m + 1).choose k : ℝ) := by ring

/-- For $k < n$, the $X^k$-coefficient of `otcGenPoly n` equals
$(n - 1)! (-1)^{n - 1 - k}$ times the $X^{n - 1 - k}$-coefficient of the generalized Laguerre
polynomial $L_{n - 1}^{(1)}(X)$. -/
theorem coeff_otcGenPoly_eq_factorial_mul_coeff_genLaguerre {n k : ℕ} (hk : k < n) :
    (otcGenPoly n).coeff k =
      ((n - 1)! : ℝ) *
        ((-1 : ℝ) ^ (n - 1 - k) * (genLaguerre ℝ 1 (n - 1)).coeff (n - 1 - k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  simpa using coeff_otcGenPoly_succ_eq_genLaguerre m (Nat.lt_succ_iff.mp hk)

private lemma factorial_mul_genLaguerreReciprocalCoeff_one (m : ℕ) {k : ℕ} (hk : k ≤ m) :
    (((m + 1)! : ℝ) * genLaguerreReciprocalCoeff 1 m (m - k)) =
      (((m + 1).descFactorial k * m.choose k : ℕ) : ℝ) := by
  rw [genLaguerreReciprocalCoeff_def, ascPochhammer_eval_two, Nat.choose_symm hk]
  have hsub : m - k + 1 = m + 1 - k := by omega
  have hfac_ne : ((m + 1 - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdesc : ((m + 1 - k)! * (m + 1).descFactorial k : ℕ) = (m + 1)! :=
    Nat.factorial_mul_descFactorial (Nat.le_succ_of_le hk)
  have hdesc_cast : ((m + 1 - k)! : ℝ) * ((m + 1).descFactorial k : ℝ) = ((m + 1)! : ℝ) := by
    exact_mod_cast hdesc
  rw [hsub]
  field_simp [hfac_ne]
  push_cast
  linear_combination -(m.choose k : ℝ) * hdesc_cast

/-- For $1 \le n$, `otcGenPoly n` equals $(-1)^{n-1} n!$ times the monic reciprocal generalized
Laguerre polynomial `Polynomial.genLaguerreReciprocalPoly 1 (n - 1)` evaluated at $-X$. -/
theorem otcGenPoly_eq_genLaguerreReciprocalPoly {n : ℕ} (hn : 1 ≤ n) :
    otcGenPoly n =
      C ((-1 : ℝ) ^ (n - 1) * (n ! : ℝ)) *
        (genLaguerreReciprocalPoly 1 (n - 1)).comp (-X) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel]
  rw [genLaguerreReciprocalPoly_def, Polynomial.sum_comp, mul_sum, ← sum_range_reflect]
  rw [otcGenPoly_def]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub2 : m - (m - k) = k := Nat.sub_sub_self hkm
  simp only [hsub2, mul_comp, C_comp, X_pow_comp]
  have hnegX : (-X : ℝ[X]) ^ k = C ((-1 : ℝ) ^ k) * X ^ k := by
    rw [show (-X : ℝ[X]) = C (-1 : ℝ) * X by simp, mul_pow, ← C_pow]
  rw [hnegX, ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul]
  congr 2
  have hpow : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ k = 1 := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hkm, ← pow_add, ← two_mul, pow_mul,
      neg_one_sq, one_pow]
  exact (calc (-1 : ℝ) ^ m * ((m + 1)! : ℝ) *
        ((-1 : ℝ) ^ (m - k) * genLaguerreReciprocalCoeff 1 m (m - k)) * (-1 : ℝ) ^ k
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - k) * (-1 : ℝ) ^ k) *
          (((m + 1)! : ℝ) * genLaguerreReciprocalCoeff 1 m (m - k)) := by ring
    _ = (((m + 1).descFactorial k * m.choose k : ℕ) : ℝ) := by
        rw [hpow, one_mul, factorial_mul_genLaguerreReciprocalCoeff_one m hkm]).symm

/-- Pointwise evaluation identity linking `otcGenPoly n` to `Polynomial.genLaguerre ℝ 1 (n - 1)`:
for $1 \le n$ and $x \ne 0$,
$$P_n(x) = (n - 1)! \, x^{n - 1} L_{n - 1}^{(1)}(-x^{-1}).$$ -/
theorem eval_otcGenPoly_eq_eval_genLaguerre {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≠ 0) :
    (otcGenPoly n).eval x =
      ((n - 1)! : ℝ) * x ^ (n - 1) * (genLaguerre ℝ 1 (n - 1)).eval (-x⁻¹) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  simp only [Nat.add_sub_cancel]
  have hlag : (genLaguerre ℝ 1 m).eval (-x⁻¹) =
      ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ (m - k) * Ring.choose (1 + (m : ℝ)) (m - (m - k)) / ((m - k)! : ℝ) *
          (-x⁻¹) ^ (m - k) := by
    rw [genLaguerre_def, eval_finsetSum, ← sum_range_reflect]
    refine sum_congr rfl fun k hk ↦ ?_
    have hsub : m + 1 - 1 - k = m - k := by omega
    simp only [hsub, eval_mul, eval_C, eval_pow, eval_X]
  rw [hlag, mul_sum, otcGenPoly_def, eval_finsetSum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hcoeff := coeff_otcGenPoly_succ_eq_genLaguerre m hkm
  rw [coeff_otcGenPoly, ite_eq_left (Nat.lt_succ_of_le hkm),
    coeff_genLaguerre_of_le ℝ 1 (Nat.sub_le m k)] at hcoeff
  rw [hcoeff]
  have hneg_inv : (-x⁻¹) ^ (m - k) = (-1 : ℝ) ^ (m - k) * (x ^ (m - k))⁻¹ := by
    rw [neg_eq_neg_one_mul, mul_pow, inv_pow]
  have hx_pow : x ^ m * (x ^ (m - k))⁻¹ = x ^ k := by
    rw [← pow_sub₀ x hx (Nat.sub_le m k), Nat.sub_sub_self hkm]
  rw [hneg_inv]
  calc (m ! : ℝ) * ((-1 : ℝ) ^ (m - k) *
        ((-1 : ℝ) ^ (m - k) * Ring.choose (1 + (m : ℝ)) (m - (m - k)) / ((m - k)! : ℝ))) * x ^ k
      = (m ! : ℝ) * ((-1 : ℝ) ^ (m - k) *
          ((-1 : ℝ) ^ (m - k) * Ring.choose (1 + (m : ℝ)) (m - (m - k)) / ((m - k)! : ℝ))) *
          (x ^ m * (x ^ (m - k))⁻¹) := by rw [hx_pow]
    _ = (m ! : ℝ) * x ^ m *
          ((-1 : ℝ) ^ (m - k) * Ring.choose (1 + (m : ℝ)) (m - (m - k)) / ((m - k)! : ℝ) *
            ((-1 : ℝ) ^ (m - k) * (x ^ (m - k))⁻¹)) := by ring

/-- At $X = 1$, `otcGenPoly n` evaluates to $(n - 1)! \, L_{n - 1}^{(1)}(-1)$ for all $1 \le n$. -/
theorem eval_one_otcGenPoly {n : ℕ} (hn : 1 ≤ n) :
    (otcGenPoly n).eval 1 = ((n - 1)! : ℝ) * (genLaguerre ℝ 1 (n - 1)).eval (-1) := by
  simpa using eval_otcGenPoly_eq_eval_genLaguerre hn one_ne_zero

private lemma list_prod_X_sub_C_comp_neg_X (L : List ℝ) :
    ((L.map fun r : ℝ ↦ X - C r).prod).comp (-X) =
      C ((-1 : ℝ) ^ L.length) * (L.map fun r : ℝ ↦ X - C (-r)).prod := by
  induction L with
  | nil => simp
  | cons r L ih =>
    rw [List.map_cons, List.prod_cons, mul_comp, ih, List.length_cons, List.map_cons,
      List.prod_cons, pow_succ', C_mul]
    have hlin : (X - C r).comp (-X) = C (-1 : ℝ) * (X - C (-r)) := by
      simp only [sub_comp, X_comp, C_comp, map_neg, map_one]
      ring
    rw [hlin]
    ring

private lemma splits_list_prod_X_sub_C_neg (L : List ℝ) :
    ((L.map fun r : ℝ ↦ X - C (-r)).prod).Splits := by
  induction L with
  | nil =>
    simp
  | cons r L ih =>
    rw [List.map_cons, List.prod_cons]
    exact Splits.mul (Splits.X_sub_C (-r)) ih

private lemma splits_comp_neg_X {P : ℝ[X]} (hP : P.Splits) : (P.comp (-X)).Splits := by
  by_cases hP0 : P = 0
  · simp [hP0]
  · let L : List ℝ := P.roots.toList
    have hroots : P.roots = (L : Multiset ℝ) := (Multiset.coe_toList P.roots).symm
    have hP_eq : P = C P.leadingCoeff * (L.map fun r : ℝ ↦ X - C r).prod := by
      conv_lhs => rw [hP.eq_prod_roots]
      rw [hroots, Multiset.map_coe, Multiset.prod_coe]
    have hdecomp : P.comp (-X) =
        C (P.leadingCoeff * (-1 : ℝ) ^ L.length) *
          (L.map fun r : ℝ ↦ X - C (-r)).prod := by
      conv_lhs => rw [hP_eq]
      rw [mul_comp, C_comp, list_prod_X_sub_C_comp_neg_X, ← mul_assoc, ← C_mul]
    rw [hdecomp]
    exact Splits.mul (Splits.C _) (splits_list_prod_X_sub_C_neg L)

/-- For $1 \le n$, the generating polynomial `otcGenPoly n` splits into linear factors over
$\mathbb{R}$. -/
theorem splits_otcGenPoly_of_one_le {n : ℕ} (hn : 1 ≤ n) : (otcGenPoly n).Splits := by
  rw [otcGenPoly_eq_genLaguerreReciprocalPoly hn]
  exact Splits.mul (Splits.C _)
    (splits_comp_neg_X (splits_genLaguerreReciprocalPoly (by norm_num : (-1 : ℝ) < 1) (n - 1)))

/-- For every $n \in \mathbb{N}$, the generating polynomial `otcGenPoly n` splits over
$\mathbb{R}$. -/
theorem splits_otcGenPoly (n : ℕ) : (otcGenPoly n).Splits := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · exact splits_otcGenPoly_of_one_le (Nat.one_le_iff_ne_zero.mpr hn0)

/-! ### Section 3: Exact Variance Formula via Laguerre Differential Equation and Recurrence -/

section VarianceGrowth

private lemma coeff_X_mul_derivative (Q : ℝ[X]) (j : ℕ) :
    (X * Q.derivative).coeff j = (j : ℝ) * Q.coeff j := by
  cases j with
  | zero => simp
  | succ i =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

private lemma coeff_X_sq_mul_derivative_two (Q : ℝ[X]) (j : ℕ) :
    (X ^ 2 * Q.derivative.derivative).coeff j = (j : ℝ) * ((j : ℝ) - 1) * Q.coeff j := by
  have hpoly : X ^ 2 * Q.derivative.derivative =
      X * (X * Q.derivative).derivative - X * Q.derivative := by
    rw [derivative_mul, derivative_X]
    ring
  rw [hpoly, coeff_sub, coeff_X_mul_derivative, coeff_X_mul_derivative]
  ring

private lemma eval_eq_sum_range_of_coeff_eq_zero (Q : ℝ[X]) (N : ℕ)
    (hQ : ∀ k, N ≤ k → Q.coeff k = 0) (x : ℝ) :
    Q.eval x = ∑ i ∈ range N, Q.coeff i * x ^ i := by
  rw [eval_eq_sum_range' (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right N (Q.natDegree + 1)))]
  refine (sum_subset (range_mono (le_max_left N _)) ?_).symm
  intro i _ hi
  rw [hQ i (not_lt.mp (mt mem_range.mpr hi)), zero_mul]

private lemma mul_eval_derivative_eq_sum_range (Q : ℝ[X]) (N : ℕ)
    (hQ : ∀ k, N ≤ k → Q.coeff k = 0) (x : ℝ) :
    x * Q.derivative.eval x = ∑ i ∈ range N, (i : ℝ) * Q.coeff i * x ^ i := by
  have h1 : x * Q.derivative.eval x = (X * Q.derivative).eval x := by simp
  rw [h1, eval_eq_sum_range_of_coeff_eq_zero (X * Q.derivative) N]
  · refine sum_congr rfl fun i _ ↦ by rw [coeff_X_mul_derivative]
  · intro k hk
    rw [coeff_X_mul_derivative, hQ k hk, mul_zero]

private lemma sq_mul_eval_derivative_two_eq_sum_range (Q : ℝ[X]) (N : ℕ)
    (hQ : ∀ k, N ≤ k → Q.coeff k = 0) (x : ℝ) :
    x ^ 2 * Q.derivative.derivative.eval x =
      ∑ i ∈ range N, (i : ℝ) * ((i : ℝ) - 1) * Q.coeff i * x ^ i := by
  have h1 : x ^ 2 * Q.derivative.derivative.eval x = (X ^ 2 * Q.derivative.derivative).eval x := by
    simp
  rw [h1, eval_eq_sum_range_of_coeff_eq_zero (X ^ 2 * Q.derivative.derivative) N]
  · refine sum_congr rfl fun i _ ↦ by rw [coeff_X_sq_mul_derivative_two]
  · intro k hk
    rw [coeff_X_sq_mul_derivative_two, hQ k hk, mul_zero]

private noncomputable def lagVal (m : ℕ) : ℝ :=
  (genLaguerre ℝ 1 m).eval (-1)

private noncomputable def lagDerivVal (m : ℕ) : ℝ :=
  (genLaguerre ℝ 1 m).derivative.eval (-1)

private noncomputable def lagDerivTwoVal (m : ℕ) : ℝ :=
  (genLaguerre ℝ 1 m).derivative.derivative.eval (-1)

private noncomputable def lagRatio (m : ℕ) : ℝ :=
  lagDerivVal m / lagVal m

private lemma eval_one_otcGenPoly_succ (m : ℕ) :
    (otcGenPoly (m + 1)).eval 1 = (m ! : ℝ) * lagVal m := by
  simpa [lagVal] using eval_one_otcGenPoly (Nat.succ_le_succ m.zero_le)

private lemma lagVal_pos (m : ℕ) : 0 < lagVal m := by
  have h1 : 0 < (otcGenPoly (m + 1)).eval 1 :=
    eval_one_otcGenPoly_pos (Nat.succ_le_succ m.zero_le)
  rw [eval_one_otcGenPoly_succ] at h1
  exact pos_of_mul_pos_right h1 (Nat.cast_nonneg _)

private lemma coeff_otcGenPoly_eq_zero_of_le (m : ℕ) {k : ℕ} (hk : m + 1 ≤ k) :
    (otcGenPoly (m + 1)).coeff k = 0 := by
  rw [coeff_otcGenPoly, ite_eq_right (not_lt.mpr hk)]

private lemma coeff_genLaguerre_one_eq_zero_of_le (m : ℕ) {k : ℕ} (hk : m + 1 ≤ k) :
    (genLaguerre ℝ 1 m).coeff k = 0 :=
  coeff_genLaguerre_of_lt ℝ 1 (Nat.lt_of_succ_le hk)

private lemma eval_one_derivative_otcGenPoly_succ (m : ℕ) :
    (otcGenPoly (m + 1)).derivative.eval 1 =
      (m ! : ℝ) * ((m : ℝ) * lagVal m + lagDerivVal m) := by
  have hP := mul_eval_derivative_eq_sum_range (otcGenPoly (m + 1)) (m + 1)
    (fun k hk ↦ coeff_otcGenPoly_eq_zero_of_le m hk) 1
  have hL0 := eval_eq_sum_range_of_coeff_eq_zero (genLaguerre ℝ 1 m) (m + 1)
    (fun k hk ↦ coeff_genLaguerre_one_eq_zero_of_le m hk) (-1)
  have hL1 := mul_eval_derivative_eq_sum_range (genLaguerre ℝ 1 m) (m + 1)
    (fun k hk ↦ coeff_genLaguerre_one_eq_zero_of_le m hk) (-1)
  rw [one_mul] at hP
  rw [hP, ← sum_range_reflect]
  have hsum :
      ∑ j ∈ range (m + 1),
          ((m + 1 - 1 - j : ℕ) : ℝ) * (otcGenPoly (m + 1)).coeff (m + 1 - 1 - j) *
            1 ^ (m + 1 - 1 - j) =
        ∑ j ∈ range (m + 1),
          ((m ! : ℝ) * (m : ℝ) * ((genLaguerre ℝ 1 m).coeff j * (-1 : ℝ) ^ j) -
            (m ! : ℝ) * ((j : ℝ) * (genLaguerre ℝ 1 m).coeff j * (-1 : ℝ) ^ j)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsub1 : m + 1 - 1 - j = m - j := by omega
    have hsub2 : m - (m - j) = j := Nat.sub_sub_self hjm
    rw [hsub1, one_pow, mul_one, coeff_otcGenPoly_succ_eq_genLaguerre m (Nat.sub_le m j), hsub2,
      Nat.cast_sub hjm]
    ring
  rw [hsum, sum_sub_distrib, ← mul_sum, ← mul_sum, ← hL0, ← hL1]
  dsimp only [lagVal, lagDerivVal]
  ring

private lemma eval_one_derivative_two_otcGenPoly_succ (m : ℕ) :
    (otcGenPoly (m + 1)).derivative.derivative.eval 1 =
      (m ! : ℝ) *
        ((m : ℝ) * ((m : ℝ) - 1) * lagVal m + 2 * ((m : ℝ) - 1) * lagDerivVal m +
          lagDerivTwoVal m) := by
  have hP := sq_mul_eval_derivative_two_eq_sum_range (otcGenPoly (m + 1)) (m + 1)
    (fun k hk ↦ coeff_otcGenPoly_eq_zero_of_le m hk) 1
  have hL0 := eval_eq_sum_range_of_coeff_eq_zero (genLaguerre ℝ 1 m) (m + 1)
    (fun k hk ↦ coeff_genLaguerre_one_eq_zero_of_le m hk) (-1)
  have hL1 := mul_eval_derivative_eq_sum_range (genLaguerre ℝ 1 m) (m + 1)
    (fun k hk ↦ coeff_genLaguerre_one_eq_zero_of_le m hk) (-1)
  have hL2 := sq_mul_eval_derivative_two_eq_sum_range (genLaguerre ℝ 1 m) (m + 1)
    (fun k hk ↦ coeff_genLaguerre_one_eq_zero_of_le m hk) (-1)
  rw [one_pow, one_mul] at hP
  rw [neg_one_sq, one_mul] at hL2
  rw [hP, ← sum_range_reflect]
  have hsum :
      ∑ j ∈ range (m + 1),
          ((m + 1 - 1 - j : ℕ) : ℝ) * (((m + 1 - 1 - j : ℕ) : ℝ) - 1) *
            (otcGenPoly (m + 1)).coeff (m + 1 - 1 - j) * 1 ^ (m + 1 - 1 - j) =
        ∑ j ∈ range (m + 1),
          (((m ! : ℝ) * ((m : ℝ) * ((m : ℝ) - 1)) *
              ((genLaguerre ℝ 1 m).coeff j * (-1 : ℝ) ^ j) -
            (m ! : ℝ) * (2 * ((m : ℝ) - 1)) *
              ((j : ℝ) * (genLaguerre ℝ 1 m).coeff j * (-1 : ℝ) ^ j)) +
            (m ! : ℝ) *
              ((j : ℝ) * ((j : ℝ) - 1) * (genLaguerre ℝ 1 m).coeff j * (-1 : ℝ) ^ j)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsub1 : m + 1 - 1 - j = m - j := by omega
    have hsub2 : m - (m - j) = j := Nat.sub_sub_self hjm
    rw [hsub1, one_pow, mul_one, coeff_otcGenPoly_succ_eq_genLaguerre m (Nat.sub_le m j), hsub2,
      Nat.cast_sub hjm]
    ring
  rw [hsum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← hL0, ← hL1, ← hL2]
  dsimp only [lagVal, lagDerivVal, lagDerivTwoVal]
  ring

private lemma lagDerivTwoVal_eq (m : ℕ) :
    lagDerivTwoVal m = 3 * lagDerivVal m + (m : ℝ) * lagVal m := by
  have hode := congrArg (eval (-1)) (genLaguerre_ode ℝ 1 m)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at hode
  dsimp only [lagVal, lagDerivVal, lagDerivTwoVal]
  linarith

private lemma polyMean_otcGenPoly_succ (m : ℕ) :
    polyMean (otcGenPoly (m + 1)) = (m : ℝ) + lagRatio m := by
  have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hy_ne : lagVal m ≠ 0 := (lagVal_pos m).ne'
  rw [polyMean_def, eval_one_otcGenPoly_succ, eval_one_derivative_otcGenPoly_succ, lagRatio]
  field_simp [hfac_ne, hy_ne]

private lemma polyVariance_otcGenPoly_succ (m : ℕ) :
    polyVariance (otcGenPoly (m + 1)) = (m : ℝ) + 2 * lagRatio m - (lagRatio m) ^ 2 := by
  have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hy_ne : lagVal m ≠ 0 := (lagVal_pos m).ne'
  rw [polyVariance_def, polyMean_otcGenPoly_succ, eval_one_otcGenPoly_succ,
    eval_one_derivative_two_otcGenPoly_succ, lagDerivTwoVal_eq, lagRatio]
  field_simp [hfac_ne, hy_ne]
  ring

private noncomputable def lagStep (k : ℕ) : ℝ :=
  lagVal (k + 1) / lagVal k - 1

private lemma one_add_lagStep (k : ℕ) :
    1 + lagStep k = lagVal (k + 1) / lagVal k := by
  dsimp only [lagStep]
  ring

private lemma lagStep_zero : lagStep 0 = 2 := by
  dsimp only [lagStep, lagVal]
  rw [genLaguerre_zero, genLaguerre_one]
  norm_num

private lemma lagRatio_succ (k : ℕ) :
    lagRatio (k + 1) = (1 - ((k : ℝ) + 1) * lagStep k) / (1 + lagStep k) := by
  have hrec := congrArg (eval (-1)) (X_mul_derivative_genLaguerre_succ ℝ 1 k)
  simp only [eval_mul, eval_sub, eval_C, eval_X] at hrec
  have hd : lagDerivVal (k + 1) =
      ((k : ℝ) + 2) * lagVal k - ((k : ℝ) + 1) * lagVal (k + 1) := by
    dsimp only [lagVal, lagDerivVal]
    linarith
  have hyk : lagVal k ≠ 0 := (lagVal_pos k).ne'
  have hyk1 : lagVal (k + 1) ≠ 0 := (lagVal_pos (k + 1)).ne'
  have hstep_ne : 1 + lagStep k ≠ 0 := by
    rw [one_add_lagStep]
    exact div_ne_zero hyk1 hyk
  rw [lagRatio, hd, one_add_lagStep]
  have hsub : 1 - ((k : ℝ) + 1) * lagStep k =
      ((k : ℝ) + 2) - ((k : ℝ) + 1) * (lagVal (k + 1) / lagVal k) := by
    dsimp only [lagStep]
    ring
  rw [hsub]
  field_simp [hyk, hyk1]

private lemma polyVariance_otcGenPoly_add_two (k : ℕ) :
    polyVariance (otcGenPoly (k + 2)) =
      ((k : ℝ) + 2) * (1 + 2 * lagStep k - ((k : ℝ) + 1) * (lagStep k) ^ 2) /
        (1 + lagStep k) ^ 2 := by
  have hstep_ne : 1 + lagStep k ≠ 0 := by
    rw [one_add_lagStep]
    exact div_ne_zero (lagVal_pos (k + 1)).ne' (lagVal_pos k).ne'
  have h1 : polyVariance (otcGenPoly (k + 2)) =
      (((k + 1 : ℕ) : ℝ)) + 2 * lagRatio (k + 1) - (lagRatio (k + 1)) ^ 2 :=
    polyVariance_otcGenPoly_succ (k + 1)
  rw [h1, Nat.cast_add, Nat.cast_one, lagRatio_succ]
  field_simp [hstep_ne]
  ring

private lemma lagStep_succ (k : ℕ) :
    lagStep (k + 1) = lagStep k / (1 + lagStep k) + 1 / ((k : ℝ) + 2) := by
  have hrec := congrArg (eval (-1)) (genLaguerre_mul_add_two ℝ 1 k)
  simp only [eval_mul, eval_sub, eval_C, eval_X] at hrec
  have hy2 : ((k : ℝ) + 2) * lagVal (k + 2) =
      (2 * (k : ℝ) + 5) * lagVal (k + 1) - ((k : ℝ) + 2) * lagVal k := by
    dsimp only [lagVal]
    linarith
  have hyk : lagVal k ≠ 0 := (lagVal_pos k).ne'
  have hyk1 : lagVal (k + 1) ≠ 0 := (lagVal_pos (k + 1)).ne'
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  rw [one_add_lagStep]
  change lagVal (k + 2) / lagVal (k + 1) - 1 =
    (lagVal (k + 1) / lagVal k - 1) / (lagVal (k + 1) / lagVal k) + 1 / ((k : ℝ) + 2)
  field_simp [hyk, hyk1, hk2]
  linear_combination hy2

private lemma lagStep_pos (k : ℕ) : 0 < lagStep k := by
  induction k with
  | zero =>
    rw [lagStep_zero]
    norm_num
  | succ k ih =>
    rw [lagStep_succ]
    positivity

private lemma lagStep_le_two (k : ℕ) : lagStep k ≤ 2 := by
  have hpos := lagStep_pos k
  cases k with
  | zero =>
    rw [lagStep_zero]
  | succ m =>
    rw [lagStep_succ]
    have hm : 0 < lagStep m := lagStep_pos m
    have h1 : lagStep m / (1 + lagStep m) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    have h2 : 1 / ((m : ℝ) + 2) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith

private lemma one_le_mul_sq_lagStep (k : ℕ) : 1 ≤ ((k : ℝ) + 2) * (lagStep k) ^ 2 := by
  induction k with
  | zero =>
    rw [lagStep_zero]
    norm_num
  | succ k ih =>
    rw [lagStep_succ, Nat.cast_add, Nat.cast_one]
    set t : ℝ := (k : ℝ) + 2
    set v : ℝ := lagStep k
    have ht : 2 ≤ t := by
      dsimp only [t]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hv : 0 < v := lagStep_pos k
    have ht_ne : t ≠ 0 := by linarith
    have hv1_ne : 1 + v ≠ 0 := by linarith
    have hsum : v / (1 + v) + 1 / t = (t * v + (1 + v)) / ((1 + v) * t) := by
      field_simp [ht_ne, hv1_ne]
    rw [show (k : ℝ) + 1 + 2 = t + 1 by dsimp only [t]; ring, hsum, div_pow, mul_div_assoc',
      le_div_iff₀ (by positivity)]
    have hid :
        (t + 1) * (t * v + (1 + v)) ^ 2 - ((1 + v) * t) ^ 2 =
          t ^ 2 * (t * v ^ 2 - 1) + 2 * t ^ 2 * v ^ 2 + 2 * t * v * (1 + v) +
            (t + 1) * (1 + v) ^ 2 := by
      ring
    have hnonneg : 0 ≤ (t + 1) * (t * v + (1 + v)) ^ 2 - ((1 + v) * t) ^ 2 := by
      rw [hid]
      have h1 : 0 ≤ t ^ 2 * (t * v ^ 2 - 1) := mul_nonneg (sq_nonneg t) (by linarith)
      have h2 : 0 ≤ 2 * t ^ 2 * v ^ 2 := by positivity
      have h3 : 0 ≤ 2 * t * v * (1 + v) := by positivity
      have h4 : 0 ≤ (t + 1) * (1 + v) ^ 2 := by positivity
      linarith
    linarith

private lemma mul_sq_lagStep_le (k : ℕ) :
    ((k : ℝ) + 1) * (lagStep k) ^ 2 ≤ 1 + (5 / 3 : ℝ) * lagStep k := by
  induction k with
  | zero =>
    rw [lagStep_zero]
    norm_num
  | succ k ih =>
    rw [lagStep_succ, Nat.cast_add, Nat.cast_one]
    set t : ℝ := (k : ℝ) + 2
    set v : ℝ := lagStep k
    have ht : 2 ≤ t := by
      dsimp only [t]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hv : 0 < v := lagStep_pos k
    have ht_ne : t ≠ 0 := by linarith
    have hv1_ne : 1 + v ≠ 0 := by linarith
    have h_ih : 0 ≤ 1 + (5 / 3 : ℝ) * v - (t - 1) * v ^ 2 := by
      have : (t - 1) * v ^ 2 = ((k : ℝ) + 1) * v ^ 2 := by dsimp only [t]; ring
      linarith
    have h_diff :
        0 ≤ 3 * t * (1 + v) ^ 2 *
            (1 + (5 / 3 : ℝ) * (v / (1 + v) + 1 / t) -
              t * (v / (1 + v) + 1 / t) ^ 2) := by
      have hid :
          3 * t * (1 + v) ^ 2 *
              (1 + (5 / 3 : ℝ) * (v / (1 + v) + 1 / t) -
                t * (v / (1 + v) + 1 / t) ^ 2) =
            (3 * t + 1) * (1 + (5 / 3 : ℝ) * v - (t - 1) * v ^ 2) +
              (1 + (7 / 3 : ℝ) * v + v ^ 2) := by
        field_simp [ht_ne, hv1_ne]
        ring
      rw [hid]
      have h1 : 0 ≤ (3 * t + 1) * (1 + (5 / 3 : ℝ) * v - (t - 1) * v ^ 2) :=
        mul_nonneg (by linarith) h_ih
      have h2 : 0 ≤ 1 + (7 / 3 : ℝ) * v + v ^ 2 := by positivity
      linarith
    have hpos : 0 < 3 * t * (1 + v) ^ 2 := by positivity
    have hsub := nonneg_of_mul_nonneg_right h_diff hpos
    rw [show (k : ℝ) + 1 + 1 = t by dsimp only [t]; ring]
    linarith

/-- Quantitative variance lower bound: for every $n \ge 2$,
$$\frac{\sqrt{n}}{27} \le \sigma^2(\mathrm{otcGenPoly}(n)).$$ -/
theorem div_mul_sqrt_le_polyVariance_otcGenPoly {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt (n : ℝ) / 27 ≤ polyVariance (otcGenPoly n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
  rw [polyVariance_otcGenPoly_add_two]
  set t : ℝ := (k : ℝ) + 2
  set v : ℝ := lagStep k
  have ht_eq : ((k + 2 : ℕ) : ℝ) = t := by dsimp only [t]; push_cast; ring
  rw [ht_eq]
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have hv_pos : 0 < v := lagStep_pos k
  have hv_le : v ≤ 2 := lagStep_le_two k
  have h_upper : ((k : ℝ) + 1) * v ^ 2 ≤ 1 + (5 / 3 : ℝ) * v := mul_sq_lagStep_le k
  have h_num : (1 / 3 : ℝ) * v ≤ 1 + 2 * v - ((k : ℝ) + 1) * v ^ 2 := by linarith
  have h_den : (1 + v) ^ 2 ≤ 9 := by nlinarith
  have h_sqrt : Real.sqrt t ≤ t * v := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ t * v)]
    refine Real.sqrt_le_sqrt ?_
    have h_low : 1 ≤ t * v ^ 2 := one_le_mul_sq_lagStep k
    calc t = t * 1 := (mul_one t).symm
      _ ≤ t * (t * v ^ 2) := mul_le_mul_of_nonneg_left h_low ht_pos.le
      _ = (t * v) ^ 2 := by ring
  have h1 : Real.sqrt t / 27 ≤ t * ((1 / 3 : ℝ) * v) / 9 := by linarith
  have h2 : t * ((1 / 3 : ℝ) * v) / 9 ≤ t * ((1 / 3 : ℝ) * v) / (1 + v) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h_den
  have h3 : t * ((1 / 3 : ℝ) * v) / (1 + v) ^ 2 ≤
      t * (1 + 2 * v - ((k : ℝ) + 1) * v ^ 2) / (1 + v) ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_num ht_pos.le) (sq_nonneg _)
  exact h1.trans (h2.trans h3)

/-- The polynomial variance `ProbabilityTheory.polyVariance (otcGenPoly n)` diverges to $+\infty$
as $n \to \infty$. -/
theorem tendsto_polyVariance_otcGenPoly :
    Tendsto (fun n : ℕ ↦ polyVariance (otcGenPoly n)) atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / 27) atTop atTop := by
    refine Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 27) ?_
    exact Filter.tendsto_atTop_atTop.mpr (fun b ↦ ⟨Nat.ceil (max 0 b ^ 2), fun n hn ↦ by
      have h1 : max 0 b ^ 2 ≤ (n : ℝ) := Nat.ceil_le.mp hn
      calc b ≤ max 0 b := le_max_right 0 b
        _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt h1⟩)
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact div_mul_sqrt_le_polyVariance_otcGenPoly hn

end VarianceGrowth

/-! ### Section 4: Concrete Low-Degree Evaluations and Non-Vacuity Witnesses -/

/-- For $n = 1$ leaf, `otcGenPoly 1 = 1`. -/
@[simp, grind =]
theorem otcGenPoly_one : otcGenPoly 1 = 1 := by
  rw [otcGenPoly_def, range_one, sum_singleton]
  simp

/-- For $n = 2$ leaves, `otcGenPoly 2 = 1 + 2 X`. -/
theorem otcGenPoly_two : otcGenPoly 2 = 1 + C 2 * X := by
  rw [otcGenPoly_def, sum_range_succ, sum_range_one]
  simp

/-- For $n = 2$ leaves, the normalized polynomial mean of `otcGenPoly 2` is $2 / 3$. -/
theorem polyMean_otcGenPoly_two : polyMean (otcGenPoly 2) = 2 / 3 := by
  rw [polyMean_def, otcGenPoly_two]
  simp
  norm_num

/-- For $n = 2$ leaves, the normalized polynomial variance of `otcGenPoly 2` is $2 / 9$. -/
theorem polyVariance_otcGenPoly_two : polyVariance (otcGenPoly 2) = 2 / 9 := by
  rw [polyVariance_def, polyMean_otcGenPoly_two, otcGenPoly_two]
  simp
  norm_num

end Papers.arxiv_2110_03842
