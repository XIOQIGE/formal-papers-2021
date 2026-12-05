module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Buzzegoli, "Functional relations for
   hyperbolic cosecant series", arXiv:2102.08676v1, https://arxiv.org/abs/2102.08676. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08676.BinomialCoeffs
public import Papers.arxiv_2102_08676.HyperbolicSeries
public import Papers.arxiv_2102_08676.LambertSeries
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2102_08676.BernoulliIdentities
import Papers.arxiv_2102_08676.LambertFunctional
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# Lambert Inversion Matrix and Hyperbolic Transition Polynomials

This module formalizes, under standard Lean axioms, the triangular inversion of the linearity
relation between $S_{2m+2}(\phi)$ and odd-argument Lambert series
$\mathcal{L}_{e^{-\sigma\phi}}(2i+1)$, the real inversion coefficients $\mathcal{B}_k^{(i)}$, the
even transition polynomials $\mathcal{S}_k^{(m)}(\phi)$ of exact degree $2m + 2$, and their
explicit closed-form tables for $m \le 3$ from M. Buzzegoli, *Functional relations for hyperbolic
cosecant series* (`arXiv:2102.08676`, `arXiv:2102.08676v1`).

## Main declarations

* `Papers.«arxiv-2102.08676».eval_natCast_evenBinomPoly_all`: evaluation of `evenBinomPoly m`
  at natural numbers $k \in \mathbb{N}$ for all $m \in \mathbb{N}$ (including $m = 0$).
* `Papers.«arxiv-2102.08676».binomLinInvN`, `lambertInvCoeff`: exact rational triangular inverse
  matrix and real inversion coefficients $\mathcal{B}_k^{(i)}$.
* `Papers.«arxiv-2102.08676».lambertSeries_exp_neg_four_pi_sq_div_eq_sum`,
  `lambertSeries_exp_neg_four_pi_sq_div_eq_sum_pos`: Lambert inversion formula expressing
  $\mathcal{L}_{e^{-4\pi^2\sigma/\phi}}(2i+1)$ via $S_{2k+2}(4\pi^2/\phi)$.
* `Papers.«arxiv-2102.08676».hyperbolicTransitionPoly`, `natDegree_hyperbolicTransitionPoly`,
  `hyperbolicTransitionPoly_comp_neg_X`: transition polynomials $\mathcal{S}_k^{(m)}(\phi)$ of
  exact degree $2m + 2$ and even parity.
* `Papers.«arxiv-2102.08676».lambertInvCoeff_zero_zero` .. `lambertInvCoeff_three_three`,
  `eval_hyperbolicTransitionPoly_zero_zero` .. `eval_hyperbolicTransitionPoly_three_three`:
  explicit $m \le 3$ tables for $\mathcal{B}_k^{(i)}$ and $\mathcal{S}_k^{(m)}(\phi)$.
* `Papers.«arxiv-2102.08676».hyperbolicTransitionPoly_two_zero_printed_counterexample`,
  `higherOrderBernoulli_zero_ne_pos_incompleteBellPoly_sum`: counterexamples for source
  discrepancies in
  $\mathcal{S}_0^{(2)}(\phi)$ and at $n = 0$ of the positive-index Bell-polynomial sum.

## Source correspondence

* `lem:oddbinomial` & `def:coeffbinc` ($m = 0$ supplement): `eval_natCast_evenBinomPoly_all`.
* `prop:RelOrdGenBer` / `eq:RelOrdGenBer` ($n = 0$ boundary check):
  `higherOrderBernoulli_zero_ne_pos_incompleteBellPoly_sum`.
* `eq:InvertionL`, lines 2074–2079 & 2106–2113: `binomLinInvN`, `lambertInvCoeff`,
  `lambertSeries_exp_neg_four_pi_sq_div_eq_sum`, `lambertInvCoeff_zero_zero` ..
  `lambertInvCoeff_three_three`.
* `eq:PolSDef`, lines 213, 2091–2096 & 2118–2130: `hyperbolicTransitionPoly`,
  `natDegree_hyperbolicTransitionPoly`, `hyperbolicTransitionPoly_comp_neg_X`,
  `eval_hyperbolicTransitionPoly_zero_zero` .. `eval_hyperbolicTransitionPoly_three_three`.

## Formalization notes

* `prop:RelOrdGenBer` (`eq:RelOrdGenBer`, line 1336 of `arXiv:2102.08676v1`): at $n = 0$, the
  printed sum $\sum_{s=1}^0 (\cdots)$ vanishes whereas $B_0^{(2m+2)}(m+1) = 1$
  (`higherOrderBernoulli_zero_ne_pos_incompleteBellPoly_sum`); including $s = 0$ gives equality
  for all $n \ge 0$ (`higherOrderBernoulli_eval_eq_sum_range_incompleteBellPoly`).
* Explicit table for $\mathcal{S}_0^{(2)}(\phi)$ (line 2122 of `arXiv:2102.08676v1`): the printed
  leading denominator $15\pi^6$ is a typographical misprint for $15\pi^2$
  (`eval_hyperbolicTransitionPoly_two_zero`,
  `hyperbolicTransitionPoly_two_zero_printed_counterexample`).
-/

public section

namespace Papers.arxiv_2102_08676

open scoped BigOperators Nat Polynomial

/-! ### 0. Boundary supplements for `evenBinomPoly` and `prop:RelOrdGenBer` -/

/-- For every $m, k \in \mathbb{N}$ (including $m = 0$), `(evenBinomPoly m).eval k` equals
$\binom{k+m-1}{2m} + \binom{k+m}{2m}$. -/
theorem eval_natCast_evenBinomPoly_all (m k : ℕ) :
    (evenBinomPoly m).eval (k : ℚ) =
      (((k + m - 1).choose (2 * m) + (k + m).choose (2 * m) : ℕ) : ℚ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [evenBinomPoly_zero]
  · exact eval_natCast_evenBinomPoly (Nat.one_le_iff_ne_zero.mpr hm0) k

/-- Boundary counterexample at $n = 0$ for the $s \ge 1$ incomplete-Bell-polynomial sum in
`prop:RelOrdGenBer`: $B_0^{(2m+2)}(m + 1) = 1$, whereas $\sum_{s=1}^0 (\cdots) = 0$. -/
theorem higherOrderBernoulli_zero_ne_pos_incompleteBellPoly_sum (m : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) 0).eval ((m + 1 : ℕ) : ℚ) = 1 ∧
      (∑ s ∈ Finset.Icc 1 0,
        ((2 * m + 2).descFactorial s : ℚ) *
          Combinatorics.incompleteBellPoly 0 s
            (fun k ↦ (Polynomial.bernoulli k).eval (1 / 2 : ℚ))) = 0 ∧
      (Polynomial.higherOrderBernoulli (2 * m + 2) 0).eval ((m + 1 : ℕ) : ℚ) ≠
        ∑ s ∈ Finset.Icc 1 0,
          ((2 * m + 2).descFactorial s : ℚ) *
            Combinatorics.incompleteBellPoly 0 s
              (fun k ↦ (Polynomial.bernoulli k).eval (1 / 2 : ℚ)) := by
  simp [Polynomial.higherOrderBernoulli_zero_right]

/-! ### 1. Triangular inversion of `binomLinCoeffC` and the Lambert inversion formula -/

/-- Exact rational triangular inverse matrix $T_{i,k}$ ($i, k \in \mathbb{N}$) satisfying
$\sum_{j=k}^i T_{i,j} c_{2k+1}^{(j)} = \delta_{i,k}$. Defined via the recurrence
$X^2 P_{\mathrm{odd\_unnorm}}^{(k)}(X) = P_{\mathrm{odd\_unnorm}}^{(k+1)}(X) +
(k+1)^2 P_{\mathrm{odd\_unnorm}}^{(k)}(X)$. -/
def binomLinInvN : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | i + 1, k =>
      (if 0 < k then binomLinInvN i (k - 1) else 0) +
        (((k + 1 : ℕ) : ℚ) ^ 2) * binomLinInvN i k

lemma binomLinInvN_zero_left (k : ℕ) :
    binomLinInvN 0 k = if k = 0 then 1 else 0 := by rfl

lemma binomLinInvN_succ_left (i k : ℕ) :
    binomLinInvN (i + 1) k =
      (if 0 < k then binomLinInvN i (k - 1) else 0) +
        (((k + 1 : ℕ) : ℚ) ^ 2) * binomLinInvN i k := by rfl

lemma binomLinInvN_eq_zero_of_lt {i k : ℕ} (hik : i < k) : binomLinInvN i k = 0 := by
  induction i generalizing k with
  | zero => simp [binomLinInvN, hik.ne']
  | succ i ih =>
    rw [binomLinInvN_succ_left]
    have h1 : (if 0 < k then binomLinInvN i (k - 1) else 0) = 0 := by
      split_ifs with hk
      · exact ih (by omega)
      · rfl
    rw [h1, ih (by omega), mul_zero, zero_add]

@[simp, grind =]
lemma binomLinInvN_self (i : ℕ) : binomLinInvN i i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [binomLinInvN_succ_left]
    split_ifs with h
    · rw [Nat.add_sub_cancel, ih, binomLinInvN_eq_zero_of_lt (Nat.lt_succ_self i), mul_zero,
        add_zero]
    · exact absurd (Nat.succ_pos i) h

lemma binomLinInvN_pos {i k : ℕ} (hki : k ≤ i) : 0 < binomLinInvN i k := by
  induction i generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    norm_num [binomLinInvN]
  | succ i ih =>
    rw [binomLinInvN_succ_left]
    rcases eq_or_lt_of_le hki with rfl | hlt
    · split_ifs with h
      · rw [Nat.add_sub_cancel, binomLinInvN_eq_zero_of_lt (Nat.lt_succ_self _), mul_zero,
          add_zero]
        exact ih le_rfl
      · exact absurd (Nat.succ_pos _) h
    · have hnonneg : 0 ≤ if 0 < k then binomLinInvN i (k - 1) else 0 := by
        split_ifs with hk
        · exact (ih (by omega)).le
        · exact le_rfl
      have hterm : 0 < (((k + 1 : ℕ) : ℚ) ^ 2) * binomLinInvN i k :=
        mul_pos (by positivity) (ih (by omega))
      linarith

private lemma oddBinomPoly_smul_succ_local (m : ℕ) :
    ((2 * (m + 1) + 1).factorial : ℚ) • oddBinomPoly (m + 1) =
      (Polynomial.X ^ 2 - Polynomial.C (((m + 1 : ℕ) : ℚ) ^ 2)) *
        (((2 * m + 1).factorial : ℚ) • oddBinomPoly m) := by
  have h1 : ((2 * (m + 1) + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 * m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [oddBinomPoly_def, oddBinomPoly_def, smul_smul, smul_smul, mul_inv_cancel₀ h1,
    mul_inv_cancel₀ h2, one_smul, one_smul, show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega,
    Finset.prod_range_succ', Finset.prod_range_succ]
  have hmid :
      (∏ k ∈ Finset.range (2 * m + 1),
        (Polynomial.X + Polynomial.C ((((m + 1 : ℕ) : ℚ) - ((k + 1 : ℕ) : ℚ))))) =
      ∏ k ∈ Finset.range (2 * m + 1), (Polynomial.X + Polynomial.C ((m : ℚ) - (k : ℚ))) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    congr 2; push_cast; ring
  have ha : (((m + 1 : ℕ) : ℚ) - ((2 * m + 1 + 1 : ℕ) : ℚ)) = -(((m + 1 : ℕ) : ℚ)) := by
    push_cast; ring
  have hb : (((m + 1 : ℕ) : ℚ) - ((0 : ℕ) : ℚ)) = ((m + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [hmid, ha, hb, Polynomial.C_neg, Polynomial.C_pow]; ring

private lemma unnormOddBinom_sum_eq (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1),
        Polynomial.C (binomLinInvN i k) * (((2 * k + 1).factorial : ℚ) • oddBinomPoly k) =
      Polynomial.X ^ (2 * i + 1) := by
  induction i with
  | zero =>
    rw [Nat.zero_add, Finset.sum_range_one, binomLinInvN_self, Polynomial.C_1, one_mul,
      Nat.mul_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, one_smul, pow_one,
      oddBinomPoly_def]
    simp
  | succ i ih =>
    have hmul : Polynomial.X ^ 2 *
        (∑ k ∈ Finset.range (i + 1),
          Polynomial.C (binomLinInvN i k) * (((2 * k + 1).factorial : ℚ) • oddBinomPoly k)) =
        Polynomial.X ^ (2 * (i + 1) + 1) := by
      rw [ih, ← pow_add, show 2 + (2 * i + 1) = 2 * (i + 1) + 1 by omega]
    rw [← hmul, Finset.mul_sum]
    have hstep (k : ℕ) :
        Polynomial.X ^ 2 *
            (Polynomial.C (binomLinInvN i k) * (((2 * k + 1).factorial : ℚ) • oddBinomPoly k)) =
          Polynomial.C (binomLinInvN i k) *
              (((2 * (k + 1) + 1).factorial : ℚ) • oddBinomPoly (k + 1)) +
            Polynomial.C ((((k + 1 : ℕ) : ℚ) ^ 2) * binomLinInvN i k) *
              (((2 * k + 1).factorial : ℚ) • oddBinomPoly k) := by
      rw [oddBinomPoly_smul_succ_local k]; simp only [map_mul, map_pow, map_natCast]; ring
    simp_rw [hstep, Finset.sum_add_distrib]
    have hshift :
        (∑ k ∈ Finset.range (i + 1),
            Polynomial.C (binomLinInvN i k) *
              (((2 * (k + 1) + 1).factorial : ℚ) • oddBinomPoly (k + 1))) =
          ∑ k ∈ Finset.range (i + 2),
            Polynomial.C (if 0 < k then binomLinInvN i (k - 1) else 0) *
              (((2 * k + 1).factorial : ℚ) • oddBinomPoly k) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [lt_self_iff_false, ite_false, map_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h
      · rw [Nat.add_sub_cancel]
      · exact absurd (Nat.succ_pos k) h
    have hpad :
        (∑ k ∈ Finset.range (i + 1),
            Polynomial.C ((((k + 1 : ℕ) : ℚ) ^ 2) * binomLinInvN i k) *
              (((2 * k + 1).factorial : ℚ) • oddBinomPoly k)) =
          ∑ k ∈ Finset.range (i + 2),
            Polynomial.C ((((k + 1 : ℕ) : ℚ) ^ 2) * binomLinInvN i k) *
              (((2 * k + 1).factorial : ℚ) • oddBinomPoly k) := by
      symm
      rw [Finset.sum_range_succ, binomLinInvN_eq_zero_of_lt (Nat.lt_succ_self i), mul_zero,
        map_zero, zero_mul, add_zero]
    rw [hshift, hpad, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [binomLinInvN_succ_left, map_add, add_mul]

/-- Triangular orthogonality of `binomLinInvN` and `binomLinCoeffC`:
$\sum_{k=0}^i T_{i,k} c_{2j+1}^{(k)} = \delta_{i,j}$ for all $i, j \in \mathbb{N}$. -/
theorem sum_binomLinInvN_mul_binomLinCoeffC (i j : ℕ) :
    ∑ k ∈ Finset.range (i + 1), binomLinInvN i k * binomLinCoeffC k (2 * j + 1) =
      if j = i then 1 else 0 := by
  have h := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * j + 1)) (unnormOddBinom_sum_eq i)
  rw [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at h
  have hlhs :
      (∑ k ∈ Finset.range (i + 1),
          (Polynomial.C (binomLinInvN i k) *
            (((2 * k + 1).factorial : ℚ) • oddBinomPoly k)).coeff (2 * j + 1)) =
        ∑ k ∈ Finset.range (i + 1), binomLinInvN i k * binomLinCoeffC k (2 * j + 1) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, binomLinCoeffC_def]
  rw [hlhs] at h
  refine h.trans ?_
  split_ifs with heq <;> simp_all

/-- Transposed triangular orthogonality $\sum_{k=j}^i T_{i,k} c_{2j+1}^{(k)} = \delta_{i,j}$
for $j \le i$. -/
theorem sum_Icc_binomLinInvN_mul_binomLinCoeffC {i j : ℕ} (hji : j ≤ i) :
    ∑ k ∈ Finset.Icc j i, binomLinInvN i k * binomLinCoeffC k (2 * j + 1) =
      if j = i then 1 else 0 := by
  have h := sum_binomLinInvN_mul_binomLinCoeffC i j
  have hunion : Finset.range (i + 1) = Finset.Ico 0 j ∪ Finset.Icc j i := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hdisj : Disjoint (Finset.Ico 0 j) (Finset.Icc j i) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      have := (Finset.mem_Ico.mp hk1).2
      have := (Finset.mem_Icc.mp hk2).1
      omega
  rw [hunion, Finset.sum_union hdisj] at h
  have hzero :
      (∑ k ∈ Finset.Ico 0 j, binomLinInvN i k * binomLinCoeffC k (2 * j + 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hkj : k < j := (Finset.mem_Ico.mp hk).2
      rw [binomLinCoeffC_eq_zero_of_gt (by omega), mul_zero]
  rwa [hzero, zero_add] at h

/-- Strict sign-alternation positivity $(-1)^{m - k} c_{2k+1}^{(m)} > 0$ for all $k \le m$. -/
lemma neg_one_pow_sub_mul_binomLinCoeffC_pos {m k : ℕ} (hkm : k ≤ m) :
    0 < (-1 : ℚ) ^ (m - k) * binomLinCoeffC m (2 * k + 1) := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    norm_num [binomLinCoeffC_top 0]
  | succ m ih =>
    have hrec := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * k + 1)) (oddBinomPoly_smul_succ_local m)
    rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hrec
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ← binomLinCoeffC_def] at hrec
    rcases eq_or_lt_of_le hkm with rfl | hk_lt
    · rw [Nat.sub_self, pow_zero, one_mul, binomLinCoeffC_top]; norm_num
    · have hsub : m + 1 - k = (m - k) + 1 := by omega
      have hpow : (-1 : ℚ) ^ (m + 1 - k) = -((-1 : ℚ) ^ (m - k)) := by rw [hsub, pow_succ]; ring
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
      · have hx2 :
            (Polynomial.X ^ 2 * (((2 * m + 1).factorial : ℚ) • oddBinomPoly m)).coeff 1 = 0 := by
          rw [mul_comm, Polynomial.coeff_mul_X_pow']; simp
        rw [hx2, zero_sub] at hrec
        rw [Nat.mul_zero, zero_add, hrec, hpow]
        have ih0 := ih (Nat.zero_le m)
        nlinarith [show (0 : ℚ) < ((m + 1 : ℕ) : ℚ) ^ 2 by positivity]
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk0
        have hx2 :
            (Polynomial.X ^ 2 * (((2 * m + 1).factorial : ℚ) • oddBinomPoly m)).coeff
                (2 * (k' + 1) + 1) =
              binomLinCoeffC m (2 * k' + 1) := by
          rw [mul_comm, show 2 * (k' + 1) + 1 = (2 * k' + 1) + 2 by omega,
            Polynomial.coeff_mul_X_pow, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
            binomLinCoeffC_def]
        rw [hx2] at hrec
        rw [hrec, hpow]
        have ih1 := ih (by omega : k' ≤ m)
        have ih2 := ih (by omega : k' + 1 ≤ m)
        have h1 : 0 < (-1 : ℚ) ^ (m - (k' + 1) + 1) * binomLinCoeffC m (2 * k' + 1) := by
          rwa [show m - (k' + 1) + 1 = m - k' by omega]
        rw [pow_succ] at h1
        have h2 :
            0 ≤ ((m + 1 : ℕ) : ℚ) ^ 2 * ((-1 : ℚ) ^ (m - (k' + 1)) *
              binomLinCoeffC m (2 * (k' + 1) + 1)) :=
          mul_nonneg (by positivity) ih2.le
        linarith

lemma binomLinCoeffC_ne_zero_of_le {m k : ℕ} (hkm : k ≤ m) :
    binomLinCoeffC m (2 * k + 1) ≠ 0 := by
  intro h0
  have h := neg_one_pow_sub_mul_binomLinCoeffC_pos hkm
  rw [h0, mul_zero] at h
  exact lt_irrefl 0 h

/-- The real inversion coefficients $\mathcal{B}_k^{(i)}$ appearing in
$\mathcal{L}_{e^{-4\pi^2\sigma/\phi}}(2i+1) = \sum_{k=0}^i \mathcal{B}_k^{(i)} \phi^{2k+2}
S_{2k+2}(4\pi^2/\phi)$. -/
noncomputable def lambertInvCoeff (i k : ℕ) : ℝ :=
  (binomLinInvN i k : ℝ) * ((2 * k + 1).factorial : ℝ) / (8 * Real.pi ^ 2) ^ (2 * k + 2)

lemma lambertInvCoeff_def (i k : ℕ) :
    lambertInvCoeff i k =
      (binomLinInvN i k : ℝ) * ((2 * k + 1).factorial : ℝ) /
        (8 * Real.pi ^ 2) ^ (2 * k + 2) := by rfl

lemma lambertInvCoeff_pos {i k : ℕ} (hki : k ≤ i) : 0 < lambertInvCoeff i k := by
  rw [lambertInvCoeff_def]
  exact div_pos (mul_pos (by exact_mod_cast binomLinInvN_pos hki)
    (Nat.cast_pos.mpr (Nat.factorial_pos _))) (pow_pos (by positivity) _)

lemma lambertInvCoeff_eq_zero_of_lt {i k : ℕ} (hik : i < k) : lambertInvCoeff i k = 0 := by
  simp [lambertInvCoeff_def, binomLinInvN_eq_zero_of_lt hik]

/-- Lambert inversion formula on $\mathrm{Re}(\phi) \neq 0$:
$\mathcal{L}_{e^{-4\pi^2\sigma/\phi}}(2i+1) = \sum_{k=0}^i \mathcal{B}_k^{(i)} \phi^{2k+2}
S_{2k+2}(4\pi^2/\phi)$, where $\sigma = \mathrm{sgn}(\mathrm{Re}(\phi))$. -/
theorem lambertSeries_exp_neg_four_pi_sq_div_eq_sum (i : ℕ) {ϕ : ℂ} (hϕ : ϕ.re ≠ 0) :
    lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * (4 * (Real.pi : ℂ) ^ 2 / ϕ)))
        (2 * i + 1 : ℂ) =
      ∑ k ∈ Finset.range (i + 1),
        (lambertInvCoeff i k : ℂ) * ϕ ^ (2 * k + 2) *
          hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ) := by
  have hϕ_ne : ϕ ≠ 0 := fun h ↦ hϕ (by simp [h])
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set w : ℂ := 4 * (Real.pi : ℂ) ^ 2 / ϕ
  have hw_re : w.re ≠ 0 := by
    have hinv : (reSign w : ℝ) = reSign ϕ := reSign_four_mul_pi_sq_div ϕ
    intro hw0
    rw [reSign_of_re_eq_zero hw0] at hinv
    rcases hϕ.lt_or_gt with hlt | hgt
    · rw [reSign_of_re_neg hlt] at hinv; norm_num at hinv
    · rw [reSign_of_re_pos hgt] at hinv; norm_num at hinv
  have hsig : reSign w = reSign ϕ := reSign_four_mul_pi_sq_div ϕ
  have hw_ne : w ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi)) hϕ_ne
  have hS_lambert (k : ℕ) :
      ((2 * k + 1).factorial : ℂ) / (2 * w) ^ (2 * k + 2) * hyperbolicSeries k w =
        ∑ j ∈ Finset.range (k + 1),
          (binomLinCoeffC k (2 * j + 1) : ℂ) *
            lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * w)) (2 * j + 1 : ℂ) := by
    rw [hyperbolicSeries_eq_sum_lambertSeries k hw_re, hsig]
    have h2w : (2 * w) ^ (2 * k + 2) ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hw_ne)
    have hfac : ((2 * k + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcancel :
        ((2 * k + 1).factorial : ℂ) / (2 * w) ^ (2 * k + 2) *
          ((2 * w) ^ (2 * k + 2) / ((2 * k + 1).factorial : ℂ)) = 1 := by
      field_simp [h2w, hfac]
    rw [← mul_assoc, hcancel, one_mul]
  have hcoeff (k : ℕ) :
      (lambertInvCoeff i k : ℂ) * ϕ ^ (2 * k + 2) =
        (binomLinInvN i k : ℂ) * (((2 * k + 1).factorial : ℂ) / (2 * w) ^ (2 * k + 2)) := by
    rw [lambertInvCoeff_def]
    push_cast
    have h2w_eq : 2 * w = 8 * (Real.pi : ℂ) ^ 2 / ϕ := by simp [w]; ring
    rw [h2w_eq, div_pow, div_div_eq_mul_div]
    have h8pi : (8 * (Real.pi : ℂ) ^ 2) ^ (2 * k + 2) ≠ 0 :=
      pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hpi))
    field_simp [h8pi]
  let f : ℕ → ℕ → ℂ := fun j k ↦
    (binomLinInvN i k : ℂ) * (binomLinCoeffC k (2 * j + 1) : ℂ) *
      lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * w)) (2 * j + 1 : ℂ)
  have hswap :
      (∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.Icc j i, f j k) =
        ∑ k ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (k + 1), f j k := by
    have h1 :
        (∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.Icc j i, f j k) =
          ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.range (i + 1),
            (if j ≤ k then f j k else 0) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [← Finset.sum_filter]
      have hset : Finset.Icc j i = (Finset.range (i + 1)).filter (fun k ↦ j ≤ k) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      exact Finset.sum_congr hset fun _ _ ↦ rfl
    have h2 :
        (∑ k ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (k + 1), f j k) =
          ∑ k ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (i + 1),
            (if j ≤ k then f j k else 0) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← Finset.sum_filter]
      have hset : Finset.range (k + 1) = (Finset.range (i + 1)).filter (fun j ↦ j ≤ k) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      exact Finset.sum_congr hset fun _ _ ↦ rfl
    rw [h1, h2, Finset.sum_comm]
  calc
    lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * w)) (2 * i + 1 : ℂ)
        = ∑ j ∈ Finset.range (i + 1),
            ((if j = i then (1 : ℂ) else 0) *
              lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * w)) (2 * j + 1 : ℂ)) := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            rw [ite_eq_right hji, zero_mul]
          · intro hi_mem
            exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self i)) hi_mem
    _ = ∑ j ∈ Finset.range (i + 1),
          ((∑ k ∈ Finset.Icc j i, (binomLinInvN i k : ℂ) * (binomLinCoeffC k (2 * j + 1) : ℂ)) *
            lambertSeries (Complex.exp (-(reSign ϕ : ℂ) * w)) (2 * j + 1 : ℂ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have horth := congrArg (algebraMap ℚ ℂ) (sum_Icc_binomLinInvN_mul_binomLinCoeffC hji)
          rw [map_sum] at horth
          simp only [eq_ratCast, map_mul] at horth
          rw [horth]; split_ifs <;> simp
    _ = ∑ j ∈ Finset.range (i + 1), ∑ k ∈ Finset.Icc j i, f j k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
    _ = ∑ k ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (k + 1), f j k := hswap
    _ = ∑ k ∈ Finset.range (i + 1),
          (binomLinInvN i k : ℂ) *
            (((2 * k + 1).factorial : ℂ) / (2 * w) ^ (2 * k + 2) * hyperbolicSeries k w) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hS_lambert k, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; ring
    _ = ∑ k ∈ Finset.range (i + 1),
          (lambertInvCoeff i k : ℂ) * ϕ ^ (2 * k + 2) * hyperbolicSeries k w := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hcoeff k]; ring

/-- Right-half-plane specialization ($\mathrm{Re}(\phi) > 0$) of the Lambert inversion formula:
$\mathcal{L}_{e^{-4\pi^2/\phi}}(2i+1) = \sum_{k=0}^i \mathcal{B}_k^{(i)} \phi^{2k+2}
S_{2k+2}(4\pi^2/\phi)$. -/
theorem lambertSeries_exp_neg_four_pi_sq_div_eq_sum_pos (i : ℕ) {ϕ : ℂ} (hϕ : 0 < ϕ.re) :
    lambertSeries (Complex.exp (-4 * (Real.pi : ℂ) ^ 2 / ϕ)) (2 * i + 1 : ℂ) =
      ∑ k ∈ Finset.range (i + 1),
        (lambertInvCoeff i k : ℂ) * ϕ ^ (2 * k + 2) *
          hyperbolicSeries k (4 * (Real.pi : ℂ) ^ 2 / ϕ) := by
  have h := lambertSeries_exp_neg_four_pi_sq_div_eq_sum i hϕ.ne'
  have hneg : -(4 * (Real.pi : ℂ) ^ 2 / ϕ) = -4 * (Real.pi : ℂ) ^ 2 / ϕ := by ring
  rwa [reSign_of_re_pos hϕ, Complex.ofReal_one, neg_mul, one_mul, hneg] at h

/-! ### 2. Transition polynomials $\mathcal{S}_k^{(m)}(\phi)$ -/

/-- Transition polynomial $\mathcal{S}_k^{(m)}(X) \in \mathbb{C}[X]$ defined by
$\mathcal{S}_k^{(m)}(\phi) = -\sum_{i=k}^m \frac{2^{2m+2}}{(2m+1)!} c_{2i+1}^{(m)} (-1)^i
(2\pi)^{2i+2} \mathcal{B}_k^{(i)} \phi^{2m+2-2i+2k}$. -/
noncomputable def hyperbolicTransitionPoly (m k : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.Icc k m,
    Polynomial.C (-((2 : ℂ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ)) *
      (binomLinCoeffC m (2 * i + 1) : ℂ) * (-1 : ℂ) ^ i *
      (2 * (Real.pi : ℂ)) ^ (2 * i + 2) * (lambertInvCoeff i k : ℂ)) *
      Polynomial.X ^ (2 * m + 2 - 2 * i + 2 * k)

lemma hyperbolicTransitionPoly_def (m k : ℕ) :
    hyperbolicTransitionPoly m k =
      ∑ i ∈ Finset.Icc k m,
        Polynomial.C (-((2 : ℂ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ)) *
          (binomLinCoeffC m (2 * i + 1) : ℂ) * (-1 : ℂ) ^ i *
          (2 * (Real.pi : ℂ)) ^ (2 * i + 2) * (lambertInvCoeff i k : ℂ)) *
          Polynomial.X ^ (2 * m + 2 - 2 * i + 2 * k) := by rfl

@[simp, grind =]
lemma eval_hyperbolicTransitionPoly (m k : ℕ) (ϕ : ℂ) :
    (hyperbolicTransitionPoly m k).eval ϕ =
      ∑ i ∈ Finset.Icc k m,
        (-((2 : ℂ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ)) *
          (binomLinCoeffC m (2 * i + 1) : ℂ) * (-1 : ℂ) ^ i *
          (2 * (Real.pi : ℂ)) ^ (2 * i + 2) * (lambertInvCoeff i k : ℂ)) *
          ϕ ^ (2 * m + 2 - 2 * i + 2 * k) := by
  simp [hyperbolicTransitionPoly_def, Polynomial.eval_finsetSum]

lemma hyperbolicTransitionPoly_eq_zero_of_lt {m k : ℕ} (hmk : m < k) :
    hyperbolicTransitionPoly m k = 0 := by
  rw [hyperbolicTransitionPoly_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Every coefficient of `hyperbolicTransitionPoly m k` is real (has zero imaginary part). -/
lemma coeff_hyperbolicTransitionPoly_im (m k n : ℕ) :
    ((hyperbolicTransitionPoly m k).coeff n).im = 0 := by
  rw [hyperbolicTransitionPoly_def, Polynomial.finsetSum_coeff, Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs
  · simp only [mul_one, neg_mul]
    set r : ℝ := ((2 : ℝ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℝ)) *
      (binomLinCoeffC m (2 * i + 1) : ℝ) * (-1 : ℝ) ^ i *
      (2 * Real.pi) ^ (2 * i + 2) * lambertInvCoeff i k
    have hc :
        -((2 : ℂ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ) *
            (binomLinCoeffC m (2 * i + 1) : ℂ) * (-1 : ℂ) ^ i *
            (2 * (Real.pi : ℂ)) ^ (2 * i + 2) * (lambertInvCoeff i k : ℂ)) =
          ((-r : ℝ) : ℂ) := by
      dsimp only [r]; push_cast; ring
    rw [hc, Complex.ofReal_im]
  · simp

/-- Each transition polynomial $\mathcal{S}_k^{(m)}$ is an even polynomial:
$\mathcal{S}_k^{(m)}(-X) = \mathcal{S}_k^{(m)}(X)$. -/
theorem hyperbolicTransitionPoly_comp_neg_X (m k : ℕ) :
    (hyperbolicTransitionPoly m k).comp (-Polynomial.X) = hyperbolicTransitionPoly m k := by
  rw [hyperbolicTransitionPoly_def, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := (Finset.mem_Icc.mp hi).2
  have hki : k ≤ i := (Finset.mem_Icc.mp hi).1
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
  have heven : (-Polynomial.X : ℂ[X]) ^ (2 * m + 2 - 2 * i + 2 * k) =
      Polynomial.X ^ (2 * m + 2 - 2 * i + 2 * k) :=
    Even.neg_pow ⟨m + 1 - i + k, by omega⟩ _
  rw [heven]

/-- For $0 \le k \le m$, the transition polynomial $\mathcal{S}_k^{(m)}$ has exact degree
$2m + 2$. -/
@[simp]
theorem natDegree_hyperbolicTransitionPoly {m k : ℕ} (hkm : k ≤ m) :
    (hyperbolicTransitionPoly m k).natDegree = 2 * m + 2 := by
  let c : ℕ → ℂ := fun i ↦
    -((2 : ℂ) ^ (2 * m + 2) / ((2 * m + 1).factorial : ℂ)) *
      (binomLinCoeffC m (2 * i + 1) : ℂ) * (-1 : ℂ) ^ i *
      (2 * (Real.pi : ℂ)) ^ (2 * i + 2) * (lambertInvCoeff i k : ℂ)
  have hc_ne : c k ≠ 0 := by
    dsimp only [c]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac : ((2 * m + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hcC : (binomLinCoeffC m (2 * k + 1) : ℂ) ≠ 0 := by
      exact_mod_cast binomLinCoeffC_ne_zero_of_le hkm
    have hB : (lambertInvCoeff k k : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lambertInvCoeff_pos le_rfl).ne'
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hcC)
      (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (mul_ne_zero two_ne_zero hpi))) hB
    exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ two_ne_zero) hfac)
  have hS_split : hyperbolicTransitionPoly m k =
      Polynomial.C (c k) * Polynomial.X ^ (2 * m + 2) +
        ∑ i ∈ Finset.Icc (k + 1) m,
          Polynomial.C (c i) * Polynomial.X ^ (2 * m + 2 - 2 * i + 2 * k) := by
    rw [hyperbolicTransitionPoly_def]
    have hIcc : Finset.Icc k m = insert k (Finset.Icc (k + 1) m) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hexp : 2 * m + 2 - 2 * k + 2 * k = 2 * m + 2 := by omega
    rw [hIcc, Finset.sum_insert (by simp), hexp]
  have hlead_deg : (Polynomial.C (c k) * Polynomial.X ^ (2 * m + 2)).natDegree = 2 * m + 2 :=
    Polynomial.natDegree_C_mul_X_pow (2 * m + 2) (c k) hc_ne
  have htail_lt :
      (∑ i ∈ Finset.Icc (k + 1) m,
        Polynomial.C (c i) * Polynomial.X ^ (2 * m + 2 - 2 * i + 2 * k)).natDegree < 2 * m + 2 := by
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun i hi ↦ ?_⟩
    have hi_lo : k + 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_hi : i ≤ m := (Finset.mem_Icc.mp hi).2
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)
  rw [hS_split, Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (by rw [hlead_deg]; exact htail_lt), hlead_deg]

/-! ### 3. Explicit $m \le 3$ tables for $\mathcal{B}_k^{(i)}$ and $\mathcal{S}_k^{(m)}(\phi)$ -/

lemma binomLinCoeffC_zero_one : binomLinCoeffC 0 1 = 1 := by simp
lemma binomLinCoeffC_one_one : binomLinCoeffC 1 1 = -1 := by norm_num [binomLinCoeffC_one 1]
lemma binomLinCoeffC_one_three : binomLinCoeffC 1 3 = 1 := by simp

private lemma binomLinCoeffC_succ_three_local (m i : ℕ) :
    binomLinCoeffC (m + 1) (2 * i + 3) =
      binomLinCoeffC m (2 * i + 1) - (((m + 1 : ℕ) : ℚ) ^ 2) * binomLinCoeffC m (2 * i + 3) := by
  have hc := congrArg (fun P : ℚ[X] ↦ P.coeff (2 * i + 3)) (oddBinomPoly_smul_succ_local m)
  rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hc
  have hx2 :
      (Polynomial.X ^ 2 * (((2 * m + 1).factorial : ℚ) • oddBinomPoly m)).coeff (2 * i + 3) =
        (((2 * m + 1).factorial : ℚ) • oddBinomPoly m).coeff (2 * i + 1) := by
    rw [mul_comm, show 2 * i + 3 = (2 * i + 1) + 2 by omega, Polynomial.coeff_mul_X_pow]
  simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hx2, ← binomLinCoeffC_def] at hc
  exact hc

lemma binomLinCoeffC_two_one : binomLinCoeffC 2 1 = 4 := by norm_num [binomLinCoeffC_one 2]
lemma binomLinCoeffC_two_three : binomLinCoeffC 2 3 = -5 := by
  have h := binomLinCoeffC_succ_three_local 1 0
  rw [binomLinCoeffC_one_one, binomLinCoeffC_one_three] at h
  norm_num at h; exact h
lemma binomLinCoeffC_two_five : binomLinCoeffC 2 5 = 1 := by simp

lemma binomLinCoeffC_three_one : binomLinCoeffC 3 1 = -36 := by norm_num [binomLinCoeffC_one 3]
lemma binomLinCoeffC_three_three : binomLinCoeffC 3 3 = 49 := by
  have h := binomLinCoeffC_succ_three_local 2 0
  rw [binomLinCoeffC_two_one, binomLinCoeffC_two_three] at h
  norm_num at h; exact h
lemma binomLinCoeffC_three_five : binomLinCoeffC 3 5 = -14 := by
  have h := binomLinCoeffC_succ_three_local 2 1
  rw [binomLinCoeffC_two_three, binomLinCoeffC_two_five] at h
  norm_num at h; exact h
lemma binomLinCoeffC_three_seven : binomLinCoeffC 3 7 = 1 := by simp

/-- Explicit value $\mathcal{B}_0^{(0)} = \frac{1}{64\pi^4}$. -/
theorem lambertInvCoeff_zero_zero : lambertInvCoeff 0 0 = 1 / (64 * Real.pi ^ 4) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit value $\mathcal{B}_0^{(1)} = \frac{1}{64\pi^4}$. -/
theorem lambertInvCoeff_one_zero : lambertInvCoeff 1 0 = 1 / (64 * Real.pi ^ 4) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit value $\mathcal{B}_1^{(1)} = \frac{3}{2048\pi^8}$. -/
theorem lambertInvCoeff_one_one : lambertInvCoeff 1 1 = 3 / (2048 * Real.pi ^ 8) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit value $\mathcal{B}_0^{(2)} = \frac{1}{64\pi^4}$. -/
theorem lambertInvCoeff_two_zero : lambertInvCoeff 2 0 = 1 / (64 * Real.pi ^ 4) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit value $\mathcal{B}_1^{(2)} = \frac{15}{2048\pi^8}$. -/
theorem lambertInvCoeff_two_one : lambertInvCoeff 2 1 = 15 / (2048 * Real.pi ^ 8) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit value $\mathcal{B}_2^{(2)} = \frac{15}{32768\pi^{12}}$. -/
theorem lambertInvCoeff_two_two : lambertInvCoeff 2 2 = 15 / (32768 * Real.pi ^ 12) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit value $\mathcal{B}_0^{(3)} = \frac{1}{64\pi^4}$. -/
theorem lambertInvCoeff_three_zero : lambertInvCoeff 3 0 = 1 / (64 * Real.pi ^ 4) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit value $\mathcal{B}_1^{(3)} = \frac{63}{2048\pi^8}$. -/
theorem lambertInvCoeff_three_one : lambertInvCoeff 3 1 = 63 / (2048 * Real.pi ^ 8) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit value $\mathcal{B}_2^{(3)} = \frac{105}{16384\pi^{12}}$. -/
theorem lambertInvCoeff_three_two : lambertInvCoeff 3 2 = 105 / (16384 * Real.pi ^ 12) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit value $\mathcal{B}_3^{(3)} = \frac{315}{1048576\pi^{16}}$. -/
theorem lambertInvCoeff_three_three : lambertInvCoeff 3 3 = 315 / (1048576 * Real.pi ^ 16) := by
  rw [lambertInvCoeff_def]; norm_num [binomLinInvN, Nat.factorial]; ring

/-- Explicit evaluation $\mathcal{S}_0^{(0)}(\phi) = -\frac{\phi^2}{4\pi^2}$. -/
theorem eval_hyperbolicTransitionPoly_zero_zero (ϕ : ℂ) :
    (hyperbolicTransitionPoly 0 0).eval ϕ = -(ϕ ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) := by
  rw [eval_hyperbolicTransitionPoly, Finset.Icc_self, Finset.sum_singleton,
    lambertInvCoeff_zero_zero]
  simp only [Nat.mul_zero, zero_add, binomLinCoeffC_zero_one, Rat.cast_one, Nat.factorial_one,
    Nat.cast_one, div_one, pow_zero, mul_one, Nat.sub_zero]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Explicit evaluation $\mathcal{S}_0^{(1)}(\phi) = \frac{\phi^4}{6\pi^2} + \frac{2\phi^2}{3}$. -/
theorem eval_hyperbolicTransitionPoly_one_zero (ϕ : ℂ) :
    (hyperbolicTransitionPoly 1 0).eval ϕ =
      ϕ ^ 4 / (6 * (Real.pi : ℂ) ^ 2) + 2 * ϕ ^ 2 / 3 := by
  rw [eval_hyperbolicTransitionPoly, show Finset.Icc 0 1 = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), lambertInvCoeff_zero_zero, lambertInvCoeff_one_zero,
    binomLinCoeffC_one_one, binomLinCoeffC_one_three]
  simp only [Nat.mul_zero, Nat.mul_one, zero_add, show (3 : ℕ).factorial = 6 from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Explicit evaluation $\mathcal{S}_1^{(1)}(\phi) = \frac{\phi^4}{16\pi^4}$. -/
theorem eval_hyperbolicTransitionPoly_one_one (ϕ : ℂ) :
    (hyperbolicTransitionPoly 1 1).eval ϕ = ϕ ^ 4 / (16 * (Real.pi : ℂ) ^ 4) := by
  rw [eval_hyperbolicTransitionPoly, Finset.Icc_self, Finset.sum_singleton,
    lambertInvCoeff_one_one, binomLinCoeffC_one_three]
  simp only [Nat.mul_one, show (3 : ℕ).factorial = 6 from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Repaired explicit evaluation of $\mathcal{S}_0^{(2)}(\phi)$ (fixing the line-2122 misprint
$15\pi^6 \to 15\pi^2$):
$\mathcal{S}_0^{(2)}(\phi) = -\frac{2\phi^6}{15\pi^2} - \frac{2\phi^4}{3} -
\frac{8\pi^2\phi^2}{15}$. -/
theorem eval_hyperbolicTransitionPoly_two_zero (ϕ : ℂ) :
    (hyperbolicTransitionPoly 2 0).eval ϕ =
      -(2 * ϕ ^ 6 / (15 * (Real.pi : ℂ) ^ 2)) - 2 * ϕ ^ 4 / 3 -
        8 * (Real.pi : ℂ) ^ 2 * ϕ ^ 2 / 15 := by
  rw [eval_hyperbolicTransitionPoly, show Finset.Icc 0 2 = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    lambertInvCoeff_zero_zero, lambertInvCoeff_one_zero, lambertInvCoeff_two_zero,
    binomLinCoeffC_two_one, binomLinCoeffC_two_three, binomLinCoeffC_two_five]
  simp only [Nat.mul_zero, Nat.mul_one, show 2 * 2 + 2 = 6 from rfl,
    show 2 * 2 + 1 = 5 from rfl, show (5 : ℕ).factorial = 120 from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Counterexample witnessing the line-2122 $15\pi^6$ misprint in $\mathcal{S}_0^{(2)}(1)$:
$-\frac{2}{15\pi^2} - \frac{2}{3} - \frac{8\pi^2}{15} \neq
-\frac{2}{15\pi^6} - \frac{2}{3} - \frac{8\pi^2}{15}$. -/
theorem hyperbolicTransitionPoly_two_zero_printed_counterexample :
    (hyperbolicTransitionPoly 2 0).eval 1 ≠
      -(2 / (15 * (Real.pi : ℂ) ^ 6)) - 2 / 3 - 8 * (Real.pi : ℂ) ^ 2 / 15 := by
  rw [eval_hyperbolicTransitionPoly_two_zero 1]
  simp only [one_pow, mul_one]
  intro heq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (Real.pi : ℂ) ^ 4 = 1 := by
    have hdiff : -(2 / (15 * (Real.pi : ℂ) ^ 2)) + 2 / (15 * (Real.pi : ℂ) ^ 6) = 0 := by
      linear_combination heq
    field_simp [hpi] at hdiff
    linear_combination -hdiff / 2
  have hpow_r : Real.pi ^ 4 = 1 := by exact_mod_cast congrArg Complex.re hpow
  have hlt : (1 : ℝ) < Real.pi ^ 4 := by
    have hpi1 : (1 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
    exact one_lt_pow₀ hpi1 (by decide)
  linarith

/-- Explicit evaluation $\mathcal{S}_1^{(2)}(\phi) =
-\frac{\phi^6}{16\pi^4} - \frac{\phi^4}{4\pi^2}$. -/
theorem eval_hyperbolicTransitionPoly_two_one (ϕ : ℂ) :
    (hyperbolicTransitionPoly 2 1).eval ϕ =
      -(ϕ ^ 6 / (16 * (Real.pi : ℂ) ^ 4)) - ϕ ^ 4 / (4 * (Real.pi : ℂ) ^ 2) := by
  rw [eval_hyperbolicTransitionPoly, show Finset.Icc 1 2 = {1, 2} by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), lambertInvCoeff_one_one, lambertInvCoeff_two_one,
    binomLinCoeffC_two_three, binomLinCoeffC_two_five]
  simp only [Nat.mul_one, show 2 * 2 + 2 = 6 from rfl, show 2 * 2 + 1 = 5 from rfl,
    show (5 : ℕ).factorial = 120 from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Explicit evaluation $\mathcal{S}_2^{(2)}(\phi) = -\frac{\phi^6}{64\pi^6}$. -/
theorem eval_hyperbolicTransitionPoly_two_two (ϕ : ℂ) :
    (hyperbolicTransitionPoly 2 2).eval ϕ = -(ϕ ^ 6 / (64 * (Real.pi : ℂ) ^ 6)) := by
  rw [eval_hyperbolicTransitionPoly, Finset.Icc_self, Finset.sum_singleton,
    lambertInvCoeff_two_two, binomLinCoeffC_two_five]
  simp only [show 2 * 2 + 2 = 6 from rfl, show 2 * 2 + 1 = 5 from rfl,
    show (5 : ℕ).factorial = 120 from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Explicit evaluation $\mathcal{S}_0^{(3)}(\phi) = \frac{4\phi^8}{35\pi^2} + \frac{28\phi^6}{45}
+ \frac{32\pi^2\phi^4}{45} + \frac{64\pi^4\phi^2}{315}$. -/
theorem eval_hyperbolicTransitionPoly_three_zero (ϕ : ℂ) :
    (hyperbolicTransitionPoly 3 0).eval ϕ =
      4 * ϕ ^ 8 / (35 * (Real.pi : ℂ) ^ 2) + 28 * ϕ ^ 6 / 45 +
        32 * (Real.pi : ℂ) ^ 2 * ϕ ^ 4 / 45 + 64 * (Real.pi : ℂ) ^ 4 * ϕ ^ 2 / 315 := by
  rw [eval_hyperbolicTransitionPoly, show Finset.Icc 0 3 = {0, 1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), lambertInvCoeff_zero_zero,
    lambertInvCoeff_one_zero, lambertInvCoeff_two_zero, lambertInvCoeff_three_zero,
    binomLinCoeffC_three_one, binomLinCoeffC_three_three, binomLinCoeffC_three_five,
    binomLinCoeffC_three_seven]
  simp only [Nat.mul_zero, Nat.mul_one, show 2 * 3 + 2 = 8 from rfl,
    show 2 * 3 + 1 = 7 from rfl, show (7 : ℕ).factorial = 5040 from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Explicit evaluation $\mathcal{S}_1^{(3)}(\phi) = \frac{7\phi^8}{120\pi^4} +
\frac{\phi^6}{3\pi^2} + \frac{2\phi^4}{5}$. -/
theorem eval_hyperbolicTransitionPoly_three_one (ϕ : ℂ) :
    (hyperbolicTransitionPoly 3 1).eval ϕ =
      7 * ϕ ^ 8 / (120 * (Real.pi : ℂ) ^ 4) + ϕ ^ 6 / (3 * (Real.pi : ℂ) ^ 2) +
        2 * ϕ ^ 4 / 5 := by
  rw [eval_hyperbolicTransitionPoly, show Finset.Icc 1 3 = {1, 2, 3} by decide,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3),
    lambertInvCoeff_one_one, lambertInvCoeff_two_one, lambertInvCoeff_three_one,
    binomLinCoeffC_three_three, binomLinCoeffC_three_five, binomLinCoeffC_three_seven]
  simp only [Nat.mul_one, show 2 * 3 + 2 = 8 from rfl, show 2 * 3 + 1 = 7 from rfl,
    show (7 : ℕ).factorial = 5040 from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Explicit evaluation $\mathcal{S}_2^{(3)}(\phi) = \frac{\phi^8}{48\pi^6} +
\frac{\phi^6}{12\pi^4}$. -/
theorem eval_hyperbolicTransitionPoly_three_two (ϕ : ℂ) :
    (hyperbolicTransitionPoly 3 2).eval ϕ =
      ϕ ^ 8 / (48 * (Real.pi : ℂ) ^ 6) + ϕ ^ 6 / (12 * (Real.pi : ℂ) ^ 4) := by
  rw [eval_hyperbolicTransitionPoly, show Finset.Icc 2 3 = {2, 3} by decide,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), lambertInvCoeff_two_two, lambertInvCoeff_three_two,
    binomLinCoeffC_three_five, binomLinCoeffC_three_seven]
  simp only [show 2 * 3 + 2 = 8 from rfl, show 2 * 3 + 1 = 7 from rfl,
    show (7 : ℕ).factorial = 5040 from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

/-- Explicit evaluation $\mathcal{S}_3^{(3)}(\phi) = \frac{\phi^8}{256\pi^8}$. -/
theorem eval_hyperbolicTransitionPoly_three_three (ϕ : ℂ) :
    (hyperbolicTransitionPoly 3 3).eval ϕ = ϕ ^ 8 / (256 * (Real.pi : ℂ) ^ 8) := by
  rw [eval_hyperbolicTransitionPoly, Finset.Icc_self, Finset.sum_singleton,
    lambertInvCoeff_three_three, binomLinCoeffC_three_seven]
  simp only [show 2 * 3 + 2 = 8 from rfl, show 2 * 3 + 1 = 7 from rfl,
    show (7 : ℕ).factorial = 5040 from rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]; ring

end Papers.arxiv_2102_08676
