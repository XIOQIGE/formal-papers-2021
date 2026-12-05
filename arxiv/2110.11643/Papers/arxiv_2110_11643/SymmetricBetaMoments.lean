module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2110_11643.Bernoulli
public import Papers.arxiv_2110_11643.SymmetricBeta

import PaperLib.Analysis.SpecialFunctions.LogGammaFourier
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Fractional Moments for Symmetric Beta Polynomials: Combinatorial Sums and Closed Forms

This module completes the formalization of Section 6 of Óscar Ciaurri, *Fractional moments*
(`arXiv:2110.11643`), proving the binomial-ratio summation identities of Lemma 8
(`\label{lem:im-sums}`), the endpoint derivatives $f_m^{(j)}(0)$ and $f_m^{(j)}(1)$, and the
closed-form evaluations of the fractional moments
$$\mathcal{I}_k^m = \int_0^1 x^k f_m\bigl(\{1/x\}\bigr)\,dx$$
across all four regimes $k \ge 2m$, $k = 2m - 1$, $m \le k \le 2m - 2$, and $0 \le k \le m - 1$
($m \ge 1$).

## Main declarations

- `Papers.«arxiv-2110.11643».sum_choose_div_choose_ge`,
  `Papers.«arxiv-2110.11643».sum_choose_div_choose_pred`: binomial-ratio sums for $k \ge 2m$ and
  $k = 2m - 1$.
- `Papers.«arxiv-2110.11643».iteratedDeriv_symmBetaFun_eq_zero_of_gt`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_symmBetaFun_zero_of_lt`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_symmBetaFun_one_of_lt`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_symmBetaFun_zero`,
  `Papers.«arxiv-2110.11643».iteratedDeriv_symmBetaFun_one`: vanishing and endpoint values of
  $f_m^{(j)}$ at $0$ and $1$.
- `Papers.«arxiv-2110.11643».symmBetaFractionalMoment`,
  `Papers.«arxiv-2110.11643».symmBetaFractionalMoment_def`,
  `Papers.«arxiv-2110.11643».partialSymmBetaChooseSum`,
  `Papers.«arxiv-2110.11643».partialSymmBetaChooseSum_def`,
  `Papers.«arxiv-2110.11643».symmBetaFractionalMoment_ge`,
  `Papers.«arxiv-2110.11643».symmBetaFractionalMoment_pred`,
  `Papers.«arxiv-2110.11643».symmBetaFractionalMoment_between`,
  `Papers.«arxiv-2110.11643».symmBetaFractionalMoment_lt`: closed-form evaluations of
  $\mathcal{I}_k^m$ across all four regimes ($m \ge 1$).

## Source correspondence

- `main.tex`, Section 6 (lines 600–680):
  - Lemma 8 (`\label{lem:im-sums}`, `\eqref{eq:im-sum-1}`–`\eqref{eq:im-sum-2}`, lines 601–614):
    `sum_choose_div_choose_ge`, `sum_choose_div_choose_pred`.
  - Line 628 and `\eqref{eq:derivative-0-1}` (lines 628–632):
    `iteratedDeriv_symmBetaFun_eq_zero_of_gt`, `iteratedDeriv_symmBetaFun_zero_of_lt`,
    `iteratedDeriv_symmBetaFun_one_of_lt`, `iteratedDeriv_symmBetaFun_zero`,
    `iteratedDeriv_symmBetaFun_one`.
  - Lines 635–641 ($\mathcal{I}_k^m$ and $p_{m,k}$): `symmBetaFractionalMoment`,
    `symmBetaFractionalMoment_def`, `partialSymmBetaChooseSum`, `partialSymmBetaChooseSum_def`.
  - Theorem 4 (lines 644–666): `symmBetaFractionalMoment_ge`, `symmBetaFractionalMoment_pred`,
    `symmBetaFractionalMoment_between`, `symmBetaFractionalMoment_lt`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal Nat Topology

namespace Papers.arxiv_2110_11643

/-! ### Shared arithmetic helpers -/

private lemma factorial_cast_eq_mul_pred' {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp [Nat.add_comm 1 k, Nat.factorial_succ, Nat.cast_add]

private lemma neg_one_pow_two_mul' (n : ℕ) : (-1 : ℝ) ^ (2 * n) = 1 := by
  rw [pow_mul]; norm_num

private lemma neg_one_pow_two_mul_add_one' (n : ℕ) : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
  rw [pow_succ, neg_one_pow_two_mul']; norm_num

private lemma symmBetaFun_eq_sum_pow' (m : ℕ) (x : ℝ) :
    symmBetaFun m x =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * x ^ (m + k) := by
  rw [symmBetaFun_def, sub_eq_add_neg, add_comm 1 (-x), add_pow (-x) 1 m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neg_pow x k, one_pow, mul_one, pow_add]; ring

/-! ### Binomial-ratio sums (Lemma 8) -/

private lemma sum_range_add_choose_eq (a r : ℕ) :
    ∑ n ∈ Finset.range (r + 1), (a + n).choose a = (a + r + 1).choose (a + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, show a + (r + 1) = a + r + 1 by omega, add_comm,
      ← Nat.choose_succ_succ (a + r + 1) a]

private lemma sum_range_add_choose_mul_choose_eq (a b r : ℕ) :
    ∑ n ∈ Finset.range (r + 1), (a + n).choose a * (b + r - n).choose b =
      (a + b + r + 1).choose (a + b + 1) := by
  induction a generalizing r with
  | zero =>
    have hrefl : (∑ n ∈ Finset.range (r + 1), (0 + n).choose 0 * (b + r - n).choose b) =
        ∑ j ∈ Finset.range (r + 1), (b + j).choose b := by
      rw [← Finset.sum_range_reflect (fun j ↦ (b + j).choose b) (r + 1)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      simp only [zero_add, Nat.choose_zero_right, one_mul, Nat.add_sub_cancel]; congr 1; omega
    rw [hrefl, sum_range_add_choose_eq]; simp
  | succ a iha =>
    induction r with
    | zero => simp
    | succ r ihr =>
      have hsplit : (∑ n ∈ Finset.range (r + 2),
          (a + 1 + n).choose (a + 1) * (b + (r + 1) - n).choose b) =
          (∑ n ∈ Finset.range (r + 2), (a + n).choose (a + 1) * (b + (r + 1) - n).choose b) +
            ∑ n ∈ Finset.range (r + 2), (a + n).choose a * (b + (r + 1) - n).choose b := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [show a + 1 + n = (a + n) + 1 by omega,
          Nat.choose_succ_succ (a + n) a, add_comm ((a + n).choose a), add_mul]
      have hfirst : (∑ n ∈ Finset.range (r + 2),
          (a + n).choose (a + 1) * (b + (r + 1) - n).choose b) =
          (a + 1 + b + r + 1).choose (a + 1 + b + 1) := by
        rw [Finset.sum_range_succ', add_zero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self a),
          zero_mul, add_zero]
        have heq : (∑ k ∈ Finset.range (r + 1),
            (a + (k + 1)).choose (a + 1) * (b + (r + 1) - (k + 1)).choose b) =
            ∑ k ∈ Finset.range (r + 1),
              (a + 1 + k).choose (a + 1) * (b + r - k).choose b := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [show a + (k + 1) = a + 1 + k by omega,
            show b + (r + 1) - (k + 1) = b + r - k by omega]
        rw [heq, ihr]
      rw [hsplit, hfirst, iha (r + 1),
        show a + 1 + b + (r + 1) + 1 = a + b + r + 2 + 1 by omega,
        show a + 1 + b + 1 = a + b + 2 by omega,
        show a + 1 + b + r + 1 = a + b + r + 2 by omega,
        show a + b + (r + 1) + 1 = a + b + r + 2 by omega]
      conv_rhs => rw [show a + b + r + 2 + 1 = (a + b + r + 2) + 1 by omega,
        show a + b + 2 = (a + b + 1) + 1 by omega, Nat.choose_succ_succ]
      ring

/-- First binomial-ratio sum: for $m \ge 1$ and $k \ge 2m$,
$$\sum_{j=m}^{2m} \frac{\binom{m}{j - m}}{\binom{k}{j}} =
  \frac{m!(k - 2m)!(k + 1)}{(k + 1 - m)!}.$$ -/
theorem sum_choose_div_choose_ge {m k : ℕ} (hm : 1 ≤ m) (hk : 2 * m ≤ k) :
    ∑ j ∈ Finset.Icc m (2 * m), (m.choose (j - m) : ℝ) / (k.choose j : ℝ) =
      (m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) * ((k : ℝ) + 1) /
        ((k + 1 - m).factorial : ℝ) := by
  have hk_pos : 2 ≤ k := by omega
  have hreindex : (∑ j ∈ Finset.Icc m (2 * m), (m.choose (j - m) : ℝ) / (k.choose j : ℝ)) =
      ∑ n ∈ Finset.range (m + 1), (m.choose n : ℝ) / (k.choose (m + n) : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ j - m) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro n hn; rw [Finset.mem_range] at hn
      exact ⟨m + n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [show m + (j - m) = j by omega]
  have hterm : (∑ n ∈ Finset.range (m + 1), (m.choose n : ℝ) / (k.choose (m + n) : ℝ)) =
      ((m.factorial : ℝ) * (m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) /
        (k.factorial : ℝ)) *
        ∑ n ∈ Finset.range (m + 1),
          (((m + n).choose m * (k - m - n).choose (k - 2 * m) : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_range] at hn
    have hc1 : (m.choose n : ℝ) * (n.factorial : ℝ) * ((m - n).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ m)
    have hc2 : (k.choose (m + n) : ℝ) * ((m + n).factorial : ℝ) *
        ((k - m - n).factorial : ℝ) = (k.factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : m + n ≤ k)
      rw [show k - (m + n) = k - m - n by omega] at h; exact_mod_cast h
    have hc3 : ((m + n).choose m : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ) =
        ((m + n).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ m + n)
      rw [show m + n - m = n by omega] at h; exact_mod_cast h
    have hc4 : ((k - m - n).choose (k - 2 * m) : ℝ) * ((k - 2 * m).factorial : ℝ) *
        ((m - n).factorial : ℝ) = ((k - m - n).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : k - 2 * m ≤ k - m - n)
      rw [show k - m - n - (k - 2 * m) = m - n by omega] at h; exact_mod_cast h
    have hkc_ne : (k.choose (m + n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m + n ≤ k)).ne'
    have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_mul, ← mul_div_right_comm, div_eq_div_iff hkc_ne hkf_ne]
    calc (m.choose n : ℝ) * (k.factorial : ℝ)
        = (m.choose n : ℝ) * ((k.choose (m + n) : ℝ) * ((m + n).factorial : ℝ) *
            ((k - m - n).factorial : ℝ)) := by rw [← hc2]
      _ = (m.choose n : ℝ) * ((k.choose (m + n) : ℝ) *
            (((m + n).choose m : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ)) *
            (((k - m - n).choose (k - 2 * m) : ℝ) * ((k - 2 * m).factorial : ℝ) *
              ((m - n).factorial : ℝ))) := by rw [← hc3, ← hc4]
      _ = ((m.choose n : ℝ) * (n.factorial : ℝ) * ((m - n).factorial : ℝ)) *
            (m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) *
            (((m + n).choose m : ℝ) * ((k - m - n).choose (k - 2 * m) : ℝ)) *
            (k.choose (m + n) : ℝ) := by ring
      _ = (m.factorial : ℝ) * (m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) *
            (((m + n).choose m : ℝ) * ((k - m - n).choose (k - 2 * m) : ℝ)) *
            (k.choose (m + n) : ℝ) := by rw [hc1]
  have hvan : (∑ n ∈ Finset.range (m + 1),
      (((m + n).choose m * (k - m - n).choose (k - 2 * m) : ℕ) : ℝ)) =
      ((k + 1).choose m : ℝ) := by
    have h := sum_range_add_choose_mul_choose_eq m (k - 2 * m) m
    have hrew : (∑ n ∈ Finset.range (m + 1),
        (m + n).choose m * (k - 2 * m + m - n).choose (k - 2 * m)) =
        ∑ n ∈ Finset.range (m + 1), (m + n).choose m * (k - m - n).choose (k - 2 * m) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [show k - 2 * m + m - n = k - m - n by omega]
    rw [hrew, show m + (k - 2 * m) + m + 1 = k + 1 by omega,
      show m + (k - 2 * m) + 1 = k + 1 - m by omega] at h
    have hsym : (k + 1).choose m = (k + 1).choose (k + 1 - m) :=
      Nat.choose_symm_of_eq_add (show k + 1 = m + (k + 1 - m) by omega)
    rw [hsym]; exact_mod_cast h
  rw [hreindex, hterm, hvan]
  have hck1 : ((k + 1).choose m : ℝ) * (m.factorial : ℝ) * ((k + 1 - m).factorial : ℝ) =
      ((k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ k + 1)
  have hk1f : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hkf_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1mf_ne : ((k + 1 - m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← mul_div_right_comm, div_eq_div_iff hkf_ne hk1mf_ne]
  calc (m.factorial : ℝ) * (m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) *
        ((k + 1).choose m : ℝ) * ((k + 1 - m).factorial : ℝ)
      = (m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) *
          (((k + 1).choose m : ℝ) * (m.factorial : ℝ) * ((k + 1 - m).factorial : ℝ)) := by ring
    _ = (m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) * (((k : ℝ) + 1) * (k.factorial : ℝ)) := by
        rw [hck1, hk1f]
    _ = (m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        ring

private noncomputable def predChooseSumSeq (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc m (2 * m - 1), (m.choose (j - m) : ℝ) / ((2 * m - 1).choose j : ℝ)

private lemma predChooseSumSeq_eq_sum_range {m : ℕ} (hm : 1 ≤ m) :
    predChooseSumSeq m =
      ((m.factorial : ℝ) / ((2 * m - 1).factorial : ℝ)) *
        ∑ n ∈ Finset.range m,
          ((m + n).factorial : ℝ) / ((n.factorial : ℝ) * ((m : ℝ) - (n : ℝ))) := by
  rw [predChooseSumSeq]
  have hreindex : (∑ j ∈ Finset.Icc m (2 * m - 1),
      (m.choose (j - m) : ℝ) / ((2 * m - 1).choose j : ℝ)) =
      ∑ n ∈ Finset.range m, (m.choose n : ℝ) / ((2 * m - 1).choose (m + n) : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ j - m) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Icc] at hj₁ hj₂; omega
    · intro n hn; rw [Finset.mem_range] at hn
      exact ⟨m + n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [show m + (j - m) = j by omega]
  rw [hreindex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_range] at hn
  have hc1 : (m.choose n : ℝ) * (n.factorial : ℝ) * ((m - n).factorial : ℝ) =
      (m.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ m)
  have hc2 : ((2 * m - 1).choose (m + n) : ℝ) * ((m + n).factorial : ℝ) *
      ((m - 1 - n).factorial : ℝ) = ((2 * m - 1).factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m + n ≤ 2 * m - 1)
    rw [show 2 * m - 1 - (m + n) = m - 1 - n by omega] at h; exact_mod_cast h
  have hmn_fac : ((m - n).factorial : ℝ) =
      (((m - n : ℕ) : ℝ)) * ((m - 1 - n).factorial : ℝ) := by
    rw [factorial_cast_eq_mul_pred' (by omega : 1 ≤ m - n), show m - n - 1 = m - 1 - n by omega]
  have hmn_cast : (((m - n : ℕ) : ℝ)) = (m : ℝ) - (n : ℝ) := Nat.cast_sub (by omega)
  have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1nf_ne : ((m - 1 - n).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmn_ne : (m : ℝ) - (n : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ n))
  have h2m1f_ne : ((2 * m - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2m1c_ne : ((2 * m - 1).choose (m + n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m + n ≤ 2 * m - 1)).ne'
  rw [← hc1, ← hc2, hmn_fac, hmn_cast]
  field_simp [hnf_ne, hm1nf_ne, hmn_ne, h2m1f_ne, h2m1c_ne]

private lemma predChooseSumSeq_rec {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * predChooseSumSeq (m + 1) =
      ((m : ℝ) + 1) * predChooseSumSeq m + (m : ℝ) / (2 * (m : ℝ) + 1) := by
  let A : ℕ → ℝ := fun r ↦
    ∑ n ∈ Finset.range r, ((r + n).factorial : ℝ) / ((n.factorial : ℝ) * ((r : ℝ) - (n : ℝ)))
  let s : ℕ → ℝ := fun n ↦
    if n = 0 then 0
    else ((m + n).factorial : ℝ) / (((n - 1).factorial : ℝ) * ((m : ℝ) + 1 - (n : ℝ)))
  have htele : ∀ n ∈ Finset.range m,
      (4 * (m : ℝ) + 2) * (((m + n).factorial : ℝ) / ((n.factorial : ℝ) * ((m : ℝ) - (n : ℝ)))) -
        (((m + 1 + n).factorial : ℝ) / ((n.factorial : ℝ) * ((m : ℝ) + 1 - (n : ℝ)))) =
        (((m + n).factorial : ℝ) / (n.factorial : ℝ)) + 2 * (s (n + 1) - s n) := by
    intro n hn; rw [Finset.mem_range] at hn
    have hmn_ne : (m : ℝ) - (n : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ n))
    have hm1n_ne : (m : ℝ) + 1 - (n : ℝ) ≠ 0 := by
      have hlt : (n : ℝ) < (m : ℝ) := by exact_mod_cast hn
      linarith
    have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hs_succ : s (n + 1) =
        ((m + n + 1).factorial : ℝ) / ((n.factorial : ℝ) * ((m : ℝ) - (n : ℝ))) := by
      simp only [s, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        ← Nat.add_assoc, Nat.cast_add, Nat.cast_one]; ring
    have hfac_mn1 : ((m + n + 1).factorial : ℝ) =
        ((m : ℝ) + (n : ℝ) + 1) * ((m + n).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hfac_m1n : ((m + 1 + n).factorial : ℝ) =
        ((m : ℝ) + (n : ℝ) + 1) * ((m + n).factorial : ℝ) := by
      rw [show m + 1 + n = m + n + 1 by omega, hfac_mn1]
    rw [hs_succ, hfac_m1n, hfac_mn1]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [s, ↓reduceIte, Nat.cast_zero, sub_zero, add_zero]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_ne, hm1_ne, hnf_ne]; ring
    · have hs_n : s n =
          ((m + n).factorial : ℝ) / (((n - 1).factorial : ℝ) * ((m : ℝ) + 1 - (n : ℝ))) := by
        simp only [s, hn0, ↓reduceIte]
      have hn1f_ne : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [hs_n, factorial_cast_eq_mul_pred' (by omega : 1 ≤ n)]
      field_simp [hmn_ne, hm1n_ne, hn1f_ne]; ring
  have hsum_tele := Finset.sum_congr rfl htele
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub] at hsum_tele
  have hAm1 : A (m + 1) =
      (∑ n ∈ Finset.range m,
        ((m + 1 + n).factorial : ℝ) / ((n.factorial : ℝ) * ((m : ℝ) + 1 - (n : ℝ)))) +
        ((2 * m + 1).factorial : ℝ) / (m.factorial : ℝ) := by
    dsimp [A]
    rw [Finset.sum_range_succ, show m + 1 + m = 2 * m + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hsub1 : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
    rw [hsub1, mul_one]
  have hfact_sum : (∑ n ∈ Finset.range m, ((m + n).factorial : ℝ) / (n.factorial : ℝ)) =
      (m : ℝ) * ((2 * m).factorial : ℝ) / ((m + 1).factorial : ℝ) := by
    have h1 : (∑ n ∈ Finset.range m, ((m + n).factorial : ℝ) / (n.factorial : ℝ)) =
        (m.factorial : ℝ) * ∑ n ∈ Finset.range m, (((m + n).choose m : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hc : ((m + n).choose m : ℝ) * (m.factorial : ℝ) * (n.factorial : ℝ) =
          ((m + n).factorial : ℝ) := by
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ m + n)
        rw [show m + n - m = n by omega] at h; exact_mod_cast h
      have hnf_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [← hc]; field_simp [hnf_ne]
    have h2 : (∑ n ∈ Finset.range m, (((m + n).choose m : ℕ) : ℝ)) =
        ((2 * m).choose (m + 1) : ℝ) := by
      have h := sum_range_add_choose_eq m (m - 1)
      rw [show m - 1 + 1 = m by omega, show m + (m - 1) + 1 = 2 * m by omega] at h
      exact_mod_cast h
    rw [h1, h2]
    have hc : ((2 * m).choose (m + 1) : ℝ) * ((m + 1).factorial : ℝ) *
        ((m - 1).factorial : ℝ) = ((2 * m).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ 2 * m)
      rw [show 2 * m - (m + 1) = m - 1 by omega] at h; exact_mod_cast h
    have hm1f_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1_fac_ne : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← hc, factorial_cast_eq_mul_pred' hm]; field_simp [hm1f_ne, hm1_fac_ne]
  have hsm : s m - s 0 = (m : ℝ) * ((2 * m).factorial : ℝ) / (m.factorial : ℝ) := by
    have hm0 : m ≠ 0 := by omega
    have hs0 : s 0 = 0 := by simp [s]
    have hsm_val : s m = ((2 * m).factorial : ℝ) / (((m - 1).factorial : ℝ) * 1) := by
      simp only [s, hm0, ↓reduceIte, show m + m = 2 * m by omega]
      have hsub1 : (m : ℝ) + 1 - (m : ℝ) = 1 := by ring
      rw [hsub1]
    have hm1f_ne : ((m - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hsm_val, hs0, sub_zero, mul_one, factorial_cast_eq_mul_pred' hm]; field_simp [hm1f_ne]
  have hA_rel : (4 * (m : ℝ) + 2) * A m - A (m + 1) +
      ((2 * m + 1).factorial : ℝ) / (m.factorial : ℝ) =
      (m : ℝ) * ((2 * m).factorial : ℝ) / ((m + 1).factorial : ℝ) +
        2 * (m : ℝ) * ((2 * m).factorial : ℝ) / (m.factorial : ℝ) := by
    have h1 : (4 * (m : ℝ) + 2) * A m -
        (∑ n ∈ Finset.range m,
          ((m + 1 + n).factorial : ℝ) / ((n.factorial : ℝ) * ((m : ℝ) + 1 - (n : ℝ)))) =
        (m : ℝ) * ((2 * m).factorial : ℝ) / ((m + 1).factorial : ℝ) +
          2 * (m : ℝ) * ((2 * m).factorial : ℝ) / (m.factorial : ℝ) := by
      dsimp [A]; rw [hsum_tele, hfact_sum, hsm]; ring
    rw [hAm1]; linarith
  have hp_m := predChooseSumSeq_eq_sum_range hm
  have hp_m1 := predChooseSumSeq_eq_sum_range (by omega : 1 ≤ m + 1)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] at hp_m1
  change predChooseSumSeq m = ((m.factorial : ℝ) / ((2 * m - 1).factorial : ℝ)) * A m at hp_m
  change predChooseSumSeq (m + 1) =
    (((m + 1).factorial : ℝ) / ((2 * m + 1).factorial : ℝ)) * A (m + 1) at hp_m1
  have h2m_fac : ((2 * m).factorial : ℝ) = 2 * (m : ℝ) * ((2 * m - 1).factorial : ℝ) := by
    rw [factorial_cast_eq_mul_pred' (by omega : 1 ≤ 2 * m)]; push_cast; ring
  have h2m1_fac : ((2 * m + 1).factorial : ℝ) =
      (2 * (m : ℝ) + 1) * (2 * (m : ℝ)) * ((2 * m - 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, h2m_fac]; push_cast; ring
  have hm1_fac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2m1f_ne : ((2 * m - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hAm_eq : A m = ((2 * m - 1).factorial : ℝ) / (m.factorial : ℝ) * predChooseSumSeq m := by
    rw [hp_m]; field_simp [hmf_ne, h2m1f_ne]
  have hAm1_eq : A (m + 1) =
      ((2 * m + 1).factorial : ℝ) / ((m + 1).factorial : ℝ) * predChooseSumSeq (m + 1) := by
    rw [hp_m1, hm1_fac, h2m1_fac]; field_simp [hm_ne, hm1_ne, h2m1_ne, hmf_ne, h2m1f_ne]
  rw [hAm_eq, hAm1_eq, hm1_fac, h2m1_fac, h2m_fac] at hA_rel
  field_simp [hm_ne, hm1_ne, h2m1_ne, hmf_ne, h2m1f_ne] at hA_rel ⊢; linarith

private noncomputable def harmonicPredSeq (m : ℕ) : ℝ :=
  2 * (m : ℝ) * ((harmonic (2 * m) : ℝ) - (harmonic m : ℝ))

private lemma harmonicPredSeq_rec {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) * harmonicPredSeq (m + 1) =
      ((m : ℝ) + 1) * harmonicPredSeq m + (m : ℝ) / (2 * (m : ℝ) + 1) := by
  dsimp [harmonicPredSeq]
  have hh2m : (harmonic (2 * (m + 1)) : ℝ) =
      (harmonic (2 * m) : ℝ) + 1 / (2 * (m : ℝ) + 1) + 1 / (2 * (m : ℝ) + 2) := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, harmonic_succ, harmonic_succ,
      Rat.cast_add, Rat.cast_add, Rat.cast_inv, Rat.cast_inv]; push_cast; ring
  have hhm : (harmonic (m + 1) : ℝ) = (harmonic m : ℝ) + 1 / ((m : ℝ) + 1) := by
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv]; push_cast; ring
  rw [hh2m, hhm]; push_cast
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m1_ne : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
  have h2m2_ne : 2 * (m : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hm1_ne, h2m1_ne, h2m2_ne]; ring

/-- Second binomial-ratio sum: for $m \ge 1$,
$$\sum_{j=m}^{2m - 1} \frac{\binom{m}{j - m}}{\binom{2m - 1}{j}} = 2m(H_{2m} - H_m).$$ -/
theorem sum_choose_div_choose_pred {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc m (2 * m - 1), (m.choose (j - m) : ℝ) / ((2 * m - 1).choose j : ℝ) =
      2 * (m : ℝ) * ((harmonic (2 * m) : ℝ) - (harmonic m : ℝ)) := by
  change predChooseSumSeq m = harmonicPredSeq m
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero =>
    simp only [add_zero, predChooseSumSeq, harmonicPredSeq,
      show 2 * 1 - 1 = 1 by omega, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
      Nat.choose_self, Nat.cast_one, div_one, mul_one]
    have hh1 : harmonic 1 = 1 := by rw [← zero_add 1, harmonic_succ, harmonic_zero]; norm_num
    have hh2 : harmonic 2 = 3 / 2 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, harmonic_succ, hh1]; norm_num
    rw [hh2, hh1]; norm_num
  | succ d ih =>
    have hk : 1 ≤ 1 + d := by omega
    have h1 := predChooseSumSeq_rec hk
    have h2 := harmonicPredSeq_rec hk
    rw [ih hk] at h1
    have hne : ((1 + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega]
    exact mul_left_cancel₀ hne (by linarith)

/-! ### Endpoint derivatives of $f_m$ at $0$ and $1$ (lines 628–632) -/

private lemma iteratedDeriv_pow_zero (d j : ℕ) :
    iteratedDeriv j (fun x : ℝ ↦ x ^ d) 0 = if j = d then (d.factorial : ℝ) else 0 := by
  induction j generalizing d with
  | zero => cases d <;> simp
  | succ j ih =>
    have hderiv : deriv (fun x : ℝ ↦ x ^ d) = fun x : ℝ ↦ (d : ℝ) * x ^ (d - 1) := by
      ext x; simp
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ih (d - 1)]
    cases d with
    | zero => simp
    | succ d =>
      simp only [Nat.add_sub_cancel, Nat.succ_inj, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      split_ifs <;> ring

private lemma eval_iterate_derivative_eq_iteratedDeriv' (p : ℝ[X]) (k : ℕ) (x : ℝ) :
    ((derivative^[k]) p).eval x = iteratedDeriv k (fun y ↦ p.eval y) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ, ← _root_.funext ih]
    exact ((derivative^[k] p).hasDerivAt x).deriv.symm

private lemma iteratedDeriv_symmBetaFun_eq_sum_pow (m j : ℕ) (x : ℝ) :
    iteratedDeriv j (symmBetaFun m) x =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) * iteratedDeriv j (fun y : ℝ ↦ y ^ (m + k)) x := by
  have hfn : symmBetaFun m = fun y : ℝ ↦
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * y ^ (m + k) :=
    _root_.funext (symmBetaFun_eq_sum_pow' m)
  have hcd : ∀ k : ℕ, ContDiff ℝ (j : ℕ∞) fun y : ℝ ↦
      (-1 : ℝ) ^ k * (m.choose k : ℝ) * y ^ (m + k) := fun _ ↦ by fun_prop
  rw [hfn, iteratedDeriv_fun_sum fun k _ ↦ (hcd k).contDiffAt]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_const_mul_field]

/-- Higher derivatives $f_m^{(j)}(x)$ vanish identically for $j > 2m$. -/
theorem iteratedDeriv_symmBetaFun_eq_zero_of_gt {m j : ℕ} (hj : 2 * m < j) (x : ℝ) :
    iteratedDeriv j (symmBetaFun m) x = 0 := by
  rw [iteratedDeriv_symmBetaFun_eq_sum_pow]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hpow : iteratedDeriv j (fun y : ℝ ↦ y ^ (m + k)) = 0 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (by omega : m + k < j)
    clear hj
    induction r with
    | zero =>
      have h1 : iteratedDeriv (m + k) (fun y : ℝ ↦ y ^ (m + k)) =
          fun _ : ℝ ↦ ((m + k).factorial : ℝ) := by
        generalize m + k = d
        induction d with
        | zero => ext y; simp
        | succ d ihd =>
          have hderiv : deriv (fun y : ℝ ↦ y ^ (d + 1)) =
              fun y : ℝ ↦ ((d + 1 : ℕ) : ℝ) * y ^ d := by
            ext y; simp
          ext y
          rw [iteratedDeriv_succ', hderiv, iteratedDeriv_const_mul_field, ihd]
          simp [Nat.factorial_succ]
      rw [iteratedDeriv_succ, h1, deriv_const']
      rfl
    | succ r ihr =>
      rw [show m + k + (r + 1) + 1 = (m + k + r + 1) + 1 by omega, iteratedDeriv_succ, ihr]
      exact deriv_const' (0 : ℝ)
  rw [hpow, Pi.zero_apply, mul_zero]

/-- Lower derivatives $f_m^{(j)}(0)$ vanish for $0 \le j < m$. -/
theorem iteratedDeriv_symmBetaFun_zero_of_lt {m j : ℕ} (hj : j < m) :
    iteratedDeriv j (symmBetaFun m) 0 = 0 := by
  rw [iteratedDeriv_symmBetaFun_eq_sum_pow]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [iteratedDeriv_pow_zero, ite_eq_right (by omega : j ≠ m + k), mul_zero]

/-- Derivative values $f_m^{(j)}(0) = (-1)^{m + j} j! \binom{m}{j - m}$ for $m \le j \le 2m$. -/
theorem iteratedDeriv_symmBetaFun_zero {m j : ℕ} (hmj : m ≤ j) (hj2m : j ≤ 2 * m) :
    iteratedDeriv j (symmBetaFun m) 0 =
      (-1 : ℝ) ^ (m + j) * (j.factorial : ℝ) * (m.choose (j - m) : ℝ) := by
  rw [iteratedDeriv_symmBetaFun_eq_sum_pow, Finset.sum_eq_single (j - m)]
  · rw [iteratedDeriv_pow_zero, ite_eq_left (by omega : j = m + (j - m)),
      show m + (j - m) = j by omega]
    have hsign : (-1 : ℝ) ^ (j - m) = (-1 : ℝ) ^ (m + j) := by
      have h1 : (-1 : ℝ) ^ (j - m) * (-1 : ℝ) ^ (2 * m) = (-1 : ℝ) ^ (m + j) := by
        rw [← pow_add, show j - m + 2 * m = m + j by omega]
      rw [neg_one_pow_two_mul', mul_one] at h1; exact h1
    rw [hsign]; ring
  · intro k _ hk_ne
    rw [iteratedDeriv_pow_zero, ite_eq_right (by omega : j ≠ m + k), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma exists_poly_iteratedDeriv_symmBetaFun (m j : ℕ) :
    ∃ P : ℝ[X], iteratedDeriv j (symmBetaFun m) = fun y : ℝ ↦ P.eval y := by
  induction j with
  | zero =>
    refine ⟨X ^ m * (1 - X) ^ m, ?_⟩
    exact _root_.funext fun y ↦ by simp [symmBetaFun_def]
  | succ j ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨derivative P, ?_⟩
    rw [iteratedDeriv_succ, hP]
    exact _root_.funext fun y ↦ (P.hasDerivAt y).deriv

private lemma iteratedDeriv_symmBetaFun_one_sub (m j : ℕ) (x : ℝ) :
    iteratedDeriv j (symmBetaFun m) (1 - x) =
      (-1 : ℝ) ^ j * iteratedDeriv j (symmBetaFun m) x := by
  induction j generalizing x with
  | zero => simp [symmBetaFun_eval_one_sub]
  | succ j ih =>
    obtain ⟨P, hP⟩ := exists_poly_iteratedDeriv_symmBetaFun m j
    have hdiff : Differentiable ℝ (iteratedDeriv j (symmBetaFun m)) := by
      rw [hP]; exact fun y ↦ (P.hasDerivAt y).differentiableAt
    have hd1 : HasDerivAt (fun y : ℝ ↦ iteratedDeriv j (symmBetaFun m) (1 - y))
        (-iteratedDeriv (j + 1) (symmBetaFun m) (1 - x)) x := by
      have hcomp := (hdiff (1 - x)).hasDerivAt.comp x
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
      rw [← iteratedDeriv_succ] at hcomp
      refine hcomp.congr_deriv ?_; ring
    have hd2 : HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ j * iteratedDeriv j (symmBetaFun m) y)
        ((-1 : ℝ) ^ j * iteratedDeriv (j + 1) (symmBetaFun m) x) x := by
      have hmul := (hdiff x).hasDerivAt.const_mul ((-1 : ℝ) ^ j)
      rw [← iteratedDeriv_succ] at hmul; exact hmul
    rw [_root_.funext ih] at hd1
    have huniq := hd1.unique hd2
    rw [pow_succ]; linarith

/-- Lower derivatives $f_m^{(j)}(1)$ vanish for $0 \le j < m$. -/
theorem iteratedDeriv_symmBetaFun_one_of_lt {m j : ℕ} (hj : j < m) :
    iteratedDeriv j (symmBetaFun m) 1 = 0 := by
  have h := iteratedDeriv_symmBetaFun_one_sub m j 0
  rw [sub_zero, iteratedDeriv_symmBetaFun_zero_of_lt hj, mul_zero] at h; exact h

/-- Derivative values $f_m^{(j)}(1) = (-1)^m j! \binom{m}{j - m}$ for $m \le j \le 2m$. -/
theorem iteratedDeriv_symmBetaFun_one {m j : ℕ} (hmj : m ≤ j) (hj2m : j ≤ 2 * m) :
    iteratedDeriv j (symmBetaFun m) 1 =
      (-1 : ℝ) ^ m * (j.factorial : ℝ) * (m.choose (j - m) : ℝ) := by
  have h := iteratedDeriv_symmBetaFun_one_sub m j 0
  rw [sub_zero, iteratedDeriv_symmBetaFun_zero hmj hj2m] at h
  have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (m + j) = (-1 : ℝ) ^ m := by
    rw [← pow_add, show j + (m + j) = m + 2 * j by omega, pow_add,
      neg_one_pow_two_mul', mul_one]
  calc iteratedDeriv j (symmBetaFun m) 1
      = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (m + j)) * (j.factorial : ℝ) * (m.choose (j - m) : ℝ) := by
        linarith
    _ = (-1 : ℝ) ^ m * (j.factorial : ℝ) * (m.choose (j - m) : ℝ) := by rw [hsq]

/-! ### Fractional moments $\mathcal{I}_k^m$ across all four regimes (Theorem 4) -/

/-- The $k$-th fractional moment $\mathcal{I}_k^m = \int_0^1 x^k f_m(\{1/x\})\,dx$ of the
symmetric beta polynomial $f_m(x) = x^m(1 - x)^m$. -/
noncomputable def symmBetaFractionalMoment (k m : ℕ) : ℝ :=
  fractionalMoment k (symmBetaFun m)

/-- Definitional unfolding of `symmBetaFractionalMoment`. -/
theorem symmBetaFractionalMoment_def (k m : ℕ) :
    symmBetaFractionalMoment k m = fractionalMoment k (symmBetaFun m) := rfl

/-- The partial binomial-ratio sum
$p_{m,k} = \sum_{j=m}^k \frac{\binom{m}{j - m}}{\binom{k}{j}}$. -/
noncomputable def partialSymmBetaChooseSum (m k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc m k, (m.choose (j - m) : ℝ) / (k.choose j : ℝ)

/-- Definitional unfolding of `partialSymmBetaChooseSum`. -/
theorem partialSymmBetaChooseSum_def (m k : ℕ) :
    partialSymmBetaChooseSum m k =
      ∑ j ∈ Finset.Icc m k, (m.choose (j - m) : ℝ) / (k.choose j : ℝ) := rfl

private lemma symmBeta_boundary_sum_eq (m k : ℕ) :
    ((k + 1).factorial : ℝ)⁻¹ *
      (∑ j ∈ Finset.range (k + 1),
        ((k - j).factorial : ℝ) *
          (iteratedDeriv j (symmBetaFun m) 0 * alphaSeq (k - j) -
            iteratedDeriv j (symmBetaFun m) 1 * (alphaSeq (k - j) - 1))) =
      ((-1 : ℝ) ^ m / ((k : ℝ) + 1)) *
        (∑ j ∈ Finset.Icc m (min k (2 * m)), (m.choose (j - m) : ℝ) / (k.choose j : ℝ)) -
      2 * ((-1 : ℝ) ^ m / ((k : ℝ) + 1)) *
        ∑ r ∈ Finset.Ico (m / 2) ((min k (2 * m) + 1) / 2),
          (m.choose (2 * r + 1 - m) : ℝ) / (k.choose (2 * r + 1) : ℝ) *
            alphaSeq (k - (2 * r + 1)) := by
  have htrunc : (∑ j ∈ Finset.range (k + 1),
      ((k - j).factorial : ℝ) *
        (iteratedDeriv j (symmBetaFun m) 0 * alphaSeq (k - j) -
          iteratedDeriv j (symmBetaFun m) 1 * (alphaSeq (k - j) - 1))) =
      ∑ j ∈ Finset.Icc m (min k (2 * m)),
        ((k - j).factorial : ℝ) *
          (iteratedDeriv j (symmBetaFun m) 0 * alphaSeq (k - j) -
            iteratedDeriv j (symmBetaFun m) 1 * (alphaSeq (k - j) - 1)) := by
    rw [← Finset.sum_subset (s₁ := Finset.Icc m (min k (2 * m))) (s₂ := Finset.range (k + 1))]
    · intro j hj; rw [Finset.mem_Icc] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j hj hnot; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hnot
      by_cases hjm : j < m
      · rw [iteratedDeriv_symmBetaFun_zero_of_lt hjm, iteratedDeriv_symmBetaFun_one_of_lt hjm]; ring
      · rw [iteratedDeriv_symmBetaFun_eq_zero_of_gt (by omega : 2 * m < j) 0,
          iteratedDeriv_symmBetaFun_eq_zero_of_gt (by omega : 2 * m < j) 1]; ring
  rw [htrunc, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.Icc m (min k (2 * m)),
      ((k + 1).factorial : ℝ)⁻¹ *
        (((k - j).factorial : ℝ) *
          (iteratedDeriv j (symmBetaFun m) 0 * alphaSeq (k - j) -
            iteratedDeriv j (symmBetaFun m) 1 * (alphaSeq (k - j) - 1))) =
        ((-1 : ℝ) ^ m / ((k : ℝ) + 1)) * ((m.choose (j - m) : ℝ) / (k.choose j : ℝ)) +
          ((-1 : ℝ) ^ m / ((k : ℝ) + 1)) * ((m.choose (j - m) : ℝ) / (k.choose j : ℝ)) *
            (((-1 : ℝ) ^ j - 1) * alphaSeq (k - j)) := by
    intro j hj; rw [Finset.mem_Icc] at hj
    rw [iteratedDeriv_symmBetaFun_zero hj.1 (by omega),
      iteratedDeriv_symmBetaFun_one hj.1 (by omega)]
    have hk1_fac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hkc : (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ k)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hjf_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkjf_ne : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkc_ne : (k.choose j : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : j ≤ k)).ne'
    rw [hk1_fac, ← hkc, pow_add (-1) m j]
    field_simp [hk1_ne, hjf_ne, hkjf_ne, hkc_ne]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  have hodd : (∑ j ∈ Finset.Icc m (min k (2 * m)),
      ((-1 : ℝ) ^ m / ((k : ℝ) + 1)) * ((m.choose (j - m) : ℝ) / (k.choose j : ℝ)) *
        (((-1 : ℝ) ^ j - 1) * alphaSeq (k - j))) =
      ∑ r ∈ Finset.Ico (m / 2) ((min k (2 * m) + 1) / 2),
        (-2 * ((-1 : ℝ) ^ m / ((k : ℝ) + 1))) *
          ((m.choose (2 * r + 1 - m) : ℝ) / (k.choose (2 * r + 1) : ℝ) *
            alphaSeq (k - (2 * r + 1))) := by
    refine Finset.sum_bij_ne_zero (fun j _ _ ↦ j / 2) ?_ ?_ ?_ ?_
    · intro j hj hne; rw [Finset.mem_Icc] at hj
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨r, rfl⟩
      · simp [← two_mul] at hne
      · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro j₁ _ hne₁ j₂ _ hne₂ heq
      rcases Nat.even_or_odd j₁ with ⟨t₁, rfl⟩ | ⟨r₁, rfl⟩
      · simp [← two_mul] at hne₁
      · rcases Nat.even_or_odd j₂ with ⟨t₂, rfl⟩ | ⟨r₂, rfl⟩
        · simp [← two_mul] at hne₂
        · omega
    · intro r hr hne; rw [Finset.mem_Ico] at hr
      refine ⟨2 * r + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, by omega⟩
      rw [neg_one_pow_two_mul_add_one']; intro h0; apply hne; linarith
    · intro j _ hne
      rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨r, rfl⟩
      · simp [← two_mul] at hne
      · rw [show (2 * r + 1) / 2 = r by omega, neg_one_pow_two_mul_add_one']; ring
  rw [hodd, ← Finset.mul_sum]; ring

private lemma symmBeta_integral_term_eq_zero {m k : ℕ} (hk : 2 * m ≤ k + 1) :
    ((k + 1).factorial : ℝ)⁻¹ *
      (∫ x in (0 : ℝ)..1,
        iteratedDeriv (k + 2) (symmBetaFun m) x * Real.log (Real.Gamma (x + 1))) = 0 := by
  have h0 : ∀ x : ℝ,
      iteratedDeriv (k + 2) (symmBetaFun m) x * Real.log (Real.Gamma (x + 1)) = 0 := fun x ↦ by
    rw [iteratedDeriv_symmBetaFun_eq_zero_of_gt (by omega : 2 * m < k + 2) x, zero_mul]
  simp_rw [h0]; rw [intervalIntegral.integral_zero, mul_zero]

private lemma symmBeta_integral_term_eq_sum {m k : ℕ} (hk2m : k + 2 ≤ 2 * m) :
    ((k + 1).factorial : ℝ)⁻¹ *
      (∫ x in (0 : ℝ)..1,
        iteratedDeriv (k + 2) (symmBetaFun m) x * Real.log (Real.Gamma (x + 1))) =
      (-1 : ℝ) ^ m * ((k : ℝ) + 2) *
        ∑ j ∈ Finset.Icc (m / 2 + 1) m,
          (m.choose (2 * j - m - 1) : ℝ) * ((2 * j).choose (k + 2) : ℝ) *
            (bernoulliLogGammaShiftSeq (2 * j - k - 2) / (j : ℝ)) := by
  have hderiv := iteratedDeriv_symmBetaFun_eq_sum_bernoulliFun (by omega : 1 ≤ k + 2) hk2m
  have hint : (∫ x in (0 : ℝ)..1,
      iteratedDeriv (k + 2) (symmBetaFun m) x * Real.log (Real.Gamma (x + 1))) =
      (-1 : ℝ) ^ m * ((k + 2).factorial : ℝ) *
        ∑ i ∈ Finset.Icc (max (k + 2) (m + 1)) (2 * m),
          (1 + (-1 : ℝ) ^ i) / (i : ℝ) * (m.choose (i - m - 1) : ℝ) *
            (i.choose (k + 2) : ℝ) * bernoulliLogGammaShiftSeq (i - (k + 2)) := by
    have hfun : (fun x : ℝ ↦
        iteratedDeriv (k + 2) (symmBetaFun m) x * Real.log (Real.Gamma (x + 1))) =
        fun x : ℝ ↦ (-1 : ℝ) ^ m * ((k + 2).factorial : ℝ) *
          ∑ i ∈ Finset.Icc (max (k + 2) (m + 1)) (2 * m),
            ((1 + (-1 : ℝ) ^ i) / (i : ℝ) * (m.choose (i - m - 1) : ℝ) *
              (i.choose (k + 2) : ℝ)) *
              (bernoulliFun (i - (k + 2)) x * Real.log (Real.Gamma (x + 1))) := by
      ext x; rw [hderiv x, mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_bernoulliFun_mul_log_Gamma_add_one]
    · intro i _
      have hii1 : IntervalIntegrable
          (fun x : ℝ ↦ bernoulliFun (i - (k + 2)) x * Real.log (Real.Gamma x)) volume 0 1 :=
        Real.intervalIntegrable_log_Gamma.continuousOn_mul
          (continuous_bernoulliFun _).continuousOn
      have hii2 : IntervalIntegrable
          (fun x : ℝ ↦ bernoulliFun (i - (k + 2)) x * Real.log x) volume 0 1 :=
        intervalIntegral.intervalIntegrable_log'.continuousOn_mul
          (continuous_bernoulliFun _).continuousOn
      refine ((hii1.add hii2).congr_ae ?_).const_mul _
      rw [uIoc_of_le zero_le_one]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have hΓ : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx.1
      rw [Real.Gamma_add_one hx0, Real.log_mul hx0 hΓ.ne']; ring
  have heven : (∑ i ∈ Finset.Icc (max (k + 2) (m + 1)) (2 * m),
      (1 + (-1 : ℝ) ^ i) / (i : ℝ) * (m.choose (i - m - 1) : ℝ) *
        (i.choose (k + 2) : ℝ) * bernoulliLogGammaShiftSeq (i - (k + 2))) =
      ∑ j ∈ Finset.Icc (m / 2 + 1) m,
        (m.choose (2 * j - m - 1) : ℝ) * ((2 * j).choose (k + 2) : ℝ) *
          (bernoulliLogGammaShiftSeq (2 * j - k - 2) / (j : ℝ)) := by
    refine Finset.sum_bij_ne_zero (fun i _ _ ↦ i / 2) ?_ ?_ ?_ ?_
    · intro i hi hne; rw [Finset.mem_Icc] at hi
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨r, rfl⟩
      · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · simp [neg_one_pow_two_mul_add_one'] at hne
    · intro i₁ _ hne₁ i₂ _ hne₂ heq
      rcases Nat.even_or_odd i₁ with ⟨j₁, rfl⟩ | ⟨r₁, rfl⟩
      · rcases Nat.even_or_odd i₂ with ⟨j₂, rfl⟩ | ⟨r₂, rfl⟩
        · omega
        · simp [neg_one_pow_two_mul_add_one'] at hne₂
      · simp [neg_one_pow_two_mul_add_one'] at hne₁
    · intro j hj hne; rw [Finset.mem_Icc] at hj
      have h2j_ge : k + 2 ≤ 2 * j := by
        by_contra hlt; rw [Nat.choose_eq_zero_of_lt (by omega : 2 * j < k + 2)] at hne; simp at hne
      refine ⟨2 * j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, by omega⟩
      have hj_ne : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub : 2 * j - (k + 2) = 2 * j - k - 2 := by omega
      intro h0; apply hne; rw [neg_one_pow_two_mul', hsub] at h0; push_cast at h0
      field_simp [hj_ne] at h0 ⊢; linarith
    · intro i _ hne
      rcases Nat.even_or_odd i with ⟨j, rfl⟩ | ⟨r, rfl⟩
      · have hj_ne : (j : ℝ) ≠ 0 := by
          intro hj0; have : j = 0 := Nat.cast_eq_zero.mp hj0; subst this; simp at hne
        rw [show (j + j) / 2 = j by omega, ← two_mul, neg_one_pow_two_mul',
          show 2 * j - (k + 2) = 2 * j - k - 2 by omega]
        push_cast; field_simp [hj_ne]; ring
      · simp [neg_one_pow_two_mul_add_one'] at hne
  rw [hint, heven]
  have hk2_fac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
  have hk1f_ne : ((k + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hk2_fac]; field_simp [hk1f_ne]

/-- Closed form for $\mathcal{I}_k^m$ when $m \ge 1$ and $k \ge 2m$:
$$\mathcal{I}_k^m = (-1)^m \left(\frac{1}{(k + 1 - m)\binom{k - m}{m}} -
  \frac{2}{k + 1}\sum_{j=\lfloor m/2 \rfloor}^{m - 1}
  \frac{\binom{m}{2j + 1 - m}}{\binom{k}{2j + 1}}\mathrm{Re}\,\zeta(k - 2j)\right).$$ -/
theorem symmBetaFractionalMoment_ge {m k : ℕ} (hm : 1 ≤ m) (hk : 2 * m ≤ k) :
    symmBetaFractionalMoment k m =
      (-1 : ℝ) ^ m *
        (1 / (((k : ℝ) + 1 - (m : ℝ)) * ((k - m).choose m : ℝ)) -
          2 / ((k : ℝ) + 1) *
            ∑ j ∈ Finset.Icc (m / 2) (m - 1),
              (m.choose (2 * j + 1 - m) : ℝ) / (k.choose (2 * j + 1) : ℝ) *
                (riemannZeta ((k : ℂ) - 2 * (j : ℂ))).re) := by
  rw [symmBetaFractionalMoment_def,
    fractionalMoment_eq_of_contDiff k ((contDiff_symmBetaFun m).of_le le_top),
    mul_add, symmBeta_boundary_sum_eq, symmBeta_integral_term_eq_zero (by omega), add_zero]
  have hmin : min k (2 * m) = 2 * m := Nat.min_eq_right hk
  rw [hmin, sum_choose_div_choose_ge hm hk]
  have hsum1 : ((-1 : ℝ) ^ m / ((k : ℝ) + 1)) *
      ((m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) * ((k : ℝ) + 1) /
        ((k + 1 - m).factorial : ℝ)) =
      (-1 : ℝ) ^ m * (1 / (((k : ℝ) + 1 - (m : ℝ)) * ((k - m).choose m : ℝ))) := by
    have hk1m_fac : ((k + 1 - m).factorial : ℝ) =
        ((k : ℝ) + 1 - (m : ℝ)) * ((k - m).factorial : ℝ) := by
      rw [factorial_cast_eq_mul_pred' (by omega : 1 ≤ k + 1 - m),
        show k + 1 - m - 1 = k - m by omega, Nat.cast_sub (by omega : m ≤ k + 1)]
      push_cast; ring
    have hch : ((k - m).choose m : ℝ) * (m.factorial : ℝ) * ((k - 2 * m).factorial : ℝ) =
        ((k - m).factorial : ℝ) := by
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ k - m)
      rw [show k - m - m = k - 2 * m by omega] at h; exact_mod_cast h
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk1m_ne : (k : ℝ) + 1 - (m : ℝ) ≠ 0 := by
      have hle : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : m ≤ k)
      linarith
    have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk2mf_ne : ((k - 2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hkmc_ne : ((k - m).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : m ≤ k - m)).ne'
    rw [hk1m_fac, ← hch]; field_simp [hk1_ne, hk1m_ne, hmf_ne, hk2mf_ne, hkmc_ne]
  have hico : Finset.Ico (m / 2) ((2 * m + 1) / 2) = Finset.Icc (m / 2) (m - 1) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  rw [hsum1, hico]
  have hsum2 : (∑ j ∈ Finset.Icc (m / 2) (m - 1),
      (m.choose (2 * j + 1 - m) : ℝ) / (k.choose (2 * j + 1) : ℝ) *
        alphaSeq (k - (2 * j + 1))) =
      ∑ j ∈ Finset.Icc (m / 2) (m - 1),
        (m.choose (2 * j + 1 - m) : ℝ) / (k.choose (2 * j + 1) : ℝ) *
          (riemannZeta ((k : ℂ) - 2 * (j : ℂ))).re := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [alphaSeq_eq_of_ne_zero (by omega : k - (2 * j + 1) ≠ 0)]
    congr 2; rw [Nat.cast_sub (R := ℂ) (by omega : 2 * j + 1 ≤ k)]; push_cast; ring_nf
  rw [hsum2]; ring

/-- Closed form for $\mathcal{I}_{2m - 1}^m$ when $m \ge 1$:
$$\mathcal{I}_{2m - 1}^m = (-1)^m \left(H_{2m} - H_m - \gamma -
  \frac{1}{m}\sum_{j=\lfloor m/2 \rfloor}^{m - 2}
  \frac{\binom{m}{2j + 1 - m}}{\binom{2m - 1}{2j + 1}}\mathrm{Re}\,\zeta(2m - 1 - 2j)\right).$$ -/
theorem symmBetaFractionalMoment_pred {m : ℕ} (hm : 1 ≤ m) :
    symmBetaFractionalMoment (2 * m - 1) m =
      (-1 : ℝ) ^ m *
        ((harmonic (2 * m) : ℝ) - (harmonic m : ℝ) - Real.eulerMascheroniConstant -
          1 / (m : ℝ) *
            ∑ j ∈ Finset.Ico (m / 2) (m - 1),
              (m.choose (2 * j + 1 - m) : ℝ) / ((2 * m - 1).choose (2 * j + 1) : ℝ) *
                (riemannZeta (2 * (m : ℂ) - 1 - 2 * (j : ℂ))).re) := by
  rw [symmBetaFractionalMoment_def,
    fractionalMoment_eq_of_contDiff (2 * m - 1) ((contDiff_symmBetaFun m).of_le le_top),
    mul_add, symmBeta_boundary_sum_eq, symmBeta_integral_term_eq_zero (by omega), add_zero]
  have hmin : min (2 * m - 1) (2 * m) = 2 * m - 1 := Nat.min_eq_left (by omega)
  rw [hmin, sum_choose_div_choose_pred hm]
  have hcast_k : (((2 * m - 1 : ℕ) : ℝ) + 1) = 2 * (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]; push_cast; ring
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum1 : ((-1 : ℝ) ^ m / (((2 * m - 1 : ℕ) : ℝ) + 1)) *
      (2 * (m : ℝ) * ((harmonic (2 * m) : ℝ) - (harmonic m : ℝ))) =
      (-1 : ℝ) ^ m * ((harmonic (2 * m) : ℝ) - (harmonic m : ℝ)) := by
    rw [hcast_k]; field_simp [hm_ne]
  have hico : Finset.Ico (m / 2) ((2 * m - 1 + 1) / 2) =
      insert (m - 1) (Finset.Ico (m / 2) (m - 1)) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnotmem : m - 1 ∉ Finset.Ico (m / 2) (m - 1) := by simp
  rw [hsum1, hico, Finset.sum_insert hnotmem, hcast_k]
  have hlast : (m.choose (2 * (m - 1) + 1 - m) : ℝ) / ((2 * m - 1).choose (2 * (m - 1) + 1) : ℝ) *
      alphaSeq (2 * m - 1 - (2 * (m - 1) + 1)) = (m : ℝ) * Real.eulerMascheroniConstant := by
    have h1 : 2 * (m - 1) + 1 - m = m - 1 := by omega
    have h2 : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
    rw [h1, h2, Nat.sub_self, Nat.choose_self,
      Nat.choose_symm_of_eq_add (show m = (m - 1) + 1 by omega),
      Nat.choose_one_right, alphaSeq_zero]
    simp
  rw [hlast]
  have hrest : (∑ j ∈ Finset.Ico (m / 2) (m - 1),
      (m.choose (2 * j + 1 - m) : ℝ) / ((2 * m - 1).choose (2 * j + 1) : ℝ) *
        alphaSeq (2 * m - 1 - (2 * j + 1))) =
      ∑ j ∈ Finset.Ico (m / 2) (m - 1),
        (m.choose (2 * j + 1 - m) : ℝ) / ((2 * m - 1).choose (2 * j + 1) : ℝ) *
          (riemannZeta (2 * (m : ℂ) - 1 - 2 * (j : ℂ))).re := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    rw [alphaSeq_eq_of_ne_zero (by omega : 2 * m - 1 - (2 * j + 1) ≠ 0)]
    congr 2; rw [Nat.cast_sub (R := ℂ) (by omega : 2 * j + 1 ≤ 2 * m - 1),
      Nat.cast_sub (R := ℂ) (by omega : 1 ≤ 2 * m)]; push_cast; ring_nf
  rw [hrest]; field_simp [hm_ne]; ring

/-- Closed form for $\mathcal{I}_k^m$ when $m \ge 1$ and $m \le k \le 2m - 2$:
$$\mathcal{I}_k^m = \frac{(-1)^m}{k + 1}\left(p_{m,k} -
  2\sum_{j=\lfloor m/2 \rfloor}^{\lfloor k/2 \rfloor - 1}
  \frac{\binom{m}{2j + 1 - m}}{\binom{k}{2j + 1}}\mathrm{Re}\,\zeta(k - 2j) -
  2\gamma\binom{m}{2m - k}\delta\bigl((k + 1)/2, \lfloor (k + 1)/2 \rfloor\bigr)\right) +
  (-1)^m(k + 2)\sum_{j=\lfloor m/2 \rfloor + 1}^m
  \binom{m}{2j - m - 1}\binom{2j}{k + 2}\frac{b_{2j - k - 2}}{j}.$$ -/
theorem symmBetaFractionalMoment_between {m k : ℕ} (_hm : 1 ≤ m) (hmk : m ≤ k)
    (hk2m : k + 2 ≤ 2 * m) :
    symmBetaFractionalMoment k m =
      (-1 : ℝ) ^ m / ((k : ℝ) + 1) *
        (partialSymmBetaChooseSum m k -
          2 * ∑ j ∈ Finset.Icc (m / 2) (k / 2 - 1),
            (m.choose (2 * j + 1 - m) : ℝ) / (k.choose (2 * j + 1) : ℝ) *
              (riemannZeta ((k : ℂ) - 2 * (j : ℂ))).re -
          2 * Real.eulerMascheroniConstant * (m.choose (2 * m - k) : ℝ) *
            (if Even (k + 1) then (1 : ℝ) else 0)) +
      (-1 : ℝ) ^ m * ((k : ℝ) + 2) *
        ∑ j ∈ Finset.Icc (m / 2 + 1) m,
          (m.choose (2 * j - m - 1) : ℝ) * ((2 * j).choose (k + 2) : ℝ) *
            (bernoulliLogGammaShiftSeq (2 * j - k - 2) / (j : ℝ)) := by
  have hk_pos : 1 ≤ k := by omega
  rw [symmBetaFractionalMoment_def,
    fractionalMoment_eq_of_contDiff k ((contDiff_symmBetaFun m).of_le le_top),
    mul_add, symmBeta_boundary_sum_eq, symmBeta_integral_term_eq_sum hk2m]
  congr 1
  have hmin : min k (2 * m) = k := Nat.min_eq_left (by omega)
  rw [hmin, ← partialSymmBetaChooseSum_def]
  rcases Nat.even_or_odd (k + 1) with hev | hodd
  · have hk_odd : Odd k := Nat.odd_iff.mpr (by obtain ⟨t, ht⟩ := hev; omega)
    obtain ⟨q, rfl⟩ := hk_odd
    have hico : Finset.Ico (m / 2) ((2 * q + 1 + 1) / 2) =
        insert q (Finset.Icc (m / 2) ((2 * q + 1) / 2 - 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    have hnotmem : q ∉ Finset.Icc (m / 2) ((2 * q + 1) / 2 - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hico, Finset.sum_insert hnotmem, ite_eq_left hev]
    have hq_term : (m.choose (2 * q + 1 - m) : ℝ) / ((2 * q + 1).choose (2 * q + 1) : ℝ) *
        alphaSeq (2 * q + 1 - (2 * q + 1)) =
        Real.eulerMascheroniConstant * (m.choose (2 * m - (2 * q + 1)) : ℝ) := by
      rw [Nat.sub_self, alphaSeq_zero, Nat.choose_self, Nat.cast_one, div_one,
        Nat.choose_symm_of_eq_add (show m = (2 * q + 1 - m) + (2 * m - (2 * q + 1)) by omega)]
      ring
    have hrest : (∑ j ∈ Finset.Icc (m / 2) ((2 * q + 1) / 2 - 1),
        (m.choose (2 * j + 1 - m) : ℝ) / ((2 * q + 1).choose (2 * j + 1) : ℝ) *
          alphaSeq (2 * q + 1 - (2 * j + 1))) =
        ∑ j ∈ Finset.Icc (m / 2) ((2 * q + 1) / 2 - 1),
          (m.choose (2 * j + 1 - m) : ℝ) / ((2 * q + 1).choose (2 * j + 1) : ℝ) *
            (riemannZeta (((2 * q + 1 : ℕ) : ℂ) - 2 * (j : ℂ))).re := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [alphaSeq_eq_of_ne_zero (by omega : 2 * q + 1 - (2 * j + 1) ≠ 0)]
      congr 2; rw [Nat.cast_sub (R := ℂ) (by omega : 2 * j + 1 ≤ 2 * q + 1)]; push_cast; ring_nf
    rw [hq_term, hrest]; ring
  · have hnot_ev : ¬Even (k + 1) := Nat.not_even_iff_odd.mpr hodd
    have hk_even : Even k := Nat.even_iff.mpr (by obtain ⟨t, ht⟩ := hodd; omega)
    obtain ⟨q, hq_eq⟩ := hk_even
    have hk_eq : k = 2 * q := by omega
    subst hk_eq
    have hico : Finset.Ico (m / 2) ((2 * q + 1) / 2) = Finset.Icc (m / 2) ((2 * q) / 2 - 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [hico, ite_eq_right hnot_ev]
    have hrest : (∑ j ∈ Finset.Icc (m / 2) ((2 * q) / 2 - 1),
        (m.choose (2 * j + 1 - m) : ℝ) / ((2 * q).choose (2 * j + 1) : ℝ) *
          alphaSeq (2 * q - (2 * j + 1))) =
        ∑ j ∈ Finset.Icc (m / 2) ((2 * q) / 2 - 1),
          (m.choose (2 * j + 1 - m) : ℝ) / ((2 * q).choose (2 * j + 1) : ℝ) *
            (riemannZeta (((2 * q : ℕ) : ℂ) - 2 * (j : ℂ))).re := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [alphaSeq_eq_of_ne_zero (by omega : 2 * q - (2 * j + 1) ≠ 0)]
      congr 2; rw [Nat.cast_sub (R := ℂ) (by omega : 2 * j + 1 ≤ 2 * q)]; push_cast; ring_nf
    rw [hrest]; ring

/-- Closed form for $\mathcal{I}_k^m$ when $m \ge 1$ and $0 \le k \le m - 1$:
$$\mathcal{I}_k^m = (-1)^m(k + 2)\sum_{j=\lfloor m/2 \rfloor + 1}^m
  \binom{m}{2j - m - 1}\binom{2j}{k + 2}\frac{b_{2j - k - 2}}{j}.$$ -/
theorem symmBetaFractionalMoment_lt {m k : ℕ} (hm : 1 ≤ m) (hk : k + 1 ≤ m) :
    symmBetaFractionalMoment k m =
      (-1 : ℝ) ^ m * ((k : ℝ) + 2) *
        ∑ j ∈ Finset.Icc (m / 2 + 1) m,
          (m.choose (2 * j - m - 1) : ℝ) * ((2 * j).choose (k + 2) : ℝ) *
            (bernoulliLogGammaShiftSeq (2 * j - k - 2) / (j : ℝ)) := by
  have hk2m : k + 2 ≤ 2 * m := by omega
  rw [symmBetaFractionalMoment_def,
    fractionalMoment_eq_of_contDiff k ((contDiff_symmBetaFun m).of_le le_top),
    mul_add, symmBeta_integral_term_eq_sum hk2m]
  have hb0 : (∑ j ∈ Finset.range (k + 1),
      ((k - j).factorial : ℝ) *
        (iteratedDeriv j (symmBetaFun m) 0 * alphaSeq (k - j) -
          iteratedDeriv j (symmBetaFun m) 1 * (alphaSeq (k - j) - 1))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [iteratedDeriv_symmBetaFun_zero_of_lt (by omega : j < m),
      iteratedDeriv_symmBetaFun_one_of_lt (by omega : j < m)]; ring
  rw [hb0, mul_zero, zero_add]

end Papers.arxiv_2110_11643
