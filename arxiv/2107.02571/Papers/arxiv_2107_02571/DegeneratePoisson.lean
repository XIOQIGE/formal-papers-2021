module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dmitry V. Dolgy, Dae san Kim,
   Hye Kyung Kim, Seong Ho Park, "A note on degenerate generalized Laguerre polynomials and Lah
   numbers", arXiv:2107.02571, https://arxiv.org/abs/2107.02571. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Papers.arxiv_2107_02571.Derivatives
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Degenerate Poisson Random Variables and Falling Factorial Moments

Formalization of Section 3 of Kim, Dolgy, Kim, Kim, and Park, *A note on degenerate generalized
Laguerre polynomials and Lah numbers* (`arXiv:2107.02571`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_02571.hasSum_descFactorial_mul_poissonPMF`,
  `Papers.arxiv_2107_02571.tsum_descFactorial_mul_poissonPMF`,
  `Papers.arxiv_2107_02571.integral_descFactorial_poissonMeasure`: falling factorial moments
  $\mathbb{E}[(X)_n] = \alpha^n$ of the classical Poisson distribution (`poissonMeasure`).
- `Papers.arxiv_2107_02571.hasSum_choose_mul_poissonPMF`,
  `Papers.arxiv_2107_02571.tsum_choose_mul_poissonPMF`,
  `Papers.arxiv_2107_02571.integral_choose_poissonMeasure`: binomial moments
  $\mathbb{E}[\binom{X}{n}] = \alpha^n / n!$ of the classical Poisson distribution.
- `Papers.arxiv_2107_02571.degPoissonWeight`,
  `Papers.arxiv_2107_02571.hasSum_degPoissonWeight_one`,
  `Papers.arxiv_2107_02571.degenerateDescFactorial_one_nonneg_of_nonpos`,
  `Papers.arxiv_2107_02571.degenerateDescFactorial_one_nonneg_of_inv_nat`,
  `Papers.arxiv_2107_02571.degPoissonPMF`,
  `Papers.arxiv_2107_02571.degPoissonPMFNonpos`,
  `Papers.arxiv_2107_02571.degPoissonPMFInvNat`: degenerate Poisson weights and genuine
  `PMF ℕ` probability distributions on the non-negativity regimes $\lambda \le 0$ (for
  $|\lambda \alpha| < 1$) and $\lambda = 1 / N$ with $N \ge 1$ (for all $\alpha \ge 0$).
- `Papers.arxiv_2107_02571.hasSum_descFactorial_mul_degPoissonWeight`,
  `Papers.arxiv_2107_02571.tsum_descFactorial_mul_degPoissonWeight`,
  `Papers.arxiv_2107_02571.integral_descFactorial_degPoissonPMF`: falling factorial moments
  $\mathbb{E}[(X_\lambda)_n] = \alpha^n (1)_{n,\lambda} (1 + \alpha \lambda)^{-n}$ of the
  degenerate Poisson distribution.
- `Papers.arxiv_2107_02571.sum_lahNumber_mul_tsum_degPoissonWeight`,
  `Papers.arxiv_2107_02571.sum_lahNumber_mul_integral_degPoissonPMF`,
  `Papers.arxiv_2107_02571.iteratedDeriv_degenerateExp_one_div_eq_lah_tsum`,
  `Papers.arxiv_2107_02571.iteratedDeriv_degenerateExp_one_div_eq_lah_integral`: probabilistic
  identities deriving the higher-order derivative of $e_\lambda(1/\alpha)$ from degenerate Poisson
  falling factorial moments.
- `Papers.arxiv_2107_02571.exists_degPoisson_witness`,
  `Papers.arxiv_2107_02571.exists_degPoissonInvNat_witness`,
  `Papers.arxiv_2107_02571.exists_degPoissonWeight_neg_witness`: concrete non-vacuity and
  guard-sharpness witnesses.

## Source correspondence

Corresponds to `main.tex`, Section 3 (`Degenerate Poisson random
variables`, lines 285--316):

- Lines 286--297: `hasSum_descFactorial_mul_poissonPMF`, `tsum_descFactorial_mul_poissonPMF`,
  `integrable_descFactorial_poissonMeasure`, `integral_descFactorial_poissonMeasure`,
  `hasSum_choose_mul_poissonPMF`, `tsum_choose_mul_poissonPMF`,
  `integrable_choose_poissonMeasure`, `integral_choose_poissonMeasure`.
- Lines 298--301: `degPoissonWeight`, `degPoissonWeight_def`, `degPoissonWeight_zero_left`,
  `hasSum_degPoissonWeight_one`, `tsum_degPoissonWeight_one`,
  `degenerateDescFactorial_one_nonneg_of_nonpos`, `degenerateDescFactorial_one_nonneg_of_inv_nat`,
  `degPoissonPMF`, `degPoissonPMFNonpos`, `degPoissonPMFInvNat`.
- Lines 302--309, Eq. (20): `hasSum_descFactorial_mul_degPoissonWeight`,
  `tsum_descFactorial_mul_degPoissonWeight`, `integrable_descFactorial_degPoissonPMF`,
  `integral_descFactorial_degPoissonPMF`, `exists_degPoisson_witness`,
  `exists_degPoissonInvNat_witness`, `exists_degPoissonWeight_neg_witness`.
- Lines 310--316: `tsum_descFactorial_div_factorial_mul_inv_pow`,
  `sum_lahNumber_mul_tsum_degPoissonWeight`, `sum_lahNumber_mul_integral_degPoissonPMF`,
  `iteratedDeriv_degenerateExp_one_div_eq_lah_tsum`,
  `iteratedDeriv_degenerateExp_one_div_eq_lah_integral`.
-/

namespace Papers.arxiv_2107_02571

@[expose] public section

open MeasureTheory ProbabilityTheory Real Finset
open scoped NNReal ENNReal Nat

/-! ### Classical Poisson falling factorial and binomial moments -/

section ClassicalPoisson

/-- Convergent series form of the $n$-th falling factorial moment of the classical Poisson
weights with parameter $\alpha \in \mathbb{R}$:
$\sum_{k=0}^{\infty} (k)_n\, e^{-\alpha} \frac{\alpha^k}{k!} = \alpha^n$. -/
theorem hasSum_descFactorial_mul_poissonPMF (α : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k.descFactorial n : ℝ) * (Real.exp (-α) * α ^ k / (k ! : ℝ)))
      (α ^ n) := by
  have hshift :
      HasSum (fun m : ℕ ↦
          ((m + n).descFactorial n : ℝ) * (Real.exp (-α) * α ^ (m + n) / ((m + n)! : ℝ)))
        (α ^ n) := by
    have hexp : HasSum (fun m : ℕ ↦ α ^ m / (m ! : ℝ)) (Real.exp α) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp α
    have hmul := hexp.mul_left (Real.exp (-α) * α ^ n)
    have hlim : Real.exp (-α) * α ^ n * Real.exp α = α ^ n := by
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [hlim] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    have hfac : (m ! : ℝ) * ((m + n).descFactorial n : ℝ) = ((m + n)! : ℝ) := by
      have h := Nat.factorial_mul_descFactorial (Nat.le_add_left n m)
      rw [Nat.add_sub_cancel] at h
      exact_mod_cast h
    have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hmn0 : ((m + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + n))
    rw [pow_add, mul_comm (α ^ m) (α ^ n)]
    field_simp [hm0, hmn0]
    rw [← hfac]
    ring
  have hzero :
      ∑ k ∈ Finset.range n,
          (k.descFactorial n : ℝ) * (Real.exp (-α) * α ^ k / (k ! : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hk)]
  rw [← hasSum_nat_add_iff' n, hzero, sub_zero]
  exact hshift

/-- Integrability of $k \mapsto (k)_n$ with respect to `ProbabilityTheory.poissonMeasure α`. -/
theorem integrable_descFactorial_poissonMeasure (α : ℝ≥0) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k.descFactorial n : ℝ)) (poissonMeasure α) := by
  rw [integrable_poissonMeasure_iff]
  refine (hasSum_descFactorial_mul_poissonPMF (α : ℝ) n).summable.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm]

/-- Expectation of the $n$-th falling factorial $(X)_n$ under `ProbabilityTheory.poissonMeasure α`:
$\int k^{\underline{n}}\,\mathrm{d}\mathrm{Po}(\alpha)(k) = \alpha^n$. -/
theorem integral_descFactorial_poissonMeasure (α : ℝ≥0) (n : ℕ) :
    ∫ k : ℕ, (k.descFactorial n : ℝ) ∂poissonMeasure α = (α : ℝ) ^ n := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul, mul_comm (Real.exp (-(α : ℝ)) * (α : ℝ) ^ _ / (_ ! : ℝ))]
  exact (hasSum_descFactorial_mul_poissonPMF (α : ℝ) n).tsum_eq

/-- `tsum` form of the $n$-th falling factorial moment of the classical Poisson weights for
$\alpha \ge 0$. -/
theorem tsum_descFactorial_mul_poissonPMF {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    ∑' k : ℕ, (k.descFactorial n : ℝ) * (Real.exp (-α) * α ^ k / (k ! : ℝ)) = α ^ n := by
  lift α to ℝ≥0 using hα
  simpa [smul_eq_mul, mul_comm] using
    (integral_poissonMeasure α (fun k ↦ (k.descFactorial n : ℝ))).symm.trans
      (integral_descFactorial_poissonMeasure α n)

/-- Convergent series form of the $n$-th binomial moment of the classical Poisson weights:
$\sum_{k=0}^{\infty} \binom{k}{n} e^{-\alpha} \frac{\alpha^k}{k!} = \frac{\alpha^n}{n!}$. -/
theorem hasSum_choose_mul_poissonPMF (α : ℝ) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k.choose n : ℝ) * (Real.exp (-α) * α ^ k / (k ! : ℝ)))
      (α ^ n / (n ! : ℝ)) := by
  have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hmul := (hasSum_descFactorial_mul_poissonPMF α n).mul_left (n ! : ℝ)⁻¹
  rw [inv_mul_eq_div] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  have hch : (k.descFactorial n : ℝ) = (n ! : ℝ) * (k.choose n : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k n
  rw [hch]
  field_simp [hn0]

/-- Integrability of $k \mapsto \binom{k}{n}$ with respect to `ProbabilityTheory.poissonMeasure α`.
-/
theorem integrable_choose_poissonMeasure (α : ℝ≥0) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k.choose n : ℝ)) (poissonMeasure α) := by
  rw [integrable_poissonMeasure_iff]
  refine (hasSum_choose_mul_poissonPMF (α : ℝ) n).summable.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm]

/-- Expectation of $\binom{X}{n}$ under `ProbabilityTheory.poissonMeasure α`:
$\int \binom{k}{n}\,\mathrm{d}\mathrm{Po}(\alpha)(k) = \frac{\alpha^n}{n!}$. -/
theorem integral_choose_poissonMeasure (α : ℝ≥0) (n : ℕ) :
    ∫ k : ℕ, (k.choose n : ℝ) ∂poissonMeasure α = (α : ℝ) ^ n / (n ! : ℝ) := by
  rw [integral_poissonMeasure]
  simp_rw [smul_eq_mul, mul_comm (Real.exp (-(α : ℝ)) * (α : ℝ) ^ _ / (_ ! : ℝ))]
  exact (hasSum_choose_mul_poissonPMF (α : ℝ) n).tsum_eq

/-- `tsum` form of the $n$-th binomial moment of the classical Poisson weights for
$\alpha \ge 0$. -/
theorem tsum_choose_mul_poissonPMF {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    ∑' k : ℕ, (k.choose n : ℝ) * (Real.exp (-α) * α ^ k / (k ! : ℝ)) = α ^ n / (n ! : ℝ) := by
  lift α to ℝ≥0 using hα
  simpa [smul_eq_mul, mul_comm] using
    (integral_poissonMeasure α (fun k ↦ (k.choose n : ℝ))).symm.trans
      (integral_choose_poissonMeasure α n)

end ClassicalPoisson

/-! ### Degenerate Poisson weights and probability mass functions -/

section DegeneratePoissonWeight

/-- Positivity of $e_\lambda^x(t)$ on the half-line $1 + \lambda t > 0$. -/
theorem degenerateExp_pos {lam x t : ℝ} (hpos : 0 < 1 + lam * t) :
    0 < Real.degenerateExp lam x t := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [Real.exp_pos]
  · rw [Real.degenerateExp_of_ne_zero hlam]
    exact Real.rpow_pos_of_pos hpos _

/-- Nonvanishing of $e_\lambda^x(t)$ on the half-line $1 + \lambda t > 0$. -/
theorem degenerateExp_ne_zero {lam x t : ℝ} (hpos : 0 < 1 + lam * t) :
    Real.degenerateExp lam x t ≠ 0 :=
  (degenerateExp_pos hpos).ne'

private lemma degenerateDescFactorial_add_nat {A : Type*} [CommRing A] (lam x : A) (n m : ℕ) :
    degenerateDescFactorial lam x (n + m) =
      degenerateDescFactorial lam x n * degenerateDescFactorial lam (x - (n : A) * lam) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, degenerateDescFactorial_succ, degenerateDescFactorial_succ, ih]
    push_cast
    ring

private lemma degenerateDescFactorial_one_natCast (M m : ℕ) :
    degenerateDescFactorial (1 : ℝ) (M : ℝ) m = (M.descFactorial m : ℝ) := by
  rw [degenerateDescFactorial_def, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  rcases le_or_gt m M with hm | hm
  · refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkM : k ≤ M := (Finset.mem_range.mp hk).le.trans hm
    rw [mul_one, Nat.cast_sub hkM]
  · have hzero1 : ∏ k ∈ Finset.range m, ((M : ℝ) - (k : ℝ) * 1) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
      simp
    have hzero2 : ∏ x ∈ Finset.range m, ((M - x : ℕ) : ℝ) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hm) ?_
      simp
    rw [hzero1, hzero2]

/-- The degenerate Poisson weight
$p_\lambda(i; \alpha) = e_\lambda^{-1}(\alpha) \frac{\alpha^i}{i!} (1)_{i, \lambda}$. -/
noncomputable def degPoissonWeight (lam α : ℝ) (i : ℕ) : ℝ :=
  (Real.degenerateExp lam 1 α)⁻¹ * (α ^ i / (i ! : ℝ)) * degenerateDescFactorial lam 1 i

/-- Unfolding identity for `degPoissonWeight`. -/
theorem degPoissonWeight_def (lam α : ℝ) (i : ℕ) :
    degPoissonWeight lam α i =
      (Real.degenerateExp lam 1 α)⁻¹ * (α ^ i / (i ! : ℝ)) *
        degenerateDescFactorial lam 1 i := rfl

/-- Specialization at $\lambda = 0$: `degPoissonWeight 0 α i` recovers the classical Poisson
weight $e^{-\alpha} \alpha^i / i!$. -/
@[simp, grind =]
theorem degPoissonWeight_zero_left (α : ℝ) (i : ℕ) :
    degPoissonWeight 0 α i = Real.exp (-α) * α ^ i / (i ! : ℝ) := by
  rw [degPoissonWeight_def, Real.degenerateExp_zero_left, one_mul, ← Real.exp_neg,
    degenerateDescFactorial_zero_left, one_pow, mul_one, mul_div_assoc]

/-- The degenerate Poisson weights sum to $1$ on the convergence domain $|\lambda \alpha| < 1$. -/
theorem hasSum_degPoissonWeight_one {lam α : ℝ} (hdom : |lam * α| < 1) :
    HasSum (degPoissonWeight lam α) 1 := by
  have hpos : 0 < 1 + lam * α := by linarith [(abs_lt.mp hdom).1]
  have he0 : Real.degenerateExp lam 1 α ≠ 0 := degenerateExp_ne_zero hpos
  have hsum := (Real.hasSum_degenerateExp (x := 1) hdom).mul_left (Real.degenerateExp lam 1 α)⁻¹
  rw [inv_mul_cancel₀ he0] at hsum
  refine hsum.congr_fun fun i ↦ ?_
  rw [degPoissonWeight_def]
  ring

/-- `tsum` form: $\sum_{i=0}^{\infty} p_\lambda(i; \alpha) = 1$ when $|\lambda \alpha| < 1$. -/
theorem tsum_degPoissonWeight_one {lam α : ℝ} (hdom : |lam * α| < 1) :
    ∑' i : ℕ, degPoissonWeight lam α i = 1 :=
  (hasSum_degPoissonWeight_one hdom).tsum_eq

/-- For $\lambda \le 0$, every degenerate falling factorial $(1)_{i, \lambda}$ is nonnegative. -/
theorem degenerateDescFactorial_one_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (i : ℕ) :
    0 ≤ degenerateDescFactorial lam 1 i := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_nonneg fun k _ ↦ ?_
  have hkl : (k : ℝ) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hlam
  linarith

/-- For $\lambda = 1 / N$ with $N \ge 1$, the degenerate falling factorial $(1)_{i, \lambda}$
vanishes for all $i > N$. -/
theorem degenerateDescFactorial_one_eq_zero_of_inv_nat {N : ℕ} (hN : 1 ≤ N)
    {lam : ℝ} (hlam : lam = 1 / (N : ℝ)) {i : ℕ} (hi : N < i) :
    degenerateDescFactorial lam 1 i = 0 := by
  rw [degenerateDescFactorial_def]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr hi) ?_
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hlam, mul_one_div, div_self hN0, sub_self]

/-- For $\lambda = 1 / N$ with $N \ge 1$, every degenerate falling factorial $(1)_{i, \lambda}$
is nonnegative. -/
theorem degenerateDescFactorial_one_nonneg_of_inv_nat {N : ℕ} (hN : 1 ≤ N)
    {lam : ℝ} (hlam : lam = 1 / (N : ℝ)) (i : ℕ) :
    0 ≤ degenerateDescFactorial lam 1 i := by
  rcases le_or_gt i N with hi | hi
  · rw [degenerateDescFactorial_def]
    refine Finset.prod_nonneg fun k hk ↦ ?_
    have hkN : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr ((Finset.mem_range.mp hk).le.trans hi)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hkl : (k : ℝ) * lam ≤ 1 := by
      rw [hlam, mul_one_div, div_le_one hNpos]
      exact hkN
    linarith
  · rw [degenerateDescFactorial_one_eq_zero_of_inv_nat hN hlam hi]

/-- Nonnegativity of `degPoissonWeight lam α i` whenever $1 + \lambda \alpha > 0$, $\alpha \ge 0$,
and $(1)_{i, \lambda} \ge 0$. -/
theorem degPoissonWeight_nonneg {lam α : ℝ} (hpos : 0 < 1 + lam * α) (hα : 0 ≤ α)
    {i : ℕ} (hnn : 0 ≤ degenerateDescFactorial lam 1 i) :
    0 ≤ degPoissonWeight lam α i := by
  rw [degPoissonWeight_def]
  have hepos : 0 < Real.degenerateExp lam 1 α := degenerateExp_pos hpos
  positivity

/-- Vanishing of `degPoissonWeight (1 / N) α i` for $i > N$ when $N \ge 1$. -/
theorem degPoissonWeight_eq_zero_of_inv_nat {N : ℕ} (hN : 1 ≤ N) {lam : ℝ}
    (hlam : lam = 1 / (N : ℝ)) (α : ℝ) {i : ℕ} (hi : N < i) :
    degPoissonWeight lam α i = 0 := by
  rw [degPoissonWeight_def, degenerateDescFactorial_one_eq_zero_of_inv_nat hN hlam hi, mul_zero]

/-- Nonnegativity of `degPoissonWeight (1 / N) α i` for all $\alpha \ge 0$ and $N \ge 1$. -/
theorem degPoissonWeight_nonneg_of_inv_nat {N : ℕ} (hN : 1 ≤ N) {lam α : ℝ}
    (hlam : lam = 1 / (N : ℝ)) (hα : 0 ≤ α) (i : ℕ) :
    0 ≤ degPoissonWeight lam α i := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpos : 0 < 1 + lam * α := by
    rw [hlam]
    positivity
  exact degPoissonWeight_nonneg hpos hα (degenerateDescFactorial_one_nonneg_of_inv_nat hN hlam i)

private lemma sum_degFactorial_inv_nat_eq_pow {N M : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    ∑ m ∈ Finset.range (M + 1),
        degenerateDescFactorial (1 / (N : ℝ)) ((M : ℝ) * (1 / (N : ℝ))) m *
          (α ^ m / (m ! : ℝ)) =
      (1 + (1 / (N : ℝ)) * α) ^ M := by
  have hterm : ∀ m ∈ Finset.range (M + 1),
      degenerateDescFactorial (1 / (N : ℝ)) ((M : ℝ) * (1 / (N : ℝ))) m *
          (α ^ m / (m ! : ℝ)) =
        ((1 / (N : ℝ)) * α) ^ m * (1 : ℝ) ^ (M - m) * (M.choose m : ℝ) := by
    intro m _
    have hscale :
        degenerateDescFactorial (1 / (N : ℝ)) ((M : ℝ) * (1 / (N : ℝ))) m =
          (1 / (N : ℝ)) ^ m * (M.descFactorial m : ℝ) := by
      have h := pow_mul_degenerateDescFactorial (1 / (N : ℝ)) (1 : ℝ) (M : ℝ) m
      rw [mul_one, degenerateDescFactorial_one_natCast, mul_comm (1 / (N : ℝ)) (M : ℝ)] at h
      exact h.symm
    have hdesc : (M.descFactorial m : ℝ) = (m ! : ℝ) * (M.choose m : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M m
    have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [hscale, hdesc, mul_pow, one_pow, mul_one]
    field_simp [hm0]
  rw [Finset.sum_congr rfl hterm, ← add_pow ((1 / (N : ℝ)) * α) (1 : ℝ) M, add_comm]

private lemma degenerateExp_inv_nat_eq_pow {N : ℕ} (hN : 1 ≤ N) (M : ℕ) (α : ℝ) :
    Real.degenerateExp (1 / (N : ℝ)) ((M : ℝ) * (1 / (N : ℝ))) α =
      (1 + (1 / (N : ℝ)) * α) ^ M := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlam : (1 / (N : ℝ)) ≠ 0 := one_div_ne_zero hN0
  rw [Real.degenerateExp_of_ne_zero hlam, mul_div_cancel_right₀ _ hlam, Real.rpow_natCast]

/-- For $\lambda = 1 / N$ with $N \ge 1$ and any $\alpha \ge 0$, `degPoissonWeight lam α` has
finite support inside $\{0, \dots, N\}$ and sums to $1$. -/
theorem hasSum_degPoissonWeight_one_of_inv_nat {N : ℕ} (hN : 1 ≤ N) {lam α : ℝ}
    (hlam : lam = 1 / (N : ℝ)) (hα : 0 ≤ α) :
    HasSum (degPoissonWeight lam α) 1 := by
  subst hlam
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hpos : 0 < 1 + (1 / (N : ℝ)) * α := by positivity
  have he0 : Real.degenerateExp (1 / (N : ℝ)) 1 α ≠ 0 := degenerateExp_ne_zero hpos
  have hsum : ∑ i ∈ Finset.range (N + 1), degPoissonWeight (1 / (N : ℝ)) α i = 1 := by
    have h1 : (1 : ℝ) = (N : ℝ) * (1 / (N : ℝ)) := by field_simp [hN0]
    have hbase := sum_degFactorial_inv_nat_eq_pow (N := N) (M := N) hN α
    have hexp := degenerateExp_inv_nat_eq_pow (N := N) hN N α
    rw [← h1] at hbase hexp
    have hsum_eq :
        ∑ i ∈ Finset.range (N + 1), degPoissonWeight (1 / (N : ℝ)) α i =
          (Real.degenerateExp (1 / (N : ℝ)) 1 α)⁻¹ *
            ∑ i ∈ Finset.range (N + 1),
              degenerateDescFactorial (1 / (N : ℝ)) 1 i * (α ^ i / (i ! : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [degPoissonWeight_def]
      ring
    rw [hsum_eq, hbase, ← hexp, inv_mul_cancel₀ he0]
  have hfin :
      HasSum (degPoissonWeight (1 / (N : ℝ)) α)
        (∑ i ∈ Finset.range (N + 1), degPoissonWeight (1 / (N : ℝ)) α i) :=
    hasSum_sum_of_ne_finset_zero fun i hi ↦
      degPoissonWeight_eq_zero_of_inv_nat hN rfl α (by simpa [Finset.mem_range, not_lt] using hi)
  rwa [hsum] at hfin

/-- `tsum` form of `hasSum_degPoissonWeight_one_of_inv_nat`. -/
theorem tsum_degPoissonWeight_one_of_inv_nat {N : ℕ} (hN : 1 ≤ N) {lam α : ℝ}
    (hlam : lam = 1 / (N : ℝ)) (hα : 0 ≤ α) :
    ∑' i : ℕ, degPoissonWeight lam α i = 1 :=
  (hasSum_degPoissonWeight_one_of_inv_nat hN hlam hα).tsum_eq

/-- The degenerate Poisson probability mass function on `ℕ` whenever $\alpha \ge 0$,
$|\lambda \alpha| < 1$, and all degenerate falling factorials $(1)_{i, \lambda}$ are nonnegative. -/
noncomputable def degPoissonPMF (lam α : ℝ) (hα : 0 ≤ α) (hdom : |lam * α| < 1)
    (hnn : ∀ i : ℕ, 0 ≤ degenerateDescFactorial lam 1 i) : PMF ℕ :=
  ⟨fun i ↦ ENNReal.ofReal (degPoissonWeight lam α i), by
    have hsum := hasSum_degPoissonWeight_one hdom
    have hpos : 0 < 1 + lam * α := by linarith [(abs_lt.mp hdom).1]
    have hw : ∀ i : ℕ, 0 ≤ degPoissonWeight lam α i :=
      fun i ↦ degPoissonWeight_nonneg hpos hα (hnn i)
    rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg hw hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]⟩

/-- `ENNReal` mass evaluation of `degPoissonPMF`. -/
theorem degPoissonPMF_apply_ennreal (lam α : ℝ) (hα : 0 ≤ α) (hdom : |lam * α| < 1)
    (hnn : ∀ i : ℕ, 0 ≤ degenerateDescFactorial lam 1 i) (i : ℕ) :
    degPoissonPMF lam α hα hdom hnn i = ENNReal.ofReal (degPoissonWeight lam α i) :=
  rfl

/-- Real mass evaluation of `degPoissonPMF`. -/
@[simp]
theorem degPoissonPMF_apply (lam α : ℝ) (hα : 0 ≤ α) (hdom : |lam * α| < 1)
    (hnn : ∀ i : ℕ, 0 ≤ degenerateDescFactorial lam 1 i) (i : ℕ) :
    (degPoissonPMF lam α hα hdom hnn i).toReal = degPoissonWeight lam α i := by
  have hpos : 0 < 1 + lam * α := by linarith [(abs_lt.mp hdom).1]
  rw [degPoissonPMF_apply_ennreal, ENNReal.toReal_ofReal (degPoissonWeight_nonneg hpos hα (hnn i))]

/-- Concrete instantiation of the degenerate Poisson `PMF ℕ` in the regime $\lambda \le 0$,
$\alpha \ge 0$, $|\lambda \alpha| < 1$. -/
noncomputable def degPoissonPMFNonpos (lam α : ℝ) (hlam : lam ≤ 0) (hα : 0 ≤ α)
    (hdom : |lam * α| < 1) : PMF ℕ :=
  degPoissonPMF lam α hα hdom (degenerateDescFactorial_one_nonneg_of_nonpos hlam)

/-- `ENNReal` mass evaluation of `degPoissonPMFNonpos`. -/
theorem degPoissonPMFNonpos_apply_ennreal (lam α : ℝ) (hlam : lam ≤ 0) (hα : 0 ≤ α)
    (hdom : |lam * α| < 1) (i : ℕ) :
    degPoissonPMFNonpos lam α hlam hα hdom i = ENNReal.ofReal (degPoissonWeight lam α i) :=
  rfl

/-- Real mass evaluation of `degPoissonPMFNonpos`. -/
@[simp]
theorem degPoissonPMFNonpos_apply (lam α : ℝ) (hlam : lam ≤ 0) (hα : 0 ≤ α)
    (hdom : |lam * α| < 1) (i : ℕ) :
    (degPoissonPMFNonpos lam α hlam hα hdom i).toReal = degPoissonWeight lam α i :=
  degPoissonPMF_apply lam α hα hdom _ i

/-- At $\lambda = 0$, `degPoissonPMFNonpos` induces `ProbabilityTheory.poissonMeasure`. -/
theorem degPoissonPMFNonpos_zero_left_toMeasure (α : ℝ≥0) :
    (degPoissonPMFNonpos 0 (α : ℝ) le_rfl α.coe_nonneg (by simp)).toMeasure =
      poissonMeasure α := by
  rw [PMF.toMeasure_eq_iff_eq_toPMF]
  ext i
  rw [degPoissonPMFNonpos_apply_ennreal, degPoissonWeight_zero_left, Measure.toPMF_apply]
  unfold poissonMeasure
  rw [Measure.sum_smul_dirac_singleton]

/-- Concrete instantiation of the degenerate Poisson `PMF ℕ` for $\lambda = 1 / N$ with $N \ge 1$
and arbitrary $\alpha \ge 0$ (supported in $\{0, \dots, N\}$). -/
noncomputable def degPoissonPMFInvNat (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 ≤ α) : PMF ℕ :=
  ⟨fun i ↦ ENNReal.ofReal (degPoissonWeight (1 / (N : ℝ)) α i), by
    have hsum := hasSum_degPoissonWeight_one_of_inv_nat hN rfl hα
    have hw : ∀ i : ℕ, 0 ≤ degPoissonWeight (1 / (N : ℝ)) α i :=
      degPoissonWeight_nonneg_of_inv_nat hN rfl hα
    rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg hw hsum.summable,
      hsum.tsum_eq, ENNReal.ofReal_one]⟩

/-- `ENNReal` mass evaluation of `degPoissonPMFInvNat`. -/
theorem degPoissonPMFInvNat_apply_ennreal (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 ≤ α) (i : ℕ) :
    degPoissonPMFInvNat N hN α hα i = ENNReal.ofReal (degPoissonWeight (1 / (N : ℝ)) α i) :=
  rfl

/-- Real mass evaluation of `degPoissonPMFInvNat`. -/
@[simp]
theorem degPoissonPMFInvNat_apply (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 ≤ α) (i : ℕ) :
    (degPoissonPMFInvNat N hN α hα i).toReal = degPoissonWeight (1 / (N : ℝ)) α i := by
  rw [degPoissonPMFInvNat_apply_ennreal,
    ENNReal.toReal_ofReal (degPoissonWeight_nonneg_of_inv_nat hN rfl hα i)]

/-- Support containment for `degPoissonPMFInvNat`: probabilities vanish for $i > N$. -/
theorem degPoissonPMFInvNat_eq_zero_of_lt (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 ≤ α)
    {i : ℕ} (hi : N < i) :
    degPoissonPMFInvNat N hN α hα i = 0 := by
  rw [degPoissonPMFInvNat_apply_ennreal, degPoissonWeight_eq_zero_of_inv_nat hN rfl α hi,
    ENNReal.ofReal_zero]

/-- On the intersection domain $|(1 / N) \alpha| < 1$, `degPoissonPMFInvNat` agrees with
`degPoissonPMF`. -/
theorem degPoissonPMFInvNat_eq_degPoissonPMF (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 ≤ α)
    (hdom : |(1 / (N : ℝ)) * α| < 1) :
    degPoissonPMFInvNat N hN α hα =
      degPoissonPMF (1 / (N : ℝ)) α hα hdom
        (degenerateDescFactorial_one_nonneg_of_inv_nat hN rfl) :=
  rfl

end DegeneratePoissonWeight

/-! ### Degenerate Poisson falling factorial moments and Lah derivative identity -/

section FallingFactorialMoments

private lemma degenerateExp_inv_mul_one_sub (lam α : ℝ) (n : ℕ) (hpos : 0 < 1 + lam * α) :
    (Real.degenerateExp lam 1 α)⁻¹ * Real.degenerateExp lam (1 - (n : ℝ) * lam) α =
      (1 / (1 + α * lam)) ^ n := by
  have he0 : Real.degenerateExp lam 1 α ≠ 0 := degenerateExp_ne_zero hpos
  have hadd :
      Real.degenerateExp lam (1 - (n : ℝ) * lam) α =
        Real.degenerateExp lam (-(n : ℝ) * lam) α * Real.degenerateExp lam 1 α := by
    rw [← Real.degenerateExp_add _ _ _ hpos]
    congr 1
    ring
  rw [hadd, mul_left_comm, inv_mul_cancel₀ he0, mul_one]
  by_cases hlam : lam = 0
  · subst hlam
    simp
  · rw [Real.degenerateExp_of_ne_zero hlam, neg_mul, neg_div,
      mul_div_cancel_right₀ _ hlam, Real.rpow_neg hpos.le, Real.rpow_natCast, ← inv_pow,
      one_div, mul_comm lam α]

private lemma descFactorial_mul_degPoissonWeight_shift (lam α : ℝ) (n m : ℕ) :
    (((m + n).descFactorial n : ℝ) * degPoissonWeight lam α (m + n)) =
      ((Real.degenerateExp lam 1 α)⁻¹ * α ^ n * degenerateDescFactorial lam 1 n) *
        (degenerateDescFactorial lam (1 - (n : ℝ) * lam) m * (α ^ m / (m ! : ℝ))) := by
  have hfac : (m ! : ℝ) * ((m + n).descFactorial n : ℝ) = ((m + n)! : ℝ) := by
    have h := Nat.factorial_mul_descFactorial (Nat.le_add_left n m)
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hmn0 : ((m + n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + n))
  have hdeg :
      degenerateDescFactorial lam 1 (m + n) =
        degenerateDescFactorial lam 1 n *
          degenerateDescFactorial lam (1 - (n : ℝ) * lam) m := by
    rw [add_comm m n]
    exact degenerateDescFactorial_add_nat lam 1 n m
  rw [degPoissonWeight_def, hdeg, pow_add, mul_comm (α ^ m) (α ^ n)]
  field_simp [hm0, hmn0]
  rw [← hfac]
  ring

/-- Convergent series form of the $n$-th falling factorial moment of the degenerate Poisson
weights for $|\lambda \alpha| < 1$:
$\sum_{k=0}^{\infty} (k)_n\, p_\lambda(k; \alpha)
= \alpha^n (1)_{n, \lambda} \left(\frac{1}{1 + \alpha \lambda}\right)^n$. -/
theorem hasSum_descFactorial_mul_degPoissonWeight {lam α : ℝ} (hdom : |lam * α| < 1) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k.descFactorial n : ℝ) * degPoissonWeight lam α k)
      (α ^ n * degenerateDescFactorial lam 1 n * (1 / (1 + α * lam)) ^ n) := by
  have hpos : 0 < 1 + lam * α := by linarith [(abs_lt.mp hdom).1]
  have hshift :
      HasSum (fun m : ℕ ↦ ((m + n).descFactorial n : ℝ) * degPoissonWeight lam α (m + n))
        (α ^ n * degenerateDescFactorial lam 1 n * (1 / (1 + α * lam)) ^ n) := by
    have hmul := (Real.hasSum_degenerateExp (x := 1 - (n : ℝ) * lam) hdom).mul_left
      ((Real.degenerateExp lam 1 α)⁻¹ * α ^ n * degenerateDescFactorial lam 1 n)
    have hlim :
        (Real.degenerateExp lam 1 α)⁻¹ * α ^ n * degenerateDescFactorial lam 1 n *
            Real.degenerateExp lam (1 - (n : ℝ) * lam) α =
          α ^ n * degenerateDescFactorial lam 1 n * (1 / (1 + α * lam)) ^ n := by
      have hexp := degenerateExp_inv_mul_one_sub lam α n hpos
      calc
        (Real.degenerateExp lam 1 α)⁻¹ * α ^ n * degenerateDescFactorial lam 1 n *
            Real.degenerateExp lam (1 - (n : ℝ) * lam) α
            = α ^ n * degenerateDescFactorial lam 1 n *
                ((Real.degenerateExp lam 1 α)⁻¹ *
                  Real.degenerateExp lam (1 - (n : ℝ) * lam) α) := by ring
        _ = α ^ n * degenerateDescFactorial lam 1 n * (1 / (1 + α * lam)) ^ n := by rw [hexp]
    rw [hlim] at hmul
    refine hmul.congr_fun fun m ↦ ?_
    exact descFactorial_mul_degPoissonWeight_shift lam α n m
  have hzero :
      ∑ k ∈ Finset.range n, (k.descFactorial n : ℝ) * degPoissonWeight lam α k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hk)]
  rw [← hasSum_nat_add_iff' n, hzero, sub_zero]
  exact hshift

/-- `tsum` form of the $n$-th falling factorial moment of the degenerate Poisson weights for
$|\lambda \alpha| < 1$. -/
theorem tsum_descFactorial_mul_degPoissonWeight {lam α : ℝ} (hdom : |lam * α| < 1) (n : ℕ) :
    ∑' k : ℕ, (k.descFactorial n : ℝ) * degPoissonWeight lam α k =
      α ^ n * degenerateDescFactorial lam 1 n * (1 / (1 + α * lam)) ^ n :=
  (hasSum_descFactorial_mul_degPoissonWeight hdom n).tsum_eq

/-- Finite-support falling factorial moment of `degPoissonWeight` for $\lambda = 1 / N$ with
$N \ge 1$ and arbitrary $\alpha \ge 0$. -/
theorem hasSum_descFactorial_mul_degPoissonWeight_of_inv_nat {N : ℕ} (hN : 1 ≤ N)
    {lam α : ℝ} (hlam : lam = 1 / (N : ℝ)) (hα : 0 ≤ α) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (k.descFactorial n : ℝ) * degPoissonWeight lam α k)
      (α ^ n * degenerateDescFactorial lam 1 n * (1 / (1 + α * lam)) ^ n) := by
  subst hlam
  rcases lt_or_ge N n with hn | hn
  · rw [degenerateDescFactorial_one_eq_zero_of_inv_nat hN rfl hn, mul_zero, zero_mul]
    have hzero :
        (fun k : ℕ ↦ (k.descFactorial n : ℝ) * degPoissonWeight (1 / (N : ℝ)) α k) = 0 := by
      ext k
      rcases le_or_gt k N with hk | hk
      · rw [Nat.descFactorial_of_lt (lt_of_le_of_lt hk hn), Nat.cast_zero, zero_mul]; rfl
      · rw [degPoissonWeight_eq_zero_of_inv_nat hN rfl α hk, mul_zero]; rfl
    rw [hzero]
    exact hasSum_zero
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpos : 0 < 1 + (1 / (N : ℝ)) * α := by positivity
    have hsub : 1 - (n : ℝ) * (1 / (N : ℝ)) = ((N - n : ℕ) : ℝ) * (1 / (N : ℝ)) := by
      rw [Nat.cast_sub hn]
      field_simp [hN0]
    have hfin :
        HasSum (fun m : ℕ ↦
            degenerateDescFactorial (1 / (N : ℝ)) (1 - (n : ℝ) * (1 / (N : ℝ))) m *
              (α ^ m / (m ! : ℝ)))
          (Real.degenerateExp (1 / (N : ℝ)) (1 - (n : ℝ) * (1 / (N : ℝ))) α) := by
      have hsum_val :
          ∑ m ∈ Finset.range (N - n + 1),
              degenerateDescFactorial (1 / (N : ℝ)) (1 - (n : ℝ) * (1 / (N : ℝ))) m *
                (α ^ m / (m ! : ℝ)) =
            Real.degenerateExp (1 / (N : ℝ)) (1 - (n : ℝ) * (1 / (N : ℝ))) α := by
        rw [hsub, sum_degFactorial_inv_nat_eq_pow (N := N) (M := N - n) hN α,
          degenerateExp_inv_nat_eq_pow (N := N) hN (N - n) α]
      rw [← hsum_val]
      refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
      have hmgt : N - n < m := by simpa [Finset.mem_range, not_lt] using hm
      have hscale :
          degenerateDescFactorial (1 / (N : ℝ)) (1 - (n : ℝ) * (1 / (N : ℝ))) m =
            (1 / (N : ℝ)) ^ m * ((N - n).descFactorial m : ℝ) := by
        have h := pow_mul_degenerateDescFactorial (1 / (N : ℝ)) (1 : ℝ) ((N - n : ℕ) : ℝ) m
        rw [mul_one, degenerateDescFactorial_one_natCast, mul_comm (1 / (N : ℝ)) _, ← hsub] at h
        exact h.symm
      rw [hscale, Nat.descFactorial_of_lt hmgt, Nat.cast_zero, mul_zero, zero_mul]
    have hshift :
        HasSum (fun m : ℕ ↦
            ((m + n).descFactorial n : ℝ) * degPoissonWeight (1 / (N : ℝ)) α (m + n))
          (α ^ n * degenerateDescFactorial (1 / (N : ℝ)) 1 n *
            (1 / (1 + α * (1 / (N : ℝ)))) ^ n) := by
      have hmul := hfin.mul_left
        ((Real.degenerateExp (1 / (N : ℝ)) 1 α)⁻¹ * α ^ n *
          degenerateDescFactorial (1 / (N : ℝ)) 1 n)
      have hlim :
          (Real.degenerateExp (1 / (N : ℝ)) 1 α)⁻¹ * α ^ n *
              degenerateDescFactorial (1 / (N : ℝ)) 1 n *
              Real.degenerateExp (1 / (N : ℝ)) (1 - (n : ℝ) * (1 / (N : ℝ))) α =
            α ^ n * degenerateDescFactorial (1 / (N : ℝ)) 1 n *
              (1 / (1 + α * (1 / (N : ℝ)))) ^ n := by
        have hexp := degenerateExp_inv_mul_one_sub (1 / (N : ℝ)) α n hpos
        calc
          (Real.degenerateExp (1 / (N : ℝ)) 1 α)⁻¹ * α ^ n *
              degenerateDescFactorial (1 / (N : ℝ)) 1 n *
              Real.degenerateExp (1 / (N : ℝ)) (1 - (n : ℝ) * (1 / (N : ℝ))) α
              = α ^ n * degenerateDescFactorial (1 / (N : ℝ)) 1 n *
                  ((Real.degenerateExp (1 / (N : ℝ)) 1 α)⁻¹ *
                    Real.degenerateExp (1 / (N : ℝ)) (1 - (n : ℝ) * (1 / (N : ℝ))) α) := by ring
          _ = α ^ n * degenerateDescFactorial (1 / (N : ℝ)) 1 n *
                (1 / (1 + α * (1 / (N : ℝ)))) ^ n := by rw [hexp]
      rw [hlim] at hmul
      refine hmul.congr_fun fun m ↦ ?_
      exact descFactorial_mul_degPoissonWeight_shift (1 / (N : ℝ)) α n m
    have hzero :
        ∑ k ∈ Finset.range n, (k.descFactorial n : ℝ) * degPoissonWeight (1 / (N : ℝ)) α k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hk)]
    rw [← hasSum_nat_add_iff' n, hzero, sub_zero]
    exact hshift

/-- `tsum` form of `hasSum_descFactorial_mul_degPoissonWeight_of_inv_nat`. -/
theorem tsum_descFactorial_mul_degPoissonWeight_of_inv_nat {N : ℕ} (hN : 1 ≤ N)
    {lam α : ℝ} (hlam : lam = 1 / (N : ℝ)) (hα : 0 ≤ α) (n : ℕ) :
    ∑' k : ℕ, (k.descFactorial n : ℝ) * degPoissonWeight lam α k =
      α ^ n * degenerateDescFactorial lam 1 n * (1 / (1 + α * lam)) ^ n :=
  (hasSum_descFactorial_mul_degPoissonWeight_of_inv_nat hN hlam hα n).tsum_eq

private lemma pmf_toMeasure_eq_sum_dirac (p : PMF ℕ) :
    p.toMeasure = Measure.sum (fun k : ℕ ↦ p k • Measure.dirac k) := by
  have h := Measure.sum_smul_dirac p.toMeasure
  conv_lhs => rw [← h]
  congr 1 with k
  rw [PMF.toMeasure_apply_singleton p k (MeasurableSet.singleton k)]

/-- Integrability of $k \mapsto (k)_n$ under `degPoissonPMF`. -/
theorem integrable_descFactorial_degPoissonPMF (lam α : ℝ) (hα : 0 ≤ α)
    (hdom : |lam * α| < 1) (hnn : ∀ i : ℕ, 0 ≤ degenerateDescFactorial lam 1 i) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k.descFactorial n : ℝ))
      (degPoissonPMF lam α hα hdom hnn).toMeasure := by
  let p := degPoissonPMF lam α hα hdom hnn
  change Integrable (fun k : ℕ ↦ (k.descFactorial n : ℝ)) p.toMeasure
  rw [pmf_toMeasure_eq_sum_dirac p, integrable_sum_dirac_iff (fun k ↦ p.apply_ne_top k)]
  refine (hasSum_descFactorial_mul_degPoissonWeight hdom n).summable.congr fun k ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm, degPoissonPMF_apply]

/-- Expectation of the $n$-th falling factorial $(X_\lambda)_n$ under
`(degPoissonPMF ...).toMeasure`:
$\int (k)_n\,\mathrm{d}\mu_{X_\lambda}(k)
= \alpha^n (1)_{n, \lambda} \left(\frac{1}{1 + \alpha \lambda}\right)^n$. -/
theorem integral_descFactorial_degPoissonPMF (lam α : ℝ) (hα : 0 ≤ α)
    (hdom : |lam * α| < 1) (hnn : ∀ i : ℕ, 0 ≤ degenerateDescFactorial lam 1 i) (n : ℕ) :
    ∫ k : ℕ, (k.descFactorial n : ℝ) ∂(degPoissonPMF lam α hα hdom hnn).toMeasure =
      α ^ n * degenerateDescFactorial lam 1 n * (1 / (1 + α * lam)) ^ n := by
  rw [PMF.integral_eq_tsum _ _ (integrable_descFactorial_degPoissonPMF lam α hα hdom hnn n)]
  simp_rw [smul_eq_mul, degPoissonPMF_apply, mul_comm (degPoissonWeight lam α _)]
  exact tsum_descFactorial_mul_degPoissonWeight hdom n

/-- Integrability of $k \mapsto (k)_n$ under `degPoissonPMFNonpos`. -/
theorem integrable_descFactorial_degPoissonPMFNonpos (lam α : ℝ) (hlam : lam ≤ 0) (hα : 0 ≤ α)
    (hdom : |lam * α| < 1) (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k.descFactorial n : ℝ))
      (degPoissonPMFNonpos lam α hlam hα hdom).toMeasure :=
  integrable_descFactorial_degPoissonPMF lam α hα hdom _ n

/-- Expectation of $(X_\lambda)_n$ under `degPoissonPMFNonpos`. -/
theorem integral_descFactorial_degPoissonPMFNonpos (lam α : ℝ) (hlam : lam ≤ 0) (hα : 0 ≤ α)
    (hdom : |lam * α| < 1) (n : ℕ) :
    ∫ k : ℕ, (k.descFactorial n : ℝ) ∂(degPoissonPMFNonpos lam α hlam hα hdom).toMeasure =
      α ^ n * degenerateDescFactorial lam 1 n * (1 / (1 + α * lam)) ^ n :=
  integral_descFactorial_degPoissonPMF lam α hα hdom _ n

/-- Integrability of $k \mapsto (k)_n$ under `degPoissonPMFInvNat` for all $\alpha \ge 0$. -/
theorem integrable_descFactorial_degPoissonPMFInvNat (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 ≤ α)
    (n : ℕ) :
    Integrable (fun k : ℕ ↦ (k.descFactorial n : ℝ))
      (degPoissonPMFInvNat N hN α hα).toMeasure := by
  let p := degPoissonPMFInvNat N hN α hα
  change Integrable (fun k : ℕ ↦ (k.descFactorial n : ℝ)) p.toMeasure
  rw [pmf_toMeasure_eq_sum_dirac p, integrable_sum_dirac_iff (fun k ↦ p.apply_ne_top k)]
  refine (hasSum_descFactorial_mul_degPoissonWeight_of_inv_nat hN rfl hα n).summable.congr
    fun k ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), mul_comm, degPoissonPMFInvNat_apply]

/-- Expectation of $(X_\lambda)_n$ under `degPoissonPMFInvNat` for all $\alpha \ge 0$. -/
theorem integral_descFactorial_degPoissonPMFInvNat (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 ≤ α)
    (n : ℕ) :
    ∫ k : ℕ, (k.descFactorial n : ℝ) ∂(degPoissonPMFInvNat N hN α hα).toMeasure =
      α ^ n * degenerateDescFactorial (1 / (N : ℝ)) 1 n *
        (1 / (1 + α * (1 / (N : ℝ)))) ^ n := by
  rw [PMF.integral_eq_tsum _ _ (integrable_descFactorial_degPoissonPMFInvNat N hN α hα n)]
  simp_rw [smul_eq_mul, degPoissonPMFInvNat_apply, mul_comm (degPoissonWeight (1 / (N : ℝ)) α _)]
  exact tsum_descFactorial_mul_degPoissonWeight_of_inv_nat hN rfl hα n

/-- Series reorganization identity for $k$-th falling factorial moments at parameter $1 / \alpha$:
$\sum_{k=0}^{\infty} \frac{(k)_l}{k!} (1)_{k, \lambda} \alpha^{-k}
= e_\lambda(1/\alpha) \sum_{k=0}^{\infty} (k)_l\, p_\lambda(k; 1/\alpha)$. -/
theorem tsum_descFactorial_div_factorial_mul_inv_pow {lam α : ℝ}
    (hdom : |lam / α| < 1) (l : ℕ) :
    ∑' k : ℕ, (k.descFactorial l : ℝ) / (k ! : ℝ) * degenerateDescFactorial lam 1 k *
        α ^ (-(k : ℤ)) =
      Real.degenerateExp lam 1 (1 / α) *
        ∑' k : ℕ, (k.descFactorial l : ℝ) * degPoissonWeight lam (1 / α) k := by
  have hdom' : |lam * (1 / α)| < 1 := by simpa [div_eq_mul_inv] using hdom
  have hpos : 0 < 1 + lam * (1 / α) := by linarith [(abs_lt.mp hdom').1]
  have he0 : Real.degenerateExp lam 1 (1 / α) ≠ 0 := degenerateExp_ne_zero hpos
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [degPoissonWeight_def, zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
  calc
    (k.descFactorial l : ℝ) / (k ! : ℝ) * degenerateDescFactorial lam 1 k * (1 / α) ^ k
        = (Real.degenerateExp lam 1 (1 / α) * (Real.degenerateExp lam 1 (1 / α))⁻¹) *
            ((k.descFactorial l : ℝ) * ((1 / α) ^ k / (k ! : ℝ)) *
              degenerateDescFactorial lam 1 k) := by
          rw [mul_inv_cancel₀ he0, one_mul]; ring
    _ = Real.degenerateExp lam 1 (1 / α) *
          ((k.descFactorial l : ℝ) * ((Real.degenerateExp lam 1 (1 / α))⁻¹ *
            ((1 / α) ^ k / (k ! : ℝ)) * degenerateDescFactorial lam 1 k)) := by ring

/-- Probabilistic identity linking the degenerate Poisson falling factorial moments at parameter
$1 / \alpha$ to the Lah-weighted sum appearing in the $n$-th derivative of $e_\lambda(1/\alpha)$. -/
theorem sum_lahNumber_mul_tsum_degPoissonWeight {lam α : ℝ} (hα : α ≠ 0)
    (hdom : |lam / α| < 1) (n : ℕ) :
    (-1 : ℝ) ^ n * α ^ (-(n : ℤ)) *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.lahNumber n l : ℝ) * Real.degenerateExp lam 1 (1 / α) *
            ∑' k : ℕ, (k.descFactorial l : ℝ) * degPoissonWeight lam (1 / α) k =
      (-1 : ℝ) ^ n * α ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / α) *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.lahNumber n l : ℝ) * degenerateDescFactorial lam 1 l * (1 / (α + lam)) ^ l := by
  have hdom' : |lam * (1 / α)| < 1 := by simpa [div_eq_mul_inv] using hdom
  have hpos : 0 < 1 + lam * (1 / α) := by linarith [(abs_lt.mp hdom').1]
  have h1 : 1 + (1 / α) * lam ≠ 0 := by
    rw [mul_comm (1 / α) lam]
    exact hpos.ne'
  have hαlam : α + lam ≠ 0 := by
    have hmul : α * (1 + lam * (1 / α)) = α + lam := by
      field_simp [hα]
    rw [← hmul]
    exact mul_ne_zero hα hpos.ne'
  have hterm : ∀ l ∈ Finset.range (n + 1),
      (Nat.lahNumber n l : ℝ) * Real.degenerateExp lam 1 (1 / α) *
          ∑' k : ℕ, (k.descFactorial l : ℝ) * degPoissonWeight lam (1 / α) k =
        Real.degenerateExp lam 1 (1 / α) *
          ((Nat.lahNumber n l : ℝ) * degenerateDescFactorial lam 1 l *
            (1 / (α + lam)) ^ l) := by
    intro l _
    rw [tsum_descFactorial_mul_degPoissonWeight hdom' l]
    have hfrac : (1 / α) ^ l * (1 / (1 + (1 / α) * lam)) ^ l = (1 / (α + lam)) ^ l := by
      rw [← mul_pow]
      congr 1
      field_simp [hα, h1, hαlam]
    calc
      (Nat.lahNumber n l : ℝ) * Real.degenerateExp lam 1 (1 / α) *
          ((1 / α) ^ l * degenerateDescFactorial lam 1 l * (1 / (1 + (1 / α) * lam)) ^ l)
          = Real.degenerateExp lam 1 (1 / α) *
              ((Nat.lahNumber n l : ℝ) * degenerateDescFactorial lam 1 l *
                ((1 / α) ^ l * (1 / (1 + (1 / α) * lam)) ^ l)) := by ring
      _ = Real.degenerateExp lam 1 (1 / α) *
            ((Nat.lahNumber n l : ℝ) * degenerateDescFactorial lam 1 l *
              (1 / (α + lam)) ^ l) := by rw [hfrac]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- Measure-theoretic integral form of `sum_lahNumber_mul_tsum_degPoissonWeight` over
`(degPoissonPMF lam (1 / α) ...).toMeasure`. -/
theorem sum_lahNumber_mul_integral_degPoissonPMF {lam α : ℝ} (hα : 0 < α)
    (hdom : |lam / α| < 1) (hnn : ∀ i : ℕ, 0 ≤ degenerateDescFactorial lam 1 i) (n : ℕ) :
    (-1 : ℝ) ^ n * α ^ (-(n : ℤ)) *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.lahNumber n l : ℝ) * Real.degenerateExp lam 1 (1 / α) *
            ∫ k : ℕ, (k.descFactorial l : ℝ) ∂(degPoissonPMF lam (1 / α)
              (one_div_nonneg.mpr hα.le) (by simpa [div_eq_mul_inv] using hdom) hnn).toMeasure =
      (-1 : ℝ) ^ n * α ^ (-(n : ℤ)) * Real.degenerateExp lam 1 (1 / α) *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.lahNumber n l : ℝ) * degenerateDescFactorial lam 1 l * (1 / (α + lam)) ^ l := by
  have hdom' : |lam * (1 / α)| < 1 := by simpa [div_eq_mul_inv] using hdom
  have hint : ∀ l : ℕ,
      ∫ k : ℕ, (k.descFactorial l : ℝ) ∂(degPoissonPMF lam (1 / α)
          (one_div_nonneg.mpr hα.le) hdom' hnn).toMeasure =
        ∑' k : ℕ, (k.descFactorial l : ℝ) * degPoissonWeight lam (1 / α) k := by
    intro l
    rw [integral_descFactorial_degPoissonPMF, tsum_descFactorial_mul_degPoissonWeight hdom' l]
  simp_rw [hint]
  exact sum_lahNumber_mul_tsum_degPoissonWeight hα.ne' hdom n

/-- Derivative-expectation identity expressing $\frac{d^n}{d\alpha^n} e_\lambda(1/\alpha)$ in
terms of the Lah-weighted falling factorial series of `degPoissonWeight lam (1 / α)` for
$n \ge 1$, $\alpha \neq 0$, and $|\lambda / \alpha| < 1$. -/
theorem iteratedDeriv_degenerateExp_one_div_eq_lah_tsum {lam α : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : α ≠ 0) (hdom : |lam / α| < 1) :
    iteratedDeriv n (fun u : ℝ ↦ Real.degenerateExp lam 1 (1 / u)) α =
      (-1 : ℝ) ^ n * α ^ (-(n : ℤ)) *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.lahNumber n l : ℝ) * Real.degenerateExp lam 1 (1 / α) *
            ∑' k : ℕ, (k.descFactorial l : ℝ) * degPoissonWeight lam (1 / α) k := by
  have hpos : 0 < 1 + lam / α := by linarith [(abs_lt.mp hdom).1]
  rw [iteratedDeriv_degenerateExp_one_div lam α hn hα hpos,
    ← sum_lahNumber_mul_tsum_degPoissonWeight hα hdom n]

/-- Probabilistic derivative identity expressing $\frac{d^n}{d\alpha^n} e_\lambda(1/\alpha)$ in
terms of the falling factorial expectations of `degPoissonPMF lam (1 / α)` for $n \ge 1$,
$\alpha > 0$, $|\lambda / \alpha| < 1$, and nonnegative $(1)_{i,\lambda}$. -/
theorem iteratedDeriv_degenerateExp_one_div_eq_lah_integral {lam α : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hα : 0 < α) (hdom : |lam / α| < 1) (hnn : ∀ i : ℕ, 0 ≤ degenerateDescFactorial lam 1 i) :
    iteratedDeriv n (fun u : ℝ ↦ Real.degenerateExp lam 1 (1 / u)) α =
      (-1 : ℝ) ^ n * α ^ (-(n : ℤ)) *
        ∑ l ∈ Finset.range (n + 1),
          (Nat.lahNumber n l : ℝ) * Real.degenerateExp lam 1 (1 / α) *
            ∫ k : ℕ, (k.descFactorial l : ℝ) ∂(degPoissonPMF lam (1 / α)
              (one_div_nonneg.mpr hα.le) (by simpa [div_eq_mul_inv] using hdom) hnn).toMeasure := by
  have hpos : 0 < 1 + lam / α := by linarith [(abs_lt.mp hdom).1]
  rw [iteratedDeriv_degenerateExp_one_div lam α hn hα.ne' hpos,
    ← sum_lahNumber_mul_integral_degPoissonPMF hα hdom hnn n]

end FallingFactorialMoments

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: exhibits $\lambda = -1/2$, $\alpha = 1$ with $|\lambda \alpha| = 1/2 < 1$,
where `degPoissonPMFNonpos` is a genuine non-degenerate `PMF ℕ` with $p(0) = p(1) = 1/4$ and second
falling factorial moment $1^2 \cdot (1)_{2, -1/2} \cdot (1 - 1/2)^{-2} = 6$. -/
theorem exists_degPoisson_witness :
    ∃ (lam α : ℝ) (hlam : lam ≤ 0) (hα : 0 ≤ α) (hdom : |lam * α| < 1),
      let p : PMF ℕ := degPoissonPMFNonpos lam α hlam hα hdom
      lam = -1 / 2 ∧ α = 1 ∧
        p 0 = ENNReal.ofReal (1 / 4) ∧ p 1 = ENNReal.ofReal (1 / 4) ∧
        p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ p 0 ≠ 1 ∧
        ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂p.toMeasure = 6 := by
  have hlam : (-1 / 2 : ℝ) ≤ 0 := by norm_num
  have hα : (0 : ℝ) ≤ 1 := by norm_num
  have hdom : |(-1 / 2 : ℝ) * 1| < 1 := by norm_num
  refine ⟨-1 / 2, 1, hlam, hα, hdom, ?_⟩
  dsimp only
  have hexp : Real.degenerateExp (-1 / 2 : ℝ) 1 1 = 4 := by
    rw [Real.degenerateExp_of_ne_zero (by norm_num)]
    have hpow : (1 + (-1 / 2 : ℝ) * 1) ^ (1 / (-1 / 2 : ℝ)) = (1 / 2 : ℝ) ^ (-(2 : ℝ)) := by
      norm_num
    rw [hpow, Real.rpow_neg (by norm_num), Real.rpow_two]
    norm_num
  have hp0 : degPoissonWeight (-1 / 2 : ℝ) 1 0 = 1 / 4 := by
    simp [degPoissonWeight_def, hexp]
  have hp1 : degPoissonWeight (-1 / 2 : ℝ) 1 1 = 1 / 4 := by
    simp [degPoissonWeight_def, hexp]
  have hp0_e : degPoissonPMFNonpos (-1 / 2) 1 hlam hα hdom 0 = ENNReal.ofReal (1 / 4) := by
    rw [degPoissonPMFNonpos_apply_ennreal, hp0]
  have hp1_e : degPoissonPMFNonpos (-1 / 2) 1 hlam hα hdom 1 = ENNReal.ofReal (1 / 4) := by
    rw [degPoissonPMFNonpos_apply_ennreal, hp1]
  have hne0 : degPoissonPMFNonpos (-1 / 2) 1 hlam hα hdom 0 ≠ 0 := by
    rw [hp0_e]
    simp
  have hne1 : degPoissonPMFNonpos (-1 / 2) 1 hlam hα hdom 1 ≠ 0 := by
    rw [hp1_e]
    simp
  have hne_one : degPoissonPMFNonpos (-1 / 2) 1 hlam hα hdom 0 ≠ 1 := by
    rw [hp0_e]
    intro h
    have hto := congrArg ENNReal.toReal h
    norm_num at hto
  have hmom :
      ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(degPoissonPMFNonpos (-1 / 2) 1 hlam hα hdom).toMeasure =
        6 := by
    rw [integral_descFactorial_degPoissonPMFNonpos, degenerateDescFactorial_two]
    norm_num
  exact ⟨rfl, rfl, hp0_e, hp1_e, hne0, hne1, hne_one, hmom⟩

/-- Non-vacuity witness for `degPoissonPMFInvNat` outside $|\lambda \alpha| < 1$: at $N = 2$
($\lambda = 1/2$) and $\alpha = 4$ (so $\lambda \alpha = 2 \ge 1$), `degPoissonPMFInvNat` is a
genuine `PMF ℕ` supported in $\{0, 1, 2\}$ with second falling factorial moment $8 / 9$. -/
theorem exists_degPoissonInvNat_witness :
    ∃ (N : ℕ) (hN : 1 ≤ N) (α : ℝ) (hα : 0 ≤ α),
      let p : PMF ℕ := degPoissonPMFInvNat N hN α hα
      N = 2 ∧ α = 4 ∧ 1 ≤ |(1 / (N : ℝ)) * α| ∧
        p 3 = 0 ∧ p 0 = ENNReal.ofReal (1 / 9) ∧
        ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂p.toMeasure = 8 / 9 := by
  have hN : 1 ≤ (2 : ℕ) := by norm_num
  have hα : (0 : ℝ) ≤ 4 := by norm_num
  refine ⟨2, hN, 4, hα, ?_⟩
  dsimp only
  have hdom : 1 ≤ |(1 / ((2 : ℕ) : ℝ)) * (4 : ℝ)| := by norm_num
  have hp3 : degPoissonPMFInvNat 2 hN 4 hα 3 = 0 :=
    degPoissonPMFInvNat_eq_zero_of_lt 2 hN 4 hα (by norm_num)
  have hexp : Real.degenerateExp (1 / ((2 : ℕ) : ℝ)) 1 4 = 9 := by
    rw [Real.degenerateExp_of_ne_zero (by norm_num)]
    have hbase : 1 + 1 / ((2 : ℕ) : ℝ) * (4 : ℝ) = 3 := by norm_num
    have hpow : (1 : ℝ) / (1 / ((2 : ℕ) : ℝ)) = 2 := by norm_num
    rw [hbase, hpow, Real.rpow_two]
    norm_num
  have hp0 : degPoissonPMFInvNat 2 hN 4 hα 0 = ENNReal.ofReal (1 / 9) := by
    rw [degPoissonPMFInvNat_apply_ennreal, degPoissonWeight_def, hexp]
    norm_num
  have hmom :
      ∫ k : ℕ, (k.descFactorial 2 : ℝ) ∂(degPoissonPMFInvNat 2 hN 4 hα).toMeasure = 8 / 9 := by
    rw [integral_descFactorial_degPoissonPMFInvNat, degenerateDescFactorial_two]
    norm_num
  exact ⟨rfl, rfl, hdom, hp3, hp0, hmom⟩

/-- Sharpness witness for the nonnegativity hypothesis in `degPoissonPMF`: at $\lambda = 2/3$ and
$\alpha = 1$, we have $|\lambda \alpha| = 2/3 < 1$ and $\sum_{i=0}^\infty p_\lambda(i; \alpha) = 1$,
yet $p_{2/3}(3; 1) < 0$. -/
theorem exists_degPoissonWeight_neg_witness :
    |(2 / 3 : ℝ) * 1| < 1 ∧
      ∑' i : ℕ, degPoissonWeight (2 / 3 : ℝ) 1 i = 1 ∧
      degPoissonWeight (2 / 3 : ℝ) 1 3 < 0 := by
  have hdom : |(2 / 3 : ℝ) * 1| < 1 := by norm_num
  have htsum : ∑' i : ℕ, degPoissonWeight (2 / 3 : ℝ) 1 i = 1 :=
    tsum_degPoissonWeight_one hdom
  have hpos : 0 < 1 + (2 / 3 : ℝ) * 1 := by norm_num
  have hepos : 0 < Real.degenerateExp (2 / 3 : ℝ) 1 1 := degenerateExp_pos hpos
  have hfac : degenerateDescFactorial (2 / 3 : ℝ) 1 3 = -1 / 9 := by
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  have hneg : degPoissonWeight (2 / 3 : ℝ) 1 3 < 0 := by
    rw [degPoissonWeight_def, hfac]
    have hinv : 0 < (Real.degenerateExp (2 / 3 : ℝ) 1 1)⁻¹ := inv_pos.mpr hepos
    nlinarith
  exact ⟨hdom, htsum, hneg⟩

end

end Papers.arxiv_2107_02571
