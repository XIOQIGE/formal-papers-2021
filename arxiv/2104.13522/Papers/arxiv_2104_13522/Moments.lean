module

/- Source paper attribution (adapted work):
   Adapted from: Taekyun Kim, Dae San Kim, Si-Hyeon Lee, Seong-Ho Park, and Lee-Chae Jang,
   "Some results on r-truncated degenerate Poisson Random Variables", arXiv:2104.13522 (v1),
   https://arxiv.org/abs/2104.13522, DOI: 10.1142/S0218348X22401922.
   Copyright (c) 2021 Taekyun Kim, Dae San Kim, Si-Hyeon Lee, Seong-Ho Park, and Lee-Chae Jang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2104_13522.Combinatorics
public import Papers.arxiv_2104_13522.Distribution

/-!
# Moments, Variance, Moment Generating Function, and CDF of $r$-Truncated Degenerate Poisson Laws

Expectation, second raw moment, variance, moment generating function, $n$-th raw moments via
degenerate Bell polynomials, and cumulative distribution function for the $r$-truncated degenerate
Poisson distribution `Papers.arxiv_2104_13522.truncDegPoissonMeasure` on $\mathbb{N}$ and for any
random variable $X : \Omega \to \mathbb{N}$ with that law, adapting Section 2 (Eqs. (7)--(13)) of
Kim--Kim--Lee--Park--Jang (`arXiv:2104.13522v1`).

## Main declarations

- `truncDegPoissonMeasure_inv_succ_eq_dirac`,
  `hasLaw_of_map_eq_truncDegPoissonMeasure`: degenerate single-atom specialization
  at $\lambda = (r + 1)^{-1}$ and automatic `HasLaw` upgrade from bare pushforward equality
  $\mu.\mathrm{map}\,X = \mathrm{truncDegPoissonMeasure}\,\lambda\,\alpha\,r$ whenever
  $\lambda \neq (r + 1)^{-1}$.
- `integral_truncDegPoissonMeasure_self_eq`,
  `integral_truncDegPoissonMeasure`,
  `expectation_of_hasLaw_truncDegPoissonMeasure`: fixed-point identity and closed
  form for the expectation of the $r$-truncated degenerate Poisson distribution.
- `integral_sq_truncDegPoissonMeasure_self_eq`,
  `integral_sq_truncDegPoissonMeasure`,
  `integral_sq_of_hasLaw_truncDegPoissonMeasure`,
  `variance_natCast_truncDegPoissonMeasure`,
  `variance_of_hasLaw_truncDegPoissonMeasure`: second raw moment and variance.
- `mgf_truncDegPoissonMeasure`,
  `mgf_of_hasLaw_truncDegPoissonMeasure`,
  `hasSum_moment_mul_pow_div_factorial_truncDegPoissonMeasure`,
  `exists_pos_hasSum_moment_truncDegPoissonMeasure`,
  `integral_pow_truncDegPoissonMeasure`,
  `moment_of_hasLaw_truncDegPoissonMeasure`,
  `integral_pow_zero_truncDegPoissonMeasure`,
  `integral_pow_one_eq_expectation`: moment generating function, its Taylor
  expansion around $0$, $n$-th raw moment formula in terms of `degenerateBellPoly`, and base-case
  consistency checks at $n = 0$ and $n = 1$.
- `measureReal_Iic_truncDegPoissonMeasure_of_ge`,
  `cdf_truncDegPoissonMeasure_of_lt`,
  `cdf_truncDegPoissonMeasure_of_ge`,
  `cdf_truncDegPoissonMeasure`,
  `cdf_of_hasLaw_truncDegPoissonMeasure_of_ge`,
  `prob_le_of_hasLaw_truncDegPoissonMeasure_of_ge`: cumulative distribution
  function via `ProbabilityTheory.cdf` and sublevel-set probabilities.
- `exists_moments_witness`: concrete non-vacuity witness at
  $(\lambda, \alpha, r) = (1/4, 2, 1)$ with exact rational expectation, second and third raw
  moments, positive variance, and nontrivial CDF value at $x = 5/2$.

## Source correspondence

Source file: `main.tex` (`arXiv:2104.13522v1`), Section 2:

- `\label{7}` and lines 179--194 (expectation):
  `integral_truncDegPoissonMeasure_self_eq`,
  `integral_truncDegPoissonMeasure`,
  `expectation_of_hasLaw_truncDegPoissonMeasure`.
- `\label{8}`, `\label{9}`, `\label{10}`, and lines 195--228 (second moment and variance):
  `integral_sq_truncDegPoissonMeasure_self_eq`,
  `integral_sq_truncDegPoissonMeasure`,
  `integral_sq_of_hasLaw_truncDegPoissonMeasure`,
  `variance_natCast_truncDegPoissonMeasure`,
  `variance_of_hasLaw_truncDegPoissonMeasure`.
- `\label{11}` and lines 229--244 (moment generating function and $n$-th raw moment):
  `mgf_truncDegPoissonMeasure`,
  `mgf_of_hasLaw_truncDegPoissonMeasure`,
  `hasSum_moment_mul_pow_div_factorial_truncDegPoissonMeasure`,
  `exists_pos_hasSum_moment_truncDegPoissonMeasure`,
  `integral_pow_truncDegPoissonMeasure`,
  `moment_of_hasLaw_truncDegPoissonMeasure`,
  `integral_pow_zero_truncDegPoissonMeasure`,
  `integral_pow_one_eq_expectation`.
- `\label{12}`, `\label{13}`, and lines 245--261 (cumulative distribution function):
  `measureReal_Iic_truncDegPoissonMeasure_of_ge`,
  `cdf_truncDegPoissonMeasure_of_lt`,
  `cdf_truncDegPoissonMeasure_of_ge`,
  `cdf_truncDegPoissonMeasure`,
  `cdf_of_hasLaw_truncDegPoissonMeasure_of_ge`,
  `prob_le_of_hasLaw_truncDegPoissonMeasure_of_ge`.

## Formalization notes

- On the valid parameter domain `IsTruncDegPoissonParam lam α r`, $1 + \alpha \lambda > 0$ holds
  automatically (`IsTruncDegPoissonParam.one_add_mul_pos`), so the side condition
  $\lambda \neq -1/\alpha$ stated in Section 2 is redundant.
- In Eq. (8) (line 197 of `arXiv:2104.13522v1`), the summation lower limit is printed as
  $n = k + 1$ in place of $n = r + 1$; in Eq. (9) (line 209), the denominator is printed as
  $e_\lambda(t) - e_{\lambda, r}(\alpha)$ with $t$ in place of $\alpha$ (corrected to $\alpha$ in
  Eq. (10) and the variance formula).
- In Eq. (11) (lines 231--237), the moment generating function identity and its Taylor series
  expansion around $t = 0$ require $t$ to lie in the convergence region of the exponential moment
  series ($\lambda \le 0$ with $|\lambda \alpha e^t| < 1$, or $|\lambda \alpha e^{|t|}| < 1$ for
  the power-series expansion, or $\lambda = N^{-1}$ with $N > r$); the closed form for the $n$-th
  raw moment itself holds unconditionally across all `IsTruncDegPoissonParam lam α r` and all
  $n \in \mathbb{N}$.
-/

public section

namespace Papers.arxiv_2104_13522

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Degenerate single-atom boundary and `HasLaw` bridge -/

section LawBridge

/-- At the boundary reciprocal parameter $\lambda = (r + 1)^{-1}$ with $\alpha > 0$, all weights for
$k \ge r + 2$ vanish and `truncDegPoissonMeasure` reduces to the Dirac point mass at $r + 1$. -/
theorem truncDegPoissonMeasure_inv_succ_eq_dirac {α : ℝ} (hα : 0 < α) (r : ℕ) :
    truncDegPoissonMeasure (((r + 1 : ℕ) : ℝ)⁻¹) α r = Measure.dirac (r + 1) := by
  set lam : ℝ := ((r + 1 : ℕ) : ℝ)⁻¹
  have hparam : IsTruncDegPoissonParam lam α r :=
    (isTruncDegPoissonParam_def lam α r).mpr ⟨hα, Or.inr ⟨r + 1, Nat.lt_succ_self r, rfl⟩⟩
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [truncDegPoissonMeasure_singleton]
  by_cases hk : k = r + 1
  · subst hk
    rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_mem rfl, Pi.one_apply,
      truncDegPoissonPMFReal_of_gt _ _ (Nat.lt_succ_self r)]
    have hdenom : Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α =
        degenerateDescFactorial lam 1 (r + 1) * (α ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
      rw [degenerateExp_inv_nat_eq_sum (Nat.succ_pos r) α, Finset.sum_range_succ,
        ← Real.truncatedDegenerateExp_def]; ring
    have hpmf_one : degenerateDescFactorial lam 1 (r + 1) /
        (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
          (α ^ (r + 1) / ((r + 1).factorial : ℝ)) = 1 := by
      rw [div_mul_eq_mul_div, ← hdenom, div_self hparam.denom_pos.ne']
    rw [hpmf_one, ENNReal.ofReal_one]
  · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hk))]
    rcases le_or_gt k r with hle | hgt
    · rw [truncDegPoissonPMFReal_of_le _ _ hle, ENNReal.ofReal_zero]
    · rw [truncDegPoissonPMFReal_of_gt _ _ hgt,
        degenerateDescFactorial_inv_nat_eq_zero_of_gt (Nat.succ_pos r) (by omega), zero_div,
        zero_mul, ENNReal.ofReal_zero]

/-- Whenever $\lambda \neq (r + 1)^{-1}$ on the valid parameter domain, `truncDegPoissonMeasure`
charges both $r + 1$ and $r + 2$, so bare pushforward equality
$\mu.\mathrm{map}\,X = \mathrm{truncDegPoissonMeasure}\,\lambda\,\alpha\,r$ automatically implies
`AEMeasurable X μ` and upgrades to `HasLaw X (truncDegPoissonMeasure lam α r) μ`. -/
theorem hasLaw_of_map_eq_truncDegPoissonMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℕ} {lam α : ℝ} {r : ℕ} (h : IsTruncDegPoissonParam lam α r)
    (hlam : lam ≠ ((r + 1 : ℕ) : ℝ)⁻¹) (hX : μ.map X = truncDegPoissonMeasure lam α r) :
    HasLaw X (truncDegPoissonMeasure lam α r) μ := by
  have hdesc2_pos : 0 < degenerateDescFactorial lam 1 (r + 2) := by
    rcases (isTruncDegPoissonParam_def lam α r).mp h with ⟨_, ⟨hlam_le, _⟩ | ⟨N, hrN, rfl⟩⟩
    · rw [show r + 2 = (r + 1) + 1 from rfl, degenerateDescFactorial_succ]
      have hmul : ((r + 1 : ℕ) : ℝ) * lam ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlam_le
      exact mul_pos h.descFactorial_succ_pos (by linarith)
    · have hNne : N ≠ r + 1 := fun hEq ↦ hlam (by subst hEq; rfl)
      exact degenerateDescFactorial_inv_nat_pos_of_le (Nat.zero_lt_of_lt hrN) (by omega)
  have hpos1 : 0 < truncDegPoissonPMFReal lam α r (r + 1) := by
    rw [truncDegPoissonPMFReal_of_gt _ _ (Nat.lt_succ_self r)]
    exact mul_pos (div_pos h.descFactorial_succ_pos h.denom_pos)
      (div_pos (pow_pos h.alpha_pos _) (by positivity))
  have hpos2 : 0 < truncDegPoissonPMFReal lam α r (r + 2) := by
    rw [truncDegPoissonPMFReal_of_gt _ _ (by omega)]
    exact mul_pos (div_pos hdesc2_pos h.denom_pos)
      (div_pos (pow_pos h.alpha_pos _) (by positivity))
  have hae : AEMeasurable X μ := by
    by_contra hnot
    rcases eq_or_ne μ 0 with rfl | hμ0
    · rw [Measure.map_zero] at hX
      have hsing := congrArg (fun ν : Measure ℕ ↦ ν {r + 1}) hX.symm
      rw [truncDegPoissonMeasure_singleton, FunLike.coe_zero, Pi.zero_apply,
        ENNReal.ofReal_eq_zero] at hsing
      linarith
    · rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot hμ0] at hX
      set k₀ : ℕ := Classical.ofNonempty
      by_cases hk : r + 1 = k₀
      · have hne2 : k₀ ≠ r + 2 := by omega
        have hsing := congrArg (fun ν : Measure ℕ ↦ ν {r + 2}) hX
        rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne2),
          truncDegPoissonMeasure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at hsing
        linarith
      · have hsing := congrArg (fun ν : Measure ℕ ↦ ν {r + 1}) hX
        rw [Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Ne.symm hk)),
          truncDegPoissonMeasure_singleton, eq_comm, ENNReal.ofReal_eq_zero] at hsing
        linarith
  exact ⟨hae, hX⟩

end LawBridge

/-! ### Expectation -/

section Expectation

private lemma integrable_natCast_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (truncDegPoissonMeasure lam α r) := by
  simpa only [pow_one] using integrable_pow_truncDegPoissonMeasure h 1

private lemma pmf_succ_mul_natCast (lam α : ℝ) (r k : ℕ) :
    truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ) =
      α * truncDegPoissonPMFReal lam α r k -
        α * lam * (truncDegPoissonPMFReal lam α r k * (k : ℝ)) +
        if k = r then
          α / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
            (α ^ r / (r.factorial : ℝ) * degenerateDescFactorial lam 1 (r + 1))
        else 0 := by
  rcases lt_trichotomy k r with hlt | rfl | hgt
  · rw [truncDegPoissonPMFReal_of_le _ _ (Nat.succ_le_of_lt hlt),
      truncDegPoissonPMFReal_of_le _ _ hlt.le, ite_eq_right hlt.ne]; ring
  · rw [truncDegPoissonPMFReal_of_gt _ _ (Nat.lt_succ_self k),
      truncDegPoissonPMFReal_of_le _ _ le_rfl, ite_eq_left rfl, Nat.factorial_succ, pow_succ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast; field_simp [hk1, hkfac]; ring
  · rw [truncDegPoissonPMFReal_of_gt _ _ (Nat.lt_succ_of_lt hgt),
      truncDegPoissonPMFReal_of_gt _ _ hgt, ite_eq_right hgt.ne', degenerateDescFactorial_succ,
      Nat.factorial_succ, pow_succ]
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast; field_simp [hk1, hkfac]; ring

/-- Fixed-point relation for the expectation of `truncDegPoissonMeasure` on the valid parameter
domain (`1 + α * lam > 0` holds automatically across `IsTruncDegPoissonParam`). -/
theorem integral_truncDegPoissonMeasure_self_eq {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r =
      α - α * lam * (∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r) +
        α / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
          (α ^ r / (r.factorial : ℝ) * degenerateDescFactorial lam 1 (r + 1)) := by
  set E1 : ℝ := ∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r
  set B : ℝ :=
    α / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
      (α ^ r / (r.factorial : ℝ) * degenerateDescFactorial lam 1 (r + 1))
  have hsum1 : HasSum (fun n : ℕ ↦ truncDegPoissonPMFReal lam α r n * (n : ℝ)) E1 :=
    hasSum_integral_truncDegPoissonMeasure h (integrable_natCast_truncDegPoissonMeasure h)
  have hshift :
      HasSum (fun k : ℕ ↦ truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ)) E1 := by
    have hs := (hasSum_nat_add_iff' 1).mpr hsum1
    simpa using hs
  have hrhs :
      HasSum
        (fun k : ℕ ↦
          α * truncDegPoissonPMFReal lam α r k -
            α * lam * (truncDegPoissonPMFReal lam α r k * (k : ℝ)) +
            if k = r then B else 0)
        (α - α * lam * E1 + B) := by
    have h0 : HasSum (fun k : ℕ ↦ α * truncDegPoissonPMFReal lam α r k) α := by
      simpa using (hasSum_truncDegPoissonPMFReal h).mul_left α
    exact (h0.sub (hsum1.mul_left (α * lam))).add (hasSum_ite_eq r B)
  exact hshift.unique (hrhs.congr_fun fun k ↦ pmf_succ_mul_natCast lam α r k)

/-- Closed-form expectation of `truncDegPoissonMeasure` on the valid parameter domain (`1 + α * lam`
is strictly positive across `IsTruncDegPoissonParam`). -/
theorem integral_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r =
      1 / (1 + α * lam) *
        (α + α ^ (r + 1) / (r.factorial : ℝ) *
          (degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α))) := by
  have hself := integral_truncDegPoissonMeasure_self_eq h
  have hne : 1 + α * lam ≠ 0 := h.one_add_mul_ne_zero
  set E1 : ℝ := ∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r
  have hlin :
      (1 + α * lam) * E1 =
        α + α ^ (r + 1) / (r.factorial : ℝ) *
          (degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)) := by
    have hpow : α * α ^ r = α ^ (r + 1) := by rw [pow_succ']
    calc
      (1 + α * lam) * E1
          = E1 + α * lam * E1 := by ring
      _ = α + α / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
            (α ^ r / (r.factorial : ℝ) * degenerateDescFactorial lam 1 (r + 1)) := by linarith
      _ = α + (α * α ^ r) / (r.factorial : ℝ) *
            (degenerateDescFactorial lam 1 (r + 1) /
              (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)) := by ring
      _ = _ := by rw [hpow]
  calc
    E1 = 1 / (1 + α * lam) * ((1 + α * lam) * E1) := by field_simp [hne]
    _ = _ := by rw [hlin]

/-- Closed-form expectation of any $\mathbb{N}$-valued random variable $X$ having law
`truncDegPoissonMeasure lam α r` on the valid parameter domain. -/
theorem expectation_of_hasLaw_truncDegPoissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {r : ℕ} (h : IsTruncDegPoissonParam lam α r)
    (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) :
    ∫ ω, (X ω : ℝ) ∂μ =
      1 / (1 + α * lam) *
        (α + α ^ (r + 1) / (r.factorial : ℝ) *
          (degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α))) := by
  rw [show (fun ω ↦ (X ω : ℝ)) = (fun n : ℕ ↦ (n : ℝ)) ∘ X from rfl,
    hX.integral_comp (by fun_prop)]
  exact integral_truncDegPoissonMeasure h

end Expectation

/-! ### Second raw moment and variance -/

section Variance

/-- Fixed-point relation for the second raw moment of `truncDegPoissonMeasure` on the valid
parameter domain. -/
theorem integral_sq_truncDegPoissonMeasure_self_eq {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂truncDegPoissonMeasure lam α r =
      α * (∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r) -
        lam * α * (∫ n : ℕ, (n : ℝ) ^ 2 ∂truncDegPoissonMeasure lam α r) +
        (∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r) +
        α ^ (r + 1) / (r.factorial : ℝ) *
          ((r : ℝ) * degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)) := by
  set E1 : ℝ := ∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r
  set E2 : ℝ := ∫ n : ℕ, (n : ℝ) ^ 2 ∂truncDegPoissonMeasure lam α r
  set B : ℝ :=
    α / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
      (α ^ r / (r.factorial : ℝ) * degenerateDescFactorial lam 1 (r + 1))
  have hsum1 : HasSum (fun n : ℕ ↦ truncDegPoissonPMFReal lam α r n * (n : ℝ)) E1 :=
    hasSum_integral_truncDegPoissonMeasure h (integrable_natCast_truncDegPoissonMeasure h)
  have hsum2 : HasSum (fun n : ℕ ↦ truncDegPoissonPMFReal lam α r n * (n : ℝ) ^ 2) E2 :=
    hasSum_integral_truncDegPoissonMeasure h (integrable_pow_truncDegPoissonMeasure h 2)
  have hshift1 :
      HasSum (fun k : ℕ ↦ truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ)) E1 := by
    simpa using (hasSum_nat_add_iff' 1).mpr hsum1
  have hshift2 :
      HasSum (fun k : ℕ ↦ truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2) E2 := by
    simpa using (hasSum_nat_add_iff' 1).mpr hsum2
  have hmul_k :
      HasSum
        (fun k : ℕ ↦
          (α * (truncDegPoissonPMFReal lam α r k * (k : ℝ)) -
            lam * α * (truncDegPoissonPMFReal lam α r k * (k : ℝ) ^ 2) +
            if k = r then B * (r : ℝ) else 0) +
          truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ))
        ((α * E1 - lam * α * E2 + B * (r : ℝ)) + E1) :=
    (((hsum1.mul_left α).sub (hsum2.mul_left (lam * α))).add
      (hasSum_ite_eq r (B * (r : ℝ)))).add hshift1
  have hpt (k : ℕ) :
      truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2 =
        (α * (truncDegPoissonPMFReal lam α r k * (k : ℝ)) -
          lam * α * (truncDegPoissonPMFReal lam α r k * (k : ℝ) ^ 2) +
          if k = r then B * (r : ℝ) else 0) +
        truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ) := by
    have hid := congrArg (· * (k : ℝ)) (pmf_succ_mul_natCast lam α r k)
    have hite : (if k = r then B else 0) * (k : ℝ) = if k = r then B * (r : ℝ) else 0 := by
      by_cases hkr : k = r <;> simp [hkr]
    calc
      truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ) ^ 2
          = truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ) * (k : ℝ) +
              truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      _ = (α * truncDegPoissonPMFReal lam α r k -
              α * lam * (truncDegPoissonPMFReal lam α r k * (k : ℝ)) +
              if k = r then B else 0) * (k : ℝ) +
            truncDegPoissonPMFReal lam α r (k + 1) * ((k + 1 : ℕ) : ℝ) := by rw [← hid]
      _ = _ := by rw [add_mul, sub_mul, hite]; ring
  have heq := hshift2.unique (hmul_k.congr_fun hpt)
  have hBr : B * (r : ℝ) = α ^ (r + 1) / (r.factorial : ℝ) *
      ((r : ℝ) * degenerateDescFactorial lam 1 (r + 1) /
        (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)) := by
    dsimp only [B]; rw [pow_succ']; ring
  linarith

/-- Second raw moment of `truncDegPoissonMeasure` expressed in terms of its expectation on the
valid parameter domain. -/
theorem integral_sq_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂truncDegPoissonMeasure lam α r =
      (α + 1) / (1 + lam * α) * (∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r) +
        1 / (1 + lam * α) *
          ((r : ℝ) * degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)) *
          (α ^ (r + 1) / (r.factorial : ℝ)) := by
  have hself := integral_sq_truncDegPoissonMeasure_self_eq h
  have hne : 1 + lam * α ≠ 0 := h.one_add_mul_pos.ne'
  set E1 : ℝ := ∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure lam α r
  set E2 : ℝ := ∫ n : ℕ, (n : ℝ) ^ 2 ∂truncDegPoissonMeasure lam α r
  have hlin : (1 + lam * α) * E2 = (α + 1) * E1 +
      ((r : ℝ) * degenerateDescFactorial lam 1 (r + 1) /
        (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)) *
        (α ^ (r + 1) / (r.factorial : ℝ)) := by linarith
  calc
    E2 = 1 / (1 + lam * α) * ((1 + lam * α) * E2) := by field_simp [hne]
    _ = _ := by rw [hlin]; ring

/-- Second raw moment of any $\mathbb{N}$-valued random variable $X$ having law
`truncDegPoissonMeasure lam α r` on the valid parameter domain. -/
theorem integral_sq_of_hasLaw_truncDegPoissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {r : ℕ} (h : IsTruncDegPoissonParam lam α r)
    (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) :
    ∫ ω, (X ω : ℝ) ^ 2 ∂μ =
      (α + 1) / (1 + lam * α) * (∫ ω, (X ω : ℝ) ∂μ) +
        1 / (1 + lam * α) *
          ((r : ℝ) * degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)) *
          (α ^ (r + 1) / (r.factorial : ℝ)) := by
  rw [show (fun ω ↦ (X ω : ℝ) ^ 2) = (fun n : ℕ ↦ (n : ℝ) ^ 2) ∘ X from rfl,
    hX.integral_comp (by fun_prop),
    show (fun ω ↦ (X ω : ℝ)) = (fun n : ℕ ↦ (n : ℝ)) ∘ X from rfl,
    hX.integral_comp (by fun_prop)]
  exact integral_sq_truncDegPoissonMeasure h

/-- Closed-form variance of the canonical real-cast count under `truncDegPoissonMeasure` on the
valid parameter domain (`1 + α * lam > 0` holds automatically across `IsTruncDegPoissonParam`). -/
theorem variance_natCast_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ProbabilityTheory.variance (fun n : ℕ ↦ (n : ℝ)) (truncDegPoissonMeasure lam α r) =
      1 / (1 + α * lam) ^ 2 *
        (α + α ^ (r + 1) / (r.factorial : ℝ) *
          (degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α))) *
        (1 - α ^ (r + 1) / (r.factorial : ℝ) *
          (degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α))) +
      1 / (1 + α * lam) *
        ((r : ℝ) * degenerateDescFactorial lam 1 (r + 1) /
          (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)) *
        (α ^ (r + 1) / (r.factorial : ℝ)) := by
  have _ : IsProbabilityMeasure (truncDegPoissonMeasure lam α r) :=
    isProbabilityMeasure_truncDegPoissonMeasure h
  rw [variance_eq_sub (memLp_natCast_truncDegPoissonMeasure h 2)]
  simp only [Pi.pow_apply]
  rw [integral_sq_truncDegPoissonMeasure h, integral_truncDegPoissonMeasure h]
  have hne : 1 + α * lam ≠ 0 := h.one_add_mul_ne_zero
  have hne' : 1 + lam * α ≠ 0 := h.one_add_mul_pos.ne'
  field_simp [hne, hne']
  ring

/-- Closed-form variance of any $\mathbb{N}$-valued random variable $X$ having law
`truncDegPoissonMeasure lam α r` on the valid parameter domain. -/
theorem variance_of_hasLaw_truncDegPoissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {r : ℕ} (h : IsTruncDegPoissonParam lam α r)
    (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) :
    ProbabilityTheory.variance (fun ω ↦ (X ω : ℝ)) μ =
      1 / (1 + α * lam) ^ 2 *
        (α + α ^ (r + 1) / (r.factorial : ℝ) *
          (degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α))) *
        (1 - α ^ (r + 1) / (r.factorial : ℝ) *
          (degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α))) +
      1 / (1 + α * lam) *
        ((r : ℝ) * degenerateDescFactorial lam 1 (r + 1) /
          (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)) *
        (α ^ (r + 1) / (r.factorial : ℝ)) := by
  rw [show (fun ω ↦ (X ω : ℝ)) = (fun n : ℕ ↦ (n : ℝ)) ∘ X from rfl,
    ← variance_map (by fun_prop) hX.aemeasurable, hX.map_eq]
  exact variance_natCast_truncDegPoissonMeasure h

end Variance

/-! ### Moment generating function and $n$-th raw moment -/

section MomentsAndMGF

/-- Moment generating function identity for `truncDegPoissonMeasure` on the exponential-moment
convergence domain. -/
theorem mgf_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * Real.exp t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    ∫ m : ℕ, Real.exp ((m : ℝ) * t) ∂truncDegPoissonMeasure lam α r =
      (Real.degenerateExp lam 1 (α * Real.exp t) -
        Real.truncatedDegenerateExp lam r (α * Real.exp t)) /
      (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) := by
  have hint : Integrable (fun m : ℕ ↦ Real.exp ((m : ℝ) * t)) (truncDegPoissonMeasure lam α r) := by
    simpa only [mul_comm] using integrable_exp_mul_truncDegPoissonMeasure h ht
  have hsum_lhs := hasSum_integral_truncDegPoissonMeasure h hint
  have hparam_t : IsTruncDegPoissonParam lam (α * Real.exp t) r := by
    refine (isTruncDegPoissonParam_def lam (α * Real.exp t) r).mpr
      ⟨mul_pos h.alpha_pos (Real.exp_pos t), ?_⟩
    rcases ht with ⟨hlam, hlt⟩ | ⟨N, hrN, hN⟩
    · exact Or.inl ⟨hlam, by linarith [(abs_lt.mp hlt).1]⟩
    · exact Or.inr ⟨N, hrN, hN⟩
  have hsum_rhs := hparam_t.hasSum_tail.div_const
    (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α)
  refine hsum_lhs.unique (hsum_rhs.congr_fun fun m ↦ ?_)
  rw [truncDegPoissonPMFReal_def, Real.exp_nat_mul]
  split_ifs
  · simp
  · rw [mul_pow]
    ring

/-- Moment generating function identity for any $\mathbb{N}$-valued random variable $X$ having law
`truncDegPoissonMeasure lam α r` on the exponential-moment convergence domain. -/
theorem mgf_of_hasLaw_truncDegPoissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {r : ℕ} (h : IsTruncDegPoissonParam lam α r)
    (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * Real.exp t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    ∫ ω, Real.exp ((X ω : ℝ) * t) ∂μ =
      (Real.degenerateExp lam 1 (α * Real.exp t) -
        Real.truncatedDegenerateExp lam r (α * Real.exp t)) /
      (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) := by
  rw [show (fun ω ↦ Real.exp ((X ω : ℝ) * t)) = (fun m : ℕ ↦ Real.exp ((m : ℝ) * t)) ∘ X from rfl,
    hX.integral_comp (by fun_prop)]
  exact mgf_truncDegPoissonMeasure h ht

/-- Convergent Taylor series $\sum_{n=0}^{\infty} \mathbb{E}[X^n] \frac{t^n}{n!}
= \mathbb{E}[e^{X t}]$ of the moment generating function of `truncDegPoissonMeasure` whenever
$(\lambda \le 0 \wedge |\lambda \alpha e^{|t|}| < 1)$ or $\lambda = N^{-1}$ ($N > r$). -/
theorem hasSum_moment_mul_pow_div_factorial_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {t : ℝ}
    (ht : (lam ≤ 0 ∧ |lam * (α * Real.exp |t|)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹) :
    HasSum
      (fun n : ℕ ↦
        (∫ m : ℕ, (m : ℝ) ^ n ∂truncDegPoissonMeasure lam α r) * (t ^ n / (n.factorial : ℝ)))
      (∫ m : ℕ, Real.exp ((m : ℝ) * t) ∂truncDegPoissonMeasure lam α r) := by
  have ht_raw : (lam ≤ 0 ∧ |lam * (α * Real.exp t)| < 1) ∨ ∃ N : ℕ, r < N ∧ lam = (N : ℝ)⁻¹ := by
    rcases ht with ⟨hlam, hlt⟩ | hN
    · refine Or.inl ⟨hlam, ?_⟩
      rw [abs_mul, abs_mul] at hlt ⊢
      refine lt_of_le_of_lt ?_ hlt
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (by rw [abs_of_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos |t|)]
              exact Real.exp_le_exp.mpr (le_abs_self t))
          (abs_nonneg α))
        (abs_nonneg lam)
    · exact Or.inr hN
  let f : ℕ × ℕ → ℝ := fun nm ↦
    truncDegPoissonPMFReal lam α r nm.2 * ((nm.2 : ℝ) ^ nm.1 * (t ^ nm.1 / (nm.1.factorial : ℝ)))
  let g : ℕ × ℕ → ℝ := fun nm ↦
    truncDegPoissonPMFReal lam α r nm.2 * ((nm.2 : ℝ) ^ nm.1 * (|t| ^ nm.1 / (nm.1.factorial : ℝ)))
  have hexp_ser (u : ℝ) : HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp u
  have hg_row (m : ℕ) : HasSum (fun n : ℕ ↦ g (n, m))
      (truncDegPoissonPMFReal lam α r m * Real.exp ((m : ℝ) * |t|)) :=
    ((hexp_ser ((m : ℝ) * |t|)).mul_left (truncDegPoissonPMFReal lam α r m)).congr_fun fun n ↦ by
      dsimp only [g]; rw [mul_pow]; ring
  have hg_outer : Summable (fun m : ℕ ↦
      truncDegPoissonPMFReal lam α r m * Real.exp ((m : ℝ) * |t|)) := by
    have hint := integrable_exp_mul_truncDegPoissonMeasure h ht
    exact ((integrable_truncDegPoissonMeasure_iff h).mp hint).congr fun m ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_comm |t|]
  have hg_summ : Summable g := by
    have hnonneg (p : ℕ × ℕ) : 0 ≤ (g ∘ Equiv.prodComm ℕ ℕ) p := by
      dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, g]
      exact mul_nonneg (truncDegPoissonPMFReal_nonneg h p.1) (by positivity)
    have hswap : Summable (g ∘ Equiv.prodComm ℕ ℕ) :=
      (summable_prod_of_nonneg hnonneg).mpr
        ⟨fun m ↦ by simpa only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
            using (hg_row m).summable,
          by simpa only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
            fun m ↦ (hg_row m).tsum_eq] using hg_outer⟩
    exact (Equiv.prodComm ℕ ℕ).summable_iff.mp hswap
  have hf_summ : Summable f :=
    Summable.of_norm_bounded (g := g) hg_summ fun nm ↦ by
      dsimp only [f, g]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_pow, Nat.abs_cast, Nat.abs_cast,
        abs_of_nonneg (truncDegPoissonPMFReal_nonneg h nm.2)]
  have hf_col (n : ℕ) : HasSum (fun m : ℕ ↦ f (n, m))
      ((∫ m : ℕ, (m : ℝ) ^ n ∂truncDegPoissonMeasure lam α r) * (t ^ n / (n.factorial : ℝ))) :=
    ((hasSum_integral_truncDegPoissonMeasure h
      (integrable_pow_truncDegPoissonMeasure h n)).mul_right
        (t ^ n / (n.factorial : ℝ))).congr_fun fun m ↦ by dsimp only [f]; ring
  have hf_row (m : ℕ) : HasSum (fun n : ℕ ↦ f (n, m))
      (truncDegPoissonPMFReal lam α r m * Real.exp ((m : ℝ) * t)) :=
    ((hexp_ser ((m : ℝ) * t)).mul_left (truncDegPoissonPMFReal lam α r m)).congr_fun fun n ↦ by
      dsimp only [f]; rw [mul_pow]; ring
  have hf_outer :
      HasSum (fun m : ℕ ↦ truncDegPoissonPMFReal lam α r m * Real.exp ((m : ℝ) * t))
        (∫ m : ℕ, Real.exp ((m : ℝ) * t) ∂truncDegPoissonMeasure lam α r) :=
    hasSum_integral_truncDegPoissonMeasure h
      (by simpa only [mul_comm] using integrable_exp_mul_truncDegPoissonMeasure h ht_raw)
  have hsumm_lhs :
      Summable (fun n : ℕ ↦
        (∫ m : ℕ, (m : ℝ) ^ n ∂truncDegPoissonMeasure lam α r) * (t ^ n / (n.factorial : ℝ))) := by
    simpa only [fun n ↦ (hf_col n).tsum_eq] using hf_summ.prod
  have htsum_eq : ∑' n : ℕ, (∫ m : ℕ, (m : ℝ) ^ n ∂truncDegPoissonMeasure lam α r) *
        (t ^ n / (n.factorial : ℝ)) =
      ∫ m : ℕ, Real.exp ((m : ℝ) * t) ∂truncDegPoissonMeasure lam α r := by
    calc
      ∑' n : ℕ, (∫ m : ℕ, (m : ℝ) ^ n ∂truncDegPoissonMeasure lam α r) *
            (t ^ n / (n.factorial : ℝ))
          = ∑' n : ℕ, ∑' m : ℕ, f (n, m) := tsum_congr fun n ↦ (hf_col n).tsum_eq.symm
      _ = ∑' m : ℕ, ∑' n : ℕ, f (n, m) :=
          (hf_summ.tsum_comm' (f := fun n m ↦ f (n, m))
            (fun n ↦ (hf_col n).summable) (fun m ↦ (hf_row m).summable)).symm
      _ = ∑' m : ℕ, truncDegPoissonPMFReal lam α r m * Real.exp ((m : ℝ) * t) :=
          tsum_congr fun m ↦ (hf_row m).tsum_eq
      _ = ∫ m : ℕ, Real.exp ((m : ℝ) * t) ∂truncDegPoissonMeasure lam α r := hf_outer.tsum_eq
  exact htsum_eq ▸ hsumm_lhs.hasSum

/-- On an open interval around $0$, the moment generating function of every valid
`truncDegPoissonMeasure` expands into the convergent Taylor series of raw moments. -/
theorem exists_pos_hasSum_moment_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t| < δ →
      HasSum (fun n : ℕ ↦
        (∫ m : ℕ, (m : ℝ) ^ n ∂truncDegPoissonMeasure lam α r) * (t ^ n / (n.factorial : ℝ)))
        (∫ m : ℕ, Real.exp ((m : ℝ) * t) ∂truncDegPoissonMeasure lam α r) := by
  rcases (isTruncDegPoissonParam_def lam α r).mp h with ⟨_, ⟨hlam, hpos⟩ | ⟨N, hrN, hN⟩⟩
  · have hlt0 : |lam * (α * Real.exp 0)| < 1 := by
      rw [Real.exp_zero, mul_one,
        abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hlam h.alpha_pos.le)]; linarith
    have hcont : Continuous (fun s : ℝ ↦ |lam * (α * Real.exp s)|) := by fun_prop
    rcases Metric.eventually_nhds_iff.mp ((hcont.tendsto 0).eventually (Iio_mem_nhds hlt0)) with
      ⟨δ, hδ, hball⟩
    exact ⟨δ, hδ, fun t ht ↦ hasSum_moment_mul_pow_div_factorial_truncDegPoissonMeasure h
      (Or.inl ⟨hlam, hball (by simpa [Real.dist_eq] using ht)⟩)⟩
  · exact ⟨1, zero_lt_one, fun t _ ↦
      hasSum_moment_mul_pow_div_factorial_truncDegPoissonMeasure h (Or.inr ⟨N, hrN, hN⟩)⟩

/-- Closed-form $n$-th raw moment of `truncDegPoissonMeasure` in terms of `degenerateBellPoly`,
valid unconditionally for every `IsTruncDegPoissonParam lam α r` and every $n \in \mathbb{N}$. -/
theorem integral_pow_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (n : ℕ) :
    ∫ m : ℕ, (m : ℝ) ^ n ∂truncDegPoissonMeasure lam α r =
      Real.degenerateExp lam 1 α /
        (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
        (degenerateBellPoly lam α n -
          (Real.degenerateExp lam 1 α)⁻¹ *
            ∑ m ∈ Finset.range (r + 1),
              α ^ m / (m.factorial : ℝ) * degenerateDescFactorial lam 1 m * (m : ℝ) ^ n) := by
  have hdom : |lam * α| < 1 ∨ ∃ N : ℕ, 0 < N ∧ lam = (N : ℝ)⁻¹ := by
    rcases (isTruncDegPoissonParam_def lam α r).mp h with ⟨_, ⟨hlam, hpos⟩ | ⟨N, hrN, hN⟩⟩
    · exact Or.inl (by rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hlam h.alpha_pos.le)]
                       linarith)
    · exact Or.inr ⟨N, Nat.zero_lt_of_lt hrN, hN⟩
  have hbell := hasSum_degenerateBellPoly_series h.one_add_mul_pos hdom n
  have hhead : HasSum (fun m : ℕ ↦ if m ≤ r then
      (Real.degenerateExp lam 1 α)⁻¹ *
        (degenerateDescFactorial lam 1 m * (α ^ m / (m.factorial : ℝ))) * (m : ℝ) ^ n else 0)
      ((Real.degenerateExp lam 1 α)⁻¹ * ∑ m ∈ Finset.range (r + 1),
        α ^ m / (m.factorial : ℝ) * degenerateDescFactorial lam 1 m * (m : ℝ) ^ n) := by
    have hsum_eq : ∑ m ∈ Finset.range (r + 1), (if m ≤ r then
        (Real.degenerateExp lam 1 α)⁻¹ *
          (degenerateDescFactorial lam 1 m * (α ^ m / (m.factorial : ℝ))) * (m : ℝ) ^ n else 0) =
        (Real.degenerateExp lam 1 α)⁻¹ * ∑ m ∈ Finset.range (r + 1),
          α ^ m / (m.factorial : ℝ) * degenerateDescFactorial lam 1 m * (m : ℝ) ^ n := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]; ring
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero fun m hm ↦
      ite_eq_right (by rw [Finset.mem_range] at hm; omega)
  have hscaled := (hbell.sub hhead).mul_left
    (Real.degenerateExp lam 1 α /
      (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α))
  have hint := hasSum_integral_truncDegPoissonMeasure h (integrable_pow_truncDegPoissonMeasure h n)
  refine hint.unique (hscaled.congr_fun fun m ↦ ?_)
  rw [truncDegPoissonPMFReal_def]; split_ifs
  · simp
  · field_simp [h.degenerateExp_pos.ne', h.denom_pos.ne']; ring

/-- Closed-form $n$-th raw moment of any $\mathbb{N}$-valued random variable $X$ having law
`truncDegPoissonMeasure lam α r` on the valid parameter domain. -/
theorem moment_of_hasLaw_truncDegPoissonMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {r : ℕ} (h : IsTruncDegPoissonParam lam α r)
    (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) (n : ℕ) :
    ∫ ω, (X ω : ℝ) ^ n ∂μ =
      Real.degenerateExp lam 1 α /
        (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
        (degenerateBellPoly lam α n -
          (Real.degenerateExp lam 1 α)⁻¹ *
            ∑ m ∈ Finset.range (r + 1),
              α ^ m / (m.factorial : ℝ) * degenerateDescFactorial lam 1 m * (m : ℝ) ^ n) := by
  rw [show (fun ω ↦ (X ω : ℝ) ^ n) = (fun m : ℕ ↦ (m : ℝ) ^ n) ∘ X from rfl,
    hX.integral_comp (by fun_prop)]
  exact integral_pow_truncDegPoissonMeasure h n

/-- Zeroth raw moment normalization $\mathbb{E}[X^0] = 1$ for `truncDegPoissonMeasure` on the valid
parameter domain. -/
theorem integral_pow_zero_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    ∫ m : ℕ, (m : ℝ) ^ 0 ∂truncDegPoissonMeasure lam α r = 1 := by
  rw [integral_pow_truncDegPoissonMeasure h 0, degenerateBellPoly_zero]
  have hsum :
      ∑ m ∈ Finset.range (r + 1),
          α ^ m / (m.factorial : ℝ) * degenerateDescFactorial lam 1 m * (m : ℝ) ^ 0 =
        Real.truncatedDegenerateExp lam r α := by
    rw [Real.truncatedDegenerateExp_def]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hsum]
  field_simp [h.degenerateExp_pos.ne', h.denom_pos.ne']

/-- Consistency of the general $n$-th moment formula at $n = 1$ with the closed-form expectation
formula. -/
theorem integral_pow_one_eq_expectation {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    Real.degenerateExp lam 1 α /
        (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
        (degenerateBellPoly lam α 1 -
          (Real.degenerateExp lam 1 α)⁻¹ *
            ∑ m ∈ Finset.range (r + 1),
              α ^ m / (m.factorial : ℝ) * degenerateDescFactorial lam 1 m * (m : ℝ) ^ 1) =
      1 / (1 + α * lam) *
        (α + α ^ (r + 1) / (r.factorial : ℝ) *
          (degenerateDescFactorial lam 1 (r + 1) /
            (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α))) := by
  rw [← integral_pow_truncDegPoissonMeasure h 1, ← integral_truncDegPoissonMeasure h]
  simp only [pow_one]

end MomentsAndMGF

/-! ### Cumulative distribution function -/

section CDF

private lemma measureReal_coe_finset {μ : Measure ℕ} [IsFiniteMeasure μ] (s : Finset ℕ) :
    μ.real (s : Set ℕ) = ∑ k ∈ s, μ.real {k} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.coe_insert, ← Set.singleton_union,
      measureReal_union (Set.disjoint_singleton_left.mpr ha) (Finset.measurableSet s),
      Finset.sum_insert ha, ih]

private lemma isProbabilityMeasure_map_natCast {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) :
    IsProbabilityMeasure ((truncDegPoissonMeasure lam α r).map (Nat.cast : ℕ → ℝ)) := by
  have _ : IsProbabilityMeasure (truncDegPoissonMeasure lam α r) :=
    isProbabilityMeasure_truncDegPoissonMeasure h
  exact ⟨by rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Real measure of the discrete sublevel interval $\{0, \dots, m\}$ ($m \ge r$) under
`truncDegPoissonMeasure` on the valid parameter domain. -/
theorem measureReal_Iic_truncDegPoissonMeasure_of_ge {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {m : ℕ} (hm : r ≤ m) :
    (truncDegPoissonMeasure lam α r).real (Set.Iic m) =
      1 / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
        (Real.truncatedDegenerateExp lam m α - Real.truncatedDegenerateExp lam r α) := by
  have _ : IsProbabilityMeasure (truncDegPoissonMeasure lam α r) :=
    isProbabilityMeasure_truncDegPoissonMeasure h
  have hset : (Set.Iic m : Set ℕ) = ↑(Finset.range (m + 1)) := by ext k; simp
  rw [hset, measureReal_coe_finset,
    Finset.sum_congr rfl fun k _ ↦ truncDegPoissonMeasure_real_singleton h k]
  have hdiff : Real.truncatedDegenerateExp lam m α - Real.truncatedDegenerateExp lam r α =
      ∑ k ∈ Finset.range (m + 1),
        (degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ)) -
          if k ≤ r then degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ)) else 0) := by
    have htrunc_r : Real.truncatedDegenerateExp lam r α = ∑ k ∈ Finset.range (m + 1),
        if k ≤ r then degenerateDescFactorial lam 1 k * (α ^ k / (k.factorial : ℝ)) else 0 := by
      rw [Real.truncatedDegenerateExp_def,
        ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hm))]
      · exact Finset.sum_congr rfl fun k hk ↦
          (ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm
      · intro k _ hk
        exact ite_eq_right (by rw [Finset.mem_range] at hk; omega)
    rw [Real.truncatedDegenerateExp_def lam m α, htrunc_r, ← Finset.sum_sub_distrib]
  rw [hdiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [truncDegPoissonPMFReal_def]; split_ifs <;> ring

/-- Below the support threshold $x < r + 1$, the cumulative distribution function of the real-cast
law `(truncDegPoissonMeasure lam α r).map Nat.cast` vanishes. -/
theorem cdf_truncDegPoissonMeasure_of_lt {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {x : ℝ} (hx : x < (r : ℝ) + 1) :
    ProbabilityTheory.cdf ((truncDegPoissonMeasure lam α r).map Nat.cast) x = 0 := by
  have _ : IsProbabilityMeasure ((truncDegPoissonMeasure lam α r).map (Nat.cast : ℕ → ℝ)) :=
    isProbabilityMeasure_map_natCast h
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    Measure.map_apply (measurable_of_countable _) measurableSet_Iic]
  have hsub : ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic x) ⊆ Set.Iic r := fun k hk ↦
    Nat.lt_succ_iff.mp (Nat.cast_lt.mp (by push_cast; exact lt_of_le_of_lt hk hx))
  rw [measure_mono_null hsub (truncDegPoissonMeasure_Iic_eq_zero lam α r), ENNReal.toReal_zero]

/-- Cumulative distribution function of `(truncDegPoissonMeasure lam α r).map Nat.cast` for
$x \ge r + 1$ on the valid parameter domain. -/
theorem cdf_truncDegPoissonMeasure_of_ge {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) {x : ℝ} (hx : (r : ℝ) + 1 ≤ x) :
    ProbabilityTheory.cdf ((truncDegPoissonMeasure lam α r).map Nat.cast) x =
      1 / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
        (Real.truncatedDegenerateExp lam ⌊x⌋₊ α - Real.truncatedDegenerateExp lam r α) := by
  have _ : IsProbabilityMeasure ((truncDegPoissonMeasure lam α r).map (Nat.cast : ℕ → ℝ)) :=
    isProbabilityMeasure_map_natCast h
  have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1).trans hx
  have hpre : ((Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic x) = Set.Iic ⌊x⌋₊ := by
    ext k; simp [Nat.le_floor_iff hx0]
  have hfloor : r ≤ ⌊x⌋₊ := by
    have hr1 : r + 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
    omega
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
    Measure.map_apply (measurable_of_countable _) measurableSet_Iic, ← measureReal_def, hpre]
  exact measureReal_Iic_truncDegPoissonMeasure_of_ge h hfloor

/-- Full piecewise cumulative distribution function of
`(truncDegPoissonMeasure lam α r).map Nat.cast` on all of $\mathbb{R}$. -/
theorem cdf_truncDegPoissonMeasure {lam α : ℝ} {r : ℕ}
    (h : IsTruncDegPoissonParam lam α r) (x : ℝ) :
    ProbabilityTheory.cdf ((truncDegPoissonMeasure lam α r).map Nat.cast) x =
      if x < (r : ℝ) + 1 then 0
      else 1 / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
        (Real.truncatedDegenerateExp lam ⌊x⌋₊ α - Real.truncatedDegenerateExp lam r α) := by
  split_ifs with hx
  · exact cdf_truncDegPoissonMeasure_of_lt h hx
  · exact cdf_truncDegPoissonMeasure_of_ge h (not_lt.mp hx)

/-- Cumulative distribution function at $x \ge r + 1$ of the real-cast law of any
$\mathbb{N}$-valued random variable $X$ having law `truncDegPoissonMeasure lam α r`. -/
theorem cdf_of_hasLaw_truncDegPoissonMeasure_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {r : ℕ} (h : IsTruncDegPoissonParam lam α r)
    (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) {x : ℝ} (hx : (r : ℝ) + 1 ≤ x) :
    ProbabilityTheory.cdf (μ.map (fun ω ↦ (X ω : ℝ))) x =
      1 / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
        (Real.truncatedDegenerateExp lam ⌊x⌋₊ α - Real.truncatedDegenerateExp lam r α) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  rw [show (fun ω ↦ (X ω : ℝ)) = (Nat.cast : ℕ → ℝ) ∘ X from rfl,
    ← AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable hX.aemeasurable, hX.map_eq]
  exact cdf_truncDegPoissonMeasure_of_ge h hx

/-- Sublevel probability $\mu.\mathrm{real}\,\{\omega \mid (X\,\omega : \mathbb{R}) \le x\}$ for
$x \ge r + 1$ and any $\mathbb{N}$-valued random variable $X$ having law
`truncDegPoissonMeasure lam α r`. -/
theorem prob_le_of_hasLaw_truncDegPoissonMeasure_of_ge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℕ} {lam α : ℝ} {r : ℕ} (h : IsTruncDegPoissonParam lam α r)
    (hX : HasLaw X (truncDegPoissonMeasure lam α r) μ) {x : ℝ} (hx : (r : ℝ) + 1 ≤ x) :
    μ.real {ω | (X ω : ℝ) ≤ x} =
      1 / (Real.degenerateExp lam 1 α - Real.truncatedDegenerateExp lam r α) *
        (Real.truncatedDegenerateExp lam ⌊x⌋₊ α - Real.truncatedDegenerateExp lam r α) := by
  have hx0 : 0 ≤ x := (by positivity : (0 : ℝ) ≤ (r : ℝ) + 1).trans hx
  have hmeas : MeasurableSet {k : ℕ | (k : ℝ) ≤ x} :=
    measurableSet_Iic.preimage (measurable_of_countable (Nat.cast : ℕ → ℝ))
  rw [hX.measureReal_eq hmeas]
  have hset : {k : ℕ | (k : ℝ) ≤ x} = Set.Iic ⌊x⌋₊ := by ext k; simp [Nat.le_floor_iff hx0]
  have hfloor : r ≤ ⌊x⌋₊ := by
    have hr1 : r + 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx)
    omega
  rw [hset]
  exact measureReal_Iic_truncDegPoissonMeasure_of_ge h hfloor

end CDF

/-! ### Non-vacuity and concrete evaluation witness -/

/-- Non-vacuity witness on the non-degenerate valid parameter tuple
$(\lambda, \alpha, r) = (1/4, 2, 1)$ ($r \ge 1$, $\lambda \neq 0$, multi-atom support $\{2, 3, 4\}$)
certifying exact rational evaluations of the expectation, second and third raw moments, positive
variance, and nontrivial cumulative distribution value at $x = 5/2$. -/
theorem exists_moments_witness :
    IsTruncDegPoissonParam (1 / 4) 2 1 ∧
      ∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure (1 / 4) 2 1 = 76 / 33 ∧
      ∫ n : ℕ, (n : ℝ) ^ 2 ∂truncDegPoissonMeasure (1 / 4) 2 1 = 184 / 33 ∧
      ProbabilityTheory.variance (fun n : ℕ ↦ (n : ℝ)) (truncDegPoissonMeasure (1 / 4) 2 1) =
        296 / 1089 ∧
      0 < ProbabilityTheory.variance (fun n : ℕ ↦ (n : ℝ)) (truncDegPoissonMeasure (1 / 4) 2 1) ∧
      ∫ n : ℕ, (n : ℝ) ^ 3 ∂truncDegPoissonMeasure (1 / 4) 2 1 = 472 / 33 ∧
      ProbabilityTheory.cdf ((truncDegPoissonMeasure (1 / 4) 2 1).map Nat.cast) (5 / 2) = 8 / 11 ∧
      0 < ProbabilityTheory.cdf ((truncDegPoissonMeasure (1 / 4) 2 1).map Nat.cast) (5 / 2) ∧
      ProbabilityTheory.cdf ((truncDegPoissonMeasure (1 / 4) 2 1).map Nat.cast) (5 / 2) < 1 := by
  have hparam : IsTruncDegPoissonParam (1 / 4) 2 1 :=
    (isTruncDegPoissonParam_def (1 / 4) 2 1).mpr ⟨by norm_num, Or.inr ⟨4, by omega, by norm_num⟩⟩
  have hexp : Real.degenerateExp (1 / 4) 1 2 = 81 / 16 := by
    rw [Real.degenerateExp_of_ne_zero (by norm_num),
      show (1 : ℝ) / (1 / 4) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have htrunc1 : Real.truncatedDegenerateExp (1 / 4) 1 2 = 3 := by
    norm_num [Real.truncatedDegenerateExp_def, Finset.sum_range_succ,
      degenerateDescFactorial_def, Finset.prod_range_succ]
  have htrunc2 : Real.truncatedDegenerateExp (1 / 4) 2 2 = 9 / 2 := by
    norm_num [Real.truncatedDegenerateExp_def, Finset.sum_range_succ,
      degenerateDescFactorial_def, Finset.prod_range_succ]
  have hdesc2 : degenerateDescFactorial (1 / 4 : ℝ) 1 2 = 3 / 4 := by
    norm_num [degenerateDescFactorial_def, Finset.prod_range_succ]
  have hbell3 : degenerateBellPoly (1 / 4) 2 3 = 56 / 9 := by
    norm_num [degenerateBellPoly_def, Finset.sum_range_succ, Nat.stirlingSecond,
      degenerateDescFactorial_def, Finset.prod_range_succ]
  have hE1 : ∫ n : ℕ, (n : ℝ) ∂truncDegPoissonMeasure (1 / 4) 2 1 = 76 / 33 := by
    rw [integral_truncDegPoissonMeasure hparam, hexp, htrunc1, hdesc2]
    norm_num
  have hE2 : ∫ n : ℕ, (n : ℝ) ^ 2 ∂truncDegPoissonMeasure (1 / 4) 2 1 = 184 / 33 := by
    rw [integral_sq_truncDegPoissonMeasure hparam, hE1, hexp, htrunc1, hdesc2]
    norm_num
  have hVar :
      ProbabilityTheory.variance (fun n : ℕ ↦ (n : ℝ)) (truncDegPoissonMeasure (1 / 4) 2 1) =
        296 / 1089 := by
    rw [variance_natCast_truncDegPoissonMeasure hparam, hexp, htrunc1, hdesc2]
    norm_num
  have hE3 : ∫ n : ℕ, (n : ℝ) ^ 3 ∂truncDegPoissonMeasure (1 / 4) 2 1 = 472 / 33 := by
    rw [integral_pow_truncDegPoissonMeasure hparam 3, hexp, htrunc1, hbell3]
    norm_num [Finset.sum_range_succ, degenerateDescFactorial_def, Finset.prod_range_succ]
  have hfloor : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by positivity)]
    norm_num
  have hCdf :
      ProbabilityTheory.cdf ((truncDegPoissonMeasure (1 / 4) 2 1).map Nat.cast) (5 / 2) =
        8 / 11 := by
    rw [cdf_truncDegPoissonMeasure_of_ge hparam (by norm_num), hfloor, hexp, htrunc1, htrunc2]
    norm_num
  exact ⟨hparam, hE1, hE2, hVar, by linarith, hE3, hCdf, by linarith, by linarith⟩

end Papers.arxiv_2104_13522
