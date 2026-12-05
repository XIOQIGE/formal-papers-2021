module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seong-Ho Park, "Dimorphic properties of Bernoulli
random variable", arXiv:2112.14886 (v1), https://arxiv.org/abs/2112.14886. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import Papers.arxiv_2112_14886.BernoulliSums

/-!
# Degenerate Stirling Generating Identity and Theorem 3 (`arXiv:2112.14886` §§1, 3)

This module formalizes the real convergent exponential generating identity `\eqref{5}` for the
degenerate Stirling numbers of the second kind (Section 1) and the expectation expression of
Theorem 3 (Section 3, `\eqref{23}`–`\eqref{25}`) from Taekyun Kim, Dae San Kim, Hyunseok Lee, and
Seong-Ho Park, *Dimorphic properties of Bernoulli random variable* (`arXiv:2112.14886v1`,
`main.tex`).

All paper-specific definitions and theorems live in `namespace Papers.arxiv_2112_14886`.

## Main declarations

- `Papers.arxiv_2112_14886.hasSum_degenerateStirlingSecond_div_factorial`,
  `Papers.arxiv_2112_14886.tsum_degenerateStirlingSecond_div_factorial`,
  `Papers.arxiv_2112_14886.tsum_add_degenerateStirlingSecond_div_factorial`: convergent real
  exponential generating series
  $\frac{1}{k!}(e_\lambda(t) - 1)^k = \sum_{n=k}^{\infty} S_{2,\lambda}(n, k) \frac{t^n}{n!}$
  for $|\lambda t| < 1$ (`\eqref{5}`).
- `Papers.arxiv_2112_14886.sum_Icc_degenerateStirlingSecond_mul_signedStirlingFirst`,
  `Papers.arxiv_2112_14886.degenerateDescPochhammer_succ_eq_X_mul_sum_stirling`,
  `Papers.arxiv_2112_14886.degenerateDescFactorial_succ_eq_mul_sum_stirling`: shifted Stirling
  orthogonality and expansion of $(X)_{n+1,\lambda}$ (`\eqref{23}`).
- `Papers.arxiv_2112_14886.degenerateDescFactorial_succ_eq_factorial_mul_prod`,
  `Papers.arxiv_2112_14886.degenerateDescFactorial_succ_eq_factorial_mul_integral`: product and
  probabilistic generating-function factorizations (`\eqref{24}`).
- `Papers.arxiv_2112_14886.integral_one_add_pow_bernoulliPartialSum`,
  `Papers.arxiv_2112_14886.integral_factorial_mul_one_sub_div_pow_harmonicSum`,
  `Papers.arxiv_2112_14886.stirling_sum_generating_eq_factorial_mul_integral`: polynomial and
  binomial generating identities (`\eqref{25}`).
- `Papers.arxiv_2112_14886.theorem3_stirling_sum_eq_expectation_choose`: **Theorem 3**
  expressing $\sum_{m=l}^{n} S_{2,\lambda}(n+1, m+1) S_1(m+1, l+1)$ in terms of
  $E[\binom{Y_n}{l}]$ for $0 \le l \le n$ and every $\lambda \in \mathbb{R}$.

## Source correspondence

- Section 1 (`\eqref{5}`, lines 106–109): `hasSum_degenerateStirlingSecond_div_factorial`,
  `tsum_degenerateStirlingSecond_div_factorial`, `tsum_add_degenerateStirlingSecond_div_factorial`
  (complementing `\eqref{1}`–`\eqref{4}` in `Stirling`, `DegenerateStirling`, `DegenerateBell`,
  and `DegenerateStirlingSecond`).
- Section 3 (`\eqref{23}`, lines 228–233): `degenerateDescPochhammer_succ_eq_X_mul_sum_stirling`,
  `degenerateDescFactorial_succ_eq_mul_sum_stirling`.
- Section 3 (`\eqref{24}`, lines 234–240):
  `degenerateDescFactorial_succ_eq_factorial_mul_prod`,
  `degenerateDescFactorial_succ_eq_factorial_mul_integral`.
- Section 3 (`\eqref{25}`, lines 241–247): `integral_one_add_pow_bernoulliPartialSum`,
  `integral_factorial_mul_one_sub_div_pow_harmonicSum`,
  `stirling_sum_generating_eq_factorial_mul_integral`.
- Section 3 (Theorem 3, lines 249–254): `theorem3_stirling_sum_eq_expectation_choose`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ProbabilityTheory

namespace Papers.arxiv_2112_14886

/-! ### Section 1 convergent generating series `\eqref{5}` -/

/-- Convergent real exponential generating series `\eqref{5}`:
$\sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{t^n}{n!} = \frac{1}{k!} (e_\lambda(t) - 1)^k$
for all $\lambda, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_degenerateStirlingSecond_div_factorial {lam t : ℝ} (h : |lam * t| < 1) (k : ℕ) :
    HasSum (fun n : ℕ ↦ degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ)) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp h).1]
  have hdegpow : ∀ j : ℕ, (Real.degenerateExp lam 1 t) ^ j = Real.degenerateExp lam (j : ℝ) t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hbin : (Real.degenerateExp lam 1 t - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp lam (j : ℝ) t := by
    rw [sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hdegpow]; ring
  have hsum : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ))))
      ((Real.degenerateExp lam 1 t - 1) ^ k) := by
    rw [hbin]
    exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp h).mul_left _
  have hterm : (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam (j : ℝ) n * (t ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ ↦ (k.factorial : ℝ) *
        (degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ))) := by
    funext n
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← factorial_mul_degenerateStirlingSecond_eq_sum lam n k, mul_assoc]
  rw [hterm] at hsum
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

/-- `tsum` form of `\eqref{5}`: $\frac{1}{k!} (e_\lambda(t) - 1)^k =
\sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{t^n}{n!}$ for all $|\lambda t| < 1$. -/
theorem tsum_degenerateStirlingSecond_div_factorial {lam t : ℝ} (h : |lam * t| < 1) (k : ℕ) :
    (Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ) =
      ∑' n : ℕ, degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_degenerateStirlingSecond_div_factorial h k).tsum_eq.symm

/-- Shifted-index form of `\eqref{5}` matching $\sum_{n=k}^{\infty}$:
$\frac{1}{k!} (e_\lambda(t) - 1)^k =
\sum_{m=0}^{\infty} S_{2, \lambda}(m + k, k) \frac{t^{m + k}}{(m + k)!}$
for all $|\lambda t| < 1$. -/
theorem tsum_add_degenerateStirlingSecond_div_factorial {lam t : ℝ} (h : |lam * t| < 1) (k : ℕ) :
    (Real.degenerateExp lam 1 t - 1) ^ k / (k.factorial : ℝ) =
      ∑' m : ℕ, degenerateStirlingSecond lam (m + k) k *
        (t ^ (m + k) / ((m + k).factorial : ℝ)) := by
  have hhas := (hasSum_nat_add_iff' k).mpr (hasSum_degenerateStirlingSecond_div_factorial h k)
  have hzero :
      ∑ n ∈ Finset.range k, degenerateStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [degenerateStirlingSecond_eq_zero_of_lt lam (Finset.mem_range.mp hn), zero_mul]
  rw [hzero, sub_zero] at hhas
  simpa only [add_comm k] using hhas.tsum_eq.symm

/-! ### Section 3 polynomial expansions, `\eqref{23}`–`\eqref{25}`, and Theorem 3 -/

/-- Shifted interval form of Stirling orthogonality:
$\sum_{m=l}^{n} S_{2, \lambda}(n + 1, m + 1) S_1(m + 1, l + 1) = S_{1, \lambda}(n + 1, l + 1)$. -/
theorem sum_Icc_degenerateStirlingSecond_mul_signedStirlingFirst {A : Type*} [CommRing A]
    (lam : A) (n l : ℕ) :
    ∑ m ∈ Finset.Icc l n,
        degenerateStirlingSecond lam (n + 1) (m + 1) *
          (Nat.signedStirlingFirst (m + 1) (l + 1) : A) =
      degenerateStirlingFirst lam (n + 1) (l + 1) := by
  have h := sum_degenerateStirlingSecond_mul_signedStirlingFirst lam (n + 1) (l + 1)
  rw [Finset.sum_range_succ'] at h
  simp only [degenerateStirlingSecond_succ_zero, zero_mul, add_zero] at h
  refine (Finset.sum_subset (fun m hm ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2)) fun m hm hnot ↦ ?_).trans h
  have hml : m + 1 < l + 1 := by
    have hm' := Finset.mem_range.mp hm
    rw [Finset.mem_Icc] at hnot
    omega
  rw [Nat.signedStirlingFirst_eq_zero_of_lt hml, Int.cast_zero, mul_zero]

/-- Polynomial Stirling expansion `\eqref{23}` in $A[X]$ over any commutative ring $A$:
$(X)_{n+1,\lambda} = X \sum_{l=0}^{n} \bigl(\sum_{m=l}^{n} S_{2,\lambda}(n+1, m+1)
S_1(m+1, l+1)\bigr) X^l$. -/
theorem degenerateDescPochhammer_succ_eq_X_mul_sum_stirling {A : Type*} [CommRing A]
    (lam : A) (n : ℕ) :
    degenerateDescPochhammer A lam (n + 1) =
      Polynomial.X * ∑ l ∈ Finset.range (n + 1),
        Polynomial.C (∑ m ∈ Finset.Icc l n,
          degenerateStirlingSecond lam (n + 1) (m + 1) *
            (Nat.signedStirlingFirst (m + 1) (l + 1) : A)) *
          (Polynomial.X : Polynomial A) ^ l := by
  rw [degenerateDescPochhammer_eq_sum_degenerateStirlingFirst, Finset.sum_range_succ']
  simp only [degenerateStirlingFirst_succ_zero, map_zero, pow_zero, mul_one, add_zero,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sum_Icc_degenerateStirlingSecond_mul_signedStirlingFirst]
  rw [mul_comm Polynomial.X, mul_assoc, ← pow_succ]

/-- Scalar evaluation of `\eqref{23}` over any commutative ring $A$. -/
theorem degenerateDescFactorial_succ_eq_mul_sum_stirling {A : Type*} [CommRing A]
    (lam x : A) (n : ℕ) :
    degenerateDescFactorial lam x (n + 1) =
      x * ∑ l ∈ Finset.range (n + 1),
        (∑ m ∈ Finset.Icc l n,
          degenerateStirlingSecond lam (n + 1) (m + 1) *
            (Nat.signedStirlingFirst (m + 1) (l + 1) : A)) *
          x ^ l := by
  have h := congrArg (Polynomial.eval x) (degenerateDescPochhammer_succ_eq_X_mul_sum_stirling lam n)
  simpa [Polynomial.eval_finsetSum] using h

/-- Algebraic product factorization `\eqref{24}` over any characteristic-zero field $K$:
$(x)_{n+1,\lambda} = n!\, (-1)^n \lambda^n x \prod_{j=1}^{n} (1 - x / (\lambda j))$ for
$\lambda \neq 0$. -/
theorem degenerateDescFactorial_succ_eq_factorial_mul_prod {K : Type*} [Field K] [CharZero K]
    {lam : K} (hlam : lam ≠ 0) (x : K) (n : ℕ) :
    degenerateDescFactorial lam x (n + 1) =
      (n.factorial : K) * (-1 : K) ^ n * lam ^ n * x *
        ∏ j ∈ Finset.Icc 1 n, (1 - x / (lam * (j : K))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, ih, Finset.prod_Icc_succ_top (by omega), Nat.factorial_succ]
    have hn0 : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast
    field_simp [hlam, hn0]
    ring

/-- Probabilistic product form `\eqref{24}` over $\mathbb{R}$:
$(x)_{n+1,\lambda} = n!\, (-1)^n \lambda^n x\, E[(1 - x / \lambda)^{Y_n}]$ for $\lambda \neq 0$. -/
theorem degenerateDescFactorial_succ_eq_factorial_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℕ} (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P)
    (x : ℝ) :
    degenerateDescFactorial lam x (n + 1) =
      (n.factorial : ℝ) * (-1 : ℝ) ^ n * lam ^ n * x *
        ∫ ω, (1 - x / lam) ^ bernoulliPartialSum X n ω ∂P := by
  rw [degenerateDescFactorial_succ_eq_factorial_mul_prod hlam x n]
  have heq :
      (∫ ω, (1 - x / lam) ^ bernoulliPartialSum X n ω ∂P) =
        ∏ j ∈ Finset.Icc 1 n, (1 - x / (lam * (j : ℝ))) := by
    have h1 : (1 - x / lam) = 1 + (-x) / lam := by ring
    simp_rw [h1, integral_one_add_div_pow_harmonicSum_real hlam hindep hX (-x)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]

private lemma integrable_choose_bernoulliPartialSum {𝕜 Ω : Type*} [RCLike 𝕜]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℕ → Ω → ℕ} {n : ℕ} {p : ℕ → unitInterval}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ W j.1) P)
    (hW : ∀ j ∈ Finset.Icc 1 n, HasLaw (W j) Ber((1 : ℕ), 0, p j) P) (l : ℕ) :
    Integrable (fun ω ↦ (Nat.choose (bernoulliPartialSum W n ω) l : 𝕜)) P :=
  (hasLaw_bernoulliPartialSum hindep hW).integrable_fun_comp
    (TauCeti.Probability.integrable_poissonBinomialMeasure (fun k : ℕ ↦ (Nat.choose k l : 𝕜)) _)

/-- Binomial expectation expansion
$E[(1 + w)^{S_n}] = \sum_{l=0}^{n} E[\binom{S_n}{l}] w^l$
for any sum $S_n$ of $n$ independent Bernoulli random variables over $\mathbb{R}$ or
$\mathbb{C}$. -/
theorem integral_one_add_pow_bernoulliPartialSum {𝕜 Ω : Type*} [RCLike 𝕜]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ℕ → Ω → ℕ} {n : ℕ} {p : ℕ → unitInterval}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ W j.1) P)
    (hW : ∀ j ∈ Finset.Icc 1 n, HasLaw (W j) Ber((1 : ℕ), 0, p j) P) (w : 𝕜) :
    ∫ ω, (1 + w) ^ bernoulliPartialSum W n ω ∂P =
      ∑ l ∈ Finset.range (n + 1),
        (∫ ω, (Nat.choose (bernoulliPartialSum W n ω) l : 𝕜) ∂P) * w ^ l := by
  have hle := ae_bernoulliPartialSum_le hindep hW
  have hcongr :
      (fun ω ↦ (1 + w) ^ bernoulliPartialSum W n ω) =ᵐ[P]
        fun ω ↦ ∑ l ∈ Finset.range (n + 1),
          (Nat.choose (bernoulliPartialSum W n ω) l : 𝕜) * w ^ l := by
    refine hle.mono fun ω hω ↦ ?_
    dsimp only
    have hbinom :
        (1 + w) ^ bernoulliPartialSum W n ω =
          ∑ l ∈ Finset.range (bernoulliPartialSum W n ω + 1),
            (Nat.choose (bernoulliPartialSum W n ω) l : 𝕜) * w ^ l := by
      rw [add_comm (1 : 𝕜) w, add_pow]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [mul_comm]
    rw [hbinom]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hω)) fun l _ hnot ↦ ?_
    have hgt : bernoulliPartialSum W n ω < l := by
      simp only [Finset.mem_range, not_lt] at hnot
      exact hnot
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
  rw [integral_congr_ae hcongr,
    integral_finsetSum (Finset.range (n + 1)) fun l _ ↦
      (integrable_choose_bernoulliPartialSum hindep hW l).mul_const (w ^ l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  exact integral_mul_const _ _

/-- Second equality of `\eqref{25}` over $\mathbb{C}$ (for $\lambda \neq 0$):
$n!\, (-1)^n \lambda^n z\, E[(1 - z / \lambda)^{Y_n}] =
z \sum_{l=0}^{n} (-1)^{n - l} \lambda^{n - l} n!\, E[\binom{Y_n}{l}] z^l$. -/
theorem integral_factorial_mul_one_sub_div_pow_harmonicSum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℕ} {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P)
    (z : ℂ) :
    (n.factorial : ℂ) * (-1 : ℂ) ^ n * (lam : ℂ) ^ n * z *
        ∫ ω, (1 - z / (lam : ℂ)) ^ bernoulliPartialSum X n ω ∂P =
      z * ∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ (n - l) * (lam : ℂ) ^ (n - l) * (n.factorial : ℂ) *
          (∫ ω, (Nat.choose (bernoulliPartialSum X n ω) l : ℂ) ∂P) * z ^ l := by
  have hsub : (1 : ℂ) - z / (lam : ℂ) = 1 + (-(z / (lam : ℂ))) := sub_eq_add_neg _ _
  simp_rw [hsub, integral_one_add_pow_bernoulliPartialSum hindep hX (-(z / (lam : ℂ)))]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hpow : (lam : ℂ) ^ n = (lam : ℂ) ^ (n - l) * (lam : ℂ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hln]
  have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ l = (-1 : ℂ) ^ (n - l) := by
    have hsplit : n + l = (n - l) + 2 * l := by omega
    rw [← pow_add, hsplit, pow_add, pow_mul]
    norm_num
  rw [neg_pow (z / (lam : ℂ)) l, div_pow, hpow]
  field_simp [pow_ne_zero l hlam0]
  rw [← hsign]
  ring

private lemma prod_one_add_C_div_natDegree_le (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (1 + Polynomial.C (1 / (j : ℝ)) * Polynomial.X)).natDegree ≤ n := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ j ∈ Finset.Icc 1 n, (1 + Polynomial.C (1 / (j : ℝ)) * Polynomial.X).natDegree
        ≤ ∑ _j ∈ Finset.Icc 1 n, 1 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Polynomial.C_1, add_comm, Polynomial.natDegree_add_C]
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    _ = n := by simp

private lemma prod_one_add_C_div_coeff_self (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (1 + Polynomial.C (1 / (j : ℝ)) * Polynomial.X)).coeff n =
      1 / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    set Q : Polynomial ℝ :=
      ∏ j ∈ Finset.Icc 1 n, (1 + Polynomial.C (1 / (j : ℝ)) * Polynomial.X)
    have hlt : Q.natDegree < n + 1 := Nat.lt_succ_of_le (prod_one_add_C_div_natDegree_le n)
    have hq0 : Q.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [mul_add, mul_one, mul_left_comm Q, Polynomial.coeff_add, hq0, zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X, ih, Nat.factorial_succ]
    have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    push_cast
    field_simp [hn0, hn1]

private lemma integral_choose_self_harmonicSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} {n : ℕ}
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P) :
    ∫ ω, (Nat.choose (bernoulliPartialSum X n ω) n : ℝ) ∂P = 1 / (n.factorial : ℝ) := by
  let P₁ : Polynomial ℝ := ∑ l ∈ Finset.range (n + 1),
    Polynomial.C (∫ ω, (Nat.choose (bernoulliPartialSum X n ω) l : ℝ) ∂P) * Polynomial.X ^ l
  let P₂ : Polynomial ℝ := ∏ j ∈ Finset.Icc 1 n, (1 + Polynomial.C (1 / (j : ℝ)) * Polynomial.X)
  have hfun : P₁ = P₂ := by
    refine Polynomial.funext fun z ↦ ?_
    simp only [P₁, P₂, Polynomial.eval_finsetSum, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow]
    rw [← integral_one_add_pow_bernoulliPartialSum hindep hX z]
    have hdiv : ∀ w : ℝ, 1 + w = 1 + w / (1 : ℝ) := fun w ↦ by ring
    simp_rw [hdiv z, integral_one_add_div_pow_harmonicSum_real one_ne_zero hindep hX z]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff n) hfun
  have hp1 : P₁.coeff n = ∫ ω, (Nat.choose (bernoulliPartialSum X n ω) n : ℝ) ∂P := by
    simp only [P₁, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
  rw [hp1, prod_one_add_C_div_coeff_self] at hcoeff
  exact hcoeff

/-- **Theorem 3** (`arXiv:2112.14886`, Section 3): for $0 \le l \le n$ and every
$\lambda \in \mathbb{R}$,
$\sum_{m=l}^{n} S_{2,\lambda}(n+1, m+1) S_1(m+1, l+1) =
(-1)^{n - l} \lambda^{n - l} n!\, E[\binom{Y_n}{l}]$. -/
theorem theorem3_stirling_sum_eq_expectation_choose {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℕ} {n l : ℕ} (hl : l ≤ n) (lam : ℝ)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P) :
    ∑ m ∈ Finset.Icc l n,
        degenerateStirlingSecond lam (n + 1) (m + 1) *
          (Nat.signedStirlingFirst (m + 1) (l + 1) : ℝ) =
      (-1 : ℝ) ^ (n - l) * lam ^ (n - l) * (n.factorial : ℝ) *
        ∫ ω, (Nat.choose (bernoulliPartialSum X n ω) l : ℝ) ∂P := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [sum_Icc_degenerateStirlingSecond_mul_signedStirlingFirst (0 : ℝ) n l,
      degenerateStirlingFirst_zero_left]
    rcases eq_or_lt_of_le hl with hEq | hlt
    · rw [hEq]
      simp only [↓reduceIte, Nat.sub_self, pow_zero, one_mul]
      rw [integral_choose_self_harmonicSum hindep hX]
      have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn0]
    · have hne : n ≠ l := by omega
      have hsub0 : n - l ≠ 0 := by omega
      simp [hne, zero_pow hsub0]
  · let P₁ : Polynomial ℝ := Polynomial.X * ∑ k ∈ Finset.range (n + 1),
      Polynomial.C (∑ m ∈ Finset.Icc k n,
        degenerateStirlingSecond lam (n + 1) (m + 1) *
          (Nat.signedStirlingFirst (m + 1) (k + 1) : ℝ)) *
        (Polynomial.X : Polynomial ℝ) ^ k
    let P₂ : Polynomial ℝ := Polynomial.X * ∑ k ∈ Finset.range (n + 1),
      Polynomial.C ((-1 : ℝ) ^ (n - k) * lam ^ (n - k) * (n.factorial : ℝ) *
        ∫ ω, (Nat.choose (bernoulliPartialSum X n ω) k : ℝ) ∂P) *
        (Polynomial.X : Polynomial ℝ) ^ k
    have hfun : P₁ = P₂ := by
      refine Polynomial.funext fun z ↦ ?_
      have hp1 : P₁.eval z = degenerateDescFactorial lam z (n + 1) := by
        rw [degenerateDescFactorial_succ_eq_mul_sum_stirling lam z n]
        simp only [P₁, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum,
          Polynomial.eval_C, Polynomial.eval_pow]
      rw [hp1, degenerateDescFactorial_succ_eq_factorial_mul_integral n hlam hindep hX z]
      have hsub : 1 - z / lam = 1 + (-(z / lam)) := sub_eq_add_neg (1 : ℝ) (z / lam)
      simp_rw [hsub, integral_one_add_pow_bernoulliPartialSum hindep hX (-(z / lam))]
      simp only [P₂, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Polynomial.eval_C, Polynomial.eval_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpow : lam ^ n = lam ^ (n - k) * lam ^ k := by rw [← pow_add, Nat.sub_add_cancel hkn]
      have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (n - k) := by
        have hsplit : n + k = (n - k) + 2 * k := by omega
        rw [← pow_add, hsplit, pow_add, pow_mul]
        norm_num
      rw [neg_pow (z / lam) k, div_pow, hpow]
      field_simp [pow_ne_zero k hlam]
      rw [← hsign]
      ring
    have hcoeff := congrArg (fun q : Polynomial ℝ ↦ q.coeff (l + 1)) hfun
    simp only [P₁, P₂, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_range] at hcoeff
    split_ifs at hcoeff with hlt
    · exact hcoeff
    · exact absurd (Nat.lt_succ_of_le hl) hlt

/-- Full polynomial generating identity `\eqref{25}` over $\mathbb{R}$: equating the Stirling sum
generating polynomial directly to both $n!(-1)^n \lambda^n z E[(1 - z/\lambda)^{Y_n}]$ and
$z \sum_{l=0}^n (-1)^{n-l} \lambda^{n-l} n! E[\binom{Y_n}{l}] z^l$. -/
theorem stirling_sum_generating_eq_factorial_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℕ} {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P)
    (z : ℝ) :
    z * ∑ l ∈ Finset.range (n + 1),
        (∑ m ∈ Finset.Icc l n,
          degenerateStirlingSecond lam (n + 1) (m + 1) *
            (Nat.signedStirlingFirst (m + 1) (l + 1) : ℝ)) * z ^ l =
      (n.factorial : ℝ) * (-1 : ℝ) ^ n * lam ^ n * z *
        ∫ ω, (1 - z / lam) ^ bernoulliPartialSum X n ω ∂P ∧
      (n.factorial : ℝ) * (-1 : ℝ) ^ n * lam ^ n * z *
          ∫ ω, (1 - z / lam) ^ bernoulliPartialSum X n ω ∂P =
        z * ∑ l ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - l) * lam ^ (n - l) * (n.factorial : ℝ) *
            (∫ ω, (Nat.choose (bernoulliPartialSum X n ω) l : ℝ) ∂P) * z ^ l := by
  have hfirst :
      z * ∑ l ∈ Finset.range (n + 1),
          (∑ m ∈ Finset.Icc l n,
            degenerateStirlingSecond lam (n + 1) (m + 1) *
              (Nat.signedStirlingFirst (m + 1) (l + 1) : ℝ)) * z ^ l =
        (n.factorial : ℝ) * (-1 : ℝ) ^ n * lam ^ n * z *
          ∫ ω, (1 - z / lam) ^ bernoulliPartialSum X n ω ∂P := by
    rw [← degenerateDescFactorial_succ_eq_mul_sum_stirling,
      degenerateDescFactorial_succ_eq_factorial_mul_integral n hlam hindep hX z]
  refine ⟨hfirst, ?_⟩
  rw [← hfirst, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have h3 := theorem3_stirling_sum_eq_expectation_choose hln lam hindep hX
  have heq := congrArg (fun c : ℝ ↦ z * (c * z ^ l)) h3
  rw [← heq]

end Papers.arxiv_2112_14886
