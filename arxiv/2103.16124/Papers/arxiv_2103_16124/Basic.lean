module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kalyan Chakraborty, Takao Komatsu,
   "Generalized hypergeometric Bernoulli numbers", arXiv:2103.16124,
   https://arxiv.org/abs/2103.16124, DOI: https://doi.org/10.1007/s13398-021-01042-2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import Papers.arxiv_2103_16124.Defs

/-!
# Basic Properties and Analytic Generating Series of Generalized Hypergeometric Bernoulli Numbers

This module formalizes the Section 1–2 identities and the real and complex analytic exponential
generating functions on $|t| < 2\pi / f$ and $\|t\| < 2\pi / f$ from Chakraborty and Komatsu,
*Generalized hypergeometric Bernoulli numbers* (`main.tex`,
`arXiv:2103.16124`):

1. **Howard's hypergeometric Bernoulli generating series and denominator nonvanishing**: explicit
   nonvanishing of $e^t - \sum_{k=0}^{N-1} t^k / k!$ on $0 < \|t\| < 2\pi$ ($1 \le N$) and real and
   complex `HasSum` identities via ${}_1F_1(1; N + 1; t)$ and truncated-exponential quotients.
2. **Section 2 expressions and specializations**: expression via $B_{N, n}(a / f)$, $N = 1$
   specialization to `DirichletCharacter.generalizedBernoulli`, binomial expansion via $B_{N, k}$,
   and modulus-one trivial-character evaluations.
3. **Real and complex analytic generating functions for $B_{N, n, \chi}(x)$ and $B_{N, n, \chi}$**:
   denominator nonvanishing on $0 < \|t\| < 2\pi / f$ and `HasSum` identities over $\mathbb{C}$ and
   $\mathbb{R}$ in both holomorphic kernel and off-zero quotient forms.

## Main declarations

- `Papers.arxiv_2103_16124.complex_exp_sub_sum_ne_zero`,
  `Papers.arxiv_2103_16124.real_exp_sub_sum_ne_zero`,
  `Papers.arxiv_2103_16124.hasSum_bernoulliHypergeom_div_kummerM_complex`,
  `Papers.arxiv_2103_16124.hasSum_bernoulliHypergeom_div_complex`,
  `Papers.arxiv_2103_16124.hasSum_bernoulliHypergeom_div_kummerM_real`,
  `Papers.arxiv_2103_16124.hasSum_bernoulliHypergeom_div_real`
- `Papers.arxiv_2103_16124.hypergeomBernoulli_eq_sum_eval_bernoulliHypergeom`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_left`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_eq_sum_choose_bernoulliHypergeom`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_modOne`,
  `Papers.arxiv_2103_16124.hypergeomBernoulli_one_one_modOne`
- `Papers.arxiv_2103_16124.complex_exp_sub_sum_mul_ne_zero`,
  `Papers.arxiv_2103_16124.real_exp_sub_sum_mul_ne_zero`,
  `Papers.arxiv_2103_16124.hasSum_hypergeomBernoulliPoly_complex`,
  `Papers.arxiv_2103_16124.hasSum_hypergeomBernoulli_complex`,
  `Papers.arxiv_2103_16124.hasSum_hypergeomBernoulliPoly_div_complex`,
  `Papers.arxiv_2103_16124.hasSum_hypergeomBernoulli_div_complex`,
  `Papers.arxiv_2103_16124.hasSum_hypergeomBernoulliPoly_kummerM_real`,
  `Papers.arxiv_2103_16124.hasSum_hypergeomBernoulli_kummerM_real`,
  `Papers.arxiv_2103_16124.hasSum_hypergeomBernoulliPoly_div_real`,
  `Papers.arxiv_2103_16124.hasSum_hypergeomBernoulli_div_real`

## Source correspondence

- `main.tex` (`arXiv:2103.16124`):
  - Section 1, Eq. (1.1) (`main.tex:104–107`):
    `hasSum_bernoulliHypergeom_div_kummerM_complex`, `hasSum_bernoulliHypergeom_div_complex`,
    `hasSum_bernoulliHypergeom_div_kummerM_real`, `hasSum_bernoulliHypergeom_div_real`
  - Section 1, Eq. (1.2) and $N = 1$ reduction (`main.tex:125–132`):
    `hypergeomBernoulli_one_left`, `hasSum_hypergeomBernoulli_complex`,
    `hasSum_hypergeomBernoulli_div_complex`, `hasSum_hypergeomBernoulli_kummerM_real`,
    `hasSum_hypergeomBernoulli_div_real`
  - Section 2, Proposition 1 (`main.tex:138–155`):
    `hypergeomBernoulli_one_modOne`, `hypergeomBernoulli_one_one_modOne`
  - Section 2, Proposition 2 (`main.tex:191–197`) and Corollary 1 (`main.tex:219–225`):
    `hypergeomBernoulli_eq_sum_eval_bernoulliHypergeom`,
    `hypergeomBernoulli_eq_sum_choose_bernoulliHypergeom`
  - Section 3, Eq. (3.1) (`main.tex:244–248`):
    `hasSum_hypergeomBernoulliPoly_complex`, `hasSum_hypergeomBernoulliPoly_div_complex`,
    `hasSum_hypergeomBernoulliPoly_kummerM_real`, `hasSum_hypergeomBernoulliPoly_div_real`

## Formalization notes

None in this module (analytic convergence and Proposition 1 assume $1 \le N$, and at $N = 1, f = 1$
Proposition 1 gives $B_{1, 1, \mathbf{1}} = 1 / 2$ while $B_{1, n, \mathbf{1}} = B_n$ for $n \ne 1$
under $B_1 = -1 / 2$).
-/

public section

namespace Papers.arxiv_2103_16124

open Finset

section KummerGeneratingSeries

private lemma aeval_zero_bernoulliHypergeom_complex (N n : ℕ) :
    Polynomial.aeval (0 : ℂ) (Polynomial.bernoulliHypergeom N n) =
      (Bernoulli.bernoulliHypergeom N n : ℂ) := by
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.eval_zero_map,
    Polynomial.eval_zero_bernoulliHypergeom]
  rfl

/-- For `1 ≤ N` and `0 < ‖t‖ < 2 * π`, the truncated-exponential denominator
`exp t - ∑ k < N, t ^ k / k!` is nonzero in `ℂ`. -/
theorem complex_exp_sub_sum_ne_zero {N : ℕ} (hN : 1 ≤ N) {t : ℂ} (ht0 : t ≠ 0)
    (ht : ‖t‖ < 2 * Real.pi) :
    Complex.exp t - ∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℂ) ≠ 0 := by
  rw [← Complex.pow_div_factorial_mul_kummerM_one_add_one N t]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero N ht0) (Nat.cast_ne_zero.mpr N.factorial_ne_zero))
    (Complex.kummerM_one_add_one_ne_zero_of_norm_lt_two_pi hN ht)

/-- For `1 ≤ N` and `0 < |t| < 2 * π`, the truncated-exponential denominator
`exp t - ∑ k < N, t ^ k / k!` is nonzero in `ℝ`. -/
theorem real_exp_sub_sum_ne_zero {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < 2 * Real.pi) :
    Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℝ) ≠ 0 := by
  intro hzero
  refine complex_exp_sub_sum_ne_zero hN (Complex.ofReal_ne_zero.mpr ht0)
    (by simpa [Complex.norm_real] using ht) ?_
  have hcast :
      (Complex.exp (t : ℂ) - ∑ k ∈ Finset.range N, (t : ℂ) ^ k / (k.factorial : ℂ)) =
        ((Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast [← Complex.ofReal_exp]
    rfl
  rw [hcast, hzero, Complex.ofReal_zero]

/-- Complex exponential generating series for Howard's hypergeometric Bernoulli numbers
$B_{N, n}$ via `1 / Complex.kummerM 1 (N + 1) t` on `‖t‖ < 2 * π` (`1 ≤ N`). -/
theorem hasSum_bernoulliHypergeom_div_kummerM_complex {N : ℕ} (hN : 1 ≤ N)
    {t : ℂ} (ht : ‖t‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (Bernoulli.bernoulliHypergeom N n : ℂ) * t ^ n / (n.factorial : ℂ))
      (1 / Complex.kummerM 1 ((N : ℂ) + 1) t) := by
  have hsum := Bernoulli.hasSum_aeval_bernoulliHypergeom_mul_pow_div_factorial hN (0 : ℂ) ht
  rw [Bernoulli.hypergeomBernoulliGenKernel_def, zero_mul, Complex.exp_zero] at hsum
  exact hsum.congr_fun fun n ↦ by rw [aeval_zero_bernoulliHypergeom_complex]

/-- Complex exponential generating series for Howard's hypergeometric Bernoulli numbers
$B_{N, n}$ in truncated-exponential quotient form on `0 < ‖t‖ < 2 * π` (`1 ≤ N`). -/
theorem hasSum_bernoulliHypergeom_div_complex {N : ℕ} (hN : 1 ≤ N)
    {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (Bernoulli.bernoulliHypergeom N n : ℂ) * t ^ n / (n.factorial : ℂ))
      ((t ^ N / (N.factorial : ℂ)) /
        (Complex.exp t - ∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℂ))) := by
  have hsum := Bernoulli.hasSum_aeval_bernoulliHypergeom_mul_pow_div_factorial hN (0 : ℂ) ht
  rw [Bernoulli.hypergeomBernoulliGenKernel_of_ne_zero N 0 ht0, zero_mul, Complex.exp_zero,
    mul_one] at hsum
  exact hsum.congr_fun fun n ↦ by rw [aeval_zero_bernoulliHypergeom_complex]

/-- Real exponential generating series for Howard's hypergeometric Bernoulli numbers
$B_{N, n}$ via `1 / Real.kummerM 1 (N + 1) t` on `|t| < 2 * π` (`1 ≤ N`). -/
theorem hasSum_bernoulliHypergeom_div_kummerM_real {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (Bernoulli.bernoulliHypergeom N n : ℝ) * t ^ n / (n.factorial : ℝ))
      (1 / Real.kummerM 1 ((N : ℝ) + 1) t) := by
  have hC := hasSum_bernoulliHypergeom_div_kummerM_complex hN (t := (t : ℂ))
    (by simpa [Complex.norm_real] using ht)
  have hre := Complex.reCLM.hasSum hC
  have hk : Complex.kummerM 1 ((N : ℂ) + 1) (t : ℂ) =
      (Real.kummerM 1 ((N : ℝ) + 1) t : ℂ) := by
    simpa using Real.complex_kummerM_ofReal 1 ((N : ℝ) + 1) t
  rw [hk, ← Complex.ofReal_one, ← Complex.ofReal_div] at hre
  refine hre.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [show (Bernoulli.bernoulliHypergeom N n : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
      (((Bernoulli.bernoulliHypergeom N n : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.ofReal_re]

/-- Real exponential generating series for Howard's hypergeometric Bernoulli numbers
$B_{N, n}$ in truncated-exponential quotient form on `0 < |t| < 2 * π` (`1 ≤ N`). -/
theorem hasSum_bernoulliHypergeom_div_real {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (Bernoulli.bernoulliHypergeom N n : ℝ) * t ^ n / (n.factorial : ℝ))
      ((t ^ N / (N.factorial : ℝ)) /
        (Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℝ))) := by
  have hC := hasSum_bernoulliHypergeom_div_complex hN (Complex.ofReal_ne_zero.mpr ht0)
    (by simpa [Complex.norm_real] using ht)
  have hre := Complex.reCLM.hasSum hC
  have hrhs :
      (((t : ℂ) ^ N / (N.factorial : ℂ)) /
          (Complex.exp (t : ℂ) - ∑ k ∈ Finset.range N, (t : ℂ) ^ k / (k.factorial : ℂ))) =
        ((((t ^ N / (N.factorial : ℝ)) /
          (Real.exp t - ∑ k ∈ Finset.range N, t ^ k / (k.factorial : ℝ)) : ℝ)) : ℂ) := by
    push_cast [← Complex.ofReal_exp]
    rfl
  rw [hrhs] at hre
  refine hre.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [show (Bernoulli.bernoulliHypergeom N n : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
      (((Bernoulli.bernoulliHypergeom N n : ℝ) * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) by
      push_cast; rfl,
    Complex.ofReal_re]

end KummerGeneratingSeries

section Section2Identities

variable {f : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Expression of generalized hypergeometric Bernoulli numbers in terms of hypergeometric
Bernoulli polynomials evaluated at `a / f`:
$B_{N, n, \chi} = f^{n - N} \sum_{a=1}^f \chi(a) B_{N, n}(a / f)$. -/
theorem hypergeomBernoulli_eq_sum_eval_bernoulliHypergeom [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulli χ N n =
      algebraMap ℚ R ((f : ℚ) ^ ((n : ℤ) - N)) *
        ∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) *
            algebraMap ℚ R ((Polynomial.bernoulliHypergeom N n).eval ((a : ℚ) / f)) := by
  rw [← eval_zero_hypergeomBernoulliPoly,
    eval_hypergeomBernoulliPoly_eq_sum_aeval_bernoulliHypergeom]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [zero_add, ← map_natCast (algebraMap ℚ R) a, ← map_mul, inv_mul_eq_div,
    ← Polynomial.eval_map_algebraMap, Polynomial.eval_map, Polynomial.eval₂_at_apply]

/-- At $N = 1$, $B_{1, n, \chi}$ coincides with `DirichletCharacter.generalizedBernoulli`. -/
theorem hypergeomBernoulli_one_left [NeZero f] (χ : DirichletCharacter R f) (n : ℕ) :
    hypergeomBernoulli χ 1 n = χ.generalizedBernoulli n := by
  rw [hypergeomBernoulli_eq_sum_eval_bernoulliHypergeom,
    DirichletCharacter.generalizedBernoulli_def, Nat.cast_one, Polynomial.bernoulliHypergeom_one]
  congr 1
  exact sum_Icc_eq_sum_zmod fun m b ↦
    χ b * algebraMap ℚ R ((Polynomial.bernoulli n).eval ((m : ℚ) / f))

/-- Binomial expansion of $B_{N, n, \chi}$ in terms of hypergeometric Bernoulli numbers $B_{N, k}$:
$B_{N, n, \chi} = \sum_{a=1}^f \chi(a) \sum_{k=0}^n \binom{n}{k} B_{N, k} a^{n - k} f^{k - N}$. -/
theorem hypergeomBernoulli_eq_sum_choose_bernoulliHypergeom [NeZero f]
    (χ : DirichletCharacter R f) (N n : ℕ) :
    hypergeomBernoulli χ N n =
      ∑ a ∈ Finset.Icc 1 f,
        χ (a : ZMod f) *
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N k) *
              (a : R) ^ (n - k) * algebraMap ℚ R ((f : ℚ) ^ ((k : ℤ) - N)) := by
  rw [hypergeomBernoulli_eq_sum_eval_bernoulliHypergeom, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have heval :
      (Polynomial.bernoulliHypergeom N n).eval ((a : ℚ) / f) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℚ) * Bernoulli.bernoulliHypergeom N k * ((a : ℚ) / f) ^ (n - k) := by
    simpa [Polynomial.aeval_def] using
      Polynomial.aeval_bernoulliHypergeom_eq_sum (R := ℚ) N n ((a : ℚ) / f)
  rw [heval, map_sum, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hf0 : (f : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hq :
      (f : ℚ) ^ ((n : ℤ) - N) * ((n.choose k : ℚ) * Bernoulli.bernoulliHypergeom N k *
          ((a : ℚ) / f) ^ (n - k)) =
        (n.choose k : ℚ) * Bernoulli.bernoulliHypergeom N k * (a : ℚ) ^ (n - k) *
          (f : ℚ) ^ ((k : ℤ) - N) := by
    rw [div_pow, ← zpow_natCast (f : ℚ) (n - k)]
    have hz : (f : ℚ) ^ ((n : ℤ) - N) / (f : ℚ) ^ ((n - k : ℕ) : ℤ) =
        (f : ℚ) ^ ((k : ℤ) - N) := by
      rw [← zpow_sub₀ hf0]
      congr 1
      omega
    calc
      (f : ℚ) ^ ((n : ℤ) - N) *
            ((n.choose k : ℚ) * Bernoulli.bernoulliHypergeom N k * ((a : ℚ) ^ (n - k) /
              (f : ℚ) ^ ((n - k : ℕ) : ℤ)))
          = (n.choose k : ℚ) * Bernoulli.bernoulliHypergeom N k * (a : ℚ) ^ (n - k) *
              ((f : ℚ) ^ ((n : ℤ) - N) / (f : ℚ) ^ ((n - k : ℕ) : ℤ)) := by ring
      _ = _ := by rw [hz]
  rw [← map_mul, hq]
  simp only [map_mul, map_pow, map_natCast]

end Section2Identities

section ModOneIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Evaluation of $B_{N, n, \mathbf{1}}$ for the trivial character of modulus $1$ and $1 \le N$ in
terms of `Bernoulli.bernoulliHypergeom N`. -/
theorem hypergeomBernoulli_one_modOne {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    hypergeomBernoulli (1 : DirichletCharacter R 1) N n =
      if n = N then
        1 + ∑ m ∈ Finset.range N,
          (N.choose m : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N (N - m))
      else
        ∑ m ∈ Finset.range (min (N - 1) n + 1),
          (n.choose m : R) * algebraMap ℚ R (Bernoulli.bernoulliHypergeom N (n - m)) := by
  rw [hypergeomBernoulli_eq_sum_eval_bernoulliHypergeom]
  simp only [Nat.cast_one, one_zpow, map_one, one_mul, Finset.Icc_self, Finset.sum_singleton,
    div_one, Polynomial.eval_one_bernoulliHypergeom hN n, map_add, map_sum, map_mul, map_natCast]
  split_ifs with hnN
  · have hmin : min (N - 1) N + 1 = N := by omega
    rw [hnN, hmin, map_one]
  · simp

/-- At $N = 1$ and modulus $f = 1$, $B_{1, n, \mathbf{1}}$ equals $1 / 2$ for $n = 1$ and the
classical Bernoulli number `bernoulli n` for $n \ne 1$. -/
theorem hypergeomBernoulli_one_one_modOne (n : ℕ) :
    hypergeomBernoulli (1 : DirichletCharacter R 1) 1 n =
      if n = 1 then algebraMap ℚ R (1 / 2) else algebraMap ℚ R (bernoulli n) := by
  rw [hypergeomBernoulli_one_left, DirichletCharacter.generalizedBernoulli_modOne]
  split_ifs with hn
  · subst hn
    rw [bernoulli'_one]
  · rw [bernoulli_eq_bernoulli'_of_ne_one hn]

end ModOneIdentities

section AnalyticEGF

variable {f : ℕ} [NeZero f]

/-- For `1 ≤ N` and `0 < ‖t‖ < 2 * π / f`, the rescaled truncated-exponential denominator
`exp (f * t) - ∑ k < N, (f * t) ^ k / k!` is nonzero in `ℂ`. -/
theorem complex_exp_sub_sum_mul_ne_zero {N : ℕ} (hN : 1 ≤ N) {t : ℂ} (ht0 : t ≠ 0)
    (ht : ‖t‖ < 2 * Real.pi / f) :
    Complex.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℂ) ≠ 0 := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (NeZero.pos f)
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hft : ‖(f : ℂ) * t‖ < 2 * Real.pi := by
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_lt_mul_of_pos_left ht hf_pos).trans_eq (mul_div_cancel₀ _ hf_pos.ne')
  exact complex_exp_sub_sum_ne_zero hN (mul_ne_zero hf_ne ht0) hft

/-- For `1 ≤ N` and `0 < |t| < 2 * π / f`, the rescaled truncated-exponential denominator
`exp (f * t) - ∑ k < N, (f * t) ^ k / k!` is nonzero in `ℝ`. -/
theorem real_exp_sub_sum_mul_ne_zero {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht0 : t ≠ 0)
    (ht : |t| < 2 * Real.pi / f) :
    Real.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℝ) ≠ 0 := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (NeZero.pos f)
  have hft : |(f : ℝ) * t| < 2 * Real.pi := by
    rw [abs_mul, abs_of_pos hf_pos]
    exact (mul_lt_mul_of_pos_left ht hf_pos).trans_eq (mul_div_cancel₀ _ hf_pos.ne')
  exact real_exp_sub_sum_ne_zero hN (mul_ne_zero hf_pos.ne' ht0) hft

/-- Convergent exponential generating series of the generalized hypergeometric Bernoulli polynomials
over `ℂ` on `‖t‖ < 2 * π / f` in kernel form (`1 ≤ N`). -/
theorem hasSum_hypergeomBernoulliPoly_complex {N : ℕ} (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ f) (x : ℂ) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi / f) :
    HasSum (fun n : ℕ ↦ (hypergeomBernoulliPoly χ N n).eval x * t ^ n / (n.factorial : ℂ))
      ((f : ℂ)⁻¹ ^ N *
        ∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) * Bernoulli.hypergeomBernoulliGenKernel N ((x + a) / f) (f * t)) := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (NeZero.pos f)
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hft : ‖(f : ℂ) * t‖ < 2 * Real.pi := by
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_lt_mul_of_pos_left ht hf_pos).trans_eq (mul_div_cancel₀ _ hf_pos.ne')
  have ha (a : ℕ) :
      HasSum
        (fun n : ℕ ↦
          χ (a : ZMod f) *
            (Polynomial.aeval ((x + a) / f) (Polynomial.bernoulliHypergeom N n) *
              ((f : ℂ) * t) ^ n / (n.factorial : ℂ)))
        (χ (a : ZMod f) * Bernoulli.hypergeomBernoulliGenKernel N ((x + a) / f) (f * t)) :=
    (Bernoulli.hasSum_aeval_bernoulliHypergeom_mul_pow_div_factorial hN ((x + a) / f)
      hft).mul_left _
  have hsum := (hasSum_sum (s := Finset.Icc 1 f) fun a _ ↦ ha a).mul_left ((f : ℂ)⁻¹ ^ N)
  refine hsum.congr_fun fun n ↦ ?_
  rw [eval_hypergeomBernoulliPoly_eq_sum_aeval_bernoulliHypergeom]
  have hfpow :
      algebraMap ℚ ℂ ((f : ℚ) ^ ((n : ℤ) - N)) = (f : ℂ)⁻¹ ^ N * (f : ℂ) ^ n := by
    rw [map_zpow₀, map_natCast, inv_pow, ← zpow_natCast (f : ℂ) N,
      ← zpow_natCast (f : ℂ) n, ← zpow_neg, ← zpow_add₀ hf_ne]
    congr 1
    omega
  rw [hfpow, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hxdiv : algebraMap ℚ ℂ (f : ℚ)⁻¹ * (x + (a : ℂ)) = (x + a) / f := by
    rw [map_inv₀, map_natCast, inv_mul_eq_div]
  rw [hxdiv, mul_pow]
  ring

/-- Convergent exponential generating series of the generalized hypergeometric Bernoulli numbers
over `ℂ` on `‖t‖ < 2 * π / f` in kernel form (`1 ≤ N`). -/
theorem hasSum_hypergeomBernoulli_complex {N : ℕ} (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ f) {t : ℂ} (ht : ‖t‖ < 2 * Real.pi / f) :
    HasSum (fun n : ℕ ↦ hypergeomBernoulli χ N n * t ^ n / (n.factorial : ℂ))
      ((f : ℂ)⁻¹ ^ N *
        ∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) * Bernoulli.hypergeomBernoulliGenKernel N ((a : ℂ) / f) (f * t)) := by
  simpa only [eval_zero_hypergeomBernoulliPoly, zero_add] using
    hasSum_hypergeomBernoulliPoly_complex hN χ 0 ht

/-- Convergent exponential generating series of the generalized hypergeometric Bernoulli polynomials
over `ℂ` on `0 < ‖t‖ < 2 * π / f` in truncated-exponential quotient form (`1 ≤ N`). -/
theorem hasSum_hypergeomBernoulliPoly_div_complex {N : ℕ} (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ f) (x : ℂ) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 2 * Real.pi / f) :
    HasSum (fun n : ℕ ↦ (hypergeomBernoulliPoly χ N n).eval x * t ^ n / (n.factorial : ℂ))
      (∑ a ∈ Finset.Icc 1 f,
        χ (a : ZMod f) * (t ^ N * Complex.exp ((x + a) * t) / (N.factorial : ℂ)) /
          (Complex.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℂ))) := by
  have hf_ne : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hft0 : (f : ℂ) * t ≠ 0 := mul_ne_zero hf_ne ht0
  have hsum := hasSum_hypergeomBernoulliPoly_complex hN χ x ht
  have hrhs :
      (f : ℂ)⁻¹ ^ N *
          ∑ a ∈ Finset.Icc 1 f,
            χ (a : ZMod f) * Bernoulli.hypergeomBernoulliGenKernel N ((x + a) / f) (f * t) =
        ∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) * (t ^ N * Complex.exp ((x + a) * t) / (N.factorial : ℂ)) /
            (Complex.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Bernoulli.hypergeomBernoulliGenKernel_of_ne_zero N ((x + a) / f) hft0]
    have harg : (x + a) / f * (f * t) = (x + a) * t := by
      field_simp [hf_ne]
    have hpow : (f : ℂ)⁻¹ ^ N * (f * t) ^ N = t ^ N := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hf_ne, one_pow, one_mul]
    rw [harg]
    calc
      (f : ℂ)⁻¹ ^ N *
            (χ (a : ZMod f) *
              (((f : ℂ) * t) ^ N * Complex.exp ((x + a) * t) / (N.factorial : ℂ) /
                (Complex.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℂ))))
          = χ (a : ZMod f) * (((f : ℂ)⁻¹ ^ N * (f * t) ^ N) * Complex.exp ((x + a) * t) /
              (N.factorial : ℂ)) /
              (Complex.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℂ)) := by
            ring
      _ = _ := by rw [hpow]
  rwa [hrhs] at hsum

/-- Convergent exponential generating series of the generalized hypergeometric Bernoulli numbers
over `ℂ` on `0 < ‖t‖ < 2 * π / f` in truncated-exponential quotient form (`1 ≤ N`). -/
theorem hasSum_hypergeomBernoulli_div_complex {N : ℕ} (hN : 1 ≤ N)
    (χ : DirichletCharacter ℂ f) {t : ℂ} (ht0 : t ≠ 0) (ht : ‖t‖ < 2 * Real.pi / f) :
    HasSum (fun n : ℕ ↦ hypergeomBernoulli χ N n * t ^ n / (n.factorial : ℂ))
      (∑ a ∈ Finset.Icc 1 f,
        χ (a : ZMod f) * (t ^ N * Complex.exp ((a : ℂ) * t) / (N.factorial : ℂ)) /
          (Complex.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℂ))) := by
  simpa only [eval_zero_hypergeomBernoulliPoly, zero_add] using
    hasSum_hypergeomBernoulliPoly_div_complex hN χ 0 ht0 ht

private lemma eval_map_self_apply {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Polynomial R) (x : R) :
    (p.map φ).eval (φ x) = φ (p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n r => simp

private lemma hypergeomBernoulliPoly_real_ofReal (χ : DirichletCharacter ℝ f) (N n : ℕ) (x : ℝ) :
    (hypergeomBernoulliPoly (χ.ringHomComp Complex.ofRealHom) N n).eval (x : ℂ) =
      (((hypergeomBernoulliPoly χ N n).eval x : ℝ) : ℂ) := by
  rw [← map_hypergeomBernoulliPoly χ Complex.ofRealHom N n]
  exact eval_map_self_apply Complex.ofRealHom (hypergeomBernoulliPoly χ N n) x

/-- Real convergent exponential generating series of the generalized hypergeometric Bernoulli
polynomials on `|t| < 2 * π / f` in Kummer form (`1 ≤ N`). -/
theorem hasSum_hypergeomBernoulliPoly_kummerM_real {N : ℕ} (hN : 1 ≤ N)
    (χ : DirichletCharacter ℝ f) (x : ℝ) {t : ℝ} (ht : |t| < 2 * Real.pi / f) :
    HasSum (fun n : ℕ ↦ (hypergeomBernoulliPoly χ N n).eval x * t ^ n / (n.factorial : ℝ))
      ((f : ℝ)⁻¹ ^ N *
        ∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) *
            (Real.exp ((x + a) * t) / Real.kummerM 1 ((N : ℝ) + 1) (f * t))) := by
  set χC : DirichletCharacter ℂ f := χ.ringHomComp Complex.ofRealHom
  have hχ (a : ℕ) : χC (a : ZMod f) = ((χ (a : ZMod f) : ℝ) : ℂ) := rfl
  have hC := hasSum_hypergeomBernoulliPoly_complex hN χC (x : ℂ) (t := (t : ℂ))
    (by simpa [Complex.norm_real] using ht)
  have hf0 : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne f)
  have hrhs :
      ((f : ℂ)⁻¹ ^ N *
          ∑ a ∈ Finset.Icc 1 f,
            χC (a : ZMod f) *
              Bernoulli.hypergeomBernoulliGenKernel N (((x : ℂ) + a) / f) (f * t)) =
        (((f : ℝ)⁻¹ ^ N *
          ∑ a ∈ Finset.Icc 1 f,
            χ (a : ZMod f) *
              (Real.exp ((x + a) * t) / Real.kummerM 1 ((N : ℝ) + 1) (f * t)) : ℝ) : ℂ) := by
    have hk : Complex.kummerM 1 ((N : ℂ) + 1) ((f * t : ℝ) : ℂ) =
        (Real.kummerM 1 ((N : ℝ) + 1) (f * t) : ℂ) := by
      simpa using Real.complex_kummerM_ofReal 1 ((N : ℝ) + 1) (f * t)
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_sum, Complex.ofReal_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have harg : (((x : ℂ) + a) / f) * (f * t) = ((x + a : ℝ) * t : ℝ) := by
      push_cast
      field_simp [hf0]
    rw [Bernoulli.hypergeomBernoulliGenKernel_def, harg, ← Complex.ofReal_exp,
      show (f : ℂ) * (t : ℂ) = ((f * t : ℝ) : ℂ) by push_cast; rfl, hk, hχ]
  rw [hrhs] at hC
  have hre := Complex.reCLM.hasSum hC
  refine hre.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [hypergeomBernoulliPoly_real_ofReal]
  rw [show (((hypergeomBernoulliPoly χ N n).eval x : ℝ) : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
      ((((hypergeomBernoulliPoly χ N n).eval x * t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re]

/-- Real convergent exponential generating series of the generalized hypergeometric Bernoulli
numbers on `|t| < 2 * π / f` in Kummer form (`1 ≤ N`). -/
theorem hasSum_hypergeomBernoulli_kummerM_real {N : ℕ} (hN : 1 ≤ N)
    (χ : DirichletCharacter ℝ f) {t : ℝ} (ht : |t| < 2 * Real.pi / f) :
    HasSum (fun n : ℕ ↦ hypergeomBernoulli χ N n * t ^ n / (n.factorial : ℝ))
      ((f : ℝ)⁻¹ ^ N *
        ∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) *
            (Real.exp ((a : ℝ) * t) / Real.kummerM 1 ((N : ℝ) + 1) (f * t))) := by
  simpa only [eval_zero_hypergeomBernoulliPoly, zero_add] using
    hasSum_hypergeomBernoulliPoly_kummerM_real hN χ 0 ht

/-- Real convergent exponential generating series of the generalized hypergeometric Bernoulli
polynomials on `0 < |t| < 2 * π / f` in truncated-exponential quotient form (`1 ≤ N`). -/
theorem hasSum_hypergeomBernoulliPoly_div_real {N : ℕ} (hN : 1 ≤ N)
    (χ : DirichletCharacter ℝ f) (x : ℝ) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi / f) :
    HasSum (fun n : ℕ ↦ (hypergeomBernoulliPoly χ N n).eval x * t ^ n / (n.factorial : ℝ))
      (∑ a ∈ Finset.Icc 1 f,
        χ (a : ZMod f) * (t ^ N * Real.exp ((x + a) * t) / (N.factorial : ℝ)) /
          (Real.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℝ))) := by
  set χC : DirichletCharacter ℂ f := χ.ringHomComp Complex.ofRealHom
  have hχ (a : ℕ) : χC (a : ZMod f) = ((χ (a : ZMod f) : ℝ) : ℂ) := rfl
  have hC := hasSum_hypergeomBernoulliPoly_div_complex hN χC (x : ℂ)
    (Complex.ofReal_ne_zero.mpr ht0) (by simpa [Complex.norm_real] using ht)
  have hrhs :
      (∑ a ∈ Finset.Icc 1 f,
          χC (a : ZMod f) *
            ((t : ℂ) ^ N * Complex.exp (((x : ℂ) + a) * t) / (N.factorial : ℂ)) /
            (Complex.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℂ))) =
        ((∑ a ∈ Finset.Icc 1 f,
          χ (a : ZMod f) * (t ^ N * Real.exp ((x + a) * t) / (N.factorial : ℝ)) /
            (Real.exp (f * t) -
              ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℝ)) : ℝ) : ℂ) := by
    simp only [hχ, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_exp]
  rw [hrhs] at hC
  have hre := Complex.reCLM.hasSum hC
  refine hre.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply, Complex.reCLM_apply]
  rw [hypergeomBernoulliPoly_real_ofReal]
  rw [show (((hypergeomBernoulliPoly χ N n).eval x : ℝ) : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
      ((((hypergeomBernoulliPoly χ N n).eval x * t ^ n / (n.factorial : ℝ)) : ℝ) : ℂ) by
    push_cast; rfl, Complex.ofReal_re]

/-- Real convergent exponential generating series of the generalized hypergeometric Bernoulli
numbers on `0 < |t| < 2 * π / f` in truncated-exponential quotient form (`1 ≤ N`). -/
theorem hasSum_hypergeomBernoulli_div_real {N : ℕ} (hN : 1 ≤ N)
    (χ : DirichletCharacter ℝ f) {t : ℝ} (ht0 : t ≠ 0) (ht : |t| < 2 * Real.pi / f) :
    HasSum (fun n : ℕ ↦ hypergeomBernoulli χ N n * t ^ n / (n.factorial : ℝ))
      (∑ a ∈ Finset.Icc 1 f,
        χ (a : ZMod f) * (t ^ N * Real.exp ((a : ℝ) * t) / (N.factorial : ℝ)) /
          (Real.exp (f * t) - ∑ k ∈ Finset.range N, (f * t) ^ k / (k.factorial : ℝ))) := by
  simpa only [eval_zero_hypergeomBernoulliPoly, zero_add] using
    hasSum_hypergeomBernoulliPoly_div_real hN χ 0 ht0 ht

end AnalyticEGF

end Papers.arxiv_2103_16124
