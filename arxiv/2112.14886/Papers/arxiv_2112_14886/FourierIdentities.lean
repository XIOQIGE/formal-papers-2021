module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seong-Ho Park, "Dimorphic properties of Bernoulli
random variable", arXiv:2112.14886 (v1), https://arxiv.org/abs/2112.14886. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirlingSecond
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2112_14886.CanonicalSpace
public import Papers.arxiv_2112_14886.StirlingIdentities

/-!
# Fourier Contour Identities and Theorem 4 (`arXiv:2112.14886` §3)

This module formalizes the Fourier orthogonality computation, Gamma-ratio identities,
`\eqref{26}`–`\eqref{28}`, and **Theorem 4** (with the intended expectation $E[\cdot]$ restored)
from Section 3 of Taekyun Kim, Dae San Kim, Hyunseok Lee, and Seong-Ho Park, *Dimorphic properties
of Bernoulli random variable* (`arXiv:2112.14886v1`, `main.tex`),
together with a probabilistic evaluation of the contour integral and a concrete canonical
probability-space verification.

All paper-specific definitions and theorems live in `namespace Papers.arxiv_2112_14886`.

## Main declarations

- `Papers.arxiv_2112_14886.integral_exp_I_mul_int_eq`,
  `Papers.arxiv_2112_14886.fourier_integral_harmonicSum`: Fourier orthogonality and
  `\eqref{26}`.
- `Papers.arxiv_2112_14886.prod_one_add_div_eq_gamma_div`,
  `Papers.arxiv_2112_14886.prod_one_add_div_eq_gamma_div_mul`,
  `Papers.arxiv_2112_14886.fourier_integral_deformedSum_eq_choose`: Gamma-ratio identities and
  `\eqref{27}`.
- `Papers.arxiv_2112_14886.stirling_sum_eq_gamma_ratio_mul_fourier_add_one`,
  `Papers.arxiv_2112_14886.stirling_sum_eq_gamma_ratio_mul_fourier`: `\eqref{28}` (both Gamma
  expressions, with $E[\cdot]$ restored).
- `Papers.arxiv_2112_14886.fourier_integral_eq_prob`: probabilistic evaluation of the restored
  contour integral as $P(Z_{n,\lambda}(\alpha) = l)$.
- `Papers.arxiv_2112_14886.theorem4_fourier_integral_eq_gamma_ratio_mul_stirling_sum`:
  **Theorem 4** (with $E[\cdot]$ restored).
- `Papers.arxiv_2112_14886.exists_canonical_stirling_fourier_witness`: concrete verification of
  Theorems 3 and 4 at $n = 2, l = 1, \alpha = 1, \lambda = 1 / 2$.

## Source correspondence

- `\eqref{26}` (`main.tex:256-261`): `integral_exp_I_mul_int_eq`, `fourier_integral_harmonicSum`.
- `\eqref{27}` (`main.tex:264-270`): `prod_one_add_div_eq_gamma_div`,
  `fourier_integral_deformedSum_eq_choose`.
- `\eqref{28}` (`main.tex:272-276`, with $E[\cdot]$ restored): `prod_one_add_div_eq_gamma_div_mul`,
  `stirling_sum_eq_gamma_ratio_mul_fourier_add_one`, `stirling_sum_eq_gamma_ratio_mul_fourier`.
- Theorem 4 (`main.tex:278-283`, with $E[\cdot]$ restored):
  `theorem4_fourier_integral_eq_gamma_ratio_mul_stirling_sum`.

## Formalization Notes

Theorem 4 and `\eqref{28}` in `arXiv:2112.14886v1` omit the expectation operator $E$ around
$\exp(i\theta(Z_{n,\lambda}(\alpha) - l))$ inside the $\theta$-integral; the intended expectation
$E[\exp(i\theta(Z_{n,\lambda}(\alpha) - l))]$ (matching `\eqref{27}`) is restored here. See
`Papers/arxiv_2112_14886/Errata.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped unitInterval ProbabilityTheory

namespace Papers.arxiv_2112_14886

/-- Complex Fourier orthogonality on $[-\pi, \pi]$:
$\frac{1}{2\pi} \int_{-\pi}^{\pi} e^{i \theta k}\, d\theta = \delta_{k, 0}$ for
$k \in \mathbb{Z}$. -/
theorem integral_exp_I_mul_int_eq (k : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ)) =
      if k = 0 then 1 else 0 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, intervalIntegral.integral_const,
      sub_neg_eq_add]
    have h2pi : (↑(Real.pi + Real.pi) : ℂ) = (2 * Real.pi : ℂ) := by push_cast; ring
    rw [Complex.real_smul, mul_one, h2pi, one_div_mul_cancel hpi]
  · have hc : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have heq :
        (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (θ : ℂ) * (k : ℂ))) =
          ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((Complex.I * (k : ℂ)) * (θ : ℂ)) :=
      intervalIntegral.integral_congr fun θ _ ↦ by ring_nf
    rw [heq, integral_exp_mul_complex hc]
    have hnum :
        Complex.exp (Complex.I * (k : ℂ) * (Real.pi : ℂ)) -
          Complex.exp (Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ)) = 0 := by
      have hdiff :
          Complex.I * (k : ℂ) * (Real.pi : ℂ) =
            Complex.I * (k : ℂ) * ((-Real.pi : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self]
    rw [hnum, zero_div, mul_zero]

private lemma integrable_choose_complex_integral_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℕ → Ω → ℕ) (n l : ℕ) :
    ∫ ω, (Nat.choose (bernoulliPartialSum X n ω) l : ℂ) ∂P =
      ((∫ ω, (Nat.choose (bernoulliPartialSum X n ω) l : ℝ) ∂P : ℝ) : ℂ) := by
  have hcast :
      (fun ω ↦ (Nat.choose (bernoulliPartialSum X n ω) l : ℂ)) =
        fun ω ↦ ((Nat.choose (bernoulliPartialSum X n ω) l : ℝ) : ℂ) := by
    funext ω; push_cast; rfl
  rw [hcast, integral_complex_ofReal]

/-- Identity `\eqref{26}`: for $\lambda \neq 0$,
$\frac{1}{2\pi} \int_{-\pi}^{\pi} E[(1 + \frac{\alpha}{\lambda} e^{i\theta})^{Y_n}]
e^{-im\theta}\, d\theta = \lambda^{-m} \alpha^m E[\binom{Y_n}{m}]$. -/
theorem fourier_integral_harmonicSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℕ} {n : ℕ} (α : ℝ) {lam : ℝ} (hlam : lam ≠ 0)
    (hindep : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P)
    (m : ℕ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (∫ ω, (1 + ((α : ℂ) / (lam : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) ^
            bernoulliPartialSum X n ω ∂P) *
            Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
      ((lam : ℂ) ^ m)⁻¹ * (α : ℂ) ^ m *
        ∫ ω, (Nat.choose (bernoulliPartialSum X n ω) m : ℂ) ∂P := by
  have hinner : ∀ θ : ℝ,
      (∫ ω, (1 + ((α : ℂ) / (lam : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) ^
          bernoulliPartialSum X n ω ∂P) *
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ)) =
        ∑ j ∈ Finset.range (n + 1),
          ((∫ ω, (Nat.choose (bernoulliPartialSum X n ω) j : ℂ) ∂P) *
            ((α : ℂ) / (lam : ℂ)) ^ j) *
            Complex.exp (Complex.I * (θ : ℂ) * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ)) := by
    intro θ
    rw [integral_one_add_pow_bernoulliPartialSum hindep hX, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← Complex.exp_nat_mul]
    calc
      (∫ ω, (Nat.choose (bernoulliPartialSum X n ω) j : ℂ) ∂P) *
            (((α : ℂ) / (lam : ℂ)) ^ j * Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ)))) *
          Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))
          = ((∫ ω, (Nat.choose (bernoulliPartialSum X n ω) j : ℂ) ∂P) *
              ((α : ℂ) / (lam : ℂ)) ^ j) *
            (Complex.exp ((j : ℂ) * (Complex.I * (θ : ℂ))) *
              Complex.exp (-Complex.I * (m : ℂ) * (θ : ℂ))) := by ring
      _ = ((∫ ω, (Nat.choose (bernoulliPartialSum X n ω) j : ℂ) ∂P) *
              ((α : ℂ) / (lam : ℂ)) ^ j) *
            Complex.exp (Complex.I * (θ : ℂ) * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  simp_rw [hinner]
  have hint : ∀ j ∈ Finset.range (n + 1),
      IntervalIntegrable
        (fun θ : ℝ ↦
          ((∫ ω, (Nat.choose (bernoulliPartialSum X n ω) j : ℂ) ∂P) *
            ((α : ℂ) / (lam : ℂ)) ^ j) *
            Complex.exp (Complex.I * (θ : ℂ) * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi := fun j _ ↦
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (-Real.pi)..Real.pi,
            ((∫ ω, (Nat.choose (bernoulliPartialSum X n ω) j : ℂ) ∂P) *
              ((α : ℂ) / (lam : ℂ)) ^ j) *
              Complex.exp (Complex.I * (θ : ℂ) * (((j : ℤ) - (m : ℤ) : ℤ) : ℂ)) =
        if j = m then
          ((lam : ℂ) ^ m)⁻¹ * (α : ℂ) ^ m *
            ∫ ω, (Nat.choose (bernoulliPartialSum X n ω) m : ℂ) ∂P
        else 0 := by
    intro j _
    rw [intervalIntegral.integral_const_mul, mul_left_comm,
      integral_exp_I_mul_int_eq ((j : ℤ) - (m : ℤ))]
    by_cases hjm : j = m
    · subst hjm
      simp only [sub_self, ↓reduceIte, mul_one, div_pow]
      field_simp [pow_ne_zero j hlam0]
    · have hne : (j : ℤ) - (m : ℤ) ≠ 0 := by omega
      simp [hjm, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [Finset.mem_range] at hm
    have hlt : n < m := by omega
    have hzero :
        (fun ω ↦ (Nat.choose (bernoulliPartialSum X n ω) m : ℂ)) =ᵐ[P] 0 :=
      (ae_bernoulliPartialSum_le hindep hX).mono fun ω hω ↦ by
        simp [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt hω hlt)]
    rw [integral_congr_ae hzero]
    simp

/-- Gamma ratio representation of the shifted Pochhammer product:
$\prod_{j=1}^{n} (1 + \frac{x}{j}) = \frac{\Gamma(n + x + 1)}{n!\, \Gamma(1 + x)}$ for $x > 0$. -/
theorem prod_one_add_div_eq_gamma_div {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, (1 + x / (j : ℝ)) =
      Real.Gamma ((n : ℝ) + x + 1) / ((n.factorial : ℝ) * Real.Gamma (1 + x)) := by
  have hg1 : Real.Gamma (1 + x) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  induction n with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.prod_empty, Nat.cast_zero, zero_add,
      Nat.factorial_zero, Nat.cast_one, one_mul, add_comm x 1, div_self hg1]
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ]
    have harg : (n : ℝ) + x + 1 ≠ 0 := by positivity
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hrec : Real.Gamma ((n + 1 : ℕ) + x + 1) =
        ((n : ℝ) + x + 1) * Real.Gamma ((n : ℝ) + x + 1) := by
      rw [show ((n + 1 : ℕ) : ℝ) + x + 1 = ((n : ℝ) + x + 1) + 1 by push_cast; ring,
        Real.Gamma_add_one harg]
    rw [hrec]
    push_cast
    field_simp [hg1, hn1]
    ring

/-- Gamma ratio identity using $\Gamma(1 + x) = x\,\Gamma(x)$:
$\prod_{j=1}^{n} (1 + \frac{x}{j}) = \frac{\Gamma(n + x + 1)}{n!\, x\, \Gamma(x)}$ for $x > 0$. -/
theorem prod_one_add_div_eq_gamma_div_mul {x : ℝ} (hx : 0 < x) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, (1 + x / (j : ℝ)) =
      Real.Gamma ((n : ℝ) + x + 1) / ((n.factorial : ℝ) * x * Real.Gamma x) := by
  rw [prod_one_add_div_eq_gamma_div hx n, show 1 + x = x + 1 from add_comm 1 x,
    Real.Gamma_add_one hx.ne']
  ring

/-- Identity `\eqref{27}`:
$\lambda^{-l} \alpha^l E[\binom{Y_n}{l}] =
\frac{\Gamma(n + \alpha / \lambda + 1)}{n!\, \Gamma(1 + \alpha / \lambda)}
\frac{1}{2\pi} \int_{-\pi}^{\pi} E[e^{i\theta(Z_{n,\lambda}(\alpha) - l)}]\, d\theta$
for $\alpha > 0$ and $\lambda > 0$. -/
theorem fourier_integral_deformedSum_eq_choose {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {X : ℕ → Ω₁ → ℕ}
    {Zc : ℕ → Ω₂ → ℕ} {n : ℕ} (l : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindepX : iIndepFun (fun j : Finset.Icc 1 n ↦ X j.1) P₁)
    (hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P₁)
    (hindepZ : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P₂)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P₂) :
    ((lam : ℂ) ^ l)⁻¹ * (α : ℂ) ^ l *
        ∫ ω₁, (Nat.choose (bernoulliPartialSum X n ω₁) l : ℂ) ∂P₁ =
      ((Real.Gamma ((n : ℝ) + α / lam + 1) /
          ((n.factorial : ℝ) * Real.Gamma (1 + α / lam)) : ℝ) : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (-Real.pi)..Real.pi,
            ∫ ω₂, Complex.exp (Complex.I * (θ : ℂ) *
              ((bernoulliPartialSum Zc n ω₂ : ℤ) - (l : ℤ))) ∂P₂) := by
  rw [← fourier_integral_harmonicSum α hlam.ne' hindepX hX l]
  have hstep : ∀ θ : ℝ,
      (∫ ω₁, (1 + ((α : ℂ) / (lam : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) ^
          bernoulliPartialSum X n ω₁ ∂P₁) *
          Complex.exp (-Complex.I * (l : ℂ) * (θ : ℂ)) =
        (∫ ω₁, (1 + (α : ℂ) / (lam : ℂ)) ^ bernoulliPartialSum X n ω₁ ∂P₁) *
          ∫ ω₂, Complex.exp (Complex.I * (θ : ℂ) *
            ((bernoulliPartialSum Zc n ω₂ : ℤ) - (l : ℤ))) ∂P₂ := by
    intro θ
    have hmul :
        (1 + ((α : ℂ) / (lam : ℂ)) * Complex.exp (Complex.I * (θ : ℂ))) =
          1 + (α : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) / (lam : ℂ) := by ring
    rw [hmul, ← theorem2_dimorphic_complex n hα hlam hindepX hX hindepZ hZ
      (Complex.exp (Complex.I * (θ : ℂ))), mul_assoc]
    congr 1
    rw [← MeasureTheory.integral_mul_const]
    refine integral_congr_ae (ae_of_all P₂ fun ω₂ ↦ ?_)
    dsimp only
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hstep, intervalIntegral.integral_const_mul]
  rw [integral_one_add_div_pow_harmonicSum hlam.ne' hindepX hX (α : ℂ)]
  have hprod :
      (∏ j ∈ Finset.Icc 1 n, (1 + (α : ℂ) / ((lam : ℂ) * (j : ℂ)))) =
        ((Real.Gamma ((n : ℝ) + α / lam + 1) /
          ((n.factorial : ℝ) * Real.Gamma (1 + α / lam)) : ℝ) : ℂ) := by
    rw [← prod_one_add_div_eq_gamma_div (div_pos hα hlam) n]
    push_cast
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod]
  ring

/-- First Gamma form of `\eqref{28}` (with the intended expectation $E[\cdot]$ restored): for
$0 \le l \le n$, $\alpha > 0$, and $\lambda > 0$,
$\sum_{m=l}^{n} S_{2,\lambda}(n+1, m+1) S_1(m+1, l+1) =
(-1)^{n - l} \lambda^n \frac{\Gamma(n + \alpha / \lambda + 1)}{\alpha^l
\Gamma(1 + \alpha / \lambda)} \frac{1}{2\pi} \int_{-\pi}^{\pi}
E[e^{i\theta(Z_{n,\lambda}(\alpha) - l)}]\, d\theta$. -/
theorem stirling_sum_eq_gamma_ratio_mul_fourier_add_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Zc : ℕ → Ω → ℕ} {n l : ℕ} (hl : l ≤ n) {α lam : ℝ}
    (hα : 0 < α) (hlam : 0 < lam)
    (hindepZ : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) :
    ((∑ m ∈ Finset.Icc l n,
        degenerateStirlingSecond lam (n + 1) (m + 1) *
          (Nat.signedStirlingFirst (m + 1) (l + 1) : ℝ) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ (n - l) * lam ^ n *
          (Real.Gamma ((n : ℝ) + α / lam + 1) / (α ^ l * Real.Gamma (1 + α / lam))) : ℝ) : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (-Real.pi)..Real.pi,
            ∫ ω, Complex.exp (Complex.I * (θ : ℂ) *
              ((bernoulliPartialSum Zc n ω : ℤ) - (l : ℤ))) ∂P) := by
  let P₁ := canonicalJointMeasure (1 : ℝ) 1 n
  let X := canonicalHarmonicVar n
  have hindepX := iIndepFun_canonicalHarmonicVar (1 : ℝ) 1 n
  have hX : ∀ j ∈ Finset.Icc 1 n, HasLaw (X j) Ber((1 : ℕ), 0, harmonicSuccessProb j) P₁ :=
    fun _ hj ↦ hasLaw_canonicalHarmonicVar 1 1 n hj
  have h3 := congrArg (fun r : ℝ ↦ (r : ℂ))
    (theorem3_stirling_sum_eq_expectation_choose hl lam hindepX hX)
  rw [h3]
  have h27 := fourier_integral_deformedSum_eq_choose l hα hlam hindepX hX hindepZ hZ
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow : (lam : ℂ) ^ (n - l) = (lam : ℂ) ^ n * ((lam : ℂ) ^ l)⁻¹ := by
    have hpow' : (lam : ℂ) ^ n = (lam : ℂ) ^ (n - l) * (lam : ℂ) ^ l := by
      rw [← pow_add, Nat.sub_add_cancel hl]
    rw [hpow']
    field_simp [pow_ne_zero l hlam0]
  push_cast
  rw [← integrable_choose_complex_integral_eq P₁ X n l]
  have hmul :
      (-1 : ℂ) ^ (n - l) * (lam : ℂ) ^ (n - l) * (n.factorial : ℂ) *
          ∫ ω₁, (Nat.choose (bernoulliPartialSum X n ω₁) l : ℂ) ∂P₁ =
        (-1 : ℂ) ^ (n - l) * (lam : ℂ) ^ n * (n.factorial : ℂ) * ((α : ℂ) ^ l)⁻¹ *
          (((lam : ℂ) ^ l)⁻¹ * (α : ℂ) ^ l *
            ∫ ω₁, (Nat.choose (bernoulliPartialSum X n ω₁) l : ℂ) ∂P₁) := by
    rw [hpow]
    field_simp [pow_ne_zero l hα0, pow_ne_zero l hlam0]
  rw [hmul, h27]
  push_cast
  have hgpos : Real.Gamma (1 + α / lam) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgc : (Real.Gamma (1 + α / lam) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgpos
  field_simp [hn0, hα0, hgc]

/-- Second Gamma form of `\eqref{28}` (with the intended expectation $E[\cdot]$ restored): for
$0 \le l \le n$, $\alpha > 0$, and $\lambda > 0$,
$\sum_{m=l}^{n} S_{2,\lambda}(n+1, m+1) S_1(m+1, l+1) =
(-1)^{n - l} \lambda^{n + 1} \frac{\Gamma(n + \alpha / \lambda + 1)}{\alpha^{l + 1}
\Gamma(\alpha / \lambda)} \frac{1}{2\pi} \int_{-\pi}^{\pi}
E[e^{i\theta(Z_{n,\lambda}(\alpha) - l)}]\, d\theta$. -/
theorem stirling_sum_eq_gamma_ratio_mul_fourier {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zc : ℕ → Ω → ℕ} {n l : ℕ} (hl : l ≤ n) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindepZ : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) :
    ((∑ m ∈ Finset.Icc l n,
        degenerateStirlingSecond lam (n + 1) (m + 1) *
          (Nat.signedStirlingFirst (m + 1) (l + 1) : ℝ) : ℝ) : ℂ) =
      (((-1 : ℝ) ^ (n - l) * lam ^ (n + 1) *
          (Real.Gamma ((n : ℝ) + α / lam + 1) / (α ^ (l + 1) * Real.Gamma (α / lam))) : ℝ) : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (-Real.pi)..Real.pi,
            ∫ ω, Complex.exp (Complex.I * (θ : ℂ) *
              ((bernoulliPartialSum Zc n ω : ℤ) - (l : ℤ))) ∂P) := by
  rw [stirling_sum_eq_gamma_ratio_mul_fourier_add_one hl hα hlam hindepZ hZ]
  have hgam : Real.Gamma (1 + α / lam) = (α / lam) * Real.Gamma (α / lam) := by
    rw [show 1 + α / lam = α / lam + 1 from add_comm _ _, Real.Gamma_add_one (div_pos hα hlam).ne']
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hgpos : Real.Gamma (α / lam) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hα hlam)).ne'
  have hgc : (Real.Gamma (α / lam) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hgpos
  rw [hgam]
  push_cast
  congr 1
  field_simp [hα0, hlam0, hgc]
  ring

/-- Probabilistic evaluation of the restored contour integral in Theorem 4:
$\frac{1}{2\pi} \int_{-\pi}^{\pi} E[e^{i\theta(Z_{n,\lambda}(\alpha) - l)}]\, d\theta =
P(Z_{n,\lambda}(\alpha) = l)$. -/
theorem fourier_integral_eq_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Zc : ℕ → Ω → ℕ} (n l : ℕ) {α lam : ℝ}
    (hindepZ : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) *
            ((bernoulliPartialSum Zc n ω : ℤ) - (l : ℤ))) ∂P =
      (P.real {ω | bernoulliPartialSum Zc n ω = l} : ℂ) := by
  let p : Finset.Icc 1 n → unitInterval := fun j ↦ deformedSuccessProb α lam j.1
  have hlaw : HasLaw (bernoulliPartialSum Zc n) (TauCeti.Probability.poissonBinomialMeasure p) P :=
    hasLaw_deformedSum hindepZ hZ
  have hinner : ∀ θ : ℝ,
      ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((bernoulliPartialSum Zc n ω : ℤ) - (l : ℤ))) ∂P =
        ∑ s : Finset (Finset.Icc 1 n),
          (TauCeti.Probability.poissonBinomialWeight p s : ℂ) *
            Complex.exp (Complex.I * (θ : ℂ) * (((s.card : ℤ) - (l : ℤ) : ℤ) : ℂ)) := by
    intro θ
    let f : ℕ → ℂ := fun k ↦ Complex.exp (Complex.I * (θ : ℂ) * ((k : ℤ) - (l : ℤ)))
    have hcomp :
        (fun ω ↦ Complex.exp (Complex.I * (θ : ℂ) *
            ((bernoulliPartialSum Zc n ω : ℤ) - (l : ℤ)))) =
          f ∘ bernoulliPartialSum Zc n := rfl
    rw [hcomp, hlaw.integral_comp (Measurable.of_discrete (f := f)).aestronglyMeasurable,
      TauCeti.Probability.integral_poissonBinomialMeasure]
    refine Fintype.sum_congr _ _ fun s ↦ ?_
    simp [f, Complex.real_smul]
  simp_rw [hinner]
  have hint : ∀ s ∈ (Finset.univ : Finset (Finset (Finset.Icc 1 n))),
      IntervalIntegrable
        (fun θ : ℝ ↦ (TauCeti.Probability.poissonBinomialWeight p s : ℂ) *
          Complex.exp (Complex.I * (θ : ℂ) * (((s.card : ℤ) - (l : ℤ) : ℤ) : ℂ)))
        MeasureTheory.volume (-Real.pi) Real.pi := fun s _ ↦
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
  have hterm : ∀ s : Finset (Finset.Icc 1 n),
      (1 / (2 * Real.pi : ℂ)) *
          ∫ θ in (-Real.pi)..Real.pi,
            (TauCeti.Probability.poissonBinomialWeight p s : ℂ) *
              Complex.exp (Complex.I * (θ : ℂ) * (((s.card : ℤ) - (l : ℤ) : ℤ) : ℂ)) =
        if s.card = l then (TauCeti.Probability.poissonBinomialWeight p s : ℂ) else 0 := by
    intro s
    rw [intervalIntegral.integral_const_mul, mul_left_comm,
      integral_exp_I_mul_int_eq ((s.card : ℤ) - (l : ℤ))]
    by_cases hcard : s.card = l
    · simp [hcard]
    · have hne : (s.card : ℤ) - (l : ℤ) ≠ 0 := by omega
      simp [hcard, hne]
  simp_rw [hterm]
  have hset : {ω | bernoulliPartialSum Zc n ω = l} = bernoulliPartialSum Zc n ⁻¹' {l} := rfl
  rw [hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton l),
    hlaw.map_eq, ← measureReal_def, TauCeti.Probability.poissonBinomialMeasure_real_singleton]
  push_cast
  rw [Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_filter]

/-- **Theorem 4** (`arXiv:2112.14886`, Section 3, with the intended expectation $E[\cdot]$
restored): for $0 \le l \le n$, $\alpha > 0$, and $\lambda > 0$ (generalizing $\lambda \in (0, 1)$),
$\frac{1}{2\pi} \int_{-\pi}^{\pi} E[e^{i\theta(Z_{n,\lambda}(\alpha) - l)}]\, d\theta =
(-1)^{n - l} \frac{\alpha^{l + 1}}{\lambda^{n + 1}}
\frac{\Gamma(\alpha / \lambda)}{\Gamma(n + \alpha / \lambda + 1)}
\sum_{m=l}^{n} S_{2,\lambda}(n+1, m+1) S_1(m+1, l+1)$. -/
theorem theorem4_fourier_integral_eq_gamma_ratio_mul_stirling_sum
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Zc : ℕ → Ω → ℕ}
    {n l : ℕ} (hl : l ≤ n) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hindepZ : iIndepFun (fun j : Finset.Icc 1 n ↦ Zc j.1) P)
    (hZ : ∀ j ∈ Finset.Icc 1 n, HasLaw (Zc j) Ber((1 : ℕ), 0, deformedSuccessProb α lam j) P) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) *
            ((bernoulliPartialSum Zc n ω : ℤ) - (l : ℤ))) ∂P =
      (((-1 : ℝ) ^ (n - l) * (α ^ (l + 1) / lam ^ (n + 1)) *
          (Real.Gamma (α / lam) / Real.Gamma ((n : ℝ) + α / lam + 1)) *
            ∑ m ∈ Finset.Icc l n,
              degenerateStirlingSecond lam (n + 1) (m + 1) *
                (Nat.signedStirlingFirst (m + 1) (l + 1) : ℝ) : ℝ) : ℂ) := by
  have h28 := stirling_sum_eq_gamma_ratio_mul_fourier hl hα hlam hindepZ hZ
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
  have hg1 : (Real.Gamma (α / lam) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (div_pos hα hlam)).ne'
  have hg2 : (Real.Gamma ((n : ℝ) + α / lam + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsq : ((-1 : ℂ) ^ (n - l)) * ((-1 : ℂ) ^ (n - l)) = 1 := by
    rw [← pow_two, pow_right_comm]
    norm_num
  set G1 : ℂ := (Real.Gamma (α / lam) : ℂ)
  set G2 : ℂ := (Real.Gamma ((n : ℝ) + α / lam + 1) : ℂ)
  have hsol := congrArg (fun w : ℂ ↦
    ((-1 : ℂ) ^ (n - l) * ((α : ℂ) ^ (l + 1) / (lam : ℂ) ^ (n + 1)) * (G1 / G2)) * w) h28
  push_cast at hsol ⊢
  rw [← mul_assoc] at hsol
  have hcoeff1 :
      ((-1 : ℂ) ^ (n - l) * ((α : ℂ) ^ (l + 1) / (lam : ℂ) ^ (n + 1)) * (G1 / G2)) *
        ((-1 : ℂ) ^ (n - l) * (lam : ℂ) ^ (n + 1) * (G2 / ((α : ℂ) ^ (l + 1) * G1))) = 1 := by
    calc
      _ = (((-1 : ℂ) ^ (n - l)) * ((-1 : ℂ) ^ (n - l))) *
          ((((α : ℂ) ^ (l + 1) / (lam : ℂ) ^ (n + 1)) * (G1 / G2)) *
            ((lam : ℂ) ^ (n + 1) * (G2 / ((α : ℂ) ^ (l + 1) * G1)))) := by ring
      _ = 1 * 1 := by
        rw [hsq]
        congr 1
        field_simp [pow_ne_zero (l + 1) hα0, pow_ne_zero (n + 1) hlam0, hg1, hg2]
      _ = 1 := one_mul 1
  rw [hcoeff1, one_mul] at hsol
  exact hsol.symm

/-- Non-vacuity and concrete evaluation witness on `canonicalJointMeasure 1 (1 / 2) 2`:
verifies Theorem 3 (`-3/2`), Theorem 4 (`1/2`), and `P(Z_{2, 1/2}(1) = 1) = 1/2` at
$n = 2, l = 1, \alpha = 1, \lambda = 1/2$. -/
theorem exists_canonical_stirling_fourier_witness :
    let P := canonicalJointMeasure (1 : ℝ) (1 / 2) 2
    let Y := bernoulliPartialSum (canonicalHarmonicVar 2) 2
    let Z := bernoulliPartialSum (canonicalDeformedVar 2) 2
    (∑ m ∈ Finset.Icc 1 2,
        degenerateStirlingSecond (1 / 2 : ℝ) 3 (m + 1) *
          (Nat.signedStirlingFirst (m + 1) 2 : ℝ)) = -3 / 2 ∧
      ((-1 : ℝ) ^ (2 - 1) * (1 / 2 : ℝ) ^ (2 - 1) * (Nat.factorial 2 : ℝ) *
        ∫ ω, (Nat.choose (Y ω) 1 : ℝ) ∂P) = -3 / 2 ∧
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((Z ω : ℤ) - (1 : ℤ))) ∂P) = (1 / 2 : ℂ) ∧
      P.real {ω | Z ω = 1} = 1 / 2 := by
  dsimp only
  have hIX := iIndepFun_canonicalHarmonicVar (1 : ℝ) (1 / 2) 2
  have hX : ∀ j ∈ Finset.Icc 1 2,
      HasLaw (canonicalHarmonicVar 2 j) Ber((1 : ℕ), 0, harmonicSuccessProb j)
        (canonicalJointMeasure 1 (1 / 2) 2) :=
    fun _ hj ↦ hasLaw_canonicalHarmonicVar 1 (1 / 2) 2 hj
  have hIZ := iIndepFun_canonicalDeformedVar (1 : ℝ) (1 / 2) 2
  have hZ : ∀ j ∈ Finset.Icc 1 2,
      HasLaw (canonicalDeformedVar 2 j) Ber((1 : ℕ), 0, deformedSuccessProb 1 (1 / 2) j)
        (canonicalJointMeasure 1 (1 / 2) 2) :=
    fun _ hj ↦ hasLaw_canonicalDeformedVar 1 (1 / 2) 2 hj
  have hsum :
      (∑ m ∈ Finset.Icc 1 2,
          degenerateStirlingSecond (1 / 2 : ℝ) 3 (m + 1) *
            (Nat.signedStirlingFirst (m + 1) 2 : ℝ)) = -3 / 2 := by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.Icc_self, Finset.sum_singleton]
    have h21 : degenerateStirlingSecond (1 / 2 : ℝ) 2 1 = 1 / 2 := by
      rw [Combinatorics.degenerateStirlingSecond_two_one]
      norm_num
    have h32 : degenerateStirlingSecond (1 / 2 : ℝ) 3 2 = 3 / 2 := by
      change degenerateStirlingSecond (1 / 2 : ℝ) (2 + 1) (1 + 1) = 3 / 2
      rw [degenerateStirlingSecond_succ_succ, degenerateStirlingSecond_self, h21]
      norm_num
    have h33 : degenerateStirlingSecond (1 / 2 : ℝ) 3 3 = 1 :=
      degenerateStirlingSecond_self _ 3
    have hs22 : Nat.signedStirlingFirst 2 2 = 1 := Nat.signedStirlingFirst_self 2
    have hs32 : Nat.signedStirlingFirst 3 2 = -3 := by
      simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
    rw [h32, h33, hs22, hs32]
    norm_num
  have h3 := theorem3_stirling_sum_eq_expectation_choose (n := 2) (l := 1) (by omega)
    (1 / 2 : ℝ) hIX hX
  have h3rhs :
      ((-1 : ℝ) ^ (2 - 1) * (1 / 2 : ℝ) ^ (2 - 1) * (Nat.factorial 2 : ℝ) *
          ∫ ω, (Nat.choose (bernoulliPartialSum (canonicalHarmonicVar 2) 2 ω) 1 : ℝ)
            ∂(canonicalJointMeasure 1 (1 / 2) 2)) = -3 / 2 :=
    h3.symm.trans hsum
  have h4 := theorem4_fourier_integral_eq_gamma_ratio_mul_stirling_sum (n := 2) (l := 1)
    (by omega) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) hIZ hZ
  have hgam_num : Real.Gamma ((1 : ℝ) / (1 / 2)) = 1 := by
    norm_num
  have hgam_den : Real.Gamma (((2 : ℕ) : ℝ) + (1 : ℝ) / (1 / 2) + 1) = 24 := by
    rw [show ((2 : ℕ) : ℝ) + (1 : ℝ) / (1 / 2) + 1 = ((4 : ℕ) : ℝ) + 1 by norm_num,
      Real.Gamma_nat_eq_factorial 4]
    norm_num [Nat.factorial]
  have h4val :
      ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) *
            ((bernoulliPartialSum (canonicalDeformedVar 2) 2 ω : ℤ) - (1 : ℤ)))
            ∂(canonicalJointMeasure 1 (1 / 2) 2)) = (1 / 2 : ℂ) := by
    simp only [Int.cast_natCast, Nat.cast_one, Int.cast_one] at h4 ⊢
    rw [h4, hgam_num, hgam_den, hsum]
    norm_num
  have hprob := fourier_integral_eq_prob 2 1 hIZ hZ
  have hprobval :
      (canonicalJointMeasure (1 : ℝ) (1 / 2) 2).real
          {ω | bernoulliPartialSum (canonicalDeformedVar 2) 2 ω = 1} = 1 / 2 := by
    have hceq :
        (((canonicalJointMeasure (1 : ℝ) (1 / 2) 2).real
            {ω | bernoulliPartialSum (canonicalDeformedVar 2) 2 ω = 1} : ℝ) : ℂ) =
          ((1 / 2 : ℝ) : ℂ) := by
      have hprob' := hprob
      have h4val' := h4val
      simp only [Int.cast_natCast, Nat.cast_one, Int.cast_one] at hprob' h4val'
      rw [← hprob', h4val']
      norm_num
    exact_mod_cast hceq
  exact ⟨hsum, h3rhs, h4val, hprobval⟩

end Papers.arxiv_2112_14886
