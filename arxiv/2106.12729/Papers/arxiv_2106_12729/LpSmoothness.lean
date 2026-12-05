module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.WeightedLp

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted $\ell_p$ Lyapunov Function and $(p - 1)$-Smoothness

Squared weighted $\ell_p$ Lyapunov function $W(x) = \frac{1}{2} \|x\|_{\mu, p}^2$ and its
gradient $\nabla W(x)$, together with its convexity subgradient inequality, $(p - 1)$-smoothness
for $2 \le p$ (following Beck 2017), Euler homogeneity identity, dual Hölder bound, and
$(p - 1)$-Lipschitz gradient inequality under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_12729.lyapFun`, `Papers.arxiv_2106_12729.lyapGrad`: squared weighted
  $\ell_p$ Lyapunov function $W(x) = \frac{1}{2} \|x\|_{\mu, p}^2$ and its gradient
  $\nabla W(x)$.
* `Papers.arxiv_2106_12729.lyapFun_eq_sum_rpow`,
  `Papers.arxiv_2106_12729.weightedLpNorm_eq_zero_iff_of_pos`,
  `Papers.arxiv_2106_12729.dotProduct_lyapGrad_self`,
  `Papers.arxiv_2106_12729.abs_dotProduct_lyapGrad_le`: closed-form sum representation,
  definiteness for $\mu > 0$, Euler identity $\langle \nabla W(x), x \rangle = \|x\|_{\mu,p}^2$,
  and dual Hölder bound $|\langle \nabla W(x), z \rangle| \le \|x\|_{\mu,p} \|z\|_{\mu,p}$.
* `Papers.arxiv_2106_12729.lyapFun_convex_subgradient`,
  `Papers.arxiv_2106_12729.lyapFun_smooth`,
  `Papers.arxiv_2106_12729.abs_dotProduct_lyapGrad_sub_le`: convexity subgradient inequality,
  $(p - 1)$-smoothness of $W$ for $2 \le p$, and $(p - 1)$-Lipschitz gradient bound.

## Source correspondence

Corresponds to `appendix.tex` (`arXiv:2106.12729v1`):
* Appendix A.6.1 (`\label{pf:thm:main}`, First Approach, `appendix.tex:197-235`): `lyapFun`,
  `lyapGrad`, `lyapFun_eq_sum_rpow`, `weightedLpNorm_eq_zero_iff_of_pos`,
  `dotProduct_lyapGrad_self`, `abs_dotProduct_lyapGrad_le`, `lyapFun_convex_subgradient`,
  `lyapFun_smooth`, `abs_dotProduct_lyapGrad_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators ENNReal
open Finset ProbabilityTheory

/-! ### 1. Weighted $\ell_p$ Lyapunov function and gradient -/

section Definitions

variable {d : Type*} [Fintype d]

/-- Squared weighted $\ell_p$ Lyapunov function
$W(x) = \frac{1}{2} \|x\|_{\mu, p}^2$. -/
noncomputable def lyapFun (μ : d → ℝ) (p : ℝ) (x : d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ 2

/-- Definitional equality for `lyapFun`. -/
lemma lyapFun_def (μ : d → ℝ) (p : ℝ) (x : d → ℝ) :
    lyapFun μ p x =
      (1 / 2 : ℝ) * (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ 2 := by rfl

/-- Nonnegativity of `lyapFun`. -/
lemma lyapFun_nonneg (μ : d → ℝ) (p : ℝ) (x : d → ℝ) : 0 ≤ lyapFun μ p x := by
  rw [lyapFun_def]; positivity

/-- Twice the Lyapunov function equals the squared weighted $\ell_p$ norm. -/
lemma two_mul_lyapFun (μ : d → ℝ) (p : ℝ) (x : d → ℝ) :
    2 * lyapFun μ p x = (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ 2 := by
  rw [lyapFun_def]; ring

@[simp, grind =]
lemma lyapFun_zero (μ : d → ℝ) (p : ℝ) : lyapFun μ p 0 = 0 := by simp [lyapFun_def]

@[simp, grind =]
lemma lyapFun_neg (μ : d → ℝ) (p : ℝ) (x : d → ℝ) : lyapFun μ p (-x) = lyapFun μ p x := by
  simp [lyapFun_def]

/-- Quadratic homogeneity of `lyapFun` under scalar multiplication when $\mu \ge 0$. -/
lemma lyapFun_smul {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) (p c : ℝ) (x : d → ℝ) :
    lyapFun μ p (c • x) = c ^ 2 * lyapFun μ p x := by
  rw [lyapFun_def, lyapFun_def, ProbabilityTheory.weightedLpNorm_smul hμ, mul_pow, sq_abs]; ring

/-- Gradient of the squared weighted $\ell_p$ Lyapunov function $W(x) = \frac{1}{2}\|x\|_{\mu,p}^2$:
$(\nabla W(x))_i = \|x\|_{\mu, p}^{2 - p} \mu_i |x_i|^{p - 1} \mathrm{sgn}(x_i)$ for $x \neq 0$,
and $0$ at $x = 0$. -/
noncomputable def lyapGrad (μ : d → ℝ) (p : ℝ) (x : d → ℝ) (i : d) : ℝ := by
  classical
  exact if x = 0 then 0 else
    (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
      |x i| ^ (p - 1) * (if 0 < x i then 1 else if x i < 0 then -1 else 0)

/-- Definitional equality for `lyapGrad`. -/
lemma lyapGrad_def (μ : d → ℝ) (p : ℝ) (x : d → ℝ) :
    lyapGrad μ p x = fun i ↦ by
      classical
      exact if x = 0 then 0 else
        (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
          |x i| ^ (p - 1) * (if 0 < x i then 1 else if x i < 0 then -1 else 0) := by rfl

/-- Pointwise evaluation formula for `lyapGrad`. -/
lemma lyapGrad_apply (μ : d → ℝ) (p : ℝ) (x : d → ℝ) (i : d) :
    lyapGrad μ p x i = by
      classical
      exact if x = 0 then 0 else
        (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
          |x i| ^ (p - 1) * (if 0 < x i then 1 else if x i < 0 then -1 else 0) := by rfl

@[simp, grind =]
lemma lyapGrad_zero (μ : d → ℝ) (p : ℝ) : lyapGrad μ p 0 = 0 := by
  classical
  ext i; simp [lyapGrad_apply]

lemma lyapGrad_apply_of_ne_zero (μ : d → ℝ) (p : ℝ) {x : d → ℝ} (hx : x ≠ 0) (i : d) :
    lyapGrad μ p x i =
      (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
        |x i| ^ (p - 1) * (if 0 < x i then 1 else if x i < 0 then -1 else 0) := by
  classical
  simp [lyapGrad_apply, hx]

private lemma abs_rpow_sub_one_mul_sign (p u : ℝ) :
    |u| ^ (p - 1) * (if 0 < u then (1 : ℝ) else if u < 0 then -1 else 0) =
      |u| ^ (p - 2) * u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp only [not_lt.mpr hu.le, ↓reduceIte, hu, mul_neg, mul_one]
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (abs_ne_zero.mpr hu.ne),
      abs_of_neg hu]
    ring
  · simp
  · simp only [hu, ↓reduceIte, mul_one]
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one (abs_ne_zero.mpr hu.ne'),
      abs_of_pos hu]

/-- Equivalent form of `lyapGrad` without explicit sign branching:
$(\nabla W(x))_i = \|x\|_{\mu, p}^{2 - p} \mu_i |x_i|^{p - 2} x_i$. -/
lemma lyapGrad_eq_rpow_mul (μ : d → ℝ) (p : ℝ) (x : d → ℝ) (i : d) :
    lyapGrad μ p x i =
      (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
        |x i| ^ (p - 2) * x i := by
  by_cases hx : x = 0
  · subst hx; simp [lyapGrad_zero]
  · rw [lyapGrad_apply_of_ne_zero μ p hx i, mul_assoc _ (|x i| ^ (p - 1)),
      abs_rpow_sub_one_mul_sign]
    ring

/-- Linear homogeneity of `lyapGrad` under scalar multiplication when $\mu \ge 0$. -/
lemma lyapGrad_smul {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) (p c : ℝ) (x : d → ℝ) :
    lyapGrad μ p (c • x) = c • lyapGrad μ p x := by
  ext i
  rcases eq_or_ne c 0 with rfl | hc
  · simp [lyapGrad_zero]
  · rw [Pi.smul_apply, smul_eq_mul, lyapGrad_eq_rpow_mul, lyapGrad_eq_rpow_mul,
      Pi.smul_apply, smul_eq_mul, ProbabilityTheory.weightedLpNorm_smul hμ, abs_mul,
      Real.mul_rpow (abs_nonneg c) (ProbabilityTheory.weightedLpNorm_nonneg hμ x _),
      Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
    have hca : |c| ^ (2 - p) * |c| ^ (p - 2) = 1 := by
      rw [← Real.rpow_add (abs_pos.mpr hc)]; simp
    calc
      |c| ^ (2 - p) * (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) *
          μ i * (|c| ^ (p - 2) * |x i| ^ (p - 2)) * (c * x i)
          = (|c| ^ (2 - p) * |c| ^ (p - 2)) * c *
              ((ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
                |x i| ^ (p - 2) * x i) := by ring
      _ = _ := by rw [hca, one_mul]

end Definitions

/-! ### 2. Norm positivity, representation, Euler identity, and dual bound -/

section BasicIdentities

variable {d : Type*} [Fintype d]

private lemma weightedLpNorm_ofReal_eq_rpow (μ : d → ℝ) {p : ℝ} (hp : 1 ≤ p) (x : d → ℝ) :
    ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p) =
      (∑ i : d, μ i * |x i| ^ p) ^ (1 / p) := by
  have hp0 : (0 : ℝ) < p := by linarith
  rw [ProbabilityTheory.weightedLpNorm_of_ne_zero_ne_top μ x
    (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp0.le]

private lemma sum_rpow_eq_weightedLpNorm_pow {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) {p : ℝ}
    (hp : 1 ≤ p) (x : d → ℝ) :
    ∑ i : d, μ i * |x i| ^ p =
      (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ p := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hS : 0 ≤ ∑ i : d, μ i * |x i| ^ p :=
    sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [weightedLpNorm_ofReal_eq_rpow μ hp x, ← Real.rpow_mul hS,
    one_div_mul_cancel hp0.ne', Real.rpow_one]

/-- Closed-form weighted $\ell_p$ sum expression for `lyapFun` when $\mu \ge 0$ and $1 \le p$. -/
theorem lyapFun_eq_sum_rpow {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) {p : ℝ} (hp : 1 ≤ p)
    (x : d → ℝ) :
    lyapFun μ p x = (1 / 2 : ℝ) * (∑ i : d, μ i * |x i| ^ p) ^ (2 / p) := by
  have hS : 0 ≤ ∑ i : d, μ i * |x i| ^ p :=
    sum_nonneg fun i _ ↦ mul_nonneg (hμ i) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [lyapFun_def, weightedLpNorm_ofReal_eq_rpow μ hp x, ← Real.rpow_natCast,
    ← Real.rpow_mul hS]
  congr 2; push_cast; ring

/-- Definiteness of `weightedLpNorm` at exponent $p \ge 1$ under strictly positive weights
$\mu > 0$. -/
theorem weightedLpNorm_eq_zero_iff_of_pos {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    (x : d → ℝ) :
    ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p) = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hS : 0 ≤ ∑ i : d, μ i * |x i| ^ p :=
      sum_nonneg fun i _ ↦ mul_nonneg (hμ i).le (Real.rpow_nonneg (abs_nonneg _) _)
    rw [weightedLpNorm_ofReal_eq_rpow μ hp x, Real.rpow_eq_zero_iff_of_nonneg hS] at hx
    have hall := (sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hμ i).le (Real.rpow_nonneg (abs_nonneg (x i)) p)).mp hx.1
    ext i
    rcases mul_eq_zero.mp (hall i (mem_univ i)) with hμ0 | hxp
    · exact absurd hμ0 (hμ i).ne'
    · rw [Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg (x i))] at hxp
      exact abs_eq_zero.mp hxp.1
  · rintro rfl; exact ProbabilityTheory.weightedLpNorm_zero μ (ENNReal.ofReal p)

/-- Strict positivity of `weightedLpNorm` for nonzero vectors under strictly positive weights
$\mu > 0$ and $1 \le p$. -/
lemma weightedLpNorm_pos_of_ne_zero {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    {x : d → ℝ} (hx : x ≠ 0) :
    0 < ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p) :=
  lt_of_le_of_ne (ProbabilityTheory.weightedLpNorm_nonneg (fun i ↦ (hμ i).le) x _)
    (fun h ↦ hx ((weightedLpNorm_eq_zero_iff_of_pos hμ hp x).mp h.symm))

/-- Euler identity for the squared weighted $\ell_p$ Lyapunov function:
$\langle \nabla W(x), x \rangle = \|x\|_{\mu, p}^2$. -/
theorem dotProduct_lyapGrad_self {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    (x : d → ℝ) :
    ∑ i : d, lyapGrad μ p x i * x i =
      (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ 2 := by
  by_cases hx : x = 0
  · subst hx; simp [lyapGrad_zero]
  · have hp0 : (0 : ℝ) < p := by linarith
    have hN := weightedLpNorm_pos_of_ne_zero hμ hp hx
    have hterm (i : d) :
        lyapGrad μ p x i * x i =
          (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) *
            (μ i * |x i| ^ p) := by
      rw [lyapGrad_eq_rpow_mul]
      have hxpow : |x i| ^ (p - 2) * (x i * x i) = |x i| ^ p := by
        by_cases hxi : x i = 0
        · simp [hxi, hp0.ne']
        · rw [← sq, ← sq_abs (x i), sq, ← mul_assoc,
            ← Real.rpow_add_one (abs_ne_zero.mpr hxi),
            ← Real.rpow_add_one (abs_ne_zero.mpr hxi)]
          ring_nf
      calc
        (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
            |x i| ^ (p - 2) * x i * x i
            = (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) *
                (μ i * (|x i| ^ (p - 2) * (x i * x i))) := by ring
        _ = _ := by rw [hxpow]
    simp_rw [hterm, ← mul_sum, sum_rpow_eq_weightedLpNorm_pow (fun i ↦ (hμ i).le) hp x]
    rw [← Real.rpow_add hN, show (2 - p) + p = (2 : ℕ) by norm_num, Real.rpow_natCast]

/-- Euler identity in terms of `lyapFun`: $\langle \nabla W(x), x \rangle = 2 W(x)$. -/
theorem dotProduct_lyapGrad_self_eq_two_mul {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    (x : d → ℝ) :
    ∑ i : d, lyapGrad μ p x i * x i = 2 * lyapFun μ p x := by
  rw [dotProduct_lyapGrad_self hμ hp x, two_mul_lyapFun]

private lemma holderConjugate_ofReal_div_sub_one {p : ℝ} (hp : 1 < p) :
    ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hq0 : 0 < p / (p - 1) := div_pos hp0 hp1
  refine ⟨?_⟩
  rw [inv_one, ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq0.le) (inv_nonneg.mpr hp0.le),
    show (p / (p - 1))⁻¹ + p⁻¹ = 1 by field_simp [hp0.ne', hp1.ne']; ring, ENNReal.ofReal_one]

/-- Dual Hölder bound on the gradient inner product for $1 \le p$ and $\mu > 0$:
$|\langle \nabla W(x), z \rangle| \le \|x\|_{\mu, p} \|z\|_{\mu, p}$. -/
theorem abs_dotProduct_lyapGrad_le {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 ≤ p)
    (x z : d → ℝ) :
    |∑ i : d, lyapGrad μ p x i * z i| ≤
      ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p) *
        ProbabilityTheory.weightedLpNorm μ z (ENNReal.ofReal p) := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  by_cases hx : x = 0
  · subst hx; simp [lyapGrad_zero]
  · have hN := weightedLpNorm_pos_of_ne_zero hμ hp hx
    have hN_pow_nn : 0 ≤ (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) :=
      Real.rpow_nonneg hN.le _
    have hterm (i : d) :
        |lyapGrad μ p x i * z i| ≤
          (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) *
            (μ i * |(|x i| ^ (p - 1)) * z i|) := by
      rw [lyapGrad_apply_of_ne_zero μ p hx i]
      have hsgn : |if 0 < x i then (1 : ℝ) else if x i < 0 then -1 else 0| ≤ 1 := by
        split_ifs <;> norm_num
      have hnn : 0 ≤ (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) *
          μ i * |x i| ^ (p - 1) :=
        mul_nonneg (mul_nonneg hN_pow_nn (hμ_nn i)) (Real.rpow_nonneg (abs_nonneg _) _)
      calc
        |(ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
            |x i| ^ (p - 1) * (if 0 < x i then 1 else if x i < 0 then -1 else 0) * z i|
            = ((ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
                |x i| ^ (p - 1)) *
                |if 0 < x i then (1 : ℝ) else if x i < 0 then -1 else 0| * |z i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hnn]
        _ ≤ ((ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) * μ i *
                |x i| ^ (p - 1)) * 1 * |z i| := by gcongr
        _ = _ := by
              rw [mul_one, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; ring
    have habs_sum :
        |∑ i : d, lyapGrad μ p x i * z i| ≤
          (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) *
            ∑ i : d, μ i * |(|x i| ^ (p - 1)) * z i| := by
      calc
        |∑ i : d, lyapGrad μ p x i * z i|
            ≤ ∑ i : d, |lyapGrad μ p x i * z i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : d, (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) *
              (μ i * |(|x i| ^ (p - 1)) * z i|) := sum_le_sum fun i _ ↦ hterm i
        _ = _ := (mul_sum ..).symm
    rcases hp.eq_or_lt with rfl | hp1
    · have hsum_one :
          ∑ i : d, μ i * |(|x i| ^ ((1 : ℝ) - 1)) * z i| =
            ProbabilityTheory.weightedLpNorm μ z (ENNReal.ofReal 1) := by
        simp [sub_self, ENNReal.ofReal_one, ProbabilityTheory.weightedLpNorm_one]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at habs_sum
      simpa [hsum_one] using habs_sum
    · have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) :=
        holderConjugate_ofReal_div_sub_one hp1
      have hhold := ProbabilityTheory.sum_mul_abs_le_weightedLpNorm hμ_nn
        (fun i ↦ |x i| ^ (p - 1)) z
        (p := ENNReal.ofReal (p / (p - 1))) (q := ENNReal.ofReal p)
      have hp0 : 0 < p := by linarith
      have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
      have hnorm_dual :
          ProbabilityTheory.weightedLpNorm μ (fun i ↦ |x i| ^ (p - 1))
              (ENNReal.ofReal (p / (p - 1))) =
            (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (p - 1) := by
        rw [weightedLpNorm_ofReal_eq_rpow μ ((one_le_div hp_sub).mpr (by linarith)),
          weightedLpNorm_ofReal_eq_rpow μ hp]
        have hsum_eq :
            ∑ i : d, μ i * |(|x i| ^ (p - 1))| ^ (p / (p - 1)) = ∑ i : d, μ i * |x i| ^ p :=
          sum_congr rfl fun i _ ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
              ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp_sub.ne']
        have hS_nn : 0 ≤ ∑ i : d, μ i * |x i| ^ p :=
          sum_nonneg fun i _ ↦ mul_nonneg (hμ_nn i) (Real.rpow_nonneg (abs_nonneg _) _)
        rw [hsum_eq, ← Real.rpow_mul hS_nn]
        congr 1; field_simp [hp0.ne', hp_sub.ne']
      calc
        |∑ i : d, lyapGrad μ p x i * z i|
            ≤ (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) *
                (ProbabilityTheory.weightedLpNorm μ (fun i ↦ |x i| ^ (p - 1))
                    (ENNReal.ofReal (p / (p - 1))) *
                  ProbabilityTheory.weightedLpNorm μ z (ENNReal.ofReal p)) :=
              habs_sum.trans (mul_le_mul_of_nonneg_left hhold hN_pow_nn)
        _ = ((ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (2 - p) *
                (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ (p - 1)) *
              ProbabilityTheory.weightedLpNorm μ z (ENNReal.ofReal p) := by rw [hnorm_dual]; ring
        _ = _ := by
              rw [← Real.rpow_add hN, show (2 - p) + (p - 1) = 1 by ring, Real.rpow_one]

end BasicIdentities

/-! ### 3. First-order differentiability, convexity, and $(p - 1)$-smoothness -/

section ConvexityAndSmoothness

variable {d : Type*} [Fintype d]

private lemma hasDerivAt_abs_rpow_sub_two_mul (u : ℝ) {p : ℝ} (hp : 2 < p) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ (p - 2) * t) ((p - 1) * |u| ^ (p - 2)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h_ev : (fun t : ℝ ↦ |t| ^ (p - 2) * t) =ᶠ[nhds u]
        (fun t : ℝ ↦ -((-t) ^ (p - 1))) := by
      filter_upwards [Iio_mem_nhds hu] with t ht
      rw [abs_of_neg ht, show p - 1 = (p - 2) + 1 by ring,
        Real.rpow_add_one (neg_pos.mpr ht).ne']
      ring
    have hderiv : HasDerivAt (fun t : ℝ ↦ -((-t) ^ (p - 1))) ((p - 1) * |u| ^ (p - 2)) u := by
      have h1 := (hasDerivAt_neg u).rpow_const (p := p - 1) (Or.inl (neg_pos.mpr hu).ne')
      convert h1.neg using 1
      rw [abs_of_neg hu]; ring_nf
    exact hderiv.congr_of_eventuallyEq h_ev
  · have hp2 : 0 < p - 2 := sub_pos.mpr hp
    rw [abs_zero, Real.zero_rpow hp2.ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 2)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp2.le
    have htend : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (p - 2)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
      have h0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [abs_zero, Real.zero_rpow hp2.ne'] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [slope_def_field, Set.mem_compl_singleton_iff.mp ht]
  · have h_ev : (fun t : ℝ ↦ |t| ^ (p - 2) * t) =ᶠ[nhds u] (fun t : ℝ ↦ t ^ (p - 1)) := by
      filter_upwards [Ioi_mem_nhds hu] with t ht
      rw [abs_of_pos ht, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one ht.ne']
    have hderiv : HasDerivAt (fun t : ℝ ↦ t ^ (p - 1)) ((p - 1) * |u| ^ (p - 2)) u := by
      convert (Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hu.ne')).const_mul 1 using 1
      · ext t; simp
      · rw [abs_of_pos hu]; ring_nf
    exact hderiv.congr_of_eventuallyEq h_ev

private lemma hasDerivAt_lyapSegment_sum {p : ℝ} (hp : 1 < p) (μ x v : d → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ i : d, μ i * |x i + s * v i| ^ p)
      (∑ i : d, μ i * (p * |x i + t * v i| ^ (p - 2) * (x i + t * v i) * v i)) t := by
  refine HasDerivAt.fun_sum (A' := fun i ↦
    μ i * (p * |x i + t * v i| ^ (p - 2) * (x i + t * v i) * v i)) fun i _ ↦ ?_
  have hlin : HasDerivAt (fun s : ℝ ↦ x i + s * v i) (v i) t := by
    simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
  refine (((hasDerivAt_abs_rpow (x i + t * v i) hp).comp t hlin).const_mul (μ i)).congr_deriv ?_
  ring

private lemma lyapSegment_sum_eq {μ : d → ℝ} (hμ : ∀ i, 0 ≤ μ i) {p : ℝ} (hp : 1 ≤ p)
    (x v : d → ℝ) (t : ℝ) :
    ∑ i : d, μ i * |x i + t * v i| ^ p =
      (ProbabilityTheory.weightedLpNorm μ (x + t • v) (ENNReal.ofReal p)) ^ p := by
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
    sum_rpow_eq_weightedLpNorm_pow hμ hp (x + t • v)

private lemma hasDerivAt_lyapSegment {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 1 < p)
    (x v : d → ℝ) {t : ℝ} (ht : x + t • v ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ lyapFun μ p (x + s • v))
      (∑ i : d, lyapGrad μ p (x + t • v) i * v i) t := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  let S : ℝ → ℝ := fun s ↦ ∑ i : d, μ i * |x i + s * v i| ^ p
  have hp0 : 0 < p := by linarith
  have hS_pos : 0 < S t := by
    dsimp only [S]
    rw [lyapSegment_sum_eq hμ_nn hp.le x v t]
    exact Real.rpow_pos_of_pos (weightedLpNorm_pos_of_ne_zero hμ hp.le ht) p
  have h_eq_fun :
      (fun s : ℝ ↦ lyapFun μ p (x + s • v)) = fun s ↦ (1 / 2 : ℝ) * (S s) ^ (2 / p) := by
    ext s
    rw [lyapFun_eq_sum_rpow hμ_nn hp.le (x + s • v)]
    simp only [S, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h_rpow := ((hasDerivAt_lyapSegment_sum hp μ x v t).rpow_const (p := 2 / p)
    (Or.inl hS_pos.ne')).const_mul (1 / 2 : ℝ)
  have hSpow : (S t) ^ (2 / p - 1) =
      (ProbabilityTheory.weightedLpNorm μ (x + t • v) (ENNReal.ofReal p)) ^ (2 - p) := by
    dsimp only [S]
    rw [lyapSegment_sum_eq hμ_nn hp.le x v t,
      ← Real.rpow_mul (ProbabilityTheory.weightedLpNorm_nonneg hμ_nn _ _)]
    congr 1; field_simp [hp0.ne']
  have h_val :
      (1 / 2 : ℝ) *
          ((∑ i : d, μ i * (p * |x i + t * v i| ^ (p - 2) * (x i + t * v i) * v i)) *
            (2 / p) * (S t) ^ (2 / p - 1)) =
        ∑ i : d, lyapGrad μ p (x + t • v) i * v i := by
    rw [sum_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [lyapGrad_eq_rpow_mul, ← hSpow]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hp0.ne']
  rw [h_eq_fun, ← h_val]
  exact h_rpow

/-- First-order convexity (subgradient) inequality for `lyapFun` when $\mu > 0$ and $2 \le p$:
$W(x) + \langle \nabla W(x), y - x \rangle \le W(y)$. -/
theorem lyapFun_convex_subgradient {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    (x y : d → ℝ) :
    lyapFun μ p x + ∑ i : d, lyapGrad μ p x i * (y i - x i) ≤ lyapFun μ p y := by
  by_cases hx : x = 0
  · subst hx; simp [lyapGrad_zero, lyapFun_nonneg]
  · have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
    have hp1 : (1 : ℝ) < p := by linarith
    let v : d → ℝ := y - x
    let φ : ℝ → ℝ := fun t ↦ lyapFun μ p (x + t • v)
    have hderiv : HasDerivAt φ (∑ i : d, lyapGrad μ p x i * v i) 0 := by
      simpa [φ, zero_smul, add_zero] using hasDerivAt_lyapSegment hμ hp1 x v (t := 0) (by simpa)
    have htend :
        Filter.Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∑ i : d, lyapGrad μ p x i * v i)) := by
      simpa [φ, zero_add, smul_eq_mul, inv_mul_eq_div] using hderiv.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), (φ t - φ 0) / t ≤ φ 1 - φ 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : x + t • v = (1 - t) • x + t • y := by
        ext i; simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      have htri :
          ProbabilityTheory.weightedLpNorm μ (x + t • v) (ENNReal.ofReal p) ≤
            (1 - t) * ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p) +
              t * ProbabilityTheory.weightedLpNorm μ y (ENNReal.ofReal p) := by
        rw [hcomb]
        have hadd := ProbabilityTheory.weightedLpNorm_add_le hμ_nn ((1 - t) • x) (t • y)
          (ENNReal.one_le_ofReal.mpr hp1.le)
        rwa [ProbabilityTheory.weightedLpNorm_smul hμ_nn,
          ProbabilityTheory.weightedLpNorm_smul hμ_nn,
          abs_of_nonneg (sub_nonneg.mpr ht.2.le), abs_of_nonneg ht.1.le] at hadd
      have hsq :
          ((1 - t) * ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p) +
              t * ProbabilityTheory.weightedLpNorm μ y (ENNReal.ofReal p)) ^ 2 ≤
            (1 - t) * (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ 2 +
              t * (ProbabilityTheory.weightedLpNorm μ y (ENNReal.ofReal p)) ^ 2 := by
        have hnn : 0 ≤ t * (1 - t) *
            (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p) -
              ProbabilityTheory.weightedLpNorm μ y (ENNReal.ofReal p)) ^ 2 :=
          mul_nonneg (mul_nonneg ht.1.le (sub_nonneg.mpr ht.2.le)) (sq_nonneg _)
        linarith
      have hφ_le : φ t ≤ (1 - t) * φ 0 + t * φ 1 := by
        have hN := ProbabilityTheory.weightedLpNorm_nonneg hμ_nn (x + t • v) (ENNReal.ofReal p)
        have hsq' := (sq_le_sq₀ hN (add_nonneg
          (mul_nonneg (sub_nonneg.mpr ht.2.le) (ProbabilityTheory.weightedLpNorm_nonneg hμ_nn _ _))
          (mul_nonneg ht.1.le (ProbabilityTheory.weightedLpNorm_nonneg hμ_nn _ _)))).mpr htri
        have hxy : x + v = y := by ext i; simp [v]
        have hcomb_lyap := hsq'.trans hsq
        simp only [φ, lyapFun_def, zero_smul, add_zero, one_smul]
        rw [hxy]; linarith
      rw [div_le_iff₀ ht.1]; linarith
    have hle := le_of_tendsto htend hev
    have hxy : x + v = y := by ext i; simp [v]
    have h0 : φ 0 = lyapFun μ p x := by simp [φ]
    have h1 : φ 1 = lyapFun μ p y := by simp [φ, hxy]
    rw [h0, h1] at hle
    simpa [v, Pi.sub_apply] using
      show lyapFun μ p x + ∑ i : d, lyapGrad μ p x i * v i ≤ lyapFun μ p y by linarith

private lemma lyapFun_smooth_two {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) (x y : d → ℝ) :
    lyapFun μ 2 y ≤
      lyapFun μ 2 x + ∑ i : d, lyapGrad μ 2 x i * (y i - x i) +
        ((2 - 1) / 2 : ℝ) *
          (ProbabilityTheory.weightedLpNorm μ (y - x) (ENNReal.ofReal 2)) ^ 2 := by
  have hw (z : d → ℝ) :
      (ProbabilityTheory.weightedLpNorm μ z (ENNReal.ofReal 2)) ^ 2 = ∑ i : d, μ i * z i ^ 2 := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat,
      ← sum_rpow_eq_weightedLpNorm_pow (fun i ↦ (hμ i).le) (by norm_num : (1 : ℝ) ≤ 2) z]
    exact sum_congr rfl fun i _ ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have hgrad (i : d) : lyapGrad μ 2 x i = μ i * x i := by rw [lyapGrad_eq_rpow_mul]; simp
  simp_rw [lyapFun_def, hw, hgrad]
  refine le_of_eq ?_
  simp only [mul_sum, ← sum_add_distrib, Pi.sub_apply]
  exact sum_congr rfl fun i _ ↦ by ring

private lemma lyapFun_smooth_collinear {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    (x : d → ℝ) (c : ℝ) :
    lyapFun μ p (c • x) ≤
      lyapFun μ p x + ∑ i : d, lyapGrad μ p x i * ((c • x) i - x i) +
        ((p - 1) / 2 : ℝ) *
          (ProbabilityTheory.weightedLpNorm μ (c • x - x) (ENNReal.ofReal p)) ^ 2 := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hgrad : ∑ i : d, lyapGrad μ p x i * ((c • x) i - x i) =
      (c - 1) * (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ 2 := by
    have hterm (i : d) :
        lyapGrad μ p x i * ((c • x) i - x i) = (c - 1) * (lyapGrad μ p x i * x i) := by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hterm, ← mul_sum, dotProduct_lyapGrad_self hμ (by linarith : 1 ≤ p) x]
  have hdiff : c • x - x = (c - 1) • x := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [lyapFun_smul hμ_nn p c x, lyapFun_def, hgrad, hdiff,
    ProbabilityTheory.weightedLpNorm_smul hμ_nn, mul_pow, sq_abs]
  have hcoef : (1 / 2 : ℝ) ≤ (p - 1) / 2 := by linarith
  have hprod : 0 ≤ (c - 1) ^ 2 * (ProbabilityTheory.weightedLpNorm μ x (ENNReal.ofReal p)) ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_right hcoef hprod]

private lemma holderConjugate_ofReal_smooth {p : ℝ} (hp : 2 < p) :
    ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 2))) (ENNReal.ofReal (p / 2)) := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hq1 : 0 < p / (p - 2) := div_pos hp0 hp2
  have hq2 : 0 < p / 2 := by linarith
  refine ⟨?_⟩
  rw [inv_one, ← ENNReal.ofReal_inv_of_pos hq1, ← ENNReal.ofReal_inv_of_pos hq2,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hq1.le) (inv_nonneg.mpr hq2.le),
    show (p / (p - 2))⁻¹ + (p / 2)⁻¹ = 1 by field_simp [hp0.ne', hp2.ne']; ring, ENNReal.ofReal_one]

private lemma lyapFun_smooth_strict {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 < p)
    (x y : d → ℝ) (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ≠ 0) :
    lyapFun μ p y ≤
      lyapFun μ p x + ∑ i : d, lyapGrad μ p x i * (y i - x i) +
        ((p - 1) / 2 : ℝ) *
          (ProbabilityTheory.weightedLpNorm μ (y - x) (ENNReal.ofReal p)) ^ 2 := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  let v : d → ℝ := y - x
  let S : ℝ → ℝ := fun t ↦ ∑ i : d, μ i * |x i + t * v i| ^ p
  let S' : ℝ → ℝ := fun t ↦
    ∑ i : d, μ i * (p * |x i + t * v i| ^ (p - 2) * (x i + t * v i) * v i)
  let S'' : ℝ → ℝ := fun t ↦
    ∑ i : d, μ i * (p * (p - 1) * |x i + t * v i| ^ (p - 2) * v i ^ 2)
  let φ : ℝ → ℝ := fun t ↦ lyapFun μ p (x + t • v)
  let φ' : ℝ → ℝ := fun t ↦ (1 / p) * (S t) ^ (2 / p - 1) * S' t
  let φ'' : ℝ → ℝ := fun t ↦
    (1 / p) * ((2 / p - 1) * (S t) ^ (2 / p - 2) * (S' t) ^ 2 + (S t) ^ (2 / p - 1) * S'' t)
  have hS_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < S t := by
    dsimp only [S]
    rw [lyapSegment_sum_eq hμ_nn hp1.le x v t]
    exact Real.rpow_pos_of_pos (weightedLpNorm_pos_of_ne_zero hμ hp1.le (hseg t ht)) p
  have hS'_deriv (t : ℝ) : HasDerivAt S' (S'' t) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hlin : HasDerivAt (fun s : ℝ ↦ x i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (x i)
    have hcomp := (hasDerivAt_abs_rpow_sub_two_mul (x i + t * v i) hp).comp t hlin
    have hmul := ((hcomp.const_mul p).mul_const (v i)).const_mul (μ i)
    have heq : (fun s : ℝ ↦ μ i * (p * |x i + s * v i| ^ (p - 2) * (x i + s * v i) * v i)) =
        fun s : ℝ ↦ μ i * (p * ((fun u : ℝ ↦ |u| ^ (p - 2) * u) (x i + s * v i)) * v i) := by
      ext s; ring
    rw [heq]
    exact hmul.congr_deriv (by ring)
  have hφ_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt φ (φ' t) t := by
    have h_eq_fun : φ = fun s ↦ (1 / 2 : ℝ) * (S s) ^ (2 / p) := by
      ext s; rw [show φ s = lyapFun μ p (x + s • v) from rfl,
        lyapFun_eq_sum_rpow hμ_nn hp1.le (x + s • v)]
      simp only [S, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h_eq_fun]
    have hrpow := ((hasDerivAt_lyapSegment_sum hp1 μ x v t).rpow_const (p := 2 / p)
      (Or.inl (hS_pos t ht).ne')).const_mul (1 / 2 : ℝ)
    convert hrpow using 1; dsimp only [φ']; ring
  have hφ'_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt φ' (φ'' t) t := by
    have hrpow := (hasDerivAt_lyapSegment_sum hp1 μ x v t).rpow_const (p := 2 / p - 1)
      (Or.inl (hS_pos t ht).ne')
    convert (hrpow.mul (hS'_deriv t)).const_mul (1 / p) using 1
    · ext s; dsimp only [φ']; simp only [Pi.mul_apply]; ring
    · dsimp only [φ'']; rw [show (2 / p - 1) - 1 = 2 / p - 2 by ring]; ring
  let L : ℝ := (p - 1) * (ProbabilityTheory.weightedLpNorm μ v (ENNReal.ofReal p)) ^ 2
  have hφ''_le (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : φ'' t ≤ L := by
    have hSt := hS_pos t ht
    have hfirst : (1 / p) * ((2 / p - 1) * (S t) ^ (2 / p - 2) * (S' t) ^ 2) ≤ 0 := by
      have h2p : 2 / p - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hp0]; exact hp.le
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg h2p (Real.rpow_nonneg hSt.le _)) (sq_nonneg _))
    have : ENNReal.HolderConjugate (ENNReal.ofReal (p / (p - 2))) (ENNReal.ofReal (p / 2)) :=
      holderConjugate_ofReal_smooth hp
    have hhold := ProbabilityTheory.sum_mul_abs_le_weightedLpNorm hμ_nn
      (fun i ↦ |x i + t * v i| ^ (p - 2)) (fun i ↦ v i ^ 2)
      (p := ENNReal.ofReal (p / (p - 2))) (q := ENNReal.ofReal (p / 2))
    have hsum_abs :
        ∑ i : d, μ i * |(|x i + t * v i| ^ (p - 2)) * v i ^ 2| =
          ∑ i : d, μ i * (|x i + t * v i| ^ (p - 2) * v i ^ 2) :=
      sum_congr rfl fun i _ ↦ by
        rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (sq_nonneg _))]
    have hnorm1 :
        ProbabilityTheory.weightedLpNorm μ (fun i ↦ |x i + t * v i| ^ (p - 2))
            (ENNReal.ofReal (p / (p - 2))) = (S t) ^ ((p - 2) / p) := by
      rw [weightedLpNorm_ofReal_eq_rpow μ ((one_le_div hp2).mpr (by linarith))]
      have hsum_eq :
          ∑ i : d, μ i * |(|x i + t * v i| ^ (p - 2))| ^ (p / (p - 2)) = S t :=
        sum_congr rfl fun i _ ↦ by
          rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
            mul_div_cancel₀ _ hp2.ne']
      rw [hsum_eq, one_div_div]
    have hnorm2 :
        ProbabilityTheory.weightedLpNorm μ (fun i ↦ v i ^ 2) (ENNReal.ofReal (p / 2)) =
          (ProbabilityTheory.weightedLpNorm μ v (ENNReal.ofReal p)) ^ 2 := by
      rw [weightedLpNorm_ofReal_eq_rpow μ (by linarith), weightedLpNorm_ofReal_eq_rpow μ hp1.le]
      have hsum_eq : ∑ i : d, μ i * |v i ^ 2| ^ (p / 2) = ∑ i : d, μ i * |v i| ^ p :=
        sum_congr rfl fun i _ ↦ by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (v i),
            show (|v i| ^ 2 : ℝ) = |v i| ^ (2 : ℝ) by norm_cast,
            ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
      have hV_nn : 0 ≤ ∑ i : d, μ i * |v i| ^ p :=
        sum_nonneg fun i _ ↦ mul_nonneg (hμ_nn i) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [hsum_eq, ← Real.rpow_natCast, ← Real.rpow_mul hV_nn,
        show (1 / (p / 2) : ℝ) = 2 / p by ring]
      congr 1; push_cast; ring
    rw [hsum_abs, hnorm1, hnorm2] at hhold
    have hS_cancel : (S t) ^ (2 / p - 1) * (S t) ^ ((p - 2) / p) = 1 := by
      rw [← Real.rpow_add hSt, show (2 / p - 1) + (p - 2) / p = 0 by field_simp [hp0.ne']; ring,
        Real.rpow_zero]
    have hS''_eq : (1 / p) * ((S t) ^ (2 / p - 1) * S'' t) =
        (p - 1) * (S t) ^ (2 / p - 1) *
          ∑ i : d, μ i * (|x i + t * v i| ^ (p - 2) * v i ^ 2) := by
      dsimp only [S'']; rw [mul_sum, mul_sum, mul_sum]
      exact sum_congr rfl fun i _ ↦ by field_simp [hp0.ne']
    have hsecond : (1 / p) * ((S t) ^ (2 / p - 1) * S'' t) ≤ L := by
      rw [hS''_eq]
      calc
        (p - 1) * (S t) ^ (2 / p - 1) *
            ∑ i : d, μ i * (|x i + t * v i| ^ (p - 2) * v i ^ 2)
            ≤ (p - 1) * (S t) ^ (2 / p - 1) *
                ((S t) ^ ((p - 2) / p) *
                  (ProbabilityTheory.weightedLpNorm μ v (ENNReal.ofReal p)) ^ 2) := by gcongr
        _ = L := by dsimp only [L]; rw [← mul_assoc, mul_assoc (p - 1), hS_cancel, mul_one]
    dsimp only [φ'']; rw [mul_add]; linarith
  have hg1_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ φ' s - L * s) (φ'' t - L) t := by
    have hsub := (hφ'_deriv t ht).sub ((hasDerivAt_id t).const_mul L)
    exact (show (fun s ↦ φ' s - L * s) = φ' - fun s ↦ L * id s by ext s; rfl) ▸
      hsub.congr_deriv (by ring)
  have hg1_anti : AntitoneOn (fun s ↦ φ' s - L * s) (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hg1_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg1_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ sub_nonpos.mpr (hφ''_le t (interior_subset ht)))
  have hφ'_bound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : φ' t ≤ φ' 0 + L * t := by
    have hle := hg1_anti ⟨le_rfl, zero_le_one⟩ ht ht.1
    simp only [mul_zero, sub_zero] at hle; linarith
  have hg2_deriv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s ↦ φ s - φ' 0 * s - (L / 2) * s ^ 2) (φ' t - φ' 0 - L * t) t := by
    have hsub := ((hφ_deriv t ht).sub ((hasDerivAt_id t).const_mul (φ' 0))).sub
      ((hasDerivAt_pow 2 t).const_mul (L / 2))
    exact (show (fun s ↦ φ s - φ' 0 * s - (L / 2) * s ^ 2) =
        (φ - fun s ↦ φ' 0 * id s) - fun s ↦ (L / 2) * s ^ 2 by ext s; rfl) ▸
      hsub.congr_deriv (by ring)
  have hg2_anti :
      AntitoneOn (fun s ↦ φ s - φ' 0 * s - (L / 2) * s ^ 2) (Set.Icc (0 : ℝ) 1) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht ↦ (hg2_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg2_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by have hb := hφ'_bound t (interior_subset ht); linarith)
  have hfinal := hg2_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = lyapFun μ p x := by simp [φ]
  have hxy : x + v = y := by ext i; simp [v]
  have hφ1 : φ 1 = lyapFun μ p y := by simp [φ, hxy]
  have hφ'0 : φ' 0 = ∑ i : d, lyapGrad μ p x i * (y i - x i) := by
    have hd1 := hasDerivAt_lyapSegment hμ hp1 x v (t := 0)
      (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩)
    simpa [v, Pi.sub_apply] using (hφ_deriv 0 ⟨le_rfl, zero_le_one⟩).unique hd1
  simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    mul_one, one_pow, hφ1, hφ0, hφ'0] at hfinal
  have hL : L / 2 = ((p - 1) / 2 : ℝ) *
      (ProbabilityTheory.weightedLpNorm μ (y - x) (ENNReal.ofReal p)) ^ 2 := by
    dsimp only [L, v]; ring
  linarith

/-- $(p - 1)$-smoothness of the squared weighted $\ell_p$ Lyapunov function $W(x)$ with respect
to $\|\cdot\|_{\mu, p}$ for $2 \le p$ and $\mu > 0$ (Beck 2017):
$W(y) \le W(x) + \langle \nabla W(x), y - x \rangle + \frac{p - 1}{2}\|y - x\|_{\mu, p}^2$. -/
theorem lyapFun_smooth {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p) (x y : d → ℝ) :
    lyapFun μ p y ≤
      lyapFun μ p x + ∑ i : d, lyapGrad μ p x i * (y i - x i) +
        ((p - 1) / 2 : ℝ) *
          (ProbabilityTheory.weightedLpNorm μ (y - x) (ENNReal.ofReal p)) ^ 2 := by
  rcases hp.eq_or_lt with rfl | hp2
  · exact lyapFun_smooth_two hμ x y
  · by_cases hx : x = 0
    · subst hx
      simp only [lyapGrad_zero, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, sub_zero,
        lyapFun_zero]
      rw [lyapFun_def]
      have hN2 : 0 ≤ (ProbabilityTheory.weightedLpNorm μ y (ENNReal.ofReal p)) ^ 2 := sq_nonneg _
      have hcoef : (1 / 2 : ℝ) ≤ (p - 1) / 2 := by linarith
      linarith [mul_le_mul_of_nonneg_right hcoef hN2]
    · by_cases hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ≠ 0
      · exact lyapFun_smooth_strict hμ hp2 x y hseg
      · push Not at hseg
        obtain ⟨t₀, ht₀, hzero⟩ := hseg
        rcases eq_or_lt_of_le ht₀.1 with rfl | ht₀_pos
        · exact absurd (by simpa using hzero) hx
        · have hy_eq : y = ((t₀ - 1) / t₀) • x := by
            ext i
            have hi := congrFun hzero i
            simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
              smul_eq_mul] at hi ⊢
            field_simp [ht₀_pos.ne']; linarith
          rw [hy_eq]
          exact lyapFun_smooth_collinear hμ hp2.le x ((t₀ - 1) / t₀)

/-- $(p - 1)$-Lipschitz gradient bound in the dual weighted $\ell_p$ pairing for $2 \le p$ and
$\mu > 0$:
$|\langle \nabla W(x) - \nabla W(y), z \rangle| \le (p - 1)\|x - y\|_{\mu, p}\|z\|_{\mu, p}$. -/
theorem abs_dotProduct_lyapGrad_sub_le {μ : d → ℝ} (hμ : ∀ i, 0 < μ i) {p : ℝ} (hp : 2 ≤ p)
    (x y z : d → ℝ) :
    |∑ i : d, (lyapGrad μ p x i - lyapGrad μ p y i) * z i| ≤
      (p - 1) * ProbabilityTheory.weightedLpNorm μ (x - y) (ENNReal.ofReal p) *
        ProbabilityTheory.weightedLpNorm μ z (ENNReal.ofReal p) := by
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦ (hμ i).le
  have hbound_dir (a b w : d → ℝ) :
      ∑ i : d, (lyapGrad μ p a i - lyapGrad μ p b i) * w i ≤
        ((p - 1) / 2 : ℝ) *
          ((ProbabilityTheory.weightedLpNorm μ (a - b) (ENNReal.ofReal p)) ^ 2 +
            (ProbabilityTheory.weightedLpNorm μ w (ENNReal.ofReal p)) ^ 2) := by
    have hconv := lyapFun_convex_subgradient hμ hp b (a - w)
    have hsm1 := lyapFun_smooth hμ hp a (a - w)
    have hsm2 := lyapFun_smooth hμ hp b a
    have hnorm_w :
        ProbabilityTheory.weightedLpNorm μ (a - w - a) (ENNReal.ofReal p) =
          ProbabilityTheory.weightedLpNorm μ w (ENNReal.ofReal p) := by
      rw [show a - w - a = -w by abel, ProbabilityTheory.weightedLpNorm_neg]
    rw [hnorm_w] at hsm1
    have hsum1 :
        ∑ i : d, lyapGrad μ p a i * ((a - w) i - a i) = -∑ i : d, lyapGrad μ p a i * w i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
    have hsum2 :
        ∑ i : d, lyapGrad μ p b i * ((a - w) i - b i) =
          ∑ i : d, lyapGrad μ p b i * (a i - b i) - ∑ i : d, lyapGrad μ p b i * w i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
    have hsum_diff :
        ∑ i : d, (lyapGrad μ p a i - lyapGrad μ p b i) * w i =
          ∑ i : d, lyapGrad μ p a i * w i - ∑ i : d, lyapGrad μ p b i * w i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    rw [hsum1] at hsm1; rw [hsum2] at hconv; rw [hsum_diff]; linarith
  have hbound_abs (w : d → ℝ) :
      |∑ i : d, (lyapGrad μ p x i - lyapGrad μ p y i) * w i| ≤
        ((p - 1) / 2 : ℝ) *
          ((ProbabilityTheory.weightedLpNorm μ (x - y) (ENNReal.ofReal p)) ^ 2 +
            (ProbabilityTheory.weightedLpNorm μ w (ENNReal.ofReal p)) ^ 2) := by
    rw [abs_le]
    refine ⟨?_, hbound_dir x y w⟩
    have hneg := hbound_dir x y (-w)
    rw [ProbabilityTheory.weightedLpNorm_neg] at hneg
    have hsum_neg :
        ∑ i : d, (lyapGrad μ p x i - lyapGrad μ p y i) * (-w) i =
          -∑ i : d, (lyapGrad μ p x i - lyapGrad μ p y i) * w i := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
    linarith
  have hp1 : 1 ≤ p := by linarith
  by_cases hxy : x = y
  · subst hxy; simp [sub_self]
  · by_cases hz : z = 0
    · subst hz; simp
    · have hNxy := weightedLpNorm_pos_of_ne_zero hμ hp1 (sub_ne_zero.mpr hxy)
      have hNz := weightedLpNorm_pos_of_ne_zero hμ hp1 hz
      let c : ℝ :=
        ProbabilityTheory.weightedLpNorm μ (x - y) (ENNReal.ofReal p) /
          ProbabilityTheory.weightedLpNorm μ z (ENNReal.ofReal p)
      have hc_pos : 0 < c := div_pos hNxy hNz
      have hsc := hbound_abs (c • z)
      have hnorm_cz :
          ProbabilityTheory.weightedLpNorm μ (c • z) (ENNReal.ofReal p) =
            ProbabilityTheory.weightedLpNorm μ (x - y) (ENNReal.ofReal p) := by
        rw [ProbabilityTheory.weightedLpNorm_smul hμ_nn, abs_of_pos hc_pos]
        exact div_mul_cancel₀ _ hNz.ne'
      have hsum_cz :
          |∑ i : d, (lyapGrad μ p x i - lyapGrad μ p y i) * (c • z) i| =
            c * |∑ i : d, (lyapGrad μ p x i - lyapGrad μ p y i) * z i| := by
        have h1 :
            ∑ i : d, (lyapGrad μ p x i - lyapGrad μ p y i) * (c • z) i =
              c * ∑ i : d, (lyapGrad μ p x i - lyapGrad μ p y i) * z i := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [h1, abs_mul, abs_of_pos hc_pos]
      rw [hnorm_cz, hsum_cz] at hsc
      have hmul :
          c * |∑ i : d, (lyapGrad μ p x i - lyapGrad μ p y i) * z i| ≤
            (p - 1) * (ProbabilityTheory.weightedLpNorm μ (x - y) (ENNReal.ofReal p)) ^ 2 := by
        linarith
      refine ((le_div_iff₀' hc_pos).mpr hmul).trans_eq ?_
      dsimp only [c]; field_simp [hNxy.ne', hNz.ne']

end ConvexityAndSmoothness

end Papers.arxiv_2106_12729
