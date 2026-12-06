module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyril Belardinelli, "A short study of
   generalized Dirichlet Integrals via tempered distributions", arXiv:2110.00638,
   https://arxiv.org/abs/2110.00638. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00638.AppendixFourierTransforms
public import Papers.arxiv_2110_00638.ClosedForm

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Laplace-Damped Generalized Dirichlet Integrals (`Eqs. (10)–(11)`)

This module formalizes Section 2 (`Eqs. (10)–(11)`,
lines 212–239) of Cyril Belardinelli, *A short study of generalized Dirichlet Integrals via
tempered distributions*, `arXiv:2110.00638`:

1. **`dampedDirichletIntegral` and `dampedDirichletExplicitSum`**:
   $$I_\varepsilon(m, n) := \int_0^\infty \frac{\sin^n x}{x^m} e^{-\varepsilon x}\,\mathrm{d}x$$
   and the explicit complex-logarithmic sum of Eq. `(11)`.
2. **`dampedDirichletExplicitSum_eq_fourierRep_sum` and
   `dampedDirichletIntegral_eq_fourierRep_sum` (`Eq. (10)`)**:
   connecting $I_\varepsilon(m, n)$ directly to the paper's tempered-distribution Fourier
   transform formula $\mathscr{F}[\Theta(x)/x^m]_{k = 2l - n - i\varepsilon}$
   (`fourierHeavisideDivPowRep`, proved from `heavisideDivPowDist`,
   `iteratedDeriv_heavisideDivXDist`, `paperFourierDist_heavisideDivPowDist`, and
   `paperFourierDist_heavisideDivXDist`):
   $$\int_0^\infty \frac{\sin^n x}{x^m} e^{-\varepsilon x}\,\mathrm{d}x =
     \frac{1}{(2i)^n} \sum_{l=0}^n (-1)^l \binom{n}{l}
       \mathscr{F}\left[\frac{\Theta(x)}{x^m}\right]_{k = 2l - n - i\varepsilon}.$$
3. **`dampedDirichletIntegral_eq_explicit_sum` (`Eq. (11)`)**:
   rigorously verified for all $1 \le m \le n$ and $\varepsilon > 0$ via the base case $m = 1$
   (from Euler's expansion and the Frullani integral) and $(m - 1)$-fold
   $\varepsilon$-differentiation with vanishing at $\varepsilon \to +\infty$.
4. **`tendsto_dampedDirichletExplicitSum_nhdsGT_zero`**: evaluation of the $\varepsilon \to 0^+$
   limit of the explicit sum as `dirichletClosedForm m n` for $n \ge m \ge 2$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_00638

open Complex Filter MeasureTheory Set
open scoped BigOperators Finset Topology

/-! ### 1. Definitions and Vanishing of the Auxiliary Binomial Sum -/

/-- Laplace-damped generalized Dirichlet integral (`arXiv:2110.00638`, Eq. `(10)`, line 214):
$$I_\varepsilon(m, n) :=
  \int_0^\infty \frac{\sin^n x}{x^m} \mathrm{e}^{-\varepsilon x}\,\mathrm{d}x.$$ -/
noncomputable def dampedDirichletIntegral (m n : ℕ) (ε : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    (((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m)) * Complex.exp (-(ε : ℂ) * (x : ℂ))

theorem dampedDirichletIntegral_apply (m n : ℕ) (ε : ℝ) :
    dampedDirichletIntegral m n ε =
      ∫ x in Set.Ioi (0 : ℝ),
        (((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m)) * Complex.exp (-(ε : ℂ) * (x : ℂ)) := by
  unfold dampedDirichletIntegral
  rfl

/-- Explicit right-hand side of Eq. `(11)` (`\label{formula_20}`, line 222) for $\varepsilon > 0$:
$$\frac{i^{m-n+1}}{2^n (m-1)!}\sum_{l=0}^n (-1)^l \binom{n}{l} (n - 2l + i\varepsilon)^{m-1}
  \ln[i(2l - n - i\varepsilon)] +
  (C - \gamma)\frac{i^{m-1-n}}{2^n (m-1)!}\sum_{l=0}^n (-1)^l \binom{n}{l}
  (n - 2l + i\varepsilon)^{m-1},$$
where $C = \sum_{j=1}^{m-1} \frac{1}{j}$. -/
noncomputable def dampedDirichletExplicitSum (m n : ℕ) (ε : ℝ) : ℂ :=
  (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
    (∑ l ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
        ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
        Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))) +
  ((∑ j ∈ Finset.range (m - 1), (1 / ((j + 1 : ℕ) : ℂ))) -
      (Real.eulerMascheroniConstant : ℂ)) *
    (Complex.I ^ ((m : ℤ) - 1 - (n : ℤ)) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
    ∑ l ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
        ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1)

/-- **Paper Eq. `(10)` → Eq. `(11)` algebraic bridge**
(`arXiv:2110.00638`, lines 214–227): evaluating the Corollary 2.1 + Eq. `(6)` regular-distribution
density `fourierHeavisideDivPowRep m` at complexified frequency $k = 2l - n - i\varepsilon$
recovers `dampedDirichletExplicitSum m n ε` term-for-term. -/
theorem dampedDirichletExplicitSum_eq_fourierRep_sum {m n : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    (1 / (2 * Complex.I) ^ n) *
      ∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
          fourierHeavisideDivPowRep m (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) =
      dampedDirichletExplicitSum m n ε := by
  simp only [fourierHeavisideDivPowRep_apply, dampedDirichletExplicitSum]
  have h2In : (2 * Complex.I) ^ n = (2 : ℂ) ^ n * Complex.I ^ n := mul_pow 2 Complex.I n
  have hIn : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hfac : (((m - 1).factorial : ℂ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))
  have hI_pow1 :
      Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) =
        Complex.I ^ (m - 1) * (Complex.I ^ n)⁻¹ * Complex.I ^ (2 : ℤ) := by
    have hexp : ((m : ℤ) - (n : ℤ) + 1) = (((m - 1 : ℕ) : ℤ) + -(n : ℤ)) + 2 := by
      omega
    rw [hexp, zpow_add₀ Complex.I_ne_zero, zpow_add₀ Complex.I_ne_zero, zpow_neg,
      zpow_natCast, zpow_natCast]
  have hI_pow2 :
      Complex.I ^ ((m : ℤ) - 1 - (n : ℤ)) = Complex.I ^ (m - 1) * (Complex.I ^ n)⁻¹ := by
    have hexp : ((m : ℤ) - 1 - (n : ℤ)) = ((m - 1 : ℕ) : ℤ) + -(n : ℤ) := by
      omega
    rw [hexp, zpow_add₀ Complex.I_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]
  have hterm :
      ∀ l : ℕ,
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            (((-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) ^ (m - 1) /
                ((m - 1).factorial : ℂ)) *
              (-((Real.eulerMascheroniConstant : ℂ)) -
                Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) +
                ∑ j ∈ Finset.range (m - 1), (1 / ((j + 1 : ℕ) : ℂ)))) =
          ((Complex.I ^ (m - 1) * (-1 : ℂ)) / ((m - 1).factorial : ℂ)) *
            ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))) +
          ((∑ j ∈ Finset.range (m - 1), (1 / ((j + 1 : ℕ) : ℂ))) -
              (Real.eulerMascheroniConstant : ℂ)) *
            (Complex.I ^ (m - 1) / ((m - 1).factorial : ℂ)) *
            ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1)) := by
    intro l
    have hswap :
        (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) ^ (m - 1) =
          Complex.I ^ (m - 1) * ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) := by
      rw [← mul_pow]
      congr 1
      ring
    rw [hswap]
    ring
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, mul_add, h2In, hI_pow1, hI_pow2, zpow_two, Complex.I_mul_I]
  field_simp [h2n, hIn, hfac]

/-- Alternating binomial sum weighted by $(n - 2l + z)^d$ vanishes for $d < n$. -/
theorem sum_neg_one_pow_choose_mul_add_pow_eq_zero {d n : ℕ} (hdn : d < n) (z : ℂ) :
    ∑ l ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ) + z) ^ d = 0 := by
  have hexp : ∀ l : ℕ,
      ((n : ℂ) - 2 * (l : ℂ) + z) ^ d =
        ∑ k ∈ Finset.range (d + 1),
          (Nat.choose d k : ℂ) * z ^ (d - k) * ((n : ℂ) - 2 * (l : ℂ)) ^ k := by
    intro l
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  calc
    ∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ) + z) ^ d
      = ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (d + 1),
          ((Nat.choose d k : ℂ) * z ^ (d - k)) *
            ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ k) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [hexp l, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range (d + 1),
          ((Nat.choose d k : ℂ) * z ^ (d - k)) *
            ∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]
    _ = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases eq_or_ne k 0 with rfl | hk0
          · simp only [pow_zero, mul_one]
            rw [sum_neg_one_pow_choose_eq_zero (by omega : 1 ≤ n), mul_zero]
          · have hk1 : k + 1 - 1 = k := by omega
            have hzero :=
              sum_neg_one_pow_choose_mul_sub_two_mul_pow_eq_zero (m := k + 1) (n := n)
                (by omega) (by omega)
            rw [hk1] at hzero
            rw [hzero, mul_zero]

/-- Simplified form of `dampedDirichletExplicitSum` for $1 \le m \le n$, where the second
alternating binomial sum vanishes identically. -/
theorem dampedDirichletExplicitSum_eq_first_term {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (ε : ℝ) :
    dampedDirichletExplicitSum m n ε =
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) := by
  dsimp only [dampedDirichletExplicitSum]
  rw [sum_neg_one_pow_choose_mul_add_pow_eq_zero (by omega : m - 1 < n), mul_zero, add_zero]

/-! ### 2. Base Case $m = 1$ of `dampedDirichletIntegral_eq_explicit_sum` -/

private lemma norm_sin_pow_div_pow_le_one {m n : ℕ} (hmn : m ≤ n)
    {x : ℝ} (hx : 0 < x) :
    ‖((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m)‖ ≤ 1 := by
  rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx]
  by_cases hx1 : x ≤ 1
  · have hsin : |Real.sin x| ≤ x := by
      simpa [abs_of_pos hx] using Real.abs_sin_le_abs (x := x)
    have hpow1 : |Real.sin x| ^ n ≤ x ^ n := pow_le_pow_left₀ (abs_nonneg _) hsin n
    have hpow2 : x ^ n ≤ x ^ m := pow_le_pow_of_le_one hx.le hx1 hmn
    exact div_le_one_of_le₀ (hpow1.trans hpow2) (pow_nonneg hx.le m)
  · push Not at hx1
    have hpow1 : |Real.sin x| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)
    have hpow2 : (1 : ℝ) ≤ x ^ m := one_le_pow₀ hx1.le
    rw [div_le_one (pow_pos hx m)]
    exact hpow1.trans hpow2

private lemma integrableOn_sin_pow_div_pow_mul_exp {m n : ℕ} (hmn : m ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn
      (fun x : ℝ ↦ (((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m)) * Complex.exp (-(ε : ℂ) * (x : ℂ)))
      (Set.Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).mono' ?_ ?_
  · have hnum : Continuous fun x : ℝ ↦ (Real.sin x : ℂ) ^ n :=
      (Complex.continuous_ofReal.comp Real.continuous_sin).pow n
    have hden : Continuous fun x : ℝ ↦ (x : ℂ) ^ m := Complex.continuous_ofReal.pow m
    have hexp : Continuous fun x : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact ((ContinuousOn.div hnum.continuousOn hden.continuousOn
      (fun x hx ↦ pow_ne_zero m (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'))).mul
      hexp.continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(ε : ℂ) * (x : ℂ)).re = -ε * x := by simp
    rw [hre]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (norm_sin_pow_div_pow_le_one hmn hx)

/-- Base case $m = 1$ of Eq. `(11)`:
$$\int_0^\infty \frac{\sin^n x}{x} \mathrm{e}^{-\varepsilon x}\,\mathrm{d}x =
  -\frac{1}{(2i)^n} \sum_{l=0}^n (-1)^l \binom{n}{l} \ln[i(2l - n - i\varepsilon)]$$
for all $n \ge 1$ and $\varepsilon > 0$. -/
theorem dampedDirichletIntegral_one_eq_explicit_sum {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    dampedDirichletIntegral 1 n ε = dampedDirichletExplicitSum 1 n ε := by
  rw [dampedDirichletExplicitSum_eq_first_term le_rfl hn ε, dampedDirichletIntegral_apply]
  have hint_term (l : ℕ) :
      IntegrableOn
        (fun x : ℝ ↦
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((Complex.exp
              (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
              Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ)))
        (Set.Ioi (0 : ℝ)) volume := by
    have hz_re :
        0 < (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))).re := by
      have hrew :
          Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) =
            (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by
        calc
          Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))
            = -(Complex.I * Complex.I) * (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by ring
          _ = (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by
                rw [Complex.I_mul_I]
                ring
      rw [hrew]
      simpa using hε
    have hint_diff :
        IntegrableOn
          (fun x : ℝ ↦
            (Complex.exp
              (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
              Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ))
          (Set.Ioi (0 : ℝ)) volume := by
      let σ : ℝ := ε
      have hioc :
          IntegrableOn
            (fun x : ℝ ↦
              (Complex.exp
                (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
                Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ))
            (Set.Ioc (0 : ℝ) 1) volume := by
        let f : ℝ → ℂ := fun x ↦
          Complex.exp (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
            Complex.exp (-(ε : ℂ) * (x : ℂ))
        have hf_cont : Continuous f :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        have hf_diff : Differentiable ℝ f := fun x ↦
          ((Complex.differentiable_exp.comp
            ((Complex.ofRealCLM.differentiable.comp differentiable_id).const_mul _)).sub
            (Complex.differentiable_exp.comp
              ((Complex.ofRealCLM.differentiable.comp differentiable_id).const_mul
                _))).differentiableAt
        have hd : ContinuousOn (dslope f 0) univ :=
          (continuousOn_dslope (univ_mem)).mpr ⟨hf_cont.continuousOn, hf_diff 0⟩
        refine Integrable.congr
          (((hd.mono (Set.subset_univ _)).intervalIntegrable (a := 0) (b := 1)).1) ?_
        have hne : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), x ≠ 0 := ae_iff.mpr (by simp)
        filter_upwards [hne] with x hx
        simp [f, dslope_of_ne _ hx, slope_def_module, Complex.real_smul]
        ring
      have hioi :
          IntegrableOn
            (fun x : ℝ ↦
              (Complex.exp
                (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
                Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ))
            (Set.Ioi (1 : ℝ)) volume := by
        have hcont :
            Continuous fun x : ℝ ↦
              Complex.exp (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
                Complex.exp (-(ε : ℂ) * (x : ℂ)) :=
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).sub
            (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
        refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 1).const_mul 2).mono'
          ((ContinuousOn.div hcont.continuousOn Complex.continuous_ofReal.continuousOn
            (fun x hx ↦ Complex.ofReal_ne_zero.mpr
              (by linarith [mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi)
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx1 : 1 < x := hx
        have hx0 : 0 < x := by linarith
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
        have h1 :
            ‖Complex.exp
                (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ))‖ =
              Real.exp (-ε * x) := by
          rw [Complex.norm_exp]
          have hre :
              (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)).re =
                -ε * x := by
            have hrew :
                -Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ) =
                  -(ε : ℂ) * (x : ℂ) +
                    ((-(2 * (l : ℝ) - (n : ℝ)) * x : ℝ) : ℂ) * Complex.I := by
              calc
                -Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)
                  = (Complex.I * Complex.I) * (ε : ℂ) * (x : ℂ) -
                      Complex.I * (2 * (l : ℂ) - (n : ℂ)) * (x : ℂ) := by ring
                _ = -(ε : ℂ) * (x : ℂ) +
                      ((-(2 * (l : ℝ) - (n : ℝ)) * x : ℝ) : ℂ) * Complex.I := by
                      rw [Complex.I_mul_I]
                      push_cast
                      ring
            rw [hrew]
            simp
          rw [hre]
        have h2 : ‖Complex.exp (-(ε : ℂ) * (x : ℂ))‖ = Real.exp (-ε * x) := by
          rw [Complex.norm_exp]
          simp
        calc
          ‖Complex.exp
              (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
              Complex.exp (-(ε : ℂ) * (x : ℂ))‖ / x
            ≤ ‖Complex.exp
                (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
                Complex.exp (-(ε : ℂ) * (x : ℂ))‖ := div_le_self (norm_nonneg _) hx1.le
          _ ≤ ‖Complex.exp
                (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ))‖ +
              ‖Complex.exp (-(ε : ℂ) * (x : ℂ))‖ := norm_sub_le _ _
          _ = 2 * Real.exp (-ε * x) := by
                rw [h1, h2]
                ring
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact hioc.union hioi
    exact hint_diff.const_mul _
  have h_integrand :
      (fun x : ℝ ↦
        (((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ 1)) * Complex.exp (-(ε : ℂ) * (x : ℂ))) =
      fun x : ℝ ↦
        (1 / (2 * Complex.I) ^ n) *
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((Complex.exp
                (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
                Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ)) := by
    ext x
    rw [pow_one, div_mul_eq_mul_div, sin_pow_mul_exp_neg_eq_sum]
    have hsub_zero :
        (∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l * Complex.exp (-(ε : ℂ) * (x : ℂ))) = 0 := by
      rw [← Finset.sum_mul]
      have h0 :
          (∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l) = 0 := by
        simpa [mul_comm] using sum_neg_one_pow_choose_eq_zero hn
      rw [h0, zero_mul]
    have hsum_eq :
        (∑ l ∈ Finset.range (n + 1),
          (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l *
            Complex.exp
              (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ))) =
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            (Complex.exp
              (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
              Complex.exp (-(ε : ℂ) * (x : ℂ))) := by
      calc
        ∑ l ∈ Finset.range (n + 1),
            (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l *
              Complex.exp
                (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ))
          = (∑ l ∈ Finset.range (n + 1),
              (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l *
                Complex.exp
                  (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ))) -
            (∑ l ∈ Finset.range (n + 1),
              (Nat.choose n l : ℂ) * (-1 : ℂ) ^ l * Complex.exp (-(ε : ℂ) * (x : ℂ))) := by
              rw [hsub_zero, sub_zero]
        _ = ∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                (Complex.exp
                  (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
                  Complex.exp (-(ε : ℂ) * (x : ℂ))) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum_eq, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  have hsum_int :
      (∫ x in Set.Ioi (0 : ℝ),
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((Complex.exp
              (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
              Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ))) =
      ∑ l ∈ Finset.range (n + 1),
        ∫ x in Set.Ioi (0 : ℝ),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((Complex.exp
              (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
              Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ)) := by
    have hind (s : Finset ℕ) :
        (∫ x in Set.Ioi (0 : ℝ),
          ∑ l ∈ s,
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((Complex.exp
                (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
                Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ))) =
        ∑ l ∈ s,
          ∫ x in Set.Ioi (0 : ℝ),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((Complex.exp
                (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
                Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hs_int (s' : Finset ℕ) :
            IntegrableOn
              (fun x : ℝ ↦
                ∑ l ∈ s',
                  (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                    ((Complex.exp
                      (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
                      Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ)))
              (Set.Ioi (0 : ℝ)) volume := by
          induction s' using Finset.induction_on with
          | empty => simp
          | @insert b t hb iht =>
            simp only [Finset.sum_insert hb]
            exact (hint_term b).add iht
        rw [MeasureTheory.integral_add (hint_term a) (hs_int s), ih]
    exact hind _
  rw [h_integrand, MeasureTheory.integral_const_mul, hsum_int]
  have h_each (l : ℕ) :
      (∫ x in Set.Ioi (0 : ℝ),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
          ((Complex.exp
            (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
            Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ))) =
      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
        (Complex.log (ε : ℂ) -
          Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))) := by
    rw [MeasureTheory.integral_const_mul]
    congr 1
    have hre : 0 < (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))).re := by
      have hrew :
          Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) =
            (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by
        calc
          Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))
            = -(Complex.I * Complex.I) * (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by ring
          _ = (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by
                rw [Complex.I_mul_I]
                ring
      rw [hrew]
      simpa using hε
    have heq_f :
        (fun x : ℝ ↦
          (Complex.exp
            (-Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) * (x : ℂ)) -
            Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ)) =
        fun x : ℝ ↦
          (Complex.exp
            (-(Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) * (x : ℂ)) -
            Complex.exp (-(ε : ℂ) * (x : ℂ))) / (x : ℂ) := by
      ext x
      congr 3
      ring
    rw [heq_f]
    exact integral_Ioi_exp_sub_exp_div_x hre (by simpa using hε)
  simp_rw [h_each]
  have hlog_eps_zero :
      (∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * Complex.log (ε : ℂ)) = 0 := by
    rw [← Finset.sum_mul, sum_neg_one_pow_choose_eq_zero hn, zero_mul]
  have hsum_neg :
      (∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
          (Complex.log (ε : ℂ) -
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))))) =
      -(∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
          ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ 0 *
          Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))) := by
    calc
      ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            (Complex.log (ε : ℂ) -
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))))
        = (∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * Complex.log (ε : ℂ)) -
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = -(∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ 0 *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))) := by
            rw [hlog_eps_zero, zero_sub]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ by simp
  rw [hsum_neg]
  simp only [Nat.cast_one, Nat.sub_self, Nat.factorial_zero, mul_one]
  have hpref :
      (1 / (2 * Complex.I) ^ n) * (-1 : ℂ) =
        Complex.I ^ ((1 : ℤ) - (n : ℤ) + 1) / (2 : ℂ) ^ n := by
    have hexp : (1 : ℤ) - (n : ℤ) + 1 = 2 - (n : ℤ) := by ring
    rw [hexp, zpow_sub₀ Complex.I_ne_zero, zpow_two, Complex.I_mul_I, zpow_natCast, mul_pow]
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hI : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
    field_simp [h2, hI]
  calc
    (1 / (2 * Complex.I) ^ n) *
        -(∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ 0 *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))))
      = ((1 / (2 * Complex.I) ^ n) * (-1 : ℂ)) *
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ 0 *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) := by ring
    _ = (Complex.I ^ ((1 : ℤ) - (n : ℤ) + 1) / (2 : ℂ) ^ n) *
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ 0 *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) := by
          rw [hpref]

/-! ### 3. $\varepsilon$-Differentiation and Asymptotics at $\varepsilon \to +\infty$ -/

private lemma hasDerivAt_dampedDirichletIntegral {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (fun s : ℝ ↦ dampedDirichletIntegral m n s)
      (-dampedDirichletIntegral (m - 1) n ε) ε := by
  let σ : ℝ := ε / 2
  have hσ : 0 < σ := half_pos hε
  let F : ℝ → ℝ → ℂ := fun s x ↦
    (((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m)) * Complex.exp (-(s : ℂ) * (x : ℂ))
  let F' : ℝ → ℝ → ℂ := fun s x ↦
    -((((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ (m - 1))) * Complex.exp (-(s : ℂ) * (x : ℂ)))
  let bound : ℝ → ℝ := fun x ↦ Real.exp (-σ * x)
  have hbound_int : IntegrableOn bound (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0
  have hF_meas : ∀ᶠ s in 𝓝 ε, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Filter.Eventually.of_forall fun s ↦ by
      have hnum : Continuous fun x : ℝ ↦ (Real.sin x : ℂ) ^ n :=
        (Complex.continuous_ofReal.comp Real.continuous_sin).pow n
      have hden : Continuous fun x : ℝ ↦ (x : ℂ) ^ m := Complex.continuous_ofReal.pow m
      have hexp : Continuous fun x : ℝ ↦ Complex.exp (-(s : ℂ) * (x : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      exact ((ContinuousOn.div hnum.continuousOn hden.continuousOn
        (fun x hx ↦ pow_ne_zero m (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'))).mul
        hexp.continuousOn).aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' ε) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hnum : Continuous fun x : ℝ ↦ (Real.sin x : ℂ) ^ n :=
      (Complex.continuous_ofReal.comp Real.continuous_sin).pow n
    have hden : Continuous fun x : ℝ ↦ (x : ℂ) ^ (m - 1) := Complex.continuous_ofReal.pow (m - 1)
    have hexp : Continuous fun x : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact ((ContinuousOn.div hnum.continuousOn hden.continuousOn
      (fun x hx ↦ pow_ne_zero (m - 1) (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'))).mul
      hexp.continuousOn).neg.aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (F ε) (Set.Ioi (0 : ℝ)) volume :=
    integrableOn_sin_pow_div_pow_mul_exp hmn hε
  have hdom :
      ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ s ∈ Set.Ioo σ (ε + 1), ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s hs
    dsimp only [F', bound]
    rw [norm_neg, norm_mul, Complex.norm_exp]
    have hre : (-(s : ℂ) * (x : ℂ)).re = -s * x := by simp
    rw [hre]
    have h1 := norm_sin_pow_div_pow_le_one (m := m - 1) (n := n) (by omega) hx
    have h2 : Real.exp (-s * x) ≤ Real.exp (-σ * x) :=
      Real.exp_le_exp.mpr (by nlinarith [hs.1])
    nlinarith [Real.exp_pos (-s * x)]
  have hdiff :
      ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ∀ s ∈ Set.Ioo σ (ε + 1), HasDerivAt (fun u ↦ F u x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) s _
    dsimp only [F, F']
    have hlin : HasDerivAt (fun u : ℝ ↦ -(u : ℂ) * (x : ℂ)) (-(x : ℂ)) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.neg.mul_const (x : ℂ))
    have hexp := (Complex.hasDerivAt_exp (-(s : ℂ) * (x : ℂ))).comp s hlin
    refine (hexp.const_mul (((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m))).congr_deriv ?_
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hpow : (x : ℂ) ^ m = (x : ℂ) ^ (m - 1) * (x : ℂ) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow]
    field_simp [hx0]
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (by dsimp only [σ]; exact Ioo_mem_nhds (by linarith) (by linarith))
    hF_meas hF_int hF'_meas hdom hbound_int hdiff
  refine hd.2.congr_deriv ?_
  dsimp only [F']
  rw [dampedDirichletIntegral_apply, MeasureTheory.integral_neg]

private lemma hasDerivAt_dampedDirichletExplicitSum {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (fun s : ℝ ↦ dampedDirichletExplicitSum m n s)
      (-dampedDirichletExplicitSum (m - 1) n ε) ε := by
  have hm_eq : m - 1 = (m - 2) + 1 := by omega
  have h_sum_deriv :
      HasDerivAt
        (fun s : ℝ ↦
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (s : ℂ)) ^ (m - 1) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (s : ℂ))))
        (∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            (((m - 1 : ℕ) : ℂ) * Complex.I *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) +
              Complex.I * ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2)))
        ε := by
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    let u : ℝ → ℂ := fun s ↦ (n : ℂ) - 2 * (l : ℂ) + Complex.I * (s : ℂ)
    let w : ℝ → ℂ := fun s ↦ Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (s : ℂ))
    have hu_deriv : HasDerivAt u Complex.I ε := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I ε := by
        simpa using (hasDerivAt_id ε).ofReal_comp.const_mul Complex.I
      convert h1.const_add ((n : ℂ) - 2 * (l : ℂ)) using 1
    have hw_deriv : HasDerivAt w 1 ε := by
      have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (s : ℂ)))
          (Complex.I * (0 - Complex.I * 1)) ε := by
        refine (((hasDerivAt_const ε (2 * (l : ℂ) - (n : ℂ))).sub
          ((hasDerivAt_id ε).ofReal_comp.const_mul Complex.I))).const_mul Complex.I
      convert h1 using 1
      calc
        (1 : ℂ) = -(Complex.I * Complex.I) := by
              rw [Complex.I_mul_I]
              ring
        _ = Complex.I * (0 - Complex.I * 1) := by ring
    have hw_slit : w ε ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      have hrew : w ε = (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by
        dsimp only [w]
        calc
          Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))
            = -(Complex.I * Complex.I) * (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by ring
          _ = (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by
                rw [Complex.I_mul_I]
                ring
      rw [hrew]
      simpa using hε
    have hlog_deriv : HasDerivAt (fun s : ℝ ↦ Complex.log (w s)) ((w ε)⁻¹) ε := by
      convert (Complex.hasDerivAt_log hw_slit).comp ε hw_deriv using 1
      · rfl
      · ring
    have hpow_deriv :
        HasDerivAt (fun s : ℝ ↦ (u s) ^ (m - 1))
          (((m - 1 : ℕ) : ℂ) * (u ε) ^ (m - 2) * Complex.I) ε := by
      have hp := hu_deriv.pow (m - 1)
      have hm_sub : m - 1 - 1 = m - 2 := by omega
      rw [hm_sub] at hp
      exact hp
    have hmul_deriv := hpow_deriv.mul hlog_deriv
    have hcmul := hmul_deriv.const_mul ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ))
    have hcmul' :
        HasDerivAt
          (fun s : ℝ ↦
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * (u s) ^ (m - 1) * Complex.log (w s))
          ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            (((m - 1 : ℕ) : ℂ) * (u ε) ^ (m - 2) * Complex.I * Complex.log (w ε) +
              (u ε) ^ (m - 1) * (w ε)⁻¹)) ε := by
      convert hcmul using 1
      ext y
      simp only [Pi.mul_apply]
      ring
    refine hcmul'.congr_deriv ?_
    dsimp only [u, w]
    have hu_eq :
        (n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ) =
          Complex.I * (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) := by
      refine Eq.symm ?_
      calc
        Complex.I * (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))
          = (Complex.I * Complex.I) * (2 * (l : ℂ) - (n : ℂ)) -
              (Complex.I * Complex.I) * (Complex.I * (ε : ℂ)) := by ring
        _ = (n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ) := by
              rw [Complex.I_mul_I]
              ring
    have hw_ne : Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) ≠ 0 :=
      Complex.slitPlane_ne_zero hw_slit
    have hupow :
        ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) =
          ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2) *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) := by
      rw [hm_eq, pow_succ]
    have hcancel :
        ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) *
            (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))⁻¹ =
          Complex.I := by
      rw [hu_eq, mul_assoc, mul_inv_cancel₀ hw_ne, mul_one]
    rw [hupow, mul_assoc _ ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)), hcancel]
    ring
  have heq_fn :
      (fun s : ℝ ↦ dampedDirichletExplicitSum m n s) =
        fun s : ℝ ↦
          (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
            ∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (s : ℂ)) ^ (m - 1) *
                Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (s : ℂ))) := by
    ext s
    exact dampedDirichletExplicitSum_eq_first_term (by omega) hmn s
  rw [heq_fn]
  refine (h_sum_deriv.const_mul
    (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) /
      ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ)))).congr_deriv ?_
  rw [dampedDirichletExplicitSum_eq_first_term (by omega) (by omega) ε]
  have hpoly_zero :
      (∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
          (Complex.I * ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2))) = 0 := by
    have h1 :
        (∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            (Complex.I * ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2))) =
        Complex.I * ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h1, sum_neg_one_pow_choose_mul_add_pow_eq_zero (by omega : m - 2 < n), mul_zero]
  have hsplit :
      (∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
          (((m - 1 : ℕ) : ℂ) * Complex.I *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) +
            Complex.I * ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2))) =
      ((m - 1 : ℕ) : ℂ) * Complex.I *
        (∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))) +
      ∑ l ∈ Finset.range (n + 1),
        (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
          (Complex.I * ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 2)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsplit, hpoly_zero, add_zero]
  have hfac :
      ((m - 1).factorial : ℂ) = ((m - 1 : ℕ) : ℂ) * ((m - 2).factorial : ℂ) := by
    rw [hm_eq, Nat.factorial_succ, Nat.cast_mul]
  have hIpow :
      Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) * Complex.I =
        -(Complex.I ^ (((m - 1 : ℕ) : ℤ) - (n : ℤ) + 1)) := by
    have hexp1 : (m : ℤ) - (n : ℤ) + 1 = ((((m - 1 : ℕ) : ℤ) - (n : ℤ) + 1)) + 1 := by omega
    rw [hexp1, zpow_add₀ Complex.I_ne_zero, zpow_one, mul_assoc, Complex.I_mul_I]
    ring
  have hm1_ne : ((m - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm2_ne : ((m - 2).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hm11 : m - 1 - 1 = m - 2 := rfl
  rw [hfac, hm11]
  field_simp [hm1_ne, hm2_ne, h2_ne]
  rw [hIpow]
  ring

private lemma tendsto_dampedDirichletIntegral_atTop {m n : ℕ} (hmn : m ≤ n) :
    Tendsto (fun ε : ℝ ↦ dampedDirichletIntegral m n ε) atTop (𝓝 0) := by
  have h0 :
      (0 : ℂ) = ∫ x in Set.Ioi (0 : ℝ), (0 : ℂ) := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun x : ℝ ↦ Real.exp (-x))
    (Filter.Eventually.of_forall fun ε ↦ ?_)
    ?_
    ((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).congr_fun
      (fun x _ ↦ by simp) measurableSet_Ioi)
    ?_
  · have hnum : Continuous fun x : ℝ ↦ (Real.sin x : ℂ) ^ n :=
      (Complex.continuous_ofReal.comp Real.continuous_sin).pow n
    have hden : Continuous fun x : ℝ ↦ (x : ℂ) ^ m := Complex.continuous_ofReal.pow m
    have hexp : Continuous fun x : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact ((ContinuousOn.div hnum.continuousOn hden.continuousOn
      (fun x hx ↦ pow_ne_zero m (Complex.ofReal_ne_zero.mpr (mem_Ioi.mp hx).ne'))).mul
      hexp.continuousOn).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [norm_mul, Complex.norm_exp]
    have hre : (-(ε : ℂ) * (x : ℂ)).re = -ε * x := by simp
    rw [hre]
    have h1 := norm_sin_pow_div_pow_le_one hmn hx
    have h2 : Real.exp (-ε * x) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-ε * x)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    have hexp_lim :
        Tendsto (fun ε : ℝ ↦ Complex.exp (-(ε : ℂ) * (x : ℂ))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm :
          (fun ε : ℝ ↦ ‖Complex.exp (-(ε : ℂ) * (x : ℂ))‖) = fun ε : ℝ ↦ Real.exp (-x * ε) := by
        ext ε
        rw [Complex.norm_exp]
        have hre : (-(ε : ℂ) * (x : ℂ)).re = -x * ε := by
          simp [mul_comm]
        rw [hre]
      rw [hnorm]
      exact Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hx))
    simpa using hexp_lim.const_mul (((Real.sin x : ℂ) ^ n) / ((x : ℂ) ^ m))

private lemma norm_log_one_add_sub_taylor_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (N : ℕ) :
    ‖Complex.log (1 + z) - ∑ r ∈ Finset.range N, ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) * z ^ (r + 1)‖ ≤
      2 * ‖z‖ ^ (N + 1) := by
  let g : ℝ → ℂ := fun t ↦
    Complex.log (1 + (t : ℂ) * z) -
      ∑ r ∈ Finset.range N, ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) * ((t : ℂ) * z) ^ (r + 1)
  let g' : ℝ → ℂ := fun t ↦
    z * (-((t : ℂ) * z)) ^ N / (1 + (t : ℂ) * z)
  have hg_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hnorm_tz : ‖(t : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg z]
    have h1tz_re : 1 / 2 ≤ (1 + (t : ℂ) * z).re := by
      have hre : (1 + (t : ℂ) * z).re = 1 + ((t : ℂ) * z).re := by simp
      rw [hre]
      linarith [neg_abs_le ((t : ℂ) * z).re, Complex.abs_re_le_norm ((t : ℂ) * z)]
    have h1tz_slit : 1 + (t : ℂ) * z ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have h1tz_ne : 1 + (t : ℂ) * z ≠ 0 := Complex.slitPlane_ne_zero h1tz_slit
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + (s : ℂ) * z) z t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.mul_const z).const_add (1 : ℂ)
    have hlog :
        HasDerivAt (fun s : ℝ ↦ Complex.log (1 + (s : ℂ) * z)) (z / (1 + (t : ℂ) * z)) t := by
      refine ((Complex.hasDerivAt_log h1tz_slit).comp t hlin).congr_deriv ?_
      ring
    have hsum :
        HasDerivAt
          (fun s : ℝ ↦
            ∑ r ∈ Finset.range N, ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) * ((s : ℂ) * z) ^ (r + 1))
          (∑ r ∈ Finset.range N, (-1 : ℂ) ^ r * z * ((t : ℂ) * z) ^ r) t := by
      refine HasDerivAt.fun_sum fun r _ ↦ ?_
      have hl : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * z) z t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
      have hp := (hl.pow (r + 1)).const_mul ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ))
      convert hp using 1
      have hr1 : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      simp only [Nat.add_sub_cancel]
      field_simp [hr1]
    refine (hlog.sub hsum).congr_deriv ?_
    dsimp only [g']
    have hgeom :
        (1 + (t : ℂ) * z) *
            ∑ r ∈ Finset.range N, (-1 : ℂ) ^ r * z * ((t : ℂ) * z) ^ r =
          z - z * (-((t : ℂ) * z)) ^ N := by
      have hfactor :
          (∑ r ∈ Finset.range N, (-1 : ℂ) ^ r * z * ((t : ℂ) * z) ^ r) =
            z * ∑ r ∈ Finset.range N, (-((t : ℂ) * z)) ^ r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [neg_eq_neg_one_mul, mul_pow]
        ring
      have h1sub : 1 + (t : ℂ) * z = 1 - (-((t : ℂ) * z)) := by ring
      rw [hfactor, h1sub]
      calc
        (1 - (-((t : ℂ) * z))) * (z * ∑ r ∈ Finset.range N, (-((t : ℂ) * z)) ^ r)
          = z * ((1 - (-((t : ℂ) * z))) * ∑ r ∈ Finset.range N, (-((t : ℂ) * z)) ^ r) := by ring
        _ = z * (1 - (-((t : ℂ) * z)) ^ N) := by
              rw [mul_comm (1 - (-((t : ℂ) * z))), geom_sum_mul_neg]
        _ = z - z * (-((t : ℂ) * z)) ^ N := by ring
    rw [eq_div_iff h1tz_ne, sub_mul, div_mul_cancel₀ _ h1tz_ne, mul_comm _ (1 + (t : ℂ) * z),
      hgeom]
    ring
  have hint_g' : IntervalIntegrable g' volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hnorm_tz : ‖(t : ℂ) * z‖ ≤ 1 / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      nlinarith [ht.2, norm_nonneg z]
    have h1tz_re : 1 / 2 ≤ (1 + (t : ℂ) * z).re := by
      have hre : (1 + (t : ℂ) * z).re = 1 + ((t : ℂ) * z).re := by simp
      rw [hre]
      linarith [neg_abs_le ((t : ℂ) * z).re, Complex.abs_re_le_norm ((t : ℂ) * z)]
    have h1tz_ne : 1 + (t : ℂ) * z ≠ 0 := fun h ↦ by
      simp [h] at h1tz_re
      linarith
    have hnum_cont : Continuous fun s : ℝ ↦ z * (-((s : ℂ) * z)) ^ N :=
      continuous_const.mul ((Complex.continuous_ofReal.mul continuous_const).neg.pow N)
    have hden_cont : Continuous fun s : ℝ ↦ 1 + (s : ℂ) * z :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hnum_cont.continuousAt.div hden_cont.continuousAt h1tz_ne).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_g'
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 :
      g 1 =
        Complex.log (1 + z) -
          ∑ r ∈ Finset.range N, ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) * z ^ (r + 1) := by
    simp [g]
  rw [← hg1, show g 1 = g 1 - g 0 by rw [hg0, sub_zero], ← hftc]
  have hbound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * ‖z‖ ^ (N + 1) := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    dsimp only [g']
    have hnorm_tz : ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      exact mul_le_of_le_one_left (norm_nonneg z) ht.2
    have h1tz_ge : 1 / 2 ≤ ‖1 + (t : ℂ) * z‖ := by
      have hre : 1 / 2 ≤ (1 + (t : ℂ) * z).re := by
        have hre' : (1 + (t : ℂ) * z).re = 1 + ((t : ℂ) * z).re := by simp
        rw [hre']
        linarith [neg_abs_le ((t : ℂ) * z).re, Complex.abs_re_le_norm ((t : ℂ) * z)]
      exact hre.trans (Complex.re_le_norm _)
    rw [norm_div, norm_mul, norm_pow, norm_neg, div_le_iff₀ (by linarith)]
    calc
      ‖z‖ * ‖(t : ℂ) * z‖ ^ N
        ≤ ‖z‖ * ‖z‖ ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_tz N) (norm_nonneg z)
      _ = ‖z‖ ^ (N + 1) := by rw [pow_succ']
      _ = 2 * ‖z‖ ^ (N + 1) * (1 / 2) := by ring
      _ ≤ 2 * ‖z‖ ^ (N + 1) * ‖1 + (t : ℂ) * z‖ :=
            mul_le_mul_of_nonneg_left h1tz_ge (by positivity)
  calc
    ‖∫ t in (0 : ℝ)..(1 : ℝ), g' t‖
      ≤ (2 * ‖z‖ ^ (N + 1)) * |(1 : ℝ) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = 2 * ‖z‖ ^ (N + 1) := by norm_num

private lemma tendsto_dampedDirichletExplicitSum_atTop {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    Tendsto (fun ε : ℝ ↦ dampedDirichletExplicitSum m n ε) atTop (𝓝 0) := by
  have heq_fn :
      (fun ε : ℝ ↦ dampedDirichletExplicitSum m n ε) =
        fun ε : ℝ ↦
          (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
            ∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
                Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) := by
    ext ε
    exact dampedDirichletExplicitSum_eq_first_term hm hmn ε
  rw [heq_fn]
  suffices hsum_lim :
      Tendsto
        (fun ε : ℝ ↦
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))))
        atTop (𝓝 0) by
    simpa using hsum_lim.const_mul
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C : ℝ :=
    ∑ j ∈ Finset.range m,
      (Nat.choose (m - 1) j : ℝ) * ((2 : ℝ) ^ n * (2 * (n : ℝ) ^ n))
  have hbound_ev :
      ∀ᶠ ε : ℝ in atTop,
        ‖∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))‖ ≤
          C * ε⁻¹ := by
    filter_upwards [eventually_gt_atTop (2 * (n : ℝ) + 1)] with ε hε
    have hε_pos : 0 < ε := by
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hε_ge1 : 1 ≤ ε := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    have hε_inv_le1 : ε⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hε_ge1
    have hlog_split (l : ℕ) :
        Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) =
          (Real.log ε : ℂ) +
            Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) := by
      have harg :
          Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) =
            (ε : ℂ) * (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) := by
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
        calc
          Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))
            = -(Complex.I * Complex.I) * (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by ring
          _ = (ε : ℂ) + Complex.I * (2 * (l : ℂ) - (n : ℂ)) := by
                rw [Complex.I_mul_I]
                ring
          _ = (ε : ℂ) * (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) := by
                field_simp [hεc]
      rw [harg, Complex.log_ofReal_mul hε_pos]
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hlog_eps_term :
        (∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) * (Real.log ε : ℂ)) = 0 := by
      rw [← Finset.sum_mul, sum_neg_one_pow_choose_mul_add_pow_eq_zero (by omega : m - 1 < n),
        zero_mul]
    have hdecomp_j :
        (∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))) =
        ∑ j ∈ Finset.range m,
          (Nat.choose (m - 1) j : ℂ) * (Complex.I * (ε : ℂ)) ^ (m - 1 - j) *
            ∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
                Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) := by
      have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
      calc
        ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))
          = ∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
                Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) := by
              rw [← sub_eq_zero]
              calc
                (∑ l ∈ Finset.range (n + 1),
                    (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                      ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
                      Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))) -
                  (∑ l ∈ Finset.range (n + 1),
                    (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                      ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
                      Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))))
                  = ∑ l ∈ Finset.range (n + 1),
                      (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                        ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
                        (Real.log ε : ℂ) := by
                      rw [← Finset.sum_sub_distrib]
                      refine Finset.sum_congr rfl fun l _ ↦ ?_
                      rw [hlog_split l]
                      ring
                _ = 0 := hlog_eps_term
        _ = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range m,
              ((Nat.choose (m - 1) j : ℂ) * (Complex.I * (ε : ℂ)) ^ (m - 1 - j)) *
                ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
                  Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ)))) := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [add_pow, hm1, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j ∈ Finset.range m,
              (Nat.choose (m - 1) j : ℂ) * (Complex.I * (ε : ℂ)) ^ (m - 1 - j) *
                ∑ l ∈ Finset.range (n + 1),
                  (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
                    Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    rw [hdecomp_j]
    refine (norm_sum_le _ _).trans ?_
    dsimp only [C]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjm : j < m := Finset.mem_range.mp hj
    have hjn : j < n := lt_of_lt_of_le hjm hmn
    let N : ℕ := n - j - 1
    have hN : N + 1 = n - j := by omega
    have hpoly_zero :
        (∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
            ∑ r ∈ Finset.range N,
              ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                (Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1)) = 0 := by
      calc
        ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
              ∑ r ∈ Finset.range N,
                ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                  (Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1)
          = ∑ r ∈ Finset.range N,
              (((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                (-Complex.I / (ε : ℂ)) ^ (r + 1)) *
                ∑ l ∈ Finset.range (n + 1),
                  (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                    ((n : ℂ) - 2 * (l : ℂ)) ^ (j + r + 1) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
              have harg_r :
                  Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ)) =
                    (-Complex.I / (ε : ℂ)) * ((n : ℂ) - 2 * (l : ℂ)) := by ring
              rw [harg_r, mul_pow, show j + r + 1 = j + (r + 1) by omega, pow_add _ j (r + 1)]
              ring
        _ = 0 := by
              refine Finset.sum_eq_zero fun r hr ↦ ?_
              have hrN : r < N := Finset.mem_range.mp hr
              have hzero :=
                sum_neg_one_pow_choose_mul_sub_two_mul_pow_eq_zero (m := j + r + 2) (n := n)
                  (by omega) (by omega)
              have hsub : j + r + 2 - 1 = j + r + 1 := by omega
              rw [hsub] at hzero
              rw [hzero, mul_zero]
    have hinner_eq :
        (∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
            Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ)))) =
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
            (Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) -
              ∑ r ∈ Finset.range N,
                ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                  (Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1)) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      have hrew :
          (∑ x ∈ Finset.range (n + 1),
            ((-1 : ℂ) ^ x * (Nat.choose n x : ℂ) * ((n : ℂ) - 2 * (x : ℂ)) ^ j *
                Complex.log (1 + Complex.I * ((2 * (x : ℂ) - (n : ℂ)) / (ε : ℂ))) -
              (-1 : ℂ) ^ x * (Nat.choose n x : ℂ) * ((n : ℂ) - 2 * (x : ℂ)) ^ j *
                (Complex.log (1 + Complex.I * ((2 * (x : ℂ) - (n : ℂ)) / (ε : ℂ))) -
                  ∑ r ∈ Finset.range N,
                    ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                      (Complex.I * ((2 * (x : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1)))) =
          ∑ x ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ x * (Nat.choose n x : ℂ) * ((n : ℂ) - 2 * (x : ℂ)) ^ j *
              ∑ r ∈ Finset.range N,
                ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                  (Complex.I * ((2 * (x : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1) := by
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hrew, hpoly_zero]
    rw [hinner_eq, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
    have hinner_le :
        ‖∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
            (Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) -
              ∑ r ∈ Finset.range N,
                ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                  (Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1))‖ ≤
          (2 : ℝ) ^ n * (2 * (n : ℝ) ^ n * ε⁻¹ ^ (n - j)) := by
      have hterm_le (l : ℕ) (hl : l ∈ Finset.range (n + 1)) :
          ‖(-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
            (Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) -
              ∑ r ∈ Finset.range N,
                ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                  (Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1))‖ ≤
            (Nat.choose n l : ℝ) * (2 * (n : ℝ) ^ n * ε⁻¹ ^ (n - j)) := by
        have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        have habs_sub : |2 * (l : ℝ) - (n : ℝ)| ≤ (n : ℝ) := by
          rw [abs_le]
          constructor <;> linarith [show (l : ℝ) ≤ (n : ℝ) by exact_mod_cast hln,
            show (0 : ℝ) ≤ (l : ℝ) by positivity]
        have hz_norm :
            ‖Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))‖ =
              |2 * (l : ℝ) - (n : ℝ)| * ε⁻¹ := by
          have hnum_norm : ‖2 * (l : ℂ) - (n : ℂ)‖ = |2 * (l : ℝ) - (n : ℝ)| := by
            have heq : 2 * (l : ℂ) - (n : ℂ) = ((2 * (l : ℝ) - (n : ℝ) : ℝ) : ℂ) := by
              push_cast
              ring
            rw [heq, Complex.norm_real, Real.norm_eq_abs]
          rw [norm_mul, Complex.norm_I, one_mul, norm_div, hnum_norm, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos hε_pos, div_eq_mul_inv]
        have hz_half : ‖Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))‖ ≤ 1 / 2 := by
          rw [hz_norm, ← div_eq_mul_inv, div_le_iff₀ hε_pos]
          linarith
        have htay := norm_log_one_add_sub_taylor_le hz_half N
        rw [hN, hz_norm] at htay
        have hsub_norm : ‖(n : ℂ) - 2 * (l : ℂ)‖ = |2 * (l : ℝ) - (n : ℝ)| := by
          have heq : (n : ℂ) - 2 * (l : ℂ) = (((n : ℝ) - 2 * (l : ℝ) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast, hsub_norm]
        have hpow_le :
            |2 * (l : ℝ) - (n : ℝ)| ^ j * (|2 * (l : ℝ) - (n : ℝ)| * ε⁻¹) ^ (n - j) ≤
              (n : ℝ) ^ n * ε⁻¹ ^ (n - j) := by
          rw [mul_pow, ← mul_assoc, ← pow_add, show j + (n - j) = n by omega]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (abs_nonneg _) habs_sub n) (pow_nonneg (inv_nonneg.mpr hε_pos.le) _)
        calc
          (Nat.choose n l : ℝ) * |2 * (l : ℝ) - (n : ℝ)| ^ j *
              ‖Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) -
                ∑ r ∈ Finset.range N,
                  ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                    (Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1)‖
            ≤ (Nat.choose n l : ℝ) * |2 * (l : ℝ) - (n : ℝ)| ^ j *
                (2 * (|2 * (l : ℝ) - (n : ℝ)| * ε⁻¹) ^ (n - j)) :=
                mul_le_mul_of_nonneg_left htay (by positivity)
          _ = (Nat.choose n l : ℝ) *
                (2 * (|2 * (l : ℝ) - (n : ℝ)| ^ j *
                  (|2 * (l : ℝ) - (n : ℝ)| * ε⁻¹) ^ (n - j))) := by ring
          _ ≤ (Nat.choose n l : ℝ) * (2 * ((n : ℝ) ^ n * ε⁻¹ ^ (n - j))) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (Nat.choose n l : ℝ) * (2 * (n : ℝ) ^ n * ε⁻¹ ^ (n - j)) := by ring
      have hchoose_sum :
          (∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℝ)) = (2 : ℝ) ^ n := by
        exact_mod_cast Nat.sum_range_choose n
      calc
        ‖∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
              (Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) -
                ∑ r ∈ Finset.range N,
                  ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                    (Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1))‖
          ≤ ∑ l ∈ Finset.range (n + 1),
              (Nat.choose n l : ℝ) * (2 * (n : ℝ) ^ n * ε⁻¹ ^ (n - j)) :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_le)
        _ = (2 : ℝ) ^ n * (2 * (n : ℝ) ^ n * ε⁻¹ ^ (n - j)) := by
              rw [← Finset.sum_mul, hchoose_sum]
    have hε_pow_le : ε ^ (m - 1 - j) * ε⁻¹ ^ (n - j) ≤ ε⁻¹ := by
      have hpow_eq : ε ^ (m - 1 - j) * ε⁻¹ ^ (n - j) = ε⁻¹ ^ (n - m + 1) := by
        have hsub : n - j = (m - 1 - j) + (n - m + 1) := by omega
        rw [hsub, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hε_pos.ne', one_pow, one_mul]
      rw [hpow_eq]
      exact pow_le_of_le_one (inv_nonneg.mpr hε_pos.le) hε_inv_le1 (by omega)
    calc
      (Nat.choose (m - 1) j : ℝ) * ε ^ (m - 1 - j) *
          ‖∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ j *
              (Complex.log (1 + Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) -
                ∑ r ∈ Finset.range N,
                  ((-1 : ℂ) ^ r / ((r + 1 : ℕ) : ℂ)) *
                    (Complex.I * ((2 * (l : ℂ) - (n : ℂ)) / (ε : ℂ))) ^ (r + 1))‖
        ≤ (Nat.choose (m - 1) j : ℝ) * ε ^ (m - 1 - j) *
            ((2 : ℝ) ^ n * (2 * (n : ℝ) ^ n * ε⁻¹ ^ (n - j))) :=
            mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = (Nat.choose (m - 1) j : ℝ) * ((2 : ℝ) ^ n * (2 * (n : ℝ) ^ n)) *
            (ε ^ (m - 1 - j) * ε⁻¹ ^ (n - j)) := by ring
      _ ≤ (Nat.choose (m - 1) j : ℝ) * ((2 : ℝ) ^ n * (2 * (n : ℝ) ^ n)) * ε⁻¹ :=
            mul_le_mul_of_nonneg_left hε_pow_le (by positivity)
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ C * ε⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev

private lemma eq_zero_of_hasDerivAt_zero_of_tendsto_atTop {F : ℝ → ℂ}
    (hderiv : ∀ s : ℝ, 0 < s → HasDerivAt F 0 s) (hlim : Tendsto F atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : F ε = 0 := by
  have heq_const : ∀ᶠ R : ℝ in atTop, F R = F ε := by
    filter_upwards [eventually_gt_atTop ε] with R hR
    have hd : ∀ s ∈ Set.uIcc ε R, HasDerivAt F 0 s := by
      intro s hs
      rw [Set.uIcc_of_le hR.le] at hs
      exact hderiv s (by linarith [hs.1])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_const)
    simp only [intervalIntegral.integral_zero] at hftc
    linear_combination -hftc
  have hconst : Tendsto (fun _ : ℝ ↦ F ε) atTop (𝓝 (F ε)) := tendsto_const_nhds
  have hlim' : Tendsto F atTop (𝓝 (F ε)) :=
    hconst.congr' (heq_const.mono fun _ h ↦ h.symm)
  exact tendsto_nhds_unique hlim' hlim

/-- **Equations `(10)`–`(11)` (`\label{formula_6}`, line 222)**:
for all $1 \le m \le n$ and $\varepsilon > 0$,
$$\int_0^\infty \frac{\sin^n x}{x^m} \mathrm{e}^{-\varepsilon x}\,\mathrm{d}x =
  \frac{i^{m-n+1}}{2^n (m-1)!}\sum_{l=0}^n (-1)^l \binom{n}{l} (n - 2l + i\varepsilon)^{m-1}
  \ln[i(2l - n - i\varepsilon)] +
  (C - \gamma)\frac{i^{m-1-n}}{2^n (m-1)!}\sum_{l=0}^n (-1)^l \binom{n}{l}
  (n - 2l + i\varepsilon)^{m-1}.$$ -/
theorem dampedDirichletIntegral_eq_explicit_sum {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    dampedDirichletIntegral m n ε = dampedDirichletExplicitSum m n ε := by
  induction m generalizing ε with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · exact dampedDirichletIntegral_one_eq_explicit_sum hmn hε
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      let F : ℝ → ℂ := fun s ↦
        dampedDirichletIntegral (k + 1) n s - dampedDirichletExplicitSum (k + 1) n s
      refine eq_of_sub_eq_zero (eq_zero_of_hasDerivAt_zero_of_tendsto_atTop (F := F) ?_ ?_ hε)
      · intro s hs
        have hd1 := hasDerivAt_dampedDirichletIntegral (m := k + 1) (n := n) (by omega) hmn hs
        have hd2 := hasDerivAt_dampedDirichletExplicitSum (m := k + 1) (n := n) (by omega) hmn hs
        have hsub_eq :
            -dampedDirichletIntegral k n s - -dampedDirichletExplicitSum k n s = 0 := by
          rw [ih hk1 (by omega) hs]
          ring
        convert hd1.sub hd2 using 1
        exact hsub_eq.symm
      · have h1 := tendsto_dampedDirichletIntegral_atTop (m := k + 1) (n := n) hmn
        have h2 := tendsto_dampedDirichletExplicitSum_atTop (m := k + 1) (n := n) (by omega) hmn
        simpa using h1.sub h2

/-- **Equation `(10)`** (`arXiv:2110.00638`, Section 2, line 214):
for all $1 \le m \le n$ and $\varepsilon > 0$,
$$\int_0^\infty \frac{\sin^n x}{x^m} \mathrm{e}^{-\varepsilon x}\,\mathrm{d}x =
  \frac{1}{(2i)^n} \sum_{l=0}^n \binom{n}{l} (-1)^l
    \mathscr{F}\left[\frac{\Theta(x)}{x^m}\right]_{k = 2l - n - i\varepsilon},$$
where $\mathscr{F}[\Theta(x)/x^m]_z = \mathrm{fourierHeavisideDivPowRep}\; m\; z$ is the
regular-distribution Fourier transform density from Corollary 2.1 and
Eq. `(6)`. -/
theorem dampedDirichletIntegral_eq_fourierRep_sum {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    dampedDirichletIntegral m n ε =
      (1 / (2 * Complex.I) ^ n) *
        ∑ l ∈ Finset.range (n + 1),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            fourierHeavisideDivPowRep m (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) := by
  rw [dampedDirichletIntegral_eq_explicit_sum hm hmn hε,
    dampedDirichletExplicitSum_eq_fourierRep_sum hm ε]

/-- Limit as $\varepsilon \to 0^+$ of `dampedDirichletExplicitSum m n ε` for $n \ge m \ge 2$
(`arXiv:2110.00638`, line 234). -/
theorem tendsto_dampedDirichletExplicitSum_nhdsGT_zero {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    Tendsto (fun ε : ℝ ↦ dampedDirichletExplicitSum m n ε)
      (𝓝[>] (0 : ℝ)) (𝓝 (dirichletClosedForm m n)) := by
  have heq_fn :
      (fun ε : ℝ ↦ dampedDirichletExplicitSum m n ε) =
        fun ε : ℝ ↦
          (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ))) *
            ∑ l ∈ Finset.range (n + 1),
              (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
                ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
                Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))) := by
    ext ε
    exact dampedDirichletExplicitSum_eq_first_term (by omega) hmn ε
  rw [heq_fn, dirichletClosedForm_of_two_le hm]
  suffices hsum_lim :
      Tendsto
        (fun ε : ℝ ↦
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ l ∈ (Finset.range (n + 1)).filter (fun l ↦ 2 * l ≠ n),
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ))))) by
    simpa using hsum_lim.const_mul
      (Complex.I ^ ((m : ℤ) - (n : ℤ) + 1) / ((2 : ℂ) ^ n * ((m - 1).factorial : ℂ)))
  have h_each (l : ℕ) :
      Tendsto
        (fun ε : ℝ ↦
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
            ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))))
        (𝓝[>] (0 : ℝ))
        (𝓝 (if 2 * l ≠ n then
          (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
            Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ)))
          else 0)) := by
    by_cases hne : 2 * l ≠ n
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hne h]
      have harg_lim :
          Tendsto (fun ε : ℝ ↦ Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)))
            (𝓝[>] (0 : ℝ)) (𝓝 (Complex.I * (2 * (l : ℂ) - (n : ℂ)))) := by
        have hc :
            Continuous fun ε : ℝ ↦ Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ)) :=
          continuous_const.mul
            (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hslit : Complex.I * (2 * (l : ℂ) - (n : ℂ)) ∈ Complex.slitPlane := by
        refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
        have hcast :
            Complex.I * (2 * (l : ℂ) - (n : ℂ)) =
              Complex.I * ((2 * (l : ℝ) - (n : ℝ) : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hcast]
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, one_mul, zero_add]
        intro hzero
        apply hne
        exact_mod_cast sub_eq_zero.mp hzero
      have hlog_lim := (Complex.hasDerivAt_log hslit).continuousAt.tendsto.comp harg_lim
      have hpow_lim :
          Tendsto (fun ε : ℝ ↦ ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1))
            (𝓝[>] (0 : ℝ)) (𝓝 (((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1))) := by
        have hc :
            Continuous fun ε : ℝ ↦ ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) :=
          (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).pow (m - 1)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa [mul_assoc] using
        (hpow_lim.mul hlog_lim).const_mul ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      push Not at hne
      have hsub0 : (n : ℂ) - 2 * (l : ℂ) = 0 := by
        have : (n : ℂ) = 2 * (l : ℂ) := by exact_mod_cast hne.symm
        rw [this, sub_self]
      have hsub0' : 2 * (l : ℂ) - (n : ℂ) = 0 := by
        have : (n : ℂ) = 2 * (l : ℂ) := by exact_mod_cast hne.symm
        rw [this, sub_self]
      have hlim0 :
          Tendsto (fun x : ℝ ↦ (x : ℂ) ^ (m - 1) * Complex.log (x : ℂ))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 := tendsto_pow_mul_log_I_mul_zero_nhdsGT hm
        have h2 :
            Tendsto (fun x : ℝ ↦ (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (m - 1))
              (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc :
              Continuous fun x : ℝ ↦ (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * (x : ℂ) ^ (m - 1) :=
            continuous_const.mul (Complex.continuous_ofReal.pow (m - 1))
          have h0 :
              (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) * ((0 : ℝ) : ℂ) ^ (m - 1) = 0 := by
            simp [zero_pow (by omega : m - 1 ≠ 0)]
          have h2' := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          rw [h0] at h2'
          exact h2'
        rw [← sub_self (0 : ℂ)]
        refine (h1.sub h2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        rw [complex_log_I_mul_real hx.ne', abs_of_pos hx, Real.sign_of_pos hx,
          Complex.ofReal_log hx.le]
        simp only [Complex.ofReal_one, mul_one]
        ring
      have hconst_lim := hlim0.const_mul
        ((-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * Complex.I ^ (m - 1))
      rw [mul_zero] at hconst_lim
      refine hconst_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε _
      conv_rhs =>
        rw [hsub0, hsub0', zero_add, zero_sub, mul_neg, ← mul_assoc Complex.I Complex.I,
          Complex.I_mul_I, neg_one_mul, neg_neg, mul_pow]
      ring
  have hsum :
      Tendsto
        (fun ε : ℝ ↦
          ∑ l ∈ Finset.range (n + 1),
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) *
              ((n : ℂ) - 2 * (l : ℂ) + Complex.I * (ε : ℂ)) ^ (m - 1) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ) - Complex.I * (ε : ℂ))))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ l ∈ Finset.range (n + 1),
          if 2 * l ≠ n then
            (-1 : ℂ) ^ l * (Nat.choose n l : ℂ) * ((n : ℂ) - 2 * (l : ℂ)) ^ (m - 1) *
              Complex.log (Complex.I * (2 * (l : ℂ) - (n : ℂ)))
          else 0)) := by
    induction Finset.range (n + 1) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h_each a).add ih
  rw [← Finset.sum_filter] at hsum
  exact hsum

end Papers.arxiv_2110_00638
