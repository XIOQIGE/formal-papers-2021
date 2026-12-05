module

public import Papers.arxiv_2112_13932.Witnesses

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Summers, Maryam Kamgarpour,
   "Distributionally Robust Bootstrap Optimization", arXiv:2112.13932,
   https://arxiv.org/abs/2112.13932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Case 2 Disproofs of Tail and Wasserstein Concentration Bounds

Constructs explicit Assumption 1 witnesses disproving the printed concentration inequalities in
the Appendix of:

* Tyler Summers, Maryam Kamgarpour, *Distributionally Robust Bootstrap Optimization*,
  `arXiv:2112.13932v1` (2021).

All disproofs hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
every standing (`AlphaSubExpNoiseAssumption`) and local hypothesis satisfied.

## Main results

- `refute_convexconc`: refutes the printed convex $\alpha$-subexponential concentration inequality
  `\label{convexconc}` (lines 636–641, citing Proposition 1.2 of Sambale 2020) for $\alpha = 4 > 2$
  using i.i.d. Rademacher variables and $f(x) = n^{-1/2} \sum_{i=1}^n x_i$.
- `refute_prop_conc1`: refutes Proposition 1 (`\label{prop:conc1}`, lines 743–749) using $p = 1$,
  $X_n = \mathbf{1}_n$ ($n \ge 9$), and i.i.d. Rademacher residuals ($\alpha = 4, \sigma = 1$).
- `refute_thm_wassconc2_sq`: refutes equation (24) of Theorem 6 (`\label{thm:wassconc2}`,
  lines 706–710) using $n = 1$, symmetric discrete Weibull-4 residuals ($\alpha = 4$), and
  $t = m \to \infty$.
- `refute_thm_wassconc2_linear`: refutes equation (25) of Theorem 6 (`\label{thm:wassconc2}`,
  lines 711–715) using i.i.d. Rademacher residuals, $n = 2k^2$, and $t = 1/k \le 1$.
- `refute_thm_wassconc1`: refutes Theorem 5 (`\label{thm:wassconc1}`, lines 661–667) using $n = 3$,
  $p = 1$, $X = [1, 0, 0]^T$, symmetric discrete Weibull-4 residuals ($\alpha = 4$), and
  $t = k \to \infty$.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_13932

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped ENNReal NNReal Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### Elementary Exponential-vs-Polynomial Separation Helpers -/

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, g i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) {g : ι → Ω → ℝ}
    (hg : ∀ i ∈ s, Integrable (g i) P) :
    ∫ ω, (∑ i ∈ s, g i ω) ∂P = ∑ i ∈ s, ∫ ω, g i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    have hint_s : Integrable (fun ω ↦ ∑ j ∈ s, g j ω) P :=
      integrable_finset_sum_aux s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [integral_add (hg i (Finset.mem_insert_self i s)) hint_s,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

private lemma two_pow_le_exp_nat (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := (lt_trans (by norm_num) Real.exp_one_gt_d9).le
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ zero_le_two h2e n
    _ = Real.exp ((n : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 n).symm
    _ = Real.exp n := by rw [mul_one]

private lemma exists_nat_two_mul_exp_neg_sq_lt_half_pow (n₀ : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ n : ℕ, n₀ ≤ n ∧ 1 ≤ n ∧ 2 * Real.exp (-(A * (n : ℝ) ^ 2)) < (1 / 2 : ℝ) ^ n := by
  let n : ℕ := max n₀ (Nat.ceil (2 / A) + 2)
  have hn0 : n₀ ≤ n := le_max_left _ _
  have hn2 : 2 ≤ n := le_trans (by omega) (le_max_right _ _)
  have hn1 : 1 ≤ n := by omega
  have hAn : 2 ≤ A * (n : ℝ) := by
    have hceil : 2 / A ≤ (n : ℝ) :=
      (Nat.le_ceil (2 / A)).trans (by exact_mod_cast le_trans (by omega) (le_max_right _ _))
    exact mul_comm A (n : ℝ) ▸ (div_le_iff₀ hA).mp hceil
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hdiff : (2 : ℝ) ≤ A * (n : ℝ) ^ 2 - (n : ℝ) := by
    have h1 : (n : ℝ) * (A * (n : ℝ) - 1) ≥ 2 * (2 - 1) := by nlinarith
    linarith
  have hexp : (2 : ℝ) < Real.exp (A * (n : ℝ) ^ 2 - (n : ℝ)) := by
    have h23 : (2 : ℝ) < 1 + 2 := by norm_num
    have h3 : 1 + (2 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    exact h23.trans_le (h3.trans (Real.exp_le_exp.mpr hdiff))
  have h2pow : (2 : ℝ) ^ n ≤ Real.exp n := two_pow_le_exp_nat n
  have hineq : 2 * Real.exp (-(A * (n : ℝ) ^ 2)) < (1 / 2 : ℝ) ^ n := by
    rw [Real.exp_sub] at hexp
    have hmul : 2 * Real.exp n < Real.exp (A * (n : ℝ) ^ 2) :=
      (lt_div_iff₀ (Real.exp_pos _)).mp hexp
    rw [one_div, inv_pow, Real.exp_neg]
    calc 2 * (Real.exp (A * (n : ℝ) ^ 2))⁻¹
        < (Real.exp n)⁻¹ := by
          rw [← div_eq_mul_inv, ← one_div,
            div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
          exact hmul
      _ ≤ ((2 : ℝ) ^ n)⁻¹ := inv_anti₀ (by positivity) h2pow
  exact ⟨n, hn0, hn1, hineq⟩

/-! ### Refutation of Printed `\label{convexconc}` (Lines 636–641) -/

/-- Disproof of the printed convex $\alpha$-subexponential concentration inequality
(`\label{convexconc}`, lines 636–641, attributed to Proposition 1.2 of Sambale 2020):
for every constant $c > 0$, there exist $n \ge 1$, i.i.d. mean-zero, variance-$1$,
$4$-subexponential Rademacher random variables $X_1, \dots, X_n$ satisfying Assumption 1
(`AlphaSubExpNoiseAssumption`), a convex $1$-Lipschitz function
$f(x) = n^{-1/2} \sum_{i=1}^n x_i$, and $t = \sqrt{n} / 2 \ge 0$ such that
$$2 \exp\left(-\frac{c t^\alpha}{L^\alpha \|X_1\|_{\Psi_\alpha}^\alpha}\right) <
  P(|f(X) - \mathbf{E}[f(X)]| > t).$$ -/
theorem refute_convexconc :
    ∀ c : ℝ, 0 < c →
      ∃ (n : ℕ) (hn : 0 < n) (f : EuclideanSpace ℝ (Fin n) → ℝ),
        AlphaSubExpNoiseAssumption (rademacherProdMeasure n 1) n (fun i ω ↦ ω i)
          (rademacherScaledMeasure 1) 1 4 2 ∧
        ConvexOn ℝ Set.univ f ∧
        LipschitzWith (1 : ℝ≥0) f ∧
        ∃ t : ℝ, 0 ≤ t ∧
          2 * Real.exp (-(c * t ^ (4 : ℝ) /
            (((1 : ℝ≥0) : ℝ) ^ (4 : ℝ) *
              (psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩)
                (rademacherProdMeasure n 1)) ^ (4 : ℝ)))) <
          (rademacherProdMeasure n 1).real {ω | t < |f (WithLp.toLp 2 (fun i ↦ ω i)) -
            ∫ ω', f (WithLp.toLp 2 (fun i ↦ ω' i)) ∂(rademacherProdMeasure n 1)|} := by
  intro c hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n, _hn0, hn1, hineq⟩ :=
    exists_nat_two_mul_exp_neg_sq_lt_half_pow 1 (A := c * Real.log 2 / 16) (by positivity)
  have hn : 0 < n := hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ (Real.sqrt n)⁻¹ * ∑ i : Fin n, x.ofLp i
  have hA : AlphaSubExpNoiseAssumption (rademacherProdMeasure n 1) n (fun i ω ↦ ω i)
      (rademacherScaledMeasure 1) 1 4 2 := by
    simpa only [mul_one] using alphaSubExpNoiseAssumption_rademacher n zero_lt_one (by norm_num)
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ le_of_eq ?_⟩
    dsimp only [f]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hlip : LipschitzWith (1 : ℝ≥0) f := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hdiff : f u - f v = (Real.sqrt n)⁻¹ * ∑ i : Fin n, (u - v).ofLp i := by
      dsimp only [f]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp only [WithLp.ofLp_sub, Pi.sub_apply]
    have hsq_sum : (∑ i : Fin n, |(u - v).ofLp i|) ^ 2 ≤ (n : ℝ) * ‖u - v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcard : ((Finset.univ : Finset (Fin n)).card : ℝ) = n := by
        simp [Finset.card_univ, Fintype.card_fin]
      calc (∑ i : Fin n, |(u - v).ofLp i|) ^ 2
          ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) *
              ∑ i : Fin n, |(u - v).ofLp i| ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = (n : ℝ) * ∑ i : Fin n, ‖(u - v).ofLp i‖ ^ 2 := by
            simp_rw [hcard, Real.norm_eq_abs]
    have hsum_le : |∑ i : Fin n, (u - v).ofLp i| ≤ Real.sqrt n * ‖u - v‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hsq2 : (∑ i : Fin n, |(u - v).ofLp i|) ^ 2 ≤ (Real.sqrt n * ‖u - v‖) ^ 2 := by
        rwa [mul_pow, Real.sq_sqrt hn_pos.le]
      exact (Real.le_sqrt_of_sq_le hsq2).trans_eq (Real.sqrt_sq (by positivity))
    calc |f u - f v|
        = (Real.sqrt n)⁻¹ * |∑ i : Fin n, (u - v).ofLp i| := by
          rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg n))]
      _ ≤ (Real.sqrt n)⁻¹ * (Real.sqrt n * ‖u - v‖) := by gcongr
      _ = ‖u - v‖ := by
          rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hn_pos), one_mul]
  have hmean : ∫ ω', f (WithLp.toLp 2 (fun i ↦ ω' i)) ∂(rademacherProdMeasure n 1) = 0 := by
    have hint : ∀ i : Fin n,
        Integrable (fun ω' : Fin n → ℝ ↦ ω' i) (rademacherProdMeasure n 1) := fun i ↦
      (hA.memOrliczPsi i).integrable (by linarith [hA.two_lt_alpha])
        (hA.hasLaw i).aemeasurable.aestronglyMeasurable
    change ∫ ω' : Fin n → ℝ, (Real.sqrt n)⁻¹ * ∑ i : Fin n, ω' i ∂(rademacherProdMeasure n 1) = 0
    rw [integral_const_mul, integral_finset_sum_aux Finset.univ (fun i _ ↦ hint i)]
    simp_rw [hA.integral_eq_zero]
    simp
  let t : ℝ := Real.sqrt n / 2
  have ht : 0 ≤ t := by positivity
  have hpsi : psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩) (rademacherProdMeasure n 1) =
      1 / (Real.log 2) ^ (1 / 4 : ℝ) :=
    psiOrliczNorm_rademacherProdMeasure n (by norm_num) zero_le_one ⟨0, hn⟩
  have hpsi4 : (psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩)
      (rademacherProdMeasure n 1)) ^ (4 : ℝ) = (Real.log 2)⁻¹ := by
    rw [hpsi, one_div, Real.inv_rpow (Real.rpow_nonneg hlog2.le _),
      ← Real.rpow_mul hlog2.le, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
  have hrhs_eq :
      c * t ^ (4 : ℝ) / (((1 : ℝ≥0) : ℝ) ^ (4 : ℝ) *
        (psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩)
          (rademacherProdMeasure n 1)) ^ (4 : ℝ)) =
        (c * Real.log 2 / 16) * (n : ℝ) ^ 2 := by
    rw [hpsi4, NNReal.coe_one, Real.one_rpow, one_mul]
    have ht4 : t ^ (4 : ℝ) = (n : ℝ) ^ 2 / 16 := by
      have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [t]
      calc (Real.sqrt n / 2) ^ 4 = (Real.sqrt n ^ 2) ^ 2 / 16 := by ring
        _ = (n : ℝ) ^ 2 / 16 := by rw [hsq]
    rw [ht4, div_eq_mul_inv, inv_inv]
    ring
  have hsub : {ω : Fin n → ℝ | ∀ i : Fin n, ω i = 1} ⊆
      {ω : Fin n → ℝ | t < |f (WithLp.toLp 2 (fun i ↦ ω i)) -
        ∫ ω', f (WithLp.toLp 2 (fun i ↦ ω' i)) ∂(rademacherProdMeasure n 1)|} := by
    intro ω hω
    simp only [Set.mem_ofPred] at hω ⊢
    rw [hmean, sub_zero]
    have hfω : f (WithLp.toLp 2 (fun i ↦ ω i)) = Real.sqrt n := by
      change (Real.sqrt n)⁻¹ * ∑ i : Fin n, ω i = Real.sqrt n
      simp_rw [hω, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hsqrt_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
      calc (Real.sqrt n)⁻¹ * (n : ℝ)
          = (Real.sqrt n)⁻¹ * (Real.sqrt n * Real.sqrt n) := by
            rw [Real.mul_self_sqrt hn_pos.le]
        _ = Real.sqrt n := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul]
    rw [hfω, abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
    dsimp only [t]
    linarith
  have hprob_ge : (1 / 2 : ℝ) ^ n ≤
      (rademacherProdMeasure n 1).real {ω | t < |f (WithLp.toLp 2 (fun i ↦ ω i)) -
        ∫ ω', f (WithLp.toLp 2 (fun i ↦ ω' i)) ∂(rademacherProdMeasure n 1)|} :=
    (rademacherProdMeasure_all_pos n zero_lt_one).symm.trans_le (measureReal_mono hsub)
  refine ⟨n, hn, f, hA, hconv, hlip, t, ht, ?_⟩
  rw [hrhs_eq]
  exact hineq.trans_le hprob_ge

/-! ### Refutation of Printed Proposition 1 (`\label{prop:conc1}`, Lines 743–749) -/

/-- Disproof of Proposition 1 (`\label{prop:conc1}`, lines 743–749):
for every constant $c > 0$, there exist $n \ge 9$, $X_n = \mathbf{1}_n \in \mathbb{R}^{n \times 1}$
with invertible Gram matrix, i.i.d. Rademacher residuals ($\alpha = 4, \sigma = 1, K = 2$), and
$t = 1 / 2$ such that for every true parameter $\beta \in \mathbb{R}^1$,
$$2 \exp\left(-\frac{c t^\alpha}{\bar{L}^\alpha \|\varepsilon_{n1}\|_{\Psi_\alpha}^\alpha}\right) <
  P\left(d_2(F_n, \hat{F}_n) \ge \sigma \sqrt{\frac{p+1}{n}} + t\right).$$ -/
theorem refute_prop_conc1 :
    ∀ c : ℝ, 0 < c →
      ∃ (n : ℕ) (hn : 0 < n) (X : Matrix (Fin n) (Fin 1) ℝ),
        IsUnit (gramMatrix X).det ∧
        AlphaSubExpNoiseAssumption (rademacherProdMeasure n 1) n (fun i ω ↦ ω i)
          (rademacherScaledMeasure 1) 1 4 2 ∧
        0 < residualSqrtSpectralNorm X ∧
        ∃ t : ℝ, 0 < t ∧ ∀ β : EuclideanSpace ℝ (Fin 1),
          2 * Real.exp (-(c * t ^ (4 : ℝ) /
            ((residualSqrtSpectralNorm X) ^ (4 : ℝ) *
              (psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩)
                (rademacherProdMeasure n 1)) ^ (4 : ℝ)))) <
          (rademacherProdMeasure n 1).real {ω |
            (1 : ℝ) * Real.sqrt (((1 : ℝ) + 1) / (n : ℝ)) + t ≤
              wassersteinDist 2 (empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ω i)))
                (centeredEmpiricalResidualDist X
                  (linearRegressionData X β (WithLp.toLp 2 (fun i ↦ ω i))))} := by
  intro c hc
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨n, hn9, hn1, hineq⟩ :=
    exists_nat_two_mul_exp_neg_sq_lt_half_pow 9 (A := c * Real.log 2 / 64) (by positivity)
  have hn : 0 < n := hn1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let X : Matrix (Fin n) (Fin 1) ℝ := onesColMatrix n
  have hX : IsUnit (gramMatrix X).det := isUnit_det_gramMatrix_onesColMatrix hn
  have hA : AlphaSubExpNoiseAssumption (rademacherProdMeasure n 1) n (fun i ω ↦ ω i)
      (rademacherScaledMeasure 1) 1 4 2 := by
    simpa only [mul_one] using alphaSubExpNoiseAssumption_rademacher n zero_lt_one (by norm_num)
  obtain ⟨hLbar_pos, hLbar_le⟩ := residualSqrtSpectralNorm_onesColMatrix_le hn
  have hpsi : psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩) (rademacherProdMeasure n 1) =
      1 / (Real.log 2) ^ (1 / 4 : ℝ) :=
    psiOrliczNorm_rademacherProdMeasure n (by norm_num) zero_le_one ⟨0, hn⟩
  have hpsi4 : (psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩)
      (rademacherProdMeasure n 1)) ^ (4 : ℝ) = (Real.log 2)⁻¹ := by
    rw [hpsi, one_div, Real.inv_rpow (Real.rpow_nonneg hlog2.le _),
      ← Real.rpow_mul hlog2.le, show (1 / 4 : ℝ) * 4 = 1 by norm_num, Real.rpow_one]
  have hLbar4 : (residualSqrtSpectralNorm X) ^ (4 : ℝ) ≤ 4 / (n : ℝ) ^ 2 := by
    have hpow : (residualSqrtSpectralNorm X) ^ (4 : ℝ) ≤ (Real.sqrt (2 / (n : ℝ))) ^ (4 : ℝ) :=
      Real.rpow_le_rpow hLbar_pos.le hLbar_le (by norm_num)
    have hrhs4 : (Real.sqrt (2 / (n : ℝ))) ^ (4 : ℝ) = 4 / (n : ℝ) ^ 2 := by
      have hsq : Real.sqrt (2 / (n : ℝ)) ^ 2 = 2 / (n : ℝ) := Real.sq_sqrt (by positivity)
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc Real.sqrt (2 / (n : ℝ)) ^ 4 = (Real.sqrt (2 / (n : ℝ)) ^ 2) ^ 2 := by ring
        _ = (2 / (n : ℝ)) ^ 2 := by rw [hsq]
        _ = 4 / (n : ℝ) ^ 2 := by ring
    exact hpow.trans_eq hrhs4
  have hrhs_le :
      2 * Real.exp (-(c * (1 / 2 : ℝ) ^ (4 : ℝ) /
        ((residualSqrtSpectralNorm X) ^ (4 : ℝ) *
          (psiOrliczNorm 4 (fun ω : Fin n → ℝ ↦ ω ⟨0, hn⟩)
            (rademacherProdMeasure n 1)) ^ (4 : ℝ)))) ≤
        2 * Real.exp (-((c * Real.log 2 / 64) * (n : ℝ) ^ 2)) := by
    have hden_pos : 0 < (residualSqrtSpectralNorm X) ^ (4 : ℝ) * (Real.log 2)⁻¹ := by positivity
    have hden_le : (residualSqrtSpectralNorm X) ^ (4 : ℝ) * (Real.log 2)⁻¹ ≤
        (4 / (n : ℝ) ^ 2) * (Real.log 2)⁻¹ :=
      mul_le_mul_of_nonneg_right hLbar4 (inv_nonneg.mpr hlog2.le)
    have hnum_nn : 0 ≤ c * (1 / 2 : ℝ) ^ (4 : ℝ) := by positivity
    have hfrac : (c * Real.log 2 / 64) * (n : ℝ) ^ 2 ≤
        c * (1 / 2 : ℝ) ^ (4 : ℝ) / ((residualSqrtSpectralNorm X) ^ (4 : ℝ) * (Real.log 2)⁻¹) := by
      calc (c * Real.log 2 / 64) * (n : ℝ) ^ 2
          = c * (1 / 2 : ℝ) ^ (4 : ℝ) / ((4 / (n : ℝ) ^ 2) * (Real.log 2)⁻¹) := by
            have h16 : ((1 / 2 : ℝ) ^ (4 : ℝ)) = (1 / 16 : ℝ) := by
              rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
            rw [h16]
            field_simp [hn_pos.ne', hlog2.ne']
            ring
        _ ≤ c * (1 / 2 : ℝ) ^ (4 : ℝ) /
              ((residualSqrtSpectralNorm X) ^ (4 : ℝ) * (Real.log 2)⁻¹) :=
            div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
    rw [hpsi4]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hfrac)) zero_le_two
  refine ⟨n, hn, X, hX, hA, hLbar_pos, 1 / 2, by norm_num, fun β ↦ ?_⟩
  have hsub : {ω : Fin n → ℝ | ∀ i : Fin n, ω i = 1} ⊆
      {ω : Fin n → ℝ | (1 : ℝ) * Real.sqrt (((1 : ℝ) + 1) / (n : ℝ)) + 1 / 2 ≤
        wassersteinDist 2 (empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ω i)))
          (centeredEmpiricalResidualDist X
            (linearRegressionData X β (WithLp.toLp 2 (fun i ↦ ω i))))} := by
    intro ω hω
    simp only [Set.mem_ofPred] at hω ⊢
    let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ω i)
    have hproj_eq : (projMatrix X).toEuclideanLin εVec = εVec := by
      ext i
      rw [projMatrix_onesColMatrix hn]
      have hev : ∀ j : Fin n, εVec.ofLp j = 1 := fun j ↦ hω j
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        onesMatrix_apply, hev, hn_pos.ne']
    have hehat_zero : estimatedResiduals X (linearRegressionData X β εVec) = 0 := by
      have h1 := estimatedResiduals_sub_eq_neg_projMatrix hX β εVec
      calc estimatedResiduals X (linearRegressionData X β εVec)
          = (estimatedResiduals X (linearRegressionData X β εVec) - εVec) + εVec :=
            (sub_add_cancel _ _).symm
        _ = -(projMatrix X).toEuclideanLin εVec + εVec := by rw [h1]
        _ = 0 := by rw [hproj_eq, neg_add_cancel]
    have hcenter_zero : centeredEstimatedResiduals X (linearRegressionData X β εVec) = 0 := by
      ext i
      simp [centeredEstimatedResiduals_def, centerVector_apply, hehat_zero, vectorMean_def]
    have hFhat_eq : centeredEmpiricalResidualDist X (linearRegressionData X β εVec) =
        Measure.dirac (0 : ℝ) := by
      ext s hs
      rw [centeredEmpiricalResidualDist_def, hcenter_zero, empiricalResidualDist_def,
        TauCeti.Probability.empiricalFiniteMeasure_apply hs, Measure.dirac_apply' _ hs]
      simp only [WithLp.ofLp_zero, Pi.zero_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')
        (ENNReal.natCast_ne_top n), one_mul]
    have hFn_eq : empiricalResidualDist εVec = Measure.dirac (1 : ℝ) := by
      ext s hs
      have hev : ∀ j : Fin n, εVec.ofLp j = 1 := fun j ↦ hω j
      rw [empiricalResidualDist_def, TauCeti.Probability.empiricalFiniteMeasure_apply hs,
        Measure.dirac_apply' _ hs]
      simp only [hev, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hn.ne')
        (ENNReal.natCast_ne_top n), one_mul]
    have hw1 : wassersteinDist 2 (empiricalResidualDist εVec)
        (centeredEmpiricalResidualDist X (linearRegressionData X β εVec)) = 1 := by
      rw [hFn_eq, hFhat_eq, wassersteinDist_two_dirac_one_zero]
    rw [hw1]
    have hn9R : (9 : ℝ) ≤ n := by exact_mod_cast hn9
    have hsqrt_le : Real.sqrt (((1 : ℝ) + 1) / (n : ℝ)) ≤ 1 / 2 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      rw [div_le_iff₀ hn_pos]
      linarith
    linarith
  have hprob_ge : (1 / 2 : ℝ) ^ n ≤
      (rademacherProdMeasure n 1).real {ω |
        (1 : ℝ) * Real.sqrt (((1 : ℝ) + 1) / (n : ℝ)) + 1 / 2 ≤
          wassersteinDist 2 (empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ω i)))
            (centeredEmpiricalResidualDist X
              (linearRegressionData X β (WithLp.toLp 2 (fun i ↦ ω i))))} :=
    (rademacherProdMeasure_all_pos n zero_lt_one).symm.trans_le (measureReal_mono hsub)
  exact hrhs_le.trans_lt (hineq.trans_le hprob_ge)

/-! ### Refutation of Printed Theorem 6 (`\label{thm:wassconc2}`, Lines 706–715) -/

private lemma symWeibullProdMeasure_one_tail (m : ℕ) :
    (symWeibullProdMeasure 1).real {ω : Fin 1 → ℝ | Real.sqrt m ≤ |ω 0|} =
      Real.exp (-((m : ℝ) ^ 2)) := by
  have hmap : (symWeibullProdMeasure 1).map (fun ω : Fin 1 → ℝ ↦ ω 0) =
      symWeibullFourMeasure := by
    rw [symWeibullProdMeasure_def]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ symWeibullFourMeasure) 0).map_eq
  have hpre : (symWeibullProdMeasure 1).real {ω : Fin 1 → ℝ | Real.sqrt m ≤ |ω 0|} =
      symWeibullFourMeasure.real {x : ℝ | Real.sqrt m ≤ |x|} := by
    rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply (measurable_pi_apply 0)
      (measurableSet_le measurable_const continuous_abs.measurable)]
    rfl
  rw [hpre, symWeibullFourMeasure_tail_eq m]

private lemma symWeibullProdMeasure_one_subset (m : ℕ) (hm_pos : (0 : ℝ) < m) :
    {ω : Fin 1 → ℝ | Real.sqrt m ≤ |ω 0|} ⊆
      {ω : Fin 1 → ℝ | (m : ℝ) ≤ wassersteinDist 2 symWeibullFourMeasure
        (empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ω i))) ^ 2} := by
  intro ω hω
  simp only [Set.mem_ofPred] at hω ⊢
  have hF1 : empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ω i)) = Measure.dirac (ω 0) := by
    ext s hs
    rw [empiricalResidualDist_def, TauCeti.Probability.empiricalFiniteMeasure_apply hs,
      Measure.dirac_apply' _ hs]
    simp
  have hmem2 : MemLp (id : ℝ → ℝ) 2 symWeibullFourMeasure :=
    memOrliczPsi_id_symWeibullFourMeasure.memLp (by norm_num) aestronglyMeasurable_id 2
  have hsq := wassersteinDist_two_dirac_sq symWeibullFourMeasure
    integrable_id_symWeibullFourMeasure hmem2.integrable_sq (ω 0)
  have hint_eq : ∫ x : ℝ, (x - ω 0) ^ 2 ∂symWeibullFourMeasure =
      (∫ x : ℝ, x ^ 2 ∂symWeibullFourMeasure) + (ω 0) ^ 2 := by
    have hexp : (fun x : ℝ ↦ (x - ω 0) ^ 2) =
        fun x ↦ x ^ 2 - 2 * ω 0 * x + (ω 0) ^ 2 := by
      funext x; ring
    have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) symWeibullFourMeasure :=
      hmem2.integrable_sq
    have hid_int : Integrable (fun x : ℝ ↦ x) symWeibullFourMeasure :=
      integrable_id_symWeibullFourMeasure
    have hfun_sub : Integrable (fun x : ℝ ↦ x ^ 2 - 2 * ω 0 * x) symWeibullFourMeasure :=
      hsq_int.sub (hid_int.const_mul (2 * ω 0))
    rw [hexp, integral_add (f := fun x : ℝ ↦ x ^ 2 - 2 * ω 0 * x)
        (g := fun _ : ℝ ↦ (ω 0) ^ 2) hfun_sub (integrable_const _),
      integral_sub (f := fun x : ℝ ↦ x ^ 2) (g := fun x : ℝ ↦ 2 * ω 0 * x)
        hsq_int (hid_int.const_mul (2 * ω 0)),
      integral_const_mul, integral_id_symWeibullFourMeasure, mul_zero, sub_zero,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hωsq : (m : ℝ) ≤ (ω 0) ^ 2 := by
    calc (m : ℝ) = Real.sqrt m * Real.sqrt m := (Real.mul_self_sqrt hm_pos.le).symm
      _ ≤ |ω 0| * |ω 0| := mul_self_le_mul_self (Real.sqrt_nonneg m) hω
      _ = (ω 0) ^ 2 := by rw [← sq, sq_abs]
  have hnonneg : 0 ≤ ∫ x : ℝ, x ^ 2 ∂symWeibullFourMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hF1, ← hsq, hint_eq]
  linarith

/-- Disproof of equation (24) of Theorem 6 (`\label{thm:wassconc2}`, lines 706–710):
with $n = 1$ and symmetric discrete Weibull-4 residuals (`symWeibullFourMeasure`, $\alpha = 4 > 2$,
satisfying Assumption 1), for any constants $c_3 > 0$ and $c_4 > 0$ there exists $t > 1$
($t = m \in \mathbb{N}$) such that
$$c_3 \exp(-c_4 n t^\alpha) < P(d_2(F, F_n)^2 \ge t).$$ -/
theorem refute_thm_wassconc2_sq :
    ∀ c₃ c₄ : ℝ, 0 < c₃ → 0 < c₄ →
      ∃ t : ℝ, 1 < t ∧
        AlphaSubExpNoiseAssumption (symWeibullProdMeasure 1) 1 (fun i ω ↦ ω i)
          symWeibullFourMeasure (Real.sqrt (variance id symWeibullFourMeasure)) 4 1 ∧
        c₃ * Real.exp (-c₄ * (1 : ℝ) * t ^ (4 : ℝ)) <
          (symWeibullProdMeasure 1).real {ω : Fin 1 → ℝ |
            t ≤ wassersteinDist 2 symWeibullFourMeasure
              (empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ω i))) ^ 2} := by
  intro c₃ c₄ hc₃ hc₄
  let m : ℕ := Nat.ceil (2 / c₄) + Nat.ceil c₃ + 2
  have hm2 : 2 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  have hc₄m2 : 2 ≤ c₄ * (m : ℝ) := by
    have hle : 2 / c₄ ≤ (m : ℝ) :=
      (Nat.le_ceil (2 / c₄)).trans (by exact_mod_cast (by omega : Nat.ceil (2 / c₄) ≤ m))
    exact mul_comm c₄ (m : ℝ) ▸ (div_le_iff₀ hc₄).mp hle
  have hc₃_le : c₃ ≤ (m : ℝ) :=
    (Nat.le_ceil c₃).trans (by exact_mod_cast (by omega : Nat.ceil c₃ ≤ m))
  have hm_sq : (m : ℝ) + 1 ≤ (m : ℝ) ^ 2 := by nlinarith
  have hc₄m4 : 2 ≤ c₄ * (m : ℝ) ^ 2 := by nlinarith
  have hdiff : c₃ + 1 ≤ c₄ * (m : ℝ) ^ 4 - (m : ℝ) ^ 2 := by
    have h1 : (m : ℝ) ^ 2 * (c₄ * (m : ℝ) ^ 2 - 1) ≥ (m : ℝ) ^ 2 := by nlinarith
    have h2 : c₄ * (m : ℝ) ^ 4 - (m : ℝ) ^ 2 = (m : ℝ) ^ 2 * (c₄ * (m : ℝ) ^ 2 - 1) := by ring
    linarith
  have hexp_gt : c₃ < Real.exp (c₄ * (m : ℝ) ^ 4 - (m : ℝ) ^ 2) := by
    have h1 : c₃ < (c₃ + 1) + 1 := by linarith
    have h2 : (c₃ + 1) + 1 ≤ Real.exp (c₃ + 1) := by linarith [Real.add_one_le_exp (c₃ + 1)]
    exact h1.trans_le (h2.trans (Real.exp_le_exp.mpr hdiff))
  have hineq : c₃ * Real.exp (-c₄ * (1 : ℝ) * (m : ℝ) ^ (4 : ℝ)) < Real.exp (-((m : ℝ) ^ 2)) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [Real.exp_sub] at hexp_gt
    have hlt := (lt_div_iff₀ (Real.exp_pos _)).mp hexp_gt
    rw [show -c₄ * (1 : ℝ) * (m : ℝ) ^ 4 = -(c₄ * (m : ℝ) ^ 4) by ring, Real.exp_neg, Real.exp_neg]
    rw [← div_eq_mul_inv, ← one_div,
      div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
    exact hlt
  refine ⟨m, hm1, alphaSubExpNoiseAssumption_symWeibullFour 1, ?_⟩
  exact hineq.trans_le
    ((symWeibullProdMeasure_one_tail m).symm.trans_le
      (measureReal_mono (symWeibullProdMeasure_one_subset m hm_pos)))

/-- Disproof of equation (25) of Theorem 6 (`\label{thm:wassconc2}`, lines 711–715):
with i.i.d. Rademacher residuals ($\alpha = 4 > 2, \sigma = 1, K = 2$), for any constants
$c_3 > 0$ and $c_4 > 0$, choosing $n = 2k^2$ and $t = 1 / k \in (0, 1]$ for sufficiently large
$k$ yields
$$c_3 \exp(-c_4 n t) < P(d_2(F, F_n) \ge t).$$ -/
theorem refute_thm_wassconc2_linear :
    ∀ c₃ c₄ : ℝ, 0 < c₃ → 0 < c₄ →
      ∃ (n : ℕ) (_ : 0 < n),
        AlphaSubExpNoiseAssumption (rademacherProdMeasure n 1) n (fun i ω ↦ ω i)
          (rademacherScaledMeasure 1) 1 4 2 ∧
        ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
          c₃ * Real.exp (-c₄ * (n : ℝ) * t) <
            (rademacherProdMeasure n 1).real {ω |
              t ≤ wassersteinDist 2 (rademacherScaledMeasure 1)
                (empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ω i)))} := by
  intro c₃ c₄ hc₃ hc₄
  let B : ℝ := c₃ * Real.exp 4
  have hB_pos : 0 < B := by positivity
  let k : ℕ := Nat.ceil (18 * B / c₄ ^ 3) + 4
  have hk4 : 4 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let m : ℕ := k ^ 2
  let n : ℕ := 2 * m
  have hm16 : 16 ≤ m := by
    have : 4 * 4 ≤ k * k := Nat.mul_le_mul hk4 hk4
    simpa [m, sq] using this
  have hr_le : k ≤ m / 4 := by
    have : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk4
    dsimp only [m]
    rw [sq]
    omega
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hA : AlphaSubExpNoiseAssumption (rademacherProdMeasure n 1) n (fun i ω ↦ ω i)
      (rademacherScaledMeasure 1) 1 4 2 := by
    simpa only [mul_one] using alphaSubExpNoiseAssumption_rademacher n zero_lt_one (by norm_num)
  let t : ℝ := (k : ℝ)⁻¹
  have ht_pos : 0 < t := inv_pos.mpr hk_pos
  have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hcomb : ((2 * (m : ℝ) + 1)⁻¹) * Real.exp (-4) ≤
      (Nat.choose (2 * m) (m + k) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
    have h4 : -(4 * (k : ℝ) ^ 2 / (m : ℝ)) = -4 := by
      dsimp only [m]
      push_cast
      field_simp [hk_pos.ne']
    simpa [h4] using choose_add_ge_exp hm16 hr_le
  have hsum_prob : (Nat.choose (2 * m) (m + k) : ℝ) * (1 / 2 : ℝ) ^ (2 * m) ≤
      (rademacherProdMeasure n 1).real
        {ω : Fin n → ℝ | (∀ i, ω i = 1 ∨ ω i = -1) ∧ ∑ i : Fin n, ω i = 2 * (k : ℝ)} :=
    rademacherProdMeasure_sum_eq_ge m k (by dsimp only [m]; nlinarith)
  have hsep : c₃ * Real.exp (-c₄ * (n : ℝ) * t) <
      ((2 * (m : ℝ) + 1)⁻¹) * Real.exp (-4) := by
    have hnt : -c₄ * (n : ℝ) * t = -(2 * c₄ * (k : ℝ)) := by
      dsimp only [n, m, t]
      push_cast
      field_simp [hk_pos.ne']
    rw [hnt]
    have hpoly : B * (2 * (m : ℝ) + 1) < Real.exp (2 * c₄ * (k : ℝ)) := by
      have hceil : 18 * B / c₄ ^ 3 ≤ (k : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (18 * B / c₄ ^ 3) ≤ k))
      have hk3 : 18 * B ≤ c₄ ^ 3 * (k : ℝ) :=
        mul_comm (c₄ ^ 3) (k : ℝ) ▸ (div_le_iff₀ (by positivity)).mp hceil
      have h2m : 2 * (m : ℝ) + 1 ≤ 3 * (k : ℝ) ^ 2 := by
        dsimp only [m]
        push_cast
        have hkR : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        linarith
      have h3 : (2 * c₄ * (k : ℝ)) ^ 3 / (Nat.factorial 3 : ℝ) ≤ Real.exp (2 * c₄ * (k : ℝ)) :=
        Real.pow_div_factorial_le_exp (2 * c₄ * (k : ℝ)) (by positivity) 3
      have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num
      rw [hfact] at h3
      have hlhs_lt : B * (2 * (m : ℝ) + 1) < (2 * c₄ * (k : ℝ)) ^ 3 / 6 := by
        have hstep1 : B * (2 * (m : ℝ) + 1) ≤ B * (3 * (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left h2m hB_pos.le
        have hstep2 : B * (3 * (k : ℝ) ^ 2) < (4 / 3 : ℝ) * (c₄ ^ 3 * (k : ℝ) ^ 3) := by
          have hk2_pos : 0 < (k : ℝ) ^ 2 := by positivity
          have h1 : 18 * B * (k : ℝ) ^ 2 ≤ c₄ ^ 3 * (k : ℝ) ^ 3 := by nlinarith
          have h2 : B * (3 * (k : ℝ) ^ 2) = (3 / 18 : ℝ) * (18 * B * (k : ℝ) ^ 2) := by ring
          have h3' : (3 / 18 : ℝ) * (18 * B * (k : ℝ) ^ 2) ≤
              (1 / 6 : ℝ) * (c₄ ^ 3 * (k : ℝ) ^ 3) := by
            linarith
          have h4' : (1 / 6 : ℝ) * (c₄ ^ 3 * (k : ℝ) ^ 3) <
              (4 / 3 : ℝ) * (c₄ ^ 3 * (k : ℝ) ^ 3) := by
            nlinarith [show 0 < c₄ ^ 3 * (k : ℝ) ^ 3 by positivity]
          linarith
        have hpow3 : (2 * c₄ * (k : ℝ)) ^ 3 / 6 = (4 / 3 : ℝ) * (c₄ ^ 3 * (k : ℝ) ^ 3) := by ring
        linarith
      exact hlhs_lt.trans_le h3
    rw [Real.exp_neg, Real.exp_neg]
    have hmul : c₃ * Real.exp 4 * (2 * (m : ℝ) + 1) < Real.exp (2 * c₄ * (k : ℝ)) := hpoly
    calc c₃ * (Real.exp (2 * c₄ * (k : ℝ)))⁻¹
        = c₃ / Real.exp (2 * c₄ * (k : ℝ)) := (div_eq_mul_inv _ _).symm
      _ < ((2 * (m : ℝ) + 1) * Real.exp 4)⁻¹ := by
          rw [← one_div, div_lt_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
          linarith [hmul]
      _ = (2 * (m : ℝ) + 1)⁻¹ * (Real.exp 4)⁻¹ := mul_inv _ _
  have hsub : {ω : Fin n → ℝ | (∀ i, ω i = 1 ∨ ω i = -1) ∧ ∑ i : Fin n, ω i = 2 * (k : ℝ)} ⊆
      {ω : Fin n → ℝ | t ≤ wassersteinDist 2 (rademacherScaledMeasure 1)
        (empiricalResidualDist (WithLp.toLp 2 (fun i ↦ ω i)))} := by
    intro ω hω
    rcases Set.mem_ofPred.mp hω with ⟨hvals, hsum⟩
    simp only [Set.mem_ofPred]
    let εVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ ω i)
    let Fn : Measure ℝ := empiricalResidualDist εVec
    have hFn_prob : IsProbabilityMeasure Fn := by
      dsimp only [Fn]; rw [empiricalResidualDist_def]; infer_instance
    have hF_ae_fin : ∀ᵐ x ∂(rademacherScaledMeasure 1), x ∈ ({(-1 : ℝ), 1} : Finset ℝ) := by
      rw [ae_iff, rademacherScaledMeasure_def]
      have hphi : Measurable (fun x : ℝ ↦ (1 : ℝ) * x) := (continuous_const_mul 1).measurable
      rw [Measure.map_apply hphi (by measurability)]
      have hc : TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1}ᶜ) = 0 := by
        rw [TauCeti.Probability.rademacherMeasure_eq, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ (by measurability), Measure.dirac_apply' _ (by measurability)]
        simp
      refine measure_mono_null (t := {(-1 : ℝ), 1}ᶜ) (fun x hx ↦ ?_) hc
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_preimage] at hx ⊢
      simpa using hx
    have hFn_ae_fin : ∀ᵐ x ∂Fn, x ∈ (Finset.univ.image (fun i : Fin n ↦ ω i) : Finset ℝ) := by
      rw [ae_iff]
      dsimp only [Fn]
      rw [empiricalResidualDist_def,
        TauCeti.Probability.empiricalFiniteMeasure_apply (by measurability)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      simp only [Set.mem_ofPred_eq, Finset.mem_image] at hmem
      exact hmem ⟨i, Finset.mem_univ i, rfl⟩
    have hF_mom1 : TauCeti.HasFiniteMoment 1 (rademacherScaledMeasure 1) :=
      TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : ℝ) hF_ae_fin
    have hFn_mom1 : TauCeti.HasFiniteMoment 1 Fn :=
      TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : ℝ) hFn_ae_fin
    have hF_mom2 : TauCeti.HasFiniteMoment 2 (rademacherScaledMeasure 1) :=
      TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : ℝ) hF_ae_fin
    have hFn_mom2 : TauCeti.HasFiniteMoment 2 Fn :=
      TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : ℝ) hFn_ae_fin
    have hfin1 : TauCeti.wassersteinEDist 1 (rademacherScaledMeasure 1) Fn ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hF_mom1).mp hFn_mom1
    have hfin2 : TauCeti.wassersteinEDist 2 (rademacherScaledMeasure 1) Fn ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hF_mom2).mp hFn_mom2
    have hd12 : wassersteinDist 1 (rademacherScaledMeasure 1) Fn ≤
        wassersteinDist 2 (rademacherScaledMeasure 1) Fn := by
      rw [wassersteinDist_def, wassersteinDist_def]
      exact ENNReal.toReal_mono hfin2
        (TauCeti.wassersteinEDist_mono_exponent (by norm_num) (rademacherScaledMeasure 1) Fn)
    have hFn_int : Integrable (id : ℝ → ℝ) Fn :=
      hFn_mom1.integrable_of_lipschitzWith LipschitzWith.id
    have hFn_mean : ∫ x : ℝ, x ∂Fn = t := by
      dsimp only [Fn]
      rw [empiricalResidualDist_def,
        TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
        Fintype.card_fin, smul_eq_mul]
      have hsum' : ∑ i : Fin n, εVec.ofLp i = 2 * (k : ℝ) := hsum
      rw [hsum']
      dsimp only [n, m, t]
      push_cast
      field_simp [hk_pos.ne']
    have hkr := le_wassersteinDist_one_real (rademacherScaledMeasure 1) Fn
      (integrable_id_rademacherScaledMeasure 1) hFn_int hfin1
    rw [integral_id_rademacherScaledMeasure, hFn_mean, zero_sub, abs_neg,
      abs_of_pos ht_pos] at hkr
    exact hkr.trans hd12
  refine ⟨n, hn_pos, hA, t, ht_pos, ht_le, ?_⟩
  exact hsep.trans_le ((hcomb.trans hsum_prob).trans (measureReal_mono hsub))

/-! ### Refutation of Printed Theorem 5 (`\label{thm:wassconc1}`, Lines 661–667) -/

/-- Disproof of Theorem 5 (`\label{thm:wassconc1}`, lines 661–667):
for $n = 3$, $p = 1$, $X = [1, 0, 0]^T$ (`firstUnitColMatrix`, full column rank), and symmetric
discrete Weibull-4 residuals (`symWeibullFourMeasure`, $\alpha = 4 > 2$), under the joint
distribution of residuals $\varepsilon_n \sim F^{\otimes 3}$ and $k$ bootstrap index draws
$\hat{\beta}_n^{*1}, \dots, \hat{\beta}_n^{*k} \sim \Phi(\hat{F}_n)$, for every $c_1, c_2 > 0$
there exist $k \ge 2$ and $t = k > 1$ (for any true parameter $\beta \in \mathbb{R}^1$) such that
$$c_1 \exp(-c_2 k t^\alpha) < P\left(d_1(\Phi(\hat{F}_n), \Phi_k^*(\hat{F}_n)) \ge t\right).$$ -/
theorem refute_thm_wassconc1 :
    ∀ c₁ c₂ : ℝ, 0 < c₁ → 0 < c₂ →
      ∃ (k : ℕ) (_ : 0 < k),
        IsUnit (gramMatrix firstUnitColMatrix).det ∧
        AlphaSubExpNoiseAssumption (symWeibullProdMeasure 3) 3 (fun i ω ↦ ω i)
          symWeibullFourMeasure (Real.sqrt (variance id symWeibullFourMeasure)) 4 1 ∧
        ∃ t : ℝ, 1 < t ∧ ∀ β : EuclideanSpace ℝ (Fin 1),
          let Pjoint : Measure ((Fin 3 → ℝ) × (Fin k → Fin 3 → Fin 3)) :=
            (symWeibullProdMeasure 3).prod (uniformOn (Set.univ : Set (Fin k → Fin 3 → Fin 3)))
          c₁ * Real.exp (-c₂ * (k : ℝ) * t ^ (4 : ℝ)) <
            Pjoint.real {z : (Fin 3 → ℝ) × (Fin k → Fin 3 → Fin 3) |
              let εVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ z.1 i)
              let y := linearRegressionData firstUnitColMatrix β εVec
              let βHat := olsEstimator firstUnitColMatrix y
              let cRes := (centeredEstimatedResiduals firstUnitColMatrix y).ofLp
              let βStar : Fin k → EuclideanSpace ℝ (Fin 1) := fun j ↦
                bootstrapParamEstimate firstUnitColMatrix βHat
                  (WithLp.toLp 2 fun i ↦ cRes (z.2 j i))
              t ≤ wassersteinDist 1
                (paramDist firstUnitColMatrix βHat
                  (centeredEmpiricalResidualDist firstUnitColMatrix y))
                (empiricalBootstrapParamDist βStar)} := by
  intro c₁ c₂ hc₁ hc₂
  let k : ℕ := Nat.ceil (21 / c₂) + Nat.ceil (2 * c₁) + 2
  have hk2 : 2 ≤ k := by omega
  have hk_pos : 0 < k := by omega
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk2
  have hc₂k : 21 ≤ c₂ * (k : ℝ) := by
    have hle : 21 / c₂ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (21 / c₂) ≤ k))
    exact mul_comm c₂ (k : ℝ) ▸ (div_le_iff₀ hc₂).mp hle
  have hc₁k : 2 * c₁ ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (2 * c₁) ≤ k))
  have hk_add_k4 : (k : ℝ) + 1 ≤ (k : ℝ) ^ 4 := by
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hk_sq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk_cu : (4 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
    have hk_qu : (8 : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 4 := by nlinarith
    linarith
  have hexp_diff : 2 * c₁ + 1 ≤ c₂ * (k : ℝ) ^ 5 - 20 * (k : ℝ) ^ 4 := by
    have hk_qu_nn : (0 : ℝ) ≤ (k : ℝ) ^ 4 := pow_nonneg (Nat.cast_nonneg k) 4
    have h1 : (k : ℝ) ^ 4 * (c₂ * (k : ℝ) - 20) ≥ (k : ℝ) ^ 4 * 1 := by
      gcongr
      linarith
    have h2 : c₂ * (k : ℝ) ^ 5 - 20 * (k : ℝ) ^ 4 = (k : ℝ) ^ 4 * (c₂ * (k : ℝ) - 20) := by ring
    linarith
  have hexp_gt : 2 * c₁ < Real.exp (c₂ * (k : ℝ) ^ 5 - 20 * (k : ℝ) ^ 4) := by
    have h1 : 2 * c₁ < 2 * c₁ + 1 + 1 := by linarith
    have h2 : 2 * c₁ + 1 + 1 ≤ Real.exp (2 * c₁ + 1) := by
      linarith [Real.add_one_le_exp (2 * c₁ + 1)]
    exact h1.trans_le (h2.trans (Real.exp_le_exp.mpr hexp_diff))
  have h27 : Real.exp (-4) ≤ (27 : ℝ)⁻¹ := by
    have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hexp4 : (27 : ℝ) < Real.exp 4 := by
      have hpow4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 :=
        pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
      have h27_lt : (27 : ℝ) < (2.7 : ℝ) ^ 4 := by norm_num
      have hexp_eq : (Real.exp 1) ^ 4 = Real.exp 4 := by
        rw [← Real.exp_nat_mul 1 4, mul_one]; norm_num
      linarith
    rw [Real.exp_neg]
    exact inv_anti₀ (by norm_num) hexp4.le
  have hhalf : (1 / 2 : ℝ) ≤ 1 - Real.exp (-1) := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    rw [Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      simpa [one_div] using inv_anti₀ zero_lt_two hexp1.le
    linarith
  have hsep : c₁ * Real.exp (-c₂ * (k : ℝ) * (k : ℝ) ^ (4 : ℝ)) <
      ((1 - Real.exp (-1)) * Real.exp (-((4 * (k ^ 2 : ℕ) : ℝ) ^ 2))) * (27 : ℝ)⁻¹ ^ k := by
    have h4k4 : ((4 * (k ^ 2 : ℕ) : ℝ) ^ 2) = 16 * (k : ℝ) ^ 4 := by
      push_cast; ring
    have h27k : Real.exp (-4 * (k : ℝ)) ≤ (27 : ℝ)⁻¹ ^ k := by
      calc Real.exp (-4 * (k : ℝ))
          = Real.exp ((k : ℕ) * (-4 : ℝ)) := by congr 1; ring
        _ = (Real.exp (-4)) ^ k := Real.exp_nat_mul (-4) k
        _ ≤ (27 : ℝ)⁻¹ ^ k := pow_le_pow_left₀ (Real.exp_pos _).le h27 k
    have h20 : (1 / 2 : ℝ) * Real.exp (-20 * (k : ℝ) ^ 4) ≤
        ((1 - Real.exp (-1)) * Real.exp (-((4 * (k ^ 2 : ℕ) : ℝ) ^ 2))) * (27 : ℝ)⁻¹ ^ k := by
      have hle_exp : Real.exp (-20 * (k : ℝ) ^ 4) ≤ Real.exp (-(16 * (k : ℝ) ^ 4)) *
          Real.exp (-4 * (k : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc (1 / 2 : ℝ) * Real.exp (-20 * (k : ℝ) ^ 4)
          ≤ (1 - Real.exp (-1)) * (Real.exp (-(16 * (k : ℝ) ^ 4)) * Real.exp (-4 * (k : ℝ))) :=
            mul_le_mul hhalf hle_exp (Real.exp_pos _).le (by linarith)
        _ ≤ ((1 - Real.exp (-1)) * Real.exp (-(16 * (k : ℝ) ^ 4))) * (27 : ℝ)⁻¹ ^ k := by
            have h1m : 0 ≤ 1 - Real.exp (-1) := by linarith
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h27k (Real.exp_pos _).le) h1m
        _ = ((1 - Real.exp (-1)) * Real.exp (-((4 * (k ^ 2 : ℕ) : ℝ) ^ 2))) * (27 : ℝ)⁻¹ ^ k := by
            rw [h4k4]
    have hlt_left : c₁ * Real.exp (-c₂ * (k : ℝ) * (k : ℝ) ^ (4 : ℝ)) <
        (1 / 2 : ℝ) * Real.exp (-20 * (k : ℝ) ^ 4) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [Real.exp_sub] at hexp_gt
      have hmul := (lt_div_iff₀ (Real.exp_pos _)).mp hexp_gt
      rw [show -c₂ * (k : ℝ) * (k : ℝ) ^ 4 = -(c₂ * (k : ℝ) ^ 5) by ring, Real.exp_neg]
      rw [show (-20 * (k : ℝ) ^ 4 : ℝ) = -(20 * (k : ℝ) ^ 4) by ring, Real.exp_neg]
      have hexp5 : 2 * c₁ * Real.exp (20 * (k : ℝ) ^ 4) < Real.exp (c₂ * (k : ℝ) ^ 5) := hmul
      calc c₁ * (Real.exp (c₂ * (k : ℝ) ^ 5))⁻¹
          = (1 / 2 : ℝ) * (2 * c₁ / Real.exp (c₂ * (k : ℝ) ^ 5)) := by ring
        _ < (1 / 2 : ℝ) * (Real.exp (20 * (k : ℝ) ^ 4))⁻¹ := by
            refine mul_lt_mul_of_pos_left ?_ (by norm_num)
            rw [← one_div, div_lt_div_iff₀ (Real.exp_pos _) (Real.exp_pos _), one_mul]
            exact hexp5
    exact hlt_left.trans_le h20
  refine ⟨k, hk_pos, isUnit_det_gramMatrix_firstUnitColMatrix,
    alphaSubExpNoiseAssumption_symWeibullFour 3, k, hk1, fun β ↦ ?_⟩
  dsimp only
  let ν : Measure (Fin k → Fin 3 → Fin 3) := uniformOn (Set.univ : Set (Fin k → Fin 3 → Fin 3))
  have hν_prob : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let E₁ : Set (Fin 3 → ℝ) := Set.univ.pi fun i : Fin 3 ↦
    match i with
    | 0 => Set.univ
    | 1 => {x : ℝ | 2 * (k : ℝ) ≤ |x|}
    | 2 => ({0} : Set ℝ)
  let b₀ : Fin k → Fin 3 → Fin 3 := fun _ _ ↦ 1
  have hE₁_prob : (symWeibullProdMeasure 3).real E₁ =
      (1 - Real.exp (-1)) * Real.exp (-((4 * (k ^ 2 : ℕ) : ℝ) ^ 2)) := by
    rw [measureReal_def, symWeibullProdMeasure_def, Measure.pi_pi]
    have hprod : (∏ i : Fin 3, symWeibullFourMeasure
        (match i with
        | 0 => Set.univ
        | 1 => {x : ℝ | 2 * (k : ℝ) ≤ |x|}
        | 2 => ({0} : Set ℝ))) =
        symWeibullFourMeasure Set.univ * symWeibullFourMeasure {x : ℝ | 2 * (k : ℝ) ≤ |x|} *
          symWeibullFourMeasure ({0} : Set ℝ) := by
      rw [Fin.prod_univ_three]
    rw [hprod, measure_univ, one_mul, ENNReal.toReal_mul, mul_comm]
    have h2k : {x : ℝ | 2 * (k : ℝ) ≤ |x|} = {x : ℝ | Real.sqrt ((4 * k ^ 2 : ℕ) : ℝ) ≤ |x|} := by
      ext x
      have hsq : Real.sqrt ((4 * k ^ 2 : ℕ) : ℝ) = 2 * (k : ℝ) := by
        push_cast
        rw [show (4 : ℝ) * (k : ℝ) ^ 2 = (2 * (k : ℝ)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      simp only [Set.mem_ofPred, hsq]
    rw [← measureReal_def, symWeibullFourMeasure_singleton_zero,
      ← measureReal_def, h2k, symWeibullFourMeasure_tail_eq (4 * k ^ 2)]
    congr 2
    push_cast
    ring
  have hb₀_prob : ν.real ({b₀} : Set (Fin k → Fin 3 → Fin 3)) = (27 : ℝ)⁻¹ ^ k := by
    rw [measureReal_def]
    dsimp only [ν]
    rw [uniformOn_univ, Measure.count_singleton]
    have hcard : Fintype.card (Fin k → Fin 3 → Fin 3) = 27 ^ k := by
      simp [Fintype.card_fin]
    rw [hcard, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, Nat.cast_pow]
    simp [one_div, inv_pow]
  have hprod_prob : ((symWeibullProdMeasure 3).prod ν).real (E₁ ×ˢ {b₀}) =
      ((1 - Real.exp (-1)) * Real.exp (-((4 * (k ^ 2 : ℕ) : ℝ) ^ 2))) * (27 : ℝ)⁻¹ ^ k := by
    rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, hE₁_prob, hb₀_prob]
  have hsub : E₁ ×ˢ {b₀} ⊆
      {z : (Fin 3 → ℝ) × (Fin k → Fin 3 → Fin 3) |
        let εVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ z.1 i)
        let y := linearRegressionData firstUnitColMatrix β εVec
        let βHat := olsEstimator firstUnitColMatrix y
        let cRes := (centeredEstimatedResiduals firstUnitColMatrix y).ofLp
        let βStar : Fin k → EuclideanSpace ℝ (Fin 1) := fun j ↦
          bootstrapParamEstimate firstUnitColMatrix βHat (WithLp.toLp 2 fun i ↦ cRes (z.2 j i))
        (k : ℝ) ≤ wassersteinDist 1
          (paramDist firstUnitColMatrix βHat
            (centeredEmpiricalResidualDist firstUnitColMatrix y))
          (empiricalBootstrapParamDist βStar)} := by
    intro z hz
    rcases Set.mem_prod.mp hz with ⟨hz1, hz2⟩
    have hz2' : z.2 = b₀ := Set.mem_singleton_iff.mp hz2
    have h1 : 2 * (k : ℝ) ≤ |z.1 1| := by
      have := Set.mem_pi.mp hz1 1 (Set.mem_univ 1)
      simpa using this
    have h2 : z.1 2 = 0 := by
      have := Set.mem_pi.mp hz1 2 (Set.mem_univ 2)
      simpa using this
    simp only [Set.mem_ofPred]
    let εVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ z.1 i)
    let y := linearRegressionData firstUnitColMatrix β εVec
    let βHat := olsEstimator firstUnitColMatrix y
    let cRes := (centeredEstimatedResiduals firstUnitColMatrix y).ofLp
    let βStar : Fin k → EuclideanSpace ℝ (Fin 1) := fun j ↦
      bootstrapParamEstimate firstUnitColMatrix βHat (WithLp.toLp 2 fun i ↦ cRes (z.2 j i))
    have hcRes1 : cRes 1 = (2 / 3 : ℝ) * z.1 1 := by
      have hsub1 := estimatedResiduals_sub_eq_neg_projMatrix
        isUnit_det_gramMatrix_firstUnitColMatrix β εVec
      have heHat : estimatedResiduals firstUnitColMatrix y =
          εVec - (projMatrix firstUnitColMatrix).toEuclideanLin εVec := by
        calc estimatedResiduals firstUnitColMatrix y
            = (estimatedResiduals firstUnitColMatrix y - εVec) + εVec :=
              (sub_add_cancel _ _).symm
          _ = -(projMatrix firstUnitColMatrix).toEuclideanLin εVec + εVec := by rw [hsub1]
          _ = εVec - (projMatrix firstUnitColMatrix).toEuclideanLin εVec := by
              rw [add_comm, sub_eq_add_neg]
      have hproj_mat : projMatrix firstUnitColMatrix =
          Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
        ext i j
        rw [projMatrix_def, gramMatrix_firstUnitColMatrix, inv_one, Matrix.mul_one]
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, firstUnitColMatrix_def]
      have hproj_apply : ∀ i : Fin 3, ((projMatrix firstUnitColMatrix).toEuclideanLin εVec).ofLp i =
          if i = 0 then z.1 0 else 0 := fun i ↦ by
        rw [hproj_mat]
        fin_cases i <;>
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, εVec]
      have he0 : (estimatedResiduals firstUnitColMatrix y).ofLp 0 = 0 := by
        rw [heHat, WithLp.ofLp_sub, Pi.sub_apply, hproj_apply 0]; simp [εVec]
      have he1 : (estimatedResiduals firstUnitColMatrix y).ofLp 1 = z.1 1 := by
        rw [heHat, WithLp.ofLp_sub, Pi.sub_apply, hproj_apply 1]; simp [εVec]
      have he2 : (estimatedResiduals firstUnitColMatrix y).ofLp 2 = 0 := by
        rw [heHat, WithLp.ofLp_sub, Pi.sub_apply, hproj_apply 2]; simp [εVec, h2]
      have hmean_e : vectorMean (estimatedResiduals firstUnitColMatrix y) = z.1 1 / 3 := by
        rw [vectorMean_def, Fin.sum_univ_three, he0, he1, he2]
        ring
      dsimp only [cRes]
      rw [centeredEstimatedResiduals_def, centerVector_apply, he1, hmean_e]
      ring
    have hβStar_const : ∀ j : Fin k, βStar j =
        βHat + WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 / 3 : ℝ) * z.1 1) := fun j ↦ by
      dsimp only [βStar]
      rw [hz2']
      have hboot : bootstrapParamEstimate firstUnitColMatrix βHat
          (WithLp.toLp 2 fun i : Fin 3 ↦ cRes (b₀ j i)) =
          βHat + (olsMatrix firstUnitColMatrix).toEuclideanLin
            (WithLp.toLp 2 fun i : Fin 3 ↦ cRes (b₀ j i)) := by
        rw [bootstrapParamEstimate_def, bootstrapData_def,
          olsEstimator_linearRegressionData isUnit_det_gramMatrix_firstUnitColMatrix]
      rw [hboot]
      ext idx
      fin_cases idx
      rw [WithLp.ofLp_add, WithLp.ofLp_add, Pi.add_apply, Pi.add_apply]
      congr 1
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct, olsMatrix_firstUnitColMatrix, Matrix.of_apply, Fin.sum_univ_three,
        ↓reduceIte, Fin.isValue, b₀, hcRes1]
      norm_num
    let pt0 : EuclideanSpace ℝ (Fin 1) := βHat + WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 / 3 : ℝ) * z.1 1)
    have hboot_dirac : empiricalBootstrapParamDist βStar = Measure.dirac pt0 := by
      ext s hs
      rw [empiricalBootstrapParamDist_def, TauCeti.Probability.empiricalFiniteMeasure_apply hs,
        Measure.dirac_apply' _ hs]
      simp only [hβStar_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hk_pos.ne')
        (ENNReal.natCast_ne_top k), one_mul]
    let Fhat := centeredEmpiricalResidualDist firstUnitColMatrix y
    have hFhat_prob : IsProbabilityMeasure Fhat := by
      dsimp only [Fhat]
      rw [centeredEmpiricalResidualDist_def, empiricalResidualDist_def]
      infer_instance
    have hFhat_ae : ∀ᵐ x ∂Fhat, x ∈ (Finset.univ.image cRes : Finset ℝ) := by
      rw [ae_iff]
      dsimp only [Fhat]
      rw [centeredEmpiricalResidualDist_def, empiricalResidualDist_def,
        TauCeti.Probability.empiricalFiniteMeasure_apply (by measurability)]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
      refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
      simp only [Set.mem_ofPred_eq, Finset.mem_image] at hmem
      exact hmem ⟨i, Finset.mem_univ i, rfl⟩
    have hFhat_mom1 : TauCeti.HasFiniteMoment 1 Fhat :=
      TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : ℝ) hFhat_ae
    have hFhat_int : Integrable (id : ℝ → ℝ) Fhat :=
      hFhat_mom1.integrable_of_lipschitzWith LipschitzWith.id
    have hFhat_mean : ∫ x : ℝ, x ∂Fhat = 0 := by
      dsimp only [Fhat]
      rw [centeredEmpiricalResidualDist_def, empiricalResidualDist_def,
        TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      have hsum_cRes : ∑ i : Fin 3, cRes i = 0 := by
        dsimp only [cRes]
        simp_rw [centeredEstimatedResiduals_def, centerVector_apply, vectorMean_def]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      change ((3 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 3, cRes i = 0
      rw [hsum_cRes, mul_zero]
    let PhiFhat := paramDist firstUnitColMatrix βHat Fhat
    have hPhi_prob : IsProbabilityMeasure PhiFhat := by
      dsimp only [PhiFhat]
      rw [paramDist_def]
      have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin 3) ↦
          βHat + (olsMatrix firstUnitColMatrix).toEuclideanLin ε) :=
        continuous_const.add
          (olsMatrix firstUnitColMatrix).toEuclideanLin.continuous_of_finiteDimensional
      exact ⟨by rw [Measure.map_apply hcont.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hPhi_ae : ∀ᵐ b ∂PhiFhat,
        b ∈ Metric.closedBall βHat (‖olsMatrix firstUnitColMatrix‖ *
          (Real.sqrt 3 * Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ |cRes i|))) := by
      let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 3 ↦ |cRes i|)
      have hcRes_le : ∀ i : Fin 3, |cRes i| ≤ M := fun i ↦
        Finset.le_sup' (fun j : Fin 3 ↦ |cRes j|) (Finset.mem_univ i)
      have hFhat_le : ∀ᵐ x ∂Fhat, |x| ≤ M := hFhat_ae.mono fun x hx ↦ by
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
        exact hcRes_le i
      have hpi_ae : ∀ᵐ v ∂(Measure.pi fun _ : Fin 3 ↦ Fhat), ∀ i : Fin 3, |v i| ≤ M := by
        rw [Filter.eventually_all]
        exact fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin 3 ↦ Fhat)
          i).quasiMeasurePreserving.ae hFhat_le
      have hiid_ae : ∀ᵐ ε ∂(iidResidualVecDist 3 Fhat), ‖ε‖ ≤ Real.sqrt 3 * M := by
        rw [iidResidualVecDist_def, ae_map_iff (WithLp.measurable_toLp 2 _).aemeasurable
          (measurableSet_le measurable_norm measurable_const)]
        refine hpi_ae.mono fun v hv ↦ ?_
        have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hcRes_le 0)
        have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 ≤ (Real.sqrt 3 * M) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by norm_num)]
          calc ∑ i : Fin 3, ‖v i‖ ^ 2
              ≤ ∑ _i : Fin 3, M ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                rw [Real.norm_eq_abs]
                exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM_nn] using hv i)
            _ = 3 * M ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
      have hcont : Continuous (fun ε : EuclideanSpace ℝ (Fin 3) ↦
          βHat + (olsMatrix firstUnitColMatrix).toEuclideanLin ε) :=
        continuous_const.add
          (olsMatrix firstUnitColMatrix).toEuclideanLin.continuous_of_finiteDimensional
      dsimp only [PhiFhat]
      rw [paramDist_def, ae_map_iff (p := fun b : EuclideanSpace ℝ (Fin 1) ↦
        b ∈ Metric.closedBall βHat _) hcont.aemeasurable
        Metric.isClosed_closedBall.measurableSet]
      refine hiid_ae.mono fun ε hε ↦ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact ((olsMatrix firstUnitColMatrix).l2_opNorm_mulVec ε).trans
        (mul_le_mul_of_nonneg_left hε (norm_nonneg _))
    have hPhi_mom1 : TauCeti.HasFiniteMoment 1 PhiFhat :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded βHat Metric.isBounded_closedBall hPhi_ae
    have hdirac_mom1 : TauCeti.HasFiniteMoment 1 (Measure.dirac pt0) :=
      TauCeti.hasFiniteMoment_dirac 1 pt0
    have hfin : TauCeti.wassersteinEDist 1 PhiFhat (Measure.dirac pt0) ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hPhi_mom1).mp hdirac_mom1
    have hPhi_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) PhiFhat :=
      hPhi_mom1.integrable_of_lipschitzWith (LipschitzWith.of_dist_le_mul (K := (1 : ℝ≥0))
        fun u v ↦ by
          simp only [NNReal.coe_one, one_mul, dist_eq_norm]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0)
    have hPhi_mean : ∫ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0 ∂PhiFhat = βHat.ofLp 0 := by
      refine integral_paramDist_affine_eq firstUnitColMatrix βHat hFhat_int hFhat_mean
        (fun x ↦ x.ofLp 0) (WithLp.toLp 2 fun _ ↦ 1) fun δ ↦ ?_
      simp [dotProduct]
    have hboot_int : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) (Measure.dirac pt0) :=
      integrable_dirac (by simp)
    have hboot_mean :
        ∫ x : EuclideanSpace ℝ (Fin 1), x.ofLp 0 ∂(Measure.dirac pt0) = pt0.ofLp 0 := by
      rw [integral_dirac]
    have hkr := le_wassersteinDist_one_finOne PhiFhat (Measure.dirac pt0) hPhi_int hboot_int hfin
    rw [hPhi_mean, hboot_mean] at hkr
    have hdiff_eq : |βHat.ofLp 0 - pt0.ofLp 0| = (2 / 3 : ℝ) * |z.1 1| := by
      have hsub_pt : βHat.ofLp 0 - pt0.ofLp 0 = -((2 / 3 : ℝ) * z.1 1) := by
        dsimp only [pt0]
        rw [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp]
        ring
      rw [hsub_pt, abs_neg, abs_mul, abs_of_nonneg (by norm_num)]
    have hk_le : (k : ℝ) ≤ wassersteinDist 1 PhiFhat (Measure.dirac pt0) := by
      calc (k : ℝ) ≤ (4 / 3 : ℝ) * (k : ℝ) := by linarith [hk1]
        _ = (2 / 3 : ℝ) * (2 * (k : ℝ)) := by ring
        _ ≤ (2 / 3 : ℝ) * |z.1 1| := by gcongr
        _ = |βHat.ofLp 0 - pt0.ofLp 0| := hdiff_eq.symm
        _ ≤ wassersteinDist 1 PhiFhat (Measure.dirac pt0) := hkr
    change (k : ℝ) ≤ wassersteinDist 1 PhiFhat (empiricalBootstrapParamDist βStar)
    rw [hboot_dirac]
    exact hk_le
  exact hsep.trans_le (hprod_prob.symm.trans_le (measureReal_mono hsub))

end Papers.arxiv_2112_13932
