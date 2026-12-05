module

public import Papers.arxiv_2104_09726.PolyBernoulliLevel2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytic Poly-Bernoulli Generating Series and Iterated Logarithmic Integrals

This module develops the analytic theory of the level-$2$ polylogarithm function
$\mathrm{Li}_{2, k}(z)$ and poly-Bernoulli generating series $\mathfrak{B}_n^{(k)}$ from Sections 3
and 8 of Takao Komatsu, *Stirling numbers with level $2$ and poly-Bernoulli numbers with level $2$*
(`arXiv:2104.09726`):
* convergent complex and real level-$2$ polylogarithms $\mathrm{Li}_{2, k}(z)$ and their quotient
  $\mathrm{Li}_{2, k}(z) / z$ on the open unit disc, together with the $k = 1$ logarithmic
  evaluation $\mathrm{Li}_{2, 1}(z) = \frac{1}{2} \log \frac{1 + z}{1 - z}$;
* complex holomorphic extension of $\sum_{n=0}^{\infty} \mathfrak{B}_n^{(k)} \frac{z^n}{n!}$ to
  $|z| < \pi / 3$, identification with $\frac{\mathrm{Li}_{2, k}(2\sin(z/2))}{2\sin(z/2)}$ on the
  star-convex domain $\{|z| < \pi/3\} \cap \{|2\sin(z/2)| < 1\}$, and real convergence on
  $|x| < \pi / 3$ (including the $k = 1$ generating function for Bernoulli numbers with level $2$);
* iterated logarithmic integral representation of $\sum_{n=0}^{\infty} \mathfrak{B}_n^{(k)}
  \frac{x^n}{n!}$ for $k \ge 1$ (Theorem `th:iterated`).

## Main declarations

- `complexPolylogLevel2Quot`, `complexPolylogLevel2`, `hasSum_complexPolylogLevel2Quot`,
  `hasSum_complexPolylogLevel2`, `complexPolylogLevel2_one_eq`: complex level-$2$ polylogarithm
  series on $\|z\| < 1$.
- `realPolylogLevel2Quot`, `realPolylogLevel2`, `hasSum_realPolylogLevel2Quot`,
  `hasSum_realPolylogLevel2`, `realPolylogLevel2_one_eq`: real level-$2$ polylogarithm series
  on $|x| < 1$.
- `summable_complex_polyBernoulliLevel2_div_factorial`,
  `hasSum_complex_polyBernoulliLevel2Quot_div_factorial`,
  `hasSum_complex_polyBernoulliLevel2_div_factorial`,
  `hasSum_real_polyBernoulliLevel2Quot_div_factorial`,
  `hasSum_real_polyBernoulliLevel2_div_factorial`,
  `hasSum_real_bernoulliLevel2_div_factorial`: complex and real analytic generating series for
  $\mathfrak{B}_n^{(k)}$.
- `iteratedLevel2LogAux`, `iteratedLevel2LogIntegral`, `hasSum_iteratedLevel2LogIntegral`:
  iterated integral formula (Theorem `th:iterated`, lines 351–358).
- `exists_polyBernoulliAnalytic_witness`: concrete non-vacuity and nontriviality witness.

## Source correspondence

- `main.tex`, Section 3 (lines 320–376): `def:genpolylog`,
  `def:pbel2`, and Theorem `th:iterated`.
- `main.tex`, Section 8 (lines 751–755): `def:bel2` ($k = 1$
  analytic generating series).

## Formalization Notes

None in the statements formalized in this module.
-/

@[expose] public section

open scoped Topology ENNReal NNReal Real

namespace Papers.arxiv_2104_09726

/-! ### Complex and real level-2 polylogarithm functions on the open unit disc -/

private lemma summable_two_mul_add_one_zpow_mul_r_pow (k : ℤ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (2 * (n : ℝ) + 1) ^ (-k) * (r ^ 2) ^ n) := by
  have hr2_norm : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; exact pow_lt_one₀ hr0 hr1 two_ne_zero
  have hbase : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ k.natAbs * (r ^ 2) ^ n) := by
    by_cases hr_zero : r = 0
    · subst hr_zero
      refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      simp [show n ≠ 0 by simpa using hn]
    · have hs := ((summable_pow_mul_geometric_of_norm_lt_one k.natAbs hr2_norm).comp_injective
        Nat.succ_injective).div_const (r ^ 2)
      refine hs.congr fun n ↦ ?_
      dsimp only [Function.comp_def]; rw [pow_succ]; field_simp [hr_zero]
  refine (hbase.mul_left ((2 : ℝ) ^ k.natAbs)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have hpow_nat : (2 * (n : ℝ) + 1) ^ k.natAbs ≤
      (2 : ℝ) ^ k.natAbs * ((n + 1 : ℕ) : ℝ) ^ k.natAbs := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k.natAbs
  have hpow_k : (2 * (n : ℝ) + 1) ^ (-k) ≤ (2 * (n : ℝ) + 1) ^ k.natAbs := by
    by_cases hk0 : 0 ≤ -k
    · rw [show -k = (k.natAbs : ℤ) by omega, zpow_natCast]
    · exact (zpow_le_one_of_nonpos₀ (by linarith) (by omega)).trans (one_le_pow₀ (by linarith))
  calc (2 * (n : ℝ) + 1) ^ (-k) * (r ^ 2) ^ n
      ≤ (2 * (n : ℝ) + 1) ^ k.natAbs * (r ^ 2) ^ n :=
        mul_le_mul_of_nonneg_right hpow_k (pow_nonneg (sq_nonneg r) n)
    _ ≤ ((2 : ℝ) ^ k.natAbs * ((n + 1 : ℕ) : ℝ) ^ k.natAbs) * (r ^ 2) ^ n :=
        mul_le_mul_of_nonneg_right hpow_nat (pow_nonneg (sq_nonneg r) n)
    _ = (2 : ℝ) ^ k.natAbs * (((n + 1 : ℕ) : ℝ) ^ k.natAbs * (r ^ 2) ^ n) := by ring

private lemma summable_two_mul_mul_two_mul_add_one_zpow (k : ℤ) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ (2 * (n : ℝ)) * (2 * (n : ℝ) + 1) ^ (-k) * r ^ (2 * n - 1)) := by
  have hr2_norm : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; exact pow_lt_one₀ hr0.le hr1 two_ne_zero
  have hbase : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (k.natAbs + 1) * (r ^ 2) ^ (n + 1)) :=
    (summable_pow_mul_geometric_of_norm_lt_one (k.natAbs + 1) hr2_norm).comp_injective
      Nat.succ_injective
  rw [← summable_nat_add_iff 1]
  refine (hbase.mul_left ((2 / r) * (3 : ℝ) ^ k.natAbs)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun m ↦ ?_
  have hk_le : (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (-k) ≤
      (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ k.natAbs := by
    by_cases hk0 : 0 ≤ -k
    · rw [show -k = (k.natAbs : ℤ) by omega, zpow_natCast]
    · exact (zpow_le_one_of_nonpos₀ (by linarith) (by omega)).trans (one_le_pow₀ (by linarith))
  have hpow3 : (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ k.natAbs ≤
      (3 : ℝ) ^ k.natAbs * ((m + 1 : ℕ) : ℝ) ^ k.natAbs := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k.natAbs
  have hr_pow : r ^ (2 * (m + 1) - 1) = (r ^ 2) ^ (m + 1) / r := by
    rw [eq_div_iff hr0.ne', ← pow_succ, show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega, pow_mul]
  rw [hr_pow]
  calc (2 * ((m + 1 : ℕ) : ℝ)) * (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ (-k) * ((r ^ 2) ^ (m + 1) / r)
      ≤ (2 * ((m + 1 : ℕ) : ℝ)) * ((3 : ℝ) ^ k.natAbs * ((m + 1 : ℕ) : ℝ) ^ k.natAbs) *
          ((r ^ 2) ^ (m + 1) / r) := by
        gcongr; exact hk_le.trans hpow3
    _ = ((2 / r) * (3 : ℝ) ^ k.natAbs) *
          (((m + 1 : ℕ) : ℝ) ^ (k.natAbs + 1) * (r ^ 2) ^ (m + 1)) := by
        rw [pow_succ']; ring

/-- Quotient level-$2$ complex polylogarithm function
$\frac{\mathrm{Li}_{2, k}(z)}{z} = \sum_{n=0}^{\infty} \frac{z^{2n}}{(2n + 1)^k}$. -/
noncomputable def complexPolylogLevel2Quot (k : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (2 * n) / ((2 * (n : ℂ) + 1) ^ k)

/-- Unfolding identity for `complexPolylogLevel2Quot`. -/
theorem complexPolylogLevel2Quot_def (k : ℤ) (z : ℂ) :
    complexPolylogLevel2Quot k z = ∑' n : ℕ, z ^ (2 * n) / ((2 * (n : ℂ) + 1) ^ k) := rfl

/-- Evaluation of `complexPolylogLevel2Quot` at $0$. -/
@[simp]
theorem complexPolylogLevel2Quot_zero (k : ℤ) : complexPolylogLevel2Quot k 0 = 1 := by
  rw [complexPolylogLevel2Quot_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- Complex level-$2$ polylogarithm function
$\mathrm{Li}_{2, k}(z) = \sum_{n=0}^{\infty} \frac{z^{2n + 1}}{(2n + 1)^k}$
(Section 3, line 322). -/
noncomputable def complexPolylogLevel2 (k : ℤ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) ^ k)

/-- Unfolding identity for `complexPolylogLevel2`. -/
theorem complexPolylogLevel2_def (k : ℤ) (z : ℂ) :
    complexPolylogLevel2 k z = ∑' n : ℕ, z ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) ^ k) := rfl

/-- Evaluation of `complexPolylogLevel2` at $0$. -/
@[simp]
theorem complexPolylogLevel2_zero (k : ℤ) : complexPolylogLevel2 k 0 = 0 := by
  simp [complexPolylogLevel2_def]

/-- Factorization $\mathrm{Li}_{2, k}(z) = z \cdot \frac{\mathrm{Li}_{2, k}(z)}{z}$ on $\mathbb{C}$.
-/
theorem complexPolylogLevel2_eq_mul_complexPolylogLevel2Quot (k : ℤ) (z : ℂ) :
    complexPolylogLevel2 k z = z * complexPolylogLevel2Quot k z := by
  rw [complexPolylogLevel2_def, complexPolylogLevel2Quot_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [pow_succ', mul_div_assoc]

/-- Absolute summability of the defining series of `complexPolylogLevel2Quot` on $\|z\| < 1$. -/
theorem summable_norm_complexPolylogLevel2Quot (k : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ ‖z ^ (2 * n) / ((2 * (n : ℂ) + 1) ^ k)‖) := by
  refine (summable_two_mul_add_one_zpow_mul_r_pow k (norm_nonneg z) hz).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  have hcast : 2 * (n : ℂ) + 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [norm_div, norm_pow, hcast, ← Complex.ofReal_zpow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (zpow_pos (by positivity) k), div_eq_mul_inv, ← zpow_neg, ← pow_mul,
    mul_comm 2 n, pow_mul, mul_comm]

/-- Convergence of `complexPolylogLevel2Quot` on the open unit disc $\|z\| < 1$. -/
theorem hasSum_complexPolylogLevel2Quot (k : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ (2 * n) / ((2 * (n : ℂ) + 1) ^ k)) (complexPolylogLevel2Quot k z) :=
  (summable_norm_complexPolylogLevel2Quot k hz).of_norm.hasSum

/-- Convergence of `complexPolylogLevel2` on the open unit disc $\|z\| < 1$. -/
theorem hasSum_complexPolylogLevel2 (k : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ z ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) ^ k)) (complexPolylogLevel2 k z) := by
  have h := (hasSum_complexPolylogLevel2Quot k hz).mul_left z
  rw [← complexPolylogLevel2_eq_mul_complexPolylogLevel2Quot] at h
  exact h.congr_fun fun n ↦ by rw [pow_succ', mul_div_assoc]

/-- Derivative identity $\frac{d}{dz} \mathrm{Li}_{2, k}(z) = \frac{\mathrm{Li}_{2, k-1}(z)}{z}$
on the open unit disc $\|z\| < 1$ (Section 3, line 362). -/
theorem hasDerivAt_complexPolylogLevel2 (k : ℤ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (complexPolylogLevel2 k) (complexPolylogLevel2Quot (k - 1) z) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 ≤ r := (norm_nonneg z).trans_lt hzr |>.le
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := by simpa using (norm_nonneg z).trans_lt hzr
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) ↦ w ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) ^ k))
    (g' := fun (n : ℕ) (w : ℂ) ↦ w ^ (2 * n) / ((2 * (n : ℂ) + 1) ^ (k - 1)))
    (summable_two_mul_add_one_zpow_mul_r_pow (k - 1) hr0 hr1) Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun n w _ ↦ by
      convert (hasDerivAt_pow (2 * n + 1) w).div_const ((2 * (n : ℂ) + 1) ^ k) using 1
      have h2n : 2 * (n : ℂ) + 1 ≠ 0 := by
        have : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
        exact_mod_cast this.ne'
      rw [show (2 * n + 1 : ℕ) - 1 = 2 * n by omega, zpow_sub₀ h2n, zpow_one]
      push_cast; field_simp [h2n])
    (fun n w hw ↦ by
      have hw_r : ‖w‖ ≤ r := (by simpa using hw : ‖w‖ < r).le
      have hcast : 2 * (n : ℂ) + 1 = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      have hpos : 0 < (2 * (n : ℝ) + 1) ^ (k - 1) := zpow_pos (by positivity) (k - 1)
      have hsq : ‖w‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg w]
      rw [norm_div, norm_pow, hcast, ← Complex.ofReal_zpow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos, div_eq_mul_inv, ← zpow_neg, mul_comm (‖w‖ ^ (2 * n))]
      exact mul_le_mul_of_nonneg_left
        (by rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hsq n) (by positivity))
    h0_mem (hasSum_complexPolylogLevel2 k (z := (0 : ℂ)) (by norm_num)).summable
    (by simpa using hzr)
  have hfn : (fun w : ℂ ↦ ∑' n : ℕ, w ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) ^ k)) =
      complexPolylogLevel2 k := funext fun w ↦ (complexPolylogLevel2_def k w).symm
  rw [hfn, ← complexPolylogLevel2Quot_def] at hderiv
  exact hderiv

/-- Complex differentiability of `complexPolylogLevel2Quot k` on the open unit disc. -/
theorem differentiableOn_complexPolylogLevel2Quot (k : ℤ) :
    DifferentiableOn ℂ (complexPolylogLevel2Quot k) (Metric.ball 0 1) := by
  intro z hz
  obtain ⟨r, hzr, hr1⟩ := exists_between (by simpa using hz : ‖z‖ < 1)
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) ↦ w ^ (2 * n) / ((2 * (n : ℂ) + 1) ^ k))
    (g' := fun (n : ℕ) (w : ℂ) ↦
      (2 * (n : ℂ)) * w ^ (2 * n - 1) / ((2 * (n : ℂ) + 1) ^ k))
    (summable_two_mul_mul_two_mul_add_one_zpow k hr0 hr1) Metric.isOpen_ball
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun n w _ ↦ by
      cases n with
      | zero => simpa using hasDerivAt_const w (1 : ℂ)
      | succ n =>
        convert (hasDerivAt_pow (2 * (n + 1)) w).div_const
          ((2 * ((n + 1 : ℕ) : ℂ) + 1) ^ k) using 1
        push_cast; ring)
    (fun n w hw ↦ by
      cases n with
      | zero => simp
      | succ n =>
        have hw_r : ‖w‖ ≤ r := (by simpa using hw : ‖w‖ < r).le
        have hcast : 2 * ((n + 1 : ℕ) : ℂ) + 1 = ((2 * ((n + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) := by
          push_cast; rfl
        have hpos : 0 < (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ k := zpow_pos (by positivity) k
        have hnum : ‖2 * ((n + 1 : ℕ) : ℂ)‖ = 2 * ((n + 1 : ℕ) : ℝ) := by
          rw [show (2 : ℂ) * ((n + 1 : ℕ) : ℂ) = ((2 * (n + 1) : ℕ) : ℂ) by push_cast; ring,
            Complex.norm_natCast]
          push_cast; ring
        rw [norm_div, norm_mul, hnum, norm_pow, hcast, ← Complex.ofReal_zpow, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hpos, div_eq_mul_inv, ← zpow_neg]
        calc 2 * ((n + 1 : ℕ) : ℝ) * ‖w‖ ^ (2 * (n + 1) - 1) *
              (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ (-k)
            ≤ 2 * ((n + 1 : ℕ) : ℝ) * r ^ (2 * (n + 1) - 1) *
                (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ (-k) := by gcongr
          _ = 2 * ((n + 1 : ℕ) : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) + 1) ^ (-k) *
                r ^ (2 * (n + 1) - 1) := by ring)
    (by simpa using hr0) (hasSum_complexPolylogLevel2Quot k (z := (0 : ℂ)) (by norm_num)).summable
    (by simpa using hzr)
  have hfn : (fun w : ℂ ↦ ∑' n : ℕ, w ^ (2 * n) / ((2 * (n : ℂ) + 1) ^ k)) =
      complexPolylogLevel2Quot k := funext fun w ↦ (complexPolylogLevel2Quot_def k w).symm
  rw [hfn] at hderiv
  exact hderiv.differentiableAt.differentiableWithinAt

/-- For $\|z\| < 1$, $\frac{1 + z}{1 - z}$ lies in `Complex.slitPlane`. -/
theorem one_add_div_one_sub_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) :
    (1 + z) / (1 - z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have h1z : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := (sub_eq_zero.mp h).symm
    have hnorm : ‖z‖ = 1 := by simp [this]
    linarith
  have hre : 0 < ((1 + z) / (1 - z)).re := by
    rw [Complex.div_re, ← add_div]
    have hlt1 : ‖z‖ * ‖z‖ < 1 := by
      simpa only [mul_one] using mul_self_lt_mul_self (norm_nonneg z) hz
    have hsq : z.re * z.re + z.im * z.im < 1 := by
      simpa only [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq] using hlt1
    have hnum : 0 < (1 + z).re * (1 - z).re + (1 + z).im * (1 - z).im := by
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
        Complex.sub_im, zero_add, zero_sub]
      nlinarith
    exact div_pos hnum (Complex.normSq_pos.mpr h1z)
  exact Or.inl hre

private lemma log_one_add_div_one_sub_eq_sub {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.log ((1 + z) / (1 - z)) = Complex.log (1 + z) - Complex.log (1 - z) := by
  let f : ℂ → ℂ := fun w ↦
    Complex.log ((1 + w) / (1 - w)) - (Complex.log (1 + w) - Complex.log (1 - w))
  have hderiv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f 0 w := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have h1p : 1 + w ∈ Complex.slitPlane := Complex.mem_slitPlane_of_norm_lt_one hw1
    have h1m : 1 - w ∈ Complex.slitPlane := by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw1)
    have h1p_ne : 1 + w ≠ 0 := Complex.slitPlane_ne_zero h1p
    have h1m_ne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero h1m
    have hp : HasDerivAt (fun t : ℂ ↦ 1 + t) 1 w := by
      simpa using (hasDerivAt_const w (1 : ℂ)).fun_add (hasDerivAt_id w)
    have hm : HasDerivAt (fun t : ℂ ↦ 1 - t) (-1) w := by
      simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_id w)
    have hquot : HasDerivAt (fun t : ℂ ↦ (1 + t) / (1 - t))
        ((1 * (1 - w) - (1 + w) * (-1)) / (1 - w) ^ 2) w := hp.div hm h1m_ne
    have hL := HasDerivAt.clog hquot (one_add_div_one_sub_mem_slitPlane hw1)
    have hR := (HasDerivAt.clog hp h1p).fun_sub (HasDerivAt.clog hm h1m)
    convert hL.fun_sub hR using 1
    field_simp [h1p_ne, h1m_ne]; ring
  have hconst := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hderiv w hw).deriv) (by simpa using hz) (Metric.mem_ball_self zero_lt_one)
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hconst
  exact sub_eq_zero.mp hconst

/-- Closed-form logarithmic evaluation on $\|z\| < 1$:
$\mathrm{Li}_{2, 1}(z) = \frac{1}{2} \log \frac{1 + z}{1 - z}$. -/
theorem complexPolylogLevel2_one_eq {z : ℂ} (hz : ‖z‖ < 1) :
    complexPolylogLevel2 1 z = (1 / 2 : ℂ) * Complex.log ((1 + z) / (1 - z)) := by
  let f : ℂ → ℂ := fun w ↦ complexPolylogLevel2 1 w - (1 / 2 : ℂ) * Complex.log ((1 + w) / (1 - w))
  have hderiv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt f 0 w := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := by simpa using hw
    have hd1 := hasDerivAt_complexPolylogLevel2 1 hw1
    have hw2 : ‖w ^ 2‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg w) hw1 two_ne_zero
    have hgeom : HasSum (fun n : ℕ ↦ (w ^ 2) ^ n) ((1 - w ^ 2)⁻¹) :=
      hasSum_geometric_of_norm_lt_one hw2
    have hq0 : complexPolylogLevel2Quot (1 - 1) w = (1 - w ^ 2)⁻¹ := by
      rw [sub_self, complexPolylogLevel2Quot_def]
      refine (hgeom.congr_fun fun n ↦ ?_).tsum_eq
      rw [zpow_zero, div_one, ← pow_mul, mul_comm]
    rw [hq0] at hd1
    have h1p_ne : 1 + w ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hw1)
    have h1m_ne : 1 - w ≠ 0 := Complex.slitPlane_ne_zero (by
      simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (by simpa using hw1))
    have hsq_ne : 1 - w ^ 2 ≠ 0 := by
      rw [show 1 - w ^ 2 = (1 + w) * (1 - w) by ring]; exact mul_ne_zero h1p_ne h1m_ne
    have hp : HasDerivAt (fun t : ℂ ↦ 1 + t) 1 w := by
      simpa using (hasDerivAt_const w (1 : ℂ)).fun_add (hasDerivAt_id w)
    have hm : HasDerivAt (fun t : ℂ ↦ 1 - t) (-1) w := by
      simpa using (hasDerivAt_const w (1 : ℂ)).fun_sub (hasDerivAt_id w)
    have hquot : HasDerivAt (fun t : ℂ ↦ (1 + t) / (1 - t))
        ((1 * (1 - w) - (1 + w) * (-1)) / (1 - w) ^ 2) w := hp.div hm h1m_ne
    have hlog :=
      (HasDerivAt.clog hquot (one_add_div_one_sub_mem_slitPlane hw1)).const_mul (1 / 2 : ℂ)
    convert hd1.fun_sub hlog using 1
    field_simp [h1p_ne, h1m_ne, hsq_ne]; ring
  have hconst := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun w hw ↦ (hderiv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hderiv w hw).deriv) (by simpa using hz) (Metric.mem_ball_self zero_lt_one)
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hconst; exact sub_eq_zero.mp hconst

/-- Real quotient level-$2$ polylogarithm function
$\frac{\mathrm{Li}_{2, k}(x)}{x} = \sum_{n=0}^{\infty} \frac{x^{2n}}{(2n + 1)^k}$. -/
noncomputable def realPolylogLevel2Quot (k : ℤ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (2 * n) / ((2 * (n : ℝ) + 1) ^ k)

/-- Unfolding identity for `realPolylogLevel2Quot`. -/
theorem realPolylogLevel2Quot_def (k : ℤ) (x : ℝ) :
    realPolylogLevel2Quot k x = ∑' n : ℕ, x ^ (2 * n) / ((2 * (n : ℝ) + 1) ^ k) := rfl

/-- Evaluation of `realPolylogLevel2Quot` at $0$. -/
@[simp]
theorem realPolylogLevel2Quot_zero (k : ℤ) : realPolylogLevel2Quot k 0 = 1 := by
  rw [realPolylogLevel2Quot_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- Real level-$2$ polylogarithm function
$\mathrm{Li}_{2, k}(x) = \sum_{n=0}^{\infty} \frac{x^{2n + 1}}{(2n + 1)^k}$
(Section 3, line 322). -/
noncomputable def realPolylogLevel2 (k : ℤ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) ^ k)

/-- Unfolding identity for `realPolylogLevel2`. -/
theorem realPolylogLevel2_def (k : ℤ) (x : ℝ) :
    realPolylogLevel2 k x = ∑' n : ℕ, x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) ^ k) := rfl

/-- Evaluation of `realPolylogLevel2` at $0$. -/
@[simp]
theorem realPolylogLevel2_zero (k : ℤ) : realPolylogLevel2 k 0 = 0 := by
  simp [realPolylogLevel2_def]

/-- Factorization $\mathrm{Li}_{2, k}(x) = x \cdot \frac{\mathrm{Li}_{2, k}(x)}{x}$ on $\mathbb{R}$.
-/
theorem realPolylogLevel2_eq_mul_realPolylogLevel2Quot (k : ℤ) (x : ℝ) :
    realPolylogLevel2 k x = x * realPolylogLevel2Quot k x := by
  rw [realPolylogLevel2_def, realPolylogLevel2Quot_def, ← tsum_mul_left]
  exact tsum_congr fun n ↦ by rw [pow_succ', mul_div_assoc]

/-- Real and complex quotient level-$2$ polylogarithms agree on $\mathbb{R}$. -/
theorem realPolylogLevel2Quot_eq_re (k : ℤ) (x : ℝ) :
    realPolylogLevel2Quot k x = (complexPolylogLevel2Quot k (x : ℂ)).re := by
  have hcast : ∀ n : ℕ, ((x : ℂ) ^ (2 * n) / ((2 * (n : ℂ) + 1) ^ k)) =
      ((x ^ (2 * n) / ((2 * (n : ℝ) + 1) ^ k) : ℝ) : ℂ) := fun n ↦ by push_cast; rfl
  simp only [realPolylogLevel2Quot_def, complexPolylogLevel2Quot_def, hcast]
  by_cases hs : Summable (fun n : ℕ ↦ x ^ (2 * n) / ((2 * (n : ℝ) + 1) ^ k))
  · exact (congrArg Complex.re (Complex.hasSum_ofReal.mpr hs.hasSum).tsum_eq).symm
  · have hns : ¬ Summable (fun n : ℕ ↦ ((x ^ (2 * n) / ((2 * (n : ℝ) + 1) ^ k) : ℝ) : ℂ)) :=
      fun h ↦ hs (Complex.summable_ofReal.mp h)
    rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hns, Complex.zero_re]

private lemma realPolylogLevel2_eq_re (k : ℤ) (x : ℝ) :
    realPolylogLevel2 k x = (complexPolylogLevel2 k (x : ℂ)).re := by
  rw [realPolylogLevel2_eq_mul_realPolylogLevel2Quot,
    complexPolylogLevel2_eq_mul_complexPolylogLevel2Quot,
    Complex.re_ofReal_mul, realPolylogLevel2Quot_eq_re]

/-- Convergence of `realPolylogLevel2Quot` for $|x| < 1$. -/
theorem hasSum_realPolylogLevel2Quot (k : ℤ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (2 * n) / ((2 * (n : ℝ) + 1) ^ k)) (realPolylogLevel2Quot k x) := by
  rw [realPolylogLevel2Quot_eq_re]
  have hre := Complex.hasSum_re
    (hasSum_complexPolylogLevel2Quot k (z := (x : ℂ)) (by simpa using hx))
  refine hre.congr_fun fun n ↦ ?_
  have hcast : ((x : ℂ) ^ (2 * n) / ((2 * (n : ℂ) + 1) ^ k)) =
      ((x ^ (2 * n) / ((2 * (n : ℝ) + 1) ^ k) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Convergence of `realPolylogLevel2` for $|x| < 1$. -/
theorem hasSum_realPolylogLevel2 (k : ℤ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (2 * n + 1) / ((2 * (n : ℝ) + 1) ^ k)) (realPolylogLevel2 k x) := by
  have h := (hasSum_realPolylogLevel2Quot k hx).mul_left x
  rw [← realPolylogLevel2_eq_mul_realPolylogLevel2Quot] at h
  exact h.congr_fun fun n ↦ by rw [pow_succ', mul_div_assoc]

/-- Closed-form logarithmic evaluation on $|x| < 1$:
$\mathrm{Li}_{2, 1}(x) = \frac{1}{2} \log \frac{1 + x}{1 - x}$. -/
theorem realPolylogLevel2_one_eq {x : ℝ} (hx : |x| < 1) :
    realPolylogLevel2 1 x = (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) := by
  have hlog := Real.hasSum_log_sub_log_of_abs_lt_one hx
  have hx1p : 0 < 1 + x := by linarith [(abs_lt.mp hx).1]
  have hx1m : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hhalf := hlog.mul_left (1 / 2 : ℝ)
  rw [← Real.log_div hx1p.ne' hx1m.ne'] at hhalf
  refine (hasSum_realPolylogLevel2 1 hx).unique (hhalf.congr_fun fun n ↦ by rw [zpow_one]; ring)

private lemma hasDerivAt_realPolylogLevel2 (k : ℤ) {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (realPolylogLevel2 k) (realPolylogLevel2Quot (k - 1) x) x := by
  have hC := (hasDerivAt_complexPolylogLevel2 k (z := (x : ℂ)) (by simpa using hx)).comp_ofReal
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hC
  convert hre using 1
  · ext t; exact realPolylogLevel2_eq_re k t
  · rw [Complex.reCLM_apply, ← realPolylogLevel2Quot_eq_re]

private lemma continuousOn_realPolylogLevel2Quot (k : ℤ) :
    ContinuousOn (realPolylogLevel2Quot k) (Metric.ball 0 1) := by
  have hC := (differentiableOn_complexPolylogLevel2Quot k).continuousOn
  have hcomp : ContinuousOn (fun t : ℝ ↦ (complexPolylogLevel2Quot k (t : ℂ)).re)
      (Metric.ball 0 1) :=
    Complex.continuous_re.continuousOn.comp
      (hC.comp Complex.continuous_ofReal.continuousOn fun t ht ↦ by simpa using ht)
      (fun _ _ ↦ Set.mem_univ _)
  exact hcomp.congr fun t _ ↦ realPolylogLevel2Quot_eq_re k t

/-! ### Complex and real analytic generating series for $\mathfrak{B}_n^{(k)}$ -/

private lemma hasDerivAt_two_mul_sin_half_complex (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) (Complex.cos (z / 2)) z := by
  have hd : HasDerivAt (fun w : ℂ ↦ w / 2) (1 / 2 : ℂ) z := (hasDerivAt_id z).div_const (2 : ℂ)
  have hc := (HasDerivAt.comp z (Complex.hasDerivAt_sin (z / 2)) hd).const_mul (2 : ℂ)
  exact hc.congr_deriv (by ring)

private lemma hasDerivAt_two_mul_sin_half_real (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * Real.sin (t / 2)) (Real.cos (x / 2)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2 : ℝ) x := (hasDerivAt_id x).div_const (2 : ℝ)
  have hc := (HasDerivAt.comp x (Real.hasDerivAt_sin (x / 2)) hd).const_mul (2 : ℝ)
  exact hc.congr_deriv (by ring)

private lemma complex_sin_add_mul_I_decomp (z : ℂ) :
    (Complex.sin z).re = Real.sin z.re * Real.cosh z.im ∧
      (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
  have h : Complex.sin z =
      Complex.sin (z.re : ℂ) * Complex.cosh (z.im : ℂ) +
        Complex.cos (z.re : ℂ) * Complex.sinh (z.im : ℂ) * Complex.I := by
    calc Complex.sin z = Complex.sin ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by
          rw [Complex.re_add_im]
      _ = _ := Complex.sin_add_mul_I (z.re : ℂ) (z.im : ℂ)
  rw [h]
  simp [Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
    Complex.cosh_ofReal_re, Complex.cosh_ofReal_im, Complex.sinh_ofReal_re, Complex.sinh_ofReal_im]

private lemma norm_two_mul_sin_half_sq (z : ℂ) :
    ‖2 * Complex.sin (z / 2)‖ ^ 2 =
      4 * (Real.sin (z.re / 2) ^ 2 + Real.sinh (z.im / 2) ^ 2) := by
  have hde := complex_sin_add_mul_I_decomp (z / 2)
  rw [norm_mul, Complex.norm_ofNat, mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    hde.1, hde.2]
  have hre : (z / 2).re = z.re / 2 := by simp
  have him : (z / 2).im = z.im / 2 := by simp
  have hcosh : Real.cosh (z.im / 2) ^ 2 = 1 + Real.sinh (z.im / 2) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (z.im / 2)]
  have hcos : Real.cos (z.re / 2) ^ 2 = 1 - Real.sin (z.re / 2) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (z.re / 2)]
  rw [hre, him]; nlinarith

private lemma sinh_quarter_lt : Real.sinh (1 / 4 : ℝ) < 7 / 24 := by
  have hexp_pow : Real.exp (1 / 4 : ℝ) ^ 4 < (4 / 3 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num; exact Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_pos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  have hexp_lt : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    by_contra hge
    push Not at hge
    linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4 / 3) hge 4]
  have hinv_gt : 3 / 4 < (Real.exp (1 / 4 : ℝ))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hexp_pos]; linarith
  rw [Real.sinh_eq, Real.exp_neg]; linarith

private lemma two_sinh_half_lt_one_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    2 * Real.sinh (‖z‖ / 2) < 1 := by
  have hle : Real.sinh (‖z‖ / 2) ≤ Real.sinh (1 / 4 : ℝ) :=
    Real.sinh_le_sinh.mpr (by linarith)
  linarith [sinh_quarter_lt]

private lemma two_mul_sin_half_norm_lt_one_of_norm_lt_half {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    ‖2 * Complex.sin (z / 2)‖ < 1 := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hre : |z.re / 2| < 1 / 4 := by
    have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    rw [abs_div, abs_of_pos h2pos]; linarith
  have him : |z.im / 2| < 1 / 4 := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [abs_div, abs_of_pos h2pos]; linarith
  have hsin_sq : Real.sin (z.re / 2) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    have h1 : |Real.sin (z.re / 2)| ≤ 1 / 4 := Real.abs_sin_le_abs.trans hre.le
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsinh_sq : Real.sinh (z.im / 2) ^ 2 < (7 / 24 : ℝ) ^ 2 := by
    have h1 : |Real.sinh (z.im / 2)| < 7 / 24 := by
      rw [Real.abs_sinh]; exact (Real.sinh_le_sinh.mpr him.le).trans_lt sinh_quarter_lt
    simpa [sq_abs] using pow_lt_pow_left₀ h1 (abs_nonneg _) (by decide : 2 ≠ 0)
  have hsq : ‖2 * Complex.sin (z / 2)‖ ^ 2 < 1 ^ 2 := by
    rw [norm_two_mul_sin_half_sq]; linarith
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

private lemma hasSum_major_stirlingSecondLevel_col (m : ℕ) (r : ℝ) :
    HasSum (fun n : ℕ ↦
        if m ≤ n then
          ((2 * m).factorial : ℝ) / ((2 * n).factorial : ℝ) *
            (stirlingSecondLevel 2 n m : ℝ) * r ^ (2 * n)
        else 0)
      ((2 * Real.sinh (r / 2)) ^ (2 * m)) := by
  have hsI := complex_hasSum_two_mul_sin_half_pow_two_mul m (Complex.I * (r : ℂ))
  have hIpow_lim : (2 * Complex.sin ((Complex.I * (r : ℂ)) / 2)) ^ (2 * m) =
      ((-1 : ℂ) ^ m * (((2 * Real.sinh (r / 2) : ℝ) ^ (2 * m) : ℝ) : ℂ)) := by
    have hmul : (Complex.I * (r : ℂ)) / 2 = (((r / 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.sin_mul_I, ← Complex.ofReal_sinh]
    have hfac : 2 * (((Real.sinh (r / 2) : ℝ) : ℂ) * Complex.I) =
        Complex.I * (((2 * Real.sinh (r / 2) : ℝ) : ℂ)) := by push_cast; ring
    rw [hfac, mul_pow, pow_mul, Complex.I_sq]; push_cast; ring
  have hsI_pos : HasSum (fun j : ℕ ↦
      ((2 * m).factorial : ℝ) / ((2 * (j + m)).factorial : ℝ) *
        (stirlingSecondLevel 2 (j + m) m : ℝ) * r ^ (2 * (j + m)))
      ((2 * Real.sinh (r / 2)) ^ (2 * m)) := by
    have hmul := Complex.hasSum_re (hsI.mul_left ((-1 : ℂ) ^ m))
    rw [hIpow_lim, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
      Complex.ofReal_re] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    have hIpow : (Complex.I * (r : ℂ)) ^ (2 * (j + m)) =
        (-1 : ℂ) ^ (j + m) * ((r : ℂ) ^ (2 * (j + m))) := by
      rw [mul_pow, pow_mul, Complex.I_sq]
    have hsign : (-1 : ℂ) ^ m * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (j + m) = 1 := by
      rw [← pow_add, ← pow_add, show m + j + (j + m) = 2 * (j + m) by omega, pow_mul,
        neg_one_sq, one_pow]
    have hterm : (-1 : ℂ) ^ m * ((-1 : ℂ) ^ j * ((2 * m).factorial : ℂ) /
          ((2 * (j + m)).factorial : ℂ) * (stirlingSecondLevel 2 (j + m) m : ℂ) *
          (Complex.I * (r : ℂ)) ^ (2 * (j + m))) =
        ((((2 * m).factorial : ℝ) / ((2 * (j + m)).factorial : ℝ) *
          (stirlingSecondLevel 2 (j + m) m : ℝ) * r ^ (2 * (j + m)) : ℝ) : ℂ) := by
      rw [hIpow]
      calc (-1 : ℂ) ^ m * ((-1 : ℂ) ^ j * ((2 * m).factorial : ℂ) /
              ((2 * (j + m)).factorial : ℂ) * (stirlingSecondLevel 2 (j + m) m : ℂ) *
              ((-1 : ℂ) ^ (j + m) * ((r : ℂ) ^ (2 * (j + m)))))
          = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ j * (-1 : ℂ) ^ (j + m)) *
              (((2 * m).factorial : ℂ) / ((2 * (j + m)).factorial : ℂ) *
                (stirlingSecondLevel 2 (j + m) m : ℂ) * ((r : ℂ) ^ (2 * (j + m)))) := by ring
        _ = _ := by rw [hsign, one_mul]; push_cast; rfl
    rw [hterm, Complex.ofReal_re]
  rw [← hasSum_nat_add_iff' m]
  have hpre : ∑ i ∈ Finset.range m,
      (if m ≤ i then
        ((2 * m).factorial : ℝ) / ((2 * i).factorial : ℝ) *
          (stirlingSecondLevel 2 i m : ℝ) * r ^ (2 * i)
      else 0) = 0 := Finset.sum_eq_zero fun i hi ↦ by
    rw [ite_eq_right (by rw [Finset.mem_range] at hi; omega)]
  rw [hpre, sub_zero]
  refine hsI_pos.congr_fun fun j ↦ ?_
  rw [ite_eq_left (by omega : m ≤ j + m)]

private lemma complex_hasSum_polyBernoulliLevel2Quot_ball_half (k : ℤ) {z : ℂ}
    (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 k n : ℂ) * z ^ n / (n.factorial : ℂ))
      (complexPolylogLevel2Quot k (2 * Complex.sin (z / 2))) := by
  let g (n m : ℕ) : ℂ :=
    if m ≤ n then
      (stirlingSecondLevel 2 n m : ℂ) * (-1 : ℂ) ^ (n - m) *
        ((2 * m).factorial : ℂ) / ((2 * (m : ℂ) + 1) ^ k) *
        z ^ (2 * n) / ((2 * n).factorial : ℂ)
    else 0
  let major (n m : ℕ) : ℝ :=
    if m ≤ n then
      (2 * (m : ℝ) + 1) ^ (-k) *
        (((2 * m).factorial : ℝ) / ((2 * n).factorial : ℝ) *
          (stirlingSecondLevel 2 n m : ℝ) * ‖z‖ ^ (2 * n))
    else 0
  have hnorm_le : ∀ n m : ℕ, ‖g n m‖ ≤ major n m := fun n m ↦ by
    dsimp only [g, major]
    split_ifs with hmn
    · have hcast : 2 * (m : ℂ) + 1 = ((2 * (m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
      have hpos_m : 0 < (2 * (m : ℝ) + 1) ^ k := zpow_pos (by positivity) k
      have hdiv_rew : (stirlingSecondLevel 2 n m : ℂ) * (-1 : ℂ) ^ (n - m) *
            ((2 * m).factorial : ℂ) / ((2 * (m : ℂ) + 1) ^ k) *
            z ^ (2 * n) / ((2 * n).factorial : ℂ) =
          ((stirlingSecondLevel 2 n m : ℂ) * (-1 : ℂ) ^ (n - m) *
            ((2 * m).factorial : ℂ) * z ^ (2 * n)) /
            (((2 * (m : ℂ) + 1) ^ k) * ((2 * n).factorial : ℂ)) := by ring
      rw [hdiv_rew, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_neg,
        norm_one, one_pow, mul_one, Complex.norm_natCast, Complex.norm_natCast,
        Complex.norm_natCast, hcast, ← Complex.ofReal_zpow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hpos_m, div_eq_mul_inv, mul_inv, ← zpow_neg]
      apply le_of_eq; ring
    · simp
  have hcol_major : ∀ m : ℕ,
      HasSum (fun n : ℕ ↦ major n m)
        ((2 * (m : ℝ) + 1) ^ (-k) * (2 * Real.sinh (‖z‖ / 2)) ^ (2 * m)) := fun m ↦ by
    refine ((hasSum_major_stirlingSecondLevel_col m ‖z‖).mul_left
      ((2 * (m : ℝ) + 1) ^ (-k))).congr_fun fun n ↦ ?_
    dsimp only [major]; split_ifs <;> ring
  have hsum_prod : Summable (Function.uncurry g) := by
    have hsum_major : Summable (Function.uncurry fun m n ↦ major n m) := by
      refine (summable_prod_of_nonneg fun p ↦ by
        dsimp only [Function.uncurry, major]; split_ifs <;> positivity).mpr
        ⟨fun m ↦ (hcol_major m).summable, ?_⟩
      refine (summable_two_mul_add_one_zpow_mul_r_pow k
        (mul_nonneg zero_le_two (Real.sinh_nonneg_iff.mpr (by positivity)))
        (two_sinh_half_lt_one_of_norm_lt_half hz)).congr fun m ↦ ?_
      dsimp only [Function.uncurry]; rw [(hcol_major m).tsum_eq, pow_mul]
    have hsum_swap : Summable (fun p : ℕ × ℕ ↦ g p.2 p.1) :=
      (hsum_major.of_norm_bounded fun p ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hnorm_le p.2 p.1).of_norm
    exact hsum_swap.comp_injective Prod.swap_injective
  have hcol : ∀ m : ℕ,
      HasSum (fun n : ℕ ↦ g n m)
        ((2 * Complex.sin (z / 2)) ^ (2 * m) / ((2 * (m : ℂ) + 1) ^ k)) := by
    intro m
    have hs := (complex_hasSum_two_mul_sin_half_pow_two_mul m z).div_const ((2 * (m : ℂ) + 1) ^ k)
    rw [← hasSum_nat_add_iff' m]
    have hpre : ∑ i ∈ Finset.range m, g i m = 0 := Finset.sum_eq_zero fun i hi ↦ by
      dsimp only [g]; rw [ite_eq_right (by rw [Finset.mem_range] at hi; omega)]
    rw [hpre, sub_zero]
    refine hs.congr_fun fun j ↦ ?_
    dsimp only [g]; rw [ite_eq_left (by omega : m ≤ j + m), show j + m - m = j by omega]; ring
  have hrow : ∀ n : ℕ,
      HasSum (fun m : ℕ ↦ g n m)
        ((polyBernoulliLevel2 k (2 * n) : ℂ) * z ^ (2 * n) / ((2 * n).factorial : ℂ)) := by
    intro n
    have hfin : ∑ m ∈ Finset.range (n + 1), g n m =
        (polyBernoulliLevel2 k (2 * n) : ℂ) * z ^ (2 * n) / ((2 * n).factorial : ℂ) := by
      rw [polyBernoulliLevel2_two_mul, Rat.cast_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp only [g]; rw [ite_eq_left hmn]; push_cast; ring
    rw [← hfin]; exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
      dsimp only [g]; rw [ite_eq_right (by rw [Finset.mem_range] at hm; omega)]
  have htsum_eq :
      ∑' n : ℕ, (polyBernoulliLevel2 k (2 * n) : ℂ) * z ^ (2 * n) / ((2 * n).factorial : ℂ) =
        complexPolylogLevel2Quot k (2 * Complex.sin (z / 2)) := by
    calc ∑' n : ℕ, (polyBernoulliLevel2 k (2 * n) : ℂ) * z ^ (2 * n) / ((2 * n).factorial : ℂ)
        = ∑' n : ℕ, ∑' m : ℕ, g n m := tsum_congr fun n ↦ (hrow n).tsum_eq.symm
      _ = ∑' m : ℕ, ∑' n : ℕ, g n m := hsum_prod.tsum_comm.symm
      _ = ∑' m : ℕ, (2 * Complex.sin (z / 2)) ^ (2 * m) / ((2 * (m : ℂ) + 1) ^ k) :=
          tsum_congr fun m ↦ (hcol m).tsum_eq
      _ = complexPolylogLevel2Quot k (2 * Complex.sin (z / 2)) :=
          (hasSum_complexPolylogLevel2Quot k
            (two_mul_sin_half_norm_lt_one_of_norm_lt_half hz)).tsum_eq
  have hsum_even :
      HasSum (fun n : ℕ ↦
          (polyBernoulliLevel2 k (2 * n) : ℂ) * z ^ (2 * n) / ((2 * n).factorial : ℂ))
        (complexPolylogLevel2Quot k (2 * Complex.sin (z / 2))) := by
    rw [← htsum_eq]; exact (hsum_prod.prod.congr fun n ↦ (hrow n).tsum_eq).hasSum
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun _ _ hab ↦ by dsimp only at hab; omega
  rw [← hinj.hasSum_iff fun r hr ↦ ?_]
  · exact hsum_even
  · rcases Nat.even_or_odd r with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exfalso; exact hr ⟨m, by dsimp only; omega⟩
    · rw [polyBernoulliLevel2_two_mul_add_one, Rat.cast_zero, zero_mul, zero_div]

private lemma complex_cos_half_ne_zero_of_norm_lt_pi_div_three {z : ℂ} (hz : ‖z‖ < Real.pi / 3) :
    Complex.cos (z / 2) ≠ 0 := by
  intro hcos
  rw [Complex.cos_eq_zero_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hnorm_half : ‖z / 2‖ < Real.pi / 6 := by
    rw [norm_div, Complex.norm_ofNat]; linarith
  have hk_norm : Real.pi / 2 ≤ ‖(2 * (k : ℂ) + 1) * Real.pi / 2‖ := by
    have hk_eq : (2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2 =
        (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [hk_eq, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos h2pos, abs_mul,
      abs_of_pos Real.pi_pos]
    have hge1 : (1 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
      exact_mod_cast Int.one_le_abs (by omega : 2 * k + 1 ≠ 0)
    nlinarith [Real.pi_pos]
  rw [hk] at hnorm_half
  linarith [Real.pi_pos]

private lemma complex_two_mul_sin_half_ne_zero_of_norm_lt_pi_div_three {z : ℂ}
    (hz : ‖z‖ < Real.pi / 3) (hz0 : z ≠ 0) :
    2 * Complex.sin (z / 2) ≠ 0 := by
  intro hsin
  have hsin0 : Complex.sin (z / 2) = 0 := (mul_eq_zero.mp hsin).resolve_left (by norm_num)
  rw [Complex.sin_eq_zero_iff] at hsin0
  obtain ⟨k, hk⟩ := hsin0
  by_cases hk0 : k = 0
  · subst hk0
    simp only [Int.cast_zero, zero_mul] at hk
    exact hz0 (by linear_combination 2 * hk)
  · have hnorm_half : ‖z / 2‖ < Real.pi / 6 := by
      rw [norm_div, Complex.norm_ofNat]; linarith
    have hk_eq : (k : ℂ) * (Real.pi : ℂ) = (((k : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    have hk_norm : Real.pi ≤ ‖(k : ℂ) * (Real.pi : ℂ)‖ := by
      rw [hk_eq, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]
      have hge1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith [Real.pi_pos]
    rw [hk] at hnorm_half
    linarith [Real.pi_pos]

private lemma one_add_div_one_sub_two_sin_half_mem_slitPlane {z : ℂ} (hz : ‖z‖ < Real.pi / 3) :
    (1 + 2 * Complex.sin (z / 2)) / (1 - 2 * Complex.sin (z / 2)) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hre_half : |z.re / 2| < Real.pi / 6 := by
    have hre_le : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
    rw [abs_div, abs_of_pos h2pos]; linarith
  have hcos_pos : 0 < Real.cos (z.re / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hre_half).1, Real.pi_pos],
      by linarith [(abs_lt.mp hre_half).2, Real.pi_pos]⟩
  have hsin_lt : |Real.sin (z.re / 2)| < 1 / 2 := by
    rcases abs_lt.mp hre_half with ⟨h1, h2⟩
    have hlt1 : Real.sin (z.re / 2) < 1 / 2 := by
      rw [← Real.sin_pi_div_six]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h2
    have hlt2 : -(1 / 2 : ℝ) < Real.sin (z.re / 2) := by
      rw [← Real.sin_pi_div_six, ← Real.sin_neg]; exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1
    exact abs_lt.mpr ⟨hlt2, hlt1⟩
  let w : ℂ := 2 * Complex.sin (z / 2)
  have hw_de := complex_sin_add_mul_I_decomp (z / 2)
  have hzim : (z / 2).im = z.im / 2 := by simp
  have hzre : (z / 2).re = z.re / 2 := by simp
  by_cases him0 : z.im = 0
  · have hw_real : w = (2 * Real.sin (z.re / 2) : ℂ) := by
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him0
      dsimp only [w]; rw [hz_eq]; push_cast; rfl
    have h1p : 0 < 1 + 2 * Real.sin (z.re / 2) := by linarith [(abs_lt.mp hsin_lt).1]
    have h1m : 0 < 1 - 2 * Real.sin (z.re / 2) := by linarith [(abs_lt.mp hsin_lt).2]
    have hdiv : (1 + w) / (1 - w) = (((1 + 2 * Real.sin (z.re / 2)) /
        (1 - 2 * Real.sin (z.re / 2)) : ℝ) : ℂ) := by
      rw [hw_real]; push_cast; rfl
    rw [hdiv, Complex.ofReal_re]; exact Or.inl (div_pos h1p h1m)
  · have hw_im_ne : w.im ≠ 0 := by
      have hw_im : w.im = 2 * (Complex.sin (z / 2)).im := by simp [w]
      rw [hw_im, hw_de.2, hzre, hzim]
      have hsinh_ne : Real.sinh (z.im / 2) ≠ 0 :=
        fun hs0 ↦ him0 (by linarith [Real.sinh_eq_zero.mp hs0])
      exact mul_ne_zero two_ne_zero (mul_ne_zero hcos_pos.ne' hsinh_ne)
    have h1w_ne : 1 - w ≠ 0 := by
      intro h0
      have him0' : (1 - w).im = 0 := by rw [h0]; simp
      simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero] at him0'
      exact hw_im_ne him0'
    have hquot_im : ((1 + w) / (1 - w)).im ≠ 0 := by
      rw [Complex.div_im]
      have hnum : (1 + w).im * (1 - w).re - (1 + w).re * (1 - w).im = 2 * w.im := by
        simp only [Complex.add_im, Complex.one_im, zero_add, Complex.sub_re, Complex.one_re,
          Complex.add_re, Complex.sub_im, zero_sub]; ring
      rw [← sub_div, hnum]
      exact div_ne_zero (mul_ne_zero two_ne_zero hw_im_ne) (Complex.normSq_pos.mpr h1w_ne).ne'
    exact Or.inr hquot_im

private lemma exists_bound_of_tendsto_zero {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n)
    (ht : Filter.Tendsto f Filter.atTop (𝓝 0)) : ∃ C : ℝ, ∀ n, f n ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
  refine ⟨1 + ∑ i ∈ Finset.range N, f i, fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hle : f n ≤ ∑ i ∈ Finset.range N, f i :=
      Finset.single_le_sum (f := f) (fun _ _ ↦ hf0 _) (Finset.mem_range.mpr hn)
    linarith
  · have h1 := hN n (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf0 n)] at h1
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range N, f i := Finset.sum_nonneg fun _ _ ↦ hf0 _
    linarith

private noncomputable def antiderivOnBall (H : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv n H 0 * z ^ (n + 1)

private lemma antiderivOnBall_zero (H : ℂ → ℂ) : antiderivOnBall H 0 = 0 := by
  simp [antiderivOnBall]

private lemma hasDerivAt_antiderivOnBall {H : ℂ → ℂ}
    (hH : DifferentiableOn ℂ H (Metric.ball 0 (Real.pi / 3))) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (Real.pi / 3)) :
    HasDerivAt (antiderivOnBall H) (H z) z := by
  have hz_norm : ‖z‖ < Real.pi / 3 := by simpa using hz
  let r' : ℝ := (‖z‖ + Real.pi / 3) / 2
  let r : ℝ := (‖z‖ + r') / 2
  have hzr : ‖z‖ < r := by dsimp [r, r']; linarith
  have hrr' : r < r' := by dsimp [r, r']; linarith
  have hr'pi : r' < Real.pi / 3 := by dsimp [r']; linarith
  have hr0 : 0 < r := (norm_nonneg z).trans_lt hzr
  have hr'0 : 0 < r' := hr0.trans hrr'
  have hr'_mem : (r' : ℂ) ∈ Metric.ball (0 : ℂ) (Real.pi / 3) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'0] using hr'pi
  let term : ℕ → ℝ := fun n ↦ (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n H 0‖ * r' ^ n
  have hnorm_tendsto : Filter.Tendsto term Filter.atTop (𝓝 0) := by
    have ht0 :=
      ((Complex.hasSum_taylorSeries_on_ball hH hr'_mem).summable.tendsto_cofinite_zero).norm
    rw [norm_zero, Nat.cofinite_eq_atTop] at ht0
    refine ht0.congr fun n ↦ ?_
    dsimp only [term]
    rw [sub_zero, norm_smul, norm_smul, norm_inv, Complex.norm_natCast, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr'0]
    ring
  obtain ⟨C, hC_bound⟩ := exists_bound_of_tendsto_zero (fun _ ↦ by dsimp [term]; positivity)
    hnorm_tendsto
  have hu : Summable (fun n : ℕ ↦ C * (r / r') ^ n) :=
    (summable_geometric_of_lt_one (div_nonneg hr0.le hr'0.le)
      ((div_lt_one hr'0).mpr hrr')).mul_left C
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℕ) (w : ℂ) ↦
      ((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv n H 0 * w ^ (n + 1))
    (g' := fun (n : ℕ) (w : ℂ) ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n H 0 * w ^ n)
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n w _ ↦ by
      convert (hasDerivAt_pow (n + 1) w).const_mul
        (((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv n H 0) using 1
      have hfac0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]; field_simp [hfac0, hn1])
    (fun n w hw ↦ by
      have hw_r : ‖w‖ ≤ r := (by simpa using hw : ‖w‖ < r).le
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      have hr_eq : r ^ n = r' ^ n * (r / r') ^ n := by
        rw [div_eq_mul_inv, mul_pow, mul_left_comm, ← mul_pow, mul_inv_cancel₀ hr'0.ne',
          one_pow, mul_one]
      have hsplit : (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n H 0‖ * ‖w‖ ^ n ≤
          ((n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n H 0‖ * r' ^ n) * (r / r') ^ n := by
        calc (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n H 0‖ * ‖w‖ ^ n
            ≤ (n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n H 0‖ * r ^ n := by gcongr
          _ = ((n.factorial : ℝ)⁻¹ * ‖iteratedDeriv n H 0‖ * r' ^ n) * (r / r') ^ n := by
              rw [hr_eq]; ring
      exact hsplit.trans (mul_le_mul_of_nonneg_right (hC_bound n) (by positivity)))
    (Metric.mem_ball_self hr0) (by simp) (by simpa using hzr)
  have hsum_H := Complex.taylorSeries_eq_on_ball' hz hH
  simp only [sub_zero] at hsum_H
  rw [hsum_H] at hderiv; exact hderiv

private lemma dslope_two_mul_sin_half_ne_zero {z : ℂ} (hz : ‖z‖ < Real.pi / 3) :
    dslope (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) 0 z ≠ 0 := by
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, (hasDerivAt_two_mul_sin_half_complex 0).deriv]; simp
  · simp only [dslope_of_ne _ hz0, slope_def_field, sub_zero, zero_div, Complex.sin_zero, mul_zero]
    exact div_ne_zero (complex_two_mul_sin_half_ne_zero_of_norm_lt_pi_div_three hz hz0) hz0

private lemma differentiableOn_dslope_two_mul_sin_half :
    DifferentiableOn ℂ (dslope (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) 0) Set.univ :=
  (Complex.differentiableOn_dslope Filter.univ_mem).mpr
    (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ 2 * Complex.sin (w / 2))).differentiableOn

private noncomputable def polyBernoulliExtAux : ℕ → ℂ → ℂ
  | 0, z =>
      dslope (fun w : ℂ ↦
          (1 / 2 : ℂ) * Complex.log ((1 + 2 * Complex.sin (w / 2)) / (1 - 2 * Complex.sin (w / 2))))
        0 z / dslope (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) 0 z
  | m + 1, z =>
      dslope (antiderivOnBall (fun w : ℂ ↦ Complex.cos (w / 2) * polyBernoulliExtAux m w)) 0 z /
        dslope (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) 0 z

private noncomputable def polyBernoulliExtNeg : ℕ → ℂ → ℂ
  | 0 => polyBernoulliExtAux 0
  | m + 1 => fun z ↦
      polyBernoulliExtNeg m z +
        (2 * Complex.sin (z / 2) / Complex.cos (z / 2)) * deriv (polyBernoulliExtNeg m) z

private noncomputable def polyBernoulliExt (k : ℤ) (z : ℂ) : ℂ :=
  if 1 ≤ k then polyBernoulliExtAux (k - 1).toNat z
  else polyBernoulliExtNeg (1 - k).toNat z

private lemma differentiableOn_polyBernoulliExtAux (m : ℕ) :
    DifferentiableOn ℂ (polyBernoulliExtAux m) (Metric.ball 0 (Real.pi / 3)) := by
  induction m with
  | zero =>
    let g₁ : ℂ → ℂ := fun w ↦
      (1 / 2 : ℂ) * Complex.log ((1 + 2 * Complex.sin (w / 2)) / (1 - 2 * Complex.sin (w / 2)))
    have hg₁ : DifferentiableOn ℂ g₁ (Metric.ball 0 (Real.pi / 3)) := by
      have hquot : DifferentiableOn ℂ
          (fun w : ℂ ↦ (1 + 2 * Complex.sin (w / 2)) / (1 - 2 * Complex.sin (w / 2)))
          (Metric.ball 0 (Real.pi / 3)) :=
        (by fun_prop :
            Differentiable ℂ (fun w : ℂ ↦ 1 + 2 * Complex.sin (w / 2))).differentiableOn.div
          (by fun_prop :
            Differentiable ℂ (fun w : ℂ ↦ 1 - 2 * Complex.sin (w / 2))).differentiableOn
          fun w hw ↦ by
            have hslit := one_add_div_one_sub_two_sin_half_mem_slitPlane (by simpa using hw)
            intro h0; rw [h0, div_zero] at hslit; exact Complex.slitPlane_ne_zero hslit rfl
      have hlog := DifferentiableOn.clog hquot
        fun w hw ↦ one_add_div_one_sub_two_sin_half_mem_slitPlane (by simpa using hw)
      exact (differentiableOn_const _).mul hlog
    have hd1 := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by positivity)))).mpr hg₁
    exact hd1.div (differentiableOn_dslope_two_mul_sin_half.mono (Set.subset_univ _))
      fun z hz ↦ dslope_two_mul_sin_half_ne_zero (by simpa using hz)
  | succ m ih =>
    let H : ℂ → ℂ := fun w ↦ Complex.cos (w / 2) * polyBernoulliExtAux m w
    have hH : DifferentiableOn ℂ H (Metric.ball 0 (Real.pi / 3)) :=
      (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ Complex.cos (w / 2))).differentiableOn.mul ih
    have hA : DifferentiableOn ℂ (antiderivOnBall H) (Metric.ball 0 (Real.pi / 3)) := fun z hz ↦
      (hasDerivAt_antiderivOnBall hH hz).differentiableAt.differentiableWithinAt
    have hdA := (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self (by positivity)))).mpr hA
    exact hdA.div (differentiableOn_dslope_two_mul_sin_half.mono (Set.subset_univ _))
      fun z hz ↦ dslope_two_mul_sin_half_ne_zero (by simpa using hz)

private lemma differentiableOn_polyBernoulliExtNeg (m : ℕ) :
    DifferentiableOn ℂ (polyBernoulliExtNeg m) (Metric.ball 0 (Real.pi / 3)) := by
  induction m with
  | zero => exact differentiableOn_polyBernoulliExtAux 0
  | succ m ih =>
    have htan : DifferentiableOn ℂ (fun w : ℂ ↦ 2 * Complex.sin (w / 2) / Complex.cos (w / 2))
        (Metric.ball 0 (Real.pi / 3)) :=
      (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ 2 * Complex.sin (w / 2))).differentiableOn.div
        (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ Complex.cos (w / 2))).differentiableOn
        fun z hz ↦ complex_cos_half_ne_zero_of_norm_lt_pi_div_three (by simpa using hz)
    exact ih.add (htan.mul (ih.deriv Metric.isOpen_ball))

private lemma differentiableOn_polyBernoulliExt (k : ℤ) :
    DifferentiableOn ℂ (polyBernoulliExt k) (Metric.ball 0 (Real.pi / 3)) := by
  change DifferentiableOn ℂ
    (fun z ↦ if 1 ≤ k then polyBernoulliExtAux (k - 1).toNat z
      else polyBernoulliExtNeg (1 - k).toNat z) (Metric.ball 0 (Real.pi / 3))
  split_ifs
  · exact differentiableOn_polyBernoulliExtAux _
  · exact differentiableOn_polyBernoulliExtNeg _

private lemma dslope_ratio_mul_two_mul_sin_half {f : ℂ → ℂ} (hf0 : f 0 = 0) {z : ℂ}
    (hz : ‖z‖ < Real.pi / 3) :
    (2 * Complex.sin (z / 2)) *
        (dslope f 0 z / dslope (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) 0 z) = f z := by
  by_cases hz_eq : z = 0
  · subst hz_eq; simp [hf0]
  · simp only [dslope_of_ne _ hz_eq, slope_def_field, sub_zero, zero_div, Complex.sin_zero,
      mul_zero, hf0]
    have hsin0 := complex_two_mul_sin_half_ne_zero_of_norm_lt_pi_div_three hz hz_eq
    have hs0 : Complex.sin (z / 2) ≠ 0 := fun h0 ↦ hsin0 (by simp [h0])
    field_simp [hs0, hz_eq]

private lemma pi_div_three_gt_half : (1 / 2 : ℝ) < Real.pi / 3 := by linarith [Real.pi_gt_three]

private lemma polyBernoulliExtAux_eq_polylogLevel2Quot_ball_half (m : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1 / 2) :
    polyBernoulliExtAux m z =
      complexPolylogLevel2Quot ((m : ℤ) + 1) (2 * Complex.sin (z / 2)) := by
  induction m generalizing z with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    have hzpi : ‖z‖ < Real.pi / 3 := hz.trans pi_div_three_gt_half
    have hg0 : (1 / 2 : ℂ) * Complex.log ((1 + 2 * Complex.sin ((0 : ℂ) / 2)) /
        (1 - 2 * Complex.sin ((0 : ℂ) / 2))) = 0 := by simp
    have hmul : (2 * Complex.sin (z / 2)) * polyBernoulliExtAux 0 z =
        complexPolylogLevel2 1 (2 * Complex.sin (z / 2)) := by
      rw [polyBernoulliExtAux, dslope_ratio_mul_two_mul_sin_half hg0 hzpi,
        complexPolylogLevel2_one_eq (two_mul_sin_half_norm_lt_one_of_norm_lt_half hz)]
    by_cases hz_eq : z = 0
    · subst hz_eq
      rw [polyBernoulliExtAux, dslope_same, dslope_same]
      have hd_sin : HasDerivAt (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) 1 0 := by
        simpa using hasDerivAt_two_mul_sin_half_complex 0
      have hd_g : HasDerivAt (fun w : ℂ ↦
          (1 / 2 : ℂ) * Complex.log ((1 + 2 * Complex.sin (w / 2)) /
            (1 - 2 * Complex.sin (w / 2)))) 1 0 := by
        have h1p : HasDerivAt (fun w : ℂ ↦ 1 + 2 * Complex.sin (w / 2)) 1 0 := by
          simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_add hd_sin
        have h1m : HasDerivAt (fun w : ℂ ↦ 1 - 2 * Complex.sin (w / 2)) (-1) 0 := by
          simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub hd_sin
        have hquot : HasDerivAt (fun w : ℂ ↦
            (1 + 2 * Complex.sin (w / 2)) / (1 - 2 * Complex.sin (w / 2))) 2 0 := by
          convert h1p.div h1m (by simp) using 1
          simp; norm_num
        convert (HasDerivAt.clog hquot (by simp)).const_mul (1 / 2 : ℂ) using 1
        simp
      rw [hd_g.deriv, hd_sin.deriv, div_one]; simp
    · have hsin0 := complex_two_mul_sin_half_ne_zero_of_norm_lt_pi_div_three hzpi hz_eq
      rw [complexPolylogLevel2_eq_mul_complexPolylogLevel2Quot] at hmul
      exact mul_left_cancel₀ hsin0 hmul
  | succ m ih =>
    let H : ℂ → ℂ := fun w ↦ Complex.cos (w / 2) * polyBernoulliExtAux m w
    have hH : DifferentiableOn ℂ H (Metric.ball 0 (Real.pi / 3)) :=
      (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ Complex.cos (w / 2))).differentiableOn.mul
        (differentiableOn_polyBernoulliExtAux m)
    have hA_eq : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 2),
        antiderivOnBall H w = complexPolylogLevel2 ((m : ℤ) + 2) (2 * Complex.sin (w / 2)) := by
      intro w hw
      have hderiv : ∀ t ∈ Metric.ball (0 : ℂ) (1 / 2),
          HasDerivAt (fun s ↦ antiderivOnBall H s -
              complexPolylogLevel2 ((m : ℤ) + 2) (2 * Complex.sin (s / 2))) 0 t := by
        intro t ht
        have ht12 : ‖t‖ < 1 / 2 := by simpa using ht
        have hd1 := hasDerivAt_antiderivOnBall hH (by simpa using ht12.trans pi_div_three_gt_half)
        have hpl := HasDerivAt.comp t (hasDerivAt_complexPolylogLevel2 ((m : ℤ) + 2)
          (two_mul_sin_half_norm_lt_one_of_norm_lt_half ht12))
          (hasDerivAt_two_mul_sin_half_complex t)
        have hpl_eq : complexPolylogLevel2Quot ((m : ℤ) + 2 - 1) (2 * Complex.sin (t / 2)) *
            Complex.cos (t / 2) = H t := by
          dsimp only [H]
          rw [show (m : ℤ) + 2 - 1 = (m : ℤ) + 1 by omega, ih ht12, mul_comm]
        rw [hpl_eq] at hpl
        convert hd1.fun_sub hpl using 1
        · rfl
        · exact (sub_self (H t)).symm
      have hconst := IsOpen.is_const_of_deriv_eq_zero Metric.isOpen_ball
        (convex_ball (0 : ℂ) (1 / 2)).isPreconnected
        (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hderiv t ht).deriv) hw (Metric.mem_ball_self (by norm_num))
      have h0 : antiderivOnBall H 0 -
          complexPolylogLevel2 ((m : ℤ) + 2) (2 * Complex.sin ((0 : ℂ) / 2)) = 0 := by
        simp [antiderivOnBall_zero]
      rw [h0] at hconst; exact sub_eq_zero.mp hconst
    have hzpi : ‖z‖ < Real.pi / 3 := hz.trans pi_div_three_gt_half
    have hmul : (2 * Complex.sin (z / 2)) * polyBernoulliExtAux (m + 1) z =
        complexPolylogLevel2 ((m : ℤ) + 2) (2 * Complex.sin (z / 2)) := by
      rw [polyBernoulliExtAux, dslope_ratio_mul_two_mul_sin_half (antiderivOnBall_zero H) hzpi]
      exact hA_eq z (by simpa using hz)
    by_cases hz_eq : z = 0
    · subst hz_eq
      rw [polyBernoulliExtAux, dslope_same, dslope_same]
      have hd_sin : HasDerivAt (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) 1 0 := by
        simpa using hasDerivAt_two_mul_sin_half_complex 0
      have hd_A := hasDerivAt_antiderivOnBall hH (Metric.mem_ball_self (by positivity))
      have hH0 : H 0 = 1 := by
        dsimp only [H]; rw [ih (by norm_num)]; simp
      rw [hd_A.deriv, hH0, hd_sin.deriv, div_one]; simp
    · have hsin0 := complex_two_mul_sin_half_ne_zero_of_norm_lt_pi_div_three hzpi hz_eq
      rw [complexPolylogLevel2_eq_mul_complexPolylogLevel2Quot] at hmul
      push_cast
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by omega]
      exact mul_left_cancel₀ hsin0 hmul

private lemma polyBernoulliExtNeg_eq_polylogLevel2Quot_ball_half (m : ℕ) {z : ℂ}
    (hz : ‖z‖ < 1 / 2) :
    polyBernoulliExtNeg m z =
      complexPolylogLevel2Quot (1 - (m : ℤ)) (2 * Complex.sin (z / 2)) := by
  induction m generalizing z with
  | zero =>
    change polyBernoulliExtAux 0 z = _
    simpa using polyBernoulliExtAux_eq_polylogLevel2Quot_ball_half 0 hz
  | succ m ih =>
    have hmul_eq : (fun w : ℂ ↦ 2 * Complex.sin (w / 2) * polyBernoulliExtNeg m w) =ᶠ[𝓝 z]
        fun w : ℂ ↦ complexPolylogLevel2 (1 - (m : ℤ)) (2 * Complex.sin (w / 2)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (by simpa using hz : z ∈ Metric.ball 0 (1 / 2))]
        with w hw
      rw [ih (by simpa using hw), complexPolylogLevel2_eq_mul_complexPolylogLevel2Quot]
    have hderiv_eq := hmul_eq.deriv_eq
    have hsin_d := hasDerivAt_two_mul_sin_half_complex z
    have hzpi : z ∈ Metric.ball (0 : ℂ) (Real.pi / 3) := by
      simpa using hz.trans pi_div_three_gt_half
    have hFm := (differentiableOn_polyBernoulliExtNeg m).differentiableAt
      (Metric.isOpen_ball.mem_nhds hzpi)
    have hL := hsin_d.fun_mul hFm.hasDerivAt
    have hR := HasDerivAt.comp z (hasDerivAt_complexPolylogLevel2 (1 - (m : ℤ))
      (two_mul_sin_half_norm_lt_one_of_norm_lt_half hz)) hsin_d
    have hRd :
        deriv (fun w : ℂ ↦ complexPolylogLevel2 (1 - (m : ℤ)) (2 * Complex.sin (w / 2))) z =
          complexPolylogLevel2Quot (1 - (m : ℤ) - 1) (2 * Complex.sin (z / 2)) *
            Complex.cos (z / 2) := hR.deriv
    rw [hL.deriv, hRd] at hderiv_eq
    have hcos_ne := complex_cos_half_ne_zero_of_norm_lt_pi_div_three (hz.trans pi_div_three_gt_half)
    have hL_rew : Complex.cos (z / 2) * polyBernoulliExtNeg m z +
        2 * Complex.sin (z / 2) * deriv (polyBernoulliExtNeg m) z =
        Complex.cos (z / 2) * polyBernoulliExtNeg (m + 1) z := by
      dsimp only [polyBernoulliExtNeg]; field_simp [hcos_ne]
    rw [hL_rew, mul_comm _ (Complex.cos (z / 2))] at hderiv_eq
    have hres := mul_left_cancel₀ hcos_ne hderiv_eq
    rw [show 1 - ((m + 1 : ℕ) : ℤ) = 1 - (m : ℤ) - 1 by push_cast; omega]
    exact hres

private lemma polyBernoulliExt_eq_polylogLevel2Quot_ball_half (k : ℤ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    polyBernoulliExt k z = complexPolylogLevel2Quot k (2 * Complex.sin (z / 2)) := by
  rw [polyBernoulliExt]
  split_ifs with hk
  · rw [polyBernoulliExtAux_eq_polylogLevel2Quot_ball_half _ hz,
      show ((k - 1).toNat : ℤ) + 1 = k by omega]
  · rw [polyBernoulliExtNeg_eq_polylogLevel2Quot_ball_half _ hz,
      show (1 : ℤ) - ((1 - k).toNat : ℤ) = k by omega]

private lemma complex_hasSum_polyBernoulliExt_ball_half (k : ℤ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 k n : ℂ) * z ^ n / (n.factorial : ℂ))
      (polyBernoulliExt k z) := by
  rw [polyBernoulliExt_eq_polylogLevel2Quot_ball_half k hz]
  exact complex_hasSum_polyBernoulliLevel2Quot_ball_half k hz

private noncomputable def polyBernoulliFPS (k : ℤ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n : ℕ ↦ (polyBernoulliLevel2 k n : ℂ) / (n.factorial : ℂ)

private lemma complex_hasFPowerSeriesOnBall_polyBernoulliExt (k : ℤ) {r : ℝ≥0} (hr0 : 0 < r)
    (hr_pi : (r : ℝ) < Real.pi / 3) :
    HasFPowerSeriesOnBall (polyBernoulliExt k) (polyBernoulliFPS k) 0 r := by
  let rHalf : ℝ≥0 := ⟨1 / 4, by norm_num⟩
  have hrHalf_pos : 0 < rHalf := Subtype.mk_lt_mk.mpr (by norm_num)
  have hBall_half : HasFPowerSeriesOnBall (polyBernoulliExt k) (polyBernoulliFPS k) 0 rHalf := by
    have hsum38 := (complex_hasSum_polyBernoulliExt_ball_half k
      (z := ((3 / 8 : ℝ) : ℂ)) (by norm_num [Complex.norm_real])).summable
    let term : ℕ → ℝ := fun n ↦
      ‖(polyBernoulliLevel2 k n : ℂ) / (n.factorial : ℂ)‖ * (3 / 8 : ℝ) ^ n
    have ht0 : Filter.Tendsto term Filter.atTop (𝓝 0) := by
      have ht := hsum38.tendsto_cofinite_zero.norm
      rw [norm_zero, Nat.cofinite_eq_atTop] at ht
      refine ht.congr fun n ↦ ?_
      dsimp only [term]
      rw [norm_div, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8), norm_div, Complex.norm_natCast]
      ring
    obtain ⟨C, hC_bound⟩ := exists_bound_of_tendsto_zero (fun _ ↦ by dsimp [term]; positivity) ht0
    refine ⟨?_, ENNReal.coe_pos.mpr hrHalf_pos, fun {y} hy ↦ ?_⟩
    · refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
      have hgeom : Summable (fun n : ℕ ↦ C * (2 / 3 : ℝ) ^ n) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      rw [polyBernoulliFPS, FormalMultilinearSeries.ofScalars_norm]
      have hr4 : (rHalf : ℝ) ^ n = (3 / 8 : ℝ) ^ n * (2 / 3 : ℝ) ^ n := by
        have hcoe : (rHalf : ℝ) = 1 / 4 := rfl
        rw [hcoe, ← mul_pow]; norm_num
      rw [hr4, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hC_bound n) (by positivity)
    · rw [mem_eball_zero_iff, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at hy
      have hy_half : ‖y‖ < 1 / 2 := by
        have hcoe : (rHalf : ℝ) = 1 / 4 := rfl
        linarith
      have hs := complex_hasSum_polyBernoulliExt_ball_half k hy_half
      simp only [zero_add]
      refine hs.congr_fun fun n ↦ ?_
      rw [polyBernoulliFPS, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring
  have hDiff : DifferentiableOn ℂ (polyBernoulliExt k) (Metric.closedBall 0 r) :=
    (differentiableOn_polyBernoulliExt k).mono (Metric.closedBall_subset_ball hr_pi)
  exact hBall_half.exchange_radius (hDiff.hasFPowerSeriesOnBall hr0)

private lemma hasSum_polyBernoulliExt_of_norm_lt_pi_div_three (k : ℤ) {z : ℂ}
    (hz : ‖z‖ < Real.pi / 3) :
    HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 k n : ℂ) * z ^ n / (n.factorial : ℂ))
      (polyBernoulliExt k z) := by
  obtain ⟨r, hzr, hr_pi⟩ := exists_between hz
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  lift r to ℝ≥0 using hr_pos.le
  have hp := complex_hasFPowerSeriesOnBall_polyBernoulliExt k hr_pos hr_pi
  have hz_mem : z ∈ Metric.eball (0 : ℂ) r := by
    simpa [mem_eball_zero_iff, ENNReal.coe_lt_coe] using hzr
  have hs := hp.hasSum hz_mem
  simp only [zero_add] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [polyBernoulliFPS, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]; ring

/-- Global complex summability on the disc $\|z\| < \pi / 3$ for the exponential generating
series of poly-Bernoulli numbers with level $2$:
$\sum_{n=0}^{\infty} \mathfrak{B}_n^{(k)} \frac{z^n}{n!}$ converges for every $k \in \mathbb{Z}$
and $\|z\| < \pi / 3$. -/
theorem summable_complex_polyBernoulliLevel2_div_factorial (k : ℤ) {z : ℂ}
    (hz : ‖z‖ < Real.pi / 3) :
    Summable (fun n : ℕ ↦ (polyBernoulliLevel2 k n : ℂ) * z ^ n / (n.factorial : ℂ)) :=
  (hasSum_polyBernoulliExt_of_norm_lt_pi_div_three k hz).summable

private lemma starConvex_pi_div_three_inter_two_sin_ball :
    let U : Set ℂ := Metric.ball (0 : ℂ) (Real.pi / 3) ∩
      (fun z : ℂ ↦ 2 * Complex.sin (z / 2)) ⁻¹' Metric.ball 0 1
    StarConvex ℝ (0 : ℂ) U := by
  intro U z hz a b ha hb hab
  rcases hz with ⟨hz_pi, hz_sin⟩
  have hpi : ‖z‖ < Real.pi / 3 := by simpa using hz_pi
  have hsin : ‖2 * Complex.sin (z / 2)‖ < 1 := by simpa using hz_sin
  have hb_le : b ≤ 1 := by linarith
  have hpt_eq : a • (0 : ℂ) + b • z = (b : ℂ) * z := by simp [Complex.real_smul]
  rw [hpt_eq]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_ball, Complex.dist_eq, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hb]
    calc b * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hb_le (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < Real.pi / 3 := hpi
  · rw [Set.mem_preimage, Metric.mem_ball, Complex.dist_eq, sub_zero]
    have hsin_sq_le : Real.sin (((b : ℂ) * z).re / 2) ^ 2 ≤ Real.sin (z.re / 2) ^ 2 := by
      have hre : ((b : ℂ) * z).re / 2 = b * (z.re / 2) := by simp; ring
      have h2pos : (0 : ℝ) < 2 := by norm_num
      have hpi2 : |z.re / 2| ≤ Real.pi / 2 := by
        have h1 : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
        rw [abs_div, abs_of_pos h2pos]; linarith [Real.pi_pos]
      have habs_le : |b * (z.re / 2)| ≤ |z.re / 2| := by
        rw [abs_mul, abs_of_nonneg hb]; exact mul_le_of_le_one_left (abs_nonneg _) hb_le
      have hpi_b : |b * (z.re / 2)| ≤ Real.pi :=
        habs_le.trans (hpi2.trans (by linarith [Real.pi_pos]))
      have hpi_z : |z.re / 2| ≤ Real.pi := hpi2.trans (by linarith [Real.pi_pos])
      rw [hre, ← sq_abs (Real.sin (b * (z.re / 2))), ← sq_abs (Real.sin (z.re / 2)),
        Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi_b, Real.abs_sin_eq_sin_abs_of_abs_le_pi hpi_z]
      have hs1 : 0 ≤ Real.sin |b * (z.re / 2)| :=
        Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) hpi_b
      have hs2 := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, abs_nonneg (b * (z.re / 2))]) hpi2 habs_le
      exact pow_le_pow_left₀ hs1 hs2 2
    have hsinh_sq_le : Real.sinh (((b : ℂ) * z).im / 2) ^ 2 ≤ Real.sinh (z.im / 2) ^ 2 := by
      have him : ((b : ℂ) * z).im / 2 = b * (z.im / 2) := by simp; ring
      rw [him, ← sq_abs (Real.sinh (b * (z.im / 2))), ← sq_abs (Real.sinh (z.im / 2)),
        Real.abs_sinh, Real.abs_sinh]
      have hle : Real.sinh |b * (z.im / 2)| ≤ Real.sinh |z.im / 2| := by
        rw [Real.sinh_le_sinh, abs_mul, abs_of_nonneg hb]
        exact mul_le_of_le_one_left (abs_nonneg _) hb_le
      exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.mpr (abs_nonneg _)) hle 2
    have hnorm_sq : ‖2 * Complex.sin (((b : ℂ) * z) / 2)‖ ^ 2 < 1 ^ 2 := by
      have hle : ‖2 * Complex.sin (((b : ℂ) * z) / 2)‖ ^ 2 ≤ ‖2 * Complex.sin (z / 2)‖ ^ 2 := by
        rw [norm_two_mul_sin_half_sq, norm_two_mul_sin_half_sq]; gcongr
      have hlt1 : ‖2 * Complex.sin (z / 2)‖ ^ 2 < 1 ^ 2 := by
        simpa using pow_lt_one₀ (norm_nonneg _) hsin two_ne_zero
      exact hle.trans_lt hlt1
    exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hnorm_sq

/-- Complex analytic generating function identity on the intersection
$\|z\| < \pi / 3 \land \|2\sin(z/2)\| < 1$:
$\sum_{n=0}^{\infty} \mathfrak{B}_n^{(k)} \frac{z^n}{n!} =
\frac{\mathrm{Li}_{2, k}(2\sin(z/2))}{2\sin(z/2)}$. -/
theorem hasSum_complex_polyBernoulliLevel2Quot_div_factorial (k : ℤ) {z : ℂ}
    (hz : ‖z‖ < Real.pi / 3) (hsin : ‖2 * Complex.sin (z / 2)‖ < 1) :
    HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 k n : ℂ) * z ^ n / (n.factorial : ℂ))
      (complexPolylogLevel2Quot k (2 * Complex.sin (z / 2))) := by
  let U : Set ℂ := Metric.ball (0 : ℂ) (Real.pi / 3) ∩
    (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) ⁻¹' Metric.ball 0 1
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.inter (Metric.isOpen_ball.preimage (by fun_prop))
  have h0U : (0 : ℂ) ∈ U := ⟨Metric.mem_ball_self (by positivity), by simp⟩
  have hU_conn : IsPreconnected U :=
    (IsPathConnected.isConnected
      (starConvex_pi_div_three_inter_two_sin_ball.isPathConnected h0U)).isPreconnected
  have hF_ana : AnalyticOnNhd ℂ (polyBernoulliExt k) U :=
    ((differentiableOn_polyBernoulliExt k).mono Set.inter_subset_left).analyticOnNhd hU_open
  have hg : DifferentiableOn ℂ (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) U :=
    (by fun_prop : Differentiable ℂ (fun w : ℂ ↦ 2 * Complex.sin (w / 2))).differentiableOn
  have hmaps : Set.MapsTo (fun w : ℂ ↦ 2 * Complex.sin (w / 2)) U (Metric.ball 0 1) :=
    fun _ hw ↦ hw.2
  have hR_ana : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ complexPolylogLevel2Quot k (2 * Complex.sin (w / 2))) U :=
    ((differentiableOn_complexPolylogLevel2Quot k).comp hg hmaps).analyticOnNhd hU_open
  have hev : polyBernoulliExt k =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ complexPolylogLevel2Quot k (2 * Complex.sin (w / 2)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    exact polyBernoulliExt_eq_polylogLevel2Quot_ball_half k (by simpa using hw)
  have heq : polyBernoulliExt k z = complexPolylogLevel2Quot k (2 * Complex.sin (z / 2)) :=
    hF_ana.eqOn_of_preconnected_of_eventuallyEq hR_ana hU_conn h0U hev ⟨by simpa using hz,
      by simpa using hsin⟩
  rw [← heq]
  exact hasSum_polyBernoulliExt_of_norm_lt_pi_div_three k hz

/-- Complex analytic generating function identity for $z \ne 0$ with
$\|z\| < \pi / 3$ and $\|2\sin(z/2)\| < 1$:
$\sum_{n=0}^{\infty} \mathfrak{B}_n^{(k)} \frac{z^n}{n!} =
\frac{\mathrm{Li}_{2, k}(2\sin(z/2))}{2\sin(z/2)}$ (Section 3, line 327). -/
theorem hasSum_complex_polyBernoulliLevel2_div_factorial (k : ℤ) {z : ℂ}
    (hz0 : z ≠ 0) (hz : ‖z‖ < Real.pi / 3) (hsin : ‖2 * Complex.sin (z / 2)‖ < 1) :
    HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 k n : ℂ) * z ^ n / (n.factorial : ℂ))
      (complexPolylogLevel2 k (2 * Complex.sin (z / 2)) / (2 * Complex.sin (z / 2))) := by
  rw [complexPolylogLevel2_eq_mul_complexPolylogLevel2Quot,
    mul_div_cancel_left₀ _ (complex_two_mul_sin_half_ne_zero_of_norm_lt_pi_div_three hz hz0)]
  exact hasSum_complex_polyBernoulliLevel2Quot_div_factorial k hz hsin

private lemma abs_two_mul_sin_half_lt_one_of_abs_lt_pi_div_three {x : ℝ}
    (hx : |x| < Real.pi / 3) : |2 * Real.sin (x / 2)| < 1 := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hx_half : |x / 2| < Real.pi / 6 := by rw [abs_div, abs_of_pos h2pos]; linarith
  rcases abs_lt.mp hx_half with ⟨h1, h2⟩
  have hlt1 : Real.sin (x / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h2
  have hlt2 : -(1 / 2 : ℝ) < Real.sin (x / 2) := by
    rw [← Real.sin_pi_div_six, ← Real.sin_neg]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) h1
  rw [abs_mul, abs_of_pos h2pos]
  linarith [(abs_lt.mpr ⟨hlt2, hlt1⟩)]

/-- Real analytic generating function identity on $|x| < \pi / 3$:
$\sum_{n=0}^{\infty} \mathfrak{B}_n^{(k)} \frac{x^n}{n!} =
\frac{\mathrm{Li}_{2, k}(2\sin(x/2))}{2\sin(x/2)}$. -/
theorem hasSum_real_polyBernoulliLevel2Quot_div_factorial (k : ℤ) {x : ℝ} (hx : |x| < Real.pi / 3) :
    HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 k n : ℝ) * x ^ n / (n.factorial : ℝ))
      (realPolylogLevel2Quot k (2 * Real.sin (x / 2))) := by
  have hz : ‖(x : ℂ)‖ < Real.pi / 3 := by simpa using hx
  have hsin : ‖2 * Complex.sin ((x : ℂ) / 2)‖ < 1 := by
    have hcast : 2 * Complex.sin ((x : ℂ) / 2) = ((2 * Real.sin (x / 2) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    exact abs_two_mul_sin_half_lt_one_of_abs_lt_pi_div_three hx
  have hC := Complex.hasSum_re (hasSum_complex_polyBernoulliLevel2Quot_div_factorial k hz hsin)
  have hlim : (complexPolylogLevel2Quot k (2 * Complex.sin ((x : ℂ) / 2))).re =
      realPolylogLevel2Quot k (2 * Real.sin (x / 2)) := by
    rw [realPolylogLevel2Quot_eq_re]; push_cast; rfl
  rw [hlim] at hC
  refine hC.congr_fun fun n ↦ ?_
  have hterm : (polyBernoulliLevel2 k n : ℂ) * (x : ℂ) ^ n / (n.factorial : ℂ) =
      (((polyBernoulliLevel2 k n : ℝ) * x ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hterm, Complex.ofReal_re]

/-- Real analytic generating function identity on $0 < |x| < \pi / 3$ (Section 3, line 327):
$\sum_{n=0}^{\infty} \mathfrak{B}_n^{(k)} \frac{x^n}{n!} =
\frac{\mathrm{Li}_{2, k}(2\sin(x/2))}{2\sin(x/2)}$. -/
theorem hasSum_real_polyBernoulliLevel2_div_factorial (k : ℤ) {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| < Real.pi / 3) :
    HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 k n : ℝ) * x ^ n / (n.factorial : ℝ))
      (realPolylogLevel2 k (2 * Real.sin (x / 2)) / (2 * Real.sin (x / 2))) := by
  have hsin_ne : 2 * Real.sin (x / 2) ≠ 0 := by
    intro h0
    have hs : Real.sin (x / 2) = 0 := (mul_eq_zero.mp h0).resolve_left two_ne_zero
    have hlt := abs_lt.mp hx
    have hpi : -Real.pi < x / 2 ∧ x / 2 < Real.pi := by
      constructor <;> linarith [Real.pi_pos]
    exact hx0 (by linarith [(Real.sin_eq_zero_iff_of_lt_of_lt hpi.1 hpi.2).mp hs])
  rw [realPolylogLevel2_eq_mul_realPolylogLevel2Quot, mul_div_cancel_left₀ _ hsin_ne]
  exact hasSum_real_polyBernoulliLevel2Quot_div_factorial k hx

/-- Closed-form real generating function for Bernoulli numbers with level $2$ ($k = 1$, Section 8,
line 753): for $x \ne 0$ and $|x| < \pi / 3$,
$\sum_{n=0}^{\infty} \mathfrak{B}_n^{(1)} \frac{x^n}{n!} =
\frac{1}{4\sin(x/2)} \log \frac{1 + 2\sin(x/2)}{1 - 2\sin(x/2)}$. -/
theorem hasSum_real_bernoulliLevel2_div_factorial {x : ℝ} (hx0 : x ≠ 0) (hx : |x| < Real.pi / 3) :
    HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 1 n : ℝ) * x ^ n / (n.factorial : ℝ))
      (1 / (4 * Real.sin (x / 2)) *
        Real.log ((1 + 2 * Real.sin (x / 2)) / (1 - 2 * Real.sin (x / 2)))) := by
  have h := hasSum_real_polyBernoulliLevel2_div_factorial 1 hx0 hx
  rw [realPolylogLevel2_one_eq (abs_two_mul_sin_half_lt_one_of_abs_lt_pi_div_three hx)] at h
  refine h.trans_eq ?_
  ring_nf

/-! ### Iterated logarithmic integral representation (Theorem `th:iterated`, lines 351–358) -/

/-- Auxiliary $m$-fold iterated integral kernel for Theorem `th:iterated`:
`iteratedLevel2LogAux 0 x = (1 / 2) * log ((1 + 2 sin (x / 2)) / (1 - 2 sin (x / 2)))` and
`iteratedLevel2LogAux (m + 1) x = ∫ t in 0..x, (1 / (2 tan (t / 2))) * iteratedLevel2LogAux m t`. -/
noncomputable def iteratedLevel2LogAux : ℕ → ℝ → ℝ
  | 0, x => (1 / 2 : ℝ) * Real.log ((1 + 2 * Real.sin (x / 2)) / (1 - 2 * Real.sin (x / 2)))
  | m + 1, x => ∫ t in (0 : ℝ)..x, (1 / (2 * Real.tan (t / 2))) * iteratedLevel2LogAux m t

/-- Unfolding identity for `iteratedLevel2LogAux` at `0`. -/
@[simp, grind =]
theorem iteratedLevel2LogAux_zero (x : ℝ) :
    iteratedLevel2LogAux 0 x =
      (1 / 2 : ℝ) * Real.log ((1 + 2 * Real.sin (x / 2)) / (1 - 2 * Real.sin (x / 2))) :=
  rfl

/-- Unfolding identity for `iteratedLevel2LogAux` at `m + 1`. -/
@[simp, grind =]
theorem iteratedLevel2LogAux_succ (m : ℕ) (x : ℝ) :
    iteratedLevel2LogAux (m + 1) x =
      ∫ t in (0 : ℝ)..x, (1 / (2 * Real.tan (t / 2))) * iteratedLevel2LogAux m t :=
  rfl

/-- Iterated logarithmic integral expression for the generating function of $\mathfrak{B}_n^{(k)}$
($k \ge 1$, Theorem `th:iterated`, line 354):
$\frac{1}{2\sin(x/2)}$ times the $(k - 1)$-fold iterated integral of
$\frac{1}{2\tan(t/2)}$ against $\frac{1}{2}\log\frac{1 + 2\sin(t/2)}{1 - 2\sin(t/2)}$. -/
noncomputable def iteratedLevel2LogIntegral (k : ℕ) (x : ℝ) : ℝ :=
  iteratedLevel2LogAux (k - 1) x / (2 * Real.sin (x / 2))

/-- Unfolding identity for `iteratedLevel2LogIntegral`. -/
theorem iteratedLevel2LogIntegral_def (k : ℕ) (x : ℝ) :
    iteratedLevel2LogIntegral k x = iteratedLevel2LogAux (k - 1) x / (2 * Real.sin (x / 2)) :=
  rfl

private lemma abs_le_of_mem_uIcc {x t : ℝ} (ht : t ∈ Set.uIcc 0 x) : |t| ≤ |x| := by
  rcases Set.mem_uIcc.mp ht with ⟨ht0, htx⟩ | ⟨htx, ht0⟩
  · rw [abs_of_nonneg ht0, abs_of_nonneg (ht0.trans htx)]; exact htx
  · rw [abs_of_nonpos ht0, abs_of_nonpos (htx.trans ht0)]; linarith

private lemma iteratedLevel2LogAux_eq_polylogLevel2 (m : ℕ) {x : ℝ} (hx : |x| < Real.pi / 3) :
    iteratedLevel2LogAux m x = realPolylogLevel2 ((m : ℤ) + 1) (2 * Real.sin (x / 2)) := by
  induction m generalizing x with
  | zero =>
    rw [iteratedLevel2LogAux_zero, Nat.cast_zero, zero_add,
      realPolylogLevel2_one_eq (abs_two_mul_sin_half_lt_one_of_abs_lt_pi_div_three hx)]
  | succ m ih =>
    rw [iteratedLevel2LogAux_succ]
    have hcont : ContinuousOn
        (fun t : ℝ ↦ Real.cos (t / 2) * realPolylogLevel2Quot ((m : ℤ) + 1) (2 * Real.sin (t / 2)))
        (Set.uIcc 0 x) := by
      have hsub : Set.MapsTo (fun t : ℝ ↦ 2 * Real.sin (t / 2)) (Set.uIcc 0 x) (Metric.ball 0 1) :=
        fun t ht ↦ by
          simpa [Real.dist_eq] using abs_two_mul_sin_half_lt_one_of_abs_lt_pi_div_three
            ((abs_le_of_mem_uIcc ht).trans_lt hx)
      have hpl := (continuousOn_realPolylogLevel2Quot ((m : ℤ) + 1)).comp
        (by fun_prop : Continuous fun t : ℝ ↦ 2 * Real.sin (t / 2)).continuousOn hsub
      exact (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (t / 2)).continuousOn.mul hpl
    have hint_clean := hcont.intervalIntegrable (μ := MeasureTheory.volume)
    have hae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc 0 x →
        (1 / (2 * Real.tan (t / 2))) * iteratedLevel2LogAux m t =
          Real.cos (t / 2) * realPolylogLevel2Quot ((m : ℤ) + 1) (2 * Real.sin (t / 2)) := by
      have hne0 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (0 : ℝ) := by
        rw [Filter.Eventually, MeasureTheory.mem_ae_iff]
        simp
      filter_upwards [hne0] with t ht0 ht_mem
      have ht_pi : |t| < Real.pi / 3 :=
        (abs_le_of_mem_uIcc (Set.uIoc_subset_uIcc ht_mem)).trans_lt hx
      rw [ih ht_pi, realPolylogLevel2_eq_mul_realPolylogLevel2Quot]
      have hpi : -Real.pi < t / 2 ∧ t / 2 < Real.pi := by
        rcases abs_lt.mp ht_pi with ⟨h1, h2⟩; constructor <;> linarith [Real.pi_pos]
      have hsin_ne : Real.sin (t / 2) ≠ 0 :=
        fun hs ↦ ht0 (by linarith [(Real.sin_eq_zero_iff_of_lt_of_lt hpi.1 hpi.2).mp hs])
      have hcos_ne : Real.cos (t / 2) ≠ 0 := by
        rcases abs_lt.mp ht_pi with ⟨h1, h2⟩
        exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hsin_ne, hcos_ne]
    have hderiv : ∀ t ∈ Set.uIcc 0 x,
        HasDerivAt (fun s : ℝ ↦ realPolylogLevel2 (((m + 1 : ℕ) : ℤ) + 1) (2 * Real.sin (s / 2)))
          (Real.cos (t / 2) * realPolylogLevel2Quot ((m : ℤ) + 1) (2 * Real.sin (t / 2))) t := by
      intro t ht
      have ht_pi : |t| < Real.pi / 3 := (abs_le_of_mem_uIcc ht).trans_lt hx
      have hpl := HasDerivAt.comp t (hasDerivAt_realPolylogLevel2 (((m + 1 : ℕ) : ℤ) + 1)
        (abs_two_mul_sin_half_lt_one_of_abs_lt_pi_div_three ht_pi))
        (hasDerivAt_two_mul_sin_half_real t)
      have hval : realPolylogLevel2Quot (((m + 1 : ℕ) : ℤ) + 1 - 1) (2 * Real.sin (t / 2)) *
            Real.cos (t / 2) =
          Real.cos (t / 2) * realPolylogLevel2Quot ((m : ℤ) + 1) (2 * Real.sin (t / 2)) := by
        rw [show ((m + 1 : ℕ) : ℤ) + 1 - 1 = (m : ℤ) + 1 by push_cast; omega, mul_comm]
      rw [hval] at hpl
      exact hpl
    calc ∫ t in (0 : ℝ)..x, (1 / (2 * Real.tan (t / 2))) * iteratedLevel2LogAux m t
        = ∫ t in (0 : ℝ)..x,
            Real.cos (t / 2) * realPolylogLevel2Quot ((m : ℤ) + 1) (2 * Real.sin (t / 2)) :=
          intervalIntegral.integral_congr_ae hae
      _ = realPolylogLevel2 (((m + 1 : ℕ) : ℤ) + 1) (2 * Real.sin (x / 2)) -
            realPolylogLevel2 (((m + 1 : ℕ) : ℤ) + 1) (2 * Real.sin (0 / 2)) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_clean
      _ = realPolylogLevel2 (((m + 1 : ℕ) : ℤ) + 1) (2 * Real.sin (x / 2)) := by simp

/-- Iterated logarithmic integral representation of the exponential generating series of
poly-Bernoulli numbers with level $2$ (Theorem `th:iterated`, lines 351–358):
for $k \ge 1$, $x \ne 0$, and $|x| < \pi / 3$, $\sum_{n=0}^{\infty} \mathfrak{B}_n^{(k)}
\frac{x^n}{n!}$ equals the $(k - 1)$-fold iterated integral `iteratedLevel2LogIntegral k x`. -/
theorem hasSum_iteratedLevel2LogIntegral {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| < Real.pi / 3) :
    HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 (k : ℤ) n : ℝ) * x ^ n / (n.factorial : ℝ))
      (iteratedLevel2LogIntegral k x) := by
  have h := hasSum_real_polyBernoulliLevel2_div_factorial (k : ℤ) hx0 hx
  refine h.trans_eq ?_
  rw [iteratedLevel2LogIntegral_def, iteratedLevel2LogAux_eq_polylogLevel2 (k - 1) hx,
    show ((k - 1 : ℕ) : ℤ) + 1 = (k : ℤ) by omega]

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness for the complex and real analytic generating series and the
iterated logarithmic integral formula of Theorem `th:iterated`. -/
theorem exists_polyBernoulliAnalytic_witness :
    Nontrivial ℝ ∧
      HasSum (fun n : ℕ ↦ (polyBernoulliLevel2 2 n : ℝ) * (1 / 2 : ℝ) ^ n / (n.factorial : ℝ))
        (iteratedLevel2LogIntegral 2 (1 / 2 : ℝ)) ∧
      complexPolylogLevel2 1 0 = 0 ∧
      realPolylogLevel2Quot 1 0 = 1 := by
  refine ⟨inferInstance, ?_, complexPolylogLevel2_zero 1, realPolylogLevel2Quot_zero 1⟩
  exact hasSum_iteratedLevel2LogIntegral (by decide : 1 ≤ 2) (by norm_num)
    (by rw [abs_of_pos (by norm_num)]; linarith [Real.pi_gt_three])

end Papers.arxiv_2104_09726
