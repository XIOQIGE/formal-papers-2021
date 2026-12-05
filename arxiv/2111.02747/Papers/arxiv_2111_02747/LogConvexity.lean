module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerhold, Thomas Simon, "A converse
   to the neo-classical inequality with an application to the Mittag-Leffler function",
   arXiv:2111.02747, https://arxiv.org/abs/2111.02747, DOI:
   https://doi.org/10.1007/s00605-022-01817-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Log-Convexity and Log-Concavity of the Mittag-Leffler Function $E_\alpha(x)$

Formalizes the second part of Section 2 of Stefan Gerhold and Thomas Simon, *A converse to the
neo-classical inequality with an application to the Mittag-Leffler function* (`arXiv:2111.02747`):
parity doubling and failure of log-convexity of $x \mapsto E_\alpha(x^\alpha)$ at $\alpha = 4$,
Biernacki--Krzyż ratio monotonicity for entire power series, log-concavity of
$x \mapsto E_\alpha(x)$ on $\mathbb{R}^+$ for $\alpha > 1$, and global log-convexity of
$x \mapsto E_\alpha(x)$ on $\mathbb{R}$ for $0 < \alpha < 1$ via the inverse stable subordinator
moment representation (Proposition 2.3).

## Main declarations

* `mittagLefflerOne_two_mul_sq`, `mittagLefflerOne_four_pow_four`,
  `iteratedDeriv_two_log_mittagLefflerOne_four_pow_four`,
  `not_convexOn_log_mittagLefflerOne_four_pow_four`: parity doubling and counterexample at
  $\alpha = 4$.
* `monotoneOn_tsum_div_tsum_of_ratio_mono`, `antitoneOn_tsum_div_tsum_of_ratio_anti`,
  `monotone_gamma_one_add_div_gamma_add`, `antitone_gamma_one_add_div_gamma_add`,
  `monotoneOn_deriv_div_mittagLefflerOne`, `antitoneOn_deriv_div_mittagLefflerOne`,
  `concaveOn_Ici_log_mittagLefflerOne`, `concaveOn_log_mittagLefflerOne_Ioi`: Biernacki--Krzyż
  lemma and log-concavity of $E_\alpha(x)$ on $[0, \infty)$ for $\alpha > 1$.
* `integrableOn_exp_mul_rpow_neg_mul_stableSubDensity`,
  `mittagLefflerOne_eq_integral_stableSubDensity`, `mittagLefflerOne_pos_of_lt_one`,
  `convexOn_log_mittagLefflerOne`: inverse stable subordinator MGF representation and global
  log-convexity of $E_\alpha(x)$ on $\mathbb{R}$ for $0 < \alpha < 1$.

## Source correspondence

In `mittag-leffler06.tex` (`\label{se:ml proofs}`):
* $\alpha = 4$ remark after Theorem 2.2: `mittagLefflerOne_two_mul_sq`,
  `mittagLefflerOne_four_pow_four`, `iteratedDeriv_two_log_mittagLefflerOne_four_pow_four`,
  `not_convexOn_log_mittagLefflerOne_four_pow_four`.
* Proposition 2.3 (log-convexity and log-concavity of $E_\alpha(x)$):
  `monotoneOn_tsum_div_tsum_of_ratio_mono`, `antitoneOn_deriv_div_mittagLefflerOne`,
  `concaveOn_log_mittagLefflerOne_Ioi`, `mittagLefflerOne_eq_integral_stableSubDensity`,
  `convexOn_log_mittagLefflerOne`.
-/

public section

open Filter Function MeasureTheory Real Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace Papers.arxiv_2111_02747

/-! ### Parity Doubling and Counterexample to Log-Convexity at $\alpha = 4$ -/

private lemma hasDerivAt_cosh_real (x : ℝ) : HasDerivAt cosh (sinh x) x := by
  rw [funext cosh_eq, sinh_eq]
  exact (((hasDerivAt_exp x).add
    ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv (by ring)

private lemma hasDerivAt_sinh_real (x : ℝ) : HasDerivAt sinh (cosh x) x := by
  rw [funext sinh_eq, cosh_eq]
  exact (((hasDerivAt_exp x).sub
    ((hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv (by ring)

/-- Parity-doubling identity $E_{2\beta}(z^2) = \frac{1}{2}(E_\beta(z) + E_\beta(-z))$ for $\beta >
0$ and $z \in \mathbb{R}$. -/
theorem mittagLefflerOne_two_mul_sq {β : ℝ} (hβ : 0 < β) (z : ℝ) :
    mittagLefflerOne (2 * β) (z ^ 2) = (mittagLefflerOne β z + mittagLefflerOne β (-z)) / 2 := by
  rw [Real.mittagLefflerOne_def, Real.mittagLefflerOne_def, Real.mittagLefflerOne_def]
  have hs_dbl := hasSum_mittagLeffler (by positivity : 0 < 2 * β) 1 (z ^ 2)
  have hsum : HasSum (fun n : ℕ ↦ (z ^ n + (-z) ^ n) / (2 * Gamma (β * n + 1)))
      ((mittagLeffler β 1 z + mittagLeffler β 1 (-z)) / 2) :=
    (((hasSum_mittagLeffler hβ 1 z).add
      (hasSum_mittagLeffler hβ 1 (-z))).div_const 2).congr_fun fun _ ↦ by ring
  have hev : Summable fun k : ℕ ↦
      (z ^ (2 * k) + (-z) ^ (2 * k)) / (2 * Gamma (β * ((2 * k : ℕ) : ℝ) + 1)) :=
    hsum.summable.comp_injective (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))
  have hod : Summable fun k : ℕ ↦
      (z ^ (2 * k + 1) + (-z) ^ (2 * k + 1)) / (2 * Gamma (β * ((2 * k + 1 : ℕ) : ℝ) + 1)) :=
    hsum.summable.comp_injective fun _ _ h ↦ by omega
  rw [← hs_dbl.tsum_eq, ← hsum.tsum_eq]; symm; rw [← tsum_even_add_odd hev hod]
  have hneg : ∀ k : ℕ, (-z) ^ (2 * k + 1) = -z ^ (2 * k + 1) := fun k ↦ Odd.neg_pow ⟨k, rfl⟩ z
  have hod0 : (∑' k : ℕ, (z ^ (2 * k + 1) + (-z) ^ (2 * k + 1)) /
      (2 * Gamma (β * (2 * (k : ℝ) + 1) + 1))) = 0 := by
    simp only [hneg, add_neg_cancel, zero_div, tsum_zero]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hod0, add_zero]; congr 1; ext k
  rw [show (-z) ^ (2 * k) = (z ^ 2) ^ k by rw [pow_mul, neg_sq], pow_mul]; ring_nf

/-- Explicit closed form $E_4(x^4) = \frac{1}{2}(\cos x + \cosh x)$ for all $x \in \mathbb{R}$. -/
theorem mittagLefflerOne_four_pow_four (x : ℝ) :
    mittagLefflerOne 4 (x ^ 4) = (cos x + cosh x) / 2 := by
  have h := mittagLefflerOne_two_mul_sq (by norm_num : (0 : ℝ) < 2) (x ^ 2)
  rw [show (2 : ℝ) * 2 = 4 by norm_num, show (x ^ 2) ^ 2 = x ^ 4 by ring,
    Real.mittagLefflerOne_def 2, Real.mittagLeffler_two_one_sq,
    Real.mittagLefflerOne_def 2, Real.mittagLeffler_two_one_neg_sq] at h
  linarith

private lemma cos_add_cosh_pos (x : ℝ) : 0 < cos x + cosh x := by
  have h := Real.mittagLefflerOne_pos (α := 4) (x := x ^ 4) (by norm_num) (by positivity)
  rw [mittagLefflerOne_four_pow_four] at h; linarith

private lemma hasDerivAt_log_cos_add_cosh_div_two (y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ log ((cos u + cosh u) / 2))
      ((-sin y + sinh y) / (cos y + cosh y)) y := by
  have hsum : HasDerivAt (fun u : ℝ ↦ (cos u + cosh u) / 2) ((-sin y + sinh y) / 2) y :=
    ((hasDerivAt_cos y).add (hasDerivAt_cosh_real y)).div_const 2
  refine (hsum.log (div_ne_zero (cos_add_cosh_pos y).ne' two_ne_zero)).congr_deriv ?_
  field_simp [(cos_add_cosh_pos y).ne']

private lemma hasDerivAt_neg_sin_add_sinh_div (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (-sin y + sinh y) / (cos y + cosh y))
      (2 * sin x * sinh x / (cos x + cosh x) ^ 2) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ -sin y + sinh y) (-cos x + cosh x) x :=
    (hasDerivAt_sin x).neg.add (hasDerivAt_sinh_real x)
  have hden : HasDerivAt (fun y : ℝ ↦ cos y + cosh y) (-sin x + sinh x) x :=
    (hasDerivAt_cos x).add (hasDerivAt_cosh_real x)
  refine (hnum.div hden (cos_add_cosh_pos x).ne').congr_deriv ?_
  congr 1; linear_combination cosh_sq_sub_sinh_sq x - cos_sq_add_sin_sq x

/-- Second derivative $(\log E_4(x^4))'' = 2 \sin x \sinh x / (\cos x + \cosh x)^2$. -/
theorem iteratedDeriv_two_log_mittagLefflerOne_four_pow_four (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ log (mittagLefflerOne 4 (y ^ 4))) x =
      2 * sin x * sinh x / (cos x + cosh x) ^ 2 := by
  rw [show (fun y : ℝ ↦ log (mittagLefflerOne 4 (y ^ 4))) = fun y ↦ log ((cos y + cosh y) / 2)
      from funext fun y ↦ by rw [mittagLefflerOne_four_pow_four],
    iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun u : ℝ ↦ log ((cos u + cosh u) / 2)) =
      fun y ↦ (-sin y + sinh y) / (cos y + cosh y) from
      funext fun y ↦ (hasDerivAt_log_cos_add_cosh_div_two y).deriv,
    (hasDerivAt_neg_sin_add_sinh_div x).deriv]

/-- Failure of log-convexity of $x \mapsto E_\alpha(x^\alpha)$ on $(0, \infty)$ at $\alpha = 4$. -/
theorem not_convexOn_log_mittagLefflerOne_four_pow_four :
    ¬ ConvexOn ℝ (Ioi 0) (fun x ↦ log (mittagLefflerOne 4 (x ^ (4 : ℝ)))) := by
  intro hconv; let g : ℝ → ℝ := fun y ↦ log (mittagLefflerOne 4 (y ^ 4))
  rw [show (fun x : ℝ ↦ log (mittagLefflerOne 4 (x ^ (4 : ℝ)))) = g from
    funext fun _ ↦ by dsimp only [g]; norm_cast] at hconv
  have hdg : ∀ y : ℝ, HasDerivAt g ((-sin y + sinh y) / (cos y + cosh y)) y := fun y ↦ by
    rw [show g = fun u : ℝ ↦ log ((cos u + cosh u) / 2) from
      funext fun _ ↦ by dsimp only [g]; rw [mittagLefflerOne_four_pow_four]]
    exact hasDerivAt_log_cos_add_cosh_div_two y
  have hmono := hconv.monotoneOn_deriv fun y _ ↦ (hdg y).differentiableAt; set x₀ : ℝ := 3 * π / 2
  have hx₀ : 0 < x₀ := by dsimp only [x₀]; positivity
  have hd_x₀ : HasDerivAt (deriv g) (iteratedDeriv 2 g x₀) x₀ := by
    have hd1_eq : deriv g = fun y : ℝ ↦ (-sin y + sinh y) / (cos y + cosh y) :=
      funext fun y ↦ (hdg y).deriv
    have h2 := hasDerivAt_neg_sin_add_sinh_div x₀
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq, h2.deriv]; exact h2
  have hge0 : 0 ≤ iteratedDeriv 2 g x₀ := ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp
    hd_x₀).mono_left (nhdsWithin_mono x₀ fun _ hy ↦ ne_of_gt (mem_Ioi.mp hy)))
    (eventually_mem_nhdsWithin.mono fun _ hy ↦ by
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hmono hx₀ (hx₀.trans hy) (mem_Ioi.mp hy).le))
        (sub_pos.mpr (mem_Ioi.mp hy)).le)
  have hsin : sin x₀ = -1 := by
    rw [show x₀ = π / 2 + π by dsimp only [x₀]; ring, sin_add_pi, sin_pi_div_two]
  have hsinh : 0 < sinh x₀ := by rw [sinh_eq]; linarith [exp_lt_exp.mpr (by linarith : -x₀ < x₀)]
  have hlt0 : iteratedDeriv 2 g x₀ < 0 := by
    dsimp only [g]; rw [iteratedDeriv_two_log_mittagLefflerOne_four_pow_four, hsin]
    exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (cos_add_cosh_pos x₀))
  linarith

/-! ### Biernacki--Krzyż Ratio Monotonicity and Log-Convexity / Log-Concavity of $E_\alpha(x)$ -/

private lemma hasDerivAt_entire_tsum {c : ℕ → ℝ} (hc : ∀ x : ℝ, Summable fun n ↦ ‖c n * x ^ n‖)
    (x : ℝ) : HasDerivAt (fun y ↦ ∑' n : ℕ, c n * y ^ n) (∑' n : ℕ, c n * ((n : ℝ) * x ^ (n - 1)))
      x ∧ Summable (fun n : ℕ ↦ ‖(n : ℝ) * c n * x ^ n‖) ∧
      Summable (fun n : ℕ ↦ c n * ((n : ℝ) * x ^ (n - 1))) := by
  let R : ℝ := |x| + 1; have hR1 : 1 ≤ R := by dsimp only [R]; linarith [abs_nonneg x]
  have hbd : ∀ n k : ℕ, k ≤ n → ∀ y : ℝ, |y| ≤ R →
      |(c n)| * ((n : ℝ) * |y| ^ k) ≤ ‖c n * (2 * R) ^ n‖ := fun n k hkn y hy ↦ by
    have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    have hypow := (pow_le_pow_left₀ (abs_nonneg y) hy k).trans (pow_le_pow_right₀ hR1 hkn)
    rw [norm_eq_abs, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 2 * R), mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hn2 hypow (pow_nonneg (abs_nonneg y) _) (by positivity)) (abs_nonneg (c n))
  have hdom : ∀ n : ℕ, ∀ y : ℝ, |y| ≤ R → ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ ‖c n * (2 * R) ^ n‖ :=
    fun n y hy ↦ by
      rw [norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      exact hbd n (n - 1) (Nat.sub_le n 1) y hy
  have hd_term : ∀ n : ℕ, ∀ y ∈ Ioo (-R) R,
      HasDerivAt (fun z : ℝ ↦ c n * z ^ n) (c n * ((n : ℝ) * y ^ (n - 1))) y := fun n y _ ↦ by
    rcases n with _ | n
    · simp only [pow_zero, mul_one, Nat.cast_zero, zero_mul, mul_zero]; exact hasDerivAt_const y _
    · simpa [Nat.add_sub_cancel] using (hasDerivAt_pow (n + 1) y).const_mul (c (n + 1))
  refine ⟨hasDerivAt_tsum_of_isPreconnected (hc (2 * R)) isOpen_Ioo isPreconnected_Ioo hd_term
    (fun n y hy ↦ hdom n y (abs_lt.mpr hy).le)
    (by dsimp only [R]; exact ⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Ioo (-R) R) (hc 0).of_norm
    (by dsimp only [R]; exact ⟨by linarith [neg_le_abs x], by linarith [le_abs_self x]⟩),
    (hc (2 * R)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      have := hbd n n le_rfl x (by dsimp only [R]; linarith)
      rw [norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]; linarith,
    Summable.of_norm ((hc (2 * R)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦
      hdom n x (by dsimp only [R]; linarith))⟩

/-- Biernacki--Krzyż monotonicity lemma for ratios of entire power series on $[0, \infty)$. -/
theorem monotoneOn_tsum_div_tsum_of_ratio_mono {a b : ℕ → ℝ}
    (ha : ∀ x : ℝ, Summable fun n ↦ ‖a n * x ^ n‖) (hb : ∀ x : ℝ, Summable fun n ↦ ‖b n * x ^ n‖)
    (hb_pos : ∀ n : ℕ, 0 < b n) (hratio : Monotone fun n ↦ a n / b n) :
    MonotoneOn (fun x ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Ici 0) := by
  let A : ℝ → ℝ := fun x ↦ ∑' n : ℕ, a n * x ^ n; let B : ℝ → ℝ := fun x ↦ ∑' n : ℕ, b n * x ^ n
  let A' : ℝ → ℝ := fun x ↦ ∑' n : ℕ, a n * ((n : ℝ) * x ^ (n - 1))
  let B' : ℝ → ℝ := fun x ↦ ∑' n : ℕ, b n * ((n : ℝ) * x ^ (n - 1))
  have hB_pos : ∀ x ≥ (0 : ℝ), 0 < B x := fun x hx ↦
    (hb x).of_norm.tsum_pos (fun n ↦ mul_nonneg (hb_pos n).le (pow_nonneg hx n)) 0
      (by simp [hb_pos 0])
  have hdQ : ∀ x ≥ (0 : ℝ), HasDerivAt (fun y ↦ A y / B y)
      ((A' x * B x - A x * B' x) / (B x) ^ 2) x := fun x hx ↦
    (hasDerivAt_entire_tsum ha x).1.div (hasDerivAt_entire_tsum hb x).1 (hB_pos x hx).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hdQ x (mem_Ici.mp hx)).continuousAt.continuousWithinAt)
    (by rw [interior_Ici]; exact fun x hx ↦
      (hdQ x (mem_Ioi.mp hx).le).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx; have hx0 : 0 < x := mem_Ioi.mp hx; rw [(hdQ x hx0.le).deriv]
  have hmul_eq : ∀ c : ℕ → ℝ,
      x * (∑' n : ℕ, c n * ((n : ℝ) * x ^ (n - 1))) = ∑' n : ℕ, (n : ℝ) * c n * x ^ n := fun c ↦ by
    rw [← tsum_mul_left]; congr 1; ext n
    rcases n with _ | n <;> [simp; (simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring)]
  have hsa' := (hasDerivAt_entire_tsum ha x).2.1; have hsb' := (hasDerivAt_entire_tsum hb x).2.1
  have hs1 := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa' (hb x)).of_norm
  have hs2 := (summable_norm_sum_mul_antidiagonal_of_summable_norm (ha x) hsb').of_norm
  have hx_num : x * (A' x * B x - A x * B' x) = ∑' m : ℕ,
      (∑ p ∈ Finset.antidiagonal m, ((p.1 : ℝ) - (p.2 : ℝ)) * a p.1 * b p.2) * x ^ m := by
    calc x * (A' x * B x - A x * B' x) = (x * A' x) * B x - A x * (x * B' x) := by ring
      _ = ∑' m : ℕ, ((∑ p ∈ Finset.antidiagonal m,
              ((p.1 : ℝ) * a p.1 * x ^ p.1) * (b p.2 * x ^ p.2)) -
            ∑ p ∈ Finset.antidiagonal m, (a p.1 * x ^ p.1) * ((p.2 : ℝ) * b p.2 * x ^ p.2)) := by
          rw [hmul_eq a, hmul_eq b,
            tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa' (hb x),
            tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (ha x) hsb', ← hs1.tsum_sub hs2]
      _ = _ := by
          congr 1; ext m; rw [← Finset.sum_sub_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [show ((p.1 : ℝ) * a p.1 * x ^ p.1) * (b p.2 * x ^ p.2) -
              (a p.1 * x ^ p.1) * ((p.2 : ℝ) * b p.2 * x ^ p.2) =
              (((p.1 : ℝ) - (p.2 : ℝ)) * a p.1 * b p.2) * (x ^ p.1 * x ^ p.2) by ring,
            ← pow_add, Finset.mem_antidiagonal.mp hp]
  have hcoeff_nn : ∀ m : ℕ,
      0 ≤ (∑ p ∈ Finset.antidiagonal m, ((p.1 : ℝ) - (p.2 : ℝ)) * a p.1 * b p.2) * x ^ m :=
    fun m ↦ mul_nonneg (by
      set S : ℝ := ∑ p ∈ Finset.antidiagonal m, ((p.1 : ℝ) - (p.2 : ℝ)) * a p.1 * b p.2
      have hswap : S = ∑ p ∈ Finset.antidiagonal m, ((p.2 : ℝ) - (p.1 : ℝ)) * a p.2 * b p.1 :=
        Finset.sum_bij (fun p _ ↦ p.swap)
          (fun p hp ↦ Finset.mem_antidiagonal.mpr ((add_comm p.2 p.1).trans
            (Finset.mem_antidiagonal.mp hp))) (fun _ _ _ _ h ↦ Prod.swap_injective h)
          (fun p hp ↦ ⟨p.swap, Finset.mem_antidiagonal.mpr ((add_comm p.2 p.1).trans
            (Finset.mem_antidiagonal.mp hp)), p.swap_swap⟩) (fun _ _ ↦ rfl)
      have h2S : 2 * S = ∑ p ∈ Finset.antidiagonal m,
          ((p.1 : ℝ) - (p.2 : ℝ)) * (a p.1 * b p.2 - a p.2 * b p.1) := by
        rw [two_mul]; nth_rw 2 [hswap]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2S_nn : 0 ≤ 2 * S := by
        rw [h2S]; refine Finset.sum_nonneg fun p _ ↦ ?_
        rcases le_total p.1 p.2 with hle | hge
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))
            (sub_nonpos.mpr ((div_le_div_iff₀ (hb_pos p.1) (hb_pos p.2)).mp (hratio hle)))
        · exact mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hge))
            (sub_nonneg.mpr ((div_le_div_iff₀ (hb_pos p.2) (hb_pos p.1)).mp (hratio hge)))
      linarith) (pow_nonneg hx0.le m)
  exact div_nonneg (nonneg_of_mul_nonneg_right (hx_num ▸ tsum_nonneg hcoeff_nn) hx0) (sq_nonneg _)

/-- Biernacki--Krzyż antitonicity lemma for ratios of entire power series on $[0, \infty)$. -/
theorem antitoneOn_tsum_div_tsum_of_ratio_anti {a b : ℕ → ℝ}
    (ha : ∀ x : ℝ, Summable fun n ↦ ‖a n * x ^ n‖) (hb : ∀ x : ℝ, Summable fun n ↦ ‖b n * x ^ n‖)
    (hb_pos : ∀ n : ℕ, 0 < b n) (hratio : Antitone fun n ↦ a n / b n) :
    AntitoneOn (fun x ↦ (∑' n : ℕ, a n * x ^ n) / (∑' n : ℕ, b n * x ^ n)) (Ici 0) := by
  have hm := monotoneOn_tsum_div_tsum_of_ratio_mono (a := fun n ↦ -a n) (b := b)
    (fun x ↦ (ha x).congr fun n ↦ by rw [neg_mul, norm_neg]) hb hb_pos
    (fun _ _ hmn ↦ by simpa only [neg_div, neg_le_neg_iff] using hratio hmn)
  exact fun _ hx _ hy hxy ↦ by
    simpa only [neg_mul, tsum_neg, neg_div, neg_le_neg_iff] using hm hx hy hxy

private lemma gamma_ratio_le_of_lt {u v δ : ℝ} (hu : 0 < u) (huv : u < v) (hδ : 0 < δ) :
    Gamma (u + δ) / Gamma u ≤ Gamma (v + δ) / Gamma v := by
  set D : ℝ := v - u + δ; have hD : 0 < D := by dsimp only [D]; linarith
  have hc1 := convexOn_log_Gamma.2 (mem_Ioi.mpr hu) (mem_Ioi.mpr (by linarith : 0 < v + δ))
    (div_nonneg (sub_pos.mpr huv).le hD.le) (div_nonneg hδ.le hD.le)
    (by dsimp only [D]; field_simp [hD.ne'])
  have hc2 := convexOn_log_Gamma.2 (mem_Ioi.mpr hu) (mem_Ioi.mpr (by linarith : 0 < v + δ))
    (div_nonneg hδ.le hD.le) (div_nonneg (sub_pos.mpr huv).le hD.le)
    (by dsimp only [D]; field_simp [hD.ne']; ring)
  simp only [smul_eq_mul, Function.comp_apply] at hc1 hc2
  rw [show (v - u) / D * u + δ / D * (v + δ) = u + δ by dsimp only [D]; field_simp [hD.ne']; ring]
    at hc1
  rw [show δ / D * u + (v - u) / D * (v + δ) = v by dsimp only [D]; field_simp [hD.ne']; ring]
    at hc2
  have hsum : (v - u) / D + δ / D = 1 := by dsimp only [D]; field_simp [hD.ne']
  have hinc : log (Gamma (u + δ)) + log (Gamma v) ≤ log (Gamma u) + log (Gamma (v + δ)) := by
    linear_combination hc1 + hc2 + (log (Gamma u) + log (Gamma (v + δ))) * hsum
  have hG1 := Gamma_pos_of_pos (by linarith : 0 < u + δ); have hG2 := Gamma_pos_of_pos hu
  have hG3 := Gamma_pos_of_pos (by linarith : 0 < v + δ)
  have hG4 := Gamma_pos_of_pos (by linarith : 0 < v)
  refine (log_le_log_iff (div_pos hG1 hG2) (div_pos hG3 hG4)).mp ?_
  rw [log_div hG1.ne' hG2.ne', log_div hG3.ne' hG4.ne']; linarith

/-- For $0 < \alpha < 1$, $n \mapsto \Gamma(1 + \alpha n) / \Gamma(\alpha + \alpha n)$ is
nondecreasing on $\mathbb{N}$. -/
theorem monotone_gamma_one_add_div_gamma_add {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Monotone fun n : ℕ ↦ Gamma (1 + α * n) / Gamma (α + α * n) :=
  monotone_nat_of_le_succ fun n ↦ by
    have hlt : α + α * (n : ℝ) < α + α * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h := gamma_ratio_le_of_lt (by positivity : 0 < α + α * (n : ℝ)) hlt (sub_pos.mpr hα1)
    rwa [show α + α * (n : ℝ) + (1 - α) = 1 + α * (n : ℝ) by ring,
      show α + α * ((n + 1 : ℕ) : ℝ) + (1 - α) = 1 + α * ((n + 1 : ℕ) : ℝ) by ring] at h

/-- For $\alpha > 1$, $n \mapsto \Gamma(1 + \alpha n) / \Gamma(\alpha + \alpha n)$ is nonincreasing
on $\mathbb{N}$. -/
theorem antitone_gamma_one_add_div_gamma_add {α : ℝ} (hα1 : 1 < α) :
    Antitone fun n : ℕ ↦ Gamma (1 + α * n) / Gamma (α + α * n) :=
  antitone_nat_of_succ_le fun n ↦ by
    have hα0 : 0 < α := zero_lt_one.trans hα1
    have hlt : 1 + α * (n : ℝ) < 1 + α * ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h := gamma_ratio_le_of_lt (by positivity : 0 < 1 + α * (n : ℝ)) hlt (sub_pos.mpr hα1)
    rw [show 1 + α * (n : ℝ) + (α - 1) = α + α * (n : ℝ) by ring,
      show 1 + α * ((n + 1 : ℕ) : ℝ) + (α - 1) = α + α * ((n + 1 : ℕ) : ℝ) by ring] at h
    simpa only [inv_div] using inv_anti₀ (div_pos (Gamma_pos_of_pos (by positivity))
      (Gamma_pos_of_pos (by positivity))) h

private lemma summable_norm_inv_gamma_mul_pow {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    Summable fun n : ℕ ↦ ‖(Gamma (β + α * n))⁻¹ * x ^ n‖ := by
  refine (Complex.summable_pow_div_norm_Gamma (α := (α : ℂ)) (by simpa using hα) (β : ℂ)
    (abs_nonneg x)).congr fun n ↦ ?_
  have hGpos : 0 < Gamma (β + α * n) := Gamma_pos_of_pos (by positivity)
  rw [show (α : ℂ) * (n : ℂ) + (β : ℂ) = ((β + α * (n : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, Complex.norm_real, norm_of_nonneg hGpos.le, norm_eq_abs, abs_mul,
    abs_inv, abs_pow, abs_of_pos hGpos, div_eq_inv_mul]

private lemma deriv_div_mittagLefflerOne_eq_tsum_div {α : ℝ} (hα : 0 < α) (x : ℝ) :
    deriv (mittagLefflerOne α) x / mittagLefflerOne α x =
      (∑' n : ℕ, (Gamma (α + α * n))⁻¹ * x ^ n) / (∑' n : ℕ, (α / Gamma (1 + α * n)) * x ^ n) := by
  have hml_eq : ∀ y : ℝ, mittagLefflerOne α y = ∑' n : ℕ, (Gamma (1 + α * n))⁻¹ * y ^ n :=
    fun y ↦ by rw [Real.mittagLefflerOne_def, ← (hasSum_mittagLeffler hα 1 y).tsum_eq]
               congr 1; ext n; rw [add_comm, div_eq_inv_mul]
  obtain ⟨hd, -, hsum_d⟩ :=
    hasDerivAt_entire_tsum (summable_norm_inv_gamma_mul_pow hα zero_lt_one) x
  rw [← funext hml_eq] at hd
  have hd_val : deriv (mittagLefflerOne α) x = α⁻¹ * ∑' n : ℕ, (Gamma (α + α * n))⁻¹ * x ^ n := by
    rw [hd.deriv, hsum_d.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    rw [← tsum_mul_left]; congr 1; ext n
    have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hG := Gamma_add_one (by positivity : α + α * (n : ℝ) ≠ 0)
    have hGpos : Gamma (α + α * (n : ℝ)) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
    rw [show 1 + α * ((n + 1 : ℕ) : ℝ) = (α + α * (n : ℝ)) + 1 by push_cast; ring, hG,
      show (α + α * (n : ℝ)) * Gamma (α + α * (n : ℝ)) =
        α * ((n + 1 : ℕ) : ℝ) * Gamma (α + α * (n : ℝ)) by push_cast; ring]
    field_simp [hα.ne', hn1, hGpos]
  have hden_val : (∑' n : ℕ, (α / Gamma (1 + α * n)) * x ^ n) = α * mittagLefflerOne α x := by
    rw [hml_eq x, ← tsum_mul_left]; congr 1; ext n; ring
  rw [hd_val, hden_val]; field_simp [hα.ne']

private lemma summable_norm_alpha_div_gamma_pow {α : ℝ} (hα0 : 0 < α) (x : ℝ) :
    Summable fun n : ℕ ↦ ‖(α / Gamma (1 + α * n)) * x ^ n‖ :=
  ((summable_norm_inv_gamma_mul_pow hα0 zero_lt_one x).mul_left α).congr fun n ↦ by
    rw [norm_eq_abs, norm_eq_abs, div_eq_mul_inv, mul_assoc, abs_mul, abs_mul, abs_mul,
      abs_of_pos hα0]

private lemma inv_gamma_div_alpha_div_gamma {α : ℝ} (hα0 : 0 < α) (k : ℕ) :
    (Gamma (α + α * (k : ℝ)))⁻¹ / (α / Gamma (1 + α * (k : ℝ))) =
      α⁻¹ * (Gamma (1 + α * (k : ℝ)) / Gamma (α + α * (k : ℝ))) := by
  field_simp [hα0.ne', (Gamma_pos_of_pos (by positivity : 0 < 1 + α * (k : ℝ))).ne',
    (Gamma_pos_of_pos (by positivity : 0 < α + α * (k : ℝ))).ne']

/-- For $0 < \alpha < 1$, $x \mapsto E_\alpha'(x) / E_\alpha(x)$ is nondecreasing on
$[0, \infty)$. -/
theorem monotoneOn_deriv_div_mittagLefflerOne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    MonotoneOn (fun x ↦ deriv (mittagLefflerOne α) x / mittagLefflerOne α x) (Ici 0) :=
  (monotoneOn_tsum_div_tsum_of_ratio_mono (summable_norm_inv_gamma_mul_pow hα0 hα0)
    (summable_norm_alpha_div_gamma_pow hα0)
    (fun _ ↦ div_pos hα0 (Gamma_pos_of_pos (by positivity))) fun m n hmn ↦ by
      dsimp only; rw [inv_gamma_div_alpha_div_gamma hα0 m, inv_gamma_div_alpha_div_gamma hα0 n]
      exact mul_le_mul_of_nonneg_left (monotone_gamma_one_add_div_gamma_add hα0 hα1 hmn)
        (by positivity)).congr fun x _ ↦ (deriv_div_mittagLefflerOne_eq_tsum_div hα0 x).symm

/-- For $\alpha > 1$, $x \mapsto E_\alpha'(x) / E_\alpha(x)$ is nonincreasing on $[0, \infty)$. -/
theorem antitoneOn_deriv_div_mittagLefflerOne {α : ℝ} (hα1 : 1 < α) :
    AntitoneOn (fun x ↦ deriv (mittagLefflerOne α) x / mittagLefflerOne α x) (Ici 0) :=
  have hα0 : 0 < α := by linarith
  (antitoneOn_tsum_div_tsum_of_ratio_anti (summable_norm_inv_gamma_mul_pow hα0 hα0)
    (summable_norm_alpha_div_gamma_pow hα0)
    (fun _ ↦ div_pos hα0 (Gamma_pos_of_pos (by positivity))) fun m n hmn ↦ by
      dsimp only; rw [inv_gamma_div_alpha_div_gamma hα0 m, inv_gamma_div_alpha_div_gamma hα0 n]
      exact mul_le_mul_of_nonneg_left (antitone_gamma_one_add_div_gamma_add hα1 hmn)
        (by positivity)).congr fun x _ ↦ (deriv_div_mittagLefflerOne_eq_tsum_div hα0 x).symm

/-- For $\alpha > 1$, $x \mapsto E_\alpha(x)$ is log-concave on $[0, \infty)$. -/
theorem concaveOn_Ici_log_mittagLefflerOne {α : ℝ} (hα : 1 < α) :
    ConcaveOn ℝ (Ici 0) (fun x ↦ log (mittagLefflerOne α x)) := by
  have hα0 : 0 < α := by linarith
  have hdf : ∀ x ≥ (0 : ℝ), HasDerivAt (fun y ↦ log (mittagLefflerOne α y))
      (deriv (mittagLefflerOne α) x / mittagLefflerOne α x) x := fun x hx ↦
    (((contDiff_mittagLefflerOne hα0).differentiable (by simp)) x).hasDerivAt.log
      (Real.mittagLefflerOne_pos hα0 hx).ne'
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (fun x hx ↦ (hdf x (mem_Ici.mp hx)).continuousAt.continuousWithinAt)
    (by rw [interior_Ici]; exact fun x hx ↦
      (hdf x (mem_Ioi.mp hx).le).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  exact ((antitoneOn_deriv_div_mittagLefflerOne hα).mono Ioi_subset_Ici_self).congr
    fun x hx ↦ ((hdf x (mem_Ioi.mp hx).le).deriv).symm

/-- For $\alpha > 1$, $x \mapsto E_\alpha(x)$ is log-concave on $(0, \infty)$. -/
theorem concaveOn_log_mittagLefflerOne_Ioi {α : ℝ} (hα : 1 < α) :
    ConcaveOn ℝ (Ioi 0) (fun x ↦ log (mittagLefflerOne α x)) :=
  (concaveOn_Ici_log_mittagLefflerOne hα).subset Ioi_subset_Ici_self (convex_Ioi 0)

/-! ### Inverse Stable Subordinator MGF Representation and Global Log-Convexity -/

section StableSubordinatorMGF
open ProbabilityTheory

private lemma integral_rpow_neg_mul_stableSubDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) :
    (∫ s in Ioi (0 : ℝ), (s ^ (-α)) ^ k * stableSubDensity (2 * α) 1 s) =
      (k.factorial : ℝ) / Gamma (α * k + 1) := by
  have h2α0 : 0 < 2 * α := by linarith
  have h2α2 : 2 * α < 2 := by linarith
  rcases k with _ | k
  · simp [setIntegral_stableSubDensity_Ioi h2α0 h2α2 zero_lt_one]
  · set m : ℕ := k + 1; set r : ℝ := α * (m : ℝ)
    have hm_pos : 0 < (m : ℝ) := by positivity
    have hr : 0 < r := by dsimp only [r]; positivity
    have hGr_pos : 0 < Gamma r := Gamma_pos_of_pos hr
    have hint_u : ∀ s > (0 : ℝ), IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * exp (-(s * u))) (Ioi 0) :=
      fun s hs ↦ by
        have hc := (integrableOn_Ioi_comp_mul_left_iff
          (fun w : ℝ ↦ exp (-w) * w ^ (r - 1)) 0 hs).mpr
          (by simpa [mul_zero] using GammaIntegral_convergent hr)
        refine IntegrableOn.congr_fun (hc.const_mul (s ^ (-(r - 1)))) (fun u hu ↦ ?_)
          measurableSet_Ioi
        have hs_c : s ^ (-(r - 1)) * s ^ (r - 1) = 1 := by
          rw [← rpow_add hs, neg_add_cancel, rpow_zero]
        rw [mul_rpow hs.le (mem_Ioi.mp hu).le]
        linear_combination u ^ (r - 1) * exp (-(s * u)) * hs_c
    have hval_u : ∀ s > (0 : ℝ), (∫ u in Ioi (0 : ℝ), u ^ (r - 1) * exp (-(s * u))) =
        s ^ (-r) * Gamma r := fun s hs ↦ by
      rw [integral_rpow_mul_exp_neg_mul_Ioi hr hs, one_div, inv_rpow hs.le, rpow_neg hs.le]
    let H : ℝ → ℝ → ℝ := fun u s ↦ u ^ (r - 1) * exp (-(s * u)) * stableSubDensity (2 * α) 1 s
    have hprod_int : Integrable (Function.uncurry H)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hm : Measurable (Function.uncurry H) := ((measurable_fst.pow_const (r - 1)).mul
        (measurable_exp.comp (measurable_snd.mul measurable_fst).neg)).mul
        ((measurable_stableSubDensity (2 * α) 1).comp measurable_snd)
      rw [integrable_prod_iff' hm.aestronglyMeasurable]
      refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
                 exact (hint_u s (mem_Ioi.mp hs)).mul_const (stableSubDensity (2 * α) 1 s), ?_⟩
      refine ((integrableOn_rpow_neg_mul_stableSubDensity h2α0 h2α2 zero_lt_one hr).const_mul
        (Gamma r)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hnorm : (∫ u in Ioi (0 : ℝ), ‖Function.uncurry H (u, s)‖) =
          (∫ u in Ioi (0 : ℝ), u ^ (r - 1) * exp (-(s * u))) * stableSubDensity (2 * α) 1 s := by
        rw [← integral_mul_const]
        exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
          dsimp only [Function.uncurry_apply_pair, H]
          rw [norm_of_nonneg (mul_nonneg (mul_nonneg (rpow_nonneg (mem_Ioi.mp hu).le _)
            (exp_pos _).le) (stableSubDensity_nonneg _ _ _))]
      rw [hnorm, hval_u s (mem_Ioi.mp hs)]; ring
    have hlhs : (∫ s in Ioi (0 : ℝ), (s ^ (-α)) ^ m * stableSubDensity (2 * α) 1 s) =
        (Gamma r)⁻¹ * ∫ s in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), H u s := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      have hs0 : 0 < s := mem_Ioi.mp hs
      have hp : (s ^ (-α)) ^ m = s ^ (-r) := by
        rw [← rpow_natCast (s ^ (-α)), ← rpow_mul hs0.le]; dsimp only [r]; congr 1; ring
      dsimp only [H]; rw [hp, integral_mul_const, hval_u s hs0]; field_simp [hGr_pos.ne']
    have hrhs : (∫ u in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), H u s) = (1 / α) * Gamma (m : ℝ) := by
      have h1 : (∫ u in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), H u s) =
          ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * exp (-u ^ α) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
        have heq : (∫ s in Ioi (0 : ℝ), H u s) = u ^ (r - 1) * ∫ s in Ioi (0 : ℝ),
            exp (-(u * s)) * stableSubDensity (2 * α) 1 s := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
            dsimp only [H]; rw [mul_comm _ u]; ring
        rw [heq, laplace_stableSubDensity h2α0 h2α2 zero_lt_one (mem_Ioi.mp hu).le, one_mul,
          show 2 * α / 2 = α by ring]
      rw [h1, integral_rpow_mul_exp_neg_rpow hα0 (by linarith : -1 < r - 1),
        show (r - 1 + 1) / α = (m : ℝ) by rw [sub_add_cancel]; dsimp only [r]; field_simp [hα0.ne']]
    rw [hlhs, ← integral_integral_swap hprod_int, hrhs]
    have hGm := Gamma_add_one hm_pos.ne'; have hGfac := Gamma_nat_eq_factorial m
    have hGr := Gamma_add_one hr.ne'; dsimp only [r] at hGr hGr_pos ⊢
    rw [← hGfac, hGm, hGr]; field_simp [hα0.ne', hm_pos.ne', hGr_pos.ne']

private noncomputable def mgfSeriesTerm (α z : ℝ) (k : ℕ) (s : ℝ) : ℝ :=
  (z ^ k / (k.factorial : ℝ)) * ((s ^ (-α)) ^ k * stableSubDensity (2 * α) 1 s)

private lemma integrableOn_mgfSeriesTerm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) (k : ℕ) :
    IntegrableOn (mgfSeriesTerm α z k) (Ioi 0) := by
  rcases k with _ | k
  · exact (integrableOn_stableSubDensity (2 * α) 1).congr_fun (fun _ _ ↦ by simp [mgfSeriesTerm])
      measurableSet_Ioi
  · have hr : 0 < α * ((k + 1 : ℕ) : ℝ) := by positivity
    refine IntegrableOn.congr_fun ((integrableOn_rpow_neg_mul_stableSubDensity (α := 2 * α)
      (by linarith) (by linarith) zero_lt_one hr).const_mul (z ^ (k + 1) / ((k + 1).factorial : ℝ)))
      (fun s hs ↦ ?_) measurableSet_Ioi
    dsimp only [mgfSeriesTerm]
    rw [← rpow_natCast (s ^ (-α)), ← rpow_mul (mem_Ioi.mp hs).le,
      show -α * ((k + 1 : ℕ) : ℝ) = -(α * ((k + 1 : ℕ) : ℝ)) by ring]

private lemma summable_integral_norm_mgfSeriesTerm {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    Summable fun k : ℕ ↦ ∫ s in Ioi (0 : ℝ), ‖mgfSeriesTerm α z k s‖ := by
  refine (hasSum_mittagLeffler hα0 1 |z|).summable.congr fun k ↦ ?_
  have heq : (∫ s in Ioi (0 : ℝ), ‖mgfSeriesTerm α z k s‖) = (|z| ^ k / (k.factorial : ℝ)) *
      ∫ s in Ioi (0 : ℝ), (s ^ (-α)) ^ k * stableSubDensity (2 * α) 1 s := by
    rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    dsimp only [mgfSeriesTerm]
    rw [norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_mul,
      abs_of_nonneg (pow_nonneg (rpow_nonneg (mem_Ioi.mp hs).le _) k),
      abs_of_nonneg (stableSubDensity_nonneg _ _ _)]
  rw [heq, integral_rpow_neg_mul_stableSubDensity hα0 hα1 k]
  field_simp [(Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial : ℝ) ≠ 0)]

/-- Half-line integrability of $s \mapsto \mathrm{e}^{x s^{-\alpha}} \eta_{2\alpha}(1, s)$ for $0 <
\alpha < 1$ and all $x \in \mathbb{R}$. -/
theorem integrableOn_exp_mul_rpow_neg_mul_stableSubDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : ℝ) : IntegrableOn (fun s : ℝ ↦ exp (x * s ^ (-α)) * stableSubDensity (2 * α) 1 s)
      (Ioi 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hF_int : ∀ k : ℕ, Integrable (mgfSeriesTerm α |x| k) μ :=
    integrableOn_mgfSeriesTerm hα0 hα1 |x|
  have hsum_norm := summable_integral_norm_mgfSeriesTerm hα0 hα1 |x|
  have hm : Measurable (fun s : ℝ ↦ exp (x * s ^ (-α)) * stableSubDensity (2 * α) 1 s) :=
    (measurable_exp.comp (measurable_const.mul (measurable_id.pow_const (-α)))).mul
      (measurable_stableSubDensity (2 * α) 1)
  refine ⟨hm.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono_ae (f := fun s ↦
    ‖exp (x * s ^ (-α)) * stableSubDensity (2 * α) 1 s‖ₑ) (g := fun s ↦
      ∑' k : ℕ, ‖mgfSeriesTerm α |x| k s‖ₑ) ?_) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hle : exp (x * s ^ (-α)) ≤ exp (|x| * s ^ (-α)) := exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_abs_self x) (rpow_nonneg (mem_Ioi.mp hs).le _))
    have hexp_tsum : exp (|x| * s ^ (-α)) * stableSubDensity (2 * α) 1 s =
        ∑' k : ℕ, mgfSeriesTerm α |x| k s := by
      rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_right]
      congr 1; ext k; dsimp only [mgfSeriesTerm]; rw [mul_pow]; ring
    calc ‖exp (x * s ^ (-α)) * stableSubDensity (2 * α) 1 s‖ₑ
        ≤ ENNReal.ofReal (exp (|x| * s ^ (-α)) * stableSubDensity (2 * α) 1 s) := by
          rw [eNorm_eq_ofReal (mul_nonneg (exp_pos _).le (stableSubDensity_nonneg _ _ _))]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle
            (stableSubDensity_nonneg _ _ _))
      _ = ‖∑' k : ℕ, mgfSeriesTerm α |x| k s‖ₑ := by
          rw [← hexp_tsum, eNorm_eq_ofReal
            (mul_nonneg (exp_pos _).le (stableSubDensity_nonneg _ _ _))]
      _ ≤ ∑' k : ℕ, ‖mgfSeriesTerm α |x| k s‖ₑ := eNorm_tsum_le_tsum_eNorm
  · rw [lintegral_tsum fun k ↦ (hF_int k).1.eNorm]
    have hl (k : ℕ) : ∫⁻ s, ‖mgfSeriesTerm α |x| k s‖ₑ ∂μ = ‖∫ s, ‖mgfSeriesTerm α |x| k s‖ ∂μ‖ₑ :=
      by dsimp only [eNorm]
         rw [lintegral_coe_eq_integral _ (hF_int k).norm, ENNReal.coe_nnreal_eq, coe_nnNorm,
           norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; simp only [coe_nnNorm]
    simp_rw [hl]
    exact (ENNReal.tsum_coe_ne_top_iff_summable.mpr (NNReal.summable_coe.mp hsum_norm.abs)).lt_top

/-- MGF integral representation of $E_\alpha(x)$ on $\mathbb{R}$ for $0 < \alpha < 1$. -/
theorem mittagLefflerOne_eq_integral_stableSubDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (x : ℝ) : mittagLefflerOne α x =
      ∫ s in Ioi (0 : ℝ), exp (x * s ^ (-α)) * stableSubDensity (2 * α) 1 s := by
  have htsum := hasSum_integral_of_summable_integral_norm
    (integrableOn_mgfSeriesTerm hα0 hα1 x) (summable_integral_norm_mgfSeriesTerm hα0 hα1 x)
  rw [funext fun k ↦ show (∫ s in Ioi (0 : ℝ), mgfSeriesTerm α x k s) = x ^ k / Gamma (α * k + 1)
      by dsimp only [mgfSeriesTerm]
         rw [integral_const_mul, integral_rpow_neg_mul_stableSubDensity hα0 hα1 k]
         field_simp [(Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k.factorial : ℝ) ≠ 0)]] at htsum
  rw [Real.mittagLefflerOne_def, show (∫ s in Ioi (0 : ℝ),
        exp (x * s ^ (-α)) * stableSubDensity (2 * α) 1 s) =
      ∫ s in Ioi (0 : ℝ), ∑' k : ℕ, mgfSeriesTerm α x k s from
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, ← tsum_mul_right]
      congr 1; ext k; dsimp only [mgfSeriesTerm]; rw [mul_pow]; ring]
  exact (hasSum_mittagLeffler hα0 1 x).unique htsum

/-- Strict positivity $E_\alpha(x) > 0$ on all of $\mathbb{R}$ for $0 < \alpha < 1$. -/
theorem mittagLefflerOne_pos_of_lt_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    0 < mittagLefflerOne α x := by
  rw [mittagLefflerOne_eq_integral_stableSubDensity hα0 hα1 x,
    setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
        mul_nonneg (exp_pos _).le (stableSubDensity_nonneg _ _ _))
      (integrableOn_exp_mul_rpow_neg_mul_stableSubDensity hα0 hα1 x),
    show Function.support (fun s : ℝ ↦ exp (x * s ^ (-α)) * stableSubDensity (2 * α) 1 s) ∩ Ioi 0 =
        Ioi 0 by
      ext s; simp only [mem_inter_iff, mem_support, mem_Ioi, and_iff_right_iff_imp]
      exact fun hs ↦ mul_ne_zero (exp_ne_zero _)
        ((stableSubDensity_pos_iff (by linarith) (by linarith) zero_lt_one).mpr hs).ne',
    volume_Ioi]
  exact ENNReal.zero_lt_top

/-- For $0 < \alpha < 1$, $x \mapsto E_\alpha(x)$ is log-convex on all of $\mathbb{R}$. -/
theorem convexOn_log_mittagLefflerOne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ConvexOn ℝ univ (fun x ↦ log (mittagLefflerOne α x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; set X : ℝ := mittagLefflerOne α x; set Y : ℝ := mittagLefflerOne α y
  have hX : 0 < X := mittagLefflerOne_pos_of_lt_one hα0 hα1 x
  have hY : 0 < Y := mittagLefflerOne_pos_of_lt_one hα0 hα1 y
  have hXY : 0 < X ^ a * Y ^ b := mul_pos (rpow_pos_of_pos hX a) (rpow_pos_of_pos hY b)
  let η : ℝ → ℝ := stableSubDensity (2 * α) 1
  have hint_x := integrableOn_exp_mul_rpow_neg_mul_stableSubDensity hα0 hα1 x
  have hint_y := integrableOn_exp_mul_rpow_neg_mul_stableSubDensity hα0 hα1 y
  have hint_c := integrableOn_exp_mul_rpow_neg_mul_stableSubDensity hα0 hα1 (a * x + b * y)
  have hdiv_le : mittagLefflerOne α (a * x + b * y) / (X ^ a * Y ^ b) ≤ 1 := by
    rw [show mittagLefflerOne α (a * x + b * y) / (X ^ a * Y ^ b) = ∫ s in Ioi (0 : ℝ),
        (exp ((a * x + b * y) * s ^ (-α)) / (X ^ a * Y ^ b)) * η s by
      rw [mittagLefflerOne_eq_integral_stableSubDensity hα0 hα1 (a * x + b * y), div_eq_inv_mul,
        ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [η]; ring,
      ← show (∫ s in Ioi (0 : ℝ),
        (a * (exp (x * s ^ (-α)) / X) + b * (exp (y * s ^ (-α)) / Y)) * η s) = 1 by
      rw [show (fun s : ℝ ↦ (a * (exp (x * s ^ (-α)) / X) + b * (exp (y * s ^ (-α)) / Y)) * η s) =
          fun s : ℝ ↦ (a / X) * (exp (x * s ^ (-α)) * η s) + (b / Y) * (exp (y * s ^ (-α)) * η s)
        from funext fun _ ↦ by ring,
        integral_add (hint_x.const_mul (a / X)) (hint_y.const_mul (b / Y)), integral_const_mul,
        integral_const_mul, ← mittagLefflerOne_eq_integral_stableSubDensity hα0 hα1 x,
        ← mittagLefflerOne_eq_integral_stableSubDensity hα0 hα1 y]
      dsimp only [X, Y]; rw [div_mul_cancel₀ _ hX.ne', div_mul_cancel₀ _ hY.ne', hab]]
    refine setIntegral_mono_on
      (IntegrableOn.congr_fun (hint_c.const_mul (X ^ a * Y ^ b)⁻¹)
        (fun _ _ ↦ by dsimp only [η]; ring) measurableSet_Ioi)
      (IntegrableOn.congr_fun ((hint_x.const_mul (a / X)).add (hint_y.const_mul (b / Y)))
        (fun _ _ ↦ by simp only [Pi.add_apply, η]; ring) measurableSet_Ioi)
      measurableSet_Ioi fun s _ ↦ mul_le_mul_of_nonneg_right ?_ (stableSubDensity_nonneg _ _ _)
    have hgm := geom_mean_le_arith_mean2_weighted ha hb
      (div_nonneg (exp_pos (x * s ^ (-α))).le hX.le)
      (div_nonneg (exp_pos (y * s ^ (-α))).le hY.le) hab
    rwa [← show (exp (x * s ^ (-α)) / X) ^ a * (exp (y * s ^ (-α)) / Y) ^ b =
        exp ((a * x + b * y) * s ^ (-α)) / (X ^ a * Y ^ b) by
      rw [div_rpow (exp_pos _).le hX.le, div_rpow (exp_pos _).le hY.le, ← Real.exp_mul,
        ← Real.exp_mul, div_mul_div_comm, ← exp_add]; congr 2; ring]
  exact (log_le_log (mittagLefflerOne_pos_of_lt_one hα0 hα1 _)
    ((div_le_one hXY).mp hdiv_le)).trans_eq (by
      rw [log_mul (rpow_pos_of_pos hX a).ne' (rpow_pos_of_pos hY b).ne', log_rpow hX, log_rpow hY])

end StableSubordinatorMGF

end Papers.arxiv_2111_02747
