module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Buzzegoli, "Functional relations for
   hyperbolic cosecant series", arXiv:2102.08676v1, https://arxiv.org/abs/2102.08676. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import PaperLib.NumberTheory.BernoulliPolynomial.HigherOrderBernoulli
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Generalized Bernoulli Generating Functions, Gamma-Ratio Identities, and Residue Polynomials

This module formalizes, under standard Lean axioms, the complex exponential generating functions of
Bernoulli numbers, Bernoulli polynomials, and generalized (higher-order) Bernoulli polynomials on
$\{x \in \mathbb{C} : \|x\| < 2\pi\}$, the finite higher-order Bernoulli representations of
Gamma-function ratios $\Gamma(z + \alpha) / \Gamma(z - \beta)$ and their even/odd specializations
and special zeros, the incomplete-Bell-polynomial and recursive expansions of
$B_n^{(2m+2)}(m + 1)$ with closed-form polynomials up to $n = 10$, the Ramanujan, generalized
Ramanujan, hyperbolic Bernoulli, and asymptotic polynomials in $\mathbb{C}[X]$ with
$A_{2m+2} = \mathcal{B}_{2m+2}$ and zeros at $\pm 2\pi i$, and the appendix residue derivative and
Faà di Bruno evaluations from M. Buzzegoli, *Functional relations for hyperbolic cosecant series*
(`arXiv:2102.08676`, `arXiv:2102.08676v1`).

## Main declarations

- `hasSum_bernoulli_div_factorial`, `hasSum_bernoulliPoly_div_factorial`,
  `hasSum_higherOrderBernoulli_div_factorial`, `iteratedDeriv_bernoulliGenKernel_pow_mul_exp_zero`.
- `higherOrderBernoulli_succ_self`, `ascPochhammer_comp_eq_sum_higherOrderBernoulli`,
  `gamma_add_div_gamma_sub_eq_sum`, `tendsto_gamma_add_div_gamma_sub`,
  `gamma_add_succ_div_gamma_sub_eq_sum`, `gamma_ratio_even_combination_eq_sum`.
- `higherOrderBernoulli_two_mul_add_one_eval_zero`, `higherOrderBernoulli_even_eval_eq_neg_sum`,
  `sum_bernoulli_mul_higherOrderBernoulli_eq_zero`, `higherOrderBernoulli_eval_zero_deg` ..
  `higherOrderBernoulli_eval_ten_deg`, `higherOrderBernoulli_eval_eq_sum_incompleteBellPoly`.
- `ramanujanPoly`, `genRamanujanPoly`, `hyperbolicBernoulliPoly`, `asympPolyA`,
  `asympPolyA_eq_hyperbolicBernoulliPoly`, `hyperbolicBernoulliPoly_eval_two_pi_I`,
  `hyperbolicBernoulliPoly_eval_neg_two_pi_I`, `residueFactorF`, `residueFactorH`,
  `residue_iteratedDeriv_eq_hyperbolicBernoulliPoly_eval`,
  `iteratedDeriv_residueFactorF_zero_eq_sum_incompleteBellPoly`,
  `hyperbolicBernoulliPoly_eval_eq_faaDiBruno_sum`.

## Source correspondence (`main.tex`, `arXiv:2102.08676v1`)

- Def. 1.3 (`\label{def:bernpoly}`), Eqs. (`\label{eq:RamPol}`), (`\label{eq:PolynB}`), lines
  235–247: `hasSum_bernoulli_div_factorial`, `hasSum_bernoulli_div_factorial_of_ne_zero`,
  `hasSum_bernoulliPoly_div_factorial_of_ne_zero`, `hasSum_higherOrderBernoulli_div_factorial`,
  `ramanujanPoly`, `genRamanujanPoly`, `hyperbolicBernoulliPoly`.
- Thm. 3.1 (`\label{thm:gammaratiorepgen}`), Prop. 3.2 (`\label{prop:gammaratiorep}`), Lemmas
  3.4–3.5 (`\label{lemma:ZerosGenBer}`, `\label{eq:IdentZeros}`): `higherOrderBernoulli_succ_self`
  .. `sum_bernoulli_mul_higherOrderBernoulli_eq_zero`.
- Prop. 4.5 (`\label{prop:RelOrdGenBer}`), Elezović's recurrence (lines 1345–1348), Cor. 4.6
  (`\label{cor:SpecialValuesGenBer}`): `descFactorial_cast_eq_div_factorial` ..
  `higherOrderBernoulli_eval_ten_deg`.
- Eq. (`\label{eq:AsymS}`), Prop. 5.3 (`\label{prop:AltPolB}`), Cor. 5.4, Appendix A
  (`\label{sec:residue}`): `asympPolyA` ..
  `faaDiBruno_truncated_sum_ne_hyperbolicBernoulliPoly_eval_zero`.

## Formalization notes

- Appendix A, Eq. (`\label{resFaaBruno}`) (lines 2540–2543 of `arXiv:2102.08676v1`): at $k = 2m + 2$
  ($n = 0$), $F^{(0)}(0) = 2^{2m+2} Y_{0,0} = 2^{2m+2}$ rather than $\sum_{s=1}^0 (\cdots) = 0$.
  Including $s = 0$ (or separating $k = 2m + 2$) gives exact equality
  (`hyperbolicBernoulliPoly_eval_eq_faaDiBruno_sum`,
  `faaDiBruno_truncated_sum_ne_hyperbolicBernoulliPoly_eval_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2102_08676

open Complex Filter Finset Topology
open scoped NNReal Polynomial PowerSeries

/-! ### 1. Analytic exponential generating functions of generalized Bernoulli polynomials -/

private lemma iteratedDeriv_exp_const_mul (t : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ Complex.exp (t * z)) =
      fun z : ℂ ↦ t ^ n * Complex.exp (t * z) := by
  induction n with
  | zero => ext z; simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]; ext z
    have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (t * w)) (Complex.exp (t * z) * t) z := by
      simpa only [mul_one] using ((hasDerivAt_id' z).const_mul t).cexp
    exact (hexp.const_mul (t ^ n)).deriv.trans (by ring)

private lemma differentiableOn_bernoulliGenKernel_pow_mul_exp (m : ℕ) (t : ℂ) :
    DifferentiableOn ℂ
      (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ m * Complex.exp (t * z))
      {z : ℂ | ‖z‖ < 2 * Real.pi} := fun _ hz ↦
  (((Bernoulli.differentiableAt_bernoulliGenKernel 0 hz).pow m).mul
    ((differentiableAt_id.const_mul t).cexp)).differentiableWithinAt

private lemma analyticAt_bernoulliGenKernel_pow_mul_exp (m : ℕ) (t : ℂ) {z : ℂ}
    (hz : ‖z‖ < 2 * Real.pi) :
    AnalyticAt ℂ (fun w : ℂ ↦ Bernoulli.bernoulliGenKernel 0 w ^ m * Complex.exp (t * w)) z :=
  ((differentiableOn_bernoulliGenKernel_pow_mul_exp m t).analyticOnNhd
    (isOpen_lt continuous_norm continuous_const)) z hz

private lemma hasSum_iteratedDeriv_zero_div_factorial {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g {z : ℂ | ‖z‖ < r}) {x : ℂ} (hx : ‖x‖ < r) :
    HasSum (fun n : ℕ ↦ iteratedDeriv n g 0 / (n.factorial : ℂ) * x ^ n) (g x) := by
  let R : ℝ := (‖x‖ + r) / 2
  have hR0 : 0 < R := by dsimp only [R]; linarith [norm_nonneg x]
  have hRr : R < r := by dsimp only [R]; linarith
  have hd : DifferentiableOn ℂ g (Metric.closedBall 0 R) := hg.mono fun w hw ↦
    lt_of_le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right] using hw) hRr
  let Rnn : ℝ≥0 := ⟨R, hR0.le⟩
  have hRnn : (0 : ℝ≥0) < Rnn := by exact_mod_cast hR0
  have hmem : x ∈ Metric.eball (0 : ℂ) Rnn := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe]
    exact_mod_cast (show ‖x‖ < R by dsimp only [R]; linarith)
  have hsum := (hd.hasFPowerSeriesOnBall hRnn).hasSum hmem
  rw [zero_add] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  have hfac := (hd.hasFPowerSeriesOnBall hRnn).factorial_smul (1 : ℂ) n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const_one, one_smul,
    nsmul_eq_mul] at hfac
  have hone : cauchyPowerSeries g 0 R n (fun _ ↦ (1 : ℂ)) =
      iteratedDeriv n g 0 / (n.factorial : ℂ) := by
    rwa [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_comm]
  have hx_eq : cauchyPowerSeries g 0 R n (fun _ ↦ x) =
      iteratedDeriv n g 0 / (n.factorial : ℂ) * x ^ n := by
    conv_lhs => rw [show (fun _ : Fin n ↦ x) = fun _ : Fin n ↦ x • (1 : ℂ) by ext; simp]
    rw [(cauchyPowerSeries g 0 R n).map_smul_univ]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hone]; ring
  exact hx_eq.symm

/-- At $z = 0$, the $n$-th complex derivative of $z \mapsto g(0, z)^m e^{t z}$ equals the
generalized Bernoulli polynomial $B_n^{(m)}(t)$. -/
theorem iteratedDeriv_bernoulliGenKernel_pow_mul_exp_zero (m n : ℕ) (t : ℂ) :
    iteratedDeriv n
        (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ m * Complex.exp (t * z)) 0 =
      Polynomial.aeval t (Polynomial.higherOrderBernoulli m n) := by
  induction m generalizing n with
  | zero =>
    rw [show (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ 0 * Complex.exp (t * z)) =
      fun z : ℂ ↦ Complex.exp (t * z) by ext z; simp, iteratedDeriv_exp_const_mul,
      Polynomial.higherOrderBernoulli_zero_left]; simp
  | succ m ih =>
    rw [show (fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ (m + 1) * Complex.exp (t * z)) =
      ((Bernoulli.bernoulliGenKernel 0) *
        fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z ^ m * Complex.exp (t * z)) by
      ext z; rw [Pi.mul_apply, pow_succ', mul_assoc],
      iteratedDeriv_mul
        ((Bernoulli.analyticAt_bernoulliGenKernel 0 (by simp [Real.pi_pos])).contDiffAt.of_le
          (le_top : (n : WithTop ℕ∞) ≤ _))
        ((analyticAt_bernoulliGenKernel_pow_mul_exp m t (by simp [Real.pi_pos])).contDiffAt.of_le
          (le_top : (n : WithTop ℕ∞) ≤ _))]
    have hconv := Polynomial.aeval_higherOrderBernoulli_add_order 1 m n (0 : ℂ) t
    rw [zero_add, add_comm 1 m] at hconv; rw [hconv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Bernoulli.iteratedDeriv_bernoulliGenKernel_zero, ih (n - i),
      Polynomial.higherOrderBernoulli_one_left]

/-- Analytic exponential generating series of the Bernoulli numbers on $\|x\| < 2\pi$:
$\sum_{n=0}^{\infty} \frac{B_n}{n!} x^n = g(0, x)$. -/
theorem hasSum_bernoulli_div_factorial {x : ℂ} (hx : ‖x‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) / (n.factorial : ℂ) * x ^ n)
      (Bernoulli.bernoulliGenKernel 0 x) :=
  (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hx).congr_fun fun n ↦ by
    rw [← Polynomial.higherOrderBernoulli_one_left, Polynomial.aeval_higherOrderBernoulli_zero,
      higherOrderBernoulli_one_left, eq_ratCast, (mul_div_right_comm _ _ _).symm]

/-- Away from $x = 0$ on $\|x\| < 2\pi$, $\sum_{n=0}^{\infty} \frac{B_n}{n!} x^n =
\frac{x}{e^x - 1}$. -/
theorem hasSum_bernoulli_div_factorial_of_ne_zero {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ (bernoulli n : ℂ) / (n.factorial : ℂ) * x ^ n)
      (x / (Complex.exp x - 1)) := by
  simpa [Bernoulli.bernoulliGenKernel_of_ne_zero 0 hx0] using hasSum_bernoulli_div_factorial hx

/-- Analytic exponential generating series of the Bernoulli polynomials on $\|x\| < 2\pi$:
$\sum_{n=0}^{\infty} \frac{B_n(t)}{n!} x^n = g(t, x)$. -/
theorem hasSum_bernoulliPoly_div_factorial (t : ℂ) {x : ℂ} (hx : ‖x‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval t (Polynomial.bernoulli n) / (n.factorial : ℂ) * x ^ n)
      (Bernoulli.bernoulliGenKernel t x) :=
  (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial t hx).congr_fun fun _ ↦
    (mul_div_right_comm _ _ _).symm

/-- Away from $x = 0$ on $\|x\| < 2\pi$, $\sum_{n=0}^{\infty} \frac{B_n(t)}{n!} x^n =
\frac{x e^{t x}}{e^x - 1}$. -/
theorem hasSum_bernoulliPoly_div_factorial_of_ne_zero (t : ℂ) {x : ℂ} (hx0 : x ≠ 0)
    (hx : ‖x‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval t (Polynomial.bernoulli n) / (n.factorial : ℂ) * x ^ n)
      (x * Complex.exp (t * x) / (Complex.exp x - 1)) := by
  simpa [Bernoulli.bernoulliGenKernel_of_ne_zero t hx0] using
    hasSum_bernoulliPoly_div_factorial t hx

/-- Analytic exponential generating series of generalized Bernoulli polynomials $B_n^{(m)}(t)$ on
$\|x\| < 2\pi$: $\sum_{n=0}^{\infty} \frac{B_n^{(m)}(t)}{n!} x^n = g(0, x)^m e^{t x}$. -/
theorem hasSum_higherOrderBernoulli_div_factorial (m : ℕ) (t : ℂ) {x : ℂ} (hx : ‖x‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦
      Polynomial.aeval t (Polynomial.higherOrderBernoulli m n) / (n.factorial : ℂ) * x ^ n)
      (Bernoulli.bernoulliGenKernel 0 x ^ m * Complex.exp (t * x)) :=
  (hasSum_iteratedDeriv_zero_div_factorial Real.two_pi_pos
    (differentiableOn_bernoulliGenKernel_pow_mul_exp m t) hx).congr_fun fun n ↦ by
    rw [iteratedDeriv_bernoulliGenKernel_pow_mul_exp_zero]

/-- Away from $x = 0$ on $\|x\| < 2\pi$,
$\sum_{n=0}^{\infty} \frac{B_n^{(m)}(t)}{n!} x^n = \left(\frac{x}{e^x - 1}\right)^m e^{t x}$. -/
theorem hasSum_higherOrderBernoulli_div_factorial_of_ne_zero (m : ℕ) (t : ℂ) {x : ℂ}
    (hx0 : x ≠ 0) (hx : ‖x‖ < 2 * Real.pi) :
    HasSum (fun n : ℕ ↦
      Polynomial.aeval t (Polynomial.higherOrderBernoulli m n) / (n.factorial : ℂ) * x ^ n)
      ((x / (Complex.exp x - 1)) ^ m * Complex.exp (t * x)) := by
  simpa [Bernoulli.bernoulliGenKernel_of_ne_zero 0 hx0] using
    hasSum_higherOrderBernoulli_div_factorial m t hx

/-! ### 2. Higher-order Bernoulli representation of Gamma-function ratios -/

private lemma eq_zero_of_eval_nat_succ_eq_zero {p : ℚ[X]}
    (hp : ∀ k : ℕ, p.eval ((k + 1 : ℕ) : ℚ) = 0) : p = 0 := by
  classical
  by_contra hne
  let f : ℕ → ℚ := fun k ↦ ((k + 1 : ℕ) : ℚ)
  have hf_inj : Function.Injective f := fun a b hab ↦ by
    have := Nat.cast_injective hab; omega
  let S : Finset ℚ := (Finset.range (p.natDegree + 1)).image f
  have : S.card = p.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  have : S.card ≤ p.roots.toFinset.card := Finset.card_le_card fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hp k))
  have := Multiset.toFinset_card_le p.roots; have := Polynomial.card_roots' p; omega

/-- Falling-root factorization $B_N^{(N + 1)}(X) = \prod_{j = 0}^{N - 1} (X - (j + 1))$ in
$\mathbb{Q}[X]$. -/
theorem higherOrderBernoulli_succ_self (N : ℕ) :
    Polynomial.higherOrderBernoulli (N + 1) N =
      ∏ j ∈ Finset.range N, (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : ℚ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    let P : ℕ → ℚ[X] := fun m ↦
      ∏ j ∈ Finset.range m, (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : ℚ))
    change Polynomial.higherOrderBernoulli (N + 2) (N + 1) = P (N + 1)
    have hdiffL : (Polynomial.higherOrderBernoulli (N + 2) (N + 1)).comp (Polynomial.X + 1) -
        Polynomial.higherOrderBernoulli (N + 2) (N + 1) = Polynomial.C ((N + 1 : ℕ) : ℚ) * P N := by
      have h := Polynomial.higherOrderBernoulli_succ_comp_X_add_one_sub (N + 1) (N + 1)
      rwa [ite_eq_right (Nat.succ_ne_zero N), Nat.add_sub_cancel, ih] at h
    have hcompP : (P (N + 1)).comp (Polynomial.X + 1) = P N * Polynomial.X := by
      dsimp only [P]; rw [Polynomial.prod_comp]
      have hshift : (∏ j ∈ Finset.range (N + 1),
          (Polynomial.X - Polynomial.C ((j + 1 : ℕ) : ℚ)).comp (Polynomial.X + 1)) =
          ∏ j ∈ Finset.range (N + 1), (Polynomial.X - Polynomial.C (j : ℚ)) :=
        Finset.prod_congr rfl fun j _ ↦ by
          rw [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
            Nat.cast_one, map_add, map_one]; ring
      rw [hshift, Finset.prod_range_succ']; simp
    have hdiffR : (P (N + 1)).comp (Polynomial.X + 1) - P (N + 1) =
        Polynomial.C ((N + 1 : ℕ) : ℚ) * P N := by
      have hsuccP : P (N + 1) = P N * (Polynomial.X - Polynomial.C ((N + 1 : ℕ) : ℚ)) :=
        Finset.prod_range_succ _ N
      rw [hcompP, hsuccP]; ring
    have hevalL : (Polynomial.higherOrderBernoulli (N + 2) (N + 1)).eval 1 = 0 := by
      have hlag := PowerSeries.coeff_bernoulliPowerSeries_pow_succ_mul_exp (R := ℚ) (r := N + 1)
        (Nat.succ_pos N)
      have hps := PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp (R := ℚ) (N + 2) 1
      rw [PowerSeries.rescale_one, RingHom.id_apply] at hps
      rw [← hps, PowerSeries.coeff_higherOrderBernoulliPoly, smul_eq_mul, Polynomial.aeval_def,
        Algebra.algebraMap_self, Polynomial.eval₂_id] at hlag
      exact (mul_eq_zero.mp hlag).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N + 1))))
    have hevalR : (P (N + 1)).eval 1 = 0 := by
      dsimp only [P]; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos N)) (by simp)
    let D : ℚ[X] := Polynomial.higherOrderBernoulli (N + 2) (N + 1) - P (N + 1)
    have hD_step : D.comp (Polynomial.X + 1) = D := by
      dsimp only [D]; rw [Polynomial.sub_comp]; linear_combination hdiffL - hdiffR
    refine sub_eq_zero.mp (eq_zero_of_eval_nat_succ_eq_zero fun k ↦ ?_)
    induction k with
    | zero => simp [hevalL, hevalR]
    | succ k ihk =>
      have hstep := congrArg (Polynomial.eval ((k + 1 : ℕ) : ℚ)) hD_step
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        at hstep
      rw [show (((k + 1 + 1 : ℕ) : ℚ)) = ((k + 1 : ℕ) : ℚ) + 1 by push_cast; ring]
      exact hstep.trans ihk

private lemma ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (n : ℕ) (x : R) :
    (ascPochhammer R n).eval x = ∏ j ∈ Finset.range n, (x + (j : R)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

private lemma choose_eq_div_factorial {K : Type*} [Field K] [CharZero K] {N i : ℕ} (hi : i ≤ N) :
    (N.choose i : K) = (N.factorial : K) / ((i.factorial : K) * ((N - i).factorial : K)) :=
  eq_div_of_mul_eq
    (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - i))))
    (by rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi)

private abbrev choose_eq_div_factorial_complex {N i : ℕ} (hi : i ≤ N) :=
  choose_eq_div_factorial (K := ℂ) hi
private abbrev choose_eq_div_factorial_rat {N i : ℕ} (hi : i ≤ N) :=
  choose_eq_div_factorial (K := ℚ) hi

/-- Polynomial identity in $\mathbb{Q}[X]$ expanding $(X - \beta)_{\alpha + \beta}$ in terms of
higher-order Bernoulli values at $\alpha$. -/
theorem ascPochhammer_comp_eq_sum_higherOrderBernoulli (α β : ℕ) :
    (ascPochhammer ℚ (α + β)).comp (Polynomial.X - Polynomial.C (β : ℚ)) =
      ∑ i ∈ Finset.range (α + β + 1),
        Polynomial.C ((((α + β).factorial : ℚ) /
            ((i.factorial : ℚ) * (((α + β - i).factorial : ℚ)))) *
          (Polynomial.higherOrderBernoulli (1 + α + β) (α + β - i)).eval (α : ℚ)) *
          Polynomial.X ^ i := by
  apply Polynomial.funext; intro q
  rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    ascPochhammer_eval_eq_prod_range, Polynomial.eval_finsetSum]
  have hprod : (∏ j ∈ Finset.range (α + β), (q - (β : ℚ) + (j : ℚ))) =
      (Polynomial.higherOrderBernoulli (1 + α + β) (α + β)).eval ((α : ℚ) + q) := by
    rw [show 1 + α + β = α + β + 1 by omega, higherOrderBernoulli_succ_self (α + β),
      Polynomial.eval_prod]
    conv_rhs => rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjlt : j < α + β := Finset.mem_range.mp hj
    have hq : (((α + β - 1 - j + 1 : ℕ) : ℚ)) + (j : ℚ) = (α : ℚ) + (β : ℚ) := by
      exact_mod_cast (by omega : α + β - 1 - j + 1 + j = α + β)
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; linarith
  rw [hprod]
  have happ := Polynomial.aeval_higherOrderBernoulli_add (R := ℚ) (1 + α + β) (α + β) (α : ℚ) q
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at happ
  rw [happ, ← Finset.sum_range_reflect]
  simp only [Nat.add_succ_sub_one, add_zero]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ α + β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.choose_symm hle, Nat.sub_sub_self hle, choose_eq_div_factorial_rat hle,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Polynomial product form of the higher-order Bernoulli Gamma-ratio expansion for all
$z \in \mathbb{C}$ and $\alpha, \beta \in \mathbb{N}$. -/
theorem prod_sub_eq_sum_higherOrderBernoulli (α β : ℕ) (z : ℂ) :
    ∏ j ∈ Finset.range (α + β), (z - (β : ℂ) + (j : ℂ)) =
      ∑ i ∈ Finset.range (α + β + 1),
        (((α + β).factorial : ℂ) / ((i.factorial : ℂ) * ((α + β - i).factorial : ℂ))) *
          (((Polynomial.higherOrderBernoulli (1 + α + β) (α + β - i)).eval (α : ℚ) : ℚ) : ℂ) *
          z ^ i := by
  have hp := congrArg (Polynomial.aeval z) (ascPochhammer_comp_eq_sum_higherOrderBernoulli α β)
  have hlhs :
      Polynomial.aeval z ((ascPochhammer ℚ (α + β)).comp (Polynomial.X - Polynomial.C (β : ℚ))) =
        ∏ j ∈ Finset.range (α + β), (z - (β : ℂ) + (j : ℂ)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_comp, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      Polynomial.eval₂_C, map_natCast, ← ascPochhammer_eval₂ (algebraMap ℚ ℂ),
      ascPochhammer_eval_eq_prod_range]
  rw [hlhs, map_sum] at hp
  refine hp.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, eq_ratCast]
  push_cast; rfl

/-- Exact higher-order Bernoulli representation of $\Gamma(z + \alpha) / \Gamma(z - \beta)$ away
from the poles $z - \beta \in \{0, -1, -2, \dots\}$. -/
theorem gamma_add_div_gamma_sub_eq_sum (α β : ℕ) {z : ℂ}
    (hz : ∀ n : ℕ, z - (β : ℂ) + (n : ℂ) ≠ 0) :
    Complex.Gamma (z + (α : ℂ)) / Complex.Gamma (z - (β : ℂ)) =
      ∑ i ∈ Finset.range (α + β + 1),
        (((α + β).factorial : ℂ) / ((i.factorial : ℂ) * ((α + β - i).factorial : ℂ))) *
          (((Polynomial.higherOrderBernoulli (1 + α + β) (α + β - i)).eval (α : ℚ) : ℚ) : ℂ) *
          z ^ i := by
  have hz' : ∀ k : ℕ, z - (β : ℂ) ≠ -(k : ℂ) := fun k hk ↦ hz k (by linear_combination hk)
  rw [show z + (α : ℂ) = (z - (β : ℂ)) + ((α + β : ℕ) : ℂ) by push_cast; ring,
    Complex.Gamma_add_nat_div_Gamma_eq (z - (β : ℂ)) hz',
    ascPochhammer_eval_eq_prod_range, prod_sub_eq_sum_higherOrderBernoulli]

private lemma eventually_nhdsWithin_ne_intCast (z : ℂ) :
    ∀ᶠ w : ℂ in 𝓝[≠] z, ∀ m : ℤ, w ≠ (m : ℂ) := by
  by_cases hz_int : ∃ k : ℤ, z = (k : ℂ)
  · rcases hz_int with ⟨k, rfl⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (k : ℂ) zero_lt_one)] with w hw_ne hw_ball m rfl
    have habs : (1 : ℝ) ≤ |(m - k : ℤ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hw_ne (by simp [h]))
    rw [Int.cast_abs] at habs
    rw [Metric.mem_ball, Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast] at hw_ball
    linarith
  · push Not at hz_int
    by_cases him : z.im ≠ 0
    · filter_upwards [nhdsWithin_le_nhds
        ((isOpen_ne.preimage Complex.continuous_im).mem_nhds him)] with w hw m rfl
      exact hw (Complex.intCast_im m)
    · push Not at him
      have hz_re : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him)
      let k : ℤ := ⌊z.re⌋
      have hk_lt : (k : ℝ) < z.re :=
        lt_of_le_of_ne (Int.floor_le z.re) (fun h ↦ hz_int k (by rw [hz_re, ← h]; norm_cast))
      have hlt_succ : z.re < ((k + 1 : ℤ) : ℝ) := by simp [k, Int.lt_floor_add_one]
      have hopen : {w : ℂ | (k : ℝ) < w.re ∧ w.re < ((k + 1 : ℤ) : ℝ)} ∈ 𝓝 z :=
        ((isOpen_lt continuous_const Complex.continuous_re).inter
          (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨hk_lt, hlt_succ⟩
      filter_upwards [nhdsWithin_le_nhds hopen] with w ⟨hw1, hw2⟩ m rfl
      change (k : ℝ) < ((m : ℂ)).re at hw1
      change ((m : ℂ)).re < ((k + 1 : ℤ) : ℝ) at hw2
      rw [Complex.intCast_re] at hw1 hw2
      have : k < m := by exact_mod_cast hw1
      have : m < k + 1 := by exact_mod_cast hw2
      omega

/-- Removable-singularity punctured-neighborhood limit of $\Gamma(w + \alpha) / \Gamma(w - \beta)$
at every $z \in \mathbb{C}$ (including poles of the denominator). -/
theorem tendsto_gamma_add_div_gamma_sub (α β : ℕ) (z : ℂ) :
    Tendsto (fun w : ℂ ↦ Complex.Gamma (w + (α : ℂ)) / Complex.Gamma (w - (β : ℂ))) (𝓝[≠] z)
      (𝓝 (∑ i ∈ Finset.range (α + β + 1),
        (((α + β).factorial : ℂ) / ((i.factorial : ℂ) * ((α + β - i).factorial : ℂ))) *
          (((Polynomial.higherOrderBernoulli (1 + α + β) (α + β - i)).eval (α : ℚ) : ℚ) : ℂ) *
          z ^ i)) := by
  rw [← prod_sub_eq_sum_higherOrderBernoulli]
  have hcont : Continuous fun w : ℂ ↦ ∏ j ∈ Finset.range (α + β), (w - (β : ℂ) + (j : ℂ)) := by
    fun_prop
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_nhdsWithin_ne_intCast z] with w hw
  rw [prod_sub_eq_sum_higherOrderBernoulli]
  exact (gamma_add_div_gamma_sub_eq_sum α β fun n hwn ↦
    hw ((β : ℤ) - (n : ℤ)) (by push_cast; linear_combination hwn)).symm

/-! ### 3. Odd and even Gamma-ratio specializations and special zeros -/

private lemma sum_range_two_mul_add_one {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M)
    (hodd : ∀ k < m, f (2 * k + 1) = 0) :
    ∑ j ∈ Finset.range (2 * m + 1), f j = ∑ i ∈ Finset.range (m + 1), f (2 * i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih fun k hk ↦ hodd k (by omega), hodd m (Nat.lt_succ_self m),
      add_zero]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]

private lemma sum_range_two_mul_add_two_odd {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M)
    (heven : ∀ k ≤ m, f (2 * k) = 0) :
    ∑ j ∈ Finset.range (2 * m + 2), f j = ∑ i ∈ Finset.range (m + 1), f (2 * i + 1) := by
  induction m with
  | zero =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      heven 0 le_rfl, zero_add, Finset.sum_range_one]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih fun k hk ↦ heven k (by omega),
      show 2 * m + 2 = 2 * (m + 1) by omega, heven (m + 1) le_rfl, add_zero]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]

/-- At the midpoint $t = m + 1$, every odd-degree higher-order Bernoulli polynomial
$B_{2k+1}^{(2m+2)}(m + 1)$ vanishes. -/
theorem higherOrderBernoulli_eval_odd_deg (m k : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * k + 1)).eval ((m + 1 : ℕ) : ℚ) = 0 := by
  have href :=
    Polynomial.aeval_higherOrderBernoulli_sub (R := ℚ) (2 * m + 2) (2 * k + 1) ((m + 1 : ℕ) : ℚ)
  simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at href
  rw [show ((2 * m + 2 : ℕ) : ℚ) - ((m + 1 : ℕ) : ℚ) = ((m + 1 : ℕ) : ℚ) by push_cast; ring,
    show (-1 : ℚ) ^ (2 * k + 1) = -1 by rw [pow_add, pow_mul]; norm_num] at href
  linarith

/-- Polynomial product form of the odd Gamma-ratio specialization for all $m \in \mathbb{N}$ and
$z \in \mathbb{C}$. -/
theorem prod_sub_eq_sum_odd_higherOrderBernoulli (m : ℕ) (z : ℂ) :
    ∏ j ∈ Finset.range (2 * m + 1), (z - (m : ℂ) + (j : ℂ)) =
      ∑ i ∈ Finset.range (m + 1),
        (((2 * m + 1).factorial : ℂ) /
            (((2 * i + 1).factorial : ℂ) * (((2 * m - 2 * i).factorial : ℂ)))) *
          (((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * i)).eval
            ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) * z ^ (2 * i + 1) := by
  have h := prod_sub_eq_sum_higherOrderBernoulli (m + 1) m z
  rw [show m + 1 + m = 2 * m + 1 by omega, show 1 + (m + 1) + m = 2 * m + 2 by omega] at h
  rw [h, show 2 * m + 1 + 1 = 2 * m + 2 from rfl, sum_range_two_mul_add_two_odd m _ fun k hk ↦ ?_]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show 2 * m + 1 - (2 * i + 1) = 2 * m - 2 * i by omega]
  · rw [show 2 * m + 1 - 2 * k = 2 * (m - k) + 1 by omega,
      higherOrderBernoulli_eval_odd_deg m (m - k), Rat.cast_zero, mul_zero, zero_mul]

/-- Odd Gamma-ratio specialization away from poles:
$\frac{\Gamma(z + m + 1)}{\Gamma(z - m)} = \sum_{i=0}^m \frac{(2m+1)!}{(2i+1)!\,(2m-2i)!}
B_{2m-2i}^{(2m+2)}(m + 1)\, z^{2i+1}$. -/
theorem gamma_add_succ_div_gamma_sub_eq_sum (m : ℕ) {z : ℂ}
    (hz : ∀ n : ℕ, z - (m : ℂ) + (n : ℂ) ≠ 0) :
    Complex.Gamma (z + (m : ℂ) + 1) / Complex.Gamma (z - (m : ℂ)) =
      ∑ i ∈ Finset.range (m + 1),
        (((2 * m + 1).factorial : ℂ) /
            (((2 * i + 1).factorial : ℂ) * (((2 * m - 2 * i).factorial : ℂ)))) *
          (((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * i)).eval
            ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) * z ^ (2 * i + 1) := by
  rw [show z + (m : ℂ) + 1 = z + ((m + 1 : ℕ) : ℂ) by push_cast; ring,
    gamma_add_div_gamma_sub_eq_sum (m + 1) m hz, ← prod_sub_eq_sum_higherOrderBernoulli,
    show m + 1 + m = 2 * m + 1 by omega, prod_sub_eq_sum_odd_higherOrderBernoulli]

/-- Removable-singularity punctured-neighborhood limit of $\Gamma(w + m + 1) / \Gamma(w - m)$ at
every $z \in \mathbb{C}$. -/
theorem tendsto_gamma_add_succ_div_gamma_sub (m : ℕ) (z : ℂ) :
    Tendsto (fun w : ℂ ↦ Complex.Gamma (w + (m : ℂ) + 1) / Complex.Gamma (w - (m : ℂ))) (𝓝[≠] z)
      (𝓝 (∑ i ∈ Finset.range (m + 1),
        (((2 * m + 1).factorial : ℂ) /
            (((2 * i + 1).factorial : ℂ) * (((2 * m - 2 * i).factorial : ℂ)))) *
          (((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * i)).eval
            ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) * z ^ (2 * i + 1))) := by
  have h := tendsto_gamma_add_div_gamma_sub (m + 1) m z
  rw [← prod_sub_eq_sum_higherOrderBernoulli, show m + 1 + m = 2 * m + 1 by omega,
    prod_sub_eq_sum_odd_higherOrderBernoulli] at h
  exact h.congr fun w ↦ by push_cast; ring_nf

/-- Polynomial product form of the even Gamma-ratio combination for all $m \in \mathbb{N}$ and
$z \in \mathbb{C}$. -/
theorem prod_sub_add_prod_sub_add_one_eq_sum_even_higherOrderBernoulli (m : ℕ) (z : ℂ) :
    (∏ j ∈ Finset.range (2 * m), (z - (m : ℂ) + (j : ℂ))) +
        (∏ j ∈ Finset.range (2 * m), (z - (m : ℂ) + 1 + (j : ℂ))) =
      ∑ i ∈ Finset.range (m + 1),
        (2 * ((2 * m).factorial : ℂ) /
            (((2 * i).factorial : ℂ) * (((2 * m - 2 * i).factorial : ℂ)))) *
          (((Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m - 2 * i)).eval (m : ℚ) : ℚ) : ℂ) *
          z ^ (2 * i) := by
  have hp1 := prod_sub_eq_sum_higherOrderBernoulli m m z
  rw [show m + m = 2 * m by omega, show 1 + m + m = 2 * m + 1 by omega] at hp1
  have hp2 : (∏ j ∈ Finset.range (2 * m), (z - (m : ℂ) + 1 + (j : ℂ))) =
      ∑ i ∈ Finset.range (2 * m + 1),
        (((2 * m).factorial : ℂ) / ((i.factorial : ℂ) * (((2 * m - i).factorial : ℂ)))) *
          (((Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m - i)).eval
            ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) * z ^ i := by
    cases m with
    | zero => simp
    | succ m' =>
      have h := prod_sub_eq_sum_higherOrderBernoulli (m' + 2) m' z
      rw [show m' + 2 + m' = 2 * (m' + 1) by omega,
        show 1 + (m' + 2) + m' = 2 * (m' + 1) + 1 by omega,
        show (m' + 2 : ℕ) = m' + 1 + 1 from rfl] at h
      exact (Finset.prod_congr rfl fun j _ ↦ by push_cast; ring).trans h
  rw [hp1, hp2, ← Finset.sum_add_distrib, sum_range_two_mul_add_one m _ fun k hk ↦ ?_]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have href :=
      Polynomial.aeval_higherOrderBernoulli_sub (R := ℚ) (2 * m + 1) (2 * m - 2 * i) (m : ℚ)
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at href
    rw [show ((2 * m + 1 : ℕ) : ℚ) - (m : ℚ) = ((m + 1 : ℕ) : ℚ) by push_cast; ring,
      show (-1 : ℚ) ^ (2 * m - 2 * i) = 1 by
        rw [show 2 * m - 2 * i = 2 * (m - i) by omega, pow_mul]; norm_num, one_mul] at href
    rw [href]; ring
  · have href :=
      Polynomial.aeval_higherOrderBernoulli_sub (R := ℚ) (2 * m + 1) (2 * m - (2 * k + 1)) (m : ℚ)
    simp only [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at href
    rw [show ((2 * m + 1 : ℕ) : ℚ) - (m : ℚ) = ((m + 1 : ℕ) : ℚ) by push_cast; ring,
      show (-1 : ℚ) ^ (2 * m - (2 * k + 1)) = -1 by
        rw [show 2 * m - (2 * k + 1) = 2 * (m - k - 1) + 1 by omega, pow_add, pow_mul]; norm_num,
      neg_one_mul] at href
    rw [href, Rat.cast_neg]; ring

/-- Even Gamma-ratio combination away from poles:
$\frac{\Gamma(z + m)}{\Gamma(z - m)} + \frac{\Gamma(z + m + 1)}{\Gamma(z - m + 1)} =
\sum_{i=0}^m \frac{2\,(2m)!}{(2i)!\,(2m-2i)!} B_{2m-2i}^{(2m+1)}(m)\, z^{2i}$. -/
theorem gamma_ratio_even_combination_eq_sum (m : ℕ) {z : ℂ}
    (hz : ∀ n : ℕ, z - (m : ℂ) + (n : ℂ) ≠ 0) :
    Complex.Gamma (z + (m : ℂ)) / Complex.Gamma (z - (m : ℂ)) +
        Complex.Gamma (z + (m : ℂ) + 1) / Complex.Gamma (z - (m : ℂ) + 1) =
      ∑ i ∈ Finset.range (m + 1),
        (2 * ((2 * m).factorial : ℂ) /
            (((2 * i).factorial : ℂ) * (((2 * m - 2 * i).factorial : ℂ)))) *
          (((Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m - 2 * i)).eval (m : ℚ) : ℚ) : ℂ) *
          z ^ (2 * i) := by
  have hz1 : ∀ k : ℕ, z - (m : ℂ) ≠ -(k : ℂ) := fun k hk ↦ hz k (by linear_combination hk)
  have hz2 : ∀ k : ℕ, z - (m : ℂ) + 1 ≠ -(k : ℂ) := fun k hk ↦
    hz (k + 1) (by push_cast; linear_combination hk)
  have h1 : Complex.Gamma (z + (m : ℂ)) / Complex.Gamma (z - (m : ℂ)) =
      ∏ j ∈ Finset.range (2 * m), (z - (m : ℂ) + (j : ℂ)) := by
    rw [show z + (m : ℂ) = (z - (m : ℂ)) + ((2 * m : ℕ) : ℂ) by push_cast; ring,
      Complex.Gamma_add_nat_div_Gamma_eq (z - (m : ℂ)) hz1, ascPochhammer_eval_eq_prod_range]
  have h2 : Complex.Gamma (z + (m : ℂ) + 1) / Complex.Gamma (z - (m : ℂ) + 1) =
      ∏ j ∈ Finset.range (2 * m), (z - (m : ℂ) + 1 + (j : ℂ)) := by
    rw [show z + (m : ℂ) + 1 = (z - (m : ℂ) + 1) + ((2 * m : ℕ) : ℂ) by push_cast; ring,
      Complex.Gamma_add_nat_div_Gamma_eq (z - (m : ℂ) + 1) hz2, ascPochhammer_eval_eq_prod_range]
  rw [h1, h2, prod_sub_add_prod_sub_add_one_eq_sum_even_higherOrderBernoulli]

/-- Removable-singularity punctured-neighborhood limit of
$\frac{\Gamma(w + m)}{\Gamma(w - m)} + \frac{\Gamma(w + m + 1)}{\Gamma(w - m + 1)}$ at every
$z \in \mathbb{C}$. -/
theorem tendsto_gamma_ratio_even_combination (m : ℕ) (z : ℂ) :
    Tendsto
      (fun w : ℂ ↦ Complex.Gamma (w + (m : ℂ)) / Complex.Gamma (w - (m : ℂ)) +
        Complex.Gamma (w + (m : ℂ) + 1) / Complex.Gamma (w - (m : ℂ) + 1)) (𝓝[≠] z)
      (𝓝 (∑ i ∈ Finset.range (m + 1),
        (2 * ((2 * m).factorial : ℂ) /
            (((2 * i).factorial : ℂ) * (((2 * m - 2 * i).factorial : ℂ)))) *
          (((Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m - 2 * i)).eval (m : ℚ) : ℚ) : ℂ) *
          z ^ (2 * i))) := by
  rw [← prod_sub_add_prod_sub_add_one_eq_sum_even_higherOrderBernoulli]
  have hcont : Continuous fun w : ℂ ↦
      (∏ j ∈ Finset.range (2 * m), (w - (m : ℂ) + (j : ℂ))) +
        (∏ j ∈ Finset.range (2 * m), (w - (m : ℂ) + 1 + (j : ℂ))) := by fun_prop
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [eventually_nhdsWithin_ne_intCast z] with w hw
  rw [prod_sub_add_prod_sub_add_one_eq_sum_even_higherOrderBernoulli]
  exact (gamma_ratio_even_combination_eq_sum m fun n hwn ↦
    hw ((m : ℤ) - (n : ℤ)) (by push_cast; linear_combination hwn)).symm

/-- Special zeros of odd-order generalized Bernoulli polynomials: for $m \ge 1$,
$B_{2m}^{(2m+1)}(m) = 0$. -/
theorem higherOrderBernoulli_two_mul_add_one_eval_zero {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.higherOrderBernoulli (2 * m + 1) (2 * m)).eval (m : ℚ) = 0 := by
  have h := prod_sub_add_prod_sub_add_one_eq_sum_even_higherOrderBernoulli m 0
  have hp1 : (∏ j ∈ Finset.range (2 * m), ((0 : ℂ) - (m : ℂ) + (j : ℂ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m < 2 * m)) (by ring)
  have hp2 : (∏ j ∈ Finset.range (2 * m), ((0 : ℂ) - (m : ℂ) + 1 + (j : ℂ))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : m - 1 < 2 * m)) (by
      rw [Nat.cast_sub hm, Nat.cast_one]; ring)
  rw [hp1, hp2, add_zero, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m),
    Finset.sum_eq_zero fun i hi ↦ by
      rw [zero_pow (by have := (Finset.mem_Ico.mp hi).1; omega : 2 * i ≠ 0), mul_zero],
    add_zero, mul_zero, pow_zero, mul_one, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one,
    one_mul, mul_div_cancel_right₀ 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m)))] at h
  exact_mod_cast (mul_eq_zero.mp h.symm).resolve_left two_ne_zero

private lemma coeff_bernoulliPowerSeries_rat (n : ℕ) :
    PowerSeries.coeff n (bernoulliPowerSeries ℚ) = bernoulli n / (n.factorial : ℚ) := by
  rw [← pow_one (bernoulliPowerSeries ℚ), ← PowerSeries.higherOrderBernoulli_eq_pow,
    PowerSeries.coeff_higherOrderBernoulli, Algebra.algebraMap_self, RingHom.id_apply,
    higherOrderBernoulli_one_left]

private lemma coeff_one_add_half_X_bernoulli_odd (j : ℕ) :
    PowerSeries.coeff (2 * j + 1) (bernoulliPowerSeries ℚ + (1 / 2 : ℚ) • PowerSeries.X) = 0 := by
  rw [map_add, coeff_bernoulliPowerSeries_rat, PowerSeries.coeff_smul, PowerSeries.coeff_X,
    smul_eq_mul]
  cases j with
  | zero => simp [_root_.bernoulli_one]; norm_num
  | succ j =>
    rw [ite_eq_right (by omega : 2 * (j + 1) + 1 ≠ 1), mul_zero, add_zero,
      bernoulli_eq_zero_of_odd (Nat.odd_iff.mpr (by omega)) (by omega), zero_div]

private lemma coeff_one_add_half_X_bernoulli_even (k : ℕ) :
    PowerSeries.coeff (2 * k) (bernoulliPowerSeries ℚ + (1 / 2 : ℚ) • PowerSeries.X) =
      bernoulli (2 * k) / ((2 * k).factorial : ℚ) := by
  rw [map_add, coeff_bernoulliPowerSeries_rat, PowerSeries.coeff_smul, PowerSeries.coeff_X,
    ite_eq_right (by omega : 2 * k ≠ 1), smul_zero, add_zero]

/-- Even Bernoulli convolution vanishing identity: for every $m \in \mathbb{N}$,
$\sum_{k=0}^{m+1} \frac{B_{2k}\, B_{2m+2-2k}^{(2m+2)}(m + 1)}{(2k)!\,(2m+2-2k)!} = 0$. -/
theorem sum_bernoulli_mul_higherOrderBernoulli_eq_zero (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2),
        bernoulli (2 * k) *
          (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m + 2 - 2 * k)).eval
            ((m + 1 : ℕ) : ℚ) /
          (((2 * k).factorial : ℚ) * ((2 * m + 2 - 2 * k).factorial : ℚ)) = 0 := by
  let A : ℚ⟦X⟧ := bernoulliPowerSeries ℚ + (1 / 2 : ℚ) • PowerSeries.X
  let B : ℚ⟦X⟧ := PowerSeries.higherOrderBernoulliPoly (2 * m + 2) ((m + 1 : ℕ) : ℚ)
  have hAB : A * B =
      PowerSeries.higherOrderBernoulliPoly (2 * (m + 1) + 1) ((m + 1 : ℕ) : ℚ) +
        (1 / 2 : ℚ) • (PowerSeries.X * B) := by
    dsimp only [A, B]
    rw [add_mul, PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp,
      show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, pow_succ', Algebra.smul_mul_assoc]; ring
  have hcoeff0 : PowerSeries.coeff (2 * m + 2) (A * B) = 0 := by
    rw [hAB, map_add, PowerSeries.coeff_higherOrderBernoulliPoly, smul_eq_mul,
      Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
      show 2 * m + 2 = 2 * (m + 1) by omega,
      higherOrderBernoulli_two_mul_add_one_eval_zero (Nat.succ_pos m), mul_zero, zero_add,
      PowerSeries.coeff_smul, show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
      PowerSeries.coeff_succ_X_mul]
    dsimp only [B]
    rw [PowerSeries.coeff_higherOrderBernoulliPoly, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id, higherOrderBernoulli_eval_odd_deg m m, smul_zero, smul_zero]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show (2 * m + 2).succ = 2 * (m + 1) + 1 by omega,
    sum_range_two_mul_add_one (m + 1) _ fun j _ ↦ by
      rw [coeff_one_add_half_X_bernoulli_odd j, zero_mul]] at hcoeff0
  rw [← hcoeff0]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  dsimp only [A, B]
  rw [coeff_one_add_half_X_bernoulli_even k, PowerSeries.coeff_higherOrderBernoulliPoly,
    smul_eq_mul, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]; ring

/-! ### 4. Bell-polynomial representation, Elezović's recurrence, and explicit values -/

/-- For $s \le N$, $N^{\underline{s}} = N! / (N - s)!$ in $\mathbb{Q}$. -/
theorem descFactorial_cast_eq_div_factorial {N s : ℕ} (hs : s ≤ N) :
    (N.descFactorial s : ℚ) = (N.factorial : ℚ) / ((N - s).factorial : ℚ) :=
  eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - s))) <| by
    exact_mod_cast (by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm s.factorial, mul_assoc,
        ← mul_assoc (N.choose s), Nat.choose_mul_factorial_mul_factorial hs])

private lemma rescale_exp_nat_succ_eq_pow (m : ℕ) :
    PowerSeries.rescale (((m + 1 : ℕ) : ℚ)) (PowerSeries.exp ℚ) =
      PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) ^ (2 * m + 2) := by
  rw [← map_pow, PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.rescale_rescale]
  exact congrArg (fun c : ℚ ↦ PowerSeries.rescale c (PowerSeries.exp ℚ)) (by push_cast; ring)

/-- Full-range incomplete-Bell-polynomial representation of $B_n^{(2m+2)}(m + 1)$ for all
$m, n \in \mathbb{N}$ (including $n = 0$). -/
theorem higherOrderBernoulli_eval_eq_sum_range_incompleteBellPoly (m n : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) n).eval ((m + 1 : ℕ) : ℚ) =
      ∑ s ∈ Finset.range (n + 1),
        ((2 * m + 2).descFactorial s : ℚ) *
          Combinatorics.incompleteBellPoly n s
            (fun k ↦ (Polynomial.bernoulli k).eval (1 / 2 : ℚ)) := by
  let bHalf : ℕ → ℚ := fun k ↦ (Polynomial.bernoulli k).eval (1 / 2 : ℚ)
  have hbase : bernoulliPowerSeries ℚ * PowerSeries.rescale (1 / 2 : ℚ) (PowerSeries.exp ℚ) =
      1 + PowerSeries.expGenSeries bHalf := by
    have h1 :=
      (PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp (R := ℚ) 1 (1 / 2 : ℚ)).symm
    rw [pow_one] at h1; rw [h1]; ext k
    cases k with
    | zero =>
      rw [map_add, PowerSeries.coeff_higherOrderBernoulliPoly, PowerSeries.coeff_one,
        ite_eq_left rfl, PowerSeries.coeff_expGenSeries_zero, add_zero, Nat.factorial_zero,
        Nat.cast_one, inv_one, one_smul, Polynomial.higherOrderBernoulli_zero_right, map_one]
    | succ k =>
      rw [map_add, PowerSeries.coeff_higherOrderBernoulliPoly, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero k), zero_add, PowerSeries.coeff_expGenSeries_succ,
        Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul,
        Polynomial.higherOrderBernoulli_one_left, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id]
  have hps : PowerSeries.higherOrderBernoulliPoly (2 * m + 2) ((m + 1 : ℕ) : ℚ) =
      (1 + PowerSeries.expGenSeries bHalf) ^ (2 * m + 2) := by
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp, rescale_exp_nat_succ_eq_pow,
      ← mul_pow, hbase]
  have hc := congrArg (fun F : ℚ⟦X⟧ ↦ (n.factorial : ℚ) * PowerSeries.coeff n F) hps
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_higherOrderBernoulliPoly, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0,
    one_mul, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    add_comm (1 : ℚ⟦X⟧), add_pow, map_sum, Finset.mul_sum] at hc
  rw [hc]
  have hterm : ∀ s : ℕ,
      (n.factorial : ℚ) * PowerSeries.coeff n
          ((PowerSeries.expGenSeries bHalf) ^ s * (1 : ℚ⟦X⟧) ^ (2 * m + 2 - s) *
            ((2 * m + 2).choose s : ℚ⟦X⟧)) =
        ((2 * m + 2).descFactorial s : ℚ) * Combinatorics.incompleteBellPoly n s bHalf := fun s ↦ by
    have hbell := PowerSeries.coeff_inv_factorial_smul_expGenSeries_pow n s bHalf
    simp only [Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_smul, smul_eq_mul]
      at hbell
    have hs0 : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
    have hpow_coeff : PowerSeries.coeff n ((PowerSeries.expGenSeries bHalf) ^ s) =
        (s.factorial : ℚ) * ((n.factorial : ℚ)⁻¹ * Combinatorics.incompleteBellPoly n s bHalf) := by
      linear_combination (s.factorial : ℚ) * hbell +
        PowerSeries.coeff n ((PowerSeries.expGenSeries bHalf) ^ s) * (mul_inv_cancel₀ hs0).symm
    rw [one_pow, mul_one, mul_comm _ (((2 * m + 2).choose s : ℚ⟦X⟧)),
      ← map_natCast (PowerSeries.C (R := ℚ)), PowerSeries.coeff_C_mul, hpow_coeff]
    have hdesc : ((2 * m + 2).choose s : ℚ) * (s.factorial : ℚ) =
        ((2 * m + 2).descFactorial s : ℚ) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
    linear_combination
      ((n.factorial : ℚ) * (n.factorial : ℚ)⁻¹ * Combinatorics.incompleteBellPoly n s bHalf) *
        hdesc + ((2 * m + 2).descFactorial s : ℚ) * Combinatorics.incompleteBellPoly n s bHalf *
          (mul_inv_cancel₀ hn0)
  simp_rw [hterm]
  let M := max (2 * m + 3) (n + 1)
  refine (Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun s _ hsnot ↦ ?_).trans
    (Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun s _ hsnot ↦ ?_).symm
  · rw [Finset.mem_range, not_lt] at hsnot
    rw [Nat.descFactorial_of_lt (by omega : 2 * m + 2 < s), Nat.cast_zero, zero_mul]
  · rw [Finset.mem_range, not_lt] at hsnot
    rw [Combinatorics.incompleteBellPoly_eq_zero_of_lt (by omega : n < s), mul_zero]

/-- Incomplete-Bell-polynomial representation of $B_n^{(2m+2)}(m + 1)$ for $n \ge 1$:
$B_n^{(2m+2)}(m + 1) = \sum_{s=1}^n (2m + 2)^{\underline{s}}\,
Y_{n, s}\bigl(B_1(1/2), B_2(1/2), \dots\bigr)$. -/
theorem higherOrderBernoulli_eval_eq_sum_incompleteBellPoly (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) n).eval ((m + 1 : ℕ) : ℚ) =
      ∑ s ∈ Finset.Icc 1 n,
        ((2 * m + 2).descFactorial s : ℚ) *
          Combinatorics.incompleteBellPoly n s
            (fun k ↦ (Polynomial.bernoulli k).eval (1 / 2 : ℚ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [higherOrderBernoulli_eval_eq_sum_range_incompleteBellPoly,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (k + 1)), Nat.descFactorial_zero, Nat.cast_one,
    one_mul, Combinatorics.incompleteBellPoly_succ_zero, zero_add,
    show Finset.Ico 1 (k + 1 + 1) = Finset.Icc 1 (k + 1) by ext; simp]

/-- Elezović's even-index recurrence for $B_{2n}^{(2m+2)}(m + 1)$ ($n \ge 1$):
$B_{2n}^{(2m+2)}(m + 1) = -\frac{m + 1}{n} \sum_{k=0}^{n-1} \binom{2n}{2k} B_{2n - 2k}\,
B_{2k}^{(2m+2)}(m + 1)$. -/
theorem higherOrderBernoulli_even_eval_eq_neg_sum (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * n)).eval ((m + 1 : ℕ) : ℚ) =
      -(((m + 1 : ℕ) : ℚ) / (n : ℚ)) *
        ∑ k ∈ Finset.range n,
          ((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * n - 2 * k) *
            (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * k)).eval ((m + 1 : ℕ) : ℚ) := by
  let B : ℚ⟦X⟧ := bernoulliPowerSeries ℚ
  let E : ℚ⟦X⟧ := PowerSeries.exp ℚ
  let Ehalf : ℚ⟦X⟧ := PowerSeries.rescale (1 / 2 : ℚ) E
  let H : ℚ⟦X⟧ := B * Ehalf
  have hBE : B * (E - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hdBE := congrArg (PowerSeries.derivative (R := ℚ)) hBE
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_exp, Derivation.map_one_eq_zero,
    sub_zero, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul] at hdBE
  have hXB' : PowerSeries.X * d⁄dX B = B - B ^ 2 * E := by
    linear_combination B * hdBE - d⁄dX B * hBE
  have hdEhalf : d⁄dX Ehalf = (1 / 2 : ℚ) • Ehalf := by
    ext k
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_smul, smul_eq_mul]
    dsimp only [Ehalf, E]
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      PowerSeries.coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [show (((k + 1).factorial : ℚ)) = ((k : ℚ) + 1) * (k.factorial : ℚ) by
      rw [Nat.factorial_succ]; push_cast; ring, pow_succ]; field_simp
  have hXH' : PowerSeries.X * d⁄dX H = H * (1 - (B + (1 / 2 : ℚ) • PowerSeries.X)) := by
    have hdH : d⁄dX H = Ehalf * d⁄dX B + (1 / 2 : ℚ) • H := by
      dsimp only [H]
      rw [Derivation.leibniz, hdEhalf, smul_eq_mul, smul_eq_mul, Algebra.mul_smul_comm]; ring
    have hc2 : PowerSeries.C (1 / 2 : ℚ) * 2 = 1 := by
      rw [← map_ofNat (PowerSeries.C (R := ℚ)) 2, ← map_mul]; norm_num
    rw [hdH, PowerSeries.smul_eq_C_mul, PowerSeries.smul_eq_C_mul]; dsimp only [H]
    linear_combination Ehalf * hXB' - B * Ehalf * hBE + PowerSeries.X * Ehalf * B * hc2
  let G : ℚ⟦X⟧ := PowerSeries.higherOrderBernoulliPoly (2 * m + 2) ((m + 1 : ℕ) : ℚ)
  have hG_eq : G = H ^ (2 * m + 2) := by
    dsimp only [G, H, Ehalf, E, B]
    rw [PowerSeries.higherOrderBernoulliPoly_eq_pow_mul_rescale_exp, rescale_exp_nat_succ_eq_pow,
      mul_pow]
  have hXG' : PowerSeries.X * d⁄dX G =
      ((2 * m + 2 : ℕ) : ℚ⟦X⟧) * (G * (1 - (B + (1 / 2 : ℚ) • PowerSeries.X))) := by
    rw [hG_eq, PowerSeries.derivative_pow, show 2 * m + 2 - 1 = 2 * m + 1 by omega]
    have hmul := congrArg (fun S : ℚ⟦X⟧ ↦ ((2 * m + 2 : ℕ) : ℚ⟦X⟧) * H ^ (2 * m + 1) * S) hXH'
    linear_combination hmul +
      ((2 * m + 2 : ℕ) : ℚ⟦X⟧) * (1 - (B + (1 / 2 : ℚ) • PowerSeries.X)) *
        (pow_succ H (2 * m + 1)).symm
  let Cser : ℚ⟦X⟧ := 1 - (B + (1 / 2 : ℚ) • PowerSeries.X)
  have hC0 : PowerSeries.coeff 0 Cser = 0 := by
    dsimp only [Cser, B]
    rw [map_sub, coeff_one_add_half_X_bernoulli_even 0, PowerSeries.coeff_one, ite_eq_left rfl,
      mul_zero, _root_.bernoulli_zero, Nat.factorial_zero, Nat.cast_one, div_one, sub_self]
  have hC_even : ∀ j : ℕ, 1 ≤ j →
      PowerSeries.coeff (2 * j) Cser = -bernoulli (2 * j) / ((2 * j).factorial : ℚ) :=
    fun j hj ↦ by
      dsimp only [Cser, B]
      rw [map_sub, coeff_one_add_half_X_bernoulli_even j, PowerSeries.coeff_one,
        ite_eq_right (by omega : 2 * j ≠ 0), zero_sub, neg_div]
  have hc := congrArg (PowerSeries.coeff (2 * n)) hXG'
  have h2n_succ : 2 * n = (2 * n - 1) + 1 := by omega
  have hlhs_c : PowerSeries.coeff (2 * n) (PowerSeries.X * d⁄dX G) =
      (2 * n : ℚ) * (((2 * n).factorial : ℚ)⁻¹ *
        (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * n)).eval ((m + 1 : ℕ) : ℚ)) := by
    conv_lhs => rw [h2n_succ, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    rw [← h2n_succ]; dsimp only [G]
    rw [PowerSeries.coeff_higherOrderBernoulliPoly, smul_eq_mul, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id,
      show ((2 * n - 1 : ℕ) : ℚ) + 1 = 2 * (n : ℚ) by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]; push_cast; ring]; ring
  rw [hlhs_c, ← map_natCast (PowerSeries.C (R := ℚ)) (2 * m + 2), PowerSeries.coeff_C_mul,
    show G * (1 - (B + (1 / 2 : ℚ) • PowerSeries.X)) = G * Cser from rfl,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_two_mul_add_one n _ fun k _ ↦ ?_] at hc
  · rw [Finset.sum_range_succ, Nat.sub_self, hC0, mul_zero, add_zero] at hc
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2n_fac : ((2 * n).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
    have hmul := congrArg (fun q : ℚ ↦ ((2 * n).factorial : ℚ) / (2 * (n : ℚ)) * q) hc
    have hL_simp : ((2 * n).factorial : ℚ) / (2 * (n : ℚ)) *
        (2 * (n : ℚ) * (((2 * n).factorial : ℚ)⁻¹ *
          (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * n)).eval ((m + 1 : ℕ) : ℚ))) =
        (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * n)).eval ((m + 1 : ℕ) : ℚ) := by
      field_simp
    rw [hL_simp] at hmul
    have hpref : ((2 * n).factorial : ℚ) / (2 * (n : ℚ)) * ((2 * m + 2 : ℕ) : ℚ) =
        (((m + 1 : ℕ) : ℚ) / (n : ℚ)) * ((2 * n).factorial : ℚ) := by push_cast; field_simp
    have hsum_eq : ((2 * n).factorial : ℚ) *
        ∑ k ∈ Finset.range n, PowerSeries.coeff (2 * k) G * PowerSeries.coeff (2 * n - 2 * k) Cser =
        -∑ k ∈ Finset.range n, ((2 * n).choose (2 * k) : ℚ) * bernoulli (2 * n - 2 * k) *
          (Polynomial.higherOrderBernoulli (2 * m + 2) (2 * k)).eval ((m + 1 : ℕ) : ℚ) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      have hle : 2 * k ≤ 2 * n := by omega
      rw [show 2 * n - 2 * k = 2 * (n - k) by omega, hC_even (n - k) (by omega),
        ← show 2 * n - 2 * k = 2 * (n - k) by omega]; dsimp only [G]
      rw [PowerSeries.coeff_higherOrderBernoulliPoly, smul_eq_mul, Polynomial.aeval_def,
        Algebra.algebraMap_self, Polynomial.eval₂_id, choose_eq_div_factorial_rat hle]
      have : ((2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have : ((2 * n - 2 * k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    rw [hmul]; dsimp only
    rw [← mul_assoc, hpref, mul_assoc, hsum_eq, mul_neg, neg_mul]
  · dsimp only [G]
    rw [PowerSeries.coeff_higherOrderBernoulliPoly, smul_eq_mul, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id, higherOrderBernoulli_eval_odd_deg m k,
      mul_zero, zero_mul]

/-- Explicit value $B_0^{(2m+2)}(m + 1) = 1$ for all $m \in \mathbb{N}$. -/
theorem higherOrderBernoulli_eval_zero_deg (m : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) 0).eval ((m + 1 : ℕ) : ℚ) = 1 := by simp

private lemma bernoulli'_odd_eq_zero {k : ℕ} (hk : Odd k) (h1 : 1 < k) : bernoulli' k = 0 := by
  rw [← bernoulli_eq_bernoulli'_of_ne_one (by omega)]; exact bernoulli_eq_zero_of_odd hk h1

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_four]

private lemma bernoulli'_six_eq : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli'_zero,
    bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four,
    bernoulli'_odd_eq_zero (k := 5) (by decide) (by decide)]; norm_num [Nat.choose]

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_six_eq]

private lemma bernoulli'_eight_eq : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli'_zero,
    bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_six_eq,
    bernoulli'_odd_eq_zero (k := 5) (by decide) (by decide),
    bernoulli'_odd_eq_zero (k := 7) (by decide) (by decide)]; norm_num [Nat.choose]

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_eight_eq]

private lemma bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli'_zero,
    bernoulli'_one, bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_six_eq,
    bernoulli'_eight_eq, bernoulli'_odd_eq_zero (k := 5) (by decide) (by decide),
    bernoulli'_odd_eq_zero (k := 7) (by decide) (by decide),
    bernoulli'_odd_eq_zero (k := 9) (by decide) (by decide)]; norm_num [Nat.choose]

/-- Closed-form rational polynomial formula $B_2^{(2m+2)}(m + 1) = -\frac{m + 1}{6}$. -/
theorem higherOrderBernoulli_eval_two_deg (m : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) 2).eval ((m + 1 : ℕ) : ℚ) =
      -((m : ℚ) + 1) / 6 := by
  have h := higherOrderBernoulli_even_eval_eq_neg_sum m (n := 1) le_rfl
  rw [Finset.sum_range_one, show 2 * 1 = 2 from rfl] at h
  rw [h, Nat.sub_zero, Nat.choose_zero_right, _root_.bernoulli_two,
    higherOrderBernoulli_eval_zero_deg]; push_cast; ring

/-- Closed-form rational polynomial formula $B_4^{(2m+2)}(m + 1) = \frac{5 m^2 + 11 m + 6}{60}$. -/
theorem higherOrderBernoulli_eval_four_deg (m : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) 4).eval ((m + 1 : ℕ) : ℚ) =
      (5 * (m : ℚ) ^ 2 + 11 * (m : ℚ) + 6) / 60 := by
  have h := higherOrderBernoulli_even_eval_eq_neg_sum m (n := 2) (by decide)
  rw [show 2 * 2 = 4 from rfl] at h; rw [h, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mul_zero, mul_one, Nat.sub_zero, show 4 - 2 = 2 from rfl, bernoulli_four_eq,
    _root_.bernoulli_two, higherOrderBernoulli_eval_zero_deg, higherOrderBernoulli_eval_two_deg]
  norm_num [Nat.choose]; ring

/-- Closed-form formula $B_6^{(2m+2)}(m + 1) = \frac{-35 m^3 - 126 m^2 - 151 m - 60}{504}$. -/
theorem higherOrderBernoulli_eval_six_deg (m : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) 6).eval ((m + 1 : ℕ) : ℚ) =
      (-35 * (m : ℚ) ^ 3 - 126 * (m : ℚ) ^ 2 - 151 * (m : ℚ) - 60) / 504 := by
  have h := higherOrderBernoulli_even_eval_eq_neg_sum m (n := 3) (by decide)
  rw [show 2 * 3 = 6 from rfl] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mul_zero, mul_one, show 2 * 2 = 4 from rfl, Nat.sub_zero, show 6 - 2 = 4 from rfl,
    show 6 - 4 = 2 from rfl, bernoulli_six_eq, bernoulli_four_eq, _root_.bernoulli_two,
    higherOrderBernoulli_eval_zero_deg, higherOrderBernoulli_eval_two_deg,
    higherOrderBernoulli_eval_four_deg]; norm_num [Nat.choose]; ring

/-- Closed-form formula $B_8^{(2m+2)}(m + 1) =
\frac{175 m^4 + 910 m^3 + 1781 m^2 + 1550 m + 504}{2160}$. -/
theorem higherOrderBernoulli_eval_eight_deg (m : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) 8).eval ((m + 1 : ℕ) : ℚ) =
      (175 * (m : ℚ) ^ 4 + 910 * (m : ℚ) ^ 3 + 1781 * (m : ℚ) ^ 2 + 1550 * (m : ℚ) + 504) /
        2160 := by
  have h := higherOrderBernoulli_even_eval_eq_neg_sum m (n := 4) (by decide)
  rw [show 2 * 4 = 8 from rfl] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mul_zero, mul_one, show 2 * 2 = 4 from rfl, show 2 * 3 = 6 from rfl, Nat.sub_zero,
    show 8 - 2 = 6 from rfl, show 8 - 4 = 4 from rfl, show 8 - 6 = 2 from rfl, bernoulli_eight_eq,
    bernoulli_six_eq, bernoulli_four_eq, _root_.bernoulli_two, higherOrderBernoulli_eval_zero_deg,
    higherOrderBernoulli_eval_two_deg, higherOrderBernoulli_eval_four_deg,
    higherOrderBernoulli_eval_six_deg]; norm_num [Nat.choose]; ring

/-- Closed-form formula $B_{10}^{(2m+2)}(m + 1) =
\frac{-385 m^5 - 2695 m^4 - 7601 m^3 - 10769 m^2 - 7638 m - 2160}{3168}$. -/
theorem higherOrderBernoulli_eval_ten_deg (m : ℕ) :
    (Polynomial.higherOrderBernoulli (2 * m + 2) 10).eval ((m + 1 : ℕ) : ℚ) =
      (-385 * (m : ℚ) ^ 5 - 2695 * (m : ℚ) ^ 4 - 7601 * (m : ℚ) ^ 3 -
          10769 * (m : ℚ) ^ 2 - 7638 * (m : ℚ) - 2160) / 3168 := by
  have h := higherOrderBernoulli_even_eval_eq_neg_sum m (n := 5) (by decide)
  rw [show 2 * 5 = 10 from rfl] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [mul_zero, mul_one, show 2 * 2 = 4 from rfl, show 2 * 3 = 6 from rfl,
    show 2 * 4 = 8 from rfl, Nat.sub_zero, show 10 - 2 = 8 from rfl, show 10 - 4 = 6 from rfl,
    show 10 - 6 = 4 from rfl, show 10 - 8 = 2 from rfl, bernoulli_ten_eq, bernoulli_eight_eq,
    bernoulli_six_eq, bernoulli_four_eq, _root_.bernoulli_two, higherOrderBernoulli_eval_zero_deg,
    higherOrderBernoulli_eval_two_deg, higherOrderBernoulli_eval_four_deg,
    higherOrderBernoulli_eval_six_deg, higherOrderBernoulli_eval_eight_deg]
  norm_num [Nat.choose]; ring

/-! ### 5. Ramanujan, generalized Ramanujan, hyperbolic Bernoulli, and asymptotic polynomials -/

/-- The Ramanujan polynomial $\mathcal{R}_{2m+2}(X) \in \mathbb{C}[X]$ of index $2m + 2$. -/
noncomputable def ramanujanPoly (m : ℕ) : ℂ[X] :=
  -(2 : ℂ[X]) ^ (2 * m + 1) * ∑ k ∈ Finset.range (m + 2),
    Polynomial.C ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) *
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
      ((bernoulli (2 * m + 2 - 2 * k) : ℂ) / ((2 * m + 2 - 2 * k).factorial : ℂ))) *
      Polynomial.X ^ (2 * m + 2 - 2 * k)

/-- Definitional formula for `ramanujanPoly`. -/
theorem ramanujanPoly_def (m : ℕ) : ramanujanPoly m = -(2 : ℂ[X]) ^ (2 * m + 1) *
    ∑ k ∈ Finset.range (m + 2), Polynomial.C ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) *
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
      ((bernoulli (2 * m + 2 - 2 * k) : ℂ) / ((2 * m + 2 - 2 * k).factorial : ℂ))) *
      Polynomial.X ^ (2 * m + 2 - 2 * k) := rfl

/-- Evaluation of `ramanujanPoly m` at $\phi \in \mathbb{C}$. -/
@[simp, grind =]
theorem eval_ramanujanPoly (m : ℕ) (ϕ : ℂ) : (ramanujanPoly m).eval ϕ = -(2 : ℂ) ^ (2 * m + 1) *
    ∑ k ∈ Finset.range (m + 2), (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) *
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
      ((bernoulli (2 * m + 2 - 2 * k) : ℂ) / ((2 * m + 2 - 2 * k).factorial : ℂ)) *
      ϕ ^ (2 * m + 2 - 2 * k) := by simp [ramanujanPoly_def, Polynomial.eval_finsetSum]

/-- The generalized Ramanujan polynomial $\mathcal{R}_{2m+2}^{(s, r)}(X) \in \mathbb{C}[X]$. -/
noncomputable def genRamanujanPoly (m s r : ℕ) : ℂ[X] :=
  -(2 : ℂ[X]) ^ (2 * m + 1) * ∑ k ∈ Finset.range (m + 2),
    Polynomial.C ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) *
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
      ((((Polynomial.higherOrderBernoulli (2 * s + r) (2 * m + 2 - 2 * k)).eval (s : ℚ) : ℚ) : ℂ) /
        ((2 * m + 2 - 2 * k).factorial : ℂ))) * Polynomial.X ^ (2 * m + 2 - 2 * k)

/-- Definitional formula for `genRamanujanPoly`. -/
theorem genRamanujanPoly_def (m s r : ℕ) : genRamanujanPoly m s r = -(2 : ℂ[X]) ^ (2 * m + 1) *
    ∑ k ∈ Finset.range (m + 2), Polynomial.C ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) *
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
      ((((Polynomial.higherOrderBernoulli (2 * s + r) (2 * m + 2 - 2 * k)).eval (s : ℚ) : ℚ) : ℂ) /
        ((2 * m + 2 - 2 * k).factorial : ℂ))) * Polynomial.X ^ (2 * m + 2 - 2 * k) := rfl

/-- Evaluation of `genRamanujanPoly m s r` at $\phi \in \mathbb{C}$. -/
@[simp, grind =]
theorem eval_genRamanujanPoly (m s r : ℕ) (ϕ : ℂ) :
    (genRamanujanPoly m s r).eval ϕ = -(2 : ℂ) ^ (2 * m + 1) * ∑ k ∈ Finset.range (m + 2),
      (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) *
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        ((((Polynomial.higherOrderBernoulli (2 * s + r) (2 * m + 2 - 2 * k)).eval
            (s : ℚ) : ℚ) : ℂ) / ((2 * m + 2 - 2 * k).factorial : ℂ)) *
        ϕ ^ (2 * m + 2 - 2 * k) := by simp [genRamanujanPoly_def, Polynomial.eval_finsetSum]

/-- The hyperbolic Bernoulli residue polynomial $\mathcal{B}_{2m+2}(X) \in \mathbb{C}[X]$. -/
noncomputable def hyperbolicBernoulliPoly (m : ℕ) : ℂ[X] :=
  -(2 : ℂ[X]) ^ (2 * m + 1) * ∑ k ∈ Finset.range (m + 2),
    Polynomial.C ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) *
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
      ((((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m + 2 - 2 * k)).eval
          ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) / ((2 * m + 2 - 2 * k).factorial : ℂ))) *
      Polynomial.X ^ (2 * m + 2 - 2 * k)

/-- Definitional formula for `hyperbolicBernoulliPoly`. -/
theorem hyperbolicBernoulliPoly_def (m : ℕ) : hyperbolicBernoulliPoly m =
    -(2 : ℂ[X]) ^ (2 * m + 1) * ∑ k ∈ Finset.range (m + 2),
      Polynomial.C ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) *
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        ((((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m + 2 - 2 * k)).eval
            ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) / ((2 * m + 2 - 2 * k).factorial : ℂ))) *
        Polynomial.X ^ (2 * m + 2 - 2 * k) := rfl

/-- Evaluation of `hyperbolicBernoulliPoly m` at $\phi \in \mathbb{C}$. -/
@[simp, grind =]
theorem eval_hyperbolicBernoulliPoly (m : ℕ) (ϕ : ℂ) :
    (hyperbolicBernoulliPoly m).eval ϕ = -(2 : ℂ) ^ (2 * m + 1) * ∑ k ∈ Finset.range (m + 2),
      (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * k) *
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        ((((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m + 2 - 2 * k)).eval
            ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) / ((2 * m + 2 - 2 * k).factorial : ℂ)) *
        ϕ ^ (2 * m + 2 - 2 * k) := by simp [hyperbolicBernoulliPoly_def, Polynomial.eval_finsetSum]

/-- Specialization $\mathcal{R}_{2m+2}^{(0, 1)} = \mathcal{R}_{2m+2}$. -/
@[simp, grind =]
theorem genRamanujanPoly_zero_one (m : ℕ) : genRamanujanPoly m 0 1 = ramanujanPoly m := by
  simp [genRamanujanPoly_def, ramanujanPoly_def, Polynomial.higherOrderBernoulli_one_left]

/-- Specialization $\mathcal{R}_{2m+2}^{(m + 1, 0)} = \mathcal{B}_{2m+2}$. -/
@[simp, grind =]
theorem genRamanujanPoly_succ_zero (m : ℕ) :
    genRamanujanPoly m (m + 1) 0 = hyperbolicBernoulliPoly m := by
  rw [genRamanujanPoly_def, hyperbolicBernoulliPoly_def,
    show 2 * (m + 1) + 0 = 2 * m + 2 by omega]

/-- The asymptotic hyperbolic cosecant polynomial $A_{2m+2}(X) \in \mathbb{C}[X]$. -/
noncomputable def asympPolyA (m : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C ((2 : ℂ) ^ (2 * m + 1) *
    ((bernoulli (2 * i + 2) : ℂ) / ((2 * i + 2).factorial : ℂ)) *
    ((((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * i)).eval
        ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) / ((2 * m - 2 * i).factorial : ℂ))) *
    Polynomial.X ^ (2 * (m - i)) *
    (Polynomial.X ^ (2 * i + 2) - Polynomial.C ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * i + 2)))

/-- Definitional formula for `asympPolyA`. -/
theorem asympPolyA_def (m : ℕ) : asympPolyA m = ∑ i ∈ Finset.range (m + 1),
    Polynomial.C ((2 : ℂ) ^ (2 * m + 1) *
      ((bernoulli (2 * i + 2) : ℂ) / ((2 * i + 2).factorial : ℂ)) *
      ((((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * i)).eval
          ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) / ((2 * m - 2 * i).factorial : ℂ))) *
      Polynomial.X ^ (2 * (m - i)) *
      (Polynomial.X ^ (2 * i + 2) -
        Polynomial.C ((2 * (Real.pi : ℂ) * Complex.I) ^ (2 * i + 2))) := rfl

/-- Evaluation of `asympPolyA m` at $\phi \in \mathbb{C}$. -/
@[simp, grind =]
theorem eval_asympPolyA (m : ℕ) (ϕ : ℂ) : (asympPolyA m).eval ϕ = ∑ i ∈ Finset.range (m + 1),
    (2 : ℂ) ^ (2 * m + 1) * ((bernoulli (2 * i + 2) : ℂ) / ((2 * i + 2).factorial : ℂ)) *
      ((((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * i)).eval
          ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) / ((2 * m - 2 * i).factorial : ℂ)) *
      ϕ ^ (2 * (m - i)) * (ϕ ^ (2 * i + 2) - (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * i + 2)) := by
  simp [asympPolyA_def, Polynomial.eval_finsetSum]

/-- Pointwise equality $A_{2m+2}(\phi) = \mathcal{B}_{2m+2}(\phi)$ for all $m \in \mathbb{N}$ and
$\phi \in \mathbb{C}$. -/
theorem eval_asympPolyA_eq_eval_hyperbolicBernoulliPoly (m : ℕ) (ϕ : ℂ) :
    (asympPolyA m).eval ϕ = (hyperbolicBernoulliPoly m).eval ϕ := by
  have hzero : (∑ k ∈ Finset.range (m + 2),
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        ((((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m + 2 - 2 * k)).eval
            ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) / ((2 * m + 2 - 2 * k).factorial : ℂ))) = 0 := by
    have hq := congrArg (algebraMap ℚ ℂ) (sum_bernoulli_mul_higherOrderBernoulli_eq_zero m)
    rw [map_zero, map_sum] at hq
    exact (Finset.sum_congr rfl fun k _ ↦ by simp only [eq_ratCast]; push_cast; ring).trans hq
  rw [Finset.sum_range_succ'] at hzero
  simp only [mul_zero, _root_.bernoulli_zero, Rat.cast_one, Nat.factorial_zero, Nat.cast_one,
    div_one, one_mul, Nat.sub_zero] at hzero
  have hk0 :
      ((((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m + 2)).eval
            ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) / ((2 * m + 2).factorial : ℂ)) =
        -∑ i ∈ Finset.range (m + 1), ((bernoulli (2 * i + 2) : ℂ) / ((2 * i + 2).factorial : ℂ)) *
          ((((Polynomial.higherOrderBernoulli (2 * m + 2) (2 * m - 2 * i)).eval
              ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) / ((2 * m - 2 * i).factorial : ℂ)) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [show 2 * (i + 1) = 2 * i + 2 by omega,
        show 2 * m + 2 - (2 * i + 2) = 2 * m - 2 * i by omega]] at hzero
    exact hzero
  rw [eval_hyperbolicBernoulliPoly, Finset.sum_range_succ']
  simp only [mul_zero, pow_zero, one_mul, _root_.bernoulli_zero, Rat.cast_one, Nat.factorial_zero,
    Nat.cast_one, div_one, Nat.sub_zero]
  rw [hk0, eval_asympPolyA]
  have hsplit : ∀ S₁ S₂ : ℂ, -(2 : ℂ) ^ (2 * m + 1) * (S₁ + (-S₂) * ϕ ^ (2 * m + 2)) =
      (2 : ℂ) ^ (2 * m + 1) * (S₂ * ϕ ^ (2 * m + 2) - S₁) := fun _ _ ↦ by ring
  rw [hsplit, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i hi ↦ ?_).symm
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : ϕ ^ (2 * (m - i)) * ϕ ^ (2 * i + 2) = ϕ ^ (2 * m + 2) := by
    rw [← pow_add, show 2 * (m - i) + (2 * i + 2) = 2 * m + 2 by omega]
  rw [show 2 * (i + 1) = 2 * i + 2 by omega,
    show 2 * m + 2 - (2 * i + 2) = 2 * m - 2 * i by omega,
    show 2 * m - 2 * i = 2 * (m - i) by omega, ← hpow]; ring

/-- Exact polynomial identity $A_{2m+2} = \mathcal{B}_{2m+2}$ in $\mathbb{C}[X]$. -/
theorem asympPolyA_eq_hyperbolicBernoulliPoly (m : ℕ) : asympPolyA m = hyperbolicBernoulliPoly m :=
  Polynomial.funext (eval_asympPolyA_eq_eval_hyperbolicBernoulliPoly m)

/-- Every hyperbolic Bernoulli polynomial $\mathcal{B}_{2m+2}$ vanishes at $\phi = 2\pi i$. -/
theorem hyperbolicBernoulliPoly_eval_two_pi_I (m : ℕ) :
    (hyperbolicBernoulliPoly m).eval (2 * (Real.pi : ℂ) * Complex.I) = 0 := by
  rw [← asympPolyA_eq_hyperbolicBernoulliPoly, eval_asympPolyA]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [sub_self, mul_zero]

/-- Every hyperbolic Bernoulli polynomial $\mathcal{B}_{2m+2}$ vanishes at $\phi = -2\pi i$. -/
theorem hyperbolicBernoulliPoly_eval_neg_two_pi_I (m : ℕ) :
    (hyperbolicBernoulliPoly m).eval (-(2 * (Real.pi : ℂ) * Complex.I)) = 0 := by
  rw [← asympPolyA_eq_hyperbolicBernoulliPoly, eval_asympPolyA]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have heven : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ (2 * i + 2) =
      (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * i + 2) := Even.neg_pow ⟨i + 1, by omega⟩ _
  rw [heven, sub_self, mul_zero]

/-! ### 6. Complex residue derivative and Faà di Bruno Bell-polynomial evaluations -/

/-- The removable-singularity hyperbolic-sine factor
$F_m(\phi, z) = \bigl(2\,g(1/2, z\phi)\bigr)^{2m+2}$. -/
noncomputable def residueFactorF (m : ℕ) (ϕ z : ℂ) : ℂ :=
  (2 * Bernoulli.bernoulliGenKernel (1 / 2) (z * ϕ)) ^ (2 * m + 2)

/-- Definitional formula for `residueFactorF`. -/
theorem residueFactorF_def (m : ℕ) (ϕ z : ℂ) :
    residueFactorF m ϕ z =
      (2 * Bernoulli.bernoulliGenKernel (1 / 2) (z * ϕ)) ^ (2 * m + 2) := rfl

/-- At $z = 0$, `residueFactorF m ϕ 0 = 2 ^ (2 * m + 2)`. -/
@[simp, grind =]
theorem residueFactorF_zero (m : ℕ) (ϕ : ℂ) : residueFactorF m ϕ 0 = 2 ^ (2 * m + 2) := by
  simp [residueFactorF_def]

/-- Away from $z\phi = 0$, `residueFactorF m ϕ z` equals
$\frac{\phi^{2m+2} z^{2m+2}}{\sinh(z\phi / 2)^{2m+2}}$. -/
theorem residueFactorF_eq_div_sinh_pow (m : ℕ) {ϕ z : ℂ} (h : z * ϕ ≠ 0) :
    residueFactorF m ϕ z =
      ϕ ^ (2 * m + 2) * z ^ (2 * m + 2) / Complex.sinh (z * ϕ / 2) ^ (2 * m + 2) := by
  have hbase : 2 * Bernoulli.bernoulliGenKernel (1 / 2) (z * ϕ) =
      z * ϕ / Complex.sinh (z * ϕ / 2) := by
    rw [Bernoulli.bernoulliGenKernel_of_ne_zero _ h]
    change 2 * (z * ϕ * Complex.exp (1 / 2 * (z * ϕ)) / (Complex.exp (z * ϕ) - 1)) =
      z * ϕ / ((Complex.exp (z * ϕ / 2) - Complex.exp (-(z * ϕ / 2))) / 2)
    have hexp2 : Complex.exp (z * ϕ) - 1 =
        Complex.exp (z * ϕ / 2) * (Complex.exp (z * ϕ / 2) - Complex.exp (-(z * ϕ / 2))) := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_halves, add_neg_cancel,
        Complex.exp_zero]
    rw [show 1 / 2 * (z * ϕ) = z * ϕ / 2 by ring, hexp2,
      mul_comm (z * ϕ) (Complex.exp (z * ϕ / 2)), mul_div_mul_left _ _ (Complex.exp_ne_zero _),
      div_div_eq_mul_div]; ring
  rw [residueFactorF_def, hbase, div_pow, mul_pow, mul_comm (z ^ (2 * m + 2))]

/-- The removable-singularity exponential factor $H(z) = g(0, 2\pi i z)$. -/
noncomputable def residueFactorH (z : ℂ) : ℂ :=
  Bernoulli.bernoulliGenKernel 0 (2 * (Real.pi : ℂ) * Complex.I * z)

/-- Definitional formula for `residueFactorH`. -/
theorem residueFactorH_def (z : ℂ) :
    residueFactorH z = Bernoulli.bernoulliGenKernel 0 (2 * (Real.pi : ℂ) * Complex.I * z) := rfl

/-- At $z = 0$, `residueFactorH 0 = 1`. -/
@[simp, grind =]
theorem residueFactorH_zero : residueFactorH 0 = 1 := by simp [residueFactorH_def]

/-- Away from $z = 0$, `residueFactorH z` equals $\frac{2\pi i z}{e^{2\pi i z} - 1}$. -/
theorem residueFactorH_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    residueFactorH z =
      2 * (Real.pi : ℂ) * Complex.I * z /
        (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z) - 1) := by
  have hc : 2 * (Real.pi : ℂ) * Complex.I * z ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hz
  rw [residueFactorH_def, Bernoulli.bernoulliGenKernel_of_ne_zero 0 hc, zero_mul,
    Complex.exp_zero, mul_one]

private lemma iteratedDeriv_comp_const_mul_at {f : ℂ → ℂ} {r : ℝ}
    (hf : DifferentiableOn ℂ f {w : ℂ | ‖w‖ < r}) (c : ℂ) (k : ℕ) {z : ℂ} (hz : ‖c * z‖ < r) :
    iteratedDeriv k (fun w : ℂ ↦ f (c * w)) z = c ^ k * iteratedDeriv k f (c * z) := by
  let s : Set ℂ := {w : ℂ | ‖w‖ < r}
  have hopen : IsOpen s := isOpen_lt continuous_norm continuous_const
  have han : AnalyticOnNhd ℂ f s := hf.analyticOnNhd hopen
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hev : iteratedDeriv k (fun w : ℂ ↦ f (c * w)) =ᶠ[𝓝 z]
        fun w : ℂ ↦ c ^ k * iteratedDeriv k f (c * w) := by
      filter_upwards [(isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_id))
        continuous_const).mem_nhds hz] with w hw using ih hw
    have hd_inner : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul c
    have hcd : ContDiffOn ℂ (↑(k + 1 : ℕ)) f s :=
      fun w hw ↦ ((han w hw).contDiffAt.of_le le_top).contDiffWithinAt
    have hd_iter : DifferentiableAt ℂ (iteratedDeriv k f) (c * z) :=
      ((hcd.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (Nat.lt_succ_self k))
        hopen.uniqueDiffOn).congr
          (fun w hw ↦ (iteratedDerivWithin_of_isOpen hopen hw).symm)).differentiableAt
        (hopen.mem_nhds hz)
    have hcomp : HasDerivAt (fun w : ℂ ↦ c ^ k * iteratedDeriv k f (c * w))
        (c ^ k * (deriv (iteratedDeriv k f) (c * z) * c)) z :=
      (hd_iter.hasDerivAt.comp z hd_inner).const_mul (c ^ k)
    rw [iteratedDeriv_succ, hev.deriv_eq, hcomp.deriv, ← iteratedDeriv_succ, pow_succ]; ring

/-- Iterated complex derivative $H^{(k)}(0) = (2\pi i)^k B_k$. -/
theorem iteratedDeriv_residueFactorH_zero (k : ℕ) :
    iteratedDeriv k residueFactorH 0 =
      (2 * (Real.pi : ℂ) * Complex.I) ^ k * (bernoulli k : ℂ) := by
  have h := iteratedDeriv_comp_const_mul_at
    (Bernoulli.differentiableOn_bernoulliGenKernel 0) (2 * (Real.pi : ℂ) * Complex.I) k
    (z := 0) (by simp [Real.pi_pos])
  change iteratedDeriv k residueFactorH 0 = _ at h
  rw [h, mul_zero, Bernoulli.iteratedDeriv_bernoulliGenKernel_zero,
    ← Polynomial.higherOrderBernoulli_one_left, Polynomial.aeval_higherOrderBernoulli_zero,
    higherOrderBernoulli_one_left, eq_ratCast]

private lemma residueFactorF_eq_pow_mul_exp (m : ℕ) (ϕ z : ℂ) :
    residueFactorF m ϕ z = 2 ^ (2 * m + 2) *
      (Bernoulli.bernoulliGenKernel 0 (ϕ * z) ^ (2 * m + 2) *
        Complex.exp (((m + 1 : ℕ) : ℂ) * (ϕ * z))) := by
  rw [residueFactorF_def, mul_comm z ϕ, Bernoulli.bernoulliGenKernel_eq_exp_mul_zero, mul_pow,
    mul_pow, ← Complex.exp_nat_mul,
    show ((2 * m + 2 : ℕ) : ℂ) * (1 / 2 * (ϕ * z)) = ((m + 1 : ℕ) : ℂ) * (ϕ * z) by push_cast; ring]
  ring

/-- Iterated complex derivative $F_m^{(s)}(\phi, 0) = 2^{2m+2}\, B_s^{(2m+2)}(m + 1)\, \phi^s$. -/
theorem iteratedDeriv_residueFactorF_zero (m s : ℕ) (ϕ : ℂ) :
    iteratedDeriv s (residueFactorF m ϕ) 0 =
      2 ^ (2 * m + 2) *
        (((Polynomial.higherOrderBernoulli (2 * m + 2) s).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) *
        ϕ ^ s := by
  rw [funext (residueFactorF_eq_pow_mul_exp m ϕ), iteratedDeriv_const_mul_field]
  have hcomp := iteratedDeriv_comp_const_mul_at
    (differentiableOn_bernoulliGenKernel_pow_mul_exp (2 * m + 2) ((m + 1 : ℕ) : ℂ)) ϕ s
    (z := 0) (by simp [Real.pi_pos])
  rw [hcomp, mul_zero, iteratedDeriv_bernoulliGenKernel_pow_mul_exp_zero]
  have haev :
      Polynomial.aeval (((m + 1 : ℕ) : ℂ)) (Polynomial.higherOrderBernoulli (2 * m + 2) s) =
        (((Polynomial.higherOrderBernoulli (2 * m + 2) s).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) := by
    have hq : (((m + 1 : ℕ) : ℂ)) = algebraMap ℚ ℂ (((m + 1 : ℕ) : ℚ)) := by simp
    rw [hq, Polynomial.aeval_algebraMap_apply, eq_ratCast]
    exact congrArg Rat.cast (by rw [Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id])
  rw [haev]; ring

private lemma analyticAt_residueFactorF_zero (m : ℕ) (ϕ : ℂ) :
    AnalyticAt ℂ (residueFactorF m ϕ) 0 := by
  rw [show residueFactorF m ϕ =
      fun z : ℂ ↦ (2 * Bernoulli.bernoulliGenKernel (1 / 2) (ϕ * z)) ^ (2 * m + 2) by
    ext z; rw [residueFactorF_def, mul_comm z ϕ]]
  have hd : DifferentiableOn ℂ
      (fun z : ℂ ↦ (2 * Bernoulli.bernoulliGenKernel (1 / 2) (ϕ * z)) ^ (2 * m + 2))
      {z : ℂ | ‖ϕ * z‖ < 2 * Real.pi} := fun z hz ↦
    (((Bernoulli.differentiableAt_bernoulliGenKernel (1 / 2) hz |>.comp z
      (differentiableAt_id.const_mul ϕ)).const_mul 2).pow (2 * m + 2)).differentiableWithinAt
  exact (hd.analyticOnNhd
    (isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_id)) continuous_const)) 0
    (by simp [Real.pi_pos])

private lemma analyticAt_residueFactorH_zero : AnalyticAt ℂ residueFactorH 0 := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hd : DifferentiableOn ℂ residueFactorH {z : ℂ | ‖c * z‖ < 2 * Real.pi} := fun z hz ↦
    ((Bernoulli.differentiableAt_bernoulliGenKernel 0 hz).comp z
      (differentiableAt_id.const_mul c)).differentiableWithinAt
  exact (hd.analyticOnNhd
    (isOpen_lt (continuous_norm.comp (continuous_const.mul continuous_id)) continuous_const)) 0
    (by simp [Real.pi_pos])

private lemma cast_higherOrderBernoulli_eval_eq_sum_range (m n : ℕ) :
    (((Polynomial.higherOrderBernoulli (2 * m + 2) n).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) =
      ∑ s ∈ Finset.range (n + 1), ((2 * m + 2).descFactorial s : ℂ) *
        Combinatorics.incompleteBellPoly n s
          (fun j ↦ (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ℂ)) := by
  have h := congrArg (algebraMap ℚ ℂ)
    (higherOrderBernoulli_eval_eq_sum_range_incompleteBellPoly m n)
  rw [map_sum] at h; simp only [eq_ratCast] at h
  refine h.trans (Finset.sum_congr rfl fun s _ ↦ ?_)
  have hb := Combinatorics.map_incompleteBellPoly (algebraMap ℚ ℂ) n s
    (fun j ↦ (Polynomial.bernoulli j).eval (1 / 2 : ℚ))
  simp only [eq_ratCast] at hb; rw [Rat.cast_mul, Rat.cast_natCast, hb]

/-- Residue derivative evaluation
$-\frac{1}{2\,(2m + 2)!}\, \frac{\mathrm{d}^{2m+2}}{\mathrm{d}z^{2m+2}}\bigl[F_m(\phi, z) H(z)\bigr]
\Big|_{z=0} = \mathcal{B}_{2m+2}(\phi)$. -/
theorem residue_iteratedDeriv_eq_hyperbolicBernoulliPoly_eval (m : ℕ) (ϕ : ℂ) :
    -(1 / (2 * ((2 * m + 2).factorial : ℂ))) *
        iteratedDeriv (2 * m + 2) (fun z : ℂ ↦ residueFactorF m ϕ z * residueFactorH z) 0 =
      (hyperbolicBernoulliPoly m).eval ϕ := by
  have hmul := iteratedDeriv_mul (x := (0 : ℂ))
    ((analyticAt_residueFactorF_zero m ϕ).contDiffAt.of_le
      (le_top : ((2 * m + 2 : ℕ) : WithTop ℕ∞) ≤ _))
    (analyticAt_residueFactorH_zero.contDiffAt.of_le
      (le_top : ((2 * m + 2 : ℕ) : WithTop ℕ∞) ≤ _))
  rw [Pi.mul_def] at hmul; rw [hmul, ← Finset.sum_range_reflect]
  simp only [Nat.add_succ_sub_one, add_zero]
  rw [show 2 * m + 3 = 2 * (m + 1) + 1 by omega,
    Finset.sum_congr rfl fun k hk ↦ by
      have hle : k ≤ 2 * m + 2 := by have := Finset.mem_range.mp hk; omega
      rw [Nat.choose_symm hle, Nat.sub_sub_self hle],
    sum_range_two_mul_add_one (m + 1) _ fun j hj ↦ ?_]
  · rw [eval_hyperbolicBernoulliPoly, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : 2 * k ≤ 2 * m + 2 := by have := Finset.mem_range.mp hk; omega
    rw [iteratedDeriv_residueFactorF_zero, iteratedDeriv_residueFactorH_zero,
      choose_eq_div_factorial_complex hle, show 2 * m + 2 = (2 * m + 1) + 1 from rfl,
      pow_succ (2 : ℂ) (2 * m + 1)]
    have : (((2 * m + 1 + 1).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have : (((2 * m + 1 + 1 - 2 * k).factorial : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  · rw [iteratedDeriv_residueFactorF_zero,
      show 2 * m + 2 - (2 * j + 1) = 2 * (m - j) + 1 by omega,
      higherOrderBernoulli_eval_odd_deg m (m - j), Rat.cast_zero, mul_zero, zero_mul, mul_zero,
      zero_mul]

/-- Faà di Bruno / incomplete-Bell-polynomial expansion of $F_m^{(n)}(\phi, 0)$ for $n \ge 1$ in
both unscaled and $\phi^n$-factored forms. -/
theorem iteratedDeriv_residueFactorF_zero_eq_sum_incompleteBellPoly (m : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (ϕ : ℂ) :
    iteratedDeriv n (residueFactorF m ϕ) 0 =
        (∑ s ∈ Finset.Icc 1 n,
          (2 : ℂ) ^ (2 * m + 2 - s) * ((2 * m + 2).descFactorial s : ℂ) *
            Combinatorics.incompleteBellPoly n s
              (fun k ↦ 2 * (((Polynomial.bernoulli k).eval (1 / 2 : ℚ) : ℚ) : ℂ) * ϕ ^ k)) ∧
      iteratedDeriv n (residueFactorF m ϕ) 0 =
        ϕ ^ n * ∑ s ∈ Finset.Icc 1 n,
          (2 : ℂ) ^ (2 * m + 2) * ((2 * m + 2).descFactorial s : ℂ) *
            Combinatorics.incompleteBellPoly n s
              (fun k ↦ (((Polynomial.bernoulli k).eval (1 / 2 : ℚ) : ℚ) : ℂ)) := by
  have hcast :
      (((Polynomial.higherOrderBernoulli (2 * m + 2) n).eval ((m + 1 : ℕ) : ℚ) : ℚ) : ℂ) =
        ∑ s ∈ Finset.Icc 1 n, ((2 * m + 2).descFactorial s : ℂ) *
          Combinatorics.incompleteBellPoly n s
            (fun k ↦ (((Polynomial.bernoulli k).eval (1 / 2 : ℚ) : ℚ) : ℂ)) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [cast_higherOrderBernoulli_eval_eq_sum_range,
      Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n' + 1)),
      Combinatorics.incompleteBellPoly_succ_zero, mul_zero, zero_add,
      show Finset.Ico 1 (n' + 1 + 1) = Finset.Icc 1 (n' + 1) by ext; simp]
  have h2 : iteratedDeriv n (residueFactorF m ϕ) 0 =
      ϕ ^ n * ∑ s ∈ Finset.Icc 1 n, (2 : ℂ) ^ (2 * m + 2) * ((2 * m + 2).descFactorial s : ℂ) *
        Combinatorics.incompleteBellPoly n s
          (fun k ↦ (((Polynomial.bernoulli k).eval (1 / 2 : ℚ) : ℚ) : ℂ)) := by
    rw [iteratedDeriv_residueFactorF_zero, hcast, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨h2.trans ?_, h2⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show (fun k : ℕ ↦ 2 * (((Polynomial.bernoulli k).eval (1 / 2 : ℚ) : ℚ) : ℂ) * ϕ ^ k) =
      fun k : ℕ ↦ ϕ ^ k * (2 * (((Polynomial.bernoulli k).eval (1 / 2 : ℚ) : ℚ) : ℂ)) by
    ext k; ring, Combinatorics.incompleteBellPoly_pow_mul, Combinatorics.incompleteBellPoly_smul]
  by_cases hs : s ≤ 2 * m + 2
  · have hpow2 : (2 : ℂ) ^ (2 * m + 2 - s) * (2 : ℂ) ^ s = (2 : ℂ) ^ (2 * m + 2) := by
      rw [← pow_add, Nat.sub_add_cancel hs]
    linear_combination ((2 * m + 2).descFactorial s : ℂ) * ϕ ^ n *
      Combinatorics.incompleteBellPoly n s
        (fun k ↦ (((Polynomial.bernoulli k).eval (1 / 2 : ℚ) : ℚ) : ℂ)) * hpow2.symm
  · rw [Nat.descFactorial_of_lt (by omega : 2 * m + 2 < s), Nat.cast_zero]; ring

/-- Complete Faà di Bruno / incomplete-Bell-polynomial expansion of $\mathcal{B}_{2m+2}(\phi)$
summing $s$ over $0 \le s \le 2m + 2 - k$. -/
theorem hyperbolicBernoulliPoly_eval_eq_faaDiBruno_sum (m : ℕ) (ϕ : ℂ) :
    (hyperbolicBernoulliPoly m).eval ϕ =
      -∑ k ∈ Finset.range (2 * m + 3), ∑ s ∈ Finset.range (2 * m + 2 - k + 1),
        ((2 * m + 2).choose k : ℂ) *
          ((2 : ℂ) ^ (2 * m + 1) * (2 * (Real.pi : ℂ) * Complex.I) ^ k * (bernoulli k : ℂ) /
            (((2 * m + 2 - s).factorial : ℂ))) * ϕ ^ (2 * m + 2 - k) *
          Combinatorics.incompleteBellPoly (2 * m + 2 - k) s
            (fun j ↦ (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ℂ)) := by
  rw [← residue_iteratedDeriv_eq_hyperbolicBernoulliPoly_eval]
  have hmul := iteratedDeriv_mul (x := (0 : ℂ))
    ((analyticAt_residueFactorF_zero m ϕ).contDiffAt.of_le
      (le_top : ((2 * m + 2 : ℕ) : WithTop ℕ∞) ≤ _))
    (analyticAt_residueFactorH_zero.contDiffAt.of_le
      (le_top : ((2 * m + 2 : ℕ) : WithTop ℕ∞) ≤ _))
  rw [Pi.mul_def] at hmul; rw [hmul, ← Finset.sum_range_reflect]
  simp only [Nat.add_succ_sub_one, add_zero]
  rw [neg_mul, neg_inj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ 2 * m + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.choose_symm hle, Nat.sub_sub_self hle, iteratedDeriv_residueFactorF_zero,
    iteratedDeriv_residueFactorH_zero, cast_higherOrderBernoulli_eval_eq_sum_range,
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : s ≤ 2 * m + 2 := by have := Finset.mem_range.mp hs; omega
  have hdesc : ((2 * m + 2).descFactorial s : ℂ) =
      (((2 * m + 2).factorial : ℂ)) / (((2 * m + 2 - s).factorial : ℂ)) := by
    simpa [eq_ratCast] using congrArg (algebraMap ℚ ℂ) (descFactorial_cast_eq_div_factorial hs_le)
  have : (((2 * m + 2).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have : (((2 * m + 2 - s).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hdesc, show (2 : ℂ) ^ (2 * m + 2) = 2 * (2 : ℂ) ^ (2 * m + 1) by
    rw [show 2 * m + 2 = (2 * m + 1) + 1 from rfl, pow_succ]; ring]
  field_simp

/-- Equivalent Faà di Bruno expansion separating the $k = 2m + 2$ constant term from the $s \ge 1$
incomplete-Bell-polynomial sum over $0 \le k \le 2m + 1$. -/
theorem hyperbolicBernoulliPoly_eval_eq_faaDiBruno_const_add_sum (m : ℕ) (ϕ : ℂ) :
    (hyperbolicBernoulliPoly m).eval ϕ =
      -(2 : ℂ) ^ (2 * m + 1) * (2 * (Real.pi : ℂ) * Complex.I) ^ (2 * m + 2) *
          (bernoulli (2 * m + 2) : ℂ) / (((2 * m + 2).factorial : ℂ)) -
        ∑ k ∈ Finset.range (2 * m + 2), ∑ s ∈ Finset.Icc 1 (2 * m + 2 - k),
          ((2 * m + 2).choose k : ℂ) *
            ((2 : ℂ) ^ (2 * m + 1) * (2 * (Real.pi : ℂ) * Complex.I) ^ k * (bernoulli k : ℂ) /
              (((2 * m + 2 - s).factorial : ℂ))) * ϕ ^ (2 * m + 2 - k) *
            Combinatorics.incompleteBellPoly (2 * m + 2 - k) s
              (fun j ↦ (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ℂ)) := by
  rw [hyperbolicBernoulliPoly_eval_eq_faaDiBruno_sum, show 2 * m + 3 = (2 * m + 2) + 1 by omega,
    Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_one, Nat.choose_self, Nat.cast_one,
    one_mul, pow_zero, mul_one, Combinatorics.incompleteBellPoly_zero_zero, mul_one, Nat.sub_zero,
    neg_add, add_comm, sub_eq_add_neg]
  refine congrArg₂ (· + ·) (by ring) (congrArg Neg.neg (Finset.sum_congr rfl fun k hk ↦ ?_))
  have hk_lt : k < 2 * m + 2 := Finset.mem_range.mp hk
  obtain ⟨n', hn'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ 2 * m + 2 - k)
  rw [hn', Finset.sum_range_eq_add_Ico _ (Nat.succ_pos (n' + 1)),
    Combinatorics.incompleteBellPoly_succ_zero, mul_zero, zero_add,
    show Finset.Ico 1 (n' + 1 + 1) = Finset.Icc 1 (n' + 1) by ext; simp]

/-- Counterexample witness for the $s \ge 1$ lower bound in the appendix Faà di Bruno residue sum
at $m = 0$, $\phi = 0$: omitting $s = 0$ at $k = 2m + 2$ gives $0 \ne \mathcal{B}_2(0) =
2\pi^2 / 3$. -/
theorem faaDiBruno_truncated_sum_ne_hyperbolicBernoulliPoly_eval_zero :
    (-∑ k ∈ Finset.range 3, ∑ s ∈ Finset.Icc 1 (2 - k),
      (Nat.choose 2 k : ℂ) * ((2 : ℂ) ^ 1 * (2 * (Real.pi : ℂ) * Complex.I) ^ k *
        (bernoulli k : ℂ) / (((2 - s).factorial : ℂ))) * (0 : ℂ) ^ (2 - k) *
        Combinatorics.incompleteBellPoly (2 - k) s
          (fun j ↦ (((Polynomial.bernoulli j).eval (1 / 2 : ℚ) : ℚ) : ℂ))) ≠
      (hyperbolicBernoulliPoly 0).eval 0 := by
  have hrhs : (hyperbolicBernoulliPoly 0).eval 0 = 2 * (Real.pi : ℂ) ^ 2 / 3 := by
    rw [eval_hyperbolicBernoulliPoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [mul_zero, mul_one, pow_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
      div_one, _root_.bernoulli_two, show (Nat.factorial 2 : ℂ) = 2 by norm_num [Nat.factorial],
      Polynomial.higherOrderBernoulli_zero_right, Polynomial.eval_one, Rat.cast_one, zero_add]
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [Finset.sum_eq_zero fun k hk ↦ ?_, neg_zero, hrhs]
  · exact (div_ne_zero (mul_ne_zero two_ne_zero
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))) (by norm_num)).symm
  · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) with hlt | rfl
    · exact Finset.sum_eq_zero fun _ _ ↦ by
        rw [zero_pow (by omega : 2 - k ≠ 0), mul_zero, zero_mul]
    · simp

end Papers.arxiv_2102_08676
