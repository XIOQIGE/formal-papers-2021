module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Papers.arxiv_2103_13307.Opus2

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Rational Representation (10), Seriality of Opus 2, and Remark 2

This module formalizes under standard Lean axioms the rational representation `(10)` and
serial-quatuor structure of Opus 2 ($y = 0$), together with Remark 2 (convergence and rationality
at $x = e^{-1}$ for $k > 0$), from Labib Haddad, *"Des critères de transcendance inspirés par un
texte de Kolberg daté de 1962"* (`arXiv:2103.13307v1`, `Pour y = 0`, lines 547–566, and
`Remarque 2`, lines 680–684).

## Main declarations

* `kolbergOpus2Poly`, `kolbergOpus2NegNum`, `kolbergOpus2RatFunc`: explicit polynomial family
  ($k > 0$), negative-index numerator polynomials ($k \le 0$), and rational functions
  $R_k^\vee(t) \in \mathbb{Q}(t)$ for all $k \in \mathbb{Z}$, together with non-vanishing and
  denominator properties.
* `kolbergOpus2Complex_comp_eq_aeval_poly`, `kolbergOpus2Complex_comp_eq_evalRatFunc`,
  `kolbergOpus2F_eq_aeval_poly`, `kolbergOpus2F_eq_evalRatFunc`: equation `(10)` over $\mathbb{C}$
  and $\mathbb{R}$.
* `isSerialQuatuorWith_kolbergOpus2`, `isSerialQuatuor_kolbergOpus2`: serial quatuor certificate
  for Opus 2 at $y = 0$.
* `kolbergOpus2_exp_neg_one_eq_eval_poly`, `exists_rat_eq_kolbergOpus2_exp_neg_one`: Remark 2,
  proving $\sum_{n=1}^\infty n^{n-k} e^{-n} / n! = P_k(1) \in \mathbb{Q}$ for $k > 0$.

## Source correspondence

* `main.tex` (`arXiv:2103.13307v1`):
  - `Pour y = 0` and equation `(10)` (lines 547–566): `kolbergOpus2Poly`,
    `kolbergOpus2NegNum`, `kolbergOpus2RatFunc`, `kolbergOpus2Complex_comp_eq_aeval_poly`,
    `kolbergOpus2Complex_comp_eq_evalRatFunc`, `kolbergOpus2F_eq_aeval_poly`,
    `kolbergOpus2F_eq_evalRatFunc`, `isSerialQuatuorWith_kolbergOpus2`,
    `isSerialQuatuor_kolbergOpus2`.
  - `Remarque 2` (lines 680–684): `kolbergOpus2_exp_neg_one_eq_eval_poly`,
    `exists_rat_eq_kolbergOpus2_exp_neg_one`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13307

open Filter
open scoped Topology nonZeroDivisors

section Opus2Rational

/-- Polynomial family $F_{m+1}^\vee(t) \in \mathbb{Q}[t]$ ($m \in \mathbb{N}$): starts at $X$ and
steps via $t^j \mapsto t^j / j - t^{j+1} / (j + 1)$ for $j \ge 1$. -/
noncomputable def kolbergOpus2Poly : ℕ → Polynomial ℚ
  | 0 => Polynomial.X
  | m + 1 => polyStep (kolbergOpus2Poly m)

/-- Base case `kolbergOpus2Poly 0 = Polynomial.X` (corresponding to $F_1^\vee(t) = t$). -/
@[simp]
theorem kolbergOpus2Poly_zero : kolbergOpus2Poly 0 = Polynomial.X := by rfl

/-- Step recurrence `kolbergOpus2Poly (m + 1) = polyStep (kolbergOpus2Poly m)`. -/
theorem kolbergOpus2Poly_succ (m : ℕ) :
    kolbergOpus2Poly (m + 1) = polyStep (kolbergOpus2Poly m) := by
  rfl

/-- Every polynomial `kolbergOpus2Poly m` vanishes at `0`. -/
theorem kolbergOpus2Poly_eval_zero (m : ℕ) : (kolbergOpus2Poly m).eval 0 = 0 := by
  cases m with
  | zero => simp [kolbergOpus2Poly_zero]
  | succ m =>
    rw [kolbergOpus2Poly_succ]
    exact polyStep_eval_zero (kolbergOpus2Poly m)

/-- Every polynomial `kolbergOpus2Poly m` is nonzero. -/
theorem kolbergOpus2Poly_ne_zero (m : ℕ) : kolbergOpus2Poly m ≠ 0 := by
  induction m with
  | zero =>
    rw [kolbergOpus2Poly_zero]
    exact Polynomial.X_ne_zero
  | succ m ih =>
    intro h0
    have hdiff := X_mul_derivative_polyStep (kolbergOpus2Poly_eval_zero m)
    rw [← kolbergOpus2Poly_succ, h0, map_zero, mul_zero] at hdiff
    have h1X : (1 - Polynomial.X : Polynomial ℚ) ≠ 0 := by
      intro h1
      have := congrArg (Polynomial.eval 0) h1
      simp at this
    exact absurd hdiff.symm (mul_ne_zero h1X ih)

/-- Numerator polynomial family for `kolbergOpus2RatFunc` at nonpositive indices $k = -n \le 0$. -/
noncomputable def kolbergOpus2NegNum : ℕ → Polynomial ℚ
  | 0 => Polynomial.X
  | n + 1 => downNum (2 * n + 1) (kolbergOpus2NegNum n)

/-- Base case `kolbergOpus2NegNum 0 = Polynomial.X`. -/
@[simp]
theorem kolbergOpus2NegNum_zero : kolbergOpus2NegNum 0 = Polynomial.X := by rfl

/-- Recurrence relation for `kolbergOpus2NegNum`. -/
theorem kolbergOpus2NegNum_succ (n : ℕ) :
    kolbergOpus2NegNum (n + 1) = downNum (2 * n + 1) (kolbergOpus2NegNum n) := by
  rfl

/-- Every numerator polynomial `kolbergOpus2NegNum n` vanishes at `0`. -/
theorem kolbergOpus2NegNum_eval_zero (n : ℕ) : (kolbergOpus2NegNum n).eval 0 = 0 := by
  cases n with
  | zero => simp [kolbergOpus2NegNum_zero]
  | succ n =>
    rw [kolbergOpus2NegNum_succ, downNum_def]
    simp

/-- Value of `kolbergOpus2NegNum n` at `1` is strictly positive. -/
theorem kolbergOpus2NegNum_eval_one_pos (n : ℕ) : 0 < (kolbergOpus2NegNum n).eval 1 := by
  induction n with
  | zero => simp [kolbergOpus2NegNum_zero]
  | succ n ih =>
    rw [kolbergOpus2NegNum_succ, downNum_def]
    simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_C, sub_self, zero_mul, zero_add, one_mul]
    positivity

/-- Every numerator polynomial `kolbergOpus2NegNum n` is nonzero. -/
theorem kolbergOpus2NegNum_ne_zero (n : ℕ) : kolbergOpus2NegNum n ≠ 0 := by
  intro h0
  have hpos := kolbergOpus2NegNum_eval_one_pos n
  rw [h0, Polynomial.eval_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Rational function $F_k^\vee(t) \in \mathbb{Q}(t)$ for all $k \in \mathbb{Z}$: equals the
polynomial `kolbergOpus2Poly (k - 1).toNat` for $k > 0$ and satisfies the downward recurrence
$R_k = \frac{X}{1 - X} R_{k+1}'$ for $k \le 0$. -/
noncomputable def kolbergOpus2RatFunc (k : ℤ) : RatFunc ℚ :=
  if 0 < k then
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (kolbergOpus2Poly (k - 1).toNat)
  else
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (kolbergOpus2NegNum (-k).toNat) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - Polynomial.X) ^ (2 * (-k).toNat + 1))

/-- Formula for `kolbergOpus2RatFunc k` when $k > 0$. -/
theorem kolbergOpus2RatFunc_of_pos {k : ℤ} (hk : 0 < k) :
    kolbergOpus2RatFunc k =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (kolbergOpus2Poly (k - 1).toNat) := by
  rw [kolbergOpus2RatFunc]
  split_ifs
  rfl

/-- Formula for `kolbergOpus2RatFunc k` when $k \le 0$. -/
theorem kolbergOpus2RatFunc_nonpos {k : ℤ} (hk : k ≤ 0) :
    kolbergOpus2RatFunc k =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (kolbergOpus2NegNum (-k).toNat) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) ((1 - Polynomial.X) ^ (2 * (-k).toNat + 1)) := by
  rw [kolbergOpus2RatFunc]
  split_ifs with h
  · exact absurd h (not_lt.mpr hk)
  · rfl

/-- Every rational function `kolbergOpus2RatFunc k` is nonzero. -/
theorem kolbergOpus2RatFunc_ne_zero (k : ℤ) : kolbergOpus2RatFunc k ≠ 0 := by
  by_cases hk : 0 < k
  · rw [kolbergOpus2RatFunc_of_pos hk]
    exact RatFunc.algebraMap_ne_zero (kolbergOpus2Poly_ne_zero _)
  · rw [kolbergOpus2RatFunc_nonpos (not_lt.mp hk)]
    refine div_ne_zero (RatFunc.algebraMap_ne_zero (kolbergOpus2NegNum_ne_zero _))
      (RatFunc.algebraMap_ne_zero (pow_ne_zero _ fun h ↦ ?_))
    have := congrArg (Polynomial.eval 0) h
    simp at this

/-- Non-vanishing of the denominator of `kolbergOpus2RatFunc k` at any $t \ne 1$. -/
theorem kolbergOpus2RatFunc_denom_eval₂_ne_zero {L : Type*} [Field L] (φ : ℚ →+* L)
    (k : ℤ) {t : L} (ht : 1 - t ≠ 0) :
    (kolbergOpus2RatFunc k).denom.eval₂ φ t ≠ 0 := by
  by_cases hk : 0 < k
  · rw [kolbergOpus2RatFunc_of_pos hk, RatFunc.denom_algebraMap, Polynomial.eval₂_one]
    exact one_ne_zero
  · set Q : Polynomial ℚ := (1 - Polynomial.X) ^ (2 * (-k).toNat + 1)
    have hQ0 : Q ≠ 0 := pow_ne_zero _ fun h ↦ by
      have := congrArg (Polynomial.eval 0) h
      simp at this
    have hdvd : (kolbergOpus2RatFunc k).denom ∣ Q := by
      rw [kolbergOpus2RatFunc_nonpos (not_lt.mp hk)]
      exact (RatFunc.denom_dvd hQ0).mpr ⟨kolbergOpus2NegNum (-k).toNat, rfl⟩
    obtain ⟨R, hR⟩ := hdvd
    intro h0
    have hQeval : Q.eval₂ φ t = 0 := by
      rw [hR, Polynomial.eval₂_mul, h0, zero_mul]
    rw [show Q = (1 - Polynomial.X) ^ (2 * (-k).toNat + 1) from rfl, Polynomial.eval₂_pow,
      Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X] at hQeval
    exact pow_ne_zero _ ht hQeval

/-- Non-vanishing of the denominator of `kolbergOpus2RatFunc k` at $0$. -/
theorem kolbergOpus2RatFunc_denom_eval₂_zero_ne_zero {L : Type*} [Field L] (φ : ℚ →+* L)
    (k : ℤ) :
    (kolbergOpus2RatFunc k).denom.eval₂ φ 0 ≠ 0 :=
  kolbergOpus2RatFunc_denom_eval₂_ne_zero φ k (by simp)

/-- Every rational function `kolbergOpus2RatFunc k` vanishes at $0$. -/
theorem kolbergOpus2RatFunc_eval_zero {L : Type} [Field L] (φ : ℚ →+* L) (k : ℤ) :
    RatFunc.eval φ 0 (kolbergOpus2RatFunc k) = 0 := by
  by_cases hk : 0 < k
  · rw [kolbergOpus2RatFunc_of_pos hk, RatFunc.eval_algebraMap]
    simp [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, kolbergOpus2Poly_eval_zero]
  · have hQ : ((1 - Polynomial.X : Polynomial ℚ) ^ (2 * (-k).toNat + 1)).eval₂ φ 0 ≠ 0 := by
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X,
        sub_zero, one_pow]
      exact one_ne_zero
    rw [kolbergOpus2RatFunc_nonpos (not_lt.mp hk), ratFunc_eval_div_algebraMap φ _ _ hQ,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, kolbergOpus2NegNum_eval_zero,
      map_zero, zero_div]

private lemma one_sub_ne_zero_of_mem_treeDomain {t : ℂ} (ht : t ∈ treeDomain) : 1 - t ≠ 0 := by
  intro h0
  have ht1 : t = 1 := (sub_eq_zero.mp h0).symm
  have htm := (mem_treeDomain_iff.mp ht).1
  rw [ht1, norm_one] at htm
  exact lt_irrefl 1 htm

private lemma kolbergOpus2Complex_comp_pos (m : ℕ) {t : ℂ} (ht : t ∈ treeDomain) :
    kolbergOpus2Complex ((m + 1 : ℕ) : ℤ) (t * Complex.exp (-t)) =
      Polynomial.aeval t (kolbergOpus2Poly m) := by
  induction m generalizing t with
  | zero =>
    have htm := mem_treeDomain_iff.mp ht
    simpa [kolbergOpus2Poly_zero] using kolbergOpus2Complex_one_comp htm.1 htm.2
  | succ m ih =>
    let g : ℂ → ℂ := fun z ↦
      kolbergOpus2Complex ((m + 2 : ℕ) : ℤ) (z * Complex.exp (-z)) -
        Polynomial.aeval z (kolbergOpus2Poly (m + 1))
    have hg_an : AnalyticOnNhd ℂ g treeDomain := by
      intro z hz
      have h1 : AnalyticAt ℂ (fun w ↦ kolbergOpus2Complex ((m + 2 : ℕ) : ℤ)
          (w * Complex.exp (-w))) z :=
        (analyticOnNhd_kolbergOpus2Complex _ _
          (by rw [Metric.mem_ball, dist_zero_right]; exact (mem_treeDomain_iff.mp hz).2)).comp
          (analyticAt_id.mul analyticAt_id.neg.cexp')
      have h2 : AnalyticAt ℂ (fun w : ℂ ↦ Polynomial.aeval w (kolbergOpus2Poly (m + 1))) z := by
        have hp : AnalyticAt ℂ (fun w : ℂ ↦
            ((kolbergOpus2Poly (m + 1)).map (algebraMap ℚ ℂ)).eval w) z :=
          AnalyticOnNhd.eval_polynomial ((kolbergOpus2Poly (m + 1)).map (algebraMap ℚ ℂ)) z trivial
        refine hp.congr (Eventually.of_forall fun w ↦ ?_)
        dsimp only
        rw [Polynomial.aeval_def, Polynomial.eval_map]
      exact h1.sub h2
    have hderiv0 : Set.EqOn (deriv g) 0 treeDomain := by
      have hne0 : ∀ z ∈ treeDomain, z ≠ 0 → deriv g z = 0 := by
        intro z hz hz0
        have hz2 := (mem_treeDomain_iff.mp hz).2
        have hdiff_K : DifferentiableAt ℂ (kolbergOpus2Complex ((m + 2 : ℕ) : ℤ))
            (z * Complex.exp (-z)) :=
          (analyticOnNhd_kolbergOpus2Complex _ _
            (by rw [Metric.mem_ball, dist_zero_right]; exact hz2)).differentiableAt
        have hd1 := hasDerivAt_comp_mul_exp_neg hdiff_K
        have hd2 := (kolbergOpus2Poly (m + 1)).hasDerivAt_aeval z
        have hdg : deriv g z =
            deriv (kolbergOpus2Complex ((m + 2 : ℕ) : ℤ)) (z * Complex.exp (-z)) *
              ((1 - z) * Complex.exp (-z)) -
              Polynomial.aeval z (Polynomial.derivative (kolbergOpus2Poly (m + 1))) :=
          (hd1.sub hd2).deriv
        apply mul_left_cancel₀ hz0
        rw [mul_zero, hdg, mul_sub]
        have hlhs : z * (deriv (kolbergOpus2Complex ((m + 2 : ℕ) : ℤ)) (z * Complex.exp (-z)) *
              ((1 - z) * Complex.exp (-z))) =
            (1 - z) * kolbergOpus2Complex ((m + 1 : ℕ) : ℤ) (z * Complex.exp (-z)) := by
          have h1k := mul_deriv_kolbergOpus2Complex_succ ((m + 1 : ℕ) : ℤ) hz2
          have hm2 : ((m + 1 : ℕ) : ℤ) + 1 = ((m + 2 : ℕ) : ℤ) := by omega
          rw [hm2] at h1k
          calc z * (deriv (kolbergOpus2Complex ((m + 2 : ℕ) : ℤ)) (z * Complex.exp (-z)) *
                  ((1 - z) * Complex.exp (-z)))
              = (1 - z) * ((z * Complex.exp (-z)) *
                  deriv (kolbergOpus2Complex ((m + 2 : ℕ) : ℤ)) (z * Complex.exp (-z))) := by ring
            _ = (1 - z) * kolbergOpus2Complex ((m + 1 : ℕ) : ℤ) (z * Complex.exp (-z)) := by
                  rw [h1k]
        have hrhs : z * Polynomial.aeval z (Polynomial.derivative (kolbergOpus2Poly (m + 1))) =
            (1 - z) * Polynomial.aeval z (kolbergOpus2Poly m) := by
          have hpoly := congrArg (Polynomial.aeval z)
            (X_mul_derivative_polyStep (kolbergOpus2Poly_eval_zero m))
          simpa [kolbergOpus2Poly_succ] using hpoly
        rw [hlhs, hrhs, ih hz, sub_self]
      intro z hz
      by_cases hz0 : z = 0
      · subst hz0
        have hcont : ContinuousAt (deriv g) 0 :=
          (hg_an 0 zero_mem_treeDomain).deriv.continuousAt
        have hlim : Tendsto (deriv g) (𝓝[≠] (0 : ℂ)) (𝓝 (deriv g 0)) :=
          hcont.tendsto.mono_left nhdsWithin_le_nhds
        have hlim0 : Tendsto (deriv g) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (isOpen_treeDomain.mem_nhds zero_mem_treeDomain),
            self_mem_nhdsWithin] with w hw hw0
          exact (hne0 w hw hw0).symm
        exact tendsto_nhds_unique hlim hlim0
      · exact hne0 z hz hz0
    have hconst := isOpen_treeDomain.is_const_of_deriv_eq_zero isPreconnected_treeDomain
      hg_an.differentiableOn hderiv0 ht zero_mem_treeDomain
    have hg0 : g 0 = 0 := by
      dsimp [g]
      have hp0 : Polynomial.aeval (0 : ℂ) (kolbergOpus2Poly (m + 1)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
          kolbergOpus2Poly_eval_zero, map_zero]
      simp [hp0]
    rw [hg0] at hconst
    exact sub_eq_zero.mp hconst

private lemma kolbergOpus2Complex_comp_nonpos (n : ℕ) {t : ℂ} (ht : t ∈ treeDomain) :
    kolbergOpus2Complex (-(n : ℤ)) (t * Complex.exp (-t)) =
      Polynomial.aeval t (kolbergOpus2NegNum n) / (1 - t) ^ (2 * n + 1) := by
  induction n generalizing t with
  | zero =>
    have h1t : 1 - t ≠ 0 := one_sub_ne_zero_of_mem_treeDomain ht
    have hev : (fun z : ℂ ↦ kolbergOpus2Complex 1 (z * Complex.exp (-z))) =ᶠ[𝓝 t] id :=
      Filter.eventually_of_mem (isOpen_treeDomain.mem_nhds ht) fun z hz ↦
        have hzm := mem_treeDomain_iff.mp hz
        kolbergOpus2Complex_one_comp hzm.1 hzm.2
    have htm2 := (mem_treeDomain_iff.mp ht).2
    have hdiff : DifferentiableAt ℂ (kolbergOpus2Complex 1) (t * Complex.exp (-t)) :=
      (analyticOnNhd_kolbergOpus2Complex 1 _
        (by rw [Metric.mem_ball, dist_zero_right]; exact htm2)).differentiableAt
    have hd := hasDerivAt_comp_mul_exp_neg hdiff
    have hd_id : deriv (id : ℂ → ℂ) t = 1 := (hasDerivAt_id t).deriv
    have hd1 : deriv (kolbergOpus2Complex 1) (t * Complex.exp (-t)) *
        ((1 - t) * Complex.exp (-t)) = 1 := by
      rw [← hd.deriv, hev.deriv_eq, hd_id]
    have h0 : kolbergOpus2Complex 0 (t * Complex.exp (-t)) =
        (t * Complex.exp (-t)) * deriv (kolbergOpus2Complex 1) (t * Complex.exp (-t)) := by
      simpa using (mul_deriv_kolbergOpus2Complex_succ 0 htm2).symm
    simp only [Nat.cast_zero, neg_zero, kolbergOpus2NegNum_zero, Polynomial.aeval_X, mul_zero,
      zero_add, pow_one]
    rw [h0, eq_div_iff h1t]
    calc (t * Complex.exp (-t)) * deriv (kolbergOpus2Complex 1) (t * Complex.exp (-t)) * (1 - t)
        = t * (deriv (kolbergOpus2Complex 1) (t * Complex.exp (-t)) *
            ((1 - t) * Complex.exp (-t))) := by ring
      _ = t := by rw [hd1, mul_one]
  | succ n ih =>
    have h1t : 1 - t ≠ 0 := one_sub_ne_zero_of_mem_treeDomain ht
    have hev : (fun z : ℂ ↦ kolbergOpus2Complex (-(n : ℤ)) (z * Complex.exp (-z))) =ᶠ[𝓝 t]
        fun z : ℂ ↦ Polynomial.aeval z (kolbergOpus2NegNum n) / (1 - z) ^ (2 * n + 1) :=
      Filter.eventually_of_mem (isOpen_treeDomain.mem_nhds ht) (fun z hz ↦ ih hz)
    have htm2 := (mem_treeDomain_iff.mp ht).2
    have hdiff : DifferentiableAt ℂ (kolbergOpus2Complex (-(n : ℤ))) (t * Complex.exp (-t)) :=
      (analyticOnNhd_kolbergOpus2Complex _ _
        (by rw [Metric.mem_ball, dist_zero_right]; exact htm2)).differentiableAt
    have hdL := hasDerivAt_comp_mul_exp_neg hdiff
    have hdR := hasDerivAt_aeval_div_one_sub_pow (kolbergOpus2NegNum n) (2 * n + 1) h1t
    have hdeq : deriv (kolbergOpus2Complex (-(n : ℤ))) (t * Complex.exp (-t)) *
        ((1 - t) * Complex.exp (-t)) =
        ((1 - t) * Polynomial.aeval t (Polynomial.derivative (kolbergOpus2NegNum n)) +
          ((2 * n + 1 : ℕ) : ℂ) * Polynomial.aeval t (kolbergOpus2NegNum n)) /
          (1 - t) ^ (2 * n + 2) := by
      rw [← hdL.deriv, hev.deriv_eq, hdR.deriv]
    have h1k := mul_deriv_kolbergOpus2Complex_succ (-((n + 1 : ℕ) : ℤ)) htm2
    have hstep : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
    rw [hstep] at h1k
    rw [← h1k, kolbergOpus2NegNum_succ, downNum_def, map_mul, Polynomial.aeval_X, map_add, map_mul,
      map_sub, map_one, Polynomial.aeval_X, map_mul, Polynomial.aeval_C]
    rw [eq_div_iff (pow_ne_zero _ h1t)]
    have hmul : (t * Complex.exp (-t)) *
          deriv (kolbergOpus2Complex (-(n : ℤ))) (t * Complex.exp (-t)) * (1 - t) =
        t * (((1 - t) * Polynomial.aeval t (Polynomial.derivative (kolbergOpus2NegNum n)) +
          ((2 * n + 1 : ℕ) : ℂ) * Polynomial.aeval t (kolbergOpus2NegNum n)) /
          (1 - t) ^ (2 * n + 2)) := by
      rw [← hdeq]; ring
    have hpow_eq : (1 - t) ^ (2 * (n + 1) + 1) = (1 - t) * (1 - t) ^ (2 * n + 2) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by omega, pow_succ']
    rw [hpow_eq, ← mul_assoc, hmul]
    push_cast
    field_simp [h1t]
    simp only [map_ofNat]
    ring

/-- Polynomial form of equation `(10)` over $\mathbb{C}$ for $k > 0$:
$K_k^\vee(t e^{-t}) = P_k(t)$ on $\|t\| < 1$, $\|t e^{-t}\| < e^{-1}$. -/
theorem kolbergOpus2Complex_comp_eq_aeval_poly {k : ℤ} (hk : 0 < k) {t : ℂ} (ht1 : ‖t‖ < 1)
    (htx : ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹) :
    kolbergOpus2Complex k (t * Complex.exp (-t)) =
      Polynomial.aeval t (kolbergOpus2Poly (k - 1).toNat) := by
  have hk_eq : k = (((k - 1).toNat + 1 : ℕ) : ℤ) := by omega
  conv_lhs => rw [hk_eq]
  exact kolbergOpus2Complex_comp_pos (k - 1).toNat (mem_treeDomain_iff.mpr ⟨ht1, htx⟩)

/-- **Equation `(10)` over $\mathbb{C}$**: for every $k \in \mathbb{Z}$ and every $t \in \mathbb{C}$
with $\|t\| < 1$ and $\|t e^{-t}\| < e^{-1}$,
$K_k^\vee(t e^{-t}) = R_k^\vee(t)$ where $R_k^\vee \in \mathbb{Q}(t)$. -/
theorem kolbergOpus2Complex_comp_eq_evalRatFunc (k : ℤ) {t : ℂ} (ht1 : ‖t‖ < 1)
    (htx : ‖t * Complex.exp (-t)‖ < (Real.exp 1)⁻¹) :
    kolbergOpus2Complex k (t * Complex.exp (-t)) =
      RatFunc.eval (algebraMap ℚ ℂ) t (kolbergOpus2RatFunc k) := by
  by_cases hk : 0 < k
  · rw [kolbergOpus2RatFunc_of_pos hk, RatFunc.eval_algebraMap]
    exact kolbergOpus2Complex_comp_eq_aeval_poly hk ht1 htx
  · rw [kolbergOpus2RatFunc_nonpos (not_lt.mp hk)]
    have h1t : 1 - t ≠ 0 := by
      intro h0
      have ht_eq : t = 1 := (sub_eq_zero.mp h0).symm
      rw [ht_eq, norm_one] at ht1
      exact lt_irrefl 1 ht1
    have hQ : ((1 - Polynomial.X : Polynomial ℚ) ^ (2 * (-k).toNat + 1)).eval₂
        (algebraMap ℚ ℂ) t ≠ 0 := by
      rw [Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X]
      exact pow_ne_zero (2 * (-k).toNat + 1) h1t
    rw [ratFunc_eval_div_algebraMap (algebraMap ℚ ℂ) _ _ hQ]
    have hk_eq : k = -((-k).toNat : ℤ) := by omega
    conv_lhs => rw [hk_eq]
    simpa [Polynomial.aeval_def] using
      kolbergOpus2Complex_comp_nonpos (-k).toNat (mem_treeDomain_iff.mpr ⟨ht1, htx⟩)

/-- Polynomial form of equation `(10)` over $\mathbb{R}$ for $k > 0$. -/
theorem kolbergOpus2F_eq_aeval_poly {k : ℤ} (hk : 0 < k) {t : ℝ} (ht1 : |t| < 1)
    (htx : |t * Real.exp (-t)| < (Real.exp 1)⁻¹) :
    kolbergOpus2F k t = Polynomial.aeval t (kolbergOpus2Poly (k - 1).toNat) := by
  apply Complex.ofReal_injective
  rw [kolbergOpus2F_def, ← kolbergOpus2Complex_ofReal, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg]
  have ht1C : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ht1
  have htxC : ‖(t : ℂ) * Complex.exp (-(t : ℂ))‖ < (Real.exp 1)⁻¹ := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact htx
  have h := kolbergOpus2Complex_comp_eq_aeval_poly hk ht1C htxC
  have hhom := Polynomial.hom_eval₂ (kolbergOpus2Poly (k - 1).toNat)
    (algebraMap ℚ ℝ) Complex.ofRealHom t
  have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by
    ext; simp
  rw [hcomp] at hhom
  simp only [Complex.ofRealHom_eq_coe] at hhom
  rw [h, Polynomial.aeval_def, Polynomial.aeval_def, ← hhom]

/-- **Equation `(10)` over $\mathbb{R}$**: for every $k \in \mathbb{Z}$ and every $t \in \mathbb{R}$
with $|t| < 1$ and $|t e^{-t}| < e^{-1}$, $F_k^\vee(t) = R_k^\vee(t)$. -/
theorem kolbergOpus2F_eq_evalRatFunc (k : ℤ) {t : ℝ} (ht1 : |t| < 1)
    (htx : |t * Real.exp (-t)| < (Real.exp 1)⁻¹) :
    kolbergOpus2F k t = RatFunc.eval (algebraMap ℚ ℝ) t (kolbergOpus2RatFunc k) := by
  apply Complex.ofReal_injective
  rw [kolbergOpus2F_def, ← kolbergOpus2Complex_ofReal, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_neg]
  have ht1C : ‖(t : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact ht1
  have htxC : ‖(t : ℂ) * Complex.exp (-(t : ℂ))‖ < (Real.exp 1)⁻¹ := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact htx
  have h := kolbergOpus2Complex_comp_eq_evalRatFunc k ht1C htxC
  rw [h, RatFunc.eval, RatFunc.eval, Complex.ofReal_div]
  have h1 := Polynomial.hom_eval₂ (kolbergOpus2RatFunc k).num (algebraMap ℚ ℝ) Complex.ofRealHom t
  have h2 := Polynomial.hom_eval₂ (kolbergOpus2RatFunc k).denom (algebraMap ℚ ℝ) Complex.ofRealHom t
  have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ := by
    ext; simp
  rw [hcomp] at h1 h2
  simp only [Complex.ofRealHom_eq_coe] at h1 h2
  rw [← h1, ← h2]

/-- **Serial quatuor structure of Opus 2**: for every $\eta \in (0, 1)$,
`(kolbergOpus2F, kolbergOpus2F, kolbergOpus2, kolbergOpus2)` is a serial quatuor at $y = 0$ on
$[0, e^{-1})$ and $[0, \eta)$. -/
theorem isSerialQuatuorWith_kolbergOpus2 {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    Real.IsSerialQuatuorWith 0 (Real.exp 1)⁻¹ η
      kolbergOpus2F kolbergOpus2F kolbergOpus2 kolbergOpus2
      (fun k n ↦ if n = 0 then 0 else (n : ℝ) ^ ((n : ℤ) - k))
      (fun k ↦ PowerSeries.assocForwardCoeff
        (fun n ↦ if n = 0 then 0 else (n : ℝ) ^ ((n : ℤ) - k))) := by
  have hε : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have hmap : ∀ t ∈ Set.Ico 0 η, t * Real.exp (-t) < (Real.exp 1)⁻¹ := fun t ht ↦
    Real.mul_exp_neg_lt_exp_neg_one ht.1 (ht.2.trans hη1)
  have hdiff_at : ∀ k : ℤ, ∀ x ∈ Set.Ico 0 (Real.exp 1)⁻¹,
      DifferentiableAt ℝ (kolbergOpus2 k) x := by
    intro k x hx
    have hxC : (x : ℂ) ∈ Metric.ball (0 : ℂ) (Real.exp 1)⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    have hfC : DifferentiableAt ℂ (kolbergOpus2Complex k) (x : ℂ) :=
      (analyticOnNhd_kolbergOpus2Complex k (x : ℂ) hxC).differentiableAt
    exact (real_hasDerivAt_of_complex hfC (kolbergOpus2Complex_ofReal k)).1.differentiableAt
  have hdiff : ∀ k : ℤ, DifferentiableOn ℝ (kolbergOpus2 k) (Set.Ico 0 (Real.exp 1)⁻¹) :=
    fun k x hx ↦ (hdiff_at k x hx).differentiableWithinAt
  have hQ : Real.IsQuatuorOn 0 (Real.exp 1)⁻¹ η
      kolbergOpus2F kolbergOpus2F kolbergOpus2 kolbergOpus2 := by
    refine Real.IsQuatuorOn.of_derivWithin_H hε hη0 hη1 hmap hdiff
      (fun _ _ _ ↦ by simp) (fun _ _ _ _ ↦ rfl)
      (fun k t _ ↦ kolbergOpus2F_def k t) (fun k t _ ↦ kolbergOpus2F_def k t)
      (fun _ k t _ ↦ kolbergOpus2F_def k t) ?_
    intro k x hx
    rw [(hdiff_at (k + 1) x hx).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ico 0 (Real.exp 1)⁻¹ x hx),
      zero_mul, add_zero]
    exact mul_deriv_kolbergOpus2_succ k (by rw [abs_of_nonneg hx.1]; exact hx.2)
  rw [Real.IsSerialQuatuorWith_def]
  refine ⟨hQ, ?_, ?_⟩
  · intro k x hx
    have hx_abs : |x| < (Real.exp 1)⁻¹ := by rw [abs_of_nonneg hx.1]; exact hx.2
    have hsum : Summable (fun n : ℕ ↦ opus2CoeffR k n * x ^ n / (n.factorial : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine (summable_kolbergOpus2Term k hx_abs).congr fun n ↦ ?_
      simp
    have htsum : (∑' n : ℕ, opus2CoeffR k n * x ^ n / (n.factorial : ℝ)) = kolbergOpus2 k x :=
      (kolbergOpus2_eq_tsum_nat k hx_abs).symm
    have hres := htsum ▸ hsum.hasSum
    simpa only [opus2CoeffR_apply] using hres
  · intro k t ht
    have hu : ∀ r : ℝ, 0 ≤ r → r < (Real.exp 1)⁻¹ →
        Summable (fun n : ℕ ↦ |opus2CoeffR k n| * r ^ n / (n.factorial : ℝ)) :=
      fun r hr0 hr ↦ summable_abs_opus2CoeffR k hr0 hr
    have htsum_eq : (∑' n : ℕ, opus2CoeffR k n * (t * Real.exp (-t)) ^ n / (n.factorial : ℝ)) =
        kolbergOpus2F k t := by
      have htx : |t * Real.exp (-t)| < (Real.exp 1)⁻¹ := by
        rw [abs_of_nonneg (mul_nonneg ht.1 (Real.exp_pos _).le)]
        exact hmap t ht
      rw [kolbergOpus2F_def, kolbergOpus2_eq_tsum_nat k htx]
    rw [show (fun n : ℕ ↦ if n = 0 then 0 else (n : ℝ) ^ ((n : ℤ) - k)) = opus2CoeffR k from
      funext fun n ↦ (opus2CoeffR_apply k n).symm]
    rw [← htsum_eq]
    by_cases hk : 0 < k
    · refine hasSum_assocForwardCoeff_of_ratFunc_ball hu (kolbergOpus2Poly (k - 1).toNat) 0 ?_
        ht.1 (ht.2.trans hη1)
      intro z hz
      have hzm := mem_treeDomain_iff.mp hz
      have hcast : (fun n : ℕ ↦ (opus2CoeffR k n : ℂ) * (z * Complex.exp (-z)) ^ n /
            (n.factorial : ℂ)) =
          fun n : ℕ ↦ opus2CoeffC k n * (z * Complex.exp (-z)) ^ n / (n.factorial : ℂ) := by
        ext n; rw [opus2CoeffR_ofReal]
      rw [hcast, ← kolbergOpus2Complex_eq_tsum_nat k hzm.2, pow_zero, div_one]
      exact kolbergOpus2Complex_comp_eq_aeval_poly hk hzm.1 hzm.2
    · refine hasSum_assocForwardCoeff_of_ratFunc_ball hu (kolbergOpus2NegNum (-k).toNat)
        (2 * (-k).toNat + 1) ?_ ht.1 (ht.2.trans hη1)
      intro z hz
      have hzm := mem_treeDomain_iff.mp hz
      have hcast : (fun n : ℕ ↦ (opus2CoeffR k n : ℂ) * (z * Complex.exp (-z)) ^ n /
            (n.factorial : ℂ)) =
          fun n : ℕ ↦ opus2CoeffC k n * (z * Complex.exp (-z)) ^ n / (n.factorial : ℂ) := by
        ext n; rw [opus2CoeffR_ofReal]
      rw [hcast, ← kolbergOpus2Complex_eq_tsum_nat k hzm.2]
      have hk_eq : k = -((-k).toNat : ℤ) := by omega
      conv_lhs => rw [hk_eq]
      exact kolbergOpus2Complex_comp_nonpos (-k).toNat hz

/-- Existential serial quatuor statement for Opus 2 at $y = 0$. -/
theorem isSerialQuatuor_kolbergOpus2 :
    Real.IsSerialQuatuor 0 kolbergOpus2F kolbergOpus2F kolbergOpus2 kolbergOpus2 :=
  (isSerialQuatuorWith_kolbergOpus2 (η := 1 / 2) (by norm_num) (by norm_num)).isSerialQuatuor

end Opus2Rational

/-! ### Remark 2: Boundary rationality at $x = e^{-1}$ for $k > 0$ -/

section Remark2

/-- **Remark 2 (explicit rational value)**: for every integer $k > 0$,
$\sum_{n=1}^\infty n^{n-k} e^{-n} / n! = P_k(1)$ where $P_k = \mathrm{kolbergOpus2Poly}(k - 1)$. -/
theorem kolbergOpus2_exp_neg_one_eq_eval_poly {k : ℤ} (hk : 0 < k) :
    (∑' n : ℕ, ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * Real.exp (-(n + 1 : ℝ)) /
        ((n + 1).factorial : ℝ)) =
      (((kolbergOpus2Poly (k - 1).toNat).eval (1 : ℚ) : ℚ) : ℝ) := by
  let g : ℕ → ℝ → ℝ := fun n t ↦
    ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * (t * Real.exp (-t)) ^ (n + 1) /
      ((n + 1).factorial : ℝ)
  have hcont : ContinuousOn (fun t : ℝ ↦ ∑' n : ℕ, g n t) (Set.Icc 0 1) := by
    refine continuousOn_tsum (fun n ↦ by dsimp [g]; fun_prop)
      (summable_kolbergOpus2_exp_neg_one hk) fun n t ht ↦ ?_
    have htx_nn : 0 ≤ t * Real.exp (-t) := mul_nonneg ht.1 (Real.exp_pos _).le
    have htx_le : t * Real.exp (-t) ≤ (Real.exp 1)⁻¹ := by
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp [Real.exp_neg]
      · exact (Real.mul_exp_neg_lt_exp_neg_one ht.1 ht1).le
    have hnonneg : 0 ≤ g n t := by dsimp [g]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    dsimp [g]
    have hpow : (t * Real.exp (-t)) ^ (n + 1) ≤ Real.exp (-(n + 1 : ℝ)) := by
      calc (t * Real.exp (-t)) ^ (n + 1)
          ≤ ((Real.exp 1)⁻¹) ^ (n + 1) := pow_le_pow_left₀ htx_nn htx_le (n + 1)
        _ = (Real.exp (-1)) ^ (n + 1) := by rw [Real.exp_neg]
        _ = Real.exp (-(n + 1 : ℝ)) := by
          rw [← Real.exp_nat_mul, show ((n + 1 : ℕ) : ℝ) * (-1 : ℝ) = -(n + 1 : ℝ) by
            push_cast; ring]
    gcongr
  have hlim1 : Tendsto (fun t : ℝ ↦ ∑' n : ℕ, g n t) (𝓝[Set.Ico 0 1] 1)
      (𝓝 (∑' n : ℕ, g n 1)) :=
    (hcont 1 ⟨zero_le_one, le_rfl⟩).mono Set.Ico_subset_Icc_self
  have hlim2 : Tendsto (fun t : ℝ ↦ Polynomial.aeval t (kolbergOpus2Poly (k - 1).toNat))
      (𝓝[Set.Ico 0 1] 1) (𝓝 (Polynomial.aeval (1 : ℝ) (kolbergOpus2Poly (k - 1).toNat))) := by
    have hp : AnalyticAt ℝ (fun t : ℝ ↦
        ((kolbergOpus2Poly (k - 1).toNat).map (algebraMap ℚ ℝ)).eval t) 1 :=
      AnalyticOnNhd.eval_polynomial ((kolbergOpus2Poly (k - 1).toNat).map (algebraMap ℚ ℝ)) 1
        trivial
    have ha : ContinuousAt (fun t : ℝ ↦ Polynomial.aeval t (kolbergOpus2Poly (k - 1).toNat)) 1 :=
      hp.continuousAt.congr (Eventually.of_forall fun t ↦ by
        dsimp only
        rw [Polynomial.aeval_def, Polynomial.eval_map])
    exact ha.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (𝓝[Set.Ico (0 : ℝ) 1] (1 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hcongr : Tendsto (fun t : ℝ ↦ ∑' n : ℕ, g n t) (𝓝[Set.Ico 0 1] 1)
      (𝓝 (Polynomial.aeval (1 : ℝ) (kolbergOpus2Poly (k - 1).toNat))) := by
    refine hlim2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htx : |t * Real.exp (-t)| < (Real.exp 1)⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg ht.1 (Real.exp_pos _).le)]
      exact Real.mul_exp_neg_lt_exp_neg_one ht.1 ht.2
    have ht1 : |t| < 1 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2
    have heq_g : (∑' n : ℕ, g n t) = kolbergOpus2F k t := by
      rw [kolbergOpus2F_def, kolbergOpus2_def]
    rw [heq_g]
    exact (kolbergOpus2F_eq_aeval_poly hk ht1 htx).symm
  have heq := tendsto_nhds_unique hlim1 hcongr
  have h1_lhs : (∑' n : ℕ, g n 1) =
      ∑' n : ℕ, ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * Real.exp (-(n + 1 : ℝ)) /
        ((n + 1).factorial : ℝ) := by
    refine tsum_congr fun n ↦ ?_
    dsimp [g]
    rw [one_mul, ← Real.exp_nat_mul,
      show ((n + 1 : ℕ) : ℝ) * (-1 : ℝ) = -(n + 1 : ℝ) by push_cast; ring]
  have h1_rhs : Polynomial.aeval (1 : ℝ) (kolbergOpus2Poly (k - 1).toNat) =
      (((kolbergOpus2Poly (k - 1).toNat).eval (1 : ℚ) : ℚ) : ℝ) := by
    rw [← map_one (algebraMap ℚ ℝ), Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_id, eq_ratCast]
  rw [← h1_lhs, ← h1_rhs]
  exact heq

/-- **Remark 2 (rationality corollary)**: for every integer $k > 0$,
$\sum_{n=1}^\infty n^{n-k} e^{-n} / n! \in \mathbb{Q}$. -/
theorem exists_rat_eq_kolbergOpus2_exp_neg_one {k : ℤ} (hk : 0 < k) :
    ∃ q : ℚ, (∑' n : ℕ, ((n + 1 : ℝ) ^ (((n + 1 : ℕ) : ℤ) - k)) * Real.exp (-(n + 1 : ℝ)) /
      ((n + 1).factorial : ℝ)) = (q : ℝ) :=
  ⟨(kolbergOpus2Poly (k - 1).toNat).eval (1 : ℚ), kolbergOpus2_exp_neg_one_eq_eval_poly hk⟩

end Remark2

end Papers.arxiv_2103_13307
