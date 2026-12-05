module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lam Mason, Asterios Skodras, "A General
   Formula for Asymptotes of Rational Polynomial Functions", arXiv:2104.06185 (v1),
   https://arxiv.org/abs/2104.06185. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.LinearCombination
public import Papers.arxiv_2104_06185.Lemmas

/-!
# Inductive Proof of the Determinantal Asymptote Formula and Euclidean Division

This module formalizes Section 1 (`line 27` Euclidean division correspondence) and Section 2
(*"Proof by Induction"*, lines 108--307) of Lam Mason and Asterios Skodras, *"A General Formula
for Asymptotes of Rational Polynomial Functions"* (`arXiv:2104.06185v1`).

1. **Euclidean polynomial division equivalence (Section 1, line 27 & Section 2)**:
   * `coeff_sub_mul_asymptotePoly_eq_zero_of_ge`: over any field $K$ with $k \le n$,
     $\deg a \le n$, $\deg b \le n - k$, and $b_{n-k} \ne 0$, applying Lemma 2.1 at
     $\varphi = k + 1$ shows that every coefficient of the remainder
     $r(x) = a(x) - b(x) g(x)$ at degree $m \ge n - k$ vanishes.
   * `degree_sub_mul_asymptotePoly_lt` and `asymptotePoly_eq_div`: $\deg(a - b \cdot g) < \deg b$
     and $g(x) = a(x) / b(x)$ coincides with the Euclidean polynomial quotient.
2. **Inductive limit derivation and Main Theorem over $\mathbb{R}$ (Section 2, lines 108--307)**:
   * Base case $\alpha = 0$ (Equations (3)--(9), lines 118--153):
     `tendsto_rationalFun_div_pow_k` proves $\lim_{x \to \infty} f(x) / x^k = a_n / b_{n-k} =
     \theta_0$, and `theta_zero_eq` evaluates $\theta_0 = a_n / b_{n-k}$.
   * Step $\alpha = 1$ (Equations (11)--(17), lines 167--210):
     `tendsto_rationalFun_step_one` proves
     $\lim_{x \to \infty} (f(x) / x^{k-1} - \theta_0 x) = \theta_1$.
   * General inductive step $\varphi \le k$ (Equations (18)--(24), lines 211--306):
     `tendsto_coeff_of_isAsymptote` derives Equation (19), and `tendsto_inductive_step` combines
     fractions as in Equations (21)--(22) and applies Lemmas 2.1 and 2.2 to establish
     \[
       \lim_{x \to \infty} \left(\frac{f(x)}{x^{k-\varphi}} -
         \sum_{\alpha=0}^{\varphi-1} \theta_\alpha x^{\varphi-\alpha}\right) =
         \frac{\theta_\varphi'}{b_{n-k}^{\varphi+1}} = \theta_\varphi.
     \]
   * `coeff_eq_theta_by_strong_induction` proves by strong induction on $\varphi \le k$ that
     any degree-$\le k$ polynomial $g(x) = \sum_{\alpha=0}^k c_\alpha x^{k-\alpha}$ satisfying
     $\lim_{x \to \infty} (f(x) - g(x)) = 0$ has $c_\varphi = \theta_\varphi$ for all
     $\varphi \le k$.
   * **Main Theorem (`isAsymptote_asymptotePoly` and `isAsymptote_poly_iff_eq_asymptotePoly`,
     Section 1 lines 75--106 and Section 2 lines 108--307)**:
     $g = \mathrm{asymptotePoly}\ a\ b\ n\ k$ is the unique polynomial of degree at most $k$
     satisfying $\lim_{x \to \infty} (f(x) - g(x)) = 0$.

## Main declarations

* `Papers.arxiv_2104_06185.C_pow_mul_sub_mul_asymptotePoly`
* `Papers.arxiv_2104_06185.coeff_sub_mul_asymptotePoly_eq_zero_of_ge`
* `Papers.arxiv_2104_06185.degree_sub_mul_asymptotePoly_lt`
* `Papers.arxiv_2104_06185.asymptotePoly_eq_div`
* `Papers.arxiv_2104_06185.natDegree_asymptotePoly_eq`
* `Papers.arxiv_2104_06185.theta_zero_eq`, `Papers.arxiv_2104_06185.theta_one_eq`
* `Papers.arxiv_2104_06185.tendsto_rationalFun_div_pow_k`
* `Papers.arxiv_2104_06185.tendsto_rationalFun_step_one`
* `Papers.arxiv_2104_06185.tendsto_coeff_of_isAsymptote`
* `Papers.arxiv_2104_06185.tendsto_inductive_step`
* `Papers.arxiv_2104_06185.coeff_eq_theta_by_strong_induction`
* `Papers.arxiv_2104_06185.isAsymptote_asymptotePoly`
* `Papers.arxiv_2104_06185.isAsymptote_poly_iff_eq_asymptotePoly`

## Source correspondence

* `main.tex`, Section 1 (lines 27, 75--106) and Section 2
  (lines 108--307) -> `coeff_sub_mul_asymptotePoly_eq_zero_of_ge`,
  `degree_sub_mul_asymptotePoly_lt`, `asymptotePoly_eq_div`, `natDegree_asymptotePoly_eq`,
  `theta_zero_eq`, `theta_one_eq`, `tendsto_rationalFun_div_pow_k`,
  `tendsto_rationalFun_step_one`, `tendsto_coeff_of_isAsymptote`, `tendsto_inductive_step`,
  `coeff_eq_theta_by_strong_induction`, `isAsymptote_asymptotePoly`,
  `isAsymptote_poly_iff_eq_asymptotePoly`

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_06185

open Polynomial Matrix Finset Filter Topology

/-! ### 1. Algebraic remainder cancellation and Euclidean polynomial division -/

section EuclideanDivision

variable {K : Type*} [Field K]

/-- Explicit formula for $\theta_0 = a_n / b_{n-k}$ (`main.tex`, Equation (9), line 152). -/
@[simp, grind =]
theorem theta_zero_eq (a b : K[X]) (n k : ℕ) :
    theta a b n k 0 = a.coeff n / b.coeff (n - k) := by
  rw [theta_def, thetaPrime_zero, pow_one]

/-- Explicit formula for $\theta_1 = -(a_n b_{n-k-1} - a_{n-1} b_{n-k}) / b_{n-k}^2$
(`main.tex`, Equations (16)--(17), lines 201--209). -/
theorem theta_one_eq (a b : K[X]) (n k : ℕ) :
    theta a b n k 1 =
      (numCoeff a n 1 * b.coeff (n - k) - a.coeff n * denCoeff b n k 1) /
        b.coeff (n - k) ^ 2 := by
  rw [theta_def, thetaPrime_one]

/-- Scaling the remainder `a - b * asymptotePoly a b n k` by $b_{n-k}^{k+1}$ recovers
`lemma21Poly a b n k (k + 1)`. -/
theorem C_pow_mul_sub_mul_asymptotePoly (a b : K[X]) (n k : ℕ)
    (hb0 : b.coeff (n - k) ≠ 0) :
    Polynomial.C (b.coeff (n - k) ^ (k + 1)) * (a - b * asymptotePoly a b n k) =
      lemma21Poly a b n k (k + 1) := by
  rw [mul_sub, lemma21Poly_def, asymptotePoly_def]
  congr 1
  rw [← mul_assoc, mul_comm (Polynomial.C _), mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hαk : α ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hα)
  rw [Polynomial.C_mul_monomial, theta_def]
  congr 1
  simp only [Nat.add_sub_cancel]
  have hexp : (k - α) + (α + 1) = k + 1 := by omega
  have hpow_ne : b.coeff (n - k) ^ (α + 1) ≠ 0 := pow_ne_zero (α + 1) hb0
  rw [← hexp, pow_add, mul_assoc, mul_div_cancel₀ _ hpow_ne]

/-- Every coefficient of the remainder $a(x) - b(x) g(x)$ at degree $m \ge n - k$ vanishes. -/
theorem coeff_sub_mul_asymptotePoly_eq_zero_of_ge (a b : K[X]) {n k m : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0) (hm : n - k ≤ m) :
    (a - b * asymptotePoly a b n k).coeff m = 0 := by
  have hpow_ne : b.coeff (n - k) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hb0
  have hmul :
      b.coeff (n - k) ^ (k + 1) * (a - b * asymptotePoly a b n k).coeff m = 0 := by
    rw [← Polynomial.coeff_C_mul, C_pow_mul_sub_mul_asymptotePoly a b n k hb0]
    exact lemma_2_1 a b hkn ha hb le_rfl (by omega)
  exact (mul_eq_zero.mp hmul).resolve_left hpow_ne

/-- The `natDegree` of the remainder $a(x) - b(x) g(x)$ is at most $n - k - 1$. -/
theorem natDegree_sub_mul_asymptotePoly_le (a b : K[X]) {n k : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0) :
    (a - b * asymptotePoly a b n k).natDegree ≤ n - k - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  exact coeff_sub_mul_asymptotePoly_eq_zero_of_ge a b hkn ha hb hb0 (Nat.le_of_pred_lt hm)

/-- The remainder $a(x) - b(x) g(x)$ has degree strictly less than $\deg b = n - k$. -/
theorem degree_sub_mul_asymptotePoly_lt (a b : K[X]) {n k : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0) :
    (a - b * asymptotePoly a b n k).degree < b.degree := by
  have hb_ne : b ≠ 0 := by
    intro h
    apply hb0
    simp [h]
  have hb_deg : b.natDegree = n - k :=
    le_antisymm hb (Polynomial.le_natDegree_of_ne_zero hb0)
  rw [Polynomial.degree_eq_natDegree hb_ne]
  by_cases hr : a - b * asymptotePoly a b n k = 0
  · rw [hr, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hr, Nat.cast_lt]
    by_contra hnotlt
    push Not at hnotlt
    rw [hb_deg] at hnotlt
    have hcoeff :=
      coeff_sub_mul_asymptotePoly_eq_zero_of_ge a b hkn ha hb hb0 hnotlt
    rw [← Polynomial.leadingCoeff] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hr hcoeff

/-- **Equivalence with Euclidean polynomial division (`main.tex`, Section 1, line 27).**
Over any field $K$, when $k \le n$, $\deg a \le n$, $\deg b \le n - k$, and $b_{n-k} \ne 0$,
the determinantal polynomial `asymptotePoly a b n k` equals the Euclidean polynomial quotient
$a / b$. -/
theorem asymptotePoly_eq_div (a b : K[X]) {n k : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0) :
    asymptotePoly a b n k = a / b := by
  have hb_ne : b ≠ 0 := fun h ↦ hb0 (by simp [h])
  have hdeg := degree_sub_mul_asymptotePoly_lt a b hkn ha hb hb0
  have hmod_lt : (a % b).degree < b.degree := EuclideanDomain.mod_lt a hb_ne
  by_contra hne
  have hsub_ne : asymptotePoly a b n k - a / b ≠ 0 := sub_ne_zero.mpr hne
  have hle : b.degree ≤ (b * (asymptotePoly a b n k - a / b)).degree :=
    Polynomial.degree_le_mul_left b hsub_ne
  have heq : b * (asymptotePoly a b n k - a / b) = a % b - (a - b * asymptotePoly a b n k) := by
    have hdiv := EuclideanDomain.div_add_mod a b
    linear_combination -hdiv
  rw [heq] at hle
  exact not_lt_of_ge hle (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hmod_lt hdeg))

/-- **Asymptote polynomial degree (`main.tex`, Section 1, line 27).**
When $a_n \ne 0$ and $b_{n-k} \ne 0$, the determinantal asymptote polynomial has exact degree
$k$ (equal to $\deg a - \deg b$ when $\deg a = n$ and $\deg b = n - k$). -/
theorem natDegree_asymptotePoly_eq (a b : K[X]) {n k : ℕ}
    (ha0 : a.coeff n ≠ 0) (hb0 : b.coeff (n - k) ≠ 0) :
    (asymptotePoly a b n k).natDegree = k := by
  refine le_antisymm (natDegree_asymptotePoly_le a b n k) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_asymptotePoly_of_le a b n le_rfl, Nat.sub_self, theta_zero_eq]
  exact div_ne_zero ha0 hb0

end EuclideanDivision

/-! ### 2. Real rational-function limits and Section 2 proof by induction -/

section RealLimits

private theorem tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun x : ℝ ↦ ∑ i ∈ s, f i x) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha0 := hf a (Finset.mem_insert_self a s)
    have hs0 := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa using ha0.add hs0

private theorem tendsto_eval_div_pow_atTop (P : ℝ[X]) {d : ℕ} (hP : P.natDegree ≤ d) :
    Tendsto (fun x : ℝ ↦ P.eval x / x ^ d) atTop (nhds (P.coeff d)) := by
  have hlt : P.natDegree < d + 1 := Nat.lt_succ_of_le hP
  have hcongr :
      (fun x : ℝ ↦ P.eval x / x ^ d) =ᶠ[atTop]
        fun x : ℝ ↦
          (∑ i ∈ Finset.range d, P.coeff i * (x ^ (d - i))⁻¹) + P.coeff d := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ, add_div,
      mul_div_cancel_right₀ _ (pow_ne_zero d hx0), div_eq_mul_inv, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i < d := Finset.mem_range.mp hi
    have hpow : x ^ d = x ^ (d - i) * x ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hid)]
    rw [← div_eq_mul_inv, hpow, mul_div_mul_right _ _ (pow_ne_zero i hx0), div_eq_mul_inv]
  rw [tendsto_congr' hcongr]
  have hsum :
      Tendsto (fun x : ℝ ↦ ∑ i ∈ Finset.range d, P.coeff i * (x ^ (d - i))⁻¹)
        atTop (nhds 0) := by
    refine tendsto_finset_sum_zero (Finset.range d) _ fun i hi ↦ ?_
    have hid : i < d := Finset.mem_range.mp hi
    have hne : d - i ≠ 0 := by omega
    have hterm :
        Tendsto (fun x : ℝ ↦ P.coeff i * (x ^ (d - i))⁻¹) atTop (nhds (P.coeff i * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hne))
    simpa using hterm
  simpa using hsum.add tendsto_const_nhds

private theorem tendsto_eval_div_eval_atTop (P Q : ℝ[X]) {d : ℕ}
    (hP : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d) (hQ0 : Q.coeff d ≠ 0) :
    Tendsto (fun x : ℝ ↦ P.eval x / Q.eval x) atTop (nhds (P.coeff d / Q.coeff d)) := by
  have hcongr :
      (fun x : ℝ ↦ (P.eval x / x ^ d) / (Q.eval x / x ^ d)) =ᶠ[atTop]
        fun x : ℝ ↦ P.eval x / Q.eval x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hpow : x ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hx)
    exact div_div_div_cancel_right₀ hpow _ _
  exact ((tendsto_eval_div_pow_atTop P hP).div
    (tendsto_eval_div_pow_atTop Q hQ) hQ0).congr' hcongr

private theorem eventually_eval_ne_zero_atTop (Q : ℝ[X]) {d : ℕ}
    (hQ : Q.natDegree ≤ d) (hQ0 : Q.coeff d ≠ 0) :
    ∀ᶠ x : ℝ in atTop, Q.eval x ≠ 0 := by
  have hlim := tendsto_eval_div_pow_atTop Q hQ
  have hev : ∀ᶠ x : ℝ in atTop, Q.eval x / x ^ d ≠ 0 :=
    hlim.eventually_ne hQ0
  filter_upwards [hev] with x hx hzero
  apply hx
  simp [hzero]

/-- **Base limit $\theta_0 = \lim_{x \to \infty} f(x) / x^k = a_n / b_{n-k}$ (`main.tex`,
Equations (8)--(9), lines 145--153).** -/
theorem tendsto_rationalFun_div_pow_k (a b : ℝ[X]) {n k : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0) :
    Tendsto (fun x : ℝ ↦ rationalFun a b x / x ^ k) atTop (nhds (theta a b n k 0)) := by
  rw [theta_zero_eq]
  have hQ_deg : (b * Polynomial.X ^ k).natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    rw [Polynomial.natDegree_X_pow]
    omega
  have hQ_coeff : (b * Polynomial.X ^ k).coeff n = b.coeff (n - k) := by
    have hn : n = (n - k) + k := by omega
    conv_lhs => rw [hn]
    exact Polynomial.coeff_mul_X_pow b k (n - k)
  have hQ0 : (b * Polynomial.X ^ k).coeff n ≠ 0 := by
    rw [hQ_coeff]
    exact hb0
  have hlim := tendsto_eval_div_eval_atTop a (b * Polynomial.X ^ k) ha hQ_deg hQ0
  rw [hQ_coeff] at hlim
  refine hlim.congr' ?_
  filter_upwards with x
  simp [rationalFun_apply, div_div]

/-- **General inductive limit step (`main.tex`, Equations (19)--(24), lines 225--305).**
Combining fractions as in Equations (21)--(22) and applying Lemma 2.1 (`lemma_2_1`) and Lemma 2.2
(`coeff_lemma21Poly_sub`) yields
\[
  \lim_{x \to \infty} \left(\frac{f(x)}{x^{k-\varphi}} -
    \sum_{\alpha=0}^{\varphi-1} \theta_\alpha x^{\varphi-\alpha}\right) = \theta_\varphi
\]
for every $\varphi \le k \le n$. -/
theorem tendsto_inductive_step (a b : ℝ[X]) {n k φ : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0) (hφ : φ ≤ k) :
    Tendsto
      (fun x : ℝ ↦
        rationalFun a b x / x ^ (k - φ) -
          ∑ α ∈ Finset.range φ, theta a b n k α * x ^ (φ - α))
      atTop (nhds (theta a b n k φ)) := by
  let P : ℝ[X] := lemma21Poly a b n k φ
  let Q : ℝ[X] := Polynomial.C (b.coeff (n - k) ^ φ) * b * Polynomial.X ^ (k - φ)
  have hP_deg : P.natDegree ≤ n - φ := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact lemma_2_1 a b hkn ha hb (by omega) (by omega)
  have hP_coeff : P.coeff (n - φ) = thetaPrime a b n k φ :=
    coeff_lemma21Poly_sub a b hkn hb hφ
  have hQ_deg : Q.natDegree ≤ n - φ := by
    dsimp [Q]
    refine le_trans Polynomial.natDegree_mul_le ?_
    rw [Polynomial.natDegree_X_pow]
    have hCb : (Polynomial.C (b.coeff (n - k) ^ φ) * b).natDegree ≤ n - k :=
      le_trans (Polynomial.natDegree_C_mul_le (b.coeff (n - k) ^ φ) b) hb
    omega
  have hQ_coeff : Q.coeff (n - φ) = b.coeff (n - k) ^ (φ + 1) := by
    dsimp [Q]
    have hsplit : n - φ = (n - k) + (k - φ) := by omega
    rw [hsplit, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, pow_succ]
  have hQ0 : Q.coeff (n - φ) ≠ 0 := by
    rw [hQ_coeff]
    exact pow_ne_zero (φ + 1) hb0
  have hlim := tendsto_eval_div_eval_atTop P Q hP_deg hQ_deg hQ0
  rw [hP_coeff, hQ_coeff, ← theta_def] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_eval_ne_zero_atTop b hb hb0] with x hx hbx
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hpow_b : b.coeff (n - k) ^ φ ≠ 0 := pow_ne_zero φ hb0
  have hpow_x : x ^ (k - φ) ≠ 0 := pow_ne_zero (k - φ) hx0
  have hsum_eval :
      (∑ α ∈ Finset.range φ,
        (Polynomial.monomial (k - α)
          (b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α)).eval x) =
        x ^ (k - φ) *
          ∑ α ∈ Finset.range φ,
            b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α * x ^ (φ - α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαφ : α < φ := Finset.mem_range.mp hα
    rw [Polynomial.eval_monomial]
    have hexp : k - α = (k - φ) + (φ - α) := by omega
    rw [hexp, pow_add]
    ring
  have hP_eval :
      P.eval x =
        b.coeff (n - k) ^ φ * a.eval x -
          b.eval x * x ^ (k - φ) *
            ∑ α ∈ Finset.range φ,
              b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α * x ^ (φ - α) := by
    dsimp [P]
    rw [lemma21Poly_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_finsetSum, hsum_eval, mul_assoc]
  have hQ_eval : Q.eval x = b.coeff (n - k) ^ φ * b.eval x * x ^ (k - φ) := by
    dsimp [Q]
    simp
  have hsum_theta :
      (∑ α ∈ Finset.range φ,
        b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α * x ^ (φ - α)) =
        b.coeff (n - k) ^ φ *
          ∑ α ∈ Finset.range φ, theta a b n k α * x ^ (φ - α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαφ : α < φ := Finset.mem_range.mp hα
    rw [theta_def]
    have hexp : φ = (φ - 1 - α) + (α + 1) := by omega
    have hne : b.coeff (n - k) ^ (α + 1) ≠ 0 := pow_ne_zero (α + 1) hb0
    calc
      b.coeff (n - k) ^ (φ - 1 - α) * thetaPrime a b n k α * x ^ (φ - α)
          = b.coeff (n - k) ^ (φ - 1 - α) *
              (b.coeff (n - k) ^ (α + 1) *
                (thetaPrime a b n k α / b.coeff (n - k) ^ (α + 1))) * x ^ (φ - α) := by
            rw [mul_div_cancel₀ _ hne]
      _ = (b.coeff (n - k) ^ (φ - 1 - α) * b.coeff (n - k) ^ (α + 1)) *
            ((thetaPrime a b n k α / b.coeff (n - k) ^ (α + 1)) * x ^ (φ - α)) := by ring
      _ = b.coeff (n - k) ^ φ *
            (thetaPrime a b n k α / b.coeff (n - k) ^ (α + 1) * x ^ (φ - α)) := by
            rw [← pow_add, ← hexp]
  rw [hP_eval, hQ_eval, hsum_theta, rationalFun_apply]
  have hden_ne : b.coeff (n - k) ^ φ * b.eval x * x ^ (k - φ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hpow_b hbx) hpow_x
  rw [sub_div]
  have h1 :
      b.coeff (n - k) ^ φ * a.eval x /
          (b.coeff (n - k) ^ φ * b.eval x * x ^ (k - φ)) =
        a.eval x / b.eval x / x ^ (k - φ) := by
    rw [← div_div, mul_div_mul_left _ _ hpow_b]
  have h2 :
      b.eval x * x ^ (k - φ) *
          (b.coeff (n - k) ^ φ * ∑ α ∈ Finset.range φ, theta a b n k α * x ^ (φ - α)) /
          (b.coeff (n - k) ^ φ * b.eval x * x ^ (k - φ)) =
        ∑ α ∈ Finset.range φ, theta a b n k α * x ^ (φ - α) := by
    have hcomm :
        b.eval x * x ^ (k - φ) *
            (b.coeff (n - k) ^ φ * ∑ α ∈ Finset.range φ, theta a b n k α * x ^ (φ - α)) =
          (b.coeff (n - k) ^ φ * b.eval x * x ^ (k - φ)) *
            ∑ α ∈ Finset.range φ, theta a b n k α * x ^ (φ - α) := by ring
    rw [hcomm, mul_div_cancel_left₀ _ hden_ne]
  rw [h1, h2]

/-- **Inductive step $\alpha = 1$ (`main.tex`, Equations (15)--(17), lines 188--209).**
For $1 \le k \le n$,
\[
  \lim_{x \to \infty} \left(\frac{f(x)}{x^{k-1}} - \theta_0 x\right) = \theta_1 =
    \frac{a_{n-1} b_{n-k} - a_n b_{n-k-1}}{b_{n-k}^2}.
\] -/
theorem tendsto_rationalFun_step_one (a b : ℝ[X]) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0) :
    Tendsto (fun x : ℝ ↦ rationalFun a b x / x ^ (k - 1) - theta a b n k 0 * x)
      atTop (nhds (theta a b n k 1)) := by
  have h := tendsto_inductive_step a b hkn ha hb hb0 hk1
  simpa using h

/-- **Main Asymptote Theorem (`main.tex`, Section 1 lines 75--106 and Section 2 lines 108--307).**
For any real polynomials $a, b \in \mathbb{R}[X]$ with $k \le n$, $\deg a \le n$,
$\deg b \le n - k$, and $b_{n-k} \ne 0$, the determinantal polynomial `asymptotePoly a b n k` is
an asymptote of $f(x) = a(x) / b(x)$ as $x \to \infty$:
\[
  \lim_{x \to \infty} \left(\frac{a(x)}{b(x)} - (\mathrm{asymptotePoly}\ a\ b\ n\ k)(x)\right)
    = 0.
\] -/
theorem isAsymptote_asymptotePoly (a b : ℝ[X]) {n k : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0) :
    IsAsymptote (rationalFun a b) (fun x ↦ (asymptotePoly a b n k).eval x) := by
  rw [isAsymptote_iff]
  let P : ℝ[X] := a - b * asymptotePoly a b n k
  have hP_deg : P.natDegree ≤ n - k := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    exact coeff_sub_mul_asymptotePoly_eq_zero_of_ge a b hkn ha hb hb0 (by omega)
  have hP_coeff : P.coeff (n - k) = 0 :=
    coeff_sub_mul_asymptotePoly_eq_zero_of_ge a b hkn ha hb hb0 le_rfl
  have hlim := tendsto_eval_div_eval_atTop P b hP_deg hb hb0
  rw [hP_coeff, zero_div] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_eval_ne_zero_atTop b hb hb0] with x hbx
  dsimp [P]
  rw [Polynomial.eval_sub, Polynomial.eval_mul, sub_div, mul_div_cancel_left₀ _ hbx,
    rationalFun_apply]

/-- **Equation (19) (`main.tex`, line 225): inductive coefficient extraction from an asymptote.**
If a polynomial $g(x) = \sum_{\alpha=0}^k c_\alpha x^{k-\alpha}$ satisfies
$\lim_{x \to \infty} (f(x) - g(x)) = 0$, then for every $\varphi \le k$,
\[
  \lim_{x \to \infty} \left(\frac{f(x)}{x^{k-\varphi}} -
    \sum_{\alpha=0}^{\varphi-1} c_\alpha x^{\varphi-\alpha}\right) = c_\varphi.
\] -/
theorem tendsto_coeff_of_isAsymptote (f : ℝ → ℝ) (c : ℕ → ℝ) {k φ : ℕ}
    (hφ : φ ≤ k)
    (hasym : IsAsymptote f (fun x ↦ ∑ α ∈ Finset.range (k + 1), c α * x ^ (k - α))) :
    Tendsto
      (fun x : ℝ ↦
        f x / x ^ (k - φ) - ∑ α ∈ Finset.range φ, c α * x ^ (φ - α))
      atTop (nhds (c φ)) := by
  rw [isAsymptote_iff] at hasym
  have hdiv :
      Tendsto
        (fun x : ℝ ↦
          (f x - ∑ α ∈ Finset.range (k + 1), c α * x ^ (k - α)) / x ^ (k - φ))
        atTop (nhds 0) := by
    by_cases hφk : φ = k
    · subst hφk
      simpa using hasym
    · have hne : k - φ ≠ 0 := by omega
      have hinv : Tendsto (fun x : ℝ ↦ (x ^ (k - φ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hne)
      simpa [div_eq_mul_inv] using hasym.mul hinv
  have htail :
      Tendsto
        (fun x : ℝ ↦ ∑ α ∈ Finset.Ico (φ + 1) (k + 1), c α * (x ^ (α - φ))⁻¹)
        atTop (nhds 0) := by
    refine tendsto_finset_sum_zero (Finset.Ico (φ + 1) (k + 1)) _ fun α hα ↦ ?_
    have hα_mem := Finset.mem_Ico.mp hα
    have hne : α - φ ≠ 0 := by omega
    have hterm :
        Tendsto (fun x : ℝ ↦ c α * (x ^ (α - φ))⁻¹) atTop (nhds (c α * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hne))
    simpa using hterm
  have hcomb :
      Tendsto
        (fun x : ℝ ↦
          (f x - ∑ α ∈ Finset.range (k + 1), c α * x ^ (k - α)) / x ^ (k - φ) +
            c φ + ∑ α ∈ Finset.Ico (φ + 1) (k + 1), c α * (x ^ (α - φ))⁻¹)
        atTop (nhds (c φ)) := by
    simpa using (hdiv.add tendsto_const_nhds).add htail
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsplit1 : φ + 1 ≤ k + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hsplit1, Finset.sum_range_succ]
  rw [sub_div, add_div, add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero (k - φ) hx0)]
  have hhead :
      (∑ α ∈ Finset.range φ, c α * x ^ (k - α)) / x ^ (k - φ) =
        ∑ α ∈ Finset.range φ, c α * x ^ (φ - α) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαφ : α < φ := Finset.mem_range.mp hα
    have hexp : k - α = (φ - α) + (k - φ) := by omega
    rw [← div_eq_mul_inv, hexp, pow_add, ← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero (k - φ) hx0)]
  have hrest :
      (∑ α ∈ Finset.Ico (φ + 1) (k + 1), c α * x ^ (k - α)) / x ^ (k - φ) =
        ∑ α ∈ Finset.Ico (φ + 1) (k + 1), c α * (x ^ (α - φ))⁻¹ := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hα_mem := Finset.mem_Ico.mp hα
    have hexp : k - φ = (α - φ) + (k - α) := by omega
    rw [← div_eq_mul_inv, hexp, pow_add,
      mul_div_mul_right _ _ (pow_ne_zero (k - α) hx0), div_eq_mul_inv]
  rw [hhead, hrest]
  ring

/-- **Section 2 Strong Induction Theorem (`main.tex`, lines 165--306).**
By strong induction on $\varphi \le k$, if $\sum_{\alpha=0}^k c_\alpha x^{k-\alpha}$ is an
asymptote of $f(x) = a(x) / b(x)$, then $c_\varphi = \theta_\varphi$ for every $\varphi \le k$. -/
theorem coeff_eq_theta_by_strong_induction (a b : ℝ[X]) (c : ℕ → ℝ) {n k : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0)
    (hasym :
      IsAsymptote (rationalFun a b)
        (fun x ↦ ∑ α ∈ Finset.range (k + 1), c α * x ^ (k - α))) :
    ∀ φ ≤ k, c φ = theta a b n k φ := by
  intro φ
  induction φ using Nat.strong_induction_on with
  | ind φ ih =>
    intro hφ
    have hlim_c := tendsto_coeff_of_isAsymptote (rationalFun a b) c hφ hasym
    have hlim_theta := tendsto_inductive_step a b hkn ha hb hb0 hφ
    have hsum_eq :
        (fun x : ℝ ↦
          rationalFun a b x / x ^ (k - φ) - ∑ α ∈ Finset.range φ, c α * x ^ (φ - α)) =
          fun x : ℝ ↦
            rationalFun a b x / x ^ (k - φ) -
              ∑ α ∈ Finset.range φ, theta a b n k α * x ^ (φ - α) := by
      ext x
      congr 1
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hαφ : α < φ := Finset.mem_range.mp hα
      rw [ih α hαφ (by omega)]
    rw [hsum_eq] at hlim_c
    exact tendsto_nhds_unique hlim_c hlim_theta

/-- **Uniqueness and characterization of the asymptote polynomial (`main.tex`, Sections 1--2).**
For real polynomials $a, b \in \mathbb{R}[X]$ with $k \le n$, $\deg a \le n$, $\deg b \le n - k$,
and $b_{n-k} \ne 0$, a polynomial $g \in \mathbb{R}[X]$ of degree at most $k$ satisfies
$\lim_{x \to \infty} (a(x) / b(x) - g(x)) = 0$ if and only if
$g = \mathrm{asymptotePoly}\ a\ b\ n\ k$. -/
theorem isAsymptote_poly_iff_eq_asymptotePoly (a b g : ℝ[X]) {n k : ℕ}
    (hkn : k ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - k)
    (hb0 : b.coeff (n - k) ≠ 0) (hg : g.natDegree ≤ k) :
    IsAsymptote (rationalFun a b) (fun x ↦ g.eval x) ↔ g = asymptotePoly a b n k := by
  constructor
  · intro hasym
    have hgeval :
        (fun x : ℝ ↦ g.eval x) =
          fun x : ℝ ↦ ∑ α ∈ Finset.range (k + 1), g.coeff (k - α) * x ^ (k - α) := by
      ext x
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg)]
      refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_range.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i₁ hi₁ i₂ hi₂ h
        have := Finset.mem_range.mp hi₁
        have := Finset.mem_range.mp hi₂
        omega
      · intro α hα
        have := Finset.mem_range.mp hα
        exact ⟨k - α, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        have := Finset.mem_range.mp hi
        have hsub : k - (k - i) = i := by omega
        rw [hsub]
    rw [hgeval] at hasym
    have hcoeff :=
      coeff_eq_theta_by_strong_induction a b (fun α ↦ g.coeff (k - α)) hkn ha hb hb0 hasym
    ext m
    by_cases hmk : m ≤ k
    · rw [coeff_asymptotePoly_of_le a b n hmk]
      have hspec := hcoeff (k - m) (by omega)
      have hsub : k - (k - m) = m := by omega
      rw [hsub] at hspec
      exact hspec
    · have hgt : k < m := by omega
      rw [coeff_asymptotePoly_of_gt a b n hgt,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rintro rfl
    exact isAsymptote_asymptotePoly a b hkn ha hb hb0

end RealLimits

end Papers.arxiv_2104_06185
