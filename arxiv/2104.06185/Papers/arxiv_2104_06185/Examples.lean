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

public import Papers.arxiv_2104_06185.Asymptote

/-!
# Specializations and Worked Examples (Sections 1 and 4)

This module formalizes the special cases and worked examples from Section 1 (`lines 29--74`) and
Section 4 (*"Examples"*, Subsections 4.1 and 4.2, Examples 4.1, 4.2, and 4.3, `lines 509--600`) of
Lam Mason and Asterios Skodras, *"A General Formula for Asymptotes of Rational Polynomial
Functions"* (`arXiv:2104.06185v1`).

* **Horizontal asymptote ($k = 0$)**: `asymptotePoly_horizontal`, `isAsymptote_horizontal`.
* **Oblique asymptote ($k = 1$, Subsection 4.1 & Section 1 limits)**: `asymptotePoly_oblique`,
  `tendsto_oblique_slope`, `tendsto_oblique_intercept`.
* **Curvilinear quadratic asymptote ($k = 2$, Subsection 4.2)**: `asymptotePoly_curvilinear`.
* **Worked examples**:
  * `example_1_2_and_4_1`: $f(x) = (5x^3 + 13x^2 + 3x + 9) / (4x^2 + 5x + 7)$ (Examples 1.2 & 4.1).
  * `example_4_2`: $f(x) = (x^4 - 2x^3 + 3x - 9) / (2x^2 - 5)$ (Example 4.2).
  * `example_1_1_and_4_3`: $f(x) = (8x^3 + 7) / (x - 4)$ (Examples 1.1 & 4.3).

## Main declarations

* `Papers.arxiv_2104_06185.asymptotePoly_horizontal`
* `Papers.arxiv_2104_06185.isAsymptote_horizontal`
* `Papers.arxiv_2104_06185.asymptotePoly_oblique`
* `Papers.arxiv_2104_06185.tendsto_oblique_slope`
* `Papers.arxiv_2104_06185.tendsto_oblique_intercept`
* `Papers.arxiv_2104_06185.tendsto_oblique_slope_of_isAsymptote`
* `Papers.arxiv_2104_06185.tendsto_oblique_intercept_of_isAsymptote`
* `Papers.arxiv_2104_06185.asymptotePoly_curvilinear`
* `Papers.arxiv_2104_06185.example_1_2_and_4_1`
* `Papers.arxiv_2104_06185.example_4_2`
* `Papers.arxiv_2104_06185.example_1_1_and_4_3`

## Source correspondence

* `main.tex`, Abstract and Section 1 (`lines 17, 27--74`) ->
  `asymptotePoly_horizontal`, `isAsymptote_horizontal`, `tendsto_oblique_slope`,
  `tendsto_oblique_intercept`, `tendsto_oblique_slope_of_isAsymptote`,
  `tendsto_oblique_intercept_of_isAsymptote`, `example_1_2_and_4_1`, `example_1_1_and_4_3`
* `main.tex`, Section 4 (`lines 509--600`) ->
  `asymptotePoly_oblique`, `asymptotePoly_curvilinear`, `example_1_2_and_4_1`, `example_4_2`,
  `example_1_1_and_4_3`

## Formalization Notes

None in Section 4; see `README.md#formalization-notes` for Lemma 2.1.
-/

public section

namespace Papers.arxiv_2104_06185

open Polynomial Matrix Finset Filter Topology

section Examples

variable {K : Type*} [Field K]

/-- **Horizontal Asymptote Formula ($k = 0$, `main.tex`, lines 17 and 27).**
For $k = 0$, the determinantal asymptote polynomial evaluates constantly to $a_n / b_n$. -/
theorem asymptotePoly_horizontal (a b : K[X]) (n : ℕ) (x : K) :
    (asymptotePoly a b n 0).eval x = a.coeff n / b.coeff n := by
  rw [eval_asymptotePoly, Finset.sum_range_one, theta_zero_eq]
  simp

/-- **Horizontal asymptote limit (`main.tex`, lines 17 and 27).**
When $\deg a \le n$, $\deg b \le n$, and $b_n \ne 0$, the constant $a_n / b_n$ is the
horizontal asymptote of $f(x) = a(x) / b(x)$. -/
theorem isAsymptote_horizontal (a b : ℝ[X]) {n : ℕ}
    (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n) (hb0 : b.coeff n ≠ 0) :
    IsAsymptote (rationalFun a b) (fun _ : ℝ ↦ a.coeff n / b.coeff n) := by
  have hasym := isAsymptote_asymptotePoly a b (Nat.zero_le n) ha hb hb0
  simpa [asymptotePoly_horizontal] using hasym

/-- **Subsection 4.1 Oblique Asymptote Formula ($k = 1$, `main.tex`, lines 511--522).**
For $k = 1$, the determinantal asymptote polynomial evaluates to
\[
  y = \frac{a_n}{b_{n-1}} x - \frac{
    \begin{vmatrix}
      a_n & a_{n-1} \\
      b_{n-1} & b_{n-2}
    \end{vmatrix}}{b_{n-1}^2}.
\] -/
theorem asymptotePoly_oblique (a b : K[X]) (n : ℕ) (x : K) :
    (asymptotePoly a b n 1).eval x =
      a.coeff n / b.coeff (n - 1) * x -
        (asymptoteMatrix a b n 1 1).det / b.coeff (n - 1) ^ 2 := by
  rw [eval_asymptotePoly, Finset.sum_range_succ, Finset.sum_range_one]
  rw [theta_zero_eq, theta_def, thetaPrime_def]
  simp only [Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, mul_one]
  ring

/-- **Section 1 oblique slope limit (`main.tex`, line 47):
$a = \lim_{x \to \infty} f(x) / x = a_n / b_{n-1}$.** -/
theorem tendsto_oblique_slope (a b : ℝ[X]) {n : ℕ}
    (hn : 1 ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - 1)
    (hb0 : b.coeff (n - 1) ≠ 0) :
    Tendsto (fun x : ℝ ↦ rationalFun a b x / x) atTop
      (nhds (a.coeff n / b.coeff (n - 1))) := by
  have h := tendsto_rationalFun_div_pow_k a b hn ha hb hb0
  simpa [theta_zero_eq] using h

/-- **Section 1 oblique intercept limit (`main.tex`, line 51):
$b = \lim_{x \to \infty} (f(x) - a x) = -\det(M_1) / b_{n-1}^2$.** -/
theorem tendsto_oblique_intercept (a b : ℝ[X]) {n : ℕ}
    (hn : 1 ≤ n) (ha : a.natDegree ≤ n) (hb : b.natDegree ≤ n - 1)
    (hb0 : b.coeff (n - 1) ≠ 0) :
    Tendsto (fun x : ℝ ↦ rationalFun a b x - a.coeff n / b.coeff (n - 1) * x) atTop
      (nhds (-(asymptoteMatrix a b n 1 1).det / b.coeff (n - 1) ^ 2)) := by
  have h := tendsto_rationalFun_step_one a b le_rfl hn ha hb hb0
  have heq : theta a b n 1 1 = -(asymptoteMatrix a b n 1 1).det / b.coeff (n - 1) ^ 2 := by
    rw [theta_def, thetaPrime_def]; ring
  rw [heq] at h
  simpa [theta_zero_eq] using h

/-- **Section 1 oblique limit characterization (`main.tex`, lines 41--52): slope.**
If $y = c_0 x + c_1$ is an oblique asymptote of $f$, then $c_0 = \lim_{x \to \infty} f(x) / x$. -/
theorem tendsto_oblique_slope_of_isAsymptote (f : ℝ → ℝ) (c₀ c₁ : ℝ)
    (hasym : IsAsymptote f (fun x ↦ c₀ * x + c₁)) :
    Tendsto (fun x : ℝ ↦ f x / x) atTop (nhds c₀) := by
  let c : ℕ → ℝ := fun α ↦ if α = 0 then c₀ else c₁
  have hsum :
      (fun x : ℝ ↦ c₀ * x + c₁) = fun x ↦ ∑ α ∈ Finset.range 2, c α * x ^ (1 - α) := by
    ext x
    simp [Finset.sum_range_succ, c]
  rw [hsum] at hasym
  have h := tendsto_coeff_of_isAsymptote f c (k := 1) (φ := 0) (Nat.zero_le 1) hasym
  simpa [c] using h

/-- **Section 1 oblique limit characterization (`main.tex`, lines 41--52): intercept.**
If $y = c_0 x + c_1$ is an oblique asymptote of $f$, then
$c_1 = \lim_{x \to \infty} (f(x) - c_0 x)$. -/
theorem tendsto_oblique_intercept_of_isAsymptote (f : ℝ → ℝ) (c₀ c₁ : ℝ)
    (hasym : IsAsymptote f (fun x ↦ c₀ * x + c₁)) :
    Tendsto (fun x : ℝ ↦ f x - c₀ * x) atTop (nhds c₁) := by
  let c : ℕ → ℝ := fun α ↦ if α = 0 then c₀ else c₁
  have hsum :
      (fun x : ℝ ↦ c₀ * x + c₁) = fun x ↦ ∑ α ∈ Finset.range 2, c α * x ^ (1 - α) := by
    ext x
    simp [Finset.sum_range_succ, c]
  rw [hsum] at hasym
  have h := tendsto_coeff_of_isAsymptote f c (k := 1) (φ := 1) le_rfl hasym
  simpa [Finset.sum_range_one, c] using h

/-- **Subsection 4.2 Curvilinear Asymptote Formula ($k = 2$, `main.tex`, lines 540--557).**
For $k = 2$, the determinantal asymptote polynomial evaluates to
\[
  y = \frac{a_n}{b_{n-2}} x^2
    - \frac{\det(M_1)}{b_{n-2}^2} x
    + \frac{\det(M_2)}{b_{n-2}^3}.
\] -/
theorem asymptotePoly_curvilinear (a b : K[X]) (n : ℕ) (x : K) :
    (asymptotePoly a b n 2).eval x =
      a.coeff n / b.coeff (n - 2) * x ^ 2 -
        (asymptoteMatrix a b n 2 1).det / b.coeff (n - 2) ^ 2 * x +
        (asymptoteMatrix a b n 2 2).det / b.coeff (n - 2) ^ 3 := by
  rw [eval_asymptotePoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [theta_zero_eq, theta_def, theta_def, thetaPrime_def, thetaPrime_def]
  simp only [Nat.sub_zero, Nat.reduceSub, pow_one, Nat.sub_self, pow_zero, mul_one]
  ring

/-- **Examples 1.2 and 4.1 (`main.tex`, lines 53--74 and 524--538).**
For $f(x) = (5x^3 + 13x^2 + 3x + 9) / (4x^2 + 5x + 7)$ ($n = 3$, $k = 1$), the oblique limit
slope and intercept are $\lim_{x \to \infty} f(x) / x = 5 / 4$ and
$\lim_{x \to \infty} (f(x) - \frac{5}{4} x) = 27 / 16$, the determinantal asymptote
coefficients are $\theta_0 = 5 / 4$ and $\theta_1 = 27 / 16$, the determinantal asymptote
polynomial is $g(x) = \frac{5}{4} x + \frac{27}{16}$, and
$\lim_{x \to \infty} (f(x) - g(x)) = 0$. -/
theorem example_1_2_and_4_1 :
    let a : ℝ[X] :=
      Polynomial.monomial 3 5 + Polynomial.monomial 2 13 +
        Polynomial.monomial 1 3 + Polynomial.C 9
    let b : ℝ[X] :=
      Polynomial.monomial 2 4 + Polynomial.monomial 1 5 + Polynomial.C 7
    theta a b 3 1 0 = 5 / 4 ∧
      theta a b 3 1 1 = 27 / 16 ∧
      Tendsto (fun x : ℝ ↦ rationalFun a b x / x) atTop (nhds (5 / 4)) ∧
      Tendsto (fun x : ℝ ↦ rationalFun a b x - (5 / 4 : ℝ) * x) atTop (nhds (27 / 16)) ∧
      (∀ x : ℝ, (asymptotePoly a b 3 1).eval x = (5 / 4 : ℝ) * x + 27 / 16) ∧
      IsAsymptote (rationalFun a b) (fun x ↦ (5 / 4 : ℝ) * x + 27 / 16) := by
  intro a b
  have h0 : theta a b 3 1 0 = 5 / 4 := by
    simp [a, b, theta_zero_eq, Polynomial.coeff_monomial]
  have h1 : theta a b 3 1 1 = 27 / 16 := by
    rw [theta_one_eq]
    simp [a, b, Polynomial.coeff_monomial]
    norm_num
  have heval : ∀ x : ℝ, (asymptotePoly a b 3 1).eval x = (5 / 4 : ℝ) * x + 27 / 16 := by
    intro x
    rw [eval_asymptotePoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, h1]
  have ha : a.natDegree ≤ 3 := by
    dsimp [a]
    compute_degree!
  have hb : b.natDegree ≤ 3 - 1 := by
    dsimp [b]
    compute_degree!
  have hb0 : b.coeff (3 - 1) ≠ 0 := by
    simp [b, Polynomial.coeff_monomial]
  have hslope : Tendsto (fun x : ℝ ↦ rationalFun a b x / x) atTop (nhds (5 / 4)) := by
    have h := tendsto_oblique_slope a b (by decide : 1 ≤ 3) ha hb hb0
    have hcoeff : a.coeff 3 / b.coeff (3 - 1) = (5 / 4 : ℝ) := by
      simp [a, b, Polynomial.coeff_monomial]
    rwa [hcoeff] at h
  have hinter :
      Tendsto (fun x : ℝ ↦ rationalFun a b x - (5 / 4 : ℝ) * x) atTop (nhds (27 / 16)) := by
    have h := tendsto_oblique_intercept a b (by decide : 1 ≤ 3) ha hb hb0
    have hcoeff : a.coeff 3 / b.coeff (3 - 1) = (5 / 4 : ℝ) := by
      simp [a, b, Polynomial.coeff_monomial]
    have hdet : -(asymptoteMatrix a b 3 1 1).det / b.coeff (3 - 1) ^ 2 = (27 / 16 : ℝ) := by
      have hsub : -(asymptoteMatrix a b 3 1 1).det = thetaPrime a b 3 1 1 := by
        rw [thetaPrime_def, pow_one, neg_one_mul]
      rw [hsub, ← theta_def]
      exact h1
    rwa [hcoeff, hdet] at h
  have hasym := isAsymptote_asymptotePoly a b (by decide : 1 ≤ 3) ha hb hb0
  simp only [heval] at hasym
  exact ⟨h0, h1, hslope, hinter, heval, hasym⟩

/-- **Example 4.2 (`main.tex`, lines 559--578).**
For $f(x) = (x^4 - 2x^3 + 3x - 9) / (2x^2 - 5)$ ($n = 4$, $k = 2$), the curvilinear asymptote
coefficients are $\theta_0 = 1 / 2$, $\theta_1 = -1$, and $\theta_2 = 5 / 4$, the determinantal
asymptote polynomial evaluates to $g(x) = \frac{1}{2} x^2 - x + \frac{5}{4}$, and
$\lim_{x \to \infty} (f(x) - g(x)) = 0$. -/
theorem example_4_2 :
    let a : ℝ[X] :=
      Polynomial.monomial 4 1 - Polynomial.monomial 3 2 +
        Polynomial.monomial 1 3 - Polynomial.C 9
    let b : ℝ[X] := Polynomial.monomial 2 2 - Polynomial.C 5
    theta a b 4 2 0 = 1 / 2 ∧
      theta a b 4 2 1 = -1 ∧
      theta a b 4 2 2 = 5 / 4 ∧
      (∀ x : ℝ, (asymptotePoly a b 4 2).eval x = x ^ 2 / 2 - x + 5 / 4) ∧
      IsAsymptote (rationalFun a b) (fun x ↦ x ^ 2 / 2 - x + 5 / 4) := by
  intro a b
  have h0 : theta a b 4 2 0 = 1 / 2 := by
    simp [a, b, theta_zero_eq, Polynomial.coeff_monomial]
  have h1 : theta a b 4 2 1 = -1 := by
    rw [theta_one_eq]
    simp [a, b, Polynomial.coeff_monomial]
    norm_num
  have h2 : theta a b 4 2 2 = 5 / 4 := by
    rw [theta_def, lemma_2_2]
    simp [Finset.sum_range_succ, a, b, thetaPrime_zero, thetaPrime_one, Polynomial.coeff_monomial]
    norm_num
  have heval : ∀ x : ℝ, (asymptotePoly a b 4 2).eval x = x ^ 2 / 2 - x + 5 / 4 := by
    intro x
    rw [eval_asymptotePoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, h1, h2]
    ring
  have ha : a.natDegree ≤ 4 := by
    dsimp [a]
    compute_degree!
  have hb : b.natDegree ≤ 4 - 2 := by
    dsimp [b]
    compute_degree!
  have hb0 : b.coeff (4 - 2) ≠ 0 := by
    simp [b]
  have hasym := isAsymptote_asymptotePoly a b (by decide : 2 ≤ 4) ha hb hb0
  simp only [heval] at hasym
  exact ⟨h0, h1, h2, heval, hasym⟩

/-- **Examples 1.1 and 4.3 (`main.tex`, lines 29--40 and 580--600).**
For $f(x) = (8x^3 + 7) / (x - 4)$ ($n = 3$, $k = 2$, exercising the boundary condition
$b_{-1} = 0$), Euclidean division gives $8x^3 + 7 = (8x^2 + 32x + 128)(x - 4) + 519$, the
determinantal coefficients are $\theta_0 = 8$, $\theta_1 = 32$, and $\theta_2 = 128$, the
asymptote polynomial is $g(x) = 8x^2 + 32x + 128$, and $\lim_{x \to \infty} (f(x) - g(x)) = 0$. -/
theorem example_1_1_and_4_3 :
    let a : ℝ[X] := Polynomial.monomial 3 8 + Polynomial.C 7
    let b : ℝ[X] := Polynomial.monomial 1 1 - Polynomial.C 4
    theta a b 3 2 0 = 8 ∧
      theta a b 3 2 1 = 32 ∧
      theta a b 3 2 2 = 128 ∧
      (∀ x : ℝ, (asymptotePoly a b 3 2).eval x = 8 * x ^ 2 + 32 * x + 128) ∧
      (∀ x : ℝ, a.eval x = (8 * x ^ 2 + 32 * x + 128) * b.eval x + 519) ∧
      IsAsymptote (rationalFun a b) (fun x ↦ 8 * x ^ 2 + 32 * x + 128) := by
  intro a b
  have h0 : theta a b 3 2 0 = 8 := by
    simp [a, b, theta_zero_eq]
  have h1 : theta a b 3 2 1 = 32 := by
    rw [theta_one_eq]
    simp [a, b, Polynomial.coeff_monomial]
    norm_num
  have h2 : theta a b 3 2 2 = 128 := by
    rw [theta_def, lemma_2_2]
    simp [Finset.sum_range_succ, a, b, denCoeff_def, thetaPrime_one, Polynomial.coeff_monomial]
    norm_num
  have heval : ∀ x : ℝ, (asymptotePoly a b 3 2).eval x = 8 * x ^ 2 + 32 * x + 128 := by
    intro x
    rw [eval_asymptotePoly, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [h0, h1, h2]
  have heucl : ∀ x : ℝ, a.eval x = (8 * x ^ 2 + 32 * x + 128) * b.eval x + 519 := by
    intro x
    simp [a, b]
    ring
  have ha : a.natDegree ≤ 3 := by
    dsimp [a]
    compute_degree!
  have hb : b.natDegree ≤ 3 - 2 := by
    dsimp [b]
    compute_degree!
  have hb0 : b.coeff (3 - 2) ≠ 0 := by
    simp [b]
  have hasym := isAsymptote_asymptotePoly a b (by decide : 2 ≤ 3) ha hb hb0
  simp only [heval] at hasym
  exact ⟨h0, h1, h2, heval, heucl, hasym⟩

end Examples

end Papers.arxiv_2104_06185
