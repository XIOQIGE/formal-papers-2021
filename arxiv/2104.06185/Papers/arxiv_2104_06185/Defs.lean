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

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Basic

/-!
# Determinantal Asymptote Matrices and Polynomial Carriers

This module defines the determinantal coefficient matrices, signed determinants, asymptote
coefficients, asymptote polynomials, and real rational-function asymptote predicate from
Lam Mason and Asterios Skodras, *"A General Formula for Asymptotes of Rational Polynomial
Functions"* (`arXiv:2104.06185v1`).

For a rational polynomial function
\[
  f(x) = \frac{\sum_{r=0}^n a_r x^r}{\sum_{i=0}^{n-k} b_i x^i}
\]
with $k \le n$ and convention $b_i = 0$ for $i < 0$ (and $a_r = 0$ for $r < 0$), the paper
expresses the degree-$k$ asymptote polynomial as
\[
  g(x) = \sum_{\alpha=0}^k \theta_\alpha x^{k-\alpha},
  \qquad
  \theta_\alpha = \frac{\theta_\alpha'}{b_{n-k}^{\alpha+1}},
  \qquad
  \theta_\alpha' = (-1)^\alpha \det(M_\alpha),
\]
where $M_\alpha$ is the $(\alpha + 1) \times (\alpha + 1)$ upper-Hessenberg matrix whose top row
lists $a_n, a_{n-1}, \dots, a_{n-\alpha}$ and whose remaining rows are shifted Toeplitz rows of
the denominator coefficients $b_{n-k}, b_{n-k-1}, \dots$ above and on the subdiagonal.

## Main declarations

* `Papers.arxiv_2104_06185.numCoeff`: guarded numerator coefficient $a_{n-c}$ ($0$ when $c > n$).
* `Papers.arxiv_2104_06185.denCoeff`: guarded denominator coefficient $b_{(n-k)-d}$ implementing
  the paper's boundary condition $b_i = 0$ for $i < 0$ ($0$ when $d > n - k$).
* `Papers.arxiv_2104_06185.asymptoteMatrix`: the $(\alpha + 1) \times (\alpha + 1)$
  upper-Hessenberg matrix $M_\alpha$ from Equations (10), (20), and (25).
* `Papers.arxiv_2104_06185.asymptoteMatrix_eq_hessenbergColMatrix`: bridge identifying
  `asymptoteMatrix` with `Matrix.hessenbergColMatrix`.
* `Papers.arxiv_2104_06185.bottomExpansionMatrix`: the $(m + 1) \times (m + 1)$ intermediate
  minor appearing in the iterated bottom-row cofactor expansion in Section 3.2.
* `Papers.arxiv_2104_06185.thetaPrime`: the signed determinant $\theta_\alpha' = (-1)^\alpha
  \det(M_\alpha)$ from Equation (20).
* `Papers.arxiv_2104_06185.theta`: the asymptote coefficient
  $\theta_\alpha = \theta_\alpha' / b_{n-k}^{\alpha+1}$ from Equation (10).
* `Papers.arxiv_2104_06185.asymptotePoly`: the determinantal asymptote polynomial
  $g(x) = \sum_{\alpha=0}^k \theta_\alpha x^{k-\alpha}$ from Equations (2) and (10).
* `Papers.arxiv_2104_06185.rationalFun`: real evaluation $x \mapsto a(x) / b(x)$ of a rational
  polynomial function (Equation (1)).
* `Papers.arxiv_2104_06185.IsAsymptote`: the asymptotic convergence relation
  $\lim_{x \to \infty} (f(x) - g(x)) = 0$ (Equation (3)).

## Source correspondence

* `main.tex`, Section 1 (lines 75--106) and Section 2
  (Equations (1)--(3), (10), (20), lines 109--258) -> `numCoeff`, `denCoeff`, `asymptoteMatrix`,
  `thetaPrime`, `theta`, `asymptotePoly`, `rationalFun`, `IsAsymptote`
* `main.tex`, Section 3.2 (lines 350--483) ->
  `bottomExpansionMatrix`

## Formalization Notes

See `README.md#formalization-notes` for the typographical exponent note on Lemma 2.1
(line 270 vs. line 321).
-/

public section

namespace Papers.arxiv_2104_06185

open Polynomial Matrix Finset Filter Topology

/-! ### 1. Guarded polynomial coefficient lookups -/

section CoeffLookup

variable {R : Type*} [Semiring R]

/-- The guarded numerator coefficient $a_{n-c}$ of a polynomial $a \in R[X]$ relative to degree
index $n$, returning $0$ when $c > n$ (i.e., $n - c < 0$). -/
def numCoeff (a : R[X]) (n c : ℕ) : R :=
  if c ≤ n then a.coeff (n - c) else 0

theorem numCoeff_def (a : R[X]) (n c : ℕ) :
    numCoeff a n c = if c ≤ n then a.coeff (n - c) else 0 := by rfl

@[simp, grind =]
theorem numCoeff_of_le (a : R[X]) {n c : ℕ} (h : c ≤ n) :
    numCoeff a n c = a.coeff (n - c) := by
  simp [numCoeff, h]

@[simp, grind =]
theorem numCoeff_of_gt (a : R[X]) {n c : ℕ} (h : n < c) :
    numCoeff a n c = 0 := by
  simp [numCoeff, Nat.not_le_of_gt h]

/-- Evaluation of `numCoeff` at offset $0$ gives the degree-$n$ coefficient $a_n$. -/
@[grind =]
theorem numCoeff_zero (a : R[X]) (n : ℕ) :
    numCoeff a n 0 = a.coeff n := by
  simp [numCoeff]

/-- The guarded denominator coefficient $b_{(n-k)-d}$ of a polynomial $b \in R[X]$ relative to
denominator degree $n - k$, returning $0$ when $d > n - k$ in accordance with the standing
convention $b_i = 0$ for $i < 0$ (`main.tex`, lines 102, 165, 522, 557). -/
def denCoeff (b : R[X]) (n k d : ℕ) : R :=
  if d ≤ n - k then b.coeff (n - k - d) else 0

theorem denCoeff_def (b : R[X]) (n k d : ℕ) :
    denCoeff b n k d = if d ≤ n - k then b.coeff (n - k - d) else 0 := by rfl

@[simp, grind =]
theorem denCoeff_of_le (b : R[X]) {n k d : ℕ} (h : d ≤ n - k) :
    denCoeff b n k d = b.coeff (n - k - d) := by
  simp [denCoeff, h]

@[simp, grind =]
theorem denCoeff_of_gt (b : R[X]) {n k d : ℕ} (h : n - k < d) :
    denCoeff b n k d = 0 := by
  simp [denCoeff, Nat.not_le_of_gt h]

/-- Evaluation of `denCoeff` at offset $0$ gives the degree-$(n - k)$ coefficient $b_{n-k}$. -/
@[grind =]
theorem denCoeff_zero (b : R[X]) (n k : ℕ) :
    denCoeff b n k 0 = b.coeff (n - k) := by
  simp [denCoeff]

end CoeffLookup

/-! ### 2. The $(\alpha + 1) \times (\alpha + 1)$ upper-Hessenberg asymptote matrix -/

section AsymptoteMatrix

variable {R : Type*} [Semiring R]

/-- The $(\alpha + 1) \times (\alpha + 1)$ upper-Hessenberg matrix from Equations (10), (20), and
(25) of `main.tex`:
* row $0$ has entries $a_n, a_{n-1}, \dots, a_{n-\alpha}$ (`numCoeff a n j`),
* row $i \ge 1$ has entries $b_{(n-k) - (j + 1 - i)}$ (`denCoeff b n k (j + 1 - i)`) on and above
  the subdiagonal ($i \le j + 1$), and $0$ strictly below the subdiagonal ($i > j + 1$). -/
def asymptoteMatrix (a b : R[X]) (n k α : ℕ) : Matrix (Fin (α + 1)) (Fin (α + 1)) R :=
  Matrix.of fun i j : Fin (α + 1) ↦
    if (i : ℕ) = 0 then numCoeff a n (j : ℕ)
    else if (i : ℕ) ≤ (j : ℕ) + 1 then denCoeff b n k ((j : ℕ) + 1 - (i : ℕ))
    else 0

theorem asymptoteMatrix_def (a b : R[X]) (n k α : ℕ) :
    asymptoteMatrix a b n k α =
      Matrix.of fun i j : Fin (α + 1) ↦
        if (i : ℕ) = 0 then numCoeff a n (j : ℕ)
        else if (i : ℕ) ≤ (j : ℕ) + 1 then denCoeff b n k ((j : ℕ) + 1 - (i : ℕ))
        else 0 := by rfl

@[simp, grind =]
theorem asymptoteMatrix_apply (a b : R[X]) (n k α : ℕ) (i j : Fin (α + 1)) :
    asymptoteMatrix a b n k α i j =
      if (i : ℕ) = 0 then numCoeff a n (j : ℕ)
      else if (i : ℕ) ≤ (j : ℕ) + 1 then denCoeff b n k ((j : ℕ) + 1 - (i : ℕ))
      else 0 := by rfl

/-- Evaluation of the top row ($i = 0$) of `asymptoteMatrix`. -/
theorem asymptoteMatrix_zero_row (a b : R[X]) (n k α : ℕ) (j : Fin (α + 1)) :
    asymptoteMatrix a b n k α 0 j = numCoeff a n (j : ℕ) := by
  simp [asymptoteMatrix_apply]

/-- Evaluation of successor rows ($i + 1 \ge 1$) of `asymptoteMatrix`. -/
theorem asymptoteMatrix_succ_row (a b : R[X]) (n k α : ℕ) (i : Fin α) (j : Fin (α + 1)) :
    asymptoteMatrix a b n k α i.succ j =
      if (i : ℕ) ≤ (j : ℕ) then denCoeff b n k ((j : ℕ) - (i : ℕ)) else 0 := by
  rw [asymptoteMatrix_apply]
  simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_le_add_iff_right,
    Nat.add_sub_add_right]

/-- Every `asymptoteMatrix a b n k α` is upper Hessenberg. -/
@[simp]
theorem isUpperHessenberg_asymptoteMatrix (a b : R[X]) (n k α : ℕ) :
    (asymptoteMatrix a b n k α).IsUpperHessenberg := by
  rw [Matrix.isUpperHessenberg_fin_iff]
  intro i j hij
  rw [asymptoteMatrix_apply]
  split_ifs <;> first | rfl | omega

/-- Leading principal submatrix stability of `asymptoteMatrix`. -/
@[simp, grind =]
theorem submatrix_castLE_asymptoteMatrix (a b : R[X]) (n k : ℕ) {α β : ℕ}
    (h : α + 1 ≤ β + 1) :
    (asymptoteMatrix a b n k β).submatrix (Fin.castLE h) (Fin.castLE h) =
      asymptoteMatrix a b n k α := by
  ext i j
  simp [asymptoteMatrix_apply]

/-- Column upper-triangular parameter function for representing `asymptoteMatrix` as a
`Matrix.hessenbergColMatrix`. -/
def hessenbergUpperParam (a b : R[X]) (n k c r : ℕ) : R :=
  if r = 0 then numCoeff a n c else denCoeff b n k (c + 1 - r)

theorem hessenbergUpperParam_def (a b : R[X]) (n k c r : ℕ) :
    hessenbergUpperParam a b n k c r =
      if r = 0 then numCoeff a n c else denCoeff b n k (c + 1 - r) := by rfl

@[simp, grind =]
theorem hessenbergUpperParam_zero (a b : R[X]) (n k c : ℕ) :
    hessenbergUpperParam a b n k c 0 = numCoeff a n c := by rfl

@[simp, grind =]
theorem hessenbergUpperParam_succ (a b : R[X]) (n k c r : ℕ) :
    hessenbergUpperParam a b n k c (r + 1) = denCoeff b n k (c - r) := by
  simp [hessenbergUpperParam]

/-- The $(m + 1) \times (m + 1)$ intermediate matrix from Section 3.2 (`main.tex`, lines 375, 403,
441, 479) obtained after $j - m$ bottom-row expansions of `asymptoteMatrix a b n k j`: its first
$m$ columns match columns $0, \dots, m - 1$ of `asymptoteMatrix`, and its last column (index $m$)
is column $j$ of `asymptoteMatrix` truncated to rows $0, \dots, m$. -/
def bottomExpansionMatrix (a b : R[X]) (n k j m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun r c : Fin (m + 1) ↦
    let col : ℕ := if (c : ℕ) < m then (c : ℕ) else j
    if (r : ℕ) = 0 then numCoeff a n col
    else if (r : ℕ) ≤ col + 1 then denCoeff b n k (col + 1 - (r : ℕ))
    else 0

theorem bottomExpansionMatrix_def (a b : R[X]) (n k j m : ℕ) :
    bottomExpansionMatrix a b n k j m =
      Matrix.of fun r c : Fin (m + 1) ↦
        let col : ℕ := if (c : ℕ) < m then (c : ℕ) else j
        if (r : ℕ) = 0 then numCoeff a n col
        else if (r : ℕ) ≤ col + 1 then denCoeff b n k (col + 1 - (r : ℕ))
        else 0 := by rfl

@[simp, grind =]
theorem bottomExpansionMatrix_apply (a b : R[X]) (n k j m : ℕ) (r c : Fin (m + 1)) :
    bottomExpansionMatrix a b n k j m r c =
      let col : ℕ := if (c : ℕ) < m then (c : ℕ) else j
      if (r : ℕ) = 0 then numCoeff a n col
      else if (r : ℕ) ≤ col + 1 then denCoeff b n k (col + 1 - (r : ℕ))
      else 0 := by rfl

/-- At $m = j$, `bottomExpansionMatrix a b n k j j` is `asymptoteMatrix a b n k j`. -/
@[simp, grind =]
theorem bottomExpansionMatrix_self (a b : R[X]) (n k j : ℕ) :
    bottomExpansionMatrix a b n k j j = asymptoteMatrix a b n k j := by
  ext r c
  rw [bottomExpansionMatrix_apply, asymptoteMatrix_apply]
  have hcol : (if (c : ℕ) < j then (c : ℕ) else j) = (c : ℕ) := by
    split_ifs with h
    · rfl
    · omega
  simp [hcol]

end AsymptoteMatrix

/-- Identification of `asymptoteMatrix a b n k α` with `Matrix.hessenbergColMatrix` from
`PaperLib.LinearAlgebra.Determinant.UpperHessenberg`. -/
theorem asymptoteMatrix_eq_hessenbergColMatrix {R : Type*} [Ring R]
    (a b : R[X]) (n k α : ℕ) :
    asymptoteMatrix a b n k α =
      Matrix.hessenbergColMatrix (hessenbergUpperParam a b n k)
        (fun _ ↦ -b.coeff (n - k)) (α + 1) := by
  ext i j
  rw [asymptoteMatrix_apply, Matrix.hessenbergColMatrix_apply, hessenbergUpperParam_def]
  by_cases hi0 : (i : ℕ) = 0
  · simp [hi0]
  · simp only [hi0, ↓reduceIte]
    by_cases hij : (i : ℕ) ≤ (j : ℕ)
    · have hij1 : (i : ℕ) ≤ (j : ℕ) + 1 := by omega
      simp [hij, hij1]
    · by_cases hij1 : (i : ℕ) = (j : ℕ) + 1
      · simp [hij1]
      · have hnotle : ¬((i : ℕ) ≤ (j : ℕ) + 1) := by omega
        simp [hij, hij1, hnotle]

/-! ### 3. Signed determinants $\theta_\alpha'$, coefficients $\theta_\alpha$, and asymptote
polynomials -/

section ThetaAndPoly

/-- The signed determinant $\theta_\alpha' = (-1)^\alpha \det(M_\alpha)$ from Equation (20) of
`main.tex` (line 251). -/
def thetaPrime {R : Type*} [CommRing R] (a b : R[X]) (n k α : ℕ) : R :=
  (-1 : R) ^ α * (asymptoteMatrix a b n k α).det

theorem thetaPrime_def {R : Type*} [CommRing R] (a b : R[X]) (n k α : ℕ) :
    thetaPrime a b n k α = (-1 : R) ^ α * (asymptoteMatrix a b n k α).det := by rfl

/-- The asymptote coefficient $\theta_\alpha = \theta_\alpha' / b_{n-k}^{\alpha+1}$ from
Equation (10) of `main.tex` (lines 156--164). -/
noncomputable def theta {K : Type*} [Field K] (a b : K[X]) (n k α : ℕ) : K :=
  thetaPrime a b n k α / b.coeff (n - k) ^ (α + 1)

theorem theta_def {K : Type*} [Field K] (a b : K[X]) (n k α : ℕ) :
    theta a b n k α = thetaPrime a b n k α / b.coeff (n - k) ^ (α + 1) := by rfl

/-- The degree-$k$ determinantal asymptote polynomial
$g(x) = \sum_{\alpha=0}^k \theta_\alpha x^{k-\alpha}$ from Equations (2) and (10) of `main.tex`
(lines 77--100 and 115). -/
noncomputable def asymptotePoly {K : Type*} [Field K] (a b : K[X]) (n k : ℕ) : K[X] :=
  ∑ α ∈ Finset.range (k + 1), Polynomial.monomial (k - α) (theta a b n k α)

theorem asymptotePoly_def {K : Type*} [Field K] (a b : K[X]) (n k : ℕ) :
    asymptotePoly a b n k =
      ∑ α ∈ Finset.range (k + 1), Polynomial.monomial (k - α) (theta a b n k α) := by rfl

@[simp, grind =]
theorem eval_asymptotePoly {K : Type*} [Field K] (a b : K[X]) (n k : ℕ) (x : K) :
    (asymptotePoly a b n k).eval x =
      ∑ α ∈ Finset.range (k + 1), theta a b n k α * x ^ (k - α) := by
  rw [asymptotePoly_def, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Polynomial.eval_monomial]

@[simp, grind =]
theorem coeff_asymptotePoly_of_le {K : Type*} [Field K] (a b : K[X]) (n : ℕ) {k m : ℕ}
    (hm : m ≤ k) :
    (asymptotePoly a b n k).coeff m = theta a b n k (k - m) := by
  rw [asymptotePoly_def, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single (k - m)]
  · rw [Polynomial.coeff_monomial]
    have hkm : k - (k - m) = m := by omega
    simp [hkm]
  · intro α hα hne
    have hαk : α ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hα)
    rw [Polynomial.coeff_monomial]
    have hne' : k - α ≠ m := by omega
    simp [hne']
  · intro hnotmem
    exact absurd (Finset.mem_range.mpr (by omega)) hnotmem

@[simp, grind =]
theorem coeff_asymptotePoly_of_gt {K : Type*} [Field K] (a b : K[X]) (n : ℕ) {k m : ℕ}
    (hm : k < m) :
    (asymptotePoly a b n k).coeff m = 0 := by
  rw [asymptotePoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  rw [Polynomial.coeff_monomial]
  have hne : k - α ≠ m := by omega
  simp [hne]

/-- The degree of `asymptotePoly a b n k` is at most $k$. -/
theorem natDegree_asymptotePoly_le {K : Type*} [Field K] (a b : K[X]) (n k : ℕ) :
    (asymptotePoly a b n k).natDegree ≤ k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  exact coeff_asymptotePoly_of_gt a b n hm

/-- Evaluation of the rational polynomial function $f(x) = a(x) / b(x)$ over $\mathbb{R}$
(Equation (1), `main.tex`, line 111). -/
noncomputable def rationalFun (a b : ℝ[X]) (x : ℝ) : ℝ :=
  a.eval x / b.eval x

theorem rationalFun_def (a b : ℝ[X]) (x : ℝ) :
    rationalFun a b x = a.eval x / b.eval x := by rfl

@[simp, grind =]
theorem rationalFun_apply (a b : ℝ[X]) (x : ℝ) :
    rationalFun a b x = a.eval x / b.eval x := by rfl

/-- The asymptotic relation $\lim_{x \to \infty} (f(x) - g(x)) = 0$ defining an asymptote $g$ of
$f$ as $x \to \infty$ (Equation (3), `main.tex`, line 120). -/
def IsAsymptote (f g : ℝ → ℝ) : Prop :=
  Tendsto (fun x : ℝ ↦ f x - g x) atTop (nhds 0)

theorem isAsymptote_def (f g : ℝ → ℝ) :
    IsAsymptote f g ↔ Tendsto (fun x : ℝ ↦ f x - g x) atTop (nhds 0) := by rfl

@[simp, grind =]
theorem isAsymptote_iff (f g : ℝ → ℝ) :
    IsAsymptote f g ↔ Tendsto (fun x : ℝ ↦ f x - g x) atTop (nhds 0) := by rfl

end ThetaAndPoly

end Papers.arxiv_2104_06185
