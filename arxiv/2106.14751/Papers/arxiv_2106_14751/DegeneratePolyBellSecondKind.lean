module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dae San Kim, Dmitry V. Dolgy,
Hye-Kyung Kim, Hyunseok Lee, and Taekyun Kim, "A New Approach to Bell and poly-Bell
Numbers and Polynomials", arXiv:2106.14751 (v1), https://arxiv.org/abs/2106.14751v1.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2106_14751.DegenerateBellSecondKind
public import Papers.arxiv_2106_14751.PolyBellSecondKind

/-!
# Degenerate Poly-Bell Numbers and Polynomials of the Second Kind

Formalization of Section 5 of Kim, Dolgy, Kim, Lee, and Kim (`arXiv:2106.14751v1`), introducing
the degenerate poly-Bell polynomials $\mathrm{bel}_{n, \lambda}^{(k)}(x)$ and numbers
$\mathrm{bel}_{n, \lambda}^{(k)}$ of the second kind via the exponential generating series
$\mathrm{Li}_{k, \lambda}(-x \log_\lambda(1 - t))$, proving their explicit degenerate Stirling
expansions of the first kind, establishing their $k = 1$ reduction to the degenerate Bell
polynomials of the second kind, deriving the degenerate Stirling-convolution monomial inversion
identities, establishing classical $\lambda \to 0$ limit bridges, and recording an explicit
joint intended-domain witness across all sections.

## Main declarations

- `Polynomial.degPolyBellSecond`, `Polynomial.degPolyBellSecond_zero_left`,
  `degPolyBellSecondNumber`, `degPolyBellSecondNumber_zero_left`,
  `Polynomial.eval_degPolyBellSecond_one`: degenerate poly-Bell polynomials
  $\mathrm{bel}_{n, \lambda}^{(k)}(X)$ and numbers $\mathrm{bel}_{n, \lambda}^{(k)}$ of the
  second kind defined directly from $\mathrm{Li}_{k, \lambda}(-X \log_\lambda(1 - t))$ (and
  specializing at $\lambda = 0$ to $\mathrm{bel}_n^{(k)}(X)$ and $\mathrm{bel}_n^{(k)}$).
- `PowerSeries.degPolylogSeries_subst_neg_X_mul_degLogOneAdd_neg`,
  `PowerSeries.degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg`,
  `PowerSeries.degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg_real`,
  `PowerSeries.degPolylogSeries_subst_neg_degLogOneAdd_neg`: formal exponential generating series
  identities for $\mathrm{Li}_{k, \lambda}(-x \log_\lambda(1 - X))$ over $\mathbb{R}[X]$,
  arbitrary commutative $\mathbb{Q}$- and $\mathbb{R}$-algebras, and $\mathbb{R}$, together with
  the $x = 1$ number specialization.
- `Polynomial.neg_one_pow_smul_degPolyBellSecond`, `neg_one_pow_mul_eval_degPolyBellSecond`,
  `neg_one_pow_mul_degPolyBellSecondNumber`, `Polynomial.eval_degPolyBellSecond`,
  `Polynomial.aeval_degPolyBellSecond`, `Polynomial.coeff_degPolyBellSecond`: explicit degenerate
  Stirling expansions of the first kind for $\mathrm{bel}_{n, \lambda}^{(k)}(x)$ and
  $\mathrm{bel}_{n, \lambda}^{(k)}$ when $\lambda \neq 0$.
- `Polynomial.neg_one_pow_smul_degPolyBellSecond_one_left`,
  `Polynomial.eval_degPolyBellSecond_one_left`, `degPolyBellSecondNumber_one_left`,
  `PowerSeries.degPolylogSeries_one_subst_neg_C_mul_degLogOneAdd_neg`,
  `PowerSeries.neg_degLogOneAdd_subst_C_mul_degLogOneAdd_neg`: $k = 1$ reduction to the
  degenerate Bell polynomials of the second kind and its generating series
  $-\log_\lambda(1 + x \log_\lambda(1 - X))$.
- `PowerSeries.degPolylogSeries_rescale_eq_mk_sum_degPolyBellSecond_aeval`,
  `PowerSeries.degPolylogSeries_rescale_eq_mk_sum_degPolyBellSecond`,
  `PowerSeries.degPolylogSeries_rescale`,
  `pow_mul_degenerateDescFactorial_div_zpow_mul_pow_eq_sum_eval_degPolyBellSecond`,
  `Polynomial.neg_pow_mul_degenerateDescFactorial_div_zpow_smul_X_pow_eq_sum_degPolyBellSecond`,
  `neg_pow_mul_degenerateDescFactorial_div_zpow_eq_sum_degPolyBellSecondNumber`: degenerate
  polylogarithm Stirling-convolution generating series and monomial inversion identities for
  $\lambda \neq 0$.
- `Polynomial.tendsto_eval_degBellSecond_zero`, `tendsto_degBellSecondNumber_zero`,
  `Polynomial.tendsto_eval_degPolyBellSecond_zero`, `tendsto_degPolyBellSecondNumber_zero`:
  classical $\lambda \to 0$ limits along `𝓝[≠] 0`.
- `exists_polyBell_section5_witness`: concrete non-trivial intended-domain witness jointly
  instantiating the section identities at $\lambda = 3$, $k = 2$, $n = 2$, $x = 2$.

## Source correspondence

Source file: `main.tex` (Section 5, lines 379--425):

- Eq. (40): `Polynomial.degPolyBellSecond`, `Polynomial.degPolyBellSecond_def`,
  `Polynomial.degPolyBellSecond_zero_left`, `degPolyBellSecondNumber`,
  `degPolyBellSecondNumber_def`, `degPolyBellSecondNumber_zero_left`,
  `Polynomial.degPolyBellSecond_zero`, `degPolyBellSecondNumber_zero`,
  `Polynomial.degPolyBellSecond_one_right`, `degPolyBellSecondNumber_one_right`,
  `Polynomial.eval_degPolyBellSecond_one`,
  `PowerSeries.degPolylogSeries_subst_neg_X_mul_degLogOneAdd_neg`,
  `PowerSeries.degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg`,
  `PowerSeries.degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg_real`,
  `PowerSeries.degPolylogSeries_subst_neg_degLogOneAdd_neg`.
- Eq. (41) and Theorem 10 (`lines 385--398`, noting the prose reference to Eq. (13) in
  `main.tex:385` stands for Eq. (12)): `Polynomial.neg_one_pow_smul_degPolyBellSecond`,
  `neg_one_pow_mul_eval_degPolyBellSecond`, `neg_one_pow_mul_degPolyBellSecondNumber`,
  `Polynomial.eval_degPolyBellSecond`, `Polynomial.aeval_degPolyBellSecond`,
  `Polynomial.coeff_degPolyBellSecond`.
- $k = 1$ reduction (`lines 399--406`): `Polynomial.neg_one_pow_smul_degPolyBellSecond_one_left`,
  `Polynomial.eval_degPolyBellSecond_one_left`, `degPolyBellSecondNumber_one_left`,
  `PowerSeries.degPolylogSeries_one_subst_neg_C_mul_degLogOneAdd_neg`,
  `PowerSeries.neg_degLogOneAdd_subst_C_mul_degLogOneAdd_neg`.
- Eq. (42) (`lines 407--413`, for $\lambda \neq 0$):
  `PowerSeries.degPolylogSeries_rescale_eq_mk_sum_degPolyBellSecond_aeval`,
  `PowerSeries.degPolylogSeries_rescale_eq_mk_sum_degPolyBellSecond`.
- Eq. (43) (`lines 414--417`, for $\lambda \neq 0$): `PowerSeries.degPolylogSeries_rescale`.
- Theorem 11 (`lines 418--424`, for $\lambda \neq 0$):
  `pow_mul_degenerateDescFactorial_div_zpow_mul_pow_eq_sum_eval_degPolyBellSecond`,
  `Polynomial.neg_pow_mul_degenerateDescFactorial_div_zpow_smul_X_pow_eq_sum_degPolyBellSecond`,
  `neg_pow_mul_degenerateDescFactorial_div_zpow_eq_sum_degPolyBellSecondNumber`.
- Classical limits and joint intended-domain witness:
  `Polynomial.tendsto_eval_degBellSecond_zero`, `tendsto_degBellSecondNumber_zero`,
  `Polynomial.tendsto_eval_degPolyBellSecond_zero`, `tendsto_degPolyBellSecondNumber_zero`,
  `exists_polyBell_section5_witness`.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped Topology Polynomial PowerSeries

namespace Papers.arxiv_2106_14751

/-! ### Private formal power series helpers -/

namespace PowerSeries
open _root_.PowerSeries

private lemma subst_one_eq {R : Type*} [CommRing R] {g : R⟦X⟧} (hg : HasSubst g) :
    (1 : R⟦X⟧).subst g = 1 := by
  rw [← coe_substAlgHom hg]
  exact map_one _

private lemma subst_neg_eq {R : Type*} [CommRing R] {f g : R⟦X⟧} (hg : HasSubst g) :
    (-f).subst g = -(f.subst g) := by
  rw [← coe_substAlgHom hg]
  exact map_neg _ f

private lemma map_subst_of_constantCoeff_zero {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (F G : R⟦X⟧) (hG : constantCoeff G = 0) :
    map f (F.subst G) = (map f F).subst (map f G) := by
  have hG' : constantCoeff (map f G) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hG,
      map_zero]
  ext n
  rw [coeff_map, coeff_subst_eq_sum_range F hG n, coeff_subst_eq_sum_range _ hG' n, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_eq_mul, smul_eq_mul, map_mul, coeff_map, ← map_pow, coeff_map]

private lemma degLogOneAdd_subst_neg_X_eq_rescale
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (lam : ℝ) :
    (degLogOneAdd A lam).subst (-X : A⟦X⟧) = rescale (-1 : A) (degLogOneAdd A lam) := by
  rw [(by simp : (-X : A⟦X⟧) = (-1 : A) • X), ← rescale_eq_subst]

private lemma constantCoeff_degLogOneAdd_subst_neg_X
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (lam : ℝ) :
    constantCoeff ((degLogOneAdd A lam).subst (-X : A⟦X⟧)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, degLogOneAdd_subst_neg_X_eq_rescale, coeff_rescale,
    pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_degLogOneAdd]

private lemma constantCoeff_neg_C_mul_degLogOneAdd_neg
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (lam : ℝ) (x : A) :
    constantCoeff (-C x * (degLogOneAdd A lam).subst (-X : A⟦X⟧)) = 0 := by
  rw [map_mul, constantCoeff_degLogOneAdd_subst_neg_X, mul_zero]

private lemma hasSubst_neg_C_mul_degLogOneAdd_neg
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (lam : ℝ) (x : A) :
    HasSubst (-C x * (degLogOneAdd A lam).subst (-X : A⟦X⟧)) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_neg_C_mul_degLogOneAdd_neg lam x)

private lemma coeff_degLogOneAdd_subst_neg_X_pow
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (lam : ℝ) (l n : ℕ) :
    coeff n (((degLogOneAdd A lam).subst (-X : A⟦X⟧)) ^ l) =
      (-1 : A) ^ n * coeff n ((degLogOneAdd A lam) ^ l) := by
  rw [degLogOneAdd_subst_neg_X_eq_rescale, ← map_pow, coeff_rescale]

private lemma neg_one_pow_mul_neg_one_pow {R : Type*} [CommRing R] {l n : ℕ} (hln : l ≤ n) :
    (-1 : R) ^ l * (-1 : R) ^ n = (-1 : R) ^ (n - l) := by
  rw [← pow_add, show l + n = 2 * l + (n - l) by omega, pow_add, pow_mul]
  norm_num

end PowerSeries

/-! ### Degenerate poly-Bell polynomials and numbers of the second kind -/

namespace Polynomial
open _root_.Polynomial

/-- The $n$-th degenerate poly-Bell polynomial of the second kind
$\mathrm{bel}_{n, \lambda}^{(k)}(X) \in \mathbb{R}[X]$ for parameter $\lambda \in \mathbb{R}$ and
integer index $k \in \mathbb{Z}$, defined as the $n$-th exponential generating coefficient
$n!\, [t^n]\, \mathrm{Li}_{k, \lambda}(-X \log_\lambda(1 - t))$ (with $\mathrm{bel}_{n, 0}^{(k)}(X)
= \mathrm{bel}_n^{(k)}(X)$). -/
noncomputable def degPolyBellSecond (lam : ℝ) (k : ℤ) (n : ℕ) : ℝ[X] :=
  (n.factorial : ℝ) • PowerSeries.coeff n
    ((PowerSeries.degPolylogSeries ℝ[X] lam k).subst
      (-PowerSeries.C X * (PowerSeries.degLogOneAdd ℝ[X] lam).subst (-PowerSeries.X)))

/-- Unfolding identity for `Polynomial.degPolyBellSecond`. -/
theorem degPolyBellSecond_def (lam : ℝ) (k : ℤ) (n : ℕ) :
    degPolyBellSecond lam k n =
      (n.factorial : ℝ) • PowerSeries.coeff n
        ((PowerSeries.degPolylogSeries ℝ[X] lam k).subst
          (-PowerSeries.C X * (PowerSeries.degLogOneAdd ℝ[X] lam).subst (-PowerSeries.X))) :=
  rfl

@[simp, grind =] theorem degPolyBellSecond_zero_left (k : ℤ) (n : ℕ) :
    degPolyBellSecond 0 k n = polyBellSecond k n := by
  rw [degPolyBellSecond_def, polyBellSecond_def, PowerSeries.degPolylogSeries_zero_left,
    PowerSeries.degLogOneAdd_zero_left_eq_log]

end Polynomial

/-- The $n$-th degenerate poly-Bell number of the second kind
$\mathrm{bel}_{n, \lambda}^{(k)} = \mathrm{bel}_{n, \lambda}^{(k)}(1)$ for parameter
$\lambda \in \mathbb{R}$ and integer index $k \in \mathbb{Z}$. -/
noncomputable def degPolyBellSecondNumber (lam : ℝ) (k : ℤ) (n : ℕ) : ℝ :=
  (Polynomial.degPolyBellSecond lam k n).eval 1

/-- Unfolding identity for `degPolyBellSecondNumber`. -/
theorem degPolyBellSecondNumber_def (lam : ℝ) (k : ℤ) (n : ℕ) :
    degPolyBellSecondNumber lam k n = (Polynomial.degPolyBellSecond lam k n).eval 1 :=
  rfl

@[simp, grind =] theorem degPolyBellSecondNumber_zero_left (k : ℤ) (n : ℕ) :
    degPolyBellSecondNumber 0 k n = polyBellSecondNumber k n := by
  rw [degPolyBellSecondNumber_def, polyBellSecondNumber_def, Polynomial.degPolyBellSecond_zero_left]

namespace Polynomial
open _root_.Polynomial

/-- Zero-degree evaluation $\mathrm{bel}_{0, \lambda}^{(k)}(X) = 0$ for all
$\lambda \in \mathbb{R}$ and $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem degPolyBellSecond_zero (lam : ℝ) (k : ℤ) :
    degPolyBellSecond lam k 0 = 0 := by
  have hG0 : PowerSeries.constantCoeff
      (-PowerSeries.C (X : ℝ[X]) * (PowerSeries.degLogOneAdd ℝ[X] lam).subst (-PowerSeries.X)) =
        0 :=
    PowerSeries.constantCoeff_neg_C_mul_degLogOneAdd_neg lam X
  rw [degPolyBellSecond_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hG0,
    PowerSeries.constantCoeff_degPolylogSeries, map_zero, smul_zero]

/-- Degree-one evaluation $\mathrm{bel}_{1, \lambda}^{(k)}(X) = X$ for all
$\lambda \in \mathbb{R}$ and $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem degPolyBellSecond_one_right (lam : ℝ) (k : ℤ) :
    degPolyBellSecond lam k 1 = X := by
  have hG0 : PowerSeries.constantCoeff
      (-PowerSeries.C (X : ℝ[X]) * (PowerSeries.degLogOneAdd ℝ[X] lam).subst (-PowerSeries.X)) =
        0 :=
    PowerSeries.constantCoeff_neg_C_mul_degLogOneAdd_neg lam X
  rw [degPolyBellSecond_def, Nat.factorial_one, Nat.cast_one, one_smul,
    PowerSeries.coeff_subst_eq_sum_Icc _ _ hG0 le_rfl, Finset.Icc_self, Finset.sum_singleton,
    pow_one, PowerSeries.coeff_degPolylogSeries_one, one_mul,
    PowerSeries.degLogOneAdd_subst_neg_X_eq_rescale, neg_mul, map_neg,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_one,
    PowerSeries.coeff_degLogOneAdd_one]
  simp

/-- Evaluating `Polynomial.degPolyBellSecond lam k n` at $1$ yields
`degPolyBellSecondNumber lam k n`. -/
@[simp, grind =] theorem eval_degPolyBellSecond_one (lam : ℝ) (k : ℤ) (n : ℕ) :
    (degPolyBellSecond lam k n).eval 1 = degPolyBellSecondNumber lam k n :=
  rfl

end Polynomial

/-- Zero-index evaluation $\mathrm{bel}_{0, \lambda}^{(k)} = 0$ for all $\lambda \in \mathbb{R}$
and $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem degPolyBellSecondNumber_zero (lam : ℝ) (k : ℤ) :
    degPolyBellSecondNumber lam k 0 = 0 := by
  simp [degPolyBellSecondNumber_def]

/-- First-index evaluation $\mathrm{bel}_{1, \lambda}^{(k)} = 1$ for all $\lambda \in \mathbb{R}$
and $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem degPolyBellSecondNumber_one_right (lam : ℝ) (k : ℤ) :
    degPolyBellSecondNumber lam k 1 = 1 := by
  simp [degPolyBellSecondNumber_def]

namespace PowerSeries
open _root_.PowerSeries

/-- Universal polynomial exponential generating series
$\mathrm{Li}_{k, \lambda}(-X \log_\lambda(1 - T)) =
\sum_{n=0}^{\infty} \mathrm{bel}_{n, \lambda}^{(k)}(X) \frac{T^n}{n!}$ in
$\mathbb{R}[X]\llbracket X \rrbracket$. -/
theorem degPolylogSeries_subst_neg_X_mul_degLogOneAdd_neg (lam : ℝ) (k : ℤ) :
    (degPolylogSeries ℝ[X] lam k).subst
      (-C Polynomial.X * (degLogOneAdd ℝ[X] lam).subst (-X)) =
      mk fun n ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • Polynomial.degPolyBellSecond lam k n := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_mk, Polynomial.degPolyBellSecond_def, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Exponential generating series
$\mathrm{Li}_{k, \lambda}(-x \log_\lambda(1 - X)) =
\sum_{n=0}^{\infty} \mathrm{bel}_{n, \lambda}^{(k)}(x) \frac{X^n}{n!}$ in
$A\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$- and $\mathbb{R}$-algebra $A$. -/
theorem degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (lam : ℝ) (k : ℤ) (x : A) :
    (degPolylogSeries A lam k).subst (-C x * (degLogOneAdd A lam).subst (-X)) =
      mk fun n ↦ ((n.factorial : ℝ)⁻¹ : ℝ) •
        Polynomial.aeval x (Polynomial.degPolyBellSecond lam k n) := by
  let f : ℝ[X] →ₐ[ℝ] A := Polynomial.aeval x
  have hnegX : constantCoeff (-X : ℝ[X]⟦X⟧) = 0 := by simp
  have hG0 : constantCoeff
      (-C (Polynomial.X : ℝ[X]) * (degLogOneAdd ℝ[X] lam).subst (-X)) = 0 :=
    constantCoeff_neg_C_mul_degLogOneAdd_neg lam Polynomial.X
  have hmap := congrArg (map (f : ℝ[X] →+* A))
    (degPolylogSeries_subst_neg_X_mul_degLogOneAdd_neg lam k)
  rw [map_subst_of_constantCoeff_zero (f : ℝ[X] →+* A) _ _ hG0, map_degPolylogSeries f lam k,
    map_mul, map_neg, map_C, map_subst_of_constantCoeff_zero (f : ℝ[X] →+* A) _ _ hnegX,
    map_degLogOneAdd f lam, map_neg, map_X] at hmap
  have hfX : (f : ℝ[X] →+* A) Polynomial.X = x := by simp [f]
  rw [hfX] at hmap
  refine hmap.trans (ext fun n ↦ ?_)
  rw [coeff_map, coeff_mk, coeff_mk]
  exact map_smul f ((n.factorial : ℝ)⁻¹ : ℝ) (Polynomial.degPolyBellSecond lam k n)

/-- Real exponential generating series
$\mathrm{Li}_{k, \lambda}(-x \log_\lambda(1 - X)) =
\sum_{n=0}^{\infty} \mathrm{bel}_{n, \lambda}^{(k)}(x) \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg_real (lam : ℝ) (k : ℤ) (x : ℝ) :
    (degPolylogSeries ℝ lam k).subst (-C x * (degLogOneAdd ℝ lam).subst (-X)) =
      mk fun n ↦ (Polynomial.degPolyBellSecond lam k n).eval x / (n.factorial : ℝ) := by
  refine (degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg lam k x).trans (ext fun n ↦ ?_)
  rw [coeff_mk, coeff_mk, Polynomial.coe_aeval_eq_eval, smul_eq_mul, div_eq_inv_mul]

/-- Exponential generating series
$\mathrm{Li}_{k, \lambda}(-\log_\lambda(1 - X)) =
\sum_{n=0}^{\infty} \mathrm{bel}_{n, \lambda}^{(k)} \frac{X^n}{n!}$ of the degenerate poly-Bell
numbers of the second kind in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem degPolylogSeries_subst_neg_degLogOneAdd_neg (lam : ℝ) (k : ℤ) :
    (degPolylogSeries ℝ lam k).subst (-(degLogOneAdd ℝ lam).subst (-X)) =
      mk fun n ↦ degPolyBellSecondNumber lam k n / (n.factorial : ℝ) := by
  simpa using degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg_real lam k 1

end PowerSeries

/-! ### Explicit degenerate Stirling expansions of degenerate poly-Bell polynomials -/

private lemma degPolyBellSecond_coeff_collect (lam : ℝ) (k : ℤ) {l n : ℕ} (hl : 1 ≤ l)
    (hln : l ≤ n) :
    (n.factorial : ℝ) * ((-lam) ^ (l - 1) * degenerateDescFactorial (1 / lam) 1 l /
        (((l - 1).factorial : ℝ) * ((l : ℝ) ^ k))) *
      ((-1 : ℝ) ^ l * (-1 : ℝ) ^ n *
        ((l.factorial : ℝ) * degLogStirlingFirst lam n l / (n.factorial : ℝ))) =
      (-1 : ℝ) ^ (n - 1) *
        ((1 / ((l : ℝ) ^ (k - 1))) * degenerateDescFactorial (1 / lam) 1 l *
          lam ^ (l - 1) * degLogStirlingFirst lam n l) := by
  have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hl1fac : ((l - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l - 1))
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzk : (l : ℝ) ^ k ≠ 0 := zpow_ne_zero k hl_ne
  have hzk1 : (l : ℝ) ^ (k - 1) ≠ 0 := zpow_ne_zero (k - 1) hl_ne
  have hfac_l : (l.factorial : ℝ) = (l : ℝ) * ((l - 1).factorial : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [add_comm 1 m, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
  have hpow_k : (l : ℝ) ^ k = (l : ℝ) ^ (k - 1) * (l : ℝ) := by
    rw [← zpow_add_one₀ hl_ne, sub_add_cancel]
  have hsign : (-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ l * (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - 1) := by
    rw [← pow_add, ← pow_add, show l - 1 + l + n = 2 * l + (n - 1) by omega, pow_add, pow_mul]
    norm_num
  rw [neg_eq_neg_one_mul lam, mul_pow, hfac_l, hpow_k]
  calc (n.factorial : ℝ) *
        (((-1 : ℝ) ^ (l - 1) * lam ^ (l - 1)) * degenerateDescFactorial (1 / lam) 1 l /
          (((l - 1).factorial : ℝ) * ((l : ℝ) ^ (k - 1) * (l : ℝ)))) *
        ((-1 : ℝ) ^ l * (-1 : ℝ) ^ n *
          ((l : ℝ) * ((l - 1).factorial : ℝ) * degLogStirlingFirst lam n l / (n.factorial : ℝ)))
      = ((-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ l * (-1 : ℝ) ^ n) *
          ((n.factorial : ℝ) / (n.factorial : ℝ)) *
          ((((l - 1).factorial : ℝ) * (l : ℝ)) / (((l - 1).factorial : ℝ) * (l : ℝ))) *
          ((1 / ((l : ℝ) ^ (k - 1))) * degenerateDescFactorial (1 / lam) 1 l *
            lam ^ (l - 1) * degLogStirlingFirst lam n l) := by
        field_simp [hnfac, hl1fac, hl_ne, hzk1]
    _ = (-1 : ℝ) ^ (n - 1) *
          ((1 / ((l : ℝ) ^ (k - 1))) * degenerateDescFactorial (1 / lam) 1 l *
            lam ^ (l - 1) * degLogStirlingFirst lam n l) := by
        rw [hsign, div_self hnfac, div_self (mul_ne_zero hl1fac hl_ne), mul_one, mul_one]

namespace Polynomial
open _root_.Polynomial

/-- Explicit degenerate Stirling expansion of the first kind
$(-1)^{n-1} \mathrm{bel}_{n, \lambda}^{(k)}(X) = \sum_{l=1}^{n} \frac{1}{l^{k-1}}
(1)_{l, 1/\lambda} \lambda^{l-1} S_{1, \lambda}(n, l) X^l$ in $\mathbb{R}[X]$ for
$\lambda \neq 0$, $k \in \mathbb{Z}$, and $n \ge 1$. -/
theorem neg_one_pow_smul_degPolyBellSecond {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {n : ℕ}
    (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n - 1) • degPolyBellSecond lam k n =
      ∑ l ∈ Finset.Icc 1 n,
        C ((1 / ((l : ℝ) ^ (k - 1))) * degenerateDescFactorial (1 / lam) 1 l *
          lam ^ (l - 1) * degLogStirlingFirst lam n l) * X ^ l := by
  have hG0 : PowerSeries.constantCoeff
      (-PowerSeries.C (X : ℝ[X]) * (PowerSeries.degLogOneAdd ℝ[X] lam).subst (-PowerSeries.X)) =
        0 :=
    PowerSeries.constantCoeff_neg_C_mul_degLogOneAdd_neg lam X
  have hsum_raw : degPolyBellSecond lam k n = ∑ l ∈ Finset.Icc 1 n,
      C ((-1 : ℝ) ^ (n - 1) * ((1 / ((l : ℝ) ^ (k - 1))) *
        degenerateDescFactorial (1 / lam) 1 l * lam ^ (l - 1) *
        degLogStirlingFirst lam n l)) * X ^ l := by
    rw [degPolyBellSecond_def, PowerSeries.coeff_subst_eq_sum_Icc _ _ hG0 hn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    have hlogpow :
        PowerSeries.coeff n (((PowerSeries.degLogOneAdd ℝ[X] lam).subst (-PowerSeries.X)) ^ l) =
          (-1 : ℝ[X]) ^ n * PowerSeries.coeff n ((PowerSeries.degLogOneAdd ℝ[X] lam) ^ l) :=
      PowerSeries.coeff_degLogOneAdd_subst_neg_X_pow lam l n
    rw [PowerSeries.coeff_degPolylogSeries_of_pos hlam k (Nat.lt_of_lt_of_le Nat.zero_lt_one hl1),
      mul_pow, neg_eq_neg_one_mul (PowerSeries.C (X : ℝ[X])), mul_pow, ← map_pow,
      show (-1 : ℝ[X]⟦X⟧) = PowerSeries.C (-1 : ℝ[X]) by simp, ← map_pow, ← map_mul,
      PowerSeries.coeff_C_mul, hlogpow, PowerSeries.coeff_degLogOneAdd_pow lam l n,
      show (algebraMap ℝ ℝ[X]) = C from rfl,
      show (-1 : ℝ[X]) ^ l = C ((-1 : ℝ) ^ l) by simp,
      show (-1 : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) by simp,
      Algebra.smul_def, show (algebraMap ℝ ℝ[X]) (n.factorial : ℝ) = C (n.factorial : ℝ) from rfl]
    have hcollect :
        C (n.factorial : ℝ) * (C ((-lam) ^ (l - 1) * degenerateDescFactorial (1 / lam) 1 l /
            (((l - 1).factorial : ℝ) * ((l : ℝ) ^ k))) *
          (C ((-1 : ℝ) ^ l) * X ^ l * (C ((-1 : ℝ) ^ n) *
            C ((l.factorial : ℝ) * degLogStirlingFirst lam n l / (n.factorial : ℝ))))) =
          C ((n.factorial : ℝ) * ((-lam) ^ (l - 1) * degenerateDescFactorial (1 / lam) 1 l /
              (((l - 1).factorial : ℝ) * ((l : ℝ) ^ k))) *
            ((-1 : ℝ) ^ l * (-1 : ℝ) ^ n *
              ((l.factorial : ℝ) * degLogStirlingFirst lam n l / (n.factorial : ℝ)))) *
            X ^ l := by
      simp only [map_mul]
      ring
    rw [hcollect, degPolyBellSecond_coeff_collect lam k hl1 hln]
  rw [hsum_raw, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hsign : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [Algebra.smul_def, show (algebraMap ℝ ℝ[X]) ((-1 : ℝ) ^ (n - 1)) = C ((-1 : ℝ) ^ (n - 1))
    from rfl, ← mul_assoc, ← map_mul, ← mul_assoc ((-1 : ℝ) ^ (n - 1)), hsign, one_mul]

private lemma degPolyBellSecond_eq_sum {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    degPolyBellSecond lam k n =
      ∑ l ∈ Finset.Icc 1 n,
        C ((-1 : ℝ) ^ (n - 1) * (1 / ((l : ℝ) ^ (k - 1))) *
          degenerateDescFactorial (1 / lam) 1 l * lam ^ (l - 1) *
          degLogStirlingFirst lam n l) * X ^ l := by
  have h := congrArg (fun p : ℝ[X] ↦ (-1 : ℝ) ^ (n - 1) • p)
    (neg_one_pow_smul_degPolyBellSecond hlam k hn)
  have hsign : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [smul_smul, hsign, one_smul, Finset.smul_sum] at h
  refine h.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [Algebra.smul_def, show (algebraMap ℝ ℝ[X]) ((-1 : ℝ) ^ (n - 1)) = C ((-1 : ℝ) ^ (n - 1))
    from rfl, ← mul_assoc, ← map_mul]
  congr 2
  ring

/-- Explicit evaluation formula
$\mathrm{bel}_{n, \lambda}^{(k)}(x) = \sum_{l=1}^{n} \frac{(-1)^{n-1}}{l^{k-1}}
(1)_{l, 1/\lambda} \lambda^{l-1} S_{1, \lambda}(n, l) x^l$ for $\lambda \neq 0$,
$k \in \mathbb{Z}$, $n \in \mathbb{N}$, and $x \in \mathbb{R}$. -/
@[grind =] theorem eval_degPolyBellSecond {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (n : ℕ) (x : ℝ) :
    (degPolyBellSecond lam k n).eval x =
      ∑ l ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (n - 1) * (1 / ((l : ℝ) ^ (k - 1))) *
          degenerateDescFactorial (1 / lam) 1 l * lam ^ (l - 1) *
          degLogStirlingFirst lam n l * x ^ l := by
  cases n with
  | zero => simp
  | succ m =>
    rw [degPolyBellSecond_eq_sum hlam k (Nat.le_add_left 1 m), eval_finsetSum]
    simp

/-- Algebra evaluation formula for `Polynomial.degPolyBellSecond lam k n` over any commutative
$\mathbb{R}$-algebra $A$ when $\lambda \neq 0$. -/
@[simp] theorem aeval_degPolyBellSecond {A : Type*} [CommRing A] [Algebra ℝ A]
    {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (n : ℕ) (x : A) :
    aeval x (degPolyBellSecond lam k n) =
      ∑ l ∈ Finset.Icc 1 n,
        algebraMap ℝ A ((-1 : ℝ) ^ (n - 1) * (1 / ((l : ℝ) ^ (k - 1))) *
          degenerateDescFactorial (1 / lam) 1 l * lam ^ (l - 1) *
          degLogStirlingFirst lam n l) * x ^ l := by
  cases n with
  | zero => simp
  | succ m =>
    rw [degPolyBellSecond_eq_sum hlam k (Nat.le_add_left 1 m), map_sum]
    simp

/-- Coefficient formula for `Polynomial.degPolyBellSecond lam k n` at degree $l$ for
$\lambda \neq 0$, $k \in \mathbb{Z}$, and $n, l \in \mathbb{N}$. -/
@[simp, grind =] theorem coeff_degPolyBellSecond {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (n l : ℕ) :
    (degPolyBellSecond lam k n).coeff l = if l = 0 then 0 else
      (-1 : ℝ) ^ (n - 1) * (1 / ((l : ℝ) ^ (k - 1))) *
        degenerateDescFactorial (1 / lam) 1 l * lam ^ (l - 1) *
        degLogStirlingFirst lam n l := by
  cases n with
  | zero =>
    rw [degPolyBellSecond_zero, coeff_zero]
    split_ifs with hl
    · rfl
    · rw [degLogStirlingFirst_eq_zero_of_lt lam (Nat.pos_of_ne_zero hl), mul_zero]
  | succ m =>
    rw [degPolyBellSecond_eq_sum hlam k (Nat.le_add_left 1 m), finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_Icc]
    split_ifs with hl h0
    · omega
    · rfl
    · rfl
    · rw [degLogStirlingFirst_eq_zero_of_lt lam (by omega : m + 1 < l), mul_zero]

end Polynomial

/-- Explicit degenerate Stirling expansion
$(-1)^{n-1} \mathrm{bel}_{n, \lambda}^{(k)}(x) = \sum_{l=1}^{n} \frac{1}{l^{k-1}}
(1)_{l, 1/\lambda} \lambda^{l-1} x^l S_{1, \lambda}(n, l)$ for $\lambda \neq 0$,
$k \in \mathbb{Z}$, $x \in \mathbb{R}$, and $n \ge 1$. -/
theorem neg_one_pow_mul_eval_degPolyBellSecond {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (x : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n - 1) * (Polynomial.degPolyBellSecond lam k n).eval x =
      ∑ l ∈ Finset.Icc 1 n,
        (1 / ((l : ℝ) ^ (k - 1))) * degenerateDescFactorial (1 / lam) 1 l *
          lam ^ (l - 1) * x ^ l * degLogStirlingFirst lam n l := by
  have h := congrArg (Polynomial.eval x)
    (Polynomial.neg_one_pow_smul_degPolyBellSecond hlam k hn)
  rw [Polynomial.eval_smul, Polynomial.eval_finsetSum, smul_eq_mul] at h
  refine h.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- Explicit degenerate Stirling expansion
$(-1)^{n-1} \mathrm{bel}_{n, \lambda}^{(k)} = \sum_{l=1}^{n} \frac{1}{l^{k-1}}
(1)_{l, 1/\lambda} \lambda^{l-1} S_{1, \lambda}(n, l)$ of the degenerate poly-Bell numbers of the
second kind for $\lambda \neq 0$, $k \in \mathbb{Z}$, and $n \ge 1$. -/
theorem neg_one_pow_mul_degPolyBellSecondNumber {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {n : ℕ}
    (hn : 1 ≤ n) :
    (-1 : ℝ) ^ (n - 1) * degPolyBellSecondNumber lam k n =
      ∑ l ∈ Finset.Icc 1 n,
        (1 / ((l : ℝ) ^ (k - 1))) * degenerateDescFactorial (1 / lam) 1 l *
          lam ^ (l - 1) * degLogStirlingFirst lam n l := by
  simpa using neg_one_pow_mul_eval_degPolyBellSecond hlam k 1 hn

/-! ### Specialization at index $k = 1$ to degenerate Bell polynomials -/

namespace Polynomial
open _root_.Polynomial

/-- At index $k = 1$, the degenerate poly-Bell polynomials of the second kind reduce to the
degenerate Bell polynomials of the second kind up to sign:
$(-1)^{n-1} \mathrm{bel}_{n, \lambda}^{(1)}(X) = \mathrm{bel}_{n, \lambda}(X)$ for all
$\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem neg_one_pow_smul_degPolyBellSecond_one_left (lam : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n - 1) • degPolyBellSecond lam 1 n = degBellSecond lam n := by
  by_cases hlam : lam = 0
  · subst hlam
    cases n with
    | zero => simp
    | succ m =>
      rw [degPolyBellSecond_zero_left, degBellSecond_zero_left, polyBellSecond_one_left, smul_smul]
      have hsq : (-1 : ℝ) ^ (m + 1 - 1) * (-1 : ℝ) ^ (m + 1 - 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [hsq, one_smul]
  · cases n with
    | zero => simp
    | succ m =>
      rw [neg_one_pow_smul_degPolyBellSecond hlam 1 (Nat.le_add_left 1 m),
        degBellSecond_of_ne_zero hlam]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [sub_self, zpow_zero, div_one, one_mul]
      congr 2
      ring

/-- Pointwise $k = 1$ reduction
$\mathrm{bel}_{n, \lambda}^{(1)}(x) = (-1)^{n-1} \mathrm{bel}_{n, \lambda}(x)$ for all
$\lambda \in \mathbb{R}$, $n \in \mathbb{N}$, and $x \in \mathbb{R}$. -/
theorem eval_degPolyBellSecond_one_left (lam : ℝ) (n : ℕ) (x : ℝ) :
    (degPolyBellSecond lam 1 n).eval x =
      (-1 : ℝ) ^ (n - 1) * (degBellSecond lam n).eval x := by
  have h := congrArg (eval x) (neg_one_pow_smul_degPolyBellSecond_one_left lam n)
  rw [eval_smul, smul_eq_mul] at h
  have hsq : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc (degPolyBellSecond lam 1 n).eval x
      = ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) * (degPolyBellSecond lam 1 n).eval x := by
        rw [hsq, one_mul]
    _ = (-1 : ℝ) ^ (n - 1) * ((-1 : ℝ) ^ (n - 1) * (degPolyBellSecond lam 1 n).eval x) := by
        ring
    _ = (-1 : ℝ) ^ (n - 1) * (degBellSecond lam n).eval x := by rw [h]

end Polynomial

/-- Number-level $k = 1$ reduction
$\mathrm{bel}_{n, \lambda}^{(1)} = (-1)^{n-1} \mathrm{bel}_{n, \lambda}$ for all
$\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem degPolyBellSecondNumber_one_left (lam : ℝ) (n : ℕ) :
    degPolyBellSecondNumber lam 1 n = (-1 : ℝ) ^ (n - 1) * degBellSecondNumber lam n := by
  simpa using Polynomial.eval_degPolyBellSecond_one_left lam n 1

namespace PowerSeries
open _root_.PowerSeries

/-- Formal $k = 1$ generating-series reduction
$\mathrm{Li}_{1, \lambda}(-x \log_\lambda(1 - X)) = -\log_\lambda(1 + x \log_\lambda(1 - X))$
in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem degPolylogSeries_one_subst_neg_C_mul_degLogOneAdd_neg (lam x : ℝ) :
    (degPolylogSeries ℝ lam 1).subst (-C x * (degLogOneAdd ℝ lam).subst (-X)) =
      -(degLogOneAdd ℝ lam).subst (C x * (degLogOneAdd ℝ lam).subst (-X)) := by
  have hG : HasSubst (-C x * (degLogOneAdd ℝ lam).subst (-X)) :=
    hasSubst_neg_C_mul_degLogOneAdd_neg lam x
  have hnegX : HasSubst (-X : ℝ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [degPolylogSeries_one ℝ lam, subst_neg_eq hG, subst_comp_subst_apply hnegX hG, subst_neg_eq hG,
    subst_X hG, neg_mul, neg_neg]

/-- Formal exponential generating series
$-\log_\lambda(1 + x \log_\lambda(1 - X)) =
\sum_{n=0}^{\infty} (-1)^{n-1} \mathrm{bel}_{n, \lambda}(x) \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem neg_degLogOneAdd_subst_C_mul_degLogOneAdd_neg (lam x : ℝ) :
    -(degLogOneAdd ℝ lam).subst (C x * (degLogOneAdd ℝ lam).subst (-X)) =
      mk fun n ↦ (-1 : ℝ) ^ (n - 1) * (Polynomial.degBellSecond lam n).eval x /
        (n.factorial : ℝ) := by
  rw [← degPolylogSeries_one_subst_neg_C_mul_degLogOneAdd_neg lam x,
    degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg_real]
  ext n
  rw [coeff_mk, coeff_mk, Polynomial.eval_degPolyBellSecond_one_left]

/-! ### Degenerate polylogarithm Stirling convolution and monomial inversion -/

section MonomialInversion

private lemma one_sub_degExp_subst_neg_X_eq {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : A) :
    (1 - (degExp a 1).subst (-X) : A⟦X⟧) = -((degExp a 1 - 1).subst (-X)) := by
  have hnegX : HasSubst (-X : A⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [subst_sub hnegX, subst_one_eq hnegX, neg_sub]

private lemma constantCoeff_one_sub_degExp_subst_neg_X {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : A) :
    constantCoeff (1 - (degExp a 1).subst (-X) : A⟦X⟧) = 0 := by
  have hnegX : constantCoeff (-X : A⟦X⟧) = 0 := by simp
  rw [map_sub, map_one, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hnegX,
    constantCoeff_degExp, map_one, sub_self]

private lemma hasSubst_one_sub_degExp_subst_neg_X {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : A) :
    HasSubst (1 - (degExp a 1).subst (-X) : A⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_one_sub_degExp_subst_neg_X a)

private lemma neg_degLogOneAdd_subst_neg_one_sub_degExp_neg
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] {lam : ℝ} (hlam : lam ≠ 0) :
    -(degLogOneAdd A lam).subst (-(1 - (degExp (algebraMap ℝ A lam) 1).subst (-X) : A⟦X⟧)) =
      X := by
  have hnegX : HasSubst (-X : A⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hE1 : HasSubst (degExp (algebraMap ℝ A lam) 1 - 1 : A⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  rw [one_sub_degExp_subst_neg_X_eq, neg_neg, ← subst_comp_subst_apply hE1 hnegX,
    subst_degLogOneAdd_degExp_sub_one hlam, subst_X hnegX, neg_neg]

/-- Universal algebra degenerate polylogarithm Stirling-convolution generating series
$\mathrm{Li}_{k, \lambda}(x X) = \sum_{n=1}^{\infty} \left(\sum_{l=1}^{n} (-1)^{n-l}
\mathrm{bel}_{l, \lambda}^{(k)}(x) S_{2, \lambda}(n, l)\right) \frac{X^n}{n!}$ in
$A\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$- and $\mathbb{R}$-algebra $A$ for
$\lambda \neq 0$. -/
theorem degPolylogSeries_rescale_eq_mk_sum_degPolyBellSecond_aeval
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (x : A) :
    rescale x (degPolylogSeries A lam k) =
      mk fun n ↦ if n = 0 then 0 else
        ((n.factorial : ℝ)⁻¹ : ℝ) •
          ∑ l ∈ Finset.Icc 1 n,
            (-1 : A) ^ (n - l) * Polynomial.aeval x (Polynomial.degPolyBellSecond lam k l) *
              algebraMap ℝ A (degStirlingSecond lam n l) := by
  let E : A⟦X⟧ := 1 - (degExp (algebraMap ℝ A lam) 1).subst (-X)
  have hE : HasSubst E := hasSubst_one_sub_degExp_subst_neg_X (algebraMap ℝ A lam)
  have hE0 : constantCoeff E = 0 := constantCoeff_one_sub_degExp_subst_neg_X (algebraMap ℝ A lam)
  have hG : HasSubst (-C x * (degLogOneAdd A lam).subst (-X)) :=
    hasSubst_neg_C_mul_degLogOneAdd_neg lam x
  have hnegX : HasSubst (-X : A⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hcomp :
      PowerSeries.subst E
          ((degPolylogSeries A lam k).subst (-C x * (degLogOneAdd A lam).subst (-X))) =
        rescale x (degPolylogSeries A lam k) := by
    rw [subst_comp_subst_apply hG hE, subst_mul hE, subst_neg_eq hE, subst_C,
      subst_comp_subst_apply hnegX hE, subst_neg_eq hE, subst_X hE, neg_mul, ← mul_neg,
      neg_degLogOneAdd_subst_neg_one_sub_degExp_neg hlam,
      show (MvPowerSeries.C x : A⟦X⟧) = C x from rfl, ← smul_eq_C_mul, ← rescale_eq_subst]
  rw [← hcomp]
  ext n
  cases n with
  | zero =>
    have h0 : constantCoeff
        ((degPolylogSeries A lam k).subst (-C x * (degLogOneAdd A lam).subst (-X))) = 0 := by
      rw [constantCoeff_eq,
        constantCoeff_subst_of_constantCoeff_zero (constantCoeff_neg_C_mul_degLogOneAdd_neg lam x),
        constantCoeff_degPolylogSeries, map_zero]
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero hE0, h0, map_zero, coeff_mk]
    simp
  | succ m =>
    have hn1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    rw [coeff_subst_eq_sum_Icc _ E hE0 hn1, coeff_mk, ite_eq_right (Nat.succ_ne_zero m),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨_, hln⟩ := Finset.mem_Icc.mp hl
    have hl0 : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    have hEpow : coeff (m + 1) (E ^ l) =
        (-1 : A) ^ (m + 1 - l) * coeff (m + 1) ((degExp (algebraMap ℝ A lam) 1 - 1) ^ l) := by
      have hsub_eq : (degExp (algebraMap ℝ A lam) 1 - 1).subst (-X) =
          rescale (-1 : A) (degExp (algebraMap ℝ A lam) 1 - 1) := by
        rw [(by simp : (-X : A⟦X⟧) = (-1 : A) • X), ← rescale_eq_subst]
      dsimp [E]
      rw [one_sub_degExp_subst_neg_X_eq, hsub_eq, neg_eq_neg_one_mul, mul_pow,
        show (-1 : A⟦X⟧) = C (-1 : A) by simp, ← map_pow, coeff_C_mul, ← map_pow, coeff_rescale,
        ← mul_assoc, neg_one_pow_mul_neg_one_pow hln]
    rw [degPolylogSeries_subst_neg_C_mul_degLogOneAdd_neg, coeff_mk, hEpow,
      coeff_degExp_sub_one_pow lam l (m + 1)]
    simp only [Algebra.smul_def]
    have hcalc :
        algebraMap ℝ A ((l.factorial : ℝ)⁻¹) *
            Polynomial.aeval x (Polynomial.degPolyBellSecond lam k l) *
          ((-1 : A) ^ (m + 1 - l) *
            algebraMap ℝ A ((l.factorial : ℝ) * degStirlingSecond lam (m + 1) l /
              ((m + 1).factorial : ℝ))) =
          algebraMap ℝ A (((l.factorial : ℝ)⁻¹ * (l.factorial : ℝ)) *
            (((m + 1).factorial : ℝ)⁻¹)) *
            ((-1 : A) ^ (m + 1 - l) *
              Polynomial.aeval x (Polynomial.degPolyBellSecond lam k l) *
              algebraMap ℝ A (degStirlingSecond lam (m + 1) l)) := by
      rw [div_eq_mul_inv, mul_assoc (l.factorial : ℝ)]
      simp only [map_mul]
      ring
    rw [hcalc, inv_mul_cancel₀ hl0, one_mul]

/-- Real degenerate polylogarithm Stirling-convolution generating series
$\mathrm{Li}_{k, \lambda}(x X) = \sum_{n=1}^{\infty} \left(\sum_{l=1}^{n} (-1)^{n-l}
\mathrm{bel}_{l, \lambda}^{(k)}(x) S_{2, \lambda}(n, l)\right) \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$ for $\lambda \neq 0$. -/
theorem degPolylogSeries_rescale_eq_mk_sum_degPolyBellSecond {lam : ℝ} (hlam : lam ≠ 0)
    (k : ℤ) (x : ℝ) :
    rescale x (degPolylogSeries ℝ lam k) =
      mk fun n ↦ if n = 0 then 0 else
        (∑ l ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (n - l) * (Polynomial.degPolyBellSecond lam k l).eval x *
            degStirlingSecond lam n l) / (n.factorial : ℝ) := by
  refine (degPolylogSeries_rescale_eq_mk_sum_degPolyBellSecond_aeval hlam k x).trans
    (ext fun n ↦ ?_)
  rw [coeff_mk, coeff_mk]
  split_ifs with hn
  · rfl
  · rw [smul_eq_mul, div_eq_inv_mul]
    simp_rw [Polynomial.coe_aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply]

end MonomialInversion

/-- Rescaled formal degenerate polylogarithm series
$\mathrm{Li}_{k, \lambda}(x X) = \sum_{n=1}^{\infty} \frac{(-\lambda)^{n-1} (1)_{n, 1/\lambda}}
{n^{k-1}} x^n \frac{X^n}{n!}$ in $\mathbb{R}\llbracket X \rrbracket$ for $\lambda \neq 0$. -/
theorem degPolylogSeries_rescale {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (x : ℝ) :
    rescale x (degPolylogSeries ℝ lam k) =
      mk fun n ↦ if n = 0 then 0 else
        ((-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / ((n : ℝ) ^ (k - 1))) *
          x ^ n / (n.factorial : ℝ) := by
  ext n
  rw [coeff_rescale, coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hzk : ((m + 1 : ℕ) : ℝ) ^ k = ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) := by
      rw [← zpow_add_one₀ hm1, sub_add_cancel]
    have hzk1 : ((m + 1 : ℕ) : ℝ) ^ (k - 1) ≠ 0 := zpow_ne_zero (k - 1) hm1
    rw [coeff_degPolylogSeries_succ hlam, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      Algebra.algebraMap_self, RingHom.id_apply, Nat.factorial_succ, Nat.cast_mul, hzk]
    field_simp [hm1, hmfac, hzk1]

end PowerSeries

/-- Degenerate monomial inversion identity
$\frac{(-\lambda)^{n-1} (1)_{n, 1/\lambda}}{n^{k-1}} x^n =
\sum_{l=1}^{n} (-1)^{n-l} \mathrm{bel}_{l, \lambda}^{(k)}(x) S_{2, \lambda}(n, l)$ for
$\lambda \neq 0$, $k \in \mathbb{Z}$, $x \in \mathbb{R}$, and $n \ge 1$. -/
theorem pow_mul_degenerateDescFactorial_div_zpow_mul_pow_eq_sum_eval_degPolyBellSecond
    {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ((-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / ((n : ℝ) ^ (k - 1))) * x ^ n =
      ∑ l ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (n - l) * (Polynomial.degPolyBellSecond lam k l).eval x *
          degStirlingSecond lam n l := by
  have hn_pos : n ≠ 0 := by omega
  have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc := congrArg (PowerSeries.coeff n)
    ((PowerSeries.degPolylogSeries_rescale hlam k x).symm.trans
      (PowerSeries.degPolylogSeries_rescale_eq_mk_sum_degPolyBellSecond hlam k x))
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right hn_pos, ite_eq_right hn_pos] at hc
  exact (div_left_inj₀ hn_fac).mp hc

section
open _root_.Polynomial

/-- Polynomial degenerate monomial inversion identity
$\frac{(-\lambda)^{n-1} (1)_{n, 1/\lambda}}{n^{k-1}} X^n =
\sum_{l=1}^{n} (-1)^{n-l} \mathrm{bel}_{l, \lambda}^{(k)}(X) S_{2, \lambda}(n, l)$ in
$\mathbb{R}[X]$ for $\lambda \neq 0$, $k \in \mathbb{Z}$, and $n \ge 1$. -/
theorem Polynomial.neg_pow_mul_degenerateDescFactorial_div_zpow_smul_X_pow_eq_sum_degPolyBellSecond
    {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    ((-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / ((n : ℝ) ^ (k - 1))) •
        (X : ℝ[X]) ^ n =
      ∑ l ∈ Finset.Icc 1 n,
        (-1 : ℝ[X]) ^ (n - l) * Polynomial.degPolyBellSecond lam k l *
          C (degStirlingSecond lam n l) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_smul, eval_pow, eval_X, smul_eq_mul, eval_finsetSum]
  refine (pow_mul_degenerateDescFactorial_div_zpow_mul_pow_eq_sum_eval_degPolyBellSecond
    hlam k x hn).trans ?_
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [eval_mul, eval_mul, eval_pow, eval_neg, eval_one, eval_C]

end

/-- Unit specialization
$\frac{(-\lambda)^{n-1} (1)_{n, 1/\lambda}}{n^{k-1}} =
\sum_{l=1}^{n} (-1)^{n-l} \mathrm{bel}_{l, \lambda}^{(k)} S_{2, \lambda}(n, l)$ for
$\lambda \neq 0$, $k \in \mathbb{Z}$, and $n \ge 1$. -/
theorem neg_pow_mul_degenerateDescFactorial_div_zpow_eq_sum_degPolyBellSecondNumber
    {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / ((n : ℝ) ^ (k - 1)) =
      ∑ l ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (n - l) * degPolyBellSecondNumber lam k l * degStirlingSecond lam n l := by
  simpa using pow_mul_degenerateDescFactorial_div_zpow_mul_pow_eq_sum_eval_degPolyBellSecond
    hlam k 1 hn

/-! ### Classical $\lambda \to 0$ limits -/

namespace Polynomial
open _root_.Polynomial

/-- Classical limit $\lim_{\lambda \to 0, \lambda \neq 0} \mathrm{bel}_{n, \lambda}(x) =
\mathrm{bel}_n(x)$ for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem tendsto_eval_degBellSecond_zero (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degBellSecond lam n).eval x)
      (𝓝[≠] 0) (𝓝 ((bellSecond n).eval x)) := by
  rw [eval_bellSecond]
  have hsum : Filter.Tendsto (fun lam : ℝ ↦ ∑ k ∈ Finset.Icc 1 n,
      lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k *
        degLogStirlingFirst lam n k * x ^ k)
      (𝓝[≠] 0) (𝓝 (∑ k ∈ Finset.Icc 1 n,
        (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ) *
          (Nat.signedStirlingFirst n k : ℝ) * x ^ k)) := by
    refine tendsto_finsetSum _ fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    exact ((tendsto_pow_mul_degenerateDescFactorial_inv_one hk1).mul
      (tendsto_degLogStirlingFirst_zero n k)).mul tendsto_const_nhds
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (eval_degBellSecond hlam n x).symm

end Polynomial

/-- Classical limit $\lim_{\lambda \to 0, \lambda \neq 0} \mathrm{bel}_{n, \lambda} =
\mathrm{bel}_n$ for all $n \in \mathbb{N}$. -/
theorem tendsto_degBellSecondNumber_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degBellSecondNumber lam n)
      (𝓝[≠] 0) (𝓝 (bellSecondNumber n)) := by
  simp only [← Polynomial.eval_degBellSecond_one, ← Polynomial.eval_bellSecond_one]
  exact Polynomial.tendsto_eval_degBellSecond_zero n 1

namespace Polynomial
open _root_.Polynomial

/-- Classical limit $\lim_{\lambda \to 0, \lambda \neq 0} \mathrm{bel}_{n, \lambda}^{(k)}(x) =
\mathrm{bel}_n^{(k)}(x)$ for all $k \in \mathbb{Z}$, $n \in \mathbb{N}$, and
$x \in \mathbb{R}$. -/
theorem tendsto_eval_degPolyBellSecond_zero (k : ℤ) (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun lam : ℝ ↦ (degPolyBellSecond lam k n).eval x)
      (𝓝[≠] 0) (𝓝 ((polyBellSecond k n).eval x)) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [eval_polyBellSecond k (m + 1) x]
    have hsum : Filter.Tendsto (fun lam : ℝ ↦ ∑ l ∈ Finset.Icc 1 (m + 1),
        (-1 : ℝ) ^ (m + 1 - 1) * (1 / ((l : ℝ) ^ (k - 1))) *
          degenerateDescFactorial (1 / lam) 1 l * lam ^ (l - 1) *
          degLogStirlingFirst lam (m + 1) l * x ^ l)
        (𝓝[≠] 0)
        (𝓝 (∑ l ∈ Finset.Icc 1 (m + 1),
          (x ^ l / ((l : ℝ) ^ (k - 1))) * ((l - 1).factorial : ℝ) *
            (Nat.stirlingFirst (m + 1) l : ℝ))) := by
      refine tendsto_finsetSum _ fun l hl ↦ ?_
      obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
      have hterm : Filter.Tendsto (fun lam : ℝ ↦
            ((-1 : ℝ) ^ m * (1 / ((l : ℝ) ^ (k - 1)))) *
              (lam ^ (l - 1) * degenerateDescFactorial (1 / lam) 1 l) *
              degLogStirlingFirst lam (m + 1) l * x ^ l)
          (𝓝[≠] 0)
          (𝓝 (((-1 : ℝ) ^ m * (1 / ((l : ℝ) ^ (k - 1)))) *
            ((-1 : ℝ) ^ (l - 1) * ((l - 1).factorial : ℝ)) *
            (Nat.signedStirlingFirst (m + 1) l : ℝ) * x ^ l)) :=
        ((tendsto_const_nhds.mul (tendsto_pow_mul_degenerateDescFactorial_inv_one hl1)).mul
          (tendsto_degLogStirlingFirst_zero (m + 1) l)).mul tendsto_const_nhds
      have hlim :
          ((-1 : ℝ) ^ m * (1 / ((l : ℝ) ^ (k - 1)))) *
              ((-1 : ℝ) ^ (l - 1) * ((l - 1).factorial : ℝ)) *
              (Nat.signedStirlingFirst (m + 1) l : ℝ) * x ^ l =
            (x ^ l / ((l : ℝ) ^ (k - 1))) * ((l - 1).factorial : ℝ) *
              (Nat.stirlingFirst (m + 1) l : ℝ) := by
        rw [Nat.signedStirlingFirst_def]
        push_cast
        have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ (m + 1 - l) = 1 := by
          rw [← pow_add, ← pow_add, show m + (l - 1) + (m + 1 - l) = 2 * m by omega, pow_mul]
          norm_num
        calc
          ((-1 : ℝ) ^ m * (1 / ((l : ℝ) ^ (k - 1)))) *
                ((-1 : ℝ) ^ (l - 1) * ((l - 1).factorial : ℝ)) *
                ((-1 : ℝ) ^ (m + 1 - l) * (Nat.stirlingFirst (m + 1) l : ℝ)) * x ^ l
              = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ (m + 1 - l)) *
                  ((x ^ l / ((l : ℝ) ^ (k - 1))) * ((l - 1).factorial : ℝ) *
                    (Nat.stirlingFirst (m + 1) l : ℝ)) := by ring
          _ = (x ^ l / ((l : ℝ) ^ (k - 1))) * ((l - 1).factorial : ℝ) *
                (Nat.stirlingFirst (m + 1) l : ℝ) := by rw [hsign, one_mul]
      rw [hlim] at hterm
      refine hterm.congr fun lam ↦ ?_
      simp only [Nat.add_sub_cancel]
      ring
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (eval_degPolyBellSecond hlam k (m + 1) x).symm

end Polynomial

/-- Classical limit $\lim_{\lambda \to 0, \lambda \neq 0} \mathrm{bel}_{n, \lambda}^{(k)} =
\mathrm{bel}_n^{(k)}$ for all $k \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem tendsto_degPolyBellSecondNumber_zero (k : ℤ) (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degPolyBellSecondNumber lam k n)
      (𝓝[≠] 0) (𝓝 (polyBellSecondNumber k n)) := by
  simp only [← Polynomial.eval_degPolyBellSecond_one, ← Polynomial.eval_polyBellSecond_one]
  exact Polynomial.tendsto_eval_degPolyBellSecond_zero k n 1

/-! ### Joint intended-domain witness -/

/-- Non-trivial intended-domain witness at $\lambda = 3 \neq 0$, $k = 2 \ge 2$, $n = 2 \ge 2$, and
$x = 2 \neq 1$, verifying concrete polynomial evaluations, non-vanishing degenerate falling
factorials, non-zero degenerate Stirling numbers, separation between degenerate and classical
numbers, and simultaneous instantiation of the main identities across all sections. -/
theorem exists_polyBell_section5_witness :
    (3 : ℝ) ≠ 0 ∧ (2 : ℝ) ≠ 1 ∧ (2 : ℕ) ≥ 2 ∧ (2 : ℤ) ≥ 2 ∧
      degenerateDescFactorial (1 / 3 : ℝ) 1 2 = 2 / 3 ∧
      degLogStirlingFirst 3 2 1 = 2 ∧ degLogStirlingFirst 3 2 2 = 1 ∧
      degStirlingSecond 3 2 1 = -2 ∧ degStirlingSecond 3 2 2 = 1 ∧
      (Polynomial.degBellSecond 3 2).eval 2 = 12 ∧
      degBellSecondNumber 3 2 = 4 ∧ bellSecondNumber 2 = -2 ∧
      degBellSecondNumber 3 2 ≠ bellSecondNumber 2 ∧
      (Polynomial.degPolyBellSecond 3 2 2).eval 2 = -8 ∧
      degPolyBellSecondNumber 3 2 2 = -3 ∧
      polyBellSecondNumber 2 2 = 3 / 2 ∧
      degPolyBellSecondNumber 3 2 2 ≠ polyBellSecondNumber 2 2 ∧
      (-1 : ℝ) ^ (2 - 1) * bellSecondNumber 2 = 2 ∧
      (∑ j ∈ Finset.range 3,
        (Polynomial.bellSecond (j + 1)).eval (-1) * (Nat.stirlingSecond 2 j : ℝ)) =
        -(numDerangements 2 : ℝ) ∧
      (∑ j ∈ Finset.Icc 1 2, ∑ i ∈ Finset.Icc 1 j,
        bellSecondNumber i * (Nat.stirlingSecond j i : ℝ) *
          (Nat.stirlingSecond 2 j : ℝ)) = 0 ∧
      (2 : ℝ) ^ 2 = (-1 : ℝ) ^ (2 - 1) / ((2 - 1).factorial : ℝ) *
        ∑ j ∈ Finset.Icc 1 2,
          (Polynomial.bellSecond j).eval 2 * (Nat.stirlingSecond 2 j : ℝ) ∧
      (3 : ℝ) ^ (2 - 1) * degenerateDescFactorial (1 / 3) 1 2 * (2 : ℝ) ^ 2 =
        ∑ j ∈ Finset.Icc 1 2,
          (Polynomial.degBellSecond 3 j).eval 2 * degStirlingSecond 3 2 j ∧
      (∑ j ∈ Finset.Icc 1 2, ∑ i ∈ Finset.Icc 1 j,
        degBellSecondNumber 3 i * degStirlingSecond 3 j i * degStirlingSecond 3 2 j) = 0 ∧
      (Polynomial.polyBellSecond 2 2).eval 2 = 4 ∧
      (2 : ℝ) ^ 2 = (((2 : ℝ) ^ ((2 : ℤ) - 1)) / ((2 - 1).factorial : ℝ)) *
        ∑ l ∈ Finset.Icc 1 2,
          (-1 : ℝ) ^ (2 - l) * (Polynomial.polyBellSecond 2 l).eval 2 *
            (Nat.stirlingSecond 2 l : ℝ) ∧
      (-1 : ℝ) ^ (2 - 1) * (Polynomial.degPolyBellSecond 3 2 2).eval 2 =
        ∑ l ∈ Finset.Icc (1 : ℕ) 2,
          (1 / ((l : ℝ) ^ ((2 : ℤ) - 1))) * degenerateDescFactorial (1 / 3) 1 l *
            (3 : ℝ) ^ (l - 1) * (2 : ℝ) ^ l * degLogStirlingFirst 3 2 l ∧
      ((-3 : ℝ) ^ (2 - 1) * degenerateDescFactorial (1 / 3) 1 2 /
          ((2 : ℝ) ^ ((2 : ℤ) - 1))) * (2 : ℝ) ^ 2 = -4 ∧
      (∑ l ∈ Finset.Icc 1 2,
        (-1 : ℝ) ^ (2 - l) * (Polynomial.degPolyBellSecond 3 2 l).eval 2 *
          degStirlingSecond 3 2 l) = -4 := by
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hdesc2 : degenerateDescFactorial (1 / 3 : ℝ) 1 2 = 2 / 3 := by
    rw [degenerateDescFactorial_two]
    norm_num
  have hls1 : degLogStirlingFirst 3 2 1 = 2 := by
    rw [degLogStirlingFirst_one_right h3 (by omega : 1 ≤ 2), hdesc2]
    norm_num
  have hls2 : degLogStirlingFirst 3 2 2 = 1 := degLogStirlingFirst_self 3 2
  have hss1 : degStirlingSecond 3 2 1 = -2 := by
    rw [degStirlingSecond_one_right 3 (by omega : 1 ≤ 2), degenerateDescFactorial_two]
    norm_num
  have hss2 : degStirlingSecond 3 2 2 = 1 := degStirlingSecond_self 3 2
  have hdb2_eval : (Polynomial.degBellSecond 3 2).eval 2 = 12 := by
    rw [Polynomial.eval_degBellSecond h3, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton, degenerateDescFactorial_one, hdesc2, hls1, hls2]
    norm_num
  have hdbn2 : degBellSecondNumber 3 2 = 4 := by
    rw [degBellSecondNumber_eq_sum h3 (by omega : 1 ≤ 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      degenerateDescFactorial_one, hdesc2, hls1, hls2]
    norm_num
  have hthm1 : (-1 : ℝ) ^ (2 - 1) * bellSecondNumber 2 = 2 := by
    rw [neg_one_pow_mul_bellSecondNumber (by omega : 1 ≤ 2),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    have hs1 : Nat.stirlingFirst 2 1 = 1 := by decide
    have hs2 : Nat.stirlingFirst 2 2 = 1 := by decide
    rw [hs1, hs2]
    norm_num
  have hbn2 : bellSecondNumber 2 = -2 := by
    have h := hthm1
    norm_num at h
    linarith
  have hdp2_eval : (Polynomial.degPolyBellSecond 3 2 2).eval 2 = -8 := by
    rw [Polynomial.eval_degPolyBellSecond h3, Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton, degenerateDescFactorial_one, hdesc2, hls1, hls2]
    norm_num
  have hdpn2 : degPolyBellSecondNumber 3 2 2 = -3 := by
    have h := neg_one_pow_mul_degPolyBellSecondNumber h3 2 (by omega : 1 ≤ 2)
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      degenerateDescFactorial_one, hdesc2, hls1, hls2] at h
    norm_num at h
    linarith
  have hpn2 : polyBellSecondNumber 2 2 = 3 / 2 := by
    rw [polyBellSecondNumber_eq_sum 2 2,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    have hs1 : Nat.stirlingFirst 2 1 = 1 := by decide
    have hs2 : Nat.stirlingFirst 2 2 = 1 := by decide
    rw [hs1, hs2]
    norm_num
  have hp2_eval : (Polynomial.polyBellSecond 2 2).eval 2 = 4 := by
    rw [Polynomial.eval_polyBellSecond 2 2 2,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    have hs1 : Nat.stirlingFirst 2 1 = 1 := by decide
    have hs2 : Nat.stirlingFirst 2 2 = 1 := by decide
    rw [hs1, hs2]
    norm_num
  have hthm11_lhs :
      ((-3 : ℝ) ^ (2 - 1) * degenerateDescFactorial (1 / 3) 1 2 /
          ((2 : ℝ) ^ ((2 : ℤ) - 1))) * (2 : ℝ) ^ 2 = -4 := by
    rw [hdesc2]
    norm_num
  have hthm11_rhs :
      (∑ l ∈ Finset.Icc 1 2,
        (-1 : ℝ) ^ (2 - l) * (Polynomial.degPolyBellSecond 3 2 l).eval 2 *
          degStirlingSecond 3 2 l) = -4 := by
    rw [← pow_mul_degenerateDescFactorial_div_zpow_mul_pow_eq_sum_eval_degPolyBellSecond
      h3 2 2 (by omega : 1 ≤ 2)]
    exact hthm11_lhs
  refine ⟨h3, by norm_num, le_rfl, le_rfl, hdesc2, hls1, hls2, hss1, hss2, hdb2_eval,
    hdbn2, hbn2, by norm_num [hdbn2, hbn2], hdp2_eval, hdpn2, hpn2, by norm_num [hdpn2, hpn2],
    hthm1, sum_eval_bellSecond_neg_one_mul_stirlingSecond 2,
    sum_sum_bellSecondNumber_mul_stirlingSecond (by omega : 2 ≤ 2),
    pow_eq_sum_eval_bellSecond_mul_stirlingSecond 2 (by omega : 1 ≤ 2),
    pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond h3 2 (by omega : 1 ≤ 2),
    sum_sum_degBellSecondNumber_mul_degStirlingSecond h3 (by omega : 2 ≤ 2),
    hp2_eval, pow_eq_zpow_div_factorial_mul_sum_eval_polyBellSecond 2 2 (by omega : 1 ≤ 2),
    neg_one_pow_mul_eval_degPolyBellSecond h3 2 2 (by omega : 1 ≤ 2), hthm11_lhs, hthm11_rhs⟩

end Papers.arxiv_2106_14751
