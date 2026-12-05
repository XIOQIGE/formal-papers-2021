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

public import Papers.arxiv_2106_14751.BellSecondKind

/-!
# Poly-Bell Numbers and Polynomials of the Second Kind

Formalization of Section 4 of Kim, Dolgy, Kim, Lee, and Kim (`arXiv:2106.14751v1`), introducing
the poly-Bell polynomials $\mathrm{bel}_n^{(k)}(x)$ and numbers $\mathrm{bel}_n^{(k)}$ of the
second kind via the exponential generating series $\mathrm{Li}_k(-x \log(1 - t))$, proving their
explicit unsigned Stirling-number expansions, establishing their $k = 1$ reduction to the Bell
polynomials of the second kind, and deriving the Stirling-convolution monomial inversion identity
for $x^n$.

## Main declarations

- `Polynomial.polyBellSecond`, `polyBellSecondNumber`, `Polynomial.eval_polyBellSecond_one`:
  poly-Bell polynomials $\mathrm{bel}_n^{(k)}(X)$ and numbers $\mathrm{bel}_n^{(k)}$ of the second
  kind defined directly from the exponential generating series $\mathrm{Li}_k(-X \log(1 - t))$.
- `PowerSeries.polylogSeries_subst_neg_X_mul_log_neg`,
  `PowerSeries.polylogSeries_subst_neg_C_mul_log_neg`,
  `PowerSeries.polylogSeries_subst_neg_C_mul_log_neg_real`,
  `PowerSeries.polylogSeries_subst_neg_log_neg`: formal exponential generating series identities
  for $\mathrm{Li}_k(-x \log(1 - X))$ over $\mathbb{R}[X]$, arbitrary commutative
  $\mathbb{R}$-algebras, and $\mathbb{R}$, together with the $x = 1$ number specialization.
- `Polynomial.polyBellSecond_eq_sum_signedStirlingFirst`, `Polynomial.polyBellSecond_eq_sum`,
  `Polynomial.eval_polyBellSecond`, `polyBellSecondNumber_eq_sum`,
  `Polynomial.aeval_polyBellSecond`, `Polynomial.coeff_polyBellSecond`: explicit signed and
  unsigned Stirling-number expansions of $\mathrm{bel}_n^{(k)}(x)$ and $\mathrm{bel}_n^{(k)}$.
- `Polynomial.polyBellSecond_one_left`, `Polynomial.eval_polyBellSecond_one_left`,
  `polyBellSecondNumber_one_left`, `PowerSeries.polylogSeries_one_subst_neg_C_mul_log_neg`,
  `PowerSeries.neg_log_subst_C_mul_log_neg`: specialization at index $k = 1$ recovering
  $(-1)^{n-1} \mathrm{bel}_n(x)$ and its generating series $-\log(1 + x \log(1 - X))$.
- `PowerSeries.polylogSeries_rescale_eq_mk_sum_polyBellSecond_aeval`,
  `PowerSeries.polylogSeries_rescale_eq_mk_sum_polyBellSecond`,
  `div_zpow_eq_inv_factorial_mul_sum_eval_polyBellSecond`,
  `Polynomial.X_pow_eq_zpow_div_factorial_smul_sum_polyBellSecond`,
  `pow_eq_zpow_div_factorial_mul_sum_eval_polyBellSecond`,
  `one_eq_zpow_div_factorial_mul_sum_polyBellSecondNumber`: polylogarithm Stirling-convolution
  generating series and monomial inversion for $x^n$ and $1$.

## Source correspondence

Source file: `main.tex` (Section 4, lines 329--378):

- Eq. (36): `Polynomial.polyBellSecond`, `Polynomial.polyBellSecond_def`,
  `polyBellSecondNumber`, `polyBellSecondNumber_def`, `Polynomial.polyBellSecond_zero`,
  `polyBellSecondNumber_zero`, `Polynomial.polyBellSecond_one_right`,
  `polyBellSecondNumber_one_right`, `Polynomial.eval_polyBellSecond_one`,
  `PowerSeries.polylogSeries_subst_neg_X_mul_log_neg`,
  `PowerSeries.polylogSeries_subst_neg_C_mul_log_neg`,
  `PowerSeries.polylogSeries_subst_neg_C_mul_log_neg_real`,
  `PowerSeries.polylogSeries_subst_neg_log_neg`.
- Eq. (37): `Polynomial.polyBellSecond_eq_sum_signedStirlingFirst`.
- Theorem 8 (`lines 342--351`): `Polynomial.polyBellSecond_eq_sum`,
  `Polynomial.eval_polyBellSecond`, `polyBellSecondNumber_eq_sum`,
  `Polynomial.aeval_polyBellSecond`, `Polynomial.coeff_polyBellSecond`.
- $k = 1$ reduction (`lines 352--360`): `Polynomial.polyBellSecond_one_left`,
  `Polynomial.eval_polyBellSecond_one_left`, `polyBellSecondNumber_one_left`,
  `PowerSeries.polylogSeries_one_subst_neg_C_mul_log_neg`,
  `PowerSeries.neg_log_subst_C_mul_log_neg`.
- Eq. (38): `PowerSeries.polylogSeries_rescale_eq_mk_sum_polyBellSecond_aeval`,
  `PowerSeries.polylogSeries_rescale_eq_mk_sum_polyBellSecond`.
- Eq. (39): `div_zpow_eq_inv_factorial_mul_sum_eval_polyBellSecond`.
- Theorem 9 (`lines 372--377`):
  `Polynomial.X_pow_eq_zpow_div_factorial_smul_sum_polyBellSecond`,
  `pow_eq_zpow_div_factorial_mul_sum_eval_polyBellSecond`,
  `one_eq_zpow_div_factorial_mul_sum_polyBellSecondNumber`.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped Polynomial PowerSeries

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

private lemma log_subst_neg_X_eq_rescale {A : Type*} [CommRing A] [Algebra ℚ A] :
    (log A).subst (-X : A⟦X⟧) = rescale (-1 : A) (log A) := by
  rw [(by simp : (-X : A⟦X⟧) = (-1 : A) • X), ← rescale_eq_subst]

private lemma constantCoeff_log_subst_neg_X {A : Type*} [CommRing A] [Algebra ℚ A] :
    constantCoeff ((log A).subst (-X : A⟦X⟧)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, log_subst_neg_X_eq_rescale, coeff_rescale, pow_zero,
    one_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_log]

private lemma constantCoeff_neg_C_mul_log_neg {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    constantCoeff (-C x * (log A).subst (-X : A⟦X⟧)) = 0 := by
  rw [map_mul, constantCoeff_log_subst_neg_X, mul_zero]

private lemma hasSubst_neg_C_mul_log_neg {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    HasSubst (-C x * (log A).subst (-X : A⟦X⟧)) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_neg_C_mul_log_neg x)

private lemma coeff_log_subst_neg_X_pow {A : Type*} [CommRing A] [Algebra ℚ A] (l n : ℕ) :
    coeff n (((log A).subst (-X : A⟦X⟧)) ^ l) = (-1 : A) ^ n * coeff n ((log A) ^ l) := by
  rw [log_subst_neg_X_eq_rescale, ← map_pow, coeff_rescale]

private lemma neg_one_pow_mul_neg_one_pow {R : Type*} [CommRing R] {l n : ℕ} (hln : l ≤ n) :
    (-1 : R) ^ l * (-1 : R) ^ n = (-1 : R) ^ (n - l) := by
  rw [← pow_add, show l + n = 2 * l + (n - l) by omega, pow_add, pow_mul]
  norm_num

end PowerSeries

/-! ### Poly-Bell polynomials and numbers of the second kind -/

namespace Polynomial
open _root_.Polynomial

/-- The $n$-th poly-Bell polynomial of the second kind $\mathrm{bel}_n^{(k)}(X) \in \mathbb{R}[X]$
for integer index $k \in \mathbb{Z}$, defined as the $n$-th exponential generating coefficient
$n!\, [t^n]\, \mathrm{Li}_k(-X \log(1 - t))$. -/
noncomputable def polyBellSecond (k : ℤ) (n : ℕ) : ℝ[X] :=
  (n.factorial : ℝ) • PowerSeries.coeff n
    ((PowerSeries.polylogSeries ℝ[X] k).subst
      (-PowerSeries.C X * (PowerSeries.log ℝ[X]).subst (-PowerSeries.X)))

/-- Unfolding identity for `Polynomial.polyBellSecond`. -/
theorem polyBellSecond_def (k : ℤ) (n : ℕ) :
    polyBellSecond k n =
      (n.factorial : ℝ) • PowerSeries.coeff n
        ((PowerSeries.polylogSeries ℝ[X] k).subst
          (-PowerSeries.C X * (PowerSeries.log ℝ[X]).subst (-PowerSeries.X))) :=
  rfl

end Polynomial

/-- The $n$-th poly-Bell number of the second kind $\mathrm{bel}_n^{(k)} = \mathrm{bel}_n^{(k)}(1)$
for integer index $k \in \mathbb{Z}$. -/
noncomputable def polyBellSecondNumber (k : ℤ) (n : ℕ) : ℝ :=
  (Polynomial.polyBellSecond k n).eval 1

/-- Unfolding identity for `polyBellSecondNumber`. -/
theorem polyBellSecondNumber_def (k : ℤ) (n : ℕ) :
    polyBellSecondNumber k n = (Polynomial.polyBellSecond k n).eval 1 :=
  rfl

namespace Polynomial
open _root_.Polynomial

/-- Zero-degree evaluation $\mathrm{bel}_0^{(k)}(X) = 0$ for all $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem polyBellSecond_zero (k : ℤ) : polyBellSecond k 0 = 0 := by
  have hG0 : PowerSeries.constantCoeff
      (-PowerSeries.C (X : ℝ[X]) * (PowerSeries.log ℝ[X]).subst (-PowerSeries.X)) = 0 :=
    PowerSeries.constantCoeff_neg_C_mul_log_neg X
  rw [polyBellSecond_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hG0,
    PowerSeries.constantCoeff_polylogSeries, map_zero, smul_zero]

/-- Degree-one evaluation $\mathrm{bel}_1^{(k)}(X) = X$ for all $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem polyBellSecond_one_right (k : ℤ) : polyBellSecond k 1 = X := by
  have hG0 : PowerSeries.constantCoeff
      (-PowerSeries.C (X : ℝ[X]) * (PowerSeries.log ℝ[X]).subst (-PowerSeries.X)) = 0 :=
    PowerSeries.constantCoeff_neg_C_mul_log_neg X
  rw [polyBellSecond_def, Nat.factorial_one, Nat.cast_one, one_smul,
    PowerSeries.coeff_subst_eq_sum_Icc _ _ hG0 le_rfl, Finset.Icc_self, Finset.sum_singleton,
    pow_one, PowerSeries.coeff_polylogSeries_of_pos k Nat.one_pos, Nat.cast_one, one_zpow,
    div_one, map_one, one_mul, PowerSeries.log_subst_neg_X_eq_rescale, neg_mul, map_neg,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, pow_one, PowerSeries.coeff_one_log]
  simp

/-- Evaluating `Polynomial.polyBellSecond k n` at $1$ yields `polyBellSecondNumber k n`. -/
@[simp, grind =] theorem eval_polyBellSecond_one (k : ℤ) (n : ℕ) :
    (polyBellSecond k n).eval 1 = polyBellSecondNumber k n :=
  rfl

end Polynomial

/-- Zero-index evaluation $\mathrm{bel}_0^{(k)} = 0$ for all $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem polyBellSecondNumber_zero (k : ℤ) : polyBellSecondNumber k 0 = 0 := by
  simp [polyBellSecondNumber_def]

/-- First-index evaluation $\mathrm{bel}_1^{(k)} = 1$ for all $k \in \mathbb{Z}$. -/
@[simp, grind =] theorem polyBellSecondNumber_one_right (k : ℤ) : polyBellSecondNumber k 1 = 1 := by
  simp [polyBellSecondNumber_def]

namespace PowerSeries
open _root_.PowerSeries

/-- Universal polynomial exponential generating series
$\mathrm{Li}_k(-X \log(1 - T)) = \sum_{n=0}^{\infty} \mathrm{bel}_n^{(k)}(X) \frac{T^n}{n!}$ in
$\mathbb{R}[X]\llbracket X \rrbracket$. -/
theorem polylogSeries_subst_neg_X_mul_log_neg (k : ℤ) :
    (polylogSeries ℝ[X] k).subst (-C Polynomial.X * (log ℝ[X]).subst (-X)) =
      mk fun n ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • Polynomial.polyBellSecond k n := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_mk, Polynomial.polyBellSecond_def, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Exponential generating series
$\mathrm{Li}_k(-x \log(1 - X)) = \sum_{n=0}^{\infty} \mathrm{bel}_n^{(k)}(x) \frac{X^n}{n!}$ in
$A\llbracket X \rrbracket$ over any commutative $\mathbb{R}$-algebra $A$. -/
theorem polylogSeries_subst_neg_C_mul_log_neg {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (k : ℤ) (x : A) :
    (polylogSeries A k).subst (-C x * (log A).subst (-X)) =
      mk fun n ↦
        ((n.factorial : ℝ)⁻¹ : ℝ) • Polynomial.aeval x (Polynomial.polyBellSecond k n) := by
  let f : ℝ[X] →ₐ[ℝ] A := Polynomial.aeval x
  have hnegX : constantCoeff (-X : ℝ[X]⟦X⟧) = 0 := by simp
  have hG0 : constantCoeff (-C (Polynomial.X : ℝ[X]) * (log ℝ[X]).subst (-X)) = 0 :=
    constantCoeff_neg_C_mul_log_neg Polynomial.X
  have hmap := congrArg (map (f : ℝ[X] →+* A)) (polylogSeries_subst_neg_X_mul_log_neg k)
  rw [map_subst_of_constantCoeff_zero (f : ℝ[X] →+* A) _ _ hG0, map_polylogSeries f k, map_mul,
    map_neg, map_C, map_subst_of_constantCoeff_zero (f : ℝ[X] →+* A) _ _ hnegX, map_log, map_neg,
    map_X] at hmap
  have hfX : (f : ℝ[X] →+* A) Polynomial.X = x := by simp [f]
  rw [hfX] at hmap
  refine hmap.trans (ext fun n ↦ ?_)
  rw [coeff_map, coeff_mk, coeff_mk]
  exact map_smul f ((n.factorial : ℝ)⁻¹ : ℝ) (Polynomial.polyBellSecond k n)

/-- Real exponential generating series
$\mathrm{Li}_k(-x \log(1 - X)) = \sum_{n=0}^{\infty} \mathrm{bel}_n^{(k)}(x) \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem polylogSeries_subst_neg_C_mul_log_neg_real (k : ℤ) (x : ℝ) :
    (polylogSeries ℝ k).subst (-C x * (log ℝ).subst (-X)) =
      mk fun n ↦ (Polynomial.polyBellSecond k n).eval x / (n.factorial : ℝ) := by
  refine (polylogSeries_subst_neg_C_mul_log_neg k x).trans (ext fun n ↦ ?_)
  rw [coeff_mk, coeff_mk, Polynomial.coe_aeval_eq_eval, smul_eq_mul, div_eq_inv_mul]

/-- Exponential generating series
$\mathrm{Li}_k(-\log(1 - X)) = \sum_{n=0}^{\infty} \mathrm{bel}_n^{(k)} \frac{X^n}{n!}$ of the
poly-Bell numbers of the second kind in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem polylogSeries_subst_neg_log_neg (k : ℤ) :
    (polylogSeries ℝ k).subst (-(log ℝ).subst (-X)) =
      mk fun n ↦ polyBellSecondNumber k n / (n.factorial : ℝ) := by
  simpa using polylogSeries_subst_neg_C_mul_log_neg_real k 1

end PowerSeries

/-! ### Explicit Stirling expansions of poly-Bell polynomials and numbers -/

private lemma factorial_div_zpow_eq {l : ℕ} (hl : 1 ≤ l) (k : ℤ) :
    (l.factorial : ℝ) / ((l : ℝ) ^ k) = ((l - 1).factorial : ℝ) / ((l : ℝ) ^ (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [add_comm 1 m, Nat.add_sub_cancel, Nat.factorial_succ]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hzk : ((m + 1 : ℕ) : ℝ) ^ k = ((m + 1 : ℕ) : ℝ) ^ (k - 1) * ((m + 1 : ℕ) : ℝ) := by
    rw [← zpow_add_one₀ hm1, sub_add_cancel]
  have hzk1 : ((m + 1 : ℕ) : ℝ) ^ (k - 1) ≠ 0 := zpow_ne_zero (k - 1) hm1
  rw [Nat.cast_mul, hzk]
  field_simp [hm1, hzk1]

namespace Polynomial
open _root_.Polynomial

/-- Signed Stirling expansion
$\mathrm{bel}_n^{(k)}(X) = \sum_{l=1}^{n} \frac{(-1)^{n-l}}{l^{k-1}} (l - 1)!\, s(n, l) X^l$ in
$\mathbb{R}[X]$ for all $k \in \mathbb{Z}$ and $n \ge 1$. -/
theorem polyBellSecond_eq_sum_signedStirlingFirst (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    polyBellSecond k n =
      ∑ l ∈ Finset.Icc 1 n,
        C (((-1 : ℝ) ^ (n - l) / ((l : ℝ) ^ (k - 1))) * ((l - 1).factorial : ℝ) *
          (Nat.signedStirlingFirst n l : ℝ)) * X ^ l := by
  have hG0 : PowerSeries.constantCoeff
      (-PowerSeries.C (X : ℝ[X]) * (PowerSeries.log ℝ[X]).subst (-PowerSeries.X)) = 0 :=
    PowerSeries.constantCoeff_neg_C_mul_log_neg X
  have hnfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [polyBellSecond_def, PowerSeries.coeff_subst_eq_sum_Icc _ _ hG0 hn, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
  have hlogpow : PowerSeries.coeff n (((PowerSeries.log ℝ[X]).subst (-PowerSeries.X)) ^ l) =
      (-1 : ℝ[X]) ^ n * PowerSeries.coeff n ((PowerSeries.log ℝ[X]) ^ l) :=
    PowerSeries.coeff_log_subst_neg_X_pow l n
  have hrat : ∀ q : ℚ, algebraMap ℚ ℝ[X] q = C (algebraMap ℚ ℝ q) := fun q ↦ by
    rw [← algebraMap_eq, RingHom.map_rat_algebraMap (algebraMap ℝ ℝ[X]) q]
  rw [PowerSeries.coeff_polylogSeries_of_pos k (Nat.lt_of_lt_of_le Nat.zero_lt_one hl1),
    mul_pow, neg_eq_neg_one_mul (PowerSeries.C (X : ℝ[X])), mul_pow, ← map_pow,
    show (-1 : ℝ[X]⟦X⟧) = PowerSeries.C (-1 : ℝ[X]) by simp, ← map_pow, ← map_mul,
    PowerSeries.coeff_C_mul, hlogpow, PowerSeries.log_pow_eq_factorial_smul_stirlingFirstPow,
    PowerSeries.coeff_smul, PowerSeries.coeff_stirlingFirstPow, smul_eq_mul, hrat,
    show (algebraMap ℝ ℝ[X]) (1 / ((l : ℝ) ^ k)) = C (1 / ((l : ℝ) ^ k)) from rfl,
    show (-1 : ℝ[X]) ^ l = C ((-1 : ℝ) ^ l) by simp,
    show (-1 : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) by simp,
    show (l.factorial : ℝ[X]) = C (l.factorial : ℝ) by simp]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Algebra.smul_def,
    algebraMap_eq]
  have hcollect :
      C (n.factorial : ℝ) * (C (1 / ((l : ℝ) ^ k)) *
        (C ((-1 : ℝ) ^ l) * X ^ l * (C ((-1 : ℝ) ^ n) *
          (C (l.factorial : ℝ) * C ((Nat.signedStirlingFirst n l : ℝ) / (n.factorial : ℝ)))))) =
        C (((-1 : ℝ) ^ l * (-1 : ℝ) ^ n) * ((l.factorial : ℝ) / ((l : ℝ) ^ k)) *
          ((n.factorial : ℝ) * ((Nat.signedStirlingFirst n l : ℝ) / (n.factorial : ℝ)))) *
          X ^ l := by
    rw [one_div, div_eq_mul_inv (l.factorial : ℝ)]
    simp only [map_mul]
    ring
  rw [hcollect, PowerSeries.neg_one_pow_mul_neg_one_pow hln, factorial_div_zpow_eq hl1 k,
    mul_div_cancel₀ _ hnfac]
  congr 2
  ring

/-- Explicit unsigned Stirling expansion
$\mathrm{bel}_n^{(k)}(X) = \sum_{l=1}^{n} \frac{(l - 1)!}{l^{k-1}} \genfrac{[}{]}{0pt}{}{n}{l} X^l$
in $\mathbb{R}[X]$ for all $k \in \mathbb{Z}$ and $n \ge 1$. -/
theorem polyBellSecond_eq_sum (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    polyBellSecond k n =
      ∑ l ∈ Finset.Icc 1 n,
        C (((l - 1).factorial : ℝ) * (Nat.stirlingFirst n l : ℝ) / ((l : ℝ) ^ (k - 1))) *
          X ^ l := by
  rw [polyBellSecond_eq_sum_signedStirlingFirst k hn]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Nat.signedStirlingFirst_def]
  push_cast
  have hsign : (-1 : ℝ) ^ (n - l) * (-1 : ℝ) ^ (n - l) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  congr 2
  calc
    (-1 : ℝ) ^ (n - l) / ((l : ℝ) ^ (k - 1)) * ((l - 1).factorial : ℝ) *
        ((-1 : ℝ) ^ (n - l) * (Nat.stirlingFirst n l : ℝ))
        = ((-1 : ℝ) ^ (n - l) * (-1 : ℝ) ^ (n - l)) *
            (((l - 1).factorial : ℝ) * (Nat.stirlingFirst n l : ℝ) / ((l : ℝ) ^ (k - 1))) := by
          ring
    _ = ((l - 1).factorial : ℝ) * (Nat.stirlingFirst n l : ℝ) / ((l : ℝ) ^ (k - 1)) := by
          rw [hsign, one_mul]

/-- Explicit evaluation formula
$\mathrm{bel}_n^{(k)}(x) = \sum_{l=1}^{n} \frac{x^l}{l^{k-1}} (l - 1)! \genfrac{[}{]}{0pt}{}{n}{l}$
for all $k \in \mathbb{Z}$, $n \in \mathbb{N}$, and $x \in \mathbb{R}$. -/
@[grind =] theorem eval_polyBellSecond (k : ℤ) (n : ℕ) (x : ℝ) :
    (polyBellSecond k n).eval x =
      ∑ l ∈ Finset.Icc 1 n,
        (x ^ l / ((l : ℝ) ^ (k - 1))) * ((l - 1).factorial : ℝ) * (Nat.stirlingFirst n l : ℝ) := by
  cases n with
  | zero => simp
  | succ m =>
    rw [polyBellSecond_eq_sum k (Nat.le_add_left 1 m), eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [eval_mul, eval_C, eval_pow, eval_X]
    ring

/-- Algebra evaluation formula for `Polynomial.polyBellSecond k n` over any commutative
$\mathbb{R}$-algebra $A$ and all $n \in \mathbb{N}$. -/
@[simp] theorem aeval_polyBellSecond {A : Type*} [CommRing A] [Algebra ℝ A] (k : ℤ) (x : A)
    (n : ℕ) :
    aeval x (polyBellSecond k n) =
      ∑ l ∈ Finset.Icc 1 n,
        algebraMap ℝ A
          (((l - 1).factorial : ℝ) * (Nat.stirlingFirst n l : ℝ) / ((l : ℝ) ^ (k - 1))) *
          x ^ l := by
  cases n with
  | zero => simp
  | succ m =>
    rw [polyBellSecond_eq_sum k (Nat.le_add_left 1 m), map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp

/-- Coefficient formula for `Polynomial.polyBellSecond k n` at degree $l$ for all $k \in \mathbb{Z}$
and $n, l \in \mathbb{N}$. -/
@[simp, grind =] theorem coeff_polyBellSecond (k : ℤ) (n l : ℕ) :
    (polyBellSecond k n).coeff l = if l = 0 then 0 else
      ((l - 1).factorial : ℝ) * (Nat.stirlingFirst n l : ℝ) / ((l : ℝ) ^ (k - 1)) := by
  cases n with
  | zero =>
    rw [polyBellSecond_zero, coeff_zero]
    split_ifs with hl
    · rfl
    · rw [Nat.stirlingFirst_eq_zero_of_lt (Nat.pos_of_ne_zero hl)]
      simp
  | succ m =>
    rw [polyBellSecond_eq_sum k (Nat.le_add_left 1 m), finsetSum_coeff]
    simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_Icc]
    split_ifs with hl h0
    · omega
    · rfl
    · rfl
    · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega : m + 1 < l)]
      simp

end Polynomial

/-- Explicit unsigned Stirling expansion
$\mathrm{bel}_n^{(k)} = \sum_{l=1}^{n} \frac{1}{l^{k-1}} (l - 1)! \genfrac{[}{]}{0pt}{}{n}{l}$
of the poly-Bell numbers of the second kind for all $k \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
theorem polyBellSecondNumber_eq_sum (k : ℤ) (n : ℕ) :
    polyBellSecondNumber k n =
      ∑ l ∈ Finset.Icc 1 n,
        (1 / ((l : ℝ) ^ (k - 1))) * ((l - 1).factorial : ℝ) * (Nat.stirlingFirst n l : ℝ) := by
  simpa using Polynomial.eval_polyBellSecond k n 1

/-! ### Specialization at index $k = 1$ to Bell polynomials of the second kind -/

namespace Polynomial
open _root_.Polynomial

/-- At index $k = 1$, the poly-Bell polynomials of the second kind reduce to the Bell polynomials
of the second kind up to sign: $\mathrm{bel}_n^{(1)}(X) = (-1)^{n-1} \mathrm{bel}_n(X)$ for all
$n \in \mathbb{N}$. -/
theorem polyBellSecond_one_left (n : ℕ) :
    polyBellSecond 1 n = (-1 : ℝ) ^ (n - 1) • bellSecond n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [polyBellSecond_eq_sum 1 (Nat.le_add_left 1 m), bellSecond_def, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl1, hln⟩ := Finset.mem_Icc.mp hl
    rw [sub_self, zpow_zero, div_one, Nat.signedStirlingFirst_def, ← smul_mul_assoc,
      Algebra.smul_def, algebraMap_eq, ← map_mul]
    push_cast
    have hsign : (-1 : ℝ) ^ (m + 1 - 1) * ((-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ (m + 1 - l)) = 1 := by
      rw [← pow_add, ← pow_add, show m + 1 - 1 + (l - 1 + (m + 1 - l)) = 2 * m by omega, pow_mul]
      norm_num
    congr 2
    calc
      ((l - 1).factorial : ℝ) * (Nat.stirlingFirst (m + 1) l : ℝ)
          = 1 * (((l - 1).factorial : ℝ) * (Nat.stirlingFirst (m + 1) l : ℝ)) := by ring
      _ = ((-1 : ℝ) ^ (m + 1 - 1) * ((-1 : ℝ) ^ (l - 1) * (-1 : ℝ) ^ (m + 1 - l))) *
            (((l - 1).factorial : ℝ) * (Nat.stirlingFirst (m + 1) l : ℝ)) := by rw [hsign]
      _ = (-1 : ℝ) ^ (m + 1 - 1) * ((-1 : ℝ) ^ (l - 1) * ((l - 1).factorial : ℝ) *
            ((-1 : ℝ) ^ (m + 1 - l) * (Nat.stirlingFirst (m + 1) l : ℝ))) := by ring

/-- Pointwise $k = 1$ reduction $\mathrm{bel}_n^{(1)}(x) = (-1)^{n-1} \mathrm{bel}_n(x)$ for all
$n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
theorem eval_polyBellSecond_one_left (n : ℕ) (x : ℝ) :
    (polyBellSecond 1 n).eval x = (-1 : ℝ) ^ (n - 1) * (bellSecond n).eval x := by
  rw [polyBellSecond_one_left, eval_smul, smul_eq_mul]

end Polynomial

/-- Number-level $k = 1$ reduction $\mathrm{bel}_n^{(1)} = (-1)^{n-1} \mathrm{bel}_n$ for all
$n \in \mathbb{N}$. -/
theorem polyBellSecondNumber_one_left (n : ℕ) :
    polyBellSecondNumber 1 n = (-1 : ℝ) ^ (n - 1) * bellSecondNumber n := by
  simpa using Polynomial.eval_polyBellSecond_one_left n 1

namespace PowerSeries
open _root_.PowerSeries

/-- Formal $k = 1$ generating-series reduction
$\mathrm{Li}_1(-x \log(1 - X)) = -\log(1 + x \log(1 - X))$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem polylogSeries_one_subst_neg_C_mul_log_neg (x : ℝ) :
    (polylogSeries ℝ 1).subst (-C x * (log ℝ).subst (-X)) =
      -(log ℝ).subst (C x * (log ℝ).subst (-X)) := by
  have hG : HasSubst (-C x * (log ℝ).subst (-X)) := hasSubst_neg_C_mul_log_neg x
  have hnegX : HasSubst (-X : ℝ⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [polylogSeries_one ℝ, subst_neg_eq hG, subst_comp_subst_apply hnegX hG, subst_neg_eq hG,
    subst_X hG, neg_mul, neg_neg]

/-- Formal exponential generating series
$-\log(1 + x \log(1 - X)) = \sum_{n=0}^{\infty} \mathrm{bel}_n(x) (-1)^{n-1} \frac{X^n}{n!}$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem neg_log_subst_C_mul_log_neg (x : ℝ) :
    -(log ℝ).subst (C x * (log ℝ).subst (-X)) =
      mk fun n ↦ (Polynomial.bellSecond n).eval x * (-1 : ℝ) ^ (n - 1) / (n.factorial : ℝ) := by
  rw [← polylogSeries_one_subst_neg_C_mul_log_neg x, polylogSeries_subst_neg_C_mul_log_neg_real]
  ext n
  rw [coeff_mk, coeff_mk, Polynomial.eval_polyBellSecond_one_left, mul_comm]

/-! ### Polylogarithm Stirling convolution and monomial inversion -/

section MonomialInversion

private lemma one_sub_exp_subst_neg_X_eq {A : Type*} [CommRing A] [Algebra ℚ A] :
    (1 - (exp A).subst (-X) : A⟦X⟧) = -((exp A - 1).subst (-X)) := by
  have hnegX : HasSubst (-X : A⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [subst_sub hnegX, subst_one_eq hnegX, neg_sub]

private lemma constantCoeff_one_sub_exp_subst_neg_X {A : Type*} [CommRing A] [Algebra ℚ A] :
    constantCoeff (1 - (exp A).subst (-X) : A⟦X⟧) = 0 := by
  have hnegX : constantCoeff (-X : A⟦X⟧) = 0 := by simp
  rw [map_sub, map_one, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hnegX,
    constantCoeff_exp, map_one, sub_self]

private lemma hasSubst_one_sub_exp_subst_neg_X {A : Type*} [CommRing A] [Algebra ℚ A] :
    HasSubst (1 - (exp A).subst (-X) : A⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' constantCoeff_one_sub_exp_subst_neg_X

private lemma neg_log_subst_neg_one_sub_exp_neg {A : Type*} [CommRing A] [Algebra ℚ A] :
    -(log A).subst (-(1 - (exp A).subst (-X) : A⟦X⟧)) = X := by
  have hnegX : HasSubst (-X : A⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [one_sub_exp_subst_neg_X_eq, neg_neg,
    ← subst_comp_subst_apply HasSubst.exp_sub_one hnegX, subst_log_exp_sub_one A, subst_X hnegX,
    neg_neg]

/-- Universal algebra polylogarithm Stirling-convolution generating series
$\mathrm{Li}_k(x X) = \sum_{n=1}^{\infty} \left(\sum_{l=1}^{n} (-1)^{n-l} \mathrm{bel}_l^{(k)}(x)
S_2(n, l)\right) \frac{X^n}{n!}$ in $A\llbracket X \rrbracket$ over any commutative
$\mathbb{R}$-algebra $A$. -/
theorem polylogSeries_rescale_eq_mk_sum_polyBellSecond_aeval
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (k : ℤ) (x : A) :
    rescale x (polylogSeries A k) =
      mk fun n ↦ if n = 0 then 0 else
        ((n.factorial : ℝ)⁻¹ : ℝ) •
          ∑ l ∈ Finset.Icc 1 n,
            (-1 : A) ^ (n - l) * Polynomial.aeval x (Polynomial.polyBellSecond k l) *
              (Nat.stirlingSecond n l : A) := by
  let E : A⟦X⟧ := 1 - (exp A).subst (-X)
  have hE : HasSubst E := hasSubst_one_sub_exp_subst_neg_X
  have hE0 : constantCoeff E = 0 := constantCoeff_one_sub_exp_subst_neg_X
  have hG : HasSubst (-C x * (log A).subst (-X)) := hasSubst_neg_C_mul_log_neg x
  have hnegX : HasSubst (-X : A⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
  have hcomp :
      PowerSeries.subst E ((polylogSeries A k).subst (-C x * (log A).subst (-X))) =
        rescale x (polylogSeries A k) := by
    rw [subst_comp_subst_apply hG hE, subst_mul hE, subst_neg_eq hE, subst_C,
      subst_comp_subst_apply hnegX hE, subst_neg_eq hE, subst_X hE, neg_mul, ← mul_neg,
      neg_log_subst_neg_one_sub_exp_neg, show (MvPowerSeries.C x : A⟦X⟧) = C x from rfl,
      ← smul_eq_C_mul, ← rescale_eq_subst]
  rw [← hcomp]
  ext n
  cases n with
  | zero =>
    have h0 : constantCoeff ((polylogSeries A k).subst (-C x * (log A).subst (-X))) = 0 := by
      rw [constantCoeff_eq,
        constantCoeff_subst_of_constantCoeff_zero (constantCoeff_neg_C_mul_log_neg x),
        constantCoeff_polylogSeries, map_zero]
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
        (-1 : A) ^ (m + 1 - l) * coeff (m + 1) ((exp A - 1) ^ l) := by
      have hsub_eq : (exp A - 1).subst (-X) = rescale (-1 : A) (exp A - 1) := by
        rw [(by simp : (-X : A⟦X⟧) = (-1 : A) • X), ← rescale_eq_subst]
      dsimp [E]
      rw [one_sub_exp_subst_neg_X_eq, hsub_eq, neg_eq_neg_one_mul, mul_pow,
        show (-1 : A⟦X⟧) = C (-1 : A) by simp, ← map_pow, coeff_C_mul, ← map_pow, coeff_rescale,
        ← mul_assoc, neg_one_pow_mul_neg_one_pow hln]
    have hrat : ∀ q : ℚ, algebraMap ℚ A q = algebraMap ℝ A (algebraMap ℚ ℝ q) := fun q ↦
      (RingHom.map_rat_algebraMap (algebraMap ℝ A) q).symm
    rw [polylogSeries_subst_neg_C_mul_log_neg, coeff_mk, hEpow,
      exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_smul, coeff_stirlingSecondPow,
      smul_eq_mul, hrat, ← map_natCast (algebraMap ℝ A) l.factorial,
      ← map_natCast (algebraMap ℝ A) (Nat.stirlingSecond (m + 1) l)]
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_div, Rat.cast_natCast]
    have hcalc :
        algebraMap ℝ A ((l.factorial : ℝ)⁻¹) * Polynomial.aeval x (Polynomial.polyBellSecond k l) *
          ((-1 : A) ^ (m + 1 - l) * (algebraMap ℝ A (l.factorial : ℝ) *
            algebraMap ℝ A ((Nat.stirlingSecond (m + 1) l : ℝ) / ((m + 1).factorial : ℝ)))) =
          algebraMap ℝ A (((l.factorial : ℝ)⁻¹ * (l.factorial : ℝ)) *
            (((m + 1).factorial : ℝ)⁻¹)) *
            ((-1 : A) ^ (m + 1 - l) * Polynomial.aeval x (Polynomial.polyBellSecond k l) *
              algebraMap ℝ A (Nat.stirlingSecond (m + 1) l : ℝ)) := by
      rw [div_eq_mul_inv]
      simp only [map_mul]
      ring
    rw [hcalc, inv_mul_cancel₀ hl0, one_mul]

/-- Real polylogarithm Stirling-convolution generating series
$\mathrm{Li}_k(x X) = \sum_{n=1}^{\infty} \left(\sum_{l=1}^{n} (-1)^{n-l} \mathrm{bel}_l^{(k)}(x)
S_2(n, l)\right) \frac{X^n}{n!}$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem polylogSeries_rescale_eq_mk_sum_polyBellSecond (k : ℤ) (x : ℝ) :
    rescale x (polylogSeries ℝ k) =
      mk fun n ↦ if n = 0 then 0 else
        (∑ l ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (n - l) * (Polynomial.polyBellSecond k l).eval x *
            (Nat.stirlingSecond n l : ℝ)) / (n.factorial : ℝ) := by
  refine (polylogSeries_rescale_eq_mk_sum_polyBellSecond_aeval k x).trans (ext fun n ↦ ?_)
  rw [coeff_mk, coeff_mk]
  split_ifs with hn
  · rfl
  · rw [smul_eq_mul, div_eq_inv_mul]
    simp_rw [Polynomial.coe_aeval_eq_eval]

end MonomialInversion

end PowerSeries

/-- Coefficient identity
$\frac{x^n}{n^k} = \frac{1}{n!} \sum_{l=1}^{n} (-1)^{n-l} \mathrm{bel}_l^{(k)}(x) S_2(n, l)$
for all $k \in \mathbb{Z}$, $x \in \mathbb{R}$, and $n \ge 1$. -/
theorem div_zpow_eq_inv_factorial_mul_sum_eval_polyBellSecond (k : ℤ) (x : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    x ^ n / ((n : ℝ) ^ k) =
      (1 / (n.factorial : ℝ)) *
        ∑ l ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (n - l) * (Polynomial.polyBellSecond k l).eval x *
            (Nat.stirlingSecond n l : ℝ) := by
  have hc := congrArg (PowerSeries.coeff n)
    (PowerSeries.polylogSeries_rescale_eq_mk_sum_polyBellSecond k x)
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_polylogSeries_of_pos k hnpos,
    Algebra.algebraMap_self, RingHom.id_apply, PowerSeries.coeff_mk, ite_eq_right hn0] at hc
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hc

section
open _root_.Polynomial

/-- Polynomial monomial inversion identity
$X^n = \frac{n^{k-1}}{(n - 1)!} \sum_{l=1}^{n} (-1)^{n-l} \mathrm{bel}_l^{(k)}(X) S_2(n, l)$ in
$\mathbb{R}[X]$ for all $k \in \mathbb{Z}$ and $n \ge 1$. -/
theorem Polynomial.X_pow_eq_zpow_div_factorial_smul_sum_polyBellSecond (k : ℤ) {n : ℕ}
    (hn : 1 ≤ n) :
    (X : ℝ[X]) ^ n =
      (((n : ℝ) ^ (k - 1)) / ((n - 1).factorial : ℝ)) •
        ∑ l ∈ Finset.Icc 1 n,
          (-1 : ℝ[X]) ^ (n - l) * Polynomial.polyBellSecond k l *
            C (Nat.stirlingSecond n l : ℝ) := by
  have hc := congrArg (PowerSeries.coeff n)
    (PowerSeries.polylogSeries_rescale_eq_mk_sum_polyBellSecond_aeval k (Polynomial.X : ℝ[X]))
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_polylogSeries_of_pos k hnpos,
    PowerSeries.coeff_mk, ite_eq_right hn0] at hc
  have hsum :
      ∑ l ∈ Finset.Icc 1 n,
        (-1 : ℝ[X]) ^ (n - l) * Polynomial.aeval (X : ℝ[X]) (Polynomial.polyBellSecond k l) *
          (Nat.stirlingSecond n l : ℝ[X]) =
      ∑ l ∈ Finset.Icc 1 n,
        (-1 : ℝ[X]) ^ (n - l) * Polynomial.polyBellSecond k l *
          C (Nat.stirlingSecond n l : ℝ) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [Polynomial.aeval_X_left_apply, C_eq_natCast]
  rw [hsum, mul_comm, ← Algebra.smul_def] at hc
  have hscale := congrArg (fun p : ℝ[X] ↦ ((n : ℝ) ^ k) • p) hc
  rw [smul_smul, smul_smul] at hscale
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m] at hscale ⊢
  rw [Nat.add_sub_cancel]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hmfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hzk : ((m + 1 : ℕ) : ℝ) ^ k ≠ 0 := zpow_ne_zero k hm1
  have h1 : ((m + 1 : ℕ) : ℝ) ^ k * (1 / (((m + 1 : ℕ) : ℝ) ^ k)) = 1 := by
    field_simp [hzk]
  have h2 : ((m + 1 : ℕ) : ℝ) ^ k * (((m + 1).factorial : ℝ)⁻¹) =
      (((m + 1 : ℕ) : ℝ) ^ (k - 1)) / (m.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, zpow_sub_one₀ hm1]
    field_simp [hm1, hmfac]
  rwa [h1, one_smul, h2] at hscale

end

/-- Monomial inversion identity
$x^n = \frac{n^{k-1}}{(n - 1)!} \sum_{l=1}^{n} (-1)^{n-l} \mathrm{bel}_l^{(k)}(x) S_2(n, l)$ for
all $k \in \mathbb{Z}$, $x \in \mathbb{R}$, and $n \ge 1$. -/
theorem pow_eq_zpow_div_factorial_mul_sum_eval_polyBellSecond (k : ℤ) (x : ℝ) {n : ℕ}
    (hn : 1 ≤ n) :
    x ^ n =
      (((n : ℝ) ^ (k - 1)) / ((n - 1).factorial : ℝ)) *
        ∑ l ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (n - l) * (Polynomial.polyBellSecond k l).eval x *
            (Nat.stirlingSecond n l : ℝ) := by
  have h := congrArg (Polynomial.eval x)
    (Polynomial.X_pow_eq_zpow_div_factorial_smul_sum_polyBellSecond k hn)
  simpa [Polynomial.eval_smul, Polynomial.eval_finsetSum, smul_eq_mul] using h

/-- Unit specialization
$1 = \frac{n^{k-1}}{(n - 1)!} \sum_{l=1}^{n} (-1)^{n-l} \mathrm{bel}_l^{(k)} S_2(n, l)$ for all
$k \in \mathbb{Z}$ and $n \ge 1$. -/
theorem one_eq_zpow_div_factorial_mul_sum_polyBellSecondNumber (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) =
      (((n : ℝ) ^ (k - 1)) / ((n - 1).factorial : ℝ)) *
        ∑ l ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ (n - l) * polyBellSecondNumber k l * (Nat.stirlingSecond n l : ℝ) := by
  simpa using pow_eq_zpow_div_factorial_mul_sum_eval_polyBellSecond k 1 hn

end Papers.arxiv_2106_14751
