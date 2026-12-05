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
# Degenerate Bell Numbers and Polynomials of the Second Kind

Formal power-series generating identities, mutual compositional inversions, explicit degenerate
Stirling expansions, polynomial inversion formulas, and iterated Stirling orthogonality relations
for the degenerate Bell numbers $\mathrm{bel}_{n, \lambda}$ and degenerate Bell polynomials
$\mathrm{bel}_{n, \lambda}(x)$ of the second kind introduced in Section 3 of Kim, Dolgy, Kim, Lee,
and Kim (`arXiv:2106.14751v1`).

## Main declarations

- `PowerSeries.degExp_one_subst_degExp_sub_one_sub_one`: centered exponential generating series
  $e_\lambda(e_\lambda(t) - 1) - 1 = \sum_{n=1}^{\infty} \mathrm{Bel}_{n, \lambda} \frac{t^n}{n!}$.
- `PowerSeries.subst_degLogOneAdd_degLogOneAdd_degExp_degExp_sub_one`,
  `PowerSeries.subst_degExp_degExp_sub_one_degLogOneAdd_degLogOneAdd`: mutual formal compositional
  inverseness between $e_\lambda(e_\lambda(t) - 1) - 1$ and
  $\log_\lambda(1 + \log_\lambda(1 + t))$ for $\lambda \neq 0$.
- `degBellSecondNumber`, `degBellSecondNumber_zero_left`,
  `PowerSeries.degLogOneAdd_subst_degLogOneAdd`, `degBellSecondNumber_eq_sum`: degenerate Bell
  numbers of the second kind $\mathrm{bel}_{n, \lambda}$, their $\lambda = 0$ specialization,
  their exponential generating series, and their degenerate Stirling expansion of the first kind.
- `Polynomial.degBellSecond`, `Polynomial.degBellSecond_zero_left`,
  `Polynomial.eval_degBellSecond_one`, `PowerSeries.degLogOneAdd_subst_C_mul_degLogOneAdd`,
  `PowerSeries.degLogOneAdd_subst_X_mul_degLogOneAdd`,
  `PowerSeries.degLogOneAdd_subst_C_mul_degLogOneAdd_real`: degenerate Bell polynomials of the
  second kind $\mathrm{bel}_{n, \lambda}(X) \in \mathbb{R}[X]$ (specializing to $\mathrm{bel}_n(X)$
  at $\lambda = 0$) and their exponential generating series
  $\log_\lambda(1 + x \log_\lambda(1 + t))$ over arbitrary commutative $\mathbb{Q}$- and
  $\mathbb{R}$-algebras.
- `PowerSeries.degLogOneAdd_rescale`, `PowerSeries.degLogOneAdd_rescale_eq_mk_sum_degBellSecond`,
  `Polynomial.pow_mul_degenerateDescFactorial_smul_X_pow_eq_sum_degBellSecond`,
  `pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond`,
  `pow_mul_degenerateDescFactorial_eq_sum_degBellSecondNumber`,
  `pow_eq_inv_mul_sum_eval_degBellSecond`: monomial inversion identities expressing
  $\lambda^{n-1} (1)_{n, 1/\lambda} x^n$ and $x^n$ in terms of $\mathrm{bel}_{k, \lambda}(x)$ and
  $S_{2, \lambda}(n, k)$ for $\lambda \neq 0$.
- `degBellSecond_theorem6_typo_counterexample`, `not_exists_scalar_degBellSecond_at_pole`:
  concrete parameter evaluations illustrating the statement discrepancy and pole locus in
  Theorem 6.
- `sum_sum_degBellSecondNumber_mul_degStirlingSecond_eq_ite`,
  `sum_sum_degBellSecondNumber_mul_degStirlingSecond`: iterated degenerate Stirling orthogonality
  relation $\sum_{j=1}^{n} \sum_{k=1}^{j} \mathrm{bel}_{k, \lambda} S_{2, \lambda}(j, k)
  S_{2, \lambda}(n, j) = 0$ for $\lambda \neq 0$ and $n \ge 2$.

## Source correspondence

Source file: `main.tex` (Section 3, lines 251--328):

- Eq. (26): `PowerSeries.degExp_one_subst_degExp_sub_one_sub_one`.
- Eq. (27): `PowerSeries.subst_degLogOneAdd_degLogOneAdd_degExp_degExp_sub_one`,
  `PowerSeries.subst_degExp_degExp_sub_one_degLogOneAdd_degLogOneAdd`.
- Eq. (28): `degBellSecondNumber`, `degBellSecondNumber_def`, `degBellSecondNumber_zero`,
  `degBellSecondNumber_one`, `degBellSecondNumber_zero_left`,
  `PowerSeries.degLogOneAdd_subst_degLogOneAdd`,
  `PowerSeries.degLogOneAdd_subst_degLogOneAdd_real`.
- Eq. (29) and Theorem 5: `degBellSecondNumber_eq_sum`.
- Eq. (30): `Polynomial.degBellSecond`, `Polynomial.degBellSecond_def`,
  `Polynomial.degBellSecond_zero`, `Polynomial.degBellSecond_one`,
  `Polynomial.degBellSecond_zero_left`, `Polynomial.eval_degBellSecond`,
  `Polynomial.aeval_degBellSecond`, `Polynomial.coeff_degBellSecond`,
  `Polynomial.eval_degBellSecond_one`.
- Eqs. (31) and (32): `PowerSeries.degLogOneAdd_subst_C_mul_degLogOneAdd`,
  `PowerSeries.degLogOneAdd_subst_X_mul_degLogOneAdd`,
  `PowerSeries.degLogOneAdd_subst_C_mul_degLogOneAdd_real`.
- Eqs. (33) and (34): `PowerSeries.degLogOneAdd_rescale_eq_mk_sum_degBellSecond`,
  `PowerSeries.degLogOneAdd_rescale`.
- Theorem 6: `Polynomial.pow_mul_degenerateDescFactorial_smul_X_pow_eq_sum_degBellSecond`,
  `pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond`,
  `pow_mul_degenerateDescFactorial_eq_sum_degBellSecondNumber`,
  `pow_eq_inv_mul_sum_eval_degBellSecond`, `degBellSecond_theorem6_typo_counterexample`,
  `not_exists_scalar_degBellSecond_at_pole`.
- Eq. (35) and Theorem 7: `sum_sum_degBellSecondNumber_mul_degStirlingSecond_eq_ite`,
  `sum_sum_degBellSecondNumber_mul_degStirlingSecond`, `degBellSecondNumber_one`.

## Formalization notes

- **Theorem 6 (`main.tex`, line 307)**: The displayed equation reads
  $x^n = \frac{\lambda^{1-n}}{(1)_{n, 1/\lambda}} = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x)
  S_{2, \lambda}(n, k)$, where the second `=` is a typographical sign in place of multiplication
  and the zeros $\lambda \in \{1, \dots, n - 1\}$ of $(1)_{n, 1/\lambda}$ are not excluded; by
  contrast, line 311 states the multiplied $x = 1$ specialization
  $\lambda^{n-1} (1)_{n, 1/\lambda} = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda} S_{2, \lambda}(n, k)$
  directly.
  - `pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond` proves the cleared
    identity $\lambda^{n-1} (1)_{n, 1/\lambda} x^n = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x)
    S_{2, \lambda}(n, k)$ for all $\lambda \neq 0$, $x \in \mathbb{R}$, and $n \ge 1$ (with
    `pow_mul_degenerateDescFactorial_eq_sum_degBellSecondNumber` specializing to line 311 at
    $x = 1$).
  - `pow_eq_inv_mul_sum_eval_degBellSecond` proves the divided form
    $x^n = \frac{1}{\lambda^{n-1} (1)_{n, 1/\lambda}} \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x)
    S_{2, \lambda}(n, k)$ when $\lambda \neq 0$, $n \ge 1$, and
    $\lambda \notin \{1, \dots, n - 1\}$.
  - `degBellSecond_theorem6_typo_counterexample` evaluates the three expressions in line 307 at
    $\lambda = 3$, $n = 2$, $x = 1$ (where $(1)_{2, 1/3} = 2/3 \neq 0$), obtaining $1$, $1/2$, and
    $2$, respectively.
  - `not_exists_scalar_degBellSecond_at_pole` shows at $\lambda = 1$, $n = 2$, $x = 1$ that
    $(1)_{2, 1} = 0$ and $\sum_{k=1}^{2} \mathrm{bel}_{k, 1}(1) S_{2, 1}(2, k) = 0$, so no scalar
    multiple of the right-hand sum equals $1^2 = 1$.
-/

@[expose] public section

open Finset
open scoped Polynomial PowerSeries

namespace Papers.arxiv_2106_14751

/-! ### Compositional inversion of the centered degenerate Bell generating series -/

namespace PowerSeries
open _root_.PowerSeries

private lemma constantCoeff_subst_zero {A : Type*} [CommRing A] {F G : A⟦X⟧}
    (hF : constantCoeff F = 0) (hG : constantCoeff G = 0) :
    constantCoeff (F.subst G : A⟦X⟧) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum_range F hG 0, Finset.sum_range_one,
    pow_zero, coeff_one, ite_eq_left rfl, coeff_zero_eq_constantCoeff_apply, hF, zero_smul]

/-- Centered exponential generating series
$e_\lambda(e_\lambda(X) - 1) - 1 = \sum_{n=1}^{\infty} \mathrm{Bel}_{n, \lambda} \frac{X^n}{n!}$
of the degenerate Bell numbers in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem degExp_one_subst_degExp_sub_one_sub_one (lam : ℝ) :
    (degExp lam 1).subst (degExp lam 1 - 1) - 1 =
      mk fun n ↦ if n = 0 then 0 else degTouchardBellNumber lam n / (n.factorial : ℝ) := by
  ext n
  rw [map_sub, degExp_one_subst_degExp_sub_one, coeff_mk, coeff_mk, coeff_one]
  split_ifs with hn
  · subst hn; simp
  · simp

/-- Right compositional inverse identity
$\log_\lambda(1 + \log_\lambda(1 + (e_\lambda(e_\lambda(X) - 1) - 1))) = X$
in $A\llbracket X \rrbracket$ for $\lambda \neq 0$. -/
theorem subst_degLogOneAdd_degLogOneAdd_degExp_degExp_sub_one
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] {lam : ℝ} (hlam : lam ≠ 0) :
    PowerSeries.subst
      ((degExp (algebraMap ℝ A lam) 1).subst (degExp (algebraMap ℝ A lam) 1 - 1) - 1 : A⟦X⟧)
      ((degLogOneAdd A lam).subst (degLogOneAdd A lam)) = X := by
  let L : A⟦X⟧ := degLogOneAdd A lam
  let E : A⟦X⟧ := degExp (algebraMap ℝ A lam) 1 - 1
  have hL : HasSubst L := hasSubst_degLogOneAdd lam
  have hE0 : constantCoeff E = 0 := by simp [E]
  have hE : HasSubst E := HasSubst.of_constantCoeff_zero' hE0
  have hEE_eq : ((degExp (algebraMap ℝ A lam) 1).subst E - 1 : A⟦X⟧) = (E.subst E : A⟦X⟧) := by
    rw [subst_sub hE, subst_one]
  have hEE : HasSubst (E.subst E : A⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_subst_zero hE0 hE0)
  change PowerSeries.subst ((degExp (algebraMap ℝ A lam) 1).subst E - 1 : A⟦X⟧) (L.subst L) = X
  rw [hEE_eq, subst_comp_subst_apply hL hEE L, ← subst_comp_subst_apply hE hE L]
  dsimp only [L, E]
  rw [subst_degLogOneAdd_degExp_sub_one hlam, subst_X hE, subst_degLogOneAdd_degExp_sub_one hlam]

/-- Left compositional inverse identity
$e_\lambda(e_\lambda(\log_\lambda(1 + \log_\lambda(1 + X))) - 1) - 1 = X$
in $A\llbracket X \rrbracket$ for $\lambda \neq 0$. -/
theorem subst_degExp_degExp_sub_one_degLogOneAdd_degLogOneAdd
    {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] {lam : ℝ} (hlam : lam ≠ 0) :
    PowerSeries.subst ((degLogOneAdd A lam).subst (degLogOneAdd A lam) : A⟦X⟧)
      ((degExp (algebraMap ℝ A lam) 1).subst (degExp (algebraMap ℝ A lam) 1 - 1) - 1) = X := by
  let L : A⟦X⟧ := degLogOneAdd A lam
  let E : A⟦X⟧ := degExp (algebraMap ℝ A lam) 1 - 1
  have hL0 : constantCoeff L = 0 := constantCoeff_degLogOneAdd lam
  have hL : HasSubst L := hasSubst_degLogOneAdd lam
  have hE0 : constantCoeff E = 0 := by simp [E]
  have hE : HasSubst E := HasSubst.of_constantCoeff_zero' hE0
  have hEE_eq : ((degExp (algebraMap ℝ A lam) 1).subst E - 1 : A⟦X⟧) = (E.subst E : A⟦X⟧) := by
    rw [subst_sub hE, subst_one]
  have hLL : HasSubst (L.subst L : A⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (constantCoeff_subst_zero hL0 hL0)
  change PowerSeries.subst (L.subst L : A⟦X⟧) ((degExp (algebraMap ℝ A lam) 1).subst E - 1) = X
  rw [hEE_eq, subst_comp_subst_apply hE hLL E, ← subst_comp_subst_apply hL hL E]
  dsimp only [L, E]
  rw [subst_degExp_sub_one_degLogOneAdd hlam, subst_X hL, subst_degExp_sub_one_degLogOneAdd hlam]

end PowerSeries

/-! ### Degenerate Bell numbers of the second kind -/

/-- The $n$-th degenerate Bell number of the second kind $\mathrm{bel}_{n, \lambda}$, defined as
$n! [X^n] \log_\lambda(1 + \log_\lambda(1 + X))$ (with $\mathrm{bel}_{n, 0} = \mathrm{bel}_n$). -/
noncomputable def degBellSecondNumber (lam : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n ((PowerSeries.degLogOneAdd ℝ lam).subst (PowerSeries.degLogOneAdd ℝ lam))

/-- Unfolding identity for `degBellSecondNumber`. -/
theorem degBellSecondNumber_def (lam : ℝ) (n : ℕ) :
    degBellSecondNumber lam n = (n.factorial : ℝ) * PowerSeries.coeff n
      ((PowerSeries.degLogOneAdd ℝ lam).subst (PowerSeries.degLogOneAdd ℝ lam)) := rfl

@[simp, grind =] theorem degBellSecondNumber_zero (lam : ℝ) : degBellSecondNumber lam 0 = 0 := by
  rw [degBellSecondNumber_def, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_subst_zero (PowerSeries.constantCoeff_degLogOneAdd lam)
      (PowerSeries.constantCoeff_degLogOneAdd lam),
    mul_zero]

/-- Degree-1 evaluation $\mathrm{bel}_{1, \lambda} = 1$ for all $\lambda \in \mathbb{R}$. -/
@[simp, grind =] theorem degBellSecondNumber_one (lam : ℝ) : degBellSecondNumber lam 1 = 1 := by
  rw [degBellSecondNumber_def,
    PowerSeries.coeff_one_subst (PowerSeries.constantCoeff_degLogOneAdd lam),
    PowerSeries.coeff_degLogOneAdd_one]
  simp

/-- At $\lambda = 0$, `degBellSecondNumber 0 n` specializes to `bellSecondNumber n`. -/
@[simp] theorem degBellSecondNumber_zero_left (n : ℕ) :
    degBellSecondNumber 0 n = bellSecondNumber n := by
  rw [degBellSecondNumber_def, bellSecondNumber_def, PowerSeries.degLogOneAdd_zero_left_eq_log]

namespace PowerSeries
open _root_.PowerSeries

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

/-- Exponential generating series
$\log_\lambda(1 + \log_\lambda(1 + X)) = \sum_{n=0}^{\infty} \mathrm{bel}_{n, \lambda}
\frac{X^n}{n!}$ of the degenerate Bell numbers of the second kind in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem degLogOneAdd_subst_degLogOneAdd_real (lam : ℝ) :
    (degLogOneAdd ℝ lam).subst (degLogOneAdd ℝ lam) =
      mk fun n ↦ degBellSecondNumber lam n / (n.factorial : ℝ) := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [coeff_mk, degBellSecondNumber_def, mul_div_cancel_left₀ _ hn]

/-- Exponential generating series
$\log_\lambda(1 + \log_\lambda(1 + X)) = \sum_{n=0}^{\infty} \mathrm{bel}_{n, \lambda}
\frac{X^n}{n!}$ of the degenerate Bell numbers of the second kind in
$A\llbracket X \rrbracket$. -/
theorem degLogOneAdd_subst_degLogOneAdd {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (lam : ℝ) :
    (degLogOneAdd A lam).subst (degLogOneAdd A lam) =
      mk fun n ↦ algebraMap ℝ A (degBellSecondNumber lam n / (n.factorial : ℝ)) := by
  have h := congrArg (map (algebraMap ℝ A)) (degLogOneAdd_subst_degLogOneAdd_real lam)
  have hmap : map (algebraMap ℝ A) (degLogOneAdd ℝ lam) = degLogOneAdd A lam := by
    simpa using map_degLogOneAdd (Algebra.ofId ℝ A) lam
  rw [map_subst_of_constantCoeff_zero (algebraMap ℝ A) _ _ (constantCoeff_degLogOneAdd lam),
    hmap] at h
  exact h.trans (ext fun n ↦ by rw [coeff_map, coeff_mk, coeff_mk])

end PowerSeries

/-- Explicit degenerate Stirling expansion
$\mathrm{bel}_{n, \lambda} = \sum_{k=1}^{n} \lambda^{k-1} (1)_{k, 1/\lambda} S_{1, \lambda}(n, k)$
for $\lambda \neq 0$ and $n \ge 1$. -/
theorem degBellSecondNumber_eq_sum {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    degBellSecondNumber lam n =
      ∑ k ∈ Finset.Icc 1 n,
        lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k * degLogStirlingFirst lam n k := by
  have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [degBellSecondNumber_def,
    PowerSeries.coeff_subst_eq_sum_Icc _ _ (PowerSeries.constantCoeff_degLogOneAdd lam) hn,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : 0 < k := by grind
  have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [PowerSeries.coeff_degLogOneAdd_of_pos hlam hk_pos,
    PowerSeries.coeff_degLogOneAdd_pow (A := ℝ) lam k n]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  field_simp [hn_fac, hk_fac]

/-! ### Degenerate Bell polynomials of the second kind -/

namespace Polynomial
open _root_.Polynomial

/-- The $n$-th degenerate Bell polynomial of the second kind
$\mathrm{bel}_{n, \lambda}(X) = \sum_{k=1}^{n} \lambda^{k-1} (1)_{k, 1/\lambda}
S_{1, \lambda}(n, k) X^k \in \mathbb{R}[X]$ for $\lambda \neq 0$, extended continuously at
$\lambda = 0$ by $\mathrm{bel}_n(X)$. -/
noncomputable def degBellSecond (lam : ℝ) (n : ℕ) : ℝ[X] :=
  if lam = 0 then bellSecond n else
    ∑ k ∈ Finset.Icc 1 n,
      C (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k * degLogStirlingFirst lam n k) *
        X ^ k

/-- Unfolding identity for `Polynomial.degBellSecond`. -/
theorem degBellSecond_def (lam : ℝ) (n : ℕ) :
    degBellSecond lam n = if lam = 0 then bellSecond n else
      ∑ k ∈ Finset.Icc 1 n,
        C (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k *
          degLogStirlingFirst lam n k) * X ^ k := rfl

@[simp, grind =] theorem degBellSecond_zero_left (n : ℕ) :
    degBellSecond 0 n = bellSecond n := by simp [degBellSecond_def]

/-- Sum formula for `Polynomial.degBellSecond lam n` when $\lambda \neq 0$. -/
theorem degBellSecond_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degBellSecond lam n = ∑ k ∈ Finset.Icc 1 n,
      C (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k *
        degLogStirlingFirst lam n k) * X ^ k := by simp [degBellSecond_def, hlam]

@[simp, grind =] theorem degBellSecond_zero (lam : ℝ) : degBellSecond lam 0 = 0 := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · simp [degBellSecond_of_ne_zero hlam]

@[simp, grind =] theorem degBellSecond_one (lam : ℝ) : degBellSecond lam 1 = X := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · simp [degBellSecond_of_ne_zero hlam, degLogStirlingFirst_self]

/-- Evaluation of `Polynomial.degBellSecond` at $x \in \mathbb{R}$ when $\lambda \neq 0$. -/
@[grind =] theorem eval_degBellSecond {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) (x : ℝ) :
    (degBellSecond lam n).eval x = ∑ k ∈ Finset.Icc 1 n,
      lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k *
        degLogStirlingFirst lam n k * x ^ k := by
  simp [degBellSecond_of_ne_zero hlam, eval_finsetSum]

/-- Algebra evaluation of `Polynomial.degBellSecond` over $A$ when $\lambda \neq 0$. -/
@[simp] theorem aeval_degBellSecond {A : Type*} [CommRing A] [Algebra ℝ A]
    {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) (x : A) :
    aeval x (degBellSecond lam n) = ∑ k ∈ Finset.Icc 1 n,
      algebraMap ℝ A (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k *
        degLogStirlingFirst lam n k) * x ^ k := by
  simp [degBellSecond_of_ne_zero hlam, map_sum]

/-- Coefficient formula for `Polynomial.degBellSecond` when $\lambda \neq 0$. -/
@[simp, grind =] theorem coeff_degBellSecond {lam : ℝ} (hlam : lam ≠ 0) (n k : ℕ) :
    (degBellSecond lam n).coeff k = if k = 0 then 0 else
      lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k * degLogStirlingFirst lam n k := by
  rw [degBellSecond_of_ne_zero hlam, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_Icc]
  split_ifs with h1 h2 h2
  · omega
  · rfl
  · rfl
  · rw [degLogStirlingFirst_eq_zero_of_lt lam (by omega : n < k), mul_zero]

/-- Evaluating `Polynomial.degBellSecond lam n` at $1$ recovers `degBellSecondNumber lam n` for
all $\lambda \in \mathbb{R}$. -/
@[simp, grind =] theorem eval_degBellSecond_one (lam : ℝ) (n : ℕ) :
    (degBellSecond lam n).eval 1 = degBellSecondNumber lam n := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [eval_degBellSecond hlam, degBellSecondNumber_eq_sum hlam hn]
      simp

end Polynomial

namespace PowerSeries
open _root_.PowerSeries

/-- Exponential generating series
$\log_\lambda(1 + x \log_\lambda(1 + X)) = \sum_{n=0}^{\infty} \mathrm{bel}_{n, \lambda}(x)
\frac{X^n}{n!}$ in $A\llbracket X \rrbracket$. -/
theorem degLogOneAdd_subst_C_mul_degLogOneAdd {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (lam : ℝ) (x : A) :
    (degLogOneAdd A lam).subst (C x * degLogOneAdd A lam) = mk fun n ↦
      ((n.factorial : ℝ)⁻¹ : ℝ) • Polynomial.aeval x (Polynomial.degBellSecond lam n) := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa [degLogOneAdd_zero_left_eq_log] using log_subst_C_mul_log x
  · have hG0 : constantCoeff (C x * degLogOneAdd A lam) = 0 := by simp
    ext n
    rw [coeff_mk]
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [coeff_zero_eq_constantCoeff_apply,
        constantCoeff_subst_zero (constantCoeff_degLogOneAdd lam) hG0]
      simp
    · have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [coeff_subst_eq_sum_Icc _ _ hG0 hn, Polynomial.aeval_degBellSecond hlam, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_pos : 0 < k := by grind
      have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [mul_pow, ← map_pow, coeff_C_mul, coeff_degLogOneAdd_of_pos hlam hk_pos,
        coeff_degLogOneAdd_pow lam k n, Algebra.smul_def]
      have hcomm : algebraMap ℝ A
            (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k / (k.factorial : ℝ)) *
          (x ^ k * algebraMap ℝ A
            ((k.factorial : ℝ) * degLogStirlingFirst lam n k / (n.factorial : ℝ))) =
          algebraMap ℝ A
            ((n.factorial : ℝ)⁻¹ *
              (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k *
                degLogStirlingFirst lam n k)) * x ^ k := by
        have hscalar :
            (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k / (k.factorial : ℝ)) *
              ((k.factorial : ℝ) * degLogStirlingFirst lam n k / (n.factorial : ℝ)) =
            (n.factorial : ℝ)⁻¹ *
              (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k *
                degLogStirlingFirst lam n k) := by
          field_simp [hn_fac, hk_fac]
        calc algebraMap ℝ A
                (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k / (k.factorial : ℝ)) *
              (x ^ k * algebraMap ℝ A
                ((k.factorial : ℝ) * degLogStirlingFirst lam n k / (n.factorial : ℝ)))
            = (algebraMap ℝ A
                (lam ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k / (k.factorial : ℝ)) *
              algebraMap ℝ A
                ((k.factorial : ℝ) * degLogStirlingFirst lam n k / (n.factorial : ℝ))) * x ^ k := by
                ring
          _ = algebraMap ℝ A _ * x ^ k := by rw [← map_mul, hscalar]
      rw [hcomm, map_mul, mul_assoc]

/-- Polynomial exponential generating series
$\log_\lambda(1 + X \log_\lambda(1 + t)) = \sum_{n=0}^{\infty} \mathrm{bel}_{n, \lambda}(X)
\frac{t^n}{n!}$ in $\mathbb{R}[X]\llbracket X \rrbracket$. -/
theorem degLogOneAdd_subst_X_mul_degLogOneAdd (lam : ℝ) :
    (degLogOneAdd ℝ[X] lam).subst (C Polynomial.X * degLogOneAdd ℝ[X] lam) =
      mk fun n ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • Polynomial.degBellSecond lam n := by
  simpa [Polynomial.aeval_X_left_apply] using
    degLogOneAdd_subst_C_mul_degLogOneAdd (A := ℝ[X]) lam Polynomial.X

/-- Real-coefficient exponential generating series
$\log_\lambda(1 + x \log_\lambda(1 + X)) = \sum_{n=0}^{\infty} \mathrm{bel}_{n, \lambda}(x)
\frac{X^n}{n!}$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem degLogOneAdd_subst_C_mul_degLogOneAdd_real (lam x : ℝ) :
    (degLogOneAdd ℝ lam).subst (C x * degLogOneAdd ℝ lam) =
      mk fun n ↦ (Polynomial.degBellSecond lam n).eval x / (n.factorial : ℝ) := by
  refine (degLogOneAdd_subst_C_mul_degLogOneAdd (A := ℝ) lam x).trans (ext fun n ↦ ?_)
  rw [coeff_mk, coeff_mk, Polynomial.coe_aeval_eq_eval, smul_eq_mul, div_eq_inv_mul]

/-! ### Monomial inversion via degenerate Stirling numbers of the second kind -/

/-- Rescaled degenerate logarithm series
$\log_\lambda(1 + x X) = \sum_{n=1}^{\infty} \lambda^{n-1} (1)_{n, 1/\lambda} x^n \frac{X^n}{n!}$
in $\mathbb{R}\llbracket X \rrbracket$ for $\lambda \neq 0$. -/
theorem degLogOneAdd_rescale {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    rescale x (degLogOneAdd ℝ lam) =
      mk fun n ↦ if n = 0 then 0 else
        lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n * x ^ n / (n.factorial : ℝ) := by
  ext n
  rw [coeff_rescale, coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_degLogOneAdd_succ hlam, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel,
      Algebra.algebraMap_self, RingHom.id_apply]
    ring

/-- Expansion of the rescaled degenerate logarithm series
$\log_\lambda(1 + x X) = \sum_{n=1}^{\infty} \left(\sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x)
S_{2, \lambda}(n, k)\right) \frac{X^n}{n!}$ in $\mathbb{R}\llbracket X \rrbracket$ for
$\lambda \neq 0$. -/
theorem degLogOneAdd_rescale_eq_mk_sum_degBellSecond {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    rescale x (degLogOneAdd ℝ lam) =
      mk fun n ↦ if n = 0 then 0 else
        (∑ k ∈ Finset.Icc 1 n,
          (Polynomial.degBellSecond lam k).eval x * degStirlingSecond lam n k) /
            (n.factorial : ℝ) := by
  let E : ℝ⟦X⟧ := degExp lam 1 - 1
  have hE0 : constantCoeff E = 0 := by simp [E]
  have hE : HasSubst E := HasSubst.of_constantCoeff_zero' hE0
  have hG : HasSubst (C x * degLogOneAdd ℝ lam) := HasSubst.of_constantCoeff_zero' (by simp)
  have hsub := congrArg (fun F : ℝ⟦X⟧ ↦ F.subst E)
    (degLogOneAdd_subst_C_mul_degLogOneAdd_real lam x)
  rw [subst_comp_subst_apply hG hE, subst_mul hE, subst_C] at hsub
  have hLE : (degLogOneAdd ℝ lam).subst E = X := by
    simpa [E] using subst_degLogOneAdd_degExp_sub_one (A := ℝ) hlam
  rw [hLE, show (MvPowerSeries.C x : ℝ⟦X⟧) * X = x • X by
      change C x * X = x • X; rw [← smul_eq_C_mul],
    ← rescale_eq_subst] at hsub
  refine hsub.trans (ext fun n ↦ ?_)
  rw [coeff_mk]
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [ite_eq_left rfl, coeff_subst_eq_sum_range _ hE0 0, Finset.sum_range_one]
    simp
  · rw [ite_eq_right hn.ne', coeff_subst_eq_sum_Icc _ _ hE0 hn, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_fac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [coeff_mk]
    have hpow : coeff n (E ^ k) =
        (k.factorial : ℝ) * degStirlingSecond lam n k / (n.factorial : ℝ) := by
      simpa [E] using coeff_degExp_sub_one_pow (A := ℝ) lam k n
    rw [hpow]
    field_simp [hk_fac, hn_fac]

end PowerSeries

/-- Cleared-denominator monomial expansion
$\lambda^{n-1} (1)_{n, 1/\lambda} x^n = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x)
S_{2, \lambda}(n, k)$ for $\lambda \neq 0$, $x \in \mathbb{R}$, and $n \ge 1$. -/
theorem pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond
    {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n * x ^ n =
      ∑ k ∈ Finset.Icc 1 n,
        (Polynomial.degBellSecond lam k).eval x * degStirlingSecond lam n k := by
  have hn_pos : n ≠ 0 := by omega
  have hn_fac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc := congrArg (PowerSeries.coeff n)
    ((PowerSeries.degLogOneAdd_rescale hlam x).symm.trans
      (PowerSeries.degLogOneAdd_rescale_eq_mk_sum_degBellSecond hlam x))
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, ite_eq_right hn_pos, ite_eq_right hn_pos] at hc
  exact div_left_inj₀ hn_fac |>.mp hc

section
open _root_.Polynomial

/-- Polynomial monomial expansion
$\lambda^{n-1} (1)_{n, 1/\lambda} X^n = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(X)
S_{2, \lambda}(n, k)$ in $\mathbb{R}[X]$ for $\lambda \neq 0$ and $n \ge 1$. -/
theorem Polynomial.pow_mul_degenerateDescFactorial_smul_X_pow_eq_sum_degBellSecond
    {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    (lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n) • (X : ℝ[X]) ^ n =
      ∑ k ∈ Finset.Icc 1 n,
        Polynomial.degBellSecond lam k * C (degStirlingSecond lam n k) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_smul, eval_pow, eval_X, smul_eq_mul, eval_finsetSum]
  refine (pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond hlam x hn).trans ?_
  exact Finset.sum_congr rfl fun k _ ↦ by rw [eval_mul, eval_C]

end

/-- Specialization $\lambda^{n-1} (1)_{n, 1/\lambda} = \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}
S_{2, \lambda}(n, k)$ for $\lambda \neq 0$ and $n \ge 1$. -/
theorem pow_mul_degenerateDescFactorial_eq_sum_degBellSecondNumber
    {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n =
      ∑ k ∈ Finset.Icc 1 n, degBellSecondNumber lam k * degStirlingSecond lam n k := by
  simpa using pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond hlam 1 hn

/-- Divided monomial expansion
$x^n = \frac{1}{\lambda^{n-1} (1)_{n, 1/\lambda}} \sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x)
S_{2, \lambda}(n, k)$ for $\lambda \neq 0$, $n \ge 1$, and $\lambda \notin \{1, \dots, n - 1\}$. -/
theorem pow_eq_inv_mul_sum_eval_degBellSecond
    {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hpole : ∀ j ∈ Finset.Ico 1 n, lam ≠ (j : ℝ)) :
    x ^ n = 1 / (lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n) *
      ∑ k ∈ Finset.Icc 1 n,
        (Polynomial.degBellSecond lam k).eval x * degStirlingSecond lam n k := by
  have hdesc : degenerateDescFactorial (1 / lam) 1 n ≠ 0 :=
    (degenerateDescFactorial_inv_one_ne_zero_iff hlam n).mpr fun j hj1 hjn ↦
      hpole j (Finset.mem_Ico.mpr ⟨hj1, hjn⟩)
  have hc : lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n ≠ 0 :=
    mul_ne_zero (pow_ne_zero (n - 1) hlam) hdesc
  rw [← pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond hlam x hn]
  field_simp [hc]

/-- Concrete parameter check at $\lambda = 3$, $n = 2$, $x = 1$ (where $\lambda \neq 0$ and
$(1)_{2, 1/3} = 2/3 \neq 0$): the three quantities $x^n$, $\lambda^{1-n} / (1)_{n, 1/\lambda}$, and
$\sum_{k=1}^{n} \mathrm{bel}_{k, \lambda}(x) S_{2, \lambda}(n, k)$ equal $1$, $1/2$, and $2$,
respectively. -/
theorem degBellSecond_theorem6_typo_counterexample :
    (1 : ℝ) ^ 2 = 1 ∧
      (3 : ℝ) ^ (-1 : ℤ) / degenerateDescFactorial (1 / 3) 1 2 = 1 / 2 ∧
      ∑ k ∈ Finset.Icc 1 2,
        (Polynomial.degBellSecond 3 k).eval 1 * degStirlingSecond 3 2 k = 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [degenerateDescFactorial_two]
    norm_num
  · rw [← pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond
      (by norm_num : (3 : ℝ) ≠ 0) 1 (by omega : 1 ≤ 2), degenerateDescFactorial_two]
    norm_num

/-- At the pole $\lambda = 1$, $n = 2$, $x = 1$, both $(1)_{2, 1/\lambda}$ and
$\sum_{k=1}^{2} \mathrm{bel}_{k, 1}(1) S_{2, 1}(2, k)$ vanish, so no scalar $c \in \mathbb{R}$
satisfies $1^2 = c \sum_{k=1}^{2} \mathrm{bel}_{k, 1}(1) S_{2, 1}(2, k)$. -/
theorem not_exists_scalar_degBellSecond_at_pole :
    degenerateDescFactorial (1 / (1 : ℝ)) 1 2 = 0 ∧
      (∑ k ∈ Finset.Icc 1 2,
        (Polynomial.degBellSecond 1 k).eval 1 * degStirlingSecond 1 2 k = 0) ∧
      ¬ ∃ c : ℝ, (1 : ℝ) ^ 2 = c * ∑ k ∈ Finset.Icc 1 2,
        (Polynomial.degBellSecond 1 k).eval 1 * degStirlingSecond 1 2 k := by
  have hdesc : degenerateDescFactorial (1 / (1 : ℝ)) 1 2 = 0 := by
    rw [degenerateDescFactorial_two]
    norm_num
  have hsum : ∑ k ∈ Finset.Icc 1 2,
      (Polynomial.degBellSecond 1 k).eval 1 * degStirlingSecond 1 2 k = 0 := by
    rw [← pow_mul_degenerateDescFactorial_mul_pow_eq_sum_eval_degBellSecond
      one_ne_zero 1 (by omega : 1 ≤ 2), hdesc]
    norm_num
  refine ⟨hdesc, hsum, ?_⟩
  rintro ⟨c, hc⟩
  rw [hsum, mul_zero] at hc
  norm_num at hc

/-! ### Iterated degenerate Stirling orthogonality -/

/-- Iterated degenerate Stirling sum
$\sum_{j=1}^{n} \sum_{k=1}^{j} \mathrm{bel}_{k, \lambda}\, S_{2, \lambda}(j, k)\,
S_{2, \lambda}(n, j) = \delta_{n, 1}$ for $\lambda \neq 0$ and $n \in \mathbb{N}$. -/
theorem sum_sum_degBellSecondNumber_mul_degStirlingSecond_eq_ite
    {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
        degBellSecondNumber lam k * degStirlingSecond lam j k * degStirlingSecond lam n j =
      if n = 1 then 1 else 0 := by
  have hinner : ∀ j ∈ Finset.Icc 1 n,
      (∑ k ∈ Finset.Icc 1 j,
        degBellSecondNumber lam k * degStirlingSecond lam j k * degStirlingSecond lam n j) =
      degStirlingSecond lam n j * degLogStirlingFirst lam j 1 := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [← Finset.sum_mul, ← pow_mul_degenerateDescFactorial_eq_sum_degBellSecondNumber hlam hj1,
      ← degLogStirlingFirst_one_right hlam hj1, mul_comm]
  rw [Finset.sum_congr rfl hinner]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have horth := sum_degStirlingSecond_mul_degLogStirlingFirst hlam n 1
  rw [hrange, Finset.sum_insert (by simp), degLogStirlingFirst_zero_succ, mul_zero,
    zero_add] at horth
  exact horth

/-- Iterated degenerate Stirling orthogonality relation
$\sum_{j=1}^{n} \sum_{k=1}^{j} \mathrm{bel}_{k, \lambda}\, S_{2, \lambda}(j, k)\,
S_{2, \lambda}(n, j) = 0$ for $\lambda \neq 0$ and $n \ge 2$. -/
theorem sum_sum_degBellSecondNumber_mul_degStirlingSecond
    {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 j,
      degBellSecondNumber lam k * degStirlingSecond lam j k * degStirlingSecond lam n j = 0 := by
  rw [sum_sum_degBellSecondNumber_mul_degStirlingSecond_eq_ite hlam n, ite_eq_right (by omega)]

end Papers.arxiv_2106_14751
