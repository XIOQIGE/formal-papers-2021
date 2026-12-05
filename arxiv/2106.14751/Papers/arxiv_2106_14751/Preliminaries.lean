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

public import PaperLib.Combinatorics.Derangements.Rencontre
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Preliminaries on Touchard--Bell Polynomials, Degenerate Logarithms, and Polylogarithms

Foundational definitions, formal power series generating identities, compositional inversions,
degenerate Stirling orthogonality relations, classical $\lambda \to 0$ limits, and convergent real
series recalled in Section 1 of Kim, Dolgy, Kim, Lee, and Kim (`arXiv:2106.14751v1`).

## Main declarations

- `PowerSeries.coeff_subst_eq_sum_Icc`: positive-degree finite-sum coefficient formula for composed
  formal power series.
- `Polynomial.touchardBell`, `Polynomial.eval_touchardBell_one`,
  `PowerSeries.exp_subst_C_mul_exp_sub_one`: Touchard--Bell polynomials and EGF.
- `PowerSeries.degLogOneAdd`, `PowerSeries.degLogOneAdd_zero_left_eq_log`,
  `PowerSeries.degLogOneAdd_of_ne_zero`, `PowerSeries.subst_degLogOneAdd_degExp_sub_one`,
  `PowerSeries.subst_degExp_sub_one_degLogOneAdd`, `Real.degLogOneAdd`, `Real.hasSum_degLogOneAdd`,
  `tendsto_pow_mul_degenerateDescFactorial_inv_one`: degenerate logarithm $\log_\lambda(1 + t)$ and
  mutual compositional inversion.
- `degLogStirlingFirst`, `degStirlingSecond`, `sum_degStirlingSecond_mul_degLogStirlingFirst`,
  `sum_degLogStirlingFirst_mul_degStirlingSecond`, `tendsto_degLogStirlingFirst_zero`,
  `tendsto_degStirlingSecond_zero`: degenerate Stirling numbers, orthogonality, and limits.
- `Polynomial.degTouchardBell`, `degTouchardBellNumber`, `Polynomial.degTouchardBell_eq_sum`,
  `Polynomial.eval_degTouchardBell`: degenerate Bell polynomials and numbers.
- `PowerSeries.polylogSeries`, `Real.polylogInt`, `PowerSeries.degPolylogSeries`,
  `Real.degPolylog`: formal and real polylogarithms and degenerate polylogarithms.

## Source correspondence

Source file: `main.tex` (Section 1, lines 84--145):

- Eq. (1): `PowerSeries.stirlingFirstPow_eq_inv_factorial_smul_log_pow` (re-exported).
- Eq. (2): `PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow` (re-exported).
- Eq. (3): `Polynomial.touchardBell`, `Polynomial.eval_touchardBell`,
  `Polynomial.eval_touchardBell_one`.
- Eq. (4): `PowerSeries.exp_subst_C_mul_exp_sub_one`, `PowerSeries.exp_subst_exp_sub_one`.
- Eq. (5): `PowerSeries.degExp`, `Real.degenerateExp`, `Real.hasSum_degenerateExp`
  (re-exported), `PowerSeries.degExp_eq_rescale_binomialSeries`.
- Eq. (6): `degLogStirlingFirst`, `degLogStirlingFirst_zero_left`,
  `PowerSeries.degLogOneAdd_pow_eq_mk`, `PowerSeries.coeff_degLogOneAdd_pow`,
  `degLogStirlingFirst_one_right`, `tendsto_degLogStirlingFirst_zero`.
- Eq. (7): `PowerSeries.degLogOneAdd`, `PowerSeries.degLogOneAdd_zero_left_eq_log`,
  `PowerSeries.degLogOneAdd_of_ne_zero`, `pow_mul_degenerateDescFactorial_inv_one`,
  `degenerateDescFactorial_inv_one_ne_zero_iff`, `tendsto_pow_mul_degenerateDescFactorial_inv_one`,
  `PowerSeries.degLogOneAdd_eq_binomialSeries`,
  `PowerSeries.subst_degLogOneAdd_degExp_sub_one`, `PowerSeries.subst_degExp_sub_one_degLogOneAdd`,
  `Real.degLogOneAdd`, `Real.degLogOneAdd_zero_left`, `Real.hasSum_degLogOneAdd`.
- Eq. (8) (printing $S_2(n, k)$ for $S_{2, \lambda}(n, k)$ on `main.tex:123`):
  `degStirlingSecond`, `PowerSeries.degExp_sub_one_pow_eq_mk`,
  `PowerSeries.coeff_degExp_sub_one_pow`, `degStirlingSecond_zero_left`,
  `tendsto_degStirlingSecond_zero`,
  `sum_degStirlingSecond_mul_degLogStirlingFirst`, `sum_degLogStirlingFirst_mul_degStirlingSecond`.
- Eq. (9): `Polynomial.degTouchardBell`, `degTouchardBellNumber`,
  `PowerSeries.degExp_X_subst_degExp_sub_one`, `PowerSeries.degExp_subst_degExp_sub_one`,
  `PowerSeries.degExp_one_subst_degExp_sub_one`.
- Eq. (10): `Polynomial.degTouchardBell_eq_sum`, `Polynomial.eval_degTouchardBell`.
- Eq. (11): `PowerSeries.polylogSeries`, `PowerSeries.polylogSeries_one`, `Real.polylogInt`,
  `Real.hasSum_polylogInt`, `Real.polylogInt_one`.
- Eq. (12): `PowerSeries.degPolylogSeries`, `PowerSeries.degPolylogSeries_zero_left`,
  `PowerSeries.degPolylogSeries_of_ne_zero`, `PowerSeries.degPolylogSeries_one`, `Real.degPolylog`,
  `Real.degPolylog_zero_left`, `Real.degPolylog_of_ne_zero`, `Real.hasSum_degPolylog`,
  `Real.tsum_degPolylog`, `Real.degPolylog_one`.

## Formalization notes

None.
-/

@[expose] public section

open Finset
open scoped Topology Polynomial PowerSeries

namespace Papers.arxiv_2106_14751

/-! ### Formal power series substitution coefficient helpers -/

namespace PowerSeries
open _root_.PowerSeries
section SubstCoeff
variable {A : Type*} [CommRing A]

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {G : A⟦X⟧} (hG : constantCoeff G = 0) :
    ∀ {l n : ℕ}, n < l → coeff n (G ^ l) = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | l + 1, 0, _ => by
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hG, zero_pow (Nat.succ_ne_zero l)]
  | l + 1, m + 1, h => by
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = m + 1 := Finset.mem_antidiagonal.mp hp
    rcases eq_or_ne p.2 0 with hp2 | hp2
    · rw [hp2, coeff_zero_eq_constantCoeff_apply, hG, mul_zero]
    · rw [coeff_pow_eq_zero_of_constantCoeff_zero hG (by omega : p.1 < l), zero_mul]

private lemma coeff_self_pow_of_constantCoeff_zero_of_coeff_one {G : A⟦X⟧}
    (h0 : constantCoeff G = 0) (h1 : coeff 1 G = 1) : ∀ n : ℕ, coeff n (G ^ n) = 1
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hzero : ∑ k ∈ Finset.range n, coeff k (G ^ n) * coeff (n + 1 - k) G = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [coeff_pow_eq_zero_of_constantCoeff_zero h0 (Finset.mem_range.mp hk), zero_mul]
    rw [hzero, zero_add, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, h0, mul_zero, add_zero,
      show n + 1 - n = 1 by omega, coeff_self_pow_of_constantCoeff_zero_of_coeff_one h0 h1 n, h1,
      mul_one]

/-- For $n \ge 1$ and $G \in A\llbracket X \rrbracket$ with zero constant term, the $n$-th
coefficient of $F(G(X))$ equals $\sum_{l=1}^{n} [X^l] F \cdot [X^n] (G^l)$. -/
theorem coeff_subst_eq_sum_Icc (F G : A⟦X⟧) (hG : constantCoeff G = 0) {n : ℕ} (hn : 1 ≤ n) :
    coeff n (F.subst G) = ∑ l ∈ Finset.Icc 1 n, coeff l F * coeff n (G ^ l) := by
  rw [coeff_subst_eq_sum_range F hG n, Nat.range_succ_eq_Icc_zero]
  have hsplit : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero, coeff_one, ite_eq_right (by omega : n ≠ 0),
    smul_zero, zero_add]
  exact Finset.sum_congr rfl fun l _ ↦ smul_eq_mul _ _

private lemma map_subst_of_constantCoeff_zero {B : Type*} [CommRing B] (f : A →+* B)
    (F G : A⟦X⟧) (hG : constantCoeff G = 0) : map f (F.subst G) = (map f F).subst (map f G) := by
  have hG' : constantCoeff (map f G) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hG,
      map_zero]
  ext n; rw [coeff_map, coeff_subst_eq_sum_range F hG n, coeff_subst_eq_sum_range _ hG' n, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_eq_mul, smul_eq_mul, map_mul, coeff_map, ← map_pow, coeff_map]
end SubstCoeff
end PowerSeries

/-! ### Classical Touchard--Bell polynomials and exponential generating series -/

namespace Polynomial
open _root_.Polynomial
/-- The $n$-th classical Bell (Touchard) polynomial
$\mathrm{Bel}_n(X) = \sum_{k=0}^{n} S_2(n, k) X^k \in \mathbb{R}[X]$. -/
noncomputable def touchardBell (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : ℝ) * X ^ k
/-- Unfolding identity for `Polynomial.touchardBell`. -/
theorem touchardBell_def (n : ℕ) :
    touchardBell n = ∑ k ∈ Finset.range (n + 1), C (Nat.stirlingSecond n k : ℝ) * X ^ k := rfl
@[simp, grind =] theorem touchardBell_zero : touchardBell 0 = 1 := by simp [touchardBell_def]
/-- Evaluation of `Polynomial.touchardBell` at $x \in \mathbb{R}$ as
$\sum_{k=0}^{n} S_2(n, k) x^k$. -/
@[grind =] theorem eval_touchardBell (n : ℕ) (x : ℝ) :
    (touchardBell n).eval x = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℝ) * x ^ k := by
  simp [touchardBell_def, eval_finsetSum]
@[simp] theorem aeval_touchardBell {A : Type*} [CommRing A] [Algebra ℝ A] (x : A) (n : ℕ) :
    aeval x (touchardBell n) = ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : A) * x ^ k :=
  by simp [touchardBell_def, map_sum]
/-- Evaluating `Polynomial.touchardBell n` at $1$ recovers the $n$-th Bell number `Nat.bell n`. -/
@[simp, grind =] theorem eval_touchardBell_one (n : ℕ) :
    (touchardBell n).eval 1 = (Nat.bell n : ℝ) := by
  rw [eval_touchardBell, Nat.bell_eq_sum_stirlingSecond, Nat.cast_sum]; simp
@[simp, grind =] theorem coeff_touchardBell (n k : ℕ) :
    (touchardBell n).coeff k = (Nat.stirlingSecond n k : ℝ) := by
  rw [touchardBell_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact_mod_cast (Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k)).symm
end Polynomial

namespace PowerSeries
open _root_.PowerSeries
/-- Exponential generating series $\exp(x (\exp(X) - 1)) = \sum_{n=0}^{\infty}
\mathrm{Bel}_n(x) \frac{X^n}{n!}$ in $A\llbracket X \rrbracket$. -/
theorem exp_subst_C_mul_exp_sub_one {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (x : A) :
    (exp A).subst (C x * (exp A - 1)) =
      mk fun n ↦ ((n.factorial : ℝ)⁻¹ : ℝ) • Polynomial.aeval x (Polynomial.touchardBell n) := by
  have hG0 : constantCoeff (C x * (exp A - 1)) = 0 := by simp
  ext n; rw [coeff_subst_eq_sum_range _ hG0 n, coeff_mk, Polynomial.aeval_touchardBell,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, mul_pow, ← map_pow, coeff_C_mul,
    exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_smul, coeff_stirlingSecondPow,
    coeff_exp, smul_eq_mul, Algebra.smul_def]
  have hrat : ∀ q : ℚ, algebraMap ℚ A q = algebraMap ℝ A (algebraMap ℚ ℝ q) := fun q ↦
    (RingHom.map_rat_algebraMap (algebraMap ℝ A) q).symm
  rw [hrat, hrat, ← map_natCast (algebraMap ℝ A) k.factorial,
    ← map_natCast (algebraMap ℝ A) (Nat.stirlingSecond n k)]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h1 : algebraMap ℝ A (1 / (k.factorial : ℝ)) *
      (x ^ k * (algebraMap ℝ A (k.factorial : ℝ) *
        algebraMap ℝ A ((Nat.stirlingSecond n k : ℝ) / (n.factorial : ℝ)))) =
      algebraMap ℝ A (1 / (k.factorial : ℝ) * (k.factorial : ℝ) *
        ((Nat.stirlingSecond n k : ℝ) / (n.factorial : ℝ))) * x ^ k := by simp only [map_mul]; ring
  rw [h1, one_div_mul_cancel hk0, one_mul, div_eq_inv_mul, map_mul, mul_assoc]

/-- Exponential generating series $\exp(\exp(X) - 1) = \sum_{n=0}^{\infty} \mathrm{Bel}_n
\frac{X^n}{n!}$ of the classical Bell numbers in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem exp_subst_exp_sub_one :
    (exp ℝ).subst (exp ℝ - 1) = mk fun n ↦ (Nat.bell n : ℝ) / (n.factorial : ℝ) := by
  have h := exp_subst_C_mul_exp_sub_one (1 : ℝ); rw [map_one, one_mul] at h
  refine h.trans (ext fun n ↦ ?_)
  rw [coeff_mk, coeff_mk, Polynomial.aeval_touchardBell, ← Polynomial.eval_touchardBell,
    Polynomial.eval_touchardBell_one, smul_eq_mul, div_eq_inv_mul]
end PowerSeries

/-! ### Degenerate logarithm $\log_\lambda(1 + t)$ and compositional inversion -/

/-- Product representation $\lambda^{n-1} (1)_{n, 1/\lambda} = \prod_{j=1}^{n-1} (\lambda - j)$
for all $\lambda \neq 0$ and $n \in \mathbb{N}$. -/
theorem pow_mul_degenerateDescFactorial_inv_one {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n =
      ∏ j ∈ Finset.Ico 1 n, (lam - (j : ℝ)) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, degenerateDescFactorial_succ,
        Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), Nat.cast_add, Nat.cast_one]
      have hfactor : lam * (1 - ((m : ℝ) + 1) * (1 / lam)) = lam - ((m : ℝ) + 1) := by
        field_simp [hlam]
      calc lam ^ m * lam *
            (degenerateDescFactorial (1 / lam) 1 (m + 1) * (1 - ((m : ℝ) + 1) * (1 / lam)))
          = (lam ^ m * degenerateDescFactorial (1 / lam) 1 (m + 1)) *
              (lam * (1 - ((m : ℝ) + 1) * (1 / lam))) := by ring
        _ = (∏ j ∈ Finset.Ico 1 (m + 1), (lam - (j : ℝ))) * (lam - ((m : ℝ) + 1)) := by
            rw [ih, hfactor]

/-- Nonvanishing criterion for $(1)_{n, 1/\lambda}$ when $\lambda \neq 0$: it is nonzero if and
only if $\lambda \notin \{1, \dots, n - 1\}$. -/
theorem degenerateDescFactorial_inv_one_ne_zero_iff {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degenerateDescFactorial (1 / lam) 1 n ≠ 0 ↔ ∀ j : ℕ, 1 ≤ j → j < n → lam ≠ (j : ℝ) := by
  rw [← mul_ne_zero_iff_left (pow_ne_zero (n - 1) hlam),
    pow_mul_degenerateDescFactorial_inv_one hlam n, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_Ico, sub_ne_zero, and_imp]

/-- Identification of $\binom{\lambda}{n} / \lambda$ with
$\lambda^{n-1} (1)_{n, 1/\lambda} / n!$ for $\lambda \neq 0$ and $n \ge 1$. -/
theorem choose_div_eq_pow_mul_degenerateDescFactorial_div_factorial {lam : ℝ} (hlam : lam ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) : Ring.choose lam n / lam =
      lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / (n.factorial : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm 1 m]
  have hfac : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hch := PowerSeries.factorial_mul_coeff_binomialSeries lam (m + 1)
  rw [PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one, ← degenerateDescFactorial_one_left,
    degenerateDescFactorial_def, Finset.prod_range_succ'] at hch
  have hprod : ∏ k ∈ Finset.range m, (lam - ((k + 1 : ℕ) : ℝ) * 1) =
      ∏ j ∈ Finset.Ico 1 (m + 1), (lam - (j : ℝ)) := by
    rw [Finset.prod_Ico_eq_prod_range]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [add_comm 1 k, mul_one]
  rw [Nat.cast_zero, zero_mul, sub_zero, hprod,
    ← pow_mul_degenerateDescFactorial_inv_one hlam (m + 1)] at hch
  field_simp [hlam, hfac]; linarith

namespace PowerSeries
open _root_.PowerSeries
section DegLogOneAdd
variable (A : Type*) [CommRing A] [Algebra ℚ A] [Algebra ℝ A]

/-- The formal degenerate logarithm power series
$\log_\lambda(1 + X) = \sum_{n=1}^{\infty} \lambda^{n-1} (1)_{n, 1/\lambda} \frac{X^n}{n!}$
for $\lambda \neq 0$, extended continuously at $\lambda = 0$ by $\log(1 + X)$. -/
noncomputable def degLogOneAdd (lam : ℝ) : A⟦X⟧ :=
  if lam = 0 then log A else mk fun n ↦ if n = 0 then 0 else
    algebraMap ℝ A (lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / (n.factorial : ℝ))

/-- Unfolding identity for `PowerSeries.degLogOneAdd`. -/
theorem degLogOneAdd_def (lam : ℝ) : degLogOneAdd A lam =
    if lam = 0 then log A else mk fun n ↦ if n = 0 then 0 else
      algebraMap ℝ A (lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / (n.factorial : ℝ)) :=
  rfl

variable {A}

@[simp, grind =] theorem degLogOneAdd_zero_left_eq_log :
    degLogOneAdd A 0 = log A := by simp [degLogOneAdd_def]

/-- Series expansion of `PowerSeries.degLogOneAdd A lam` for $\lambda \neq 0$. -/
theorem degLogOneAdd_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) : degLogOneAdd A lam =
    mk fun n ↦ if n = 0 then 0 else
      algebraMap ℝ A (lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / (n.factorial : ℝ)) :=
  by simp [degLogOneAdd_def, hlam]

@[simp, grind =] theorem coeff_degLogOneAdd_zero (lam : ℝ) :
    coeff 0 (degLogOneAdd A lam) = 0 := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · simp [degLogOneAdd_of_ne_zero hlam]

@[simp, grind =] theorem coeff_degLogOneAdd_one (lam : ℝ) :
    coeff 1 (degLogOneAdd A lam) = 1 := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · simp [degLogOneAdd_of_ne_zero hlam]

/-- Successor-degree coefficient formula for `PowerSeries.degLogOneAdd` when $\lambda \neq 0$. -/
@[simp, grind =] theorem coeff_degLogOneAdd_succ {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    coeff (n + 1) (degLogOneAdd A lam) = algebraMap ℝ A
      (lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) / ((n + 1).factorial : ℝ)) := by
  simp [degLogOneAdd_of_ne_zero hlam]

/-- Positive-degree coefficient formula for `PowerSeries.degLogOneAdd` when $\lambda \neq 0$. -/
theorem coeff_degLogOneAdd_of_pos {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 0 < n) :
    coeff n (degLogOneAdd A lam) = algebraMap ℝ A
      (lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n / (n.factorial : ℝ)) := by
  simp [degLogOneAdd_of_ne_zero hlam, hn.ne']

@[simp] theorem constantCoeff_degLogOneAdd (lam : ℝ) : constantCoeff (degLogOneAdd A lam) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degLogOneAdd_zero]

/-- `PowerSeries.degLogOneAdd A lam` has zero constant term and admits substitution. -/
theorem hasSubst_degLogOneAdd (lam : ℝ) : HasSubst (degLogOneAdd A lam) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_degLogOneAdd lam)

@[simp] theorem map_degLogOneAdd {B : Type*} [CommRing B] [Algebra ℚ B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (lam : ℝ) :
    map (f : A →+* B) (degLogOneAdd A lam) = degLogOneAdd B lam := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [degLogOneAdd_zero_left_eq_log, map_log]
  · ext n
    cases n with
    | zero => simp
    | succ m =>
      simp [coeff_degLogOneAdd_succ hlam]

private lemma map_algebraMap_degLogOneAdd (lam : ℝ) :
    map (algebraMap ℝ A) (degLogOneAdd ℝ lam) = degLogOneAdd A lam := by
  simpa using map_degLogOneAdd (Algebra.ofId ℝ A) lam
end DegLogOneAdd

section DegLogInversion

/-- Representation $\log_\lambda(1 + X) = \lambda^{-1} ((1 + X)^\lambda - 1)$ in
$\mathbb{R}\llbracket X \rrbracket$ for $\lambda \neq 0$. -/
theorem degLogOneAdd_eq_binomialSeries {lam : ℝ} (hlam : lam ≠ 0) :
    degLogOneAdd ℝ lam = lam⁻¹ • (_root_.PowerSeries.binomialSeries ℝ lam - 1) := by
  ext n; cases n with
  | zero => simp
  | succ m =>
    have hch :=
      choose_div_eq_pow_mul_degenerateDescFactorial_div_factorial hlam (Nat.le_add_left 1 m)
    simp only [Nat.add_sub_cancel] at hch
    simp only [coeff_degLogOneAdd_succ hlam, coeff_smul, map_sub, binomialSeries_coeff, coeff_one,
      ite_eq_right (Nat.succ_ne_zero m), sub_zero, smul_eq_mul, mul_one, Algebra.algebraMap_self,
      RingHom.id_apply, ← div_eq_inv_mul, hch]

/-- Rescaled binomial-series representation $e_\lambda^x(X) = (1 + \lambda X)^{x / \lambda}$ in
$\mathbb{R}\llbracket X \rrbracket$ for $\lambda \neq 0$. -/
theorem degExp_eq_rescale_binomialSeries {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    degExp lam x = rescale lam (_root_.PowerSeries.binomialSeries ℝ (x / lam)) := by
  ext k
  have hscale : lam ^ k * degenerateDescFactorial 1 (x / lam) k =
      degenerateDescFactorial lam x k := by
    rw [pow_mul_degenerateDescFactorial, mul_one, mul_div_cancel₀ x hlam]
  rw [coeff_degExp, coeff_rescale, coeff_binomialSeries_eq_descPochhammer,
    ← degenerateDescFactorial_one_left, ← hscale, Algebra.smul_def]
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, one_div]; ring

private lemma binomialSeries_one_real : _root_.PowerSeries.binomialSeries ℝ (1 : ℝ) = 1 + X := by
  simpa using binomialSeries_nat (A := ℝ) 1

/-- Formal binomial power series composition law
$(1 + ((1 + X)^s - 1))^r = (1 + X)^{rs}$ in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem subst_binomialSeries_sub_one (r s : ℝ) :
    (_root_.PowerSeries.binomialSeries ℝ r).subst (_root_.PowerSeries.binomialSeries ℝ s - 1) =
      _root_.PowerSeries.binomialSeries ℝ (r * s) := by
  let u : ℝ⟦X⟧ := s • log ℝ
  have hu : HasSubst u := HasSubst.log.smul' s
  have hr_sub : HasSubst (r • log ℝ) := HasSubst.log.smul' r
  have hG_eq : _root_.PowerSeries.binomialSeries ℝ s - 1 = (exp ℝ - 1).subst u := by
    rw [← subst_exp_C_mul_log s, ← smul_eq_C_mul, subst_sub hu, subst_one]
  have hG_sub : HasSubst ((exp ℝ - 1).subst u) := HasSubst.of_constantCoeff_zero' (by
    rw [← hG_eq]; simp)
  rw [← subst_exp_C_mul_log r, ← smul_eq_C_mul, hG_eq, subst_comp_subst_apply hr_sub hG_sub,
    subst_smul hG_sub, ← subst_comp_subst_apply HasSubst.exp_sub_one hu (log ℝ),
    subst_log_exp_sub_one ℝ, subst_X hu, smul_smul, smul_eq_C_mul, subst_exp_C_mul_log]

private lemma subst_degLogOneAdd_degExp_sub_one_real {lam : ℝ} (hlam : lam ≠ 0) :
    (degLogOneAdd ℝ lam).subst (degExp lam 1 - 1) = X := by
  let v : ℝ⟦X⟧ := lam • X
  have hv : HasSubst v := HasSubst.smul_X' lam
  have hb_inv : HasSubst (_root_.PowerSeries.binomialSeries ℝ lam⁻¹ - 1) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hE : degExp lam 1 - 1 = (_root_.PowerSeries.binomialSeries ℝ lam⁻¹ - 1).subst v := by
    rw [degExp_eq_rescale_binomialSeries hlam 1, one_div, rescale_eq_subst, subst_sub hv,
      subst_one]
  have hE_sub : HasSubst ((_root_.PowerSeries.binomialSeries ℝ lam⁻¹ - 1).subst v) :=
    HasSubst.of_constantCoeff_zero' (by rw [← hE]; simp)
  rw [degLogOneAdd_eq_binomialSeries hlam, hE, subst_smul hE_sub,
    ← subst_comp_subst_apply hb_inv hv, subst_sub hb_inv, subst_binomialSeries_sub_one,
    mul_inv_cancel₀ hlam, binomialSeries_one_real, subst_one, add_sub_cancel_left,
    subst_X hv, smul_smul, inv_mul_cancel₀ hlam, one_smul]

private lemma subst_degExp_sub_one_degLogOneAdd_real {lam : ℝ} (hlam : lam ≠ 0) :
    (degExp lam 1 - 1).subst (degLogOneAdd ℝ lam) = X :=
  (degLogOneAdd ℝ lam).subst_eq_X_of_subst_eq_X (constantCoeff_degLogOneAdd lam) (by simp)
    (HasSubst.of_constantCoeff_zero' (by simp)) (subst_degLogOneAdd_degExp_sub_one_real hlam)

private lemma map_algebraMap_degExp_sub_one {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (lam : ℝ) : map (algebraMap ℝ A) (degExp lam 1 - 1) = degExp (algebraMap ℝ A lam) 1 - 1 := by
  rw [map_sub, map_degExp, map_one (map (algebraMap ℝ A)), map_one (algebraMap ℝ A)]

/-- Right compositional inverse identity $\log_\lambda(1 + (e_\lambda(X) - 1)) = X$ in
$A\llbracket X \rrbracket$ for $\lambda \neq 0$. -/
theorem subst_degLogOneAdd_degExp_sub_one {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    {lam : ℝ} (hlam : lam ≠ 0) :
    (degLogOneAdd A lam).subst (degExp (algebraMap ℝ A lam) 1 - 1) = X := by
  have hmap := congrArg (map (algebraMap ℝ A)) (subst_degLogOneAdd_degExp_sub_one_real hlam)
  rwa [map_subst_of_constantCoeff_zero (algebraMap ℝ A) _ _ (by simp),
    map_algebraMap_degLogOneAdd, map_algebraMap_degExp_sub_one, map_X] at hmap

/-- Left compositional inverse identity $e_\lambda(\log_\lambda(1 + X)) - 1 = X$ in
$A\llbracket X \rrbracket$ for $\lambda \neq 0$. -/
theorem subst_degExp_sub_one_degLogOneAdd {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    {lam : ℝ} (hlam : lam ≠ 0) :
    (degExp (algebraMap ℝ A lam) 1 - 1).subst (degLogOneAdd A lam) = X := by
  have hmap := congrArg (map (algebraMap ℝ A)) (subst_degExp_sub_one_degLogOneAdd_real hlam)
  rwa [map_subst_of_constantCoeff_zero (algebraMap ℝ A) _ _ (constantCoeff_degLogOneAdd lam),
    map_algebraMap_degLogOneAdd, map_algebraMap_degExp_sub_one, map_X] at hmap
end DegLogInversion
end PowerSeries

namespace Real
open _root_.Real
/-- The real degenerate logarithm function
$\log_\lambda(1 + t) = \frac{(1 + t)^\lambda - 1}{\lambda}$ for $\lambda \neq 0$, extended
continuously at $\lambda = 0$ by $\log(1 + t)$. -/
noncomputable def degLogOneAdd (lam t : ℝ) : ℝ :=
  if lam = 0 then log (1 + t) else ((1 + t) ^ lam - 1) / lam
/-- Unfolding identity for `Real.degLogOneAdd`. -/
theorem degLogOneAdd_def (lam t : ℝ) :
    degLogOneAdd lam t = if lam = 0 then log (1 + t) else ((1 + t) ^ lam - 1) / lam := rfl
@[simp, grind =] theorem degLogOneAdd_zero_left (t : ℝ) :
    degLogOneAdd 0 t = log (1 + t) := by simp [degLogOneAdd_def]
/-- Closed formula $\log_\lambda(1 + t) = \frac{(1 + t)^\lambda - 1}{\lambda}$ for
$\lambda \neq 0$. -/
theorem degLogOneAdd_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    degLogOneAdd lam t = ((1 + t) ^ lam - 1) / lam := by simp [degLogOneAdd_def, hlam]

/-- Convergent Taylor series
$\sum_{n=0}^{\infty} \lambda^n (1)_{n + 1, 1/\lambda} \frac{t^{n + 1}}{(n + 1)!}
= \log_\lambda(1 + t)$ for $\lambda \neq 0$ and $|t| < 1$. -/
theorem hasSum_degLogOneAdd {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) *
        (t ^ (n + 1) / ((n + 1).factorial : ℝ))) (degLogOneAdd lam t) := by
  rw [degLogOneAdd_of_ne_zero hlam]
  have hshift : HasSum (fun n : ℕ ↦ Ring.choose lam (n + 1) * t ^ (n + 1)) ((1 + t) ^ lam - 1) := by
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr (hasSum_choose_mul_pow lam ht)
  refine (hshift.div_const lam).congr_fun fun n ↦ ?_
  have hch :=
    choose_div_eq_pow_mul_degenerateDescFactorial_div_factorial hlam (Nat.le_add_left 1 n)
  simp only [Nat.add_sub_cancel] at hch; rw [mul_div_right_comm, hch]; ring

/-- `tsum` expansion $\log_\lambda(1 + t) = \sum_{n=0}^{\infty} \lambda^n (1)_{n + 1, 1/\lambda}
\frac{t^{n + 1}}{(n + 1)!}$ for $\lambda \neq 0$ and $|t| < 1$. -/
theorem tsum_degLogOneAdd {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    degLogOneAdd lam t = ∑' n : ℕ, lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) *
      (t ^ (n + 1) / ((n + 1).factorial : ℝ)) := (hasSum_degLogOneAdd hlam ht).tsum_eq.symm
end Real

/-! ### Degenerate Stirling numbers of the first and second kind -/

/-- The degenerate Stirling number of the first kind $S_{1, \lambda}(n, k)$ defined by
$\frac{1}{k!} (\log_\lambda(1 + X))^k = \sum_{n=0}^{\infty} S_{1, \lambda}(n, k) \frac{X^n}{n!}$. -/
noncomputable def degLogStirlingFirst (lam : ℝ) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n (((k.factorial : ℝ)⁻¹ : ℝ) • (PowerSeries.degLogOneAdd ℝ lam) ^ k)
/-- Unfolding identity for `degLogStirlingFirst`. -/
theorem degLogStirlingFirst_def (lam : ℝ) (n k : ℕ) : degLogStirlingFirst lam n k =
    (n.factorial : ℝ) *
      PowerSeries.coeff n (((k.factorial : ℝ)⁻¹ : ℝ) • (PowerSeries.degLogOneAdd ℝ lam) ^ k) := rfl

private lemma egf_pow_eq_mk {A : Type*} [CommRing A] [Algebra ℝ A] {G : ℝ⟦X⟧} {GA : A⟦X⟧}
    (hmap : PowerSeries.map (algebraMap ℝ A) G = GA) (k : ℕ) :
    ((k.factorial : ℝ)⁻¹ : ℝ) • GA ^ k = PowerSeries.mk fun n ↦
      algebraMap ℝ A ((n.factorial : ℝ) *
        PowerSeries.coeff n (((k.factorial : ℝ)⁻¹ : ℝ) • G ^ k) / (n.factorial : ℝ)) := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, mul_div_cancel_left₀ _ hn, ← hmap, ← map_pow, PowerSeries.coeff_smul,
    PowerSeries.coeff_smul, PowerSeries.coeff_map, Algebra.smul_def, smul_eq_mul, map_mul]

private lemma coeff_egf_pow {A : Type*} [CommRing A] [Algebra ℝ A] {G : ℝ⟦X⟧} {GA : A⟦X⟧}
    (hmap : PowerSeries.map (algebraMap ℝ A) G = GA) (k n : ℕ) :
    PowerSeries.coeff n (GA ^ k) = algebraMap ℝ A ((k.factorial : ℝ) *
      ((n.factorial : ℝ) * PowerSeries.coeff n (((k.factorial : ℝ)⁻¹ : ℝ) • G ^ k)) /
        (n.factorial : ℝ)) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hmap, ← map_pow, PowerSeries.coeff_map, PowerSeries.coeff_smul, smul_eq_mul]
  congr 1; field_simp [hn, hk]

private lemma egf_self_eq_one {G : ℝ⟦X⟧} (h0 : PowerSeries.constantCoeff G = 0)
    (h1 : PowerSeries.coeff 1 G = 1) (n : ℕ) :
    (n.factorial : ℝ) * PowerSeries.coeff n (((n.factorial : ℝ)⁻¹ : ℝ) • G ^ n) = 1 := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_smul,
    PowerSeries.coeff_self_pow_of_constantCoeff_zero_of_coeff_one h0 h1 n, smul_eq_mul, mul_one,
    mul_inv_cancel₀ hn]

/-- Exponential generating series $\frac{1}{k!} (\log_\lambda(1 + X))^k
= \sum_{n=0}^{\infty} S_{1, \lambda}(n, k) \frac{X^n}{n!}$ in $A\llbracket X \rrbracket$. -/
theorem PowerSeries.degLogOneAdd_pow_eq_mk (A : Type*) [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (lam : ℝ) (k : ℕ) : ((k.factorial : ℝ)⁻¹ : ℝ) • (PowerSeries.degLogOneAdd A lam) ^ k =
      PowerSeries.mk fun n ↦ algebraMap ℝ A (degLogStirlingFirst lam n k / (n.factorial : ℝ)) :=
  egf_pow_eq_mk (PowerSeries.map_algebraMap_degLogOneAdd lam) k

/-- Coefficient of $X^n$ in $(\log_\lambda(1 + X))^k \in A\llbracket X \rrbracket$. -/
theorem PowerSeries.coeff_degLogOneAdd_pow {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (lam : ℝ) (k n : ℕ) : PowerSeries.coeff n ((PowerSeries.degLogOneAdd A lam) ^ k) =
      algebraMap ℝ A ((k.factorial : ℝ) * degLogStirlingFirst lam n k / (n.factorial : ℝ)) :=
  coeff_egf_pow (PowerSeries.map_algebraMap_degLogOneAdd lam) k n

/-- `degLogStirlingFirst lam n k` vanishes above the main diagonal ($n < k$). -/
theorem degLogStirlingFirst_eq_zero_of_lt (lam : ℝ) {n k : ℕ} (h : n < k) :
    degLogStirlingFirst lam n k = 0 := by
  rw [degLogStirlingFirst_def, PowerSeries.coeff_smul,
    PowerSeries.coeff_pow_eq_zero_of_constantCoeff_zero
      (PowerSeries.constantCoeff_degLogOneAdd lam) h, smul_zero, mul_zero]
@[simp, grind =] theorem degLogStirlingFirst_zero_zero (lam : ℝ) :
    degLogStirlingFirst lam 0 0 = 1 := by simp [degLogStirlingFirst_def]
@[simp, grind =] theorem degLogStirlingFirst_succ_zero (lam : ℝ) (n : ℕ) :
    degLogStirlingFirst lam (n + 1) 0 = 0 := by simp [degLogStirlingFirst_def]
@[simp, grind =] theorem degLogStirlingFirst_zero_succ (lam : ℝ) (k : ℕ) :
    degLogStirlingFirst lam 0 (k + 1) = 0 :=
  degLogStirlingFirst_eq_zero_of_lt lam (Nat.zero_lt_succ k)

/-- At $\lambda = 0$, `degLogStirlingFirst 0 n k` specializes to `Nat.signedStirlingFirst n k`. -/
@[simp] theorem degLogStirlingFirst_zero_left (n k : ℕ) :
    degLogStirlingFirst 0 n k = (Nat.signedStirlingFirst n k : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hinv : ((k.factorial : ℝ)⁻¹ : ℝ) = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by simp
  rw [degLogStirlingFirst_def, PowerSeries.degLogOneAdd_zero_left_eq_log, hinv,
    ← PowerSeries.stirlingFirstPow_eq_inv_factorial_smul_log_pow,
    PowerSeries.coeff_stirlingFirstPow]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, mul_div_cancel₀ _ hn]

/-- Main-diagonal evaluation $S_{1, \lambda}(n, n) = 1$ for all $\lambda \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem degLogStirlingFirst_self (lam : ℝ) (n : ℕ) : degLogStirlingFirst lam n n = 1 :=
  egf_self_eq_one (PowerSeries.constantCoeff_degLogOneAdd lam) (by simp) n

/-- First-column evaluation $S_{1, \lambda}(n, 1) = \lambda^{n-1} (1)_{n, 1/\lambda}$ for
$\lambda \neq 0$ and $n \ge 1$. -/
theorem degLogStirlingFirst_one_right {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    degLogStirlingFirst lam n 1 = lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [degLogStirlingFirst_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one,
    PowerSeries.coeff_degLogOneAdd_of_pos hlam hn, Algebra.algebraMap_self, RingHom.id_apply,
    mul_div_cancel₀ _ hfac]

/-- The degenerate Stirling number of the second kind $S_{2, \lambda}(n, k)$ defined by
$\frac{1}{k!} (e_\lambda(X) - 1)^k = \sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{X^n}{n!}$. -/
noncomputable def degStirlingSecond (lam : ℝ) (n k : ℕ) : ℝ :=
  (n.factorial : ℝ) *
    PowerSeries.coeff n (((k.factorial : ℝ)⁻¹ : ℝ) • (PowerSeries.degExp lam 1 - 1) ^ k)

/-- Unfolding identity for `degStirlingSecond`. -/
theorem degStirlingSecond_def (lam : ℝ) (n k : ℕ) :
    degStirlingSecond lam n k =
      (n.factorial : ℝ) *
        PowerSeries.coeff n (((k.factorial : ℝ)⁻¹ : ℝ) • (PowerSeries.degExp lam 1 - 1) ^ k) := rfl

/-- Exponential generating series $\frac{1}{k!} (e_\lambda(X) - 1)^k
= \sum_{n=0}^{\infty} S_{2, \lambda}(n, k) \frac{X^n}{n!}$ in $A\llbracket X \rrbracket$. -/
theorem PowerSeries.degExp_sub_one_pow_eq_mk (A : Type*) [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (lam : ℝ) (k : ℕ) :
    ((k.factorial : ℝ)⁻¹ : ℝ) • (PowerSeries.degExp (algebraMap ℝ A lam) 1 - 1) ^ k =
      PowerSeries.mk fun n ↦ algebraMap ℝ A (degStirlingSecond lam n k / (n.factorial : ℝ)) :=
  egf_pow_eq_mk (PowerSeries.map_algebraMap_degExp_sub_one lam) k

/-- Coefficient of $X^n$ in $(e_\lambda(X) - 1)^k \in A\llbracket X \rrbracket$. -/
theorem PowerSeries.coeff_degExp_sub_one_pow {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra ℝ A]
    (lam : ℝ) (k n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.degExp (algebraMap ℝ A lam) 1 - 1) ^ k) =
      algebraMap ℝ A ((k.factorial : ℝ) * degStirlingSecond lam n k / (n.factorial : ℝ)) :=
  coeff_egf_pow (PowerSeries.map_algebraMap_degExp_sub_one lam) k n

/-- `degStirlingSecond lam n k` vanishes above the main diagonal ($n < k$). -/
theorem degStirlingSecond_eq_zero_of_lt (lam : ℝ) {n k : ℕ} (h : n < k) :
    degStirlingSecond lam n k = 0 := by
  rw [degStirlingSecond_def, PowerSeries.coeff_smul,
    PowerSeries.coeff_pow_eq_zero_of_constantCoeff_zero (by simp) h, smul_zero, mul_zero]
@[simp, grind =] theorem degStirlingSecond_zero_zero (lam : ℝ) :
    degStirlingSecond lam 0 0 = 1 := by simp [degStirlingSecond_def]
@[simp, grind =] theorem degStirlingSecond_succ_zero (lam : ℝ) (n : ℕ) :
    degStirlingSecond lam (n + 1) 0 = 0 := by simp [degStirlingSecond_def]
@[simp, grind =] theorem degStirlingSecond_zero_succ (lam : ℝ) (k : ℕ) :
    degStirlingSecond lam 0 (k + 1) = 0 :=
  degStirlingSecond_eq_zero_of_lt lam (Nat.zero_lt_succ k)

/-- Main-diagonal evaluation $S_{2, \lambda}(n, n) = 1$ for all $\lambda \in \mathbb{R}$ and
$n \in \mathbb{N}$. -/
theorem degStirlingSecond_self (lam : ℝ) (n : ℕ) : degStirlingSecond lam n n = 1 :=
  egf_self_eq_one (by simp) (by simp) n

/-- First-column evaluation $S_{2, \lambda}(n, 1) = (1)_{n, \lambda}$ for $n \ge 1$. -/
theorem degStirlingSecond_one_right (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    degStirlingSecond lam n 1 = degenerateDescFactorial lam 1 n := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [degStirlingSecond_def, Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, map_sub,
    PowerSeries.coeff_degExp, PowerSeries.coeff_one, ite_eq_right (by omega : n ≠ 0), sub_zero,
    Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, ← mul_assoc,
    mul_inv_cancel₀ hfac, one_mul]

/-- At $\lambda = 0$, `degStirlingSecond 0 n k` specializes to `Nat.stirlingSecond n k`. -/
@[simp] theorem degStirlingSecond_zero_left (n k : ℕ) :
    degStirlingSecond 0 n k = (Nat.stirlingSecond n k : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hinv : ((k.factorial : ℝ)⁻¹ : ℝ) = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by simp
  rw [degStirlingSecond_def, PowerSeries.degExp_zero_left, PowerSeries.rescale_one,
    RingHom.id_apply, hinv, ← PowerSeries.stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow,
    PowerSeries.coeff_stirlingSecondPow]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_natCast, mul_div_cancel₀ _ hn]

private lemma prod_Ico_zero_sub_natCast :
    ∀ m : ℕ, ∏ j ∈ Finset.Ico 1 (m + 1), (0 - (j : ℝ)) = (-1 : ℝ) ^ m * (m.factorial : ℝ)
  | 0 => by simp
  | m + 1 => by
    rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1), prod_Ico_zero_sub_natCast m,
      Nat.factorial_succ, pow_succ]; push_cast; ring

/-- Classical limit $\lim_{\lambda \to 0, \lambda \neq 0} \lambda^{n-1} (1)_{n, 1/\lambda}
= (-1)^{n-1} (n - 1)!$ for $n \ge 1$. -/
theorem tendsto_pow_mul_degenerateDescFactorial_inv_one {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun lam : ℝ ↦ lam ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n)
      (𝓝[≠] 0) (𝓝 ((-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [add_comm 1 m]
  simp only [Nat.add_sub_cancel]
  have hprod : Filter.Tendsto (fun lam : ℝ ↦ ∏ j ∈ Finset.Ico 1 (m + 1), (lam - (j : ℝ)))
      (𝓝 0) (𝓝 ((-1 : ℝ) ^ m * (m.factorial : ℝ))) := by
    rw [← prod_Ico_zero_sub_natCast m]
    exact tendsto_finsetProd _ fun j _ ↦ Filter.tendsto_id.sub tendsto_const_nhds
  refine (hprod.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  simpa using (pow_mul_degenerateDescFactorial_inv_one hlam (m + 1)).symm

private lemma tendsto_coeff_pow {α : Type*} {l : Filter α} {G : α → ℝ⟦X⟧} {H : ℝ⟦X⟧}
    (hcoeff : ∀ m : ℕ, Filter.Tendsto (fun a ↦ PowerSeries.coeff m (G a)) l
      (𝓝 (PowerSeries.coeff m H))) :
    ∀ k m : ℕ, Filter.Tendsto (fun a ↦ PowerSeries.coeff m ((G a) ^ k)) l
      (𝓝 (PowerSeries.coeff m (H ^ k)))
  | 0, m => by simp only [pow_zero]; exact tendsto_const_nhds
  | k + 1, m => by
    simp only [pow_succ, PowerSeries.coeff_mul]
    exact tendsto_finsetSum _ fun p _ ↦ (tendsto_coeff_pow hcoeff k p.1).mul (hcoeff p.2)

/-- Classical limit $\lim_{\lambda \to 0, \lambda \neq 0} S_{1, \lambda}(n, k) = s(n, k)$ to the
signed Stirling numbers of the first kind. -/
theorem tendsto_degLogStirlingFirst_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degLogStirlingFirst lam n k)
      (𝓝[≠] 0) (𝓝 (Nat.signedStirlingFirst n k : ℝ)) := by
  have hG : ∀ m : ℕ, Filter.Tendsto
      (fun lam : ℝ ↦ PowerSeries.coeff m (PowerSeries.degLogOneAdd ℝ lam))
      (𝓝[≠] 0) (𝓝 (PowerSeries.coeff m (PowerSeries.log ℝ))) := by
    intro m; cases m with
    | zero => simp
    | succ m =>
      have ht := (tendsto_pow_mul_degenerateDescFactorial_inv_one (Nat.le_add_left 1 m)).div_const
        ((m + 1).factorial : ℝ)
      simp only [Nat.add_sub_cancel] at ht
      have heq : ((-1 : ℝ) ^ m * (m.factorial : ℝ)) / ((m + 1).factorial : ℝ) =
          PowerSeries.coeff (m + 1) (PowerSeries.log ℝ) := by
        have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
        have hpow : (-1 : ℝ) ^ (m + 1 + 1) = (-1 : ℝ) ^ m := by
          rw [show m + 1 + 1 = m + 2 by omega, pow_add]; norm_num
        rw [PowerSeries.coeff_log, ite_eq_right (Nat.succ_ne_zero m), eq_ratCast, Rat.cast_div,
          Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, hpow, Nat.factorial_succ]
        push_cast; field_simp [hm, hm1]
      rw [heq] at ht
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      simp [PowerSeries.coeff_degLogOneAdd_succ hlam]
  have hpow := ((tendsto_coeff_pow hG k n).const_mul ((k.factorial : ℝ)⁻¹)).const_mul
    (n.factorial : ℝ)
  have hlim : (n.factorial : ℝ) *
      ((k.factorial : ℝ)⁻¹ * PowerSeries.coeff n ((PowerSeries.log ℝ) ^ k)) =
      (Nat.signedStirlingFirst n k : ℝ) := by
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hinv : ((k.factorial : ℝ)⁻¹ : ℝ) = algebraMap ℚ ℝ (1 / (k.factorial : ℚ)) := by simp
    have hc := congrArg (PowerSeries.coeff n)
      (PowerSeries.stirlingFirstPow_eq_inv_factorial_smul_log_pow (R := ℝ) k)
    rw [PowerSeries.coeff_stirlingFirstPow, ← hinv, PowerSeries.coeff_smul, smul_eq_mul] at hc
    rw [← hc]; simp only [eq_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      mul_div_cancel₀ _ hn]
  rw [← hlim]
  exact hpow.congr fun lam ↦ by simp [degLogStirlingFirst_def, smul_eq_mul]

/-- Classical limit $\lim_{\lambda \to 0} S_{2, \lambda}(n, k) = S_2(n, k)$ to the Stirling numbers
of the second kind. -/
theorem tendsto_degStirlingSecond_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degStirlingSecond lam n k)
      (𝓝 0) (𝓝 (Nat.stirlingSecond n k : ℝ)) := by
  have hG : ∀ m : ℕ, Filter.Tendsto
      (fun lam : ℝ ↦ PowerSeries.coeff m (PowerSeries.degExp lam 1 - 1))
      (𝓝 0) (𝓝 (PowerSeries.coeff m (PowerSeries.degExp (0 : ℝ) 1 - 1))) := by
    intro m; simp only [map_sub, PowerSeries.coeff_degExp, PowerSeries.coeff_one,
      degenerateDescFactorial_def]
    exact ((tendsto_finsetProd _ fun j _ ↦ tendsto_const_nhds.sub
      (tendsto_const_nhds.mul Filter.tendsto_id)).const_smul _).sub tendsto_const_nhds
  have hpow := ((tendsto_coeff_pow hG k n).const_mul ((k.factorial : ℝ)⁻¹)).const_mul
    (n.factorial : ℝ)
  rw [← degStirlingSecond_zero_left n k, degStirlingSecond_def]
  simpa [degStirlingSecond_def, smul_eq_mul] using hpow

private lemma sum_egf_orthogonality {P Q : ℝ⟦X⟧} (hQ0 : PowerSeries.constantCoeff Q = 0)
    (hPQ : P.subst Q = PowerSeries.X) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        ((n.factorial : ℝ) * PowerSeries.coeff n (((k.factorial : ℝ)⁻¹ : ℝ) • Q ^ k)) *
          ((k.factorial : ℝ) * PowerSeries.coeff k (((m.factorial : ℝ)⁻¹ : ℝ) • P ^ m)) =
      if n = m then 1 else 0 := by
  have hQ_sub : PowerSeries.HasSubst Q := PowerSeries.HasSubst.of_constantCoeff_zero' hQ0
  have hsub_eq : (((m.factorial : ℝ)⁻¹ : ℝ) • P ^ m).subst Q =
      ((m.factorial : ℝ)⁻¹ : ℝ) • (PowerSeries.X : ℝ⟦X⟧) ^ m := by
    rw [PowerSeries.subst_smul hQ_sub, PowerSeries.subst_pow hQ_sub, hPQ]
  have hcoeff := congrArg (fun H ↦ (n.factorial : ℝ) * PowerSeries.coeff n H) hsub_eq
  have hrhs : (n.factorial : ℝ) *
      PowerSeries.coeff n (((m.factorial : ℝ)⁻¹ : ℝ) • (PowerSeries.X : ℝ⟦X⟧) ^ m) =
      if n = m then 1 else 0 := by
    simp only [PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
    split_ifs with hnm
    · subst hnm
      have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp [mul_inv_cancel₀ hn]
    · simp
  rw [PowerSeries.coeff_subst_eq_sum_range _ hQ0 n, Finset.mul_sum, hrhs] at hcoeff
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hcoeff
  rw [smul_eq_mul, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk]

/-- Orthogonality $\sum_{k=0}^{n} S_{2, \lambda}(n, k)\, S_{1, \lambda}(k, m) = \delta_{n, m}$ for
$\lambda \neq 0$. -/
theorem sum_degStirlingSecond_mul_degLogStirlingFirst {lam : ℝ} (hlam : lam ≠ 0) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * degLogStirlingFirst lam k m =
      if n = m then 1 else 0 :=
  sum_egf_orthogonality (by simp) (PowerSeries.subst_degLogOneAdd_degExp_sub_one_real hlam) n m

/-- Dual orthogonality $\sum_{k=0}^{n} S_{1, \lambda}(n, k)\, S_{2, \lambda}(k, m) = \delta_{n, m}$
for $\lambda \neq 0$. -/
theorem sum_degLogStirlingFirst_mul_degStirlingSecond {lam : ℝ} (hlam : lam ≠ 0) (n m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), degLogStirlingFirst lam n k * degStirlingSecond lam k m =
      if n = m then 1 else 0 :=
  sum_egf_orthogonality (PowerSeries.constantCoeff_degLogOneAdd lam)
    (PowerSeries.subst_degExp_sub_one_degLogOneAdd_real hlam) n m

/-! ### Degenerate Touchard--Bell polynomials and numbers -/

section DegTouchardBell
open _root_.Polynomial

/-- The $n$-th degenerate Bell polynomial $\mathrm{Bel}_{n, \lambda}(X) \in \mathbb{R}[X]$, defined
by $e_\lambda^X(e_\lambda(t) - 1) = \sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}(X)
\frac{t^n}{n!}$. -/
noncomputable def Polynomial.degTouchardBell (lam : ℝ) (n : ℕ) : ℝ[X] :=
  (n.factorial : ℝ) • PowerSeries.coeff n
    ((PowerSeries.degExp (C lam) X).subst (PowerSeries.degExp (C lam) 1 - 1))

/-- Unfolding identity for `Polynomial.degTouchardBell`. -/
theorem Polynomial.degTouchardBell_def (lam : ℝ) (n : ℕ) :
    Polynomial.degTouchardBell lam n = (n.factorial : ℝ) • PowerSeries.coeff n
      ((PowerSeries.degExp (C lam) X).subst (PowerSeries.degExp (C lam) 1 - 1)) := rfl

/-- The $n$-th degenerate Bell number $\mathrm{Bel}_{n, \lambda} = \mathrm{Bel}_{n, \lambda}(1)$. -/
noncomputable def degTouchardBellNumber (lam : ℝ) (n : ℕ) : ℝ :=
  (Polynomial.degTouchardBell lam n).eval 1

/-- Unfolding identity for `degTouchardBellNumber`. -/
theorem degTouchardBellNumber_def (lam : ℝ) (n : ℕ) :
    degTouchardBellNumber lam n = (Polynomial.degTouchardBell lam n).eval 1 := rfl
@[simp, grind =] theorem Polynomial.degTouchardBell_zero (lam : ℝ) :
    Polynomial.degTouchardBell lam 0 = 1 := by
  have hG0 : PowerSeries.constantCoeff (PowerSeries.degExp (C lam) 1 - 1) = 0 := by simp
  rw [Polynomial.degTouchardBell_def, PowerSeries.coeff_subst_eq_sum_range _ hG0 0,
    Finset.sum_range_one]; simp
@[simp, grind =] theorem degTouchardBellNumber_zero (lam : ℝ) :
    degTouchardBellNumber lam 0 = 1 := by simp [degTouchardBellNumber_def]

/-- Formal exponential generating series
$e_\lambda^X(e_\lambda(t) - 1) = \sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}(X) \frac{t^n}{n!}$
in $\mathbb{R}[X]\llbracket X \rrbracket$. -/
theorem PowerSeries.degExp_X_subst_degExp_sub_one (lam : ℝ) :
    (PowerSeries.degExp (Polynomial.C lam) Polynomial.X).subst
      (PowerSeries.degExp (Polynomial.C lam) 1 - 1) =
      PowerSeries.mk fun n ↦ (n.factorial : ℝ)⁻¹ • Polynomial.degTouchardBell lam n := by
  ext n
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_mk, Polynomial.degTouchardBell_def, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- Formal exponential generating series
$e_\lambda^x(e_\lambda(t) - 1) = \sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}(x) \frac{t^n}{n!}$
in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem PowerSeries.degExp_subst_degExp_sub_one (lam x : ℝ) :
    (PowerSeries.degExp lam x).subst (PowerSeries.degExp lam 1 - 1) =
      PowerSeries.mk fun n ↦ (Polynomial.degTouchardBell lam n).eval x / (n.factorial : ℝ) := by
  have hmap := congrArg (PowerSeries.map (evalRingHom x))
    (PowerSeries.degExp_X_subst_degExp_sub_one lam)
  rw [PowerSeries.map_subst_of_constantCoeff_zero (evalRingHom x) _ _ (by simp),
    PowerSeries.map_degExp, map_sub, PowerSeries.map_degExp,
    map_one (PowerSeries.map (evalRingHom x)), map_one (evalRingHom x),
    coe_evalRingHom, eval_C, eval_X] at hmap
  refine hmap.trans (PowerSeries.ext fun n ↦ ?_)
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    coe_evalRingHom, eval_smul, smul_eq_mul, div_eq_inv_mul]

/-- Formal exponential generating series
$e_\lambda(e_\lambda(t) - 1) = \sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda} \frac{t^n}{n!}$
of the degenerate Bell numbers in $\mathbb{R}\llbracket X \rrbracket$. -/
theorem PowerSeries.degExp_one_subst_degExp_sub_one (lam : ℝ) :
    (PowerSeries.degExp lam 1).subst (PowerSeries.degExp lam 1 - 1) =
      PowerSeries.mk fun n ↦ degTouchardBellNumber lam n / (n.factorial : ℝ) :=
  PowerSeries.degExp_subst_degExp_sub_one lam 1

/-- Explicit Pochhammer expansion
$\mathrm{Bel}_{n, \lambda}(X) = \sum_{k=0}^{n} S_{2, \lambda}(n, k) (X)_{k, \lambda}$
in $\mathbb{R}[X]$. -/
theorem Polynomial.degTouchardBell_eq_sum (lam : ℝ) (n : ℕ) :
    Polynomial.degTouchardBell lam n =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k • degenerateDescPochhammer ℝ lam k := by
  have hG0 : PowerSeries.constantCoeff (PowerSeries.degExp (C lam) 1 - 1) = 0 := by simp
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Polynomial.degTouchardBell_def, PowerSeries.coeff_subst_eq_sum_range _ hG0 n,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpoch : degenerateDescFactorial (C lam) X k = degenerateDescPochhammer ℝ lam k := by
    rw [degenerateDescFactorial_def, degenerateDescPochhammer_def]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [map_mul, map_natCast]
  have hC : (C lam : ℝ[X]) = algebraMap ℝ ℝ[X] lam := rfl
  have hinv : (k.factorial : ℚ)⁻¹ • degenerateDescPochhammer ℝ lam k =
      algebraMap ℝ ℝ[X] (k.factorial : ℝ)⁻¹ * degenerateDescPochhammer ℝ lam k := by
    rw [Algebra.smul_def, ← RingHom.map_rat_algebraMap (algebraMap ℝ ℝ[X])]; simp
  rw [smul_eq_mul, PowerSeries.coeff_degExp, hpoch, hC,
    PowerSeries.coeff_degExp_sub_one_pow (A := ℝ[X]), hinv, Algebra.smul_def, Algebra.smul_def,
    mul_comm _ (algebraMap ℝ ℝ[X] _), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
  congr 1; field_simp [hn, hk]

/-- Evaluation formula $\mathrm{Bel}_{n, \lambda}(x) = \sum_{k=0}^{n} S_{2, \lambda}(n, k)
(x)_{k, \lambda}$ for $x \in \mathbb{R}$. -/
@[simp] theorem Polynomial.eval_degTouchardBell (lam : ℝ) (n : ℕ) (x : ℝ) :
    (Polynomial.degTouchardBell lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), degStirlingSecond lam n k * degenerateDescFactorial lam x k := by
  rw [Polynomial.degTouchardBell_eq_sum, eval_finsetSum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [eval_smul, eval_degenerateDescPochhammer, smul_eq_mul]
@[simp] theorem Polynomial.degTouchardBell_zero_left (n : ℕ) :
    Polynomial.degTouchardBell 0 n = Polynomial.touchardBell n := by
  rw [Polynomial.degTouchardBell_eq_sum, Polynomial.touchardBell_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [degStirlingSecond_zero_left, degenerateDescPochhammer_zero_left, Algebra.smul_def,
      algebraMap_eq]

end DegTouchardBell

/-! ### Formal and real polylogarithms and degenerate polylogarithms -/

namespace PowerSeries
open _root_.PowerSeries

section PolylogSeries

variable (A : Type*) [CommRing A] [Algebra ℝ A]

/-- The formal polylogarithm power series $\mathrm{Li}_k(X) = \sum_{n=1}^{\infty} X^n / n^k$. -/
noncomputable def polylogSeries (k : ℤ) : A⟦X⟧ :=
  mk fun n ↦ if n = 0 then 0 else algebraMap ℝ A (1 / ((n : ℝ) ^ k))

/-- Unfolding identity for `PowerSeries.polylogSeries`. -/
theorem polylogSeries_def (k : ℤ) :
    polylogSeries A k = mk fun n ↦ if n = 0 then 0 else algebraMap ℝ A (1 / ((n : ℝ) ^ k)) := rfl

/-- The formal degenerate polylogarithm power series
$\mathrm{Li}_{k, \lambda}(X) = \sum_{n=1}^{\infty} \frac{(-\lambda)^{n-1} (1)_{n, 1/\lambda}}
{(n - 1)!\, n^k} X^n \in A\llbracket X \rrbracket$ for $\lambda \neq 0$, extended continuously at
$\lambda = 0$ by $\mathrm{Li}_k(X)$. -/
noncomputable def degPolylogSeries (lam : ℝ) (k : ℤ) : A⟦X⟧ :=
  if lam = 0 then polylogSeries A k else mk fun n ↦ if n = 0 then 0 else algebraMap ℝ A
    ((-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n /
      (((n - 1).factorial : ℝ) * ((n : ℝ) ^ k)))

/-- Unfolding identity for `PowerSeries.degPolylogSeries`. -/
theorem degPolylogSeries_def (lam : ℝ) (k : ℤ) :
    degPolylogSeries A lam k = if lam = 0 then polylogSeries A k else
      mk fun n ↦ if n = 0 then 0 else algebraMap ℝ A
        ((-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n /
          (((n - 1).factorial : ℝ) * ((n : ℝ) ^ k))) := rfl

variable {A}

@[simp, grind =] theorem coeff_polylogSeries_zero (k : ℤ) :
    coeff 0 (polylogSeries A k) = 0 := by simp [polylogSeries_def]
@[simp, grind =] theorem coeff_polylogSeries_succ (k : ℤ) (n : ℕ) :
    coeff (n + 1) (polylogSeries A k) = algebraMap ℝ A (1 / (((n + 1 : ℕ) : ℝ) ^ k)) := by
  simp [polylogSeries_def]
/-- Positive-degree coefficient formula for `PowerSeries.polylogSeries`. -/
theorem coeff_polylogSeries_of_pos (k : ℤ) {n : ℕ} (hn : 0 < n) :
    coeff n (polylogSeries A k) = algebraMap ℝ A (1 / ((n : ℝ) ^ k)) := by
  simp [polylogSeries_def, hn.ne']
@[simp] theorem constantCoeff_polylogSeries (k : ℤ) : constantCoeff (polylogSeries A k) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_polylogSeries_zero]
/-- `PowerSeries.polylogSeries A k` has zero constant term and admits substitution. -/
theorem hasSubst_polylogSeries (k : ℤ) : HasSubst (polylogSeries A k) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_polylogSeries k)
@[simp] theorem map_polylogSeries {B : Type*} [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (k : ℤ) :
    map (f : A →+* B) (polylogSeries A k) = polylogSeries B k := by ext n; cases n <;> simp

@[simp, grind =] theorem degPolylogSeries_zero_left (k : ℤ) :
    degPolylogSeries A 0 k = polylogSeries A k := by simp [degPolylogSeries_def]

/-- Series expansion of `PowerSeries.degPolylogSeries A lam k` for $\lambda \neq 0$. -/
theorem degPolylogSeries_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) :
    degPolylogSeries A lam k = mk fun n ↦ if n = 0 then 0 else algebraMap ℝ A
      ((-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n /
        (((n - 1).factorial : ℝ) * ((n : ℝ) ^ k))) :=
  by simp [degPolylogSeries_def, hlam]

@[simp, grind =] theorem coeff_degPolylogSeries_zero (lam : ℝ) (k : ℤ) :
    coeff 0 (degPolylogSeries A lam k) = 0 := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · simp [degPolylogSeries_of_ne_zero hlam]

@[simp, grind =] theorem coeff_degPolylogSeries_one (lam : ℝ) (k : ℤ) :
    coeff 1 (degPolylogSeries A lam k) = 1 := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · simp [degPolylogSeries_of_ne_zero hlam]

/-- Successor-degree coefficient formula for `PowerSeries.degPolylogSeries` when
$\lambda \neq 0$. -/
@[simp, grind =] theorem coeff_degPolylogSeries_succ {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ)
    (n : ℕ) : coeff (n + 1) (degPolylogSeries A lam k) = algebraMap ℝ A
      ((-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) /
        ((n.factorial : ℝ) * (((n + 1 : ℕ) : ℝ) ^ k))) := by
  simp [degPolylogSeries_of_ne_zero hlam]

/-- Positive-degree coefficient formula for `PowerSeries.degPolylogSeries` when
$\lambda \neq 0$. -/
theorem coeff_degPolylogSeries_of_pos {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {n : ℕ} (hn : 0 < n) :
    coeff n (degPolylogSeries A lam k) = algebraMap ℝ A
      ((-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n /
        (((n - 1).factorial : ℝ) * ((n : ℝ) ^ k))) := by
  simp [degPolylogSeries_of_ne_zero hlam, hn.ne']

@[simp] theorem constantCoeff_degPolylogSeries (lam : ℝ) (k : ℤ) :
    constantCoeff (degPolylogSeries A lam k) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degPolylogSeries_zero]

/-- `PowerSeries.degPolylogSeries A lam k` has zero constant term and admits substitution. -/
theorem hasSubst_degPolylogSeries (lam : ℝ) (k : ℤ) : HasSubst (degPolylogSeries A lam k) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_degPolylogSeries lam k)

@[simp] theorem map_degPolylogSeries {B : Type*} [CommRing B] [Algebra ℝ B]
    (f : A →ₐ[ℝ] B) (lam : ℝ) (k : ℤ) :
    map (f : A →+* B) (degPolylogSeries A lam k) = degPolylogSeries B lam k := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · ext n
    cases n with
    | zero => simp
    | succ m =>
      simp [coeff_degPolylogSeries_succ hlam]

end PolylogSeries

/-- At index $k = 1$, the formal polylogarithm satisfies $\mathrm{Li}_1(X) = -\log(1 - X)$ in
$A\llbracket X \rrbracket$. -/
theorem polylogSeries_one (A : Type*) [CommRing A] [Algebra ℚ A] [Algebra ℝ A] :
    polylogSeries A 1 = -(log A).subst (-X) := by
  rw [(by simp : (-X : A⟦X⟧) = (-1 : A) • X), ← rescale_eq_subst]
  ext n; rw [map_neg, coeff_rescale]
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_polylogSeries_succ, coeff_log, ite_eq_right (Nat.succ_ne_zero m), zpow_one]
    have hrat : algebraMap ℚ A ((-1 : ℚ) ^ (m + 1 + 1) / ((m + 1 : ℕ) : ℚ)) =
        algebraMap ℝ A ((-1 : ℝ) ^ (m + 2) / ((m + 1 : ℕ) : ℝ)) := by
      rw [← RingHom.map_rat_algebraMap (algebraMap ℝ A)]; simp
    have hneg1 : (-1 : A) ^ (m + 1) = algebraMap ℝ A ((-1 : ℝ) ^ (m + 1)) := by simp
    rw [hrat, hneg1, ← map_mul, ← map_neg]; congr 1
    have hpow : (-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 2) = -1 := by
      rw [← pow_add, show m + 1 + (m + 2) = 2 * (m + 1) + 1 by omega, pow_add, pow_mul]; norm_num
    rw [← mul_div_assoc, hpow]; ring

/-- At index $k = 1$, the formal degenerate polylogarithm satisfies
$\mathrm{Li}_{1, \lambda}(X) = -\log_\lambda(1 - X)$ in $A\llbracket X \rrbracket$. -/
theorem degPolylogSeries_one (A : Type*) [CommRing A] [Algebra ℚ A] [Algebra ℝ A] (lam : ℝ) :
    degPolylogSeries A lam 1 = -(degLogOneAdd A lam).subst (-X) := by
  by_cases hlam : lam = 0
  · subst hlam; simp [polylogSeries_one]
  · rw [(by simp : (-X : A⟦X⟧) = (-1 : A) • X), ← rescale_eq_subst]
    ext n; rw [map_neg, coeff_rescale]
    cases n with
    | zero => simp
    | succ m =>
      rw [coeff_degPolylogSeries_succ hlam, coeff_degLogOneAdd_succ hlam, zpow_one]
      have hneg1 : (-1 : A) ^ (m + 1) = algebraMap ℝ A ((-1 : ℝ) ^ (m + 1)) := by simp
      rw [hneg1, ← map_mul, ← map_neg]; congr 1
      have hpow : -((-1 : ℝ) ^ (m + 1)) = (-1 : ℝ) ^ m := by rw [pow_succ]; ring
      have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.factorial_succ m, neg_eq_neg_one_mul lam, mul_pow, neg_mul_eq_neg_mul, hpow]
      push_cast; field_simp [hm, hm1]

end PowerSeries

namespace Real
open _root_.Real

/-- The real integer-index polylogarithm
$\mathrm{Li}_k(x) = \sum_{n=0}^{\infty} \frac{x^{n + 1}}{(n + 1)^k}$. -/
noncomputable def polylogInt (k : ℤ) (x : ℝ) : ℝ := ∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℝ) ^ k)

/-- Unfolding identity for `Real.polylogInt`. -/
theorem polylogInt_def (k : ℤ) (x : ℝ) :
    polylogInt k x = ∑' n : ℕ, x ^ (n + 1) / ((n + 1 : ℝ) ^ k) := rfl

private lemma tendsto_one_sub_div_add (c : ℝ) (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ 1 - c / ((n : ℝ) + (d : ℝ))) Filter.atTop (𝓝 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ c * ((n : ℝ) + (d : ℝ))⁻¹) Filter.atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ (d : ℝ) tendsto_natCast_atTop_atTop))
  simpa [div_eq_mul_inv] using tendsto_const_nhds.sub h0

private lemma tendsto_succ_div_succ_zpow (k : ℤ) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ)) ^ k) Filter.atTop (𝓝 1) := by
  have hrat : Filter.Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n + 2 : ℝ)) Filter.atTop (𝓝 1) := by
    refine (tendsto_one_sub_div_add 1 2).congr fun n ↦ ?_
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    push_cast; field_simp [hn2]; ring
  simpa using hrat.zpow₀ k (Or.inl one_ne_zero)

private lemma summable_of_mul_tendsto_lt_one {a c : ℕ → ℝ} {l : ℝ} (hl : |l| < 1)
    (hc : Filter.Tendsto c Filter.atTop (𝓝 l)) (hrec : ∀ n, a (n + 1) = c n * a n) :
    Summable a := by
  have hc_norm : Filter.Tendsto (fun n ↦ ‖c n‖) Filter.atTop (𝓝 |l|) := by
    simpa [Real.norm_eq_abs] using hc.norm
  obtain ⟨r, hlr, hr1⟩ := exists_between hl
  refine summable_of_ratio_norm_eventually_le hr1 ?_
  filter_upwards [hc_norm.eventually (ge_mem_nhds hlr)] with n hn
  rw [hrec n, norm_mul]; exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

/-- Convergent series expansion $\sum_{n=0}^{\infty} \frac{x^{n + 1}}{(n + 1)^k} = \mathrm{Li}_k(x)$
for $k \in \mathbb{Z}$ and $|x| < 1$. -/
theorem hasSum_polylogInt (k : ℤ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ k)) (polylogInt k x) := by
  rw [polylogInt_def]
  refine (summable_of_mul_tendsto_lt_one hx
    (by simpa using (tendsto_succ_div_succ_zpow k).mul (tendsto_const_nhds (x := x)))
    fun n ↦ ?_).hasSum
  rw [div_zpow, show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring, pow_succ]
  have hn1 : ((n : ℝ) + 1) ^ k ≠ 0 := zpow_ne_zero k (by positivity)
  have hn2 : ((n : ℝ) + 2) ^ k ≠ 0 := zpow_ne_zero k (by positivity)
  field_simp [hn1, hn2]

/-- At index $k = 1$, $\mathrm{Li}_1(x) = -\log(1 - x)$ on $|x| < 1$. -/
theorem polylogInt_one {x : ℝ} (hx : |x| < 1) : polylogInt 1 x = -log (1 - x) := by
  have hnx : |-x| < 1 := by simpa using hx
  have hlog : HasSum (fun n : ℕ ↦
      (Nat.signedStirlingFirst (n + 1) 1 : ℝ) * (-x) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (log (1 - x)) := by
    simpa [Finset.sum_range_one, sub_eq_add_neg] using
      (hasSum_nat_add_iff' 1).mpr (hasSum_signedStirlingFirst_div_factorial 1 hnx)
  refine (hasSum_polylogInt 1 hx).unique (hlog.neg.congr_fun fun n ↦ ?_)
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpow : (-1 : ℝ) ^ n * (-x) ^ (n + 1) = -(x ^ (n + 1)) := by
    rw [neg_eq_neg_one_mul x, mul_pow, ← mul_assoc, ← pow_add,
      show n + (n + 1) = 2 * n + 1 by omega, pow_add, pow_mul]; norm_num
  rw [Nat.signedStirlingFirst_one_right, Nat.factorial_succ, zpow_one]
  push_cast; rw [mul_right_comm ((-1 : ℝ) ^ n), hpow]; field_simp [hn, hn1]

/-- The real degenerate polylogarithm
$\mathrm{Li}_{k, \lambda}(x) = \sum_{n=0}^{\infty} \frac{(-\lambda)^n (1)_{n + 1, 1/\lambda}}
{n!\, (n + 1)^k} x^{n + 1}$ for $\lambda \neq 0$, extended continuously at $\lambda = 0$ by
$\mathrm{Li}_k(x)$. -/
noncomputable def degPolylog (lam : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  if lam = 0 then polylogInt k x else
    ∑' n : ℕ, (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) /
      ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ k)) * x ^ (n + 1)

/-- Unfolding identity for `Real.degPolylog`. -/
theorem degPolylog_def (lam : ℝ) (k : ℤ) (x : ℝ) :
    degPolylog lam k x = if lam = 0 then polylogInt k x else
      ∑' n : ℕ, (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) /
        ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ k)) * x ^ (n + 1) := rfl

@[simp, grind =] theorem degPolylog_zero_left (k : ℤ) (x : ℝ) :
    degPolylog 0 k x = polylogInt k x := by simp [degPolylog_def]

/-- `tsum` formula for `Real.degPolylog` when $\lambda \neq 0$. -/
theorem degPolylog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) (x : ℝ) :
    degPolylog lam k x = ∑' n : ℕ, (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) /
      ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ k)) * x ^ (n + 1) := by
  simp [degPolylog_def, hlam]

/-- Convergent series expansion
$\sum_{n=0}^{\infty} \frac{(-\lambda)^n (1)_{n + 1, 1/\lambda}}{n!\, (n + 1)^k} x^{n + 1}
= \mathrm{Li}_{k, \lambda}(x)$ for $\lambda \neq 0$, $k \in \mathbb{Z}$, and $|x| < 1$. -/
theorem hasSum_degPolylog {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) /
        ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ k)) * x ^ (n + 1)) (degPolylog lam k x) := by
  rw [degPolylog_of_ne_zero hlam]
  have hfac1 : Filter.Tendsto (fun n : ℕ ↦ 1 - lam / (n + 1 : ℝ)) Filter.atTop (𝓝 1) := by
    simpa using tendsto_one_sub_div_add lam 1
  refine (summable_of_mul_tendsto_lt_one hx
    (by simpa using (hfac1.mul (tendsto_succ_div_succ_zpow k)).mul (tendsto_const_nhds (x := x)))
    fun n ↦ ?_).hasSum
  rw [pow_succ (-lam), degenerateDescFactorial_succ, Nat.factorial_succ, div_zpow,
    show ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 by push_cast; ring, pow_succ x (n + 1)]
  have hn_pos : (n : ℝ) + 1 ≠ 0 := by positivity
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hz1 : ((n : ℝ) + 1) ^ k ≠ 0 := zpow_ne_zero k hn_pos
  have hz2 : ((n : ℝ) + 2) ^ k ≠ 0 := zpow_ne_zero k (by positivity)
  push_cast; field_simp [hlam, hn_pos, hfac_ne, hz1, hz2]; ring

/-- `tsum` expansion $\mathrm{Li}_{k, \lambda}(x) = \sum_{n=0}^{\infty}
\frac{(-\lambda)^n (1)_{n + 1, 1/\lambda}}{n!\, (n + 1)^k} x^{n + 1}$ for $\lambda \neq 0$,
$k \in \mathbb{Z}$, and $|x| < 1$. -/
theorem tsum_degPolylog {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {x : ℝ} (hx : |x| < 1) :
    degPolylog lam k x = ∑' n : ℕ, (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) /
      ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ k)) * x ^ (n + 1) :=
  (hasSum_degPolylog hlam k hx).tsum_eq.symm

/-- At index $k = 1$, $\mathrm{Li}_{1, \lambda}(x) = -\log_\lambda(1 - x)$ for all
$\lambda \in \mathbb{R}$ and $|x| < 1$. -/
theorem degPolylog_one (lam : ℝ) {x : ℝ} (hx : |x| < 1) :
    degPolylog lam 1 x = -degLogOneAdd lam (-x) := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa [sub_eq_add_neg] using polylogInt_one hx
  · have hnx : |-x| < 1 := by simpa using hx
    refine (hasSum_degPolylog hlam 1 hx).unique
      ((hasSum_degLogOneAdd hlam hnx).neg.congr_fun fun n ↦ ?_)
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hsign : -((lam ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1)) * (-x) ^ (n + 1)) =
        (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) * x ^ (n + 1) := by
      rw [neg_eq_neg_one_mul x, neg_eq_neg_one_mul lam, mul_pow, mul_pow, pow_succ (-1 : ℝ) n]; ring
    rw [Nat.factorial_succ, zpow_one]
    push_cast; field_simp [hn, hn1]; linear_combination hsign

end Real

end Papers.arxiv_2106_14751
