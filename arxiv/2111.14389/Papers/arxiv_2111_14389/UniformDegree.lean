module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P Vanchinathan, Krithika M, "An Infinite,
   Two-parameter Family of Polynomials with Factorization Similar to $X^m-1$", arXiv:2111.14389,
   https://arxiv.org/abs/2111.14389, DOI: https://doi.org/10.1080/00927872.2022.2100898.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2111_14389.Defs

import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Degree Examples and Integer Shifts

This module formalizes the uniform-degree results from Section 2 of
M. Krithika and P. Vanchinathan, *An Infinite, Two-parameter Family of Polynomials with
Factorization Similar to $X^m - 1$* (`arXiv:2111.14389`):

- **Sharp characterization of `1 + √d`**: for a non-square integer $d$ and any $s$ with
  $s^2 = d$ in a characteristic-zero field, $1 + s$ has uniform degree $2$ if and only if
  $d \neq -1$ and $d \neq -3$. In particular, for squarefree $d$, $1 + \sqrt{d}$ has uniform
  degree $2$ if and only if $d \notin \{1, -1, -3\}$, together with explicit counterexamples for
  $d = -1$, $d = -3$, and $d = 1$.
- **Integer shifts of algebraic numbers**: for any algebraic element $\alpha$ over $\mathbb{Q}$,
  all but finitely many integers $k \in \mathbb{Z}$ have the property that $\alpha + k$ has
  uniform degree equal to the degree of $\alpha$, proved algebraically using the finiteness of
  roots of unity in the splitting field of $\mathrm{minpoly}_{\mathbb{Q}}(\alpha)$.

## Main declarations

- `Papers.arxiv_2111_14389.hasUniformDegreeOf_one_add_sqrt_iff`
- `Papers.arxiv_2111_14389.not_hasUniformDegreeOf_one_add_I`
- `Papers.arxiv_2111_14389.not_hasUniformDegreeOf_one_add_sqrt_neg_three`
- `Papers.arxiv_2111_14389.not_hasUniformDegreeOf_one_add_sqrt_one`
- `Papers.arxiv_2111_14389.hasUniformDegreeOf_one_add_sqrt_of_squarefree`
- `Papers.arxiv_2111_14389.hasUniformDegreeOf_one_add_real_sqrt`
- `Papers.arxiv_2111_14389.hasUniformDegreeOf_one_add_complex_sqrt`
- `Papers.arxiv_2111_14389.finite_not_hasUniformDegreeOf_add_int`
- `Papers.arxiv_2111_14389.lemma1_exists_add_int_hasUniformDegreeOf`

## Source correspondence

- `main.tex` (`arXiv:2111.14389`), Section 2:
  Example (`1 + √d`, lines 96–98) and Lemma 1 (existence of an integer shift `α + k` of
  uniform degree, lines 105–144).

## Formalization Notes

The Example in Section 2 (`main.tex`, lines 96–98) asserts that `1 + √d` has uniform degree `2`
for every squarefree integer `d`. This fails for `d = 1` (degree `1`, or `0` for the negative
square root), `d = -1` (since `(1 + i)^4 = -4`), and `d = -3` (since `(1 + √(-3))^3 = -8`).
All three counterexamples and the sharp repaired characterization `d ∉ {1, -1, -3}` are proved
below under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2111_14389

open Polynomial IntermediateField

section QuadraticExample

private lemma rat_sq_ne_int_of_non_square {d : ℤ} (hnsq : ∀ n : ℤ, n ^ 2 ≠ d) (q : ℚ) :
    q ^ 2 ≠ (d : ℚ) := by
  intro hq
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (q.num : ℚ) ^ 2 = (d : ℚ) * (q.den : ℚ) ^ 2 := by
    have hq' : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    rw [← hq', div_pow] at hq
    exact (div_eq_iff (pow_ne_zero 2 hden_ne)).mp hq
  have hint : q.num ^ 2 = d * (q.den : ℤ) ^ 2 := by
    exact_mod_cast hmul
  have habs : q.num.natAbs ^ 2 = d.natAbs * q.den ^ 2 := by
    have h := congrArg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using h
  have hdvd : q.den ∣ q.num.natAbs ^ 2 := by
    refine ⟨d.natAbs * q.den, ?_⟩
    rw [habs]
    ring
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 2) := q.reduced.symm.pow_right 2
  have hden1 : q.den = 1 := by
    have hgcd := hcop.gcd_eq_one
    rwa [Nat.gcd_eq_left hdvd] at hgcd
  rw [hden1] at hint
  simp only [Nat.cast_one, one_pow, mul_one] at hint
  exact hnsq q.num hint

private lemma not_mem_rat_of_sq_eq_int {K : Type*} [Field K] [CharZero K]
    {d : ℤ} {s : K} (hs : s ^ 2 = (d : K)) (hnsq : ∀ n : ℤ, n ^ 2 ≠ d) (q : ℚ) :
    (q : K) ≠ s := by
  intro hq
  apply rat_sq_ne_int_of_non_square hnsq q
  apply Rat.cast_injective (α := K)
  push_cast
  rw [hq, hs]

private lemma degree_linear_lt_sq (b c : ℚ) :
    (C b * X + C c).degree < (X ^ 2 : ℚ[X]).degree := by
  calc (C b * X + C c).degree
      ≤ max (C b * X).degree (C c).degree := degree_add_le _ _
    _ ≤ max (1 : WithBot ℕ) 0 := by
        gcongr
        · exact (degree_mul_le (C b) X).trans
            (by simpa using add_le_add (degree_C_le (a := b)) (degree_X_le (R := ℚ)))
        · exact degree_C_le
    _ < (X ^ 2 : ℚ[X]).degree := by simp

private lemma natDegree_quadratic (b c : ℚ) :
    (X ^ 2 + C b * X + C c : ℚ[X]).natDegree = 2 := by
  have hq : (X ^ 2 + C b * X + C c : ℚ[X]) = X ^ 2 + (C b * X + C c) := by ring
  rw [hq, natDegree_add_eq_left_of_degree_lt (degree_linear_lt_sq b c), natDegree_X_pow]

private lemma minpoly_eq_quadratic {K : Type*} [Field K] [CharZero K]
    {x : K} {b c : ℚ} (hx : ∀ r : ℚ, (r : K) ≠ x)
    (hroot : x ^ 2 + (b : K) * x + (c : K) = 0) :
    minpoly ℚ x = X ^ 2 + C b * X + C c := by
  let q : ℚ[X] := X ^ 2 + C b * X + C c
  have hq_monic : q.Monic := by
    have hq_eq : q = X ^ 2 + (C b * X + C c) := by ring
    rw [hq_eq]
    exact (monic_X_pow 2).add_of_left (degree_linear_lt_sq b c)
  have hq_deg : q.natDegree = 2 := natDegree_quadratic b c
  have hq_aeval : aeval x q = 0 := by
    simp only [q, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
    exact hroot
  have hint : IsIntegral ℚ x := ⟨q, hq_monic, by rwa [← aeval_def]⟩
  have hdvd : minpoly ℚ x ∣ q := minpoly.dvd ℚ x hq_aeval
  have hle : (minpoly ℚ x).natDegree ≤ 2 := by
    rw [← hq_deg]
    exact natDegree_le_of_dvd hdvd hq_monic.ne_zero
  have hpos : 0 < (minpoly ℚ x).natDegree := (minpoly.irreducible hint).natDegree_pos
  have hne1 : (minpoly ℚ x).natDegree ≠ 1 := by
    intro h1
    have hlin := (minpoly.monic hint).eq_X_add_C h1
    have h0 : aeval x (X + C ((minpoly ℚ x).coeff 0)) = 0 := by
      rw [← hlin]
      exact minpoly.aeval ℚ x
    simp only [map_add, aeval_X, aeval_C, eq_ratCast] at h0
    apply hx (-((minpoly ℚ x).coeff 0))
    push_cast
    linear_combination -h0
  have hdeg_eq : (minpoly ℚ x).natDegree = q.natDegree := by omega
  obtain ⟨u, hu⟩ := hdvd
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hu
    exact hq_monic.ne_zero hu
  have hu_deg : u.natDegree = 0 := by
    have hmul_deg := natDegree_mul (minpoly.ne_zero hint) hu_ne
    rw [← hu, hdeg_eq] at hmul_deg
    omega
  have hu_monic : u.Monic := by
    change u.leadingCoeff = 1
    calc u.leadingCoeff
        = (minpoly ℚ x).leadingCoeff * u.leadingCoeff := by
            rw [(minpoly.monic hint).leadingCoeff, one_mul]
      _ = (minpoly ℚ x * u).leadingCoeff := (Polynomial.leadingCoeff_mul _ _).symm
      _ = 1 := by rw [← hu, hq_monic.leadingCoeff]
  have hu_one : u = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
    have hlc : u.coeff 0 = 1 := by
      rw [← hu_deg]
      exact hu_monic.leadingCoeff
    rw [hlc, map_one]
  rw [hu_one, mul_one] at hu
  exact hu.symm

/-- Integer recurrence computing the coefficients of `(1 + s) ^ m = a m + b m * s` when
`s ^ 2 = d`. -/
private def sqrtPowCoeffs (d : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 =>
    let p := sqrtPowCoeffs d n
    (p.1 + d * p.2, p.1 + p.2)

private lemma one_add_sqrt_pow_eq {K : Type*} [Field K]
    {d : ℤ} {s : K} (hs : s ^ 2 = (d : K)) (m : ℕ) :
    (1 + s) ^ m = ((sqrtPowCoeffs d m).1 : K) + ((sqrtPowCoeffs d m).2 : K) * s ∧
      (1 - s) ^ m = ((sqrtPowCoeffs d m).1 : K) - ((sqrtPowCoeffs d m).2 : K) * s := by
  induction m with
  | zero =>
    simp [sqrtPowCoeffs]
  | succ n ih =>
    rcases ih with ⟨ih1, ih2⟩
    simp only [sqrtPowCoeffs, pow_succ, ih1, ih2]
    push_cast
    constructor <;> linear_combination (sqrtPowCoeffs d n).2 * hs

private lemma sqrtPowCoeffs_snd_pos {d : ℤ} (hd : 0 < d) (m : ℕ) :
    0 < (sqrtPowCoeffs d m).1 ∧ 0 ≤ (sqrtPowCoeffs d m).2 := by
  induction m with
  | zero =>
    simp [sqrtPowCoeffs]
  | succ n ih =>
    simp only [sqrtPowCoeffs]
    constructor <;> nlinarith

private lemma sqrtPowCoeffs_snd_ne_zero_of_pos {d : ℤ} (hd : 0 < d) {m : ℕ} (hm : m ≠ 0) :
    (sqrtPowCoeffs d m).2 ≠ 0 := by
  cases m with
  | zero => exact absurd rfl hm
  | succ n =>
    simp only [sqrtPowCoeffs]
    have ⟨h1, h2⟩ := sqrtPowCoeffs_snd_pos hd n
    omega

private lemma natDegree_minpoly_one_add_sqrt {K : Type*} [Field K] [CharZero K]
    {d : ℤ} {s : K} (hs : s ^ 2 = (d : K)) (hnsq : ∀ n : ℤ, n ^ 2 ≠ d) :
    (minpoly ℚ (1 + s)).natDegree = 2 := by
  have hx : ∀ r : ℚ, (r : K) ≠ 1 + s := by
    intro r hr
    apply not_mem_rat_of_sq_eq_int hs hnsq (r - 1)
    push_cast
    linear_combination hr
  have hroot :
      (1 + s) ^ 2 + ((-2 : ℚ) : K) * (1 + s) + ((1 - (d : ℚ) : ℚ) : K) = 0 := by
    push_cast
    linear_combination hs
  rw [minpoly_eq_quadratic hx hroot]
  exact natDegree_quadratic (-2) (1 - d)

private lemma isIntegral_one_add_sqrt {K : Type*} [Field K] [CharZero K]
    {d : ℤ} {s : K} (hs : s ^ 2 = (d : K)) :
    IsIntegral ℚ (1 + s) := by
  let q : ℚ[X] := X ^ 2 + (C (-2 : ℚ) * X + C (1 - (d : ℚ)))
  refine ⟨q, (monic_X_pow 2).add_of_left (degree_linear_lt_sq (-2) (1 - d)), ?_⟩
  rw [← aeval_def]
  simp only [q, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
  push_cast
  linear_combination hs

private lemma natDegree_minpoly_ratCast {K : Type*} [Field K] [CharZero K] (q : ℚ) :
    (minpoly ℚ (q : K)).natDegree = 1 := by
  have h : minpoly ℚ (q : K) = X - C q := by
    simpa [eq_ratCast] using
      minpoly.eq_X_sub_C_of_algebraMap_inj (B := K) q (algebraMap ℚ K).injective
  rw [h, natDegree_X_sub_C]

/-- For any non-square integer `d` and any square root `s` of `d` in a characteristic-zero
field, `1 + s` has uniform degree `2` over `ℚ` if and only if `d ≠ -1` and `d ≠ -3`. -/
theorem hasUniformDegreeOf_one_add_sqrt_iff {K : Type*} [Field K] [CharZero K]
    {d : ℤ} {s : K} (hs : s ^ 2 = (d : K)) (hnsq : ∀ n : ℤ, n ^ 2 ≠ d) :
    HasUniformDegreeOf (1 + s) 2 ↔ d ≠ -1 ∧ d ≠ -3 := by
  have hdeg2 : (minpoly ℚ (1 + s)).natDegree = 2 := natDegree_minpoly_one_add_sqrt hs hnsq
  constructor
  · intro h
    have hu : HasUniformDegree (1 + s) := h.hasUniformDegree
    constructor
    · intro hd
      subst hd
      have hpow4 : (1 + s) ^ 4 = ((-4 : ℚ) : K) := by
        push_cast
        have hs' : s ^ 2 = -1 := by simpa using hs
        linear_combination (s ^ 2 + 4 * s + 5) * hs'
      have hdeg4 := hu.natDegree_minpoly_pow (m := 4) (by decide)
      rw [hpow4, natDegree_minpoly_ratCast, hdeg2] at hdeg4
      exact absurd hdeg4 (by decide)
    · intro hd
      subst hd
      have hpow3 : (1 + s) ^ 3 = ((-8 : ℚ) : K) := by
        push_cast
        have hs' : s ^ 2 = -3 := by simpa using hs
        linear_combination (s + 3) * hs'
      have hdeg3 := hu.natDegree_minpoly_pow (m := 3) (by decide)
      rw [hpow3, natDegree_minpoly_ratCast, hdeg2] at hdeg3
      exact absurd hdeg3 (by decide)
  · rintro ⟨hd1, hd3⟩
    rw [hasUniformDegreeOf_iff]
    refine ⟨?_, hdeg2⟩
    rw [hasUniformDegree_iff_nat]
    have hne0 : 1 + s ≠ 0 := by
      intro h0
      apply not_mem_rat_of_sq_eq_int hs hnsq (-1)
      push_cast
      linear_combination -h0
    refine ⟨isIntegral_one_add_sqrt hs, hne0, fun m hm ↦ ?_⟩
    rw [hdeg2]
    set a : ℤ := (sqrtPowCoeffs d m).1
    set b : ℤ := (sqrtPowCoeffs d m).2
    have hpow := one_add_sqrt_pow_eq hs m
    have hpow1 : (1 + s) ^ m = (a : K) + (b : K) * s := hpow.1
    have hpow2 : (1 - s) ^ m = (a : K) - (b : K) * s := hpow.2
    have hb_ne : b ≠ 0 := by
      intro hb0
      have hd_ne0 : d ≠ 0 := fun h0 ↦ hnsq 0 (by simp [h0])
      rcases lt_or_gt_of_ne hd_ne0 with hd_neg | hd_pos
      · have h1ms_ne : 1 - s ≠ 0 := by
          intro h0
          apply not_mem_rat_of_sq_eq_int hs hnsq 1
          push_cast
          linear_combination h0
        have h1md_ne : (1 - (d : ℚ)) ≠ 0 := by
          have : (1 : ℚ) - (d : ℚ) > 0 := by
            have hd_q : (d : ℚ) < 0 := Int.cast_lt_zero.mpr hd_neg
            linarith
          linarith
        have h1md_K_ne : (1 - (d : K)) ≠ 0 := by
          have : ((1 - (d : ℚ) : ℚ) : K) ≠ 0 := by exact_mod_cast h1md_ne
          simpa using this
        have heq_pow : (1 + s) ^ m = (1 - s) ^ m := by
          rw [hpow1, hpow2, hb0]
          simp
        let ζ : K := (1 + s) / (1 - s)
        have hζ_pow : ζ ^ m = 1 := by
          rw [div_pow, heq_pow, div_self (pow_ne_zero m h1ms_ne)]
        have hζ_not_rat : ∀ r : ℚ, (r : K) ≠ ζ := by
          intro r hr
          have hcross : (r : K) * (1 - s) = 1 + s := (eq_div_iff h1ms_ne).mp hr
          have hcoeff : ((r + 1 : ℚ) : K) * s = ((r - 1 : ℚ) : K) := by
            push_cast
            linear_combination -hcross
          have hr1_ne : r + 1 ≠ 0 := by
            intro hr1
            have hr_eq : r = -1 := by linarith
            rw [hr_eq] at hcoeff
            norm_num at hcoeff
          apply not_mem_rat_of_sq_eq_int hs hnsq ((r - 1) / (r + 1))
          have hr1_K : ((r + 1 : ℚ) : K) ≠ 0 := by exact_mod_cast hr1_ne
          rw [Rat.cast_div]
          exact (div_eq_iff hr1_K).mpr (by rw [mul_comm]; exact hcoeff.symm)
        have hζ_quad :
            ζ ^ 2 + ((-2 * (1 + (d : ℚ)) / (1 - (d : ℚ)) : ℚ) : K) * ζ +
              ((1 : ℚ) : K) = 0 := by
          have hprod : (1 + s) * (1 - s) = 1 - (d : K) := by linear_combination -hs
          have hden : (1 - s) ^ 2 ≠ 0 := pow_ne_zero 2 h1ms_ne
          apply (mul_left_inj' hden).mp
          rw [zero_mul]
          have h1 : ζ ^ 2 * (1 - s) ^ 2 = (1 + s) ^ 2 := by
            simp only [ζ, div_pow, div_mul_cancel₀ _ hden]
          have h2 : ζ * (1 - s) ^ 2 = (1 + s) * (1 - s) := by
            simp only [ζ]
            field_simp [h1ms_ne]
          have hrat_mul : ((-2 * (1 + (d : ℚ)) / (1 - (d : ℚ)) : ℚ) : K) * (1 - (d : K)) =
              -2 * (1 + (d : K)) := by
            rw [Rat.cast_div]
            push_cast
            exact div_mul_cancel₀ _ h1md_K_ne
          calc (ζ ^ 2 + ((-2 * (1 + (d : ℚ)) / (1 - (d : ℚ)) : ℚ) : K) * ζ +
                  ((1 : ℚ) : K)) * (1 - s) ^ 2
              = ζ ^ 2 * (1 - s) ^ 2 +
                  ((-2 * (1 + (d : ℚ)) / (1 - (d : ℚ)) : ℚ) : K) * (ζ * (1 - s) ^ 2) +
                  (1 - s) ^ 2 := by push_cast; ring
            _ = (1 + s) ^ 2 +
                  ((-2 * (1 + (d : ℚ)) / (1 - (d : ℚ)) : ℚ) : K) * (1 - (d : K)) +
                  (1 - s) ^ 2 := by rw [h1, h2, hprod]
            _ = (1 + s) ^ 2 + (-2 * (1 + (d : K))) + (1 - s) ^ 2 := by rw [hrat_mul]
            _ = 0 := by linear_combination 2 * hs
        have hmin_ζ :
            minpoly ℚ ζ = X ^ 2 + C (-2 * (1 + (d : ℚ)) / (1 - (d : ℚ))) * X + C 1 :=
          minpoly_eq_quadratic hζ_not_rat hζ_quad
        have hζ_int : IsIntegral ℤ ζ := by
          refine ⟨X ^ m - C 1, Polynomial.monic_X_pow_sub_C 1 hm, ?_⟩
          rw [← aeval_def]
          simp [hζ_pow]
        have hgauss : minpoly ℚ ζ = (minpoly ℤ ζ).map (algebraMap ℤ ℚ) :=
          minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hζ_int
        have hcoeff1 : (minpoly ℚ ζ).coeff 1 = (((minpoly ℤ ζ).coeff 1 : ℤ) : ℚ) := by
          rw [hgauss, Polynomial.coeff_map]
          rfl
        have hcoeff1_lhs :
            (minpoly ℚ ζ).coeff 1 = -2 * (1 + (d : ℚ)) / (1 - (d : ℚ)) := by
          rw [hmin_ζ]
          simp [Polynomial.coeff_one]
        set c : ℤ := (minpoly ℤ ζ).coeff 1
        have hc_rat : -2 * (1 + (d : ℚ)) / (1 - (d : ℚ)) = (c : ℚ) :=
          hcoeff1_lhs.symm.trans hcoeff1
        have hc_mul : -2 * (1 + (d : ℚ)) = (c : ℚ) * (1 - (d : ℚ)) :=
          (div_eq_iff h1md_ne).mp hc_rat
        have hc_int : -2 * (1 + d) = c * (1 - d) := by exact_mod_cast hc_mul
        have hfac : (2 - c) * (1 - d) = 4 := by linarith
        have h2mc_pos : 1 ≤ 2 - c := by nlinarith
        have h1md_le : 1 - d ≤ 4 := by nlinarith
        have hd_cases : d = -1 ∨ d = -2 ∨ d = -3 := by omega
        rcases hd_cases with rfl | rfl | rfl
        · exact hd1 rfl
        · omega
        · exact hd3 rfl
      · exact sqrtPowCoeffs_snd_ne_zero_of_pos hd_pos hm hb0
    have hnot_rat : ∀ r : ℚ, (r : K) ≠ (1 + s) ^ m := by
      intro r hr
      rw [hpow1] at hr
      have hb_q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
      have hb_K : ((b : ℚ) : K) ≠ 0 := by exact_mod_cast hb_q
      apply not_mem_rat_of_sq_eq_int hs hnsq ((r - (a : ℚ)) / (b : ℚ))
      rw [Rat.cast_div]
      apply (div_eq_iff hb_K).mpr
      push_cast
      linear_combination hr
    have hquad_m :
        ((1 + s) ^ m) ^ 2 + ((-2 * (a : ℚ) : ℚ) : K) * (1 + s) ^ m +
          (((a : ℚ) ^ 2 - (b : ℚ) ^ 2 * (d : ℚ) : ℚ) : K) = 0 := by
      rw [hpow1]
      push_cast
      linear_combination ((b : K) ^ 2) * hs
    rw [minpoly_eq_quadratic hnot_rat hquad_m]
    exact natDegree_quadratic (-2 * a) ((a : ℚ) ^ 2 - (b : ℚ) ^ 2 * d)

/-- Counterexample for `d = -1`: `-1` is squarefree and `1 + i` has degree `2`, yet `1 + i` does
not have uniform degree since `(1 + i)^4 = -4`. -/
theorem not_hasUniformDegreeOf_one_add_I :
    Squarefree (-1 : ℤ) ∧ (minpoly ℚ (1 + Complex.I)).natDegree = 2 ∧
      ¬ HasUniformDegree (1 + Complex.I) := by
  have hs : Complex.I ^ 2 = ((-1 : ℤ) : ℂ) := by simp
  have hnsq : ∀ n : ℤ, n ^ 2 ≠ -1 := fun n ↦ by nlinarith [sq_nonneg n]
  have hdeg : (minpoly ℚ (1 + Complex.I)).natDegree = 2 :=
    natDegree_minpoly_one_add_sqrt hs hnsq
  refine ⟨(Int.isUnit_iff.mpr (Or.inr rfl)).squarefree, hdeg, fun hu ↦ ?_⟩
  have hiff := (hasUniformDegreeOf_one_add_sqrt_iff hs hnsq).mp
    ((hasUniformDegreeOf_iff _ _).mpr ⟨hu, hdeg⟩)
  exact hiff.1 rfl

/-- Counterexample for `d = -3`: `-3` is squarefree and `1 + √(-3)` has degree `2`, yet
`1 + √(-3)` does not have uniform degree since `(1 + √(-3))^3 = -8`. -/
theorem not_hasUniformDegreeOf_one_add_sqrt_neg_three :
    Squarefree (-3 : ℤ) ∧
      (minpoly ℚ ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I)).natDegree = 2 ∧
      ¬ HasUniformDegree ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) := by
  have hsf : Squarefree (-3 : ℤ) := by
    intro x hx
    obtain ⟨c, hc⟩ := hx
    have hc_neg : c ≤ -1 := by nlinarith [sq_nonneg x]
    have hx_sq : x * x ≤ 3 := by nlinarith [sq_nonneg x]
    have hx_cases : x = 1 ∨ x = -1 := by
      have hge : -1 ≤ x := by nlinarith
      have hle : x ≤ 1 := by nlinarith
      rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl | rfl | rfl
      · exact Or.inr rfl
      · simp at hc
      · exact Or.inl rfl
    exact Int.isUnit_iff.mpr hx_cases
  have hs : ((Real.sqrt 3 : ℂ) * Complex.I) ^ 2 = ((-3 : ℤ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hnsq : ∀ n : ℤ, n ^ 2 ≠ -3 := fun n ↦ by nlinarith [sq_nonneg n]
  have hdeg : (minpoly ℚ ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I)).natDegree = 2 :=
    natDegree_minpoly_one_add_sqrt hs hnsq
  refine ⟨hsf, hdeg, fun hu ↦ ?_⟩
  have hiff := (hasUniformDegreeOf_one_add_sqrt_iff hs hnsq).mp
    ((hasUniformDegreeOf_iff _ _).mpr ⟨hu, hdeg⟩)
  exact hiff.2 rfl

/-- Counterexample for `d = 1`: `1` is squarefree, yet `1 + 1 = 2` has degree `1 ≠ 2` and hence
does not have uniform degree `2`. -/
theorem not_hasUniformDegreeOf_one_add_sqrt_one :
    Squarefree (1 : ℤ) ∧ ¬ HasUniformDegreeOf (1 + (1 : ℂ)) 2 := by
  refine ⟨squarefree_one, fun h ↦ ?_⟩
  have hdeg : (minpoly ℚ (1 + (1 : ℂ))).natDegree = 2 := h.natDegree_minpoly
  have htwo : (1 + (1 : ℂ)) = ((2 : ℚ) : ℂ) := by norm_num
  rw [htwo, natDegree_minpoly_ratCast] at hdeg
  exact absurd hdeg (by decide)

/-- For a squarefree integer `d` and any `s` with `s ^ 2 = d` in a characteristic-zero field,
`1 + s` has uniform degree `2` over `ℚ` if and only if `d ∉ {1, -1, -3}`. -/
theorem hasUniformDegreeOf_one_add_sqrt_of_squarefree {K : Type*} [Field K] [CharZero K]
    {d : ℤ} {s : K} (hs : s ^ 2 = (d : K)) (hd : Squarefree d) :
    HasUniformDegreeOf (1 + s) 2 ↔ d ≠ 1 ∧ d ≠ -1 ∧ d ≠ -3 := by
  by_cases hd1 : d = 1
  · subst hd1
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    intro h
    have hs1 : s = 1 ∨ s = -1 := by
      have hfac : (s - 1) * (s + 1) = 0 := by linear_combination hs
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inl (sub_eq_zero.mp h1)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    rcases hs1 with rfl | rfl
    · have hdeg := h.natDegree_minpoly
      have htwo : (1 + (1 : K)) = ((2 : ℚ) : K) := by norm_num
      rw [htwo, natDegree_minpoly_ratCast] at hdeg
      exact absurd hdeg (by decide)
    · have hne := h.hasUniformDegree.ne_zero
      exact hne (by ring)
  · have hnsq : ∀ n : ℤ, n ^ 2 ≠ d := by
      intro n hn
      have hu : IsUnit n := hd n (by rw [← sq, hn])
      rcases Int.isUnit_iff.mp hu with rfl | rfl
      · exact hd1 (by simpa using hn.symm)
      · exact hd1 (by simpa using hn.symm)
    rw [hasUniformDegreeOf_one_add_sqrt_iff hs hnsq]
    exact ⟨fun ⟨h1, h3⟩ ↦ ⟨hd1, h1, h3⟩, fun ⟨_, h1, h3⟩ ↦ ⟨h1, h3⟩⟩

/-- For every squarefree integer `d > 1`, the real number `1 + √d` has uniform degree `2`
over `ℚ`. -/
theorem hasUniformDegreeOf_one_add_real_sqrt {d : ℤ} (hd : Squarefree d) (hd1 : 1 < d) :
    HasUniformDegreeOf ((1 : ℝ) + Real.sqrt d) 2 := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ d by omega)
  have hs : (Real.sqrt (d : ℝ)) ^ 2 = (d : ℝ) := Real.sq_sqrt hd0
  exact (hasUniformDegreeOf_one_add_sqrt_of_squarefree hs hd).mpr ⟨by omega, by omega, by omega⟩

/-- For every squarefree integer `d > 1`, the complex number `1 + √d` has uniform degree `2`
over `ℚ`. -/
theorem hasUniformDegreeOf_one_add_complex_sqrt {d : ℤ} (hd : Squarefree d) (hd1 : 1 < d) :
    HasUniformDegreeOf ((1 : ℂ) + (Real.sqrt d : ℂ)) 2 := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ d by omega)
  have hs : (Real.sqrt (d : ℝ) : ℂ) ^ 2 = (d : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hd0, Complex.ofReal_intCast]
  exact (hasUniformDegreeOf_one_add_sqrt_of_squarefree hs hd).mpr ⟨by omega, by omega, by omega⟩

end QuadraticExample

section IntegerShifts

private lemma mem_torsion_of_pow_eq_one {L : Type*} [Field L] [NumberField L]
    {η : L} {m : ℕ} (hm : m ≠ 0) (hη : η ^ m = 1) :
    ∃ u : NumberField.Units.torsion L, ((u : (NumberField.RingOfIntegers L)ˣ) : L) = η := by
  have hη_int : IsIntegral ℤ η := by
    refine ⟨X ^ m - C 1, Polynomial.monic_X_pow_sub_C 1 hm, ?_⟩
    rw [← aeval_def]
    simp [hη]
  have hη_inv_pow : η⁻¹ ^ m = 1 := by
    rw [inv_pow, hη, inv_one]
  have hη_inv_int : IsIntegral ℤ η⁻¹ := by
    refine ⟨X ^ m - C 1, Polynomial.monic_X_pow_sub_C 1 hm, ?_⟩
    rw [← aeval_def]
    simp [hη_inv_pow]
  have hη_ne : η ≠ 0 := by
    intro h0
    rw [h0, zero_pow hm] at hη
    exact zero_ne_one hη
  let a : NumberField.RingOfIntegers L := ⟨η, hη_int⟩
  let b : NumberField.RingOfIntegers L := ⟨η⁻¹, hη_inv_int⟩
  let u : (NumberField.RingOfIntegers L)ˣ :=
    ⟨a, b, NumberField.RingOfIntegers.ext (mul_inv_cancel₀ hη_ne),
      NumberField.RingOfIntegers.ext (inv_mul_cancel₀ hη_ne)⟩
  have hu_coe : (u : L) = η := rfl
  have hu_pow : u ^ m = 1 := by
    apply Units.ext
    apply NumberField.RingOfIntegers.ext
    change ((u ^ m : (NumberField.RingOfIntegers L)ˣ) : L) =
      ((1 : (NumberField.RingOfIntegers L)ˣ) : L)
    rw [NumberField.Units.coe_pow, NumberField.Units.coe_one, hu_coe, hη]
  have hu_mem : u ∈ NumberField.Units.torsion L := by
    rw [NumberField.Units.mem_torsion]
    intro w
    have hpow : (w u) ^ m = 1 := by
      rw [← map_pow, ← NumberField.Units.coe_pow, hu_pow, NumberField.Units.coe_one, map_one]
    have hnonneg : 0 ≤ w u := (NumberField.Units.pos_at_place u w).le
    exact (pow_left_inj₀ hnonneg zero_le_one hm).mp (hpow.trans (one_pow m).symm)
  exact ⟨⟨u, hu_mem⟩, hu_coe⟩

private lemma adjoin_add_int_eq {L : Type*} [Field L] [CharZero L] (β : L) (k : ℤ) :
    (ℚ⟮β + (k : L)⟯ : IntermediateField ℚ L) = ℚ⟮β⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact add_mem (mem_adjoin_simple_self ℚ β) (intCast_mem ℚ⟮β⟯ k)
  · rw [adjoin_simple_le_iff]
    convert sub_mem (mem_adjoin_simple_self ℚ (β + (k : L)))
      (intCast_mem ℚ⟮β + (k : L)⟯ k) using 1
    ring

private lemma mem_fixingSubgroup_adjoin_of_apply_eq {L : Type*} [Field L] [CharZero L]
    {x : L} (hx : IsIntegral ℚ x) {σ : Gal(L/ℚ)} (hσ : σ x = x) :
    σ ∈ (ℚ⟮x⟯ : IntermediateField ℚ L).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have hy' : y ∈ Algebra.adjoin ℚ ({x} : Set L) := by
    have hsub : (ℚ⟮x⟯ : IntermediateField ℚ L).toSubalgebra = Algebra.adjoin ℚ ({x} : Set L) :=
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic
    rw [← hsub]
    exact hy
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
  obtain ⟨p, rfl⟩ := hy'
  change σ (aeval x p) = aeval x p
  rw [← Polynomial.aeval_algHom_apply, hσ]

private lemma finite_not_hasUniformDegreeOf_add_int_of_galois
    {L : Type*} [Field L] [CharZero L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (β : L) :
    {k : ℤ | ¬ HasUniformDegreeOf (β + k) (minpoly ℚ β).natDegree}.Finite := by
  have : NumberField L := ⟨⟩
  have hβ_int : IsIntegral ℚ β := IsGalois.integral ℚ β
  have hgal_fin : Finite Gal(L/ℚ) := by
    apply Nat.finite_of_card_ne_zero
    rw [IsGalois.card_aut_eq_finrank]
    exact (Module.finrank_pos (R := ℚ) (M := L)).ne'
  let badVal : Gal(L/ℚ) × NumberField.Units.torsion L → L := fun p ↦
    (p.1 β - ((p.2 : (NumberField.RingOfIntegers L)ˣ) : L) * β) /
      (((p.2 : (NumberField.RingOfIntegers L)ˣ) : L) - 1)
  have hfin_target : ({-β} ∪ Set.range badVal : Set L).Finite :=
    (Set.finite_singleton (-β)).union (Set.finite_range badVal)
  have hfin_pre : (((↑) : ℤ → L) ⁻¹' ({-β} ∪ Set.range badVal)).Finite :=
    hfin_target.preimage Int.cast_injective.injOn
  refine hfin_pre.subset fun k hk ↦ ?_
  change (k : L) ∈ ({-β} ∪ Set.range badVal : Set L)
  by_cases hzero : β + (k : L) = 0
  · left
    exact Set.mem_singleton_iff.mpr (by linear_combination hzero)
  · right
    have hk_int : IsIntegral ℚ (β + (k : L)) := hβ_int.add (isIntegral_intCast k)
    have hdeg_k : (minpoly ℚ (β + (k : L))).natDegree = (minpoly ℚ β).natDegree := by
      rw [← IntermediateField.adjoin.finrank hk_int, ← IntermediateField.adjoin.finrank hβ_int,
        adjoin_add_int_eq β k]
    have hnot_nat : ¬ (∀ m : ℕ, m ≠ 0 →
        (minpoly ℚ ((β + (k : L)) ^ m)).natDegree = (minpoly ℚ (β + (k : L))).natDegree) := by
      intro hall
      apply hk
      rw [hasUniformDegreeOf_iff, hasUniformDegree_iff_nat]
      exact ⟨⟨hk_int, hzero, hall⟩, hdeg_k⟩
    push Not at hnot_nat
    obtain ⟨m, hm, hdeg_ne⟩ := hnot_nat
    have hle : (ℚ⟮(β + (k : L)) ^ m⟯ : IntermediateField ℚ L) ≤ ℚ⟮β + (k : L)⟯ := by
      rw [adjoin_simple_le_iff]
      exact pow_mem (mem_adjoin_simple_self ℚ (β + (k : L))) m
    have hne_field : (ℚ⟮(β + (k : L)) ^ m⟯ : IntermediateField ℚ L) ≠ ℚ⟮β + (k : L)⟯ := by
      intro heq
      apply hdeg_ne
      rw [← IntermediateField.adjoin.finrank (hk_int.pow m),
        ← IntermediateField.adjoin.finrank hk_int, heq]
    have hfix_le : (ℚ⟮β + (k : L)⟯ : IntermediateField ℚ L).fixingSubgroup ≤
        (ℚ⟮(β + (k : L)) ^ m⟯ : IntermediateField ℚ L).fixingSubgroup :=
      IntermediateField.fixingSubgroup_le hle
    have hfix_ne : (ℚ⟮β + (k : L)⟯ : IntermediateField ℚ L).fixingSubgroup ≠
        (ℚ⟮(β + (k : L)) ^ m⟯ : IntermediateField ℚ L).fixingSubgroup := by
      intro heq
      apply hne_field
      have h1 := IsGalois.fixedField_fixingSubgroup (F := ℚ)
        (K := (ℚ⟮(β + (k : L)) ^ m⟯ : IntermediateField ℚ L))
      have h2 := IsGalois.fixedField_fixingSubgroup (F := ℚ)
        (K := (ℚ⟮β + (k : L)⟯ : IntermediateField ℚ L))
      rw [← h1, ← h2, heq]
    have hnot_sub : ¬ ((ℚ⟮(β + (k : L)) ^ m⟯ : IntermediateField ℚ L).fixingSubgroup ≤
        (ℚ⟮β + (k : L)⟯ : IntermediateField ℚ L).fixingSubgroup) :=
      fun hle' ↦ hfix_ne (le_antisymm hfix_le hle')
    rw [IsConcreteLE.not_le_iff_exists] at hnot_sub
    obtain ⟨σ, hσ_pow, hσ_not⟩ := hnot_sub
    have hσ_pow_eq : (σ β + (k : L)) ^ m = (β + (k : L)) ^ m := by
      have hmem := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp hσ_pow
        ((β + (k : L)) ^ m) (mem_adjoin_simple_self ℚ _)
      simpa [map_pow, map_add, map_intCast] using hmem
    have hσ_ne : σ β + (k : L) ≠ β + (k : L) := by
      intro heq
      apply hσ_not
      apply mem_fixingSubgroup_adjoin_of_apply_eq hk_int
      simpa [map_add, map_intCast] using heq
    let η : L := (σ β + (k : L)) / (β + (k : L))
    have hη_pow : η ^ m = 1 := by
      rw [div_pow, hσ_pow_eq, div_self (pow_ne_zero m hzero)]
    have hη_ne_one : η ≠ 1 := by
      intro h1
      exact hσ_ne ((div_eq_one_iff_eq hzero).mp h1)
    obtain ⟨u, hu⟩ := mem_torsion_of_pow_eq_one hm hη_pow
    refine ⟨(σ, u), ?_⟩
    simp only [badVal, hu]
    have hη_mul : η * (β + (k : L)) = σ β + (k : L) := div_mul_cancel₀ _ hzero
    have hsub_ne : η - 1 ≠ 0 := sub_ne_zero.mpr hη_ne_one
    apply (div_eq_iff hsub_ne).mpr
    linear_combination -hη_mul

private def RatSplitCarrier (f : ℚ[X]) : Type := f.SplittingField

private noncomputable local instance instFieldRatSplitCarrier (f : ℚ[X]) :
    Field (RatSplitCarrier f) :=
  inferInstanceAs (Field f.SplittingField)

private local instance instCharZeroRatSplitCarrier (f : ℚ[X]) : CharZero (RatSplitCarrier f) := by
  have : CharZero f.SplittingField :=
    charZero_of_injective_algebraMap (algebraMap ℚ f.SplittingField).injective
  exact inferInstanceAs (CharZero f.SplittingField)

private noncomputable def ratSplitCarrierEquiv (f : ℚ[X]) :
    f.SplittingField ≃+* RatSplitCarrier f :=
  RingEquiv.refl f.SplittingField

private lemma ratSplitCarrier_algebraMap_comp (f : ℚ[X]) :
    (algebraMap ℚ (RatSplitCarrier f)).comp (RingEquiv.refl ℚ).toRingHom =
      (ratSplitCarrierEquiv f).toRingHom.comp (algebraMap ℚ f.SplittingField) := by
  ext q
  change (q : f.SplittingField) = (algebraMap ℚ f.SplittingField) q
  rw [eq_ratCast]

/-- For any algebraic element `α` over `ℚ` in a characteristic-zero field, only finitely many
integers `k ∈ ℤ` fail to make `α + k` have uniform degree equal to `(minpoly ℚ α).natDegree`. -/
theorem finite_not_hasUniformDegreeOf_add_int {K : Type*} [Field K] [CharZero K]
    {α : K} (hα : IsIntegral ℚ α) :
    {k : ℤ | ¬ HasUniformDegreeOf (α + k) (minpoly ℚ α).natDegree}.Finite := by
  let f : ℚ[X] := minpoly ℚ α
  have hf_irr : Irreducible f := minpoly.irreducible hα
  let : Fact (Irreducible f) := ⟨hf_irr⟩
  let L := RatSplitCarrier f
  let eRing : f.SplittingField ≃+* L := ratSplitCarrierEquiv f
  have hcomp : (algebraMap ℚ L).comp (RingEquiv.refl ℚ).toRingHom =
      (eRing : f.SplittingField →+* L).comp (algebraMap ℚ f.SplittingField) :=
    ratSplitCarrier_algebraMap_comp f
  have hgal_split : IsGalois ℚ f.SplittingField :=
    IsGalois.of_separable_splitting_field hf_irr.separable
  have hgal_L : IsGalois ℚ L :=
    IsGalois.of_equiv_equiv (f := RingEquiv.refl ℚ) (g := eRing) hcomp
  have hfd_L : FiniteDimensional ℚ L := by
    have eAlg : f.SplittingField ≃ₐ[ℚ] L :=
      { eRing with
        commutes' := fun q ↦ by
          have h := RingHom.congr_fun hcomp q
          exact h.symm }
    exact eAlg.toLinearEquiv.finiteDimensional
  have hsplits : (f.map (algebraMap ℚ L)).Splits := by
    have hmap : f.map (algebraMap ℚ L) =
        (f.map (algebraMap ℚ f.SplittingField)).map (eRing : f.SplittingField →+* L) := by
      rw [Polynomial.map_map]
      congr 1
    rw [hmap]
    exact (Polynomial.SplittingField.splits f).map _
  obtain ⟨β, hβ⟩ : ∃ β : L, aeval β f = 0 := by
    have hne : (f.map (algebraMap ℚ L)).roots ≠ 0 := by
      intro h0
      have hdeg := Polynomial.Splits.natDegree_eq_card_roots hsplits
      rw [Polynomial.natDegree_map, h0, Multiset.card_zero] at hdeg
      exact hf_irr.natDegree_pos.ne' hdeg
    obtain ⟨β, hβ_mem⟩ := Multiset.exists_mem_of_ne_zero hne
    refine ⟨β, ?_⟩
    have hm := (Polynomial.mem_roots (Polynomial.map_ne_zero hf_irr.ne_zero)).mp hβ_mem
    rwa [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hm
  have hmin_β : minpoly ℚ β = f :=
    (minpoly.eq_of_irreducible_of_monic hf_irr hβ (minpoly.monic hα)).symm
  have hα_sub : aeval (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) f = 0 := by
    apply Subtype.ext
    have h := Polynomial.aeval_algHom_apply ℚ⟮α⟯.val
      (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) f
    simpa [f] using h.symm.trans (minpoly.aeval ℚ α)
  let e1 : AdjoinRoot f →ₐ[ℚ] ℚ⟮α⟯ :=
    AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ ℚ⟮α⟯) ⟨α, mem_adjoin_simple_self ℚ α⟩ hα_sub
  have hsurj : Function.Surjective e1 := by
    intro x
    have hsub : (ℚ⟮α⟯ : IntermediateField ℚ K) ≤ e1.fieldRange.map ℚ⟮α⟯.val := by
      rw [adjoin_simple_le_iff]
      refine ⟨⟨α, mem_adjoin_simple_self ℚ α⟩, ?_, rfl⟩
      exact ⟨AdjoinRoot.root f, AdjoinRoot.liftAlgHom_root _ _ _ _⟩
    obtain ⟨y, ⟨z, hz⟩, hy⟩ := hsub x.2
    exact ⟨z, hz.trans (Subtype.ext hy)⟩
  let eq1 : AdjoinRoot f ≃ₐ[ℚ] ℚ⟮α⟯ := AlgEquiv.ofBijective e1 ⟨e1.injective, hsurj⟩
  let e2 : AdjoinRoot f →ₐ[ℚ] L := AdjoinRoot.liftAlgHom f (Algebra.ofId ℚ L) β hβ
  let φ : ℚ⟮α⟯ →ₐ[ℚ] L := e2.comp eq1.symm.toAlgHom
  have hφ_α : φ ⟨α, mem_adjoin_simple_self ℚ α⟩ = β := by
    have hroot : eq1 (AdjoinRoot.root f) = ⟨α, mem_adjoin_simple_self ℚ α⟩ :=
      AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ ℚ⟮α⟯)
        ⟨α, mem_adjoin_simple_self ℚ α⟩ hα_sub
    rw [← hroot]
    simp only [φ, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      AlgEquiv.symm_apply_apply]
    exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId ℚ L) β hβ
  have hset_eq :
      {k : ℤ | ¬ HasUniformDegreeOf (α + k) (minpoly ℚ α).natDegree} =
        {k : ℤ | ¬ HasUniformDegreeOf (β + k) (minpoly ℚ β).natDegree} := by
    ext k
    simp only [Set.mem_ofPred_eq, hmin_β]
    change ¬ HasUniformDegreeOf (α + k) f.natDegree ↔ ¬ HasUniformDegreeOf (β + k) f.natDegree
    apply not_congr
    have h1 : HasUniformDegreeOf (α + k) f.natDegree ↔
        HasUniformDegreeOf ((⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) + k) f.natDegree := by
      simpa [map_add, map_intCast] using
        (hasUniformDegreeOf_map (ℚ⟮α⟯.val)
          (α := (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) + k) (d := f.natDegree))
    have h2 : HasUniformDegreeOf (β + k) f.natDegree ↔
        HasUniformDegreeOf ((⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) + k) f.natDegree := by
      simpa [map_add, map_intCast, hφ_α] using
        (hasUniformDegreeOf_map φ
          (α := (⟨α, mem_adjoin_simple_self ℚ α⟩ : ℚ⟮α⟯) + k) (d := f.natDegree))
    exact h1.trans h2.symm
  rw [hset_eq]
  exact finite_not_hasUniformDegreeOf_add_int_of_galois β

/-- For any algebraic element `α` over `ℚ` in a characteristic-zero field, there exists an
integer `k ∈ ℤ` such that `α + k` has uniform degree equal to `(minpoly ℚ α).natDegree`. -/
theorem lemma1_exists_add_int_hasUniformDegreeOf {K : Type*} [Field K] [CharZero K]
    {α : K} (hα : IsIntegral ℚ α) :
    ∃ k : ℤ, HasUniformDegreeOf (α + k) (minpoly ℚ α).natDegree := by
  have hfin := finite_not_hasUniformDegreeOf_add_int hα
  have hdiff : ((Set.univ : Set ℤ) \
      {k : ℤ | ¬ HasUniformDegreeOf (α + k) (minpoly ℚ α).natDegree}).Infinite :=
    Set.infinite_univ.sdiff hfin
  obtain ⟨k, _, hk⟩ := hdiff.nonempty
  exact ⟨k, not_not.mp hk⟩

end IntegerShifts

end Papers.arxiv_2111_14389
