module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.BressoudPositivity
public import Papers.arxiv_2111_13994.CompanionSeries
public import Papers.arxiv_2111_13994.PositivityFamilies

import Papers.arxiv_2111_13994.EvenModuliCompanions

/-!
# Third Infinite Bressoud Positivity Family and Conjecture 1.1 Synthesis

This module formalizes the third infinite family of Bressoud $G$-polynomial positivity theorems
(`\eqref{4.23n=1}`, boundary counterexample and repaired `\eqref{4.24}`, `Theorem 5.9`
`\label{T4.7}` `\eqref{4.25}`, the $n = 1$ reduction to `\eqref{1.8}`, and `IsBressoudAdmissible`
verification) together with the `Conjecture 1.1` (`\eqref{1.2c1}`–`\eqref{1.2c3}`) synthesis and
joint intended-domain witness from Sections 1 and 5 of Alexander Berkovich, *Bressoud's identities
for even moduli. New companions and related positivity results*, `arXiv:2111.13994`
(`main.tex`, `lines 160–179` and `811–832`) under standard Lean
axioms.

## Main declarations

- **Third infinite positivity family (`\eqref{4.23n=1}`, `\eqref{4.24}`, `Theorem 5.9`
  `\label{T4.7}` `\eqref{4.25}`)**:
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_positivity_4_23`,
  `Papers.arxiv_2111_13994.not_hasNonnegCoeffs_positivity_4_24_v_eq_one`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_positivity_4_24`,
  `Papers.arxiv_2111_13994.bressoudG_theorem4_7_eq_finsum`,
  `Papers.arxiv_2111_13994.theorem4_7_positivity`,
  `Papers.arxiv_2111_13994.theorem4_7_n_eq_one_eq_1_8`,
  `Papers.arxiv_2111_13994.isBressoudAdmissible_theorem4_7`.
- **`Conjecture 1.1` synthesis and non-degenerate witness**:
  `Papers.arxiv_2111_13994.bressoudPositivityConjecture_iff_1_2c`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_of_bressoudPositivityConjecture`,
  `Papers.arxiv_2111_13994.settled_bressoud_families`,
  `Papers.arxiv_2111_13994.intended_domain_witness_positivity_families`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`):
- `Conjecture 1.1` (`\label{C1.1}`, `\eqref{1.2c1}`–`\eqref{1.2c3}`, `lines 160–179`, `831`):
  `bressoudPositivityConjecture_iff_1_2c`, `hasNonnegCoeffs_of_bressoudPositivityConjecture`,
  `settled_bressoud_families`, `intended_domain_witness_positivity_families`.
- `\eqref{4.23n=1}`, `\eqref{4.24}`, `Theorem 5.9` (`\label{T4.7}`, `\eqref{4.25}`,
  `lines 811–831`): `hasNonnegCoeffs_positivity_4_23`,
  `not_hasNonnegCoeffs_positivity_4_24_v_eq_one`, `hasNonnegCoeffs_positivity_4_24`,
  `bressoudG_theorem4_7_eq_finsum`, `theorem4_7_positivity`, `theorem4_7_n_eq_one_eq_1_8`,
  `isBressoudAdmissible_theorem4_7`.

## Formalization Notes

- In `\eqref{4.24}` (`lines 817–821`), the text writes $n > 0$, $0 \le \Delta < v$ without
  repeating $v \ge 2$ (which `Theorem 5.9`, restores on `line 823`): at
  $(v, \Delta, n, L) = (1, 0, 1, 2)$, the bilateral polynomial equals $1 + X + 2 X^2 - X^3 + X^4$
  with $X^3$-coefficient $-1$.
  `Papers.arxiv_2111_13994.not_hasNonnegCoeffs_positivity_4_24_v_eq_one` proves this $v = 1$
  failure, and `Papers.arxiv_2111_13994.hasNonnegCoeffs_positivity_4_24` proves the sharp
  $v \ge 2$ result.
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue
open scoped Polynomial

section LocalHelpers

private lemma quad_v_Δ_nonneg'' {v Δ : ℕ} (hΔ : Δ ≤ v) (j : ℤ) :
    0 ≤ (v : ℤ) * j * j + (Δ : ℤ) * j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hpos : 0 ≤ (-j) * ((v : ℤ) * (-j) - (Δ : ℤ)) := mul_nonneg (by omega) (by nlinarith)
    linarith [show (-j) * ((v : ℤ) * (-j) - (Δ : ℤ)) = (v : ℤ) * j * j + (Δ : ℤ) * j by ring]
  · simp
  · have hpos : 0 ≤ j * ((v : ℤ) * j + (Δ : ℤ)) := mul_nonneg (by omega) (by nlinarith)
    linarith [show j * ((v : ℤ) * j + (Δ : ℤ)) = (v : ℤ) * j * j + (Δ : ℤ) * j by ring]

private lemma admissible_sum_bounds_2pow_v' {v : ℕ} {t KQ sum3 : ℚ} (hv : 2 ≤ v) (ht1 : 1 ≤ t)
    (hKQ : KQ = 2 * t * (v : ℚ))
    (hsum : sum3 = 16 * t ^ 2 * (v : ℚ) ^ 2 - 4 * (v : ℚ) ^ 2 + 6 * (v : ℚ)) :
    3 * KQ ≤ sum3 ∧ sum3 ≤ 3 * ((2 * KQ - 1) * KQ) := by
  have hv2 : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  have hd1 : 0 ≤ 4 * (v : ℚ) * ((v : ℚ) - 2) * (4 * t ^ 2 - 1) +
      (v : ℚ) * ((t - 1) * (32 * t + 26) + 24) := by
    refine add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) ?_
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (by norm_num))
  have hd2 : 0 ≤ 4 * (v : ℚ) * ((v : ℚ) - 2) * (2 * t ^ 2 + 1) +
      (v : ℚ) * ((t - 1) * (16 * t + 10) + 12) := by
    refine add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)) ?_
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (by norm_num))
  rw [hsum, hKQ]
  refine ⟨?_, ?_⟩
  · linarith [hd1, show (16 * t ^ 2 * (v : ℚ) ^ 2 - 4 * (v : ℚ) ^ 2 + 6 * (v : ℚ)) -
        3 * (2 * t * (v : ℚ)) =
      4 * (v : ℚ) * ((v : ℚ) - 2) * (4 * t ^ 2 - 1) +
        (v : ℚ) * ((t - 1) * (32 * t + 26) + 24) by ring]
  · linarith [hd2, show 3 * ((2 * (2 * t * (v : ℚ)) - 1) * (2 * t * (v : ℚ))) -
        (16 * t ^ 2 * (v : ℚ) ^ 2 - 4 * (v : ℚ) ^ 2 + 6 * (v : ℚ)) =
      4 * (v : ℚ) * ((v : ℚ) - 2) * (2 * t ^ 2 + 1) +
        (v : ℚ) * ((t - 1) * (16 * t + 10) + 12) by ring]

end LocalHelpers

/-! ### Third infinite positivity family (`\eqref{4.23n=1}`, `\eqref{4.24}`,
`Theorem 5.9`) and `Conjecture 1.1` synthesis -/

section ThirdPositivityFamilyAndConjecture

/-- Base $n = 1$ bilateral polynomial positivity `\eqref{4.23n=1}` (`lines 811–815`): immediate
from `\eqref{1.7}` (`companion_1_7_identity`) for $2 \le v$, $\Delta < v$, and
$L \in \mathbb{N}$. -/
theorem hasNonnegCoeffs_positivity_4_23 (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v Δ : ℕ} (hv : 2 ≤ v) (hΔ : Δ < v) (L : ℕ) :
    (∑ᶠ j : ℤ,
      (-1 : R[X]) ^ j.natAbs *
        (Polynomial.X : R[X]) ^
          ((2 * (v : ℤ) + 1) * (v : ℤ) * j * j + 2 * (v : ℤ) * (Δ : ℤ) * j).natAbs *
        qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ))
          ((L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j)).HasNonnegCoeffs := by
  rw [← bressoudG_companion_1_8_eq_finsum (Polynomial.X : R[X]) hΔ L, ← polyBressoudG_def]
  exact hasNonnegCoeffs_companion_1_8_bressoudG R hv hΔ L

/-- Boundary counterexample to `\eqref{4.24}` at $(v, \Delta, n, L) = (1, 0, 1, 2)$ (`line 821`
writes $n > 0, 0 \le \Delta < v$ without repeating $v \ge 2$ before `Theorem 5.9`
restores $v \ge 2$ on `line 823`): in $\mathbb{Z}[X]$, the bilateral polynomial equals
$G(2, 2, 3/2, 3/2, 2, X) = 1 + X + 2 X^2 - X^3 + X^4$, failing `HasNonnegCoeffs`. -/
theorem not_hasNonnegCoeffs_positivity_4_24_v_eq_one :
    ¬ (∑ᶠ j : ℤ,
        (-1 : ℤ[X]) ^ j.natAbs *
          (Polynomial.X : ℤ[X]) ^
            ((2 * (1 : ℤ) * (fourPowSum 1 : ℤ) + 1) * (1 : ℤ) * j * j +
              2 * (1 : ℤ) * (fourPowSum 1 : ℤ) * (0 : ℤ) * j).natAbs *
          qBinomZ (Polynomial.X : ℤ[X]) (2 * (2 : ℤ))
            ((2 : ℤ) - (0 : ℤ) * (2 ^ (1 - 1) : ℤ) -
              (2 ^ 1 : ℤ) * (1 : ℤ) * j)).HasNonnegCoeffs := by
  have hb := bressoudG_companion_1_8_eq_finsum (Polynomial.X : ℤ[X]) (v := 1) (Δ := 0)
    (by decide) 2
  simp only [Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one] at hb
  have heq :
      (∑ᶠ j : ℤ, (-1 : ℤ[X]) ^ j.natAbs *
          (Polynomial.X : ℤ[X]) ^
            ((2 * (1 : ℤ) * (fourPowSum 1 : ℤ) + 1) * (1 : ℤ) * j * j +
              2 * (1 : ℤ) * (fourPowSum 1 : ℤ) * (0 : ℤ) * j).natAbs *
          qBinomZ (Polynomial.X : ℤ[X]) (2 * (2 : ℤ))
            ((2 : ℤ) - (0 : ℤ) * (2 ^ (1 - 1) : ℤ) - (2 ^ 1 : ℤ) * (1 : ℤ) * j)) =
        polyBressoudG ℤ ((2 : ℤ) - (0 : ℤ)) ((2 : ℤ) + (0 : ℤ))
          ((1 : ℚ) + 0 + 1 / 2) ((1 : ℚ) - 0 + 1 / 2) (2 * 1) := by
    rw [polyBressoudG_def, hb]
    exact finsum_congr fun j ↦ by simp
  rw [heq]
  exact not_hasNonnegCoeffs_1_8_v_eq_one

private lemma quad_424_nonneg {v n Δ : ℕ} (hΔ : Δ < v) (j : ℤ) :
    0 ≤ (2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * (v : ℤ) * j * j +
      2 * (v : ℤ) * (fourPowSum n : ℤ) * (Δ : ℤ) * j := by
  have hvjj : 0 ≤ (v : ℤ) * j * j := by nlinarith [mul_self_nonneg j]
  have hp : 0 ≤ 2 * (v : ℤ) * (fourPowSum n : ℤ) * ((v : ℤ) * j * j + (Δ : ℤ) * j) :=
    mul_nonneg (by positivity) (quad_v_Δ_nonneg'' hΔ.le j)
  linarith

/-- Repaired iterated bilateral polynomial positivity `\eqref{4.24}` (`lines 816–821`): for
$2 \le v$, $0 < n$, $\Delta < v$, and $L \in \mathbb{N}$,
$\sum_{j \in \mathbb{Z}} (-1)^{|j|}
  X^{|(2 v \frac{4^n - 1}{3} + 1) v j^2 + 2 v \frac{4^n - 1}{3} \Delta j|}
  \binom{2 L}{L - \Delta 2^{n - 1} - 2^n v j}_X$
has nonnegative coefficients over any ordered commutative ring `R`. -/
theorem hasNonnegCoeffs_positivity_4_24 (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v n Δ : ℕ} (hv : 2 ≤ v) (hn : 0 < n) (hΔ : Δ < v) (L : ℕ) :
    (∑ᶠ j : ℤ,
      (-1 : R[X]) ^ j.natAbs *
        (Polynomial.X : R[X]) ^
          ((2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * (v : ℤ) * j * j +
            2 * (v : ℤ) * (fourPowSum n : ℤ) * (Δ : ℤ) * j).natAbs *
        qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ))
          ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ) - (2 ^ n : ℤ) * (v : ℤ) * j)).HasNonnegCoeffs := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing L with
  | zero => simpa using hasNonnegCoeffs_positivity_4_23 R hv hΔ L
  | succ m ih =>
    set n₀ : ℕ := m + 1
    have h3S := three_mul_fourPowSum_int n₀
    let e₀ : ℤ → ℤ := fun j ↦
      (2 * (v : ℤ) * (fourPowSum n₀ : ℤ) + 1) * (v : ℤ) * j * j +
        2 * (v : ℤ) * (fourPowSum n₀ : ℤ) * (Δ : ℤ) * j
    let e₁ : ℤ → ℤ := fun j ↦
      (2 * (v : ℤ) * (fourPowSum (n₀ + 1) : ℤ) + 1) * (v : ℤ) * j * j +
        2 * (v : ℤ) * (fourPowSum (n₀ + 1) : ℤ) * (Δ : ℤ) * j
    have hstep := polyWTransform_affine_step R (K := 2 ^ n₀ * v) (d := Δ * 2 ^ m)
      (mul_pos (pow_pos (by decide) _) (by omega)) L (e₀ := e₀) (e₁ := e₁)
      (quad_424_nonneg hΔ) (quad_424_nonneg hΔ)
      (fun j ↦ by
        dsimp only [e₀, e₁]
        have hsucc : (fourPowSum (n₀ + 1) : ℤ) = 4 * (fourPowSum n₀ : ℤ) + 1 := by
          exact_mod_cast fourPowSum_succ n₀
        have h4m : 4 * (2 ^ m : ℤ) * (2 ^ n₀ : ℤ) = 2 * (2 ^ n₀ : ℤ) ^ 2 := by
          rw [show (2 ^ n₀ : ℤ) = 2 * (2 ^ m : ℤ) by dsimp [n₀]; ring]; ring
        rw [hsucc]; push_cast
        linear_combination (2 * (v : ℤ) * ((v : ℤ) * j ^ 2 + (Δ : ℤ) * j)) * h3S.symm +
          ((v : ℤ) * (Δ : ℤ) * j) * h4m)
      (fun k ↦ by
        simpa only [e₀, n₀, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_assoc] using ih k)
    simpa only [e₁, n₀, Nat.add_sub_cancel, show 2 * (Δ * 2 ^ m) = Δ * 2 ^ (m + 1) by ring,
      show 2 * (2 ^ n₀ * v) = 2 ^ (n₀ + 1) * v by ring,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hstep

private lemma mul_alpha_beta_theorem4_7 {v n Δ : ℕ} (hΔ : Δ ≤ v) :
    (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v + Δ : ℕ) : ℚ) +
        (2 : ℚ) ^ (-(n : ℤ))) *
        ((2 ^ n * v : ℕ) : ℚ) =
      ((2 * v * fourPowSum n * (v + Δ) + v : ℕ) : ℚ) ∧
    (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v - Δ : ℕ) : ℚ) +
        (2 : ℚ) ^ (-(n : ℤ))) *
        ((2 ^ n * v : ℕ) : ℚ) =
      ((2 * v * fourPowSum n * (v - Δ) + v : ℕ) : ℚ) := by
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hz0 : (2 : ℚ) ^ (-(n : ℤ)) * (2 : ℚ) ^ (n : ℤ) = 1 := by
    rw [← zpow_add₀ h2ne, neg_add_cancel, zpow_zero]
  have hzn : (2 : ℚ) ^ (n : ℤ) = (2 : ℚ) ^ n := zpow_natCast 2 n
  have h3S := three_mul_fourPowSum_rat n
  rw [← hzn] at h3S
  have hcore :
      2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((2 ^ n * v : ℕ) : ℚ) =
        2 * (v : ℚ) * (fourPowSum n : ℚ) := by
    push_cast
    rw [show (2 : ℚ) ^ n * (v : ℚ) = (2 : ℚ) ^ (n : ℤ) * (v : ℚ) by rw [hzn]]
    linear_combination (2 * (v : ℚ) / 3) * h3S.symm - (2 * (v : ℚ) / 3) * hz0
  have htail : (2 : ℚ) ^ (-(n : ℤ)) * ((2 ^ n * v : ℕ) : ℚ) = (v : ℚ) := by
    push_cast; rw [← hzn, ← mul_assoc, hz0, one_mul]
  constructor
  · push_cast
    rw [show (2 : ℚ) ^ n * (v : ℚ) = ((2 ^ n * v : ℕ) : ℚ) by push_cast; rfl]
    linear_combination ((v : ℚ) + (Δ : ℚ)) * hcore + htail
  · push_cast [Nat.cast_sub hΔ]
    rw [show (2 : ℚ) ^ n * (v : ℚ) = ((2 ^ n * v : ℕ) : ℚ) by push_cast; rfl]
    linear_combination ((v : ℚ) - (Δ : ℚ)) * hcore + htail

/-- Identification of Bressoud's alternating $q$-binomial polynomial in `Theorem 5.9`
(`\label{T4.7}`, `\eqref{4.25}`, `line 825`) with the bilateral `finsum` of `\eqref{4.24}` for
$\Delta < v$. -/
theorem bressoudG_theorem4_7_eq_finsum {A : Type*} [CommRing A] (q : A) {v Δ : ℕ} (n : ℕ)
    (hΔ : Δ < v) (L : ℕ) :
    bressoudG q ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ)) ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v + Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(n : ℤ)))
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v - Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(n : ℤ)))
        (2 ^ n * v) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * (v : ℤ) * j * j +
              2 * (v : ℤ) * (fourPowSum n : ℤ) * (Δ : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ))
            ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ) - (2 ^ n : ℤ) * (v : ℤ) * j) := by
  obtain ⟨ha, hb⟩ := mul_alpha_beta_theorem4_7 (n := n) hΔ.le
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
    bressoudG_eq_finsum_of_mul q L (Δ * 2 ^ (n - 1)) (2 ^ n * v)
      (mul_pos (pow_pos (by decide) n) (by omega)) ha hb
      (fun j ↦ quad_424_nonneg hΔ j)
      (fun j ↦ by push_cast [Nat.cast_sub hΔ.le]; ring)

/-- `Theorem 5.9` (`\label{T4.7}`, `\eqref{4.25}`, `lines 822–828`): for $1 \le n$, $2 \le v$,
$\Delta < v$, and $L \in \mathbb{N}$, the Bressoud polynomial
$$G\Bigl(L - \Delta 2^{n - 1}, L + \Delta 2^{n - 1},
  2 \frac{2^n - 2^{-n}}{3} (v + \Delta) + 2^{-n},
  2 \frac{2^n - 2^{-n}}{3} (v - \Delta) + 2^{-n}, 2^n v, X\Bigr)$$
has nonnegative coefficients in $R[X]$ over any ordered commutative ring `R`. -/
theorem theorem4_7_positivity (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v n Δ : ℕ} (hn : 1 ≤ n) (hv : 2 ≤ v) (hΔ : Δ < v) (L : ℕ) :
    (polyBressoudG R ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v + Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(n : ℤ)))
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v - Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(n : ℤ)))
        (2 ^ n * v)).HasNonnegCoeffs := by
  rw [polyBressoudG_def, bressoudG_theorem4_7_eq_finsum _ n hΔ L]
  exact hasNonnegCoeffs_positivity_4_24 R hv (by omega) hΔ L

/-- Specialization `line 830`: at $n = 1$, the Bressoud polynomial in `Theorem 5.9`
(`\label{T4.7}`, `\eqref{4.25}`) reduces identically to `\eqref{1.8}` whenever $\Delta < v$. -/
theorem theorem4_7_n_eq_one_eq_1_8 {A : Type*} [CommRing A] (q : A) {v Δ : ℕ} (hΔ : Δ < v)
    (L : ℕ) :
    bressoudG q ((L : ℤ) - (Δ : ℤ) * (2 ^ (1 - 1) : ℤ))
        ((L : ℤ) + (Δ : ℤ) * (2 ^ (1 - 1) : ℤ))
        (2 * ((2 : ℚ) ^ (1 : ℤ) - (2 : ℚ) ^ (-(1 : ℤ))) / 3 * ((v + Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(1 : ℤ)))
        (2 * ((2 : ℚ) ^ (1 : ℤ) - (2 : ℚ) ^ (-(1 : ℤ))) / 3 * ((v - Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(1 : ℤ)))
        (2 ^ 1 * v) =
      bressoudG q ((L : ℤ) - (Δ : ℤ)) ((L : ℤ) + (Δ : ℤ))
        ((v : ℚ) + (Δ : ℚ) + 1 / 2) ((v : ℚ) - (Δ : ℚ) + 1 / 2) (2 * v) := by
  congr 1
  · norm_num
  · norm_num
  · push_cast; norm_num
  · push_cast [Nat.cast_sub hΔ.le]; norm_num

/-- Admissibility of `Theorem 5.9` (`\label{T4.7}`, `\eqref{4.25}`) in Bressoud's `Conjecture 1.1`
(`line 831`) for $1 \le n$, $2 \le v$, $\Delta < v$, and $\Delta \cdot 2^{n - 1} \le L$. -/
theorem isBressoudAdmissible_theorem4_7 {v n Δ L : ℕ} (hn : 1 ≤ n) (hv : 2 ≤ v) (hΔ : Δ < v)
    (hL : Δ * 2 ^ (n - 1) ≤ L) :
    IsBressoudAdmissible ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
      ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
      (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v + Δ : ℕ) : ℚ) +
        (2 : ℚ) ^ (-(n : ℤ)))
      (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v - Δ : ℕ) : ℚ) +
        (2 : ℚ) ^ (-(n : ℤ)))
      (2 ^ n * v) := by
  have h2n : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  have hK : 4 ≤ 2 ^ n * v := by nlinarith
  obtain ⟨ha, hb⟩ := mul_alpha_beta_theorem4_7 (n := n) hΔ.le
  have hN : 0 ≤ (L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ) := by
    have hZ : ((Δ * 2 ^ (n - 1) : ℕ) : ℤ) ≤ (L : ℤ) := Int.ofNat_le.mpr hL
    push_cast at hZ; linarith
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  set t : ℚ := (2 : ℚ) ^ m
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
  have hv2 : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
  have hΔQ : (Δ : ℚ) + 1 ≤ (v : ℚ) := by exact_mod_cast hΔ
  have hΔ0 : (0 : ℚ) ≤ (Δ : ℚ) := Nat.cast_nonneg Δ
  set KQ : ℚ := ((2 ^ (m + 1) * v : ℕ) : ℚ)
  have hKQ : KQ = 2 * t * (v : ℚ) := by dsimp [KQ, t]; push_cast; ring
  have h3S : 3 * (fourPowSum (m + 1) : ℚ) = 4 * t ^ 2 - 1 := by
    have h := three_mul_fourPowSum_rat (m + 1)
    rw [show (2 : ℚ) ^ (m + 1) = 2 * t by dsimp [t]; ring] at h; linarith
  set αQ := 2 * ((2 : ℚ) ^ ((m + 1 : ℕ) : ℤ) - (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ))) / 3 *
    ((v + Δ : ℕ) : ℚ) + (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ))
  set βQ := 2 * ((2 : ℚ) ^ ((m + 1 : ℕ) : ℤ) - (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ))) / 3 *
    ((v - Δ : ℕ) : ℚ) + (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ))
  have ha3 :
      3 * (αQ * KQ) = 2 * (v : ℚ) * (4 * t ^ 2 - 1) * ((v : ℚ) + (Δ : ℚ)) + 3 * (v : ℚ) := by
    have ha' : αQ * KQ = ((2 * v * fourPowSum (m + 1) * (v + Δ) + v : ℕ) : ℚ) := ha
    push_cast at ha'
    linear_combination 3 * ha' + 2 * (v : ℚ) * ((v : ℚ) + (Δ : ℚ)) * h3S
  have hb3 :
      3 * (βQ * KQ) = 2 * (v : ℚ) * (4 * t ^ 2 - 1) * ((v : ℚ) - (Δ : ℚ)) + 3 * (v : ℚ) := by
    have hb' : βQ * KQ = ((2 * v * fourPowSum (m + 1) * (v - Δ) + v : ℕ) : ℚ) := hb
    push_cast [Nat.cast_sub hΔ.le] at hb'
    linear_combination 3 * hb' + 2 * (v : ℚ) * ((v : ℚ) - (Δ : ℚ)) * h3S
  have hsum := admissible_sum_bounds_2pow_v' hv ht1 hKQ
    (sum3 := 3 * ((αQ + βQ) * KQ))
    (by rw [show 3 * ((αQ + βQ) * KQ) = 3 * (αQ * KQ) + 3 * (βQ * KQ) by ring, ha3, hb3]; ring)
  have hNM : (((L : ℤ) - (Δ : ℤ) * (2 ^ (m + 1 - 1) : ℤ) : ℤ) : ℚ) -
      (((L : ℤ) + (Δ : ℤ) * (2 ^ (m + 1 - 1) : ℤ) : ℤ) : ℚ) = -2 * t * (Δ : ℚ) := by
    rw [Nat.add_sub_cancel]; dsimp [t]; push_cast; ring
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  refine isBressoudAdmissible_of_mul_three (by omega) (by omega) hN (by positivity) ha hb
    hsum.1 hsum.2 ?_ ?_
  · have hpos : 0 ≤ (4 * t ^ 2 + 2) * (v : ℚ) * ((v : ℚ) - (Δ : ℚ) - 1) +
        (4 * (t ^ 2 - 1) + 3) * (v : ℚ) :=
      add_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg (by nlinarith) (by positivity))
    rw [hNM, show 3 * ((βQ - KQ) * KQ) = 3 * (βQ * KQ) - 3 * KQ ^ 2 by ring, hb3]
    change _ ≤ 3 * (-2 * t * (Δ : ℚ) * KQ)
    rw [hKQ]
    linarith [hpos, show 3 * (-2 * t * (Δ : ℚ) * (2 * t * (v : ℚ))) -
        ((2 * (v : ℚ) * (4 * t ^ 2 - 1) * ((v : ℚ) - (Δ : ℚ)) + 3 * (v : ℚ)) -
          3 * (2 * t * (v : ℚ)) ^ 2) =
      (4 * t ^ 2 + 2) * (v : ℚ) * ((v : ℚ) - (Δ : ℚ) - 1) +
        (4 * (t ^ 2 - 1) + 3) * (v : ℚ) by ring]
  · have hpos : 0 ≤ (4 * t ^ 2 + 2) * (v : ℚ) * ((v : ℚ) + (Δ : ℚ) - 1) +
        (4 * (t ^ 2 - 1) + 3) * (v : ℚ) :=
      add_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg (by nlinarith) (by positivity))
    rw [hNM, show 3 * ((KQ - αQ) * KQ) = 3 * KQ ^ 2 - 3 * (αQ * KQ) by ring, ha3]
    change 3 * (-2 * t * (Δ : ℚ) * KQ) ≤ _
    rw [hKQ]
    linarith [hpos, show (3 * (2 * t * (v : ℚ)) ^ 2 -
          (2 * (v : ℚ) * (4 * t ^ 2 - 1) * ((v : ℚ) + (Δ : ℚ)) + 3 * (v : ℚ))) -
        3 * (-2 * t * (Δ : ℚ) * (2 * t * (v : ℚ))) =
      (4 * t ^ 2 + 2) * (v : ℚ) * ((v : ℚ) + (Δ : ℚ) - 1) +
        (4 * (t ^ 2 - 1) + 3) * (v : ℚ) by ring]

/-- Equivalence between `QAnalogue.BressoudPositivityConjecture` and Bressoud's `Conjecture 1.1`
(`\label{C1.1}`, `\eqref{1.2c1}`–`\eqref{1.2c3}`, `lines 160–176`) stated directly over natural
bounds $K, N, M \in \mathbb{N}$ with $0 < K$ and $\alpha K, \beta K \in \mathbb{N}$. -/
theorem bressoudPositivityConjecture_iff_1_2c :
    BressoudPositivityConjecture ↔
      ∀ (K N M : ℕ) (α β : ℚ),
        0 < K →
        (∃ a b : ℕ, α * (K : ℚ) = (a : ℚ) ∧ β * (K : ℚ) = (b : ℚ)) →
        (if K = 2 then
          1 < α + β ∧ α + β < 2 * (K : ℚ) - 1 ∧
            β - (K : ℚ) < (N : ℚ) - (M : ℚ) ∧ (N : ℚ) - (M : ℚ) < (K : ℚ) - α
        else
          1 ≤ α + β ∧ α + β ≤ 2 * (K : ℚ) - 1 ∧
            β - (K : ℚ) ≤ (N : ℚ) - (M : ℚ) ∧ (N : ℚ) - (M : ℚ) ≤ (K : ℚ) - α) →
        (polyBressoudG ℤ (N : ℤ) (M : ℤ) α β K).HasNonnegCoeffs := by
  rw [bressoudPositivityConjecture_def]
  constructor
  · intro h K N M α β hK hab hineq
    refine h (N : ℤ) (M : ℤ) α β K ?_
    rw [isBressoudAdmissible_def]
    exact ⟨hK, Nat.cast_nonneg N, Nat.cast_nonneg M, hab, by simpa using hineq⟩
  · intro h N M α β K hadm
    rw [isBressoudAdmissible_def] at hadm
    rcases hadm with ⟨hK, hN0, hM0, hab, hineq⟩
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN0
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hM0
    exact h K n m α β hK hab (by simpa using hineq)

/-- Conditional consequence of `QAnalogue.BressoudPositivityConjecture`: if Bressoud's conjecture
holds, then for every ordered commutative ring `R` and every admissible tuple
`(N, M, α, β, K)`, `polyBressoudG R N M α β K` has nonnegative coefficients. -/
theorem hasNonnegCoeffs_of_bressoudPositivityConjecture
    (hConj : BressoudPositivityConjecture) (R : Type*) [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {N M : ℤ} {α β : ℚ} {K : ℕ} (hAdm : IsBressoudAdmissible N M α β K) :
    (polyBressoudG R N M α β K).HasNonnegCoeffs := by
  have hZ := hConj N M α β K hAdm
  rw [← map_polyBressoudG (Int.castRingHom R) N M α β K]
  intro i
  rw [Polynomial.coeff_map, Int.coe_castRingHom]
  exact Int.cast_nonneg (hZ i)

/-- Unconditional synthesis (`line 831`): all three infinite families of `Theorems 5.7, 5.8, 5.9`
(`\label{T4.5}`–`\label{T4.7}`) simultaneously satisfy `IsBressoudAdmissible` and
`(polyBressoudG ℤ ...).HasNonnegCoeffs` under standard Lean axioms, establishing infinitely many
cases of `Conjecture 1.1`. -/
theorem settled_bressoud_families :
    (∀ v n L : ℕ, 2 ≤ v → 2 ≤ n → 2 ^ (n - 2) ≤ L →
      IsBressoudAdmissible ((L : ℤ) - (2 ^ (n - 2) : ℤ)) ((L : ℤ) + (2 ^ (n - 2) : ℤ))
        (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          ((2 : ℚ) ^ (n : ℤ) + (2 : ℚ) ^ (1 - (n : ℤ))) / 3)
        (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          ((2 : ℚ) ^ (2 - (n : ℤ)) - (2 : ℚ) ^ (n : ℤ)) / 3)
        (2 ^ n * v) ∧
      (polyBressoudG ℤ ((L : ℤ) - (2 ^ (n - 2) : ℤ)) ((L : ℤ) + (2 ^ (n - 2) : ℤ))
        (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          ((2 : ℚ) ^ (n : ℤ) + (2 : ℚ) ^ (1 - (n : ℤ))) / 3)
        (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          ((2 : ℚ) ^ (2 - (n : ℤ)) - (2 : ℚ) ^ (n : ℤ)) / 3)
        (2 ^ n * v)).HasNonnegCoeffs) ∧
    (∀ v n Δ L : ℕ, 2 ≤ v → 1 ≤ n → Δ < v → Δ * 2 ^ (n - 1) ≤ L →
      IsBressoudAdmissible ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        (((v + Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
            1 / ((2 ^ n * v : ℕ) : ℚ)))
        (((v - Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
            1 / ((2 ^ n * v : ℕ) : ℚ)))
        (2 ^ n * v) ∧
      (polyBressoudG ℤ ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        (((v + Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
            1 / ((2 ^ n * v : ℕ) : ℚ)))
        (((v - Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
            1 / ((2 ^ n * v : ℕ) : ℚ)))
        (2 ^ n * v)).HasNonnegCoeffs) ∧
    (∀ v n Δ L : ℕ, 2 ≤ v → 1 ≤ n → Δ < v → Δ * 2 ^ (n - 1) ≤ L →
      IsBressoudAdmissible ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v + Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(n : ℤ)))
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v - Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(n : ℤ)))
        (2 ^ n * v) ∧
      (polyBressoudG ℤ ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v + Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(n : ℤ)))
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 * ((v - Δ : ℕ) : ℚ) +
          (2 : ℚ) ^ (-(n : ℤ)))
        (2 ^ n * v)).HasNonnegCoeffs) :=
  ⟨fun _ _ L hv hn hL ↦ ⟨isBressoudAdmissible_theorem4_5 hv hn hL, theorem4_5_positivity ℤ hv hn L⟩,
   fun _ _ _ L hv hn hΔ hL ↦
     ⟨isBressoudAdmissible_theorem4_6 hv hn hΔ hL, theorem4_6_positivity ℤ hv hn hΔ L⟩,
   fun _ _ _ L hv hn hΔ hL ↦
     ⟨isBressoudAdmissible_theorem4_7 hn hv hΔ hL, theorem4_7_positivity ℤ hn hv hΔ L⟩⟩

/-- Concrete non-degenerate intended-domain witness at $(v, n, \Delta, L) = (2, 2, 1, 2)$
($v \ge 2$, $n \ge 2$, $0 < \Delta < v$, $2^{n - 2} \le L$, $\Delta \cdot 2^{n - 1} \le L$)
jointly instantiating `Theorems 5.7, 5.8, 5.9` (`\label{T4.5}`–`\label{T4.7}`) together with
explicit non-constant polynomial evaluation $G(1, 3, 13/2, 4, 8, X) = 1 + X + X^2 + X^3$. -/
theorem intended_domain_witness_positivity_families :
    IsBressoudAdmissible 1 3 (13 / 2) 4 8 ∧
      polyBressoudG ℤ 1 3 (13 / 2) 4 8 =
        1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 ∧
      (polyBressoudG ℤ 1 3 (13 / 2) 4 8).HasNonnegCoeffs ∧
      IsBressoudAdmissible 0 4 (63 / 8) (21 / 8) 8 ∧
      (polyBressoudG ℤ 0 4 (63 / 8) (21 / 8) 8).HasNonnegCoeffs ∧
      IsBressoudAdmissible 0 4 (31 / 4) (11 / 4) 8 ∧
      (polyBressoudG ℤ 0 4 (31 / 4) (11 / 4) 8).HasNonnegCoeffs := by
  have ha45 := isBressoudAdmissible_theorem4_5 (v := 2) (n := 2) (L := 2)
    (by decide) (by decide) (by decide)
  have hp45 := theorem4_5_positivity ℤ (v := 2) (n := 2) (by decide) (by decide) 2
  have ha46 := isBressoudAdmissible_theorem4_6 (v := 2) (n := 2) (Δ := 1) (L := 2)
    (by decide) (by decide) (by decide) (by decide)
  have hp46 := theorem4_6_positivity ℤ (v := 2) (n := 2) (Δ := 1) (L := 2)
    (by decide) (by decide) (by decide)
  have ha47 := isBressoudAdmissible_theorem4_7 (v := 2) (n := 2) (Δ := 1) (L := 2)
    (by decide) (by decide) (by decide) (by decide)
  have hp47 := theorem4_7_positivity ℤ (v := 2) (n := 2) (Δ := 1) (L := 2)
    (by decide) (by decide) (by decide)
  norm_num at ha45 hp45 ha46 hp46 ha47 hp47
  have heval : polyBressoudG ℤ 1 3 (13 / 2) 4 8 =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [polyBressoudG_def, bressoudG_eq_sum_Icc _ 1 3 (13 / 2) 4 (by decide : 0 < 8) 4 (by decide)]
    rw [← Finset.sum_subset
      (by decide : ({0} : Finset ℤ) ⊆ Finset.Icc (-((4 : ℕ) : ℤ)) ((4 : ℕ) : ℤ))]
    · rw [Finset.sum_singleton]
      simp only [Int.natAbs_zero, pow_zero, bressoudExp_zero_j, one_mul, mul_zero, sub_zero]
      rw [show (1 : ℤ) + 3 = 4 from rfl, qBinomZ_one_right _ (by omega)]
      simp [qInt_succ]
    · intro j hj hj0
      rw [Finset.mem_singleton] at hj0
      rcases lt_or_gt_of_ne hj0 with hlt | hgt
      · rw [qBinomZ_of_lt _ (by omega : (1 : ℤ) + 3 < 1 - ((8 : ℕ) : ℤ) * j), mul_zero]
      · rw [qBinomZ_of_neg_right _ _ (by omega : (1 : ℤ) - ((8 : ℕ) : ℤ) * j < 0), mul_zero]
  exact ⟨ha45, heval, hp45, ha46, hp46, ha47, hp47⟩

end ThirdPositivityFamilyAndConjecture

end Papers.arxiv_2111_13994
