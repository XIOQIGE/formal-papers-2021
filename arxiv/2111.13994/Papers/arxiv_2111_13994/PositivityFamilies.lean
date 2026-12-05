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

import Papers.arxiv_2111_13994.EvenModuliCompanions
import Papers.arxiv_2111_13994.Transformations

/-!
# First and Second Infinite Bressoud Positivity Families

This module formalizes the first two infinite families of Bressoud $G$-polynomial positivity
theorems (`Theorems 5.7` and `5.8`, `\label{T4.5}`–`\label{T4.6}`, together with `\eqref{4.19}`,
`\eqref{4.26n=1}`, `\eqref{4.27}`, the $n = 1$ reduction of `Theorem 5.8`, and
`IsBressoudAdmissible` verifications) from Section 5 of Alexander Berkovich, *Bressoud's identities
for even moduli. New companions and related positivity results*, `arXiv:2111.13994`
(`main.tex`, `lines 772–810`) under standard Lean axioms.

## Main declarations

- **Shared `fourPowSum` / `bressoudG` / admissibility helpers**:
  `Papers.arxiv_2111_13994.three_mul_fourPowSum_int`,
  `Papers.arxiv_2111_13994.three_mul_fourPowSum_rat`,
  `Papers.arxiv_2111_13994.bressoudG_eq_finsum_of_mul`,
  `Papers.arxiv_2111_13994.isBressoudAdmissible_of_mul_three`.
- **First infinite positivity family (`\eqref{4.19}`, `Theorem 5.7` `\label{T4.5}`
  `\eqref{4.20}`)**:
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_positivity_4_19`,
  `Papers.arxiv_2111_13994.bressoudG_theorem4_5_eq_finsum`,
  `Papers.arxiv_2111_13994.theorem4_5_positivity`,
  `Papers.arxiv_2111_13994.isBressoudAdmissible_theorem4_5`.
- **Second infinite positivity family (`\eqref{4.26n=1}`, `\eqref{4.27}`, `Theorem 5.8`
  `\label{T4.6}` `\eqref{4.28}`)**:
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_positivity_4_26`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_positivity_4_27`,
  `Papers.arxiv_2111_13994.bressoudG_theorem4_6_eq_finsum`,
  `Papers.arxiv_2111_13994.theorem4_6_positivity`,
  `Papers.arxiv_2111_13994.theorem4_6_n_eq_one_eq_1_4`,
  `Papers.arxiv_2111_13994.isBressoudAdmissible_theorem4_6`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`):
- `\eqref{4.19}`, `Theorem 5.7` (`\label{T4.5}`, `\eqref{4.20}`, `lines 772–784`):
  `hasNonnegCoeffs_positivity_4_19`, `bressoudG_theorem4_5_eq_finsum`, `theorem4_5_positivity`,
  `isBressoudAdmissible_theorem4_5`.
- `\eqref{4.26n=1}`, `\eqref{4.27}`, `Theorem 5.8` (`\label{T4.6}`, `\eqref{4.28}`,
  `lines 786–810`): `hasNonnegCoeffs_positivity_4_26`, `hasNonnegCoeffs_positivity_4_27`,
  `bressoudG_theorem4_6_eq_finsum`, `theorem4_6_positivity`, `theorem4_6_n_eq_one_eq_1_4`,
  `isBressoudAdmissible_theorem4_6`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue
open scoped Polynomial

/-! ### Shared arithmetic, `bressoudG`, and admissibility helpers -/

section FamilyHelpers

private lemma four_pow_eq_two_pow_sq {R : Type*} [CommRing R] (n : ℕ) :
    (4 : R) ^ n = ((2 : R) ^ n) ^ 2 := by
  rw [show (4 : R) = (2 : R) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]

/-- Integer identity $3 S_4(n) + 1 = (2^n)^2$ for `QAnalogue.fourPowSum`. -/
lemma three_mul_fourPowSum_int (n : ℕ) :
    3 * (fourPowSum n : ℤ) + 1 = (2 ^ n : ℤ) ^ 2 := by
  have h := congrArg (Nat.cast (R := ℤ)) (three_mul_fourPowSum n)
  push_cast at h
  linarith [four_pow_eq_two_pow_sq (R := ℤ) n]

/-- Rational identity $3 S_4(n) + 1 = (2^n)^2$ for `QAnalogue.fourPowSum`. -/
lemma three_mul_fourPowSum_rat (n : ℕ) :
    3 * (fourPowSum n : ℚ) + 1 = ((2 : ℚ) ^ n) ^ 2 := by
  have h := congrArg (Nat.cast (R := ℚ)) (three_mul_fourPowSum n)
  push_cast at h
  linarith [four_pow_eq_two_pow_sq (R := ℚ) n]

private lemma quad_lin_nonneg' {A B : ℤ} (hBA : -A ≤ B ∧ B ≤ A) (j : ℤ) :
    0 ≤ A * j * j + B * j := by
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hpos : 0 ≤ (-j) * (A * (-j) - B) := mul_nonneg (by omega) (by nlinarith)
    linarith [show (-j) * (A * (-j) - B) = A * j * j + B * j by ring]
  · simp
  · have hpos : 0 ≤ j * (A * j + B) := mul_nonneg (by omega) (by nlinarith)
    linarith [show j * (A * j + B) = A * j * j + B * j by ring]

private lemma quad_v_Δ_nonneg' {v Δ : ℕ} (hΔ : Δ ≤ v) (j : ℤ) :
    0 ≤ (v : ℤ) * j * j + (Δ : ℤ) * j :=
  quad_lin_nonneg' ⟨by omega, by omega⟩ j

private lemma quad_v_S_nonneg' {v S : ℕ} (hv : 1 ≤ v) (j : ℤ) :
    0 ≤ (v : ℤ) * (2 * (S : ℤ) * (v : ℤ) + 1) * j * j + (S : ℤ) * (v : ℤ) * j := by
  have h1 : (S : ℤ) ≤ 2 * (S : ℤ) * (v : ℤ) + 1 := by
    nlinarith [show (1 : ℤ) ≤ (v : ℤ) by exact_mod_cast hv,
      show (0 : ℤ) ≤ (S : ℤ) from Nat.cast_nonneg S]
  have h2 : (v : ℤ) * (S : ℤ) ≤ (v : ℤ) * (2 * (S : ℤ) * (v : ℤ) + 1) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg v)
  have hvs : (0 : ℤ) ≤ (v : ℤ) * (S : ℤ) := mul_nonneg (Nat.cast_nonneg v) (Nat.cast_nonneg S)
  exact quad_lin_nonneg' ⟨by linarith, by linarith⟩ j

/-- Bilateral `finsum` reduction of `QAnalogue.bressoudG q (L - d) (L + d) α β K` when
$\alpha K = a$, $\beta K = b$, and $2 e(j) = a j(j + 1) + b j(j - 1)$ with $e(j) \ge 0$. -/
lemma bressoudG_eq_finsum_of_mul {A : Type*} [CommRing A] (q : A)
    (L d K : ℕ) (hK : 0 < K) {α β : ℚ} {a b : ℕ}
    (ha : α * (K : ℚ) = (a : ℚ)) (hb : β * (K : ℚ) = (b : ℚ))
    {e : ℤ → ℤ} (he_nn : ∀ j, 0 ≤ e j)
    (he_eq : ∀ j : ℤ, 2 * e j = (a : ℤ) * (j * (j + 1)) + (b : ℤ) * (j * (j - 1))) :
    bressoudG q ((L : ℤ) - (d : ℤ)) ((L : ℤ) + (d : ℤ)) α β K =
      ∑ᶠ j : ℤ, (-1 : A) ^ j.natAbs * q ^ (e j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - (d : ℤ) - (K : ℤ) * j) := by
  rw [bressoudG_eq_finsum q _ _ α β hK]
  refine finsum_congr fun j ↦ ?_
  have hexp : bressoudExp α β K j = (e j).natAbs := by
    have h1 : 2 * (j * (j + 1) / 2) = j * (j + 1) := by
      rcases Int.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [show (r + r) * (r + r + 1) = 2 * (r * (2 * r + 1)) by ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      · rw [show (2 * r + 1) * (2 * r + 1 + 1) = 2 * ((2 * r + 1) * (r + 1)) by ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
    have h2 : 2 * (j * (j - 1) / 2) = j * (j - 1) := by
      rcases Int.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [show (r + r) * (r + r - 1) = 2 * (r * (2 * r - 1)) by ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
      · rw [show (2 * r + 1) * (2 * r + 1 - 1) = 2 * ((2 * r + 1) * r) by ring,
          Int.mul_ediv_cancel_left _ (by norm_num)]
    have hZ : (a : ℤ) * (j * (j + 1) / 2) + (b : ℤ) * (j * (j - 1) / 2) = e j := by
      have h2e := he_eq j
      have h1' : (a : ℤ) * (2 * (j * (j + 1) / 2)) = (a : ℤ) * (j * (j + 1)) := by rw [h1]
      have h2' : (b : ℤ) * (2 * (j * (j - 1) / 2)) = (b : ℤ) * (j * (j - 1)) := by rw [h2]
      linarith
    have hQ : ((bressoudExp α β K j : ℕ) : ℚ) = (e j : ℚ) := by
      rw [bressoudExp_nonneg_of_mul ha hb j, bressoudExpRat_eq_cast_of_mul ha hb j, hZ]
    have hZ' : (bressoudExp α β K j : ℤ) = e j := by exact_mod_cast hQ
    have hnn := he_nn j
    omega
  rw [hexp, show ((L : ℤ) - (d : ℤ)) + ((L : ℤ) + (d : ℤ)) = 2 * (L : ℤ) by ring,
    show ((L : ℤ) - (d : ℤ)) - ((K : ℕ) : ℤ) * j = (L : ℤ) - (d : ℤ) - (K : ℤ) * j by ring]

/-- Verification of `QAnalogue.IsBressoudAdmissible` for $K \ne 2$ after clearing denominators
by $3 K$. -/
lemma isBressoudAdmissible_of_mul_three {N M : ℤ} {α β : ℚ} {K a b : ℕ}
    (hK2 : K ≠ 2) (hK0 : 0 < K) (hN : 0 ≤ N) (hM : 0 ≤ M)
    (ha : α * (K : ℚ) = (a : ℚ)) (hb : β * (K : ℚ) = (b : ℚ))
    (h1 : 3 * (K : ℚ) ≤ 3 * ((α + β) * (K : ℚ)))
    (h2 : 3 * ((α + β) * (K : ℚ)) ≤ 3 * ((2 * (K : ℚ) - 1) * (K : ℚ)))
    (h3 : 3 * ((β - (K : ℚ)) * (K : ℚ)) ≤ 3 * (((N : ℚ) - (M : ℚ)) * (K : ℚ)))
    (h4 : 3 * (((N : ℚ) - (M : ℚ)) * (K : ℚ)) ≤ 3 * (((K : ℚ) - α) * (K : ℚ))) :
    IsBressoudAdmissible N M α β K := by
  have h3K : (0 : ℚ) < 3 * (K : ℚ) := by positivity
  rw [isBressoudAdmissible_of_ne_two hK2]
  exact ⟨hK0, hN, hM, ⟨a, b, ha, hb⟩,
    le_of_mul_le_mul_right (by linarith) h3K, le_of_mul_le_mul_right (by linarith) h3K,
    le_of_mul_le_mul_right (by linarith) h3K, le_of_mul_le_mul_right (by linarith) h3K⟩

private lemma admissible_sum_bounds_2pow_v {v : ℕ} {t KQ sum3 : ℚ} (hv : 2 ≤ v) (ht1 : 1 ≤ t)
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

end FamilyHelpers

/-! ### Part 1: First infinite positivity family (`\eqref{4.19}`, `Theorem 5.7`) -/

section FirstPositivityFamily

/-- Iterated bilateral polynomial positivity `\eqref{4.19}` (`lines 772–777`): for $2 \le v$,
$2 \le n$, and $L \in \mathbb{N}$,
$\sum_{j \in \mathbb{Z}} (-1)^{|j|}
  X^{|v (2 \frac{4^n - 1}{3} v + 1) j^2 + \frac{4^n - 1}{3} v j|}
  \binom{2 L}{L - 2^{n - 2} - 2^n v j}_X$
has nonnegative coefficients over any ordered commutative ring `R`. -/
theorem hasNonnegCoeffs_positivity_4_19 (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v n : ℕ} (hv : 2 ≤ v) (hn : 2 ≤ n) (L : ℕ) :
    (∑ᶠ j : ℤ,
      (-1 : R[X]) ^ j.natAbs *
        (Polynomial.X : R[X]) ^
          ((v : ℤ) * (2 * (fourPowSum n : ℤ) * (v : ℤ) + 1) * j * j +
            (fourPowSum n : ℤ) * (v : ℤ) * j).natAbs *
        qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ))
          ((L : ℤ) - (2 ^ (n - 2) : ℤ) - (2 ^ n : ℤ) * (v : ℤ) * j)).HasNonnegCoeffs := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m generalizing L with
  | zero =>
    have hf2 : (fourPowSum 2 : ℤ) = 5 := by decide
    have h416 := hasNonnegCoeffs_positivity_4_16w R hv L
    have heq :
        (∑ᶠ j : ℤ, (-1 : R[X]) ^ j.natAbs * (Polynomial.X : R[X]) ^
              ((v : ℤ) * (1 + 10 * (v : ℤ)) * j * j + 5 * (v : ℤ) * j).natAbs *
            qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ)) ((L : ℤ) - 1 - 4 * (v : ℤ) * j)) =
          ∑ᶠ j : ℤ, (-1 : R[X]) ^ j.natAbs *
            (Polynomial.X : R[X]) ^
              ((v : ℤ) * (2 * (fourPowSum 2 : ℤ) * (v : ℤ) + 1) * j * j +
                (fourPowSum 2 : ℤ) * (v : ℤ) * j).natAbs *
            qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ))
              ((L : ℤ) - (2 ^ (0 + 2 - 2) : ℤ) - (2 ^ (0 + 2) : ℤ) * (v : ℤ) * j) := by
      refine finsum_congr fun j ↦ ?_; rw [hf2]
      have hexp :
          (v : ℤ) * (1 + 10 * (v : ℤ)) * j * j + 5 * (v : ℤ) * j =
            (v : ℤ) * (2 * 5 * (v : ℤ) + 1) * j * j + 5 * (v : ℤ) * j := by ring
      have hidx :
          (L : ℤ) - 1 - 4 * (v : ℤ) * j =
            (L : ℤ) - (2 ^ (0 + 2 - 2) : ℤ) - (2 ^ (0 + 2) : ℤ) * (v : ℤ) * j := by norm_num
      rw [hexp, hidx]
    rwa [heq] at h416
  | succ m ih =>
    set n₀ : ℕ := m + 2
    have h3S := three_mul_fourPowSum_int n₀
    let e₀ : ℤ → ℤ := fun j ↦
      (v : ℤ) * (2 * (fourPowSum n₀ : ℤ) * (v : ℤ) + 1) * j * j +
        (fourPowSum n₀ : ℤ) * (v : ℤ) * j
    let e₁ : ℤ → ℤ := fun j ↦
      (v : ℤ) * (2 * (fourPowSum (n₀ + 1) : ℤ) * (v : ℤ) + 1) * j * j +
        (fourPowSum (n₀ + 1) : ℤ) * (v : ℤ) * j
    have hv1 : 1 ≤ v := by omega
    have hstep := polyWTransform_affine_step R (K := 2 ^ n₀ * v) (d := 2 ^ m)
      (mul_pos (pow_pos (by decide) _) hv1) L (e₀ := e₀) (e₁ := e₁)
      (quad_v_S_nonneg' hv1) (quad_v_S_nonneg' hv1)
      (fun j ↦ by
        dsimp only [e₀, e₁]
        have hsucc : (fourPowSum (n₀ + 1) : ℤ) = 4 * (fourPowSum n₀ : ℤ) + 1 := by
          exact_mod_cast fourPowSum_succ n₀
        have h4m : 4 * (2 ^ m : ℤ) * (2 ^ n₀ : ℤ) = (2 ^ n₀ : ℤ) ^ 2 := by
          rw [show (2 ^ n₀ : ℤ) = 4 * (2 ^ m : ℤ) by dsimp [n₀]; ring]; ring
        rw [hsucc]; push_cast
        linear_combination ((v : ℤ) * j + 2 * (v : ℤ) ^ 2 * j ^ 2) * h3S.symm +
          (v : ℤ) * j * h4m)
      (fun k ↦ by
        simpa only [e₀, n₀, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          mul_assoc] using ih k)
    simpa only [e₁, n₀, show m + 1 + 2 - 2 = m + 1 by omega, show m + 1 + 2 = n₀ + 1 by omega,
      show 2 * 2 ^ m = 2 ^ (m + 1) by ring, show 2 * (2 ^ n₀ * v) = 2 ^ (n₀ + 1) * v by ring,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using hstep

private lemma mul_alpha_beta_theorem4_5 {v n : ℕ} (hv : 2 ≤ v) :
    (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
        ((2 : ℚ) ^ (n : ℤ) + (2 : ℚ) ^ (1 - (n : ℤ))) / 3) * ((2 ^ n * v : ℕ) : ℚ) =
      ((v * (2 * v * fourPowSum n + fourPowSum n + 1) : ℕ) : ℚ) ∧
    (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
        ((2 : ℚ) ^ (2 - (n : ℤ)) - (2 : ℚ) ^ (n : ℤ)) / 3) * ((2 ^ n * v : ℕ) : ℚ) =
      ((v * ((2 * v - 1) * fourPowSum n + 1) : ℕ) : ℚ) := by
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hz0 : (2 : ℚ) ^ (-(n : ℤ)) * (2 : ℚ) ^ (n : ℤ) = 1 := by
    rw [← zpow_add₀ h2ne, neg_add_cancel, zpow_zero]
  have hz1 : (2 : ℚ) ^ (1 - (n : ℤ)) * (2 : ℚ) ^ (n : ℤ) = 2 := by
    rw [← zpow_add₀ h2ne, sub_add_cancel, zpow_one]
  have hz2 : (2 : ℚ) ^ (2 - (n : ℤ)) * (2 : ℚ) ^ (n : ℤ) = 4 := by
    rw [← zpow_add₀ h2ne, sub_add_cancel]; norm_num
  have hzn : (2 : ℚ) ^ (n : ℤ) = (2 : ℚ) ^ n := zpow_natCast 2 n
  have h3S := three_mul_fourPowSum_rat n
  rw [← hzn] at h3S
  constructor
  · push_cast
    rw [show (2 : ℚ) ^ n * (v : ℚ) = (2 : ℚ) ^ (n : ℤ) * (v : ℚ) by rw [hzn]]
    linear_combination ((v : ℚ) * (2 * (v : ℚ) + 1) / 3) * h3S.symm -
      ((v : ℚ) * (2 * (v : ℚ)) / 3) * hz0 + ((v : ℚ) / 3) * hz1
  · push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * v)]
    rw [show (2 : ℚ) ^ n * (v : ℚ) = (2 : ℚ) ^ (n : ℤ) * (v : ℚ) by rw [hzn]]
    linear_combination ((v : ℚ) * (2 * (v : ℚ) - 1) / 3) * h3S.symm -
      ((v : ℚ) * (2 * (v : ℚ)) / 3) * hz0 + ((v : ℚ) / 3) * hz2

/-- Identification of Bressoud's alternating $q$-binomial polynomial in `Theorem 5.7`
(`\label{T4.5}`, `\eqref{4.20}`, `line 781`) with the bilateral `finsum` of `\eqref{4.19}` for
$2 \le v$. -/
theorem bressoudG_theorem4_5_eq_finsum {A : Type*} [CommRing A] (q : A) {v : ℕ} (n : ℕ)
    (hv : 2 ≤ v) (L : ℕ) :
    bressoudG q ((L : ℤ) - (2 ^ (n - 2) : ℤ)) ((L : ℤ) + (2 ^ (n - 2) : ℤ))
        (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          ((2 : ℚ) ^ (n : ℤ) + (2 : ℚ) ^ (1 - (n : ℤ))) / 3)
        (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          ((2 : ℚ) ^ (2 - (n : ℤ)) - (2 : ℚ) ^ (n : ℤ)) / 3)
        (2 ^ n * v) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((v : ℤ) * (2 * (fourPowSum n : ℤ) * (v : ℤ) + 1) * j * j +
              (fourPowSum n : ℤ) * (v : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ))
            ((L : ℤ) - (2 ^ (n - 2) : ℤ) - (2 ^ n : ℤ) * (v : ℤ) * j) := by
  obtain ⟨ha, hb⟩ := mul_alpha_beta_theorem4_5 (n := n) hv
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
    bressoudG_eq_finsum_of_mul q L (2 ^ (n - 2)) (2 ^ n * v)
      (mul_pos (pow_pos (by decide) n) (by omega)) ha hb
      (fun j ↦ quad_v_S_nonneg' (by omega) j)
      (fun j ↦ by push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * v)]; ring)

/-- `Theorem 5.7` (`\label{T4.5}`, `\eqref{4.20}`, `lines 778–784`): for $2 \le v$, $2 \le n$, and
$L \in \mathbb{N}$, the Bressoud polynomial
$$G\Bigl(L - 2^{n - 2}, L + 2^{n - 2},
  2 v \frac{2^n - 2^{-n}}{3} + \frac{2^n + 2^{1 - n}}{3},
  2 v \frac{2^n - 2^{-n}}{3} + \frac{2^{2 - n} - 2^n}{3}, 2^n v, X\Bigr)$$
has nonnegative coefficients in $R[X]$ over any ordered commutative ring `R`. -/
theorem theorem4_5_positivity (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v n : ℕ} (hv : 2 ≤ v) (hn : 2 ≤ n) (L : ℕ) :
    (polyBressoudG R ((L : ℤ) - (2 ^ (n - 2) : ℤ)) ((L : ℤ) + (2 ^ (n - 2) : ℤ))
        (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          ((2 : ℚ) ^ (n : ℤ) + (2 : ℚ) ^ (1 - (n : ℤ))) / 3)
        (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          ((2 : ℚ) ^ (2 - (n : ℤ)) - (2 : ℚ) ^ (n : ℤ)) / 3)
        (2 ^ n * v)).HasNonnegCoeffs := by
  rw [polyBressoudG_def, bressoudG_theorem4_5_eq_finsum _ n hv L]
  exact hasNonnegCoeffs_positivity_4_19 R hv hn L

/-- Admissibility of `Theorem 5.7` (`\label{T4.5}`, `\eqref{4.20}`) in Bressoud's `Conjecture 1.1`
(`line 831`) for $2 \le v$, $2 \le n$, and $2^{n - 2} \le L$. -/
theorem isBressoudAdmissible_theorem4_5 {v n L : ℕ} (hv : 2 ≤ v) (hn : 2 ≤ n)
    (hL : 2 ^ (n - 2) ≤ L) :
    IsBressoudAdmissible ((L : ℤ) - (2 ^ (n - 2) : ℤ)) ((L : ℤ) + (2 ^ (n - 2) : ℤ))
      (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
        ((2 : ℚ) ^ (n : ℤ) + (2 : ℚ) ^ (1 - (n : ℤ))) / 3)
      (2 * (v : ℚ) * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
        ((2 : ℚ) ^ (2 - (n : ℤ)) - (2 : ℚ) ^ (n : ℤ)) / 3)
      (2 ^ n * v) := by
  have h2n : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hn)
  have hK : 8 ≤ 2 ^ n * v := by nlinarith
  obtain ⟨ha, hb⟩ := mul_alpha_beta_theorem4_5 (n := n) hv
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  set t : ℚ := (2 : ℚ) ^ m
  have ht1 : 1 ≤ t := one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 2)
  have hv2 : (2 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv
  set KQ : ℚ := ((2 ^ (m + 2) * v : ℕ) : ℚ)
  have hKQ : KQ = 4 * t * (v : ℚ) := by dsimp [KQ, t]; push_cast; ring
  have h3S : 3 * (fourPowSum (m + 2) : ℚ) = 16 * t ^ 2 - 1 := by
    have h := three_mul_fourPowSum_rat (m + 2)
    rw [show (2 : ℚ) ^ (m + 2) = 4 * t by dsimp [t]; ring] at h; linarith
  set αQ := 2 * (v : ℚ) * ((2 : ℚ) ^ ((m + 2 : ℕ) : ℤ) - (2 : ℚ) ^ (-((m + 2 : ℕ) : ℤ))) / 3 +
    ((2 : ℚ) ^ ((m + 2 : ℕ) : ℤ) + (2 : ℚ) ^ (1 - ((m + 2 : ℕ) : ℤ))) / 3
  set βQ := 2 * (v : ℚ) * ((2 : ℚ) ^ ((m + 2 : ℕ) : ℤ) - (2 : ℚ) ^ (-((m + 2 : ℕ) : ℤ))) / 3 +
    ((2 : ℚ) ^ (2 - ((m + 2 : ℕ) : ℤ)) - (2 : ℚ) ^ ((m + 2 : ℕ) : ℤ)) / 3
  have ha3 : 3 * (αQ * KQ) = (v : ℚ) * (2 * (v : ℚ) * (16 * t ^ 2 - 1) + 16 * t ^ 2 + 2) := by
    have ha' : αQ * KQ = ((v * (2 * v * fourPowSum (m + 2) + fourPowSum (m + 2) + 1) : ℕ) : ℚ) :=
      ha
    push_cast at ha'
    linear_combination 3 * ha' + (v : ℚ) * (2 * (v : ℚ) + 1) * h3S
  have hb3 : 3 * (βQ * KQ) = (v : ℚ) * ((2 * (v : ℚ) - 1) * (16 * t ^ 2 - 1) + 3) := by
    have hb' : βQ * KQ = ((v * ((2 * v - 1) * fourPowSum (m + 2) + 1) : ℕ) : ℚ) := hb
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * v)] at hb'
    linear_combination 3 * hb' + (v : ℚ) * (2 * (v : ℚ) - 1) * h3S
  have hNM : (((L : ℤ) - (2 ^ (m + 2 - 2) : ℤ) : ℤ) : ℚ) -
      (((L : ℤ) + (2 ^ (m + 2 - 2) : ℤ) : ℤ) : ℚ) = -2 * t := by
    rw [Nat.add_sub_cancel]; dsimp [t]; push_cast; ring
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  refine isBressoudAdmissible_of_mul_three (by omega) (by omega)
    (Int.sub_nonneg_of_le (by exact_mod_cast hL)) (by positivity) ha hb ?_ ?_ ?_ ?_
  · have hpos : 0 ≤ 4 * (v : ℚ) * ((v : ℚ) - 2) * (16 * t ^ 2 - 1) +
        (v : ℚ) * ((t - 1) * (128 * t + 116) + 114) := by
      refine add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)) ?_
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (by norm_num))
    rw [show 3 * ((αQ + βQ) * KQ) = 3 * (αQ * KQ) + 3 * (βQ * KQ) by ring, ha3, hb3]
    change 3 * KQ ≤ _
    rw [hKQ]
    linarith [hpos, show ((v : ℚ) * (2 * (v : ℚ) * (16 * t ^ 2 - 1) + 16 * t ^ 2 + 2) +
          (v : ℚ) * ((2 * (v : ℚ) - 1) * (16 * t ^ 2 - 1) + 3)) - 3 * (4 * t * (v : ℚ)) =
      4 * (v : ℚ) * ((v : ℚ) - 2) * (16 * t ^ 2 - 1) +
        (v : ℚ) * ((t - 1) * (128 * t + 116) + 114) by ring]
  · have hpos : 0 ≤ 4 * (v : ℚ) * ((v : ℚ) - 2) * (8 * t ^ 2 + 1) +
        (v : ℚ) * ((t - 1) * (64 * t + 52) + 54) := by
      refine add_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)) ?_
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith) (by linarith))
        (by norm_num))
    rw [show 3 * ((αQ + βQ) * KQ) = 3 * (αQ * KQ) + 3 * (βQ * KQ) by ring, ha3, hb3]
    change _ ≤ 3 * ((2 * KQ - 1) * KQ)
    rw [hKQ]
    linarith [hpos, show 3 * ((2 * (4 * t * (v : ℚ)) - 1) * (4 * t * (v : ℚ))) -
        ((v : ℚ) * (2 * (v : ℚ) * (16 * t ^ 2 - 1) + 16 * t ^ 2 + 2) +
          (v : ℚ) * ((2 * (v : ℚ) - 1) * (16 * t ^ 2 - 1) + 3)) =
      4 * (v : ℚ) * ((v : ℚ) - 2) * (8 * t ^ 2 + 1) +
        (v : ℚ) * ((t - 1) * (64 * t + 52) + 54) by ring]
  · have hpos : 0 ≤ 8 * t ^ 2 * (v : ℚ) * (2 * (v : ℚ) - 1) + 2 * (v : ℚ) * ((v : ℚ) - 2) :=
      add_nonneg (mul_nonneg (by positivity) (by linarith))
        (mul_nonneg (by positivity) (by linarith))
    rw [hNM, show 3 * ((βQ - KQ) * KQ) = 3 * (βQ * KQ) - 3 * KQ ^ 2 by ring, hb3]
    change _ ≤ 3 * (-2 * t * KQ)
    rw [hKQ]
    linarith [hpos, show 3 * (-2 * t * (4 * t * (v : ℚ))) -
        ((v : ℚ) * ((2 * (v : ℚ) - 1) * (16 * t ^ 2 - 1) + 3) -
          3 * (4 * t * (v : ℚ)) ^ 2) =
      8 * t ^ 2 * (v : ℚ) * (2 * (v : ℚ) - 1) + 2 * (v : ℚ) * ((v : ℚ) - 2) by ring]
  · have hpos : 0 ≤ (16 * t ^ 2 + 2) * (v : ℚ) * ((v : ℚ) - 1) + 24 * t ^ 2 * (v : ℚ) :=
      add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    rw [hNM, show 3 * ((KQ - αQ) * KQ) = 3 * KQ ^ 2 - 3 * (αQ * KQ) by ring, ha3]
    change 3 * (-2 * t * KQ) ≤ _
    rw [hKQ]
    linarith [hpos, show (3 * (4 * t * (v : ℚ)) ^ 2 -
          (v : ℚ) * (2 * (v : ℚ) * (16 * t ^ 2 - 1) + 16 * t ^ 2 + 2)) -
        3 * (-2 * t * (4 * t * (v : ℚ))) =
      (16 * t ^ 2 + 2) * (v : ℚ) * ((v : ℚ) - 1) + 24 * t ^ 2 * (v : ℚ) by ring]

end FirstPositivityFamily

/-! ### Part 2: Second infinite positivity family (`\eqref{4.26n=1}`, `\eqref{4.27}`,
`Theorem 5.8`) -/

section SecondPositivityFamily

/-- Base $n = 1$ bilateral polynomial positivity `\eqref{4.26n=1}` (`lines 786–790`): immediate
from `Theorem 1.2` (`\label{T1.1}`, `\eqref{1.3}`) for $2 \le v$, $\Delta < v$, and
$L \in \mathbb{N}$. -/
theorem hasNonnegCoeffs_positivity_4_26 (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v Δ : ℕ} (hv : 2 ≤ v) (hΔ : Δ < v) (L : ℕ) :
    (∑ᶠ j : ℤ,
      (-1 : R[X]) ^ j.natAbs *
        (Polynomial.X : R[X]) ^
          ((2 * (v : ℤ) + 1) * (v : ℤ) * j * j + (2 * (v : ℤ) + 1) * (Δ : ℤ) * j).natAbs *
        qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ))
          ((L : ℤ) - (Δ : ℤ) - 2 * (v : ℤ) * j)).HasNonnegCoeffs := by
  rw [← bressoudG_theorem1_1_eq_finsum (Polynomial.X : R[X]) hΔ L, ← polyBressoudG_def]
  exact hasNonnegCoeffs_theorem1_1_bressoudG R hv hΔ L

private lemma quad_427_nonneg {v n Δ : ℕ} (hΔ : Δ < v) (j : ℤ) :
    0 ≤ (2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * (v : ℤ) * j * j +
      (2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * (Δ : ℤ) * j := by
  have hp : 0 ≤ (2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * ((v : ℤ) * j * j + (Δ : ℤ) * j) :=
    mul_nonneg (by positivity) (quad_v_Δ_nonneg' hΔ.le j)
  linarith

/-- Iterated bilateral polynomial positivity `\eqref{4.27}` (`lines 791–797`): for $2 \le v$,
$1 \le n$, $\Delta < v$, and $L \in \mathbb{N}$,
$\sum_{j \in \mathbb{Z}} (-1)^{|j|}
  X^{|(2 v \frac{4^n - 1}{3} + 1) v j^2 + (2 v \frac{4^n - 1}{3} + 1) \Delta j|}
  \binom{2 L}{L - \Delta 2^{n - 1} - 2^n v j}_X$
has nonnegative coefficients over any ordered commutative ring `R`. -/
theorem hasNonnegCoeffs_positivity_4_27 (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v n Δ : ℕ} (hv : 2 ≤ v) (hn : 1 ≤ n) (hΔ : Δ < v) (L : ℕ) :
    (∑ᶠ j : ℤ,
      (-1 : R[X]) ^ j.natAbs *
        (Polynomial.X : R[X]) ^
          ((2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * (v : ℤ) * j * j +
            (2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * (Δ : ℤ) * j).natAbs *
        qBinomZ (Polynomial.X : R[X]) (2 * (L : ℤ))
          ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ) - (2 ^ n : ℤ) * (v : ℤ) * j)).HasNonnegCoeffs := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing L with
  | zero => simpa [fourPowSum_one] using hasNonnegCoeffs_positivity_4_26 R hv hΔ L
  | succ m ih =>
    set n₀ : ℕ := m + 1
    have h3S := three_mul_fourPowSum_int n₀
    let e₀ : ℤ → ℤ := fun j ↦
      (2 * (v : ℤ) * (fourPowSum n₀ : ℤ) + 1) * (v : ℤ) * j * j +
        (2 * (v : ℤ) * (fourPowSum n₀ : ℤ) + 1) * (Δ : ℤ) * j
    let e₁ : ℤ → ℤ := fun j ↦
      (2 * (v : ℤ) * (fourPowSum (n₀ + 1) : ℤ) + 1) * (v : ℤ) * j * j +
        (2 * (v : ℤ) * (fourPowSum (n₀ + 1) : ℤ) + 1) * (Δ : ℤ) * j
    have hstep := polyWTransform_affine_step R (K := 2 ^ n₀ * v) (d := Δ * 2 ^ m)
      (mul_pos (pow_pos (by decide) _) (by omega)) L (e₀ := e₀) (e₁ := e₁)
      (quad_427_nonneg hΔ) (quad_427_nonneg hΔ)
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

private lemma mul_alpha_beta_theorem4_6 {v n Δ : ℕ} (hv : 0 < v) (hΔ : Δ ≤ v) :
    (((v + Δ : ℕ) : ℚ) *
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          1 / ((2 ^ n * v : ℕ) : ℚ))) *
        ((2 ^ n * v : ℕ) : ℚ) =
      (((v + Δ) * (2 * v * fourPowSum n + 1) : ℕ) : ℚ) ∧
    (((v - Δ : ℕ) : ℚ) *
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          1 / ((2 ^ n * v : ℕ) : ℚ))) *
        ((2 ^ n * v : ℕ) : ℚ) =
      (((v - Δ) * (2 * v * fourPowSum n + 1) : ℕ) : ℚ) := by
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have hKne : ((2 ^ n * v : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (by positivity) hv.ne')
  have hz0 : (2 : ℚ) ^ (-(n : ℤ)) * (2 : ℚ) ^ (n : ℤ) = 1 := by
    rw [← zpow_add₀ h2ne, neg_add_cancel, zpow_zero]
  have hzn : (2 : ℚ) ^ (n : ℤ) = (2 : ℚ) ^ n := zpow_natCast 2 n
  have h3S := three_mul_fourPowSum_rat n
  rw [← hzn] at h3S
  have hcore :
      (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 + 1 / ((2 ^ n * v : ℕ) : ℚ)) *
          ((2 ^ n * v : ℕ) : ℚ) =
        2 * (v : ℚ) * (fourPowSum n : ℚ) + 1 := by
    rw [add_mul, one_div_mul_cancel hKne]; push_cast
    rw [show (2 : ℚ) ^ n * (v : ℚ) = (2 : ℚ) ^ (n : ℤ) * (v : ℚ) by rw [hzn]]
    linear_combination (2 * (v : ℚ) / 3) * h3S.symm - (2 * (v : ℚ) / 3) * hz0
  constructor
  · rw [mul_assoc, hcore]; push_cast; ring
  · rw [mul_assoc, hcore]; push_cast [Nat.cast_sub hΔ]; ring

/-- Identification of Bressoud's alternating $q$-binomial polynomial in `Theorem 5.8`
(`\label{T4.6}`, `\eqref{4.28}`, `lines 801–804`) with the bilateral `finsum` of `\eqref{4.27}` for
$\Delta < v$. -/
theorem bressoudG_theorem4_6_eq_finsum {A : Type*} [CommRing A] (q : A) {v Δ : ℕ} (n : ℕ)
    (hΔ : Δ < v) (L : ℕ) :
    bressoudG q ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ)) ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        (((v + Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
            1 / ((2 ^ n * v : ℕ) : ℚ)))
        (((v - Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
            1 / ((2 ^ n * v : ℕ) : ℚ)))
        (2 ^ n * v) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs *
          q ^ ((2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * (v : ℤ) * j * j +
              (2 * (v : ℤ) * (fourPowSum n : ℤ) + 1) * (Δ : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ))
            ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ) - (2 ^ n : ℤ) * (v : ℤ) * j) := by
  obtain ⟨ha, hb⟩ := mul_alpha_beta_theorem4_6 (n := n) (by omega) hΔ.le
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
    bressoudG_eq_finsum_of_mul q L (Δ * 2 ^ (n - 1)) (2 ^ n * v)
      (mul_pos (pow_pos (by decide) n) (by omega)) ha hb
      (fun j ↦ quad_427_nonneg hΔ j)
      (fun j ↦ by push_cast [Nat.cast_sub hΔ.le]; ring)

/-- `Theorem 5.8` (`\label{T4.6}`, `\eqref{4.28}`, `lines 798–807`): for $2 \le v$, $1 \le n$,
$\Delta < v$, and $L \in \mathbb{N}$, the Bressoud polynomial
$$G\Bigl(L - \Delta 2^{n - 1}, L + \Delta 2^{n - 1},
  (v + \Delta)\bigl(2 \frac{2^n - 2^{-n}}{3} + \frac{1}{2^n v}\bigr),
  (v - \Delta)\bigl(2 \frac{2^n - 2^{-n}}{3} + \frac{1}{2^n v}\bigr), 2^n v, X\Bigr)$$
has nonnegative coefficients in $R[X]$ over any ordered commutative ring `R`. -/
theorem theorem4_6_positivity (R : Type*) [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {v n Δ : ℕ} (hv : 2 ≤ v) (hn : 1 ≤ n) (hΔ : Δ < v) (L : ℕ) :
    (polyBressoudG R ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
        (((v + Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
            1 / ((2 ^ n * v : ℕ) : ℚ)))
        (((v - Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
            1 / ((2 ^ n * v : ℕ) : ℚ)))
        (2 ^ n * v)).HasNonnegCoeffs := by
  rw [polyBressoudG_def, bressoudG_theorem4_6_eq_finsum _ n hΔ L]
  exact hasNonnegCoeffs_positivity_4_27 R hv hn hΔ L

/-- Specialization `line 809`: at $n = 1$, the Bressoud polynomial in `Theorem 5.8`
(`\label{T4.6}`, `\eqref{4.28}`) reduces identically to `\eqref{1.4}`. -/
theorem theorem4_6_n_eq_one_eq_1_4 {A : Type*} [CommRing A] (q : A) (v Δ L : ℕ) :
    bressoudG q ((L : ℤ) - (Δ : ℤ) * (2 ^ (1 - 1) : ℤ))
        ((L : ℤ) + (Δ : ℤ) * (2 ^ (1 - 1) : ℤ))
        (((v + Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (1 : ℤ) - (2 : ℚ) ^ (-(1 : ℤ))) / 3 +
            1 / ((2 ^ 1 * v : ℕ) : ℚ)))
        (((v - Δ : ℕ) : ℚ) *
          (2 * ((2 : ℚ) ^ (1 : ℤ) - (2 : ℚ) ^ (-(1 : ℤ))) / 3 +
            1 / ((2 ^ 1 * v : ℕ) : ℚ)))
        (2 ^ 1 * v) =
      bressoudG q ((L : ℤ) - (Δ : ℤ)) ((L : ℤ) + (Δ : ℤ))
        (((v + Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ))))
        (((v - Δ : ℕ) : ℚ) * (1 + 1 / (2 * (v : ℚ)))) (2 * v) := by
  congr 1 <;> push_cast <;> norm_num

/-- Admissibility of `Theorem 5.8` (`\label{T4.6}`, `\eqref{4.28}`) in Bressoud's `Conjecture 1.1`
(`line 831`) for $2 \le v$, $1 \le n$, $\Delta < v$, and $\Delta \cdot 2^{n - 1} \le L$. -/
theorem isBressoudAdmissible_theorem4_6 {v n Δ L : ℕ} (hv : 2 ≤ v) (hn : 1 ≤ n) (hΔ : Δ < v)
    (hL : Δ * 2 ^ (n - 1) ≤ L) :
    IsBressoudAdmissible ((L : ℤ) - (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
      ((L : ℤ) + (Δ : ℤ) * (2 ^ (n - 1) : ℤ))
      (((v + Δ : ℕ) : ℚ) *
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          1 / ((2 ^ n * v : ℕ) : ℚ)))
      (((v - Δ : ℕ) : ℚ) *
        (2 * ((2 : ℚ) ^ (n : ℤ) - (2 : ℚ) ^ (-(n : ℤ))) / 3 +
          1 / ((2 ^ n * v : ℕ) : ℚ)))
      (2 ^ n * v) := by
  have h2n : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  have hK : 4 ≤ 2 ^ n * v := by nlinarith
  obtain ⟨ha, hb⟩ := mul_alpha_beta_theorem4_6 (n := n) (by omega) hΔ.le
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
  set cQ := 2 * ((2 : ℚ) ^ ((m + 1 : ℕ) : ℤ) - (2 : ℚ) ^ (-((m + 1 : ℕ) : ℤ))) / 3 + 1 / KQ
  set αQ := ((v + Δ : ℕ) : ℚ) * cQ
  set βQ := ((v - Δ : ℕ) : ℚ) * cQ
  have ha3 : 3 * (αQ * KQ) = ((v : ℚ) + (Δ : ℚ)) * (8 * t ^ 2 * (v : ℚ) - 2 * (v : ℚ) + 3) := by
    have ha' : αQ * KQ = (((v + Δ) * (2 * v * fourPowSum (m + 1) + 1) : ℕ) : ℚ) := ha
    push_cast at ha'
    linear_combination 3 * ha' + 2 * (v : ℚ) * ((v : ℚ) + (Δ : ℚ)) * h3S
  have hb3 : 3 * (βQ * KQ) = ((v : ℚ) - (Δ : ℚ)) * (8 * t ^ 2 * (v : ℚ) - 2 * (v : ℚ) + 3) := by
    have hb' : βQ * KQ = (((v - Δ) * (2 * v * fourPowSum (m + 1) + 1) : ℕ) : ℚ) := hb
    push_cast [Nat.cast_sub hΔ.le] at hb'
    linear_combination 3 * hb' + 2 * (v : ℚ) * ((v : ℚ) - (Δ : ℚ)) * h3S
  have hsum := admissible_sum_bounds_2pow_v hv ht1 hKQ
    (sum3 := 3 * ((αQ + βQ) * KQ))
    (by rw [show 3 * ((αQ + βQ) * KQ) = 3 * (αQ * KQ) + 3 * (βQ * KQ) by ring, ha3, hb3]; ring)
  have hNM : (((L : ℤ) - (Δ : ℤ) * (2 ^ (m + 1 - 1) : ℤ) : ℤ) : ℚ) -
      (((L : ℤ) + (Δ : ℤ) * (2 ^ (m + 1 - 1) : ℤ) : ℤ) : ℚ) = -2 * t * (Δ : ℚ) := by
    rw [Nat.add_sub_cancel]; dsimp [t]; push_cast; ring
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  refine isBressoudAdmissible_of_mul_three (by omega) (by omega) hN (by positivity) ha hb
    hsum.1 hsum.2 ?_ ?_
  · have hpos : 0 ≤ ((v : ℚ) - (Δ : ℚ)) * (4 * (t ^ 2 - 1) * (v : ℚ) + 6 * ((v : ℚ) - 2) + 9) :=
      mul_nonneg (by linarith) (by nlinarith)
    rw [hNM, show 3 * ((βQ - KQ) * KQ) = 3 * (βQ * KQ) - 3 * KQ ^ 2 by ring, hb3]
    change _ ≤ 3 * (-2 * t * (Δ : ℚ) * KQ)
    rw [hKQ]
    linarith [hpos, show 3 * (-2 * t * (Δ : ℚ) * (2 * t * (v : ℚ))) -
        (((v : ℚ) - (Δ : ℚ)) * (8 * t ^ 2 * (v : ℚ) - 2 * (v : ℚ) + 3) -
          3 * (2 * t * (v : ℚ)) ^ 2) =
      ((v : ℚ) - (Δ : ℚ)) * (4 * (t ^ 2 - 1) * (v : ℚ) + 6 * ((v : ℚ) - 2) + 9) by ring]
  · have hpos : 0 ≤ ((v : ℚ) + (Δ : ℚ)) * (4 * (t ^ 2 - 1) * (v : ℚ) + 6 * ((v : ℚ) - 2) + 9) :=
      mul_nonneg (by linarith) (by nlinarith)
    rw [hNM, show 3 * ((KQ - αQ) * KQ) = 3 * KQ ^ 2 - 3 * (αQ * KQ) by ring, ha3]
    change 3 * (-2 * t * (Δ : ℚ) * KQ) ≤ _
    rw [hKQ]
    linarith [hpos, show (3 * (2 * t * (v : ℚ)) ^ 2 -
          ((v : ℚ) + (Δ : ℚ)) * (8 * t ^ 2 * (v : ℚ) - 2 * (v : ℚ) + 3)) -
        3 * (-2 * t * (Δ : ℚ) * (2 * t * (v : ℚ))) =
      ((v : ℚ) + (Δ : ℚ)) * (4 * (t ^ 2 - 1) * (v : ℚ) + 6 * ((v : ℚ) - 2) + 9) by ring]

end SecondPositivityFamily

end Papers.arxiv_2111_13994
