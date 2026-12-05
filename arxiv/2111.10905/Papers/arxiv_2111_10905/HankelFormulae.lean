module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew N. W. Hone, "Casting light on shadow
   Somos sequences", arXiv:2111.10905, https://arxiv.org/abs/2111.10905, DOI:
   https://doi.org/10.1017/s0017089522000167. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.PronyMethod.Hankel
public import PaperLib.RingTheory.LaurentSeries.JacobiContinuedFraction
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2111_10905.Defs

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hankel Determinant Formulae for Dual Somos-4 and Shadow Sequences

Formalizes Section 4 of `main.tex` (`arXiv:2111.10905`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`): the universal Hankel
Somos-4 theorem over arbitrary commutative rings and dual numbers, the scaling symmetry remark,
and the bordered-Hankel representation of the discrete Toda variables and third shadow sequence.

## Main declarations

- `Papers.arxiv_2111_10905.hankelTodaV`, `Papers.arxiv_2111_10905.hankelTodaD`:
  canonical discrete Toda sequence `(vₙ, dₙ)` attached to `(α̂, β̂, γ̂, s₀, s₁)`.
- `Papers.arxiv_2111_10905.momentSeries_quadratic_eq`,
  `Papers.arxiv_2111_10905.momentSeries_jacobiQuarticSqrt`,
  `Papers.arxiv_2111_10905.momentSeries_eq_discreteTodaTail`:
  quadratic equation for the moment generating series and J-fraction identification.
- `Papers.arxiv_2111_10905.hankelDet_somos4_nat`,
  `Papers.arxiv_2111_10905.hankelDet_somos4_ge_one`,
  `Papers.arxiv_2111_10905.hankelDet_somos4Invariant`,
  `Papers.arxiv_2111_10905.hankelDet_dualNumber_isSomos4`:
  Hankel determinant solution of the Somos-4 and dual Somos-4 recurrences and conserved `J`.
- `Papers.arxiv_2111_10905.IsSomos4.scale_dualNumber`,
  `Papers.arxiv_2111_10905.momentSeq_unit_scale`,
  `Papers.arxiv_2111_10905.hankelDet_unit_scale`:
  dual-number scaling symmetries and moment rescaling invariance.
- `Papers.arxiv_2111_10905.hankelDet_ne_zero_of_toda`,
  `Papers.arxiv_2111_10905.toda_v_eq_borderedHankelDet_sub`,
  `Papers.arxiv_2111_10905.thirdShadow_eq_borderedHankelDet`:
  Hankel determinant nonvanishing, bordered-Hankel formula `eq (vform)` for `vₙ`, and
  bordered-Hankel formula `eq (cas)` for the third shadow sequence.

## Source correspondence

Formalizes Theorem `\label{hank}` (`main.tex:861-895`), the scaling-symmetry Remark
(`main.tex:897-906`), and the Proposition (`main.tex:1014-1057`) together with `eq (vform)`
and `eq (cas)` of `main.tex` (`arXiv:2111.10905`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_10905

noncomputable section

open PaperLib
open scoped PowerSeries

/-! ### Canonical Discrete Toda Sequence and Moment Generating Series -/

section MomentSeriesAndToda

mutual
/-- Canonical discrete Toda `v`-sequence associated with `(α̂, β̂, γ̂, s₀, s₁)`. -/
def hankelTodaV {K : Type*} [Field K] (αHat βHat γHat s₀ s₁ : K) : ℕ → K
  | 0 => -(γHat / βHat)
  | n + 1 => -hankelTodaV αHat βHat γHat s₀ s₁ n +
      hankelU βHat γHat s₀ s₁ / hankelTodaD αHat βHat γHat s₀ s₁ (n + 1)
termination_by n => 2 * n + 1
decreasing_by all_goals omega

/-- Canonical discrete Toda `d`-sequence associated with `(α̂, β̂, γ̂, s₀, s₁)`, with `d₀ = 1`
and `d₁ = s₀ β̂`. -/
def hankelTodaD {K : Type*} [Field K] (αHat βHat γHat s₀ s₁ : K) : ℕ → K
  | 0 => 1
  | 1 => s₀ * βHat
  | n + 2 => -hankelTodaD αHat βHat γHat s₀ s₁ (n + 1) -
      hankelTodaV αHat βHat γHat s₀ s₁ (n + 1) ^ 2 - hankelF αHat βHat s₀
termination_by n => 2 * n
decreasing_by all_goals omega
end

/-- Base value `v₀ = -(γ̂ / β̂)`. -/
@[simp, grind =] theorem hankelTodaV_zero {K : Type*} [Field K] (αHat βHat γHat s₀ s₁ : K) :
    hankelTodaV αHat βHat γHat s₀ s₁ 0 = -(γHat / βHat) := by rw [hankelTodaV]

/-- Step relation `v_{n+1} = -vₙ + U / d_{n+1}`. -/
@[simp, grind =] theorem hankelTodaV_succ {K : Type*} [Field K]
    (αHat βHat γHat s₀ s₁ : K) (n : ℕ) :
    hankelTodaV αHat βHat γHat s₀ s₁ (n + 1) =
      -hankelTodaV αHat βHat γHat s₀ s₁ n +
        hankelU βHat γHat s₀ s₁ / hankelTodaD αHat βHat γHat s₀ s₁ (n + 1) := by
  rw [hankelTodaV]

/-- Convention `d₀ = 1`. -/
@[simp, grind =] theorem hankelTodaD_zero {K : Type*} [Field K] (αHat βHat γHat s₀ s₁ : K) :
    hankelTodaD αHat βHat γHat s₀ s₁ 0 = 1 := by rw [hankelTodaD]

/-- Initial value `d₁ = s₀ β̂`. -/
@[simp, grind =] theorem hankelTodaD_one {K : Type*} [Field K] (αHat βHat γHat s₀ s₁ : K) :
    hankelTodaD αHat βHat γHat s₀ s₁ 1 = s₀ * βHat := by rw [hankelTodaD]

/-- Step relation `d_{n+2} = -d_{n+1} - v_{n+1}^2 - F`. -/
@[simp, grind =] theorem hankelTodaD_add_two {K : Type*} [Field K]
    (αHat βHat γHat s₀ s₁ : K) (n : ℕ) :
    hankelTodaD αHat βHat γHat s₀ s₁ (n + 2) =
      -hankelTodaD αHat βHat γHat s₀ s₁ (n + 1) -
        hankelTodaV αHat βHat γHat s₀ s₁ (n + 1) ^ 2 - hankelF αHat βHat s₀ := by
  rw [hankelTodaD]

private lemma coeff_sq_mk {R : Type*} [CommRing R] (s : ℕ → R) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.mk s ^ 2) =
      ∑ i : Fin (j + 1), s i.val * s (j - i.val) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]; simp

private lemma coeff_X_mul_sq_mk {R : Type*} [CommRing R] (s : ℕ → R) (j : ℕ) :
    PowerSeries.coeff j (PowerSeries.X * PowerSeries.mk s ^ 2) =
      ∑ i : Fin j, s i.val * s (j - 1 - i.val) := by
  cases j with | zero => simp | succ _ => rw [PowerSeries.coeff_succ_X_mul, coeff_sq_mk]; simp

/-- Quadratic formal power-series equation satisfied by `G = ∑_{j ≥ 0} s_j X^{j+1}` over any
commutative ring. -/
theorem momentSeries_quadratic_eq {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) :
    let G := PowerSeries.momentSeries (momentSeq αHat βHat γHat s₀ s₁)
    (PowerSeries.C βHat * PowerSeries.X + PowerSeries.C γHat * PowerSeries.X ^ 2) * G ^ 2 +
        (PowerSeries.C αHat * PowerSeries.X ^ 2 - 1) * G +
        (PowerSeries.C s₀ * PowerSeries.X + PowerSeries.C s₁ * PowerSeries.X ^ 2) = 0 := by
  dsimp only
  set s := momentSeq αHat βHat γHat s₀ s₁; set S : R⟦X⟧ := PowerSeries.mk s
  rw [PowerSeries.momentSeries_eq_X_mul s]; ext n; rw [map_zero]
  have h1 : (PowerSeries.C βHat * PowerSeries.X + PowerSeries.C γHat * PowerSeries.X ^ 2) *
      (PowerSeries.X * S) ^ 2 + (PowerSeries.C αHat * PowerSeries.X ^ 2 - 1) *
      (PowerSeries.X * S) +
      (PowerSeries.C s₀ * PowerSeries.X + PowerSeries.C s₁ * PowerSeries.X ^ 2) =
      PowerSeries.X ^ 3 * (PowerSeries.C βHat * S ^ 2 +
        PowerSeries.C γHat * (PowerSeries.X * S ^ 2) +
        PowerSeries.C αHat * S) - PowerSeries.X * S +
        (PowerSeries.C s₀ * PowerSeries.X + PowerSeries.C s₁ * PowerSeries.X ^ 2) := by ring
  rw [h1]
  rcases n with _ | _ | _ | j
  · simp
  · simp [PowerSeries.coeff_X_pow_mul', S, s]
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow, S, s]
  · rw [show j + 1 + 1 + 1 = j + 3 by rfl]
    simp only [map_sub, map_add, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul]
    have hsj := momentSeq_succ_succ αHat βHat γHat s₀ s₁ j
    rw [PowerSeries.coeff_X, PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega), coeff_sq_mk, coeff_X_mul_sq_mk,
      PowerSeries.coeff_mk j s, PowerSeries.coeff_mk (j + 2) s]
    dsimp only [s] at *
    rw [hsj]
    ring

/-- Identification of `(1 - α̂ X^2) - 2 (β̂ X + γ̂ X^2) G` with `jacobiQuarticSqrt U F J`. -/
theorem momentSeries_jacobiQuarticSqrt {K : Type*} [Field K] [NeZero (2 : K)]
    (αHat βHat γHat s₀ s₁ : K) :
    let G := PowerSeries.momentSeries (momentSeq αHat βHat γHat s₀ s₁)
    (1 - PowerSeries.C αHat * PowerSeries.X ^ 2) -
        2 * (PowerSeries.C βHat * PowerSeries.X + PowerSeries.C γHat * PowerSeries.X ^ 2) * G =
      PowerSeries.jacobiQuarticSqrt (hankelU βHat γHat s₀ s₁) (hankelF αHat βHat s₀)
        (hankelJ αHat βHat γHat s₀ s₁) := by
  dsimp only
  set G := PowerSeries.momentSeries (momentSeq αHat βHat γHat s₀ s₁)
  set A : K⟦X⟧ := PowerSeries.C αHat * PowerSeries.X ^ 2 - 1
  set B : K⟦X⟧ := PowerSeries.C βHat * PowerSeries.X + PowerSeries.C γHat * PowerSeries.X ^ 2
  set Q : K⟦X⟧ := PowerSeries.C s₀ * PowerSeries.X + PowerSeries.C s₁ * PowerSeries.X ^ 2
  set Y : K⟦X⟧ := (1 - PowerSeries.C αHat * PowerSeries.X ^ 2) - 2 * B * G
  refine PowerSeries.eq_jacobiQuarticSqrt_of_sq_eq (by simp [Y, B, G]) ?_
  have hquad : B * G ^ 2 + A * G + Q = 0 := momentSeries_quadratic_eq αHat βHat γHat s₀ s₁
  have hYsq : Y ^ 2 = A ^ 2 - 4 * B * Q + 4 * B * (B * G ^ 2 + A * G + Q) := by
    dsimp only [Y, A]; ring
  rw [hquad, mul_zero, add_zero] at hYsq
  rw [hYsq, PowerSeries.jacobiQuarticRadicand_def]
  dsimp only [A, B, Q]; rw [hankelU_def, hankelF_def, hankelJ_def]
  simp only [map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; ring

/-- The moment generating series `G` satisfies `G = C s₀ * discreteTodaTail U F J v d 0`
for any sequences `v, d` matching `v₀ = -(γ̂ / β̂)` and `d₁ = s₀ β̂`. -/
theorem momentSeries_eq_discreteTodaTail {K : Type*} [Field K] [NeZero (2 : K)]
    (αHat βHat γHat s₀ s₁ : K) (hs₀ : s₀ ≠ 0) (hβ : βHat ≠ 0) {v d : ℕ → K}
    (hv0 : v 0 = -(γHat / βHat)) (hd1 : d 1 = s₀ * βHat) :
    PowerSeries.momentSeries (momentSeq αHat βHat γHat s₀ s₁) =
      PowerSeries.C s₀ * PowerSeries.discreteTodaTail (hankelU βHat γHat s₀ s₁)
        (hankelF αHat βHat s₀) (hankelJ αHat βHat γHat s₀ s₁) v d 0 := by
  set G := PowerSeries.momentSeries (momentSeq αHat βHat γHat s₀ s₁)
  have hd1_ne : d 1 ≠ 0 := by rw [hd1]; exact mul_ne_zero hs₀ hβ
  have htail : PowerSeries.C s₀⁻¹ * G =
      PowerSeries.discreteTodaTail (hankelU βHat γHat s₀ s₁) (hankelF αHat βHat s₀)
        (hankelJ αHat βHat γHat s₀ s₁) v d 0 := by
    refine PowerSeries.eq_discreteTodaTail_of_mul_eq hd1_ne ?_
    rw [← momentSeries_jacobiQuarticSqrt αHat βHat γHat s₀ s₁, hd1, hv0, hankelF_def]
    have hc1 : (2 : K) * (s₀ * βHat) * s₀⁻¹ = 2 * βHat := by field_simp [hs₀]
    have hc2 : (2 : K) * βHat * -(γHat / βHat) = -(2 * γHat) := by field_simp [hβ]
    calc PowerSeries.C (2 * (s₀ * βHat)) * PowerSeries.X *
          (1 - PowerSeries.C (-(γHat / βHat)) * PowerSeries.X) * (PowerSeries.C s₀⁻¹ * G)
        = (PowerSeries.C (2 * (s₀ * βHat) * s₀⁻¹) * PowerSeries.X -
            PowerSeries.C (2 * (s₀ * βHat) * s₀⁻¹ * -(γHat / βHat)) * PowerSeries.X ^ 2) * G := by
          simp only [map_mul]; ring
      _ = (PowerSeries.C (2 * βHat) * PowerSeries.X -
            PowerSeries.C (-(2 * γHat)) * PowerSeries.X ^ 2) * G := by rw [hc1, hc2]
      _ = 1 + PowerSeries.C (-αHat - 2 * s₀ * βHat + 2 * (s₀ * βHat)) * PowerSeries.X ^ 2 -
            (1 - PowerSeries.C αHat * PowerSeries.X ^ 2 -
              2 * (PowerSeries.C βHat * PowerSeries.X + PowerSeries.C γHat * PowerSeries.X ^ 2) *
                G) := by simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]; ring
  rw [← htail, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hs₀, map_one, one_mul]

/-- Any sequence `(v, d)` satisfying `v₀ = -(γ̂ / β̂)`, `d₁ = s₀ β̂`, `d_{n+1} ≠ 0`, and the
discrete Toda step equations satisfies `PowerSeries.IsDiscreteToda U F J v d`. -/
theorem hankel_isDiscreteToda {K : Type*} [Field K] [NeZero (2 : K)]
    {αHat βHat γHat s₀ s₁ : K} (hβ : βHat ≠ 0) {v d : ℕ → K}
    (hv0 : v 0 = -(γHat / βHat)) (hd1 : d 1 = s₀ * βHat) (hdne : ∀ n, d (n + 1) ≠ 0)
    (hvrec : ∀ n, v (n + 1) = -v n + hankelU βHat γHat s₀ s₁ / d (n + 1))
    (hdrec : ∀ n, d (n + 2) = -d (n + 1) - v (n + 1) ^ 2 - hankelF αHat βHat s₀) :
    PowerSeries.IsDiscreteToda (hankelU βHat γHat s₀ s₁) (hankelF αHat βHat s₀)
      (hankelJ αHat βHat γHat s₀ s₁) v d := by
  rw [PowerSeries.isDiscreteToda_iff]
  refine ⟨hdne, hvrec, hdrec, ?_⟩
  rw [hd1, hv0, hankelU_def, hankelF_def, hankelJ_def]; field_simp [hβ, NeZero.ne (2 : K)]; ring

/-- The canonical sequence `(hankelTodaV, hankelTodaD)` satisfies `PowerSeries.IsDiscreteToda`
whenever `β̂ ≠ 0` and `∀ n, hankelTodaD ... (n + 1) ≠ 0`. -/
theorem hankelToda_isDiscreteToda {K : Type*} [Field K] [NeZero (2 : K)]
    {αHat βHat γHat s₀ s₁ : K} (hβ : βHat ≠ 0)
    (hdne : ∀ n, hankelTodaD αHat βHat γHat s₀ s₁ (n + 1) ≠ 0) :
    PowerSeries.IsDiscreteToda (hankelU βHat γHat s₀ s₁) (hankelF αHat βHat s₀)
      (hankelJ αHat βHat γHat s₀ s₁) (hankelTodaV αHat βHat γHat s₀ s₁)
      (hankelTodaD αHat βHat γHat s₀ s₁) :=
  hankel_isDiscreteToda hβ (hankelTodaV_zero αHat βHat γHat s₀ s₁)
    (hankelTodaD_one αHat βHat γHat s₀ s₁) hdne
    (hankelTodaV_succ αHat βHat γHat s₀ s₁) (hankelTodaD_add_two αHat βHat γHat s₀ s₁)

end MomentSeriesAndToda

/-! ### Universal Hankel Somos-4 Theorem (`Theorem \label{hank}`) -/

section HankelSomos4

private lemma discreteToda_qrtInvariant_cleared {K : Type*} [Field K] [NeZero (2 : K)]
    {U F J : K} {v d : ℕ → K} (htoda : PowerSeries.IsDiscreteToda U F J v d) (m : ℕ) :
    d (m + 1) * d (m + 2) * J =
      d (m + 1) ^ 2 * d (m + 2) ^ 2 + U ^ 2 * (d (m + 1) + d (m + 2)) +
        (U ^ 2 * F + J ^ 2 / 4) := by
  rw [PowerSeries.isDiscreteToda_iff] at htoda
  have hd1 := htoda.1 m; have hv1 := htoda.2.1 m; have hdd := htoda.2.2.1 m
  have hinv := PowerSeries.discreteToda_invariant (PowerSeries.isDiscreteToda_iff.mpr htoda) m
  have hU : U = d (m + 1) * (v (m + 1) + v m) := by
    field_simp [hd1] at hv1; linear_combination -hv1
  have hUv : U * v (m + 1) = -d (m + 1) * d (m + 2) + J / 2 := by
    rw [hU] at hinv ⊢; linear_combination -hinv + d (m + 1) * hdd
  have hsq : U ^ 2 * v (m + 1) ^ 2 = (-d (m + 1) * d (m + 2) + J / 2) ^ 2 := by
    calc U ^ 2 * v (m + 1) ^ 2 = (U * v (m + 1)) ^ 2 := by ring
      _ = (-d (m + 1) * d (m + 2) + J / 2) ^ 2 := by rw [hUv]
  have hvsq : v (m + 1) ^ 2 = -d (m + 1) - d (m + 2) - F := by linear_combination hdd
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  rw [hvsq] at hsq; field_simp [h2, h4] at hsq; field_simp [h4]; linear_combination hsq

private lemma discreteToda_isQRT_cleared {K : Type*} [Field K] [NeZero (2 : K)]
    {U F J : K} {v d : ℕ → K} (htoda : PowerSeries.IsDiscreteToda U F J v d) (m : ℕ) :
    d (m + 3) * d (m + 1) * d (m + 2) ^ 2 = U ^ 2 * d (m + 2) + (U ^ 2 * F + J ^ 2 / 4) := by
  have hinv := discreteToda_qrtInvariant_cleared htoda m
  rw [PowerSeries.isDiscreteToda_iff] at htoda
  have hd1 := htoda.1 m; have hd2 := htoda.1 (m + 1)
  have hv1 := htoda.2.1 m; have hv2 := htoda.2.1 (m + 1)
  have hdd1 := htoda.2.2.1 m; have hdd2 := htoda.2.2.1 (m + 1)
  have hdin := PowerSeries.discreteToda_invariant (PowerSeries.isDiscreteToda_iff.mpr htoda) m
  have hU : U = d (m + 1) * (v (m + 1) + v m) := by
    field_simp [hd1] at hv1; linear_combination -hv1
  have hUv : U * v (m + 1) = -d (m + 1) * d (m + 2) + J / 2 := by
    rw [hU] at hdin ⊢; linear_combination -hdin + d (m + 1) * hdd1
  have hv2' : d (m + 2) * v (m + 2) = -d (m + 2) * v (m + 1) + U := by
    field_simp [hd2] at hv2; linear_combination hv2
  have hsum : d (m + 2) ^ 2 * d (m + 3) =
      d (m + 2) ^ 2 * d (m + 1) + 2 * d (m + 2) * (U * v (m + 1)) - U ^ 2 := by
    have hsq : (d (m + 2) * v (m + 2)) ^ 2 = (-d (m + 2) * v (m + 1) + U) ^ 2 := by rw [hv2']
    linear_combination d (m + 2) ^ 2 * (hdd2 - hdd1) - hsq
  have h2J : 2 * (J / 2) = J := mul_div_cancel₀ J (NeZero.ne 2)
  have hmul : d (m + 3) * d (m + 1) * d (m + 2) ^ 2 = d (m + 1) ^ 2 * d (m + 2) ^ 2 +
      2 * d (m + 1) * d (m + 2) * (U * v (m + 1)) - U ^ 2 * d (m + 1) := by
    linear_combination d (m + 1) * hsum
  rw [hmul, hUv]; linear_combination hinv + d (m + 1) * d (m + 2) * h2J

private lemma map_momentSeq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (αHat βHat γHat s₀ s₁ : R) (n : ℕ) :
    f (momentSeq αHat βHat γHat s₀ s₁ n) =
      momentSeq (f αHat) (f βHat) (f γHat) (f s₀) (f s₁) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | j
    · simp
    · simp
    · rw [momentSeq_succ_succ, momentSeq_succ_succ]
      simp only [map_add, map_mul, map_sum]
      congr 1
      · congr 1
        · rw [ih j (by omega)]
        · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [ih i.val (by omega), ih (j - i.val) (by omega)]
      · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ih i.val (by omega), ih (j - 1 - i.val) (by omega)]

private lemma map_hankel_det {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (b : ℕ → R) : f (Matrix.hankel n n b).det = (Matrix.hankel n n (f ∘ b)).det := by
  have hmat : f.mapMatrix (Matrix.hankel n n b) = Matrix.hankel n n (f ∘ b) := by
    ext i j; simp [Matrix.hankel_apply]
  rw [RingHom.map_det, hmat]

private lemma map_hankelAlpha {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (βHat γHat s₀ s₁ : R) :
    f (hankelAlpha βHat γHat s₀ s₁) = hankelAlpha (f βHat) (f γHat) (f s₀) (f s₁) := by
  rw [hankelAlpha_def, hankelAlpha_def, hankelU_def, hankelU_def]
  simp only [map_sub, map_neg, map_mul, map_pow]

private lemma map_hankelBeta {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (αHat βHat γHat s₀ s₁ : R) :
    f (hankelBeta αHat βHat γHat s₀ s₁) =
      hankelBeta (f αHat) (f βHat) (f γHat) (f s₀) (f s₁) := by
  rw [hankelBeta_def, hankelBeta_def, hankelAlpha_def, hankelAlpha_def, hankelU_def, hankelU_def,
    hankelF_def, hankelF_def]
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]

private lemma map_hankelJ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (αHat βHat γHat s₀ s₁ : R) :
    f (hankelJ αHat βHat γHat s₀ s₁) = hankelJ (f αHat) (f βHat) (f γHat) (f s₀) (f s₁) := by
  rw [hankelJ_def, hankelJ_def]; simp only [map_add, map_mul, map_pow, map_ofNat]

private abbrev UnivPoly : Type := MvPolynomial (Fin 5) ℤ
private abbrev UnivFrac : Type := FractionRing UnivPoly
private def univEv : UnivPoly →+* ℤ := MvPolynomial.eval ![0, 1, 0, 1, 0]

private lemma univ_toda_nonvanishing :
    let αP : UnivPoly := MvPolynomial.X 0; let βP : UnivPoly := MvPolynomial.X 1
    let γP : UnivPoly := MvPolynomial.X 2; let s₀P : UnivPoly := MvPolynomial.X 3
    let s₁P : UnivPoly := MvPolynomial.X 4; let i := algebraMap UnivPoly UnivFrac
    ∀ n : ℕ, ∃ a b c e : UnivPoly,
      univEv a = 0 ∧ univEv b ≠ 0 ∧ univEv c = univEv e ∧ univEv e ≠ 0 ∧
        hankelTodaV (i αP) (i βP) (i γP) (i s₀P) (i s₁P) n = i a / i b ∧
        hankelTodaD (i αP) (i βP) (i γP) (i s₀P) (i s₁P) (n + 1) = i c / i e := by
  intro αP βP γP s₀P s₁P i n
  have hev0 : univEv αP = 0 := by simp [αP, univEv]
  have hev1 : univEv βP = 1 := by simp [βP, univEv]
  have hev2 : univEv γP = 0 := by simp [γP, univEv]
  have hev3 : univEv s₀P = 1 := by simp [s₀P, univEv]
  have hev4 : univEv s₁P = 0 := by simp [s₁P, univEv]
  have hevU : univEv (hankelU βP γP s₀P s₁P) = 0 := by
    rw [hankelU_def]; simp [hev1, hev2, hev3, hev4]
  have hevF : univEv (hankelF αP βP s₀P) = -2 := by
    rw [hankelF_def, map_sub, map_neg, map_mul, map_mul, map_ofNat, hev0, hev1, hev3]; norm_num
  have hUi : hankelU (i βP) (i γP) (i s₀P) (i s₁P) = i (hankelU βP γP s₀P s₁P) := by
    rw [hankelU_def, hankelU_def]; simp
  have hFi : hankelF (i αP) (i βP) (i s₀P) = i (hankelF αP βP s₀P) := by
    rw [hankelF_def, hankelF_def]; simp [map_ofNat]
  induction n with
  | zero =>
    refine ⟨-γP, βP, s₀P * βP, 1, by simp [hev2], by simp [hev1], by simp [hev3, hev1],
      by simp, by simp [neg_div], by simp⟩
  | succ m ih =>
    rcases ih with ⟨a, b, c, e, ha, hb, hce, he, hv, hd⟩
    have inj := IsFractionRing.injective UnivPoly UnivFrac
    have hne : ∀ p : UnivPoly, univEv p ≠ 0 → i p ≠ 0 := fun p hp h0 ↦
      hp (by rw [← map_zero i] at h0; rw [inj h0, map_zero])
    have hib := hne b hb; have hic := hne c (by rw [hce]; exact he); have hie := hne e he
    let a' : UnivPoly := -a * c + hankelU βP γP s₀P s₁P * e * b; let b' : UnivPoly := b * c
    have ha' : univEv a' = 0 := by simp [a', ha, hevU]
    have hb' : univEv b' ≠ 0 := by dsimp [b']; rw [map_mul, hce]; exact mul_ne_zero hb he
    have hv' : hankelTodaV (i αP) (i βP) (i γP) (i s₀P) (i s₁P) (m + 1) = i a' / i b' := by
      rw [hankelTodaV_succ, hv, hd, hUi]; dsimp [a', b']
      simp only [map_add, map_mul, map_neg]; field_simp [hib, hic, hie]
    let c' : UnivPoly := -c * b' ^ 2 - a' ^ 2 * e - hankelF αP βP s₀P * e * b' ^ 2
    let e' : UnivPoly := e * b' ^ 2
    have he' : univEv e' ≠ 0 := by
      dsimp [e']; rw [map_mul, map_pow]; exact mul_ne_zero he (pow_ne_zero 2 hb')
    have hce' : univEv c' = univEv e' := by
      dsimp [c', e']; simp only [map_sub, map_mul, map_neg, map_pow, ha', hevF, hce]; ring
    have hib' := hne b' hb'
    have hd' : hankelTodaD (i αP) (i βP) (i γP) (i s₀P) (i s₁P) (m + 2) = i c' / i e' := by
      rw [hankelTodaD_add_two, hd, hv', hFi]; dsimp [c', e']
      simp only [map_sub, map_mul, map_neg, map_pow]; field_simp [hie, hib']
    exact ⟨a', b', c', e', ha', hb', hce', he', hv', hd'⟩

private lemma univ_hankelDet_identities (n : ℕ) :
    let αP : UnivPoly := MvPolynomial.X 0; let βP : UnivPoly := MvPolynomial.X 1
    let γP : UnivPoly := MvPolynomial.X 2; let s₀P : UnivPoly := MvPolynomial.X 3
    let s₁P : UnivPoly := MvPolynomial.X 4
    let ΔP : ℕ → UnivPoly := fun k ↦ (Matrix.hankel k k (momentSeq αP βP γP s₀P s₁P)).det
    (ΔP (n + 4) * ΔP n = hankelAlpha βP γP s₀P s₁P * ΔP (n + 3) * ΔP (n + 1) +
        hankelBeta αP βP γP s₀P s₁P * ΔP (n + 2) ^ 2) ∧
      (ΔP n ^ 2 * ΔP (n + 3) ^ 2 +
          hankelAlpha βP γP s₀P s₁P * (ΔP (n + 1) ^ 3 * ΔP (n + 3) + ΔP n * ΔP (n + 2) ^ 3) +
          hankelBeta αP βP γP s₀P s₁P * ΔP (n + 1) ^ 2 * ΔP (n + 2) ^ 2 =
        hankelJ αP βP γP s₀P s₁P * ΔP n * ΔP (n + 1) * ΔP (n + 2) * ΔP (n + 3)) := by
  intro αP βP γP s₀P s₁P ΔP
  let i := algebraMap UnivPoly UnivFrac; have inj := IsFractionRing.injective UnivPoly UnivFrac
  have hne : ∀ p : UnivPoly, univEv p ≠ 0 → i p ≠ 0 := fun p hp h0 ↦
    hp (by rw [← map_zero i] at h0; rw [inj h0, map_zero])
  have h2K : (2 : UnivFrac) ≠ 0 := by rw [← map_ofNat i 2]; exact hne 2 (by simp [univEv])
  have : NeZero (2 : UnivFrac) := ⟨h2K⟩
  have hβK : i βP ≠ 0 := hne βP (by simp [βP, univEv])
  have hs₀K : i s₀P ≠ 0 := hne s₀P (by simp [s₀P, univEv])
  have hdne : ∀ m, hankelTodaD (i αP) (i βP) (i γP) (i s₀P) (i s₁P) (m + 1) ≠ 0 := fun m ↦ by
    rcases univ_toda_nonvanishing m with ⟨_, _, c, e, _, _, hce, he, _, hd⟩
    rw [hd]; exact div_ne_zero (hne c (by rw [hce]; exact he)) (hne e he)
  have htoda := hankelToda_isDiscreteToda hβK hdne
  set sK := momentSeq (i αP) (i βP) (i γP) (i s₀P) (i s₁P)
  have hs0' : sK 0 ≠ 0 := by simp [sK, hs₀K]
  have hsG : PowerSeries.momentSeries sK = PowerSeries.C (sK 0) * PowerSeries.discreteTodaTail
      (hankelU (i βP) (i γP) (i s₀P) (i s₁P)) (hankelF (i αP) (i βP) (i s₀P))
      (hankelJ (i αP) (i βP) (i γP) (i s₀P) (i s₁P))
      (hankelTodaV (i αP) (i βP) (i γP) (i s₀P) (i s₁P))
      (hankelTodaD (i αP) (i βP) (i γP) (i s₀P) (i s₁P)) 0 := by
    simpa [sK] using momentSeries_eq_discreteTodaTail (i αP) (i βP) (i γP) (i s₀P) (i s₁P)
      hs₀K hβK (hankelTodaV_zero (i αP) (i βP) (i γP) (i s₀P) (i s₁P))
      (hankelTodaD_one (i αP) (i βP) (i γP) (i s₀P) (i s₁P))
  have hΔ_eq (k : ℕ) : i (ΔP k) = (Matrix.hankel k k sK).det := by
    dsimp [ΔP]; rw [map_hankel_det]; congr 1; ext a b; simp [Matrix.hankel_apply, sK, map_momentSeq]
  have hΔ_ne (k : ℕ) : i (ΔP k) ≠ 0 := by
    rw [hΔ_eq]; exact PowerSeries.det_hankel_ne_zero_of_isDiscreteToda htoda hs0' hsG k
  have hd_ratio (k : ℕ) (hk : 2 ≤ k) :
      hankelTodaD (i αP) (i βP) (i γP) (i s₀P) (i s₁P) k =
        i (ΔP (k - 2)) * i (ΔP k) / i (ΔP (k - 1)) ^ 2 := by
    rw [hΔ_eq (k - 2), hΔ_eq k, hΔ_eq (k - 1)]
    exact PowerSeries.discreteToda_d_eq_det_hankel_ratio htoda hs0' hsG hk
  have hβ_eq : i (hankelBeta αP βP γP s₀P s₁P) =
      hankelU (i βP) (i γP) (i s₀P) (i s₁P) ^ 2 * hankelF (i αP) (i βP) (i s₀P) +
        hankelJ (i αP) (i βP) (i γP) (i s₀P) (i s₁P) ^ 2 / 4 := by
    rw [map_hankelBeta, hankelBeta_eq_div_four, hankelAlpha_def]
  have hα_eq : i (hankelAlpha βP γP s₀P s₁P) = hankelU (i βP) (i γP) (i s₀P) (i s₁P) ^ 2 := by
    rw [map_hankelAlpha, hankelAlpha_def]
  have hJ_eq := map_hankelJ i αP βP γP s₀P s₁P
  have hd2 := hd_ratio (n + 2) (by omega); have hd3 := hd_ratio (n + 3) (by omega)
  have hd4 := hd_ratio (n + 4) (by omega)
  simp only [show n + 2 - 2 = n by omega, show n + 2 - 1 = n + 1 by omega,
    show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega,
    show n + 4 - 2 = n + 2 by omega, show n + 4 - 1 = n + 3 by omega] at hd2 hd3 hd4
  have hqrt := discreteToda_isQRT_cleared htoda (n + 1)
  have hinv := discreteToda_qrtInvariant_cleared htoda (n + 1)
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    show n + 1 + 3 = n + 4 by omega, hd2, hd3, hd4, ← hβ_eq, ← hα_eq] at hqrt
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    hd2, hd3, ← hβ_eq, ← hα_eq, ← hJ_eq] at hinv
  have hΔ1 := hΔ_ne (n + 1); have hΔ2 := hΔ_ne (n + 2); have hΔ3 := hΔ_ne (n + 3)
  have hs4K : i (ΔP (n + 4)) * i (ΔP n) =
      i (hankelAlpha βP γP s₀P s₁P) * i (ΔP (n + 3)) * i (ΔP (n + 1)) +
        i (hankelBeta αP βP γP s₀P s₁P) * i (ΔP (n + 2)) ^ 2 := by
    field_simp [hΔ1, hΔ2, hΔ3] at hqrt; linear_combination hqrt
  have hinvK : i (ΔP n) ^ 2 * i (ΔP (n + 3)) ^ 2 +
      i (hankelAlpha βP γP s₀P s₁P) *
        (i (ΔP (n + 1)) ^ 3 * i (ΔP (n + 3)) + i (ΔP n) * i (ΔP (n + 2)) ^ 3) +
      i (hankelBeta αP βP γP s₀P s₁P) * i (ΔP (n + 1)) ^ 2 * i (ΔP (n + 2)) ^ 2 =
      i (hankelJ αP βP γP s₀P s₁P) * i (ΔP n) * i (ΔP (n + 1)) * i (ΔP (n + 2)) *
        i (ΔP (n + 3)) := by
    field_simp [hΔ1, hΔ2] at hinv; linear_combination -hinv
  refine ⟨inj ?_, inj ?_⟩ <;> simpa only [map_mul, map_add, map_pow]

private lemma ring_hankelDet_identities {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R)
    (n : ℕ) :
    let Δ : ℕ → R := fun k ↦ (Matrix.hankel k k (momentSeq αHat βHat γHat s₀ s₁)).det
    (Δ (n + 4) * Δ n = hankelAlpha βHat γHat s₀ s₁ * Δ (n + 3) * Δ (n + 1) +
        hankelBeta αHat βHat γHat s₀ s₁ * Δ (n + 2) ^ 2) ∧
      (Δ n ^ 2 * Δ (n + 3) ^ 2 +
          hankelAlpha βHat γHat s₀ s₁ * (Δ (n + 1) ^ 3 * Δ (n + 3) + Δ n * Δ (n + 2) ^ 3) +
          hankelBeta αHat βHat γHat s₀ s₁ * Δ (n + 1) ^ 2 * Δ (n + 2) ^ 2 =
        hankelJ αHat βHat γHat s₀ s₁ * Δ n * Δ (n + 1) * Δ (n + 2) * Δ (n + 3)) := by
  let φ : UnivPoly →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R) ![αHat, βHat, γHat, s₀, s₁]
  have hs_eq : φ ∘ momentSeq (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
      (MvPolynomial.X 3) (MvPolynomial.X 4) = momentSeq αHat βHat γHat s₀ s₁ := by
    ext k; rw [Function.comp_apply, map_momentSeq]; simp [φ]
  have h1 := congrArg φ (univ_hankelDet_identities n).1
  have h2 := congrArg φ (univ_hankelDet_identities n).2
  simp only [map_mul, map_add, map_pow, map_hankelAlpha, map_hankelBeta, map_hankelJ,
    map_hankel_det, hs_eq] at h1 h2
  simpa [φ] using And.intro h1 h2

/-- **Theorem `\label{hank}` (universal commutative-ring form)**: for any parameters
`α̂, β̂, γ̂, s₀, s₁` in a commutative ring `R`, the Hankel determinants `Δₙ` satisfy
`Δ_{n+4} Δₙ = α Δ_{n+3} Δ_{n+1} + β Δ_{n+2}^2` for all `n : ℕ`. -/
theorem hankelDet_somos4_nat {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R) (n : ℕ) :
    let Δ : ℕ → R := fun k ↦ (Matrix.hankel k k (momentSeq αHat βHat γHat s₀ s₁)).det
    Δ (n + 4) * Δ n =
      hankelAlpha βHat γHat s₀ s₁ * Δ (n + 3) * Δ (n + 1) +
        hankelBeta αHat βHat γHat s₀ s₁ * Δ (n + 2) ^ 2 :=
  (ring_hankelDet_identities αHat βHat γHat s₀ s₁ n).1

/-- Shifted `ℤ`-indexed version of `hankelDet_somos4_nat`: any `X : ℤ → R` satisfying
`X (m + 1) = Δ_m` for all `m : ℕ` satisfies the Somos-4 recurrence for all `n ≥ 1`. -/
theorem hankelDet_somos4_ge_one {R : Type*} [CommRing R] (αHat βHat γHat s₀ s₁ : R)
    {X : ℤ → R}
    (hX : ∀ m : ℕ, X (m + 1) = (Matrix.hankel m m (momentSeq αHat βHat γHat s₀ s₁)).det) :
    ∀ n : ℤ, 1 ≤ n →
      X (n + 4) * X n =
        hankelAlpha βHat γHat s₀ s₁ * X (n + 3) * X (n + 1) +
          hankelBeta αHat βHat γHat s₀ s₁ * X (n + 2) ^ 2 := by
  intro n hn
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  subst hm
  have h1 : ((m : ℤ) + 1 + 1) = (((m + 1 : ℕ) : ℤ) + 1) := by push_cast; omega
  have h2 : ((m : ℤ) + 1 + 2) = (((m + 2 : ℕ) : ℤ) + 1) := by push_cast; omega
  have h3 : ((m : ℤ) + 1 + 3) = (((m + 3 : ℕ) : ℤ) + 1) := by push_cast; omega
  have h4 : ((m : ℤ) + 1 + 4) = (((m + 4 : ℕ) : ℤ) + 1) := by push_cast; omega
  rw [h4, h3, h2, h1, hX (m + 4), hX (m + 3), hX (m + 2), hX (m + 1), hX m]
  exact hankelDet_somos4_nat αHat βHat γHat s₀ s₁ m

/-- Cleared-denominator Somos-4 conserved-quantity identity for `Δₙ` over any commutative ring. -/
theorem hankelDet_somos4Invariant_cleared {R : Type*} [CommRing R]
    (αHat βHat γHat s₀ s₁ : R) (n : ℕ) :
    let Δ : ℕ → R := fun k ↦ (Matrix.hankel k k (momentSeq αHat βHat γHat s₀ s₁)).det
    Δ n ^ 2 * Δ (n + 3) ^ 2 +
        hankelAlpha βHat γHat s₀ s₁ * (Δ (n + 1) ^ 3 * Δ (n + 3) + Δ n * Δ (n + 2) ^ 3) +
        hankelBeta αHat βHat γHat s₀ s₁ * Δ (n + 1) ^ 2 * Δ (n + 2) ^ 2 =
      hankelJ αHat βHat γHat s₀ s₁ * Δ n * Δ (n + 1) * Δ (n + 2) * Δ (n + 3) :=
  (ring_hankelDet_identities αHat βHat γHat s₀ s₁ n).2

/-- Over any field `K`, the Somos-4 invariant evaluated on four consecutive nonvanishing Hankel
determinants `Δₙ, Δ_{n+1}, Δ_{n+2}, Δ_{n+3}` equals `hankelJ α̂ β̂ γ̂ s₀ s₁`. -/
theorem hankelDet_somos4Invariant {K : Type*} [Field K] (αHat βHat γHat s₀ s₁ : K) (n : ℕ)
    (h0 : (Matrix.hankel n n (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0)
    (h1 : (Matrix.hankel (n + 1) (n + 1) (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0)
    (h2 : (Matrix.hankel (n + 2) (n + 2) (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0)
    (h3 : (Matrix.hankel (n + 3) (n + 3) (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0) :
    let Δ : ℕ → K := fun k ↦ (Matrix.hankel k k (momentSeq αHat βHat γHat s₀ s₁)).det
    (Δ n ^ 2 * Δ (n + 3) ^ 2 +
        hankelAlpha βHat γHat s₀ s₁ * (Δ (n + 1) ^ 3 * Δ (n + 3) + Δ n * Δ (n + 2) ^ 3) +
        hankelBeta αHat βHat γHat s₀ s₁ * Δ (n + 1) ^ 2 * Δ (n + 2) ^ 2) /
        (Δ n * Δ (n + 1) * Δ (n + 2) * Δ (n + 3)) =
      hankelJ αHat βHat γHat s₀ s₁ := by
  dsimp only; rw [div_eq_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3)]
  have hcl := hankelDet_somos4Invariant_cleared αHat βHat γHat s₀ s₁ n
  dsimp only at hcl; linear_combination hcl

/-- Identification with `somos4Invariant` over any field `K` at nonnegative indices `n : ℕ`. -/
theorem hankelDet_somos4Invariant_eq {K : Type*} [Field K] (αHat βHat γHat s₀ s₁ : K) (n : ℕ)
    (h0 : (Matrix.hankel n n (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0)
    (h1 : (Matrix.hankel (n + 1) (n + 1) (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0)
    (h2 : (Matrix.hankel (n + 2) (n + 2) (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0)
    (h3 : (Matrix.hankel (n + 3) (n + 3) (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0) :
    let X : ℤ → K := fun k ↦ (Matrix.hankel k.toNat k.toNat (momentSeq αHat βHat γHat s₀ s₁)).det
    somos4Invariant (hankelAlpha βHat γHat s₀ s₁) (hankelBeta αHat βHat γHat s₀ s₁) X n =
      hankelJ αHat βHat γHat s₀ s₁ := by
  dsimp only
  rw [somos4Invariant_def, show ((n : ℤ) + 1).toNat = n + 1 by omega,
    show ((n : ℤ) + 2).toNat = n + 2 by omega, show ((n : ℤ) + 3).toNat = n + 3 by omega,
    Int.toNat_natCast]
  exact hankelDet_somos4Invariant αHat βHat γHat s₀ s₁ n h0 h1 h2 h3

/-- **Theorem `\label{hank}` over `DualNumber ℂ`**: given units `α̂, β̂, γ̂, s₀ ∈ (DualNumber ℂ)ˣ`
and `s₁ ∈ DualNumber ℂ`, the shifted Hankel determinants `Xₙ = Δ_{n-1}` (`n ≥ 1`) satisfy
`X_{n+4} Xₙ = α X_{n+3} X_{n+1} + β X_{n+2}^2` for `n ≥ 1`, with `Δ₀ = 1`, `α = U^2`,
`β = α F + (1/4) J^2`, and conserved invariant `J`. -/
theorem hankelDet_dualNumber_isSomos4 (αHat βHat γHat s₀ : (DualNumber ℂ)ˣ)
    (s₁ : DualNumber ℂ) :
    let s := momentSeq (αHat : DualNumber ℂ) βHat γHat s₀ s₁
    let Δ : ℕ → DualNumber ℂ := fun n ↦ (Matrix.hankel n n s).det
    let X : ℤ → DualNumber ℂ := fun n ↦ if 1 ≤ n then Δ (n.toNat - 1) else 0
    let α := hankelAlpha (βHat : DualNumber ℂ) γHat s₀ s₁
    let β := hankelBeta (αHat : DualNumber ℂ) βHat γHat s₀ s₁
    let U := hankelU (βHat : DualNumber ℂ) γHat s₀ s₁
    let F := hankelF (αHat : DualNumber ℂ) βHat s₀
    let J := hankelJ (αHat : DualNumber ℂ) βHat γHat s₀ s₁
    Δ 0 = 1 ∧ (∀ m : ℕ, X (m + 1) = Δ m) ∧ (α = U ^ 2 ∧ β = α * F + ((1 / 4 : ℂ) • J ^ 2)) ∧
      (∀ n : ℤ, 1 ≤ n → X (n + 4) * X n = α * X (n + 3) * X (n + 1) + β * X (n + 2) ^ 2) ∧
      (∀ n : ℕ, Δ n ^ 2 * Δ (n + 3) ^ 2 +
          α * (Δ (n + 1) ^ 3 * Δ (n + 3) + Δ n * Δ (n + 2) ^ 3) +
          β * Δ (n + 1) ^ 2 * Δ (n + 2) ^ 2 =
        J * Δ n * Δ (n + 1) * Δ (n + 2) * Δ (n + 3)) := by
  intro s Δ X α β U F J
  have hX : ∀ m : ℕ, X (m + 1) = Δ m := fun m ↦ by
    dsimp only [X]
    rw [ite_eq_left_iff.mpr (by omega), show ((m : ℤ) + 1).toNat = m + 1 by omega,
      Nat.add_sub_cancel]
  have hβ_eq : β = α * F + ((1 / 4 : ℂ) • J ^ 2) := by
    dsimp only [β, α, F, J]; rw [hankelBeta_def, hankelAlpha_def, hankelJ_def]
    set x := (s₀ : DualNumber ℂ) * αHat * βHat + (s₀ : DualNumber ℂ) ^ 2 * βHat ^ 2 + s₁ * γHat
    have h4 : (2 * x) ^ 2 = (4 : ℂ) • (x ^ 2) := by rw [Algebra.smul_def, map_ofNat]; ring
    rw [h4, smul_smul]; norm_num
  refine ⟨by simp [Δ], hX, ⟨hankelAlpha_def _ _ _ _, hβ_eq⟩,
    hankelDet_somos4_ge_one _ _ _ _ _ hX,
    fun n ↦ hankelDet_somos4Invariant_cleared _ _ _ _ _ n⟩

/-- Dual-number `J`-invariant in quotient form when Hankel determinants `Δₘ` are units in
`DualNumber ℂ`. -/
theorem hankelDet_dualNumber_somos4Invariant_of_isUnit
    (αHat βHat γHat s₀ s₁ : DualNumber ℂ) (n : ℕ)
    (hunit : ∀ m : ℕ, IsUnit (Matrix.hankel m m (momentSeq αHat βHat γHat s₀ s₁)).det) :
    let Δ : ℕ → DualNumber ℂ := fun m ↦ (Matrix.hankel m m (momentSeq αHat βHat γHat s₀ s₁)).det
    let α := hankelAlpha βHat γHat s₀ s₁; let β := hankelBeta αHat βHat γHat s₀ s₁
    let J := hankelJ αHat βHat γHat s₀ s₁
    let uDen : (DualNumber ℂ)ˣ :=
      (hunit n).unit * (hunit (n + 1)).unit * (hunit (n + 2)).unit * (hunit (n + 3)).unit
    (Δ n ^ 2 * Δ (n + 3) ^ 2 + α * (Δ (n + 1) ^ 3 * Δ (n + 3) + Δ n * Δ (n + 2) ^ 3) +
        β * Δ (n + 1) ^ 2 * Δ (n + 2) ^ 2) *
      ((uDen⁻¹ : (DualNumber ℂ)ˣ) : DualNumber ℂ) = J := by
  intro Δ α β J uDen
  have hcl := hankelDet_somos4Invariant_cleared αHat βHat γHat s₀ s₁ n
  dsimp only [Δ, α, β, J] at hcl ⊢
  rw [hcl, show J * Δ n * Δ (n + 1) * Δ (n + 2) * Δ (n + 3) = J * (uDen : DualNumber ℂ) by
      dsimp only [uDen]; simp only [Units.val_mul, IsUnit.unit_spec]; ring,
    mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

end HankelSomos4

/-! ### Scaling Symmetries (`Remark`, `main.tex:897-906`) -/

section ScalingSymmetries

/-- Two-parameter scaling symmetry `Xₙ ↦ A Bⁿ Xₙ` preserves `IsSomos4 α β` over
`DualNumber ℂ`. -/
theorem IsSomos4.scale_dualNumber {α β : DualNumber ℂ} {X : ℤ → DualNumber ℂ}
    (hX : IsSomos4 α β X) (A B : (DualNumber ℂ)ˣ) :
    IsSomos4 α β
      (fun n ↦ (A : DualNumber ℂ) * ((B ^ n : (DualNumber ℂ)ˣ) : DualNumber ℂ) * X n) :=
  IsSomos4.scale hX (A : DualNumber ℂ) B

/-- One-parameter scaling symmetry `Xₙ ↦ A Xₙ` preserves `IsSomos4 α β` over `DualNumber ℂ`. -/
theorem IsSomos4.scale_dualNumber_left {α β : DualNumber ℂ} {X : ℤ → DualNumber ℂ}
    (hX : IsSomos4 α β X) (A : (DualNumber ℂ)ˣ) :
    IsSomos4 α β (fun n ↦ (A : DualNumber ℂ) * X n) := by
  simpa only [one_zpow, Units.val_one, mul_one] using hX.scale_dualNumber A 1

/-- Exponential scaling symmetry `Xₙ ↦ Bⁿ Xₙ` preserves `IsSomos4 α β` over `DualNumber ℂ`. -/
theorem IsSomos4.scale_dualNumber_right {α β : DualNumber ℂ} {X : ℤ → DualNumber ℂ}
    (hX : IsSomos4 α β X) (B : (DualNumber ℂ)ˣ) :
    IsSomos4 α β (fun n ↦ ((B ^ n : (DualNumber ℂ)ˣ) : DualNumber ℂ) * X n) := by
  simpa only [Units.val_one, one_mul] using hX.scale_dualNumber 1 B

/-- Overall rescaling of the moment sequence by a unit `B : Rˣ` via
`(α̂, β̂, γ̂, s₀, s₁) ↦ (α̂, B⁻¹ β̂, B⁻¹ γ̂, B s₀, B s₁)`. -/
theorem momentSeq_unit_scale {R : Type*} [CommRing R] (B : Rˣ) (αHat βHat γHat s₀ s₁ : R)
    (n : ℕ) :
    momentSeq αHat ((B⁻¹ : Rˣ) * βHat) ((B⁻¹ : Rˣ) * γHat) ((B : R) * s₀) ((B : R) * s₁) n =
      (B : R) * momentSeq αHat βHat γHat s₀ s₁ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | j
    · simp
    · simp
    · rw [momentSeq_succ_succ, momentSeq_succ_succ]
      have hB : (B⁻¹ : Rˣ).val * (B : R) = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hBB : (B⁻¹ : Rˣ).val * (B : R) ^ 2 = (B : R) := by linear_combination (B : R) * hB
      set S₁ := ∑ i : Fin (j + 1), momentSeq αHat βHat γHat s₀ s₁ i.val *
        momentSeq αHat βHat γHat s₀ s₁ (j - i.val)
      set S₂ := ∑ i : Fin j, momentSeq αHat βHat γHat s₀ s₁ i.val *
        momentSeq αHat βHat γHat s₀ s₁ (j - 1 - i.val)
      have h1 : ∑ i : Fin (j + 1),
          momentSeq αHat ((B⁻¹ : Rˣ) * βHat) ((B⁻¹ : Rˣ) * γHat) ((B : R) * s₀) ((B : R) * s₁)
            i.val *
          momentSeq αHat ((B⁻¹ : Rˣ) * βHat) ((B⁻¹ : Rˣ) * γHat) ((B : R) * s₀) ((B : R) * s₁)
            (j - i.val) = (B : R) ^ 2 * S₁ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ih i.val (by omega), ih (j - i.val) (by omega)]; ring
      have h2 : ∑ i : Fin j,
          momentSeq αHat ((B⁻¹ : Rˣ) * βHat) ((B⁻¹ : Rˣ) * γHat) ((B : R) * s₀) ((B : R) * s₁)
            i.val *
          momentSeq αHat ((B⁻¹ : Rˣ) * βHat) ((B⁻¹ : Rˣ) * γHat) ((B : R) * s₀) ((B : R) * s₁)
            (j - 1 - i.val) = (B : R) ^ 2 * S₂ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ih i.val (by omega), ih (j - 1 - i.val) (by omega)]; ring
      rw [ih j (by omega), h1, h2]
      linear_combination (βHat * S₁ + γHat * S₂) * hBB

/-- Rescaling the moment sequence by `B : Rˣ` multiplies `Δₙ` by `Bⁿ` while leaving `U, F, J`
(and hence `α, β`) invariant. -/
theorem hankelDet_unit_scale {R : Type*} [CommRing R] (B : Rˣ) (αHat βHat γHat s₀ s₁ : R)
    (n : ℕ) :
    (Matrix.hankel n n (momentSeq αHat ((B⁻¹ : Rˣ) * βHat) ((B⁻¹ : Rˣ) * γHat)
        ((B : R) * s₀) ((B : R) * s₁))).det =
      (B : R) ^ n * (Matrix.hankel n n (momentSeq αHat βHat γHat s₀ s₁)).det ∧
      hankelU ((B⁻¹ : Rˣ) * βHat) ((B⁻¹ : Rˣ) * γHat) ((B : R) * s₀) ((B : R) * s₁) =
        hankelU βHat γHat s₀ s₁ ∧
      hankelF αHat ((B⁻¹ : Rˣ) * βHat) ((B : R) * s₀) = hankelF αHat βHat s₀ ∧
      hankelJ αHat ((B⁻¹ : Rˣ) * βHat) ((B⁻¹ : Rˣ) * γHat) ((B : R) * s₀) ((B : R) * s₁) =
        hankelJ αHat βHat γHat s₀ s₁ := by
  have hB : (B : R) * (B⁻¹ : Rˣ).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hmat : Matrix.hankel n n (momentSeq αHat ((B⁻¹ : Rˣ) * βHat) ((B⁻¹ : Rˣ) * γHat)
        ((B : R) * s₀) ((B : R) * s₁)) =
      (B : R) • Matrix.hankel n n (momentSeq αHat βHat γHat s₀ s₁) := by
    ext i j; simp [Matrix.hankel_apply, momentSeq_unit_scale]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmat, Matrix.det_smul, Fintype.card_fin]
  · rw [hankelU_def, hankelU_def]; linear_combination -s₀ * γHat * hB - s₁ * βHat * hB
  · rw [hankelF_def, hankelF_def]; linear_combination -2 * s₀ * βHat * hB
  · rw [hankelJ_def, hankelJ_def]
    linear_combination 2 * (s₀ * αHat * βHat + s₁ * γHat) * hB +
      2 * (s₀ ^ 2 * βHat ^ 2) * ((B : R) * (B⁻¹ : Rˣ).val + 1) * hB

end ScalingSymmetries

/-! ### Bordered Hankel Formulae (`Proposition`, `main.tex:1014-1057`, `eq (vform)`, `eq (cas)`) -/

section BorderedHankel

/-- Nonvanishing of all Hankel determinants `(Matrix.hankel n n s).det` over any field `K`
with `NeZero (2 : K)` when `s₀ ≠ 0`, `β̂ ≠ 0`, and `d_{m+1} ≠ 0` for all `m`. -/
theorem hankelDet_ne_zero_of_toda {K : Type*} [Field K] [NeZero (2 : K)]
    {αHat βHat γHat s₀ s₁ : K} (hs₀ : s₀ ≠ 0) (hβ : βHat ≠ 0) {v d : ℕ → K}
    (hv0 : v 0 = -(γHat / βHat)) (hd1 : d 1 = s₀ * βHat) (hdne : ∀ m, d (m + 1) ≠ 0)
    (hvrec : ∀ m, v (m + 1) = -v m + hankelU βHat γHat s₀ s₁ / d (m + 1))
    (hdrec : ∀ m, d (m + 2) = -d (m + 1) - v (m + 1) ^ 2 - hankelF αHat βHat s₀)
    (n : ℕ) :
    (Matrix.hankel n n (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0 :=
  PowerSeries.det_hankel_ne_zero_of_isDiscreteToda
    (hankel_isDiscreteToda hβ hv0 hd1 hdne hvrec hdrec) (by simpa using hs₀)
    (by simpa using momentSeries_eq_discreteTodaTail αHat βHat γHat s₀ s₁ hs₀ hβ hv0 hd1) n

/-- **Equation `(vform)`**: for `n ≥ 1`, `vₙ = Δ_{n-1}^* / Δ_{n-1} - Δₙ^* / Δₙ`. -/
theorem toda_v_eq_borderedHankelDet_sub {K : Type*} [Field K] [NeZero (2 : K)]
    {αHat βHat γHat s₀ s₁ : K} (hs₀ : s₀ ≠ 0) (hβ : βHat ≠ 0) {v d : ℕ → K}
    (hv0 : v 0 = -(γHat / βHat)) (hd1 : d 1 = s₀ * βHat) (hdne : ∀ m, d (m + 1) ≠ 0)
    (hvrec : ∀ m, v (m + 1) = -v m + hankelU βHat γHat s₀ s₁ / d (m + 1))
    (hdrec : ∀ m, d (m + 2) = -d (m + 1) - v (m + 1) ^ 2 - hankelF αHat βHat s₀)
    {n : ℕ} (hn : 1 ≤ n) :
    let s := momentSeq αHat βHat γHat s₀ s₁
    v n = Matrix.borderedHankelDet (n - 1) s / (Matrix.hankel (n - 1) (n - 1) s).det -
      Matrix.borderedHankelDet n s / (Matrix.hankel n n s).det :=
  PowerSeries.discreteToda_v_eq_borderedHankelDet_sub
    (hankel_isDiscreteToda hβ hv0 hd1 hdne hvrec hdrec) (by simpa using hs₀)
    (by simpa using momentSeries_eq_discreteTodaTail αHat βHat γHat s₀ s₁ hs₀ hβ hv0 hd1) hn

/-- **Proposition (`main.tex:1039-1047`, `eq (cas)`)**: with `xₙ = Δ_{n-1}` for `n ≥ 1`,
`-xₙ ∑_{j=0}^{n-1} v_j = Δ_{n-1}^* - v₀ xₙ`. -/
theorem thirdShadow_eq_borderedHankelDet {K : Type*} [Field K] [NeZero (2 : K)]
    {αHat βHat γHat s₀ s₁ : K} (hs₀ : s₀ ≠ 0) (hβ : βHat ≠ 0) {v d : ℕ → K}
    (hv0 : v 0 = -(γHat / βHat)) (hd1 : d 1 = s₀ * βHat) (hdne : ∀ m, d (m + 1) ≠ 0)
    (hvrec : ∀ m, v (m + 1) = -v m + hankelU βHat γHat s₀ s₁ / d (m + 1))
    (hdrec : ∀ m, d (m + 2) = -d (m + 1) - v (m + 1) ^ 2 - hankelF αHat βHat s₀)
    {n : ℕ} (hn : 1 ≤ n) :
    let s := momentSeq αHat βHat γHat s₀ s₁;
    let x : ℕ → K := fun k ↦ (Matrix.hankel (k - 1) (k - 1) s).det;
    -(x n) * (∑ j ∈ Finset.range n, v j) = Matrix.borderedHankelDet (n - 1) s - v 0 * x n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  dsimp only; rw [Nat.add_sub_cancel]
  have hsG : PowerSeries.momentSeries (momentSeq αHat βHat γHat s₀ s₁) =
      PowerSeries.C (momentSeq αHat βHat γHat s₀ s₁ 0) * PowerSeries.discreteTodaTail
        (hankelU βHat γHat s₀ s₁) (hankelF αHat βHat s₀) (hankelJ αHat βHat γHat s₀ s₁) v d 0 := by
    simpa only [momentSeq_zero] using
      momentSeries_eq_discreteTodaTail αHat βHat γHat s₀ s₁ hs₀ hβ hv0 hd1
  have hsum := PowerSeries.det_hankel_mul_sum_eq_neg_borderedHankelDet hsG
    (PowerSeries.isJacobiFraction_discreteTodaTail
      (hankel_isDiscreteToda hβ hv0 hd1 hdne hvrec hdrec)) m
  rw [Finset.sum_range_succ']; linear_combination -hsum

/-- Nonvanishing of Hankel determinants specialized to `(hankelTodaV, hankelTodaD)`. -/
theorem hankelToda_det_hankel_ne_zero {K : Type*} [Field K] [NeZero (2 : K)]
    {αHat βHat γHat s₀ s₁ : K} (hs₀ : s₀ ≠ 0) (hβ : βHat ≠ 0)
    (hdne : ∀ m, hankelTodaD αHat βHat γHat s₀ s₁ (m + 1) ≠ 0) (n : ℕ) :
    (Matrix.hankel n n (momentSeq αHat βHat γHat s₀ s₁)).det ≠ 0 :=
  hankelDet_ne_zero_of_toda hs₀ hβ (hankelTodaV_zero αHat βHat γHat s₀ s₁)
    (hankelTodaD_one αHat βHat γHat s₀ s₁) hdne
    (hankelTodaV_succ αHat βHat γHat s₀ s₁) (hankelTodaD_add_two αHat βHat γHat s₀ s₁) n

/-- Equation `(vform)` specialized to `(hankelTodaV, hankelTodaD)`. -/
theorem hankelTodaV_eq_borderedHankelDet_sub {K : Type*} [Field K] [NeZero (2 : K)]
    {αHat βHat γHat s₀ s₁ : K} (hs₀ : s₀ ≠ 0) (hβ : βHat ≠ 0)
    (hdne : ∀ m, hankelTodaD αHat βHat γHat s₀ s₁ (m + 1) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    let s := momentSeq αHat βHat γHat s₀ s₁
    hankelTodaV αHat βHat γHat s₀ s₁ n =
      Matrix.borderedHankelDet (n - 1) s / (Matrix.hankel (n - 1) (n - 1) s).det -
        Matrix.borderedHankelDet n s / (Matrix.hankel n n s).det :=
  toda_v_eq_borderedHankelDet_sub hs₀ hβ (hankelTodaV_zero αHat βHat γHat s₀ s₁)
    (hankelTodaD_one αHat βHat γHat s₀ s₁) hdne
    (hankelTodaV_succ αHat βHat γHat s₀ s₁) (hankelTodaD_add_two αHat βHat γHat s₀ s₁) hn

/-- Third shadow bordered-Hankel formula (`Proposition`, `main.tex:1039-1047`) specialized to
`(hankelTodaV, hankelTodaD)`. -/
theorem hankelToda_thirdShadow_eq_borderedHankelDet {K : Type*} [Field K] [NeZero (2 : K)]
    {αHat βHat γHat s₀ s₁ : K} (hs₀ : s₀ ≠ 0) (hβ : βHat ≠ 0)
    (hdne : ∀ m, hankelTodaD αHat βHat γHat s₀ s₁ (m + 1) ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    let s := momentSeq αHat βHat γHat s₀ s₁;
    let x : ℕ → K := fun k ↦ (Matrix.hankel (k - 1) (k - 1) s).det;
    -(x n) * (∑ j ∈ Finset.range n, hankelTodaV αHat βHat γHat s₀ s₁ j) =
      Matrix.borderedHankelDet (n - 1) s - hankelTodaV αHat βHat γHat s₀ s₁ 0 * x n :=
  thirdShadow_eq_borderedHankelDet hs₀ hβ (hankelTodaV_zero αHat βHat γHat s₀ s₁)
    (hankelTodaD_one αHat βHat γHat s₀ s₁) hdne
    (hankelTodaV_succ αHat βHat γHat s₀ s₁) (hankelTodaD_add_two αHat βHat γHat s₀ s₁) hn

/-- Non-vacuity witness over `ℚ` matching `(α̂, β̂, γ̂, s₀, s₁) = (1, 1, 1, 1, 0)`. -/
theorem hankelFormulae_witness :
    let s := momentSeq (1 : ℚ) 1 1 1 0;
    let Δ : ℕ → ℚ := fun k ↦ (Matrix.hankel k k s).det;
    let v := hankelTodaV (1 : ℚ) 1 1 1 0;
    Δ 0 = 1 ∧ Δ 1 = 1 ∧ Δ 2 = 2 ∧ Δ 3 = 3 ∧
      Δ 4 * Δ 0 = hankelAlpha (1 : ℚ) 1 1 0 * Δ 3 * Δ 1 +
        hankelBeta (1 : ℚ) 1 1 1 0 * Δ 2 ^ 2 ∧
      (Δ 0 ^ 2 * Δ 3 ^ 2 + hankelAlpha (1 : ℚ) 1 1 0 * (Δ 1 ^ 3 * Δ 3 + Δ 0 * Δ 2 ^ 3) +
        hankelBeta (1 : ℚ) 1 1 1 0 * Δ 1 ^ 2 * Δ 2 ^ 2) /
          (Δ 0 * Δ 1 * Δ 2 * Δ 3) = hankelJ (1 : ℚ) 1 1 1 0 ∧
      v 0 = -1 ∧ v 1 = 0 ∧ Matrix.borderedHankelDet 1 s = 0 ∧
      Matrix.borderedHankelDet 2 s = 1 ∧
      -(Δ 2) * (∑ j ∈ Finset.range 3, v j) = Matrix.borderedHankelDet 2 s - v 0 * Δ 2 := by
  intro s Δ v
  have hs0 : s 0 = 1 := by simp [s]
  have hs1 : s 1 = 0 := by simp [s]
  have hs2 : s 2 = 2 := by
    rw [show s 2 = momentSeq (1 : ℚ) 1 1 1 0 2 from rfl, momentSeq_succ_succ]; norm_num [s]
  have hs3 : s 3 = 1 := by
    rw [show s 3 = momentSeq (1 : ℚ) 1 1 1 0 3 from rfl, momentSeq_succ_succ, Fin.sum_univ_two,
      Fin.sum_univ_one]; norm_num [s, hs2]
  have hΔ0 : Δ 0 = 1 := by simp [Δ]
  have hΔ1 : Δ 1 = 1 := by simp [Δ, Matrix.det_unique, Matrix.hankel_apply, hs0]
  have hΔ2 : Δ 2 = 2 := by
    dsimp [Δ]; rw [Matrix.det_fin_two]; simp [Matrix.hankel_apply, hs0, hs1, hs2]
  have hΔ3 : Δ 3 = 3 := by
    have hs4 : s 4 = 6 := by
      rw [show s 4 = momentSeq (1 : ℚ) 1 1 1 0 4 from rfl, momentSeq_succ_succ, Fin.sum_univ_three,
        Fin.sum_univ_two]; norm_num [s, hs2, hs3]
    dsimp [Δ]; rw [Matrix.det_fin_three]; simp [Matrix.hankel_apply, hs0, hs1, hs2, hs3, hs4]
    norm_num
  have hJ := hankelDet_somos4Invariant (1 : ℚ) 1 1 1 0 0
    (by change Δ 0 ≠ 0; rw [hΔ0]; norm_num) (by change Δ 1 ≠ 0; rw [hΔ1]; norm_num)
    (by change Δ 2 ≠ 0; rw [hΔ2]; norm_num) (by change Δ 3 ≠ 0; rw [hΔ3]; norm_num)
  have hv0 : v 0 = -1 := by simp [v]
  have hv1 : v 1 = 0 := by
    simp only [v, hankelTodaV_succ, hankelTodaV_zero]
    rw [show (0 + 1 : ℕ) = 1 from rfl, hankelTodaD_one, hankelU_def]; norm_num
  have hv2 : v 2 = -1 / 2 := by
    rw [show v 2 = hankelTodaV (1 : ℚ) 1 1 1 0 2 from rfl, hankelTodaV_succ,
      show hankelTodaV (1 : ℚ) 1 1 1 0 1 = 0 from hv1, hankelTodaD_add_two,
      show hankelTodaV (1 : ℚ) 1 1 1 0 1 = 0 from hv1, hankelTodaD_one, hankelU_def, hankelF_def]
    norm_num
  have hb1 : Matrix.borderedHankelDet 1 s = 0 := by rw [Matrix.borderedHankelDet_one, hs1]
  have hb2 : Matrix.borderedHankelDet 2 s = 1 := by
    rw [Matrix.borderedHankelDet_two, hs0, hs1, hs2, hs3]; norm_num
  refine ⟨hΔ0, hΔ1, hΔ2, hΔ3, hankelDet_somos4_nat 1 1 1 1 0 0, hJ, hv0, hv1, hb1, hb2, ?_⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    show v 0 = -1 from hv0, show v 1 = 0 from hv1, show v 2 = -1 / 2 from hv2, hΔ2, hb2]
  norm_num

end BorderedHankel

end

end Papers.arxiv_2111_10905
