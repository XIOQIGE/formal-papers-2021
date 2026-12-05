module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monica Celis, Paulo Almeida, "Binary
   quadratic forms and the factorization method of Gauss", arXiv:2103.17036 (v1),
   https://arxiv.org/abs/2103.17036. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17036.Defs
public import Papers.arxiv_2103_17036.Equivalence
public import Papers.arxiv_2103_17036.CompositionMinors
public import Papers.arxiv_2103_17036.CompositionContent
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# General Composition of Binary Quadratic Forms (`arXiv:2103.17036v1`, Section 1.6)

This module formalizes the general `(eI)`/`(eII)` composition construction and existence theorem
from Section 1.6 of Celis and Almeida on Gauss composition of integral binary quadratic forms:
the skew-symmetric linear map (`compSkewVec`, `compSkewVec_def`), `(eI)`/`(eII)` minor
relations (`comp_eI_eII_minors`), rational multiplier existence (`exists_comp_multipliers`),
Plücker integrality (`comp_integrality_of_minors`), the general `(eI)`/`(eII)` composition
theorems (`comp_eI_eII_rat`, `comp_eI_eII_identity`), and general composition existence
(`exists_isCompositeOf_of_same_sign_rat_sq`). The minors `compP..compU`, Conclusions 1–3,
Conclusion 4, and degenerate `D = 0` counterexamples are imported from `CompositionMinors` and
`CompositionContent`; restricted direct composition, CRT shortcut, and prime-power composition
reside in `DirectComposition.lean`.

## Source correspondence & notes

* `main.tex` (`arXiv:2103.17036v1`), lines 926–960.
* Notes: line 929 omits `c₂ n₁` in its list of integral quantities. Equations `(eI)`/`(eII)`
  (`935, 947, 950, 956`) contain subscript/index typos (`c₂ n` for `c₂ n₁`, `ℬ₁ a₁ n₂` for
  `ℬ₂ a₁ n₂`, `c₂ n₂` for `c₂ n₁`, `ℬ₄(b₁n₂+b₂n₁)` for `ℬ₁(b₁n₂+b₂n₁)`, and `A n₂ n₂` for
  `A n₁ n₂`).
-/

public section

namespace Papers.arxiv_2103_17036

open TauCeti TauCeti.BinaryQuadraticForm

/-! ### General `(eI)`/`(eII)` composition construction (`main.tex:928-960`) -/

/-- Skew-symmetric linear map underlying equations `(eI)` and `(eII)` (`main.tex:932-953`). -/
def compSkewVec {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ n₁ n₂ v₁ v₂ v₃ v₄ : R) :
    R × R × R × R :=
  (v₂ * a₁ * n₂ + v₃ * a₂ * n₁ + v₄ * (b₁ * n₂ + b₂ * n₁),
   -v₁ * a₁ * n₂ + v₄ * c₂ * n₁ - v₃ * (b₁ * n₂ - b₂ * n₁),
   v₄ * c₁ * n₂ - v₁ * a₂ * n₁ + v₂ * (b₁ * n₂ - b₂ * n₁),
   -v₃ * c₁ * n₂ - v₂ * c₂ * n₁ - v₁ * (b₁ * n₂ + b₂ * n₁))

/-- Definitional formula for `compSkewVec`. -/
theorem compSkewVec_def {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ n₁ n₂ v₁ v₂ v₃ v₄ : R) :
    compSkewVec a₁ b₁ c₁ a₂ b₂ c₂ n₁ n₂ v₁ v₂ v₃ v₄ =
      (v₂ * a₁ * n₂ + v₃ * a₂ * n₁ + v₄ * (b₁ * n₂ + b₂ * n₁),
       -v₁ * a₁ * n₂ + v₄ * c₂ * n₁ - v₃ * (b₁ * n₂ - b₂ * n₁),
       v₄ * c₁ * n₂ - v₁ * a₂ * n₁ + v₂ * (b₁ * n₂ - b₂ * n₁),
       -v₃ * c₁ * n₂ - v₂ * c₂ * n₁ - v₁ * (b₁ * n₂ + b₂ * n₁)) := by rfl

private theorem comp_universal_eval {R : Type*} [CommRing R]
    (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ x₁ y₁ x₂ y₂ : R) :
    let X := p₁ * x₁ * x₂ + p₂ * x₁ * y₂ + p₃ * y₁ * x₂ + p₄ * y₁ * y₂
    let Y := q₁ * x₁ * x₂ + q₂ * x₁ * y₂ + q₃ * y₁ * x₂ + q₄ * y₁ * y₂
    (q₂ * q₃ - q₁ * q₄) * X ^ 2 + (p₁ * q₄ + q₁ * p₄ - p₂ * q₃ - q₂ * p₃) * X * Y +
        (p₂ * p₃ - p₁ * p₄) * Y ^ 2 =
      ((p₁ * q₂ - q₁ * p₂) * x₁ ^ 2 +
          ((p₁ * q₄ - q₁ * p₄) - (p₂ * q₃ - q₂ * p₃)) * x₁ * y₁ + (p₃ * q₄ - q₃ * p₄) * y₁ ^ 2) *
        ((p₁ * q₃ - q₁ * p₃) * x₂ ^ 2 +
          ((p₁ * q₄ - q₁ * p₄) + (p₂ * q₃ - q₂ * p₃)) * x₂ * y₂ +
          (p₂ * q₄ - q₂ * p₄) * y₂ ^ 2) := by dsimp only; ring

private theorem comp_universal_det {R : Type*} [CommRing R] (p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : R) :
    (p₁ * q₄ + q₁ * p₄ - p₂ * q₃ - q₂ * p₃) ^ 2 -
        4 * (q₂ * q₃ - q₁ * q₄) * (p₂ * p₃ - p₁ * p₄) =
      ((p₁ * q₄ - q₁ * p₄) - (p₂ * q₃ - q₂ * p₃)) ^ 2 -
        4 * (p₁ * q₂ - q₁ * p₂) * (p₃ * q₄ - q₃ * p₄) := by ring

/-- Minor relations induced by `(eI)` and `(eII)` over any commutative ring `R`. -/
theorem comp_eI_eII_minors {R : Type*} [CommRing R]
    {a₁ b₁ c₁ a₂ b₂ c₂ n₁ n₂ D 𝒬₁ 𝒬₂ 𝒬₃ 𝒬₄ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : R}
    (hd₁ : b₁ ^ 2 - a₁ * c₁ = D * n₁ ^ 2) (hd₂ : b₂ ^ 2 - a₂ * c₂ = D * n₂ ^ 2) :
    let (mq₁, mq₂, mq₃, mq₄) := compSkewVec a₁ b₁ c₁ a₂ b₂ c₂ n₁ n₂ 𝒬₁ 𝒬₂ 𝒬₃ 𝒬₄
    let (p₁, p₂, p₃, p₄) := compSkewVec a₁ b₁ c₁ a₂ b₂ c₂ n₁ n₂ ℬ₁ ℬ₂ ℬ₃ ℬ₄
    let μ := ℬ₁ * mq₁ + ℬ₂ * mq₂ + ℬ₃ * mq₃ + ℬ₄ * mq₄
    p₁ * mq₂ - mq₁ * p₂ = μ * a₁ * n₂ ∧ p₁ * mq₃ - mq₁ * p₃ = μ * a₂ * n₁ ∧
      (p₁ * mq₄ - mq₁ * p₄) - (p₂ * mq₃ - mq₂ * p₃) = 2 * μ * b₁ * n₂ ∧
      (p₁ * mq₄ - mq₁ * p₄) + (p₂ * mq₃ - mq₂ * p₃) = 2 * μ * b₂ * n₁ ∧
      p₂ * mq₄ - mq₂ * p₄ = μ * c₂ * n₁ ∧ p₃ * mq₄ - mq₃ * p₄ = μ * c₁ * n₂ := by
  simp only [compSkewVec_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination (ℬ₃ * 𝒬₄ - ℬ₄ * 𝒬₃) * (n₂ ^ 2 * hd₁ - n₁ ^ 2 * hd₂)
  · linear_combination -(ℬ₂ * 𝒬₄ - ℬ₄ * 𝒬₂) * (n₂ ^ 2 * hd₁ - n₁ ^ 2 * hd₂)
  · linear_combination -(ℬ₁ * 𝒬₄ - ℬ₂ * 𝒬₃ + ℬ₃ * 𝒬₂ - ℬ₄ * 𝒬₁) * (n₂ ^ 2 * hd₁ - n₁ ^ 2 * hd₂)
  · linear_combination (ℬ₁ * 𝒬₄ + ℬ₂ * 𝒬₃ - ℬ₃ * 𝒬₂ - ℬ₄ * 𝒬₁) * (n₂ ^ 2 * hd₁ - n₁ ^ 2 * hd₂)
  · linear_combination -(ℬ₁ * 𝒬₃ - ℬ₃ * 𝒬₁) * (n₂ ^ 2 * hd₁ - n₁ ^ 2 * hd₂)
  · linear_combination (ℬ₁ * 𝒬₂ - ℬ₂ * 𝒬₁) * (n₂ ^ 2 * hd₁ - n₁ ^ 2 * hd₂)

private theorem nat_isSquare_of_mul_coprime_rat_sq {k₁ k₂ : ℕ} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0)
    (hcop : k₁.Coprime k₂) {q : ℚ} (hq : ((k₁ * k₂ : ℕ) : ℚ) = q ^ 2) :
    ∃ u₁ u₂ : ℕ, 0 < u₁ ∧ 0 < u₂ ∧ u₁ ^ 2 = k₁ ∧ u₂ ^ 2 = k₂ ∧ u₁.Coprime u₂ := by
  have hz : ((k₁ * k₂ : ℕ) : ℤ) * (q.den : ℤ) ^ 2 = q.num ^ 2 := by
    exact_mod_cast (by rw [hq, ← mul_pow, Rat.mul_den_eq_num] :
      ((k₁ * k₂ : ℕ) : ℚ) * (q.den : ℚ) ^ 2 = (q.num : ℚ) ^ 2)
  have hnat : k₁ * k₂ * q.den ^ 2 = q.num.natAbs ^ 2 := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hz
  have hqden1 : q.den = 1 := Nat.pow_eq_one.mp
    ((q.reduced.symm.pow 2 2).eq_one_of_dvd ⟨k₁ * k₂, by rw [← hnat, mul_comm]⟩) |>.resolve_right
    (by omega)
  have hsq : k₁ * k₂ = q.num.natAbs ^ 2 := by simpa [hqden1] using hnat
  have hfac_eq : ∀ p : ℕ, k₁.factorization p + k₂.factorization p =
      2 * q.num.natAbs.factorization p := fun p ↦ by
    have h1 := congrArg (fun f : ℕ →₀ ℕ ↦ f p) (Nat.factorization_mul hk₁ hk₂)
    rw [Finsupp.add_apply] at h1
    have h2 : (k₁ * k₂).factorization p = 2 * q.num.natAbs.factorization p := by
      rw [hsq, Nat.factorization_pow]; rfl
    linarith [h1, h2]
  have sq_of_cop : ∀ {a b : ℕ}, a.Coprime b →
      (∀ p, a.factorization p + b.factorization p = 2 * q.num.natAbs.factorization p) →
      IsSquare a := fun {a b} hab hf ↦ Nat.isSquare_iff_even_factorization.mpr fun p hp ↦ by
    by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := fun hb ↦ hp.ne_one (Nat.dvd_one.mp (hab ▸ Nat.dvd_gcd hpa hb))
      have hfp := hf p; rw [Nat.factorization_eq_zero_of_not_dvd hpb, add_zero] at hfp
      exact ⟨q.num.natAbs.factorization p, by omega⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; exact ⟨0, rfl⟩
  obtain ⟨u₁, hu₁⟩ := sq_of_cop hcop hfac_eq
  obtain ⟨u₂, hu₂⟩ := sq_of_cop hcop.symm fun p ↦ by rw [add_comm]; exact hfac_eq p
  have hu1_sq : u₁ ^ 2 = k₁ := by rw [pow_two, ← hu₁]
  have hu2_sq : u₂ ^ 2 = k₂ := by rw [pow_two, ← hu₂]
  refine ⟨u₁, u₂, Nat.pos_of_ne_zero fun h0 ↦ hk₁ (by simp [← hu1_sq, h0]),
    Nat.pos_of_ne_zero fun h0 ↦ hk₂ (by simp [← hu2_sq, h0]), hu1_sq, hu2_sq,
    Nat.coprime_of_dvd fun p hp hd1' hd2' ↦ hp.ne_one (Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd
      (dvd_trans hd1' (by rw [← hu1_sq, pow_two]; exact dvd_mul_right u₁ u₁))
      (dvd_trans hd2' (by rw [← hu2_sq, pow_two]; exact dvd_mul_right u₂ u₂))))⟩

/-- Existence of rational multipliers `n₁, n₂ : ℚ` and integral `(eI)`/`(eII)` coefficients
(`main.tex:926-929`): for Gauss forms `f₁, f₂` with nonzero determinants of the same sign
differing by a rational square, `D = ±gcd(d₁ m₂², d₂ m₁²)` yields `n₁, n₂ : ℚ` with
`dᵢ = D nᵢ²`, coprime positive integers `u₁ = m₂ n₁` and `u₂ = m₁ n₂`, and integral quantities
`a₁ n₂, c₁ n₂, a₂ n₁, c₂ n₁, b₁ n₂ ± b₂ n₁`. -/
theorem exists_comp_multipliers {f₁ f₂ : BinaryQuadraticForm ℤ} (hf₁ : IsGaussForm f₁)
    (hf₂ : IsGaussForm f₂) (hd₁ : gaussDet f₁ ≠ 0) (hd₂ : gaussDet f₂ ≠ 0)
    (hsign : 0 < gaussDet f₁ * gaussDet f₂)
    (hsq : ∃ r : ℚ, (gaussDet f₁ : ℚ) = gaussDet f₂ * r ^ 2) :
    let D : ℤ := if 0 < gaussDet f₁
      then (Int.gcd (gaussDet f₁ * (f₂.content : ℤ) ^ 2)
        (gaussDet f₂ * (f₁.content : ℤ) ^ 2) : ℤ)
      else -(Int.gcd (gaussDet f₁ * (f₂.content : ℤ) ^ 2)
        (gaussDet f₂ * (f₁.content : ℤ) ^ 2) : ℤ)
    ∃ (n₁ n₂ : ℚ) (u₁ u₂ : ℤ),
      D ≠ 0 ∧ n₁ ≠ 0 ∧ n₂ ≠ 0 ∧
      (gaussDet f₁ : ℚ) = D * n₁ ^ 2 ∧ (gaussDet f₂ : ℚ) = D * n₂ ^ 2 ∧
      (0 < gaussDet f₁ ↔ 0 < D) ∧ (gaussDet f₁ < 0 ↔ D < 0) ∧
      (f₂.content : ℚ) * n₁ = u₁ ∧ (f₁.content : ℚ) * n₂ = u₂ ∧
      0 < u₁ ∧ 0 < u₂ ∧ IsCoprime u₁ u₂ ∧
      ∃ a₁n₂ c₁n₂ a₂n₁ c₂n₁ b_add b_sub : ℤ,
        (f₁.a : ℚ) * n₂ = a₁n₂ ∧ (f₁.c : ℚ) * n₂ = c₁n₂ ∧
        (f₂.a : ℚ) * n₁ = a₂n₁ ∧ (f₂.c : ℚ) * n₁ = c₂n₁ ∧
        (gaussB f₁ : ℚ) * n₂ + (gaussB f₂ : ℚ) * n₁ = b_add ∧
        (gaussB f₁ : ℚ) * n₂ - (gaussB f₂ : ℚ) * n₁ = b_sub := by
  intro D
  have hd0 : gaussDet (0 : BinaryQuadraticForm ℤ) = 0 := by simp [gaussDet_def, gaussB_def]
  have hf₁0 : f₁ ≠ 0 := fun h ↦ hd₁ (h ▸ hd0)
  have hf₂0 : f₂ ≠ 0 := fun h ↦ hd₂ (h ▸ hd0)
  set m₁ : ℤ := (f₁.content : ℤ); set m₂ : ℤ := (f₂.content : ℤ)
  have hm₁pos : 0 < m₁ := Int.natCast_pos.mpr ((f₁.content_pos_iff).mpr hf₁0)
  have hm₂pos : 0 < m₂ := Int.natCast_pos.mpr ((f₂.content_pos_iff).mpr hf₂0)
  set g : ℕ := Int.gcd (gaussDet f₁ * m₂ ^ 2) (gaussDet f₂ * m₁ ^ 2)
  have hgpos : 0 < g :=
    Int.gcd_pos_of_ne_zero_left _ (mul_ne_zero hd₁ (pow_ne_zero 2 hm₂pos.ne'))
  have hg_eq : (Int.gcd (gaussDet f₁ * (f₂.content : ℤ) ^ 2)
      (gaussDet f₂ * (f₁.content : ℤ) ^ 2) : ℤ) = (g : ℤ) := rfl
  have hDne : D ≠ 0 := by dsimp only [D]; rw [hg_eq]; split_ifs <;> omega
  have hDpos_iff : 0 < gaussDet f₁ ↔ 0 < D := by
    dsimp only [D]; rw [hg_eq]; constructor <;> intro h <;> split_ifs at * <;> omega
  have hDneg_iff : gaussDet f₁ < 0 ↔ D < 0 := by
    dsimp only [D]; rw [hg_eq]; constructor <;> intro h <;> split_ifs at * <;> omega
  have hsD1 : 0 < gaussDet f₁ * D := by
    rcases lt_or_gt_of_ne hd₁ with h1 | h1
    · exact mul_pos_of_neg_of_neg h1 (hDneg_iff.mp h1)
    · exact mul_pos h1 (hDpos_iff.mp h1)
  have hsD2 : 0 < gaussDet f₂ * D := by
    rcases lt_or_gt_of_ne hd₁ with h1 | h1
    · exact mul_pos_of_neg_of_neg (by nlinarith) (hDneg_iff.mp h1)
    · exact mul_pos (by nlinarith) (hDpos_iff.mp h1)
  have hDdvd1 : D ∣ gaussDet f₁ * m₂ ^ 2 := by
    have hg1 : (g : ℤ) ∣ gaussDet f₁ * m₂ ^ 2 := Int.gcd_dvd_left _ _
    dsimp only [D]; rw [hg_eq]; split_ifs <;> [exact hg1; exact hg1.neg_left]
  have hDdvd2 : D ∣ gaussDet f₂ * m₁ ^ 2 := by
    have hg2 : (g : ℤ) ∣ gaussDet f₂ * m₁ ^ 2 := Int.gcd_dvd_right _ _
    dsimp only [D]; rw [hg_eq]; split_ifs <;> [exact hg2; exact hg2.neg_left]
  set X₁ : ℤ := (gaussDet f₁ * m₂ ^ 2) / D; set X₂ : ℤ := (gaussDet f₂ * m₁ ^ 2) / D
  have hDX₁ : D * X₁ = gaussDet f₁ * m₂ ^ 2 := Int.mul_ediv_cancel' hDdvd1
  have hDX₂ : D * X₂ = gaussDet f₂ * m₁ ^ 2 := Int.mul_ediv_cancel' hDdvd2
  have pos_of_mul : ∀ {X d m : ℤ}, 0 < d * D → 0 < m → D * X = d * m ^ 2 → 0 < X :=
    fun {X d m} hsd hm hDX ↦ by
      by_contra! hle
      have h1 : (D * D) * X ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg D) hle
      have h2 : (D * D) * X = (d * D) * m ^ 2 := by linear_combination D * hDX
      nlinarith [mul_pos hsd (pow_pos hm 2)]
  have hX₁pos : 0 < X₁ := pos_of_mul hsD1 hm₂pos hDX₁
  have hX₂pos : 0 < X₂ := pos_of_mul hsD2 hm₁pos hDX₂
  set k₁ : ℕ := X₁.toNat; set k₂ : ℕ := X₂.toNat
  have hk₁_eq : (k₁ : ℤ) = X₁ := Int.toNat_of_nonneg hX₁pos.le
  have hk₂_eq : (k₂ : ℤ) = X₂ := Int.toNat_of_nonneg hX₂pos.le
  have hk₁pos : 0 < k₁ := by omega
  have hk₂pos : 0 < k₂ := by omega
  have hcop_k : k₁.Coprime k₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hDabs : D.natAbs = g := by
      dsimp only [D]; rw [hg_eq]; split_ifs <;> simp [Int.natAbs_natCast]
    have h1 : g * Nat.gcd k₁ k₂ = D.natAbs * Int.gcd (k₁ : ℤ) (k₂ : ℤ) := by
      rw [hDabs, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast]
    have h2 : D.natAbs * Int.gcd (k₁ : ℤ) (k₂ : ℤ) =
        Int.gcd (gaussDet f₁ * m₂ ^ 2) (gaussDet f₂ * m₁ ^ 2) := by
      rw [← Int.gcd_mul_left D k₁ k₂, hk₁_eq, hk₂_eq, hDX₁, hDX₂]
    have h3 : Int.gcd (gaussDet f₁ * m₂ ^ 2) (gaussDet f₂ * m₁ ^ 2) = g * 1 := by simp [g]
    exact mul_left_cancel₀ hgpos.ne' (h1.trans (h2.trans h3))
  obtain ⟨r, hr⟩ := hsq
  have hDq : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hDne
  have hm₁q : (m₁ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₁pos.ne'
  have hm₂q : (m₂ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm₂pos.ne'
  have hqsq : ((k₁ * k₂ : ℕ) : ℚ) = (((gaussDet f₂ : ℚ) * m₁ * m₂ * r) / D) ^ 2 := by
    have h1q : (k₁ : ℚ) * D = (gaussDet f₁ : ℚ) * m₂ ^ 2 := by
      exact_mod_cast (by rw [hk₁_eq, mul_comm]; exact hDX₁)
    have h2q : (k₂ : ℚ) * D = (gaussDet f₂ : ℚ) * m₁ ^ 2 := by
      exact_mod_cast (by rw [hk₂_eq, mul_comm]; exact hDX₂)
    push_cast; rw [show (k₁ : ℚ) * k₂ = ((k₁ : ℚ) * D) * ((k₂ : ℚ) * D) / D ^ 2 by
      field_simp [hDq], h1q, h2q, hr]; ring
  obtain ⟨u₁n, u₂n, hu₁pos, hu₂pos, hu₁sq, hu₂sq, hcop_u⟩ :=
    nat_isSquare_of_mul_coprime_rat_sq hk₁pos.ne' hk₂pos.ne' hcop_k hqsq
  set n₁ : ℚ := (u₁n : ℚ) / m₂; set n₂ : ℚ := (u₂n : ℚ) / m₁
  have hn₁ : n₁ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hu₁pos.ne') hm₂q
  have hn₂ : n₂ ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hu₂pos.ne') hm₁q
  have hdn₁ : (gaussDet f₁ : ℚ) = D * n₁ ^ 2 := by
    have h1 : (gaussDet f₁ : ℚ) * (m₂ : ℚ) ^ 2 = D * (u₁n : ℚ) ^ 2 := by
      exact_mod_cast (by rw [← hDX₁, ← hk₁_eq, ← hu₁sq])
    dsimp only [n₁]; field_simp [hm₂q]; linarith
  have hdn₂ : (gaussDet f₂ : ℚ) = D * n₂ ^ 2 := by
    have h2 : (gaussDet f₂ : ℚ) * (m₁ : ℚ) ^ 2 = D * (u₂n : ℚ) ^ 2 := by
      exact_mod_cast (by rw [← hDX₂, ← hk₂_eq, ← hu₂sq])
    dsimp only [n₂]; field_simp [hm₁q]; linarith
  have hm2n1 : (f₂.content : ℚ) * n₁ = (u₁n : ℚ) := by
    dsimp only [n₁, m₂]; push_cast; exact mul_div_cancel₀ _ (by simpa [m₂] using hm₂q)
  have hm1n2 : (f₁.content : ℚ) * n₂ = (u₂n : ℚ) := by
    dsimp only [n₂, m₁]; push_cast; exact mul_div_cancel₀ _ (by simpa [m₁] using hm₁q)
  obtain ⟨a₁', ha₁'⟩ := f₁.content_dvd_a; obtain ⟨b₁2', hb₁2'⟩ := f₁.content_dvd_b
  obtain ⟨c₁', hc₁'⟩ := f₁.content_dvd_c; obtain ⟨a₂', ha₂'⟩ := f₂.content_dvd_a
  obtain ⟨b₂2', hb₂2'⟩ := f₂.content_dvd_b; obtain ⟨c₂', hc₂'⟩ := f₂.content_dvd_c
  obtain ⟨b₁, hb₁⟩ := isGaussForm_iff.mp hf₁; obtain ⟨b₂, hb₂⟩ := isGaussForm_iff.mp hf₂
  have hgb₁ : gaussB f₁ = b₁ := by simp [gaussB_def, hb₁]
  have hgb₂ : gaussB f₂ = b₂ := by simp [gaussB_def, hb₂]
  set a₁n₂ : ℤ := a₁' * (u₂n : ℤ); set c₁n₂ : ℤ := c₁' * (u₂n : ℤ)
  set a₂n₁ : ℤ := a₂' * (u₁n : ℤ); set c₂n₁ : ℤ := c₂' * (u₁n : ℤ)
  set Xb₁ : ℤ := b₁2' * (u₂n : ℤ); set Xb₂ : ℤ := b₂2' * (u₁n : ℤ)
  have scale_int : ∀ {m : ℕ} {n : ℚ} {u : ℕ} {x x' : ℤ},
      (m : ℚ) * n = (u : ℚ) → x = (m : ℤ) * x' → (x : ℚ) * n = ((x' * (u : ℤ) : ℤ) : ℚ) :=
    fun {_ n _ _ _} hmn hx ↦ by
      rw [hx]; push_cast; rw [mul_assoc, mul_comm (_ : ℚ) n, ← mul_assoc, hmn]; ring
  have ha1_eq : (f₁.a : ℚ) * n₂ = a₁n₂ := scale_int hm1n2 ha₁'
  have hc1_eq : (f₁.c : ℚ) * n₂ = c₁n₂ := scale_int hm1n2 hc₁'
  have ha2_eq : (f₂.a : ℚ) * n₁ = a₂n₁ := scale_int hm2n1 ha₂'
  have hc2_eq : (f₂.c : ℚ) * n₁ = c₂n₁ := scale_int hm2n1 hc₂'
  have hb1_eq : 2 * (gaussB f₁ : ℚ) * n₂ = Xb₁ := by
    rw [hgb₁, show 2 * (b₁ : ℚ) = (f₁.b : ℚ) by exact_mod_cast hb₁.symm]
    exact scale_int hm1n2 hb₁2'
  have hb2_eq : 2 * (gaussB f₂ : ℚ) * n₁ = Xb₂ := by
    rw [hgb₂, show 2 * (b₂ : ℚ) = (f₂.b : ℚ) by exact_mod_cast hb₂.symm]
    exact scale_int hm2n1 hb₂2'
  have hsqdiff : (Xb₁ - Xb₂) * (Xb₁ + Xb₂) = 4 * (a₁n₂ * c₁n₂ - a₂n₁ * c₂n₁) := by
    apply Int.cast_injective (α := ℚ); push_cast
    rw [← hb1_eq, ← hb2_eq, ← ha1_eq, ← hc1_eq, ← ha2_eq, ← hc2_eq]
    have hg1q : (gaussB f₁ : ℚ) ^ 2 - f₁.a * f₁.c = D * n₁ ^ 2 := by
      rw [← hdn₁, gaussDet_def]; push_cast; ring
    have hg2q : (gaussB f₂ : ℚ) ^ 2 - f₂.a * f₂.c = D * n₂ ^ 2 := by
      rw [← hdn₂, gaussDet_def]; push_cast; ring
    linear_combination 4 * n₂ ^ 2 * hg1q - 4 * n₁ ^ 2 * hg2q
  obtain ⟨⟨b_sub, hb_sub⟩, ⟨b_add, hb_add⟩⟩ := two_dvd_sub_add_of_dvd (x := Xb₁) (y := Xb₂)
    ⟨2 * (a₁n₂ * c₁n₂ - a₂n₁ * c₂n₁), by linear_combination hsqdiff⟩
  have hcop_uZ : IsCoprime (u₁n : ℤ) (u₂n : ℤ) := by
    have hbg := Int.gcd_eq_gcd_ab (u₁n : ℤ) (u₂n : ℤ)
    have hgcd1 : (Int.gcd (u₁n : ℤ) (u₂n : ℤ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast, hcop_u.gcd_eq_one]; rfl
    exact ⟨Int.gcdA (u₁n : ℤ) (u₂n : ℤ), Int.gcdB (u₁n : ℤ) (u₂n : ℤ),
      by linear_combination -hbg + hgcd1⟩
  refine ⟨n₁, n₂, (u₁n : ℤ), (u₂n : ℤ), hDne, hn₁, hn₂, hdn₁, hdn₂, hDpos_iff, hDneg_iff,
    by simpa using hm2n1, by simpa using hm1n2,
    Int.natCast_pos.mpr hu₁pos, Int.natCast_pos.mpr hu₂pos, hcop_uZ,
    a₁n₂, c₁n₂, a₂n₁, c₂n₁, b_add, b_sub, ha1_eq, hc1_eq, ha2_eq, hc2_eq, ?_, ?_⟩
  · apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
    have hq : ((Xb₁ + Xb₂ : ℤ) : ℚ) = (2 * b_add : ℤ) := by exact_mod_cast hb_add
    push_cast at hq; linarith [hb1_eq, hb2_eq, hq]
  · apply mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0)
    have hq : ((Xb₁ - Xb₂ : ℤ) : ℚ) = (2 * b_sub : ℤ) := by exact_mod_cast hb_sub
    push_cast at hq; linarith [hb1_eq, hb2_eq, hq]

private theorem dvd_dABC_of_dvd_right_minors {p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ k w α β γ : ℤ}
    (hcop : IsCoprime k w)
    (hw : α * compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ +
        β * (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) +
        γ * compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = w)
    (hQ : k ∣ compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
    (hRpS : k ∣ compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄)
    (hT : k ∣ compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄) :
    k ∣ q₂ * q₃ - q₁ * q₄ ∧ k ∣ p₁ * q₄ + q₁ * p₄ - p₂ * q₃ - q₂ * p₃ ∧
      k ∣ p₂ * p₃ - p₁ * p₄ := by
  set P := compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; set Q := compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  set R := compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; set S := compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  set T := compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; set U := compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  set dA := q₂ * q₃ - q₁ * q₄
  set dB := p₁ * q₄ + q₁ * p₄ - p₂ * q₃ - q₂ * p₃
  set dC := p₂ * p₃ - p₁ * p₄
  have hdvd_comb : ∀ {c₁ c₂ c₃ X : ℤ}, X = c₁ * Q + c₂ * (R + S) + c₃ * T → k ∣ X := fun hX ↦ by
    rw [hX]; exact dvd_add (dvd_add (hQ.mul_left _) (hRpS.mul_left _)) (hT.mul_left _)
  have finish : ∀ {X : ℤ}, k ∣ P * X → k ∣ (R - S) * X → k ∣ U * X → k ∣ X :=
    fun {X} hPX hRSX hUX ↦ hcop.dvd_of_dvd_mul_left <| by
      rw [show w * X = α * (P * X) + β * ((R - S) * X) + γ * (U * X) by rw [← hw]; ring]
      exact dvd_add (dvd_add (hPX.mul_left α) (hRSX.mul_left β)) (hUX.mul_left γ)
  refine ⟨finish (hdvd_comb (c₁ := q₂ ^ 2) (c₂ := -(q₁ * q₂)) (c₃ := q₁ ^ 2) <| by
      simp only [P, Q, R, S, T, dA, compP_def, compQ_def, compR_def, compS_def, compT_def]; ring)
    (hdvd_comb (c₁ := 2 * q₂ * q₄) (c₂ := -(q₂ * q₃ + q₁ * q₄)) (c₃ := 2 * q₁ * q₃) <| by
      simp only [Q, R, S, T, dA, compQ_def, compR_def, compS_def, compT_def]; ring)
    (hdvd_comb (c₁ := q₄ ^ 2) (c₂ := -(q₃ * q₄)) (c₃ := q₃ ^ 2) <| by
      simp only [Q, R, S, T, U, dA, compQ_def, compR_def, compS_def, compT_def, compU_def]; ring),
    finish (hdvd_comb (c₁ := -(2 * p₂ * q₂)) (c₂ := p₁ * q₂ + p₂ * q₁) (c₃ := -(2 * p₁ * q₁)) <|
      by simp only [P, Q, R, S, T, dB, compP_def, compQ_def, compR_def, compS_def, compT_def]; ring)
    (hdvd_comb (c₁ := -(4 * p₄ * q₂)) (c₂ := dB + 2 * p₂ * q₃ + 2 * p₃ * q₂) (c₃ :=
      -(4 * p₁ * q₃)) <|
      by simp only [Q, R, S, T, dB, compQ_def, compR_def, compS_def, compT_def]; ring)
    (hdvd_comb (c₁ := -(2 * p₄ * q₄)) (c₂ := p₃ * q₄ + p₄ * q₃) (c₃ := -(2 * p₃ * q₃)) <| by
      simp only [Q, R, S, T, U, dB, compQ_def, compR_def, compS_def, compT_def, compU_def]; ring),
    finish (hdvd_comb (c₁ := p₂ ^ 2) (c₂ := -(p₁ * p₂)) (c₃ := p₁ ^ 2) <| by
      simp only [P, Q, R, S, T, dC, compP_def, compQ_def, compR_def, compS_def, compT_def]; ring)
    (hdvd_comb (c₁ := 2 * p₂ * p₄) (c₂ := dC - 2 * p₂ * p₃) (c₃ := 2 * p₁ * p₃) <| by
      simp only [Q, R, S, T, dC, compQ_def, compR_def, compS_def, compT_def]; ring)
    (hdvd_comb (c₁ := p₄ ^ 2) (c₂ := -(p₃ * p₄)) (c₃ := p₃ ^ 2) <| by
      simp only [Q, R, S, T, U, dC, compQ_def, compR_def, compS_def, compT_def, compU_def]; ring)⟩

/-- Plücker integrality theorem (`main.tex:956-958`): whenever `p₁..p₄, q₁..q₄ : ℤ` satisfy the
six minor identities with coprime integers `u₁ = m₂ n₁` and `u₂ = m₁ n₂`, `q₂ q₃ - q₁ q₄`,
`(p₁ q₄ + q₁ p₄ - p₂ q₃ - q₂ p₃) / 2`, and `p₂ p₃ - p₁ p₄` are exact integer multiples `A, B, C`
of `n₁ n₂`, and `(A, B, C)` is a composite of `f₁, f₂` of determinant `D`. -/
theorem comp_integrality_of_minors {f₁ f₂ : BinaryQuadraticForm ℤ} (hf₁ : IsGaussForm f₁)
    (hf₂ : IsGaussForm f₂) {D u₁ u₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ} {n₁ n₂ : ℚ}
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hd₁ : (gaussDet f₁ : ℚ) = D * n₁ ^ 2)
    (hu₁ : (f₂.content : ℚ) * n₁ = u₁) (hu₂ : (f₁.content : ℚ) * n₂ = u₂)
    (hcop : IsCoprime u₁ u₂)
    (hP : (compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = (f₁.a : ℚ) * n₂)
    (hQ : (compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = (f₂.a : ℚ) * n₁)
    (hRmS : ((compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) : ℚ) =
      2 * (gaussB f₁ : ℚ) * n₂)
    (hRpS : ((compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) : ℚ) =
      2 * (gaussB f₂ : ℚ) * n₁)
    (hT : (compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = (f₂.c : ℚ) * n₁)
    (hU : (compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = (f₁.c : ℚ) * n₂) :
    ∃ A B C : ℤ,
      (q₂ * q₃ - q₁ * q₄ : ℚ) = A * n₁ * n₂ ∧
      (p₁ * q₄ + q₁ * p₄ - p₂ * q₃ - q₂ * p₃ : ℚ) = 2 * B * n₁ * n₂ ∧
      (p₂ * p₃ - p₁ * p₄ : ℚ) = C * n₁ * n₂ ∧
      IsCompositeOf (gaussForm A B C) f₁ f₂ ∧ gaussDet (gaussForm A B C) = D := by
  set P := compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; set Q := compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  set R := compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; set S := compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  set T := compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄; set U := compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
  obtain ⟨α₁, β₁, γ₁, hbez₁⟩ := exists_linearCombination_eq_content f₁
  obtain ⟨α₂, β₂, γ₂, hbez₂⟩ := exists_linearCombination_eq_content f₂
  obtain ⟨b₁, hb₁⟩ := isGaussForm_iff.mp hf₁; obtain ⟨b₂, hb₂⟩ := isGaussForm_iff.mp hf₂
  have hgb₁ : gaussB f₁ = b₁ := by simp [gaussB_def, hb₁]
  have hgb₂ : gaussB f₂ = b₂ := by simp [gaussB_def, hb₂]
  have hRmS' : ((R - S : ℤ) : ℚ) = (f₁.b : ℚ) * n₂ := by simpa [hb₁, ← hgb₁] using hRmS
  have hRpS' : ((R + S : ℤ) : ℚ) = (f₂.b : ℚ) * n₁ := by simpa [hb₂, ← hgb₂] using hRpS
  have comb_eq : ∀ {α β γ c₁ c₂ c₃ : ℤ} {u : ℤ} {n : ℚ} {f : BinaryQuadraticForm ℤ},
      (f.content : ℚ) * n = u → α * f.a + β * f.b + γ * f.c = f.content →
      (c₁ : ℚ) = f.a * n → (c₂ : ℚ) = f.b * n → (c₃ : ℚ) = f.c * n →
      α * c₁ + β * c₂ + γ * c₃ = u := fun {α β γ _ _ _ _ n f} hun hbz h1 h2 h3 ↦ by
    apply Int.cast_injective (α := ℚ); push_cast [h1, h2, h3, ← hun]
    have hbzq : ((α * f.a + β * f.b + γ * f.c : ℤ) : ℚ) = f.content := by exact_mod_cast hbz
    push_cast at hbzq; linear_combination n * hbzq
  have hu2_eq : α₁ * P + β₁ * (R - S) + γ₁ * U = u₂ := comb_eq hu₂ hbez₁ hP hRmS' hU
  have hu1_eq : α₂ * Q + β₂ * (R + S) + γ₂ * T = u₁ := comb_eq hu₁ hbez₂ hQ hRpS' hT
  have dvd_scaled : ∀ {m : ℕ} {u c M : ℤ} {n : ℚ}, (m : ℚ) * n = u →
      (m : ℤ) ∣ c → (M : ℚ) = (c : ℚ) * n → u ∣ M := fun {_ _ _ _ n} hun ⟨q, hq⟩ hM ↦ ⟨q, by
    apply Int.cast_injective (α := ℚ)
    rw [hM, hq]; push_cast; rw [mul_assoc, mul_comm (q : ℚ) n, ← mul_assoc, hun]⟩
  have hu2P : u₂ ∣ P := dvd_scaled hu₂ f₁.content_dvd_a hP
  have hu2RS : u₂ ∣ R - S := dvd_scaled hu₂ f₁.content_dvd_b hRmS'
  have hu2U : u₂ ∣ U := dvd_scaled hu₂ f₁.content_dvd_c hU
  have hu1Q : u₁ ∣ Q := dvd_scaled hu₁ f₂.content_dvd_a hQ
  have hu1RS : u₁ ∣ R + S := dvd_scaled hu₁ f₂.content_dvd_b hRpS'
  have hu1T : u₁ ∣ T := dvd_scaled hu₁ f₂.content_dvd_c hT
  have hdvd1 := dvd_dABC_of_dvd_right_minors hcop hu2_eq hu1Q hu1RS hu1T
  have hdvd2 := dvd_dABC_of_dvd_right_minors (p₁ := p₁) (p₂ := p₃) (p₃ := p₂) (p₄ := p₄)
    (q₁ := q₁) (q₂ := q₃) (q₃ := q₂) (q₄ := q₄) (α := α₂) (β := β₂) (γ := γ₂) hcop.symm
    (by dsimp only [Q, R, S, T] at hu1_eq
        simp only [compP_def, compQ_def, compR_def, compS_def, compT_def, compU_def] at hu1_eq ⊢
        linear_combination hu1_eq)
    (by dsimp only [P] at hu2P
        simpa only [compQ_def, compP_def] using hu2P)
    (by dsimp only [R, S] at hu2RS
        simp only [compR_def, compS_def] at hu2RS ⊢; convert hu2RS using 1; ring)
    (by dsimp only [U] at hu2U
        simpa only [compT_def, compU_def] using hu2U)
  set dA := q₂ * q₃ - q₁ * q₄
  set dB := p₁ * q₄ + q₁ * p₄ - p₂ * q₃ - q₂ * p₃
  set dC := p₂ * p₃ - p₁ * p₄
  have huA : u₁ * u₂ ∣ dA := hcop.mul_dvd hdvd1.1 (by convert hdvd2.1 using 1; ring)
  have huB : u₁ * u₂ ∣ dB := hcop.mul_dvd hdvd1.2.1 (by convert hdvd2.2.1 using 1; ring)
  have huC : u₁ * u₂ ∣ dC := hcop.mul_dvd hdvd1.2.2 (by convert hdvd2.2.2 using 1; ring)
  set A : ℤ := (f₁.content : ℤ) * (f₂.content : ℤ) * (dA / (u₁ * u₂))
  set B₂ : ℤ := (f₁.content : ℤ) * (f₂.content : ℤ) * (dB / (u₁ * u₂))
  set C : ℤ := (f₁.content : ℤ) * (f₂.content : ℤ) * (dC / (u₁ * u₂))
  have hscale : ∀ {X : ℤ}, u₁ * u₂ ∣ X →
      (X : ℚ) = ((f₁.content : ℤ) * (f₂.content : ℤ) * (X / (u₁ * u₂)) : ℤ) * n₁ * n₂ :=
    fun {X} hX ↦ by
      have h1 : (X : ℚ) = ((u₁ * u₂ * (X / (u₁ * u₂)) : ℤ) : ℚ) := by
        exact_mod_cast (Int.mul_ediv_cancel' hX).symm
      rw [h1]; push_cast; rw [← hu₁, ← hu₂]; ring
  have hAq : (dA : ℚ) = A * n₁ * n₂ := hscale huA
  have hB₂q : (dB : ℚ) = B₂ * n₁ * n₂ := hscale huB
  have hCq : (dC : ℚ) = C * n₁ * n₂ := hscale huC
  have hdet4 : B₂ ^ 2 - 4 * A * C = 4 * D := by
    apply Int.cast_injective (α := ℚ)
    apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero hn₁ hn₂))
    have hid' : (dB : ℚ) ^ 2 - 4 * dA * dC = ((R - S : ℤ) : ℚ) ^ 2 - 4 * P * U := by
      push_cast [dA, dB, dC, R, S, P, U, compR_def, compS_def, compP_def, compU_def]
      exact comp_universal_det (p₁ : ℚ) p₂ p₃ p₄ q₁ q₂ q₃ q₄
    rw [hAq, hB₂q, hCq, hP, hRmS, hU] at hid'
    have h4d₁ : 4 * (gaussB f₁ : ℚ) ^ 2 - 4 * f₁.a * f₁.c = 4 * D * n₁ ^ 2 := by
      have hg1 : (gaussDet f₁ : ℚ) = (gaussB f₁ : ℚ) ^ 2 - f₁.a * f₁.c := by
        rw [gaussDet_def]; push_cast; ring
      linear_combination -4 * hg1 + 4 * hd₁
    push_cast; linear_combination hid' + n₂ ^ 2 * h4d₁
  have hB2_even : (2 : ℤ) ∣ B₂ := by
    rcases Int.even_or_odd B₂ with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by omega⟩
    · have hk2 : 4 * (k ^ 2 + k - A * C - D) + 1 = 0 := by
        have h1 : (2 * k + 1) ^ 2 - 4 * A * C = 4 * D := by rw [← hk]; exact hdet4
        linear_combination h1
      omega
  set B : ℤ := B₂ / 2
  have hB2_eq : 2 * B = B₂ := Int.mul_ediv_cancel' hB2_even
  have hBq : (dB : ℚ) = 2 * B * n₁ * n₂ := by rw [hB₂q, ← hB2_eq]; push_cast; ring
  have htrans : IsTransformableWith (gaussForm A B C) f₁ f₂ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ := by
    rw [isTransformableWith_iff]; intro x₁ y₁ x₂ y₂
    apply Int.cast_injective (α := ℚ); apply mul_left_cancel₀ (mul_ne_zero hn₁ hn₂)
    have hid := comp_universal_eval (p₁ : ℚ) p₂ p₃ p₄ q₁ q₂ q₃ q₄ x₁ y₁ x₂ y₂
    dsimp only at hid
    have hP' : p₁ * (q₂ : ℚ) - q₁ * p₂ = f₁.a * n₂ := by simpa [P, compP_def] using hP
    have hQ' : p₁ * (q₃ : ℚ) - q₁ * p₃ = f₂.a * n₁ := by simpa [Q, compQ_def] using hQ
    have hRmS'' : (p₁ * (q₄ : ℚ) - q₁ * p₄) - (p₂ * q₃ - q₂ * p₃) = 2 * b₁ * n₂ := by
      simpa [R, S, compR_def, compS_def, hgb₁] using hRmS
    have hRpS'' : (p₁ * (q₄ : ℚ) - q₁ * p₄) + (p₂ * q₃ - q₂ * p₃) = 2 * b₂ * n₁ := by
      simpa [R, S, compR_def, compS_def, hgb₂] using hRpS
    have hT' : p₂ * (q₄ : ℚ) - q₂ * p₄ = f₂.c * n₁ := by simpa [T, compT_def] using hT
    have hU' : p₃ * (q₄ : ℚ) - q₃ * p₄ = f₁.c * n₂ := by simpa [U, compU_def] using hU
    rw [gaussForm_eval]; push_cast
    rw [show (f₁.eval x₁ y₁ : ℚ) = f₁.a * x₁ ^ 2 + 2 * b₁ * x₁ * y₁ + f₁.c * y₁ ^ 2 by
        simp [eval_def, hb₁],
      show (f₂.eval x₂ y₂ : ℚ) = f₂.a * x₂ ^ 2 + 2 * b₂ * x₂ * y₂ + f₂.c * y₂ ^ 2 by
        simp [eval_def, hb₂]]
    rw [show q₂ * (q₃ : ℚ) - q₁ * q₄ = A * n₁ * n₂ from by simpa [dA] using hAq,
      show p₁ * (q₄ : ℚ) + q₁ * p₄ - p₂ * q₃ - q₂ * p₃ = 2 * B * n₁ * n₂ from by
        simpa [dB] using hBq,
      show p₂ * (p₃ : ℚ) - p₁ * p₄ = C * n₁ * n₂ from by simpa [dC] using hCq,
      hP', hQ', hRmS'', hRpS'', hT', hU'] at hid
    linear_combination hid
  have hgcd1 : compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ = 1 := by
    obtain ⟨hkP, hkQ, hkR, hkS, hkT, hkU⟩ := dvd_minors_of_compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄
    have hku2 : (compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) ∣ u₂ := by
      rw [← hu2_eq]
      exact dvd_add (dvd_add (hkP.mul_left α₁) ((dvd_sub hkR hkS).mul_left β₁)) (hkU.mul_left γ₁)
    have hku1 : (compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) ∣ u₁ := by
      rw [← hu1_eq]
      exact dvd_add (dvd_add (hkQ.mul_left α₂) ((dvd_add hkR hkS).mul_left β₂)) (hkT.mul_left γ₂)
    obtain ⟨x, y, hxy⟩ := hcop
    have hdvd1Z : (compMinorGcd p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) ∣ (1 : ℕ) := by
      simpa [← hxy] using dvd_add (hku1.mul_left x) (hku2.mul_left y)
    exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hdvd1Z)
  have hdetF : gaussDet (gaussForm A B C) = D := by
    rw [gaussDet_gaussForm]
    have h4 : 4 * (B ^ 2 - A * C) = 4 * D := by
      dsimp only [B] at hB2_eq ⊢; linear_combination hdet4 + (B₂ + 2 * B) * hB2_eq
    omega
  exact ⟨A, B, C, by simpa [dA] using hAq, by simpa [dB] using hBq, by simpa [dC] using hCq,
    isCompositeOf_iff.mpr ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, htrans, hgcd1⟩, hdetF⟩

/-- General `(eI)`/`(eII)` composition theorem with rational multipliers `n₁, n₂ : ℚ`
(`main.tex:928-960`): derives integrality of `(A, B, C)` and `IsCompositeOf` directly from
`(eI)`, `(eII)`, and coprimality of `u₁ = m₂ n₁` and `u₂ = m₁ n₂`. -/
theorem comp_eI_eII_rat {a₁ b₁ c₁ a₂ b₂ c₂ D μ u₁ u₂ : ℤ} {n₁ n₂ : ℚ}
    {𝒬₁ 𝒬₂ 𝒬₃ 𝒬₄ ℬ₁ ℬ₂ ℬ₃ ℬ₄ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ}
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hμ : μ ≠ 0)
    (hd₁ : (b₁ : ℚ) ^ 2 - a₁ * c₁ = D * n₁ ^ 2) (hd₂ : (b₂ : ℚ) ^ 2 - a₂ * c₂ = D * n₂ ^ 2)
    (hu₁ : ((gaussForm a₂ b₂ c₂).content : ℚ) * n₁ = u₁)
    (hu₂ : ((gaussForm a₁ b₁ c₁).content : ℚ) * n₂ = u₂)
    (hcop : IsCoprime u₁ u₂)
    (heI : (((μ * q₁ : ℤ) : ℚ), ((μ * q₂ : ℤ) : ℚ), ((μ * q₃ : ℤ) : ℚ), ((μ * q₄ : ℤ) : ℚ)) =
      compSkewVec (a₁ : ℚ) b₁ c₁ a₂ b₂ c₂ n₁ n₂ 𝒬₁ 𝒬₂ 𝒬₃ 𝒬₄)
    (heII : ((p₁ : ℚ), (p₂ : ℚ), (p₃ : ℚ), (p₄ : ℚ)) =
      compSkewVec (a₁ : ℚ) b₁ c₁ a₂ b₂ c₂ n₁ n₂ ℬ₁ ℬ₂ ℬ₃ ℬ₄)
    (hbez : ℬ₁ * q₁ + ℬ₂ * q₂ + ℬ₃ * q₃ + ℬ₄ * q₄ = 1) :
    ∃ A B C : ℤ,
      (q₂ * q₃ - q₁ * q₄ : ℚ) = A * n₁ * n₂ ∧
      (p₁ * q₄ + q₁ * p₄ - p₂ * q₃ - q₂ * p₃ : ℚ) = 2 * B * n₁ * n₂ ∧
      (p₂ * p₃ - p₁ * p₄ : ℚ) = C * n₁ * n₂ ∧
      IsCompositeOf (gaussForm A B C) (gaussForm a₁ b₁ c₁) (gaussForm a₂ b₂ c₂) ∧
      gaussDet (gaussForm A B C) = D ∧
      ((compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = a₁ * n₂ ∧
        (compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = a₂ * n₁ ∧
        (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = 2 * b₁ * n₂ ∧
        (compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = 2 * b₂ * n₁ ∧
        (compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = c₂ * n₁ ∧
        (compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = c₁ * n₂) := by
  have hm := comp_eI_eII_minors (𝒬₁ := (𝒬₁ : ℚ)) (𝒬₂ := 𝒬₂) (𝒬₃ := 𝒬₃) (𝒬₄ := 𝒬₄)
    (ℬ₁ := ℬ₁) (ℬ₂ := ℬ₂) (ℬ₃ := ℬ₃) (ℬ₄ := ℬ₄) hd₁ hd₂
  rw [← heI, ← heII] at hm; dsimp only at hm
  have hμq : (μ : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hμ
  have hbezq : ((ℬ₁ : ℚ) * (μ * q₁ : ℤ) + ℬ₂ * (μ * q₂ : ℤ) +
      ℬ₃ * (μ * q₃ : ℤ) + ℬ₄ * (μ * q₄ : ℤ)) = (μ : ℚ) := by
    have hbz : (ℬ₁ : ℚ) * q₁ + ℬ₂ * q₂ + ℬ₃ * q₃ + ℬ₄ * q₄ = 1 := by exact_mod_cast hbez
    push_cast; linear_combination μ * hbz
  rw [hbezq] at hm; push_cast at hm
  have cancel_μ : ∀ {L R : ℚ}, (μ : ℚ) * L = (μ : ℚ) * R → L = R := fun h ↦ mul_left_cancel₀ hμq h
  have hP : (compP p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = a₁ * n₂ := by
    rw [compP_def]; push_cast; exact cancel_μ (by linear_combination hm.1)
  have hQ : (compQ p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = a₂ * n₁ := by
    rw [compQ_def]; push_cast; exact cancel_μ (by linear_combination hm.2.1)
  have hRmS : ((compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ - compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) : ℚ) =
      2 * b₁ * n₂ := by
    rw [compR_def, compS_def]; push_cast; exact cancel_μ (by linear_combination hm.2.2.1)
  have hRpS : ((compR p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ + compS p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℤ) : ℚ) =
      2 * b₂ * n₁ := by
    rw [compR_def, compS_def]; push_cast; exact cancel_μ (by linear_combination hm.2.2.2.1)
  have hT : (compT p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = c₂ * n₁ := by
    rw [compT_def]; push_cast; exact cancel_μ (by linear_combination hm.2.2.2.2.1)
  have hU : (compU p₁ p₂ p₃ p₄ q₁ q₂ q₃ q₄ : ℚ) = c₁ * n₂ := by
    rw [compU_def]; push_cast; exact cancel_μ (by linear_combination hm.2.2.2.2.2)
  obtain ⟨A, B, C, hAq, hBq, hCq, hcomp, hdet⟩ :=
    comp_integrality_of_minors (isGaussForm_gaussForm a₁ b₁ c₁) (isGaussForm_gaussForm a₂ b₂ c₂)
      hn₁ hn₂ (by simpa [gaussDet_gaussForm] using hd₁) hu₁ hu₂ hcop
      (by simpa using hP) (by simpa using hQ) (by simpa using hRmS)
      (by simpa using hRpS) (by simpa using hT) (by simpa using hU)
  exact ⟨A, B, C, hAq, hBq, hCq, hcomp, hdet, hP, hQ, by simpa using hRmS, by simpa using hRpS,
    hT, hU⟩

/-- General `(eI)`/`(eII)` composition theorem from integer-divisibility `μ ∣ mqᵢ` and rational
multipliers `n₁, n₂ : ℚ` (`main.tex:928-960`): derives `A, B, C ∈ ℤ` and `IsCompositeOf` without
assuming divisibility of the minor combinations by `n₁ n₂`. -/
theorem comp_eI_eII_identity {a₁ b₁ c₁ a₂ b₂ c₂ D μ u₁ u₂ : ℤ} {n₁ n₂ : ℚ}
    {𝒬₁ 𝒬₂ 𝒬₃ 𝒬₄ ℬ₁ ℬ₂ ℬ₃ ℬ₄ mq₁ mq₂ mq₃ mq₄ p₁ p₂ p₃ p₄ : ℤ}
    (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0) (hμ : μ ≠ 0)
    (hd₁ : (b₁ : ℚ) ^ 2 - a₁ * c₁ = D * n₁ ^ 2) (hd₂ : (b₂ : ℚ) ^ 2 - a₂ * c₂ = D * n₂ ^ 2)
    (hu₁ : ((gaussForm a₂ b₂ c₂).content : ℚ) * n₁ = u₁)
    (hu₂ : ((gaussForm a₁ b₁ c₁).content : ℚ) * n₂ = u₂)
    (hcop : IsCoprime u₁ u₂)
    (heI : ((mq₁ : ℚ), (mq₂ : ℚ), (mq₃ : ℚ), (mq₄ : ℚ)) =
      compSkewVec (a₁ : ℚ) b₁ c₁ a₂ b₂ c₂ n₁ n₂ 𝒬₁ 𝒬₂ 𝒬₃ 𝒬₄)
    (heII : ((p₁ : ℚ), (p₂ : ℚ), (p₃ : ℚ), (p₄ : ℚ)) =
      compSkewVec (a₁ : ℚ) b₁ c₁ a₂ b₂ c₂ n₁ n₂ ℬ₁ ℬ₂ ℬ₃ ℬ₄)
    (hbez : μ = ℬ₁ * mq₁ + ℬ₂ * mq₂ + ℬ₃ * mq₃ + ℬ₄ * mq₄)
    (hdq₁ : μ ∣ mq₁) (hdq₂ : μ ∣ mq₂) (hdq₃ : μ ∣ mq₃) (hdq₄ : μ ∣ mq₄) :
    let q₁ := mq₁ / μ; let q₂ := mq₂ / μ; let q₃ := mq₃ / μ; let q₄ := mq₄ / μ
    ∃ A B C : ℤ,
      (q₂ * q₃ - q₁ * q₄ : ℚ) = A * n₁ * n₂ ∧
      (p₁ * q₄ + q₁ * p₄ - p₂ * q₃ - q₂ * p₃ : ℚ) = 2 * B * n₁ * n₂ ∧
      (p₂ * p₃ - p₁ * p₄ : ℚ) = C * n₁ * n₂ ∧
      IsCompositeOf (gaussForm A B C) (gaussForm a₁ b₁ c₁) (gaussForm a₂ b₂ c₂) ∧
      gaussDet (gaussForm A B C) = D := by
  intro q₁ q₂ q₃ q₄
  have heq1 := Int.mul_ediv_cancel' hdq₁; have heq2 := Int.mul_ediv_cancel' hdq₂
  have heq3 := Int.mul_ediv_cancel' hdq₃; have heq4 := Int.mul_ediv_cancel' hdq₄
  have hbez' : ℬ₁ * q₁ + ℬ₂ * q₂ + ℬ₃ * q₃ + ℬ₄ * q₄ = 1 :=
    mul_left_cancel₀ hμ
      (by linear_combination -hbez + ℬ₁ * heq1 + ℬ₂ * heq2 + ℬ₃ * heq3 + ℬ₄ * heq4)
  have heI' : (((μ * q₁ : ℤ) : ℚ), ((μ * q₂ : ℤ) : ℚ), ((μ * q₃ : ℤ) : ℚ), ((μ * q₄ : ℤ) : ℚ)) =
      compSkewVec (a₁ : ℚ) b₁ c₁ a₂ b₂ c₂ n₁ n₂ 𝒬₁ 𝒬₂ 𝒬₃ 𝒬₄ := by
    rw [heq1, heq2, heq3, heq4]; exact heI
  obtain ⟨A, B, C, hAq, hBq, hCq, hcomp, hdet, -⟩ :=
    comp_eI_eII_rat hn₁ hn₂ hμ hd₁ hd₂ hu₁ hu₂ hcop heI' heII hbez'
  exact ⟨A, B, C, hAq, hBq, hCq, hcomp, hdet⟩

private theorem gcd4_bezout (a b c d : ℤ) :
    let μ : ℤ := Int.gcd a (Int.gcd b (Int.gcd c d))
    μ ∣ a ∧ μ ∣ b ∧ μ ∣ c ∧ μ ∣ d ∧
      ∃ α β γ δ : ℤ, α * a + β * b + γ * c + δ * d = μ := by
  have hg1 := Int.gcd_eq_gcd_ab a (Int.gcd b (Int.gcd c d))
  have hg2 := Int.gcd_eq_gcd_ab b (Int.gcd c d)
  have hg3 := Int.gcd_eq_gcd_ab c d
  exact ⟨Int.gcd_dvd_left _ _, dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _),
    dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)),
    dvd_trans (Int.gcd_dvd_right _ _) (dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)),
    Int.gcdA a (Int.gcd b (Int.gcd c d)),
    Int.gcdB a (Int.gcd b (Int.gcd c d)) * Int.gcdA b (Int.gcd c d),
    Int.gcdB a (Int.gcd b (Int.gcd c d)) * Int.gcdB b (Int.gcd c d) * Int.gcdA c d,
    Int.gcdB a (Int.gcd b (Int.gcd c d)) * Int.gcdB b (Int.gcd c d) * Int.gcdB c d,
    by linear_combination -hg1 - Int.gcdB a (Int.gcd b (Int.gcd c d)) * hg2 -
      Int.gcdB a (Int.gcd b (Int.gcd c d)) * Int.gcdB b (Int.gcd c d) * hg3⟩

/-- General composition existence theorem (`main.tex:926-958`): any two Gauss forms `f₁, f₂`
whose determinants are nonzero, have the same sign, and differ by a rational square admit a Gauss
composite `F` of determinant `D = ±gcd(d₁ m₂², d₂ m₁²)`. -/
theorem exists_isCompositeOf_of_same_sign_rat_sq {f₁ f₂ : BinaryQuadraticForm ℤ}
    (hf₁ : IsGaussForm f₁) (hf₂ : IsGaussForm f₂) (hd₁ : gaussDet f₁ ≠ 0) (hd₂ : gaussDet f₂ ≠ 0)
    (hsign : 0 < gaussDet f₁ * gaussDet f₂)
    (hsq : ∃ r : ℚ, (gaussDet f₁ : ℚ) = gaussDet f₂ * r ^ 2) :
    let D : ℤ := if 0 < gaussDet f₁
      then (Int.gcd (gaussDet f₁ * (f₂.content : ℤ) ^ 2)
        (gaussDet f₂ * (f₁.content : ℤ) ^ 2) : ℤ)
      else -(Int.gcd (gaussDet f₁ * (f₂.content : ℤ) ^ 2)
        (gaussDet f₂ * (f₁.content : ℤ) ^ 2) : ℤ)
    ∃ F : BinaryQuadraticForm ℤ, IsGaussForm F ∧ gaussDet F = D ∧ IsCompositeOf F f₁ f₂ := by
  intro D
  obtain ⟨n₁, n₂, u₁, u₂, _, hn₁, hn₂, hdn₁, hdn₂, _, _, hu₁, hu₂, _, _, hcop,
    a₁n₂, c₁n₂, a₂n₁, c₂n₁, b_add, b_sub, ha1q, hc1q, ha2q, hc2q, hbaq, hbsq⟩ :=
    exists_comp_multipliers hf₁ hf₂ hd₁ hd₂ hsign hsq
  have build (𝒬₁ 𝒬₂ 𝒬₃ 𝒬₄ mq₁ mq₂ mq₃ mq₄ : ℤ)
      (heI : ((mq₁ : ℚ), (mq₂ : ℚ), (mq₃ : ℚ), (mq₄ : ℚ)) =
        compSkewVec (f₁.a : ℚ) (gaussB f₁) f₁.c f₂.a (gaussB f₂) f₂.c n₁ n₂ 𝒬₁ 𝒬₂ 𝒬₃ 𝒬₄)
      (hne : mq₁ ≠ 0 ∨ mq₂ ≠ 0 ∨ mq₃ ≠ 0 ∨ mq₄ ≠ 0) :
      ∃ F : BinaryQuadraticForm ℤ, IsGaussForm F ∧ gaussDet F = D ∧ IsCompositeOf F f₁ f₂ := by
    let μ : ℤ := Int.gcd mq₁ (Int.gcd mq₂ (Int.gcd mq₃ mq₄))
    have hμ : μ ≠ 0 := by
      intro h0
      have hgn : Int.gcd mq₁ (Int.gcd mq₂ (Int.gcd mq₃ mq₄)) = 0 := by omega
      rw [Int.gcd_eq_zero_iff, Int.natCast_eq_zero, Int.gcd_eq_zero_iff,
        Int.natCast_eq_zero, Int.gcd_eq_zero_iff] at hgn
      rcases hgn with ⟨h1, h2, h3, h4⟩
      rcases hne with h | h | h | h <;> exact absurd h (by simp [h1, h2, h3, h4])
    obtain ⟨hd1, hd2, hd3, hd4, ℬ₁, ℬ₂, ℬ₃, ℬ₄, hbez⟩ := gcd4_bezout mq₁ mq₂ mq₃ mq₄
    let p₁ := ℬ₂ * a₁n₂ + ℬ₃ * a₂n₁ + ℬ₄ * b_add
    let p₂ := -ℬ₁ * a₁n₂ + ℬ₄ * c₂n₁ - ℬ₃ * b_sub
    let p₃ := ℬ₄ * c₁n₂ - ℬ₁ * a₂n₁ + ℬ₂ * b_sub
    let p₄ := -ℬ₃ * c₁n₂ - ℬ₂ * c₂n₁ - ℬ₁ * b_add
    have heII : ((p₁ : ℚ), (p₂ : ℚ), (p₃ : ℚ), (p₄ : ℚ)) =
        compSkewVec (f₁.a : ℚ) (gaussB f₁) f₁.c f₂.a (gaussB f₂) f₂.c n₁ n₂ ℬ₁ ℬ₂ ℬ₃ ℬ₄ := by
      simp only [compSkewVec_def]
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        dsimp only [p₁, p₂, p₃, p₄] <;> push_cast <;>
        simp only [← ha1q, ← hc1q, ← ha2q, ← hc2q, ← hbaq, ← hbsq] <;> ring
    have hd1q : (gaussB f₁ : ℚ) ^ 2 - f₁.a * f₁.c = D * n₁ ^ 2 := by
      rw [← hdn₁, gaussDet_def]; push_cast; ring
    have hd2q : (gaussB f₂ : ℚ) ^ 2 - f₂.a * f₂.c = D * n₂ ^ 2 := by
      rw [← hdn₂, gaussDet_def]; push_cast; ring
    have hu1' : ((gaussForm f₂.a (gaussB f₂) f₂.c).content : ℚ) * n₁ = u₁ := by
      simpa [gaussForm_reconstruct hf₂] using hu₁
    have hu2' : ((gaussForm f₁.a (gaussB f₁) f₁.c).content : ℚ) * n₂ = u₂ := by
      simpa [gaussForm_reconstruct hf₁] using hu₂
    obtain ⟨A, B, C, _, _, _, hcomp, hdet⟩ := comp_eI_eII_identity hn₁ hn₂ hμ hd1q hd2q hu1' hu2'
      hcop heI heII hbez.symm hd1 hd2 hd3 hd4
    rw [gaussForm_reconstruct hf₁, gaussForm_reconstruct hf₂] at hcomp
    exact ⟨gaussForm A B C, isGaussForm_gaussForm A B C, hdet, hcomp⟩
  have heI_2 : ((a₁n₂ : ℚ), (0 : ℚ), (b_sub : ℚ), ((-c₂n₁ : ℤ) : ℚ)) =
      compSkewVec (f₁.a : ℚ) (gaussB f₁) f₁.c f₂.a (gaussB f₂) f₂.c n₁ n₂ 0 1 0 0 := by
    simp only [compSkewVec_def]
    refine Prod.ext (by rw [← ha1q]; ring) (Prod.ext (by simp)
      (Prod.ext (by rw [← hbsq]; ring) (by push_cast; rw [← hc2q]; ring)))
  have heI_4 : ((b_add : ℚ), (c₂n₁ : ℚ), (c₁n₂ : ℚ), (0 : ℚ)) =
      compSkewVec (f₁.a : ℚ) (gaussB f₁) f₁.c f₂.a (gaussB f₂) f₂.c n₁ n₂ 0 0 0 1 := by
    simp only [compSkewVec_def]
    refine Prod.ext (by rw [← hbaq]; ring) (Prod.ext (by rw [← hc2q]; ring)
      (Prod.ext (by rw [← hc1q]; ring) (by simp)))
  by_cases h2 : a₁n₂ ≠ 0 ∨ b_sub ≠ 0 ∨ (-c₂n₁) ≠ 0
  · exact build 0 1 0 0 a₁n₂ 0 b_sub (-c₂n₁) heI_2 (by rcases h2 with h | h | h <;> simp [h])
  · push Not at h2
    have h4 : b_add ≠ 0 := fun h0 ↦ hd₁ (by
      have ha0 : f₁.a = 0 := Int.cast_injective (α := ℚ) <|
        (mul_eq_zero.mp (by rw [ha1q, h2.1, Int.cast_zero] : (f₁.a : ℚ) * n₂ = 0)).resolve_right hn₂
      have hb0 : gaussB f₁ = 0 := Int.cast_injective (α := ℚ) <|
        (mul_eq_zero.mp ((mul_eq_zero.mp (by
          have : (b_add + b_sub : ℚ) = 0 := by rw [h0, h2.2.1]; norm_num
          linarith [hbaq, hbsq] : 2 * (gaussB f₁ : ℚ) * n₂ = 0)).resolve_right hn₂)).resolve_left
          (by norm_num)
      simp [gaussDet_def, ha0, hb0])
    exact build 0 0 0 1 b_add c₂n₁ c₁n₂ 0 heI_4 (Or.inl h4)

end Papers.arxiv_2103_17036
