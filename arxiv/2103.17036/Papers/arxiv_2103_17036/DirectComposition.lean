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
public import Papers.arxiv_2103_17036.Composition
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Restricted Direct Composition and Prime-Power Composition (`arXiv:2103.17036v1`, Section 1.6)

This module formalizes the second half of Section 1.6 of Celis and Almeida: restricted direct
composition (`𝒬 = (-1, 0, 0, 0)`, `main.tex:962-1044`), exact `B` identities and congruences
(`directCompA`, `directCompB`, `directCompC`, `directCompB_eq_add_left`/`right`,
`directCompB_modEq_left`/`right`, `composite_of_direct`, `not_comp_C_determined_of_a_zero`,
`directCompB_modEq_of_bezout`), unimodular invariance and the coprime CRT shortcut
(`isCompositeOf_substForm_of_isUnit_det`, `existsUnique_crt_mod_abs`, `composite_of_crt_coprime`,
`ex_comp_10_3_11`), and prime-power leading-coefficient composition (`composite_of_prime_pow_dvd`,
`exists_prime_pow_gcd_lt`, `composite_of_prime_pow_not_dvd_bezout`,
`composite_of_prime_pow_not_dvd`, `prime_pow_statement_corrections`).

## Source correspondence & notes

* `main.tex` (`arXiv:2103.17036v1`), lines 962–1075.
* Notes: lines 970, 978, 979, 991, 992, and 1004 contain subscript/OCR typos (`a_"` for `a₂`,
  `ℬ₂ q₁ μ` for `ℬ₂ q₂ μ`, `ℬ₂ a` for `ℬ₂ a₁`, `ℬ₄ c_!` for `ℬ₄ c₁`, `ℬ₄(b₁+b₂)` for `ℬ₁(b₁+b₂)`
  in `p₄`, and `ℬ₁ a₁` for `ℬ₁ a₂`). Direct composition requires `μ ≠ 0` and `a₁ ≠ 0 ∧ a₂ ≠ 0` for
  `C = (B² - D)/A`. Prime-power composition (`1058, 1060, 1064, 1072`) misprints `n^(χ-λ)`,
  `ℬ₃ h^χ`, and `c` for `h^(χ-λ)`, `ℬ₃ h^λ`, and `c₁`.
-/

public section

namespace Papers.arxiv_2103_17036

open TauCeti TauCeti.BinaryQuadraticForm

/-! ### Restricted direct composition and `B` congruences (`main.tex:962-1044`) -/

/-- Coefficient `A = (a₁ / μ) * (a₂ / μ)` in restricted direct composition. -/
def directCompA (a₁ a₂ μ : ℤ) : ℤ := (a₁ / μ) * (a₂ / μ)
/-- Definitional formula for `directCompA`. -/
theorem directCompA_def (a₁ a₂ μ : ℤ) : directCompA a₁ a₂ μ = (a₁ / μ) * (a₂ / μ) := by rfl

/-- Coefficient `B` in restricted direct composition (`main.tex:1011`). -/
def directCompB (a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ) : ℤ :=
  (ℬ₁ * a₁ * a₂ + ℬ₂ * a₁ * b₂ + ℬ₃ * a₂ * b₁ + ℬ₄ * (b₁ * b₂ + D)) / μ
/-- Definitional formula for `directCompB`. -/
theorem directCompB_def (a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ) :
    directCompB a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ =
      (ℬ₁ * a₁ * a₂ + ℬ₂ * a₁ * b₂ + ℬ₃ * a₂ * b₁ + ℬ₄ * (b₁ * b₂ + D)) / μ := by rfl

/-- Coefficient `C = p₂ p₃ - p₁ p₄` in restricted direct composition (`main.tex:956`). -/
def directCompC (a₁ b₁ c₁ a₂ b₂ c₂ μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ) : ℤ :=
  (-ℬ₁ * a₁ + ℬ₄ * c₂ - ℬ₃ * (b₁ - b₂)) * (ℬ₄ * c₁ - ℬ₁ * a₂ + ℬ₂ * (b₁ - b₂)) -
    μ * (-ℬ₃ * c₁ - ℬ₂ * c₂ - ℬ₁ * (b₁ + b₂))
/-- Definitional formula for `directCompC`. -/
theorem directCompC_def (a₁ b₁ c₁ a₂ b₂ c₂ μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ) :
    directCompC a₁ b₁ c₁ a₂ b₂ c₂ μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ =
      (-ℬ₁ * a₁ + ℬ₄ * c₂ - ℬ₃ * (b₁ - b₂)) * (ℬ₄ * c₁ - ℬ₁ * a₂ + ℬ₂ * (b₁ - b₂)) -
        μ * (-ℬ₃ * c₁ - ℬ₂ * c₂ - ℬ₁ * (b₁ + b₂)) := by rfl

private theorem directCompB_num_dvd {a₁ b₁ c₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ}
    (hb1 : b₁ ^ 2 - a₁ * c₁ = D) (hμ1 : μ ∣ a₁)
    (hbez : ℬ₂ * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) = μ) :
    μ ∣ ℬ₁ * a₁ * a₂ + ℬ₂ * a₁ * b₂ + ℬ₃ * a₂ * b₁ + ℬ₄ * (b₁ * b₂ + D) := by
  rw [show ℬ₁ * a₁ * a₂ + ℬ₂ * a₁ * b₂ + ℬ₃ * a₂ * b₁ + ℬ₄ * (b₁ * b₂ + D) =
      μ * b₁ + a₁ * (ℬ₁ * a₂ + ℬ₂ * (b₂ - b₁) - ℬ₄ * c₁) by
    linear_combination b₁ * hbez - ℬ₄ * hb1]
  exact dvd_add (dvd_mul_right μ b₁) (dvd_mul_of_dvd_left hμ1 _)

/-- Exact left identity `B = b₁ + (a₁ / μ) * (B₁ a₂ + B₂ (b₂ - b₁) - B₄ c₁)` (`main.tex:1034`).
-/
theorem directCompB_eq_add_left {a₁ b₁ c₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ}
    (hb1 : b₁ ^ 2 - a₁ * c₁ = D) (hμ : μ ≠ 0) (hμ1 : μ ∣ a₁)
    (hbez : ℬ₂ * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) = μ) :
    directCompB a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ =
      b₁ + (a₁ / μ) * (ℬ₁ * a₂ + ℬ₂ * (b₂ - b₁) - ℬ₄ * c₁) := by
  apply mul_left_cancel₀ hμ
  rw [directCompB_def, Int.mul_ediv_cancel' (directCompB_num_dvd hb1 hμ1 hbez)]
  have ha1 : μ * (a₁ / μ) = a₁ := Int.mul_ediv_cancel' hμ1
  linear_combination b₁ * hbez - ℬ₄ * hb1 - (ℬ₁ * a₂ + ℬ₂ * (b₂ - b₁) - ℬ₄ * c₁) * ha1

/-- Exact right identity `B = b₂ + (a₂ / μ) * (B₁ a₁ + B₃ (b₁ - b₂) - B₄ c₂)` (`main.tex:1039`).
-/
theorem directCompB_eq_add_right {a₁ b₁ a₂ b₂ c₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ}
    (hb2 : b₂ ^ 2 - a₂ * c₂ = D) (hμ : μ ≠ 0) (hμ2 : μ ∣ a₂)
    (hbez : ℬ₂ * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) = μ) :
    directCompB a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ =
      b₂ + (a₂ / μ) * (ℬ₁ * a₁ + ℬ₃ * (b₁ - b₂) - ℬ₄ * c₂) := by
  rw [show directCompB a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ =
      directCompB a₂ b₂ a₁ b₁ D μ ℬ₁ ℬ₃ ℬ₂ ℬ₄ by simp only [directCompB_def]; ring_nf]
  exact directCompB_eq_add_left hb2 hμ hμ2 (by linear_combination hbez)

/-- Congruence `B ≡ b₁ [ZMOD a₁ / μ]` (`main.tex:1043`). -/
theorem directCompB_modEq_left {a₁ b₁ c₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ}
    (hb1 : b₁ ^ 2 - a₁ * c₁ = D) (hμ : μ ≠ 0) (hμ1 : μ ∣ a₁)
    (hbez : ℬ₂ * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) = μ) :
    directCompB a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ ≡ b₁ [ZMOD a₁ / μ] := by
  rw [directCompB_eq_add_left hb1 hμ hμ1 hbez, Int.modEq_iff_dvd]
  exact ⟨-(ℬ₁ * a₂ + ℬ₂ * (b₂ - b₁) - ℬ₄ * c₁), by ring⟩

/-- Congruence `B ≡ b₂ [ZMOD a₂ / μ]` (`main.tex:1043`). -/
theorem directCompB_modEq_right {a₁ b₁ a₂ b₂ c₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ}
    (hb2 : b₂ ^ 2 - a₂ * c₂ = D) (hμ : μ ≠ 0) (hμ2 : μ ∣ a₂)
    (hbez : ℬ₂ * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) = μ) :
    directCompB a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ ≡ b₂ [ZMOD a₂ / μ] := by
  rw [directCompB_eq_add_right hb2 hμ hμ2 hbez, Int.modEq_iff_dvd]
  exact ⟨-(ℬ₁ * a₁ + ℬ₃ * (b₁ - b₂) - ℬ₄ * c₂), by ring⟩

/-- Restricted direct composition (`Q = (-1, 0, 0, 0)`, `main.tex:962-1015`). -/
theorem composite_of_direct {a₁ b₁ c₁ a₂ b₂ c₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ}
    (hb1 : b₁ ^ 2 - a₁ * c₁ = D) (hb2 : b₂ ^ 2 - a₂ * c₂ = D)
    (hcop : IsCoprime ((gaussForm a₁ b₁ c₁).content : ℤ) ((gaussForm a₂ b₂ c₂).content : ℤ))
    (hμ : μ ≠ 0) (hμ1 : μ ∣ a₁) (hμ2 : μ ∣ a₂) (hμb : μ ∣ b₁ + b₂)
    (hbez : ℬ₂ * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) = μ) :
    let A := directCompA a₁ a₂ μ; let B := directCompB a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄
    let C := directCompC a₁ b₁ c₁ a₂ b₂ c₂ μ ℬ₁ ℬ₂ ℬ₃ ℬ₄
    IsCompositeOf (gaussForm A B C) (gaussForm a₁ b₁ c₁) (gaussForm a₂ b₂ c₂) ∧
      gaussDet (gaussForm A B C) = D ∧
      (a₁ ≠ 0 ∧ a₂ ≠ 0 → A ≠ 0 ∧ C = (B ^ 2 - D) / A) := by
  intro A B C
  let p₁ := μ; let p₂ := -ℬ₁ * a₁ + ℬ₄ * c₂ - ℬ₃ * (b₁ - b₂)
  let p₃ := ℬ₄ * c₁ - ℬ₁ * a₂ + ℬ₂ * (b₁ - b₂); let p₄ := -ℬ₃ * c₁ - ℬ₂ * c₂ - ℬ₁ * (b₁ + b₂)
  have heI : ((0 : ℚ), (a₁ : ℚ), (a₂ : ℚ), ((b₁ + b₂ : ℤ) : ℚ)) =
      compSkewVec (a₁ : ℚ) b₁ c₁ a₂ b₂ c₂ 1 1 (-1) 0 0 0 := by
    simp [compSkewVec_def]
  have heII : ((p₁ : ℚ), (p₂ : ℚ), (p₃ : ℚ), (p₄ : ℚ)) =
      compSkewVec (a₁ : ℚ) b₁ c₁ a₂ b₂ c₂ 1 1 ℬ₁ ℬ₂ ℬ₃ ℬ₄ := by
    simp only [compSkewVec_def, mul_one]
    have hp1z : p₁ = ℬ₂ * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) := hbez.symm
    have hp1q : (p₁ : ℚ) = (ℬ₂ : ℚ) * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) := by
      exact_mod_cast hp1z
    refine Prod.ext hp1q (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      dsimp only [p₂, p₃, p₄] <;> push_cast <;> ring
  have hB_num : μ * B = ℬ₁ * a₁ * a₂ + ℬ₂ * a₁ * b₂ + ℬ₃ * a₂ * b₁ + ℬ₄ * (b₁ * b₂ + D) :=
    Int.mul_ediv_cancel' (directCompB_num_dvd hb1 hμ1 hbez)
  have hBeq : p₁ * ((b₁ + b₂) / μ) + (0 / μ) * p₄ - p₂ * (a₂ / μ) - (a₁ / μ) * p₃ =
      2 * B := by
    apply mul_left_cancel₀ hμ
    have ha1 := Int.mul_ediv_cancel' hμ1; have ha2 := Int.mul_ediv_cancel' hμ2
    have hbb := Int.mul_ediv_cancel' hμb; rw [Int.zero_ediv, zero_mul, add_zero]
    calc μ * (p₁ * ((b₁ + b₂) / μ) - p₂ * (a₂ / μ) - (a₁ / μ) * p₃)
        = p₁ * (μ * ((b₁ + b₂) / μ)) - p₂ * (μ * (a₂ / μ)) - (μ * (a₁ / μ)) * p₃ := by ring
      _ = μ * (b₁ + b₂) - p₂ * a₂ - a₁ * p₃ := by rw [hbb, ha2, ha1]
      _ = 2 * (ℬ₁ * a₁ * a₂ + ℬ₂ * a₁ * b₂ + ℬ₃ * a₂ * b₁ + ℬ₄ * (b₁ * b₂ + D)) := by
        dsimp only [p₂, p₃]; linear_combination -(b₁ + b₂) * hbez + ℬ₄ * hb1 + ℬ₄ * hb2
      _ = μ * (2 * B) := by rw [← hB_num]; ring
  obtain ⟨A', B', C', hA', hB', hC', hcomp', hdet'⟩ :=
    comp_eI_eII_identity (n₁ := (1 : ℚ)) (n₂ := (1 : ℚ))
      (u₁ := ((gaussForm a₂ b₂ c₂).content : ℤ))
      (u₂ := ((gaussForm a₁ b₁ c₁).content : ℤ))
      one_ne_zero one_ne_zero hμ
      (by exact_mod_cast (by simpa using hb1 : (b₁ : ℤ) ^ 2 - a₁ * c₁ = D * 1 ^ 2))
      (by exact_mod_cast (by simpa using hb2 : (b₂ : ℤ) ^ 2 - a₂ * c₂ = D * 1 ^ 2))
      (by simp) (by simp) hcop.symm heI heII
      (by simpa using hbez.symm) (dvd_zero μ) hμ1 hμ2 hμb
  dsimp only at hA' hB' hC' hcomp' hdet'
  have hAe : A' = A := by
    apply Int.cast_injective (α := ℚ)
    have hq := hA'.symm
    simp only [mul_one] at hq
    simpa [directCompA_def, A] using hq
  have hBe : B' = B := by
    have h2 : (2 * B' : ℤ) = 2 * B := by
      apply Int.cast_injective (α := ℚ)
      have hq := hB'.symm
      rw [mul_one, mul_one] at hq
      have hBeq' : (p₁ : ℚ) * ((b₁ + b₂) / μ : ℤ) + ((0 : ℤ) / μ : ℤ) * p₄ -
          p₂ * (a₂ / μ : ℤ) - (a₁ / μ : ℤ) * p₃ = 2 * (B : ℚ) := by
        exact_mod_cast hBeq
      push_cast
      exact hq.trans hBeq'
    omega
  have hCe : C' = C := by
    apply Int.cast_injective (α := ℚ)
    have hq := hC'.symm
    simp only [mul_one] at hq
    simpa [directCompC_def, C, p₁, p₂, p₃, p₄] using hq
  rw [hAe, hBe, hCe] at hcomp' hdet'
  refine ⟨hcomp', hdet', fun ⟨ha10, ha20⟩ ↦ ?_⟩
  have hA0 : A ≠ 0 := mul_ne_zero (fun h ↦ ha10 (by rw [← Int.mul_ediv_cancel' hμ1, h, mul_zero]))
    (fun h ↦ ha20 (by rw [← Int.mul_ediv_cancel' hμ2, h, mul_zero]))
  have hdetC : B ^ 2 - A * C = D := by simpa [gaussDet_gaussForm] using hdet'
  exact ⟨hA0, by rw [show B ^ 2 - D = A * C by linear_combination hdetC,
    Int.mul_ediv_cancel_left _ hA0]⟩

/-- Witness showing `a₁ ≠ 0 ∨ a₂ ≠ 0` (`main.tex:1015`) does not suffice for
`C = (B² - D) / A`: `(0, 1, 1)` and `(1, 1, 0)` of determinant `1` satisfy `a₁ = 0`, `a₂ = 1`,
`directCompA 0 1 1 = 0`, `B = 1`, `C = directCompC ... = 1 ≠ (B² - D) / A = 0`, and
`(0, 1, 1)` is a true composite while `(0, 1, 0)` cannot even transform into
`(0, 1, 1) * (1, 1, 0)`. -/
theorem not_comp_C_determined_of_a_zero :
    let f₁ := gaussForm 0 1 1
    let f₂ := gaussForm 1 1 0
    let A := directCompA 0 1 1
    let B := directCompB 0 1 1 1 1 1 0 0 1 0
    let C := directCompC 0 1 1 1 1 0 1 0 0 1 0
    (f₁.a ≠ 0 ∨ f₂.a ≠ 0) ∧ A = 0 ∧ B = 1 ∧ C = 1 ∧ (B ^ 2 - 1) / A = 0 ∧
      IsCompositeOf (gaussForm A B C) f₁ f₂ ∧
      ¬ IsTransformableInto (gaussForm A B ((B ^ 2 - 1) / A)) f₁ f₂ := by
  intro f₁ f₂ A B C
  have hA : A = 0 := by decide
  have hB : B = 1 := by decide
  have hC : C = 1 := by decide
  have hdiv : (B ^ 2 - 1) / A = 0 := by decide
  have hc1 : f₁.content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have hc2 : f₂.content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have hcomp : IsCompositeOf (gaussForm A B C) f₁ f₂ :=
    (composite_of_direct (a₁ := 0) (b₁ := 1) (c₁ := 1) (a₂ := 1) (b₂ := 1) (c₂ := 0)
      (D := 1) (μ := 1) (ℬ₁ := 0) (ℬ₂ := 0) (ℬ₃ := 1) (ℬ₄ := 0)
      (by norm_num) (by norm_num) (by rw [hc1, hc2]; exact isCoprime_one_left)
      (by decide) (by decide) (by decide) (by decide) (by norm_num)).1
  refine ⟨Or.inr (by simp [f₂]), hA, hB, hC, hdiv, hcomp, fun htrans ↦ ?_⟩
  rw [hdiv, hA, hB] at htrans
  obtain ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, ht⟩ := isTransformableInto_iff.mp htrans
  have h0 := (isTransformableWith_iff.mp ht) 0 1 1 0
  simp only [f₁, f₂, gaussForm_eval, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    one_pow, zero_pow (by decide : 2 ≠ 0)] at h0
  exact absurd (⟨p₃ * q₃, by linear_combination -h0⟩ : (2 : ℤ) ∣ 1) (by omega)

private theorem gcd3_bezout (a b c : ℤ) :
    let μ : ℤ := Int.gcd a (Int.gcd b c)
    μ ∣ a ∧ μ ∣ b ∧ μ ∣ c ∧ ∃ α β γ : ℤ, α * a + β * b + γ * c = μ := by
  have hg1 := Int.gcd_eq_gcd_ab a (Int.gcd b c); have hg2 := Int.gcd_eq_gcd_ab b c
  exact ⟨Int.gcd_dvd_left _ _, dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _),
    dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _), Int.gcdA a (Int.gcd b c),
    Int.gcdB a (Int.gcd b c) * Int.gcdA b c, Int.gcdB a (Int.gcd b c) * Int.gcdB b c,
    by linear_combination -hg1 - Int.gcdB a (Int.gcd b c) * hg2⟩

/-- Any two Bézout solutions produce congruent `B ≡ B' [ZMOD A]` without assuming coprimality
of `a₁ / μ` and `a₂ / μ` (`main.tex:1017`). -/
theorem directCompB_modEq_of_bezout {a₁ b₁ c₁ a₂ b₂ c₂ D ℬ₁ ℬ₂ ℬ₃ ℬ₄ ℬ₁' ℬ₂' ℬ₃' ℬ₄' : ℤ}
    (hb1 : b₁ ^ 2 - a₁ * c₁ = D) (hb2 : b₂ ^ 2 - a₂ * c₂ = D)
    (hμpos : 0 < Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)))
    (hbez : ℬ₂ * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) = Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)))
    (hbez' : ℬ₂' * a₁ + ℬ₃' * a₂ + ℬ₄' * (b₁ + b₂) = Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂))) :
    let μ : ℤ := Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂))
    directCompB a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄ ≡
      directCompB a₁ b₁ a₂ b₂ D μ ℬ₁' ℬ₂' ℬ₃' ℬ₄' [ZMOD directCompA a₁ a₂ μ] := by
  intro μ
  have hμne : μ ≠ 0 := Int.natCast_ne_zero.mpr hμpos.ne'
  obtain ⟨hμ1, hμ2, hμb, -⟩ := gcd3_bezout a₁ a₂ (b₁ + b₂)
  set u₁ := a₁ / μ; set u₂ := a₂ / μ; set w := (b₁ + b₂) / μ
  have hu1 : μ * u₁ = a₁ := Int.mul_ediv_cancel' hμ1
  have hu2 : μ * u₂ = a₂ := Int.mul_ediv_cancel' hμ2
  have hw : μ * w = b₁ + b₂ := Int.mul_ediv_cancel' hμb
  set B := directCompB a₁ b₁ a₂ b₂ D μ ℬ₁ ℬ₂ ℬ₃ ℬ₄
  set B' := directCompB a₁ b₁ a₂ b₂ D μ ℬ₁' ℬ₂' ℬ₃' ℬ₄'
  have hmod1 : u₁ ∣ B - B' := Int.modEq_iff_dvd.mp
    ((directCompB_modEq_left hb1 hμne hμ1 hbez').trans
      (directCompB_modEq_left hb1 hμne hμ1 hbez).symm)
  have hmod2 : u₂ ∣ B - B' := Int.modEq_iff_dvd.mp
    ((directCompB_modEq_right hb2 hμne hμ2 hbez').trans
      (directCompB_modEq_right hb2 hμne hμ2 hbez).symm)
  have hB_num : μ * B = ℬ₁ * a₁ * a₂ + ℬ₂ * a₁ * b₂ + ℬ₃ * a₂ * b₁ + ℬ₄ * (b₁ * b₂ + D) := by
    dsimp only [B]; rw [directCompB_def]
    exact Int.mul_ediv_cancel' (directCompB_num_dvd (ℬ₁ := ℬ₁) hb1 hμ1 hbez)
  have hB'_num :
      μ * B' = ℬ₁' * a₁ * a₂ + ℬ₂' * a₁ * b₂ + ℬ₃' * a₂ * b₁ + ℬ₄' * (b₁ * b₂ + D) := by
    dsimp only [B']; rw [directCompB_def]
    exact Int.mul_ediv_cancel' (directCompB_num_dvd (ℬ₁ := ℬ₁') hb1 hμ1 hbez')
  have hd_bez : (ℬ₄ - ℬ₄') * w = -((ℬ₂ - ℬ₂') * u₁ + (ℬ₃ - ℬ₃') * u₂) :=
    mul_left_cancel₀ hμne <| by
      linear_combination (ℬ₄ - ℬ₄') * hw + hbez - hbez' + (ℬ₂ - ℬ₂') * hu1 + (ℬ₃ - ℬ₃') * hu2
  have hw_dvd : u₁ * u₂ ∣ w * (B - B') := by
    refine ⟨w * μ * (ℬ₁ - ℬ₁') + (ℬ₂ - ℬ₂') * c₂ + (ℬ₃ - ℬ₃') * c₁, mul_left_cancel₀ hμne ?_⟩
    rw [show μ * (w * (B - B')) = w * (μ * B - μ * B') by ring, hB_num, hB'_num]
    linear_combination (b₁ * b₂ + D) * hd_bez - w * (ℬ₁ - ℬ₁') * (a₁ * hu2 + μ * u₂ * hu1) +
      (ℬ₂ - ℬ₂') * (-w * b₂ * hu1 + u₁ * b₂ * hw - u₁ * c₂ * hu2 + u₁ * hb2) +
      (ℬ₃ - ℬ₃') * (-w * b₁ * hu2 + u₂ * b₁ * hw - u₂ * c₁ * hu1 + u₂ * hb1)
  have hgcd1 : Int.gcd u₁ (Int.gcd u₂ w) = 1 := by
    have hμ_abs : (μ.natAbs : ℤ) = μ := Int.natAbs_of_nonneg (Int.natCast_nonneg _)
    exact mul_left_cancel₀ (Int.natAbs_ne_zero.mpr hμne) <| by
      calc μ.natAbs * Int.gcd u₁ (Int.gcd u₂ w)
          = Int.gcd (μ * u₁) (μ * (Int.gcd u₂ w : ℤ)) := by
            rw [Int.gcd_mul_left, show μ.natAbs = Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)) from
              Int.natAbs_natCast _]
        _ = Int.gcd (μ * u₁) (Int.gcd (μ * u₂) (μ * w)) := by
            congr 1; rw [Int.gcd_mul_left, Nat.cast_mul, hμ_abs]
        _ = Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)) := by rw [hu1, hu2, hw]
        _ = μ.natAbs * 1 := by simp [μ]
  obtain ⟨d1, d2, hd12, α, β, γ, h1⟩ := gcd3_bezout u₁ u₂ w
  rw [hgcd1, Nat.cast_one] at h1
  rw [Int.modEq_iff_dvd, directCompA_def,
    show B' - B = (-α) * (u₁ * (B - B')) + (-β) * ((B - B') * u₂) + (-γ) * (w * (B - B')) by
      linear_combination (B - B') * h1]
  exact dvd_add (dvd_add ((mul_dvd_mul_left u₁ hmod2).mul_left (-α))
    ((mul_dvd_mul_right hmod1 u₂).mul_left (-β))) (hw_dvd.mul_left (-γ))

/-! ### Unimodular shifts, CRT shortcut, and `(10, 3, 11) * (15, 2, 7)` (`main.tex:1046-1052`) -/

/-- A unimodular substitution `N` (`IsUnit N.det`) preserves composition of forms. -/
theorem isCompositeOf_substForm_of_isUnit_det {F f₁ f₂ : BinaryQuadraticForm ℤ}
    (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : IsUnit N.det) (hcomp : IsCompositeOf F f₁ f₂) :
    IsCompositeOf (substForm N F) f₁ f₂ := by
  obtain ⟨p₁, p₂, p₃, p₄, q₁, q₂, q₃, q₄, htrans, hgcd1⟩ := isCompositeOf_iff.mp hcomp
  let d := N.det
  let k₀₀ := d * N 1 1; let k₀₁ := -d * N 0 1; let k₁₀ := -d * N 1 0; let k₁₁ := d * N 0 0
  have hd2 : d ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hN with h | h <;> rw [show d = _ from h] <;> norm_num
  have hd1 : d * (N 0 0 * N 1 1 - N 0 1 * N 1 0) = 1 := by
    rw [(Matrix.det_fin_two N).symm]; change d * d = 1; rw [← sq, hd2]
  rw [isCompositeOf_iff]
  refine ⟨k₀₀ * p₁ + k₀₁ * q₁, k₀₀ * p₂ + k₀₁ * q₂, k₀₀ * p₃ + k₀₁ * q₃, k₀₀ * p₄ + k₀₁ * q₄,
    k₁₀ * p₁ + k₁₁ * q₁, k₁₀ * p₂ + k₁₁ * q₂, k₁₀ * p₃ + k₁₁ * q₃, k₁₀ * p₄ + k₁₁ * q₄, ?_, ?_⟩
  · rw [isTransformableWith_iff]; intro x₁ y₁ x₂ y₂
    rw [substForm_eval, ← isTransformableWith_iff.mp htrans x₁ y₁ x₂ y₂]; congr 1
    · dsimp only [k₀₀, k₀₁, k₁₀, k₁₁]
      linear_combination (p₁ * x₁ * x₂ + p₂ * x₁ * y₂ + p₃ * y₁ * x₂ + p₄ * y₁ * y₂) * hd1
    · dsimp only [k₀₀, k₀₁, k₁₀, k₁₁]
      linear_combination (q₁ * x₁ * x₂ + q₂ * x₁ * y₂ + q₃ * y₁ * x₂ + q₄ * y₁ * y₂) * hd1
  · have hm : ∀ u₁ u₂ v₁ v₂ : ℤ,
        (k₀₀ * u₁ + k₀₁ * v₁) * (k₁₀ * u₂ + k₁₁ * v₂) -
          (k₁₀ * u₁ + k₁₁ * v₁) * (k₀₀ * u₂ + k₀₁ * v₂) = d * (u₁ * v₂ - v₁ * u₂) :=
      fun u₁ u₂ v₁ v₂ ↦ by
        dsimp only [k₀₀, k₀₁, k₁₀, k₁₁]; linear_combination d * (u₁ * v₂ - v₁ * u₂) * hd1
    have hnat : ∀ x : ℤ, (d * x).natAbs = x.natAbs := fun x ↦ by
      rw [Int.natAbs_mul]; rcases Int.isUnit_iff.mp hN with h | h <;> simp [show d = _ from h]
    rw [compMinorGcd_def, hm p₁ p₂ q₁ q₂, hm p₁ p₃ q₁ q₃, hm p₁ p₄ q₁ q₄,
      hm p₂ p₃ q₂ q₃, hm p₂ p₄ q₂ q₄, hm p₃ p₄ q₃ q₄]
    simp only [Int.gcd_eq_natAbs_gcd_natAbs, hnat]
    simpa [compMinorGcd_def, Int.gcd_eq_natAbs_gcd_natAbs] using hgcd1

private theorem isCompositeOf_shift_B {A B₀ D k : ℤ} {f₁ f₂ : BinaryQuadraticForm ℤ}
    (hA : A ≠ 0) (hdvd0 : A ∣ B₀ ^ 2 - D)
    (hc0 : IsCompositeOf (gaussForm A B₀ ((B₀ ^ 2 - D) / A)) f₁ f₂) :
    let B := B₀ + A * k
    A ∣ B ^ 2 - D ∧ IsCompositeOf (gaussForm A B ((B ^ 2 - D) / A)) f₁ f₂ ∧
      gaussDet (gaussForm A B ((B ^ 2 - D) / A)) = D := by
  intro B
  have hAC₀ : A * ((B₀ ^ 2 - D) / A) = B₀ ^ 2 - D := Int.mul_ediv_cancel' hdvd0
  have hdvd : A ∣ B ^ 2 - D := ⟨A * k ^ 2 + 2 * B₀ * k + (B₀ ^ 2 - D) / A, by
    dsimp only [B]; linear_combination -hAC₀⟩
  have hshift : substForm !![1, k; 0, 1] (gaussForm A B₀ ((B₀ ^ 2 - D) / A)) =
      gaussForm A B ((B ^ 2 - D) / A) := by
    simp only [substForm_gaussForm, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    congr 1
    · ring
    · dsimp only [B]; ring
    · apply mul_left_cancel₀ hA; rw [Int.mul_ediv_cancel' hdvd]; dsimp only [B]
      linear_combination hAC₀
  have hN : IsUnit (!![1, k; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det := by
    rw [Matrix.det_fin_two]; simp
  refine ⟨hdvd, hshift ▸ isCompositeOf_substForm_of_isUnit_det _ hN hc0, ?_⟩
  simp only [gaussDet_gaussForm]; have := Int.mul_ediv_cancel' hdvd; linarith

/-- Unique CRT representative `B ∈ [0, |u₁ * u₂|)` satisfying `B ≡ b₁ [ZMOD u₁]` and
`B ≡ b₂ [ZMOD u₂]` (`main.tex:1046`). -/
theorem existsUnique_crt_mod_abs {u₁ u₂ b₁ b₂ : ℤ} (hcop : IsCoprime u₁ u₂) (hA : u₁ * u₂ ≠ 0) :
    ∃! B : ℤ, 0 ≤ B ∧ B < |u₁ * u₂| ∧ B ≡ b₁ [ZMOD u₁] ∧ B ≡ b₂ [ZMOD u₂] := by
  have hnc : Nat.Coprime u₁.natAbs u₂.natAbs := Nat.coprime_iff_gcd_eq_one.mpr (by
    simpa [Int.gcd_eq_natAbs_gcd_natAbs] using Int.isCoprime_iff_gcd_eq_one.mp hcop)
  obtain ⟨α, β, hbez⟩ := hcop
  set B₀ := b₁ * (β * u₂) + b₂ * (α * u₁); set B := B₀ % |u₁ * u₂|
  have hApos : 0 < |u₁ * u₂| := abs_pos.mpr hA
  have hBmA : B ≡ B₀ [ZMOD |u₁ * u₂|] := Int.mod_modEq B₀ |u₁ * u₂|
  have hdvd_abs : u₁ * u₂ ∣ |u₁ * u₂| := by
    rcases abs_cases (u₁ * u₂) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      [exact ⟨1, by linarith⟩; exact ⟨-1, by linarith⟩]
  have hB1 : B ≡ b₁ [ZMOD u₁] := (hBmA.of_dvd (dvd_trans (dvd_mul_right u₁ u₂) hdvd_abs)).trans
    (Int.modEq_iff_dvd.mpr ⟨-(b₂ - b₁) * α, by dsimp only [B₀]; linear_combination -b₁ * hbez⟩)
  have hB2 : B ≡ b₂ [ZMOD u₂] := (hBmA.of_dvd (dvd_trans (dvd_mul_left u₂ u₁) hdvd_abs)).trans
    (Int.modEq_iff_dvd.mpr ⟨-(b₁ - b₂) * β, by dsimp only [B₀]; linear_combination -b₂ * hbez⟩)
  refine ⟨B, ⟨Int.emod_nonneg B₀ hApos.ne', Int.emod_lt_of_pos B₀ hApos, hB1, hB2⟩, ?_⟩
  rintro B' ⟨hB'0, hB'lt, hB'1, hB'2⟩
  obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp
    ((Int.modEq_and_modEq_iff_modEq_mul hnc).mp ⟨hB'1.trans hB1.symm, hB'2.trans hB2.symm⟩).symm
  have hlt : |B' - B| < |u₁ * u₂| := abs_lt.mpr ⟨by linarith [Int.emod_lt_of_pos B₀ hApos],
    by linarith [Int.emod_nonneg B₀ hApos.ne']⟩
  have hq0 : q = 0 := by_contra fun hqn ↦ by
    have h1 : 1 ≤ |q| := Int.one_le_abs hqn
    have habs : |B' - B| = |u₁ * u₂| * |q| := by rw [hq, abs_mul]
    nlinarith
  linarith [show B' - B = 0 by rw [hq, hq0, mul_zero]]

/-- Coprime CRT composition shortcut (`main.tex:1046`): when `a₁ / μ` and `a₂ / μ` are coprime
and `A ≠ 0`, any `B` with `B ≡ b₁ [ZMOD a₁ / μ]` and `B ≡ b₂ [ZMOD a₂ / μ]` gives a composite
`(A, B, (B² - D) / A)`. -/
theorem composite_of_crt_coprime {a₁ b₁ c₁ a₂ b₂ c₂ D B : ℤ}
    (hb1 : b₁ ^ 2 - a₁ * c₁ = D) (hb2 : b₂ ^ 2 - a₂ * c₂ = D)
    (hcop : IsCoprime ((gaussForm a₁ b₁ c₁).content : ℤ) ((gaussForm a₂ b₂ c₂).content : ℤ))
    (hμpos : 0 < Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)))
    (hcop_u : IsCoprime (a₁ / (Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)) : ℤ))
      (a₂ / (Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)) : ℤ)))
    (hA : (a₁ / (Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)) : ℤ)) *
      (a₂ / (Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)) : ℤ)) ≠ 0)
    (hBm1 : B ≡ b₁ [ZMOD a₁ / (Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)) : ℤ)])
    (hBm2 : B ≡ b₂ [ZMOD a₂ / (Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)) : ℤ)]) :
    let μ : ℤ := Int.gcd a₁ (Int.gcd a₂ (b₁ + b₂)); let A := (a₁ / μ) * (a₂ / μ)
    A ∣ B ^ 2 - D ∧ IsCompositeOf (gaussForm A B ((B ^ 2 - D) / A))
        (gaussForm a₁ b₁ c₁) (gaussForm a₂ b₂ c₂) ∧
      gaussDet (gaussForm A B ((B ^ 2 - D) / A)) = D := by
  intro μ A
  have hμne : μ ≠ 0 := Int.natCast_ne_zero.mpr hμpos.ne'
  have hμ1 : μ ∣ a₁ := Int.gcd_dvd_left a₁ _
  have hμ23 : μ ∣ (Int.gcd a₂ (b₁ + b₂) : ℤ) := Int.gcd_dvd_right a₁ _
  have hμ2 : μ ∣ a₂ := dvd_trans hμ23 (Int.gcd_dvd_left a₂ _)
  have hμb : μ ∣ b₁ + b₂ := dvd_trans hμ23 (Int.gcd_dvd_right a₂ _)
  have hg1 := Int.gcd_eq_gcd_ab a₁ (Int.gcd a₂ (b₁ + b₂))
  have hg2 := Int.gcd_eq_gcd_ab a₂ (b₁ + b₂)
  set ℬ₂ := Int.gcdA a₁ (Int.gcd a₂ (b₁ + b₂)); set g := Int.gcdB a₁ (Int.gcd a₂ (b₁ + b₂))
  set ℬ₃ := g * Int.gcdA a₂ (b₁ + b₂); set ℬ₄ := g * Int.gcdB a₂ (b₁ + b₂)
  have hbez : ℬ₂ * a₁ + ℬ₃ * a₂ + ℬ₄ * (b₁ + b₂) = μ := by
    dsimp only [ℬ₂, ℬ₃, ℬ₄, g, μ]; linear_combination -hg1 - g * hg2
  obtain ⟨hc0, hd0, -⟩ := composite_of_direct (ℬ₁ := 0) hb1 hb2 hcop hμne hμ1 hμ2 hμb hbez
  set B₀ := directCompB a₁ b₁ a₂ b₂ D μ 0 ℬ₂ ℬ₃ ℬ₄
  set C₀ := directCompC a₁ b₁ c₁ a₂ b₂ c₂ μ 0 ℬ₂ ℬ₃ ℬ₄
  rw [directCompA_def] at hc0 hd0; rw [gaussDet_gaussForm] at hd0
  have hdet0 : B₀ ^ 2 - (a₁ / μ) * (a₂ / μ) * C₀ = D := hd0
  have hdvd0 : A ∣ B₀ ^ 2 - D := ⟨C₀, by dsimp only [A]; linear_combination hdet0⟩
  have hC0 : (B₀ ^ 2 - D) / A = C₀ := by
    rw [show B₀ ^ 2 - D = A * C₀ by dsimp only [A]; linear_combination hdet0,
      Int.mul_ediv_cancel_left _ hA]
  have hnc : Nat.Coprime (a₁ / μ).natAbs (a₂ / μ).natAbs := Nat.coprime_iff_gcd_eq_one.mpr (by
    simpa [Int.gcd_eq_natAbs_gcd_natAbs] using
      Int.isCoprime_iff_gcd_eq_one.mp (show IsCoprime (a₁ / μ) (a₂ / μ) from hcop_u))
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp ((Int.modEq_and_modEq_iff_modEq_mul hnc).mp
    ⟨(directCompB_modEq_left hb1 hμne hμ1 hbez).trans hBm1.symm,
     (directCompB_modEq_right hb2 hμne hμ2 hbez).trans hBm2.symm⟩)
  rw [show B = B₀ + A * k by linarith]
  exact isCompositeOf_shift_B hA hdvd0 (by rwa [hC0])

/-- Example (`main.tex:1048-1052`): `(6, 5, 21)` is a composite of `(10, 3, 11)` and `(15, 2, 7)`.
-/
theorem ex_comp_10_3_11 :
    IsCompositeOf (gaussForm 6 5 21) (gaussForm 10 3 11) (gaussForm 15 2 7) := by
  have hc1 : (gaussForm 10 3 11).content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have hc2 : (gaussForm 15 2 7).content = 1 := by
    rw [content_def, gaussForm_a, gaussForm_b, gaussForm_c]; decide
  have h := composite_of_crt_coprime (a₁ := 10) (b₁ := 3) (c₁ := 11) (a₂ := 15) (b₂ := 2)
    (c₂ := 7) (D := -101) (B := 5) (by norm_num) (by norm_num)
    (by rw [hc1, hc2]; exact isCoprime_one_left) (by decide) ⟨-1, 1, by norm_num⟩
    (by decide) (by decide) (by decide)
  dsimp only at h; norm_num at h; exact h

/-! ### Prime-power leading coefficient composition (`main.tex:1056-1075`) -/

private theorem prime_pow_ediv {h a b : ℕ} (hh : h ≠ 0) (hle : b ≤ a) :
    (h : ℤ) ^ a / (h : ℤ) ^ b = (h : ℤ) ^ (a - b) := by
  rw [show (h : ℤ) ^ a = (h : ℤ) ^ (a - b) * (h : ℤ) ^ b by
    rw [← pow_add, Nat.sub_add_cancel hle], Int.mul_ediv_cancel _ (pow_ne_zero _ (by positivity))]

/-- Prime-power composition, divisible case (`main.tex:1058`): when `h^lam ∣ b₁ + b₂` (`lam ≤ χ`),
`A = h^(χ - lam)` and any `B ≡ b₁ [ZMOD A]` gives a composite `(A, B, (B² - D) / A)`. -/
theorem composite_of_prime_pow_dvd {h χ lam : ℕ} {b₁ c₁ b₂ c₂ D B : ℤ}
    (hh : h.Prime) (hle : lam ≤ χ) (hdvd : (h : ℤ) ^ lam ∣ b₁ + b₂)
    (hb1 : b₁ ^ 2 - (h : ℤ) ^ χ * c₁ = D) (hb2 : b₂ ^ 2 - (h : ℤ) ^ lam * c₂ = D)
    (hcop : IsCoprime ((gaussForm ((h : ℤ) ^ χ) b₁ c₁).content : ℤ)
      ((gaussForm ((h : ℤ) ^ lam) b₂ c₂).content : ℤ))
    (hB : B ≡ b₁ [ZMOD (h : ℤ) ^ (χ - lam)]) :
    let A : ℤ := (h : ℤ) ^ (χ - lam)
    A ∣ B ^ 2 - D ∧ IsCompositeOf (gaussForm A B ((B ^ 2 - D) / A))
        (gaussForm ((h : ℤ) ^ χ) b₁ c₁) (gaussForm ((h : ℤ) ^ lam) b₂ c₂) ∧
      gaussDet (gaussForm A B ((B ^ 2 - D) / A)) = D := by
  have hgcd_lam : Int.gcd ((h : ℤ) ^ lam) (b₁ + b₂) = h ^ lam := Nat.dvd_antisymm
    (by rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
        exact Nat.gcd_dvd_left _ _)
    (Int.dvd_gcd (dvd_refl _) hdvd)
  have hμ : Int.gcd ((h : ℤ) ^ χ) (Int.gcd ((h : ℤ) ^ lam) (b₁ + b₂)) = h ^ lam := by
    rw [hgcd_lam]; exact Nat.dvd_antisymm
      (by rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
          exact Nat.gcd_dvd_right _ _)
      (Int.dvd_gcd (by exact_mod_cast Nat.pow_dvd_pow h hle)
        (by exact_mod_cast dvd_refl (h ^ lam)))
  have hμpos : 0 < Int.gcd ((h : ℤ) ^ χ) (Int.gcd ((h : ℤ) ^ lam) (b₁ + b₂)) := by
    rw [hμ]; exact pow_pos hh.pos lam
  have hu1 : (h : ℤ) ^ χ / (Int.gcd ((h : ℤ) ^ χ) (Int.gcd ((h : ℤ) ^ lam) (b₁ + b₂)) : ℤ) =
      (h : ℤ) ^ (χ - lam) := by rw [hμ, Nat.cast_pow]; exact prime_pow_ediv hh.ne_zero hle
  have hu2 : (h : ℤ) ^ lam /
      (Int.gcd ((h : ℤ) ^ χ) (Int.gcd ((h : ℤ) ^ lam) (b₁ + b₂)) : ℤ) = 1 := by
    rw [hμ, Nat.cast_pow, Int.ediv_self (pow_ne_zero _ (Int.natCast_ne_zero.mpr hh.ne_zero))]
  have hres := composite_of_crt_coprime (B := B) hb1 hb2 hcop hμpos
    (by rw [hu1, hu2]; exact isCoprime_one_right)
    (by rw [hu1, hu2, mul_one]; exact pow_ne_zero _ (Int.natCast_ne_zero.mpr hh.ne_zero))
    (by rw [hu1]; exact hB) (by rw [hu2]; exact Int.modEq_one)
  dsimp only at hres; rwa [hu1, hu2, mul_one] at hres

/-- When `h` is prime and `h^lam ∤ s`, `gcd(h^lam, s) = h^ν` for some `ν < lam`, and
`∃ ℬ₄, ℬ₄ * s ≡ h^ν [ZMOD h^lam]` (`main.tex:1058, 1074`). -/
theorem exists_prime_pow_gcd_lt {h lam : ℕ} {s : ℤ} (hh : h.Prime) (hndvd : ¬ (h : ℤ) ^ lam ∣ s) :
    ∃ ν : ℕ, ν < lam ∧ Int.gcd ((h : ℤ) ^ lam) s = h ^ ν ∧
      ∃ ℬ₄ : ℤ, ℬ₄ * s ≡ (h : ℤ) ^ ν [ZMOD (h : ℤ) ^ lam] := by
  obtain ⟨ν, hνle, hνeq⟩ := (Nat.dvd_prime_pow hh).mp
    (show Int.gcd ((h : ℤ) ^ lam) s ∣ h ^ lam from by
      rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.gcd_dvd_left _ _)
  have hνlt : ν < lam := lt_of_le_of_ne hνle fun h_eq ↦ by
    subst h_eq; have hdv := Int.gcd_dvd_right ((h : ℤ) ^ ν) s
    rw [hνeq, Nat.cast_pow] at hdv; exact hndvd hdv
  refine ⟨ν, hνlt, hνeq, Int.gcdB ((h : ℤ) ^ lam) s,
    Int.modEq_iff_dvd.mpr ⟨Int.gcdA ((h : ℤ) ^ lam) s, ?_⟩⟩
  have hbez := Int.gcd_eq_gcd_ab ((h : ℤ) ^ lam) s
  rw [hνeq, Nat.cast_pow] at hbez; linear_combination hbez

/-- Prime-power composition, general Bézout case (`main.tex:1060-1064`). -/
theorem composite_of_prime_pow_not_dvd_bezout {h χ lam ν : ℕ}
    {b₁ c₁ b₂ c₂ D ℬ₁ ℬ₂ ℬ₃ ℬ₄ : ℤ}
    (hh : h.Prime) (hle : lam ≤ χ) (hν : ν ≤ lam)
    (hμ : Int.gcd ((h : ℤ) ^ lam) (b₁ + b₂) = h ^ ν)
    (hb1 : b₁ ^ 2 - (h : ℤ) ^ χ * c₁ = D) (hb2 : b₂ ^ 2 - (h : ℤ) ^ lam * c₂ = D)
    (hcop : IsCoprime ((gaussForm ((h : ℤ) ^ χ) b₁ c₁).content : ℤ)
      ((gaussForm ((h : ℤ) ^ lam) b₂ c₂).content : ℤ))
    (hbez : ℬ₂ * (h : ℤ) ^ χ + ℬ₃ * (h : ℤ) ^ lam + ℬ₄ * (b₁ + b₂) = (h : ℤ) ^ ν) :
    let A : ℤ := (h : ℤ) ^ (χ + lam - 2 * ν)
    let B : ℤ := b₁ + (h : ℤ) ^ (χ - ν) * (ℬ₁ * (h : ℤ) ^ lam - ℬ₂ * (b₁ - b₂) - ℬ₄ * c₁)
    A ∣ B ^ 2 - D ∧ IsCompositeOf (gaussForm A B ((B ^ 2 - D) / A))
        (gaussForm ((h : ℤ) ^ χ) b₁ c₁) (gaussForm ((h : ℤ) ^ lam) b₂ c₂) ∧
      gaussDet (gaussForm A B ((B ^ 2 - D) / A)) = D := by
  intro A B
  have hhne : (h : ℤ) ^ ν ≠ 0 := pow_ne_zero ν (Int.natCast_ne_zero.mpr hh.ne_zero)
  have hμ1 : (h : ℤ) ^ ν ∣ (h : ℤ) ^ χ := by exact_mod_cast Nat.pow_dvd_pow h (le_trans hν hle)
  have hμ2 : (h : ℤ) ^ ν ∣ (h : ℤ) ^ lam := by exact_mod_cast Nat.pow_dvd_pow h hν
  have hμb : (h : ℤ) ^ ν ∣ b₁ + b₂ := by
    have := Int.gcd_dvd_right ((h : ℤ) ^ lam) (b₁ + b₂); rwa [hμ, Nat.cast_pow] at this
  obtain ⟨hc, hd, hdiv⟩ := composite_of_direct (ℬ₁ := ℬ₁) hb1 hb2 hcop hhne hμ1 hμ2 hμb hbez
  have hd1 := prime_pow_ediv hh.ne_zero (le_trans hν hle)
  have hd2 := prime_pow_ediv hh.ne_zero hν
  have hAeq : directCompA ((h : ℤ) ^ χ) ((h : ℤ) ^ lam) ((h : ℤ) ^ ν) = A := by
    rw [directCompA_def, hd1, hd2, ← pow_add, show (χ - ν) + (lam - ν) = χ + lam - 2 * ν by omega]
  have hBeq :
      directCompB ((h : ℤ) ^ χ) b₁ ((h : ℤ) ^ lam) b₂ D ((h : ℤ) ^ ν) ℬ₁ ℬ₂ ℬ₃ ℬ₄ = B := by
    rw [directCompB_eq_add_left hb1 hhne hμ1 hbez, hd1]; dsimp only [B]; ring
  obtain ⟨hA0, hCeq⟩ := hdiv ⟨pow_ne_zero _ (Int.natCast_ne_zero.mpr hh.ne_zero),
    pow_ne_zero _ (Int.natCast_ne_zero.mpr hh.ne_zero)⟩
  rw [hAeq, hBeq] at hc hd hCeq
  have hdvd : A ∣ B ^ 2 - D :=
    ⟨directCompC ((h : ℤ) ^ χ) b₁ c₁ ((h : ℤ) ^ lam) b₂ c₂ ((h : ℤ) ^ ν) ℬ₁ ℬ₂ ℬ₃ ℬ₄, by
      rw [gaussDet_gaussForm] at hd; dsimp only [A]; linear_combination hd⟩
  rw [hCeq] at hc hd; exact ⟨hdvd, hc, hd⟩

/-- Prime-power composition, canonical `B = k A + b₁ - B₄ c₁ h^(χ - ν)` form
(`main.tex:1068-1074`). -/
theorem composite_of_prime_pow_not_dvd {h χ lam ν : ℕ} {b₁ c₁ b₂ c₂ D ℬ₄ k : ℤ}
    (hh : h.Prime) (hle : lam ≤ χ) (hν : ν ≤ lam)
    (hμ : Int.gcd ((h : ℤ) ^ lam) (b₁ + b₂) = h ^ ν)
    (hb1 : b₁ ^ 2 - (h : ℤ) ^ χ * c₁ = D) (hb2 : b₂ ^ 2 - (h : ℤ) ^ lam * c₂ = D)
    (hcop : IsCoprime ((gaussForm ((h : ℤ) ^ χ) b₁ c₁).content : ℤ)
      ((gaussForm ((h : ℤ) ^ lam) b₂ c₂).content : ℤ))
    (hℬ₄ : ℬ₄ * (b₁ + b₂) ≡ (h : ℤ) ^ ν [ZMOD (h : ℤ) ^ lam]) :
    let A : ℤ := (h : ℤ) ^ (χ + lam - 2 * ν)
    let B : ℤ := k * A + b₁ - ℬ₄ * c₁ * (h : ℤ) ^ (χ - ν)
    A ∣ B ^ 2 - D ∧ IsCompositeOf (gaussForm A B ((B ^ 2 - D) / A))
        (gaussForm ((h : ℤ) ^ χ) b₁ c₁) (gaussForm ((h : ℤ) ^ lam) b₂ c₂) ∧
      gaussDet (gaussForm A B ((B ^ 2 - D) / A)) = D := by
  intro A B
  obtain ⟨ℬ₃, hℬ₃⟩ := Int.modEq_iff_dvd.mp hℬ₄
  obtain ⟨hdvd0, hcomp0, -⟩ := composite_of_prime_pow_not_dvd_bezout (ℬ₁ := 0) hh hle hν hμ
    hb1 hb2 hcop (by linear_combination -hℬ₃ :
      0 * (h : ℤ) ^ χ + ℬ₃ * (h : ℤ) ^ lam + ℬ₄ * (b₁ + b₂) = (h : ℤ) ^ ν)
  rw [show B = (b₁ + (h : ℤ) ^ (χ - ν) * (0 * (h : ℤ) ^ lam - 0 * (b₁ - b₂) - ℬ₄ * c₁)) +
      A * k by dsimp only [B]; ring]
  exact isCompositeOf_shift_B (pow_ne_zero _ (Int.natCast_ne_zero.mpr hh.ne_zero)) hdvd0 hcomp0

/-- Statement-refinement witness for prime-power composition (`main.tex:1060, 1064, 1072`):
(1) in `main.tex:1060`, `ℬ₂ * h^χ + ℬ₃ * h^χ + ℬ₄ * (b₁ + b₂) = h^ν` need not be solvable for
fixed `ℬ₄` (e.g. `h = 3, χ = 2, lam = 1, ν = 0, b₁ + b₂ = 2, ℬ₄ = -1`), whereas `ℬ₃ * h^lam`
is solvable (`ℬ₂ = 0, ℬ₃ = 1`); (2) in `main.tex:1064, 1072`, replacing `c₁ = 110815` by
`c₂ = 332444` in `B = b₁ - ℬ₄ * c * h^(χ - ν)` for `(9, -2, 110815)` and `(3, 1, 332444)` yields
`B' = 2991994` with `¬ (27 ∣ B'^2 + 997331)`, whereas `c₁` gives `B = 997333` with
`27 ∣ B^2 + 997331`. -/
theorem prime_pow_statement_corrections :
    (¬ ∃ ℬ₂ ℬ₃ : ℤ, ℬ₂ * (3 : ℤ) ^ 2 + ℬ₃ * (3 : ℤ) ^ 2 + (-1) * 2 = 3 ^ 0) ∧
      (0 * (3 : ℤ) ^ 2 + 1 * (3 : ℤ) ^ 1 + (-1) * 2 = 3 ^ 0) ∧
      ¬ ((27 : ℤ) ∣ (-2 - (-1) * 332444 * 3 ^ 2) ^ 2 + 997331) ∧
      ((27 : ℤ) ∣ (-2 - (-1) * 110815 * 3 ^ 2) ^ 2 + 997331) := by
  refine ⟨?_, by norm_num, by decide, by decide⟩
  rintro ⟨b₂, b₃, h⟩
  omega

end Papers.arxiv_2103_17036
