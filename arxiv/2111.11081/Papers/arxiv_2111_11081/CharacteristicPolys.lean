module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Pethő, "Common values of a class of
   linear recurrence", arXiv:2111.11081, https://arxiv.org/abs/2111.11081. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2111_11081/README.md.
-/

public import Papers.arxiv_2111_11081.Basic

import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Families of Characteristic Polynomials Satisfying the Dominance & Independence Conditions

This module formalizes Section 4 (`Proof of Theorem \ref{t:masodik}`) of Pethő (`arXiv:2111.11081`),
constructing two infinite families of characteristic polynomial pairs
$(A(X), B(X)) \in \mathbb{Z}[X]$ that satisfy `PethoCharacteristicPairHyp`:

1. **Family (i) (`characteristicPolys_family_one`)**:
   $A(X) = (X \pm b^{q/2}) P_1(X)$ and $B(X) = (X^2 + aX + b^p) P_2(X)$ with $|b| \ge 2$,
   $a^2 - 4b^p < 0$, $a^2 \notin \{0, b^p, 2b^p, 3b^p\}$,
   $\overline{\lvert P_1 \rvert} < |b^{q/2}|$, and $\overline{\lvert P_2 \rvert} <
   \overline{\lvert X^2 + aX + b^p \rvert}$.
   We also record sharp counterexamples
   (`not_pethoCharacteristicPairHyp_family_one_of_b_eq_one` and
   `not_pethoCharacteristicPairHyp_family_one_of_a_eq_zero`) showing why $|b| \ge 2$ and
   $a^2 \notin \{0, b^p, 2b^p, 3b^p\}$ are required so that $\beta_2/\beta_1$ is not a root of
   unity and $\log |\alpha_1| / \log |\beta_1|$ is well-defined.
2. **Family (ii) (`characteristicPolys_family_two`) & Remark 1.4
   (`cubicDiscriminant_lt_zero_iff`)**:
   $A(X) = Q_2(X) P_1(X)$ and $B(X) = (X^3 Q_2(1/X)) P_2(X)$ where
   $Q_2(X) = X^3 + aX^2 + bX + 1$ has one real root $\alpha$ with $|\alpha| > 1$ and a pair of
   conjugate complex roots $\gamma, \bar{\gamma}$ (equivalently `cubicDiscriminant a b < 0`),
   with $\overline{\lvert P_1 \rvert} < \overline{\lvert Q_2 \rvert}$ and
   $\overline{\lvert P_2 \rvert} < \overline{\lvert X^3 Q_2(1/X) \rvert}$.

## Main declarations

* `Papers.arxiv_2111_11081.characteristicPolys_family_one`
* `Papers.arxiv_2111_11081.characteristicPolys_family_two`
* `Papers.arxiv_2111_11081.cubicDiscriminant_lt_zero_iff`
* `Papers.arxiv_2111_11081.not_pethoCharacteristicPairHyp_family_one_of_b_eq_one`
* `Papers.arxiv_2111_11081.not_pethoCharacteristicPairHyp_family_one_of_a_eq_zero`

## Source correspondence

* `main.tex` (`arXiv:2111.11081`, Section 1 Theorem 1.3 & Section 4):
  - Theorem 1.3 (``), part (i): `characteristicPolys_family_one`
  - Theorem 1.3 (``), part (ii): `characteristicPolys_family_two`

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Polynomial IntermediateField

namespace Papers.arxiv_2111_11081

/-! ### 1. Helper Lemmas for Complex Roots, Multiplication of Polynomials, and Houses -/

private lemma mem_rootSet_complex_iff' {P : ℂ[X]} (hP : P ≠ 0) {w : ℂ} :
    w ∈ P.rootSet ℂ ↔ P.eval w = 0 := by
  rw [mem_rootSet_of_ne hP, aeval_def, eval₂_eq_eval_map]
  change (P.map (RingHom.id ℂ)).eval w = 0 ↔ P.eval w = 0
  rw [Polynomial.map_id]

private lemma isUniqueSimpleDominantRoot_mul_of_polyHouse_lt {P Q : ℂ[X]} {z : ℂ}
    (hP : P.IsUniqueSimpleDominantRoot z) (hQ : Q ≠ 0) (hdom : polyHouse Q < ‖z‖) :
    (P * Q).IsUniqueSimpleDominantRoot z := by
  have hprod : P * Q ≠ 0 := mul_ne_zero hP.ne_zero hQ
  have hz_pos : 0 < ‖z‖ := (polyHouse_nonneg Q).trans_lt hdom
  have hz_not_Q : ¬ Q.IsRoot z := fun hr ↦ by
    have hmem : z ∈ Q.rootSet ℂ := (mem_rootSet_complex_iff' hQ).mpr hr.eq_zero
    exact lt_irrefl ‖z‖ ((polyHouse_lt_iff hz_pos).mp hdom z hmem)
  rw [Polynomial.isUniqueSimpleDominantRoot_iff]
  refine ⟨hprod, ?_, fun w hw hne ↦ ?_⟩
  · rw [rootMultiplicity_mul hprod, hP.rootMultiplicity_eq_one,
      rootMultiplicity_eq_zero hz_not_Q, add_zero]
  · have hmul : P.eval w * Q.eval w = 0 := by
      simpa [eval_mul] using (mem_rootSet_complex_iff' hprod).mp hw
    rcases mul_eq_zero.mp hmul with hPw | hQw
    · exact hP.norm_lt ((mem_rootSet_complex_iff' hP.ne_zero).mpr hPw) hne
    · exact (polyHouse_lt_iff hz_pos).mp hdom w ((mem_rootSet_complex_iff' hQ).mpr hQw)

private lemma hasSimpleConjugateDominantPair_mul_of_polyHouse_lt {P Q : ℂ[X]} {β : ℂ}
    (hP : HasSimpleConjugateDominantPair P β) (hQ : Q ≠ 0) (hdom : polyHouse Q < ‖β‖) :
    HasSimpleConjugateDominantPair (P * Q) β := by
  have hprod : P * Q ≠ 0 := mul_ne_zero hP.ne_zero hQ
  have hβ_pos : 0 < ‖β‖ := (polyHouse_nonneg Q).trans_lt hdom
  have hβ_not_Q : ¬ Q.IsRoot β := fun hr ↦
    lt_irrefl ‖β‖ ((polyHouse_lt_iff hβ_pos).mp hdom β
      ((mem_rootSet_complex_iff' hQ).mpr hr.eq_zero))
  have hβc_not_Q : ¬ Q.IsRoot (starRingEnd ℂ β) := fun hr ↦ by
    have hlt := (polyHouse_lt_iff hβ_pos).mp hdom (starRingEnd ℂ β)
      ((mem_rootSet_complex_iff' hQ).mpr hr.eq_zero)
    rw [Complex.norm_conj] at hlt
    exact lt_irrefl ‖β‖ hlt
  refine ⟨hprod, hP.im_ne_zero, ?_, ?_, fun w hw hne₁ hne₂ ↦ ?_⟩
  · rw [rootMultiplicity_mul hprod, hP.2.2.1, rootMultiplicity_eq_zero hβ_not_Q, add_zero]
  · rw [rootMultiplicity_mul hprod, hP.2.2.2.1, rootMultiplicity_eq_zero hβc_not_Q, add_zero]
  · have hmul : P.eval w * Q.eval w = 0 := by
      simpa [eval_mul] using (mem_rootSet_complex_iff' hprod).mp hw
    rcases mul_eq_zero.mp hmul with hPw | hQw
    · exact hP.norm_lt ((mem_rootSet_complex_iff' hP.ne_zero).mpr hPw) hne₁ hne₂
    · exact (polyHouse_lt_iff hβ_pos).mp hdom w ((mem_rootSet_complex_iff' hQ).mpr hQw)

/-! ### 2. Family (i): Quadratic Complex Dominant Factor with Linear/Rational Power -/

private lemma isIntegral_int_of_isOfFinOrder {z : ℂ} (hz : IsOfFinOrder z) : IsIntegral ℤ z := by
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hz
  refine ⟨X ^ k - 1, monic_X_pow_sub_C 1 hk.ne', ?_⟩
  simp [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, hpow]

private lemma quadratic_factor_over_complex {a b : ℤ} {p : ℕ} (hdisc : a ^ 2 - 4 * b ^ p < 0)
    {β : ℂ} (hβ : ((X ^ 2 + C a * X + C (b ^ p) : ℤ[X]).map (algebraMap ℤ ℂ)).eval β = 0) :
    β.im ≠ 0 ∧
      ((X ^ 2 + C a * X + C (b ^ p) : ℤ[X]).map (algebraMap ℤ ℂ)) =
        (X - C β) * (X - C (starRingEnd ℂ β)) ∧
      ‖β‖ ^ 2 = ((b ^ p : ℤ) : ℝ) := by
  have heval : β ^ 2 + (a : ℂ) * β + ((b ^ p : ℤ) : ℂ) = 0 := by
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, eval_add, eval_mul,
      eval_pow, eval_X, eval_C] using hβ
  have him : β.im ≠ 0 := by
    intro him0
    have hre_eq : β = (β.re : ℂ) := Complex.ext rfl (by simpa using him0)
    have hreal : β.re ^ 2 + (a : ℝ) * β.re + ((b ^ p : ℤ) : ℝ) = 0 := by
      apply Complex.ofReal_injective
      push_cast at heval ⊢
      rw [← hre_eq]
      exact heval
    have hdiscR : ((a : ℝ) ^ 2 - 4 * ((b ^ p : ℤ) : ℝ)) < 0 := by exact_mod_cast hdisc
    have hsq : 0 ≤ (2 * β.re + (a : ℝ)) ^ 2 := sq_nonneg _
    linarith [show (2 * β.re + (a : ℝ)) ^ 2 =
      4 * (β.re ^ 2 + (a : ℝ) * β.re + ((b ^ p : ℤ) : ℝ)) +
        ((a : ℝ) ^ 2 - 4 * ((b ^ p : ℤ) : ℝ)) by ring]
  have hconj_eval : (starRingEnd ℂ β) ^ 2 + (a : ℂ) * starRingEnd ℂ β + ((b ^ p : ℤ) : ℂ) = 0 := by
    have h0 := congrArg (starRingEnd ℂ) heval
    simpa using h0
  have hdiff : (β - starRingEnd ℂ β) * (β + starRingEnd ℂ β + (a : ℂ)) = 0 := by
    linear_combination heval - hconj_eval
  have hne : β - starRingEnd ℂ β ≠ 0 :=
    sub_ne_zero.mpr (fun h ↦ him (Complex.conj_eq_iff_im.mp h.symm))
  have hsum : β + starRingEnd ℂ β = -(a : ℂ) :=
    eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hdiff).resolve_left hne)
  have hprod : β * starRingEnd ℂ β = ((b ^ p : ℤ) : ℂ) := by
    linear_combination β * hsum - heval
  have hfac : ((X ^ 2 + C a * X + C (b ^ p) : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (X - C β) * (X - C (starRingEnd ℂ β)) := by
    have hpoly : (X - C β) * (X - C (starRingEnd ℂ β)) =
        X ^ 2 - C (β + starRingEnd ℂ β) * X + C (β * starRingEnd ℂ β) := by
      simp only [map_add, map_mul]
      ring
    rw [hpoly, hsum, hprod]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    simp only [eq_intCast, map_neg]
    ring
  have hnormSq : ‖β‖ ^ 2 = ((b ^ p : ℤ) : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj, hprod]
    simp
  exact ⟨him, hfac, hnormSq⟩

private lemma not_isOfFinOrder_conj_div_of_quadratic {a b : ℤ} {p : ℕ}
    (hdisc : a ^ 2 - 4 * b ^ p < 0) (ha0 : a ≠ 0) (ha1 : a ^ 2 ≠ b ^ p)
    (ha2 : a ^ 2 ≠ 2 * b ^ p) (ha3 : a ^ 2 ≠ 3 * b ^ p)
    {β : ℂ} (hβ : ((X ^ 2 + C a * X + C (b ^ p) : ℤ[X]).map (algebraMap ℤ ℂ)).eval β = 0) :
    ¬ IsOfFinOrder (starRingEnd ℂ β / β) := by
  obtain ⟨him, _, _⟩ := quadratic_factor_over_complex hdisc hβ
  have hβ0 : β ≠ 0 := fun h ↦ him (by simp [h])
  have hβc0 : starRingEnd ℂ β ≠ 0 := star_ne_zero.mpr hβ0
  have heval : β ^ 2 + (a : ℂ) * β + ((b ^ p : ℤ) : ℂ) = 0 := by
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, eval_add, eval_mul,
      eval_pow, eval_X, eval_C] using hβ
  have hconj_eval : (starRingEnd ℂ β) ^ 2 + (a : ℂ) * starRingEnd ℂ β + ((b ^ p : ℤ) : ℂ) = 0 := by
    simpa using congrArg (starRingEnd ℂ) heval
  have hsum : β + starRingEnd ℂ β = -(a : ℂ) := by
    have hdiff : (β - starRingEnd ℂ β) * (β + starRingEnd ℂ β + (a : ℂ)) = 0 := by
      linear_combination heval - hconj_eval
    have hne : β - starRingEnd ℂ β ≠ 0 :=
      sub_ne_zero.mpr (fun h ↦ him (Complex.conj_eq_iff_im.mp h.symm))
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hdiff).resolve_left hne)
  have hprod : β * starRingEnd ℂ β = ((b ^ p : ℤ) : ℂ) := by
    linear_combination β * hsum - heval
  have hbp_pos : (0 : ℤ) < b ^ p := by
    have : (0 : ℤ) ≤ a ^ 2 := sq_nonneg a
    linarith
  have hbp0 : ((b ^ p : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hbp_pos.ne'
  intro hfin
  set ζ : ℂ := starRingEnd ℂ β / β
  have hint_ζ : IsIntegral ℤ ζ := isIntegral_int_of_isOfFinOrder hfin
  have hfin_inv : IsOfFinOrder ζ⁻¹ := by
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [inv_pow, hpow, inv_one]⟩
  have hint_sum : IsIntegral ℤ (ζ + ζ⁻¹) := hint_ζ.add (isIntegral_int_of_isOfFinOrder hfin_inv)
  have hid : ((b ^ p : ℤ) : ℂ) * (ζ + ζ⁻¹) = ((a ^ 2 - 2 * b ^ p : ℤ) : ℂ) := by
    have hζ_inv : ζ⁻¹ = β / starRingEnd ℂ β := inv_div _ _
    have hsq_sum : (starRingEnd ℂ β) ^ 2 + β ^ 2 = ((a ^ 2 - 2 * b ^ p : ℤ) : ℂ) := by
      push_cast at hprod ⊢
      linear_combination (β + starRingEnd ℂ β - (a : ℂ)) * hsum - 2 * hprod
    calc ((b ^ p : ℤ) : ℂ) * (ζ + ζ⁻¹)
        = (β * starRingEnd ℂ β) * (starRingEnd ℂ β / β + β / starRingEnd ℂ β) := by
          rw [← hprod, hζ_inv]
      _ = (starRingEnd ℂ β) ^ 2 + β ^ 2 := by
          field_simp [hβ0, hβc0]
      _ = ((a ^ 2 - 2 * b ^ p : ℤ) : ℂ) := hsq_sum
  set q₀ : ℚ := (a ^ 2 - 2 * b ^ p : ℚ) / (b ^ p : ℚ)
  have hq₀_cast : algebraMap ℚ ℂ q₀ = ζ + ζ⁻¹ := by
    have hbpQ : ((b ^ p : ℤ) : ℂ) = algebraMap ℚ ℂ (b ^ p : ℚ) := by simp
    have hnumQ : ((a ^ 2 - 2 * b ^ p : ℤ) : ℂ) = algebraMap ℚ ℂ (a ^ 2 - 2 * b ^ p : ℚ) := by
      simp
    apply mul_left_cancel₀ hbp0
    rw [hid, hbpQ, hnumQ, ← map_mul]
    congr 1
    dsimp only [q₀]
    field_simp [show (b ^ p : ℚ) ≠ 0 by exact_mod_cast hbp_pos.ne']
  have hint_q₀ : IsIntegral ℤ q₀ :=
    isIntegral_algebraMap_iff.mp (hq₀_cast ▸ hint_sum)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q₀
  have hm_eq : (b ^ p : ℤ) * m = a ^ 2 - 2 * b ^ p := by
    apply Int.cast_injective (α := ℚ)
    have hm' : (m : ℚ) = (a ^ 2 - 2 * b ^ p : ℚ) / (b ^ p : ℚ) := hm
    have hbpQ : (b ^ p : ℚ) ≠ 0 := by exact_mod_cast hbp_pos.ne'
    push_cast
    rw [hm']
    field_simp [hbpQ]
  have hdvd : b ^ p ∣ a ^ 2 := ⟨m + 2, by linear_combination -hm_eq⟩
  obtain ⟨k, hk⟩ := hdvd
  have hk_nonneg : 0 ≤ k := by
    have : 0 ≤ b ^ p * k := hk ▸ sq_nonneg a
    nlinarith
  have hk_lt : k < 4 := by nlinarith
  interval_cases k
  · simp only [mul_zero] at hk
    exact ha0 (sq_eq_zero_iff.mp hk)
  · exact ha1 (by linear_combination hk)
  · exact ha2 (by linear_combination hk)
  · exact ha3 (by linear_combination hk)

/-- **Theorem 1.3 (``), part (i)**: For $a, b, r_0 \in \mathbb{Z}$ and
$p, q > 0$ with $|b| \ge 2$, $r_0^2 = b^q$, $a^2 - 4b^p < 0$, and
$a^2 \notin \{0, b^p, 2b^p, 3b^p\}$, let $Q_1(X) = X^2 + aX + b^p$ and
$P_1, P_2 \in \mathbb{Z}[X]$ be nonzero polynomials satisfying
$\overline{\lvert P_1 \rvert} < |r_0|$ and
$\overline{\lvert P_2 \rvert} < \overline{\lvert Q_1 \rvert}$.
Then for $s \in \{1, -1\}$ and any root $\beta$ of $Q_1$, the polynomials
$A(X) = (X - s r_0) P_1(X)$ and $B(X) = Q_1(X) P_2(X)$ satisfy `PethoCharacteristicPairHyp`. -/
theorem characteristicPolys_family_one {a b r₀ : ℤ} {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hb2 : 2 ≤ b.natAbs) (hr₀ : r₀ ^ 2 = b ^ q) (hdisc : a ^ 2 - 4 * b ^ p < 0)
    (ha0 : a ≠ 0) (ha1 : a ^ 2 ≠ b ^ p) (ha2 : a ^ 2 ≠ 2 * b ^ p) (ha3 : a ^ 2 ≠ 3 * b ^ p)
    {P₁ P₂ : ℤ[X]} (hP₁_ne : P₁ ≠ 0) (hP₂_ne : P₂ ≠ 0)
    (hP₁_dom : polyHouse (P₁.map (algebraMap ℤ ℂ)) < |(r₀ : ℝ)|)
    (hP₂_dom : polyHouse (P₂.map (algebraMap ℤ ℂ)) <
      polyHouse ((X ^ 2 + C a * X + C (b ^ p) : ℤ[X]).map (algebraMap ℤ ℂ)))
    {s : ℤ} (hs : s = 1 ∨ s = -1)
    {β : ℂ} (hβ : ((X ^ 2 + C a * X + C (b ^ p) : ℤ[X]).map (algebraMap ℤ ℂ)).eval β = 0) :
    PethoCharacteristicPairHyp
      ((X - C (s * r₀)) * P₁) ((X ^ 2 + C a * X + C (b ^ p)) * P₂)
      ((s * r₀ : ℤ) : ℝ) β := by
  set Q₁ : ℤ[X] := X ^ 2 + C a * X + C (b ^ p)
  obtain ⟨him, hfac, hnormSq⟩ := quadratic_factor_over_complex hdisc hβ
  have hβ0 : β ≠ 0 := fun h ↦ him (by simp [h])
  have hbp_pos : (0 : ℤ) < b ^ p := by linarith [sq_nonneg a]
  have hb_abs_ge : (2 : ℝ) ≤ |(b : ℝ)| := by
    have h1 : (2 : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast hb2
    simpa [Nat.cast_natAbs] using h1
  have hβ_gt : 1 < ‖β‖ := by
    have hbp_ge : (2 : ℝ) ≤ ((b ^ p : ℤ) : ℝ) := by
      have hpos : (0 : ℝ) < ((b ^ p : ℤ) : ℝ) := by exact_mod_cast hbp_pos
      have habs : ((b ^ p : ℤ) : ℝ) = |(b : ℝ)| ^ p := by
        rw [← abs_of_pos hpos, Int.cast_pow, abs_pow]
      rw [habs]
      exact hb_abs_ge.trans (le_self_pow₀ (by linarith) hp.ne')
    nlinarith [norm_nonneg β]
  have hQ₁_house : polyHouse (Q₁.map (algebraMap ℤ ℂ)) = ‖β‖ := by
    have hQ₁_ne : Q₁.map (algebraMap ℤ ℂ) ≠ 0 := by
      rw [hfac]
      exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
    apply le_antisymm
    · rw [polyHouse_def]
      refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro x (rfl | ⟨w, hw, rfl⟩)
      · exact norm_nonneg β
      · rw [mem_rootSet_complex_iff' hQ₁_ne, hfac, eval_mul, eval_sub, eval_sub, eval_X, eval_C,
          eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hw
        rcases hw with rfl | rfl
        · exact le_rfl
        · rw [Complex.norm_conj]
    · refine norm_le_polyHouse ?_
      rw [mem_rootSet_complex_iff' hQ₁_ne]
      exact hβ
  have hs_abs : |(s : ℝ)| = 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have hsr₀_abs : |((s * r₀ : ℤ) : ℝ)| = |(r₀ : ℝ)| := by
    rw [Int.cast_mul, abs_mul, hs_abs, one_mul]
  have hr₀_gt : 1 < |(r₀ : ℝ)| := by
    have hbq_nonneg : (0 : ℝ) ≤ ((b ^ q : ℤ) : ℝ) := by
      have hsqR : ((r₀ : ℝ)) ^ 2 = ((b ^ q : ℤ) : ℝ) := by exact_mod_cast hr₀
      rw [← hsqR]
      exact sq_nonneg _
    have hsq : |(r₀ : ℝ)| ^ 2 = |(b : ℝ)| ^ q := by
      rw [sq_abs, ← Int.cast_pow, hr₀, ← abs_of_nonneg hbq_nonneg, Int.cast_pow, abs_pow]
    have hbq_ge : (2 : ℝ) ≤ |(b : ℝ)| ^ q :=
      hb_abs_ge.trans (le_self_pow₀ (by linarith) hq.ne')
    nlinarith [abs_nonneg (r₀ : ℝ)]
  have hA_dom : (((X - C (s * r₀)) * P₁).map (algebraMap ℤ ℂ)).IsUniqueSimpleDominantRoot
      (((s * r₀ : ℤ) : ℝ) : ℂ) := by
    rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    have hlin : (X - C (algebraMap ℤ ℂ (s * r₀))).IsUniqueSimpleDominantRoot
        (((s * r₀ : ℤ) : ℝ) : ℂ) := by
      simpa using Polynomial.isUniqueSimpleDominantRoot_X_sub_C (((s * r₀ : ℤ) : ℝ) : ℂ)
    refine isUniqueSimpleDominantRoot_mul_of_polyHouse_lt hlin
      ((Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hP₁_ne) ?_
    simpa [← Int.cast_mul, hsr₀_abs] using hP₁_dom
  have hB_dom : HasSimpleConjugateDominantPair ((Q₁ * P₂).map (algebraMap ℤ ℂ)) β := by
    rw [Polynomial.map_mul]
    have hQ₁_pair : HasSimpleConjugateDominantPair (Q₁.map (algebraMap ℤ ℂ)) β := by
      rw [hfac]
      simpa using hasSimpleConjugateDominantPair_quadratic_mul him
        (one_ne_zero : (1 : ℂ[X]) ≠ 0) (by simp)
    refine hasSimpleConjugateDominantPair_mul_of_polyHouse_lt hQ₁_pair
      ((Polynomial.map_ne_zero_iff (Int.cast_injective (α := ℂ))).mpr hP₂_ne) ?_
    rwa [hQ₁_house] at hP₂_dom
  have hnot_conj : ¬ IsOfFinOrder (starRingEnd ℂ β / β) :=
    not_isOfFinOrder_conj_div_of_quadratic hdisc ha0 ha1 ha2 ha3 hβ
  have hnot_quot : ¬ IsOfFinOrder ((((s * r₀ : ℤ) : ℝ) : ℂ) / β) := by
    intro hfin
    set η : ℂ := (((s * r₀ : ℤ) : ℝ) : ℂ) / β
    have hconj_η : starRingEnd ℂ η = (((s * r₀ : ℤ) : ℝ) : ℂ) / starRingEnd ℂ β := by
      simp [η]
    have hfin_conj : IsOfFinOrder (starRingEnd ℂ η) := by
      obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [← map_pow, hpow, map_one]⟩
    have hfin_inv : IsOfFinOrder (starRingEnd ℂ η)⁻¹ := by
      obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin_conj
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, by rw [inv_pow, hpow, inv_one]⟩
    have hquot_eq : η * (starRingEnd ℂ η)⁻¹ = starRingEnd ℂ β / β := by
      have hsr₀_ne : (((s * r₀ : ℤ) : ℝ) : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero, ← abs_ne_zero, hsr₀_abs]
        linarith
      rw [hconj_η]
      dsimp only [η]
      field_simp [hsr₀_ne, hβ0, star_ne_zero.mpr hβ0]
    exact hnot_conj (hquot_eq ▸ (Commute.all η _).isOfFinOrder_mul hfin hfin_inv)
  refine ⟨hA_dom, hB_dom, by rwa [hsr₀_abs], hβ_gt, hnot_quot, hnot_conj, (q : ℚ) / (p : ℚ), ?_⟩
  have hpow_eq : |((s * r₀ : ℤ) : ℝ)| ^ (2 * p) = ‖β‖ ^ (2 * q) := by
    rw [hsr₀_abs, pow_mul, sq_abs, ← Int.cast_pow, hr₀]
    push_cast at hnormSq ⊢
    rw [← pow_mul, mul_comm q p, pow_mul, ← hnormSq, ← pow_mul]
  have hlog := congrArg Real.log hpow_eq
  rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hlog
  have hlogβ_ne : Real.log ‖β‖ ≠ 0 := (Real.log_pos hβ_gt).ne'
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  field_simp [hlogβ_ne, hp_ne]
  linarith

/-- Sharpness witness for Family (i): when `b = 1` (`a = 0, p = 1, q = 1`), `A(X) = X - 1` and
`B(X) = X^2 + 1` satisfy `a^2 - 4b^p = -4 < 0`, but `|α| = ‖β‖ = 1` and `conj β / β = -1` is a
root of unity, so `PethoCharacteristicPairHyp` fails. -/
theorem not_pethoCharacteristicPairHyp_family_one_of_b_eq_one (α : ℝ) (β : ℂ) :
    ¬ PethoCharacteristicPairHyp (X - 1) (X ^ 2 + 1) α β := by
  rintro ⟨hA, -, hα1, -, -, -, -⟩
  have hroot : ((X - 1 : ℤ[X]).map (algebraMap ℤ ℂ)).eval (α : ℂ) = 0 := by
    simpa using hA.isRoot.eq_zero
  have hα_eq : α = 1 := by
    apply Complex.ofReal_injective
    simpa [sub_eq_zero] using hroot
  rw [hα_eq, abs_one] at hα1
  exact lt_irrefl 1 hα1

/-- Sharpness witness for Family (i): when `a = 0` (`b = 2, p = 1, q = 2`), `A(X) = X - 2` and
`B(X) = X^2 + 2` satisfy `a^2 - 4b^p = -8 < 0` and `|b| = 2`, but `conj β / β = -1` is a root
of unity, so `PethoCharacteristicPairHyp` fails. -/
theorem not_pethoCharacteristicPairHyp_family_one_of_a_eq_zero (α : ℝ) (β : ℂ) :
    ¬ PethoCharacteristicPairHyp (X - 2) (X ^ 2 + 2) α β := by
  rintro ⟨-, hB, -, -, -, hnot_conj, -⟩
  have hroot : ((X ^ 2 + 2 : ℤ[X]).map (algebraMap ℤ ℂ)).eval β = 0 := by
    simpa using hB.isRoot.eq_zero
  have hβsq : β ^ 2 = -2 := by
    have : β ^ 2 + 2 = 0 := by simpa using hroot
    linear_combination this
  have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at hβsq
  have hconj_sq : (starRingEnd ℂ β) ^ 2 = -2 := by
    have h0 : starRingEnd ℂ (β ^ 2) = starRingEnd ℂ (-2) := congrArg (starRingEnd ℂ) hβsq
    simpa only [map_pow, map_neg, map_ofNat] using h0
  have hquot_sq : (starRingEnd ℂ β / β) ^ 2 = 1 := by
    rw [div_pow, hconj_sq, hβsq, div_self (by norm_num)]
  exact hnot_conj (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hquot_sq⟩)

/-! ### 3. Family (ii): Depressed-Constant Cubic and Reciprocal Cubic -/

private lemma poly_three_roots_expand {R : Type*} [CommRing R] (r₁ r₂ r₃ : R) :
    (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X -
        C (r₁ * r₂ * r₃) := by
  simp only [map_add, map_mul]
  ring

private lemma cubic_vieta_of_fac {a b : ℤ} {α : ℝ} {γ : ℂ}
    (hfac : ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) :
    (α : ℂ) + γ + starRingEnd ℂ γ = -(a : ℂ) ∧
      (α : ℂ) * γ + (α : ℂ) * starRingEnd ℂ γ + γ * starRingEnd ℂ γ = (b : ℂ) ∧
      (α : ℂ) * γ * starRingEnd ℂ γ = -1 := by
  rw [poly_three_roots_expand] at hfac
  have hmap : ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      X ^ 3 + C (a : ℂ) * X ^ 2 + C (b : ℂ) * X + C 1 := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmap] at hfac
  have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hfac
  have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hfac
  have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  exact ⟨by linear_combination hc2, hc1.symm, by linear_combination hc0⟩

private lemma reciprocal_cubic_fac {a b : ℤ} {α : ℝ} {γ : ℂ}
    (hfac : ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) :
    ((X ^ 3 + C b * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (X - C ((α : ℂ)⁻¹)) * (X - C (γ⁻¹)) * (X - C (starRingEnd ℂ (γ⁻¹))) := by
  obtain ⟨hsum, hpair, hprod⟩ := cubic_vieta_of_fac hfac
  have hα0 : (α : ℂ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (by rw [hprod]; norm_num))
  have hγ0 : γ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (by rw [hprod]; norm_num))
  have hγc0 : starRingEnd ℂ γ ≠ 0 := star_ne_zero.mpr hγ0
  have hsum' : (α : ℂ)⁻¹ + γ⁻¹ + starRingEnd ℂ (γ⁻¹) = -(b : ℂ) := by
    rw [map_inv₀]
    field_simp [hα0, hγ0, hγc0]
    linear_combination hpair + (b : ℂ) * hprod
  have hpair' : (α : ℂ)⁻¹ * γ⁻¹ + (α : ℂ)⁻¹ * starRingEnd ℂ (γ⁻¹) +
      γ⁻¹ * starRingEnd ℂ (γ⁻¹) = (a : ℂ) := by
    rw [map_inv₀]
    field_simp [hα0, hγ0, hγc0]
    linear_combination hsum - (a : ℂ) * hprod
  have hprod' : (α : ℂ)⁻¹ * γ⁻¹ * starRingEnd ℂ (γ⁻¹) = -1 := by
    rw [map_inv₀]
    field_simp [hα0, hγ0, hγc0]
    linear_combination hprod
  rw [poly_three_roots_expand, hsum', hpair', hprod']
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.map_one]
  simp only [eq_intCast, map_neg, map_one]
  ring

private lemma irreducible_of_natDegree_eq_three_of_not_isRoot {f : ℚ[X]} (hf : f.natDegree = 3)
    (hroots : ∀ r : ℚ, ¬ f.IsRoot r) : Irreducible f := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hf
  refine ⟨fun hu ↦ by
    rw [Polynomial.isUnit_iff_degree_eq_zero] at hu
    simp [degree_eq_natDegree hf0, hf] at hu, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := left_ne_zero_of_mul (hab ▸ hf0)
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hab ▸ hf0)
  have hdeg : a.natDegree + b.natDegree = 3 := by
    rw [← natDegree_mul ha0 hb0, ← hab, hf]
  by_cases ha1 : a.natDegree = 0
  · left
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha0, ha1]; rfl)
  · by_cases hb1 : b.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb0, hb1]; rfl)
    · exfalso
      have hlin : a.natDegree = 1 ∨ b.natDegree = 1 := by omega
      rcases hlin with hd | hd
      · have hdeg1 : a.degree ≤ 1 := by rw [degree_eq_natDegree ha0, hd]; rfl
        have hroot : a.IsRoot (-a.coeff 0 / a.coeff 1) := by
          rw [IsRoot.def]
          conv_lhs => rw [eq_X_add_C_of_degree_le_one hdeg1]
          have hc1 : a.coeff 1 ≠ 0 := by
            rw [← hd]
            exact leadingCoeff_ne_zero.mpr ha0
          simp [eval_add, eval_mul, eval_C, eval_X]
          field_simp [hc1]
          ring
        exact hroots (-a.coeff 0 / a.coeff 1)
          (by rw [hab, IsRoot.def, eval_mul, hroot.eq_zero, zero_mul])
      · have hdeg1 : b.degree ≤ 1 := by rw [degree_eq_natDegree hb0, hd]; rfl
        have hroot : b.IsRoot (-b.coeff 0 / b.coeff 1) := by
          rw [IsRoot.def]
          conv_lhs => rw [eq_X_add_C_of_degree_le_one hdeg1]
          have hc1 : b.coeff 1 ≠ 0 := by
            rw [← hd]
            exact leadingCoeff_ne_zero.mpr hb0
          simp [eval_add, eval_mul, eval_C, eval_X]
          field_simp [hc1]
          ring
        exact hroots (-b.coeff 0 / b.coeff 1)
          (by rw [hab, IsRoot.def, eval_mul, hroot.eq_zero, mul_zero])

private lemma irreducible_reciprocal_cubic_of_gt_one {a b : ℤ} {α : ℝ} {γ : ℂ}
    (hα_gt : 1 < |α|) (hγ_im : γ.im ≠ 0)
    (hfac : ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) :
    Irreducible ((X ^ 3 + C b * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  let R₂ : ℤ[X] := X ^ 3 + C b * X ^ 2 + C a * X + 1
  have hR₂_monic : R₂.Monic := by
    dsimp only [R₂]
    monicity!
  have hR₂_deg : (R₂.map (algebraMap ℤ ℚ)).natDegree = 3 := by
    rw [hR₂_monic.natDegree_map (algebraMap ℤ ℚ)]
    dsimp only [R₂]
    compute_degree!
  refine irreducible_of_natDegree_eq_three_of_not_isRoot hR₂_deg fun r hr ↦ ?_
  have hr_eval : (R₂.map (algebraMap ℤ ℚ)).eval r = 0 := hr.eq_zero
  have hr_int : IsIntegral ℤ r := ⟨R₂, hR₂_monic, by rwa [eval₂_eq_eval_map]⟩
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
  have hm_eval : R₂.eval m = 0 := by
    apply Int.cast_injective (α := ℚ)
    have hmap : (R₂.map (algebraMap ℤ ℚ)).eval (algebraMap ℤ ℚ m) =
        algebraMap ℤ ℚ (R₂.eval m) := by
      rw [eval_map, ← Polynomial.eval₂_id]
      exact (Polynomial.hom_eval₂ R₂ (RingHom.id ℤ) (algebraMap ℤ ℚ) m).symm
    change algebraMap ℤ ℚ (R₂.eval m) = algebraMap ℤ ℚ 0
    rw [← hmap, hm, hr_eval, map_zero]
  have hm_eq : m * (m ^ 2 + b * m + a) = -1 := by
    have h0 : m ^ 3 + b * m ^ 2 + a * m + 1 = 0 := by
      simpa [R₂, eval_add, eval_mul, eval_pow, eval_X, eval_C] using hm_eval
    linear_combination h0
  have hm_unit : IsUnit m := isUnit_of_dvd_one ⟨-(m ^ 2 + b * m + a), by linear_combination hm_eq⟩
  have hm_abs : |(m : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp hm_unit with rfl | rfl <;> norm_num
  have hrfac := reciprocal_cubic_fac hfac
  have hrℂ_eval : ((X - C ((α : ℂ)⁻¹)) * (X - C (γ⁻¹)) * (X - C (starRingEnd ℂ (γ⁻¹)))).eval
      (r : ℂ) = 0 := by
    have h1 : (R₂.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) = R₂.map (algebraMap ℤ ℂ) := by
      rw [Polynomial.map_map]
      congr 1
    have h2 : (R₂.map (algebraMap ℤ ℂ)).eval (algebraMap ℚ ℂ r) =
        algebraMap ℚ ℂ ((R₂.map (algebraMap ℤ ℚ)).eval r) := by
      rw [← h1, eval_map, ← Polynomial.eval₂_id]
      exact (Polynomial.hom_eval₂ _ (RingHom.id ℚ) (algebraMap ℚ ℂ) r).symm
    rw [← hrfac]
    change (R₂.map (algebraMap ℤ ℂ)).eval (algebraMap ℚ ℂ r) = 0
    rw [h2, hr_eval, map_zero]
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hrℂ_eval
  have hγ_inv_im : (γ⁻¹).im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hγ_im) (Complex.normSq_pos.mpr
      (fun h ↦ hγ_im (by simp [h]))).ne'
  rcases hrℂ_eval with (h1 | h2) | h3
  · have hα_inv : |(α : ℝ)|⁻¹ = 1 := by
      have hre : (r : ℝ) = α⁻¹ := by
        apply Complex.ofReal_injective
        simpa using h1
      have hrm : (r : ℝ) = (m : ℝ) := by
        have hm' : (m : ℚ) = r := hm
        exact_mod_cast hm'.symm
      rw [← abs_inv, ← hre, hrm, hm_abs]
    have hα_ne : |α| ≠ 0 := by linarith
    have : |α| = 1 := by
      rw [inv_eq_one_div, div_eq_iff hα_ne, one_mul] at hα_inv
      exact hα_inv.symm
    linarith
  · exact hγ_inv_im (congrArg Complex.im h2).symm
  · exact hγ_inv_im (by
      have h3im := congrArg Complex.im h3
      simp only [Complex.conj_im] at h3im
      exact neg_eq_zero.mp h3im.symm)

/-- **Theorem 1.3 (``), part (ii)**: Let
$Q_2(X) = X^3 + aX^2 + bX + 1 \in \mathbb{Z}[X]$ have one real root $\alpha$ outside the unit
circle ($|\alpha| > 1$) and a pair of conjugate complex roots $\gamma, \bar{\gamma}$
($\mathrm{Im}(\gamma) \neq 0$), and let $P_1, P_2 \in \mathbb{Z}[X]$ be nonzero polynomials
satisfying $\overline{\lvert P_1 \rvert} < \overline{\lvert Q_2 \rvert}$ and
$\overline{\lvert P_2 \rvert} < \overline{\lvert X^3 Q_2(1/X) \rvert}$. Then
$A(X) = Q_2(X) P_1(X)$ and $B(X) = (X^3 + bX^2 + aX + 1) P_2(X)$ satisfy
`PethoCharacteristicPairHyp A B α γ⁻¹`. -/
theorem characteristicPolys_family_two {a b : ℤ} {α : ℝ} {γ : ℂ}
    (hα_gt : 1 < |α|) (hγ_im : γ.im ≠ 0)
    (hQ₂_fac : ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ)))
    {P₁ P₂ : ℤ[X]} (hP₁_ne : P₁ ≠ 0) (hP₂_ne : P₂ ≠ 0)
    (hP₁_dom : polyHouse (P₁.map (algebraMap ℤ ℂ)) <
      polyHouse ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ)))
    (hP₂_dom : polyHouse (P₂.map (algebraMap ℤ ℂ)) <
      polyHouse ((X ^ 3 + C b * X ^ 2 + C a * X + 1 : ℤ[X]).map (algebraMap ℤ ℂ))) :
    PethoCharacteristicPairHyp
      ((X ^ 3 + C a * X ^ 2 + C b * X + 1) * P₁)
      ((X ^ 3 + C b * X ^ 2 + C a * X + 1) * P₂)
      α (γ⁻¹) := by
  have hR₂Q_irred := irreducible_reciprocal_cubic_of_gt_one hα_gt hγ_im hQ₂_fac
  have hR₂_fac := reciprocal_cubic_fac hQ₂_fac
  obtain ⟨_, _, hprod⟩ := cubic_vieta_of_fac hQ₂_fac
  generalize hQ₂_def : (X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℤ[X]) = Q₂ at hQ₂_fac hP₁_dom ⊢
  generalize hR₂_def : (X ^ 3 + C b * X ^ 2 + C a * X + 1 : ℤ[X]) = R₂
    at hR₂_fac hR₂Q_irred hP₂_dom ⊢
  have hR₂_monic : R₂.Monic := by
    rw [← hR₂_def]
    monicity!
  let β : ℂ := γ⁻¹
  have hα0 : (α : ℂ) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (by rw [hprod]; norm_num))
  have hγ0 : γ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (by rw [hprod]; norm_num))
  have hβ0 : β ≠ 0 := inv_ne_zero hγ0
  have hβ_im : β.im ≠ 0 := by
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hγ_im) (Complex.normSq_pos.mpr hγ0).ne'
  have hnorm_rel : |α| * ‖γ‖ ^ 2 = 1 := by
    have hnorm := congrArg norm hprod
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      norm_neg, norm_one, mul_assoc, ← sq] at hnorm
    exact hnorm
  have hβ_sq_eq : ‖β‖ ^ 2 = |α| := by
    have hγ_ne : ‖γ‖ ≠ 0 := norm_ne_zero_iff.mpr hγ0
    rw [norm_inv, inv_pow]
    field_simp [hγ_ne]
    linarith
  have hβ_gt : 1 < ‖β‖ := by nlinarith [norm_nonneg β]
  have hγ_lt_α : ‖γ‖ < |α| := by nlinarith [norm_nonneg γ, norm_nonneg β]
  have hαinv_lt_β : ‖(α : ℂ)⁻¹‖ < ‖β‖ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    have hα_pos : 0 < |α| := by linarith
    have hinv_lt : |α|⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt
    linarith
  have hQ₂_dom : (Q₂.map (algebraMap ℤ ℂ)).IsUniqueSimpleDominantRoot (α : ℂ) := by
    rw [hQ₂_fac, mul_assoc]
    refine Polynomial.isUniqueSimpleDominantRoot_X_sub_C_mul
      (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) fun w hw ↦ ?_
    rw [mem_rootSet_complex_iff' (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C,
      mul_eq_zero, sub_eq_zero, sub_eq_zero] at hw
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hw with rfl | rfl
    · exact hγ_lt_α
    · rwa [Complex.norm_conj]
  have hR₂_pair : HasSimpleConjugateDominantPair (R₂.map (algebraMap ℤ ℂ)) β := by
    have hcomm : (X - C ((α : ℂ)⁻¹)) * (X - C β) * (X - C (starRingEnd ℂ β)) =
        (X - C β) * (X - C (starRingEnd ℂ β)) * (X - C ((α : ℂ)⁻¹)) := by ring
    rw [hR₂_fac, hcomm]
    refine hasSimpleConjugateDominantPair_quadratic_mul hβ_im (X_sub_C_ne_zero _) fun w hw ↦ ?_
    rw [mem_rootSet_complex_iff' (X_sub_C_ne_zero _), eval_sub, eval_X, eval_C, sub_eq_zero] at hw
    rwa [hw]
  have hQ₂_house : polyHouse (Q₂.map (algebraMap ℤ ℂ)) = |α| := by
    apply le_antisymm
    · rw [polyHouse_def]
      refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro x (rfl | ⟨w, hw, rfl⟩)
      · linarith
      · rw [mem_rootSet_complex_iff' hQ₂_dom.ne_zero, hQ₂_fac, eval_mul, eval_mul,
          eval_sub, eval_sub, eval_sub, eval_X, eval_C, eval_C, eval_C,
          mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hw
        rcases hw with (rfl | rfl) | rfl
        · rw [Complex.norm_real, Real.norm_eq_abs]
        · exact hγ_lt_α.le
        · rw [Complex.norm_conj]; exact hγ_lt_α.le
    · have hmem : (α : ℂ) ∈ (Q₂.map (algebraMap ℤ ℂ)).rootSet ℂ := hQ₂_dom.mem_rootSet
      simpa [Complex.norm_real, Real.norm_eq_abs] using norm_le_polyHouse hmem
  have hR₂_house : polyHouse (R₂.map (algebraMap ℤ ℂ)) = ‖β‖ := by
    apply le_antisymm
    · rw [polyHouse_def]
      refine csSup_le (Set.insert_nonempty _ _) ?_
      rintro x (rfl | ⟨w, hw, rfl⟩)
      · exact norm_nonneg β
      · rw [mem_rootSet_complex_iff' hR₂_pair.ne_zero, hR₂_fac, eval_mul, eval_mul,
          eval_sub, eval_sub, eval_sub, eval_X, eval_C, eval_C, eval_C,
          mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hw
        rcases hw with (rfl | rfl) | rfl
        · exact hαinv_lt_β.le
        · exact le_rfl
        · rw [Complex.norm_conj]
    · have hmem : β ∈ (R₂.map (algebraMap ℤ ℂ)).rootSet ℂ :=
        (mem_rootSet_complex_iff' hR₂_pair.ne_zero).mpr hR₂_pair.isRoot.eq_zero
      exact norm_le_polyHouse hmem
  have hA_dom : ((Q₂ * P₁).map (algebraMap ℤ ℂ)).IsUniqueSimpleDominantRoot (α : ℂ) := by
    rw [Polynomial.map_mul]
    refine isUniqueSimpleDominantRoot_mul_of_polyHouse_lt hQ₂_dom
      ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP₁_ne) ?_
    rw [Complex.norm_real, Real.norm_eq_abs, ← hQ₂_house]
    exact hP₁_dom
  have hB_dom : HasSimpleConjugateDominantPair ((R₂ * P₂).map (algebraMap ℤ ℂ)) β := by
    rw [Polynomial.map_mul]
    refine hasSimpleConjugateDominantPair_mul_of_polyHouse_lt hR₂_pair
      ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hP₂_ne) ?_
    rwa [hR₂_house] at hP₂_dom
  have hnot_quot : ¬ IsOfFinOrder ((α : ℂ) / β) := by
    refine not_isOfFinOrder_div_of_norm_ne hβ0 ?_
    rw [Complex.norm_real, Real.norm_eq_abs, ← hβ_sq_eq]
    nlinarith
  have hnot_conj : ¬ IsOfFinOrder (starRingEnd ℂ β / β) := by
    intro hfin
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    let R₂Q : ℚ[X] := R₂.map (algebraMap ℤ ℚ)
    have hR₂Q_monic : R₂Q.Monic := hR₂_monic.map _
    have hR₂ℂ : R₂Q.map (algebraMap ℚ ℂ) =
        (X - C ((α : ℂ)⁻¹)) * (X - C β) * (X - C (starRingEnd ℂ β)) := by
      dsimp only [R₂Q]
      rw [← hR₂_fac, Polynomial.map_map]
      congr 1
    have hR₂Q_splits : (R₂Q.map (algebraMap ℚ ℂ)).Splits := by
      rw [hR₂ℂ]
      exact Splits.mul (Splits.mul (Splits.X_sub_C _) (Splits.X_sub_C _)) (Splits.X_sub_C _)
    let L := R₂Q.SplittingField
    let φ : L →ₐ[ℚ] ℂ := Polynomial.SplittingField.lift R₂Q hR₂Q_splits
    have hL_splits : (R₂Q.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits R₂Q
    have hL_fac : R₂Q.map (algebraMap ℚ L) =
        ((R₂Q.map (algebraMap ℚ L)).roots.map fun r ↦ X - C r).prod :=
      hL_splits.eq_prod_roots_of_monic (hR₂Q_monic.map _)
    have hφ_fac : (X - C ((α : ℂ)⁻¹)) * (X - C β) * (X - C (starRingEnd ℂ β)) =
        ((R₂Q.map (algebraMap ℚ L)).roots.map fun r ↦ X - C (φ r)).prod := by
      have h1 := congrArg (Polynomial.map φ.toRingHom) hL_fac
      rw [Polynomial.map_map,
        show φ.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ ℂ from φ.comp_algebraMap,
        hR₂ℂ, Polynomial.map_multiset_prod, Multiset.map_map] at h1
      simpa [Function.comp_def, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h1
    have hex_root : ∀ z : ℂ,
        ((X - C ((α : ℂ)⁻¹)) * (X - C β) * (X - C (starRingEnd ℂ β))).eval z = 0 →
        ∃ r : L, aeval r R₂Q = 0 ∧ φ r = z := by
      intro z hz
      rw [hφ_fac, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff] at hz
      obtain ⟨p, hp, hpz⟩ := Multiset.mem_map.mp hz
      obtain ⟨r, hr_mem, rfl⟩ := Multiset.mem_map.mp hp
      have hz_eq : φ r = z := by
        simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hpz
        exact hpz.symm
      have haeval_r : aeval r R₂Q = 0 := by
        rw [aeval_def, ← eval_map]
        exact ((mem_roots (hR₂Q_monic.map _).ne_zero).mp hr_mem).eq_zero
      exact ⟨r, haeval_r, hz_eq⟩
    obtain ⟨r_α, haeval_r_α, hr_α⟩ := hex_root ((α : ℂ)⁻¹) (by simp)
    obtain ⟨r_β, haeval_r_β, hr_β⟩ := hex_root β (by simp)
    obtain ⟨r_βc, haeval_r_βc, hr_βc⟩ := hex_root (starRingEnd ℂ β) (by simp)
    have hmin_β : minpoly ℚ r_β = R₂Q :=
      (minpoly.eq_of_irreducible_of_monic hR₂Q_irred haeval_r_β hR₂Q_monic).symm
    have hmin_α : minpoly ℚ r_α = R₂Q :=
      (minpoly.eq_of_irreducible_of_monic hR₂Q_irred haeval_r_α hR₂Q_monic).symm
    have halg_β : IsAlgebraic ℚ r_β := ⟨R₂Q, hR₂Q_monic.ne_zero, haeval_r_β⟩
    let e_sub : ℚ⟮r_β⟯ ≃ₐ[ℚ] ℚ⟮r_α⟯ :=
      minpoly.algEquiv halg_β (hmin_β.trans hmin_α.symm)
    let σ : L ≃ₐ[ℚ] L := e_sub.liftNormal L
    have hσ_β : σ r_β = r_α := by
      have h1 := AlgEquiv.liftNormal_commutes e_sub L (AdjoinSimple.gen ℚ r_β)
      have h2 := minpoly.algEquiv_apply halg_β (hmin_β.trans hmin_α.symm)
      simpa [e_sub, h2] using h1
    have haeval_σ_βc : aeval (σ r_βc) R₂Q = 0 := by
      change aeval ((σ : L →ₐ[ℚ] L) r_βc) R₂Q = 0
      rw [Polynomial.aeval_algHom_apply (σ : L →ₐ[ℚ] L) r_βc R₂Q, haeval_r_βc, map_zero]
    have hφ_σ_βc_root : ((X - C ((α : ℂ)⁻¹)) * (X - C β) * (X - C (starRingEnd ℂ β))).eval
        (φ (σ r_βc)) = 0 := by
      rw [← hR₂ℂ, eval_map, ← aeval_def, Polynomial.aeval_algHom_apply φ (σ r_βc) R₂Q,
        haeval_σ_βc, map_zero]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hφ_σ_βc_root
    have hnorm_σ_βc : ‖φ (σ r_βc)‖ = ‖β‖ := by
      rcases hφ_σ_βc_root with (h1 | h2) | h3
      · exfalso
        have h_eq : σ r_βc = σ r_β := φ.injective (h1.trans (hσ_β.symm ▸ hr_α).symm)
        have hr_eq : r_βc = r_β := σ.injective h_eq
        exact hR₂_pair.ne_conj (hr_β.symm.trans ((congrArg φ hr_eq).symm.trans hr_βc))
      · rw [h2]
      · rw [h3, Complex.norm_conj]
    have hpowL : (r_βc / r_β) ^ k = 1 := by
      apply φ.injective
      change φ ((r_βc / r_β) ^ k) = φ 1
      rw [map_pow, map_div₀, map_one, hr_βc, hr_β]
      exact hpow
    have hpowL_σ : (σ r_βc / σ r_β) ^ k = 1 := by
      have h1 : σ ((r_βc / r_β) ^ k) = σ 1 := congrArg σ hpowL
      simpa using h1
    have hpowℂ : (φ (σ r_βc) * (α : ℂ)) ^ k = 1 := by
      have h1 : φ ((σ r_βc / σ r_β) ^ k) = φ 1 := congrArg φ hpowL_σ
      rw [map_pow, map_div₀, map_one, hσ_β, hr_α, div_inv_eq_mul] at h1
      exact h1
    have hnorm_pow := congrArg norm hpowℂ
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_σ_βc, norm_one] at hnorm_pow
    have hprod_gt : 1 < ‖β‖ * |α| := by nlinarith
    have hpow_gt : 1 < (‖β‖ * |α|) ^ k := one_lt_pow₀ hprod_gt hk.ne'
    linarith
  refine ⟨hA_dom, hB_dom, hα_gt, hβ_gt, hnot_quot, hnot_conj, (2 : ℚ), ?_⟩
  change Real.log |α| / Real.log ‖β‖ = ((2 : ℚ) : ℝ)
  have hlog_eq : Real.log |α| = 2 * Real.log ‖β‖ := by
    rw [← hβ_sq_eq, Real.log_pow, Nat.cast_ofNat]
  have hlogβ_ne : Real.log ‖β‖ ≠ 0 := (Real.log_pos hβ_gt).ne'
  rw [hlog_eq, Rat.cast_ofNat]
  field_simp [hlogβ_ne]

/-- **Remark 1.4**: For real coefficients $a, b \in \mathbb{R}$, the cubic $X^3 + aX^2 + bX + 1$
splits over $\mathbb{C}$ as $(X - \alpha)(X - \gamma)(X - \bar{\gamma})$ with
$\alpha \in \mathbb{R}$ and $\mathrm{Im}(\gamma) \neq 0$ if and only if its discriminant
`cubicDiscriminant a b` is negative. -/
theorem cubicDiscriminant_lt_zero_iff {a b : ℝ} :
    (∃ (α : ℝ) (γ : ℂ), γ.im ≠ 0 ∧
      ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) =
        (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) ↔
    cubicDiscriminant a b < 0 := by
  constructor
  · rintro ⟨α, γ, hγ_im, hfac⟩
    rw [poly_three_roots_expand] at hfac
    have hmap : ((X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)) =
        X ^ 3 + C (a : ℂ) * X ^ 2 + C (b : ℂ) * X + C 1 := by
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    rw [hmap] at hfac
    have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hfac
    have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hfac
    have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      at hc2 hc1 hc0
    norm_num at hc2 hc1 hc0
    have hsum : (α : ℂ) + γ + starRingEnd ℂ γ = -(a : ℂ) := by linear_combination hc2
    have hpair : (α : ℂ) * γ + (α : ℂ) * starRingEnd ℂ γ + γ * starRingEnd ℂ γ = (b : ℂ) :=
      hc1.symm
    have hprod : (α : ℂ) * γ * starRingEnd ℂ γ = -1 := by linear_combination hc0
    have hdiscℂ : (((α : ℂ) - γ) * ((α : ℂ) - starRingEnd ℂ γ) * (γ - starRingEnd ℂ γ)) ^ 2 =
        cubicDiscriminant (a : ℂ) (b : ℂ) :=
      vandermonde_sq_eq_cubicDiscriminant hsum hpair hprod
    have hprod_conj : ((α : ℂ) - γ) * ((α : ℂ) - starRingEnd ℂ γ) =
        (Complex.normSq ((α : ℂ) - γ) : ℂ) := by
      have hconj_sub : starRingEnd ℂ ((α : ℂ) - γ) = (α : ℂ) - starRingEnd ℂ γ := by simp
      rw [← hconj_sub, Complex.mul_conj]
    have hdiff_conj : γ - starRingEnd ℂ γ = 2 * (γ.im : ℂ) * Complex.I := by
      rw [Complex.sub_conj]
      push_cast
      ring
    have hvalR : (Complex.normSq ((α : ℂ) - γ)) ^ 2 * (-4 * γ.im ^ 2) = cubicDiscriminant a b := by
      apply Complex.ofReal_injective
      simp only [cubicDiscriminant_def] at hdiscℂ
      simp only [cubicDiscriminant_def, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_ofNat]
      rw [← hdiscℂ, mul_pow, hprod_conj, hdiff_conj]
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      refine (Eq.symm ?_)
      calc ((Complex.normSq ((α : ℂ) - γ) : ℂ)) ^ 2 * (2 * (γ.im : ℂ) * Complex.I) ^ 2
          = ((Complex.normSq ((α : ℂ) - γ) : ℂ)) ^ 2 * (4 * (γ.im : ℂ) ^ 2 * Complex.I ^ 2) := by
            ring
        _ = ((Complex.normSq ((α : ℂ) - γ) : ℂ)) ^ 2 * (4 * (γ.im : ℂ) ^ 2 * (-1)) := by
            rw [hI]
        _ = ((Complex.normSq ((α : ℂ) - γ) : ℂ)) ^ 2 * (-4 * (γ.im : ℂ) ^ 2) := by ring
    have hnsq_pos : 0 < Complex.normSq ((α : ℂ) - γ) := by
      refine Complex.normSq_pos.mpr fun h0 ↦ hγ_im ?_
      have him := congrArg Complex.im h0
      simpa using him
    have hsq_pos : 0 < (Complex.normSq ((α : ℂ) - γ)) ^ 2 := sq_pos_of_pos hnsq_pos
    have him_sq_pos : 0 < γ.im ^ 2 := sq_pos_of_ne_zero hγ_im
    nlinarith
  · intro hdisc
    let Q : ℂ[X] := (X ^ 3 + C a * X ^ 2 + C b * X + 1 : ℝ[X]).map (algebraMap ℝ ℂ)
    have hQ_eq : Q = X ^ 3 + C (a : ℂ) * X ^ 2 + C (b : ℂ) * X + 1 := by
      dsimp only [Q]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    have hQ_monic : Q.Monic := by
      rw [hQ_eq]
      monicity!
    have hQ_splits : Q.Splits := IsAlgClosed.splits Q
    have hQ_deg : Q.natDegree = 3 := by
      rw [hQ_eq]
      compute_degree!
    obtain ⟨r₁, hr₁⟩ := hQ_splits.exists_eval_eq_zero
      (by rw [degree_eq_natDegree hQ_monic.ne_zero, hQ_deg]; decide)
    obtain ⟨R₁, hQR₁⟩ := dvd_iff_isRoot.mpr hr₁
    have hR₁_monic : R₁.Monic :=
      (monic_X_sub_C r₁).of_mul_monic_left (hQR₁ ▸ hQ_monic)
    have hR₁_deg : R₁.natDegree = 2 := by
      have h1 : ((X - C r₁) * R₁).natDegree = 3 := hQR₁ ▸ hQ_deg
      rw [natDegree_mul (X_sub_C_ne_zero r₁) hR₁_monic.ne_zero, natDegree_X_sub_C] at h1
      omega
    obtain ⟨r₂, hr₂⟩ := (IsAlgClosed.splits R₁).exists_eval_eq_zero
      (by rw [degree_eq_natDegree hR₁_monic.ne_zero, hR₁_deg]; decide)
    obtain ⟨R₂, hR₁R₂⟩ := dvd_iff_isRoot.mpr hr₂
    have hR₂_monic : R₂.Monic :=
      (monic_X_sub_C r₂).of_mul_monic_left (hR₁R₂ ▸ hR₁_monic)
    have hR₂_deg : R₂.natDegree = 1 := by
      have h1 : ((X - C r₂) * R₂).natDegree = 2 := hR₁R₂ ▸ hR₁_deg
      rw [natDegree_mul (X_sub_C_ne_zero r₂) hR₂_monic.ne_zero, natDegree_X_sub_C] at h1
      omega
    have hR₂_eq : R₂ = X - C (-R₂.coeff 0) := by
      have hdeg1 : R₂.degree ≤ 1 := by rw [degree_eq_natDegree hR₂_monic.ne_zero, hR₂_deg]; rfl
      have hc1 : R₂.coeff 1 = 1 := by
        rw [← hR₂_deg]
        exact hR₂_monic.coeff_natDegree
      conv_lhs => rw [eq_X_add_C_of_degree_le_one hdeg1]
      rw [hc1]
      simp [sub_eq_add_neg]
    set r₃ : ℂ := -R₂.coeff 0
    have hQ_fac : Q = (X - C r₁) * (X - C r₂) * (X - C r₃) := by
      rw [hQR₁, hR₁R₂, hR₂_eq, mul_assoc]
    have hQ_vieta : r₁ + r₂ + r₃ = -(a : ℂ) ∧ r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = (b : ℂ) ∧
        r₁ * r₂ * r₃ = -1 := by
      have hfac' := hQ_fac
      rw [poly_three_roots_expand] at hfac'
      have hmap : Q = X ^ 3 + C (a : ℂ) * X ^ 2 + C (b : ℂ) * X + C 1 := by
        rw [hQ_eq, map_one]
      rw [hmap] at hfac'
      have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hfac'
      have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hfac'
      have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac'
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        at hc2 hc1 hc0
      norm_num at hc2 hc1 hc0
      exact ⟨by linear_combination hc2, hc1.symm, by linear_combination hc0⟩
    obtain ⟨hsum, hpair, hprod⟩ := hQ_vieta
    have hQ_conj_invariant : ∀ z : ℂ, Q.eval z = 0 → Q.eval (starRingEnd ℂ z) = 0 := by
      intro z hz
      rw [hQ_eq] at hz ⊢
      have hz' : z ^ 3 + (a : ℂ) * z ^ 2 + (b : ℂ) * z + 1 = 0 := by
        simpa [eval_add, eval_mul, eval_pow, eval_X, eval_C] using hz
      have h0 := congrArg (starRingEnd ℂ) hz'
      simpa [eval_add, eval_mul, eval_pow, eval_X, eval_C] using h0
    have hroot_mem : ∀ z : ℂ, Q.eval z = 0 → z = r₁ ∨ z = r₂ ∨ z = r₃ := by
      intro z hz
      rw [hQ_fac, eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_X, eval_C, eval_C, eval_C,
        mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero] at hz
      rcases hz with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    by_cases h1 : r₁.im = 0
    · by_cases h2 : r₂.im = 0
      · exfalso
        have h3 : r₃.im = 0 := by
          have him := congrArg Complex.im hsum
          simpa [h1, h2] using him
        have hr1_eq : r₁ = (r₁.re : ℂ) := Complex.ext rfl (by simp [h1])
        have hr2_eq : r₂ = (r₂.re : ℂ) := Complex.ext rfl (by simp [h2])
        have hr3_eq : r₃ = (r₃.re : ℂ) := Complex.ext rfl (by simp [h3])
        have hsumR : r₁.re + r₂.re + r₃.re = -a := by
          apply Complex.ofReal_injective
          push_cast
          rw [← hr1_eq, ← hr2_eq, ← hr3_eq]
          exact hsum
        have hpairR : r₁.re * r₂.re + r₁.re * r₃.re + r₂.re * r₃.re = b := by
          apply Complex.ofReal_injective
          push_cast
          rw [← hr1_eq, ← hr2_eq, ← hr3_eq]
          exact hpair
        have hprodR : r₁.re * r₂.re * r₃.re = -1 := by
          apply Complex.ofReal_injective
          push_cast
          rw [← hr1_eq, ← hr2_eq, ← hr3_eq]
          exact hprod
        have hv := vandermonde_sq_eq_cubicDiscriminant hsumR hpairR hprodR
        have hsq_nonneg : 0 ≤ ((r₁.re - r₂.re) * (r₁.re - r₃.re) * (r₂.re - r₃.re)) ^ 2 :=
          sq_nonneg _
        linarith
      · have hr2_Q : Q.eval r₂ = 0 := by
          rw [hQR₁, eval_mul, hr₂, mul_zero]
        have hconj2_root : Q.eval (starRingEnd ℂ r₂) = 0 := hQ_conj_invariant r₂ hr2_Q
        have hne2 : starRingEnd ℂ r₂ ≠ r₂ :=
          fun h ↦ h2 (Complex.conj_eq_iff_im.mp h)
        have hne12 : starRingEnd ℂ r₂ ≠ r₁ := by
          intro h
          have him := congrArg Complex.im h
          exact h2 (by simpa [h1] using him)
        have hr3_eq : r₃ = starRingEnd ℂ r₂ := by
          rcases hroot_mem (starRingEnd ℂ r₂) hconj2_root with ha | hb | hc
          · exact False.elim (hne12 ha)
          · exact False.elim (hne2 hb)
          · exact hc.symm
        refine ⟨r₁.re, r₂, h2, ?_⟩
        have hr1_eq : (r₁.re : ℂ) = r₁ := Complex.ext rfl (by simp [h1])
        change Q = _
        rw [hr1_eq, ← hr3_eq]
        exact hQ_fac
    · have hconj1_root : Q.eval (starRingEnd ℂ r₁) = 0 := hQ_conj_invariant r₁ hr₁
      have hne1 : starRingEnd ℂ r₁ ≠ r₁ :=
        fun h ↦ h1 (Complex.conj_eq_iff_im.mp h)
      rcases hroot_mem (starRingEnd ℂ r₁) hconj1_root with ha | hb | hc
      · exact False.elim (hne1 ha)
      · have hr3_im : r₃.im = 0 := by
          have him := congrArg Complex.im hsum
          simpa [← hb] using him
        refine ⟨r₃.re, r₁, h1, ?_⟩
        have hr3_eq : (r₃.re : ℂ) = r₃ := Complex.ext rfl (by simp [hr3_im])
        change Q = _
        rw [hr3_eq, hb]
        calc Q = (X - C r₁) * (X - C r₂) * (X - C r₃) := hQ_fac
          _ = (X - C r₃) * (X - C r₁) * (X - C r₂) := by ring
      · have hr2_im : r₂.im = 0 := by
          have him := congrArg Complex.im hsum
          simpa [← hc] using him
        refine ⟨r₂.re, r₁, h1, ?_⟩
        have hr2_eq : (r₂.re : ℂ) = r₂ := Complex.ext rfl (by simp [hr2_im])
        change Q = _
        rw [hr2_eq, hc]
        calc Q = (X - C r₁) * (X - C r₂) * (X - C r₃) := hQ_fac
          _ = (X - C r₂) * (X - C r₁) * (X - C r₃) := by ring

end Papers.arxiv_2111_11081
