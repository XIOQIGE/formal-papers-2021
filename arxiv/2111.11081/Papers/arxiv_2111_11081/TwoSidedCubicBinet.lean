module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Pethő, "Common values of a class of
   linear recurrence", arXiv:2111.11081, https://arxiv.org/abs/2111.11081. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2111_11081/README.md.
-/

public import Papers.arxiv_2111_11081.TwoSidedCubicDefs

import PaperLib.Algebra.LinearRecurrence.BinetOperator

/-!
# Backward Branch Binet Expansion and Coefficient Non-Vanishing (Section 5)

This module establishes the three-term Binet expansion and coefficient non-vanishing for the
backward branch $g(n) = f_{-n}$ ($n \ge 0$) of a two-sided cubic linear recurrence in Section 5
(`Proof of Corllary \ref{c:Bravo}`) of Attila Pethő, *"Common values of a class of linear
recurrences"*, `arXiv:2111.11081`:

1. `poly_three_roots_expand` and `cubicFwdPoly_neg_fac`: Vieta expansion and reciprocal root
   factorization $F_-(X) = (X - \gamma^{-1})(X - \overline{\gamma}^{-1})(X - \alpha^{-1})$.
2. `bwdCubic_binet_and_nonvanishing`: Establishes
   $$f_{-n} = B_1 \beta^n + \overline{B_1} \overline{\beta}^n + B_3 \alpha^{-n}$$
   for $\beta = \gamma^{-1}$, proves $B_1 \neq 0$ and $B_3 \neq 0$ from the
   $\mathbb{Q}$-irreducibility of $F(X) = X^3 - aX^2 - bX - 1$ and $F_-(X) = X^3 + bX^2 + aX - 1$,
   and proves algebraicity of $B_1$ and $B_3$ over $\mathbb{Q}$.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Polynomial Topology NumberField IntermediateField

namespace Papers.arxiv_2111_11081

/-! ### 1. Vieta Expansion and Reciprocal Cubic Factorization -/

lemma poly_three_roots_expand (r₁ r₂ r₃ : ℂ) :
    (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 +
        C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X - C (r₁ * r₂ * r₃) := by
  simp only [map_add, map_mul]
  ring

lemma cubicFwdPoly_neg_fac {a b : ℤ} {α : ℝ} {γ : ℂ}
    (hα_pos : 0 < α) (hγ_im : γ.im ≠ 0)
    (hfac : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) :
    ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ)) =
      (X - C (γ⁻¹)) * (X - C (starRingEnd ℂ (γ⁻¹))) * (X - C ((α : ℂ)⁻¹)) := by
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ_im (by simp [h0])
  have hγc0 : starRingEnd ℂ γ ≠ 0 := by simp [hγ0]
  have hden0 : (α : ℂ) * γ * starRingEnd ℂ γ ≠ 0 := mul_ne_zero (mul_ne_zero hα0 hγ0) hγc0
  have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac
  have hmapF0 : (((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).coeff 0) = -1 := by
    rw [cubicFwdPoly_def]
    simp
  rw [hmapF0, poly_three_roots_expand] at hc0
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc0
  norm_num at hc0
  have hvieta := hfac
  rw [poly_three_roots_expand] at hvieta
  have hmapF : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
      X ^ 3 - C (a : ℂ) * X ^ 2 - C (b : ℂ) * X - C 1 := by
    rw [cubicFwdPoly_def]
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmapF] at hvieta
  have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hvieta
  have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) hvieta
  simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    at hc2 hc1
  norm_num at hc2 hc1
  have hmapFm : ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ)) =
      X ^ 3 + C (b : ℂ) * X ^ 2 + C (a : ℂ) * X - C 1 := by
    rw [cubicFwdPoly_def]
    simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
  rw [hmapFm, poly_three_roots_expand]
  have hprod_ℂ : (α : ℂ) * γ * starRingEnd ℂ γ = 1 := by linear_combination -hc0
  ext k
  rcases k with _ | _ | _ | _ | k
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      map_inv₀]
    norm_num
    apply mul_right_cancel₀ hden0
    calc (1 : ℂ) * ((α : ℂ) * γ * starRingEnd ℂ γ)
        = (α : ℂ) * γ * starRingEnd ℂ γ := one_mul _
      _ = 1 := hprod_ℂ
      _ = (γ⁻¹ * (starRingEnd ℂ γ)⁻¹ * (α : ℂ)⁻¹) * ((α : ℂ) * γ * starRingEnd ℂ γ) := by
          field_simp [hα0, hγ0, hγc0]
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      map_inv₀]
    norm_num
    apply mul_right_cancel₀ hden0
    have hmul : (γ⁻¹ * (starRingEnd ℂ γ)⁻¹ + γ⁻¹ * (α : ℂ)⁻¹ + (starRingEnd ℂ γ)⁻¹ * (α : ℂ)⁻¹) *
        ((α : ℂ) * γ * starRingEnd ℂ γ) = (α : ℂ) + γ + starRingEnd ℂ γ := by
      field_simp [hα0, hγ0, hγc0]
      ring
    rw [hmul, hprod_ℂ, mul_one]
    linear_combination -hc2
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      map_inv₀]
    norm_num
    apply mul_right_cancel₀ hden0
    have hmul : (-(α : ℂ)⁻¹ + (-(starRingEnd ℂ γ)⁻¹ + -γ⁻¹)) * ((α : ℂ) * γ * starRingEnd ℂ γ) =
        -(γ * starRingEnd ℂ γ + (α : ℂ) * starRingEnd ℂ γ + (α : ℂ) * γ) := by
      field_simp [hα0, hγ0, hγc0]
      ring
    rw [hmul, hprod_ℂ, mul_one]
    linear_combination -hc1
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  · simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num

/-! ### 2. Binet Expansion and Non-Vanishing Coefficients for the Backward Branch -/

/-- Three-term Binet expansion and non-vanishing/algebraicity of the coefficients for the
backward branch $g(n) = f_{-n}$ ($n \ge 0$). -/
lemma bwdCubic_binet_and_nonvanishing {a b f₀ f₁ f₂ : ℤ}
    (hdisc : cubicDiscriminant a (-b) < 0) (hab : a + b ≠ 0)
    (hf_ne : f₀ ≠ 0 ∨ f₁ ≠ 0 ∨ f₂ ≠ 0)
    {α : ℝ} {γ : ℂ} (hα_gt : 1 < α) (hγ_im : γ.im ≠ 0)
    (hfac : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)) =
      (X - C (α : ℂ)) * (X - C γ) * (X - C (starRingEnd ℂ γ))) :
    ∃ (B₁ : ℂ) (B₃ : ℝ),
      B₁ ≠ 0 ∧ B₃ ≠ 0 ∧
      IsAlgebraic ℚ B₁ ∧ IsAlgebraic ℚ (B₃ : ℂ) ∧
      ∀ n : ℕ,
        (twoSidedCubicSeq a b f₀ f₁ f₂ (-(n : ℤ)) : ℂ) =
          B₁ * (γ⁻¹) ^ n + starRingEnd ℂ B₁ * (starRingEnd ℂ (γ⁻¹)) ^ n +
            (B₃ : ℂ) * ((α : ℂ)⁻¹) ^ n := by
  let g : ℕ → ℤ := fun n ↦ twoSidedCubicSeq a b f₀ f₁ f₂ (-(n : ℤ))
  have hg_step : ∀ n : ℕ, g (n + 3) = (-b) * g (n + 2) + (-a) * g (n + 1) + g n := by
    intro n
    dsimp only [g]
    have h1 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ ((n + 3 : ℕ) : ℤ)
    have h2 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ ((n + 2 : ℕ) : ℤ)
    have h3 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ ((n + 1 : ℕ) : ℤ)
    have h4 := twoSidedCubicSeq_neg_eq a b f₀ f₁ f₂ (n : ℤ)
    rw [h1, h2, h3, h4]
    exact twoSidedCubicSeq_add_three (-b) (-a) f₀
      (twoSidedCubicSeq a b f₀ f₁ f₂ (-1)) (twoSidedCubicSeq a b f₀ f₁ f₂ (-2)) n
  have hg_sol : (LinearRecurrence.ofMonic (cubicFwdPoly (-b) (-a))).IsSolution g :=
    isSolution_cubicFwdPoly_of_step hg_step
  have hg_ne : g ≠ 0 := by
    intro h0
    have hg0 : f₀ = 0 := congrFun h0 0
    have hg1 : twoSidedCubicSeq a b f₀ f₁ f₂ (-1) = 0 := congrFun h0 1
    have hg2 : twoSidedCubicSeq a b f₀ f₁ f₂ (-2) = 0 := congrFun h0 2
    have hstep1 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-1)
    have hstep2 := twoSidedCubicSeq_int_step a b f₀ f₁ f₂ (-2)
    change f₂ = a * f₁ + b * f₀ + twoSidedCubicSeq a b f₀ f₁ f₂ (-1) at hstep1
    change f₁ = a * f₀ + b * twoSidedCubicSeq a b f₀ f₁ f₂ (-1) +
      twoSidedCubicSeq a b f₀ f₁ f₂ (-2) at hstep2
    rw [hg0] at hg1 hg2 hstep1 hstep2
    rw [hg1] at hstep1 hstep2
    rw [hg2] at hstep2
    simp only [mul_zero, add_zero] at hstep1 hstep2
    rw [hstep2, mul_zero] at hstep1
    rcases hf_ne with h | h | h
    · exact h hg0
    · exact h hstep2
    · exact h hstep1
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hγ0 : γ ≠ 0 := fun h0 ↦ hγ_im (by simp [h0])
  have hγc0 : starRingEnd ℂ γ ≠ 0 := by simp [hγ0]
  have hprod_rel : α * ‖γ‖ ^ 2 = 1 := by
    have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac
    have hmapF0 : (((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).coeff 0) = -1 := by
      rw [cubicFwdPoly_def]
      simp
    rw [hmapF0, poly_three_roots_expand] at hc0
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] at hc0
    norm_num at hc0
    apply Complex.ofReal_injective
    have hconj : (γ * starRingEnd ℂ γ : ℂ) = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_one, ← hconj]
    linear_combination -hc0
  let β : ℂ := γ⁻¹
  have hβ_im : β.im ≠ 0 := by
    dsimp only [β]
    rw [Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hγ_im) (Complex.normSq_pos.mpr hγ0).ne'
  have hβ_ne_conj : β ≠ starRingEnd ℂ β := fun h ↦ hβ_im (Complex.conj_eq_iff_im.mp h.symm)
  have hβ_gt : 1 < ‖β‖ := by
    dsimp only [β]
    rw [norm_inv, ← one_div]
    have hγ_lt1 : ‖γ‖ < 1 := by
      have : ‖γ‖ ^ 2 < 1 := by nlinarith [norm_nonneg γ]
      nlinarith [norm_nonneg γ]
    exact one_lt_one_div (norm_pos_iff.mpr hγ0) hγ_lt1
  have hF_minus_fac :
      ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ)) =
        (X - C β) * (X - C (starRingEnd ℂ β)) * (X - C ((α : ℂ)⁻¹)) :=
    cubicFwdPoly_neg_fac hα_pos hγ_im hfac
  let Eℂ : LinearRecurrence ℂ :=
    LinearRecurrence.ofMonic ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ))
  have hE_order : Eℂ.order = 3 := by
    dsimp only [Eℂ]
    rw [cubicFwdPoly_def]
    rw [LinearRecurrence.ofMonic_order]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_one]
    compute_degree!
  have hE_char : Eℂ.charPoly = (X - C β) * (X - C (starRingEnd ℂ β)) * (X - C ((α : ℂ)⁻¹)) := by
    rw [LinearRecurrence.charPoly_ofMonic ((cubicFwdPoly_monic (-b) (-a)).map _), hF_minus_fac]
  let lam : Fin Eℂ.order → ℂ := fun i ↦
    match i.val with
    | 0 => β
    | 1 => starRingEnd ℂ β
    | _ => (α : ℂ)⁻¹
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    ext
    have hi := i.isLt
    have hj := j.isLt
    have hα_inv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt
    have hβ_norm : ‖β‖ = ‖γ‖⁻¹ := norm_inv γ
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h0 | h1 | h2 <;>
      rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with k0 | k1 | k2
    · omega
    · exfalso; simp only [lam, h0, k1] at hij; exact hβ_ne_conj hij
    · exfalso; simp only [lam, h0, k2] at hij
      have hnorm := congrArg norm hij
      simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hnorm
      linarith
    · exfalso; simp only [lam, h1, k0] at hij; exact hβ_ne_conj hij.symm
    · omega
    · exfalso; simp only [lam, h1, k2] at hij
      have hnorm := congrArg norm hij
      simp only [Complex.norm_conj, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
        at hnorm
      linarith
    · exfalso; simp only [lam, h2, k0] at hij
      have hnorm := congrArg norm hij
      simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hnorm
      linarith
    · exfalso; simp only [lam, h2, k1] at hij
      have hnorm := congrArg norm hij
      simp only [Complex.norm_conj, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
        at hnorm
      linarith
    · omega
  have hchar_prod : Eℂ.charPoly = ∏ j : Fin Eℂ.order, (X - C (lam j)) := by
    rw [hE_char]
    have huniv : (Finset.univ : Finset (Fin Eℂ.order)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have := x.isLt
      omega
    rw [huniv, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton]
    simp only [lam, mul_assoc]
  have hgℂ_sol : Eℂ.IsSolution (fun n ↦ (g n : ℂ)) := by
    have h1 := hg_sol.map (algebraMap ℤ ℂ)
    have hrec : (LinearRecurrence.ofMonic (cubicFwdPoly (-b) (-a))).map (algebraMap ℤ ℂ) = Eℂ := by
      rw [← LinearRecurrence.ofMonic_charPoly (R := ℂ)
        ((LinearRecurrence.ofMonic (cubicFwdPoly (-b) (-a))).map _),
        LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_ofMonic (cubicFwdPoly_monic _ _)]
    rwa [hrec] at h1
  obtain ⟨A_vec, hA_binet, _⟩ :=
    LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod hlam_inj hchar_prod hgℂ_sol
  let B₁ : ℂ := A_vec ⟨0, by omega⟩
  let B₂ : ℂ := A_vec ⟨1, by omega⟩
  let B₃ℂ : ℂ := A_vec ⟨2, by omega⟩
  have hbinet_raw : ∀ n : ℕ,
      (g n : ℂ) = B₁ * β ^ n + B₂ * (starRingEnd ℂ β) ^ n + B₃ℂ * ((α : ℂ)⁻¹) ^ n := by
    intro n
    rw [hA_binet n, LinearRecurrence.binetSeq_apply]
    have huniv : (Finset.univ : Finset (Fin Eℂ.order)) =
        {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
      have := x.isLt
      omega
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
    simp only [lam, B₁, B₂, B₃ℂ, add_assoc]
  have hconj_uniq :
      (fun i : Fin Eℂ.order ↦ starRingEnd ℂ (A_vec i)) =
        fun i ↦ match i.val with | 0 => B₂ | 1 => B₁ | _ => B₃ℂ := by
    let A_conj : Fin Eℂ.order → ℂ := fun i ↦
      match i.val with
      | 0 => starRingEnd ℂ B₂
      | 1 => starRingEnd ℂ B₁
      | _ => starRingEnd ℂ B₃ℂ
    have hbinet_conj : ∀ n : ℕ,
        (g n : ℂ) = LinearRecurrence.binetSeq A_conj lam n := by
      intro n
      have h0 := congrArg (starRingEnd ℂ) (hbinet_raw n)
      simp only [map_intCast, map_add, map_mul, map_pow, Complex.conj_conj, map_inv₀,
        Complex.conj_ofReal] at h0
      rw [h0, LinearRecurrence.binetSeq_apply]
      have huniv : (Finset.univ : Finset (Fin Eℂ.order)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        have := x.isLt
        omega
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [lam, A_conj]
      ring
    obtain ⟨_, _, huniq⟩ :=
      LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod hlam_inj hchar_prod hgℂ_sol
    have heq := (huniq A_vec hA_binet).trans (huniq A_conj hbinet_conj).symm
    ext i
    have hi := i.isLt
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h0 | h1 | h2
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi_eq]
      simpa [A_conj] using congrArg (starRingEnd ℂ) (congrFun heq ⟨0, by omega⟩)
    · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext h1
      rw [hi_eq]
      simpa [A_conj] using congrArg (starRingEnd ℂ) (congrFun heq ⟨1, by omega⟩)
    · have hi_eq : i = ⟨2, by omega⟩ := Fin.ext h2
      rw [hi_eq]
      simpa [A_conj] using congrArg (starRingEnd ℂ) (congrFun heq ⟨2, by omega⟩)
  have hB₂_eq : B₂ = starRingEnd ℂ B₁ := by
    have := congrFun hconj_uniq ⟨0, by omega⟩
    simpa [B₁] using this.symm
  have hB₃_real : B₃ℂ = (B₃ℂ.re : ℂ) := by
    have := congrFun hconj_uniq ⟨2, by omega⟩
    dsimp [B₃ℂ] at this ⊢
    exact Complex.ext rfl (by
      have him := congrArg Complex.im this
      simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
      linarith)
  have hFm_irred : Irreducible ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℚ)) := by
    have hdisc_sym : cubicDiscriminant (-b) (-(-a)) < 0 := by
      simp only [cubicDiscriminant_def] at hdisc ⊢
      linarith
    exact irreducible_cubicFwdPoly_rat hdisc_sym (by omega)
  have hB₁_ne : B₁ ≠ 0 := by
    intro hB10
    have hB20 : B₂ = 0 := by rw [hB₂_eq, hB10, map_zero]
    have hg0_ne : g 0 ≠ 0 := by
      intro hg0
      have hB30 : B₃ℂ = 0 := by
        have h0 := hbinet_raw 0
        rw [hg0, hB10, hB20] at h0
        simpa using h0.symm
      apply hg_ne
      ext n
      apply Int.cast_injective (α := ℂ)
      rw [Pi.zero_apply, Int.cast_zero, hbinet_raw n, hB10, hB20, hB30]
      ring
    let q_root : ℚ := (g 1 : ℚ) / (g 0 : ℚ)
    have hq_root_eq : (q_root : ℂ) = (α : ℂ)⁻¹ := by
      have hg0ℂ : ((g 0 : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hg0_ne
      have h0 := hbinet_raw 0
      have h1 := hbinet_raw 1
      rw [hB10, hB20] at h0 h1
      dsimp only [q_root]
      push_cast
      rw [div_eq_iff hg0ℂ, h0, h1]
      ring
    have hsol1 :
        (LinearRecurrence.ofMonic (X - C (q_root : ℂ))).IsSolution (fun n ↦ (g n : ℂ)) := by
      rw [LinearRecurrence.isSolution_ofMonic_iff (monic_X_sub_C _)]
      ext n
      simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, LinearMap.funLeft_apply,
        Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply]
      rw [hbinet_raw (n + 1), hbinet_raw n, hB10, hB20, hq_root_eq]
      ring
    have hβ_rootFm : ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ)).IsRoot β := by
      rw [IsRoot.def, hF_minus_fac]
      simp
    have hβ_alg : IsAlgebraic ℚ β := by
      refine ⟨(cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℚ),
        ((cubicFwdPoly_monic (-b) (-a)).map _).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
      rw [hcomp]
      exact hβ_rootFm.eq_zero
    have hβ_min := isRoot_minCharPoly_of_irreducible_of_ne_zero
      (cubicFwdPoly_monic (-b) (-a)) hFm_irred hg_ne hg_sol hβ_rootFm
    have hdvd : LinearRecurrence.minCharPoly (fun n ↦ (g n : ℚ)) ∣
        (X - C q_root) := by
      rw [← LinearRecurrence.charPoly_ofMonic (monic_X_sub_C q_root)]
      refine (LinearRecurrence.minCharPoly_dvd_charPoly_iff
        (LinearRecurrence.ofMonic (X - C q_root)) (fun n ↦ (g n : ℚ))).mpr ?_
      rw [LinearRecurrence.isSolution_ofMonic_iff (monic_X_sub_C _)]
      ext n
      apply (algebraMap ℚ ℂ).injective
      have hsol1_eq :=
        (LinearRecurrence.isSolution_ofMonic_iff (monic_X_sub_C (q_root : ℂ))).mp hsol1
      have := congrFun hsol1_eq n
      simpa [LinearMap.funLeft_apply] using this
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd (X_sub_C_ne_zero _)
    have hdeg_x : (X - C q_root).natDegree = 1 := Polynomial.natDegree_X_sub_C q_root
    have hdvd_β_min : minpoly ℚ β ∣ LinearRecurrence.minCharPoly (fun n ↦ (g n : ℚ)) := by
      refine minpoly.dvd ℚ β ?_
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact hβ_min.eq_zero
    have hdvd_β_fm : minpoly ℚ β ∣ (cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℚ) := by
      refine minpoly.dvd ℚ β ?_
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
      rw [hcomp]
      exact hβ_rootFm.eq_zero
    have hdvd_sym := (minpoly.irreducible hβ_alg.isIntegral).dvd_symm hFm_irred hdvd_β_fm
    have hdeg_ge1 :=
      Polynomial.natDegree_le_of_dvd hdvd_sym (minpoly.monic hβ_alg.isIntegral).ne_zero
    have hdeg_ge2 := Polynomial.natDegree_le_of_dvd hdvd_β_min
      (LinearRecurrence.monic_minCharPoly (hg_sol.map (algebraMap ℤ ℚ)).isCFinite).ne_zero
    have hdeg3 : ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℚ)).natDegree = 3 := by
      rw [cubicFwdPoly_def]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_one]
      compute_degree!
    omega
  have hB₃_ne : B₃ℂ.re ≠ 0 := by
    intro hB30
    have hB3ℂ0 : B₃ℂ = 0 := by rw [hB₃_real, hB30]; simp
    have hquad_ann : ∀ n : ℕ,
        (g (n + 2) : ℂ) - (β + starRingEnd ℂ β) * (g (n + 1) : ℂ) +
          (β * starRingEnd ℂ β) * (g n : ℂ) = 0 := by
      intro n
      rw [hbinet_raw (n + 2), hbinet_raw (n + 1), hbinet_raw n, hB3ℂ0]
      ring
    have hsum_rel : β + starRingEnd ℂ β = -(b : ℂ) - (α : ℂ)⁻¹ := by
      have hvieta := hF_minus_fac
      rw [poly_three_roots_expand] at hvieta
      have hmapFm : ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ)) =
          X ^ 3 + C (b : ℂ) * X ^ 2 + C (a : ℂ) * X - C 1 := by
        rw [cubicFwdPoly_def]
        simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
      rw [hmapFm] at hvieta
      have hc2 := congrArg (fun P : ℂ[X] ↦ P.coeff 2) hvieta
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        at hc2
      norm_num at hc2
      linear_combination hc2
    have hprod_relℂ : β * starRingEnd ℂ β = (α : ℂ) := by
      have hc0 := congrArg (fun P : ℂ[X] ↦ P.coeff 0) hfac
      have hmapF0 : (((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).coeff 0) = -1 := by
        rw [cubicFwdPoly_def]
        simp
      rw [hmapF0, poly_three_roots_expand] at hc0
      simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
        at hc0
      norm_num at hc0
      have hprod_ℂ : (α : ℂ) * γ * starRingEnd ℂ γ = 1 := by linear_combination -hc0
      dsimp only [β]
      rw [map_inv₀, ← mul_inv]
      apply mul_right_cancel₀ (mul_ne_zero hγ0 hγc0)
      calc (γ * starRingEnd ℂ γ)⁻¹ * (γ * starRingEnd ℂ γ)
          = 1 := inv_mul_cancel₀ (mul_ne_zero hγ0 hγc0)
        _ = (α : ℂ) * (γ * starRingEnd ℂ γ) := by linear_combination -hprod_ℂ
    have hα_quad : (α : ℂ) * (g 2 : ℂ) + ((b : ℂ) * (α : ℂ) + 1) * (g 1 : ℂ) +
        (α : ℂ) ^ 2 * (g 0 : ℂ) = 0 := by
      have h0 := hquad_ann 0
      rw [hsum_rel, hprod_relℂ] at h0
      have h1 := congrArg ((α : ℂ) * ·) h0
      field_simp [hα0] at h1
      linear_combination h1
    have hα_rootF : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).IsRoot (α : ℂ) := by
      rw [IsRoot.def, hfac]
      simp
    have hα_alg : IsAlgebraic ℚ (α : ℂ) := by
      refine ⟨(cubicFwdPoly a b).map (algebraMap ℤ ℚ), ((cubicFwdPoly_monic a b).map _).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
      rw [hcomp]
      exact hα_rootF.eq_zero
    have hF_irred := irreducible_cubicFwdPoly_rat hdisc hab
    have hdvd_α : minpoly ℚ (α : ℂ) ∣ (cubicFwdPoly a b).map (algebraMap ℤ ℚ) := by
      refine minpoly.dvd ℚ (α : ℂ) ?_
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
      rw [hcomp]
      exact hα_rootF.eq_zero
    let Q_ann : ℚ[X] :=
      C (g 0 : ℚ) * X ^ 2 + (C (g 2 : ℚ) + C (b : ℚ) * C (g 1 : ℚ)) * X + C (g 1 : ℚ)
    have hQ_eval_α : Polynomial.aeval (α : ℂ) Q_ann = 0 := by
      dsimp only [Q_ann]
      simp only [aeval_add, aeval_mul, aeval_X_pow, aeval_X, map_intCast]
      linear_combination hα_quad
    have hdvd_min_Q : minpoly ℚ (α : ℂ) ∣ Q_ann := minpoly.dvd ℚ (α : ℂ) hQ_eval_α
    have hdvd_Q : (cubicFwdPoly a b).map (algebraMap ℤ ℚ) ∣ Q_ann := by
      have hdvd_sym := (minpoly.irreducible hα_alg.isIntegral).dvd_symm hF_irred hdvd_α
      exact hdvd_sym.trans hdvd_min_Q
    have hQ0 : Q_ann = 0 := by
      by_contra hne
      have hdeg := Polynomial.natDegree_le_of_dvd hdvd_Q hne
      have hdeg3 : ((cubicFwdPoly a b).map (algebraMap ℤ ℚ)).natDegree = 3 := by
        rw [cubicFwdPoly_def]
        simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_C, Polynomial.map_one]
        compute_degree!
      have hdeg2 : Q_ann.natDegree ≤ 2 := by
        dsimp only [Q_ann]
        compute_degree!
      omega
    have hg1_zero : g 1 = 0 := by
      have hev0 : ((g 1 : ℚ)) = 0 := by
        simpa [Q_ann] using congrArg (Polynomial.eval (0 : ℚ)) hQ0
      exact Int.cast_eq_zero.mp hev0
    have hg0_zero : g 0 = 0 := by
      have hev1 := congrArg (Polynomial.eval (1 : ℚ)) hQ0
      have hevm1 := congrArg (Polynomial.eval (-1 : ℚ)) hQ0
      simp [Q_ann, hg1_zero] at hev1 hevm1
      have h0 : ((g 0 : ℚ)) = 0 := by linarith
      exact Int.cast_eq_zero.mp h0
    have hg2_zero : g 2 = 0 := by
      have hev1 : ((g 2 : ℚ)) = 0 := by
        simpa [Q_ann, hg0_zero, hg1_zero] using congrArg (Polynomial.eval (1 : ℚ)) hQ0
      exact Int.cast_eq_zero.mp hev1
    apply hg_ne
    ext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | _ | m
      · exact hg0_zero
      · exact hg1_zero
      · exact hg2_zero
      · have hstep := hg_step m
        rw [ih m (by omega), ih (m + 1) (by omega), ih (m + 2) (by omega)] at hstep
        simpa using hstep
  have hB_alg : IsAlgebraic ℚ B₁ ∧ IsAlgebraic ℚ B₃ℂ := by
    have hβ_rootFm : ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℂ)).IsRoot β := by
      rw [IsRoot.def, hF_minus_fac]
      simp
    have hβ_alg : IsAlgebraic ℚ β := by
      refine ⟨(cubicFwdPoly (-b) (-a)).map (algebraMap ℤ ℚ),
        ((cubicFwdPoly_monic (-b) (-a)).map _).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
      rw [hcomp]
      exact hβ_rootFm.eq_zero
    have hα_rootF : ((cubicFwdPoly a b).map (algebraMap ℤ ℂ)).IsRoot (α : ℂ) := by
      rw [IsRoot.def, hfac]
      simp
    have hα_alg : IsAlgebraic ℚ (α : ℂ) := by
      refine ⟨(cubicFwdPoly a b).map (algebraMap ℤ ℚ), ((cubicFwdPoly_monic a b).map _).ne_zero, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := RingHom.ext_int _ _
      rw [hcomp]
      exact hα_rootF.eq_zero
    let L : IntermediateField ℚ ℂ :=
      IntermediateField.adjoin ℚ ({β, starRingEnd ℂ β, (α : ℂ)} : Set ℂ)
    have hfin_L : FiniteDimensional ℚ L := by
      refine IntermediateField.finiteDimensional_adjoin fun x hx ↦ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hβ_alg.isIntegral
      · exact (isAlgebraic_starRingEnd hβ_alg).isIntegral
      · exact hα_alg.isIntegral
    have halg_L : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
    let EL : LinearRecurrence L :=
      LinearRecurrence.ofMonic ((cubicFwdPoly (-b) (-a)).map (algebraMap ℤ L))
    have hEL_order : EL.order = 3 := by
      dsimp only [EL]
      rw [LinearRecurrence.ofMonic_order]
      rw [cubicFwdPoly_def]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_C, Polynomial.map_one]
      compute_degree!
    have hβL : β ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hβcL : starRingEnd ℂ β ∈ L := IntermediateField.subset_adjoin ℚ _ (by simp)
    have hαinvL : (α : ℂ)⁻¹ ∈ L := L.inv_mem (IntermediateField.subset_adjoin ℚ _ (by simp))
    let lamL : Fin EL.order → L := fun i ↦
      match i.val with
      | 0 => ⟨β, hβL⟩
      | 1 => ⟨starRingEnd ℂ β, hβcL⟩
      | _ => ⟨(α : ℂ)⁻¹, hαinvL⟩
    have hlamL_inj : Function.Injective lamL := by
      intro i j hij
      ext
      have hval := congrArg Subtype.val hij
      have hi : i.val < 3 := hEL_order ▸ i.isLt
      have hj : j.val < 3 := hEL_order ▸ j.isLt
      have hα_inv_lt : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα_gt
      have hβ_norm : ‖β‖ = ‖γ‖⁻¹ := norm_inv γ
      rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h0 | h1 | h2 <;>
        rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with k0 | k1 | k2
      · omega
      · exfalso; simp only [lamL, h0, k1] at hval; exact hβ_ne_conj hval
      · exfalso; simp only [lamL, h0, k2] at hval
        have hnorm := congrArg norm hval
        simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hnorm
        linarith
      · exfalso; simp only [lamL, h1, k0] at hval; exact hβ_ne_conj hval.symm
      · omega
      · exfalso; simp only [lamL, h1, k2] at hval
        have hnorm := congrArg norm hval
        simp only [Complex.norm_conj, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
          at hnorm
        linarith
      · exfalso; simp only [lamL, h2, k0] at hval
        have hnorm := congrArg norm hval
        simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le] at hnorm
        linarith
      · exfalso; simp only [lamL, h2, k1] at hval
        have hnorm := congrArg norm hval
        simp only [Complex.norm_conj, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα_pos.le]
          at hnorm
        linarith
      · omega
    have hEL_char : EL.charPoly = ∏ j : Fin EL.order, (X - C (lamL j)) := by
      rw [LinearRecurrence.charPoly_ofMonic ((cubicFwdPoly_monic (-b) (-a)).map _)]
      apply Polynomial.map_injective (L.val : L →+* ℂ) Subtype.val_injective
      rw [Polynomial.map_map, Polynomial.map_prod]
      have hcomp : (L.val : L →+* ℂ).comp (algebraMap ℤ L) = algebraMap ℤ ℂ := RingHom.ext_int _ _
      rw [hcomp, hF_minus_fac]
      have huniv : (Finset.univ : Finset (Fin EL.order)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext x
        have hx : x.val < 3 := hEL_order ▸ x.isLt
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        omega
      rw [huniv, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
        Finset.prod_singleton]
      simp [lamL, mul_assoc]
    have hgL_sol : EL.IsSolution (fun n ↦ (g n : L)) := by
      have h1 := hg_sol.map (algebraMap ℤ L)
      have hrec :
          (LinearRecurrence.ofMonic (cubicFwdPoly (-b) (-a))).map (algebraMap ℤ L) = EL := by
        rw [← LinearRecurrence.ofMonic_charPoly (R := L)
          ((LinearRecurrence.ofMonic (cubicFwdPoly (-b) (-a))).map _),
          LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_ofMonic (cubicFwdPoly_monic _ _)]
      rwa [hrec] at h1
    obtain ⟨AL, hAL, _⟩ :=
      LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod hlamL_inj hEL_char hgL_sol
    let A_from_L : Fin Eℂ.order → ℂ := fun j ↦
      (AL ⟨j.val, hEL_order.symm ▸ (hE_order ▸ j.isLt)⟩ : ℂ)
    have hAL_push : ∀ n : ℕ,
        (g n : ℂ) = LinearRecurrence.binetSeq A_from_L lam n := by
      intro n
      have h1 := congrArg L.val (hAL n)
      simp only [map_intCast, LinearRecurrence.binetSeq_apply, map_sum, map_mul, map_pow] at h1
      rw [h1, LinearRecurrence.binetSeq_apply]
      have hunivL : (Finset.univ : Finset (Fin EL.order)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext x
        have hx : x.val < 3 := hEL_order ▸ x.isLt
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        omega
      have hunivℂ : (Finset.univ : Finset (Fin Eℂ.order)) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
        have := x.isLt
        omega
      rw [hunivL, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
        hunivℂ, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [lamL, A_from_L, lam]
    obtain ⟨_, _, huniq⟩ :=
      LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod hlam_inj hchar_prod hgℂ_sol
    have heq_vecs := (huniq A_vec hA_binet).trans (huniq A_from_L hAL_push).symm
    have hB1_mem : B₁ ∈ L := by
      have h := congrFun heq_vecs ⟨0, by omega⟩
      dsimp only [B₁]
      rw [h]
      exact (AL _).2
    have hB3_mem : B₃ℂ ∈ L := by
      have h := congrFun heq_vecs ⟨2, by omega⟩
      dsimp only [B₃ℂ]
      rw [h]
      exact (AL _).2
    exact ⟨(Algebra.IsAlgebraic.isAlgebraic (⟨B₁, hB1_mem⟩ : L)).algebraMap,
      (Algebra.IsAlgebraic.isAlgebraic (⟨B₃ℂ, hB3_mem⟩ : L)).algebraMap⟩
  refine ⟨B₁, B₃ℂ.re, hB₁_ne, hB₃_ne, hB_alg.1, hB₃_real ▸ hB_alg.2, fun n ↦ ?_⟩
  have h := hbinet_raw n
  rw [hB₂_eq, hB₃_real] at h
  exact h

end Papers.arxiv_2111_11081
