module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Brustenga i Moncusí, Shreedevi K.
   Masuti, "The Waring rank of binary binomial forms", arXiv:2106.15658,
   https://arxiv.org/abs/2106.15658, DOI: https://doi.org/10.2140/pjm.2021.313.327. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_15658.Apolarity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic

import Papers.arxiv_2106_15658.BinomialRank
import Papers.arxiv_2106_15658.HyperbolicRealRank
import Papers.arxiv_2106_15658.RealBinomialBounds
import Papers.arxiv_2106_15658.Sylvester

/-!
# Real vs. Complex Waring Rank Examples and Boundary Counterexamples

Comparison of complex and real Waring ranks for binary binomial and coordinate-equivalent forms,
together with sharp boundary counterexamples for two omitted side conditions in the source paper:
1. **First comparison (`\label{exm:real-vs-complex-1st}`)**: `x^r y^r (x ± y)` (`r ≥ 1`) has
   complex Waring rank `r + 1` and real Waring rank `2 * r + 1`.
2. **Second comparison (`\label{exm:real-vs-complex-2nd}`)**: `x^3 - x y^2` has real Waring rank
   `3`, `x^3 + x y^2` has real Waring rank `2`, while all four forms `x^3 ± x y^2` and
   `y^3 ± x^2 y` have complex Waring rank `2`.
3. **Fourth comparison (`\label{exm:real-vs-complex-4th}`)**: the linear coordinate change
   `exm4_coordChange` reduces `(A x + B y)^k (x^2 ± y^2)` to a binomial form whenever
   `B^2 ± A^2 ≠ 0`, yielding exact complex and real Waring ranks for `k ≥ 1`; counterexamples
   `exm4_counterexample_degenerate_linearForm` (`B^2 - A^2 = 0`) and `exm4_counterexample_k_zero`
   (`k = 0`) witness the necessity of both side conditions.
4. **Third comparison (`\label{exm:real-vs-complex-3rd}`)**: for `r + s ≥ 1`,
   `rk_ℝ(x^r y^s (x^2 - y^2)) = r + s + 2` whereas `rk_ℝ(x^r y^s (x^2 + y^2)) < r + s + 2`;
   counterexample `exm3_counterexample_zero` witnesses the necessity of `r + s ≥ 1`.

## Main declarations

- `Papers.arxiv_2106_15658.complexWaringRank_exm1`
- `Papers.arxiv_2106_15658.exm_real_vs_complex_1st`
- `Papers.arxiv_2106_15658.complexWaringRank_exm2`
- `Papers.arxiv_2106_15658.realWaringRank_exm2_add`
- `Papers.arxiv_2106_15658.exm_real_vs_complex_2nd`
- `Papers.arxiv_2106_15658.exm4_coordChange`
- `Papers.arxiv_2106_15658.complexWaringRank_exm4`
- `Papers.arxiv_2106_15658.realWaringRank_exm4_add`
- `Papers.arxiv_2106_15658.exm_real_vs_complex_4th`
- `Papers.arxiv_2106_15658.exm4_counterexample_degenerate_linearForm`
- `Papers.arxiv_2106_15658.exm4_counterexample_k_zero`
- `Papers.arxiv_2106_15658.exm_real_vs_complex_3rd`
- `Papers.arxiv_2106_15658.exm3_counterexample_zero`

## Source correspondence

- Example 3.3 (`exm:real-vs-complex-1st`): `complexWaringRank_exm1`, `exm_real_vs_complex_1st`.
- Example 3.4 (`exm:real-vs-complex-2nd`): `complexWaringRank_exm2`, `realWaringRank_exm2_add`,
  `exm_real_vs_complex_2nd`.
- Example 3.5 (`exm:real-vs-complex-4th`): `exm4_coordChange`, `complexWaringRank_exm4`,
  `realWaringRank_exm4_add`, `exm_real_vs_complex_4th`,
  `exm4_counterexample_degenerate_linearForm`, `exm4_counterexample_k_zero`.
- Example 3.6 (`exm:real-vs-complex-3rd`): `exm_real_vs_complex_3rd`, `exm3_counterexample_zero`.

## Formalization notes

- Example 3.5 (`exm:real-vs-complex-4th`): requires `k ≥ 1`, `(A, B) ≠ (0, 0)`, and (for the
  complex `x^2 - y^2` rank `k + 1`) `B^2 - A^2 ≠ 0`; see
  `exm4_counterexample_degenerate_linearForm` and `exm4_counterexample_k_zero`.
- Example 3.6 (`exm:real-vs-complex-3rd`): requires `r + s ≥ 1` for the strict inequality
  `rk_ℝ(x^r y^s (x^2 + y^2)) < r + s + 2`; see `exm3_counterexample_zero`.
-/

public section

namespace Papers.arxiv_2106_15658

open MvPolynomial

/-! ### 1. First Real vs. Complex Comparison -/

section FirstExample

/-- **Example (`\label{exm:real-vs-complex-1st}`, complex rank)**: for `r ≥ 1` and `σ ∈ {1, -1}`,
the binary binomial form `x^r y^r (x + σ y)` has complex Waring rank `r + 1`. -/
theorem complexWaringRank_exm1 {r : ℕ} (hr : 1 ≤ r) (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    MvPolynomial.waringRank (binaryMonomial ℂ r r * (X 0 + C σ * X 1)) (2 * r + 1) = r + 1 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hbin : binaryMonomial ℂ r r * (X 0 + C σ * X 1) = binaryBinomial ℂ σ 1 r r 1 := by
    rw [binaryBinomial_eq_mul]
    simp only [map_one, one_mul, pow_one]
    ring
  rw [hbin, show 2 * r + 1 = r + r + 1 by omega,
    waringRank_binaryBinomial_eq hσ0 one_ne_zero le_rfl le_rfl, binomialWaringRank_def]
  simp only [Nat.mod_one, Nat.cast_zero]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  omega

/-- **Example (`\label{exm:real-vs-complex-1st}`)**: for `r ≥ 1` and `σ ∈ {1, -1}`,
`x^r y^r (x + σ y)` has complex Waring rank `r + 1` and real Waring rank `2 * r + 1`. -/
theorem exm_real_vs_complex_1st {r : ℕ} (hr : 1 ≤ r) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    MvPolynomial.waringRank (binaryMonomial ℂ r r * (X 0 + C (σ : ℂ) * X 1)) (2 * r + 1) =
        r + 1 ∧
      MvPolynomial.waringRank (binaryMonomial ℝ r r * (X 0 + C σ * X 1)) (2 * r + 1) =
        2 * r + 1 :=
  ⟨complexWaringRank_exm1 hr (σ : ℂ) (by rcases hσ with rfl | rfl <;> simp),
    realWaringRank_exm1 hr σ hσ⟩

end FirstExample

/-! ### 2. Second Real vs. Complex Comparison -/

section SecondExample

/-- **Example (`\label{exm:real-vs-complex-2nd}`, complex ranks)**: for `σ ∈ {1, -1}`, both
`x^3 + σ x y^2` and `y^3 + σ x^2 y` have complex Waring rank `2`. -/
theorem complexWaringRank_exm2 (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) :
    MvPolynomial.waringRank (X 0 ^ 3 + C σ * (X 0 * X 1 ^ 2) : MvPolynomial (Fin 2) ℂ) 3 = 2 ∧
      MvPolynomial.waringRank (X 1 ^ 3 + C σ * (X 0 ^ 2 * X 1) : MvPolynomial (Fin 2) ℂ) 3 = 2 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hY : MvPolynomial.waringRank
      (X 1 ^ 3 + C σ * (X 0 ^ 2 * X 1) : MvPolynomial (Fin 2) ℂ) 3 = 2 := by
    have heq : (X 1 ^ 3 + C σ * (X 0 ^ 2 * X 1) : MvPolynomial (Fin 2) ℂ) =
        binaryBinomial ℂ 1 σ 0 1 2 := by
      simp only [binaryBinomial_def, binaryMonomial_def, map_one, one_mul, pow_zero, zero_add,
        pow_one]
    rw [heq]
    have h := waringRank_example2_general one_ne_zero hσ0 (s := 1) (α := 2) (by omega) (by omega)
    simpa using h
  have hX : MvPolynomial.waringRank
      (X 0 ^ 3 + C σ * (X 0 * X 1 ^ 2) : MvPolynomial (Fin 2) ℂ) 3 = 2 := by
    have hsw : rename (Equiv.swap (0 : Fin 2) 1)
        (X 0 ^ 3 + C σ * (X 0 * X 1 ^ 2) : MvPolynomial (Fin 2) ℂ) =
        X 1 ^ 3 + C σ * (X 0 ^ 2 * X 1) := by
      simp only [map_add, map_mul, map_pow, rename_C, rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_right]
      ring
    rw [← waringRank_swap_vars, hsw]
    exact hY
  exact ⟨hX, hY⟩

/-- **Example (`\label{exm:real-vs-complex-2nd}`, elliptic real rank)**: `x^3 + x y^2` has real
Waring rank `2`. -/
theorem realWaringRank_exm2_add :
    MvPolynomial.waringRank (X 0 ^ 3 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) 3 = 2 := by
  set F : MvPolynomial (Fin 2) ℝ := X 0 ^ 3 + X 0 * X 1 ^ 2
  have hF_hom : F.IsHomogeneous 3 := by
    refine (isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) 3).add ?_
    convert (isHomogeneous_X (R := ℝ) (0 : Fin 2)).mul
      (isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) 2) using 1
  have hle : MvPolynomial.waringRank F 3 ≤ 2 := by
    have hsw : rename (Equiv.swap (0 : Fin 2) 1) F = X 1 ^ 1 * (X 0 ^ 2 + X 1 ^ 2) := by
      simp only [F, map_add, map_mul, map_pow, rename_X, Equiv.swap_apply_left,
        Equiv.swap_apply_right, pow_one]
      ring
    rw [← waringRank_swap_vars, hsw]
    exact realWaringRank_Y_pow_mul_X_sq_add_Y_sq_le (k := 1) le_rfl
  have hge : 2 ≤ MvPolynomial.waringRank F 3 := by
    have hmap : F.map Complex.ofRealHom =
        (X 0 ^ 3 + C (1 : ℂ) * (X 0 * X 1 ^ 2) : MvPolynomial (Fin 2) ℂ) := by
      simp [F]
    have hc := waringRank_complex_le_real hF_hom
    rw [hmap, (complexWaringRank_exm2 1 (Or.inl rfl)).1] at hc
    exact hc
  exact le_antisymm hle hge

/-- **Example (`\label{exm:real-vs-complex-2nd}`)**: comparison of real and complex Waring ranks
for the cubic forms `x^3 ± x y^2` and `y^3 ± x^2 y`. -/
theorem exm_real_vs_complex_2nd :
    MvPolynomial.waringRank (X 0 ^ 3 - X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) 3 = 3 ∧
      MvPolynomial.waringRank (X 0 ^ 3 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) 3 = 2 ∧
      MvPolynomial.waringRank (X 0 ^ 3 - X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) 3 = 2 ∧
      MvPolynomial.waringRank (X 0 ^ 3 + X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) 3 = 2 ∧
      MvPolynomial.waringRank (X 1 ^ 3 - X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℂ) 3 = 2 ∧
      MvPolynomial.waringRank (X 1 ^ 3 + X 0 ^ 2 * X 1 : MvPolynomial (Fin 2) ℂ) 3 = 2 := by
  have hpos := complexWaringRank_exm2 1 (Or.inl rfl)
  have hneg := complexWaringRank_exm2 (-1) (Or.inr rfl)
  refine ⟨realWaringRank_exm2_sub, realWaringRank_exm2_add, ?_, ?_, ?_, ?_⟩
  · simpa [sub_eq_add_neg] using hneg.1
  · simpa using hpos.1
  · simpa [sub_eq_add_neg] using hneg.2
  · simpa using hpos.2

end SecondExample

/-! ### 3. Fourth Real vs. Complex Comparison and Erratum 1 Counterexamples -/

section FourthExample

/-- **Example (`\label{exm:real-vs-complex-4th}`, coordinate transformation)**: for `σ ∈ {1, -1}`,
the linear substitution `x₁ = B x - σ A y`, `y₁ = A x + B y` transforms `y₁^k (x₁^2 + σ y₁^2)`
into `(B^2 + σ A^2) (A x + B y)^k (x^2 + σ y^2)`. -/
theorem exm4_coordChange {K : Type*} [CommRing K] (A B σ : K) (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    let M : Matrix (Fin 2) (Fin 2) K := ![![B, -(σ * A)], ![A, B]]
    coordChange M (X 1 ^ k * (X 0 ^ 2 + C σ * X 1 ^ 2)) =
      C (B ^ 2 + σ * A ^ 2) * (linearForm ![A, B] ^ k * (X 0 ^ 2 + C σ * X 1 ^ 2)) := by
  intro M
  have hquad : coordChange M (X 0 ^ 2 + C σ * X 1 ^ 2) =
      C (B ^ 2 + σ * A ^ 2) * (X 0 ^ 2 + C σ * X 1 ^ 2) := by
    simp only [map_add, map_mul, map_pow, coordChange_X, coordChange_C]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
    rcases hσ with rfl | rfl
    · simp only [map_one, one_mul]; ring
    · simp only [map_neg, map_one, neg_one_mul, neg_neg]; ring
  have hlin : coordChange M (X 1) = linearForm ![A, B] := by
    rw [coordChange_X]
    simp [M, linearForm_def, Fin.sum_univ_two]
  rw [map_mul, map_pow, hlin, hquad]
  ring

/-- **Example (`\label{exm:real-vs-complex-4th}`, complex rank)**: for `σ ∈ {1, -1}`,
`B^2 + σ A^2 ≠ 0`, and `k ≥ 1`, the form `(A x + B y)^k (x^2 + σ y^2)` has complex Waring rank
`k + 1`. -/
theorem complexWaringRank_exm4 {A B σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hdet : B ^ 2 + σ * A ^ 2 ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.waringRank (linearForm ![A, B] ^ k * (X 0 ^ 2 + C σ * X 1 ^ 2)) (k + 2) =
      k + 1 := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  let M : Matrix (Fin 2) (Fin 2) ℂ := ![![B, -(σ * A)], ![A, B]]
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
    have heq : B * B - -(σ * A) * A = B ^ 2 + σ * A ^ 2 := by ring
    rwa [heq]
  have hcoord := exm4_coordChange A B σ hσ k
  dsimp only at hcoord
  rw [← waringRank_smul hdet, ← hcoord, waringRank_coordChange hM_det]
  have hbin : (X 1 ^ k * (X 0 ^ 2 + C σ * X 1 ^ 2) : MvPolynomial (Fin 2) ℂ) =
      binaryBinomial ℂ σ 1 0 k 2 := by
    rw [binaryBinomial_eq_mul]
    simp only [binaryMonomial_def, pow_zero, one_mul, map_one]
    ring
  rw [hbin, waringRank_example2_general hσ0 one_ne_zero (by omega : 0 < k) (by omega)]
  split_ifs <;> omega

/-- **Example (`\label{exm:real-vs-complex-4th}`, elliptic real rank)**: for any nonzero real
linear form `A x + B y` and `k ≥ 1`, `(A x + B y)^k (x^2 + y^2)` has real Waring rank `k + 1`. -/
theorem realWaringRank_exm4_add {A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.waringRank (linearForm ![A, B] ^ k * (X 0 ^ 2 + X 1 ^ 2)) (k + 2) = k + 1 := by
  set F : MvPolynomial (Fin 2) ℝ := linearForm ![A, B] ^ k * (X 0 ^ 2 + X 1 ^ 2)
  have hF_hom : F.IsHomogeneous (k + 2) := by
    have h1 : (linearForm (![A, B] : Fin 2 → ℝ) ^ k).IsHomogeneous k := by
      simpa using (isHomogeneous_linearForm (![A, B] : Fin 2 → ℝ)).pow k
    have h2 : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 :=
      (isHomogeneous_X_pow (R := ℝ) (0 : Fin 2) 2).add
        (isHomogeneous_X_pow (R := ℝ) (1 : Fin 2) 2)
    exact h1.mul h2
  have hle : MvPolynomial.waringRank F (k + 2) ≤ k + 1 := realWaringRank_exm4_add_le hAB hk
  have hge : k + 1 ≤ MvPolynomial.waringRank F (k + 2) := by
    have hsum_pos : 0 < B ^ 2 + A ^ 2 := by
      rcases hAB with hA | hB
      · linarith [sq_pos_of_ne_zero hA, sq_nonneg B]
      · linarith [sq_nonneg A, sq_pos_of_ne_zero hB]
    have hdet : (B : ℂ) ^ 2 + 1 * (A : ℂ) ^ 2 ≠ 0 := by
      rw [one_mul]
      exact_mod_cast hsum_pos.ne'
    have hmap : F.map Complex.ofRealHom =
        linearForm ![(A : ℂ), (B : ℂ)] ^ k * (X 0 ^ 2 + C (1 : ℂ) * X 1 ^ 2) := by
      simp [F, linearForm_def, Fin.sum_univ_two]
    have hc := waringRank_complex_le_real hF_hom
    rw [hmap, complexWaringRank_exm4 (Or.inl rfl) hdet hk] at hc
    exact hc
  exact le_antisymm hle hge

/-- **Example (`\label{exm:real-vs-complex-4th}`)**: real and complex Waring rank comparison for
`(A x + B y)^k (x^2 ± y^2)` with `(A, B) ≠ (0, 0)` and `k ≥ 1`. -/
theorem exm_real_vs_complex_4th {A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.waringRank (linearForm ![A, B] ^ k * (X 0 ^ 2 - X 1 ^ 2)) (k + 2) = k + 2 ∧
      MvPolynomial.waringRank (linearForm ![A, B] ^ k * (X 0 ^ 2 + X 1 ^ 2)) (k + 2) = k + 1 ∧
      MvPolynomial.waringRank
          (linearForm ![(A : ℂ), (B : ℂ)] ^ k * (X 0 ^ 2 + X 1 ^ 2)) (k + 2) = k + 1 ∧
      (B ^ 2 - A ^ 2 ≠ 0 →
        MvPolynomial.waringRank
            (linearForm ![(A : ℂ), (B : ℂ)] ^ k * (X 0 ^ 2 - X 1 ^ 2)) (k + 2) = k + 1) := by
  have hsum_pos : 0 < B ^ 2 + A ^ 2 := by
    rcases hAB with hA | hB
    · linarith [sq_pos_of_ne_zero hA, sq_nonneg B]
    · linarith [sq_nonneg A, sq_pos_of_ne_zero hB]
  have hdet_pos : (B : ℂ) ^ 2 + 1 * (A : ℂ) ^ 2 ≠ 0 := by
    rw [one_mul]
    exact_mod_cast hsum_pos.ne'
  refine ⟨realWaringRank_exm4_sub hAB hk, realWaringRank_exm4_add hAB hk, ?_, fun hdiff ↦ ?_⟩
  · simpa using complexWaringRank_exm4 (A := (A : ℂ)) (B := (B : ℂ)) (σ := 1)
      (Or.inl rfl) hdet_pos hk
  · have hdet_neg : (B : ℂ) ^ 2 + (-1 : ℂ) * (A : ℂ) ^ 2 ≠ 0 := by
      have heq : (B : ℂ) ^ 2 + (-1 : ℂ) * (A : ℂ) ^ 2 = ((B ^ 2 - A ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq]
      exact_mod_cast hdiff
    have h := complexWaringRank_exm4 (A := (A : ℂ)) (B := (B : ℂ)) (σ := -1)
      (Or.inr rfl) hdet_neg hk
    simpa [sub_eq_add_neg] using h

/-- **Erratum 1 counterexample (`B^2 - A^2 = 0`)**: for `A = 1`, `B = 1`, `k = 1`, the nonzero real
linear form `x + y` divides `x^2 - y^2`, and `(x + y) (x^2 - y^2)` has complex Waring rank `3`
rather than `k + 1 = 2`. -/
theorem exm4_counterexample_degenerate_linearForm :
    MvPolynomial.waringRank (linearForm ![(1 : ℂ), 1] ^ 1 * (X 0 ^ 2 - X 1 ^ 2)) (1 + 2) = 3 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 1], ![1, -1]]
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hcoord : coordChange M (binaryMonomial ℂ 2 1) =
      linearForm ![(1 : ℂ), 1] ^ 1 * (X 0 ^ 2 - X 1 ^ 2) := by
    simp only [binaryMonomial_def, map_mul, map_pow, coordChange_X, linearForm_def,
      Fin.sum_univ_two]
    simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg, one_mul, pow_one]
    ring
  rw [← hcoord, waringRank_coordChange hM_det]
  have hF_hom : (binaryMonomial ℂ 2 1).IsHomogeneous (1 + 2) := by
    convert isHomogeneous_binaryMonomial ℂ 2 1 using 1
  have hF0 : binaryMonomial ℂ 2 1 ≠ 0 := binaryMonomial_ne_zero ℂ 2 1
  have hg_mem : (X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ∈ apolarIdeal (binaryMonomial ℂ 2 1) := by
    rw [mem_apolarIdeal_iff]
    have hX : (X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = binaryMonomial ℂ 0 2 := by
      simp [binaryMonomial_def]
    rw [hX, diffOp_binaryMonomial, fallingFact_of_lt (by omega : 1 < 2)]
    simp
  have hg_hom : (X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 2 :=
    isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) 2
  have hg0 : (X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
    pow_ne_zero 2 (X_ne_zero (1 : Fin 2))
  have hall : ∀ i ≤ 1, binaryMonomial ℂ i (1 - i) ∈ apolarSpan (binaryMonomial ℂ 2 1) := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [mem_apolarSpan_iff]
      refine ⟨C ((1 : ℂ) / 2) * binaryMonomial ℂ 2 0, ?_⟩
      rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial, smul_eq_C_mul,
        ← mul_assoc, ← map_mul]
      have hc : (1 : ℂ) / 2 * ((fallingFact 2 2 * fallingFact 1 0 : ℕ) : ℂ) = 1 := by
        simp [fallingFact_self, fallingFact_zero]
      rw [hc, map_one, one_mul]
    · rw [mem_apolarSpan_iff]
      refine ⟨C ((1 : ℂ) / 2) * binaryMonomial ℂ 1 1, ?_⟩
      rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, diffOp_binaryMonomial, smul_eq_C_mul,
        ← mul_assoc, ← map_mul]
      have hc : (1 : ℂ) / 2 * ((fallingFact 2 1 * fallingFact 1 1 : ℕ) : ℂ) = 1 := by
        simp [fallingFact_def]
      rw [hc, map_one, one_mul]
  have hmin : ∀ (h : MvPolynomial (Fin 2) ℂ) (k : ℕ),
      h ∈ apolarIdeal (binaryMonomial ℂ 2 1) → h.IsHomogeneous k → h ≠ 0 → 2 ≤ k :=
    fun _ _ hh hhk hh0 ↦
      succ_le_of_mem_apolarIdeal_of_forall_monomial_mem hF_hom hall hh hhk hh0
  have hnsq : ¬ Squarefree (X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) :=
    not_squarefree_of_Y_sq_dvd dvd_rfl
  have hrk := (waringRank_eq_of_min_apolar hF_hom hF0 hg_mem hg_hom hg0 hmin).2 hnsq
  omega

/-- **Erratum 1 counterexample (`k = 0`)**: when `k = 0`, `x^2 + y^2` has both complex and real
Waring rank `2` rather than `k + 1 = 1`. -/
theorem exm4_counterexample_k_zero :
    MvPolynomial.waringRank (linearForm ![(1 : ℂ), 0] ^ 0 * (X 0 ^ 2 + X 1 ^ 2)) (0 + 2) = 2 ∧
      MvPolynomial.waringRank (linearForm ![(1 : ℝ), 0] ^ 0 * (X 0 ^ 2 + X 1 ^ 2)) (0 + 2) = 2 := by
  simp only [pow_zero, one_mul, zero_add]
  exact ⟨waringRank_X_sq_add_Y_sq, realWaringRank_even_pow_add_eq_two (k := 1) le_rfl⟩

end FourthExample

/-! ### 4. Third Real vs. Complex Comparison and Erratum 2 Counterexample -/

section ThirdExample

/-- **Example (`\label{exm:real-vs-complex-3rd}`)**: for `r + s ≥ 1`, `x^r y^s (x^2 - y^2)` has
real Waring rank `r + s + 2`, whereas `x^r y^s (x^2 + y^2)` has real Waring rank strictly smaller
than `r + s + 2`. -/
theorem exm_real_vs_complex_3rd {r s : ℕ} (hrs : 1 ≤ r + s) :
    MvPolynomial.waringRank (binaryMonomial ℝ r s * (X 0 ^ 2 - X 1 ^ 2)) (r + s + 2) =
        r + s + 2 ∧
      MvPolynomial.waringRank (binaryMonomial ℝ r s * (X 0 ^ 2 + X 1 ^ 2)) (r + s + 2) <
        r + s + 2 :=
  ⟨realWaringRank_exm3_sub hrs, realWaringRank_monomial_mul_X_sq_add_Y_sq_lt hrs⟩

/-- **Erratum 2 counterexample (`r = s = 0`)**: when `r = s = 0`, `x^2 + y^2` has real Waring rank
`2`, so the strict inequality `rk_ℝ(x^r y^s (x^2 + y^2)) < r + s + 2` fails at `r = s = 0`. -/
theorem exm3_counterexample_zero :
    MvPolynomial.waringRank (binaryMonomial ℝ 0 0 * (X 0 ^ 2 + X 1 ^ 2)) (0 + 0 + 2) = 2 ∧
      ¬ (MvPolynomial.waringRank (binaryMonomial ℝ 0 0 * (X 0 ^ 2 + X 1 ^ 2)) (0 + 0 + 2) <
          0 + 0 + 2) := by
  have hrk : MvPolynomial.waringRank
      (binaryMonomial ℝ 0 0 * (X 0 ^ 2 + X 1 ^ 2)) (0 + 0 + 2) = 2 := by
    simp only [binaryMonomial_zero_zero, one_mul, zero_add]
    exact realWaringRank_even_pow_add_eq_two (k := 1) le_rfl
  exact ⟨hrk, by omega⟩

end ThirdExample

end Papers.arxiv_2106_15658
