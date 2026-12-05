module

public import Papers.arxiv_2109_07182.Defs
public import Papers.arxiv_2109_07182.Perturbation
public import Papers.arxiv_2109_07182.Z2Action
public import Papers.arxiv_2109_07182.Theorem1Part2
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Theorem 1(2) ($d = 5$): Connectedness of $A(\sigma_\bullet, (2, 1))$ and Combined Theorem 1(2)

This module formalizes the $d = 5$ case of Theorem 1(2) (`\label{tmbasic}` (2)) of Kostov
(`arXiv:2109.07182`) and combines it with `theorem1_part2_deg4` from `Theorem1Part2.lean` into
`theorem1_part2`:

- **Section 3(H–I) discriminant slice (`discriminantSlicePoly5`,
  `hasSignPattern_discriminantSlicePoly5_iff`, `discriminantSlicePoly5_f2_eq_f3_coeffs`,
  `discriminantSlicePoly5_case_i_impossible`, `discriminantSlicePoly5_case_ii_of_f2_eq_f3`)**:
  Formalizes the degree-$5$ discriminant-slice polynomial $(X - 1)^2 (X + A)(X^2 + B X + C)$ on
  $A^\dagger_0(\sigma_\bullet)$, its explicit coefficients $f_0, \ldots, f_4$, the $f_2 = f_3$
  rational parameterization $A = T_0 / D$, $f_4 = T_4 / D$, $f_3 = f_2 = T_3 / D$,
  $f_1 = T_1 / D$, and the algebraic exclusion of Case (i).
- **Connectedness for $d = 5$ (`stdDeg5Poly`, `mem_realizationSet_stdDeg5Poly`,
  `isPathConnected_realizationSet_deg5`, `theorem1_part2_deg5`, `theorem1_part2`)**: Proves
  path-connectedness of $A(\sigma_\bullet, (2, 1))$ unconditionally via an explicit two-stage
  homotopy (first deforming the positive-on-$[0, \infty)$ cubic cofactor linearly to $X^3 + 1$,
  then moving the two positive roots $(r_1, r_2)$ linearly to $(1 / 2, 2)$), and combines
  $d = 4$ and $d = 5$ into `theorem1_part2`.

## Main declarations

- `discriminantSlicePoly5`, `hasSignPattern_discriminantSlicePoly5_iff`: discriminant-slice
  polynomial $(X - 1)^2 (X + A)(X^2 + B X + C)$ and its sign-pattern inequalities.
- `discriminantSlicePoly5_f2_eq_f3_coeffs`, `discriminantSlicePoly5_case_i_impossible`,
  `discriminantSlicePoly5_case_ii_of_f2_eq_f3`: Section 3(H–I) $f_2 = f_3$ formulas and Case (i)
  exclusion.
- `stdDeg5Poly`, `mem_realizationSet_stdDeg5Poly`: canonical base family
  $(X - r_1)(X - r_2)(X^3 + 1)$ in $A(\sigma_\bullet, (2, 1))$.
- `isPathConnected_realizationSet_deg5`, `theorem1_part2_deg5`, `theorem1_part2`:
  path-connectedness and connectedness of $A(\sigma_\bullet, (2, 1))$ and combined Theorem 1(2).

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`, CC0 1.0):
  Theorem 1(2) (`\label{tmbasic}`, lines 238–239) and Section 3 Parts G–I
  (`\label{secprtmbasic}`, lines 750–900).
-/

namespace Papers.arxiv_2109_07182

open Polynomial Metric Set

public section

/-! ### Section 3(H–I): Degree-$5$ discriminant slice and Case (i) exclusion -/

/-- The degree-$5$ discriminant-slice polynomial $(X - 1)^2 (X + A)(X^2 + B X + C)$ on
$A^\dagger_0(\sigma_\bullet)$ (Section 3, Part G). -/
@[expose]
noncomputable def discriminantSlicePoly5 (A B C₀ : ℝ) : ℝ[X] :=
  (X - 1) ^ 2 * (X + C A) * (X ^ 2 + C B * X + C C₀)

theorem discriminantSlicePoly5_def (A B C₀ : ℝ) :
    discriminantSlicePoly5 A B C₀ = (X - 1) ^ 2 * (X + C A) * (X ^ 2 + C B * X + C C₀) :=
  rfl

private lemma discriminantSlicePoly5_expanded (A B C₀ : ℝ) :
    discriminantSlicePoly5 A B C₀ =
      X ^ 5 + C (A + B - 2) * X ^ 4 + C (A * B - 2 * A - 2 * B + C₀ + 1) * X ^ 3 +
        C (-2 * A * B + A * C₀ + A + B - 2 * C₀) * X ^ 2 + C (A * B - 2 * A * C₀ + C₀) * X +
        C (A * C₀) := by
  rw [discriminantSlicePoly5_def]
  apply eq_of_sub_eq_zero
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat, map_one]
  ring

/-- Explicit coefficients $f_0, \ldots, f_4$ of `(X - 1)^2 * (X + C A) * (X^2 + C B * X + C C₀)`
(Section 3, Part G). -/
theorem coeff_discriminantSlicePoly5 (A B C₀ : ℝ) (k : ℕ) :
    (discriminantSlicePoly5 A B C₀).coeff k =
      match k with
      | 0 => A * C₀
      | 1 => A * B - 2 * A * C₀ + C₀
      | 2 => -2 * A * B + A * C₀ + A + B - 2 * C₀
      | 3 => A * B - 2 * A - 2 * B + C₀ + 1
      | 4 => A + B - 2
      | 5 => 1
      | _ => 0 := by
  rw [discriminantSlicePoly5_expanded]
  rcases k with _ | _ | _ | _ | _ | _ | k <;>
    simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_X_pow, coeff_X, coeff_C,
      mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]

/-- Characterization of the coefficient sign pattern $\sigma_\bullet$ for
$(X - 1)^2 (X + A)(X^2 + B X + C)$ (Section 3, Parts G–I). -/
theorem hasSignPattern_discriminantSlicePoly5_iff (A B C₀ : ℝ) :
    HasSignPattern (coeffsOf 5 (discriminantSlicePoly5 A B C₀)) (sigmaBullet 5 (by omega)) ↔
      A + B - 2 < 0 ∧
      0 < A * B - 2 * A - 2 * B + C₀ + 1 ∧
      0 < -2 * A * B + A * C₀ + A + B - 2 * C₀ ∧
      A * B - 2 * A * C₀ + C₀ < 0 ∧
      0 < A * C₀ := by
  rw [hasSignPattern_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    simp only [coeffsOf_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      coeff_discriminantSlicePoly5] at h0 h1 h2 h3 h4
    change A * C₀ ≠ 0 ∧ decide (0 < A * C₀) = (sigmaBullet 5 (by omega)).signs 0 at h0
    change A * B - 2 * A * C₀ + C₀ ≠ 0 ∧
      decide (0 < A * B - 2 * A * C₀ + C₀) = (sigmaBullet 5 (by omega)).signs ⟨1, by omega⟩ at h1
    change -2 * A * B + A * C₀ + A + B - 2 * C₀ ≠ 0 ∧
      decide (0 < -2 * A * B + A * C₀ + A + B - 2 * C₀) =
        (sigmaBullet 5 (by omega)).signs ⟨2, by omega⟩ at h2
    change A * B - 2 * A - 2 * B + C₀ + 1 ≠ 0 ∧
      decide (0 < A * B - 2 * A - 2 * B + C₀ + 1) =
        (sigmaBullet 5 (by omega)).signs ⟨3, by omega⟩ at h3
    change A + B - 2 ≠ 0 ∧
      decide (0 < A + B - 2) = (sigmaBullet 5 (by omega)).signs ⟨4, by omega⟩ at h4
    rw [sigmaBullet_signs_zero] at h0
    rw [sigmaBullet_signs_one] at h1
    rw [sigmaBullet_signs_mid 5 (by omega) (by omega) (by omega)] at h2 h3
    rw [sigmaBullet_signs_pred 5 (by omega)] at h4
    have hf0 : 0 < A * C₀ := of_decide_eq_true h0.2
    have hf1 : A * B - 2 * A * C₀ + C₀ < 0 :=
      lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h1.2)) h1.1
    have hf2 : 0 < -2 * A * B + A * C₀ + A + B - 2 * C₀ := of_decide_eq_true h2.2
    have hf3 : 0 < A * B - 2 * A - 2 * B + C₀ + 1 := of_decide_eq_true h3.2
    have hf4 : A + B - 2 < 0 := lt_of_le_of_ne (not_lt.mp (of_decide_eq_false h4.2)) h4.1
    exact ⟨hf4, hf3, hf2, hf1, hf0⟩
  · rintro ⟨hf4, hf3, hf2, hf1, hf0⟩ j
    fin_cases j <;>
      simp only [coeffsOf_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.val_zero, Fin.val_one, Fin.val_two, coeff_discriminantSlicePoly5]
    · change A * C₀ ≠ 0 ∧ decide (0 < A * C₀) = (sigmaBullet 5 (by omega)).signs 0
      rw [sigmaBullet_signs_zero]
      exact ⟨hf0.ne', decide_eq_true hf0⟩
    · change A * B - 2 * A * C₀ + C₀ ≠ 0 ∧
        decide (0 < A * B - 2 * A * C₀ + C₀) = (sigmaBullet 5 (by omega)).signs ⟨1, by omega⟩
      rw [sigmaBullet_signs_one]
      exact ⟨hf1.ne, decide_eq_false (not_lt.mpr hf1.le)⟩
    · change -2 * A * B + A * C₀ + A + B - 2 * C₀ ≠ 0 ∧
        decide (0 < -2 * A * B + A * C₀ + A + B - 2 * C₀) =
          (sigmaBullet 5 (by omega)).signs ⟨2, by omega⟩
      rw [sigmaBullet_signs_mid 5 (by omega) (by omega) (by omega)]
      exact ⟨hf2.ne', decide_eq_true hf2⟩
    · change A * B - 2 * A - 2 * B + C₀ + 1 ≠ 0 ∧
        decide (0 < A * B - 2 * A - 2 * B + C₀ + 1) =
          (sigmaBullet 5 (by omega)).signs ⟨3, by omega⟩
      rw [sigmaBullet_signs_mid 5 (by omega) (by omega) (by omega)]
      exact ⟨hf3.ne', decide_eq_true hf3⟩
    · change A + B - 2 ≠ 0 ∧
        decide (0 < A + B - 2) = (sigmaBullet 5 (by omega)).signs ⟨4, by omega⟩
      rw [sigmaBullet_signs_pred 5 (by omega)]
      exact ⟨hf4.ne, decide_eq_false (not_lt.mpr hf4.le)⟩

/-- Equivalence of the $f_2 = f_3$ condition with $A D = T_0$, where $T_0 = 3 B - 3 C - 1$ and
$D = 3 B - C - 3$ (Section 3, Part H). -/
theorem discriminantSlicePoly5_f2_eq_f3_iff (A B C₀ : ℝ) :
    (discriminantSlicePoly5 A B C₀).coeff 2 = (discriminantSlicePoly5 A B C₀).coeff 3 ↔
      A * (3 * B - C₀ - 3) = 3 * B - 3 * C₀ - 1 := by
  simp only [coeff_discriminantSlicePoly5]
  constructor <;> intro h <;> linarith

/-- Explicit formulas for $f_4, f_3, f_2, f_1, f_0$ along the slice $f_2 = f_3$ with
$A = T_0 / D$ (Section 3, Part H). -/
theorem discriminantSlicePoly5_f2_eq_f3_coeffs {A B C₀ : ℝ}
    (hD : 3 * B - C₀ - 3 ≠ 0) (hA : A = (3 * B - 3 * C₀ - 1) / (3 * B - C₀ - 3)) :
    let T₀ := 3 * B - 3 * C₀ - 1
    let D := 3 * B - C₀ - 3
    let T₄ := 3 * B ^ 2 - B * C₀ - 6 * B - C₀ + 5
    let T₃ := -3 * B ^ 2 + 2 * B * C₀ - C₀ ^ 2 + 2 * B + 2 * C₀ - 1
    let T₁ := 3 * B ^ 2 - 6 * B * C₀ + 5 * C₀ ^ 2 - B - C₀
    (discriminantSlicePoly5 A B C₀).coeff 4 = T₄ / D ∧
      (discriminantSlicePoly5 A B C₀).coeff 3 = T₃ / D ∧
      (discriminantSlicePoly5 A B C₀).coeff 2 = T₃ / D ∧
      (discriminantSlicePoly5 A B C₀).coeff 1 = T₁ / D ∧
      (discriminantSlicePoly5 A B C₀).coeff 0 = T₀ * C₀ / D := by
  dsimp only
  have hAD : A * (3 * B - C₀ - 3) = 3 * B - 3 * C₀ - 1 := by
    rw [hA, div_mul_cancel₀ _ hD]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [coeff_discriminantSlicePoly5, eq_div_iff hD]
  · linear_combination hAD
  · linear_combination (B - 2) * hAD
  · linear_combination (-2 * B + C₀ + 1) * hAD
  · linear_combination (B - 2 * C₀) * hAD
  · linear_combination C₀ * hAD

/-- **Case (i) exclusion (Section 3, Part I)**: the region $T_0 > 0, T_3 > 0, T_4 < 0$ is empty,
established via the exact polynomial identities
$9 T_3 + T_0^2 + 8 T_0 = -2 (3 B - 2)(3 B - 4)$ and
$3 T_4 - (B + 1) T_0 = 2 (3 B - 4)(B - 2)$. -/
theorem discriminantSlicePoly5_case_i_impossible {B C₀ : ℝ}
    (hT0 : 0 < 3 * B - 3 * C₀ - 1)
    (hT3 : 0 < -3 * B ^ 2 + 2 * B * C₀ - C₀ ^ 2 + 2 * B + 2 * C₀ - 1)
    (hT4 : 3 * B ^ 2 - B * C₀ - 6 * B - C₀ + 5 < 0) : False := by
  set T₀ := 3 * B - 3 * C₀ - 1
  set T₃ := -3 * B ^ 2 + 2 * B * C₀ - C₀ ^ 2 + 2 * B + 2 * C₀ - 1
  set T₄ := 3 * B ^ 2 - B * C₀ - 6 * B - C₀ + 5
  have hid1 : 9 * T₃ + T₀ ^ 2 + 8 * T₀ = -2 * (3 * B - 2) * (3 * B - 4) := by
    dsimp [T₀, T₃]
    ring
  have hid2 : 3 * T₄ - (B + 1) * T₀ = 2 * (3 * B - 4) * (B - 2) := by
    dsimp [T₀, T₄]
    ring
  have hsq : 0 ≤ T₀ ^ 2 := sq_nonneg T₀
  have hpos1 : 0 < 9 * T₃ + T₀ ^ 2 + 8 * T₀ := by linarith
  have hprod_neg : (3 * B - 2) * (3 * B - 4) < 0 := by linarith
  rcases mul_neg_iff.mp hprod_neg with ⟨h32, h34⟩ | ⟨h32, h34⟩
  · have hB_pos : 0 < B + 1 := by linarith
    have hB2_neg : B - 2 < 0 := by linarith
    have hprod2 : 0 < 2 * (3 * B - 4) * (B - 2) := by
      have h := mul_pos_of_neg_of_neg h34 hB2_neg
      linarith
    have hBT0 : 0 < (B + 1) * T₀ := mul_pos hB_pos hT0
    linarith
  · linarith

/-- Any point $(A, B, C)$ with $A > 0$ satisfying `sigmaBullet 5` and $f_2 = f_3$ lies in
Case (ii) of Section 3(I): $T_0 < 0, D < 0, T_1 > 0, T_3 < 0, T_4 > 0$. -/
theorem discriminantSlicePoly5_case_ii_of_f2_eq_f3 {A B C₀ : ℝ} (hA : 0 < A)
    (hsign : HasSignPattern (coeffsOf 5 (discriminantSlicePoly5 A B C₀))
      (sigmaBullet 5 (by omega)))
    (hf23 : (discriminantSlicePoly5 A B C₀).coeff 2 = (discriminantSlicePoly5 A B C₀).coeff 3) :
    3 * B - 3 * C₀ - 1 < 0 ∧
      3 * B - C₀ - 3 < 0 ∧
      0 < 3 * B ^ 2 - 6 * B * C₀ + 5 * C₀ ^ 2 - B - C₀ ∧
      -3 * B ^ 2 + 2 * B * C₀ - C₀ ^ 2 + 2 * B + 2 * C₀ - 1 < 0 ∧
      0 < 3 * B ^ 2 - B * C₀ - 6 * B - C₀ + 5 := by
  obtain ⟨hf4, hf3, _, hf1, _⟩ := (hasSignPattern_discriminantSlicePoly5_iff A B C₀).mp hsign
  have hAD : A * (3 * B - C₀ - 3) = 3 * B - 3 * C₀ - 1 :=
    (discriminantSlicePoly5_f2_eq_f3_iff A B C₀).mp hf23
  have hD_ne : 3 * B - C₀ - 3 ≠ 0 := by
    intro hD0
    have hT0 : 3 * B - 3 * C₀ - 1 = 0 := by rw [← hAD, hD0, mul_zero]
    have hB : B = 4 / 3 := by linarith
    have hC₀ : C₀ = 1 := by linarith
    rw [hB, hC₀] at hf3
    linarith
  have hA_eq : A = (3 * B - 3 * C₀ - 1) / (3 * B - C₀ - 3) := eq_div_of_mul_eq hD_ne hAD
  obtain ⟨hc4, hc3, _, hc1, _⟩ := discriminantSlicePoly5_f2_eq_f3_coeffs hD_ne hA_eq
  simp only [coeff_discriminantSlicePoly5] at hc4 hc3 hc1
  rcases lt_or_gt_of_ne hD_ne with hD_neg | hD_pos
  · have hT0 : 3 * B - 3 * C₀ - 1 < 0 := by
      rw [← hAD]
      exact mul_neg_of_pos_of_neg hA hD_neg
    have hT1 : 0 < 3 * B ^ 2 - 6 * B * C₀ + 5 * C₀ ^ 2 - B - C₀ := by
      have h1 : (3 * B ^ 2 - 6 * B * C₀ + 5 * C₀ ^ 2 - B - C₀) / (3 * B - C₀ - 3) < 0 := by
        linarith
      rcases div_neg_iff.mp h1 with ⟨hpos, _⟩ | ⟨_, hpos⟩
      · exact hpos
      · linarith
    have hT3 : -3 * B ^ 2 + 2 * B * C₀ - C₀ ^ 2 + 2 * B + 2 * C₀ - 1 < 0 := by
      have h3 : 0 < (-3 * B ^ 2 + 2 * B * C₀ - C₀ ^ 2 + 2 * B + 2 * C₀ - 1) /
          (3 * B - C₀ - 3) := by linarith
      rcases div_pos_iff.mp h3 with ⟨_, hpos⟩ | ⟨hneg, _⟩
      · linarith
      · exact hneg
    have hT4 : 0 < 3 * B ^ 2 - B * C₀ - 6 * B - C₀ + 5 := by
      have h4 : (3 * B ^ 2 - B * C₀ - 6 * B - C₀ + 5) / (3 * B - C₀ - 3) < 0 := by linarith
      rcases div_neg_iff.mp h4 with ⟨hpos, _⟩ | ⟨_, hpos⟩
      · exact hpos
      · linarith
    exact ⟨hT0, hD_neg, hT1, hT3, hT4⟩
  · have hT0 : 0 < 3 * B - 3 * C₀ - 1 := by
      rw [← hAD]
      exact mul_pos hA hD_pos
    have hT3 : 0 < -3 * B ^ 2 + 2 * B * C₀ - C₀ ^ 2 + 2 * B + 2 * C₀ - 1 := by
      have h3 : 0 < (-3 * B ^ 2 + 2 * B * C₀ - C₀ ^ 2 + 2 * B + 2 * C₀ - 1) /
          (3 * B - C₀ - 3) := by linarith
      rcases div_pos_iff.mp h3 with ⟨hpos, _⟩ | ⟨_, hneg⟩
      · exact hpos
      · linarith
    have hT4 : 3 * B ^ 2 - B * C₀ - 6 * B - C₀ + 5 < 0 := by
      have h4 : (3 * B ^ 2 - B * C₀ - 6 * B - C₀ + 5) / (3 * B - C₀ - 3) < 0 := by linarith
      rcases div_neg_iff.mp h4 with ⟨_, hneg⟩ | ⟨hneg, _⟩
      · linarith
      · exact hneg
    exact False.elim (discriminantSlicePoly5_case_i_impossible hT0 hT3 hT4)

/-! ### Base family $(X - r_1)(X - r_2)(X^3 + 1)$ and factorization helpers for $d = 5$ -/

/-- Canonical degree-$5$ base polynomial $(X - r_1)(X - r_2)(X^3 + 1)$ realizing
$(\sigma_\bullet, (2, 1))$ for all $0 < r_1 < r_2$. -/
@[expose]
noncomputable def stdDeg5Poly (r₁ r₂ : ℝ) : ℝ[X] :=
  (X - C r₁) * (X - C r₂) * (X ^ 3 + 1)

theorem stdDeg5Poly_def (r₁ r₂ : ℝ) :
    stdDeg5Poly r₁ r₂ = (X - C r₁) * (X - C r₂) * (X ^ 3 + 1) :=
  rfl

private lemma stdDeg5Poly_expanded (r₁ r₂ : ℝ) :
    stdDeg5Poly r₁ r₂ =
      X ^ 5 + C (-(r₁ + r₂)) * X ^ 4 + C (r₁ * r₂) * X ^ 3 + X ^ 2 +
        C (-(r₁ + r₂)) * X + C (r₁ * r₂) := by
  rw [stdDeg5Poly_def]
  apply eq_of_sub_eq_zero
  simp only [map_add, map_neg, map_mul]
  ring

/-- Explicit coefficients of `stdDeg5Poly r₁ r₂`. -/
theorem coeff_stdDeg5Poly (r₁ r₂ : ℝ) (k : ℕ) :
    (stdDeg5Poly r₁ r₂).coeff k =
      match k with
      | 0 => r₁ * r₂
      | 1 => -(r₁ + r₂)
      | 2 => 1
      | 3 => r₁ * r₂
      | 4 => -(r₁ + r₂)
      | 5 => 1
      | _ => 0 := by
  rw [stdDeg5Poly_expanded]
  rcases k with _ | _ | _ | _ | _ | _ | k <;>
    simp only [coeff_add, coeff_C_mul, coeff_mul_X_pow, coeff_X_pow, coeff_X, coeff_C,
      mul_one, mul_zero, add_zero, zero_add, Nat.reduceEqDiff, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false]

private lemma natDegree_stdDeg5Poly (r₁ r₂ : ℝ) : (stdDeg5Poly r₁ r₂).natDegree = 5 := by
  rw [stdDeg5Poly_expanded]
  compute_degree!

private lemma monic_stdDeg5Poly (r₁ r₂ : ℝ) : (stdDeg5Poly r₁ r₂).Monic := by
  rw [Monic, leadingCoeff, natDegree_stdDeg5Poly, coeff_stdDeg5Poly]
  rfl

private lemma hasSignPattern_stdDeg5Poly {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    HasSignPattern (coeffsOf 5 (stdDeg5Poly r₁ r₂)) (sigmaBullet 5 (by omega)) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hpi : 0 < r₁ * r₂ := mul_pos hr₁ hr₂
  have hneg : -(r₁ + r₂) < 0 := by linarith
  rw [hasSignPattern_iff]
  intro j
  fin_cases j <;>
    simp only [coeffsOf_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.val_zero, Fin.val_one, Fin.val_two, coeff_stdDeg5Poly]
  · change r₁ * r₂ ≠ 0 ∧ decide (0 < r₁ * r₂) = (sigmaBullet 5 (by omega)).signs 0
    rw [sigmaBullet_signs_zero]
    exact ⟨hpi.ne', decide_eq_true hpi⟩
  · change -(r₁ + r₂) ≠ 0 ∧
      decide (0 < -(r₁ + r₂)) = (sigmaBullet 5 (by omega)).signs ⟨1, by omega⟩
    rw [sigmaBullet_signs_one]
    exact ⟨hneg.ne, decide_eq_false (not_lt.mpr hneg.le)⟩
  · change (1 : ℝ) ≠ 0 ∧ decide ((0 : ℝ) < 1) = (sigmaBullet 5 (by omega)).signs ⟨2, by omega⟩
    rw [sigmaBullet_signs_mid 5 (by omega) (by omega) (by omega)]
    exact ⟨one_ne_zero, decide_eq_true one_pos⟩
  · change r₁ * r₂ ≠ 0 ∧
      decide (0 < r₁ * r₂) = (sigmaBullet 5 (by omega)).signs ⟨3, by omega⟩
    rw [sigmaBullet_signs_mid 5 (by omega) (by omega) (by omega)]
    exact ⟨hpi.ne', decide_eq_true hpi⟩
  · change -(r₁ + r₂) ≠ 0 ∧
      decide (0 < -(r₁ + r₂)) = (sigmaBullet 5 (by omega)).signs ⟨4, by omega⟩
    rw [sigmaBullet_signs_pred 5 (by omega)]
    exact ⟨hneg.ne, decide_eq_false (not_lt.mpr hneg.le)⟩

private lemma sigmaBullet_five_signPreservations :
    (sigmaBullet 5 (by omega)).signPreservations = 1 := by
  rw [SignPattern.signPreservations_def, Finset.card_filter, Fin.sum_univ_five]
  simp [sigmaBullet_signs]

private lemma exists_large_pos_of_monic (P : ℝ[X]) (hP : P.Monic) :
    ∃ M₀ > 0, ∀ M ≥ M₀, 0 < P.eval M := by
  by_cases hdeg : P.natDegree = 0
  · refine ⟨1, zero_lt_one, fun M _ ↦ ?_⟩
    have hP1 : P = C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg
    have hlc : P.coeff 0 = 1 := by
      rw [← hdeg]
      exact hP.leadingCoeff
    rw [hlc, map_one] at hP1
    simp [hP1]
  · let B : ℝ := ∑ k ∈ Finset.range P.natDegree, |P.coeff k|
    refine ⟨max 1 (1 + B), by positivity, fun M hM ↦ ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hBM : B < M := by
      have h1B : 1 + B ≤ M := le_trans (le_max_right _ _) hM
      linarith
    have heval : P.eval M = M ^ P.natDegree +
        ∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm,
        show P.coeff P.natDegree = 1 from hP.leadingCoeff, one_mul]
    have hrem : |∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k| ≤
        B * M ^ (P.natDegree - 1) := by
      calc |∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k|
          ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff k * M ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range P.natDegree, |P.coeff k| * M ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [abs_mul, abs_of_pos (pow_pos hMpos k)]
        _ ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff k| * M ^ (P.natDegree - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ P.natDegree - 1 := by
              have := Finset.mem_range.mp hk
              omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hk_le) (abs_nonneg _)
        _ = B * M ^ (P.natDegree - 1) := (Finset.sum_mul _ _ _).symm
    have hdom : B * M ^ (P.natDegree - 1) < M ^ P.natDegree := by
      have hpow : M ^ P.natDegree = M * M ^ (P.natDegree - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hdeg)]
        rw [pow_succ']
      rw [hpow]
      exact mul_lt_mul_of_pos_right hBM (pow_pos hMpos _)
    linarith [neg_abs_le (∑ k ∈ Finset.range P.natDegree, P.coeff k * M ^ k)]

private lemma exists_neg_eval_neg_of_monic_odd (P : ℝ[X]) (hP : P.Monic)
    (hodd : Odd P.natDegree) :
    ∃ M > 0, P.eval (-M) < 0 := by
  have hdeg : P.natDegree ≠ 0 := by
    rintro h0
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd
  let B : ℝ := ∑ k ∈ Finset.range P.natDegree, |P.coeff k|
  let M : ℝ := max 1 (1 + B)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hBM : B < M := by
    have h1B : 1 + B ≤ M := le_max_right _ _
    linarith
  refine ⟨M, hMpos, ?_⟩
  have heval : P.eval (-M) = (-M) ^ P.natDegree +
      ∑ k ∈ Finset.range P.natDegree, P.coeff k * (-M) ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm,
      show P.coeff P.natDegree = 1 from hP.leadingCoeff, one_mul]
  have hodd_pow : (-M) ^ P.natDegree = -(M ^ P.natDegree) := hodd.neg_pow M
  have hrem : |∑ k ∈ Finset.range P.natDegree, P.coeff k * (-M) ^ k| ≤
      B * M ^ (P.natDegree - 1) := by
    calc |∑ k ∈ Finset.range P.natDegree, P.coeff k * (-M) ^ k|
        ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff k * (-M) ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k ∈ Finset.range P.natDegree, |P.coeff k| * M ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos hMpos]
      _ ≤ ∑ k ∈ Finset.range P.natDegree, |P.coeff k| * M ^ (P.natDegree - 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk_le : k ≤ P.natDegree - 1 := by
            have := Finset.mem_range.mp hk
            omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 hk_le) (abs_nonneg _)
      _ = B * M ^ (P.natDegree - 1) := (Finset.sum_mul _ _ _).symm
  have hdom : B * M ^ (P.natDegree - 1) < M ^ P.natDegree := by
    have hpow : M ^ P.natDegree = M * M ^ (P.natDegree - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hdeg)]
      rw [pow_succ']
    rw [hpow]
    exact mul_lt_mul_of_pos_right hBM (pow_pos hMpos _)
  linarith [le_abs_self (∑ k ∈ Finset.range P.natDegree, P.coeff k * (-M) ^ k)]

private lemma realizes_deg5_of_factorization {a : Fin 5 → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {Q : ℝ[X]}
    (hP_eq : polyOf a = (X - C r₁) * (X - C r₂) * Q)
    (hQ_pos : ∀ x : ℝ, 0 ≤ x → 0 < Q.eval x)
    (hsign : HasSignPattern a (sigmaBullet 5 (by omega))) :
    Realizes a (sigmaBullet 5 (by omega)) 2 1 := by
  set P := polyOf a
  have hP_ne : P ≠ 0 := polyOf_ne_zero a
  have hP_mon : P.Monic := monic_polyOf a
  have hP_deg : P.natDegree = 5 := natDegree_polyOf a
  have hP0_pos : 0 < P.eval 0 := by
    have h0 := (hasSignPattern_iff.mp hsign 0).2
    change decide (0 < a 0) = (sigmaBullet 5 (by omega)).signs 0 at h0
    rw [sigmaBullet_signs_zero] at h0
    have ha0 : 0 < a 0 := of_decide_eq_true h0
    simpa [P, ← Polynomial.coeff_zero_eq_eval_zero, coeff_polyOf_of_lt a (by omega : 0 < 5)]
      using ha0
  have hneg_le : negRoots P ≤ 1 := by
    have hdesc := (Polynomial.descartes_rule_of_signs_neg P).1
    rw [← negRoots_def, show P = polyOf a from rfl, signVariations_polyOf_comp_neg_eq hsign,
      sigmaBullet_five_signPreservations] at hdesc
    exact hdesc
  have h1 : X - C r₁ ≠ 0 := X_sub_C_ne_zero r₁
  have h2 : X - C r₂ ≠ 0 := X_sub_C_ne_zero r₂
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP_ne (by rw [hP_eq, h0, mul_zero])
  have hpos_eq : posRoots P = 2 := by
    have hroots : P.roots = (X - C r₁).roots + (X - C r₂).roots + Q.roots := by
      rw [hP_eq, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) hQ_ne),
        Polynomial.roots_mul (mul_ne_zero h1 h2)]
    have hQ_count : Q.roots.countP (0 < ·) = 0 := by
      rw [Multiset.countP_eq_zero]
      intro x hx hxpos
      have hx_ev : Q.eval x = 0 := (mem_roots hQ_ne).mp hx
      linarith [hQ_pos x hxpos.le]
    rw [posRoots_def, hroots, Multiset.countP_add, Multiset.countP_add,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, hQ_count]
    change Multiset.countP (0 < ·) (r₁ ::ₘ 0) + Multiset.countP (0 < ·) (r₂ ::ₘ 0) + 0 = 2
    rw [Multiset.countP_cons_of_pos _ hr₁, Multiset.countP_cons_of_pos _ (hr₁.trans hr₁₂),
      Multiset.countP_zero]
  have hcard_le : P.roots.card ≤ 2 + 1 := by
    rw [roots_card_eq_posRoots_add_negRoots hP_ne hP0_pos.ne']
    omega
  obtain ⟨M, hM_pos, hM_neg⟩ := exists_neg_eval_neg_of_monic_odd P hP_mon (by rw [hP_deg]; decide)
  obtain ⟨r₀, hr₀_mem, hr₀_ev⟩ :=
    exists_root_Ioo_of_mul_neg P (neg_lt_zero.mpr hM_pos) (mul_neg_of_neg_of_pos hM_neg hP0_pos)
  refine realizes_of_bounds hsign hcard_le {r₁, r₂} (Finset.card_pair hr₁₂.ne) ?_
    {r₀} (Finset.card_singleton r₀) ?_
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · refine ⟨hr₁, ?_⟩
      rw [IsRoot.def, show polyOf a = P from rfl, hP_eq]
      simp
    · refine ⟨hr₁.trans hr₁₂, ?_⟩
      rw [IsRoot.def, show polyOf a = P from rfl, hP_eq]
      simp
  · intro r hr
    rw [Finset.mem_singleton] at hr
    subst hr
    exact ⟨hr₀_mem.2, hr₀_ev⟩

/-- For all $0 < r_1 < r_2$, `coeffsOf 5 (stdDeg5Poly r₁ r₂)` lies in
$A(\sigma_\bullet, (2, 1))$. -/
theorem mem_realizationSet_stdDeg5Poly {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    coeffsOf 5 (stdDeg5Poly r₁ r₂) ∈ realizationSet (sigmaBullet 5 (by omega)) 2 1 := by
  have hsign := hasSignPattern_stdDeg5Poly hr₁ hr₁₂
  have hpoly : polyOf (coeffsOf 5 (stdDeg5Poly r₁ r₂)) = stdDeg5Poly r₁ r₂ :=
    polyOf_coeffsOf (monic_stdDeg5Poly r₁ r₂) (natDegree_stdDeg5Poly r₁ r₂)
  rw [mem_realizationSet_iff]
  refine realizes_deg5_of_factorization hr₁ hr₁₂ (Q := X ^ 3 + 1) ?_ ?_ hsign
  · rw [hpoly, stdDeg5Poly_def]
  · intro x hx
    simp only [eval_add, eval_pow, eval_X, eval_one]
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    linarith

/-! ### Two-stage homotopy and connectedness for $d = 5$ -/

private lemma multiset_pos_eq_pair {s : Multiset ℝ} (hnodup : s.Nodup)
    (hcard : s.card = 2) (hpos : ∀ r ∈ s, 0 < r) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ s = {r₁, r₂} := by
  obtain ⟨a, b, hs⟩ := Multiset.card_eq_two.mp hcard
  subst hs
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  have hne : a ≠ b := by
    simpa [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_singleton] using hnodup
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b, ha, hlt, rfl⟩
  · exact ⟨b, a, hb, hgt, Multiset.pair_comm a b⟩

private lemma exists_factorization_deg5_of_mem_realizationSet {a : Fin 5 → ℝ}
    (ha : a ∈ realizationSet (sigmaBullet 5 (by omega)) 2 1) :
    ∃ (r₁ r₂ : ℝ) (R : ℝ[X]), 0 < r₁ ∧ r₁ < r₂ ∧
      polyOf a = (X - C r₁) * (X - C r₂) * R ∧ (∀ x : ℝ, 0 ≤ x → 0 < R.eval x) := by
  rw [mem_realizationSet_iff, realizes_iff, mem_R3_iff] at ha
  rcases ha with ⟨⟨hmult, _⟩, hsign, hpos_cnt, _⟩
  set P := polyOf a
  have hP_ne : P ≠ 0 := polyOf_ne_zero a
  have hP_mon : P.Monic := monic_polyOf a
  have hP_deg : P.natDegree = 5 := natDegree_polyOf a
  have hP0_pos : 0 < P.eval 0 := by
    have h0 := (hasSignPattern_iff.mp hsign 0).2
    change decide (0 < a 0) = (sigmaBullet 5 (by omega)).signs 0 at h0
    rw [sigmaBullet_signs_zero] at h0
    have ha0 : 0 < a 0 := of_decide_eq_true h0
    simpa [P, ← Polynomial.coeff_zero_eq_eval_zero, coeff_polyOf_of_lt a (by omega : 0 < 5)]
      using ha0
  have hnodup : (P.roots.filter (0 < ·)).Nodup :=
    (Multiset.nodup_iff_count_le_one.mpr fun r ↦ by rw [count_roots]; exact hmult r).filter _
  have hcard : (P.roots.filter (0 < ·)).card = 2 := by
    rw [← Multiset.countP_eq_card_filter, ← posRoots_def, hpos_cnt]
  have hall_pos : ∀ r ∈ P.roots.filter (0 < ·), 0 < r := fun r hr ↦
    (Multiset.mem_filter.mp hr).2
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hfilt⟩ := multiset_pos_eq_pair hnodup hcard hall_pos
  have hr₁_root : P.IsRoot r₁ := by
    have hm : r₁ ∈ P.roots.filter (0 < ·) := by rw [hfilt]; simp
    exact (mem_roots hP_ne).mp (Multiset.mem_filter.mp hm).1
  have hr₂_root : P.IsRoot r₂ := by
    have hm : r₂ ∈ P.roots.filter (0 < ·) := by rw [hfilt]; simp
    exact (mem_roots hP_ne).mp (Multiset.mem_filter.mp hm).1
  obtain ⟨Q₁, hQ₁⟩ := dvd_iff_isRoot.mpr hr₁_root
  have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦ hP_ne (by rw [hQ₁, h0, mul_zero])
  have hr₂_Q₁ : Q₁.IsRoot r₂ := by
    have h0 := hr₂_root.eq_zero
    rw [hQ₁, eval_mul, eval_sub, eval_X, eval_C] at h0
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hr₁₂.ne')
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr hr₂_Q₁
  have hP_eq : P = (X - C r₁) * (X - C r₂) * R := by rw [hQ₁, hR, mul_assoc]
  have hR_mon : R.Monic := by
    have hm := hP_mon
    rw [hP_eq] at hm
    exact ((monic_X_sub_C r₁).mul (monic_X_sub_C r₂)).of_mul_monic_left hm
  have hR_ne0_nonneg : ∀ x : ℝ, 0 ≤ x → R.eval x ≠ 0 := by
    intro x hx hev
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · have h0 : P.eval 0 = 0 := by rw [hP_eq, eval_mul, hev, mul_zero]
      linarith
    · have hxP : P.IsRoot x := by rw [IsRoot.def, hP_eq, eval_mul, hev, mul_zero]
      have hx_mem : x ∈ P.roots.filter (0 < ·) :=
        Multiset.mem_filter.mpr ⟨(mem_roots hP_ne).mpr hxP, hxpos⟩
      rw [hfilt] at hx_mem
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx_mem
      obtain ⟨T, hT⟩ := dvd_iff_isRoot.mpr hev
      have hdvd_sq : (X - C x) ^ 2 ∣ P := by
        rcases hx_mem with rfl | rfl
        · exact ⟨(X - C r₂) * T, by rw [hP_eq, hT]; ring⟩
        · exact ⟨(X - C r₁) * T, by rw [hP_eq, hT]; ring⟩
      have hge2 : 2 ≤ P.rootMultiplicity x :=
        (Polynomial.le_rootMultiplicity_iff hP_ne).mpr hdvd_sq
      have hle1 := hmult x
      omega
  obtain ⟨M₀, _, hM₀⟩ := exists_large_pos_of_monic R hR_mon
  have hR_pos : ∀ x : ℝ, 0 ≤ x → 0 < R.eval x := by
    intro x hx
    by_contra hle
    have hlt : R.eval x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hR_ne0_nonneg x hx)
    let M : ℝ := max (x + 1) M₀
    have hxM : x < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hRM : 0 < R.eval M := hM₀ M (le_max_right _ _)
    obtain ⟨y, hy_mem, hy_ev⟩ := exists_root_Ioo_of_mul_neg R hxM (mul_neg_of_neg_of_pos hlt hRM)
    exact hR_ne0_nonneg y (hx.trans hy_mem.1.le) hy_ev
  exact ⟨r₁, r₂, R, hr₁, hr₁₂, hP_eq, hR_pos⟩

private lemma polyOf_convex {d : ℕ} (a b : Fin d → ℝ) (t : ℝ) :
    polyOf (fun j ↦ (1 - t) * a j + t * b j) = C (1 - t) * polyOf a + C t * polyOf b := by
  ext k
  rcases lt_trichotomy k d with hk | rfl | hk
  · simp only [coeff_polyOf_of_lt _ hk, coeff_add, coeff_C_mul]
  · simp only [coeff_polyOf_self, coeff_add, coeff_C_mul]
    ring
  · simp only [coeff_polyOf_of_gt _ hk, coeff_add, coeff_C_mul, mul_zero, add_zero]

private lemma hasSignPattern_convex {d : ℕ} {a b : Fin d → ℝ} {σ : SignPattern d}
    (ha : HasSignPattern a σ) (hb : HasSignPattern b σ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSignPattern (fun j ↦ (1 - t) * a j + t * b j) σ := by
  rw [hasSignPattern_iff]
  intro j
  have haj := hasSignPattern_iff.mp ha j
  have hbj := hasSignPattern_iff.mp hb j
  cases hσ : σ.signs j.castSucc
  · have han : a j < 0 :=
      lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (by simpa [hσ] using haj.2))) haj.1
    have hbn : b j < 0 :=
      lt_of_le_of_ne (not_lt.mp (of_decide_eq_false (by simpa [hσ] using hbj.2))) hbj.1
    have hcomb : (1 - t) * a j + t * b j < 0 := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simpa using han
      · have h1 : (1 - t) * a j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) han.le
        have h2 : t * b j < 0 := mul_neg_of_pos_of_neg ht0' hbn
        linarith
    exact ⟨hcomb.ne, decide_eq_false (not_lt.mpr hcomb.le)⟩
  · have hap : 0 < a j := of_decide_eq_true (by simpa [hσ] using haj.2)
    have hbp : 0 < b j := of_decide_eq_true (by simpa [hσ] using hbj.2)
    have hcomb : 0 < (1 - t) * a j + t * b j := by
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · simpa using hap
      · have h1 : 0 ≤ (1 - t) * a j := mul_nonneg (sub_nonneg.mpr ht1) hap.le
        have h2 : 0 < t * b j := mul_pos ht0' hbp
        linarith
    exact ⟨hcomb.ne', decide_eq_true hcomb⟩

private lemma convex_lt {t a₁ a₂ b₁ b₂ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : a₁ < b₁) (hb : a₂ < b₂) :
    (1 - t) * a₁ + t * a₂ < (1 - t) * b₁ + t * b₂ := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simpa using ha
  · nlinarith [mul_pos ht0' (sub_pos.mpr hb), mul_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr ha).le]

private lemma pos_convex {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - t) * a + t * b := by
  simpa using convex_lt ht0 ht1 ha hb

/-- **Theorem 1(2) ($d = 5$, path-connectedness)**: The realization set
$A(\sigma_\bullet, (2, 1))$ is path-connected (Section 3, Parts G–I). -/
theorem isPathConnected_realizationSet_deg5 :
    IsPathConnected (realizationSet (sigmaBullet 5 (by omega)) 2 1) := by
  let base : Fin 5 → ℝ := coeffsOf 5 (stdDeg5Poly (1 / 2) 2)
  have hbase : base ∈ realizationSet (sigmaBullet 5 (by omega)) 2 1 :=
    mem_realizationSet_stdDeg5Poly (by norm_num) (by norm_num)
  refine ⟨base, hbase, ?_⟩
  intro a ha
  obtain ⟨r₁, r₂, R, hr₁, hr₁₂, hP_eq, hR_pos⟩ :=
    exists_factorization_deg5_of_mem_realizationSet ha
  have ha_sign : HasSignPattern a (sigmaBullet 5 (by omega)) :=
    (realizes_iff.mp (mem_realizationSet_iff.mp ha)).2.1
  let b : Fin 5 → ℝ := coeffsOf 5 (stdDeg5Poly r₁ r₂)
  have hb_sign : HasSignPattern b (sigmaBullet 5 (by omega)) :=
    hasSignPattern_stdDeg5Poly hr₁ hr₁₂
  have hb_poly : polyOf b = stdDeg5Poly r₁ r₂ :=
    polyOf_coeffsOf (monic_stdDeg5Poly r₁ r₂) (natDegree_stdDeg5Poly r₁ r₂)
  have hj1 : JoinedIn (realizationSet (sigmaBullet 5 (by omega)) 2 1) a b := by
    refine ⟨⟨⟨fun t : unitInterval ↦ fun j ↦ (1 - (t : ℝ)) * a j + (t : ℝ) * b j,
        continuous_pi fun j ↦ by fun_prop⟩, by simp, by simp⟩, fun t ↦ ?_⟩
    dsimp only [ContinuousMap.coe_mk, Path.coe_mk']
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hsign_t : HasSignPattern (fun j ↦ (1 - (t : ℝ)) * a j + (t : ℝ) * b j)
        (sigmaBullet 5 (by omega)) :=
      hasSignPattern_convex ha_sign hb_sign ht0 ht1
    have hfac_t : polyOf (fun j ↦ (1 - (t : ℝ)) * a j + (t : ℝ) * b j) =
        (X - C r₁) * (X - C r₂) * (C (1 - (t : ℝ)) * R + C (t : ℝ) * (X ^ 3 + 1)) := by
      rw [polyOf_convex, hP_eq, hb_poly, stdDeg5Poly_def]
      ring
    have hQ_pos : ∀ x : ℝ, 0 ≤ x →
        0 < (C (1 - (t : ℝ)) * R + C (t : ℝ) * (X ^ 3 + 1)).eval x := by
      intro x hx
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
      exact pos_convex ht0 ht1 (hR_pos x hx) (by linarith [pow_nonneg hx 3])
    exact mem_realizationSet_iff.mpr
      (realizes_deg5_of_factorization hr₁ hr₁₂ hfac_t hQ_pos hsign_t)
  have hj2 : JoinedIn (realizationSet (sigmaBullet 5 (by omega)) 2 1) b base := by
    let γ : unitInterval → Fin 5 → ℝ := fun t ↦
      coeffsOf 5 (stdDeg5Poly ((1 - (t : ℝ)) * r₁ + (t : ℝ) * (1 / 2))
        ((1 - (t : ℝ)) * r₂ + (t : ℝ) * 2))
    have hγ_cont : Continuous γ := by
      refine continuous_pi fun j ↦ ?_
      fin_cases j <;> simp only [γ, coeffsOf_apply, coeff_stdDeg5Poly] <;> fun_prop
    refine ⟨⟨⟨γ, hγ_cont⟩, by simp [γ, b], by simp [γ, base]⟩, fun t ↦ ?_⟩
    dsimp only [ContinuousMap.coe_mk, Path.coe_mk', γ]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hr₁_t : 0 < (1 - (t : ℝ)) * r₁ + (t : ℝ) * (1 / 2) :=
      pos_convex ht0 ht1 hr₁ (by norm_num)
    have hr₁₂_t : (1 - (t : ℝ)) * r₁ + (t : ℝ) * (1 / 2) <
        (1 - (t : ℝ)) * r₂ + (t : ℝ) * 2 :=
      convex_lt ht0 ht1 hr₁₂ (by norm_num)
    exact mem_realizationSet_stdDeg5Poly hr₁_t hr₁₂_t
  exact (hj1.trans hj2).symm

/-- **Theorem 1(2) ($d = 5$)**: For $d = 5$, the set $A(\sigma_\bullet, (2, 1))$ is connected
(`\label{tmbasic}` (2)). -/
theorem theorem1_part2_deg5 :
    IsConnected (realizationSet (sigmaBullet 5 (by omega)) 2 1) :=
  isPathConnected_realizationSet_deg5.isConnected

/-- **Theorem 1(2)** (`\label{tmbasic}` (2)): For $d = 4$ and $d = 5$, the respective sets
$A(\sigma_\bullet, (2, 0))$ and $A(\sigma_\bullet, (2, 1))$ are connected. -/
theorem theorem1_part2 :
    IsConnected (realizationSet (sigmaBullet 4 (by omega)) 2 0) ∧
      IsConnected (realizationSet (sigmaBullet 5 (by omega)) 2 1) :=
  ⟨theorem1_part2_deg4, theorem1_part2_deg5⟩

end

end Papers.arxiv_2109_07182
