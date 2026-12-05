module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnna Farnham, Thomas C. Hull, Aubrey
   Rumbolt, "Rigid folding equations of degree-6 origami vertices", arXiv:2108.12483v2,
   https://arxiv.org/abs/2108.12483, DOI: https://doi.org/10.1098/rspa.2022.0051. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12483.TwoPair

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1-DOF Rigid Folding Existence for the Two-Pair `(112234)` Mode on `G₆₀`

Constructs a genuine 1-DOF non-self-intersecting rigid folding of `g60Pattern` with two-pair
`(112234)` symmetry (`arXiv:2108.12483v2`, Section 4.5, under standard Lean axioms), establishing
non-vacuity of `thm_112234` with strict four-angle separation `ρ₄ < 0 < ρ₂ < ρ₁ < ρ₃`.

## Main declarations

- `Papers.arxiv_2108_12483.exists_twoPair_isRigidFolding`: continuous 1-DOF rigid folding of
  `g60Pattern` through `0` with strict separation `ρ₄ t < 0 < ρ₂ t < t < ρ₃ t` on `(0, ε]`.
- `Papers.arxiv_2108_12483.exists_twoPair_inConfigSpace`: configuration-space witness
  `![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] ∈ InConfigSpace g60Pattern` with `ρ₄ < 0 < ρ₂ < ρ₁ < ρ₃`.

## Source correspondence

Section 4.5 of `FHR-degree-6-origami-2.tex` (`arXiv:2108.12483v2`,
``, ``).
-/

public section

namespace Papers.arxiv_2108_12483

open scoped Matrix

private lemma coe_inv_so3_eq_transpose (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ((Q⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
  have h1 : ((Q⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
      (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have h2 : (Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp Q.2.1
  calc ((Q⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)
      = ((Q⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          ((Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) := by
        rw [h2, mul_one]
    _ = (((Q⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (Q : Matrix (Fin 3) (Fin 3) ℝ)) * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
        rw [mul_assoc]
    _ = (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by rw [h1, one_mul]

private noncomputable def twoPairGap (ρ₁ ρ₂ : ℝ) : ℝ :=
  (24 * Real.cos ρ₁ + 24 * Real.cos ρ₂ + 6 * Real.cos (2 * ρ₁) +
      6 * Real.cos (2 * ρ₂) + 27 * Real.cos (2 * (ρ₁ + ρ₂)) -
      9 * Real.cos (2 * (ρ₁ - ρ₂))) -
    (24 * Real.cos (ρ₁ - 2 * ρ₂) + 24 * Real.cos (2 * ρ₁ - ρ₂) +
      24 * Real.cos (ρ₁ + ρ₂) + 40 * Real.cos (ρ₁ - ρ₂) - 34)

/-! #### 1-DOF existence and non-vacuity of two-pair `(112234)` rigid foldings -/

private lemma cos_sin_arctan_of_sq_add {a b : ℝ} (ha : 0 < a) (hsq : a ^ 2 + b ^ 2 = 3 / 4) :
    Real.cos (Real.arctan (b / a)) = a / (Real.sqrt 3 / 2) ∧
      Real.sin (Real.arctan (b / a)) = b / (Real.sqrt 3 / 2) := by
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt : Real.sqrt (1 + (b / a) ^ 2) = (Real.sqrt 3 / 2) / a := by
    have hrhs_nn : 0 ≤ (Real.sqrt 3 / 2) / a := by positivity
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hrhs_nn, div_pow, div_pow, div_pow]
    field_simp [ha.ne']
    nlinarith [hsq, hsq3]
  exact ⟨by rw [Real.cos_arctan, hsqrt]; field_simp [ha.ne', hs3_pos.ne'],
    by rw [Real.sin_arctan, hsqrt]; field_simp [ha.ne', hs3_pos.ne']⟩

/-- Exact `X-Z-X` Euler decomposition in `SO(3)` at `z`-angle `π / 3`: any `Q ∈ SO(3)` with
`Q 0 0 = 1 / 2`, `Q 0 1 < 0`, and `0 < Q 1 0` factors as
`rotX (arctan (Q 2 0 / Q 1 0)) * rotZ (π / 3) * rotX (arctan (Q 0 2 / (-Q 0 1)))`. -/
private lemma so3_eq_rotX_mul_rotZ_pi_div_three_mul_rotX
    (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h00 : (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 / 2)
    (h01 : (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 1 < 0)
    (h10 : 0 < (Q : Matrix (Fin 3) (Fin 3) ℝ) 1 0) :
    rotX (Real.arctan ((Q : Matrix (Fin 3) (Fin 3) ℝ) 2 0 /
        (Q : Matrix (Fin 3) (Fin 3) ℝ) 1 0)) *
      rotZ (Real.pi / 3) *
      rotX (Real.arctan ((Q : Matrix (Fin 3) (Fin 3) ℝ) 0 2 /
        (-(Q : Matrix (Fin 3) (Fin 3) ℝ) 0 1))) = Q := by
  have hcol0 : (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 0 ^ 2 +
      (Q : Matrix (Fin 3) (Fin 3) ℝ) 1 0 ^ 2 + (Q : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ^ 2 = 1 := by
    have h := congrFun (congrFun Q.2.1.1 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq, add_assoc] using h
  have hrow0 : (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 0 ^ 2 +
      (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ^ 2 + (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp Q.2.1) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq, add_assoc] using h
  have h10_sq : (Q : Matrix (Fin 3) (Fin 3) ℝ) 1 0 ^ 2 +
      (Q : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ^ 2 = 3 / 4 := by rw [h00] at hcol0; linarith
  have h01_sq : (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ^ 2 +
      (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 = 3 / 4 := by rw [h00] at hrow0; linarith
  have h01_sq' : (-(Q : Matrix (Fin 3) (Fin 3) ℝ) 0 1) ^ 2 +
      (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 = 3 / 4 := by rw [neg_sq]; exact h01_sq
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hcos3, hsin3⟩ := cos_sin_arctan_of_sq_add h10 h10_sq
  obtain ⟨hcos4, hsin4⟩ := cos_sin_arctan_of_sq_add (neg_pos.mpr h01) h01_sq'
  generalize Real.arctan ((Q : Matrix (Fin 3) (Fin 3) ℝ) 2 0 /
    (Q : Matrix (Fin 3) (Fin 3) ℝ) 1 0) = ρ₃ at hcos3 hsin3 ⊢
  generalize Real.arctan ((Q : Matrix (Fin 3) (Fin 3) ℝ) 0 2 /
    (-(Q : Matrix (Fin 3) (Fin 3) ℝ) 0 1)) = ρ₄ at hcos4 hsin4 ⊢
  let N : Matrix.specialOrthogonalGroup (Fin 3) ℝ := rotX (-ρ₃) * Q * rotX (-ρ₄)
  have hN00 : (N : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 / 2 := by
    simpa [N, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, -rotX_neg] using h00
  have hN01 : (N : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = -(Real.sqrt 3 / 2) := by
    simp only [N, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_rotX_apply,
      Real.cos_neg, Real.sin_neg, neg_neg, hcos4, hsin4]
    field_simp [hs3_pos.ne']
    ring_nf; linarith [h01_sq, hsq3]
  have hN10 : (N : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = Real.sqrt 3 / 2 := by
    simp only [N, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_rotX_apply,
      Real.cos_neg, Real.sin_neg, neg_neg, hcos3, hsin3]
    field_simp [hs3_pos.ne']
    ring_nf; linarith [h10_sq, hsq3]
  have hN20 : (N : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := by
    simp only [N, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_rotX_apply,
      Real.cos_neg, Real.sin_neg, neg_neg, hcos3, hsin3]
    field_simp [hs3_pos.ne']; ring
  let K : Matrix.specialOrthogonalGroup (Fin 3) ℝ := rotZ (-(Real.pi / 3)) * N
  have hK00 : (K : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 := by
    simp only [K, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_rotZ_apply,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three, hN00, hN10]
    ring_nf; rw [hsq3]; norm_num
  have hK10 : (K : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := by
    simp only [K, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_rotZ_apply,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three, hN00, hN10]
    ring
  have hK20 : (K : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := by
    simp only [K, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_rotZ_apply, hN20]
    ring
  have hKrow0 : (K : Matrix (Fin 3) (Fin 3) ℝ) 0 0 ^ 2 +
      (K : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ^ 2 + (K : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp K.2.1) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq, add_assoc] using h
  have hK01 : (K : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0 := by
    have hsq : (K : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ^ 2 = 0 := by
      rw [hK00] at hKrow0
      linarith [sq_nonneg ((K : Matrix (Fin 3) (Fin 3) ℝ) 0 1),
        sq_nonneg ((K : Matrix (Fin 3) (Fin 3) ℝ) 0 2)]
    exact sq_eq_zero_iff.mp hsq
  have hK02 : (K : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0 := by
    have hsq : (K : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 = 0 := by
      rw [hK00, hK01] at hKrow0; linarith
    exact sq_eq_zero_iff.mp hsq
  have hNK : N = rotZ (Real.pi / 3) * K := by simp only [K, rotZ_neg]; group
  have hK11 : (K : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 1 := by
    have h := congrFun (congrFun (congrArg Subtype.val hNK) 0) 1
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, coe_rotZ_apply,
      Real.cos_pi_div_three, Real.sin_pi_div_three, hN01, hK01] at h
    have hmul : Real.sqrt 3 * (K : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = Real.sqrt 3 * 1 := by linarith
    exact mul_left_cancel₀ hs3_pos.ne' hmul
  have hKrow1 : (K : Matrix (Fin 3) (Fin 3) ℝ) 1 0 ^ 2 +
      (K : Matrix (Fin 3) (Fin 3) ℝ) 1 1 ^ 2 + (K : Matrix (Fin 3) (Fin 3) ℝ) 1 2 ^ 2 = 1 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp K.2.1) 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq, add_assoc] using h
  have hKcol1 : (K : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ^ 2 +
      (K : Matrix (Fin 3) (Fin 3) ℝ) 1 1 ^ 2 + (K : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 = 1 := by
    have h := congrFun (congrFun K.2.1.1 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq, add_assoc] using h
  have hK12 : (K : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 := by
    have hsq : (K : Matrix (Fin 3) (Fin 3) ℝ) 1 2 ^ 2 = 0 := by
      rw [hK10, hK11] at hKrow1; linarith
    exact sq_eq_zero_iff.mp hsq
  have hK21 : (K : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by
    have hsq : (K : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 = 0 := by
      rw [hK01, hK11] at hKcol1; linarith
    exact sq_eq_zero_iff.mp hsq
  have hK22 : (K : Matrix (Fin 3) (Fin 3) ℝ) 2 2 = 1 := by
    have hdet : (K : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := K.2.2
    rw [Matrix.det_fin_three, hK00, hK01, hK02, hK10, hK11, hK12, hK20, hK21] at hdet
    linarith
  have hK_one : K = 1 := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hK00, hK01, hK02, hK10, hK11, hK12, hK20, hK21, hK22]
  calc rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₄
      = rotX ρ₃ * rotZ (Real.pi / 3) * K * rotX ρ₄ := by rw [hK_one, mul_one]
    _ = Q := by simp only [K, N, rotX_neg, rotZ_neg]; group

private noncomputable def twoPairPrefix (ρ₁ ρ₂ : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotZ (Real.pi / 3) * rotX ρ₁ * rotZ (Real.pi / 3) * rotX ρ₁ * rotZ (Real.pi / 3) *
    rotX ρ₂ * rotZ (Real.pi / 3) * rotX ρ₂ * rotZ (Real.pi / 3)

private lemma belcastroHullProduct_twoPair_of_eq_inv {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₄ = (twoPairPrefix ρ₁ ρ₂)⁻¹) :
    belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1 := by
  rw [belcastroHullProduct_g60Pattern]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  calc rotX ρ₁ * rotZ (Real.pi / 3) * (rotX ρ₁ * rotZ (Real.pi / 3)) *
          (rotX ρ₂ * rotZ (Real.pi / 3)) * (rotX ρ₂ * rotZ (Real.pi / 3)) *
          (rotX ρ₃ * rotZ (Real.pi / 3)) * (rotX ρ₄ * rotZ (Real.pi / 3))
      = (rotZ (Real.pi / 3))⁻¹ * twoPairPrefix ρ₁ ρ₂ *
          (rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₄) * rotZ (Real.pi / 3) := by
        simp only [twoPairPrefix]; group
    _ = (rotZ (Real.pi / 3))⁻¹ * twoPairPrefix ρ₁ ρ₂ *
          (twoPairPrefix ρ₁ ρ₂)⁻¹ * rotZ (Real.pi / 3) := by rw [h]
    _ = 1 := by group

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

private lemma cube_sqrt_three : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
  calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
    _ = 3 * Real.sqrt 3 := by rw [sq_sqrt_three]

private lemma pow_four_sqrt_three : Real.sqrt 3 ^ 4 = 9 := by
  calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
    _ = 9 := by rw [sq_sqrt_three]; norm_num

private lemma pow_five_sqrt_three : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
  calc Real.sqrt 3 ^ 5 = (Real.sqrt 3 ^ 2) ^ 2 * Real.sqrt 3 := by ring
    _ = 9 * Real.sqrt 3 := by rw [sq_sqrt_three]; ring

private lemma so3_entry_zero (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    (Q : Matrix (Fin 3) (Fin 3) ℝ) i 0 =
      ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (![1, 0, 0] : Fin 3 → ℝ)) i := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma so3_entry_two (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (i : Fin 3) :
    (Q : Matrix (Fin 3) (Fin 3) ℝ) i 2 =
      ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (![0, 0, 1] : Fin 3 → ℝ)) i := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma twoPairPrefix_mulVec_expand (ρ₁ ρ₂ : ℝ) (v : Fin 3 → ℝ) :
    (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v =
      (rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ((rotX ρ₁ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          ((rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            ((rotX ρ₁ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              ((rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                ((rotX ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                  ((rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                    ((rotX ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
                      ((rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)))))))) := by
  dsimp only [twoPairPrefix]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]

private lemma twoPairPrefix_00_eq (ρ₁ ρ₂ : ℝ) :
    256 * (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 0 =
      128 - 3 * twoPairGap ρ₁ ρ₂ := by
  rw [so3_entry_zero, twoPairPrefix_mulVec_expand]
  dsimp only [twoPairGap]
  simp only [rotX_mulVec, rotZ_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hc_add2 : Real.cos (2 * (ρ₁ + ρ₂)) =
      Real.cos (2 * ρ₁) * Real.cos (2 * ρ₂) - Real.sin (2 * ρ₁) * Real.sin (2 * ρ₂) := by
    rw [mul_add, Real.cos_add]
  have hc_sub2 : Real.cos (2 * (ρ₁ - ρ₂)) =
      Real.cos (2 * ρ₁) * Real.cos (2 * ρ₂) + Real.sin (2 * ρ₁) * Real.sin (2 * ρ₂) := by
    rw [mul_sub, Real.cos_sub]
  have hc_12 : Real.cos (ρ₁ - 2 * ρ₂) =
      Real.cos ρ₁ * Real.cos (2 * ρ₂) + Real.sin ρ₁ * Real.sin (2 * ρ₂) := Real.cos_sub _ _
  have hc_21 : Real.cos (2 * ρ₁ - ρ₂) =
      Real.cos (2 * ρ₁) * Real.cos ρ₂ + Real.sin (2 * ρ₁) * Real.sin ρ₂ := Real.cos_sub _ _
  rw [hc_add2, hc_sub2, hc_12, hc_21, Real.cos_add, Real.cos_sub,
    Real.cos_two_mul, Real.cos_two_mul, Real.sin_two_mul, Real.sin_two_mul]
  ring_nf
  simp only [sq_sqrt_three, pow_four_sqrt_three, Real.sin_sq]
  ring

private lemma twoPairPrefix_10_eq (ρ₁ ρ₂ : ℝ) :
    (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 =
      (Real.sqrt 3 / 32) *
        (9 * Real.cos ρ₁ ^ 2 * Real.cos ρ₂ ^ 2 - 6 * Real.cos ρ₁ ^ 2 * Real.cos ρ₂ -
          3 * Real.cos ρ₁ ^ 2 - 18 * Real.cos ρ₁ * Real.cos ρ₂ ^ 2 -
          18 * Real.cos ρ₁ * Real.cos ρ₂ * Real.sin ρ₁ * Real.sin ρ₂ -
          6 * Real.cos ρ₁ * Real.sin ρ₁ * Real.sin ρ₂ + 10 * Real.cos ρ₁ -
          15 * Real.cos ρ₂ ^ 2 + 18 * Real.cos ρ₂ * Real.sin ρ₁ * Real.sin ρ₂ -
          2 * Real.cos ρ₂ + 6 * Real.sin ρ₁ * Real.sin ρ₂ + 9) := by
  rw [so3_entry_zero, twoPairPrefix_mulVec_expand]
  simp only [rotX_mulVec, rotZ_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring_nf; simp only [cube_sqrt_three, pow_five_sqrt_three, Real.sin_sq]; ring

private lemma twoPairPrefix_20_eq (ρ₁ ρ₂ : ℝ) :
    (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 2 0 =
      (Real.sqrt 3 / 16) *
        (18 * Real.cos ρ₁ ^ 2 * Real.cos ρ₂ * Real.sin ρ₂ +
          6 * Real.cos ρ₁ ^ 2 * Real.sin ρ₂ +
          9 * Real.cos ρ₁ * Real.cos ρ₂ ^ 2 * Real.sin ρ₁ -
          6 * Real.cos ρ₁ * Real.cos ρ₂ * Real.sin ρ₁ -
          3 * Real.cos ρ₁ * Real.sin ρ₁ - 9 * Real.cos ρ₂ ^ 2 * Real.sin ρ₁ -
          6 * Real.cos ρ₂ * Real.sin ρ₁ - 6 * Real.cos ρ₂ * Real.sin ρ₂ +
          7 * Real.sin ρ₁ - 2 * Real.sin ρ₂) := by
  rw [so3_entry_zero, twoPairPrefix_mulVec_expand]
  simp only [rotX_mulVec, rotZ_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring_nf; simp only [cube_sqrt_three, Real.sin_sq]; ring

private lemma twoPairPrefix_01_eq (ρ₁ ρ₂ : ℝ) :
    (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 1 =
      -(twoPairPrefix (-ρ₂) (-ρ₁) : Matrix (Fin 3) (Fin 3) ℝ) 1 0 := by
  have hinv : (twoPairPrefix ρ₁ ρ₂)⁻¹ =
      rotZ (-(Real.pi / 3)) * rotX (-ρ₂) * rotZ (-(Real.pi / 3)) * rotX (-ρ₂) *
        rotZ (-(Real.pi / 3)) * rotX (-ρ₁) * rotZ (-(Real.pi / 3)) * rotX (-ρ₁) *
        rotZ (-(Real.pi / 3)) := by
    simp only [twoPairPrefix, rotX_neg, rotZ_neg]; group
  have hdiag : ((twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ)) 0 1 =
      (((twoPairPrefix ρ₁ ρ₂)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) 1 0 := by
    rw [coe_inv_so3_eq_transpose]; rfl
  rw [hdiag, twoPairPrefix_10_eq, so3_entry_zero]
  have hm := congrFun (congrArg
    (fun Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (![1, 0, 0] : Fin 3 → ℝ)) hinv) 1
  rw [hm]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, rotX_mulVec, rotZ_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring_nf; simp only [cube_sqrt_three, pow_five_sqrt_three, Real.sin_sq]; ring

private lemma twoPairPrefix_02_eq (ρ₁ ρ₂ : ℝ) :
    (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 2 =
      (Real.sqrt 3 / 16) *
        (9 * Real.cos ρ₁ ^ 2 * Real.cos ρ₂ * Real.sin ρ₂ -
          9 * Real.cos ρ₁ ^ 2 * Real.sin ρ₂ +
          18 * Real.cos ρ₁ * Real.cos ρ₂ ^ 2 * Real.sin ρ₁ -
          6 * Real.cos ρ₁ * Real.cos ρ₂ * Real.sin ρ₂ -
          6 * Real.cos ρ₁ * Real.sin ρ₁ - 6 * Real.cos ρ₁ * Real.sin ρ₂ +
          6 * Real.cos ρ₂ ^ 2 * Real.sin ρ₁ - 3 * Real.cos ρ₂ * Real.sin ρ₂ -
          2 * Real.sin ρ₁ + 7 * Real.sin ρ₂) := by
  rw [so3_entry_two, twoPairPrefix_mulVec_expand]
  simp only [rotX_mulVec, rotZ_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_pi_div_three, Real.sin_pi_div_three]
  ring_nf; simp only [cube_sqrt_three, Real.sin_sq]; ring

private lemma cos_le_one_sub_sq_div_two_add_fourth {x : ℝ} (hx : |x| ≤ 1) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have habs : 0 ≤ |x| / 2 ∧ |x| / 2 ≤ 1 / 2 := by constructor <;> linarith [abs_nonneg x]
  have hc : Real.cos x = 1 - 2 * Real.sin (|x| / 2) ^ 2 := by
    calc Real.cos x = Real.cos |x| := (Real.cos_abs x).symm
      _ = Real.cos (2 * (|x| / 2)) := by congr 1; ring
      _ = 1 - 2 * Real.sin (|x| / 2) ^ 2 := by
          rw [Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq (|x| / 2)]
  have hs_lo : |x| / 2 - (|x| / 2) ^ 3 / 6 ≤ Real.sin (|x| / 2) :=
    Real.sin_ge_sub_cube habs.1
  have hsq_le : (|x| / 2) ^ 2 ≤ 1 / 4 := by nlinarith [habs.1, habs.2]
  have hpos : 0 ≤ |x| / 2 - (|x| / 2) ^ 3 / 6 := by nlinarith [habs.1, hsq_le]
  have hsq : (|x| / 2 - (|x| / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (|x| / 2) ^ 2 := by
    nlinarith [hs_lo, hpos]
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have hx4 : |x| ^ 4 = x ^ 4 := by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = x ^ 4 := by rw [hx2]; ring
  have hpow6 : 0 ≤ (|x| / 2) ^ 6 := by positivity
  rw [hc]
  nlinarith [hsq, hx2, hx4, hpow6]

private lemma twoPairGap_zero_right_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 20) :
    0 < twoPairGap t 0 := by
  have hg : twoPairGap t 0 = 64 * (1 - Real.cos t) := by
    dsimp only [twoPairGap]
    simp only [Real.cos_zero, mul_zero, add_zero, sub_zero]
    ring
  rw [hg]
  have hlt : Real.cos t < 1 := by
    have hcos_two : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_gt_three])
    nlinarith [sq_pos_of_pos hsin_pos]
  linarith

private lemma twoPairGap_quarter_neg {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 20) :
    twoPairGap t (t / 4) < 0 := by
  have hb_lo : ∀ k : ℝ, 1 - (k * t) ^ 2 / 2 ≤ Real.cos (k * t) :=
    fun k ↦ Real.one_sub_sq_div_two_le_cos
  have hb_hi : ∀ k : ℝ, |k| ≤ 3 →
      Real.cos (k * t) ≤ 1 - (k * t) ^ 2 / 2 + (k * t) ^ 4 / 24 := by
    intro k hk
    refine cos_le_one_sub_sq_div_two_add_fourth ?_
    rw [abs_mul, abs_of_pos ht0]
    nlinarith
  have h1 := hb_hi 1 (by norm_num)
  have h2 := hb_hi (1 / 4) (by norm_num)
  have h3 := hb_hi 2 (by norm_num)
  have h4 := hb_hi (1 / 2) (by norm_num)
  have h5 := hb_hi (5 / 2) (by norm_num)
  have h6 := hb_lo (3 / 2)
  have h7 := hb_lo (1 / 2)
  have h8 := hb_lo (7 / 4)
  have h9 := hb_lo (5 / 4)
  have h10 := hb_lo (3 / 4)
  have heq : twoPairGap t (t / 4) =
      24 * Real.cos (1 * t) + 24 * Real.cos ((1 / 4) * t) + 6 * Real.cos (2 * t) +
        6 * Real.cos ((1 / 2) * t) + 27 * Real.cos ((5 / 2) * t) -
        9 * Real.cos ((3 / 2) * t) - 24 * Real.cos ((1 / 2) * t) -
        24 * Real.cos ((7 / 4) * t) - 24 * Real.cos ((5 / 4) * t) -
        40 * Real.cos ((3 / 4) * t) + 34 := by
    dsimp only [twoPairGap]
    have e1 : Real.cos t = Real.cos (1 * t) := by rw [one_mul]
    have e2 : t / 4 = (1 / 4) * t := by ring
    have e3 : 2 * (t / 4) = (1 / 2) * t := by ring
    have e4 : 2 * (t + t / 4) = (5 / 2) * t := by ring
    have e5 : 2 * (t - t / 4) = (3 / 2) * t := by ring
    have e6 : t - 2 * (t / 4) = (1 / 2) * t := by ring
    have e7 : 2 * t - t / 4 = (7 / 4) * t := by ring
    have e8 : t + t / 4 = (5 / 4) * t := by ring
    have e9 : t - t / 4 = (3 / 4) * t := by ring
    rw [e6, e3, e4, e5, e7, e8, e9, e2, e1]
    ring
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht0
  have ht4 : t ^ 4 ≤ (1 / 400) * t ^ 2 := by
    have ht2_le : t ^ 2 ≤ 1 / 400 := by nlinarith [ht0, ht1]
    nlinarith [ht2, ht2_le]
  rw [heq]
  linarith [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ht2, ht4]

private noncomputable def twoPairGapDeriv (t y : ℝ) : ℝ :=
  -24 * Real.sin y - 12 * Real.sin (2 * y) - 54 * Real.sin (2 * (t + y)) -
    18 * Real.sin (2 * (t - y)) - 48 * Real.sin (t - 2 * y) -
    24 * Real.sin (2 * t - y) + 24 * Real.sin (t + y) - 40 * Real.sin (t - y)

private lemma hasDerivAt_twoPairGap (t y : ℝ) :
    HasDerivAt (twoPairGap t) (twoPairGapDeriv t y) y := by
  have hd_cos : ∀ (a b : ℝ),
      HasDerivAt (fun z ↦ Real.cos (a * z + b)) (-a * Real.sin (a * y + b)) y := by
    intro a b
    have hlin : HasDerivAt (fun z ↦ a * z + b) a y := by
      simpa using ((hasDerivAt_id y).const_mul a).add_const b
    simpa [mul_comm, neg_mul] using hlin.cos
  have hfn : twoPairGap t = fun z ↦
      24 * Real.cos (1 * z + 0) + 6 * Real.cos (2 * z + 0) +
        27 * Real.cos (2 * z + 2 * t) - 9 * Real.cos ((-2) * z + 2 * t) -
        24 * Real.cos ((-2) * z + t) - 24 * Real.cos ((-1) * z + 2 * t) -
        24 * Real.cos (1 * z + t) - 40 * Real.cos ((-1) * z + t) +
        (24 * Real.cos t + 6 * Real.cos (2 * t) + 34) := by
    funext z; dsimp only [twoPairGap]
    have e1 : 2 * (t + z) = 2 * z + 2 * t := by ring
    have e2 : 2 * (t - z) = (-2) * z + 2 * t := by ring
    have e3 : t - 2 * z = (-2) * z + t := by ring
    have e4 : 2 * t - z = (-1) * z + 2 * t := by ring
    have e5 : t + z = 1 * z + t := by ring
    have e6 : t - z = (-1) * z + t := by ring
    have e7 : 1 * z + 0 = z := by ring
    have e8 : 2 * z + 0 = 2 * z := by ring
    rw [e1, e2, e3, e4, e5, e6, e7, e8]; ring
  rw [hfn]
  have hd := (((((((hd_cos 1 0).const_mul 24 |>.add ((hd_cos 2 0).const_mul 6))
    |>.add ((hd_cos 2 (2 * t)).const_mul 27))
    |>.sub ((hd_cos (-2) (2 * t)).const_mul 9))
    |>.sub ((hd_cos (-2) t).const_mul 24))
    |>.sub ((hd_cos (-1) (2 * t)).const_mul 24))
    |>.sub ((hd_cos 1 t).const_mul 24))
    |>.sub ((hd_cos (-1) t).const_mul 40)
    |>.add_const (24 * Real.cos t + 6 * Real.cos (2 * t) + 34)
  refine hd.congr_deriv ?_
  dsimp only [twoPairGapDeriv]
  have e1 : 2 * y + 2 * t = 2 * (t + y) := by ring
  have e2 : -2 * y + 2 * t = 2 * (t - y) := by ring
  have e3 : -2 * y + t = t - 2 * y := by ring
  have e4 : -1 * y + 2 * t = 2 * t - y := by ring
  have e5 : 1 * y + t = t + y := by ring
  have e6 : -1 * y + t = t - y := by ring
  have e7 : 1 * y + 0 = y := by ring
  have e8 : 2 * y + 0 = 2 * y := by ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8]; ring

private lemma twoPairGap_strictAntiOn {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 20) :
    StrictAntiOn (twoPairGap t) (Set.Icc (-t / 4) (t / 4)) := by
  have hcont : ContinuousOn (twoPairGap t) (Set.Icc (-t / 4) (t / 4)) :=
    fun y _ ↦ (hasDerivAt_twoPairGap t y).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun y hy ↦ ?_
  have hyIcc : y ∈ Set.Icc (-t / 4) (t / 4) := interior_subset hy
  rw [(hasDerivAt_twoPairGap t y).deriv]
  have hsin_err : ∀ u : ℝ, |u| ≤ 3 * t → |u - Real.sin u| ≤ 5 * t ^ 3 := by
    intro u hu
    have h6 := Real.abs_sub_sin_le u
    have hcube : |u| ^ 3 ≤ 27 * t ^ 3 := by
      have hnn : 0 ≤ |u| := abs_nonneg u
      nlinarith [sq_nonneg (|u| - 3 * t), sq_nonneg |u|, sq_nonneg t]
    have ht3_nn : 0 ≤ t ^ 3 := by positivity
    linarith
  have b1 := abs_le.mp (hsin_err y
    (abs_le.mpr ⟨by linarith [ht0, hyIcc.1], by linarith [ht0, hyIcc.2]⟩))
  have b2 := abs_le.mp (hsin_err (2 * y)
    (abs_le.mpr ⟨by linarith [ht0, hyIcc.1], by linarith [ht0, hyIcc.2]⟩))
  have b3 := abs_le.mp (hsin_err (2 * (t + y))
    (abs_le.mpr ⟨by linarith [ht0, hyIcc.1], by linarith [ht0, hyIcc.2]⟩))
  have b4 := abs_le.mp (hsin_err (2 * (t - y))
    (abs_le.mpr ⟨by linarith [ht0, hyIcc.1, hyIcc.2], by linarith [ht0, hyIcc.1, hyIcc.2]⟩))
  have b5 := abs_le.mp (hsin_err (t - 2 * y)
    (abs_le.mpr ⟨by linarith [ht0, hyIcc.1, hyIcc.2], by linarith [ht0, hyIcc.1, hyIcc.2]⟩))
  have b6 := abs_le.mp (hsin_err (2 * t - y)
    (abs_le.mpr ⟨by linarith [ht0, hyIcc.1, hyIcc.2], by linarith [ht0, hyIcc.1, hyIcc.2]⟩))
  have b7 := abs_le.mp (hsin_err (t + y)
    (abs_le.mpr ⟨by linarith [ht0, hyIcc.1, hyIcc.2], by linarith [ht0, hyIcc.1, hyIcc.2]⟩))
  have b8 := abs_le.mp (hsin_err (t - y)
    (abs_le.mpr ⟨by linarith [ht0, hyIcc.1, hyIcc.2], by linarith [ht0, hyIcc.1, hyIcc.2]⟩))
  have ht2 : t ^ 2 ≤ 1 / 400 := by nlinarith [ht0, ht1]
  have ht3 : t ^ 3 ≤ (1 / 400) * t := by nlinarith [ht0, ht2]
  dsimp only [twoPairGapDeriv]
  linarith [hyIcc.2, ht0, ht3, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2,
    b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2]

private lemma twoPairGap_neg_neg (t y : ℝ) : twoPairGap (-t) (-y) = twoPairGap t y := by
  dsimp only [twoPairGap]
  have e1 : 2 * (-t) = -(2 * t) := by ring
  have e2 : 2 * (-y) = -(2 * y) := by ring
  have e3 : 2 * (-t + -y) = -(2 * (t + y)) := by ring
  have e4 : 2 * (-t - -y) = -(2 * (t - y)) := by ring
  have e5 : -t - 2 * (-y) = -(t - 2 * y) := by ring
  have e6 : 2 * (-t) - -y = -(2 * t - y) := by ring
  have e7 : -t + -y = -(t + y) := by ring
  have e8 : -t - -y = -(t - y) := by ring
  rw [e5, e6, e1, e2, e3, e4, e7, e8]
  simp only [Real.cos_neg]

private lemma existsUnique_twoPairRho2 (t : ℝ) (ht : |t| ≤ 1 / 20) :
    ∃! y : ℝ, |y| ≤ |t| / 4 ∧ twoPairGap t y = 0 := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have ht_pos : 0 < -t := neg_pos.mpr hneg
    have ht_le : -t ≤ 1 / 20 := by linarith [(abs_le.mp ht).1]
    have hanti := twoPairGap_strictAntiOn ht_pos ht_le
    have hcont : ContinuousOn (twoPairGap (-t)) (Set.Icc 0 ((-t) / 4)) :=
      fun z _ ↦ (hasDerivAt_twoPairGap (-t) z).continuousAt.continuousWithinAt
    have hivt := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ (-t) / 4) hcont
    obtain ⟨z, hzIcc, hz0⟩ := hivt ⟨(twoPairGap_quarter_neg ht_pos ht_le).le,
      (twoPairGap_zero_right_pos ht_pos ht_le).le⟩
    refine ⟨-z, ⟨?_, ?_⟩, ?_⟩
    · rw [abs_neg, abs_of_neg hneg, abs_of_nonneg hzIcc.1]; exact hzIcc.2
    · have hnn := twoPairGap_neg_neg (-t) z
      simpa using hnn.trans hz0
    · rintro y ⟨hy_abs, hy0⟩
      rw [abs_of_neg hneg] at hy_abs
      have hmyIcc : -y ∈ Set.Icc (-(-t) / 4) ((-t) / 4) := by
        have := abs_le.mp hy_abs; exact ⟨by linarith, by linarith⟩
      have hzIcc' : z ∈ Set.Icc (-(-t) / 4) ((-t) / 4) :=
        ⟨by linarith [hzIcc.1], hzIcc.2⟩
      have hmy0 : twoPairGap (-t) (-y) = 0 := by simpa [twoPairGap_neg_neg] using hy0
      have heq : -y = z := hanti.injOn hmyIcc hzIcc' (hmy0.trans hz0.symm)
      linarith
  · refine ⟨0, ⟨by simp, by simp [twoPairGap]; ring⟩, fun y ⟨hy, _⟩ ↦ ?_⟩
    simpa using hy
  · have ht_le : t ≤ 1 / 20 := (abs_le.mp ht).2
    have hanti := twoPairGap_strictAntiOn hpos ht_le
    have hcont : ContinuousOn (twoPairGap t) (Set.Icc 0 (t / 4)) :=
      fun z _ ↦ (hasDerivAt_twoPairGap t z).continuousAt.continuousWithinAt
    have hivt := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ t / 4) hcont
    obtain ⟨z, hzIcc, hz0⟩ := hivt ⟨(twoPairGap_quarter_neg hpos ht_le).le,
      (twoPairGap_zero_right_pos hpos ht_le).le⟩
    refine ⟨z, ⟨?_, hz0⟩, ?_⟩
    · rw [abs_of_pos hpos, abs_of_nonneg hzIcc.1]; exact hzIcc.2
    · rintro y ⟨hy_abs, hy0⟩
      rw [abs_of_pos hpos] at hy_abs
      have hyIcc : y ∈ Set.Icc (-t / 4) (t / 4) := by
        have := abs_le.mp hy_abs; exact ⟨by linarith, by linarith⟩
      have hzIcc' : z ∈ Set.Icc (-t / 4) (t / 4) := ⟨by linarith [hzIcc.1], hzIcc.2⟩
      exact hanti.injOn hyIcc hzIcc' (hy0.trans hz0.symm)

private noncomputable def clampSmall (x : ℝ) : ℝ :=
  max (-1 / 20) (min (1 / 20) x)

private lemma continuous_clampSmall : Continuous clampSmall :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_clampSmall_le (x : ℝ) : |clampSmall x| ≤ 1 / 20 := by
  dsimp only [clampSmall]
  rw [abs_le, show -(1 / 20 : ℝ) = -1 / 20 by ring]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clampSmall_eq_of_abs_le {x : ℝ} (hx : |x| ≤ 1 / 20) : clampSmall x = x := by
  have h := abs_le.mp hx
  have h1 : (-1 / 20 : ℝ) ≤ x := by linarith [h.1]
  simp only [clampSmall, min_eq_right h.2, max_eq_right h1]

private noncomputable def twoPairRho2Fn (x : ℝ) : ℝ :=
  Classical.choose (existsUnique_twoPairRho2 (clampSmall x) (abs_clampSmall_le x)).exists

private lemma twoPairRho2Fn_spec (x : ℝ) :
    |twoPairRho2Fn x| ≤ |clampSmall x| / 4 ∧
      twoPairGap (clampSmall x) (twoPairRho2Fn x) = 0 :=
  Classical.choose_spec (existsUnique_twoPairRho2 (clampSmall x) (abs_clampSmall_le x)).exists

private lemma continuous_twoPairGap_uncurry :
    Continuous fun p : ℝ × ℝ ↦ twoPairGap p.1 p.2 := by
  dsimp only [twoPairGap]
  fun_prop

private lemma continuous_twoPairRho2Fn : Continuous twoPairRho2Fn := by
  refine SeqContinuous.continuous fun u x₀ hu ↦ ?_
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε_pos, hex⟩ := hnot
  let idx : ℕ → ℕ := fun k ↦ Nat.recOn k (Classical.choose (hex 0))
    fun m prev ↦ Classical.choose (hex (prev + 1))
  have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ fun m ↦ by
    have hm := (Classical.choose_spec (hex (idx m + 1))).1
    change idx m < Classical.choose (hex (idx m + 1))
    omega
  have hidx_dist : ∀ k : ℕ, ε ≤ dist (twoPairRho2Fn (u (idx k))) (twoPairRho2Fn x₀) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ m => exact (Classical.choose_spec (hex (idx m + 1))).2
  have hmem_cpt : ∀ k : ℕ, twoPairRho2Fn (u (idx k)) ∈ Set.Icc (-1 / 80 : ℝ) (1 / 80) := by
    intro k
    have hbd := (twoPairRho2Fn_spec (u (idx k))).1
    have hc := abs_clampSmall_le (u (idx k))
    have habs : |twoPairRho2Fn (u (idx k))| ≤ 1 / 80 := by linarith
    have h := abs_le.mp habs
    exact ⟨by linarith, h.2⟩
  obtain ⟨y₀, _, sub, hsub_mono, hy_lim⟩ := isCompact_Icc.tendsto_subseq hmem_cpt
  have hsub_u : Filter.Tendsto (fun m ↦ u (idx (sub m))) Filter.atTop (nhds x₀) :=
    hu.comp (hidx_mono.comp hsub_mono).tendsto_atTop
  have hclamp_lim : Filter.Tendsto (fun m ↦ clampSmall (u (idx (sub m))))
      Filter.atTop (nhds (clampSmall x₀)) :=
    (continuous_clampSmall.continuousAt.tendsto).comp hsub_u
  have habs_lim : |y₀| ≤ |clampSmall x₀| / 4 := by
    refine le_of_tendsto_of_tendsto (continuous_abs.continuousAt.tendsto.comp hy_lim)
      ((continuous_abs.continuousAt.tendsto.comp hclamp_lim).div_const 4)
      (Filter.Eventually.of_forall fun m ↦ (twoPairRho2Fn_spec (u (idx (sub m)))).1)
  have hgap_lim : twoPairGap (clampSmall x₀) y₀ = 0 := by
    have h1 := (continuous_twoPairGap_uncurry.tendsto (clampSmall x₀, y₀)).comp
      (hclamp_lim.prodMk_nhds hy_lim)
    have h1' : Filter.Tendsto (fun _ : ℕ ↦ (0 : ℝ)) Filter.atTop
        (nhds (twoPairGap (clampSmall x₀) y₀)) :=
      h1.congr fun m ↦ (twoPairRho2Fn_spec (u (idx (sub m)))).2
    exact tendsto_nhds_unique h1' tendsto_const_nhds
  have hy_eq : y₀ = twoPairRho2Fn x₀ :=
    (existsUnique_twoPairRho2 (clampSmall x₀) (abs_clampSmall_le x₀)).unique
      ⟨habs_lim, hgap_lim⟩ (twoPairRho2Fn_spec x₀)
  have hdist_lim : Filter.Tendsto
      (fun m ↦ dist (twoPairRho2Fn (u (idx (sub m)))) (twoPairRho2Fn x₀))
      Filter.atTop (nhds (dist y₀ (twoPairRho2Fn x₀))) :=
    hy_lim.dist tendsto_const_nhds
  have hge : ε ≤ dist y₀ (twoPairRho2Fn x₀) :=
    ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun m ↦ hidx_dist (sub m))
  rw [hy_eq, dist_self] at hge
  linarith

private lemma twoPairPrefix_10_neg_of_small {ρ₁ ρ₂ : ℝ}
    (h1 : |ρ₁| ≤ 1 / 20) (h2 : |ρ₂| ≤ 1 / 20) :
    (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 < -2 / 5 := by
  rw [twoPairPrefix_10_eq]
  have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let u₁ := 1 - Real.cos ρ₁
  let u₂ := 1 - Real.cos ρ₂
  have hu1 : 0 ≤ u₁ ∧ u₁ ≤ 1 / 400 := by
    refine ⟨by linarith [Real.cos_le_one ρ₁], ?_⟩
    have hc := Real.one_sub_sq_div_two_le_cos (x := ρ₁)
    have hsq : ρ₁ ^ 2 ≤ (1 / 20) ^ 2 := sq_le_sq.mpr (by simpa using h1)
    dsimp only [u₁]; linarith
  have hu2 : 0 ≤ u₂ ∧ u₂ ≤ 1 / 400 := by
    refine ⟨by linarith [Real.cos_le_one ρ₂], ?_⟩
    have hc := Real.one_sub_sq_div_two_le_cos (x := ρ₂)
    have hsq : ρ₂ ^ 2 ≤ (1 / 20) ^ 2 := sq_le_sq.mpr (by simpa using h2)
    dsimp only [u₂]; linarith
  have hs1 : |Real.sin ρ₁| ≤ 1 / 20 := (Real.abs_sin_le_abs).trans h1
  have hs2 : |Real.sin ρ₂| ≤ 1 / 20 := (Real.abs_sin_le_abs).trans h2
  have hs12 : |Real.sin ρ₁ * Real.sin ρ₂| ≤ 1 / 400 := by
    rw [abs_mul]; nlinarith [abs_nonneg (Real.sin ρ₁), abs_nonneg (Real.sin ρ₂)]
  have hs12_bd := abs_le.mp hs12
  have hpoly : 9 * Real.cos ρ₁ ^ 2 * Real.cos ρ₂ ^ 2 - 6 * Real.cos ρ₁ ^ 2 * Real.cos ρ₂ -
      3 * Real.cos ρ₁ ^ 2 - 18 * Real.cos ρ₁ * Real.cos ρ₂ ^ 2 -
      18 * Real.cos ρ₁ * Real.cos ρ₂ * Real.sin ρ₁ * Real.sin ρ₂ -
      6 * Real.cos ρ₁ * Real.sin ρ₁ * Real.sin ρ₂ + 10 * Real.cos ρ₁ -
      15 * Real.cos ρ₂ ^ 2 + 18 * Real.cos ρ₂ * Real.sin ρ₁ * Real.sin ρ₂ -
      2 * Real.cos ρ₂ + 6 * Real.sin ρ₁ * Real.sin ρ₂ + 9 =
      -18 * (Real.sin ρ₁ * Real.sin ρ₂) * u₁ * u₂ + 24 * (Real.sin ρ₁ * Real.sin ρ₂) * u₁ +
        9 * u₁ ^ 2 * u₂ ^ 2 - 12 * u₁ ^ 2 * u₂ - 12 * u₁ * u₂ + 8 * u₁ -
        24 * u₂ ^ 2 + 56 * u₂ - 16 := by
    dsimp only [u₁, u₂]; ring
  rw [hpoly]
  have hinner : -18 * (Real.sin ρ₁ * Real.sin ρ₂) * u₁ * u₂ +
      24 * (Real.sin ρ₁ * Real.sin ρ₂) * u₁ +
      9 * u₁ ^ 2 * u₂ ^ 2 - 12 * u₁ ^ 2 * u₂ - 12 * u₁ * u₂ + 8 * u₁ -
      24 * u₂ ^ 2 + 56 * u₂ - 16 < -15 := by
    have hu12 : 0 ≤ u₁ * u₂ ∧ u₁ * u₂ ≤ 1 / 400 :=
      ⟨by nlinarith [hu1.1, hu2.1], by nlinarith [hu1.1, hu1.2, hu2.1, hu2.2]⟩
    have h1_bd : -18 * (Real.sin ρ₁ * Real.sin ρ₂) * (u₁ * u₂) ≤ 18 * (1 / 400) := by
      nlinarith [hs12_bd.1, hu12.1, hu12.2]
    have h2_bd : 9 * (u₁ * u₂) ^ 2 ≤ 9 * (1 / 400) := by nlinarith [hu12.1, hu12.2]
    have h3_bd : 0 ≤ u₁ ^ 2 * u₂ := by nlinarith [sq_nonneg u₁, hu2.1]
    have h4_bd : 24 * (Real.sin ρ₁ * Real.sin ρ₂) * u₁ ≤ 24 * (1 / 400) := by
      nlinarith [hs12_bd.2, hu1.1, hu1.2]
    have h5_bd : 0 ≤ u₁ * u₂ := hu12.1
    have h6_bd : 0 ≤ u₂ ^ 2 := sq_nonneg u₂
    have heq_alg : -18 * (Real.sin ρ₁ * Real.sin ρ₂) * u₁ * u₂ +
        24 * (Real.sin ρ₁ * Real.sin ρ₂) * u₁ +
        9 * u₁ ^ 2 * u₂ ^ 2 - 12 * u₁ ^ 2 * u₂ - 12 * u₁ * u₂ + 8 * u₁ -
        24 * u₂ ^ 2 + 56 * u₂ - 16 =
        (-18 * (Real.sin ρ₁ * Real.sin ρ₂) * (u₁ * u₂)) +
        (24 * (Real.sin ρ₁ * Real.sin ρ₂) * u₁) +
        9 * (u₁ * u₂) ^ 2 - 12 * (u₁ ^ 2 * u₂) - 12 * (u₁ * u₂) + 8 * u₁ -
        24 * u₂ ^ 2 + 56 * u₂ - 16 := by ring
    rw [heq_alg]
    linarith [h1_bd, h2_bd, h3_bd, h4_bd, h5_bd, h6_bd, hu1.2, hu2.2]
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [hs3_gt, hinner, hs3_pos]

private lemma twoPairPrefix_01_pos_of_small {ρ₁ ρ₂ : ℝ}
    (h1 : |ρ₁| ≤ 1 / 20) (h2 : |ρ₂| ≤ 1 / 20) :
    2 / 5 < (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ∧
      (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ≤ 1 := by
  have hlt := twoPairPrefix_10_neg_of_small (ρ₁ := -ρ₂) (ρ₂ := -ρ₁)
    (by simpa using h2) (by simpa using h1)
  have h01 := twoPairPrefix_01_eq ρ₁ ρ₂
  refine ⟨by linarith, ?_⟩
  have hrow : (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 0 ^ 2 +
      (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 1 ^ 2 +
      (twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 2 ^ 2 = 1 := by
    have h := congrFun
      (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp (twoPairPrefix ρ₁ ρ₂).2.1) 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq, add_assoc] using h
  nlinarith [sq_nonneg ((twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 0),
    sq_nonneg ((twoPairPrefix ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 2)]

private lemma smallBranch_trig_bounds {t y : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 20) (hy0 : 0 < y) (hy1 : y ≤ t / 4) :
    0 ≤ 1 - Real.cos t ∧ 1 - Real.cos t ≤ 1 / 800 ∧
      0 ≤ 1 - Real.cos y ∧ 1 - Real.cos y ≤ 1 / 800 ∧
      0 < Real.sin t ∧ (99 / 100) * t ≤ Real.sin t ∧ Real.sin t ≤ t ∧
      0 < Real.sin y ∧ Real.sin y ≤ t / 4 := by
  have ht2 : t ^ 2 ≤ 1 / 400 := by nlinarith [ht0, ht1]
  have ht3 : t ^ 3 ≤ (1 / 400) * t := by nlinarith [ht0, ht2]
  have hc1 := Real.one_sub_sq_div_two_le_cos (x := t)
  have hc2 := Real.one_sub_sq_div_two_le_cos (x := y)
  have hsin_lo := Real.sin_ge_sub_cube ht0.le
  exact ⟨by linarith [Real.cos_le_one t], by linarith,
    by linarith [Real.cos_le_one y], by nlinarith [ht0, ht1, hy0, hy1, hc2],
    Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three]),
    by linarith, Real.sin_le ht0.le,
    Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_gt_three]),
    (Real.sin_le hy0.le).trans hy1⟩

private lemma twoPairPrefix_20_neg_of_branch {t y : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 20) (hy0 : 0 < y) (hy1 : y ≤ t / 4) :
    (twoPairPrefix t y : Matrix (Fin 3) (Fin 3) ℝ) 2 0 < 0 := by
  rw [twoPairPrefix_20_eq]
  have hs3_pos : 0 < Real.sqrt 3 / 16 := by positivity
  let u₁ := 1 - Real.cos t
  let u₂ := 1 - Real.cos y
  obtain ⟨hu1_nn, hu1_hi, hu2_nn, hu2_hi, hs1_pos, hs1_lo, hs1_hi, hs2_pos, hs2_hi⟩ :=
    smallBranch_trig_bounds ht0 ht1 hy0 hy1
  change 0 ≤ u₁ at hu1_nn; change u₁ ≤ 1 / 800 at hu1_hi
  change 0 ≤ u₂ at hu2_nn; change u₂ ≤ 1 / 800 at hu2_hi
  have hpoly : 18 * Real.cos t ^ 2 * Real.cos y * Real.sin y +
      6 * Real.cos t ^ 2 * Real.sin y +
      9 * Real.cos t * Real.cos y ^ 2 * Real.sin t -
      6 * Real.cos t * Real.cos y * Real.sin t -
      3 * Real.cos t * Real.sin t - 9 * Real.cos y ^ 2 * Real.sin t -
      6 * Real.cos y * Real.sin t - 6 * Real.cos y * Real.sin y +
      7 * Real.sin t - 2 * Real.sin y =
      -9 * Real.sin t * u₁ * u₂ ^ 2 + 12 * Real.sin t * u₁ * u₂ +
        12 * Real.sin t * u₂ - 8 * Real.sin t -
        18 * Real.sin y * u₁ ^ 2 * u₂ + 24 * Real.sin y * u₁ ^ 2 +
        36 * Real.sin y * u₁ * u₂ - 48 * Real.sin y * u₁ -
        12 * Real.sin y * u₂ + 16 * Real.sin y := by
    dsimp only [u₁, u₂]; ring
  rw [hpoly]
  have hu12 : u₁ * u₂ ≤ 1 / 800 := by nlinarith [hu1_nn, hu1_hi, hu2_nn, hu2_hi]
  have hu1_sq : u₁ ^ 2 ≤ 1 / 800 := by nlinarith [hu1_nn, hu1_hi]
  have hneg : -9 * Real.sin t * u₁ * u₂ ^ 2 + 12 * Real.sin t * u₁ * u₂ +
      12 * Real.sin t * u₂ - 8 * Real.sin t -
      18 * Real.sin y * u₁ ^ 2 * u₂ + 24 * Real.sin y * u₁ ^ 2 +
      36 * Real.sin y * u₁ * u₂ - 48 * Real.sin y * u₁ -
      12 * Real.sin y * u₂ + 16 * Real.sin y < 0 := by
    have e1 : Real.sin t * u₁ * u₂ ≤ t * (1 / 800) := by
      have h : Real.sin t * (u₁ * u₂) ≤ t * (1 / 800) := by nlinarith [hs1_pos, hs1_hi, hu12]
      linarith
    have e2 : Real.sin t * u₂ ≤ t * (1 / 800) := by nlinarith [hs1_pos, hs1_hi, hu2_nn, hu2_hi]
    have e3 : Real.sin y * u₁ ^ 2 ≤ (t / 4) * (1 / 800) := by
      nlinarith [hs2_pos, hs2_hi, hu1_sq]
    have e4 : Real.sin y * u₁ * u₂ ≤ (t / 4) * (1 / 800) := by
      have h : Real.sin y * (u₁ * u₂) ≤ (t / 4) * (1 / 800) := by nlinarith [hs2_pos, hs2_hi, hu12]
      linarith
    have e5 : 0 ≤ Real.sin t * u₁ * u₂ ^ 2 := by positivity
    have e6 : 0 ≤ Real.sin y * u₁ ^ 2 * u₂ := by positivity
    have e7 : 0 ≤ Real.sin y * u₁ := by positivity
    have e8 : 0 ≤ Real.sin y * u₂ := by positivity
    linarith [ht0, hs1_lo, hs2_hi, e1, e2, e3, e4, e5, e6, e7, e8]
  exact mul_neg_of_pos_of_neg hs3_pos hneg

private lemma twoPairPrefix_02_div_01_gt_tan_of_branch {t y : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1 / 20) (hy0 : 0 < y) (hy1 : y ≤ t / 4) :
    Real.tan t <
      (twoPairPrefix t y : Matrix (Fin 3) (Fin 3) ℝ) 0 2 /
        (twoPairPrefix t y : Matrix (Fin 3) (Fin 3) ℝ) 0 1 := by
  have h01 := twoPairPrefix_01_pos_of_small (ρ₁ := t) (ρ₂ := y)
    (abs_le.mpr ⟨by linarith, ht1⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
  have h01_pos : 0 < (twoPairPrefix t y : Matrix (Fin 3) (Fin 3) ℝ) 0 1 := by linarith [h01.1]
  have hcos_lo : 99 / 100 ≤ Real.cos t := by
    have hc := Real.one_sub_sq_div_two_le_cos (x := t)
    nlinarith [ht0, ht1]
  have hcos_pos : 0 < Real.cos t := by linarith
  have htan : Real.tan t ≤ (21 / 20) * t := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcos_pos]
    nlinarith [Real.sin_le ht0.le, hcos_lo, ht0]
  have h02_lo : (11 / 10) * t < (twoPairPrefix t y : Matrix (Fin 3) (Fin 3) ℝ) 0 2 := by
    rw [twoPairPrefix_02_eq]
    have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    let u₁ := 1 - Real.cos t
    let u₂ := 1 - Real.cos y
    obtain ⟨hu1_nn, hu1_hi, hu2_nn, hu2_hi, hs1_pos, hs1_lo, hs1_hi, hs2_pos, hs2_hi⟩ :=
      smallBranch_trig_bounds ht0 ht1 hy0 hy1
    change 0 ≤ u₁ at hu1_nn; change u₁ ≤ 1 / 800 at hu1_hi
    change 0 ≤ u₂ at hu2_nn; change u₂ ≤ 1 / 800 at hu2_hi
    have hpoly : 9 * Real.cos t ^ 2 * Real.cos y * Real.sin y -
        9 * Real.cos t ^ 2 * Real.sin y +
        18 * Real.cos t * Real.cos y ^ 2 * Real.sin t -
        6 * Real.cos t * Real.cos y * Real.sin y -
        6 * Real.cos t * Real.sin t - 6 * Real.cos t * Real.sin y +
        6 * Real.cos y ^ 2 * Real.sin t - 3 * Real.cos y * Real.sin y -
        2 * Real.sin t + 7 * Real.sin y =
        -18 * Real.sin t * u₁ * u₂ ^ 2 + 36 * Real.sin t * u₁ * u₂ -
          12 * Real.sin t * u₁ + 24 * Real.sin t * u₂ ^ 2 -
          48 * Real.sin t * u₂ + 16 * Real.sin t -
          9 * Real.sin y * u₁ ^ 2 * u₂ + 12 * Real.sin y * u₁ * u₂ +
          12 * Real.sin y * u₁ - 8 * Real.sin y := by
      dsimp only [u₁, u₂]; ring
    rw [hpoly]
    have hu1_sq : u₁ ^ 2 ≤ 1 := by
      rw [sq]; simpa only [mul_one] using mul_le_mul (by linarith : u₁ ≤ 1) (by linarith : u₁ ≤ 1)
        hu1_nn zero_le_one
    have hu2_sq : u₂ ^ 2 ≤ 1 := by
      rw [sq]; simpa only [mul_one] using mul_le_mul (by linarith : u₂ ≤ 1) (by linarith : u₂ ≤ 1)
        hu2_nn zero_le_one
    have e2 : Real.sin t * u₁ ≤ t * (1 / 800) :=
      mul_le_mul hs1_hi hu1_hi hu1_nn ht0.le
    have e3 : Real.sin t * u₂ ≤ t * (1 / 800) :=
      mul_le_mul hs1_hi hu2_hi hu2_nn ht0.le
    have e1 : Real.sin t * u₁ * u₂ ^ 2 ≤ t * (1 / 800) := by
      simpa only [mul_one] using mul_le_mul e2 hu2_sq (sq_nonneg u₂) (by positivity)
    have e4 : Real.sin y * u₁ ^ 2 * u₂ ≤ (t / 4) * (1 / 800) := by
      have h1 : Real.sin y * u₁ ^ 2 ≤ t / 4 := by
        simpa only [mul_one] using mul_le_mul hs2_hi hu1_sq (sq_nonneg u₁) (by linarith)
      exact mul_le_mul h1 hu2_hi hu2_nn (by linarith)
    have e5 : 0 ≤ Real.sin t * u₁ * u₂ := by positivity
    have e6 : 0 ≤ Real.sin t * u₂ ^ 2 := by positivity
    have e7 : 0 ≤ Real.sin y * u₁ * u₂ := by positivity
    have e8 : 0 ≤ Real.sin y * u₁ := by positivity
    have hinner : 11 * t < -18 * Real.sin t * u₁ * u₂ ^ 2 + 36 * Real.sin t * u₁ * u₂ -
        12 * Real.sin t * u₁ + 24 * Real.sin t * u₂ ^ 2 -
        48 * Real.sin t * u₂ + 16 * Real.sin t -
        9 * Real.sin y * u₁ ^ 2 * u₂ + 12 * Real.sin y * u₁ * u₂ +
        12 * Real.sin y * u₁ - 8 * Real.sin y := by
      linarith [ht0, hs1_lo, hs2_hi, e1, e2, e3, e4, e5, e6, e7, e8]
    have hstep1 : (11 / 10) * t < (Real.sqrt 3 / 16) * (11 * t) := by
      have h1 : (11 / 10 : ℝ) < (Real.sqrt 3 / 16) * 11 := by linarith [hs3_gt]
      have h2 := mul_lt_mul_of_pos_right h1 ht0
      linarith
    have hstep2 := mul_lt_mul_of_pos_left hinner (by positivity : 0 < Real.sqrt 3 / 16)
    linarith
  rw [lt_div_iff₀ h01_pos]
  nlinarith [htan, h01.2, h02_lo, ht0]

/-- Genuine 1-DOF parameterized rigid folding of `g60Pattern` with two-pair `(112234)` symmetry
through the unfolded state `0`, whose positive branch `t ∈ (0, ε]` satisfies the strict four-angle
separation `ρ₄ t < 0 < ρ₂ t < t < ρ₃ t`. -/
theorem exists_twoPair_isRigidFolding :
    ∃ (ε : ℝ) (ρ₂ ρ₃ ρ₄ : ℝ → ℝ),
      0 < ε ∧ Continuous ρ₂ ∧ Continuous ρ₃ ∧ Continuous ρ₄ ∧
      ρ₂ 0 = 0 ∧ ρ₃ 0 = 0 ∧ ρ₄ 0 = 0 ∧
      IsRigidFolding g60Pattern (-ε) ε
        (fun t ↦ ![t.1, t.1, ρ₂ t.1, ρ₂ t.1, ρ₃ t.1, ρ₄ t.1]) ∧
      ∀ t : ℝ, 0 < t → t ≤ ε → ρ₄ t < 0 ∧ 0 < ρ₂ t ∧ ρ₂ t < t ∧ t < ρ₃ t := by
  let ρ₂ : ℝ → ℝ := twoPairRho2Fn
  let P : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦ twoPairPrefix (clampSmall x) (ρ₂ x)
  let ρ₃ : ℝ → ℝ := fun x ↦ Real.arctan (P x 0 2 / P x 0 1)
  let ρ₄ : ℝ → ℝ := fun x ↦ Real.arctan (P x 2 0 / (-P x 1 0))
  have hcontP : ∀ i j : Fin 3, Continuous fun x ↦ P x i j := by
    have hmul : ∀ (f g : ℝ → Matrix (Fin 3) (Fin 3) ℝ),
        (∀ a b, Continuous fun x ↦ f x a b) → (∀ a b, Continuous fun x ↦ g x a b) →
        ∀ a b, Continuous fun x ↦ (f x * g x) a b := by
      intro f g hf hg a b
      have hfn : (fun x ↦ (f x * g x) a b) =
          fun x ↦ f x a 0 * g x 0 b + f x a 1 * g x 1 b + f x a 2 * g x 2 b := by
        funext x; simp [Matrix.mul_apply, Fin.sum_univ_three, add_assoc]
      rw [hfn]
      exact (((hf a 0).mul (hg 0 b)).add ((hf a 1).mul (hg 1 b))).add ((hf a 2).mul (hg 2 b))
    have hcX : ∀ {φ : ℝ → ℝ}, Continuous φ → ∀ a b : Fin 3,
        Continuous fun x ↦ ((rotX (φ x) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) a b := by
      intro φ hφ a b
      fin_cases a <;> fin_cases b <;> simp only [coe_rotX_apply]
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
      · exact Real.continuous_cos.comp hφ
      · exact (Real.continuous_sin.comp hφ).neg
      · exact continuous_const
      · exact Real.continuous_sin.comp hφ
      · exact Real.continuous_cos.comp hφ
    have hcZ : ∀ a b : Fin 3,
        Continuous fun _ : ℝ ↦ ((rotZ (Real.pi / 3) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) a b := fun _ _ ↦ continuous_const
    intro i j
    have hfn : (fun x ↦ P x i j) = fun x ↦
        ((((rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ) *
          (rotX (clampSmall x) : Matrix (Fin 3) (Fin 3) ℝ) *
          (rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ) *
          (rotX (clampSmall x) : Matrix (Fin 3) (Fin 3) ℝ) *
          (rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ) *
          (rotX (ρ₂ x) : Matrix (Fin 3) (Fin 3) ℝ) *
          (rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ) *
          (rotX (ρ₂ x) : Matrix (Fin 3) (Fin 3) ℝ) *
          (rotZ (Real.pi / 3) : Matrix (Fin 3) (Fin 3) ℝ))) i j) := by
      funext x; simp [P, twoPairPrefix, Submonoid.coe_mul]
    rw [hfn]
    exact hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _ (hmul _ _
      hcZ (hcX continuous_clampSmall)) hcZ) (hcX continuous_clampSmall)) hcZ)
      (hcX continuous_twoPairRho2Fn)) hcZ) (hcX continuous_twoPairRho2Fn)) hcZ i j
  have hP01_ne : ∀ x : ℝ, P x 0 1 ≠ 0 := by
    intro x
    have hc1 := abs_clampSmall_le x
    have hc2 : |ρ₂ x| ≤ 1 / 20 := by linarith [(twoPairRho2Fn_spec x).1, hc1]
    linarith [(twoPairPrefix_01_pos_of_small hc1 hc2).1]
  have hP10_ne : ∀ x : ℝ, -P x 1 0 ≠ 0 := by
    intro x
    have hc1 := abs_clampSmall_le x
    have hc2 : |ρ₂ x| ≤ 1 / 20 := by linarith [(twoPairRho2Fn_spec x).1, hc1]
    linarith [twoPairPrefix_10_neg_of_small hc1 hc2]
  have hcont3 : Continuous ρ₃ :=
    Real.continuous_arctan.comp ((hcontP 0 2).div (hcontP 0 1) hP01_ne)
  have hcont4 : Continuous ρ₄ :=
    Real.continuous_arctan.comp ((hcontP 2 0).div (hcontP 1 0).neg hP10_ne)
  have hρ₂_0 : ρ₂ 0 = 0 := by
    have hbd := (twoPairRho2Fn_spec 0).1
    have hc0 : clampSmall 0 = 0 := clampSmall_eq_of_abs_le (by norm_num)
    rw [hc0, abs_zero, zero_div] at hbd
    exact abs_nonpos_iff.mp hbd
  have hP0_02 : P 0 0 2 = 0 := by
    have hc0 : clampSmall 0 = 0 := clampSmall_eq_of_abs_le (by norm_num)
    change (twoPairPrefix (clampSmall 0) (ρ₂ 0) : Matrix (Fin 3) (Fin 3) ℝ) 0 2 = 0
    rw [hc0, hρ₂_0, twoPairPrefix_02_eq]; simp
  have hP0_20 : P 0 2 0 = 0 := by
    have hc0 : clampSmall 0 = 0 := clampSmall_eq_of_abs_le (by norm_num)
    change (twoPairPrefix (clampSmall 0) (ρ₂ 0) : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0
    rw [hc0, hρ₂_0, twoPairPrefix_20_eq]; simp
  have hρ₃_0 : ρ₃ 0 = 0 := by simp [ρ₃, hP0_02]
  have hρ₄_0 : ρ₄ 0 = 0 := by simp [ρ₄, hP0_20]
  let γ : ℝ → Fin 6 → ℝ := fun x ↦ ![x, x, ρ₂ x, ρ₂ x, ρ₃ x, ρ₄ x]
  have hcont_γ : Continuous γ := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · simpa [γ] using continuous_id'
    · simpa [γ] using continuous_id'
    · simpa [γ] using continuous_twoPairRho2Fn
    · simpa [γ] using continuous_twoPairRho2Fn
    · simpa [γ] using hcont3
    · simpa [γ] using hcont4
  have hγ_0 : γ 0 = 0 := by
    ext i; fin_cases i <;> simp [γ, hρ₂_0, hρ₃_0, hρ₄_0]
  have hclosure : ∀ x : ℝ, |x| ≤ 1 / 20 → belcastroHullProduct g60Pattern (γ x) = 1 := by
    intro x hx
    have hcx : clampSmall x = x := clampSmall_eq_of_abs_le hx
    have hy_abs : |ρ₂ x| ≤ 1 / 20 := by
      have hbd := (twoPairRho2Fn_spec x).1
      rw [hcx] at hbd; linarith
    let Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ := (twoPairPrefix x (ρ₂ x))⁻¹
    have hQt : (Q : Matrix (Fin 3) (Fin 3) ℝ) =
        (twoPairPrefix x (ρ₂ x) : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := coe_inv_so3_eq_transpose _
    have hQ00 : (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 / 2 := by
      rw [hQt, Matrix.transpose_apply]
      have hgap := (twoPairRho2Fn_spec x).2
      rw [hcx] at hgap
      have h256 := twoPairPrefix_00_eq x (ρ₂ x)
      linarith
    have hQ01 : (Q : Matrix (Fin 3) (Fin 3) ℝ) 0 1 < 0 := by
      rw [hQt, Matrix.transpose_apply]
      linarith [twoPairPrefix_10_neg_of_small hx hy_abs]
    have hQ10 : 0 < (Q : Matrix (Fin 3) (Fin 3) ℝ) 1 0 := by
      rw [hQt, Matrix.transpose_apply]
      linarith [(twoPairPrefix_01_pos_of_small hx hy_abs).1]
    have heuler := so3_eq_rotX_mul_rotZ_pi_div_three_mul_rotX Q hQ00 hQ01 hQ10
    have h3_eq : ρ₃ x = Real.arctan ((Q : Matrix (Fin 3) (Fin 3) ℝ) 2 0 /
        (Q : Matrix (Fin 3) (Fin 3) ℝ) 1 0) := by
      simp [ρ₃, P, hcx, hQt]
    have h4_eq : ρ₄ x = Real.arctan ((Q : Matrix (Fin 3) (Fin 3) ℝ) 0 2 /
        (-(Q : Matrix (Fin 3) (Fin 3) ℝ) 0 1)) := by
      simp [ρ₄, P, hcx, hQt]
    dsimp only [γ]
    refine belcastroHullProduct_twoPair_of_eq_inv ?_
    rwa [h3_eq, h4_eq]
  obtain ⟨ε, hε_pos, hε_le, hfold⟩ := exists_isRigidFolding_of_continuous_closure
    g60Pattern g60Pattern_sectorAngle_lt_pi hcont_γ hγ_0 (by norm_num : (0 : ℝ) < 1 / 20) hclosure
  refine ⟨ε, ρ₂, ρ₃, ρ₄, hε_pos, continuous_twoPairRho2Fn, hcont3, hcont4,
    hρ₂_0, hρ₃_0, hρ₄_0, hfold, ?_⟩
  intro t ht0 htε
  have ht_le : t ≤ 1 / 20 := htε.trans hε_le
  have ht_abs : |t| ≤ 1 / 20 := abs_le.mpr ⟨by linarith, ht_le⟩
  have hct : clampSmall t = t := clampSmall_eq_of_abs_le ht_abs
  obtain ⟨hy_abs, hy_gap⟩ := twoPairRho2Fn_spec t
  rw [hct, abs_of_pos ht0] at hy_abs
  rw [hct] at hy_gap
  have hy_pos : 0 < ρ₂ t := by
    by_contra hle
    push Not at hle
    have hyIcc : ρ₂ t ∈ Set.Icc (-t / 4) (t / 4) := by
      have := abs_le.mp hy_abs; exact ⟨by linarith, by linarith⟩
    have h0Icc : (0 : ℝ) ∈ Set.Icc (-t / 4) (t / 4) := ⟨by linarith, by linarith⟩
    have hge : twoPairGap t 0 ≤ twoPairGap t (ρ₂ t) :=
      (twoPairGap_strictAntiOn ht0 ht_le).antitoneOn hyIcc h0Icc hle
    linarith [twoPairGap_zero_right_pos ht0 ht_le, hy_gap]
  have hy_le : ρ₂ t ≤ t / 4 := (le_abs_self _).trans hy_abs
  have hy_lt : ρ₂ t < t := by linarith
  have h4_neg : ρ₄ t < 0 := by
    dsimp only [ρ₄, P]
    rw [hct]
    have hnum := twoPairPrefix_20_neg_of_branch ht0 ht_le hy_pos hy_le
    have hy_abs20 : |ρ₂ t| ≤ 1 / 20 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hden : 0 < -(twoPairPrefix t (ρ₂ t) : Matrix (Fin 3) (Fin 3) ℝ) 1 0 := by
      linarith [twoPairPrefix_10_neg_of_small ht_abs hy_abs20]
    have hquot : (twoPairPrefix t (ρ₂ t) : Matrix (Fin 3) (Fin 3) ℝ) 2 0 /
        (-(twoPairPrefix t (ρ₂ t) : Matrix (Fin 3) (Fin 3) ℝ) 1 0) < 0 :=
      div_neg_of_neg_of_pos hnum hden
    simpa using (Real.arctan_lt_arctan_iff.mpr hquot)
  have h3_gt : t < ρ₃ t := by
    dsimp only [ρ₃, P]
    rw [hct]
    have hgt := twoPairPrefix_02_div_01_gt_tan_of_branch ht0 ht_le hy_pos hy_le
    have hlt_pi2 : -(Real.pi / 2) < t ∧ t < Real.pi / 2 :=
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
    calc t = Real.arctan (Real.tan t) := (Real.arctan_tan hlt_pi2.1 hlt_pi2.2).symm
      _ < Real.arctan ((twoPairPrefix t (ρ₂ t) : Matrix (Fin 3) (Fin 3) ℝ) 0 2 /
            (twoPairPrefix t (ρ₂ t) : Matrix (Fin 3) (Fin 3) ℝ) 0 1) :=
          Real.arctan_lt_arctan_iff.mpr hgt
  exact ⟨h4_neg, hy_pos, hy_lt, h3_gt⟩

/-- Existence of a genuine configuration-space state `![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] ∈ C(G₆₀)` with
strict four-angle separation `ρ₄ < 0 < ρ₂ < ρ₁ < ρ₃` (all four angles pairwise distinct and
nonzero). -/
theorem exists_twoPair_inConfigSpace :
    ∃ ρ₁ ρ₂ ρ₃ ρ₄ : ℝ,
      ρ₄ < 0 ∧ 0 < ρ₂ ∧ ρ₂ < ρ₁ ∧ ρ₁ < ρ₃ ∧
      InConfigSpace g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] := by
  obtain ⟨ε, ρ₂, ρ₃, ρ₄, hε, _, _, _, _, _, _, hfold, hord⟩ := exists_twoPair_isRigidFolding
  have hmem : ε ∈ Set.Icc (-ε) ε := ⟨by linarith, le_refl ε⟩
  have hcfg := ((isRigidFolding_iff_forall_inConfigSpace g60Pattern (-ε) ε _).mp hfold).2.2
    ⟨ε, hmem⟩
  obtain ⟨h4, h2pos, h2lt, h3⟩ := hord ε hε (le_refl ε)
  exact ⟨ε, ρ₂ ε, ρ₃ ε, ρ₄ ε, h4, h2pos, h2lt, h3, hcfg⟩


end Papers.arxiv_2108_12483
