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

public import Papers.arxiv_2108_12483.DegreeFour
public import Papers.arxiv_2108_12483.IglooConfig

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Igloo 1-DOF Modes and Note 4 Degenerations

Formalizes the 1-DOF parallel-pleat rigid folding modes of the generalized igloo `I_{α,β}` and
the linear degenerations at `β = π / 2` and `α = π / 2` (`arXiv:2108.12483v2`, Section 4.4,
Theorem `thm:genigloo` and Note 4, under standard Lean axioms):

1. **Parallel pleat multiplier**: `iglooPleatMult x = deg4MultP x (π / 2)`, half-angle tangent
   formula `iglooPleatMult_eq_tan`, and evaluations `iglooPleatMult_pi_div_two` (`0`) and
   `iglooPleatMult_pi_div_three` (`2 - √3`).
2. **Theorem `thm:genigloo`, Mode 1**: `iglooMode1Angles`, all three tangent equations
   (`iglooMode1_tan_rho1_div_four`, `iglooMode1_tan_rho2_sub_rho4`,
   `iglooMode1_tan_rho3_div_two`), exact Belcastro--Hull closure
   `belcastroHullProduct_genIglooPattern_mode1`, reflection-plane equations
   `iglooMode1_halfImage_eq_zero`, and genuine `IsRigidFolding` existence
   `exists_genIgloo_mode1_rigidFolding`.
3. **Theorem `thm:genigloo`, Mode 2 (repaired) and erratum**: counterexample
   `thm_genigloo_mode2_paper_counterexample` showing that the literal Mode 2 formulas for `ρ₁`
   and `ρ₂` fail Belcastro--Hull closure and `InConfigSpace` on `I_{π/3, π/3}` at
   `ρ₄ = 4 * arctan(1 / 2)`; repaired `iglooMode2Angles` matching Figure `fig:genigloo`(b) and
   Note 4, all three tangent equations (`iglooMode2_tan_rho1_div_four`,
   `iglooMode2_tan_rho2_add_rho4`, `iglooMode2_tan_rho3_div_two`), parallel-pleat correspondence
   `iglooMode2_tan_rho3_eq_pleat`, exact Belcastro--Hull closure
   `belcastroHullProduct_genIglooPattern_mode2`, and genuine `IsRigidFolding` existence
   `exists_genIgloo_mode2_rigidFolding`.
4. **Note 4 linear degenerations**: `iglooMode1_beta_pi_div_two`, `iglooMode2_beta_pi_div_two`,
   `iglooMode1_alpha_pi_div_two`, and `iglooMode2_alpha_pi_div_two`.

## Main declarations

- `Papers.arxiv_2108_12483.iglooPleatMult`, `iglooPleatMult_eq_tan`,
  `iglooPleatMult_pi_div_two`, `iglooPleatMult_pi_div_three`.
- `Papers.arxiv_2108_12483.iglooMode1Angles`, `iglooMode1_tan_rho1_div_four`,
  `iglooMode1_tan_rho2_sub_rho4`, `iglooMode1_tan_rho3_div_two`,
  `belcastroHullProduct_genIglooPattern_mode1`, `iglooMode1_halfImage_eq_zero`,
  `exists_genIgloo_mode1_rigidFolding`.
- `Papers.arxiv_2108_12483.iglooMode2Rho3Den`, `iglooMode2PaperAngles`,
  `thm_genigloo_mode2_paper_counterexample`, `iglooMode2Angles`,
  `iglooMode2_tan_rho1_div_four`, `iglooMode2_tan_rho2_add_rho4`,
  `iglooMode2_tan_rho3_div_two`, `iglooMode2_tan_rho3_eq_pleat`,
  `belcastroHullProduct_genIglooPattern_mode2`, `exists_genIgloo_mode2_rigidFolding`.
- `Papers.arxiv_2108_12483.iglooMode1_beta_pi_div_two`, `iglooMode2_beta_pi_div_two`,
  `iglooMode1_alpha_pi_div_two`, `iglooMode2_alpha_pi_div_two`.

## Source correspondence

Section 4.4 of `FHR-degree-6-origami-2.tex` (`arXiv:2108.12483v2`):
- Theorem `thm:genigloo` and Figure `fig:genigloo` (lines 403--428): `iglooPleatMult`,
  `iglooMode1Angles`, `iglooMode2Angles`, and their tangent, closure, and rigid-folding theorems.
- Note 4 (line 446): `iglooMode1_beta_pi_div_two`, `iglooMode2_beta_pi_div_two`,
  `iglooMode1_alpha_pi_div_two`, `iglooMode2_alpha_pi_div_two`.

## Formalization Notes

In Theorem `thm:genigloo` (lines 414--416 of `FHR-degree-6-origami-2.tex`, `arXiv:2108.12483v2`),
the printed Mode 2 formulas for `ρ₁` and `ρ₂` repeat the Mode 1 signs instead of negating
`ρ₄ / 4` per Figure `fig:genigloo`(b) (where crease `c₄` carries pleat multipliers `-1, -1`,
giving `s = -ρ₄ / 2`) and Note 4 (which states `ρ₂ = -ρ₄ / 2` in Mode 2 when `β = π / 2` or
`α = π / 2`). As proved in `thm_genigloo_mode2_paper_counterexample`, the literal Mode 2
equations fail `belcastroHullProduct = 1` and `InConfigSpace` on `I_{π/3, π/3}` at
`ρ₄ = 4 * arctan(1 / 2)`. Repairing the signs to
`tan(ρ₁ / 4) = -p(β, π / 2) * tan(ρ₄ / 4)` and
`tan(ρ₂ / 2 + ρ₄ / 4) = p(α, π / 2) * p(β, π / 2) * tan(ρ₄ / 4)` restores exact closure
(`belcastroHullProduct_genIglooPattern_mode2`) and agreement with Figure `fig:genigloo`(b),
Note 4, and the Resch tessellation (`ex:Resch`).
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix

/-! ### 1. Parallel pleat multiplier `p(x, π / 2)` -/

/-- Parallel pleat folding angle multiplier `p(x, π / 2)` used in the parallel pleat transform of
`I_{α,β}`. -/
noncomputable def iglooPleatMult (x : ℝ) : ℝ :=
  deg4MultP x (Real.pi / 2)

/-- Definitional unfolding of `iglooPleatMult`. -/
theorem iglooPleatMult_def (x : ℝ) : iglooPleatMult x = deg4MultP x (Real.pi / 2) := (rfl)

/-- Half-angle tangent representation
`iglooPleatMult x = (1 - tan(x / 2)) / (1 + tan(x / 2))` for `0 < x < π`. -/
theorem iglooPleatMult_eq_tan {x : ℝ} (hx0 : 0 < x) (hx : x < Real.pi) :
    iglooPleatMult x = (1 - Real.tan (x / 2)) / (1 + Real.tan (x / 2)) := by
  rw [iglooPleatMult_def, deg4MultP_eq_tan hx0 hx (by positivity) (by linarith [Real.pi_pos]),
    show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four, mul_one]

/-- Evaluation `iglooPleatMult (π / 2) = 0`. -/
@[simp]
theorem iglooPleatMult_pi_div_two : iglooPleatMult (Real.pi / 2) = 0 := by
  rw [iglooPleatMult_def, deg4MultP_def,
    show (Real.pi / 2 + Real.pi / 2) / 2 = Real.pi / 2 by ring, Real.cos_pi_div_two, zero_div]

/-- Evaluation `iglooPleatMult (π / 3) = 2 - √3`. -/
theorem iglooPleatMult_pi_div_three : iglooPleatMult (Real.pi / 3) = 2 - Real.sqrt 3 := by
  rw [iglooPleatMult_eq_tan (by positivity) (by linarith [Real.pi_pos]),
    show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.tan_pi_div_six]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hden : 1 + 1 / Real.sqrt 3 ≠ 0 := by positivity
  have hs3_ne : Real.sqrt 3 ≠ 0 := by positivity
  rw [div_eq_iff hden]
  field_simp [hs3_ne]
  ring_nf
  rw [hs3]
  ring

private lemma tan_half_pos_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx : x < Real.pi) :
    0 < Real.tan (x / 2) :=
  Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)

private lemma one_sub_tan_mul_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < Real.pi) :
    0 < 1 - Real.tan (α / 2) * Real.tan (β / 2) := by
  have hcα : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcβ : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcab : 0 < Real.cos ((α + β) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hsub : 1 - Real.sin (α / 2) / Real.cos (α / 2) * (Real.sin (β / 2) / Real.cos (β / 2)) =
      Real.cos ((α + β) / 2) / (Real.cos (α / 2) * Real.cos (β / 2)) := by
    rw [show (α + β) / 2 = α / 2 + β / 2 by ring, Real.cos_add]
    field_simp [hcα.ne', hcβ.ne']
  rw [hsub]
  exact div_pos hcab (mul_pos hcα hcβ)

private lemma iglooPleatMult_pi_sub_add_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) :
    let ta := Real.tan (α / 2)
    let tb := Real.tan (β / 2)
    iglooPleatMult (Real.pi - α - β) = (ta * tb + ta + tb - 1) / (1 + ta + tb - ta * tb) := by
  intro ta tb
  have hγ0 : 0 < Real.pi - α - β := by linarith
  have hγ : Real.pi - α - β < Real.pi := by linarith
  rw [iglooPleatMult_eq_tan hγ0 hγ]
  have hcα : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hcβ : Real.cos (β / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hcab : Real.cos ((α + β) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have htan_ab : Real.tan ((α + β) / 2) = (ta + tb) / (1 - ta * tb) :=
    tan_add_div_two hcα hcβ hcab
  have htan_g : Real.tan ((Real.pi - α - β) / 2) = (1 - ta * tb) / (ta + tb) := by
    rw [show (Real.pi - α - β) / 2 = Real.pi / 2 - (α + β) / 2 by ring,
      Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      ← inv_div, ← Real.tan_eq_sin_div_cos, htan_ab, inv_div]
  have hta_pos : 0 < ta := tan_half_pos_of_Ioo hα (by linarith)
  have htb_pos : 0 < tb := tan_half_pos_of_Ioo hβ (by linarith)
  have h1m : 0 < 1 - ta * tb := one_sub_tan_mul_pos hα hβ hαβ
  have hd1 : ta + tb ≠ 0 := by linarith
  have hd2 : 1 + ta + tb - ta * tb ≠ 0 := by linarith
  have hd3 : 1 + (1 - ta * tb) / (ta + tb) ≠ 0 := by positivity
  rw [htan_g]
  field_simp [hd1, hd2, hd3]
  ring

/-! ### 2. Half-rotation vector criterion for `belcastroHullProduct = 1` -/

private lemma iglooHalfRot_one_one_eq_neg_one_of_vec {α β ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (hv : ((rotX (-ρ₂) * rotZ (-α) * rotX (-(ρ₁ / 2)) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 1, 0] =
      -(((rotZ β * rotX ρ₃ * rotZ (Real.pi - α - β) * rotX (ρ₄ / 2) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 1, 0])) :
    (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = -1 := by
  let P : Matrix.specialOrthogonalGroup (Fin 3) ℝ := rotX (ρ₁ / 2) * rotZ α * rotX ρ₂
  let Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    rotZ β * rotX ρ₃ * rotZ (Real.pi - α - β) * rotX (ρ₄ / 2)
  have hsplit : iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ = P * Q := by
    simp only [iglooHalfRot_def, P, Q, mul_assoc]
  have hPinv : P⁻¹ = rotX (-ρ₂) * rotZ (-α) * rotX (-(ρ₁ / 2)) := by
    simp only [P, _root_.mul_inv_rev, rotX_neg, rotZ_neg, mul_assoc]
  have hPT : (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      ((P⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
    have hPTP : (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (P : Matrix (Fin 3) (Fin 3) ℝ) = 1 := P.2.1.1
    calc (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
        = (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 := (Matrix.mul_one _).symm
      _ = (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
            ((P : Matrix (Fin 3) (Fin 3) ℝ) *
              ((P⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) := by
            rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
      _ = ((P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (P : Matrix (Fin 3) (Fin 3) ℝ)) *
            ((P⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
            rw [Matrix.mul_assoc]
      _ = ((P⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
            rw [hPTP, Matrix.one_mul]
  let u : Fin 3 → ℝ := (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 1, 0]
  have hPvec : (P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![0, 1, 0] = -u := by
    rw [hPT, hPinv]; exact hv
  have h11 : (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 1 1 =
      dotProduct ((P : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ ![0, 1, 0]) u := by
    rw [hsplit, Submonoid.coe_mul]
    simp only [Matrix.mul_apply, dotProduct, Matrix.mulVec, Matrix.transpose_apply,
      Fin.sum_univ_three, u, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_zero, mul_one, zero_add, add_zero]
  have hu_norm : dotProduct u u = 1 := by
    have hQTQ : (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 := Q.2.1.1
    have h11q : ((Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 = 1 := by
      rw [hQTQ]; rfl
    have heq : dotProduct u u =
        ((Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 := by
      simp only [dotProduct, u, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mul_zero, mul_one, zero_add, add_zero]
    rw [heq, h11q]
  rw [h11, hPvec, neg_dotProduct, hu_norm]

private lemma igloo_left_vec (α ρ₁ ρ₂ : ℝ) :
    ((rotX (-ρ₂) * rotZ (-α) * rotX (-(ρ₁ / 2)) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 1, 0] =
      ![Real.sin α * Real.cos (ρ₁ / 2),
        Real.cos ρ₂ * Real.cos α * Real.cos (ρ₁ / 2) - Real.sin ρ₂ * Real.sin (ρ₁ / 2),
        -(Real.sin ρ₂ * Real.cos α * Real.cos (ρ₁ / 2) + Real.cos ρ₂ * Real.sin (ρ₁ / 2))] := by
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, rotX_mulVec, rotZ_mulVec,
    Real.cos_neg, Real.sin_neg]
  ext i; fin_cases i <;> simp <;> ring

private lemma igloo_right_vec (α β ρ₃ ρ₄ : ℝ) :
    ((rotZ β * rotX ρ₃ * rotZ (Real.pi - α - β) * rotX (ρ₄ / 2) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 1, 0] =
      ![-(Real.cos β * Real.sin (α + β) * Real.cos (ρ₄ / 2) -
            Real.sin β * (Real.cos ρ₃ * Real.cos (α + β) * Real.cos (ρ₄ / 2) +
              Real.sin ρ₃ * Real.sin (ρ₄ / 2))),
        -(Real.sin β * Real.sin (α + β) * Real.cos (ρ₄ / 2) +
            Real.cos β * (Real.cos ρ₃ * Real.cos (α + β) * Real.cos (ρ₄ / 2) +
              Real.sin ρ₃ * Real.sin (ρ₄ / 2))),
        Real.cos ρ₃ * Real.sin (ρ₄ / 2) -
          Real.sin ρ₃ * Real.cos (α + β) * Real.cos (ρ₄ / 2)] := by
  have hg : Real.pi - α - β = Real.pi - (α + β) := by ring
  rw [hg]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, rotX_mulVec, rotZ_mulVec,
    Real.cos_pi_sub, Real.sin_pi_sub]
  ext i; fin_cases i <;> simp <;> ring

/-! ### 3. Theorem `thm:genigloo`, Mode 1 -/

/-- Mode 1 folding-angle parameterization of `I_{α,β}` in terms of `ρ₄` via the parallel pleat
transform. -/
noncomputable def iglooMode1Angles (α β ρ₄ : ℝ) : Fin 6 → ℝ :=
  let t := Real.tan (ρ₄ / 4)
  let ρ₁ := 4 * Real.arctan (iglooPleatMult β * t)
  let ρ₂ := ρ₄ / 2 - 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * t)
  let ρ₃ := -2 * Real.arctan (iglooPleatMult β * t) -
    2 * Real.arctan (iglooPleatMult (Real.pi - α - β) * t)
  ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂]

/-- Definitional unfolding of `iglooMode1Angles`. -/
theorem iglooMode1Angles_def (α β ρ₄ : ℝ) :
    iglooMode1Angles α β ρ₄ =
      ![4 * Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)),
        ρ₄ / 2 - 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4)),
        -2 * Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)) -
          2 * Real.arctan (iglooPleatMult (Real.pi - α - β) * Real.tan (ρ₄ / 4)),
        ρ₄,
        -2 * Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)) -
          2 * Real.arctan (iglooPleatMult (Real.pi - α - β) * Real.tan (ρ₄ / 4)),
        ρ₄ / 2 - 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4))] :=
  (rfl)

/-- Coordinate evaluations of `iglooMode1Angles`. -/
@[simp] theorem iglooMode1Angles_zero (α β ρ₄ : ℝ) :
    iglooMode1Angles α β ρ₄ 0 = 4 * Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)) := (rfl)
/-- Coordinate evaluations of `iglooMode1Angles`. -/
@[simp] theorem iglooMode1Angles_one (α β ρ₄ : ℝ) :
    iglooMode1Angles α β ρ₄ 1 =
      ρ₄ / 2 - 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4)) := (rfl)
/-- Coordinate evaluations of `iglooMode1Angles`. -/
@[simp] theorem iglooMode1Angles_two (α β ρ₄ : ℝ) :
    iglooMode1Angles α β ρ₄ 2 =
      -2 * Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)) -
        2 * Real.arctan (iglooPleatMult (Real.pi - α - β) * Real.tan (ρ₄ / 4)) := (rfl)
/-- Coordinate evaluations of `iglooMode1Angles`. -/
@[simp] theorem iglooMode1Angles_three (α β ρ₄ : ℝ) :
    iglooMode1Angles α β ρ₄ 3 = ρ₄ := (rfl)
/-- Coordinate evaluations of `iglooMode1Angles`. -/
@[simp] theorem iglooMode1Angles_four (α β ρ₄ : ℝ) :
    iglooMode1Angles α β ρ₄ 4 = iglooMode1Angles α β ρ₄ 2 := (rfl)
/-- Coordinate evaluations of `iglooMode1Angles`. -/
@[simp] theorem iglooMode1Angles_five (α β ρ₄ : ℝ) :
    iglooMode1Angles α β ρ₄ 5 = iglooMode1Angles α β ρ₄ 1 := (rfl)

/-- **Generalized igloo Mode 1 equation for `ρ₁`**:
`tan(ρ₁ / 4) = ((1 - tan(β / 2)) / (1 + tan(β / 2))) * tan(ρ₄ / 4)`. -/
theorem iglooMode1_tan_rho1_div_four {α β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi) (ρ₄ : ℝ) :
    Real.tan (iglooMode1Angles α β ρ₄ 0 / 4) =
      ((1 - Real.tan (β / 2)) / (1 + Real.tan (β / 2))) * Real.tan (ρ₄ / 4) := by
  rw [iglooMode1Angles_zero, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.tan_arctan,
    iglooPleatMult_eq_tan hβ0 hβ]

/-- **Generalized igloo Mode 1 equation for `ρ₂`**:
`tan(ρ₂ / 2 - ρ₄ / 4) = -((1 - tan(α / 2)) / (1 + tan(α / 2))) *
((1 - tan(β / 2)) / (1 + tan(β / 2))) * tan(ρ₄ / 4)`. -/
theorem iglooMode1_tan_rho2_sub_rho4 {α β : ℝ} (hα0 : 0 < α) (hα : α < Real.pi)
    (hβ0 : 0 < β) (hβ : β < Real.pi) (ρ₄ : ℝ) :
    Real.tan (iglooMode1Angles α β ρ₄ 1 / 2 - ρ₄ / 4) =
      -((1 - Real.tan (α / 2)) / (1 + Real.tan (α / 2))) *
        ((1 - Real.tan (β / 2)) / (1 + Real.tan (β / 2))) * Real.tan (ρ₄ / 4) := by
  rw [iglooMode1Angles_one]
  have harg : (ρ₄ / 2 - 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β *
      Real.tan (ρ₄ / 4))) / 2 - ρ₄ / 4 =
      -Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4)) := by ring
  rw [harg, Real.tan_neg, Real.tan_arctan, iglooPleatMult_eq_tan hα0 hα,
    iglooPleatMult_eq_tan hβ0 hβ]
  ring

/-- **Generalized igloo Mode 1 equation for `ρ₃`**:
`tan(ρ₃ / 2) = -(sin(α / 2) * sin(ρ₄ / 2)) / (cos(α / 2) + cos(ρ₄ / 2) * sin(α / 2 + β))`. -/
theorem iglooMode1_tan_rho3_div_two {α β ρ₄ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (hρ₄ : ρ₄ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hden : Real.cos (α / 2) + Real.cos (ρ₄ / 2) * Real.sin (α / 2 + β) ≠ 0) :
    Real.tan (iglooMode1Angles α β ρ₄ 2 / 2) =
      -(Real.sin (α / 2) * Real.sin (ρ₄ / 2)) /
        (Real.cos (α / 2) + Real.cos (ρ₄ / 2) * Real.sin (α / 2 + β)) := by
  let ta := Real.tan (α / 2)
  let tb := Real.tan (β / 2)
  let u := Real.tan (ρ₄ / 4)
  let pb := iglooPleatMult β
  let pg := iglooPleatMult (Real.pi - α - β)
  have hta_pos : 0 < ta := tan_half_pos_of_Ioo hα (by linarith)
  have htb_pos : 0 < tb := tan_half_pos_of_Ioo hβ (by linarith)
  have h1m : 0 < 1 - ta * tb := one_sub_tan_mul_pos hα hβ hαβ
  have hcα : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcβ : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hc4 : 0 < Real.cos (ρ₄ / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₄.1, Real.pi_pos], by linarith [hρ₄.2, Real.pi_pos]⟩
  have hpb : pb = (1 - tb) / (1 + tb) := iglooPleatMult_eq_tan hβ (by linarith)
  have hpg : pg = (ta * tb + ta + tb - 1) / (1 + ta + tb - ta * tb) :=
    iglooPleatMult_pi_sub_add_eq hα hβ hαβ
  have hcb : Real.cos β = (1 - tb ^ 2) / (1 + tb ^ 2) := cos_eq_weierstrass hcβ.ne'
  have hsb : Real.sin β = 2 * tb / (1 + tb ^ 2) := sin_eq_weierstrass hcβ.ne'
  have hc4h : Real.cos (ρ₄ / 2) = (1 - u ^ 2) / (1 + u ^ 2) := by
    simpa [u, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using cos_eq_weierstrass (θ := ρ₄ / 2)
      (by simpa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hc4.ne')
  have hs4h : Real.sin (ρ₄ / 2) = 2 * u / (1 + u ^ 2) := by
    simpa [u, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using sin_eq_weierstrass (θ := ρ₄ / 2)
      (by simpa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hc4.ne')
  have hs_ab : Real.sin (α / 2 + β) = Real.cos (α / 2) * (ta * Real.cos β + Real.sin β) := by
    dsimp [ta]
    rw [Real.sin_add, Real.tan_eq_sin_div_cos]
    field_simp [hcα.ne']
  have hden_fac : Real.cos (α / 2) + Real.cos (ρ₄ / 2) * Real.sin (α / 2 + β) =
      Real.cos (α / 2) * (1 + Real.cos (ρ₄ / 2) * (ta * Real.cos β + Real.sin β)) := by
    rw [hs_ab]; ring
  let dg := 1 + ta + tb - ta * tb
  have hdg_pos : 0 < dg := by dsimp [dg]; linarith
  have hpg' : pg = (ta * tb + ta + tb - 1) / dg := hpg
  have h1pb_pg : 1 - pb * u * (pg * u) =
      (1 + tb ^ 2) * (1 + u ^ 2) / ((1 + tb) * dg) *
        (1 + Real.cos (ρ₄ / 2) * (ta * Real.cos β + Real.sin β)) := by
    rw [hpb, hpg', hc4h, hcb, hsb]
    field_simp [hdg_pos.ne']
    ring
  have h1_ne : 1 + Real.cos (ρ₄ / 2) * (ta * Real.cos β + Real.sin β) ≠ 0 := by
    intro hz; apply hden; rw [hden_fac, hz, mul_zero]
  have h1m_ne : 1 - pb * u * (pg * u) ≠ 0 := by
    rw [h1pb_pg]
    have d1 : (1 + tb ^ 2) * (1 + u ^ 2) ≠ 0 := by positivity
    have d2 : (1 + tb) * dg ≠ 0 := mul_ne_zero (by linarith) hdg_pos.ne'
    exact mul_ne_zero (div_ne_zero d1 d2) h1_ne
  have harg : iglooMode1Angles α β ρ₄ 2 / 2 = -(Real.arctan (pb * u) + Real.arctan (pg * u)) := by
    rw [iglooMode1Angles_two]; ring
  rw [harg, Real.tan_neg]
  have hcos_sum : Real.cos (Real.arctan (pb * u) + Real.arctan (pg * u)) ≠ 0 := by
    rw [Real.cos_add]
    have c1 : Real.cos (Real.arctan (pb * u)) ≠ 0 := (Real.cos_arctan_pos _).ne'
    have c2 : Real.cos (Real.arctan (pg * u)) ≠ 0 := (Real.cos_arctan_pos _).ne'
    have hfac : Real.cos (Real.arctan (pb * u)) * Real.cos (Real.arctan (pg * u)) -
        Real.sin (Real.arctan (pb * u)) * Real.sin (Real.arctan (pg * u)) =
        Real.cos (Real.arctan (pb * u)) * Real.cos (Real.arctan (pg * u)) *
          (1 - pb * u * (pg * u)) := by
      have ht1 : Real.sin (Real.arctan (pb * u)) = pb * u * Real.cos (Real.arctan (pb * u)) := by
        have := Real.tan_arctan (pb * u); rw [Real.tan_eq_sin_div_cos, div_eq_iff c1] at this
        exact this
      have ht2 : Real.sin (Real.arctan (pg * u)) = pg * u * Real.cos (Real.arctan (pg * u)) := by
        have := Real.tan_arctan (pg * u); rw [Real.tan_eq_sin_div_cos, div_eq_iff c2] at this
        exact this
      rw [ht1, ht2]; ring
    rw [hfac]
    exact mul_ne_zero (mul_ne_zero c1 c2) h1m_ne
  have htan_sum : Real.tan (Real.arctan (pb * u) + Real.arctan (pg * u)) =
      (pb * u + pg * u) / (1 - pb * u * (pg * u)) := by
    have h := tan_add_div_two (a := 2 * Real.arctan (pb * u)) (b := 2 * Real.arctan (pg * u))
      (by simpa using (Real.cos_arctan_pos (pb * u)).ne')
      (by simpa using (Real.cos_arctan_pos (pg * u)).ne')
      (by simpa [show (2 * Real.arctan (pb * u) + 2 * Real.arctan (pg * u)) / 2 =
        Real.arctan (pb * u) + Real.arctan (pg * u) by ring] using hcos_sum)
    simpa [show (2 * Real.arctan (pb * u) + 2 * Real.arctan (pg * u)) / 2 =
        Real.arctan (pb * u) + Real.arctan (pg * u) by ring, Real.tan_arctan] using h
  rw [htan_sum, hden_fac, show Real.sin (α / 2) = ta * Real.cos (α / 2) by
    dsimp [ta]; rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcα.ne']]
  rw [hpb, hpg', hc4h, hs4h, hcb, hsb]
  rw [neg_div]
  congr 1
  rw [div_eq_div_iff (by rwa [hpb, hpg'] at h1m_ne) (mul_ne_zero hcα.ne'
    (by rwa [hc4h, hcb, hsb] at h1_ne))]
  field_simp [hdg_pos.ne']
  ring

private lemma cos_sin_half_quarter {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Real.cos (ρ / 2) = (1 - Real.tan (ρ / 4) ^ 2) / (1 + Real.tan (ρ / 4) ^ 2) ∧
    Real.sin (ρ / 2) = 2 * Real.tan (ρ / 4) / (1 + Real.tan (ρ / 4) ^ 2) := by
  have hc : Real.cos (ρ / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ.1, Real.pi_pos], by linarith [hρ.2, Real.pi_pos]⟩).ne'
  have hc' : Real.cos ((ρ / 2) / 2) ≠ 0 := by
    simpa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using hc
  exact ⟨by simpa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using cos_eq_weierstrass hc',
    by simpa [div_div, show (2 : ℝ) * 2 = 4 by norm_num] using sin_eq_weierstrass hc'⟩

private lemma vec3_eq_neg_of_coords {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (h0 : a₀ = -b₀) (h1 : a₁ = -b₁) (h2 : a₂ = -b₂) :
    (![a₀, a₁, a₂] : Fin 3 → ℝ) = -![b₀, b₁, b₂] := by
  ext i; fin_cases i <;> simp [h0, h1, h2]

/-- **Exact Belcastro--Hull closure for Mode 1 of the generalized igloo**: for every generalized
igloo `I_{α,β}` (`0 < α`, `0 < β`, `α + β < π`) and every `ρ₄ ∈ (-π, π)`, `iglooMode1Angles`
satisfies `belcastroHullProduct (genIglooPattern α β) (iglooMode1Angles α β ρ₄) = 1`. -/
theorem belcastroHullProduct_genIglooPattern_mode1 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) {ρ₄ : ℝ} (hρ₄ : ρ₄ ∈ Set.Ioo (-Real.pi) Real.pi) :
    belcastroHullProduct (genIglooPattern α β hα hβ hαβ) (iglooMode1Angles α β ρ₄) = 1 := by
  let ta := Real.tan (α / 2)
  let tb := Real.tan (β / 2)
  let u := Real.tan (ρ₄ / 4)
  let pa := iglooPleatMult α
  let pb := iglooPleatMult β
  let pg := iglooPleatMult (Real.pi - α - β)
  let ρ₁ := iglooMode1Angles α β ρ₄ 0
  let ρ₂ := iglooMode1Angles α β ρ₄ 1
  let ρ₃ := iglooMode1Angles α β ρ₄ 2
  have hmode : iglooMode1Angles α β ρ₄ = ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] := by
    ext i; fin_cases i <;> rfl
  rw [hmode, belcastroHullProduct_genIglooPattern_eq_one_iff_comm]
  refine so3_comm_reflectXZ_of_one_one_eq_neg_one _ (iglooHalfRot_one_one_eq_neg_one_of_vec ?_)
  rw [igloo_left_vec, igloo_right_vec]
  have hta_pos : 0 < ta := tan_half_pos_of_Ioo hα (by linarith)
  have htb_pos : 0 < tb := tan_half_pos_of_Ioo hβ (by linarith)
  have h1m : 0 < 1 - ta * tb := one_sub_tan_mul_pos hα hβ hαβ
  have hd_g_pos : 0 < 1 + ta + tb - ta * tb := by linarith
  have hcα : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hcβ : Real.cos (β / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hca : Real.cos α = (1 - ta ^ 2) / (1 + ta ^ 2) := cos_eq_weierstrass hcα
  have hsa : Real.sin α = 2 * ta / (1 + ta ^ 2) := sin_eq_weierstrass hcα
  have hcb : Real.cos β = (1 - tb ^ 2) / (1 + tb ^ 2) := cos_eq_weierstrass hcβ
  have hsb : Real.sin β = 2 * tb / (1 + tb ^ 2) := sin_eq_weierstrass hcβ
  have hpa : pa = (1 - ta) / (1 + ta) := iglooPleatMult_eq_tan hα (by linarith)
  have hpb : pb = (1 - tb) / (1 + tb) := iglooPleatMult_eq_tan hβ (by linarith)
  have hpg : pg = (ta * tb + ta + tb - 1) / (1 + ta + tb - ta * tb) :=
    iglooPleatMult_pi_sub_add_eq hα hβ hαβ
  obtain ⟨hc4h, hs4h⟩ := cos_sin_half_quarter hρ₄
  change Real.cos (ρ₄ / 2) = (1 - u ^ 2) / (1 + u ^ 2) at hc4h
  change Real.sin (ρ₄ / 2) = 2 * u / (1 + u ^ 2) at hs4h
  let D1 := (1 + tb) ^ 2 + (1 - tb) ^ 2 * u ^ 2
  let D2 := ((1 + ta) * (1 + tb)) ^ 2 + ((1 - ta) * (1 - tb) * u) ^ 2
  let D3 := (1 + ta + tb - ta * tb) ^ 2 + ((ta * tb + ta + tb - 1) * u) ^ 2
  have hD1_pos : 0 < D1 := by dsimp [D1]; positivity
  have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
  have hD3_pos : 0 < D3 := by dsimp [D3]; positivity
  have hc1h : Real.cos (ρ₁ / 2) = ((1 + tb) ^ 2 - (1 - tb) ^ 2 * u ^ 2) / D1 := by
    have : ρ₁ / 2 = 2 * Real.arctan (pb * u) := by dsimp [ρ₁]; rw [iglooMode1Angles_zero]; ring
    rw [this, cos_two_mul_arctan, hpb]; dsimp [D1]; field_simp
  have hs1h : Real.sin (ρ₁ / 2) = 2 * (1 - tb) * (1 + tb) * u / D1 := by
    have : ρ₁ / 2 = 2 * Real.arctan (pb * u) := by dsimp [ρ₁]; rw [iglooMode1Angles_zero]; ring
    rw [this, sin_two_mul_arctan, hpb]; dsimp [D1]; field_simp
  have hc2a : Real.cos (2 * Real.arctan (pa * pb * u)) =
      (((1 + ta) * (1 + tb)) ^ 2 - ((1 - ta) * (1 - tb) * u) ^ 2) / D2 := by
    rw [cos_two_mul_arctan, hpa, hpb]; dsimp [D2]; field_simp
  have hs2a : Real.sin (2 * Real.arctan (pa * pb * u)) =
      2 * (1 - ta) * (1 - tb) * (1 + ta) * (1 + tb) * u / D2 := by
    rw [sin_two_mul_arctan, hpa, hpb]; dsimp [D2]; field_simp
  have hc2 : Real.cos ρ₂ =
      Real.cos (ρ₄ / 2) * ((((1 + ta) * (1 + tb)) ^ 2 - ((1 - ta) * (1 - tb) * u) ^ 2) / D2) +
      Real.sin (ρ₄ / 2) * (2 * (1 - ta) * (1 - tb) * (1 + ta) * (1 + tb) * u / D2) := by
    dsimp [ρ₂]; rw [iglooMode1Angles_one, Real.cos_sub, hc2a, hs2a]
  have hs2 : Real.sin ρ₂ =
      Real.sin (ρ₄ / 2) * ((((1 + ta) * (1 + tb)) ^ 2 - ((1 - ta) * (1 - tb) * u) ^ 2) / D2) -
      Real.cos (ρ₄ / 2) * (2 * (1 - ta) * (1 - tb) * (1 + ta) * (1 + tb) * u / D2) := by
    dsimp [ρ₂]; rw [iglooMode1Angles_one, Real.sin_sub, hc2a, hs2a]
  have hc3a : Real.cos (2 * Real.arctan (pb * u)) = ((1 + tb) ^ 2 - (1 - tb) ^ 2 * u ^ 2) / D1 := by
    rw [cos_two_mul_arctan, hpb]; dsimp [D1]; field_simp
  have hs3a : Real.sin (2 * Real.arctan (pb * u)) = 2 * (1 - tb) * (1 + tb) * u / D1 := by
    rw [sin_two_mul_arctan, hpb]; dsimp [D1]; field_simp
  have hc3b : Real.cos (2 * Real.arctan (pg * u)) =
      ((1 + ta + tb - ta * tb) ^ 2 - ((ta * tb + ta + tb - 1) * u) ^ 2) / D3 := by
    rw [cos_two_mul_arctan, hpg]; dsimp [D3]; field_simp
  have hs3b : Real.sin (2 * Real.arctan (pg * u)) =
      2 * (ta * tb + ta + tb - 1) * (1 + ta + tb - ta * tb) * u / D3 := by
    rw [sin_two_mul_arctan, hpg]; dsimp [D3]; field_simp
  have hc3 : Real.cos ρ₃ =
      (((1 + tb) ^ 2 - (1 - tb) ^ 2 * u ^ 2) / D1) *
        (((1 + ta + tb - ta * tb) ^ 2 - ((ta * tb + ta + tb - 1) * u) ^ 2) / D3) -
      (2 * (1 - tb) * (1 + tb) * u / D1) *
        (2 * (ta * tb + ta + tb - 1) * (1 + ta + tb - ta * tb) * u / D3) := by
    have : ρ₃ = -(2 * Real.arctan (pb * u) + 2 * Real.arctan (pg * u)) := by
      dsimp [ρ₃]; rw [iglooMode1Angles_two]; ring
    rw [this, Real.cos_neg, Real.cos_add, hc3a, hc3b, hs3a, hs3b]
  have hs3 : Real.sin ρ₃ =
      -((2 * (1 - tb) * (1 + tb) * u / D1) *
          (((1 + ta + tb - ta * tb) ^ 2 - ((ta * tb + ta + tb - 1) * u) ^ 2) / D3) +
        (((1 + tb) ^ 2 - (1 - tb) ^ 2 * u ^ 2) / D1) *
          (2 * (ta * tb + ta + tb - 1) * (1 + ta + tb - ta * tb) * u / D3)) := by
    have : ρ₃ = -(2 * Real.arctan (pb * u) + 2 * Real.arctan (pg * u)) := by
      dsimp [ρ₃]; rw [iglooMode1Angles_two]; ring
    rw [this, Real.sin_neg, Real.sin_add, hc3a, hc3b, hs3a, hs3b]
  refine vec3_eq_neg_of_coords ?_ ?_ ?_
  · rw [Real.sin_add, Real.cos_add, hc1h, hc3, hs3, hc4h, hs4h, hca, hsa, hcb, hsb]
    field_simp [hD1_pos.ne', hD3_pos.ne']
    ring
  · rw [Real.sin_add, Real.cos_add, hc1h, hs1h, hc2, hs2, hc3, hs3, hc4h, hs4h, hca, hsa, hcb, hsb]
    field_simp [hD1_pos.ne', hD2_pos.ne', hD3_pos.ne']
    ring
  · rw [Real.cos_add, hc1h, hs1h, hc2, hs2, hc3, hs3, hc4h, hs4h, hca, hsa, hcb, hsb]
    field_simp [hD1_pos.ne', hD2_pos.ne', hD3_pos.ne']
    ring

/-- Both singularity-free reflection-plane equations hold along Mode 1. -/
theorem iglooMode1_halfImage_eq_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) {ρ₄ : ℝ} (hρ₄ : ρ₄ ∈ Set.Ioo (-Real.pi) Real.pi) :
    (iglooHalfImage α β (iglooMode1Angles α β ρ₄ 0) (iglooMode1Angles α β ρ₄ 1)
        (iglooMode1Angles α β ρ₄ 2)) 2 = 0 ∧
    (iglooHalfImage (Real.pi - α - β) β ρ₄ (iglooMode1Angles α β ρ₄ 2)
        (iglooMode1Angles α β ρ₄ 1)) 2 = 0 := by
  have hB := belcastroHullProduct_genIglooPattern_mode1 hα hβ hαβ hρ₄
  have hmode : iglooMode1Angles α β ρ₄ =
      ![iglooMode1Angles α β ρ₄ 0, iglooMode1Angles α β ρ₄ 1, iglooMode1Angles α β ρ₄ 2,
        ρ₄, iglooMode1Angles α β ρ₄ 2, iglooMode1Angles α β ρ₄ 1] := by
    ext i; fin_cases i <;> rfl
  rw [hmode] at hB
  obtain ⟨h1, h4⟩ := thm_iglooconfig_necessity hα hβ hαβ hB
  exact ⟨(iglooHalfImage_two_eq_zero_iff _ _ _ _ _).mpr h1,
    (iglooHalfImage_flip_two_eq_zero_iff _ _ _ _ _).mpr h4⟩

private lemma four_mul_arctan_mem_Ioo_pi_of_lt_one {s : ℝ} (hs : |s| < 1) :
    4 * Real.arctan s ∈ Set.Ioo (-Real.pi) Real.pi := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hs
  have ha : Real.arctan s ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s⟩
  have hp : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnp : -(Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlt1 : -(Real.pi / 4) < Real.arctan s := by
    refine (Real.strictMonoOn_tan.lt_iff_lt hnp ha).mp ?_
    have hp1 : -(Real.pi / 4) = Real.arctan (-1) := by rw [Real.arctan_neg, Real.arctan_one]
    rwa [hp1, Real.tan_arctan, Real.tan_arctan]
  have hlt2 : Real.arctan s < Real.pi / 4 := by
    refine (Real.strictMonoOn_tan.lt_iff_lt ha hp).mp ?_
    rwa [← Real.arctan_one, Real.tan_arctan, Real.tan_arctan]
  exact ⟨by linarith, by linarith⟩

/-- **Existence of a genuine Mode 1 rigid folding motion** of `I_{α,β}` through the unfolded state.
-/
theorem exists_genIgloo_mode1_rigidFolding {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 6 → ℝ,
      IsRigidFolding (genIglooPattern α β hα hβ hαβ) (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε, γ t = iglooMode1Angles α β (4 * Real.arctan t.1)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t ≠ 0) := by
  let raw : ℝ → Fin 6 → ℝ := fun s ↦
    let ρ₁ := 4 * Real.arctan (iglooPleatMult β * s)
    let ρ₂ := 2 * Real.arctan s - 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * s)
    let ρ₃ := -2 * Real.arctan (iglooPleatMult β * s) -
      2 * Real.arctan (iglooPleatMult (Real.pi - α - β) * s)
    let ρ₄ := 4 * Real.arctan s
    ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂]
  have hraw_eq : ∀ s : ℝ, raw s = iglooMode1Angles α β (4 * Real.arctan s) := fun s ↦ by
    have hhalf : 4 * Real.arctan s / 2 = 2 * Real.arctan s := by ring
    ext i; fin_cases i <;> simp [raw, hhalf]
  have hcont : Continuous raw := by
    refine continuous_pi fun i ↦ ?_
    have h1 : Continuous (fun s : ℝ ↦ 4 * Real.arctan (iglooPleatMult β * s)) :=
      continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
    have h2 : Continuous (fun s : ℝ ↦ 2 * Real.arctan s -
        2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * s)) :=
      (continuous_const.mul Real.continuous_arctan).sub
        (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id)))
    have h3 : Continuous (fun s : ℝ ↦ -2 * Real.arctan (iglooPleatMult β * s) -
        2 * Real.arctan (iglooPleatMult (Real.pi - α - β) * s)) :=
      (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))).sub
        (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id)))
    have h4 : Continuous (fun s : ℝ ↦ 4 * Real.arctan s) :=
      continuous_const.mul Real.continuous_arctan
    fin_cases i <;> dsimp [raw] <;> first | exact h1 | exact h2 | exact h3 | exact h4
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw]
  have hcl : ∀ s : ℝ, |s| ≤ 1 / 2 →
      belcastroHullProduct (genIglooPattern α β hα hβ hαβ) (raw s) = 1 := fun s hs ↦ by
    rw [hraw_eq s]
    exact belcastroHullProduct_genIglooPattern_mode1 hα hβ hαβ
      (four_mul_arctan_mem_Ioo_pi_of_lt_one (by linarith))
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    (genIglooPattern α β hα hβ hαβ) (genIglooPattern_sectorAngle_lt_pi α β hα hβ hαβ)
    hcont h0 (by norm_num : (0 : ℝ) < 1 / 2) hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ hraw_eq t.1, fun t ht hγ0 ↦ ?_⟩
  have h3 : raw t.1 3 = 0 := congrFun hγ0 3
  dsimp [raw] at h3
  have ha0 : Real.arctan t.1 = 0 := by linarith
  have htan0 : Real.tan (Real.arctan t.1) = 0 := by rw [ha0, Real.tan_zero]
  rw [Real.tan_arctan] at htan0
  exact ht htan0

/-! ### 4. Theorem `thm:genigloo`, Mode 2 (repaired) and erratum counterexample -/

/-- Denominator of `tan(ρ₃ / 2)` in Mode 2 of the generalized igloo:
`cos(α / 2 + β + ρ₄ / 2) + cos(α / 2 + β - ρ₄ / 2) - 2 * sin(α / 2)`. -/
noncomputable def iglooMode2Rho3Den (α β ρ₄ : ℝ) : ℝ :=
  Real.cos (α / 2 + β + ρ₄ / 2) + Real.cos (α / 2 + β - ρ₄ / 2) - 2 * Real.sin (α / 2)

/-- Definitional unfolding of `iglooMode2Rho3Den`. -/
theorem iglooMode2Rho3Den_def (α β ρ₄ : ℝ) :
    iglooMode2Rho3Den α β ρ₄ =
      Real.cos (α / 2 + β + ρ₄ / 2) + Real.cos (α / 2 + β - ρ₄ / 2) - 2 * Real.sin (α / 2) :=
  (rfl)

/-- Literal (unrepaired) Mode 2 angle tuple where `ρ₁` and `ρ₂` retain Mode 1's signs while `ρ₃`
uses the Mode 2 formula. -/
noncomputable def iglooMode2PaperAngles (α β ρ₄ : ℝ) : Fin 6 → ℝ :=
  let t := Real.tan (ρ₄ / 4)
  let ρ₁ := 4 * Real.arctan (iglooPleatMult β * t)
  let ρ₂ := ρ₄ / 2 - 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * t)
  let ρ₃ := 2 * Real.arctan (2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) /
    iglooMode2Rho3Den α β ρ₄)
  ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂]

/-- Definitional unfolding of `iglooMode2PaperAngles`. -/
theorem iglooMode2PaperAngles_def (α β ρ₄ : ℝ) :
    iglooMode2PaperAngles α β ρ₄ =
      ![4 * Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)),
        ρ₄ / 2 - 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4)),
        2 * Real.arctan (2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) / iglooMode2Rho3Den α β ρ₄),
        ρ₄,
        2 * Real.arctan (2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) / iglooMode2Rho3Den α β ρ₄),
        ρ₄ / 2 - 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4))] :=
  (rfl)

/-- **Erratum counterexample for literal Mode 2 of the generalized igloo**:
on `I_{π/3, π/3}` at `ρ₄ = 4 * arctan(1 / 2)`, the angle tuple satisfying all three literal Mode 2
equations violates Belcastro--Hull closure (`belcastroHullProduct ≠ 1`) and hence does not lie in
`InConfigSpace`. -/
theorem thm_genigloo_mode2_paper_counterexample :
    let hα : (0 : ℝ) < Real.pi / 3 := by positivity
    let hβ : (0 : ℝ) < Real.pi / 3 := by positivity
    let hαβ : Real.pi / 3 + Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
    let ρ₄ : ℝ := 4 * Real.arctan (1 / 2)
    let ρ := iglooMode2PaperAngles (Real.pi / 3) (Real.pi / 3) ρ₄
    Real.tan (ρ 0 / 4) =
        ((1 - Real.tan (Real.pi / 3 / 2)) / (1 + Real.tan (Real.pi / 3 / 2))) *
          Real.tan (ρ₄ / 4) ∧
      Real.tan (ρ 1 / 2 - ρ₄ / 4) =
        -((1 - Real.tan (Real.pi / 3 / 2)) / (1 + Real.tan (Real.pi / 3 / 2))) *
          ((1 - Real.tan (Real.pi / 3 / 2)) / (1 + Real.tan (Real.pi / 3 / 2))) *
          Real.tan (ρ₄ / 4) ∧
      Real.tan (ρ 2 / 2) =
        2 * Real.cos (Real.pi / 3 / 2) * Real.sin (ρ₄ / 2) /
          iglooMode2Rho3Den (Real.pi / 3) (Real.pi / 3) ρ₄ ∧
      belcastroHullProduct (genIglooPattern (Real.pi / 3) (Real.pi / 3) hα hβ hαβ) ρ ≠ 1 ∧
      ¬ InConfigSpace (genIglooPattern (Real.pi / 3) (Real.pi / 3) hα hβ hαβ) ρ := by
  intro hα hβ hαβ ρ₄ ρ
  have ht4 : Real.tan (ρ₄ / 4) = 1 / 2 := by
    dsimp [ρ₄]; rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.tan_arctan]
  have htan0 : Real.tan (ρ 0 / 4) =
      ((1 - Real.tan (Real.pi / 3 / 2)) / (1 + Real.tan (Real.pi / 3 / 2))) *
        Real.tan (ρ₄ / 4) := by
    dsimp [ρ, iglooMode2PaperAngles]
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.tan_arctan,
      iglooPleatMult_eq_tan hβ (by linarith [Real.pi_pos])]
  have htan1 : Real.tan (ρ 1 / 2 - ρ₄ / 4) =
      -((1 - Real.tan (Real.pi / 3 / 2)) / (1 + Real.tan (Real.pi / 3 / 2))) *
        ((1 - Real.tan (Real.pi / 3 / 2)) / (1 + Real.tan (Real.pi / 3 / 2))) *
        Real.tan (ρ₄ / 4) := by
    dsimp [ρ, iglooMode2PaperAngles]
    have harg : (ρ₄ / 2 - 2 * Real.arctan (iglooPleatMult (Real.pi / 3) *
        iglooPleatMult (Real.pi / 3) * Real.tan (ρ₄ / 4))) / 2 - ρ₄ / 4 =
        -Real.arctan (iglooPleatMult (Real.pi / 3) * iglooPleatMult (Real.pi / 3) *
          Real.tan (ρ₄ / 4)) := by ring
    rw [harg, Real.tan_neg, Real.tan_arctan, iglooPleatMult_eq_tan hα (by linarith [Real.pi_pos])]
    ring
  have htan2 : Real.tan (ρ 2 / 2) =
      2 * Real.cos (Real.pi / 3 / 2) * Real.sin (ρ₄ / 2) /
        iglooMode2Rho3Den (Real.pi / 3) (Real.pi / 3) ρ₄ := by
    dsimp [ρ, iglooMode2PaperAngles]
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
  have hBne :
      belcastroHullProduct (genIglooPattern (Real.pi / 3) (Real.pi / 3) hα hβ hαβ) ρ ≠ 1 := by
    intro hB
    have hsym : ρ = ![ρ 0, ρ 1, ρ 2, ρ₄, ρ 2, ρ 1] := by ext i; fin_cases i <;> rfl
    rw [hsym] at hB
    obtain ⟨_, heq4⟩ := thm_iglooconfig_necessity hα hβ hαβ hB
    have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
    have hs3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hs3_lt : Real.sqrt 3 < 9 / 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 5)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hp : iglooPleatMult (Real.pi / 3) = 2 - Real.sqrt 3 := iglooPleatMult_pi_div_three
    have hc4h : Real.cos (ρ₄ / 2) = 3 / 5 := by
      have : ρ₄ / 2 = 2 * Real.arctan (1 / 2) := by dsimp [ρ₄]; ring
      rw [this, cos_two_mul_arctan]; norm_num
    have hs4h : Real.sin (ρ₄ / 2) = 4 / 5 := by
      have : ρ₄ / 2 = 2 * Real.arctan (1 / 2) := by dsimp [ρ₄]; ring
      rw [this, sin_two_mul_arctan]; norm_num
    have ht3_val : 2 * Real.cos (Real.pi / 3 / 2) * Real.sin (ρ₄ / 2) /
        iglooMode2Rho3Den (Real.pi / 3) (Real.pi / 3) ρ₄ = -(4 * Real.sqrt 3 / 5) := by
      rw [iglooMode2Rho3Den_def, show Real.pi / 3 / 2 = Real.pi / 6 by ring,
        show Real.pi / 6 + Real.pi / 3 = Real.pi / 2 by ring, Real.cos_add, Real.cos_sub,
        Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi_div_six, Real.sin_pi_div_six,
        hs4h]
      ring
    have hc3 : Real.cos (ρ 2) = -(23 / 73) := by
      change Real.cos (2 * Real.arctan _) = _
      rw [ht3_val, cos_two_mul_arctan]
      have hsq : (-(4 * Real.sqrt 3 / 5)) ^ 2 = 48 / 25 := by
        linear_combination (16 / 25 : ℝ) * hs3
      rw [hsq]; norm_num
    have hs3_val : Real.sin (ρ 2) = -(40 * Real.sqrt 3 / 73) := by
      change Real.sin (2 * Real.arctan _) = _
      rw [ht3_val, sin_two_mul_arctan]
      have hsq : (-(4 * Real.sqrt 3 / 5)) ^ 2 = 48 / 25 := by
        linear_combination (16 / 25 : ℝ) * hs3
      rw [hsq]; ring
    have hs3h_sq : Real.sin (ρ 2 / 2) ^ 2 = 48 / 73 := by
      have h := Real.cos_two_mul' (ρ 2 / 2)
      have hsc := Real.cos_sq_add_sin_sq (ρ 2 / 2)
      rw [show 2 * (ρ 2 / 2) = ρ 2 by ring, hc3] at h
      linarith
    have ht2 : iglooPleatMult (Real.pi / 3) * iglooPleatMult (Real.pi / 3) *
        Real.tan (ρ₄ / 4) = (7 - 4 * Real.sqrt 3) / 2 := by
      rw [hp, ht4]
      linear_combination (1 / 2 : ℝ) * hs3
    have hd2_pos : 0 < 101 - 56 * Real.sqrt 3 := by linarith
    have hc2a : Real.cos (2 * Real.arctan ((7 - 4 * Real.sqrt 3) / 2)) =
        (56 * Real.sqrt 3 - 93) / (101 - 56 * Real.sqrt 3) := by
      rw [cos_two_mul_arctan]
      have hn : 1 - ((7 - 4 * Real.sqrt 3) / 2) ^ 2 = (56 * Real.sqrt 3 - 93) / 4 := by
        linear_combination -(4 : ℝ) * hs3
      have hd : 1 + ((7 - 4 * Real.sqrt 3) / 2) ^ 2 = (101 - 56 * Real.sqrt 3) / 4 := by
        linear_combination (4 : ℝ) * hs3
      rw [hn, hd, div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]
    have hs2a : Real.sin (2 * Real.arctan ((7 - 4 * Real.sqrt 3) / 2)) =
        (28 - 16 * Real.sqrt 3) / (101 - 56 * Real.sqrt 3) := by
      rw [sin_two_mul_arctan]
      have hd : 1 + ((7 - 4 * Real.sqrt 3) / 2) ^ 2 = (101 - 56 * Real.sqrt 3) / 4 := by
        linear_combination (4 : ℝ) * hs3
      rw [hd]
      field_simp [hd2_pos.ne']
      ring
    have hc2 : Real.cos (ρ 1) = (104 * Real.sqrt 3 - 167) / (5 * (101 - 56 * Real.sqrt 3)) := by
      have hρ1 : ρ 1 = ρ₄ / 2 - 2 * Real.arctan ((7 - 4 * Real.sqrt 3) / 2) := by
        dsimp [ρ, iglooMode2PaperAngles]; rw [ht2]
      rw [hρ1, Real.cos_sub, hc4h, hs4h, hc2a, hs2a]
      field_simp [hd2_pos.ne']
      ring
    have hs2 : Real.sin (ρ 1) = (272 * Real.sqrt 3 - 456) / (5 * (101 - 56 * Real.sqrt 3)) := by
      have hρ1 : ρ 1 = ρ₄ / 2 - 2 * Real.arctan ((7 - 4 * Real.sqrt 3) / 2) := by
        dsimp [ρ, iglooMode2PaperAngles]; rw [ht2]
      rw [hρ1, Real.sin_sub, hc4h, hs4h, hc2a, hs2a]
      field_simp [hd2_pos.ne']
      ring
    have hcos_2pi3 : Real.cos (Real.pi / 3 + Real.pi / 3) = -(1 / 2) := by
      rw [show Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hsin_2pi3 : Real.sin (Real.pi / 3 + Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hsin_4pi3 : Real.sin (2 * (Real.pi / 3 + Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
      rw [show 2 * (Real.pi / 3 + Real.pi / 3) = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_three]
    rw [iglooNum4_def, iglooDen4_def, hc4h, hs4h, hc2, hs2, hc3, hs3_val, hs3h_sq,
      Real.sin_pi_div_three, Real.cos_pi_div_three, hcos_2pi3, hsin_2pi3, hsin_4pi3] at heq4
    have hmul : 25 * 73 * (101 - 56 * Real.sqrt 3) *
        (3 / 5 * ((1 / 2) ^ 2 * -(Real.sqrt 3 / 2) * (48 / 73) +
          Real.sqrt 3 / 2 * -(1 / 2) *
            (2 * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) *
              ((104 * Real.sqrt 3 - 167) / (5 * (101 - 56 * Real.sqrt 3))) * (48 / 73) +
              (272 * Real.sqrt 3 - 456) / (5 * (101 - 56 * Real.sqrt 3)) *
                -(40 * Real.sqrt 3 / 73)) -
          Real.sqrt 3 / 2 * (1 / 2) *
            ((104 * Real.sqrt 3 - 167) / (5 * (101 - 56 * Real.sqrt 3)) - 1) *
            ((-(1 / 2)) ^ 2 * -(23 / 73) + (Real.sqrt 3 / 2) ^ 2)) -
        4 / 5 * (Real.sqrt 3 / 2 *
          ((272 * Real.sqrt 3 - 456) / (5 * (101 - 56 * Real.sqrt 3))) * -(23 / 73) +
          (Real.sqrt 3 / 2 * (1 / 2) *
              ((104 * Real.sqrt 3 - 167) / (5 * (101 - 56 * Real.sqrt 3))) +
            1 / 2 * (Real.sqrt 3 / 2)) * -(40 * Real.sqrt 3 / 73))) = 0 := by
      rw [heq4, sub_self, mul_zero]
    have hval : 25 * 73 * (101 - 56 * Real.sqrt 3) *
        (3 / 5 * ((1 / 2) ^ 2 * -(Real.sqrt 3 / 2) * (48 / 73) +
          Real.sqrt 3 / 2 * -(1 / 2) *
            (2 * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) *
              ((104 * Real.sqrt 3 - 167) / (5 * (101 - 56 * Real.sqrt 3))) * (48 / 73) +
              (272 * Real.sqrt 3 - 456) / (5 * (101 - 56 * Real.sqrt 3)) *
                -(40 * Real.sqrt 3 / 73)) -
          Real.sqrt 3 / 2 * (1 / 2) *
            ((104 * Real.sqrt 3 - 167) / (5 * (101 - 56 * Real.sqrt 3)) - 1) *
            ((-(1 / 2)) ^ 2 * -(23 / 73) + (Real.sqrt 3 / 2) ^ 2)) -
        4 / 5 * (Real.sqrt 3 / 2 *
          ((272 * Real.sqrt 3 - 456) / (5 * (101 - 56 * Real.sqrt 3))) * -(23 / 73) +
          (Real.sqrt 3 / 2 * (1 / 2) *
              ((104 * Real.sqrt 3 - 167) / (5 * (101 - 56 * Real.sqrt 3))) +
            1 / 2 * (Real.sqrt 3 / 2)) * -(40 * Real.sqrt 3 / 73))) =
        7008 * (Real.sqrt 3 - 1) := by
      field_simp [hd2_pos.ne']
      ring_nf
      rw [show Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 by ring,
        show Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 by ring, hs3]
      ring
    linarith
  exact ⟨htan0, htan1, htan2, hBne, fun hcfg ↦ hBne hcfg.belcastroHullProduct_eq_one⟩

/-- Repaired Mode 2 folding-angle parameterization of `I_{α,β}` matching the parallel-pleat
structure and Note 4 (negated signs on `ρ₁` and `ρ₂`, verbatim `tan(ρ₃ / 2)` formula). -/
noncomputable def iglooMode2Angles (α β ρ₄ : ℝ) : Fin 6 → ℝ :=
  let t := Real.tan (ρ₄ / 4)
  let ρ₁ := -4 * Real.arctan (iglooPleatMult β * t)
  let ρ₂ := -(ρ₄ / 2) + 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * t)
  let ρ₃ := 2 * Real.arctan (2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) /
    iglooMode2Rho3Den α β ρ₄)
  ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂]

/-- Definitional unfolding of `iglooMode2Angles`. -/
theorem iglooMode2Angles_def (α β ρ₄ : ℝ) :
    iglooMode2Angles α β ρ₄ =
      ![-4 * Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)),
        -(ρ₄ / 2) + 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4)),
        2 * Real.arctan (2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) / iglooMode2Rho3Den α β ρ₄),
        ρ₄,
        2 * Real.arctan (2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) / iglooMode2Rho3Den α β ρ₄),
        -(ρ₄ / 2) + 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4))] :=
  (rfl)

/-- Coordinate evaluations of `iglooMode2Angles`. -/
@[simp] theorem iglooMode2Angles_zero (α β ρ₄ : ℝ) :
    iglooMode2Angles α β ρ₄ 0 = -4 * Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)) := (rfl)
/-- Coordinate evaluations of `iglooMode2Angles`. -/
@[simp] theorem iglooMode2Angles_one (α β ρ₄ : ℝ) :
    iglooMode2Angles α β ρ₄ 1 =
      -(ρ₄ / 2) + 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4)) :=
  (rfl)
/-- Coordinate evaluations of `iglooMode2Angles`. -/
@[simp] theorem iglooMode2Angles_two (α β ρ₄ : ℝ) :
    iglooMode2Angles α β ρ₄ 2 =
      2 * Real.arctan (2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) /
        iglooMode2Rho3Den α β ρ₄) := (rfl)
/-- Coordinate evaluations of `iglooMode2Angles`. -/
@[simp] theorem iglooMode2Angles_three (α β ρ₄ : ℝ) :
    iglooMode2Angles α β ρ₄ 3 = ρ₄ := (rfl)
/-- Coordinate evaluations of `iglooMode2Angles`. -/
@[simp] theorem iglooMode2Angles_four (α β ρ₄ : ℝ) :
    iglooMode2Angles α β ρ₄ 4 = iglooMode2Angles α β ρ₄ 2 := (rfl)
/-- Coordinate evaluations of `iglooMode2Angles`. -/
@[simp] theorem iglooMode2Angles_five (α β ρ₄ : ℝ) :
    iglooMode2Angles α β ρ₄ 5 = iglooMode2Angles α β ρ₄ 1 := (rfl)

/-- **Repaired Mode 2 equation for `ρ₁`**:
`tan(ρ₁ / 4) = -((1 - tan(β / 2)) / (1 + tan(β / 2))) * tan(ρ₄ / 4)`. -/
theorem iglooMode2_tan_rho1_div_four {α β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi) (ρ₄ : ℝ) :
    Real.tan (iglooMode2Angles α β ρ₄ 0 / 4) =
      -((1 - Real.tan (β / 2)) / (1 + Real.tan (β / 2))) * Real.tan (ρ₄ / 4) := by
  rw [iglooMode2Angles_zero, show -4 * Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)) / 4 =
    -Real.arctan (iglooPleatMult β * Real.tan (ρ₄ / 4)) by ring, Real.tan_neg, Real.tan_arctan,
    iglooPleatMult_eq_tan hβ0 hβ]
  ring

/-- **Repaired Mode 2 equation for `ρ₂`**:
`tan(ρ₂ / 2 + ρ₄ / 4) = ((1 - tan(α / 2)) / (1 + tan(α / 2))) *
((1 - tan(β / 2)) / (1 + tan(β / 2))) * tan(ρ₄ / 4)`. -/
theorem iglooMode2_tan_rho2_add_rho4 {α β : ℝ} (hα0 : 0 < α) (hα : α < Real.pi)
    (hβ0 : 0 < β) (hβ : β < Real.pi) (ρ₄ : ℝ) :
    Real.tan (iglooMode2Angles α β ρ₄ 1 / 2 + ρ₄ / 4) =
      ((1 - Real.tan (α / 2)) / (1 + Real.tan (α / 2))) *
        ((1 - Real.tan (β / 2)) / (1 + Real.tan (β / 2))) * Real.tan (ρ₄ / 4) := by
  rw [iglooMode2Angles_one]
  have harg : (-(ρ₄ / 2) + 2 * Real.arctan (iglooPleatMult α * iglooPleatMult β *
      Real.tan (ρ₄ / 4))) / 2 + ρ₄ / 4 =
      Real.arctan (iglooPleatMult α * iglooPleatMult β * Real.tan (ρ₄ / 4)) := by ring
  rw [harg, Real.tan_arctan, iglooPleatMult_eq_tan hα0 hα, iglooPleatMult_eq_tan hβ0 hβ]

/-- **Mode 2 equation for `ρ₃`** for the generalized igloo. -/
theorem iglooMode2_tan_rho3_div_two (α β ρ₄ : ℝ) :
    Real.tan (iglooMode2Angles α β ρ₄ 2 / 2) =
      2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) /
        (Real.cos (α / 2 + β + ρ₄ / 2) + Real.cos (α / 2 + β - ρ₄ / 2) -
          2 * Real.sin (α / 2)) := by
  rw [iglooMode2Angles_two, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan,
    iglooMode2Rho3Den_def]

private lemma iglooMode2_tan_rho3_weierstrass {α β ρ₄ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (hρ₄ : ρ₄ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hden : iglooMode2Rho3Den α β ρ₄ ≠ 0) :
    let ta := Real.tan (α / 2)
    let tb := Real.tan (β / 2)
    let u := Real.tan (ρ₄ / 4)
    let q := ta * tb ^ 2 * u ^ 2 + ta * tb ^ 2 - 2 * ta * tb * u ^ 2 + 2 * ta * tb +
      ta * u ^ 2 + ta - tb ^ 2 * u ^ 2 + tb ^ 2 + u ^ 2 - 1
    q ≠ 0 ∧
      2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) / iglooMode2Rho3Den α β ρ₄ =
        -(2 * u * (tb ^ 2 + 1)) / q := by
  intro ta tb u q
  have hcα : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcβ : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcb : Real.cos β = (1 - tb ^ 2) / (1 + tb ^ 2) := cos_eq_weierstrass hcβ.ne'
  have hsb : Real.sin β = 2 * tb / (1 + tb ^ 2) := sin_eq_weierstrass hcβ.ne'
  obtain ⟨hc4h, hs4h⟩ := cos_sin_half_quarter hρ₄
  have hden_eq : iglooMode2Rho3Den α β ρ₄ =
      2 * Real.cos (α / 2) * ((Real.cos β - ta * Real.sin β) * Real.cos (ρ₄ / 2) - ta) := by
    rw [iglooMode2Rho3Den_def, Real.cos_add, Real.cos_sub, Real.cos_add,
      show Real.sin (α / 2) = ta * Real.cos (α / 2) by
        dsimp [ta]; rw [Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcα.ne']]
    ring
  have hden_rat : (Real.cos β - ta * Real.sin β) * Real.cos (ρ₄ / 2) - ta =
      -q / ((1 + tb ^ 2) * (1 + u ^ 2)) := by
    rw [hcb, hsb, hc4h]
    field_simp
    dsimp [q]; ring
  have hq_ne : q ≠ 0 := by
    intro hqz
    apply hden
    rw [hden_eq, hden_rat, hqz, neg_zero, zero_div, mul_zero]
  refine ⟨hq_ne, ?_⟩
  rw [hden_eq, hden_rat, hs4h]
  field_simp [hcα.ne', hq_ne]
  ring

/-- Parallel-pleat formula correspondence for Mode 2's `ρ₃` (with `s = -ρ₄ / 2`): when
`α + β ≠ π / 2` and `iglooMode2Rho3Den α β ρ₄ ≠ 0`, `tan(ρ₃ / 2)` agrees with the sum of the two
pleat angles `2 * arctan(tan(s / 2) / p(π - α - β, π / 2)) -
2 * arctan(p(β, π / 2) * tan(s / 2))`. -/
theorem iglooMode2_tan_rho3_eq_pleat {α β ρ₄ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (hαβ_ne : α + β ≠ Real.pi / 2)
    (hρ₄ : ρ₄ ∈ Set.Ioo (-Real.pi) Real.pi) (hden : iglooMode2Rho3Den α β ρ₄ ≠ 0) :
    let u := Real.tan (ρ₄ / 4)
    let pb := iglooPleatMult β
    let pg := iglooPleatMult (Real.pi - α - β)
    1 + pb * u ^ 2 / pg ≠ 0 ∧
      Real.tan (iglooMode2Angles α β ρ₄ 2 / 2) =
        (pb * u - u / pg) / (1 + pb * u ^ 2 / pg) := by
  intro u pb pg
  let ta := Real.tan (α / 2)
  let tb := Real.tan (β / 2)
  have hta_pos : 0 < ta := tan_half_pos_of_Ioo hα (by linarith)
  have htb_pos : 0 < tb := tan_half_pos_of_Ioo hβ (by linarith)
  have h1m : 0 < 1 - ta * tb := one_sub_tan_mul_pos hα hβ hαβ
  have hd_g_pos : 0 < 1 + ta + tb - ta * tb := by linarith
  have hpb : pb = (1 - tb) / (1 + tb) := iglooPleatMult_eq_tan hβ (by linarith)
  have hpg : pg = (ta * tb + ta + tb - 1) / (1 + ta + tb - ta * tb) :=
    iglooPleatMult_pi_sub_add_eq hα hβ hαβ
  have hpg_ne : pg ≠ 0 := by
    dsimp [pg]
    rw [iglooPleatMult_def, deg4MultP_def]
    have hcos_num : Real.cos ((Real.pi - α - β + Real.pi / 2) / 2) ≠ 0 := by
      have harg : (Real.pi - α - β + Real.pi / 2) / 2 =
          (Real.pi / 2 - (α + β)) / 2 + Real.pi / 2 := by ring
      rw [harg, Real.cos_add_pi_div_two, neg_ne_zero]
      intro hs
      have hzero : (Real.pi / 2 - (α + β)) / 2 = 0 := by
        rcases lt_trichotomy ((Real.pi / 2 - (α + β)) / 2) 0 with hlt | heq | hgt
        · exfalso
          have hpos := Real.sin_pos_of_pos_of_lt_pi
            (by linarith : 0 < -((Real.pi / 2 - (α + β)) / 2)) (by linarith)
          rw [Real.sin_neg] at hpos; linarith
        · exact heq
        · exfalso
          have hpos := Real.sin_pos_of_pos_of_lt_pi hgt (by linarith)
          linarith
      exact hαβ_ne (by linarith)
    have hcos_den : Real.cos ((Real.pi - α - β - Real.pi / 2) / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'
    exact div_ne_zero hcos_num hcos_den
  obtain ⟨hq_ne, hrat⟩ := iglooMode2_tan_rho3_weierstrass hα hβ hαβ hρ₄ hden
  let q := ta * tb ^ 2 * u ^ 2 + ta * tb ^ 2 - 2 * ta * tb * u ^ 2 + 2 * ta * tb +
    ta * u ^ 2 + ta - tb ^ 2 * u ^ 2 + tb ^ 2 + u ^ 2 - 1
  change q ≠ 0 at hq_ne
  change 2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) / iglooMode2Rho3Den α β ρ₄ =
    -(2 * u * (tb ^ 2 + 1)) / q at hrat
  let dg := 1 + ta + tb - ta * tb
  let ng := ta * tb + ta + tb - 1
  have hdg_ne : dg ≠ 0 := by dsimp [dg]; linarith
  have hng_ne : ng ≠ 0 := by
    intro hz; apply hpg_ne; rw [hpg]; exact div_eq_zero_iff.mpr (Or.inl hz)
  have hpg' : pg = ng / dg := hpg
  have hd_tb : 1 + tb ≠ 0 := by linarith
  have h1p_eq : 1 + pb * u ^ 2 / pg = q / ((1 + tb) * ng) := by
    rw [hpb, hpg']
    field_simp [hd_tb, hdg_ne, hng_ne]
    dsimp only [q, dg, ng]
    ring
  have h1p_ne : 1 + pb * u ^ 2 / pg ≠ 0 := by
    rw [h1p_eq]
    exact div_ne_zero hq_ne (mul_ne_zero hd_tb hng_ne)
  refine ⟨h1p_ne, ?_⟩
  rw [iglooMode2_tan_rho3_div_two, ← iglooMode2Rho3Den_def, hrat]
  rw [h1p_eq, hpb, hpg']
  field_simp [hd_tb, hdg_ne, hng_ne, hq_ne]
  dsimp only [dg, ng]
  ring

/-- **Exact Belcastro--Hull closure for repaired Mode 2 of the generalized igloo**: for every
generalized igloo `I_{α,β}` (`0 < α`, `0 < β`, `α + β < π`) and every `ρ₄ ∈ (-π, π)` with
`iglooMode2Rho3Den α β ρ₄ ≠ 0`, `iglooMode2Angles` satisfies
`belcastroHullProduct (genIglooPattern α β) (iglooMode2Angles α β ρ₄) = 1`. -/
theorem belcastroHullProduct_genIglooPattern_mode2 {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) {ρ₄ : ℝ} (hρ₄ : ρ₄ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hden : iglooMode2Rho3Den α β ρ₄ ≠ 0) :
    belcastroHullProduct (genIglooPattern α β hα hβ hαβ) (iglooMode2Angles α β ρ₄) = 1 := by
  let ta := Real.tan (α / 2)
  let tb := Real.tan (β / 2)
  let u := Real.tan (ρ₄ / 4)
  let pa := iglooPleatMult α
  let pb := iglooPleatMult β
  let ρ₁ := iglooMode2Angles α β ρ₄ 0
  let ρ₂ := iglooMode2Angles α β ρ₄ 1
  let ρ₃ := iglooMode2Angles α β ρ₄ 2
  have hmode : iglooMode2Angles α β ρ₄ = ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] := by
    ext i; fin_cases i <;> rfl
  rw [hmode, belcastroHullProduct_genIglooPattern_eq_one_iff_comm]
  refine so3_comm_reflectXZ_of_one_one_eq_neg_one _ (iglooHalfRot_one_one_eq_neg_one_of_vec ?_)
  rw [igloo_left_vec, igloo_right_vec]
  have hta_pos : 0 < ta := tan_half_pos_of_Ioo hα (by linarith)
  have htb_pos : 0 < tb := tan_half_pos_of_Ioo hβ (by linarith)
  have hcα : Real.cos (α / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hcβ : Real.cos (β / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩).ne'
  have hca : Real.cos α = (1 - ta ^ 2) / (1 + ta ^ 2) := cos_eq_weierstrass hcα
  have hsa : Real.sin α = 2 * ta / (1 + ta ^ 2) := sin_eq_weierstrass hcα
  have hcb : Real.cos β = (1 - tb ^ 2) / (1 + tb ^ 2) := cos_eq_weierstrass hcβ
  have hsb : Real.sin β = 2 * tb / (1 + tb ^ 2) := sin_eq_weierstrass hcβ
  have hpa : pa = (1 - ta) / (1 + ta) := iglooPleatMult_eq_tan hα (by linarith)
  have hpb : pb = (1 - tb) / (1 + tb) := iglooPleatMult_eq_tan hβ (by linarith)
  obtain ⟨hc4h, hs4h⟩ := cos_sin_half_quarter hρ₄
  change Real.cos (ρ₄ / 2) = (1 - u ^ 2) / (1 + u ^ 2) at hc4h
  change Real.sin (ρ₄ / 2) = 2 * u / (1 + u ^ 2) at hs4h
  obtain ⟨hq_ne, ht3_eq⟩ := iglooMode2_tan_rho3_weierstrass hα hβ hαβ hρ₄ hden
  let q := ta * tb ^ 2 * u ^ 2 + ta * tb ^ 2 - 2 * ta * tb * u ^ 2 + 2 * ta * tb +
    ta * u ^ 2 + ta - tb ^ 2 * u ^ 2 + tb ^ 2 + u ^ 2 - 1
  change q ≠ 0 at hq_ne
  change 2 * Real.cos (α / 2) * Real.sin (ρ₄ / 2) / iglooMode2Rho3Den α β ρ₄ =
    -(2 * u * (tb ^ 2 + 1)) / q at ht3_eq
  let D1 := (1 + tb) ^ 2 + (1 - tb) ^ 2 * u ^ 2
  let D2 := ((1 + ta) * (1 + tb)) ^ 2 + ((1 - ta) * (1 - tb) * u) ^ 2
  let Dq := q ^ 2 + (2 * u * (tb ^ 2 + 1)) ^ 2
  have hD1_pos : 0 < D1 := by dsimp [D1]; positivity
  have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
  have hDq_pos : 0 < Dq := by
    dsimp [Dq]
    have hq2 : 0 < q ^ 2 := sq_pos_of_ne_zero hq_ne
    positivity
  have hc1h : Real.cos (ρ₁ / 2) = ((1 + tb) ^ 2 - (1 - tb) ^ 2 * u ^ 2) / D1 := by
    have : ρ₁ / 2 = -(2 * Real.arctan (pb * u)) := by dsimp [ρ₁]; rw [iglooMode2Angles_zero]; ring
    rw [this, Real.cos_neg, cos_two_mul_arctan, hpb]; dsimp [D1]; field_simp
  have hs1h : Real.sin (ρ₁ / 2) = -(2 * (1 - tb) * (1 + tb) * u / D1) := by
    have : ρ₁ / 2 = -(2 * Real.arctan (pb * u)) := by dsimp [ρ₁]; rw [iglooMode2Angles_zero]; ring
    rw [this, Real.sin_neg, sin_two_mul_arctan, hpb]; dsimp [D1]; field_simp
  have hc2a : Real.cos (2 * Real.arctan (pa * pb * u)) =
      (((1 + ta) * (1 + tb)) ^ 2 - ((1 - ta) * (1 - tb) * u) ^ 2) / D2 := by
    rw [cos_two_mul_arctan, hpa, hpb]; dsimp [D2]; field_simp
  have hs2a : Real.sin (2 * Real.arctan (pa * pb * u)) =
      2 * (1 - ta) * (1 - tb) * (1 + ta) * (1 + tb) * u / D2 := by
    rw [sin_two_mul_arctan, hpa, hpb]; dsimp [D2]; field_simp
  have hc2 : Real.cos ρ₂ =
      Real.cos (ρ₄ / 2) * ((((1 + ta) * (1 + tb)) ^ 2 - ((1 - ta) * (1 - tb) * u) ^ 2) / D2) +
      Real.sin (ρ₄ / 2) * (2 * (1 - ta) * (1 - tb) * (1 + ta) * (1 + tb) * u / D2) := by
    have : ρ₂ = -(ρ₄ / 2 - 2 * Real.arctan (pa * pb * u)) := by
      dsimp [ρ₂]; rw [iglooMode2Angles_one]; ring
    rw [this, Real.cos_neg, Real.cos_sub, hc2a, hs2a]
  have hs2 : Real.sin ρ₂ =
      -(Real.sin (ρ₄ / 2) * ((((1 + ta) * (1 + tb)) ^ 2 - ((1 - ta) * (1 - tb) * u) ^ 2) / D2) -
        Real.cos (ρ₄ / 2) * (2 * (1 - ta) * (1 - tb) * (1 + ta) * (1 + tb) * u / D2)) := by
    have : ρ₂ = -(ρ₄ / 2 - 2 * Real.arctan (pa * pb * u)) := by
      dsimp [ρ₂]; rw [iglooMode2Angles_one]; ring
    rw [this, Real.sin_neg, Real.sin_sub, hc2a, hs2a]
  have hc3 : Real.cos ρ₃ = (q ^ 2 - (2 * u * (tb ^ 2 + 1)) ^ 2) / Dq := by
    dsimp [ρ₃]; rw [iglooMode2Angles_two, ht3_eq, cos_two_mul_arctan]
    dsimp [Dq]; field_simp [hq_ne]
  have hs3 : Real.sin ρ₃ = -(4 * u * (tb ^ 2 + 1) * q) / Dq := by
    dsimp [ρ₃]; rw [iglooMode2Angles_two, ht3_eq, sin_two_mul_arctan]
    dsimp [Dq]; field_simp [hq_ne]; ring
  refine vec3_eq_neg_of_coords ?_ ?_ ?_
  · rw [Real.sin_add, Real.cos_add, hc1h, hc3, hs3, hc4h, hs4h, hca, hsa, hcb, hsb]
    field_simp [hD1_pos.ne', hDq_pos.ne']
    ring
  · rw [Real.sin_add, Real.cos_add, hc1h, hs1h, hc2, hs2, hc3, hs3, hc4h, hs4h, hca, hsa, hcb, hsb]
    field_simp [hD1_pos.ne', hD2_pos.ne', hDq_pos.ne']
    ring
  · rw [Real.cos_add, hc1h, hs1h, hc2, hs2, hc3, hs3, hc4h, hs4h, hca, hsa, hcb, hsb]
    field_simp [hD1_pos.ne', hD2_pos.ne', hDq_pos.ne']
    ring

private lemma iglooMode2Rho3Den_zero_ne {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (hαβ_ne : α + β ≠ Real.pi / 2) :
    iglooMode2Rho3Den α β 0 ≠ 0 := by
  rw [iglooMode2Rho3Den_def, zero_div, add_zero, sub_zero]
  intro h0
  have hcos : Real.cos (α / 2 + β) = Real.cos (Real.pi / 2 - α / 2) := by
    rw [Real.cos_pi_div_two_sub]; linarith
  have h1 : α / 2 + β ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have h2 : Real.pi / 2 - α / 2 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have heq := Real.injOn_cos h1 h2 hcos
  exact hαβ_ne (by linarith)

/-- **Existence of a genuine repaired Mode 2 rigid folding motion** of `I_{α,β}` through the
unfolded state whenever `α + β ≠ π / 2`. -/
theorem exists_genIgloo_mode2_rigidFolding {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (hαβ_ne : α + β ≠ Real.pi / 2) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 6 → ℝ,
      IsRigidFolding (genIglooPattern α β hα hβ hαβ) (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε, γ t = iglooMode2Angles α β (4 * Real.arctan t.1)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t ≠ 0) := by
  let denFn : ℝ → ℝ := fun s ↦ iglooMode2Rho3Den α β (4 * Real.arctan s)
  have hden_cont : Continuous denFn := by
    dsimp [denFn, iglooMode2Rho3Den]
    refine ((Real.continuous_cos.comp
      (continuous_const.add ((continuous_const.mul Real.continuous_arctan).div_const 2))).add
      (Real.continuous_cos.comp
      (continuous_const.sub ((continuous_const.mul Real.continuous_arctan).div_const 2)))).sub
      continuous_const
  have hden0 : denFn 0 ≠ 0 := by
    simpa [denFn] using iglooMode2Rho3Den_zero_ne hα hβ hαβ hαβ_ne
  have hnhd : ∀ᶠ s in nhds (0 : ℝ), denFn s ≠ 0 :=
    ContinuousAt.eventually_ne hden_cont.continuousAt hden0
  rw [Metric.eventually_nhds_iff] at hnhd
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hnhd
  let r : ℝ := min (1 / 2) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (by positivity)
  let cl : ℝ → ℝ := fun s ↦ max (-r) (min r s)
  have hcl_cont : Continuous cl :=
    continuous_const.max (continuous_const.min continuous_id)
  have hcl_den_ne : ∀ s : ℝ, denFn (cl s) ≠ 0 := fun s ↦ by
    refine hr₀ ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    have h1 : -r ≤ cl s := le_max_left _ _
    have h2 : cl s ≤ r := max_le (by linarith) (min_le_left _ _)
    have hr_lt : r < r₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hcl_eq : ∀ s : ℝ, |s| ≤ r → cl s = s := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := abs_le.mp hs
    dsimp [cl]; rw [min_eq_right h2, max_eq_right h1]
  let raw : ℝ → Fin 6 → ℝ := fun s ↦
    let u := cl s
    let ρ₁ := -4 * Real.arctan (iglooPleatMult β * u)
    let ρ₂ := -(2 * Real.arctan u) +
      2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * u)
    let ρ₃ := 2 * Real.arctan (2 * Real.cos (α / 2) * Real.sin (2 * Real.arctan u) / denFn u)
    let ρ₄ := 4 * Real.arctan u
    ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂]
  have hraw_eq : ∀ s : ℝ, |s| ≤ r →
      raw s = iglooMode2Angles α β (4 * Real.arctan s) := fun s hs ↦ by
    have hcs := hcl_eq s hs
    have hhalf : 4 * Real.arctan s / 2 = 2 * Real.arctan s := by ring
    ext i; fin_cases i <;> simp [raw, hcs, hhalf, denFn]
  have hcont : Continuous raw := by
    refine continuous_pi fun i ↦ ?_
    have h1 : Continuous (fun s : ℝ ↦ -4 * Real.arctan (iglooPleatMult β * cl s)) :=
      continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul hcl_cont))
    have h2 : Continuous (fun s : ℝ ↦ -(2 * Real.arctan (cl s)) +
        2 * Real.arctan (iglooPleatMult α * iglooPleatMult β * cl s)) :=
      ((continuous_const.mul (Real.continuous_arctan.comp hcl_cont)).neg).add
        (continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul hcl_cont)))
    have h3 : Continuous (fun s : ℝ ↦ 2 * Real.arctan
        (2 * Real.cos (α / 2) * Real.sin (2 * Real.arctan (cl s)) / denFn (cl s))) :=
      continuous_const.mul (Real.continuous_arctan.comp
        ((continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul (Real.continuous_arctan.comp hcl_cont)))).div
          (hden_cont.comp hcl_cont) hcl_den_ne))
    have h4 : Continuous (fun s : ℝ ↦ 4 * Real.arctan (cl s)) :=
      continuous_const.mul (Real.continuous_arctan.comp hcl_cont)
    fin_cases i <;> dsimp [raw] <;> first | exact h1 | exact h2 | exact h3 | exact h4
  have h0 : raw 0 = 0 := by
    have hc0 : cl 0 = 0 := hcl_eq 0 (by simp [hr_pos.le])
    ext i; fin_cases i <;> simp [raw, hc0]
  have hcl_B : ∀ s : ℝ, |s| ≤ r →
      belcastroHullProduct (genIglooPattern α β hα hβ hαβ) (raw s) = 1 := fun s hs ↦ by
    rw [hraw_eq s hs]
    have hlt1 : |s| < 1 := lt_of_le_of_lt (le_trans hs (min_le_left _ _)) (by norm_num)
    have hden_s : iglooMode2Rho3Den α β (4 * Real.arctan s) ≠ 0 := by
      have := hcl_den_ne s; rwa [hcl_eq s hs] at this
    exact belcastroHullProduct_genIglooPattern_mode2 hα hβ hαβ
      (four_mul_arctan_mem_Ioo_pi_of_lt_one hlt1) hden_s
  obtain ⟨ε, hε, hε_le, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    (genIglooPattern α β hα hβ hαβ) (genIglooPattern_sectorAngle_lt_pi α β hα hβ hαβ)
    hcont h0 hr_pos hcl_B
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ hraw_eq t.1
      (le_trans (abs_le.mpr ⟨t.2.1, t.2.2⟩) hε_le), fun t ht hγ0 ↦ ?_⟩
  have h3 : raw t.1 3 = 0 := congrFun hγ0 3
  have ht_le : |t.1| ≤ r := le_trans (abs_le.mpr ⟨t.2.1, t.2.2⟩) hε_le
  dsimp [raw] at h3
  rw [hcl_eq t.1 ht_le] at h3
  have ha0 : Real.arctan t.1 = 0 := by linarith
  have htan0 : Real.tan (Real.arctan t.1) = 0 := by rw [ha0, Real.tan_zero]
  rw [Real.tan_arctan] at htan0
  exact ht htan0

/-! ### 5. Note 4: Linear degenerations at `β = π / 2` and `α = π / 2` -/

/-- **Degeneration at `β = π / 2` (Mode 1)**: when `β = π / 2`, crease `c₁` remains flat
(`ρ₁ = 0`) and `ρ₂ = ρ₄ / 2`. -/
theorem iglooMode1_beta_pi_div_two (α ρ₄ : ℝ) :
    iglooMode1Angles α (Real.pi / 2) ρ₄ 0 = 0 ∧
    iglooMode1Angles α (Real.pi / 2) ρ₄ 1 = ρ₄ / 2 := by
  simp [iglooPleatMult_pi_div_two]

/-- **Degeneration at `β = π / 2` (repaired Mode 2)**: when `β = π / 2`, crease `c₁` remains flat
(`ρ₁ = 0`) and `ρ₂ = -ρ₄ / 2`. -/
theorem iglooMode2_beta_pi_div_two (α ρ₄ : ℝ) :
    iglooMode2Angles α (Real.pi / 2) ρ₄ 0 = 0 ∧
    iglooMode2Angles α (Real.pi / 2) ρ₄ 1 = -(ρ₄ / 2) := by
  simp [iglooPleatMult_pi_div_two]

/-- **Degeneration at `α = π / 2` (Mode 1)**: when `α = π / 2`, `ρ₂ = ρ₄ / 2`. -/
theorem iglooMode1_alpha_pi_div_two (β ρ₄ : ℝ) :
    iglooMode1Angles (Real.pi / 2) β ρ₄ 1 = ρ₄ / 2 := by
  simp [iglooPleatMult_pi_div_two]

/-- **Degeneration at `α = π / 2` (repaired Mode 2)**: when `α = π / 2`, `ρ₂ = -ρ₄ / 2`. -/
theorem iglooMode2_alpha_pi_div_two (β ρ₄ : ℝ) :
    iglooMode2Angles (Real.pi / 2) β ρ₄ 1 = -(ρ₄ / 2) := by
  simp [iglooPleatMult_pi_div_two]

end Papers.arxiv_2108_12483
