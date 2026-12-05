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

import Papers.arxiv_2108_12483.TwoPairExistence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fully General and Almost-General `(112345)` Rigid Folding Equations for `G₆₀`

Formalizes Section 4.6 of Farnham--Hull--Rumbolt (`arXiv:2108.12483v2`) on the all-`60°`
degree-6 single-vertex crease pattern `g60Pattern` under standard Lean axioms:

1. **Cut-crease vectors and general folding equations (`eq:gen1`--`eq:gen4`)**: defines
   `genRightVec`, `genLeftVec`, and `genUnrotatedVec`, proves `genRightVec_eq_genLeftVec`,
   Equation `eq:gen3` (`general_cos_rho2_eq`), and Equation `eq:gen4` (`general_rho1_eq`,
   `general_rho1_eq_of_small`).
2. **Inadmissible triples and errata counterexamples**: constructs an inadmissible triple in
   `(-π, π)³` (`not_inConfigSpace_general_zero_half_pi`) and proves counterexamples to the display
   typos and omitted angle negations in `eq:gen1`--`eq:gen2` (`general_eq_one_paper_rhs_ne`,
   `general_unrotated_paper_swap_ne`, `general_eq_two_omitted_neg_counterexample`).
3. **Almost-general `(112345)` specialization (`ρ₆ = ρ₅`)**: derives `almostGeneral_cos_rho2_eq`
   and `almostGeneral_rho1_eq`.

## Main declarations

- `Papers.arxiv_2108_12483.genRightVec`, `genLeftVec`, `genUnrotatedVec`,
  `genRightVec_eq_rotX_mulVec`, `genRightVec_eq_genLeftVec`, `general_cos_rho2_eq`,
  `genUnrotatedVec_eq`, `general_rho1_eq`, `general_rho1_eq_of_small`.
- `Papers.arxiv_2108_12483.general_eq_one_paper_rhs_ne`, `general_unrotated_paper_swap_ne`,
  `general_eq_two_omitted_neg_counterexample`, `not_inConfigSpace_general_zero_half_pi`.
- `Papers.arxiv_2108_12483.almostGeneral_cos_rho2_eq`, `almostGeneral_rho1_eq`.

## Source correspondence

Section 4.6 of `FHR-degree-6-origami-2.tex` (`arXiv:2108.12483v2`,
``): ``, ``, ``, ``.

## Formalization Notes

In Section 4.6 (`arXiv:2108.12483v2`, lines 539--561), `` writes `R_z(-π/2)` in
place of `R_z(-π/3)` (`general_eq_one_paper_rhs_ne`), line 557 swaps `R_x` and `R_z` in the inline
definition of `v` (`general_unrotated_paper_swap_ne`), and `` writes `(ρ₄, ρ₅, ρ₆)`
in place of `(-ρ₄, -ρ₅, -ρ₆)` when traversing clockwise from the fixed sector between `c₁` and `c₆`,
which leaves `` unchanged (`genLeftVec_neg`) but negates `u_z` in ``
(`general_eq_two_omitted_neg_counterexample`); moreover, `` requires the
principal-branch condition `u_y > 0` and `ρ₁ + arctan(2 tan(ρ₂ / 2)) ∈ (-π / 2, π / 2)`
(`general_rho1_eq`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_12483

open scoped Matrix

private lemma cos_neg_pi_div_three : Real.cos (-Real.pi / 3) = 1 / 2 := by
  rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg, Real.cos_pi_div_three]

private lemma sin_neg_pi_div_three : Real.sin (-Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show -Real.pi / 3 = -(Real.pi / 3) by ring, Real.sin_neg, Real.sin_pi_div_three]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  ring

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

private lemma cos_neg_two_pi_div_three : Real.cos (-2 * Real.pi / 3) = -1 / 2 := by
  rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.cos_neg, cos_two_pi_div_three]

private lemma sin_neg_two_pi_div_three : Real.sin (-2 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show -2 * Real.pi / 3 = -(2 * Real.pi / 3) by ring, Real.sin_neg, sin_two_pi_div_three]

/-! ### 3. Section 4.6: Fully general and almost-general `(112345)` rigid folding equations -/

/-- Right-side rotated cut-crease position `R(c₁, ρ₁) R(c₂, ρ₂) c₃` (`eq:gen1`). -/
noncomputable def genRightVec (ρ₁ ρ₂ : ℝ) : Fin 3 → ℝ :=
  ((creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₂ :
      Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
    xyVec (2 * Real.pi / 3)

/-- Definitional unfolding of `genRightVec`. -/
theorem genRightVec_def (ρ₁ ρ₂ : ℝ) :
    genRightVec ρ₁ ρ₂ =
      ((creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₂ :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        xyVec (2 * Real.pi / 3) := (rfl)

/-- Left-side rotated cut-crease position `R(c₆, -ρ₆) R(c₅, -ρ₅) R(c₄, -ρ₄) c₃` obtained by
traversing clockwise from the fixed sector between `c₁` and `c₆` (`eq:gen2` with clockwise minus
signs). -/
noncomputable def genLeftVec (ρ₄ ρ₅ ρ₆ : ℝ) : Fin 3 → ℝ :=
  ((creaseRot (-Real.pi / 3) (-ρ₆) * creaseRot (-2 * Real.pi / 3) (-ρ₅) *
      creaseRot (-Real.pi) (-ρ₄) :
      Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
    xyVec (2 * Real.pi / 3)

/-- Definitional unfolding of `genLeftVec`. -/
theorem genLeftVec_def (ρ₄ ρ₅ ρ₆ : ℝ) :
    genLeftVec ρ₄ ρ₅ ρ₆ =
      ((creaseRot (-Real.pi / 3) (-ρ₆) * creaseRot (-2 * Real.pi / 3) (-ρ₅) *
          creaseRot (-Real.pi) (-ρ₄) :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        xyVec (2 * Real.pi / 3) := (rfl)

/-- Partially folded crease vector `v = R(c₂, ρ₂) c₃` before rotating about `c₁` (`x`-axis). -/
noncomputable def genUnrotatedVec (ρ₂ : ℝ) : Fin 3 → ℝ :=
  ((creaseRot (Real.pi / 3) ρ₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (2 * Real.pi / 3)

/-- Definitional unfolding of `genUnrotatedVec`. -/
theorem genUnrotatedVec_def (ρ₂ : ℝ) :
    genUnrotatedVec ρ₂ =
      ((creaseRot (Real.pi / 3) ρ₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (2 * Real.pi / 3) := (rfl)

/-- `genRightVec ρ₁ ρ₂` is obtained by applying `rotX ρ₁` to `genUnrotatedVec ρ₂`. -/
theorem genRightVec_eq_rotX_mulVec (ρ₁ ρ₂ : ℝ) :
    genRightVec ρ₁ ρ₂ =
      ((rotX ρ₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        genUnrotatedVec ρ₂ := by
  rw [genRightVec_def, genUnrotatedVec_def, creaseRot_zero_dir, Submonoid.coe_mul,
    ← Matrix.mulVec_mulVec]

/-- Equating the cut crease `c₃ = xyVec (2π / 3)` across both chains from
`belcastroHullProduct g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] = 1` yields
`genRightVec ρ₁ ρ₂ = genLeftVec ρ₄ ρ₅ ρ₆`. -/
theorem genRightVec_eq_genLeftVec {ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ : ℝ}
    (h : belcastroHullProduct g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] = 1) :
    genRightVec ρ₁ ρ₂ = genLeftVec ρ₄ ρ₅ ρ₆ := by
  have hc : creaseRotProduct g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] = 1 := by
    rw [creaseRotProduct_eq_belcastroHullProduct, h]
  rw [creaseRotProduct_g60Pattern] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have hdir4 : creaseRot Real.pi (-ρ₄) = creaseRot (-Real.pi) (-ρ₄) := by
    rw [← creaseRot_add_dir_two_pi (-Real.pi) (-ρ₄)]
    congr 1; ring
  have hdir5 : creaseRot (4 * Real.pi / 3) (-ρ₅) = creaseRot (-2 * Real.pi / 3) (-ρ₅) := by
    rw [← creaseRot_add_dir_two_pi (-2 * Real.pi / 3) (-ρ₅)]
    congr 1; ring
  have hdir6 : creaseRot (5 * Real.pi / 3) (-ρ₆) = creaseRot (-Real.pi / 3) (-ρ₆) := by
    rw [← creaseRot_add_dir_two_pi (-Real.pi / 3) (-ρ₆)]
    congr 1; ring
  have hsplit : creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₂ * creaseRot (2 * Real.pi / 3) ρ₃ =
      creaseRot (-Real.pi / 3) (-ρ₆) * creaseRot (-2 * Real.pi / 3) (-ρ₅) *
        creaseRot (-Real.pi) (-ρ₄) := by
    rw [← hdir6, ← hdir5, ← hdir4]
    simp only [creaseRot_neg_angle]
    calc creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₂ * creaseRot (2 * Real.pi / 3) ρ₃
        = (creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₂ * creaseRot (2 * Real.pi / 3) ρ₃ *
            creaseRot Real.pi ρ₄ * creaseRot (4 * Real.pi / 3) ρ₅ *
            creaseRot (5 * Real.pi / 3) ρ₆) *
          ((creaseRot (5 * Real.pi / 3) ρ₆)⁻¹ * (creaseRot (4 * Real.pi / 3) ρ₅)⁻¹ *
            (creaseRot Real.pi ρ₄)⁻¹) := by group
      _ = 1 * ((creaseRot (5 * Real.pi / 3) ρ₆)⁻¹ * (creaseRot (4 * Real.pi / 3) ρ₅)⁻¹ *
            (creaseRot Real.pi ρ₄)⁻¹) := by rw [hc]
      _ = _ := by group
  rw [genRightVec_def, genLeftVec_def, ← hsplit]
  let R₁₂ := creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₂
  change (R₁₂ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (2 * Real.pi / 3) =
    ((R₁₂ * creaseRot (2 * Real.pi / 3) ρ₃ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (2 * Real.pi / 3)
  conv_rhs => rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, creaseRot_mulVec_xyVec]

/-- Explicit closed-form coordinates of `genUnrotatedVec ρ₂`. -/
theorem genUnrotatedVec_eq (ρ₂ : ℝ) :
    genUnrotatedVec ρ₂ =
      ![(1 - 3 * Real.cos ρ₂) / 4,
        (Real.sqrt 3 / 2) * Real.cos (ρ₂ / 2) ^ 2,
        (Real.sqrt 3 / 2) * Real.sin ρ₂] := by
  rw [genUnrotatedVec_def, creaseRot_def, Submonoid.coe_mul, Submonoid.coe_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rotZ_mulVec_xyVec,
    show 2 * Real.pi / 3 + -(Real.pi / 3) = Real.pi / 3 by ring]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hhalf : Real.cos (ρ₂ / 2) ^ 2 = (1 + Real.cos ρ₂) / 2 := by
    have hc := Real.cos_two_mul (ρ₂ / 2)
    rw [show 2 * (ρ₂ / 2) = ρ₂ by ring] at hc
    linarith
  ext i; fin_cases i
  · simp [xyVec_def, Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith [hsq3]
  · simp [xyVec_def, Real.cos_pi_div_three, Real.sin_pi_div_three, hhalf]
    ring
  · simp [xyVec_def, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring

/-- The `x`-coordinate of `genRightVec ρ₁ ρ₂` depends only on `ρ₂` and equals
`(1 - 3 cos ρ₂) / 4`. -/
theorem genRightVec_zero (ρ₁ ρ₂ : ℝ) :
    genRightVec ρ₁ ρ₂ 0 = (1 - 3 * Real.cos ρ₂) / 4 := by
  rw [genRightVec_eq_rotX_mulVec, genUnrotatedVec_eq]
  simp

/-- Equation `eq:gen3` expressing `cos ρ₂` in terms of `(ρ₄, ρ₅, ρ₆)` from
`belcastroHullProduct g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] = 1`. -/
theorem general_cos_rho2_eq_of_belcastroHull {ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ : ℝ}
    (h : belcastroHullProduct g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] = 1) :
    Real.cos ρ₂ =
      (1 / 4) * (1 + Real.cos ρ₆ - 2 * Real.sin ρ₄ * Real.sin ρ₅ -
        2 * Real.cos ρ₆ * Real.sin ρ₄ * Real.sin ρ₅ -
        2 * Real.sin ρ₅ * Real.sin ρ₆ +
        Real.cos ρ₅ * (1 + Real.cos ρ₆ - 4 * Real.sin ρ₄ * Real.sin ρ₆) +
        Real.cos ρ₄ * (1 - 3 * Real.cos ρ₆ + Real.cos ρ₅ * (1 + Real.cos ρ₆) -
          2 * Real.sin ρ₅ * Real.sin ρ₆)) := by
  have hx := congrFun (genRightVec_eq_genLeftVec h) 0
  rw [genRightVec_zero, genLeftVec_def] at hx
  simp only [creaseRot_def, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    xyVec_two_pi_div_three, rotX_mulVec, rotZ_mulVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.cos_neg, Real.sin_neg,
    Real.cos_pi, Real.sin_pi, cos_neg_pi_div_three, sin_neg_pi_div_three,
    cos_neg_two_pi_div_three, sin_neg_two_pi_div_three] at hx
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq3]; norm_num
  have hx0 := sub_eq_zero.mpr hx
  ring_nf at hx0
  simp only [hsq3, hsq3_4] at hx0
  linarith

/-- Equation `eq:gen3` expressing `cos ρ₂` in terms of `(ρ₄, ρ₅, ρ₆)` for any state in
`InConfigSpace g60Pattern`. -/
theorem general_cos_rho2_eq {ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆]) :
    Real.cos ρ₂ =
      (1 / 4) * (1 + Real.cos ρ₆ - 2 * Real.sin ρ₄ * Real.sin ρ₅ -
        2 * Real.cos ρ₆ * Real.sin ρ₄ * Real.sin ρ₅ -
        2 * Real.sin ρ₅ * Real.sin ρ₆ +
        Real.cos ρ₅ * (1 + Real.cos ρ₆ - 4 * Real.sin ρ₄ * Real.sin ρ₆) +
        Real.cos ρ₄ * (1 - 3 * Real.cos ρ₆ + Real.cos ρ₅ * (1 + Real.cos ρ₆) -
          2 * Real.sin ρ₅ * Real.sin ρ₆)) :=
  general_cos_rho2_eq_of_belcastroHull h.belcastroHullProduct_eq_one

/-- For every non-flat folding angle `ρ₂ ∈ (-π, π)`, `genUnrotatedVec ρ₂ 1 > 0`. -/
theorem genUnrotatedVec_one_pos {ρ₂ : ℝ} (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi) :
    0 < genUnrotatedVec ρ₂ 1 := by
  rw [genUnrotatedVec_eq]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hcos : 0 < Real.cos (ρ₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₂.1], by linarith [hρ₂.2]⟩
  positivity

/-- For every `ρ₂ ∈ (-π, π)`, `genUnrotatedVec ρ₂ 2 / genUnrotatedVec ρ₂ 1 = 2 tan(ρ₂ / 2)`. -/
theorem genUnrotatedVec_two_div_one {ρ₂ : ℝ} (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi) :
    genUnrotatedVec ρ₂ 2 / genUnrotatedVec ρ₂ 1 = 2 * Real.tan (ρ₂ / 2) := by
  rw [genUnrotatedVec_eq]
  simp only [Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hcos : Real.cos (ρ₂ / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₂.1], by linarith [hρ₂.2]⟩).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsin : Real.sin ρ₂ = 2 * Real.sin (ρ₂ / 2) * Real.cos (ρ₂ / 2) := by
    conv_lhs => rw [show ρ₂ = 2 * (ρ₂ / 2) by ring, Real.sin_two_mul]
  rw [hsin, Real.tan_eq_sin_div_cos]
  field_simp [hcos, hs3]

/-- Relation between the `y`- and `z`-coordinates of `u = genLeftVec ρ₄ ρ₅ ρ₆` and
`v = genUnrotatedVec ρ₂` when `belcastroHullProduct g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] = 1`. -/
theorem genLeftVec_yz_eq {ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ : ℝ}
    (h : belcastroHullProduct g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] = 1) :
    genLeftVec ρ₄ ρ₅ ρ₆ 1 =
        Real.cos ρ₁ * genUnrotatedVec ρ₂ 1 - Real.sin ρ₁ * genUnrotatedVec ρ₂ 2 ∧
      genLeftVec ρ₄ ρ₅ ρ₆ 2 =
        Real.sin ρ₁ * genUnrotatedVec ρ₂ 1 + Real.cos ρ₁ * genUnrotatedVec ρ₂ 2 := by
  have heq := (genRightVec_eq_genLeftVec h).symm.trans (genRightVec_eq_rotX_mulVec ρ₁ ρ₂)
  exact ⟨by simpa using congrFun heq 1, by simpa using congrFun heq 2⟩

/-- Equation `eq:gen4` expressing `ρ₁` in terms of `u = genLeftVec ρ₄ ρ₅ ρ₆` and `ρ₂` on the
principal `arctan` branch (`0 < u 1` and `ρ₁ + arctan(2 tan(ρ₂ / 2)) ∈ (-π / 2, π / 2)`). -/
theorem general_rho1_eq {ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆])
    (hu₁ : 0 < genLeftVec ρ₄ ρ₅ ρ₆ 1)
    (hbranch : ρ₁ + Real.arctan (2 * Real.tan (ρ₂ / 2)) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ρ₁ = Real.arctan (genLeftVec ρ₄ ρ₅ ρ₆ 2 / genLeftVec ρ₄ ρ₅ ρ₆ 1) -
      Real.arctan (2 * Real.tan (ρ₂ / 2)) := by
  have hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi := by
    simpa using h.mem_Ioo_pi (by decide : 2 ≤ 6) 1
  obtain ⟨hy, hz⟩ := genLeftVec_yz_eq h.belcastroHullProduct_eq_one
  let φ : ℝ := Real.arctan (2 * Real.tan (ρ₂ / 2))
  have hcφ_pos : 0 < Real.cos φ := Real.cos_arctan_pos _
  have hv₁_pos : 0 < genUnrotatedVec ρ₂ 1 := genUnrotatedVec_one_pos hρ₂
  let r : ℝ := genUnrotatedVec ρ₂ 1 / Real.cos φ
  have hr_pos : 0 < r := div_pos hv₁_pos hcφ_pos
  have hv₁_eq : genUnrotatedVec ρ₂ 1 = r * Real.cos φ := by
    dsimp only [r]; exact (div_mul_cancel₀ _ hcφ_pos.ne').symm
  have hv₂_eq : genUnrotatedVec ρ₂ 2 = r * Real.sin φ := by
    have htanφ : Real.tan φ = 2 * Real.tan (ρ₂ / 2) := Real.tan_arctan _
    have hdiv := genUnrotatedVec_two_div_one hρ₂
    rw [div_eq_iff hv₁_pos.ne', ← htanφ, Real.tan_eq_sin_div_cos] at hdiv
    calc genUnrotatedVec ρ₂ 2 = (Real.sin φ / Real.cos φ) * (r * Real.cos φ) := by
          rw [← hv₁_eq]; exact hdiv
      _ = r * Real.sin φ := by field_simp [hcφ_pos.ne']
  have hu₁_eq : genLeftVec ρ₄ ρ₅ ρ₆ 1 = r * Real.cos (ρ₁ + φ) := by
    rw [hy, hv₁_eq, hv₂_eq, Real.cos_add]; ring
  have hu₂_eq : genLeftVec ρ₄ ρ₅ ρ₆ 2 = r * Real.sin (ρ₁ + φ) := by
    rw [hz, hv₁_eq, hv₂_eq, Real.sin_add]; ring
  have hquot : genLeftVec ρ₄ ρ₅ ρ₆ 2 / genLeftVec ρ₄ ρ₅ ρ₆ 1 = Real.tan (ρ₁ + φ) := by
    have hc_sum : Real.cos (ρ₁ + φ) ≠ 0 := by
      intro hz0; rw [hu₁_eq, hz0, mul_zero] at hu₁; exact lt_irrefl 0 hu₁
    rw [hu₁_eq, hu₂_eq, Real.tan_eq_sin_div_cos]
    field_simp [hr_pos.ne', hc_sum]
  rw [hquot, Real.arctan_tan hbranch.1 hbranch.2]
  ring

/-- In the explicit open neighborhood `|ρ₁| < π / 6` and `|ρ₂| < π / 3` of the unfolded state,
both principal-branch conditions `0 < genLeftVec ρ₄ ρ₅ ρ₆ 1` and
`ρ₁ + arctan(2 tan(ρ₂ / 2)) ∈ (-π / 2, π / 2)` hold automatically, so Equation `eq:gen4` holds
without extra branch assumptions. -/
theorem general_rho1_eq_of_small {ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆])
    (hρ₁ : |ρ₁| < Real.pi / 6) (hρ₂ : |ρ₂| < Real.pi / 3) :
    0 < genLeftVec ρ₄ ρ₅ ρ₆ 1 ∧
      ρ₁ = Real.arctan (genLeftVec ρ₄ ρ₅ ρ₆ 2 / genLeftVec ρ₄ ρ₅ ρ₆ 1) -
        Real.arctan (2 * Real.tan (ρ₂ / 2)) := by
  have h1_bd := abs_lt.mp hρ₁
  have h2_bd := abs_lt.mp hρ₂
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have htan_lt : |2 * Real.tan (ρ₂ / 2)| < Real.tan (Real.pi / 3) := by
    have hlt_up : ρ₂ / 2 < Real.pi / 6 := by linarith
    have hgt_lo : -(Real.pi / 6) < ρ₂ / 2 := by linarith
    have ht_up : Real.tan (ρ₂ / 2) < 1 / Real.sqrt 3 := by
      rw [← Real.tan_pi_div_six]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hlt_up
    have ht_lo : -(1 / Real.sqrt 3) < Real.tan (ρ₂ / 2) := by
      rw [← Real.tan_pi_div_six, ← Real.tan_neg]
      exact Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) hgt_lo
    have h2_lt_s3 : 2 / Real.sqrt 3 < Real.sqrt 3 := by
      rw [div_lt_iff₀ hs3_pos]; linarith
    have h2_eq : 2 * (1 / Real.sqrt 3) = 2 / Real.sqrt 3 := by ring
    rw [Real.tan_pi_div_three, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hφ_abs : |Real.arctan (2 * Real.tan (ρ₂ / 2))| < Real.pi / 3 := by
    have hbd := abs_lt.mp htan_lt
    have heq_p3 : Real.arctan (Real.tan (Real.pi / 3)) = Real.pi / 3 :=
      Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [abs_lt]
    refine ⟨?_, ?_⟩
    · calc -(Real.pi / 3) = -Real.arctan (Real.tan (Real.pi / 3)) := by rw [heq_p3]
        _ = Real.arctan (-Real.tan (Real.pi / 3)) := (Real.arctan_neg _).symm
        _ < Real.arctan (2 * Real.tan (ρ₂ / 2)) := Real.arctan_lt_arctan_iff.mpr hbd.1
    · calc Real.arctan (2 * Real.tan (ρ₂ / 2))
          < Real.arctan (Real.tan (Real.pi / 3)) := Real.arctan_lt_arctan_iff.mpr hbd.2
        _ = Real.pi / 3 := heq_p3
  have hφ_bd := abs_lt.mp hφ_abs
  have hbranch : ρ₁ + Real.arctan (2 * Real.tan (ρ₂ / 2)) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [h1_bd.1, hφ_bd.1], by linarith [h1_bd.2, hφ_bd.2]⟩
  obtain ⟨hy, _⟩ := genLeftVec_yz_eq h.belcastroHullProduct_eq_one
  let φ : ℝ := Real.arctan (2 * Real.tan (ρ₂ / 2))
  have hcφ_pos : 0 < Real.cos φ := Real.cos_arctan_pos _
  have hρ₂_Ioo : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨by linarith [h2_bd.1, Real.pi_pos], by linarith [h2_bd.2, Real.pi_pos]⟩
  have hv₁_pos : 0 < genUnrotatedVec ρ₂ 1 := genUnrotatedVec_one_pos hρ₂_Ioo
  have hv₂_eq : genUnrotatedVec ρ₂ 2 =
      (genUnrotatedVec ρ₂ 1 / Real.cos φ) * Real.sin φ := by
    have htanφ : Real.tan φ = 2 * Real.tan (ρ₂ / 2) := Real.tan_arctan _
    have hdiv := genUnrotatedVec_two_div_one hρ₂_Ioo
    rw [div_eq_iff hv₁_pos.ne', ← htanφ, Real.tan_eq_sin_div_cos] at hdiv
    rw [hdiv]; ring
  have hu₁_pos : 0 < genLeftVec ρ₄ ρ₅ ρ₆ 1 := by
    have hu₁_eq : genLeftVec ρ₄ ρ₅ ρ₆ 1 =
        (genUnrotatedVec ρ₂ 1 / Real.cos φ) * Real.cos (ρ₁ + φ) := by
      rw [hy, hv₂_eq, Real.cos_add]
      field_simp [hcφ_pos.ne']
    rw [hu₁_eq]
    exact mul_pos (div_pos hv₁_pos hcφ_pos) (Real.cos_pos_of_mem_Ioo hbranch)
  exact ⟨hu₁_pos, general_rho1_eq h hu₁_pos hbranch⟩

/-! #### Section 4.6 errata counterexamples and inadmissible `(ρ₄, ρ₅, ρ₆)` triple -/

/-- Negating `(ρ₄, ρ₅, ρ₆)` in `genLeftVec` leaves the `x`- and `y`-coordinates invariant while
negating the `z`-coordinate (`eq:gen2` vs `eq:gen3` and `eq:gen4`). -/
theorem genLeftVec_neg (ρ₄ ρ₅ ρ₆ : ℝ) :
    genLeftVec (-ρ₄) (-ρ₅) (-ρ₆) =
      ![genLeftVec ρ₄ ρ₅ ρ₆ 0, genLeftVec ρ₄ ρ₅ ρ₆ 1, -genLeftVec ρ₄ ρ₅ ρ₆ 2] := by
  let diagZ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
  have hZ_crease : ∀ α r : ℝ,
      diagZ * ((creaseRot α r : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) * diagZ =
        ((creaseRot α (-r) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) := by
    intro α r
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagZ, creaseRot_def, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
        -rotX_neg, -rotZ_neg]
  have hZZ : diagZ * diagZ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [diagZ]
  have hprod : ((creaseRot (-Real.pi / 3) ρ₆ * creaseRot (-2 * Real.pi / 3) ρ₅ *
        creaseRot (-Real.pi) ρ₄ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) =
      diagZ * ((creaseRot (-Real.pi / 3) (-ρ₆) * creaseRot (-2 * Real.pi / 3) (-ρ₅) *
        creaseRot (-Real.pi) (-ρ₄) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * diagZ := by
    simp only [Submonoid.coe_mul]
    rw [← hZ_crease (-Real.pi / 3) ρ₆, ← hZ_crease (-2 * Real.pi / 3) ρ₅,
      ← hZ_crease (-Real.pi) ρ₄]
    have hcancel : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, diagZ * (diagZ * M) = M := fun M ↦ by
      rw [← mul_assoc, hZZ, one_mul]
    simp only [mul_assoc, hcancel, hZZ, mul_one]
  have hc3 : diagZ *ᵥ xyVec (2 * Real.pi / 3) = xyVec (2 * Real.pi / 3) := by
    ext i; fin_cases i <;> simp [diagZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [genLeftVec_def, neg_neg, neg_neg, neg_neg, hprod, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hc3, ← genLeftVec_def]
  ext i; fin_cases i <;> simp [diagZ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Compiling erratum counterexample for `eq:gen2` + `eq:gen4`: there exists a genuine state
`![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] ∈ InConfigSpace g60Pattern` with all six folding angles nonzero in
the principal neighborhood `|ρ₁| < π / 6`, `|ρ₂| < π / 3` (`0 < u_paper 1`) for which omitting the
minus signs on `(ρ₄, ρ₅, ρ₆)` in `eq:gen2` (`u_paper = genLeftVec (-ρ₄) (-ρ₅) (-ρ₆)`) falsifies
Equation `eq:gen4`. -/
theorem general_eq_two_omitted_neg_counterexample :
    ∃ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ ρ₆ : ℝ,
      InConfigSpace g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] ∧
      (∀ i : Fin 6, (![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₆] : Fin 6 → ℝ) i ≠ 0) ∧
      |ρ₁| < Real.pi / 6 ∧ |ρ₂| < Real.pi / 3 ∧
      0 < genLeftVec (-ρ₄) (-ρ₅) (-ρ₆) 1 ∧
      ρ₁ ≠ Real.arctan (genLeftVec (-ρ₄) (-ρ₅) (-ρ₆) 2 /
          genLeftVec (-ρ₄) (-ρ₅) (-ρ₆) 1) - Real.arctan (2 * Real.tan (ρ₂ / 2)) := by
  obtain ⟨ε, ρ₂_fn, ρ₃_fn, ρ₄_fn, hε, _, _, _, _, _, _, hfold, hord⟩ :=
    exists_twoPair_isRigidFolding
  let t : ℝ := min ε (Real.pi / 12)
  have ht_pos : 0 < t := lt_min hε (by positivity)
  have ht_le_ε : t ≤ ε := min_le_left _ _
  have ht_lt_p6 : |t| < Real.pi / 6 := by
    rw [abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  have ht_lt_p3 : |t| < Real.pi / 3 := lt_trans ht_lt_p6 (by linarith [Real.pi_pos])
  have hmem : t ∈ Set.Icc (-ε) ε := ⟨by linarith, ht_le_ε⟩
  have hcfg : InConfigSpace g60Pattern ![t, t, ρ₂_fn t, ρ₂_fn t, ρ₃_fn t, ρ₄_fn t] :=
    ((isRigidFolding_iff_forall_inConfigSpace g60Pattern (-ε) ε _).mp hfold).2.2 ⟨t, hmem⟩
  obtain ⟨h4_neg, h2_pos, _, h3_gt⟩ := hord t ht_pos ht_le_ε
  obtain ⟨hu₁_pos, hrho1_eq⟩ := general_rho1_eq_of_small hcfg ht_lt_p6 ht_lt_p3
  have hu_neg := genLeftVec_neg (ρ₂_fn t) (ρ₃_fn t) (ρ₄_fn t)
  have hu_paper_1 : genLeftVec (-ρ₂_fn t) (-ρ₃_fn t) (-ρ₄_fn t) 1 =
      genLeftVec (ρ₂_fn t) (ρ₃_fn t) (ρ₄_fn t) 1 := by
    rw [hu_neg]; rfl
  have hu_paper_2 : genLeftVec (-ρ₂_fn t) (-ρ₃_fn t) (-ρ₄_fn t) 2 =
      -genLeftVec (ρ₂_fn t) (ρ₃_fn t) (ρ₄_fn t) 2 := by
    rw [hu_neg]; rfl
  have hu₂_pos : 0 < genLeftVec (ρ₂_fn t) (ρ₃_fn t) (ρ₄_fn t) 2 := by
    obtain ⟨_, hz⟩ := genLeftVec_yz_eq hcfg.belcastroHullProduct_eq_one
    rw [hz, genUnrotatedVec_eq]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val]
    have hsin_pos : 0 < Real.sin t :=
      Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [min_le_right ε (Real.pi / 12), Real.pi_pos])
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        by linarith [min_le_right ε (Real.pi / 12), Real.pi_pos]⟩
    have hcos_half : 0 < Real.cos (t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
        by linarith [min_le_right ε (Real.pi / 12), Real.pi_pos]⟩
    positivity
  refine ⟨t, t, ρ₂_fn t, ρ₂_fn t, ρ₃_fn t, ρ₄_fn t, hcfg, ?_, ht_lt_p6, ht_lt_p3,
    by rwa [hu_paper_1], ?_⟩
  · intro i; fin_cases i <;> simp
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
    · linarith
  · intro hbad
    rw [hu_paper_1, hu_paper_2, neg_div, Real.arctan_neg] at hbad
    have hatan_pos : 0 < Real.arctan (genLeftVec (ρ₂_fn t) (ρ₃_fn t) (ρ₄_fn t) 2 /
        genLeftVec (ρ₂_fn t) (ρ₃_fn t) (ρ₄_fn t) 1) := by
      simpa using Real.arctan_lt_arctan_iff.mpr (div_pos hu₂_pos hu₁_pos)
    linarith [hrho1_eq, hbad, hatan_pos]

/-- Display-typo disproof for `eq:gen1`: even at `ρ₁ = ρ₂ = 0`, writing `R_z(-π / 2)` instead of
`R_z(-π / 3)` produces a vector unequal to `genRightVec 0 0`. -/
theorem general_eq_one_paper_rhs_ne :
    genRightVec 0 0 ≠
      (((rotX 0 * rotZ (Real.pi / 3) * rotX 0 * rotZ (-Real.pi / 2) :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        xyVec (2 * Real.pi / 3)) := by
  intro heq
  have h0 := congrFun heq 0
  have hcollapse : rotX 0 * rotZ (Real.pi / 3) * rotX 0 * rotZ (-Real.pi / 2) =
      rotZ (-Real.pi / 6) := by
    simp only [rotX_zero, one_mul, mul_one, ← rotZ_add]
    congr 1; ring
  rw [genRightVec_zero, Real.cos_zero, hcollapse] at h0
  simp only [xyVec_two_pi_div_three, rotZ_mulVec, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0
  have hc : Real.cos (-Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.cos_neg, Real.cos_pi_div_six]
  have hs : Real.sin (-Real.pi / 6) = -(1 / 2) := by
    rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]
  rw [hc, hs] at h0
  have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Inline typo disproof for line 557 of Section 4.6: swapping `R_x` and `R_z` in
`R_x(π / 3) R_z(ρ₂) R_x(-π / 3) c₃` at `ρ₂ = π / 2` does not equal `genUnrotatedVec (π / 2)`. -/
theorem general_unrotated_paper_swap_ne :
    genUnrotatedVec (Real.pi / 2) ≠
      (((rotX (Real.pi / 3) * rotZ (Real.pi / 2) * rotX (-Real.pi / 3) :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        xyVec (2 * Real.pi / 3)) := by
  intro heq
  have h0 := congrFun heq 0
  rw [genUnrotatedVec_eq] at h0
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, xyVec_two_pi_div_three,
    rotX_mulVec, rotZ_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_pi_div_two, Real.sin_pi_div_two, cos_neg_pi_div_three,
    sin_neg_pi_div_three] at h0
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Explicit inadmissible triple `(ρ₄, ρ₅, ρ₆) = (0, π / 2, -π / 2) ∈ (-π, π)³` in the 3-DOF
general system: the right-hand side of `eq:gen3` equals `3 / 2 > 1`, so no `(ρ₁, ρ₂, ρ₃)` can
extend `(0, π / 2, -π / 2)` to a rigid folded state of `g60Pattern`. -/
theorem not_inConfigSpace_general_zero_half_pi (ρ₁ ρ₂ ρ₃ : ℝ) :
    ¬ InConfigSpace g60Pattern ![ρ₁, ρ₂, ρ₃, 0, Real.pi / 2, -Real.pi / 2] := by
  intro h
  have hc := general_cos_rho2_eq h
  have hn1 : Real.cos (-Real.pi / 2) = 0 := by
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hn2 : Real.sin (-Real.pi / 2) = -1 := by
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  simp only [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    hn1, hn2] at hc
  linarith [Real.cos_le_one ρ₂]

/-! #### Almost-general `(112345)` bracelet specialization (`ρ₆ = ρ₅`) -/

/-- Specialization of Equation `eq:gen3` to the almost-general `(112345)` bracelet symmetry
`![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₅]` (`ρ₆ = ρ₅`). -/
theorem almostGeneral_cos_rho2_eq {ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₅]) :
    Real.cos ρ₂ =
      (1 / 4) * (1 + Real.cos ρ₅ - 2 * Real.sin ρ₄ * Real.sin ρ₅ -
        2 * Real.cos ρ₅ * Real.sin ρ₄ * Real.sin ρ₅ -
        2 * Real.sin ρ₅ ^ 2 +
        Real.cos ρ₅ * (1 + Real.cos ρ₅ - 4 * Real.sin ρ₄ * Real.sin ρ₅) +
        Real.cos ρ₄ * (1 - 3 * Real.cos ρ₅ + Real.cos ρ₅ * (1 + Real.cos ρ₅) -
          2 * Real.sin ρ₅ ^ 2)) := by
  have hc := general_cos_rho2_eq h
  rw [hc]; ring

/-- Specialization of Equation `eq:gen4` to the almost-general `(112345)` bracelet symmetry
`![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₅]` (`ρ₆ = ρ₅`). -/
theorem almostGeneral_rho1_eq {ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₅, ρ₅])
    (hu₁ : 0 < genLeftVec ρ₄ ρ₅ ρ₅ 1)
    (hbranch : ρ₁ + Real.arctan (2 * Real.tan (ρ₂ / 2)) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ρ₁ = Real.arctan (genLeftVec ρ₄ ρ₅ ρ₅ 2 / genLeftVec ρ₄ ρ₅ ρ₅ 1) -
      Real.arctan (2 * Real.tan (ρ₂ / 2)) :=
  general_rho1_eq h hu₁ hbranch

end Papers.arxiv_2108_12483
