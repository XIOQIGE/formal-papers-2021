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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic

/-!
# Generalized Trifold Rigid Folding Modes (`(121212)`)

Formalizes Section 4.1 (``) of `arXiv:2108.12483v2` under standard Lean
axioms:

1. **Generalized trifold crease pattern and multiplier**: `genTrifoldPattern β` with alternating
   sector angles `β` and `2π / 3 - β` (`0 < β < 2π / 3`), its specialization to `g60Pattern` at
   `β = π / 3`, and the multiplier `genTrifoldMult β` satisfying `genTrifoldMult (π / 3) = 2 + √3`
   and `1 < genTrifoldMult β`.
2. **Exact trace formula and factorization (`eq:gentri1`)**: the 120-degree symmetry step
   `genTrifoldStep β ρ₁ ρ₂`, its exact trace formula `trace_genTrifoldStep` (with a counterexample
   `genTrifold_trace_paper_minus_ne` refuting the minus-sign typo in line 226 of the source),
   its factorization `trace_genTrifoldStep_eq_factor_mul`, evaluation at `(0, 0)`, and the
   quarter-angle equivalence `genTrifold_second_factor_eq_zero_iff`.
3. **Theorem 4.1 (`thm:gentrifold`)**: global `SO(3)` closure sufficiency
   `belcastroHullProduct_genTrifold_eq_one_of_mode`, necessity along any continuous rigid folding
   through the unfolded state `genTrifold_mode_of_isRigidFolding`, and existence of non-stationary
   rigid foldings for both Mode 1 and Mode 2 (`exists_genTrifold_mode1_rigidFolding`,
   `exists_genTrifold_mode2_rigidFolding`).

## Main declarations

- `Papers.arxiv_2108_12483.genTrifoldPattern`, `genTrifoldPattern_pi_div_three`,
  `genTrifoldMult`, `genTrifoldMult_pi_div_three`, `genTrifoldMult_gt_one`, `genTrifoldMult_pos`.
- `Papers.arxiv_2108_12483.genTrifoldStep`, `belcastroHullProduct_genTrifoldPattern_eq_pow_three`,
  `trace_genTrifoldStep`, `genTrifold_trace_paper_minus_ne`, `genTrifoldRad`, `genTrifoldFactor`,
  `trace_genTrifoldStep_eq_factor_mul`, `genTrifoldFactor_eq_halfAngle`,
  `genTrifoldFactor_zero_zero`, `genTrifold_first_factor_zero_zero`,
  `genTrifold_second_factor_zero_zero`, `genTrifold_second_factor_eq_zero_iff`.
- `Papers.arxiv_2108_12483.belcastroHullProduct_genTrifold_eq_one_of_mode`,
  `genTrifold_mode_of_isRigidFolding`, `exists_genTrifold_mode1_rigidFolding`,
  `exists_genTrifold_mode2_rigidFolding`.

## Source correspondence

Section 4.1 of `FHR-degree-6-origami-2.tex` (`arXiv:2108.12483v2`):
- `` (a) (line 197): `genTrifoldPattern`, `genTrifoldPattern_pi_div_three`.
- `` and `` (lines 206--215): `genTrifoldMult`,
  `genTrifoldMult_pi_div_three`, `belcastroHullProduct_genTrifold_eq_one_of_mode`,
  `genTrifold_mode_of_isRigidFolding`, `exists_genTrifold_mode1_rigidFolding`,
  `exists_genTrifold_mode2_rigidFolding`.
- `` (lines 224--234): `genTrifoldStep`, `trace_genTrifoldStep`,
  `genTrifoldRad`, `genTrifoldFactor`, `trace_genTrifoldStep_eq_factor_mul`,
  `genTrifold_second_factor_eq_zero_iff`.

## Formalization Notes

Two minor sign/indexing typos occur in the intermediate proof of Theorem 4.1
(``) in `FHR-degree-6-origami-2.tex` (`arXiv:2108.12483v2`), while the
theorem statement (``) and the factored trace identity (lines 229--230) are
exact:
1. Line 226 writes `- cos(β - π / 6) sin β (cos ρ₁ - cos ρ₂)` instead of
   `- cos(β - π / 6) sin β (cos ρ₁ + cos ρ₂)` (refuted at `β = π / 3, ρ₁ = ρ₂ = 0` in
   `genTrifold_trace_paper_minus_ne`; repaired in `trace_genTrifoldStep`).
2. Line 233 states that at `ρ₁ = ρ₂ = 0` the second factor (`... - 1`) simplifies to `-2` and the
   first factor (`... + 1`) gives the configuration space. With the principal positive square root
   `√((cos β - 1)(S - 1)) > 0`, the bracket evaluates to `+1` at `(0, 0)`
   (`genTrifoldFactor_zero_zero`), so the first factor evaluates to `+2`
   (`genTrifold_first_factor_zero_zero`) and it is the second factor (`... - 1`) that vanishes at
   `(0, 0)` (`genTrifold_second_factor_zero_zero`) and yields ``
   (`genTrifold_second_factor_eq_zero_iff`).
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix

/-! ### 1. Generalized trifold crease pattern and folding multiplier -/

/-- The generalized trifold degree-6 crease pattern with alternating sector angles
`β` and `2π / 3 - β` (`0 < β < 2π / 3`). -/
noncomputable def genTrifoldPattern (β : ℝ) (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    CreasePattern 6 where
  sectorAngle := ![β, 2 * Real.pi / 3 - β, β, 2 * Real.pi / 3 - β, β, 2 * Real.pi / 3 - β]
  sectorAngle_pos i := by fin_cases i <;> simp <;> linarith
  sum_sectorAngle := by simp [Fin.sum_univ_six]; ring

/-- Sector angles of `genTrifoldPattern`. -/
@[simp]
theorem genTrifoldPattern_sectorAngle (β : ℝ) (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3)
    (i : Fin 6) :
    (genTrifoldPattern β hβ0 hβ).sectorAngle i =
      (![β, 2 * Real.pi / 3 - β, β, 2 * Real.pi / 3 - β, β, 2 * Real.pi / 3 - β] : Fin 6 → ℝ) i :=
  (rfl)

/-- Every sector angle of `genTrifoldPattern` is strictly less than `π`. -/
theorem genTrifoldPattern_sectorAngle_lt_pi (β : ℝ) (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3)
    (i : Fin 6) : (genTrifoldPattern β hβ0 hβ).sectorAngle i < Real.pi := by
  fin_cases i <;> simp <;> linarith [Real.pi_pos]

/-- At `β = π / 3`, `genTrifoldPattern` specializes to `g60Pattern`. -/
theorem genTrifoldPattern_pi_div_three :
    genTrifoldPattern (Real.pi / 3) (by positivity) (by linarith [Real.pi_pos]) = g60Pattern := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Quarter-angle folding multiplier
`cos β + √3 sin β + √(2 sin β (√3 cos β + sin β))` of Equation `eq:gentrifold`. -/
noncomputable def genTrifoldMult (β : ℝ) : ℝ :=
  Real.cos β + Real.sqrt 3 * Real.sin β +
    Real.sqrt (2 * Real.sin β * (Real.sqrt 3 * Real.cos β + Real.sin β))

/-- Definitional unfolding of `genTrifoldMult`. -/
theorem genTrifoldMult_def (β : ℝ) :
    genTrifoldMult β =
      Real.cos β + Real.sqrt 3 * Real.sin β +
        Real.sqrt (2 * Real.sin β * (Real.sqrt 3 * Real.cos β + Real.sin β)) := (rfl)

/-- At `β = π / 3`, `genTrifoldMult (π / 3) = 2 + √3`, recovering Equation `eq:trifold`. -/
theorem genTrifoldMult_pi_div_three : genTrifoldMult (Real.pi / 3) = 2 + Real.sqrt 3 := by
  rw [genTrifoldMult_def, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  have h1 : (1 : ℝ) / 2 + Real.sqrt 3 * (Real.sqrt 3 / 2) = 2 := by
    linear_combination (1 / 2 : ℝ) * hs3
  have h2 : 2 * (Real.sqrt 3 / 2) * (Real.sqrt 3 * (1 / 2) + Real.sqrt 3 / 2) = 3 := by
    linear_combination hs3
  rw [h1, h2]

private lemma cos_add_sqrt_three_sin_gt_one {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    1 < Real.cos β + Real.sqrt 3 * Real.sin β := by
  have hrew : Real.cos β + Real.sqrt 3 * Real.sin β = 2 * Real.cos (β - Real.pi / 3) := by
    rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  rw [hrew]
  have hhalf : (1 : ℝ) / 2 < Real.cos (β - Real.pi / 3) := by
    rcases le_or_gt 0 (β - Real.pi / 3) with hnn | hneg
    · rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨hnn, by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
    · rw [← Real.cos_neg (β - Real.pi / 3), ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith)
  linarith

private lemma genTrifold_radicand_eq (β : ℝ) :
    2 * Real.sin β * (Real.sqrt 3 * Real.cos β + Real.sin β) =
      (Real.cos β + Real.sqrt 3 * Real.sin β) ^ 2 - 1 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hcs : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
  linear_combination -(Real.sin β ^ 2) * hs3 - hcs

private lemma genTrifold_radicand_pos {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    0 < 2 * Real.sin β * (Real.sqrt 3 * Real.cos β + Real.sin β) := by
  rw [genTrifold_radicand_eq]
  have hA := cos_add_sqrt_three_sin_gt_one hβ0 hβ
  nlinarith

/-- For every `0 < β < 2π / 3`, `1 < genTrifoldMult β`. -/
theorem genTrifoldMult_gt_one {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    1 < genTrifoldMult β := by
  rw [genTrifoldMult_def]
  have hA := cos_add_sqrt_three_sin_gt_one hβ0 hβ
  have hr : 0 ≤ Real.sqrt (2 * Real.sin β * (Real.sqrt 3 * Real.cos β + Real.sin β)) :=
    Real.sqrt_nonneg _
  linarith

/-- For every `0 < β < 2π / 3`, `0 < genTrifoldMult β`. -/
theorem genTrifoldMult_pos {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    0 < genTrifoldMult β :=
  lt_trans zero_lt_one (genTrifoldMult_gt_one hβ0 hβ)

private lemma genTrifoldMult_sq_add_one {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    genTrifoldMult β ^ 2 + 1 =
      2 * (Real.cos β + Real.sqrt 3 * Real.sin β) * genTrifoldMult β := by
  rw [genTrifoldMult_def]
  have hpos := genTrifold_radicand_pos hβ0 hβ
  have hsq : Real.sqrt (2 * Real.sin β * (Real.sqrt 3 * Real.cos β + Real.sin β)) ^ 2 =
      (Real.cos β + Real.sqrt 3 * Real.sin β) ^ 2 - 1 := by
    rw [Real.sq_sqrt hpos.le, genTrifold_radicand_eq]
  linear_combination hsq

/-! ### 2. The 120-degree step matrix, exact trace formula, and factorization (`eq:gentri1`) -/

/-- One third of the generalized trifold Belcastro--Hull product:
`M = R_x(ρ₁) R_z(β) R_x(ρ₂) R_z(2π / 3 - β)`. -/
noncomputable def genTrifoldStep (β ρ₁ ρ₂ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotX ρ₁ * rotZ β * rotX ρ₂ * rotZ (2 * Real.pi / 3 - β)

/-- Definitional unfolding of `genTrifoldStep`. -/
theorem genTrifoldStep_def (β ρ₁ ρ₂ : ℝ) :
    genTrifoldStep β ρ₁ ρ₂ = rotX ρ₁ * rotZ β * rotX ρ₂ * rotZ (2 * Real.pi / 3 - β) := (rfl)

/-- By 120-degree rotational symmetry, the Belcastro--Hull product of `genTrifoldPattern`
equals `genTrifoldStep β ρ₁ ρ₂ ^ 3`. -/
theorem belcastroHullProduct_genTrifoldPattern_eq_pow_three {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < 2 * Real.pi / 3) (ρ₁ ρ₂ : ℝ) :
    belcastroHullProduct (genTrifoldPattern β hβ0 hβ) ![ρ₁, ρ₂, ρ₁, ρ₂, ρ₁, ρ₂] =
      genTrifoldStep β ρ₁ ρ₂ ^ 3 := by
  simp [belcastroHullProduct_def, genTrifoldStep_def, List.ofFn_succ, pow_three, mul_assoc]

private lemma cos_two_pi_div_three_sub (β : ℝ) :
    Real.cos (2 * Real.pi / 3 - β) = Real.sin (β - Real.pi / 6) := by
  rw [show 2 * Real.pi / 3 - β = Real.pi / 2 - (β - Real.pi / 6) by ring,
    Real.cos_pi_div_two_sub]

private lemma sin_two_pi_div_three_sub (β : ℝ) :
    Real.sin (2 * Real.pi / 3 - β) = Real.cos (β - Real.pi / 6) := by
  rw [show 2 * Real.pi / 3 - β = Real.pi / 2 - (β - Real.pi / 6) by ring,
    Real.sin_pi_div_two_sub]

/-- **Exact trace formula for `genTrifoldStep`** (corrected first line of Equation `eq:gentri1`):
`Tr(M) = cos β * S - C * sin β * (cos ρ₁ + cos ρ₂) + (1 + S * cos β) * cos ρ₁ * cos ρ₂ -
  (cos β + S) * sin ρ₁ * sin ρ₂` where `S = sin(β - π / 6)` and `C = cos(β - π / 6)`. -/
theorem trace_genTrifoldStep (β ρ₁ ρ₂ : ℝ) :
    Matrix.trace (genTrifoldStep β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) =
      Real.cos β * Real.sin (β - Real.pi / 6) -
        Real.cos (β - Real.pi / 6) * Real.sin β * (Real.cos ρ₁ + Real.cos ρ₂) +
        (1 + Real.sin (β - Real.pi / 6) * Real.cos β) * Real.cos ρ₁ * Real.cos ρ₂ -
        (Real.cos β + Real.sin (β - Real.pi / 6)) * Real.sin ρ₁ * Real.sin ρ₂ := by
  simp only [genTrifoldStep_def, Matrix.trace, Matrix.diag_apply, Submonoid.coe_mul,
    Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue, coe_rotX_apply, coe_rotZ_apply,
    cos_two_pi_div_three_sub, sin_two_pi_div_three_sub]
  ring

/-- **Erratum counterexample for line 226 of `eq:gentri1`**: replacing `cos ρ₁ + cos ρ₂` by
`cos ρ₁ - cos ρ₂` (as literally printed in `arXiv:2108.12483v2`) fails at the unfolded state
`β = π / 3, ρ₁ = 0, ρ₂ = 0`, where `Tr(M) = 0` while the literal RHS evaluates to `3 / 2`. -/
theorem genTrifold_trace_paper_minus_ne :
    let β : ℝ := Real.pi / 3
    let ρ₁ : ℝ := 0
    let ρ₂ : ℝ := 0
    Matrix.trace (genTrifoldStep β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) ≠
      Real.cos β * Real.sin (β - Real.pi / 6) -
        Real.cos (β - Real.pi / 6) * Real.sin β * (Real.cos ρ₁ - Real.cos ρ₂) +
        (1 + Real.sin (β - Real.pi / 6) * Real.cos β) * Real.cos ρ₁ * Real.cos ρ₂ -
        (Real.cos β + Real.sin (β - Real.pi / 6)) * Real.sin ρ₁ * Real.sin ρ₂ := by
  intro β ρ₁ ρ₂
  rw [trace_genTrifoldStep]
  have hsub : β - Real.pi / 6 = Real.pi / 6 := by dsimp [β]; ring
  rw [hsub]
  simp only [β, ρ₁, ρ₂, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_six,
    Real.sin_pi_div_six, Real.cos_zero, Real.sin_zero]
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  intro heq
  have hzero : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by
    linear_combination (1 / 4 : ℝ) * hs3
  linarith

/-- Auxiliary radical `√((cos β - 1) * (sin(β - π / 6) - 1))` appearing in Equation `eq:gentri1`. -/
noncomputable def genTrifoldRad (β : ℝ) : ℝ :=
  Real.sqrt ((Real.cos β - 1) * (Real.sin (β - Real.pi / 6) - 1))

/-- Definitional unfolding of `genTrifoldRad`. -/
theorem genTrifoldRad_def (β : ℝ) :
    genTrifoldRad β = Real.sqrt ((Real.cos β - 1) * (Real.sin (β - Real.pi / 6) - 1)) := (rfl)

private lemma cos_lt_one_of_mem {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    Real.cos β < 1 := by
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
    ⟨hβ0.le, by linarith [Real.pi_pos]⟩ hβ0

private lemma sin_sub_pi_div_six_lt_one {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    Real.sin (β - Real.pi / 6) < 1 := by
  rw [← cos_two_pi_div_three_sub, ← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_refl 0, by linarith [Real.pi_pos]⟩
    ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)

/-- For `0 < β < 2π / 3`, `genTrifoldRad β > 0`. -/
theorem genTrifoldRad_pos {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    0 < genTrifoldRad β := by
  rw [genTrifoldRad_def]
  have hc := cos_lt_one_of_mem hβ0 hβ
  have hs := sin_sub_pi_div_six_lt_one hβ0 hβ
  exact Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg (by linarith) (by linarith))

private lemma genTrifoldRad_sq {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    genTrifoldRad β ^ 2 = (Real.cos β - 1) * (Real.sin (β - Real.pi / 6) - 1) := by
  rw [genTrifoldRad_def]
  have hc := cos_lt_one_of_mem hβ0 hβ
  have hs := sin_sub_pi_div_six_lt_one hβ0 hβ
  exact Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

/-- Central bracket `C * sin β / rad * cos((ρ₁ + ρ₂) / 2) - rad * cos((ρ₁ - ρ₂) / 2)` appearing
in the factorization of Equation `eq:gentri1`. -/
noncomputable def genTrifoldFactor (β ρ₁ ρ₂ : ℝ) : ℝ :=
  Real.cos (β - Real.pi / 6) * Real.sin β / genTrifoldRad β * Real.cos ((ρ₁ + ρ₂) / 2) -
    genTrifoldRad β * Real.cos ((ρ₁ - ρ₂) / 2)

/-- Definitional unfolding of `genTrifoldFactor`. -/
theorem genTrifoldFactor_def (β ρ₁ ρ₂ : ℝ) :
    genTrifoldFactor β ρ₁ ρ₂ =
      Real.cos (β - Real.pi / 6) * Real.sin β / genTrifoldRad β * Real.cos ((ρ₁ + ρ₂) / 2) -
        genTrifoldRad β * Real.cos ((ρ₁ - ρ₂) / 2) := (rfl)

private lemma genTrifold_P_sq {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    (Real.cos (β - Real.pi / 6) * Real.sin β / genTrifoldRad β) ^ 2 =
      (1 + Real.cos β) * (1 + Real.sin (β - Real.pi / 6)) := by
  have hrad := (genTrifoldRad_pos hβ0 hβ).ne'
  have hrad2 := genTrifoldRad_sq hβ0 hβ
  have hcs1 : Real.cos β ^ 2 + Real.sin β ^ 2 = 1 := Real.cos_sq_add_sin_sq β
  have hcs2 : Real.cos (β - Real.pi / 6) ^ 2 + Real.sin (β - Real.pi / 6) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (β - Real.pi / 6)
  rw [div_pow, hrad2]
  have hden : (Real.cos β - 1) * (Real.sin (β - Real.pi / 6) - 1) ≠ 0 := by
    rw [← hrad2]; exact pow_ne_zero 2 hrad
  rw [div_eq_iff hden]
  have hsin2 : Real.sin β ^ 2 = 1 - Real.cos β ^ 2 := by linarith
  have hC2 : Real.cos (β - Real.pi / 6) ^ 2 = 1 - Real.sin (β - Real.pi / 6) ^ 2 := by linarith
  calc (Real.cos (β - Real.pi / 6) * Real.sin β) ^ 2
      = Real.cos (β - Real.pi / 6) ^ 2 * Real.sin β ^ 2 := by ring
    _ = (1 - Real.sin (β - Real.pi / 6) ^ 2) * (1 - Real.cos β ^ 2) := by rw [hC2, hsin2]
    _ = (1 + Real.cos β) * (1 + Real.sin (β - Real.pi / 6)) *
          ((Real.cos β - 1) * (Real.sin (β - Real.pi / 6) - 1)) := by ring

/-- **Exact factorization of Equation `eq:gentri1`** (lines 229--230): for all `0 < β < 2π / 3`
and all `ρ₁, ρ₂ : ℝ`,
`Tr(M) = (genTrifoldFactor β ρ₁ ρ₂ + 1) * (genTrifoldFactor β ρ₁ ρ₂ - 1)`. -/
theorem trace_genTrifoldStep_eq_factor_mul {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3)
    (ρ₁ ρ₂ : ℝ) :
    Matrix.trace (genTrifoldStep β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) =
      (genTrifoldFactor β ρ₁ ρ₂ + 1) * (genTrifoldFactor β ρ₁ ρ₂ - 1) := by
  rw [trace_genTrifoldStep, genTrifoldFactor_def]
  set S := Real.sin (β - Real.pi / 6)
  set C := Real.cos (β - Real.pi / 6)
  set P := C * Real.sin β / genTrifoldRad β
  set Q := genTrifoldRad β
  have hQne : Q ≠ 0 := (genTrifoldRad_pos hβ0 hβ).ne'
  have hP2 : P ^ 2 = (1 + Real.cos β) * (1 + S) := genTrifold_P_sq hβ0 hβ
  have hQ2 : Q ^ 2 = (Real.cos β - 1) * (S - 1) := genTrifoldRad_sq hβ0 hβ
  have hPQ : P * Q = C * Real.sin β := div_mul_cancel₀ _ hQne
  have hcos_p : Real.cos ((ρ₁ + ρ₂) / 2) ^ 2 = (1 + Real.cos (ρ₁ + ρ₂)) / 2 := by
    have h := Real.cos_two_mul ((ρ₁ + ρ₂) / 2)
    rw [show 2 * ((ρ₁ + ρ₂) / 2) = ρ₁ + ρ₂ by ring] at h
    linarith
  have hcos_m : Real.cos ((ρ₁ - ρ₂) / 2) ^ 2 = (1 + Real.cos (ρ₁ - ρ₂)) / 2 := by
    have h := Real.cos_two_mul ((ρ₁ - ρ₂) / 2)
    rw [show 2 * ((ρ₁ - ρ₂) / 2) = ρ₁ - ρ₂ by ring] at h
    linarith
  have hcos_pm : 2 * Real.cos ((ρ₁ + ρ₂) / 2) * Real.cos ((ρ₁ - ρ₂) / 2) =
      Real.cos ρ₁ + Real.cos ρ₂ := by
    have h1 : Real.cos ((ρ₁ + ρ₂) / 2) =
        Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) - Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) := by
      rw [show (ρ₁ + ρ₂) / 2 = ρ₁ / 2 + ρ₂ / 2 by ring, Real.cos_add]
    have h2 : Real.cos ((ρ₁ - ρ₂) / 2) =
        Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) + Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) := by
      rw [show (ρ₁ - ρ₂) / 2 = ρ₁ / 2 - ρ₂ / 2 by ring, Real.cos_sub]
    have hc1 : Real.cos ρ₁ = 2 * Real.cos (ρ₁ / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul (ρ₁ / 2)
    have hc2 : Real.cos ρ₂ = 2 * Real.cos (ρ₂ / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul (ρ₂ / 2)
    have hcs1 : Real.cos (ρ₁ / 2) ^ 2 + Real.sin (ρ₁ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hcs2 : Real.cos (ρ₂ / 2) ^ 2 + Real.sin (ρ₂ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hs1 : Real.sin (ρ₁ / 2) ^ 2 = 1 - Real.cos (ρ₁ / 2) ^ 2 := by linarith
    have hs2 : Real.sin (ρ₂ / 2) ^ 2 = 1 - Real.cos (ρ₂ / 2) ^ 2 := by linarith
    calc 2 * Real.cos ((ρ₁ + ρ₂) / 2) * Real.cos ((ρ₁ - ρ₂) / 2)
        = 2 * (Real.cos (ρ₁ / 2) ^ 2 * Real.cos (ρ₂ / 2) ^ 2 -
            Real.sin (ρ₁ / 2) ^ 2 * Real.sin (ρ₂ / 2) ^ 2) := by rw [h1, h2]; ring
      _ = Real.cos ρ₁ + Real.cos ρ₂ := by rw [hs1, hs2, hc1, hc2]; ring
  have hexp : (P * Real.cos ((ρ₁ + ρ₂) / 2) - Q * Real.cos ((ρ₁ - ρ₂) / 2) + 1) *
        (P * Real.cos ((ρ₁ + ρ₂) / 2) - Q * Real.cos ((ρ₁ - ρ₂) / 2) - 1) =
      P ^ 2 * Real.cos ((ρ₁ + ρ₂) / 2) ^ 2 -
        (P * Q) * (2 * Real.cos ((ρ₁ + ρ₂) / 2) * Real.cos ((ρ₁ - ρ₂) / 2)) +
        Q ^ 2 * Real.cos ((ρ₁ - ρ₂) / 2) ^ 2 - 1 := by ring
  rw [hexp, hP2, hQ2, hPQ, hcos_p, hcos_m, hcos_pm, Real.cos_add, Real.cos_sub]
  ring

private lemma genTrifold_P_sub_Q {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    Real.cos (β - Real.pi / 6) * Real.sin β / genTrifoldRad β - genTrifoldRad β = 1 := by
  set S := Real.sin (β - Real.pi / 6)
  set C := Real.cos (β - Real.pi / 6)
  set P := C * Real.sin β / genTrifoldRad β
  set Q := genTrifoldRad β
  have hQpos : 0 < Q := genTrifoldRad_pos hβ0 hβ
  have hPpos : 0 < P := by
    refine div_pos (mul_pos ?_ ?_) hQpos
    · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · exact Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
  have hP2 : P ^ 2 = (1 + Real.cos β) * (1 + S) := genTrifold_P_sq hβ0 hβ
  have hQ2 : Q ^ 2 = (Real.cos β - 1) * (S - 1) := genTrifoldRad_sq hβ0 hβ
  have hPQ : P * Q = C * Real.sin β := div_mul_cancel₀ _ hQpos.ne'
  have hdiff_sin : S * Real.cos β - C * Real.sin β = -(1 / 2) := by
    have h := Real.sin_sub (β - Real.pi / 6) β
    rw [show β - Real.pi / 6 - β = -(Real.pi / 6) by ring, Real.sin_neg,
      Real.sin_pi_div_six] at h
    exact h.symm
  have hsq : (P - Q) ^ 2 = 1 := by
    calc (P - Q) ^ 2 = P ^ 2 - 2 * (P * Q) + Q ^ 2 := by ring
      _ = (1 + Real.cos β) * (1 + S) - 2 * (C * Real.sin β) + (Real.cos β - 1) * (S - 1) := by
            rw [hP2, hQ2, hPQ]
      _ = 2 + 2 * (S * Real.cos β - C * Real.sin β) := by ring
      _ = 1 := by rw [hdiff_sin]; ring
  have hP2_sub_Q2 : P ^ 2 - Q ^ 2 = Real.cos β + Real.sqrt 3 * Real.sin β := by
    have hS_exp : S = Real.sin β * (Real.sqrt 3 / 2) - Real.cos β * (1 / 2) := by
      dsimp [S]; rw [Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
    rw [hP2, hQ2, hS_exp]; ring
  have hPgtQ : Q < P := by
    have hA := cos_add_sqrt_three_sin_gt_one hβ0 hβ
    nlinarith
  nlinarith

private lemma genTrifold_P_add_Q {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    Real.cos (β - Real.pi / 6) * Real.sin β / genTrifoldRad β + genTrifoldRad β =
      Real.cos β + Real.sqrt 3 * Real.sin β := by
  set S := Real.sin (β - Real.pi / 6)
  set C := Real.cos (β - Real.pi / 6)
  set P := C * Real.sin β / genTrifoldRad β
  set Q := genTrifoldRad β
  have hP2 : P ^ 2 = (1 + Real.cos β) * (1 + S) := genTrifold_P_sq hβ0 hβ
  have hQ2 : Q ^ 2 = (Real.cos β - 1) * (S - 1) := genTrifoldRad_sq hβ0 hβ
  have hsub : P - Q = 1 := genTrifold_P_sub_Q hβ0 hβ
  have hS_exp : S = Real.sin β * (Real.sqrt 3 / 2) - Real.cos β * (1 / 2) := by
    dsimp [S]; rw [Real.sin_sub, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hdiff2 : (P - Q) * (P + Q) = Real.cos β + Real.sqrt 3 * Real.sin β := by
    calc (P - Q) * (P + Q) = P ^ 2 - Q ^ 2 := by ring
      _ = (1 + Real.cos β) * (1 + S) - (Real.cos β - 1) * (S - 1) := by rw [hP2, hQ2]
      _ = Real.cos β + Real.sqrt 3 * Real.sin β := by rw [hS_exp]; ring
  rwa [hsub, one_mul] at hdiff2

/-- Simplified half-angle form of `genTrifoldFactor`:
`genTrifoldFactor β ρ₁ ρ₂ = cos(ρ₁ / 2) cos(ρ₂ / 2) - (cos β + √3 sin β) sin(ρ₁ / 2) sin(ρ₂ / 2)`.
-/
theorem genTrifoldFactor_eq_halfAngle {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3)
    (ρ₁ ρ₂ : ℝ) :
    genTrifoldFactor β ρ₁ ρ₂ =
      Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) -
        (Real.cos β + Real.sqrt 3 * Real.sin β) * Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) := by
  rw [genTrifoldFactor_def]
  have h1 : Real.cos ((ρ₁ + ρ₂) / 2) =
      Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) - Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) := by
    rw [show (ρ₁ + ρ₂) / 2 = ρ₁ / 2 + ρ₂ / 2 by ring, Real.cos_add]
  have h2 : Real.cos ((ρ₁ - ρ₂) / 2) =
      Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) + Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) := by
    rw [show (ρ₁ - ρ₂) / 2 = ρ₁ / 2 - ρ₂ / 2 by ring, Real.cos_sub]
  rw [h1, h2]
  have hsub := genTrifold_P_sub_Q hβ0 hβ
  have hadd := genTrifold_P_add_Q hβ0 hβ
  set P := Real.cos (β - Real.pi / 6) * Real.sin β / genTrifoldRad β
  set Q := genTrifoldRad β
  calc P * (Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) - Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2)) -
        Q * (Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) + Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2))
      = (P - Q) * (Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2)) -
          (P + Q) * (Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2)) := by ring
    _ = Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) -
          (Real.cos β + Real.sqrt 3 * Real.sin β) * Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) := by
        rw [hsub, hadd]; ring

/-- At the unfolded state `ρ₁ = ρ₂ = 0`, `genTrifoldFactor β 0 0 = 1`. -/
@[simp]
theorem genTrifoldFactor_zero_zero {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    genTrifoldFactor β 0 0 = 1 := by
  rw [genTrifoldFactor_eq_halfAngle hβ0 hβ]
  simp

/-- At `ρ₁ = ρ₂ = 0`, the first factor `genTrifoldFactor β 0 0 + 1` of `eq:gentri1` equals `2`
(nonzero, so it does not pass through the unfolded state). -/
theorem genTrifold_first_factor_zero_zero {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    genTrifoldFactor β 0 0 + 1 = 2 := by
  rw [genTrifoldFactor_zero_zero hβ0 hβ]; norm_num

/-- At `ρ₁ = ρ₂ = 0`, the second factor `genTrifoldFactor β 0 0 - 1` of `eq:gentri1` vanishes. -/
theorem genTrifold_second_factor_zero_zero {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    genTrifoldFactor β 0 0 - 1 = 0 := by
  rw [genTrifoldFactor_zero_zero hβ0 hβ]; norm_num

/-- **Quarter-angle equivalence for Equation `eq:gentrifold`**: when `0 < β < 2π / 3` and
`cos(ρ₁ / 4) ≠ 0`, `cos(ρ₂ / 4) ≠ 0`, the vanishing of the second factor
`genTrifoldFactor β ρ₁ ρ₂ - 1 = 0` is equivalent to Mode 1 or Mode 2 of `eq:gentrifold`. -/
theorem genTrifold_second_factor_eq_zero_iff {β ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β)
    (hβ : β < 2 * Real.pi / 3) (hc1 : Real.cos (ρ₁ / 4) ≠ 0) (hc2 : Real.cos (ρ₂ / 4) ≠ 0) :
    genTrifoldFactor β ρ₁ ρ₂ - 1 = 0 ↔
      Real.tan (ρ₁ / 4) = -genTrifoldMult β * Real.tan (ρ₂ / 4) ∨
        Real.tan (ρ₂ / 4) = -genTrifoldMult β * Real.tan (ρ₁ / 4) := by
  rw [genTrifoldFactor_eq_halfAngle hβ0 hβ]
  let u₁ := Real.tan (ρ₁ / 4)
  let u₂ := Real.tan (ρ₂ / 4)
  have hc1' : Real.cos ((ρ₁ / 2) / 2) ≠ 0 := by
    rwa [show (ρ₁ / 2) / 2 = ρ₁ / 4 by ring]
  have hc2' : Real.cos ((ρ₂ / 2) / 2) ≠ 0 := by
    rwa [show (ρ₂ / 2) / 2 = ρ₂ / 4 by ring]
  have hcos1 : Real.cos (ρ₁ / 2) = (1 - u₁ ^ 2) / (1 + u₁ ^ 2) := by
    simpa [u₁, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using cos_eq_weierstrass hc1'
  have hsin1 : Real.sin (ρ₁ / 2) = 2 * u₁ / (1 + u₁ ^ 2) := by
    simpa [u₁, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using sin_eq_weierstrass hc1'
  have hcos2 : Real.cos (ρ₂ / 2) = (1 - u₂ ^ 2) / (1 + u₂ ^ 2) := by
    simpa [u₂, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using cos_eq_weierstrass hc2'
  have hsin2 : Real.sin (ρ₂ / 2) = 2 * u₂ / (1 + u₂ ^ 2) := by
    simpa [u₂, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using sin_eq_weierstrass hc2'
  have hd1 : 1 + u₁ ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + u₂ ^ 2 ≠ 0 := by positivity
  set A := Real.cos β + Real.sqrt 3 * Real.sin β
  set k := genTrifoldMult β
  have hw_sub :
      Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) - A * Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) - 1 =
        -(2 : ℝ) * (u₁ ^ 2 + 2 * A * u₁ * u₂ + u₂ ^ 2) / ((1 + u₁ ^ 2) * (1 + u₂ ^ 2)) := by
    rw [hcos1, hsin1, hcos2, hsin2]; field_simp [hd1, hd2]; ring
  have hk_ne : k ≠ 0 := (genTrifoldMult_pos hβ0 hβ).ne'
  have hk_rel : k ^ 2 + 1 = 2 * A * k := genTrifoldMult_sq_add_one hβ0 hβ
  have hfac : k * (u₁ ^ 2 + 2 * A * u₁ * u₂ + u₂ ^ 2) = (u₁ + k * u₂) * (u₂ + k * u₁) := by
    linear_combination -u₁ * u₂ * hk_rel
  have hden_ne : (1 + u₁ ^ 2) * (1 + u₂ ^ 2) ≠ 0 := mul_ne_zero hd1 hd2
  calc Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) - A * Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) - 1 = 0
      ↔ u₁ ^ 2 + 2 * A * u₁ * u₂ + u₂ ^ 2 = 0 := by
        rw [hw_sub, div_eq_zero_iff, or_iff_left hden_ne, mul_eq_zero]; simp
    _ ↔ k * (u₁ ^ 2 + 2 * A * u₁ * u₂ + u₂ ^ 2) = 0 := (mul_eq_zero_iff_left hk_ne).symm
    _ ↔ (u₁ + k * u₂) * (u₂ + k * u₁) = 0 := by rw [hfac]
    _ ↔ u₁ = -k * u₂ ∨ u₂ = -k * u₁ := by
        rw [mul_eq_zero]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h2 ↦ Or.inr (by linarith)),
          fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h2 ↦ Or.inr (by linarith))⟩

/-! ### 3. Theorem 4.1 (`thm:gentrifold`): sufficiency, necessity, and existence -/

private lemma genTrifoldStep_ne_one {β ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi) :
    genTrifoldStep β ρ₁ ρ₂ ≠ 1 := by
  intro h1
  have h00 : (genTrifoldStep β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 := by rw [h1]; rfl
  simp only [genTrifoldStep_def, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
    Fin.isValue, coe_rotX_apply, coe_rotZ_apply] at h00
  have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
  have hsg : 0 < Real.sin (2 * Real.pi / 3 - β) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hc_half : 0 < Real.cos (ρ₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₂.1], by linarith [hρ₂.2]⟩
  have hc_gt : -1 < Real.cos ρ₂ := by
    conv_rhs => rw [show ρ₂ = 2 * (ρ₂ / 2) by ring, Real.cos_two_mul]
    linarith [sq_pos_of_pos hc_half]
  have hprod_pos : 0 < Real.sin β * Real.sin (2 * Real.pi / 3 - β) := mul_pos hsb hsg
  have hsub : Real.cos β * Real.cos (2 * Real.pi / 3 - β) +
      Real.sin β * Real.sin (2 * Real.pi / 3 - β) = Real.cos (β - (2 * Real.pi / 3 - β)) :=
    (Real.cos_sub β (2 * Real.pi / 3 - β)).symm
  have hle : Real.cos (β - (2 * Real.pi / 3 - β)) ≤ 1 := Real.cos_le_one _
  have h00' : Real.cos β * Real.cos (2 * Real.pi / 3 - β) -
      Real.sin β * Real.sin (2 * Real.pi / 3 - β) * Real.cos ρ₂ = 1 := by linarith
  nlinarith

/-- Global `SO(3)` closure sufficiency for the generalized trifold `(121212)`: for any
`0 < β < 2π / 3` and `ρ₁, ρ₂ ∈ (-π, π)` satisfying Mode 1 or Mode 2 of the modified Weierstrass
relation `tan(ρ₁ / 4) = -genTrifoldMult β * tan(ρ₂ / 4)` (or with `ρ₁, ρ₂` swapped), the symmetric
angle tuple `![ρ₁, ρ₂, ρ₁, ρ₂, ρ₁, ρ₂]` satisfies Belcastro--Hull closure `F(ρ) = I₃`. -/
theorem belcastroHullProduct_genTrifold_eq_one_of_mode {β ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β)
    (hβ : β < 2 * Real.pi / 3) (hρ₁ : ρ₁ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hmode : Real.tan (ρ₁ / 4) = -genTrifoldMult β * Real.tan (ρ₂ / 4) ∨
      Real.tan (ρ₂ / 4) = -genTrifoldMult β * Real.tan (ρ₁ / 4)) :
    belcastroHullProduct (genTrifoldPattern β hβ0 hβ) ![ρ₁, ρ₂, ρ₁, ρ₂, ρ₁, ρ₂] = 1 := by
  have hc1 : Real.cos (ρ₁ / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₁.1, Real.pi_pos],
      by linarith [hρ₁.2, Real.pi_pos]⟩).ne'
  have hc2 : Real.cos (ρ₂ / 4) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₂.1, Real.pi_pos],
      by linarith [hρ₂.2, Real.pi_pos]⟩).ne'
  rw [belcastroHullProduct_genTrifoldPattern_eq_pow_three hβ0 hβ, so3_pow_three_eq_one_iff]
  refine Or.inr ?_
  rw [trace_genTrifoldStep_eq_factor_mul hβ0 hβ,
    (genTrifold_second_factor_eq_zero_iff hβ0 hβ hc1 hc2).mpr hmode, mul_zero]

/-- Global necessity for the generalized trifold `(121212)`: along any continuous rigid folding `γ`
of `genTrifoldPattern β` passing through the unfolded state with `(121212)` symmetry, every
parameter `t` satisfies Mode 1 or Mode 2 of the modified Weierstrass relation. -/
theorem genTrifold_mode_of_isRigidFolding {β a b : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3)
    {γ : Set.Icc a b → Fin 6 → ℝ} (hγ : IsRigidFolding (genTrifoldPattern β hβ0 hβ) a b γ)
    (h0 : ∃ t₀ : Set.Icc a b, γ t₀ = 0)
    (hsym : ∀ t : Set.Icc a b, γ t = ![γ t 0, γ t 1, γ t 0, γ t 1, γ t 0, γ t 1])
    (t : Set.Icc a b) :
    Real.tan (γ t 0 / 4) = -genTrifoldMult β * Real.tan (γ t 1 / 4) ∨
      Real.tan (γ t 1 / 4) = -genTrifoldMult β * Real.tan (γ t 0 / 4) := by
  obtain ⟨hab, hcont, hcfg⟩ :=
    (isRigidFolding_iff_forall_inConfigSpace (genTrifoldPattern β hβ0 hβ) a b γ).mp hγ
  obtain ⟨t₀, ht₀⟩ := h0
  have hIoo : ∀ s : Set.Icc a b, ∀ i : Fin 6, γ s i ∈ Set.Ioo (-Real.pi) Real.pi :=
    fun s ↦ (hcfg s).mem_Ioo_pi (by decide)
  have hw_sq : ∀ s : Set.Icc a b,
      (genTrifoldFactor β (γ s 0) (γ s 1) + 1) *
        (genTrifoldFactor β (γ s 0) (γ s 1) - 1) = 0 := fun s ↦ by
    have hcl := (hcfg s).belcastroHullProduct_eq_one
    rw [hsym s, belcastroHullProduct_genTrifoldPattern_eq_pow_three hβ0 hβ] at hcl
    exact (eq_one_or_trace_eq_zero_of_pow_three_eq_one hcl).elim
      (fun h1 ↦ absurd h1 (genTrifoldStep_ne_one hβ0 hβ (hIoo s 1)))
      (fun htr ↦ by rwa [trace_genTrifoldStep_eq_factor_mul hβ0 hβ] at htr)
  let clamp : ℝ → Set.Icc a b :=
    fun x ↦ ⟨max a (min b x), le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_eq : ∀ s : Set.Icc a b, clamp s.1 = s := fun s ↦ by
    ext; dsimp [clamp]; rw [min_eq_right s.2.2, max_eq_right s.2.1]
  let W : ℝ → ℝ := fun x ↦ genTrifoldFactor β (γ (clamp x) 0) (γ (clamp x) 1)
  have hW_cont : Continuous W := by
    have hg0 : Continuous (fun x : ℝ ↦ γ (clamp x) 0) :=
      (continuous_apply 0).comp (hcont.comp hclamp_cont)
    have hg1 : Continuous (fun x : ℝ ↦ γ (clamp x) 1) :=
      (continuous_apply 1).comp (hcont.comp hclamp_cont)
    have hW_eq : W = fun x ↦
        Real.cos (γ (clamp x) 0 / 2) * Real.cos (γ (clamp x) 1 / 2) -
          (Real.cos β + Real.sqrt 3 * Real.sin β) *
            Real.sin (γ (clamp x) 0 / 2) * Real.sin (γ (clamp x) 1 / 2) := by
      funext x; exact genTrifoldFactor_eq_halfAngle hβ0 hβ _ _
    rw [hW_eq]
    exact ((Real.continuous_cos.comp (hg0.div_const 2)).mul
      (Real.continuous_cos.comp (hg1.div_const 2))).sub
      ((continuous_const.mul (Real.continuous_sin.comp (hg0.div_const 2))).mul
        (Real.continuous_sin.comp (hg1.div_const 2)))
  have hW_t₀ : W t₀.1 = 1 := by
    dsimp [W]; rw [hclamp_eq t₀, ht₀]; exact genTrifoldFactor_zero_zero hβ0 hβ
  have hw_sub_zero : genTrifoldFactor β (γ t 0) (γ t 1) - 1 = 0 := by
    rcases mul_eq_zero.mp (hw_sq t) with hneg | hpos
    · exfalso
      have hW_t : W t.1 = -1 := by dsimp [W]; rw [hclamp_eq t]; linarith
      have hivt := isPreconnected_Icc.intermediate_value t.2 t₀.2 hW_cont.continuousOn
      rw [hW_t, hW_t₀] at hivt
      obtain ⟨c, _, hc_zero⟩ := hivt ⟨by norm_num, (by norm_num : (0 : ℝ) ≤ 1)⟩
      have hsq_c : (W c + 1) * (W c - 1) = 0 := hw_sq (clamp c)
      rw [hc_zero] at hsq_c; norm_num at hsq_c
    · exact hpos
  exact (genTrifold_second_factor_eq_zero_iff hβ0 hβ
    ((hcfg t).cos_quarter_ne_zero (by decide) 0)
    ((hcfg t).cos_quarter_ne_zero (by decide) 1)).mp hw_sub_zero

private lemma four_mul_arctan_mem_Ioo_pi' {x : ℝ} (hx : |x| < 1) :
    4 * Real.arctan x ∈ Set.Ioo (-Real.pi) Real.pi := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hx
  have ha : Real.arctan x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  have hp : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hnp : -(Real.pi / 4) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hlt1 : -(Real.pi / 4) < Real.arctan x := by
    refine (Real.strictMonoOn_tan.lt_iff_lt hnp ha).mp ?_
    have hp1 : -(Real.pi / 4) = Real.arctan (-1) := by rw [Real.arctan_neg, Real.arctan_one]
    rwa [hp1, Real.tan_arctan, Real.tan_arctan]
  have hlt2 : Real.arctan x < Real.pi / 4 := by
    refine (Real.strictMonoOn_tan.lt_iff_lt ha hp).mp ?_
    rwa [← Real.arctan_one, Real.tan_arctan, Real.tan_arctan]
  exact ⟨by linarith, by linarith⟩

private lemma arctan_eq_zero_imp' {x : ℝ} (h : Real.arctan x = 0) : x = 0 := by
  have ht := congrArg Real.tan h
  simpa [Real.tan_arctan, Real.tan_zero] using ht

/-- Generalized trifold Mode 1 existence: for every `0 < β < 2π / 3`, there exists a
non-stationary genuine `IsRigidFolding` through the unfolded state realizing Mode 1 of the
modified Weierstrass relation `tan(ρ₁ / 4) = -genTrifoldMult β * tan(ρ₂ / 4)`. -/
theorem exists_genTrifold_mode1_rigidFolding {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 6 → ℝ,
      IsRigidFolding (genTrifoldPattern β hβ0 hβ) (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε,
        γ t = ![γ t 0, γ t 1, γ t 0, γ t 1, γ t 0, γ t 1] ∧
          Real.tan (γ t 0 / 4) = -genTrifoldMult β * Real.tan (γ t 1 / 4)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t ≠ 0) := by
  let k := genTrifoldMult β
  have hk_pos : 0 < k := genTrifoldMult_pos hβ0 hβ
  let r : ℝ := min (1 / 2) (1 / (2 * k))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let r0 : ℝ → ℝ := fun s ↦ 4 * Real.arctan (-k * s)
  let r1 : ℝ → ℝ := fun s ↦ 4 * Real.arctan s
  let raw : ℝ → Fin 6 → ℝ := fun s ↦ ![r0 s, r1 s, r0 s, r1 s, r0 s, r1 s]
  have hr0 : Continuous r0 :=
    continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  have hr1 : Continuous r1 := continuous_const.mul Real.continuous_arctan
  have hcont : Continuous raw :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp [raw] <;> first | exact hr0 | exact hr1
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw, r0, r1]
  have htan : ∀ s : ℝ, Real.tan (r0 s / 4) = -k * Real.tan (r1 s / 4) := fun s ↦ by
    dsimp [r0, r1]
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.tan_arctan, Real.tan_arctan]
  have hcl : ∀ s : ℝ, |s| ≤ r →
      belcastroHullProduct (genTrifoldPattern β hβ0 hβ) (raw s) = 1 := fun s hs ↦ by
    have hs1 : |s| < 1 := lt_of_le_of_lt hs (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hks : |-k * s| < 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hk_pos]
      have hle : k * |s| ≤ k * (1 / (2 * k)) :=
        mul_le_mul_of_nonneg_left (le_trans hs (min_le_right _ _)) hk_pos.le
      have hval : k * (1 / (2 * k)) = 1 / 2 := by field_simp [hk_pos.ne']
      linarith
    exact belcastroHullProduct_genTrifold_eq_one_of_mode hβ0 hβ
      (four_mul_arctan_mem_Ioo_pi' hks) (four_mul_arctan_mem_Ioo_pi' hs1) (Or.inl (htan s))
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    (genTrifoldPattern β hβ0 hβ) (genTrifoldPattern_sectorAngle_lt_pi β hβ0 hβ) hcont h0 hr hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ ⟨rfl, htan t.1⟩, fun t ht hγ0 ↦ ?_⟩
  have h1 : raw t.1 1 = 0 := congrFun hγ0 1
  dsimp [raw, r1] at h1
  exact ht (arctan_eq_zero_imp' (by linarith))

/-- Generalized trifold Mode 2 existence: for every `0 < β < 2π / 3`, there exists a
non-stationary genuine `IsRigidFolding` through the unfolded state realizing Mode 2 of the
modified Weierstrass relation `tan(ρ₂ / 4) = -genTrifoldMult β * tan(ρ₁ / 4)`. -/
theorem exists_genTrifold_mode2_rigidFolding {β : ℝ} (hβ0 : 0 < β) (hβ : β < 2 * Real.pi / 3) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 6 → ℝ,
      IsRigidFolding (genTrifoldPattern β hβ0 hβ) (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε,
        γ t = ![γ t 0, γ t 1, γ t 0, γ t 1, γ t 0, γ t 1] ∧
          Real.tan (γ t 1 / 4) = -genTrifoldMult β * Real.tan (γ t 0 / 4)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t ≠ 0) := by
  let k := genTrifoldMult β
  have hk_pos : 0 < k := genTrifoldMult_pos hβ0 hβ
  let r : ℝ := min (1 / 2) (1 / (2 * k))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  let r0 : ℝ → ℝ := fun s ↦ 4 * Real.arctan s
  let r1 : ℝ → ℝ := fun s ↦ 4 * Real.arctan (-k * s)
  let raw : ℝ → Fin 6 → ℝ := fun s ↦ ![r0 s, r1 s, r0 s, r1 s, r0 s, r1 s]
  have hr0 : Continuous r0 := continuous_const.mul Real.continuous_arctan
  have hr1 : Continuous r1 :=
    continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  have hcont : Continuous raw :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp [raw] <;> first | exact hr0 | exact hr1
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw, r0, r1]
  have htan : ∀ s : ℝ, Real.tan (r1 s / 4) = -k * Real.tan (r0 s / 4) := fun s ↦ by
    dsimp [r0, r1]
    rw [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0),
      mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.tan_arctan, Real.tan_arctan]
  have hcl : ∀ s : ℝ, |s| ≤ r →
      belcastroHullProduct (genTrifoldPattern β hβ0 hβ) (raw s) = 1 := fun s hs ↦ by
    have hs1 : |s| < 1 := lt_of_le_of_lt hs (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
    have hks : |-k * s| < 1 := by
      rw [abs_mul, abs_neg, abs_of_pos hk_pos]
      have hle : k * |s| ≤ k * (1 / (2 * k)) :=
        mul_le_mul_of_nonneg_left (le_trans hs (min_le_right _ _)) hk_pos.le
      have hval : k * (1 / (2 * k)) = 1 / 2 := by field_simp [hk_pos.ne']
      linarith
    exact belcastroHullProduct_genTrifold_eq_one_of_mode hβ0 hβ
      (four_mul_arctan_mem_Ioo_pi' hs1) (four_mul_arctan_mem_Ioo_pi' hks) (Or.inr (htan s))
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    (genTrifoldPattern β hβ0 hβ) (genTrifoldPattern_sectorAngle_lt_pi β hβ0 hβ) hcont h0 hr hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ ⟨rfl, htan t.1⟩, fun t ht hγ0 ↦ ?_⟩
  have h0' : raw t.1 0 = 0 := congrFun hγ0 0
  dsimp [raw, r0] at h0'
  exact ht (arctan_eq_zero_imp' (by linarith))

end Papers.arxiv_2108_12483
