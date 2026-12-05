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

public import Papers.arxiv_2108_12483.Realizability

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Igloo Crease Pattern `I_{α,β}` and Its 2-DOF Configuration Space

Formalizes the generalized igloo crease pattern `I_{α,β}` with reflection-symmetric folding
angles `(ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂)` and its 2-DOF configuration space equations
(`arXiv:2108.12483v2`, Section 4.4, Theorem `thm:iglooconfig`, under standard Lean axioms):

1. **Generalized igloo crease pattern `I_{α,β}`**: `genIglooPattern α β` with sector angles
   `![α, β, π - α - β, π - α - β, β, α]` (`0 < α`, `0 < β`, `α + β < π`).
2. **Reflection-plane half-product (`eq:iglooprod1`, `eq:iglooprod2`, `eq:iglooconfig1`)**:
   `iglooHalfImage`, `iglooNum1`, `iglooDen1`, exact `z`-coordinate factorization
   `iglooHalfImage_two`, singularity-free equivalence `iglooHalfImage_two_eq_zero_iff`, tangent
   equation `igloo_tan_rho1_div_two_eq`, and erratum counterexample `igloo_eq_iglooprod2_paper_ne`
   for the dropped `sin(α + β)` factor in literal `eq:iglooprod2`.
3. **Flipped equation for `ρ₄` (repaired `eq:iglooconfig2`)**: `iglooNum4`, `iglooDen4`, exact
   flip-symmetry identities `iglooNum4_eq_neg_iglooNum1_flip` and
   `iglooDen4_eq_neg_iglooDen1_flip`, tangent equation `igloo_tan_rho4_div_two_eq`, and erratum
   counterexample `igloo_eq_iglooconfig2_paper_ne` for the misplaced parenthesis and omitted `+`
   in literal `eq:iglooconfig2`.
4. **Belcastro--Hull closure equivalence and 2-DOF realizability**: `iglooHalfRot`, exact `SO(3)`
   conjugation equivalence via `S_xz = diag(1, -1, 1)`
   (`belcastroHullProduct_genIglooPattern_eq_one_iff_comm`), entry identifications
   `iglooHalfRot_one_zero` and `iglooHalfRot_zero_one`, necessity
   (`thm_iglooconfig_necessity`, `thm_iglooconfig_tan_of_inConfigSpace`), sufficiency
   (`belcastroHullProduct_genIglooPattern_eq_one_of_eqs`), and genuine 2-DOF `InConfigSpace`
   realizability on an open box `(0, ε) × (0, ε)` near `0`
   (`exists_genIgloo_twoDOF_inConfigSpace`).

## Main declarations

- `Papers.arxiv_2108_12483.genIglooPattern`, `genIglooPattern_sectorAngle`,
  `genIglooPattern_sectorAngle_lt_pi`, `creaseAngle_genIglooPattern`.
- `Papers.arxiv_2108_12483.iglooHalfImage`, `iglooNum1`, `iglooDen1`, `iglooHalfImage_two`,
  `iglooHalfImage_two_eq_zero_iff`, `igloo_tan_rho1_div_two_eq`, `iglooProd2PaperLHS`,
  `iglooProd2PaperRHS`, `igloo_eq_iglooprod2_paper_ne`.
- `Papers.arxiv_2108_12483.iglooNum4`, `iglooDen4`, `iglooNum4_eq_neg_iglooNum1_flip`,
  `iglooDen4_eq_neg_iglooDen1_flip`, `iglooHalfImage_flip_two_eq_zero_iff`,
  `igloo_tan_rho4_div_two_eq`, `iglooNum4Paper`, `iglooDen4Paper`,
  `igloo_eq_iglooconfig2_paper_ne`.
- `Papers.arxiv_2108_12483.iglooHalfRot`,
  `belcastroHullProduct_genIglooPattern_eq_one_iff_comm`, `iglooHalfRot_one_zero`,
  `iglooHalfRot_zero_one`, `so3_comm_reflectXZ_of_entries_zero`,
  `so3_comm_reflectXZ_of_one_one_eq_neg_one`, `thm_iglooconfig_necessity`,
  `thm_iglooconfig_tan_of_inConfigSpace`, `belcastroHullProduct_genIglooPattern_eq_one_of_eqs`,
  `exists_genIgloo_twoDOF_inConfigSpace`.

## Source correspondence

Section 4.4 of `FHR-degree-6-origami-2.tex` (`arXiv:2108.12483v2`):
- `I_{α,β}` and Figure `fig:waterbomb`(a) (lines 316--320): `genIglooPattern`.
- Theorem `thm:iglooconfig`, `eq:iglooconfig1`, `eq:iglooprod1`, `eq:iglooprod2` (lines
  321--380): `iglooHalfImage`, `iglooNum1`, `iglooDen1`, `iglooHalfImage_two`,
  `iglooHalfImage_two_eq_zero_iff`, `igloo_tan_rho1_div_two_eq`, `thm_iglooconfig_necessity`,
  `thm_iglooconfig_tan_of_inConfigSpace`, `belcastroHullProduct_genIglooPattern_eq_one_of_eqs`,
  `exists_genIgloo_twoDOF_inConfigSpace`.
- Repaired `eq:iglooconfig2` (lines 342--351, 379): `iglooNum4`, `iglooDen4`,
  `iglooNum4_eq_neg_iglooNum1_flip`, `iglooDen4_eq_neg_iglooDen1_flip`,
  `igloo_tan_rho4_div_two_eq`.

## Formalization Notes

1. In `eq:iglooprod2` (line 371 of `FHR-degree-6-origami-2.tex`, `arXiv:2108.12483v2`), the
   factor `sin(α + β)` is omitted from the term
   `cos α * (cos β * cos ρ₂ * cos ρ₃ - sin ρ₂ * sin ρ₃)` on the left-hand side. As proved in
   `igloo_eq_iglooprod2_paper_ne`, the literal equation fails even at the unfolded state
   `ρ = 0 ∈ InConfigSpace` on `I_{π/3, π/3}` (where the literal LHS evaluates to `1 / 4 - √3 / 8`
   while the literal RHS is `0`). Restoring `sin(α + β)` yields the exact singularity-free
   equation `iglooHalfImage_two_eq_zero_iff` and `eq:iglooconfig1`.
2. In `eq:iglooconfig2` (lines 343--350 of `FHR-degree-6-origami-2.tex`, `arXiv:2108.12483v2`),
   the term `- sin α cos α (cos ρ₂ - 1)(cos²(α + β) cos ρ₃ + sin²(α + β))` is nested inside
   the parenthesized factor multiplied by `sin α cos(α + β)` rather than standing at the top
   level of the numerator, and a `+` sign is omitted between `sin α sin ρ₂ cos ρ₃` and
   `(sin α cos β cos ρ₂ + cos α sin β) sin ρ₃` in the denominator. As proved in
   `igloo_eq_iglooconfig2_paper_ne`, the literal ratio disagrees with `tan(ρ₄ / 2)` on a valid
   `belcastroHullProduct = 1` configuration of `I_{π/3, π/3}` at `ρ₂ = ρ₃ = π / 3`. Moving the
   numerator term outside the parentheses and restoring the `+` sign gives the exact flip-symmetric
   equation `igloo_tan_rho4_div_two_eq`.
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix

/-! ### 1. Generalized igloo crease pattern `I_{α,β}` -/

/-- The generalized igloo degree-6 crease pattern `I_{α,β}` with reflection-symmetric sector
angles `(α, β, π - α - β, π - α - β, β, α)` for `0 < α`, `0 < β`, `α + β < π`. -/
noncomputable def genIglooPattern (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) : CreasePattern 6 where
  sectorAngle := ![α, β, Real.pi - α - β, Real.pi - α - β, β, α]
  sectorAngle_pos i := by fin_cases i <;> simp <;> linarith
  sum_sectorAngle := by simp [Fin.sum_univ_six]; ring

/-- Sector angles of `genIglooPattern`. -/
@[simp]
theorem genIglooPattern_sectorAngle (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (i : Fin 6) :
    (genIglooPattern α β hα hβ hαβ).sectorAngle i =
      (![α, β, Real.pi - α - β, Real.pi - α - β, β, α] : Fin 6 → ℝ) i := (rfl)

/-- Every sector angle of `genIglooPattern α β` is strictly less than `π`. -/
theorem genIglooPattern_sectorAngle_lt_pi (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (i : Fin 6) :
    (genIglooPattern α β hα hβ hαβ).sectorAngle i < Real.pi := by
  fin_cases i <;> simp <;> linarith

/-- Cumulative crease angles of `genIglooPattern α β`:
`0`, `α`, `α + β`, `π`, `2π - α - β`, `2π - α`. -/
theorem creaseAngle_genIglooPattern (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (i : Fin 6) :
    creaseAngle (genIglooPattern α β hα hβ hαβ) i =
      (![0, α, α + β, Real.pi, 2 * Real.pi - α - β, 2 * Real.pi - α] : Fin 6 → ℝ) i := by
  fin_cases i <;> simp [creaseAngle_def, Fin.sum_univ_six] <;> ring

/-! ### 2. Reflection-plane half-product (`eq:iglooprod1`, `eq:iglooprod2`, `eq:iglooconfig1`) -/

/-- Image of crease `c₄ = ⟨-1, 0, 0⟩` under the half-vertex folding transformation in
`eq:iglooprod1`. -/
noncomputable def iglooHalfImage (α β ρ₁ ρ₂ ρ₃ : ℝ) : Fin 3 → ℝ :=
  ((rotX (Real.pi / 2 + ρ₁ / 2) * rotZ α * rotX ρ₂ * rotZ (-α) *
      rotZ (α + β) * rotX ρ₃ * rotZ (-(α + β)) :
      Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![-1, 0, 0]

/-- Definitional unfolding of `iglooHalfImage`. -/
theorem iglooHalfImage_def (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    iglooHalfImage α β ρ₁ ρ₂ ρ₃ =
      ((rotX (Real.pi / 2 + ρ₁ / 2) * rotZ α * rotX ρ₂ * rotZ (-α) *
          rotZ (α + β) * rotX ρ₃ * rotZ (-(α + β)) :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ![-1, 0, 0] := (rfl)

/-- Numerator of `eq:iglooconfig1` for `tan(ρ₁ / 2)`. -/
noncomputable def iglooNum1 (α β ρ₂ ρ₃ : ℝ) : ℝ :=
  Real.sin α * Real.sin β * Real.sin (α + β) * Real.cos ρ₃ +
  Real.cos β * (Real.sin α * Real.cos (α + β) -
    Real.cos α * Real.sin (α + β) * Real.cos ρ₂ * Real.cos ρ₃) +
  Real.cos α * (Real.sin β * Real.cos (α + β) * Real.cos ρ₂ +
    Real.sin (α + β) * Real.sin ρ₂ * Real.sin ρ₃)

/-- Definitional unfolding of `iglooNum1`. -/
theorem iglooNum1_def (α β ρ₂ ρ₃ : ℝ) :
    iglooNum1 α β ρ₂ ρ₃ =
      Real.sin α * Real.sin β * Real.sin (α + β) * Real.cos ρ₃ +
      Real.cos β * (Real.sin α * Real.cos (α + β) -
        Real.cos α * Real.sin (α + β) * Real.cos ρ₂ * Real.cos ρ₃) +
      Real.cos α * (Real.sin β * Real.cos (α + β) * Real.cos ρ₂ +
        Real.sin (α + β) * Real.sin ρ₂ * Real.sin ρ₃) := (rfl)

/-- Denominator of `eq:iglooconfig1` for `tan(ρ₁ / 2)`. -/
noncomputable def iglooDen1 (α β ρ₂ ρ₃ : ℝ) : ℝ :=
  Real.sin β * Real.cos (α + β) * Real.sin ρ₂ -
  Real.sin (α + β) * (Real.cos β * Real.sin ρ₂ * Real.cos ρ₃ + Real.cos ρ₂ * Real.sin ρ₃)

/-- Definitional unfolding of `iglooDen1`. -/
theorem iglooDen1_def (α β ρ₂ ρ₃ : ℝ) :
    iglooDen1 α β ρ₂ ρ₃ =
      Real.sin β * Real.cos (α + β) * Real.sin ρ₂ -
      Real.sin (α + β) *
        (Real.cos β * Real.sin ρ₂ * Real.cos ρ₃ + Real.cos ρ₂ * Real.sin ρ₃) := (rfl)

private lemma iglooHalfImage_simplify_rot (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    rotX (Real.pi / 2 + ρ₁ / 2) * rotZ α * rotX ρ₂ * rotZ (-α) *
        rotZ (α + β) * rotX ρ₃ * rotZ (-(α + β)) =
      rotX (Real.pi / 2 + ρ₁ / 2) * rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ * rotZ (-(α + β)) := by
  have hmid : rotZ (-α) * rotZ (α + β) = rotZ β := by
    rw [← rotZ_add, show -α + (α + β) = β by ring]
  simp only [mul_assoc]
  rw [← mul_assoc (rotZ (-α)) (rotZ (α + β)), hmid]

private lemma iglooInnerVec (α β ρ₂ ρ₃ : ℝ) :
    ((rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ * rotZ (-(α + β)) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![-1, 0, 0] =
      ![-(Real.cos α * Real.cos β * Real.cos (α + β)) -
          Real.cos α * Real.sin β * Real.cos ρ₃ * Real.sin (α + β) -
          Real.cos β * Real.cos ρ₃ * Real.sin (α + β) * Real.sin α * Real.cos ρ₂ +
          Real.cos (α + β) * Real.sin β * Real.sin α * Real.cos ρ₂ +
          Real.sin (α + β) * Real.sin α * Real.sin ρ₂ * Real.sin ρ₃,
        -iglooNum1 α β ρ₂ ρ₃,
        -iglooDen1 α β ρ₂ ρ₃] := by
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, rotZ_mulVec, rotX_mulVec,
    Real.cos_neg, Real.sin_neg]
  ext i
  fin_cases i <;> simp [iglooNum1_def, iglooDen1_def] <;> ring

/-- Exact `z`-coordinate of the half-product image `iglooHalfImage`. -/
theorem iglooHalfImage_two (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    (iglooHalfImage α β ρ₁ ρ₂ ρ₃) 2 =
      -(Real.cos (ρ₁ / 2) * iglooNum1 α β ρ₂ ρ₃ - Real.sin (ρ₁ / 2) * iglooDen1 α β ρ₂ ρ₃) := by
  rw [iglooHalfImage_def, iglooHalfImage_simplify_rot]
  have hmul : rotX (Real.pi / 2 + ρ₁ / 2) * rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ *
      rotZ (-(α + β)) =
      rotX (Real.pi / 2 + ρ₁ / 2) * (rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ * rotZ (-(α + β))) := by
    simp only [mul_assoc]
  rw [hmul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, iglooInnerVec, rotX_mulVec]
  simp only [Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.tail_cons, Matrix.head_cons]
  rw [add_comm (Real.pi / 2) (ρ₁ / 2), Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  ring

/-- Singularity-free reflection-plane condition for `ρ₁` (repaired `eq:iglooprod2`):
the `z`-coordinate of `iglooHalfImage` vanishes iff
`cos(ρ₁ / 2) * iglooNum1 = sin(ρ₁ / 2) * iglooDen1`. -/
theorem iglooHalfImage_two_eq_zero_iff (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    (iglooHalfImage α β ρ₁ ρ₂ ρ₃) 2 = 0 ↔
      Real.cos (ρ₁ / 2) * iglooNum1 α β ρ₂ ρ₃ = Real.sin (ρ₁ / 2) * iglooDen1 α β ρ₂ ρ₃ := by
  rw [iglooHalfImage_two, neg_eq_zero, sub_eq_zero]

/-- **Equation `eq:iglooconfig1`**: whenever `iglooHalfImage α β ρ₁ ρ₂ ρ₃ 2 = 0`,
`cos(ρ₁ / 2) ≠ 0`, and `iglooDen1 α β ρ₂ ρ₃ ≠ 0`, we have
`tan(ρ₁ / 2) = iglooNum1 α β ρ₂ ρ₃ / iglooDen1 α β ρ₂ ρ₃`. -/
theorem igloo_tan_rho1_div_two_eq {α β ρ₁ ρ₂ ρ₃ : ℝ}
    (hz : (iglooHalfImage α β ρ₁ ρ₂ ρ₃) 2 = 0)
    (hc : Real.cos (ρ₁ / 2) ≠ 0) (hden : iglooDen1 α β ρ₂ ρ₃ ≠ 0) :
    Real.tan (ρ₁ / 2) = iglooNum1 α β ρ₂ ρ₃ / iglooDen1 α β ρ₂ ρ₃ := by
  have heq := (iglooHalfImage_two_eq_zero_iff α β ρ₁ ρ₂ ρ₃).mp hz
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc hden]
  linarith

/-- Literal left-hand side of `eq:iglooprod2` as printed in `arXiv:2108.12483v2` (line 371),
missing the factor `sin(α + β)` on `cos α * (cos β * cos ρ₂ * cos ρ₃ - sin ρ₂ * sin ρ₃)`. -/
noncomputable def iglooProd2PaperLHS (α β ρ₁ ρ₂ ρ₃ : ℝ) : ℝ :=
  Real.cos (ρ₁ / 2) *
    (Real.cos α * (Real.cos β * Real.cos ρ₂ * Real.cos ρ₃ - Real.sin ρ₂ * Real.sin ρ₃) -
      Real.sin α * Real.sin β * Real.sin (α + β) * Real.cos ρ₃ -
      Real.cos (α + β) * (Real.sin α * Real.cos β + Real.cos α * Real.sin β * Real.cos ρ₂))

/-- Definitional unfolding of `iglooProd2PaperLHS`. -/
theorem iglooProd2PaperLHS_def (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    iglooProd2PaperLHS α β ρ₁ ρ₂ ρ₃ =
      Real.cos (ρ₁ / 2) *
        (Real.cos α * (Real.cos β * Real.cos ρ₂ * Real.cos ρ₃ - Real.sin ρ₂ * Real.sin ρ₃) -
          Real.sin α * Real.sin β * Real.sin (α + β) * Real.cos ρ₃ -
          Real.cos (α + β) *
            (Real.sin α * Real.cos β + Real.cos α * Real.sin β * Real.cos ρ₂)) := (rfl)

/-- Literal right-hand side of `eq:iglooprod2` as printed in `arXiv:2108.12483v2` (lines
374--376). -/
noncomputable def iglooProd2PaperRHS (α β ρ₁ ρ₂ ρ₃ : ℝ) : ℝ :=
  Real.sin (ρ₁ / 2) *
    (Real.sin (α + β) * (Real.cos β * Real.sin ρ₂ * Real.cos ρ₃ + Real.cos ρ₂ * Real.sin ρ₃) -
      Real.sin β * Real.cos (α + β) * Real.sin ρ₂)

/-- Definitional unfolding of `iglooProd2PaperRHS`. -/
theorem iglooProd2PaperRHS_def (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    iglooProd2PaperRHS α β ρ₁ ρ₂ ρ₃ =
      Real.sin (ρ₁ / 2) *
        (Real.sin (α + β) *
            (Real.cos β * Real.sin ρ₂ * Real.cos ρ₃ + Real.cos ρ₂ * Real.sin ρ₃) -
          Real.sin β * Real.cos (α + β) * Real.sin ρ₂) := (rfl)

/-- **Erratum counterexample for literal `eq:iglooprod2`**: on the genuine crease pattern
`I_{π/3, π/3}` at the unfolded state `ρ = 0 ∈ InConfigSpace`, the literal left-hand side of
`eq:iglooprod2` (line 371) evaluates to `1 / 4 - √3 / 8 ≠ 0` while the right-hand side is `0`. -/
theorem igloo_eq_iglooprod2_paper_ne :
    let hα : (0 : ℝ) < Real.pi / 3 := by positivity
    let hβ : (0 : ℝ) < Real.pi / 3 := by positivity
    let hαβ : Real.pi / 3 + Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
    InConfigSpace (genIglooPattern (Real.pi / 3) (Real.pi / 3) hα hβ hαβ) 0 ∧
      iglooProd2PaperLHS (Real.pi / 3) (Real.pi / 3) 0 0 0 ≠
        iglooProd2PaperRHS (Real.pi / 3) (Real.pi / 3) 0 0 0 := by
  intro hα hβ hαβ
  refine ⟨inConfigSpace_zero _, ?_⟩
  rw [iglooProd2PaperLHS_def, iglooProd2PaperRHS_def]
  have hsum : Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [hsum, Real.sin_pi_sub, Real.cos_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  simp only [zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, zero_mul,
    one_mul]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hs3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hlhs : 1 / 2 * (1 / 2) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) * (Real.sqrt 3 / 2) -
      -(1 / 2) * (Real.sqrt 3 / 2 * (1 / 2) + 1 / 2 * (Real.sqrt 3 / 2)) =
      (2 - Real.sqrt 3) / 8 := by
    linear_combination -(Real.sqrt 3 / 8) * hs3
  rw [hlhs]
  linarith

/-! ### 3. Flipped equation for `ρ₄` (repaired `eq:iglooconfig2` and erratum) -/

/-- Repaired numerator of `eq:iglooconfig2` for `tan(ρ₄ / 2)`. -/
noncomputable def iglooNum4 (α β ρ₂ ρ₃ : ℝ) : ℝ :=
  Real.cos α ^ 2 * Real.sin (2 * (α + β)) * Real.sin (ρ₃ / 2) ^ 2 +
  Real.sin α * Real.cos (α + β) *
    (2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 +
      Real.sin ρ₂ * Real.sin ρ₃) -
  Real.sin α * Real.cos α * (Real.cos ρ₂ - 1) *
    (Real.cos (α + β) ^ 2 * Real.cos ρ₃ + Real.sin (α + β) ^ 2)

/-- Definitional unfolding of `iglooNum4`. -/
theorem iglooNum4_def (α β ρ₂ ρ₃ : ℝ) :
    iglooNum4 α β ρ₂ ρ₃ =
      Real.cos α ^ 2 * Real.sin (2 * (α + β)) * Real.sin (ρ₃ / 2) ^ 2 +
      Real.sin α * Real.cos (α + β) *
        (2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 +
          Real.sin ρ₂ * Real.sin ρ₃) -
      Real.sin α * Real.cos α * (Real.cos ρ₂ - 1) *
        (Real.cos (α + β) ^ 2 * Real.cos ρ₃ + Real.sin (α + β) ^ 2) := (rfl)

/-- Repaired denominator of `eq:iglooconfig2` for `tan(ρ₄ / 2)`. -/
noncomputable def iglooDen4 (α β ρ₂ ρ₃ : ℝ) : ℝ :=
  Real.sin α * Real.sin ρ₂ * Real.cos ρ₃ +
  (Real.sin α * Real.cos β * Real.cos ρ₂ + Real.cos α * Real.sin β) * Real.sin ρ₃

/-- Definitional unfolding of `iglooDen4`. -/
theorem iglooDen4_def (α β ρ₂ ρ₃ : ℝ) :
    iglooDen4 α β ρ₂ ρ₃ =
      Real.sin α * Real.sin ρ₂ * Real.cos ρ₃ +
      (Real.sin α * Real.cos β * Real.cos ρ₂ + Real.cos α * Real.sin β) * Real.sin ρ₃ := (rfl)

/-- Exact flip-symmetry identity relating `iglooNum4` to the flipped `iglooNum1`:
`iglooNum4 α β ρ₂ ρ₃ = -iglooNum1 (π - α - β) β ρ₃ ρ₂`. -/
theorem iglooNum4_eq_neg_iglooNum1_flip (α β ρ₂ ρ₃ : ℝ) :
    iglooNum4 α β ρ₂ ρ₃ = -iglooNum1 (Real.pi - α - β) β ρ₃ ρ₂ := by
  rw [iglooNum4_def, iglooNum1_def]
  have h1 : Real.pi - α - β + β = Real.pi - α := by ring
  have h2 : Real.pi - α - β = Real.pi - (α + β) := by ring
  rw [h1, h2, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_sub]
  have hs3 : 2 * Real.sin (ρ₃ / 2) ^ 2 = 1 - Real.cos ρ₃ := by
    have h := Real.cos_two_mul' (ρ₃ / 2)
    have hsc := Real.cos_sq_add_sin_sq (ρ₃ / 2)
    rw [show 2 * (ρ₃ / 2) = ρ₃ by ring] at h
    linarith
  have hs2ab : Real.sin (2 * (α + β)) = 2 * Real.sin (α + β) * Real.cos (α + β) :=
    Real.sin_two_mul (α + β)
  have hcb : Real.cos β = Real.cos (α + β) * Real.cos α + Real.sin (α + β) * Real.sin α := by
    conv_lhs => rw [show β = (α + β) - α by ring]
    rw [Real.cos_sub]
  have hsb : Real.sin β = Real.sin (α + β) * Real.cos α - Real.cos (α + β) * Real.sin α := by
    conv_lhs => rw [show β = (α + β) - α by ring]
    rw [Real.sin_sub]
  rw [hs2ab, hcb, hsb]
  linear_combination
    (Real.cos α ^ 2 * Real.sin (α + β) * Real.cos (α + β) +
      Real.sin α ^ 2 * Real.sin (α + β) * Real.cos (α + β) * Real.cos ρ₂) * hs3

/-- Exact flip-symmetry identity relating `iglooDen4` to the flipped `iglooDen1`:
`iglooDen4 α β ρ₂ ρ₃ = -iglooDen1 (π - α - β) β ρ₃ ρ₂`. -/
theorem iglooDen4_eq_neg_iglooDen1_flip (α β ρ₂ ρ₃ : ℝ) :
    iglooDen4 α β ρ₂ ρ₃ = -iglooDen1 (Real.pi - α - β) β ρ₃ ρ₂ := by
  rw [iglooDen4_def, iglooDen1_def]
  have h1 : Real.pi - α - β + β = Real.pi - α := by ring
  rw [h1, Real.sin_pi_sub, Real.cos_pi_sub]
  ring

/-- Singularity-free reflection-plane condition for `ρ₄` (flipped `eq:iglooprod2`):
`(iglooHalfImage (π - α - β) β ρ₄ ρ₃ ρ₂) 2 = 0 ↔
cos(ρ₄ / 2) * iglooNum4 = sin(ρ₄ / 2) * iglooDen4`. -/
theorem iglooHalfImage_flip_two_eq_zero_iff (α β ρ₂ ρ₃ ρ₄ : ℝ) :
    (iglooHalfImage (Real.pi - α - β) β ρ₄ ρ₃ ρ₂) 2 = 0 ↔
      Real.cos (ρ₄ / 2) * iglooNum4 α β ρ₂ ρ₃ = Real.sin (ρ₄ / 2) * iglooDen4 α β ρ₂ ρ₃ := by
  rw [iglooHalfImage_two_eq_zero_iff, iglooNum4_eq_neg_iglooNum1_flip,
    iglooDen4_eq_neg_iglooDen1_flip]
  constructor <;> intro h <;> linarith

/-- **Repaired equation `eq:iglooconfig2`**: whenever the flipped half-product `z`-coordinate
vanishes, `cos(ρ₄ / 2) ≠ 0`, and `iglooDen4 α β ρ₂ ρ₃ ≠ 0`, we have
`tan(ρ₄ / 2) = iglooNum4 α β ρ₂ ρ₃ / iglooDen4 α β ρ₂ ρ₃`. -/
theorem igloo_tan_rho4_div_two_eq {α β ρ₂ ρ₃ ρ₄ : ℝ}
    (hz : (iglooHalfImage (Real.pi - α - β) β ρ₄ ρ₃ ρ₂) 2 = 0)
    (hc : Real.cos (ρ₄ / 2) ≠ 0) (hden : iglooDen4 α β ρ₂ ρ₃ ≠ 0) :
    Real.tan (ρ₄ / 2) = iglooNum4 α β ρ₂ ρ₃ / iglooDen4 α β ρ₂ ρ₃ := by
  have heq := (iglooHalfImage_flip_two_eq_zero_iff α β ρ₂ ρ₃ ρ₄).mp hz
  rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hc hden]
  linarith

/-- Literal numerator of `eq:iglooconfig2` as printed in `arXiv:2108.12483v2` (lines 345--349),
with the `- sin α cos α (cos ρ₂ - 1)(...)` term nested inside `sin α cos(α + β) (...)`. -/
noncomputable def iglooNum4Paper (α β ρ₂ ρ₃ : ℝ) : ℝ :=
  Real.cos α ^ 2 * Real.sin (2 * (α + β)) * Real.sin (ρ₃ / 2) ^ 2 +
  Real.sin α * Real.cos (α + β) *
    (2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 -
      Real.sin α * Real.cos α * (Real.cos ρ₂ - 1) *
        (Real.cos (α + β) ^ 2 * Real.cos ρ₃ + Real.sin (α + β) ^ 2) +
      Real.sin ρ₂ * Real.sin ρ₃)

/-- Definitional unfolding of `iglooNum4Paper`. -/
theorem iglooNum4Paper_def (α β ρ₂ ρ₃ : ℝ) :
    iglooNum4Paper α β ρ₂ ρ₃ =
      Real.cos α ^ 2 * Real.sin (2 * (α + β)) * Real.sin (ρ₃ / 2) ^ 2 +
      Real.sin α * Real.cos (α + β) *
        (2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 -
          Real.sin α * Real.cos α * (Real.cos ρ₂ - 1) *
            (Real.cos (α + β) ^ 2 * Real.cos ρ₃ + Real.sin (α + β) ^ 2) +
          Real.sin ρ₂ * Real.sin ρ₃) := (rfl)

/-- Literal denominator of `eq:iglooconfig2` as printed in `arXiv:2108.12483v2` (line 350),
missing the `+` sign between `sin α sin ρ₂ cos ρ₃` and
`(sin α cos β cos ρ₂ + cos α sin β) sin ρ₃`. -/
noncomputable def iglooDen4Paper (α β ρ₂ ρ₃ : ℝ) : ℝ :=
  Real.sin α * Real.sin ρ₂ * Real.cos ρ₃ *
    (Real.sin α * Real.cos β * Real.cos ρ₂ + Real.cos α * Real.sin β) * Real.sin ρ₃

/-- Definitional unfolding of `iglooDen4Paper`. -/
theorem iglooDen4Paper_def (α β ρ₂ ρ₃ : ℝ) :
    iglooDen4Paper α β ρ₂ ρ₃ =
      Real.sin α * Real.sin ρ₂ * Real.cos ρ₃ *
        (Real.sin α * Real.cos β * Real.cos ρ₂ + Real.cos α * Real.sin β) * Real.sin ρ₃ := (rfl)

/-! ### 4. Belcastro--Hull closure via `S_xz = diag(1, -1, 1)` and 2-DOF realizability -/

/-- Half-vertex `SO(3)` rotation
`A = R_x(ρ₁ / 2) R_z(α) R_x(ρ₂) R_z(β) R_x(ρ₃) R_z(π - α - β) R_x(ρ₄ / 2)`
whose commutation with reflection across the `xz`-plane is equivalent to Belcastro--Hull closure
for `genIglooPattern α β`. -/
noncomputable def iglooHalfRot (α β ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotX (ρ₁ / 2) * rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ *
    rotZ (Real.pi - α - β) * rotX (ρ₄ / 2)

/-- Definitional unfolding of `iglooHalfRot`. -/
theorem iglooHalfRot_def (α β ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ =
      rotX (ρ₁ / 2) * rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ *
        rotZ (Real.pi - α - β) * rotX (ρ₄ / 2) := (rfl)

private def reflectXZ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -1, 1]

private lemma reflectXZ_mul_self : reflectXZ * reflectXZ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [reflectXZ, Matrix.mul_apply, Fin.sum_univ_three]

private lemma reflectXZ_conj_rotX (θ : ℝ) :
    reflectXZ * ((rotX θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
      reflectXZ =
    ((rotX (-θ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [-rotX_neg, reflectXZ, Matrix.mul_apply, Fin.sum_univ_three]

private lemma reflectXZ_conj_rotZ (θ : ℝ) :
    reflectXZ * ((rotZ θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
      reflectXZ =
    ((rotZ (-θ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [-rotZ_neg, reflectXZ, Matrix.mul_apply, Fin.sum_univ_three]

private lemma reflectXZ_conj_iglooHalfRot_inv (α β ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    reflectXZ *
        (((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) * reflectXZ =
      ((rotX (ρ₄ / 2) * rotZ (Real.pi - α - β) * rotX ρ₃ * rotZ β * rotX ρ₂ * rotZ α *
        rotX (ρ₁ / 2) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hinv : (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄)⁻¹ =
      rotX (-(ρ₄ / 2)) * rotZ (-(Real.pi - α - β)) * rotX (-ρ₃) * rotZ (-β) *
        rotX (-ρ₂) * rotZ (-α) * rotX (-(ρ₁ / 2)) := by
    rw [iglooHalfRot_def]
    simp only [_root_.mul_inv_rev, rotX_neg, rotZ_neg, mul_assoc]
  rw [hinv]
  have hstep : ∀ (U V : Matrix (Fin 3) (Fin 3) ℝ),
      reflectXZ * (U * V) * reflectXZ = (reflectXZ * U * reflectXZ) * (reflectXZ * V * reflectXZ) :=
    fun U V ↦ by
      calc reflectXZ * (U * V) * reflectXZ
          = reflectXZ * U * (1 * V) * reflectXZ := by simp only [one_mul, Matrix.mul_assoc]
        _ = reflectXZ * U * (reflectXZ * reflectXZ * V) * reflectXZ := by rw [reflectXZ_mul_self]
        _ = (reflectXZ * U * reflectXZ) * (reflectXZ * V * reflectXZ) := by
              simp only [Matrix.mul_assoc]
  simp only [Submonoid.coe_mul, hstep, reflectXZ_conj_rotX, reflectXZ_conj_rotZ, neg_neg]

private lemma comm_reflectXZ_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M * reflectXZ = reflectXZ * M ↔
      M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 1 2 = 0 ∧ M 2 1 = 0 := by
  constructor
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h12 := congrFun (congrFun h 1) 2
    have h21 := congrFun (congrFun h 2) 1
    simp only [reflectXZ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_mul, mul_one,
      one_mul, mul_neg, neg_mul, add_zero, zero_add] at h01 h10 h12 h21
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h01, h10, h12, h21⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [reflectXZ, Matrix.mul_apply, Fin.sum_univ_three, h01, h10, h12, h21]

/-- **Belcastro--Hull closure via `xz`-plane reflection symmetry**: for `genIglooPattern α β`
with igloo folding angles `![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂]`, `belcastroHullProduct = 1` holds if and
only if the half-rotation `iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄` commutes with `diag(1, -1, 1)`, i.e. its
entries `(0, 1)`, `(1, 0)`, `(1, 2)`, `(2, 1)` all vanish. -/
theorem belcastroHullProduct_genIglooPattern_eq_one_iff_comm
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < Real.pi)
    (ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    belcastroHullProduct (genIglooPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] = 1 ↔
      (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0 ∧
      (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 ∧
      (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 ∧
      (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by
  let A := iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄
  let X : Matrix (Fin 3) (Fin 3) ℝ := (rotX (ρ₁ / 2) : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
  let Xi : Matrix (Fin 3) (Fin 3) ℝ := (rotX (-(ρ₁ / 2)) : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
  let Am : Matrix (Fin 3) (Fin 3) ℝ := A
  let Ami : Matrix (Fin 3) (Fin 3) ℝ := (A⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
  have hprod :
      ((belcastroHullProduct (genIglooPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
        X * (Am * (reflectXZ * Ami * reflectXZ)) * Xi := by
    change _ = X * (Am * (reflectXZ *
      (((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) * reflectXZ)) * Xi
    rw [reflectXZ_conj_iglooHalfRot_inv]
    have hso : belcastroHullProduct (genIglooPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] =
        rotX (ρ₁ / 2) *
          (A * (rotX (ρ₄ / 2) * rotZ (Real.pi - α - β) * rotX ρ₃ * rotZ β * rotX ρ₂ * rotZ α *
            rotX (ρ₁ / 2))) *
          rotX (-(ρ₁ / 2)) := by
      have hr1 : rotX ρ₁ = rotX (ρ₁ / 2) * rotX (ρ₁ / 2) := by
        rw [← rotX_add, add_halves]
      have hr4 : rotX ρ₄ = rotX (ρ₄ / 2) * rotX (ρ₄ / 2) := by
        rw [← rotX_add, add_halves]
      simp [belcastroHullProduct_def, List.ofFn_succ, A, iglooHalfRot_def, hr1, hr4, mul_assoc]
    rw [hso]
    simp only [Submonoid.coe_mul, X, Xi, Am]
  have hAinv : Am * Ami = 1 := by
    dsimp [Am, Ami]; rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  have hAinv' : Ami * Am = 1 := by
    dsimp [Am, Ami]; rw [← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one]
  have hXinv : X * Xi = 1 := by
    dsimp [X, Xi]; rw [← Submonoid.coe_mul, rotX_neg, mul_inv_cancel, Submonoid.coe_one]
  have hXinv' : Xi * X = 1 := by
    dsimp [X, Xi]; rw [← Submonoid.coe_mul, rotX_neg, inv_mul_cancel, Submonoid.coe_one]
  rw [← comm_reflectXZ_iff Am]
  constructor
  · intro h1
    have hmat : X * (Am * (reflectXZ * Ami * reflectXZ)) * Xi = 1 := by
      rw [← hprod, h1, Submonoid.coe_one]
    have hmid : Am * (reflectXZ * Ami * reflectXZ) = 1 := by
      calc Am * (reflectXZ * Ami * reflectXZ)
          = 1 * (Am * (reflectXZ * Ami * reflectXZ)) * 1 := by rw [one_mul, mul_one]
        _ = (Xi * X) * (Am * (reflectXZ * Ami * reflectXZ)) * (Xi * X) := by
              rw [hXinv']
        _ = Xi * (X * (Am * (reflectXZ * Ami * reflectXZ)) * Xi) * X := by
              simp only [Matrix.mul_assoc]
        _ = Xi * 1 * X := by rw [hmat]
        _ = 1 := by rw [mul_one, hXinv']
    calc Am * reflectXZ
        = Am * (reflectXZ * 1) := by rw [mul_one]
      _ = Am * (reflectXZ * (Ami * Am)) := by rw [hAinv']
      _ = (Am * (reflectXZ * Ami * reflectXZ)) * (reflectXZ * Am) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc reflectXZ reflectXZ, reflectXZ_mul_self, one_mul]
      _ = reflectXZ * Am := by rw [hmid, one_mul]
  · intro hcomm
    apply Subtype.ext
    rw [Submonoid.coe_one, hprod]
    have hmid : Am * (reflectXZ * Ami * reflectXZ) = 1 := by
      calc Am * (reflectXZ * Ami * reflectXZ)
          = (Am * reflectXZ) * Ami * reflectXZ := by simp only [Matrix.mul_assoc]
        _ = (reflectXZ * Am) * Ami * reflectXZ := by rw [hcomm]
        _ = reflectXZ * (Am * Ami) * reflectXZ := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hAinv, mul_one, reflectXZ_mul_self]
    rw [hmid, mul_one, hXinv]

private lemma rotZ_pi_sub_mulVec_e0 (θ : ℝ) :
    ((rotZ (Real.pi - θ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0] =
      ((rotZ (-θ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![-1, 0, 0] := by
  ext i; fin_cases i <;>
    simp [-rotZ_neg, Real.cos_pi_sub, Real.sin_pi_sub]

/-- Entry `(1, 0)` of `iglooHalfRot` equals the `z`-coordinate of `iglooHalfImage`. -/
theorem iglooHalfRot_one_zero (α β ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 =
      (iglooHalfImage α β ρ₁ ρ₂ ρ₃) 2 := by
  have hcol : (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 =
      ((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0]) 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rw [hcol, iglooHalfRot_def]
  have hrot4 : ((rotX (ρ₄ / 2) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp
  have hg : Real.pi - α - β = Real.pi - (α + β) := by ring
  rw [hg]
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hrot4, rotZ_pi_sub_mulVec_e0]
  have hre :
      ((rotZ α : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (((rotX ρ₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          (((rotZ β : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            (((rotX ρ₃ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              (((rotZ (-(α + β)) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
                Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![-1, 0, 0])))) =
      ((rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ * rotZ (-(α + β)) :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![-1, 0, 0] := by
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  rw [hre, iglooInnerVec, rotX_mulVec, iglooHalfImage_two]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
    Matrix.tail_cons, Matrix.head_cons]
  ring

private lemma so3_transpose_eq_coe_inv (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ =
      ((Q⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
  calc (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
      = (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 := (Matrix.mul_one _).symm
    _ = (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
          ((Q : Matrix (Fin 3) (Fin 3) ℝ) *
            ((Q⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) := by
          rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    _ = ((Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ)) *
          ((Q⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
          rw [Matrix.mul_assoc]
    _ = ((Q⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
          have hQTQ : (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
            Q.2.1.1
          rw [hQTQ, Matrix.one_mul]

/-- Entry `(0, 1)` of `iglooHalfRot` equals the negated `z`-coordinate of the flipped
`iglooHalfImage`. -/
theorem iglooHalfRot_zero_one (α β ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 0 1 =
      -(iglooHalfImage (Real.pi - α - β) β ρ₄ ρ₃ ρ₂) 2 := by
  have hT : (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 0 1 =
      ((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) 1 0 := rfl
  have hconj :
      (((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) =
        reflectXZ *
          (iglooHalfRot (Real.pi - α - β) β ρ₄ ρ₃ ρ₂ ρ₁ : Matrix (Fin 3) (Fin 3) ℝ) *
          reflectXZ := by
    have hflip : Real.pi - (Real.pi - α - β) - β = α := by ring
    have hr := reflectXZ_conj_iglooHalfRot_inv α β ρ₁ ρ₂ ρ₃ ρ₄
    have hrhs : (rotX (ρ₄ / 2) * rotZ (Real.pi - α - β) * rotX ρ₃ * rotZ β * rotX ρ₂ * rotZ α *
        rotX (ρ₁ / 2)) = iglooHalfRot (Real.pi - α - β) β ρ₄ ρ₃ ρ₂ ρ₁ := by
      rw [iglooHalfRot_def, hflip]
    rw [hrhs] at hr
    calc (((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ)
        = (reflectXZ * reflectXZ) *
            (((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
              Matrix (Fin 3) (Fin 3) ℝ) * (reflectXZ * reflectXZ) := by
            rw [reflectXZ_mul_self, one_mul, mul_one]
      _ = reflectXZ * (reflectXZ *
            (((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄)⁻¹ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
              Matrix (Fin 3) (Fin 3) ℝ) * reflectXZ) * reflectXZ := by
            simp only [Matrix.mul_assoc]
      _ = reflectXZ *
            (iglooHalfRot (Real.pi - α - β) β ρ₄ ρ₃ ρ₂ ρ₁ : Matrix (Fin 3) (Fin 3) ℝ) *
            reflectXZ := by rw [hr]
  rw [hT, so3_transpose_eq_coe_inv, hconj]
  have hent : (reflectXZ *
      (iglooHalfRot (Real.pi - α - β) β ρ₄ ρ₃ ρ₂ ρ₁ : Matrix (Fin 3) (Fin 3) ℝ) *
      reflectXZ) 1 0 =
      -(iglooHalfRot (Real.pi - α - β) β ρ₄ ρ₃ ρ₂ ρ₁ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 := by
    simp [reflectXZ, Matrix.mul_apply, Fin.sum_univ_three]
  rw [hent, iglooHalfRot_one_zero]

/-- In `SO(3)`, if `A 1 0 = 0`, `A 0 1 = 0`, and `A 2 0 ≠ 0`, then `A 1 2 = 0` and `A 2 1 = 0`
(so `A` commutes with `diag(1, -1, 1)`). -/
theorem so3_comm_reflectXZ_of_entries_zero (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h10 : (A : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0)
    (h01 : (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0)
    (h20 : (A : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ≠ 0) :
    (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 ∧ (A : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := A
  change M 1 0 = 0 at h10
  change M 0 1 = 0 at h01
  change M 2 0 ≠ 0 at h20
  have hMTM : Mᵀ * M = 1 := A.2.1.1
  have hMMT : M * Mᵀ = 1 := A.2.1.2
  have hcol01 : M 0 0 * M 0 1 + M 1 0 * M 1 1 + M 2 0 * M 2 1 = 0 := by
    have h := congrFun (congrFun hMTM 0) 1
    simpa [M, Matrix.mul_apply, Fin.sum_univ_three] using h
  have hrow01 : M 0 0 * M 1 0 + M 0 1 * M 1 1 + M 0 2 * M 1 2 = 0 := by
    have h := congrFun (congrFun hMMT 0) 1
    simpa [M, Matrix.mul_apply, Fin.sum_univ_three] using h
  have hcol0 : M 0 0 * M 0 0 + M 1 0 * M 1 0 + M 2 0 * M 2 0 = 1 := by
    have h := congrFun (congrFun hMTM 0) 0
    simpa [M, Matrix.mul_apply, Fin.sum_univ_three] using h
  have hrow0 : M 0 0 * M 0 0 + M 0 1 * M 0 1 + M 0 2 * M 0 2 = 1 := by
    have h := congrFun (congrFun hMMT 0) 0
    simpa [M, Matrix.mul_apply, Fin.sum_univ_three] using h
  have h21 : M 2 1 = 0 := by
    have hm : M 2 0 * M 2 1 = 0 := by
      have : M 0 0 * 0 + 0 * M 1 1 + M 2 0 * M 2 1 = 0 := by rwa [h01, h10] at hcol01
      linarith
    exact (mul_eq_zero.mp hm).resolve_left h20
  have h02_ne : M 0 2 ≠ 0 := by
    intro h02
    have hsq : M 2 0 * M 2 0 = 0 := by
      rw [h10] at hcol0; rw [h01, h02] at hrow0; linarith
    exact h20 (mul_self_eq_zero.mp hsq)
  have h12 : M 1 2 = 0 := by
    have hm : M 0 2 * M 1 2 = 0 := by
      have : M 0 0 * 0 + 0 * M 1 1 + M 0 2 * M 1 2 = 0 := by rwa [h01, h10] at hrow01
      linarith
    exact (mul_eq_zero.mp hm).resolve_left h02_ne
  exact ⟨h12, h21⟩

/-- In `SO(3)`, if `A 1 1 = -1`, then all four entries `(0, 1)`, `(1, 0)`, `(1, 2)`, `(2, 1)`
vanish, so `A` commutes with `diag(1, -1, 1)`. -/
theorem so3_comm_reflectXZ_of_one_one_eq_neg_one (A : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h11 : (A : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = -1) :
    (A : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0 ∧
    (A : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 ∧
    (A : Matrix (Fin 3) (Fin 3) ℝ) 1 2 = 0 ∧
    (A : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := A
  change M 1 1 = -1 at h11
  have hcol1 : M 0 1 ^ 2 + M 1 1 ^ 2 + M 2 1 ^ 2 = 1 := by
    have h := congrFun (congrFun A.2.1.1 1) 1
    simpa [M, Matrix.mul_apply, Fin.sum_univ_three, sq] using h
  have hrow1 : M 1 0 ^ 2 + M 1 1 ^ 2 + M 1 2 ^ 2 = 1 := by
    have h := congrFun (congrFun A.2.1.2 1) 1
    simpa [M, Matrix.mul_apply, Fin.sum_univ_three, sq] using h
  rw [h11] at hcol1 hrow1
  have h01 : M 0 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 2 1)])
  have h21 : M 2 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 2 1)])
  have h10 : M 1 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (M 1 0), sq_nonneg (M 1 2)])
  have h12 : M 1 2 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (M 1 0), sq_nonneg (M 1 2)])
  exact ⟨h01, h10, h12, h21⟩

/-- **Necessity in Theorem `thm:iglooconfig`**: every igloo-symmetric folding-angle tuple
satisfying `belcastroHullProduct (genIglooPattern α β) ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] = 1`
satisfies both singularity-free reflection-plane equations (repaired `eq:iglooprod2` for `ρ₁` and
its flip for `ρ₄`). -/
theorem thm_iglooconfig_necessity {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (hB : belcastroHullProduct (genIglooPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] = 1) :
    Real.cos (ρ₁ / 2) * iglooNum1 α β ρ₂ ρ₃ = Real.sin (ρ₁ / 2) * iglooDen1 α β ρ₂ ρ₃ ∧
    Real.cos (ρ₄ / 2) * iglooNum4 α β ρ₂ ρ₃ = Real.sin (ρ₄ / 2) * iglooDen4 α β ρ₂ ρ₃ := by
  obtain ⟨h01, h10, _, _⟩ :=
    (belcastroHullProduct_genIglooPattern_eq_one_iff_comm hα hβ hαβ ρ₁ ρ₂ ρ₃ ρ₄).mp hB
  rw [iglooHalfRot_one_zero] at h10
  rw [iglooHalfRot_zero_one, neg_eq_zero] at h01
  exact ⟨(iglooHalfImage_two_eq_zero_iff α β ρ₁ ρ₂ ρ₃).mp h10,
    (iglooHalfImage_flip_two_eq_zero_iff α β ρ₂ ρ₃ ρ₄).mp h01⟩

/-- **Tangent form of Theorem `thm:iglooconfig` on `InConfigSpace`**: any genuine rigid folded
state in `InConfigSpace (genIglooPattern α β) ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂]` automatically has
`cos(ρ₁ / 2) ≠ 0` and `cos(ρ₄ / 2) ≠ 0`, and therefore satisfies `eq:iglooconfig1` whenever
`iglooDen1 ≠ 0` and repaired `eq:iglooconfig2` whenever `iglooDen4 ≠ 0`. -/
theorem thm_iglooconfig_tan_of_inConfigSpace {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (hcfg : InConfigSpace (genIglooPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂]) :
    (iglooDen1 α β ρ₂ ρ₃ ≠ 0 →
      Real.tan (ρ₁ / 2) = iglooNum1 α β ρ₂ ρ₃ / iglooDen1 α β ρ₂ ρ₃) ∧
    (iglooDen4 α β ρ₂ ρ₃ ≠ 0 →
      Real.tan (ρ₄ / 2) = iglooNum4 α β ρ₂ ρ₃ / iglooDen4 α β ρ₂ ρ₃) := by
  have hB := hcfg.belcastroHullProduct_eq_one
  obtain ⟨h1, h4⟩ := thm_iglooconfig_necessity hα hβ hαβ hB
  have hc1 : Real.cos (ρ₁ / 2) ≠ 0 := by simpa using hcfg.cos_half_ne_zero (by decide) 0
  have hc4 : Real.cos (ρ₄ / 2) ≠ 0 := by simpa using hcfg.cos_half_ne_zero (by decide) 3
  exact ⟨fun hd1 ↦ igloo_tan_rho1_div_two_eq
      ((iglooHalfImage_two_eq_zero_iff α β ρ₁ ρ₂ ρ₃).mpr h1) hc1 hd1,
    fun hd4 ↦ igloo_tan_rho4_div_two_eq
      ((iglooHalfImage_flip_two_eq_zero_iff α β ρ₂ ρ₃ ρ₄).mpr h4) hc4 hd4⟩

private lemma iglooHalfRot_two_zero_sq_add (α β ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 ^ 2 +
      (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ^ 2 =
    iglooNum1 α β ρ₂ ρ₃ ^ 2 + iglooDen1 α β ρ₂ ρ₃ ^ 2 := by
  have hcol1 : (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 =
      ((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0]) 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hcol2 : (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 2 0 =
      ((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0]) 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hvec : ((iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0]) =
      ((rotX (ρ₁ / 2) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (((rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ * rotZ (-(α + β)) :
            Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          ![-1, 0, 0]) := by
    rw [iglooHalfRot_def]
    have hrot4 : ((rotX (ρ₄ / 2) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp
    have hg : Real.pi - α - β = Real.pi - (α + β) := by ring
    rw [hg]
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hrot4, rotZ_pi_sub_mulVec_e0]
  rw [hcol1, hcol2, hvec, iglooInnerVec, rotX_mulVec]
  simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
    Matrix.tail_cons, Matrix.head_cons]
  have hsc := Real.cos_sq_add_sin_sq (ρ₁ / 2)
  linear_combination (iglooNum1 α β ρ₂ ρ₃ ^ 2 + iglooDen1 α β ρ₂ ρ₃ ^ 2) * hsc

/-- **Sufficiency in Theorem `thm:iglooconfig`**: whenever both singularity-free reflection-plane
equations hold and `(iglooNum1, iglooDen1) ≠ (0, 0)`, the Belcastro--Hull product equals `1`. -/
theorem belcastroHullProduct_genIglooPattern_eq_one_of_eqs
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < Real.pi)
    {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h1 : Real.cos (ρ₁ / 2) * iglooNum1 α β ρ₂ ρ₃ = Real.sin (ρ₁ / 2) * iglooDen1 α β ρ₂ ρ₃)
    (h4 : Real.cos (ρ₄ / 2) * iglooNum4 α β ρ₂ ρ₃ = Real.sin (ρ₄ / 2) * iglooDen4 α β ρ₂ ρ₃)
    (hnd : iglooNum1 α β ρ₂ ρ₃ ≠ 0 ∨ iglooDen1 α β ρ₂ ρ₃ ≠ 0) :
    belcastroHullProduct (genIglooPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] = 1 := by
  rw [belcastroHullProduct_genIglooPattern_eq_one_iff_comm]
  have h10 : (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 1 0 = 0 := by
    rw [iglooHalfRot_one_zero]
    exact (iglooHalfImage_two_eq_zero_iff α β ρ₁ ρ₂ ρ₃).mpr h1
  have h01 : (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 0 1 = 0 := by
    rw [iglooHalfRot_zero_one, neg_eq_zero]
    exact (iglooHalfImage_flip_two_eq_zero_iff α β ρ₂ ρ₃ ρ₄).mpr h4
  have h20 : (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄ : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ≠ 0 := by
    intro h20z
    have hsq := iglooHalfRot_two_zero_sq_add α β ρ₁ ρ₂ ρ₃ ρ₄
    rw [h10, h20z] at hsq
    rcases hnd with hn | hd
    · nlinarith [sq_pos_of_ne_zero hn, sq_nonneg (iglooDen1 α β ρ₂ ρ₃)]
    · nlinarith [sq_pos_of_ne_zero hd, sq_nonneg (iglooNum1 α β ρ₂ ρ₃)]
  obtain ⟨h12, h21⟩ := so3_comm_reflectXZ_of_entries_zero (iglooHalfRot α β ρ₁ ρ₂ ρ₃ ρ₄)
    h10 h01 h20
  exact ⟨h01, h10, h12, h21⟩

/-- **Erratum counterexample for literal `eq:iglooconfig2`**: on `I_{π/3, π/3}` with
`ρ₂ = ρ₃ = π / 3` and `ρ₁`, `ρ₄` given by `eq:iglooconfig1` and repaired `eq:iglooconfig2`,
the configuration satisfies `belcastroHullProduct = 1` with `cos(ρ₄ / 2) ≠ 0`, `iglooDen4 ≠ 0`,
and `iglooDen4Paper ≠ 0`, yet `tan(ρ₄ / 2) ≠ iglooNum4Paper / iglooDen4Paper`. -/
theorem igloo_eq_iglooconfig2_paper_ne :
    let hα : (0 : ℝ) < Real.pi / 3 := by positivity
    let hβ : (0 : ℝ) < Real.pi / 3 := by positivity
    let hαβ : Real.pi / 3 + Real.pi / 3 < Real.pi := by linarith [Real.pi_pos]
    let ρ₁ : ℝ := 2 * Real.arctan
      (iglooNum1 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) /
        iglooDen1 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3))
    let ρ₄ : ℝ := 2 * Real.arctan
      (iglooNum4 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) /
        iglooDen4 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3))
    belcastroHullProduct (genIglooPattern (Real.pi / 3) (Real.pi / 3) hα hβ hαβ)
        ![ρ₁, Real.pi / 3, Real.pi / 3, ρ₄, Real.pi / 3, Real.pi / 3] = 1 ∧
      Real.cos (ρ₄ / 2) ≠ 0 ∧
      iglooDen4Paper (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) ≠ 0 ∧
      Real.tan (ρ₄ / 2) ≠
        iglooNum4Paper (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) /
          iglooDen4Paper (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
  intro hα hβ hαβ ρ₁ ρ₄
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have h2pi3 : Real.pi / 3 + Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have h4pi3 : 2 * (Real.pi / 3 + Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
  have hpi6 : Real.pi / 3 / 2 = Real.pi / 6 := by ring
  have hden4 : iglooDen4 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) = 15 / 16 := by
    rw [iglooDen4_def, Real.sin_pi_div_three, Real.cos_pi_div_three]
    linear_combination (5 / 16 : ℝ) * hs3
  have hnum4 : iglooNum4 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) =
      -(5 * Real.sqrt 3 / 32) := by
    rw [iglooNum4_def, h4pi3, h2pi3, hpi6, Real.sin_add_pi, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_six]
    linear_combination -(3 / 64 * Real.sqrt 3) * hs3
  have hden1 : iglooDen1 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) = -(15 / 16) := by
    have hflip : Real.pi - Real.pi / 3 - Real.pi / 3 = Real.pi / 3 := by ring
    have hd := iglooDen4_eq_neg_iglooDen1_flip (Real.pi / 3) (Real.pi / 3)
      (Real.pi / 3) (Real.pi / 3)
    rw [hflip, hden4] at hd; linarith
  have hden4p : iglooDen4Paper (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) =
      27 / 128 := by
    rw [iglooDen4Paper_def, Real.sin_pi_div_three, Real.cos_pi_div_three]
    have h3 : (Real.sqrt 3 / 2) ^ 4 = 9 / 16 := by
      have : Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      rw [div_pow, this, hs3]; norm_num
    linear_combination (3 / 8 : ℝ) * h3
  have hnum4p : iglooNum4Paper (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) =
      -(17 * Real.sqrt 3 / 64) - 21 / 256 := by
    rw [iglooNum4Paper_def, h4pi3, h2pi3, hpi6, Real.sin_add_pi, Real.sin_pi_sub, Real.cos_pi_sub,
      Real.sin_pi_div_three, Real.cos_pi_div_three, Real.sin_pi_div_six]
    have h33 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3]
    have h34 : Real.sqrt 3 ^ 4 = 9 := by
      calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
        _ = 9 := by rw [hs3]; norm_num
    ring_nf
    rw [h34, h33, hs3]
    ring
  have hden1_ne : iglooDen1 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) ≠ 0 := by
    rw [hden1]; norm_num
  have hden4_ne : iglooDen4 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) ≠ 0 := by
    rw [hden4]; norm_num
  have hcos1 : Real.cos (ρ₁ / 2) ≠ 0 := by
    dsimp [ρ₁]; rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; exact (Real.cos_arctan_pos _).ne'
  have hcos4 : Real.cos (ρ₄ / 2) ≠ 0 := by
    dsimp [ρ₄]; rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; exact (Real.cos_arctan_pos _).ne'
  have htan1 : Real.tan (ρ₁ / 2) =
      iglooNum1 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) /
        iglooDen1 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
    dsimp [ρ₁]; rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
  have htan4 : Real.tan (ρ₄ / 2) =
      iglooNum4 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) /
        iglooDen4 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
    dsimp [ρ₄]; rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
  have heq1 : Real.cos (ρ₁ / 2) *
      iglooNum1 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) =
      Real.sin (ρ₁ / 2) *
        iglooDen1 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos1 hden1_ne] at htan1; linarith
  have heq4 : Real.cos (ρ₄ / 2) *
      iglooNum4 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) =
      Real.sin (ρ₄ / 2) *
        iglooDen4 (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) := by
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos4 hden4_ne] at htan4; linarith
  refine ⟨belcastroHullProduct_genIglooPattern_eq_one_of_eqs hα hβ hαβ heq1 heq4
    (Or.inr hden1_ne), hcos4, by rw [hden4p]; norm_num, ?_⟩
  rw [htan4, hnum4, hden4, hnum4p, hden4p]
  intro hEq
  linarith

private lemma abs_mul_le_one_of_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]

private lemma iglooDen4_lower_bound {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < Real.pi) :
    ∃ r > 0, r ≤ Real.pi / 4 ∧
      ∃ c > 0, ∀ ρ₂ ρ₃ : ℝ, ρ₂ ∈ Set.Ioo 0 r → ρ₃ ∈ Set.Ioo 0 r →
        c * (Real.sin ρ₂ + Real.sin ρ₃) ≤ iglooDen4 α β ρ₂ ρ₃ := by
  have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsab : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hαβ
  let r : ℝ := min (Real.pi / 4) (Real.sin (α + β) / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le : r ≤ Real.pi / 4 := min_le_left _ _
  let c : ℝ := min (Real.sin α / 2) (Real.sin (α + β) / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨r, hr_pos, hr_le, c, hc_pos, fun ρ₂ ρ₃ h2 h3 ↦ ?_⟩
  have h2_le : ρ₂ < Real.pi / 4 := lt_of_lt_of_le h2.2 hr_le
  have h3_le : ρ₃ < Real.pi / 4 := lt_of_lt_of_le h3.2 hr_le
  have hs2 : 0 < Real.sin ρ₂ := Real.sin_pos_of_pos_of_lt_pi h2.1 (by linarith [Real.pi_pos])
  have hs3 : 0 < Real.sin ρ₃ := Real.sin_pos_of_pos_of_lt_pi h3.1 (by linarith [Real.pi_pos])
  have hc3_ge : (1 / 2 : ℝ) ≤ Real.cos ρ₃ := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h3.1.le (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have h1sub : 1 - Real.cos ρ₂ ≤ ρ₂ := by
    have hsin_h : Real.sin (ρ₂ / 2) ≤ ρ₂ / 2 := Real.sin_le (by linarith [h2.1])
    have hsin_h0 : 0 ≤ Real.sin (ρ₂ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h2.1]) (by linarith [Real.pi_pos])
    have hsin_le1 : Real.sin (ρ₂ / 2) ≤ 1 := Real.sin_le_one _
    have hcos : 1 - Real.cos ρ₂ = 2 * Real.sin (ρ₂ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (ρ₂ / 2)
      have hsc := Real.cos_sq_add_sin_sq (ρ₂ / 2)
      rw [show 2 * (ρ₂ / 2) = ρ₂ by ring] at h
      linarith
    rw [hcos]
    nlinarith
  have hcoeff2 : Real.sin (α + β) / 2 ≤
      Real.sin α * Real.cos β * Real.cos ρ₂ + Real.cos α * Real.sin β := by
    have hid : Real.sin α * Real.cos β * Real.cos ρ₂ + Real.cos α * Real.sin β =
        Real.sin (α + β) - Real.sin α * Real.cos β * (1 - Real.cos ρ₂) := by
      rw [Real.sin_add]; ring
    rw [hid]
    have hbound : |Real.sin α * Real.cos β| ≤ 1 :=
      abs_mul_le_one_of_le (Real.abs_sin_le_one α) (Real.abs_cos_le_one β)
    have h1sub_nn : 0 ≤ 1 - Real.cos ρ₂ := by linarith [Real.cos_le_one ρ₂]
    have hprod : Real.sin α * Real.cos β * (1 - Real.cos ρ₂) ≤ 1 - Real.cos ρ₂ := by
      have hle : Real.sin α * Real.cos β ≤ 1 := (abs_le.mp hbound).2
      nlinarith
    have h2_lt : ρ₂ < Real.sin (α + β) / 2 := lt_of_lt_of_le h2.2 (min_le_right _ _)
    linarith
  rw [iglooDen4_def]
  have ht1 : c * Real.sin ρ₂ ≤ Real.sin α * Real.sin ρ₂ * Real.cos ρ₃ := by
    have hle1 : c * Real.sin ρ₂ ≤ (Real.sin α / 2) * Real.sin ρ₂ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hs2.le
    have hle2 : (Real.sin α / 2) * Real.sin ρ₂ ≤ Real.sin α * Real.sin ρ₂ * Real.cos ρ₃ := by
      nlinarith [mul_pos hsa hs2]
    linarith
  have ht2 : c * Real.sin ρ₃ ≤
      (Real.sin α * Real.cos β * Real.cos ρ₂ + Real.cos α * Real.sin β) * Real.sin ρ₃ := by
    have hc_le : c ≤ Real.sin (α + β) / 2 := min_le_right _ _
    nlinarith
  linarith

private lemma abs_iglooNum4_le {α β ρ₂ ρ₃ : ℝ}
    (h2 : ρ₂ ∈ Set.Ioo 0 (Real.pi / 4)) (h3 : ρ₃ ∈ Set.Ioo 0 (Real.pi / 4)) :
    |iglooNum4 α β ρ₂ ρ₃| ≤
      4 * (Real.sin ρ₂ + Real.sin ρ₃) * max ρ₂ ρ₃ := by
  have hs2 : 0 ≤ Real.sin ρ₂ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h2.1.le (by linarith [h2.2, Real.pi_pos])
  have hs3 : 0 ≤ Real.sin ρ₃ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h3.1.le (by linarith [h3.2, Real.pi_pos])
  have h2m : ρ₂ ≤ max ρ₂ ρ₃ := le_max_left _ _
  have h3m : ρ₃ ≤ max ρ₂ ρ₃ := le_max_right _ _
  have hsin_h2 : Real.sin (ρ₂ / 2) ^ 2 ≤ Real.sin ρ₂ * ρ₂ := by
    have hc2 : (1 / 2 : ℝ) ≤ Real.cos (ρ₂ / 2) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [h2.1]) (by linarith [Real.pi_pos])
        (by linarith [h2.2, Real.pi_pos])
    have hs2h : 0 ≤ Real.sin (ρ₂ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h2.1]) (by linarith [h2.2, Real.pi_pos])
    have hs2h_le : Real.sin (ρ₂ / 2) ≤ ρ₂ / 2 := Real.sin_le (by linarith [h2.1])
    have h2mul : Real.sin ρ₂ = 2 * Real.sin (ρ₂ / 2) * Real.cos (ρ₂ / 2) := by
      simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (ρ₂ / 2)
    rw [h2mul]
    nlinarith
  have hsin_h3 : Real.sin (ρ₃ / 2) ^ 2 ≤ Real.sin ρ₃ * ρ₃ := by
    have hc3 : (1 / 2 : ℝ) ≤ Real.cos (ρ₃ / 2) := by
      rw [← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [h3.1]) (by linarith [Real.pi_pos])
        (by linarith [h3.2, Real.pi_pos])
    have hs3h : 0 ≤ Real.sin (ρ₃ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h3.1]) (by linarith [h3.2, Real.pi_pos])
    have hs3h_le : Real.sin (ρ₃ / 2) ≤ ρ₃ / 2 := Real.sin_le (by linarith [h3.1])
    have h3mul : Real.sin ρ₃ = 2 * Real.sin (ρ₃ / 2) * Real.cos (ρ₃ / 2) := by
      simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (ρ₃ / 2)
    rw [h3mul]
    nlinarith
  have h1c2 : |Real.cos ρ₂ - 1| = 2 * Real.sin (ρ₂ / 2) ^ 2 := by
    have h := Real.cos_two_mul' (ρ₂ / 2)
    have hsc := Real.cos_sq_add_sin_sq (ρ₂ / 2)
    rw [show 2 * (ρ₂ / 2) = ρ₂ by ring] at h
    have hsub : Real.cos ρ₂ - 1 = -(2 * Real.sin (ρ₂ / 2) ^ 2) := by linarith
    rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
  have ht1 : |Real.cos α ^ 2 * Real.sin (2 * (α + β)) * Real.sin (ρ₃ / 2) ^ 2| ≤
      Real.sin (ρ₃ / 2) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos α)),
      abs_of_nonneg (sq_nonneg (Real.sin (ρ₃ / 2)))]
    have hca : Real.cos α ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp (Real.abs_cos_le_one α)]
    have hprod : Real.cos α ^ 2 * |Real.sin (2 * (α + β))| ≤ 1 := by
      nlinarith [Real.abs_sin_le_one (2 * (α + β)), abs_nonneg (Real.sin (2 * (α + β))),
        sq_nonneg (Real.cos α)]
    nlinarith [sq_nonneg (Real.sin (ρ₃ / 2))]
  have ht2 : |Real.sin α * Real.cos (α + β) *
      (2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 +
        Real.sin ρ₂ * Real.sin ρ₃)| ≤
      2 * Real.sin (ρ₃ / 2) ^ 2 + Real.sin ρ₂ * Real.sin ρ₃ := by
    have hfac : |Real.sin α * Real.cos (α + β)| ≤ 1 :=
      abs_mul_le_one_of_le (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    have hin : |2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 +
        Real.sin ρ₂ * Real.sin ρ₃| ≤
        2 * Real.sin (ρ₃ / 2) ^ 2 + Real.sin ρ₂ * Real.sin ρ₃ := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · have h1 : |Real.sin α * Real.sin (α + β) * Real.cos ρ₂| ≤ 1 :=
          abs_mul_le_one_of_le
            (abs_mul_le_one_of_le (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))
            (Real.abs_cos_le_one _)
        have hrw : 2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 =
            (Real.sin α * Real.sin (α + β) * Real.cos ρ₂) * (2 * Real.sin (ρ₃ / 2) ^ 2) := by
          ring
        rw [hrw, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sin (ρ₃ / 2) ^ 2)]
        nlinarith [sq_nonneg (Real.sin (ρ₃ / 2))]
      · rw [abs_of_nonneg (mul_nonneg hs2 hs3)]
    rw [abs_mul]
    nlinarith [abs_nonneg (Real.sin α * Real.cos (α + β)),
      sq_nonneg (Real.sin (ρ₃ / 2)), mul_nonneg hs2 hs3]
  have ht3 : |Real.sin α * Real.cos α * (Real.cos ρ₂ - 1) *
      (Real.cos (α + β) ^ 2 * Real.cos ρ₃ + Real.sin (α + β) ^ 2)| ≤
      2 * Real.sin (ρ₂ / 2) ^ 2 := by
    have hfac1 : |Real.sin α * Real.cos α| ≤ 1 :=
      abs_mul_le_one_of_le (Real.abs_sin_le_one _) (Real.abs_cos_le_one _)
    have hfac2 : |Real.cos (α + β) ^ 2 * Real.cos ρ₃ + Real.sin (α + β) ^ 2| ≤ 1 := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.cos (α + β))),
        abs_of_nonneg (sq_nonneg (Real.sin (α + β)))]
      have hsc := Real.cos_sq_add_sin_sq (α + β)
      nlinarith [Real.abs_cos_le_one ρ₃, sq_nonneg (Real.cos (α + β))]
    rw [abs_mul, abs_mul, h1c2]
    have hprod : |Real.sin α * Real.cos α| * (2 * Real.sin (ρ₂ / 2) ^ 2) ≤
        2 * Real.sin (ρ₂ / 2) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin (ρ₂ / 2))]
    nlinarith [abs_nonneg (Real.sin α * Real.cos α), sq_nonneg (Real.sin (ρ₂ / 2)),
      abs_nonneg (Real.cos (α + β) ^ 2 * Real.cos ρ₃ + Real.sin (α + β) ^ 2)]
  have hs3_le : Real.sin ρ₃ ≤ ρ₃ := Real.sin_le h3.1.le
  rw [iglooNum4_def]
  have htri : |Real.cos α ^ 2 * Real.sin (2 * (α + β)) * Real.sin (ρ₃ / 2) ^ 2 +
      Real.sin α * Real.cos (α + β) *
        (2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 +
          Real.sin ρ₂ * Real.sin ρ₃) -
      Real.sin α * Real.cos α * (Real.cos ρ₂ - 1) *
        (Real.cos (α + β) ^ 2 * Real.cos ρ₃ + Real.sin (α + β) ^ 2)| ≤
      3 * Real.sin (ρ₃ / 2) ^ 2 + Real.sin ρ₂ * Real.sin ρ₃ + 2 * Real.sin (ρ₂ / 2) ^ 2 := by
    have hsub := abs_sub (Real.cos α ^ 2 * Real.sin (2 * (α + β)) * Real.sin (ρ₃ / 2) ^ 2 +
      Real.sin α * Real.cos (α + β) *
        (2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 +
          Real.sin ρ₂ * Real.sin ρ₃))
      (Real.sin α * Real.cos α * (Real.cos ρ₂ - 1) *
        (Real.cos (α + β) ^ 2 * Real.cos ρ₃ + Real.sin (α + β) ^ 2))
    have hadd := abs_add_le (Real.cos α ^ 2 * Real.sin (2 * (α + β)) * Real.sin (ρ₃ / 2) ^ 2)
      (Real.sin α * Real.cos (α + β) *
        (2 * Real.sin α * Real.sin (α + β) * Real.cos ρ₂ * Real.sin (ρ₃ / 2) ^ 2 +
          Real.sin ρ₂ * Real.sin ρ₃))
    linarith
  nlinarith

/-- **2-DOF realizability in Theorem `thm:iglooconfig`**: for every generalized igloo
`I_{α,β}` (`0 < α`, `0 < β`, `α + β < π`), there exists `ε > 0` such that every independent pair
`(ρ₂, ρ₃) ∈ (0, ε) × (0, ε)` determines unique angles `ρ₁`, `ρ₄` via `eq:iglooconfig1` and
repaired `eq:iglooconfig2` realizing a genuine non-self-intersecting rigid folded state in
`InConfigSpace (genIglooPattern α β)`. -/
theorem exists_genIgloo_twoDOF_inConfigSpace {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) :
    ∃ ε > 0, ∀ ρ₂ ∈ Set.Ioo 0 ε, ∀ ρ₃ ∈ Set.Ioo 0 ε,
      iglooDen1 α β ρ₂ ρ₃ ≠ 0 ∧ iglooDen4 α β ρ₂ ρ₃ ≠ 0 ∧
      let ρ₁ := 2 * Real.arctan (iglooNum1 α β ρ₂ ρ₃ / iglooDen1 α β ρ₂ ρ₃)
      let ρ₄ := 2 * Real.arctan (iglooNum4 α β ρ₂ ρ₃ / iglooDen4 α β ρ₂ ρ₃)
      InConfigSpace (genIglooPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] := by
  obtain ⟨δ, hδ_pos, _, hreal⟩ := exists_pos_inConfigSpace_of_sectorAngle_lt_pi
    (genIglooPattern α β hα hβ hαβ) (genIglooPattern_sectorAngle_lt_pi α β hα hβ hαβ)
  obtain ⟨r4, hr4_pos, hr4_le, c4, hc4_pos, hden4_lb⟩ := iglooDen4_lower_bound hα hβ hαβ
  have hγ : 0 < Real.pi - α - β := by linarith
  have hγβ : (Real.pi - α - β) + β < Real.pi := by linarith
  obtain ⟨r1, hr1_pos, hr1_le, c1, hc1_pos, hden1_lb⟩ := iglooDen4_lower_bound hγ hβ hγβ
  let ε : ℝ := min (min r4 r1) (min (δ / 2) (min (c4 * δ / 16) (c1 * δ / 16)))
  have hε_pos : 0 < ε := lt_min (lt_min hr4_pos hr1_pos)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨ε, hε_pos, fun ρ₂ h2 ρ₃ h3 ↦ ?_⟩
  have h2_r4 : ρ₂ ∈ Set.Ioo 0 r4 := ⟨h2.1, lt_of_lt_of_le h2.2
    (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  have h3_r4 : ρ₃ ∈ Set.Ioo 0 r4 := ⟨h3.1, lt_of_lt_of_le h3.2
    (le_trans (min_le_left _ _) (min_le_left _ _))⟩
  have h2_r1 : ρ₂ ∈ Set.Ioo 0 r1 := ⟨h2.1, lt_of_lt_of_le h2.2
    (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  have h3_r1 : ρ₃ ∈ Set.Ioo 0 r1 := ⟨h3.1, lt_of_lt_of_le h3.2
    (le_trans (min_le_left _ _) (min_le_right _ _))⟩
  have h2_pi4 : ρ₂ ∈ Set.Ioo 0 (Real.pi / 4) := ⟨h2.1, lt_of_lt_of_le h2_r4.2 hr4_le⟩
  have h3_pi4 : ρ₃ ∈ Set.Ioo 0 (Real.pi / 4) := ⟨h3.1, lt_of_lt_of_le h3_r4.2 hr4_le⟩
  have hs_pos : 0 < Real.sin ρ₂ + Real.sin ρ₃ := add_pos
    (Real.sin_pos_of_pos_of_lt_pi h2.1 (by linarith [h2_pi4.2, Real.pi_pos]))
    (Real.sin_pos_of_pos_of_lt_pi h3.1 (by linarith [h3_pi4.2, Real.pi_pos]))
  have hd4_ge : c4 * (Real.sin ρ₂ + Real.sin ρ₃) ≤ iglooDen4 α β ρ₂ ρ₃ :=
    hden4_lb ρ₂ ρ₃ h2_r4 h3_r4
  have hd4_pos : 0 < iglooDen4 α β ρ₂ ρ₃ := lt_of_lt_of_le (mul_pos hc4_pos hs_pos) hd4_ge
  have hd1_flip_ge : c1 * (Real.sin ρ₃ + Real.sin ρ₂) ≤
      iglooDen4 (Real.pi - α - β) β ρ₃ ρ₂ := hden1_lb ρ₃ ρ₂ h3_r1 h2_r1
  have hden1_eq : iglooDen1 α β ρ₂ ρ₃ = -iglooDen4 (Real.pi - α - β) β ρ₃ ρ₂ := by
    have h := iglooDen4_eq_neg_iglooDen1_flip (Real.pi - α - β) β ρ₃ ρ₂
    have hf : Real.pi - (Real.pi - α - β) - β = α := by ring
    rw [hf] at h; linarith
  have hnum1_eq : iglooNum1 α β ρ₂ ρ₃ = -iglooNum4 (Real.pi - α - β) β ρ₃ ρ₂ := by
    have h := iglooNum4_eq_neg_iglooNum1_flip (Real.pi - α - β) β ρ₃ ρ₂
    have hf : Real.pi - (Real.pi - α - β) - β = α := by ring
    rw [hf] at h; linarith
  have hd1_neg : iglooDen1 α β ρ₂ ρ₃ < 0 := by
    rw [hden1_eq]
    have : 0 < c1 * (Real.sin ρ₃ + Real.sin ρ₂) := mul_pos hc1_pos (by linarith)
    linarith
  refine ⟨hd1_neg.ne, hd4_pos.ne', ?_⟩
  intro ρ₁ ρ₄
  have hcos1 : Real.cos (ρ₁ / 2) ≠ 0 := by
    dsimp [ρ₁]; rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; exact (Real.cos_arctan_pos _).ne'
  have hcos4 : Real.cos (ρ₄ / 2) ≠ 0 := by
    dsimp [ρ₄]; rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; exact (Real.cos_arctan_pos _).ne'
  have heq1 : Real.cos (ρ₁ / 2) * iglooNum1 α β ρ₂ ρ₃ =
      Real.sin (ρ₁ / 2) * iglooDen1 α β ρ₂ ρ₃ := by
    have ht : Real.tan (ρ₁ / 2) = iglooNum1 α β ρ₂ ρ₃ / iglooDen1 α β ρ₂ ρ₃ := by
      dsimp [ρ₁]; rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos1 hd1_neg.ne] at ht; linarith
  have heq4 : Real.cos (ρ₄ / 2) * iglooNum4 α β ρ₂ ρ₃ =
      Real.sin (ρ₄ / 2) * iglooDen4 α β ρ₂ ρ₃ := by
    have ht : Real.tan (ρ₄ / 2) = iglooNum4 α β ρ₂ ρ₃ / iglooDen4 α β ρ₂ ρ₃ := by
      dsimp [ρ₄]; rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
    rw [Real.tan_eq_sin_div_cos, div_eq_div_iff hcos4 hd4_pos.ne'] at ht; linarith
  have hB := belcastroHullProduct_genIglooPattern_eq_one_of_eqs hα hβ hαβ heq1 heq4
    (Or.inr hd1_neg.ne)
  have hmax_lt : max ρ₂ ρ₃ < ε := max_lt h2.2 h3.2
  have hρ4_lt : |ρ₄| < δ := by
    have hnum := abs_iglooNum4_le (α := α) (β := β) h2_pi4 h3_pi4
    have hrat : |iglooNum4 α β ρ₂ ρ₃ / iglooDen4 α β ρ₂ ρ₃| < δ / 2 := by
      rw [abs_div, abs_of_pos hd4_pos, div_lt_iff₀ hd4_pos]
      have hmax_c4 : max ρ₂ ρ₃ < c4 * δ / 16 := lt_of_lt_of_le hmax_lt
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      have h1 : 4 * (Real.sin ρ₂ + Real.sin ρ₃) * max ρ₂ ρ₃ <
          4 * (Real.sin ρ₂ + Real.sin ρ₃) * (c4 * δ / 16) :=
        mul_lt_mul_of_pos_left hmax_c4 (by positivity)
      have h2' : 4 * (Real.sin ρ₂ + Real.sin ρ₃) * (c4 * δ / 16) =
          (δ / 2) * (c4 * (Real.sin ρ₂ + Real.sin ρ₃) / 2) := by ring
      nlinarith
    dsimp [ρ₄]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_arctan_le_abs (x := iglooNum4 α β ρ₂ ρ₃ / iglooDen4 α β ρ₂ ρ₃)]
  have hρ1_lt : |ρ₁| < δ := by
    have hnum := abs_iglooNum4_le (α := Real.pi - α - β) (β := β) h3_pi4 h2_pi4
    have hd1_pos : 0 < iglooDen4 (Real.pi - α - β) β ρ₃ ρ₂ := by linarith
    have hrat : |iglooNum1 α β ρ₂ ρ₃ / iglooDen1 α β ρ₂ ρ₃| < δ / 2 := by
      rw [hnum1_eq, hden1_eq, neg_div_neg_eq, abs_div, abs_of_pos hd1_pos, div_lt_iff₀ hd1_pos]
      have hmax_c1 : max ρ₃ ρ₂ < c1 * δ / 16 := by
        rw [max_comm]
        exact lt_of_lt_of_le hmax_lt
          (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      have h1 : 4 * (Real.sin ρ₃ + Real.sin ρ₂) * max ρ₃ ρ₂ <
          4 * (Real.sin ρ₃ + Real.sin ρ₂) * (c1 * δ / 16) :=
        mul_lt_mul_of_pos_left hmax_c1 (by linarith)
      have h2' : 4 * (Real.sin ρ₃ + Real.sin ρ₂) * (c1 * δ / 16) =
          (δ / 2) * (c1 * (Real.sin ρ₃ + Real.sin ρ₂) / 2) := by ring
      nlinarith
    dsimp [ρ₁]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.abs_arctan_le_abs (x := iglooNum1 α β ρ₂ ρ₃ / iglooDen1 α β ρ₂ ρ₃)]
  have hρ2_lt : |ρ₂| < δ := by
    rw [abs_of_pos h2.1]
    have : ε ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [h2.2]
  have hρ3_lt : |ρ₃| < δ := by
    rw [abs_of_pos h3.1]
    have : ε ≤ δ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith [h3.2]
  refine hreal ![ρ₁, ρ₂, ρ₃, ρ₄, ρ₃, ρ₂] (fun i ↦ ?_) hB
  fin_cases i <;> simp [hρ1_lt, hρ2_lt, hρ3_lt, hρ4_lt]

end Papers.arxiv_2108_12483
