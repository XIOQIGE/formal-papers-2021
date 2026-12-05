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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Pair `(112234)` Rigid Folding Equations and Swap Symmetry for `G₆₀`

Formalizes the algebraic folding equations and swap symmetry for the two-pair `(112234)` mode on
the all-`60°` degree-6 single-vertex crease pattern `g60Pattern` (`arXiv:2108.12483v2`,
Section 4.5, under standard Lean axioms):

1. **Exact `SO(3)` split and folding equations (`thm:112234`)**: proves `twoPair_matrix_eq_iff`
   (`eq:2pair6`), derives Equations `eq:2pair4` (`twoPair_eq_four`), `eq:2pair5`
   (`twoPair_eq_five`), and `eq:2pair3` (`twoPair_eq_three`), and combines them in `thm_112234`.
2. **Configuration-space swap symmetry**: proves `twoPair_belcastroHullProduct_swap_iff` and
   `twoPair_inConfigSpace_swap_iff` (exchanging `ρ₁ ↔ ρ₂` and `ρ₃ ↔ ρ₄`).
3. **Proof-display errata counterexamples**: proves `twoPair_eq_one_paper_rhs_ne` and
   `twoPair_eq_two_paper_rhs_ne` for the intermediate display typos in `eq:2pair1` and `eq:2pair2`.

(The 1-DOF non-self-intersecting rigid folding existence proof is in
`Papers/arxiv_2108_12483/TwoPairExistence.lean`.)

## Main declarations

- `Papers.arxiv_2108_12483.belcastroHullProduct_g60Pattern`, `creaseRotProduct_g60Pattern`,
  `xyVec_two_pi_div_three`, `xyVec_pi`.
- `Papers.arxiv_2108_12483.twoPair_matrix_eq_iff`, `twoPair_matrix_eq`, `twoPair_eq_four`,
  `twoPair_eq_five`, `twoPair_cutCrease_dotProduct_eq`, `twoPair_eq_three`, `thm_112234`.
- `Papers.arxiv_2108_12483.twoPair_belcastroHullProduct_swap_iff`,
  `twoPair_inConfigSpace_swap_iff`.
- `Papers.arxiv_2108_12483.twoPair_eq_one_paper_rhs_ne`, `twoPair_eq_two_paper_rhs_ne`.

## Source correspondence

Section 4.5 of `FHR-degree-6-origami-2.tex` (`arXiv:2108.12483v2`,
``): ``, ``, ``,
``, ``.

## Formalization Notes

In the proof of `` (`arXiv:2108.12483v2`, lines 498--505), display equation
`` reverses the `R_z(π/3)` and `R_x(ρ₁)` factors (`twoPair_eq_one_paper_rhs_ne`),
and `` reverses crease order and writes `R_z(-π/2)` instead of `R_z(-π/3)`
(`twoPair_eq_two_paper_rhs_ne`); the resulting Equation `` in ``
is unaffected and holds verbatim (`twoPair_eq_three`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2108_12483

open scoped Matrix

/-! ### 1. `SO(3)` order-reversal involution, dot-product invariance, and `G₆₀` products -/

private def diagY : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, -1, 1]

private lemma diagY_mul_self : diagY * diagY = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagY]

private lemma diagY_transpose : diagYᵀ = diagY := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagY]

private lemma det_diagY : Matrix.det diagY = -1 := by
  simp [diagY, Fin.prod_univ_three]

/-- Order-reversing involution `Q ↦ J Qᵀ J` (`J = diag(1, -1, 1)`) on `SO(3)`, which fixes every
`rotX θ` and `rotZ θ` while reversing multiplication order. -/
private noncomputable def revSO3 (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨diagY * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * diagY, by
    refine ⟨?_, ?_⟩
    · change diagY * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * diagY ∈ Matrix.orthogonalGroup (Fin 3) ℝ
      rw [Matrix.mem_orthogonalGroup_iff]
      have hQQ : (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 := Q.2.1.1
      calc (diagY * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * diagY) *
            (diagY * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * diagY)ᵀ
          = diagY * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (diagY * diagY) *
              (Q : Matrix (Fin 3) (Fin 3) ℝ) * diagY := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, diagY_transpose, mul_assoc]
        _ = 1 := by
            rw [diagY_mul_self, mul_one, mul_assoc diagY, hQQ, mul_one, diagY_mul_self]
    · have hdet : (Q : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := Q.2.2
      simp [Matrix.det_mul, Matrix.det_transpose, det_diagY, hdet]⟩

private lemma revSO3_mul (A B : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    revSO3 (A * B) = revSO3 B * revSO3 A := by
  apply Subtype.ext
  simp only [revSO3, Submonoid.coe_mul, Matrix.transpose_mul]
  calc diagY * ((B : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ) * diagY
      = diagY * (B : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * 1 *
          (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * diagY := by simp [mul_assoc]
    _ = (diagY * (B : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * diagY) *
          (diagY * (A : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * diagY) := by
        rw [← diagY_mul_self]; simp only [mul_assoc]

private lemma revSO3_involutive (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    revSO3 (revSO3 Q) = Q := by
  apply Subtype.ext
  simp only [revSO3, Matrix.transpose_mul, Matrix.transpose_transpose, diagY_transpose]
  calc diagY * (diagY * ((Q : Matrix (Fin 3) (Fin 3) ℝ) * diagY)) * diagY
      = (diagY * diagY) * (Q : Matrix (Fin 3) (Fin 3) ℝ) * (diagY * diagY) := by
        simp only [mul_assoc]
    _ = Q := by rw [diagY_mul_self, one_mul, mul_one]

private lemma revSO3_rotX (θ : ℝ) : revSO3 (rotX θ) = rotX θ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [revSO3, diagY, Matrix.mul_apply, Fin.sum_univ_three]

private lemma revSO3_rotZ (θ : ℝ) : revSO3 (rotZ θ) = rotZ θ := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [revSO3, diagY, Matrix.mul_apply, Fin.sum_univ_three]

/-- Every `Q ∈ SO(3)` preserves the standard dot product on `Fin 3 → ℝ`. -/
private lemma dotProduct_so3_mulVec (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : Fin 3 → ℝ) :
    dotProduct ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u)
      ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) = dotProduct u v := by
  have hQTQ : (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ) = 1 := Q.2.1.1
  have hvec : (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u = u ᵥ* (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ := by
    simpa using Matrix.mulVec_transpose (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ u
  calc dotProduct ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v)
      = ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) ᵥ* (Q : Matrix (Fin 3) (Fin 3) ℝ) ⬝ᵥ v :=
        Matrix.dotProduct_mulVec _ _ _
    _ = (u ᵥ* ((Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (Q : Matrix (Fin 3) (Fin 3) ℝ))) ⬝ᵥ v := by
        rw [hvec, Matrix.vecMul_vecMul]
    _ = dotProduct u v := by rw [hQTQ, Matrix.vecMul_one]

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

/-- Explicit six-factor expansion of `belcastroHullProduct g60Pattern ρ`. -/
theorem belcastroHullProduct_g60Pattern (ρ : Fin 6 → ℝ) :
    belcastroHullProduct g60Pattern ρ =
      rotX (ρ 0) * rotZ (Real.pi / 3) * (rotX (ρ 1) * rotZ (Real.pi / 3)) *
        (rotX (ρ 2) * rotZ (Real.pi / 3)) * (rotX (ρ 3) * rotZ (Real.pi / 3)) *
        (rotX (ρ 4) * rotZ (Real.pi / 3)) * (rotX (ρ 5) * rotZ (Real.pi / 3)) := by
  rw [belcastroHullProduct_def]
  simp [List.ofFn_succ, mul_assoc]

/-- Explicit six-factor expansion of `creaseRotProduct g60Pattern ρ`. -/
theorem creaseRotProduct_g60Pattern (ρ : Fin 6 → ℝ) :
    creaseRotProduct g60Pattern ρ =
      creaseRot 0 (ρ 0) * creaseRot (Real.pi / 3) (ρ 1) *
        creaseRot (2 * Real.pi / 3) (ρ 2) * creaseRot Real.pi (ρ 3) *
        creaseRot (4 * Real.pi / 3) (ρ 4) * creaseRot (5 * Real.pi / 3) (ρ 5) := by
  rw [creaseRotProduct_def]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    creaseAngle_g60Pattern, Fin.val_zero, Fin.val_succ]
  have h1 : ((0 + 1 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 := by norm_num
  have h2 : ((0 + 1 + 1 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi / 3 := by push_cast; ring
  have h3 : ((0 + 1 + 1 + 1 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi := by push_cast; ring
  have h4 : ((0 + 1 + 1 + 1 + 1 : ℕ) : ℝ) * (Real.pi / 3) = 4 * Real.pi / 3 := by
    push_cast; ring
  have h5 : ((0 + 1 + 1 + 1 + 1 + 1 : ℕ) : ℝ) * (Real.pi / 3) = 5 * Real.pi / 3 := by
    push_cast; ring
  rw [Nat.cast_zero, zero_mul, h1, h2, h3, h4, h5]
  simp only [mul_assoc]
  rfl

/-- Explicit coordinates `![-1 / 2, √3 / 2, 0]` of the crease direction `xyVec (2π / 3)`. -/
theorem xyVec_two_pi_div_three :
    xyVec (2 * Real.pi / 3) = ![-1 / 2, Real.sqrt 3 / 2, 0] := by
  have hangle : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  ext i; fin_cases i
  · simp [hangle, Real.cos_pi_sub]; ring
  · simp [hangle, Real.sin_pi_sub]
  · simp

/-- Explicit coordinates `![-1, 0, 0]` of the crease direction `xyVec π`. -/
theorem xyVec_pi : xyVec Real.pi = ![-1, 0, 0] := by
  ext i; fin_cases i <;> simp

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

private lemma cos_four_pi_div_three : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]
  ring

private lemma sin_four_pi_div_three : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]

private lemma cos_five_pi_div_three : Real.cos (5 * Real.pi / 3) = 1 / 2 := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_five_pi_div_three : Real.sin (5 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub,
    Real.sin_pi_div_three]

/-! ### 2. Section 4.5: Two-pair `(112234)` rigid folding equations and symmetries -/

/-- Exact equivalence between `belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1`
and the six-factor split identity (`eq:2pair6`). -/
theorem twoPair_matrix_eq_iff (ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1 ↔
      rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₂ * rotZ (Real.pi / 3) *
          rotX ρ₂ * rotZ (Real.pi / 3) =
        rotZ (-Real.pi / 3) * rotX (-ρ₄) * rotZ (-Real.pi / 3) *
          rotX (-ρ₁) * rotZ (-Real.pi / 3) * rotX (-ρ₁) := by
  rw [belcastroHullProduct_g60Pattern]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hneg : -Real.pi / 3 = -(Real.pi / 3) := by ring
  rw [hneg]
  let A₁ := rotX ρ₁ * rotZ (Real.pi / 3) * (rotX ρ₁ * rotZ (Real.pi / 3))
  let M := (rotX ρ₂ * rotZ (Real.pi / 3)) * (rotX ρ₂ * rotZ (Real.pi / 3)) *
    (rotX ρ₃ * rotZ (Real.pi / 3))
  let A₄ := rotX ρ₄ * rotZ (Real.pi / 3)
  have hlhs : rotX ρ₁ * rotZ (Real.pi / 3) * (rotX ρ₁ * rotZ (Real.pi / 3)) *
      (rotX ρ₂ * rotZ (Real.pi / 3)) * (rotX ρ₂ * rotZ (Real.pi / 3)) *
      (rotX ρ₃ * rotZ (Real.pi / 3)) * (rotX ρ₄ * rotZ (Real.pi / 3)) = A₁ * M * A₄ := by
    simp only [A₁, M, A₄, mul_assoc]
  rw [hlhs]
  have hiso : A₁ * M * A₄ = 1 ↔ M = A₁⁻¹ * A₄⁻¹ := by
    constructor <;> intro h
    · calc M = A₁⁻¹ * (A₁ * M * A₄) * A₄⁻¹ := by group
        _ = A₁⁻¹ * 1 * A₄⁻¹ := by rw [h]
        _ = A₁⁻¹ * A₄⁻¹ := by group
    · rw [h]; group
  rw [hiso]
  have hrev_iff : M = A₁⁻¹ * A₄⁻¹ ↔ revSO3 M = revSO3 (A₁⁻¹ * A₄⁻¹) :=
    ⟨congrArg revSO3, fun h ↦ by simpa [revSO3_involutive] using congrArg revSO3 h⟩
  rw [hrev_iff]
  have hA₁_inv : A₁⁻¹ =
      rotZ (-(Real.pi / 3)) * rotX (-ρ₁) * rotZ (-(Real.pi / 3)) * rotX (-ρ₁) := by
    simp only [A₁, rotZ_neg, rotX_neg]; group
  have hA₄_inv : A₄⁻¹ = rotZ (-(Real.pi / 3)) * rotX (-ρ₄) := by
    simp only [A₄, rotZ_neg, rotX_neg]; group
  have hrevM : revSO3 M =
      rotZ (Real.pi / 3) * rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₂ *
        rotZ (Real.pi / 3) * rotX ρ₂ := by
    simp only [M, revSO3_mul, revSO3_rotX, revSO3_rotZ, mul_assoc]
  have hrevR : revSO3 (A₁⁻¹ * A₄⁻¹) =
      rotX (-ρ₄) * rotZ (-(Real.pi / 3)) * rotX (-ρ₁) * rotZ (-(Real.pi / 3)) *
        rotX (-ρ₁) * rotZ (-(Real.pi / 3)) := by
    rw [hA₁_inv, hA₄_inv]
    simp only [revSO3_mul, revSO3_rotX, revSO3_rotZ, mul_assoc]
  rw [hrevM, hrevR]
  constructor
  · intro h
    calc rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₂ * rotZ (Real.pi / 3) *
            rotX ρ₂ * rotZ (Real.pi / 3)
        = (rotZ (Real.pi / 3))⁻¹ *
            (rotZ (Real.pi / 3) * rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₂ *
              rotZ (Real.pi / 3) * rotX ρ₂) *
            rotZ (Real.pi / 3) := by group
      _ = (rotZ (Real.pi / 3))⁻¹ *
            (rotX (-ρ₄) * rotZ (-(Real.pi / 3)) * rotX (-ρ₁) * rotZ (-(Real.pi / 3)) *
              rotX (-ρ₁) * rotZ (-(Real.pi / 3))) *
            rotZ (Real.pi / 3) := by rw [h]
      _ = rotZ (-(Real.pi / 3)) * rotX (-ρ₄) * rotZ (-(Real.pi / 3)) *
            rotX (-ρ₁) * rotZ (-(Real.pi / 3)) * rotX (-ρ₁) := by
          simp only [rotZ_neg]; group
  · intro h
    calc rotZ (Real.pi / 3) * rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₂ *
            rotZ (Real.pi / 3) * rotX ρ₂
        = rotZ (Real.pi / 3) *
            (rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₂ * rotZ (Real.pi / 3) *
              rotX ρ₂ * rotZ (Real.pi / 3)) *
            (rotZ (Real.pi / 3))⁻¹ := by group
      _ = rotZ (Real.pi / 3) *
            (rotZ (-(Real.pi / 3)) * rotX (-ρ₄) * rotZ (-(Real.pi / 3)) *
              rotX (-ρ₁) * rotZ (-(Real.pi / 3)) * rotX (-ρ₁)) *
            (rotZ (Real.pi / 3))⁻¹ := by rw [h]
      _ = rotX (-ρ₄) * rotZ (-(Real.pi / 3)) * rotX (-ρ₁) * rotZ (-(Real.pi / 3)) *
            rotX (-ρ₁) * rotZ (-(Real.pi / 3)) := by
          simp only [rotZ_neg]; group

/-- Forward implication from `belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1`
to the six-factor matrix split (`eq:2pair6`). -/
theorem twoPair_matrix_eq {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1) :
    rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₂ * rotZ (Real.pi / 3) *
        rotX ρ₂ * rotZ (Real.pi / 3) =
      rotZ (-Real.pi / 3) * rotX (-ρ₄) * rotZ (-Real.pi / 3) *
        rotX (-ρ₁) * rotZ (-Real.pi / 3) * rotX (-ρ₁) :=
  (twoPair_matrix_eq_iff ρ₁ ρ₂ ρ₃ ρ₄).mp h

/-- Equation `eq:2pair4` derived from the `(0, 0)` matrix entry of `eq:2pair6`. -/
theorem twoPair_eq_four_of_belcastroHull {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1) :
    4 * Real.cos ρ₂ + 3 * Real.cos (2 * ρ₂) =
      1 + 2 * Real.cos ρ₄ - 4 * Real.sin ρ₁ * Real.sin ρ₄ +
        2 * Real.cos ρ₁ * (1 + Real.cos ρ₄) := by
  have hm := congrFun (congrArg
    (fun Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (![1, 0, 0] : Fin 3 → ℝ))
    (twoPair_matrix_eq h)) 0
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, rotX_mulVec, rotZ_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_pi_div_three, Real.sin_pi_div_three, cos_neg_pi_div_three,
    sin_neg_pi_div_three, Real.cos_neg, Real.sin_neg] at hm
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sin ρ₂ ^ 2 = 1 - Real.cos ρ₂ ^ 2 := Real.sin_sq ρ₂
  rw [Real.cos_two_mul]
  have hm0 := sub_eq_zero.mpr hm
  ring_nf at hm0
  rw [hsq3, hs2] at hm0
  linarith

/-- Equation `eq:2pair4` for any configuration-space state with two-pair symmetry `(112234)`. -/
theorem twoPair_eq_four {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄]) :
    4 * Real.cos ρ₂ + 3 * Real.cos (2 * ρ₂) =
      1 + 2 * Real.cos ρ₄ - 4 * Real.sin ρ₁ * Real.sin ρ₄ +
        2 * Real.cos ρ₁ * (1 + Real.cos ρ₄) :=
  twoPair_eq_four_of_belcastroHull h.belcastroHullProduct_eq_one

/-- Equation `eq:2pair5` derived from the `(2, 2)` matrix entry of `eq:2pair6`. -/
theorem twoPair_eq_five_of_belcastroHull {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1) :
    (1 + 3 * Real.cos (2 * ρ₂)) * Real.cos ρ₃ +
        3 * (Real.cos ρ₁ - 1) * Real.sin ρ₁ * Real.sin ρ₄ =
      (1 + 3 * Real.cos (2 * ρ₁)) * Real.cos ρ₄ +
        3 * (Real.cos ρ₂ - 1) * Real.sin ρ₂ * Real.sin ρ₃ := by
  have hm := congrFun (congrArg
    (fun Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ ↦
      (Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (![0, 0, 1] : Fin 3 → ℝ))
    (twoPair_matrix_eq h)) 2
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, rotX_mulVec, rotZ_mulVec,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_pi_div_three, Real.sin_pi_div_three, cos_neg_pi_div_three,
    sin_neg_pi_div_three, Real.cos_neg, Real.sin_neg] at hm
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : Real.sin ρ₁ ^ 2 = 1 - Real.cos ρ₁ ^ 2 := Real.sin_sq ρ₁
  have hs2 : Real.sin ρ₂ ^ 2 = 1 - Real.cos ρ₂ ^ 2 := Real.sin_sq ρ₂
  rw [Real.cos_two_mul, Real.cos_two_mul]
  have hm0 := sub_eq_zero.mpr hm
  ring_nf at hm0
  simp only [hsq3, hs1, hs2] at hm0
  linarith

/-- Equation `eq:2pair5` for any configuration-space state with two-pair symmetry `(112234)`. -/
theorem twoPair_eq_five {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄]) :
    (1 + 3 * Real.cos (2 * ρ₂)) * Real.cos ρ₃ +
        3 * (Real.cos ρ₁ - 1) * Real.sin ρ₁ * Real.sin ρ₄ =
      (1 + 3 * Real.cos (2 * ρ₁)) * Real.cos ρ₄ +
        3 * (Real.cos ρ₂ - 1) * Real.sin ρ₂ * Real.sin ρ₃ :=
  twoPair_eq_five_of_belcastroHull h.belcastroHullProduct_eq_one

/-- Cut-crease `60°` dot-product identity eliminating `ρ₃` and `ρ₄` from
`belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1`. -/
theorem twoPair_cutCrease_dotProduct_eq {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1) :
    dotProduct
      (((creaseRot (2 * Real.pi / 3) ρ₂ * creaseRot Real.pi ρ₂ :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        xyVec (4 * Real.pi / 3))
      (((creaseRot (Real.pi / 3) (-ρ₁) * creaseRot 0 (-ρ₁) :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        xyVec (5 * Real.pi / 3)) = 1 / 2 := by
  have hc : creaseRotProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1 := by
    rw [creaseRotProduct_eq_belcastroHullProduct, h]
  rw [creaseRotProduct_g60Pattern] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  let Binv := creaseRot (Real.pi / 3) (-ρ₁) * creaseRot 0 (-ρ₁)
  let A := creaseRot (2 * Real.pi / 3) ρ₂ * creaseRot Real.pi ρ₂
  let C₃ := creaseRot (4 * Real.pi / 3) ρ₃
  let C₄inv := creaseRot (5 * Real.pi / 3) (-ρ₄)
  have hstep : A * C₃ = Binv * C₄inv := by
    have hB : Binv = (creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₁)⁻¹ := by
      simp only [Binv, creaseRot_neg_angle]; group
    have hC : C₄inv = (creaseRot (5 * Real.pi / 3) ρ₄)⁻¹ := by
      simp only [C₄inv, creaseRot_neg_angle]
    rw [hB, hC]
    calc A * C₃
        = (creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₁)⁻¹ *
            (creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₁ * A * C₃ *
              creaseRot (5 * Real.pi / 3) ρ₄) *
            (creaseRot (5 * Real.pi / 3) ρ₄)⁻¹ := by group
      _ = (creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₁)⁻¹ * 1 *
            (creaseRot (5 * Real.pi / 3) ρ₄)⁻¹ := by
          have hc' : creaseRot 0 ρ₁ * creaseRot (Real.pi / 3) ρ₁ * A * C₃ *
              creaseRot (5 * Real.pi / 3) ρ₄ = 1 := by simpa [A, C₃, mul_assoc] using hc
          rw [hc']
      _ = _ := by group
  have hfix3 : ((A * C₃ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      xyVec (4 * Real.pi / 3) = (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (4 * Real.pi / 3) := by
    rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    exact congrArg ((A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ·) (creaseRot_mulVec_xyVec _ _)
  have hvec : (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (4 * Real.pi / 3) =
      (Binv : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        ((C₄inv : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (4 * Real.pi / 3)) := by
    calc (A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (4 * Real.pi / 3)
        = ((A * C₃ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            xyVec (4 * Real.pi / 3) := hfix3.symm
      _ = ((Binv * C₄inv : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
            Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (4 * Real.pi / 3) := by rw [hstep]
      _ = _ := by rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
  change dotProduct ((A : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (4 * Real.pi / 3))
    ((Binv : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (5 * Real.pi / 3)) = 1 / 2
  rw [hvec, dotProduct_so3_mulVec]
  have hfix5 : (C₄inv : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ xyVec (5 * Real.pi / 3) =
      xyVec (5 * Real.pi / 3) := creaseRot_mulVec_xyVec _ _
  conv_lhs => rw [← hfix5]
  rw [dotProduct_so3_mulVec]
  simp only [xyVec_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, cos_four_pi_div_three, sin_four_pi_div_three,
    cos_five_pi_div_three, sin_five_pi_div_three]
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

private noncomputable def twoPairGap (ρ₁ ρ₂ : ℝ) : ℝ :=
  (24 * Real.cos ρ₁ + 24 * Real.cos ρ₂ + 6 * Real.cos (2 * ρ₁) +
      6 * Real.cos (2 * ρ₂) + 27 * Real.cos (2 * (ρ₁ + ρ₂)) -
      9 * Real.cos (2 * (ρ₁ - ρ₂))) -
    (24 * Real.cos (ρ₁ - 2 * ρ₂) + 24 * Real.cos (2 * ρ₁ - ρ₂) +
      24 * Real.cos (ρ₁ + ρ₂) + 40 * Real.cos (ρ₁ - ρ₂) - 34)

private lemma twoPair_trig_poly_eq (ρ₁ ρ₂ : ℝ) :
    3 * twoPairGap ρ₁ ρ₂ =
      128 - 256 * dotProduct
        (((creaseRot (2 * Real.pi / 3) ρ₂ * creaseRot Real.pi ρ₂ :
            Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          xyVec (4 * Real.pi / 3))
        (((creaseRot (Real.pi / 3) (-ρ₁) * creaseRot 0 (-ρ₁) :
            Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
          xyVec (5 * Real.pi / 3)) := by
  dsimp only [twoPairGap]
  simp only [creaseRot_def, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    rotX_mulVec, rotZ_mulVec, xyVec_def, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.cos_zero, Real.sin_zero, Real.cos_pi, Real.sin_pi,
    Real.cos_pi_div_three, Real.sin_pi_div_three,
    cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three,
    cos_five_pi_div_three, sin_five_pi_div_three, Real.cos_neg, Real.sin_neg]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_4 : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [hsq3]; norm_num
  have hsq3_6 : Real.sqrt 3 ^ 6 = 27 := by
    calc Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 := by ring
      _ = 27 := by rw [hsq3]; norm_num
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
  have hs1 : Real.sin ρ₁ ^ 2 = 1 - Real.cos ρ₁ ^ 2 := Real.sin_sq ρ₁
  have hs2 : Real.sin ρ₂ ^ 2 = 1 - Real.cos ρ₂ ^ 2 := Real.sin_sq ρ₂
  ring_nf
  simp only [hsq3, hsq3_4, hsq3_6, hs1, hs2]
  ring

/-- Equation `eq:2pair3` relating `ρ₁` and `ρ₂` from
`belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1`. -/
theorem twoPair_eq_three_of_belcastroHull {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1) :
    24 * Real.cos ρ₁ + 24 * Real.cos ρ₂ + 6 * Real.cos (2 * ρ₁) +
        6 * Real.cos (2 * ρ₂) + 27 * Real.cos (2 * (ρ₁ + ρ₂)) -
        9 * Real.cos (2 * (ρ₁ - ρ₂)) =
      24 * Real.cos (ρ₁ - 2 * ρ₂) + 24 * Real.cos (2 * ρ₁ - ρ₂) +
        24 * Real.cos (ρ₁ + ρ₂) + 40 * Real.cos (ρ₁ - ρ₂) - 34 := by
  have hd := twoPair_cutCrease_dotProduct_eq h
  have hpoly := twoPair_trig_poly_eq ρ₁ ρ₂
  dsimp only [twoPairGap] at hpoly
  linarith

/-- Equation `eq:2pair3` relating `ρ₁` and `ρ₂` for any configuration-space state with two-pair
symmetry `(112234)`. -/
theorem twoPair_eq_three {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄]) :
    24 * Real.cos ρ₁ + 24 * Real.cos ρ₂ + 6 * Real.cos (2 * ρ₁) +
        6 * Real.cos (2 * ρ₂) + 27 * Real.cos (2 * (ρ₁ + ρ₂)) -
        9 * Real.cos (2 * (ρ₁ - ρ₂)) =
      24 * Real.cos (ρ₁ - 2 * ρ₂) + 24 * Real.cos (2 * ρ₁ - ρ₂) +
        24 * Real.cos (ρ₁ + ρ₂) + 40 * Real.cos (ρ₁ - ρ₂) - 34 :=
  twoPair_eq_three_of_belcastroHull h.belcastroHullProduct_eq_one

/-- Complete system of two-pair `(112234)` configuration-space equations (`eq:2pair5`, `eq:2pair4`,
and `eq:2pair3`) for `g60Pattern`. -/
theorem thm_112234 {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄]) :
    ((1 + 3 * Real.cos (2 * ρ₂)) * Real.cos ρ₃ +
        3 * (Real.cos ρ₁ - 1) * Real.sin ρ₁ * Real.sin ρ₄ =
      (1 + 3 * Real.cos (2 * ρ₁)) * Real.cos ρ₄ +
        3 * (Real.cos ρ₂ - 1) * Real.sin ρ₂ * Real.sin ρ₃) ∧
    (4 * Real.cos ρ₂ + 3 * Real.cos (2 * ρ₂) =
      1 + 2 * Real.cos ρ₄ - 4 * Real.sin ρ₁ * Real.sin ρ₄ +
        2 * Real.cos ρ₁ * (1 + Real.cos ρ₄)) ∧
    (24 * Real.cos ρ₁ + 24 * Real.cos ρ₂ + 6 * Real.cos (2 * ρ₁) +
        6 * Real.cos (2 * ρ₂) + 27 * Real.cos (2 * (ρ₁ + ρ₂)) -
        9 * Real.cos (2 * (ρ₁ - ρ₂)) =
      24 * Real.cos (ρ₁ - 2 * ρ₂) + 24 * Real.cos (2 * ρ₁ - ρ₂) +
        24 * Real.cos (ρ₁ + ρ₂) + 40 * Real.cos (ρ₁ - ρ₂) - 34) :=
  ⟨twoPair_eq_five h, twoPair_eq_four h, twoPair_eq_three h⟩

private lemma twoPair_belcastroHullProduct_swap_imp {ρ₁ ρ₂ ρ₃ ρ₄ : ℝ}
    (h : belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1) :
    belcastroHullProduct g60Pattern ![ρ₂, ρ₂, ρ₁, ρ₁, ρ₄, ρ₃] = 1 := by
  rw [twoPair_matrix_eq_iff] at h ⊢
  have hneg : -Real.pi / 3 = -(Real.pi / 3) := by ring
  rw [hneg] at h ⊢
  have hinv :
      (rotZ (-(Real.pi / 3)) * rotX (-ρ₄) * rotZ (-(Real.pi / 3)) *
          rotX (-ρ₁) * rotZ (-(Real.pi / 3)) * rotX (-ρ₁))⁻¹ =
        (rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₂ * rotZ (Real.pi / 3) *
          rotX ρ₂ * rotZ (Real.pi / 3))⁻¹ := congrArg Inv.inv h.symm
  have hl :
      (rotZ (-(Real.pi / 3)) * rotX (-ρ₄) * rotZ (-(Real.pi / 3)) *
          rotX (-ρ₁) * rotZ (-(Real.pi / 3)) * rotX (-ρ₁))⁻¹ =
        rotX ρ₁ * rotZ (Real.pi / 3) * rotX ρ₁ * rotZ (Real.pi / 3) *
          rotX ρ₄ * rotZ (Real.pi / 3) := by
    simp only [rotX_neg, rotZ_neg]; group
  have hr :
      (rotX ρ₃ * rotZ (Real.pi / 3) * rotX ρ₂ * rotZ (Real.pi / 3) *
          rotX ρ₂ * rotZ (Real.pi / 3))⁻¹ =
        rotZ (-(Real.pi / 3)) * rotX (-ρ₂) * rotZ (-(Real.pi / 3)) *
          rotX (-ρ₂) * rotZ (-(Real.pi / 3)) * rotX (-ρ₃) := by
    simp only [rotX_neg, rotZ_neg]; group
  rw [hl, hr] at hinv
  have hrev := congrArg revSO3 hinv
  simp only [revSO3_mul, revSO3_rotX, revSO3_rotZ] at hrev
  calc rotX ρ₄ * rotZ (Real.pi / 3) * rotX ρ₁ * rotZ (Real.pi / 3) *
          rotX ρ₁ * rotZ (Real.pi / 3)
      = (rotZ (Real.pi / 3))⁻¹ *
          (rotZ (Real.pi / 3) * (rotX ρ₄ * (rotZ (Real.pi / 3) *
            (rotX ρ₁ * (rotZ (Real.pi / 3) * rotX ρ₁))))) *
          rotZ (Real.pi / 3) := by group
    _ = (rotZ (Real.pi / 3))⁻¹ *
          (rotX (-ρ₃) * (rotZ (-(Real.pi / 3)) * (rotX (-ρ₂) *
            (rotZ (-(Real.pi / 3)) * (rotX (-ρ₂) * rotZ (-(Real.pi / 3))))))) *
          rotZ (Real.pi / 3) := by rw [hrev]
    _ = rotZ (-(Real.pi / 3)) * rotX (-ρ₃) * rotZ (-(Real.pi / 3)) *
          rotX (-ρ₂) * rotZ (-(Real.pi / 3)) * rotX (-ρ₂) := by
        simp only [rotZ_neg]; group

/-- Swap symmetry of `belcastroHullProduct` on the two-pair tuple:
`![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄]` closes iff `![ρ₂, ρ₂, ρ₁, ρ₁, ρ₄, ρ₃]` closes. -/
theorem twoPair_belcastroHullProduct_swap_iff (ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    belcastroHullProduct g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] = 1 ↔
      belcastroHullProduct g60Pattern ![ρ₂, ρ₂, ρ₁, ρ₁, ρ₄, ρ₃] = 1 :=
  ⟨twoPair_belcastroHullProduct_swap_imp, twoPair_belcastroHullProduct_swap_imp⟩

/-! #### Full geometric configuration-space reflection symmetry on `g60Pattern` -/

private def diagX : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 1, 1]

private lemma diagX_mul_self : diagX * diagX = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagX]

private lemma diagX_transpose : diagXᵀ = diagX := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diagX]

private lemma det_diagX : Matrix.det diagX = -1 := by
  simp [diagX, Fin.prod_univ_three]

private noncomputable def conjX (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨diagX * (Q : Matrix (Fin 3) (Fin 3) ℝ) * diagX, by
    refine ⟨?_, ?_⟩
    · change diagX * (Q : Matrix (Fin 3) (Fin 3) ℝ) * diagX ∈ Matrix.orthogonalGroup (Fin 3) ℝ
      rw [Matrix.mem_orthogonalGroup_iff]
      have hQQ : (Q : Matrix (Fin 3) (Fin 3) ℝ) * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
        (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp Q.2.1
      calc (diagX * (Q : Matrix (Fin 3) (Fin 3) ℝ) * diagX) *
            (diagX * (Q : Matrix (Fin 3) (Fin 3) ℝ) * diagX)ᵀ
          = diagX * (Q : Matrix (Fin 3) (Fin 3) ℝ) * (diagX * diagX) *
              (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * diagX := by
            simp only [Matrix.transpose_mul, diagX_transpose, mul_assoc]
        _ = 1 := by
            rw [diagX_mul_self, mul_one, mul_assoc diagX, hQQ, mul_one, diagX_mul_self]
    · have hdet : (Q : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := Q.2.2
      simp [Matrix.det_mul, det_diagX, hdet]⟩

private lemma conjX_mul (A B : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    conjX (A * B) = conjX A * conjX B := by
  apply Subtype.ext
  simp only [conjX, Submonoid.coe_mul]
  calc diagX * ((A : Matrix (Fin 3) (Fin 3) ℝ) * (B : Matrix (Fin 3) (Fin 3) ℝ)) * diagX
      = diagX * (A : Matrix (Fin 3) (Fin 3) ℝ) * 1 *
          (B : Matrix (Fin 3) (Fin 3) ℝ) * diagX := by simp [mul_assoc]
    _ = (diagX * (A : Matrix (Fin 3) (Fin 3) ℝ) * diagX) *
          (diagX * (B : Matrix (Fin 3) (Fin 3) ℝ) * diagX) := by
        rw [← diagX_mul_self]; simp only [mul_assoc]

private lemma conjX_creaseRot_neg (α r : ℝ) :
    conjX (creaseRot α (-r)) = creaseRot (Real.pi - α) r := by
  have hZ : ∀ θ : ℝ, conjX (rotZ θ) = rotZ (-θ) := fun θ ↦ by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjX, diagX, Matrix.mul_apply, Fin.sum_univ_three, -rotZ_neg]
  have hX : conjX (rotX (-r)) = rotZ Real.pi * rotX r * rotZ (-Real.pi) := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [conjX, diagX, Matrix.mul_apply, Fin.sum_univ_three, -rotX_neg, -rotZ_neg]
  rw [creaseRot_def, conjX_mul, conjX_mul, hZ, hX, hZ, neg_neg, creaseRot_def]
  simp only [← mul_assoc]
  have h1 : rotZ (-α) * rotZ Real.pi = rotZ (Real.pi - α) := by
    rw [← rotZ_add]; congr 1; ring
  have h2 : rotZ (-Real.pi) * rotZ α = rotZ (-(Real.pi - α)) := by
    rw [← rotZ_add]; congr 1; ring
  calc rotZ (-α) * rotZ Real.pi * rotX r * rotZ (-Real.pi) * rotZ α
      = rotZ (Real.pi - α) * rotX r * (rotZ (-Real.pi) * rotZ α) := by rw [h1, mul_assoc]
    _ = rotZ (Real.pi - α) * rotX r * rotZ (-(Real.pi - α)) := by rw [h2]

private noncomputable def reflX2 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-p 0, p 1]

private noncomputable def reflX3 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-v 0, v 1, v 2]

private lemma continuous_reflX2 : Continuous reflX2 := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 2 ↦ ℝ).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).neg
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma continuous_reflX3 : Continuous reflX3 := by
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℝ).comp (continuous_pi fun k ↦ ?_)
  fin_cases k
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).neg
  · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
  · exact PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2

private lemma reflX3_injective : Function.Injective reflX3 := by
  intro u v h
  ext k; fin_cases k
  · simpa [reflX3] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) h
  · simpa [reflX3] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) h
  · simpa [reflX3] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h

private lemma reflX3_applySO3_embedXY (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    reflX3 (applySO3 Q (embedXY (reflX2 p))) = applySO3 (conjX Q) (embedXY p) := by
  ext k; fin_cases k <;>
    simp [reflX3, reflX2, applySO3_def, embedXY_def, conjX, diagX,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma reflX2_planarDir_eq (φ : ℝ) (k : ℕ) :
    reflX2 (planarDir φ) = planarDir ((2 * (k : ℝ) + 1) * Real.pi - φ) := by
  have hper : (2 * (k : ℝ) + 1) * Real.pi - φ = (Real.pi - φ) + k * (2 * Real.pi) := by ring
  ext m; fin_cases m
  · simp [reflX2, hper, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
  · simp [reflX2, hper, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]

private def secPerm : Fin 6 → Fin 6 := ![2, 1, 0, 5, 4, 3]

private def secShift (i : Fin 6) : ℕ :=
  if i.val < 3 then 0 else 1

private lemma creaseAngle_secPerm_add (i : Fin 6) :
    creaseAngle g60Pattern (secPerm i) + creaseAngle g60Pattern i + g60Pattern.sectorAngle i =
      (2 * (secShift i : ℝ) + 1) * Real.pi := by
  fin_cases i <;>
    simp [secPerm, secShift, creaseAngle_g60Pattern, g60Pattern_sectorAngle] <;> ring

private lemma reflX2_smul (r : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    reflX2 (r • p) = r • reflX2 p := by
  ext m; fin_cases m <;> simp [reflX2]

private lemma reflX2_mem_planarSector {i : Fin 6} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ planarSector g60Pattern i) :
    reflX2 p ∈ planarSector g60Pattern (secPerm i) := by
  obtain ⟨r, hr, φ, hφ, rfl⟩ := (mem_planarSector_iff g60Pattern i p).mp hp
  rw [reflX2_smul, mem_planarSector_iff]
  have hsum := creaseAngle_secPerm_add i
  have hsec : g60Pattern.sectorAngle (secPerm i) = g60Pattern.sectorAngle i := by
    simp [g60Pattern_sectorAngle]
  exact ⟨r, hr, (2 * (secShift i : ℝ) + 1) * Real.pi - φ,
    ⟨by linarith [hφ.2], by linarith [hφ.1]⟩,
    congrArg (r • ·) (reflX2_planarDir_eq φ (secShift i))⟩

private lemma reflX2_mem_planarSectorInterior {i : Fin 6} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ planarSectorInterior g60Pattern i) :
    reflX2 p ∈ planarSectorInterior g60Pattern (secPerm i) := by
  obtain ⟨r, hr, φ, hφ, rfl⟩ := (mem_planarSectorInterior_iff g60Pattern i p).mp hp
  rw [reflX2_smul, mem_planarSectorInterior_iff]
  have hsum := creaseAngle_secPerm_add i
  have hsec : g60Pattern.sectorAngle (secPerm i) = g60Pattern.sectorAngle i := by
    simp [g60Pattern_sectorAngle]
  exact ⟨r, hr, (2 * (secShift i : ℝ) + 1) * Real.pi - φ,
    ⟨by linarith [hφ.2], by linarith [hφ.1]⟩,
    congrArg (r • ·) (reflX2_planarDir_eq φ (secShift i))⟩

private lemma inConfigSpace_g60Pattern_reflect_imp {ρ₀ ρ₁ ρ₂ ρ₃ ρ₄ ρ₅ : ℝ}
    (h : InConfigSpace g60Pattern ![ρ₀, ρ₁, ρ₂, ρ₃, ρ₄, ρ₅]) :
    InConfigSpace g60Pattern ![ρ₃, ρ₂, ρ₁, ρ₀, ρ₅, ρ₄] := by
  let ρ : Fin 6 → ℝ := ![ρ₀, ρ₁, ρ₂, ρ₃, ρ₄, ρ₅]
  let ρ' : Fin 6 → ℝ := ![ρ₃, ρ₂, ρ₁, ρ₀, ρ₅, ρ₄]
  obtain ⟨f, hf⟩ := (inConfigSpace_iff g60Pattern ρ).mp h
  rw [isRigidFoldedState_iff] at hf
  obtain ⟨hcont, hIcc, ⟨frames, hstep, hsec⟩, hdisj⟩ := hf
  refine (inConfigSpace_iff g60Pattern ρ').mpr ⟨fun p ↦ reflX3 (f (reflX2 p)), ?_⟩
  rw [isRigidFoldedState_iff]
  refine ⟨continuous_reflX3.comp (hcont.comp continuous_reflX2), ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [ρ, ρ'] using hIcc 3
    · simpa [ρ, ρ'] using hIcc 2
    · simpa [ρ, ρ'] using hIcc 1
    · simpa [ρ, ρ'] using hIcc 0
    · simpa [ρ, ρ'] using hIcc 5
    · simpa [ρ, ρ'] using hIcc 4
  · refine ⟨fun i ↦ conjX (frames (secPerm i)), ?_, ?_⟩
    · intro i
      have hidx : secPerm (i - 1) - 1 = secPerm i := by fin_cases i <;> decide
      have hfr := hstep (secPerm (i - 1))
      rw [hidx] at hfr
      have hinv : frames (secPerm i) =
          frames (secPerm (i - 1)) *
            creaseRot (creaseAngle g60Pattern (secPerm (i - 1))) (-ρ (secPerm (i - 1))) := by
        rw [hfr, mul_assoc, creaseRot_neg_angle, mul_inv_cancel, mul_one]
      dsimp only
      rw [congrArg conjX hinv, conjX_mul, conjX_creaseRot_neg]
      congr 1
      have hρ_eq : ρ (secPerm (i - 1)) = ρ' i := by fin_cases i <;> rfl
      rw [hρ_eq]
      fin_cases i
      · congr 1; simp [secPerm]; ring
      · congr 1; simp [secPerm]; ring
      · congr 1; simp [secPerm]; ring
      · congr 1; simp [secPerm]; ring
      · rw [← creaseRot_add_dir_two_pi]; congr 1; simp [secPerm]; ring
      · rw [← creaseRot_add_dir_two_pi]; congr 1; simp [secPerm]; ring
    · intro i p hp
      rw [hsec (secPerm i) (reflX2 p) (reflX2_mem_planarSector hp), reflX3_applySO3_embedXY]
  · intro i j hij
    have hperm_ne : secPerm i ≠ secPerm j := by
      intro heq; apply hij
      revert heq; fin_cases i <;> fin_cases j <;> decide
    rw [Set.disjoint_left]
    rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, heq⟩
    have hf_eq : f (reflX2 p₁) = f (reflX2 p₂) := reflX3_injective heq.symm
    exact Set.disjoint_left.mp (hdisj (secPerm i) (secPerm j) hperm_ne)
      ⟨reflX2 p₁, reflX2_mem_planarSectorInterior hp₁, rfl⟩
      ⟨reflX2 p₂, reflX2_mem_planarSectorInterior hp₂, hf_eq.symm⟩

/-- Swap symmetry of the geometric configuration space `InConfigSpace g60Pattern` on the two-pair
family: `(ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄) ∈ C(G₆₀)` iff `(ρ₂, ρ₂, ρ₁, ρ₁, ρ₄, ρ₃) ∈ C(G₆₀)`. -/
theorem twoPair_inConfigSpace_swap_iff (ρ₁ ρ₂ ρ₃ ρ₄ : ℝ) :
    InConfigSpace g60Pattern ![ρ₁, ρ₁, ρ₂, ρ₂, ρ₃, ρ₄] ↔
      InConfigSpace g60Pattern ![ρ₂, ρ₂, ρ₁, ρ₁, ρ₄, ρ₃] :=
  ⟨inConfigSpace_g60Pattern_reflect_imp, inConfigSpace_g60Pattern_reflect_imp⟩

/-! #### Display-typo disproofs for `eq:2pair1` and `eq:2pair2` -/

/-- Proof-display typo disproof for `eq:2pair1`: at `ρ₁ = π / 2`, the actual rotated crease
`R(c₁, ρ₁) R(c₂, ρ₁) c₃` differs from the factor-swapped display
`R_z(π / 3) R_x(ρ₁) R_z(-π / 3) R_x(ρ₁) c₃`. -/
theorem twoPair_eq_one_paper_rhs_ne :
    (((creaseRot 0 (Real.pi / 2) * creaseRot (Real.pi / 3) (Real.pi / 2) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      xyVec (2 * Real.pi / 3)) ≠
    (((rotZ (Real.pi / 3) * rotX (Real.pi / 2) * rotZ (-Real.pi / 3) * rotX (Real.pi / 2) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      xyVec (2 * Real.pi / 3)) := by
  intro heq
  have h0 := congrFun heq 0
  simp only [creaseRot_def, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    xyVec_two_pi_div_three, rotX_mulVec, rotZ_mulVec, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Real.cos_neg, Real.sin_neg,
    Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Real.cos_pi_div_three, Real.sin_pi_div_three, cos_neg_pi_div_three,
    sin_neg_pi_div_three] at h0
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Proof-display typo disproof for `eq:2pair2`: even at the unfolded angle `ρ₂ = 0`, the display
`R_z(-2π/3) R_x(-ρ₂) R_z(2π/3) R_z(-π/2) R_x(-ρ₂) R_z(π/3) c₄` with `R_z(-π/2)` differs from
`R(c₆, ρ₂) R(c₅, ρ₂) c₄`. -/
theorem twoPair_eq_two_paper_rhs_ne :
    (((creaseRot (-Real.pi / 3) 0 * creaseRot (-2 * Real.pi / 3) 0 :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      xyVec Real.pi) ≠
    (((rotZ (-2 * Real.pi / 3) * rotX (-0) * rotZ (2 * Real.pi / 3) *
        rotZ (-Real.pi / 2) * rotX (-0) * rotZ (Real.pi / 3) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      xyVec Real.pi) := by
  intro heq
  have h1 := congrFun heq 1
  have hcollapse : rotZ (-2 * Real.pi / 3) * rotX (-0) * rotZ (2 * Real.pi / 3) *
      rotZ (-Real.pi / 2) * rotX (-0) * rotZ (Real.pi / 3) = rotZ (-Real.pi / 6) := by
    simp only [neg_zero, rotX_zero, mul_one, ← rotZ_add]
    congr 1; ring
  rw [creaseRot_zero_angle, creaseRot_zero_angle, mul_one, Submonoid.coe_one, Matrix.one_mulVec,
    hcollapse] at h1
  simp only [xyVec_pi, rotZ_mulVec, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have hsin : Real.sin (-Real.pi / 6) = -(1 / 2) := by
    rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]
  linarith


end Papers.arxiv_2108_12483
