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
# Generalized Bow Tie (`(112112)`) and Generalized Opposites (`(123123)`) Rigid Folding Modes

Formalizes Sections 4.2 (``) and 4.3 (``) of `arXiv:2108.12483v2`
under standard Lean axioms:

1. **Generalized bow tie `(112112)` (``, ``)**:
   - Mode 1 (`genBowTieMode1Pattern`) and Mode 2 (`genBowTieMode2Pattern`) degree-6 crease patterns
     with sector angles `(π - 2β, β, β, π - 2β, β, β)` and `(β, β, π - 2β, β, β, π - 2β)`
     (`0 < β < π / 2`).
   - Exact algebraic vertex-splitting proofs linking Mode 1 to `birdsFootPattern`
     (`belcastroHullProduct_genBowTieMode1_of_birdsFoot`) and Mode 2 to `deg4Pattern β (2 * β)`
     (`deg4MultQ_two_mul`, `belcastroHullProduct_genBowTieMode2_of_deg4`).
   - Global `SO(3)` trace characterizations, sufficiency, necessity along continuous rigid foldings
     through the unfolded state, genuine non-stationary rigid foldings for both modes, and
     convergence of the two mode multipliers at `β = π / 3`.
2. **Generalized opposites `(123123)` (`O_{α,β}`, ``)**:
   - `genOppositesPattern α β` (`0 < α`, `0 < β`, `α + β < π`) with exact 2nd-order velocity
     matrix (`secondOrderVelMatrix_genOpposites`).
   - Exact global trace identity `trace_genOppositesStep_add_one`
     (`Tr(M) + 1 = 4 * (sin α sin(ρ₁/2) sin(ρ₂/2) cos(ρ₃/2) + ...)^2`), yielding global closure
     sufficiency (`belcastroHullProduct_genOpposites_eq_one_of_eq`) and necessity along continuous
     rigid foldings (`genOpposites_eq_of_isRigidFolding`).
   - Constructive 2-DOF local realizability on an open square `(0, ε) × (0, ε)`
     (`exists_genOpposites_inConfigSpace_2dof`) and all three bow-tie specializations at
     `β = π - 2α` (`genOpposites_eq_bowTie_mode1`, `genOpposites_eq_bowTie_mode2_of_eq_three`,
     `genOpposites_eq_bowTie_mode2_of_eq_two`).

## Main declarations

- `Papers.arxiv_2108_12483.genBowTieMode1Pattern`, `genBowTieMode2Pattern`,
  `genBowTieMode1Step`, `genBowTieMode2Step`, `belcastroHullProduct_genBowTieMode1_of_birdsFoot`,
  `deg4MultQ_two_mul`, `belcastroHullProduct_genBowTieMode2_of_deg4`,
  `trace_genBowTieMode1Step_eq_neg_one_iff`, `belcastroHullProduct_genBowTieMode1_eq_one_of_eq`,
  `genBowTieMode1_of_isRigidFolding`, `exists_genBowTie_mode1_rigidFolding`,
  `trace_genBowTieMode2Step_eq_neg_one_iff`, `belcastroHullProduct_genBowTieMode2_eq_one_of_eq`,
  `genBowTieMode2_of_isRigidFolding`, `exists_genBowTie_mode2_rigidFolding`,
  `genBowTie_modes_eq_at_pi_div_three`.
- `Papers.arxiv_2108_12483.genOppositesPattern`, `creaseAngle_genOppositesPattern`,
  `genOppositesSecondOrderCoeff`, `secondOrderVelMatrix_genOpposites`,
  `secondOrderVelMatrix_genOpposites_eq_zero_iff`, `genOppositesStep`,
  `belcastroHullProduct_genOppositesPattern_eq_sq`, `trace_genOppositesStep_add_one`,
  `trace_genOppositesStep_eq_neg_one_iff`, `belcastroHullProduct_genOpposites_eq_one_of_eq`,
  `genOpposites_eq_of_isRigidFolding`, `exists_genOpposites_inConfigSpace_2dof`,
  `genOpposites_eq_bowTie_mode1`, `genOpposites_eq_bowTie_mode2_of_eq_three`,
  `genOpposites_eq_bowTie_mode2_of_eq_two`.

## Source correspondence

Sections 4.2 and 4.3 of `FHR-degree-6-origami-2.tex`
(`arXiv:2108.12483v2`):
- `` and `` (lines 252--267): `genBowTieMode1Pattern`,
  `genBowTieMode2Pattern`, `belcastroHullProduct_genBowTieMode1_of_birdsFoot`,
  `deg4MultQ_two_mul`, `belcastroHullProduct_genBowTieMode2_of_deg4`,
  `belcastroHullProduct_genBowTieMode1_eq_one_of_eq`, `genBowTieMode1_of_isRigidFolding`,
  `exists_genBowTie_mode1_rigidFolding`, `belcastroHullProduct_genBowTieMode2_eq_one_of_eq`,
  `genBowTieMode2_of_isRigidFolding`, `exists_genBowTie_mode2_rigidFolding`,
  `genBowTie_modes_eq_at_pi_div_three`.
- Section 4.3 (``, lines 271--293) and ``: `genOppositesPattern`,
  `secondOrderVelMatrix_genOpposites`, `genOppositesStep`, `trace_genOppositesStep_add_one`,
  `trace_genOppositesStep_eq_neg_one_iff`, `belcastroHullProduct_genOpposites_eq_one_of_eq`,
  `genOpposites_eq_of_isRigidFolding`, `exists_genOpposites_inConfigSpace_2dof`,
  `genOpposites_eq_bowTie_mode1`, `genOpposites_eq_bowTie_mode2_of_eq_three`,
  `genOpposites_eq_bowTie_mode2_of_eq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix

/-! ### Private quaternion engine for `SO(3)` products and traces -/

section QuatEngine

private def quatMat (w x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2, 2 * (x * y - w * z), 2 * (x * z + w * y)],
      ![2 * (x * y + w * z), w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2, 2 * (y * z - w * x)],
      ![2 * (x * z - w * y), 2 * (y * z + w * x), w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2]]

private lemma quatMat_mul (w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ) :
    quatMat w₁ x₁ y₁ z₁ * quatMat w₂ x₂ y₂ z₂ =
      quatMat
        (w₁ * w₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂)
        (w₁ * x₂ + x₁ * w₂ + y₁ * z₂ - z₁ * y₂)
        (w₁ * y₂ - x₁ * z₂ + y₁ * w₂ + z₁ * x₂)
        (w₁ * z₂ + x₁ * y₂ - y₁ * x₂ + z₁ * w₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma coe_rotX_eq_quatMat (θ : ℝ) :
    ((rotX θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      quatMat (Real.cos (θ / 2)) (Real.sin (θ / 2)) 0 0 := by
  have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul' (θ / 2)
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [coe_rotX_apply, quatMat, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hc, hs] <;>
    first | ring1 | (simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]; exact hcs.symm)

private lemma coe_rotZ_eq_quatMat (θ : ℝ) :
    ((rotZ θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) =
      quatMat (Real.cos (θ / 2)) 0 0 (Real.sin (θ / 2)) := by
  have hcs : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul' (θ / 2)
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [coe_rotZ_apply, quatMat, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hc, hs] <;>
    first | ring1 | (simp only [zero_pow (by decide : 2 ≠ 0), sub_zero]; exact hcs.symm)

private lemma trace_quatMat_add_one {w x y z : ℝ} (h : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    Matrix.trace (quatMat w x y z) + 1 = 4 * w ^ 2 := by
  simp only [quatMat, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith

private lemma quat_norm_sq_mul (w₁ x₁ y₁ z₁ w₂ x₂ y₂ z₂ : ℝ) :
    (w₁ * w₂ - x₁ * x₂ - y₁ * y₂ - z₁ * z₂) ^ 2 +
      (w₁ * x₂ + x₁ * w₂ + y₁ * z₂ - z₁ * y₂) ^ 2 +
      (w₁ * y₂ - x₁ * z₂ + y₁ * w₂ + z₁ * x₂) ^ 2 +
      (w₁ * z₂ + x₁ * y₂ - y₁ * x₂ + z₁ * w₂) ^ 2 =
    (w₁ ^ 2 + x₁ ^ 2 + y₁ ^ 2 + z₁ ^ 2) * (w₂ ^ 2 + x₂ ^ 2 + y₂ ^ 2 + z₂ ^ 2) := by
  ring

private lemma trace_three_step_add_one (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    Matrix.trace ((rotX ρ₁ * rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ *
        rotZ (Real.pi - α - β) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) + 1 =
      4 * (Real.sin α * Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) * Real.cos (ρ₃ / 2) +
        Real.sin β * Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2) * Real.sin (ρ₃ / 2) +
        Real.sin (α + β) * Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) * Real.sin (ρ₃ / 2)) ^ 2 := by
  set c₁ := Real.cos (ρ₁ / 2); set s₁ := Real.sin (ρ₁ / 2)
  set c₂ := Real.cos (ρ₂ / 2); set s₂ := Real.sin (ρ₂ / 2)
  set c₃ := Real.cos (ρ₃ / 2); set s₃ := Real.sin (ρ₃ / 2)
  set a := Real.cos (α / 2); set b := Real.sin (α / 2)
  set p := Real.cos (β / 2); set q := Real.sin (β / 2)
  set u := Real.cos ((Real.pi - α - β) / 2); set v := Real.sin ((Real.pi - α - β) / 2)
  have hu : u = b * p + a * q := by
    dsimp [u, a, b, p, q]
    rw [show (Real.pi - α - β) / 2 = Real.pi / 2 - (α / 2 + β / 2) by ring,
      Real.cos_pi_div_two_sub, Real.sin_add]
  have hv : v = a * p - b * q := by
    dsimp [v, a, b, p, q]
    rw [show (Real.pi - α - β) / 2 = Real.pi / 2 - (α / 2 + β / 2) by ring,
      Real.sin_pi_div_two_sub, Real.cos_add]
  have h1 : c₁ ^ 2 + s₁ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have h2 : c₂ ^ 2 + s₂ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have h3 : c₃ ^ 2 + s₃ ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have ha : a ^ 2 + b ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hp : p ^ 2 + q ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have huv : u ^ 2 + v ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hmat :
      ((rotX ρ₁ * rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ *
          rotZ (Real.pi - α - β) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
          Matrix (Fin 3) (Fin 3) ℝ) =
        (quatMat (c₁ * a) (s₁ * a) (-s₁ * b) (c₁ * b) *
          quatMat (c₂ * p) (s₂ * p) (-s₂ * q) (c₂ * q)) *
          quatMat (c₃ * u) (s₃ * u) (-s₃ * v) (c₃ * v) := by
    simp only [Submonoid.coe_mul, coe_rotX_eq_quatMat, coe_rotZ_eq_quatMat]
    have hm1 : quatMat c₁ s₁ 0 0 * quatMat a 0 0 b =
        quatMat (c₁ * a) (s₁ * a) (-s₁ * b) (c₁ * b) := by
      rw [quatMat_mul]; congr 1 <;> ring
    have hm2 : quatMat c₂ s₂ 0 0 * quatMat p 0 0 q =
        quatMat (c₂ * p) (s₂ * p) (-s₂ * q) (c₂ * q) := by
      rw [quatMat_mul]; congr 1 <;> ring
    have hm3 : quatMat c₃ s₃ 0 0 * quatMat u 0 0 v =
        quatMat (c₃ * u) (s₃ * u) (-s₃ * v) (c₃ * v) := by
      rw [quatMat_mul]; congr 1 <;> ring
    calc quatMat c₁ s₁ 0 0 * quatMat a 0 0 b * quatMat c₂ s₂ 0 0 * quatMat p 0 0 q *
            quatMat c₃ s₃ 0 0 * quatMat u 0 0 v
        = ((quatMat c₁ s₁ 0 0 * quatMat a 0 0 b) * (quatMat c₂ s₂ 0 0 * quatMat p 0 0 q)) *
            (quatMat c₃ s₃ 0 0 * quatMat u 0 0 v) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hm1, hm2, hm3]
  rw [hmat, quatMat_mul, quatMat_mul]
  have hn1 : (c₁ * a) ^ 2 + (s₁ * a) ^ 2 + (-s₁ * b) ^ 2 + (c₁ * b) ^ 2 = 1 := by
    calc (c₁ * a) ^ 2 + (s₁ * a) ^ 2 + (-s₁ * b) ^ 2 + (c₁ * b) ^ 2
        = (c₁ ^ 2 + s₁ ^ 2) * (a ^ 2 + b ^ 2) := by ring
      _ = 1 := by rw [h1, ha, mul_one]
  have hn2 : (c₂ * p) ^ 2 + (s₂ * p) ^ 2 + (-s₂ * q) ^ 2 + (c₂ * q) ^ 2 = 1 := by
    calc (c₂ * p) ^ 2 + (s₂ * p) ^ 2 + (-s₂ * q) ^ 2 + (c₂ * q) ^ 2
        = (c₂ ^ 2 + s₂ ^ 2) * (p ^ 2 + q ^ 2) := by ring
      _ = 1 := by rw [h2, hp, mul_one]
  have hn3 : (c₃ * u) ^ 2 + (s₃ * u) ^ 2 + (-s₃ * v) ^ 2 + (c₃ * v) ^ 2 = 1 := by
    calc (c₃ * u) ^ 2 + (s₃ * u) ^ 2 + (-s₃ * v) ^ 2 + (c₃ * v) ^ 2
        = (c₃ ^ 2 + s₃ ^ 2) * (u ^ 2 + v ^ 2) := by ring
      _ = 1 := by rw [h3, huv, mul_one]
  rw [trace_quatMat_add_one (by rw [quat_norm_sq_mul, quat_norm_sq_mul, hn1, hn2, hn3]; ring)]
  have hsa : Real.sin α = 2 * a * b := by
    have h := Real.sin_two_mul (α / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
    dsimp [a, b]; linarith
  have hsb : Real.sin β = 2 * p * q := by
    have h := Real.sin_two_mul (β / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
    dsimp [p, q]; linarith
  have hsab : Real.sin (α + β) = 2 * u * v := by
    have h := Real.sin_two_mul ((α + β) / 2)
    rw [show 2 * ((α + β) / 2) = α + β by ring,
      show (α + β) / 2 = α / 2 + β / 2 by ring] at h
    rw [h, Real.sin_add, Real.cos_add, hu, hv]
  have hw :
      (c₁ * a * (c₂ * p) - s₁ * a * (s₂ * p) - -s₁ * b * (-s₂ * q) - c₁ * b * (c₂ * q)) *
            (c₃ * u) -
          (c₁ * a * (s₂ * p) + s₁ * a * (c₂ * p) + -s₁ * b * (c₂ * q) - c₁ * b * (-s₂ * q)) *
            (s₃ * u) -
          (c₁ * a * (-s₂ * q) - s₁ * a * (c₂ * q) + -s₁ * b * (c₂ * p) + c₁ * b * (s₂ * p)) *
            (-s₃ * v) -
          (c₁ * a * (c₂ * q) + s₁ * a * (-s₂ * q) - -s₁ * b * (s₂ * p) + c₁ * b * (c₂ * p)) *
            (c₃ * v) =
        -(Real.sin α * s₁ * s₂ * c₃ + Real.sin β * c₁ * s₂ * s₃ +
          Real.sin (α + β) * s₁ * c₂ * s₃) := by
    rw [hsa, hsb, hsab, hu, hv]
    linear_combination -2 * a * b * s₁ * s₂ * c₃ * hp - 2 * p * q * c₁ * s₂ * s₃ * ha
  rw [hw]; ring

private lemma continuous_trace_three_step {X : Type*} [TopologicalSpace X] (α β : ℝ)
    {r₁ r₂ r₃ : X → ℝ} (hr₁ : Continuous r₁) (hr₂ : Continuous r₂) (hr₃ : Continuous r₃) :
    Continuous (fun x ↦ Matrix.trace
      ((rotX (r₁ x) * rotZ α * rotX (r₂ x) * rotZ β * rotX (r₃ x) *
          rotZ (Real.pi - α - β) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)) := by
  have heq : (fun x ↦ Matrix.trace
      ((rotX (r₁ x) * rotZ α * rotX (r₂ x) * rotZ β * rotX (r₃ x) *
          rotZ (Real.pi - α - β) : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ)) =
      fun x ↦ 4 * (Real.sin α * Real.sin (r₁ x / 2) * Real.sin (r₂ x / 2) * Real.cos (r₃ x / 2) +
        Real.sin β * Real.cos (r₁ x / 2) * Real.sin (r₂ x / 2) * Real.sin (r₃ x / 2) +
        Real.sin (α + β) * Real.sin (r₁ x / 2) * Real.cos (r₂ x / 2) *
          Real.sin (r₃ x / 2)) ^ 2 - 1 := by
    funext x
    linarith [trace_three_step_add_one α β (r₁ x) (r₂ x) (r₃ x)]
  rw [heq]
  have hs1 := Real.continuous_sin.comp (hr₁.div_const 2)
  have hc1 := Real.continuous_cos.comp (hr₁.div_const 2)
  have hs2 := Real.continuous_sin.comp (hr₂.div_const 2)
  have hc2 := Real.continuous_cos.comp (hr₂.div_const 2)
  have hs3 := Real.continuous_sin.comp (hr₃.div_const 2)
  have hc3 := Real.continuous_cos.comp (hr₃.div_const 2)
  exact (continuous_const.mul
    ((((((continuous_const.mul hs1).mul hs2).mul hc3).add
        (((continuous_const.mul hc1).mul hs2).mul hs3)).add
      (((continuous_const.mul hs1).mul hc2).mul hs3)).pow 2)).sub continuous_const

private lemma trace_eq_neg_one_of_sq_eq_one_on_Icc {a b : ℝ} (hab : a < b)
    {M : Set.Icc a b → Matrix.specialOrthogonalGroup (Fin 3) ℝ}
    (hsq : ∀ s, M s ^ 2 = 1)
    (hcont : Continuous (fun s ↦ Matrix.trace (M s : Matrix (Fin 3) (Fin 3) ℝ)))
    {t₀ : Set.Icc a b} (ht₀ : Matrix.trace (M t₀ : Matrix (Fin 3) (Fin 3) ℝ) = -1)
    (t : Set.Icc a b) :
    Matrix.trace (M t : Matrix (Fin 3) (Fin 3) ℝ) = -1 := by
  have htr_cases : ∀ s : Set.Icc a b,
      Matrix.trace (M s : Matrix (Fin 3) (Fin 3) ℝ) = 3 ∨
        Matrix.trace (M s : Matrix (Fin 3) (Fin 3) ℝ) = -1 := fun s ↦
    ((so3_pow_two_eq_one_iff (M s)).mp (hsq s)).imp
      (fun h1 ↦ (so3_trace_eq_three_iff _).mpr h1) id
  let clamp : ℝ → Set.Icc a b :=
    fun x ↦ ⟨max a (min b x), le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_eq : ∀ s : Set.Icc a b, clamp s.1 = s := fun s ↦ by
    ext; dsimp [clamp]; rw [min_eq_right s.2.2, max_eq_right s.2.1]
  let T : ℝ → ℝ := fun x ↦ Matrix.trace (M (clamp x) : Matrix (Fin 3) (Fin 3) ℝ)
  have hT_cont : Continuous T := hcont.comp hclamp_cont
  rcases htr_cases t with h3 | hm1
  · exfalso
    have hT_t₀ : T t₀.1 = -1 := by dsimp [T]; rw [hclamp_eq t₀]; exact ht₀
    have hT_t : T t.1 = 3 := by dsimp [T]; rw [hclamp_eq t]; exact h3
    have hivt := isPreconnected_Icc.intermediate_value t₀.2 t.2 hT_cont.continuousOn
    rw [hT_t₀, hT_t] at hivt
    obtain ⟨c, _, hc_zero⟩ := hivt ⟨(by norm_num : (-1 : ℝ) ≤ 0), (by norm_num : (0 : ℝ) ≤ 3)⟩
    rcases htr_cases (clamp c) with h3c | hm1c <;> dsimp [T] at hc_zero <;> linarith
  · exact hm1

private lemma rotZ_neg_pi_mul_rotX (ρ : ℝ) :
    rotZ (-Real.pi) * rotX ρ = rotX (-ρ) * rotZ (-Real.pi) := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, coe_rotX_apply, coe_rotZ_apply, Real.cos_neg, Real.sin_neg,
      Real.cos_pi, Real.sin_pi] <;>
    ring

private lemma rotX_pi_mul_rotX (ρ : ℝ) :
    rotX Real.pi * rotX ρ = rotX ρ * rotX Real.pi := by
  rw [← rotX_add, ← rotX_add, add_comm]

private lemma rotX_pi_mul_rotZ (θ : ℝ) :
    rotX Real.pi * rotZ θ = rotZ (-θ) * rotX Real.pi := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, coe_rotX_apply, coe_rotZ_apply, Real.cos_neg, Real.sin_neg,
      Real.cos_pi, Real.sin_pi] <;>
    ring

private lemma tan_half_eq_zero_imp' {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (-Real.pi) Real.pi)
    (ht : Real.tan (ρ / 2) = 0) : ρ = 0 := by
  have h1 : ρ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq : ρ / 2 = 0 := Real.strictMonoOn_tan.injOn h1 h0 (by simpa [Real.tan_zero] using ht)
  linarith

private lemma arctan_eq_zero_imp'' {x : ℝ} (h : Real.arctan x = 0) : x = 0 := by
  have ht := congrArg Real.tan h
  simpa [Real.tan_arctan, Real.tan_zero] using ht

end QuatEngine

/-! ### 1. Section 4.2: Generalized bow tie `(112112)` (`thm:genbowtie`, `eq:genbowtie`) -/

/-- Mode 1 generalized bow tie crease pattern with sector angles
`(π - 2β, β, β, π - 2β, β, β)` (`0 < β < π / 2`), matching Figure 4(a) left. -/
noncomputable def genBowTieMode1Pattern (β : ℝ) (hβ0 : 0 < β) (hβ : β < Real.pi / 2) :
    CreasePattern 6 where
  sectorAngle := ![Real.pi - 2 * β, β, β, Real.pi - 2 * β, β, β]
  sectorAngle_pos i := by fin_cases i <;> simp <;> linarith
  sum_sectorAngle := by simp [Fin.sum_univ_six]; ring

/-- Sector angles of `genBowTieMode1Pattern`. -/
@[simp]
theorem genBowTieMode1Pattern_sectorAngle (β : ℝ) (hβ0 : 0 < β) (hβ : β < Real.pi / 2)
    (i : Fin 6) :
    (genBowTieMode1Pattern β hβ0 hβ).sectorAngle i =
      (![Real.pi - 2 * β, β, β, Real.pi - 2 * β, β, β] : Fin 6 → ℝ) i := (rfl)

/-- Every sector angle of `genBowTieMode1Pattern` is strictly less than `π`. -/
theorem genBowTieMode1Pattern_sectorAngle_lt_pi (β : ℝ) (hβ0 : 0 < β) (hβ : β < Real.pi / 2)
    (i : Fin 6) : (genBowTieMode1Pattern β hβ0 hβ).sectorAngle i < Real.pi := by
  fin_cases i <;> simp <;> linarith [Real.pi_pos]

/-- Mode 2 generalized bow tie crease pattern with sector angles
`(β, β, π - 2β, β, β, π - 2β)` (`0 < β < π / 2`), matching Figure 4(a) right. -/
noncomputable def genBowTieMode2Pattern (β : ℝ) (hβ0 : 0 < β) (hβ : β < Real.pi / 2) :
    CreasePattern 6 where
  sectorAngle := ![β, β, Real.pi - 2 * β, β, β, Real.pi - 2 * β]
  sectorAngle_pos i := by fin_cases i <;> simp <;> linarith
  sum_sectorAngle := by simp [Fin.sum_univ_six]; ring

/-- Sector angles of `genBowTieMode2Pattern`. -/
@[simp]
theorem genBowTieMode2Pattern_sectorAngle (β : ℝ) (hβ0 : 0 < β) (hβ : β < Real.pi / 2)
    (i : Fin 6) :
    (genBowTieMode2Pattern β hβ0 hβ).sectorAngle i =
      (![β, β, Real.pi - 2 * β, β, β, Real.pi - 2 * β] : Fin 6 → ℝ) i := (rfl)

/-- Every sector angle of `genBowTieMode2Pattern` is strictly less than `π`. -/
theorem genBowTieMode2Pattern_sectorAngle_lt_pi (β : ℝ) (hβ0 : 0 < β) (hβ : β < Real.pi / 2)
    (i : Fin 6) : (genBowTieMode2Pattern β hβ0 hβ).sectorAngle i < Real.pi := by
  fin_cases i <;> simp <;> linarith [Real.pi_pos]

/-- Half-turn step matrix of the Mode 1 generalized bow tie Belcastro--Hull product. -/
noncomputable def genBowTieMode1Step (β ρ₁ ρ₂ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotX ρ₁ * rotZ (Real.pi - 2 * β) * rotX ρ₁ * rotZ β * rotX ρ₂ * rotZ β

/-- Definitional unfolding of `genBowTieMode1Step`. -/
theorem genBowTieMode1Step_def (β ρ₁ ρ₂ : ℝ) :
    genBowTieMode1Step β ρ₁ ρ₂ =
      rotX ρ₁ * rotZ (Real.pi - 2 * β) * rotX ρ₁ * rotZ β * rotX ρ₂ * rotZ β := (rfl)

/-- Half-turn step matrix of the Mode 2 generalized bow tie Belcastro--Hull product. -/
noncomputable def genBowTieMode2Step (β ρ₁ ρ₂ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotX ρ₁ * rotZ β * rotX ρ₁ * rotZ β * rotX ρ₂ * rotZ (Real.pi - 2 * β)

/-- Definitional unfolding of `genBowTieMode2Step`. -/
theorem genBowTieMode2Step_def (β ρ₁ ρ₂ : ℝ) :
    genBowTieMode2Step β ρ₁ ρ₂ =
      rotX ρ₁ * rotZ β * rotX ρ₁ * rotZ β * rotX ρ₂ * rotZ (Real.pi - 2 * β) := (rfl)

private lemma belcastroHullProduct_genBowTieMode1_eq_sq {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < Real.pi / 2) (ρ₁ ρ₂ : ℝ) :
    belcastroHullProduct (genBowTieMode1Pattern β hβ0 hβ) ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] =
      genBowTieMode1Step β ρ₁ ρ₂ ^ 2 := by
  simp [belcastroHullProduct_def, genBowTieMode1Step_def, List.ofFn_succ, sq, mul_assoc]

private lemma belcastroHullProduct_genBowTieMode2_eq_sq {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < Real.pi / 2) (ρ₁ ρ₂ : ℝ) :
    belcastroHullProduct (genBowTieMode2Pattern β hβ0 hβ) ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] =
      genBowTieMode2Step β ρ₁ ρ₂ ^ 2 := by
  simp [belcastroHullProduct_def, genBowTieMode2Step_def, List.ofFn_succ, sq, mul_assoc]

/-- **Vertex-splitting bridge for bow tie Mode 1** (Figure 4(a) left, `G₁(v₁, v₂)`):
closure of the bird's-foot degree-4 vertex `birdsFootPattern β` at `![-ρ₂, ρ₁, ρ₂, ρ₁]` implies
closure of the degree-6 bow tie `genBowTieMode1Pattern β` at `![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂]`. -/
theorem belcastroHullProduct_genBowTieMode1_of_birdsFoot {β : ℝ} (hβ0 : 0 < β)
    (hβ : β < Real.pi / 2) {ρ₁ ρ₂ : ℝ}
    (hbf : belcastroHullProduct (birdsFootPattern β hβ0 hβ) ![-ρ₂, ρ₁, ρ₂, ρ₁] = 1) :
    belcastroHullProduct (genBowTieMode1Pattern β hβ0 hβ) ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] = 1 := by
  let H := rotX ρ₁ * rotZ β * rotX ρ₂ * rotZ β * rotX ρ₁
  have hbf' : rotX (-ρ₂) * (rotZ (Real.pi - β) * H * rotZ (Real.pi - β)) = 1 := by
    simpa [belcastroHullProduct_def, H, List.ofFn_succ, mul_assoc] using hbf
  have hH : H = rotZ (β - Real.pi) * rotX ρ₂ * rotZ (β - Real.pi) := by
    have h1 : rotZ (Real.pi - β) * H * rotZ (Real.pi - β) = rotX ρ₂ := by
      calc rotZ (Real.pi - β) * H * rotZ (Real.pi - β)
          = (rotX ρ₂ * rotX (-ρ₂)) * (rotZ (Real.pi - β) * H * rotZ (Real.pi - β)) := by
              rw [← rotX_add, add_neg_cancel, rotX_zero, one_mul]
        _ = rotX ρ₂ * (rotX (-ρ₂) * (rotZ (Real.pi - β) * H * rotZ (Real.pi - β))) := by
              rw [mul_assoc]
        _ = rotX ρ₂ := by rw [hbf', mul_one]
    have hinv : rotZ (β - Real.pi) * rotZ (Real.pi - β) = 1 := by
      rw [← rotZ_add, show β - Real.pi + (Real.pi - β) = 0 by ring, rotZ_zero]
    have hinv' : rotZ (Real.pi - β) * rotZ (β - Real.pi) = 1 := by
      rw [← rotZ_add, show Real.pi - β + (β - Real.pi) = 0 by ring, rotZ_zero]
    calc H = (rotZ (β - Real.pi) * rotZ (Real.pi - β)) * H *
            (rotZ (Real.pi - β) * rotZ (β - Real.pi)) := by rw [hinv, hinv', one_mul, mul_one]
      _ = rotZ (β - Real.pi) * (rotZ (Real.pi - β) * H * rotZ (Real.pi - β)) *
            rotZ (β - Real.pi) := by simp only [mul_assoc]
      _ = rotZ (β - Real.pi) * rotX ρ₂ * rotZ (β - Real.pi) := by rw [h1]
  have hstep : rotZ (Real.pi - 2 * β) * H = rotZ (-β) * rotX ρ₂ * rotZ (β - Real.pi) := by
    rw [hH]
    have hz : rotZ (Real.pi - 2 * β) * rotZ (β - Real.pi) = rotZ (-β) := by
      rw [← rotZ_add, show Real.pi - 2 * β + (β - Real.pi) = -β by ring]
    calc rotZ (Real.pi - 2 * β) * (rotZ (β - Real.pi) * rotX ρ₂ * rotZ (β - Real.pi))
        = (rotZ (Real.pi - 2 * β) * rotZ (β - Real.pi)) * rotX ρ₂ * rotZ (β - Real.pi) := by
            simp only [mul_assoc]
      _ = rotZ (-β) * rotX ρ₂ * rotZ (β - Real.pi) := by rw [hz]
  have hsq : (rotZ (Real.pi - 2 * β) * H) ^ 2 = 1 := by
    rw [hstep, sq]
    have hz1 : rotZ (β - Real.pi) * rotZ (-β) = rotZ (-Real.pi) := by
      rw [← rotZ_add, show β - Real.pi + -β = -Real.pi by ring]
    have hz2 : rotZ (-β) * rotZ (-Real.pi) * rotZ (β - Real.pi) = 1 := by
      rw [← rotZ_add, ← rotZ_add, show -β + -Real.pi + (β - Real.pi) = -(2 * Real.pi) by ring,
        rotZ_neg, rotZ_two_pi, inv_one]
    calc rotZ (-β) * rotX ρ₂ * rotZ (β - Real.pi) * (rotZ (-β) * rotX ρ₂ * rotZ (β - Real.pi))
        = rotZ (-β) * (rotX ρ₂ * ((rotZ (β - Real.pi) * rotZ (-β)) * rotX ρ₂)) *
            rotZ (β - Real.pi) := by simp only [mul_assoc]
      _ = rotZ (-β) * (rotX ρ₂ * (rotX (-ρ₂) * rotZ (-Real.pi))) * rotZ (β - Real.pi) := by
            rw [hz1, rotZ_neg_pi_mul_rotX]
      _ = rotZ (-β) * ((rotX ρ₂ * rotX (-ρ₂)) * rotZ (-Real.pi)) * rotZ (β - Real.pi) := by
            simp only [mul_assoc]
      _ = rotZ (-β) * rotZ (-Real.pi) * rotZ (β - Real.pi) := by
            rw [← rotX_add, add_neg_cancel, rotX_zero, one_mul, mul_assoc]
      _ = 1 := hz2
  have hconj :
      rotX (-ρ₁) * belcastroHullProduct (genBowTieMode1Pattern β hβ0 hβ)
          ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] * rotX ρ₁ =
        (rotZ (Real.pi - 2 * β) * H) ^ 2 := by
    rw [belcastroHullProduct_genBowTieMode1_eq_sq, genBowTieMode1Step_def]
    dsimp [H]
    have hcancel : rotX (-ρ₁) * rotX ρ₁ = 1 := by
      rw [← rotX_add, neg_add_cancel, rotX_zero]
    simp only [sq, ← mul_assoc]
    rw [hcancel, one_mul]
  rw [hsq] at hconj
  calc belcastroHullProduct (genBowTieMode1Pattern β hβ0 hβ) ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂]
      = rotX ρ₁ * (rotX (-ρ₁) * belcastroHullProduct (genBowTieMode1Pattern β hβ0 hβ)
          ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] * rotX ρ₁) * rotX (-ρ₁) := by
          simp only [← mul_assoc, ← rotX_add, add_neg_cancel, rotX_zero, one_mul]
          rw [mul_assoc, ← rotX_add, add_neg_cancel, rotX_zero, mul_one]
    _ = rotX ρ₁ * 1 * rotX (-ρ₁) := by rw [hconj]
    _ = 1 := by rw [mul_one, ← rotX_add, add_neg_cancel, rotX_zero]

/-- Trigonometric identity for the Mode 2 vertex-splitting multiplier (line 266):
`deg4MultQ β (2 * β) = -sin(β / 2) / sin(3 * β / 2) = -(1 / (1 + 2 * cos β))`
for all `0 < β < π / 2`. -/
theorem deg4MultQ_two_mul {β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 2) :
    deg4MultQ β (2 * β) = -(1 / (1 + 2 * Real.cos β)) := by
  rw [deg4MultQ_def]
  have hnum : (β - 2 * β) / 2 = -(β / 2) := by ring
  have hden : (β + 2 * β) / 2 = 3 * (β / 2) := by ring
  rw [hnum, hden, Real.sin_neg]
  have hsin3 : Real.sin (3 * (β / 2)) = Real.sin (β / 2) * (1 + 2 * Real.cos β) := by
    have h3 : Real.sin (3 * (β / 2)) = 3 * Real.sin (β / 2) - 4 * Real.sin (β / 2) ^ 3 :=
      Real.sin_three_mul (β / 2)
    have hcs : Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hc : Real.cos β = Real.cos (β / 2) ^ 2 - Real.sin (β / 2) ^ 2 := by
      simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul' (β / 2)
    rw [h3, hc]; linear_combination -2 * Real.sin (β / 2) * hcs
  have hspos : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcpos : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ⟩
  have h12 : 1 + 2 * Real.cos β ≠ 0 := by linarith
  rw [hsin3]
  field_simp [hspos.ne', h12]

/-- **Vertex-splitting bridge for bow tie Mode 2** (Figure 4(a) right, `G₂(v₁, v₂)`):
for `0 < β ≤ π / 4`, closure of the flat-foldable degree-4 vertex `deg4Pattern β (2 * β)` at
`![-ρ₁, -ρ₂, -ρ₁, ρ₂]` implies closure of `genBowTieMode2Pattern β` at
`![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂]`. -/
theorem belcastroHullProduct_genBowTieMode2_of_deg4 {β : ℝ} (hβ0 : 0 < β)
    (hβ4 : 2 * β ≤ Real.pi / 2) {ρ₁ ρ₂ : ℝ}
    (hd4 : belcastroHullProduct (deg4Pattern β (2 * β) hβ0 (by linarith) hβ4)
      ![-ρ₁, -ρ₂, -ρ₁, ρ₂] = 1) :
    belcastroHullProduct (genBowTieMode2Pattern β hβ0 (by linarith [Real.pi_pos]))
      ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] = 1 := by
  let B := rotX (-ρ₁) * rotZ (Real.pi - 2 * β) * rotX (-ρ₂) * rotZ β * rotX (-ρ₁)
  have hd4' : B * rotZ (2 * β) * rotX ρ₂ * rotZ (Real.pi - β) = 1 := by
    simpa [belcastroHullProduct_def, B, List.ofFn_succ, mul_assoc] using hd4
  have hB : B = rotZ (β - Real.pi) * rotX (-ρ₂) * rotZ (-2 * β) := by
    have h1 : rotZ (Real.pi - β) * B * rotZ (2 * β) = rotX (-ρ₂) := by
      have hconj : rotZ (Real.pi - β) * (B * rotZ (2 * β) * rotX ρ₂ * rotZ (Real.pi - β)) *
          rotZ (β - Real.pi) = 1 := by
        rw [hd4', mul_one, ← rotZ_add, show Real.pi - β + (β - Real.pi) = 0 by ring, rotZ_zero]
      have hrz : rotZ (Real.pi - β) * rotZ (β - Real.pi) = 1 := by
        rw [← rotZ_add, show Real.pi - β + (β - Real.pi) = 0 by ring, rotZ_zero]
      have h2 : rotZ (Real.pi - β) * B * rotZ (2 * β) * rotX ρ₂ = 1 := by
        simpa only [mul_assoc, hrz, mul_one] using hconj
      calc rotZ (Real.pi - β) * B * rotZ (2 * β)
          = (rotZ (Real.pi - β) * B * rotZ (2 * β)) * (rotX ρ₂ * rotX (-ρ₂)) := by
              rw [← rotX_add, add_neg_cancel, rotX_zero, mul_one]
        _ = (rotZ (Real.pi - β) * B * rotZ (2 * β) * rotX ρ₂) * rotX (-ρ₂) := by
              rw [← mul_assoc]
        _ = rotX (-ρ₂) := by rw [h2, one_mul]
    have hzL : rotZ (β - Real.pi) * rotZ (Real.pi - β) = 1 := by
      rw [← rotZ_add, show β - Real.pi + (Real.pi - β) = 0 by ring, rotZ_zero]
    have hzR : rotZ (2 * β) * rotZ (-2 * β) = 1 := by
      rw [← rotZ_add, show 2 * β + -2 * β = 0 by ring, rotZ_zero]
    calc B = (rotZ (β - Real.pi) * rotZ (Real.pi - β)) * B *
            (rotZ (2 * β) * rotZ (-2 * β)) := by rw [hzL, hzR, one_mul, mul_one]
      _ = rotZ (β - Real.pi) * (rotZ (Real.pi - β) * B * rotZ (2 * β)) * rotZ (-2 * β) := by
            simp only [mul_assoc]
      _ = rotZ (β - Real.pi) * rotX (-ρ₂) * rotZ (-2 * β) := by rw [h1]
  have hBβ : B * rotZ β = rotZ (β - Real.pi) * rotX (-ρ₂) * rotZ (-β) := by
    rw [hB]
    have hz : rotZ (-2 * β) * rotZ β = rotZ (-β) := by
      rw [← rotZ_add, show -2 * β + β = -β by ring]
    simp only [mul_assoc, hz]
  have hsq : (B * rotZ β) ^ 2 = 1 := by
    rw [hBβ, sq]
    have hz1 : rotZ (-β) * rotZ (β - Real.pi) = rotZ (-Real.pi) := by
      rw [← rotZ_add, show -β + (β - Real.pi) = -Real.pi by ring]
    have hz2 : rotZ (β - Real.pi) * rotZ (-Real.pi) * rotZ (-β) = 1 := by
      rw [← rotZ_add, ← rotZ_add, show β - Real.pi + -Real.pi + -β = -(2 * Real.pi) by ring,
        rotZ_neg, rotZ_two_pi, inv_one]
    calc rotZ (β - Real.pi) * rotX (-ρ₂) * rotZ (-β) *
          (rotZ (β - Real.pi) * rotX (-ρ₂) * rotZ (-β))
        = rotZ (β - Real.pi) * (rotX (-ρ₂) * ((rotZ (-β) * rotZ (β - Real.pi)) * rotX (-ρ₂))) *
            rotZ (-β) := by simp only [mul_assoc]
      _ = rotZ (β - Real.pi) * (rotX (-ρ₂) * (rotX ρ₂ * rotZ (-Real.pi))) * rotZ (-β) := by
            rw [hz1, rotZ_neg_pi_mul_rotX, neg_neg]
      _ = rotZ (β - Real.pi) * ((rotX (-ρ₂) * rotX ρ₂) * rotZ (-Real.pi)) * rotZ (-β) := by
            simp only [mul_assoc]
      _ = rotZ (β - Real.pi) * rotZ (-Real.pi) * rotZ (-β) := by
            rw [← rotX_add, neg_add_cancel, rotX_zero, one_mul, mul_assoc]
      _ = 1 := hz2
  -- Reverse-conjugate via `g ↦ rotX π * g⁻¹ * rotX (-π)` to align `(B * rotZ β)^2` with Mode 2.
  let M := genBowTieMode2Step β ρ₁ ρ₂
  have hrel : rotX Real.pi * M⁻¹ * rotX (-Real.pi) = rotX ρ₁ * (B * rotZ β) * rotX (-ρ₁) := by
    have hM_inv : M⁻¹ = rotZ (-(Real.pi - 2 * β)) * rotX (-ρ₂) * rotZ (-β) * rotX (-ρ₁) *
        rotZ (-β) * rotX (-ρ₁) := by
      dsimp [M, genBowTieMode2Step]
      simp only [_root_.mul_inv_rev, ← rotX_neg, ← rotZ_neg, mul_assoc]
    have hrev : rotX Real.pi * M⁻¹ =
        rotZ (Real.pi - 2 * β) * rotX (-ρ₂) * rotZ β * rotX (-ρ₁) * rotZ β * rotX (-ρ₁) *
          rotX Real.pi := by
      rw [hM_inv]
      simp only [← mul_assoc]
      rw [rotX_pi_mul_rotZ, neg_neg]
      simp only [mul_assoc]
      rw [← mul_assoc (rotX Real.pi) (rotX (-ρ₂)), rotX_pi_mul_rotX]
      simp only [mul_assoc]
      rw [← mul_assoc (rotX Real.pi) (rotZ (-β)), rotX_pi_mul_rotZ, neg_neg]
      simp only [mul_assoc]
      rw [← mul_assoc (rotX Real.pi) (rotX (-ρ₁)), rotX_pi_mul_rotX]
      simp only [mul_assoc]
      rw [← mul_assoc (rotX Real.pi) (rotZ (-β)), rotX_pi_mul_rotZ, neg_neg]
      simp only [mul_assoc]
      rw [rotX_pi_mul_rotX]
    rw [hrev, mul_assoc, ← rotX_add, add_neg_cancel, rotX_zero, mul_one]
    dsimp [B]
    have hc : rotX ρ₁ * rotX (-ρ₁) = 1 := by rw [← rotX_add, add_neg_cancel, rotX_zero]
    calc rotZ (Real.pi - 2 * β) * rotX (-ρ₂) * rotZ β * rotX (-ρ₁) * rotZ β * rotX (-ρ₁)
        = (rotX ρ₁ * rotX (-ρ₁)) * rotZ (Real.pi - 2 * β) * rotX (-ρ₂) * rotZ β * rotX (-ρ₁) *
            rotZ β * rotX (-ρ₁) := by rw [hc, one_mul]
      _ = rotX ρ₁ * (rotX (-ρ₁) * rotZ (Real.pi - 2 * β) * rotX (-ρ₂) * rotZ β * rotX (-ρ₁) *
            rotZ β) * rotX (-ρ₁) := by simp only [mul_assoc]
  have hM2_inv : rotX Real.pi * (M ^ 2)⁻¹ * rotX (-Real.pi) = 1 := by
    calc rotX Real.pi * (M ^ 2)⁻¹ * rotX (-Real.pi)
        = (rotX Real.pi * M⁻¹ * rotX (-Real.pi)) * (rotX Real.pi * M⁻¹ * rotX (-Real.pi)) := by
            simp only [sq, _root_.mul_inv_rev, mul_assoc]
            have hxx : rotX (-Real.pi) * rotX Real.pi = 1 := by
              rw [← rotX_add, neg_add_cancel, rotX_zero]
            rw [← mul_assoc (rotX (-Real.pi)) (rotX Real.pi), hxx, one_mul]
      _ = (rotX ρ₁ * (B * rotZ β) * rotX (-ρ₁)) * (rotX ρ₁ * (B * rotZ β) * rotX (-ρ₁)) := by
            rw [hrel]
      _ = rotX ρ₁ * (B * rotZ β) ^ 2 * rotX (-ρ₁) := by
            simp only [sq, mul_assoc]
            have hxx : rotX (-ρ₁) * rotX ρ₁ = 1 := by rw [← rotX_add, neg_add_cancel, rotX_zero]
            rw [← mul_assoc (rotX (-ρ₁)) (rotX ρ₁), hxx, one_mul]
      _ = 1 := by rw [hsq, mul_one, ← rotX_add, add_neg_cancel, rotX_zero]
  have hM2_eq : (M ^ 2)⁻¹ = 1 := by
    calc (M ^ 2)⁻¹ = rotX (-Real.pi) * (rotX Real.pi * (M ^ 2)⁻¹ * rotX (-Real.pi)) *
            rotX Real.pi := by
          simp only [← mul_assoc, ← rotX_add, neg_add_cancel, rotX_zero, one_mul]
          rw [mul_assoc, ← rotX_add, neg_add_cancel, rotX_zero, mul_one]
      _ = 1 := by rw [hM2_inv, mul_one, ← rotX_add, neg_add_cancel, rotX_zero]
  rw [belcastroHullProduct_genBowTieMode2_eq_sq]
  exact inv_eq_one.mp hM2_eq

/-- Exact trace characterization of `genBowTieMode1Step`: for `0 < β < π / 2` and
`ρ₁, ρ₂ ∈ (-π, π)`, `Tr(M) = -1` holds if and only if either `ρ₁ = 0` (collinear book-fold) or
`tan(ρ₂ / 2) = -cos β * tan(ρ₁ / 2)` (Mode 1 of Equation `eq:genbowtie`). -/
theorem trace_genBowTieMode1Step_eq_neg_one_iff {β ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β)
    (hβ : β < Real.pi / 2) (hρ₁ : ρ₁ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Matrix.trace (genBowTieMode1Step β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) = -1 ↔
      ρ₁ = 0 ∨ Real.tan (ρ₂ / 2) = -Real.cos β * Real.tan (ρ₁ / 2) := by
  have htr : Matrix.trace (genBowTieMode1Step β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) + 1 =
      4 * (2 * Real.sin β * Real.sin (ρ₁ / 2) *
        (Real.cos β * Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) +
          Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2))) ^ 2 := by
    have h := trace_three_step_add_one (Real.pi - 2 * β) β ρ₁ ρ₁ ρ₂
    have hrem : Real.pi - (Real.pi - 2 * β) - β = β := by ring
    have hsum : Real.pi - 2 * β + β = Real.pi - β := by ring
    rw [hrem, hsum, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul] at h
    rw [genBowTieMode1Step_def, h]
    congr 1; ring
  have hsb : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
  have hc1 : 0 < Real.cos (ρ₁ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₁.1], by linarith [hρ₁.2]⟩
  have hc2 : 0 < Real.cos (ρ₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₂.1], by linarith [hρ₂.2]⟩
  have htan_eq :
      Real.cos β * Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) +
        Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2) =
      Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) *
        (Real.tan (ρ₂ / 2) + Real.cos β * Real.tan (ρ₁ / 2)) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hc1.ne', hc2.ne']; ring
  calc Matrix.trace (genBowTieMode1Step β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) = -1
      ↔ Matrix.trace (genBowTieMode1Step β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) + 1 = 0 :=
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ 2 * Real.sin β * Real.sin (ρ₁ / 2) *
          (Real.cos β * Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) +
            Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2)) = 0 := by
        rw [htr, mul_eq_zero, sq_eq_zero_iff]; norm_num
    _ ↔ Real.sin (ρ₁ / 2) = 0 ∨
          Real.tan (ρ₂ / 2) + Real.cos β * Real.tan (ρ₁ / 2) = 0 := by
        rw [htan_eq, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero]
        simp [hsb.ne', hc1.ne', hc2.ne']
    _ ↔ ρ₁ = 0 ∨ Real.tan (ρ₂ / 2) = -Real.cos β * Real.tan (ρ₁ / 2) := by
        refine or_congr ⟨fun hs ↦ ?_, fun h ↦ by simp [h]⟩
          ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
        refine tan_half_eq_zero_imp' hρ₁ ?_
        rw [Real.tan_eq_sin_div_cos, hs, zero_div]

/-- Generalized bow-tie Mode 1 sufficiency (via vertex-splitting onto `birdsFootPattern`): if
`tan(ρ₂ / 2) = -cos β * tan(ρ₁ / 2)` with `ρ₁, ρ₂ ∈ (-π, π)`, then
`belcastroHullProduct (genBowTieMode1Pattern β hβ0 hβ) ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] = 1`. -/
theorem belcastroHullProduct_genBowTieMode1_eq_one_of_eq {β ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β)
    (hβ : β < Real.pi / 2) (hρ₁ : ρ₁ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi)
    (heq : Real.tan (ρ₂ / 2) = -Real.cos β * Real.tan (ρ₁ / 2)) :
    belcastroHullProduct (genBowTieMode1Pattern β hβ0 hβ) ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] = 1 := by
  refine belcastroHullProduct_genBowTieMode1_of_birdsFoot hβ0 hβ ?_
  have hIoo : ∀ i : Fin 4, (![-ρ₂, ρ₁, ρ₂, ρ₁] : Fin 4 → ℝ) i ∈ Set.Ioo (-Real.pi) Real.pi := by
    intro i; fin_cases i <;> simp <;> constructor <;> linarith [hρ₁.1, hρ₁.2, hρ₂.1, hρ₂.2]
  refine (belcastroHullProduct_birdsFootPattern_eq_one_iff hβ0 hβ hIoo).mpr (Or.inl ?_)
  refine ⟨by simp, by simp, ?_⟩
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, neg_div, Real.tan_neg]
  linarith

/-- Generalized bow-tie Mode 1 necessity: along any continuous rigid folding `γ` of
`genBowTieMode1Pattern β` through the unfolded state with `(112112)` symmetry, every parameter `t`
satisfies `γ t 0 = 0` or `tan(γ t 2 / 2) = -cos β * tan(γ t 0 / 2)`. -/
theorem genBowTieMode1_of_isRigidFolding {β a b : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 2)
    {γ : Set.Icc a b → Fin 6 → ℝ}
    (hγ : IsRigidFolding (genBowTieMode1Pattern β hβ0 hβ) a b γ)
    (h0 : ∃ t₀ : Set.Icc a b, γ t₀ = 0)
    (hsym : ∀ t : Set.Icc a b, γ t = ![γ t 0, γ t 0, γ t 2, γ t 0, γ t 0, γ t 2])
    (t : Set.Icc a b) :
    γ t 0 = 0 ∨ Real.tan (γ t 2 / 2) = -Real.cos β * Real.tan (γ t 0 / 2) := by
  obtain ⟨hab, hcont, hcfg⟩ :=
    (isRigidFolding_iff_forall_inConfigSpace (genBowTieMode1Pattern β hβ0 hβ) a b γ).mp hγ
  obtain ⟨t₀, ht₀⟩ := h0
  have hsq : ∀ s : Set.Icc a b, genBowTieMode1Step β (γ s 0) (γ s 2) ^ 2 = 1 := fun s ↦ by
    have hcl := (hcfg s).belcastroHullProduct_eq_one
    rwa [hsym s, belcastroHullProduct_genBowTieMode1_eq_sq hβ0 hβ] at hcl
  have htr_cont : Continuous (fun s : Set.Icc a b ↦
      Matrix.trace (genBowTieMode1Step β (γ s 0) (γ s 2) : Matrix (Fin 3) (Fin 3) ℝ)) := by
    have hg0 : Continuous (fun s : Set.Icc a b ↦ γ s 0) := (continuous_apply 0).comp hcont
    have hg2 : Continuous (fun s : Set.Icc a b ↦ γ s 2) := (continuous_apply 2).comp hcont
    have hstep : (fun s : Set.Icc a b ↦ Matrix.trace (genBowTieMode1Step β (γ s 0) (γ s 2) :
          Matrix (Fin 3) (Fin 3) ℝ)) =
        fun s ↦ Matrix.trace ((rotX (γ s 0) * rotZ (Real.pi - 2 * β) * rotX (γ s 0) *
          rotZ β * rotX (γ s 2) * rotZ (Real.pi - (Real.pi - 2 * β) - β) :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
      funext s; rw [genBowTieMode1Step_def, show Real.pi - (Real.pi - 2 * β) - β = β by ring]
    rw [hstep]
    exact continuous_trace_three_step (Real.pi - 2 * β) β hg0 hg0 hg2
  have ht₀_tr : Matrix.trace (genBowTieMode1Step β (γ t₀ 0) (γ t₀ 2) :
      Matrix (Fin 3) (Fin 3) ℝ) = -1 := by
    rw [ht₀]
    exact (trace_genBowTieMode1Step_eq_neg_one_iff hβ0 hβ
      ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
      ⟨by linarith [Real.pi_pos], Real.pi_pos⟩).mpr (Or.inl rfl)
  have htr_neg := trace_eq_neg_one_of_sq_eq_one_on_Icc hab hsq htr_cont ht₀_tr t
  exact (trace_genBowTieMode1Step_eq_neg_one_iff hβ0 hβ
    ((hcfg t).mem_Ioo_pi (by decide) 0) ((hcfg t).mem_Ioo_pi (by decide) 2)).mp htr_neg

/-- Generalized bow-tie Mode 1 existence: for every `0 < β < π / 2`, there exists a
non-stationary genuine `IsRigidFolding` through the unfolded state realizing bow-tie Mode 1. -/
theorem exists_genBowTie_mode1_rigidFolding {β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 2) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 6 → ℝ,
      IsRigidFolding (genBowTieMode1Pattern β hβ0 hβ) (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε,
        γ t = ![γ t 0, γ t 0, γ t 2, γ t 0, γ t 0, γ t 2] ∧
          Real.tan (γ t 2 / 2) = -Real.cos β * Real.tan (γ t 0 / 2)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t 0 ≠ 0) := by
  let r1 : ℝ → ℝ := fun s ↦ 2 * Real.arctan s
  let r2 : ℝ → ℝ := fun s ↦ 2 * Real.arctan (-Real.cos β * s)
  let raw : ℝ → Fin 6 → ℝ := fun s ↦ ![r1 s, r1 s, r2 s, r1 s, r1 s, r2 s]
  have hr1 : Continuous r1 := continuous_const.mul Real.continuous_arctan
  have hr2 : Continuous r2 :=
    continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  have hcont : Continuous raw :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp [raw] <;> first | exact hr1 | exact hr2
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw, r1, r2]
  have htan : ∀ s : ℝ, Real.tan (r2 s / 2) = -Real.cos β * Real.tan (r1 s / 2) := fun s ↦ by
    dsimp [r1, r2]
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
      Real.tan_arctan, Real.tan_arctan]
  have hcl : ∀ s : ℝ, |s| ≤ 1 →
      belcastroHullProduct (genBowTieMode1Pattern β hβ0 hβ) (raw s) = 1 := fun s _ ↦ by
    have hb1 : r1 s ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan s], by linarith [Real.arctan_lt_pi_div_two s]⟩
    have hb2 : r2 s ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (-Real.cos β * s)],
        by linarith [Real.arctan_lt_pi_div_two (-Real.cos β * s)]⟩
    exact belcastroHullProduct_genBowTieMode1_eq_one_of_eq hβ0 hβ hb1 hb2 (htan s)
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    (genBowTieMode1Pattern β hβ0 hβ) (genBowTieMode1Pattern_sectorAngle_lt_pi β hβ0 hβ)
    hcont h0 one_pos hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ ⟨rfl, htan t.1⟩, fun t ht h0' ↦ ?_⟩
  dsimp [raw, r1] at h0'
  exact ht (arctan_eq_zero_imp'' (by linarith))

/-- Exact trace characterization of `genBowTieMode2Step`: for `0 < β < π / 2` and
`ρ₁, ρ₂ ∈ (-π, π)`, `Tr(M) = -1` holds if and only if either `ρ₁ = 0` (collinear book-fold) or
`tan(ρ₂ / 2) = -(1 / (1 + 2 * cos β)) * tan(ρ₁ / 2)` (Mode 2 of Equation `eq:genbowtie`). -/
theorem trace_genBowTieMode2Step_eq_neg_one_iff {β ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β)
    (hβ : β < Real.pi / 2) (hρ₁ : ρ₁ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Matrix.trace (genBowTieMode2Step β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) = -1 ↔
      ρ₁ = 0 ∨ Real.tan (ρ₂ / 2) = -(1 / (1 + 2 * Real.cos β)) * Real.tan (ρ₁ / 2) := by
  have htr : Matrix.trace (genBowTieMode2Step β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) + 1 =
      4 * (Real.sin β * Real.sin (ρ₁ / 2) *
        (Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) +
          (1 + 2 * Real.cos β) * Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2))) ^ 2 := by
    have h := trace_three_step_add_one β β ρ₁ ρ₁ ρ₂
    have hrem : Real.pi - β - β = Real.pi - 2 * β := by ring
    have hsum : β + β = 2 * β := by ring
    rw [hrem, hsum, Real.sin_two_mul] at h
    rw [genBowTieMode2Step_def, h]
    congr 1; ring
  have hsb : 0 < Real.sin β :=
    Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith [Real.pi_pos])
  have hcb : 0 < Real.cos β :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ⟩
  have h12 : 0 < 1 + 2 * Real.cos β := by linarith
  have hc1 : 0 < Real.cos (ρ₁ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₁.1], by linarith [hρ₁.2]⟩
  have hc2 : 0 < Real.cos (ρ₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₂.1], by linarith [hρ₂.2]⟩
  have htan_eq :
      Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) +
        (1 + 2 * Real.cos β) * Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2) =
      Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) *
        (Real.tan (ρ₁ / 2) + (1 + 2 * Real.cos β) * Real.tan (ρ₂ / 2)) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hc1.ne', hc2.ne']
  calc Matrix.trace (genBowTieMode2Step β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) = -1
      ↔ Matrix.trace (genBowTieMode2Step β ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) + 1 = 0 :=
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ Real.sin β * Real.sin (ρ₁ / 2) *
          (Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) +
            (1 + 2 * Real.cos β) * Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2)) = 0 := by
        rw [htr, mul_eq_zero, sq_eq_zero_iff]; norm_num
    _ ↔ Real.sin (ρ₁ / 2) = 0 ∨
          Real.tan (ρ₁ / 2) + (1 + 2 * Real.cos β) * Real.tan (ρ₂ / 2) = 0 := by
        rw [htan_eq, mul_eq_zero, mul_eq_zero, mul_eq_zero, mul_eq_zero]
        simp [hsb.ne', hc1.ne', hc2.ne']
    _ ↔ ρ₁ = 0 ∨ Real.tan (ρ₂ / 2) = -(1 / (1 + 2 * Real.cos β)) * Real.tan (ρ₁ / 2) := by
        refine or_congr ⟨fun hs ↦ ?_, fun h ↦ by simp [h]⟩ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · refine tan_half_eq_zero_imp' hρ₁ ?_
          rw [Real.tan_eq_sin_div_cos, hs, zero_div]
        · field_simp [h12.ne']; linarith
        · rw [h]; field_simp [h12.ne']; ring

/-- Generalized bow-tie Mode 2 sufficiency (for all `0 < β < π / 2`):
if `tan(ρ₂ / 2) = -(1 / (1 + 2 * cos β)) * tan(ρ₁ / 2)` with `ρ₁, ρ₂ ∈ (-π, π)`, then
`belcastroHullProduct (genBowTieMode2Pattern β hβ0 hβ) ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] = 1`. -/
theorem belcastroHullProduct_genBowTieMode2_eq_one_of_eq {β ρ₁ ρ₂ : ℝ} (hβ0 : 0 < β)
    (hβ : β < Real.pi / 2) (hρ₁ : ρ₁ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi)
    (heq : Real.tan (ρ₂ / 2) = -(1 / (1 + 2 * Real.cos β)) * Real.tan (ρ₁ / 2)) :
    belcastroHullProduct (genBowTieMode2Pattern β hβ0 hβ) ![ρ₁, ρ₁, ρ₂, ρ₁, ρ₁, ρ₂] = 1 := by
  rw [belcastroHullProduct_genBowTieMode2_eq_sq hβ0 hβ, so3_pow_two_eq_one_iff]
  exact Or.inr ((trace_genBowTieMode2Step_eq_neg_one_iff hβ0 hβ hρ₁ hρ₂).mpr (Or.inr heq))

/-- Generalized bow-tie Mode 2 necessity: along any continuous rigid folding `γ` of
`genBowTieMode2Pattern β` through the unfolded state with `(112112)` symmetry, every parameter `t`
satisfies `γ t 0 = 0` or `tan(γ t 2 / 2) = -(1 / (1 + 2 * cos β)) * tan(γ t 0 / 2)`. -/
theorem genBowTieMode2_of_isRigidFolding {β a b : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 2)
    {γ : Set.Icc a b → Fin 6 → ℝ}
    (hγ : IsRigidFolding (genBowTieMode2Pattern β hβ0 hβ) a b γ)
    (h0 : ∃ t₀ : Set.Icc a b, γ t₀ = 0)
    (hsym : ∀ t : Set.Icc a b, γ t = ![γ t 0, γ t 0, γ t 2, γ t 0, γ t 0, γ t 2])
    (t : Set.Icc a b) :
    γ t 0 = 0 ∨ Real.tan (γ t 2 / 2) = -(1 / (1 + 2 * Real.cos β)) * Real.tan (γ t 0 / 2) := by
  obtain ⟨hab, hcont, hcfg⟩ :=
    (isRigidFolding_iff_forall_inConfigSpace (genBowTieMode2Pattern β hβ0 hβ) a b γ).mp hγ
  obtain ⟨t₀, ht₀⟩ := h0
  have hsq : ∀ s : Set.Icc a b, genBowTieMode2Step β (γ s 0) (γ s 2) ^ 2 = 1 := fun s ↦ by
    have hcl := (hcfg s).belcastroHullProduct_eq_one
    rwa [hsym s, belcastroHullProduct_genBowTieMode2_eq_sq hβ0 hβ] at hcl
  have htr_cont : Continuous (fun s : Set.Icc a b ↦
      Matrix.trace (genBowTieMode2Step β (γ s 0) (γ s 2) : Matrix (Fin 3) (Fin 3) ℝ)) := by
    have hg0 : Continuous (fun s : Set.Icc a b ↦ γ s 0) := (continuous_apply 0).comp hcont
    have hg2 : Continuous (fun s : Set.Icc a b ↦ γ s 2) := (continuous_apply 2).comp hcont
    have hstep : (fun s : Set.Icc a b ↦ Matrix.trace (genBowTieMode2Step β (γ s 0) (γ s 2) :
          Matrix (Fin 3) (Fin 3) ℝ)) =
        fun s ↦ Matrix.trace ((rotX (γ s 0) * rotZ β * rotX (γ s 0) * rotZ β *
          rotX (γ s 2) * rotZ (Real.pi - β - β) :
          Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) := by
      funext s; rw [genBowTieMode2Step_def, show Real.pi - β - β = Real.pi - 2 * β by ring]
    rw [hstep]
    exact continuous_trace_three_step β β hg0 hg0 hg2
  have ht₀_tr : Matrix.trace (genBowTieMode2Step β (γ t₀ 0) (γ t₀ 2) :
      Matrix (Fin 3) (Fin 3) ℝ) = -1 := by
    rw [ht₀]
    exact (trace_genBowTieMode2Step_eq_neg_one_iff hβ0 hβ
      ⟨by linarith [Real.pi_pos], Real.pi_pos⟩
      ⟨by linarith [Real.pi_pos], Real.pi_pos⟩).mpr (Or.inl rfl)
  have htr_neg := trace_eq_neg_one_of_sq_eq_one_on_Icc hab hsq htr_cont ht₀_tr t
  exact (trace_genBowTieMode2Step_eq_neg_one_iff hβ0 hβ
    ((hcfg t).mem_Ioo_pi (by decide) 0) ((hcfg t).mem_Ioo_pi (by decide) 2)).mp htr_neg

/-- Generalized bow-tie Mode 2 existence: for every `0 < β < π / 2`, there exists a
non-stationary genuine `IsRigidFolding` through the unfolded state realizing bow-tie Mode 2. -/
theorem exists_genBowTie_mode2_rigidFolding {β : ℝ} (hβ0 : 0 < β) (hβ : β < Real.pi / 2) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 6 → ℝ,
      IsRigidFolding (genBowTieMode2Pattern β hβ0 hβ) (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε,
        γ t = ![γ t 0, γ t 0, γ t 2, γ t 0, γ t 0, γ t 2] ∧
          Real.tan (γ t 2 / 2) = -(1 / (1 + 2 * Real.cos β)) * Real.tan (γ t 0 / 2)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t 0 ≠ 0) := by
  let c := -(1 / (1 + 2 * Real.cos β))
  let r1 : ℝ → ℝ := fun s ↦ 2 * Real.arctan s
  let r2 : ℝ → ℝ := fun s ↦ 2 * Real.arctan (c * s)
  let raw : ℝ → Fin 6 → ℝ := fun s ↦ ![r1 s, r1 s, r2 s, r1 s, r1 s, r2 s]
  have hr1 : Continuous r1 := continuous_const.mul Real.continuous_arctan
  have hr2 : Continuous r2 :=
    continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  have hcont : Continuous raw :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp [raw] <;> first | exact hr1 | exact hr2
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw, r1, r2]
  have htan : ∀ s : ℝ, Real.tan (r2 s / 2) = c * Real.tan (r1 s / 2) := fun s ↦ by
    simp [r1, r2, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
  have hcl : ∀ s : ℝ, |s| ≤ 1 →
      belcastroHullProduct (genBowTieMode2Pattern β hβ0 hβ) (raw s) = 1 := fun s _ ↦ by
    have hb1 : r1 s ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan s], by linarith [Real.arctan_lt_pi_div_two s]⟩
    have hb2 : r2 s ∈ Set.Ioo (-Real.pi) Real.pi :=
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan (c * s)],
        by linarith [Real.arctan_lt_pi_div_two (c * s)]⟩
    exact belcastroHullProduct_genBowTieMode2_eq_one_of_eq hβ0 hβ hb1 hb2 (htan s)
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    (genBowTieMode2Pattern β hβ0 hβ) (genBowTieMode2Pattern_sectorAngle_lt_pi β hβ0 hβ)
    hcont h0 one_pos hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ ⟨rfl, htan t.1⟩, fun t ht h0' ↦ ?_⟩
  dsimp [raw, r1] at h0'
  exact ht (arctan_eq_zero_imp'' (by linarith))

/-- At `β = π / 3` (`60°`), both bow tie mode multipliers coincide and equal `-1 / 2` (line 260). -/
theorem genBowTie_modes_eq_at_pi_div_three :
    -Real.cos (Real.pi / 3) = -(1 / (1 + 2 * Real.cos (Real.pi / 3))) ∧
      -Real.cos (Real.pi / 3) = -(1 / 2) := by
  rw [Real.cos_pi_div_three]; norm_num

/-! ### 2. Section 4.3: Generalized opposites `(123123)` (`O_{α,β}`, `eq:opp1`) -/

/-- The generalized opposites degree-6 crease pattern `O_{α,β}` with opposite equal sector angles
`(α, β, π - α - β, α, β, π - α - β)` (`0 < α`, `0 < β`, `α + β < π`). -/
noncomputable def genOppositesPattern (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) : CreasePattern 6 where
  sectorAngle := ![α, β, Real.pi - α - β, α, β, Real.pi - α - β]
  sectorAngle_pos i := by fin_cases i <;> simp <;> linarith
  sum_sectorAngle := by simp [Fin.sum_univ_six]; ring

/-- Sector angles of `genOppositesPattern`. -/
@[simp]
theorem genOppositesPattern_sectorAngle (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (i : Fin 6) :
    (genOppositesPattern α β hα hβ hαβ).sectorAngle i =
      (![α, β, Real.pi - α - β, α, β, Real.pi - α - β] : Fin 6 → ℝ) i := (rfl)

/-- Every sector angle of `genOppositesPattern` is strictly less than `π`. -/
theorem genOppositesPattern_sectorAngle_lt_pi (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (i : Fin 6) :
    (genOppositesPattern α β hα hβ hαβ).sectorAngle i < Real.pi := by
  fin_cases i <;> simp <;> linarith

/-- Cumulative crease angles of `O_{α,β}` match line 276:
`(0, α, α + β, π, π + α, π + α + β)`. -/
@[simp]
theorem creaseAngle_genOppositesPattern (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (i : Fin 6) :
    creaseAngle (genOppositesPattern α β hα hβ hαβ) i =
      (![0, α, α + β, Real.pi, Real.pi + α, Real.pi + α + β] : Fin 6 → ℝ) i := by
  fin_cases i <;> simp [creaseAngle_def, Fin.sum_univ_six]

/-- Off-diagonal entry `A = 2 (sin α v₁ v₂ + sin β v₂ v₃ + sin(α + β) v₁ v₃)` of the 2nd-order
velocity matrix for `O_{α,β}` (line 283). -/
noncomputable def genOppositesSecondOrderCoeff (α β v₁ v₂ v₃ : ℝ) : ℝ :=
  2 * (Real.sin α * v₁ * v₂ + Real.sin β * v₂ * v₃ + Real.sin (α + β) * v₁ * v₃)

/-- Definitional unfolding of `genOppositesSecondOrderCoeff`. -/
theorem genOppositesSecondOrderCoeff_def (α β v₁ v₂ v₃ : ℝ) :
    genOppositesSecondOrderCoeff α β v₁ v₂ v₃ =
      2 * (Real.sin α * v₁ * v₂ + Real.sin β * v₂ * v₃ + Real.sin (α + β) * v₁ * v₃) := (rfl)

/-- **2nd-order velocity matrix identity for `O_{α,β}`** (lines 278--283):
`secondOrderVelMatrix (creaseAngle O_{α,β}) ![v₁, v₂, v₃, v₁, v₂, v₃] =
  ![![0, -A, 0], ![A, 0, 0], ![0, 0, 0]]`. -/
theorem secondOrderVelMatrix_genOpposites (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (v₁ v₂ v₃ : ℝ) :
    secondOrderVelMatrix (creaseAngle (genOppositesPattern α β hα hβ hαβ))
        ![v₁, v₂, v₃, v₁, v₂, v₃] =
      Matrix.of
        ![![0, -genOppositesSecondOrderCoeff α β v₁ v₂ v₃, 0],
          ![genOppositesSecondOrderCoeff α β v₁ v₂ v₃, 0, 0],
          ![0, 0, 0]] := by
  have hsc := Real.sin_sq_add_cos_sq α
  ext a b
  rw [secondOrderVelMatrix_def, genOppositesSecondOrderCoeff_def]
  fin_cases a <;> fin_cases b <;>
    simp only [creaseAngle_genOppositesPattern, add_assoc, Fin.sum_univ_six, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue, cons_val_zero, zero_le, inf_of_le_right,
      sup_of_le_left, cons_val_one, cons_val, inf_of_le_left, sup_of_le_right, Fin.reduceLE,
      Matrix.add_apply, Matrix.smul_apply, infinitesimalGen_mul_apply, Real.sin_zero,
      Real.cos_zero, mul_zero, neg_zero, smul_eq_mul, zero_mul, Real.sin_add, Real.sin_pi,
      Real.cos_pi, neg_mul, one_mul, mul_one, zero_add, add_zero, mul_neg, Real.cos_add,
      neg_add_rev, neg_neg, Nat.succ_eq_add_one, Nat.reduceAdd, of_apply, cons_val',
      cons_val_fin_one] <;>
    first
      | ring1
      | linear_combination -2 * v₂ * v₃ * Real.sin β * hsc
      | linear_combination 2 * v₂ * v₃ * Real.sin β * hsc

/-- The 2nd-order velocity matrix of `O_{α,β}` vanishes if and only if
`sin α v₁ v₂ + sin β v₂ v₃ + sin(α + β) v₁ v₃ = 0`. -/
theorem secondOrderVelMatrix_genOpposites_eq_zero_iff (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (v₁ v₂ v₃ : ℝ) :
    secondOrderVelMatrix (creaseAngle (genOppositesPattern α β hα hβ hαβ))
        ![v₁, v₂, v₃, v₁, v₂, v₃] = 0 ↔
      Real.sin α * v₁ * v₂ + Real.sin β * v₂ * v₃ + Real.sin (α + β) * v₁ * v₃ = 0 := by
  rw [secondOrderVelMatrix_genOpposites]
  constructor
  · intro h
    have h10 := congrFun (congrFun h 1) 0
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.zero_apply, genOppositesSecondOrderCoeff_def] at h10
    linarith
  · intro h
    have hA : genOppositesSecondOrderCoeff α β v₁ v₂ v₃ = 0 := by
      rw [genOppositesSecondOrderCoeff_def, h, mul_zero]
    ext a b; fin_cases a <;> fin_cases b <;> simp [hA]

/-- Half-turn step matrix `M = R_x(ρ₁) R_z(α) R_x(ρ₂) R_z(β) R_x(ρ₃) R_z(π - α - β)` of
`O_{α,β}`. -/
noncomputable def genOppositesStep (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotX ρ₁ * rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ * rotZ (Real.pi - α - β)

/-- Definitional unfolding of `genOppositesStep`. -/
theorem genOppositesStep_def (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    genOppositesStep α β ρ₁ ρ₂ ρ₃ =
      rotX ρ₁ * rotZ α * rotX ρ₂ * rotZ β * rotX ρ₃ * rotZ (Real.pi - α - β) := (rfl)

/-- By 180-degree opposite symmetry, `belcastroHullProduct O_{α,β} ![ρ₁, ρ₂, ρ₃, ρ₁, ρ₂, ρ₃]`
equals `genOppositesStep α β ρ₁ ρ₂ ρ₃ ^ 2`. -/
theorem belcastroHullProduct_genOppositesPattern_eq_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) (ρ₁ ρ₂ ρ₃ : ℝ) :
    belcastroHullProduct (genOppositesPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₁, ρ₂, ρ₃] =
      genOppositesStep α β ρ₁ ρ₂ ρ₃ ^ 2 := by
  simp [belcastroHullProduct_def, genOppositesStep_def, List.ofFn_succ, sq, mul_assoc]

/-- **Exact global trace identity for `O_{α,β}`**:
`Tr(M) + 1 = 4 * (sin α sin(ρ₁/2) sin(ρ₂/2) cos(ρ₃/2) +
  sin β cos(ρ₁/2) sin(ρ₂/2) sin(ρ₃/2) + sin(α + β) sin(ρ₁/2) cos(ρ₂/2) sin(ρ₃/2))^2`. -/
theorem trace_genOppositesStep_add_one (α β ρ₁ ρ₂ ρ₃ : ℝ) :
    Matrix.trace (genOppositesStep α β ρ₁ ρ₂ ρ₃ : Matrix (Fin 3) (Fin 3) ℝ) + 1 =
      4 * (Real.sin α * Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) * Real.cos (ρ₃ / 2) +
        Real.sin β * Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2) * Real.sin (ρ₃ / 2) +
        Real.sin (α + β) * Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) * Real.sin (ρ₃ / 2)) ^ 2 :=
  trace_three_step_add_one α β ρ₁ ρ₂ ρ₃

/-- **Global trace equivalence with Equation `eq:opp1`**: for `ρ₁, ρ₂, ρ₃ ∈ (-π, π)`,
`Tr(genOppositesStep α β ρ₁ ρ₂ ρ₃) = -1` holds if and only if
`sin α tan(ρ₁ / 2) tan(ρ₂ / 2) + sin β tan(ρ₂ / 2) tan(ρ₃ / 2) +
  sin(α + β) tan(ρ₁ / 2) tan(ρ₃ / 2) = 0`. -/
theorem trace_genOppositesStep_eq_neg_one_iff {α β ρ₁ ρ₂ ρ₃ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Ioo (-Real.pi) Real.pi) (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hρ₃ : ρ₃ ∈ Set.Ioo (-Real.pi) Real.pi) :
    Matrix.trace (genOppositesStep α β ρ₁ ρ₂ ρ₃ : Matrix (Fin 3) (Fin 3) ℝ) = -1 ↔
      Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) +
        Real.sin β * Real.tan (ρ₂ / 2) * Real.tan (ρ₃ / 2) +
        Real.sin (α + β) * Real.tan (ρ₁ / 2) * Real.tan (ρ₃ / 2) = 0 := by
  have hc1 : 0 < Real.cos (ρ₁ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₁.1], by linarith [hρ₁.2]⟩
  have hc2 : 0 < Real.cos (ρ₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₂.1], by linarith [hρ₂.2]⟩
  have hc3 : 0 < Real.cos (ρ₃ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₃.1], by linarith [hρ₃.2]⟩
  have hfac :
      Real.sin α * Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) * Real.cos (ρ₃ / 2) +
        Real.sin β * Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2) * Real.sin (ρ₃ / 2) +
        Real.sin (α + β) * Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) * Real.sin (ρ₃ / 2) =
      Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) * Real.cos (ρ₃ / 2) *
        (Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) +
          Real.sin β * Real.tan (ρ₂ / 2) * Real.tan (ρ₃ / 2) +
          Real.sin (α + β) * Real.tan (ρ₁ / 2) * Real.tan (ρ₃ / 2)) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hc1.ne', hc2.ne', hc3.ne']
  calc Matrix.trace (genOppositesStep α β ρ₁ ρ₂ ρ₃ : Matrix (Fin 3) (Fin 3) ℝ) = -1
      ↔ Matrix.trace (genOppositesStep α β ρ₁ ρ₂ ρ₃ : Matrix (Fin 3) (Fin 3) ℝ) + 1 = 0 :=
        ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    _ ↔ Real.sin α * Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2) * Real.cos (ρ₃ / 2) +
          Real.sin β * Real.cos (ρ₁ / 2) * Real.sin (ρ₂ / 2) * Real.sin (ρ₃ / 2) +
          Real.sin (α + β) * Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) * Real.sin (ρ₃ / 2) = 0 := by
        rw [trace_genOppositesStep_add_one, mul_eq_zero, sq_eq_zero_iff]; norm_num
    _ ↔ Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) +
          Real.sin β * Real.tan (ρ₂ / 2) * Real.tan (ρ₃ / 2) +
          Real.sin (α + β) * Real.tan (ρ₁ / 2) * Real.tan (ρ₃ / 2) = 0 := by
        rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero]
        simp [hc1.ne', hc2.ne', hc3.ne']

/-- **Global closure sufficiency for Equation `eq:opp1`**: for all `ρ₁, ρ₂, ρ₃ ∈ (-π, π)`
satisfying Equation `eq:opp1`, `belcastroHullProduct O_{α,β} ![ρ₁, ρ₂, ρ₃, ρ₁, ρ₂, ρ₃] = 1`. -/
theorem belcastroHullProduct_genOpposites_eq_one_of_eq {α β ρ₁ ρ₂ ρ₃ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hαβ : α + β < Real.pi) (hρ₁ : ρ₁ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi) (hρ₃ : ρ₃ ∈ Set.Ioo (-Real.pi) Real.pi)
    (heq : Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) +
      Real.sin β * Real.tan (ρ₂ / 2) * Real.tan (ρ₃ / 2) +
      Real.sin (α + β) * Real.tan (ρ₁ / 2) * Real.tan (ρ₃ / 2) = 0) :
    belcastroHullProduct (genOppositesPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₁, ρ₂, ρ₃] = 1 := by
  rw [belcastroHullProduct_genOppositesPattern_eq_sq hα hβ hαβ, so3_pow_two_eq_one_iff]
  exact Or.inr ((trace_genOppositesStep_eq_neg_one_iff hρ₁ hρ₂ hρ₃).mpr heq)

/-- **Global necessity of Equation `eq:opp1` along continuous rigid foldings**: along any
continuous rigid folding `γ` of `O_{α,β}` through the unfolded state with `(123123)` symmetry,
Equation `eq:opp1` holds at every parameter `t`. -/
theorem genOpposites_eq_of_isRigidFolding {α β a b : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) {γ : Set.Icc a b → Fin 6 → ℝ}
    (hγ : IsRigidFolding (genOppositesPattern α β hα hβ hαβ) a b γ)
    (h0 : ∃ t₀ : Set.Icc a b, γ t₀ = 0)
    (hsym : ∀ t : Set.Icc a b, γ t = ![γ t 0, γ t 1, γ t 2, γ t 0, γ t 1, γ t 2])
    (t : Set.Icc a b) :
    Real.sin α * Real.tan (γ t 0 / 2) * Real.tan (γ t 1 / 2) +
      Real.sin β * Real.tan (γ t 1 / 2) * Real.tan (γ t 2 / 2) +
      Real.sin (α + β) * Real.tan (γ t 0 / 2) * Real.tan (γ t 2 / 2) = 0 := by
  obtain ⟨hab, hcont, hcfg⟩ :=
    (isRigidFolding_iff_forall_inConfigSpace (genOppositesPattern α β hα hβ hαβ) a b γ).mp hγ
  obtain ⟨t₀, ht₀⟩ := h0
  have hsq : ∀ s : Set.Icc a b, genOppositesStep α β (γ s 0) (γ s 1) (γ s 2) ^ 2 = 1 := fun s ↦ by
    have hcl := (hcfg s).belcastroHullProduct_eq_one
    rwa [hsym s, belcastroHullProduct_genOppositesPattern_eq_sq hα hβ hαβ] at hcl
  have htr_cont : Continuous (fun s : Set.Icc a b ↦
      Matrix.trace (genOppositesStep α β (γ s 0) (γ s 1) (γ s 2) : Matrix (Fin 3) (Fin 3) ℝ)) :=
    continuous_trace_three_step α β ((continuous_apply 0).comp hcont)
      ((continuous_apply 1).comp hcont) ((continuous_apply 2).comp hcont)
  have ht₀_tr : Matrix.trace (genOppositesStep α β (γ t₀ 0) (γ t₀ 1) (γ t₀ 2) :
      Matrix (Fin 3) (Fin 3) ℝ) = -1 := by
    rw [ht₀]; simp only [Pi.zero_apply]
    have h := trace_genOppositesStep_add_one α β 0 0 0
    simp at h; linarith
  have htr_neg := trace_eq_neg_one_of_sq_eq_one_on_Icc hab hsq htr_cont ht₀_tr t
  exact (trace_genOppositesStep_eq_neg_one_iff ((hcfg t).mem_Ioo_pi (by decide) 0)
    ((hcfg t).mem_Ioo_pi (by decide) 1) ((hcfg t).mem_Ioo_pi (by decide) 2)).mp htr_neg

/-- **2-DOF realizability of `O_{α,β}`**: there exists `ε > 0` such that for every pair
`(ρ₁, ρ₂) ∈ (0, ε) × (0, ε)`, solving Equation `eq:opp1` for `ρ₃` yields a genuine
non-self-intersecting rigid folded state in `InConfigSpace (genOppositesPattern α β hα hβ hαβ)`. -/
theorem exists_genOpposites_inConfigSpace_2dof {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < Real.pi) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ ρ₁ ∈ Set.Ioo (0 : ℝ) ε, ∀ ρ₂ ∈ Set.Ioo (0 : ℝ) ε,
        let ρ₃ := 2 * Real.arctan (-(Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2)) /
          (Real.sin β * Real.tan (ρ₂ / 2) + Real.sin (α + β) * Real.tan (ρ₁ / 2)))
        InConfigSpace (genOppositesPattern α β hα hβ hαβ) ![ρ₁, ρ₂, ρ₃, ρ₁, ρ₂, ρ₃] := by
  obtain ⟨δ, hδ_pos, _, hreal⟩ := exists_pos_inConfigSpace_of_sectorAngle_lt_pi
    (genOppositesPattern α β hα hβ hαβ) (genOppositesPattern_sectorAngle_lt_pi α β hα hβ hαβ)
  let δ' : ℝ := min δ (Real.pi / 2)
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by positivity)
  have hδ'_le_pi2 : δ' ≤ Real.pi / 2 := min_le_right _ _
  have htanδ'_pos : 0 < Real.tan (δ' / 2) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith [Real.pi_pos])
  have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hsab : 0 < Real.sin (α + β) := Real.sin_pos_of_pos_of_lt_pi (by linarith) hαβ
  let M : ℝ := (Real.sin β / Real.sin α) * Real.tan (δ' / 2)
  have hM_pos : 0 < M := by positivity
  have harctanM_pos : 0 < Real.arctan M := by
    rw [← Real.arctan_zero]; exact Real.arctan_strictMono hM_pos
  let ε : ℝ := min δ' (2 * Real.arctan M)
  have hε_pos : 0 < ε := lt_min hδ'_pos (by linarith)
  refine ⟨ε, hε_pos, fun ρ₁ hρ₁ ρ₂ hρ₂ ↦ ?_⟩
  dsimp only
  set t₁ := Real.tan (ρ₁ / 2)
  set t₂ := Real.tan (ρ₂ / 2)
  set D := Real.sin β * t₂ + Real.sin (α + β) * t₁
  set t₃ := -(Real.sin α * t₁ * t₂) / D
  set ρ₃ := 2 * Real.arctan t₃
  have hρ₁_lt_δ' : ρ₁ < δ' := lt_of_lt_of_le hρ₁.2 (min_le_left _ _)
  have hρ₂_lt_δ' : ρ₂ < δ' := lt_of_lt_of_le hρ₂.2 (min_le_left _ _)
  have ht₁_pos : 0 < t₁ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hρ₁.1]) (by linarith [Real.pi_pos])
  have ht₂_pos : 0 < t₂ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [hρ₂.1]) (by linarith [Real.pi_pos])
  have ht₁_lt_M : t₁ < M := by
    have hlt : ρ₁ / 2 < Real.arctan M := by
      have hle : ε ≤ 2 * Real.arctan M := min_le_right _ _
      linarith [hρ₁.2]
    have h1 : ρ₁ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hρ₁.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
    have h2 : Real.arctan M ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan M, Real.arctan_lt_pi_div_two M⟩
    simpa [t₁, Real.tan_arctan] using Real.strictMonoOn_tan h1 h2 hlt
  have hD_gt : Real.sin β * t₂ < D := by dsimp [D]; linarith [mul_pos hsab ht₁_pos]
  have hD_pos : 0 < D := lt_trans (mul_pos hsb ht₂_pos) hD_gt
  have ht₃_abs : |t₃| < Real.tan (δ' / 2) := by
    have hnum_pos : 0 < Real.sin α * t₁ * t₂ := by positivity
    have habs : |t₃| = Real.sin α * t₁ * t₂ / D := by
      dsimp [t₃]
      rw [abs_div, abs_neg, abs_of_pos hnum_pos, abs_of_pos hD_pos]
    rw [habs, div_lt_iff₀ hD_pos]
    have h1 : Real.sin α * t₁ < Real.sin β * Real.tan (δ' / 2) := by
      have hmul : Real.sin α * t₁ < Real.sin α * M := mul_lt_mul_of_pos_left ht₁_lt_M hsa
      have hval : Real.sin α * M = Real.sin β * Real.tan (δ' / 2) := by
        dsimp [M]; field_simp [hsa.ne']
      linarith
    have h2 : Real.sin α * t₁ * t₂ < Real.sin β * t₂ * Real.tan (δ' / 2) := by
      nlinarith
    nlinarith
  have hρ₃_abs : |ρ₃| < δ' := by
    obtain ⟨hlo, hhi⟩ := abs_lt.mp ht₃_abs
    have ha : Real.arctan t₃ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨Real.neg_pi_div_two_lt_arctan t₃, Real.arctan_lt_pi_div_two t₃⟩
    have hp : δ' / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hnp : -(δ' / 2) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hlt1 : -(δ' / 2) < Real.arctan t₃ := by
      refine (Real.strictMonoOn_tan.lt_iff_lt hnp ha).mp ?_
      simpa [Real.tan_neg, Real.tan_arctan] using hlo
    have hlt2 : Real.arctan t₃ < δ' / 2 := by
      refine (Real.strictMonoOn_tan.lt_iff_lt ha hp).mp ?_
      simpa [Real.tan_arctan] using hhi
    rw [abs_lt]; constructor <;> dsimp [ρ₃] <;> linarith
  refine hreal ![ρ₁, ρ₂, ρ₃, ρ₁, ρ₂, ρ₃] (fun i ↦ ?_) ?_
  · fin_cases i
    · simpa [abs_of_pos hρ₁.1] using lt_of_lt_of_le hρ₁_lt_δ' (min_le_left _ _)
    · simpa [abs_of_pos hρ₂.1] using lt_of_lt_of_le hρ₂_lt_δ' (min_le_left _ _)
    · simpa using lt_of_lt_of_le hρ₃_abs (min_le_left _ _)
    · simpa [abs_of_pos hρ₁.1] using lt_of_lt_of_le hρ₁_lt_δ' (min_le_left _ _)
    · simpa [abs_of_pos hρ₂.1] using lt_of_lt_of_le hρ₂_lt_δ' (min_le_left _ _)
    · simpa using lt_of_lt_of_le hρ₃_abs (min_le_left _ _)
  · refine belcastroHullProduct_genOpposites_eq_one_of_eq hα hβ hαβ
      ⟨by linarith [hρ₁.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hρ₂.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan t₃], by linarith [Real.arctan_lt_pi_div_two t₃]⟩
      ?_
    have htan3 : Real.tan (ρ₃ / 2) = t₃ := by
      dsimp [ρ₃]; rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]
    rw [htan3]
    change Real.sin α * t₁ * t₂ + Real.sin β * t₂ * t₃ + Real.sin (α + β) * t₁ * t₃ = 0
    dsimp [t₃, D]
    field_simp [hD_pos.ne']
    ring

/-- **Bow tie Mode 1 specialization of `eq:opp1`** (line 292): setting `β = π - 2α` (`0 < α < π/2`)
and `ρ₃ = ρ₂` (with `tan(ρ₂ / 2) ≠ 0`) reduces Equation `eq:opp1` to
`tan(ρ₁ / 2) = -cos α * tan(ρ₂ / 2)`. -/
theorem genOpposites_eq_bowTie_mode1 {α ρ₁ ρ₂ : ℝ} (hα0 : 0 < α) (hα : α < Real.pi / 2)
    (ht₂ : Real.tan (ρ₂ / 2) ≠ 0) :
    Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) +
        Real.sin (Real.pi - 2 * α) * Real.tan (ρ₂ / 2) * Real.tan (ρ₂ / 2) +
        Real.sin (α + (Real.pi - 2 * α)) * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) = 0 ↔
      Real.tan (ρ₁ / 2) = -Real.cos α * Real.tan (ρ₂ / 2) := by
  have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hsum : α + (Real.pi - 2 * α) = Real.pi - α := by ring
  rw [hsum, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul]
  have hfac :
      Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) +
          2 * Real.sin α * Real.cos α * Real.tan (ρ₂ / 2) * Real.tan (ρ₂ / 2) +
          Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) =
        2 * Real.sin α * Real.tan (ρ₂ / 2) *
          (Real.tan (ρ₁ / 2) + Real.cos α * Real.tan (ρ₂ / 2)) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp only [OfNat.ofNat_ne_zero, hsa.ne', ht₂, or_self, false_or]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Bow tie Mode 2 specialization of `eq:opp1` (`ρ₃ = ρ₁`)** (line 292): setting `β = π - 2α`
(`0 < α < π/2`) and `ρ₃ = ρ₁` (with `tan(ρ₁ / 2) ≠ 0`) reduces Equation `eq:opp1` to
`tan(ρ₂ / 2) = -(1 / (1 + 2 * cos α)) * tan(ρ₁ / 2)`. -/
theorem genOpposites_eq_bowTie_mode2_of_eq_three {α ρ₁ ρ₂ : ℝ} (hα0 : 0 < α)
    (hα : α < Real.pi / 2) (ht₁ : Real.tan (ρ₁ / 2) ≠ 0) :
    Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) +
        Real.sin (Real.pi - 2 * α) * Real.tan (ρ₂ / 2) * Real.tan (ρ₁ / 2) +
        Real.sin (α + (Real.pi - 2 * α)) * Real.tan (ρ₁ / 2) * Real.tan (ρ₁ / 2) = 0 ↔
      Real.tan (ρ₂ / 2) = -(1 / (1 + 2 * Real.cos α)) * Real.tan (ρ₁ / 2) := by
  have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have h12 : 1 + 2 * Real.cos α ≠ 0 := by linarith
  have hsum : α + (Real.pi - 2 * α) = Real.pi - α := by ring
  rw [hsum, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul]
  have hfac :
      Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₂ / 2) +
          2 * Real.sin α * Real.cos α * Real.tan (ρ₂ / 2) * Real.tan (ρ₁ / 2) +
          Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₁ / 2) =
        Real.sin α * Real.tan (ρ₁ / 2) *
          ((1 + 2 * Real.cos α) * Real.tan (ρ₂ / 2) + Real.tan (ρ₁ / 2)) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  simp only [hsa.ne', ht₁, or_self, false_or]
  exact ⟨fun h ↦ by field_simp [h12]; linarith, fun h ↦ by rw [h]; field_simp [h12]; ring⟩

/-- **Bow tie Mode 2 specialization of `eq:opp1` (`ρ₂ = ρ₁`)** (line 292): setting `β = π - 2α`
(`0 < α < π/2`) and `ρ₂ = ρ₁` (with `tan(ρ₁ / 2) ≠ 0`) reduces Equation `eq:opp1` to
`tan(ρ₃ / 2) = -(1 / (1 + 2 * cos α)) * tan(ρ₁ / 2)`. -/
theorem genOpposites_eq_bowTie_mode2_of_eq_two {α ρ₁ ρ₃ : ℝ} (hα0 : 0 < α)
    (hα : α < Real.pi / 2) (ht₁ : Real.tan (ρ₁ / 2) ≠ 0) :
    Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₁ / 2) +
        Real.sin (Real.pi - 2 * α) * Real.tan (ρ₁ / 2) * Real.tan (ρ₃ / 2) +
        Real.sin (α + (Real.pi - 2 * α)) * Real.tan (ρ₁ / 2) * Real.tan (ρ₃ / 2) = 0 ↔
      Real.tan (ρ₃ / 2) = -(1 / (1 + 2 * Real.cos α)) * Real.tan (ρ₁ / 2) := by
  have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hca : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
  have h12 : 1 + 2 * Real.cos α ≠ 0 := by linarith
  have hsum : α + (Real.pi - 2 * α) = Real.pi - α := by ring
  rw [hsum, Real.sin_pi_sub, Real.sin_pi_sub, Real.sin_two_mul]
  have hfac :
      Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₁ / 2) +
          2 * Real.sin α * Real.cos α * Real.tan (ρ₁ / 2) * Real.tan (ρ₃ / 2) +
          Real.sin α * Real.tan (ρ₁ / 2) * Real.tan (ρ₃ / 2) =
        Real.sin α * Real.tan (ρ₁ / 2) *
          ((1 + 2 * Real.cos α) * Real.tan (ρ₃ / 2) + Real.tan (ρ₁ / 2)) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  simp only [hsa.ne', ht₁, or_self, false_or]
  exact ⟨fun h ↦ by field_simp [h12]; linarith, fun h ↦ by rw [h]; field_simp [h12]; ring⟩

end Papers.arxiv_2108_12483
