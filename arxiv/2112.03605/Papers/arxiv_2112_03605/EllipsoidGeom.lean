module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Convex.Ellipsoid
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Star.Real

/-!
# Finite-Precision Central-Cut Ellipsoid Geometry

Elementary Loewner-order, containment, volume-shrinkage, rounding-error, and polytope-perturbation
lemmas supporting Khachiyan's finite-precision ellipsoid method for rational linear-programming
feasibility.

All proofs use direct quadratic-form estimates on top of
`CslibFrontier.Foundations.Analysis.Convex.Ellipsoid` and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution`.

## Main results

* `Papers.arxiv_2112_03605.EllipsoidGeom.loewner_inv_antitone`: Loewner antitonicity of the
  inverse of real positive definite matrices.
* `Papers.arxiv_2112_03605.EllipsoidGeom.ellipsoid_mono_shape`: monotonicity of `Matrix.ellipsoid`
  in its shape matrix.
* `Papers.arxiv_2112_03605.EllipsoidGeom.ellipsoid_shift_subset`: containment of a shifted
  ellipsoid inside a dilated one.
* `Papers.arxiv_2112_03605.EllipsoidGeom.centralCutShape_quadForm_bounds`: universal spectral
  bounds `(1 / 4) A ≼ centralCutShape A a ≼ 2 A`.
* `Papers.arxiv_2112_03605.EllipsoidGeom.rounded_step_spec`: one rounded finite-precision
  central-cut step preserves positive definiteness, containment, spectral bounds, center norm
  growth, and strict volume shrinkage by `exp (-1 / (4 * (n + 1)))`.
* `Papers.arxiv_2112_03605.EllipsoidGeom.perturbedPolytope_empty_of_infeasible` and
  `Papers.arxiv_2112_03605.EllipsoidGeom.perturbedPolytope_balls_of_feasible`: perturbation
  reduction of rational LP feasibility to full-dimensional ball-sandwiched feasibility.
-/

public section

namespace Papers.arxiv_2112_03605

namespace EllipsoidGeom

open Matrix MeasureTheory Finset
open scoped Nat

section QuadForm

variable {ι : Type*} [Fintype ι]

/-- Symmetric quadratic-form inequality `B ≼ A` on `ι → ℝ`. -/
@[expose] def ShapeLe (B A : Matrix ι ι ℝ) : Prop :=
  ∀ v : ι → ℝ, v ⬝ᵥ (B *ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)

theorem ShapeLe.refl (A : Matrix ι ι ℝ) : ShapeLe A A :=
  fun _ => le_rfl

theorem ShapeLe.trans {A B C : Matrix ι ι ℝ} (hAB : ShapeLe A B) (hBC : ShapeLe B C) :
    ShapeLe A C :=
  fun v => (hAB v).trans (hBC v)

/-- Quadratic-form bound from an entrywise bound `|E i j| ≤ δ`. -/
theorem abs_quadForm_le_of_entry_le {E : Matrix ι ι ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hE : ∀ i j, |E i j| ≤ δ) (v : ι → ℝ) :
    |v ⬝ᵥ (E *ᵥ v)| ≤ (Fintype.card ι : ℝ) * δ * (v ⬝ᵥ v) := by
  have hcs : (∑ i : ι, |v i|) ^ 2 ≤ (Fintype.card ι : ℝ) * (v ⬝ᵥ v) := by
    have hnn : (0 : ℝ) ≤ ∑ i : ι, ∑ j : ι, (|v i| - |v j|) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : ι, ∑ j : ι, (|v i| - |v j|) ^ 2 =
        2 * ((Fintype.card ι : ℝ) * (v ⬝ᵥ v) - (∑ i : ι, |v i|) ^ 2) := by
      have hsq : ∀ i j : ι, (|v i| - |v j|) ^ 2 = (v i) ^ 2 + (v j) ^ 2 - 2 * (|v i| * |v j|) := by
        intro i j
        have h1 : |v i| ^ 2 = (v i) ^ 2 := sq_abs (v i)
        have h2 : |v j| ^ 2 = (v j) ^ 2 := sq_abs (v j)
        nlinarith
      simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, Finset.card_univ]
      have hvdot : v ⬝ᵥ v = ∑ i : ι, (v i) ^ 2 := by simp [dotProduct, sq]
      rw [hvdot, sq]
      ring
    linarith
  have hsum : |v ⬝ᵥ (E *ᵥ v)| ≤ δ * (∑ i : ι, |v i|) ^ 2 := by
    calc |v ⬝ᵥ (E *ᵥ v)|
        = |∑ i : ι, ∑ j : ι, v i * (E i j * v j)| := by
          simp [dotProduct, mulVec, Finset.mul_sum]
      _ ≤ ∑ i : ι, |∑ j : ι, v i * (E i j * v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, |v i * (E i j * v j)| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, ∑ j : ι, δ * (|v i| * |v j|) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul]
          have h1 : |E i j| * |v j| ≤ δ * |v j| :=
            mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg _)
          have h2 : |v i| * (|E i j| * |v j|) ≤ |v i| * (δ * |v j|) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          linarith
      _ = δ * (∑ i : ι, |v i|) ^ 2 := by
          simp only [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          ring
  calc |v ⬝ᵥ (E *ᵥ v)| ≤ δ * (∑ i : ι, |v i|) ^ 2 := hsum
    _ ≤ δ * ((Fintype.card ι : ℝ) * (v ⬝ᵥ v)) := mul_le_mul_of_nonneg_left hcs hδ
    _ = (Fintype.card ι : ℝ) * δ * (v ⬝ᵥ v) := by ring

/-- Universal spectral bounds for the exact central-cut shape:
`(1 / 4) • A ≼ centralCutShape A a ≼ 2 • A`. -/
theorem centralCutShape_quadForm_bounds {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ}
    (ha : a ≠ 0) :
    ShapeLe ((1 / 4 : ℝ) • A) (centralCutShape A a) ∧
    ShapeLe (centralCutShape A a) ((2 : ℝ) • A) := by
  classical
  have hcard_pos : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun _ => ha (Subsingleton.elim _ _))
  by_cases h1 : Fintype.card ι = 1
  · rw [centralCutShape_of_card_eq_one hA ha h1]
    refine ⟨ShapeLe.refl _, fun v => ?_⟩
    have hnn : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
      simpa using hA.posSemidef.dotProduct_mulVec_nonneg v
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  · have h2 : 2 ≤ Fintype.card ι := by omega
    have h2R : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast h2
    set n : ℝ := (Fintype.card ι : ℝ)
    set b := centralCutDir A a
    have hden_pos : 0 < a ⬝ᵥ (A *ᵥ a) := by
      simpa [star_trivial] using hA.dotProduct_mulVec_pos ha
    have hnn_pos : 0 < n ^ 2 - 1 := by nlinarith
    have hcs (v : ι → ℝ) : (v ⬝ᵥ b) ^ 2 ≤ v ⬝ᵥ (A *ᵥ v) := by
      have h1 := hA.star_dotProduct_mulVec_mul_le v a
      have hvb : v ⬝ᵥ b = (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (v ⬝ᵥ (A *ᵥ a)) := by
        simp [b, centralCutDir, dotProduct_smul, smul_eq_mul]
      rw [hvb, mul_pow, inv_pow, Real.sq_sqrt hden_pos.le]
      rw [inv_mul_le_iff₀ hden_pos, mul_comm (a ⬝ᵥ (A *ᵥ a))]
      simpa [star_trivial, sq] using h1
    have hvec (v : ι → ℝ) : v ⬝ᵥ (vecMulVec b b *ᵥ v) = (v ⬝ᵥ b) ^ 2 := by
      rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul, dotProduct_comm b v, sq]
    have hexp (v : ι → ℝ) : v ⬝ᵥ (centralCutShape A a *ᵥ v) =
        (n ^ 2 / (n ^ 2 - 1)) * (v ⬝ᵥ (A *ᵥ v) - (v ⬝ᵥ b) ^ 2) +
        (n / (n + 1)) ^ 2 * (v ⬝ᵥ b) ^ 2 := by
      rw [centralCutShape_of_two_le_card A a h2]
      simp only [smul_mulVec, sub_mulVec, dotProduct_smul, dotProduct_sub, smul_eq_mul]
      change (n ^ 2 / (n ^ 2 - 1)) * (v ⬝ᵥ (A *ᵥ v) - (2 / (n + 1)) * (v ⬝ᵥ (vecMulVec b b *ᵥ v)))
        = _
      rw [hvec v]
      have hn1 : n + 1 ≠ 0 := by linarith
      have hnn0 : n ^ 2 - 1 ≠ 0 := hnn_pos.ne'
      field_simp
      ring
    have hα_ge : (1 : ℝ) ≤ n ^ 2 / (n ^ 2 - 1) := by
      rw [one_le_div hnn_pos]; linarith
    have hα_le : n ^ 2 / (n ^ 2 - 1) ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hnn_pos (by norm_num)]; nlinarith
    have hβ_ge : (1 / 4 : ℝ) ≤ (n / (n + 1)) ^ 2 := by
      have h : (1 / 2 : ℝ) ≤ n / (n + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
      nlinarith
    have hβ_le : (n / (n + 1)) ^ 2 ≤ 1 := by
      have h : n / (n + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have h0 : 0 ≤ n / (n + 1) := by positivity
      nlinarith
    constructor <;> intro v
    · have hq := hcs v
      have hs : 0 ≤ (v ⬝ᵥ b) ^ 2 := sq_nonneg _
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hexp v]
      nlinarith
    · have hq := hcs v
      have hs : 0 ≤ (v ⬝ᵥ b) ^ 2 := sq_nonneg _
      simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hexp v]
      nlinarith

variable [DecidableEq ι]

/-- Positive definiteness from symmetry and a strict lower quadratic-form bound `c • 1 ≼ A`. -/
theorem posDef_of_isSymm_of_lower {A : Matrix ι ι ℝ} (hsym : A.IsSymm) {c : ℝ} (hc : 0 < c)
    (hlow : ShapeLe (c • (1 : Matrix ι ι ℝ)) A) : A.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hsym.eq, ?_⟩
  intro x hx
  have h1 : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
    simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hlow x
  have hxx : 0 < x ⬝ᵥ x := by
    simpa [star_trivial, one_mulVec] using (PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hx
  have hpos : 0 < c * (x ⬝ᵥ x) := mul_pos hc hxx
  simpa [star_trivial] using hpos.trans_le h1

/-- Entrywise bound on a positive definite matrix from an upper spectral bound. -/
theorem abs_entry_le_of_shapeLe_smul_one {A : Matrix ι ι ℝ} (hA : A.PosDef) {M : ℝ}
    (hM : 0 ≤ M) (hupper : ShapeLe A (M • (1 : Matrix ι ι ℝ))) (i j : ι) :
    |A i j| ≤ M := by
  have hcs := hA.star_dotProduct_mulVec_mul_le (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hii : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single i (1 : ℝ)) = A i i := by
    simp [mulVec_single]
  have hjj : Pi.single j (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j (1 : ℝ)) = A j j := by
    simp [mulVec_single]
  have hij : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single j (1 : ℝ)) = A i j := by
    simp [mulVec_single]
  have hle_i : A i i ≤ M := by
    have := hupper (Pi.single i (1 : ℝ))
    simpa [hii, smul_mulVec, one_mulVec, dotProduct_smul] using this
  have hle_j : A j j ≤ M := by
    have := hupper (Pi.single j (1 : ℝ))
    simpa [hjj, smul_mulVec, one_mulVec, dotProduct_smul] using this
  have hnn_i : 0 ≤ A i i := by
    simpa [hii] using hA.posSemidef.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  have hnn_j : 0 ≤ A j j := by
    simpa [hjj] using hA.posSemidef.dotProduct_mulVec_nonneg (Pi.single j (1 : ℝ))
  have hsq : (A i j) ^ 2 ≤ M ^ 2 := by
    have h1 : (A i j) ^ 2 ≤ A i i * A j j := by
      simpa [star_trivial, hii, hjj, hij, sq] using hcs
    nlinarith
  exact abs_le_of_sq_le_sq hsq hM

/-- Loewner antitonicity of matrix inverse on real positive definite matrices:
if `0 ≺ B ≼ A`, then `A⁻¹ ≼ B⁻¹`. -/
theorem loewner_inv_antitone {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hBA : ShapeLe B A) : ShapeLe A⁻¹ B⁻¹ := by
  intro v
  set u := A⁻¹ *ᵥ v with hu_def
  set w := B⁻¹ *ᵥ v with hw_def
  have hAu : A *ᵥ u = v := by
    rw [hu_def, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det A).mp hA.isUnit),
      one_mulVec]
  have hBw : B *ᵥ w = v := by
    rw [hw_def, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det B).mp hB.isUnit),
      one_mulVec]
  have hnn : 0 ≤ (u - w) ⬝ᵥ (B *ᵥ (u - w)) := by
    simpa using hB.posSemidef.dotProduct_mulVec_nonneg (u - w)
  have hsymB : u ⬝ᵥ (B *ᵥ w) = w ⬝ᵥ (B *ᵥ u) :=
    hB.isHermitian.isSymm.dotProduct_mulVec_comm
  have hsymA : u ⬝ᵥ v = v ⬝ᵥ u := dotProduct_comm u v
  have hsymW : w ⬝ᵥ v = v ⬝ᵥ w := dotProduct_comm w v
  have hwu : w ⬝ᵥ (B *ᵥ u) = v ⬝ᵥ u := by rw [← hsymB, hBw, hsymA]
  have hexp : (u - w) ⬝ᵥ (B *ᵥ (u - w)) =
      u ⬝ᵥ (B *ᵥ u) - 2 * (v ⬝ᵥ u) + v ⬝ᵥ w := by
    simp only [mulVec_sub, dotProduct_sub, sub_dotProduct, hBw, hwu, hsymA, hsymW]
    ring
  have huBA : u ⬝ᵥ (B *ᵥ u) ≤ v ⬝ᵥ u := by
    have h1 := hBA u
    rw [hAu, hsymA] at h1
    exact h1
  linarith

/-- Monotonicity of `Matrix.ellipsoid` in its positive definite shape matrix. -/
theorem ellipsoid_mono_shape {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ShapeLe A B) (c : ι → ℝ) :
    ellipsoid A c ⊆ ellipsoid B c := by
  intro x hx
  rw [mem_ellipsoid] at hx ⊢
  exact (loewner_inv_antitone hB hA hAB (x - c)).trans hx

/-- Containment of a shifted ellipsoid in a dilated ellipsoid: if `0 < t` and
`(c₁ - c₂)ᵀ A⁻¹ (c₁ - c₂) ≤ t² / (1 + t)`, then `E(A, c₁) ⊆ E((1 + 2t) • A, c₂)`. -/
theorem ellipsoid_shift_subset {A : Matrix ι ι ℝ} (hA : A.PosDef) {c₁ c₂ : ι → ℝ} {t : ℝ}
    (ht : 0 < t)
    (hshift : (c₁ - c₂) ⬝ᵥ (A⁻¹ *ᵥ (c₁ - c₂)) ≤ t ^ 2 / (1 + t)) :
    ellipsoid A c₁ ⊆ ellipsoid ((1 + 2 * t) • A) c₂ := by
  have hscale : 0 < 1 + 2 * t := by linarith
  have hinv : ((1 + 2 * t) • A)⁻¹ = (1 + 2 * t)⁻¹ • A⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hscale.ne', one_smul,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).mp hA.isUnit)]
  intro x hx
  rw [mem_ellipsoid] at hx ⊢
  rw [hinv, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ hscale, mul_one]
  set u := x - c₁
  set d := c₁ - c₂
  have hdecomp : x - c₂ = u + d := by simp [u, d]
  rw [hdecomp]
  have hnn : 0 ≤ (t • u - d) ⬝ᵥ (A⁻¹ *ᵥ (t • u - d)) := by
    simpa using hA.inv.posSemidef.dotProduct_mulVec_nonneg (t • u - d)
  have hsym : u ⬝ᵥ (A⁻¹ *ᵥ d) = d ⬝ᵥ (A⁻¹ *ᵥ u) :=
    hA.inv.isHermitian.isSymm.dotProduct_mulVec_comm
  have hquad : (u + d) ⬝ᵥ (A⁻¹ *ᵥ (u + d)) =
      u ⬝ᵥ (A⁻¹ *ᵥ u) + 2 * (u ⬝ᵥ (A⁻¹ *ᵥ d)) + d ⬝ᵥ (A⁻¹ *ᵥ d) := by
    simp only [mulVec_add, dotProduct_add, add_dotProduct, hsym]
    ring
  have hnn_exp : 0 ≤ t ^ 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) - 2 * t * (u ⬝ᵥ (A⁻¹ *ᵥ d)) +
      d ⬝ᵥ (A⁻¹ *ᵥ d) := by
    have h1 : (t • u - d) ⬝ᵥ (A⁻¹ *ᵥ (t • u - d)) =
        t ^ 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) - 2 * t * (u ⬝ᵥ (A⁻¹ *ᵥ d)) + d ⬝ᵥ (A⁻¹ *ᵥ d) := by
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, hsym]
      ring
    linarith
  have hcross : 2 * (u ⬝ᵥ (A⁻¹ *ᵥ d)) ≤
      t * (u ⬝ᵥ (A⁻¹ *ᵥ u)) + t⁻¹ * (d ⬝ᵥ (A⁻¹ *ᵥ d)) := by
    have hdiv := div_nonneg hnn_exp ht.le
    have hEq : (t ^ 2 * (u ⬝ᵥ (A⁻¹ *ᵥ u)) - 2 * t * (u ⬝ᵥ (A⁻¹ *ᵥ d)) + d ⬝ᵥ (A⁻¹ *ᵥ d)) / t =
        t * (u ⬝ᵥ (A⁻¹ *ᵥ u)) - 2 * (u ⬝ᵥ (A⁻¹ *ᵥ d)) + t⁻¹ * (d ⬝ᵥ (A⁻¹ *ᵥ d)) := by
      field_simp
    linarith
  have h1t : 0 < 1 + t := by linarith
  have hterm : (1 + t⁻¹) * (d ⬝ᵥ (A⁻¹ *ᵥ d)) ≤ t := by
    have h1 : (1 + t⁻¹) * (t ^ 2 / (1 + t)) = t := by field_simp; ring
    calc (1 + t⁻¹) * (d ⬝ᵥ (A⁻¹ *ᵥ d))
        ≤ (1 + t⁻¹) * (t ^ 2 / (1 + t)) :=
          mul_le_mul_of_nonneg_left hshift (by positivity)
      _ = t := h1
  have hu_le : u ⬝ᵥ (A⁻¹ *ᵥ u) ≤ 1 := hx
  nlinarith

/-- Coordinate bound on the central-cut direction vector: `|b_i| ≤ √M` whenever `A ≼ M • 1`. -/
theorem abs_centralCutDir_le {A : Matrix ι ι ℝ} (hA : A.PosDef) {a : ι → ℝ} (ha : a ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) (hupper : ShapeLe A (M • (1 : Matrix ι ι ℝ))) (i : ι) :
    |centralCutDir A a i| ≤ Real.sqrt M := by
  have hden_pos : 0 < a ⬝ᵥ (A *ᵥ a) := by
    simpa [star_trivial] using hA.dotProduct_mulVec_pos ha
  have hcs := hA.star_dotProduct_mulVec_mul_le (Pi.single i (1 : ℝ)) a
  have hii : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ Pi.single i (1 : ℝ)) = A i i := by
    simp [mulVec_single]
  have hia : Pi.single i (1 : ℝ) ⬝ᵥ (A *ᵥ a) = (A *ᵥ a) i := by
    simp
  have hle_i : A i i ≤ M := by
    have := hupper (Pi.single i (1 : ℝ))
    simpa [hii, smul_mulVec, one_mulVec, dotProduct_smul] using this
  have hsq : (centralCutDir A a i) ^ 2 ≤ M := by
    simp only [centralCutDir, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow,
      Real.sq_sqrt hden_pos.le]
    rw [inv_mul_le_iff₀ hden_pos]
    have h1 : ((A *ᵥ a) i) ^ 2 ≤ A i i * (a ⬝ᵥ (A *ᵥ a)) := by
      simpa [star_trivial, hii, hia, sq] using hcs
    nlinarith
  exact abs_le_of_sq_le_sq (by simpa [Real.sq_sqrt hM] using hsq) (Real.sqrt_nonneg M)

/-- Volume scaling of an ellipsoid under positive scalar dilation `γ • A`. -/
theorem volume_ellipsoid_smul {A : Matrix ι ι ℝ} (hA : A.PosDef) {γ : ℝ} (hγ : 0 < γ)
    (c₁ c₂ : ι → ℝ) :
    volume (ellipsoid (γ • A) c₁) =
      ENNReal.ofReal (Real.sqrt (γ ^ Fintype.card ι)) * volume (ellipsoid A c₂) := by
  rw [volume_ellipsoid (hA.smul hγ) c₁, volume_ellipsoid hA c₂, det_smul,
    Real.sqrt_mul (pow_nonneg hγ.le _), ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]

/-- One rounded finite-precision central-cut step preserves positive definiteness, spectral bounds,
half-ellipsoid containment, center-norm growth, and strict volume shrinkage by
`exp (-1 / (4 * (n + 1)))`. -/
theorem rounded_step_spec {A A' : Matrix ι ι ℝ} (hA : A.PosDef) (hA'_sym : A'.IsSymm)
    {c c' a : ι → ℝ} (ha : a ≠ 0)
    {lmin lmax δ_M δ_c : ℝ} (hlmin : 0 < lmin) (hlmax : 0 < lmax)
    (hδM_nn : 0 ≤ δ_M) (hδc_nn : 0 ≤ δ_c)
    (hlow : ShapeLe (lmin • (1 : Matrix ι ι ℝ)) A)
    (hupp : ShapeLe A (lmax • (1 : Matrix ι ι ℝ)))
    (hM_err : ∀ i j,
      |A' i j - ((1 + 3 / (8 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) •
        centralCutShape A a) i j| ≤ δ_M)
    (hM_tol : (Fintype.card ι : ℝ) * δ_M ≤
      (1 / (8 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) * (lmin / 4))
    (hc_err : ∀ i, |c' i - centralCutCenter A c a i| ≤ δ_c)
    (hc_tol : 8 * (Fintype.card ι : ℝ) * δ_c ^ 2 ≤
      (1 / (8 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1))) ^ 2 * lmin) :
    A'.PosDef ∧
    ShapeLe ((lmin / 4) • (1 : Matrix ι ι ℝ)) A' ∧
    ShapeLe A' ((4 * lmax) • (1 : Matrix ι ι ℝ)) ∧
    ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c' ∧
    volume (ellipsoid A' c') <
      ENNReal.ofReal (Real.exp (-1 / (4 * ((Fintype.card ι : ℝ) + 1)))) *
        volume (ellipsoid A c) ∧
    ∀ i, |c' i| ≤ |c i| + Real.sqrt lmax + δ_c := by
  have hcard_pos : 0 < Fintype.card ι :=
    Fintype.card_pos_iff.2 (not_isEmpty_iff.1 fun _ => ha (Subsingleton.elim _ _))
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hcard_pos
  set η : ℝ := 1 / (8 * n * (n + 1))
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 16 := by
    rw [show η = 1 / (8 * n * (n + 1)) from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set A_id := centralCutShape A a
  set c_id := centralCutCenter A c a
  have hAid_pd : A_id.PosDef := hA.centralCutShape ha
  obtain ⟨hAid_low_A, hAid_upp_A⟩ := centralCutShape_quadForm_bounds hA ha
  have hAid_low : ShapeLe ((lmin / 4) • (1 : Matrix ι ι ℝ)) A_id := by
    intro v
    have h1 := hlow v
    have h2 := hAid_low_A v
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    linarith
  have hAid_upp : ShapeLe A_id ((2 * lmax) • (1 : Matrix ι ι ℝ)) := by
    intro v
    have h1 := hupp v
    have h2 := hAid_upp_A v
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    linarith
  set E := A' - (1 + 3 * η) • A_id
  have hE_entry (i j : ι) : |E i j| ≤ δ_M := by
    have h1 := hM_err i j
    have hcoef : (1 : ℝ) + 3 * η = 1 + 3 / (8 * n * (n + 1)) := by
      simp only [η]; ring
    simpa only [E, Matrix.sub_apply, hcoef] using h1
  have hE_quad (v : ι → ℝ) : |v ⬝ᵥ (E *ᵥ v)| ≤ η * (v ⬝ᵥ (A_id *ᵥ v)) := by
    have h1 := abs_quadForm_le_of_entry_le hδM_nn hE_entry v
    have h2 : (lmin / 4) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A_id *ᵥ v) := by
      simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hAid_low v
    have hvv : 0 ≤ v ⬝ᵥ v := by
      simpa [one_mulVec] using (PosDef.one (n := ι) (R := ℝ)).posSemidef.dotProduct_mulVec_nonneg v
    have h3 : n * δ_M * (v ⬝ᵥ v) ≤ η * ((lmin / 4) * (v ⬝ᵥ v)) := by
      calc n * δ_M * (v ⬝ᵥ v) ≤ (η * (lmin / 4)) * (v ⬝ᵥ v) :=
            mul_le_mul_of_nonneg_right hM_tol hvv
        _ = η * ((lmin / 4) * (v ⬝ᵥ v)) := by ring
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left h2 hη_pos.le))
  have hA'_split (v : ι → ℝ) :
      v ⬝ᵥ (A' *ᵥ v) = (1 + 3 * η) * (v ⬝ᵥ (A_id *ᵥ v)) + v ⬝ᵥ (E *ᵥ v) := by
    have hEq : A' = (1 + 3 * η) • A_id + E := by simp [E]
    conv_lhs => rw [hEq]
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hA'_ge_dil : ShapeLe ((1 + 2 * η) • A_id) A' := by
    intro v
    have habs := (abs_le.mp (hE_quad v)).1
    rw [hA'_split v]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  have hA'_le_dil : ShapeLe A' ((1 + 4 * η) • A_id) := by
    intro v
    have habs := (abs_le.mp (hE_quad v)).2
    rw [hA'_split v]
    simp only [smul_mulVec, dotProduct_smul, smul_eq_mul]
    linarith
  have hA'_low : ShapeLe ((lmin / 4) • (1 : Matrix ι ι ℝ)) A' := by
    intro v
    have h1 := hA'_ge_dil v
    have h2 := hAid_low v
    have hnn : 0 ≤ v ⬝ᵥ (A_id *ᵥ v) := by
      simpa using hAid_pd.posSemidef.dotProduct_mulVec_nonneg v
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    nlinarith
  have hA'_pd : A'.PosDef := posDef_of_isSymm_of_lower hA'_sym (by positivity) hA'_low
  have hA'_upp : ShapeLe A' ((4 * lmax) • (1 : Matrix ι ι ℝ)) := by
    intro v
    have h1 := hA'_le_dil v
    have h2 := hAid_upp v
    have hnn : 0 ≤ v ⬝ᵥ (A_id *ᵥ v) := by
      simpa using hAid_pd.posSemidef.dotProduct_mulVec_nonneg v
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2 ⊢
    nlinarith
  have hcontain : ellipsoid A c ∩ {x | a ⬝ᵥ x ≤ a ⬝ᵥ c} ⊆ ellipsoid A' c' := by
    have hstep1 := ellipsoid_inter_halfspace_subset hA ha c
    have hinv_upp : ShapeLe A_id⁻¹ ((4 / lmin) • (1 : Matrix ι ι ℝ)) := by
      have hinv1 : ((lmin / 4) • (1 : Matrix ι ι ℝ))⁻¹ = (4 / lmin) • (1 : Matrix ι ι ℝ) := by
        refine inv_eq_left_inv ?_
        rw [smul_mul_smul_comm, Matrix.one_mul,
          show (4 / lmin) * (lmin / 4) = 1 by field_simp, one_smul]
      rw [← hinv1]
      exact loewner_inv_antitone hAid_pd (PosDef.one.smul (by positivity)) hAid_low
    have hdiff_sq : (c_id - c') ⬝ᵥ (c_id - c') ≤ n * δ_c ^ 2 := by
      calc (c_id - c') ⬝ᵥ (c_id - c')
          = ∑ i : ι, (c_id i - c' i) ^ 2 := by simp [dotProduct, sq]
        _ ≤ ∑ _i : ι, δ_c ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hci : |c_id i - c' i| ≤ δ_c := by
              rw [abs_sub_comm]; exact hc_err i
            exact sq_le_sq.mpr (by rwa [abs_of_nonneg hδc_nn])
        _ = n * δ_c ^ 2 := by simp [n]
    have hshift : (c_id - c') ⬝ᵥ (A_id⁻¹ *ᵥ (c_id - c')) ≤ η ^ 2 / (1 + η) := by
      have h1 : (c_id - c') ⬝ᵥ (A_id⁻¹ *ᵥ (c_id - c')) ≤
          (4 / lmin) * ((c_id - c') ⬝ᵥ (c_id - c')) := by
        simpa [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] using hinv_upp (c_id - c')
      have h2 : (4 / lmin) * ((c_id - c') ⬝ᵥ (c_id - c')) ≤ (4 / lmin) * (n * δ_c ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_sq (by positivity)
      have h3 : (4 / lmin) * (n * δ_c ^ 2) ≤ η ^ 2 / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ hlmin (by norm_num)]
        linarith
      have h4 : η ^ 2 / 2 ≤ η ^ 2 / (1 + η) :=
        div_le_div_of_nonneg_left (sq_nonneg η) (by positivity) (by linarith)
      exact h1.trans (h2.trans (h3.trans h4))
    have hstep2 := ellipsoid_shift_subset hAid_pd hη_pos hshift
    have hstep3 := ellipsoid_mono_shape (hAid_pd.smul (by positivity)) hA'_pd hA'_ge_dil c'
    exact hstep1.trans (hstep2.trans hstep3)
  have hvol : volume (ellipsoid A' c') <
      ENNReal.ofReal (Real.exp (-1 / (4 * (n + 1)))) * volume (ellipsoid A c) := by
    have hmono := measure_mono (μ := (volume : Measure (ι → ℝ)))
      (ellipsoid_mono_shape hA'_pd (hAid_pd.smul (by positivity)) hA'_le_dil c')
    rw [volume_ellipsoid_smul hAid_pd (by positivity) c' c_id] at hmono
    have hsqrt_le : Real.sqrt ((1 + 4 * η) ^ Fintype.card ι) ≤
        Real.exp (1 / (4 * (n + 1))) := by
      have h4η : 4 * η = 1 / (2 * n * (n + 1)) := by
        simp only [η]; field_simp; ring
      have h1 : 1 + 4 * η ≤ Real.exp (4 * η) := by
        linarith [Real.add_one_le_exp (4 * η)]
      have h2 : (1 + 4 * η) ^ Fintype.card ι ≤ Real.exp (1 / (2 * (n + 1))) := by
        calc (1 + 4 * η) ^ Fintype.card ι
            ≤ Real.exp (4 * η) ^ Fintype.card ι := pow_le_pow_left₀ (by positivity) h1 _
          _ = Real.exp ((Fintype.card ι : ℝ) * (4 * η)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (1 / (2 * (n + 1))) := by
              congr 1
              rw [h4η, show (Fintype.card ι : ℝ) = n from rfl]
              field_simp
      have h3 : Real.sqrt (Real.exp (1 / (2 * (n + 1)))) = Real.exp (1 / (4 * (n + 1))) := by
        rw [← Real.sqrt_sq (Real.exp_pos (1 / (4 * (n + 1)))).le, ← Real.exp_nat_mul]
        congr 2
        push_cast
        field_simp
        ring
      exact (Real.sqrt_le_sqrt h2).trans_eq h3
    have hvol_cut := volume_ellipsoid_centralCut_lt hA ha c
    have hpos_factor : (ENNReal.ofReal (Real.exp (1 / (4 * (n + 1))))) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have htop_factor : (ENNReal.ofReal (Real.exp (1 / (4 * (n + 1))))) ≠ ⊤ :=
      ENNReal.ofReal_lt_top.ne
    calc volume (ellipsoid A' c')
        ≤ ENNReal.ofReal (Real.sqrt ((1 + 4 * η) ^ Fintype.card ι)) *
            volume (ellipsoid A_id c_id) := hmono
      _ ≤ ENNReal.ofReal (Real.exp (1 / (4 * (n + 1)))) *
            volume (ellipsoid A_id c_id) :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hsqrt_le) _
      _ < ENNReal.ofReal (Real.exp (1 / (4 * (n + 1)))) *
            (ENNReal.ofReal (Real.exp (-1 / (2 * (n + 1)))) * volume (ellipsoid A c)) :=
          (ENNReal.mul_lt_mul_iff_right hpos_factor htop_factor).mpr hvol_cut
      _ = ENNReal.ofReal (Real.exp (-1 / (4 * (n + 1)))) * volume (ellipsoid A c) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3
          field_simp
          ring
  have hcenter (i : ι) : |c' i| ≤ |c i| + Real.sqrt lmax + δ_c := by
    have h1 := hc_err i
    have h2 := abs_centralCutDir_le hA ha hlmax.le hupp i
    have hcid : c_id i = c i - (n + 1)⁻¹ * centralCutDir A a i := by
      simp [c_id, centralCutCenter, n]
    have hdiv : |(n + 1)⁻¹ * centralCutDir A a i| ≤ Real.sqrt lmax := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n + 1)⁻¹)]
      have hinv1 : (n + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      calc (n + 1)⁻¹ * |centralCutDir A a i|
          ≤ 1 * Real.sqrt lmax := mul_le_mul hinv1 h2 (abs_nonneg _) zero_le_one
        _ = Real.sqrt lmax := one_mul _
    have htri : |c_id i| ≤ |c i| + Real.sqrt lmax := by
      rw [hcid]
      linarith [abs_sub (c i) ((n + 1)⁻¹ * centralCutDir A a i)]
    have htri2 : |c' i| ≤ |c_id i| + |c' i - c_id i| := by
      have := abs_add_le (c_id i) (c' i - c_id i)
      simpa using this
    linarith
  exact ⟨hA'_pd, hA'_low, hA'_upp, hcontain, hvol, hcenter⟩

end QuadForm

/-! ### Exact integer division and square-root rounding estimates -/

section Rounding

/-- Symmetric truncation-toward-zero division of an integer by a natural number. -/
@[expose] def intDivNat (z : ℤ) (q : ℕ) : ℤ :=
  if z < 0 then -((z.natAbs / q : ℕ) : ℤ) else ((z.natAbs / q : ℕ) : ℤ)

/-- `intDivNat z q` lies within strict distance `1` of the real quotient `z / q` when `0 < q`. -/
theorem abs_intDivNat_sub_div_lt_one (z : ℤ) {q : ℕ} (hq : 0 < q) :
    |(intDivNat z q : ℝ) - (z : ℝ) / (q : ℝ)| < 1 := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiv : (z.natAbs : ℝ) = (q : ℝ) * ((z.natAbs / q : ℕ) : ℝ) + ((z.natAbs % q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod z.natAbs q).symm
  have hrem_nn : (0 : ℝ) ≤ ((z.natAbs % q : ℕ) : ℝ) := Nat.cast_nonneg _
  have hrem_lt : ((z.natAbs % q : ℕ) : ℝ) < (q : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt _ hq)
  unfold intDivNat
  split_ifs with hz
  · have hz_eq : (z : ℝ) = -(z.natAbs : ℝ) := by
      have : z = -(z.natAbs : ℤ) := by omega
      exact_mod_cast this
    have hsub : (-((z.natAbs / q : ℕ) : ℝ)) - (z : ℝ) / (q : ℝ) =
        ((z.natAbs % q : ℕ) : ℝ) / (q : ℝ) := by
      rw [hz_eq, hdiv]; field_simp; ring
    rw [Int.cast_neg, Int.cast_natCast, hsub, abs_of_nonneg (div_nonneg hrem_nn hqR.le),
      div_lt_one hqR]
    exact hrem_lt
  · have hz_eq : (z : ℝ) = (z.natAbs : ℝ) := by
      have : z = (z.natAbs : ℤ) := by omega
      conv_lhs => rw [this]
      rw [Int.cast_natCast]
    have hsub : ((z.natAbs / q : ℕ) : ℝ) - (z : ℝ) / (q : ℝ) =
        -(((z.natAbs % q : ℕ) : ℝ) / (q : ℝ)) := by
      rw [hz_eq, hdiv]; field_simp; ring
    rw [Int.cast_natCast, hsub, abs_neg, abs_of_nonneg (div_nonneg hrem_nn hqR.le), div_lt_one hqR]
    exact hrem_lt

/-- Error bound for the fixed-point central-cut center update using `Nat.sqrt`.
Here `u` is an integer vector entry (`(A *ᵥ a) i * 2^(2h)`), `s` is the positive integer quadratic
form (`(a ⬝ᵥ (A *ᵥ a)) * 2^(2h)`), `n ≥ 1`, and `r_s = Nat.sqrt (s * 2^(2t))`. -/
theorem center_step_rounding_error {u : ℤ} {s n h t : ℕ} (hs : 0 < s) (hn : 0 < n) :
    let r_s := Nat.sqrt (s * 2 ^ (2 * t))
    let q_step := intDivNat (u * (2 ^ (h + t) : ℕ)) ((n + 1) * r_s)
    |(q_step : ℝ) / (2 : ℝ) ^ (2 * h) -
      ((u : ℝ) / (2 : ℝ) ^ (2 * h)) / (((n : ℝ) + 1) * Real.sqrt ((s : ℝ) / (2 : ℝ) ^ (2 * h)))| ≤
      (1 : ℝ) / (2 : ℝ) ^ (2 * h) +
      |((u : ℝ) / (2 : ℝ) ^ (2 * h)) / (((n : ℝ) + 1) *
        Real.sqrt ((s : ℝ) / (2 : ℝ) ^ (2 * h)))| / (2 : ℝ) ^ t := by
  intro r_s q_step
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  have h2h_pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have h22h_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hn1R : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hrs_ge_nat : 2 ^ t ≤ r_s := by
    refine Nat.le_sqrt.mpr ?_
    have : 2 ^ t * 2 ^ t = 2 ^ (2 * t) := by rw [← pow_add, two_mul]
    rw [this]
    exact Nat.le_mul_of_pos_left _ hs
  have hrs_pos_nat : 0 < r_s := lt_of_lt_of_le (Nat.two_pow_pos t) hrs_ge_nat
  have hrs_ge : (2 : ℝ) ^ t ≤ (r_s : ℝ) := by exact_mod_cast hrs_ge_nat
  have hrs_pos : (0 : ℝ) < (r_s : ℝ) := Nat.cast_pos.mpr hrs_pos_nat
  have hrs_le_sqrt : (r_s : ℝ) ≤ Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) := by
    rw [Real.le_sqrt hrs_pos.le (by positivity), sq]
    exact_mod_cast Nat.sqrt_le (s * 2 ^ (2 * t))
  have hsqrt_lt_succ : Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) < (r_s : ℝ) + 1 := by
    rw [Real.sqrt_lt' (by positivity)]
    have hlt := Nat.lt_succ_sqrt (s * 2 ^ (2 * t))
    have hltR : ((s * 2 ^ (2 * t) : ℕ) : ℝ) < (((r_s + 1) * (r_s + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlt
    push_cast at hltR
    nlinarith
  have hden_pos_nat : 0 < (n + 1) * r_s := Nat.mul_pos (Nat.succ_pos n) hrs_pos_nat
  have hdiv_err := abs_intDivNat_sub_div_lt_one (u * (2 ^ (h + t) : ℕ)) hden_pos_nat
  set X : ℝ := ((u : ℝ) / (2 : ℝ) ^ (2 * h)) /
    (((n : ℝ) + 1) * Real.sqrt ((s : ℝ) / (2 : ℝ) ^ (2 * h)))
  have hsqrt_eq : Real.sqrt ((s : ℝ) / (2 : ℝ) ^ (2 * h)) = Real.sqrt (s : ℝ) / (2 : ℝ) ^ h := by
    rw [Real.sqrt_div hsR.le,
      show (2 : ℝ) ^ (2 * h) = ((2 : ℝ) ^ h) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq h2h_pos.le]
  have hsqrt_t_eq : Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) =
      Real.sqrt (s : ℝ) * (2 : ℝ) ^ t := by
    rw [Real.sqrt_mul hsR.le,
      show (2 : ℝ) ^ (2 * t) = ((2 : ℝ) ^ t) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq h2t_pos.le]
  have hX_eq : X = (u : ℝ) / ((2 : ℝ) ^ h * (((n : ℝ) + 1) * Real.sqrt (s : ℝ))) := by
    rw [show X = ((u : ℝ) / (2 : ℝ) ^ (2 * h)) /
        (((n : ℝ) + 1) * Real.sqrt ((s : ℝ) / (2 : ℝ) ^ (2 * h))) from rfl,
      hsqrt_eq, show (2 : ℝ) ^ (2 * h) = (2 : ℝ) ^ h * (2 : ℝ) ^ h by rw [← pow_add, two_mul]]
    field_simp
  have hmid_eq : ((u * (2 ^ (h + t) : ℕ) : ℤ) : ℝ) / (((n + 1) * r_s : ℕ) : ℝ) /
      (2 : ℝ) ^ (2 * h) =
      X * (Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) / (r_s : ℝ)) := by
    rw [hX_eq, hsqrt_t_eq]
    push_cast
    rw [pow_add, show (2 : ℝ) ^ (2 * h) = (2 : ℝ) ^ h * (2 : ℝ) ^ h by rw [← pow_add, two_mul]]
    have hss : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hsR).ne'
    field_simp
  have hpart1 : |(q_step : ℝ) / (2 : ℝ) ^ (2 * h) -
      ((u * (2 ^ (h + t) : ℕ) : ℤ) : ℝ) / (((n + 1) * r_s : ℕ) : ℝ) / (2 : ℝ) ^ (2 * h)| ≤
      1 / (2 : ℝ) ^ (2 * h) := by
    rw [← sub_div, abs_div, abs_of_pos h22h_pos]
    exact div_le_div_of_nonneg_right hdiv_err.le h22h_pos.le
  have hpart2 : |X * (Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) / (r_s : ℝ)) - X| ≤
      |X| / (2 : ℝ) ^ t := by
    have hfac : X * (Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) / (r_s : ℝ)) - X =
        X * ((Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) - (r_s : ℝ)) / (r_s : ℝ)) := by
      field_simp
    rw [hfac, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hrs_le_sqrt) hrs_pos.le)]
    have hrat : (Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) - (r_s : ℝ)) / (r_s : ℝ) ≤
        1 / (2 : ℝ) ^ t := by
      calc (Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) - (r_s : ℝ)) / (r_s : ℝ)
          ≤ 1 / (r_s : ℝ) := div_le_div_of_nonneg_right (by linarith) hrs_pos.le
        _ ≤ 1 / (2 : ℝ) ^ t := div_le_div_of_nonneg_left zero_le_one h2t_pos hrs_ge
    calc |X| * ((Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) - (r_s : ℝ)) / (r_s : ℝ))
        ≤ |X| * (1 / (2 : ℝ) ^ t) := mul_le_mul_of_nonneg_left hrat (abs_nonneg _)
      _ = |X| / (2 : ℝ) ^ t := by ring
  have htri := abs_sub_le ((q_step : ℝ) / (2 : ℝ) ^ (2 * h))
    (((u * (2 ^ (h + t) : ℕ) : ℤ) : ℝ) / (((n + 1) * r_s : ℕ) : ℝ) / (2 : ℝ) ^ (2 * h)) X
  rw [hmid_eq] at htri
  have hpart1' : |(q_step : ℝ) / (2 : ℝ) ^ (2 * h) -
      X * (Real.sqrt ((s : ℝ) * (2 : ℝ) ^ (2 * t)) / (r_s : ℝ))| ≤ 1 / (2 : ℝ) ^ (2 * h) := by
    rwa [hmid_eq] at hpart1
  exact htri.trans (add_le_add hpart1' hpart2)

end Rounding

/-! ### Perturbation reduction of rational LP feasibility -/

section Perturbation

/-- The perturbed polytope
`P_ε = {x : Fin n → ℝ | (∀ i, (A_ℝ *ᵥ x) i ≤ b_i + 2^(-q)) ∧ (∀ j, |x j| ≤ 2^E + 1)}`. -/
@[expose] def perturbedPolytope {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (E q : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤ (b i : ℝ) + (1 : ℝ) / (2 : ℝ) ^ q) ∧
       ∀ j, |x j| ≤ (2 : ℝ) ^ E + 1}

/-- Size bound helper matching `Matrix.exists_int_mulVec_le` and
`Matrix.exists_int_farkas_certificate` in terms of `S = m + n + b + 1`. -/
theorem basicSolution_bound_le {k l S b : ℕ} (hk : k ≤ 3 * S) (hl : l ≤ S + 1) (hb : b ≤ S) :
    k ! * (l * (2 ^ b + 1) ^ 2 + 1) ^ k ≤ 2 ^ ((3 * S + 3) * (6 * S)) := by
  set T := 2 ^ (3 * S + 3) with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hkT : k ≤ T := (by omega : k ≤ 3 * S + 3).trans Nat.lt_two_pow_self.le
  have hB : 2 ^ b + 1 ≤ 2 ^ (S + 1) := by
    have h1 : 2 ^ b ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) hb
    have h2 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    rw [pow_succ]; omega
  have hbase : l * (2 ^ b + 1) ^ 2 + 1 ≤ T := by
    have h1 : l * (2 ^ b + 1) ^ 2 + 1 ≤ (l + 1) * (2 ^ b + 1) ^ 2 := by
      have : 1 ≤ (2 ^ b + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (S + 1) := by
      have : l + 1 ≤ S + 2 := by omega
      have hlt : S + 1 < 2 ^ (S + 1) := Nat.lt_two_pow_self
      omega
    have h3 : (2 ^ b + 1) ^ 2 ≤ 2 ^ (2 * S + 2) :=
      (Nat.pow_le_pow_left hB 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (2 ^ b + 1) ^ 2 + 1 ≤ (l + 1) * (2 ^ b + 1) ^ 2 := h1
      _ ≤ 2 ^ (S + 1) * 2 ^ (2 * S + 2) := Nat.mul_le_mul h2 h3
      _ = T := by rw [hT, ← pow_add]; ring_nf
  calc k ! * (l * (2 ^ b + 1) ^ 2 + 1) ^ k ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
          (Nat.pow_le_pow_left hbase k)
    _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ T ^ (6 * S) := Nat.pow_le_pow_right hT1 (by omega)
    _ = 2 ^ ((3 * S + 3) * (6 * S)) := by rw [hT, ← pow_mul]

/-- If `A x ≤ b` has no rational solution, then `perturbedPolytope A b E q` is empty for
`E = (3S + 3) * (6S)` and `q = E + S + 2` (with `S ≥ m + n + b + 1`). -/
theorem perturbedPolytope_empty_of_infeasible {m n b S : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {rhs : Fin m → ℤ}
    (hm : m ≤ S) (hn : n ≤ S) (hb : b ≤ S)
    (hA : ∀ i j, |A i j| ≤ (2 ^ b : ℕ))
    (hrhs : ∀ i, |rhs i| ≤ (2 ^ b : ℕ))
    (hinfeas : ¬ ∃ x : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (rhs i : ℚ)) :
    perturbedPolytope A rhs ((3 * S + 3) * (6 * S)) ((3 * S + 3) * (6 * S) + S + 2) = ∅ := by
  set E := (3 * S + 3) * (6 * S)
  set q := E + S + 2
  obtain ⟨y, hy0, hyA, hyb, hybd⟩ := exists_int_farkas_certificate hA hrhs hinfeas
  simp only [Fintype.card_fin] at hybd
  have hbdN : m ! * ((n + 1) * (2 ^ b + 1) ^ 2 + 1) ^ m ≤ 2 ^ E :=
    basicSolution_bound_le (by omega) (by omega) hb
  have hyE : ∀ i, y i ≤ ((2 ^ E : ℕ) : ℤ) := fun i =>
    (hybd i).trans (by exact_mod_cast hbdN)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hxA, _⟩
  let yR : Fin m → ℝ := fun i => (y i : ℝ)
  have hsum_le : yR ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) ≤
      yR ⬝ᵥ (fun i => (rhs i : ℝ)) + (∑ i : Fin m, yR i) * ((1 : ℝ) / (2 : ℝ) ^ q) := by
    calc yR ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)
        = ∑ i : Fin m, yR i * (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i := rfl
      _ ≤ ∑ i : Fin m, yR i * ((rhs i : ℝ) + (1 : ℝ) / (2 : ℝ) ^ q) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (hxA i) (by dsimp only [yR]; exact_mod_cast hy0 i)
      _ = yR ⬝ᵥ (fun i => (rhs i : ℝ)) + (∑ i : Fin m, yR i) * ((1 : ℝ) / (2 : ℝ) ^ q) := by
          simp [dotProduct, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  have hlhs_zero : yR ⬝ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) = 0 := by
    rw [dotProduct_mulVec]
    have hzero : yR ᵥ* A.map (Int.cast : ℤ → ℝ) = 0 := by
      ext j
      have hj := congrFun hyA j
      have hcast : ((y ᵥ* A) j : ℝ) = (yR ᵥ* A.map (Int.cast : ℤ → ℝ)) j := by
        simp [vecMul, dotProduct, yR]
      rw [← hcast, hj, Pi.zero_apply, Int.cast_zero, Pi.zero_apply]
    rw [hzero, zero_dotProduct]
  have hyb_le : yR ⬝ᵥ (fun i => (rhs i : ℝ)) ≤ -1 := by
    have h1 : y ⬝ᵥ rhs ≤ -1 := by omega
    have hcast : ((y ⬝ᵥ rhs : ℤ) : ℝ) = yR ⬝ᵥ (fun i => (rhs i : ℝ)) := by
      simp [dotProduct, yR]
    rw [← hcast]
    exact_mod_cast h1
  have hsum_y : ∑ i : Fin m, yR i ≤ (m : ℝ) * (2 : ℝ) ^ E := by
    calc ∑ i : Fin m, yR i ≤ ∑ _i : Fin m, (2 : ℝ) ^ E :=
          Finset.sum_le_sum fun i _ => by dsimp only [yR]; exact_mod_cast hyE i
      _ = (m : ℝ) * (2 : ℝ) ^ E := by simp
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ S := by
    exact_mod_cast (hm.trans_lt Nat.lt_two_pow_self)
  have hpert_lt : (∑ i : Fin m, yR i) * ((1 : ℝ) / (2 : ℝ) ^ q) < 1 := by
    have h1 : (∑ i : Fin m, yR i) * ((1 : ℝ) / (2 : ℝ) ^ q) ≤
        ((m : ℝ) * (2 : ℝ) ^ E) * ((1 : ℝ) / (2 : ℝ) ^ q) :=
      mul_le_mul_of_nonneg_right hsum_y (by positivity)
    have h2 : ((m : ℝ) * (2 : ℝ) ^ E) * ((1 : ℝ) / (2 : ℝ) ^ q) <
        ((2 : ℝ) ^ S * (2 : ℝ) ^ E) * ((1 : ℝ) / (2 : ℝ) ^ q) := by
      gcongr
    have h3 : ((2 : ℝ) ^ S * (2 : ℝ) ^ E) * ((1 : ℝ) / (2 : ℝ) ^ q) = 1 / 4 := by
      simp only [q, pow_add]
      field_simp
      norm_num
    linarith
  linarith

/-- If `A x ≤ b` has a rational solution, then `perturbedPolytope A b E q` contains a ball of radius
`r = 2^(-(q + 2S))` and is contained in the centered ball of radius `R = 2^(E + S + 1)`. -/
theorem perturbedPolytope_balls_of_feasible {m n b S : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {rhs : Fin m → ℤ}
    (hm : m ≤ S) (hn : n ≤ S) (hb : b ≤ S) (hS : 1 ≤ S)
    (hA : ∀ i j, |A i j| ≤ (2 ^ b : ℕ))
    (hrhs : ∀ i, |rhs i| ≤ (2 ^ b : ℕ))
    (hfeas : ∃ x : Fin n → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i => (rhs i : ℚ)) :
    let E := (3 * S + 3) * (6 * S)
    let q := E + S + 2
    let r : ℝ := (1 : ℝ) / (2 : ℝ) ^ (q + 2 * S)
    let R : ℝ := (2 : ℝ) ^ (E + S + 1)
    (∃ z : Fin n → ℝ, {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆ perturbedPolytope A rhs E q) ∧
    perturbedPolytope A rhs E q ⊆ {x | x ⬝ᵥ x ≤ R ^ 2} := by
  intro E q r R
  obtain ⟨xQ, hxQ⟩ := hfeas
  obtain ⟨d, p, hd, hAp, hdN, hpN⟩ := exists_int_mulVec_le hA hrhs hxQ
  simp only [Fintype.card_fin] at hdN hpN
  have hbdN : (2 * n + m)! * (m * (2 ^ b + 1) ^ 2 + 1) ^ (2 * n + m) ≤ 2 ^ E :=
    basicSolution_bound_le (by omega) (by omega) hb
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ d by omega)
  let z : Fin n → ℝ := fun j => (p j : ℝ) / (d : ℝ)
  have hz_abs (j : Fin n) : |z j| ≤ (2 : ℝ) ^ E := by
    have hpj : |(p j : ℝ)| ≤ (2 : ℝ) ^ E := by
      exact_mod_cast (hpN j).trans (by exact_mod_cast hbdN)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    rw [show |z j| = |(p j : ℝ)| / (d : ℝ) by rw [abs_div, abs_of_pos hd_pos]]
    exact (div_le_self (abs_nonneg _) hd_ge1).trans hpj
  have hz_feas (i : Fin m) : (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤ (rhs i : ℝ) := by
    have hmul : (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i * (d : ℝ) = ((A *ᵥ p) i : ℝ) := by
      simp only [mulVec, dotProduct, map_apply, z, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_assoc, div_mul_cancel₀ _ (by linarith)]
    have hle : ((A *ᵥ p) i : ℝ) ≤ (rhs i : ℝ) * (d : ℝ) := by
      have hi := hAp i
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      rw [mul_comm]
      exact_mod_cast hi
    exact le_of_mul_le_mul_right (hmul.symm ▸ hle) (by linarith)
  constructor
  · refine ⟨z, fun x hx => ?_⟩
    rw [Set.mem_ofPred_eq] at hx
    have hcoord (j : Fin n) : |x j - z j| ≤ r := by
      have hterm : (x j - z j) ^ 2 ≤ (x - z) ⬝ᵥ (x - z) := by
        have h1 : (x j - z j) ^ 2 ≤ ∑ k : Fin n, (x k - z k) ^ 2 :=
          Finset.single_le_sum (fun k _ => sq_nonneg (x k - z k)) (Finset.mem_univ j)
        simpa [dotProduct, sq] using h1
      exact abs_le_of_sq_le_sq (hterm.trans hx) (by positivity)
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hdiff : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i - (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i ≤
          (1 : ℝ) / (2 : ℝ) ^ q := by
        have hsum : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) i - (A.map (Int.cast : ℤ → ℝ) *ᵥ z) i =
            ∑ j : Fin n, (A i j : ℝ) * (x j - z j) := by
          simp [mulVec, dotProduct, ← Finset.sum_sub_distrib, ← mul_sub]
        rw [hsum]
        have hbound : ∑ j : Fin n, (A i j : ℝ) * (x j - z j) ≤
            (n : ℝ) * (2 : ℝ) ^ b * r := by
          calc ∑ j : Fin n, (A i j : ℝ) * (x j - z j)
              ≤ ∑ j : Fin n, |(A i j : ℝ) * (x j - z j)| :=
                Finset.sum_le_sum fun j _ => le_abs_self _
            _ ≤ ∑ _j : Fin n, (2 : ℝ) ^ b * r := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                exact mul_le_mul (by exact_mod_cast hA i j) (hcoord j)
                  (abs_nonneg _) (by positivity)
            _ = (n : ℝ) * (2 : ℝ) ^ b * r := by simp [mul_assoc]
        have hnb : (n : ℝ) * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ (2 * S) := by
          have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ S := by
            exact_mod_cast (hn.trans Nat.lt_two_pow_self.le)
          have hb2 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ S :=
            pow_le_pow_right₀ (by norm_num) hb
          calc (n : ℝ) * (2 : ℝ) ^ b ≤ (2 : ℝ) ^ S * (2 : ℝ) ^ S :=
                mul_le_mul hn2 hb2 (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (2 * S) := by rw [← pow_add, two_mul]
        have hprod : (n : ℝ) * (2 : ℝ) ^ b * r ≤ (1 : ℝ) / (2 : ℝ) ^ q := by
          calc (n : ℝ) * (2 : ℝ) ^ b * r
              ≤ (2 : ℝ) ^ (2 * S) * r := mul_le_mul_of_nonneg_right hnb (by positivity)
            _ = (1 : ℝ) / (2 : ℝ) ^ q := by simp only [r, pow_add]; field_simp
        exact hbound.trans hprod
      linarith [hz_feas i]
    · have hr1 : r ≤ 1 := by
        simp only [r]
        exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
      have htri : |x j| ≤ |z j| + |x j - z j| := by
        have := abs_add_le (z j) (x j - z j)
        simpa using this
      linarith [hz_abs j, hcoord j]
  · intro x hx
    rw [Set.mem_ofPred_eq]
    have hcoord (j : Fin n) : (x j) ^ 2 ≤ ((2 : ℝ) ^ (E + 1)) ^ 2 := by
      have h1 : |x j| ≤ (2 : ℝ) ^ (E + 1) := by
        have h2E : (1 : ℝ) ≤ (2 : ℝ) ^ E := one_le_pow₀ (by norm_num)
        have hxj := hx.2 j
        rw [pow_succ]
        linarith
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (E + 1))]
        exact h1)
    calc x ⬝ᵥ x = ∑ j : Fin n, (x j) ^ 2 := by simp [dotProduct, sq]
      _ ≤ ∑ _j : Fin n, ((2 : ℝ) ^ (E + 1)) ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
      _ = (n : ℝ) * ((2 : ℝ) ^ (E + 1)) ^ 2 := by simp
      _ ≤ (2 : ℝ) ^ (2 * S) * ((2 : ℝ) ^ (E + 1)) ^ 2 := by
          have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ (2 * S) := by
            exact_mod_cast ((hn.trans (by omega : S ≤ 2 * S)).trans Nat.lt_two_pow_self.le)
          exact mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
      _ = R ^ 2 := by
          simp only [R, ← pow_mul]
          rw [← pow_add]
          congr 1
          omega

end Perturbation

end EllipsoidGeom

end Papers.arxiv_2112_03605
