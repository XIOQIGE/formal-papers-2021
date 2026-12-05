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
public import Papers.arxiv_2108_12483.SecondOrder

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Connected.Basic

/-!
# Flat-Foldable Degree-4 Vertices, Bird's-Foot Vertex, and the Degree-6 Trifold

Formalizes the degree-4 rigid folding classification, the bird's-foot specialization, and the
symmetric trifold example on the all-`60°` degree-6 vertex (`arXiv:2108.12483v2`, Section 2):

1. **`SO(3)` trace characterizations of involutions and order-3 rotations**:
   `so3_trace_eq_three_iff`, `so3_pow_two_eq_one_iff`, and `so3_pow_three_eq_one_iff`.
2. **Flat-foldable degree-4 vertex**: `deg4Pattern`, multipliers `deg4MultP` and `deg4MultQ`
   with their half-angle tangent forms (`deg4MultP_eq_tan`, `deg4MultQ_eq_tan`), mode predicates
   `IsDeg4Mode1` and `IsDeg4Mode2`, full `SO(3)` closure equivalence
   `belcastroHullProduct_deg4Pattern_eq_one_iff`, rigid folded state classification
   `isRigidFoldedState_deg4Pattern_imp`, and genuine `IsRigidFolding` existence for both modes.
3. **Bird's-foot specialization (`α = β < π / 2`)**: `birdsFootPattern`, multiplier evaluations
   `deg4MultP_self` (`cos α`) and `deg4MultQ_self` (`0`), disproof
   `deg4MultP_ne_deg4MultQ_of_birdsFoot`, and full configuration-space characterization.
4. **Degree-6 trifold on `G₆₀`**: 2nd-order velocity matrix `secondOrderVelMatrix_g60_trifold`
   with quadratic form `trifoldQuadForm`, modified Weierstrass global closure
   `belcastroHullProduct_g60_trifold_eq_one_of_mode`, necessity along continuous rigid foldings
   through the unfolded state `trifold_mode_of_isRigidFolding`, and genuine `IsRigidFolding`
   motions for both trifold modes.

## Main declarations

- `Papers.arxiv_2108_12483.so3_trace_eq_three_iff`, `so3_pow_two_eq_one_iff`,
  `so3_pow_three_eq_one_iff`, `eq_one_or_trace_eq_zero_of_pow_three_eq_one`.
- `Papers.arxiv_2108_12483.deg4Pattern`, `deg4MultP`, `deg4MultQ`, `deg4MultP_eq_tan`,
  `deg4MultQ_eq_tan`, `IsDeg4Mode1`, `IsDeg4Mode2`,
  `belcastroHullProduct_deg4Pattern_eq_one_iff`, `isRigidFoldedState_deg4Pattern_imp`,
  `inConfigSpace_deg4Pattern_imp`, `exists_deg4_mode1_rigidFolding`,
  `exists_deg4_mode2_rigidFolding`.
- `Papers.arxiv_2108_12483.birdsFootPattern`, `deg4MultP_self`, `deg4MultQ_self`,
  `deg4MultP_ne_deg4MultQ_of_birdsFoot`, `belcastroHullProduct_birdsFootPattern_eq_one_iff`,
  `inConfigSpace_birdsFootPattern_imp`, `exists_birdsFoot_book_rigidFolding`.
- `Papers.arxiv_2108_12483.trifoldQuadForm`, `secondOrderVelMatrix_g60_trifold`,
  `secondOrderVelMatrix_g60_trifold_eq_zero_iff`,
  `belcastroHullProduct_g60_trifold_eq_one_of_mode`, `trifold_mode_of_isRigidFolding`,
  `exists_trifold_mode1_rigidFolding`, `exists_trifold_mode2_rigidFolding`.

## Source correspondence

Section 2 of `FHR-degree-6-origami-2.tex` (`arXiv:2108.12483v2`):
- `` and `` (lines 73--96): `deg4Pattern`, `deg4MultP`,
  `deg4MultQ`, `deg4MultP_eq_tan`, `deg4MultQ_eq_tan`, `IsDeg4Mode1`, `IsDeg4Mode2`,
  `belcastroHullProduct_deg4Pattern_eq_one_iff`, `isRigidFoldedState_deg4Pattern_imp`,
  `inConfigSpace_deg4Pattern_imp`, `exists_deg4_mode1_rigidFolding`,
  `exists_deg4_mode2_rigidFolding`.
- Bird's-foot remark (line 98): `birdsFootPattern`, `deg4MultP_self`, `deg4MultQ_self`,
  `deg4MultP_ne_deg4MultQ_of_birdsFoot`, `deg4MultP_ne_deg4MultQ_pi_div_four`,
  `belcastroHullProduct_birdsFootPattern_eq_one_iff`, `inConfigSpace_birdsFootPattern_imp`,
  `exists_birdsFoot_book_rigidFolding`.
- `` and `` (lines 125--147): `trifoldQuadForm`,
  `secondOrderVelMatrix_g60_trifold`, `secondOrderVelMatrix_g60_trifold_eq_zero_iff`,
  `belcastroHullProduct_g60_trifold_eq_one_of_mode`, `trifold_mode_of_isRigidFolding`,
  `exists_trifold_mode1_rigidFolding`, `exists_trifold_mode2_rigidFolding`.

## Formalization Notes

In Section 2 (line 98 of `FHR-degree-6-origami-2.tex`, `arXiv:2108.12483v2`), the remark on the
bird's-foot specialization `α = β < π / 2` states that `p(α, β) = q(α, β)` and hence there is
only one rigid folding mode. In fact, `p(α, α) = cos α > 0` while `q(α, α) = 0`
(`deg4MultP_ne_deg4MultQ_of_birdsFoot`), and the collinear crease pair `(c₁, c₃)` admits a
second genuine rigid folding mode `ρ 0 = ρ 2`, `ρ 1 = ρ 3 = 0`
(`exists_birdsFoot_book_rigidFolding`) in addition to Mode 1
(`tan(ρ 0 / 2) = cos α * tan(ρ 1 / 2)`).
-/

public section

namespace Papers.arxiv_2108_12483

open Matrix

/-! ### 1. `SO(3)` Cayley--Hamilton and trace characterizations of order 2 and order 3 -/

private noncomputable def cofactorTranspose3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![A 1 1 * A 2 2 - A 1 2 * A 2 1, A 0 2 * A 2 1 - A 0 1 * A 2 2,
        A 0 1 * A 1 2 - A 0 2 * A 1 1],
      ![A 1 2 * A 2 0 - A 1 0 * A 2 2, A 0 0 * A 2 2 - A 0 2 * A 2 0,
        A 0 2 * A 1 0 - A 0 0 * A 1 2],
      ![A 1 0 * A 2 1 - A 1 1 * A 2 0, A 0 1 * A 2 0 - A 0 0 * A 2 1,
        A 0 0 * A 1 1 - A 0 1 * A 1 0]]

private lemma mul_cofactorTranspose3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A * cofactorTranspose3 A = A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cofactorTranspose3, Matrix.mul_apply, Matrix.det_fin_three, Fin.sum_univ_three] <;> ring

private lemma cayley_hamilton_fin3 (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ^ 3 - Matrix.trace A • A ^ 2 + Matrix.trace (cofactorTranspose3 A) • A -
      A.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [cofactorTranspose3, pow_three, sq, Matrix.mul_apply, Matrix.trace,
      Matrix.det_fin_three, Fin.sum_univ_three] <;> ring

private lemma so3_cayley_hamilton (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Q : Matrix (Fin 3) (Fin 3) ℝ) ^ 3 -
      Matrix.trace (Q : Matrix (Fin 3) (Fin 3) ℝ) • (Q : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 +
      Matrix.trace (Q : Matrix (Fin 3) (Fin 3) ℝ) • (Q : Matrix (Fin 3) (Fin 3) ℝ) - 1 = 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Q
  have hQTQ : Aᵀ * A = 1 := Q.2.1.1
  have hdet : A.det = 1 := Q.2.2
  have hcof : cofactorTranspose3 A = Aᵀ := by
    calc cofactorTranspose3 A = (Aᵀ * A) * cofactorTranspose3 A := by rw [hQTQ, one_mul]
      _ = Aᵀ * (A * cofactorTranspose3 A) := by rw [mul_assoc]
      _ = Aᵀ := by rw [mul_cofactorTranspose3, hdet, one_smul, mul_one]
  have htr : Matrix.trace (cofactorTranspose3 A) = Matrix.trace A := by
    rw [hcof, Matrix.trace_transpose]
  have hch := cayley_hamilton_fin3 A
  rwa [htr, hdet, one_smul] at hch

private lemma so3_sq_sub_transpose (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    (Q : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 -
      Matrix.trace (Q : Matrix (Fin 3) (Fin 3) ℝ) • (Q : Matrix (Fin 3) (Fin 3) ℝ) +
      Matrix.trace (Q : Matrix (Fin 3) (Fin 3) ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Q
  have hQTQ : Aᵀ * A = 1 := Q.2.1.1
  have hch := congrArg (Aᵀ * ·) (so3_cayley_hamilton Q)
  have hA3 : Aᵀ * A ^ 3 = A ^ 2 := by
    rw [pow_succ', ← mul_assoc, hQTQ, one_mul]
  have hA2 : Aᵀ * A ^ 2 = A := by
    rw [sq, ← mul_assoc, hQTQ, one_mul]
  simpa [A, mul_sub, mul_add, Matrix.mul_smul, hA3, hA2, hQTQ] using hch

private lemma so3_sum_sq_entries (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, (Q : Matrix (Fin 3) (Fin 3) ℝ) i j ^ 2 = 3 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Q
  have hQTQ : Aᵀ * A = 1 := Q.2.1.1
  have htr : Matrix.trace (Aᵀ * A) = 3 := by rw [hQTQ]; simp [Matrix.trace]
  have hexp : Matrix.trace (Aᵀ * A) = ∑ i : Fin 3, ∑ j : Fin 3, A j i ^ 2 := by
    simp [Matrix.trace, Matrix.mul_apply, sq]
  rw [Finset.sum_comm]; exact hexp.symm.trans htr

/-- A matrix `Q ∈ SO(3)` equals the identity if and only if its trace equals `3`. -/
theorem so3_trace_eq_three_iff (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Matrix.trace (Q : Matrix (Fin 3) (Fin 3) ℝ) = 3 ↔ Q = 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Q
  constructor
  · intro htr
    have hsum_sq := so3_sum_sq_entries Q
    have hdiff :
        ∑ i : Fin 3, ∑ j : Fin 3, (A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ^ 2 = 0 := by
      simp only [A, Fin.sum_univ_three, Matrix.one_apply, Fin.isValue, Fin.reduceEq,
        ↓reduceIte] at hsum_sq ⊢
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] at htr
      linarith
    have hall : ∀ i j : Fin 3, (A i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) ^ 2 = 0 := by
      intro i j
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        Finset.sum_nonneg fun l _ ↦ sq_nonneg _).mp hdiff i (Finset.mem_univ i)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    apply Subtype.ext; ext i j
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hall i j))
  · rintro rfl
    simp [Matrix.trace]

/-- In `SO(3)`, `Q ^ 2 = 1` holds if and only if `Q = 1` or `trace Q = -1`. -/
theorem so3_pow_two_eq_one_iff (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Q ^ 2 = 1 ↔ Q = 1 ∨ Matrix.trace (Q : Matrix (Fin 3) (Fin 3) ℝ) = -1 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Q
  constructor
  · intro h2
    have hA2 : A ^ 2 = 1 := by
      simpa [A, sq, Submonoid.coe_mul] using congrArg Subtype.val h2
    have hA3 : A ^ 3 = A := by rw [pow_succ, hA2, one_mul]
    have hch := so3_cayley_hamilton Q
    change A ^ 3 - Matrix.trace A • A ^ 2 + Matrix.trace A • A - 1 = 0 at hch
    rw [hA3, hA2] at hch
    have hfac : (1 + Matrix.trace A) • (A - 1) = 0 := by
      ext i j
      have hij := congrFun (congrFun hch i) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul] at hij ⊢
      linarith
    by_cases ht : 1 + Matrix.trace A = 0
    · exact Or.inr (by linarith)
    · left
      apply Subtype.ext; ext i j
      have hij := congrFun (congrFun hfac i) j
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply, smul_eq_mul] at hij
      rcases mul_eq_zero.mp hij with h1 | h2
      · exact absurd h1 ht
      · exact sub_eq_zero.mp h2
  · rintro (rfl | htr)
    · simp
    · have hrel := so3_sq_sub_transpose Q
      change A ^ 2 - Matrix.trace A • A + Matrix.trace A • 1 - Aᵀ = 0 at hrel
      rw [htr] at hrel
      have hA2_eq : A ^ 2 = 1 + Aᵀ - A := by
        ext i j
        have hij := congrFun (congrFun hrel i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul] at hij ⊢
        linarith
      have htrA2 : Matrix.trace (A ^ 2) = 3 := by
        rw [hA2_eq, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_transpose, htr]
        simp [Matrix.trace]
      have hsum_sq := so3_sum_sq_entries Q
      have hsym_sum : ∑ i : Fin 3, ∑ j : Fin 3, (A i j - A j i) ^ 2 = 0 := by
        simp only [A, Fin.sum_univ_three] at hsum_sq ⊢
        simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply,
          Fin.sum_univ_three] at htrA2
        linarith
      have hsym : Aᵀ = A := by
        ext i j
        have hi := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          Finset.sum_nonneg fun l _ ↦ sq_nonneg _).mp hsym_sum j (Finset.mem_univ j)
        have hij := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg _).mp hi i
          (Finset.mem_univ i)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
      apply Subtype.ext
      have hQTQ : Aᵀ * A = 1 := Q.2.1.1
      rw [hsym] at hQTQ
      simpa [A, sq, Submonoid.coe_mul] using hQTQ

/-- In `SO(3)`, `Q ^ 3 = 1` holds if and only if `Q = 1` or `trace Q = 0`. -/
theorem so3_pow_three_eq_one_iff (Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Q ^ 3 = 1 ↔ Q = 1 ∨ Matrix.trace (Q : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Q
  have hch := so3_cayley_hamilton Q
  change A ^ 3 - Matrix.trace A • A ^ 2 + Matrix.trace A • A - 1 = 0 at hch
  constructor
  · intro h3
    have hA3 : A ^ 3 = 1 := by
      simpa [A, pow_three, Submonoid.coe_mul] using congrArg Subtype.val h3
    rw [hA3] at hch
    by_cases ht : Matrix.trace A = 0
    · exact Or.inr ht
    · left
      have hA2_eq : A ^ 2 = A := by
        ext i j
        have hij := congrFun (congrFun hch i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
          smul_eq_mul] at hij
        have hmul : Matrix.trace A * (A i j - (A ^ 2) i j) = 0 := by linarith
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact absurd h1 ht
        · linarith
      have hQ2 : Q ^ 2 = Q := by
        apply Subtype.ext; simpa [A, sq, Submonoid.coe_mul] using hA2_eq
      exact mul_left_cancel (a := Q) (by simpa [sq] using hQ2)
  · rintro (rfl | htr)
    · simp
    · rw [htr, zero_smul, zero_smul, sub_zero, add_zero, sub_eq_zero] at hch
      apply Subtype.ext
      simpa [A, pow_three, Submonoid.coe_mul] using hch

/-- An element `Q ∈ SO(3)` satisfying `Q ^ 3 = 1` either equals `1` or has trace `0`. -/
theorem eq_one_or_trace_eq_zero_of_pow_three_eq_one
    {Q : Matrix.specialOrthogonalGroup (Fin 3) ℝ} (hQ : Q ^ 3 = 1) :
    Q = 1 ∨ Matrix.trace (Q : Matrix (Fin 3) (Fin 3) ℝ) = 0 :=
  (so3_pow_three_eq_one_iff Q).mp hQ

/-! ### 2. Flat-foldable degree-4 crease pattern and folding angle multipliers -/

/-- Flat-foldable single-vertex degree-4 crease pattern with cyclic sector angles
`(π - β, α, β, π - α)` for `0 < α < β ≤ π / 2`. -/
noncomputable def deg4Pattern (α β : ℝ) (hα : 0 < α) (hβ : α < β)
    (hβ2 : β ≤ Real.pi / 2) : CreasePattern 4 where
  sectorAngle := ![Real.pi - β, α, β, Real.pi - α]
  sectorAngle_pos i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]
  sum_sectorAngle := by simp [Fin.sum_univ_four]; ring

@[simp]
theorem deg4Pattern_sectorAngle (α β : ℝ) (hα : 0 < α) (hβ : α < β)
    (hβ2 : β ≤ Real.pi / 2) (i : Fin 4) :
    (deg4Pattern α β hα hβ hβ2).sectorAngle i =
      (![Real.pi - β, α, β, Real.pi - α] : Fin 4 → ℝ) i := (rfl)

/-- Every sector angle of `deg4Pattern α β` is strictly less than `π`. -/
theorem deg4Pattern_sectorAngle_lt_pi (α β : ℝ) (hα : 0 < α) (hβ : α < β)
    (hβ2 : β ≤ Real.pi / 2) (i : Fin 4) :
    (deg4Pattern α β hα hβ hβ2).sectorAngle i < Real.pi := by
  fin_cases i <;> simp <;> linarith

/-- Mode 1 folding angle multiplier `p(α, β) = cos((α + β) / 2) / cos((α - β) / 2)` for a
flat-foldable degree-4 vertex. -/
noncomputable def deg4MultP (α β : ℝ) : ℝ :=
  Real.cos ((α + β) / 2) / Real.cos ((α - β) / 2)

/-- Definitional unfolding of `deg4MultP`. -/
theorem deg4MultP_def (α β : ℝ) :
    deg4MultP α β = Real.cos ((α + β) / 2) / Real.cos ((α - β) / 2) := (rfl)

/-- Mode 2 folding angle multiplier `q(α, β) = sin((α - β) / 2) / sin((α + β) / 2)` for a
flat-foldable degree-4 vertex. -/
noncomputable def deg4MultQ (α β : ℝ) : ℝ :=
  Real.sin ((α - β) / 2) / Real.sin ((α + β) / 2)

/-- Definitional unfolding of `deg4MultQ`. -/
theorem deg4MultQ_def (α β : ℝ) :
    deg4MultQ α β = Real.sin ((α - β) / 2) / Real.sin ((α + β) / 2) := (rfl)

/-- Half-angle tangent representation
`deg4MultP α β = (1 - tan(α / 2) * tan(β / 2)) / (1 + tan(α / 2) * tan(β / 2))`
for `0 < α < π` and `0 < β < π`. -/
theorem deg4MultP_eq_tan {α β : ℝ} (hα0 : 0 < α) (hα : α < Real.pi)
    (hβ0 : 0 < β) (hβ : β < Real.pi) :
    deg4MultP α β =
      (1 - Real.tan (α / 2) * Real.tan (β / 2)) /
        (1 + Real.tan (α / 2) * Real.tan (β / 2)) := by
  have hcα : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcβ : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsα : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsβ : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hden1 : Real.cos (α / 2) * Real.cos (β / 2) + Real.sin (α / 2) * Real.sin (β / 2) ≠ 0 := by
    positivity
  have hden2 : 1 + Real.sin (α / 2) / Real.cos (α / 2) *
      (Real.sin (β / 2) / Real.cos (β / 2)) ≠ 0 := by
    positivity
  rw [deg4MultP_def, show (α + β) / 2 = α / 2 + β / 2 by ring,
    show (α - β) / 2 = α / 2 - β / 2 by ring, Real.cos_add, Real.cos_sub,
    Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp [hcα.ne', hcβ.ne', hden1, hden2]

/-- Half-angle tangent representation
`deg4MultQ α β = (tan(α / 2) - tan(β / 2)) / (tan(α / 2) + tan(β / 2))`
for `0 < α < π` and `0 < β < π`. -/
theorem deg4MultQ_eq_tan {α β : ℝ} (hα0 : 0 < α) (hα : α < Real.pi)
    (hβ0 : 0 < β) (hβ : β < Real.pi) :
    deg4MultQ α β =
      (Real.tan (α / 2) - Real.tan (β / 2)) /
        (Real.tan (α / 2) + Real.tan (β / 2)) := by
  have hcα : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcβ : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsα : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsβ : 0 < Real.sin (β / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hden1 : Real.sin (α / 2) * Real.cos (β / 2) + Real.cos (α / 2) * Real.sin (β / 2) ≠ 0 := by
    positivity
  have hden2 : Real.sin (α / 2) / Real.cos (α / 2) +
      Real.sin (β / 2) / Real.cos (β / 2) ≠ 0 := by
    positivity
  rw [deg4MultQ_def, show (α + β) / 2 = α / 2 + β / 2 by ring,
    show (α - β) / 2 = α / 2 - β / 2 by ring, Real.sin_add, Real.sin_sub,
    Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  field_simp [hcα.ne', hcβ.ne', hden1, hden2]

/-- Positivity of `deg4MultP α β` for `0 < α < β ≤ π / 2`. -/
theorem deg4MultP_pos {α β : ℝ} (hα : 0 < α) (hβ : α < β) (hβ2 : β ≤ Real.pi / 2) :
    0 < deg4MultP α β := by
  rw [deg4MultP_def]
  exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

/-- Negativity of `deg4MultQ α β` for `0 < α < β ≤ π / 2`. -/
theorem deg4MultQ_neg {α β : ℝ} (hα : 0 < α) (hβ : α < β) (hβ2 : β ≤ Real.pi / 2) :
    deg4MultQ α β < 0 := by
  rw [deg4MultQ_def]
  have hnum : Real.sin ((α - β) / 2) < 0 := by
    rw [show (α - β) / 2 = -((β - α) / 2) by ring, Real.sin_neg]
    linarith [Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (β - α) / 2)
      (by linarith : (β - α) / 2 < Real.pi)]
  exact div_neg_of_neg_of_pos hnum (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- Mode 1 folding-angle relation on a flat-foldable degree-4 vertex:
`ρ 0 = -ρ 2`, `ρ 1 = ρ 3`, and `tan(ρ 0 / 2) = deg4MultP α β * tan(ρ 1 / 2)`. -/
def IsDeg4Mode1 (α β : ℝ) (ρ : Fin 4 → ℝ) : Prop :=
  ρ 0 = -ρ 2 ∧ ρ 1 = ρ 3 ∧ Real.tan (ρ 0 / 2) = deg4MultP α β * Real.tan (ρ 1 / 2)

@[simp]
theorem isDeg4Mode1_iff (α β : ℝ) (ρ : Fin 4 → ℝ) :
    IsDeg4Mode1 α β ρ ↔
      ρ 0 = -ρ 2 ∧ ρ 1 = ρ 3 ∧ Real.tan (ρ 0 / 2) = deg4MultP α β * Real.tan (ρ 1 / 2) :=
  Iff.rfl

/-- Mode 2 folding-angle relation on a flat-foldable degree-4 vertex:
`ρ 0 = ρ 2`, `ρ 1 = -ρ 3`, and `tan(ρ 1 / 2) = deg4MultQ α β * tan(ρ 0 / 2)`. -/
def IsDeg4Mode2 (α β : ℝ) (ρ : Fin 4 → ℝ) : Prop :=
  ρ 0 = ρ 2 ∧ ρ 1 = -ρ 3 ∧ Real.tan (ρ 1 / 2) = deg4MultQ α β * Real.tan (ρ 0 / 2)

@[simp]
theorem isDeg4Mode2_iff (α β : ℝ) (ρ : Fin 4 → ℝ) :
    IsDeg4Mode2 α β ρ ↔
      ρ 0 = ρ 2 ∧ ρ 1 = -ρ 3 ∧ Real.tan (ρ 1 / 2) = deg4MultQ α β * Real.tan (ρ 0 / 2) :=
  Iff.rfl

private lemma belcastroHullProduct_fin4 (P : CreasePattern 4) (ρ : Fin 4 → ℝ) :
    belcastroHullProduct P ρ =
      rotX (ρ 0) * rotZ (P.sectorAngle 0) * rotX (ρ 1) * rotZ (P.sectorAngle 1) *
        rotX (ρ 2) * rotZ (P.sectorAngle 2) * rotX (ρ 3) * rotZ (P.sectorAngle 3) := by
  simp [belcastroHullProduct_def, List.ofFn_succ, mul_assoc]

private lemma coe_rotX_mul_rotX_zero_zero (θ φ : ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (((rotX θ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) * M *
      ((rotX φ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 =
    M 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma coe_rotZ_rotX_rotZ_zero_zero (a r b : ℝ) :
    ((rotZ a * rotX r * rotZ b : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) 0 0 =
    Real.cos a * Real.cos b - Real.sin a * Real.cos r * Real.sin b := by
  simp [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  ring

private lemma deg4_prod_eq_one_iff_split (α β : ℝ) (ρ : Fin 4 → ℝ) :
    rotX (ρ 0) * rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α *
        rotX (ρ 2) * rotZ β * rotX (ρ 3) * rotZ (Real.pi - α) = 1 ↔
      rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α * rotX (ρ 2) =
        rotX (-ρ 0) * rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β) := by
  let X₀ := rotX (ρ 0)
  let M := rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α * rotX (ρ 2)
  let Y := rotZ β * rotX (ρ 3) * rotZ (Real.pi - α)
  have hYinv : Y⁻¹ = rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β) := by
    have hza : (rotZ (Real.pi - α))⁻¹ = rotZ (α - Real.pi) := by
      rw [← rotZ_neg, show -(Real.pi - α) = α - Real.pi by ring]
    calc Y⁻¹
        = (rotZ (Real.pi - α))⁻¹ * (rotX (ρ 3))⁻¹ * (rotZ β)⁻¹ := by dsimp [Y]; group
      _ = rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β) := by
          rw [hza, ← rotX_neg, ← rotZ_neg]
  have hXinv : X₀⁻¹ = rotX (-ρ 0) := (rotX_neg (ρ 0)).symm
  have hgrp : X₀ * M * Y = 1 ↔ M = X₀⁻¹ * Y⁻¹ := by
    constructor
    · intro h
      calc M = X₀⁻¹ * (X₀ * M * Y) * Y⁻¹ := by group
        _ = X₀⁻¹ * 1 * Y⁻¹ := by rw [h]
        _ = X₀⁻¹ * Y⁻¹ := by group
    · intro h
      rw [h]; group
  rw [hXinv, hYinv] at hgrp
  simpa only [X₀, M, Y, mul_assoc] using hgrp

private lemma eq_or_eq_neg_of_cos_eq {x y : ℝ}
    (hx : x ∈ Set.Ioo (-Real.pi) Real.pi) (hy : y ∈ Set.Ioo (-Real.pi) Real.pi)
    (hcos : Real.cos x = Real.cos y) :
    x = y ∨ x = -y := by
  have hx2 : x / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy2 : y / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hcx : Real.cos (x / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hx2).ne'
  have hcy : Real.cos (y / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo hy2).ne'
  rw [cos_eq_weierstrass hcx, cos_eq_weierstrass hcy] at hcos
  have hd1 : 1 + Real.tan (x / 2) ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + Real.tan (y / 2) ^ 2 ≠ 0 := by positivity
  have hsq : Real.tan (x / 2) ^ 2 = Real.tan (y / 2) ^ 2 := by
    field_simp [hd1, hd2] at hcos
    linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with htan | htan
  · left
    have h := Real.strictMonoOn_tan.injOn hx2 hy2 htan
    linarith
  · right
    have hny2 : (-y) / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have htan' : Real.tan (x / 2) = Real.tan ((-y) / 2) := by
      rw [neg_div, Real.tan_neg]; exact htan
    have h := Real.strictMonoOn_tan.injOn hx2 hny2 htan'
    linarith

private lemma tan_half_eq_zero_imp {x : ℝ} (hx : x ∈ Set.Ioo (-Real.pi) Real.pi)
    (htan : Real.tan (x / 2) = 0) : x = 0 := by
  have hx2 : x / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h02 : (0 : ℝ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htan0 : Real.tan (x / 2) = Real.tan 0 := by rwa [Real.tan_zero]
  have h := Real.strictMonoOn_tan.injOn hx2 h02 htan0
  linarith

private lemma arctan_eq_zero_imp {s : ℝ} (h : Real.arctan s = 0) : s = 0 := by
  have ht := congrArg Real.tan h
  rwa [Real.tan_arctan, Real.tan_zero] at ht

private lemma cos_eq_of_deg4_split {α β : ℝ} (hsinα : Real.sin α ≠ 0) (hsinβ : Real.sin β ≠ 0)
    {ρ : Fin 4 → ℝ}
    (hsplit : rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α * rotX (ρ 2) =
      rotX (-ρ 0) * rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β)) :
    Real.cos (ρ 1) = Real.cos (ρ 3) ∧ Real.cos (ρ 0) = Real.cos (ρ 2) := by
  have hcos_ap : Real.cos (α - Real.pi) = -Real.cos α := by
    rw [show α - Real.pi = -(Real.pi - α) by ring, Real.cos_neg, Real.cos_pi_sub]
  have hsin_ap : Real.sin (α - Real.pi) = -Real.sin α := by
    rw [show α - Real.pi = -(Real.pi - α) by ring, Real.sin_neg, Real.sin_pi_sub]
  have hcos_bp : Real.cos (β - Real.pi) = -Real.cos β := by
    rw [show β - Real.pi = -(Real.pi - β) by ring, Real.cos_neg, Real.cos_pi_sub]
  have hsin_bp : Real.sin (β - Real.pi) = -Real.sin β := by
    rw [show β - Real.pi = -(Real.pi - β) by ring, Real.sin_neg, Real.sin_pi_sub]
  have h1 : rotX (ρ 0) * (rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α) * rotX (ρ 2) =
      rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β) := by
    calc rotX (ρ 0) * (rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α) * rotX (ρ 2)
        = rotX (ρ 0) * (rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α * rotX (ρ 2)) := by group
      _ = rotX (ρ 0) * (rotX (-ρ 0) * rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β)) := by
          rw [hsplit]
      _ = rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β) := by simp only [rotX_neg]; group
  have h1_00 := congrFun (congrFun (congrArg Subtype.val h1) 0) 0
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotX_mul_rotX_zero_zero,
    coe_rotZ_rotX_rotZ_zero_zero, coe_rotZ_rotX_rotZ_zero_zero] at h1_00
  simp only [Real.cos_pi_sub, Real.sin_pi_sub, hcos_ap, hsin_ap, Real.cos_neg,
    Real.sin_neg] at h1_00
  have hc13 : Real.cos (ρ 1) = Real.cos (ρ 3) := by
    have hmul : Real.sin α * Real.sin β * (Real.cos (ρ 1) - Real.cos (ρ 3)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hab | hdiff
    · exact absurd hab (mul_ne_zero hsinα hsinβ)
    · exact sub_eq_zero.mp hdiff
  have h2 : rotX (ρ 1) * (rotZ α * rotX (ρ 2) * rotZ β) * rotX (ρ 3) =
      rotZ (β - Real.pi) * rotX (-ρ 0) * rotZ (α - Real.pi) := by
    have hzb : rotZ (β - Real.pi) * rotZ (Real.pi - β) = 1 := by
      rw [← rotZ_add, show β - Real.pi + (Real.pi - β) = 0 by ring, rotZ_zero]
    calc rotX (ρ 1) * (rotZ α * rotX (ρ 2) * rotZ β) * rotX (ρ 3)
        = (rotZ (β - Real.pi) * rotZ (Real.pi - β)) *
            (rotX (ρ 1) * rotZ α * rotX (ρ 2)) * (rotZ β * rotX (ρ 3)) := by
          rw [hzb]; group
      _ = rotZ (β - Real.pi) * (rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α * rotX (ρ 2)) *
            (rotZ β * rotX (ρ 3)) := by group
      _ = rotZ (β - Real.pi) * (rotX (-ρ 0) * rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β)) *
            (rotZ β * rotX (ρ 3)) := by rw [hsplit]
      _ = rotZ (β - Real.pi) * rotX (-ρ 0) * rotZ (α - Real.pi) := by
          simp only [rotX_neg, rotZ_neg]; group
  have h2_00 := congrFun (congrFun (congrArg Subtype.val h2) 0) 0
  rw [Submonoid.coe_mul, Submonoid.coe_mul, coe_rotX_mul_rotX_zero_zero,
    coe_rotZ_rotX_rotZ_zero_zero, coe_rotZ_rotX_rotZ_zero_zero] at h2_00
  simp only [hcos_ap, hsin_ap, hcos_bp, hsin_bp, Real.cos_neg] at h2_00
  have hc02 : Real.cos (ρ 0) = Real.cos (ρ 2) := by
    have hmul : Real.sin α * Real.sin β * (Real.cos (ρ 0) - Real.cos (ρ 2)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hab | hdiff
    · exact absurd hab (mul_ne_zero hsinα hsinβ)
    · exact sub_eq_zero.mp hdiff
  exact ⟨hc13, hc02⟩

private lemma deg4_row2_entries (α β : ℝ) (ρ : Fin 4 → ℝ) :
    let L : Matrix (Fin 3) (Fin 3) ℝ :=
      (rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α * rotX (ρ 2) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    let R : Matrix (Fin 3) (Fin 3) ℝ :=
      (rotX (-ρ 0) * rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β) :
        Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    L 2 0 = Real.sin (ρ 1) * Real.sin α ∧
    L 2 1 = Real.sin (ρ 1) * Real.cos α * Real.cos (ρ 2) + Real.cos (ρ 1) * Real.sin (ρ 2) ∧
    L 2 2 = -Real.sin (ρ 1) * Real.cos α * Real.sin (ρ 2) + Real.cos (ρ 1) * Real.cos (ρ 2) ∧
    R 2 0 = Real.sin (ρ 0) * (Real.sin α * Real.cos β -
        Real.cos α * Real.sin β * Real.cos (ρ 3)) +
      Real.cos (ρ 0) * Real.sin (ρ 3) * Real.sin β ∧
    R 2 1 = Real.sin (ρ 0) * (Real.sin α * Real.sin β +
        Real.cos α * Real.cos β * Real.cos (ρ 3)) -
      Real.cos (ρ 0) * Real.sin (ρ 3) * Real.cos β ∧
    R 2 2 = Real.sin (ρ 0) * Real.cos α * Real.sin (ρ 3) + Real.cos (ρ 0) * Real.cos (ρ 3) := by
  have hcos_ap : Real.cos (α - Real.pi) = -Real.cos α := by
    rw [show α - Real.pi = -(Real.pi - α) by ring, Real.cos_neg, Real.cos_pi_sub]
  have hsin_ap : Real.sin (α - Real.pi) = -Real.sin α := by
    rw [show α - Real.pi = -(Real.pi - α) by ring, Real.sin_neg, Real.sin_pi_sub]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [-rotX_neg, -rotZ_neg, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three,
      Real.cos_pi_sub, Real.sin_pi_sub, hcos_ap, hsin_ap, Real.cos_neg, Real.sin_neg] <;>
    ring

private lemma deg4_split_of_weierstrass_eq {α β : ℝ} {ρ : Fin 4 → ℝ}
    {ca sa cb sb c0 s0 c1 s1 c2 s2 c3 s3 : ℝ}
    (hca : Real.cos α = ca) (hsa : Real.sin α = sa)
    (hcb : Real.cos β = cb) (hsb : Real.sin β = sb)
    (hc0 : Real.cos (ρ 0) = c0) (hs0 : Real.sin (ρ 0) = s0)
    (hc1 : Real.cos (ρ 1) = c1) (hs1 : Real.sin (ρ 1) = s1)
    (hc2 : Real.cos (ρ 2) = c2) (hs2 : Real.sin (ρ 2) = s2)
    (hc3 : Real.cos (ρ 3) = c3) (hs3 : Real.sin (ρ 3) = s3)
    (heq :
      Matrix.of ![![-cb, -sb, 0], ![sb, -cb, 0], ![0, 0, 1]] *
        Matrix.of ![![1, 0, 0], ![0, c1, -s1], ![0, s1, c1]] *
        Matrix.of ![![ca, -sa, 0], ![sa, ca, 0], ![0, 0, 1]] *
        Matrix.of ![![1, 0, 0], ![0, c2, -s2], ![0, s2, c2]] =
      Matrix.of ![![1, 0, 0], ![0, c0, s0], ![0, -s0, c0]] *
        Matrix.of ![![-ca, sa, 0], ![-sa, -ca, 0], ![0, 0, 1]] *
        Matrix.of ![![1, 0, 0], ![0, c3, s3], ![0, -s3, c3]] *
        Matrix.of ![![cb, sb, 0], ![-sb, cb, 0], ![0, 0, 1]]) :
    rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α * rotX (ρ 2) =
      rotX (-ρ 0) * rotZ (α - Real.pi) * rotX (-ρ 3) * rotZ (-β) := by
  have hcos_ap : Real.cos (α - Real.pi) = -ca := by
    rw [show α - Real.pi = -(Real.pi - α) by ring, Real.cos_neg, Real.cos_pi_sub, hca]
  have hsin_ap : Real.sin (α - Real.pi) = -sa := by
    rw [show α - Real.pi = -(Real.pi - α) by ring, Real.sin_neg, Real.sin_pi_sub, hsa]
  have hz1 : (rotZ (Real.pi - β) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![-cb, -sb, 0], ![sb, -cb, 0], ![0, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Real.cos_pi_sub, Real.sin_pi_sub, hcb, hsb]
  have hx1 : (rotX (ρ 1) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, c1, -s1], ![0, s1, c1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc1, hs1]
  have hz2 : (rotZ α : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![ca, -sa, 0], ![sa, ca, 0], ![0, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hca, hsa]
  have hx2 : (rotX (ρ 2) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, c2, -s2], ![0, s2, c2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hc2, hs2]
  have hx0 : (rotX (-ρ 0) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, c0, s0], ![0, -s0, c0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [-rotX_neg, Real.cos_neg, Real.sin_neg, hc0, hs0]
  have hz3 : (rotZ (α - Real.pi) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![-ca, sa, 0], ![-sa, -ca, 0], ![0, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hcos_ap, hsin_ap]
  have hx3 : (rotX (-ρ 3) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, c3, s3], ![0, -s3, c3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [-rotX_neg, Real.cos_neg, Real.sin_neg, hc3, hs3]
  have hz4 : (rotZ (-β) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![cb, sb, 0], ![-sb, cb, 0], ![0, 0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [-rotZ_neg, Real.cos_neg, Real.sin_neg, hcb, hsb]
  apply Subtype.ext
  simpa only [Submonoid.coe_mul, hz1, hx1, hz2, hx2, hx0, hz3, hx3, hz4] using heq

private lemma deg4_weierstrass_cases {a b t₀ t₁ : ℝ}
    (ha_pos : 0 < a) (ha_lt : a < 1) (hb_pos : 0 < b) (hb_le : b ≤ 1)
    {s2 s3 : ℝ} (hs2 : s2 = 1 ∨ s2 = -1) (hs3 : s3 = 1 ∨ s3 = -1)
    (he20 : (2 * t₁ / (1 + t₁ ^ 2)) * (2 * a / (1 + a ^ 2)) =
      (2 * t₀ / (1 + t₀ ^ 2)) * ((2 * a / (1 + a ^ 2)) * ((1 - b ^ 2) / (1 + b ^ 2)) -
        ((1 - a ^ 2) / (1 + a ^ 2)) * (2 * b / (1 + b ^ 2)) * ((1 - t₁ ^ 2) / (1 + t₁ ^ 2))) +
      ((1 - t₀ ^ 2) / (1 + t₀ ^ 2)) * (s3 * (2 * t₁ / (1 + t₁ ^ 2))) * (2 * b / (1 + b ^ 2)))
    (he21 : (2 * t₁ / (1 + t₁ ^ 2)) * ((1 - a ^ 2) / (1 + a ^ 2)) * ((1 - t₀ ^ 2) / (1 + t₀ ^ 2)) +
        ((1 - t₁ ^ 2) / (1 + t₁ ^ 2)) * (s2 * (2 * t₀ / (1 + t₀ ^ 2))) =
      (2 * t₀ / (1 + t₀ ^ 2)) * ((2 * a / (1 + a ^ 2)) * (2 * b / (1 + b ^ 2)) +
        ((1 - a ^ 2) / (1 + a ^ 2)) * ((1 - b ^ 2) / (1 + b ^ 2)) *
          ((1 - t₁ ^ 2) / (1 + t₁ ^ 2))) -
      ((1 - t₀ ^ 2) / (1 + t₀ ^ 2)) * (s3 * (2 * t₁ / (1 + t₁ ^ 2))) *
        ((1 - b ^ 2) / (1 + b ^ 2)))
    (he22 : -(2 * t₁ / (1 + t₁ ^ 2)) * ((1 - a ^ 2) / (1 + a ^ 2)) *
        (s2 * (2 * t₀ / (1 + t₀ ^ 2))) +
        ((1 - t₁ ^ 2) / (1 + t₁ ^ 2)) * ((1 - t₀ ^ 2) / (1 + t₀ ^ 2)) =
      (2 * t₀ / (1 + t₀ ^ 2)) * ((1 - a ^ 2) / (1 + a ^ 2)) * (s3 * (2 * t₁ / (1 + t₁ ^ 2))) +
        ((1 - t₀ ^ 2) / (1 + t₀ ^ 2)) * ((1 - t₁ ^ 2) / (1 + t₁ ^ 2))) :
    (s2 = -1 ∧ s3 = 1 ∧ t₀ = (1 - a * b) / (1 + a * b) * t₁) ∨
    (s2 = 1 ∧ s3 = -1 ∧ t₁ = (a - b) / (a + b) * t₀) ∨
    (t₀ = 0 ∧ t₁ = 0) ∨
    (s2 = 1 ∧ s3 = 1 ∧ t₁ = 0 ∧ (a - b) * t₀ = 0) := by
  have hda : 1 + a ^ 2 ≠ 0 := by positivity
  have hdb : 1 + b ^ 2 ≠ 0 := by positivity
  have hd0 : 1 + t₀ ^ 2 ≠ 0 := by positivity
  have hd1 : 1 + t₁ ^ 2 ≠ 0 := by positivity
  have h1ma2_pos : 0 < 1 - a ^ 2 := by
    have : (1 - a) * (1 + a) > 0 := mul_pos (by linarith) (by linarith)
    linarith [show (1 - a) * (1 + a) = 1 - a ^ 2 by ring]
  have hab_lt1 : a * b < 1 := by
    calc a * b ≤ a * 1 := mul_le_mul_of_nonneg_left hb_le ha_pos.le
      _ < 1 := by linarith
  have h1mab2_pos : 0 < 1 - a ^ 2 * b ^ 2 := by
    have hpos : 0 < (1 - a * b) * (1 + a * b) := mul_pos (by linarith) (by positivity)
    linarith [show (1 - a * b) * (1 + a * b) = 1 - a ^ 2 * b ^ 2 by ring]
  field_simp [hda, hdb, hd0, hd1] at he20 he21
  field_simp [hda, hd0, hd1] at he22
  rcases hs2 with rfl | rfl <;> rcases hs3 with rfl | rfl
  · -- s2 = 1, s3 = 1
    have hfac22 : (8 * (1 - a ^ 2)) * (t₀ * t₁) = 0 := by linarith
    have hc22 : 8 * (1 - a ^ 2) ≠ 0 := by positivity
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac22).resolve_left hc22) with ht0 | ht1
    · rw [ht0] at he21
      have hfac21 : (2 * (1 - a ^ 2 * b ^ 2)) * t₁ = 0 := by linarith
      have hc21 : 2 * (1 - a ^ 2 * b ^ 2) ≠ 0 := by positivity
      exact Or.inr (Or.inr (Or.inl ⟨ht0, (mul_eq_zero.mp hfac21).resolve_left hc21⟩))
    · rw [ht1] at he20
      have hfac20 : (1 + a * b) * ((a - b) * t₀) = 0 := by linarith
      have hc20 : 1 + a * b ≠ 0 := by positivity
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ht1, (mul_eq_zero.mp hfac20).resolve_left hc20⟩))
  · -- s2 = 1, s3 = -1 (Mode 2)
    have hcomb : (4 * a * (1 + b ^ 2)) * (t₁ * (a + b) - (a - b) * t₀) = 0 := by
      linear_combination 2 * (a + b) * he20 - (1 - a * b) * he21
    have hc : 4 * a * (1 + b ^ 2) ≠ 0 := by positivity
    have hrel : t₁ * (a + b) = (a - b) * t₀ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hc)
    have hab_ne : a + b ≠ 0 := by positivity
    refine Or.inr (Or.inl ⟨rfl, rfl, ?_⟩)
    field_simp [hab_ne]; exact hrel
  · -- s2 = -1, s3 = 1 (Mode 1)
    have hcomb : (4 * a * (1 + b ^ 2)) * (t₀ * (1 + a * b) - (1 - a * b) * t₁) = 0 := by
      linear_combination -2 * (1 - a * b) * he20 - (a + b) * he21
    have hc : 4 * a * (1 + b ^ 2) ≠ 0 := by positivity
    have hrel : t₀ * (1 + a * b) = (1 - a * b) * t₁ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hc)
    have hab_ne : 1 + a * b ≠ 0 := by positivity
    refine Or.inl ⟨rfl, rfl, ?_⟩
    field_simp [hab_ne]; exact hrel
  · -- s2 = -1, s3 = -1
    have hfac22 : (8 * (1 - a ^ 2)) * (t₀ * t₁) = 0 := by linarith
    have hc22 : 8 * (1 - a ^ 2) ≠ 0 := by positivity
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac22).resolve_left hc22) with ht0 | ht1
    · rw [ht0] at he20
      have hfac20 : ((a + b) * (1 + a * b)) * t₁ = 0 := by linarith
      have hc20 : (a + b) * (1 + a * b) ≠ 0 := by positivity
      exact Or.inr (Or.inr (Or.inl ⟨ht0, (mul_eq_zero.mp hfac20).resolve_left hc20⟩))
    · rw [ht1] at he21
      have hfac21 : (2 * (1 + a * b) ^ 2) * t₀ = 0 := by linarith
      have hc21 : 2 * (1 + a * b) ^ 2 ≠ 0 := by positivity
      exact Or.inr (Or.inr (Or.inl ⟨(mul_eq_zero.mp hfac21).resolve_left hc21, ht1⟩))

private lemma deg4_mode1_matrix_id (a b t₁ d : ℝ) (hd : d ≠ 0)
    (hd_eq : d = (1 + a * b) ^ 2 + ((1 - a * b) * t₁) ^ 2) :
    let ca := (1 - a ^ 2) / (1 + a ^ 2)
    let sa := 2 * a / (1 + a ^ 2)
    let cb := (1 - b ^ 2) / (1 + b ^ 2)
    let sb := 2 * b / (1 + b ^ 2)
    let c0 := ((1 + a * b) ^ 2 - ((1 - a * b) * t₁) ^ 2) / d
    let s0 := 2 * (1 + a * b) * ((1 - a * b) * t₁) / d
    let c1 := (1 - t₁ ^ 2) / (1 + t₁ ^ 2)
    let s1 := 2 * t₁ / (1 + t₁ ^ 2)
    Matrix.of ![![-cb, -sb, 0], ![sb, -cb, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, 0], ![0, c1, -s1], ![0, s1, c1]] *
      Matrix.of ![![ca, -sa, 0], ![sa, ca, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, 0], ![0, c0, s0], ![0, -s0, c0]] =
    Matrix.of ![![1, 0, 0], ![0, c0, s0], ![0, -s0, c0]] *
      Matrix.of ![![-ca, sa, 0], ![-sa, -ca, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, 0], ![0, c1, s1], ![0, -s1, c1]] *
      Matrix.of ![![cb, sb, 0], ![-sb, cb, 0], ![0, 0, 1]] := by
  intro ca sa cb sb c0 s0 c1 s1
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp [ca, sa, cb, sb, c0, s0, c1, s1, Matrix.mul_apply] <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] <;>
    field_simp [hd] <;>
    clear ca sa cb sb c0 s0 c1 s1 hd <;>
    subst hd_eq <;>
    ring

private lemma deg4_mode2_matrix_id (a b t₀ d : ℝ) (hd : d ≠ 0)
    (hd_eq : d = (a + b) ^ 2 + ((a - b) * t₀) ^ 2) :
    let ca := (1 - a ^ 2) / (1 + a ^ 2)
    let sa := 2 * a / (1 + a ^ 2)
    let cb := (1 - b ^ 2) / (1 + b ^ 2)
    let sb := 2 * b / (1 + b ^ 2)
    let c0 := (1 - t₀ ^ 2) / (1 + t₀ ^ 2)
    let s0 := 2 * t₀ / (1 + t₀ ^ 2)
    let c1 := ((a + b) ^ 2 - ((a - b) * t₀) ^ 2) / d
    let s1 := 2 * (a + b) * ((a - b) * t₀) / d
    Matrix.of ![![-cb, -sb, 0], ![sb, -cb, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, 0], ![0, c1, -s1], ![0, s1, c1]] *
      Matrix.of ![![ca, -sa, 0], ![sa, ca, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, 0], ![0, c0, -s0], ![0, s0, c0]] =
    Matrix.of ![![1, 0, 0], ![0, c0, s0], ![0, -s0, c0]] *
      Matrix.of ![![-ca, sa, 0], ![-sa, -ca, 0], ![0, 0, 1]] *
      Matrix.of ![![1, 0, 0], ![0, c1, -s1], ![0, s1, c1]] *
      Matrix.of ![![cb, sb, 0], ![-sb, cb, 0], ![0, 0, 1]] := by
  intro ca sa cb sb c0 s0 c1 s1
  ext i j
  fin_cases i <;> fin_cases j <;>
    dsimp [ca, sa, cb, sb, c0, s0, c1, s1, Matrix.mul_apply] <;>
    simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] <;>
    field_simp [hd] <;>
    clear ca sa cb sb c0 s0 c1 s1 hd <;>
    subst hd_eq <;>
    ring

private lemma deg4_closure_unified {α β : ℝ} (hα0 : 0 < α) (hα2 : α < Real.pi / 2)
    (hαβ : α ≤ β) (hβ2 : β ≤ Real.pi / 2) {ρ : Fin 4 → ℝ}
    (hρ : ∀ i : Fin 4, ρ i ∈ Set.Ioo (-Real.pi) Real.pi) :
    rotX (ρ 0) * rotZ (Real.pi - β) * rotX (ρ 1) * rotZ α *
        rotX (ρ 2) * rotZ β * rotX (ρ 3) * rotZ (Real.pi - α) = 1 ↔
      IsDeg4Mode1 α β ρ ∨ IsDeg4Mode2 α β ρ := by
  rw [deg4_prod_eq_one_iff_split]
  have hα_pi : α < Real.pi := by linarith
  have hβ0 : 0 < β := lt_of_lt_of_le hα0 hαβ
  have hβ_pi : β < Real.pi := by linarith
  have hcα_half : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcβ_half : 0 < Real.cos (β / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hc0_half : 0 < Real.cos (ρ 0 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hρ 0).1], by linarith [(hρ 0).2]⟩
  have hc1_half : 0 < Real.cos (ρ 1 / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hρ 1).1], by linarith [(hρ 1).2]⟩
  let a := Real.tan (α / 2)
  let b := Real.tan (β / 2)
  let t₀ := Real.tan (ρ 0 / 2)
  let t₁ := Real.tan (ρ 1 / 2)
  have ha_pos : 0 < a := by
    dsimp [a]; rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hcα_half
  have hb_pos : 0 < b := by
    dsimp [b]; rw [Real.tan_eq_sin_div_cos]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hcβ_half
  have ha_lt_one : a < 1 := by
    have hlt : α / 2 < Real.pi / 4 := by linarith
    have hm := Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ hlt
    simpa [a, Real.tan_pi_div_four] using hm
  have hb_le_one : b ≤ 1 := by
    rcases eq_or_lt_of_le hβ2 with rfl | hlt
    · simp [b, show Real.pi / 2 / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four]
    · have hlt' : β / 2 < Real.pi / 4 := by linarith
      have hm := Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith⟩ ⟨by linarith [Real.pi_pos], by linarith⟩ hlt'
      exact (by simpa [b, Real.tan_pi_div_four] using hm : b < 1).le
  have hca : Real.cos α = (1 - a ^ 2) / (1 + a ^ 2) := cos_eq_weierstrass hcα_half.ne'
  have hsa : Real.sin α = 2 * a / (1 + a ^ 2) := sin_eq_weierstrass hcα_half.ne'
  have hcb : Real.cos β = (1 - b ^ 2) / (1 + b ^ 2) := cos_eq_weierstrass hcβ_half.ne'
  have hsb : Real.sin β = 2 * b / (1 + b ^ 2) := sin_eq_weierstrass hcβ_half.ne'
  have hc0 : Real.cos (ρ 0) = (1 - t₀ ^ 2) / (1 + t₀ ^ 2) := cos_eq_weierstrass hc0_half.ne'
  have hs0 : Real.sin (ρ 0) = 2 * t₀ / (1 + t₀ ^ 2) := sin_eq_weierstrass hc0_half.ne'
  have hc1 : Real.cos (ρ 1) = (1 - t₁ ^ 2) / (1 + t₁ ^ 2) := cos_eq_weierstrass hc1_half.ne'
  have hs1 : Real.sin (ρ 1) = 2 * t₁ / (1 + t₁ ^ 2) := sin_eq_weierstrass hc1_half.ne'
  have hP_tan := deg4MultP_eq_tan hα0 hα_pi hβ0 hβ_pi
  have hQ_tan := deg4MultQ_eq_tan hα0 hα_pi hβ0 hβ_pi
  constructor
  · intro hsplit
    have hsinα_ne : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα0 hα_pi).ne'
    have hsinβ_ne : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ0 hβ_pi).ne'
    obtain ⟨hc13, hc02⟩ := cos_eq_of_deg4_split hsinα_ne hsinβ_ne hsplit
    obtain ⟨hL20, hL21, hL22, hR20, hR21, hR22⟩ := deg4_row2_entries α β ρ
    have he20 : Real.sin (ρ 1) * Real.sin α =
        Real.sin (ρ 0) * (Real.sin α * Real.cos β - Real.cos α * Real.sin β * Real.cos (ρ 3)) +
          Real.cos (ρ 0) * Real.sin (ρ 3) * Real.sin β := by
      rw [← hL20, ← hR20, hsplit]
    have he21 : Real.sin (ρ 1) * Real.cos α * Real.cos (ρ 2) + Real.cos (ρ 1) * Real.sin (ρ 2) =
        Real.sin (ρ 0) * (Real.sin α * Real.sin β + Real.cos α * Real.cos β * Real.cos (ρ 3)) -
          Real.cos (ρ 0) * Real.sin (ρ 3) * Real.cos β := by
      rw [← hL21, ← hR21, hsplit]
    have he22 : -Real.sin (ρ 1) * Real.cos α * Real.sin (ρ 2) + Real.cos (ρ 1) * Real.cos (ρ 2) =
        Real.sin (ρ 0) * Real.cos α * Real.sin (ρ 3) + Real.cos (ρ 0) * Real.cos (ρ 3) := by
      rw [← hL22, ← hR22, hsplit]
    obtain ⟨s2, hs2_val, h02_rel, hs2_sin⟩ :
        ∃ s2 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ ρ 2 = s2 * ρ 0 ∧
          Real.sin (ρ 2) = s2 * Real.sin (ρ 0) := by
      rcases eq_or_eq_neg_of_cos_eq (hρ 0) (hρ 2) hc02 with h | h
      · exact ⟨1, Or.inl rfl, by linarith, by rw [← h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by linarith, by rw [show ρ 2 = -ρ 0 by linarith, Real.sin_neg]; ring⟩
    obtain ⟨s3, hs3_val, h13_rel, hs3_sin⟩ :
        ∃ s3 : ℝ, (s3 = 1 ∨ s3 = -1) ∧ ρ 3 = s3 * ρ 1 ∧
          Real.sin (ρ 3) = s3 * Real.sin (ρ 1) := by
      rcases eq_or_eq_neg_of_cos_eq (hρ 1) (hρ 3) hc13 with h | h
      · exact ⟨1, Or.inl rfl, by linarith, by rw [← h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by linarith, by rw [show ρ 3 = -ρ 1 by linarith, Real.sin_neg]; ring⟩
    rw [← hc13, hs3_sin, hca, hsa, hcb, hsb, hc0, hs0, hc1, hs1] at he20
    rw [← hc02, ← hc13, hs2_sin, hs3_sin, hca, hsa, hcb, hsb, hc0, hs0, hc1, hs1] at he21
    rw [← hc02, ← hc13, hs2_sin, hs3_sin, hca, hc0, hs0, hc1, hs1] at he22
    rcases deg4_weierstrass_cases ha_pos ha_lt_one hb_pos hb_le_one hs2_val hs3_val
      he20 he21 he22 with ⟨rfl, rfl, hrel⟩ | ⟨rfl, rfl, hrel⟩ | ⟨ht0, ht1⟩ |
        ⟨rfl, rfl, ht1, hba⟩
    · left
      refine ⟨by linarith, by linarith, ?_⟩
      change t₀ = deg4MultP α β * t₁; rwa [hP_tan]
    · right
      refine ⟨by linarith, by linarith, ?_⟩
      change t₁ = deg4MultQ α β * t₀; rwa [hQ_tan]
    · left
      have h0z : ρ 0 = 0 := tan_half_eq_zero_imp (hρ 0) ht0
      have h1z : ρ 1 = 0 := tan_half_eq_zero_imp (hρ 1) ht1
      exact ⟨by simp [h02_rel, h0z], by simp [h13_rel, h1z], by simp [t₀, t₁, ht0, ht1]⟩
    · right
      have h1z : ρ 1 = 0 := tan_half_eq_zero_imp (hρ 1) ht1
      refine ⟨by linarith, by simp [h13_rel, h1z], ?_⟩
      change t₁ = deg4MultQ α β * t₀
      rw [ht1, hQ_tan]
      change (0 : ℝ) = (a - b) / (a + b) * t₀
      rw [div_mul_eq_mul_div, hba, zero_div]
  · rintro (⟨h02, h13, htan⟩ | ⟨h02, h13, htan⟩)
    · have h2_eq : ρ 2 = -ρ 0 := by linarith
      have h3_eq : ρ 3 = ρ 1 := h13.symm
      have ht0_eq : t₀ = (1 - a * b) / (1 + a * b) * t₁ := by
        simpa only [t₀, t₁, a, b, hP_tan] using htan
      have hab_ne : 1 + a * b ≠ 0 := by positivity
      have hd0' : (1 + a * b) ^ 2 + ((1 - a * b) * t₁) ^ 2 ≠ 0 := by positivity
      have hc0' : Real.cos (ρ 0) =
          ((1 + a * b) ^ 2 - ((1 - a * b) * t₁) ^ 2) /
            ((1 + a * b) ^ 2 + ((1 - a * b) * t₁) ^ 2) := by
        rw [hc0, ht0_eq]; field_simp [hab_ne, hd0']
      have hs0' : Real.sin (ρ 0) =
          2 * (1 + a * b) * ((1 - a * b) * t₁) /
            ((1 + a * b) ^ 2 + ((1 - a * b) * t₁) ^ 2) := by
        rw [hs0, ht0_eq]; field_simp [hab_ne, hd0']
      refine deg4_split_of_weierstrass_eq hca hsa hcb hsb hc0' hs0' hc1 hs1
        (by rw [h2_eq, Real.cos_neg, hc0']) (by rw [h2_eq, Real.sin_neg, hs0'])
        (by rw [h3_eq, hc1]) (by rw [h3_eq, hs1]) ?_
      simpa only [neg_neg] using deg4_mode1_matrix_id a b t₁ _ hd0' rfl
    · have h2_eq : ρ 2 = ρ 0 := h02.symm
      have h3_eq : ρ 3 = -ρ 1 := by linarith
      have ht1_eq : t₁ = (a - b) / (a + b) * t₀ := by
        simpa only [t₀, t₁, a, b, hQ_tan] using htan
      have hab_ne : a + b ≠ 0 := by positivity
      have hd1' : (a + b) ^ 2 + ((a - b) * t₀) ^ 2 ≠ 0 := by positivity
      have hc1' : Real.cos (ρ 1) =
          ((a + b) ^ 2 - ((a - b) * t₀) ^ 2) /
            ((a + b) ^ 2 + ((a - b) * t₀) ^ 2) := by
        rw [hc1, ht1_eq]; field_simp [hab_ne, hd1']
      have hs1' : Real.sin (ρ 1) =
          2 * (a + b) * ((a - b) * t₀) /
            ((a + b) ^ 2 + ((a - b) * t₀) ^ 2) := by
        rw [hs1, ht1_eq]; field_simp [hab_ne, hd1']
      refine deg4_split_of_weierstrass_eq hca hsa hcb hsb hc0 hs0 hc1' hs1'
        (by rw [h2_eq, hc0]) (by rw [h2_eq, hs0])
        (by rw [h3_eq, Real.cos_neg, hc1']) (by rw [h3_eq, Real.sin_neg, hs1']) ?_
      simpa only [neg_neg] using deg4_mode2_matrix_id a b t₀ _ hd1' rfl

/-- **Belcastro--Hull `SO(3)` closure equivalence for a flat-foldable degree-4 vertex**:
for `0 < α < β ≤ π / 2` and `ρ ∈ (-π, π)^4`, `belcastroHullProduct (deg4Pattern α β ...) ρ = 1`
holds if and only if `ρ` satisfies `IsDeg4Mode1 α β ρ` or `IsDeg4Mode2 α β ρ`. -/
theorem belcastroHullProduct_deg4Pattern_eq_one_iff {α β : ℝ} (hα : 0 < α) (hβ : α < β)
    (hβ2 : β ≤ Real.pi / 2) {ρ : Fin 4 → ℝ}
    (hρ : ∀ i : Fin 4, ρ i ∈ Set.Ioo (-Real.pi) Real.pi) :
    belcastroHullProduct (deg4Pattern α β hα hβ hβ2) ρ = 1 ↔
      IsDeg4Mode1 α β ρ ∨ IsDeg4Mode2 α β ρ := by
  rw [belcastroHullProduct_fin4]
  simp only [deg4Pattern_sectorAngle, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact deg4_closure_unified hα (lt_of_lt_of_le hβ hβ2) hβ.le hβ2 hρ

/-- **Classification of rigid folded states of a flat-foldable degree-4 vertex**:
every rigid folded state of `deg4Pattern α β hα hβ hβ2` (`0 < α < β ≤ π / 2`) satisfies
either `IsDeg4Mode1 α β ρ` or `IsDeg4Mode2 α β ρ`. -/
theorem isRigidFoldedState_deg4Pattern_imp {α β : ℝ} (hα : 0 < α) (hβ : α < β)
    (hβ2 : β ≤ Real.pi / 2) {ρ : Fin 4 → ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsRigidFoldedState (deg4Pattern α β hα hβ hβ2) ρ f) :
    IsDeg4Mode1 α β ρ ∨ IsDeg4Mode2 α β ρ :=
  (belcastroHullProduct_deg4Pattern_eq_one_iff hα hβ hβ2 (hf.mem_Ioo_pi (by decide))).mp
    (belcastroHullProduct_eq_one_of_isRigidFoldedState hf)

/-- Every configuration-space point `ρ ∈ C(deg4Pattern α β hα hβ hβ2)` satisfies
`IsDeg4Mode1 α β ρ` or `IsDeg4Mode2 α β ρ`. -/
theorem inConfigSpace_deg4Pattern_imp {α β : ℝ} (hα : 0 < α) (hβ : α < β)
    (hβ2 : β ≤ Real.pi / 2) {ρ : Fin 4 → ℝ}
    (hρ : InConfigSpace (deg4Pattern α β hα hβ hβ2) ρ) :
    IsDeg4Mode1 α β ρ ∨ IsDeg4Mode2 α β ρ := by
  obtain ⟨f, hf⟩ := (inConfigSpace_iff _ ρ).mp hρ
  exact isRigidFoldedState_deg4Pattern_imp hα hβ hβ2 hf

/-- Existence of a non-stationary genuine `IsRigidFolding` through the unfolded state realizing
Mode 1 on `deg4Pattern α β hα hβ hβ2`. -/
theorem exists_deg4_mode1_rigidFolding {α β : ℝ} (hα : 0 < α) (hβ : α < β)
    (hβ2 : β ≤ Real.pi / 2) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 4 → ℝ,
      IsRigidFolding (deg4Pattern α β hα hβ hβ2) (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε, IsDeg4Mode1 α β (γ t)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t ≠ 0) := by
  let r0 : ℝ → ℝ := fun s ↦ 2 * Real.arctan (deg4MultP α β * s)
  let r1 : ℝ → ℝ := fun s ↦ 2 * Real.arctan s
  let raw : ℝ → Fin 4 → ℝ := fun s ↦ ![r0 s, r1 s, -r0 s, r1 s]
  have hr0 : Continuous r0 :=
    continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  have hr1 : Continuous r1 := continuous_const.mul Real.continuous_arctan
  have hcont : Continuous raw := continuous_pi fun i ↦ by
    fin_cases i <;> dsimp [raw] <;> first | exact hr0 | exact hr1 | exact hr0.neg
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw, r0, r1]
  have hmode : ∀ s : ℝ, IsDeg4Mode1 α β (raw s) := fun s ↦
    ⟨by simp [raw], by simp [raw],
      by simp [raw, r0, r1, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]⟩
  have hIoo : ∀ s : ℝ, ∀ i : Fin 4, raw s i ∈ Set.Ioo (-Real.pi) Real.pi := fun s i ↦ by
    have hb1 := Real.neg_pi_div_two_lt_arctan (deg4MultP α β * s)
    have hb2 := Real.arctan_lt_pi_div_two (deg4MultP α β * s)
    have hb3 := Real.neg_pi_div_two_lt_arctan s
    have hb4 := Real.arctan_lt_pi_div_two s
    fin_cases i <;> dsimp [raw, r0, r1] <;> constructor <;> linarith
  have hcl : ∀ s : ℝ, |s| ≤ 1 →
      belcastroHullProduct (deg4Pattern α β hα hβ hβ2) (raw s) = 1 := fun s _ ↦
    (belcastroHullProduct_deg4Pattern_eq_one_iff hα hβ hβ2 (hIoo s)).mpr (Or.inl (hmode s))
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    (deg4Pattern α β hα hβ hβ2) (deg4Pattern_sectorAngle_lt_pi α β hα hβ hβ2) hcont h0 one_pos hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ hmode t.1, fun t ht hγ0 ↦ ?_⟩
  have h1 : raw t.1 1 = 0 := congrFun hγ0 1
  dsimp [raw, r1] at h1; exact ht (arctan_eq_zero_imp (by linarith))

/-- Existence of a non-stationary genuine `IsRigidFolding` through the unfolded state realizing
Mode 2 on `deg4Pattern α β hα hβ hβ2`. -/
theorem exists_deg4_mode2_rigidFolding {α β : ℝ} (hα : 0 < α) (hβ : α < β)
    (hβ2 : β ≤ Real.pi / 2) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 4 → ℝ,
      IsRigidFolding (deg4Pattern α β hα hβ hβ2) (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε, IsDeg4Mode2 α β (γ t)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t ≠ 0) := by
  let r0 : ℝ → ℝ := fun s ↦ 2 * Real.arctan s
  let r1 : ℝ → ℝ := fun s ↦ 2 * Real.arctan (deg4MultQ α β * s)
  let raw : ℝ → Fin 4 → ℝ := fun s ↦ ![r0 s, r1 s, r0 s, -r1 s]
  have hr0 : Continuous r0 := continuous_const.mul Real.continuous_arctan
  have hr1 : Continuous r1 :=
    continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  have hcont : Continuous raw := continuous_pi fun i ↦ by
    fin_cases i <;> dsimp [raw] <;> first | exact hr0 | exact hr1 | exact hr1.neg
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw, r0, r1]
  have hmode : ∀ s : ℝ, IsDeg4Mode2 α β (raw s) := fun s ↦
    ⟨by simp [raw], by simp [raw],
      by simp [raw, r0, r1, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.tan_arctan]⟩
  have hIoo : ∀ s : ℝ, ∀ i : Fin 4, raw s i ∈ Set.Ioo (-Real.pi) Real.pi := fun s i ↦ by
    have hb1 := Real.neg_pi_div_two_lt_arctan (deg4MultQ α β * s)
    have hb2 := Real.arctan_lt_pi_div_two (deg4MultQ α β * s)
    have hb3 := Real.neg_pi_div_two_lt_arctan s
    have hb4 := Real.arctan_lt_pi_div_two s
    fin_cases i <;> dsimp [raw, r0, r1] <;> constructor <;> linarith
  have hcl : ∀ s : ℝ, |s| ≤ 1 →
      belcastroHullProduct (deg4Pattern α β hα hβ hβ2) (raw s) = 1 := fun s _ ↦
    (belcastroHullProduct_deg4Pattern_eq_one_iff hα hβ hβ2 (hIoo s)).mpr (Or.inr (hmode s))
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    (deg4Pattern α β hα hβ hβ2) (deg4Pattern_sectorAngle_lt_pi α β hα hβ hβ2) hcont h0 one_pos hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ hmode t.1, fun t ht hγ0 ↦ ?_⟩
  have h0' : raw t.1 0 = 0 := congrFun hγ0 0
  dsimp [raw, r0] at h0'; exact ht (arctan_eq_zero_imp (by linarith))

/-! ### 3. Bird's-foot crease pattern (`α = β < π / 2`) and erratum disproof -/

/-- The reflection-symmetric bird's-foot degree-4 crease pattern with sector angles
`(π - α, α, α, π - α)` for `0 < α < π / 2`. -/
noncomputable def birdsFootPattern (α : ℝ) (hα : 0 < α) (hα2 : α < Real.pi / 2) :
    CreasePattern 4 where
  sectorAngle := ![Real.pi - α, α, α, Real.pi - α]
  sectorAngle_pos i := by fin_cases i <;> simp <;> linarith [Real.pi_pos]
  sum_sectorAngle := by simp [Fin.sum_univ_four]; ring

@[simp]
theorem birdsFootPattern_sectorAngle (α : ℝ) (hα : 0 < α) (hα2 : α < Real.pi / 2) (i : Fin 4) :
    (birdsFootPattern α hα hα2).sectorAngle i =
      (![Real.pi - α, α, α, Real.pi - α] : Fin 4 → ℝ) i := (rfl)

/-- Every sector angle of `birdsFootPattern α` is strictly less than `π`. -/
theorem birdsFootPattern_sectorAngle_lt_pi (α : ℝ) (hα : 0 < α) (hα2 : α < Real.pi / 2)
    (i : Fin 4) : (birdsFootPattern α hα hα2).sectorAngle i < Real.pi := by
  fin_cases i <;> simp <;> linarith

/-- At `α = β`, the Mode 1 multiplier evaluates to `deg4MultP α α = cos α`. -/
@[simp]
theorem deg4MultP_self (α : ℝ) : deg4MultP α α = Real.cos α := by
  rw [deg4MultP_def, sub_self, zero_div, Real.cos_zero, div_one, show (α + α) / 2 = α by ring]

/-- At `α = β`, the Mode 2 multiplier evaluates to `deg4MultQ α α = 0`. -/
@[simp]
theorem deg4MultQ_self (α : ℝ) : deg4MultQ α α = 0 := by
  rw [deg4MultQ_def, sub_self, zero_div, Real.sin_zero, zero_div]

/-- Disproof of the bird's-foot equality claim `p(α, α) = q(α, α)`: for every `0 < α < π / 2`,
`deg4MultP α α = cos α > 0` while `deg4MultQ α α = 0`, so `deg4MultP α α ≠ deg4MultQ α α`. -/
theorem deg4MultP_ne_deg4MultQ_of_birdsFoot {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) :
    deg4MultP α α ≠ deg4MultQ α α := by
  rw [deg4MultP_self, deg4MultQ_self]
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2⟩).ne'

/-- Concrete specialization at `α = π / 4`:
`deg4MultP (π / 4) (π / 4) ≠ deg4MultQ (π / 4) (π / 4)`. -/
theorem deg4MultP_ne_deg4MultQ_pi_div_four :
    deg4MultP (Real.pi / 4) (Real.pi / 4) ≠ deg4MultQ (Real.pi / 4) (Real.pi / 4) :=
  deg4MultP_ne_deg4MultQ_of_birdsFoot (by positivity) (by linarith [Real.pi_pos])

/-- **Full `SO(3)` closure characterization of the bird's-foot pattern**: on `(-π, π)^4`,
`belcastroHullProduct (birdsFootPattern α hα hα2) ρ = 1` holds if and only if either
`(ρ 0 = -ρ 2 ∧ ρ 1 = ρ 3 ∧ tan(ρ 0 / 2) = cos α * tan(ρ 1 / 2))` (Mode 1) or
`(ρ 0 = ρ 2 ∧ ρ 1 = 0 ∧ ρ 3 = 0)` (book-folding along the collinear crease pair `(c₁, c₃)`). -/
theorem belcastroHullProduct_birdsFootPattern_eq_one_iff {α : ℝ} (hα : 0 < α)
    (hα2 : α < Real.pi / 2) {ρ : Fin 4 → ℝ}
    (hρ : ∀ i : Fin 4, ρ i ∈ Set.Ioo (-Real.pi) Real.pi) :
    belcastroHullProduct (birdsFootPattern α hα hα2) ρ = 1 ↔
      (ρ 0 = -ρ 2 ∧ ρ 1 = ρ 3 ∧ Real.tan (ρ 0 / 2) = Real.cos α * Real.tan (ρ 1 / 2)) ∨
        (ρ 0 = ρ 2 ∧ ρ 1 = 0 ∧ ρ 3 = 0) := by
  rw [belcastroHullProduct_fin4]
  simp only [birdsFootPattern_sectorAngle, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [deg4_closure_unified hα hα2 (le_refl α) hα2.le hρ]
  refine or_congr (by simp [IsDeg4Mode1]) ?_
  simp only [IsDeg4Mode2, deg4MultQ_self, zero_mul]
  refine ⟨fun ⟨h02, h13, htan⟩ ↦ ?_, fun ⟨h02, h1z, h3z⟩ ↦ ⟨h02, by linarith, by simp [h1z]⟩⟩
  have h1z : ρ 1 = 0 := tan_half_eq_zero_imp (hρ 1) htan
  exact ⟨h02, h1z, by linarith⟩

/-- Every configuration-space point of `birdsFootPattern α hα hα2` satisfies either Mode 1
or the collinear book-fold mode `ρ 0 = ρ 2 ∧ ρ 1 = 0 ∧ ρ 3 = 0`. -/
theorem inConfigSpace_birdsFootPattern_imp {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2)
    {ρ : Fin 4 → ℝ} (hρ : InConfigSpace (birdsFootPattern α hα hα2) ρ) :
    (ρ 0 = -ρ 2 ∧ ρ 1 = ρ 3 ∧ Real.tan (ρ 0 / 2) = Real.cos α * Real.tan (ρ 1 / 2)) ∨
      (ρ 0 = ρ 2 ∧ ρ 1 = 0 ∧ ρ 3 = 0) :=
  (belcastroHullProduct_birdsFootPattern_eq_one_iff hα hα2 (hρ.mem_Ioo_pi (by decide))).mp
    hρ.belcastroHullProduct_eq_one

/-- Genuine `IsRigidFolding` witness for the second (book-fold) mode `![s, 0, s, 0]` on
`birdsFootPattern α hα hα2`, proving that `birdsFootPattern` admits a second rigid folding mode
distinct from Mode 1 away from the unfolded state. -/
theorem exists_birdsFoot_book_rigidFolding {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2) :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 4 → ℝ,
      IsRigidFolding (birdsFootPattern α hα hα2) (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε, γ t 0 = γ t 2 ∧ γ t 1 = 0 ∧ γ t 3 = 0) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → ¬IsDeg4Mode1 α α (γ t)) := by
  let r0 : ℝ → ℝ := fun s ↦ 2 * Real.arctan s
  let raw : ℝ → Fin 4 → ℝ := fun s ↦ ![r0 s, 0, r0 s, 0]
  have hcont : Continuous raw := continuous_pi fun i ↦ by
    fin_cases i <;> dsimp [raw] <;>
      first | exact continuous_const.mul Real.continuous_arctan | exact continuous_const
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw, r0]
  have hIoo : ∀ s : ℝ, ∀ i : Fin 4, raw s i ∈ Set.Ioo (-Real.pi) Real.pi := fun s i ↦ by
    have hb1 := Real.neg_pi_div_two_lt_arctan s
    have hb2 := Real.arctan_lt_pi_div_two s
    fin_cases i <;> dsimp [raw, r0] <;> constructor <;> linarith [Real.pi_pos]
  have hcl : ∀ s : ℝ, |s| ≤ 1 →
      belcastroHullProduct (birdsFootPattern α hα hα2) (raw s) = 1 := fun s _ ↦
    (belcastroHullProduct_birdsFootPattern_eq_one_iff hα hα2 (hIoo s)).mpr
      (Or.inr ⟨rfl, rfl, rfl⟩)
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    (birdsFootPattern α hα hα2) (birdsFootPattern_sectorAngle_lt_pi α hα hα2) hcont h0 one_pos hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun t ht ⟨h02, _, _⟩ ↦ ?_⟩
  simp only [raw, r0, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val] at h02
  exact ht (arctan_eq_zero_imp (by linarith))

/-! ### 4. Symmetric trifold on the all-`60°` degree-6 vertex `G₆₀` -/

/-- Quadratic velocity form `(√3 / 2) * v₁² + 2√3 * v₁ * v₂ + (√3 / 2) * v₂²` governing the
2nd-order rigid folding equation of the symmetric trifold on `g60Pattern`. -/
noncomputable def trifoldQuadForm (v₁ v₂ : ℝ) : ℝ :=
  (Real.sqrt 3 / 2) * v₁ ^ 2 + 2 * Real.sqrt 3 * v₁ * v₂ + (Real.sqrt 3 / 2) * v₂ ^ 2

/-- Definitional unfolding of `trifoldQuadForm`. -/
theorem trifoldQuadForm_def (v₁ v₂ : ℝ) :
    trifoldQuadForm v₁ v₂ =
      (Real.sqrt 3 / 2) * v₁ ^ 2 + 2 * Real.sqrt 3 * v₁ * v₂ + (Real.sqrt 3 / 2) * v₂ ^ 2 :=
  (rfl)

/-- Factorization and root characterization of `trifoldQuadForm`:
`trifoldQuadForm v₁ v₂ = 0` holds if and only if `v₂ = -(2 + √3) * v₁` or `v₂ = -(2 - √3) * v₁`. -/
theorem trifoldQuadForm_eq_zero_iff (v₁ v₂ : ℝ) :
    trifoldQuadForm v₁ v₂ = 0 ↔
      v₂ = -(2 + Real.sqrt 3) * v₁ ∨ v₂ = -(2 - Real.sqrt 3) * v₁ := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hfac : trifoldQuadForm v₁ v₂ =
      (Real.sqrt 3 / 2) * (v₂ + (2 + Real.sqrt 3) * v₁) * (v₂ + (2 - Real.sqrt 3) * v₁) := by
    rw [trifoldQuadForm_def]; linear_combination (Real.sqrt 3 / 2) * v₁ ^ 2 * hs3
  have hs_ne : Real.sqrt 3 / 2 ≠ 0 := by positivity
  rw [hfac, mul_assoc, mul_eq_zero, or_iff_right hs_ne, mul_eq_zero]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h2 ↦ Or.inr (by linarith)),
    fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h2 ↦ Or.inr (by linarith))⟩

private lemma cos_creaseAngle_g60 (i : Fin 6) :
    Real.cos (creaseAngle g60Pattern i) =
      (![1, 1 / 2, -(1 / 2), -1, -(1 / 2), 1 / 2] : Fin 6 → ℝ) i := by
  fin_cases i
  · simp
  · simp [creaseAngle_g60Pattern]
  · change Real.cos (creaseAngle g60Pattern _) = -(1 / 2)
    rw [creaseAngle_g60Pattern, show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  · change Real.cos (creaseAngle g60Pattern _) = -1
    rw [creaseAngle_g60Pattern, show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by
      push_cast; ring, Real.cos_pi]
  · change Real.cos (creaseAngle g60Pattern _) = -(1 / 2)
    rw [creaseAngle_g60Pattern, show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by
      push_cast; ring, Real.cos_add_pi, Real.cos_pi_div_three]
  · change Real.cos (creaseAngle g60Pattern _) = 1 / 2
    rw [creaseAngle_g60Pattern, show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by
      push_cast; ring, Real.cos_two_pi_sub, Real.cos_pi_div_three]

private lemma sin_creaseAngle_g60 (i : Fin 6) :
    Real.sin (creaseAngle g60Pattern i) =
      (![0, Real.sqrt 3 / 2, Real.sqrt 3 / 2, 0, -(Real.sqrt 3 / 2), -(Real.sqrt 3 / 2)] :
        Fin 6 → ℝ) i := by
  fin_cases i
  · simp
  · simp [creaseAngle_g60Pattern]
  · change Real.sin (creaseAngle g60Pattern _) = Real.sqrt 3 / 2
    rw [creaseAngle_g60Pattern, show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by
      push_cast; ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  · change Real.sin (creaseAngle g60Pattern _) = 0
    rw [creaseAngle_g60Pattern, show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by
      push_cast; ring, Real.sin_pi]
  · change Real.sin (creaseAngle g60Pattern _) = -(Real.sqrt 3 / 2)
    rw [creaseAngle_g60Pattern, show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by
      push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_three]
  · change Real.sin (creaseAngle g60Pattern _) = -(Real.sqrt 3 / 2)
    rw [creaseAngle_g60Pattern, show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by
      push_cast; ring, Real.sin_two_pi_sub, Real.sin_pi_div_three]

/-- Explicit 2nd-order velocity matrix on `g60Pattern` for trifold-symmetric velocities
`v = ![v₁, v₂, v₁, v₂, v₁, v₂]`. -/
theorem secondOrderVelMatrix_g60_trifold (v₁ v₂ : ℝ) :
    secondOrderVelMatrix (creaseAngle g60Pattern) ![v₁, v₂, v₁, v₂, v₁, v₂] =
      Matrix.of ![![0, -trifoldQuadForm v₁ v₂, 0],
                  ![trifoldQuadForm v₁ v₂, 0, 0],
                  ![0, 0, 0]] := by
  ext a b
  rw [secondOrderVelMatrix_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, infinitesimalGen_mul_apply]
  fin_cases a <;> fin_cases b <;>
    simp [-creaseAngle_g60Pattern, Fin.sum_univ_six, min_def, max_def, cos_creaseAngle_g60,
      sin_creaseAngle_g60, trifoldQuadForm_def] <;>
    ring

/-- The 2nd-order trifold velocity matrix on `g60Pattern` vanishes if and only if
`v₂ = -(2 + √3) * v₁` or `v₂ = -(2 - √3) * v₁`. -/
theorem secondOrderVelMatrix_g60_trifold_eq_zero_iff (v₁ v₂ : ℝ) :
    secondOrderVelMatrix (creaseAngle g60Pattern) ![v₁, v₂, v₁, v₂, v₁, v₂] = 0 ↔
      v₂ = -(2 + Real.sqrt 3) * v₁ ∨ v₂ = -(2 - Real.sqrt 3) * v₁ := by
  rw [secondOrderVelMatrix_g60_trifold, ← trifoldQuadForm_eq_zero_iff]
  exact ⟨fun h ↦ by simpa using congrFun (congrFun h 1) 0,
    fun h ↦ by ext a b; fin_cases a <;> fin_cases b <;> simp [h]⟩

private noncomputable def trifoldStep (ρ₁ ρ₂ : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  rotX ρ₁ * rotZ (Real.pi / 3) * rotX ρ₂ * rotZ (Real.pi / 3)

private lemma belcastroHullProduct_g60_trifold_eq_pow_three (ρ₁ ρ₂ : ℝ) :
    belcastroHullProduct g60Pattern ![ρ₁, ρ₂, ρ₁, ρ₂, ρ₁, ρ₂] = trifoldStep ρ₁ ρ₂ ^ 3 := by
  simp [belcastroHullProduct_def, trifoldStep, List.ofFn_succ, pow_three, mul_assoc]

private lemma trifoldStep_ne_one {ρ₁ ρ₂ : ℝ} (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi) :
    trifoldStep ρ₁ ρ₂ ≠ 1 := by
  intro h1
  have h00 : (trifoldStep ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) 0 0 = 1 := by rw [h1]; rfl
  simp only [trifoldStep, Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three, Fin.isValue,
    coe_rotX_apply, coe_rotZ_apply, Real.cos_pi_div_three, Real.sin_pi_div_three] at h00
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  have hcos_eq : Real.cos ρ₂ = -1 := by
    have hcalc : 1 / 2 * (1 / 2) - Real.sqrt 3 / 2 * Real.cos ρ₂ * (Real.sqrt 3 / 2) =
        1 / 4 - 3 / 4 * Real.cos ρ₂ := by linear_combination -1 / 4 * Real.cos ρ₂ * hs3
    linarith
  have hc_half : 0 < Real.cos (ρ₂ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₂.1], by linarith [hρ₂.2]⟩
  have hc_gt : -1 < Real.cos ρ₂ := by
    conv_rhs => rw [show ρ₂ = 2 * (ρ₂ / 2) by ring, Real.cos_two_mul]
    linarith [sq_pos_of_pos hc_half]
  linarith

private noncomputable def trifoldW (ρ₁ ρ₂ : ℝ) : ℝ :=
  Real.cos (ρ₁ / 2) * Real.cos (ρ₂ / 2) - 2 * Real.sin (ρ₁ / 2) * Real.sin (ρ₂ / 2)

private lemma trace_trifoldStep_eq (ρ₁ ρ₂ : ℝ) :
    Matrix.trace (trifoldStep ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) =
      (trifoldW ρ₁ ρ₂ + 1) * (trifoldW ρ₁ ρ₂ - 1) := by
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by positivity)
  have htr : Matrix.trace (trifoldStep ρ₁ ρ₂ : Matrix (Fin 3) (Fin 3) ℝ) =
      1 / 4 - 3 / 4 * (Real.cos ρ₁ + Real.cos ρ₂) + 5 / 4 * Real.cos ρ₁ * Real.cos ρ₂ -
        Real.sin ρ₁ * Real.sin ρ₂ := by
    simp only [trifoldStep, Matrix.trace, Matrix.diag_apply, Submonoid.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.isValue, coe_rotX_apply, coe_rotZ_apply, Real.cos_pi_div_three,
      Real.sin_pi_div_three]
    linear_combination -(1 / 4 * Real.cos ρ₁ + 1 / 4 * Real.cos ρ₂) * hs3
  rw [htr]
  have hc1 : Real.cos ρ₁ = 2 * Real.cos (ρ₁ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul (ρ₁ / 2)
  have hs1 : Real.sin ρ₁ = 2 * Real.sin (ρ₁ / 2) * Real.cos (ρ₁ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (ρ₁ / 2)
  have hc2 : Real.cos ρ₂ = 2 * Real.cos (ρ₂ / 2) ^ 2 - 1 := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.cos_two_mul (ρ₂ / 2)
  have hs2 : Real.sin ρ₂ = 2 * Real.sin (ρ₂ / 2) * Real.cos (ρ₂ / 2) := by
    simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using Real.sin_two_mul (ρ₂ / 2)
  rw [hc1, hs1, hc2, hs2]
  calc 1 / 4 - 3 / 4 * (2 * Real.cos (ρ₁ / 2) ^ 2 - 1 + (2 * Real.cos (ρ₂ / 2) ^ 2 - 1)) +
          5 / 4 * (2 * Real.cos (ρ₁ / 2) ^ 2 - 1) * (2 * Real.cos (ρ₂ / 2) ^ 2 - 1) -
          2 * Real.sin (ρ₁ / 2) * Real.cos (ρ₁ / 2) *
            (2 * Real.sin (ρ₂ / 2) * Real.cos (ρ₂ / 2))
      = Real.cos (ρ₁ / 2) ^ 2 * Real.cos (ρ₂ / 2) ^ 2 -
          4 * Real.cos (ρ₁ / 2) * Real.sin (ρ₁ / 2) * Real.cos (ρ₂ / 2) * Real.sin (ρ₂ / 2) +
          4 * (1 - Real.cos (ρ₁ / 2) ^ 2) * (1 - Real.cos (ρ₂ / 2) ^ 2) - 1 := by ring
    _ = (trifoldW ρ₁ ρ₂ + 1) * (trifoldW ρ₁ ρ₂ - 1) := by
          rw [← Real.sin_sq, ← Real.sin_sq]; dsimp [trifoldW]; ring

private lemma trifoldW_eq_one_iff_mode {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Ioo (-Real.pi) Real.pi) (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi) :
    trifoldW ρ₁ ρ₂ = 1 ↔
      Real.tan (ρ₁ / 4) = -(2 + Real.sqrt 3) * Real.tan (ρ₂ / 4) ∨
        Real.tan (ρ₂ / 4) = -(2 + Real.sqrt 3) * Real.tan (ρ₁ / 4) := by
  have hc1 : Real.cos ((ρ₁ / 2) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₁.1, Real.pi_pos],
      by linarith [hρ₁.2, Real.pi_pos]⟩).ne'
  have hc2 : Real.cos ((ρ₂ / 2) / 2) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hρ₂.1, Real.pi_pos],
      by linarith [hρ₂.2, Real.pi_pos]⟩).ne'
  let u₁ := Real.tan (ρ₁ / 4)
  let u₂ := Real.tan (ρ₂ / 4)
  have hcos1 : Real.cos (ρ₁ / 2) = (1 - u₁ ^ 2) / (1 + u₁ ^ 2) := by
    simpa [u₁, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using cos_eq_weierstrass hc1
  have hsin1 : Real.sin (ρ₁ / 2) = 2 * u₁ / (1 + u₁ ^ 2) := by
    simpa [u₁, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using sin_eq_weierstrass hc1
  have hcos2 : Real.cos (ρ₂ / 2) = (1 - u₂ ^ 2) / (1 + u₂ ^ 2) := by
    simpa [u₂, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using cos_eq_weierstrass hc2
  have hsin2 : Real.sin (ρ₂ / 2) = 2 * u₂ / (1 + u₂ ^ 2) := by
    simpa [u₂, div_div, show (2 : ℝ) * 2 = 4 by norm_num] using sin_eq_weierstrass hc2
  have hd1 : 1 + u₁ ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + u₂ ^ 2 ≠ 0 := by positivity
  have hw_sub : trifoldW ρ₁ ρ₂ - 1 =
      -(2 : ℝ) * (u₁ ^ 2 + 4 * u₁ * u₂ + u₂ ^ 2) / ((1 + u₁ ^ 2) * (1 + u₂ ^ 2)) := by
    dsimp [trifoldW]; rw [hcos1, hsin1, hcos2, hsin2]; field_simp [hd1, hd2]; ring
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  have hfac : (2 + Real.sqrt 3) * (u₁ ^ 2 + 4 * u₁ * u₂ + u₂ ^ 2) =
      (u₁ + (2 + Real.sqrt 3) * u₂) * (u₂ + (2 + Real.sqrt 3) * u₁) := by
    linear_combination -u₁ * u₂ * hs3
  have hc_ne : (2 + Real.sqrt 3) ≠ 0 := by positivity
  have hden_ne : (1 + u₁ ^ 2) * (1 + u₂ ^ 2) ≠ 0 := mul_ne_zero hd1 hd2
  calc trifoldW ρ₁ ρ₂ = 1 ↔ trifoldW ρ₁ ρ₂ - 1 = 0 := sub_eq_zero.symm
    _ ↔ u₁ ^ 2 + 4 * u₁ * u₂ + u₂ ^ 2 = 0 := by
        rw [hw_sub, div_eq_zero_iff, or_iff_left hden_ne, mul_eq_zero]; simp
    _ ↔ (2 + Real.sqrt 3) * (u₁ ^ 2 + 4 * u₁ * u₂ + u₂ ^ 2) = 0 :=
        (mul_eq_zero_iff_left hc_ne).symm
    _ ↔ (u₁ + (2 + Real.sqrt 3) * u₂) * (u₂ + (2 + Real.sqrt 3) * u₁) = 0 := by rw [hfac]
    _ ↔ u₁ = -(2 + Real.sqrt 3) * u₂ ∨ u₂ = -(2 + Real.sqrt 3) * u₁ := by
        rw [mul_eq_zero]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h2 ↦ Or.inr (by linarith)),
          fun h ↦ h.elim (fun h1 ↦ Or.inl (by linarith)) (fun h2 ↦ Or.inr (by linarith))⟩

/-- **Modified Weierstrass global closure for the degree-6 trifold**:
for `ρ₁, ρ₂ ∈ (-π, π)` satisfying either Mode 1 (`tan(ρ₁ / 4) = -(2 + √3) * tan(ρ₂ / 4)`) or
Mode 2 (`tan(ρ₂ / 4) = -(2 + √3) * tan(ρ₁ / 4)`), the symmetric folding angle vector
`![ρ₁, ρ₂, ρ₁, ρ₂, ρ₁, ρ₂]` satisfies `belcastroHullProduct g60Pattern ... = 1`. -/
theorem belcastroHullProduct_g60_trifold_eq_one_of_mode {ρ₁ ρ₂ : ℝ}
    (hρ₁ : ρ₁ ∈ Set.Ioo (-Real.pi) Real.pi) (hρ₂ : ρ₂ ∈ Set.Ioo (-Real.pi) Real.pi)
    (hmode : Real.tan (ρ₁ / 4) = -(2 + Real.sqrt 3) * Real.tan (ρ₂ / 4) ∨
      Real.tan (ρ₂ / 4) = -(2 + Real.sqrt 3) * Real.tan (ρ₁ / 4)) :
    belcastroHullProduct g60Pattern ![ρ₁, ρ₂, ρ₁, ρ₂, ρ₁, ρ₂] = 1 := by
  rw [belcastroHullProduct_g60_trifold_eq_pow_three, so3_pow_three_eq_one_iff]
  exact Or.inr (by
    rw [trace_trifoldStep_eq, (trifoldW_eq_one_iff_mode hρ₁ hρ₂).mpr hmode, sub_self, mul_zero])

/-- **Necessity of the trifold quarter-angle equations along continuous rigid foldings**:
along any continuous rigid folding `γ` of `g60Pattern` passing through the unfolded state with
trifold symmetry `γ t = ![γ t 0, γ t 1, γ t 0, γ t 1, γ t 0, γ t 1]`, every parameter `t`
satisfies `tan(γ t 0 / 4) = -(2 + √3) * tan(γ t 1 / 4)` or
`tan(γ t 1 / 4) = -(2 + √3) * tan(γ t 0 / 4)`. -/
theorem trifold_mode_of_isRigidFolding {a b : ℝ} {γ : Set.Icc a b → Fin 6 → ℝ}
    (hγ : IsRigidFolding g60Pattern a b γ)
    (h0 : ∃ t₀ : Set.Icc a b, γ t₀ = 0)
    (hsym : ∀ t : Set.Icc a b, γ t = ![γ t 0, γ t 1, γ t 0, γ t 1, γ t 0, γ t 1])
    (t : Set.Icc a b) :
    Real.tan (γ t 0 / 4) = -(2 + Real.sqrt 3) * Real.tan (γ t 1 / 4) ∨
      Real.tan (γ t 1 / 4) = -(2 + Real.sqrt 3) * Real.tan (γ t 0 / 4) := by
  obtain ⟨hab, hcont, hcfg⟩ := (isRigidFolding_iff_forall_inConfigSpace g60Pattern a b γ).mp hγ
  obtain ⟨t₀, ht₀⟩ := h0
  have hIoo : ∀ s : Set.Icc a b, ∀ i : Fin 6, γ s i ∈ Set.Ioo (-Real.pi) Real.pi :=
    fun s ↦ (hcfg s).mem_Ioo_pi (by decide)
  have hw_sq : ∀ s : Set.Icc a b,
      (trifoldW (γ s 0) (γ s 1) + 1) * (trifoldW (γ s 0) (γ s 1) - 1) = 0 := fun s ↦ by
    have hcl := (hcfg s).belcastroHullProduct_eq_one
    rw [hsym s, belcastroHullProduct_g60_trifold_eq_pow_three] at hcl
    exact (eq_one_or_trace_eq_zero_of_pow_three_eq_one hcl).elim
      (fun h1 ↦ absurd h1 (trifoldStep_ne_one (hIoo s 1)))
      (fun htr ↦ by rwa [trace_trifoldStep_eq] at htr)
  let clamp : ℝ → Set.Icc a b :=
    fun x ↦ ⟨max a (min b x), le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hclamp_cont : Continuous clamp :=
    Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
  have hclamp_eq : ∀ s : Set.Icc a b, clamp s.1 = s := fun s ↦ by
    ext; dsimp [clamp]; rw [min_eq_right s.2.2, max_eq_right s.2.1]
  let W : ℝ → ℝ := fun x ↦ trifoldW (γ (clamp x) 0) (γ (clamp x) 1)
  have hW_cont : Continuous W := by
    have hg0 : Continuous (fun x : ℝ ↦ γ (clamp x) 0) :=
      (continuous_apply 0).comp (hcont.comp hclamp_cont)
    have hg1 : Continuous (fun x : ℝ ↦ γ (clamp x) 1) :=
      (continuous_apply 1).comp (hcont.comp hclamp_cont)
    exact ((Real.continuous_cos.comp (hg0.div_const 2)).mul
      (Real.continuous_cos.comp (hg1.div_const 2))).sub
      (((continuous_const.mul (Real.continuous_sin.comp (hg0.div_const 2)))).mul
        (Real.continuous_sin.comp (hg1.div_const 2)))
  have hW_t₀ : W t₀.1 = 1 := by dsimp [W]; rw [hclamp_eq t₀, ht₀]; simp [trifoldW]
  have hw_eq_one : trifoldW (γ t 0) (γ t 1) = 1 := by
    rcases mul_eq_zero.mp (hw_sq t) with hneg | hpos
    · exfalso
      have hW_t : W t.1 = -1 := by dsimp [W]; rw [hclamp_eq t]; linarith
      have hivt := isPreconnected_Icc.intermediate_value t.2 t₀.2 hW_cont.continuousOn
      rw [hW_t, hW_t₀] at hivt
      obtain ⟨c, _, hc_zero⟩ := hivt ⟨by norm_num, (by norm_num : (0 : ℝ) ≤ 1)⟩
      have hsq_c : (W c + 1) * (W c - 1) = 0 := hw_sq (clamp c)
      rw [hc_zero] at hsq_c; norm_num at hsq_c
    · linarith
  exact (trifoldW_eq_one_iff_mode (hIoo t 0) (hIoo t 1)).mp hw_eq_one

private lemma four_mul_arctan_mem_Ioo_pi {x : ℝ} (hx : |x| < 1) :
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

private lemma two_add_sqrt_three_mul_abs_lt_one {s : ℝ} (hs : |s| ≤ 1 / 8) :
    |-(2 + Real.sqrt 3) * s| < 1 := by
  have hsq3 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hpos : 0 < 2 + Real.sqrt 3 := by positivity
  rw [abs_mul, abs_neg, abs_of_pos hpos]
  calc (2 + Real.sqrt 3) * |s| ≤ (2 + Real.sqrt 3) * (1 / 8) :=
        mul_le_mul_of_nonneg_left hs hpos.le
    _ < (2 + 2) * (1 / 8) := by linarith
    _ < 1 := by norm_num

/-- Existence of a non-stationary genuine `IsRigidFolding` through the unfolded state realizing
trifold Mode 1 (`tan(ρ₁ / 4) = -(2 + √3) * tan(ρ₂ / 4)`) on `g60Pattern`. -/
theorem exists_trifold_mode1_rigidFolding :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 6 → ℝ,
      IsRigidFolding g60Pattern (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε,
        γ t = ![γ t 0, γ t 1, γ t 0, γ t 1, γ t 0, γ t 1] ∧
          Real.tan (γ t 0 / 4) = -(2 + Real.sqrt 3) * Real.tan (γ t 1 / 4)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t ≠ 0) := by
  let r0 : ℝ → ℝ := fun s ↦ 4 * Real.arctan (-(2 + Real.sqrt 3) * s)
  let r1 : ℝ → ℝ := fun s ↦ 4 * Real.arctan s
  let raw : ℝ → Fin 6 → ℝ := fun s ↦ ![r0 s, r1 s, r0 s, r1 s, r0 s, r1 s]
  have hr0 : Continuous r0 :=
    continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  have hr1 : Continuous r1 := continuous_const.mul Real.continuous_arctan
  have hcont : Continuous raw :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp [raw] <;> first | exact hr0 | exact hr1
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw, r0, r1]
  have htan : ∀ s : ℝ, Real.tan (r0 s / 4) = -(2 + Real.sqrt 3) * Real.tan (r1 s / 4) :=
    fun s ↦ by simp [r0, r1, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.tan_arctan]
  have hcl : ∀ s : ℝ, |s| ≤ 1 / 8 → belcastroHullProduct g60Pattern (raw s) = 1 := fun s hs ↦
    belcastroHullProduct_g60_trifold_eq_one_of_mode
      (four_mul_arctan_mem_Ioo_pi (two_add_sqrt_three_mul_abs_lt_one hs))
      (four_mul_arctan_mem_Ioo_pi (lt_of_le_of_lt hs (by norm_num))) (Or.inl (htan s))
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    g60Pattern g60Pattern_sectorAngle_lt_pi hcont h0 (by positivity : (0 : ℝ) < 1 / 8) hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ ⟨rfl, htan t.1⟩, fun t ht hγ0 ↦ ?_⟩
  have h1 : raw t.1 1 = 0 := congrFun hγ0 1
  dsimp [raw, r1] at h1; exact ht (arctan_eq_zero_imp (by linarith))

/-- Existence of a non-stationary genuine `IsRigidFolding` through the unfolded state realizing
trifold Mode 2 (`tan(ρ₂ / 4) = -(2 + √3) * tan(ρ₁ / 4)`) on `g60Pattern`. -/
theorem exists_trifold_mode2_rigidFolding :
    ∃ ε : ℝ, ∃ hε : 0 < ε, ∃ γ : Set.Icc (-ε) ε → Fin 6 → ℝ,
      IsRigidFolding g60Pattern (-ε) ε γ ∧
      γ ⟨0, by linarith, by linarith⟩ = 0 ∧
      (∀ t : Set.Icc (-ε) ε,
        γ t = ![γ t 0, γ t 1, γ t 0, γ t 1, γ t 0, γ t 1] ∧
          Real.tan (γ t 1 / 4) = -(2 + Real.sqrt 3) * Real.tan (γ t 0 / 4)) ∧
      (∀ t : Set.Icc (-ε) ε, t.1 ≠ 0 → γ t ≠ 0) := by
  let r0 : ℝ → ℝ := fun s ↦ 4 * Real.arctan s
  let r1 : ℝ → ℝ := fun s ↦ 4 * Real.arctan (-(2 + Real.sqrt 3) * s)
  let raw : ℝ → Fin 6 → ℝ := fun s ↦ ![r0 s, r1 s, r0 s, r1 s, r0 s, r1 s]
  have hr0 : Continuous r0 := continuous_const.mul Real.continuous_arctan
  have hr1 : Continuous r1 :=
    continuous_const.mul (Real.continuous_arctan.comp (continuous_const.mul continuous_id))
  have hcont : Continuous raw :=
    continuous_pi fun i ↦ by fin_cases i <;> dsimp [raw] <;> first | exact hr0 | exact hr1
  have h0 : raw 0 = 0 := by ext i; fin_cases i <;> simp [raw, r0, r1]
  have htan : ∀ s : ℝ, Real.tan (r1 s / 4) = -(2 + Real.sqrt 3) * Real.tan (r0 s / 4) :=
    fun s ↦ by simp [r0, r1, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0), Real.tan_arctan]
  have hcl : ∀ s : ℝ, |s| ≤ 1 / 8 → belcastroHullProduct g60Pattern (raw s) = 1 := fun s hs ↦
    belcastroHullProduct_g60_trifold_eq_one_of_mode
      (four_mul_arctan_mem_Ioo_pi (lt_of_le_of_lt hs (by norm_num)))
      (four_mul_arctan_mem_Ioo_pi (two_add_sqrt_three_mul_abs_lt_one hs)) (Or.inr (htan s))
  obtain ⟨ε, hε, _, hrf⟩ := exists_isRigidFolding_of_continuous_closure
    g60Pattern g60Pattern_sectorAngle_lt_pi hcont h0 (by positivity : (0 : ℝ) < 1 / 8) hcl
  refine ⟨ε, hε, fun t ↦ raw t.1, hrf, h0, fun t ↦ ⟨rfl, htan t.1⟩, fun t ht hγ0 ↦ ?_⟩
  have h0' : raw t.1 0 = 0 := congrFun hγ0 0
  dsimp [raw, r0] at h0'; exact ht (arctan_eq_zero_imp (by linarith))

end Papers.arxiv_2108_12483
