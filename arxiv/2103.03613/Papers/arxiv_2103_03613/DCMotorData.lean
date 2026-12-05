module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis, Fulvio Forni,
   "Polyhedral Lyapunov Functions with Fixed Complexity", arXiv:2103.03613 (v1),
   https://arxiv.org/abs/2103.03613. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# DC Motor Benchmarks: Rational Certificates and Parameter Polytopes

This module provides the exact system definitions, polytopic corner enclosures, vertex matrices,
full-row-rank surjectivity witnesses, origin-interior witnesses, and exact rational Metzler
contraction certificates for the DC motor speed and DC motor position examples in Section 7 of
Kousoulidis and Forni, *Polyhedral Lyapunov Functions with Fixed Complexity* (`arXiv:2103.03613v1`).

For the DC motor speed benchmark, the 6-vertex centrally symmetric polyhedron `V_speed` certifies a
common contraction rate `η = 7 / 100` (`0.07`) across all 8 parameter corners for `γ_s = 10`. For
the DC motor position benchmark with output feedback `K = [-19.7, -18.7]`, the 9-vertex polyhedron
`V_pos` certifies a common contraction rate `η = 1 / 250` (`0.004`) across all 4 parameter corners
for `γ_p = 4`, and certifies rate `η = 11 / 1000` (`0.011`) at the nominal parameters
`(J₀, K₀) = (1 / 100, 1 / 100)`. We also record an exact dual facet witness proving that for this
specific 9-vertex matrix `V_pos`, the supremal feasible nominal contraction rate is
`3741116691 / 339568236250` (`< 3 / 100`).

## Main declarations

- **DC Motor Speed**: `dcMotorSpeedMatrix`, `dcMotorSpeedCornerQ`, `dcMotorSpeedCorner`,
  `dcMotorSpeedMatrix_mem_convexHull_corners`, `V_speed`, `surjective_mulVec_V_speedQ`,
  `surjective_mulVec_V_speed`, `p_plus_speed`, `p_plus_speed_apply`, `p_plus_speed_pos`,
  `p_plus_speed_sum`, `V_speed_mulVec_p_plus_speed`, `M_speed`, `M_speed_isMetzlerQ`,
  `M_speed_isMetzler`, `M_speed_colSumQ`, `M_speed_colSum`, `dcMotorSpeedCornerQ_mul_V_speed`,
  `dcMotorSpeedCorner_mul_V_speed`.
- **DC Motor Position**: `dcMotorPosA`, `dcMotorPosB`, `dcMotorPosC`, `dcMotorPosK`,
  `dcMotorPosClosedLoop`, `dcMotorPosCornerQ`, `dcMotorPosCorner`,
  `dcMotorPosClosedLoop_mem_convexHull_corners`, `dcMotorPosNominalQ`, `dcMotorPosNominal`,
  `dcMotorPosNominal_eq`, `dcMotorPosNominal_mem_convexHull_corners`, `V_pos`,
  `surjective_mulVec_V_posQ`, `surjective_mulVec_V_pos`, `p_plus_pos`, `p_plus_pos_pos`,
  `p_plus_pos_sum`, `p_plus_pos_real_pos`, `p_plus_pos_real_sum`, `V_pos_mulVec_p_plus_pos`,
  `V_pos_real_mulVec_p_plus_pos`, `M_pos`, `M_pos_isMetzlerQ`, `M_pos_isMetzler`, `M_pos_colSumQ`,
  `M_pos_colSum`, `dcMotorPosCornerQ_mul_V_pos`, `dcMotorPosCorner_mul_V_pos`, `M_pos_nom`,
  `M_pos_nom_isMetzlerQ`, `M_pos_nom_isMetzler`, `M_pos_nom_colSumQ`, `M_pos_nom_colSum`,
  `dcMotorPosNominalQ_mul_V_pos`, `dcMotorPosNominal_mul_V_pos`, `V_pos_nominal_rate_le`,
  `not_contracting_V_pos_nominal_three_hundredths`.

## Source correspondence

- `paper.tex` (`arXiv:2103.03613v1`), Section ``:
  - ``, ``: `dcMotorSpeedMatrix`,
    `dcMotorSpeedCorner`, `dcMotorSpeedMatrix_mem_convexHull_corners`, `V_speed`, `M_speed`.
  - ``, ``,
    ``, ``: `dcMotorPosA`, `dcMotorPosB`,
    `dcMotorPosC`, `dcMotorPosK`, `dcMotorPosClosedLoop`, `dcMotorPosCorner`,
    `dcMotorPosClosedLoop_mem_convexHull_corners`, `V_pos`, `M_pos`, `M_pos_nom`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2103_03613

/-! ### 1. Finite integer certificate infrastructure -/

private def finSum : {n : ℕ} → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + finSum (fun i ↦ f i.succ)

private lemma finSum_eq_sum : {n : ℕ} → (f : Fin n → ℤ) → finSum f = ∑ i : Fin n, f i
  | 0, _ => by simp [finSum]
  | _ + 1, f => by simp [finSum, Fin.sum_univ_succ, finSum_eq_sum]

private def finAll : {n : ℕ} → (Fin n → Bool) → Bool
  | 0, _ => true
  | _ + 1, p => p 0 && finAll (fun i ↦ p i.succ)

private lemma finAll_eq_true {n : ℕ} {p : Fin n → Bool} (h : finAll p = true) :
    ∀ i : Fin n, p i = true := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ n ih =>
      intro i
      simp only [finAll, Bool.and_eq_true] at h
      exact Fin.cases h.1 (fun j ↦ ih h.2 j) i

private def vec2 {α : Type*} (a0 a1 : α) : Fin 2 → α
  | 0 => a0 | 1 => a1

private def vec3 {α : Type*} (a0 a1 a2 : α) : Fin 3 → α
  | 0 => a0 | 1 => a1 | 2 => a2

private def vec6 {α : Type*} (a0 a1 a2 a3 a4 a5 : α) : Fin 6 → α
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5

private def vec9 {α : Type*} (a0 a1 a2 a3 a4 a5 a6 a7 a8 : α) : Fin 9 → α
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
  | 5 => a5 | 6 => a6 | 7 => a7 | 8 => a8

private def mat2 {α : Type*} (r0 r1 : Fin 2 → α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i ↦ match i with
    | 0 => r0
    | 1 => r1

private def mat3 {α : Type*} (r0 r1 r2 : Fin 3 → α) : Matrix (Fin 3) (Fin 3) α :=
  Matrix.of fun i ↦ match i with
    | 0 => r0
    | 1 => r1
    | 2 => r2

private def colMat9 {α : Type*}
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Fin 9 → α) : Matrix (Fin 9) (Fin 9) α :=
  Matrix.of fun i j ↦
    (match j with
      | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4
      | 5 => c5 | 6 => c6 | 7 => c7 | 8 => c8) i

private def ratMatOfInt {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℤ) (d : ℕ) :
    Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j ↦ (N i j : ℚ) / (d : ℚ)

private def ratMatOfIntCol {m n : ℕ} (N : Matrix (Fin m) (Fin n) ℤ) (d : Fin n → ℕ) :
    Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j ↦ (N i j : ℚ) / (d j : ℚ)

private def checkIntContracting {n m : ℕ}
    (N_A : Matrix (Fin n) (Fin n) ℤ) (d_A : ℕ)
    (N_V : Matrix (Fin n) (Fin m) ℤ)
    (N_M : Matrix (Fin m) (Fin m) ℤ) (d_M : Fin m → ℕ)
    (η_num : ℤ) (η_den : ℕ) : Bool :=
  decide (0 < d_A) && decide (0 < η_den) &&
    (finAll fun j ↦ decide (0 < d_M j)) &&
    (finAll fun i ↦ finAll fun j ↦ (i.val == j.val) || decide (0 ≤ N_M i j)) &&
    (finAll fun j ↦
      decide ((η_den : ℤ) * finSum (fun i ↦ N_M i j) = -η_num * (d_M j : ℤ))) &&
    (finAll fun r ↦ finAll fun j ↦
      decide ((d_M j : ℤ) * finSum (fun k ↦ N_A r k * N_V k j) =
        (d_A : ℤ) * finSum (fun i ↦ N_V r i * N_M i j)))

private lemma checkIntContracting_isMetzlerQ {n m : ℕ}
    {N_A : Matrix (Fin n) (Fin n) ℤ} {d_A : ℕ}
    {N_V : Matrix (Fin n) (Fin m) ℤ}
    {N_M : Matrix (Fin m) (Fin m) ℤ} {d_M : Fin m → ℕ}
    {η_num : ℤ} {η_den : ℕ}
    (h : checkIntContracting N_A d_A N_V N_M d_M η_num η_den = true) :
    (ratMatOfIntCol N_M d_M).IsMetzler := by
  simp only [checkIntContracting, Bool.and_eq_true] at h
  have hmetz := finAll_eq_true h.1.1.2
  rw [Matrix.isMetzler_iff]
  intro i j hij
  have hij_val : (i.val == j.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
  have hentry := finAll_eq_true (hmetz i) j
  simp only [hij_val, Bool.false_or, decide_eq_true_eq] at hentry
  rw [ratMatOfIntCol, Matrix.of_apply]
  have hentryQ : (0 : ℚ) ≤ (N_M i j : ℚ) := by exact_mod_cast hentry
  exact div_nonneg hentryQ (Nat.cast_nonneg _)

private lemma checkIntContracting_isMetzler {n m : ℕ}
    {N_A : Matrix (Fin n) (Fin n) ℤ} {d_A : ℕ}
    {N_V : Matrix (Fin n) (Fin m) ℤ}
    {N_M : Matrix (Fin m) (Fin m) ℤ} {d_M : Fin m → ℕ}
    {η_num : ℤ} {η_den : ℕ}
    (h : checkIntContracting N_A d_A N_V N_M d_M η_num η_den = true) :
    ((ratMatOfIntCol N_M d_M).map ((↑) : ℚ → ℝ)).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro i j hij
  rw [Matrix.map_apply]
  exact Rat.cast_nonneg.mpr (checkIntContracting_isMetzlerQ h i j hij)

private lemma checkIntContracting_colSumQ {n m : ℕ}
    {N_A : Matrix (Fin n) (Fin n) ℤ} {d_A : ℕ}
    {N_V : Matrix (Fin n) (Fin m) ℤ}
    {N_M : Matrix (Fin m) (Fin m) ℤ} {d_M : Fin m → ℕ}
    {η_num : ℤ} {η_den : ℕ}
    (h : checkIntContracting N_A d_A N_V N_M d_M η_num η_den = true) (j : Fin m) :
    ∑ i : Fin m, ratMatOfIntCol N_M d_M i j = -((η_num : ℚ) / (η_den : ℚ)) := by
  simp only [checkIntContracting, Bool.and_eq_true, decide_eq_true_eq] at h
  have hη : 0 < η_den := h.1.1.1.1.2
  have hdM : 0 < d_M j := of_decide_eq_true (finAll_eq_true h.1.1.1.2 j)
  have hsum := of_decide_eq_true (finAll_eq_true h.1.2 j)
  rw [finSum_eq_sum] at hsum
  have hsumQ : (η_den : ℚ) * ∑ i : Fin m, (N_M i j : ℚ) = -(η_num : ℚ) * (d_M j : ℚ) := by
    exact_mod_cast hsum
  have hηne : (η_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hη.ne'
  have hdMne : (d_M j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdM.ne'
  calc
    ∑ i : Fin m, ratMatOfIntCol N_M d_M i j
        = ∑ i : Fin m, (N_M i j : ℚ) / (d_M j : ℚ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [ratMatOfIntCol]
    _ = (∑ i : Fin m, (N_M i j : ℚ)) / (d_M j : ℚ) := (Finset.sum_div _ _ _).symm
    _ = -((η_num : ℚ) / (η_den : ℚ)) := by
          rw [div_eq_iff hdMne]
          field_simp [hηne]
          linarith

private lemma checkIntContracting_colSum {n m : ℕ}
    {N_A : Matrix (Fin n) (Fin n) ℤ} {d_A : ℕ}
    {N_V : Matrix (Fin n) (Fin m) ℤ}
    {N_M : Matrix (Fin m) (Fin m) ℤ} {d_M : Fin m → ℕ}
    {η_num : ℤ} {η_den : ℕ}
    (h : checkIntContracting N_A d_A N_V N_M d_M η_num η_den = true) (j : Fin m) :
    ∑ i : Fin m, ((ratMatOfIntCol N_M d_M).map ((↑) : ℚ → ℝ)) i j =
      -((η_num : ℝ) / (η_den : ℝ)) := by
  have hQ := checkIntContracting_colSumQ h j
  have hR : ((∑ i : Fin m, ratMatOfIntCol N_M d_M i j : ℚ) : ℝ) =
      -((η_num : ℝ) / (η_den : ℝ)) := by
    rw [hQ]
    simp
  simpa [Matrix.map_apply, Rat.cast_sum] using hR

private lemma checkIntContracting_mul_eqQ {n m : ℕ}
    {N_A : Matrix (Fin n) (Fin n) ℤ} {d_A : ℕ}
    {N_V : Matrix (Fin n) (Fin m) ℤ} {d_V : ℕ} (hdV : 0 < d_V)
    {N_M : Matrix (Fin m) (Fin m) ℤ} {d_M : Fin m → ℕ}
    {η_num : ℤ} {η_den : ℕ}
    (h : checkIntContracting N_A d_A N_V N_M d_M η_num η_den = true) :
    ratMatOfInt N_A d_A * ratMatOfInt N_V d_V =
      ratMatOfInt N_V d_V * ratMatOfIntCol N_M d_M := by
  simp only [checkIntContracting, Bool.and_eq_true, decide_eq_true_eq] at h
  have hdA : 0 < d_A := h.1.1.1.1.1
  have hmul := finAll_eq_true h.2
  ext r j
  have hdM : 0 < d_M j := of_decide_eq_true (finAll_eq_true h.1.1.1.2 j)
  have hij := of_decide_eq_true (finAll_eq_true (hmul r) j)
  rw [finSum_eq_sum, finSum_eq_sum] at hij
  have hijQ : (d_M j : ℚ) * ∑ k : Fin n, (N_A r k : ℚ) * (N_V k j : ℚ) =
      (d_A : ℚ) * ∑ i : Fin m, (N_V r i : ℚ) * (N_M i j : ℚ) := by
    exact_mod_cast hij
  have hdAne : (d_A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdA.ne'
  have hdVne : (d_V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdV.ne'
  have hdMne : (d_M j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdM.ne'
  simp only [Matrix.mul_apply, ratMatOfInt, ratMatOfIntCol, Matrix.of_apply]
  calc
    ∑ k : Fin n, ((N_A r k : ℚ) / (d_A : ℚ)) * ((N_V k j : ℚ) / (d_V : ℚ))
        = ∑ k : Fin n, ((N_A r k : ℚ) * (N_V k j : ℚ)) / ((d_A : ℚ) * (d_V : ℚ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = (∑ k : Fin n, (N_A r k : ℚ) * (N_V k j : ℚ)) / ((d_A : ℚ) * (d_V : ℚ)) :=
          (Finset.sum_div _ _ _).symm
    _ = (∑ i : Fin m, (N_V r i : ℚ) * (N_M i j : ℚ)) / ((d_V : ℚ) * (d_M j : ℚ)) := by
          rw [div_eq_div_iff (mul_ne_zero hdAne hdVne) (mul_ne_zero hdVne hdMne)]
          linear_combination (d_V : ℚ) * hijQ
    _ = ∑ i : Fin m, ((N_V r i : ℚ) * (N_M i j : ℚ)) / ((d_V : ℚ) * (d_M j : ℚ)) :=
          Finset.sum_div _ _ _
    _ = ∑ i : Fin m, ((N_V r i : ℚ) / (d_V : ℚ)) * ((N_M i j : ℚ) / (d_M j : ℚ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

private lemma checkIntContracting_mul_eq {n m : ℕ}
    {N_A : Matrix (Fin n) (Fin n) ℤ} {d_A : ℕ}
    {N_V : Matrix (Fin n) (Fin m) ℤ} {d_V : ℕ} (hdV : 0 < d_V)
    {N_M : Matrix (Fin m) (Fin m) ℤ} {d_M : Fin m → ℕ}
    {η_num : ℤ} {η_den : ℕ}
    (h : checkIntContracting N_A d_A N_V N_M d_M η_num η_den = true) :
    (ratMatOfInt N_A d_A).map ((↑) : ℚ → ℝ) * (ratMatOfInt N_V d_V).map ((↑) : ℚ → ℝ) =
      (ratMatOfInt N_V d_V).map ((↑) : ℚ → ℝ) *
        (ratMatOfIntCol N_M d_M).map ((↑) : ℚ → ℝ) := by
  have hQ := congrArg (Matrix.map · ⇑(Rat.castHom ℝ)) (checkIntContracting_mul_eqQ hdV h)
  change ((ratMatOfInt N_A d_A * ratMatOfInt N_V d_V).map ⇑(Rat.castHom ℝ)) =
      ((ratMatOfInt N_V d_V * ratMatOfIntCol N_M d_M).map ⇑(Rat.castHom ℝ)) at hQ
  rw [Matrix.map_mul, Matrix.map_mul] at hQ
  exact hQ

private lemma intRightInv_prod_eq_one {n m : ℕ}
    (N_V : Matrix (Fin n) (Fin m) ℤ) (d_V : ℕ) (hdV : 0 < d_V)
    (N_R : Matrix (Fin m) (Fin n) ℤ) (d_R : ℕ) (hdR : 0 < d_R)
    (h : (finAll fun r ↦ finAll fun c ↦
      decide (finSum (fun k ↦ N_V r k * N_R k c) =
        if r.val == c.val then (d_V : ℤ) * (d_R : ℤ) else 0)) = true) :
    ratMatOfInt N_V d_V * ratMatOfInt N_R d_R = 1 := by
  ext r c
  have hrc := of_decide_eq_true (finAll_eq_true (finAll_eq_true h r) c)
  rw [finSum_eq_sum] at hrc
  have hrcQ : ∑ k : Fin m, (N_V r k : ℚ) * (N_R k c : ℚ) =
      if r = c then (d_V : ℚ) * (d_R : ℚ) else 0 := by
    by_cases heq : r = c
    · subst heq
      have heqv : (r.val == r.val) = true := beq_self_eq_true r.val
      simp only [heqv, ↓reduceIte] at hrc
      simp only [↓reduceIte]
      exact_mod_cast hrc
    · have hnev : (r.val == c.val) = false := beq_false_of_ne (Fin.val_ne_of_ne heq)
      simp only [hnev, Bool.false_eq_true, ↓reduceIte] at hrc
      simp only [heq, ↓reduceIte]
      exact_mod_cast hrc
  have hdVne : (d_V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdV.ne'
  have hdRne : (d_R : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdR.ne'
  simp only [Matrix.mul_apply, ratMatOfInt, Matrix.of_apply, Matrix.one_apply]
  calc
    ∑ k : Fin m, ((N_V r k : ℚ) / (d_V : ℚ)) * ((N_R k c : ℚ) / (d_R : ℚ))
        = (∑ k : Fin m, (N_V r k : ℚ) * (N_R k c : ℚ)) / ((d_V : ℚ) * (d_R : ℚ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = if r = c then 1 else 0 := by
          rw [hrcQ]
          split_ifs <;> simp [div_self (mul_ne_zero hdVne hdRne)]

private lemma surjective_mulVecQ_of_intRightInv {n m : ℕ}
    (N_V : Matrix (Fin n) (Fin m) ℤ) (d_V : ℕ) (hdV : 0 < d_V)
    (N_R : Matrix (Fin m) (Fin n) ℤ) (d_R : ℕ) (hdR : 0 < d_R)
    (h : (finAll fun r ↦ finAll fun c ↦
      decide (finSum (fun k ↦ N_V r k * N_R k c) =
        if r.val == c.val then (d_V : ℤ) * (d_R : ℤ) else 0)) = true) :
    Function.Surjective (ratMatOfInt N_V d_V).mulVec := by
  have hprod := intRightInv_prod_eq_one N_V d_V hdV N_R d_R hdR h
  intro y
  refine ⟨(ratMatOfInt N_R d_R) *ᵥ y, ?_⟩
  rw [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec]

private lemma surjective_mulVec_of_intRightInv {n m : ℕ}
    (N_V : Matrix (Fin n) (Fin m) ℤ) (d_V : ℕ) (hdV : 0 < d_V)
    (N_R : Matrix (Fin m) (Fin n) ℤ) (d_R : ℕ) (hdR : 0 < d_R)
    (h : (finAll fun r ↦ finAll fun c ↦
      decide (finSum (fun k ↦ N_V r k * N_R k c) =
        if r.val == c.val then (d_V : ℤ) * (d_R : ℤ) else 0)) = true) :
    Function.Surjective ((ratMatOfInt N_V d_V).map ((↑) : ℚ → ℝ)).mulVec := by
  have hprodQ := congrArg (Matrix.map · ⇑(Rat.castHom ℝ))
    (intRightInv_prod_eq_one N_V d_V hdV N_R d_R hdR h)
  change ((ratMatOfInt N_V d_V * ratMatOfInt N_R d_R).map ⇑(Rat.castHom ℝ)) =
      ((1 : Matrix (Fin n) (Fin n) ℚ).map ⇑(Rat.castHom ℝ)) at hprodQ
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at hprodQ
  have hprod : ((ratMatOfInt N_V d_V).map ((↑) : ℚ → ℝ)) *
      ((ratMatOfInt N_R d_R).map ((↑) : ℚ → ℝ)) = 1 := hprodQ
  intro y
  refine ⟨((ratMatOfInt N_R d_R).map ((↑) : ℚ → ℝ)) *ᵥ y, ?_⟩
  rw [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec]

private lemma convex_combo_mem {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    {x y : E} {t : ℝ} (hx : x ∈ convexHull ℝ s) (hy : y ∈ convexHull ℝ s)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ convexHull ℝ s :=
  convex_convexHull ℝ s hx hy (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

/-! ### 2. DC Motor Speed (`γ_s = 10`, `m = 6`, `η = 7 / 100`) -/

/-- State matrix of the DC motor speed dynamics with nominal resistance `R₀ = 1` and inductance
`L₀ = 1 / 2`. -/
@[expose] noncomputable def dcMotorSpeedMatrix (J b K : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -b / J
    | 0, 1 => K / J
    | 1, 0 => -2 * K
    | 1, 1 => -2

@[simp]
theorem dcMotorSpeedMatrix_zero_zero (J b K : ℝ) :
    dcMotorSpeedMatrix J b K 0 0 = -b / J := rfl

@[simp]
theorem dcMotorSpeedMatrix_zero_one (J b K : ℝ) :
    dcMotorSpeedMatrix J b K 0 1 = K / J := rfl

@[simp]
theorem dcMotorSpeedMatrix_one_zero (J b K : ℝ) :
    dcMotorSpeedMatrix J b K 1 0 = -2 * K := rfl

@[simp]
theorem dcMotorSpeedMatrix_one_one (J b K : ℝ) :
    dcMotorSpeedMatrix J b K 1 1 = -2 := rfl

private def nASpeedCorner : Fin 8 → Matrix (Fin 2) (Fin 2) ℤ
  | 0 => mat2 (vec2 (-5000) 500) (vec2 (-1) (-1000))
  | 1 => mat2 (vec2 (-5000) 50000) (vec2 (-100) (-1000))
  | 2 => mat2 (vec2 (-500000) 500) (vec2 (-1) (-1000))
  | 3 => mat2 (vec2 (-500000) 50000) (vec2 (-100) (-1000))
  | 4 => mat2 (vec2 (-50) 5) (vec2 (-1) (-1000))
  | 5 => mat2 (vec2 (-50) 500) (vec2 (-100) (-1000))
  | 6 => mat2 (vec2 (-5000) 5) (vec2 (-1) (-1000))
  | 7 => mat2 (vec2 (-5000) 500) (vec2 (-100) (-1000))

/-- Exact rational state matrix at corner `k : Fin 8` of the DC motor speed parameter box
`[1 / 1000, 1 / 10] × [1 / 100, 1] × [1 / 1000, 1 / 10]`. -/
def dcMotorSpeedCornerQ (k : Fin 8) : Matrix (Fin 2) (Fin 2) ℚ :=
  ratMatOfInt (nASpeedCorner k) 500

/-- Real state matrix at corner `k : Fin 8` of the DC motor speed parameter box. -/
noncomputable def dcMotorSpeedCorner (k : Fin 8) : Matrix (Fin 2) (Fin 2) ℝ :=
  (dcMotorSpeedCornerQ k).map ((↑) : ℚ → ℝ)

/-- Explicit parameter evaluation for each of the 8 corners of `dcMotorSpeedCorner`. -/
theorem dcMotorSpeedCorner_eq (k : Fin 8) :
    dcMotorSpeedCorner k =
      dcMotorSpeedMatrix
        (if k.val < 4 then (1 / 1000 : ℝ) else 1 / 10)
        (if (k.val / 2) % 2 = 0 then (1 / 100 : ℝ) else 1)
        (if k.val % 2 = 0 then (1 / 1000 : ℝ) else 1 / 10) := by
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [dcMotorSpeedCorner, dcMotorSpeedCornerQ, nASpeedCorner, ratMatOfInt, mat2, vec2] <;>
    norm_num

private lemma dcMotorSpeedMatrix_combo_K (J b K : ℝ) :
    let t := (K - 1 / 1000) / (1 / 10 - 1 / 1000)
    dcMotorSpeedMatrix J b K =
      (1 - t) • dcMotorSpeedMatrix J b (1 / 1000) +
        t • dcMotorSpeedMatrix J b (1 / 10) := by
  intro t
  have hK : (1 - t) * (1 / 1000) + t * (1 / 10) = K := by
    dsimp only [t]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    dcMotorSpeedMatrix, Matrix.of_apply, div_eq_mul_inv]
  · ring
  · rw [← hK]; ring
  · rw [← hK]; ring
  · ring

private lemma dcMotorSpeedMatrix_combo_b (J b K : ℝ) :
    let t := (b - 1 / 100) / (1 - 1 / 100)
    dcMotorSpeedMatrix J b K =
      (1 - t) • dcMotorSpeedMatrix J (1 / 100) K +
        t • dcMotorSpeedMatrix J 1 K := by
  intro t
  have hb : (1 - t) * (1 / 100) + t * 1 = b := by
    dsimp only [t]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    dcMotorSpeedMatrix, Matrix.of_apply, div_eq_mul_inv]
  · rw [← hb]; ring
  · ring
  · ring
  · ring

private lemma dcMotorSpeedMatrix_combo_J (J b K : ℝ) :
    let t := (J⁻¹ - 10) / (1000 - 10)
    dcMotorSpeedMatrix J b K =
      (1 - t) • dcMotorSpeedMatrix (1 / 10) b K +
        t • dcMotorSpeedMatrix (1 / 1000) b K := by
  intro t
  have hinv : (1 - t) * 10 + t * 1000 = J⁻¹ := by
    dsimp only [t]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    dcMotorSpeedMatrix, Matrix.of_apply, div_eq_mul_inv]
  · rw [← hinv]; norm_num; ring
  · rw [← hinv]; norm_num; ring
  · ring
  · ring

/-- For all `(J, b, K)` in `[1 / 1000, 1 / 10] × [1 / 100, 1] × [1 / 1000, 1 / 10]`, the DC motor
speed state matrix lies in the convex hull of the 8 corner matrices `dcMotorSpeedCorner`. -/
theorem dcMotorSpeedMatrix_mem_convexHull_corners {J b K : ℝ}
    (hJ₁ : (1 / 1000 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 10)
    (hb₁ : (1 / 100 : ℝ) ≤ b) (hb₂ : b ≤ 1)
    (hK₁ : (1 / 1000 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 10) :
    dcMotorSpeedMatrix J b K ∈ convexHull ℝ (Set.range dcMotorSpeedCorner) := by
  have hc : ∀ k : Fin 8, dcMotorSpeedCorner k ∈ convexHull ℝ (Set.range dcMotorSpeedCorner) :=
    fun k ↦ subset_convexHull ℝ _ ⟨k, rfl⟩
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7
  rw [dcMotorSpeedCorner_eq] at h0 h1 h2 h3 h4 h5 h6 h7
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7
  have htK0 : 0 ≤ (K - 1 / 1000) / (1 / 10 - 1 / 1000) :=
    div_nonneg (by linarith) (by norm_num)
  have htK1 : (K - 1 / 1000) / (1 / 10 - 1 / 1000) ≤ 1 :=
    (div_le_one (by norm_num)).mpr (by linarith)
  have h01 : dcMotorSpeedMatrix (1 / 1000) (1 / 100) K ∈
      convexHull ℝ (Set.range dcMotorSpeedCorner) := by
    rw [dcMotorSpeedMatrix_combo_K]
    exact convex_combo_mem h0 h1 htK0 htK1
  have h23 : dcMotorSpeedMatrix (1 / 1000) 1 K ∈
      convexHull ℝ (Set.range dcMotorSpeedCorner) := by
    rw [dcMotorSpeedMatrix_combo_K]
    exact convex_combo_mem h2 h3 htK0 htK1
  have h45 : dcMotorSpeedMatrix (1 / 10) (1 / 100) K ∈
      convexHull ℝ (Set.range dcMotorSpeedCorner) := by
    rw [dcMotorSpeedMatrix_combo_K]
    exact convex_combo_mem h4 h5 htK0 htK1
  have h67 : dcMotorSpeedMatrix (1 / 10) 1 K ∈
      convexHull ℝ (Set.range dcMotorSpeedCorner) := by
    rw [dcMotorSpeedMatrix_combo_K]
    exact convex_combo_mem h6 h7 htK0 htK1
  have htb0 : 0 ≤ (b - 1 / 100) / (1 - 1 / 100) :=
    div_nonneg (by linarith) (by norm_num)
  have htb1 : (b - 1 / 100) / (1 - 1 / 100) ≤ 1 :=
    (div_le_one (by norm_num)).mpr (by linarith)
  have hfast : dcMotorSpeedMatrix (1 / 1000) b K ∈
      convexHull ℝ (Set.range dcMotorSpeedCorner) := by
    rw [dcMotorSpeedMatrix_combo_b]
    exact convex_combo_mem h01 h23 htb0 htb1
  have hslow : dcMotorSpeedMatrix (1 / 10) b K ∈
      convexHull ℝ (Set.range dcMotorSpeedCorner) := by
    rw [dcMotorSpeedMatrix_combo_b]
    exact convex_combo_mem h45 h67 htb0 htb1
  have hJpos : 0 < J := by linarith
  have hinv_lo : 10 ≤ J⁻¹ := by
    have h := inv_anti₀ hJpos hJ₂
    norm_num at h
    exact h
  have hinv_hi : J⁻¹ ≤ 1000 := by
    have h := inv_anti₀ (by norm_num) hJ₁
    norm_num at h
    exact h
  have htJ0 : 0 ≤ (J⁻¹ - 10) / (1000 - 10) :=
    div_nonneg (by linarith) (by norm_num)
  have htJ1 : (J⁻¹ - 10) / (1000 - 10) ≤ 1 :=
    (div_le_one (by norm_num)).mpr (by linarith)
  rw [dcMotorSpeedMatrix_combo_J]
  exact convex_combo_mem hslow hfast htJ0 htJ1

/-- Six-vertex matrix `V_speed : Matrix (Fin 2) (Fin 6) ℚ` for the DC motor speed benchmark. -/
@[expose] def V_speed : Matrix (Fin 2) (Fin 6) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1929 / 200
    | 0, 1 => -(1929 / 200)
    | 0, 2 => 2341 / 250
    | 0, 3 => -(2341 / 250)
    | 0, 4 => 401 / 1000
    | 0, 5 => -(401 / 1000)
    | 1, 0 => -1
    | 1, 1 => 1
    | 1, 2 => 813 / 1000
    | 1, 3 => -(813 / 1000)
    | 1, 4 => 1
    | 1, 5 => -1

private def nVSpeed : Matrix (Fin 2) (Fin 6) ℤ :=
  Matrix.of fun i ↦ match i with
    | 0 => vec6 9645 (-9645) 9364 (-9364) 401 (-401)
    | 1 => vec6 (-1000) 1000 813 (-813) 1000 (-1000)

private lemma V_speed_eq_ratMatOfInt : V_speed = ratMatOfInt nVSpeed 1000 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V_speed, ratMatOfInt, nVSpeed, vec6] <;> norm_num

private def nRSpeed : Matrix (Fin 6) (Fin 2) ℤ :=
  Matrix.of fun i ↦ match i with
    | 0 => vec2 1000 (-401)
    | 1 => vec2 0 0
    | 2 => vec2 0 0
    | 3 => vec2 0 0
    | 4 => vec2 1000 9645
    | 5 => vec2 0 0

/-- The rational vertex map `V_speed.mulVec : (Fin 6 → ℚ) → (Fin 2 → ℚ)` is surjective. -/
theorem surjective_mulVec_V_speedQ : Function.Surjective V_speed.mulVec := by
  rw [V_speed_eq_ratMatOfInt]
  exact surjective_mulVecQ_of_intRightInv nVSpeed 1000 (by norm_num) nRSpeed 10046 (by norm_num)
    (by decide)

/-- The real vertex map `(V_speed.map (↑)).mulVec : (Fin 6 → ℝ) → (Fin 2 → ℝ)` is surjective. -/
theorem surjective_mulVec_V_speed :
    Function.Surjective (V_speed.map ((↑) : ℚ → ℝ)).mulVec := by
  rw [V_speed_eq_ratMatOfInt]
  exact surjective_mulVec_of_intRightInv nVSpeed 1000 (by norm_num) nRSpeed 10046 (by norm_num)
    (by decide)

/-- Uniform positive interior witness `p_plus_speed = (1/6, ..., 1/6)` for `V_speed`. -/
@[expose] noncomputable def p_plus_speed : Fin 6 → ℝ := fun _ ↦ 1 / 6

@[simp]
theorem p_plus_speed_apply (j : Fin 6) : p_plus_speed j = 1 / 6 := rfl

/-- Every coordinate of `p_plus_speed` is strictly positive. -/
theorem p_plus_speed_pos (j : Fin 6) : 0 < p_plus_speed j := by
  norm_num [p_plus_speed]

/-- The entries of `p_plus_speed` sum to `1`. -/
theorem p_plus_speed_sum : ∑ j : Fin 6, p_plus_speed j = 1 := by
  simp [p_plus_speed]

/-- `V_speed` maps `p_plus_speed` to `0`, certifying assumption `(A2)`. -/
theorem V_speed_mulVec_p_plus_speed :
    (V_speed.map ((↑) : ℚ → ℝ)) *ᵥ p_plus_speed = 0 := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, V_speed, p_plus_speed]

private def swapPair6 : Fin 6 → Fin 6
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

private def symColMat6 (c0 c2 c4 : Fin 6 → ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    match j with
    | 0 => c0 i
    | 1 => c0 (swapPair6 i)
    | 2 => c2 i
    | 3 => c2 (swapPair6 i)
    | 4 => c4 i
    | 5 => c4 (swapPair6 i)

private def symDen6 (d0 d2 d4 : ℕ) : Fin 6 → ℕ :=
  vec6 d0 d0 d2 d2 d4 d4

private def nMSpeed : Fin 8 → Matrix (Fin 6) (Fin 6) ℤ
  | 0 => symColMat6
      (vec6 (-4916278556) 0 0 4397177419 455594736 0)
      (vec6 0 735931665 (-978451872) 0 0 230188867)
      (vec6 0 4465849809 4849209223 0 (-9347934567) 0)
  | 1 => symColMat6
      (vec6 (-196473448) 5023 0 0 0 195765205)
      (vec6 1352237845 443024117 (-1843437040) 0 0 0)
      (vec6 0 6204351 2019446920 0 (-2038801485) 0)
  | 2 => symColMat6
      (vec6 (-89334077768) 0 0 959749633 0 88367753028)
      (vec6 882512503487 0 (-9370437322816) 0 8487357911309 0)
      (vec6 0 23025132309 4849209223 0 (-27907217067) 0)
  | 3 => symColMat6
      (vec6 (-9745023448) 5023 0 0 0 9744315205)
      (vec6 36023384245 336586277717 (-372657837040) 0 0 0)
      (vec6 50486173 1551315372 0 0 (-1605317645) 0)
  | 4 => symColMat6
      (vec6 (-455088283) 0 426597581 0 145301 0)
      (vec6 101422125 0 (-116392956) 0 0 6356386)
      (vec6 0 4326539484 4849209223 0 (-9208624242) 0)
  | 5 => symColMat6
      (vec6 (-1987948) 5023 0 0 0 1279705)
      (vec6 1306547761 50201 (-1354773040) 0 0 0)
      (vec6 50486173 41515872 0 0 (-95518145) 0)
  | 6 => symColMat6
      (vec6 (-4871406806) 0 0 4347677419 460222986 0)
      (vec6 3952274708 0 (-25220548204) 0 21126546491 0)
      (vec6 0 4512132309 4849209223 0 (-9394217067) 0)
  | 7 => symColMat6
      (vec6 (-97473448) 5023 0 0 0 96765205)
      (vec6 1653259225 3361482737 (-5062917040) 0 0 0)
      (vec6 50486173 61365372 0 0 (-115367645) 0)

private def dMSpeed : Fin 8 → Fin 6 → ℕ
  | 0 => symDen6 907234300 176162000 469650500
  | 1 => symDen6 10046000 688215400 187860200
  | 2 => symDen6 93930100 8098686000 469650500
  | 3 => symDen6 10046000 688215400 50230000
  | 4 => symDen6 404934300 123063500 469650500
  | 5 => symDen6 10046000 688215400 50230000
  | 6 => symDen6 907234300 2024671500 469650500
  | 7 => symDen6 10046000 688215400 50230000

/-- Exact rational `6 × 6` Metzler matrix `M_speed k` certifying contraction rate `7 / 100` for
DC motor speed corner `k : Fin 8`. -/
def M_speed (k : Fin 8) : Matrix (Fin 6) (Fin 6) ℚ :=
  ratMatOfIntCol (nMSpeed k) (dMSpeed k)

private lemma speed_cert_ok (k : Fin 8) :
    checkIntContracting (nASpeedCorner k) 500 nVSpeed (nMSpeed k) (dMSpeed k) 7 100 = true := by
  fin_cases k <;> decide

/-- Each rational matrix `M_speed k` is Metzler. -/
theorem M_speed_isMetzlerQ (k : Fin 8) : (M_speed k).IsMetzler :=
  checkIntContracting_isMetzlerQ (speed_cert_ok k)

/-- Each matrix `(M_speed k).map (↑)` is Metzler. -/
theorem M_speed_isMetzler (k : Fin 8) :
    ((M_speed k).map ((↑) : ℚ → ℝ)).IsMetzler :=
  checkIntContracting_isMetzler (speed_cert_ok k)

/-- Every column of `M_speed k` sums to `-(7 / 100)` over `ℚ`. -/
theorem M_speed_colSumQ (k : Fin 8) (j : Fin 6) :
    ∑ i : Fin 6, M_speed k i j = -(7 / 100 : ℚ) := by
  simpa [M_speed] using checkIntContracting_colSumQ (speed_cert_ok k) j

/-- Every column of `(M_speed k).map (↑)` sums to `-(7 / 100)`. -/
theorem M_speed_colSum (k : Fin 8) (j : Fin 6) :
    ∑ i : Fin 6, ((M_speed k).map ((↑) : ℚ → ℝ)) i j = -(7 / 100 : ℝ) := by
  simpa [M_speed] using checkIntContracting_colSum (speed_cert_ok k) j

/-- Exact rational intertwining `dcMotorSpeedCornerQ k * V_speed = V_speed * M_speed k` over `ℚ`. -/
theorem dcMotorSpeedCornerQ_mul_V_speed (k : Fin 8) :
    dcMotorSpeedCornerQ k * V_speed = V_speed * M_speed k := by
  rw [dcMotorSpeedCornerQ, V_speed_eq_ratMatOfInt, M_speed]
  exact checkIntContracting_mul_eqQ (by norm_num) (speed_cert_ok k)

/-- Exact rational intertwining `dcMotorSpeedCorner k * V_speed = V_speed * M_speed k` lifted to
`ℝ` for every corner `k : Fin 8`. -/
theorem dcMotorSpeedCorner_mul_V_speed (k : Fin 8) :
    dcMotorSpeedCorner k * (V_speed.map ((↑) : ℚ → ℝ)) =
      (V_speed.map ((↑) : ℚ → ℝ)) * ((M_speed k).map ((↑) : ℚ → ℝ)) := by
  rw [dcMotorSpeedCorner, dcMotorSpeedCornerQ, V_speed_eq_ratMatOfInt, M_speed]
  exact checkIntContracting_mul_eq (by norm_num) (speed_cert_ok k)

/-! ### 3. DC Motor Position (`γ_p = 4`, `m = 9`, `η = 1 / 250`, nominal `η = 11 / 1000`) -/

/-- Open-loop state matrix `A(J, K)` for the DC motor position benchmark with nominal parameters
`b₀ = 1 / 10`, `R₀ = 1`, and `L₀ = 1 / 2`. -/
@[expose] noncomputable def dcMotorPosA (J K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => -(1 / 10) / J
    | 1, 2 => K / J
    | 2, 0 => 0
    | 2, 1 => -2 * K
    | 2, 2 => -2

/-- Input matrix `B` (`[0, 0, 1/L₀]ᵀ = [0, 0, 2]ᵀ`) for the DC motor position benchmark. -/
@[expose] noncomputable def dcMotorPosB : Matrix (Fin 3) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ match i with
    | 0 => 0
    | 1 => 0
    | 2 => 2

/-- Output matrix `C` measuring `(θ, i)` for the DC motor position benchmark. -/
@[expose] noncomputable def dcMotorPosC : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 0
    | 1, 0 => 0
    | 1, 1 => 0
    | 1, 2 => 1

/-- Static output-feedback gain `K = [-19.7, -18.7]` for the DC motor position benchmark. -/
@[expose] noncomputable def dcMotorPosK : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ match j with
    | 0 => -(197 / 10)
    | 1 => -(187 / 10)

/-- Closed-loop state matrix `A(J, K) + B * K_fb * C` for the DC motor position benchmark. -/
@[expose] noncomputable def dcMotorPosClosedLoop (J K : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dcMotorPosA J K + dcMotorPosB * dcMotorPosK * dcMotorPosC

/-- Explicit entrywise form of the closed-loop DC motor position matrix. -/
theorem dcMotorPosClosedLoop_eq (J K : ℝ) :
    dcMotorPosClosedLoop J K =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 0, 2 => 0
        | 1, 0 => 0
        | 1, 1 => -(1 / 10) / J
        | 1, 2 => K / J
        | 2, 0 => -(197 / 5)
        | 2, 1 => -2 * K
        | 2, 2 => -(197 / 5) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dcMotorPosClosedLoop, dcMotorPosA, dcMotorPosB, dcMotorPosK, dcMotorPosC,
      Matrix.mul_apply] <;> norm_num

private def nAPosCorner : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => mat3
      (vec3 0 400 0)
      (vec3 0 (-16000) 400)
      (vec3 (-15760) (-2) (-15760))
  | 1 => mat3
      (vec3 0 400 0)
      (vec3 0 (-16000) 6400)
      (vec3 (-15760) (-32) (-15760))
  | 2 => mat3
      (vec3 0 400 0)
      (vec3 0 (-1000) 25)
      (vec3 (-15760) (-2) (-15760))
  | 3 => mat3
      (vec3 0 400 0)
      (vec3 0 (-1000) 400)
      (vec3 (-15760) (-32) (-15760))

/-- Exact rational closed-loop state matrix at corner `k : Fin 4` of the DC motor position
parameter box `[1 / 400, 1 / 25] × [1 / 400, 1 / 25]`. -/
def dcMotorPosCornerQ (k : Fin 4) : Matrix (Fin 3) (Fin 3) ℚ :=
  ratMatOfInt (nAPosCorner k) 400

/-- Real closed-loop state matrix at corner `k : Fin 4` of the DC motor position parameter box. -/
noncomputable def dcMotorPosCorner (k : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  (dcMotorPosCornerQ k).map ((↑) : ℚ → ℝ)

/-- Explicit parameter evaluation for each of the 4 corners of `dcMotorPosCorner`. -/
theorem dcMotorPosCorner_eq (k : Fin 4) :
    dcMotorPosCorner k =
      dcMotorPosClosedLoop
        (if k.val < 2 then (1 / 400 : ℝ) else 1 / 25)
        (if k.val % 2 = 0 then (1 / 400 : ℝ) else 1 / 25) := by
  fin_cases k <;> rw [dcMotorPosClosedLoop_eq] <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [dcMotorPosCorner, dcMotorPosCornerQ, nAPosCorner, ratMatOfInt, mat3, vec3] <;>
    norm_num

private lemma dcMotorPosClosedLoop_combo_K (J K : ℝ) :
    let t := (K - 1 / 400) / (1 / 25 - 1 / 400)
    dcMotorPosClosedLoop J K =
      (1 - t) • dcMotorPosClosedLoop J (1 / 400) +
        t • dcMotorPosClosedLoop J (1 / 25) := by
  intro t
  have hK : (1 - t) * (1 / 400) + t * (1 / 25) = K := by
    dsimp only [t]
    ring
  rw [dcMotorPosClosedLoop_eq, dcMotorPosClosedLoop_eq, dcMotorPosClosedLoop_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, div_eq_mul_inv]
  · ring
  · ring
  · ring
  · ring
  · ring
  · rw [← hK]; ring
  · ring
  · rw [← hK]; ring
  · ring

private lemma dcMotorPosClosedLoop_combo_J (J K : ℝ) :
    let t := (J⁻¹ - 25) / (400 - 25)
    dcMotorPosClosedLoop J K =
      (1 - t) • dcMotorPosClosedLoop (1 / 25) K +
        t • dcMotorPosClosedLoop (1 / 400) K := by
  intro t
  have hinv : (1 - t) * 25 + t * 400 = J⁻¹ := by
    dsimp only [t]
    ring
  rw [dcMotorPosClosedLoop_eq, dcMotorPosClosedLoop_eq, dcMotorPosClosedLoop_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, div_eq_mul_inv]
  · ring
  · ring
  · ring
  · ring
  · rw [← hinv]; ring
  · rw [← hinv]; ring
  · ring
  · ring
  · ring

/-- For all `(J, K)` in `[1 / 400, 1 / 25] × [1 / 400, 1 / 25]`, the closed-loop DC motor position
matrix lies in the convex hull of the 4 corner matrices `dcMotorPosCorner`. -/
theorem dcMotorPosClosedLoop_mem_convexHull_corners {J K : ℝ}
    (hJ₁ : (1 / 400 : ℝ) ≤ J) (hJ₂ : J ≤ 1 / 25)
    (hK₁ : (1 / 400 : ℝ) ≤ K) (hK₂ : K ≤ 1 / 25) :
    dcMotorPosClosedLoop J K ∈ convexHull ℝ (Set.range dcMotorPosCorner) := by
  have hc : ∀ k : Fin 4, dcMotorPosCorner k ∈ convexHull ℝ (Set.range dcMotorPosCorner) :=
    fun k ↦ subset_convexHull ℝ _ ⟨k, rfl⟩
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  rw [dcMotorPosCorner_eq] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  have htK0 : 0 ≤ (K - 1 / 400) / (1 / 25 - 1 / 400) :=
    div_nonneg (by linarith) (by norm_num)
  have htK1 : (K - 1 / 400) / (1 / 25 - 1 / 400) ≤ 1 :=
    (div_le_one (by norm_num)).mpr (by linarith)
  have hfast : dcMotorPosClosedLoop (1 / 400) K ∈
      convexHull ℝ (Set.range dcMotorPosCorner) := by
    rw [dcMotorPosClosedLoop_combo_K]
    exact convex_combo_mem h0 h1 htK0 htK1
  have hslow : dcMotorPosClosedLoop (1 / 25) K ∈
      convexHull ℝ (Set.range dcMotorPosCorner) := by
    rw [dcMotorPosClosedLoop_combo_K]
    exact convex_combo_mem h2 h3 htK0 htK1
  have hJpos : 0 < J := by linarith
  have hinv_lo : 25 ≤ J⁻¹ := by
    have h := inv_anti₀ hJpos hJ₂
    norm_num at h
    exact h
  have hinv_hi : J⁻¹ ≤ 400 := by
    have h := inv_anti₀ (by norm_num) hJ₁
    norm_num at h
    exact h
  have htJ0 : 0 ≤ (J⁻¹ - 25) / (400 - 25) :=
    div_nonneg (by linarith) (by norm_num)
  have htJ1 : (J⁻¹ - 25) / (400 - 25) ≤ 1 :=
    (div_le_one (by norm_num)).mpr (by linarith)
  rw [dcMotorPosClosedLoop_combo_J]
  exact convex_combo_mem hslow hfast htJ0 htJ1

private def nAPosNom : Matrix (Fin 3) (Fin 3) ℤ :=
  mat3 (vec3 0 400 0) (vec3 0 (-4000) 400) (vec3 (-15760) (-8) (-15760))

/-- Exact rational closed-loop state matrix at the nominal DC motor position parameters
`(J₀, K₀) = (1 / 100, 1 / 100)`. -/
def dcMotorPosNominalQ : Matrix (Fin 3) (Fin 3) ℚ :=
  ratMatOfInt nAPosNom 400

/-- Real closed-loop state matrix at the nominal DC motor position parameters. -/
noncomputable def dcMotorPosNominal : Matrix (Fin 3) (Fin 3) ℝ :=
  dcMotorPosNominalQ.map ((↑) : ℚ → ℝ)

/-- `dcMotorPosNominal` agrees with `dcMotorPosClosedLoop (1 / 100) (1 / 100)`. -/
theorem dcMotorPosNominal_eq :
    dcMotorPosNominal = dcMotorPosClosedLoop (1 / 100) (1 / 100) := by
  rw [dcMotorPosClosedLoop_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dcMotorPosNominal, dcMotorPosNominalQ, nAPosNom, ratMatOfInt, mat3, vec3] <;>
    norm_num

/-- `dcMotorPosNominal` belongs to the convex hull of the 4 corner matrices `dcMotorPosCorner`. -/
theorem dcMotorPosNominal_mem_convexHull_corners :
    dcMotorPosNominal ∈ convexHull ℝ (Set.range dcMotorPosCorner) := by
  rw [dcMotorPosNominal_eq]
  exact dcMotorPosClosedLoop_mem_convexHull_corners (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Nine-vertex matrix `V_pos : Matrix (Fin 3) (Fin 9) ℚ` for the DC motor position benchmark. -/
@[expose] def V_pos : Matrix (Fin 3) (Fin 9) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 819 / 4000
    | 0, 1 => 9 / 25
    | 0, 2 => -(1517 / 2000)
    | 0, 3 => 563 / 800
    | 0, 4 => -(3029 / 4000)
    | 0, 5 => -(29 / 800)
    | 0, 6 => 2849 / 4000
    | 0, 7 => -(2987 / 4000)
    | 0, 8 => 1309 / 4000
    | 1, 0 => 399 / 1000
    | 1, 1 => -(2563 / 4000)
    | 1, 2 => 777 / 2000
    | 1, 3 => -(69 / 4000)
    | 1, 4 => 37 / 4000
    | 1, 5 => 123 / 125
    | 1, 6 => -(3217 / 4000)
    | 1, 7 => 1121 / 4000
    | 1, 8 => 1023 / 4000
    | 2, 0 => 2193 / 4000
    | 2, 1 => 797 / 2000
    | 2, 2 => 3363 / 4000
    | 2, 3 => -(2817 / 4000)
    | 2, 4 => 759 / 1000
    | 2, 5 => 11 / 2000
    | 2, 6 => -(2927 / 4000)
    | 2, 7 => 67 / 1000
    | 2, 8 => -(128 / 125)

private def nVPos : Matrix (Fin 3) (Fin 9) ℤ :=
  Matrix.of fun i ↦ match i with
    | 0 => vec9 819 1440 (-3034) 2815 (-3029) (-145) 2849 (-2987) 1309
    | 1 => vec9 1596 (-2563) 1554 (-69) 37 3936 (-3217) 1121 1023
    | 2 => vec9 2193 1594 3363 (-2817) 3036 22 (-2927) 268 (-4096)

private lemma V_pos_eq_ratMatOfInt : V_pos = ratMatOfInt nVPos 4000 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [V_pos, ratMatOfInt, nVPos, vec9] <;> norm_num

private def nRPos : Matrix (Fin 9) (Fin 3) ℤ :=
  Matrix.of fun i ↦ match i with
    | 0 => vec3 0 0 0
    | 1 => vec3 0 0 0
    | 2 => vec3 0 0 0
    | 3 => vec3 0 0 0
    | 4 => vec3 (-97315600) (-237678800) (-90461800)
    | 5 => vec3 0 0 0
    | 6 => vec3 0 0 0
    | 7 => vec3 65147600 168653200 62942000
    | 8 => vec3 (-67868800) (-165135200) (-65699800)

/-- The rational vertex map `V_pos.mulVec : (Fin 9 → ℚ) → (Fin 3 → ℚ)` is surjective. -/
theorem surjective_mulVec_V_posQ : Function.Surjective V_pos.mulVec := by
  rw [V_pos_eq_ratMatOfInt]
  exact surjective_mulVecQ_of_intRightInv nVPos 4000 (by norm_num) nRPos 2833203 (by norm_num)
    (by decide)

/-- The real vertex map `(V_pos.map (↑)).mulVec : (Fin 9 → ℝ) → (Fin 3 → ℝ)` is surjective. -/
theorem surjective_mulVec_V_pos :
    Function.Surjective (V_pos.map ((↑) : ℚ → ℝ)).mulVec := by
  rw [V_pos_eq_ratMatOfInt]
  exact surjective_mulVec_of_intRightInv nVPos 4000 (by norm_num) nRPos 2833203 (by norm_num)
    (by decide)

private def npPlusPos : Fin 9 → ℤ :=
  vec9 10509038 16091035 16091035 1346235886 1250947908
    16091035 16091035 16091035 16091035

/-- Positive rational interior witness `p_plus_pos : Fin 9 → ℚ` satisfying `V_pos *ᵥ p_plus_pos = 0`
and `∑ j, p_plus_pos j = 1`. -/
def p_plus_pos : Fin 9 → ℚ := fun j ↦ (npPlusPos j : ℚ) / 2704239042

/-- Every coordinate of `p_plus_pos` is strictly positive. -/
theorem p_plus_pos_pos (j : Fin 9) : 0 < p_plus_pos j := by
  fin_cases j <;> simp [p_plus_pos, npPlusPos, vec9]

/-- The entries of `p_plus_pos` sum to `1`. -/
theorem p_plus_pos_sum : ∑ j : Fin 9, p_plus_pos j = 1 := by
  have hsum : finSum npPlusPos = 2704239042 := by decide
  rw [finSum_eq_sum] at hsum
  have hsumQ : ∑ j : Fin 9, (npPlusPos j : ℚ) = 2704239042 := by exact_mod_cast hsum
  simp only [p_plus_pos, ← Finset.sum_div]
  rw [hsumQ]
  norm_num

/-- Every real-cast coordinate `(p_plus_pos j : ℝ)` is strictly positive. -/
theorem p_plus_pos_real_pos (j : Fin 9) : 0 < (p_plus_pos j : ℝ) :=
  Rat.cast_pos.mpr (p_plus_pos_pos j)

/-- The real-cast entries of `p_plus_pos` sum to `1`. -/
theorem p_plus_pos_real_sum : ∑ j : Fin 9, (p_plus_pos j : ℝ) = 1 := by
  have hR : ((∑ j : Fin 9, p_plus_pos j : ℚ) : ℝ) = 1 := by
    rw [p_plus_pos_sum]; simp
  simpa [Rat.cast_sum] using hR

/-- `V_pos` maps `p_plus_pos` to `0` over `ℚ`. -/
theorem V_pos_mulVec_p_plus_pos : V_pos *ᵥ p_plus_pos = 0 := by
  have hcheck : (finAll fun r ↦ decide (finSum (fun j ↦ nVPos r j * npPlusPos j) = 0)) = true := by
    decide
  rw [V_pos_eq_ratMatOfInt]
  ext r
  have hr := of_decide_eq_true (finAll_eq_true hcheck r)
  rw [finSum_eq_sum] at hr
  have hrQ : ∑ j : Fin 9, (nVPos r j : ℚ) * (npPlusPos j : ℚ) = 0 := by exact_mod_cast hr
  simp only [Matrix.mulVec, dotProduct, ratMatOfInt, Matrix.of_apply, p_plus_pos, Pi.zero_apply]
  calc
    ∑ j : Fin 9, ((nVPos r j : ℚ) / 4000) * ((npPlusPos j : ℚ) / 2704239042)
        = (∑ j : Fin 9, (nVPos r j : ℚ) * (npPlusPos j : ℚ)) / (4000 * 2704239042) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = 0 := by rw [hrQ, zero_div]

/-- `V_pos.map (↑)` maps `(p_plus_pos · : ℝ)` to `0`, certifying assumption `(A2)`. -/
theorem V_pos_real_mulVec_p_plus_pos :
    (V_pos.map ((↑) : ℚ → ℝ)) *ᵥ (fun j ↦ (p_plus_pos j : ℝ)) = 0 := by
  ext r
  have hQ := congrFun V_pos_mulVec_p_plus_pos r
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hQ ⊢
  have hR : ((∑ j : Fin 9, V_pos r j * p_plus_pos j : ℚ) : ℝ) = 0 := by
    rw [hQ]; simp
  simpa [Rat.cast_sum, Rat.cast_mul] using hR

private def nMPos : Fin 4 → Matrix (Fin 9) (Fin 9) ℤ
  | 0 => colMat9
      (vec9 (-36031600451758) 3311004623196 11295089544537 21422267319828 0 0 0 0 0)
      (vec9 4641160808902 (-57088109296630) 0 39810525602589 0 0 0 12630078473879 0)
      (vec9 59942285483 375150262471 (-54168632917373) 0 53727890015431 0 0 0 0)
      (vec9 0 142667498174 0 (-353704844503) 0 0 54572703457 0 129493430888)
      (vec9 0 0 1711415119230 0 (-2089869284821) 0 0 361226628494 9523445921)
      (vec9 29224075808667 0 0 22388305046369 0 (-82689339732035) 0 31070719739609 0)
      (vec9 0 0 0 52586646327980 0 0 (-54133415356635) 52496172682 1488798613361)
      (vec9 0 0 0 0 23873540741744 0 282463759455 (-24165124638850) 6687432959)
      (vec9 0 0 0 52635015091980 0 0 1403194849165 18627106486182 (-72670790669939))
  | 1 => colMat9
      (vec9 (-43946224723394) 0 0 21573333226602 0 0 0 11958479177073 10407793774023)
      (vec9 68960343145561 (-146628199103429) 0 0 0 0 65255360692793 12403439258638 0)
      (vec9 0 0 (-3775320741600) 0 2186049750283 0 0 1434439745050 152905223473)
      (vec9 55152192094 204677512252 0 (-10471441099201) 0 0 10208533791401 0 0)
      (vec9 0 0 13757133964320 0 (-15426713212819) 0 0 1665156479396 2496746309)
      (vec9 0 6737828366968 0 0 0 (-13557953952466) 0 4424969064019 2393546616907)
      (vec9 0 0 0 120153295902055 0 0 (-123380056081485) 1473418457387 1734181872901)
      (vec9 0 0 0 0 3745755299968 61930465290 0 (-3828474657199) 20405335601)
      (vec9 0 0 0 93866261501055 0 0 97627536597815 66756001983387 (-258268959931399))
  | 2 => colMat9
      (vec9 (-33777557833730) 4388207357358 0 0 0 10438022954309 0 0 18946458850295)
      (vec9 0 (-84355881154019) 145503412549 0 21001922018688 0 63199915435722 0 0)
      (vec9 0 0 (-19141778821500) 0 5285827614734 0 0 12615590566715 1224952457699)
      (vec9 133524851339 0 0 (-1438104933281) 0 477224875384 712712393046 0 0)
      (vec9 0 0 3504784230 0 (-180217909321) 0 0 159501050744 9507983171)
      (vec9 6335497085455 1349849900936 0 890645493955 0 (-8587054315622) 0 0 0)
      (vec9 1378931910959 0 0 0 0 3457186254413 (-6604907254413) 0 1749019289489)
      (vec9 0 0 15742908696090 0 7898140866585 0 0 (-24058808104168) 415190511101)
      (vec9 6713690296334 0 0 4811601870058 0 0 0 807835718329 (-12335018897777))
  | 3 => colMat9
      (vec9 (-15041098450543) 0 0 0 0 9719071266499 4818762189261 0 501617511487)
      (vec9 0 (-43015916309285) 0 0 8991008111394 0 32195972693290 1824409763182 0)
      (vec9 2506179559 0 (-1083768238289) 0 0 118814390141 0 961414898946 0)
      (vec9 0 4783946336 0 (-160724389217) 1617872588 0 153573607983 0 0)
      (vec9 0 0 833653061820 0 (-976690529569) 0 0 138731702771 2379742184)
      (vec9 14714410483670 1087927726683 0 0 0 (-18470268440791) 0 0 2647846959395)
      (vec9 0 0 129232160929 43500795407 0 192291666415 (-366693541406) 0 0)
      (vec9 0 0 3956975283660 0 1945825857145 0 0 (-6007192561107) 103749412704)
      (vec9 3023380860982 0 0 3086878678034 0 0 0 680710359557 (-6791915405101))

private def dMPos : Fin 4 → Fin 9 → ℕ
  | 0 =>
      vec9 809741049250 1586102815000 1412588497000 6742802996000 1926022794000 1559784347500
        1368560653000 608176173000 1368560653000
  | 1 =>
      vec9 1654636424000 2264001609250 481505698500 769400863500 481505698500 402476143000
        4789962285500 95889085000 4789962285500
  | 2 =>
      vec9 1217167942000 2135071765000 3852045588000 28660703378000 1926022794000 2765458819000
        4942449888000 642007598000 472753264000
  | 3 =>
      vec9 411870824000 1131435354750 258192410750 187240577500 481505698500 5020817760750
        417229663750 160501899500 236376632000

/-- Exact rational `9 × 9` Metzler matrix `M_pos k` certifying contraction rate `1 / 250` (`0.004`)
for DC motor position corner `k : Fin 4`. -/
def M_pos (k : Fin 4) : Matrix (Fin 9) (Fin 9) ℚ :=
  ratMatOfIntCol (nMPos k) (dMPos k)

private lemma pos_cert_ok (k : Fin 4) :
    checkIntContracting (nAPosCorner k) 400 nVPos (nMPos k) (dMPos k) 1 250 = true := by
  fin_cases k <;> decide

/-- Each rational corner matrix `M_pos k` is Metzler. -/
theorem M_pos_isMetzlerQ (k : Fin 4) : (M_pos k).IsMetzler :=
  checkIntContracting_isMetzlerQ (pos_cert_ok k)

/-- Each corner matrix `(M_pos k).map (↑)` is Metzler. -/
theorem M_pos_isMetzler (k : Fin 4) :
    ((M_pos k).map ((↑) : ℚ → ℝ)).IsMetzler :=
  checkIntContracting_isMetzler (pos_cert_ok k)

/-- Every column of `M_pos k` sums to `-(1 / 250)` over `ℚ`. -/
theorem M_pos_colSumQ (k : Fin 4) (j : Fin 9) :
    ∑ i : Fin 9, M_pos k i j = -(1 / 250 : ℚ) := by
  simpa [M_pos] using checkIntContracting_colSumQ (pos_cert_ok k) j

/-- Every column of `(M_pos k).map (↑)` sums to `-(1 / 250)`. -/
theorem M_pos_colSum (k : Fin 4) (j : Fin 9) :
    ∑ i : Fin 9, ((M_pos k).map ((↑) : ℚ → ℝ)) i j = -(1 / 250 : ℝ) := by
  simpa [M_pos] using checkIntContracting_colSum (pos_cert_ok k) j

/-- Exact rational intertwining `dcMotorPosCornerQ k * V_pos = V_pos * M_pos k` over `ℚ`. -/
theorem dcMotorPosCornerQ_mul_V_pos (k : Fin 4) :
    dcMotorPosCornerQ k * V_pos = V_pos * M_pos k := by
  rw [dcMotorPosCornerQ, V_pos_eq_ratMatOfInt, M_pos]
  exact checkIntContracting_mul_eqQ (by norm_num) (pos_cert_ok k)

/-- Exact rational intertwining `dcMotorPosCorner k * V_pos = V_pos * M_pos k` lifted to `ℝ` for
every corner `k : Fin 4`. -/
theorem dcMotorPosCorner_mul_V_pos (k : Fin 4) :
    dcMotorPosCorner k * (V_pos.map ((↑) : ℚ → ℝ)) =
      (V_pos.map ((↑) : ℚ → ℝ)) * ((M_pos k).map ((↑) : ℚ → ℝ)) := by
  rw [dcMotorPosCorner, dcMotorPosCornerQ, V_pos_eq_ratMatOfInt, M_pos]
  exact checkIntContracting_mul_eq (by norm_num) (pos_cert_ok k)

private def nMPosNom : Matrix (Fin 9) (Fin 9) ℤ :=
  colMat9
    (vec9 (-19533439090560) 4330025617161 0 0 0 6298868976553 0 0 8897850073165)
    (vec9 0 (-118792754814006) 0 19904742736707 29650681347852 0 69204376387807 0 0)
    (vec9 0 0 (-6512181979100) 0 4585190379561 0 0 1719023834730 200905681231)
    (vec9 0 834113129914 0 (-19129373011533) 0 0 17679812850527 0 318763699268)
    (vec9 0 0 3010352226420 0 (-3556315813049) 0 0 524753871526 23464369)
    (vec9 0 13830939863599 0 0 0 (-21177015727263) 0 4998520605157 2316564595496)
    (vec9 0 0 0 166029608602547 0 10494408822178 (-182002781429193) 5245082132374 0)
    (vec9 0 0 37671121876980 0 34355417922215 0 0 (-73283586967546) 1235860917617)
    (vec9 0 59151161242343 0 62383652279140 0 65483898784959 0 0 (-187087475559385))

private def dMPosNom : Fin 9 → ℕ :=
  vec9 608583971000 2995849240000 642007598000 26971211984000 1926022794000 2817333001000
    21243806554000 1926022794000 6251204813000

/-- Exact rational `9 × 9` Metzler matrix `M_pos_nom` certifying contraction rate `11 / 1000`
(`0.011`) on `V_pos` at the nominal DC motor position parameters `(J₀, K₀) = (1 / 100, 1 / 100)`. -/
def M_pos_nom : Matrix (Fin 9) (Fin 9) ℚ :=
  ratMatOfIntCol nMPosNom dMPosNom

private lemma pos_nom_cert_ok :
    checkIntContracting nAPosNom 400 nVPos nMPosNom dMPosNom 11 1000 = true := by
  decide

/-- The rational nominal matrix `M_pos_nom` is Metzler. -/
theorem M_pos_nom_isMetzlerQ : M_pos_nom.IsMetzler :=
  checkIntContracting_isMetzlerQ pos_nom_cert_ok

/-- The nominal matrix `M_pos_nom.map (↑)` is Metzler. -/
theorem M_pos_nom_isMetzler :
    (M_pos_nom.map ((↑) : ℚ → ℝ)).IsMetzler :=
  checkIntContracting_isMetzler pos_nom_cert_ok

/-- Every column of `M_pos_nom` sums to `-(11 / 1000)` over `ℚ`. -/
theorem M_pos_nom_colSumQ (j : Fin 9) :
    ∑ i : Fin 9, M_pos_nom i j = -(11 / 1000 : ℚ) := by
  simpa [M_pos_nom] using checkIntContracting_colSumQ pos_nom_cert_ok j

/-- Every column of `M_pos_nom.map (↑)` sums to `-(11 / 1000)`. -/
theorem M_pos_nom_colSum (j : Fin 9) :
    ∑ i : Fin 9, (M_pos_nom.map ((↑) : ℚ → ℝ)) i j = -(11 / 1000 : ℝ) := by
  simpa [M_pos_nom] using checkIntContracting_colSum pos_nom_cert_ok j

/-- Exact rational intertwining `dcMotorPosNominalQ * V_pos = V_pos * M_pos_nom` over `ℚ`. -/
theorem dcMotorPosNominalQ_mul_V_pos :
    dcMotorPosNominalQ * V_pos = V_pos * M_pos_nom := by
  rw [dcMotorPosNominalQ, V_pos_eq_ratMatOfInt, M_pos_nom]
  exact checkIntContracting_mul_eqQ (by norm_num) pos_nom_cert_ok

/-- Exact rational intertwining `dcMotorPosNominal * V_pos = V_pos * M_pos_nom` lifted to `ℝ`. -/
theorem dcMotorPosNominal_mul_V_pos :
    dcMotorPosNominal * (V_pos.map ((↑) : ℚ → ℝ)) =
      (V_pos.map ((↑) : ℚ → ℝ)) * (M_pos_nom.map ((↑) : ℚ → ℝ)) := by
  rw [dcMotorPosNominal, dcMotorPosNominalQ, V_pos_eq_ratMatOfInt, M_pos_nom]
  exact checkIntContracting_mul_eq (by norm_num) pos_nom_cert_ok

private def wDualPos : Fin 3 → ℤ :=
  vec3 (-2276762) (-53) (-34567)

/-- For the 9-vertex matrix `V_pos` and nominal closed-loop matrix `dcMotorPosNominal`, any
Metzler contraction rate `η` satisfies `η ≤ 3741116691 / 339568236250` (`≈ 0.0110173`). -/
theorem V_pos_nominal_rate_le {η : ℝ} {M : Matrix (Fin 9) (Fin 9) ℝ}
    (hM : M.IsMetzler) (hsum : ∀ j : Fin 9, ∑ i : Fin 9, M i j = -η)
    (hmul : dcMotorPosNominal * (V_pos.map ((↑) : ℚ → ℝ)) =
      (V_pos.map ((↑) : ℚ → ℝ)) * M) :
    η ≤ (3741116691 / 339568236250 : ℝ) := by
  have hle_int : (finAll fun j ↦ decide (finSum (fun r ↦ wDualPos r * nVPos r j) ≤
      6791364725)) = true := by
    decide
  have hcol4_int : decide (finSum (fun r ↦ wDualPos r * nVPos r 4) = 6791364725) = true := by
    decide
  have hdot_int : decide (finSum (fun r ↦ wDualPos r *
      finSum (fun k ↦ nAPosNom r k * nVPos k 4)) = -29928933528) = true := by
    decide
  let V_R : Matrix (Fin 3) (Fin 9) ℝ := (ratMatOfInt nVPos 4000).map ((↑) : ℚ → ℝ)
  have hV_eq : V_pos.map ((↑) : ℚ → ℝ) = V_R := by
    rw [V_pos_eq_ratMatOfInt]
  have hs_le : ∀ i : Fin 9,
      ∑ r : Fin 3, (wDualPos r : ℝ) * V_R r i ≤ (6791364725 : ℝ) / 4000 := by
    intro i
    have hi := of_decide_eq_true (finAll_eq_true hle_int i)
    rw [finSum_eq_sum] at hi
    have hiR : ∑ r : Fin 3, (wDualPos r : ℝ) * (nVPos r i : ℝ) ≤ (6791364725 : ℝ) := by
      exact_mod_cast hi
    have hfac : ∑ r : Fin 3, (wDualPos r : ℝ) * V_R r i =
        (∑ r : Fin 3, (wDualPos r : ℝ) * (nVPos r i : ℝ)) / 4000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [V_R, ratMatOfInt]
      ring
    rw [hfac]
    exact div_le_div_of_nonneg_right hiR (by norm_num)
  have hs_4 : ∑ r : Fin 3, (wDualPos r : ℝ) * V_R r 4 = (6791364725 : ℝ) / 4000 := by
    have h4 := of_decide_eq_true hcol4_int
    rw [finSum_eq_sum] at h4
    have h4R : ∑ r : Fin 3, (wDualPos r : ℝ) * (nVPos r 4 : ℝ) = (6791364725 : ℝ) := by
      exact_mod_cast h4
    have hfac : ∑ r : Fin 3, (wDualPos r : ℝ) * V_R r 4 =
        (∑ r : Fin 3, (wDualPos r : ℝ) * (nVPos r 4 : ℝ)) / 4000 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [V_R, ratMatOfInt]
      ring
    rw [hfac, h4R]
  have hlhs_val : ∑ r : Fin 3, (wDualPos r : ℝ) * (dcMotorPosNominal * V_R) r 4 =
      -(29928933528 : ℝ) / (400 * 4000) := by
    have hd := of_decide_eq_true hdot_int
    simp_rw [finSum_eq_sum] at hd
    have hdR : ∑ r : Fin 3, (wDualPos r : ℝ) *
        ∑ k : Fin 3, (nAPosNom r k : ℝ) * (nVPos k 4 : ℝ) = -(29928933528 : ℝ) := by
      exact_mod_cast hd
    calc
      ∑ r : Fin 3, (wDualPos r : ℝ) * (dcMotorPosNominal * V_R) r 4
          = ∑ r : Fin 3, (wDualPos r : ℝ) *
              ((∑ k : Fin 3, (nAPosNom r k : ℝ) * (nVPos k 4 : ℝ)) / (400 * 4000)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            simp only [Matrix.mul_apply, dcMotorPosNominal, dcMotorPosNominalQ, V_R, ratMatOfInt,
              Matrix.map_apply, Matrix.of_apply, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = (∑ r : Fin 3, (wDualPos r : ℝ) *
            ∑ k : Fin 3, (nAPosNom r k : ℝ) * (nVPos k 4 : ℝ)) / (400 * 4000) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
      _ = -(29928933528 : ℝ) / (400 * 4000) := by rw [hdR]
  have hrhs_eq : ∑ r : Fin 3, (wDualPos r : ℝ) * (V_R * M) r 4 =
      ∑ i : Fin 9, (∑ r : Fin 3, (wDualPos r : ℝ) * V_R r i) * M i 4 := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hrhs_le : ∑ i : Fin 9, (∑ r : Fin 3, (wDualPos r : ℝ) * V_R r i) * M i 4 ≤
      ((6791364725 : ℝ) / 4000) * ∑ i : Fin 9, M i 4 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : i = 4
    · subst hi
      rw [hs_4]
    · exact mul_le_mul_of_nonneg_right (hs_le i) (hM i 4 hi)
  have hEq : dcMotorPosNominal * V_R = V_R * M := by rwa [← hV_eq]
  have hcomb : -(29928933528 : ℝ) / (400 * 4000) ≤ ((6791364725 : ℝ) / 4000) * (-η) := by
    calc
      -(29928933528 : ℝ) / (400 * 4000)
          = ∑ r : Fin 3, (wDualPos r : ℝ) * (dcMotorPosNominal * V_R) r 4 := hlhs_val.symm
      _ = ∑ r : Fin 3, (wDualPos r : ℝ) * (V_R * M) r 4 := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hEq]
      _ = ∑ i : Fin 9, (∑ r : Fin 3, (wDualPos r : ℝ) * V_R r i) * M i 4 := hrhs_eq
      _ ≤ ((6791364725 : ℝ) / 4000) * ∑ i : Fin 9, M i 4 := hrhs_le
      _ = ((6791364725 : ℝ) / 4000) * (-η) := by rw [hsum 4]
  linarith

/-- For the 9-vertex matrix `V_pos` and nominal closed-loop matrix `dcMotorPosNominal`, no Metzler
matrix `M` achieves contraction rate `3 / 100` (`0.03`). -/
theorem not_contracting_V_pos_nominal_three_hundredths :
    ¬ ∃ M : Matrix (Fin 9) (Fin 9) ℝ,
      M.IsMetzler ∧ (∀ j : Fin 9, ∑ i : Fin 9, M i j = -(3 / 100 : ℝ)) ∧
        dcMotorPosNominal * (V_pos.map ((↑) : ℚ → ℝ)) =
          (V_pos.map ((↑) : ℚ → ℝ)) * M := by
  rintro ⟨M, hM, hsum, hmul⟩
  have hle := V_pos_nominal_rate_le hM hsum hmul
  norm_num at hle

end Papers.arxiv_2103_03613
