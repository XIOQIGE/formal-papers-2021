module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongyong Cai, Jingrun Chen, Cheng Wang,
   Changjian Xie, "Convergence Analysis of A Second-order Accurate, Linear Numerical Scheme for
   The Landau-Lifshitz Equation with Large Damping Parameters", arXiv:2111.07537,
   https://arxiv.org/abs/2111.07537. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07537.NeumannConsistency
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Counterexample for the Literal Average-Gradient Operator

Formal counterexample showing that `literalAvgGrad = ∇_h (𝒜_x u_h, 𝒜_y v_h, 𝒜_z w_h)` from
`manuscript_arXiv.tex:415–420` incurs an `Ω(h)` error on off-diagonal derivative entries and
fails `O(h^2)` accuracy in `literalAvgGradSq`, under standard Lean axioms.

On `errataCounterexampleField x = (cos θ(x₀), sin θ(x₀), 0)` with `θ(s) = 3 s^2 - 2 s^3`:
1. `errataCounterexampleField_smooth`: `errataCounterexampleField` is `C^∞` on `ℝ^3`.
2. `errataCounterexampleField_unit_norm`: `vecNorm (errataCounterexampleField x) = 1`.
3. `errataCounterexampleField_neumann_bc`: `spatialDeriv` vanishes on every face of `[0, 1]^3`.
4. `literalAvgGrad_counterexample_linear_order`: for `N ≥ 32`, entry `(0, 1)` error `≥ 1 / N`.
5. `literalAvgGradSq_counterexample_linear_order`: for `N ≥ 32`, `literalAvgGradSq` error
   is at least `(1 / 2) / N`.
6. `literalAvgGradSq_not_second_order`: no constant `C` yields an `O(h^2)` uniform bound.

## Source correspondence

* `manuscript_arXiv.tex:415–420`: `literalAvgGrad`,
  `literalAvgGradSq`, repaired by `avgGradX/Y/Z` and `avgGradSq` (`Defs.lean`, `Consistency.lean`).

## Formalization Notes

* Literal `∇_h (𝒜_x u_h, 𝒜_y v_h, 𝒜_z w_h)` shifts only diagonal components to cell faces while
  leaving off-diagonal derivatives off-center by `h / 2`.
-/

public section

namespace Papers.arxiv_2111_07537

/-! ### 1. Smooth Homogeneous-Neumann Unit-Sphere Counterexample Field -/

section CounterexampleField

/-- Smooth unit-sphere magnetization field `m(x) = (cos θ(x₀), sin θ(x₀), 0)` with
`θ(s) = 3 s^2 - 2 s^3`, satisfying `|m| = 1` and homogeneous Neumann boundary conditions on
`[0, 1]^3`. -/
noncomputable def errataCounterexampleField : (Fin 3 → ℝ) → Fin 3 → ℝ :=
  fun x ↦ ![Real.cos (3 * x 0 ^ 2 - 2 * x 0 ^ 3), Real.sin (3 * x 0 ^ 2 - 2 * x 0 ^ 3), 0]

theorem errataCounterexampleField_def :
    errataCounterexampleField =
      fun x ↦ ![Real.cos (3 * x 0 ^ 2 - 2 * x 0 ^ 3),
        Real.sin (3 * x 0 ^ 2 - 2 * x 0 ^ 3), 0] := by
  rfl

@[simp, grind =] theorem errataCounterexampleField_apply (x : Fin 3 → ℝ) :
    errataCounterexampleField x =
      ![Real.cos (3 * x 0 ^ 2 - 2 * x 0 ^ 3), Real.sin (3 * x 0 ^ 2 - 2 * x 0 ^ 3), 0] := by
  rfl

private noncomputable def theta (s : ℝ) : ℝ := 3 * s ^ 2 - 2 * s ^ 3
private noncomputable def thetaDeriv (s : ℝ) : ℝ := 6 * s * (1 - s)
private noncomputable def thetaSecond (s : ℝ) : ℝ := 6 - 12 * s
private noncomputable def uField (s : ℝ) : ℝ := Real.cos (theta s)
private noncomputable def vField (s : ℝ) : ℝ := Real.sin (theta s)
private noncomputable def uDeriv (s : ℝ) : ℝ := -Real.sin (theta s) * thetaDeriv s
private noncomputable def uSecond (s : ℝ) : ℝ :=
  -Real.cos (theta s) * thetaDeriv s ^ 2 - Real.sin (theta s) * thetaSecond s
private noncomputable def uThird (s : ℝ) : ℝ :=
  Real.sin (theta s) * thetaDeriv s ^ 3 -
    3 * Real.cos (theta s) * thetaDeriv s * thetaSecond s - Real.sin (theta s) * (-12)
private noncomputable def vDeriv (s : ℝ) : ℝ := Real.cos (theta s) * thetaDeriv s
private noncomputable def vSecond (s : ℝ) : ℝ :=
  -Real.sin (theta s) * thetaDeriv s ^ 2 + Real.cos (theta s) * thetaSecond s

private lemma comp0_eq (x : Fin 3 → ℝ) : errataCounterexampleField x 0 = uField (x 0) := by rfl
private lemma comp1_eq (x : Fin 3 → ℝ) : errataCounterexampleField x 1 = vField (x 0) := by rfl
private lemma comp2_eq (x : Fin 3 → ℝ) : errataCounterexampleField x 2 = 0 := by rfl

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ a, P a := by
  intro a; fin_cases a <;> assumption

private lemma contDiff_theta : ContDiff ℝ ⊤ theta :=
  (contDiff_const.mul (contDiff_id.pow 2)).sub (contDiff_const.mul (contDiff_id.pow 3))

private lemma contDiff_uField : ContDiff ℝ ⊤ uField := Real.contDiff_cos.comp contDiff_theta
private lemma contDiff_vField : ContDiff ℝ ⊤ vField := Real.contDiff_sin.comp contDiff_theta

private lemma hasDerivAt_theta (s : ℝ) : HasDerivAt theta (thetaDeriv s) s :=
  (((hasDerivAt_pow 2 s).const_mul (3 : ℝ)).sub
    ((hasDerivAt_pow 3 s).const_mul (2 : ℝ))).congr_deriv (by dsimp [thetaDeriv]; ring)

private lemma hasDerivAt_thetaDeriv (s : ℝ) : HasDerivAt thetaDeriv (thetaSecond s) s :=
  (((hasDerivAt_id s).const_mul (6 : ℝ)).mul ((hasDerivAt_id s).const_sub (1 : ℝ))).congr_deriv
    (by dsimp [thetaSecond]; ring)

private lemma hasDerivAt_uField (s : ℝ) : HasDerivAt uField (uDeriv s) s :=
  (Real.hasDerivAt_cos (theta s)).comp s (hasDerivAt_theta s)

private lemma hasDerivAt_uDeriv (s : ℝ) : HasDerivAt uDeriv (uSecond s) s :=
  ((((Real.hasDerivAt_sin (theta s)).comp s (hasDerivAt_theta s)).fun_neg).mul
    (hasDerivAt_thetaDeriv s)).congr_deriv (by dsimp [uSecond]; ring)

private lemma hasDerivAt_uSecond (s : ℝ) : HasDerivAt uSecond (uThird s) s := by
  have hcos := ((Real.hasDerivAt_cos (theta s)).comp s (hasDerivAt_theta s)).fun_neg
  have hsq := (hasDerivAt_thetaDeriv s).fun_pow 2
  have hsin := (Real.hasDerivAt_sin (theta s)).comp s (hasDerivAt_theta s)
  have hts : HasDerivAt thetaSecond (-12) s :=
    (((hasDerivAt_id s).const_mul (12 : ℝ)).const_sub (6 : ℝ)).congr_deriv (by ring)
  exact ((hcos.mul hsq).sub (hsin.mul hts)).congr_deriv (by dsimp [uThird]; ring)

private lemma hasDerivAt_vField (s : ℝ) : HasDerivAt vField (vDeriv s) s :=
  (Real.hasDerivAt_sin (theta s)).comp s (hasDerivAt_theta s)

private lemma hasDerivAt_vDeriv (s : ℝ) : HasDerivAt vDeriv (vSecond s) s :=
  (((Real.hasDerivAt_cos (theta s)).comp s (hasDerivAt_theta s)).mul
    (hasDerivAt_thetaDeriv s)).congr_deriv (by dsimp [vSecond]; ring)

private lemma iteratedDeriv_u1 (s : ℝ) : iteratedDeriv 1 uField s = uDeriv s := by
  rw [iteratedDeriv_one]; exact (hasDerivAt_uField s).deriv

private lemma iteratedDeriv_u2 (s : ℝ) : iteratedDeriv 2 uField s = uSecond s := by
  rw [iteratedDeriv_succ, show iteratedDeriv 1 uField = uDeriv from funext iteratedDeriv_u1]
  exact (hasDerivAt_uDeriv s).deriv

private lemma iteratedDeriv_u3 (s : ℝ) : iteratedDeriv 3 uField s = uThird s := by
  rw [iteratedDeriv_succ, show iteratedDeriv 2 uField = uSecond from funext iteratedDeriv_u2]
  exact (hasDerivAt_uSecond s).deriv

private lemma iteratedDeriv_v1 (s : ℝ) : iteratedDeriv 1 vField s = vDeriv s := by
  rw [iteratedDeriv_one]; exact (hasDerivAt_vField s).deriv

private lemma iteratedDeriv_v2 (s : ℝ) : iteratedDeriv 2 vField s = vSecond s := by
  rw [iteratedDeriv_succ, show iteratedDeriv 1 vField = vDeriv from funext iteratedDeriv_v1]
  exact (hasDerivAt_vDeriv s).deriv

/-- Every coordinate component of `errataCounterexampleField` is `C^∞` (`ContDiff ℝ ⊤`). -/
theorem errataCounterexampleField_smooth :
    ∀ a : Fin 3, ContDiff ℝ ⊤ (fun x ↦ errataCounterexampleField x a) :=
  forall_fin3 (contDiff_uField.comp ((contDiff_pi.mp contDiff_id) 0))
    (contDiff_vField.comp ((contDiff_pi.mp contDiff_id) 0)) contDiff_const

/-- `errataCounterexampleField` takes values in the unit sphere `S^2` everywhere on `ℝ^3`. -/
theorem errataCounterexampleField_unit_norm :
    ∀ x : Fin 3 → ℝ, vecNorm (errataCounterexampleField x) = 1 := by
  intro x; rw [vecNorm_apply, vecSqNorm_eq_sum, comp0_eq, comp1_eq, comp2_eq]
  simp [uField, vField, Real.cos_sq_add_sin_sq]

private lemma spatialDeriv_x0 {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain) :
    spatialDeriv (fun _ ↦ errataCounterexampleField) 0 x 0 =
      ![uDeriv (x 0), vDeriv (x 0), 0] := by
  have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) (x 0) ((mem_cubeDomain_iff x).mp hx 0)
  ext a; rw [spatialDeriv_apply]; revert a
  refine forall_fin3 ?_ ?_ ?_
  · exact ((hasDerivAt_uField (x 0)).hasDerivWithinAt.congr
      (fun s _ ↦ by rw [comp0_eq, Function.update_self])
      (by rw [comp0_eq, Function.update_self])).derivWithin hud
  · exact ((hasDerivAt_vField (x 0)).hasDerivWithinAt.congr
      (fun s _ ↦ by rw [comp1_eq, Function.update_self])
      (by rw [comp1_eq, Function.update_self])).derivWithin hud
  · exact ((hasDerivWithinAt_const (x 0) (Set.Icc 0 1) (0 : ℝ)).congr
      (fun s _ ↦ by rw [comp2_eq]) (by rw [comp2_eq])).derivWithin hud

private lemma spatialDeriv_ne_x0 {x : Fin 3 → ℝ} (hx : x ∈ cubeDomain) {j : Fin 3}
    (hj : j ≠ 0) : spatialDeriv (fun _ ↦ errataCounterexampleField) 0 x j = 0 := by
  have hud := uniqueDiffOn_Icc (zero_lt_one : (0 : ℝ) < 1) (x j) ((mem_cubeDomain_iff x).mp hx j)
  ext a; rw [spatialDeriv_apply, Pi.zero_apply]
  exact ((hasDerivWithinAt_const (x j) (Set.Icc 0 1) (errataCounterexampleField x a)).congr
    (fun s _ ↦ by rw [errataCounterexampleField_apply, errataCounterexampleField_apply,
      Function.update_of_ne (Ne.symm hj)])
    (by rw [Function.update_eq_self])).derivWithin hud

/-- `errataCounterexampleField` satisfies the homogeneous Neumann boundary condition `∂_n m = 0`
on all six faces of `[0, 1]^3`. -/
theorem errataCounterexampleField_neumann_bc :
    ∀ x ∈ cubeDomain, ∀ j : Fin 3, (x j = 0 ∨ x j = 1) →
      spatialDeriv (fun _ ↦ errataCounterexampleField) 0 x j = 0 := by
  intro x hx j hxj
  by_cases hj0 : j = 0
  · subst hj0
    have htd : thetaDeriv (x 0) = 0 := by
      dsimp [thetaDeriv]; rcases hxj with h | h <;> simp [h]
    rw [spatialDeriv_x0 hx, show uDeriv (x 0) = 0 by rw [uDeriv, htd, mul_zero],
      show vDeriv (x 0) = 0 by rw [vDeriv, htd, mul_zero]]
    ext a; revert a; exact forall_fin3 rfl rfl rfl
  · exact spatialDeriv_ne_x0 hx hj0

end CounterexampleField

/-! ### 2. Exact Reduction of `literalAvgGrad` and `spatialDeriv` on the Counterexample -/

section CounterexampleEvaluations

private lemma neumannCellCoord_succ {N : ℕ} (h : ℝ) (i : Fin N) (hi : i.1 + 1 < N) :
    NumericalAnalysis.neumannCellCoord h ⟨i.1 + 1, hi⟩ =
      NumericalAnalysis.neumannCellCoord h i + h := by
  simp only [NumericalAnalysis.neumannCellCoord_apply]; push_cast; ring

private lemma neumannCellCoord_pred {N : ℕ} (h : ℝ) (i : Fin N) (hi : 0 < i.1) :
    NumericalAnalysis.neumannCellCoord h ⟨i.1 - 1, (Nat.sub_le _ 1).trans_lt i.isLt⟩ =
      NumericalAnalysis.neumannCellCoord h i - h := by
  simp only [NumericalAnalysis.neumannCellCoord_apply, Nat.cast_pred hi]; ring

private noncomputable def avgCounterexample (N : ℕ) (h : ℝ) : GridVec N :=
  let f := interpVec h errataCounterexampleField
  fun q ↦ ![scalarBwdAvgX N (vecComp f 0) q,
    scalarBwdAvgY N (vecComp f 1) q, scalarBwdAvgZ N (vecComp f 2) q]

private lemma avgCounterexample_comp0 (N : ℕ) (h : ℝ) (q : Fin N × Fin N × Fin N) :
    avgCounterexample N h q 0 =
      if 0 < q.1.1 then
        (uField (NumericalAnalysis.neumannCellCoord h q.1) +
          uField (NumericalAnalysis.neumannCellCoord h
            ⟨q.1.1 - 1, (Nat.sub_le _ 1).trans_lt q.1.isLt⟩)) / 2
      else uField (NumericalAnalysis.neumannCellCoord h q.1) := by
  dsimp [avgCounterexample]; rw [scalarBwdAvgX_apply]
  simp only [vecComp_apply, interpVec_apply, cellPoint_apply, comp0_eq, Matrix.cons_val_zero]; rfl

private lemma avgCounterexample_comp1 (N : ℕ) (h : ℝ) (q : Fin N × Fin N × Fin N) :
    avgCounterexample N h q 1 = vField (NumericalAnalysis.neumannCellCoord h q.1) := by
  dsimp [avgCounterexample]; rw [scalarBwdAvgY_apply]
  simp only [vecComp_apply, interpVec_apply, cellPoint_apply, comp1_eq, Matrix.cons_val_zero,
    NumericalAnalysis.neumannCellCoord_apply]
  split_ifs <;> ring

private lemma avgCounterexample_comp2 (N : ℕ) (h : ℝ) (q : Fin N × Fin N × Fin N) :
    avgCounterexample N h q 2 = 0 := by
  dsimp [avgCounterexample]; rw [scalarBwdAvgZ_apply]
  simp only [vecComp_apply, interpVec_apply, cellPoint_apply, comp2_eq]; split_ifs <;> ring

private lemma avgCounterexample_indep_yz {N : ℕ} (h : ℝ) (i j₁ j₂ ℓ₁ ℓ₂ : Fin N) :
    avgCounterexample N h (i, j₁, ℓ₁) = avgCounterexample N h (i, j₂, ℓ₂) := by
  ext a; revert a; refine forall_fin3 ?_ ?_ ?_
  · exact (avgCounterexample_comp0 N h (i, j₁, ℓ₁)).trans
      (avgCounterexample_comp0 N h (i, j₂, ℓ₂)).symm
  · exact (avgCounterexample_comp1 N h (i, j₁, ℓ₁)).trans
      (avgCounterexample_comp1 N h (i, j₂, ℓ₂)).symm
  · exact (avgCounterexample_comp2 N h (i, j₁, ℓ₁)).trans
      (avgCounterexample_comp2 N h (i, j₂, ℓ₂)).symm

private lemma literalAvgGrad_01_eq (N : ℕ) (h : ℝ) (p : Fin N × Fin N × Fin N)
    (hi : p.1.1 + 1 < N) :
    literalAvgGrad N h (interpVec h errataCounterexampleField) p 0 1 =
      (vField (NumericalAnalysis.neumannCellCoord h p.1 + h) -
        vField (NumericalAnalysis.neumannCellCoord h p.1)) / h := by
  rw [literalAvgGrad_apply]
  change vecFwdDiffX N h (avgCounterexample N h) p 1 = _
  rw [vecFwdDiffX_apply, dite_eq_left hi, avgCounterexample_comp1, avgCounterexample_comp1,
    neumannCellCoord_succ h p.1 hi]

private lemma literalAvgGradSq_eq (N : ℕ) (h : ℝ) (p : Fin N × Fin N × Fin N)
    (hi0 : 0 < p.1.1) (hi1 : p.1.1 + 1 < N) :
    literalAvgGradSq N h (interpVec h errataCounterexampleField) p =
      ((uField (NumericalAnalysis.neumannCellCoord h p.1 + h) -
          uField (NumericalAnalysis.neumannCellCoord h p.1 - h)) / (2 * h)) ^ 2 +
        ((vField (NumericalAnalysis.neumannCellCoord h p.1 + h) -
          vField (NumericalAnalysis.neumannCellCoord h p.1)) / h) ^ 2 := by
  have hy : vecFwdDiffY N h (avgCounterexample N h) p = 0 := by
    ext a; rw [vecFwdDiffY_apply, Pi.zero_apply]
    split_ifs
    · rw [avgCounterexample_indep_yz h p.1 _ p.2.1 p.2.2 p.2.2, sub_self, zero_div]
    · rfl
  have hz : vecFwdDiffZ N h (avgCounterexample N h) p = 0 := by
    ext a; rw [vecFwdDiffZ_apply, Pi.zero_apply]
    split_ifs
    · rw [avgCounterexample_indep_yz h p.1 p.2.1 p.2.1 _ p.2.2, sub_self, zero_div]
    · rfl
  have hx0 : vecFwdDiffX N h (avgCounterexample N h) p 0 =
      (uField (NumericalAnalysis.neumannCellCoord h p.1 + h) -
        uField (NumericalAnalysis.neumannCellCoord h p.1 - h)) / (2 * h) := by
    rw [vecFwdDiffX_apply, dite_eq_left hi1, avgCounterexample_comp0, avgCounterexample_comp0,
      ite_eq_left_iff.mpr (fun h0 ↦ absurd (Nat.zero_lt_succ p.1.1) h0),
      ite_eq_left_iff.mpr (fun h0 ↦ absurd hi0 h0),
      show (⟨p.1.1 + 1 - 1, (Nat.sub_le _ 1).trans_lt hi1⟩ : Fin N) = p.1 from
        Fin.ext (Nat.add_sub_cancel _ 1),
      neumannCellCoord_succ h p.1 hi1, neumannCellCoord_pred h p.1 hi0]; ring
  have hx1 : vecFwdDiffX N h (avgCounterexample N h) p 1 =
      (vField (NumericalAnalysis.neumannCellCoord h p.1 + h) -
        vField (NumericalAnalysis.neumannCellCoord h p.1)) / h := by
    rw [vecFwdDiffX_apply, dite_eq_left hi1, avgCounterexample_comp1, avgCounterexample_comp1,
      neumannCellCoord_succ h p.1 hi1]
  have hx2 : vecFwdDiffX N h (avgCounterexample N h) p 2 = 0 := by
    rw [vecFwdDiffX_apply, dite_eq_left hi1, avgCounterexample_comp2, avgCounterexample_comp2,
      sub_self, zero_div]
  rw [literalAvgGradSq_apply, Fin.sum_univ_three, literalAvgGrad_apply]
  change vecSqNorm (vecFwdDiffX N h (avgCounterexample N h) p) +
      vecSqNorm (vecFwdDiffY N h (avgCounterexample N h) p) +
      vecSqNorm (vecFwdDiffZ N h (avgCounterexample N h) p) = _
  rw [hy, hz, vecSqNorm_zero, add_zero, add_zero, vecSqNorm_eq_sum, hx0, hx1, hx2]; ring

private lemma spatialDeriv_cellPoint_0 (N : ℕ) (p : Fin N × Fin N × Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    spatialDeriv (fun _ ↦ errataCounterexampleField) 0 (cellPoint h p) 0 =
      ![uDeriv (NumericalAnalysis.neumannCellCoord h p.1),
        vDeriv (NumericalAnalysis.neumannCellCoord h p.1), 0] := by
  intro h
  rw [spatialDeriv_x0 (cellPoint_mem_cubeDomain p),
    show cellPoint h p 0 = NumericalAnalysis.neumannCellCoord h p.1 by rw [cellPoint_apply]; rfl]

private lemma continuousGradSq_cellPoint_eq (N : ℕ) (p : Fin N × Fin N × Fin N) :
    let h : ℝ := 1 / (N : ℝ)
    continuousGradSq (fun _ ↦ errataCounterexampleField) 0 (cellPoint h p) =
      uDeriv (NumericalAnalysis.neumannCellCoord h p.1) ^ 2 +
        vDeriv (NumericalAnalysis.neumannCellCoord h p.1) ^ 2 := by
  intro h
  rw [continuousGradSq_apply, Fin.sum_univ_three,
    spatialDeriv_ne_x0 (cellPoint_mem_cubeDomain p) (j := 1) (by decide),
    spatialDeriv_ne_x0 (cellPoint_mem_cubeDomain p) (j := 2) (by decide),
    vecSqNorm_zero, add_zero, add_zero, spatialDeriv_cellPoint_0 N p, vecSqNorm_eq_sum]
  change uDeriv (NumericalAnalysis.neumannCellCoord h p.1) ^ 2 +
    vDeriv (NumericalAnalysis.neumannCellCoord h p.1) ^ 2 + 0 ^ 2 = _
  ring

end CounterexampleEvaluations

/-! ### 3. Quantitative Error Lower Bounds and Non-Second-Order Refutation -/

section CounterexampleBounds

private lemma theta_bounds_of_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    0 ≤ theta s ∧ theta s ≤ 3 / 16 ∧ 0 ≤ thetaDeriv s ∧ thetaDeriv s ≤ 3 / 2 := by
  dsimp [theta, thetaDeriv]; refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg s]

private lemma trig_bounds_of_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    |Real.sin (theta s)| ≤ 3 / 16 ∧ 9 / 10 ≤ Real.cos (theta s) ∧ Real.cos (theta s) ≤ 1 := by
  obtain ⟨hθ0, hθ1, _, _⟩ := theta_bounds_of_Icc hs0 hs1
  have hsin : |Real.sin (theta s)| ≤ 3 / 16 :=
    (Real.abs_sin_le_abs (x := theta s)).trans (by rw [abs_of_nonneg hθ0]; exact hθ1)
  have hsq : theta s ^ 2 ≤ (3 / 16) ^ 2 := by nlinarith
  exact ⟨hsin, by linarith [Real.one_sub_sq_div_two_le_cos (x := theta s)], Real.cos_le_one _⟩

private lemma v_bounds_of_Icc {s : ℝ} (hs0 : 1 / 10 ≤ s) (hs1 : s ≤ 1 / 4) :
    2 / 5 ≤ vDeriv s ∧ 2 ≤ vSecond s := by
  obtain ⟨hsin, hcos_lo, _⟩ := trig_bounds_of_Icc (by linarith) hs1
  have htd_lo : 9 / 20 ≤ thetaDeriv s := by dsimp [thetaDeriv]; nlinarith
  have htd_hi : thetaDeriv s ≤ 3 / 2 := (theta_bounds_of_Icc (by linarith) hs1).2.2.2
  have hts_lo : 3 ≤ thetaSecond s := by dsimp [thetaSecond]; linarith
  have hsin_le : Real.sin (theta s) ≤ 3 / 16 := (le_abs_self _).trans hsin
  have htd_sq : thetaDeriv s ^ 2 ≤ 9 / 4 := by nlinarith
  exact ⟨by dsimp [vDeriv]; nlinarith, by dsimp [vSecond]; nlinarith⟩

private lemma u_bounds_of_Icc {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 4) :
    |uDeriv s| ≤ 3 / 10 ∧ |uThird s| ≤ 36 := by
  obtain ⟨_, _, htd0, htd1⟩ := theta_bounds_of_Icc hs0 hs1
  obtain ⟨hsin, _, _⟩ := trig_bounds_of_Icc hs0 hs1
  have hcos : |Real.cos (theta s)| ≤ 1 := Real.abs_cos_le_one _
  have hts : |thetaSecond s| ≤ 6 := abs_le.mpr ⟨by dsimp [thetaSecond]; linarith, by
    dsimp [thetaSecond]; linarith⟩
  have hu1 : |uDeriv s| ≤ 3 / 10 := by
    rw [uDeriv, abs_mul, abs_neg, abs_of_nonneg htd0]; nlinarith
  have h1 : |Real.sin (theta s) * thetaDeriv s ^ 3| ≤ 3 / 16 * (3 / 2) ^ 3 := by
    rw [abs_mul, abs_pow, abs_of_nonneg htd0]
    exact mul_le_mul hsin (pow_le_pow_left₀ htd0 htd1 3) (by positivity) (by positivity)
  have h2 : |3 * Real.cos (theta s) * thetaDeriv s * thetaSecond s| ≤ 27 := by
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_nonneg htd0]
    calc 3 * |Real.cos (theta s)| * thetaDeriv s * |thetaSecond s|
        ≤ 3 * 1 * (3 / 2) * 6 := by gcongr
      _ = 27 := by norm_num
  have h3 : |Real.sin (theta s) * (-12)| ≤ 3 / 16 * 12 := by
    rw [abs_mul, show |(-12 : ℝ)| = 12 by norm_num]; linarith
  have htri : |uThird s| ≤ |Real.sin (theta s) * thetaDeriv s ^ 3| +
      |3 * Real.cos (theta s) * thetaDeriv s * thetaSecond s| + |Real.sin (theta s) * (-12)| :=
    (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  exact ⟨hu1, by linarith⟩

private lemma v_fwd_diff_sub_deriv_ge {x h : ℝ} (hh : 0 < h)
    (hx0 : 1 / 10 ≤ x) (hx1 : x + h ≤ 1 / 4) :
    h ≤ (vField (x + h) - vField x) / h - vDeriv x := by
  obtain ⟨ξ, hξ_mem, hξ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1)
    (x₀ := x) (x := x + h) (by linarith) (contDiff_vField.of_le le_top).contDiffOn
  have hid : ∀ k ≤ 1, iteratedDerivWithin k vField (Set.uIcc x (x + h)) x =
      iteratedDeriv k vField x := fun k _ ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by linarith))
      (contDiff_vField.contDiffAt.of_le le_top) Set.left_mem_uIcc
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hξ
  simp only [add_sub_cancel_left, smul_eq_mul, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, pow_zero, pow_one, inv_one, one_mul, mul_one, hid 0 (by omega),
    hid 1 (by omega), iteratedDeriv_zero, iteratedDeriv_v1] at hξ
  rw [show (1 + 1 : ℕ) = 2 from rfl, Nat.factorial_two, Nat.cast_ofNat, iteratedDeriv_v2] at hξ
  rw [Set.uIoo_of_le (by linarith)] at hξ_mem
  have hv2 := (v_bounds_of_Icc (s := ξ) (by linarith [hξ_mem.1]) (by linarith [hξ_mem.2])).2
  have herr : (vField (x + h) - vField x) / h - vDeriv x = (1 / 2 : ℝ) * vSecond ξ * h := by
    rw [show (vField (x + h) - vField x) / h - vDeriv x =
      (vField (x + h) - (vField x + h * vDeriv x)) / h by field_simp [hh.ne']; ring, hξ]
    field_simp [hh.ne']
  rw [herr]; nlinarith

private lemma u_centered_diff_err_le {x h : ℝ} (hh : 0 < h)
    (hx0 : 0 ≤ x - h) (hx1 : x + h ≤ 1 / 4) :
    |(uField (x + h) - uField (x - h)) / (2 * h) - uDeriv x| ≤ 6 * h ^ 2 := by
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (x₀ := x) (x := x + h) (by linarith) (contDiff_uField.of_le le_top).contDiffOn
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2)
    (x₀ := x) (x := x - h) (by linarith) (contDiff_uField.of_le le_top).contDiffOn
  have htay : ∀ {y : ℝ}, x ≠ y → taylorWithinEval uField 2 (Set.uIcc x y) x y =
      uField x + uDeriv x * (y - x) + (1 / 2 : ℝ) * uSecond x * (y - x) ^ 2 := fun {y} hxy ↦ by
    have hid : ∀ k ≤ 2, iteratedDerivWithin k uField (Set.uIcc x y) x =
        iteratedDeriv k uField x := fun k _ ↦
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
        (contDiff_uField.contDiffAt.of_le le_top) Set.left_mem_uIcc
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    simp only [smul_eq_mul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one, hid 0 (by omega), hid 1 (by omega),
      hid 2 (by omega), iteratedDeriv_zero, iteratedDeriv_u1, iteratedDeriv_u2]; ring
  rw [htay (by linarith), add_sub_cancel_left, Nat.factorial, iteratedDeriv_u3] at hξ₁
  rw [htay (by linarith), show x - h - x = -h by ring, Nat.factorial, iteratedDeriv_u3] at hξ₂
  rw [Set.uIoo_of_le (by linarith)] at hξ₁_mem
  rw [Set.uIoo_of_ge (by linarith)] at hξ₂_mem
  have hb1 := (u_bounds_of_Icc (s := ξ₁) (by linarith [hξ₁_mem.1]) (by linarith [hξ₁_mem.2])).2
  have hb2 := (u_bounds_of_Icc (s := ξ₂) (by linarith [hξ₂_mem.1]) (by linarith [hξ₂_mem.2])).2
  have herr : (uField (x + h) - uField (x - h)) / (2 * h) - uDeriv x =
      (uThird ξ₁ + uThird ξ₂) * h ^ 2 / 12 := by
    have hcomb : uField (x + h) - uField (x - h) - 2 * h * uDeriv x =
        (uField (x + h) - (uField x + uDeriv x * h + (1 / 2 : ℝ) * uSecond x * h ^ 2)) -
        (uField (x - h) - (uField x + uDeriv x * (-h) + (1 / 2 : ℝ) * uSecond x * (-h) ^ 2)) := by
      ring
    rw [hξ₁, hξ₂] at hcomb
    rw [show (uField (x + h) - uField (x - h)) / (2 * h) - uDeriv x =
      (uField (x + h) - uField (x - h) - 2 * h * uDeriv x) / (2 * h) by field_simp [hh.ne'],
      hcomb]
    field_simp [hh.ne']; ring
  rw [herr, abs_div, abs_mul, abs_of_nonneg (sq_nonneg h),
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((abs_add_le _ _).trans (add_le_add hb1 hb2)) (sq_nonneg h)) (by norm_num)).trans_eq (by ring)

private lemma cell_interval_bounds (N : ℕ) (hN : 32 ≤ N) :
    let h : ℝ := 1 / (N : ℝ)
    let x : ℝ := NumericalAnalysis.neumannCellCoord h
      (⟨N / 8, Nat.div_lt_self (Nat.lt_of_lt_of_le (by norm_num) hN) (by norm_num)⟩ : Fin N)
    0 < h ∧ h ≤ 1 / 32 ∧ 0 ≤ x - h ∧ 1 / 10 ≤ x ∧ x + h ≤ 1 / 4 := by
  intro h x
  have hN_real : (32 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hdiv_lo : (N : ℝ) - 7 ≤ 8 * ((N / 8 : ℕ) : ℝ) := by
    have hc : ((N - 7 : ℕ) : ℝ) ≤ ((8 * (N / 8) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rwa [Nat.cast_sub (by omega : 7 ≤ N), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hc
  have hdiv_hi : 8 * ((N / 8 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 8 * (N / 8) ≤ N)
  have hx_eq : x = (((N / 8 : ℕ) : ℝ) + 1 / 2) / (N : ℝ) := by dsimp [x, h]; ring
  refine ⟨div_pos zero_lt_one hN_pos, one_div_le_one_div_of_le (by norm_num) hN_real, ?_, ?_, ?_⟩
  · rw [show x - h = (((N / 8 : ℕ) : ℝ) - 1 / 2) / (N : ℝ) by rw [hx_eq]; dsimp [h]; ring]
    exact div_nonneg (by linarith) hN_pos.le
  · rw [hx_eq, le_div_iff₀ hN_pos]; linarith
  · rw [show x + h = (((N / 8 : ℕ) : ℝ) + 3 / 2) / (N : ℝ) by rw [hx_eq]; dsimp [h]; ring,
      div_le_iff₀ hN_pos]; linarith

/-- For every `N ≥ 32`, the `(0, 1)` entry of `literalAvgGrad` at the interior cell
`p = (⟨N / 8, _⟩, ⟨1, _⟩, ⟨1, _⟩)` differs from the exact partial derivative `∂_x v` by at least
`1 / N`. -/
theorem literalAvgGrad_counterexample_linear_order (N : ℕ) (hN : 32 ≤ N) :
    let h : ℝ := 1 / (N : ℝ)
    let p : Fin N × Fin N × Fin N := (⟨N / 8, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
    (1 : ℝ) / (N : ℝ) ≤
      |literalAvgGrad N h (interpVec h errataCounterexampleField) p 0 1 -
        spatialDeriv (fun _ ↦ errataCounterexampleField) 0 (cellPoint h p) 0 1| := by
  intro h p
  obtain ⟨hh_pos, _, _, hx_lo, hx_hi⟩ := cell_interval_bounds N hN
  rw [literalAvgGrad_01_eq N h p (by dsimp [p]; omega), spatialDeriv_cellPoint_0 N p]
  change (1 : ℝ) / (N : ℝ) ≤
    |(vField (NumericalAnalysis.neumannCellCoord h p.1 + h) -
      vField (NumericalAnalysis.neumannCellCoord h p.1)) / h -
      vDeriv (NumericalAnalysis.neumannCellCoord h p.1)|
  exact (le_of_eq rfl).trans ((v_fwd_diff_sub_deriv_ge hh_pos hx_lo hx_hi).trans (le_abs_self _))

/-- For every `N ≥ 32`, `literalAvgGradSq` at `p = (⟨N / 8, _⟩, ⟨1, _⟩, ⟨1, _⟩)` differs from
`continuousGradSq` by at least `(1 / 2) / N`. -/
theorem literalAvgGradSq_counterexample_linear_order (N : ℕ) (hN : 32 ≤ N) :
    let h : ℝ := 1 / (N : ℝ)
    let p : Fin N × Fin N × Fin N := (⟨N / 8, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
    (1 / 2 : ℝ) / (N : ℝ) ≤
      |literalAvgGradSq N h (interpVec h errataCounterexampleField) p -
        continuousGradSq (fun _ ↦ errataCounterexampleField) 0 (cellPoint h p)| := by
  intro h p
  obtain ⟨hh_pos, hh_le, hxm_ge, hx_lo, hxp_le⟩ := cell_interval_bounds N hN
  let x := NumericalAnalysis.neumannCellCoord h p.1
  let A := (uField (x + h) - uField (x - h)) / (2 * h)
  let a := uDeriv x
  let B := (vField (x + h) - vField x) / h
  let b := vDeriv x
  change 0 ≤ x - h at hxm_ge; change 1 / 10 ≤ x at hx_lo; change x + h ≤ 1 / 4 at hxp_le
  rw [literalAvgGradSq_eq N h p (by dsimp [p]; omega) (by dsimp [p]; omega),
    continuousGradSq_cellPoint_eq N p]
  have hB_diff : h ≤ B - b := v_fwd_diff_sub_deriv_ge hh_pos hx_lo hxp_le
  have hb_lo : 2 / 5 ≤ b := (v_bounds_of_Icc (s := x) hx_lo (by linarith)).1
  have hB_sq : (4 / 5 : ℝ) * h ≤ B ^ 2 - b ^ 2 := by
    rw [show B ^ 2 - b ^ 2 = (B - b) * (B + b) by ring]; nlinarith
  have hA_diff : |A - a| ≤ 6 * h ^ 2 := u_centered_diff_err_le hh_pos hxm_ge hxp_le
  obtain ⟨η, hη_mem, hη_eq⟩ := exists_hasDerivAt_eq_slope uField uDeriv
    (by linarith : x - h < x + h) (fun s _ ↦ (hasDerivAt_uField s).continuousAt.continuousWithinAt)
    (fun s _ ↦ hasDerivAt_uField s)
  have hA_bd : |A| ≤ 3 / 10 := by
    rw [show A = uDeriv η by dsimp [A]; rw [show 2 * h = (x + h) - (x - h) by ring, ← hη_eq]]
    exact (u_bounds_of_Icc (s := η) (by linarith [hη_mem.1]) (by linarith [hη_mem.2])).1
  have ha_bd : |a| ≤ 3 / 10 := (u_bounds_of_Icc (s := x) (by linarith) (by linarith)).1
  have hA_sum : |A + a| ≤ 3 / 5 :=
    (abs_add_le A a).trans (add_le_add hA_bd ha_bd) |>.trans_eq (by norm_num)
  have hA_sq : |A ^ 2 - a ^ 2| ≤ (18 / 5 : ℝ) * h ^ 2 := by
    rw [show A ^ 2 - a ^ 2 = (A - a) * (A + a) by ring, abs_mul]
    exact (mul_le_mul hA_diff hA_sum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hA_lo := (abs_le.mp (hA_sq.trans (by nlinarith : (18 / 5 : ℝ) * h ^ 2 ≤ (9 / 80 : ℝ) * h))).1
  have htot : (1 / 2 : ℝ) * h ≤ (A ^ 2 + B ^ 2) - (a ^ 2 + b ^ 2) := by
    linarith [show (A ^ 2 + B ^ 2) - (a ^ 2 + b ^ 2) = (B ^ 2 - b ^ 2) + (A ^ 2 - a ^ 2) by ring]
  calc (1 / 2 : ℝ) / (N : ℝ) = (1 / 2 : ℝ) * h := by dsimp [h]; ring
    _ ≤ (A ^ 2 + B ^ 2) - (a ^ 2 + b ^ 2) := htot
    _ ≤ |(A ^ 2 + B ^ 2) - (a ^ 2 + b ^ 2)| := le_abs_self _

/-- `literalAvgGradSq` fails to achieve uniform second-order `O(h^2)` spatial accuracy on smooth
homogeneous-Neumann unit-sphere fields. -/
theorem literalAvgGradSq_not_second_order :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ p : Fin N × Fin N × Fin N,
      |literalAvgGradSq N (1 / (N : ℝ)) (interpVec (1 / (N : ℝ)) errataCounterexampleField) p -
          continuousGradSq (fun _ ↦ errataCounterexampleField) 0
            (cellPoint (1 / (N : ℝ)) p)| ≤
        C * (1 / (N : ℝ)) ^ 2 := by
  rintro ⟨C, hC⟩
  let N : ℕ := max 32 (Nat.ceil (2 * C) + 1)
  have hN32 : 32 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let p : Fin N × Fin N × Fin N := (⟨N / 8, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩)
  have hle : (1 / 2 : ℝ) / (N : ℝ) ≤ C * (1 / (N : ℝ)) ^ 2 :=
    (literalAvgGradSq_counterexample_linear_order N hN32).trans (hC N (by omega) p)
  have hmul : (N : ℝ) ≤ 2 * C := by
    have h2 := mul_le_mul_of_nonneg_left hle (sq_nonneg (N : ℝ))
    rw [show (N : ℝ) ^ 2 * ((1 / 2 : ℝ) / (N : ℝ)) = (N : ℝ) / 2 by field_simp [hN_pos.ne'],
      show (N : ℝ) ^ 2 * (C * (1 / (N : ℝ)) ^ 2) = C by field_simp [hN_pos.ne']] at h2
    linarith
  have h2 : (Nat.ceil (2 * C) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (le_max_right 32 _ : _ ≤ N)
  linarith [Nat.le_ceil (2 * C)]

end CounterexampleBounds

end Papers.arxiv_2111_07537
