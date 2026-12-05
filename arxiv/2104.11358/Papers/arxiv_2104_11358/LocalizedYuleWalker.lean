module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Motta, "Joint Mean-Vector and
   Var-Matrix estimation for Locally Stationary VAR(1) processes", arXiv:2104.11358 (v1),
   https://arxiv.org/abs/2104.11358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_11358.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Localized Yule–Walker Identities and Taylor Approximation Bounds

This module formalizes Section 2 (``) and the Taylor remainder bounds in
Appendices A and B of Motta (`arXiv:2104.11358v1`).

## Main declarations

* `Papers.arxiv_2104_11358.floor_grid_sub_nonneg` and
  `Papers.arxiv_2104_11358.abs_floor_grid_sub_lt`: uniform `1 / T` grid approximation bound
  `|⌊u₀ T⌋ / T - u₀| < 1 / T` for `u₀ ∈ (0, 1)`.
* `Papers.arxiv_2104_11358.norm_sub_le_of_hasDerivAt_bound`: first-order mean-value bound
  `‖f x - f u‖ ≤ M * |x - u|` on `(0, 1)` when `‖f'‖ ≤ M`.
* `Papers.arxiv_2104_11358.norm_taylor_first_remainder_le`: second-order Taylor remainder bound
  `‖f x - (f u + (x - u) • f' u)‖ ≤ (M₂ / 2) * (x - u) ^ 2` on `(0, 1)` when `‖f''‖ ≤ M₂`.
* `Papers.arxiv_2104_11358.localized_yule_walker_sum_eq`,
  `Papers.arxiv_2104_11358.localized_yule_walker_perturbation_eq`, and
  `Papers.arxiv_2104_11358.ywMatrixEst_eq_sum_mul_inv`: localized Yule–Walker equations and
  equivalence between the sum form (``) and matrix form (``) of `Â(u)`.

## Source correspondence

* Section 2, Equation (``) and unnumbered displays on lines 155–206:
  `Papers.arxiv_2104_11358.abs_floor_grid_sub_lt`,
  `Papers.arxiv_2104_11358.norm_sub_le_of_hasDerivAt_bound`,
  `Papers.arxiv_2104_11358.localized_yule_walker_sum_eq`,
  `Papers.arxiv_2104_11358.localized_yule_walker_perturbation_eq`.
* Section 2, Equations (``) and (``):
  `Papers.arxiv_2104_11358.ywMatrixEst_eq_sum_mul_inv`.
* Appendices A and B, Taylor remainder bounds (`app.tex`, lines 14–17 and 185–188):
  `Papers.arxiv_2104_11358.norm_sub_le_of_hasDerivAt_bound`,
  `Papers.arxiv_2104_11358.norm_taylor_first_remainder_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_11358

open scoped Matrix

section GridAndTaylorBounds

/-- For `T > 0` and `u₀ ∈ (0, 1)`, the grid point `t₀ = ⌊u₀ T⌋` satisfies `0 ≤ u₀ - t₀ / T`. -/
theorem floor_grid_sub_nonneg {T : ℕ} (hT : 0 < T) {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ u₀ - (Nat.floor (u₀ * (T : ℝ)) : ℝ) / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hprod : 0 ≤ u₀ * (T : ℝ) := mul_nonneg hu₀.1.le hTpos.le
  have hfl : (Nat.floor (u₀ * (T : ℝ)) : ℝ) ≤ u₀ * (T : ℝ) := Nat.floor_le hprod
  rw [sub_nonneg, div_le_iff₀ hTpos]
  exact hfl

/-- Uniform `1 / T` grid approximation bound `|⌊u₀ T⌋ / T - u₀| < 1 / T` for `u₀ ∈ (0, 1)`
and `T > 0`. -/
theorem abs_floor_grid_sub_lt {T : ℕ} (hT : 0 < T) {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (0 : ℝ) 1) :
    |(Nat.floor (u₀ * (T : ℝ)) : ℝ) / (T : ℝ) - u₀| < 1 / (T : ℝ) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hprod : 0 ≤ u₀ * (T : ℝ) := mul_nonneg hu₀.1.le hTpos.le
  have hlt_succ : u₀ * (T : ℝ) < (Nat.floor (u₀ * (T : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_sub_comm, abs_of_nonneg (floor_grid_sub_nonneg hT hu₀), sub_lt_iff_lt_add,
    ← add_div, lt_div_iff₀ hTpos]
  linarith

/-- First-order mean-value bound on `(0, 1)`: if `f : ℝ → E` has derivative `f' x` with
`‖f' x‖ ≤ M` for all `x ∈ (0, 1)`, then `‖f x - f u‖ ≤ M * |x - u|` for all `x, u ∈ (0, 1)`. -/
theorem norm_sub_le_of_hasDerivAt_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {M : ℝ}
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hM : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ‖f' x‖ ≤ M)
    {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖f x - f u‖ ≤ M * |x - u| := by
  have hconv : Convex ℝ (Set.Ioo (0 : ℝ) 1) := convex_Ioo 0 1
  have hd : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt f (f' y) (Set.Ioo (0 : ℝ) 1) y :=
    fun y hy ↦ (hf y hy).hasDerivWithinAt
  simpa only [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hM hu hx

/-- Second-order Taylor remainder bound on `(0, 1)`: if `f` is twice differentiable on `(0, 1)`
with `‖f'' x‖ ≤ M₂` on `(0, 1)`, then `‖f x - (f u + (x - u) • f' u)‖ ≤ (M₂ / 2) * (x - u) ^ 2`
for all `x, u ∈ (0, 1)`. -/
theorem norm_taylor_first_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' f'' : ℝ → E} {M₂ : ℝ}
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f' (f'' x) x)
    (hM₂ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ‖f'' x‖ ≤ M₂)
    {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ‖f x - (f u + (x - u) • f' u)‖ ≤ (M₂ / 2) * (x - u) ^ 2 := by
  have hM₂_nonneg : 0 ≤ M₂ := le_trans (norm_nonneg (f'' u)) (hM₂ u hu)
  set g : ℝ → E := fun y ↦ f y - (f u + (y - u) • f' u)
  change ‖g x‖ ≤ (M₂ / 2) * (x - u) ^ 2
  by_cases hgx : g x = 0
  · rw [hgx, norm_zero]
    exact mul_nonneg (by positivity) (sq_nonneg _)
  · obtain ⟨L, hLnorm, hLgx⟩ := exists_dual_vector ℝ (g x) (mt norm_eq_zero.mp hgx)
    have hL_le : ∀ v : E, L v ≤ ‖v‖ := fun v ↦
      le_trans (le_abs_self _) (by simpa [hLnorm] using L.le_opNorm v)
    set φ : ℝ → ℝ := fun y ↦ L (g y) - (M₂ / 2) * (y - u) ^ 2
    have hφ_deriv : ∀ y ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt φ (L (f' y - f' u) - M₂ * (y - u)) y := by
      intro y hy
      have hg_deriv : HasDerivAt g (f' y - f' u) y := by
        have h1 : HasDerivAt (fun z : ℝ ↦ (z - u) • f' u) ((1 : ℝ) • f' u) y :=
          ((hasDerivAt_id y).sub_const u).smul_const (f' u)
        rw [one_smul] at h1
        exact (hf y hy).sub (h1.const_add (f u))
      have hquad : HasDerivAt (fun z : ℝ ↦ (M₂ / 2) * (z - u) ^ 2) (M₂ * (y - u)) y := by
        have hlin : HasDerivAt (fun z : ℝ ↦ z - u) 1 y := by
          simpa using (hasDerivAt_id y).sub_const u
        have hsq : HasDerivAt (fun z : ℝ ↦ (z - u) ^ 2) (2 * (y - u)) y := by
          convert hlin.mul hlin using 1
          · ext z
            simp only [Pi.mul_apply]
            ring
          · ring
        convert hsq.const_mul (M₂ / 2) using 1
        ring
      convert (L.hasFDerivAt.comp y hg_deriv.hasFDerivAt).hasDerivAt.sub hquad using 1
      · rfl
      · simp
    have hφ_u : φ u = 0 := by simp [φ, g]
    have hφ_x_le : φ x ≤ 0 := by
      rcases le_total u x with hux | hxu
      · have hsub : Set.Icc u x ⊆ Set.Ioo (0 : ℝ) 1 :=
          Set.Icc_subset_Ioo hu.1 hx.2
        have hanti : AntitoneOn φ (Set.Icc u x) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc u x)
            (fun y hy ↦ (hφ_deriv y (hsub hy)).continuousAt.continuousWithinAt)
            (fun y hy ↦
              (hφ_deriv y (interior_subset.trans hsub hy)).differentiableAt.differentiableWithinAt)
            fun y hy ↦ ?_
          have hy' := interior_subset.trans hsub hy
          have hyu : u ≤ y := (interior_subset hy).1
          rw [(hφ_deriv y hy').deriv, sub_nonpos]
          calc L (f' y - f' u) ≤ ‖f' y - f' u‖ := hL_le _
            _ ≤ M₂ * |y - u| := norm_sub_le_of_hasDerivAt_bound hf' hM₂ hy' hu
            _ = M₂ * (y - u) := by rw [abs_of_nonneg (sub_nonneg.mpr hyu)]
        simpa [hφ_u] using hanti ⟨le_rfl, hux⟩ ⟨hux, le_rfl⟩ hux
      · have hsub : Set.Icc x u ⊆ Set.Ioo (0 : ℝ) 1 :=
          Set.Icc_subset_Ioo hx.1 hu.2
        have hmono : MonotoneOn φ (Set.Icc x u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc x u)
            (fun y hy ↦ (hφ_deriv y (hsub hy)).continuousAt.continuousWithinAt)
            (fun y hy ↦
              (hφ_deriv y (interior_subset.trans hsub hy)).differentiableAt.differentiableWithinAt)
            fun y hy ↦ ?_
          have hy' := interior_subset.trans hsub hy
          have hyu : y ≤ u := (interior_subset hy).2
          rw [(hφ_deriv y hy').deriv, sub_nonneg]
          have hbound : -L (f' y - f' u) ≤ M₂ * (u - y) := by
            calc -L (f' y - f' u) = L (f' u - f' y) := by rw [← map_neg, neg_sub]
              _ ≤ ‖f' u - f' y‖ := hL_le _
              _ ≤ M₂ * |u - y| := norm_sub_le_of_hasDerivAt_bound hf' hM₂ hu hy'
              _ = M₂ * (u - y) := by rw [abs_of_nonneg (sub_nonneg.mpr hyu)]
          linarith
        simpa [hφ_u] using hmono ⟨le_rfl, hxu⟩ ⟨hxu, le_rfl⟩ hxu
    have hre : L (g x) ≤ (M₂ / 2) * (x - u) ^ 2 := sub_nonpos.mp hφ_x_le
    have hcast : ((L (g x) : ℝ)) = (‖g x‖ : ℝ) := by
      exact_mod_cast hLgx
    linarith

end GridAndTaylorBounds

section LocalizedYuleWalker

/-- Outer-product identity for a matrix-vector product `(A *ᵥ x + e) yᵀ = A (x yᵀ) + e yᵀ`. -/
theorem vecMulVec_mulVec_add {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ)
    (x e y : Fin r → ℝ) :
    Matrix.vecMulVec (A *ᵥ x + e) y =
      A * Matrix.vecMulVec x y + Matrix.vecMulVec e y := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.add_apply, Matrix.mul_apply, add_mul, Finset.sum_mul, mul_assoc]

/-- Localized Yule–Walker moment identity for a zero-mean `LS-VAR(1)` process (``). -/
theorem localized_yule_walker_sum_eq {T r : ℕ}
    {X : Fin (T + 1) → Fin r → ℝ} {A : ℝ → Matrix (Fin r) (Fin r) ℝ} {ε : Fin T → Fin r → ℝ}
    (hX : IsZeroMeanLSVAR1 X A ε) (K : ℝ → ℝ) (h u : ℝ) :
    (∑ t : Fin T,
      scaledKernel K h (rescaledTime T t - u) • Matrix.vecMulVec (X t.succ) (X t.castSucc)) =
      (∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) •
          (A (rescaledTime T t) * Matrix.vecMulVec (X t.castSucc) (X t.castSucc))) +
      (∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) • Matrix.vecMulVec (ε t) (X t.castSucc)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [(isZeroMeanLSVAR1_iff.mp hX).2 t, vecMulVec_mulVec_add, smul_add]

/-- Perturbation decomposition around `A(u)` in the localized Yule–Walker equation. -/
theorem localized_yule_walker_perturbation_eq {T r : ℕ}
    (X : Fin (T + 1) → Fin r → ℝ) (A : ℝ → Matrix (Fin r) (Fin r) ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    (∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) •
          (A (rescaledTime T t) * Matrix.vecMulVec (X t.castSucc) (X t.castSucc))) -
      A u * (∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) •
          Matrix.vecMulVec (X t.castSucc) (X t.castSucc)) =
      ∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) •
          ((A (rescaledTime T t) - A u) * Matrix.vecMulVec (X t.castSucc) (X t.castSucc)) := by
  rw [Matrix.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_smul, ← smul_sub, Matrix.sub_mul]

/-- Equivalence between the cross-product sum form (``) and the weighted design
matrix form (``) of the localized Yule–Walker estimator `Â(u)`. -/
theorem ywMatrixEst_eq_sum_mul_inv {T r : ℕ} (X : Fin (T + 1) → Fin r → ℝ)
    (K : ℝ → ℝ) (h u : ℝ) :
    ywMatrixEst X K h u =
      (∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) • Matrix.vecMulVec (X t.succ) (X t.castSucc)) *
      (∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) •
          Matrix.vecMulVec (X t.castSucc) (X t.castSucc))⁻¹ := by
  have h1 : (leadDesignMatrix X)ᵀ * kernelWeightDiag T K h u * lagDesignMatrix X =
      ∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) • Matrix.vecMulVec (X t.succ) (X t.castSucc) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, leadDesignMatrix_apply,
      lagDesignMatrix_apply, kernelWeightDiag_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  have h0 : (lagDesignMatrix X)ᵀ * kernelWeightDiag T K h u * lagDesignMatrix X =
      ∑ t : Fin T,
        scaledKernel K h (rescaledTime T t - u) •
          Matrix.vecMulVec (X t.castSucc) (X t.castSucc) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, lagDesignMatrix_apply,
      kernelWeightDiag_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [ywMatrixEst_def, h1, h0]

end LocalizedYuleWalker

end Papers.arxiv_2104_11358
