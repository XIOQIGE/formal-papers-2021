/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "Smoothing Proximal Gradient
   Methods for Nonsmooth Sparsity Constrained Optimization: Optimality Conditions and Global
   Convergence", arXiv:2104.13782 (v5), https://arxiv.org/abs/2104.13782. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13782.Defs
public import Papers.arxiv_2104_13782.SmoothAnalysis

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Trajectory Residual, Proximal Drift, and Strong-Convexity Bounds for `arxiv-2104.13782`

Formalizes the smoothed-to-penalized gradient identity (`eq:relation`), shared proximal
`y`-update residual bounds (`Lemma 4.1`), proximal parameter-Lipschitz continuity and diminishing
drift summability, and the negative-`\ell_2` strong-convexity bound (`Lemma 4.2`) from Ganzhao
Yuan (`arXiv:2104.13782v5`, `main.tex:803-885, 1382-1535`), proved under standard Lean axioms.

## Main declarations

* `gradErr`, `smoothedGrad_eq_penalizedSmoothGrad_add_gradErr`, `psiTerm`, `psiTerm_nonneg`,
  `upsilonTerm`, `upsilonConst`.
* `lemma_first_bound_a`, `lemma_first_bound_b`, `lemma_first_bound_c_general`,
  `lemma_first_bound_c_const`, `lemma_first_bound_c_diminishing`, `lemma_first_bound_d`,
  `lemma_first_bound_e`, `lemma_first_bound_e_ereal`, `lemma_first_bound_f_const`,
  `lemma_first_bound_f_diminishing`.
* `prox_mu_lip`, `sum_psi_add_prox_drift_diminishing`.
* `norm_sub_globalSparseMin_le`, `lemma_bound_negative_l2_a`, `lemma_bound_negative_l2_b`,
  `lemma_bound_negative_l2_c`.
-/

public section
noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2104_13782

section DefinitionsAndRelations

variable {m n : ℕ}

/-- Gradient mismatch `\varepsilon^t = (1/\mu^{t-1} - 1/\mu^t) A^\top (Ax^t - b - y^t)`
between `smoothedGrad` at `μ (t - 1)` and `penalizedSmoothGrad` at `μ t` (`eq:relation`,
`main.tex:808`). -/
@[expose] def gradErr (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (1 / μ (t - 1) - 1 / μ t) • A.adjoint (A (x t) - b - y t)

/-- Definitional unfolding of `gradErr`. -/
theorem gradErr_def (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    gradErr A b μ x y t = (1 / μ (t - 1) - 1 / μ t) • A.adjoint (A (x t) - b - y t) := rfl

@[simp]
theorem gradErr_apply (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (μ : ℕ → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (t : ℕ) :
    gradErr A b μ x y t = (1 / μ (t - 1) - 1 / μ t) • A.adjoint (A (x t) - b - y t) := rfl

/-- Gradient identity (`eq:relation`, `main.tex:808`): along any `IsProxYSeq` and for `1 ≤ t`,
`smoothedGrad gradF h A b (μ (t - 1)) (x t) =
  penalizedSmoothGrad gradF A b (y t) (μ t) (x t) + gradErr A b μ x y t`. -/
theorem smoothedGrad_eq_penalizedSmoothGrad_add_gradErr
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : EuclideanSpace ℝ (Fin m) → ℝ}
    {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
    {b : EuclideanSpace ℝ (Fin m)} {μ : ℕ → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}
    (hy : IsProxYSeq h A b μ x y) {t : ℕ} (ht : 1 ≤ t) :
    smoothedGrad gradF h A b (μ (t - 1)) (x t) =
      penalizedSmoothGrad gradF A b (y t) (μ t) (x t) + gradErr A b μ x y t := by
  rw [smoothedGrad_apply, ← hy.y_eq t ht, penalizedSmoothGrad_apply, gradErr_apply, add_assoc,
    ← add_smul, add_sub_cancel]

/-- Penalty-schedule error term
`\Psi^t = \frac{L_h^2}{2}\left(\frac{(\mu^{t-1})^2}{\mu^t} - \mu^{t-1}\right)`
(`main.tex:840`). -/
@[expose] def psiTerm (L_h : ℝ) (μ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (L_h ^ 2 / 2) * (μ (t - 1) ^ 2 / μ t - μ (t - 1))

/-- Definitional unfolding of `psiTerm`. -/
theorem psiTerm_def (L_h : ℝ) (μ : ℕ → ℝ) (t : ℕ) :
    psiTerm L_h μ t = (L_h ^ 2 / 2) * (μ (t - 1) ^ 2 / μ t - μ (t - 1)) := rfl

@[simp]
theorem psiTerm_apply (L_h : ℝ) (μ : ℕ → ℝ) (t : ℕ) :
    psiTerm L_h μ t = (L_h ^ 2 / 2) * (μ (t - 1) ^ 2 / μ t - μ (t - 1)) := rfl

/-- Nonnegativity of `psiTerm` whenever `0 < μ t ≤ μ (t - 1)`. -/
theorem psiTerm_nonneg (L_h : ℝ) {μ : ℕ → ℝ} {t : ℕ}
    (hμ_pos : 0 < μ t) (hμ_le : μ t ≤ μ (t - 1)) : 0 ≤ psiTerm L_h μ t := by
  have hprev : 0 < μ (t - 1) := lt_of_lt_of_le hμ_pos hμ_le
  have hdiff : 0 ≤ μ (t - 1) ^ 2 / μ t - μ (t - 1) := by
    rw [sub_nonneg, le_div_iff₀ hμ_pos]
    nlinarith
  exact mul_nonneg (by positivity) hdiff

/-- Error term `\Upsilon^t` in `Lemma 4.2` (`main.tex:870`). -/
@[expose] def upsilonTerm (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (L_f L_h V_s : ℝ) (μ : ℕ → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) : ℝ :=
  reducedObj f h A b xBar - reducedObj f h A b (x t) + (μ (t - 1) * L_h ^ 2) / 2 +
    (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖ * (μ (t - 1) / μ t - 1)

/-- Definitional unfolding of `upsilonTerm`. -/
theorem upsilonTerm_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (L_f L_h V_s : ℝ) (μ : ℕ → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    upsilonTerm f h A b L_f L_h V_s μ xBar x t =
      reducedObj f h A b xBar - reducedObj f h A b (x t) + (μ (t - 1) * L_h ^ 2) / 2 +
        (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖ * (μ (t - 1) / μ t - 1) := rfl

@[simp]
theorem upsilonTerm_apply (f : EuclideanSpace ℝ (Fin n) → ℝ) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (L_f L_h V_s : ℝ) (μ : ℕ → ℝ)
    (xBar : EuclideanSpace ℝ (Fin n)) (x : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    upsilonTerm f h A b L_f L_h V_s μ xBar x t =
      reducedObj f h A b xBar - reducedObj f h A b (x t) + (μ (t - 1) * L_h ^ 2) / 2 +
        (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖ * (μ (t - 1) / μ t - 1) := rfl

/-- Logarithmic-rate constant `C_\Upsilon` in `Lemma 4.2(c)` (`main.tex:874`). -/
@[expose] def upsilonConst (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (L_f L_h V_s η : ℝ) : ℝ :=
  η * L_h ^ 2 / 2 + (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖

/-- Definitional unfolding of `upsilonConst`. -/
theorem upsilonConst_def (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (L_f L_h V_s η : ℝ) :
    upsilonConst A L_f L_h V_s η =
      η * L_h ^ 2 / 2 + (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖ := rfl

@[simp]
theorem upsilonConst_apply (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (L_f L_h V_s η : ℝ) :
    upsilonConst A L_f L_h V_s η =
      η * L_h ^ 2 / 2 + (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖ := rfl

end DefinitionsAndRelations

section LemmaFirstBound

variable {m n s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {b : EuclideanSpace ℝ (Fin m)} {L_h V_s M_s A_s : ℝ} {μ : ℕ → ℝ}
  {x : ℕ → EuclideanSpace ℝ (Fin n)} {y : ℕ → EuclideanSpace ℝ (Fin m)}

/-- **Lemma 4.1(a)** (`lemma:first:bound`, `main.tex:823`):
`‖A x^t - y^t - b‖ ≤ L_h * μ^{t-1}` for all `t ≥ 1`. -/
theorem lemma_first_bound_a (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hy : IsProxYSeq h A b μ x y) :
    ∀ t, 1 ≤ t → ‖A (x t) - y t - b‖ ≤ L_h * μ (t - 1) := fun t ht ↦ by
  have hp := hy.mu_pos (t - 1)
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe _)
    hA.convex_epigraph_h hA.lsc_h (Real.toNNReal_pos.mpr hp) (A (x t) - b)
  rw [← moreauProx_def, ← hy.y_eq t ht, Real.coe_toNNReal _ hp.le] at hsub
  have hv := hA.norm_le_of_mem_subdiff_h hsub
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), inv_mul_le_iff₀ hp, mul_comm] at hv
  simpa only [sub_right_comm] using hv

/-- **Lemma 4.1(b)** (`lemma:first:bound`, `main.tex:825`):
`‖y^{t+1} - y^t‖ ≤ ‖A‖ * ‖x^{t+1} - x^t‖ + 2 * L_h * μ^{t-1}` for all `t ≥ 1`. -/
theorem lemma_first_bound_b (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hy : IsProxYSeq h A b μ x y) :
    ∀ t, 1 ≤ t → ‖y (t + 1) - y t‖ ≤ ‖A‖ * ‖x (t + 1) - x t‖ + 2 * L_h * μ (t - 1) :=
  fun t ht ↦ by
    have htri : ‖y (t + 1) - y t‖ ≤
        ‖A (x (t + 1) - x t)‖ + ‖A (x t) - y t - b‖ + ‖A (x (t + 1)) - y (t + 1) - b‖ := by
      rw [show y (t + 1) - y t = A (x (t + 1) - x t) + (A (x t) - y t - b) -
        (A (x (t + 1)) - y (t + 1) - b) by rw [map_sub]; abel]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have h1 := lemma_first_bound_a hA hy t ht
    have h2 := lemma_first_bound_a hA hy (t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h2
    linarith [A.le_opNorm (x (t + 1) - x t),
      mul_le_mul_of_nonneg_left (hy.mu_le_prev t) hA.Lh_nonneg]

/-- **Lemma 4.1(c)** general ratio bound (`lemma:first:bound`, `main.tex:827, 1409`):
if `‖∇f(x^t)‖ ≤ L_f` and `1 ≤ t`, then
`‖∇_x \mathcal{R}(x^t, y^t; μ^t)‖ ≤ L_f + (μ^{t-1} / μ^t) * L_h * ‖A‖`. -/
theorem lemma_first_bound_c_general (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hy : IsProxYSeq h A b μ x y) {L_f : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hgrad : ‖gradF (x t)‖ ≤ L_f) :
    ‖penalizedSmoothGrad gradF A b (y t) (μ t) (x t)‖ ≤
      L_f + (μ (t - 1) / μ t) * L_h * ‖A‖ := by
  have hμ := hy.mu_pos t
  rw [penalizedSmoothGrad_apply]
  have h1 : ‖(1 / μ t) • A.adjoint (A (x t) - b - y t)‖ ≤
      (1 / μ t) * (‖A‖ * ‖A (x t) - y t - b‖) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity),
      ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A, sub_right_comm (A (x t))]
    exact mul_le_mul_of_nonneg_left (A.adjoint.le_opNorm _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (lemma_first_bound_a hA hy t ht) (norm_nonneg A))
    (by positivity : 0 ≤ 1 / μ t)
  have h3 : (1 / μ t) * (‖A‖ * (L_h * μ (t - 1))) = (μ (t - 1) / μ t) * L_h * ‖A‖ := by ring
  exact (norm_add_le _ _).trans (add_le_add hgrad (h1.trans (h2.trans_eq h3)))

/-- **Lemma 4.1(c)** constant stepsize (`lemma:first:bound`, `main.tex:829`):
when `μ^t = μ̄`, `‖r^t‖ ≤ compositeLipConst L_f L_h A`. -/
theorem lemma_first_bound_c_const (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hy : IsProxYSeq h A b μ x y) {μBar L_f : ℝ} (hμBar : 0 < μBar)
    (hμ : ∀ t, μ t = μBar) {t : ℕ} (ht : 1 ≤ t) (hgrad : ‖gradF (x t)‖ ≤ L_f) :
    ‖penalizedSmoothGrad gradF A b (y t) (μ t) (x t)‖ ≤ compositeLipConst L_f L_h A := by
  have hc := lemma_first_bound_c_general hA hy ht hgrad
  have hrat : μ (t - 1) / μ t = 1 := by rw [hμ (t - 1), hμ t, div_self hμBar.ne']
  rwa [hrat, one_mul, ← compositeLipConst_def] at hc

/-- **Lemma 4.1(c)** diminishing stepsize (`lemma:first:bound`, `main.tex:830`):
when `μ^t = η / (t + t₀)` (`0 < η`, `1 ≤ t₀`), `‖r^t‖ ≤ dimCompositeLipConst L_f L_h t₀ A`. -/
theorem lemma_first_bound_c_diminishing
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hy : IsProxYSeq h A b μ x y) {η t₀ L_f : ℝ} (hη : 0 < η) (ht₀ : 1 ≤ t₀)
    (hμ : ∀ t : ℕ, μ t = η / ((t : ℝ) + t₀)) {t : ℕ} (ht : 1 ≤ t)
    (hgrad : ‖gradF (x t)‖ ≤ L_f) :
    ‖penalizedSmoothGrad gradF A b (y t) (μ t) (x t)‖ ≤ dimCompositeLipConst L_f L_h t₀ A := by
  have hgen := lemma_first_bound_c_general hA hy ht hgrad
  have hden : (0 : ℝ) < (t : ℝ) - 1 + t₀ := by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
    linarith
  have hrat : μ (t - 1) / μ t = ((t : ℝ) + t₀) / ((t : ℝ) - 1 + t₀) := by
    rw [hμ (t - 1), hμ t, Nat.cast_pred ht]
    field_simp [hη.ne']
  have hle : μ (t - 1) / μ t ≤ (t₀ + 1) / t₀ := by
    rw [hrat, div_le_div_iff₀ hden (by linarith)]
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hle (mul_nonneg hA.Lh_nonneg (norm_nonneg A))
  rw [dimCompositeLipConst_def]
  linarith [hgen]

/-- **Lemma 4.1(d)** (`lemma:first:bound`, `main.tex:836`):
`‖gradErr A b μ x y t‖ ≤ (μ^{t-1} / μ^t - 1) * ‖A‖ * L_h` for all `t ≥ 1`. -/
theorem lemma_first_bound_d (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hy : IsProxYSeq h A b μ x y) :
    ∀ t, 1 ≤ t → ‖gradErr A b μ x y t‖ ≤ (μ (t - 1) / μ t - 1) * ‖A‖ * L_h := fun t ht ↦ by
  have hμ := hy.mu_pos t
  have hp := hy.mu_pos (t - 1)
  have hinv := one_div_le_one_div_of_le hμ (hy.mu_le_prev t)
  rw [gradErr_apply, norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hinv), neg_sub]
  have h1 := A.adjoint.le_opNorm (A (x t) - b - y t)
  have h2 := lemma_first_bound_a hA hy t ht
  rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A] at h1
  rw [sub_right_comm] at h2
  exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg A)))
    (sub_nonneg.2 hinv)).trans_eq (by field_simp [hμ.ne', hp.ne'])

/-- **Lemma 4.1(e)** (`lemma:first:bound`, `main.tex:840`, real-valued form):
`\mathcal{J}(x^t, y^t; μ^t) - \mathcal{J}(x^t, y^t; μ^{t-1}) ≤ psiTerm L_h μ t` for `t ≥ 1`. -/
theorem lemma_first_bound_e (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hy : IsProxYSeq h A b μ x y) :
    ∀ t, 1 ≤ t → penalizedObjReal f h A b (x t) (y t) (μ t) -
      penalizedObjReal f h A b (x t) (y t) (μ (t - 1)) ≤ psiTerm L_h μ t := fun t ht ↦ by
  have hμ := hy.mu_pos t
  have hp := hy.mu_pos (t - 1)
  have hsq : ‖A (x t) - b - y t‖ ^ 2 ≤ (L_h * μ (t - 1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [sub_right_comm] using lemma_first_bound_a hA hy t ht) 2
  rw [show penalizedObjReal f h A b (x t) (y t) (μ t) -
        penalizedObjReal f h A b (x t) (y t) (μ (t - 1)) =
      (1 / 2) * (1 / μ t - 1 / μ (t - 1)) * ‖A (x t) - b - y t‖ ^ 2 by
      simp only [penalizedObjReal_apply, penalizedSmoothTerm_apply]; ring, psiTerm_apply]
  exact (mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity)
    (sub_nonneg.2 (one_div_le_one_div_of_le hμ (hy.mu_le_prev t))))).trans_eq
    (by field_simp [hμ.ne', hp.ne'])

/-- **Lemma 4.1(e)** (`lemma:first:bound`, `main.tex:840`, `EReal` form for `s`-sparse `x^t`). -/
theorem lemma_first_bound_e_ereal (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hy : IsProxYSeq h A b μ x y) {t : ℕ} (ht : 1 ≤ t) (hx : l0Norm (x t) ≤ s) :
    penalizedObj f h A b s (x t) (y t) (μ t) -
        penalizedObj f h A b s (x t) (y t) (μ (t - 1)) ≤
      (psiTerm L_h μ t : EReal) := by
  rw [penalizedObj_of_sparse hx, penalizedObj_of_sparse hx, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  exact lemma_first_bound_e hA hy t ht

/-- **Lemma 4.1(f)** constant stepsize (`lemma:first:bound`, `main.tex:845`):
when `μ^t = μ̄ > 0`, all `psiTerm` sums vanish. -/
theorem lemma_first_bound_f_const (L_h : ℝ) {μ : ℕ → ℝ} {μBar : ℝ} (hμBar : 0 < μBar)
    (hμ : ∀ t, μ t = μBar) :
    (∀ T, ∑ t ∈ Finset.Icc 1 T, psiTerm L_h μ t = 0) ∧
      ∑' t : ℕ, psiTerm L_h μ (t + 1) = 0 := by
  have hterm : ∀ t, psiTerm L_h μ t = 0 := fun t ↦ by
    simp only [psiTerm_apply, hμ (t - 1), hμ t, sq, mul_div_cancel_right₀ _ hμBar.ne', sub_self,
      mul_zero]
  exact ⟨fun T ↦ Finset.sum_eq_zero fun t _ ↦ hterm t, by simp_rw [hterm, tsum_zero]⟩

/-- **Lemma 4.1(f)** diminishing stepsize (`lemma:first:bound`, `main.tex:846`):
when `μ^t = η / (t + t₀)` (`0 < η`, `1 ≤ t₀`), `psiTerm L_h μ (t + 1)` is summable with
infinite and finite-horizon sums bounded by `η * L_h ^ 2`. -/
theorem lemma_first_bound_f_diminishing (L_h : ℝ) {μ : ℕ → ℝ} {η t₀ : ℝ}
    (hη : 0 < η) (ht₀ : 1 ≤ t₀) (hμ : ∀ t : ℕ, μ t = η / ((t : ℝ) + t₀)) :
    Summable (fun t : ℕ ↦ psiTerm L_h μ (t + 1)) ∧
      ∑' t : ℕ, psiTerm L_h μ (t + 1) ≤ η * L_h ^ 2 ∧
      ∀ T, ∑ t ∈ Finset.Icc 1 T, psiTerm L_h μ t ≤ η * L_h ^ 2 := by
  have hpsi_eq (t : ℕ) : psiTerm L_h μ (t + 1) = (η * L_h ^ 2 / 2) * (1 / ((t : ℝ) + t₀) ^ 2) := by
    simp only [psiTerm_apply, Nat.add_sub_cancel, hμ t, hμ (t + 1)]
    push_cast
    have ht1 : (0 : ℝ) < (t : ℝ) + t₀ := by positivity
    have ht2 : (0 : ℝ) < (t : ℝ) + 1 + t₀ := by positivity
    field_simp [hη.ne', ht1.ne', ht2.ne']
    ring
  have hnonneg (t : ℕ) : 0 ≤ psiTerm L_h μ (t + 1) := by
    rw [hpsi_eq]; positivity
  have hinv_sq : ∀ k : ℕ, ∑ t ∈ Finset.range (k + 1), (1 : ℝ) / ((t : ℝ) + 1) ^ 2 ≤
      2 - 1 / ((k : ℝ) + 1) := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]; push_cast
      have htele : (1 : ℝ) / ((m : ℝ) + 1 + 1) ^ 2 ≤
          1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) := by
        rw [show 1 / ((m : ℝ) + 1) - 1 / ((m : ℝ) + 1 + 1) =
          1 / (((m : ℝ) + 1) * ((m : ℝ) + 1 + 1)) by field_simp; ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
  have hrange_le (T : ℕ) : ∑ t ∈ Finset.range T, psiTerm L_h μ (t + 1) ≤ η * L_h ^ 2 := by
    have hsum_le : ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + t₀) ^ 2 ≤ 2 := by
      have hcomp : ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + t₀) ^ 2 ≤
          ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ^ 2 :=
        Finset.sum_le_sum fun t _ ↦ one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      cases T with
      | zero => simp
      | succ k => linarith [hinv_sq k, show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    calc ∑ t ∈ Finset.range T, psiTerm L_h μ (t + 1)
        = (η * L_h ^ 2 / 2) * ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + t₀) ^ 2 := by
          simp_rw [hpsi_eq, Finset.mul_sum]
      _ ≤ (η * L_h ^ 2 / 2) * 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = η * L_h ^ 2 := by ring
  have hIcc_eq (T : ℕ) :
      ∑ t ∈ Finset.Icc 1 T, psiTerm L_h μ t = ∑ t ∈ Finset.range T, psiTerm L_h μ (t + 1) := by
    induction T with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Finset.sum_range_succ, ih]
  exact ⟨summable_of_sum_range_le hnonneg hrange_le,
    Real.tsum_le_of_sum_range_le hnonneg hrange_le,
    fun T ↦ (hIcc_eq T).le.trans (hrange_le T)⟩

end LemmaFirstBound

section ProximalDrift

variable {m n s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {L_h V_s M_s A_s : ℝ}

private lemma prox_mu_lip_le (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (h12 : μ₁ ≤ μ₂) (c : EuclideanSpace ℝ (Fin m)) :
    ‖moreauProx h μ₁ c - moreauProx h μ₂ c‖ ≤ L_h * (μ₂ - μ₁) := by
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ h12
  let p₁ := moreauProx h μ₁ c; let p₂ := moreauProx h μ₂ c
  let g₁ := μ₁⁻¹ • (c - p₁); let g₂ := μ₂⁻¹ • (c - p₂)
  have hg₁ : g₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (h z : EReal)) p₁ := by
    simpa [g₁, p₁, moreauProx_def, Real.coe_toNNReal μ₁ hμ₁.le] using
      TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe _) hA.convex_epigraph_h
        hA.lsc_h (Real.toNNReal_pos.2 hμ₁) c
  have hg₂ : g₂ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z ↦ (h z : EReal)) p₂ := by
    simpa [g₂, p₂, moreauProx_def, Real.coe_toNNReal μ₂ hμ₂.le] using
      TauCeti.smul_sub_proximalMap_mem_subdifferential (TauCeti.isProper_coe _) hA.convex_epigraph_h
        hA.lsc_h (Real.toNNReal_pos.2 hμ₂) c
  have hsub₁ := (TauCeti.mem_subdifferential_coe_iff (innerₗ _) h).1 hg₁ p₂
  have hsub₂ := (TauCeti.mem_subdifferential_coe_iff (innerₗ _) h).1 hg₂ p₁
  rw [innerₗ_apply_apply] at hsub₁ hsub₂
  have hmono : ⟪p₁ - p₂, g₂ - g₁⟫ ≤ 0 := by
    rw [inner_sub_right]; rw [← neg_sub p₁ p₂, inner_neg_left] at hsub₁; linarith
  have hdiff : p₁ - p₂ = μ₂ • (g₂ - g₁) + (μ₂ - μ₁) • g₁ := by
    have h1 : c - p₁ = μ₁ • g₁ := by simp [g₁, smul_inv_smul₀ hμ₁.ne']
    have h2 : c - p₂ = μ₂ • g₂ := by simp [g₂, smul_inv_smul₀ hμ₂.ne']
    calc p₁ - p₂ = (c - p₂) - (c - p₁) := by abel
      _ = μ₂ • g₂ - μ₁ • g₁ := by rw [h1, h2]
      _ = μ₂ • (g₂ - g₁) + (μ₂ - μ₁) • g₁ := by module
  have hsq : ‖p₁ - p₂‖ ^ 2 ≤ ‖p₁ - p₂‖ * (L_h * (μ₂ - μ₁)) := by
    calc ‖p₁ - p₂‖ ^ 2 = ⟪p₁ - p₂, p₁ - p₂⟫ := (real_inner_self_eq_norm_sq _).symm
      _ = μ₂ * ⟪p₁ - p₂, g₂ - g₁⟫ + (μ₂ - μ₁) * ⟪p₁ - p₂, g₁⟫ := by
          conv_lhs => rhs; rw [hdiff]
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ ≤ 0 + (μ₂ - μ₁) * (‖p₁ - p₂‖ * ‖g₁‖) := by
          have h1 := mul_nonpos_of_nonneg_of_nonpos hμ₂.le hmono
          have h2 := mul_le_mul_of_nonneg_left (real_inner_le_norm (p₁ - p₂) g₁)
            (sub_nonneg.2 h12)
          linarith
      _ ≤ ‖p₁ - p₂‖ * (L_h * (μ₂ - μ₁)) := by
          have h3 := mul_le_mul_of_nonneg_left (hA.norm_le_of_mem_subdiff_h hg₁)
            (norm_nonneg (p₁ - p₂))
          nlinarith [sub_nonneg.2 h12]
  by_cases h0 : ‖p₁ - p₂‖ = 0
  · change ‖p₁ - p₂‖ ≤ L_h * (μ₂ - μ₁)
    rw [h0]; exact mul_nonneg hA.Lh_nonneg (sub_nonneg.2 h12)
  · exact le_of_mul_le_mul_left (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))

/-- Parameter-Lipschitz bound for `moreauProx`: under `HasStandingObjAssumptions`,
for `0 < μ₁` and `0 < μ₂`, `‖moreauProx h μ₁ c - moreauProx h μ₂ c‖ ≤ L_h * |μ₁ - μ₂|`. -/
theorem prox_mu_lip (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (c : EuclideanSpace ℝ (Fin m)) :
    ‖moreauProx h μ₁ c - moreauProx h μ₂ c‖ ≤ L_h * |μ₁ - μ₂| := by
  rcases le_total μ₁ μ₂ with h12 | h21
  · rw [abs_of_nonpos (sub_nonpos.2 h12), neg_sub]; exact prox_mu_lip_le hA hμ₁ h12 c
  · rw [norm_sub_rev, abs_of_nonneg (sub_nonneg.2 h21)]; exact prox_mu_lip_le hA hμ₂ h21 c

private lemma sum_Icc_le_head_add {k T : ℕ} {g : ℕ → ℝ} (hk : 0 ≤ g k) :
    ∑ t ∈ Finset.Icc k T, g t ≤ g k + ∑ t ∈ Finset.Icc (k + 1) T, g t := by
  by_cases h : k ≤ T
  · have hIcc : Finset.Icc k T = insert k (Finset.Icc (k + 1) T) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
  · simp [Finset.Icc_eq_empty_of_lt (by omega : T < k),
      Finset.Icc_eq_empty_of_lt (by omega : T < k + 1), hk]

private lemma sum_Icc_tele {k T : ℕ} (hk : 1 ≤ k) (g : ℕ → ℝ) (hg : ∀ t, k ≤ t → 0 ≤ g t) :
    ∑ t ∈ Finset.Icc k T, (g t - g (t + 1)) ≤ g k := by
  have heq : ∀ N : ℕ, ∑ t ∈ Finset.Icc k N, (g t - g (t + 1)) =
      if k ≤ N then g k - g (N + 1) else 0 := fun N ↦ by
    induction N with
    | zero => simp [Finset.Icc_eq_empty_of_lt (by omega : 0 < k), show ¬ k ≤ 0 by omega]
    | succ m ih =>
      by_cases h1 : k ≤ m + 1
      · rw [Finset.sum_Icc_succ_top h1, ih]
        by_cases h2 : k ≤ m
        · simp only [h1, h2, ↓reduceIte]; ring
        · have hkm : k = m + 1 := by omega
          simp only [h1, h2, ↓reduceIte]; rw [hkm, zero_add]
      · simp only [Finset.Icc_eq_empty_of_lt (by omega : m + 1 < k), Finset.sum_empty, h1,
          ↓reduceIte]
  rw [heq T]; split_ifs with h
  · linarith [hg (T + 1) (by omega)]
  · exact hg k le_rfl

private lemma inv_sq_add_le_tele_sub {u v t c r : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 1 ≤ t) (hpoly : (v ^ 2 + c) * ((t - 1 / 2) * (t + 1 / 2)) ≤ r * (u ^ 2 * v ^ 2)) :
    1 / u ^ 2 + c / (u ^ 2 * v ^ 2) ≤ r * (1 / (t - 1 / 2) - 1 / (t + 1 / 2)) := by
  have ht1 : t - 1 / 2 ≠ 0 := by linarith
  have ht2 : t + 1 / 2 ≠ 0 := by linarith
  have hden : 0 < (t - 1 / 2) * (t + 1 / 2) := by nlinarith
  have h1 : 1 / u ^ 2 + c / (u ^ 2 * v ^ 2) = (v ^ 2 + c) / (u ^ 2 * v ^ 2) := by
    field_simp
  have h2 : r * (1 / (t - 1 / 2) - 1 / (t + 1 / 2)) = r / ((t - 1 / 2) * (t + 1 / 2)) := by
    rw [div_sub_div _ _ ht1 ht2, show 1 * (t + 1 / 2) - (t - 1 / 2) * 1 = 1 by ring, mul_one_div]
  rw [h1, h2, div_le_div_iff₀ (by positivity) hden]; exact hpoly

private lemma sum_drift_unit_le (t₀ : ℝ) (ht₀ : 1 ≤ t₀) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
      (1 / ((t : ℝ) + t₀ - 1) ^ 2 + t₀ / (((t : ℝ) + t₀ - 1) ^ 2 * ((t : ℝ) + t₀) ^ 2)) ≤
      2 := by
  let a : ℕ → ℝ := fun t ↦
    1 / ((t : ℝ) + t₀ - 1) ^ 2 + t₀ / (((t : ℝ) + t₀ - 1) ^ 2 * ((t : ℝ) + t₀) ^ 2)
  have ha_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ a t := fun t ht ↦ by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht; dsimp only [a]; positivity
  let g : ℕ → ℝ := fun t ↦ 1 / ((t : ℝ) - 1 / 2)
  have hg_nn : ∀ t : ℕ, 1 ≤ t → 0 ≤ g t := fun t ht ↦ by
    have : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht
    dsimp only [g]; exact one_div_nonneg.2 (by linarith)
  rcases le_or_gt (3 / 2 : ℝ) t₀ with ht32 | ht32
  · have hstep : ∀ t ∈ Finset.Icc 1 T, a t ≤ 2 * (1 / (t : ℝ) - 1 / ((t : ℝ) + 1)) := by
      intro t ht
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 (Finset.mem_Icc.1 ht).1
      set u := (t : ℝ) + t₀ - 1; set v := (t : ℝ) + t₀
      have hu : (t : ℝ) + 1 / 2 ≤ u := by dsimp [u]; linarith
      have hv : 1 ≤ v := by dsimp [v]; linarith
      have hu_pos : 0 < u := by linarith
      have hv_pos : 0 < v := by linarith
      have h1 : 1 / u ^ 2 ≤ 1 / ((t : ℝ) * ((t : ℝ) + 1)) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h2 : t₀ / (u ^ 2 * v ^ 2) ≤ 1 / ((t : ℝ) * ((t : ℝ) + 1)) := by
        calc t₀ / (u ^ 2 * v ^ 2) ≤ v / (u ^ 2 * v ^ 2) :=
              div_le_div_of_nonneg_right (by dsimp [v]; linarith) (by positivity)
          _ = 1 / (u ^ 2 * v) := by field_simp
          _ ≤ 1 / ((t : ℝ) * ((t : ℝ) + 1)) :=
              one_div_le_one_div_of_le (by positivity)
                (by nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg u)])
      have hsub : 1 / (t : ℝ) - 1 / ((t : ℝ) + 1) = 1 / ((t : ℝ) * ((t : ℝ) + 1)) := by
        field_simp; ring
      dsimp only [a]; linarith
    have htele := sum_Icc_tele (T := T) le_rfl (fun t ↦ (1 : ℝ) / (t : ℝ))
      (fun t _ ↦ by positivity)
    calc ∑ t ∈ Finset.Icc 1 T, a t
        ≤ ∑ t ∈ Finset.Icc 1 T, 2 * (1 / (t : ℝ) - 1 / ((t : ℝ) + 1)) := Finset.sum_le_sum hstep
      _ = 2 * ∑ t ∈ Finset.Icc 1 T, (1 / (t : ℝ) - 1 / ((t + 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by push_cast; rfl
      _ ≤ 2 * (1 / ((1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left htele zero_le_two
      _ = 2 := by norm_num
  · rcases le_or_gt (11 / 10 : ℝ) t₀ with ht11 | ht11
    · have ha1 : a 1 ≤ 111 / 100 := by
        dsimp only [a]; push_cast
        have h1 : 1 / ((1 : ℝ) + t₀ - 1) ^ 2 ≤ 1 / (11 / 10 : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
        have h2 : t₀ / (((1 : ℝ) + t₀ - 1) ^ 2 * ((1 : ℝ) + t₀) ^ 2) ≤
            (3 / 2) / ((11 / 10 : ℝ) ^ 2 * (21 / 10 : ℝ) ^ 2) :=
          div_le_div₀ (by norm_num) (by linarith) (by positivity)
            (mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
              (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (by positivity) (by positivity))
        linarith
      have htail : ∀ t ∈ Finset.Icc 2 T, a t ≤ (6 / 5) * (g t - g (t + 1)) := by
        intro t ht
        have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 ht).1
        set s : ℝ := (t : ℝ) - 2
        have h1 : 1 / ((t : ℝ) + t₀ - 1) ^ 2 ≤ 1 / ((t : ℝ) + 1 / 10) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        have h2 : t₀ / (((t : ℝ) + t₀ - 1) ^ 2 * ((t : ℝ) + t₀) ^ 2) ≤
            (3 / 2) / (((t : ℝ) + 1 / 10) ^ 2 * ((t : ℝ) + 11 / 10) ^ 2) :=
          div_le_div₀ (by norm_num) (by linarith) (by positivity)
            (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
              (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity))
        have hpoly : (((t : ℝ) + 11 / 10) ^ 2 + 3 / 2) * (((t : ℝ) - 1 / 2) * ((t : ℝ) + 1 / 2)) ≤
            (6 / 5) * (((t : ℝ) + 1 / 10) ^ 2 * ((t : ℝ) + 11 / 10) ^ 2) := by
          rw [show (t : ℝ) = s + 2 by dsimp [s]; ring]
          have hid : (6 / 5 : ℝ) * ((s + 2 + 1 / 10) ^ 2 * (s + 2 + 11 / 10) ^ 2) -
              ((s + 2 + 11 / 10) ^ 2 + 3 / 2) * ((s + 2 - 1 / 2) * (s + 2 + 1 / 2)) =
              (1 / 5) * s ^ 4 + (57 / 25) * s ^ 3 + (2103 / 250) * s ^ 2 +
                (33887 / 2500) * s + 459681 / 50000 := by ring
          have hs : 0 ≤ s := by linarith
          linarith [show 0 ≤ (1 / 5 : ℝ) * s ^ 4 + (57 / 25) * s ^ 3 +
            (2103 / 250) * s ^ 2 + (33887 / 2500) * s + 459681 / 50000 by positivity]
        have hbd := inv_sq_add_le_tele_sub (by linarith : 0 < (t : ℝ) + 1 / 10)
          (by linarith : 0 < (t : ℝ) + 11 / 10) (by linarith) hpoly
        dsimp only [a, g]; push_cast
        rw [show (t : ℝ) + 1 - 1 / 2 = (t : ℝ) + 1 / 2 by ring]
        linarith
      have htele := sum_Icc_tele (k := 2) (T := T) (by omega) g (fun t ht ↦ hg_nn t (by omega))
      have hhead := sum_Icc_le_head_add (T := T) (ha_nn 1 le_rfl)
      have hsum2 : ∑ t ∈ Finset.Icc 2 T, a t ≤ (6 / 5) * g 2 := by
        calc ∑ t ∈ Finset.Icc 2 T, a t
            ≤ ∑ t ∈ Finset.Icc 2 T, (6 / 5) * (g t - g (t + 1)) := Finset.sum_le_sum htail
          _ = (6 / 5) * ∑ t ∈ Finset.Icc 2 T, (g t - g (t + 1)) := by rw [Finset.mul_sum]
          _ ≤ (6 / 5) * g 2 := mul_le_mul_of_nonneg_left htele (by norm_num)
      have hg2 : g 2 = 2 / 3 := by dsimp [g]; norm_num
      linarith
    · have ha_small (k : ℕ) (hk : 1 ≤ k) :
          a k ≤ 1 / (k : ℝ) ^ 2 + (11 / 10) / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk
        dsimp only [a]
        have h1 : 1 / ((k : ℝ) + t₀ - 1) ^ 2 ≤ 1 / (k : ℝ) ^ 2 :=
          one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        have h2 : t₀ / (((k : ℝ) + t₀ - 1) ^ 2 * ((k : ℝ) + t₀) ^ 2) ≤
            (11 / 10) / ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) :=
          div_le_div₀ (by norm_num) (by linarith) (by positivity)
            (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
              (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity) (by positivity))
        linarith
      have ha1 : a 1 ≤ 51 / 40 := by have h := ha_small 1 le_rfl; push_cast at h; linarith
      have ha2 : a 2 ≤ 101 / 360 := by have h := ha_small 2 (by omega); push_cast at h; linarith
      have ha3 : a 3 ≤ 19 / 160 := by have h := ha_small 3 (by omega); push_cast at h; linarith
      have htail : ∀ t ∈ Finset.Icc 4 T, a t ≤ (26 / 25) * (g t - g (t + 1)) := by
        intro t ht
        have ht4_nat : 4 ≤ t := (Finset.mem_Icc.1 ht).1
        have ht4 : (4 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht4_nat
        set s : ℝ := (t : ℝ) - 4
        have hsmall := ha_small t (by omega)
        have hpoly : (((t : ℝ) + 1) ^ 2 + 11 / 10) * (((t : ℝ) - 1 / 2) * ((t : ℝ) + 1 / 2)) ≤
            (26 / 25) * ((t : ℝ) ^ 2 * ((t : ℝ) + 1) ^ 2) := by
          rw [show (t : ℝ) = s + 4 by dsimp [s]; ring]
          have hid : (26 / 25 : ℝ) * ((s + 4) ^ 2 * (s + 4 + 1) ^ 2) -
              ((s + 4 + 1) ^ 2 + 11 / 10) * ((s + 4 - 1 / 2) * (s + 4 + 1 / 2)) =
              (1 / 25) * s ^ 4 + (18 / 25) * s ^ 3 + (399 / 100) * s ^ 2 +
                (81 / 10) * s + 197 / 40 := by ring
          have hs : 0 ≤ s := by linarith
          linarith [show 0 ≤ (1 / 25 : ℝ) * s ^ 4 + (18 / 25) * s ^ 3 +
            (399 / 100) * s ^ 2 + (81 / 10) * s + 197 / 40 by positivity]
        have hbd := inv_sq_add_le_tele_sub (by linarith : 0 < (t : ℝ))
          (by linarith : 0 < (t : ℝ) + 1) (by linarith) hpoly
        dsimp only [g]; push_cast
        rw [show (t : ℝ) + 1 - 1 / 2 = (t : ℝ) + 1 / 2 by ring]
        linarith
      have htele := sum_Icc_tele (k := 4) (T := T) (by omega) g (fun t ht ↦ hg_nn t (by omega))
      have h1 := sum_Icc_le_head_add (k := 1) (T := T) (ha_nn 1 le_rfl)
      have h2 := sum_Icc_le_head_add (k := 2) (T := T) (ha_nn 2 (by omega))
      have h3 := sum_Icc_le_head_add (k := 3) (T := T) (ha_nn 3 (by omega))
      have hsum4 : ∑ t ∈ Finset.Icc 4 T, a t ≤ (26 / 25) * g 4 := by
        calc ∑ t ∈ Finset.Icc 4 T, a t
            ≤ ∑ t ∈ Finset.Icc 4 T, (26 / 25) * (g t - g (t + 1)) := Finset.sum_le_sum htail
          _ = (26 / 25) * ∑ t ∈ Finset.Icc 4 T, (g t - g (t + 1)) := by rw [Finset.mul_sum]
          _ ≤ (26 / 25) * g 4 := mul_le_mul_of_nonneg_left htele (by norm_num)
      have hg4 : g 4 = 2 / 7 := by dsimp [g]; norm_num
      linarith

/-- Combined schedule-error and proximal-drift telescoping bound for diminishing stepsizes
`μ^t = η / (t + t₀)` (`0 < η`, `1 ≤ t₀`): for every `T : ℕ`,
`∑_{t=1}^T (psiTerm L_h μ t + (L_h^2 / (2 * μ 0)) * (μ (t - 1) - μ t)^2) ≤ η * L_h^2`. -/
theorem sum_psi_add_prox_drift_diminishing (L_h : ℝ) {μ : ℕ → ℝ} {η t₀ : ℝ}
    (hη : 0 < η) (ht₀ : 1 ≤ t₀) (hμ : ∀ t : ℕ, μ t = η / ((t : ℝ) + t₀)) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T,
      (psiTerm L_h μ t + (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2) ≤ η * L_h ^ 2 := by
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      psiTerm L_h μ t + (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2 =
        (η * L_h ^ 2 / 2) *
          (1 / ((t : ℝ) + t₀ - 1) ^ 2 + t₀ / (((t : ℝ) + t₀ - 1) ^ 2 * ((t : ℝ) + t₀) ^ 2)) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    have htR : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.2 ht1
    have ht0 : (0 : ℝ) < t₀ := by linarith
    have hu : (0 : ℝ) < (t : ℝ) + t₀ - 1 := by linarith
    have hv : (0 : ℝ) < (t : ℝ) + t₀ := by linarith
    rw [psiTerm_apply, hμ (t - 1), hμ t, hμ 0, Nat.cast_pred ht1, Nat.cast_zero, zero_add]
    have hsub : (t : ℝ) - 1 + t₀ = (t : ℝ) + t₀ - 1 := by ring
    rw [hsub]
    field_simp [hη.ne', ht0.ne', hu.ne', hv.ne']
    ring
  calc ∑ t ∈ Finset.Icc 1 T,
        (psiTerm L_h μ t + (L_h ^ 2 / (2 * μ 0)) * (μ (t - 1) - μ t) ^ 2)
      = (η * L_h ^ 2 / 2) * ∑ t ∈ Finset.Icc 1 T,
          (1 / ((t : ℝ) + t₀ - 1) ^ 2 +
            t₀ / (((t : ℝ) + t₀ - 1) ^ 2 * ((t : ℝ) + t₀) ^ 2)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
    _ ≤ (η * L_h ^ 2 / 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_drift_unit_le t₀ ht₀ T) (by positivity)
    _ = η * L_h ^ 2 := by ring

end ProximalDrift

section LemmaBoundNegativeL2

variable {m n s : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {h : EuclideanSpace ℝ (Fin m) → ℝ}
  {A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {b : EuclideanSpace ℝ (Fin m)} {L_f L_h V_s M_s A_s : ℝ} {μ : ℕ → ℝ}
  {xBar : EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)}
  {y : ℕ → EuclideanSpace ℝ (Fin m)}

/-- Distance bound (`eq:bound:xt1xs`, `main.tex:1495`): for any `s`-sparse `xPt` with
`‖∇f(xPt)‖ ≤ L_f` and any global sparse minimizer `xBar`,
`‖xPt - xBar‖ ≤ 2 * compositeLipConst L_f L_h A / V_s`. -/
theorem norm_sub_globalSparseMin_le
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hBar : IsGlobalSparseMin f h A b s xBar)
    {xPt : EuclideanSpace ℝ (Fin n)} (hxPt : l0Norm xPt ≤ s)
    (hgrad : ‖gradF xPt‖ ≤ L_f) :
    ‖xPt - xBar‖ ≤ 2 * compositeLipConst L_f L_h A / V_s := by
  have hLf : 0 ≤ L_f := (norm_nonneg _).trans hgrad
  have hcomp_nn : 0 ≤ compositeLipConst L_f L_h A := by
    rw [compositeLipConst_def]; positivity [hA.Lh_nonneg]
  have hbreg := (hA.bregman_bounds xPt xBar hxPt hBar.1).1
  have hred : reducedObj f h A b xBar ≤ reducedObj f h A b xPt := hBar.2 xPt hxPt
  simp only [reducedObj_apply] at hred
  have hh : h (A xPt - b) - h (A xBar - b) ≤ L_h * ‖A‖ * ‖xPt - xBar‖ := by
    have h1 := (abs_le.1 (hA.hLip (A xPt - b) (A xBar - b))).2
    rw [show (A xPt - b) - (A xBar - b) = A (xPt - xBar) by rw [map_sub]; abel] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (A.le_opNorm _) hA.Lh_nonneg).trans_eq
      (by ring))
  have hinner : -⟪gradF xPt, xBar - xPt⟫ ≤ L_f * ‖xPt - xBar‖ := by
    have h1 := (abs_le.1 (abs_real_inner_le_norm (gradF xPt) (xBar - xPt))).1
    rw [norm_sub_rev xBar xPt] at h1
    have h2 : ‖gradF xPt‖ * ‖xPt - xBar‖ ≤ L_f * ‖xPt - xBar‖ :=
      mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)
    linarith
  have hsq : (V_s / 2) * ‖xPt - xBar‖ ^ 2 ≤ compositeLipConst L_f L_h A * ‖xPt - xBar‖ := by
    rw [compositeLipConst_def]; linarith
  by_cases h0 : ‖xPt - xBar‖ = 0
  · rw [h0]; exact div_nonneg (mul_nonneg zero_le_two hcomp_nn) hA.Vs_pos.le
  · have hpos : 0 < ‖xPt - xBar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hdiv : (V_s / 2) * ‖xPt - xBar‖ ≤ compositeLipConst L_f L_h A := by
      refine le_of_mul_le_mul_right ?_ hpos
      simpa [sq, mul_assoc] using hsq
    rw [le_div_iff₀ hA.Vs_pos]
    linarith

/-- **Lemma 4.2(a)** (`lemma:bound:negative:l2`, `main.tex:870`):
`⟪r^t, xBar - x^t⟫ ≤ \Upsilon^t - (V_s / 2) ‖x^t - xBar‖^2` for `t ≥ 1`. -/
theorem lemma_bound_negative_l2_a
    (hA : HasStandingObjAssumptions f gradF h A s L_h V_s M_s A_s)
    (hy : IsProxYSeq h A b μ x y) (hBar : IsGlobalSparseMin f h A b s xBar)
    {t : ℕ} (ht : 1 ≤ t) (hx : l0Norm (x t) ≤ s) (hgrad : ‖gradF (x t)‖ ≤ L_f) :
    ⟪penalizedSmoothGrad gradF A b (y t) (μ t) (x t), xBar - x t⟫ ≤
      upsilonTerm f h A b L_f L_h V_s μ xBar x t - (V_s / 2) * ‖x t - xBar‖ ^ 2 := by
  have hp := hy.mu_pos (t - 1)
  have hsc := (lemma_lip_variable_x_c_sparse hA b hp hx hBar.1).1
  have hsand_bar := (lemma_lip_variable_x_a hA b xBar hp).2.2
  have hsand_t := (lemma_lip_variable_x_a hA b (x t) hp).1
  have hgrad_id := smoothedGrad_eq_penalizedSmoothGrad_add_gradErr (gradF := gradF) hy ht
  have hcs : -⟪gradErr A b μ x y t, xBar - x t⟫ ≤ ‖gradErr A b μ x y t‖ * ‖x t - xBar‖ := by
    have h1 := (abs_le.1 (abs_real_inner_le_norm (gradErr A b μ x y t) (xBar - x t))).1
    rw [norm_sub_rev] at h1
    linarith
  have herr_bd := lemma_first_bound_d hA hy t ht
  have hdist_bd := norm_sub_globalSparseMin_le hA hBar hx hgrad
  have hμ_ratio : 0 ≤ (μ (t - 1) / μ t - 1) * ‖A‖ * L_h := by
    have h1 : 1 ≤ μ (t - 1) / μ t :=
      (one_le_div (hy.mu_pos t)).2 (hy.mu_le_prev t)
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 h1) (norm_nonneg A)) hA.Lh_nonneg
  have hprod : ‖gradErr A b μ x y t‖ * ‖x t - xBar‖ ≤
      (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖ * (μ (t - 1) / μ t - 1) := by
    have hm := mul_le_mul herr_bd hdist_bd (norm_nonneg _) hμ_ratio
    refine hm.trans_eq ?_
    ring
  rw [hgrad_id, inner_add_left] at hsc
  rw [upsilonTerm_apply]
  linarith

/-- **Lemma 4.2(b)** (`lemma:bound:negative:l2`, `main.tex:872`):
for constant `μ^t = μ̄ > 0`, `\Upsilon^t ≤ ½ μ̄ L_h^2 + F(xBar) - min_{i=1}^t F(x^i)`. -/
theorem lemma_bound_negative_l2_b {μBar : ℝ} (hμBar : 0 < μBar)
    (hμ : ∀ i, μ i = μBar) {t : ℕ} (ht : 1 ≤ t) :
    let hne : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
    upsilonTerm f h A b L_f L_h V_s μ xBar x t ≤
      (1 / 2) * μBar * L_h ^ 2 + reducedObj f h A b xBar -
        (Finset.Icc 1 t).inf' hne (fun i ↦ reducedObj f h A b (x i)) := by
  intro hne
  have hmin : (Finset.Icc 1 t).inf' hne (fun i ↦ reducedObj f h A b (x i)) ≤
      reducedObj f h A b (x t) :=
    Finset.inf'_le _ (Finset.mem_Icc.2 ⟨ht, le_rfl⟩)
  rw [upsilonTerm_apply, hμ (t - 1), hμ t, div_self hμBar.ne', sub_self, mul_zero, add_zero]
  linarith

/-- **Lemma 4.2(c)** (`lemma:bound:negative:l2`, `main.tex:874`):
for `μ^t = η / (t + t₀)` (`0 < η`, `1 ≤ t₀`), `0 ≤ L_f`, `0 ≤ L_h`, `0 < V_s`, and `1 ≤ t`,
`∑_{i=1}^t \Upsilon^i ≤ C_\Upsilon (log t + 1) - t * min_{i=1}^t F(x^i) + t * F(xBar)`. -/
theorem lemma_bound_negative_l2_c {η t₀ : ℝ} (hη : 0 < η) (ht₀ : 1 ≤ t₀)
    (hμ : ∀ i : ℕ, μ i = η / ((i : ℝ) + t₀))
    (hLf : 0 ≤ L_f) (hLh : 0 ≤ L_h) (hVs : 0 < V_s) {t : ℕ} (ht : 1 ≤ t) :
    let hne : (Finset.Icc 1 t).Nonempty := ⟨1, Finset.mem_Icc.2 ⟨le_rfl, ht⟩⟩
    ∑ i ∈ Finset.Icc 1 t, upsilonTerm f h A b L_f L_h V_s μ xBar x i ≤
      upsilonConst A L_f L_h V_s η * (Real.log t + 1) -
        t * (Finset.Icc 1 t).inf' hne (fun i ↦ reducedObj f h A b (x i)) +
        t * reducedObj f h A b xBar := by
  intro hne
  set mF := (Finset.Icc 1 t).inf' hne (fun i ↦ reducedObj f h A b (x i))
  have hc_nn : 0 ≤ (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖ := by
    have : 0 ≤ compositeLipConst L_f L_h A := by rw [compositeLipConst_def]; positivity
    positivity
  have hups_nn : 0 ≤ upsilonConst A L_f L_h V_s η := by
    rw [upsilonConst_apply]; positivity
  have hterm : ∀ i ∈ Finset.Icc 1 t,
      upsilonTerm f h A b L_f L_h V_s μ xBar x i ≤
        (reducedObj f h A b xBar - mF) + upsilonConst A L_f L_h V_s η * (i : ℝ)⁻¹ := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    have hiR : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.2 hi1
    have hi_le : (i : ℝ) ≤ (i : ℝ) - 1 + t₀ := by linarith
    have hmin : mF ≤ reducedObj f h A b (x i) := Finset.inf'_le _ hi
    have hmu_le : μ (i - 1) ≤ η * (i : ℝ)⁻¹ := by
      rw [hμ (i - 1), Nat.cast_pred hi1, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_anti₀ hiR hi_le)) hη.le
    have hrat_eq : μ (i - 1) / μ i - 1 = ((i : ℝ) - 1 + t₀)⁻¹ := by
      rw [hμ (i - 1), hμ i, Nat.cast_pred hi1]
      have hden : (i : ℝ) - 1 + t₀ ≠ 0 := by linarith
      have hden2 : (i : ℝ) + t₀ ≠ 0 := by linarith
      field_simp [hη.ne', hden, hden2]
      ring
    have hrat_le : μ (i - 1) / μ i - 1 ≤ (i : ℝ)⁻¹ := by
      rw [hrat_eq]
      exact inv_anti₀ hiR hi_le
    have h1 : (μ (i - 1) * L_h ^ 2) / 2 ≤ (η * L_h ^ 2 / 2) * (i : ℝ)⁻¹ := by
      nlinarith [sq_nonneg L_h]
    have h2 : (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖ * (μ (i - 1) / μ i - 1) ≤
        (2 * compositeLipConst L_f L_h A * L_h / V_s) * ‖A‖ * (i : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_left hrat_le hc_nn
    rw [upsilonTerm_apply, upsilonConst_apply]
    linarith
  have hharm : ∑ i ∈ Finset.Icc 1 t, (i : ℝ)⁻¹ ≤ Real.log t + 1 := by
    have hbd := harmonic_le_one_add_log t
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hbd
    linarith
  have hcard : ((Finset.Icc 1 t).card : ℝ) = (t : ℝ) := by
    rw [Nat.card_Icc]; simp
  calc ∑ i ∈ Finset.Icc 1 t, upsilonTerm f h A b L_f L_h V_s μ xBar x i
      ≤ ∑ i ∈ Finset.Icc 1 t,
          ((reducedObj f h A b xBar - mF) + upsilonConst A L_f L_h V_s η * (i : ℝ)⁻¹) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 t).card : ℝ) * (reducedObj f h A b xBar - mF) +
          upsilonConst A L_f L_h V_s η * ∑ i ∈ Finset.Icc 1 t, (i : ℝ)⁻¹ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ ≤ (t : ℝ) * (reducedObj f h A b xBar - mF) +
          upsilonConst A L_f L_h V_s η * (Real.log t + 1) := by
        rw [hcard]
        linarith [mul_le_mul_of_nonneg_left hharm hups_nn]
    _ = upsilonConst A L_f L_h V_s η * (Real.log t + 1) - (t : ℝ) * mF +
          (t : ℝ) * reducedObj f h A b xBar := by ring

end LemmaBoundNegativeL2

end Papers.arxiv_2104_13782

