module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehoan Kim, Jaeyong Lee, "Identifiability
   of Covariance Kernels in the Gaussian Process Regression Model", arXiv:2108.04715,
   https://arxiv.org/abs/2108.04715, DOI: https://doi.org/10.7465/jkdi.2021.32.6.1373. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Auxiliary Calculus and Determinant Lemmas for Kernel Identifiability

This module formalizes the auxiliary exponential linear-independence, ratio-monotonicity, and
power-matrix nonvanishing determinant results used in the identifiability analysis of Gaussian
process covariance kernels:
- `det_two_exp_vectors_ne_zero`, `linearIndependent_two_exp_vectors`,
  `linearIndependent_two_exp_vectors'`: linear independence of two exponential vectors;
- `invExpRatio`, `invExpRatio_def`, `strictAntiOn_invExpRatio`: strict antitonicity of
  `t ↦ t * exp (-t * s) / (1 - exp (-t * s))`;
- `rbfRatio₁`, `rbfRatio₁_def`, `strictMonoOn_rbfRatio₁`, `eq_of_rbfRatio₁_eq`, and
  `rbfRatio₂`, `rbfRatio₂_def`, `strictMonoOn_rbfRatio₂`, `eq_of_rbfRatio₂_eq`,
  `det_rbfShift_ne_zero`: monotonicity and injectivity of the Gaussian kernel lengthscale ratios;
- `rpowDiffMatrix`, `rpowDiffMatrix_def`, `det_rpowDiffMatrix_ne_zero`, and
  `rpowSubOneMatrix`, `rpowSubOneMatrix_def`, `det_rpowSubOneMatrix_ne_zero`: nonvanishing of the
  3×3 and 2×2 shifted-power determinants.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2108_04715

/-! ## Exponential Two-Vector Linear Independence -/

/-- Determinant nonvanishing for two exponential vectors with distinct rates and distinct
evaluation points. -/
theorem det_two_exp_vectors_ne_zero {k l a b : ℝ} (hkl : k ≠ l) (hab : a ≠ b) :
    Real.exp (k * a) * Real.exp (l * b) - Real.exp (l * a) * Real.exp (k * b) ≠ 0 := by
  intro hdet
  have hexp : Real.exp (k * a + l * b) = Real.exp (l * a + k * b) := by
    rw [Real.exp_add, Real.exp_add]
    linarith
  have hlin : k * a + l * b = l * a + k * b := Real.exp_injective hexp
  have hprod : (k - l) * (a - b) = 0 := by linarith
  exact mul_ne_zero (sub_ne_zero.mpr hkl) (sub_ne_zero.mpr hab) hprod

/-- Linear independence of `(e^{ka}, e^{kb})` and `(e^{la}, e^{lb})` for `k ≠ l` and `a ≠ b`. -/
theorem linearIndependent_two_exp_vectors {k l a b : ℝ} (hkl : k ≠ l) (hab : a ≠ b) :
    LinearIndependent ℝ
      (fun i : Fin 2 ↦
        if i = 0 then (fun j : Fin 2 ↦ if j = 0 then Real.exp (k * a) else Real.exp (k * b))
        else (fun j : Fin 2 ↦ if j = 0 then Real.exp (l * a) else Real.exp (l * b))) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h0 : g 0 * Real.exp (k * a) + g 1 * Real.exp (l * a) = 0 := by
    have := congr_fun hg 0
    simpa [Fin.sum_univ_two, smul_eq_mul] using this
  have h1 : g 0 * Real.exp (k * b) + g 1 * Real.exp (l * b) = 0 := by
    have := congr_fun hg 1
    simpa [Fin.sum_univ_two, smul_eq_mul] using this
  have hdet := det_two_exp_vectors_ne_zero hkl hab
  have hg0 : g 0 * (Real.exp (k * a) * Real.exp (l * b) -
      Real.exp (l * a) * Real.exp (k * b)) = 0 := by
    linear_combination Real.exp (l * b) * h0 - Real.exp (l * a) * h1
  have hg1 : g 1 * (Real.exp (k * a) * Real.exp (l * b) -
      Real.exp (l * a) * Real.exp (k * b)) = 0 := by
    linear_combination Real.exp (k * a) * h1 - Real.exp (k * b) * h0
  fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hdet
  · exact (mul_eq_zero.mp hg1).resolve_right hdet

/-- Vector-cons form of `linearIndependent_two_exp_vectors`. -/
theorem linearIndependent_two_exp_vectors' {k l a b : ℝ} (hkl : k ≠ l) (hab : a ≠ b) :
    LinearIndependent ℝ
      (![![Real.exp (k * a), Real.exp (k * b)], ![Real.exp (l * a), Real.exp (l * b)]] :
        Fin 2 → Fin 2 → ℝ) := by
  have heq : (![![Real.exp (k * a), Real.exp (k * b)],
      ![Real.exp (l * a), Real.exp (l * b)]] : Fin 2 → Fin 2 → ℝ) =
    (fun i : Fin 2 ↦
      if i = 0 then (fun j : Fin 2 ↦ if j = 0 then Real.exp (k * a) else Real.exp (k * b))
      else (fun j : Fin 2 ↦ if j = 0 then Real.exp (l * a) else Real.exp (l * b))) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [heq]
  exact linearIndependent_two_exp_vectors hkl hab

/-! ## Exponential Ratio Monotonicity -/

/-- Auxiliary ratio `t * exp (-t * s) / (1 - exp (-t * s))`. -/
noncomputable def invExpRatio (t s : ℝ) : ℝ :=
  t * Real.exp (-t * s) / (1 - Real.exp (-t * s))

/-- Definitional equation for `invExpRatio`. -/
theorem invExpRatio_def (t s : ℝ) :
    invExpRatio t s = t * Real.exp (-t * s) / (1 - Real.exp (-t * s)) := rfl

private lemma one_sub_exp_neg_mul_pos {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    0 < 1 - Real.exp (-t * s) := by
  rw [neg_mul]
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ht hs)))

private lemma hasDerivAt_invExpRatio {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    HasDerivAt (fun x ↦ invExpRatio x s)
      (Real.exp (-t * s) * (1 - t * s - Real.exp (-t * s)) / (1 - Real.exp (-t * s)) ^ 2) t := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (-x * s)) (Real.exp (-t * s) * (-1 * s)) t :=
    (((hasDerivAt_id t).neg).mul_const s).exp
  have hnum : HasDerivAt (fun x ↦ x * Real.exp (-x * s))
      (1 * Real.exp (-t * s) + t * (Real.exp (-t * s) * (-1 * s))) t :=
    (hasDerivAt_id t).mul hexp
  have hden : HasDerivAt (fun x ↦ 1 - Real.exp (-x * s))
      (0 - Real.exp (-t * s) * (-1 * s)) t :=
    (hasDerivAt_const t 1).sub hexp
  have hden_ne : 1 - Real.exp (-t * s) ≠ 0 := (one_sub_exp_neg_mul_pos ht hs).ne'
  rw [show (fun x ↦ invExpRatio x s) =
      (fun x ↦ x * Real.exp (-x * s)) / (fun x ↦ 1 - Real.exp (-x * s)) from rfl]
  convert hnum.div hden hden_ne using 1
  ring

/-- For fixed `s > 0`, `t ↦ invExpRatio t s` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_invExpRatio {s : ℝ} (hs : 0 < s) :
    StrictAntiOn (fun t ↦ invExpRatio t s) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro t ht
    exact (hasDerivAt_invExpRatio ht hs).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    rw [(hasDerivAt_invExpRatio ht hs).deriv]
    have hts : 0 < t * s := mul_pos ht hs
    have hlt : 1 - t * s - Real.exp (-t * s) < 0 := by
      have hexp := Real.add_one_lt_exp (neg_ne_zero.mpr hts.ne')
      rw [neg_mul]
      linarith
    have hden : 0 < (1 - Real.exp (-t * s)) ^ 2 := sq_pos_of_pos (one_sub_exp_neg_mul_pos ht hs)
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _) hlt) hden

/-! ## Injectivity of Gaussian Kernel Lengthscale Ratios -/

private noncomputable def expDiffRatio (A B u : ℝ) : ℝ :=
  (1 - Real.exp (-A * u)) / (1 - Real.exp (-B * u))

private lemma expDiffRatio_pos {A B u : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) :
    0 < expDiffRatio A B u :=
  div_pos (one_sub_exp_neg_mul_pos hA hu) (one_sub_exp_neg_mul_pos hB hu)

private lemma hasDerivAt_expDiffRatio {A B u : ℝ} (hA : 0 < A) (hB : 0 < B) (hu : 0 < u) :
    HasDerivAt (expDiffRatio A B)
      ((1 - Real.exp (-A * u)) * (1 - Real.exp (-B * u)) *
        (invExpRatio A u - invExpRatio B u) / (1 - Real.exp (-B * u)) ^ 2) u := by
  have hnum : HasDerivAt (fun v ↦ 1 - Real.exp (-A * v)) (0 - Real.exp (-A * u) * (-A)) u := by
    have hlin : HasDerivAt (fun v ↦ -A * v) (-A) u := by
      simpa using (hasDerivAt_id u).const_mul (-A)
    exact (hasDerivAt_const u 1).sub hlin.exp
  have hden : HasDerivAt (fun v ↦ 1 - Real.exp (-B * v)) (0 - Real.exp (-B * u) * (-B)) u := by
    have hlin : HasDerivAt (fun v ↦ -B * v) (-B) u := by
      simpa using (hasDerivAt_id u).const_mul (-B)
    exact (hasDerivAt_const u 1).sub hlin.exp
  have hA_ne : 1 - Real.exp (-A * u) ≠ 0 := (one_sub_exp_neg_mul_pos hA hu).ne'
  have hB_ne : 1 - Real.exp (-B * u) ≠ 0 := (one_sub_exp_neg_mul_pos hB hu).ne'
  have h1 : (1 - Real.exp (-A * u)) * invExpRatio A u = A * Real.exp (-A * u) := by
    rw [invExpRatio_def]
    exact mul_div_cancel₀ _ hA_ne
  have h2 : (1 - Real.exp (-B * u)) * invExpRatio B u = B * Real.exp (-B * u) := by
    rw [invExpRatio_def]
    exact mul_div_cancel₀ _ hB_ne
  rw [show expDiffRatio A B = (fun v ↦ 1 - Real.exp (-A * v)) / (fun v ↦ 1 - Real.exp (-B * v))
      from rfl]
  convert hnum.div hden hB_ne using 1
  calc
    (1 - Real.exp (-A * u)) * (1 - Real.exp (-B * u)) * (invExpRatio A u - invExpRatio B u) /
        (1 - Real.exp (-B * u)) ^ 2
        = ((1 - Real.exp (-B * u)) * ((1 - Real.exp (-A * u)) * invExpRatio A u) -
            (1 - Real.exp (-A * u)) * ((1 - Real.exp (-B * u)) * invExpRatio B u)) /
            (1 - Real.exp (-B * u)) ^ 2 := by ring
    _ = ((0 - Real.exp (-A * u) * -A) * (1 - Real.exp (-B * u)) -
          (1 - Real.exp (-A * u)) * (0 - Real.exp (-B * u) * -B)) /
          (1 - Real.exp (-B * u)) ^ 2 := by rw [h1, h2]; ring

private lemma strictAntiOn_expDiffRatio {A B : ℝ} (hB : 0 < B) (hBA : B < A) :
    StrictAntiOn (expDiffRatio A B) (Set.Ioi 0) := by
  have hA : 0 < A := hB.trans hBA
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro u hu
    exact (hasDerivAt_expDiffRatio hA hB hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hasDerivAt_expDiffRatio hA hB hu).deriv]
    have hinv : invExpRatio A u < invExpRatio B u :=
      strictAntiOn_invExpRatio hu hB hA hBA
    have h1 : 0 < 1 - Real.exp (-A * u) := one_sub_exp_neg_mul_pos hA hu
    have h2 : 0 < 1 - Real.exp (-B * u) := one_sub_exp_neg_mul_pos hB hu
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos h1 h2) (sub_neg.mpr hinv)) (sq_pos_of_pos h2)

private lemma strictAntiOn_inv_sq : StrictAntiOn (fun l : ℝ ↦ 1 / l ^ 2) (Set.Ioi 0) := by
  intro l₁ hl₁ l₂ hl₂ hlt
  rw [Set.mem_Ioi] at hl₁ hl₂
  have hsq : l₁ ^ 2 < l₂ ^ 2 := by nlinarith
  exact one_div_lt_one_div_of_lt (sq_pos_of_pos hl₁) hsq

/-- Ratio `(exp (-(x + p)^2 / l^2) - 1) / (exp (-p^2 / l^2) - 1)`. -/
noncomputable def rbfRatio₁ (x p l : ℝ) : ℝ :=
  (Real.exp (-(x + p) ^ 2 / l ^ 2) - 1) / (Real.exp (-p ^ 2 / l ^ 2) - 1)

/-- Definitional equation for `rbfRatio₁`. -/
theorem rbfRatio₁_def (x p l : ℝ) :
    rbfRatio₁ x p l = (Real.exp (-(x + p) ^ 2 / l ^ 2) - 1) / (Real.exp (-p ^ 2 / l ^ 2) - 1) :=
  rfl

private lemma rbfRatio₁_eq_expDiffRatio (x p l : ℝ) :
    rbfRatio₁ x p l = expDiffRatio ((x + p) ^ 2) (p ^ 2) (1 / l ^ 2) := by
  rw [rbfRatio₁_def, expDiffRatio]
  have h1 : -(x + p) ^ 2 / l ^ 2 = -((x + p) ^ 2) * (1 / l ^ 2) := by ring
  have h2 : -p ^ 2 / l ^ 2 = -(p ^ 2) * (1 / l ^ 2) := by ring
  rw [h1, h2, ← neg_div_neg_eq]
  ring_nf

/-- For `x, p > 0`, `l ↦ rbfRatio₁ x p l` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_rbfRatio₁ {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    StrictMonoOn (rbfRatio₁ x p) (Set.Ioi 0) := by
  have hB : 0 < p ^ 2 := sq_pos_of_pos hp
  have hBA : p ^ 2 < (x + p) ^ 2 := by nlinarith
  have hcomp : StrictMonoOn (fun l ↦ expDiffRatio ((x + p) ^ 2) (p ^ 2) (1 / l ^ 2)) (Set.Ioi 0) :=
    (strictAntiOn_expDiffRatio hB hBA).comp strictAntiOn_inv_sq
      fun l (hl : 0 < l) ↦ one_div_pos.mpr (sq_pos_of_pos hl)
  intro l₁ hl₁ l₂ hl₂ hlt
  rw [rbfRatio₁_eq_expDiffRatio, rbfRatio₁_eq_expDiffRatio]
  exact hcomp hl₁ hl₂ hlt

/-- Injectivity of `l ↦ rbfRatio₁ x p l` on `(0, ∞)` for `x, p > 0`. -/
theorem eq_of_rbfRatio₁_eq {x p l₁ l₂ : ℝ} (hx : 0 < x) (hp : 0 < p)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (h : rbfRatio₁ x p l₁ = rbfRatio₁ x p l₂) : l₁ = l₂ :=
  (strictMonoOn_rbfRatio₁ hx hp).injOn hl₁ hl₂ h

/-- Shifted Gaussian kernel ratio
`(exp (-(x + p)^2 / l^2) - exp (-x^2 / l^2)) / (exp (-p^2 / l^2) - 1)`. -/
noncomputable def rbfRatio₂ (x p l : ℝ) : ℝ :=
  (Real.exp (-(x + p) ^ 2 / l ^ 2) - Real.exp (-x ^ 2 / l ^ 2)) /
    (Real.exp (-p ^ 2 / l ^ 2) - 1)

/-- Definitional equation for `rbfRatio₂`. -/
theorem rbfRatio₂_def (x p l : ℝ) :
    rbfRatio₂ x p l =
      (Real.exp (-(x + p) ^ 2 / l ^ 2) - Real.exp (-x ^ 2 / l ^ 2)) /
        (Real.exp (-p ^ 2 / l ^ 2) - 1) := rfl

private lemma rbfRatio₂_eq_mul_expDiffRatio (x p l : ℝ) :
    rbfRatio₂ x p l =
      Real.exp (-x ^ 2 * (1 / l ^ 2)) *
        expDiffRatio ((x + p) ^ 2 - x ^ 2) (p ^ 2) (1 / l ^ 2) := by
  rw [rbfRatio₂_def, expDiffRatio]
  have hexp : Real.exp (-x ^ 2 * (1 / l ^ 2)) *
      (1 - Real.exp (-((x + p) ^ 2 - x ^ 2) * (1 / l ^ 2))) =
      Real.exp (-x ^ 2 / l ^ 2) - Real.exp (-(x + p) ^ 2 / l ^ 2) := by
    rw [mul_one_sub, ← Real.exp_add]
    have h1 : -x ^ 2 * (1 / l ^ 2) = -x ^ 2 / l ^ 2 := by ring
    have h2 : -x ^ 2 * (1 / l ^ 2) + -((x + p) ^ 2 - x ^ 2) * (1 / l ^ 2) =
        -(x + p) ^ 2 / l ^ 2 := by ring
    rw [h2, h1]
  have h3 : -p ^ 2 * (1 / l ^ 2) = -p ^ 2 / l ^ 2 := by ring
  rw [mul_div_assoc', hexp, h3, ← neg_div_neg_eq]
  ring_nf

/-- For `x, p > 0`, `l ↦ rbfRatio₂ x p l` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_rbfRatio₂ {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    StrictMonoOn (rbfRatio₂ x p) (Set.Ioi 0) := by
  have hB : 0 < p ^ 2 := sq_pos_of_pos hp
  have hBA : p ^ 2 < (x + p) ^ 2 - x ^ 2 := by nlinarith
  have hA : 0 < (x + p) ^ 2 - x ^ 2 := hB.trans hBA
  have hratio_mono : StrictMonoOn
      (fun l ↦ expDiffRatio ((x + p) ^ 2 - x ^ 2) (p ^ 2) (1 / l ^ 2)) (Set.Ioi 0) :=
    (strictAntiOn_expDiffRatio hB hBA).comp strictAntiOn_inv_sq
      fun l (hl : 0 < l) ↦ one_div_pos.mpr (sq_pos_of_pos hl)
  intro l₁ hl₁ l₂ hl₂ hlt
  rw [rbfRatio₂_eq_mul_expDiffRatio, rbfRatio₂_eq_mul_expDiffRatio]
  have h1 : 0 < Real.exp (-x ^ 2 * (1 / l₁ ^ 2)) := Real.exp_pos _
  have h1lt : Real.exp (-x ^ 2 * (1 / l₁ ^ 2)) < Real.exp (-x ^ 2 * (1 / l₂ ^ 2)) := by
    apply Real.exp_lt_exp.mpr
    have hinv := strictAntiOn_inv_sq hl₁ hl₂ hlt
    exact mul_lt_mul_of_neg_left hinv (neg_lt_zero.mpr (sq_pos_of_pos hx))
  have h2 : 0 < expDiffRatio ((x + p) ^ 2 - x ^ 2) (p ^ 2) (1 / l₁ ^ 2) :=
    expDiffRatio_pos hA hB (one_div_pos.mpr (sq_pos_of_pos hl₁))
  have h2lt := hratio_mono hl₁ hl₂ hlt
  exact mul_lt_mul'' h1lt h2lt h1.le h2.le

/-- Injectivity of `l ↦ rbfRatio₂ x p l` on `(0, ∞)` for `x, p > 0`. -/
theorem eq_of_rbfRatio₂_eq {x p l₁ l₂ : ℝ} (hx : 0 < x) (hp : 0 < p)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (h : rbfRatio₂ x p l₁ = rbfRatio₂ x p l₂) : l₁ = l₂ :=
  (strictMonoOn_rbfRatio₂ hx hp).injOn hl₁ hl₂ h

/-- Nonvanishing of the `2 × 2` determinant arising from the `{0, mp, q, mp + q}` branch. -/
theorem det_rbfShift_ne_zero {m p q l₁ l₂ : ℝ} (hmp : 0 < m * p) (hq : 0 < q)
    (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hl : l₁ ≠ l₂) :
    (Real.exp (-(m * p) ^ 2 / l₁ ^ 2) - 1) *
        (Real.exp (-(m * p + q) ^ 2 / l₂ ^ 2) - Real.exp (-q ^ 2 / l₂ ^ 2)) -
      (Real.exp (-(m * p) ^ 2 / l₂ ^ 2) - 1) *
        (Real.exp (-(m * p + q) ^ 2 / l₁ ^ 2) - Real.exp (-q ^ 2 / l₁ ^ 2)) ≠ 0 := by
  intro hdet
  have hd₁ : Real.exp (-(m * p) ^ 2 / l₁ ^ 2) - 1 ≠ 0 := by
    have hneg : -(m * p) ^ 2 / l₁ ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hmp)) (sq_pos_of_pos hl₁)
    linarith [Real.exp_lt_one_iff.mpr hneg]
  have hd₂ : Real.exp (-(m * p) ^ 2 / l₂ ^ 2) - 1 ≠ 0 := by
    have hneg : -(m * p) ^ 2 / l₂ ^ 2 < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hmp)) (sq_pos_of_pos hl₂)
    linarith [Real.exp_lt_one_iff.mpr hneg]
  have hratio : rbfRatio₂ q (m * p) l₁ = rbfRatio₂ q (m * p) l₂ := by
    rw [rbfRatio₂_def, rbfRatio₂_def, add_comm q (m * p)]
    rw [div_eq_div_iff hd₁ hd₂]
    linarith
  exact hl (eq_of_rbfRatio₂_eq hq hmp hl₁ hl₂ hratio)

/-! ## Power-Difference Determinants -/

/-- The `3 × 3` matrix with row `i` equal to `(ζᵢ - 1, ζᵢ ^ a - 1, ζᵢ ^ b - 1)`. -/
noncomputable def rpowDiffMatrix (ζ₁ ζ₂ ζ₃ a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    let ζ := match i with | 0 => ζ₁ | 1 => ζ₂ | 2 => ζ₃
    match j with
    | 0 => ζ - 1
    | 1 => ζ ^ a - 1
    | 2 => ζ ^ b - 1

/-- Definitional equation for `rpowDiffMatrix`. -/
theorem rpowDiffMatrix_def (ζ₁ ζ₂ ζ₃ a b : ℝ) (i j : Fin 3) :
    rpowDiffMatrix ζ₁ ζ₂ ζ₃ a b i j =
      let ζ := match i with | 0 => ζ₁ | 1 => ζ₂ | 2 => ζ₃
      match j with
      | 0 => ζ - 1
      | 1 => ζ ^ a - 1
      | 2 => ζ ^ b - 1 := rfl

private lemma exists_ordered_three {P : ℝ → Prop} {ζ₁ ζ₂ ζ₃ : ℝ}
    (h1 : 1 < ζ₁) (h2 : 1 < ζ₂) (h3 : 1 < ζ₃)
    (h12 : ζ₁ ≠ ζ₂) (h23 : ζ₂ ≠ ζ₃) (h31 : ζ₃ ≠ ζ₁)
    (hp1 : P ζ₁) (hp2 : P ζ₂) (hp3 : P ζ₃) :
    ∃ t₁ t₂ t₃ : ℝ, 1 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ P t₁ ∧ P t₂ ∧ P t₃ := by
  rcases lt_or_gt_of_ne h12 with h12' | h12' <;>
    rcases lt_or_gt_of_ne h23 with h23' | h23' <;>
    rcases lt_or_gt_of_ne h31 with h31' | h31'
  · exact absurd ((h12'.trans h23').trans h31') (lt_irrefl _)
  · exact ⟨ζ₁, ζ₂, ζ₃, h1, h12', h23', hp1, hp2, hp3⟩
  · exact ⟨ζ₃, ζ₁, ζ₂, h3, h31', h12', hp3, hp1, hp2⟩
  · exact ⟨ζ₁, ζ₃, ζ₂, h1, h31', h23', hp1, hp3, hp2⟩
  · exact ⟨ζ₂, ζ₃, ζ₁, h2, h23', h31', hp2, hp3, hp1⟩
  · exact ⟨ζ₂, ζ₁, ζ₃, h2, h12', h31', hp2, hp1, hp3⟩
  · exact ⟨ζ₃, ζ₂, ζ₁, h3, h23', h12', hp3, hp2, hp1⟩
  · exact absurd ((h31'.trans h23').trans h12') (lt_irrefl _)

private lemma eq_zero_of_const_add_mul_rpow_eq_zero {A B p t₁ t₂ : ℝ}
    (hp : 0 < p) (ht₁ : 0 < t₁) (ht : t₁ < t₂)
    (h₁ : A + B * t₁ ^ p = 0) (h₂ : A + B * t₂ ^ p = 0) : B = 0 := by
  have hsub : B * (t₂ ^ p - t₁ ^ p) = 0 := by linarith
  have hpow : t₁ ^ p < t₂ ^ p := Real.rpow_lt_rpow ht₁.le ht hp
  exact (mul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr hpow.ne')

/-- Nonvanishing of `(rpowDiffMatrix ζ₁ ζ₂ ζ₃ a b).det` for `1 < a < b` and distinct
`ζ₁, ζ₂, ζ₃ > 1`. -/
theorem det_rpowDiffMatrix_ne_zero {ζ₁ ζ₂ ζ₃ a b : ℝ} (ha : 1 < a) (hab : a < b)
    (h1 : 1 < ζ₁) (h2 : 1 < ζ₂) (h3 : 1 < ζ₃)
    (h12 : ζ₁ ≠ ζ₂) (h23 : ζ₂ ≠ ζ₃) (h31 : ζ₃ ≠ ζ₁) :
    (rpowDiffMatrix ζ₁ ζ₂ ζ₃ a b).det ≠ 0 := by
  intro hdet
  obtain ⟨u, hu_ne, huv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let h : ℝ → ℝ := fun t ↦ u 0 * (t - 1) + u 1 * (t ^ a - 1) + u 2 * (t ^ b - 1)
  have hrow0 : h ζ₁ = 0 := by
    have := congr_fun huv 0
    simpa [h, Matrix.mulVec, dotProduct, Fin.sum_univ_three, rpowDiffMatrix_def,
      mul_comm] using this
  have hrow1 : h ζ₂ = 0 := by
    have := congr_fun huv 1
    simpa [h, Matrix.mulVec, dotProduct, Fin.sum_univ_three, rpowDiffMatrix_def,
      mul_comm] using this
  have hrow2 : h ζ₃ = 0 := by
    have := congr_fun huv 2
    simpa [h, Matrix.mulVec, dotProduct, Fin.sum_univ_three, rpowDiffMatrix_def,
      mul_comm] using this
  obtain ⟨t₁, t₂, t₃, ht₁, ht₁₂, ht₂₃, hrt₁, hrt₂, hrt₃⟩ :=
    exists_ordered_three (P := fun t ↦ h t = 0) h1 h2 h3 h12 h23 h31 hrow0 hrow1 hrow2
  have hb : 1 < b := ha.trans hab
  let h' : ℝ → ℝ := fun t ↦ u 0 + a * u 1 * t ^ (a - 1) + b * u 2 * t ^ (b - 1)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have d0 : HasDerivAt (fun x ↦ u 0 * (x - 1)) (u 0) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).const_mul (u 0)
    have d1 : HasDerivAt (fun x ↦ u 1 * (x ^ a - 1)) (a * u 1 * t ^ (a - 1)) t := by
      have ha1 := (Real.hasDerivAt_rpow_const (Or.inr ha.le) (x := t)).sub_const 1
      convert ha1.const_mul (u 1) using 1
      ring
    have d2 : HasDerivAt (fun x ↦ u 2 * (x ^ b - 1)) (b * u 2 * t ^ (b - 1)) t := by
      have hb1 := (Real.hasDerivAt_rpow_const (Or.inr hb.le) (x := t)).sub_const 1
      convert hb1.const_mul (u 2) using 1
      ring
    exact (d0.add d1).add d2
  have hh_cont : Continuous h := continuous_iff_continuousAt.mpr fun t ↦ (hh_deriv t).continuousAt
  have h1_root : h 1 = 0 := by simp [h, Real.one_rpow]
  obtain ⟨c₁, hc₁, hc₁'⟩ := exists_hasDerivAt_eq_zero ht₁ hh_cont.continuousOn
    (h1_root.trans hrt₁.symm) fun x _ ↦ hh_deriv x
  obtain ⟨c₂, hc₂, hc₂'⟩ := exists_hasDerivAt_eq_zero ht₁₂ hh_cont.continuousOn
    (hrt₁.trans hrt₂.symm) fun x _ ↦ hh_deriv x
  obtain ⟨c₃, hc₃, hc₃'⟩ := exists_hasDerivAt_eq_zero ht₂₃ hh_cont.continuousOn
    (hrt₂.trans hrt₃.symm) fun x _ ↦ hh_deriv x
  have hc₁_gt : 1 < c₁ := hc₁.1
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hc₂₃ : c₂ < c₃ := hc₂.2.trans hc₃.1
  have hc₂_gt : 1 < c₂ := hc₁_gt.trans hc₁₂
  by_cases hu0 : u 0 = 0
  · have hfactor : ∀ {c : ℝ}, 0 < c → h' c = 0 → a * u 1 + b * u 2 * c ^ (b - a) = 0 := by
      intro c hc hceq
      have hc_a : 0 < c ^ (a - 1) := Real.rpow_pos_of_pos hc _
      have hrpow : c ^ (b - 1) = c ^ (a - 1) * c ^ (b - a) := by
        rw [← Real.rpow_add hc]
        ring_nf
      have hmul : (a * u 1 + b * u 2 * c ^ (b - a)) * c ^ (a - 1) = 0 := by
        calc
          (a * u 1 + b * u 2 * c ^ (b - a)) * c ^ (a - 1)
              = a * u 1 * c ^ (a - 1) + b * u 2 * (c ^ (a - 1) * c ^ (b - a)) := by ring
          _ = u 0 + a * u 1 * c ^ (a - 1) + b * u 2 * c ^ (b - 1) := by rw [← hrpow, hu0, zero_add]
          _ = h' c := rfl
          _ = 0 := hceq
      exact (mul_eq_zero.mp hmul).resolve_right hc_a.ne'
    have hf1 := hfactor (zero_lt_one.trans hc₁_gt) hc₁'
    have hf2 := hfactor (zero_lt_one.trans hc₂_gt) hc₂'
    have hbu2 : b * u 2 = 0 :=
      eq_zero_of_const_add_mul_rpow_eq_zero (sub_pos.mpr hab) (zero_lt_one.trans hc₁_gt) hc₁₂
        hf1 hf2
    have hu2 : u 2 = 0 := (mul_eq_zero.mp hbu2).resolve_left (zero_lt_one.trans hb).ne'
    have hau1 : a * u 1 = 0 := by simpa [hu2] using hf1
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hau1).resolve_left (zero_lt_one.trans ha).ne'
    apply hu_ne
    ext i
    fin_cases i <;> assumption
  · by_cases hu1 : u 1 = 0
    · have hc₁_eq : u 0 + b * u 2 * c₁ ^ (b - 1) = 0 := by simpa [h', hu1] using hc₁'
      have hc₂_eq : u 0 + b * u 2 * c₂ ^ (b - 1) = 0 := by simpa [h', hu1] using hc₂'
      have hbu2 : b * u 2 = 0 :=
        eq_zero_of_const_add_mul_rpow_eq_zero (sub_pos.mpr hb) (zero_lt_one.trans hc₁_gt) hc₁₂
          hc₁_eq hc₂_eq
      exact hu0 (by simpa [hbu2] using hc₁_eq)
    · by_cases hu2 : u 2 = 0
      · have hc₁_eq : u 0 + a * u 1 * c₁ ^ (a - 1) = 0 := by simpa [h', hu2] using hc₁'
        have hc₂_eq : u 0 + a * u 1 * c₂ ^ (a - 1) = 0 := by simpa [h', hu2] using hc₂'
        have hau1 : a * u 1 = 0 :=
          eq_zero_of_const_add_mul_rpow_eq_zero (sub_pos.mpr ha) (zero_lt_one.trans hc₁_gt) hc₁₂
            hc₁_eq hc₂_eq
        exact hu0 (by simpa [hau1] using hc₁_eq)
      · let P₂ : ℝ → ℝ := fun t ↦ 1 + (a * u 1 / u 0) * t ^ (a - 1) + (b * u 2 / u 0) * t ^ (b - 1)
        let P₂' : ℝ → ℝ := fun t ↦
          (a * (a - 1) * u 1 / u 0) * t ^ (a - 2) + (b * (b - 1) * u 2 / u 0) * t ^ (b - 2)
        have hP₂_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt P₂ (P₂' t) t := by
          intro t ht
          have d1 : HasDerivAt (fun x ↦ (a * u 1 / u 0) * x ^ (a - 1))
              ((a * (a - 1) * u 1 / u 0) * t ^ (a - 2)) t := by
            have hr := Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := a - 1)
            convert hr.const_mul (a * u 1 / u 0) using 1
            rw [show a - 1 - 1 = a - 2 by ring]
            ring
          have d2 : HasDerivAt (fun x ↦ (b * u 2 / u 0) * x ^ (b - 1))
              ((b * (b - 1) * u 2 / u 0) * t ^ (b - 2)) t := by
            have hr := Real.hasDerivAt_rpow_const (Or.inl ht.ne') (p := b - 1)
            convert hr.const_mul (b * u 2 / u 0) using 1
            rw [show b - 1 - 1 = b - 2 by ring]
            ring
          convert ((hasDerivAt_const t 1).add d1).add d2 using 1
          ring
        have hP₂_eq : ∀ c, h' c = 0 → P₂ c = 0 := by
          intro c hc
          calc
            P₂ c = (u 0 + a * u 1 * c ^ (a - 1) + b * u 2 * c ^ (b - 1)) / u 0 := by
              dsimp [P₂]
              rw [add_div, add_div, div_self hu0]
              ring
            _ = h' c / u 0 := rfl
            _ = 0 := by simp [hc]
        have hP₂_cont₁ : ContinuousOn P₂ (Set.Icc c₁ c₂) := fun t ht ↦
          (hP₂_deriv (zero_lt_one.trans (hc₁_gt.trans_le ht.1))).continuousAt.continuousWithinAt
        have hP₂_cont₂ : ContinuousOn P₂ (Set.Icc c₂ c₃) := fun t ht ↦
          (hP₂_deriv (zero_lt_one.trans (hc₂_gt.trans_le ht.1))).continuousAt.continuousWithinAt
        obtain ⟨d₁, hd₁, hd₁'⟩ := exists_hasDerivAt_eq_zero hc₁₂ hP₂_cont₁
          ((hP₂_eq c₁ hc₁').trans (hP₂_eq c₂ hc₂').symm)
          fun x hx ↦ hP₂_deriv (zero_lt_one.trans (hc₁_gt.trans hx.1))
        obtain ⟨d₂, hd₂, hd₂'⟩ := exists_hasDerivAt_eq_zero hc₂₃ hP₂_cont₂
          ((hP₂_eq c₂ hc₂').trans (hP₂_eq c₃ hc₃').symm)
          fun x hx ↦ hP₂_deriv (zero_lt_one.trans (hc₂_gt.trans hx.1))
        have hd₁_pos : 0 < d₁ := zero_lt_one.trans (hc₁_gt.trans hd₁.1)
        have hd₂_pos : 0 < d₂ := zero_lt_one.trans (hc₂_gt.trans hd₂.1)
        have hd₁₂ : d₁ < d₂ := hd₁.2.trans hd₂.1
        have hfactor' : ∀ {d : ℝ}, 0 < d → P₂' d = 0 →
            a * (a - 1) * u 1 / u 0 + (b * (b - 1) * u 2 / u 0) * d ^ (b - a) = 0 := by
          intro d hd hdeq
          have hd_a : 0 < d ^ (a - 2) := Real.rpow_pos_of_pos hd _
          have hrpow : d ^ (b - 2) = d ^ (a - 2) * d ^ (b - a) := by
            rw [← Real.rpow_add hd]
            ring_nf
          have hmul : (a * (a - 1) * u 1 / u 0 +
              (b * (b - 1) * u 2 / u 0) * d ^ (b - a)) * d ^ (a - 2) = 0 := by
            calc
              (a * (a - 1) * u 1 / u 0 + (b * (b - 1) * u 2 / u 0) * d ^ (b - a)) * d ^ (a - 2)
                  = (a * (a - 1) * u 1 / u 0) * d ^ (a - 2) +
                      (b * (b - 1) * u 2 / u 0) * (d ^ (a - 2) * d ^ (b - a)) := by ring
              _ = P₂' d := by rw [← hrpow]
              _ = 0 := hdeq
          exact (mul_eq_zero.mp hmul).resolve_right hd_a.ne'
        have hb_coeff : b * (b - 1) * u 2 / u 0 = 0 :=
          eq_zero_of_const_add_mul_rpow_eq_zero (sub_pos.mpr hab) hd₁_pos hd₁₂
            (hfactor' hd₁_pos hd₁') (hfactor' hd₂_pos hd₂')
        have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
        have hb1 : b - 1 ≠ 0 := (sub_pos.mpr hb).ne'
        have hnum0 : b * (b - 1) * u 2 = 0 := (div_eq_zero_iff.mp hb_coeff).resolve_right hu0
        exact hu2 ((mul_eq_zero.mp hnum0).resolve_left (mul_ne_zero hb0 hb1))

/-! ## Two-by-Two Shifted-Power Determinant -/

/-- The `2 × 2` matrix with row `i` equal to `(yᵢ ^ (a - 1) - 1, yᵢ ^ (b - 1) - 1)`. -/
noncomputable def rpowSubOneMatrix (y₁ y₂ a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    let y := if i = 0 then y₁ else y₂
    if j = 0 then y ^ (a - 1) - 1 else y ^ (b - 1) - 1

/-- Definitional equation for `rpowSubOneMatrix`. -/
theorem rpowSubOneMatrix_def (y₁ y₂ a b : ℝ) (i j : Fin 2) :
    rpowSubOneMatrix y₁ y₂ a b i j =
      let y := if i = 0 then y₁ else y₂
      if j = 0 then y ^ (a - 1) - 1 else y ^ (b - 1) - 1 := rfl

private noncomputable def rpowSubOneRatio (α β y : ℝ) : ℝ :=
  (y ^ β - 1) / (y ^ α - 1)

private lemma rpowSubOneAux_pos {α β y : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hy0 : 0 < y) (hy1 : y < 1) :
    0 < (β - α) * y ^ β - β * y ^ (β - α) + α := by
  let g : ℝ → ℝ := fun t ↦ (β - α) * t ^ β - β * t ^ (β - α) + α
  let g' : ℝ → ℝ := fun t ↦ (β - α) * β * t ^ (β - α - 1) * (t ^ α - 1)
  have hg_deriv : ∀ {t : ℝ}, 0 < t → HasDerivAt g (g' t) t := by
    intro t ht
    have d1 : HasDerivAt (fun x ↦ (β - α) * x ^ β) ((β - α) * (β * t ^ (β - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (β - α)
    have d2 : HasDerivAt (fun x ↦ β * x ^ (β - α)) (β * ((β - α) * t ^ (β - α - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul β
    have hrpow : t ^ (β - 1) = t ^ (β - α - 1) * t ^ α := by
      rw [← Real.rpow_add ht]
      ring_nf
    convert (d1.sub d2).add (hasDerivAt_const t α) using 1
    simp only [g', add_zero]
    rw [hrpow]
    ring
  have hg_anti : StrictAntiOn g (Set.Ioc 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1) ?_ ?_
    · intro t ht
      exact (hg_deriv ht.1).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioc] at ht
      rw [(hg_deriv ht.1).deriv]
      have hpow : t ^ α - 1 < 0 := sub_neg.mpr (Real.rpow_lt_one ht.1.le ht.2 hα)
      have hcoeff : 0 < (β - α) * β * t ^ (β - α - 1) :=
        mul_pos (mul_pos (sub_pos.mpr hαβ) (hα.trans hαβ)) (Real.rpow_pos_of_pos ht.1 _)
      exact mul_neg_of_pos_of_neg hcoeff hpow
  have hg1 : g 1 = 0 := by
    simp only [g, Real.one_rpow, mul_one]
    ring
  have hlt := hg_anti ⟨hy0, hy1.le⟩ ⟨zero_lt_one, le_rfl⟩ hy1
  simpa [g, hg1] using hlt

private lemma hasDerivAt_rpowSubOneRatio {α β y : ℝ} (hα : 0 < α)
    (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt (rpowSubOneRatio α β)
      (y ^ (α - 1) * ((β - α) * y ^ β - β * y ^ (β - α) + α) / (y ^ α - 1) ^ 2) y := by
  have hnum : HasDerivAt (fun t ↦ t ^ β - 1) (β * y ^ (β - 1)) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).sub_const 1
  have hden : HasDerivAt (fun t ↦ t ^ α - 1) (α * y ^ (α - 1)) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).sub_const 1
  have hden_ne : y ^ α - 1 ≠ 0 := (sub_neg.mpr (Real.rpow_lt_one hy0.le hy1 hα)).ne
  have hr1 : y ^ (β - 1) = y ^ (α - 1) * y ^ (β - α) := by
    rw [← Real.rpow_add hy0]
    ring_nf
  have hr2 : y ^ (β - α) * y ^ α = y ^ β := by
    rw [← Real.rpow_add hy0]
    ring_nf
  rw [show rpowSubOneRatio α β = (fun t ↦ t ^ β - 1) / (fun t ↦ t ^ α - 1) from rfl]
  convert hnum.div hden hden_ne using 1
  symm
  rw [hr1]
  calc
    (β * (y ^ (α - 1) * y ^ (β - α)) * (y ^ α - 1) - (y ^ β - 1) * (α * y ^ (α - 1))) /
        (y ^ α - 1) ^ 2
        = (y ^ (α - 1) * (β * (y ^ (β - α) * y ^ α) - β * y ^ (β - α) - α * y ^ β + α)) /
            (y ^ α - 1) ^ 2 := by ring
    _ = y ^ (α - 1) * ((β - α) * y ^ β - β * y ^ (β - α) + α) / (y ^ α - 1) ^ 2 := by
        rw [hr2]
        ring

private lemma strictMonoOn_rpowSubOneRatio {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    StrictMonoOn (rpowSubOneRatio α β) (Set.Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro y hy
    exact (hasDerivAt_rpowSubOneRatio hα hy.1 hy.2).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioo] at hy
    rw [(hasDerivAt_rpowSubOneRatio hα hy.1 hy.2).deriv]
    have hpow_pos : 0 < y ^ (α - 1) := Real.rpow_pos_of_pos hy.1 _
    have haux : 0 < (β - α) * y ^ β - β * y ^ (β - α) + α :=
      rpowSubOneAux_pos hα hαβ hy.1 hy.2
    have hden_ne : y ^ α - 1 ≠ 0 := (sub_neg.mpr (Real.rpow_lt_one hy.1.le hy.2 hα)).ne
    exact div_pos (mul_pos hpow_pos haux) (sq_pos_of_ne_zero hden_ne)

/-- Nonvanishing of `(rpowSubOneMatrix y₁ y₂ a b).det` for `0 < y₁, y₂ < 1`, `y₁ ≠ y₂`,
and `1 < a < b`. -/
theorem det_rpowSubOneMatrix_ne_zero {y₁ y₂ a b : ℝ} (hy₁0 : 0 < y₁) (hy₁1 : y₁ < 1)
    (hy₂0 : 0 < y₂) (hy₂1 : y₂ < 1) (hy : y₁ ≠ y₂) (ha : 1 < a) (hab : a < b) :
    (rpowSubOneMatrix y₁ y₂ a b).det ≠ 0 := by
  intro hdet
  have hdet' : (y₁ ^ (a - 1) - 1) * (y₂ ^ (b - 1) - 1) -
      (y₁ ^ (b - 1) - 1) * (y₂ ^ (a - 1) - 1) = 0 := by
    simpa [Matrix.det_fin_two, rpowSubOneMatrix_def] using hdet
  have hα : 0 < a - 1 := sub_pos.mpr ha
  have hαβ : a - 1 < b - 1 := sub_lt_sub_right hab 1
  have hd₁ : y₁ ^ (a - 1) - 1 ≠ 0 := (sub_neg.mpr (Real.rpow_lt_one hy₁0.le hy₁1 hα)).ne
  have hd₂ : y₂ ^ (a - 1) - 1 ≠ 0 := (sub_neg.mpr (Real.rpow_lt_one hy₂0.le hy₂1 hα)).ne
  have hratio : rpowSubOneRatio (a - 1) (b - 1) y₁ = rpowSubOneRatio (a - 1) (b - 1) y₂ := by
    rw [rpowSubOneRatio, rpowSubOneRatio, div_eq_div_iff hd₁ hd₂]
    linarith
  exact hy ((strictMonoOn_rpowSubOneRatio hα hαβ).injOn ⟨hy₁0, hy₁1⟩ ⟨hy₂0, hy₂1⟩ hratio)

end Papers.arxiv_2108_04715
