module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, "On the prescribed-time
   attractivity and frozen-time eigenvalues of linear time-varying systems", arXiv:2112.12120
   (v1), https://arxiv.org/abs/2112.12120, DOI:
   https://doi.org/10.1016/j.automatica.2022.110173. Original paper copyright (c) 2021 Amir
   Shakouri, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2112_12120.FrozenEigenvalues

import PaperLib.Analysis.Complex.FrankRouthHurwitz.LowDegree
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Fourth-Order Prescribed-Time Control Example (Section 4 and Figure 1)

This module formalizes Section 4 (`\eqref{eq:ex:1}`–`\eqref{eq:ex:2}`) and
Figure 1 of Amir Shakouri, *"On the prescribed-time attractivity and frozen-time
eigenvalues of linear time-varying systems"* (`arXiv:2112.12120v1`), proved unconditionally without
relying on the refuted general-dimension Theorem 3:

1. **General `4 × 4` controllable-canonical companion matrices and quartic Routh–Hurwitz**:
   `companionFinFour`, `companionInputFinFour`, `charpoly_companionFinFour`,
   `isHurwitzStable_companionFinFour_iff`, `spectralAbscissa_companionFinFour_lt_zero_iff`, and
   `isControllable_companionFinFour`.
2. **Unstable open-loop fourth-order SISO plant** (`\eqref{eq:ex:1}`):
   `exampleF`, `exampleG`, `isControllable_exampleF_exampleG`, `charpoly_exampleF`,
   `not_isHurwitzStable_exampleF`, and `spectralAbscissa_exampleF_nonneg`.
3. **Prescribed-time state-feedback gain and closed-loop singularity** (`\eqref{eq:ex:2}`):
   `exampleK11`–`exampleK14`, `exampleK`, `exampleClosedLoop`,
   `exampleClosedLoop_eq_companionFinFour`, `tendsto_abs_exampleK_atTop`,
   `hasEntryAbsLimitsAt_exampleClosedLoop`, and `isSingularAt_exampleClosedLoop`.
4. **Frozen-time Hurwitz stability on `[9.34, 10)` and constant switching gain at `t = 9.5`**
   ():
   `isHurwitzStable_exampleClosedLoop_of_mem_Ico`, `eventually_isHurwitzStable_exampleClosedLoop`,
   `isHurwitzStable_exampleClosedLoop_on_Ico_934_10`,
   `spectralAbscissa_exampleClosedLoop_neg_on_Ico_934_10`,
   `not_isHurwitzStable_exampleClosedLoop_zero`, `not_isHurwitzStable_exampleClosedLoop_at_933`,
   `exampleK_at_9_5`, `isHurwitzStable_exampleClosedLoop_at_9_5`,
   `spectralAbscissa_exampleClosedLoop_at_9_5_neg`, `isNonsingularAt_switched_exampleClosedLoop`,
   and `switched_exampleClosedLoop_at_9_5_stabilizes`.
5. **Unconditional prescribed-time attractivity and bounded vanishing control input**:
   `isPTAAt_exampleClosedLoop_one_tenth_at`,
   `isPrescribedTimeAttractive_exampleClosedLoop_one_tenth`, and
   `tendsto_and_bounded_controlInput_exampleClosedLoop_one_tenth`.

## Main declarations

* `Papers.arxiv_2112_12120.companionFinFour`, `Papers.arxiv_2112_12120.companionInputFinFour`,
  `Papers.arxiv_2112_12120.charpoly_companionFinFour`,
  `Papers.arxiv_2112_12120.isHurwitzStable_companionFinFour_iff`,
  `Papers.arxiv_2112_12120.spectralAbscissa_companionFinFour_lt_zero_iff`,
  `Papers.arxiv_2112_12120.isControllable_companionFinFour`.
* `Papers.arxiv_2112_12120.exampleF`, `Papers.arxiv_2112_12120.exampleG`,
  `Papers.arxiv_2112_12120.isControllable_exampleF_exampleG`,
  `Papers.arxiv_2112_12120.charpoly_exampleF`,
  `Papers.arxiv_2112_12120.not_isHurwitzStable_exampleF`,
  `Papers.arxiv_2112_12120.spectralAbscissa_exampleF_nonneg`.
* `Papers.arxiv_2112_12120.exampleK11`, `Papers.arxiv_2112_12120.exampleK12`,
  `Papers.arxiv_2112_12120.exampleK13`, `Papers.arxiv_2112_12120.exampleK14`,
  `Papers.arxiv_2112_12120.exampleK`, `Papers.arxiv_2112_12120.exampleClosedLoop`,
  `Papers.arxiv_2112_12120.exampleClosedLoop_eq_companionFinFour`,
  `Papers.arxiv_2112_12120.tendsto_abs_exampleK_atTop`,
  `Papers.arxiv_2112_12120.hasEntryAbsLimitsAt_exampleClosedLoop`,
  `Papers.arxiv_2112_12120.isSingularAt_exampleClosedLoop`.
* `Papers.arxiv_2112_12120.isHurwitzStable_exampleClosedLoop_of_mem_Ico`,
  `Papers.arxiv_2112_12120.eventually_isHurwitzStable_exampleClosedLoop`,
  `Papers.arxiv_2112_12120.isHurwitzStable_exampleClosedLoop_on_Ico_934_10`,
  `Papers.arxiv_2112_12120.spectralAbscissa_exampleClosedLoop_neg_on_Ico_934_10`,
  `Papers.arxiv_2112_12120.not_isHurwitzStable_exampleClosedLoop_zero`,
  `Papers.arxiv_2112_12120.not_isHurwitzStable_exampleClosedLoop_at_933`,
  `Papers.arxiv_2112_12120.exampleK_at_9_5`,
  `Papers.arxiv_2112_12120.isHurwitzStable_exampleClosedLoop_at_9_5`,
  `Papers.arxiv_2112_12120.spectralAbscissa_exampleClosedLoop_at_9_5_neg`,
  `Papers.arxiv_2112_12120.isNonsingularAt_switched_exampleClosedLoop`,
  `Papers.arxiv_2112_12120.exists_solution_exampleClosedLoop_init_ones`,
  `Papers.arxiv_2112_12120.switched_exampleClosedLoop_at_9_5_stabilizes`,
  `Papers.arxiv_2112_12120.isPTAAt_exampleClosedLoop_one_tenth_at`,
  `Papers.arxiv_2112_12120.isPrescribedTimeAttractive_exampleClosedLoop_one_tenth`,
  `Papers.arxiv_2112_12120.tendsto_and_bounded_controlInput_exampleClosedLoop_one_tenth`.

## Source correspondence

* Source paper: `arXiv:2112.12120v1`, `root.tex`.
* Section 4 (`\eqref{eq:ex:1}`–`\eqref{eq:ex:2}`, ).
-/

public section

namespace Papers.arxiv_2112_12120

open Filter Polynomial Set
open scoped ENNReal Matrix Matrix.Norms.Operator Topology

/-! ### Controllable `4 × 4` Companion Matrices and Quartic Routh–Hurwitz Criterion -/

section CompanionFinFour

/-- The `4 × 4` controllable-canonical companion matrix with last row `[-a₄, -a₃, -a₂, -a₁]` and
unit superdiagonal, corresponding to `X^4 + a₁ X^3 + a₂ X^2 + a₃ X + a₄`. -/
def companionFinFour (a₁ a₂ a₃ a₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i, j with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 3 => 1
    | 3, 0 => -a₄
    | 3, 1 => -a₃
    | 3, 2 => -a₂
    | 3, 3 => -a₁
    | _, _ => 0

/-- Definitional unfolding of `companionFinFour`. -/
theorem companionFinFour_def (a₁ a₂ a₃ a₄ : ℝ) :
    companionFinFour a₁ a₂ a₃ a₄ =
      Matrix.of fun i j : Fin 4 ↦
        match i, j with
        | 0, 1 => 1
        | 1, 2 => 1
        | 2, 3 => 1
        | 3, 0 => -a₄
        | 3, 1 => -a₃
        | 3, 2 => -a₂
        | 3, 3 => -a₁
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `companionFinFour`. -/
@[simp, grind =]
theorem companionFinFour_apply (a₁ a₂ a₃ a₄ : ℝ) (i j : Fin 4) :
    companionFinFour a₁ a₂ a₃ a₄ i j =
      match i, j with
      | 0, 1 => 1
      | 1, 2 => 1
      | 2, 3 => 1
      | 3, 0 => -a₄
      | 3, 1 => -a₃
      | 3, 2 => -a₂
      | 3, 3 => -a₁
      | _, _ => 0 := by rfl

/-- The standard `4 × 1` controllable-canonical input column `[0, 0, 0, 1]ᵀ` on `Fin 4`. -/
def companionInputFinFour : Matrix (Fin 4) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 3 then 1 else 0

/-- Definitional unfolding of `companionInputFinFour`. -/
theorem companionInputFinFour_def :
    companionInputFinFour = Matrix.of fun (i : Fin 4) (_ : Fin 1) ↦ if i = 3 then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `companionInputFinFour`. -/
@[simp, grind =]
theorem companionInputFinFour_apply (i : Fin 4) (j : Fin 1) :
    companionInputFinFour i j = if i = 3 then 1 else 0 := by rfl

/-- The characteristic polynomial of `companionFinFour a₁ a₂ a₃ a₄` is
`X^4 + C a₁ * X^3 + C a₂ * X^2 + C a₃ * X + C a₄`. -/
theorem charpoly_companionFinFour (a₁ a₂ a₃ a₄ : ℝ) :
    (companionFinFour a₁ a₂ a₃ a₄).charpoly =
      X ^ 4 + C a₁ * X ^ 3 + C a₂ * X ^ 2 + C a₃ * X + C a₄ := by
  rw [Matrix.charpoly, Matrix.det_fin_four]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, companionFinFour_apply, Fin.isValue,
    ite_true, Fin.reduceEq, ite_false, map_neg, map_one, map_zero]
  ring

/-- **Quartic Routh–Hurwitz criterion for `companionFinFour`**. -/
theorem isHurwitzStable_companionFinFour_iff (a₁ a₂ a₃ a₄ : ℝ) :
    (companionFinFour a₁ a₂ a₃ a₄).IsHurwitzStable ↔
      0 < a₁ ∧ 0 < a₁ * a₂ - a₃ ∧ 0 < (a₁ * a₂ - a₃) * a₃ - a₁ ^ 2 * a₄ ∧ 0 < a₄ := by
  have hne : (companionFinFour a₁ a₂ a₃ a₄).charpoly ≠ 0 :=
    (Matrix.charpoly_monic (companionFinFour a₁ a₂ a₃ a₄)).ne_zero
  have hbridge :
      (companionFinFour a₁ a₂ a₃ a₄).IsHurwitzStable ↔
        PaperLib.Polynomial.IsHurwitzStable (companionFinFour a₁ a₂ a₃ a₄).charpoly := by
    rw [Matrix.isHurwitzStable_iff, PaperLib.Polynomial.isHurwitzStable_iff, and_iff_right hne]
  rw [hbridge, charpoly_companionFinFour, Polynomial.isHurwitzStable_quartic_iff]

/-- Spectral abscissa form of the quartic Routh–Hurwitz criterion for `companionFinFour`. -/
theorem spectralAbscissa_companionFinFour_lt_zero_iff (a₁ a₂ a₃ a₄ : ℝ) :
    (companionFinFour a₁ a₂ a₃ a₄).spectralAbscissa < 0 ↔
      0 < a₁ ∧ 0 < a₁ * a₂ - a₃ ∧ 0 < (a₁ * a₂ - a₃) * a₃ - a₁ ^ 2 * a₄ ∧ 0 < a₄ := by
  rw [← Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero, isHurwitzStable_companionFinFour_iff]

private lemma companionInputFinFour_transpose_mulVec_zero (w : Fin 4 → ℝ) :
    (companionInputFinFourᵀ *ᵥ w) 0 = w 3 := by
  simp [Matrix.mulVec, dotProduct]

private lemma companionFinFour_transpose_mulVec_of_eq_zero (a₁ a₂ a₃ a₄ : ℝ) {w : Fin 4 → ℝ}
    (hw3 : w 3 = 0) :
    (companionFinFour a₁ a₂ a₃ a₄)ᵀ *ᵥ w = ![0, w 0, w 1, w 2] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, hw3]

/-- For arbitrary real coefficients `a₁, a₂, a₃, a₄ : ℝ`, the controllable-canonical pair
`(companionFinFour a₁ a₂ a₃ a₄, companionInputFinFour)` is Kalman controllable. -/
theorem isControllable_companionFinFour (a₁ a₂ a₃ a₄ : ℝ) :
    Matrix.IsControllable (companionFinFour a₁ a₂ a₃ a₄) companionInputFinFour := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_fin]
  intro v hv
  set A := companionFinFour a₁ a₂ a₃ a₄
  have hk : ∀ k : ℕ, k < 4 → (companionInputFinFourᵀ *ᵥ (Aᵀ ^ k *ᵥ v)) 0 = 0 := by
    intro k hklt
    have h := congrFun (hv ⟨k, hklt⟩) 0
    rwa [Matrix.mulVec_mulVec]
  have hv3 : v 3 = 0 := by
    have h0 := hk 0 (by decide)
    rwa [pow_zero, Matrix.one_mulVec, companionInputFinFour_transpose_mulVec_zero] at h0
  have hw1 : Aᵀ *ᵥ v = ![0, v 0, v 1, v 2] :=
    companionFinFour_transpose_mulVec_of_eq_zero a₁ a₂ a₃ a₄ hv3
  have hv2 : v 2 = 0 := by
    have h1 := hk 1 (by decide)
    rw [pow_one, hw1, companionInputFinFour_transpose_mulVec_zero] at h1
    simpa using h1
  have hw2 : Aᵀ ^ 2 *ᵥ v = ![0, 0, v 0, v 1] := by
    rw [sq, ← Matrix.mulVec_mulVec, hw1]
    exact companionFinFour_transpose_mulVec_of_eq_zero a₁ a₂ a₃ a₄ (by simp [hv2])
  have hv1 : v 1 = 0 := by
    have h2 := hk 2 (by decide)
    rw [hw2, companionInputFinFour_transpose_mulVec_zero] at h2
    simpa using h2
  have hw3 : Aᵀ ^ 3 *ᵥ v = ![0, 0, 0, v 0] := by
    rw [pow_succ' Aᵀ 2, ← Matrix.mulVec_mulVec, hw2]
    exact companionFinFour_transpose_mulVec_of_eq_zero a₁ a₂ a₃ a₄ (by simp [hv1])
  have hv0 : v 0 = 0 := by
    have h3 := hk 3 (by decide)
    rw [hw3, companionInputFinFour_transpose_mulVec_zero] at h3
    simpa using h3
  ext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
  · exact hv3

end CompanionFinFour

/-! ### Section 4: Open-Loop Plant and Prescribed-Time State-Feedback Gain -/

section FourthOrderExample

/-- The unstable `4 × 4` open-loop state matrix `F` (`\eqref{eq:ex:1}`). -/
def exampleF : Matrix (Fin 4) (Fin 4) ℝ :=
  companionFinFour (-40) (-30) (-20) (-10)

/-- Definitional unfolding of `exampleF`. -/
theorem exampleF_def : exampleF = companionFinFour (-40) (-30) (-20) (-10) := by rfl

/-- Entrywise evaluation of `exampleF`. -/
@[simp, grind =]
theorem exampleF_apply (i j : Fin 4) :
    exampleF i j =
      match i, j with
      | 0, 1 => 1
      | 1, 2 => 1
      | 2, 3 => 1
      | 3, 0 => 10
      | 3, 1 => 20
      | 3, 2 => 30
      | 3, 3 => 40
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [exampleF_def]

/-- The `4 × 1` single-input column matrix `G = [0, 0, 0, 1]ᵀ` (`\eqref{eq:ex:1}`). -/
def exampleG : Matrix (Fin 4) (Fin 1) ℝ :=
  companionInputFinFour

/-- Definitional unfolding of `exampleG`. -/
theorem exampleG_def : exampleG = companionInputFinFour := by rfl

/-- Entrywise evaluation of `exampleG`. -/
@[simp, grind =]
theorem exampleG_apply (i : Fin 4) (j : Fin 1) :
    exampleG i j = if i = 3 then 1 else 0 := by rfl

/-- The fourth-order open-loop plant `(exampleF, exampleG)` is Kalman controllable. -/
theorem isControllable_exampleF_exampleG : Matrix.IsControllable exampleF exampleG :=
  isControllable_companionFinFour (-40) (-30) (-20) (-10)

/-- The open-loop characteristic polynomial of `exampleF`. -/
theorem charpoly_exampleF :
    exampleF.charpoly = X ^ 4 - C 40 * X ^ 3 - C 30 * X ^ 2 - C 20 * X - C 10 := by
  rw [exampleF_def, charpoly_companionFinFour]
  simp only [map_neg]
  ring

/-- The open-loop matrix `exampleF` is not Hurwitz stable. -/
theorem not_isHurwitzStable_exampleF : ¬ exampleF.IsHurwitzStable := by
  rw [exampleF_def, isHurwitzStable_companionFinFour_iff]
  norm_num

/-- The open-loop matrix `exampleF` has nonnegative spectral abscissa. -/
theorem spectralAbscissa_exampleF_nonneg : 0 ≤ exampleF.spectralAbscissa := by
  by_contra! h
  exact not_isHurwitzStable_exampleF
    ((Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero exampleF).mpr h)

/-- First scalar component `K₁₁(t, τ) = -1 / (α^4 * (τ - t)^4)` (`\eqref{eq:ex:2}`). -/
noncomputable def exampleK11 (α t τ : ℝ) : ℝ :=
  -1 / (α ^ 4 * (τ - t) ^ 4)

/-- Definitional unfolding of `exampleK11`. -/
theorem exampleK11_def (α t τ : ℝ) : exampleK11 α t τ = -1 / (α ^ 4 * (τ - t) ^ 4) := by rfl

/-- Second scalar component `K₁₂(t, τ)` (`\eqref{eq:ex:2}`). -/
noncomputable def exampleK12 (α t τ : ℝ) : ℝ :=
  (1 / (τ - t) ^ 3) * (-4 / α ^ 3 + 6 / α ^ 2 - 4 / α + 1)

/-- Definitional unfolding of `exampleK12`. -/
theorem exampleK12_def (α t τ : ℝ) :
    exampleK12 α t τ = (1 / (τ - t) ^ 3) * (-4 / α ^ 3 + 6 / α ^ 2 - 4 / α + 1) := by rfl

/-- Third scalar component `K₁₃(t, τ)` (`\eqref{eq:ex:2}`). -/
noncomputable def exampleK13 (α t τ : ℝ) : ℝ :=
  (1 / (τ - t) ^ 2) * (-6 / α ^ 2 + 12 / α - 7)

/-- Definitional unfolding of `exampleK13`. -/
theorem exampleK13_def (α t τ : ℝ) :
    exampleK13 α t τ = (1 / (τ - t) ^ 2) * (-6 / α ^ 2 + 12 / α - 7) := by rfl

/-- Fourth scalar component `K₁₄(t, τ)` (`\eqref{eq:ex:2}`). -/
noncomputable def exampleK14 (α t τ : ℝ) : ℝ :=
  (1 / (τ - t)) * (-4 / α + 6)

/-- Definitional unfolding of `exampleK14`. -/
theorem exampleK14_def (α t τ : ℝ) :
    exampleK14 α t τ = (1 / (τ - t)) * (-4 / α + 6) := by rfl

/-- The `1 × 4` prescribed-time state-feedback row gain matrix `K(t, τ)` (`\eqref{eq:ex:2}`). -/
noncomputable def exampleK (α t τ : ℝ) : Matrix (Fin 1) (Fin 4) ℝ :=
  Matrix.of fun _ j ↦
    match j with
    | 0 => exampleK11 α t τ
    | 1 => exampleK12 α t τ
    | 2 => exampleK13 α t τ
    | 3 => exampleK14 α t τ

/-- Definitional unfolding of `exampleK`. -/
theorem exampleK_def (α t τ : ℝ) :
    exampleK α t τ =
      Matrix.of fun (_ : Fin 1) (j : Fin 4) ↦
        match j with
        | 0 => exampleK11 α t τ
        | 1 => exampleK12 α t τ
        | 2 => exampleK13 α t τ
        | 3 => exampleK14 α t τ := by rfl

/-- Entrywise evaluation of `exampleK`. -/
@[simp, grind =]
theorem exampleK_apply (α t τ : ℝ) (i : Fin 1) (j : Fin 4) :
    exampleK α t τ i j =
      match j with
      | 0 => exampleK11 α t τ
      | 1 => exampleK12 α t τ
      | 2 => exampleK13 α t τ
      | 3 => exampleK14 α t τ := by rfl

/-- The `4 × 4` closed-loop state matrix `A(t, τ) = F + G K(t, τ)`. -/
noncomputable def exampleClosedLoop (α t τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  exampleF + exampleG * exampleK α t τ

/-- Definitional unfolding of `exampleClosedLoop`. -/
theorem exampleClosedLoop_def (α t τ : ℝ) :
    exampleClosedLoop α t τ = exampleF + exampleG * exampleK α t τ := by rfl

/-- Entrywise evaluation of `exampleClosedLoop`. -/
@[simp, grind =]
theorem exampleClosedLoop_apply (α t τ : ℝ) (i j : Fin 4) :
    exampleClosedLoop α t τ i j =
      match i, j with
      | 0, 1 => 1
      | 1, 2 => 1
      | 2, 3 => 1
      | 3, 0 => 10 + exampleK11 α t τ
      | 3, 1 => 20 + exampleK12 α t τ
      | 3, 2 => 30 + exampleK13 α t τ
      | 3, 3 => 40 + exampleK14 α t τ
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [exampleClosedLoop_def, Matrix.mul_apply]

/-- The closed-loop matrix `exampleClosedLoop α t τ` is in controllable-canonical companion form. -/
theorem exampleClosedLoop_eq_companionFinFour (α t τ : ℝ) :
    exampleClosedLoop α t τ =
      companionFinFour
        (-40 - exampleK14 α t τ)
        (-30 - exampleK13 α t τ)
        (-20 - exampleK12 α t τ)
        (-10 - exampleK11 α t τ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma tendsto_const_div_sub_pow_atTop {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : m ≠ 0)
    (τ : ℝ) :
    Tendsto (fun t : ℝ ↦ c / (τ - t) ^ m) (𝓝[<] τ) atTop := by
  have hsub : Tendsto (fun t : ℝ ↦ τ - t) (𝓝[<] τ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_const.sub continuous_id).tendsto' τ 0 (sub_self τ)).mono_left
        nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun t (ht : t < τ) ↦ sub_pos.mpr ht⟩
  have hpow : Tendsto (fun s : ℝ ↦ s ^ m) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_pow m).tendsto' 0 0 (zero_pow hm)).mono_left nhdsWithin_le_nhds,
       eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ pow_pos hs m⟩
  have hinv : Tendsto (fun t : ℝ ↦ ((τ - t) ^ m)⁻¹) (𝓝[<] τ) atTop :=
    tendsto_inv_nhdsGT_zero.comp (hpow.comp hsub)
  simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hc hinv

private lemma tendsto_abs_atTop_of_eq_neg_div {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) {m : ℕ}
    (hm : m ≠ 0) (τ : ℝ) (hf : ∀ t : ℝ, t < τ → f t = -(c / (τ - t) ^ m)) :
    Tendsto (fun t ↦ |f t|) (𝓝[<] τ) atTop := by
  refine (tendsto_const_div_sub_pow_atTop hc hm τ).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
  rw [hf t ht, abs_neg, abs_of_pos (div_pos hc (pow_pos (sub_pos.mpr ht) m))]

/-- At `α = 1 / 10`, every entry of `exampleK (1 / 10) t τ` diverges in magnitude to `+∞` as
`t → τ⁻`. -/
theorem tendsto_abs_exampleK_atTop (τ : ℝ) (j : Fin 4) :
    Tendsto (fun t ↦ |exampleK (1 / 10) t τ 0 j|) (𝓝[<] τ) atTop := by
  fin_cases j
  · refine tendsto_abs_atTop_of_eq_neg_div (c := 10000) (by norm_num) (m := 4) (by decide) τ
      fun t ht ↦ ?_
    have : τ - t ≠ 0 := (sub_pos.mpr ht).ne'
    simp only [Fin.zero_eta, Fin.isValue, exampleK_apply, exampleK11_def]; field_simp; ring
  · refine tendsto_abs_atTop_of_eq_neg_div (c := 3439) (by norm_num) (m := 3) (by decide) τ
      fun t ht ↦ ?_
    have : τ - t ≠ 0 := (sub_pos.mpr ht).ne'
    simp only [Fin.mk_one, Fin.isValue, exampleK_apply, exampleK12_def]; field_simp; ring
  · refine tendsto_abs_atTop_of_eq_neg_div (c := 487) (by norm_num) (m := 2) (by decide) τ
      fun t ht ↦ ?_
    have : τ - t ≠ 0 := (sub_pos.mpr ht).ne'
    simp only [Fin.reduceFinMk, Fin.isValue, exampleK_apply, exampleK13_def]; field_simp; ring
  · refine tendsto_abs_atTop_of_eq_neg_div (c := 34) (by norm_num) (m := 1) (by decide) τ
      fun t ht ↦ ?_
    have : τ - t ≠ 0 := (sub_pos.mpr ht).ne'
    simp only [Fin.reduceFinMk, Fin.isValue, exampleK_apply, exampleK14_def]; field_simp; ring

private lemma tendsto_abs_exampleClosedLoop_row_three_atTop (τ : ℝ) (j : Fin 4) :
    Tendsto (fun t ↦ |exampleClosedLoop (1 / 10) t τ 3 j|) (𝓝[<] τ) atTop := by
  have hdiff : Tendsto (fun t ↦ |exampleK (1 / 10) t τ 0 j| + (-|exampleF 3 j|)) (𝓝[<] τ) atTop :=
    tendsto_atTop_add_const_right _ (-|exampleF 3 j|) (tendsto_abs_exampleK_atTop τ j)
  refine tendsto_atTop_mono (fun t ↦ ?_) hdiff
  have hentry : exampleClosedLoop (1 / 10) t τ 3 j = exampleF 3 j + exampleK (1 / 10) t τ 0 j := by
    fin_cases j <;> simp
  have habs := abs_sub_abs_le_abs_sub (exampleK (1 / 10) t τ 0 j) (-exampleF 3 j)
  have hsub :
      exampleK (1 / 10) t τ 0 j - (-exampleF 3 j) = exampleF 3 j + exampleK (1 / 10) t τ 0 j := by
    ring
  rw [hentry]
  rw [abs_neg, hsub] at habs
  linarith

/-- At `α = 1 / 10`, `exampleClosedLoop (1 / 10)` satisfies `HasEntryAbsLimitsAt` at every `τ`. -/
theorem hasEntryAbsLimitsAt_exampleClosedLoop (τ : ℝ) :
    HasEntryAbsLimitsAt (exampleClosedLoop (1 / 10)) τ := by
  rw [hasEntryAbsLimitsAt_iff]
  intro i j
  fin_cases i
  · exact Or.inl ⟨|exampleF 0 j|, by fin_cases j <;> simp⟩
  · exact Or.inl ⟨|exampleF 1 j|, by fin_cases j <;> simp⟩
  · exact Or.inl ⟨|exampleF 2 j|, by fin_cases j <;> simp⟩
  · exact Or.inr (tendsto_abs_exampleClosedLoop_row_three_atTop τ j)

/-- At `α = 1 / 10`, `exampleClosedLoop (1 / 10)` is singular at every prescribed time `τ`. -/
theorem isSingularAt_exampleClosedLoop (τ : ℝ) :
    IsSingularAt (exampleClosedLoop (1 / 10)) τ := by
  rw [isSingularAt_iff]
  exact ⟨3, 0, tendsto_abs_exampleClosedLoop_row_three_atTop τ 0⟩

/-! ### Frozen-Time Hurwitz Stability on `[9.34, 10)` and Switching at `t = 9.5` -/

/-- For every `τ : ℝ` and every `t ∈ [τ - 33 / 50, τ)`, `exampleClosedLoop (1 / 10) t τ` is
Hurwitz stable. -/
theorem isHurwitzStable_exampleClosedLoop_of_mem_Ico (τ : ℝ) {t : ℝ}
    (ht : t ∈ Ico (τ - 33 / 50) τ) :
    (exampleClosedLoop (1 / 10) t τ).IsHurwitzStable := by
  rw [exampleClosedLoop_eq_companionFinFour, isHurwitzStable_companionFinFour_iff]
  set s : ℝ := τ - t
  have hs_pos : 0 < s := sub_pos.mpr ht.2
  have hs_le : s ≤ 33 / 50 := by linarith [ht.1]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  set u : ℝ := 33 / 50 - s with hu_def
  have hu_nonneg : 0 ≤ u := sub_nonneg.mpr hs_le
  have hu_le : u ≤ 33 / 50 := by linarith [hu_def]
  have ha1 : -40 - exampleK14 (1 / 10) t τ = (34 - 40 * s) / s := by
    rw [exampleK14_def]; change -40 - (1 / s) * (-4 / (1 / 10 : ℝ) + 6) = _; field_simp; ring
  have ha2 : -30 - exampleK13 (1 / 10) t τ = (487 - 30 * s ^ 2) / s ^ 2 := by
    rw [exampleK13_def]
    change -30 - (1 / s ^ 2) * (-6 / (1 / 10 : ℝ) ^ 2 + 12 / (1 / 10) - 7) = _
    field_simp; ring
  have ha3 : -20 - exampleK12 (1 / 10) t τ = (3439 - 20 * s ^ 3) / s ^ 3 := by
    rw [exampleK12_def]
    change -20 - (1 / s ^ 3) * (-4 / (1 / 10 : ℝ) ^ 3 + 6 / (1 / 10) ^ 2 - 4 / (1 / 10) + 1) = _
    field_simp; ring
  have ha4 : -10 - exampleK11 (1 / 10) t τ = (10000 - 10 * s ^ 4) / s ^ 4 := by
    rw [exampleK11_def]; change -10 - (-1 / ((1 / 10 : ℝ) ^ 4 * s ^ 4)) = _; field_simp; ring
  rw [ha1, ha2, ha3, ha4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_pos (by linarith) hs_pos
  · have hEq :
        ((34 - 40 * s) / s) * ((487 - 30 * s ^ 2) / s ^ 2) - (3439 - 20 * s ^ 3) / s ^ 3 =
          (1053957 / 6250 + (2404013 / 125) * u + u ^ 2 * (6978 / 5 - 1220 * u)) / s ^ 3 := by
      have hsu : s = 33 / 50 - u := by linarith
      field_simp; rw [hsu]; ring
    rw [hEq]
    refine div_pos ?_ (pow_pos hs_pos 3)
    have h1 : 0 ≤ u ^ 2 * (6978 / 5 - 1220 * u) := mul_nonneg (sq_nonneg u) (by linarith)
    linarith
  · have hEq :
        (((34 - 40 * s) / s) * ((487 - 30 * s ^ 2) / s ^ 2) - (3439 - 20 * s ^ 3) / s ^ 3) *
            ((3439 - 20 * s ^ 3) / s ^ 3) -
          ((34 - 40 * s) / s) ^ 2 * ((10000 - 10 * s ^ 4) / s ^ 4) =
          (57393390851 / 39062500 +
            u * (23419343525384 / 390625 - (33484469123 / 3125) * u - (614292784 / 125) * u ^ 2) +
            (1619172 / 5) * u ^ 4 +
            u ^ 5 * (40064 - 8400 * u)) / s ^ 6 := by
      have hsu : s = 33 / 50 - u := by linarith
      field_simp; rw [hsu]; ring
    rw [hEq]
    refine div_pos ?_ (pow_pos hs_pos 6)
    have hu2_le : u ^ 2 ≤ (33 / 50) ^ 2 := by nlinarith
    have hq :
        0 ≤ 23419343525384 / 390625 - (33484469123 / 3125) * u - (614292784 / 125) * u ^ 2 := by
      linarith
    have hterm1 :
        0 ≤ u * (23419343525384 / 390625 - (33484469123 / 3125) * u -
          (614292784 / 125) * u ^ 2) := mul_nonneg hu_nonneg hq
    have hterm2 : 0 ≤ (1619172 / 5 : ℝ) * u ^ 4 := by positivity
    have hterm3 : 0 ≤ u ^ 5 * (40064 - 8400 * u) :=
      mul_nonneg (pow_nonneg hu_nonneg 5) (by linarith)
    linarith
  · have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs_pos.le (by linarith)
    exact div_pos (by linarith) (pow_pos hs_pos 4)

/-- For every `τ : ℝ`, `exampleClosedLoop (1 / 10) t τ` is eventually Hurwitz stable as `t → τ⁻`. -/
theorem eventually_isHurwitzStable_exampleClosedLoop (τ : ℝ) :
    ∀ᶠ t in 𝓝[<] τ, (exampleClosedLoop (1 / 10) t τ).IsHurwitzStable := by
  filter_upwards [Ico_mem_nhdsLT (by linarith : τ - 33 / 50 < τ)] with t ht
  exact isHurwitzStable_exampleClosedLoop_of_mem_Ico τ ht

/-- At `α = 1 / 10` and `τ = 10`, `exampleClosedLoop (1 / 10) t 10` is Hurwitz stable on
`[9.34, 10)`. -/
theorem isHurwitzStable_exampleClosedLoop_on_Ico_934_10 :
    ∀ t ∈ Ico (934 / 100 : ℝ) 10, (exampleClosedLoop (1 / 10) t 10).IsHurwitzStable := by
  intro t ht
  refine isHurwitzStable_exampleClosedLoop_of_mem_Ico 10 ?_
  rwa [show (10 : ℝ) - 33 / 50 = 934 / 100 by norm_num]

/-- At `α = 1 / 10` and `τ = 10`, the frozen-time spectral abscissa is strictly negative on
`[9.34, 10)`. -/
theorem spectralAbscissa_exampleClosedLoop_neg_on_Ico_934_10 :
    ∀ t ∈ Ico (934 / 100 : ℝ) 10, (exampleClosedLoop (1 / 10) t 10).spectralAbscissa < 0 := by
  intro t ht
  exact (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero _).mp
    (isHurwitzStable_exampleClosedLoop_on_Ico_934_10 t ht)

/-- At `t = 0` (`α = 1 / 10`, `τ = 10`), `exampleClosedLoop (1 / 10) 0 10` is not Hurwitz stable. -/
theorem not_isHurwitzStable_exampleClosedLoop_zero :
    ¬ (exampleClosedLoop (1 / 10) 0 10).IsHurwitzStable := by
  rw [exampleClosedLoop_eq_companionFinFour, isHurwitzStable_companionFinFour_iff, exampleK14_def]
  norm_num

/-- Two-decimal sharpness of the threshold `9.34`: at `t = 9.33`,
`exampleClosedLoop (1 / 10) (933 / 100) 10` is not Hurwitz stable. -/
theorem not_isHurwitzStable_exampleClosedLoop_at_933 :
    ¬ (exampleClosedLoop (1 / 10) (933 / 100) 10).IsHurwitzStable := by
  rw [exampleClosedLoop_eq_companionFinFour, isHurwitzStable_companionFinFour_iff,
    exampleK11_def, exampleK12_def, exampleK13_def, exampleK14_def]
  norm_num

/-- Explicit evaluation of `K(9.5, 10) = -![160000, 27512, 1948, 68]` (`root.tex:337`). -/
theorem exampleK_at_9_5 :
    exampleK (1 / 10) (19 / 2) 10 = Matrix.of fun _ ↦ ![-160000, -27512, -1948, -68] := by
  ext i j
  fin_cases i
  fin_cases j <;> simp [exampleK11_def, exampleK12_def, exampleK13_def, exampleK14_def] <;> norm_num

/-- At `t = 9.5` (`α = 1 / 10`, `τ = 10`), the constant frozen closed-loop matrix is Hurwitz
stable. -/
theorem isHurwitzStable_exampleClosedLoop_at_9_5 :
    (exampleClosedLoop (1 / 10) (19 / 2) 10).IsHurwitzStable :=
  isHurwitzStable_exampleClosedLoop_on_Ico_934_10 (19 / 2) (by constructor <;> norm_num)

/-- At `t = 9.5`, the frozen closed-loop spectral abscissa is strictly negative. -/
theorem spectralAbscissa_exampleClosedLoop_at_9_5_neg :
    (exampleClosedLoop (1 / 10) (19 / 2) 10).spectralAbscissa < 0 :=
  spectralAbscissa_exampleClosedLoop_neg_on_Ico_934_10 (19 / 2) (by constructor <;> norm_num)

/-- Switching `exampleClosedLoop α` at any `t_s < τ` yields a nonsingular system at `τ`. -/
theorem isNonsingularAt_switched_exampleClosedLoop (α t_s τ : ℝ) (ht_s : t_s < τ) :
    IsNonsingularAt (switchedMatrix (exampleClosedLoop α) t_s) τ :=
  isNonsingularAt_switchedMatrix (exampleClosedLoop α) ht_s

private lemma continuousOn_exampleK (α τ : ℝ) :
    ContinuousOn (fun t ↦ exampleK α t τ) (Ico 0 τ) := by
  have hsub : ContinuousOn (fun t : ℝ ↦ τ - t) (Ico 0 τ) := continuousOn_const.sub continuousOn_id
  have hne : ∀ t ∈ Ico 0 τ, τ - t ≠ 0 := fun t ht ↦ sub_ne_zero.mpr ht.2.ne'
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  fin_cases i; fin_cases j <;> simp only [exampleK_apply]
  · simp only [exampleK11_def]
    by_cases hα : α = 0
    · subst hα; simp [continuousOn_const]
    · exact continuousOn_const.div (continuousOn_const.mul (hsub.pow 4))
        fun t ht ↦ mul_ne_zero (pow_ne_zero 4 hα) (pow_ne_zero 4 (hne t ht))
  · simp only [exampleK12_def]
    exact (continuousOn_const.div (hsub.pow 3) fun t ht ↦ pow_ne_zero 3 (hne t ht)).mul
      continuousOn_const
  · simp only [exampleK13_def]
    exact (continuousOn_const.div (hsub.pow 2) fun t ht ↦ pow_ne_zero 2 (hne t ht)).mul
      continuousOn_const
  · simp only [exampleK14_def]
    exact (continuousOn_const.div hsub hne).mul continuousOn_const

/-- For every `α` and `τ : ℝ`, the fourth-order closed-loop system `exampleClosedLoop α` admits a
classical solution on `[0, τ)` starting from the Section 4 initial state `x(0) = ![1, 1, 1, 1]`
(`root.tex:337`). -/
theorem exists_solution_exampleClosedLoop_init_ones (α τ : ℝ) :
    ∃ x₀ : ℝ → Fin 4 → ℝ, x₀ 0 = ![1, 1, 1, 1] ∧
      IsLTVSolutionOn (exampleClosedLoop α) τ x₀ := by
  have hA : ContinuousOn (fun t ↦ exampleClosedLoop α t τ) (Ico 0 τ) := by
    simp only [exampleClosedLoop_def]
    exact continuousOn_const.add
      ((continuous_const.matrix_mul continuous_id).comp_continuousOn (continuousOn_exampleK α τ))
  obtain ⟨Φ, _, hΦ0, _, _, _, hΦ_deriv, _⟩ := fundamental_and_inverse_on_Ico hA
  let v : Fin 4 → ℝ := ![1, 1, 1, 1]
  refine ⟨fun t ↦ Φ t *ᵥ v, by dsimp only [v]; rw [hΦ0, Matrix.one_mulVec], ?_⟩
  rw [isLTVSolutionOn_iff]
  intro t ht
  let mvCLM : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun M ↦ M *ᵥ v
      map_add' := fun M N ↦ Matrix.add_mulVec M N v
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M v
      cont := continuous_id.matrix_mulVec continuous_const }
  exact (mvCLM.hasFDerivAt.comp_hasDerivWithinAt t (hΦ_deriv t ht)).congr_deriv
    (Matrix.mulVec_mulVec v (exampleClosedLoop α t τ) (Φ t)).symm

/-- Switching the fourth-order prescribed-time state-feedback controller `exampleK (1 / 10)` at
`t_s = 19 / 2 = 9.5 ∈ [9.34, 10)` (`τ = 10`) for any classical pre-switch solution `x₀` yields a
continuous, nonsingular switched trajectory that solves the closed-loop ODE before and after `9.5`
and converges to `0` together with its globally bounded control input on `[0, ∞)`. -/
theorem switched_exampleClosedLoop_at_9_5_stabilizes
    {x₀ : ℝ → Fin 4 → ℝ} (hx₀ : IsLTVSolutionOn (exampleClosedLoop (1 / 10)) 10 x₀) :
    let x := switchedTrajectory (exampleClosedLoop (1 / 10)) x₀ (19 / 2) 10
    IsNonsingularAt
        (fun t τ' ↦ exampleF + exampleG * switchedGain (exampleK (1 / 10)) (19 / 2) t τ') 10 ∧
      ContinuousOn x (Ici (0 : ℝ)) ∧
      (∀ t ∈ Ico (0 : ℝ) (19 / 2),
        HasDerivWithinAt x (exampleClosedLoop (1 / 10) t 10 *ᵥ x t) (Ico 0 (19 / 2)) t) ∧
      (∀ t > (19 / 2 : ℝ), HasDerivAt x (exampleClosedLoop (1 / 10) (19 / 2) 10 *ᵥ x t) t) ∧
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (x t)‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖WithLp.toLp 2 (switchedGain (exampleK (1 / 10)) (19 / 2) t 10 *ᵥ x t)‖)
        atTop (𝓝 0) ∧
      ∃ B ≥ 0, ∀ t ∈ Ici (0 : ℝ),
        ‖WithLp.toLp 2 (switchedGain (exampleK (1 / 10)) (19 / 2) t 10 *ᵥ x t)‖ ≤ B := by
  have ht_s : (19 / 2 : ℝ) ∈ Ico (0 : ℝ) 10 := by constructor <;> norm_num
  have hsub : Icc (0 : ℝ) (19 / 2) ⊆ Ico (0 : ℝ) 10 := fun t ht ↦
    ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
  have hx₀_cont_Ico : ContinuousOn x₀ (Ico (0 : ℝ) 10) :=
    fun t ht ↦ (isLTVSolutionOn_iff.mp hx₀ t ht).continuousWithinAt
  have hx₀_cont : ContinuousOn x₀ (Icc (0 : ℝ) (19 / 2)) := hx₀_cont_Ico.mono hsub
  have hK_cont : ContinuousOn (fun t ↦ exampleK (1 / 10) t 10) (Icc (0 : ℝ) (19 / 2)) :=
    (continuousOn_exampleK (1 / 10) 10).mono hsub
  have hu_cont : ContinuousOn (fun t ↦ ‖WithLp.toLp 2 (exampleK (1 / 10) t 10 *ᵥ x₀ t)‖)
      (Icc (0 : ℝ) (19 / 2)) :=
    continuous_norm.comp_continuousOn
      ((PiLp.continuous_toLp 2 _).comp_continuousOn
        ((continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn
          (hK_cont.prodMk hx₀_cont)))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 19 / 2)).bddAbove_image hu_cont
  have hu₀_le : ∀ t ∈ Ico (0 : ℝ) (19 / 2),
      ‖WithLp.toLp 2 (exampleK (1 / 10) t 10 *ᵥ x₀ t)‖ ≤ max 0 M₀ := fun t ht ↦
    (hM₀ ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩).trans (le_max_right 0 M₀)
  obtain ⟨hns, hx_zero, hu_zero, hB⟩ :=
    switched_feedback_stabilizes_and_bounded_input ht_s
      isHurwitzStable_exampleClosedLoop_at_9_5 (le_max_left 0 M₀) hu₀_le
  exact ⟨hns, continuousOn_switchedTrajectory ht_s.1 hx₀_cont,
    fun t ht ↦ hasDerivWithinAt_switchedTrajectory_of_lt ht_s.2 hx₀ ht,
    fun _ ht ↦ hasDerivAt_switchedTrajectory_of_gt ht, hx_zero, hu_zero, hB⟩

/-! ### Unconditional Prescribed-Time Attractivity and Vanishing Control Input -/

private noncomputable def exDesingZ (τ : ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) : Fin 4 → ℝ :=
  let s := τ - t
  ![s⁻¹ ^ 7 * x t 0,
    40 * s⁻¹ ^ 7 * x t 0 + 4 * s⁻¹ ^ 6 * x t 1,
    1600 * s⁻¹ ^ 7 * x t 0 + 304 * s⁻¹ ^ 6 * x t 1 + 16 * s⁻¹ ^ 5 * x t 2,
    64000 * s⁻¹ ^ 7 * x t 0 + 17344 * s⁻¹ ^ 6 * x t 1 + 1728 * s⁻¹ ^ 5 * x t 2 +
      64 * s⁻¹ ^ 4 * x t 3]

private lemma exDesing_inv_x {τ t : ℝ} (hs : τ - t ≠ 0) (x : ℝ → Fin 4 → ℝ) :
    let z := exDesingZ τ x t
    x t 0 = (τ - t) ^ 7 * z 0 ∧
    x t 1 = (τ - t) ^ 6 * ((1 / 4) * z 1 - 10 * z 0) ∧
    x t 2 = (τ - t) ^ 5 * (90 * z 0 - (19 / 4) * z 1 + (1 / 16) * z 2) ∧
    x t 3 = (τ - t) ^ 4 *
      (-720 * z 0 + (121 / 2) * z 1 - (27 / 16) * z 2 + (1 / 64) * z 3) := by
  dsimp only [exDesingZ]
  have h1 : (τ - t) * (τ - t)⁻¹ = 1 := mul_inv_cancel₀ hs
  have hp : ∀ k : ℕ, (τ - t) ^ k * (τ - t)⁻¹ ^ k = 1 := fun k ↦ by
    rw [← mul_pow, h1, one_pow]
  have h0 : x t 0 = (τ - t) ^ 7 * ((τ - t)⁻¹ ^ 7 * x t 0) := by
    rw [← mul_assoc, hp 7, one_mul]
  have h1' : x t 1 = (τ - t) ^ 6 * ((1 / 4) * (40 * (τ - t)⁻¹ ^ 7 * x t 0 +
      4 * (τ - t)⁻¹ ^ 6 * x t 1) - 10 * ((τ - t)⁻¹ ^ 7 * x t 0)) := by
    have : (τ - t) ^ 6 * ((1 / 4) * (40 * (τ - t)⁻¹ ^ 7 * x t 0 +
        4 * (τ - t)⁻¹ ^ 6 * x t 1) - 10 * ((τ - t)⁻¹ ^ 7 * x t 0)) =
        (τ - t) ^ 6 * (τ - t)⁻¹ ^ 6 * x t 1 := by ring
    rw [this, hp 6, one_mul]
  have h2' : x t 2 = (τ - t) ^ 5 * (90 * ((τ - t)⁻¹ ^ 7 * x t 0) -
      (19 / 4) * (40 * (τ - t)⁻¹ ^ 7 * x t 0 + 4 * (τ - t)⁻¹ ^ 6 * x t 1) +
      (1 / 16) * (1600 * (τ - t)⁻¹ ^ 7 * x t 0 + 304 * (τ - t)⁻¹ ^ 6 * x t 1 +
        16 * (τ - t)⁻¹ ^ 5 * x t 2)) := by
    have : (τ - t) ^ 5 * (90 * ((τ - t)⁻¹ ^ 7 * x t 0) -
        (19 / 4) * (40 * (τ - t)⁻¹ ^ 7 * x t 0 + 4 * (τ - t)⁻¹ ^ 6 * x t 1) +
        (1 / 16) * (1600 * (τ - t)⁻¹ ^ 7 * x t 0 + 304 * (τ - t)⁻¹ ^ 6 * x t 1 +
          16 * (τ - t)⁻¹ ^ 5 * x t 2)) = (τ - t) ^ 5 * (τ - t)⁻¹ ^ 5 * x t 2 := by ring
    rw [this, hp 5, one_mul]
  have h3' : x t 3 = (τ - t) ^ 4 * (-720 * ((τ - t)⁻¹ ^ 7 * x t 0) +
      (121 / 2) * (40 * (τ - t)⁻¹ ^ 7 * x t 0 + 4 * (τ - t)⁻¹ ^ 6 * x t 1) -
      (27 / 16) * (1600 * (τ - t)⁻¹ ^ 7 * x t 0 + 304 * (τ - t)⁻¹ ^ 6 * x t 1 +
        16 * (τ - t)⁻¹ ^ 5 * x t 2) +
      (1 / 64) * (64000 * (τ - t)⁻¹ ^ 7 * x t 0 + 17344 * (τ - t)⁻¹ ^ 6 * x t 1 +
        1728 * (τ - t)⁻¹ ^ 5 * x t 2 + 64 * (τ - t)⁻¹ ^ 4 * x t 3)) := by
    have : (τ - t) ^ 4 * (-720 * ((τ - t)⁻¹ ^ 7 * x t 0) +
        (121 / 2) * (40 * (τ - t)⁻¹ ^ 7 * x t 0 + 4 * (τ - t)⁻¹ ^ 6 * x t 1) -
        (27 / 16) * (1600 * (τ - t)⁻¹ ^ 7 * x t 0 + 304 * (τ - t)⁻¹ ^ 6 * x t 1 +
          16 * (τ - t)⁻¹ ^ 5 * x t 2) +
        (1 / 64) * (64000 * (τ - t)⁻¹ ^ 7 * x t 0 + 17344 * (τ - t)⁻¹ ^ 6 * x t 1 +
          1728 * (τ - t)⁻¹ ^ 5 * x t 2 + 64 * (τ - t)⁻¹ ^ 4 * x t 3)) =
        (τ - t) ^ 4 * (τ - t)⁻¹ ^ 4 * x t 3 := by ring
    rw [this, hp 4, one_mul]
  exact ⟨h0, h1', h2', h3'⟩

private lemma hasDerivWithinAt_sub_inv_pow {τ t : ℝ} (ht : t < τ) (m : ℕ) :
    HasDerivWithinAt (fun r ↦ (τ - r)⁻¹ ^ m) ((m : ℝ) * (τ - t)⁻¹ ^ (m + 1)) (Ico 0 τ) t := by
  have h1 : HasDerivWithinAt (fun r ↦ τ - r) (-1) (Ico 0 τ) t := by
    simpa using (hasDerivWithinAt_id t (Ico 0 τ)).const_sub τ
  have h2 : HasDerivWithinAt (fun r ↦ (τ - r)⁻¹) ((τ - t)⁻¹ ^ 2) (Ico 0 τ) t := by
    convert h1.inv (sub_ne_zero.mpr ht.ne') using 1
    simp [inv_pow]
  rcases m with _ | m
  · simp [hasDerivWithinAt_const]
  · convert h2.pow (m + 1) using 1
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]; ring

private noncomputable def exDesingRem (τ : ℝ) (x : ℝ → Fin 4 → ℝ) (r : ℝ) : ℝ :=
  64 * (τ - r)⁻¹ ^ 4 * (10 * x r 0 + 20 * x r 1 + 30 * x r 2 + 40 * x r 3)

private lemma exDesingZ_hasDerivWithinAt {τ : ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : IsLTVSolutionOn (exampleClosedLoop (1 / 10)) τ x) {r : ℝ} (hr : r ∈ Ico 0 τ) :
    HasDerivWithinAt (fun u ↦ exDesingZ τ x u 0)
        ((τ - r)⁻¹ * (-3 * exDesingZ τ x r 0 + (1 / 4) * exDesingZ τ x r 1)) (Ico 0 τ) r ∧
      HasDerivWithinAt (fun u ↦ exDesingZ τ x u 1)
        ((τ - r)⁻¹ * (-3 * exDesingZ τ x r 1 + (1 / 4) * exDesingZ τ x r 2)) (Ico 0 τ) r ∧
      HasDerivWithinAt (fun u ↦ exDesingZ τ x u 2)
        ((τ - r)⁻¹ * (-3 * exDesingZ τ x r 2 + (1 / 4) * exDesingZ τ x r 3)) (Ico 0 τ) r ∧
      HasDerivWithinAt (fun u ↦ exDesingZ τ x u 3)
        ((τ - r)⁻¹ * (-3 * exDesingZ τ x r 3) + exDesingRem τ x r) (Ico 0 τ) r := by
  have hs : τ - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
  have hcoord : ∀ i : Fin 4,
      HasDerivWithinAt (fun u ↦ x u i) ((exampleClosedLoop (1 / 10) r τ *ᵥ x r) i) (Ico 0 τ) r :=
    fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).hasFDerivAt
      |>.comp_hasDerivWithinAt r (isLTVSolutionOn_iff.mp hx r hr)
  have hx0' : (exampleClosedLoop (1 / 10) r τ *ᵥ x r) 0 = x r 1 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hx1' : (exampleClosedLoop (1 / 10) r τ *ᵥ x r) 1 = x r 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hx2' : (exampleClosedLoop (1 / 10) r τ *ᵥ x r) 2 = x r 3 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hx3' : (exampleClosedLoop (1 / 10) r τ *ᵥ x r) 3 =
      (10 - 10000 * (τ - r)⁻¹ ^ 4) * x r 0 + (20 - 3439 * (τ - r)⁻¹ ^ 3) * x r 1 +
      (30 - 487 * (τ - r)⁻¹ ^ 2) * x r 2 + (40 - 34 * (τ - r)⁻¹) * x r 3 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue, exampleClosedLoop_apply,
      exampleK11_def, exampleK12_def, exampleK13_def, exampleK14_def]
    field_simp; ring
  have hd0 := hx0' ▸ hcoord 0; have hd1 := hx1' ▸ hcoord 1
  have hd2 := hx2' ▸ hcoord 2; have hd3 := hx3' ▸ hcoord 3
  have hp7 := hasDerivWithinAt_sub_inv_pow hr.2 7; have hp6 := hasDerivWithinAt_sub_inv_pow hr.2 6
  have hp5 := hasDerivWithinAt_sub_inv_pow hr.2 5; have hp4 := hasDerivWithinAt_sub_inv_pow hr.2 4
  have hz0 : ∀ u, exDesingZ τ x u 0 = (τ - u)⁻¹ ^ 7 * x u 0 := fun _ ↦ rfl
  have hz1 : ∀ u, exDesingZ τ x u 1 = 40 * (τ - u)⁻¹ ^ 7 * x u 0 + 4 * (τ - u)⁻¹ ^ 6 * x u 1 :=
    fun _ ↦ rfl
  have hz2 : ∀ u, exDesingZ τ x u 2 =
      1600 * (τ - u)⁻¹ ^ 7 * x u 0 + 304 * (τ - u)⁻¹ ^ 6 * x u 1 +
        16 * (τ - u)⁻¹ ^ 5 * x u 2 := fun _ ↦ rfl
  have hz3 : ∀ u, exDesingZ τ x u 3 =
      64000 * (τ - u)⁻¹ ^ 7 * x u 0 + 17344 * (τ - u)⁻¹ ^ 6 * x u 1 +
        1728 * (τ - u)⁻¹ ^ 5 * x u 2 + 64 * (τ - u)⁻¹ ^ 4 * x u 3 := fun _ ↦ rfl
  have hf0 : (fun u ↦ exDesingZ τ x u 0) = (fun u ↦ (τ - u)⁻¹ ^ 7) * (fun u ↦ x u 0) := rfl
  have hf1 : (fun u ↦ exDesingZ τ x u 1) =
      (fun u ↦ 40 * ((fun v ↦ (τ - v)⁻¹ ^ 7) * (fun v ↦ x v 0)) u) +
        (fun u ↦ 4 * ((fun v ↦ (τ - v)⁻¹ ^ 6) * (fun v ↦ x v 1)) u) := by
    ext u; simp only [Pi.add_apply, Pi.mul_apply]; rw [hz1 u]; ring
  have hf2 : (fun u ↦ exDesingZ τ x u 2) =
      ((fun u ↦ 1600 * ((fun v ↦ (τ - v)⁻¹ ^ 7) * (fun v ↦ x v 0)) u) +
        (fun u ↦ 304 * ((fun v ↦ (τ - v)⁻¹ ^ 6) * (fun v ↦ x v 1)) u)) +
        (fun u ↦ 16 * ((fun v ↦ (τ - v)⁻¹ ^ 5) * (fun v ↦ x v 2)) u) := by
    ext u; simp only [Pi.add_apply, Pi.mul_apply]; rw [hz2 u]; ring
  have hf3 : (fun u ↦ exDesingZ τ x u 3) =
      (((fun u ↦ 64000 * ((fun v ↦ (τ - v)⁻¹ ^ 7) * (fun v ↦ x v 0)) u) +
        (fun u ↦ 17344 * ((fun v ↦ (τ - v)⁻¹ ^ 6) * (fun v ↦ x v 1)) u)) +
        (fun u ↦ 1728 * ((fun v ↦ (τ - v)⁻¹ ^ 5) * (fun v ↦ x v 2)) u)) +
        (fun u ↦ 64 * ((fun v ↦ (τ - v)⁻¹ ^ 4) * (fun v ↦ x v 3)) u) := by
    ext u; simp only [Pi.add_apply, Pi.mul_apply]; rw [hz3 u]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hf0]
    refine (hp7.mul hd0).congr_deriv ?_
    rw [hz0, hz1]; simp only [pow_succ]; ring
  · rw [hf1]
    refine (((hp7.mul hd0).const_mul 40).add ((hp6.mul hd1).const_mul 4)).congr_deriv ?_
    rw [hz1, hz2]; simp only [pow_succ]; ring
  · rw [hf2]
    refine ((((hp7.mul hd0).const_mul 1600).add ((hp6.mul hd1).const_mul 304)).add
      ((hp5.mul hd2).const_mul 16)).congr_deriv ?_
    rw [hz2, hz3]; simp only [pow_succ]; ring
  · rw [hf3]
    refine (((((hp7.mul hd0).const_mul 64000).add ((hp6.mul hd1).const_mul 17344)).add
      ((hp5.mul hd2).const_mul 1728)).add ((hp4.mul hd3).const_mul 64)).congr_deriv ?_
    rw [hz3]; dsimp only [exDesingRem]; simp only [pow_succ]; ring

private lemma abs_exDesingRem_le {τ : ℝ} (x : ℝ → Fin 4 → ℝ) {r : ℝ} (hr : r ∈ Ico 0 τ) :
    |exDesingRem τ x r| ≤ 64 * 32000 * (max (1 : ℝ) τ) ^ 3 *
      (|exDesingZ τ x r 0| + |exDesingZ τ x r 1| + |exDesingZ τ x r 2| + |exDesingZ τ x r 3|) := by
  have hs_pos : 0 < τ - r := sub_pos.mpr hr.2
  obtain ⟨hx0, hx1, hx2, hx3⟩ := exDesing_inv_x hs_pos.ne' x
  have hinv : (τ - r)⁻¹ * (τ - r) = 1 := inv_mul_cancel₀ hs_pos.ne'
  set s := τ - r; set M := max (1 : ℝ) τ
  set z0 := exDesingZ τ x r 0; set z1 := exDesingZ τ x r 1
  set z2 := exDesingZ τ x r 2; set z3 := exDesingZ τ x r 3
  have hM1 : 1 ≤ M := le_max_left 1 τ
  have hsM : s ≤ M := (sub_le_self τ hr.1).trans (le_max_right 1 τ)
  have hs1_le : s ≤ M ^ 3 := hsM.trans (le_self_pow₀ hM1 (by decide))
  have hs2_le : s ^ 2 ≤ M ^ 3 :=
    (pow_le_pow_left₀ hs_pos.le hsM 2).trans (pow_le_pow_right₀ hM1 (by decide))
  have hs3_le : s ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ hs_pos.le hsM 3
  have h1_le : 1 ≤ M ^ 3 := one_le_pow₀ hM1
  have hs3_pos : 0 < s ^ 3 := pow_pos hs_pos 3
  have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
  have hrem : exDesingRem τ x r =
      64 * ((10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800) * z0 +
        (5 * s ^ 2 - (285 / 2) * s + 2420) * z1 + ((15 / 8) * s - 135 / 2) * z2 +
          (5 / 8) * z3) := by
    dsimp only [exDesingRem, z0, z1, z2, z3, s]; rw [hx0, hx1, hx2, hx3]
    calc 64 * s⁻¹ ^ 4 * (10 * (s ^ 7 * exDesingZ τ x r 0) +
          20 * (s ^ 6 * ((1 / 4) * exDesingZ τ x r 1 - 10 * exDesingZ τ x r 0)) +
          30 * (s ^ 5 * (90 * exDesingZ τ x r 0 - (19 / 4) * exDesingZ τ x r 1 +
            (1 / 16) * exDesingZ τ x r 2)) +
          40 * (s ^ 4 * (-720 * exDesingZ τ x r 0 + (121 / 2) * exDesingZ τ x r 1 -
            (27 / 16) * exDesingZ τ x r 2 + (1 / 64) * exDesingZ τ x r 3)))
        = 64 * (s⁻¹ * s) ^ 4 * ((10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800) *
            exDesingZ τ x r 0 + (5 * s ^ 2 - (285 / 2) * s + 2420) * exDesingZ τ x r 1 +
            ((15 / 8) * s - 135 / 2) * exDesingZ τ x r 2 +
            (5 / 8) * exDesingZ τ x r 3) := by ring
      _ = _ := by rw [hinv, one_pow, mul_one]
  have hc0 : |10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800| ≤ 32000 * M ^ 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hc1 : |5 * s ^ 2 - (285 / 2) * s + 2420| ≤ 32000 * M ^ 3 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hc2 : |(15 / 8) * s - 135 / 2| ≤ 32000 * M ^ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc3 : |(5 / 8 : ℝ)| ≤ 32000 * M ^ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [hrem, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 64)]
  have h1 := abs_add_le ((10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800) * z0 +
    (5 * s ^ 2 - (285 / 2) * s + 2420) * z1 + ((15 / 8) * s - 135 / 2) * z2) ((5 / 8) * z3)
  have h2 := abs_add_le ((10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800) * z0 +
    (5 * s ^ 2 - (285 / 2) * s + 2420) * z1) (((15 / 8) * s - 135 / 2) * z2)
  have h3 := abs_add_le ((10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800) * z0)
    ((5 * s ^ 2 - (285 / 2) * s + 2420) * z1)
  simp only [abs_mul] at h1 h2 h3
  have hsum : |10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800| * |z0| +
      |5 * s ^ 2 - (285 / 2) * s + 2420| * |z1| + |(15 / 8) * s - 135 / 2| * |z2| +
      |(5 / 8 : ℝ)| * |z3| ≤ 32000 * M ^ 3 * (|z0| + |z1| + |z2| + |z3|) := by
    calc |10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800| * |z0| +
          |5 * s ^ 2 - (285 / 2) * s + 2420| * |z1| + |(15 / 8) * s - 135 / 2| * |z2| +
          |(5 / 8 : ℝ)| * |z3|
        ≤ (32000 * M ^ 3) * |z0| + (32000 * M ^ 3) * |z1| + (32000 * M ^ 3) * |z2| +
          (32000 * M ^ 3) * |z3| := by
          gcongr
      _ = 32000 * M ^ 3 * (|z0| + |z1| + |z2| + |z3|) := by ring
  calc 64 * |(10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800) * z0 +
        (5 * s ^ 2 - (285 / 2) * s + 2420) * z1 + ((15 / 8) * s - 135 / 2) * z2 +
        (5 / 8) * z3|
      ≤ 64 * (|10 * s ^ 3 - 200 * s ^ 2 + 2700 * s - 28800| * |z0| +
          |5 * s ^ 2 - (285 / 2) * s + 2420| * |z1| + |(15 / 8) * s - 135 / 2| * |z2| +
          |(5 / 8 : ℝ)| * |z3|) := by gcongr; linarith
    _ ≤ 64 * (32000 * M ^ 3 * (|z0| + |z1| + |z2| + |z3|)) := by gcongr
    _ = 64 * 32000 * M ^ 3 * (|z0| + |z1| + |z2| + |z3|) := by ring

private noncomputable def exDesingE (τ : ℝ) (x : ℝ → Fin 4 → ℝ) (r : ℝ) : ℝ :=
  exDesingZ τ x r 0 ^ 2 + exDesingZ τ x r 1 ^ 2 + exDesingZ τ x r 2 ^ 2 + exDesingZ τ x r 3 ^ 2

private noncomputable def exDesingE' (τ : ℝ) (x : ℝ → Fin 4 → ℝ) (r : ℝ) : ℝ :=
  2 * exDesingZ τ x r 0 * ((τ - r)⁻¹ * (-3 * exDesingZ τ x r 0 + (1 / 4) * exDesingZ τ x r 1)) +
    2 * exDesingZ τ x r 1 *
      ((τ - r)⁻¹ * (-3 * exDesingZ τ x r 1 + (1 / 4) * exDesingZ τ x r 2)) +
    2 * exDesingZ τ x r 2 *
      ((τ - r)⁻¹ * (-3 * exDesingZ τ x r 2 + (1 / 4) * exDesingZ τ x r 3)) +
    2 * exDesingZ τ x r 3 * ((τ - r)⁻¹ * (-3 * exDesingZ τ x r 3) + exDesingRem τ x r)

private lemma exDesingEnergyDeriv_le {τ : ℝ} (x : ℝ → Fin 4 → ℝ) {r : ℝ} (hr : r ∈ Ico 0 τ) :
    exDesingE' τ x r ≤
      (-5 * (τ - r)⁻¹ + 5 * (64 * 32000 * (max (1 : ℝ) τ) ^ 3)) * exDesingE τ x r := by
  set z0 := exDesingZ τ x r 0; set z1 := exDesingZ τ x r 1
  set z2 := exDesingZ τ x r 2; set z3 := exDesingZ τ x r 3
  set rem := exDesingRem τ x r
  set CF : ℝ := 64 * 32000 * (max (1 : ℝ) τ) ^ 3
  set E := exDesingE τ x r
  set E' := exDesingE' τ x r
  have hE_nn : 0 ≤ E := by dsimp only [E, exDesingE]; positivity
  have hrem_le := abs_exDesingRem_le x hr
  have hs_inv_pos : 0 < (τ - r)⁻¹ := inv_pos.mpr (sub_pos.mpr hr.2)
  have hcross : z0 * z1 + z1 * z2 + z2 * z3 ≤ E := by
    have hpos : 0 ≤ z0 ^ 2 + (z0 - z1) ^ 2 + (z1 - z2) ^ 2 + (z2 - z3) ^ 2 + z3 ^ 2 := by
      positivity
    have hid : z0 ^ 2 + (z0 - z1) ^ 2 + (z1 - z2) ^ 2 + (z2 - z3) ^ 2 + z3 ^ 2 =
        2 * E - 2 * (z0 * z1 + z1 * z2 + z2 * z3) := by dsimp only [E, exDesingE]; ring
    linarith
  have hlinear : (τ - r)⁻¹ * (-6 * E + (1 / 2) * (z0 * z1 + z1 * z2 + z2 * z3)) ≤
      -5 * (τ - r)⁻¹ * E := by
    have h2 := mul_le_mul_of_nonneg_left
      (by linarith : -6 * E + (1 / 2) * (z0 * z1 + z1 * z2 + z2 * z3) ≤ -5 * E) hs_inv_pos.le
    linarith
  have hrem_bound : 2 * z3 * rem ≤ 5 * CF * E := by
    have hCF_nn : 0 ≤ CF := by dsimp only [CF]; positivity
    have h1 : 2 * z3 * rem ≤ 2 * |z3| * |rem| := by
      calc 2 * z3 * rem ≤ |2 * z3 * rem| := le_abs_self _
        _ = 2 * |z3| * |rem| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h3 : 2 * |z3| * (|z0| + |z1| + |z2| + |z3|) ≤ 5 * E := by
      have hpos : 0 ≤ (|z3| - |z0|) ^ 2 + (|z3| - |z1|) ^ 2 + (|z3| - |z2|) ^ 2 +
          4 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2) := by positivity
      have hid : (|z3| - |z0|) ^ 2 + (|z3| - |z1|) ^ 2 + (|z3| - |z2|) ^ 2 +
          4 * (z0 ^ 2 + z1 ^ 2 + z2 ^ 2) = 5 * E - 2 * |z3| * (|z0| + |z1| + |z2| + |z3|) := by
        dsimp only [E, exDesingE]; rw [← sq_abs z0, ← sq_abs z1, ← sq_abs z2, ← sq_abs z3]; ring
      linarith
    calc 2 * z3 * rem ≤ 2 * |z3| * |rem| := h1
      _ ≤ 2 * |z3| * (CF * (|z0| + |z1| + |z2| + |z3|)) := by gcongr
      _ = CF * (2 * |z3| * (|z0| + |z1| + |z2| + |z3|)) := by ring
      _ ≤ CF * (5 * E) := by gcongr
      _ = 5 * CF * E := by ring
  have hsplit : E' =
      (τ - r)⁻¹ * (-6 * E + (1 / 2) * (z0 * z1 + z1 * z2 + z2 * z3)) + 2 * z3 * rem := by
    dsimp only [E', E, exDesingE', exDesingE]; ring
  linarith

private lemma exDesingWeighted_le_zero {τ : ℝ} {x : ℝ → Fin 4 → ℝ}
    (hx : IsLTVSolutionOn (exampleClosedLoop (1 / 10)) τ x) {t : ℝ} (ht : t ∈ Ico 0 τ) :
    let CF : ℝ := 64 * 32000 * (max (1 : ℝ) τ) ^ 3
    (τ - t)⁻¹ ^ 5 * Real.exp (-5 * CF * t) * exDesingE τ x t ≤ τ⁻¹ ^ 5 * exDesingE τ x 0 := by
  set CF : ℝ := 64 * 32000 * (max (1 : ℝ) τ) ^ 3
  set g : ℝ → ℝ := ((fun r ↦ (τ - r)⁻¹ ^ 5) * (fun u ↦ Real.exp (-5 * CF * u))) * exDesingE τ x
  set g' : ℝ → ℝ := fun r ↦
    (τ - r)⁻¹ ^ 5 * Real.exp (-5 * CF * r) * ((5 * (τ - r)⁻¹ - 5 * CF) * exDesingE τ x r +
      exDesingE' τ x r)
  have hg_deriv : ∀ r ∈ Ico 0 τ, HasDerivWithinAt g (g' r) (Ico 0 τ) r := fun r hr ↦ by
    obtain ⟨hz0, hz1, hz2, hz3⟩ := exDesingZ_hasDerivWithinAt hx hr
    have hE_eq : exDesingE τ x =
        (((fun r ↦ exDesingZ τ x r 0 ^ 2) + (fun r ↦ exDesingZ τ x r 1 ^ 2)) +
          (fun r ↦ exDesingZ τ x r 2 ^ 2)) + (fun r ↦ exDesingZ τ x r 3 ^ 2) := by
      ext u; simp [exDesingE]
    have hE : HasDerivWithinAt (exDesingE τ x) (exDesingE' τ x r) (Ico 0 τ) r := by
      rw [hE_eq]
      refine ((((hz0.pow 2).add (hz1.pow 2)).add (hz2.pow 2)).add (hz3.pow 2)).congr_deriv ?_
      dsimp only [exDesingE']; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have hexp : HasDerivWithinAt (fun u ↦ Real.exp (-5 * CF * u))
        (-5 * CF * Real.exp (-5 * CF * r)) (Ico 0 τ) r := by
      simpa [mul_comm] using (((hasDerivAt_id r).const_mul (-5 * CF)).exp).hasDerivWithinAt
    refine (((hasDerivWithinAt_sub_inv_pow hr.2 5).mul hexp).mul hE).congr_deriv ?_
    dsimp only [g']; simp only [Nat.cast_ofNat, Pi.mul_apply]; ring
  have hgt_le : g t ≤ g 0 := by
    by_cases ht0 : t = 0
    · rw [ht0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hcont : ContinuousOn g (Icc 0 t) := fun r hr ↦
        (hg_deriv r ⟨hr.1, hr.2.trans_lt ht.2⟩).continuousWithinAt.mono fun s hs ↦
          ⟨hs.1, hs.2.trans_lt ht.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' ht_pos hcont fun r hr ↦
        (hg_deriv r ⟨hr.1.le, hr.2.trans ht.2⟩).hasDerivAt (Ico_mem_nhds hr.1 (hr.2.trans ht.2))
      have hpos : 0 ≤ (τ - c)⁻¹ ^ 5 * Real.exp (-5 * CF * c) :=
        mul_nonneg (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr (hc.2.trans ht.2).le)) 5)
          (Real.exp_pos _).le
      have hE_deriv := exDesingEnergyDeriv_le x ⟨hc.1.le, hc.2.trans ht.2⟩
      have hfactor : (5 * (τ - c)⁻¹ - 5 * CF) * exDesingE τ x c + exDesingE' τ x c ≤ 0 := by
        dsimp only [CF] at hE_deriv ⊢; linarith
      have hgc : g' c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos hfactor
      rw [hslope, sub_zero] at hgc
      linarith [(div_le_iff₀ ht_pos).mp (by simpa using hgc)]
  simpa only [g, Pi.mul_apply, sub_zero, mul_zero, Real.exp_zero, mul_one] using hgt_le

private lemma abs_exDesingZ_le_of_isLTVSolutionOn {τ : ℝ} (hτ : 0 < τ) {x : ℝ → Fin 4 → ℝ}
    (hx : IsLTVSolutionOn (exampleClosedLoop (1 / 10)) τ x) :
    ∃ B_z ≥ 0, ∀ t ∈ Ico 0 τ, ∀ i : Fin 4, |exDesingZ τ x t i| ≤ B_z := by
  set CF : ℝ := 64 * 32000 * (max (1 : ℝ) τ) ^ 3
  set K_E : ℝ := τ⁻¹ ^ 5 * exDesingE τ x 0 * Real.exp (5 * CF * τ)
  have hE0_nn : 0 ≤ exDesingE τ x 0 := by dsimp only [exDesingE]; positivity
  have hKE : 0 ≤ K_E := by dsimp only [K_E]; positivity
  refine ⟨Real.sqrt (K_E * τ ^ 5), Real.sqrt_nonneg _, fun t ht i ↦ ?_⟩
  have hgt := exDesingWeighted_le_zero hx ht
  have hs_pos : 0 < τ - t := sub_pos.mpr ht.2
  have hCF_nn : 0 ≤ CF := by dsimp only [CF]; positivity
  have hmul := mul_le_mul_of_nonneg_right hgt
    (mul_nonneg (pow_nonneg hs_pos.le 5) (Real.exp_pos (5 * CF * t)).le)
  have hlhs : (τ - t)⁻¹ ^ 5 * Real.exp (-5 * CF * t) * exDesingE τ x t *
      ((τ - t) ^ 5 * Real.exp (5 * CF * t)) = exDesingE τ x t := by
    calc (τ - t)⁻¹ ^ 5 * Real.exp (-5 * CF * t) * exDesingE τ x t *
          ((τ - t) ^ 5 * Real.exp (5 * CF * t))
        = ((τ - t)⁻¹ * (τ - t)) ^ 5 * (Real.exp (-5 * CF * t) * Real.exp (5 * CF * t)) *
            exDesingE τ x t := by ring
      _ = exDesingE τ x t := by
        rw [inv_mul_cancel₀ hs_pos.ne', one_pow, ← Real.exp_add,
          show -5 * CF * t + 5 * CF * t = 0 by ring, Real.exp_zero, one_mul, one_mul]
  have hexp_le : Real.exp (5 * CF * t) ≤ Real.exp (5 * CF * τ) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le (mul_nonneg (by norm_num) hCF_nn))
  have hcoeff_nn : 0 ≤ τ⁻¹ ^ 5 * exDesingE τ x 0 :=
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hτ.le) 5) hE0_nn
  have hrhs : τ⁻¹ ^ 5 * exDesingE τ x 0 * ((τ - t) ^ 5 * Real.exp (5 * CF * t)) ≤
      K_E * (τ - t) ^ 5 := by
    calc τ⁻¹ ^ 5 * exDesingE τ x 0 * ((τ - t) ^ 5 * Real.exp (5 * CF * t))
        = τ⁻¹ ^ 5 * exDesingE τ x 0 * Real.exp (5 * CF * t) * (τ - t) ^ 5 := by ring
      _ ≤ τ⁻¹ ^ 5 * exDesingE τ x 0 * Real.exp (5 * CF * τ) * (τ - t) ^ 5 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hcoeff_nn)
          (pow_nonneg hs_pos.le 5)
      _ = K_E * (τ - t) ^ 5 := rfl
  have hEt : exDesingE τ x t ≤ K_E * τ ^ 5 :=
    (hlhs ▸ hmul.trans hrhs).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs_pos.le (sub_le_self τ ht.1) 5) hKE)
  have hsq_le : ∀ y : ℝ, y ^ 2 ≤ exDesingE τ x t → |y| ≤ Real.sqrt (K_E * τ ^ 5) :=
    fun y hy ↦ Real.sqrt_sq_eq_abs y ▸ Real.sqrt_le_sqrt (hy.trans hEt)
  have h0 : exDesingZ τ x t 0 ^ 2 ≤ exDesingE τ x t := by
    dsimp only [exDesingE]; linarith [sq_nonneg (exDesingZ τ x t 1),
      sq_nonneg (exDesingZ τ x t 2), sq_nonneg (exDesingZ τ x t 3)]
  have h1 : exDesingZ τ x t 1 ^ 2 ≤ exDesingE τ x t := by
    dsimp only [exDesingE]; linarith [sq_nonneg (exDesingZ τ x t 0),
      sq_nonneg (exDesingZ τ x t 2), sq_nonneg (exDesingZ τ x t 3)]
  have h2 : exDesingZ τ x t 2 ^ 2 ≤ exDesingE τ x t := by
    dsimp only [exDesingE]; linarith [sq_nonneg (exDesingZ τ x t 0),
      sq_nonneg (exDesingZ τ x t 1), sq_nonneg (exDesingZ τ x t 3)]
  have h3 : exDesingZ τ x t 3 ^ 2 ≤ exDesingE τ x t := by
    dsimp only [exDesingE]; linarith [sq_nonneg (exDesingZ τ x t 0),
      sq_nonneg (exDesingZ τ x t 1), sq_nonneg (exDesingZ τ x t 2)]
  fin_cases i
  · exact hsq_le _ h0
  · exact hsq_le _ h1
  · exact hsq_le _ h2
  · exact hsq_le _ h3

private lemma tendsto_sub_pow_nhdsLT (τ : ℝ) (m : ℕ) (hm : m ≠ 0) :
    Tendsto (fun t : ℝ ↦ (τ - t) ^ m) (𝓝[<] τ) (𝓝 0) := by
  have hsub : Tendsto (fun t : ℝ ↦ τ - t) (𝓝[<] τ) (𝓝 0) :=
    ((continuous_const.sub continuous_id).tendsto' τ 0 (sub_self τ)).mono_left nhdsWithin_le_nhds
  simpa [zero_pow hm] using hsub.pow m

private lemma abs_x_coord_le_of_exDesingZ_bound {τ B_z : ℝ} (hτ : 0 < τ) (hBz : 0 ≤ B_z)
    {x : ℝ → Fin 4 → ℝ} (hZ : ∀ t ∈ Ico 0 τ, ∀ i : Fin 4, |exDesingZ τ x t i| ≤ B_z)
    {t : ℝ} (ht : t ∈ Ico 0 τ) (i : Fin 4) :
    |x t i| ≤ (1 + τ ^ 3) * 1000 * B_z * (τ - t) ^ 4 := by
  have hs_pos : 0 < τ - t := sub_pos.mpr ht.2
  have hs_le : τ - t ≤ τ := sub_le_self τ ht.1
  have hs_le_one : τ - t ≤ 1 + τ ^ 3 ∧ (τ - t) ^ 2 ≤ 1 + τ ^ 3 ∧
      (τ - t) ^ 3 ≤ 1 + τ ^ 3 := by
    by_cases hτ1 : τ ≤ 1
    · have hs1' : τ - t ≤ 1 := hs_le.trans hτ1
      have hpow2 : (τ - t) ^ 2 ≤ 1 := pow_le_one₀ hs_pos.le hs1'
      have hpow3 : (τ - t) ^ 3 ≤ 1 := pow_le_one₀ hs_pos.le hs1'
      have hτ3 : 0 ≤ τ ^ 3 := pow_nonneg hτ.le 3
      exact ⟨by linarith, by linarith, by linarith⟩
    · have h1τ : 1 ≤ τ := le_of_not_ge hτ1
      have hτ_le3 : τ ≤ τ ^ 3 := le_self_pow₀ h1τ (by decide)
      have hτ2_le3 : τ ^ 2 ≤ τ ^ 3 := pow_le_pow_right₀ h1τ (by decide)
      have hpow2 : (τ - t) ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le 2
      have hpow3 : (τ - t) ^ 3 ≤ τ ^ 3 := pow_le_pow_left₀ hs_pos.le hs_le 3
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨hs1, hs2, hs3⟩ := hs_le_one
  have h1 : 1 ≤ 1 + τ ^ 3 := by linarith [pow_nonneg hτ.le 3]
  obtain ⟨hx0, hx1, hx2, hx3⟩ := exDesing_inv_x hs_pos.ne' x
  have hb0 := abs_le.mp (hZ t ht 0); have hb1 := abs_le.mp (hZ t ht 1)
  have hb2 := abs_le.mp (hZ t ht 2); have hb3 := abs_le.mp (hZ t ht 3)
  have hs4_nn : 0 ≤ (τ - t) ^ 4 := pow_nonneg hs_pos.le 4
  have h1τ3_nn : 0 ≤ 1 + τ ^ 3 := by linarith
  have hB_nn : 0 ≤ 1000 * B_z := by linarith
  have h0 : |x t 0| ≤ (1 + τ ^ 3) * 1000 * B_z * (τ - t) ^ 4 := by
    rw [hx0, abs_mul, abs_of_pos (pow_pos hs_pos 7),
      show (τ - t) ^ 7 = (τ - t) ^ 3 * (τ - t) ^ 4 by ring]
    have htri : |exDesingZ τ x t 0| ≤ 1000 * B_z := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (τ - t) ^ 3 * (τ - t) ^ 4 * |exDesingZ τ x t 0|
        = (τ - t) ^ 3 * |exDesingZ τ x t 0| * (τ - t) ^ 4 := by ring
      _ ≤ (1 + τ ^ 3) * (1000 * B_z) * (τ - t) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hs3 htri (abs_nonneg _) h1τ3_nn) hs4_nn
      _ = (1 + τ ^ 3) * 1000 * B_z * (τ - t) ^ 4 := by ring
  have h1' : |x t 1| ≤ (1 + τ ^ 3) * 1000 * B_z * (τ - t) ^ 4 := by
    rw [hx1, abs_mul, abs_of_pos (pow_pos hs_pos 6),
      show (τ - t) ^ 6 = (τ - t) ^ 2 * (τ - t) ^ 4 by ring]
    have htri : |(1 / 4) * exDesingZ τ x t 1 - 10 * exDesingZ τ x t 0| ≤ 1000 * B_z :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc (τ - t) ^ 2 * (τ - t) ^ 4 * |(1 / 4) * exDesingZ τ x t 1 - 10 * exDesingZ τ x t 0|
        = (τ - t) ^ 2 * |(1 / 4) * exDesingZ τ x t 1 - 10 * exDesingZ τ x t 0| * (τ - t) ^ 4 := by
          ring
      _ ≤ (1 + τ ^ 3) * (1000 * B_z) * (τ - t) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hs2 htri (abs_nonneg _) h1τ3_nn) hs4_nn
      _ = (1 + τ ^ 3) * 1000 * B_z * (τ - t) ^ 4 := by ring
  have h2' : |x t 2| ≤ (1 + τ ^ 3) * 1000 * B_z * (τ - t) ^ 4 := by
    rw [hx2, abs_mul, abs_of_pos (pow_pos hs_pos 5),
      show (τ - t) ^ 5 = (τ - t) * (τ - t) ^ 4 by ring]
    have htri : |90 * exDesingZ τ x t 0 - (19 / 4) * exDesingZ τ x t 1 +
        (1 / 16) * exDesingZ τ x t 2| ≤ 1000 * B_z := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (τ - t) * (τ - t) ^ 4 *
          |90 * exDesingZ τ x t 0 - (19 / 4) * exDesingZ τ x t 1 + (1 / 16) * exDesingZ τ x t 2|
        = (τ - t) *
            |90 * exDesingZ τ x t 0 - (19 / 4) * exDesingZ τ x t 1 + (1 / 16) * exDesingZ τ x t 2| *
            (τ - t) ^ 4 := by ring
      _ ≤ (1 + τ ^ 3) * (1000 * B_z) * (τ - t) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hs1 htri (abs_nonneg _) h1τ3_nn) hs4_nn
      _ = (1 + τ ^ 3) * 1000 * B_z * (τ - t) ^ 4 := by ring
  have h3' : |x t 3| ≤ (1 + τ ^ 3) * 1000 * B_z * (τ - t) ^ 4 := by
    rw [hx3, abs_mul, abs_of_pos (pow_pos hs_pos 4)]
    have htri : |-720 * exDesingZ τ x t 0 + (121 / 2) * exDesingZ τ x t 1 -
        (27 / 16) * exDesingZ τ x t 2 + (1 / 64) * exDesingZ τ x t 3| ≤ 1000 * B_z :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc (τ - t) ^ 4 * |-720 * exDesingZ τ x t 0 + (121 / 2) * exDesingZ τ x t 1 -
          (27 / 16) * exDesingZ τ x t 2 + (1 / 64) * exDesingZ τ x t 3|
        ≤ (τ - t) ^ 4 * (1000 * B_z) := mul_le_mul_of_nonneg_left htri hs4_nn
      _ ≤ (τ - t) ^ 4 * ((1 + τ ^ 3) * (1000 * B_z)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hB_nn h1) hs4_nn
      _ = (1 + τ ^ 3) * 1000 * B_z * (τ - t) ^ 4 := by ring
  fin_cases i
  · exact h0
  · exact h1'
  · exact h2'
  · exact h3'

/-- At `α = 1 / 10`, the fourth-order closed-loop system `exampleClosedLoop (1 / 10)` is
prescribed-time attractive at every settling time `τ > 0`. -/
theorem isPTAAt_exampleClosedLoop_one_tenth_at {τ : ℝ} (hτ : 0 < τ) :
    IsPTAAt (exampleClosedLoop (1 / 10)) τ := by
  rw [isPTAAt_iff]
  refine ⟨hτ, fun x hx ↦ ?_⟩
  obtain ⟨B_z, hBz, hZ⟩ := abs_exDesingZ_le_of_isLTVSolutionOn hτ hx
  have hx_coord : ∀ i : Fin 4, Tendsto (fun t ↦ x t i) (𝓝[<] τ) (𝓝 0) := fun i ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_sub_pow_nhdsLT τ 4 (by decide)).const_mul ((1 + τ ^ 3) * 1000 * B_z))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ico_mem_nhdsLT hτ] with t ht
    simpa only [Real.norm_eq_abs] using abs_x_coord_le_of_exDesingZ_bound hτ hBz hZ ht i
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  have hpi := ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.continuous.tendsto 0).comp
    (tendsto_pi_nhds.mpr hx_coord)
  rwa [map_zero] at hpi

/-- At `α = 1 / 10`, the fourth-order closed-loop system `exampleClosedLoop (1 / 10)` is
prescribed-time attractive (`IsPrescribedTimeAttractive (exampleClosedLoop (1 / 10))`). -/
theorem isPrescribedTimeAttractive_exampleClosedLoop_one_tenth :
    IsPrescribedTimeAttractive (exampleClosedLoop (1 / 10)) :=
  isPrescribedTimeAttractive_iff.mpr fun _ hτ ↦ isPTAAt_exampleClosedLoop_one_tenth_at hτ

/-- For every `τ > 0` and every classical solution `x` on `[0, τ)` of `exampleClosedLoop (1 / 10)`,
the feedback control input `u(t) = K(t, τ) x(t)` converges to `0` as `t → τ⁻` and is uniformly
bounded on `[0, τ)`. -/
theorem tendsto_and_bounded_controlInput_exampleClosedLoop_one_tenth {τ : ℝ} (hτ : 0 < τ)
    {x : ℝ → Fin 4 → ℝ} (hx : IsLTVSolutionOn (exampleClosedLoop (1 / 10)) τ x) :
    Tendsto (fun t ↦ ‖WithLp.toLp 2 (exampleK (1 / 10) t τ *ᵥ x t)‖) (𝓝[<] τ) (𝓝 0) ∧
      ∃ M ≥ 0, ∀ t ∈ Ico 0 τ, ‖WithLp.toLp 2 (exampleK (1 / 10) t τ *ᵥ x t)‖ ≤ M := by
  obtain ⟨B_z, hBz, hZ⟩ := abs_exDesingZ_le_of_isLTVSolutionOn hτ hx
  have hnorm_eq : ∀ t : ℝ, ‖WithLp.toLp 2 (exampleK (1 / 10) t τ *ᵥ x t)‖ =
      |(exampleK (1 / 10) t τ *ᵥ x t) 0| := fun t ↦ by
    rw [EuclideanSpace.norm_eq]; simp [Finset.univ_unique, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hu_bound : ∀ t ∈ Ico 0 τ,
      |(exampleK (1 / 10) t τ *ᵥ x t) 0| ≤ 6000 * B_z * (τ - t) ^ 3 := fun t ht ↦ by
    have hs_pos : 0 < τ - t := sub_pos.mpr ht.2
    have hs : τ - t ≠ 0 := hs_pos.ne'
    obtain ⟨hx0, hx1, hx2, hx3⟩ := exDesing_inv_x hs x
    have hb0 := abs_le.mp (hZ t ht 0); have hb1 := abs_le.mp (hZ t ht 1)
    have hb2 := abs_le.mp (hZ t ht 2); have hb3 := abs_le.mp (hZ t ht 3)
    have hK_entry : (exampleK (1 / 10) t τ *ᵥ x t) 0 =
        -10000 * (τ - t)⁻¹ ^ 4 * x t 0 - 3439 * (τ - t)⁻¹ ^ 3 * x t 1 -
          487 * (τ - t)⁻¹ ^ 2 * x t 2 - 34 * (τ - t)⁻¹ * x t 3 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Fin.isValue,
        exampleK_apply, exampleK11_def, exampleK12_def, exampleK13_def, exampleK14_def]
      field_simp; ring
    set z0 := exDesingZ τ x t 0; set z1 := exDesingZ τ x t 1
    set z2 := exDesingZ τ x t 2; set z3 := exDesingZ τ x t 3
    have hfactor : (exampleK (1 / 10) t τ *ᵥ x t) 0 =
        (τ - t) ^ 3 * (5040 * z0 - (1207 / 2) * z1 + (431 / 16) * z2 - (17 / 32) * z3) := by
      rw [hK_entry, hx0, hx1, hx2, hx3]
      field_simp; ring
    rw [hfactor, abs_mul, abs_of_pos (pow_pos hs_pos 3)]
    have htri : |5040 * z0 - (1207 / 2) * z1 + (431 / 16) * z2 - (17 / 32) * z3| ≤ 6000 * B_z :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc (τ - t) ^ 3 * |5040 * z0 - (1207 / 2) * z1 + (431 / 16) * z2 - (17 / 32) * z3|
        ≤ (τ - t) ^ 3 * (6000 * B_z) := mul_le_mul_of_nonneg_left htri (pow_nonneg hs_pos.le 3)
      _ = 6000 * B_z * (τ - t) ^ 3 := by ring
  refine ⟨?_, 6000 * B_z * τ ^ 3, by positivity, fun t ht ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using
        (tendsto_sub_pow_nhdsLT τ 3 (by decide)).const_mul (6000 * B_z))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Ico_mem_nhdsLT hτ] with t ht
    rw [hnorm_eq t]; exact hu_bound t ht
  · rw [hnorm_eq t]
    exact (hu_bound t ht).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le) (sub_le_self τ ht.1) 3) (by positivity))

end FourthOrderExample

end Papers.arxiv_2112_12120
