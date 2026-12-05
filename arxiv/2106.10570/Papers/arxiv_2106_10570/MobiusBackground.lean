module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael R. Pilla, "A Generalized Cross
   Ratio", arXiv:2106.10570, https://arxiv.org/abs/2106.10570, DOI:
   https://doi.org/10.1090/conm/799/16019. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10570.LinearFractional
public import TauCeti.Topology.Compactification.OnePoint.CrossRatio

import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# One-Dimensional Möbius Background, Homogeneous Coordinates on $\mathbb{CP}^1$, and Example

Formalization of the one-dimensional cross ratio, Möbius constancy and sharp triple transitivity,
homogeneous coordinates on $\mathbb{CP}^1$, and the worked two-variable example from Sections 1, 2,
and 3 of Michael R. Pilla, *A Generalized Cross Ratio* (`arXiv:2106.10570`).

## Main declarations

- `Papers.arxiv_2106_10570.crossRatio1D`: the classical cross ratio
  $(z_1, z_2, z_3, z_4) = \frac{(z_1 - z_3)(z_2 - z_4)}{(z_1 - z_4)(z_2 - z_3)}$ on
  `OnePoint ℂ`, together with affine and $\infty$-limit formulas and `GL(2, ℂ)` / `PGL(2, ℂ)`
  invariance.
- `Papers.arxiv_2106_10570.mobius_const_iff_det_eq_zero`,
  `Papers.arxiv_2106_10570.LinearFractionalMap.eval_finOne_const_iff_det_eq_zero`: a 1D
  linear fractional map is constant on its domain of definition iff $ad - bc = 0$.
- `Papers.arxiv_2106_10570.crossRatio1D_gl_smul_eq`,
  `Papers.arxiv_2106_10570.existsUnique_pgl_smul_three_1D`,
  `Papers.arxiv_2106_10570.eq_pgl_smul_of_crossRatio1D_eq`: invariance, explicit 3-point
  determination, and sharp 3-transitivity of `PGL(2, ℂ)` on `OnePoint ℂ`.
- `Papers.arxiv_2106_10570.bracket2`,
  `Papers.arxiv_2106_10570.crossRatioProj1D`: the $2 \times 2$ determinant bracket $[u, v]$
  and the homogeneous-coordinate cross ratio on $\mathbb{CP}^1$, invariant under representative
  scaling and invertible $2 \times 2$ matrices, agreeing with `crossRatio1D` on finite points and
  at $\infty$.
- `Papers.arxiv_2106_10570.examplePhi`: the worked 2-variable linear fractional map
  $\phi(z_1, z_2) = \left(\frac{z_1 + 1}{-z_1 + 3}, \frac{2 z_2}{-z_1 + 3}\right)$ and its
  $3 \times 3$ associated matrix with determinant $8$.

## Source correspondence

From `main.tex` (`arXiv:2106.10570`):

- Section 1, Equation (1) (lines 42–50): `crossRatio1D`, `crossRatio1D_coe`,
  `crossRatio1D_infty_first`, `crossRatio1D_infty_second`, `crossRatio1D_infty_third`,
  `crossRatio1D_infty_fourth`.
- Section 1, lines 52–62: `mobius_const_of_det_eq_zero`, `exists_mobius_ne_of_det_ne_zero`,
  `mobius_const_iff_det_eq_zero`, `crossRatio1D_gl_smul_eq`, `crossRatio1D_coe_gl_smul_eq`,
  `existsUnique_pgl_smul_three_1D`, `eq_pgl_smul_of_crossRatio1D_eq`.
- Section 2, lines 64–90: `LinearFractionalMap.assocMatrix_finOne_*`,
  `onePoint_smul_coe_eq_eval`, `onePoint_smul_coe_eq_infty_of_denom_eq_zero`,
  `onePoint_smul_infty_eq`.
- Section 2, Equation (2) and Definition (lines 91–152): `bracket2`, `bracket2_mulVec`,
  `crossRatioProj1D`, `crossRatioProj1D_smul`, `crossRatioProj1D_mulVec`,
  `crossRatioProj1D_eq_crossRatio1D_finite`, `crossRatioProj1D_eq_crossRatio1D_infty_first`.
- Section 3, Example (lines 205–240): `examplePhi`, `examplePhi_denom`, `examplePhi_eval`,
  `examplePhi_assocMatrix_apply`, `examplePhi_assocMatrix_det`,
  `examplePhi_assocMatrix_det_ne_zero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_10570

open scoped OnePoint MatrixGroups LinearAlgebra.Projectivization Matrix

/-! ### One-dimensional cross ratio -/

/-- The classical one-dimensional cross ratio
$(z_1, z_2, z_3, z_4) = \frac{(z_1 - z_3)(z_2 - z_4)}{(z_1 - z_4)(z_2 - z_3)}$ on `OnePoint ℂ`,
expressed via `OnePoint.crossRatio` by permuting slots to `(z₃, z₂, z₄, z₁)`. -/
def crossRatio1D (z₁ z₂ z₃ z₄ : OnePoint ℂ) : OnePoint ℂ :=
  OnePoint.crossRatio z₃ z₂ z₄ z₁

/-- Explicit defining formula for `crossRatio1D`. -/
theorem crossRatio1D_def (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    crossRatio1D z₁ z₂ z₃ z₄ = OnePoint.crossRatio z₃ z₂ z₄ z₁ := by rfl

/-- Invariance of `crossRatio1D` under the Möbius action of `GL (Fin 2) ℂ`. -/
@[simp, grind =]
theorem crossRatio1D_gl_smul (g : GL (Fin 2) ℂ) (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    crossRatio1D (g • z₁) (g • z₂) (g • z₃) (g • z₄) = crossRatio1D z₁ z₂ z₃ z₄ := by
  rw [crossRatio1D_def, crossRatio1D_def, OnePoint.crossRatio_gl_smul]

/-- Invariance of `crossRatio1D` under the Möbius action of `PGL(2, ℂ)`. -/
@[simp, grind =]
theorem crossRatio1D_pgl_smul (g : PGL(2, ℂ)) (z₁ z₂ z₃ z₄ : OnePoint ℂ) :
    crossRatio1D (g • z₁) (g • z₂) (g • z₃) (g • z₄) = crossRatio1D z₁ z₂ z₃ z₄ := by
  rw [crossRatio1D_def, crossRatio1D_def, OnePoint.crossRatio_smul]

/-- Affine formula for `crossRatio1D` on four complex numbers with $z_2, z_3, z_4$ pairwise
distinct and $z_1 \neq z_4$. -/
theorem crossRatio1D_coe {z₁ z₂ z₃ z₄ : ℂ} (h₂₃ : z₂ ≠ z₃) (h₃₄ : z₃ ≠ z₄) (h₂₄ : z₂ ≠ z₄)
    (h₁₄ : z₁ ≠ z₄) :
    crossRatio1D (z₁ : OnePoint ℂ) z₂ z₃ z₄ =
      (((z₁ - z₃) * (z₂ - z₄)) / ((z₁ - z₄) * (z₂ - z₃)) : ℂ) := by
  rw [crossRatio1D_def, OnePoint.crossRatio_coe h₂₃.symm h₃₄ h₂₄ h₁₄]

/-- Value of `crossRatio1D` when the first argument is $\infty$. -/
theorem crossRatio1D_infty_first {z₂ z₃ z₄ : ℂ} (h₂₃ : z₂ ≠ z₃) (h₃₄ : z₃ ≠ z₄) (h₂₄ : z₂ ≠ z₄) :
    crossRatio1D ∞ (z₂ : OnePoint ℂ) z₃ z₄ = ((z₂ - z₄) / (z₂ - z₃) : ℂ) := by
  rw [crossRatio1D_def, OnePoint.crossRatio_coe_coe_coe_infty h₂₃.symm h₃₄ h₂₄]

/-- Value of `crossRatio1D` when the second argument is $\infty$. -/
theorem crossRatio1D_infty_second {z₁ z₃ z₄ : ℂ} (h₃₄ : z₃ ≠ z₄) (h₁₄ : z₁ ≠ z₄) :
    crossRatio1D (z₁ : OnePoint ℂ) ∞ z₃ z₄ = ((z₁ - z₃) / (z₁ - z₄) : ℂ) := by
  rw [crossRatio1D_def]
  have hdet : Matrix.det !![(1 : ℂ), -z₃; 1, -z₄] ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    intro h
    apply h₃₄
    linear_combination h
  let g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hz₃ : g • (z₃ : OnePoint ℂ) = (0 : ℂ) := by
    rw [OnePoint.smul_some_eq_ite]
    have hden : (1 : ℂ) * z₃ + -z₄ ≠ 0 := by
      rw [one_mul, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr h₃₄
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa [g] using h) hden)]
    simp [g]
  have hinf : g • (∞ : OnePoint ℂ) = (1 : ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]
    simp [g]
  have hz₄ : g • (z₄ : OnePoint ℂ) = ∞ := by
    rw [OnePoint.smul_some_eq_infty_iff]
    simp [g]
  have hz₁ : g • (z₁ : OnePoint ℂ) = ((z₁ - z₃) / (z₁ - z₄) : ℂ) := by
    rw [OnePoint.smul_some_eq_ite]
    have hden : (1 : ℂ) * z₁ + -z₄ ≠ 0 := by
      rw [one_mul, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr h₁₄
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa [g] using h) hden)]
    simp [g, sub_eq_add_neg]
  rw [OnePoint.crossRatio_eq_gl_smul (z₁ : OnePoint ℂ) hz₃ hinf hz₄, hz₁]

/-- Value of `crossRatio1D` when the third argument is $\infty$. -/
theorem crossRatio1D_infty_third {z₁ z₂ z₄ : ℂ} (h₂₄ : z₂ ≠ z₄) (h₁₄ : z₁ ≠ z₄) :
    crossRatio1D (z₁ : OnePoint ℂ) z₂ ∞ z₄ = ((z₂ - z₄) / (z₁ - z₄) : ℂ) := by
  rw [crossRatio1D_def]
  have hdet : Matrix.det !![(0 : ℂ), z₂ - z₄; 1, -z₄] ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    intro h
    apply h₂₄
    linear_combination -h
  let g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet
  have hinf : g • (∞ : OnePoint ℂ) = (0 : ℂ) := by
    rw [OnePoint.smul_infty_eq_ite]
    simp [g]
  have hz₂ : g • (z₂ : OnePoint ℂ) = (1 : ℂ) := by
    rw [OnePoint.smul_some_eq_ite]
    have hden : (1 : ℂ) * z₂ + -z₄ ≠ 0 := by
      rw [one_mul, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr h₂₄
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa [g] using h) hden)]
    simp [g, ← sub_eq_add_neg, div_self (sub_ne_zero.mpr h₂₄)]
  have hz₄ : g • (z₄ : OnePoint ℂ) = ∞ := by
    rw [OnePoint.smul_some_eq_infty_iff]
    simp [g]
  have hz₁ : g • (z₁ : OnePoint ℂ) = ((z₂ - z₄) / (z₁ - z₄) : ℂ) := by
    rw [OnePoint.smul_some_eq_ite]
    have hden : (1 : ℂ) * z₁ + -z₄ ≠ 0 := by
      rw [one_mul, ← sub_eq_add_neg]
      exact sub_ne_zero.mpr h₁₄
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa [g] using h) hden)]
    simp [g, sub_eq_add_neg]
  rw [OnePoint.crossRatio_eq_gl_smul (z₁ : OnePoint ℂ) hinf hz₂ hz₄, hz₁]

/-- Value of `crossRatio1D` when the fourth argument is $\infty$. -/
theorem crossRatio1D_infty_fourth {z₁ z₂ z₃ : ℂ} (h₂₃ : z₂ ≠ z₃) :
    crossRatio1D (z₁ : OnePoint ℂ) z₂ z₃ ∞ = ((z₁ - z₃) / (z₂ - z₃) : ℂ) := by
  rw [crossRatio1D_def, OnePoint.crossRatio_coe_coe_infty_coe h₂₃.symm]

/-- For pairwise distinct points $z_1, z_2, z_3 \in \mathbb{CP}^1$, the map
$z \mapsto (z, z_1, z_2, z_3)$ is bijective. -/
theorem crossRatio1D_bijective {z₁ z₂ z₃ : OnePoint ℂ} (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃)
    (h₂₃ : z₂ ≠ z₃) : Function.Bijective (fun z ↦ crossRatio1D z z₁ z₂ z₃) := by
  simpa only [crossRatio1D_def] using OnePoint.crossRatio_bijective ⟨h₁₂.symm, h₂₃, h₁₃⟩

/-! ### 1D Möbius maps: constancy, determination, and sharp 3-transitivity -/

/-- If $ad - bc = 0$, the 1D linear fractional formula $\frac{az+b}{cz+d}$ is constant on its
domain of definition $\{z \in \mathbb{C} \mid cz + d \neq 0\}$. -/
theorem mobius_const_of_det_eq_zero {a b c d : ℂ} (hdet : a * d - b * c = 0) {z₁ z₂ : ℂ}
    (hz₁ : c * z₁ + d ≠ 0) (hz₂ : c * z₂ + d ≠ 0) :
    (a * z₁ + b) / (c * z₁ + d) = (a * z₂ + b) / (c * z₂ + d) := by
  rw [div_eq_div_iff hz₁ hz₂]
  linear_combination (z₁ - z₂) * hdet

/-- If $ad - bc \neq 0$, there exist two points in $\{z \in \mathbb{C} \mid cz + d \neq 0\}$ on
which $\frac{az+b}{cz+d}$ takes distinct values. -/
theorem exists_mobius_ne_of_det_ne_zero {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    ∃ z₁ z₂ : ℂ, c * z₁ + d ≠ 0 ∧ c * z₂ + d ≠ 0 ∧
      (a * z₁ + b) / (c * z₁ + d) ≠ (a * z₂ + b) / (c * z₂ + d) := by
  by_cases hc : c = 0
  · have hd : d ≠ 0 := by
      intro hd
      apply hdet
      rw [hc, hd]
      ring
    refine ⟨0, 1, by simp [hc, hd], by simp [hc, hd], ?_⟩
    intro heq
    simp only [hc, zero_add, mul_zero, mul_one] at heq
    have ha : a = 0 := by
      have heq' := congrArg (· * d) heq
      rw [div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd] at heq'
      linear_combination -heq'
    apply hdet
    rw [hc, ha]
    ring
  · refine ⟨-d / c + 1, -d / c + 2, ?_, ?_, ?_⟩
    · have h1 : c * (-d / c + 1) + d = c := by field_simp [hc]; ring
      rw [h1]
      exact hc
    · have h2 : c * (-d / c + 2) + d = 2 * c := by field_simp [hc]; ring
      rw [h2]
      exact mul_ne_zero two_ne_zero hc
    · have h1 : c * (-d / c + 1) + d = c := by field_simp [hc]; ring
      have h2 : c * (-d / c + 2) + d = 2 * c := by field_simp [hc]; ring
      rw [h1, h2]
      intro heq
      apply hdet
      field_simp [hc] at heq
      linear_combination -heq

/-- A 1D linear fractional map $z \mapsto \frac{az+b}{cz+d}$ is constant on
$\{z \mid cz + d \neq 0\}$ if and only if $ad - bc = 0$. -/
theorem mobius_const_iff_det_eq_zero (a b c d : ℂ) :
    (∀ z₁ z₂ : ℂ, c * z₁ + d ≠ 0 → c * z₂ + d ≠ 0 →
      (a * z₁ + b) / (c * z₁ + d) = (a * z₂ + b) / (c * z₂ + d)) ↔ a * d - b * c = 0 := by
  refine ⟨fun h ↦ by_contra fun hdet ↦ ?_,
    fun h _ _ hz₁ hz₂ ↦ mobius_const_of_det_eq_zero h hz₁ hz₂⟩
  obtain ⟨z₁, z₂, hz₁, hz₂, hne⟩ := exists_mobius_ne_of_det_ne_zero hdet
  exact hne (h z₁ z₂ hz₁ hz₂)

namespace LinearFractionalMap

/-- Explicit formula for the denominator of a 1D `LinearFractionalMap`. -/
@[simp, grind =]
theorem denom_finOne (φ : LinearFractionalMap 1) (z : ℂ) :
    φ.denom ![z] = star (φ.C 0) * z + φ.D := by
  rw [denom_def]
  simp

/-- Explicit formula for the affine evaluation of a 1D `LinearFractionalMap`. -/
theorem eval_finOne (φ : LinearFractionalMap 1) (z : ℂ) :
    φ.eval ![z] 0 = (φ.A 0 0 * z + φ.B 0) / (star (φ.C 0) * z + φ.D) := by
  rw [eval_apply, denom_finOne]
  simp [Matrix.mulVec, dotProduct]

/-- Determinant of the $2 \times 2$ associated matrix of a 1D `LinearFractionalMap`. -/
theorem assocMatrix_det_finOne (φ : LinearFractionalMap 1) :
    φ.assocMatrix.det = φ.A 0 0 * φ.D - φ.B 0 * star (φ.C 0) := by
  rw [Matrix.det_fin_two]
  have h00 : φ.assocMatrix 0 0 = φ.A 0 0 := φ.assocMatrix_apply_castSucc_castSucc 0 0
  have h01 : φ.assocMatrix 0 1 = φ.B 0 := φ.assocMatrix_apply_castSucc_last 0
  have h10 : φ.assocMatrix 1 0 = star (φ.C 0) := φ.assocMatrix_apply_last_castSucc 0
  have h11 : φ.assocMatrix 1 1 = φ.D := φ.assocMatrix_apply_last_last
  rw [h00, h01, h10, h11]

/-- A 1D `LinearFractionalMap` is constant on its affine domain of definition if and only if
$\det m_\phi = 0$. -/
theorem eval_finOne_const_iff_det_eq_zero (φ : LinearFractionalMap 1) :
    (∀ z₁ z₂ : ℂ, φ.denom ![z₁] ≠ 0 → φ.denom ![z₂] ≠ 0 → φ.eval ![z₁] = φ.eval ![z₂]) ↔
      φ.assocMatrix.det = 0 := by
  rw [assocMatrix_det_finOne,
    ← mobius_const_iff_det_eq_zero (φ.A 0 0) (φ.B 0) (star (φ.C 0)) φ.D]
  refine ⟨fun h z₁ z₂ hz₁ hz₂ ↦ ?_, fun h z₁ z₂ hz₁ hz₂ ↦ ?_⟩
  · have hev := congrFun (h z₁ z₂ (by simpa [denom_finOne] using hz₁)
      (by simpa [denom_finOne] using hz₂)) 0
    rw [eval_finOne, eval_finOne] at hev
    exact hev
  · ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [eval_finOne, eval_finOne]
    exact h z₁ z₂ (by simpa [denom_finOne] using hz₁) (by simpa [denom_finOne] using hz₂)

end LinearFractionalMap

/-- Cross-ratio invariance for `GL (Fin 2) ℂ` written in target points `w, w₁, w₂, w₃`. -/
theorem crossRatio1D_gl_smul_eq (g : GL (Fin 2) ℂ) {z z₁ z₂ z₃ w w₁ w₂ w₃ : OnePoint ℂ}
    (hw : g • z = w) (h₁ : g • z₁ = w₁) (h₂ : g • z₂ = w₂) (h₃ : g • z₃ = w₃) :
    crossRatio1D w w₁ w₂ w₃ = crossRatio1D z z₁ z₂ z₃ := by
  rw [← hw, ← h₁, ← h₂, ← h₃, crossRatio1D_gl_smul]

/-- Cross-ratio invariance for `PGL(2, ℂ)` written in target points `w, w₁, w₂, w₃`. -/
theorem crossRatio1D_pgl_smul_eq (g : PGL(2, ℂ)) {z z₁ z₂ z₃ w w₁ w₂ w₃ : OnePoint ℂ}
    (hw : g • z = w) (h₁ : g • z₁ = w₁) (h₂ : g • z₂ = w₂) (h₃ : g • z₃ = w₃) :
    crossRatio1D w w₁ w₂ w₃ = crossRatio1D z z₁ z₂ z₃ := by
  rw [← hw, ← h₁, ← h₂, ← h₃, crossRatio1D_pgl_smul]

/-- Finite-coordinate cross-ratio identity for four points and their images under a Möbius
transformation. -/
theorem crossRatio1D_coe_gl_smul_eq (g : GL (Fin 2) ℂ) {z z₁ z₂ z₃ w w₁ w₂ w₃ : ℂ}
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃) (hz₃ : z ≠ z₃)
    (hw : g • (z : OnePoint ℂ) = w) (h₁ : g • (z₁ : OnePoint ℂ) = w₁)
    (h₂ : g • (z₂ : OnePoint ℂ) = w₂) (h₃ : g • (z₃ : OnePoint ℂ) = w₃) :
    ((w - w₂) * (w₁ - w₃)) / ((w - w₃) * (w₁ - w₂)) =
      ((z - z₂) * (z₁ - z₃)) / ((z - z₃) * (z₁ - z₂)) := by
  have hinj : Function.Injective (fun x : OnePoint ℂ ↦ g • x) := MulAction.injective g
  have hcoe : Function.Injective (fun x : ℂ ↦ (x : OnePoint ℂ)) := OnePoint.coe_injective
  have hw₁₂ : w₁ ≠ w₂ := hcoe.ne_iff.mp (by rw [← h₁, ← h₂]; exact hinj.ne (hcoe.ne hz₁₂))
  have hw₁₃ : w₁ ≠ w₃ := hcoe.ne_iff.mp (by rw [← h₁, ← h₃]; exact hinj.ne (hcoe.ne hz₁₃))
  have hw₂₃ : w₂ ≠ w₃ := hcoe.ne_iff.mp (by rw [← h₂, ← h₃]; exact hinj.ne (hcoe.ne hz₂₃))
  have hw₃ : w ≠ w₃ := hcoe.ne_iff.mp (by rw [← hw, ← h₃]; exact hinj.ne (hcoe.ne hz₃))
  have hcr := crossRatio1D_gl_smul_eq g hw h₁ h₂ h₃
  rw [crossRatio1D_coe hw₁₂ hw₂₃ hw₁₃ hw₃, crossRatio1D_coe hz₁₂ hz₂₃ hz₁₃ hz₃] at hcr
  exact OnePoint.coe_injective hcr

/-- Sharp 3-transitivity of `PGL(2, ℂ)` on `OnePoint ℂ`: any ordered triple of pairwise distinct
points is carried to any other by a unique Möbius transformation. -/
theorem existsUnique_pgl_smul_three_1D {z₁ z₂ z₃ w₁ w₂ w₃ : OnePoint ℂ} (hz₁₂ : z₁ ≠ z₂)
    (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃) (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃) :
    ∃! g : PGL(2, ℂ), g • z₁ = w₁ ∧ g • z₂ = w₂ ∧ g • z₃ = w₃ := by
  obtain ⟨g₁, hg₁₁, hg₁₂, hg₁₃⟩ :=
    (OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hz₁₂ hz₁₃ hz₂₃).exists
  obtain ⟨g₂, ⟨hg₂₁, hg₂₂, hg₂₃⟩, hu₂⟩ :=
    OnePoint.existsUnique_pgl_smul_zero_one_infty_eq hw₁₂ hw₁₃ hw₂₃
  refine ⟨g₂ * g₁⁻¹, ⟨?_, ?_, ?_⟩, fun g' ⟨h₁', h₂', h₃'⟩ ↦ ?_⟩
  · rw [mul_smul, ← hg₁₁, inv_smul_smul, hg₂₁]
  · rw [mul_smul, ← hg₁₂, inv_smul_smul, hg₂₂]
  · rw [mul_smul, ← hg₁₃, inv_smul_smul, hg₂₃]
  · have hcomp : (g' * g₁) • ((0 : ℂ) : OnePoint ℂ) = w₁ ∧
        (g' * g₁) • ((1 : ℂ) : OnePoint ℂ) = w₂ ∧ (g' * g₁) • (∞ : OnePoint ℂ) = w₃ := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [mul_smul]
      · rw [hg₁₁, h₁']
      · rw [hg₁₂, h₂']
      · rw [hg₁₃, h₃']
    have heq : g' * g₁ = g₂ := hu₂ (g' * g₁) hcomp
    rw [← heq, mul_inv_cancel_right]

/-- Recovering $w = g \cdot z$ explicitly from cross-ratio preservation when $g$ sends
$(z_1, z_2, z_3)$ to $(w_1, w_2, w_3)$. -/
theorem eq_pgl_smul_of_crossRatio1D_eq {z z₁ z₂ z₃ w w₁ w₂ w₃ : OnePoint ℂ}
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (g : PGL(2, ℂ)) (h₁ : g • z₁ = w₁) (h₂ : g • z₂ = w₂) (h₃ : g • z₃ = w₃)
    (hcr : crossRatio1D w w₁ w₂ w₃ = crossRatio1D z z₁ z₂ z₃) : w = g • z := by
  have hbij := crossRatio1D_bijective hw₁₂ hw₁₃ hw₂₃
  apply hbij.injective
  dsimp only
  rw [hcr, ← crossRatio1D_pgl_smul g z z₁ z₂ z₃, h₁, h₂, h₃]

/-- Two ordered quadruples of distinct points in `OnePoint ℂ` have the same `crossRatio1D` if and
only if an element of `PGL(2, ℂ)` carries one to the other. -/
theorem crossRatio1D_eq_crossRatio1D_iff (z w : Fin 4 ↪ OnePoint ℂ) :
    crossRatio1D (z 0) (z 1) (z 2) (z 3) = crossRatio1D (w 0) (w 1) (w 2) (w 3) ↔
      ∃ g : PGL(2, ℂ), g • z = w := by
  let perm : Equiv.Perm (Fin 4) :=
    { toFun := ![2, 1, 3, 0]
      invFun := ![3, 1, 0, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let z' : Fin 4 ↪ OnePoint ℂ := perm.toEmbedding.trans z
  let w' : Fin 4 ↪ OnePoint ℂ := perm.toEmbedding.trans w
  have hz' : OnePoint.crossRatio (z' 0) (z' 1) (z' 2) (z' 3) =
      crossRatio1D (z 0) (z 1) (z 2) (z 3) := by
    rw [crossRatio1D_def]
    rfl
  have hw' : OnePoint.crossRatio (w' 0) (w' 1) (w' 2) (w' 3) =
      crossRatio1D (w 0) (w 1) (w 2) (w 3) := by
    rw [crossRatio1D_def]
    rfl
  rw [← hz', ← hw', OnePoint.crossRatio_eq_crossRatio_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, Function.Embedding.ext fun i ↦ ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨g, Function.Embedding.ext fun i ↦ ?_⟩⟩
  · have hgi := DFunLike.congr_fun hg (perm.symm i)
    simpa only [z', w', smul_apply, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding, Equiv.apply_symm_apply] using hgi
  · have hgi := DFunLike.congr_fun hg (perm i)
    simpa only [z', w', smul_apply, Function.Embedding.trans_apply,
      Equiv.coe_toEmbedding] using hgi

/-! ### Homogeneous coordinates on $\mathbb{CP}^1$ and projective cross ratio -/

namespace LinearFractionalMap

/-- The $(0, 0)$ entry of the $2 \times 2$ associated matrix of a 1D `LinearFractionalMap`. -/
@[simp, grind =]
theorem assocMatrix_finOne_zero_zero (φ : LinearFractionalMap 1) :
    φ.assocMatrix 0 0 = φ.A 0 0 :=
  φ.assocMatrix_apply_castSucc_castSucc 0 0

/-- The $(0, 1)$ entry of the $2 \times 2$ associated matrix of a 1D `LinearFractionalMap`. -/
@[simp, grind =]
theorem assocMatrix_finOne_zero_one (φ : LinearFractionalMap 1) :
    φ.assocMatrix 0 1 = φ.B 0 :=
  φ.assocMatrix_apply_castSucc_last 0

/-- The $(1, 0)$ entry of the $2 \times 2$ associated matrix of a 1D `LinearFractionalMap`. -/
@[simp, grind =]
theorem assocMatrix_finOne_one_zero (φ : LinearFractionalMap 1) :
    φ.assocMatrix 1 0 = star (φ.C 0) :=
  φ.assocMatrix_apply_last_castSucc 0

/-- The $(1, 1)$ entry of the $2 \times 2$ associated matrix of a 1D `LinearFractionalMap`. -/
@[simp, grind =]
theorem assocMatrix_finOne_one_one (φ : LinearFractionalMap 1) :
    φ.assocMatrix 1 1 = φ.D :=
  φ.assocMatrix_apply_last_last

/-- Explicit $2 \times 2$ matrix representation of `φ.assocMatrix` for a 1D
`LinearFractionalMap`. -/
theorem assocMatrix_finOne (φ : LinearFractionalMap 1) :
    (φ.assocMatrix : Matrix (Fin 2) (Fin 2) ℂ) = !![φ.A 0 0, φ.B 0; star (φ.C 0), φ.D] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end LinearFractionalMap

/-- On finite points with nonvanishing denominator, the `GL (Fin 2) ℂ` action of `φ.assocMatrix`
on `OnePoint ℂ` agrees with `φ.eval`. -/
theorem onePoint_smul_coe_eq_eval {φ : LinearFractionalMap 1} (hdet : φ.assocMatrix.det ≠ 0)
    {z : ℂ} (hz : φ.denom ![z] ≠ 0) :
    Matrix.GeneralLinearGroup.mkOfDetNeZero (n := Fin 2) φ.assocMatrix hdet • (z : OnePoint ℂ) =
      (φ.eval ![z] 0 : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  have hden : φ.assocMatrix 1 0 * z + φ.assocMatrix 1 1 ≠ 0 := by
    simpa [LinearFractionalMap.denom_finOne] using hz
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by simpa using h) hden)]
  rw [LinearFractionalMap.eval_finOne]
  simp

/-- On finite points where the denominator vanishes, the `GL (Fin 2) ℂ` action of
`φ.assocMatrix` on `OnePoint ℂ` sends `z` to `∞`. -/
theorem onePoint_smul_coe_eq_infty_of_denom_eq_zero {φ : LinearFractionalMap 1}
    (hdet : φ.assocMatrix.det ≠ 0) {z : ℂ} (hz : φ.denom ![z] = 0) :
    Matrix.GeneralLinearGroup.mkOfDetNeZero (n := Fin 2) φ.assocMatrix hdet • (z : OnePoint ℂ) =
      ∞ := by
  rw [OnePoint.smul_some_eq_infty_iff]
  simpa [LinearFractionalMap.denom_finOne] using hz

/-- Criterion for `φ.assocMatrix` to carry a finite point `z` to `∞`. -/
theorem onePoint_smul_coe_eq_infty_iff {φ : LinearFractionalMap 1} (hdet : φ.assocMatrix.det ≠ 0)
    (z : ℂ) :
    Matrix.GeneralLinearGroup.mkOfDetNeZero (n := Fin 2) φ.assocMatrix hdet • (z : OnePoint ℂ) =
        ∞ ↔
      φ.denom ![z] = 0 := by
  rw [OnePoint.smul_some_eq_infty_iff]
  simp [LinearFractionalMap.denom_finOne]

/-- Action of `φ.assocMatrix` on $\infty \in \mathrm{OnePoint}\;\mathbb{C}$. -/
theorem onePoint_smul_infty_eq {φ : LinearFractionalMap 1} (hdet : φ.assocMatrix.det ≠ 0) :
    Matrix.GeneralLinearGroup.mkOfDetNeZero (n := Fin 2) φ.assocMatrix hdet • (∞ : OnePoint ℂ) =
      if star (φ.C 0) = 0 then ∞ else ((φ.A 0 0 / star (φ.C 0) : ℂ) : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]
  simp

/-- The homogeneous lift `affineLift ![z]` of a scalar $z \in \mathbb{C}$ is `![z, 1]`. -/
@[simp, grind =]
theorem affineLift_finOne (z : ℂ) : affineLift ![z] = ![z, 1] := by
  ext i
  fin_cases i
  · simpa using affineLift_castSucc ![z] 0
  · exact affineLift_last ![z]

/-- Under `N = 1`, `embedAffine ![z]` coincides with `OnePoint.equivProjectivization ℂ z`. -/
@[simp, grind =]
theorem embedAffine_finOne (z : ℂ) :
    embedAffine ![z] = OnePoint.equivProjectivization ℂ (z : OnePoint ℂ) := by
  rw [embedAffine_def, OnePoint.equivProjectivization_apply_coe]
  congr 1
  exact affineLift_finOne z

/-- Homogeneous correspondence on $\mathbb{CP}^1$: if `u` represents `z ∈ OnePoint ℂ`, then
`m_φ u` represents the Möbius image of `z`. -/
theorem mk_assocMatrix_mulVec_eq_equivProjectivization_smul {φ : LinearFractionalMap 1}
    (hdet : φ.assocMatrix.det ≠ 0) {u : Fin 2 → ℂ} (hu : u ≠ 0) {z : OnePoint ℂ}
    (huz : Projectivization.mk ℂ u hu = OnePoint.equivProjectivization ℂ z)
    (hmu : (φ.assocMatrix : Matrix (Fin 2) (Fin 2) ℂ).mulVec u ≠ 0 :=
      fun h0 ↦ hu (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)) :
    Projectivization.mk ℂ ((φ.assocMatrix : Matrix (Fin 2) (Fin 2) ℂ).mulVec u) hmu =
      OnePoint.equivProjectivization ℂ
        (Matrix.GeneralLinearGroup.mkOfDetNeZero (n := Fin 2) φ.assocMatrix hdet • z) := by
  rw [OnePoint.equivProjectivization_smul, ← huz, Projectivization.smul_mk]
  rfl

/-- The $2 \times 2$ determinant bracket $[u, v] = \det \begin{pmatrix} u_1 & v_1 \\ u_2 & v_2
\end{pmatrix}$ on $\mathbb{C}^2$. -/
def bracket2 (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

/-- Explicit defining formula for `bracket2`. -/
theorem bracket2_def (u v : Fin 2 → ℂ) : bracket2 u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- Expression of `bracket2 u v` as a $2 \times 2$ matrix determinant. -/
theorem bracket2_eq_det (u v : Fin 2 → ℂ) :
    bracket2 u v = Matrix.det !![u 0, v 0; u 1, v 1] := by
  rw [bracket2_def, Matrix.det_fin_two_of]
  ring

/-- Skew-symmetry of `bracket2`. -/
theorem bracket2_antisymm (u v : Fin 2 → ℂ) : bracket2 u v = -bracket2 v u := by
  rw [bracket2_def, bracket2_def]
  ring

/-- Vanishing of `bracket2` on equal vectors: $[u, u] = 0$. -/
@[simp, grind =]
theorem bracket2_self (u : Fin 2 → ℂ) : bracket2 u u = 0 := by
  rw [bracket2_def]
  ring

/-- Left scalar linearity of `bracket2`. -/
@[simp, grind =]
theorem bracket2_smul_left (c : ℂ) (u v : Fin 2 → ℂ) :
    bracket2 (c • u) v = c * bracket2 u v := by
  rw [bracket2_def, bracket2_def]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Right scalar linearity of `bracket2`. -/
@[simp, grind =]
theorem bracket2_smul_right (c : ℂ) (u v : Fin 2 → ℂ) :
    bracket2 u (c • v) = c * bracket2 u v := by
  rw [bracket2_def, bracket2_def]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Determinant scaling law $[Mu, Mv] = (\det M)[u, v]$ for $2 \times 2$ matrices. -/
theorem bracket2_mulVec (M : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 2 → ℂ) :
    bracket2 (M.mulVec u) (M.mulVec v) = M.det * bracket2 u v := by
  simp only [bracket2_def, Matrix.mulVec_fin_two, Matrix.det_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- Evaluation of `bracket2` on affine representatives `(z, 1)` and `(w, 1)`. -/
@[simp, grind =]
theorem bracket2_affine (z w : ℂ) : bracket2 ![z, 1] ![w, 1] = z - w := by
  rw [bracket2_def]
  simp

/-- Evaluation of `bracket2` between `(1, 0)` and an affine representative `(z, 1)`. -/
@[simp, grind =]
theorem bracket2_infty_affine (z : ℂ) : bracket2 ![1, 0] ![z, 1] = 1 := by
  rw [bracket2_def]
  simp

/-- The projective cross ratio in homogeneous coordinates on $\mathbb{CP}^1$:
$(u^1, u^2, u^3, u^4) = \frac{[u^1, u^3][u^2, u^4]}{[u^1, u^4][u^2, u^3]}$. -/
def crossRatioProj1D (u₁ u₂ u₃ u₄ : Fin 2 → ℂ) : ℂ :=
  (bracket2 u₁ u₃ * bracket2 u₂ u₄) / (bracket2 u₁ u₄ * bracket2 u₂ u₃)

/-- Explicit defining formula for `crossRatioProj1D`. -/
theorem crossRatioProj1D_def (u₁ u₂ u₃ u₄ : Fin 2 → ℂ) :
    crossRatioProj1D u₁ u₂ u₃ u₄ =
      (bracket2 u₁ u₃ * bracket2 u₂ u₄) / (bracket2 u₁ u₄ * bracket2 u₂ u₃) := by rfl

/-- Invariance of `crossRatioProj1D` under nonzero scalar rescaling of each homogeneous
representative. -/
theorem crossRatioProj1D_smul {c₁ c₂ c₃ c₄ : ℂ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0)
    (hc₄ : c₄ ≠ 0) (u₁ u₂ u₃ u₄ : Fin 2 → ℂ) :
    crossRatioProj1D (c₁ • u₁) (c₂ • u₂) (c₃ • u₃) (c₄ • u₄) =
      crossRatioProj1D u₁ u₂ u₃ u₄ := by
  have hc : c₁ * c₂ * c₃ * c₄ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃) hc₄
  have hrewrite :
      (bracket2 (c₁ • u₁) (c₃ • u₃) * bracket2 (c₂ • u₂) (c₄ • u₄)) /
          (bracket2 (c₁ • u₁) (c₄ • u₄) * bracket2 (c₂ • u₂) (c₃ • u₃)) =
        ((c₁ * c₂ * c₃ * c₄) * (bracket2 u₁ u₃ * bracket2 u₂ u₄)) /
          ((c₁ * c₂ * c₃ * c₄) * (bracket2 u₁ u₄ * bracket2 u₂ u₃)) := by
    simp only [bracket2_smul_left, bracket2_smul_right]
    congr 1 <;> ring
  rw [crossRatioProj1D_def, crossRatioProj1D_def, hrewrite, mul_div_mul_left _ _ hc]

/-- Invariance of `crossRatioProj1D` under invertible $2 \times 2$ matrix multiplication. -/
theorem crossRatioProj1D_mulVec {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.det ≠ 0)
    (u₁ u₂ u₃ u₄ : Fin 2 → ℂ) :
    crossRatioProj1D (M.mulVec u₁) (M.mulVec u₂) (M.mulVec u₃) (M.mulVec u₄) =
      crossRatioProj1D u₁ u₂ u₃ u₄ := by
  have hdet2 : M.det * M.det ≠ 0 := mul_ne_zero hM hM
  have hrewrite :
      (bracket2 (M.mulVec u₁) (M.mulVec u₃) * bracket2 (M.mulVec u₂) (M.mulVec u₄)) /
          (bracket2 (M.mulVec u₁) (M.mulVec u₄) * bracket2 (M.mulVec u₂) (M.mulVec u₃)) =
        ((M.det * M.det) * (bracket2 u₁ u₃ * bracket2 u₂ u₄)) /
          ((M.det * M.det) * (bracket2 u₁ u₄ * bracket2 u₂ u₃)) := by
    rw [bracket2_mulVec, bracket2_mulVec, bracket2_mulVec, bracket2_mulVec]
    congr 1 <;> ring
  rw [crossRatioProj1D_def, crossRatioProj1D_def, hrewrite, mul_div_mul_left _ _ hdet2]

/-- Invariance of `crossRatioProj1D` under `GL (Fin 2) ℂ`. -/
theorem crossRatioProj1D_gl_smul (g : GL (Fin 2) ℂ) (u₁ u₂ u₃ u₄ : Fin 2 → ℂ) :
    crossRatioProj1D (g • u₁) (g • u₂) (g • u₃) (g • u₄) =
      crossRatioProj1D u₁ u₂ u₃ u₄ := by
  simpa only [Units.smul_def, Matrix.smul_eq_mulVec] using
    crossRatioProj1D_mulVec g.det_ne_zero u₁ u₂ u₃ u₄

/-- On finite homogeneous representatives $u^i = (z^i, 1)$, `crossRatioProj1D` agrees with
`crossRatio1D`. -/
theorem crossRatioProj1D_eq_crossRatio1D_finite {z₁ z₂ z₃ z₄ : ℂ} (h₂₃ : z₂ ≠ z₃) (h₃₄ : z₃ ≠ z₄)
    (h₂₄ : z₂ ≠ z₄) (h₁₄ : z₁ ≠ z₄) :
    (crossRatioProj1D ![z₁, 1] ![z₂, 1] ![z₃, 1] ![z₄, 1] : OnePoint ℂ) =
      crossRatio1D (z₁ : OnePoint ℂ) z₂ z₃ z₄ := by
  rw [crossRatioProj1D_def, bracket2_affine, bracket2_affine, bracket2_affine, bracket2_affine,
    crossRatio1D_coe h₂₃ h₃₄ h₂₄ h₁₄]

/-- When $z^1 = \infty$ is represented by $u^1 = (1, 0)$ and $z^2, z^3, z^4$ by $(z^i, 1)$,
`crossRatioProj1D` agrees with `crossRatio1D`. -/
theorem crossRatioProj1D_eq_crossRatio1D_infty_first {z₂ z₃ z₄ : ℂ} (h₂₃ : z₂ ≠ z₃)
    (h₃₄ : z₃ ≠ z₄) (h₂₄ : z₂ ≠ z₄) :
    (crossRatioProj1D ![1, 0] ![z₂, 1] ![z₃, 1] ![z₄, 1] : OnePoint ℂ) =
      crossRatio1D ∞ (z₂ : OnePoint ℂ) z₃ z₄ := by
  rw [crossRatioProj1D_def, bracket2_infty_affine, bracket2_infty_affine, bracket2_affine,
    bracket2_affine, one_mul, one_mul, crossRatio1D_infty_first h₂₃ h₃₄ h₂₄]

/-! ### Two-variable linear fractional example -/

/-- The worked two-variable linear fractional map
$\phi(z_1, z_2) = \left(\frac{z_1 + 1}{-z_1 + 3}, \frac{2 z_2}{-z_1 + 3}\right)$. -/
def examplePhi : LinearFractionalMap 2 where
  A := Matrix.diagonal ![1, 2]
  B := ![1, 0]
  C := ![-1, 0]
  D := 3

/-- Explicit defining formula for `examplePhi`. -/
theorem examplePhi_def :
    examplePhi =
      { A := Matrix.diagonal ![1, 2]
        B := ![1, 0]
        C := ![-1, 0]
        D := 3 } := by rfl

/-- Denominator of `examplePhi` at $(z_1, z_2)$. -/
@[simp, grind =]
theorem examplePhi_denom (z₁ z₂ : ℂ) : examplePhi.denom ![z₁, z₂] = -z₁ + 3 := by
  rw [LinearFractionalMap.denom_def, examplePhi_def]
  simp [Fin.sum_univ_two]

/-- Affine evaluation of `examplePhi` at $(z_1, z_2)$. -/
@[simp, grind =]
theorem examplePhi_eval (z₁ z₂ : ℂ) :
    examplePhi.eval ![z₁, z₂] = ![(z₁ + 1) / (-z₁ + 3), (2 * z₂) / (-z₁ + 3)] := by
  ext i
  rw [LinearFractionalMap.eval_apply, examplePhi_denom]
  rw [examplePhi_def]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit $3 \times 3$ associated matrix of `examplePhi`. -/
@[simp, grind =]
theorem examplePhi_assocMatrix_apply :
    examplePhi.assocMatrix = !![1, 0, 1; 0, 2, 0; -1, 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [examplePhi_def] using examplePhi.assocMatrix_apply_castSucc_castSucc 0 0
  · simpa [examplePhi_def] using examplePhi.assocMatrix_apply_castSucc_castSucc 0 1
  · simpa [examplePhi_def] using examplePhi.assocMatrix_apply_castSucc_last 0
  · simpa [examplePhi_def] using examplePhi.assocMatrix_apply_castSucc_castSucc 1 0
  · simpa [examplePhi_def] using examplePhi.assocMatrix_apply_castSucc_castSucc 1 1
  · simpa [examplePhi_def] using examplePhi.assocMatrix_apply_castSucc_last 1
  · simpa [examplePhi_def] using examplePhi.assocMatrix_apply_last_castSucc 0
  · simpa [examplePhi_def] using examplePhi.assocMatrix_apply_last_castSucc 1
  · simpa [examplePhi_def] using examplePhi.assocMatrix_apply_last_last

/-- The determinant of `examplePhi.assocMatrix` equals $8$. -/
theorem examplePhi_assocMatrix_det : examplePhi.assocMatrix.det = 8 := by
  rw [examplePhi_assocMatrix_apply, Matrix.det_fin_three]
  norm_num

/-- `examplePhi.assocMatrix` is invertible ($\det m_\phi \neq 0$). -/
theorem examplePhi_assocMatrix_det_ne_zero : examplePhi.assocMatrix.det ≠ 0 := by
  rw [examplePhi_assocMatrix_det]
  norm_num

end Papers.arxiv_2106_10570
