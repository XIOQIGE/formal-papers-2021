module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph O'Rourke, "Every Tetrahedron has a
   3-vertex Quasigeodesic", arXiv:2109.07444, https://arxiv.org/abs/2109.07444. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2109_07444.Angles

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Unique 3-Vertex Quasigeodesic Example from `arXiv:2109.07444`

This module formalizes the explicit tetrahedron constructed in Section 3 of
Joseph O'Rourke, *"Every Tetrahedron has a 3-vertex Quasigeodesic"* (`arXiv:2109.07444`):
`a = (0,0,0)`, `b = (1,0,0)`, `c = (4.91, 3.24, 0)`, `d = (-3.54, 1.98, 4.58)`.
Its face `B = cda` (`1`) has a 3-vertex quasigeodesic boundary, whereas the other three face
boundaries `∂A`, `∂C`, and `∂D` fail at vertices.

## Main declarations

- `Papers.arxiv_2109_07444.oneQ3Points`: coordinates of the four vertices `a, b, c, d` in `ℝ³`.
- `Papers.arxiv_2109_07444.oneQ3Tetrahedron`: nondegenerate `Affine.Simplex ℝ` in `ℝ³`.
- `Papers.arxiv_2109_07444.oneQ3Tetrahedron_faceB_quasigeodesic`: `∂B` is a 3-vertex
  quasigeodesic.
- `Papers.arxiv_2109_07444.oneQ3Tetrahedron_faceA_fails`: `∂A` fails at vertex `b` (`1`).
- `Papers.arxiv_2109_07444.oneQ3Tetrahedron_faceC_fails`: `∂C` fails at vertex `b` (`1`).
- `Papers.arxiv_2109_07444.oneQ3Tetrahedron_faceD_fails`: `∂D` fails at vertex `a` (`0`).
- `Papers.arxiv_2109_07444.oneQ3Tetrahedron_unique_quasigeodesic_face`: face `1` (`B = cda`) is
  the unique face of `oneQ3Tetrahedron` whose boundary is a 3-vertex quasigeodesic.

## Source correspondence

- Compiled source `Q3.tex` (`arXiv:2109.07444`), Section 3
  (`Example`).

## Formalization Notes

- In Section 3, the source writes `aC + aD = 125° + 33° = 159° < π` for
  `oneQ3Tetrahedron` (literally `125 + 33 = 158`, reflecting rounded degree displays of
  `≈ 125.19°` and `≈ 33.42°` whose sum is `≈ 158.61° < 180°`). The strict inequality `aC + aD < π`
  is verified below.
-/

public section

namespace Papers.arxiv_2109_07444

open EuclideanGeometry

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def pt3 (x y z : ℝ) : R3 :=
  WithLp.toLp 2 ![x, y, z]

private lemma pt3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    pt3 x₁ y₁ z₁ -ᵥ pt3 x₂ y₂ z₂ = pt3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp [pt3, vsub_eq_sub]

private lemma inner_pt3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (pt3 x₁ y₁ z₁) (pt3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [pt3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private lemma norm_sq_pt3 (x y z : ℝ) :
    ‖pt3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pt3]
  ring

private lemma pt3_ne_zero_of_z_ne_zero {x y z : ℝ} (hz : z ≠ 0) : pt3 x y z ≠ 0 := by
  intro h
  exact hz (by simpa [pt3] using congr_arg (fun v : R3 ↦ v 2) h)

private lemma pt3_ne_zero_of_x_ne_zero {x y z : ℝ} (hx : x ≠ 0) : pt3 x y z ≠ 0 := by
  intro h
  exact hx (by simpa [pt3] using congr_arg (fun v : R3 ↦ v 0) h)

private lemma affineIndependent_four_of_triangular (c₁ c₂ d₁ d₂ d₃ d₄ : ℝ)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hd₄ : d₄ ≠ 0) :
    AffineIndependent ℝ ![pt3 0 0 0, pt3 c₁ 0 0, pt3 d₁ c₂ 0, pt3 d₂ d₃ d₄] := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 4)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset { x : Fin 4 // x ≠ 0 }) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  have h0 := congr_arg (fun v : R3 ↦ v 0) hg
  have h1 := congr_arg (fun v : R3 ↦ v 1) hg
  have h2 := congr_arg (fun v : R3 ↦ v 2) hg
  rw [huniv] at h0 h1 h2
  have h0' : g ⟨1, by decide⟩ * c₁ + (g ⟨2, by decide⟩ * d₁ + g ⟨3, by decide⟩ * d₂) = 0 := by
    simpa [pt3, vsub_eq_sub, PiLp.zero_apply] using h0
  have h1' : g ⟨2, by decide⟩ * c₂ + g ⟨3, by decide⟩ * d₃ = 0 := by
    simpa [pt3, vsub_eq_sub, PiLp.zero_apply] using h1
  have h2' : g ⟨3, by decide⟩ * d₄ = 0 := by
    simpa [pt3, vsub_eq_sub, PiLp.zero_apply] using h2
  have hg3 : g ⟨3, by decide⟩ = 0 := (mul_eq_zero.mp h2').resolve_right hd₄
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    have : g ⟨2, by decide⟩ * c₂ = 0 := by rw [hg3] at h1'; linarith
    exact (mul_eq_zero.mp this).resolve_right hc₂
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    have : g ⟨1, by decide⟩ * c₁ = 0 := by rw [hg2, hg3] at h0'; linarith
    exact (mul_eq_zero.mp this).resolve_right hc₁
  intro i
  rcases i with ⟨val, hval⟩
  fin_cases val
  · exact absurd rfl hval
  · exact hg1
  · exact hg2
  · exact hg3

private lemma angle_add_angle_lt_pi_of_cos_sum_pos {p₁ p₂ p₃ q₁ q₂ q₃ : R3}
    (hcos : 0 < Real.cos (∠ p₁ p₂ p₃) + Real.cos (∠ q₁ q₂ q₃)) :
    ∠ p₁ p₂ p₃ + ∠ q₁ q₂ q₃ < Real.pi := by
  set θ₁ := ∠ p₁ p₂ p₃
  set θ₂ := ∠ q₁ q₂ q₃
  have h1_mem : θ₁ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
  have h2_mem : Real.pi - θ₂ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨sub_nonneg.mpr (angle_le_pi _ _ _), sub_le_self _ (angle_nonneg _ _ _)⟩
  have hcos_lt : Real.cos (Real.pi - θ₂) < Real.cos θ₁ := by
    rw [Real.cos_pi_sub]
    linarith
  have hlt : θ₁ < Real.pi - θ₂ := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn h2_mem h1_mem hle) hcos_lt
  linarith

private lemma pi_lt_angle_add_angle_of_cos_sum_neg {p₁ p₂ p₃ q₁ q₂ q₃ : R3}
    (hcos : Real.cos (∠ p₁ p₂ p₃) + Real.cos (∠ q₁ q₂ q₃) < 0) :
    Real.pi < ∠ p₁ p₂ p₃ + ∠ q₁ q₂ q₃ := by
  set θ₁ := ∠ p₁ p₂ p₃
  set θ₂ := ∠ q₁ q₂ q₃
  have h1_mem : θ₁ ∈ Set.Icc (0 : ℝ) Real.pi := ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
  have h2_mem : Real.pi - θ₂ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨sub_nonneg.mpr (angle_le_pi _ _ _), sub_le_self _ (angle_nonneg _ _ _)⟩
  have hcos_lt : Real.cos θ₁ < Real.cos (Real.pi - θ₂) := by
    rw [Real.cos_pi_sub]
    linarith
  have hlt : Real.pi - θ₂ < θ₁ := by
    by_contra hle
    push Not at hle
    exact not_lt_of_ge (Real.strictAntiOn_cos.antitoneOn h1_mem h2_mem hle) hcos_lt
  linarith

private lemma cos_angle_add_cos_angle_pos_of_sq {u₁ v₁ u₂ v₂ : R3}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hd₁ : 0 < inner ℝ u₁ v₁) (hd₂ : inner ℝ u₂ v₂ < 0)
    (hsq : inner ℝ u₂ v₂ ^ 2 * (‖u₁‖ ^ 2 * ‖v₁‖ ^ 2) <
      inner ℝ u₁ v₁ ^ 2 * (‖u₂‖ ^ 2 * ‖v₂‖ ^ 2)) :
    0 < Real.cos (InnerProductGeometry.angle u₁ v₁) +
      Real.cos (InnerProductGeometry.angle u₂ v₂) := by
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
  have hr₁ : 0 < ‖u₁‖ * ‖v₁‖ := mul_pos (norm_pos_iff.mpr hu₁) (norm_pos_iff.mpr hv₁)
  have hr₂ : 0 < ‖u₂‖ * ‖v₂‖ := mul_pos (norm_pos_iff.mpr hu₂) (norm_pos_iff.mpr hv₂)
  rw [div_add_div _ _ hr₁.ne' hr₂.ne']
  set A := inner ℝ u₁ v₁ * (‖u₂‖ * ‖v₂‖)
  set B := (-inner ℝ u₂ v₂) * (‖u₁‖ * ‖v₁‖)
  have hA : 0 < A := mul_pos hd₁ hr₂
  have hB : 0 < B := mul_pos (neg_pos.mpr hd₂) hr₁
  have hsq' : B ^ 2 < A ^ 2 := by
    dsimp only [A, B]
    nlinarith [sq_nonneg (inner ℝ u₁ v₁), sq_nonneg (inner ℝ u₂ v₂), sq_nonneg ‖u₁‖,
      sq_nonneg ‖v₁‖, sq_nonneg ‖u₂‖, sq_nonneg ‖v₂‖]
  have hAB : B < A := by nlinarith
  have hnum : 0 < inner ℝ u₁ v₁ * (‖u₂‖ * ‖v₂‖) + ‖u₁‖ * ‖v₁‖ * inner ℝ u₂ v₂ := by
    have heq : inner ℝ u₁ v₁ * (‖u₂‖ * ‖v₂‖) + ‖u₁‖ * ‖v₁‖ * inner ℝ u₂ v₂ = A - B := by
      dsimp only [A, B]; ring
    linarith
  exact div_pos hnum (mul_pos hr₁ hr₂)

private lemma cos_angle_add_cos_angle_pos_of_nonneg {u₁ v₁ u₂ v₂ : R3}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hd₁ : 0 < inner ℝ u₁ v₁) (hd₂ : 0 ≤ inner ℝ u₂ v₂) :
    0 < Real.cos (InnerProductGeometry.angle u₁ v₁) +
      Real.cos (InnerProductGeometry.angle u₂ v₂) := by
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
  have hr₁ : 0 < ‖u₁‖ * ‖v₁‖ := mul_pos (norm_pos_iff.mpr hu₁) (norm_pos_iff.mpr hv₁)
  have hr₂ : 0 < ‖u₂‖ * ‖v₂‖ := mul_pos (norm_pos_iff.mpr hu₂) (norm_pos_iff.mpr hv₂)
  rw [div_add_div _ _ hr₁.ne' hr₂.ne']
  exact div_pos (by nlinarith) (mul_pos hr₁ hr₂)

private lemma cos_angle_add_cos_angle_neg_of_sq {u₁ v₁ u₂ v₂ : R3}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hd₁ : inner ℝ u₁ v₁ < 0) (hd₂ : 0 ≤ inner ℝ u₂ v₂)
    (hsq : inner ℝ u₂ v₂ ^ 2 * (‖u₁‖ ^ 2 * ‖v₁‖ ^ 2) <
      inner ℝ u₁ v₁ ^ 2 * (‖u₂‖ ^ 2 * ‖v₂‖ ^ 2)) :
    Real.cos (InnerProductGeometry.angle u₁ v₁) +
      Real.cos (InnerProductGeometry.angle u₂ v₂) < 0 := by
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
  have hr₁ : 0 < ‖u₁‖ * ‖v₁‖ := mul_pos (norm_pos_iff.mpr hu₁) (norm_pos_iff.mpr hv₁)
  have hr₂ : 0 < ‖u₂‖ * ‖v₂‖ := mul_pos (norm_pos_iff.mpr hu₂) (norm_pos_iff.mpr hv₂)
  rw [div_add_div _ _ hr₁.ne' hr₂.ne']
  set A := (-inner ℝ u₁ v₁) * (‖u₂‖ * ‖v₂‖)
  set B := inner ℝ u₂ v₂ * (‖u₁‖ * ‖v₁‖)
  have hA : 0 < A := mul_pos (neg_pos.mpr hd₁) hr₂
  have hB : 0 ≤ B := mul_nonneg hd₂ (le_of_lt hr₁)
  have hsq' : B ^ 2 < A ^ 2 := by
    dsimp only [A, B]
    nlinarith [sq_nonneg (inner ℝ u₁ v₁), sq_nonneg (inner ℝ u₂ v₂), sq_nonneg ‖u₁‖,
      sq_nonneg ‖v₁‖, sq_nonneg ‖u₂‖, sq_nonneg ‖v₂‖]
  have hBA : B < A := by nlinarith
  have hnum : inner ℝ u₁ v₁ * (‖u₂‖ * ‖v₂‖) + ‖u₁‖ * ‖v₁‖ * inner ℝ u₂ v₂ < 0 := by
    have heq : inner ℝ u₁ v₁ * (‖u₂‖ * ‖v₂‖) + ‖u₁‖ * ‖v₁‖ * inner ℝ u₂ v₂ = B - A := by
      dsimp only [A, B]; ring
    linarith
  exact div_neg_of_neg_of_pos hnum (mul_pos hr₁ hr₂)

private lemma cos_angle_add_cos_angle_neg_of_nonpos {u₁ v₁ u₂ v₂ : R3}
    (hu₁ : u₁ ≠ 0) (hv₁ : v₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hd₁ : inner ℝ u₁ v₁ ≤ 0) (hd₂ : inner ℝ u₂ v₂ < 0) :
    Real.cos (InnerProductGeometry.angle u₁ v₁) +
      Real.cos (InnerProductGeometry.angle u₂ v₂) < 0 := by
  rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle]
  have hr₁ : 0 < ‖u₁‖ * ‖v₁‖ := mul_pos (norm_pos_iff.mpr hu₁) (norm_pos_iff.mpr hv₁)
  have hr₂ : 0 < ‖u₂‖ * ‖v₂‖ := mul_pos (norm_pos_iff.mpr hu₂) (norm_pos_iff.mpr hv₂)
  rw [div_add_div _ _ hr₁.ne' hr₂.ne']
  exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos hr₁ hr₂)

/-- The four vertices `a = (0,0,0)`, `b = (1,0,0)`, `c = (4.91, 3.24, 0)`,
`d = (-3.54, 1.98, 4.58)` of the first example tetrahedron in `ℝ³`. -/
noncomputable def oneQ3Points : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => pt3 0 0 0
  | 1 => pt3 1 0 0
  | 2 => pt3 (491 / 100) (324 / 100) 0
  | 3 => pt3 (-354 / 100) (198 / 100) (458 / 100)

/-- The nondegenerate Euclidean tetrahedron `oneQ3Tetrahedron` in `ℝ³`. -/
noncomputable def oneQ3Tetrahedron : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 where
  points := oneQ3Points
  independent := by
    have hpts : oneQ3Points =
        ![pt3 0 0 0, pt3 1 0 0, pt3 (491 / 100) (324 / 100) 0,
          pt3 (-354 / 100) (198 / 100) (458 / 100)] := by
      ext i; fin_cases i <;> rfl
    rw [hpts]
    exact affineIndependent_four_of_triangular 1 (324 / 100) (491 / 100) (-354 / 100)
      (198 / 100) (458 / 100) (by norm_num) (by norm_num) (by norm_num)

private lemma oneQ3_ext_1_0 : exteriorAngle oneQ3Tetrahedron 1 0 ≤ Real.pi := by
  rw [exteriorAngle_eq oneQ3Tetrahedron (v := 0) (f := 1) (g₁ := 2) (g₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 0) (f := 2) (u := 1) (w := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 0) (f := 3) (u := 1) (w := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    add_comm]
  apply le_of_lt
  apply angle_add_angle_lt_pi_of_cos_sum_pos
  simp only [EuclideanGeometry.angle, oneQ3Tetrahedron, oneQ3Points, pt3_sub]
  refine cos_angle_add_cos_angle_pos_of_sq
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    ?_ ?_ ?_
  · rw [inner_pt3]; norm_num
  · rw [inner_pt3]; norm_num
  · simp only [inner_pt3, norm_sq_pt3]; norm_num

private lemma oneQ3_ext_1_2 : exteriorAngle oneQ3Tetrahedron 1 2 ≤ Real.pi := by
  rw [exteriorAngle_eq oneQ3Tetrahedron (v := 2) (f := 1) (g₁ := 0) (g₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 2) (f := 0) (u := 1) (w := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 2) (f := 3) (u := 1) (w := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  apply le_of_lt
  apply angle_add_angle_lt_pi_of_cos_sum_pos
  simp only [EuclideanGeometry.angle, oneQ3Tetrahedron, oneQ3Points, pt3_sub]
  refine cos_angle_add_cos_angle_pos_of_nonneg
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    ?_ ?_
  · rw [inner_pt3]; norm_num
  · rw [inner_pt3]; norm_num

private lemma oneQ3_ext_1_3 : exteriorAngle oneQ3Tetrahedron 1 3 ≤ Real.pi := by
  rw [exteriorAngle_eq oneQ3Tetrahedron (v := 3) (f := 1) (g₁ := 0) (g₂ := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 3) (f := 0) (u := 1) (w := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 3) (f := 2) (u := 1) (w := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  apply le_of_lt
  apply angle_add_angle_lt_pi_of_cos_sum_pos
  simp only [EuclideanGeometry.angle, oneQ3Tetrahedron, oneQ3Points, pt3_sub]
  refine cos_angle_add_cos_angle_pos_of_nonneg
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    ?_ ?_
  · rw [inner_pt3]; norm_num
  · rw [inner_pt3]; norm_num

/-- Face `1` (`B = cda`) of `oneQ3Tetrahedron` has a 3-vertex quasigeodesic boundary. -/
theorem oneQ3Tetrahedron_faceB_quasigeodesic :
    IsFaceBoundaryQuasigeodesic oneQ3Tetrahedron 1 := by
  rw [isFaceBoundaryQuasigeodesic_iff_forall_exteriorAngle_le_pi]
  intro v hv
  fin_cases v
  · exact oneQ3_ext_1_0
  · exact absurd rfl hv
  · exact oneQ3_ext_1_2
  · exact oneQ3_ext_1_3

/-- Face `0` (`A = bdc`) of `oneQ3Tetrahedron` fails at vertex `1` (`b`). -/
theorem oneQ3Tetrahedron_faceA_fails : FaceFailsAt oneQ3Tetrahedron 0 1 := by
  rw [faceFailsAt_iff]
  refine ⟨by decide, ?_⟩
  rw [exteriorAngle_eq oneQ3Tetrahedron (v := 1) (f := 0) (g₁ := 2) (g₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 1) (f := 2) (u := 0) (w := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 1) (f := 3) (u := 0) (w := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    add_comm]
  apply pi_lt_angle_add_angle_of_cos_sum_neg
  simp only [EuclideanGeometry.angle, oneQ3Tetrahedron, oneQ3Points, pt3_sub]
  refine cos_angle_add_cos_angle_neg_of_sq
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    ?_ ?_ ?_
  · rw [inner_pt3]; norm_num
  · rw [inner_pt3]; norm_num
  · simp only [inner_pt3, norm_sq_pt3]; norm_num

/-- Face `2` (`C = adb`) of `oneQ3Tetrahedron` fails at vertex `1` (`b`). -/
theorem oneQ3Tetrahedron_faceC_fails : FaceFailsAt oneQ3Tetrahedron 2 1 := by
  rw [faceFailsAt_iff]
  refine ⟨by decide, ?_⟩
  rw [exteriorAngle_eq oneQ3Tetrahedron (v := 1) (f := 2) (g₁ := 0) (g₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 1) (f := 0) (u := 2) (w := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 1) (f := 3) (u := 2) (w := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  apply pi_lt_angle_add_angle_of_cos_sum_neg
  simp only [EuclideanGeometry.angle, oneQ3Tetrahedron, oneQ3Points, pt3_sub]
  refine cos_angle_add_cos_angle_neg_of_nonpos
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    ?_ ?_
  · rw [inner_pt3]; norm_num
  · rw [inner_pt3]; norm_num

/-- Face `3` (`D = abc`) of `oneQ3Tetrahedron` fails at vertex `0` (`a`). -/
theorem oneQ3Tetrahedron_faceD_fails : FaceFailsAt oneQ3Tetrahedron 3 0 := by
  rw [faceFailsAt_iff]
  refine ⟨by decide, ?_⟩
  rw [exteriorAngle_eq oneQ3Tetrahedron (v := 0) (f := 3) (g₁ := 1) (g₂ := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 0) (f := 1) (u := 2) (w := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle oneQ3Tetrahedron (v := 0) (f := 2) (u := 1) (w := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  apply pi_lt_angle_add_angle_of_cos_sum_neg
  simp only [EuclideanGeometry.angle, oneQ3Tetrahedron, oneQ3Points, pt3_sub]
  refine cos_angle_add_cos_angle_neg_of_nonpos
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    ?_ ?_
  · rw [inner_pt3]; norm_num
  · rw [inner_pt3]; norm_num

/-- Face `1` (`B = cda`) is the unique face of `oneQ3Tetrahedron` whose boundary is a 3-vertex
quasigeodesic. -/
theorem oneQ3Tetrahedron_unique_quasigeodesic_face (f : Fin 4) :
    IsFaceBoundaryQuasigeodesic oneQ3Tetrahedron f ↔ f = 1 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf ▸ oneQ3Tetrahedron_faceB_quasigeodesic⟩
  rw [isFaceBoundaryQuasigeodesic_iff_not_exists_faceFailsAt] at hf
  fin_cases f
  · exact absurd ⟨1, oneQ3Tetrahedron_faceA_fails⟩ hf
  · rfl
  · exact absurd ⟨1, oneQ3Tetrahedron_faceC_fails⟩ hf
  · exact absurd ⟨0, oneQ3Tetrahedron_faceD_fails⟩ hf

end Papers.arxiv_2109_07444

end
