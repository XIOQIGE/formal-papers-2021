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
# Tetrahedron with No 2-Vertex Quasigeodesic from `arXiv:2109.07444`

This module formalizes the explicit tetrahedron constructed in Section 5 of Joseph O'Rourke,
*"Every Tetrahedron has a 3-vertex Quasigeodesic"* (`arXiv:2109.07444`):
`a = (0,0,0)`, `b = (1,0,0)`, `c = (4.40, 2.02, 0)`, `d = (-0.97, 0.16, 1.46)`.
Its face `B = cda` (`1`) has a 3-vertex quasigeodesic boundary, while none of its six edges
supports a simple closed 2-vertex quasigeodesic.

## Main declarations

- `Papers.arxiv_2109_07444.IsEdgeTwoVertexQuasigeodesic`: planar-development characterization of a
  simple closed 2-vertex quasigeodesic containing edge `uv` of a tetrahedron.
- `Papers.arxiv_2109_07444.noTwoVertexQGPoints`: coordinates of the four vertices `a, b, c, d`.
- `Papers.arxiv_2109_07444.noTwoVertexQGTetrahedron`: nondegenerate `Affine.Simplex ℝ` in `ℝ³`.
- `Papers.arxiv_2109_07444.noTwoVertexQGTetrahedron_faceB_quasigeodesic`: face `1` (`B = cda`)
  has a 3-vertex quasigeodesic boundary.
- `Papers.arxiv_2109_07444.noTwoVertexQGTetrahedron_not_isEdgeTwoVertexQuasigeodesic`: none of
  the six edges of `noTwoVertexQGTetrahedron` is part of a 2-vertex quasigeodesic.

## Source correspondence

- Compiled source `Q3.tex` (`arXiv:2109.07444`), Section 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07444

open EuclideanGeometry

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def pt3 (x y z : ℝ) : R3 :=
  WithLp.toLp 2 ![x, y, z]

private noncomputable def pt2 (x y : ℝ) : R2 :=
  WithLp.toLp 2 ![x, y]

private lemma pt3_sub (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    pt3 x₁ y₁ z₁ -ᵥ pt3 x₂ y₂ z₂ = pt3 (x₁ - x₂) (y₁ - y₂) (z₁ - z₂) := by
  ext i
  fin_cases i <;> simp [pt3, vsub_eq_sub]

private lemma pt2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    pt2 x₁ y₁ -ᵥ pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> simp [pt2, vsub_eq_sub]

private lemma inner_pt3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    inner ℝ (pt3 x₁ y₁ z₁) (pt3 x₂ y₂ z₂) = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp [pt3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

private lemma inner_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (pt2 x₁ y₁) (pt2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  simp [pt2, PiLp.inner_apply, Fin.sum_univ_two]
  ring

private lemma norm_sq_pt3 (x y z : ℝ) :
    ‖pt3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pt3]
  ring

private lemma dist_sq_pt3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    dist (pt3 x₁ y₁ z₁) (pt3 x₂ y₂ z₂) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  rw [dist_eq_norm_vsub, pt3_sub, norm_sq_pt3]

private lemma pt3_ne_zero_of_z_ne_zero {x y z : ℝ} (hz : z ≠ 0) : pt3 x y z ≠ 0 := by
  intro h
  have h2 := congr_arg (fun v : R3 ↦ v 2) h
  simp only [pt3, PiLp.zero_apply, Matrix.cons_val_two] at h2
  exact hz h2

private lemma pt3_ne_zero_of_x_ne_zero {x y z : ℝ} (hx : x ≠ 0) : pt3 x y z ≠ 0 := by
  intro h
  have h0 := congr_arg (fun v : R3 ↦ v 0) h
  simp only [pt3, PiLp.zero_apply, Matrix.cons_val_zero] at h0
  exact hx h0

private lemma pt2_ne_zero_of_y_ne_zero {x y : ℝ} (hy : y ≠ 0) : pt2 x y ≠ 0 := by
  intro h
  have h1 := congr_arg (fun v : R2 ↦ v 1) h
  simp only [pt2, PiLp.zero_apply, Matrix.cons_val_one] at h1
  exact hy h1

private lemma cos_angle_pt2_neg {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (hy₁ : y₀ - y₁ ≠ 0) (hy₂ : y₂ - y₁ ≠ 0)
    (hinner : (x₀ - x₁) * (x₂ - x₁) + (y₀ - y₁) * (y₂ - y₁) < 0) :
    Real.cos (∠ (pt2 x₀ y₀) (pt2 x₁ y₁) (pt2 x₂ y₂)) < 0 := by
  simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, pt2_sub]
  refine div_neg_of_neg_of_pos ?_ (mul_pos
    (norm_pos_iff.mpr (pt2_ne_zero_of_y_ne_zero hy₁))
    (norm_pos_iff.mpr (pt2_ne_zero_of_y_ne_zero hy₂)))
  rwa [inner_pt2]

private lemma edge_01_inner_neg (L xu yu xv yv : ℝ) (hL_pos : 0 < L)
    (hL2 : L ^ 2 = 344281 / 10000)
    (hxu : 2 * L * xu = 547704 / 10000)
    (hxv : 2 * L * xv = 440304 / 10000)
    (hyu2 : yu ^ 2 = 234404 / 10000 - xu ^ 2)
    (hyv2 : yv ^ 2 = 156404 / 10000 - xv ^ 2) :
    (0 - xv) * (xu - xv) + (0 - -yv) * (yu - -yv) < 0 := by
  have hmul : (2 * L) ^ 2 * ((0 - xv) * (xu - xv) + (0 - -yv) * (yu - -yv)) =
      (2 * L * xv) * (2 * L * xv - 2 * L * xu) +
      (2 * L) ^ 2 * yv ^ 2 + (2 * L) ^ 2 * yu * yv := by ring
  have h1 : (2 * L) ^ 2 * yu ^ 2 = 4 * L ^ 2 * (234404 / 10000) - (2 * L * xu) ^ 2 := by
    rw [hyu2]; ring
  have h2 : (2 * L) ^ 2 * yv ^ 2 = 4 * L ^ 2 * (156404 / 10000) - (2 * L * xv) ^ 2 := by
    rw [hyv2]; ring
  have hamgm : 2 * ((2 * L) ^ 2 * yu * yv) ≤
      (2 * L) ^ 2 * yu ^ 2 + (2 * L) ^ 2 * yv ^ 2 := by
    have hbase := two_mul_le_add_sq yu yv
    have h4L2_nn : 0 ≤ (2 * L) ^ 2 := by positivity
    nlinarith
  rw [hL2, hxu] at h1
  rw [hL2, hxv] at h2
  rw [hxu, hxv, h2] at hmul
  norm_num at hmul h1 h2
  have h4L2 : 0 < (2 * L) ^ 2 := by positivity
  by_contra hge
  have hmul_pos : 0 ≤ (2 * L) ^ 2 * ((0 - xv) * (xu - xv) + (0 - -yv) * (yu - -yv)) :=
    mul_nonneg (le_of_lt h4L2) (le_of_not_gt hge)
  norm_num at hmul_pos
  linarith

private lemma edge_right_inner_neg (L xu yu xv yv c d₁ d₂ : ℝ) (hL_pos : 0 < L)
    (hL2 : L ^ 2 = c)
    (hyu2 : yu ^ 2 = d₁ - xu ^ 2)
    (hyv2 : yv ^ 2 = d₂ - xv ^ 2)
    (hneg : 2 * ((2 * c - 2 * L * xu) * (2 * L * xv - 2 * L * xu) +
      (4 * c * d₁ - (2 * L * xu) ^ 2)) +
      ((4 * c * d₁ - (2 * L * xu) ^ 2) + (4 * c * d₂ - (2 * L * xv) ^ 2)) < 0) :
    (L - xu) * (xv - xu) + (0 - yu) * (-yv - yu) < 0 := by
  have h1 : (2 * L) ^ 2 * yu ^ 2 = 4 * c * d₁ - (2 * L * xu) ^ 2 := by
    calc (2 * L) ^ 2 * yu ^ 2 = 4 * L ^ 2 * d₁ - (2 * L * xu) ^ 2 := by rw [hyu2]; ring
      _ = 4 * c * d₁ - (2 * L * xu) ^ 2 := by rw [hL2]
  have h2 : (2 * L) ^ 2 * yv ^ 2 = 4 * c * d₂ - (2 * L * xv) ^ 2 := by
    calc (2 * L) ^ 2 * yv ^ 2 = 4 * L ^ 2 * d₂ - (2 * L * xv) ^ 2 := by rw [hyv2]; ring
      _ = 4 * c * d₂ - (2 * L * xv) ^ 2 := by rw [hL2]
  have hamgm : 2 * ((2 * L) ^ 2 * yu * yv) ≤
      (2 * L) ^ 2 * yu ^ 2 + (2 * L) ^ 2 * yv ^ 2 := by
    have hbase := two_mul_le_add_sq yu yv
    have h4L2_nn : 0 ≤ (2 * L) ^ 2 := by positivity
    nlinarith
  have hmul : 2 * ((2 * L) ^ 2 * ((L - xu) * (xv - xu) + (0 - yu) * (-yv - yu))) =
      2 * ((2 * c - 2 * L * xu) * (2 * L * xv - 2 * L * xu) +
      (4 * c * d₁ - (2 * L * xu) ^ 2)) + 2 * ((2 * L) ^ 2 * yu * yv) := by
    calc 2 * ((2 * L) ^ 2 * ((L - xu) * (xv - xu) + (0 - yu) * (-yv - yu)))
      _ = 2 * ((2 * L ^ 2 - 2 * L * xu) * (2 * L * xv - 2 * L * xu) +
          (2 * L) ^ 2 * yu ^ 2) + 2 * ((2 * L) ^ 2 * yu * yv) := by ring
      _ = 2 * ((2 * c - 2 * L * xu) * (2 * L * xv - 2 * L * xu) +
          (4 * c * d₁ - (2 * L * xu) ^ 2)) + 2 * ((2 * L) ^ 2 * yu * yv) := by rw [h1, hL2]
  by_contra hge
  have hmul_pos : 0 ≤ 2 * ((2 * L) ^ 2 * ((L - xu) * (xv - xu) + (0 - yu) * (-yv - yu))) :=
    mul_nonneg (by norm_num) (mul_nonneg (by positivity) (le_of_not_gt hge))
  linarith

private lemma y_sq_and_pos_of_mul (L x y_sq c d : ℝ) (hL_pos : 0 < L)
    (hL2 : L ^ 2 = c) (hx : 2 * L * x = d) (hpos : 0 < 4 * c * y_sq - d ^ 2) :
    Real.sqrt (max 0 (y_sq - x ^ 2)) ^ 2 = y_sq - x ^ 2 ∧
      0 < Real.sqrt (max 0 (y_sq - x ^ 2)) := by
  have h4L2 : 0 < (2 * L) ^ 2 := by positivity
  have hprod : (2 * L) ^ 2 * (y_sq - x ^ 2) = 4 * c * y_sq - d ^ 2 := by
    calc (2 * L) ^ 2 * (y_sq - x ^ 2) = 4 * L ^ 2 * y_sq - (2 * L * x) ^ 2 := by ring
      _ = 4 * c * y_sq - d ^ 2 := by rw [hL2, hx]
  have hlt : 0 < y_sq - x ^ 2 := by nlinarith
  have hnn : 0 ≤ y_sq - x ^ 2 := le_of_lt hlt
  rw [max_eq_right hnn, Real.sq_sqrt hnn]
  exact ⟨rfl, Real.sqrt_pos.mpr hlt⟩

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

private lemma angle_r3_add_angle_r2_gt_pi {p₁ p₂ p₃ : R3} {q₁ q₂ q₃ : R2}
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

/-- Planar-development condition that edge `uv` (`u ≠ v`) of a tetrahedron `T` belongs to a
simple closed 2-vertex quasigeodesic passing through `u` and `v`: developing the two faces
`{u, w, x}` and `{v, w, x}` incident to the opposite edge `wx` into `ℝ²` along
`w₂ = (0, 0)`, `x₂ = (L, 0)` with `u₂ = (xu, yu)` (`yu > 0`) and `v₂ = (xv, -yv)` (`yv > 0`),
the geodesic chord `u₂v₂` crosses the open edge `(w₂, x₂)` (`0 < xu * yv + xv * yu < L * (yu + yv)`)
and all four vertex side angles at `u` and `v` are at most `π`. -/
def IsEdgeTwoVertexQuasigeodesic {V : Type*} {P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    (T : Affine.Simplex ℝ P 3) (u v : Fin 4) : Prop :=
  u ≠ v ∧ ∀ w x : Fin 4,
    u ≠ w → u ≠ x → v ≠ w → v ≠ x → w ≠ x →
    let L := dist (T.points w) (T.points x)
    let xu := (dist (T.points u) (T.points w) ^ 2 + L ^ 2 -
      dist (T.points u) (T.points x) ^ 2) / (2 * L)
    let yu := Real.sqrt (max 0 (dist (T.points u) (T.points w) ^ 2 - xu ^ 2))
    let xv := (dist (T.points v) (T.points w) ^ 2 + L ^ 2 -
      dist (T.points v) (T.points x) ^ 2) / (2 * L)
    let yv := Real.sqrt (max 0 (dist (T.points v) (T.points w) ^ 2 - xv ^ 2))
    let u₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![xu, yu]
    let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![xv, -yv]
    let w₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![L, 0]
    0 < xu * yv + xv * yu ∧
    xu * yv + xv * yu < L * (yu + yv) ∧
    ∠ (T.points v) (T.points u) (T.points w) + ∠ w₂ u₂ v₂ ≤ Real.pi ∧
    ∠ (T.points v) (T.points u) (T.points x) + ∠ x₂ u₂ v₂ ≤ Real.pi ∧
    ∠ (T.points u) (T.points v) (T.points w) + ∠ w₂ v₂ u₂ ≤ Real.pi ∧
    ∠ (T.points u) (T.points v) (T.points x) + ∠ x₂ v₂ u₂ ≤ Real.pi

/-- The four vertices `a = (0,0,0)`, `b = (1,0,0)`, `c = (4.40, 2.02, 0)`,
`d = (-0.97, 0.16, 1.46)` of the second example tetrahedron in `ℝ³` (Section 5). -/
noncomputable def noTwoVertexQGPoints : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => pt3 0 0 0
  | 1 => pt3 1 0 0
  | 2 => pt3 (440 / 100) (202 / 100) 0
  | 3 => pt3 (-97 / 100) (16 / 100) (146 / 100)

/-- The nondegenerate Euclidean tetrahedron `noTwoVertexQGTetrahedron` in `ℝ³`. -/
noncomputable def noTwoVertexQGTetrahedron : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 where
  points := noTwoVertexQGPoints
  independent := by
    have hpts : noTwoVertexQGPoints =
        ![pt3 0 0 0, pt3 1 0 0, pt3 (440 / 100) (202 / 100) 0,
          pt3 (-97 / 100) (16 / 100) (146 / 100)] := by
      ext i; fin_cases i <;> rfl
    rw [hpts]
    exact affineIndependent_four_of_triangular 1 (202 / 100) (440 / 100) (-97 / 100)
      (16 / 100) (146 / 100) (by norm_num) (by norm_num) (by norm_num)

private lemma noTwoVertexQG_ext_1_0 : exteriorAngle noTwoVertexQGTetrahedron 1 0 ≤ Real.pi := by
  rw [exteriorAngle_eq noTwoVertexQGTetrahedron (v := 0) (f := 1) (g₁ := 2) (g₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle noTwoVertexQGTetrahedron (v := 0) (f := 2) (u := 1) (w := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle noTwoVertexQGTetrahedron (v := 0) (f := 3) (u := 1) (w := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    add_comm]
  apply le_of_lt
  apply angle_add_angle_lt_pi_of_cos_sum_pos
  simp only [EuclideanGeometry.angle, noTwoVertexQGTetrahedron, noTwoVertexQGPoints, pt3_sub]
  refine cos_angle_add_cos_angle_pos_of_sq
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    ?_ ?_ ?_
  · rw [inner_pt3]; norm_num
  · rw [inner_pt3]; norm_num
  · simp only [inner_pt3, norm_sq_pt3]; norm_num

private lemma noTwoVertexQG_ext_1_2 : exteriorAngle noTwoVertexQGTetrahedron 1 2 ≤ Real.pi := by
  rw [exteriorAngle_eq noTwoVertexQGTetrahedron (v := 2) (f := 1) (g₁ := 0) (g₂ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle noTwoVertexQGTetrahedron (v := 2) (f := 0) (u := 1) (w := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle noTwoVertexQGTetrahedron (v := 2) (f := 3) (u := 1) (w := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  apply le_of_lt
  apply angle_add_angle_lt_pi_of_cos_sum_pos
  simp only [EuclideanGeometry.angle, noTwoVertexQGTetrahedron, noTwoVertexQGPoints, pt3_sub]
  refine cos_angle_add_cos_angle_pos_of_nonneg
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    (pt3_ne_zero_of_x_ne_zero (by norm_num))
    ?_ ?_
  · rw [inner_pt3]; norm_num
  · rw [inner_pt3]; norm_num

private lemma noTwoVertexQG_ext_1_3 : exteriorAngle noTwoVertexQGTetrahedron 1 3 ≤ Real.pi := by
  rw [exteriorAngle_eq noTwoVertexQGTetrahedron (v := 3) (f := 1) (g₁ := 0) (g₂ := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle noTwoVertexQGTetrahedron (v := 3) (f := 0) (u := 1) (w := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    faceAngle_eq_angle noTwoVertexQGTetrahedron (v := 3) (f := 2) (u := 1) (w := 0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  apply le_of_lt
  apply angle_add_angle_lt_pi_of_cos_sum_pos
  simp only [EuclideanGeometry.angle, noTwoVertexQGTetrahedron, noTwoVertexQGPoints, pt3_sub]
  refine cos_angle_add_cos_angle_pos_of_nonneg
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    (pt3_ne_zero_of_z_ne_zero (by norm_num))
    ?_ ?_
  · rw [inner_pt3]; norm_num
  · rw [inner_pt3]; norm_num

/-- Face `1` (`B = cda`) of `noTwoVertexQGTetrahedron` has a 3-vertex quasigeodesic boundary. -/
theorem noTwoVertexQGTetrahedron_faceB_quasigeodesic :
    IsFaceBoundaryQuasigeodesic noTwoVertexQGTetrahedron 1 := by
  rw [isFaceBoundaryQuasigeodesic_iff_forall_exteriorAngle_le_pi]
  intro v hv
  fin_cases v
  · exact noTwoVertexQG_ext_1_0
  · exact absurd rfl hv
  · exact noTwoVertexQG_ext_1_2
  · exact noTwoVertexQG_ext_1_3

private lemma noTwoVertexQG_not_edge_01 :
    ¬ IsEdgeTwoVertexQuasigeodesic noTwoVertexQGTetrahedron 0 1 := by
  intro ⟨_, h⟩
  have h01 := h 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [noTwoVertexQGTetrahedron, noTwoVertexQGPoints] at h01
  set L := dist (pt3 (440 / 100) (202 / 100) 0) (pt3 (-97 / 100) (16 / 100) (146 / 100))
  have hL2 : L ^ 2 = 344281 / 10000 := by
    dsimp only [L]; rw [dist_sq_pt3]; norm_num
  have hL_pos : 0 < L := by
    have : 0 < L ^ 2 := by linarith
    have hL_nn : 0 ≤ L := dist_nonneg
    nlinarith
  have h02 : dist (pt3 0 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 = 234404 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  have h03 : dist (pt3 0 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2 =
      30981 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  have h12 : dist (pt3 1 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 = 156404 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  have h13 : dist (pt3 1 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2 =
      60381 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  obtain ⟨_, _, _, _, hside, _⟩ := h01
  set xu := (dist (pt3 0 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 + L ^ 2 -
    dist (pt3 0 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2) / (2 * L)
  set yu := Real.sqrt (max 0 (dist (pt3 0 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 - xu ^ 2))
  set xv := (dist (pt3 1 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 + L ^ 2 -
    dist (pt3 1 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2) / (2 * L)
  set yv := Real.sqrt (max 0 (dist (pt3 1 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 - xv ^ 2))
  have hxu_mul : 2 * L * xu = 547704 / 10000 := by
    dsimp only [xu]; rw [mul_div_cancel₀ _ (by linarith)]; linarith
  have hxv_mul : 2 * L * xv = 440304 / 10000 := by
    dsimp only [xv]; rw [mul_div_cancel₀ _ (by linarith)]; linarith
  obtain ⟨hyu2, hyu_pos⟩ := y_sq_and_pos_of_mul L xu
    (dist (pt3 0 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2) (344281 / 10000) (547704 / 10000)
    hL_pos hL2 hxu_mul (by rw [h02]; norm_num)
  change yu ^ 2 = dist (pt3 0 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 - xu ^ 2 at hyu2
  change 0 < yu at hyu_pos
  rw [h02] at hyu2
  obtain ⟨hyv2, hyv_pos⟩ := y_sq_and_pos_of_mul L xv
    (dist (pt3 1 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2) (344281 / 10000) (440304 / 10000)
    hL_pos hL2 hxv_mul (by rw [h12]; norm_num)
  change yv ^ 2 = dist (pt3 1 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 - xv ^ 2 at hyv2
  change 0 < yv at hyv_pos
  rw [h12] at hyv2
  refine not_lt_of_ge hside ?_
  apply angle_r3_add_angle_r2_gt_pi
  have hcos1_neg : Real.cos (∠ (pt3 0 0 0) (pt3 1 0 0)
      (pt3 (440 / 100) (202 / 100) 0)) < 0 := by
    simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, pt3_sub]
    refine div_neg_of_neg_of_pos ?_ (mul_pos
      (norm_pos_iff.mpr (pt3_ne_zero_of_x_ne_zero (by norm_num)))
      (norm_pos_iff.mpr (pt3_ne_zero_of_x_ne_zero (by norm_num))))
    rw [inner_pt3]; norm_num
  have hcos2_neg : Real.cos (∠ (WithLp.toLp 2 ![0, 0] : R2) (WithLp.toLp 2 ![xv, -yv])
      (WithLp.toLp 2 ![xu, yu])) < 0 := by
    change Real.cos (∠ (pt2 0 0) (pt2 xv (-yv)) (pt2 xu yu)) < 0
    exact cos_angle_pt2_neg (by linarith) (by linarith)
      (edge_01_inner_neg L xu yu xv yv hL_pos hL2 hxu_mul hxv_mul hyu2 hyv2)
  linarith

private lemma noTwoVertexQG_not_edge_02 :
    ¬ IsEdgeTwoVertexQuasigeodesic noTwoVertexQGTetrahedron 0 2 := by
  intro ⟨_, h⟩
  have h02 := h 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [noTwoVertexQGTetrahedron, noTwoVertexQGPoints] at h02
  set L := dist (pt3 1 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100))
  have hL2 : L ^ 2 = 60381 / 10000 := by dsimp only [L]; rw [dist_sq_pt3]; norm_num
  have hL_pos : 0 < L := by
    have : 0 < L ^ 2 := by linarith
    have hL_nn : 0 ≤ L := dist_nonneg
    nlinarith
  have h01 : dist (pt3 0 0 0) (pt3 1 0 0) ^ 2 = 1 := by rw [dist_sq_pt3]; norm_num
  have h03 : dist (pt3 0 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2 =
      30981 / 10000 := by rw [dist_sq_pt3]; norm_num
  have h21 : dist (pt3 (440 / 100) (202 / 100) 0) (pt3 1 0 0) ^ 2 = 156404 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  have h23 : dist (pt3 (440 / 100) (202 / 100) 0)
      (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2 = 344281 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  obtain ⟨_, _, _, hside, _, _⟩ := h02
  set xu := (dist (pt3 0 0 0) (pt3 1 0 0) ^ 2 + L ^ 2 -
    dist (pt3 0 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2) / (2 * L)
  set yu := Real.sqrt (max 0 (dist (pt3 0 0 0) (pt3 1 0 0) ^ 2 - xu ^ 2))
  set xv := (dist (pt3 (440 / 100) (202 / 100) 0) (pt3 1 0 0) ^ 2 + L ^ 2 -
    dist (pt3 (440 / 100) (202 / 100) 0)
      (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2) / (2 * L)
  set yv := Real.sqrt (max 0 (dist (pt3 (440 / 100) (202 / 100) 0) (pt3 1 0 0) ^ 2 - xv ^ 2))
  have hxu_mul : 2 * L * xu = 39400 / 10000 := by
    dsimp only [xu]; rw [mul_div_cancel₀ _ (by linarith)]; linarith
  have hxv_mul : 2 * L * xv = -127496 / 10000 := by
    dsimp only [xv]; rw [mul_div_cancel₀ _ (by linarith)]; linarith
  obtain ⟨hyu2, hyu_pos⟩ := y_sq_and_pos_of_mul L xu
    (dist (pt3 0 0 0) (pt3 1 0 0) ^ 2) (60381 / 10000) (39400 / 10000)
    hL_pos hL2 hxu_mul (by rw [h01]; norm_num)
  change yu ^ 2 = dist (pt3 0 0 0) (pt3 1 0 0) ^ 2 - xu ^ 2 at hyu2
  change 0 < yu at hyu_pos
  rw [h01] at hyu2
  obtain ⟨hyv2, _⟩ := y_sq_and_pos_of_mul L xv
    (dist (pt3 (440 / 100) (202 / 100) 0) (pt3 1 0 0) ^ 2) (60381 / 10000) (-127496 / 10000)
    hL_pos hL2 hxv_mul (by rw [h21]; norm_num)
  change yv ^ 2 = dist (pt3 (440 / 100) (202 / 100) 0) (pt3 1 0 0) ^ 2 - xv ^ 2 at hyv2
  rw [h21] at hyv2
  have hyv_nonneg : 0 ≤ yv := Real.sqrt_nonneg _
  refine not_lt_of_ge hside ?_
  apply angle_r3_add_angle_r2_gt_pi
  have hcos1_neg : Real.cos (∠ (pt3 (440 / 100) (202 / 100) 0) (pt3 0 0 0)
      (pt3 (-97 / 100) (16 / 100) (146 / 100))) < 0 := by
    simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, pt3_sub]
    refine div_neg_of_neg_of_pos ?_ (mul_pos
      (norm_pos_iff.mpr (pt3_ne_zero_of_x_ne_zero (by norm_num)))
      (norm_pos_iff.mpr (pt3_ne_zero_of_z_ne_zero (by norm_num))))
    rw [inner_pt3]; norm_num
  have hcos2_neg : Real.cos (∠ (WithLp.toLp 2 ![L, 0] : R2) (WithLp.toLp 2 ![xu, yu])
      (WithLp.toLp 2 ![xv, -yv])) < 0 := by
    change Real.cos (∠ (pt2 L 0) (pt2 xu yu) (pt2 xv (-yv))) < 0
    refine cos_angle_pt2_neg (by linarith) (by linarith) ?_
    refine edge_right_inner_neg L xu yu xv yv (60381 / 10000) 1 (156404 / 10000)
      hL_pos hL2 hyu2 hyv2 ?_
    rw [hxu_mul, hxv_mul]; norm_num
  linarith

private lemma noTwoVertexQG_not_edge_13 :
    ¬ IsEdgeTwoVertexQuasigeodesic noTwoVertexQGTetrahedron 1 3 := by
  intro ⟨_, h⟩
  have h13 := h 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [noTwoVertexQGTetrahedron, noTwoVertexQGPoints] at h13
  set L := dist (pt3 0 0 0) (pt3 (440 / 100) (202 / 100) 0)
  have hL2 : L ^ 2 = 234404 / 10000 := by dsimp only [L]; rw [dist_sq_pt3]; norm_num
  have hL_pos : 0 < L := by
    have : 0 < L ^ 2 := by linarith
    have hL_nn : 0 ≤ L := dist_nonneg
    nlinarith
  have h10 : dist (pt3 1 0 0) (pt3 0 0 0) ^ 2 = 1 := by rw [dist_sq_pt3]; norm_num
  have h12 : dist (pt3 1 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 = 156404 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  have h30 : dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 0 0 0) ^ 2 =
      30981 / 10000 := by rw [dist_sq_pt3]; norm_num
  have h32 : dist (pt3 (-97 / 100) (16 / 100) (146 / 100))
      (pt3 (440 / 100) (202 / 100) 0) ^ 2 = 344281 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  obtain ⟨_, _, _, hside, _, _⟩ := h13
  set xu := (dist (pt3 1 0 0) (pt3 0 0 0) ^ 2 + L ^ 2 -
    dist (pt3 1 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2) / (2 * L)
  set yu := Real.sqrt (max 0 (dist (pt3 1 0 0) (pt3 0 0 0) ^ 2 - xu ^ 2))
  set xv := (dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 0 0 0) ^ 2 + L ^ 2 -
    dist (pt3 (-97 / 100) (16 / 100) (146 / 100))
      (pt3 (440 / 100) (202 / 100) 0) ^ 2) / (2 * L)
  set yv := Real.sqrt (max 0 (dist (pt3 (-97 / 100) (16 / 100) (146 / 100))
    (pt3 0 0 0) ^ 2 - xv ^ 2))
  have hxu_mul : 2 * L * xu = 88000 / 10000 := by
    dsimp only [xu]; rw [mul_div_cancel₀ _ (by linarith)]; linarith
  have hxv_mul : 2 * L * xv = -78896 / 10000 := by
    dsimp only [xv]; rw [mul_div_cancel₀ _ (by linarith)]; linarith
  obtain ⟨hyu2, hyu_pos⟩ := y_sq_and_pos_of_mul L xu
    (dist (pt3 1 0 0) (pt3 0 0 0) ^ 2) (234404 / 10000) (88000 / 10000)
    hL_pos hL2 hxu_mul (by rw [h10]; norm_num)
  change yu ^ 2 = dist (pt3 1 0 0) (pt3 0 0 0) ^ 2 - xu ^ 2 at hyu2
  change 0 < yu at hyu_pos
  rw [h10] at hyu2
  obtain ⟨hyv2, _⟩ := y_sq_and_pos_of_mul L xv
    (dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 0 0 0) ^ 2) (234404 / 10000)
    (-78896 / 10000) hL_pos hL2 hxv_mul (by rw [h30]; norm_num)
  change yv ^ 2 = dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 0 0 0) ^ 2 - xv ^ 2 at hyv2
  rw [h30] at hyv2
  have hyv_nonneg : 0 ≤ yv := Real.sqrt_nonneg _
  refine not_lt_of_ge hside ?_
  apply angle_r3_add_angle_r2_gt_pi
  have hcos1_neg : Real.cos (∠ (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 1 0 0)
      (pt3 (440 / 100) (202 / 100) 0)) < 0 := by
    simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, pt3_sub]
    refine div_neg_of_neg_of_pos ?_ (mul_pos
      (norm_pos_iff.mpr (pt3_ne_zero_of_z_ne_zero (by norm_num)))
      (norm_pos_iff.mpr (pt3_ne_zero_of_x_ne_zero (by norm_num))))
    rw [inner_pt3]; norm_num
  have hcos2_neg : Real.cos (∠ (WithLp.toLp 2 ![L, 0] : R2) (WithLp.toLp 2 ![xu, yu])
      (WithLp.toLp 2 ![xv, -yv])) < 0 := by
    change Real.cos (∠ (pt2 L 0) (pt2 xu yu) (pt2 xv (-yv))) < 0
    refine cos_angle_pt2_neg (by linarith) (by linarith) ?_
    refine edge_right_inner_neg L xu yu xv yv (234404 / 10000) 1 (30981 / 10000)
      hL_pos hL2 hyu2 hyv2 ?_
    rw [hxu_mul, hxv_mul]; norm_num
  linarith

private lemma noTwoVertexQG_not_edge_03 :
    ¬ IsEdgeTwoVertexQuasigeodesic noTwoVertexQGTetrahedron 0 3 := by
  intro ⟨_, h⟩
  have h03 := h 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [noTwoVertexQGTetrahedron, noTwoVertexQGPoints] at h03
  set L := dist (pt3 1 0 0) (pt3 (440 / 100) (202 / 100) 0)
  have hL2 : L ^ 2 = 156404 / 10000 := by dsimp only [L]; rw [dist_sq_pt3]; norm_num
  have hL_pos : 0 < L := by
    have : 0 < L ^ 2 := by linarith
    have hL_nn : 0 ≤ L := dist_nonneg
    nlinarith
  have h01 : dist (pt3 0 0 0) (pt3 1 0 0) ^ 2 = 1 := by rw [dist_sq_pt3]; norm_num
  have h02 : dist (pt3 0 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2 = 234404 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  have h31 : dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 1 0 0) ^ 2 =
      60381 / 10000 := by rw [dist_sq_pt3]; norm_num
  have h32 : dist (pt3 (-97 / 100) (16 / 100) (146 / 100))
      (pt3 (440 / 100) (202 / 100) 0) ^ 2 = 344281 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  obtain ⟨hcross, _, _, _, _, _⟩ := h03
  set xu := (dist (pt3 0 0 0) (pt3 1 0 0) ^ 2 + L ^ 2 -
    dist (pt3 0 0 0) (pt3 (440 / 100) (202 / 100) 0) ^ 2) / (2 * L)
  set yu := Real.sqrt (max 0 (dist (pt3 0 0 0) (pt3 1 0 0) ^ 2 - xu ^ 2))
  set xv := (dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 1 0 0) ^ 2 + L ^ 2 -
    dist (pt3 (-97 / 100) (16 / 100) (146 / 100))
      (pt3 (440 / 100) (202 / 100) 0) ^ 2) / (2 * L)
  set yv := Real.sqrt (max 0 (dist (pt3 (-97 / 100) (16 / 100) (146 / 100))
    (pt3 1 0 0) ^ 2 - xv ^ 2))
  have hxu_neg : xu < 0 := by
    dsimp only [xu]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hxv_neg : xv < 0 := by
    dsimp only [xv]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hyu_nn : 0 ≤ yu := Real.sqrt_nonneg _
  have hyv_nn : 0 ≤ yv := Real.sqrt_nonneg _
  have hcross' : 0 < xu * yv + xv * yu := hcross
  nlinarith

private lemma noTwoVertexQG_not_edge_12 :
    ¬ IsEdgeTwoVertexQuasigeodesic noTwoVertexQGTetrahedron 1 2 := by
  intro ⟨_, h⟩
  have h12 := h 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [noTwoVertexQGTetrahedron, noTwoVertexQGPoints] at h12
  set L := dist (pt3 0 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100))
  have hL2 : L ^ 2 = 30981 / 10000 := by dsimp only [L]; rw [dist_sq_pt3]; norm_num
  have hL_pos : 0 < L := by
    have : 0 < L ^ 2 := by linarith
    have hL_nn : 0 ≤ L := dist_nonneg
    nlinarith
  have h10 : dist (pt3 1 0 0) (pt3 0 0 0) ^ 2 = 1 := by rw [dist_sq_pt3]; norm_num
  have h13 : dist (pt3 1 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2 =
      60381 / 10000 := by rw [dist_sq_pt3]; norm_num
  have h20 : dist (pt3 (440 / 100) (202 / 100) 0) (pt3 0 0 0) ^ 2 = 234404 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  have h23 : dist (pt3 (440 / 100) (202 / 100) 0)
      (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2 = 344281 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  obtain ⟨hcross, _, _, _, _, _⟩ := h12
  set xu := (dist (pt3 1 0 0) (pt3 0 0 0) ^ 2 + L ^ 2 -
    dist (pt3 1 0 0) (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2) / (2 * L)
  set yu := Real.sqrt (max 0 (dist (pt3 1 0 0) (pt3 0 0 0) ^ 2 - xu ^ 2))
  set xv := (dist (pt3 (440 / 100) (202 / 100) 0) (pt3 0 0 0) ^ 2 + L ^ 2 -
    dist (pt3 (440 / 100) (202 / 100) 0)
      (pt3 (-97 / 100) (16 / 100) (146 / 100)) ^ 2) / (2 * L)
  set yv := Real.sqrt (max 0 (dist (pt3 (440 / 100) (202 / 100) 0) (pt3 0 0 0) ^ 2 - xv ^ 2))
  have hxu_neg : xu < 0 := by
    dsimp only [xu]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hxv_neg : xv < 0 := by
    dsimp only [xv]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hyu_nn : 0 ≤ yu := Real.sqrt_nonneg _
  have hyv_nn : 0 ≤ yv := Real.sqrt_nonneg _
  have hcross' : 0 < xu * yv + xv * yu := hcross
  nlinarith

private lemma noTwoVertexQG_not_edge_23 :
    ¬ IsEdgeTwoVertexQuasigeodesic noTwoVertexQGTetrahedron 2 3 := by
  intro ⟨_, h⟩
  have h23 := h 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  dsimp only [noTwoVertexQGTetrahedron, noTwoVertexQGPoints] at h23
  set L := dist (pt3 0 0 0) (pt3 1 0 0)
  have hL : L = 1 := by
    have hL2 : L ^ 2 = 1 := by dsimp only [L]; rw [dist_sq_pt3]; norm_num
    have hL_nn : 0 ≤ L := dist_nonneg
    nlinarith
  have h20 : dist (pt3 (440 / 100) (202 / 100) 0) (pt3 0 0 0) ^ 2 = 234404 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  have h21 : dist (pt3 (440 / 100) (202 / 100) 0) (pt3 1 0 0) ^ 2 = 156404 / 10000 := by
    rw [dist_sq_pt3]; norm_num
  have h30 : dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 0 0 0) ^ 2 =
      30981 / 10000 := by rw [dist_sq_pt3]; norm_num
  have h31 : dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 1 0 0) ^ 2 =
      60381 / 10000 := by rw [dist_sq_pt3]; norm_num
  obtain ⟨_, hupper, _, _, _, _⟩ := h23
  set xu := (dist (pt3 (440 / 100) (202 / 100) 0) (pt3 0 0 0) ^ 2 + L ^ 2 -
    dist (pt3 (440 / 100) (202 / 100) 0) (pt3 1 0 0) ^ 2) / (2 * L)
  set yu := Real.sqrt (max 0 (dist (pt3 (440 / 100) (202 / 100) 0) (pt3 0 0 0) ^ 2 - xu ^ 2))
  set xv := (dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 0 0 0) ^ 2 + L ^ 2 -
    dist (pt3 (-97 / 100) (16 / 100) (146 / 100)) (pt3 1 0 0) ^ 2) / (2 * L)
  set yv := Real.sqrt (max 0 (dist (pt3 (-97 / 100) (16 / 100) (146 / 100))
    (pt3 0 0 0) ^ 2 - xv ^ 2))
  have hxu : xu = 440 / 100 := by dsimp only [xu]; rw [h20, h21, hL]; norm_num
  have hxv : xv = -97 / 100 := by dsimp only [xv]; rw [h30, h31, hL]; norm_num
  have hyu : yu = 202 / 100 := by
    dsimp only [yu]
    rw [h20, hxu]
    have : max 0 (234404 / 10000 - (440 / 100 : ℝ) ^ 2) = (202 / 100 : ℝ) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hyv_gt : (146 / 100 : ℝ) < yv := by
    dsimp only [yv]
    rw [h30, hxv]
    have hgt : (146 / 100 : ℝ) ^ 2 < max 0 (30981 / 10000 - (-97 / 100 : ℝ) ^ 2) := by
      have : max 0 (30981 / 10000 - (-97 / 100 : ℝ) ^ 2) = 21572 / 10000 := by norm_num
      rw [this]; norm_num
    exact (Real.lt_sqrt (by norm_num)).mpr hgt
  have hupper' : xu * yv + xv * yu < L * (yu + yv) := hupper
  rw [hL, hxu, hxv, hyu] at hupper'
  linarith

private lemma angle_pt2_neg_y (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    ∠ (pt2 x₀ (-y₀)) (pt2 x₁ (-y₁)) (pt2 x₂ (-y₂)) =
      ∠ (pt2 x₀ y₀) (pt2 x₁ y₁) (pt2 x₂ y₂) := by
  apply Real.strictAntiOn_cos.injOn
  · exact ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
  · exact ⟨angle_nonneg _ _ _, angle_le_pi _ _ _⟩
  · simp only [EuclideanGeometry.angle, InnerProductGeometry.cos_angle, pt2_sub]
    have hinner : inner ℝ (pt2 (x₀ - x₁) (-y₀ - -y₁)) (pt2 (x₂ - x₁) (-y₂ - -y₁)) =
        inner ℝ (pt2 (x₀ - x₁) (y₀ - y₁)) (pt2 (x₂ - x₁) (y₂ - y₁)) := by
      rw [inner_pt2, inner_pt2]; ring
    have hn1 : ‖pt2 (x₀ - x₁) (-y₀ - -y₁)‖ = ‖pt2 (x₀ - x₁) (y₀ - y₁)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_pt2, inner_pt2]; ring
    have hn2 : ‖pt2 (x₂ - x₁) (-y₂ - -y₁)‖ = ‖pt2 (x₂ - x₁) (y₂ - y₁)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq, inner_pt2, inner_pt2]; ring
    rw [hinner, hn1, hn2]

private lemma isEdgeTwoVertexQuasigeodesic_symm {V : Type*} {P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    {T : Affine.Simplex ℝ P 3} {u v : Fin 4} (h : IsEdgeTwoVertexQuasigeodesic T u v) :
    IsEdgeTwoVertexQuasigeodesic T v u := by
  refine ⟨h.1.symm, fun w x huw hux hvw hvx hwx ↦ ?_⟩
  obtain ⟨_, _, h2, h3, h4, h5⟩ := h.2 w x hvw hvx huw hux hwx
  dsimp only at h2 h3 h4 h5 ⊢
  set L := dist (T.points w) (T.points x)
  set xu := (dist (T.points u) (T.points w) ^ 2 + L ^ 2 -
    dist (T.points u) (T.points x) ^ 2) / (2 * L)
  set yu := Real.sqrt (max 0 (dist (T.points u) (T.points w) ^ 2 - xu ^ 2))
  set xv := (dist (T.points v) (T.points w) ^ 2 + L ^ 2 -
    dist (T.points v) (T.points x) ^ 2) / (2 * L)
  set yv := Real.sqrt (max 0 (dist (T.points v) (T.points w) ^ 2 - xv ^ 2))
  have ha1 : ∠ (pt2 0 0) (pt2 xv yv) (pt2 xu (-yu)) =
      ∠ (pt2 0 0) (pt2 xv (-yv)) (pt2 xu yu) := by
    have h := angle_pt2_neg_y 0 0 xv (-yv) xu yu
    simpa only [neg_zero, neg_neg] using h
  have ha2 : ∠ (pt2 L 0) (pt2 xv yv) (pt2 xu (-yu)) =
      ∠ (pt2 L 0) (pt2 xv (-yv)) (pt2 xu yu) := by
    have h := angle_pt2_neg_y L 0 xv (-yv) xu yu
    simpa only [neg_zero, neg_neg] using h
  have ha3 : ∠ (pt2 0 0) (pt2 xu (-yu)) (pt2 xv yv) =
      ∠ (pt2 0 0) (pt2 xu yu) (pt2 xv (-yv)) := by
    have h := angle_pt2_neg_y 0 0 xu yu xv (-yv)
    simpa only [neg_zero, neg_neg] using h
  have ha4 : ∠ (pt2 L 0) (pt2 xu (-yu)) (pt2 xv yv) =
      ∠ (pt2 L 0) (pt2 xu yu) (pt2 xv (-yv)) := by
    have h := angle_pt2_neg_y L 0 xu yu xv (-yv)
    simpa only [neg_zero, neg_neg] using h
  change _ ∧ _ ∧
    ∠ (T.points u) (T.points v) (T.points w) + ∠ (pt2 0 0) (pt2 xv yv) (pt2 xu (-yu)) ≤ Real.pi ∧
    ∠ (T.points u) (T.points v) (T.points x) + ∠ (pt2 L 0) (pt2 xv yv) (pt2 xu (-yu)) ≤ Real.pi ∧
    ∠ (T.points v) (T.points u) (T.points w) + ∠ (pt2 0 0) (pt2 xu (-yu)) (pt2 xv yv) ≤ Real.pi ∧
    ∠ (T.points v) (T.points u) (T.points x) + ∠ (pt2 L 0) (pt2 xu (-yu)) (pt2 xv yv) ≤ Real.pi
  rw [ha1, ha2, ha3, ha4]
  refine ⟨by linarith, by linarith, h4, h5, h2, h3⟩

/-- None of the six edges of `noTwoVertexQGTetrahedron` is part of a 2-vertex quasigeodesic. -/
theorem noTwoVertexQGTetrahedron_not_isEdgeTwoVertexQuasigeodesic (u v : Fin 4) (huv : u ≠ v) :
    ¬ IsEdgeTwoVertexQuasigeodesic noTwoVertexQGTetrahedron u v := by
  fin_cases u <;> fin_cases v
  all_goals first
    | exact absurd rfl huv
    | exact noTwoVertexQG_not_edge_01
    | exact noTwoVertexQG_not_edge_02
    | exact noTwoVertexQG_not_edge_03
    | exact fun h ↦ noTwoVertexQG_not_edge_01 (isEdgeTwoVertexQuasigeodesic_symm h)
    | exact noTwoVertexQG_not_edge_12
    | exact noTwoVertexQG_not_edge_13
    | exact fun h ↦ noTwoVertexQG_not_edge_02 (isEdgeTwoVertexQuasigeodesic_symm h)
    | exact fun h ↦ noTwoVertexQG_not_edge_12 (isEdgeTwoVertexQuasigeodesic_symm h)
    | exact noTwoVertexQG_not_edge_23
    | exact fun h ↦ noTwoVertexQG_not_edge_03 (isEdgeTwoVertexQuasigeodesic_symm h)
    | exact fun h ↦ noTwoVertexQG_not_edge_13 (isEdgeTwoVertexQuasigeodesic_symm h)
    | exact fun h ↦ noTwoVertexQG_not_edge_23 (isEdgeTwoVertexQuasigeodesic_symm h)

end Papers.arxiv_2109_07444

end
