module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iva Dokuzova, "Curvature properties of
   Riemannian manifolds with skew-circulant structures", arXiv:2108.04569,
   https://arxiv.org/abs/2108.04569. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2108_04569.SkewCirculantAlgebra

/-!
# `S`-Bases and Angle Identities for Skew-Circulant Structures

This module formalizes `S`-bases `(S³ x, S² x, S x, x)` and the angle and inner-product
identities from Section 3 (``, `\eqref{ugli}`, `\eqref{inequalities}`) and Section 4
(``) of Iva Dokuzova, *Curvature properties of Riemannian manifolds with
skew-circulant structures* (`arXiv:2108.04569v1`).

## Main declarations

* `Papers.arxiv_2108_04569.InducesSBasis`, `InducesSBasis.sBasis`, and
  `InducesSBasis.isSkewCirculantFrame_sBasis`: linear independence of `(S³ x, S² x, S x, x)` and
  its canonical basis in dimension `4`.
* `Papers.arxiv_2108_04569.angle_apply_apply_sq`, `angle_apply_sq_apply_cube`,
  `angle_self_apply_cube`, `angle_self_apply_sq`, and `angle_apply_apply_cube`: the six pairwise
  angle identities `\eqref{ugli}` (`\varphi`, `\pi - \varphi`, `\pi / 2`).
* `Papers.arxiv_2108_04569.inducesSBasis_iff_angle`: the angle characterization
  `InducesSBasis S x ↔ x ≠ 0 ∧ π / 4 < angle x (S x) < 3 * π / 4` (`\eqref{inequalities}`).
* `Papers.arxiv_2108_04569.exists_orthonormal_sBasis` and `orthonormalSBasis`: existence and
  bundling of an orthonormal `S`-basis in every `4`-dimensional space with an isometric right
  skew-circulant frame.
* `Papers.arxiv_2108_04569.angle_sq_add_apply_eq_pi_div_three` and
  `angle_sq_sub_apply_eq_two_pi_div_three`: canonical `S`-basis generators `v = S² x + S x` and
  `w = S² x - S x` with angles `π / 3` and `2 * π / 3`.

## Source correspondence

* Section `sec:2` (`\eqref{ugli}`, `\eqref{inequalities}`, and the definition of an `S`-basis)
  and Section `sec:3` (`\angle(v, Sv) = \frac{\pi}{3}`, `\angle(w, Sw) = \frac{2\pi}{3}`).

## Formalization Notes

None.
-/

public section

open InnerProductGeometry Matrix
open scoped InnerProductSpace Matrix RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2108_04569

section SBasis

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- A vector `x : W` induces an `S`-basis when `(S³ x, S² x, S x, x)` is linearly independent over
`ℝ`. -/
def InducesSBasis (S : W →L[ℝ] W) (x : W) : Prop :=
  LinearIndependent ℝ ![S (S (S x)), S (S x), S x, x]

/-- Unfolded definition of `InducesSBasis`. -/
theorem inducesSBasis_def (S : W →L[ℝ] W) (x : W) :
    InducesSBasis S x = LinearIndependent ℝ ![S (S (S x)), S (S x), S x, x] := by rfl

@[simp, grind =]
theorem inducesSBasis_iff (S : W →L[ℝ] W) (x : W) :
    InducesSBasis S x ↔ LinearIndependent ℝ ![S (S (S x)), S (S x), S x, x] := by rfl

/-- Any vector inducing an `S`-basis is nonzero. -/
theorem InducesSBasis.ne_zero {S : W →L[ℝ] W} {x : W} (hx : InducesSBasis S x) : x ≠ 0 := by
  have hli : LinearIndependent ℝ ![S (S (S x)), S (S x), S x, x] := hx
  simpa using hli.ne_zero (3 : Fin 4)

/-- In a `4`-dimensional space, a vector `x` satisfying `InducesSBasis S x` determines the basis
`(S³ x, S² x, S x, x)` of `W`. -/
def InducesSBasis.sBasis {S : W →L[ℝ] W} {x : W} (hx : InducesSBasis S x)
    (hdim : Module.finrank ℝ W = 4) : Module.Basis (Fin 4) ℝ W :=
  basisOfLinearIndependentOfCardEqFinrank ((inducesSBasis_iff S x).mp hx) (by simp [hdim])

@[simp]
theorem InducesSBasis.coe_sBasis {S : W →L[ℝ] W} {x : W} (hx : InducesSBasis S x)
    (hdim : Module.finrank ℝ W = 4) :
    ⇑(hx.sBasis hdim) = ![S (S (S x)), S (S x), S x, x] := by simp [InducesSBasis.sBasis]

/-- An `S`-basis `(S³ x, S² x, S x, x)` is a right skew-circulant frame when `S⁴ x = -x`. -/
theorem InducesSBasis.isSkewCirculantFrame_sBasis {S : W →L[ℝ] W} {x : W}
    (hx : InducesSBasis S x) (hdim : Module.finrank ℝ W = 4) (hS4 : S (S (S (S x))) = -x) :
    IsSkewCirculantFrame S (hx.sBasis hdim) := by
  simp only [isSkewCirculantFrame_iff, coe_sBasis, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, hS4, and_self]

/-- Orthogonality `⟪x, S (S x)⟫_ℝ = 0` when `S⁴ = -id` and `S` is isometric. -/
theorem inner_apply_sq_self {S : W →L[ℝ] W} (hS4 : ∀ u : W, S (S (S (S u))) = -u)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) : ⟪x, S (S x)⟫_ℝ = 0 := by
  have h : ⟪x, S (S x)⟫_ℝ = -⟪x, S (S x)⟫_ℝ := by
    calc
      ⟪x, S (S x)⟫_ℝ = ⟪S (S x), S (S (S (S x)))⟫_ℝ := by rw [hiso, hiso]
      _ = -⟪x, S (S x)⟫_ℝ := by rw [hS4 x, inner_neg_right, real_inner_comm]
  linarith

private lemma inner_apply_apply_cube {S : W →L[ℝ] W} (hS4 : ∀ u : W, S (S (S (S u))) = -u)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) : ⟪S x, S (S (S x))⟫_ℝ = 0 := by
  rw [hiso]; exact inner_apply_sq_self hS4 hiso x

/-- Anti-symmetry `⟪x, S (S (S x))⟫_ℝ = -⟪x, S x⟫_ℝ` when `S⁴ = -id` and `S` is isometric. -/
theorem inner_apply_cube_eq_neg {S : W →L[ℝ] W} (hS4 : ∀ u : W, S (S (S (S u))) = -u)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) :
    ⟪x, S (S (S x))⟫_ℝ = -⟪x, S x⟫_ℝ := by
  calc
    ⟪x, S (S (S x))⟫_ℝ = ⟪S x, S (S (S (S x)))⟫_ℝ := (hiso x _).symm
    _ = -⟪x, S x⟫_ℝ := by rw [hS4 x, inner_neg_right, real_inner_comm]

private theorem norm_apply_eq_of_inner_eq {S : W →L[ℝ] W}
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) : ‖S x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, hiso]

/-- Cosine formula `⟪x, S x⟫_ℝ = ⟪x, x⟫_ℝ * cos (angle x (S x))` for isometric `S`. -/
theorem inner_apply_self_eq_mul_cos_angle {S : W →L[ℝ] W}
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) :
    ⟪x, S x⟫_ℝ = ⟪x, x⟫_ℝ * Real.cos (angle x (S x)) := by
  rw [← cos_angle_mul_norm_mul_norm x (S x), norm_apply_eq_of_inner_eq hiso x,
    ← real_inner_self_eq_norm_mul_norm, mul_comm]

/-- Associated-metric diagonal formula `assocMetric S x x = 2 * ⟪x, x⟫_ℝ * cos (angle x (S x))`
for isometric `S`. -/
theorem assocMetric_self_eq_two_mul_cos_angle {S : W →L[ℝ] W}
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) :
    assocMetric S x x = 2 * ⟪x, x⟫_ℝ * Real.cos (angle x (S x)) := by
  rw [assocMetric_self, inner_apply_self_eq_mul_cos_angle hiso]; ring

private theorem angle_apply_apply_eq {S : W →L[ℝ] W}
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x y : W) : angle (S x) (S y) = angle x y :=
  LinearIsometry.angle_map
    { toLinearMap := S.toLinearMap, norm_map' := norm_apply_eq_of_inner_eq hiso } x y

/-- Equality `angle (S x) (S (S x)) = angle x (S x)` for isometric `S`. -/
theorem angle_apply_apply_sq {S : W →L[ℝ] W} (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    (x : W) : angle (S x) (S (S x)) = angle x (S x) := angle_apply_apply_eq hiso x (S x)

/-- Equality `angle (S (S x)) (S (S (S x))) = angle x (S x)` for isometric `S`. -/
theorem angle_apply_sq_apply_cube {S : W →L[ℝ] W} (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    (x : W) : angle (S (S x)) (S (S (S x))) = angle x (S x) := by
  rw [angle_apply_apply_eq hiso, angle_apply_apply_eq hiso]

/-- Supplementary angle relation `angle x (S (S (S x))) = π - angle x (S x)` when `S⁴ = -id` and
`S` is isometric. -/
theorem angle_self_apply_cube {S : W →L[ℝ] W} (hS4 : ∀ u : W, S (S (S (S u))) = -u)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) :
    angle x (S (S (S x))) = Real.pi - angle x (S x) := by
  rw [← angle_apply_apply_eq hiso x (S (S (S x))), hS4 x, angle_neg_right, angle_comm]

/-- Right-angle relation `angle x (S (S x)) = π / 2` when `S⁴ = -id` and `S` is isometric. -/
theorem angle_self_apply_sq {S : W →L[ℝ] W} (hS4 : ∀ u : W, S (S (S (S u))) = -u)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) :
    angle x (S (S x)) = Real.pi / 2 :=
  (inner_eq_zero_iff_angle_eq_pi_div_two x (S (S x))).mp (inner_apply_sq_self hS4 hiso x)

/-- Right-angle relation `angle (S x) (S (S (S x))) = π / 2` when `S⁴ = -id` and `S` is
isometric. -/
theorem angle_apply_apply_cube {S : W →L[ℝ] W} (hS4 : ∀ u : W, S (S (S (S u))) = -u)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) :
    angle (S x) (S (S (S x))) = Real.pi / 2 :=
  (inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp (inner_apply_apply_cube hS4 hiso x)

/-- The Gram matrix of `(S³ x, S² x, S x, x)` is `skewCirculantGram ⟪x, x⟫_ℝ ⟪x, S x⟫_ℝ` when
`S⁴ = -id` and `S` is isometric. -/
theorem gram_sBasis_family {S : W →L[ℝ] W} (hS4 : ∀ u : W, S (S (S (S u))) = -u)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) (x : W) :
    Matrix.gram ℝ ![S (S (S x)), S (S x), S x, x] =
      skewCirculantGram ⟪x, x⟫_ℝ ⟪x, S x⟫_ℝ := by
  have h1 : ⟪S x, S x⟫_ℝ = ⟪x, x⟫_ℝ := hiso x x
  have h2 : ⟪S (S x), S (S x)⟫_ℝ = ⟪x, x⟫_ℝ := by rw [hiso, h1]
  have h3 : ⟪S (S (S x)), S (S (S x))⟫_ℝ = ⟪x, x⟫_ℝ := by rw [hiso, h2]
  have h01 : ⟪S (S (S x)), S (S x)⟫_ℝ = ⟪x, S x⟫_ℝ := by rw [hiso, hiso, real_inner_comm]
  have h10 : ⟪S (S x), S (S (S x))⟫_ℝ = ⟪x, S x⟫_ℝ := by rw [real_inner_comm, h01]
  have h12 : ⟪S (S x), S x⟫_ℝ = ⟪x, S x⟫_ℝ := by rw [hiso, real_inner_comm]
  have h21 : ⟪S x, S (S x)⟫_ℝ = ⟪x, S x⟫_ℝ := by rw [real_inner_comm, h12]
  have h23 : ⟪S x, x⟫_ℝ = ⟪x, S x⟫_ℝ := real_inner_comm _ _
  have h02 : ⟪S (S (S x)), S x⟫_ℝ = 0 := by rw [real_inner_comm, inner_apply_apply_cube hS4 hiso]
  have h20 : ⟪S x, S (S (S x))⟫_ℝ = 0 := inner_apply_apply_cube hS4 hiso x
  have h13 : ⟪S (S x), x⟫_ℝ = 0 := by rw [real_inner_comm, inner_apply_sq_self hS4 hiso]
  have h31 : ⟪x, S (S x)⟫_ℝ = 0 := inner_apply_sq_self hS4 hiso x
  have h03 : ⟪S (S (S x)), x⟫_ℝ = -⟪x, S x⟫_ℝ := by
    rw [real_inner_comm, inner_apply_cube_eq_neg hS4 hiso]
  have h30 : ⟪x, S (S (S x))⟫_ℝ = -⟪x, S x⟫_ℝ := inner_apply_cube_eq_neg hS4 hiso x
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.gram_apply, skewCirculantGram_apply, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    assumption

/-- Inner-product inequality characterization of `InducesSBasis S x` when `S⁴ = -id` and `S` is
isometric. -/
theorem inducesSBasis_iff_sqrt_two_mul_abs_inner_lt {S : W →L[ℝ] W}
    (hS4 : ∀ u : W, S (S (S (S u))) = -u) (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    (x : W) : InducesSBasis S x ↔ Real.sqrt 2 * |⟪x, S x⟫_ℝ| < ⟪x, x⟫_ℝ := by
  rw [inducesSBasis_iff, ← Matrix.posDef_gram_iff_linearIndependent (𝕜 := ℝ),
    gram_sBasis_family hS4 hiso, posDef_skewCirculantGram_iff]

/-- Angle characterization `InducesSBasis S x ↔ x ≠ 0 ∧ π / 4 < angle x (S x) < 3 * π / 4`
when `S⁴ = -id` and `S` is isometric. -/
theorem inducesSBasis_iff_angle {S : W →L[ℝ] W}
    (hS4 : ∀ u : W, S (S (S (S u))) = -u) (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    (x : W) :
    InducesSBasis S x ↔
      x ≠ 0 ∧ Real.pi / 4 < angle x (S x) ∧ angle x (S x) < 3 * Real.pi / 4 := by
  rw [inducesSBasis_iff_sqrt_two_mul_abs_inner_lt hS4 hiso]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem_φ : angle x (S x) ∈ Set.Icc 0 Real.pi := ⟨angle_nonneg _ _, angle_le_pi _ _⟩
  have hmem_p4 : Real.pi / 4 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hmem_3p4 : 3 * Real.pi / 4 ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith⟩
  have hcos_3p4 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  constructor
  · intro hlt
    have hxx_pos : 0 < ⟪x, x⟫_ℝ := lt_of_le_of_lt (by positivity) hlt
    rw [inner_apply_self_eq_mul_cos_angle hiso, abs_mul, abs_of_pos hxx_pos,
      mul_left_comm, mul_lt_iff_lt_one_right hxx_pos] at hlt
    have hmul2 := mul_lt_mul_of_pos_left hlt hspos
    rw [← mul_assoc, hs2, mul_one] at hmul2
    obtain ⟨hc1, hc2⟩ := abs_lt.mp (by linarith : |Real.cos (angle x (S x))| < Real.sqrt 2 / 2)
    exact ⟨real_inner_self_pos.mp hxx_pos,
      (Real.strictAntiOn_cos.lt_iff_gt hmem_φ hmem_p4).mp (by rwa [Real.cos_pi_div_four]),
      (Real.strictAntiOn_cos.lt_iff_gt hmem_3p4 hmem_φ).mp (by rwa [hcos_3p4])⟩
  · rintro ⟨hx_ne, hgt, hlt'⟩
    have hxx_pos : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.mpr hx_ne
    have hc2 : Real.cos (angle x (S x)) < Real.sqrt 2 / 2 := by
      rw [← Real.cos_pi_div_four]; exact Real.strictAntiOn_cos hmem_p4 hmem_φ hgt
    have hc1 : -(Real.sqrt 2 / 2) < Real.cos (angle x (S x)) := by
      rw [← hcos_3p4]; exact Real.strictAntiOn_cos hmem_φ hmem_3p4 hlt'
    have habs : |Real.cos (angle x (S x))| < Real.sqrt 2 / 2 := abs_lt.mpr ⟨hc1, hc2⟩
    have hmul2 := mul_lt_mul_of_pos_left habs hspos
    have hmul : Real.sqrt 2 * |Real.cos (angle x (S x))| < 1 := by linarith [hs2]
    rw [inner_apply_self_eq_mul_cos_angle hiso, abs_mul, abs_of_pos hxx_pos, mul_left_comm]
    exact (mul_lt_iff_lt_one_right hxx_pos).mpr hmul

/-- If `x` induces an `S`-basis, then `cos (angle x (S x)) ^ 2 < 1 / 2`. -/
theorem InducesSBasis.cos_angle_sq_lt_half {S : W →L[ℝ] W}
    (hS4 : ∀ u : W, S (S (S (S u))) = -u) (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    {x : W} (hx : InducesSBasis S x) : Real.cos (angle x (S x)) ^ 2 < 1 / 2 := by
  have hlt := (inducesSBasis_iff_sqrt_two_mul_abs_inner_lt hS4 hiso x).mp hx
  have hxx_pos : 0 < ⟪x, x⟫_ℝ := real_inner_self_pos.mpr hx.ne_zero
  rw [inner_apply_self_eq_mul_cos_angle hiso, abs_mul, abs_of_pos hxx_pos,
    mul_left_comm, mul_lt_iff_lt_one_right hxx_pos] at hlt
  have hnn : 0 ≤ Real.sqrt 2 * |Real.cos (angle x (S x))| := by positivity
  have hsq : (Real.sqrt 2 * |Real.cos (angle x (S x))|) ^ 2 < 1 ^ 2 :=
    sq_lt_sq.mpr (by simpa [abs_of_nonneg hnn] using hlt)
  rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs] at hsq; linarith

/-- If `x` induces an `S`-basis, then `0 < 1 - cos (angle x (S x)) ^ 2`. -/
theorem InducesSBasis.one_sub_cos_angle_sq_pos {S : W →L[ℝ] W}
    (hS4 : ∀ u : W, S (S (S (S u))) = -u) (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    {x : W} (hx : InducesSBasis S x) : 0 < 1 - Real.cos (angle x (S x)) ^ 2 := by
  linarith [hx.cos_angle_sq_lt_half hS4 hiso]

/-- `InducesSBasis` is preserved by applying `S` when `S⁴ = -id` and `S` is isometric. -/
theorem InducesSBasis.apply {S : W →L[ℝ] W}
    (hS4 : ∀ u : W, S (S (S (S u))) = -u) (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    {x : W} (hx : InducesSBasis S x) : InducesSBasis S (S x) := by
  rw [inducesSBasis_iff_sqrt_two_mul_abs_inner_lt hS4 hiso] at hx ⊢; rwa [hiso, hiso]

/-- Orthonormality characterization of `(S³ x, S² x, S x, x)` when `S⁴ = -id` and `S` is
isometric: it is orthonormal if and only if `⟪x, x⟫_ℝ = 1` and `⟪x, S x⟫_ℝ = 0`. -/
theorem orthonormal_sBasis_iff {S : W →L[ℝ] W}
    (hS4 : ∀ u : W, S (S (S (S u))) = -u) (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ)
    (x : W) :
    Orthonormal ℝ ![S (S (S x)), S (S x), S x, x] ↔ ⟪x, x⟫_ℝ = 1 ∧ ⟪x, S x⟫_ℝ = 0 := by
  rw [orthonormal_iff_ite]
  constructor
  · intro horth
    have h33 := horth 3 3; dsimp at h33
    have h32 := horth 3 2; dsimp at h32
    exact ⟨h33, h32⟩
  · rintro ⟨hxx, hxS⟩ i j
    have hgram := congrFun (congrFun (gram_sBasis_family hS4 hiso x) i) j
    rw [Matrix.gram_apply] at hgram; rw [hgram]
    have hnx : -⟪x, S x⟫_ℝ = 0 := by rw [hxS, neg_zero]
    fin_cases i <;> fin_cases j <;>
      simp only [skewCirculantGram_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      first | rfl | exact hxx | exact hxS | exact hnx

/-- Every inner product space admitting an isometric right skew-circulant frame admits a vector
`x` inducing an orthonormal `S`-basis `(S³ x, S² x, S x, x)`. -/
theorem exists_orthonormal_sBasis {S : W →L[ℝ] W}
    (hb : ∃ b : Module.Basis (Fin 4) ℝ W, IsSkewCirculantFrame S b)
    (hiso : ∀ u v : W, ⟪S u, S v⟫_ℝ = ⟪u, v⟫_ℝ) :
    ∃ x : W, InducesSBasis S x ∧ Orthonormal ℝ ![S (S (S x)), S (S x), S x, x] := by
  rcases hb with ⟨b, hframe⟩
  have hS4 : ∀ u : W, S (S (S (S u))) = -u := hframe.apply_four
  let A : ℝ := ⟪b 0, b 0⟫_ℝ; let B : ℝ := ⟪b 0, b 1⟫_ℝ
  have hdisc : 0 < A ^ 2 - 2 * B ^ 2 := hframe.sub_two_mul_sq_inner_pos hiso
  have hApos : 0 < A := lt_of_le_of_lt (by positivity) (hframe.sqrt_two_mul_abs_inner_lt hiso)
  let s : ℝ := Real.sqrt (A ^ 2 - 2 * B ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
  have hs_sq : s ^ 2 = A ^ 2 - 2 * B ^ 2 := Real.sq_sqrt hdisc.le
  let α : ℝ := 2 * B; let β : ℝ := -(A + s)
  have hβ_ne : β ≠ 0 := by linarith
  let z : W := α • b 0 + β • b 1 - β • b 3
  have hz_ne : z ≠ 0 := fun hz0 ↦ by
    have hrepr : b.repr z 1 = 0 := by simp [hz0]
    simp [z, hβ_ne] at hrepr
  have hgram := hframe.gram_eq hiso
  have entry (p q : Fin 4) : ⟪b p, b q⟫_ℝ = skewCirculantGram A B p q := by
    simpa [Matrix.gram_apply, A, B] using congrFun (congrFun hgram p) q
  obtain ⟨h0, h1, h2, h3⟩ := (isSkewCirculantFrame_iff S b).mp hframe
  have hzSz : ⟪z, S z⟫_ℝ = 0 := by
    have hSz : S z = β • b 0 - β • b 2 - α • b 3 := by
      simp only [z, map_sub, map_add, map_smul, h0, h1, h3]; module
    rw [hSz]
    simp only [z, inner_sub_left, inner_add_left, inner_sub_right, real_inner_smul_left,
      inner_smul_right, entry 0 0, entry 0 2, entry 0 3, entry 1 0, entry 1 2, entry 1 3,
      entry 3 0, entry 3 2, entry 3 3, skewCirculantGram_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    dsimp only [α, β]; linear_combination 2 * B * hs_sq
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  let x : W := ‖z‖⁻¹ • z
  have hxx : ⟪x, x⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne', one_pow]
  have hxS : ⟪x, S x⟫_ℝ = 0 := by
    simp only [x, map_smul, real_inner_smul_left, inner_smul_right, hzSz, mul_zero]
  have horth : Orthonormal ℝ ![S (S (S x)), S (S x), S x, x] :=
    (orthonormal_sBasis_iff hS4 hiso x).mpr ⟨hxx, hxS⟩
  exact ⟨x, horth.linearIndependent, horth⟩

/-- Bundled `OrthonormalBasis (Fin 4) ℝ W` built from a vector inducing an orthonormal `S`-basis in
real dimension `4`. -/
def orthonormalSBasis {S : W →L[ℝ] W} {x : W}
    (horth : Orthonormal ℝ ![S (S (S x)), S (S x), S x, x])
    (hdim : Module.finrank ℝ W = 4) : OrthonormalBasis (Fin 4) ℝ W :=
  (InducesSBasis.sBasis ((inducesSBasis_iff S x).mpr horth.linearIndependent)
    hdim).toOrthonormalBasis (by rwa [InducesSBasis.coe_sBasis])

@[simp]
theorem coe_orthonormalSBasis {S : W →L[ℝ] W} {x : W}
    (horth : Orthonormal ℝ ![S (S (S x)), S (S x), S x, x])
    (hdim : Module.finrank ℝ W = 4) :
    ⇑(orthonormalSBasis horth hdim) = ![S (S (S x)), S (S x), S x, x] := by
  rw [orthonormalSBasis, Module.Basis.coe_toOrthonormalBasis, InducesSBasis.coe_sBasis]

private theorem inducesSBasis_sq_add_smul_apply {S : W →L[ℝ] W} {x : W} {s : ℝ}
    (hs : s ^ 2 = 1) (hS4 : S (S (S (S x))) = -x)
    (horth : Orthonormal ℝ ![S (S (S x)), S (S x), S x, x]) :
    InducesSBasis S (S (S x) + s • S x) := by
  rw [inducesSBasis_iff, Fintype.linearIndependent_iff]
  intro c hc
  have hli := Fintype.linearIndependent_iff.mp horth.linearIndependent
  rw [Fin.sum_univ_four] at hc
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    map_add, map_smul, hS4, map_neg] at hc
  let d : Fin 4 → ℝ := ![s * c 1 + c 2, s * c 2 + c 3, -c 0 + s * c 3, -s * c 0 - c 1]
  have hd : ∑ i : Fin 4, d i • (![S (S (S x)), S (S x), S x, x] i) = 0 := by
    rw [Fin.sum_univ_four]
    simp only [d, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hc]; module
  have hd0 : s * c 1 + c 2 = 0 := by simpa [d] using hli d hd 0
  have hd1 : s * c 2 + c 3 = 0 := by simpa [d] using hli d hd 1
  have hd2 : -c 0 + s * c 3 = 0 := by simpa [d] using hli d hd 2
  have hd3 : -s * c 0 - c 1 = 0 := by simpa [d] using hli d hd 3
  have hc2_eq : c 2 = c 0 := by linear_combination hd0 + s * hd3 + c 0 * hs
  have hc3_eq : c 3 = -s * c 0 := by linear_combination hd1 - s * hc2_eq
  have hc0 : c 0 = 0 := by
    have key : -2 * c 0 = 0 := by linear_combination hd2 - s * hc3_eq + c 0 * hs
    linarith
  have hc1 : c 1 = 0 := by linear_combination -hd3 - s * hc0
  have hc2 : c 2 = 0 := by rw [hc2_eq, hc0]
  have hc3 : c 3 = 0 := by rw [hc3_eq, hc0, mul_zero]
  intro i; fin_cases i <;> assumption

private theorem cos_angle_sq_add_smul_apply {S : W →L[ℝ] W} {x : W} {s : ℝ}
    (hs : s ^ 2 = 1) (horth : Orthonormal ℝ ![S (S (S x)), S (S x), S x, x]) :
    Real.cos (angle (S (S x) + s • S x) (S (S (S x) + s • S x))) = s / 2 := by
  have hpair := orthonormal_iff_ite.mp horth
  have e00 : ⟪S (S (S x)), S (S (S x))⟫_ℝ = 1 := by have h := hpair 0 0; dsimp at h; exact h
  have e11 : ⟪S (S x), S (S x)⟫_ℝ = 1 := by have h := hpair 1 1; dsimp at h; exact h
  have e22 : ⟪S x, S x⟫_ℝ = 1 := by have h := hpair 2 2; dsimp at h; exact h
  have e01 : ⟪S (S (S x)), S (S x)⟫_ℝ = 0 := by have h := hpair 0 1; dsimp at h; exact h
  have e10 : ⟪S (S x), S (S (S x))⟫_ℝ = 0 := by have h := hpair 1 0; dsimp at h; exact h
  have e12 : ⟪S (S x), S x⟫_ℝ = 0 := by have h := hpair 1 2; dsimp at h; exact h
  have e21 : ⟪S x, S (S x)⟫_ℝ = 0 := by have h := hpair 2 1; dsimp at h; exact h
  have e20 : ⟪S x, S (S (S x))⟫_ℝ = 0 := by have h := hpair 2 0; dsimp at h; exact h
  let u := S (S x) + s • S x
  have hu_norm : ‖u‖ = Real.sqrt 2 := by
    rw [norm_eq_sqrt_real_inner]; congr 1
    simp only [u, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      e11, e22, e12, e21]; linear_combination hs
  have hSu_norm : ‖S u‖ = Real.sqrt 2 := by
    rw [norm_eq_sqrt_real_inner]; congr 1
    simp only [u, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      inner_smul_right, e00, e11, e01, e10]; linear_combination hs
  have huSu : ⟪u, S u⟫_ℝ = s := by
    simp only [u, map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      inner_smul_right, e10, e11, e20, e21]; ring
  rw [cos_angle, huSu, hu_norm, hSu_norm, Real.mul_self_sqrt (by norm_num)]

/-- Given an orthonormal `S`-basis generated by `x` with `S⁴ x = -x`, the sum `v = S² x + S x`
also induces an `S`-basis. -/
theorem inducesSBasis_sq_add_apply {S : W →L[ℝ] W} {x : W} (hS4 : S (S (S (S x))) = -x)
    (horth : Orthonormal ℝ ![S (S (S x)), S (S x), S x, x]) :
    InducesSBasis S (S (S x) + S x) := by
  simpa using inducesSBasis_sq_add_smul_apply (s := 1) (by norm_num) hS4 horth

/-- Given an orthonormal `S`-basis generated by `x`, the vector `v = S² x + S x` makes angle
`π / 3` with `S v`. -/
theorem angle_sq_add_apply_eq_pi_div_three {S : W →L[ℝ] W} {x : W}
    (horth : Orthonormal ℝ ![S (S (S x)), S (S x), S x, x]) :
    angle (S (S x) + S x) (S (S (S x) + S x)) = Real.pi / 3 := by
  have hcos : Real.cos (angle (S (S x) + S x) (S (S (S x) + S x))) = Real.cos (Real.pi / 3) := by
    rw [Real.cos_pi_div_three]
    simpa using cos_angle_sq_add_smul_apply (s := 1) (by norm_num) horth
  exact Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos

/-- Given an orthonormal `S`-basis generated by `x` with `S⁴ x = -x`, the difference
`w = S² x - S x` also induces an `S`-basis. -/
theorem inducesSBasis_sq_sub_apply {S : W →L[ℝ] W} {x : W} (hS4 : S (S (S (S x))) = -x)
    (horth : Orthonormal ℝ ![S (S (S x)), S (S x), S x, x]) :
    InducesSBasis S (S (S x) - S x) := by
  simpa [sub_eq_add_neg] using inducesSBasis_sq_add_smul_apply (s := -1) (by norm_num) hS4 horth

/-- Given an orthonormal `S`-basis generated by `x`, the vector `w = S² x - S x` makes angle
`2 * π / 3` with `S w`. -/
theorem angle_sq_sub_apply_eq_two_pi_div_three {S : W →L[ℝ] W} {x : W}
    (horth : Orthonormal ℝ ![S (S (S x)), S (S x), S x, x]) :
    angle (S (S x) - S x) (S (S (S x) - S x)) = 2 * Real.pi / 3 := by
  have hcos : Real.cos (angle (S (S x) - S x) (S (S (S x) - S x))) =
      Real.cos (2 * Real.pi / 3) := by
    have h1 := cos_angle_sq_add_smul_apply (s := -1) (by norm_num) horth
    simp only [neg_one_smul, ← sub_eq_add_neg] at h1
    rw [h1, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  exact Real.strictAntiOn_cos.injOn ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos

end SBasis

end Papers.arxiv_2108_04569

end
