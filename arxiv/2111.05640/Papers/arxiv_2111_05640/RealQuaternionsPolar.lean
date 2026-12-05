module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Obojska, "A Quaternionic Map Causing
   Bipartite Entanglement", arXiv:2111.05640 (v1), https://arxiv.org/abs/2111.05640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05640.RealQuaternions

/-!
# Real Quaternions: Polar Form, Complex Plane Slice, and Angle Geometry

This module formalizes the second half of Section 2.1 ("Real Quaternions", Eqs. (10)–(14),
lines 119–156) of Lidia Obojska, *"A Quaternionic Map Causing Bipartite Entanglement"*
(`arXiv:2111.05640v1`), on Hamilton's real division quaternion algebra `ℍ[ℝ]` (`Quaternion ℝ`):

1. **Rotation angle and polar decomposition (Eqs. (10)–(12), ``)**:
   cosine `realRotCos q = q.re / √(q.normSq)` and sine
   `realRotSin q = √⟪q.im, q.im⟫ / √(q.normSq)`, Pythagorean identity
   `realRotCos q ^ 2 + realRotSin q ^ 2 = 1`, bound `|realRotCos q| ≤ 1`, angle witness
   `θ ∈ Set.Icc 0 Real.pi` realizing `realRotCos q` and `realRotSin q`, forward polar
   decomposition `q = √(q.normSq) • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)` for unit pure `u`
   with `u ^ 2 = -1`, and converse norm/component formulas.
2. **Complex-plane slice isomorphism (lines 136–138)**:
   for any fixed unit pure quaternion `u` (`u.IsUnitPure`, `u ^ 2 = -1`), the injective
   `ℝ`-algebra homomorphism `sliceOfComplex u hu : ℂ →ₐ[ℝ] ℍ[ℝ]` sending `w` to
   `(w.re : ℍ[ℝ]) + w.im • u`, its image subalgebra `sliceSubalgebra u hu`, and the algebra
   isomorphism `sliceAlgEquiv u hu : ℂ ≃ₐ[ℝ] sliceSubalgebra u hu`.
3. **Inner product, angle, orthogonality, parallelism, and pureness (Eqs. (13)–(14))**:
   the quaternionic inner product `⟪p, q⟫ = (p * star q).re`, cosine of the angle between
   quaternions `quatCosAngle p q = (p * star q).re / (√(p.normSq) * √(q.normSq))`, Cauchy–Schwarz
   bound `|quatCosAngle p q| ≤ 1`, bridge to `InnerProductGeometry.angle p q`, orthogonality
   `IsQuatOrthogonal p q` (`(p * star q).re = 0`), parallelism `IsQuatParallel p q`
   (`(p * star q).im = 0`) with its scalar-multiple equivalence
   `IsQuatParallel p q ↔ ∃ r : ℝ, p = r • q` for `q ≠ 0`, and pureness characterization
   `q.IsPure ↔ IsQuatOrthogonal q 1`.

## Main declarations

* `realRotCos`, `realRotSin`, `realRotCos_sq_add_realRotSin_sq`, `abs_realRotCos_le_one`,
  `exists_polar_angle_mem_Icc`, `polar_form_of_im_ne_zero`, `exists_isUnitPure_polar_form`,
  `exists_polar_form_angle`, `polar_form_converse_of_isUnitPure`: Eqs. (10)–(12) rotation angle
  and forward/converse polar decomposition.
* `sliceOfComplex`, `sliceSubalgebra`, `sliceAlgEquiv`: `ℝ`-algebra embedding and isomorphism
  between `ℂ` and the quaternionic slice plane spanned by `1` and a unit pure quaternion `u`.
* `inner_eq_re_mul_star`, `quatCosAngle`, `quatCosAngle_eq_cos_angle`, `IsQuatOrthogonal`,
  `IsQuatParallel`, `isQuatParallel_iff_exists_smul`, `isPure_iff_isQuatOrthogonal_one`:
  Eqs. (13)–(14) inner product, angle cosine, orthogonality, parallelism, and pureness.

## Source correspondence

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex`
  (Section 2.1 "Real Quaternions", lines 119–156, `arXiv:2111.05640v1`):
  - Eqs. (10)–(12), `` (L119–134): `realRotCos`, `realRotCos_def`,
    `realRotSin`, `realRotSin_def`, `realRotSin_nonneg`, `sqrt_normSq_mul_realRotCos`,
    `sqrt_normSq_mul_realRotSin`, `realRotCos_sq_add_realRotSin_sq`, `abs_realRotCos_le_one`,
    `exists_polar_angle_mem_Icc`, `isPure_inv_sqrt_inner_im_smul_im`,
    `isUnitPure_inv_sqrt_inner_im_smul_im`, `sq_inv_sqrt_inner_im_smul_im`,
    `eq_sqrt_normSq_smul_realRotCos_add_realRotSin_smul`, `polar_form_of_im_ne_zero`,
    `exists_isUnitPure_polar_form`, `exists_polar_form_angle`,
    `normSq_smul_cos_add_sin_smul_of_isUnitPure`, `sqrt_normSq_smul_cos_add_sin_smul_of_isUnitPure`,
    `re_smul_cos_add_sin_smul_of_isUnitPure`, `im_smul_cos_add_sin_smul_of_isUnitPure`,
    `inner_im_smul_cos_add_sin_smul_of_isUnitPure`, `polar_form_converse_of_isUnitPure`.
  - Complex-plane slice (L136–138): `sliceOfComplex`, `sliceOfComplex_def`, `re_sliceOfComplex`,
    `im_sliceOfComplex`, `sliceOfComplex_ofReal`, `sliceOfComplex_I`, `sliceOfComplex_mul`,
    `sliceOfComplex_star`, `normSq_sliceOfComplex`, `sliceOfComplex_injective`, `sliceSubalgebra`,
    `sliceSubalgebra_def`, `mem_sliceSubalgebra_iff`, `coe_sliceSubalgebra`, `sliceAlgEquiv`,
    `coe_sliceAlgEquiv_apply`.
  - Eqs. (13)–(14), orthogonality, parallelism, pureness (L140–156): `inner_eq_re_mul_star`,
    `quatCosAngle`, `quatCosAngle_def`, `quatCosAngle_eq_inner_div_norm`, `quatCosAngle_comm`,
    `abs_quatCosAngle_le_one`, `quatCosAngle_eq_cos_angle`,
    `re_mul_star_eq_sqrt_normSq_mul_cos_angle`, `quatCosAngle_self`, `IsQuatOrthogonal`,
    `isQuatOrthogonal_def`, `isQuatOrthogonal_iff`, `isQuatOrthogonal_iff_inner_eq_zero`,
    `IsQuatOrthogonal.symm`, `isQuatOrthogonal_comm`, `IsQuatParallel`, `isQuatParallel_def`,
    `isQuatParallel_iff`, `isQuatParallel_self`, `IsQuatParallel.symm`, `isQuatParallel_comm`,
    `isQuatParallel_iff_exists_smul`, `isPure_iff_isQuatOrthogonal_one`.
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Rotation angle and polar form -/

section PolarForm

/-- Cosine `q.re / √(q.normSq)` of the rotation angle associated with `q : ℍ[ℝ]`. -/
noncomputable def realRotCos (q : ℍ[ℝ]) : ℝ := q.re / √(q.normSq)

/-- Explicit defining formula for `realRotCos`. -/
theorem realRotCos_def (q : ℍ[ℝ]) : realRotCos q = q.re / √(q.normSq) := by rfl

/-- Sine `√⟪q.im, q.im⟫ / √(q.normSq)` of the rotation angle associated with `q : ℍ[ℝ]`. -/
noncomputable def realRotSin (q : ℍ[ℝ]) : ℝ := √⟪q.im, q.im⟫ / √(q.normSq)

/-- Explicit defining formula for `realRotSin`. -/
theorem realRotSin_def (q : ℍ[ℝ]) : realRotSin q = √⟪q.im, q.im⟫ / √(q.normSq) := by rfl

/-- The rotation sine `realRotSin q` is always nonnegative. -/
theorem realRotSin_nonneg (q : ℍ[ℝ]) : 0 ≤ realRotSin q :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- For any nonzero quaternion `q : ℍ[ℝ]`, `√(q.normSq) * realRotCos q = q.re`. -/
theorem sqrt_normSq_mul_realRotCos {q : ℍ[ℝ]} (hq : q ≠ 0) :
    √(q.normSq) * realRotCos q = q.re := by
  have hpos : 0 < q.normSq := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hq).symm
  rw [realRotCos_def, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)]

/-- For any nonzero quaternion `q : ℍ[ℝ]`, `√(q.normSq) * realRotSin q = √⟪q.im, q.im⟫`. -/
theorem sqrt_normSq_mul_realRotSin {q : ℍ[ℝ]} (hq : q ≠ 0) :
    √(q.normSq) * realRotSin q = √⟪q.im, q.im⟫ := by
  have hpos : 0 < q.normSq := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hq).symm
  rw [realRotSin_def, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr hpos)]

/-- Pythagorean identity `realRotCos q ^ 2 + realRotSin q ^ 2 = 1` for `q ≠ 0`. -/
theorem realRotCos_sq_add_realRotSin_sq {q : ℍ[ℝ]} (hq : q ≠ 0) :
    realRotCos q ^ 2 + realRotSin q ^ 2 = 1 := by
  have hnq : q.normSq ≠ 0 := normSq_ne_zero.mpr hq
  have him_nonneg : 0 ≤ ⟪q.im, q.im⟫ := by
    rw [← normSq_im_eq_inner_im_self]; exact normSq_nonneg
  rw [realRotCos_def, realRotSin_def, div_pow, div_pow, ← add_div,
    Real.sq_sqrt him_nonneg, Real.sq_sqrt normSq_nonneg,
    ← normSq_eq_re_sq_add_inner_im, div_self hnq]

/-- For any nonzero quaternion `q : ℍ[ℝ]`, `|realRotCos q| ≤ 1`. -/
theorem abs_realRotCos_le_one {q : ℍ[ℝ]} (hq : q ≠ 0) : |realRotCos q| ≤ 1 := by
  rw [abs_le_one_iff_mul_self_le_one, ← sq]
  nlinarith [realRotCos_sq_add_realRotSin_sq hq, sq_nonneg (realRotSin q)]

/-- Every nonzero `q : ℍ[ℝ]` admits `θ ∈ Set.Icc 0 Real.pi` with `Real.cos θ = realRotCos q` and
`Real.sin θ = realRotSin q`. -/
theorem exists_polar_angle_mem_Icc {q : ℍ[ℝ]} (hq : q ≠ 0) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, Real.cos θ = realRotCos q ∧ Real.sin θ = realRotSin q := by
  obtain ⟨hge, hle⟩ := abs_le.mp (abs_realRotCos_le_one hq)
  refine ⟨Real.arccos (realRotCos q), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩,
    Real.cos_arccos hge hle, ?_⟩
  have hdiff : 1 - realRotCos q ^ 2 = realRotSin q ^ 2 := by
    linarith [realRotCos_sq_add_realRotSin_sq hq]
  rw [Real.sin_arccos, hdiff, Real.sqrt_sq (realRotSin_nonneg q)]

/-- The normalized pure part `(√⟪q.im, q.im⟫)⁻¹ • q.im` is always a pure quaternion. -/
theorem isPure_inv_sqrt_inner_im_smul_im (q : ℍ[ℝ]) :
    ((√⟪q.im, q.im⟫)⁻¹ • q.im).IsPure :=
  (isPure_im q).smul (√⟪q.im, q.im⟫)⁻¹

/-- When `q.im ≠ 0`, `(√⟪q.im, q.im⟫)⁻¹ • q.im` is a unit pure quaternion. -/
theorem isUnitPure_inv_sqrt_inner_im_smul_im {q : ℍ[ℝ]} (hq : q.im ≠ 0) :
    ((√⟪q.im, q.im⟫)⁻¹ • q.im).IsUnitPure := by
  rw [isUnitPure_iff]
  refine ⟨(isPure_inv_sqrt_inner_im_smul_im q).re_eq_zero, ?_⟩
  rw [normSq_smul, inv_pow, ← normSq_im_eq_inner_im_self, Real.sq_sqrt normSq_nonneg,
    inv_mul_cancel₀ (normSq_ne_zero.mpr hq)]

/-- When `q.im ≠ 0`, `((√⟪q.im, q.im⟫)⁻¹ • q.im) ^ 2 = -1`. -/
theorem sq_inv_sqrt_inner_im_smul_im {q : ℍ[ℝ]} (hq : q.im ≠ 0) :
    ((√⟪q.im, q.im⟫)⁻¹ • q.im) ^ 2 = -1 :=
  (isUnitPure_inv_sqrt_inner_im_smul_im hq).sq_eq_neg_one

/-- Forward polar decomposition of `q : ℍ[ℝ]` with `q.im ≠ 0` via `realRotCos` and `realRotSin`. -/
theorem eq_sqrt_normSq_smul_realRotCos_add_realRotSin_smul {q : ℍ[ℝ]} (hq : q.im ≠ 0) :
    q = √(q.normSq) • ((realRotCos q : ℍ[ℝ]) + realRotSin q • ((√⟪q.im, q.im⟫)⁻¹ • q.im)) := by
  have hq0 : q ≠ 0 := fun h0 ↦ hq (by simp [h0])
  have him_pos : 0 < ⟪q.im, q.im⟫ := by
    rw [← normSq_im_eq_inner_im_self]
    exact lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hq).symm
  rw [smul_add, smul_coe, sqrt_normSq_mul_realRotCos hq0, ← mul_smul,
    sqrt_normSq_mul_realRotSin hq0, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr him_pos),
    one_smul, re_add_im]

/-- Complete forward polar-form decomposition for `q : ℍ[ℝ]` with `q.im ≠ 0`. -/
theorem polar_form_of_im_ne_zero {q : ℍ[ℝ]} (hq : q.im ≠ 0) :
    let u : ℍ[ℝ] := (√⟪q.im, q.im⟫)⁻¹ • q.im
    u.IsUnitPure ∧ u ^ 2 = -1 ∧ q = √(q.normSq) • ((realRotCos q : ℍ[ℝ]) + realRotSin q • u) :=
  ⟨isUnitPure_inv_sqrt_inner_im_smul_im hq, sq_inv_sqrt_inner_im_smul_im hq,
    eq_sqrt_normSq_smul_realRotCos_add_realRotSin_smul hq⟩

/-- Every `q : ℍ[ℝ]` admits a unit pure `u : ℍ[ℝ]` with `u ^ 2 = -1` and
`q = √(q.normSq) • ((realRotCos q : ℍ[ℝ]) + realRotSin q • u)`. -/
theorem exists_isUnitPure_polar_form (q : ℍ[ℝ]) :
    ∃ u : ℍ[ℝ], u.IsUnitPure ∧ u ^ 2 = -1 ∧
      q = √(q.normSq) • ((realRotCos q : ℍ[ℝ]) + realRotSin q • u) := by
  by_cases hq : q.im = 0
  · refine ⟨basisI ℝ, isUnitPure_basisI, basisI_sq, ?_⟩
    have hsin : realRotSin q = 0 := by
      rw [realRotSin_def, hq, inner_zero_left, Real.sqrt_zero, zero_div]
    rw [hsin, zero_smul, add_zero]
    by_cases hq0 : q = 0
    · subst hq0; simp [realRotCos_def]
    · rw [smul_coe, sqrt_normSq_mul_realRotCos hq0]
      conv_lhs => rw [← re_add_im q, hq, add_zero]
  · exact ⟨(√⟪q.im, q.im⟫)⁻¹ • q.im, polar_form_of_im_ne_zero hq⟩

/-- Every `q : ℍ[ℝ]` admits `θ ∈ Set.Icc 0 Real.pi` and a unit pure `u : ℍ[ℝ]` (`u ^ 2 = -1`)
with `q = √(q.normSq) • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)`. -/
theorem exists_polar_form_angle (q : ℍ[ℝ]) :
    ∃ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ u : ℍ[ℝ], u.IsUnitPure ∧ u ^ 2 = -1 ∧
      q = √(q.normSq) • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) := by
  by_cases hq : q = 0
  · subst hq
    exact ⟨0, ⟨le_rfl, Real.pi_nonneg⟩, basisI ℝ, isUnitPure_basisI, basisI_sq, by simp⟩
  · obtain ⟨θ, hθ, hcos, hsin⟩ := exists_polar_angle_mem_Icc hq
    obtain ⟨u, hu, hu2, hpol⟩ := exists_isUnitPure_polar_form q
    exact ⟨θ, hθ, u, hu, hu2, by rwa [hcos, hsin]⟩

/-- For unit pure `u : ℍ[ℝ]`, `(r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).normSq = r ^ 2`. -/
theorem normSq_smul_cos_add_sin_smul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (r θ : ℝ) :
    (r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).normSq = r ^ 2 := by
  rw [normSq_smul, hu.isPureRootNegOne.normSq_coe_add_smul, Real.cos_sq_add_sin_sq, mul_one]

/-- For unit pure `u : ℍ[ℝ]` and `r ≥ 0`,
`√((r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).normSq) = r`. -/
theorem sqrt_normSq_smul_cos_add_sin_smul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) {r : ℝ}
    (hr : 0 ≤ r) (θ : ℝ) :
    √((r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).normSq) = r := by
  rw [normSq_smul_cos_add_sin_smul_of_isUnitPure hu, Real.sqrt_sq hr]

/-- For unit pure `u : ℍ[ℝ]`, `(r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).re = r * Real.cos θ`. -/
theorem re_smul_cos_add_sin_smul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (r θ : ℝ) :
    (r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).re = r * Real.cos θ := by
  rw [re_smul, hu.isPure.re_coe_add_smul, smul_eq_mul]

/-- For unit pure `u : ℍ[ℝ]`,
`(r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).im = (r * Real.sin θ) • u`. -/
theorem im_smul_cos_add_sin_smul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (r θ : ℝ) :
    (r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).im = (r * Real.sin θ) • u := by
  rw [im_smul, hu.isPure.im_coe_add_smul, smul_smul]

/-- For unit pure `u : ℍ[ℝ]`, the vector-part inner product of
`q := r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)` equals `(r * Real.sin θ) ^ 2`. -/
theorem inner_im_smul_cos_add_sin_smul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (r θ : ℝ) :
    ⟪(r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).im,
      (r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)).im⟫ = (r * Real.sin θ) ^ 2 := by
  rw [← normSq_im_eq_inner_im_self, im_smul_cos_add_sin_smul_of_isUnitPure hu, normSq_smul,
    hu.normSq_eq_one, mul_one]

/-- Converse polar-form identities for `q := r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)` with
`u.IsUnitPure` and `r ≥ 0`. -/
theorem polar_form_converse_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) {r : ℝ} (hr : 0 ≤ r)
    (θ : ℝ) :
    let q : ℍ[ℝ] := r • ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)
    q.normSq = r ^ 2 ∧ √(q.normSq) = r ∧ q.re = r * Real.cos θ ∧
      ⟪q.im, q.im⟫ = (r * Real.sin θ) ^ 2 :=
  ⟨normSq_smul_cos_add_sin_smul_of_isUnitPure hu r θ,
    sqrt_normSq_smul_cos_add_sin_smul_of_isUnitPure hu hr θ,
    re_smul_cos_add_sin_smul_of_isUnitPure hu r θ,
    inner_im_smul_cos_add_sin_smul_of_isUnitPure hu r θ⟩

end PolarForm

/-! ### 2. Complex-plane slice isomorphism -/

section ComplexSlice

/-- The `ℝ`-algebra embedding `ℂ →ₐ[ℝ] ℍ[ℝ]` associated to a fixed unit pure quaternion `u : ℍ[ℝ]`
sending `w` to `(w.re : ℍ[ℝ]) + w.im • u`. -/
noncomputable def sliceOfComplex (u : ℍ[ℝ]) (hu : u.IsUnitPure) : ℂ →ₐ[ℝ] ℍ[ℝ] where
  toFun w := (w.re : ℍ[ℝ]) + w.im • u
  map_one' := by simp
  map_mul' w₁ w₂ := by
    have hu_sq : u * u = -1 := by rw [← sq]; exact hu.sq_eq_neg_one
    have hsmul_mul (a b : ℝ) : (a • u) * (b • u) = -((a * b : ℝ) : ℍ[ℝ]) := by
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hu_sq, smul_neg, ← coe_one,
        smul_coe, mul_one]
    calc
      (((w₁ * w₂).re : ℝ) : ℍ[ℝ]) + (w₁ * w₂).im • u
          = ((w₁.re * w₂.re : ℝ) : ℍ[ℝ]) - ((w₁.im * w₂.im : ℝ) : ℍ[ℝ]) +
              ((w₁.re * w₂.im) • u + (w₁.im * w₂.re) • u) := by
            rw [Complex.mul_re, Complex.mul_im, coe_sub, add_smul]
      _ = ((w₁.re : ℍ[ℝ]) + w₁.im • u) * ((w₂.re : ℍ[ℝ]) + w₂.im • u) := by
            rw [add_mul, mul_add, mul_add, ← coe_mul, coe_mul_eq_smul, mul_coe_eq_smul,
              smul_smul, smul_smul, mul_comm w₂.re w₁.im, hsmul_mul, sub_eq_add_neg]
            abel
  map_zero' := by simp
  map_add' w₁ w₂ := by simp only [Complex.add_re, Complex.add_im, coe_add, add_smul]; abel
  commutes' _ := by simp [Algebra.algebraMap_eq_smul_one]

/-- Explicit evaluation formula for `sliceOfComplex`. -/
theorem sliceOfComplex_def (u : ℍ[ℝ]) (hu : u.IsUnitPure) (w : ℂ) :
    sliceOfComplex u hu w = (w.re : ℍ[ℝ]) + w.im • u := by rfl

/-- Scalar part of `sliceOfComplex u hu w`. -/
@[simp, grind =]
theorem re_sliceOfComplex (u : ℍ[ℝ]) (hu : u.IsUnitPure) (w : ℂ) :
    (sliceOfComplex u hu w).re = w.re :=
  hu.isPure.re_coe_add_smul w.re w.im

/-- Pure imaginary part of `sliceOfComplex u hu w`. -/
@[simp, grind =]
theorem im_sliceOfComplex (u : ℍ[ℝ]) (hu : u.IsUnitPure) (w : ℂ) :
    (sliceOfComplex u hu w).im = w.im • u :=
  hu.isPure.im_coe_add_smul w.re w.im

/-- Value of `sliceOfComplex u hu` on a real scalar `(s : ℂ)`. -/
@[grind =]
theorem sliceOfComplex_ofReal (u : ℍ[ℝ]) (hu : u.IsUnitPure) (s : ℝ) :
    sliceOfComplex u hu (s : ℂ) = (s : ℍ[ℝ]) := by
  rw [sliceOfComplex_def]; simp

/-- Value of `sliceOfComplex u hu` on the imaginary unit `Complex.I`. -/
@[simp, grind =]
theorem sliceOfComplex_I (u : ℍ[ℝ]) (hu : u.IsUnitPure) :
    sliceOfComplex u hu Complex.I = u := by
  rw [sliceOfComplex_def]; simp

/-- `sliceOfComplex u hu` reduces quaternion multiplication in the slice plane to complex
multiplication. -/
theorem sliceOfComplex_mul (u : ℍ[ℝ]) (hu : u.IsUnitPure) (w₁ w₂ : ℂ) :
    sliceOfComplex u hu (w₁ * w₂) = sliceOfComplex u hu w₁ * sliceOfComplex u hu w₂ :=
  map_mul (sliceOfComplex u hu) w₁ w₂

/-- `sliceOfComplex u hu` intertwines complex conjugation with quaternion conjugation. -/
@[grind =]
theorem sliceOfComplex_star (u : ℍ[ℝ]) (hu : u.IsUnitPure) (w : ℂ) :
    sliceOfComplex u hu (star w) = star (sliceOfComplex u hu w) := by
  rw [sliceOfComplex_def, sliceOfComplex_def, hu.isPure.star_coe_add_smul]; simp [sub_eq_add_neg]

/-- `sliceOfComplex u hu` preserves `normSq`. -/
@[simp, grind =]
theorem normSq_sliceOfComplex (u : ℍ[ℝ]) (hu : u.IsUnitPure) (w : ℂ) :
    (sliceOfComplex u hu w).normSq = Complex.normSq w := by
  rw [sliceOfComplex_def, hu.isPureRootNegOne.normSq_coe_add_smul, Complex.normSq_apply]; ring

/-- The complex-slice embedding `sliceOfComplex u hu : ℂ →ₐ[ℝ] ℍ[ℝ]` is injective. -/
theorem sliceOfComplex_injective (u : ℍ[ℝ]) (hu : u.IsUnitPure) :
    Function.Injective (sliceOfComplex u hu) := by
  intro w₁ w₂ h
  have hre : w₁.re = w₂.re := by
    simpa only [re_sliceOfComplex] using congrArg QuaternionAlgebra.re h
  have him_smul : w₁.im • u = w₂.im • u := by
    simpa only [im_sliceOfComplex] using congrArg im h
  have hsub : (w₁.im - w₂.im) • u = 0 := by rw [sub_smul, him_smul, sub_self]
  exact Complex.ext hre (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu.ne_zero))

/-- The complex-slice subalgebra `{q : ℍ[ℝ] | ∃ s v : ℝ, q = (s : ℍ[ℝ]) + v • u}` generated by a
unit pure quaternion `u : ℍ[ℝ]`. -/
noncomputable def sliceSubalgebra (u : ℍ[ℝ]) (hu : u.IsUnitPure) : Subalgebra ℝ ℍ[ℝ] :=
  (sliceOfComplex u hu).range

/-- Explicit defining formula for `sliceSubalgebra`. -/
theorem sliceSubalgebra_def (u : ℍ[ℝ]) (hu : u.IsUnitPure) :
    sliceSubalgebra u hu = (sliceOfComplex u hu).range := by rfl

/-- A real quaternion `q : ℍ[ℝ]` belongs to `sliceSubalgebra u hu` if and only if
`∃ s v : ℝ, q = (s : ℍ[ℝ]) + v • u`. -/
@[simp, grind =]
theorem mem_sliceSubalgebra_iff {u : ℍ[ℝ]} (hu : u.IsUnitPure) {q : ℍ[ℝ]} :
    q ∈ sliceSubalgebra u hu ↔ ∃ s v : ℝ, q = (s : ℍ[ℝ]) + v • u := by
  rw [sliceSubalgebra_def, AlgHom.mem_range]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.re, w.im, hw.symm⟩, fun ⟨s, v, hq⟩ ↦ ⟨⟨s, v⟩, hq.symm⟩⟩

/-- Carrier set of `sliceSubalgebra u hu`. -/
theorem coe_sliceSubalgebra (u : ℍ[ℝ]) (hu : u.IsUnitPure) :
    (sliceSubalgebra u hu : Set ℍ[ℝ]) = {q : ℍ[ℝ] | ∃ s v : ℝ, q = (s : ℍ[ℝ]) + v • u} := by
  ext q; exact mem_sliceSubalgebra_iff hu

/-- `ℝ`-algebra isomorphism between `ℂ` and the slice subalgebra `sliceSubalgebra u hu` inside
`ℍ[ℝ]` for any unit pure quaternion `u : ℍ[ℝ]`. -/
noncomputable def sliceAlgEquiv (u : ℍ[ℝ]) (hu : u.IsUnitPure) :
    ℂ ≃ₐ[ℝ] sliceSubalgebra u hu :=
  AlgEquiv.ofInjective (sliceOfComplex u hu) (sliceOfComplex_injective u hu)

/-- Evaluation of `sliceAlgEquiv u hu` in `ℍ[ℝ]`. -/
@[simp, grind =]
theorem coe_sliceAlgEquiv_apply (u : ℍ[ℝ]) (hu : u.IsUnitPure) (w : ℂ) :
    (sliceAlgEquiv u hu w : ℍ[ℝ]) = (w.re : ℍ[ℝ]) + w.im • u := by rfl

end ComplexSlice

/-! ### 3. Inner product, angle between quaternions, orthogonality, and parallelism -/

section InnerAngleOrthogonalParallel

/-- Quaternionic inner product as the scalar part of `p * star q`: `⟪p, q⟫ = (p * star q).re`. -/
theorem inner_eq_re_mul_star (p q : ℍ[ℝ]) : ⟪p, q⟫ = (p * star q).re := inner_def p q

/-- Cosine of the angle between two real quaternions `p, q : ℍ[ℝ]`, defined as
`(p * star q).re / (√(p.normSq) * √(q.normSq))`. -/
noncomputable def quatCosAngle (p q : ℍ[ℝ]) : ℝ :=
  (p * star q).re / (√(p.normSq) * √(q.normSq))

/-- Explicit defining formula for `quatCosAngle`. -/
theorem quatCosAngle_def (p q : ℍ[ℝ]) :
    quatCosAngle p q = (p * star q).re / (√(p.normSq) * √(q.normSq)) := by rfl

/-- Expression of `quatCosAngle` in terms of the Euclidean inner product and norms on `ℍ[ℝ]`. -/
theorem quatCosAngle_eq_inner_div_norm (p q : ℍ[ℝ]) :
    quatCosAngle p q = ⟪p, q⟫ / (‖p‖ * ‖q‖) := by
  rw [quatCosAngle_def, ← inner_eq_re_mul_star, sqrt_normSq_eq_norm, sqrt_normSq_eq_norm]

/-- Symmetry of `quatCosAngle`. -/
theorem quatCosAngle_comm (p q : ℍ[ℝ]) : quatCosAngle p q = quatCosAngle q p := by
  rw [quatCosAngle_eq_inner_div_norm, quatCosAngle_eq_inner_div_norm, real_inner_comm,
    mul_comm ‖p‖ ‖q‖]

/-- Cauchy–Schwarz bound `|quatCosAngle p q| ≤ 1` for all `p, q : ℍ[ℝ]`. -/
theorem abs_quatCosAngle_le_one (p q : ℍ[ℝ]) : |quatCosAngle p q| ≤ 1 := by
  rw [quatCosAngle_eq_inner_div_norm]; exact abs_real_inner_div_norm_mul_norm_le_one p q

/-- `quatCosAngle p q` equals the cosine of the unoriented Euclidean angle
`InnerProductGeometry.angle p q`. -/
theorem quatCosAngle_eq_cos_angle (p q : ℍ[ℝ]) :
    quatCosAngle p q = Real.cos (InnerProductGeometry.angle p q) := by
  rw [quatCosAngle_eq_inner_div_norm, InnerProductGeometry.cos_angle]

/-- For nonzero quaternions `p ≠ 0` and `q ≠ 0`, clearing the denominator in `quatCosAngle`
gives `(p * star q).re = √(p.normSq) * √(q.normSq) * Real.cos (InnerProductGeometry.angle p q)`. -/
theorem re_mul_star_eq_sqrt_normSq_mul_cos_angle {p q : ℍ[ℝ]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * star q).re =
      √(p.normSq) * √(q.normSq) * Real.cos (InnerProductGeometry.angle p q) := by
  have hp_pos : 0 < p.normSq := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hp).symm
  have hq_pos : 0 < q.normSq := lt_of_le_of_ne normSq_nonneg (normSq_ne_zero.mpr hq).symm
  have hdenom : √(p.normSq) * √(q.normSq) ≠ 0 :=
    mul_ne_zero (Real.sqrt_ne_zero'.mpr hp_pos) (Real.sqrt_ne_zero'.mpr hq_pos)
  rw [← quatCosAngle_eq_cos_angle, quatCosAngle_def, mul_div_cancel₀ _ hdenom]

/-- For any nonzero quaternion `q : ℍ[ℝ]`, `quatCosAngle q q = 1`. -/
theorem quatCosAngle_self {q : ℍ[ℝ]} (hq : q ≠ 0) : quatCosAngle q q = 1 := by
  rw [quatCosAngle_def, ← normSq_def, Real.mul_self_sqrt normSq_nonneg,
    div_self (normSq_ne_zero.mpr hq)]

/-- Two real quaternions `p, q : ℍ[ℝ]` are orthogonal if `(p * star q).re = 0`. -/
def IsQuatOrthogonal (p q : ℍ[ℝ]) : Prop := (p * star q).re = 0

/-- Explicit defining equivalence for `IsQuatOrthogonal`. -/
theorem isQuatOrthogonal_def (p q : ℍ[ℝ]) : IsQuatOrthogonal p q ↔ (p * star q).re = 0 := by rfl

/-- Characterization of `IsQuatOrthogonal` by `(p * star q).re = 0`. -/
@[simp, grind =]
theorem isQuatOrthogonal_iff {p q : ℍ[ℝ]} : IsQuatOrthogonal p q ↔ (p * star q).re = 0 := by rfl

/-- `IsQuatOrthogonal p q` holds if and only if the Euclidean inner product `⟪p, q⟫` vanishes. -/
theorem isQuatOrthogonal_iff_inner_eq_zero {p q : ℍ[ℝ]} :
    IsQuatOrthogonal p q ↔ ⟪p, q⟫ = 0 := by
  rw [isQuatOrthogonal_iff, inner_eq_re_mul_star]

/-- Symmetry of quaternion orthogonality `IsQuatOrthogonal`. -/
theorem IsQuatOrthogonal.symm {p q : ℍ[ℝ]} (h : IsQuatOrthogonal p q) :
    IsQuatOrthogonal q p := by
  rw [isQuatOrthogonal_iff_inner_eq_zero, real_inner_comm]
  exact isQuatOrthogonal_iff_inner_eq_zero.mp h

/-- Symmetry equivalence for `IsQuatOrthogonal`. -/
theorem isQuatOrthogonal_comm {p q : ℍ[ℝ]} : IsQuatOrthogonal p q ↔ IsQuatOrthogonal q p :=
  ⟨IsQuatOrthogonal.symm, IsQuatOrthogonal.symm⟩

/-- Two real quaternions `p, q : ℍ[ℝ]` are parallel if `(p * star q).im = 0`. -/
def IsQuatParallel (p q : ℍ[ℝ]) : Prop := (p * star q).im = 0

/-- Explicit defining equivalence for `IsQuatParallel`. -/
theorem isQuatParallel_def (p q : ℍ[ℝ]) : IsQuatParallel p q ↔ (p * star q).im = 0 := by rfl

/-- Characterization of `IsQuatParallel` by `(p * star q).im = 0`. -/
@[simp, grind =]
theorem isQuatParallel_iff {p q : ℍ[ℝ]} : IsQuatParallel p q ↔ (p * star q).im = 0 := by rfl

/-- Reflexivity of quaternion parallelism `IsQuatParallel`. -/
theorem isQuatParallel_self (q : ℍ[ℝ]) : IsQuatParallel q q := by
  rw [isQuatParallel_iff, self_mul_star, im_coe]

/-- Symmetry of quaternion parallelism `IsQuatParallel`. -/
theorem IsQuatParallel.symm {p q : ℍ[ℝ]} (h : IsQuatParallel p q) : IsQuatParallel q p := by
  rw [isQuatParallel_iff] at h ⊢
  have hstar : q * star p = star (p * star q) := by simp
  have him (x : ℍ[ℝ]) : (star x).im = -x.im := by ext <;> simp
  rw [hstar, him (p * star q), h, neg_zero]

/-- Symmetry equivalence for `IsQuatParallel`. -/
theorem isQuatParallel_comm {p q : ℍ[ℝ]} : IsQuatParallel p q ↔ IsQuatParallel q p :=
  ⟨IsQuatParallel.symm, IsQuatParallel.symm⟩

/-- For a nonzero real quaternion `q : ℍ[ℝ]`, `p` is parallel to `q` (`IsQuatParallel p q`) if
and only if `p` is a real scalar multiple of `q`. -/
theorem isQuatParallel_iff_exists_smul {p q : ℍ[ℝ]} (hq : q ≠ 0) :
    IsQuatParallel p q ↔ ∃ r : ℝ, p = r • q := by
  constructor
  · intro h
    have him : (p * star q).im = 0 := isQuatParallel_iff.mp h
    set c : ℝ := (p * star q).re
    have hprod : p * star q = (c : ℍ[ℝ]) := by
      calc
        p * star q = ((p * star q).re : ℍ[ℝ]) + (p * star q).im := (re_add_im _).symm
        _ = (c : ℍ[ℝ]) := by rw [him, add_zero]
    have hmul : q.normSq • p = c • q := by
      calc
        q.normSq • p = p * (q.normSq : ℍ[ℝ]) := by rw [mul_coe_eq_smul]
        _ = p * (star q * q) := by rw [star_mul_self]
        _ = (p * star q) * q := (mul_assoc p (star q) q).symm
        _ = (c : ℍ[ℝ]) * q := by rw [hprod]
        _ = c • q := by rw [coe_mul_eq_smul]
    have hnq : q.normSq ≠ 0 := normSq_ne_zero.mpr hq
    refine ⟨c / q.normSq, ?_⟩
    have hsmul := congrArg ((q.normSq)⁻¹ • ·) hmul
    rw [smul_smul, inv_mul_cancel₀ hnq, one_smul, smul_smul, inv_mul_eq_div] at hsmul
    exact hsmul
  · rintro ⟨r, rfl⟩
    rw [isQuatParallel_iff, Algebra.smul_mul_assoc, self_mul_star, smul_coe, im_coe]

/-- A real quaternion `q : ℍ[ℝ]` is pure (`q.IsPure`) if and only if it is orthogonal to
`1 : ℍ[ℝ]`. -/
theorem isPure_iff_isQuatOrthogonal_one {q : ℍ[ℝ]} : q.IsPure ↔ IsQuatOrthogonal q 1 := by
  rw [isPure_iff, isQuatOrthogonal_iff, star_one, mul_one]

end InnerAngleOrthogonalParallel

end Papers.arxiv_2111_05640

end
