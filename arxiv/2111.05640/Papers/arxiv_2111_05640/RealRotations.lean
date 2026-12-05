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

public import Papers.arxiv_2111_05640.RealQuaternionsPolar

/-!
# Real Quaternion Rotations: Left/Right Multiplication, Rotation Angle, and Plane Invariance

This module formalizes the opening half of Section 2.3 ("Rotations in terms of Quaternions",
Eqs. (24)–(27), lines 242–268) of Lidia Obojska, *"A Quaternionic Map Causing Bipartite
Entanglement"* (`arXiv:2111.05640v1`), on Hamilton's real quaternion algebra `ℍ[ℝ]`
(`Quaternion ℝ`) under standard Lean axioms:

1. **Left and right multiplication maps and rotation angle (Eq. (24), lines 244–250)**:
   the left and right quaternion multiplication maps `quatLeftMul q x = q * x` and
   `quatRightMul q x = x * q` on `ℍ[ℝ]`, non-commutativity witness `quatLeftMul q x ≠
   quatRightMul q x` for unit `q`, preservation of reduced norm `normSq` and Euclidean norm
   `‖·‖` for unit quaternions (`q.normSq = 1`), the rotation-angle cosine identities
   `quatCosAngle x (q * x) = (star q).re = q.re = Real.cos θ` for
   `q = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` with `u.IsUnitPure` (and the right-multiplication
   counterpart `quatCosAngle x (x * q) = Real.cos θ`), the exact Euclidean angle identity
   `InnerProductGeometry.angle x (((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * x) = θ` for
   `θ ∈ Set.Icc 0 Real.pi` and `x ≠ 0`, together with the repaired intermediate identity
   `((x * star x) * star q).re / x.normSq = (star q).re`, the scalar specialization for
   `(x.re * (star x * star q).re) / x.normSq`, and the counterexample at `q = 1`, `x = basisI ℝ`
   refuting the middle factorization printed in Eq. (24).
2. **Plane decomposition, orthogonality, and invariance under left multiplication
   (Eqs. (25)–(27), lines 250–268)**:
   the identities `q * x = Real.cos θ • x + Real.sin θ • (u * x)` and
   `q * (u * x) = Real.cos θ • (u * x) - Real.sin θ • x`, the orthogonality chain
   `(x * star (u * x)).re = -(x * star x * u).re = -x.normSq * u.re = 0` establishing
   `IsQuatOrthogonal x (u * x)`, counterclockwise plane rotation on `a • x + b • (u * x)`, and
   invariance of `Submodule.span ℝ ({x, u * x} : Set ℍ[ℝ])`, the slice plane
   `Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ])`, and `sliceSubalgebra u hu` under
   `quatLeftMul`.

## Main declarations

* `quatLeftMul`, `quatRightMul`, `normSq_quatLeftMul_of_normSq_eq_one`,
  `normSq_quatRightMul_of_normSq_eq_one`: left and right quaternion multiplication maps and norm
  preservation for unit quaternions.
* `quatCosAngle_cos_add_sin_smul_mul_left_of_isUnitPure`,
  `angle_cos_add_sin_smul_mul_left_of_isUnitPure`, `re_mul_star_mul_star_div_normSq`,
  `quatCosAngle_mul_left_chain_of_isUnitPure`,
  `quatCosAngle_basisI_one_mul_ne_re_mul_re_star_div_normSq`: Eq. (24) rotation angle cosine and
  Euclidean angle formulas, repaired intermediate identity, and counterexample to the printed
  middle quotient.
* `cos_add_sin_smul_mul`, `cos_add_sin_smul_mul_mul_of_isUnitPure`,
  `isQuatOrthogonal_mul_left_of_isPure`, `cos_add_sin_smul_mul_plane_comb_of_isUnitPure`,
  `quatLeftMul_mem_span_pair_of_isUnitPure`, `quatLeftMul_mem_span_one_unitPure_of_isUnitPure`:
  Eqs. (25)–(27) plane decomposition, orthogonality, and two-plane invariance under `quatLeftMul`.

## Source correspondence

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex`
  (Section 2.3 "Rotations in terms of Quaternions", lines 242–268, `arXiv:2111.05640v1`):
  - Left and right multiplication maps and Eq. (24) (lines 244–250):
    `quatLeftMul`, `quatLeftMul_def`, `quatLeftMul_apply`, `quatRightMul`, `quatRightMul_def`,
    `quatRightMul_apply`, `exists_quatLeftMul_ne_quatRightMul_of_normSq_eq_one`,
    `normSq_quatLeftMul_of_normSq_eq_one`, `normSq_quatRightMul_of_normSq_eq_one`,
    `norm_quatLeftMul_of_normSq_eq_one`, `norm_quatRightMul_of_normSq_eq_one`,
    `mul_star_mul_left`, `re_mul_star_mul_left`, `re_mul_star_mul_right`,
    `quatCosAngle_mul_left_def`, `quatCosAngle_mul_left_eq_re_star`,
    `quatCosAngle_mul_left_eq_re`, `quatCosAngle_quatLeftMul_eq_re`,
    `quatCosAngle_mul_right_eq_re_star`, `quatCosAngle_mul_right_eq_re`,
    `quatCosAngle_quatRightMul_eq_re`, `normSq_cos_add_sin_smul_real_of_isUnitPure`,
    `re_cos_add_sin_smul_real_of_isUnitPure`, `star_cos_add_sin_smul_real_of_isUnitPure`,
    `quatCosAngle_cos_add_sin_smul_mul_left_of_isUnitPure`,
    `quatCosAngle_cos_add_sin_smul_mul_right_of_isUnitPure`,
    `angle_cos_add_sin_smul_mul_left_of_isUnitPure`,
    `angle_cos_add_sin_smul_mul_right_of_isUnitPure`, `re_mul_star_mul_star_div_normSq`,
    `quatCosAngle_mul_left_chain_of_isUnitPure`,
    `re_mul_re_star_mul_star_div_normSq_of_im_eq_zero`, `quatCosAngle_basisI_one_mul`,
    `re_basisI_mul_re_star_div_normSq_eq_zero`,
    `quatCosAngle_basisI_one_mul_ne_re_mul_re_star_div_normSq`.
  - Eqs. (25)–(27) and plane invariance under `quatLeftMul` (lines 250–268):
    `cos_add_sin_smul_mul`, `cos_add_sin_smul_mul_mul_of_isUnitPure`,
    `mul_star_mul_left_of_isPure`, `re_mul_star_mul_left_eq_neg_normSq_mul_re_of_isPure`,
    `re_mul_star_mul_left_of_isPure`, `isQuatOrthogonal_mul_left_of_isPure`,
    `isQuatOrthogonal_mul_left_of_isUnitPure`, `cos_add_sin_smul_mul_plane_comb_of_isUnitPure`,
    `quatLeftMul_mem_span_pair_of_isUnitPure`,
    `cos_add_sin_smul_mul_one_add_smul_of_isUnitPure`,
    `quatLeftMul_mem_span_one_unitPure_of_isUnitPure`,
    `coe_sliceSubalgebra_eq_span_one_unitPure`,
    `quatLeftMul_mem_sliceSubalgebra_of_isUnitPure`.

## Formalization Notes

* **Section 2.3, middle expression in Eq. (24) (line 247, `arXiv:2111.05640v1`)**: Eq. (24) writes
  $\cos\omega = \frac{S(x\overline{(qx)})}{\sqrt{N_x}\sqrt{N_{qx}}} =
  \frac{S(x)S(\overline{x}\,\overline{q})}{N_x} = S(\overline{q}) = S(q) = \cos\theta$.
  While the outer equalities $\cos\omega = \frac{S(x\overline{(qx)})}{\sqrt{N_x}\sqrt{N_{qx}}} =
  S(\overline{q}) = S(q) = \cos\theta$ hold for every nonzero $x \in \mathbb{H}[\mathbb{R}]$ and
  unit $q \in \mathbb{H}[\mathbb{R}]$ (`quatCosAngle_mul_left_eq_re_star`,
  `quatCosAngle_cos_add_sin_smul_mul_left_of_isUnitPure`), the scalar-part projection $S$ is not
  multiplicative: $S(x\overline{(qx)}) = S((x\overline{x})\overline{q}) = N_x S(\overline{q})$
  (`re_mul_star_mul_left`, `re_mul_star_mul_star_div_normSq`) rather than
  $S(x)S(\overline{x}\,\overline{q})$. The printed expression
  $\frac{S(x)S(\overline{x}\,\overline{q})}{N_x}$ holds when $x$ is a nonzero real scalar
  (`re_mul_re_star_mul_star_div_normSq_of_im_eq_zero`), but vanishes whenever $x$ is pure
  ($S(x) = 0$); in particular, for $q = 1$ ($N_q = 1$) and $x = \mathbf{i} \ne 0$,
  $\cos\omega = 1$ whereas
  $\frac{S(\mathbf{i})S(\overline{\mathbf{i}}\,\overline{1})}{N_{\mathbf{i}}} = 0 \ne 1$
  (`quatCosAngle_basisI_one_mul_ne_re_mul_re_star_div_normSq`).
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Left and right multiplication maps and rotation angle -/

section LeftRightMulAndAngle

/-- Left multiplication map sending `x` to `q * x` on real quaternions `ℍ[ℝ]`. -/
def quatLeftMul (q x : ℍ[ℝ]) : ℍ[ℝ] := q * x

/-- Explicit defining formula for `quatLeftMul`. -/
theorem quatLeftMul_def (q x : ℍ[ℝ]) : quatLeftMul q x = q * x := by rfl

/-- Evaluation of `quatLeftMul` as left quaternion multiplication. -/
@[simp, grind =]
theorem quatLeftMul_apply (q x : ℍ[ℝ]) : quatLeftMul q x = q * x := by rfl

/-- Right multiplication map sending `x` to `x * q` on real quaternions `ℍ[ℝ]`. -/
def quatRightMul (q x : ℍ[ℝ]) : ℍ[ℝ] := x * q

/-- Explicit defining formula for `quatRightMul`. -/
theorem quatRightMul_def (q x : ℍ[ℝ]) : quatRightMul q x = x * q := by rfl

/-- Evaluation of `quatRightMul` as right quaternion multiplication. -/
@[simp, grind =]
theorem quatRightMul_apply (q x : ℍ[ℝ]) : quatRightMul q x = x * q := by rfl

/-- Left and right multiplication by a unit quaternion need not coincide on `ℍ[ℝ]`. -/
theorem exists_quatLeftMul_ne_quatRightMul_of_normSq_eq_one :
    ∃ q x : ℍ[ℝ], q.normSq = 1 ∧ quatLeftMul q x ≠ quatRightMul q x :=
  ⟨basisI ℝ, basisJ ℝ, isUnitPure_basisI.normSq_eq_one, by
    rw [quatLeftMul_apply, quatRightMul_apply]
    exact basisI_mul_basisJ_ne_basisJ_mul_basisI⟩

/-- Left multiplication by a unit quaternion (`q.normSq = 1`) preserves `Quaternion.normSq`. -/
theorem normSq_quatLeftMul_of_normSq_eq_one {q : ℍ[ℝ]} (hq : q.normSq = 1) (x : ℍ[ℝ]) :
    (quatLeftMul q x).normSq = x.normSq := by
  rw [quatLeftMul_apply, map_mul, hq, one_mul]

/-- Right multiplication by a unit quaternion (`q.normSq = 1`) preserves `Quaternion.normSq`. -/
theorem normSq_quatRightMul_of_normSq_eq_one {q : ℍ[ℝ]} (hq : q.normSq = 1) (x : ℍ[ℝ]) :
    (quatRightMul q x).normSq = x.normSq := by
  rw [quatRightMul_apply, map_mul, hq, mul_one]

/-- Left multiplication by a unit quaternion (`q.normSq = 1`) preserves the Euclidean norm on
`ℍ[ℝ]`. -/
theorem norm_quatLeftMul_of_normSq_eq_one {q : ℍ[ℝ]} (hq : q.normSq = 1) (x : ℍ[ℝ]) :
    ‖quatLeftMul q x‖ = ‖x‖ := by
  rw [← sqrt_normSq_eq_norm, ← sqrt_normSq_eq_norm, normSq_quatLeftMul_of_normSq_eq_one hq]

/-- Right multiplication by a unit quaternion (`q.normSq = 1`) preserves the Euclidean norm on
`ℍ[ℝ]`. -/
theorem norm_quatRightMul_of_normSq_eq_one {q : ℍ[ℝ]} (hq : q.normSq = 1) (x : ℍ[ℝ]) :
    ‖quatRightMul q x‖ = ‖x‖ := by
  rw [← sqrt_normSq_eq_norm, ← sqrt_normSq_eq_norm, normSq_quatRightMul_of_normSq_eq_one hq]

private lemma mul_star_mul_left_eq_mul_star_mul_star (q x : ℍ[ℝ]) :
    x * star (q * x) = (x * star x) * star q := by
  rw [star_mul, mul_assoc]

/-- For any `q, x : ℍ[ℝ]`, `x * star (q * x) = (x.normSq : ℍ[ℝ]) * star q`. -/
theorem mul_star_mul_left (q x : ℍ[ℝ]) :
    x * star (q * x) = (x.normSq : ℍ[ℝ]) * star q := by
  rw [mul_star_mul_left_eq_mul_star_mul_star, self_mul_star]

/-- Scalar part identity `(x * star (q * x)).re = x.normSq * (star q).re` on `ℍ[ℝ]`. -/
theorem re_mul_star_mul_left (q x : ℍ[ℝ]) :
    (x * star (q * x)).re = x.normSq * (star q).re := by
  rw [mul_star_mul_left, coe_mul_eq_smul, re_smul, smul_eq_mul]

/-- Scalar part identity `(x * star (x * q)).re = x.normSq * (star q).re` for right multiplication
on `ℍ[ℝ]`. -/
theorem re_mul_star_mul_right (q x : ℍ[ℝ]) :
    (x * star (x * q)).re = x.normSq * (star q).re := by
  rw [star_mul, ← mul_assoc, re_mul_comm_real, ← mul_assoc, star_mul_self, coe_mul_eq_smul,
    re_smul, smul_eq_mul]

/-- Definitional quotient expansion of `quatCosAngle x (q * x)`. -/
theorem quatCosAngle_mul_left_def (q x : ℍ[ℝ]) :
    quatCosAngle x (q * x) = (x * star (q * x)).re / (√(x.normSq) * √((q * x).normSq)) :=
  quatCosAngle_def x (q * x)

/-- For any unit quaternion `q : ℍ[ℝ]` (`q.normSq = 1`) and nonzero `x : ℍ[ℝ]`, the cosine of the
angle between `x` and `q * x` equals `(star q).re`. -/
theorem quatCosAngle_mul_left_eq_re_star {q x : ℍ[ℝ]} (hq : q.normSq = 1) (hx : x ≠ 0) :
    quatCosAngle x (q * x) = (star q).re := by
  have hnx : x.normSq ≠ 0 := normSq_ne_zero.mpr hx
  rw [quatCosAngle_def, map_mul, hq, one_mul, Real.mul_self_sqrt normSq_nonneg,
    re_mul_star_mul_left, mul_div_cancel_left₀ _ hnx]

/-- For any unit quaternion `q : ℍ[ℝ]` (`q.normSq = 1`) and nonzero `x : ℍ[ℝ]`, the cosine of the
angle between `x` and `q * x` equals `q.re`. -/
theorem quatCosAngle_mul_left_eq_re {q x : ℍ[ℝ]} (hq : q.normSq = 1) (hx : x ≠ 0) :
    quatCosAngle x (q * x) = q.re := by
  rw [quatCosAngle_mul_left_eq_re_star hq hx, re_star]

/-- For any unit quaternion `q : ℍ[ℝ]` (`q.normSq = 1`) and nonzero `x : ℍ[ℝ]`,
`quatCosAngle x (quatLeftMul q x) = q.re`. -/
theorem quatCosAngle_quatLeftMul_eq_re {q x : ℍ[ℝ]} (hq : q.normSq = 1) (hx : x ≠ 0) :
    quatCosAngle x (quatLeftMul q x) = q.re :=
  quatCosAngle_mul_left_eq_re hq hx

/-- For any unit quaternion `q : ℍ[ℝ]` (`q.normSq = 1`) and nonzero `x : ℍ[ℝ]`, the cosine of the
angle between `x` and `x * q` equals `(star q).re`. -/
theorem quatCosAngle_mul_right_eq_re_star {q x : ℍ[ℝ]} (hq : q.normSq = 1) (hx : x ≠ 0) :
    quatCosAngle x (x * q) = (star q).re := by
  have hnx : x.normSq ≠ 0 := normSq_ne_zero.mpr hx
  rw [quatCosAngle_def, map_mul, hq, mul_one, Real.mul_self_sqrt normSq_nonneg,
    re_mul_star_mul_right, mul_div_cancel_left₀ _ hnx]

/-- For any unit quaternion `q : ℍ[ℝ]` (`q.normSq = 1`) and nonzero `x : ℍ[ℝ]`, the cosine of the
angle between `x` and `x * q` equals `q.re`. -/
theorem quatCosAngle_mul_right_eq_re {q x : ℍ[ℝ]} (hq : q.normSq = 1) (hx : x ≠ 0) :
    quatCosAngle x (x * q) = q.re := by
  rw [quatCosAngle_mul_right_eq_re_star hq hx, re_star]

/-- For any unit quaternion `q : ℍ[ℝ]` (`q.normSq = 1`) and nonzero `x : ℍ[ℝ]`,
`quatCosAngle x (quatRightMul q x) = q.re`. -/
theorem quatCosAngle_quatRightMul_eq_re {q x : ℍ[ℝ]} (hq : q.normSq = 1) (hx : x ≠ 0) :
    quatCosAngle x (quatRightMul q x) = q.re :=
  quatCosAngle_mul_right_eq_re hq hx

/-- For any unit pure quaternion `u : ℍ[ℝ]` (`u.IsUnitPure`) and angle `θ : ℝ`, the polar unit
quaternion `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` has reduced norm `1`. -/
theorem normSq_cos_add_sin_smul_real_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u).normSq = 1 := by
  simpa using normSq_smul_cos_add_sin_smul_of_isUnitPure hu 1 θ

/-- For any unit pure quaternion `u : ℍ[ℝ]` (`u.IsUnitPure`) and angle `θ : ℝ`, the scalar part of
`(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` is `Real.cos θ`. -/
theorem re_cos_add_sin_smul_real_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u).re = Real.cos θ :=
  hu.isPure.re_coe_add_smul (Real.cos θ) (Real.sin θ)

/-- For any unit pure quaternion `u : ℍ[ℝ]` (`u.IsUnitPure`) and angle `θ : ℝ`, the conjugate of
`(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` is `(Real.cos θ : ℍ[ℝ]) - Real.sin θ • u`. -/
theorem star_cos_add_sin_smul_real_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) :
    star ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) = (Real.cos θ : ℍ[ℝ]) - Real.sin θ • u :=
  hu.isPure.star_coe_add_smul (Real.cos θ) (Real.sin θ)

/-- For `q = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` with unit pure `u` (`u.IsUnitPure`) and any
nonzero `x : ℍ[ℝ]`, the cosine of the angle between `x` and `q * x` equals `Real.cos θ`. -/
theorem quatCosAngle_cos_add_sin_smul_mul_left_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure)
    (θ : ℝ) {x : ℍ[ℝ]} (hx : x ≠ 0) :
    quatCosAngle x (((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * x) = Real.cos θ := by
  rw [quatCosAngle_mul_left_eq_re (normSq_cos_add_sin_smul_real_of_isUnitPure hu θ) hx,
    re_cos_add_sin_smul_real_of_isUnitPure hu]

/-- For `q = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` with unit pure `u` (`u.IsUnitPure`) and any
nonzero `x : ℍ[ℝ]`, the cosine of the angle between `x` and `x * q` equals `Real.cos θ`. -/
theorem quatCosAngle_cos_add_sin_smul_mul_right_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure)
    (θ : ℝ) {x : ℍ[ℝ]} (hx : x ≠ 0) :
    quatCosAngle x (x * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)) = Real.cos θ := by
  rw [quatCosAngle_mul_right_eq_re (normSq_cos_add_sin_smul_real_of_isUnitPure hu θ) hx,
    re_cos_add_sin_smul_real_of_isUnitPure hu]

/-- For unit pure `u : ℍ[ℝ]`, angle `θ ∈ Set.Icc 0 Real.pi`, and nonzero `x : ℍ[ℝ]`, the
unoriented Euclidean angle between `x` and `((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * x` equals
`θ`. -/
theorem angle_cos_add_sin_smul_mul_left_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) {x : ℍ[ℝ]} (hx : x ≠ 0) :
    InnerProductGeometry.angle x (((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * x) = θ := by
  have hcos :
      Real.cos (InnerProductGeometry.angle x (((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * x)) =
        Real.cos θ := by
    rw [← quatCosAngle_eq_cos_angle]
    exact quatCosAngle_cos_add_sin_smul_mul_left_of_isUnitPure hu θ hx
  exact Real.injOn_cos
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hθ hcos

/-- For unit pure `u : ℍ[ℝ]`, angle `θ ∈ Set.Icc 0 Real.pi`, and nonzero `x : ℍ[ℝ]`, the
unoriented Euclidean angle between `x` and `x * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)` equals
`θ`. -/
theorem angle_cos_add_sin_smul_mul_right_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) Real.pi) {x : ℍ[ℝ]} (hx : x ≠ 0) :
    InnerProductGeometry.angle x (x * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u)) = θ := by
  have hcos :
      Real.cos (InnerProductGeometry.angle x (x * ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u))) =
        Real.cos θ := by
    rw [← quatCosAngle_eq_cos_angle]
    exact quatCosAngle_cos_add_sin_smul_mul_right_of_isUnitPure hu θ hx
  exact Real.injOn_cos
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hθ hcos

/-- For any `q : ℍ[ℝ]` and nonzero `x : ℍ[ℝ]`, `((x * star x) * star q).re / x.normSq =
(star q).re`. -/
theorem re_mul_star_mul_star_div_normSq (q : ℍ[ℝ]) {x : ℍ[ℝ]} (hx : x ≠ 0) :
    ((x * star x) * star q).re / x.normSq = (star q).re := by
  rw [← mul_star_mul_left_eq_mul_star_mul_star, re_mul_star_mul_left,
    mul_div_cancel_left₀ _ (normSq_ne_zero.mpr hx)]

/-- Full equality chain for the angle cosine under left multiplication by
`q = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` with `u.IsUnitPure` and `x ≠ 0`. -/
theorem quatCosAngle_mul_left_chain_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ)
    {x : ℍ[ℝ]} (hx : x ≠ 0) :
    let q : ℍ[ℝ] := (Real.cos θ : ℍ[ℝ]) + Real.sin θ • u
    quatCosAngle x (q * x) =
        (x * star (q * x)).re / (√(x.normSq) * √((q * x).normSq)) ∧
      quatCosAngle x (q * x) = ((x * star x) * star q).re / x.normSq ∧
      quatCosAngle x (q * x) = (star q).re ∧
      quatCosAngle x (q * x) = q.re ∧
      quatCosAngle x (q * x) = Real.cos θ := by
  intro q
  have hq : q.normSq = 1 := normSq_cos_add_sin_smul_real_of_isUnitPure hu θ
  have hstar : quatCosAngle x (q * x) = (star q).re := quatCosAngle_mul_left_eq_re_star hq hx
  refine ⟨quatCosAngle_def x (q * x), ?_, hstar, quatCosAngle_mul_left_eq_re hq hx,
    quatCosAngle_cos_add_sin_smul_mul_left_of_isUnitPure hu θ hx⟩
  rw [hstar, re_mul_star_mul_star_div_normSq q hx]

/-- When `x : ℍ[ℝ]` is a nonzero scalar quaternion (`x.im = 0`, `x ≠ 0`), the quotient
`(x.re * (star x * star q).re) / x.normSq` equals `(star q).re`. -/
theorem re_mul_re_star_mul_star_div_normSq_of_im_eq_zero (q : ℍ[ℝ]) {x : ℍ[ℝ]}
    (hxim : x.im = 0) (hx : x ≠ 0) :
    (x.re * (star x * star q).re) / x.normSq = (star q).re := by
  have hnx : x.normSq ≠ 0 := normSq_ne_zero.mpr hx
  have hstar_x : star x = (x.re : ℍ[ℝ]) := by
    rw [star_eq_coe_re_sub_im, hxim, sub_zero]
  have hnx_eq : x.normSq = x.re * x.re := by
    rw [normSq_eq_re_sq_add_inner_im, hxim, inner_zero_left, add_zero, sq]
  have hnum : x.re * (star x * star q).re = x.normSq * (star q).re := by
    rw [hstar_x, coe_mul_eq_smul, re_smul, smul_eq_mul, ← mul_assoc, hnx_eq]
  rw [hnum, mul_div_cancel_left₀ _ hnx]

/-- At `q = 1` and `x = basisI ℝ`, the angle cosine `quatCosAngle (basisI ℝ) (1 * basisI ℝ)`
equals `1`. -/
theorem quatCosAngle_basisI_one_mul :
    quatCosAngle (basisI ℝ) ((1 : ℍ[ℝ]) * basisI ℝ) = 1 := by
  rw [one_mul]
  exact quatCosAngle_self isUnitPure_basisI.ne_zero

/-- At `q = 1` and `x = basisI ℝ`, the quotient `(x.re * (star x * star q).re) / x.normSq`
evaluates to `0`. -/
theorem re_basisI_mul_re_star_div_normSq_eq_zero :
    ((basisI ℝ).re * (star (basisI ℝ) * star (1 : ℍ[ℝ])).re) / (basisI ℝ).normSq = 0 := by
  simp

/-- Witness that `quatCosAngle x (q * x)` and `(x.re * (star x * star q).re) / x.normSq` differ
at the unit quaternion `q = 1` and nonzero pure quaternion `x = basisI ℝ`. -/
theorem quatCosAngle_basisI_one_mul_ne_re_mul_re_star_div_normSq :
    quatCosAngle (basisI ℝ) ((1 : ℍ[ℝ]) * basisI ℝ) ≠
      ((basisI ℝ).re * (star (basisI ℝ) * star (1 : ℍ[ℝ])).re) / (basisI ℝ).normSq := by
  rw [quatCosAngle_basisI_one_mul, re_basisI_mul_re_star_div_normSq_eq_zero]
  exact one_ne_zero

end LeftRightMulAndAngle

/-! ### 2. Plane decomposition, orthogonality, and invariance under left multiplication -/

section LeftMulPlaneDecomposition

/-- Decomposition of `((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * x` in the plane spanned by `x` and
`u * x`. -/
theorem cos_add_sin_smul_mul (u : ℍ[ℝ]) (θ : ℝ) (x : ℍ[ℝ]) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * x =
      Real.cos θ • x + Real.sin θ • (u * x) := by
  rw [add_mul, coe_mul_eq_smul, Algebra.smul_mul_assoc]

/-- Action of `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` on `u * x` for a unit pure quaternion
`u : ℍ[ℝ]` (`u.IsUnitPure`). -/
theorem cos_add_sin_smul_mul_mul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) (x : ℍ[ℝ]) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * (u * x) =
      Real.cos θ • (u * x) - Real.sin θ • x := by
  have hu_mul : u * (u * x) = -x := by
    rw [← mul_assoc, ← sq, hu.sq_eq_neg_one, neg_one_mul]
  rw [cos_add_sin_smul_mul, hu_mul, smul_neg, sub_eq_add_neg]

/-- For any pure quaternion `u : ℍ[ℝ]` (`u.IsPure`) and `x : ℍ[ℝ]`,
`x * star (u * x) = -(x * star x * u)`. -/
theorem mul_star_mul_left_of_isPure {u : ℍ[ℝ]} (hu : u.IsPure) (x : ℍ[ℝ]) :
    x * star (u * x) = -(x * star x * u) := by
  rw [star_mul, hu.star_eq_neg, mul_neg, mul_neg, ← mul_assoc]

/-- For any pure quaternion `u : ℍ[ℝ]` (`u.IsPure`) and `x : ℍ[ℝ]`,
`(x * star (u * x)).re = -x.normSq * u.re`. -/
theorem re_mul_star_mul_left_eq_neg_normSq_mul_re_of_isPure {u : ℍ[ℝ]} (hu : u.IsPure)
    (x : ℍ[ℝ]) :
    (x * star (u * x)).re = -x.normSq * u.re := by
  rw [mul_star_mul_left_of_isPure hu, self_mul_star, coe_mul_eq_smul, re_neg, re_smul,
    smul_eq_mul, neg_mul]

/-- For any pure quaternion `u : ℍ[ℝ]` (`u.IsPure`) and `x : ℍ[ℝ]`, `(x * star (u * x)).re = 0`. -/
theorem re_mul_star_mul_left_of_isPure {u : ℍ[ℝ]} (hu : u.IsPure) (x : ℍ[ℝ]) :
    (x * star (u * x)).re = 0 := by
  rw [re_mul_star_mul_left_eq_neg_normSq_mul_re_of_isPure hu, hu.re_eq_zero, mul_zero]

/-- For any pure quaternion `u : ℍ[ℝ]` (`u.IsPure`) and `x : ℍ[ℝ]`, `x` is orthogonal to `u * x`
(`IsQuatOrthogonal x (u * x)`). -/
theorem isQuatOrthogonal_mul_left_of_isPure {u : ℍ[ℝ]} (hu : u.IsPure) (x : ℍ[ℝ]) :
    IsQuatOrthogonal x (u * x) :=
  isQuatOrthogonal_iff.mpr (re_mul_star_mul_left_of_isPure hu x)

/-- For any unit pure quaternion `u : ℍ[ℝ]` (`u.IsUnitPure`) and `x : ℍ[ℝ]`, `x` is orthogonal to
`u * x` (`IsQuatOrthogonal x (u * x)`). -/
theorem isQuatOrthogonal_mul_left_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (x : ℍ[ℝ]) :
    IsQuatOrthogonal x (u * x) :=
  isQuatOrthogonal_mul_left_of_isPure hu.isPure x

/-- Counterclockwise rotation by angle `θ` on linear combinations `a • x + b • (u * x)` in the
plane `(x, u * x)` under left multiplication by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` for unit
pure `u`. -/
theorem cos_add_sin_smul_mul_plane_comb_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure)
    (θ a b : ℝ) (x : ℍ[ℝ]) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * (a • x + b • (u * x)) =
      (a * Real.cos θ - b * Real.sin θ) • x +
        (a * Real.sin θ + b * Real.cos θ) • (u * x) := by
  rw [mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, cos_add_sin_smul_mul,
    cos_add_sin_smul_mul_mul_of_isUnitPure hu]
  module

/-- Invariance of the plane `Submodule.span ℝ ({x, u * x} : Set ℍ[ℝ])` under `quatLeftMul` by
`(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` for unit pure `u`. -/
theorem quatLeftMul_mem_span_pair_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ) (x : ℍ[ℝ])
    {y : ℍ[ℝ]} (hy : y ∈ Submodule.span ℝ ({x, u * x} : Set ℍ[ℝ])) :
    quatLeftMul ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) y ∈
      Submodule.span ℝ ({x, u * x} : Set ℍ[ℝ]) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hy
  rw [quatLeftMul_apply, cos_add_sin_smul_mul_plane_comb_of_isUnitPure hu]
  exact Submodule.mem_span_pair.mpr ⟨a * Real.cos θ - b * Real.sin θ,
    a * Real.sin θ + b * Real.cos θ, rfl⟩

/-- Counterclockwise rotation by angle `θ` in the slice plane spanned by `1` and `u` under left
multiplication by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` for unit pure `u`. -/
theorem cos_add_sin_smul_mul_one_add_smul_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure)
    (θ a b : ℝ) :
    ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) * (a • (1 : ℍ[ℝ]) + b • u) =
      (a * Real.cos θ - b * Real.sin θ) • (1 : ℍ[ℝ]) +
        (a * Real.sin θ + b * Real.cos θ) • u := by
  simpa only [mul_one] using cos_add_sin_smul_mul_plane_comb_of_isUnitPure hu θ a b 1

/-- Invariance of the slice plane `Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ])` under
`quatLeftMul` by `(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u` for unit pure `u`. -/
theorem quatLeftMul_mem_span_one_unitPure_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ)
    {y : ℍ[ℝ]} (hy : y ∈ Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ])) :
    quatLeftMul ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) y ∈
      Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ]) := by
  simpa only [mul_one] using
    quatLeftMul_mem_span_pair_of_isUnitPure hu θ 1 (by simpa only [mul_one] using hy)

/-- The carrier of the complex-slice subalgebra `sliceSubalgebra u hu` coincides with the real
two-plane `Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ])`. -/
theorem coe_sliceSubalgebra_eq_span_one_unitPure (u : ℍ[ℝ]) (hu : u.IsUnitPure) :
    (sliceSubalgebra u hu : Set ℍ[ℝ]) =
      (Submodule.span ℝ ({(1 : ℍ[ℝ]), u} : Set ℍ[ℝ]) : Set ℍ[ℝ]) := by
  ext y
  rw [SetLike.mem_coe, mem_sliceSubalgebra_iff hu, SetLike.mem_coe, Submodule.mem_span_pair]
  have h1 (a : ℝ) : a • (1 : ℍ[ℝ]) = (a : ℍ[ℝ]) := by rw [← coe_one, smul_coe, mul_one]
  exact ⟨fun ⟨a, b, hy⟩ ↦ ⟨a, b, by rw [h1, hy]⟩, fun ⟨a, b, hy⟩ ↦ ⟨a, b, by rw [← h1, hy]⟩⟩

/-- Invariance of the complex-slice subalgebra `sliceSubalgebra u hu` under `quatLeftMul` by
`(Real.cos θ : ℍ[ℝ]) + Real.sin θ • u`. -/
theorem quatLeftMul_mem_sliceSubalgebra_of_isUnitPure {u : ℍ[ℝ]} (hu : u.IsUnitPure) (θ : ℝ)
    {y : ℍ[ℝ]} (hy : y ∈ sliceSubalgebra u hu) :
    quatLeftMul ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • u) y ∈ sliceSubalgebra u hu := by
  rw [← SetLike.mem_coe, coe_sliceSubalgebra_eq_span_one_unitPure u hu] at hy ⊢
  exact quatLeftMul_mem_span_one_unitPure_of_isUnitPure hu θ hy

end LeftMulPlaneDecomposition

end Papers.arxiv_2111_05640

end
