module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Francesco Devoti, Vincenzo
   Sciancalepore, Xavier Costa-Pérez, "RISe of Flight: RIS-Empowered UAV Communications for
   Robust and Reliable Air-to-Ground Networks", arXiv:2105.03636 (v1),
   https://arxiv.org/abs/2105.03636. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Dimensional UAV-RIS Geometry: Coordinates, Path Loss, and Euler Rotations

This module formalizes the three-dimensional spherical and planar coordinate maps,
BS-RIS and RIS-target link distances and path-loss gains, Euler $\mathrm{SO}(3)$ rotation
matrices, RIS element positions, and canonical RIS-relative spherical angles for
`arXiv:2105.03636v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_03636.sphericalVec`, `Papers.arxiv_2105_03636.exists_sphericalVec_eq`,
  `Papers.arxiv_2105_03636.relElevation`, `Papers.arxiv_2105_03636.relAzimuth`:
  three-dimensional spherical coordinate parameterization, existence of elevation-azimuth
  coordinates for every point in $\mathbb{R}^3$, and canonical RIS-relative spherical angles.
- `Papers.arxiv_2105_03636.planarProj`, `Papers.arxiv_2105_03636.planarEmbed`,
  `Papers.arxiv_2105_03636.planarProjMatrix`: projection onto and embedding of the local
  $(x, y)$ RIS surface plane.
- `Papers.arxiv_2105_03636.d1`, `Papers.arxiv_2105_03636.d2`,
  `Papers.arxiv_2105_03636.pathLength`, `Papers.arxiv_2105_03636.beta1`,
  `Papers.arxiv_2105_03636.beta2`: link distances, cascaded path length, and path-loss channel
  power gains.
- `Papers.arxiv_2105_03636.rotX`, `Papers.arxiv_2105_03636.rotY`,
  `Papers.arxiv_2105_03636.rotZ`, `Papers.arxiv_2105_03636.rotMatrix`,
  `Papers.arxiv_2105_03636.risElementPos`: elementary axis rotations, composite Euler rotation
  matrix in $\mathrm{SO}(3)$, and absolute RIS element positions with isometric spacing invariance.

## Source correspondence

- Section III (``, `main.tex` lines 205–268, Fig. 2 `geometry_DRIS.png`,
  `\eqref{eq:d_1}`–`\eqref{eq:ris_elem_pos}`): 3D spherical and planar coordinate maps,
  RIS-relative elevation and azimuth (`relElevation`, `relAzimuth`), link distances $d_1, d_2, d$,
  free-space path-loss power gains $\beta_1, \beta_2$, Euler $\mathrm{SO}(3)$ rotation matrices
  $\boldsymbol{R}_x, \boldsymbol{R}_y, \boldsymbol{R}_z, \boldsymbol{R}(\boldsymbol{r})$, and
  absolute RIS element positions $\boldsymbol{c}_i$.

## Formalization Notes

- **Section III (`main.tex` line 207 of `arXiv:2105.03636v1`)**: Printed prose writes
  $\|\boldsymbol{w}\|$ in place of the RIS-to-target displacement vector
  $\boldsymbol{w} - \boldsymbol{q}$ depicted in Fig. 2 (`geometry_DRIS.png`). `relElevation` and
  `relAzimuth` formalize the RIS-relative spherical coordinates satisfying
  $\boldsymbol{w} - \boldsymbol{q} = \mathrm{sphericalVec}(\|\boldsymbol{w} - \boldsymbol{q}\|,
  \theta_T, \phi_T)$ (`sub_eq_sphericalVec_relElevation_relAzimuth`).
-/

public section

namespace Papers.arxiv_2105_03636

noncomputable section

open scoped Matrix ComplexConjugate

/-! ### 1. Three-dimensional spherical and planar RIS coordinates -/

section Coordinates

/-- Three-dimensional Euclidean vector parameterized by radial norm `r`, elevation angle `θ`,
and azimuth angle `φ`, with Cartesian components
$(r \cos\theta \cos\phi, r \cos\theta \sin\phi, r \sin\theta)$. -/
def sphericalVec (r θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ, r * Real.sin θ]

/-- Unfolding identity for `sphericalVec`. -/
theorem sphericalVec_def (r θ φ : ℝ) :
    sphericalVec r θ φ =
      WithLp.toLp 2 ![r * Real.cos θ * Real.cos φ, r * Real.cos θ * Real.sin φ, r * Real.sin θ] :=
  by rfl

@[simp]
theorem sphericalVec_apply_zero (r θ φ : ℝ) :
    sphericalVec r θ φ 0 = r * Real.cos θ * Real.cos φ := by rfl

@[simp]
theorem sphericalVec_apply_one (r θ φ : ℝ) :
    sphericalVec r θ φ 1 = r * Real.cos θ * Real.sin φ := by rfl

@[simp]
theorem sphericalVec_apply_two (r θ φ : ℝ) :
    sphericalVec r θ φ 2 = r * Real.sin θ := by rfl

@[simp]
theorem sphericalVec_zero_left (θ φ : ℝ) : sphericalVec 0 θ φ = 0 := by
  ext i
  fin_cases i <;> simp

/-- Scalar multiplication scales the radial parameter of `sphericalVec`. -/
theorem smul_sphericalVec (c r θ φ : ℝ) :
    c • sphericalVec r θ φ = sphericalVec (c * r) θ φ := by
  ext i
  fin_cases i <;> simp [mul_assoc]

/-- The squared Euclidean norm of `sphericalVec r θ φ` equals `r ^ 2`. -/
theorem norm_sphericalVec_sq (r θ φ : ℝ) : ‖sphericalVec r θ φ‖ ^ 2 = r ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [sphericalVec_apply_zero, sphericalVec_apply_one, sphericalVec_apply_two]
  have hφ : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hθ : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  calc
    (r * Real.cos θ * Real.cos φ) ^ 2 + (r * Real.cos θ * Real.sin φ) ^ 2 +
        (r * Real.sin θ) ^ 2
      = r ^ 2 * (Real.cos θ ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + Real.sin θ ^ 2) := by ring
    _ = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by rw [hφ, mul_one]
    _ = r ^ 2 := by rw [hθ, mul_one]

/-- The Euclidean norm of `sphericalVec r θ φ` equals `|r|`. -/
theorem norm_sphericalVec_eq_abs (r θ φ : ℝ) : ‖sphericalVec r θ φ‖ = |r| := by
  have hsq : ‖sphericalVec r θ φ‖ ^ 2 = |r| ^ 2 := by rw [sq_abs, norm_sphericalVec_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg r)).mp hsq

/-- For nonnegative radial coordinate `r`, the Euclidean norm of `sphericalVec r θ φ` is `r`. -/
theorem norm_sphericalVec {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) : ‖sphericalVec r θ φ‖ = r := by
  rw [norm_sphericalVec_eq_abs, abs_of_nonneg hr]

/-- `sphericalVec r θ φ` is nonzero whenever `r ≠ 0`. -/
theorem sphericalVec_ne_zero {r : ℝ} (hr : r ≠ 0) (θ φ : ℝ) : sphericalVec r θ φ ≠ 0 := by
  intro h
  have hnorm : ‖sphericalVec r θ φ‖ = 0 := by rw [h, norm_zero]
  rw [norm_sphericalVec_eq_abs, abs_eq_zero] at hnorm
  exact hr hnorm

/-- Every nonzero point `v` in three-dimensional Euclidean space equals
`sphericalVec ‖v‖ (Real.arcsin (v 2 / ‖v‖)) (Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I))`. -/
theorem sphericalVec_arcsin_arg_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    v =
      sphericalVec ‖v‖ (Real.arcsin (v 2 / ‖v‖))
        (Complex.arg ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) := by
  have hr_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hr_ne : ‖v‖ ≠ 0 := hr_pos.ne'
  have hv_sq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hv2_le : |v 2| ≤ ‖v‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr_pos.le, sq_abs]
    linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have hdiv_mem : v 2 / ‖v‖ ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hr_pos]
    exact (div_le_one hr_pos).mpr hv2_le
  let θ : ℝ := Real.arcsin (v 2 / ‖v‖)
  let z : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  let φ : ℝ := Complex.arg z
  have hsinθ : ‖v‖ * Real.sin θ = v 2 := by
    rw [Real.sin_arcsin hdiv_mem.1 hdiv_mem.2]
    exact mul_div_cancel₀ (v 2) hr_ne
  have hre : z.re = v 0 := by simp [z]
  have him : z.im = v 1 := by simp [z]
  have hnorm_z_sq : ‖z‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    ring
  have hcosθ : ‖v‖ * Real.cos θ = ‖z‖ := by
    rw [Real.cos_arcsin]
    have h1 : 1 - (v 2 / ‖v‖) ^ 2 = ‖z‖ ^ 2 / ‖v‖ ^ 2 := by
      field_simp [hr_ne]
      linarith [hv_sq, hnorm_z_sq]
    rw [h1, Real.sqrt_div (sq_nonneg ‖z‖), Real.sqrt_sq (norm_nonneg z),
      Real.sqrt_sq hr_pos.le, mul_div_cancel₀ ‖z‖ hr_ne]
  ext i
  fin_cases i
  · change v 0 = sphericalVec ‖v‖ θ φ 0
    rw [sphericalVec_apply_zero, hcosθ, ← hre]
    exact (Complex.norm_mul_cos_arg z).symm
  · change v 1 = sphericalVec ‖v‖ θ φ 1
    rw [sphericalVec_apply_one, hcosθ, ← him]
    exact (Complex.norm_mul_sin_arg z).symm
  · change v 2 = sphericalVec ‖v‖ θ φ 2
    rw [sphericalVec_apply_two, hsinθ]

/-- Every point `q` in three-dimensional Euclidean space admits spherical elevation angle
`θ ∈ [-π / 2, π / 2]` and azimuth angle `φ` such that `q = sphericalVec ‖q‖ θ φ`. -/
theorem exists_sphericalVec_eq (q : EuclideanSpace ℝ (Fin 3)) :
    ∃ θ φ : ℝ, θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) ∧ q = sphericalVec ‖q‖ θ φ := by
  by_cases hq : q = 0
  · refine ⟨0, 0, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp [hq]
  · refine ⟨Real.arcsin (q 2 / ‖q‖), Complex.arg ((q 0 : ℂ) + (q 1 : ℂ) * Complex.I), ?_,
      sphericalVec_arcsin_arg_eq hq⟩
    exact ⟨by simpa [neg_div] using Real.neg_pi_div_two_le_arcsin (q 2 / ‖q‖),
      Real.arcsin_le_pi_div_two (q 2 / ‖q‖)⟩

/-- Canonical elevation angle $\theta_T(\boldsymbol{q}, \boldsymbol{w})$ of the relative vector
$\boldsymbol{w} - \boldsymbol{q}$ from the RIS center $\boldsymbol{q}$ to a target point
$\boldsymbol{w}$. -/
def relElevation (q w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.arcsin ((w 2 - q 2) / ‖w - q‖)

/-- Unfolding identity for `relElevation`. -/
theorem relElevation_def (q w : EuclideanSpace ℝ (Fin 3)) :
    relElevation q w = Real.arcsin ((w 2 - q 2) / ‖w - q‖) := by rfl

/-- Canonical azimuth angle $\phi_T(\boldsymbol{q}, \boldsymbol{w})$ of the relative vector
$\boldsymbol{w} - \boldsymbol{q}$ from the RIS center $\boldsymbol{q}$ to a target point
$\boldsymbol{w}$. -/
def relAzimuth (q w : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg (((w 0 - q 0 : ℝ) : ℂ) + ((w 1 - q 1 : ℝ) : ℂ) * Complex.I)

/-- Unfolding identity for `relAzimuth`. -/
theorem relAzimuth_def (q w : EuclideanSpace ℝ (Fin 3)) :
    relAzimuth q w =
      Complex.arg (((w 0 - q 0 : ℝ) : ℂ) + ((w 1 - q 1 : ℝ) : ℂ) * Complex.I) := by rfl

/-- The canonical relative elevation angle `relElevation q w` always lies in
$[-\pi / 2, \pi / 2]$. -/
theorem relElevation_mem_Icc (q w : EuclideanSpace ℝ (Fin 3)) :
    relElevation q w ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := by
  rw [relElevation_def]
  exact ⟨by simpa [neg_div] using Real.neg_pi_div_two_le_arcsin ((w 2 - q 2) / ‖w - q‖),
    Real.arcsin_le_pi_div_two ((w 2 - q 2) / ‖w - q‖)⟩

/-- Spherical coordinate representation of the RIS-to-target displacement vector
$\boldsymbol{w} - \boldsymbol{q}$ for distinct $\boldsymbol{q} \neq \boldsymbol{w}$. -/
theorem sub_eq_sphericalVec_relElevation_relAzimuth {q w : EuclideanSpace ℝ (Fin 3)}
    (hqw : q ≠ w) :
    w - q = sphericalVec ‖w - q‖ (relElevation q w) (relAzimuth q w) := by
  have hv : w - q ≠ 0 := sub_ne_zero.mpr hqw.symm
  simpa [relElevation_def, relAzimuth_def] using sphericalVec_arcsin_arg_eq hv

/-- Spherical coordinate representation of a target point
$\boldsymbol{w} = \boldsymbol{q} + \mathrm{sphericalVec}(\|\boldsymbol{w} - \boldsymbol{q}\|,
\theta_T(\boldsymbol{q}, \boldsymbol{w}), \phi_T(\boldsymbol{q}, \boldsymbol{w}))$ for
distinct $\boldsymbol{q} \neq \boldsymbol{w}$. -/
theorem eq_add_sphericalVec_relElevation_relAzimuth {q w : EuclideanSpace ℝ (Fin 3)}
    (hqw : q ≠ w) :
    w = q + sphericalVec ‖w - q‖ (relElevation q w) (relAzimuth q w) := by
  rw [← sub_eq_sphericalVec_relElevation_relAzimuth hqw]
  exact (add_sub_cancel q w).symm

/-- For fixed RIS center $\boldsymbol{q}$, the canonical relative elevation angle
$\boldsymbol{w} \mapsto \theta_T(\boldsymbol{q}, \boldsymbol{w})$ is continuous away from
$\boldsymbol{q}$. -/
theorem continuousOn_relElevation {q : EuclideanSpace ℝ (Fin 3)} :
    ContinuousOn (relElevation q) {w | q ≠ w} := by
  have hsub : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w - q) :=
    continuous_id.sub continuous_const
  have hnum : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 2 - q 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp hsub
  have hden : Continuous (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w - q‖) :=
    continuous_norm.comp hsub
  have hdiv : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w 2 - q 2) / ‖w - q‖)
      {w | q ≠ w} :=
    hnum.continuousOn.div hden.continuousOn fun w hw ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw.symm)
  have hfun : relElevation q = Real.arcsin ∘ fun w ↦ (w 2 - q 2) / ‖w - q‖ :=
    funext fun _ ↦ rfl
  rw [hfun]
  exact Real.continuous_arcsin.comp_continuousOn hdiv

/-- Planar coordinate projection mapping a relative 3D RIS coordinate vector
$\boldsymbol{c}^{(\Omega)}_i = [x_i, y_i, z_i]^{\mathrm{T}}$ to its $(x, y)$-plane coordinates
$\overline{\boldsymbol{c}}^{(\Omega)}_i = [x_i, y_i]^{\mathrm{T}}$. -/
def planarProj (c : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c 0, c 1]

/-- Unfolding identity for `planarProj`. -/
theorem planarProj_def (c : EuclideanSpace ℝ (Fin 3)) :
    planarProj c = WithLp.toLp 2 ![c 0, c 1] := by rfl

@[simp]
theorem planarProj_apply_zero (c : EuclideanSpace ℝ (Fin 3)) : planarProj c 0 = c 0 := by rfl

@[simp]
theorem planarProj_apply_one (c : EuclideanSpace ℝ (Fin 3)) : planarProj c 1 = c 1 := by rfl

/-- Isometric embedding of planar $(x, y)$ RIS element coordinates into 3D space with $z = 0$. -/
def planarEmbed (c : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![c 0, c 1, 0]

/-- Unfolding identity for `planarEmbed`. -/
theorem planarEmbed_def (c : EuclideanSpace ℝ (Fin 2)) :
    planarEmbed c = WithLp.toLp 2 ![c 0, c 1, 0] := by rfl

@[simp]
theorem planarEmbed_apply_zero (c : EuclideanSpace ℝ (Fin 2)) : planarEmbed c 0 = c 0 := by rfl

@[simp]
theorem planarEmbed_apply_one (c : EuclideanSpace ℝ (Fin 2)) : planarEmbed c 1 = c 1 := by rfl

@[simp]
theorem planarEmbed_apply_two (c : EuclideanSpace ℝ (Fin 2)) : planarEmbed c 2 = 0 := by rfl

@[simp]
theorem planarProj_planarEmbed (c : EuclideanSpace ℝ (Fin 2)) :
    planarProj (planarEmbed c) = c := by
  ext i
  fin_cases i <;> rfl

@[simp]
theorem norm_planarEmbed (c : EuclideanSpace ℝ (Fin 2)) : ‖planarEmbed c‖ = ‖c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp

/-- Projecting onto the $(x, y)$-plane does not increase the Euclidean norm. -/
theorem norm_planarProj_le (c : EuclideanSpace ℝ (Fin 3)) : ‖planarProj c‖ ≤ ‖c‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [planarProj_apply_zero, planarProj_apply_one]
  linarith [sq_nonneg (c 2)]

/-- The $3 \times 3$ block projection matrix $\mathrm{diag}(1, 1, 0) =
\begin{bmatrix} \boldsymbol{I}_2 & \boldsymbol{0} \\ \boldsymbol{0}^{\mathrm{T}} & 0 \end{bmatrix}$
isolating the $(x, y)$ surface coordinates of a relative RIS element vector. -/
def planarProjMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]]

/-- Unfolding identity for `planarProjMatrix`. -/
theorem planarProjMatrix_def :
    planarProjMatrix = Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 0]] := by rfl

@[simp]
theorem planarProjMatrix_transpose : planarProjMatrixᵀ = planarProjMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

@[simp]
theorem planarProjMatrix_mul_self : planarProjMatrix * planarProjMatrix = planarProjMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [planarProjMatrix, Matrix.mul_apply, Fin.sum_univ_three]

/-- Multiplying a 3D relative coordinate vector by `planarProjMatrix` projects onto the first two
coordinates and embeds back with zero $z$-component. -/
theorem planarProjMatrix_mulVec (c : EuclideanSpace ℝ (Fin 3)) :
    (WithLp.toLp 2 (planarProjMatrix *ᵥ c.ofLp) : EuclideanSpace ℝ (Fin 3)) =
      planarEmbed (planarProj c) := by
  ext i
  fin_cases i <;> simp [planarProjMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end Coordinates

/-! ### 2. Link distances, cascaded path length, and channel power gains -/

section DistancesAndPathLoss

/-- Euclidean distance $d_1(\boldsymbol{q}) = \|\boldsymbol{q}\|$ between the base station at the
origin and the RIS center $\boldsymbol{q}$. -/
def d1 (q : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖q‖

/-- Unfolding identity for `d1`. -/
theorem d1_def (q : EuclideanSpace ℝ (Fin 3)) : d1 q = ‖q‖ := by rfl

@[simp]
theorem d1_zero : d1 0 = 0 := by simp [d1]

theorem d1_nonneg (q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ d1 q := by exact norm_nonneg q

theorem d1_pos {q : EuclideanSpace ℝ (Fin 3)} (hq : q ≠ 0) : 0 < d1 q := by
  exact norm_pos_iff.mpr hq

theorem d1_sphericalVec {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) : d1 (sphericalVec r θ φ) = r := by
  exact norm_sphericalVec hr θ φ

/-- Euclidean distance $d_2(\boldsymbol{q}, \boldsymbol{w}) = \|\boldsymbol{q} - \boldsymbol{w}\|$
between the RIS center $\boldsymbol{q}$ and a ground target point $\boldsymbol{w}$. -/
def d2 (q w : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖q - w‖

/-- Unfolding identity for `d2`. -/
theorem d2_def (q w : EuclideanSpace ℝ (Fin 3)) : d2 q w = ‖q - w‖ := by rfl

@[simp]
theorem d2_self (q : EuclideanSpace ℝ (Fin 3)) : d2 q q = 0 := by simp [d2]

theorem d2_comm (q w : EuclideanSpace ℝ (Fin 3)) : d2 q w = d2 w q := by exact norm_sub_rev q w

theorem d2_nonneg (q w : EuclideanSpace ℝ (Fin 3)) : 0 ≤ d2 q w := by exact norm_nonneg (q - w)

theorem d2_pos {q w : EuclideanSpace ℝ (Fin 3)} (hqw : q ≠ w) : 0 < d2 q w := by
  exact norm_pos_iff.mpr (sub_ne_zero.mpr hqw)

/-- Overall BS-RIS-target communication path length
$d(\boldsymbol{q}, \boldsymbol{w}) = d_1(\boldsymbol{q}) + d_2(\boldsymbol{q}, \boldsymbol{w})$. -/
def pathLength (q w : EuclideanSpace ℝ (Fin 3)) : ℝ := d1 q + d2 q w

/-- Unfolding identity for `pathLength`. -/
theorem pathLength_def (q w : EuclideanSpace ℝ (Fin 3)) : pathLength q w = d1 q + d2 q w := by rfl

theorem pathLength_nonneg (q w : EuclideanSpace ℝ (Fin 3)) : 0 ≤ pathLength q w := by
  exact add_nonneg (d1_nonneg q) (d2_nonneg q w)

/-- By the triangle inequality, the direct BS-to-target distance $\|\boldsymbol{w}\|$ never exceeds
the cascaded reflected path length $d(\boldsymbol{q}, \boldsymbol{w})$. -/
theorem norm_le_pathLength (q w : EuclideanSpace ℝ (Fin 3)) : ‖w‖ ≤ pathLength q w := by
  calc
    ‖w‖ = ‖q - (q - w)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖q‖ + ‖q - w‖ := norm_sub_le q (q - w)
    _ = pathLength q w := rfl

/-- Line-of-sight channel power gain $\beta_1(\boldsymbol{q}) = \beta_0 / d_1^2(\boldsymbol{q})$
from the BS to the RIS, given reference channel power gain $\beta_0$. -/
def beta1 (β₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ := β₀ / d1 q ^ 2

/-- Unfolding identity for `beta1`. -/
theorem beta1_def (β₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : beta1 β₀ q = β₀ / d1 q ^ 2 := by rfl

/-- Norm formulation $\beta_1(\boldsymbol{q}) = \beta_0 / \|\boldsymbol{q}\|^2$. -/
theorem beta1_eq (β₀ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : beta1 β₀ q = β₀ / ‖q‖ ^ 2 := by rfl

theorem beta1_nonneg {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (q : EuclideanSpace ℝ (Fin 3)) : 0 ≤ beta1 β₀ q := by
  exact div_nonneg hβ₀ (sq_nonneg _)

/-- Strict positivity of the BS-RIS channel power gain for $\beta_0 > 0$ and
$\boldsymbol{q} \neq 0$. -/
theorem beta1_pos {β₀ : ℝ} {q : EuclideanSpace ℝ (Fin 3)} (hβ₀ : 0 < β₀) (hq : q ≠ 0) :
    0 < beta1 β₀ q := by
  exact div_pos hβ₀ (sq_pos_of_pos (d1_pos hq))

/-- Channel power gain $\beta_2(\boldsymbol{q}, \boldsymbol{w}) =
\beta_0 / d_2^2(\boldsymbol{q}, \boldsymbol{w})$ between the RIS and target point
$\boldsymbol{w}$. -/
def beta2 (β₀ : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) : ℝ := β₀ / d2 q w ^ 2

/-- Unfolding identity for `beta2`. -/
theorem beta2_def (β₀ : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) : beta2 β₀ q w = β₀ / d2 q w ^ 2 :=
  by rfl

/-- Norm formulation
$\beta_2(\boldsymbol{q}, \boldsymbol{w}) = \beta_0 / \|\boldsymbol{q} - \boldsymbol{w}\|^2$. -/
theorem beta2_eq (β₀ : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) : beta2 β₀ q w = β₀ / ‖q - w‖ ^ 2 :=
  by rfl

theorem beta2_comm (β₀ : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) : beta2 β₀ q w = beta2 β₀ w q := by
  rw [beta2_def, beta2_def, d2_comm]

theorem beta2_nonneg {β₀ : ℝ} (hβ₀ : 0 ≤ β₀) (q w : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ beta2 β₀ q w := by
  exact div_nonneg hβ₀ (sq_nonneg _)

/-- Strict positivity of the RIS-target channel power gain for $\beta_0 > 0$ and
$\boldsymbol{q} \neq \boldsymbol{w}$. -/
theorem beta2_pos {β₀ : ℝ} {q w : EuclideanSpace ℝ (Fin 3)} (hβ₀ : 0 < β₀) (hqw : q ≠ w) :
    0 < beta2 β₀ q w := by
  exact div_pos hβ₀ (sq_pos_of_pos (d2_pos hqw))

/-- Product of the cascaded BS-RIS and RIS-target path-loss gains. -/
theorem beta1_mul_beta2 (β₀ : ℝ) (q w : EuclideanSpace ℝ (Fin 3)) :
    beta1 β₀ q * beta2 β₀ q w = β₀ ^ 2 / (‖q‖ ^ 2 * ‖q - w‖ ^ 2) := by
  rw [beta1_eq, beta2_eq, div_mul_div_comm, sq β₀]

end DistancesAndPathLoss

/-! ### 3. Three-dimensional Euler rotation matrices and RIS element positions -/

section Rotations

/-- Elementary rotation matrix $\boldsymbol{R}_x(\psi_x)$ about the $x$-axis (roll). -/
def rotX (ψx : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0], ![0, Real.cos ψx, -Real.sin ψx], ![0, Real.sin ψx, Real.cos ψx]]

/-- Unfolding identity for `rotX`. -/
theorem rotX_def (ψx : ℝ) :
    rotX ψx =
      Matrix.of ![![1, 0, 0], ![0, Real.cos ψx, -Real.sin ψx], ![0, Real.sin ψx, Real.cos ψx]] :=
  by rfl

/-- Elementary rotation matrix $\boldsymbol{R}_y(\psi_y)$ about the $y$-axis (pitch). -/
def rotY (ψy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos ψy, 0, Real.sin ψy], ![0, 1, 0], ![-Real.sin ψy, 0, Real.cos ψy]]

/-- Unfolding identity for `rotY`. -/
theorem rotY_def (ψy : ℝ) :
    rotY ψy =
      Matrix.of ![![Real.cos ψy, 0, Real.sin ψy], ![0, 1, 0], ![-Real.sin ψy, 0, Real.cos ψy]] :=
  by rfl

/-- Elementary rotation matrix $\boldsymbol{R}_z(\psi_z)$ about the $z$-axis (yaw). -/
def rotZ (ψz : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![Real.cos ψz, -Real.sin ψz, 0], ![Real.sin ψz, Real.cos ψz, 0], ![0, 0, 1]]

/-- Unfolding identity for `rotZ`. -/
theorem rotZ_def (ψz : ℝ) :
    rotZ ψz =
      Matrix.of ![![Real.cos ψz, -Real.sin ψz, 0], ![Real.sin ψz, Real.cos ψz, 0], ![0, 0, 1]] :=
  by rfl

/-- Composite 3D rotation matrix
$\boldsymbol{R}(\boldsymbol{r}) = \boldsymbol{R}_x(\psi_x)\boldsymbol{R}_y(\psi_y)
\boldsymbol{R}_z(\psi_z)$ for angular perturbation vector
$\boldsymbol{r} = [\psi_x, \psi_y, \psi_z]^{\mathrm{T}}$. -/
def rotMatrix (r : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rotX (r 0) * rotY (r 1) * rotZ (r 2)

/-- Unfolding identity for `rotMatrix`. -/
theorem rotMatrix_def (r : Fin 3 → ℝ) : rotMatrix r = rotX (r 0) * rotY (r 1) * rotZ (r 2) :=
  by rfl

@[simp]
theorem rotX_zero : rotX 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX]

@[simp]
theorem rotY_zero : rotY 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotY]

@[simp]
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ]

@[simp]
theorem rotMatrix_zero : rotMatrix 0 = 1 := by simp [rotMatrix]

theorem rotX_transpose (ψx : ℝ) : (rotX ψx)ᵀ = rotX (-ψx) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX]

theorem rotY_transpose (ψy : ℝ) : (rotY ψy)ᵀ = rotY (-ψy) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotY]

theorem rotZ_transpose (ψz : ℝ) : (rotZ ψz)ᵀ = rotZ (-ψz) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotZ]

/-- Angle-addition group homomorphism for $x$-axis rotations. -/
theorem rotX_add (α β : ℝ) : rotX (α + β) = rotX α * rotX β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- Angle-addition group homomorphism for $y$-axis rotations. -/
theorem rotY_add (α β : ℝ) : rotY (α + β) = rotY α * rotY β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotY, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

/-- Angle-addition group homomorphism for $z$-axis rotations. -/
theorem rotZ_add (α β : ℝ) : rotZ (α + β) = rotZ α * rotZ β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

@[simp]
theorem rotX_transpose_mul_self (ψx : ℝ) : (rotX ψx)ᵀ * rotX ψx = 1 := by
  rw [rotX_transpose, ← rotX_add, neg_add_cancel, rotX_zero]

@[simp]
theorem rotX_mul_transpose_self (ψx : ℝ) : rotX ψx * (rotX ψx)ᵀ = 1 := by
  rw [rotX_transpose, ← rotX_add, add_neg_cancel, rotX_zero]

@[simp]
theorem rotY_transpose_mul_self (ψy : ℝ) : (rotY ψy)ᵀ * rotY ψy = 1 := by
  rw [rotY_transpose, ← rotY_add, neg_add_cancel, rotY_zero]

@[simp]
theorem rotY_mul_transpose_self (ψy : ℝ) : rotY ψy * (rotY ψy)ᵀ = 1 := by
  rw [rotY_transpose, ← rotY_add, add_neg_cancel, rotY_zero]

@[simp]
theorem rotZ_transpose_mul_self (ψz : ℝ) : (rotZ ψz)ᵀ * rotZ ψz = 1 := by
  rw [rotZ_transpose, ← rotZ_add, neg_add_cancel, rotZ_zero]

@[simp]
theorem rotZ_mul_transpose_self (ψz : ℝ) : rotZ ψz * (rotZ ψz)ᵀ = 1 := by
  rw [rotZ_transpose, ← rotZ_add, add_neg_cancel, rotZ_zero]

/-- Orthogonality identity $\boldsymbol{R}(\boldsymbol{r})^{\mathrm{T}}
\boldsymbol{R}(\boldsymbol{r}) = \boldsymbol{I}_3$. -/
@[simp]
theorem rotMatrix_transpose_mul_self (r : Fin 3 → ℝ) : (rotMatrix r)ᵀ * rotMatrix r = 1 := by
  rw [rotMatrix, Matrix.transpose_mul, Matrix.transpose_mul]
  calc
    (rotZ (r 2))ᵀ * ((rotY (r 1))ᵀ * (rotX (r 0))ᵀ) * (rotX (r 0) * rotY (r 1) * rotZ (r 2))
      = (rotZ (r 2))ᵀ * ((rotY (r 1))ᵀ * (((rotX (r 0))ᵀ * rotX (r 0)) * rotY (r 1))) *
          rotZ (r 2) := by simp only [Matrix.mul_assoc]
    _ = (rotZ (r 2))ᵀ * ((rotY (r 1))ᵀ * rotY (r 1)) * rotZ (r 2) := by
          rw [rotX_transpose_mul_self, Matrix.one_mul]
    _ = (rotZ (r 2))ᵀ * rotZ (r 2) := by
          rw [rotY_transpose_mul_self, Matrix.mul_one]
    _ = 1 := rotZ_transpose_mul_self (r 2)

/-- Orthogonality identity $\boldsymbol{R}(\boldsymbol{r})
\boldsymbol{R}(\boldsymbol{r})^{\mathrm{T}} = \boldsymbol{I}_3$. -/
@[simp]
theorem rotMatrix_mul_transpose_self (r : Fin 3 → ℝ) : rotMatrix r * (rotMatrix r)ᵀ = 1 := by
  rw [rotMatrix, Matrix.transpose_mul, Matrix.transpose_mul]
  calc
    rotX (r 0) * rotY (r 1) * rotZ (r 2) * ((rotZ (r 2))ᵀ * ((rotY (r 1))ᵀ * (rotX (r 0))ᵀ))
      = rotX (r 0) * (rotY (r 1) * ((rotZ (r 2) * (rotZ (r 2))ᵀ) * (rotY (r 1))ᵀ)) *
          (rotX (r 0))ᵀ := by simp only [Matrix.mul_assoc]
    _ = rotX (r 0) * (rotY (r 1) * (rotY (r 1))ᵀ) * (rotX (r 0))ᵀ := by
          rw [rotZ_mul_transpose_self, Matrix.one_mul]
    _ = rotX (r 0) * (rotX (r 0))ᵀ := by
          rw [rotY_mul_transpose_self, Matrix.mul_one]
    _ = 1 := rotX_mul_transpose_self (r 0)

@[simp]
theorem det_rotX (ψx : ℝ) : (rotX ψx).det = 1 := by
  simp only [rotX, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination Real.cos_sq_add_sin_sq ψx

@[simp]
theorem det_rotY (ψy : ℝ) : (rotY ψy).det = 1 := by
  simp only [rotY, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination Real.cos_sq_add_sin_sq ψy

@[simp]
theorem det_rotZ (ψz : ℝ) : (rotZ ψz).det = 1 := by
  simp only [rotZ, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination Real.cos_sq_add_sin_sq ψz

/-- Every composite RIS orientation matrix $\boldsymbol{R}(\boldsymbol{r})$ has unit determinant. -/
@[simp]
theorem det_rotMatrix (r : Fin 3 → ℝ) : (rotMatrix r).det = 1 := by
  simp [rotMatrix, Matrix.det_mul]

/-- `rotX ψx` belongs to the special orthogonal group $\mathrm{SO}(3)$. -/
theorem rotX_mem_specialOrthogonalGroup (ψx : ℝ) :
    rotX ψx ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨rotX_mul_transpose_self ψx, det_rotX ψx⟩

/-- `rotY ψy` belongs to the special orthogonal group $\mathrm{SO}(3)$. -/
theorem rotY_mem_specialOrthogonalGroup (ψy : ℝ) :
    rotY ψy ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨rotY_mul_transpose_self ψy, det_rotY ψy⟩

/-- `rotZ ψz` belongs to the special orthogonal group $\mathrm{SO}(3)$. -/
theorem rotZ_mem_specialOrthogonalGroup (ψz : ℝ) :
    rotZ ψz ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨rotZ_mul_transpose_self ψz, det_rotZ ψz⟩

/-- Every composite RIS rotation matrix $\boldsymbol{R}(\boldsymbol{r})$ belongs to
$\mathrm{SO}(3)$. -/
theorem rotMatrix_mem_specialOrthogonalGroup (r : Fin 3 → ℝ) :
    rotMatrix r ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  exact ⟨rotMatrix_mul_transpose_self r, det_rotMatrix r⟩

/-- Explicit $3 \times 3$ closed-form entry representation of
$\boldsymbol{R}(\boldsymbol{r}) =
\boldsymbol{R}_x(r_0)\boldsymbol{R}_y(r_1)\boldsymbol{R}_z(r_2)$. -/
theorem rotMatrix_eq_of (r : Fin 3 → ℝ) :
    rotMatrix r =
      Matrix.of
        ![![Real.cos (r 1) * Real.cos (r 2),
            -Real.cos (r 1) * Real.sin (r 2),
            Real.sin (r 1)],
          ![Real.sin (r 0) * Real.sin (r 1) * Real.cos (r 2) + Real.cos (r 0) * Real.sin (r 2),
            -Real.sin (r 0) * Real.sin (r 1) * Real.sin (r 2) + Real.cos (r 0) * Real.cos (r 2),
            -Real.sin (r 0) * Real.cos (r 1)],
          ![-Real.cos (r 0) * Real.sin (r 1) * Real.cos (r 2) + Real.sin (r 0) * Real.sin (r 2),
            Real.cos (r 0) * Real.sin (r 1) * Real.sin (r 2) + Real.sin (r 0) * Real.cos (r 2),
            Real.cos (r 0) * Real.cos (r 1)]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotMatrix, rotX, rotY, rotZ, Matrix.mul_apply, Fin.sum_univ_three]

/-- `rotMatrix r` preserves the standard dot product on $\mathbb{R}^3$. -/
theorem dotProduct_rotMatrix_mulVec (r : Fin 3 → ℝ) (u v : Fin 3 → ℝ) :
    dotProduct (rotMatrix r *ᵥ u) (rotMatrix r *ᵥ v) = dotProduct u v := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, rotMatrix_transpose_mul_self,
    Matrix.vecMul_one]

/-- Action of $\boldsymbol{R}(\boldsymbol{r})$ preserves Euclidean norms in $\mathbb{R}^3$. -/
theorem norm_rotMatrix_mulVec (r : Fin 3 → ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    ‖(WithLp.toLp 2 (rotMatrix r *ᵥ c.ofLp) : EuclideanSpace ℝ (Fin 3))‖ = ‖c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h1 : ‖(WithLp.toLp 2 (rotMatrix r *ᵥ c.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      dotProduct (rotMatrix r *ᵥ c.ofLp) (rotMatrix r *ᵥ c.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  have h2 : ‖c‖ ^ 2 = dotProduct c.ofLp c.ofLp := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dotProduct, sq]
  rw [h1, h2, dotProduct_rotMatrix_mulVec]

/-- Absolute 3D position
$\boldsymbol{c}_i = \boldsymbol{R}(\boldsymbol{r})\boldsymbol{c}^{(\Omega)}_i + \boldsymbol{q}$
of an RIS element with local coordinate vector $\boldsymbol{c}^{(\Omega)}_i$ when the RIS center
is at $\boldsymbol{q}$ and orientation perturbation is $\boldsymbol{r}$. -/
def risElementPos (q : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℝ)
    (cOmega : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (rotMatrix r *ᵥ cOmega.ofLp) + q

/-- Unfolding identity for `risElementPos`. -/
theorem risElementPos_def (q : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℝ)
    (cOmega : EuclideanSpace ℝ (Fin 3)) :
    risElementPos q r cOmega = WithLp.toLp 2 (rotMatrix r *ᵥ cOmega.ofLp) + q := by rfl

@[simp]
theorem risElementPos_zero_right (q : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℝ) :
    risElementPos q r 0 = q := by simp [risElementPos]

@[simp]
theorem risElementPos_zero_rot (q : EuclideanSpace ℝ (Fin 3))
    (cOmega : EuclideanSpace ℝ (Fin 3)) :
    risElementPos q 0 cOmega = cOmega + q := by simp [risElementPos]

/-- Rigid-body isometry property: pairwise Euclidean distances between RIS elements are invariant
under center translation $\boldsymbol{q}$ and orientation perturbation $\boldsymbol{r}$. -/
theorem norm_risElementPos_sub_risElementPos (q : EuclideanSpace ℝ (Fin 3)) (r : Fin 3 → ℝ)
    (c₁ c₂ : EuclideanSpace ℝ (Fin 3)) :
    ‖risElementPos q r c₁ - risElementPos q r c₂‖ = ‖c₁ - c₂‖ := by
  have hsub :
      risElementPos q r c₁ - risElementPos q r c₂ =
        WithLp.toLp 2 (rotMatrix r *ᵥ (c₁ - c₂).ofLp) := by
    ext i
    simp [risElementPos, Matrix.mulVec_sub]
  rw [hsub, norm_rotMatrix_mulVec]

end Rotations

end

end Papers.arxiv_2105_03636
