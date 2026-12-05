module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mark W. Spong, "Integral
   Line-of-Sight Path Following Control of Magnetic Helical Microswimmers Subject to Step-Out
   Frequencies", arXiv:2104.14241 (v1), https://arxiv.org/abs/2104.14241, DOI:
   https://doi.org/10.1016/j.automatica.2021.109554. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Dynamical Model, Similarity Transformations, and Feedforward Control

Formalizes the resistive-force-theory (RFT) dynamical model of a magnetic helical microswimmer in
low-Reynolds-number fluidic environments, the 3D similarity transformations, and the
orientation-free kinematic reduction and planar feedforward velocity-control formulas.

## Main declarations

- **Physical swimmer model & similarity matrices**: `HelicalMicroswimmer`,
  `HelicalMicroswimmer.aH1`, `HelicalMicroswimmer.aH2`, `HelicalMicroswimmer.a1`,
  `HelicalMicroswimmer.a2`, `HelicalMicroswimmer.b11`, `HelicalMicroswimmer.b13`,
  `HelicalMicroswimmer.b22`, `HelicalMicroswimmer.b33`, `HelicalMicroswimmer.b23`,
  `HelicalMicroswimmer.e11`, `HelicalMicroswimmer.e11_eq_formula`,
  `HelicalMicroswimmer.bodyD`, `HelicalMicroswimmer.bodyE`, `worldD`, `worldE`,
  `helixAxis`, `helixAxisPerp`.
- **Orientation-free reduction & feedforward control**: `prop_mahoney_equiv_dynamics`,
  `worldD_mulVec_planar_decomp`, `feedforwardAngle`, `feedforwardSpeed`,
  `prop_mahoney_feedforward`, `prop_mahoney_feedforward_norm`.

## Source correspondence

Corresponds to `microIFAC.tex` (`arXiv:2104.14241v1`),
Section 2 (`\label{sec:dynmodel}`): `\label{eq:line}`, `\label{eq:contInput}`,
`\label{eq:2D_dyn}`, `\label{eq:simTrans}`, `\label{eq:simTrans2}`, `\label{table:micro}`,
`\label{prop:mahoney}` (`\label{eq:eq_dyn}`, `\label{eq:notation}`, `\label{eq:e11}`,
`\label{eq:fdfwdDir}`, `\label{eq:fdfwdMag}`, `\label{eq:closedLoop_dyn}`).

## Formalization notes

None for the statements formalized in this module. (The intermediate proof line following
`\label{eq:tmp3}` in `microIFAC.tex` omits the minus sign on the dot product of the disturbance
vector with the helix frame axes, while the resulting equations `\label{eq:tmp4}`,
`\label{eq:tmp5}`, `\label{eq:fdfwdDir}`, and `\label{eq:fdfwdMag}` are exact under the angle
convention of Figure 1(c), where $\alpha$ is the signed angle from $\mathbf{v}^{\mathrm{d}}$ to
$-\mathbf{f}_{\mathrm{d}}$.)
-/

public section

namespace Papers.arxiv_2104_14241

open Matrix
open scoped RealInnerProductSpace

/-! ### Physical Helical Microswimmer Model -/

/-- Geometric and low-Reynolds-number viscous drag parameters of a magnetic helical microswimmer:
number of turns `helixTurns`, helix pitch angle `pitchAngle`, helix radius `helixRadius`, parallel
and normal drag coefficients `dragParallel` and `dragNormal`, spherical magnetic head drag
coefficient `headDrag`, and helix-to-head center distance `headOffset`. -/
@[ext]
structure HelicalMicroswimmer where
  /-- Number of turns of the helix (`n_h`). -/
  helixTurns : ℝ
  /-- Helix pitch angle (`θ_h`). -/
  pitchAngle : ℝ
  /-- Helix radius (`r_h`). -/
  helixRadius : ℝ
  /-- Parallel viscous drag force coefficient (`ξ_∥`). -/
  dragParallel : ℝ
  /-- Normal viscous drag force coefficient (`ξ_⊥`). -/
  dragNormal : ℝ
  /-- Viscous drag force coefficient of the spherical magnetic head (`ξ_vm`). -/
  headDrag : ℝ
  /-- Distance between the helix center and the magnetic head center (`|k_h|`). -/
  headOffset : ℝ

namespace HelicalMicroswimmer

/-- Helical axial viscous drag coefficient `a_{h1}`. -/
noncomputable def aH1 (S : HelicalMicroswimmer) : ℝ :=
  2 * Real.pi * S.helixTurns * S.helixRadius *
    (S.dragParallel * Real.cos S.pitchAngle ^ 2 + S.dragNormal * Real.sin S.pitchAngle ^ 2) /
    Real.sin S.pitchAngle

/-- Definitional unfolding of `HelicalMicroswimmer.aH1`. -/
lemma aH1_def (S : HelicalMicroswimmer) :
    S.aH1 = 2 * Real.pi * S.helixTurns * S.helixRadius *
      (S.dragParallel * Real.cos S.pitchAngle ^ 2 + S.dragNormal * Real.sin S.pitchAngle ^ 2) /
      Real.sin S.pitchAngle := by rfl

/-- Helical transverse viscous drag coefficient `a_{h2}`. -/
noncomputable def aH2 (S : HelicalMicroswimmer) : ℝ :=
  Real.pi * S.helixTurns * S.helixRadius *
    (S.dragNormal + S.dragParallel * Real.sin S.pitchAngle ^ 2 +
      S.dragNormal * Real.cos S.pitchAngle ^ 2) /
    Real.sin S.pitchAngle

/-- Definitional unfolding of `HelicalMicroswimmer.aH2`. -/
lemma aH2_def (S : HelicalMicroswimmer) :
    S.aH2 = Real.pi * S.helixTurns * S.helixRadius *
      (S.dragNormal + S.dragParallel * Real.sin S.pitchAngle ^ 2 +
        S.dragNormal * Real.cos S.pitchAngle ^ 2) /
      Real.sin S.pitchAngle := by rfl

/-- Combined axial drag parameter `a₁ = a_{h1} + ξ_vm`. -/
noncomputable def a1 (S : HelicalMicroswimmer) : ℝ :=
  S.aH1 + S.headDrag

/-- Definitional unfolding of `HelicalMicroswimmer.a1`. -/
lemma a1_def (S : HelicalMicroswimmer) : S.a1 = S.aH1 + S.headDrag := by rfl

/-- Combined transverse drag parameter `a₂ = a_{h2} + ξ_vm`. -/
noncomputable def a2 (S : HelicalMicroswimmer) : ℝ :=
  S.aH2 + S.headDrag

/-- Definitional unfolding of `HelicalMicroswimmer.a2`. -/
lemma a2_def (S : HelicalMicroswimmer) : S.a2 = S.aH2 + S.headDrag := by rfl

/-- Primary helix propulsion coupling coefficient `b₁₁`. -/
noncomputable def b11 (S : HelicalMicroswimmer) : ℝ :=
  2 * Real.pi * S.helixTurns * S.helixRadius ^ 2 *
    (S.dragParallel - S.dragNormal) * Real.cos S.pitchAngle

/-- Definitional unfolding of `HelicalMicroswimmer.b11`. -/
lemma b11_def (S : HelicalMicroswimmer) :
    S.b11 = 2 * Real.pi * S.helixTurns * S.helixRadius ^ 2 *
      (S.dragParallel - S.dragNormal) * Real.cos S.pitchAngle := by rfl

/-- Cross-axis helix propulsion coupling coefficient `b₁₃ = -b₁₁ / tan θ_h`. -/
noncomputable def b13 (S : HelicalMicroswimmer) : ℝ :=
  -S.b11 / Real.tan S.pitchAngle

/-- Definitional unfolding of `HelicalMicroswimmer.b13`. -/
lemma b13_def (S : HelicalMicroswimmer) : S.b13 = -S.b11 / Real.tan S.pitchAngle := by rfl

/-- Transverse propulsion coupling coefficient `b₂₂ = -3 b₁₁ / 4`. -/
noncomputable def b22 (S : HelicalMicroswimmer) : ℝ :=
  -3 * S.b11 / 4

/-- Definitional unfolding of `HelicalMicroswimmer.b22`. -/
lemma b22_def (S : HelicalMicroswimmer) : S.b22 = -3 * S.b11 / 4 := by rfl

/-- Normal propulsion coupling coefficient `b₃₃ = -b₁₁ / 4`. -/
noncomputable def b33 (S : HelicalMicroswimmer) : ℝ :=
  -S.b11 / 4

/-- Definitional unfolding of `HelicalMicroswimmer.b33`. -/
lemma b33_def (S : HelicalMicroswimmer) : S.b33 = -S.b11 / 4 := by rfl

/-- Magnetic-head lever coupling coefficient `b₂₃ = ξ_vm |k_h|`. -/
def b23 (S : HelicalMicroswimmer) : ℝ :=
  S.headDrag * S.headOffset

/-- Definitional unfolding of `HelicalMicroswimmer.b23`. -/
lemma b23_def (S : HelicalMicroswimmer) : S.b23 = S.headDrag * S.headOffset := by rfl

/-- Effective axial propulsion gain `e₁₁ = -b₁₁ / a₁`. -/
noncomputable def e11 (S : HelicalMicroswimmer) : ℝ :=
  -S.b11 / S.a1

/-- Definitional unfolding of `HelicalMicroswimmer.e11`. -/
lemma e11_def (S : HelicalMicroswimmer) : S.e11 = -S.b11 / S.a1 := by rfl

/-- Explicit closed-form formula for the axial propulsion gain `e₁₁` in terms of physical
parameters whenever `sin θ_h ≠ 0`. -/
theorem e11_eq_formula (S : HelicalMicroswimmer) (hsin : Real.sin S.pitchAngle ≠ 0) :
    S.e11 =
      (-2 * Real.pi * S.helixTurns * S.helixRadius ^ 2 *
          (S.dragParallel - S.dragNormal) * Real.cos S.pitchAngle * Real.sin S.pitchAngle) /
        (2 * Real.pi * S.helixTurns * S.helixRadius *
          (S.dragParallel * Real.cos S.pitchAngle ^ 2 +
            S.dragNormal * Real.sin S.pitchAngle ^ 2) +
          S.headDrag * Real.sin S.pitchAngle) := by
  rw [e11_def, b11_def, a1_def, aH1_def]
  have hcomb :
      2 * Real.pi * S.helixTurns * S.helixRadius *
          (S.dragParallel * Real.cos S.pitchAngle ^ 2 +
            S.dragNormal * Real.sin S.pitchAngle ^ 2) / Real.sin S.pitchAngle +
        S.headDrag =
      (2 * Real.pi * S.helixTurns * S.helixRadius *
          (S.dragParallel * Real.cos S.pitchAngle ^ 2 +
            S.dragNormal * Real.sin S.pitchAngle ^ 2) +
        S.headDrag * Real.sin S.pitchAngle) / Real.sin S.pitchAngle := by
    rw [add_div, mul_div_cancel_right₀ _ hsin]
  rw [hcomb, div_div_eq_mul_div]
  ring

/-- Positivity of `a₁` under standard physical microswimmer parameters. -/
theorem a1_pos (S : HelicalMicroswimmer)
    (hn : 0 < S.helixTurns) (hr : 0 < S.helixRadius)
    (hpar : 0 < S.dragParallel) (hperp : 0 < S.dragNormal) (hvm : 0 ≤ S.headDrag)
    (hθ₀ : 0 < S.pitchAngle) (hθ₁ : S.pitchAngle < Real.pi / 2) :
    0 < S.a1 := by
  have hsin : 0 < Real.sin S.pitchAngle :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos S.pitchAngle := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩
  have haH1 : 0 < S.aH1 := by
    rw [aH1_def]
    positivity
  rw [a1_def]
  linarith

/-- Positivity of `a₂` under standard physical microswimmer parameters. -/
theorem a2_pos (S : HelicalMicroswimmer)
    (hn : 0 < S.helixTurns) (hr : 0 < S.helixRadius)
    (hpar : 0 < S.dragParallel) (hperp : 0 < S.dragNormal) (hvm : 0 ≤ S.headDrag)
    (hθ₀ : 0 < S.pitchAngle) (hθ₁ : S.pitchAngle < Real.pi / 2) :
    0 < S.a2 := by
  have hsin : 0 < Real.sin S.pitchAngle :=
    Real.sin_pos_of_pos_of_lt_pi hθ₀ (by linarith [Real.pi_pos])
  have haH2 : 0 < S.aH2 := by
    rw [aH2_def]
    positivity
  rw [a2_def]
  linarith

/-- Positivity of the axial propulsion gain `e₁₁` when normal drag strictly exceeds parallel drag
and the helix pitch angle lies in `(0, π / 2)`. -/
theorem e11_pos (S : HelicalMicroswimmer)
    (hn : 0 < S.helixTurns) (hr : 0 < S.helixRadius)
    (hpar : 0 < S.dragParallel) (hdrag : S.dragParallel < S.dragNormal) (hvm : 0 ≤ S.headDrag)
    (hθ₀ : 0 < S.pitchAngle) (hθ₁ : S.pitchAngle < Real.pi / 2) :
    0 < S.e11 := by
  have ha1 : 0 < S.a1 := S.a1_pos hn hr hpar (by linarith) hvm hθ₀ hθ₁
  have hcos : 0 < Real.cos S.pitchAngle := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₁⟩
  have hnegb11 : 0 < -S.b11 := by
    rw [b11_def]
    have hdiff : 0 < S.dragNormal - S.dragParallel := sub_pos.mpr hdrag
    have hrew :
        -(2 * Real.pi * S.helixTurns * S.helixRadius ^ 2 *
          (S.dragParallel - S.dragNormal) * Real.cos S.pitchAngle) =
        2 * Real.pi * S.helixTurns * S.helixRadius ^ 2 *
          (S.dragNormal - S.dragParallel) * Real.cos S.pitchAngle := by ring
    rw [hrew]
    positivity
  rw [e11_def]
  exact div_pos hnegb11 ha1

/-- Body-frame viscous mobility matrix `ᴴD = diag(1 / a₁, 1 / a₂, 1 / a₂)`. -/
noncomputable def bodyD (S : HelicalMicroswimmer) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 / S.a1
    | 1, 1 => 1 / S.a2
    | 2, 2 => 1 / S.a2
    | _, _ => 0

/-- Definitional unfolding of `HelicalMicroswimmer.bodyD`. -/
lemma bodyD_def (S : HelicalMicroswimmer) :
    S.bodyD = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1 / S.a1
      | 1, 1 => 1 / S.a2
      | 2, 2 => 1 / S.a2
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `HelicalMicroswimmer.bodyD`. -/
@[simp]
lemma bodyD_apply (S : HelicalMicroswimmer) (i j : Fin 3) :
    S.bodyD i j =
      match i, j with
      | 0, 0 => 1 / S.a1
      | 1, 1 => 1 / S.a2
      | 2, 2 => 1 / S.a2
      | _, _ => 0 := by rfl

/-- Body-frame angular-to-translational propulsion matrix `ᴴE`. -/
noncomputable def bodyE (S : HelicalMicroswimmer) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -S.b11 / S.a1
    | 0, 2 => -S.b13 / S.a1
    | 1, 1 => -S.b22 / S.a2
    | 1, 2 => -S.b23 / S.a2
    | 2, 1 => S.b23 / S.a2
    | 2, 2 => -S.b33 / S.a2
    | _, _ => 0

/-- Definitional unfolding of `HelicalMicroswimmer.bodyE`. -/
lemma bodyE_def (S : HelicalMicroswimmer) :
    S.bodyE = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => -S.b11 / S.a1
      | 0, 2 => -S.b13 / S.a1
      | 1, 1 => -S.b22 / S.a2
      | 1, 2 => -S.b23 / S.a2
      | 2, 1 => S.b23 / S.a2
      | 2, 2 => -S.b33 / S.a2
      | _, _ => 0 := by rfl

/-- Entrywise evaluation of `HelicalMicroswimmer.bodyE`. -/
@[simp]
lemma bodyE_apply (S : HelicalMicroswimmer) (i j : Fin 3) :
    S.bodyE i j =
      match i, j with
      | 0, 0 => -S.b11 / S.a1
      | 0, 2 => -S.b13 / S.a1
      | 1, 1 => -S.b22 / S.a2
      | 1, 2 => -S.b23 / S.a2
      | 2, 1 => S.b23 / S.a2
      | 2, 2 => -S.b33 / S.a2
      | _, _ => 0 := by rfl

/-- In the body frame `ℋ`, the first basis vector `[1, 0, 0]ᵀ` is an eigenvector of `ᴴE` with
eigenvalue `e₁₁ = -b₁₁ / a₁`. -/
theorem bodyE_mulVec_e0 (S : HelicalMicroswimmer) :
    S.bodyE.mulVec (Pi.single 0 1) = S.e11 • (Pi.single 0 1 : Fin 3 → ℝ) := by
  ext i
  rw [mulVec_single, e11_def]
  fin_cases i <;> simp [bodyE_apply]

/-- Action of the diagonal body-frame mobility matrix `ᴴD` on `[1, 0, 0]ᵀ`. -/
theorem bodyD_mulVec_e0 (S : HelicalMicroswimmer) :
    S.bodyD.mulVec (Pi.single 0 1) = (1 / S.a1) • (Pi.single 0 1 : Fin 3 → ℝ) := by
  ext i
  rw [mulVec_single]
  fin_cases i <;> simp [bodyD_apply]

/-- Action of the diagonal body-frame mobility matrix `ᴴD` on `[0, 0, 1]ᵀ`. -/
theorem bodyD_mulVec_e2 (S : HelicalMicroswimmer) :
    S.bodyD.mulVec (Pi.single 2 1) = (1 / S.a2) • (Pi.single 2 1 : Fin 3 → ℝ) := by
  ext i
  rw [mulVec_single]
  fin_cases i <;> simp [bodyD_apply]

end HelicalMicroswimmer

/-! ### 3D Similarity Transformations and Orientation-Free Reduction -/

/-- World-frame mobility matrix `ᵂD = ᵂR_ℋ ᴴD ᴴR_ᵂ` associated with rotation `R ∈ SO(3)`. -/
noncomputable def worldD (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (S : HelicalMicroswimmer) : Matrix (Fin 3) (Fin 3) ℝ :=
  R.1 * S.bodyD * R.1ᵀ

/-- Definitional unfolding of `worldD`. -/
lemma worldD_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (S : HelicalMicroswimmer) :
    worldD R S = R.1 * S.bodyD * R.1ᵀ := by rfl

/-- World-frame propulsion matrix `ᵂE = ᵂR_ℋ ᴴE ᴴR_ᵂ` associated with rotation `R ∈ SO(3)`. -/
noncomputable def worldE (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (S : HelicalMicroswimmer) : Matrix (Fin 3) (Fin 3) ℝ :=
  R.1 * S.bodyE * R.1ᵀ

/-- Definitional unfolding of `worldE`. -/
lemma worldE_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (S : HelicalMicroswimmer) :
    worldE R S = R.1 * S.bodyE * R.1ᵀ := by rfl

/-- World-frame unit vector `ᵂk̂_h = ᵂR_ℋ [1, 0, 0]ᵀ` aligned with the microswimmer helical axis. -/
def helixAxis (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Fin 3 → ℝ :=
  R.1.mulVec (Pi.single 0 1)

/-- Definitional unfolding of `helixAxis`. -/
lemma helixAxis_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    helixAxis R = R.1.mulVec (Pi.single 0 1) := by rfl

/-- World-frame unit vector `ᵂk̂_h^⊥ = ᵂR_ℋ [0, 0, 1]ᵀ` along the body `z_ℋ` axis perpendicular
to the helical axis. -/
def helixAxisPerp (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Fin 3 → ℝ :=
  R.1.mulVec (Pi.single 2 1)

/-- Definitional unfolding of `helixAxisPerp`. -/
lemma helixAxisPerp_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    helixAxisPerp R = R.1.mulVec (Pi.single 2 1) := by rfl

private lemma so3_transpose_mul_self (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R.1ᵀ * R.1 = 1 := by
  have hmem := R.2.1
  have h1 : star R.1 * R.1 = 1 := (Matrix.mem_unitaryGroup_iff').mp hmem
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1

/-- The world-frame helical axis `helixAxis R` has unit Euclidean norm. -/
theorem norm_helixAxis (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖WithLp.toLp 2 (helixAxis R)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (helixAxis R)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hdot : ∑ i : Fin 3, ‖helixAxis R i‖ ^ 2 = dotProduct (helixAxis R) (helixAxis R) := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hdot, helixAxis_def]
    calc
      dotProduct (R.1.mulVec (Pi.single 0 1)) (R.1.mulVec (Pi.single 0 1))
          = dotProduct ((Pi.single 0 1 : Fin 3 → ℝ) ᵥ* R.1ᵀ) (R.1.mulVec (Pi.single 0 1)) := by
            rw [← mulVec_transpose, transpose_transpose]
      _ = dotProduct (Pi.single 0 1 : Fin 3 → ℝ) (R.1ᵀ.mulVec (R.1.mulVec (Pi.single 0 1))) :=
            (dotProduct_mulVec _ _ _).symm
      _ = dotProduct (Pi.single 0 1 : Fin 3 → ℝ) ((R.1ᵀ * R.1).mulVec (Pi.single 0 1)) := by
            rw [mulVec_mulVec]
      _ = dotProduct (Pi.single 0 1 : Fin 3 → ℝ) (Pi.single 0 1) := by
            rw [so3_transpose_mul_self, one_mulVec]
      _ = 1 := by simp [dotProduct, Fin.sum_univ_three]
  nlinarith [norm_nonneg (WithLp.toLp 2 (helixAxis R))]

/-- **Orientation-free dynamics reduction**: when the commanded angular velocity is aligned with
the helical axis (`u = Ω • helixAxis R`), the similarity-transformed propulsion term simplifies
to `worldE R S *ᵥ u = S.e11 • u`, so the 3D microswimmer dynamics `v = worldD R S *ᵥ f_d +
worldE R S *ᵥ u` reduce to `v = S.e11 • u + d_μ` with `d_μ = worldD R S *ᵥ f_d`. -/
theorem prop_mahoney_equiv_dynamics (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (S : HelicalMicroswimmer) (f_d : Fin 3 → ℝ) (Ω : ℝ) :
    let u : Fin 3 → ℝ := Ω • helixAxis R
    let d_μ : Fin 3 → ℝ := (worldD R S).mulVec f_d
    (worldD R S).mulVec f_d + (worldE R S).mulVec u = S.e11 • u + d_μ := by
  intro u d_μ
  have hE : (worldE R S).mulVec u = S.e11 • u := by
    calc
      (worldE R S).mulVec (Ω • helixAxis R)
          = Ω • (R.1 * S.bodyE * R.1ᵀ).mulVec (R.1.mulVec (Pi.single 0 1)) := by
            rw [worldE_def, helixAxis_def, mulVec_smul]
      _ = Ω • (R.1 * S.bodyE).mulVec ((R.1ᵀ * R.1).mulVec (Pi.single 0 1)) := by
            rw [mulVec_mulVec, Matrix.mul_assoc (R.1 * S.bodyE), mulVec_mulVec]
      _ = Ω • R.1.mulVec (S.bodyE.mulVec (Pi.single 0 1)) := by
            rw [so3_transpose_mul_self, one_mulVec, mulVec_mulVec]
      _ = Ω • R.1.mulVec (S.e11 • (Pi.single 0 1 : Fin 3 → ℝ)) := by
            rw [S.bodyE_mulVec_e0]
      _ = S.e11 • (Ω • helixAxis R) := by
            rw [mulVec_smul, smul_comm, helixAxis_def]
  rw [hE, add_comm]

/-- Decomposition of the disturbance-induced velocity `d_μ = worldD R S *ᵥ f_d` when the applied
non-fluidic force `f_d` lies in the `x_ℋ`–`z_ℋ` plane spanned by `helixAxis R` and
`helixAxisPerp R`. -/
theorem worldD_mulVec_planar_decomp (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (S : HelicalMicroswimmer) (f_d : Fin 3 → ℝ)
    (hplanar : f_d = (dotProduct f_d (helixAxis R)) • helixAxis R +
      (dotProduct f_d (helixAxisPerp R)) • helixAxisPerp R) :
    (worldD R S).mulVec f_d =
      ((1 / S.a1) * dotProduct f_d (helixAxis R)) • helixAxis R +
      ((1 / S.a2) * dotProduct f_d (helixAxisPerp R)) • helixAxisPerp R := by
  have hD0 : (worldD R S).mulVec (helixAxis R) = (1 / S.a1) • helixAxis R := by
    calc
      (worldD R S).mulVec (helixAxis R)
          = (R.1 * S.bodyD).mulVec ((R.1ᵀ * R.1).mulVec (Pi.single 0 1)) := by
            rw [worldD_def, helixAxis_def, mulVec_mulVec, Matrix.mul_assoc (R.1 * S.bodyD),
              mulVec_mulVec]
      _ = R.1.mulVec (S.bodyD.mulVec (Pi.single 0 1)) := by
            rw [so3_transpose_mul_self, one_mulVec, mulVec_mulVec]
      _ = (1 / S.a1) • helixAxis R := by
            rw [S.bodyD_mulVec_e0, mulVec_smul, helixAxis_def]
  have hD2 : (worldD R S).mulVec (helixAxisPerp R) = (1 / S.a2) • helixAxisPerp R := by
    calc
      (worldD R S).mulVec (helixAxisPerp R)
          = (R.1 * S.bodyD).mulVec ((R.1ᵀ * R.1).mulVec (Pi.single 2 1)) := by
            rw [worldD_def, helixAxisPerp_def, mulVec_mulVec, Matrix.mul_assoc (R.1 * S.bodyD),
              mulVec_mulVec]
      _ = R.1.mulVec (S.bodyD.mulVec (Pi.single 2 1)) := by
            rw [so3_transpose_mul_self, one_mulVec, mulVec_mulVec]
      _ = (1 / S.a2) • helixAxisPerp R := by
            rw [S.bodyD_mulVec_e2, mulVec_smul, helixAxisPerp_def]
  conv_lhs => rw [hplanar]
  rw [mulVec_add, mulVec_smul, mulVec_smul, hD0, hD2, smul_smul, smul_smul,
    mul_comm (dotProduct f_d (helixAxis R)), mul_comm (dotProduct f_d (helixAxisPerp R))]

/-- Feedforward heading angle `Ψ` between the helical axis `k̂_h` and the desired velocity `v^d`
that cancels the transverse component of the disturbance-induced velocity. -/
noncomputable def feedforwardAngle (a₂ v_norm f_norm α : ℝ) : ℝ :=
  Real.arctan (((1 / a₂) * f_norm * Real.sin α) / (v_norm + (1 / a₂) * f_norm * Real.cos α))

/-- Definitional unfolding of `feedforwardAngle`. -/
lemma feedforwardAngle_def (a₂ v_norm f_norm α : ℝ) :
    feedforwardAngle a₂ v_norm f_norm α =
      Real.arctan (((1 / a₂) * f_norm * Real.sin α) /
        (v_norm + (1 / a₂) * f_norm * Real.cos α)) := by rfl

/-- Feedforward rotational frequency `Ω` along the helical axis `k̂_h` that achieves the desired
planar velocity `v^d` under disturbance `f_d`. -/
noncomputable def feedforwardSpeed (e₁₁ a₁ v_norm f_norm α Ψ : ℝ) : ℝ :=
  (v_norm * Real.cos Ψ + (1 / a₁) * f_norm * Real.cos (α - Ψ)) / e₁₁

/-- Definitional unfolding of `feedforwardSpeed`. -/
lemma feedforwardSpeed_def (e₁₁ a₁ v_norm f_norm α Ψ : ℝ) :
    feedforwardSpeed e₁₁ a₁ v_norm f_norm α Ψ =
      (v_norm * Real.cos Ψ + (1 / a₁) * f_norm * Real.cos (α - Ψ)) / e₁₁ := by rfl

/-- **Planar gravity-compensated feedforward velocity control**: in a plane spanned by an
orthonormal basis `(e_v, e_v_perp)` containing the desired velocity `v_d = v_norm • e_v` and the
non-fluidic force `f_d = -f_norm • (cos α • e_v + sin α • e_v_perp)` (so `α` is the signed angle
from `v_d` to `-f_d`), aligning the helix frame `(helixAxis R, helixAxisPerp R)` at angle
`Ψ = feedforwardAngle S.a2 v_norm f_norm α` from `v_d` and commanding angular speed
`Ω = feedforwardSpeed S.e11 S.a1 v_norm f_norm α Ψ` yields the exact closed-loop velocity
`worldD R S *ᵥ f_d + worldE R S *ᵥ (Ω • helixAxis R) = v_d`. -/
theorem prop_mahoney_feedforward (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (S : HelicalMicroswimmer) (e_v e_v_perp : Fin 3 → ℝ)
    (hev : dotProduct e_v e_v = 1) (hevp : dotProduct e_v_perp e_v_perp = 1)
    (horth : dotProduct e_v e_v_perp = 0)
    (v_norm f_norm α : ℝ)
    (he11 : S.e11 ≠ 0) (hden : v_norm + (1 / S.a2) * f_norm * Real.cos α ≠ 0)
    (haxis : helixAxis R =
      Real.cos (feedforwardAngle S.a2 v_norm f_norm α) • e_v +
        Real.sin (feedforwardAngle S.a2 v_norm f_norm α) • e_v_perp)
    (haxisPerp : helixAxisPerp R =
      (-Real.sin (feedforwardAngle S.a2 v_norm f_norm α)) • e_v +
        Real.cos (feedforwardAngle S.a2 v_norm f_norm α) • e_v_perp) :
    let Ψ := feedforwardAngle S.a2 v_norm f_norm α
    let Ω := feedforwardSpeed S.e11 S.a1 v_norm f_norm α Ψ
    let f_d : Fin 3 → ℝ := -f_norm • (Real.cos α • e_v + Real.sin α • e_v_perp)
    (worldD R S).mulVec f_d + (worldE R S).mulVec (Ω • helixAxis R) = v_norm • e_v := by
  intro Ψ Ω f_d
  have hΨ_def : Ψ = feedforwardAngle S.a2 v_norm f_norm α := rfl
  have hΩ_def : Ω = feedforwardSpeed S.e11 S.a1 v_norm f_norm α Ψ := rfl
  have haxis' : helixAxis R = Real.cos Ψ • e_v + Real.sin Ψ • e_v_perp := by
    rw [hΨ_def]; exact haxis
  have haxisPerp' : helixAxisPerp R = (-Real.sin Ψ) • e_v + Real.cos Ψ • e_v_perp := by
    rw [hΨ_def]; exact haxisPerp
  have horth' : dotProduct e_v_perp e_v = 0 := by rw [dotProduct_comm, horth]
  have hfd_k : dotProduct f_d (helixAxis R) = -f_norm * Real.cos (α - Ψ) := by
    change dotProduct (-f_norm • (Real.cos α • e_v + Real.sin α • e_v_perp)) (helixAxis R) = _
    rw [haxis', smul_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hev, hevp, horth, horth',
      Real.cos_sub]
    ring
  have hfd_kp : dotProduct f_d (helixAxisPerp R) = -f_norm * Real.sin (α - Ψ) := by
    change dotProduct (-f_norm • (Real.cos α • e_v + Real.sin α • e_v_perp))
      (helixAxisPerp R) = _
    rw [haxisPerp', smul_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hev, hevp, horth, horth',
      Real.sin_sub]
    ring
  have hplanar : f_d = (dotProduct f_d (helixAxis R)) • helixAxis R +
      (dotProduct f_d (helixAxisPerp R)) • helixAxisPerp R := by
    rw [hfd_k, hfd_kp, haxis', haxisPerp']
    ext i
    simp only [f_d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.cos_sub, Real.sin_sub]
    linear_combination
      f_norm * (Real.cos α * e_v i + Real.sin α * e_v_perp i) * Real.sin_sq_add_cos_sq Ψ
  rw [prop_mahoney_equiv_dynamics, worldD_mulVec_planar_decomp R S f_d hplanar, hfd_k, hfd_kp]
  have hcos_pos : 0 < Real.cos Ψ := by
    rw [hΨ_def, feedforwardAngle_def]
    exact Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have htan : Real.sin Ψ / Real.cos Ψ =
      ((1 / S.a2) * f_norm * Real.sin α) / (v_norm + (1 / S.a2) * f_norm * Real.cos α) := by
    rw [← Real.tan_eq_sin_div_cos, hΨ_def, feedforwardAngle_def, Real.tan_arctan]
  have hperp_eq : (1 / S.a2) * f_norm * Real.sin (α - Ψ) = v_norm * Real.sin Ψ := by
    have hcross : Real.sin Ψ * (v_norm + (1 / S.a2) * f_norm * Real.cos α) =
        ((1 / S.a2) * f_norm * Real.sin α) * Real.cos Ψ :=
      (div_eq_div_iff hcos_pos.ne' hden).mp htan
    rw [Real.sin_sub]
    linarith
  have hpar_eq : S.e11 * Ω + (1 / S.a1) * (-f_norm * Real.cos (α - Ψ)) =
      v_norm * Real.cos Ψ := by
    rw [hΩ_def, feedforwardSpeed_def]
    field_simp [he11]
    ring
  rw [smul_smul, ← add_assoc, ← add_smul, hpar_eq]
  have hcoeff_kp : (1 / S.a2) * (-f_norm * Real.sin (α - Ψ)) = -(v_norm * Real.sin Ψ) := by
    linarith
  rw [hcoeff_kp, haxis', haxisPerp']
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination v_norm * e_v i * Real.sin_sq_add_cos_sq Ψ

/-- Magnitude formula for the feedforward angular velocity command input when the required
rotational frequency `Ω = feedforwardSpeed e₁₁ a₁ v_norm f_norm α Ψ` is nonnegative. -/
theorem prop_mahoney_feedforward_norm (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {e₁₁ a₁ v_norm f_norm α Ψ : ℝ} (hΩ : 0 ≤ feedforwardSpeed e₁₁ a₁ v_norm f_norm α Ψ) :
    ‖WithLp.toLp 2 (feedforwardSpeed e₁₁ a₁ v_norm f_norm α Ψ • helixAxis R)‖ =
      feedforwardSpeed e₁₁ a₁ v_norm f_norm α Ψ := by
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hΩ, norm_helixAxis, mul_one]

end Papers.arxiv_2104_14241
