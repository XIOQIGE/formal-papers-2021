module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Yang, Shi Jin, Chao-Kai Wen, Jiajia
   Guo, Michail Matthaiou, Bo Gao, "Model-based Learning Network for 3-D Localization in mmWave
   Communications", arXiv:2103.11122 (v1), https://arxiv.org/abs/2103.11122. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2103_11122.ChannelModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Scatterer Localization Model, Eq. (s16) Erratum Repair, and Algorithm 1(c)

Pseudolinear TDOA/FDOA identities, collinear velocity reduction, exact linear system, error-vector
linearization, eq. `(s16)` erratum counterexample and repair, PD covariance weighting, and
Algorithm 1(c) WLS iteration for single-bounce NLOS scatterers in 3-D mmWave CRAN localization.

## Main declarations

* `scatterer_pseudolinear_tdoa`, `scatterer_pseudolinear_fdoa`,
  `hasDerivAt_scatterer_pseudolinear_tdoa`: pseudolinear TDOA/FDOA identities (eqs. `s4`, `s44`).
* `stateVec4`, `collinearTransform`, `scattererRhsVec`, `scattererDesignMat`,
  `scattererExactLinearSystem`, `scattererExactLinearSystem_collinear`: collinear reduction and
  exact 4-D scatterer linear system (eqs. `s12`, `t`, `s122`).
* `scattererErrorVec`, `scattererCollinearErrorVec`, `scattererErrorJacobian`,
  `scattererErrorJacobianLiteral`, `hasFDerivAt_scattererErrorVec`,
  `eq_s16_literal_counterexample`: error derivative and eq. `(s16)` `\cos^2 \phi` refutation.
* `det_scattererErrorJacobian`, `isUnit_scattererErrorJacobian`, `scattererErrorCov`,
  `posDef_scattererErrorCov`, `scattererWlsStep`, `scattererAlg1cUpdate`, `scattererAlg1cStep`:
  invertibility, PD covariance weighting, and Algorithm 1(c) WLS steps.

## Source correspondence (`paper.tex`, `arXiv:2103.11122v1`)

* Section IV-B (`paper.tex:583-701`, eqs. `s4`–`s17`) and Section IV-C (`paper.tex:735-751`,
  Algorithm 1(c)).
* Eq. `(s16)` erratum (`paper.tex:678`): writes `-r^s d₁ φDot^s cos^2 φ^s` instead of
  `cos^2 θ^s` (with index typos `d_{n1}^\circ`, `\theta_n^{s\circ}`, `\mathbf{d}_1^\circ` in
  `paper.tex:679-684`); `eq_s16_literal_counterexample` refutes the literal form and
  `hasFDerivAt_scattererErrorVec` proves `scattererErrorJacobian`.
-/

public section

open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2103_11122

/-! ### 1. Scatterer Pseudolinear Identities (`paper.tex:588-615`) -/

@[simp] lemma scattererTdoa_add_ueRange (u s bₙ b₁ : EuclideanSpace ℝ (Fin 3)) :
    scattererTdoa u s bₙ b₁ + ueRange u b₁ = scattererRange u s bₙ := by
  rw [scattererTdoa_def]; ring

@[simp] lemma scattererFdoa_add_ueRangeRate (u uDot s sDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) :
    scattererFdoa u uDot s sDot bₙ b₁ + ueRangeRate u uDot b₁ =
      scattererRangeRate u uDot s sDot bₙ := by
  rw [scattererFdoa_def]; ring

/-- Pseudolinear scatterer TDOA identity (`paper.tex:596`, eq. `s4`). -/
theorem scatterer_pseudolinear_tdoa (u s bₙ b₁ : EuclideanSpace ℝ (Fin 3)) :
    let rS := scattererTdoa u s bₙ b₁ + ueRange u b₁
    rS ^ 2 - 2 * rS * ‖s - bₙ‖ =
      ⟪u, u⟫ - 2 * ⟪u, s⟫ + 2 * ⟪bₙ, s⟫ - ⟪bₙ, bₙ⟫ := by
  intro rS
  have hrS : rS = ‖u - s‖ + ‖s - bₙ‖ := by simp [rS, scattererRange_def]
  have hus : ‖u - s‖ ^ 2 = ⟪u, u⟫ - 2 * ⟪u, s⟫ + ⟪s, s⟫ := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq s]
  have hsb : ‖s - bₙ‖ ^ 2 = ⟪s, s⟫ - 2 * ⟪bₙ, s⟫ + ⟪bₙ, bₙ⟫ := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq s, ← real_inner_self_eq_norm_sq bₙ,
      real_inner_comm s bₙ]
  rw [hrS]; nlinarith [hus, hsb]

/-- Algebraic scatterer pseudolinear FDOA identity (`paper.tex:602`, eq. `s44`). -/
theorem scatterer_pseudolinear_fdoa
    {u uDot s sDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)} (hsb : s ≠ bₙ) (hus : u ≠ s) :
    let rS := scattererTdoa u s bₙ b₁ + ueRange u b₁
    let rDotS := scattererFdoa u uDot s sDot bₙ b₁ + ueRangeRate u uDot b₁
    let d₁ := ‖s - bₙ‖
    let dDot₁ := ⟪sDot, s - bₙ⟫ / d₁
    rS * rDotS - rDotS * d₁ - rS * dDot₁ =
      ⟪uDot, u⟫ - ⟪uDot, s⟫ - ⟪u, sDot⟫ + ⟪bₙ, sDot⟫ := by
  intro rS rDotS d₁ dDot₁
  have hd₁ : d₁ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsb)
  have hd₂ : ‖u - s‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hus)
  have hrS : rS = ‖u - s‖ + d₁ := by simp [rS, d₁, scattererRange_def]
  have hrDotS : rDotS = ⟪uDot - sDot, u - s⟫ / ‖u - s‖ + dDot₁ := by
    simp [rDotS, dDot₁, d₁, scattererRangeRate_def]
  have h1 : ⟪uDot - sDot, u - s⟫ = ⟪uDot, u⟫ - ⟪uDot, s⟫ - ⟪u, sDot⟫ + ⟪sDot, s⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm sDot u]; ring
  have h2 : ⟪sDot, s - bₙ⟫ = ⟪sDot, s⟫ - ⟪bₙ, sDot⟫ := by
    rw [inner_sub_right, real_inner_comm sDot bₙ]
  rw [hrS, hrDotS]
  calc (‖u - s‖ + d₁) * (⟪uDot - sDot, u - s⟫ / ‖u - s‖ + dDot₁) -
        (⟪uDot - sDot, u - s⟫ / ‖u - s‖ + dDot₁) * d₁ - (‖u - s‖ + d₁) * dDot₁
      = ⟪uDot - sDot, u - s⟫ - ⟪sDot, s - bₙ⟫ := by
          dsimp [dDot₁]; field_simp [hd₁, hd₂]; ring
    _ = ⟪uDot, u⟫ - ⟪uDot, s⟫ - ⟪u, sDot⟫ + ⟪bₙ, sDot⟫ := by rw [h1, h2]; ring

/-- Time-derivative derivation of eq. `(s44)` from eq. `(s4)` (`paper.tex:599-608`):
both sides of `scatterer_pseudolinear_tdoa` are differentiable along `(u, s)` with matching
derivatives (giving eq. `s44` by `HasDerivAt.unique`). -/
theorem hasDerivAt_scatterer_pseudolinear_tdoa
    {u s : ℝ → EuclideanSpace ℝ (Fin 3)} {uDot sDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hu : HasDerivAt u uDot t₀) (hs : HasDerivAt s sDot t₀)
    (hus : u t₀ ≠ s t₀) (hsb : s t₀ ≠ bₙ) :
    let rS₀ := scattererTdoa (u t₀) (s t₀) bₙ b₁ + ueRange (u t₀) b₁
    let rDotS₀ := scattererFdoa (u t₀) uDot (s t₀) sDot bₙ b₁ + ueRangeRate (u t₀) uDot b₁
    let d₁₀ := ‖s t₀ - bₙ‖
    let dDot₁₀ := ⟪sDot, s t₀ - bₙ⟫ / d₁₀
    HasDerivAt
      (fun t => let rS := scattererTdoa (u t) (s t) bₙ b₁ + ueRange (u t) b₁
        rS ^ 2 - 2 * rS * ‖s t - bₙ‖)
      (2 * (rS₀ * rDotS₀ - rDotS₀ * d₁₀ - rS₀ * dDot₁₀)) t₀ ∧
    HasDerivAt
      (fun t => ⟪u t, u t⟫ - 2 * ⟪u t, s t⟫ + 2 * ⟪bₙ, s t⟫ - ⟪bₙ, bₙ⟫)
      (2 * (⟪uDot, u t₀⟫ - ⟪uDot, s t₀⟫ - ⟪u t₀, sDot⟫ + ⟪bₙ, sDot⟫)) t₀ := by
  intro rS₀ rDotS₀ d₁₀ dDot₁₀
  have hrS_deriv : HasDerivAt (fun t => scattererTdoa (u t) (s t) bₙ b₁ + ueRange (u t) b₁)
      rDotS₀ t₀ := by
    simpa [rDotS₀, scattererTdoa_add_ueRange, scattererFdoa_add_ueRangeRate] using
      hasDerivAt_scattererRange hu hs hus hsb
  have hd₁_deriv : HasDerivAt (fun t => ‖s t - bₙ‖) dDot₁₀ t₀ := by
    refine ((hasFDerivAt_norm_euclid (sub_ne_zero.mpr hsb)).comp_hasDerivAt t₀
      (hs.sub_const bₙ)).congr_deriv ?_
    simp only [dDot₁₀, d₁₀, innerSL_apply_apply, real_inner_smul_right, real_inner_comm]; ring
  refine ⟨?_, ?_⟩
  · refine ((hrS_deriv.pow 2).sub ((hrS_deriv.const_mul 2).mul hd₁_deriv)).congr_deriv ?_
    dsimp [rS₀, d₁₀]; ring
  · refine ((((HasDerivAt.inner ℝ hu hu).sub ((HasDerivAt.inner ℝ hu hs).const_mul 2)).add
      ((HasDerivAt.inner ℝ (hasDerivAt_const t₀ bₙ) hs).const_mul 2)).sub_const
      ⟪bₙ, bₙ⟫).congr_deriv ?_
    rw [inner_zero_left, add_zero, real_inner_comm uDot (u t₀)]; ring

/-- Time-derivative deduction of eq. `(s44)` from `scatterer_pseudolinear_tdoa` via
`HasDerivAt.unique` (`paper.tex:599-608`). -/
theorem scatterer_pseudolinear_fdoa_of_hasDerivAt
    {u s : ℝ → EuclideanSpace ℝ (Fin 3)} {uDot sDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (hu : HasDerivAt u uDot t₀) (hs : HasDerivAt s sDot t₀)
    (hus : u t₀ ≠ s t₀) (hsb : s t₀ ≠ bₙ) :
    let rS₀ := scattererTdoa (u t₀) (s t₀) bₙ b₁ + ueRange (u t₀) b₁
    let rDotS₀ := scattererFdoa (u t₀) uDot (s t₀) sDot bₙ b₁ + ueRangeRate (u t₀) uDot b₁
    let d₁₀ := ‖s t₀ - bₙ‖
    let dDot₁₀ := ⟪sDot, s t₀ - bₙ⟫ / d₁₀
    rS₀ * rDotS₀ - rDotS₀ * d₁₀ - rS₀ * dDot₁₀ =
      ⟪uDot, u t₀⟫ - ⟪uDot, s t₀⟫ - ⟪u t₀, sDot⟫ + ⟪bₙ, sDot⟫ := by
  have ⟨hlhs, hrhs⟩ := hasDerivAt_scatterer_pseudolinear_tdoa (b₁ := b₁) hu hs hus hsb
  have heq : (fun t => let rS := scattererTdoa (u t) (s t) bₙ b₁ + ueRange (u t) b₁
      rS ^ 2 - 2 * rS * ‖s t - bₙ‖) =
      fun t => ⟪u t, u t⟫ - 2 * ⟪u t, s t⟫ + 2 * ⟪bₙ, s t⟫ - ⟪bₙ, bₙ⟫ :=
    funext fun t => scatterer_pseudolinear_tdoa (u t) (s t) bₙ b₁
  linarith [(heq ▸ hlhs).unique hrhs]

/-! ### 2. Collinear Velocity Transform & One-Stage Scatterer System (`paper.tex:617-664`) -/

/-- Pack 3-D scatterer position `s` and signed velocity magnitude `sDotMag` into a 4-D state
vector `\tilde x_{n,l}^s` (`paper.tex:659`). -/
def stateVec4 (s : EuclideanSpace ℝ (Fin 3)) (sDotMag : ℝ) : Fin 4 → ℝ :=
  ![s 0, s 1, s 2, sDotMag]

lemma stateVec4_def (s : EuclideanSpace ℝ (Fin 3)) (sDotMag : ℝ) :
    stateVec4 s sDotMag = ![s 0, s 1, s 2, sDotMag] := by rfl

@[simp] lemma stateVec4_zero (s : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    stateVec4 s m 0 = s 0 := by rfl
@[simp] lemma stateVec4_one (s : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    stateVec4 s m 1 = s 1 := by rfl
@[simp] lemma stateVec4_two (s : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    stateVec4 s m 2 = s 2 := by rfl
@[simp] lemma stateVec4_three (s : EuclideanSpace ℝ (Fin 3)) (m : ℝ) :
    stateVec4 s m 3 = m := by rfl

/-- Extract 3-D position from a 4-D collinear scatterer state vector. -/
def state4Pos (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) := vec3 (x 0) (x 1) (x 2)

/-- Extract signed velocity magnitude from a 4-D collinear scatterer state vector. -/
def state4VelMag (x : Fin 4 → ℝ) : ℝ := x 3

lemma state4Pos_def (x : Fin 4 → ℝ) : state4Pos x = vec3 (x 0) (x 1) (x 2) := by rfl
lemma state4VelMag_def (x : Fin 4 → ℝ) : state4VelMag x = x 3 := by rfl

@[simp] lemma state4Pos_stateVec4 (s : EuclideanSpace ℝ (Fin 3)) (sDotMag : ℝ) :
    state4Pos (stateVec4 s sDotMag) = s := by simpa [state4Pos_def] using vec3_eta s

@[simp] lemma state4VelMag_stateVec4 (s : EuclideanSpace ℝ (Fin 3)) (sDotMag : ℝ) :
    state4VelMag (stateVec4 s sDotMag) = sDotMag := by rfl

@[simp] lemma stateVec4_state4Pos_state4VelMag (x : Fin 4 → ℝ) :
    stateVec4 (state4Pos x) (state4VelMag x) = x := by
  ext i; fin_cases i <;> simp [state4Pos_def, state4VelMag_def]

lemma dotProduct_stateVec4 (a : EuclideanSpace ℝ (Fin 3)) (b : ℝ) (x : Fin 4 → ℝ) :
    ![a 0, a 1, a 2, b] ⬝ᵥ x = ⟪a, state4Pos x⟫ + b * state4VelMag x := by
  simp [dotProduct, Fin.sum_univ_four, state4Pos_def, state4VelMag_def, inner_eq_sum_fin3]

/-- Velocity-collinearity transform matrix `T ∈ ℝ^{6 × 4}` (`paper.tex:646`, eq. `t`). -/
def collinearTransform (n_v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 6) (Fin 4) ℝ :=
  ![ ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
     ![0, 0, 0, n_v 0], ![0, 0, 0, n_v 1], ![0, 0, 0, n_v 2] ]

lemma collinearTransform_def (n_v : EuclideanSpace ℝ (Fin 3)) :
    collinearTransform n_v =
      ![ ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
         ![0, 0, 0, n_v 0], ![0, 0, 0, n_v 1], ![0, 0, 0, n_v 2] ] := by rfl

@[simp] lemma collinearTransform_mulVec (n_v : EuclideanSpace ℝ (Fin 3)) (x : Fin 4 → ℝ) :
    collinearTransform n_v *ᵥ x = stateVec6 (state4Pos x) (state4VelMag x • n_v) := by
  ext i; fin_cases i <;> simp [collinearTransform_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, state4Pos_def, state4VelMag_def] <;> ring

lemma collinearTransform_mulVec_stateVec4 (n_v s : EuclideanSpace ℝ (Fin 3)) (sDotMag : ℝ) :
    collinearTransform n_v *ᵥ stateVec4 s sDotMag = stateVec6 s (sDotMag • n_v) := by simp

/-- Right-hand side vector `h^s` of the one-stage scatterer system (`paper.tex:624-628`).
Here `m = ![r_{n1}^s, rDot_{n1}^s, φ^s, θ^s]`. -/
noncomputable def scattererRhsVec (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let r := m 0 + ueRange u b₁; let rDot := m 1 + ueRangeRate u uDot b₁
  let a := unitDir (m 2) (m 3)
  ![r ^ 2 + 2 * r * ⟪a, bₙ⟫ - ⟪u, u⟫ + ⟪bₙ, bₙ⟫, r * rDot + rDot * ⟪a, bₙ⟫ - ⟪uDot, u⟫,
    ⟪azOrthVec (m 2), bₙ⟫, ⟪elOrthVec (m 2) (m 3), bₙ⟫]

lemma scattererRhsVec_def (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) (m : Fin 4 → ℝ) :
    scattererRhsVec u uDot bₙ b₁ m =
      let r := m 0 + ueRange u b₁; let rDot := m 1 + ueRangeRate u uDot b₁
      ![r ^ 2 + 2 * r * ⟪unitDir (m 2) (m 3), bₙ⟫ - ⟪u, u⟫ + ⟪bₙ, bₙ⟫,
        r * rDot + rDot * ⟪unitDir (m 2) (m 3), bₙ⟫ - ⟪uDot, u⟫,
        ⟪azOrthVec (m 2), bₙ⟫, ⟪elOrthVec (m 2) (m 3), bₙ⟫] := by rfl

@[simp] lemma scattererRhsVec_zero (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) (m : Fin 4 → ℝ) :
    scattererRhsVec u uDot bₙ b₁ m 0 = (m 0 + ueRange u b₁) ^ 2 +
      2 * (m 0 + ueRange u b₁) * ⟪unitDir (m 2) (m 3), bₙ⟫ - ⟪u, u⟫ + ⟪bₙ, bₙ⟫ := by rfl
@[simp] lemma scattererRhsVec_one (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) (m : Fin 4 → ℝ) :
    scattererRhsVec u uDot bₙ b₁ m 1 = (m 0 + ueRange u b₁) * (m 1 + ueRangeRate u uDot b₁) +
      (m 1 + ueRangeRate u uDot b₁) * ⟪unitDir (m 2) (m 3), bₙ⟫ - ⟪uDot, u⟫ := by rfl
@[simp] lemma scattererRhsVec_two (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) (m : Fin 4 → ℝ) :
    scattererRhsVec u uDot bₙ b₁ m 2 = ⟪azOrthVec (m 2), bₙ⟫ := by rfl
@[simp] lemma scattererRhsVec_three (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) (m : Fin 4 → ℝ) :
    scattererRhsVec u uDot bₙ b₁ m 3 = ⟪elOrthVec (m 2) (m 3), bₙ⟫ := by rfl

/-- Design matrix `G^s ∈ ℝ^{4 × 6}` of the one-stage scatterer system (`paper.tex:629-635`). -/
noncomputable def scattererDesignMat (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 6) ℝ :=
  let r := m 0 + ueRange u b₁; let rDot := m 1 + ueRangeRate u uDot b₁
  let a := unitDir (m 2) (m 3); let c := azOrthVec (m 2); let d := elOrthVec (m 2) (m 3)
  let v0 := (2 : ℝ) • (bₙ - u + r • a); let v10 := rDot • a - uDot; let v11 := r • a + bₙ - u
  ![ ![v0 0, v0 1, v0 2, 0, 0, 0], ![v10 0, v10 1, v10 2, v11 0, v11 1, v11 2],
     ![c 0, c 1, c 2, 0, 0, 0], ![d 0, d 1, d 2, 0, 0, 0] ]

lemma scattererDesignMat_def (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)) (m : Fin 4 → ℝ) :
    scattererDesignMat u uDot bₙ b₁ m =
      let r := m 0 + ueRange u b₁; let rDot := m 1 + ueRangeRate u uDot b₁
      let a := unitDir (m 2) (m 3); let c := azOrthVec (m 2); let d := elOrthVec (m 2) (m 3)
      let v0 := (2 : ℝ) • (bₙ - u + r • a); let v10 := rDot • a - uDot
      let v11 := r • a + bₙ - u
      ![ ![v0 0, v0 1, v0 2, 0, 0, 0], ![v10 0, v10 1, v10 2, v11 0, v11 1, v11 2],
         ![c 0, c 1, c 2, 0, 0, 0], ![d 0, d 1, d 2, 0, 0, 0] ] := by rfl

@[simp] lemma scattererDesignMat_mulVec_zero (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (x : Fin 6 → ℝ) :
    (scattererDesignMat u uDot bₙ b₁ m *ᵥ x) 0 =
      2 * ⟪bₙ - u + (m 0 + ueRange u b₁) • unitDir (m 2) (m 3), statePos x⟫ := by
  let w := bₙ - u + (m 0 + ueRange u b₁) • unitDir (m 2) (m 3)
  have hdp := dotProduct_stateVec6 ((2 : ℝ) • w) 0 x
  rw [inner_smul_left, conj_trivial, inner_zero_left, add_zero] at hdp
  change (((scattererDesignMat u uDot bₙ b₁ m) 0) ⬝ᵥ x) = 2 * ⟪w, statePos x⟫
  rw [← hdp]; simp [scattererDesignMat_def, w]

@[simp] lemma scattererDesignMat_mulVec_one (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (x : Fin 6 → ℝ) :
    (scattererDesignMat u uDot bₙ b₁ m *ᵥ x) 1 =
      ⟪(m 1 + ueRangeRate u uDot b₁) • unitDir (m 2) (m 3) - uDot, statePos x⟫ +
        ⟪(m 0 + ueRange u b₁) • unitDir (m 2) (m 3) + bₙ - u, stateVel x⟫ := by
  change (((scattererDesignMat u uDot bₙ b₁ m) 1) ⬝ᵥ x) = _
  rw [← dotProduct_stateVec6]; simp [scattererDesignMat_def]

@[simp] lemma scattererDesignMat_mulVec_two (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (x : Fin 6 → ℝ) :
    (scattererDesignMat u uDot bₙ b₁ m *ᵥ x) 2 = ⟪azOrthVec (m 2), statePos x⟫ := by
  have hdp := dotProduct_stateVec6 (azOrthVec (m 2)) 0 x
  rw [inner_zero_left, add_zero] at hdp
  change (((scattererDesignMat u uDot bₙ b₁ m) 2) ⬝ᵥ x) = _
  rw [← hdp]; simp [scattererDesignMat_def]

@[simp] lemma scattererDesignMat_mulVec_three (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (x : Fin 6 → ℝ) :
    (scattererDesignMat u uDot bₙ b₁ m *ᵥ x) 3 = ⟪elOrthVec (m 2) (m 3), statePos x⟫ := by
  have hdp := dotProduct_stateVec6 (elOrthVec (m 2) (m 3)) 0 x
  rw [inner_zero_left, add_zero] at hdp
  change (((scattererDesignMat u uDot bₙ b₁ m) 3) ⬝ᵥ x) = _
  rw [← hdp]; simp [scattererDesignMat_def]

lemma scattererDesignMat_mul_collinearTransform_mulVec
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (m x : Fin 4 → ℝ) :
    (scattererDesignMat u uDot bₙ b₁ m * collinearTransform n_v) *ᵥ x =
      scattererDesignMat u uDot bₙ b₁ m *ᵥ stateVec6 (state4Pos x) (state4VelMag x • n_v) := by
  rw [← Matrix.mulVec_mulVec, collinearTransform_mulVec]

/-- Exact 6-D linear system `h^s = G^s x^s` (`paper.tex:618`, eq. `s12`). -/
theorem scattererExactLinearSystem
    {u uDot s sDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)} {φ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) :
    let mS := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s sDot bₙ b₁, φ, θ]
    scattererRhsVec u uDot bₙ b₁ mS =
      scattererDesignMat u uDot bₙ b₁ mS *ᵥ stateVec6 s sDot := by
  intro mS
  have hs_eq : s = ‖s - bₙ‖ • unitDir φ θ + bₙ := by rw [← hdir]; abel
  have hd₁ : ‖s - bₙ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsb)
  have ha_s : ⟪unitDir φ θ, s⟫ = ‖s - bₙ‖ + ⟪unitDir φ θ, bₙ⟫ := by
    conv_lhs => rw [hs_eq, inner_add_right, inner_smul_right, inner_unitDir_self, mul_one]
  have ha_sDot : ⟪unitDir φ θ, sDot⟫ = ⟪sDot, s - bₙ⟫ / ‖s - bₙ‖ := by
    have h1 : ⟪sDot, s - bₙ⟫ = ‖s - bₙ‖ * ⟪unitDir φ θ, sDot⟫ := by
      conv_lhs => rw [hdir]
      rw [inner_smul_right, real_inner_comm]
    rw [h1]; field_simp [hd₁]
  have hc_s : ⟪azOrthVec φ, s⟫ = ⟪azOrthVec φ, bₙ⟫ := by
    rw [hs_eq, inner_add_right, inner_smul_right, inner_azOrthVec_unitDir, mul_zero, zero_add]
  have hd_s : ⟪elOrthVec φ θ, s⟫ = ⟪elOrthVec φ θ, bₙ⟫ := by
    rw [hs_eq, inner_add_right, inner_smul_right, inner_elOrthVec_unitDir, mul_zero, zero_add]
  have htdoa := scatterer_pseudolinear_tdoa u s bₙ b₁
  have hfdoa := scatterer_pseudolinear_fdoa
    (u := u) (uDot := uDot) (sDot := sDot) (b₁ := b₁) hsb hus
  have hm0 : mS 0 = scattererTdoa u s bₙ b₁ := rfl
  have hm1 : mS 1 = scattererFdoa u uDot s sDot bₙ b₁ := rfl
  have hm2 : mS 2 = φ := rfl; have hm3 : mS 3 = θ := rfl
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, scattererRhsVec_zero, scattererDesignMat_mulVec_zero,
      statePos_stateVec6, hm0, hm2, hm3, inner_add_left, inner_sub_left, inner_smul_left,
      conj_trivial, ha_s]
    dsimp at htdoa; linarith [htdoa]
  · simp only [Fin.mk_one, Fin.isValue, scattererRhsVec_one, scattererDesignMat_mulVec_one,
      statePos_stateVec6, stateVel_stateVec6, hm0, hm1, hm2, hm3, inner_sub_left, inner_add_left,
      inner_smul_left, conj_trivial, ha_s, ha_sDot]
    dsimp at hfdoa; linarith [hfdoa]
  · simp only [Fin.reduceFinMk, Fin.isValue, scattererRhsVec_two,
      scattererDesignMat_mulVec_two, statePos_stateVec6, hm2, hc_s]
  · simp only [Fin.reduceFinMk, Fin.isValue, scattererRhsVec_three,
      scattererDesignMat_mulVec_three, statePos_stateVec6, hm2, hm3, hd_s]

/-- Exact 4-D collinear linear system `h^s = (G^s T) \tilde x^s` (`paper.tex:655`, eq. `s122`). -/
theorem scattererExactLinearSystem_collinear
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) :
    let sDot := sDotMag • n_v
    let mS := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s sDot bₙ b₁, φ, θ]
    scattererRhsVec u uDot bₙ b₁ mS =
      (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v) *ᵥ stateVec4 s sDotMag := by
  intro sDot mS
  rw [← Matrix.mulVec_mulVec, collinearTransform_mulVec_stateVec4]
  exact scattererExactLinearSystem (uDot := uDot) (sDot := sDot) (b₁ := b₁) hsb hus hdir

/-! ### 3. Error Vector, Eq. (s16) Erratum Counterexample & Repair, and `HasFDerivAt` -/

/-- Scatterer pseudolinear error vector `e^s(m, x) = h^s(m) - G^s(m) x` (`paper.tex:668`,
eq. `s14`). -/
noncomputable def scattererErrorVec (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (x : Fin 6 → ℝ) : Fin 4 → ℝ :=
  scattererRhsVec u uDot bₙ b₁ m - scattererDesignMat u uDot bₙ b₁ m *ᵥ x

/-- Collinear 4-D scatterer pseudolinear error vector `h^s(m) - (G^s(m) T) x_4`
(`paper.tex:668`, eq. `s14`). -/
noncomputable def scattererCollinearErrorVec (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (x4 : Fin 4 → ℝ) : Fin 4 → ℝ :=
  scattererRhsVec u uDot bₙ b₁ m -
    (scattererDesignMat u uDot bₙ b₁ m * collinearTransform n_v) *ᵥ x4

lemma scattererErrorVec_def (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (x : Fin 6 → ℝ) : scattererErrorVec u uDot bₙ b₁ m x =
      scattererRhsVec u uDot bₙ b₁ m - scattererDesignMat u uDot bₙ b₁ m *ᵥ x := by rfl

lemma scattererCollinearErrorVec_def (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (x4 : Fin 4 → ℝ) : scattererCollinearErrorVec u uDot bₙ b₁ n_v m x4 =
      scattererRhsVec u uDot bₙ b₁ m -
        (scattererDesignMat u uDot bₙ b₁ m * collinearTransform n_v) *ᵥ x4 := by rfl

lemma scattererCollinearErrorVec_eq_scattererErrorVec
    (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)) (m x4 : Fin 4 → ℝ) :
    scattererCollinearErrorVec u uDot bₙ b₁ n_v m x4 =
      scattererErrorVec u uDot bₙ b₁ m (collinearTransform n_v *ᵥ x4) := by
  rw [scattererCollinearErrorVec_def, scattererErrorVec_def, ← Matrix.mulVec_mulVec]

lemma scattererErrorVec_exact_eq_zero
    {u uDot s sDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)} {φ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) :
    let mS := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s sDot bₙ b₁, φ, θ]
    scattererErrorVec u uDot bₙ b₁ mS (stateVec6 s sDot) = 0 := by
  intro mS; rw [scattererErrorVec_def,
    scattererExactLinearSystem (uDot := uDot) (sDot := sDot) (b₁ := b₁) hsb hus hdir, sub_self]

lemma scattererCollinearErrorVec_exact_eq_zero
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) :
    let mS := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    scattererCollinearErrorVec u uDot bₙ b₁ n_v mS (stateVec4 s sDotMag) = 0 := by
  intro mS
  rw [scattererCollinearErrorVec_eq_scattererErrorVec, collinearTransform_mulVec_stateVec4]
  exact scattererErrorVec_exact_eq_zero (uDot := uDot) (b₁ := b₁) hsb hus hdir

/-- Repaired scatterer error Jacobian `B^s` (`paper.tex:676-684`, eq. `s16`), replacing the
erroneous `\cos^2 \phi` in entry `(1, 2)` by `\cos^2 \theta` with consistent scatterer range
`d₁ = ‖s - bₙ‖` and angular rates `φDot`, `θDot`. -/
noncomputable def scattererErrorJacobian
    (u uDot s sDot bₙ : EuclideanSpace ℝ (Fin 3)) (φ θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d₁ := ‖s - bₙ‖; let d₂ := ‖u - s‖; let r := d₁ + d₂
  let dDot₂ := ⟪uDot - sDot, u - s⟫ / d₂
  let φDot := ⟪azOrthVec φ, sDot⟫ / (d₁ * Real.cos θ); let θDot := ⟪elOrthVec φ θ, sDot⟫ / d₁
  ![ ![2 * d₂, 0, 0, 0], ![dDot₂, d₂, -r * d₁ * φDot * Real.cos θ ^ 2, -r * d₁ * θDot],
     ![0, 0, d₁ * Real.cos θ, 0], ![0, 0, 0, d₁] ]

/-- Literal eq. `(s16)` error Jacobian from `paper.tex:676-680` retaining `\cos^2 \phi` in
entry `(1, 2)`. -/
noncomputable def scattererErrorJacobianLiteral
    (u uDot s sDot bₙ : EuclideanSpace ℝ (Fin 3)) (φ θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let d₁ := ‖s - bₙ‖; let d₂ := ‖u - s‖; let r := d₁ + d₂
  let dDot₂ := ⟪uDot - sDot, u - s⟫ / d₂
  let φDot := ⟪azOrthVec φ, sDot⟫ / (d₁ * Real.cos θ); let θDot := ⟪elOrthVec φ θ, sDot⟫ / d₁
  ![ ![2 * d₂, 0, 0, 0], ![dDot₂, d₂, -r * d₁ * φDot * Real.cos φ ^ 2, -r * d₁ * θDot],
     ![0, 0, d₁ * Real.cos θ, 0], ![0, 0, 0, d₁] ]

lemma scattererErrorJacobian_def (u uDot s sDot bₙ : EuclideanSpace ℝ (Fin 3)) (φ θ : ℝ) :
    scattererErrorJacobian u uDot s sDot bₙ φ θ =
      let d₁ := ‖s - bₙ‖; let d₂ := ‖u - s‖; let r := d₁ + d₂
      let dDot₂ := ⟪uDot - sDot, u - s⟫ / d₂
      let φDot := ⟪azOrthVec φ, sDot⟫ / (d₁ * Real.cos θ); let θDot := ⟪elOrthVec φ θ, sDot⟫ / d₁
      ![ ![2 * d₂, 0, 0, 0], ![dDot₂, d₂, -r * d₁ * φDot * Real.cos θ ^ 2, -r * d₁ * θDot],
         ![0, 0, d₁ * Real.cos θ, 0], ![0, 0, 0, d₁] ] := by rfl

lemma scattererErrorJacobianLiteral_def
    (u uDot s sDot bₙ : EuclideanSpace ℝ (Fin 3)) (φ θ : ℝ) :
    scattererErrorJacobianLiteral u uDot s sDot bₙ φ θ =
      let d₁ := ‖s - bₙ‖; let d₂ := ‖u - s‖; let r := d₁ + d₂
      let dDot₂ := ⟪uDot - sDot, u - s⟫ / d₂
      let φDot := ⟪azOrthVec φ, sDot⟫ / (d₁ * Real.cos θ); let θDot := ⟪elOrthVec φ θ, sDot⟫ / d₁
      ![ ![2 * d₂, 0, 0, 0], ![dDot₂, d₂, -r * d₁ * φDot * Real.cos φ ^ 2, -r * d₁ * θDot],
         ![0, 0, d₁ * Real.cos θ, 0], ![0, 0, 0, d₁] ] := by rfl

private lemma scattererErrorVec_zero_eq (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (s sDot : EuclideanSpace ℝ (Fin 3)) :
    scattererErrorVec u uDot bₙ b₁ m (stateVec6 s sDot) 0 = (m 0 + ueRange u b₁) ^ 2 +
      2 * ((m 0 + ueRange u b₁) * ⟪bₙ - s, unitDir (m 2) (m 3)⟫) -
      (⟪u, u⟫ - ⟪bₙ, bₙ⟫ + 2 * ⟪bₙ - u, s⟫) := by
  simp only [scattererErrorVec_def, Pi.sub_apply, scattererRhsVec_zero,
    scattererDesignMat_mulVec_zero, statePos_stateVec6, inner_add_left, inner_sub_left,
    inner_smul_left, conj_trivial]
  rw [real_inner_comm bₙ (unitDir (m 2) (m 3)), real_inner_comm s (unitDir (m 2) (m 3))]; ring

private lemma scattererErrorVec_one_eq (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (s sDot : EuclideanSpace ℝ (Fin 3)) :
    scattererErrorVec u uDot bₙ b₁ m (stateVec6 s sDot) 1 =
      (m 0 + ueRange u b₁) * (m 1 + ueRangeRate u uDot b₁) +
        (m 1 + ueRangeRate u uDot b₁) * ⟪bₙ - s, unitDir (m 2) (m 3)⟫ -
        (m 0 + ueRange u b₁) * ⟪sDot, unitDir (m 2) (m 3)⟫ -
        (⟪uDot, u⟫ - ⟪uDot, s⟫ + ⟪bₙ - u, sDot⟫) := by
  simp only [scattererErrorVec_def, Pi.sub_apply, scattererRhsVec_one,
    scattererDesignMat_mulVec_one, statePos_stateVec6, stateVel_stateVec6, inner_sub_left,
    inner_add_left, inner_smul_left, conj_trivial]
  rw [real_inner_comm bₙ (unitDir (m 2) (m 3)), real_inner_comm s (unitDir (m 2) (m 3)),
    real_inner_comm sDot (unitDir (m 2) (m 3))]; ring

private lemma scattererErrorVec_two_eq (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (s sDot : EuclideanSpace ℝ (Fin 3)) :
    scattererErrorVec u uDot bₙ b₁ m (stateVec6 s sDot) 2 = ⟪bₙ - s, azOrthVec (m 2)⟫ := by
  simp [scattererErrorVec_def, real_inner_comm bₙ, real_inner_comm s, inner_sub_left]

private lemma scattererErrorVec_three_eq (u uDot bₙ b₁ : EuclideanSpace ℝ (Fin 3))
    (m : Fin 4 → ℝ) (s sDot : EuclideanSpace ℝ (Fin 3)) :
    scattererErrorVec u uDot bₙ b₁ m (stateVec6 s sDot) 3 = ⟪bₙ - s, elOrthVec (m 2) (m 3)⟫ := by
  simp [scattererErrorVec_def, real_inner_comm bₙ, real_inner_comm s, inner_sub_left]

/-- Exact Fréchet derivative of `m ↦ e^s(m, x^s)` at the noiseless measurement vector `m₀`
equals the repaired Jacobian `scattererErrorJacobian` (`paper.tex:672-684`, eq. `s16`). -/
theorem hasFDerivAt_scattererErrorVec
    {u uDot s sDot bₙ b₁ : EuclideanSpace ℝ (Fin 3)} {φ θ : ℝ}
    (hsb : s ≠ bₙ) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) (hcos : Real.cos θ ≠ 0) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s sDot bₙ b₁, φ, θ]
    HasFDerivAt (fun m : Fin 4 → ℝ => scattererErrorVec u uDot bₙ b₁ m (stateVec6 s sDot))
      ((Matrix.mulVecLin (scattererErrorJacobian u uDot s sDot bₙ φ θ)).toContinuousLinearMap)
      m₀ := by
  intro m₀
  let B := scattererErrorJacobian u uDot s sDot bₙ φ θ
  let p : Fin 4 → (Fin 4 → ℝ) →L[ℝ] ℝ := fun i => ContinuousLinearMap.proj i
  have hm02 : m₀ 2 = φ := rfl; have hm03 : m₀ 3 = θ := rfl
  have hr_at : m₀ 0 + ueRange u b₁ = ‖u - s‖ + ‖s - bₙ‖ := by simp [m₀, scattererRange_def]
  have hrDot_at : m₀ 1 + ueRangeRate u uDot b₁ =
      ⟪uDot - sDot, u - s⟫ / ‖u - s‖ + ⟪sDot, s - bₙ⟫ / ‖s - bₙ‖ := by
    simp [m₀, scattererRangeRate_def]
  have hp2 : HasFDerivAt (fun m : Fin 4 → ℝ => m 2) (p 2) m₀ := (p 2).hasFDerivAt
  have hp3 : HasFDerivAt (fun m : Fin 4 → ℝ => m 3) (p 3) m₀ := (p 3).hasFDerivAt
  have hr : HasFDerivAt (fun m : Fin 4 → ℝ => m 0 + ueRange u b₁) (p 0) m₀ :=
    ((p 0).hasFDerivAt (x := m₀)).add_const _
  have hrDot : HasFDerivAt (fun m : Fin 4 → ℝ => m 1 + ueRangeRate u uDot b₁) (p 1) m₀ :=
    ((p 1).hasFDerivAt (x := m₀)).add_const _
  have h23 := hp2.prodMk hp3
  have ha : HasFDerivAt (fun m : Fin 4 → ℝ => unitDir (m 2) (m 3))
      ((p 2).smulRight (Real.cos θ • azOrthVec φ) + (p 3).smulRight (elOrthVec φ θ)) m₀ := by
    have hcomp := (hasFDerivAt_unitDir (m₀ 2) (m₀ 3)).comp m₀ h23; rw [hm02, hm03] at hcomp
    exact hcomp.congr_fderiv (by ext dm; simp [p, ContinuousLinearMap.smulRight_apply])
  have hc : HasFDerivAt (fun m : Fin 4 → ℝ => azOrthVec (m 2))
      ((p 2).smulRight (vec3 (-Real.cos φ) (-Real.sin φ) 0)) m₀ := by
    have hcomp := ((hasDerivAt_azOrthVec (m₀ 2)).hasFDerivAt).comp m₀ hp2; rw [hm02] at hcomp
    exact hcomp.congr_fderiv (by ext dm; simp [p, ContinuousLinearMap.smulRight_apply])
  have hd : HasFDerivAt (fun m : Fin 4 → ℝ => elOrthVec (m 2) (m 3))
      ((p 2).smulRight ((-Real.sin θ) • azOrthVec φ) + (p 3).smulRight (-unitDir φ θ)) m₀ := by
    have hcomp := (hasFDerivAt_elOrthVec (m₀ 2) (m₀ 3)).comp m₀ h23; rw [hm02, hm03] at hcomp
    exact hcomp.congr_fderiv (by ext dm; simp [p, ContinuousLinearMap.smulRight_apply])
  have hd₁_ne : ‖s - bₙ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsb)
  have hbs : bₙ - s = -(‖s - bₙ‖ • unitDir φ θ) := by conv_lhs => rw [← neg_sub s bₙ, hdir]
  have ha_bs : ⟪bₙ - s, unitDir φ θ⟫ = -‖s - bₙ‖ := by simp [hbs, inner_neg_left, inner_smul_left]
  have hc_bs : ⟪bₙ - s, azOrthVec φ⟫ = 0 := by simp [hbs, inner_neg_left, inner_smul_left]
  have hd_bs : ⟪bₙ - s, elOrthVec φ θ⟫ = 0 := by simp [hbs, inner_neg_left, inner_smul_left]
  have ha_sDot : ⟪sDot, unitDir φ θ⟫ = ⟪sDot, s - bₙ⟫ / ‖s - bₙ‖ := by
    have h1 : ⟪sDot, s - bₙ⟫ = ‖s - bₙ‖ * ⟪sDot, unitDir φ θ⟫ := by
      conv_lhs => rw [hdir]; rw [inner_smul_right]
    rw [h1]; field_simp [hd₁_ne]
  have hB1 (dm : Fin 4 → ℝ) : ((Matrix.mulVecLin B).toContinuousLinearMap dm) 1 =
      (⟪uDot - sDot, u - s⟫ / ‖u - s‖) * dm 0 + ‖u - s‖ * dm 1 -
        (‖s - bₙ‖ + ‖u - s‖) * (⟪azOrthVec φ, sDot⟫ * Real.cos θ) * dm 2 -
        (‖s - bₙ‖ + ‖u - s‖) * ⟪elOrthVec φ θ, sDot⟫ * dm 3 := by
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    simp only [Matrix.mulVec, dotProduct, scattererErrorJacobian_def, Nat.succ_eq_add_one,
      Nat.reduceAdd, neg_add_rev, Fin.isValue, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_one, Matrix.cons_val_zero, Fin.sum_univ_four, Matrix.cons_val, B]
    have hφ : ⟪azOrthVec φ, sDot⟫ / (‖s - bₙ‖ * Real.cos θ) * Real.cos θ ^ 2 =
        ⟪azOrthVec φ, sDot⟫ * Real.cos θ / ‖s - bₙ‖ := by rw [sq]; field_simp [hd₁_ne, hcos]
    rw [mul_assoc ((-‖u - s‖ + -‖s - bₙ‖) * ‖s - bₙ‖), hφ]
    set dDot₂ := ⟪uDot - sDot, u - s⟫ / ‖u - s‖; field_simp [hd₁_ne]; ring
  apply hasFDerivAt_pi''; intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · have h_ibs := (innerSL ℝ (bₙ - s)).hasFDerivAt.comp m₀ ha
    refine (((((hr.pow 2).add ((hr.mul h_ibs).const_mul 2)).sub_const
      (⟪u, u⟫ - ⟪bₙ, bₙ⟫ + 2 * ⟪bₙ - u, s⟫))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun m => by
        rw [scattererErrorVec_zero_eq]; rfl)).congr_fderiv ?_
    ext dm; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply, innerSL_apply_apply,
      smul_eq_mul, hm02, hm03, hr_at, ha_bs, hc_bs, hd_bs, inner_add_right, inner_smul_right, p]
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    simp [scattererErrorJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · have h_ibs := (innerSL ℝ (bₙ - s)).hasFDerivAt.comp m₀ ha
    have h_isDot := (innerSL ℝ sDot).hasFDerivAt.comp m₀ ha
    refine (((((hr.mul hrDot).add (hrDot.mul h_ibs)).sub (hr.mul h_isDot)).sub_const
      (⟪uDot, u⟫ - ⟪uDot, s⟫ + ⟪bₙ - u, sDot⟫)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun m => by
        rw [scattererErrorVec_one_eq]; rfl)).congr_fderiv ?_
    ext dm; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sub_apply,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Function.comp_apply,
      innerSL_apply_apply, smul_eq_mul, hm02, hm03, hr_at, hrDot_at, ha_bs, hc_bs, hd_bs,
      ha_sDot, inner_add_right, inner_smul_right, p]
    rw [real_inner_comm (azOrthVec φ) sDot, real_inner_comm (elOrthVec φ θ) sDot, hB1 dm]
    set dDot₂ := ⟪uDot - sDot, u - s⟫ / ‖u - s‖; field_simp [hd₁_ne]; ring
  · refine (((innerSL ℝ (bₙ - s)).hasFDerivAt.comp m₀ hc).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun m => by
        rw [scattererErrorVec_two_eq]; rfl)).congr_fderiv ?_
    ext dm; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hbs, inner_neg_left,
      inner_smul_left, inner_smul_right, conj_trivial, inner_unitDir_azOrthVec_deriv, p]
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    simp [scattererErrorJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  · refine (((innerSL ℝ (bₙ - s)).hasFDerivAt.comp m₀ hd).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun m => by
        rw [scattererErrorVec_three_eq]; rfl)).congr_fderiv ?_
    ext dm; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
      inner_neg_right, hbs, inner_neg_left, inner_smul_left, conj_trivial,
      inner_unitDir_azOrthVec, inner_unitDir_self, p]
    rw [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    simp [scattererErrorJacobian_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Collinear 4-D form of `hasFDerivAt_scattererErrorVec`. -/
theorem hasFDerivAt_scattererCollinearErrorVec
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    (hsb : s ≠ bₙ) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) (hcos : Real.cos θ ≠ 0) :
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    HasFDerivAt
      (fun m : Fin 4 → ℝ => scattererCollinearErrorVec u uDot bₙ b₁ n_v m (stateVec4 s sDotMag))
      ((Matrix.mulVecLin
        (scattererErrorJacobian u uDot s (sDotMag • n_v) bₙ φ θ)).toContinuousLinearMap)
      m₀ := by
  intro m₀
  refine (hasFDerivAt_scattererErrorVec (u := u) (uDot := uDot) (s := s)
    (sDot := sDotMag • n_v) (bₙ := bₙ) (b₁ := b₁) hsb hdir hcos).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun m => ?_)
  dsimp only
  rw [scattererCollinearErrorVec_eq_scattererErrorVec, collinearTransform_mulVec_stateVec4]

/-- **Source erratum refutation for eq. `(s16)` (`paper.tex:678`)**: on a concrete valid 3-D
single-bounce configuration (`sDot = 5 • uDot`, `φ = 0`, `θ = arcsin(4/5)`), the literal
`cos^2 φ` entry `-r^s d₁ φDot^s cos^2 φ^s` of `paper.tex:678` is NOT the Fréchet derivative of
`m ↦ e^s(m, x^s)` at `m₀`. -/
theorem eq_s16_literal_counterexample :
    let bₙ := vec3 0 0 0; let b₁ := vec3 1 0 0; let u := vec3 0 5 0; let uDot := vec3 0 1 0
    let s := vec3 3 0 4; let sDot := (5 : ℝ) • uDot; let φ : ℝ := 0
    let θ : ℝ := Real.arcsin (4 / 5)
    let m₀ := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s sDot bₙ b₁, φ, θ]
    s ≠ bₙ ∧ u ≠ s ∧ u ≠ b₁ ∧ s - bₙ = ‖s - bₙ‖ • unitDir φ θ ∧ Real.cos θ ≠ 0 ∧
      ¬ HasFDerivAt
          (fun m : Fin 4 → ℝ => scattererErrorVec u uDot bₙ b₁ m (stateVec6 s sDot))
          ((Matrix.mulVecLin
            (scattererErrorJacobianLiteral u uDot s sDot bₙ φ θ)).toContinuousLinearMap)
          m₀ := by
  intro bₙ b₁ u uDot s sDot φ θ m₀
  have hsb : s ≠ bₙ := fun h => by have := congrArg (· 0) h; simp [s, bₙ] at this
  have hus : u ≠ s := fun h => by have := congrArg (· 0) h; simp [u, s] at this
  have hub : u ≠ b₁ := fun h => by have := congrArg (· 0) h; simp [u, b₁] at this
  have hd₁ : ‖s - bₙ‖ = 5 := by
    have hsq : ‖s - bₙ‖ ^ 2 = 25 := by rw [norm_sq_eq_sum_fin3]; simp [s, bₙ]; norm_num
    nlinarith [norm_nonneg (s - bₙ)]
  have hsinθ : Real.sin θ = 4 / 5 := Real.sin_arcsin (by norm_num) (by norm_num)
  have hcosθ : Real.cos θ = 3 / 5 := by
    have h9 : (1 - (4 / 5 : ℝ) ^ 2) = (3 / 5) ^ 2 := by norm_num
    dsimp [θ]; rw [Real.cos_arcsin, h9, Real.sqrt_sq (by norm_num)]
  have hcosθ_ne : Real.cos θ ≠ 0 := by rw [hcosθ]; norm_num
  have hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ := by
    rw [hd₁]; ext i; fin_cases i <;> simp [s, bₙ, unitDir_def, φ, hsinθ, hcosθ] <;> norm_num
  refine ⟨hsb, hus, hub, hdir, hcosθ_ne, fun hLit => ?_⟩
  have hRep := hasFDerivAt_scattererErrorVec (u := u) (uDot := uDot) (s := s) (sDot := sDot)
    (bₙ := bₙ) (b₁ := b₁) hsb hdir hcosθ_ne
  have h12 : scattererErrorJacobianLiteral u uDot s sDot bₙ φ θ 1 2 =
      scattererErrorJacobian u uDot s sDot bₙ φ θ 1 2 := by
    simpa [LinearMap.coe_toContinuousLinearMap', Matrix.coe_mulVecLin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] using congrFun (DFunLike.congr_fun (hLit.unique hRep) ![0, 0, 1, 0]) 1
  have hφDot : ⟪azOrthVec φ, sDot⟫ / (‖s - bₙ‖ * Real.cos θ) = 5 / 3 := by
    rw [hd₁, hcosθ]; simp [φ, sDot, uDot, azOrthVec_def, smul_vec3]; norm_num
  have hr_pos : 0 < ‖s - bₙ‖ + ‖u - s‖ :=
    add_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hsb)) (norm_pos_iff.mpr (sub_ne_zero.mpr hus))
  simp only [scattererErrorJacobianLiteral_def, scattererErrorJacobian_def, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one] at h12
  have hcosφ : Real.cos φ = 1 := by simp [φ]
  rw [hφDot, hd₁, hcosθ, hcosφ] at h12; nlinarith [hr_pos]

/-! ### 4. Jacobian Invertibility, Positive-Definite Weighting, and Algorithm 1(c) -/

/-- Exact determinant of the repaired scatterer error Jacobian (`paper.tex:676-680`). -/
theorem det_scattererErrorJacobian
    (u uDot s sDot bₙ : EuclideanSpace ℝ (Fin 3)) (φ θ : ℝ) :
    (scattererErrorJacobian u uDot s sDot bₙ φ θ).det =
      2 * ‖u - s‖ ^ 2 * ‖s - bₙ‖ ^ 2 * Real.cos θ := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [scattererErrorJacobian_def, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]; ring

/-- `scattererErrorJacobian` is invertible whenever `s ≠ bₙ`, `u ≠ s`, and `cos θ ≠ 0`. -/
theorem isUnit_scattererErrorJacobian
    {u uDot s sDot bₙ : EuclideanSpace ℝ (Fin 3)} {φ θ : ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hcos : Real.cos θ ≠ 0) :
    IsUnit (scattererErrorJacobian u uDot s sDot bₙ φ θ) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_scattererErrorJacobian, isUnit_iff_ne_zero]
  simp [sub_ne_zero, hsb, hus, hcos]

/-- Linearized scatterer error covariance matrix `B^s Q^s (B^s)ᵀ` (`paper.tex:696`). -/
def scattererErrorCov (B Q : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ := B * Q * Bᵀ

lemma scattererErrorCov_def (B Q : Matrix (Fin 4) (Fin 4) ℝ) :
    scattererErrorCov B Q = B * Q * Bᵀ := by rfl

/-- When `Q` is positive definite and `B` is invertible, `B Q Bᵀ` is positive definite
(`paper.tex:696`). -/
theorem posDef_scattererErrorCov {B Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hB : IsUnit B) : (scattererErrorCov B Q).PosDef := by
  let _ : Invertible B := hB.invertible
  have hB_inj : Function.Injective B.vecMul := fun v₁ v₂ hv => by
    simpa [Matrix.vecMul_vecMul] using congrArg (fun v => v ᵥ* B⁻¹) hv
  rw [scattererErrorCov_def, ← Matrix.conjTranspose_eq_transpose_of_trivial B]
  exact hQ.mul_mul_conjTranspose_same hB_inj

/-- Single-scatterer closed-form WLS step `x4 = ((G^s T)ᵀ W (G^s T))⁻¹ (G^s T)ᵀ W h^s`
(`paper.tex:689`, eq. `s17`). -/
noncomputable def scattererWlsStep (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (W : Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4 → ℝ) : Fin 4 → ℝ :=
  wlsEstimate W (scattererDesignMat u uDot bₙ b₁ m * collinearTransform n_v)
    (scattererRhsVec u uDot bₙ b₁ m)

lemma scattererWlsStep_def (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (W : Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4 → ℝ) : scattererWlsStep u uDot bₙ b₁ n_v W m =
      wlsEstimate W (scattererDesignMat u uDot bₙ b₁ m * collinearTransform n_v)
        (scattererRhsVec u uDot bₙ b₁ m) := by rfl

theorem scattererWlsStep_eq_glsEstimator (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    {W : Matrix (Fin 4) (Fin 4) ℝ} (hW : IsUnit W) (m : Fin 4 → ℝ) :
    scattererWlsStep u uDot bₙ b₁ n_v W m = ProbabilityTheory.glsEstimator W⁻¹
      (scattererDesignMat u uDot bₙ b₁ m * collinearTransform n_v)
      (scattererRhsVec u uDot bₙ b₁ m) := wlsEstimate_eq_glsEstimator hW _ _

/-- Exact noiseless recovery of `stateVec4 s sDotMag` by `scattererWlsStep` (`paper.tex:689`). -/
theorem scattererWlsStep_exact
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {W : Matrix (Fin 4) (Fin 4) ℝ}
    (hsb : s ≠ bₙ) (hus : u ≠ s) (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ)
    (hInv : let mS := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      IsUnit ((scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v)ᵀ * W *
        (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v))) :
    let mS := ![scattererTdoa u s bₙ b₁, scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
    scattererWlsStep u uDot bₙ b₁ n_v W mS = stateVec4 s sDotMag := by
  intro mS; rw [scattererWlsStep_def,
    scattererExactLinearSystem_collinear (uDot := uDot) (b₁ := b₁) hsb hus hdir]
  exact wlsEstimate_mulVec_exact hInv (stateVec4 s sDotMag)

/-- One covariance-reweighting update of Algorithm 1(c) (`paper.tex:742-746`): form `B^s` from the
current 4-D estimate `(sHat, sDotMagHat • n_v)`, set `W = (B^s Q^s (B^s)ᵀ)⁻¹`, and re-solve
`scattererWlsStep`. -/
noncomputable def scattererAlg1cUpdate (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (m x4 : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let sHat := state4Pos x4; let sDotHat := state4VelMag x4 • n_v
  let B := scattererErrorJacobian u uDot sHat sDotHat bₙ
    (Complex.arg ⟨(sHat - bₙ) 0, (sHat - bₙ) 1⟩) (elChart (sHat - bₙ))
  scattererWlsStep u uDot bₙ b₁ n_v (scattererErrorCov B Q)⁻¹ m

lemma scattererAlg1cUpdate_def (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (m x4 : Fin 4 → ℝ) :
    scattererAlg1cUpdate u uDot bₙ b₁ n_v Q m x4 =
      let sHat := state4Pos x4; let sDotHat := state4VelMag x4 • n_v
      let B := scattererErrorJacobian u uDot sHat sDotHat bₙ
        (Complex.arg ⟨(sHat - bₙ) 0, (sHat - bₙ) 1⟩) (elChart (sHat - bₙ))
      scattererWlsStep u uDot bₙ b₁ n_v (scattererErrorCov B Q)⁻¹ m := by rfl

/-- `k`-step Algorithm 1(c) scatterer localization iteration starting from `W₀ = Q⁻¹`
(`paper.tex:741-746`). -/
noncomputable def scattererAlg1cStep (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4 → ℝ) (k : ℕ) : Fin 4 → ℝ :=
  (scattererAlg1cUpdate u uDot bₙ b₁ n_v Q m)^[k] (scattererWlsStep u uDot bₙ b₁ n_v Q⁻¹ m)

lemma scattererAlg1cStep_zero (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4 → ℝ) :
    scattererAlg1cStep u uDot bₙ b₁ n_v Q m 0 = scattererWlsStep u uDot bₙ b₁ n_v Q⁻¹ m := by rfl

lemma scattererAlg1cStep_succ (u uDot bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3))
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4 → ℝ) (k : ℕ) :
    scattererAlg1cStep u uDot bₙ b₁ n_v Q m (k + 1) =
      scattererAlg1cUpdate u uDot bₙ b₁ n_v Q m (scattererAlg1cStep u uDot bₙ b₁ n_v Q m k) := by
  rw [scattererAlg1cStep, Function.iterate_succ_apply', ← scattererAlg1cStep]

private lemma cos_elChart_ne_zero {p : EuclideanSpace ℝ (Fin 3)} {d φ θ : ℝ}
    (hd : d ≠ 0) (hp : p = d • unitDir φ θ) (hcos : Real.cos θ ≠ 0) :
    Real.cos (elChart p) ≠ 0 := by
  have hnorm : ‖p‖ = |d| := by rw [hp, norm_smul, norm_unitDir, mul_one, Real.norm_eq_abs]
  have hp2 : p 2 / ‖p‖ = (d / |d|) * Real.sin θ := by
    rw [hnorm, hp]; simp only [unitDir_def, PiLp.smul_apply, smul_eq_mul, vec3_apply_two]; ring
  rw [elChart_def, Real.cos_arcsin, hp2, mul_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 hd),
    one_mul, ← Real.cos_sq']
  intro h0; have := congrArg (· ^ 2) h0
  rw [Real.sq_sqrt (sq_nonneg _), zero_pow (by norm_num)] at this
  exact hcos (sq_eq_zero_iff.mp this)

/-- Exact noiseless fixed-point recovery along all `k` iterations of Algorithm 1(c)
(`paper.tex:741-746`). -/
theorem scattererAlg1cStep_exact
    {u uDot s bₙ b₁ n_v : EuclideanSpace ℝ (Fin 3)} {sDotMag φ θ : ℝ}
    {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q.PosDef) (hsb : s ≠ bₙ) (hus : u ≠ s)
    (hdir : s - bₙ = ‖s - bₙ‖ • unitDir φ θ) (hcos : Real.cos θ ≠ 0)
    (hGT : let mS := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      Function.Injective (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v).mulVec) :
    ∀ k : ℕ, let mS := ![scattererTdoa u s bₙ b₁,
        scattererFdoa u uDot s (sDotMag • n_v) bₙ b₁, φ, θ]
      scattererAlg1cStep u uDot bₙ b₁ n_v Q mS k = stateVec4 s sDotMag := by
  intro k mS
  have gram_isUnit : ∀ {W : Matrix (Fin 4) (Fin 4) ℝ}, W.PosDef → IsUnit
      ((scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v)ᵀ * W *
        (scattererDesignMat u uDot bₙ b₁ mS * collinearTransform n_v)) := fun hW => by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hW.conjTranspose_mul_mul_same hGT).isUnit
  induction k with
  | zero =>
    rw [scattererAlg1cStep_zero]
    exact scattererWlsStep_exact hsb hus hdir (gram_isUnit hQ.inv)
  | succ k ih =>
    rw [scattererAlg1cStep_succ, ih, scattererAlg1cUpdate_def]
    simp only [state4Pos_stateVec4, state4VelMag_stateVec4]
    have hcos_el := cos_elChart_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hsb)) hdir hcos
    have hB := isUnit_scattererErrorJacobian (u := u) (uDot := uDot)
      (sDot := sDotMag • n_v) (φ := Complex.arg ⟨(s - bₙ) 0, (s - bₙ) 1⟩) hsb hus hcos_el
    exact scattererWlsStep_exact hsb hus hdir (gram_isUnit (posDef_scattererErrorCov hQ hB).inv)

end Papers.arxiv_2103_11122
