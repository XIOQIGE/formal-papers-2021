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

public import PaperLib.Statistics.LinearModel.GeneralizedLeastSquares
public import Papers.arxiv_2103_11122.NNModel
public import Papers.arxiv_2103_11122.ScattererAsymptotics
public import Papers.arxiv_2103_11122.ScattererCRLB
public import Papers.arxiv_2103_11122.UEAlg1bAsymptotics
public import Papers.arxiv_2103_11122.UECRLB

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Concrete Section VI Scenarios, Covariance Matrices, and Joint Non-Vacuity Witnesses

Formalization of Table I RRH locations, eq. `(mm)` measurement noise covariances, and joint
non-vacuity witnesses for the Section VI numerical scenarios from
`paper.tex` (`arXiv:2103.11122v1`).

## Main declarations

* `rrhTable`, `rrhSub6`, `uTrue`, `uDotTrue`, `sTrue`, `sDotMagTrue`, `n_vTrue`:
  Table I 18-RRH geometry, 6-RRH LOS subset (`N_a = 6`), and Section VI UE/scatterer true states.
* `ueBlockNoiseCov`, `posDef_ueBlockNoiseCov`, `scattererDiagNoiseCov`,
  `posDef_scattererDiagNoiseCov`: eq. `(mm)` block-diagonal Gaussian noise covariances.
* `scattererSectionVI_nonvacuity`, `scattererSectionVI_guarantees`: simultaneous verification of
  all geometric, collinear-rank, Jacobian, covariance, Alg. 1(c), CRLB, and BLUE hypotheses.
* `ueSectionVI_nonvacuity`, `ueSectionVI_alg1b_guarantees`, `ueSectionVI_crlb_guarantees`:
  simultaneous verification of all UE 6-RRH LOS geometry, full column rank `G₀` and `D₀`,
  Jacobian, covariance, Alg. 1(b), CRLB attainment, and BLUE optimality hypotheses.
* `nnSectionVI_nonvacuity`, `ennSectionVI_nonvacuity`: concrete non-degenerate
  `NeuralNetwork.ANN` and ensemble NN-WLS / ENN-A-WLS / ENN-B-WLS non-vacuity and exact recovery
  witnesses.

## Source correspondence (`paper.tex`, `arXiv:2103.11122v1`)

* Table I (`\label{Tbs}`, `paper.tex:929-946`): `rrhTable`, `rrhSub6`.
* Section VI-A (`\label{wls}`, `paper.tex:957-972, 1069, 1081-1082`, eq. `mm`):
  `uTrue`, `uDotTrue`, `sTrue`, `sDotMagTrue`, `ueBlockNoiseCov`, `scattererDiagNoiseCov`.
* Section VI-B (`paper.tex:1144-1145, 1300, 1309-1310`): `nnSectionVI_nonvacuity`,
  `ennSectionVI_nonvacuity`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2103_11122

/-! ### 1. Table I RRH Geometry, Section VI True States, and Eq. (mm) Noise Covariances -/

/-- All 18 RRH 3-D positions in meters from Table I (`paper.tex:929-946`). -/
def rrhTable : Fin 18 → EuclideanSpace ℝ (Fin 3) :=
  ![vec3 235.5042 389.5038 26, vec3 287.5042 389.5038 32,
    vec3 235.5042 489.5038 10, vec3 287.5042 489.5038 40,
    vec3 235.5042 589.5038 14, vec3 287.5042 589.5038 50,
    vec3 235.5042 851.5038 26, vec3 287.5042 851.5038 26,
    vec3 235.5042 651.5038 26, vec3 287.5042 651.5038 26,
    vec3 235.5042 751.5038 26, vec3 287.5042 751.5038 26,
    vec3 235.5042 851.5038 26, vec3 287.5042 851.5038 26,
    vec3 235.5042 951.5038 26, vec3 287.5042 951.5038 26,
    vec3 235.5042 1051.5038 26, vec3 287.5042 1051.5038 26]

lemma rrhTable_def :
    rrhTable =
      ![vec3 235.5042 389.5038 26, vec3 287.5042 389.5038 32,
        vec3 235.5042 489.5038 10, vec3 287.5042 489.5038 40,
        vec3 235.5042 589.5038 14, vec3 287.5042 589.5038 50,
        vec3 235.5042 851.5038 26, vec3 287.5042 851.5038 26,
        vec3 235.5042 651.5038 26, vec3 287.5042 651.5038 26,
        vec3 235.5042 751.5038 26, vec3 287.5042 751.5038 26,
        vec3 235.5042 851.5038 26, vec3 287.5042 851.5038 26,
        vec3 235.5042 951.5038 26, vec3 287.5042 951.5038 26,
        vec3 235.5042 1051.5038 26, vec3 287.5042 1051.5038 26] := by rfl

/-- First 6 RRH positions from Table I (`N_a = 6`, `paper.tex:931-938, 1069`). -/
def rrhSub6 : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  fun j => rrhTable ⟨j.1, by omega⟩

lemma rrhSub6_def : rrhSub6 = fun j => rrhTable ⟨j.1, by omega⟩ := by rfl

@[simp] lemma rrhSub6_zero : rrhSub6 0 = vec3 235.5042 389.5038 26 := by rfl
@[simp] lemma rrhSub6_one : rrhSub6 1 = vec3 287.5042 389.5038 32 := by rfl
@[simp] lemma rrhSub6_two : rrhSub6 2 = vec3 235.5042 489.5038 10 := by rfl
@[simp] lemma rrhSub6_three : rrhSub6 3 = vec3 287.5042 489.5038 40 := by rfl
@[simp] lemma rrhSub6_four : rrhSub6 4 = vec3 235.5042 589.5038 14 := by rfl
@[simp] lemma rrhSub6_five : rrhSub6 5 = vec3 287.5042 589.5038 50 := by rfl

/-- Section VI true UE position `u^∘ = [250, 450, 0]^T` in meters (`paper.tex:957`). -/
def uTrue : EuclideanSpace ℝ (Fin 3) := vec3 250 450 0

lemma uTrue_def : uTrue = vec3 250 450 0 := by rfl

/-- Section VI true UE velocity `uDot^∘ = [-10, 2, 5]^T` in m/s (`paper.tex:957`). -/
def uDotTrue : EuclideanSpace ℝ (Fin 3) := vec3 (-10) 2 5

lemma uDotTrue_def : uDotTrue = vec3 (-10) 2 5 := by rfl

/-- Section VI true scatterer position `s^∘ = [240, 600, -19]^T` in meters (`paper.tex:1081`). -/
def sTrue : EuclideanSpace ℝ (Fin 3) := vec3 240 600 (-19)

lemma sTrue_def : sTrue = vec3 240 600 (-19) := by rfl

/-- Section VI true scatterer speed magnitude `5` m/s (`paper.tex:1082`). -/
def sDotMagTrue : ℝ := 5

lemma sDotMagTrue_def : sDotMagTrue = 5 := by rfl

/-- Unit velocity direction `n_v = uDotTrue / ‖uDotTrue‖` shared by the scatterer
(`paper.tex:1082`). -/
noncomputable def n_vTrue : EuclideanSpace ℝ (Fin 3) := ‖uDotTrue‖⁻¹ • uDotTrue

lemma n_vTrue_def : n_vTrue = ‖uDotTrue‖⁻¹ • uDotTrue := by rfl

lemma norm_uDotTrue_sq : ‖uDotTrue‖ ^ 2 = 129 := by
  rw [norm_sq_eq_sum_fin3, uDotTrue_def]
  simp only [vec3_apply_zero, vec3_apply_one, vec3_apply_two]
  norm_num

lemma norm_uDotTrue_pos : 0 < ‖uDotTrue‖ := by
  have hsq := norm_uDotTrue_sq
  nlinarith [norm_nonneg uDotTrue]

lemma norm_n_vTrue : ‖n_vTrue‖ = 1 := by
  rw [n_vTrue_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ norm_uDotTrue_pos.ne']

/-- Eq. `(mm)` block-diagonal UE measurement noise covariance
`blkdiag(Q_d^(N - 1), Q_a^N)` with `Q_d = diag(δ_d², (0.1 δ_d)²)` and `Q_a = diag(δ_a², δ_a²)`
(`paper.tex:963-970`). -/
def ueBlockNoiseCov {N : ℕ} (δ_d δ_a : ℝ) : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ :=
  Matrix.diagonal fun idx => match idx with
    | Sum.inl (_, k) => if k = 0 then δ_d ^ 2 else (0.1 * δ_d) ^ 2
    | Sum.inr (_, _) => δ_a ^ 2

lemma ueBlockNoiseCov_def {N : ℕ} (δ_d δ_a : ℝ) :
    ueBlockNoiseCov (N := N) δ_d δ_a = Matrix.diagonal fun idx => match idx with
      | Sum.inl (_, k) => if k = 0 then δ_d ^ 2 else (0.1 * δ_d) ^ 2
      | Sum.inr (_, _) => δ_a ^ 2 := by rfl

theorem posDef_ueBlockNoiseCov {N : ℕ} {δ_d δ_a : ℝ} (hd : 0 < δ_d) (ha : 0 < δ_a) :
    (ueBlockNoiseCov (N := N) δ_d δ_a).PosDef := by
  rw [ueBlockNoiseCov_def]
  refine Matrix.PosDef.diagonal ?_
  rintro (⟨_, k⟩ | ⟨_, _⟩)
  · fin_cases k <;> dsimp <;> positivity
  · dsimp; positivity

/-- Eq. `(mm)` diagonal scatterer noise covariance `Q^s = diag(δ_d², (0.1 δ_d)², δ_a², δ_a²)`
(`paper.tex:972`). -/
def scattererDiagNoiseCov (δ_d δ_a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![δ_d ^ 2, (0.1 * δ_d) ^ 2, δ_a ^ 2, δ_a ^ 2]

lemma scattererDiagNoiseCov_def (δ_d δ_a : ℝ) :
    scattererDiagNoiseCov δ_d δ_a =
      Matrix.diagonal ![δ_d ^ 2, (0.1 * δ_d) ^ 2, δ_a ^ 2, δ_a ^ 2] := by rfl

theorem posDef_scattererDiagNoiseCov {δ_d δ_a : ℝ} (hd : 0 < δ_d) (ha : 0 < δ_a) :
    (scattererDiagNoiseCov δ_d δ_a).PosDef := by
  rw [scattererDiagNoiseCov_def]
  refine Matrix.PosDef.diagonal fun i => ?_
  fin_cases i <;> dsimp <;> positivity

/-! ### 2. Scatterer Section VI Joint Non-Vacuity Witness -/

private lemma off_z_axis_spherical {p : EuclideanSpace ℝ (Fin 3)}
    (hxy : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    p ≠ 0 ∧ elChart p ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      0 < Real.cos (elChart p) ∧ p = ‖p‖ • unitDir (vecAzimuth p) (elChart p) := by
  have hp : p ≠ 0 := fun h0 => hxy (by simp [h0])
  have hnorm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hxy_pos : 0 < p 0 ^ 2 + p 1 ^ 2 := lt_of_le_of_ne (by positivity) hxy.symm
  have hp2_lt : p 2 ^ 2 < ‖p‖ ^ 2 := by
    rw [norm_sq_eq_sum_fin3]
    linarith
  have habs : |p 2| < ‖p‖ := by
    have hsq := sq_lt_sq.mp hp2_lt
    rwa [abs_of_pos hnorm_pos] at hsq
  have hdiv : |p 2 / ‖p‖| < 1 := by
    rw [abs_div, abs_of_pos hnorm_pos]
    exact (div_lt_one hnorm_pos).mpr habs
  have hmem : elChart p ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    rw [elChart_def]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hdiv).1,
      Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hdiv).2⟩
  exact ⟨hp, hmem, Real.cos_pos_of_mem_Ioo hmem, (unitDir_vecAzimuth_elChart hxy).1⟩

/-- Joint Section VI non-vacuity witness for the single-bounce scatterer model (`paper.tex:931-957,
972, 1081-1082`) at `bₙ = rrhSub6 1`, `b₁ = rrhSub6 0`, and noise level `ρ = 1`
(`δ_d = 0.22`, `δ_a = 0.0175`): all geometric, collinear-rank, Jacobian, and covariance
hypotheses hold simultaneously. -/
theorem scattererSectionVI_nonvacuity :
    let bₙ := rrhSub6 1
    let b₁ := rrhSub6 0
    let φ := vecAzimuth (sTrue - bₙ)
    let θ := elChart (sTrue - bₙ)
    let Q := scattererDiagNoiseCov (0.22 : ℝ) (0.0175 : ℝ)
    let m₀ := ![scattererTdoa uTrue sTrue bₙ b₁,
      scattererFdoa uTrue uDotTrue sTrue (sDotMagTrue • n_vTrue) bₙ b₁, φ, θ]
    sTrue ≠ bₙ ∧ uTrue ≠ sTrue ∧ uTrue ≠ b₁ ∧
      θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧ 0 < Real.cos θ ∧
      sTrue - bₙ = ‖sTrue - bₙ‖ • unitDir φ θ ∧
      ‖uTrue - sTrue‖ + ⟪sTrue - uTrue, unitDir φ θ⟫ ≠ 0 ∧
      ⟪(sTrue - uTrue) + ‖uTrue - sTrue‖ • unitDir φ θ, n_vTrue⟫ ≠ 0 ∧
      Function.Injective
        (scattererDesignMat uTrue uDotTrue bₙ b₁ m₀ * collinearTransform n_vTrue).mulVec ∧
      IsUnit (scattererMeasJacobian uTrue uDotTrue sTrue bₙ n_vTrue sDotMagTrue φ θ) ∧
      IsUnit (scattererErrorJacobian uTrue uDotTrue sTrue (sDotMagTrue • n_vTrue) bₙ φ θ) ∧
      Q.PosDef := by
  intro bₙ b₁ φ θ Q m₀
  have hxy : (sTrue - bₙ) 0 ^ 2 + (sTrue - bₙ) 1 ^ 2 ≠ 0 := by
    simp only [sTrue_def, bₙ, rrhSub6_one, vec3_sub, vec3_apply_zero, vec3_apply_one]
    norm_num
  obtain ⟨hsb_ne, hθ, hcos, hdir⟩ := off_z_axis_spherical hxy
  have hsb : sTrue ≠ bₙ := sub_ne_zero.mp hsb_ne
  have hus : uTrue ≠ sTrue := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp [uTrue_def, sTrue_def] at h0
  have hub1 : uTrue ≠ b₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp [uTrue_def, b₁, rrhSub6_zero] at h0
    norm_num at h0
  have hd₁_pos : 0 < ‖sTrue - bₙ‖ := norm_pos_iff.mpr hsb_ne
  have hd₂_pos : 0 < ‖uTrue - sTrue‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hus)
  have ha_eq : unitDir φ θ = ‖sTrue - bₙ‖⁻¹ • (sTrue - bₙ) := by
    calc unitDir φ θ = (‖sTrue - bₙ‖⁻¹ * ‖sTrue - bₙ‖) • unitDir φ θ := by
          rw [inv_mul_cancel₀ hd₁_pos.ne', one_smul]
      _ = ‖sTrue - bₙ‖⁻¹ • (‖sTrue - bₙ‖ • unitDir φ θ) := (smul_smul _ _ _).symm
      _ = ‖sTrue - bₙ‖⁻¹ • (sTrue - bₙ) := by rw [← hdir]
  have hinner_su_sb : 0 < ⟪sTrue - uTrue, sTrue - bₙ⟫ := by
    simp only [sTrue_def, uTrue_def, bₙ, rrhSub6_one, vec3_sub, vec3_inner]
    norm_num
  have hcol : ‖uTrue - sTrue‖ + ⟪sTrue - uTrue, unitDir φ θ⟫ ≠ 0 := by
    have hpos : 0 < ‖uTrue - sTrue‖ + ⟪sTrue - uTrue, unitDir φ θ⟫ := by
      rw [ha_eq, inner_smul_right]
      exact add_pos hd₂_pos (mul_pos (inv_pos.mpr hd₁_pos) hinner_su_sb)
    exact hpos.ne'
  have hinner_su_udot : 0 < ⟪sTrue - uTrue, uDotTrue⟫ := by
    simp only [sTrue_def, uTrue_def, uDotTrue_def, vec3_sub, vec3_inner]
    norm_num
  have hinner_sb_udot : 0 < ⟪sTrue - bₙ, uDotTrue⟫ := by
    simp only [sTrue_def, bₙ, rrhSub6_one, uDotTrue_def, vec3_sub, vec3_inner]
    norm_num
  have hvel : ⟪(sTrue - uTrue) + ‖uTrue - sTrue‖ • unitDir φ θ, n_vTrue⟫ ≠ 0 := by
    have hpos : 0 < ⟪(sTrue - uTrue) + ‖uTrue - sTrue‖ • unitDir φ θ, n_vTrue⟫ := by
      rw [n_vTrue_def, ha_eq, smul_smul, inner_smul_right, inner_add_left, inner_smul_left,
        conj_trivial]
      exact mul_pos (inv_pos.mpr norm_uDotTrue_pos)
        (add_pos hinner_su_udot (mul_pos (mul_pos hd₂_pos (inv_pos.mpr hd₁_pos)) hinner_sb_udot))
    exact hpos.ne'
  have hGT : Function.Injective
      (scattererDesignMat uTrue uDotTrue bₙ b₁ m₀ * collinearTransform n_vTrue).mulVec :=
    injective_scattererDesignMat_mul_collinearTransform hdir hcol hvel
  have hD_inj : Function.Injective
      (scattererMeasJacobian uTrue uDotTrue sTrue bₙ n_vTrue sDotMagTrue φ θ).mulVec :=
    injective_scattererMeasJacobian (b₁ := b₁) hsb hus hdir hcos.ne' hcol hvel
  have hD_unit : IsUnit
      (scattererMeasJacobian uTrue uDotTrue sTrue bₙ n_vTrue sDotMagTrue φ θ) :=
    Matrix.mulVec_injective_iff_isUnit.mp hD_inj
  have hB_unit : IsUnit
      (scattererErrorJacobian uTrue uDotTrue sTrue (sDotMagTrue • n_vTrue) bₙ φ θ) :=
    isUnit_scattererErrorJacobian hsb hus hcos.ne'
  have hQ : Q.PosDef := posDef_scattererDiagNoiseCov (by norm_num) (by norm_num)
  exact ⟨hsb, hus, hub1, hθ, hcos, hdir, hcol, hvel, hGT, hD_unit, hB_unit, hQ⟩

/-- Instantiation of Algorithm 1(c) exact recovery, small-noise consistency, Gaussian
unbiasedness, CRLB attainment, and BLUE optimality on the Section VI scatterer witness. -/
theorem scattererSectionVI_guarantees :
    let bₙ := rrhSub6 1
    let b₁ := rrhSub6 0
    let φ := vecAzimuth (sTrue - bₙ)
    let θ := elChart (sTrue - bₙ)
    let Q := scattererDiagNoiseCov (0.22 : ℝ) (0.0175 : ℝ)
    let m₀ := ![scattererTdoa uTrue sTrue bₙ b₁,
      scattererFdoa uTrue uDotTrue sTrue (sDotMagTrue • n_vTrue) bₙ b₁, φ, θ]
    let B₀ := scattererErrorJacobian uTrue uDotTrue sTrue (sDotMagTrue • n_vTrue) bₙ φ θ
    let D₀ := scattererMeasJacobian uTrue uDotTrue sTrue bₙ n_vTrue sDotMagTrue φ θ
    let μ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin 4)) Q
    (∀ k : ℕ, scattererAlg1cStep uTrue uDotTrue bₙ b₁ n_vTrue Q m₀ k =
        stateVec4 sTrue sDotMagTrue) ∧
      (∀ k : ℕ, Filter.Tendsto
        (fun Δ : Fin 4 → ℝ => scattererAlg1cStep uTrue uDotTrue bₙ b₁ n_vTrue Q (m₀ + Δ) k)
        (nhds 0) (nhds (stateVec4 sTrue sDotMagTrue))) ∧
      (∀ j : Fin 4, ∫ ω, scattererLinearizedWls uTrue uDotTrue sTrue sDotMagTrue bₙ b₁ n_vTrue φ θ
        (scattererErrorCov B₀ Q)⁻¹ ω.ofLp j ∂μ = stateVec4 sTrue sDotMagTrue j) ∧
      (∀ j k : Fin 4, cov[fun ω => scattererLinearizedWls uTrue uDotTrue sTrue sDotMagTrue
          bₙ b₁ n_vTrue φ θ (scattererErrorCov B₀ Q)⁻¹ ω.ofLp j,
        fun ω => scattererLinearizedWls uTrue uDotTrue sTrue sDotMagTrue bₙ b₁ n_vTrue φ θ
          (scattererErrorCov B₀ Q)⁻¹ ω.ofLp k; μ] = crlbMatrix D₀ Q j k) ∧
      (∀ C : Matrix (Fin 4) (Fin 4) ℝ, C * D₀ = 1 →
        (C * Q * Cᵀ - crlbMatrix D₀ Q).PosSemidef) := by
  intro bₙ b₁ φ θ Q m₀ B₀ D₀ μ
  obtain ⟨hsb, hus, _, hθ, hcos, hdir, _, _, hGT, _, _, hQ⟩ := scattererSectionVI_nonvacuity
  exact ⟨scattererAlg1cStep_exact hQ hsb hus hdir hcos.ne' hGT,
    tendsto_scattererAlg1cStep_smallNoise hQ hsb hus hdir hθ hGT,
    integral_scattererLinearizedWls_gaussian hQ hsb hus hcos.ne' hGT,
    cov_scattererLinearizedWls_gaussian_eq_crlb hQ hsb hus hdir hcos.ne' hGT,
    fun C hC => scattererLinearizedWls_blue_optimal (b₁ := b₁) hQ hsb hus hdir hcos.ne' hC⟩

/-! ### 3. UE Section VI Joint Non-Vacuity Witness -/

private lemma ueSectionVI_spherical (j : Fin 6) :
    uTrue ≠ rrhSub6 j ∧
      elChart (uTrue - rrhSub6 j) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
      0 < Real.cos (elChart (uTrue - rrhSub6 j)) ∧
      uTrue - rrhSub6 j = ueRange uTrue (rrhSub6 j) •
        unitDir (vecAzimuth (uTrue - rrhSub6 j)) (elChart (uTrue - rrhSub6 j)) := by
  have hxy : (uTrue - rrhSub6 j) 0 ^ 2 + (uTrue - rrhSub6 j) 1 ^ 2 ≠ 0 := by
    fin_cases j <;> simp [uTrue_def] <;> norm_num
  obtain ⟨hne_sub, hθ, hcos, hdir⟩ := off_z_axis_spherical hxy
  exact ⟨sub_ne_zero.mp hne_sub, hθ, hcos, by simpa [ueRange_def] using hdir⟩

private lemma ueSectionVI_injective_designMat :
    let b := rrhSub6
    let φ : Fin 6 → ℝ := fun j => vecAzimuth (uTrue - b j)
    let θ : Fin 6 → ℝ := fun j => elChart (uTrue - b j)
    let m₀ := ueTrueMeasVec (by norm_num) b uTrue uDotTrue φ θ
    Function.Injective (ueDesignMat (by norm_num) b m₀).mulVec := by
  intro b φ θ m₀
  refine (injective_iff_map_eq_zero (ueDesignMat (by norm_num) b m₀).mulVecLin).mpr fun x hx => ?_
  change ueDesignMat (by norm_num) b m₀ *ᵥ x = 0 at hx
  let p : Fin 6 → EuclideanSpace ℝ (Fin 3) := fun j => uTrue - b j
  have hsph : ∀ j : Fin 6, uTrue ≠ b j ∧
      p j = ‖p j‖ • unitDir (φ j) (θ j) := fun j => by
    obtain ⟨hne, _, _, hdir⟩ := ueSectionVI_spherical j
    exact ⟨hne, by simpa [p, ueRange_def] using hdir⟩
  have hr_pos : ∀ j : Fin 6, 0 < ‖p j‖ := fun j => norm_pos_iff.mpr (sub_ne_zero.mpr (hsph j).1)
  have hunitDir_eq : ∀ j : Fin 6, unitDir (φ j) (θ j) = ‖p j‖⁻¹ • p j := fun j => by
    calc unitDir (φ j) (θ j) = (‖p j‖⁻¹ * ‖p j‖) • unitDir (φ j) (θ j) := by
          rw [inv_mul_cancel₀ (hr_pos j).ne', one_smul]
      _ = ‖p j‖⁻¹ • (‖p j‖ • unitDir (φ j) (θ j)) := (smul_smul _ _ _).symm
      _ = ‖p j‖⁻¹ • p j := by rw [← (hsph j).2]
  have ha_az : ∀ j : Fin 6, ⟪azOrthVec (φ j), statePos x⟫ = 0 := fun j => by
    have hr := congrFun hx (Sum.inr (j, 0))
    simpa [ueDesignMat_mulVec_inr_zero, m₀, ueTrueMeasVec_inr_zero] using hr
  have ha_el : ∀ j : Fin 6, ⟪elOrthVec (φ j) (θ j), statePos x⟫ = 0 := fun j => by
    have hr := congrFun hx (Sum.inr (j, 1))
    simpa [ueDesignMat_mulVec_inr_one, m₀, ueTrueMeasVec_inr_zero, ueTrueMeasVec_inr_one] using hr
  have hpos_line : ∀ j : Fin 6,
      statePos x = (⟪unitDir (φ j) (θ j), statePos x⟫ * ‖p j‖⁻¹) • p j := fun j => by
    have hfr := eq_frame_sum (φ j) (θ j) (statePos x)
    rw [ha_az j, ha_el j, zero_smul, zero_smul, add_zero, add_zero] at hfr
    calc statePos x = ⟪unitDir (φ j) (θ j), statePos x⟫ • unitDir (φ j) (θ j) := hfr
      _ = ⟪unitDir (φ j) (θ j), statePos x⟫ • (‖p j‖⁻¹ • p j) := by rw [hunitDir_eq j]
      _ = (⟪unitDir (φ j) (θ j), statePos x⟫ * ‖p j‖⁻¹) • p j := smul_smul _ _ _
  let c0 := ⟪unitDir (φ 0) (θ 0), statePos x⟫ * ‖p 0‖⁻¹
  let c1 := ⟪unitDir (φ 1) (θ 1), statePos x⟫ * ‖p 1‖⁻¹
  have hc_eq : c0 • p 0 = c1 • p 1 := (hpos_line 0).symm.trans (hpos_line 1)
  have hc_0 : c0 * p 0 0 = c1 * p 1 0 := by
    simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun v => v 0) hc_eq
  have hc_1 : c0 * p 0 1 = c1 * p 1 1 := by
    simpa [PiLp.smul_apply, smul_eq_mul] using congrArg (fun v => v 1) hc_eq
  have hdet2 : p 0 0 * p 1 1 - p 0 1 * p 1 0 ≠ 0 := by
    simp [p, b, uTrue_def, rrhSub6_zero, rrhSub6_one]
    norm_num
  have hdet2_mul : c0 * (p 0 0 * p 1 1 - p 0 1 * p 1 0) = 0 := by
    calc c0 * (p 0 0 * p 1 1 - p 0 1 * p 1 0)
        = (c0 * p 0 0) * p 1 1 - (c0 * p 0 1) * p 1 0 := by ring
      _ = (c1 * p 1 0) * p 1 1 - (c1 * p 1 1) * p 1 0 := by rw [hc_0, hc_1]
      _ = 0 := by ring
  have hc0 : c0 = 0 := (mul_eq_zero.mp hdet2_mul).resolve_right hdet2
  have hx_pos : statePos x = 0 := by rw [hpos_line 0, show ⟪unitDir (φ 0) (θ 0), statePos x⟫ *
      ‖p 0‖⁻¹ = c0 from rfl, hc0, zero_smul]
  let v := stateVel x
  have hinner_v : ∀ j : Fin 6, ⟪p j, v⟫ = ‖p j‖ * ⟪unitDir (φ 0) (θ 0), v⟫ := by
    intro j
    by_cases hj : j.1 = 0
    · have hj0 : j = 0 := Fin.ext hj
      subst hj0
      conv_lhs => rw [(hsph 0).2, inner_smul_left, conj_trivial]
    · have hr := congrFun hx (Sum.inl (⟨j, hj⟩, 1))
      rw [ueDesignMat_mulVec_inl_one, hx_pos, inner_zero_right, mul_zero, zero_add] at hr
      simp only [m₀, ueTrueMeasVec_inl_zero, ueTrueMeasVec_inr_zero, ueTrueMeasVec_inr_one,
        ueTdoa_def, ueRange_def, Pi.zero_apply] at hr
      have hvec : (b 0 - b j) - (‖p j‖ - ‖p 0‖) • unitDir (φ 0) (θ 0) =
          p j - ‖p j‖ • unitDir (φ 0) (θ 0) := by
        have hdiff : b 0 - b j = p j - p 0 := by simp only [p]; abel
        rw [hdiff, sub_smul]
        conv_lhs => rw [← (hsph 0).2]
        abel
      change ⟪(b 0 - b j) - (‖p j‖ - ‖p 0‖) • unitDir (φ 0) (θ 0), v⟫ = 0 at hr
      rw [hvec, inner_sub_left, inner_smul_left, conj_trivial, sub_eq_zero] at hr
      exact hr
  have hp_comb : p 0 = (-5 : ℝ) • p 1 + (7 : ℝ) • p 2 + (5 : ℝ) • p 3 - (6 : ℝ) • p 4 := by
    ext k
    fin_cases k <;> simp [p, b, uTrue_def] <;> norm_num
  have hcomb_eq : (‖p 0‖ + 5 * ‖p 1‖ - 7 * ‖p 2‖ - 5 * ‖p 3‖ + 6 * ‖p 4‖) *
      ⟪unitDir (φ 0) (θ 0), v⟫ = 0 := by
    have hdot := congrArg (fun w => ⟪w, v⟫) hp_comb
    simp only [inner_sub_left, inner_add_left, inner_smul_left, conj_trivial] at hdot
    rw [hinner_v 0, hinner_v 1, hinner_v 2, hinner_v 3, hinner_v 4] at hdot
    linarith
  have hr0 : (67 : ℝ) < ‖p 0‖ := by
    have hsq : (67 : ℝ) ^ 2 < ‖p 0‖ ^ 2 := by
      rw [norm_sq_eq_sum_fin3]; simp [p, b, uTrue_def]; norm_num
    nlinarith [norm_nonneg (p 0)]
  have hr1 : (78 : ℝ) < ‖p 1‖ := by
    have hsq : (78 : ℝ) ^ 2 < ‖p 1‖ ^ 2 := by
      rw [norm_sq_eq_sum_fin3]; simp [p, b, uTrue_def]; norm_num
    nlinarith [norm_nonneg (p 1)]
  have hr2 : ‖p 2‖ < (44 : ℝ) := by
    have hsq : ‖p 2‖ ^ 2 < (44 : ℝ) ^ 2 := by
      rw [norm_sq_eq_sum_fin3]; simp [p, b, uTrue_def]; norm_num
    nlinarith [norm_nonneg (p 2)]
  have hr3 : ‖p 3‖ < (68 : ℝ) := by
    have hsq : ‖p 3‖ ^ 2 < (68 : ℝ) ^ 2 := by
      rw [norm_sq_eq_sum_fin3]; simp [p, b, uTrue_def]; norm_num
    nlinarith [norm_nonneg (p 3)]
  have hr4 : (140 : ℝ) < ‖p 4‖ := by
    have hsq : (140 : ℝ) ^ 2 < ‖p 4‖ ^ 2 := by
      rw [norm_sq_eq_sum_fin3]; simp [p, b, uTrue_def]; norm_num
    nlinarith [norm_nonneg (p 4)]
  have hcoeff : ‖p 0‖ + 5 * ‖p 1‖ - 7 * ‖p 2‖ - 5 * ‖p 3‖ + 6 * ‖p 4‖ ≠ 0 := by linarith
  have ha0v : ⟪unitDir (φ 0) (θ 0), v⟫ = 0 := (mul_eq_zero.mp hcomb_eq).resolve_left hcoeff
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    ![ ![p 0 0, p 0 1, p 0 2], ![p 1 0, p 1 1, p 1 2], ![p 2 0, p 2 1, p 2 2] ]
  have hMv : M *ᵥ v.ofLp = 0 := by
    ext r
    fin_cases r
    · have h0 : ⟪p 0, v⟫ = 0 := by rw [hinner_v 0, ha0v, mul_zero]
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, inner_eq_sum_fin3] using h0
    · have h1 : ⟪p 1, v⟫ = 0 := by rw [hinner_v 1, ha0v, mul_zero]
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, inner_eq_sum_fin3] using h1
    · have h2 : ⟪p 2, v⟫ = 0 := by rw [hinner_v 2, ha0v, mul_zero]
      simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, inner_eq_sum_fin3] using h2
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    simp [M, p, b, uTrue_def]
    norm_num
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hM_det)
  have hv_lp : v.ofLp = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hM_unit) (by simpa using hMv)
  have hx_vel : stateVel x = 0 := by
    ext i
    exact congrFun hv_lp i
  rw [← stateVec6_statePos_stateVel x, hx_pos, hx_vel]
  ext i
  fin_cases i <;> simp

/-- Joint Section VI non-vacuity witness for the 6-RRH UE localization model (`paper.tex:931-970,
1069`) at `b = rrhSub6`, `(u, uDot) = (uTrue, uDotTrue)`, and noise level `ρ = 1`
(`δ_d = 0.22`, `δ_a = 0.0175`): all LOS geometry, noise-covariance PD, error-Jacobian invertibility,
full-column-rank `G₀`, and WLS normal-matrix invertibility hypotheses hold simultaneously. -/
theorem ueSectionVI_nonvacuity :
    let b := rrhSub6
    let u := uTrue
    let uDot := uDotTrue
    let φ : Fin 6 → ℝ := fun j => vecAzimuth (u - b j)
    let θ : Fin 6 → ℝ := fun j => elChart (u - b j)
    let Q := ueBlockNoiseCov (N := 6) (0.22 : ℝ) (0.0175 : ℝ)
    let m₀ := ueTrueMeasVec (by norm_num) b u uDot φ θ
    let G₀ := ueDesignMat (by norm_num) b m₀
    let B₀ := ueErrorJacobian (by norm_num) b u uDot φ θ
    let W₀ := (ueErrorCov B₀ Q)⁻¹
    (∀ j : Fin 6, u ≠ b j) ∧
      (∀ j : Fin 6, θ j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
      (∀ j : Fin 6, 0 < Real.cos (θ j)) ∧
      (∀ j : Fin 6, u - b j = ueRange u (b j) • unitDir (φ j) (θ j)) ∧
      Q.PosDef ∧
      IsUnit B₀ ∧
      Function.Injective G₀.mulVec ∧
      IsUnit (G₀ᵀ * Q⁻¹ * G₀) ∧
      IsUnit (G₀ᵀ * W₀ * G₀) := by
  intro b u uDot φ θ Q m₀ G₀ B₀ W₀
  have hne : ∀ j : Fin 6, u ≠ b j := fun j => (ueSectionVI_spherical j).1
  have hθ : ∀ j : Fin 6, θ j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    fun j => (ueSectionVI_spherical j).2.1
  have hcos : ∀ j : Fin 6, 0 < Real.cos (θ j) := fun j => (ueSectionVI_spherical j).2.2.1
  have hdir : ∀ j : Fin 6, u - b j = ueRange u (b j) • unitDir (φ j) (θ j) :=
    fun j => (ueSectionVI_spherical j).2.2.2
  have hQ : Q.PosDef := posDef_ueBlockNoiseCov (by norm_num) (by norm_num)
  have hB : IsUnit B₀ := isUnit_ueErrorJacobian (by norm_num) b u uDot φ θ hne fun j => (hcos j).ne'
  have hG : Function.Injective G₀.mulVec := ueSectionVI_injective_designMat
  have hG0Q : IsUnit (G₀ᵀ * Q⁻¹ * G₀) := isUnit_gram_of_posDef hQ.inv hG
  have hG0W : IsUnit (G₀ᵀ * W₀ * G₀) := isUnit_gram_of_posDef (posDef_ueErrorCov hQ hB).inv hG
  exact ⟨hne, hθ, hcos, hdir, hQ, hB, hG, hG0Q, hG0W⟩

/-- Instantiation of Algorithm 1(b) exact recovery, Fréchet differentiability, and small-noise
consistency on the Section VI 6-RRH UE witness. -/
theorem ueSectionVI_alg1b_guarantees :
    let b := rrhSub6
    let φ : Fin 6 → ℝ := fun j => vecAzimuth (uTrue - b j)
    let θ : Fin 6 → ℝ := fun j => elChart (uTrue - b j)
    let Q := ueBlockNoiseCov (N := 6) (0.22 : ℝ) (0.0175 : ℝ)
    let m₀ := ueTrueMeasVec (by norm_num) b uTrue uDotTrue φ θ
    let G₀ := ueDesignMat (by norm_num) b m₀
    let B₀ := ueErrorJacobian (by norm_num) b uTrue uDotTrue φ θ
    let W₀ := (ueErrorCov B₀ Q)⁻¹
    (∀ k : ℕ, ueAlg1bEstimate (by norm_num) b Q m₀ k = stateVec6 uTrue uDotTrue) ∧
      (∀ {k : ℕ}, 1 ≤ k → HasFDerivAt
        (fun m : UEMeasIdx 6 → ℝ => ueAlg1bEstimate (by norm_num) b Q m k)
        ((Matrix.mulVecLin ((G₀ᵀ * W₀ * G₀)⁻¹ * G₀ᵀ * W₀ * B₀)).toContinuousLinearMap) m₀) ∧
      (∀ k : ℕ, Filter.Tendsto
        (fun Δ : UEMeasIdx 6 → ℝ => ueAlg1bEstimate (by norm_num) b Q (m₀ + Δ) k)
        (𝓝 0) (𝓝 (stateVec6 uTrue uDotTrue))) := by
  intro b φ θ Q m₀ G₀ B₀ W₀
  obtain ⟨hne, _, hcos, hdir, _, _, _, hG0Q, hG0W⟩ := ueSectionVI_nonvacuity
  exact ⟨ueAlg1bEstimate_exact (by norm_num) b uTrue uDotTrue φ θ Q hne hcos hdir hG0Q hG0W,
    fun hk => hasFDerivAt_ueAlg1bEstimate (by norm_num) b uTrue uDotTrue φ θ Q hne hcos hdir
      hG0Q hG0W hk,
    tendsto_ueAlg1bEstimate_smallNoise (by norm_num) b uTrue uDotTrue φ θ Q hne hcos hdir
      hG0Q hG0W⟩

/-- Instantiation of full column rank `D₀`, Gaussian unbiasedness, CRLB attainment, Aitken BLUE
optimality, and Algorithm 1(b) CRLB Fréchet derivative on the Section VI 6-RRH UE witness. -/
theorem ueSectionVI_crlb_guarantees :
    let b := rrhSub6
    let φ : Fin 6 → ℝ := fun j => vecAzimuth (uTrue - b j)
    let θ : Fin 6 → ℝ := fun j => elChart (uTrue - b j)
    let Q := ueBlockNoiseCov (N := 6) (0.22 : ℝ) (0.0175 : ℝ)
    let m₀ := ueTrueMeasVec (by norm_num) b uTrue uDotTrue φ θ
    let B₀ := ueErrorJacobian (by norm_num) b uTrue uDotTrue φ θ
    let D₀ := ueMeasJacobian (by norm_num) b uTrue uDotTrue φ θ
    let μ := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (UEMeasIdx 6)) Q
    Function.Injective D₀.mulVec ∧
      (∀ j : Fin 6, ∫ ω, ueLinearizedWls (by norm_num) b uTrue uDotTrue φ θ
        (ueErrorCov B₀ Q)⁻¹ ω.ofLp j ∂μ = stateVec6 uTrue uDotTrue j) ∧
      (∀ j k : Fin 6, cov[fun ω => ueLinearizedWls (by norm_num) b uTrue uDotTrue φ θ
          (ueErrorCov B₀ Q)⁻¹ ω.ofLp j,
        fun ω => ueLinearizedWls (by norm_num) b uTrue uDotTrue φ θ
          (ueErrorCov B₀ Q)⁻¹ ω.ofLp k; μ] = crlbMatrix D₀ Q j k) ∧
      (∀ C : Matrix (Fin 6) (UEMeasIdx 6) ℝ, C * D₀ = 1 →
        (C * Q * Cᵀ - crlbMatrix D₀ Q).PosSemidef) ∧
      (∀ {k : ℕ}, 1 ≤ k → HasFDerivAt
        (fun m : UEMeasIdx 6 → ℝ => ueAlg1bEstimate (by norm_num) b Q m k)
        ((Matrix.mulVecLin (crlbMatrix D₀ Q * D₀ᵀ * Q⁻¹)).toContinuousLinearMap) m₀) := by
  intro b φ θ Q m₀ B₀ D₀ μ
  obtain ⟨hne, hθ, hcos, hdir, hQ, _, hG₀, _, _⟩ := ueSectionVI_nonvacuity
  have hcos_ne : ∀ j : Fin 6, Real.cos (θ j) ≠ 0 := fun j => (hcos j).ne'
  have hD₀ : Function.Injective D₀.mulVec :=
    (ueMeasJacobian_injective_iff (by norm_num) b uTrue uDotTrue φ θ hne hdir hcos_ne).mpr hG₀
  exact ⟨hD₀,
    integral_ueLinearizedWls_gaussian (by norm_num) b uTrue uDotTrue φ θ hQ hne hcos_ne hG₀,
    cov_ueLinearizedWls_gaussian_eq_crlb (by norm_num) b uTrue uDotTrue φ θ hQ hne hdir
      hcos_ne hG₀,
    fun C hC => ueLinearizedWls_blue_optimal (by norm_num) b uTrue uDotTrue φ θ hQ hne hdir
      hcos_ne hC,
    fun hk => hasFDerivAt_ueAlg1bEstimate_crlb (by norm_num) b uTrue uDotTrue φ θ Q hQ hne hθ
      hdir hD₀ hk⟩

/-! ### 4. Concrete NN-WLS and Ensemble NN-WLS Section VI Non-Vacuity Witnesses -/

/-- Non-degenerate depth-2 FC-NN (`4 → 3 → 4`) for scatterer residual prediction. -/
def scattererNetSecVI : NeuralNetwork.ANN :=
  let L1 : NeuralNetwork.AffineLayer 4 3 :=
    ⟨![![1, 0, 0, 1], ![0, 1, 1, 0], ![1, 1, 0, 1]], ![1, -1, 2]⟩
  let L2 : NeuralNetwork.AffineLayer 3 4 :=
    ⟨![![1, 1, 0], ![0, 1, 1], ![1, 0, 1], ![1, 1, 1]], ![0.5, -0.5, 0.25, -0.25]⟩
  ⟨4, 4, NeuralNetwork.ANNChain.cons L1 (NeuralNetwork.ANNChain.single L2)⟩

/-- Non-degenerate depth-3 FC-NN (`22 → 32 → 32 → 22`) matching the `N_a = 6` UE measurement
dimension `4 * 6 - 2 = 22` and `32, 32, 22` layer widths (`paper.tex:1144-1145`). -/
def ueNetSecVI : NeuralNetwork.ANN :=
  let L1 : NeuralNetwork.AffineLayer 22 32 := ⟨Matrix.of fun _ _ => (0.05 : ℝ), fun _ => 0.1⟩
  let L2 : NeuralNetwork.AffineLayer 32 32 := ⟨Matrix.of fun _ _ => (0.05 : ℝ), fun _ => 0.1⟩
  let L3 : NeuralNetwork.AffineLayer 32 22 := ⟨Matrix.of fun _ _ => (0.05 : ℝ), fun _ => 0.1⟩
  ⟨22, 22, NeuralNetwork.ANNChain.cons L1
    (NeuralNetwork.ANNChain.cons L2 (NeuralNetwork.ANNChain.single L3))⟩

lemma scattererNetSecVI_hasPosDims :
    scattererNetSecVI.inDim = 4 ∧ scattererNetSecVI.outDim = 4 ∧
      scattererNetSecVI.length = 2 ∧ scattererNetSecVI.HasPosDims := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [scattererNetSecVI]

lemma ueNetSecVI_hasPosDims :
    ueNetSecVI.inDim = 22 ∧ ueNetSecVI.outDim = 22 ∧
      ueNetSecVI.length = 3 ∧ ueNetSecVI.HasPosDims := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp [ueNetSecVI]

/-- Joint Section VI non-vacuity witness for NN-WLS (`paper.tex:823-854, 1144-1145, 1300`) with
`ε = 0.1`, concrete non-degenerate neural networks, nonzero residual predictions, positive-definite
weighting matrices, and exact recovery along the chained UE-to-scatterer NN-WLS pipeline. -/
theorem nnSectionVI_nonvacuity :
    let b := rrhSub6
    let bₙ := rrhSub6 1
    let b₁ := rrhSub6 0
    let φUe : Fin 6 → ℝ := fun j => vecAzimuth (uTrue - b j)
    let θUe : Fin 6 → ℝ := fun j => elChart (uTrue - b j)
    let m₀ := ueTrueMeasVec (by norm_num) b uTrue uDotTrue φUe θUe
    let φS := vecAzimuth (sTrue - bₙ)
    let θS := elChart (sTrue - bₙ)
    let mS₀ := ![scattererTdoa uTrue sTrue bₙ b₁,
      scattererFdoa uTrue uDotTrue sTrue (sDotMagTrue • n_vTrue) bₙ b₁, φS, θS]
    let eHatS := nnScattererResidualPred scattererNetSecVI scattererNetSecVI_hasPosDims.1
      scattererNetSecVI_hasPosDims.2.1 ![1, 1, 1, 1] ![0, 0, 0, 0] ![2, 2, 2, 2]
      ![0.1, -0.1, 0.2, -0.2] mS₀
    let eHatUe := nnUeResidualPred (N := 6) (by norm_num) ueNetSecVI ueNetSecVI_hasPosDims.1
      ueNetSecVI_hasPosDims.2.1 (fun _ => 1) (fun _ => 0) (fun _ => 2) (fun _ => 0.1) m₀
    scattererNetSecVI.inDim = 4 ∧ scattererNetSecVI.outDim = 4 ∧ scattererNetSecVI.HasPosDims ∧
      ueNetSecVI.inDim = 4 * 6 - 2 ∧ ueNetSecVI.outDim = 4 * 6 - 2 ∧ ueNetSecVI.HasPosDims ∧
      eHatS ≠ 0 ∧ eHatUe ≠ 0 ∧
      (nnWlsCov eHatS (0.1 : ℝ)).PosDef ∧ (nnWlsWeight eHatS (0.1 : ℝ)).PosDef ∧
      (nnWlsCov eHatUe (0.1 : ℝ)).PosDef ∧ (nnWlsWeight eHatUe (0.1 : ℝ)).PosDef ∧
      nnUeWlsEstimate (by norm_num) b eHatUe (0.1 : ℝ) m₀ = stateVec6 uTrue uDotTrue ∧
      nnUeScattererPipeline (by norm_num) b bₙ b₁ eHatUe (0.1 : ℝ) m₀ eHatS (0.1 : ℝ) mS₀ =
        stateVec4 sTrue sDotMagTrue := by
  intro b bₙ b₁ φUe θUe m₀ φS θS mS₀ eHatS eHatUe
  obtain ⟨hs, ho, _, hposS⟩ := scattererNetSecVI_hasPosDims
  obtain ⟨hu, hou, _, hposUe⟩ := ueNetSecVI_hasPosDims
  obtain ⟨hneUe, _, _, hdirUe, _, _, hGUe, _, _⟩ := ueSectionVI_nonvacuity
  obtain ⟨hsb, hus, _, _, _, hdirS, _, _, hGS, _, _, _⟩ := scattererSectionVI_nonvacuity
  have heS_ne : eHatS ≠ 0 := by
    intro h0
    have hmem := nnResidualNetNorm_mem_Ioo scattererNetSecVI scattererNetSecVI_hasPosDims.1
      scattererNetSecVI_hasPosDims.2.1 ![1, 1, 1, 1] ![0, 0, 0, 0] mS₀ 0
    have hval := congrFun h0 0
    simp only [eHatS, nnScattererResidualPred_def, nnResidualNetEval_apply, Pi.zero_apply,
      Matrix.cons_val_zero] at hval
    linarith [hmem.1]
  have heUe_ne : eHatUe ≠ 0 := by
    intro h0
    have hmem := nnResidualNetNorm_mem_Ioo ueNetSecVI ueNetSecVI_hasPosDims.1
      ueNetSecVI_hasPosDims.2.1 (fun _ => 1) (fun _ => 0)
      (ueMeasToFin (by norm_num) m₀) (ueMeasEquiv (N := 6) (by norm_num) (Sum.inr (0, 0)))
    have hval := congrFun h0 (Sum.inr (0, 0))
    simp only [eHatUe, nnUeResidualPred_def, ueMeasOfFin_apply, nnResidualNetEval_apply,
      Pi.zero_apply] at hval
    linarith [hmem.1]
  refine ⟨hs, ho, hposS, hu, hou, hposUe, heS_ne, heUe_ne,
    posDef_nnWlsCov eHatS (by norm_num), posDef_nnWlsWeight eHatS (by norm_num),
    posDef_nnWlsCov eHatUe (by norm_num), posDef_nnWlsWeight eHatUe (by norm_num),
    nnUeWlsEstimate_exact (by norm_num) b uTrue uDotTrue φUe θUe eHatUe (by norm_num)
      hneUe hdirUe hGUe,
    nnUeScattererPipeline_exact (by norm_num) b uTrue uDotTrue sTrue bₙ b₁ φUe θUe
      sDotMagTrue φS θS eHatUe (by norm_num) eHatS (by norm_num) hneUe hdirUe hGUe hsb hus
      hdirS hGS⟩

/-- Joint Section VI non-vacuity witness for ENN-A-WLS and ENN-B-WLS (`paper.tex:905-920,
1309-1315`) with distinct nonzero residual ensemble predictions, strictly positive subtractive
clustering density, positive-definite regularized empirical second-moment covariance, and exact
noiseless recovery for both UE and scatterer states. -/
theorem ennSectionVI_nonvacuity :
    let b := rrhSub6
    let bₙ := rrhSub6 1
    let b₁ := rrhSub6 0
    let φUe : Fin 6 → ℝ := fun j => vecAzimuth (uTrue - b j)
    let θUe : Fin 6 → ℝ := fun j => elChart (uTrue - b j)
    let m₀ := ueTrueMeasVec (by norm_num) b uTrue uDotTrue φUe θUe
    let φS := vecAzimuth (sTrue - bₙ)
    let θS := elChart (sTrue - bₙ)
    let mS₀ := ![scattererTdoa uTrue sTrue bₙ b₁,
      scattererFdoa uTrue uDotTrue sTrue (sDotMagTrue • n_vTrue) bₙ b₁, φS, θS]
    let eHatS := nnScattererResidualPred scattererNetSecVI scattererNetSecVI_hasPosDims.1
      scattererNetSecVI_hasPosDims.2.1 ![1, 1, 1, 1] ![0, 0, 0, 0] ![2, 2, 2, 2]
      ![0.1, -0.1, 0.2, -0.2] mS₀
    let eHatUe := nnUeResidualPred (N := 6) (by norm_num) ueNetSecVI ueNetSecVI_hasPosDims.1
      ueNetSecVI_hasPosDims.2.1 (fun _ => 1) (fun _ => 0) (fun _ => 2) (fun _ => 0.1) m₀
    let eHatsS : Fin 2 → Fin 4 → ℝ := ![eHatS, (2 : ℝ) • eHatS]
    let eHatsUe : Fin 2 → UEMeasIdx 6 → ℝ := ![eHatUe, (2 : ℝ) • eHatUe]
    eHatsS 0 ≠ 0 ∧ eHatsS 1 ≠ 0 ∧ eHatsS 0 ≠ eHatsS 1 ∧
      eHatsUe 0 ≠ 0 ∧ eHatsUe 1 ≠ 0 ∧ eHatsUe 0 ≠ eHatsUe 1 ∧
      (ProbabilityTheory.nuggetMatrix (ennBErrorCov eHatsS) (0.1 : ℝ)).PosDef ∧
      (ProbabilityTheory.nuggetMatrix (ennBErrorCov eHatsUe) (0.1 : ℝ)).PosDef ∧
      0 < subtractiveDensity (0.1 : ℝ) (fun p : Fin 2 => WithLp.toLp 2 (eHatsS p)) 0 ∧
      ennAWlsUeEstimate (by norm_num) (by norm_num) b eHatsUe (0.1 : ℝ) (0.1 : ℝ) m₀ =
        stateVec6 uTrue uDotTrue ∧
      ennAWlsScattererEstimate (by norm_num) uTrue uDotTrue bₙ b₁ n_vTrue eHatsS (0.1 : ℝ)
        (0.1 : ℝ) mS₀ = stateVec4 sTrue sDotMagTrue ∧
      ennBWlsUeEstimate (by norm_num) b eHatsUe (0.1 : ℝ) m₀ = stateVec6 uTrue uDotTrue ∧
      ennBWlsScattererEstimate uTrue uDotTrue bₙ b₁ n_vTrue eHatsS (0.1 : ℝ) mS₀ =
        stateVec4 sTrue sDotMagTrue := by
  intro b bₙ b₁ φUe θUe m₀ φS θS mS₀ eHatS eHatUe eHatsS eHatsUe
  obtain ⟨hneUe, _, _, hdirUe, _, _, hGUe, _, _⟩ := ueSectionVI_nonvacuity
  obtain ⟨hsb, hus, _, _, _, hdirS, _, _, hGS, _, _, _⟩ := scattererSectionVI_nonvacuity
  have heS_pos : 0.1 < eHatS 0 := by
    have hmem := nnResidualNetNorm_mem_Ioo scattererNetSecVI scattererNetSecVI_hasPosDims.1
      scattererNetSecVI_hasPosDims.2.1 ![1, 1, 1, 1] ![0, 0, 0, 0] mS₀ 0
    simp only [eHatS, nnScattererResidualPred_def, nnResidualNetEval_apply, Matrix.cons_val_zero]
    linarith [hmem.1]
  have heUe_pos : 0.1 < eHatUe (Sum.inr (0, 0)) := by
    have hmem := nnResidualNetNorm_mem_Ioo ueNetSecVI ueNetSecVI_hasPosDims.1
      ueNetSecVI_hasPosDims.2.1 (fun _ => 1) (fun _ => 0)
      (ueMeasToFin (by norm_num) m₀) (ueMeasEquiv (N := 6) (by norm_num) (Sum.inr (0, 0)))
    simp only [eHatUe, nnUeResidualPred_def, ueMeasOfFin_apply, nnResidualNetEval_apply]
    linarith [hmem.1]
  have hs0 : eHatsS 0 ≠ 0 := fun h0 => by
    have h := congrFun h0 0; simp only [eHatsS, Matrix.cons_val_zero, Pi.zero_apply] at h; linarith
  have hs1 : eHatsS 1 ≠ 0 := fun h0 => by
    have h := congrFun h0 0
    simp only [eHatsS, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    linarith
  have hs01 : eHatsS 0 ≠ eHatsS 1 := fun heq => by
    have h := congrFun heq 0
    simp only [eHatsS, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h
    linarith
  have hu0 : eHatsUe 0 ≠ 0 := fun h0 => by
    have h := congrFun h0 (Sum.inr (0, 0))
    simp only [eHatsUe, Matrix.cons_val_zero, Pi.zero_apply] at h
    linarith
  have hu1 : eHatsUe 1 ≠ 0 := fun h0 => by
    have h := congrFun h0 (Sum.inr (0, 0))
    simp only [eHatsUe, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h
    linarith
  have hu01 : eHatsUe 0 ≠ eHatsUe 1 := fun heq => by
    have h := congrFun heq (Sum.inr (0, 0))
    simp only [eHatsUe, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at h
    linarith
  exact ⟨hs0, hs1, hs01, hu0, hu1, hu01,
    posDef_nuggetMatrix_ennBErrorCov eHatsS (by norm_num),
    posDef_nuggetMatrix_ennBErrorCov eHatsUe (by norm_num),
    subtractiveDensity_pos (0.1 : ℝ) (fun p : Fin 2 => WithLp.toLp 2 (eHatsS p)) 0,
    ennAWlsUeEstimate_exact (by norm_num) (by norm_num) b uTrue uDotTrue φUe θUe eHatsUe
      (by norm_num) (0.1 : ℝ) hneUe hdirUe hGUe,
    ennAWlsScattererEstimate_exact (by norm_num) uTrue uDotTrue sTrue bₙ b₁ n_vTrue sDotMagTrue
      φS θS eHatsS (by norm_num) (0.1 : ℝ) hsb hus hdirS hGS,
    ennBWlsUeEstimate_exact (by norm_num) b uTrue uDotTrue φUe θUe eHatsUe (by norm_num)
      hneUe hdirUe hGUe,
    ennBWlsScattererEstimate_exact uTrue uDotTrue sTrue bₙ b₁ n_vTrue sDotMagTrue
      φS θS eHatsS (by norm_num) hsb hus hdirS hGS⟩

end Papers.arxiv_2103_11122
