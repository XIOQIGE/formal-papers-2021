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

public import Papers.arxiv_2104_14241.ILOSStability
public import Papers.arxiv_2104_14241.ODSRegularity
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Closed-Loop Path Following Synthesis, Physical Swimmer Benchmark, and Counterexamples

Completes the formalization of the straight-line path following control problem for magnetic
helical microswimmers under standard Lean axioms:
1. Constructs the explicit 3D `SO(3)` swimmer frame for any planar orthonormal basis and proves the
   unconditional `atan2`-based feedforward velocity-tracking law alongside the unsigned magnitude
   identity.
2. Proves Lebesgue-almost-everywhere `C^∞` smoothness of the isotropic ODS-ILOS feedback law on the
   joint `(p, s)` state space `EuclideanSpace ℝ (Fin 2) × ℝ`.
3. Instantiates `HelicalMicroswimmer` on the experimental corn-syrup helical swimmer geometry of
   Section 5, verifies the numerical design-parameter inequality, and establishes joint non-vacuity
   and end-to-end closed-loop trajectory existence/uniqueness, step-out saturation, optimality,
   regularity, GES, ISS, and path-invariance guarantees.
4. Provides compiling genuine-carrier counterexamples for the compiled-source statement
   discrepancies in Sections 2 and 4.1 documented in `Papers/arxiv-2104.14241/README.md`
   (`## Formalization Notes`).

## Main declarations

- **3D `SO(3)` planar frame & unconditional feedforward**: `exists_so3_planar_frame`,
  `prop_mahoney_feedforward_abs_norm`, `feedforwardAngleAtan2`,
  `feedforwardAngleAtan2_eq_feedforwardAngle`, `prop_mahoney_feedforward_atan2`.
- **Lebesgue-almost-everywhere smoothness**: `ae_contDiffAt_isotropicODSILOSFeedback`.
- **Corn-syrup physical prototype & end-to-end LFC synthesis**: `prototypeSwimmer`,
  `prototypeSwimmer_a1_pos`, `prototypeSwimmer_a2_pos`, `prototypeSwimmer_e11_eq`,
  `prototypeSwimmer_e11_pos`, `simulation_params_satisfy_stabCond2`,
  `prototypeSwimmer_endToEnd_lfc`.
- **Compiled-source discrepancy counterexamples**: `unrepaired_fdfwdMag_sign_counterexample`,
  `unrepaired_los3_chainRule_counterexample`, `unrepaired_prop_los_ultimate_ball_counterexample`,
  `unrepaired_gamma_poly_counterexample`, `unrepaired_stabCond2_counterexample`.

## Source correspondence

Corresponds to `microIFAC.tex` (`arXiv:2104.14241v1`):
- Section 2 (`\label{prop:mahoney}`, `\label{eq:fdfwdDir}`, `\label{eq:fdfwdMag}`):
  `exists_so3_planar_frame`, `prop_mahoney_feedforward_abs_norm`, `feedforwardAngleAtan2`,
  `prop_mahoney_feedforward_atan2`, `unrepaired_fdfwdMag_sign_counterexample`.
- Section 3 (`\label{sec:ContProb}` LFC problem) & Section 5 (`\label{sec:sims}`,
  `\label{table:micro1}`): `prototypeSwimmer`, `prototypeSwimmer_e11_eq`,
  `simulation_params_satisfy_stabCond2`, `prototypeSwimmer_endToEnd_lfc`.
- Section 4.1 (`\label{subsec:los}`, `\label{eq:los3}`, `\label{prop:los}`,
  `\label{eq:stabCond2}`): `unrepaired_los3_chainRule_counterexample`,
  `unrepaired_prop_los_ultimate_ball_counterexample`, `unrepaired_gamma_poly_counterexample`,
  `unrepaired_stabCond2_counterexample`.
- Section 4.2 (`\label{subsec:ods}`, `\label{prop:TRSsol}`, `\label{eq:solFinal}`):
  `ae_contDiffAt_isotropicODSILOSFeedback`.

## Formalization notes

Provides the compiling genuine-carrier counterexamples documented in
`Papers/arxiv-2104.14241/README.md` (`## Formalization Notes`) for `\label{eq:fdfwdMag}`,
`\label{eq:varepsilonDot}`–`\label{eq:los3}`, `\label{prop:los}`, and `\label{eq:stabCond2}`
(complementing the Section 4.2 counterexamples in `ODSRegularity.lean`).
-/

public section

namespace Papers.arxiv_2104_14241

open Filter Matrix MeasureTheory Set
open scoped ComplexOrder RealInnerProductSpace Topology

/-! ### 1. 3D `SO(3)` Planar Helix Frame and Unconditional `atan2` Feedforward Law -/

/-- For any orthonormal pair `(e_v, e_v_perp)` in `ℝ³` and planar heading angle `Ψ`, there exists a
right-handed rotation `R ∈ SO(3)` whose helical axis `helixAxis R` equals
`cos Ψ • e_v + sin Ψ • e_v_perp` and whose perpendicular body `z_ℋ`-axis `helixAxisPerp R` equals
`-sin Ψ • e_v + cos Ψ • e_v_perp`. -/
theorem exists_so3_planar_frame (e_v e_v_perp : Fin 3 → ℝ)
    (hev : dotProduct e_v e_v = 1) (hevp : dotProduct e_v_perp e_v_perp = 1)
    (horth : dotProduct e_v e_v_perp = 0) (Ψ : ℝ) :
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      helixAxis R = Real.cos Ψ • e_v + Real.sin Ψ • e_v_perp ∧
        helixAxisPerp R = (-Real.sin Ψ) • e_v + Real.cos Ψ • e_v_perp := by
  let c₀ : Fin 3 → ℝ := Real.cos Ψ • e_v + Real.sin Ψ • e_v_perp
  let c₂ : Fin 3 → ℝ := (-Real.sin Ψ) • e_v + Real.cos Ψ • e_v_perp
  let c₁ : Fin 3 → ℝ := fun i ↦
    match i with
    | 0 => c₂ 1 * c₀ 2 - c₂ 2 * c₀ 1
    | 1 => c₂ 2 * c₀ 0 - c₂ 0 * c₀ 2
    | 2 => c₂ 0 * c₀ 1 - c₂ 1 * c₀ 0
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    match j with
    | 0 => c₀ i
    | 1 => c₁ i
    | 2 => c₂ i
  have hev' : e_v 0 ^ 2 + e_v 1 ^ 2 + e_v 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hev
  have hevp' : e_v_perp 0 ^ 2 + e_v_perp 1 ^ 2 + e_v_perp 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hevp
  have horth' : e_v 0 * e_v_perp 0 + e_v 1 * e_v_perp 1 + e_v 2 * e_v_perp 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using horth
  have hc₀_norm : c₀ 0 ^ 2 + c₀ 1 ^ 2 + c₀ 2 ^ 2 = 1 := by
    simp only [c₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      Real.cos Ψ ^ 2 * hev' + Real.sin Ψ ^ 2 * hevp' +
        2 * Real.cos Ψ * Real.sin Ψ * horth' + Real.cos_sq_add_sin_sq Ψ
  have hc₂_norm : c₂ 0 ^ 2 + c₂ 1 ^ 2 + c₂ 2 ^ 2 = 1 := by
    simp only [c₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      Real.sin Ψ ^ 2 * hev' + Real.cos Ψ ^ 2 * hevp' -
        2 * Real.sin Ψ * Real.cos Ψ * horth' + Real.sin_sq_add_cos_sq Ψ
  have hc₀₂ : c₀ 0 * c₂ 0 + c₀ 1 * c₂ 1 + c₀ 2 * c₂ 2 = 0 := by
    simp only [c₀, c₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination
      -Real.cos Ψ * Real.sin Ψ * hev' + Real.cos Ψ * Real.sin Ψ * hevp' +
        (Real.cos Ψ ^ 2 - Real.sin Ψ ^ 2) * horth'
  have hc₁_norm : c₁ 0 ^ 2 + c₁ 1 ^ 2 + c₁ 2 ^ 2 = 1 := by
    dsimp only [c₁]
    linear_combination
      (c₀ 0 ^ 2 + c₀ 1 ^ 2 + c₀ 2 ^ 2) * hc₂_norm + hc₀_norm -
        (c₀ 0 * c₂ 0 + c₀ 1 * c₂ 1 + c₀ 2 * c₂ 2) * hc₀₂
  have hMtM : Mᵀ * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M, Matrix.of_apply,
        Matrix.one_apply_eq]
      linear_combination hc₀_norm
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M, Matrix.of_apply,
        c₁]
      rw [Matrix.one_apply_ne (by decide)]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M, Matrix.of_apply]
      rw [Matrix.one_apply_ne (by decide)]
      linear_combination hc₀₂
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M, Matrix.of_apply,
        c₁]
      rw [Matrix.one_apply_ne (by decide)]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M, Matrix.of_apply,
        Matrix.one_apply_eq]
      linear_combination hc₁_norm
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M, Matrix.of_apply,
        c₁]
      rw [Matrix.one_apply_ne (by decide)]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M, Matrix.of_apply]
      rw [Matrix.one_apply_ne (by decide)]
      linear_combination hc₀₂
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M, Matrix.of_apply,
        c₁]
      rw [Matrix.one_apply_ne (by decide)]
      ring
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, M, Matrix.of_apply,
        Matrix.one_apply_eq]
      linear_combination hc₂_norm
  have hunit : M ∈ Matrix.unitaryGroup (Fin 3) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hMtM
  have hdet : M.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, c₁]
    linear_combination hc₁_norm
  have hSO3 : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨hunit, hdet⟩
  refine ⟨⟨M, hSO3⟩, ?_, ?_⟩
  · ext i
    rw [helixAxis_def, mulVec_single]
    simp [M, c₀]
  · ext i
    rw [helixAxisPerp_def, mulVec_single]
    simp [M, c₂]

/-- Unconditional Euclidean magnitude identity `‖Ω • helixAxis R‖ = |Ω|` for the feedforward
angular velocity command input, holding regardless of the sign of `feedforwardSpeed`. -/
theorem prop_mahoney_feedforward_abs_norm (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (e₁₁ a₁ v_norm f_norm α Ψ : ℝ) :
    ‖WithLp.toLp 2 (feedforwardSpeed e₁₁ a₁ v_norm f_norm α Ψ • helixAxis R)‖ =
      |feedforwardSpeed e₁₁ a₁ v_norm f_norm α Ψ| := by
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, norm_helixAxis, mul_one]

/-- Four-quadrant feedforward heading angle `Ψ = atan2((1 / a₂) f_norm sin α,
v_norm + (1 / a₂) f_norm cos α)` avoiding singular division when `v_norm + (1 / a₂) f_norm cos α`
vanishes or changes sign. -/
noncomputable def feedforwardAngleAtan2 (a₂ v_norm f_norm α : ℝ) : ℝ :=
  Real.arctan2 ((1 / a₂) * f_norm * Real.sin α) (v_norm + (1 / a₂) * f_norm * Real.cos α)

/-- Definitional unfolding of `feedforwardAngleAtan2`. -/
lemma feedforwardAngleAtan2_def (a₂ v_norm f_norm α : ℝ) :
    feedforwardAngleAtan2 a₂ v_norm f_norm α =
      Real.arctan2 ((1 / a₂) * f_norm * Real.sin α)
        (v_norm + (1 / a₂) * f_norm * Real.cos α) := by rfl

/-- In the open right half-plane `0 < v_norm + (1 / a₂) * f_norm * cos α`, `feedforwardAngleAtan2`
agrees with the `arctan` formula `feedforwardAngle`. -/
theorem feedforwardAngleAtan2_eq_feedforwardAngle {a₂ v_norm f_norm α : ℝ}
    (hpos : 0 < v_norm + (1 / a₂) * f_norm * Real.cos α) :
    feedforwardAngleAtan2 a₂ v_norm f_norm α = feedforwardAngle a₂ v_norm f_norm α := by
  rw [feedforwardAngleAtan2_def, feedforwardAngle_def, Real.arctan2_of_pos hpos]

/-- **Unconditional planar feedforward velocity control via `atan2`**: for any microswimmer `S`
with `S.e11 ≠ 0`, any orthonormal planar basis `(e_v, e_v_perp)` in `ℝ³`, and arbitrary real
parameters `(v_norm, f_norm, α)`, there exists an `SO(3)` swimmer orientation `R` aligned at angle
`Ψ = feedforwardAngleAtan2 S.a2 v_norm f_norm α` such that commanding `Ω • helixAxis R` with
`Ω = feedforwardSpeed S.e11 S.a1 v_norm f_norm α Ψ` yields exact closed-loop velocity
`v_norm • e_v`. -/
theorem prop_mahoney_feedforward_atan2 (S : HelicalMicroswimmer) (e_v e_v_perp : Fin 3 → ℝ)
    (hev : dotProduct e_v e_v = 1) (hevp : dotProduct e_v_perp e_v_perp = 1)
    (horth : dotProduct e_v e_v_perp = 0)
    (v_norm f_norm α : ℝ) (he11 : S.e11 ≠ 0) :
    let Ψ := feedforwardAngleAtan2 S.a2 v_norm f_norm α
    let Ω := feedforwardSpeed S.e11 S.a1 v_norm f_norm α Ψ
    let f_d : Fin 3 → ℝ := -f_norm • (Real.cos α • e_v + Real.sin α • e_v_perp)
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      helixAxis R = Real.cos Ψ • e_v + Real.sin Ψ • e_v_perp ∧
        helixAxisPerp R = (-Real.sin Ψ) • e_v + Real.cos Ψ • e_v_perp ∧
        (worldD R S).mulVec f_d + (worldE R S).mulVec (Ω • helixAxis R) = v_norm • e_v := by
  intro Ψ Ω f_d
  obtain ⟨R, haxis, haxisPerp⟩ := exists_so3_planar_frame e_v e_v_perp hev hevp horth Ψ
  refine ⟨R, haxis, haxisPerp, ?_⟩
  have horth' : dotProduct e_v_perp e_v = 0 := by rw [dotProduct_comm, horth]
  have hfd_k : dotProduct f_d (helixAxis R) = -f_norm * Real.cos (α - Ψ) := by
    change dotProduct (-f_norm • (Real.cos α • e_v + Real.sin α • e_v_perp)) (helixAxis R) = _
    rw [haxis, smul_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hev, hevp, horth, horth',
      Real.cos_sub]
    ring
  have hfd_kp : dotProduct f_d (helixAxisPerp R) = -f_norm * Real.sin (α - Ψ) := by
    change dotProduct (-f_norm • (Real.cos α • e_v + Real.sin α • e_v_perp))
      (helixAxisPerp R) = _
    rw [haxisPerp, smul_dotProduct, add_dotProduct, dotProduct_add, dotProduct_add]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, hev, hevp, horth, horth',
      Real.sin_sub]
    ring
  have hplanar : f_d = (dotProduct f_d (helixAxis R)) • helixAxis R +
      (dotProduct f_d (helixAxisPerp R)) • helixAxisPerp R := by
    rw [hfd_k, hfd_kp, haxis, haxisPerp]
    ext i
    simp only [f_d, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.cos_sub, Real.sin_sub]
    linear_combination
      f_norm * (Real.cos α * e_v i + Real.sin α * e_v_perp i) * Real.sin_sq_add_cos_sq Ψ
  rw [prop_mahoney_equiv_dynamics, worldD_mulVec_planar_decomp R S f_d hplanar, hfd_k, hfd_kp]
  set X := v_norm + (1 / S.a2) * f_norm * Real.cos α
  set Y := (1 / S.a2) * f_norm * Real.sin α
  have hx := Real.norm_mul_cos_arctan2 Y X
  have hy := Real.norm_mul_sin_arctan2 Y X
  have hΨ_eq : Real.arctan2 Y X = Ψ := rfl
  rw [hΨ_eq] at hx hy
  have hcross : X * Real.sin Ψ = Y * Real.cos Ψ := by
    by_cases h0 : X ^ 2 + Y ^ 2 = 0
    · have hX0 : X = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
      have hY0 : Y = 0 := by nlinarith [sq_nonneg X, sq_nonneg Y]
      rw [hX0, hY0, zero_mul, zero_mul]
    · have hr_pos : 0 < Real.sqrt (X ^ 2 + Y ^ 2) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
      have hmul : Real.sqrt (X ^ 2 + Y ^ 2) * (X * Real.sin Ψ - Y * Real.cos Ψ) = 0 := by
        linear_combination X * hy - Y * hx
      have hdiff := (mul_eq_zero.mp hmul).resolve_left hr_pos.ne'
      linarith
  have hperp_eq : (1 / S.a2) * f_norm * Real.sin (α - Ψ) = v_norm * Real.sin Ψ := by
    rw [Real.sin_sub]
    dsimp only [X, Y] at hcross
    linarith
  have hpar_eq : S.e11 * Ω + (1 / S.a1) * (-f_norm * Real.cos (α - Ψ)) =
      v_norm * Real.cos Ψ := by
    change S.e11 * feedforwardSpeed S.e11 S.a1 v_norm f_norm α Ψ + _ = _
    rw [feedforwardSpeed_def]
    field_simp [he11]
    ring
  rw [smul_smul, ← add_assoc, ← add_smul, hpar_eq]
  have hcoeff_kp : (1 / S.a2) * (-f_norm * Real.sin (α - Ψ)) = -(v_norm * Real.sin Ψ) := by
    linarith
  rw [hcoeff_kp, haxis, haxisPerp]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination v_norm * e_v i * Real.sin_sq_add_cos_sq Ψ

/-! ### 2. Lebesgue-Almost-Everywhere Smoothness of Isotropic ODS-ILOS Feedback -/

private lemma volume_planar_line_eq_zero (θ_r a : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      {p : EuclideanSpace ℝ (Fin 2) | ⟪pathDirPerp θ_r, p⟫ = a} = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ := (innerSL ℝ (pathDirPerp θ_r)).toLinearMap
  have hL_apply : ∀ p : EuclideanSpace ℝ (Fin 2), L p = ⟪pathDirPerp θ_r, p⟫ := fun _ ↦ rfl
  let p₀ : EuclideanSpace ℝ (Fin 2) := a • pathDirPerp θ_r
  have hp₀ : L p₀ = a := by
    rw [hL_apply, inner_smul_right, real_inner_self_eq_norm_sq, norm_pathDirPerp]
    ring
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := AffineSubspace.mk' p₀ (LinearMap.ker L)
  have hne_top : H ≠ ⊤ := by
    intro htop
    have hmem : (a + 1) • pathDirPerp θ_r ∈ H := by
      rw [htop]
      exact AffineSubspace.mem_top ℝ (EuclideanSpace ℝ (Fin 2)) _
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, hp₀] at hmem
    have hval : L ((a + 1) • pathDirPerp θ_r) = a + 1 := by
      rw [hL_apply, inner_smul_right, real_inner_self_eq_norm_sq, norm_pathDirPerp]
      ring
    linarith
  have hsub : {p : EuclideanSpace ℝ (Fin 2) | ⟪pathDirPerp θ_r, p⟫ = a} ⊆
      (H : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub,
      hL_apply, hp₀, hp, sub_self]
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume H hne_top)

private lemma volume_linear_hyperplane_eq_zero (θ_r σ₀ c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 2) × ℝ | ⟪pathDirPerp θ_r, x.1⟫ + σ₀ * x.2 = c} = 0 := by
  let S := {x : EuclideanSpace ℝ (Fin 2) × ℝ | ⟪pathDirPerp θ_r, x.1⟫ + σ₀ * x.2 = c}
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      ⟪pathDirPerp θ_r, x.1⟫ + σ₀ * x.2) :=
    (continuous_const.inner continuous_fst).add (continuous_const.mul continuous_snd)
  have hmeas : MeasurableSet S := (isClosed_eq hcont continuous_const).measurableSet
  change ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod (volume : Measure ℝ)) S = 0
  rw [Measure.prod_apply_symm hmeas, lintegral_eq_zero_iff (measurable_measure_prodMk_right hmeas)]
  refine Eventually.of_forall fun s ↦ ?_
  dsimp only [Pi.zero_apply]
  have hpre : (fun p : EuclideanSpace ℝ (Fin 2) ↦ (p, s)) ⁻¹' S =
      {p : EuclideanSpace ℝ (Fin 2) | ⟪pathDirPerp θ_r, p⟫ = c - σ₀ * s} := by
    ext p
    simp only [S, mem_preimage, Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact volume_planar_line_eq_zero θ_r (c - σ₀ * s)

/-- For any `Ω₀ > 0` and `Ω_SO > 0`, the isotropic ODS-ILOS feedback law is smooth (`C^∞`) at
Lebesgue-almost-every state `(p, s) ∈ EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem ae_contDiffAt_isotropicODSILOSFeedback {Ω₀ Ω_SO : ℝ}
    (hΩ₀ : 0 < Ω₀) (hΩ : 0 < Ω_SO)
    (e11 θ_r α_d σ₀ Δ_LOS : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    let q := 1 / (Ω₀ * e11 ^ 2)
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2) × ℝ ∂volume,
      ContDiffAt ℝ (⊤ : ℕ∞)
        (fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO
            (odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS y.1 y.2))))
        x := by
  intro q
  by_cases hzero : e11 = 0 ∨ α_d = 0
  · refine Eventually.of_forall fun x ↦ ?_
    rcases hzero with rfl | rfl
    · have hconst :
          (fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO
              (odsVecG 0 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS y.1 y.2)))) =
          fun _ ↦ WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO 0) := by
        ext y i
        have hG0 : odsVecG 0 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS y.1 y.2) = 0 := by
          rw [odsVecG_def, zero_smul, zero_mulVec]
        rw [hG0]
      rw [hconst]
      exact contDiffAt_const
    · have hconst :
          (fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO
              (odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r 0 σ₀ Δ_LOS y.1 y.2)))) =
          fun _ ↦ WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO
            (odsVecG e11 (odsDiagQ q q) d_μ 0)) := by
        ext y i
        have hv0 : ilosRefField θ_r 0 σ₀ Δ_LOS y.1 y.2 = 0 := by
          rw [ilosRefField_def, zero_smul]
        rw [hv0]
      rw [hconst]
      exact contDiffAt_const
  · push Not at hzero
    rcases hzero with ⟨he11, hα⟩
    have hq_pos : 0 < q := by positivity
    let scale := e11 * q
    have hscale_ne : scale ≠ 0 := mul_ne_zero he11 hq_pos.ne'
    let g : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) := fun y ↦
      WithLp.toLp 2 (odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS y.1 y.2))
    let c_par := scale * (⟪pathDir θ_r, d_μ⟫ - α_d * Δ_LOS)
    let disc := (Ω_SO / Ω₀) ^ 2 - c_par ^ 2
    let R := Real.sqrt disc
    let c₁ := (-⟪pathDirPerp θ_r, d_μ⟫ + R / scale) / α_d
    let c₂ := (-⟪pathDirPerp θ_r, d_μ⟫ - R / scale) / α_d
    have hnull : volume {x : EuclideanSpace ℝ (Fin 2) × ℝ | ‖g x‖ = Ω_SO / Ω₀} = 0 := by
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_union_null (volume_linear_hyperplane_eq_zero θ_r σ₀ c₁)
          (volume_linear_hyperplane_eq_zero θ_r σ₀ c₂))
      have hg_decomp : g x =
          c_par • pathDir θ_r +
            (scale * (⟪pathDirPerp θ_r, d_μ⟫ +
              α_d * (⟪pathDirPerp θ_r, x.1⟫ + σ₀ * x.2))) • pathDirPerp θ_r := by
        have hd_decomp := position_eq_path_decomp θ_r d_μ
        rw [alongTrackPos_def, crossTrackError_def] at hd_decomp
        ext i
        change (odsVecG e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2)) i = _
        rw [odsVecG_def, odsDiagQ_def, ilosRefField_eq_decomp, crossTrackError_def, smul_mulVec,
          Pi.smul_apply, Matrix.mulVec_diagonal]
        conv_lhs => rw [hd_decomp]
        simp only [c_par, scale, ite_self, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
          Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      set A_perp := scale * (⟪pathDirPerp θ_r, d_μ⟫ + α_d * (⟪pathDirPerp θ_r, x.1⟫ + σ₀ * x.2))
      have hnorm_sq : ‖g x‖ ^ 2 = c_par ^ 2 + A_perp ^ 2 := by
        rw [hg_decomp, @norm_add_sq_real (EuclideanSpace ℝ (Fin 2)),
          inner_smul_left, inner_smul_right, inner_pathDir_pathDirPerp,
          norm_smul, norm_smul, norm_pathDir, norm_pathDirPerp]
        simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero, RCLike.conj_to_real]
        ring
      have hAp_sq : A_perp ^ 2 = disc := by
        dsimp only [disc]
        rw [← hx, hnorm_sq]
        ring
      have hdisc_nn : 0 ≤ disc := by rw [← hAp_sq]; positivity
      have hR_sq : R ^ 2 = A_perp ^ 2 := by rw [Real.sq_sqrt hdisc_nn, hAp_sq]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hR_sq.symm with hpos | hneg
      · left
        change ⟪pathDirPerp θ_r, x.1⟫ + σ₀ * x.2 = c₁
        dsimp only [A_perp, c₁] at hpos ⊢
        field_simp [hscale_ne, hα] at hpos ⊢
        linarith
      · right
        change ⟪pathDirPerp θ_r, x.1⟫ + σ₀ * x.2 = c₂
        dsimp only [A_perp, c₂] at hneg ⊢
        field_simp [hscale_ne, hα] at hneg ⊢
        linarith
    rw [ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) hnull
    by_contra hne
    exact hx (contDiffAt_isotropicODSILOSFeedback_of_norm_ne hΩ₀ hΩ e11 θ_r α_d σ₀ Δ_LOS d_μ hne)

/-! ### 3. Corn-Syrup Physical Prototype, Simulation Parameters, and End-to-End Synthesis -/

/-- Experimental helical microswimmer prototype geometry from Section 5 (`n_h = 3.5`,
`θ_h = π / 4`, `r_h = 420 μm`, headless `ξ_vm = 0`, slender-body resistive-force-theory drag ratio
`ξ_⊥ / ξ_∥ = 2`). -/
noncomputable def prototypeSwimmer : HelicalMicroswimmer where
  helixTurns := 7 / 2
  pitchAngle := Real.pi / 4
  helixRadius := 420 / 1000000
  dragParallel := 1
  dragNormal := 2
  headDrag := 0
  headOffset := 0

/-- Positive axial drag coefficient `a₁ > 0` for `prototypeSwimmer`. -/
theorem prototypeSwimmer_a1_pos : 0 < prototypeSwimmer.a1 :=
  prototypeSwimmer.a1_pos (by norm_num [prototypeSwimmer]) (by norm_num [prototypeSwimmer])
    (by norm_num [prototypeSwimmer]) (by norm_num [prototypeSwimmer])
    (by norm_num [prototypeSwimmer])
    (by rw [show prototypeSwimmer.pitchAngle = Real.pi / 4 from rfl]; positivity)
    (by rw [show prototypeSwimmer.pitchAngle = Real.pi / 4 from rfl]; linarith [Real.pi_pos])

/-- Positive transverse drag coefficient `a₂ > 0` for `prototypeSwimmer`. -/
theorem prototypeSwimmer_a2_pos : 0 < prototypeSwimmer.a2 :=
  prototypeSwimmer.a2_pos (by norm_num [prototypeSwimmer]) (by norm_num [prototypeSwimmer])
    (by norm_num [prototypeSwimmer]) (by norm_num [prototypeSwimmer])
    (by norm_num [prototypeSwimmer])
    (by rw [show prototypeSwimmer.pitchAngle = Real.pi / 4 from rfl]; positivity)
    (by rw [show prototypeSwimmer.pitchAngle = Real.pi / 4 from rfl]; linarith [Real.pi_pos])

/-- Exact rational axial propulsion gain `e₁₁ = 7 / 50000 = 1.4 × 10⁻⁴ m` of `prototypeSwimmer`. -/
theorem prototypeSwimmer_e11_eq : prototypeSwimmer.e11 = 7 / 50000 := by
  have hsin_ne : Real.sin prototypeSwimmer.pitchAngle ≠ 0 := by
    simp [prototypeSwimmer, Real.sin_pi_div_four]
  rw [prototypeSwimmer.e11_eq_formula hsin_ne]
  simp only [prototypeSwimmer, Real.cos_pi_div_four, Real.sin_pi_div_four, zero_mul, add_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  norm_num

/-- Strict positivity of `prototypeSwimmer.e11`. -/
theorem prototypeSwimmer_e11_pos : 0 < prototypeSwimmer.e11 := by
  rw [prototypeSwimmer_e11_eq]
  norm_num

/-- Verification of the numerical simulation parameter check in Section 5 (`Δ_LOS = 0.75 mm`,
`α_d = 600`, `σ₀ = 0.01`, `k_d = 0.15`): `0 ≤ k_d / α_d` and
`(σ₀ α_d Δ_LOS)² + 2 α_d Δ_LOS (1 + k_d / α_d) ≤ 1`. -/
theorem simulation_params_satisfy_stabCond2 :
    let Δ_LOS : ℝ := 75 / 100000
    let α_d : ℝ := 600
    let σ₀ : ℝ := 1 / 100
    let k_d : ℝ := 15 / 100
    0 ≤ k_d / α_d ∧
      (σ₀ * α_d * Δ_LOS) ^ 2 + 2 * α_d * Δ_LOS * (1 + k_d / α_d) ≤ 1 := by
  norm_num

/-- **End-to-end joint non-vacuity and straight-line path following synthesis on
`prototypeSwimmer`**: exhibits concrete design parameters `(α_d, σ₀, Δ_LOS, k_d, Ω₀, Ω_SO)` for
`prototypeSwimmer` simultaneously satisfying:
1. Unconstrained ILOS Lyapunov matrices `P = 1 ≻ 0` and `Γ = -(Aᵀ P + P A) ≻ 0` at the true
   physical gain `γ = prototypeSwimmer.e11 * α_d`, yielding GES, steady-state velocity convergence,
   ISS, and path forward invariance;
2. Constrained isotropic ODS-ILOS feedback `u*(p, s)` satisfying the step-out bound `‖u*‖ ≤ Ω_SO`,
   pointwise velocity-tracking optimality over `permissibleVelocities`, Lebesgue-a.e. `C^∞`
   smoothness on `ℝ² × ℝ`, preservation of `AbsolutelyContinuousOnInterval` for both the control
   input `u(t)` and the swimmer velocity `v(t) = e₁₁ u(t) + d_μ`, and global existence,
   uniqueness, step-out saturation, and interval absolute continuity of closed-loop ODS-ILOS
   trajectories from every initial state `x₀`. -/
theorem prototypeSwimmer_endToEnd_lfc (θ_r : ℝ) (d_μ : EuclideanSpace ℝ (Fin 2)) :
    let S := prototypeSwimmer
    let α_d : ℝ := 100000 / 7
    let σ₀ : ℝ := 1 / 10
    let Δ_LOS : ℝ := 1
    let k_d : ℝ := 2
    let Ω₀ : ℝ := 1
    let Ω_SO : ℝ := 28 / 10
    let q : ℝ := 1 / (Ω₀ * S.e11 ^ 2)
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ :=
      -((crossTrackA (S.e11 * α_d) σ₀ k_d)ᵀ * P + P * crossTrackA (S.e11 * α_d) σ₀ k_d)
    0 < S.e11 ∧
      P.PosDef ∧
      (∃ hΓ : Γ.PosDef,
        (crossTrackA (S.e11 * α_d) σ₀ k_d)ᵀ * P + P * crossTrackA (S.e11 * α_d) σ₀ k_d = -Γ ∧
        (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2) × ℝ,
        let u := odsILOSFeedback q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x
        ‖u‖ ≤ Ω_SO ∧
          IsMinOn (odsVelocityObj (odsDiagQ q q) (ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2))
            (permissibleVelocities S.e11 Ω_SO d_μ) (S.e11 • u + d_μ)) ∧
      (∀ᵐ x : EuclideanSpace ℝ (Fin 2) × ℝ ∂volume,
        ContDiffAt ℝ (⊤ : ℕ∞) (odsILOSFeedback q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ) x) ∧
      (∀ (p : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ → ℝ) (a b : ℝ),
        AbsolutelyContinuousOnInterval (fun t ↦ (p t, s t)) a b →
        AbsolutelyContinuousOnInterval
          (fun t ↦ odsILOSFeedback q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (p t, s t)) a b ∧
        AbsolutelyContinuousOnInterval
          (fun t ↦ S.e11 • odsILOSFeedback q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (p t, s t) + d_μ)
          a b) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin 2) × ℝ,
        ∃! γ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ,
          γ 0 = x₀ ∧
          (∀ t : ℝ,
            HasDerivAt γ (odsILOSClosedLoopField q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS k_d d_μ (γ t)) t) ∧
          (∀ t : ℝ, ‖odsILOSFeedback q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t)‖ ≤ Ω_SO) ∧
          (∀ a b : ℝ,
            AbsolutelyContinuousOnInterval γ a b ∧
            AbsolutelyContinuousOnInterval
              (fun t ↦ odsILOSFeedback q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t)) a b ∧
            AbsolutelyContinuousOnInterval
              (fun t ↦ S.e11 • odsILOSFeedback q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ (γ t) + d_μ)
              a b)) := by
  intro S α_d σ₀ Δ_LOS k_d Ω₀ Ω_SO q P Γ
  have he11_eq : S.e11 = 7 / 50000 := prototypeSwimmer_e11_eq
  have he11_pos : 0 < S.e11 := prototypeSwimmer_e11_pos
  have he11_ne : S.e11 ≠ 0 := he11_pos.ne'
  have hγ_eq : S.e11 * α_d = 2 := by rw [he11_eq]; norm_num [α_d]
  have hΔ : 0 < Δ_LOS := by norm_num [Δ_LOS]
  have hΩ₀ : 0 < Ω₀ := by norm_num [Ω₀]
  have hΩ : 0 < Ω_SO := by norm_num [Ω_SO]
  have hq : 0 < q := by positivity
  obtain ⟨hP, hΓ, hlyap, hstab⟩ := exists_lyapunov_of_param_cond (γ := S.e11 * α_d)
    (σ₀ := σ₀) (Δ_LOS := Δ_LOS) (k_d := k_d) hΔ
    (by rw [hγ_eq]; norm_num [Δ_LOS])
    (by norm_num [Δ_LOS, k_d])
    (by rw [hγ_eq]; norm_num [Δ_LOS, k_d, σ₀])
  refine ⟨he11_pos, hP, ⟨hΓ, hlyap, hstab⟩, ?_, ?_, ?_,
    existsUnique_odsILOSClosedLoop_traj hq hq he11_ne hΩ hΔ θ_r α_d σ₀ k_d d_μ⟩
  · intro x
    dsimp only
    set v_d := ilosRefField θ_r α_d σ₀ Δ_LOS x.1 x.2
    set G := odsVecG S.e11 (odsDiagQ q q) d_μ v_d
    set u := odsILOSFeedback q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x
    have hu_def : u = WithLp.toLp 2 (odsOptimalControl q q S.e11 Ω_SO G) :=
      odsILOSFeedback_def q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ x
    have hu_norm : ‖u‖ ≤ Ω_SO := by
      rw [hu_def]
      exact odsOptimalControl_norm_le hq hq he11_ne hΩ G
    have hQsymm : (odsDiagQ q q).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (odsDiagQ_posDef hq hq).isHermitian
    have hmin_tr : IsMinOn (Optimization.trQuadModel (odsMatA S.e11 (odsDiagQ q q)) G)
        {w | ‖WithLp.toLp 2 w‖ ≤ Ω_SO} u.ofLp := by
      rw [hu_def]
      exact odsOptimalControl_isMinOn hq hq he11_ne hΩ G
    have hmin_ctrl : IsMinOn (odsControlObj (odsDiagQ q q) S.e11 d_μ v_d)
        {w | ‖w‖ ≤ Ω_SO} u :=
      (isMinOn_odsControlObj_iff_trQuadModel hQsymm S.e11 Ω_SO d_μ v_d u).mpr hmin_tr
    exact ⟨hu_norm,
      (isMinOn_odsVelocityObj_iff_odsControlObj (odsDiagQ q q) S.e11 Ω_SO d_μ v_d u).mpr
        hmin_ctrl⟩
  · have hfun : odsILOSFeedback q q S.e11 Ω_SO θ_r α_d σ₀ Δ_LOS d_μ =
        fun y : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          WithLp.toLp 2 (isotropicODSControl Ω₀ Ω_SO
            (odsVecG S.e11 (odsDiagQ q q) d_μ (ilosRefField θ_r α_d σ₀ Δ_LOS y.1 y.2))) := by
      ext y i
      rw [odsILOSFeedback_def]
      exact congrFun (prop_trsSol_isotropic hΩ₀ he11_ne hΩ rfl rfl _) i
    rw [hfun]
    exact ae_contDiffAt_isotropicODSILOSFeedback hΩ₀ hΩ S.e11 θ_r α_d σ₀ Δ_LOS d_μ
  · intro p s a b hγ
    have hu_ac := absolutelyContinuousOnInterval_odsILOSFeedback hq hq he11_ne hΩ
      θ_r α_d σ₀ Δ_LOS d_μ hγ
    have raff : LipschitzWith (⟨|S.e11|, abs_nonneg _⟩ : NNReal)
        (fun w : EuclideanSpace ℝ (Fin 2) ↦ S.e11 • w + d_μ) := by
      refine lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_
      change ‖(S.e11 • w₁ + d_μ) - (S.e11 • w₂ + d_μ)‖ ≤ |S.e11| * ‖w₁ - w₂‖
      rw [add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact ⟨hu_ac, raff.comp_absolutelyContinuousOnInterval hu_ac⟩

/-! ### 4. Genuine-Carrier Counterexamples for Compiled-Source Discrepancies -/

/-- **Counterexample to the unsigned magnitude formula (`\label{eq:fdfwdMag}`)**: for the genuine
physical swimmer `prototypeSwimmer` (`a₁ > 0, a₂ > 0, e₁₁ > 0`) under downward gravity (`α = π`,
`f_norm = prototypeSwimmer.a1`) and slow downward desired velocity (`v_norm = 1 / 2 > 0`), the
denominator `v_norm + (1 / a₂) f_norm cos α` is nonzero and `feedforwardAngle = 0`, yet the literal
right-hand side `feedforwardSpeed` of `\label{eq:fdfwdMag}` is strictly negative, so no vector `u`
can satisfy `‖u‖ = feedforwardSpeed`. -/
theorem unrepaired_fdfwdMag_sign_counterexample :
    let S := prototypeSwimmer
    let v_norm : ℝ := 1 / 2
    let f_norm : ℝ := S.a1
    let α : ℝ := Real.pi
    let Ψ := feedforwardAngle S.a2 v_norm f_norm α
    0 < S.a1 ∧ 0 < S.a2 ∧ 0 < S.e11 ∧ 0 < v_norm ∧ 0 < f_norm ∧
      v_norm + (1 / S.a2) * f_norm * Real.cos α ≠ 0 ∧
      Ψ = 0 ∧
      feedforwardSpeed S.e11 S.a1 v_norm f_norm α Ψ < 0 ∧
      ¬ ∃ u : EuclideanSpace ℝ (Fin 3),
        ‖u‖ = feedforwardSpeed S.e11 S.a1 v_norm f_norm α Ψ := by
  intro S v_norm f_norm α Ψ
  have ha1 : 0 < S.a1 := prototypeSwimmer_a1_pos
  have ha2 : 0 < S.a2 := prototypeSwimmer_a2_pos
  have he11 : 0 < S.e11 := prototypeSwimmer_e11_pos
  have ha1_lt_a2 : S.a1 < S.a2 := by
    change prototypeSwimmer.a1 < prototypeSwimmer.a2
    rw [HelicalMicroswimmer.a1_def, HelicalMicroswimmer.a2_def, HelicalMicroswimmer.aH1_def,
      HelicalMicroswimmer.aH2_def]
    simp only [prototypeSwimmer, add_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsin_pos : 0 < Real.sqrt 2 / 2 := by positivity
    rw [hsq]
    exact div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hsin_pos
  have hden : v_norm + (1 / S.a2) * f_norm * Real.cos α ≠ 0 := by
    simp only [v_norm, f_norm, α, Real.cos_pi]
    have hdiv_ne : S.a1 / S.a2 ≠ 1 / 2 := by
      change prototypeSwimmer.a1 / prototypeSwimmer.a2 ≠ 1 / 2
      rw [HelicalMicroswimmer.a1_def, HelicalMicroswimmer.a2_def, HelicalMicroswimmer.aH1_def,
        HelicalMicroswimmer.aH2_def]
      simp only [prototypeSwimmer, add_zero, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have hsin_ne : Real.sqrt 2 / 2 ≠ 0 := by positivity
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [hsq]
      intro heq
      field_simp [hsin_ne, hpi_ne] at heq
      linarith [Real.pi_pos]
    intro h0
    apply hdiv_ne
    field_simp [ha2.ne'] at h0 ⊢
    linarith
  have hΨ : Ψ = 0 := by
    simp [Ψ, feedforwardAngle_def, α, Real.sin_pi]
  have hspd_neg : feedforwardSpeed S.e11 S.a1 v_norm f_norm α Ψ < 0 := by
    rw [feedforwardSpeed_def, hΨ]
    simp only [v_norm, f_norm, α, sub_zero, Real.cos_zero, Real.cos_pi]
    have hnum : 1 / 2 * 1 + 1 / S.a1 * S.a1 * -1 = -(1 / 2 : ℝ) := by
      field_simp [ha1.ne']
      ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (by norm_num) he11
  refine ⟨ha1, ha2, he11, by norm_num [v_norm], ha1, hden, hΨ, hspd_neg, ?_⟩
  rintro ⟨u, hu⟩
  linarith [norm_nonneg u]

/-- **Counterexample to the mis-scaled cross-track derivative formulas (`\label{eq:zdyn}`,
`\label{eq:los3}`)**: along an explicit trajectory of `prototypeSwimmer` under `nominalControl 1 0`
and `ilosRefField`, the true cross-track derivative strictly disagrees with both
`-e₁₁ α_d (ε + σ₀ s) + α_d d_μ^⊥` and `-α_d ε - α_d σ₀ s + α_d d_μ^⊥`. -/
theorem unrepaired_los3_chainRule_counterexample :
    let S := prototypeSwimmer
    let θ_r : ℝ := 0
    let α_d : ℝ := 600
    let σ₀ : ℝ := 1 / 100
    let Δ_LOS : ℝ := 75 / 100000
    let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 1
    let s : ℝ → ℝ := fun _ ↦ 0
    let d_μ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 fun i ↦ if i = 0 then 0 else 1
    let v₀ : EuclideanSpace ℝ (Fin 2) :=
      S.e11 • nominalControl 1 0 (ilosRefField θ_r α_d σ₀ Δ_LOS p₀ (s 0)) + d_μ 0
    let p : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p₀ + t • v₀
    let ε₀ := crossTrackError θ_r (p 0)
    let d_perp := disturbPerp θ_r (d_μ 0)
    0 < S.e11 ∧ 0 < α_d ∧ 0 < σ₀ ∧ 0 < Δ_LOS ∧
      HasDerivAt p (S.e11 • nominalControl 1 0 (ilosRefField θ_r α_d σ₀ Δ_LOS (p 0) (s 0)) +
        d_μ 0) 0 ∧
      deriv (fun t ↦ crossTrackError θ_r (p t)) 0 ≠
        S.e11 * α_d * (-ε₀ - σ₀ * s 0) + α_d * d_perp ∧
      deriv (fun t ↦ crossTrackError θ_r (p t)) 0 ≠
        -α_d * ε₀ - α_d * σ₀ * s 0 + α_d * d_perp := by
  intro S θ_r α_d σ₀ Δ_LOS p₀ s d_μ v₀ p ε₀ d_perp
  have he11_eq : S.e11 = 7 / 50000 := prototypeSwimmer_e11_eq
  have hp0_eq : p 0 = p₀ := by simp [p]
  have hp_deriv : HasDerivAt p
      (S.e11 • nominalControl 1 0 (ilosRefField θ_r α_d σ₀ Δ_LOS (p 0) (s 0)) + d_μ 0) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • v₀) v₀ 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const v₀
    simpa only [hp0_eq] using h1.const_add p₀
  have hp_deriv' : HasDerivAt p
      (S.e11 • ilosRefField θ_r α_d σ₀ Δ_LOS (p 0) (s 0) + d_μ 0) 0 := by
    simpa only [nominalControl_one_zero] using hp_deriv
  have hε_deriv :=
    (hasDerivAt_crossTrackError_closedLoop θ_r S.e11 α_d σ₀ Δ_LOS p s d_μ hp_deriv').deriv
  have hε₀ : ε₀ = 1 := by
    change crossTrackError 0 (p 0) = 1
    rw [hp0_eq, crossTrackError_eq_coords]
    simp [p₀]
  have hd_perp : d_perp = 1 := by
    change disturbPerp 0 (d_μ 0) = 1
    rw [disturbPerp_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp [d_μ]
  refine ⟨prototypeSwimmer_e11_pos, by norm_num [α_d], by norm_num [σ₀], by norm_num [Δ_LOS],
    hp_deriv, ?_, ?_⟩
  · rw [hε_deriv]
    change -S.e11 * α_d * ε₀ - S.e11 * α_d * σ₀ * s 0 + d_perp ≠ _
    rw [he11_eq, hε₀, hd_perp]
    norm_num [α_d, σ₀, s]
  · rw [hε_deriv]
    change -S.e11 * α_d * ε₀ - S.e11 * α_d * σ₀ * s 0 + d_perp ≠ _
    rw [he11_eq, hε₀, hd_perp]
    norm_num [α_d, σ₀, s]

/-- **Counterexample to the ultimate-ball radius in `\label{prop:los}`**: under positive design
gains (`α_d = 1 / 5`, `k_d = 1 / 5`, `σ₀ = 1 / 100`, `Δ_LOS = 10`), `P = 1 ≻ 0`,
`Γ = -(Aᵀ P + P A) ≻ 0`, the literal eigenvalue hypothesis
`P 0 1 / Δ_LOS + √(P 0 1² + P 1 1²)(α_d + 1 / Δ_LOS) < λ_min(Γ)`, and constant bounded disturbance
`d_μ` with `‖d_μ t‖ = 24 / 25 < 1 = d*` (both Euclidean and `ℓ^∞` coordinate norms), an explicit
solution trajectory `x(t)` of `\label{eq:xCrossdyn}` remains strictly outside
`Metric.ball 0 (d* * (λ_max(P) / λ_min(P)))` for all `t ≥ 0`. -/
theorem unrepaired_prop_los_ultimate_ball_counterexample :
    let α_d : ℝ := 1 / 5
    let k_d : ℝ := 1 / 5
    let σ₀ : ℝ := 1 / 100
    let Δ_LOS : ℝ := 10
    let d_star : ℝ := 1
    let c : ℝ := 24 / 25
    let d_μ : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 fun i ↦ if i = 0 then 0 else c
    let P : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ :=
      -((crossTrackA α_d σ₀ k_d)ᵀ * P + P * crossTrackA α_d σ₀ k_d)
    let s_eq : ℝ := Δ_LOS * c / (k_d * (c ^ 2 + Δ_LOS ^ 2) + Δ_LOS * σ₀)
    let ε_eq : ℝ := c - σ₀ * s_eq
    let x : ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then ε_eq else s_eq
    0 < α_d ∧ 0 < k_d ∧ 0 < σ₀ ∧ 0 < Δ_LOS ∧ 0 < d_star ∧
      (∀ t, ‖d_μ t‖ < d_star ∧ max |(d_μ t) 0| |(d_μ t) 1| < d_star) ∧
      ∃ (hP : P.PosDef) (hΓ : Γ.PosDef),
        (crossTrackA α_d σ₀ k_d)ᵀ * P + P * crossTrackA α_d σ₀ k_d = -Γ ∧
        P 0 1 / Δ_LOS + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2) * (α_d + 1 / Δ_LOS) <
          hΓ.isHermitian.minEigenvalue ∧
        (∀ t, HasDerivAt x (crossTrackDrift α_d σ₀ Δ_LOS k_d α_d (x t)
          (disturbPerp 0 (d_μ t))) t) ∧
        ¬ (∀ᶠ t in atTop, WithLp.toLp 2 (x t) ∈
          Metric.ball 0 (d_star *
            (hP.isHermitian.maxEigenvalue / hP.isHermitian.minEigenvalue))) := by
  intro α_d k_d σ₀ Δ_LOS d_star c d_μ P Γ s_eq ε_eq x
  have hd_norm : ∀ t, ‖d_μ t‖ < d_star ∧ max |(d_μ t) 0| |(d_μ t) 1| < d_star := by
    intro t
    have hsq : ‖d_μ t‖ ^ 2 = (24 / 25 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [d_μ, c]
    constructor
    · nlinarith [norm_nonneg (d_μ t), show d_star = 1 from rfl]
    · change max |(0 : ℝ)| |c| < d_star
      norm_num [c, d_star]
  have hP : P.PosDef := Matrix.PosDef.one
  have hΓ_symm : Γ.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Γ, P]
  have hΓ_tr : Γ.trace = 4 / 5 := by
    simp [Γ, P, Matrix.trace_fin_two, α_d, k_d]
    norm_num
  have hΓ_det : Γ.det = 39999 / 250000 := by
    simp [Γ, P, Matrix.det_fin_two, α_d, k_d, σ₀]
    norm_num
  have hΓ : Γ.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hΓ_symm).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨by linarith, by linarith⟩
  have hΓ_min : hΓ.isHermitian.minEigenvalue = 199 / 500 := by
    rw [hΓ.isHermitian.minEigenvalue_congr rfl (Matrix.isHermitian_iff_isSymm.mpr hΓ_symm),
      Matrix.minEigenvalue_fin_two_of_isSymm hΓ_symm, hΓ_tr, hΓ_det]
    have hdisc : (4 / 5 : ℝ) ^ 2 - 4 * (39999 / 250000) = (1 / 250 : ℝ) ^ 2 := by norm_num
    rw [hdisc, Real.sqrt_sq (by norm_num)]
    norm_num
  have hP_symm : P.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hP_tr : P.trace = 2 := by simp [P]
  have hP_det : P.det = 1 := by simp [P]
  have hP_max : hP.isHermitian.maxEigenvalue = 1 := by
    have hirr : hP.isHermitian = Matrix.isHermitian_iff_isSymm.mpr hP_symm := rfl
    rw [hirr, Matrix.maxEigenvalue_fin_two_of_isSymm hP_symm, hP_tr, hP_det]
    norm_num
  have hP_min : hP.isHermitian.minEigenvalue = 1 := by
    have hirr : hP.isHermitian = Matrix.isHermitian_iff_isSymm.mpr hP_symm := rfl
    rw [hirr, Matrix.minEigenvalue_fin_two_of_isSymm hP_symm, hP_tr, hP_det]
    norm_num
  have heig_cond : P 0 1 / Δ_LOS + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2) * (α_d + 1 / Δ_LOS) <
      hΓ.isHermitian.minEigenvalue := by
    rw [hΓ_min]
    simp [P, Δ_LOS, α_d]
    norm_num
  have hd_perp : ∀ t, disturbPerp 0 (d_μ t) = c := by
    intro t
    rw [disturbPerp_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp [d_μ]
  have hdrift_zero : ∀ t, crossTrackDrift α_d σ₀ Δ_LOS k_d α_d (x t) (disturbPerp 0 (d_μ t)) =
      0 := by
    intro t
    ext i
    rw [hd_perp t]
    fin_cases i
    · simp only [Fin.zero_eta, crossTrackDrift_zero, x, ↓reduceIte, one_ne_zero, Pi.zero_apply,
        ε_eq]
      ring
    · simp only [Fin.mk_one, crossTrackDrift_one, ilosIntegratorDrift_def, x, one_ne_zero,
        ↓reduceIte, Pi.zero_apply]
      have hsum : ε_eq + σ₀ * s_eq = c := by simp [ε_eq]
      rw [hsum]
      simp only [s_eq, ε_eq, k_d, σ₀, Δ_LOS, c]
      norm_num
  have hode : ∀ t, HasDerivAt x (crossTrackDrift α_d σ₀ Δ_LOS k_d α_d (x t)
      (disturbPerp 0 (d_μ t))) t := by
    intro t
    rw [hdrift_zero t]
    exact hasDerivAt_const t _
  refine ⟨by norm_num [α_d], by norm_num [k_d], by norm_num [σ₀], by norm_num [Δ_LOS],
    by norm_num [d_star], hd_norm, hP, hΓ, by simp [Γ], heig_cond, hode, ?_⟩
  intro hev
  obtain ⟨t, ht⟩ := hev.exists
  rw [Metric.mem_ball, dist_zero_right, hP_max, hP_min, div_one, mul_one] at ht
  have hsq_gt : 1 < ‖WithLp.toLp 2 (x t)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [x, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs,
      ε_eq, s_eq, k_d, σ₀, Δ_LOS, c]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 (x t)), show d_star = 1 from rfl]

/-- **Counterexample to the printed `Γ`-eigenvalue quadratic polynomial**: for positive-definite
`P = [[2, 1], [1, 2]]` (`p₁₁ = p₂₂ = 2`, `p₁₂ = 1`) and positive gains `α_d = 1`, `k_d = 3 / 4`,
`σ₀ = 1 / 2`, `2 α_d p₁₂ r` at `r = 27 / 8` is an exact eigenvalue of the positive-definite matrix
`Γ = -(Aᵀ P + P A)` (`27 / 4`), yet the printed polynomial `P(r)` in Section 4.1 is nonzero. -/
theorem unrepaired_gamma_poly_counterexample :
    let α_d : ℝ := 1
    let k_d : ℝ := 3 / 4
    let σ₀ : ℝ := 1 / 2
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let Γ : Matrix (Fin 2) (Fin 2) ℝ :=
      -((crossTrackA α_d σ₀ k_d)ᵀ * P + P * crossTrackA α_d σ₀ k_d)
    let r : ℝ := 27 / 8
    0 < α_d ∧ 0 < k_d ∧ 0 < σ₀ ∧ P.PosDef ∧ Γ.PosDef ∧ P 0 0 = P 1 1 ∧ P 0 1 ≠ 0 ∧
      Matrix.det ((2 * α_d * P 0 1 * r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Γ) = 0 ∧
      r ^ 2 - (k_d / α_d + P 0 0 / P 0 1 + σ₀ * P 1 1 / P 0 1) * r +
        σ₀ * P 0 0 * P 1 1 / P 0 1 ^ 2 -
        (1 / 4) * (σ₀ * P 0 0 / P 0 1 + (1 + k_d / α_d) * (P 1 1 / P 0 1)) ^ 2 ≠ 0 := by
  intro α_d k_d σ₀ P Γ r
  have hPsymm : P.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hP_posDef : P.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hPsymm).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨by simp [P, Matrix.trace_fin_two],
       by simp [P, Matrix.det_fin_two]; norm_num⟩
  have hΓsymm : Γ.IsSymm := by
    rw [Matrix.IsSymm, show Γ = -((crossTrackA α_d σ₀ k_d)ᵀ * P + P * crossTrackA α_d σ₀ k_d)
      from rfl, transpose_neg, transpose_add, transpose_mul, transpose_mul, transpose_transpose,
      hPsymm.eq, add_comm]
  have hΓ_posDef : Γ.PosDef :=
    (Matrix.isHermitian_iff_isSymm.mpr hΓsymm).posDef_fin_two_iff_trace_pos_and_det_pos.mpr
      ⟨by simp [Γ, P, α_d, k_d, σ₀, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
          norm_num,
       by simp [Γ, P, α_d, k_d, σ₀, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
          norm_num⟩
  have hp01_ne : P 0 1 ≠ 0 := by
    change (1 : ℝ) ≠ 0
    norm_num
  have hdet_zero :
      Matrix.det ((2 * α_d * P 0 1 * r) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Γ) = 0 := by
    simp [Γ, P, α_d, k_d, σ₀, r, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hpoly_ne :
      r ^ 2 - (k_d / α_d + P 0 0 / P 0 1 + σ₀ * P 1 1 / P 0 1) * r +
        σ₀ * P 0 0 * P 1 1 / P 0 1 ^ 2 -
        (1 / 4) * (σ₀ * P 0 0 / P 0 1 + (1 + k_d / α_d) * (P 1 1 / P 0 1)) ^ 2 ≠ 0 := by
    change (27 / 8 : ℝ) ^ 2 - ((3 / 4) / 1 + 2 / 1 + (1 / 2) * 2 / 1) * (27 / 8) +
        (1 / 2) * 2 * 2 / 1 ^ 2 -
        (1 / 4) * ((1 / 2) * 2 / 1 + (1 + (3 / 4) / 1) * (2 / 1)) ^ 2 ≠ 0
    norm_num
  exact ⟨by norm_num [α_d], by norm_num [k_d], by norm_num [σ₀], hP_posDef, hΓ_posDef, rfl,
    hp01_ne, hdet_zero, hpoly_ne⟩

/-- **Counterexample to the parameter sufficiency inequality (`\label{eq:stabCond2}`)**: at
positive parameters `α_d = 1 / 8`, `k_d = 1 / 8`, `σ₀ = 1`, and `Δ_LOS = 1`, both inequalities of
`\label{eq:stabCond2}` hold (`33 / 64 ≤ 1`), yet no positive-definite `P, Γ` with `P 0 0 = P 1 1`
satisfy `\label{eq:stabCond}`. -/
theorem unrepaired_stabCond2_counterexample :
    let α_d : ℝ := 1 / 8
    let k_d : ℝ := 1 / 8
    let σ₀ : ℝ := 1
    let Δ_LOS : ℝ := 1
    0 < α_d ∧ 0 < k_d ∧ 0 < σ₀ ∧ 0 < Δ_LOS ∧
      0 ≤ k_d / α_d ∧
      (σ₀ * α_d * Δ_LOS) ^ 2 + 2 * α_d * Δ_LOS * (1 + k_d / α_d) ≤ 1 ∧
      ¬ ∃ (P Γ : Matrix (Fin 2) (Fin 2) ℝ), P.PosDef ∧ P 0 0 = P 1 1 ∧ ∃ hΓ : Γ.PosDef,
        (crossTrackA α_d σ₀ k_d)ᵀ * P + P * crossTrackA α_d σ₀ k_d = -Γ ∧
        (P 0 1 + Real.sqrt (P 0 1 ^ 2 + P 1 1 ^ 2)) / Δ_LOS < hΓ.isHermitian.minEigenvalue := by
  intro α_d k_d σ₀ Δ_LOS
  refine ⟨by norm_num [α_d], by norm_num [k_d], by norm_num [σ₀], by norm_num [Δ_LOS],
    by norm_num [α_d, k_d], by norm_num [α_d, k_d, σ₀, Δ_LOS], ?_⟩
  rintro ⟨P, Γ, hP, hp_eq, hΓ, hlyap, hlt⟩
  have hPsymm : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  have hdetP : 0 < P.det := hP.det_pos
  rw [Matrix.det_fin_two, hPsymm.apply 0 1, ← hp_eq] at hdetP
  have hP00 : 0 < P 0 0 := by
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have h1 := hP.isHermitian.minEigenvalue_mul_dotProduct_le e₀
    have he₀ : dotProduct e₀ e₀ = 1 := by simp [e₀, dotProduct]
    have hPe₀ : dotProduct e₀ (P.mulVec e₀) = P 0 0 := by simp [e₀, dotProduct, mulVec]
    rw [he₀, mul_one, hPe₀] at h1
    exact hP.minEigenvalue_pos.trans_le h1
  have habs_lt : |P 0 1| < P 0 0 := by
    have hsq : |P 0 1| ^ 2 < P 0 0 ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (P 0 1)]
  have hΓ00 : Γ 0 0 = (1 / 4 : ℝ) * P 0 0 := by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlyap
    simp [Matrix.mul_apply, Fin.sum_univ_two, α_d] at h00
    linarith
  have hmin_le : hΓ.isHermitian.minEigenvalue ≤ Γ 0 0 := by
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    have h1 := hΓ.isHermitian.minEigenvalue_mul_dotProduct_le e₀
    have he₀ : dotProduct e₀ e₀ = 1 := by simp [e₀, dotProduct]
    have hΓe₀ : dotProduct e₀ (Γ.mulVec e₀) = Γ 0 0 := by simp [e₀, dotProduct, mulVec]
    rw [he₀, mul_one, hΓe₀] at h1
    exact h1
  rw [show Δ_LOS = 1 from rfl, div_one, ← hp_eq] at hlt
  have hrhs : Real.sqrt (P 0 1 ^ 2 + P 0 0 ^ 2) < (1 / 4 : ℝ) * P 0 0 - P 0 1 := by linarith
  have hrhs_pos : 0 ≤ (1 / 4 : ℝ) * P 0 0 - P 0 1 :=
    le_trans (Real.sqrt_nonneg _) hrhs.le
  have hsq_lt : P 0 1 ^ 2 + P 0 0 ^ 2 < ((1 / 4 : ℝ) * P 0 0 - P 0 1) ^ 2 := by
    have h1 : |Real.sqrt (P 0 1 ^ 2 + P 0 0 ^ 2)| < |(1 / 4 : ℝ) * P 0 0 - P 0 1| := by
      rwa [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hrhs_pos]
    simpa only [Real.sq_sqrt (show 0 ≤ P 0 1 ^ 2 + P 0 0 ^ 2 by positivity)] using sq_lt_sq.mpr h1
  have hp01_gt : -P 0 0 < P 0 1 := (abs_lt.mp habs_lt).1
  nlinarith

end Papers.arxiv_2104_14241
