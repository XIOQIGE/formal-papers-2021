module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Freire, Xiangru Xu, "Flatness-based
   Quadcopter Trajectory Planning and Tracking with Continuous-time Safety Guarantees",
   arXiv:2111.00951 (v1), https://arxiv.org/abs/2111.00951, DOI:
   https://doi.org/10.1109/TCST.2023.3250954. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00951.QuadcopterModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FinCases

/-!
# Acceleration Cone Attitude Bound (Lemma 3), 6D Reduced Model `Ψ`, and Kinematic Consistency

This module formalizes Lemma 3, Section II.A (`Eq. (1b)` and
trajectory-level flatness kinematic consistency), and Section V.A of Freire and Xu
(`arXiv:2111.00951v1`):

1. **Acceleration cone angle bound (`Lemma 3`)**: `coneMatrixA`, `epsilonCone g ε`
   (`\mathcal{K}_ε`), convexity `convex_epsilonCone`, positivity of vertical thrust component
   `z_pos_of_mem_epsilonCone_ne_zero`, and `abs_flatPhi_theta_le_of_mem_epsilonCone` proving
   `accel ∈ epsilonCone g ε → |φ|, |θ| ≤ ε` independently of yaw `ψ`.
2. **6D reduced dynamics `Ψ` and repaired inverse `invPsi`**: feedback-linearizing map `psiMap`,
   both the paper's Eq. `(50b)` (`\eqref{inverpsi2}`) formula `invPsiPaper` and the repaired
   inverse `invPsi` with `cos θ` in the numerator, exact right-inverse identity
   `psiMap g (invPsi g μ ψ) = μ` for `0 < μ 2 + g`, and
   `abs_invPsi_phi_theta_le_of_mem_epsilonCone`.
3. **Eq. `(1b)` (`angVelMapInv`) & differential-flatness kinematic consistency**:
   explicit inverse `N⁻¹(ξ)` (`angVelMapInv_mul_angVelMap`, `mulVec_angVelMapInv_eq_iff`),
   `hasDerivAt_flatBodyZ`, `angVelMap_third_eq_flatRRepaired`, and
   `flatMap_angVel_consistency` proving along any differentiable `(r'', ψ)` with `0 < r'' 2 + g`
   that `ω = N(ξ) ξ'` matches `(flatP, flatQ, flatRRepaired)` and `ξ' = N⁻¹(ξ) ω`.
-/

@[expose] public section

open Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2111_00951

/-! ### 1. Acceleration Cone Angle Bound (Lemma 3) -/

/-- Matrix `A_ε = |cot ε| [x_W, y_W, 0]` for the angular constraint cone
`\eqref{ang_bounds_cone}`. -/
noncomputable def coneMatrixA (ε : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |cos ε / sin ε| • !![1, 0, 0; 0, 1, 0; 0, 0, 0]

/-- Apply `coneMatrixA ε` to a 3-vector `p ∈ ℝ³`. -/
noncomputable def coneMatrixAMul (ε : ℝ) (p : Vec3) : Vec3 :=
  WithLp.toLp 2 (Matrix.mulVec (coneMatrixA ε) p.ofLp)

theorem coneMatrixAMul_apply (ε : ℝ) (p : Vec3) :
    coneMatrixAMul ε p = vec3 (|cos ε / sin ε| * p 0) (|cos ε / sin ε| * p 1) 0 := by
  ext i
  fin_cases i <;>
    simp [coneMatrixAMul, coneMatrixA, dotProduct, Fin.sum_univ_three, vec3_def]

@[simp] theorem norm_sq_coneMatrixAMul (ε : ℝ) (p : Vec3) :
    ‖coneMatrixAMul ε p‖ ^ 2 = (cos ε / sin ε) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) := by
  rw [coneMatrixAMul_apply, norm_sq_vec3, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    mul_pow, mul_pow, sq_abs]
  ring

/-- Acceleration cone `\mathcal{K}_ε = {p ∈ ℝ³ | ‖A_ε p‖₂ ≤ p₃ + g}` (Eq. `(27)`,
`\eqref{ang_bounds_cone}`). -/
def epsilonCone (g ε : ℝ) : Set Vec3 :=
  {p : Vec3 | ‖coneMatrixAMul ε p‖ ≤ p 2 + g}

@[simp] theorem mem_epsilonCone_iff (g ε : ℝ) (p : Vec3) :
    p ∈ epsilonCone g ε ↔ ‖coneMatrixAMul ε p‖ ≤ p 2 + g := Iff.rfl

theorem convex_epsilonCone (g ε : ℝ) : Convex ℝ (epsilonCone g ε) := by
  intro x hx y hy a b ha hb hab
  rw [mem_epsilonCone_iff] at hx hy ⊢
  have hlin : coneMatrixAMul ε (a • x + b • y) =
      a • coneMatrixAMul ε x + b • coneMatrixAMul ε y := by
    ext i
    rw [coneMatrixAMul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
      smul_eq_mul, coneMatrixAMul_apply, coneMatrixAMul_apply]
    fin_cases i <;> simp <;> ring
  rw [hlin]
  calc
    ‖a • coneMatrixAMul ε x + b • coneMatrixAMul ε y‖
        ≤ ‖a • coneMatrixAMul ε x‖ + ‖b • coneMatrixAMul ε y‖ := norm_add_le _ _
    _ = a * ‖coneMatrixAMul ε x‖ + b * ‖coneMatrixAMul ε y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (x 2 + g) + b * (y 2 + g) := by gcongr
    _ = (a • x + b • y) 2 + g := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination g * hab

/-- Nonzero thrust vector in `epsilonCone g ε` has strictly positive vertical component
`p 2 + g > 0`. -/
theorem z_pos_of_mem_epsilonCone_ne_zero {g ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < π / 2) {p : Vec3}
    (hp : p ∈ epsilonCone g ε) (hT : flatThrust g p ≠ 0) : 0 < p 2 + g := by
  rw [mem_epsilonCone_iff] at hp
  have hz_nonneg : 0 ≤ p 2 + g := (norm_nonneg _).trans hp
  refine lt_of_le_of_ne hz_nonneg (fun h0 ↦ hT ?_)
  have hnorm0 : ‖coneMatrixAMul ε p‖ = 0 :=
    le_antisymm (hp.trans_eq h0.symm) (norm_nonneg _)
  have hsq0 : (cos ε / sin ε) ^ 2 * (p 0 ^ 2 + p 1 ^ 2) = 0 := by
    rw [← norm_sq_coneMatrixAMul, hnorm0, zero_pow two_ne_zero]
  have hsin : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (hεpi.trans (by linarith [pi_pos]))
  have hcos : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hεpi⟩
  have hcot_ne : (cos ε / sin ε) ^ 2 ≠ 0 := pow_ne_zero 2 (div_pos hcos hsin).ne'
  have hp01 : p 0 ^ 2 + p 1 ^ 2 = 0 := (mul_eq_zero.mp hsq0).resolve_left hcot_ne
  have hp0 : p 0 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p 1)]) (sq_nonneg _))
  have hp1 : p 1 = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (p 0)]) (sq_nonneg _))
  rw [flatThrust_def, hp0, hp1, ← h0]
  simp

/-- **Lemma 3**: If `0 < ε < π / 2` and `r̈ ∈ K_ε`, then the
flatness-recovered roll and pitch angles satisfy `|φ| ≤ ε` and `|θ| ≤ ε` for every yaw `ψ`. -/
theorem abs_flatPhi_theta_le_of_mem_epsilonCone {g ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < π / 2)
    {accel : Vec3} (haccel : accel ∈ epsilonCone g ε) (ψ : ℝ) :
    |flatPhi g accel ψ| ≤ ε ∧ |flatTheta g accel ψ| ≤ ε := by
  by_cases hT0 : flatThrust g accel = 0
  · have hzB0 : flatBodyZ g accel = 0 := by simp [flatBodyZ_def, hT0]
    have hcr0 : cross3 (flatYC ψ) (flatBodyZ g accel) = 0 := by
      rw [hzB0]; ext i; fin_cases i <;> simp
    have hxB0 : flatBodyX g accel ψ = 0 := by simp [flatBodyX_def, hcr0]
    have hyB0 : flatBodyY g accel ψ = 0 := by
      rw [flatBodyY_def, hzB0, hxB0]; ext i; fin_cases i <;> simp
    simp [flatPhi_def, flatTheta_def, hxB0, hyB0, hε0.le]
  · have hsin : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (hεpi.trans (by linarith [pi_pos]))
    have hcos : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hεpi⟩
    have hsin_eps : arcsin (sin ε) = ε := arcsin_sin (by linarith) (by linarith)
    have hcone_sq : (cos ε / sin ε) ^ 2 * (accel 0 ^ 2 + accel 1 ^ 2) ≤ (accel 2 + g) ^ 2 := by
      rw [← norm_sq_coneMatrixAMul]
      exact pow_le_pow_left₀ (norm_nonneg _) haccel 2
    have hTpos : 0 < flatThrust g accel := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hT0)
    set zB := flatBodyZ g accel
    set u := inner ℝ (flatXC ψ) zB
    set v := inner ℝ (flatYC ψ) zB
    set w := inner ℝ zW zB
    obtain ⟨hz_eq, huw_sum⟩ := decomp_flatBodyZ g accel ψ
    have hsum1 : u ^ 2 + v ^ 2 + w ^ 2 = 1 := huw_sum hT0
    have hwz2 : w = zB 2 := by
      rw [show w = inner ℝ zW zB by rfl, inner_vec3]; simp
    have h_uv_sq : u ^ 2 + v ^ 2 = zB 0 ^ 2 + zB 1 ^ 2 := by
      have hz012 : zB 0 ^ 2 + zB 1 ^ 2 + zB 2 ^ 2 = 1 := by
        rw [← norm_sq_vec3, flatBodyZ_norm hT0, one_pow]
      rw [← hwz2] at hz012
      linarith
    have hzB_div : zB 0 = accel 0 / flatThrust g accel ∧
        zB 1 = accel 1 / flatThrust g accel ∧ zB 2 = (accel 2 + g) / flatThrust g accel := by
      simp only [zB, flatBodyZ_def, PiLp.smul_apply, smul_eq_mul, flatThrustVec_zero,
        flatThrustVec_one, flatThrustVec_two, inv_mul_eq_div, and_self]
    have hcone_zB : (u ^ 2 + v ^ 2) * cos ε ^ 2 ≤ w ^ 2 * sin ε ^ 2 := by
      rw [h_uv_sq, hwz2, hzB_div.1, hzB_div.2.1, hzB_div.2.2]
      have hT2 : 0 < flatThrust g accel ^ 2 := sq_pos_of_pos hTpos
      have hsin2 : 0 < sin ε ^ 2 := sq_pos_of_pos hsin
      have hscaled : (cos ε ^ 2 * (accel 0 ^ 2 + accel 1 ^ 2)) / sin ε ^ 2 ≤ (accel 2 + g) ^ 2 := by
        have h1 := hcone_sq
        rw [div_pow, div_mul_eq_mul_div] at h1
        exact h1
      rw [div_le_iff₀ hsin2] at hscaled
      have hdiv : ((accel 0 / flatThrust g accel) ^ 2 + (accel 1 / flatThrust g accel) ^ 2) *
          cos ε ^ 2 = (cos ε ^ 2 * (accel 0 ^ 2 + accel 1 ^ 2)) / flatThrust g accel ^ 2 := by
        field_simp [hT2.ne']
      have hdiv2 : ((accel 2 + g) / flatThrust g accel) ^ 2 * sin ε ^ 2 =
          ((accel 2 + g) ^ 2 * sin ε ^ 2) / flatThrust g accel ^ 2 := by
        ring
      rw [hdiv, hdiv2]
      exact div_le_div_of_nonneg_right hscaled hT2.le
    have hv_sq : v ^ 2 ≤ sin ε ^ 2 := by
      have : v ^ 2 * (cos ε ^ 2 + sin ε ^ 2) ≤ sin ε ^ 2 := by
        nlinarith [sq_nonneg u, sq_nonneg (sin ε), hsum1, hcone_zB]
      rwa [cos_sq_add_sin_sq, mul_one] at this
    have hv_abs : |v| ≤ sin ε :=
      (sq_le_sq₀ (abs_nonneg v) hsin.le).mp (by simpa [sq_abs] using hv_sq)
    have hz_pos : 0 < accel 2 + g := z_pos_of_mem_epsilonCone_ne_zero hε0 hεpi haccel hT0
    have hr_pos : 0 < ‖cross3 (flatYC ψ) zB‖ :=
      norm_pos_iff.mpr (cross3_yC_zB_ne_zero_of_z_pos hz_pos ψ)
    have h_theta_arg : (u / ‖cross3 (flatYC ψ) zB‖) ^ 2 ≤ sin ε ^ 2 := by
      have hr_sq : ‖cross3 (flatYC ψ) zB‖ ^ 2 = u ^ 2 + w ^ 2 := (cross_flatYC_zB g accel ψ).2
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hr_pos), hr_sq]
      nlinarith [sq_nonneg v, sq_nonneg (sin ε), cos_sq_add_sin_sq ε, hcone_zB]
    have hx_eq : inner ℝ zW (flatBodyX g accel ψ) = -u / ‖cross3 (flatYC ψ) zB‖ := by
      rw [flatBodyX_def, inner_smul_right]
      have hinner : inner ℝ zW (cross3 (flatYC ψ) zB) = -u := by
        rw [(cross_flatYC_zB g accel ψ).1, inner_sub_right, inner_smul_right, inner_smul_right]
        have h1 : inner ℝ zW (flatXC ψ) = 0 := by rw [inner_vec3]; simp [flatXC_def]
        have h2 : inner ℝ zW zW = 1 := by rw [real_inner_self_eq_norm_sq, norm_zW, one_pow]
        rw [h1, h2]; ring
      rw [show flatBodyZ g accel = zB from rfl, hinner]
      ring
    have h_theta_abs : |inner ℝ zW (flatBodyX g accel ψ)| ≤ sin ε := by
      rw [hx_eq, abs_div, abs_neg, ← abs_div]
      exact (sq_le_sq₀ (abs_nonneg _) hsin.le).mp (by simpa [sq_abs] using h_theta_arg)
    have hw_pos : 0 < w := by
      rw [hwz2, hzB_div.2.2]
      exact div_pos hz_pos hTpos
    have hcos_eq : cos (arcsin (inner ℝ zW (flatBodyX g accel ψ))) =
        w / ‖cross3 (flatYC ψ) zB‖ := by
      rw [hx_eq, Real.cos_arcsin]
      have h1sub : 1 - (-u / ‖cross3 (flatYC ψ) zB‖) ^ 2 = (w / ‖cross3 (flatYC ψ) zB‖) ^ 2 := by
        have hr2 : ‖cross3 (flatYC ψ) zB‖ ^ 2 = u ^ 2 + w ^ 2 := (cross_flatYC_zB g accel ψ).2
        field_simp [(sq_pos_of_pos hr_pos).ne']; linarith [hr2]
      rw [h1sub, Real.sqrt_sq (div_nonneg hw_pos.le hr_pos.le)]
    have hy_eq : inner ℝ zW (flatBodyY g accel ψ) = -(v * w) / ‖cross3 (flatYC ψ) zB‖ := by
      rw [flatBodyY_decomp ψ, inner_smul_right, inner_sub_right, inner_add_right]
      simp only [inner_smul_right, inner_vec3, zW_zero, zW_one, zW_two, flatXC_def, flatYC_def,
        vec3_apply_zero, vec3_apply_one, vec3_apply_two, v, w, zB]
      ring
    have hy_arg : inner ℝ zW (flatBodyY g accel ψ) /
        cos (arcsin (inner ℝ zW (flatBodyX g accel ψ))) = -v := by
      rw [hy_eq, hcos_eq]
      field_simp [hr_pos.ne', hw_pos.ne']
    have hφ_le : |flatPhi g accel ψ| ≤ ε := by
      rw [flatPhi_def, hy_arg, arcsin_neg, abs_neg, abs_le]
      exact ⟨by linarith [arcsin_le_arcsin (neg_le_of_abs_le hv_abs), arcsin_neg (sin ε), hsin_eps],
        by linarith [arcsin_le_arcsin (le_of_abs_le hv_abs), hsin_eps]⟩
    have hθ_le : |flatTheta g accel ψ| ≤ ε := by
      rw [flatTheta_def, abs_neg, abs_le]
      exact ⟨by linarith [arcsin_le_arcsin (neg_le_of_abs_le h_theta_abs), arcsin_neg (sin ε),
        hsin_eps], by linarith [arcsin_le_arcsin (le_of_abs_le h_theta_abs), hsin_eps]⟩
    exact ⟨hφ_le, hθ_le⟩

/-! ### 2. 6D Reduced Quadcopter Model `Ψ` and Repaired Inverse `invPsi` -/

/-- Feedback-linearizing acceleration map `Ψ(v) = T z_B(φ, θ, ψ) - g z_W` (Eq. `(49)`,
`\eqref{def_Psi}`). -/
noncomputable def psiMap (g : ℝ) (v : Fin 4 → ℝ) : Vec3 :=
  v 0 • bodyZ ![v 1, v 2, v 3] - g • zW

theorem psiMap_def (g : ℝ) (v : Fin 4 → ℝ) :
    psiMap g v = v 0 • bodyZ ![v 1, v 2, v 3] - g • zW := rfl

/-- Paper's Eq. `(50b)` (`\eqref{inverpsi2}`) inverse map `Ψ⁻¹_paper(μ, ψ)` (contains `cos θ`
in the denominator of `φ`, causing a factor-of-`cos² θ` discrepancy). -/
noncomputable def invPsiPaper (g : ℝ) (μ : Vec3) (ψ : ℝ) : Fin 4 → ℝ :=
  let T := √(μ 0 ^ 2 + μ 1 ^ 2 + (μ 2 + g) ^ 2)
  let θ := arctan ((μ 0 * cos ψ + μ 1 * sin ψ) / (μ 2 + g))
  let φ := arctan ((μ 0 * sin ψ - μ 1 * cos ψ) / ((μ 2 + g) * cos θ))
  mkQuadInput T φ θ ψ

theorem invPsiPaper_def (g : ℝ) (μ : Vec3) (ψ : ℝ) :
    invPsiPaper g μ ψ =
      let T := √(μ 0 ^ 2 + μ 1 ^ 2 + (μ 2 + g) ^ 2)
      let θ := arctan ((μ 0 * cos ψ + μ 1 * sin ψ) / (μ 2 + g))
      let φ := arctan ((μ 0 * sin ψ - μ 1 * cos ψ) / ((μ 2 + g) * cos θ))
      mkQuadInput T φ θ ψ := rfl

/-- Repaired inverse map `Ψ⁻¹(μ, ψ)` placing `cos θ` in the numerator of `φ`. -/
noncomputable def invPsi (g : ℝ) (μ : Vec3) (ψ : ℝ) : Fin 4 → ℝ :=
  let T := √(μ 0 ^ 2 + μ 1 ^ 2 + (μ 2 + g) ^ 2)
  let θ := arctan ((μ 0 * cos ψ + μ 1 * sin ψ) / (μ 2 + g))
  let φ := arctan (((μ 0 * sin ψ - μ 1 * cos ψ) * cos θ) / (μ 2 + g))
  mkQuadInput T φ θ ψ

theorem invPsi_def (g : ℝ) (μ : Vec3) (ψ : ℝ) :
    invPsi g μ ψ =
      let T := √(μ 0 ^ 2 + μ 1 ^ 2 + (μ 2 + g) ^ 2)
      let θ := arctan ((μ 0 * cos ψ + μ 1 * sin ψ) / (μ 2 + g))
      let φ := arctan (((μ 0 * sin ψ - μ 1 * cos ψ) * cos θ) / (μ 2 + g))
      mkQuadInput T φ θ ψ := rfl

/-- Right-inverse identity `Ψ(Ψ⁻¹(μ, ψ)) = μ` for the repaired map `invPsi` whenever
`0 < μ 2 + g`. -/
theorem psiMap_invPsi (g : ℝ) {μ : Vec3} (hz : 0 < μ 2 + g) (ψ : ℝ) :
    psiMap g (invPsi g μ ψ) = μ := by
  set a := μ 0 * cos ψ + μ 1 * sin ψ
  set b := μ 0 * sin ψ - μ 1 * cos ψ
  set c := μ 2 + g
  have hc : 0 < c := hz
  have hT_sq : μ 0 ^ 2 + μ 1 ^ 2 + c ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    nlinarith [cos_sq_add_sin_sq ψ]
  set T := √(μ 0 ^ 2 + μ 1 ^ 2 + c ^ 2)
  set D := √(a ^ 2 + c ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (by positivity)
  have hD2 : D ^ 2 = a ^ 2 + c ^ 2 := Real.sq_sqrt (by positivity)
  have hT2 : T ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by rw [← hT_sq]; exact Real.sq_sqrt (by positivity)
  set θ := arctan (a / c)
  have hcos_θ : cos θ = c / D := by
    rw [cos_arctan]
    have h1 : 1 + (a / c) ^ 2 = (D / c) ^ 2 := by
      field_simp [hc.ne']; linarith [hD2]
    rw [h1, Real.sqrt_sq (div_pos hD_pos hc).le, one_div_div]
  have hsin_θ : sin θ = a / D := by
    rw [sin_arctan]
    have h1 : 1 + (a / c) ^ 2 = (D / c) ^ 2 := by
      field_simp [hc.ne']; linarith [hD2]
    rw [h1, Real.sqrt_sq (div_pos hD_pos hc).le]
    field_simp [hc.ne', hD_pos.ne']
  set φ := arctan ((b * cos θ) / c)
  have harg_φ : (b * cos θ) / c = b / D := by
    rw [hcos_θ]; field_simp [hc.ne', hD_pos.ne']
  have hcos_φ : cos φ = D / T := by
    rw [show φ = arctan (b / D) from by rw [← harg_φ], cos_arctan]
    have h1 : 1 + (b / D) ^ 2 = (T / D) ^ 2 := by
      field_simp [hD_pos.ne']; linarith [hD2, hT2]
    rw [h1, Real.sqrt_sq (div_pos hT_pos hD_pos).le, one_div_div]
  have hsin_φ : sin φ = b / T := by
    rw [show φ = arctan (b / D) from by rw [← harg_φ], sin_arctan]
    have h1 : 1 + (b / D) ^ 2 = (T / D) ^ 2 := by
      field_simp [hD_pos.ne']; linarith [hD2, hT2]
    rw [h1, Real.sqrt_sq (div_pos hT_pos hD_pos).le]
    field_simp [hD_pos.ne', hT_pos.ne']
  ext i
  fin_cases i
  · change T * (sin φ * sin ψ + cos φ * sin θ * cos ψ) - g * 0 = μ 0
    rw [hsin_φ, hcos_φ, hsin_θ]
    have h0 : a * cos ψ + b * sin ψ = μ 0 := by
      dsimp [a, b]
      linear_combination μ 0 * cos_sq_add_sin_sq ψ
    have h_eq : T * (b / T * sin ψ + D / T * (a / D) * cos ψ) - g * 0 = a * cos ψ + b * sin ψ := by
      field_simp [hT_pos.ne', hD_pos.ne']; ring
    rw [h_eq, h0]
  · change T * (cos φ * sin θ * sin ψ - sin φ * cos ψ) - g * 0 = μ 1
    rw [hsin_φ, hcos_φ, hsin_θ]
    have h1 : a * sin ψ - b * cos ψ = μ 1 := by
      dsimp [a, b]
      linear_combination μ 1 * cos_sq_add_sin_sq ψ
    have h_eq : T * (D / T * (a / D) * sin ψ - b / T * cos ψ) - g * 0 = a * sin ψ - b * cos ψ := by
      field_simp [hT_pos.ne', hD_pos.ne']; ring
    rw [h_eq, h1]
  · change T * (cos φ * cos θ) - g * 1 = μ 2
    rw [hcos_φ, hcos_θ]
    field_simp [hT_pos.ne', hD_pos.ne']
    dsimp [c]; ring

/-- Under `invPsi` and `0 < μ 2 + g`, membership `μ ∈ epsilonCone g ε` implies
`|φ|, |θ| ≤ ε`. -/
theorem abs_invPsi_phi_theta_le_of_mem_epsilonCone {g ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < π / 2)
    {μ : Vec3} (hμ : μ ∈ epsilonCone g ε) (hμz : 0 < μ 2 + g) (ψ : ℝ) :
    |(invPsi g μ ψ) 1| ≤ ε ∧ |(invPsi g μ ψ) 2| ≤ ε := by
  have hsin : 0 < sin ε := sin_pos_of_pos_of_lt_pi hε0 (hεpi.trans (by linarith [pi_pos]))
  have hcos : 0 < cos ε := cos_pos_of_mem_Ioo ⟨by linarith, hεpi⟩
  have htan : 0 < tan ε := by rw [tan_eq_sin_div_cos]; exact div_pos hsin hcos
  have hcone_sq : (cos ε / sin ε) ^ 2 * (μ 0 ^ 2 + μ 1 ^ 2) ≤ (μ 2 + g) ^ 2 := by
    rw [← norm_sq_coneMatrixAMul]
    exact pow_le_pow_left₀ (norm_nonneg _) hμ 2
  set a := μ 0 * cos ψ + μ 1 * sin ψ
  set b := μ 0 * sin ψ - μ 1 * cos ψ
  set c := μ 2 + g
  have hab : a ^ 2 + b ^ 2 = μ 0 ^ 2 + μ 1 ^ 2 := by
    dsimp [a, b]; nlinarith [cos_sq_add_sin_sq ψ]
  have htan2 : (a ^ 2 + b ^ 2) ≤ c ^ 2 * tan ε ^ 2 := by
    have htan_eq : tan ε = sin ε / cos ε := tan_eq_sin_div_cos ε
    have hsin2 : 0 < sin ε ^ 2 := sq_pos_of_pos hsin
    have hcos2 : 0 < cos ε ^ 2 := sq_pos_of_pos hcos
    rw [htan_eq, div_pow, ← mul_div_assoc, le_div_iff₀ hcos2]
    have h1 := hcone_sq
    rw [div_pow, ← hab, div_mul_eq_mul_div] at h1
    rw [div_le_iff₀ hsin2] at h1
    linarith [h1]
  have ha_abs : |a / c| ≤ tan ε := by
    rw [← sq_le_sq₀ (abs_nonneg _) htan.le, sq_abs, div_pow, div_le_iff₀ (sq_pos_of_pos hμz)]
    nlinarith [sq_nonneg b]
  have hb_abs : |b / √(a ^ 2 + c ^ 2)| ≤ tan ε := by
    have hD : 0 < √(a ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [← sq_le_sq₀ (abs_nonneg _) htan.le, sq_abs, div_pow, Real.sq_sqrt (by positivity),
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (tan ε), sq_nonneg a]
  have hθ_eq : (invPsi g μ ψ) 2 = arctan (a / c) := rfl
  have hcos_θ : cos (arctan (a / c)) = c / √(a ^ 2 + c ^ 2) := by
    have hD : 0 < √(a ^ 2 + c ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [cos_arctan]
    have h1 : 1 + (a / c) ^ 2 = (√(a ^ 2 + c ^ 2) / c) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]; field_simp [hμz.ne']; ring
    rw [h1, Real.sqrt_sq (div_pos hD hμz).le, one_div_div]
  have hφ_eq : (invPsi g μ ψ) 1 = arctan (b / √(a ^ 2 + c ^ 2)) := by
    change arctan (((μ 0 * sin ψ - μ 1 * cos ψ) * cos (arctan (a / c))) / c) = _
    rw [hcos_θ]
    congr 1
    dsimp [b]
    field_simp [hμz.ne']
  have harctan_tan : arctan (tan ε) = ε := arctan_tan (by linarith) hεpi
  have harctan_le : ∀ x : ℝ, |x| ≤ tan ε → |arctan x| ≤ ε := fun x hx ↦ by
    rw [abs_le] at hx ⊢
    refine ⟨?_, ?_⟩
    · calc
        -ε = -arctan (tan ε) := by rw [harctan_tan]
        _ = arctan (-tan ε) := (arctan_neg _).symm
        _ ≤ arctan x := arctan_mono hx.1
    · calc
        arctan x ≤ arctan (tan ε) := arctan_mono hx.2
        _ = ε := harctan_tan
  exact ⟨hφ_eq ▸ harctan_le _ hb_abs, hθ_eq ▸ harctan_le _ ha_abs⟩

/-! ### 3. Eq. `(1b)` (`angVelMapInv`) and Trajectory-Level Flatness Consistency -/

/-- Inverse angular-rate conversion matrix `N⁻¹(ξ)` appearing in Eq. `(1b)` (`ξ̇ = N⁻¹(ξ) ω`),
valid whenever `cos (ξ 1) ≠ 0`. -/
noncomputable def angVelMapInv (ξ : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, sin (ξ 0) * sin (ξ 1) / cos (ξ 1), cos (ξ 0) * sin (ξ 1) / cos (ξ 1);
     0, cos (ξ 0),                           -sin (ξ 0);
     0, sin (ξ 0) / cos (ξ 1),              cos (ξ 0) / cos (ξ 1)]

theorem angVelMapInv_def (ξ : Fin 3 → ℝ) :
    angVelMapInv ξ =
      !![1, sin (ξ 0) * sin (ξ 1) / cos (ξ 1), cos (ξ 0) * sin (ξ 1) / cos (ξ 1);
         0, cos (ξ 0),                           -sin (ξ 0);
         0, sin (ξ 0) / cos (ξ 1),              cos (ξ 0) / cos (ξ 1)] := rfl

theorem angVelMapInv_mul_angVelMap (ξ : Fin 3 → ℝ) (hcos : cos (ξ 1) ≠ 0) :
    angVelMapInv ξ * angVelMap ξ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [angVelMapInv, angVelMap_def, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hcos]
  · ring
  · linear_combination sin (ξ 1) * cos_sq_add_sin_sq (ξ 0)
  · linear_combination cos_sq_add_sin_sq (ξ 0)
  · ring
  · ring
  · linear_combination sin_sq_add_cos_sq (ξ 0)

theorem angVelMap_mul_angVelMapInv (ξ : Fin 3 → ℝ) (hcos : cos (ξ 1) ≠ 0) :
    angVelMap ξ * angVelMapInv ξ = 1 := by
  have hs2 : sin (ξ 0) ^ 2 = 1 - cos (ξ 0) ^ 2 := eq_sub_of_add_eq' (cos_sq_add_sin_sq (ξ 0))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [angVelMap_def, angVelMapInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hcos] <;>
    ring_nf <;>
    simp only [hs2] <;>
    ring

/-- Exact equivalence for Eq. `(1b)`: whenever `cos (ξ 1) ≠ 0`, `ξ' = N⁻¹(ξ) ω` iff
`N(ξ) ξ' = ω`. -/
theorem mulVec_angVelMapInv_eq_iff (ξ : Fin 3 → ℝ) (hcos : cos (ξ 1) ≠ 0) (ξ' ω : Fin 3 → ℝ) :
    ξ' = Matrix.mulVec (angVelMapInv ξ) ω ↔ Matrix.mulVec (angVelMap ξ) ξ' = ω := by
  constructor
  · intro h
    rw [h, Matrix.mulVec_mulVec, angVelMap_mul_angVelMapInv ξ hcos, Matrix.one_mulVec]
  · intro h
    rw [← h, Matrix.mulVec_mulVec, angVelMapInv_mul_angVelMap ξ hcos, Matrix.one_mulVec]

theorem angVelMap_third_eq_flatRRepaired (ξ ξ' : Fin 3 → ℝ) :
    Matrix.mulVec (angVelMap ξ) ξ' 2 = flatRRepaired (ξ 0) (ξ 1) (ξ' 1) (ξ' 2) := by
  simp [angVelMap_def, flatRRepaired_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private lemma hasDerivAt_vec3_coord {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (i : Fin 3) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_vec3_of_coords {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (h : ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t := by
  have hpi : HasDerivAt (fun s ↦ (f s).ofLp) f'.ofLp t := by
    rw [hasDerivAt_pi]
    exact h
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi

private lemma hasDerivAt_vec3_norm {f : ℝ → Vec3} {f' : Vec3} {t : ℝ}
    (hf : HasDerivAt f f' t) (hne : f t ≠ 0) :
    HasDerivAt (fun s ↦ ‖f s‖) (inner ℝ (f t) f' / ‖f t‖) t := by
  have h0 := hasDerivAt_vec3_coord hf 0
  have h1 := hasDerivAt_vec3_coord hf 1
  have h2 := hasDerivAt_vec3_coord hf 2
  have hsq : HasDerivAt (fun s ↦ f s 0 ^ 2 + f s 1 ^ 2 + f s 2 ^ 2)
      (2 * inner ℝ (f t) f') t := by
    have hd := ((h0.pow 2).add (h1.pow 2)).add (h2.pow 2)
    refine hd.congr_deriv ?_
    rw [inner_vec3]
    ring
  have hnorm_pos : 0 < ‖f t‖ := norm_pos_iff.mpr hne
  have hsum_ne : f t 0 ^ 2 + f t 1 ^ 2 + f t 2 ^ 2 ≠ 0 := by
    rw [← norm_sq_vec3]
    exact (sq_pos_of_pos hnorm_pos).ne'
  have hfun : (fun s ↦ ‖f s‖) = fun s ↦ √(f s 0 ^ 2 + f s 1 ^ 2 + f s 2 ^ 2) := by
    ext s
    rw [PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_three]
  rw [hfun]
  refine (hsq.sqrt hsum_ne).congr_deriv ?_
  have hsqrt : √(f t 0 ^ 2 + f t 1 ^ 2 + f t 2 ^ 2) = ‖f t‖ := by
    rw [PiLp.norm_eq_of_L2]
    simp [Fin.sum_univ_three]
  rw [hsqrt]
  field_simp [hnorm_pos.ne']

/-- Time-derivative of `flatThrust g (r'' s)` when `flatThrust g (r'' t) ≠ 0`. -/
theorem hasDerivAt_flatThrust (g : ℝ) {r'' r''' : ℝ → Vec3} {t : ℝ}
    (hr'' : HasDerivAt r'' (r''' t) t) (hT : flatThrust g (r'' t) ≠ 0) :
    HasDerivAt (fun s ↦ flatThrust g (r'' s)) (inner ℝ (flatBodyZ g (r'' t)) (r''' t)) t := by
  have hV : HasDerivAt (fun s ↦ flatThrustVec g (r'' s)) (r''' t) t := by
    refine (hr''.add (hasDerivAt_const t (g • zW))).congr_deriv ?_
    simp
  have hV_ne : flatThrustVec g (r'' t) ≠ 0 := fun h0 ↦
    hT (by simp [flatThrust_apply, h0])
  have hnorm := hasDerivAt_vec3_norm hV hV_ne
  refine hnorm.congr_deriv ?_
  rw [flatBodyZ_def, real_inner_smul_left, flatThrust_apply, div_eq_inv_mul]

/-- Time-derivative of `flatBodyZ g (r'' s)` equals `flatHOmega g (r'' t) (r''' t)` whenever
`flatThrust g (r'' t) ≠ 0`. -/
theorem hasDerivAt_flatBodyZ (g : ℝ) {r'' r''' : ℝ → Vec3} {t : ℝ}
    (hr'' : HasDerivAt r'' (r''' t) t) (hT : flatThrust g (r'' t) ≠ 0) :
    HasDerivAt (fun s ↦ flatBodyZ g (r'' s)) (flatHOmega g (r'' t) (r''' t)) t := by
  have hV : HasDerivAt (fun s ↦ flatThrustVec g (r'' s)) (r''' t) t := by
    refine (hr''.add (hasDerivAt_const t (g • zW))).congr_deriv ?_
    simp
  have hT_d := hasDerivAt_flatThrust g hr'' hT
  refine hasDerivAt_vec3_of_coords fun i ↦ ?_
  have hi_eq : (fun s ↦ flatBodyZ g (r'' s) i) =
      fun s ↦ (flatThrust g (r'' s))⁻¹ * flatThrustVec g (r'' s) i := rfl
  rw [hi_eq]
  have hd := (hT_d.inv hT).mul (hasDerivAt_vec3_coord hV i)
  refine hd.congr_deriv ?_
  have hVi : flatThrustVec g (r'' t) i = flatThrust g (r'' t) * flatBodyZ g (r'' t) i := by
    rw [flatBodyZ_def, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  rw [hVi, flatHOmega_def, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul]
  dsimp only [Pi.inv_apply]
  field_simp [hT]
  ring

private lemma differentiableAt_flatBodyXY (g : ℝ) {r'' r''' : ℝ → Vec3} {ψ ψ' : ℝ → ℝ} {t : ℝ}
    (hr'' : HasDerivAt r'' (r''' t) t) (hψ : HasDerivAt ψ (ψ' t) t) (hz : 0 < r'' t 2 + g) :
    (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ flatBodyX g (r'' s) (ψ s) i) t) ∧
      (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ flatBodyY g (r'' s) (ψ s) i) t) := by
  have hTne : flatThrust g (r'' t) ≠ 0 := (flatThrust_pos_of_z_pos hz).ne'
  have hzB_d := hasDerivAt_flatBodyZ g hr'' hTne
  have hzB_c : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ flatBodyZ g (r'' s) i) t := fun i ↦
    (hasDerivAt_vec3_coord hzB_d i).differentiableAt
  have hyC_c : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ flatYC (ψ s) i) t := fun i ↦ by
    fin_cases i
    · exact hψ.sin.neg.differentiableAt
    · exact hψ.cos.differentiableAt
    · exact differentiableAt_const 0
  have hcr_c : ∀ i : Fin 3,
      DifferentiableAt ℝ (fun s ↦ cross3 (flatYC (ψ s)) (flatBodyZ g (r'' s)) i) t := fun i ↦ by
    fin_cases i
    · exact ((hyC_c 1).mul (hzB_c 2)).sub ((hyC_c 2).mul (hzB_c 1))
    · exact ((hyC_c 2).mul (hzB_c 0)).sub ((hyC_c 0).mul (hzB_c 2))
    · exact ((hyC_c 0).mul (hzB_c 1)).sub ((hyC_c 1).mul (hzB_c 0))
  have hcr_vec : HasDerivAt (fun s ↦ cross3 (flatYC (ψ s)) (flatBodyZ g (r'' s)))
      (vec3 (deriv (fun s ↦ cross3 (flatYC (ψ s)) (flatBodyZ g (r'' s)) 0) t)
        (deriv (fun s ↦ cross3 (flatYC (ψ s)) (flatBodyZ g (r'' s)) 1) t)
        (deriv (fun s ↦ cross3 (flatYC (ψ s)) (flatBodyZ g (r'' s)) 2) t)) t :=
    hasDerivAt_vec3_of_coords fun i ↦ by
      fin_cases i <;> exact (hcr_c _).hasDerivAt
  have hcr_ne : cross3 (flatYC (ψ t)) (flatBodyZ g (r'' t)) ≠ 0 :=
    cross3_yC_zB_ne_zero_of_z_pos hz (ψ t)
  have hcr_norm_d :
      DifferentiableAt ℝ (fun s ↦ ‖cross3 (flatYC (ψ s)) (flatBodyZ g (r'' s))‖) t :=
    (hasDerivAt_vec3_norm hcr_vec hcr_ne).differentiableAt
  have hxB_c : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ flatBodyX g (r'' s) (ψ s) i) t := fun i ↦
    (hcr_norm_d.inv (norm_ne_zero_iff.mpr hcr_ne)).mul (hcr_c i)
  have hyB_c : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ flatBodyY g (r'' s) (ψ s) i) t := fun i ↦ by
    fin_cases i
    · exact ((hzB_c 1).mul (hxB_c 2)).sub ((hzB_c 2).mul (hxB_c 1))
    · exact ((hzB_c 2).mul (hxB_c 0)).sub ((hzB_c 0).mul (hxB_c 2))
    · exact ((hzB_c 0).mul (hxB_c 1)).sub ((hzB_c 1).mul (hxB_c 0))
  exact ⟨hxB_c, hyB_c⟩

private lemma flatPhi_theta_diff_and_cos_pos (g : ℝ) {r'' r''' : ℝ → Vec3} {ψ ψ' : ℝ → ℝ} {t : ℝ}
    (hr'' : HasDerivAt r'' (r''' t) t) (hψ : HasDerivAt ψ (ψ' t) t) (hz : 0 < r'' t 2 + g) :
    0 < cos (flatTheta g (r'' t) (ψ t)) ∧
      DifferentiableAt ℝ (fun s ↦ flatPhi g (r'' s) (ψ s)) t ∧
      DifferentiableAt ℝ (fun s ↦ flatTheta g (r'' s) (ψ s)) t := by
  obtain ⟨hxB_c, hyB_c⟩ := differentiableAt_flatBodyXY g hr'' hψ hz
  have hTpos : 0 < flatThrust g (r'' t) := flatThrust_pos_of_z_pos hz
  have hTne : flatThrust g (r'' t) ≠ 0 := hTpos.ne'
  set zB := flatBodyZ g (r'' t)
  set u := inner ℝ (flatXC (ψ t)) zB
  set v := inner ℝ (flatYC (ψ t)) zB
  set w := inner ℝ zW zB
  have hw_pos : 0 < w := by
    rw [show w = inner ℝ zW (flatBodyZ g (r'' t)) by rfl, inner_vec3, flatBodyZ_def]
    simp only [zW_zero, zW_one, zW_two, zero_mul, zero_add, one_mul, PiLp.smul_apply,
      smul_eq_mul, flatThrustVec_two]
    exact mul_pos (inv_pos.mpr hTpos) hz
  obtain ⟨-, huw_sum⟩ := decomp_flatBodyZ g (r'' t) (ψ t)
  have hsum1 : u ^ 2 + v ^ 2 + w ^ 2 = 1 := huw_sum hTne
  obtain ⟨hc_eq, hr_sq⟩ := cross_flatYC_zB g (r'' t) (ψ t)
  set r := ‖cross3 (flatYC (ψ t)) zB‖
  have hr_pos : 0 < r := norm_pos_iff.mpr (cross3_yC_zB_ne_zero_of_z_pos hz (ψ t))
  have hx_eq : inner ℝ zW (flatBodyX g (r'' t) (ψ t)) = -u / r := by
    rw [flatBodyX_def, inner_smul_right]
    have hinner : inner ℝ zW (cross3 (flatYC (ψ t)) zB) = -u := by
      rw [hc_eq, inner_sub_right, inner_smul_right, inner_smul_right]
      have h1 : inner ℝ zW (flatXC (ψ t)) = 0 := by rw [inner_vec3]; simp [flatXC_def]
      have h2 : inner ℝ zW zW = 1 := by rw [real_inner_self_eq_norm_sq, norm_zW, one_pow]
      rw [h1, h2]; ring
    rw [show flatBodyZ g (r'' t) = zB from rfl, hinner]
    change r⁻¹ * (-u) = -u / r
    ring
  have hx_abs_lt : |inner ℝ zW (flatBodyX g (r'' t) (ψ t))| < 1 := by
    rw [hx_eq, ← sq_lt_one_iff_abs_lt_one, div_pow, neg_sq,
      div_lt_one (sq_pos_of_pos hr_pos), hr_sq]
    linarith [sq_pos_of_pos hw_pos]
  have hx_bounds := abs_lt.mp hx_abs_lt
  have hx_diff : DifferentiableAt ℝ (fun s ↦ inner ℝ zW (flatBodyX g (r'' s) (ψ s))) t := by
    have hfun : (fun s ↦ inner ℝ zW (flatBodyX g (r'' s) (ψ s))) =
        fun s ↦ flatBodyX g (r'' s) (ψ s) 2 := funext fun s ↦ by rw [inner_vec3]; simp
    exact hfun ▸ hxB_c 2
  have harc_x := (Real.hasDerivAt_arcsin hx_bounds.1.ne' hx_bounds.2.ne).comp t hx_diff.hasDerivAt
  have hθ_diff : DifferentiableAt ℝ (fun s ↦ flatTheta g (r'' s) (ψ s)) t :=
    harc_x.neg.differentiableAt
  have hcos_θ : cos (flatTheta g (r'' t) (ψ t)) = w / r := by
    rw [flatTheta_def, cos_neg, Real.cos_arcsin, hx_eq]
    have h1sub : 1 - (-u / r) ^ 2 = (w / r) ^ 2 := by
      field_simp [(sq_pos_of_pos hr_pos).ne']; linarith [hr_sq]
    rw [h1sub, Real.sqrt_sq (div_nonneg hw_pos.le hr_pos.le)]
  have hcos_pos : 0 < cos (flatTheta g (r'' t) (ψ t)) := hcos_θ ▸ div_pos hw_pos hr_pos
  have hcos_x_ne : cos (arcsin (inner ℝ zW (flatBodyX g (r'' t) (ψ t)))) ≠ 0 := by
    simpa only [flatTheta_def, cos_neg] using hcos_pos.ne'
  have hy_diff : DifferentiableAt ℝ (fun s ↦ inner ℝ zW (flatBodyY g (r'' s) (ψ s))) t := by
    have hfun : (fun s ↦ inner ℝ zW (flatBodyY g (r'' s) (ψ s))) =
        fun s ↦ flatBodyY g (r'' s) (ψ s) 2 := funext fun s ↦ by rw [inner_vec3]; simp
    exact hfun ▸ hyB_c 2
  have hcos_x_diff : DifferentiableAt ℝ
      (fun s ↦ cos (arcsin (inner ℝ zW (flatBodyX g (r'' s) (ψ s))))) t :=
    harc_x.cos.differentiableAt
  have hq_diff := hy_diff.div hcos_x_diff hcos_x_ne
  have hy_eq : inner ℝ zW (flatBodyY g (r'' t) (ψ t)) = -(v * w) / r := by
    rw [flatBodyY_decomp (ψ t), inner_smul_right, inner_sub_right, inner_add_right]
    simp only [inner_smul_right, inner_vec3, zW_zero, zW_one, zW_two, flatXC_def, flatYC_def,
      vec3_apply_zero, vec3_apply_one, vec3_apply_two, v, w, zB, r]
    ring
  have hy_arg : inner ℝ zW (flatBodyY g (r'' t) (ψ t)) /
      cos (arcsin (inner ℝ zW (flatBodyX g (r'' t) (ψ t)))) = -v := by
    have hcos_x : cos (arcsin (inner ℝ zW (flatBodyX g (r'' t) (ψ t)))) = w / r := by
      simpa only [flatTheta_def, cos_neg] using hcos_θ
    rw [hy_eq, hcos_x]
    field_simp [hr_pos.ne', hw_pos.ne']
  have hv_abs_lt : |inner ℝ zW (flatBodyY g (r'' t) (ψ t)) /
      cos (arcsin (inner ℝ zW (flatBodyX g (r'' t) (ψ t))))| < 1 := by
    rw [hy_arg, ← sq_lt_one_iff_abs_lt_one, neg_sq]
    linarith [sq_nonneg u, sq_pos_of_pos hw_pos]
  have hv_bounds := abs_lt.mp hv_abs_lt
  have harc_y := (Real.hasDerivAt_arcsin hv_bounds.1.ne' hv_bounds.2.ne).comp t hq_diff.hasDerivAt
  exact ⟨hcos_pos, harc_y.differentiableAt, hθ_diff⟩

/-- Trajectory-level differential flatness consistency: along any differentiable `(r'', ψ)` with
`0 < r'' t 2 + g`, the flatness-recovered Euler trajectory
`ξ s = ![flatPhi g (r'' s) (ψ s), flatTheta g (r'' s) (ψ s), ψ s]` is differentiable at `t`,
satisfies `cos (ξ t 1) ≠ 0`, matches Newton-Euler kinematics
`ω = N(ξ t) ξ'(t) = ![flatP, flatQ, flatRRepaired]`, and satisfies Eq. `(1b)`
`ξ'(t) = N⁻¹(ξ t) ω`. -/
theorem flatMap_angVel_consistency (g : ℝ) {r'' r''' : ℝ → Vec3} {ψ ψ' : ℝ → ℝ} {t : ℝ}
    (hr'' : HasDerivAt r'' (r''' t) t) (hψ : HasDerivAt ψ (ψ' t) t) (hz : 0 < r'' t 2 + g) :
    let ξ : ℝ → Fin 3 → ℝ := fun s ↦ ![flatPhi g (r'' s) (ψ s), flatTheta g (r'' s) (ψ s), ψ s]
    let φ' : ℝ := deriv (fun s ↦ flatPhi g (r'' s) (ψ s)) t
    let θ' : ℝ := deriv (fun s ↦ flatTheta g (r'' s) (ψ s)) t
    let ξ' : Fin 3 → ℝ := ![φ', θ', ψ' t]
    let ω : Fin 3 → ℝ :=
      ![flatP g (r'' t) (r''' t) (ψ t), flatQ g (r'' t) (r''' t) (ψ t),
        flatRRepaired (ξ t 0) (ξ t 1) θ' (ψ' t)]
    cos (ξ t 1) ≠ 0 ∧
      HasDerivAt (fun s ↦ ξ s 0) φ' t ∧
      HasDerivAt (fun s ↦ ξ s 1) θ' t ∧
      HasDerivAt (fun s ↦ ξ s 2) (ψ' t) t ∧
      Matrix.mulVec (angVelMap (ξ t)) ξ' = ω ∧
      ξ' = Matrix.mulVec (angVelMapInv (ξ t)) ω := by
  intro ξ φ' θ' ξ' ω
  obtain ⟨hcos_pos, hφ_diff, hθ_diff⟩ := flatPhi_theta_diff_and_cos_pos g hr'' hψ hz
  have hcos_ne : cos (ξ t 1) ≠ 0 := by
    change cos (flatTheta g (r'' t) (ψ t)) ≠ 0
    exact hcos_pos.ne'
  have hφ_d : HasDerivAt (fun s ↦ flatPhi g (r'' s) (ψ s)) φ' t := hφ_diff.hasDerivAt
  have hθ_d : HasDerivAt (fun s ↦ flatTheta g (r'' s) (ψ s)) θ' t := hθ_diff.hasDerivAt
  have hξ_d : HasDerivAt (fun s ↦ bodyZ (ξ s))
      (Matrix.mulVec (angVelMap (ξ t)) ξ' 1 • bodyX (ξ t) -
        Matrix.mulVec (angVelMap (ξ t)) ξ' 0 • bodyY (ξ t)) t := by
    have h0 : HasDerivAt (fun s ↦ ξ s 0) (ξ' 0) t := hφ_d
    have h1 : HasDerivAt (fun s ↦ ξ s 1) (ξ' 1) t := hθ_d
    have h2 : HasDerivAt (fun s ↦ ξ s 2) (ξ' 2) t := hψ
    exact hasDerivAt_bodyZ (ξ' := fun _ ↦ ξ') h0 h1 h2
  have hzB_d : HasDerivAt (fun s ↦ flatBodyZ g (r'' s)) (flatHOmega g (r'' t) (r''' t)) t :=
    hasDerivAt_flatBodyZ g hr'' (flatThrust_pos_of_z_pos hz).ne'
  have hz_ev : ∀ᶠ s in nhds t, 0 < r'' s 2 + g :=
    ((hasDerivAt_vec3_coord hr'' 2).continuousAt.add continuousAt_const).eventually
      (Ioi_mem_nhds hz)
  have hbodyZ_ev : (fun s ↦ bodyZ (ξ s)) =ᶠ[nhds t] fun s ↦ flatBodyZ g (r'' s) :=
    hz_ev.mono fun s hs ↦ (rotMatrix_flatMap_eq hs (ψ s)).2.2
  have hderiv_eq :
      Matrix.mulVec (angVelMap (ξ t)) ξ' 1 • bodyX (ξ t) -
        Matrix.mulVec (angVelMap (ξ t)) ξ' 0 • bodyY (ξ t) = flatHOmega g (r'' t) (r''' t) :=
    hξ_d.unique (hzB_d.congr_of_eventuallyEq hbodyZ_ev)
  have hξ2 : ξ t 2 = ψ t := rfl
  have hξ_id : ξ t = ![flatPhi g (r'' t) (ξ t 2), flatTheta g (r'' t) (ξ t 2), ξ t 2] := by
    have h0 : ξ t 0 = flatPhi g (r'' t) (ξ t 2) := by
      change flatPhi g (r'' t) (ψ t) = flatPhi g (r'' t) (ξ t 2)
      rw [hξ2]
    have h1 : ξ t 1 = flatTheta g (r'' t) (ξ t 2) := by
      change flatTheta g (r'' t) (ψ t) = flatTheta g (r'' t) (ξ t 2)
      rw [hξ2]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · rfl
  obtain ⟨hp_eq, hq_eq⟩ :=
    angVelMap_first_two_eq_flatPQ g (ξ t) ξ' (r'' t) (r''' t) hz hξ_id hderiv_eq
  have hξ'1 : ξ' 1 = θ' := rfl
  have hξ'2 : ξ' 2 = ψ' t := rfl
  have hr_eq : Matrix.mulVec (angVelMap (ξ t)) ξ' 2 = flatRRepaired (ξ t 0) (ξ t 1) θ' (ψ' t) := by
    rw [angVelMap_third_eq_flatRRepaired (ξ t) ξ', hξ'1, hξ'2]
  have hmul_eq : Matrix.mulVec (angVelMap (ξ t)) ξ' = ω := by
    ext i
    fin_cases i
    · change Matrix.mulVec (angVelMap (ξ t)) ξ' 0 = flatP g (r'' t) (r''' t) (ψ t)
      rw [← hp_eq, hξ2]
    · change Matrix.mulVec (angVelMap (ξ t)) ξ' 1 = flatQ g (r'' t) (r''' t) (ψ t)
      rw [← hq_eq, hξ2]
    · exact hr_eq
  have hinv_eq : ξ' = Matrix.mulVec (angVelMapInv (ξ t)) ω :=
    (mulVec_angVelMapInv_eq_iff (ξ t) hcos_ne ξ' ω).mpr hmul_eq
  exact ⟨hcos_ne, hφ_d, hθ_d, hψ, hmul_eq, hinv_eq⟩

end Papers.arxiv_2111_00951
