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

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2103_11122.UELinearization

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Topology.Instances.Matrix

/-!
# Full-Quadrant Angle Recovery and Algorithm 1(b) UE WLS Asymptotics

Formalization of full-quadrant spherical angle recovery (`vecAzimuth`, `elChart`), state-evaluated
error Jacobian `B(x)`, and fixed-weight / Algorithm 1(b) UE WLS Fréchet differentiability and
small-noise asymptotics from `paper.tex` (`arXiv:2103.11122v1`).

## Main declarations

* `vecAzimuth`, `cos_vecAzimuth`, `sin_vecAzimuth`, `sin_elChart`, `cos_elChart`,
  `unitDir_vecAzimuth_elChart`: chart-free full-quadrant spherical reconstruction.
* `ueErrorJacobianAtState`, `ueErrorJacobianAtState_eq`, `continuousAt_ueErrorJacobianAtState`:
  state-reconstructed UE error Jacobian `B(x)` and its continuity away from the vertical axis.
* `ueAlg1bUpdate`, `ueAlg1bEstimate`, `ueAlg1bEstimate_exact`: Algorithm 1(b) covariance-reweighted
  WLS iteration (`paper.tex:726-733`) and exact noiseless recovery.
* `hasFDerivAt_ueWlsStep`, `hasFDerivAt_ueAlg1bEstimate`, `tendsto_ueAlg1bEstimate_smallNoise`:
  fixed-weight and Algorithm 1(b) Fréchet derivatives at `m₀` and small-noise consistency
  (Remark 1, `paper.tex:755-764`).
-/

public section

open scoped RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2103_11122

/-! ### 1. Full-Quadrant Angle Recovery and State-Evaluated Error Jacobian `B(x)` -/

/-- Full-quadrant horizontal azimuth recovery `atan2(p_1, p_0)` via `Complex.arg`. -/
noncomputable def vecAzimuth (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Complex.arg ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I)

lemma vecAzimuth_def (p : EuclideanSpace ℝ (Fin 3)) :
    vecAzimuth p = Complex.arg ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) := by rfl

private lemma complex_xy_norm {p : EuclideanSpace ℝ (Fin 3)} :
    ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.I‖ = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [Complex.norm_def, show Complex.normSq ((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) =
    p 0 ^ 2 + p 1 ^ 2 by simp [Complex.normSq_apply, sq]]

lemma cos_vecAzimuth {p : EuclideanSpace ℝ (Fin 3)} (hxy : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    Real.cos (vecAzimuth p) = p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  have hz : (p 0 : ℂ) + (p 1 : ℂ) * Complex.I ≠ 0 := fun h0 => hxy <| by
    have hn : ‖(p 0 : ℂ) + (p 1 : ℂ) * Complex.I‖ = 0 := by rw [h0, norm_zero]
    rw [complex_xy_norm] at hn; exact (Real.sqrt_eq_zero (by positivity)).mp hn
  rw [vecAzimuth_def, Complex.cos_arg hz, complex_xy_norm]; simp

lemma sin_vecAzimuth {p : EuclideanSpace ℝ (Fin 3)} (_hxy : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    Real.sin (vecAzimuth p) = p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2) := by
  rw [vecAzimuth_def, Complex.sin_arg, complex_xy_norm]; simp

lemma sin_elChart {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    Real.sin (elChart p) = p 2 / ‖p‖ := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hsq : p 2 ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [norm_sq_eq_sum_fin3]; linarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hbd : -1 ≤ p 2 / ‖p‖ ∧ p 2 / ‖p‖ ≤ 1 := by
    rw [← abs_le, abs_div, abs_of_pos hpos]
    exact (div_le_one hpos).mpr ((sq_le_sq.mp hsq).trans_eq (abs_of_pos hpos))
  rw [elChart_def]; exact Real.sin_arcsin hbd.1 hbd.2

lemma cos_elChart {p : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) :
    Real.cos (elChart p) = Real.sqrt (p 0 ^ 2 + p 1 ^ 2) / ‖p‖ := by
  have hpos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hsub : 1 - (p 2 / ‖p‖) ^ 2 = (p 0 ^ 2 + p 1 ^ 2) / ‖p‖ ^ 2 := by
    have hns := norm_sq_eq_sum_fin3 p; field_simp [hpos.ne']; linarith
  rw [elChart_def, Real.cos_arcsin, hsub, Real.sqrt_div (by positivity), Real.sqrt_sq hpos.le]

/-- Full-quadrant spherical reconstruction: for any vector `p` off the vertical `z`-axis,
`p = ‖p‖ • unitDir (vecAzimuth p) (elChart p)` and `cos (elChart p) ≠ 0`. -/
theorem unitDir_vecAzimuth_elChart {p : EuclideanSpace ℝ (Fin 3)}
    (hxy : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    p = ‖p‖ • unitDir (vecAzimuth p) (elChart p) ∧ Real.cos (elChart p) ≠ 0 := by
  have hp : p ≠ 0 := fun h0 => hxy (by simp [h0])
  have hr : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hrxy : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hxy.symm)).ne'
  refine ⟨?_, by rw [cos_elChart hp]; exact div_ne_zero hrxy hr⟩
  ext i; fin_cases i
  · simp [unitDir_def, cos_elChart hp, cos_vecAzimuth hxy]; field_simp [hr, hrxy]
  · simp [unitDir_def, cos_elChart hp, sin_vecAzimuth hxy]; field_simp [hr, hrxy]
  · simp [unitDir_def, sin_elChart hp]; field_simp [hr]

private lemma orthVecs_vecAzimuth_elChart_eq_sqrt {p : EuclideanSpace ℝ (Fin 3)}
    (hxy : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    have hp : p ≠ 0 := fun h0 => hxy (by simp [h0])
    let rxy := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
    azOrthVec (vecAzimuth p) = vec3 (-(p 1 / rxy)) (p 0 / rxy) 0 ∧
      elOrthVec (vecAzimuth p) (elChart p) =
        vec3 (-(p 2 / ‖p‖) * (p 0 / rxy)) (-(p 2 / ‖p‖) * (p 1 / rxy)) (rxy / ‖p‖) := by
  have hp : p ≠ 0 := fun h0 => hxy (by simp [h0])
  exact ⟨by rw [azOrthVec_def, sin_vecAzimuth hxy, cos_vecAzimuth hxy],
    by rw [elOrthVec_def, sin_elChart hp, cos_elChart hp, cos_vecAzimuth hxy, sin_vecAzimuth hxy]⟩

private lemma unitDir_xy_sq {p : EuclideanSpace ℝ (Fin 3)} {r φ θ : ℝ}
    (hr : 0 < r) (hcos : 0 < Real.cos θ) (hp : p = r • unitDir φ θ) :
    p 0 = r * Real.cos θ * Real.cos φ ∧ p 1 = r * Real.cos θ * Real.sin φ ∧
      p 2 = r * Real.sin θ ∧ ‖p‖ = r ∧ Real.sqrt (p 0 ^ 2 + p 1 ^ 2) = r * Real.cos θ ∧
      p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
  have hp0 : p 0 = r * Real.cos θ * Real.cos φ := by simp [hp, unitDir_def]; ring
  have hp1 : p 1 = r * Real.cos θ * Real.sin φ := by simp [hp, unitDir_def]; ring
  have hp2 : p 2 = r * Real.sin θ := by simp [hp, unitDir_def]
  have hnorm : ‖p‖ = r := by rw [hp, norm_smul, norm_unitDir, mul_one, Real.norm_of_nonneg hr.le]
  have hsum : p 0 ^ 2 + p 1 ^ 2 = (r * Real.cos θ) ^ 2 := by
    rw [hp0, hp1]
    calc
      (r * Real.cos θ * Real.cos φ) ^ 2 + (r * Real.cos θ * Real.sin φ) ^ 2
        = (r * Real.cos θ) ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = (r * Real.cos θ) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hrcos : 0 < r * Real.cos θ := mul_pos hr hcos
  exact ⟨hp0, hp1, hp2, hnorm, by rw [hsum, Real.sqrt_sq hrcos.le],
    by rw [hsum]; exact pow_ne_zero 2 hrcos.ne'⟩

lemma azOrthVec_vecAzimuth_of_unitDir {p : EuclideanSpace ℝ (Fin 3)} {r φ θ : ℝ}
    (hr : 0 < r) (hcos : 0 < Real.cos θ) (hp : p = r • unitDir φ θ) :
    azOrthVec (vecAzimuth p) = azOrthVec φ := by
  obtain ⟨hp0, hp1, _, _, hsqrt, hxy⟩ := unitDir_xy_sq hr hcos hp
  rw [(orthVecs_vecAzimuth_elChart_eq_sqrt hxy).1, hsqrt, hp0, hp1, azOrthVec_def]
  congr 1 <;> field_simp [(mul_pos hr hcos).ne']

lemma elOrthVec_vecAzimuth_elChart_of_unitDir {p : EuclideanSpace ℝ (Fin 3)} {r φ θ : ℝ}
    (hr : 0 < r) (hcos : 0 < Real.cos θ) (hp : p = r • unitDir φ θ) :
    elOrthVec (vecAzimuth p) (elChart p) = elOrthVec φ θ := by
  obtain ⟨hp0, hp1, hp2, hnorm, hsqrt, hxy⟩ := unitDir_xy_sq hr hcos hp
  rw [(orthVecs_vecAzimuth_elChart_eq_sqrt hxy).2, hsqrt, hnorm, hp0, hp1, hp2, elOrthVec_def]
  congr 1 <;> field_simp [hr.ne', (mul_pos hr hcos).ne']

lemma cos_elChart_of_unitDir {p : EuclideanSpace ℝ (Fin 3)} {r φ θ : ℝ}
    (hr : 0 < r) (hcos : 0 < Real.cos θ) (hp : p = r • unitDir φ θ) :
    Real.cos (elChart p) = Real.cos θ := by
  obtain ⟨_, _, _, hnorm, hsqrt, hxy⟩ := unitDir_xy_sq hr hcos hp
  rw [cos_elChart (fun h0 => hxy (by simp [h0])), hnorm, hsqrt]; field_simp [hr.ne']

/-- Error Jacobian `B(x)` reconstructed from a 6-D state estimate `x = [uᵀ, uDotᵀ]ᵀ`
using chart-free angle recovery `(vecAzimuth, elChart)`. -/
noncomputable def ueErrorJacobianAtState {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (x : Fin 6 → ℝ) :
    Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ :=
  ueErrorJacobian hN b (statePos x) (stateVel x)
    (fun j => vecAzimuth (statePos x - b j)) (fun j => elChart (statePos x - b j))

lemma ueErrorJacobianAtState_def {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (x : Fin 6 → ℝ) :
    ueErrorJacobianAtState hN b x = ueErrorJacobian hN b (statePos x) (stateVel x)
      (fun j => vecAzimuth (statePos x - b j)) (fun j => elChart (statePos x - b j)) := by rfl

/-- At the true 6-D state `x₀ = stateVec6 u uDot`, `ueErrorJacobianAtState` matches
`ueErrorJacobian` identically whenever `u ≠ b j` and `cos (θ j) > 0` for all `j`. -/
theorem ueErrorJacobianAtState_eq {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (hne : ∀ j : Fin N, u ≠ b j) (hcos : ∀ j : Fin N, 0 < Real.cos (θ j))
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j)) :
    ueErrorJacobianAtState hN b (stateVec6 u uDot) = ueErrorJacobian hN b u uDot φ θ := by
  rw [ueErrorJacobianAtState_def, statePos_stateVec6, stateVel_stateVec6]
  have hcos₀ := cos_elChart_of_unitDir (ueRange_pos (hne ⟨0, hN⟩)) (hcos ⟨0, hN⟩) (hdir ⟨0, hN⟩)
  have haz₀ := azOrthVec_vecAzimuth_of_unitDir
    (ueRange_pos (hne ⟨0, hN⟩)) (hcos ⟨0, hN⟩) (hdir ⟨0, hN⟩)
  have hel₀ := elOrthVec_vecAzimuth_elChart_of_unitDir
    (ueRange_pos (hne ⟨0, hN⟩)) (hcos ⟨0, hN⟩) (hdir ⟨0, hN⟩)
  ext r c
  rcases r with ⟨i, k⟩ | ⟨j, k⟩ <;> rcases c with ⟨i', k'⟩ | ⟨j', k'⟩
  · simp [ueErrorJacobian_def, ueErrorJacobianB1_def]
  · simp [ueErrorJacobian_def, ueErrorJacobianB2_def, hcos₀, haz₀, hel₀]
  · simp [ueErrorJacobian_def]
  · have hcosj := cos_elChart_of_unitDir (ueRange_pos (hne j)) (hcos j) (hdir j)
    simp [ueErrorJacobian_def, ueErrorJacobianB3_def, Matrix.diagonal_apply, hcosj]

private lemma continuous_vec3 {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x => vec3 (f x) (g x) (h x)) := by
  simp_rw [vec3_def]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (hf.matrixVecCons (hg.matrixVecCons (hh.matrixVecCons continuous_const)))

private lemma continuous_statePos :
    Continuous (statePos : (Fin 6 → ℝ) → EuclideanSpace ℝ (Fin 3)) := by
  change Continuous fun x : Fin 6 → ℝ => statePos x
  simp_rw [statePos_def]
  exact continuous_vec3 (continuous_apply 0) (continuous_apply 1) (continuous_apply 2)

private lemma continuous_stateVel :
    Continuous (stateVel : (Fin 6 → ℝ) → EuclideanSpace ℝ (Fin 3)) := by
  change Continuous fun x : Fin 6 → ℝ => stateVel x
  simp_rw [stateVel_def]
  exact continuous_vec3 (continuous_apply 3) (continuous_apply 4) (continuous_apply 5)

private lemma continuous_euclid_coord {X : Type*} [TopologicalSpace X]
    {v : X → EuclideanSpace ℝ (Fin 3)} (hv : Continuous v) (i : Fin 3) :
    Continuous (fun x => v x i) :=
  (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin 3 => ℝ)).comp hv)

private lemma continuousAt_ueRangeAt {b : EuclideanSpace ℝ (Fin 3)} {x₀ : Fin 6 → ℝ} :
    ContinuousAt (fun x : Fin 6 → ℝ => ueRange (statePos x) b) x₀ := by
  simp_rw [ueRange_def]
  exact (continuous_statePos.continuousAt.sub continuousAt_const).norm

private lemma continuousAt_cos_elChart_sub {b : EuclideanSpace ℝ (Fin 3)} {x₀ : Fin 6 → ℝ}
    (hne : statePos x₀ ≠ b) :
    ContinuousAt (fun x : Fin 6 → ℝ => Real.cos (elChart (statePos x - b))) x₀ := by
  have hp : Continuous (fun x : Fin 6 → ℝ => statePos x - b) :=
    continuous_statePos.sub continuous_const
  simp_rw [elChart_def]
  exact (Real.continuous_cos.comp Real.continuous_arcsin).continuousAt.comp
    ((continuous_euclid_coord hp 2).continuousAt.div hp.norm.continuousAt
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

private lemma continuousAt_orthVecs_sub {b : EuclideanSpace ℝ (Fin 3)} {x₀ : Fin 6 → ℝ}
    (hxy : (statePos x₀ - b) 0 ^ 2 + (statePos x₀ - b) 1 ^ 2 ≠ 0) :
    ContinuousAt (fun x : Fin 6 → ℝ => azOrthVec (vecAzimuth (statePos x - b))) x₀ ∧
      ContinuousAt (fun x : Fin 6 → ℝ =>
        elOrthVec (vecAzimuth (statePos x - b)) (elChart (statePos x - b))) x₀ := by
  let p : (Fin 6 → ℝ) → EuclideanSpace ℝ (Fin 3) := fun x => statePos x - b
  have hp : Continuous p := continuous_statePos.sub continuous_const
  have hp0 := continuous_euclid_coord hp 0; have hp1 := continuous_euclid_coord hp 1
  have hp2 := continuous_euclid_coord hp 2
  let rxy : (Fin 6 → ℝ) → ℝ := fun x => Real.sqrt (p x 0 ^ 2 + p x 1 ^ 2)
  have hrxy : Continuous rxy := ((hp0.pow 2).add (hp1.pow 2)).sqrt
  have hrxy_ne : rxy x₀ ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hxy.symm)).ne'
  have hnorm_ne : ‖p x₀‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 => hxy (by simp [p, h0])
  have hev : ∀ᶠ x in 𝓝 x₀, (p x) 0 ^ 2 + (p x) 1 ^ 2 ≠ 0 :=
    ((hp0.pow 2).add (hp1.pow 2)).continuousAt.eventually_ne hxy
  have hvec3 : ∀ {f g h : (Fin 6 → ℝ) → ℝ}, ContinuousAt f x₀ → ContinuousAt g x₀ →
      ContinuousAt h x₀ → ContinuousAt (fun x => vec3 (f x) (g x) (h x)) x₀ := fun hf hg hh => by
    simp_rw [vec3_def]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).continuousAt.comp
      (hf.matrixVecCons (hg.matrixVecCons (hh.matrixVecCons continuousAt_const)))
  refine ⟨ContinuousAt.congr ?_ (hev.mono fun x hx =>
      (orthVecs_vecAzimuth_elChart_eq_sqrt hx).1.symm),
    ContinuousAt.congr ?_ (hev.mono fun x hx =>
      (orthVecs_vecAzimuth_elChart_eq_sqrt hx).2.symm)⟩
  · exact hvec3 (hp1.continuousAt.div hrxy.continuousAt hrxy_ne).neg
      (hp0.continuousAt.div hrxy.continuousAt hrxy_ne) continuousAt_const
  · exact hvec3
      ((hp2.continuousAt.div hp.norm.continuousAt hnorm_ne).neg.mul
        (hp0.continuousAt.div hrxy.continuousAt hrxy_ne))
      ((hp2.continuousAt.div hp.norm.continuousAt hnorm_ne).neg.mul
        (hp1.continuousAt.div hrxy.continuousAt hrxy_ne))
      (hrxy.continuousAt.div hp.norm.continuousAt hnorm_ne)

/-- Continuity of `x ↦ ueErrorJacobianAtState hN b x` on the locus where no LOS ray
`statePos x - b j` lies on the vertical `z`-axis. -/
theorem continuousAt_ueErrorJacobianAtState {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) {x₀ : Fin 6 → ℝ}
    (hxy : ∀ j : Fin N, (statePos x₀ - b j) 0 ^ 2 + (statePos x₀ - b j) 1 ^ 2 ≠ 0) :
    ContinuousAt (ueErrorJacobianAtState hN b) x₀ := by
  have hne : ∀ j : Fin N, statePos x₀ ≠ b j := fun j h => hxy j (by simp [h])
  refine continuousAt_pi.mpr fun r => continuousAt_pi.mpr fun c => ?_
  simp_rw [ueErrorJacobianAtState_def, ueErrorJacobian_def]
  rcases r with ⟨i, k⟩ | ⟨j, k⟩ <;> rcases c with ⟨i', k'⟩ | ⟨j', k'⟩
  · simp only [Matrix.fromBlocks_apply₁₁]
    by_cases hii : i = i'
    · subst hii; fin_cases k <;> fin_cases k' <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · simp only [ueErrorJacobianB1_apply_zero_zero, ↓reduceIte]
        exact continuousAt_const.mul (continuousAt_ueRangeAt (b := b i.1) (x₀ := x₀))
      · simp only [ueErrorJacobianB1_apply_zero_one]; exact continuousAt_const
      · simp only [ueErrorJacobianB1_apply_one_zero, ↓reduceIte, ueRangeRate_def]
        exact (continuous_stateVel.continuousAt.inner
          (continuous_statePos.continuousAt.sub continuousAt_const)).div
          continuousAt_ueRangeAt (ueRange_pos (hne i.1)).ne'
      · simp only [ueErrorJacobianB1_apply_one_one, ↓reduceIte]
        exact continuousAt_ueRangeAt (b := b i.1) (x₀ := x₀)
    · simp [ueErrorJacobianB1_def, hii, continuousAt_const]
  · simp only [Matrix.fromBlocks_apply₁₂]
    by_cases hkj : k = 1 ∧ j' = ⟨0, hN⟩
    · rcases hkj with ⟨rfl, rfl⟩
      have htdoa : ContinuousAt (fun x => ueTdoa (statePos x) (b i.1) (b ⟨0, hN⟩)) x₀ := by
        simp_rw [ueTdoa_def]
        exact continuousAt_ueRangeAt.sub continuousAt_ueRangeAt
      obtain ⟨haz, hel⟩ := continuousAt_orthVecs_sub (hxy ⟨0, hN⟩)
      fin_cases k' <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        simp only [ueErrorJacobianB2_def, Matrix.of_apply, true_and, ↓reduceIte, Fin.isValue]
      · exact (htdoa.mul (continuousAt_cos_elChart_sub (hne ⟨0, hN⟩))).mul
          (haz.inner continuous_stateVel.continuousAt)
      · exact htdoa.mul (hel.inner continuous_stateVel.continuousAt)
    · simp [ueErrorJacobianB2_def, hkj, continuousAt_const]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; exact continuousAt_const
  · simp only [Matrix.fromBlocks_apply₂₂]
    by_cases hjk : (j, k) = (j', k')
    · rcases Prod.ext_iff.mp hjk with ⟨rfl, rfl⟩
      fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
      · simp only [ueErrorJacobianB3_def, Matrix.diagonal_apply_eq, ↓reduceIte]
        exact continuousAt_ueRangeAt.mul (continuousAt_cos_elChart_sub (hne j))
      · simp only [ueErrorJacobianB3_def, Matrix.diagonal_apply_eq, Fin.isValue, one_ne_zero,
          ↓reduceIte]
        exact continuousAt_ueRangeAt (b := b j) (x₀ := x₀)
    · simp [ueErrorJacobianB3_def, Matrix.diagonal_apply_ne _ hjk, continuousAt_const]

/-! ### 2. Algorithm 1(b) Iteration and Small-Noise Asymptotics -/

/-- One covariance-reweighting iteration of Algorithm 1(b): update `W = (B(x) Q B(x)ᵀ)⁻¹`
from state `x` and solve the one-stage WLS system. -/
noncomputable def ueAlg1bUpdate {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (m : UEMeasIdx N → ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ueWlsStep hN b (ueErrorCov (ueErrorJacobianAtState hN b x) Q)⁻¹ m

lemma ueAlg1bUpdate_def {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (m : UEMeasIdx N → ℝ) (x : Fin 6 → ℝ) :
    ueAlg1bUpdate hN b Q m x =
      ueWlsStep hN b (ueErrorCov (ueErrorJacobianAtState hN b x) Q)⁻¹ m := by rfl

/-- `k`-step Algorithm 1(b) UE localization estimator initialized at `W = Q⁻¹` (`k = 0`). -/
noncomputable def ueAlg1bEstimate {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (m : UEMeasIdx N → ℝ) (k : ℕ) : Fin 6 → ℝ :=
  (ueAlg1bUpdate hN b Q m)^[k] (ueWlsStep hN b Q⁻¹ m)

lemma ueAlg1bEstimate_zero {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (m : UEMeasIdx N → ℝ) :
    ueAlg1bEstimate hN b Q m 0 = ueWlsStep hN b Q⁻¹ m := by rfl

lemma ueAlg1bEstimate_succ {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (m : UEMeasIdx N → ℝ) (k : ℕ) :
    ueAlg1bEstimate hN b Q m (k + 1) =
      ueAlg1bUpdate hN b Q m (ueAlg1bEstimate hN b Q m k) := by
  rw [ueAlg1bEstimate, Function.iterate_succ_apply', ← ueAlg1bEstimate]

/-- Exact noiseless fixed-point recovery along all `k` iterations of Algorithm 1(b). -/
theorem ueAlg1bEstimate_exact {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (hne : ∀ j : Fin N, u ≠ b j) (hcos : ∀ j : Fin N, 0 < Real.cos (θ j))
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hG0Q : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      IsUnit (G₀ᵀ * Q⁻¹ * G₀))
    (hG0W : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      let B₀ := ueErrorJacobian hN b u uDot φ θ
      let W₀ := (ueErrorCov B₀ Q)⁻¹
      IsUnit (G₀ᵀ * W₀ * G₀)) :
    ∀ k : ℕ, ueAlg1bEstimate hN b Q (ueTrueMeasVec hN b u uDot φ θ) k = stateVec6 u uDot := by
  intro k; induction k with
  | zero => rw [ueAlg1bEstimate_zero]; exact ueWlsStep_exact hN b u uDot φ θ Q⁻¹ hne hdir hG0Q
  | succ k ih =>
    rw [ueAlg1bEstimate_succ, ih, ueAlg1bUpdate_def,
      ueErrorJacobianAtState_eq hN b u uDot φ θ hne hcos hdir]
    exact ueWlsStep_exact hN b u uDot φ θ _ hne hdir hG0W

private lemma hasFDerivAt_clm_apply_of_continuousAt_zero {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : E → (F →L[ℝ] G)} {e : E → F} {L : E →L[ℝ] F} {x₀ : E}
    (hM : ContinuousAt M x₀) (he : HasFDerivAt e L x₀) (he0 : e x₀ = 0) :
    HasFDerivAt (fun x => M x (e x)) ((M x₀).comp L) x₀ := by
  rw [hasFDerivAt_iff_isLittleO]
  have he_bigO : e =O[𝓝 x₀] (fun x => x - x₀) := by simpa [he0] using he.isBigO_sub
  have hM0 : (fun x => ‖M x - M x₀‖) =o[𝓝 x₀] (fun _ => (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_const_iff one_ne_zero]
    have hsub : ContinuousAt (fun x => M x - M x₀) x₀ :=
      hM.sub (continuousAt_const : ContinuousAt (fun _ => M x₀) x₀)
    simpa only [sub_self, norm_zero] using hsub.norm.tendsto
  have h1 : (fun x => (M x - M x₀) (e x)) =o[𝓝 x₀] (fun x => x - x₀) := by
    have hbd : (fun x => (M x - M x₀) (e x)) =O[𝓝 x₀] (fun x => ‖M x - M x₀‖ * ‖e x‖) :=
      Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => by
        simpa [one_mul, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
          (M x - M x₀).le_opNorm (e x))
    have hm : (fun x => ‖M x - M x₀‖ * ‖e x‖) =o[𝓝 x₀] (fun x => (1 : ℝ) * ‖x - x₀‖) :=
      hM0.mul_isBigO he_bigO.norm_norm
    simp only [one_mul, Asymptotics.isLittleO_norm_right] at hm; exact hbd.trans_isLittleO hm
  have h2 : (fun x => (M x₀) (e x) - (M x₀) (L (x - x₀))) =o[𝓝 x₀] (fun x => x - x₀) := by
    simpa [he0] using ((M x₀).hasFDerivAt.comp x₀ he).isLittleO
  convert h1.add h2 using 1; funext x; simp [he0]

private noncomputable def mulVecCLM (p q : Type*) [Fintype q] :
    Matrix p q ℝ →ₗ[ℝ] ((q → ℝ) →L[ℝ] (p → ℝ)) where
  toFun A := (Matrix.mulVecLin A).toContinuousLinearMap
  map_add' A B := by ext v i; simp
  map_smul' c A := by ext v i; simp

private lemma hasFDerivAt_matrix_mulVec_of_continuousAt_zero {E p q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite p] [Fintype q]
    {M : E → Matrix p q ℝ} {e : E → (q → ℝ)} {L : E →L[ℝ] (q → ℝ)} {x₀ : E}
    (hM : ContinuousAt M x₀) (he : HasFDerivAt e L x₀) (he0 : e x₀ = 0) :
    HasFDerivAt (fun x => M x *ᵥ e x)
      ((Matrix.mulVecLin (M x₀)).toContinuousLinearMap.comp L) x₀ := by
  let _ := Fintype.ofFinite p
  have _ : FiniteDimensional ℝ (Matrix p q ℝ) :=
    (Matrix.ofLinearEquiv (R := ℝ) (m := p) (n := q) (α := ℝ)).symm.finiteDimensional
  have hCLM : ContinuousAt (fun x => mulVecCLM p q (M x)) x₀ :=
    ((mulVecCLM p q).continuous_of_finiteDimensional).continuousAt.comp hM
  simpa [mulVecCLM, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply] using
    hasFDerivAt_clm_apply_of_continuousAt_zero hCLM he he0

private lemma continuousAt_matrix_mul {X l m n : Type*} [TopologicalSpace X] [Fintype m]
    {A : X → Matrix l m ℝ} {B : X → Matrix m n ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) (hB : ContinuousAt B x₀) : ContinuousAt (fun x => A x * B x) x₀ :=
  ((continuous_fst (X := Matrix l m ℝ) (Y := Matrix m n ℝ)).matrix_mul
    continuous_snd).continuousAt.comp (hA.prodMk hB)

private lemma continuousAt_matrix_det {X n : Type*} [TopologicalSpace X]
    [Fintype n] [DecidableEq n] {A : X → Matrix n n ℝ} {x₀ : X}
    (hA : ContinuousAt A x₀) : ContinuousAt (fun x => (A x).det) x₀ :=
  (Continuous.matrix_det
    (continuous_id : Continuous fun M : Matrix n n ℝ => M)).continuousAt.comp hA

private lemma continuous_ueDesignMat {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) :
    Continuous (ueDesignMat hN b : (UEMeasIdx N → ℝ) → Matrix (UEMeasIdx N) (Fin 6) ℝ) := by
  refine continuous_matrix fun r c => ?_
  have hcoord : ∀ idx : UEMeasIdx N, Continuous fun m : UEMeasIdx N → ℝ => m idx :=
    fun idx => continuous_apply idx
  have hrow : ∀ r' : UEMeasIdx N, Continuous fun m : UEMeasIdx N → ℝ => ueDesignMat hN b m r' := by
    have hs6 : ∀ {p v : (UEMeasIdx N → ℝ) → EuclideanSpace ℝ (Fin 3)},
        Continuous p → Continuous v →
        Continuous fun m => stateRow6 (p m) (v m) := fun hp hv => continuous_pi fun c' => by
      fin_cases c' <;>
        simpa [stateRow6_def] using continuous_euclid_coord (by first | exact hp | exact hv) _
    have ha₁ : Continuous fun m : UEMeasIdx N → ℝ =>
        unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))) := by
      have hφ := hcoord (Sum.inr (⟨0, hN⟩, 0))
      have hθ := hcoord (Sum.inr (⟨0, hN⟩, 1))
      simp_rw [unitDir_def]
      exact continuous_vec3 ((Real.continuous_cos.comp hθ).mul (Real.continuous_cos.comp hφ))
        ((Real.continuous_cos.comp hθ).mul (Real.continuous_sin.comp hφ))
        (Real.continuous_sin.comp hθ)
    rintro (⟨i, k⟩ | ⟨j, k⟩) <;> fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · have hw : Continuous fun m : UEMeasIdx N → ℝ => b ⟨0, hN⟩ - b i.1 -
          m (Sum.inl (i, 0)) • unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))) :=
        continuous_const.sub ((hcoord (Sum.inl (i, 0))).smul ha₁)
      have hv0 : Continuous fun m : UEMeasIdx N → ℝ => (2 : ℝ) • (b ⟨0, hN⟩ - b i.1 -
          m (Sum.inl (i, 0)) • unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1)))) :=
        (continuous_const : Continuous fun _ : UEMeasIdx N → ℝ => (2 : ℝ)).smul hw
      simpa only [ueDesignMat_inl_zero] using hs6 hv0 continuous_const
    · have hw : Continuous fun m : UEMeasIdx N → ℝ => b ⟨0, hN⟩ - b i.1 -
          m (Sum.inl (i, 0)) • unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))) :=
        continuous_const.sub ((hcoord (Sum.inl (i, 0))).smul ha₁)
      have hv1 : Continuous fun m : UEMeasIdx N → ℝ => -m (Sum.inl (i, 1)) •
          unitDir (m (Sum.inr (⟨0, hN⟩, 0))) (m (Sum.inr (⟨0, hN⟩, 1))) :=
        (hcoord (Sum.inl (i, 1))).neg.smul ha₁
      simpa only [ueDesignMat_inl_one] using hs6 hv1 hw
    · have hφ := hcoord (Sum.inr (j, 0))
      have hc : Continuous fun m : UEMeasIdx N → ℝ => azOrthVec (m (Sum.inr (j, 0))) := by
        simp_rw [azOrthVec_def]
        exact continuous_vec3 (Real.continuous_sin.comp hφ).neg (Real.continuous_cos.comp hφ)
          continuous_const
      simpa only [ueDesignMat_inr_zero] using hs6 hc continuous_const
    · have hφ := hcoord (Sum.inr (j, 0))
      have hθ := hcoord (Sum.inr (j, 1))
      have he : Continuous fun m : UEMeasIdx N → ℝ =>
          elOrthVec (m (Sum.inr (j, 0))) (m (Sum.inr (j, 1))) := by
        simp_rw [elOrthVec_def]
        exact continuous_vec3 ((Real.continuous_sin.comp hθ).neg.mul (Real.continuous_cos.comp hφ))
          ((Real.continuous_sin.comp hθ).neg.mul (Real.continuous_sin.comp hφ))
          (Real.continuous_cos.comp hθ)
      simpa only [ueDesignMat_inr_one] using hs6 he continuous_const
  exact (continuous_apply c).comp (hrow r)

private lemma hasFDerivAt_ueWlsStep_varying {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (W : (UEMeasIdx N → ℝ) → Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (W₀ : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ) (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hW_cont : ContinuousAt W (ueTrueMeasVec hN b u uDot φ θ))
    (hW_eq : W (ueTrueMeasVec hN b u uDot φ θ) = W₀)
    (hGWG : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      IsUnit (G₀ᵀ * W₀ * G₀)) :
    let m₀ := ueTrueMeasVec hN b u uDot φ θ
    let G₀ := ueDesignMat hN b m₀
    let B₀ := ueErrorJacobian hN b u uDot φ θ
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueWlsStep hN b (W m) m)
      ((Matrix.mulVecLin ((G₀ᵀ * W₀ * G₀)⁻¹ * G₀ᵀ * W₀ * B₀)).toContinuousLinearMap) m₀ := by
  intro m₀ G₀ B₀
  let x₀ := stateVec6 u uDot
  let G := ueDesignMat hN b
  let A : (UEMeasIdx N → ℝ) → Matrix (Fin 6) (Fin 6) ℝ := fun m => (G m)ᵀ * W m * G m
  let M : (UEMeasIdx N → ℝ) → Matrix (Fin 6) (UEMeasIdx N) ℝ := fun m => (A m)⁻¹ * (G m)ᵀ * W m
  have hG := (continuous_ueDesignMat hN b).continuousAt (x := m₀)
  have hGt := continuous_id.matrix_transpose.continuousAt.comp hG
  have hA := continuousAt_matrix_mul (continuousAt_matrix_mul hGt hW_cont) hG
  have hdet₀ : (A m₀).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (by dsimp only [A, G, m₀]; rw [hW_eq]; exact hGWG)).ne_zero
  have hM := continuousAt_matrix_mul (continuousAt_matrix_mul (hA.matrix_inv hdet₀) hGt) hW_cont
  have hev_det : ∀ᶠ m in 𝓝 m₀, (A m).det ≠ 0 :=
    (continuousAt_matrix_det hA).eventually_ne hdet₀
  have hev_eq : (fun m => ueWlsStep hN b (W m) m) =ᶠ[𝓝 m₀]
      (fun m => x₀ + M m *ᵥ ueErrorVec hN b m x₀) := by
    refine hev_det.mono fun m hdet => ?_
    have hunit : IsUnit (A m) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hinv_id : (A m)⁻¹ *ᵥ (A m *ᵥ x₀) = x₀ := by
      rw [Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
    have h2 : M m *ᵥ ueErrorVec hN b m x₀ =
        (A m)⁻¹ *ᵥ ((G m)ᵀ *ᵥ (W m *ᵥ ueRhsVec hN b m)) - x₀ := by
      have hA_mul : A m *ᵥ x₀ = (G m)ᵀ *ᵥ (W m *ᵥ (G m *ᵥ x₀)) := by
        simp only [A, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [ueErrorVec_def, Matrix.mulVec_sub]; congr 1
      · simp only [M, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      · calc M m *ᵥ (ueDesignMat hN b m *ᵥ x₀)
            = (A m)⁻¹ *ᵥ ((G m)ᵀ *ᵥ (W m *ᵥ (G m *ᵥ x₀))) := by
                simp only [M, G, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (A m)⁻¹ *ᵥ (A m *ᵥ x₀) := by rw [← hA_mul]
          _ = x₀ := hinv_id
    dsimp only; rw [ueWlsStep_def, wlsEstimate_def, h2]; abel
  have hprod := (hasFDerivAt_matrix_mulVec_of_continuousAt_zero hM
    (hasFDerivAt_ueErrorVec hN b u uDot φ θ hne hdir)
    (ueErrorVec_exact_eq_zero hN b u uDot φ θ hne hdir)).const_add x₀
  refine (hprod.congr_of_eventuallyEq hev_eq).congr_fderiv ?_
  ext dm c
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, G₀, B₀, m₀, hW_eq, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rfl

/-- Fixed-weight WLS differentiability: for any fixed `W` with `G₀ᵀ W G₀` invertible,
`m ↦ ueWlsStep hN b W m` is Fréchet differentiable at `m₀` with derivative
`(G₀ᵀ * W * G₀)⁻¹ * G₀ᵀ * W * B₀`. -/
theorem hasFDerivAt_ueWlsStep {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (W : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (hne : ∀ j : Fin N, u ≠ b j)
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hGWG : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      IsUnit (G₀ᵀ * W * G₀)) :
    let m₀ := ueTrueMeasVec hN b u uDot φ θ
    let G₀ := ueDesignMat hN b m₀
    let B₀ := ueErrorJacobian hN b u uDot φ θ
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueWlsStep hN b W m)
      ((Matrix.mulVecLin ((G₀ᵀ * W * G₀)⁻¹ * G₀ᵀ * W * B₀)).toContinuousLinearMap) m₀ :=
  hasFDerivAt_ueWlsStep_varying hN b u uDot φ θ (fun _ => W) W hne hdir continuousAt_const rfl hGWG

private lemma hasFDerivAt_ueAlg1bUpdate_comp {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (hne : ∀ j : Fin N, u ≠ b j) (hcos : ∀ j : Fin N, 0 < Real.cos (θ j))
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hG0W : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      let B₀ := ueErrorJacobian hN b u uDot φ θ
      let W₀ := (ueErrorCov B₀ Q)⁻¹
      IsUnit (G₀ᵀ * W₀ * G₀))
    {x : (UEMeasIdx N → ℝ) → Fin 6 → ℝ}
    (hx_cont : ContinuousAt x (ueTrueMeasVec hN b u uDot φ θ))
    (hx0 : x (ueTrueMeasVec hN b u uDot φ θ) = stateVec6 u uDot) :
    let m₀ := ueTrueMeasVec hN b u uDot φ θ
    let G₀ := ueDesignMat hN b m₀
    let B₀ := ueErrorJacobian hN b u uDot φ θ
    let W₀ := (ueErrorCov B₀ Q)⁻¹
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueAlg1bUpdate hN b Q m (x m))
      ((Matrix.mulVecLin ((G₀ᵀ * W₀ * G₀)⁻¹ * G₀ᵀ * W₀ * B₀)).toContinuousLinearMap) m₀ := by
  intro m₀ G₀ B₀ W₀
  have hxy : ∀ j : Fin N, (statePos (x m₀) - b j) 0 ^ 2 + (statePos (x m₀) - b j) 1 ^ 2 ≠ 0 := by
    intro j; rw [hx0, statePos_stateVec6]
    exact (unitDir_xy_sq (ueRange_pos (hne j)) (hcos j) (hdir j)).2.2.2.2.2
  have hB_cont : ContinuousAt (fun m => ueErrorJacobianAtState hN b (x m)) m₀ :=
    (continuousAt_ueErrorJacobianAtState hN b hxy).comp hx_cont
  have hCov_cont : ContinuousAt (fun m => ueErrorCov (ueErrorJacobianAtState hN b (x m)) Q) m₀ := by
    simp_rw [ueErrorCov_def]
    exact continuousAt_matrix_mul (continuousAt_matrix_mul hB_cont (continuousAt_const (y := Q)))
      (continuous_id.matrix_transpose.continuousAt.comp hB_cont)
  have hB_eq : ueErrorJacobianAtState hN b (x m₀) = B₀ := by
    rw [hx0]; exact ueErrorJacobianAtState_eq hN b u uDot φ θ hne hcos hdir
  have hCov_det : (ueErrorCov (ueErrorJacobianAtState hN b (x m₀)) Q).det ≠ 0 := by
    rw [hB_eq]; intro hdet
    have hinv0 : (ueErrorCov B₀ Q)⁻¹ = 0 := by
      rw [Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]
    have h0 : G₀ᵀ * W₀ * G₀ = 0 := by simp [W₀, hinv0]
    dsimp only at hG0W
    rw [h0] at hG0W
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hG0W).ne_zero
      (Matrix.det_eq_zero_of_row_eq_zero 0 (by simp))
  simpa only [ueAlg1bUpdate_def] using hasFDerivAt_ueWlsStep_varying hN b u uDot φ θ
    (fun m => (ueErrorCov (ueErrorJacobianAtState hN b (x m)) Q)⁻¹) W₀ hne hdir
    (hCov_cont.matrix_inv hCov_det) (by rw [hB_eq]) hG0W

private lemma continuousAt_ueAlg1bEstimate {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (hne : ∀ j : Fin N, u ≠ b j) (hcos : ∀ j : Fin N, 0 < Real.cos (θ j))
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hG0Q : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      IsUnit (G₀ᵀ * Q⁻¹ * G₀))
    (hG0W : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      let B₀ := ueErrorJacobian hN b u uDot φ θ
      let W₀ := (ueErrorCov B₀ Q)⁻¹
      IsUnit (G₀ᵀ * W₀ * G₀)) :
    ∀ k : ℕ, ContinuousAt (fun m => ueAlg1bEstimate hN b Q m k)
      (ueTrueMeasVec hN b u uDot φ θ) := by
  intro k; induction k with
  | zero =>
    simpa only [ueAlg1bEstimate_zero] using
      (hasFDerivAt_ueWlsStep hN b u uDot φ θ Q⁻¹ hne hdir hG0Q).continuousAt
  | succ k ih =>
    have hex := ueAlg1bEstimate_exact hN b u uDot φ θ Q hne hcos hdir hG0Q hG0W k
    simpa only [ueAlg1bEstimate_succ] using
      (hasFDerivAt_ueAlg1bUpdate_comp hN b u uDot φ θ Q hne hcos hdir hG0W ih hex).continuousAt

/-- First-order differentiability of Algorithm 1(b): for every iteration `k ≥ 1`,
`m ↦ ueAlg1bEstimate hN b Q m k` is Fréchet differentiable at `m₀` with exact derivative
`(G₀ᵀ * W₀ * G₀)⁻¹ * G₀ᵀ * W₀ * B₀`, where `W₀ = (B₀ Q B₀ᵀ)⁻¹`. -/
theorem hasFDerivAt_ueAlg1bEstimate {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (hne : ∀ j : Fin N, u ≠ b j) (hcos : ∀ j : Fin N, 0 < Real.cos (θ j))
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hG0Q : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      IsUnit (G₀ᵀ * Q⁻¹ * G₀))
    (hG0W : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      let B₀ := ueErrorJacobian hN b u uDot φ θ
      let W₀ := (ueErrorCov B₀ Q)⁻¹
      IsUnit (G₀ᵀ * W₀ * G₀))
    {k : ℕ} (hk : 1 ≤ k) :
    let m₀ := ueTrueMeasVec hN b u uDot φ θ
    let G₀ := ueDesignMat hN b m₀
    let B₀ := ueErrorJacobian hN b u uDot φ θ
    let W₀ := (ueErrorCov B₀ Q)⁻¹
    HasFDerivAt (fun m : UEMeasIdx N → ℝ => ueAlg1bEstimate hN b Q m k)
      ((Matrix.mulVecLin ((G₀ᵀ * W₀ * G₀)⁻¹ * G₀ᵀ * W₀ * B₀)).toContinuousLinearMap) m₀ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  simpa only [ueAlg1bEstimate_succ] using hasFDerivAt_ueAlg1bUpdate_comp hN b u uDot φ θ Q hne
    hcos hdir hG0W (continuousAt_ueAlg1bEstimate hN b u uDot φ θ Q hne hcos hdir hG0Q hG0W k')
    (ueAlg1bEstimate_exact hN b u uDot φ θ Q hne hcos hdir hG0Q hG0W k')

/-- Small-noise consistency of Algorithm 1(b): for every iteration `k : ℕ`, as measurement
noise `Δ → 0`, `ueAlg1bEstimate hN b Q (m₀ + Δ) k → stateVec6 u uDot`. -/
theorem tendsto_ueAlg1bEstimate_smallNoise {N : ℕ} (hN : 0 < N)
    (b : Fin N → EuclideanSpace ℝ (Fin 3)) (u uDot : EuclideanSpace ℝ (Fin 3))
    (φ θ : Fin N → ℝ) (Q : Matrix (UEMeasIdx N) (UEMeasIdx N) ℝ)
    (hne : ∀ j : Fin N, u ≠ b j) (hcos : ∀ j : Fin N, 0 < Real.cos (θ j))
    (hdir : ∀ j : Fin N, u - b j = ueRange u (b j) • unitDir (φ j) (θ j))
    (hG0Q : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      IsUnit (G₀ᵀ * Q⁻¹ * G₀))
    (hG0W : let m₀ := ueTrueMeasVec hN b u uDot φ θ
      let G₀ := ueDesignMat hN b m₀
      let B₀ := ueErrorJacobian hN b u uDot φ θ
      let W₀ := (ueErrorCov B₀ Q)⁻¹
      IsUnit (G₀ᵀ * W₀ * G₀))
    (k : ℕ) :
    Filter.Tendsto
      (fun Δ : UEMeasIdx N → ℝ => ueAlg1bEstimate hN b Q (ueTrueMeasVec hN b u uDot φ θ + Δ) k)
      (𝓝 0) (𝓝 (stateVec6 u uDot)) := by
  rw [← ueAlg1bEstimate_exact hN b u uDot φ θ Q hne hcos hdir hG0Q hG0W k]
  refine (continuousAt_ueAlg1bEstimate hN b u uDot φ θ Q hne hcos hdir hG0Q hG0W k).tendsto.comp ?_
  have hc : Continuous fun Δ : UEMeasIdx N → ℝ => ueTrueMeasVec hN b u uDot φ θ + Δ :=
    continuous_const.add continuous_id
  simpa only [add_zero] using (hc.continuousAt (x := 0)).tendsto

end Papers.arxiv_2103_11122
