module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Behzadinasab, Mert Alaydin,
   Nathaniel Trask, Yuri Bazilevs, "A General-Purpose, Inelastic, Rotation-Free Kirchhoff-Love
   Shell Formulation for Peridynamics", arXiv:2107.13062, https://arxiv.org/abs/2107.13062, DOI:
   https://doi.org/10.1016/j.cma.2021.114422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_13062.DamageAndQuadrature
public import Papers.arxiv_2107_13062.EnergyBalance
public import Papers.arxiv_2107_13062.ReproducingKernel
public import Papers.arxiv_2107_13062.ShellKinematics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Peridynamic Force-State Derivation for a Rotation-Free Kirchhoff--Love Shell

Formalization of Section 3.3 (*Computation of the PD Force State*) of Masoud Behzadinasab,
Mert Alaydin, Nathaniel Trask, and Yuri Bazilevs,
*A General-Purpose, Inelastic, Rotation-Free Kirchhoff--Love Shell Formulation for Peridynamics*
(`arXiv:2107.13062`, `main.tex`, lines 602--851).

## Main declarations

* **Nonlocal midsurface gradients & coupling tensors**: `Papers.arxiv_2107_13062.contRKDeriv1`,
  `Papers.arxiv_2107_13062.contRKDeriv2`, `Papers.arxiv_2107_13062.shellBeta3D`,
  `Papers.arxiv_2107_13062.discSpatialVelGrad3D`,
  `Papers.arxiv_2107_13062.contSpatialVelGrad3D`,
  `Papers.arxiv_2107_13062.shellSpatialVelGrad3D_eq_discSpatialVelGrad3D`,
  `Papers.arxiv_2107_13062.shellSpatialVelGrad3D_eq_contSpatialVelGrad3D`,
  `Papers.arxiv_2107_13062.shellGamma3D`,
  `Papers.arxiv_2107_13062.smul_shellNormalRateVec_eq_sum_shellGamma3D`,
  `Papers.arxiv_2107_13062.smul_shellNormalRateVec_eq_integral_shellGamma3D`.
* **Bond-stabilized 3D velocity gradient & 3D bond states**:
  `Papers.arxiv_2107_13062.bondStabilizedVelGrad`,
  `Papers.arxiv_2107_13062.bondStabilizedVelGrad_eq_decomp`,
  `Papers.arxiv_2107_13062.matMulVec3_bondStabilizedVelGrad_self`,
  `Papers.arxiv_2107_13062.bondStabilizedVelGrad_affine`,
  `Papers.arxiv_2107_13062.bondStabilizedVelGrad_swap`,
  `Papers.arxiv_2107_13062.bondPos3D`, `Papers.arxiv_2107_13062.bondPos3D_eq`,
  `Papers.arxiv_2107_13062.bondPos3DLine699`,
  `Papers.arxiv_2107_13062.bondPos3DLine699_sub_bondPos3D`,
  `Papers.arxiv_2107_13062.bondPos3DLine699_ne_bondPos3D_gaussNode`,
  `Papers.arxiv_2107_13062.bondVel3DDisc`,
  `Papers.arxiv_2107_13062.bondVel3DCont`, `Papers.arxiv_2107_13062.bondVel3DLine710`.
* **Kirchhoff stress, Jacobi rate, auxiliary states & power conjugacy**:
  `Papers.arxiv_2107_13062.kirchhoffStress`, `Papers.arxiv_2107_13062.jacobianRate`,
  `Papers.arxiv_2107_13062.hasDerivAt_det_mat3`, `Papers.arxiv_2107_13062.bondAuxA`,
  `Papers.arxiv_2107_13062.bondAuxB`,
  `Papers.arxiv_2107_13062.matMulVec3_bondAuxB_self`,
  `Papers.arxiv_2107_13062.bond_strain_power_decomp`,
  `Papers.arxiv_2107_13062.udot1_layer_cont_eq`, `Papers.arxiv_2107_13062.udot2_layer_cont_eq`,
  `Papers.arxiv_2107_13062.udot3_layer_cont_eq`,
  `Papers.arxiv_2107_13062.intForceStateLayerCont`,
  `Papers.arxiv_2107_13062.intForceStateCont`, `Papers.arxiv_2107_13062.rotForceStateCont`,
  `Papers.arxiv_2107_13062.totalForceStateCont`,
  `Papers.arxiv_2107_13062.totalForceStateCont_power_conjugacy`,
  `Papers.arxiv_2107_13062.barAuxADisc`, `Papers.arxiv_2107_13062.barAuxBDisc`,
  `Papers.arxiv_2107_13062.intForceStateLayerDisc`, `Papers.arxiv_2107_13062.rotForceStateDisc`,
  `Papers.arxiv_2107_13062.totalForceStateDisc`,
  `Papers.arxiv_2107_13062.totalForceStateDisc_power_conjugacy`,
  `Papers.arxiv_2107_13062.pdStrongEOMDisc_totalForceStateDisc`.

## Source correspondence

* `main.tex`, Section 3.3 (`\label{sec:PDforce}`, lines 602--851):
  `\label{eqn:dx2Ddxi}`--`\label{eqn:defv2Dpq}` (`contRKDeriv1`, `contRKDeriv2`),
  `\label{eqn:dv3Ddxi}`--`\label{eqn:beta}` (`shellBeta3D`, `discSpatialVelGrad3D`,
  `contSpatialVelGrad3D`), `\label{eqn:bondL}`--`\label{eqn:gamma}` (`bondStabilizedVelGrad`,
  `bondPos3D`, `bondVel3DDisc`, `bondVel3DCont`, `shellGamma3D`),
  `\label{eqn:tau-sigma}`--`\label{eqn:ab}` (`kirchhoffStress`, `jacobianRate`, `bondAuxA`,
  `bondAuxB`), `\label{eqn:U11}`--`\label{eqn:force}` (`totalForceStateCont`,
  `totalForceStateCont_power_conjugacy`), and line 834 & `\label{eqn:force-discrete}`
  (`totalForceStateDisc`, `totalForceStateDisc_power_conjugacy`,
  `pdStrongEOMDisc_totalForceStateDisc`).

## Formalization Notes

* **Intermediate parenthesization sign slip in Eqs. `\label{eqn:x3Dpq}` (line 699) and
  `\label{eqn:bondv3D}` (line 710)**: line 699 parenthesizes the subtracted position at
  $\mathrm{P}$ as $-(x^{\mathrm{2D}}_{i(\mathrm{P})} - \xi_3 \frac{h_{(\mathrm{P})}}{2}
  n_{i(\mathrm{P})})$ with an inner minus sign instead of $+$, whereas line 700 states the true
  difference $x^{\mathrm{2D}}_{i\langle\mathrm{P}-\mathrm{Q}\rangle} + \frac{\xi_3}{2}
  (h_{(\mathrm{Q})} n_{i(\mathrm{Q})} - h_{(\mathrm{P})} n_{i(\mathrm{P})})$. An analogous inner
  minus sign slip appears on line 710 before lines 711--712; see `bondPos3DLine699_sub_bondPos3D`,
  `bondVel3DLine710_sub`, and `bondPos3DLine699_ne_bondPos3D_gaussNode`.
* **Notation note in Eq. `\label{eqn:force}` (line 825)**: line 825 writes $\Phi^1_{\xi_1},
  \Phi^1_{\xi_2}$ for the first-order kernel components denoted $\Phi_{\xi_1}, \Phi_{\xi_2}$ in
  lines 811 and 845.
-/

@[expose] public section

open Matrix MeasureTheory WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2107_13062

private theorem sum_vec3_apply {P : Type*} (s : Finset P) (g : P → Vec3) (l : Fin 3) :
    (∑ q ∈ s, g q) l = ∑ q ∈ s, g q l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
  | insert a u hau ih => rw [Finset.sum_insert hau, Finset.sum_insert hau, PiLp.add_apply, ih]

private theorem integral_sum_const_mul {P ι : Type*} [MeasurableSpace P] {μ : Measure P}
    [Fintype ι] (c : ι → ℝ) {f : ι → P → ℝ} (hf : ∀ m, Integrable (f m) μ) :
    ∫ q, (∑ m : ι, c m * f m q) ∂μ = ∑ m : ι, c m * ∫ q, f m q ∂μ := by
  rw [integral_finsetSum Finset.univ fun m _ ↦ (hf m).const_mul (c m)]
  exact Finset.sum_congr rfl fun m _ ↦ integral_const_mul (c m) (f m)

private theorem double_integral_add {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    {f g : P → P → ℝ} (hf : Integrable (Function.uncurry f) (μ.prod μ))
    (hg : Integrable (Function.uncurry g) (μ.prod μ)) :
    (∫ p, ∫ q, (f p q + g p q) ∂μ ∂μ) = (∫ p, ∫ q, f p q ∂μ ∂μ) + ∫ p, ∫ q, g p q ∂μ ∂μ :=
  integral_integral_add hf hg

private theorem double_integral_sub {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    {f g : P → P → ℝ} (hf : Integrable (Function.uncurry f) (μ.prod μ))
    (hg : Integrable (Function.uncurry g) (μ.prod μ)) :
    (∫ p, ∫ q, (f p q - g p q) ∂μ ∂μ) = (∫ p, ∫ q, f p q ∂μ ∂μ) - ∫ p, ∫ q, g p q ∂μ ∂μ :=
  integral_integral_sub hf hg

/-! ### 1. Nonlocal midsurface gradients and kinematic coupling tensors -/

/-- Continuous first-order reproducing-kernel parametric derivative operator induced by `Φ`. -/
noncomputable def contRKDeriv1 {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (Φ : P → P → Fin 5 → ℝ) (f : P → Vec3) (j : Fin 2) (p : P) : Vec3 :=
  ∫ q, rkKernel1 (Φ p q) j • bondDiffState f p q ∂μ
theorem contRKDeriv1_def {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (Φ : P → P → Fin 5 → ℝ) (f : P → Vec3) (j : Fin 2) (p : P) :
    contRKDeriv1 μ Φ f j p = ∫ q, rkKernel1 (Φ p q) j • bondDiffState f p q ∂μ := rfl

/-- Compatibility of `contRKDeriv1` with `contParamDeriv1` when `Φ p q` factors through `xi p q`. -/
theorem contRKDeriv1_eq_contParamDeriv1 {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (xi : P → P → Vec2) (Φ1 : Vec2 → Fin 2 → ℝ) (Φ : P → P → Fin 5 → ℝ) (f : P → Vec3)
    {j : Fin 2} {p : P} (hΦ : ∀ q, rkKernel1 (Φ p q) j = Φ1 (xi p q) j) :
    contRKDeriv1 μ Φ f j p = contParamDeriv1 μ xi Φ1 f j p := by
  simp only [contRKDeriv1_def, contParamDeriv1_def, hΦ]

/-- Continuous second-order reproducing-kernel parametric derivative operator induced by `Φ`. -/
noncomputable def contRKDeriv2 {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (Φ : P → P → Fin 5 → ℝ) (f : P → Vec3) (j k : Fin 2) (p : P) : Vec3 :=
  ∫ q, rkKernel2 (Φ p q) j k • bondDiffState f p q ∂μ
theorem contRKDeriv2_def {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (Φ : P → P → Fin 5 → ℝ) (f : P → Vec3) (j k : Fin 2) (p : P) :
    contRKDeriv2 μ Φ f j k p = ∫ q, rkKernel2 (Φ p q) j k • bondDiffState f p q ∂μ := rfl

theorem bondDiffState_eq_vel2DState {P : Type*} (v2D : P → Vec3) (p q : P) :
    bondDiffState v2D p q = vel2DState v2D p q := by rw [bondDiffState_def, vel2DState_def]

theorem discParamDeriv1_vec3_apply {P : Type*} (s : Finset P) (area : P → ℝ)
    (Φ : P → P → Fin 5 → ℝ) (v2D : P → Vec3) (j : Fin 2) (p : P) (l : Fin 3) :
    discParamDeriv1 s area Φ v2D j p l =
      ∑ q ∈ s, (rkKernel1 (Φ p q) j * area q) * vel2DState v2D p q l := by
  rw [discParamDeriv1_def, sum_vec3_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, bondDiffState_eq_vel2DState]

theorem discParamDeriv2_vec3_apply {P : Type*} (s : Finset P) (area : P → ℝ)
    (Φ : P → P → Fin 5 → ℝ) (v2D : P → Vec3) (j k : Fin 2) (p : P) (l : Fin 3) :
    discParamDeriv2 s area Φ v2D j k p l =
      ∑ q ∈ s, (rkKernel2 (Φ p q) j k * area q) * vel2DState v2D p q l := by
  rw [discParamDeriv2_def, sum_vec3_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [PiLp.smul_apply, smul_eq_mul, bondDiffState_eq_vel2DState]

/-- Auxiliary third-order kinematic coupling tensor $\beta^{\mathrm{3D}}_{ilj\langle\mathrm{P}-
\mathrm{Q}\rangle}$ mapping 2D relative bond velocities to the 3D parametric velocity gradient. -/
noncomputable def shellBeta3D (hP xi3 : ℝ) (B1P B2P : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3)
    (ΦPQ : Fin 5 → ℝ) (i l j : Fin 3) : ℝ :=
  if hj : j.1 < 2 then
    let j2 : Fin 2 := ⟨j.1, hj⟩
    rkKernel1 ΦPQ j2 * (if i = l then 1 else 0) +
      (hP / 2) * xi3 * (B1P i l * rkKernel2 ΦPQ 0 j2 + B2P i l * rkKernel2 ΦPQ 1 j2 +
        B1DerivP j2 i l * rkKernel1 ΦPQ 0 + B2DerivP j2 i l * rkKernel1 ΦPQ 1)
  else (hP / 2) * (B1P i l * rkKernel1 ΦPQ 0 + B2P i l * rkKernel1 ΦPQ 1)

theorem shellBeta3D_def (hP xi3 : ℝ) (B1P B2P : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3)
    (ΦPQ : Fin 5 → ℝ) (i l j : Fin 3) :
    shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP ΦPQ i l j =
      if hj : j.1 < 2 then
        let j2 : Fin 2 := ⟨j.1, hj⟩
        rkKernel1 ΦPQ j2 * (if i = l then 1 else 0) +
          (hP / 2) * xi3 * (B1P i l * rkKernel2 ΦPQ 0 j2 + B2P i l * rkKernel2 ΦPQ 1 j2 +
            B1DerivP j2 i l * rkKernel1 ΦPQ 0 + B2DerivP j2 i l * rkKernel1 ΦPQ 1)
      else (hP / 2) * (B1P i l * rkKernel1 ΦPQ 0 + B2P i l * rkKernel1 ΦPQ 1) := rfl
@[simp, grind =] theorem shellBeta3D_zero (hP xi3 : ℝ) (B1P B2P : Mat3)
    (B1DerivP B2DerivP : Fin 2 → Mat3) (ΦPQ : Fin 5 → ℝ) (i l : Fin 3) :
    shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP ΦPQ i l 0 =
      rkKernel1 ΦPQ 0 * (if i = l then 1 else 0) +
        (hP / 2) * xi3 * (B1P i l * rkKernel2 ΦPQ 0 0 + B2P i l * rkKernel2 ΦPQ 1 0 +
          B1DerivP 0 i l * rkKernel1 ΦPQ 0 + B2DerivP 0 i l * rkKernel1 ΦPQ 1) := rfl
@[simp, grind =] theorem shellBeta3D_one (hP xi3 : ℝ) (B1P B2P : Mat3)
    (B1DerivP B2DerivP : Fin 2 → Mat3) (ΦPQ : Fin 5 → ℝ) (i l : Fin 3) :
    shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP ΦPQ i l 1 =
      rkKernel1 ΦPQ 1 * (if i = l then 1 else 0) +
        (hP / 2) * xi3 * (B1P i l * rkKernel2 ΦPQ 0 1 + B2P i l * rkKernel2 ΦPQ 1 1 +
          B1DerivP 1 i l * rkKernel1 ΦPQ 0 + B2DerivP 1 i l * rkKernel1 ΦPQ 1) := rfl
@[simp, grind =] theorem shellBeta3D_two (hP xi3 : ℝ) (B1P B2P : Mat3)
    (B1DerivP B2DerivP : Fin 2 → Mat3) (ΦPQ : Fin 5 → ℝ) (i l : Fin 3) :
    shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP ΦPQ i l 2 =
      (hP / 2) * (B1P i l * rkKernel1 ΦPQ 0 + B2P i l * rkKernel1 ΦPQ 1) := by
  simp only [shellBeta3D_def, Fin.val_two, Nat.lt_irrefl, ↓reduceDIte]

/-- Discrete nonlocal 3D spatial velocity gradient tensor at `p` constructed via `shellBeta3D`. -/
noncomputable def discSpatialVelGrad3D {P : Type*} (s : Finset P) (area : P → ℝ) (hP xi3 : ℝ)
    (B1P B2P invFP : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3) (Φ : P → P → Fin 5 → ℝ)
    (v2D : P → Vec3) (p : P) : Mat3 :=
  Matrix.of fun i k ↦ ∑ j : Fin 3, (∑ q ∈ s, area q * ∑ l : Fin 3,
    shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP (Φ p q) i l j * vel2DState v2D p q l) * invFP j k
theorem discSpatialVelGrad3D_def {P : Type*} (s : Finset P) (area : P → ℝ) (hP xi3 : ℝ)
    (B1P B2P invFP : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3) (Φ : P → P → Fin 5 → ℝ)
    (v2D : P → Vec3) (p : P) :
    discSpatialVelGrad3D s area hP xi3 B1P B2P invFP B1DerivP B2DerivP Φ v2D p =
      Matrix.of fun i k ↦ ∑ j : Fin 3, (∑ q ∈ s, area q * ∑ l : Fin 3,
        shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP (Φ p q) i l j * vel2DState v2D p q l) *
        invFP j k := rfl
@[simp, grind =] theorem discSpatialVelGrad3D_apply {P : Type*} (s : Finset P) (area : P → ℝ)
    (hP xi3 : ℝ) (B1P B2P invFP : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3)
    (Φ : P → P → Fin 5 → ℝ) (v2D : P → Vec3) (p : P) (i k : Fin 3) :
    discSpatialVelGrad3D s area hP xi3 B1P B2P invFP B1DerivP B2DerivP Φ v2D p i k =
      ∑ j : Fin 3, (∑ q ∈ s, area q * ∑ l : Fin 3,
        shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP (Φ p q) i l j * vel2DState v2D p q l) *
        invFP j k := rfl

/-- Continuous nonlocal 3D spatial velocity gradient tensor at `p` constructed via `shellBeta3D`. -/
noncomputable def contSpatialVelGrad3D {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (hP xi3 : ℝ) (B1P B2P invFP : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3)
    (Φ : P → P → Fin 5 → ℝ) (v2D : P → Vec3) (p : P) : Mat3 :=
  Matrix.of fun i k ↦ ∑ j : Fin 3, (∫ q, (∑ l : Fin 3,
    shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP (Φ p q) i l j * vel2DState v2D p q l) ∂μ) *
    invFP j k
theorem contSpatialVelGrad3D_def {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (hP xi3 : ℝ) (B1P B2P invFP : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3)
    (Φ : P → P → Fin 5 → ℝ) (v2D : P → Vec3) (p : P) :
    contSpatialVelGrad3D μ hP xi3 B1P B2P invFP B1DerivP B2DerivP Φ v2D p =
      Matrix.of fun i k ↦ ∑ j : Fin 3, (∫ q, (∑ l : Fin 3,
        shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP (Φ p q) i l j * vel2DState v2D p q l) ∂μ) *
        invFP j k := rfl
@[simp, grind =] theorem contSpatialVelGrad3D_apply {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (hP xi3 : ℝ) (B1P B2P invFP : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3)
    (Φ : P → P → Fin 5 → ℝ) (v2D : P → Vec3) (p : P) (i k : Fin 3) :
    contSpatialVelGrad3D μ hP xi3 B1P B2P invFP B1DerivP B2DerivP Φ v2D p i k =
      ∑ j : Fin 3, (∫ q, (∑ l : Fin 3,
        shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP (Φ p q) i l j * vel2DState v2D p q l) ∂μ) *
        invFP j k := rfl

private theorem shellVelParamGrad3D_col_castSucc (dx1P dx2P : Vec3) (d2xP : Fin 2 → Fin 2 → Vec3)
    (dv : Fin 2 → Vec3) (d2v : Fin 2 → Fin 2 → Vec3) (hP xi3 : ℝ) (i : Fin 3) (j2 : Fin 2) :
    shellVelParamGrad3D dx1P dx2P d2xP (dv 0) (dv 1) d2v hP xi3 i (Fin.castSucc j2) =
      dv j2 i + hP / 2 * xi3 * (matMulVec3 (shellAuxB1Deriv dx1P dx2P d2xP j2) (dv 0) i +
        matMulVec3 (shellAuxB1 dx1P dx2P) (d2v 0 j2) i +
        matMulVec3 (shellAuxB2Deriv dx1P dx2P d2xP j2) (dv 1) i +
        matMulVec3 (shellAuxB2 dx1P dx2P) (d2v 1 j2) i) := by fin_cases j2 <;> rfl

private theorem shellVelParamGrad3D_col_two (dx1P dx2P : Vec3) (d2xP : Fin 2 → Fin 2 → Vec3)
    (dv1 dv2 : Vec3) (d2v : Fin 2 → Fin 2 → Vec3) (hP xi3 : ℝ) (i : Fin 3) :
    shellVelParamGrad3D dx1P dx2P d2xP dv1 dv2 d2v hP xi3 i 2 =
      hP / 2 * shellNormalRateVec dx1P dx2P dv1 dv2 i := rfl

private theorem shellBeta3D_castSucc (hP xi3 : ℝ) (B1P B2P : Mat3)
    (B1DerivP B2DerivP : Fin 2 → Mat3) (ΦPQ : Fin 5 → ℝ) (i l : Fin 3) (j2 : Fin 2) :
    shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP ΦPQ i l (Fin.castSucc j2) =
      rkKernel1 ΦPQ j2 * (if i = l then 1 else 0) +
        (hP / 2) * xi3 * (B1P i l * rkKernel2 ΦPQ 0 j2 + B2P i l * rkKernel2 ΦPQ 1 j2 +
          B1DerivP j2 i l * rkKernel1 ΦPQ 0 + B2DerivP j2 i l * rkKernel1 ΦPQ 1) := by
  fin_cases j2 <;> rfl

/-- **Discrete Nonlocal Parametric Velocity Gradient Identity**: evaluating `shellVelParamGrad3D`
on `discParamDeriv1` and `discParamDeriv2` produces the exact `shellBeta3D` nodal sum. -/
theorem shellVelParamGrad3D_eq_sum_shellBeta3D {P : Type*} (s : Finset P) (area : P → ℝ)
    (Φ : P → P → Fin 5 → ℝ) (dx1P dx2P : Vec3) (d2xP : Fin 2 → Fin 2 → Vec3)
    (v2D : P → Vec3) (hP xi3 : ℝ) (p : P) (i j : Fin 3) :
    shellVelParamGrad3D dx1P dx2P d2xP
      (discParamDeriv1 s area Φ v2D 0 p) (discParamDeriv1 s area Φ v2D 1 p)
      (fun r j2 ↦ discParamDeriv2 s area Φ v2D r j2 p) hP xi3 i j =
      ∑ q ∈ s, area q * ∑ l : Fin 3,
        shellBeta3D hP xi3 (shellAuxB1 dx1P dx2P) (shellAuxB2 dx1P dx2P)
          (shellAuxB1Deriv dx1P dx2P d2xP) (shellAuxB2Deriv dx1P dx2P d2xP)
          (Φ p q) i l j * vel2DState v2D p q l := by
  have hdelta : ∀ (q : P) (r : Fin 2), (rkKernel1 (Φ p q) r * area q) * vel2DState v2D p q i =
      area q * ∑ l : Fin 3, (rkKernel1 (Φ p q) r * if i = l then 1 else 0) * vel2DState v2D p q l :=
    fun q r ↦ by simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]; ring
  have hin : ∀ j2 : Fin 2, shellVelParamGrad3D dx1P dx2P d2xP
      (discParamDeriv1 s area Φ v2D 0 p) (discParamDeriv1 s area Φ v2D 1 p)
      (fun r j' ↦ discParamDeriv2 s area Φ v2D r j' p) hP xi3 i (Fin.castSucc j2) =
      ∑ q ∈ s, area q * ∑ l : Fin 3,
        shellBeta3D hP xi3 (shellAuxB1 dx1P dx2P) (shellAuxB2 dx1P dx2P)
          (shellAuxB1Deriv dx1P dx2P d2xP) (shellAuxB2Deriv dx1P dx2P d2xP)
          (Φ p q) i l (Fin.castSucc j2) * vel2DState v2D p q l := fun j2 ↦ by
    rw [shellVelParamGrad3D_col_castSucc dx1P dx2P d2xP (fun r ↦ discParamDeriv1 s area Φ v2D r p)]
    simp only [matMulVec3_apply, discParamDeriv1_vec3_apply, discParamDeriv2_vec3_apply,
      shellBeta3D_castSucc]
    rw [Finset.sum_congr rfl fun q _ ↦ hdelta q j2]; simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_comm (s := Finset.univ) (t := s),
      Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_comm (s := Finset.univ) (t := s)]
    simp only [← Finset.sum_add_distrib]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  fin_cases j
  · exact hin 0
  · exact hin 1
  · simp only [Fin.reduceFinMk, shellVelParamGrad3D_col_two, shellNormalRateVec_def, PiLp.add_apply,
      matMulVec3_apply, discParamDeriv1_vec3_apply, shellBeta3D_two, Finset.mul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_comm (s := Finset.univ) (t := s),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- **Discrete Nonlocal Spatial Velocity Gradient Identity**: `shellSpatialVelGrad3D` evaluated on
discrete RK derivatives equals `discSpatialVelGrad3D`. -/
theorem shellSpatialVelGrad3D_eq_discSpatialVelGrad3D {P : Type*} (s : Finset P) (area : P → ℝ)
    (Φ : P → P → Fin 5 → ℝ) (dx1P dx2P : Vec3) (d2xP : Fin 2 → Fin 2 → Vec3)
    (v2D : P → Vec3) (hP xi3 : ℝ) (p : P) :
    shellSpatialVelGrad3D dx1P dx2P d2xP
      (discParamDeriv1 s area Φ v2D 0 p) (discParamDeriv1 s area Φ v2D 1 p)
      (fun r j2 ↦ discParamDeriv2 s area Φ v2D r j2 p) hP xi3 =
      discSpatialVelGrad3D s area hP xi3 (shellAuxB1 dx1P dx2P) (shellAuxB2 dx1P dx2P)
        (shellJacobian3D dx1P dx2P d2xP hP xi3)⁻¹
        (shellAuxB1Deriv dx1P dx2P d2xP) (shellAuxB2Deriv dx1P dx2P d2xP) Φ v2D p := by
  ext i k; rw [shellSpatialVelGrad3D_def, Matrix.mul_apply, discSpatialVelGrad3D_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [shellVelParamGrad3D_eq_sum_shellBeta3D]

/-- **Continuous Nonlocal Spatial Velocity Gradient Identity**: when the first- and second-order
kernel-weighted bond velocity states at `p` are `μ`-integrable, `shellSpatialVelGrad3D` evaluated on
`contRKDeriv1` and `contRKDeriv2` equals `contSpatialVelGrad3D`. -/
theorem shellSpatialVelGrad3D_eq_contSpatialVelGrad3D {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (Φ : P → P → Fin 5 → ℝ) (dx1P dx2P : Vec3) (d2xP : Fin 2 → Fin 2 → Vec3)
    (v2D : P → Vec3) (hP xi3 : ℝ) (p : P)
    (hint1 : ∀ r : Fin 2, Integrable (fun q ↦ rkKernel1 (Φ p q) r • bondDiffState v2D p q) μ)
    (hint2 : ∀ r j2 : Fin 2,
      Integrable (fun q ↦ rkKernel2 (Φ p q) r j2 • bondDiffState v2D p q) μ) :
    shellSpatialVelGrad3D dx1P dx2P d2xP
      (contRKDeriv1 μ Φ v2D 0 p) (contRKDeriv1 μ Φ v2D 1 p)
      (fun r j2 ↦ contRKDeriv2 μ Φ v2D r j2 p) hP xi3 =
      contSpatialVelGrad3D μ hP xi3 (shellAuxB1 dx1P dx2P) (shellAuxB2 dx1P dx2P)
        (shellJacobian3D dx1P dx2P d2xP hP xi3)⁻¹
        (shellAuxB1Deriv dx1P dx2P d2xP) (shellAuxB2Deriv dx1P dx2P d2xP) Φ v2D p := by
  let fBase : Fin 3 × Fin 5 → P → ℝ := fun m q ↦ Φ p q m.2 * vel2DState v2D p q m.1
  have hfBase : ∀ m : Fin 3 × Fin 5, Integrable (fBase m) μ := fun ⟨l, idx⟩ ↦ by
    fin_cases idx
    · rw [Fin.zero_eta]; simpa only [fBase, Function.comp_def, EuclideanSpace.coe_proj,
        PiLp.smul_apply, smul_eq_mul, bondDiffState_eq_vel2DState, rkKernel1_zero] using
        (EuclideanSpace.proj l (𝕜 := ℝ)).integrable_comp (hint1 0)
    · rw [Fin.mk_one]; simpa only [fBase, Function.comp_def, EuclideanSpace.coe_proj,
        PiLp.smul_apply, smul_eq_mul, bondDiffState_eq_vel2DState, rkKernel1_one] using
        (EuclideanSpace.proj l (𝕜 := ℝ)).integrable_comp (hint1 1)
    · simp only [Fin.reduceFinMk]; simpa only [fBase, Function.comp_def, EuclideanSpace.coe_proj,
        PiLp.smul_apply, smul_eq_mul, bondDiffState_eq_vel2DState, rkKernel2_zero_zero] using
        (EuclideanSpace.proj l (𝕜 := ℝ)).integrable_comp (hint2 0 0)
    · simp only [Fin.reduceFinMk]; simpa only [fBase, Function.comp_def, EuclideanSpace.coe_proj,
        PiLp.smul_apply, smul_eq_mul, bondDiffState_eq_vel2DState, rkKernel2_zero_one] using
        (EuclideanSpace.proj l (𝕜 := ℝ)).integrable_comp (hint2 0 1)
    · simp only [Fin.reduceFinMk]; simpa only [fBase, Function.comp_def, EuclideanSpace.coe_proj,
        PiLp.smul_apply, smul_eq_mul, bondDiffState_eq_vel2DState, rkKernel2_one_one] using
        (EuclideanSpace.proj l (𝕜 := ℝ)).integrable_comp (hint2 1 1)
  have hc1_eq : ∀ (r : Fin 2) (l : Fin 3),
      contRKDeriv1 μ Φ v2D r p l = ∫ q, rkKernel1 (Φ p q) r * vel2DState v2D p q l ∂μ :=
    fun r l ↦ by
      rw [contRKDeriv1_def]
      simpa only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul,
        bondDiffState_eq_vel2DState] using
        ((EuclideanSpace.proj l (𝕜 := ℝ)).integral_comp_comm (hint1 r)).symm
  have hc2_eq : ∀ (r j2 : Fin 2) (l : Fin 3),
      contRKDeriv2 μ Φ v2D r j2 p l = ∫ q, rkKernel2 (Φ p q) r j2 * vel2DState v2D p q l ∂μ :=
    fun r j2 l ↦ by
      rw [contRKDeriv2_def]
      simpa only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul,
        bondDiffState_eq_vel2DState] using
        ((EuclideanSpace.proj l (𝕜 := ℝ)).integral_comp_comm (hint2 r j2)).symm
  ext i k; rw [shellSpatialVelGrad3D_def, Matrix.mul_apply, contSpatialVelGrad3D_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
  fin_cases j
  · change shellVelParamGrad3D _ _ _ _ _ _ _ _ i (Fin.castSucc 0) =
        ∫ q, ∑ l, shellBeta3D _ _ _ _ _ _ _ _ _ (Fin.castSucc 0) * _ ∂μ
    rw [shellVelParamGrad3D_col_castSucc dx1P dx2P d2xP (fun r ↦ contRKDeriv1 μ Φ v2D r p)]
    have hexp : (fun q ↦ ∑ l : Fin 3, shellBeta3D hP xi3 (shellAuxB1 dx1P dx2P)
        (shellAuxB2 dx1P dx2P) (shellAuxB1Deriv dx1P dx2P d2xP) (shellAuxB2Deriv dx1P dx2P d2xP)
        (Φ p q) i l (Fin.castSucc 0) * vel2DState v2D p q l) = fun q ↦ ∑ m : Fin 3 × Fin 5,
        (match m.2 with
          | 0 => (if i = m.1 then 1 else 0) + hP / 2 * xi3 * shellAuxB1Deriv dx1P dx2P d2xP 0 i m.1
          | 1 => hP / 2 * xi3 * shellAuxB2Deriv dx1P dx2P d2xP 0 i m.1
          | 2 => hP / 2 * xi3 * shellAuxB1 dx1P dx2P i m.1
          | 3 => hP / 2 * xi3 * shellAuxB2 dx1P dx2P i m.1 | 4 => 0) * fBase m q :=
      funext fun q ↦ by
        simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.isValue, Fin.castSucc_zero,
          shellBeta3D_zero, rkKernel1_zero, rkKernel1_one, rkKernel2_zero_zero, rkKernel2_one_zero,
          fBase]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, integral_sum_const_mul _ hfBase]
    simp only [matMulVec3_apply, hc1_eq, hc2_eq, rkKernel1_zero, rkKernel1_one,
      rkKernel2_zero_zero, rkKernel2_one_zero, Fintype.sum_prod_type, Fin.sum_univ_five,
      Fin.sum_univ_three, Fin.isValue, fBase]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
  · change shellVelParamGrad3D _ _ _ _ _ _ _ _ i (Fin.castSucc 1) =
        ∫ q, ∑ l, shellBeta3D _ _ _ _ _ _ _ _ _ (Fin.castSucc 1) * _ ∂μ
    rw [shellVelParamGrad3D_col_castSucc dx1P dx2P d2xP (fun r ↦ contRKDeriv1 μ Φ v2D r p)]
    have hexp : (fun q ↦ ∑ l : Fin 3, shellBeta3D hP xi3 (shellAuxB1 dx1P dx2P)
        (shellAuxB2 dx1P dx2P) (shellAuxB1Deriv dx1P dx2P d2xP) (shellAuxB2Deriv dx1P dx2P d2xP)
        (Φ p q) i l (Fin.castSucc 1) * vel2DState v2D p q l) = fun q ↦ ∑ m : Fin 3 × Fin 5,
        (match m.2 with
          | 0 => hP / 2 * xi3 * shellAuxB1Deriv dx1P dx2P d2xP 1 i m.1
          | 1 => (if i = m.1 then 1 else 0) + hP / 2 * xi3 * shellAuxB2Deriv dx1P dx2P d2xP 1 i m.1
          | 2 => 0 | 3 => hP / 2 * xi3 * shellAuxB1 dx1P dx2P i m.1
          | 4 => hP / 2 * xi3 * shellAuxB2 dx1P dx2P i m.1) * fBase m q := funext fun q ↦ by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.isValue, Fin.castSucc_one,
        shellBeta3D_one, rkKernel1_zero, rkKernel1_one, rkKernel2_zero_one, rkKernel2_one_one,
        fBase]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, integral_sum_const_mul _ hfBase]
    simp only [matMulVec3_apply, hc1_eq, hc2_eq, rkKernel1_zero, rkKernel1_one,
      rkKernel2_zero_one, rkKernel2_one_one, Fintype.sum_prod_type, Fin.sum_univ_five,
      Fin.sum_univ_three, Fin.isValue, fBase]
    fin_cases i <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        ring
  · simp only [Fin.reduceFinMk, shellVelParamGrad3D_col_two]
    have hexp : (fun q ↦ ∑ l : Fin 3, shellBeta3D hP xi3 (shellAuxB1 dx1P dx2P)
        (shellAuxB2 dx1P dx2P) (shellAuxB1Deriv dx1P dx2P d2xP) (shellAuxB2Deriv dx1P dx2P d2xP)
        (Φ p q) i l 2 * vel2DState v2D p q l) = fun q ↦ ∑ m : Fin 3 × Fin 5,
        (match m.2 with
          | 0 => hP / 2 * shellAuxB1 dx1P dx2P i m.1 | 1 => hP / 2 * shellAuxB2 dx1P dx2P i m.1
          | 2 => 0 | 3 => 0 | 4 => 0) * fBase m q := funext fun q ↦ by
      simp only [Fintype.sum_prod_type, Fin.sum_univ_five, Fin.isValue, shellBeta3D_two,
        rkKernel1_zero, rkKernel1_one, fBase]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, integral_sum_const_mul _ hfBase]
    simp only [shellNormalRateVec_def, PiLp.add_apply, matMulVec3_apply, hc1_eq, rkKernel1_zero,
      rkKernel1_one, Fintype.sum_prod_type, Fin.sum_univ_five, Fin.sum_univ_three, Fin.isValue,
      fBase]; ring

/-- Auxiliary second-order director-rate coupling matrix
$\gamma^{\mathrm{3D}}_{ik\langle\mathrm{P}-\mathrm{S}\rangle}$. -/
noncomputable def shellGamma3D (hP xi3 : ℝ) (B1P B2P : Mat3) (ΦPS : Fin 5 → ℝ) : Mat3 :=
  Matrix.of fun i k ↦ (hP / 2) * xi3 * (B1P i k * rkKernel1 ΦPS 0 + B2P i k * rkKernel1 ΦPS 1)
theorem shellGamma3D_def (hP xi3 : ℝ) (B1P B2P : Mat3) (ΦPS : Fin 5 → ℝ) :
    shellGamma3D hP xi3 B1P B2P ΦPS = Matrix.of fun i k ↦
      (hP / 2) * xi3 * (B1P i k * rkKernel1 ΦPS 0 + B2P i k * rkKernel1 ΦPS 1) := rfl
@[simp, grind =] theorem shellGamma3D_apply (hP xi3 : ℝ) (B1P B2P : Mat3) (ΦPS : Fin 5 → ℝ)
    (i k : Fin 3) : shellGamma3D hP xi3 B1P B2P ΦPS i k =
      (hP / 2) * xi3 * (B1P i k * rkKernel1 ΦPS 0 + B2P i k * rkKernel1 ΦPS 1) := rfl

/-- Discrete identity $\frac{h_{(\mathrm{P})}}{2}\xi_3\,\dot{\mathbf{n}}_{(\mathrm{P})} =
\sum_{\mathrm{S} \in s} A_{(\mathrm{S})}\,\boldsymbol\gamma^{\mathrm{3D}}_{\langle\mathrm{P}-
\mathrm{S}\rangle}\mathbf{v}^{\mathrm{2D}}_{\langle\mathrm{P}-\mathrm{S}\rangle}$. -/
theorem smul_shellNormalRateVec_eq_sum_shellGamma3D {P : Type*} (s : Finset P) (area : P → ℝ)
    (Φ : P → P → Fin 5 → ℝ) (dx1P dx2P : Vec3) (v2D : P → Vec3) (hP xi3 : ℝ) (p : P) :
    (hP / 2 * xi3) • shellNormalRateVec dx1P dx2P
      (discParamDeriv1 s area Φ v2D 0 p) (discParamDeriv1 s area Φ v2D 1 p) =
      ∑ r ∈ s, area r • matMulVec3
        (shellGamma3D hP xi3 (shellAuxB1 dx1P dx2P) (shellAuxB2 dx1P dx2P) (Φ p r))
        (vel2DState v2D p r) := by
  ext i; rw [sum_vec3_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, shellNormalRateVec_def, PiLp.add_apply, matMulVec3_apply,
    discParamDeriv1_vec3_apply, shellGamma3D_apply, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_comm (s := Finset.univ) (t := s),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuous identity $\frac{h_{(\mathrm{P})}}{2}\xi_3\,\dot{\mathbf{n}}_{(\mathrm{P})} =
\int \boldsymbol\gamma^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{S}\rangle}
\mathbf{v}^{\mathrm{2D}}_{\langle\mathrm{P}-\mathrm{S}\rangle}\,\mathrm{dS}$. -/
theorem smul_shellNormalRateVec_eq_integral_shellGamma3D {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (Φ : P → P → Fin 5 → ℝ) (dx1P dx2P : Vec3) (v2D : P → Vec3)
    (hP xi3 : ℝ) (p : P)
    (hint0 : Integrable (fun r ↦ rkKernel1 (Φ p r) 0 • bondDiffState v2D p r) μ)
    (hint1 : Integrable (fun r ↦ rkKernel1 (Φ p r) 1 • bondDiffState v2D p r) μ) :
    (hP / 2 * xi3) • shellNormalRateVec dx1P dx2P
      (contRKDeriv1 μ Φ v2D 0 p) (contRKDeriv1 μ Φ v2D 1 p) =
      ∫ r, matMulVec3
        (shellGamma3D hP xi3 (shellAuxB1 dx1P dx2P) (shellAuxB2 dx1P dx2P) (Φ p r))
        (vel2DState v2D p r) ∂μ := by
  have hrew : ∀ r : P,
      matMulVec3 (shellGamma3D hP xi3 (shellAuxB1 dx1P dx2P) (shellAuxB2 dx1P dx2P) (Φ p r))
        (vel2DState v2D p r) =
      vec3CLM ((hP / 2 * xi3) • shellAuxB1 dx1P dx2P)
        (rkKernel1 (Φ p r) 0 • bondDiffState v2D p r) +
      vec3CLM ((hP / 2 * xi3) • shellAuxB2 dx1P dx2P)
        (rkKernel1 (Φ p r) 1 • bondDiffState v2D p r) := fun r ↦ by
    ext i
    simp only [vec3CLM_apply, matMulVec3_apply, shellGamma3D_apply, PiLp.add_apply,
      Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul, bondDiffState_eq_vel2DState,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrew]
  have hi0 := (vec3CLM ((hP / 2 * xi3) • shellAuxB1 dx1P dx2P)).integrable_comp hint0
  have hi1 := (vec3CLM ((hP / 2 * xi3) • shellAuxB2 dx1P dx2P)).integrable_comp hint1
  rw [integral_add hi0 hi1]
  have hc0 := (vec3CLM ((hP / 2 * xi3) • shellAuxB1 dx1P dx2P)).integral_comp_comm hint0
  have hc1 := (vec3CLM ((hP / 2 * xi3) • shellAuxB2 dx1P dx2P)).integral_comp_comm hint1
  rw [hc0, hc1, vec3CLM_apply, vec3CLM_apply, ← contRKDeriv1_def, ← contRKDeriv1_def,
    shellNormalRateVec_def, smul_add, matMulVec3_smul_left, matMulVec3_smul_left]

/-! ### 2. Bond-stabilized 3D velocity gradient, 3D bond states, and sign-slip analysis -/

/-- Bond-stabilized 3D spatial velocity gradient tensor (Eq. `\label{eqn:bondL}`). -/
noncomputable def bondStabilizedVelGrad (gradVP gradVQ : Mat3) (x3DPQ v3DPQ : Vec3) : Mat3 :=
  (1 / 2 : ℝ) • (gradVP + gradVQ) +
    (‖x3DPQ‖ ^ 2)⁻¹ •
      outer3 (v3DPQ - matMulVec3 ((1 / 2 : ℝ) • (gradVP + gradVQ)) x3DPQ) x3DPQ
theorem bondStabilizedVelGrad_def (gradVP gradVQ : Mat3) (x3DPQ v3DPQ : Vec3) :
    bondStabilizedVelGrad gradVP gradVQ x3DPQ v3DPQ =
      (1 / 2 : ℝ) • (gradVP + gradVQ) + (‖x3DPQ‖ ^ 2)⁻¹ •
        outer3 (v3DPQ - matMulVec3 ((1 / 2 : ℝ) • (gradVP + gradVQ)) x3DPQ) x3DPQ := rfl

/-- Decomposed form of `bondStabilizedVelGrad` separating secant and orthogonal-plane terms. -/
theorem bondStabilizedVelGrad_eq_decomp (gradVP gradVQ : Mat3) (x3DPQ v3DPQ : Vec3) :
    bondStabilizedVelGrad gradVP gradVQ x3DPQ v3DPQ =
      (‖x3DPQ‖ ^ 2)⁻¹ • outer3 v3DPQ x3DPQ +
        ((1 / 2 : ℝ) • (gradVP + gradVQ)) * (1 - (‖x3DPQ‖ ^ 2)⁻¹ • outer3 x3DPQ x3DPQ) := by
  ext i j
  simp only [bondStabilizedVelGrad_def, Matrix.add_apply, Matrix.smul_apply, outer3_apply,
    PiLp.sub_apply, matMulVec3_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul, Fin.sum_univ_three, Fin.isValue]
  fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      ring

/-- **Secant Projection Identity**: for `x3DPQ ≠ 0`, `bondStabilizedVelGrad` maps `x3DPQ` to
`v3DPQ`. -/
theorem matMulVec3_bondStabilizedVelGrad_self (gradVP gradVQ : Mat3) {x3DPQ : Vec3}
    (hx : x3DPQ ≠ 0) (v3DPQ : Vec3) :
    matMulVec3 (bondStabilizedVelGrad gradVP gradVQ x3DPQ v3DPQ) x3DPQ = v3DPQ := by
  have hnorm_sq : ‖x3DPQ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [bondStabilizedVelGrad_def, matMulVec3_add_left, matMulVec3_smul_left (‖x3DPQ‖ ^ 2)⁻¹,
    matMulVec3_outer3, real_inner_self_eq_norm_sq, smul_smul, inv_mul_cancel₀ hnorm_sq, one_smul,
    add_sub_cancel]

/-- **Zero-Energy Mode Suppression**: if `x3DPQ ≠ 0` and `bondStabilizedVelGrad = 0`, then
`v3DPQ = 0`. -/
theorem eq_zero_of_bondStabilizedVelGrad_eq_zero {gradVP gradVQ : Mat3} {x3DPQ v3DPQ : Vec3}
    (hx : x3DPQ ≠ 0) (hzero : bondStabilizedVelGrad gradVP gradVQ x3DPQ v3DPQ = 0) :
    v3DPQ = 0 := by
  rw [← matMulVec3_bondStabilizedVelGrad_self gradVP gradVQ hx v3DPQ, hzero, matMulVec3_zero_left]

/-- **Affine Velocity Exactness**: for uniform `L₀` and `v3DPQ = matMulVec3 L₀ x3DPQ`,
`bondStabilizedVelGrad` reproduces `L₀`. -/
@[simp, grind =] theorem bondStabilizedVelGrad_affine (L₀ : Mat3) (x3DPQ : Vec3) :
    bondStabilizedVelGrad L₀ L₀ x3DPQ (matMulVec3 L₀ x3DPQ) = L₀ := by
  have havg : (1 / 2 : ℝ) • (L₀ + L₀) = L₀ := by
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  rw [bondStabilizedVelGrad_def, havg, sub_self, outer3_zero_left, smul_zero, add_zero]

/-- **Bond-Reversal Symmetry**: swapping endpoints and negating bond vectors preserves
`bondStabilizedVelGrad`. -/
theorem bondStabilizedVelGrad_swap (gradVP gradVQ : Mat3) (x3DPQ v3DPQ : Vec3) :
    bondStabilizedVelGrad gradVQ gradVP (-x3DPQ) (-v3DPQ) =
      bondStabilizedVelGrad gradVP gradVQ x3DPQ v3DPQ := by
  ext i j
  simp only [bondStabilizedVelGrad_def, norm_neg, Matrix.add_apply, Matrix.smul_apply, outer3_apply,
    PiLp.sub_apply, PiLp.neg_apply, matMulVec3_apply, smul_eq_mul, Fin.sum_univ_three]; ring

/-- Three-dimensional relative bond position vector. -/
noncomputable def bondPos3D {P : Type*} (x2D : P → Vec3) (h : P → ℝ) (xi3 : ℝ) (n : P → Vec3)
    (p q : P) : Vec3 :=
  shellPos3D (x2D q) (h q) xi3 (n q) - shellPos3D (x2D p) (h p) xi3 (n p)
theorem bondPos3D_def {P : Type*} (x2D : P → Vec3) (h : P → ℝ) (xi3 : ℝ) (n : P → Vec3)
    (p q : P) : bondPos3D x2D h xi3 n p q =
      shellPos3D (x2D q) (h q) xi3 (n q) - shellPos3D (x2D p) (h p) xi3 (n p) := rfl

/-- Decomposition $\mathbf{x}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle} =
(\mathbf{x}^{\mathrm{2D}}_{(\mathrm{Q})} - \mathbf{x}^{\mathrm{2D}}_{(\mathrm{P})}) +
\frac{\xi_3}{2}(h_{(\mathrm{Q})}\mathbf{n}_{(\mathrm{Q})} -
h_{(\mathrm{P})}\mathbf{n}_{(\mathrm{P})})$ matching line 700. -/
theorem bondPos3D_eq {P : Type*} (x2D : P → Vec3) (h : P → ℝ) (xi3 : ℝ) (n : P → Vec3)
    (p q : P) : bondPos3D x2D h xi3 n p q =
      (x2D q - x2D p) + (xi3 / 2) • (h q • n q - h p • n p) := by
  ext i; simp only [bondPos3D_def, shellPos3D_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- Literal intermediate parenthesized expression of line 699 in `main.tex`. -/
noncomputable def bondPos3DLine699 {P : Type*} (x2D : P → Vec3) (h : P → ℝ) (xi3 : ℝ)
    (n : P → Vec3) (p q : P) : Vec3 :=
  (x2D q + (xi3 * (h q / 2)) • n q) - (x2D p - (xi3 * (h p / 2)) • n p)

/-- Literal intermediate parenthesized velocity expression of line 710 in `main.tex`. -/
noncomputable def bondVel3DLine710 {P : Type*} (v2D : P → Vec3) (h : P → ℝ) (xi3 : ℝ)
    (nDot : P → Vec3) (p q : P) : Vec3 :=
  (v2D q + (xi3 * (h q / 2)) • nDot q) - (v2D p - (xi3 * (h p / 2)) • nDot p)

/-- Exact difference `(xi3 * h p) • n p` between `bondPos3DLine699` and `bondPos3D`. -/
theorem bondPos3DLine699_sub_bondPos3D {P : Type*} (x2D : P → Vec3) (h : P → ℝ) (xi3 : ℝ)
    (n : P → Vec3) (p q : P) :
    bondPos3DLine699 x2D h xi3 n p q - bondPos3D x2D h xi3 n p q = (xi3 * h p) • n p := by
  ext i; simp only [bondPos3DLine699, bondPos3D_def, shellPos3D_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Exact difference `(xi3 * h p) • nDot p` between `bondVel3DLine710` and the true 3D relative
velocity. -/
theorem bondVel3DLine710_sub {P : Type*} (v2D : P → Vec3) (h : P → ℝ) (xi3 : ℝ)
    (nDot : P → Vec3) (p q : P) :
    bondVel3DLine710 v2D h xi3 nDot p q -
      (shellVel3D (v2D q) (h q) xi3 (nDot q) - shellVel3D (v2D p) (h p) xi3 (nDot p)) =
      (xi3 * h p) • nDot p := by
  ext i; simp only [bondVel3DLine710, shellVel3D_apply, PiLp.sub_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]; ring

/-- For `0 < h p`, `cross3 dx1P dx2P ≠ 0`, and `xi3 ≠ 0`, `bondPos3DLine699 ≠ bondPos3D`. -/
theorem bondPos3DLine699_ne_bondPos3D {P : Type*} (x2D : P → Vec3) (h : P → ℝ) (xi3 : ℝ)
    (n : P → Vec3) {dx1P dx2P : Vec3} {p : P} (q : P)
    (hxi3 : xi3 ≠ 0) (hhp : 0 < h p) (hn : n p = shellNormalVec dx1P dx2P)
    (hc : cross3 dx1P dx2P ≠ 0) :
    bondPos3DLine699 x2D h xi3 n p q ≠ bondPos3D x2D h xi3 n p q := by
  intro heq; have hdiff := bondPos3DLine699_sub_bondPos3D x2D h xi3 n p q
  rw [heq, sub_self, hn] at hdiff; have hnorm := congrArg (‖·‖) hdiff.symm
  rw [norm_zero, norm_smul, norm_shellNormalVec hc, mul_one, Real.norm_eq_abs, abs_eq_zero] at hnorm
  exact mul_ne_zero hxi3 hhp.ne' hnorm

/-- Concrete witness at the outer Gauss--Legendre node `gaussLegendre3Node 2 = √(3/5)`:
`bondPos3DLine699 ≠ bondPos3D`. -/
theorem bondPos3DLine699_ne_bondPos3D_gaussNode :
    bondPos3DLine699 (fun _ : Fin 2 ↦ (0 : Vec3)) (fun _ ↦ 1) (gaussLegendre3Node 2)
      (fun _ ↦ shellNormalVec (vec3Mk 1 0 0) (vec3Mk 0 1 0)) 0 1 ≠
    bondPos3D (fun _ : Fin 2 ↦ (0 : Vec3)) (fun _ ↦ 1) (gaussLegendre3Node 2)
      (fun _ ↦ shellNormalVec (vec3Mk 1 0 0) (vec3Mk 0 1 0)) 0 1 := by
  refine bondPos3DLine699_ne_bondPos3D _ _ _ _ 1 ?_ one_pos rfl ?_
  · rw [gaussLegendre3Node_two]; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  · intro hc0; have h2 := congrArg (fun v : Vec3 ↦ v 2) hc0
    simp only [cross3_apply_two, vec3Mk_apply_zero, vec3Mk_apply_one, PiLp.zero_apply] at h2
    norm_num at h2

/-- Discrete 3D relative bond velocity state evaluated on discrete RK director rates. -/
noncomputable def bondVel3DDisc {P : Type*} (s : Finset P) (area h : P → ℝ) (xi3 : ℝ)
    (dx1 dx2 v2D : P → Vec3) (Φ : P → P → Fin 5 → ℝ) (p q : P) : Vec3 :=
  shellVel3D (v2D q) (h q) xi3 (shellNormalRateVec (dx1 q) (dx2 q)
    (discParamDeriv1 s area Φ v2D 0 q) (discParamDeriv1 s area Φ v2D 1 q)) -
  shellVel3D (v2D p) (h p) xi3 (shellNormalRateVec (dx1 p) (dx2 p)
    (discParamDeriv1 s area Φ v2D 0 p) (discParamDeriv1 s area Φ v2D 1 p))

/-- Expansion of `bondVel3DDisc` in terms of `vel2DState` and `shellGamma3D` (lines 711--712). -/
theorem bondVel3DDisc_eq_sum_shellGamma3D {P : Type*} (s : Finset P) (area h : P → ℝ) (xi3 : ℝ)
    (dx1 dx2 v2D : P → Vec3) (Φ : P → P → Fin 5 → ℝ) (p q : P) :
    bondVel3DDisc s area h xi3 dx1 dx2 v2D Φ p q = vel2DState v2D p q +
      ((∑ r ∈ s, area r • matMulVec3 (shellGamma3D (h q) xi3 (shellAuxB1 (dx1 q) (dx2 q))
          (shellAuxB2 (dx1 q) (dx2 q)) (Φ q r)) (vel2DState v2D q r)) -
        ∑ r ∈ s, area r • matMulVec3 (shellGamma3D (h p) xi3 (shellAuxB1 (dx1 p) (dx2 p))
          (shellAuxB2 (dx1 p) (dx2 p)) (Φ p r)) (vel2DState v2D p r)) := by
  rw [bondVel3DDisc, shellVel3D_def, shellVel3D_def,
    smul_shellNormalRateVec_eq_sum_shellGamma3D s area Φ (dx1 q) (dx2 q) v2D (h q) xi3 q,
    smul_shellNormalRateVec_eq_sum_shellGamma3D s area Φ (dx1 p) (dx2 p) v2D (h p) xi3 p,
    vel2DState_def]; abel

/-- Continuous 3D relative bond velocity state evaluated on continuous RK director rates. -/
noncomputable def bondVel3DCont {P : Type*} [MeasurableSpace P] (μ : Measure P) (h : P → ℝ)
    (xi3 : ℝ) (dx1 dx2 v2D : P → Vec3) (Φ : P → P → Fin 5 → ℝ) (p q : P) : Vec3 :=
  shellVel3D (v2D q) (h q) xi3 (shellNormalRateVec (dx1 q) (dx2 q)
    (contRKDeriv1 μ Φ v2D 0 q) (contRKDeriv1 μ Φ v2D 1 q)) -
  shellVel3D (v2D p) (h p) xi3 (shellNormalRateVec (dx1 p) (dx2 p)
    (contRKDeriv1 μ Φ v2D 0 p) (contRKDeriv1 μ Φ v2D 1 p))

/-- Expansion of `bondVel3DCont` in terms of `vel2DState` and `shellGamma3D`. -/
theorem bondVel3DCont_eq_integral_shellGamma3D {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (h : P → ℝ) (xi3 : ℝ) (dx1 dx2 v2D : P → Vec3) (Φ : P → P → Fin 5 → ℝ) (p q : P)
    (hq0 : Integrable (fun r ↦ rkKernel1 (Φ q r) 0 • bondDiffState v2D q r) μ)
    (hq1 : Integrable (fun r ↦ rkKernel1 (Φ q r) 1 • bondDiffState v2D q r) μ)
    (hp0 : Integrable (fun r ↦ rkKernel1 (Φ p r) 0 • bondDiffState v2D p r) μ)
    (hp1 : Integrable (fun r ↦ rkKernel1 (Φ p r) 1 • bondDiffState v2D p r) μ) :
    bondVel3DCont μ h xi3 dx1 dx2 v2D Φ p q = vel2DState v2D p q +
      ((∫ r, matMulVec3 (shellGamma3D (h q) xi3 (shellAuxB1 (dx1 q) (dx2 q))
          (shellAuxB2 (dx1 q) (dx2 q)) (Φ q r)) (vel2DState v2D q r) ∂μ) -
        ∫ r, matMulVec3 (shellGamma3D (h p) xi3 (shellAuxB1 (dx1 p) (dx2 p))
          (shellAuxB2 (dx1 p) (dx2 p)) (Φ p r)) (vel2DState v2D p r) ∂μ) := by
  rw [bondVel3DCont, shellVel3D_def, shellVel3D_def,
    smul_shellNormalRateVec_eq_integral_shellGamma3D μ Φ (dx1 q) (dx2 q) v2D (h q) xi3 q hq0 hq1,
    smul_shellNormalRateVec_eq_integral_shellGamma3D μ Φ (dx1 p) (dx2 p) v2D (h p) xi3 p hp0 hp1,
    vel2DState_def]; abel

/-! ### 3. Kirchhoff stress, Jacobi determinant rate, and auxiliary states -/

/-- Bond-associated Kirchhoff stress
$\boldsymbol\tau^{\mathrm{3D}} = J\,\boldsymbol\sigma^{\mathrm{3D}}$. -/
def kirchhoffStress (J : ℝ) (sigma : Mat3) : Mat3 := J • sigma
theorem kirchhoffStress_def (J : ℝ) (sigma : Mat3) : kirchhoffStress J sigma = J • sigma := rfl
@[simp, grind =] theorem kirchhoffStress_apply (J : ℝ) (sigma : Mat3) (i j : Fin 3) :
    kirchhoffStress J sigma i j = J * sigma i j := rfl

/-- Bond-associated Jacobian evolution rate $\dot{J} = J\,\mathrm{tr}(\mathbf{L})$. -/
def jacobianRate (J : ℝ) (L : Mat3) : ℝ := J * L.trace
theorem jacobianRate_def (J : ℝ) (L : Mat3) : jacobianRate J L = J * L.trace := rfl

/-- **Jacobi's Formula for 3D Deformation Gradients**: along any entrywise differentiable
$3 \times 3$ deformation-gradient history `F : ℝ → Mat3` with invertible `F t`, the determinant
$J(s) = \det \mathbf{F}(s)$ satisfies $\dot{J}(t) = J(t)\,\mathrm{tr}(\dot{\mathbf{F}}(t)
\mathbf{F}(t)^{-1})$. -/
theorem hasDerivAt_det_mat3 {F : ℝ → Mat3} {F' : Mat3} {t : ℝ}
    (hF : ∀ i j : Fin 3, HasDerivAt (fun s ↦ F s i j) (F' i j) t)
    (hunit : IsUnit (F t).det) :
    HasDerivAt (fun s ↦ (F s).det) (jacobianRate (F t).det (F' * (F t)⁻¹)) t := by
  have hdet_eq : (fun s ↦ (F s).det) = fun s ↦
      F s 0 0 * (F s 1 1 * F s 2 2 - F s 1 2 * F s 2 1) -
      F s 0 1 * (F s 1 0 * F s 2 2 - F s 1 2 * F s 2 0) +
      F s 0 2 * (F s 1 0 * F s 2 1 - F s 1 1 * F s 2 0) := by
    ext s; rw [Matrix.det_fin_three]; ring
  have hd0 := (hF 0 0).mul (((hF 1 1).mul (hF 2 2)).sub ((hF 1 2).mul (hF 2 1)))
  have hd1 := (hF 0 1).mul (((hF 1 0).mul (hF 2 2)).sub ((hF 1 2).mul (hF 2 0)))
  have hd2 := (hF 0 2).mul (((hF 1 0).mul (hF 2 1)).sub ((hF 1 1).mul (hF 2 0)))
  rw [hdet_eq]
  refine (((hd0.sub hd1).add hd2).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hinv : jacobianRate (F t).det (F' * (F t)⁻¹) = (F' * (F t).adjugate).trace := by
    rw [jacobianRate_def, Matrix.inv_def, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      ← mul_assoc, Ring.mul_inverse_cancel (F t).det hunit, one_mul]
  rw [hinv, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.adjugate_fin_three,
    Fin.isValue, of_apply, cons_val_zero, cons_val_one, cons_val, Pi.mul_apply, Pi.sub_apply]; ring

/-- Auxiliary bond vector state $\mathbf{a}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$
(Eq. `\label{eqn:ab}`). -/
noncomputable def bondAuxA (hP alphaPQ : ℝ) (tauPQ : Mat3) (x3DPQ : Vec3) : Vec3 :=
  ((hP / 2) * alphaPQ / ‖x3DPQ‖ ^ 2) • matMulVec3 tauPQ x3DPQ
theorem bondAuxA_def (hP alphaPQ : ℝ) (tauPQ : Mat3) (x3DPQ : Vec3) :
    bondAuxA hP alphaPQ tauPQ x3DPQ =
      ((hP / 2) * alphaPQ / ‖x3DPQ‖ ^ 2) • matMulVec3 tauPQ x3DPQ := rfl
@[simp, grind =] theorem bondAuxA_apply (hP alphaPQ : ℝ) (tauPQ : Mat3) (x3DPQ : Vec3) (i : Fin 3) :
    bondAuxA hP alphaPQ tauPQ x3DPQ i =
      ((hP / 2) * alphaPQ / ‖x3DPQ‖ ^ 2) * ∑ j : Fin 3, tauPQ i j * x3DPQ j := rfl

/-- Auxiliary bond tensor state $\mathbf{b}^{\mathrm{3D}}_{\langle\mathrm{P}-\mathrm{Q}\rangle}$
(Eq. `\label{eqn:ab}`). -/
noncomputable def bondAuxB (hP alphaPQ : ℝ) (tauPQ : Mat3) (x3DPQ : Vec3) : Mat3 :=
  ((hP / 4) * alphaPQ) • (tauPQ * (1 - (‖x3DPQ‖ ^ 2)⁻¹ • outer3 x3DPQ x3DPQ))
theorem bondAuxB_def (hP alphaPQ : ℝ) (tauPQ : Mat3) (x3DPQ : Vec3) :
    bondAuxB hP alphaPQ tauPQ x3DPQ =
      ((hP / 4) * alphaPQ) • (tauPQ * (1 - (‖x3DPQ‖ ^ 2)⁻¹ • outer3 x3DPQ x3DPQ)) := rfl
@[simp, grind =] theorem bondAuxB_apply (hP alphaPQ : ℝ) (tauPQ : Mat3) (x3DPQ : Vec3)
    (i k : Fin 3) : bondAuxB hP alphaPQ tauPQ x3DPQ i k = ((hP / 4) * alphaPQ) * ∑ j : Fin 3,
      tauPQ i j * ((1 : Mat3) j k - (‖x3DPQ‖ ^ 2)⁻¹ * (x3DPQ j * x3DPQ k)) := by
  simp only [bondAuxB_def, Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, outer3_apply,
    smul_eq_mul]

/-- Orthogonal bond annihilation: `bondAuxB` annihilates `x3DPQ` whenever `x3DPQ ≠ 0`. -/
theorem matMulVec3_bondAuxB_self (hP alphaPQ : ℝ) (tauPQ : Mat3) {x3DPQ : Vec3}
    (hx : x3DPQ ≠ 0) : matMulVec3 (bondAuxB hP alphaPQ tauPQ x3DPQ) x3DPQ = 0 := by
  have hnorm_sq : ‖x3DPQ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  rw [bondAuxB_def, matMulVec3_smul_left, matMulVec3_mul]
  have hproj : matMulVec3 (1 - (‖x3DPQ‖ ^ 2)⁻¹ • outer3 x3DPQ x3DPQ) x3DPQ = 0 := by
    have hsub : (1 : Mat3) - (‖x3DPQ‖ ^ 2)⁻¹ • outer3 x3DPQ x3DPQ =
        1 + (-(‖x3DPQ‖ ^ 2)⁻¹) • outer3 x3DPQ x3DPQ := by
      ext r s; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hsub, matMulVec3_add_left, matMulVec3_one, matMulVec3_smul_left, matMulVec3_outer3,
      real_inner_self_eq_norm_sq, smul_smul, neg_mul, inv_mul_cancel₀ hnorm_sq, neg_one_smul,
      add_neg_cancel]
  rw [hproj, matMulVec3_zero_right, smul_zero]

/-- **Fundamental Local Bond Strain-Power Decomposition**: the weighted bond stress power splits
into `⟪bondAuxA, v3DPQ⟫ + bondAuxB : gradVP + bondAuxB : gradVQ`. -/
theorem bond_strain_power_decomp (hP alphaPQ : ℝ) (tauPQ gradVP gradVQ : Mat3)
    (x3DPQ v3DPQ : Vec3) :
    (hP / 2) * alphaPQ * tensorColon tauPQ (bondStabilizedVelGrad gradVP gradVQ x3DPQ v3DPQ) =
      ⟪bondAuxA hP alphaPQ tauPQ x3DPQ, v3DPQ⟫_ℝ +
        tensorColon (bondAuxB hP alphaPQ tauPQ x3DPQ) gradVP +
        tensorColon (bondAuxB hP alphaPQ tauPQ x3DPQ) gradVQ := by
  rw [bondStabilizedVelGrad_eq_decomp, tensorColon_add_right, tensorColon_smul_right,
    tensorColon_outer3]
  have hsymm : (1 - (‖x3DPQ‖ ^ 2)⁻¹ • outer3 x3DPQ x3DPQ).IsSymm := by
    ext i j; simp only [transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      outer3_apply, eq_comm, mul_comm]
  have hadj : ∀ G : Mat3,
      tensorColon tauPQ (G * (1 - (‖x3DPQ‖ ^ 2)⁻¹ • outer3 x3DPQ x3DPQ)) =
        tensorColon (tauPQ * (1 - (‖x3DPQ‖ ^ 2)⁻¹ • outer3 x3DPQ x3DPQ)) G := fun G ↦ by
    rw [tensorColon_eq_trace_transpose_mul, tensorColon_eq_trace_transpose_mul, transpose_mul,
      hsymm.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (tauPQᵀ * G), ← Matrix.mul_assoc]
  rw [Matrix.smul_mul, tensorColon_smul_right, Matrix.add_mul, tensorColon_add_right,
    hadj gradVP, hadj gradVQ, bondAuxA_def, real_inner_smul_left, real_inner_comm _ v3DPQ,
    bondAuxB_def, tensorColon_smul_left, tensorColon_smul_left]; ring

/-! ### 4. Continuous measure-theoretic force state and Fubini power conjugacy -/

/-- Layer-resolved continuous internal force state at through-thickness coordinate `xi3`. -/
noncomputable def intForceStateLayerCont {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (aLayer : P → P → Vec3) (bLayer : P → P → Mat3) (invF : P → Mat3)
    (gammaLayer : P → P → Mat3) (betaLayer : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p q : P) : Vec3 :=
  WithLp.toLp 2 fun i ↦ aLayer p q i +
    (∑ k : Fin 3, (∫ r, (aLayer r p k - aLayer p r k) ∂μ) * gammaLayer p q k i) +
    (∑ l : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
      (∫ r, (bLayer p r l k + bLayer r p l k) ∂μ) * invF p j k * betaLayer p q l i j)

/-- Continuous internal peridynamic shell force state integrated through $\xi_3 \in [-1, 1]$. -/
noncomputable def intForceStateCont {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (a3D : ℝ → P → P → Vec3) (b3D : ℝ → P → P → Mat3) (invF : ℝ → P → Mat3)
    (gamma3D : ℝ → P → P → Mat3) (beta3D : ℝ → P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p q : P) : Vec3 :=
  WithLp.toLp 2 fun i ↦ ∫ xi3 in (-1 : ℝ)..1,
    intForceStateLayerCont μ (a3D xi3) (b3D xi3) (invF xi3) (gamma3D xi3) (beta3D xi3) p q i

/-- Rotational peridynamic shell force state $\mathbf{T}^{\mathrm{rot}}_{\langle\mathrm{P}-
\mathrm{Q}\rangle}$. -/
noncomputable def rotForceStateDisc {P : Type*} (rho2D h : P → ℝ) (nDDot : P → Vec3)
    (B1 B2 : P → Mat3) (Φ : P → P → Fin 5 → ℝ) (p q : P) : Vec3 :=
  WithLp.toLp 2 fun i ↦ (rho2D p * h p ^ 2 / 12) * ∑ k : Fin 3,
    nDDot p k * (B1 p k i * rkKernel1 (Φ p q) 0 + B2 p k i * rkKernel1 (Φ p q) 1)

/-- Continuous rotational peridynamic shell force state. -/
noncomputable abbrev rotForceStateCont {P : Type*} (rho2D h : P → ℝ) (nDDot : P → Vec3)
    (B1 B2 : P → Mat3) (Φ : P → P → Fin 5 → ℝ) (p q : P) : Vec3 :=
  rotForceStateDisc rho2D h nDDot B1 B2 Φ p q

@[simp, grind =] theorem rotForceStateDisc_apply {P : Type*} (rho2D h : P → ℝ) (nDDot : P → Vec3)
    (B1 B2 : P → Mat3) (Φ : P → P → Fin 5 → ℝ) (p q : P) (i : Fin 3) :
    rotForceStateDisc rho2D h nDDot B1 B2 Φ p q i = (rho2D p * h p ^ 2 / 12) * ∑ k : Fin 3,
      nDDot p k * (B1 p k i * rkKernel1 (Φ p q) 0 + B2 p k i * rkKernel1 (Φ p q) 1) := rfl

/-- Total continuous peridynamic shell force state $\mathbf{T} = \mathbf{T}^{\mathrm{int}} +
\mathbf{T}^{\mathrm{rot}}$. -/
noncomputable def totalForceStateCont {P : Type*} [MeasurableSpace P] (μ : Measure P)
    (a3D : ℝ → P → P → Vec3) (b3D : ℝ → P → P → Mat3) (invF : ℝ → P → Mat3)
    (gamma3D : ℝ → P → P → Mat3) (beta3D : ℝ → P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (rho2D h : P → ℝ) (nDDot : P → Vec3) (B1 B2 : P → Mat3) (Φ : P → P → Fin 5 → ℝ)
    (p q : P) : Vec3 :=
  totalForceState (intForceStateCont μ a3D b3D invF gamma3D beta3D)
    (rotForceStateCont rho2D h nDDot B1 B2 Φ) p q

private theorem layer_fubini_left {P ι : Type*} [MeasurableSpace P] {μ : Measure P} [Fintype ι]
    (F G : ι → P → P → ℝ) (hF : ∀ m p, Integrable (F m p) μ) (hG : ∀ m p, Integrable (G m p) μ) :
    ∫ p, ∫ q, (∑ m : ι, F m p q * ∫ r, G m p r ∂μ) ∂μ ∂μ =
      ∫ p, ∫ q, (∑ m : ι, (∫ r, F m p r ∂μ) * G m p q) ∂μ ∂μ := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  rw [integral_finsetSum Finset.univ fun m _ ↦ (hF m p).mul_const _,
    integral_finsetSum Finset.univ fun m _ ↦ (hG m p).const_mul _]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [integral_mul_const, integral_const_mul]

/-- **Fubini Identity for $\dot{\mathrm{U}}1$** (Eq. `\label{eqn:Udot1}`). -/
theorem udot1_layer_cont_eq {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    (aLayer : P → P → Vec3) (gammaLayer : P → P → Mat3) (v2D : P → Vec3)
    (ha : ∀ p, Integrable (aLayer p) μ) (ha_swap : ∀ p, Integrable (fun q ↦ aLayer q p) μ)
    (hgam : ∀ p, Integrable (fun r ↦ matMulVec3 (gammaLayer p r) (vel2DState v2D p r)) μ)
    (hu0 : Integrable (Function.uncurry fun p q ↦ ⟪aLayer p q, vel2DState v2D p q⟫_ℝ) (μ.prod μ))
    (huR : Integrable (Function.uncurry fun p q ↦
      ⟪aLayer p q, ∫ r, matMulVec3 (gammaLayer q r) (vel2DState v2D q r) ∂μ⟫_ℝ) (μ.prod μ))
    (huL : Integrable (Function.uncurry fun p q ↦
      ⟪aLayer p q, ∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ⟫_ℝ) (μ.prod μ))
    (huR' : Integrable (Function.uncurry fun p q ↦
      ⟪matMulVec3 (gammaLayer p q)ᵀ (∫ r, aLayer r p ∂μ), vel2DState v2D p q⟫_ℝ) (μ.prod μ))
    (huL' : Integrable (Function.uncurry fun p q ↦
      ⟪matMulVec3 (gammaLayer p q)ᵀ (∫ r, aLayer p r ∂μ), vel2DState v2D p q⟫_ℝ) (μ.prod μ)) :
    ∫ p, ∫ q, ⟪aLayer p q, vel2DState v2D p q +
        ((∫ r, matMulVec3 (gammaLayer q r) (vel2DState v2D q r) ∂μ) -
          ∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ)⟫_ℝ ∂μ ∂μ =
      ∫ p, ∫ q, ⟪WithLp.toLp 2 fun i ↦ aLayer p q i +
        ∑ k : Fin 3, (∫ r, (aLayer r p k - aLayer p r k) ∂μ) * gammaLayer p q k i,
        vel2DState v2D p q⟫_ℝ ∂μ ∂μ := by
  have hfiber : ∀ (A : P → P → Vec3) (hA : ∀ p, Integrable (A p) μ) (p : P),
      ∫ q, ⟪A p q, ∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ⟫_ℝ ∂μ =
        ∫ q, ⟪matMulVec3 (gammaLayer p q)ᵀ (∫ r, A p r ∂μ), vel2DState v2D p q⟫_ℝ ∂μ :=
    fun A hA p ↦ by
      have hlhs := (innerSL ℝ (∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ)
        |>.integral_comp_comm (hA p)).symm
      have hrhs := (innerSL ℝ (∫ r, A p r ∂μ)).integral_comp_comm (hgam p)
      simp only [innerSL_apply_apply] at hlhs hrhs
      have hcomm : (∫ x, ⟪∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ, A p x⟫_ℝ ∂μ) =
          ∫ x, ⟪A p x, ∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ⟫_ℝ ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
      have hmid : (∫ q, ⟪A p q, ∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ⟫_ℝ ∂μ) =
          ∫ q, ⟪∫ r, A p r ∂μ, matMulVec3 (gammaLayer p q) (vel2DState v2D p q)⟫_ℝ ∂μ :=
        hcomm.symm.trans (hlhs.symm.trans ((real_inner_comm _ _).trans hrhs.symm))
      rw [hmid]; refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
      rw [inner_matMulVec3_left, transpose_transpose]
  have hpt : ∀ p q,
      ⟪aLayer p q, vel2DState v2D p q +
          ((∫ r, matMulVec3 (gammaLayer q r) (vel2DState v2D q r) ∂μ) -
            ∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ)⟫_ℝ =
        ⟪aLayer p q, vel2DState v2D p q⟫_ℝ +
          (⟪aLayer p q, ∫ r, matMulVec3 (gammaLayer q r) (vel2DState v2D q r) ∂μ⟫_ℝ -
            ⟪aLayer p q, ∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ⟫_ℝ) :=
    fun p q ↦ by rw [inner_add_right, inner_sub_right]
  simp_rw [hpt]
  have huRL : Integrable (Function.uncurry fun p q ↦
      ⟪aLayer p q, ∫ r, matMulVec3 (gammaLayer q r) (vel2DState v2D q r) ∂μ⟫_ℝ -
        ⟪aLayer p q, ∫ r, matMulVec3 (gammaLayer p r) (vel2DState v2D p r) ∂μ⟫_ℝ) (μ.prod μ) :=
    huR.sub huL
  have huRL' : Integrable (Function.uncurry fun p q ↦
      ⟪matMulVec3 (gammaLayer p q)ᵀ (∫ r, aLayer r p ∂μ), vel2DState v2D p q⟫_ℝ -
        ⟪matMulVec3 (gammaLayer p q)ᵀ (∫ r, aLayer p r ∂μ), vel2DState v2D p q⟫_ℝ) (μ.prod μ) :=
    huR'.sub huL'
  rw [double_integral_add hu0 huRL, double_integral_sub huR huL, integral_integral_swap huR]
  simp_rw [hfiber (fun p q ↦ aLayer q p) ha_swap, hfiber aLayer ha]
  rw [← double_integral_sub huR' huL', ← double_integral_add hu0 huRL']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  have hsub_int : ∀ k : Fin 3, (∫ r, aLayer r p ∂μ) k - (∫ r, aLayer p r ∂μ) k =
      ∫ r, (aLayer r p k - aLayer p r k) ∂μ := fun k ↦ by
    have h1 := ((EuclideanSpace.proj k (𝕜 := ℝ)).integral_comp_comm (ha_swap p)).symm
    have h2 := ((EuclideanSpace.proj k (𝕜 := ℝ)).integral_comp_comm (ha p)).symm
    have hi1 := (EuclideanSpace.proj k (𝕜 := ℝ)).integrable_comp (ha_swap p)
    have hi2 := (EuclideanSpace.proj k (𝕜 := ℝ)).integrable_comp (ha p)
    simp only [EuclideanSpace.coe_proj] at h1 h2 hi1 hi2; rw [h1, h2, ← integral_sub hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  simp only [inner_vec3_eq_sum, matMulVec3_apply, transpose_apply, ← hsub_int, Fin.sum_univ_three]
  ring

/-- **Fubini Identity for $\dot{\mathrm{U}}2$** (Eq. `\label{eqn:Udot2}`). -/
theorem udot2_layer_cont_eq {P : Type*} [MeasurableSpace P] {μ : Measure P}
    (bLayer : P → P → Mat3) (invF : P → Mat3)
    (betaLayer : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ) (v2D : P → Vec3)
    (hb : ∀ l k p, Integrable (fun q ↦ bLayer p q l k) μ)
    (hbeta : ∀ l k j p, Integrable
      (fun r ↦ (∑ i : Fin 3, betaLayer p r l i j * vel2DState v2D p r i) * invF p j k) μ) :
    ∫ p, ∫ q, tensorColon (bLayer p q) (Matrix.of fun l k ↦ ∑ j : Fin 3,
        (∫ r, (∑ i : Fin 3, betaLayer p r l i j * vel2DState v2D p r i) ∂μ) * invF p j k) ∂μ ∂μ =
      ∫ p, ∫ q, ⟪WithLp.toLp 2 fun i ↦ ∑ l : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
        (∫ r, bLayer p r l k ∂μ) * invF p j k * betaLayer p q l i j,
        vel2DState v2D p q⟫_ℝ ∂μ ∂μ := by
  have hpt : ∀ p q,
      tensorColon (bLayer p q) (Matrix.of fun l k ↦ ∑ j : Fin 3,
          (∫ r, (∑ i : Fin 3, betaLayer p r l i j * vel2DState v2D p r i) ∂μ) * invF p j k) =
        ∑ m : Fin 3 × Fin 3 × Fin 3, bLayer p q m.1 m.2.1 *
          ∫ r, (∑ i : Fin 3, betaLayer p r m.1 i m.2.2 * vel2DState v2D p r i) *
            invF p m.2.2 m.2.1 ∂μ := fun p q ↦ by
    simp only [tensorColon_def, of_apply, Fintype.sum_prod_type, Finset.mul_sum, integral_mul_const]
  simp_rw [hpt]
  rw [layer_fubini_left (fun (m : Fin 3 × Fin 3 × Fin 3) p q ↦ bLayer p q m.1 m.2.1)
    (fun (m : Fin 3 × Fin 3 × Fin 3) p r ↦
      (∑ i : Fin 3, betaLayer p r m.1 i m.2.2 * vel2DState v2D p r i) * invF p m.2.2 m.2.1)
    (fun m p ↦ hb m.1 m.2.1 p) (fun m p ↦ hbeta m.1 m.2.1 m.2.2 p)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  simp only [inner_vec3_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_three]; ring

/-- **Fubini Identity for $\dot{\mathrm{U}}3$** (Eq. `\label{eqn:Udot3}`). -/
theorem udot3_layer_cont_eq {P : Type*} [MeasurableSpace P] {μ : Measure P} [SFinite μ]
    (bLayer : P → P → Mat3) (invF : P → Mat3)
    (betaLayer : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ) (v2D : P → Vec3)
    (hb_swap : ∀ l k p, Integrable (fun q ↦ bLayer q p l k) μ)
    (hbeta : ∀ l k j p, Integrable
      (fun r ↦ (∑ i : Fin 3, betaLayer p r l i j * vel2DState v2D p r i) * invF p j k) μ)
    (hswap : Integrable (Function.uncurry fun p q ↦
      tensorColon (bLayer p q) (Matrix.of fun l k ↦ ∑ j : Fin 3,
        (∫ r, (∑ i : Fin 3, betaLayer q r l i j * vel2DState v2D q r i) ∂μ) * invF q j k))
      (μ.prod μ)) :
    ∫ p, ∫ q, tensorColon (bLayer p q) (Matrix.of fun l k ↦ ∑ j : Fin 3,
        (∫ r, (∑ i : Fin 3, betaLayer q r l i j * vel2DState v2D q r i) ∂μ) * invF q j k) ∂μ ∂μ =
      ∫ p, ∫ q, ⟪WithLp.toLp 2 fun i ↦ ∑ l : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
        (∫ r, bLayer r p l k ∂μ) * invF p j k * betaLayer p q l i j,
        vel2DState v2D p q⟫_ℝ ∂μ ∂μ := by
  rw [integral_integral_swap hswap]
  exact udot2_layer_cont_eq (fun p q ↦ bLayer q p) invF betaLayer v2D hb_swap hbeta

/-- **Continuous Rotational Kinetic Power Identity** (Eq. `\label{eqn:rot_energy}`). -/
theorem rotKineticPower2D_eq_integral_rotForceStateCont {P : Type*} [MeasurableSpace P]
    (μ : Measure P) (rho2D h : P → ℝ) (dx1 dx2 nDDot v2D : P → Vec3)
    (Φ : P → P → Fin 5 → ℝ)
    (hint0 : ∀ p, Integrable (fun q ↦ rkKernel1 (Φ p q) 0 • bondDiffState v2D p q) μ)
    (hint1 : ∀ p, Integrable (fun q ↦ rkKernel1 (Φ p q) 1 • bondDiffState v2D p q) μ) :
    rotKineticPower2D μ rho2D h nDDot
      (fun p ↦ shellNormalRateVec (dx1 p) (dx2 p)
        (contRKDeriv1 μ Φ v2D 0 p) (contRKDeriv1 μ Φ v2D 1 p)) =
      ∫ p, ∫ q, ⟪rotForceStateCont rho2D h nDDot
        (fun p ↦ shellAuxB1 (dx1 p) (dx2 p)) (fun p ↦ shellAuxB2 (dx1 p) (dx2 p))
        Φ p q, vel2DState v2D p q⟫_ℝ ∂μ ∂μ := by
  rw [rotKineticPower2D_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  have hc_int : ∀ m : Fin 3 × Fin 2,
      Integrable (fun q ↦ rkKernel1 (Φ p q) m.2 * vel2DState v2D p q m.1) μ := fun ⟨i, r⟩ ↦ by
    have hi := if hr : r = 0 then hr ▸ hint0 p else (Fin.eq_one_of_ne_zero r hr) ▸ hint1 p
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul,
      bondDiffState_eq_vel2DState] using (EuclideanSpace.proj i (𝕜 := ℝ)).integrable_comp hi
  have hc_eq : ∀ (r : Fin 2) (i : Fin 3),
      contRKDeriv1 μ Φ v2D r p i = ∫ q, rkKernel1 (Φ p q) r * vel2DState v2D p q i ∂μ :=
    fun r i ↦ by
      have hi := if hr : r = 0 then hr ▸ hint0 p else (Fin.eq_one_of_ne_zero r hr) ▸ hint1 p
      rw [contRKDeriv1_def]
      simpa only [Function.comp_def, EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul,
        bondDiffState_eq_vel2DState] using
        ((EuclideanSpace.proj i (𝕜 := ℝ)).integral_comp_comm hi).symm
  have hrhs_rew : (fun q ↦ ⟪rotForceStateCont rho2D h nDDot
        (fun p ↦ shellAuxB1 (dx1 p) (dx2 p)) (fun p ↦ shellAuxB2 (dx1 p) (dx2 p))
        Φ p q, vel2DState v2D p q⟫_ℝ) = fun q ↦ ∑ m : Fin 3 × Fin 2,
      (rho2D p * h p ^ 2 / 12 * ∑ k : Fin 3, nDDot p k *
        (if m.2 = 0 then shellAuxB1 (dx1 p) (dx2 p) k m.1 else shellAuxB2 (dx1 p) (dx2 p) k m.1)) *
        (rkKernel1 (Φ p q) m.2 * vel2DState v2D p q m.1) := funext fun q ↦ by
    simp only [inner_vec3_eq_sum, rotForceStateCont, rotForceStateDisc_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, Fin.sum_univ_three]; ring
  rw [hrhs_rew, integral_sum_const_mul _ hc_int]
  simp only [inner_vec3_eq_sum, shellNormalRateVec_def, PiLp.add_apply, matMulVec3_apply, hc_eq,
    Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Fin.isValue, ↓reduceIte,
    Fin.reduceEq]; ring

/-- **Continuous Power Conjugacy** (Eq. `\label{eqn:force}`): integrating layer-level internal
power over $\xi_3 \in [-1, 1]$ and adding rotational kinetic power equals the double integral of
`totalForceStateCont` paired with `vel2DState`. -/
theorem totalForceStateCont_power_conjugacy {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [SFinite μ] (a3D : ℝ → P → P → Vec3) (b3D : ℝ → P → P → Mat3) (invF : ℝ → P → Mat3)
    (gamma3D : ℝ → P → P → Mat3) (beta3D : ℝ → P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (rho2D h : P → ℝ) (dx1 dx2 nDDot v2D : P → Vec3) (Φ : P → P → Fin 5 → ℝ)
    {UDotCont : ℝ}
    (hUDot : UDotCont = ∫ xi3 in (-1 : ℝ)..1, ∫ p, ∫ q,
      ⟪intForceStateLayerCont μ (a3D xi3) (b3D xi3) (invF xi3) (gamma3D xi3) (beta3D xi3) p q,
        vel2DState v2D p q⟫_ℝ ∂μ ∂μ)
    (hswap_p : Integrable (Function.uncurry fun xi3 p ↦ ∫ q,
      ⟪intForceStateLayerCont μ (a3D xi3) (b3D xi3) (invF xi3) (gamma3D xi3) (beta3D xi3) p q,
        vel2DState v2D p q⟫_ℝ ∂μ) ((volume.restrict (Set.uIoc (-1 : ℝ) 1)).prod μ))
    (hswap_q : ∀ p, Integrable (Function.uncurry fun xi3 q ↦
      ⟪intForceStateLayerCont μ (a3D xi3) (b3D xi3) (invF xi3) (gamma3D xi3) (beta3D xi3) p q,
        vel2DState v2D p q⟫_ℝ) ((volume.restrict (Set.uIoc (-1 : ℝ) 1)).prod μ))
    (hivl : ∀ p q i, IntervalIntegrable
      (fun xi3 ↦ intForceStateLayerCont μ (a3D xi3) (b3D xi3) (invF xi3)
        (gamma3D xi3) (beta3D xi3) p q i) volume (-1) 1)
    (hint0 : ∀ p, Integrable (fun q ↦ rkKernel1 (Φ p q) 0 • bondDiffState v2D p q) μ)
    (hint1 : ∀ p, Integrable (fun q ↦ rkKernel1 (Φ p q) 1 • bondDiffState v2D p q) μ)
    (hint_int : Integrable (Function.uncurry fun p q ↦
      ⟪intForceStateCont μ a3D b3D invF gamma3D beta3D p q, vel2DState v2D p q⟫_ℝ) (μ.prod μ))
    (hint_rot : Integrable (Function.uncurry fun p q ↦
      ⟪rotForceStateCont rho2D h nDDot (fun p ↦ shellAuxB1 (dx1 p) (dx2 p))
        (fun p ↦ shellAuxB2 (dx1 p) (dx2 p)) Φ p q, vel2DState v2D p q⟫_ℝ) (μ.prod μ)) :
    ∫ p, ∫ q, ⟪totalForceStateCont μ a3D b3D invF gamma3D beta3D rho2D h nDDot
        (fun p ↦ shellAuxB1 (dx1 p) (dx2 p)) (fun p ↦ shellAuxB2 (dx1 p) (dx2 p))
        Φ p q, vel2DState v2D p q⟫_ℝ ∂μ ∂μ =
      UDotCont + rotKineticPower2D μ rho2D h nDDot
        (fun p ↦ shellNormalRateVec (dx1 p) (dx2 p)
          (contRKDeriv1 μ Φ v2D 0 p) (contRKDeriv1 μ Φ v2D 1 p)) := by
  have hint_eq : ∫ p, ∫ q,
      ⟪intForceStateCont μ a3D b3D invF gamma3D beta3D p q, vel2DState v2D p q⟫_ℝ ∂μ ∂μ =
      UDotCont := by
    rw [hUDot, intervalIntegral_integral_swap hswap_p]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
    rw [intervalIntegral_integral_swap (hswap_q p)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
    simp only [intForceStateCont, inner_vec3_eq_sum]
    rw [intervalIntegral.integral_finsetSum fun i _ ↦ (hivl p q i).mul_const _]
    exact Finset.sum_congr rfl fun i _ ↦ (intervalIntegral.integral_mul_const _ _).symm
  rw [← hint_eq, rotKineticPower2D_eq_integral_rotForceStateCont μ rho2D h dx1 dx2 nDDot v2D Φ
    hint0 hint1, ← double_integral_add hint_int hint_rot]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_); dsimp only
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  rw [totalForceStateCont, totalForceState_def, inner_add_left]

/-! ### 5. Space-discrete Gauss-quadrature force state and discrete power conjugacy -/

/-- Discrete nodal-summed auxiliary vector $\bar{\mathbf{a}}^I_{(\mathrm{P})}$ (line 843). -/
noncomputable def barAuxADisc {P : Type*} (s : Finset P) (area : P → ℝ)
    (aLayer : P → P → Vec3) (p : P) : Vec3 := ∑ r ∈ s, area r • (aLayer r p - aLayer p r)
theorem barAuxADisc_def {P : Type*} (s : Finset P) (area : P → ℝ)
    (aLayer : P → P → Vec3) (p : P) :
    barAuxADisc s area aLayer p = ∑ r ∈ s, area r • (aLayer r p - aLayer p r) := rfl
@[simp, grind =] theorem barAuxADisc_apply {P : Type*} (s : Finset P) (area : P → ℝ)
    (aLayer : P → P → Vec3) (p : P) (k : Fin 3) :
    barAuxADisc s area aLayer p k = ∑ r ∈ s, area r * (aLayer r p k - aLayer p r k) := by
  rw [barAuxADisc_def, sum_vec3_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- Discrete nodal-summed auxiliary matrix $\bar{\mathbf{b}}^I_{(\mathrm{P})}$ (line 844). -/
noncomputable def barAuxBDisc {P : Type*} (s : Finset P) (area : P → ℝ)
    (bLayer : P → P → Mat3) (p : P) : Mat3 := ∑ r ∈ s, area r • (bLayer p r + bLayer r p)
theorem barAuxBDisc_def {P : Type*} (s : Finset P) (area : P → ℝ)
    (bLayer : P → P → Mat3) (p : P) :
    barAuxBDisc s area bLayer p = ∑ r ∈ s, area r • (bLayer p r + bLayer r p) := rfl
@[simp, grind =] theorem barAuxBDisc_apply {P : Type*} (s : Finset P) (area : P → ℝ)
    (bLayer : P → P → Mat3) (p : P) (l k : Fin 3) :
    barAuxBDisc s area bLayer p l k = ∑ r ∈ s, area r * (bLayer p r l k + bLayer r p l k) := by
  simp only [barAuxBDisc_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]

/-- Discrete through-thickness layer-$I$ internal force state (line 842). -/
noncomputable def intForceStateLayerDisc {P : Type*} (s : Finset P) (area : P → ℝ)
    (aLayer : P → P → Vec3) (bLayer : P → P → Mat3) (invF : P → Mat3)
    (gammaLayer : P → P → Mat3) (betaLayer : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p q : P) : Vec3 :=
  WithLp.toLp 2 fun i ↦ aLayer p q i +
    (∑ k : Fin 3, barAuxADisc s area aLayer p k * gammaLayer p q k i) +
    (∑ l : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
      barAuxBDisc s area bLayer p l k * betaLayer p q l i j * invF p j k)
theorem intForceStateLayerDisc_def {P : Type*} (s : Finset P) (area : P → ℝ)
    (aLayer : P → P → Vec3) (bLayer : P → P → Mat3) (invF : P → Mat3)
    (gammaLayer : P → P → Mat3) (betaLayer : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ) (p q : P) :
    intForceStateLayerDisc s area aLayer bLayer invF gammaLayer betaLayer p q =
      WithLp.toLp 2 fun i ↦ aLayer p q i +
        (∑ k : Fin 3, barAuxADisc s area aLayer p k * gammaLayer p q k i) +
        (∑ l : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
          barAuxBDisc s area bLayer p l k * betaLayer p q l i j * invF p j k) := rfl
@[simp, grind =] theorem intForceStateLayerDisc_apply {P : Type*} (s : Finset P) (area : P → ℝ)
    (aLayer : P → P → Vec3) (bLayer : P → P → Mat3) (invF : P → Mat3)
    (gammaLayer : P → P → Mat3) (betaLayer : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p q : P) (i : Fin 3) :
    intForceStateLayerDisc s area aLayer bLayer invF gammaLayer betaLayer p q i = aLayer p q i +
      (∑ k : Fin 3, barAuxADisc s area aLayer p k * gammaLayer p q k i) +
      (∑ l : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
        barAuxBDisc s area bLayer p l k * betaLayer p q l i j * invF p j k) := rfl

/-- Total space-discrete Gauss-quadrature force state (line 841). -/
noncomputable def totalForceStateDisc {P : Type*} {NG : ℕ} (w : Fin NG → ℝ)
    (TIntLayer : Fin NG → P → P → Vec3) (TRot : P → P → Vec3) (p q : P) : Vec3 :=
  totalForceState (fun p' q' ↦ ∑ I : Fin NG, w I • TIntLayer I p' q') TRot p q
theorem totalForceStateDisc_def {P : Type*} {NG : ℕ} (w : Fin NG → ℝ)
    (TIntLayer : Fin NG → P → P → Vec3) (TRot : P → P → Vec3) (p q : P) :
    totalForceStateDisc w TIntLayer TRot p q = (∑ I : Fin NG, w I • TIntLayer I p q) + TRot p q :=
  rfl

/-- Assembled discrete spatial velocity gradient at node `p` and thickness coordinate `xi3`. -/
noncomputable def shellNodeVelGradDisc {P : Type*} (s : Finset P) (area h : P → ℝ) (xi3 : ℝ)
    (dx1 dx2 : P → Vec3) (d2x : P → Fin 2 → Fin 2 → Vec3) (Φ : P → P → Fin 5 → ℝ)
    (v2D : P → Vec3) (p : P) : Mat3 :=
  discSpatialVelGrad3D s area (h p) xi3 (shellAuxB1 (dx1 p) (dx2 p)) (shellAuxB2 (dx1 p) (dx2 p))
    (shellJacobian3D (dx1 p) (dx2 p) (d2x p) (h p) xi3)⁻¹
    (shellAuxB1Deriv (dx1 p) (dx2 p) (d2x p)) (shellAuxB2Deriv (dx1 p) (dx2 p) (d2x p)) Φ v2D p

/-- Assembled discrete layer internal force state on bond `(p, q)` at thickness coordinate `xi3`. -/
noncomputable def shellLayerForceDisc {P : Type*} (s : Finset P) (area h : P → ℝ)
    (alpha : P → P → ℝ) (xi3 : ℝ) (dx1 dx2 : P → Vec3) (d2x : P → Fin 2 → Fin 2 → Vec3)
    (Φ : P → P → Fin 5 → ℝ) (tau : P → P → Mat3) (x3D : P → P → Vec3) (p q : P) : Vec3 :=
  intForceStateLayerDisc s area
    (fun p' q' ↦ bondAuxA (h p') (alpha p' q') (tau p' q') (x3D p' q'))
    (fun p' q' ↦ bondAuxB (h p') (alpha p' q') (tau p' q') (x3D p' q'))
    (fun p' ↦ (shellJacobian3D (dx1 p') (dx2 p') (d2x p') (h p') xi3)⁻¹)
    (fun p' q' ↦ shellGamma3D (h p') xi3 (shellAuxB1 (dx1 p') (dx2 p'))
      (shellAuxB2 (dx1 p') (dx2 p')) (Φ p' q'))
    (fun p' q' ↦ shellBeta3D (h p') xi3 (shellAuxB1 (dx1 p') (dx2 p'))
      (shellAuxB2 (dx1 p') (dx2 p')) (shellAuxB1Deriv (dx1 p') (dx2 p') (d2x p'))
      (shellAuxB2Deriv (dx1 p') (dx2 p') (d2x p')) (Φ p' q')) p q

/-- Assembled discrete total Gauss-quadrature force state on bond `(p, q)`. -/
noncomputable def shellTotalForceDisc {P : Type*} {NG : ℕ} (s : Finset P)
    (w xi3Node : Fin NG → ℝ) (area rho2D h : P → ℝ) (alpha : P → P → ℝ)
    (dx1 dx2 nDDot : P → Vec3) (d2x : P → Fin 2 → Fin 2 → Vec3)
    (Φ : P → P → Fin 5 → ℝ) (tau : Fin NG → P → P → Mat3)
    (x3D : Fin NG → P → P → Vec3) (p q : P) : Vec3 :=
  totalForceStateDisc w
    (fun I ↦ shellLayerForceDisc s area h alpha (xi3Node I) dx1 dx2 d2x Φ (tau I) (x3D I))
    (rotForceStateDisc rho2D h nDDot (fun p' ↦ shellAuxB1 (dx1 p') (dx2 p'))
      (fun p' ↦ shellAuxB2 (dx1 p') (dx2 p')) Φ) p q

private theorem disc_fubini_left {P ι : Type*} [Fintype ι] (s : Finset P) (area : P → ℝ)
    (F G : ι → P → P → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s, area p * area q * (∑ m : ι, F m p q * ∑ r ∈ s, area r * G m p r) =
      ∑ p ∈ s, ∑ q ∈ s, area p * area q * (∑ m : ι, (∑ r ∈ s, area r * F m p r) * G m p q) := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem disc_fubini_right {P ι : Type*} [Fintype ι] (s : Finset P) (area : P → ℝ)
    (F G : ι → P → P → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s, area p * area q * (∑ m : ι, F m p q * ∑ r ∈ s, area r * G m q r) =
      ∑ p ∈ s, ∑ q ∈ s, area p * area q * (∑ m : ι, (∑ r ∈ s, area r * F m r p) * G m p q) := by
  rw [Finset.sum_comm]
  have hswap :
      (∑ q ∈ s, ∑ p ∈ s, area p * area q * (∑ m : ι, F m p q * ∑ r ∈ s, area r * G m q r)) =
      ∑ q ∈ s, ∑ p ∈ s, area q * area p * (∑ m : ι, F m p q * ∑ r ∈ s, area r * G m q r) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]; exact disc_fubini_left s area (fun m p q ↦ F m q p) G

private theorem udot1_disc_eq {P : Type*} (s : Finset P) (area : P → ℝ)
    (aL : P → P → Vec3) (gamma : P → P → Mat3) (v2D : P → Vec3) :
    ∑ p ∈ s, ∑ q ∈ s, area p * area q *
      ⟪aL p q, vel2DState v2D p q +
        ((∑ r ∈ s, area r • matMulVec3 (gamma q r) (vel2DState v2D q r)) -
          ∑ r ∈ s, area r • matMulVec3 (gamma p r) (vel2DState v2D p r))⟫_ℝ =
    ∑ p ∈ s, ∑ q ∈ s, area p * area q *
      (∑ i : Fin 3, (aL p q i + ∑ k : Fin 3, barAuxADisc s area aL p k * gamma p q k i) *
        vel2DState v2D p q i) := by
  have hpt : ∀ p q,
      ⟪aL p q, vel2DState v2D p q +
          ((∑ r ∈ s, area r • matMulVec3 (gamma q r) (vel2DState v2D q r)) -
            ∑ r ∈ s, area r • matMulVec3 (gamma p r) (vel2DState v2D p r))⟫_ℝ =
        ⟪aL p q, vel2DState v2D p q⟫_ℝ +
          ((∑ m : Fin 3, aL p q m * ∑ r ∈ s, area r *
              (matMulVec3 (gamma q r) (vel2DState v2D q r) m)) -
            ∑ m : Fin 3, aL p q m * ∑ r ∈ s, area r *
              (matMulVec3 (gamma p r) (vel2DState v2D p r) m)) := fun p q ↦ by
    rw [inner_add_right, inner_sub_right]; congr 1; congr 1 <;>
      · rw [inner_vec3_eq_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sum_vec3_apply]; simp only [PiLp.smul_apply, smul_eq_mul]
  simp_rw [hpt, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    disc_fubini_right s area (fun (m : Fin 3) p q ↦ aL p q m)
      (fun (m : Fin 3) q r ↦ matMulVec3 (gamma q r) (vel2DState v2D q r) m),
    disc_fubini_left s area (fun (m : Fin 3) p q ↦ aL p q m)
      (fun (m : Fin 3) p r ↦ matMulVec3 (gamma p r) (vel2DState v2D p r) m),
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [inner_vec3_eq_sum, barAuxADisc_apply, matMulVec3_apply, mul_sub,
    Finset.sum_sub_distrib, Fin.sum_univ_three]; ring

private theorem udot2_disc_eq {P : Type*} (s : Finset P) (area : P → ℝ)
    (bL : P → P → Mat3) (invF : P → Mat3)
    (beta : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ) (v2D : P → Vec3) :
    ∑ p ∈ s, ∑ q ∈ s, area p * area q * tensorColon (bL p q) (Matrix.of fun l k ↦ ∑ j : Fin 3,
      (∑ r ∈ s, area r * ∑ i : Fin 3, beta p r l i j * vel2DState v2D p r i) * invF p j k) =
    ∑ p ∈ s, ∑ q ∈ s, area p * area q *
      (∑ i : Fin 3, (∑ l : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
        (∑ r ∈ s, area r * bL p r l k) * beta p q l i j * invF p j k) * vel2DState v2D p q i) := by
  have hpt : ∀ p q,
      tensorColon (bL p q) (Matrix.of fun l k ↦ ∑ j : Fin 3,
          (∑ r ∈ s, area r * ∑ i : Fin 3, beta p r l i j * vel2DState v2D p r i) * invF p j k) =
        ∑ m : Fin 3 × Fin 3 × Fin 3, bL p q m.1 m.2.1 * ∑ r ∈ s, area r *
          ((∑ i : Fin 3, beta p r m.1 i m.2.2 * vel2DState v2D p r i) * invF p m.2.2 m.2.1) :=
    fun p q ↦ by
      simp only [tensorColon_def, of_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hpt]
  rw [disc_fubini_left s area (fun (m : Fin 3 × Fin 3 × Fin 3) p q ↦ bL p q m.1 m.2.1)
    (fun (m : Fin 3 × Fin 3 × Fin 3) p r ↦
      (∑ i : Fin 3, beta p r m.1 i m.2.2 * vel2DState v2D p r i) * invF p m.2.2 m.2.1)]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]; ring

private theorem udot3_disc_eq {P : Type*} (s : Finset P) (area : P → ℝ)
    (bL : P → P → Mat3) (invF : P → Mat3)
    (beta : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ) (v2D : P → Vec3) :
    ∑ p ∈ s, ∑ q ∈ s, area p * area q * tensorColon (bL p q) (Matrix.of fun l k ↦ ∑ j : Fin 3,
      (∑ r ∈ s, area r * ∑ i : Fin 3, beta q r l i j * vel2DState v2D q r i) * invF q j k) =
    ∑ p ∈ s, ∑ q ∈ s, area p * area q *
      (∑ i : Fin 3, (∑ l : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
        (∑ r ∈ s, area r * bL r p l k) * beta p q l i j * invF p j k) * vel2DState v2D p q i) := by
  rw [Finset.sum_comm]
  have hswap :
      (∑ q ∈ s, ∑ p ∈ s, area p * area q * tensorColon (bL p q) (Matrix.of fun l k ↦ ∑ j : Fin 3,
        (∑ r ∈ s, area r * ∑ i : Fin 3, beta q r l i j * vel2DState v2D q r i) * invF q j k)) =
      ∑ q ∈ s, ∑ p ∈ s, area q * area p * tensorColon (bL p q) (Matrix.of fun l k ↦ ∑ j : Fin 3,
        (∑ r ∈ s, area r * ∑ i : Fin 3, beta q r l i j * vel2DState v2D q r i) * invF q j k) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap]; exact udot2_disc_eq s area (fun p q ↦ bL q p) invF beta v2D

/-- **Discrete Layer-$I$ Internal Power Identity**: pairing `shellLayerForceDisc` with
`vel2DState` over `s × s` recovers the discrete bond strain power of the layer. -/
theorem intForceStateLayerDisc_power_eq {P : Type*} (s : Finset P) (area h : P → ℝ)
    (alpha : P → P → ℝ) (xi3 : ℝ) (dx1 dx2 : P → Vec3)
    (d2x : P → Fin 2 → Fin 2 → Vec3) (Φ : P → P → Fin 5 → ℝ)
    (tau : P → P → Mat3) (x3D : P → P → Vec3) (v2D : P → Vec3) :
    ∑ p ∈ s, ∑ q ∈ s, area p * area q *
        ⟪shellLayerForceDisc s area h alpha xi3 dx1 dx2 d2x Φ tau x3D p q,
          vel2DState v2D p q⟫_ℝ =
      ∑ p ∈ s, ∑ q ∈ s, area p * area q * ((h p / 2) * alpha p q * tensorColon (tau p q)
        (bondStabilizedVelGrad
          (shellNodeVelGradDisc s area h xi3 dx1 dx2 d2x Φ v2D p)
          (shellNodeVelGradDisc s area h xi3 dx1 dx2 d2x Φ v2D q)
          (x3D p q) (bondVel3DDisc s area h xi3 dx1 dx2 v2D Φ p q))) := by
  let invF := fun p ↦ (shellJacobian3D (dx1 p) (dx2 p) (d2x p) (h p) xi3)⁻¹
  let gamma := fun p q ↦ shellGamma3D (h p) xi3 (shellAuxB1 (dx1 p) (dx2 p))
    (shellAuxB2 (dx1 p) (dx2 p)) (Φ p q)
  let beta := fun p q ↦ shellBeta3D (h p) xi3 (shellAuxB1 (dx1 p) (dx2 p))
    (shellAuxB2 (dx1 p) (dx2 p)) (shellAuxB1Deriv (dx1 p) (dx2 p) (d2x p))
    (shellAuxB2Deriv (dx1 p) (dx2 p) (d2x p)) (Φ p q)
  let aL := fun p q ↦ bondAuxA (h p) (alpha p q) (tau p q) (x3D p q)
  let bL := fun p q ↦ bondAuxB (h p) (alpha p q) (tau p q) (x3D p q)
  simp_rw [bond_strain_power_decomp, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ p ∈ s, ∑ q ∈ s, area p * area q *
      ⟪aL p q, bondVel3DDisc s area h xi3 dx1 dx2 v2D Φ p q⟫_ℝ =
      ∑ p ∈ s, ∑ q ∈ s, area p * area q *
        (∑ i : Fin 3, (aL p q i + ∑ k : Fin 3, barAuxADisc s area aL p k * gamma p q k i) *
          vel2DState v2D p q i) := by
    simp only [bondVel3DDisc_eq_sum_shellGamma3D]; exact udot1_disc_eq s area aL gamma v2D
  have h2 := udot2_disc_eq s area bL invF beta v2D
  have h3 := udot3_disc_eq s area bL invF beta v2D
  change ∑ p ∈ s, ∑ q ∈ s, area p * area q *
      ⟪intForceStateLayerDisc s area aL bL invF gamma beta p q, vel2DState v2D p q⟫_ℝ =
    (∑ p ∈ s, ∑ q ∈ s, area p * area q *
        ⟪aL p q, bondVel3DDisc s area h xi3 dx1 dx2 v2D Φ p q⟫_ℝ +
      ∑ p ∈ s, ∑ q ∈ s, area p * area q * tensorColon (bL p q)
        (Matrix.of fun l k ↦ ∑ j : Fin 3,
          (∑ r ∈ s, area r * ∑ i : Fin 3, beta p r l i j * vel2DState v2D p r i) * invF p j k)) +
    ∑ p ∈ s, ∑ q ∈ s, area p * area q * tensorColon (bL p q)
      (Matrix.of fun l k ↦ ∑ j : Fin 3,
        (∑ r ∈ s, area r * ∑ i : Fin 3, beta q r l i j * vel2DState v2D q r i) * invF q j k)
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hbarB : ∀ l k : Fin 3, barAuxBDisc s area bL p l k =
      (∑ r ∈ s, area r * bL p r l k) + ∑ r ∈ s, area r * bL r p l k := fun l k ↦ by
    simp only [barAuxBDisc_apply, mul_add, Finset.sum_add_distrib]
  simp only [inner_vec3_eq_sum, intForceStateLayerDisc_apply, hbarB, Fin.sum_univ_three]; ring

/-- **Discrete Rotational Power Identity**: pairing `rotForceStateDisc` with `vel2DState` over
`s × s` recovers the exact discrete rotational kinetic power. -/
theorem rotForceStateDisc_power_eq {P : Type*} (s : Finset P) (area rho2D h : P → ℝ)
    (dx1 dx2 nDDot v2D : P → Vec3) (Φ : P → P → Fin 5 → ℝ) :
    ∑ p ∈ s, ∑ q ∈ s, area p * area q *
        ⟪rotForceStateDisc rho2D h nDDot (fun p ↦ shellAuxB1 (dx1 p) (dx2 p))
          (fun p ↦ shellAuxB2 (dx1 p) (dx2 p)) Φ p q, vel2DState v2D p q⟫_ℝ =
      ∑ p ∈ s, area p * (rho2D p * h p ^ 2 / 12) *
        ⟪nDDot p, shellNormalRateVec (dx1 p) (dx2 p)
          (discParamDeriv1 s area Φ v2D 0 p) (discParamDeriv1 s area Φ v2D 1 p)⟫_ℝ := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [inner_vec3_eq_sum, rotForceStateDisc_apply, shellNormalRateVec_def, PiLp.add_apply,
    matMulVec3_apply, discParamDeriv1_vec3_apply, Fin.sum_univ_three, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Exact Discrete Gauss-Quadrature Power Conjugacy** (Eq. `\label{eqn:force-discrete}`):
pairing `shellTotalForceDisc` with `vel2DState` over `s × s` equals the Gauss-quadrature internal
plus rotational power and antisymmetrizes to the nodal internal force resultant with `v2D`. -/
theorem totalForceStateDisc_power_conjugacy {P : Type*} {NG : ℕ} (s : Finset P)
    (w xi3Node : Fin NG → ℝ) (area rho2D h : P → ℝ) (alpha : P → P → ℝ)
    (dx1 dx2 nDDot : P → Vec3) (d2x : P → Fin 2 → Fin 2 → Vec3)
    (Φ : P → P → Fin 5 → ℝ) (tau : Fin NG → P → P → Mat3)
    (x3D : Fin NG → P → P → Vec3) (v2D : P → Vec3) :
    (∑ p ∈ s, ∑ q ∈ s, area p * area q *
        ⟪shellTotalForceDisc s w xi3Node area rho2D h alpha dx1 dx2 nDDot d2x Φ tau x3D p q,
          vel2DState v2D p q⟫_ℝ =
      (∑ p ∈ s, ∑ q ∈ s, area p * area q *
        (∑ I : Fin NG, w I * (h p / 2) * alpha p q * tensorColon (tau I p q)
          (bondStabilizedVelGrad
            (shellNodeVelGradDisc s area h (xi3Node I) dx1 dx2 d2x Φ v2D p)
            (shellNodeVelGradDisc s area h (xi3Node I) dx1 dx2 d2x Φ v2D q)
            (x3D I p q) (bondVel3DDisc s area h (xi3Node I) dx1 dx2 v2D Φ p q)))) +
      ∑ p ∈ s, area p * (rho2D p * h p ^ 2 / 12) *
        ⟪nDDot p, shellNormalRateVec (dx1 p) (dx2 p)
          (discParamDeriv1 s area Φ v2D 0 p) (discParamDeriv1 s area Φ v2D 1 p)⟫_ℝ) ∧
    (∑ p ∈ s, ∑ q ∈ s, area p * area q *
        ⟪shellTotalForceDisc s w xi3Node area rho2D h alpha dx1 dx2 nDDot d2x Φ tau x3D p q,
          vel2DState v2D p q⟫_ℝ =
      ∑ p ∈ s, area p * ⟪∑ q ∈ s, area q •
        (shellTotalForceDisc s w xi3Node area rho2D h alpha dx1 dx2 nDDot d2x Φ tau x3D q p -
          shellTotalForceDisc s w xi3Node area rho2D h alpha dx1 dx2 nDDot d2x Φ tau x3D p q),
        v2D p⟫_ℝ) := by
  let TInt := fun I ↦ shellLayerForceDisc s area h alpha (xi3Node I) dx1 dx2 d2x Φ (tau I) (x3D I)
  let TRot := rotForceStateDisc rho2D h nDDot (fun p' ↦ shellAuxB1 (dx1 p') (dx2 p'))
    (fun p' ↦ shellAuxB2 (dx1 p') (dx2 p')) Φ
  let T := totalForceStateDisc w TInt TRot
  refine ⟨?_, ?_⟩
  · have hsplit : ∑ p ∈ s, ∑ q ∈ s, area p * area q * ⟪T p q, vel2DState v2D p q⟫_ℝ =
        (∑ I : Fin NG, w I * ∑ p ∈ s, ∑ q ∈ s, area p * area q *
          ⟪TInt I p q, vel2DState v2D p q⟫_ℝ) +
        ∑ p ∈ s, ∑ q ∈ s, area p * area q * ⟪TRot p q, vel2DState v2D p q⟫_ℝ := by
      simp only [T, totalForceStateDisc_def, inner_add_left, sum_inner, real_inner_smul_left,
        mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
      have hcomm1 : (∑ p ∈ s, ∑ q ∈ s, ∑ I : Fin NG,
          area p * area q * (w I * ⟪TInt I p q, vel2DState v2D p q⟫_ℝ)) =
        ∑ p ∈ s, ∑ I : Fin NG, ∑ q ∈ s,
          area p * area q * (w I * ⟪TInt I p q, vel2DState v2D p q⟫_ℝ) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hcomm1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    change ∑ p ∈ s, ∑ q ∈ s, area p * area q * ⟪T p q, vel2DState v2D p q⟫_ℝ = _
    rw [hsplit, rotForceStateDisc_power_eq]; congr 1
    have hlayer : ∀ I : Fin NG,
        ∑ p ∈ s, ∑ q ∈ s, area p * area q * ⟪TInt I p q, vel2DState v2D p q⟫_ℝ =
        ∑ p ∈ s, ∑ q ∈ s, area p * area q * ((h p / 2) * alpha p q * tensorColon (tau I p q)
          (bondStabilizedVelGrad
            (shellNodeVelGradDisc s area h (xi3Node I) dx1 dx2 d2x Φ v2D p)
            (shellNodeVelGradDisc s area h (xi3Node I) dx1 dx2 d2x Φ v2D q)
            (x3D I p q) (bondVel3DDisc s area h (xi3Node I) dx1 dx2 v2D Φ p q))) :=
      fun I ↦ intForceStateLayerDisc_power_eq s area h alpha (xi3Node I) dx1 dx2 d2x Φ
        (tau I) (x3D I) v2D
    simp_rw [hlayer]; simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hanti := sum_inner_vel2DState_antisymm s T v2D area
    have hlhs : ∑ p ∈ s, ∑ q ∈ s, area p * area q * ⟪T p q, vel2DState v2D p q⟫_ℝ =
        ∑ p ∈ s, ∑ q ∈ s, ⟪T p q, vel2DState v2D p q⟫_ℝ * area q * area p :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrhs : ∑ p ∈ s, ⟪∑ q ∈ s, area q • (T q p - T p q), v2D p⟫_ℝ * area p =
        ∑ p ∈ s, area p * ⟪∑ q ∈ s, area q • (T q p - T p q), v2D p⟫_ℝ :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    exact hlhs.trans (hanti.trans hrhs)

/-- **Discrete Peridynamic Shell Equations of Motion** (Eq. (33), line 834): on a finite node set
`s` with positive nodal areas, if rate-form energy balance holds for all virtual velocity fields
`v2D`, then `shellTotalForceDisc` satisfies `pdStrongEOMDisc` at every node `p ∈ s`. -/
theorem pdStrongEOMDisc_totalForceStateDisc {P : Type*} {NG : ℕ} {s : Finset P}
    {area : P → ℝ} (harea : ∀ p ∈ s, 0 < area p)
    (w xi3Node : Fin NG → ℝ) (rho2D h : P → ℝ) (alpha : P → P → ℝ)
    (dx1 dx2 nDDot vDot2D b : P → Vec3) (d2x : P → Fin 2 → Fin 2 → Vec3)
    (Φ : P → P → Fin 5 → ℝ) (tau : Fin NG → P → P → Mat3)
    (x3D : Fin NG → P → P → Vec3)
    (hbal : ∀ v2D : P → Vec3,
      IsEnergyBalanced
        ((∑ p ∈ s, rho2D p * ⟪vDot2D p, v2D p⟫_ℝ * area p) +
          ∑ p ∈ s, area p * (rho2D p * h p ^ 2 / 12) *
            ⟪nDDot p, shellNormalRateVec (dx1 p) (dx2 p)
              (discParamDeriv1 s area Φ v2D 0 p) (discParamDeriv1 s area Φ v2D 1 p)⟫_ℝ)
        (∑ p ∈ s, ∑ q ∈ s, area p * area q *
          (∑ I : Fin NG, w I * (h p / 2) * alpha p q * tensorColon (tau I p q)
            (bondStabilizedVelGrad
              (shellNodeVelGradDisc s area h (xi3Node I) dx1 dx2 d2x Φ v2D p)
              (shellNodeVelGradDisc s area h (xi3Node I) dx1 dx2 d2x Φ v2D q)
              (x3D I p q) (bondVel3DDisc s area h (xi3Node I) dx1 dx2 v2D Φ p q))))
        (∑ p ∈ s, ⟪rho2D p • b p, v2D p⟫_ℝ * area p)) :
    ∀ p ∈ s, pdStrongEOMDisc s area rho2D vDot2D
      (shellTotalForceDisc s w xi3Node area rho2D h alpha dx1 dx2 nDDot d2x Φ tau x3D) b p := by
  rw [← pdStrongEOMDisc_iff_forall_weakBalance harea]
  intro v2D
  have hconj := totalForceStateDisc_power_conjugacy s w xi3Node area rho2D h alpha dx1 dx2 nDDot
    d2x Φ tau x3D v2D
  have hbal_v := (isEnergyBalanced_iff _ _ _).mp (hbal v2D)
  rw [pdWeakBalanceDisc_iff]
  let T := shellTotalForceDisc s w xi3Node area rho2D h alpha dx1 dx2 nDDot d2x Φ tau x3D
  have hsum_eq : ∑ p ∈ s, area p * ⟪pdMomentumResidualDisc s area rho2D vDot2D T b p, v2D p⟫_ℝ =
      ((∑ p ∈ s, rho2D p * ⟪vDot2D p, v2D p⟫_ℝ * area p) +
        ∑ p ∈ s, area p * ⟪∑ q ∈ s, area q • (T q p - T p q), v2D p⟫_ℝ) -
      ∑ p ∈ s, ⟪rho2D p • b p, v2D p⟫_ℝ * area p := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [pdMomentumResidualDisc_def, inner_sub_left, inner_add_left, real_inner_smul_left]; ring
  change ∑ p ∈ s, area p * ⟪pdMomentumResidualDisc s area rho2D vDot2D T b p, v2D p⟫_ℝ = 0
  rw [hsum_eq, ← hconj.2, hconj.1]; linarith

end Papers.arxiv_2107_13062
