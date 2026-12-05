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

public import Papers.arxiv_2107_13062.ForceState
public import Papers.arxiv_2107_13062.PlasticityPlaneStress

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Normed

/-!
# Analytical Linearization for Quasi-Static and Implicit PD Kirchhoff--Love Shells

Formalization of Appendix B (*Linearization*) of Masoud Behzadinasab, Mert Alaydin,
Nathaniel Trask, and Yuri Bazilevs,
*A General-Purpose, Inelastic, Rotation-Free Kirchhoff--Love Shell Formulation for Peridynamics*
(`arXiv:2107.13062`, `main.tex`, lines 1753--1898).

## Main declarations

* **Discrete internal force, static residual & predictor-multicorrector step**:
  `Papers.arxiv_2107_13062.nodalInternalForceDisc`,
  `Papers.arxiv_2107_13062.staticResidualDisc`,
  `Papers.arxiv_2107_13062.sum_staticResidualDisc_eq`,
  `Papers.arxiv_2107_13062.IsPredictorMulticorrectorStep`,
  `Papers.arxiv_2107_13062.eulerPositionUpdate`.
* **Exact velocity variations along the kinematic-constitutive chain**:
  `Papers.arxiv_2107_13062.dNodeVelGradDV2D`,
  `Papers.arxiv_2107_13062.dBondVel3DDV2D`,
  `Papers.arxiv_2107_13062.dBondStabilizedVelGradDV2D`,
  `Papers.arxiv_2107_13062.dBondStressDV2D`,
  `Papers.arxiv_2107_13062.dBondAuxADV2D`,
  `Papers.arxiv_2107_13062.dBondAuxBDV2D`,
  `Papers.arxiv_2107_13062.dBarAuxBDV2D`,
  `Papers.arxiv_2107_13062.dIntForceLayerDV2D`,
  `Papers.arxiv_2107_13062.dTotalForceStateDV2D`,
  `Papers.arxiv_2107_13062.tangentStiffnessEntry`,
  `Papers.arxiv_2107_13062.tangentStiffnessMat`.
* **Exact Fréchet differentiability and conservation theorems**:
  `Papers.arxiv_2107_13062.unitNodePerturb`,
  `Papers.arxiv_2107_13062.hasFDerivAt_discSpatialVelGrad3D_single`,
  `Papers.arxiv_2107_13062.hasFDerivAt_bondVel3DDisc_single`,
  `Papers.arxiv_2107_13062.hasFDerivAt_bondStabilizedVelGrad_single`,
  `Papers.arxiv_2107_13062.hasFDerivAt_intForceStateLayerDisc_single`,
  `Papers.arxiv_2107_13062.hasFDerivAt_staticResidualDisc_single`,
  `Papers.arxiv_2107_13062.sum_tangentStiffnessEntry_right_eq_zero`,
  `Papers.arxiv_2107_13062.sum_tangentStiffnessEntry_left_eq_zero`.

## Source correspondence

* `main.tex`, Appendix B (`\label{sec:linearization}`,
  lines 1753--1898):
  `\label{eqn:f_def}` (`nodalInternalForceDisc`), `\label{eqn:R_def}` (`staticResidualDisc`),
  `\label{eqn:K_def}` & `\label{eqn:K_lin}` (`tangentStiffnessEntry`, `tangentStiffnessMat`),
  lines 1784--1796 (`IsPredictorMulticorrectorStep`, `eulerPositionUpdate`),
  `\label{eqn:del-beta-gamma-F}` (vanishing velocity derivatives of frozen-geometry tensors),
  `\label{eqn:del_T}` (`dBarAuxBDV2D`, `dIntForceLayerDV2D`, `dTotalForceStateDV2D`),
  `\label{eqn:del-ab}` (`dBondAuxADV2D`, `dBondAuxBDV2D`),
  `\label{eqn:del-sigma-v2D}` & `\label{eqn:del-sigma}` (`dBondStressDV2D`),
  `\label{eqn:del-bondL}` (`dBondStabilizedVelGradDV2D`),
  `\label{eqn:del-bondv3D}` (`dBondVel3DDV2D`), and
  `\label{eqn:del-dv3Ddx}` (`dNodeVelGradDV2D`).

## Formalization Notes

None. (Note: in Eq. `\label{eqn:del_T}`, lines 1828 and 1835 absorb $(F^I_{km(\mathrm{P})})^{-1}$
into $\partial \bar{b}^I_{lk(\mathrm{P})}/\partial v^{\mathrm{2D}}_{j(\mathrm{R})}$ and write
$\beta^I_{lik\langle\mathrm{P}-\mathrm{Q}\rangle}$, which matches the direct differentiation of
Eq. `\label{eqn:force-discrete}` upon relabeling the contracted dummy indices $m \leftrightarrow k$
and $k \leftrightarrow j$; see `dIntForceLayerDV2D_eq_direct`.)
-/

@[expose] public section

open Matrix WithLp
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2107_13062

/-- Local Frobenius `NormedAddCommGroup` instance on `Mat3`. -/
noncomputable local instance instNormedAddCommGroupMat3 : NormedAddCommGroup Mat3 :=
  inferInstanceAs (NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ))

/-- Local Frobenius `NormedSpace ℝ` instance on `Mat3`. -/
noncomputable local instance instNormedSpaceMat3 : NormedSpace ℝ Mat3 :=
  inferInstanceAs (NormedSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ))

/-- Kronecker delta $\delta_{ab} \in \{0, 1\}$ on any type with decidable equality. -/
def deltaIdx {ι : Type*} [DecidableEq ι] (a b : ι) : ℝ := if a = b then 1 else 0

@[simp] private theorem deltaIdx_self {ι : Type*} [DecidableEq ι] (a : ι) : deltaIdx a a = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

private theorem sum_deltaIdx_mul {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι) (f : ι → ℝ) :
    (∑ b ∈ s, deltaIdx a b * f b) = if a ∈ s then f a else 0 := by
  simp only [deltaIdx, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]

private theorem sum_mul_deltaIdx {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι) (f : ι → ℝ) :
    (∑ b ∈ s, f b * deltaIdx b a) = if a ∈ s then f a else 0 := by
  simp only [deltaIdx, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']

private theorem sum_vec3_apply_lin {P : Type*} (s : Finset P) (g : P → Vec3) (l : Fin 3) :
    (∑ q ∈ s, g q) l = ∑ q ∈ s, g q l := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PiLp.zero_apply]
  | insert a u hau ih => rw [Finset.sum_insert hau, Finset.sum_insert hau, PiLp.add_apply, ih]

/-! ### 1. Discrete internal force, static residual, and predictor-multicorrector step -/

/-- Discrete nodal internal force vector
$\mathbf{f}_{(\mathrm{P})} = \sum_{\mathrm{Q}}
(\mathbf{T}_{\langle\mathrm{P}-\mathrm{Q}\rangle} -
\mathbf{T}_{\langle\mathrm{Q}-\mathrm{P}\rangle}) A_{(\mathrm{Q})}$
(Eq. `\label{eqn:f_def}`, line 1761). -/
noncomputable def nodalInternalForceDisc {P : Type*} (s : Finset P) (area : P → ℝ)
    (T : P → P → Vec3) (p : P) : Vec3 :=
  ∑ q ∈ s, area q • (T p q - T q p)

theorem nodalInternalForceDisc_def {P : Type*} (s : Finset P) (area : P → ℝ)
    (T : P → P → Vec3) (p : P) :
    nodalInternalForceDisc s area T p = ∑ q ∈ s, area q • (T p q - T q p) := rfl

@[simp, grind =] theorem nodalInternalForceDisc_apply {P : Type*} (s : Finset P) (area : P → ℝ)
    (T : P → P → Vec3) (p : P) (i : Fin 3) :
    nodalInternalForceDisc s area T p i = ∑ q ∈ s, area q * (T p q i - T q p i) := by
  rw [nodalInternalForceDisc_def, sum_vec3_apply_lin]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- Discrete static residual force vector $\mathbf{R}^{(k)}_{(\mathrm{P})} =
(\mathbf{f}^{(k)}_{(\mathrm{P})} + \mathbf{b}_{(\mathrm{P})}) A_{(\mathrm{P})}$
(Eq. `\label{eqn:R_def}`, line 1770). -/
noncomputable def staticResidualDisc {P : Type*} (s : Finset P) (area : P → ℝ)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) : Vec3 :=
  area p • (nodalInternalForceDisc s area T p + b p)

theorem staticResidualDisc_def {P : Type*} (s : Finset P) (area : P → ℝ)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) :
    staticResidualDisc s area T b p = area p • (nodalInternalForceDisc s area T p + b p) := rfl

@[simp, grind =] theorem staticResidualDisc_apply {P : Type*} (s : Finset P) (area : P → ℝ)
    (T : P → P → Vec3) (b : P → Vec3) (p : P) (i : Fin 3) :
    staticResidualDisc s area T b p i =
      area p * ((∑ q ∈ s, area q * (T p q i - T q p i)) + b p i) := by
  simp only [staticResidualDisc_def, PiLp.smul_apply, PiLp.add_apply,
    nodalInternalForceDisc_apply, smul_eq_mul]

/-- Total discrete static residual sums to the total external body force because internal
peridynamic bond forces cancel pairwise (`sum_internalForce_eq_zero`). -/
theorem sum_staticResidualDisc_eq {P : Type*} (s : Finset P) (area : P → ℝ)
    (T : P → P → Vec3) (b : P → Vec3) :
    ∑ p ∈ s, staticResidualDisc s area T b p = ∑ p ∈ s, area p • b p := by
  simp only [staticResidualDisc_def, smul_add, Finset.sum_add_distrib]
  have hzero : ∑ p ∈ s, area p • nodalInternalForceDisc s area T p = 0 := by
    rw [← sum_internalForce_eq_zero s area T]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [nodalInternalForceDisc_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ (mul_smul (area p) (area q) _).symm
  rw [hzero, zero_add]

/-- Predictor-multicorrector velocity solve $\mathbf{K}\Delta\mathbf{v}^{\mathrm{2D}(k+1)} =
-\mathbf{R}^{(k)}$ and velocity update $\mathbf{v}^{\mathrm{2D}(k+1)} = \mathbf{v}^{\mathrm{2D}(k)}
+ \Delta\mathbf{v}^{\mathrm{2D}(k+1)}$ (lines 1784--1791). -/
def IsPredictorMulticorrectorStep {P : Type*} (s : Finset P) (K : P → P → Mat3)
    (R vOld vNew dv : P → Vec3) : Prop :=
  (∀ p ∈ s, ∑ r ∈ s, matMulVec3 (K p r) (dv r) = -R p) ∧
    (∀ p, vNew p = vOld p + dv p)

/-- Forward-Euler midsurface position update $\mathbf{x}^{\mathrm{2D}(k+1)} =
\mathbf{x}^{\mathrm{2D}(k)} + \Delta\mathbf{v}^{\mathrm{2D}(k+1)}\,\Delta t$ (line 1796). -/
noncomputable def eulerPositionUpdate {P : Type*} (xOld dv : P → Vec3) (dt : ℝ) (p : P) : Vec3 :=
  xOld p + dt • dv p

theorem eulerPositionUpdate_def {P : Type*} (xOld dv : P → Vec3) (dt : ℝ) (p : P) :
    eulerPositionUpdate xOld dv dt p = xOld p + dt • dv p := rfl

@[simp, grind =] theorem eulerPositionUpdate_apply {P : Type*} (xOld dv : P → Vec3) (dt : ℝ)
    (p : P) (i : Fin 3) :
    eulerPositionUpdate xOld dv dt p i = xOld p i + dt * dv p i := by
  simp [eulerPositionUpdate_def]

/-! ### 2. Exact velocity variations along the kinematic-constitutive chain -/

/-- Partial derivative
$\partial v^{\mathrm{3D}}_{t,v(\mathrm{P})} / \partial v^{\mathrm{2D}}_{j(\mathrm{R})}$
of the nodal spatial velocity gradient (Eq. `\label{eqn:del-dv3Ddx}`, line 1895). -/
noncomputable def dNodeVelGradDV2D {P : Type*} [DecidableEq P] (s : Finset P) (area : P → ℝ)
    (invF : P → Mat3) (beta : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p r : P) (t v j : Fin 3) : ℝ :=
  ∑ w : Fin 3, invF p w v *
    (beta p r t j w * area r - deltaIdx p r * ∑ u ∈ s, beta p u t j w * area u)

theorem dNodeVelGradDV2D_def {P : Type*} [DecidableEq P] (s : Finset P) (area : P → ℝ)
    (invF : P → Mat3) (beta : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p r : P) (t v j : Fin 3) :
    dNodeVelGradDV2D s area invF beta p r t v j =
      ∑ w : Fin 3, invF p w v *
        (beta p r t j w * area r - deltaIdx p r * ∑ u ∈ s, beta p u t j w * area u) := rfl

/-- Partial derivative $\partial v^{\mathrm{3D}}_{t\langle\mathrm{P}-\mathrm{Q}\rangle} /
\partial v^{\mathrm{2D}}_{j(\mathrm{R})}$ of the 3D bond velocity state
(Eq. `\label{eqn:del-bondv3D}`, line 1883). -/
noncomputable def dBondVel3DDV2D {P : Type*} [DecidableEq P] (s : Finset P) (area : P → ℝ)
    (gamma : P → P → Mat3) (p q r : P) (t j : Fin 3) : ℝ :=
  deltaIdx t j * (deltaIdx q r - deltaIdx p r) +
    (gamma q r t j - gamma p r t j) * area r -
    deltaIdx q r * ∑ u ∈ s, gamma q u t j * area u +
    deltaIdx p r * ∑ u ∈ s, gamma p u t j * area u

theorem dBondVel3DDV2D_def {P : Type*} [DecidableEq P] (s : Finset P) (area : P → ℝ)
    (gamma : P → P → Mat3) (p q r : P) (t j : Fin 3) :
    dBondVel3DDV2D s area gamma p q r t j =
      deltaIdx t j * (deltaIdx q r - deltaIdx p r) +
        (gamma q r t j - gamma p r t j) * area r -
        deltaIdx q r * ∑ u ∈ s, gamma q u t j * area u +
        deltaIdx p r * ∑ u ∈ s, gamma p u t j * area u := rfl

/-- Partial derivative $\partial v^{\mathrm{3D}}_{t,u\langle\mathrm{P}-\mathrm{Q}\rangle} /
\partial v^{\mathrm{2D}}_{j(\mathrm{R})}$ of the bond-stabilized velocity gradient
(Eq. `\label{eqn:del-bondL}`, line 1871). -/
noncomputable def dBondStabilizedVelGradDV2D (x3DPQ : Vec3)
    (dv3DPQ : Fin 3 → Fin 3 → ℝ) (dgradVP dgradVQ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (t u j : Fin 3) : ℝ :=
  (x3DPQ u / ‖x3DPQ‖ ^ 2) * dv3DPQ t j +
    (1 / 2 : ℝ) * ∑ v : Fin 3,
      (deltaIdx v u - x3DPQ v * x3DPQ u / ‖x3DPQ‖ ^ 2) * (dgradVP t v j + dgradVQ t v j)

theorem dBondStabilizedVelGradDV2D_def (x3DPQ : Vec3)
    (dv3DPQ : Fin 3 → Fin 3 → ℝ) (dgradVP dgradVQ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (t u j : Fin 3) :
    dBondStabilizedVelGradDV2D x3DPQ dv3DPQ dgradVP dgradVQ t u j =
      (x3DPQ u / ‖x3DPQ‖ ^ 2) * dv3DPQ t j +
        (1 / 2 : ℝ) * ∑ v : Fin 3,
          (deltaIdx v u - x3DPQ v * x3DPQ u / ‖x3DPQ‖ ^ 2) * (dgradVP t v j + dgradVQ t v j) := rfl

/-- Partial derivative $\partial \sigma^{\mathrm{3D}}_{ik\langle\mathrm{P}-\mathrm{Q}\rangle} /
\partial v^{\mathrm{2D}}_{j(\mathrm{R})} = \mathbb{C}_{iktu}\,\Delta t \,
(\partial v^{\mathrm{3D}}_{t,u\langle\mathrm{P}-\mathrm{Q}\rangle} /
\partial v^{\mathrm{2D}}_{j(\mathrm{R})})$ (Eqs. `\label{eqn:del-sigma-v2D}`, lines 1854, 1863). -/
noncomputable def dBondStressDV2D (C : Elasticity.FourthOrderTensor (Fin 3)) (dt : ℝ)
    (dbondL : Fin 3 → Fin 3 → Fin 3 → ℝ) (i k j : Fin 3) : ℝ :=
  ∑ t : Fin 3, ∑ u : Fin 3, C i k t u * dt * dbondL t u j

theorem dBondStressDV2D_def (C : Elasticity.FourthOrderTensor (Fin 3)) (dt : ℝ)
    (dbondL : Fin 3 → Fin 3 → Fin 3 → ℝ) (i k j : Fin 3) :
    dBondStressDV2D C dt dbondL i k j =
      ∑ t : Fin 3, ∑ u : Fin 3, C i k t u * dt * dbondL t u j := rfl

/-- Partial derivative $\partial a^{\mathrm{3D}}_{i\langle\mathrm{P}-\mathrm{Q}\rangle} /
\partial v^{\mathrm{2D}}_{j(\mathrm{R})}$ of the auxiliary vector $\mathbf{a}^{\mathrm{3D}}$
(Eq. `\label{eqn:del-ab}`, line 1844). -/
noncomputable def dBondAuxADV2D (hP alphaPQ : ℝ) (x3DPQ : Vec3)
    (dsigma : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ∑ k : Fin 3, (hP / 2) * alphaPQ * dsigma i k j * (x3DPQ k / ‖x3DPQ‖ ^ 2)

theorem dBondAuxADV2D_def (hP alphaPQ : ℝ) (x3DPQ : Vec3)
    (dsigma : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) :
    dBondAuxADV2D hP alphaPQ x3DPQ dsigma i j =
      ∑ k : Fin 3, (hP / 2) * alphaPQ * dsigma i k j * (x3DPQ k / ‖x3DPQ‖ ^ 2) := rfl

/-- Partial derivative $\partial b^{\mathrm{3D}}_{il\langle\mathrm{P}-\mathrm{Q}\rangle} /
\partial v^{\mathrm{2D}}_{j(\mathrm{R})}$ of the auxiliary tensor $\mathbf{b}^{\mathrm{3D}}$
(Eq. `\label{eqn:del-ab}`, line 1845). -/
noncomputable def dBondAuxBDV2D (hP alphaPQ : ℝ) (x3DPQ : Vec3)
    (dsigma : Fin 3 → Fin 3 → Fin 3 → ℝ) (i l j : Fin 3) : ℝ :=
  ∑ k : Fin 3, (hP / 4) * alphaPQ * dsigma i k j *
    (deltaIdx k l - x3DPQ k * x3DPQ l / ‖x3DPQ‖ ^ 2)

theorem dBondAuxBDV2D_def (hP alphaPQ : ℝ) (x3DPQ : Vec3)
    (dsigma : Fin 3 → Fin 3 → Fin 3 → ℝ) (i l j : Fin 3) :
    dBondAuxBDV2D hP alphaPQ x3DPQ dsigma i l j =
      ∑ k : Fin 3, (hP / 4) * alphaPQ * dsigma i k j *
        (deltaIdx k l - x3DPQ k * x3DPQ l / ‖x3DPQ‖ ^ 2) := rfl

/-- Partial derivative
$\partial \bar{b}^I_{lk(\mathrm{P})} / \partial v^{\mathrm{2D}}_{j(\mathrm{R})}$
incorporating $(F^I_{km(\mathrm{P})})^{-1}$ as written in Eq. `\label{eqn:del_T}` (line 1835). -/
noncomputable def dBarAuxBDV2D {P : Type*} (s : Finset P) (area : P → ℝ)
    (invF : P → Mat3) (db : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p _r : P) (l k j : Fin 3) : ℝ :=
  ∑ m : Fin 3, invF p k m * ∑ u ∈ s, (db p u l m j + db u p l m j) * area u

theorem dBarAuxBDV2D_def {P : Type*} (s : Finset P) (area : P → ℝ)
    (invF : P → Mat3) (db : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p _r : P) (l k j : Fin 3) :
    dBarAuxBDV2D s area invF db p _r l k j =
      ∑ m : Fin 3, invF p k m * ∑ u ∈ s, (db p u l m j + db u p l m j) * area u := rfl

/-- Partial derivative $\partial T^I_{i\langle\mathrm{P}-\mathrm{Q}\rangle} /
\partial v^{\mathrm{2D}}_{j(\mathrm{R})}$ of the layer-$I$ internal force state
(Eq. `\label{eqn:del_T}`, lines 1824--1828). -/
noncomputable def dIntForceLayerDV2D {P : Type*} (s : Finset P) (area : P → ℝ)
    (invF : P → Mat3) (gamma : P → P → Mat3)
    (beta : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (da : P → P → Fin 3 → Fin 3 → ℝ) (db : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p q r : P) (i j : Fin 3) : ℝ :=
  da p q i j +
    (∑ k : Fin 3, (∑ u ∈ s, (da u p k j - da p u k j) * area u) * gamma p q k i) +
    (∑ l : Fin 3, ∑ k : Fin 3, dBarAuxBDV2D s area invF db p r l k j * beta p q l i k)

theorem dIntForceLayerDV2D_def {P : Type*} (s : Finset P) (area : P → ℝ)
    (invF : P → Mat3) (gamma : P → P → Mat3)
    (beta : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (da : P → P → Fin 3 → Fin 3 → ℝ) (db : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p q r : P) (i j : Fin 3) :
    dIntForceLayerDV2D s area invF gamma beta da db p q r i j =
      da p q i j +
        (∑ k : Fin 3, (∑ u ∈ s, (da u p k j - da p u k j) * area u) * gamma p q k i) +
        (∑ l : Fin 3, ∑ k : Fin 3, dBarAuxBDV2D s area invF db p r l k j * beta p q l i k) := rfl

/-- Equivalence between Eq. `\label{eqn:del_T}` (with $(F^I)^{-1}$ absorbed into
$\partial\bar{b}^I$) and the ungrouped derivative of Eq. `\label{eqn:force-discrete}`. -/
theorem dIntForceLayerDV2D_eq_direct {P : Type*} (s : Finset P) (area : P → ℝ)
    (invF : P → Mat3) (gamma : P → P → Mat3)
    (beta : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (da : P → P → Fin 3 → Fin 3 → ℝ) (db : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (p q r : P) (i j : Fin 3) :
    dIntForceLayerDV2D s area invF gamma beta da db p q r i j =
      da p q i j +
        (∑ k : Fin 3, (∑ u ∈ s, area u * (da u p k j - da p u k j)) * gamma p q k i) +
        (∑ l : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          (∑ u ∈ s, area u * (db p u l k j + db u p l k j)) * beta p q l i m * invF p m k) := by
  rw [dIntForceLayerDV2D_def]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    exact Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
  · simp only [dBarAuxBDV2D_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum :
        (∑ u ∈ s, (db p u l m j + db u p l m j) * area u) =
          ∑ u ∈ s, area u * (db p u l m j + db u p l m j) :=
      Finset.sum_congr rfl fun u _ ↦ mul_comm _ _
    rw [hsum]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ by ring

/-- Partial derivative $\partial T_{i\langle\mathrm{P}-\mathrm{Q}\rangle} /
\partial v^{\mathrm{2D}}_{j(\mathrm{R})} = \sum_{I=1}^{N_G} w^I \,
(\partial T^I_{i\langle\mathrm{P}-\mathrm{Q}\rangle} / \partial v^{\mathrm{2D}}_{j(\mathrm{R})})$
(Eq. `\label{eqn:del_T}`, line 1823). -/
def dTotalForceStateDV2D {P : Type*} {NG : ℕ} (w : Fin NG → ℝ)
    (dTLayer : Fin NG → P → P → P → Fin 3 → Fin 3 → ℝ)
    (p q r : P) (i j : Fin 3) : ℝ :=
  ∑ I : Fin NG, w I * dTLayer I p q r i j

theorem dTotalForceStateDV2D_def {P : Type*} {NG : ℕ} (w : Fin NG → ℝ)
    (dTLayer : Fin NG → P → P → P → Fin 3 → Fin 3 → ℝ)
    (p q r : P) (i j : Fin 3) :
    dTotalForceStateDV2D w dTLayer p q r i j = ∑ I : Fin NG, w I * dTLayer I p q r i j := rfl

/-- Entry $K_{ij\langle\mathrm{P}-\mathrm{R}\rangle} = \sum_{\mathrm{Q}}
(\partial T_{i\langle\mathrm{P}-\mathrm{Q}\rangle}/\partial v^{\mathrm{2D}}_{j(\mathrm{R})} -
\partial T_{i\langle\mathrm{Q}-\mathrm{P}\rangle}/\partial v^{\mathrm{2D}}_{j(\mathrm{R})})
A_{(\mathrm{Q})} A_{(\mathrm{P})}$ of the tangent stiffness matrix
(Eqs. `\label{eqn:K_def}`, lines 1777, 1802). -/
def tangentStiffnessEntry {P : Type*} (s : Finset P) (area : P → ℝ)
    (dT : P → P → P → Fin 3 → Fin 3 → ℝ) (p r : P) (i j : Fin 3) : ℝ :=
  ∑ q ∈ s, (dT p q r i j - dT q p r i j) * area q * area p

theorem tangentStiffnessEntry_def {P : Type*} (s : Finset P) (area : P → ℝ)
    (dT : P → P → P → Fin 3 → Fin 3 → ℝ) (p r : P) (i j : Fin 3) :
    tangentStiffnessEntry s area dT p r i j =
      ∑ q ∈ s, (dT p q r i j - dT q p r i j) * area q * area p := rfl

/-- $3 \times 3$ nodal block $\mathbf{K}_{\langle\mathrm{P}-\mathrm{R}\rangle}$ of the tangent
stiffness matrix. -/
def tangentStiffnessMat {P : Type*} (s : Finset P) (area : P → ℝ)
    (dT : P → P → P → Fin 3 → Fin 3 → ℝ) (p r : P) : Mat3 :=
  Matrix.of fun i j ↦ tangentStiffnessEntry s area dT p r i j

theorem tangentStiffnessMat_def {P : Type*} (s : Finset P) (area : P → ℝ)
    (dT : P → P → P → Fin 3 → Fin 3 → ℝ) (p r : P) :
    tangentStiffnessMat s area dT p r =
      Matrix.of fun i j ↦ tangentStiffnessEntry s area dT p r i j := rfl

@[simp, grind =] theorem tangentStiffnessMat_apply {P : Type*} (s : Finset P) (area : P → ℝ)
    (dT : P → P → P → Fin 3 → Fin 3 → ℝ) (p r : P) (i j : Fin 3) :
    tangentStiffnessMat s area dT p r i j = tangentStiffnessEntry s area dT p r i j := rfl

/-! ### 3. Exact Fréchet differentiability and conservation properties of `K` -/

/-- Unit single-node velocity perturbation $\delta_{\mathrm{UR}} \mathbf{e}_j$ used to extract
partial derivatives $\partial(\cdot)/\partial v^{\mathrm{2D}}_{j(\mathrm{R})}$ from Fréchet
derivatives on `P → Vec3`. -/
noncomputable def unitNodePerturb {P : Type*} [DecidableEq P] (r : P) (j : Fin 3) :
    P → Vec3 :=
  fun u ↦ if u = r then WithLp.toLp 2 (Pi.single j (1 : ℝ)) else 0

theorem unitNodePerturb_def {P : Type*} [DecidableEq P] (r : P) (j : Fin 3) :
    unitNodePerturb r j = fun u ↦ if u = r then WithLp.toLp 2 (Pi.single j (1 : ℝ)) else 0 := rfl

private theorem unitNodePerturb_apply {P : Type*} [DecidableEq P] (r u : P) (j t : Fin 3) :
    unitNodePerturb r j u t = deltaIdx t j * deltaIdx u r := by
  unfold unitNodePerturb deltaIdx
  by_cases hur : u = r <;> simp [hur, eq_comm]

private theorem bondDiffState_unitNodePerturb {P : Type*} [DecidableEq P]
    (p q r : P) (j t : Fin 3) :
    bondDiffState (unitNodePerturb r j) p q t = deltaIdx t j * (deltaIdx q r - deltaIdx p r) := by
  rw [bondDiffState_def, PiLp.sub_apply, unitNodePerturb_apply, unitNodePerturb_apply]
  ring

private theorem discSpatialVelGrad3D_apply_lin {P : Type*} (s : Finset P) (area : P → ℝ)
    (hP xi3 : ℝ) (B1P B2P invFP : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3)
    (Φ : P → P → Fin 5 → ℝ) (v2D : P → Vec3) (p : P) (t v : Fin 3) :
    discSpatialVelGrad3D s area hP xi3 B1P B2P invFP B1DerivP B2DerivP Φ v2D p t v =
      ∑ w : Fin 3, (∑ u ∈ s, area u * ∑ l : Fin 3,
        shellBeta3D hP xi3 B1P B2P B1DerivP B2DerivP (Φ p u) t l w *
          bondDiffState v2D p u l) * invFP w v :=
  rfl

private noncomputable def discSpatialVelGrad3DLinear {P : Type*} (s : Finset P) (area : P → ℝ)
    (hP xi3 : ℝ) (B1P B2P invFP : Mat3) (B1DerivP B2DerivP : Fin 2 → Mat3)
    (Φ : P → P → Fin 5 → ℝ) (p : P) : (P → Vec3) →ₗ[ℝ] Mat3 where
  toFun v2D := discSpatialVelGrad3D s area hP xi3 B1P B2P invFP B1DerivP B2DerivP Φ v2D p
  map_add' v₁ v₂ := by
    ext t v
    rw [Matrix.add_apply, discSpatialVelGrad3D_apply_lin, discSpatialVelGrad3D_apply_lin,
      discSpatialVelGrad3D_apply_lin]
    simp only [bondDiffState_add, PiLp.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    ext t v'
    rw [RingHom.id_apply, Matrix.smul_apply, smul_eq_mul, discSpatialVelGrad3D_apply_lin,
      discSpatialVelGrad3D_apply_lin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [bondDiffState_smul, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Exact Fréchet derivative of `discSpatialVelGrad3D` along a single-node unit velocity
perturbation reproduces Eq. `\label{eqn:del-dv3Ddx}` when `r ∈ s`. -/
theorem hasFDerivAt_discSpatialVelGrad3D_single {P : Type*} [Finite P] [DecidableEq P]
    (s : Finset P) (area : P → ℝ) (h : P → ℝ) (xi3 : ℝ)
    (B1 B2 invF : P → Mat3) (B1Deriv B2Deriv : P → Fin 2 → Mat3)
    (Φ : P → P → Fin 5 → ℝ) (v2D : P → Vec3) {p r : P} (hr : r ∈ s) (t v j : Fin 3) :
    ∃ D : (P → Vec3) →L[ℝ] Mat3,
      HasFDerivAt
        (fun vel : P → Vec3 ↦
          discSpatialVelGrad3D s area (h p) xi3 (B1 p) (B2 p) (invF p)
            (B1Deriv p) (B2Deriv p) Φ vel p) D v2D ∧
      D (unitNodePerturb r j) t v =
        dNodeVelGradDV2D s area invF
          (fun p' q' ↦ shellBeta3D (h p') xi3 (B1 p') (B2 p') (B1Deriv p') (B2Deriv p') (Φ p' q'))
          p r t v j := by
  let _ := Fintype.ofFinite P
  let L := discSpatialVelGrad3DLinear s area (h p) xi3 (B1 p) (B2 p) (invF p)
    (B1Deriv p) (B2Deriv p) Φ p
  refine ⟨L.toContinuousLinearMap, L.toContinuousLinearMap.hasFDerivAt, ?_⟩
  change discSpatialVelGrad3D s area (h p) xi3 (B1 p) (B2 p) (invF p)
    (B1Deriv p) (B2Deriv p) Φ (unitNodePerturb r j) p t v = _
  rw [discSpatialVelGrad3D_apply_lin, dNodeVelGradDV2D_def]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [mul_comm (invF p w v)]
  congr 1
  simp only [bondDiffState_unitNodePerturb]
  have hsplit :
      (∑ u ∈ s, area u * ∑ l : Fin 3,
        shellBeta3D (h p) xi3 (B1 p) (B2 p) (B1Deriv p) (B2Deriv p) (Φ p u) t l w *
          (deltaIdx l j * (deltaIdx u r - deltaIdx p r))) =
      ∑ u ∈ s,
        shellBeta3D (h p) xi3 (B1 p) (B2 p) (B1Deriv p) (B2Deriv p) (Φ p u) t j w * area u *
          (deltaIdx u r - deltaIdx p r) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hinner :
        (∑ l : Fin 3,
          shellBeta3D (h p) xi3 (B1 p) (B2 p) (B1Deriv p) (B2Deriv p) (Φ p u) t l w *
            (deltaIdx l j * (deltaIdx u r - deltaIdx p r))) =
        shellBeta3D (h p) xi3 (B1 p) (B2 p) (B1Deriv p) (B2Deriv p) (Φ p u) t j w *
          (deltaIdx u r - deltaIdx p r) := by
      simp only [← mul_assoc]
      rw [← Finset.sum_mul, sum_mul_deltaIdx Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hinner]
    ring
  rw [hsplit]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, mul_comm (deltaIdx p r), sum_mul_deltaIdx s r,
    ite_eq_left_iff.mpr fun hnr ↦ absurd hr hnr]

private noncomputable def bondVel3DDiscLinear {P : Type*} (s : Finset P) (area h : P → ℝ)
    (xi3 : ℝ) (dx1 dx2 : P → Vec3) (Φ : P → P → Fin 5 → ℝ) (p q : P) :
    (P → Vec3) →ₗ[ℝ] Vec3 where
  toFun v2D := bondVel3DDisc s area h xi3 dx1 dx2 v2D Φ p q
  map_add' v₁ v₂ := by
    ext t
    rw [bondVel3DDisc_eq_sum_shellGamma3D, bondVel3DDisc_eq_sum_shellGamma3D,
      bondVel3DDisc_eq_sum_shellGamma3D]
    simp only [vel2DState_add, PiLp.add_apply, PiLp.sub_apply, sum_vec3_apply_lin,
      PiLp.smul_apply, smul_eq_mul, matMulVec3_apply, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    ext t
    rw [bondVel3DDisc_eq_sum_shellGamma3D, bondVel3DDisc_eq_sum_shellGamma3D, RingHom.id_apply]
    simp only [vel2DState_smul, PiLp.add_apply, PiLp.sub_apply, sum_vec3_apply_lin,
      PiLp.smul_apply, smul_eq_mul, matMulVec3_apply]
    have hpull : ∀ a : P,
        (∑ r ∈ s, area r * ∑ j : Fin 3,
          shellGamma3D (h a) xi3 (shellAuxB1 (dx1 a) (dx2 a)) (shellAuxB2 (dx1 a) (dx2 a))
            (Φ a r) t j * (c * vel2DState v a r j)) =
        c * ∑ r ∈ s, area r * ∑ j : Fin 3,
          shellGamma3D (h a) xi3 (shellAuxB1 (dx1 a) (dx2 a)) (shellAuxB2 (dx1 a) (dx2 a))
            (Φ a r) t j * vel2DState v a r j := by
      intro a
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpull q, hpull p]
    ring

/-- Exact Fréchet derivative of `bondVel3DDisc` along a single-node unit velocity perturbation
reproduces Eq. `\label{eqn:del-bondv3D}` when `r ∈ s`. -/
theorem hasFDerivAt_bondVel3DDisc_single {P : Type*} [Finite P] [DecidableEq P]
    (s : Finset P) (area h : P → ℝ) (xi3 : ℝ) (dx1 dx2 v2D : P → Vec3)
    (Φ : P → P → Fin 5 → ℝ) {p q r : P} (hr : r ∈ s) (t j : Fin 3) :
    ∃ D : (P → Vec3) →L[ℝ] Vec3,
      HasFDerivAt (fun vel : P → Vec3 ↦ bondVel3DDisc s area h xi3 dx1 dx2 vel Φ p q) D v2D ∧
      D (unitNodePerturb r j) t =
        dBondVel3DDV2D s area
          (fun p' q' ↦ shellGamma3D (h p') xi3 (shellAuxB1 (dx1 p') (dx2 p'))
            (shellAuxB2 (dx1 p') (dx2 p')) (Φ p' q')) p q r t j := by
  let _ := Fintype.ofFinite P
  let L := bondVel3DDiscLinear s area h xi3 dx1 dx2 Φ p q
  refine ⟨L.toContinuousLinearMap, L.toContinuousLinearMap.hasFDerivAt, ?_⟩
  change bondVel3DDisc s area h xi3 dx1 dx2 (unitNodePerturb r j) Φ p q t = _
  rw [bondVel3DDisc_eq_sum_shellGamma3D, PiLp.add_apply, PiLp.sub_apply, sum_vec3_apply_lin,
    sum_vec3_apply_lin, dBondVel3DDV2D_def]
  have hv0 : vel2DState (unitNodePerturb r j) p q t =
      deltaIdx t j * (deltaIdx q r - deltaIdx p r) := by
    rw [vel2DState_def, ← bondDiffState_def, bondDiffState_unitNodePerturb]
  have hsum : ∀ a : P,
      (∑ u ∈ s, (area u • matMulVec3 (shellGamma3D (h a) xi3 (shellAuxB1 (dx1 a) (dx2 a))
        (shellAuxB2 (dx1 a) (dx2 a)) (Φ a u))
        (vel2DState (unitNodePerturb r j) a u)) t) =
      shellGamma3D (h a) xi3 (shellAuxB1 (dx1 a) (dx2 a))
        (shellAuxB2 (dx1 a) (dx2 a)) (Φ a r) t j * area r -
        deltaIdx a r * ∑ u ∈ s, shellGamma3D (h a) xi3 (shellAuxB1 (dx1 a) (dx2 a))
          (shellAuxB2 (dx1 a) (dx2 a)) (Φ a u) t j * area u := by
    intro a
    set G := fun u ↦ shellGamma3D (h a) xi3 (shellAuxB1 (dx1 a) (dx2 a))
      (shellAuxB2 (dx1 a) (dx2 a)) (Φ a u)
    have hterm : ∀ u ∈ s,
        (area u • matMulVec3 (G u) (vel2DState (unitNodePerturb r j) a u)) t =
        G u t j * area u * deltaIdx u r - deltaIdx a r * (G u t j * area u) := by
      intro u _
      rw [PiLp.smul_apply, smul_eq_mul, matMulVec3_apply]
      have hvel : ∀ l : Fin 3,
          vel2DState (unitNodePerturb r j) a u l =
            deltaIdx l j * (deltaIdx u r - deltaIdx a r) := fun l ↦ by
        rw [vel2DState_def, ← bondDiffState_def, bondDiffState_unitNodePerturb]
      have hsub :
          (∑ x : Fin 3, G u t x * vel2DState (unitNodePerturb r j) a u x) =
          (∑ x : Fin 3, G u t x * deltaIdx x j) * deltaIdx u r -
          (∑ x : Fin 3, G u t x * deltaIdx x j) * deltaIdx a r := by
        simp only [hvel, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        congr 1 <;> exact Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hsub, sum_mul_deltaIdx Finset.univ j]
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_mul_deltaIdx s r, ite_eq_left_iff.mpr fun hnr ↦ absurd hr hnr]
  rw [hv0, hsum q, hsum p]
  ring

private noncomputable def bondStabilizedVelGradLinear (x3DPQ : Vec3) :
    (Mat3 × Mat3 × Vec3) →ₗ[ℝ] Mat3 where
  toFun z := bondStabilizedVelGrad z.1 z.2.1 x3DPQ z.2.2
  map_add' z₁ z₂ := by
    ext t u
    simp only [bondStabilizedVelGrad_def, Prod.fst_add, Prod.snd_add, Matrix.add_apply,
      Matrix.smul_apply, outer3_apply, PiLp.add_apply, PiLp.sub_apply, matMulVec3_apply,
      smul_eq_mul, mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c z := by
    ext t u
    simp only [bondStabilizedVelGrad_def, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply,
      Matrix.add_apply, outer3_apply, PiLp.smul_apply, PiLp.sub_apply, matMulVec3_apply,
      RingHom.id_apply, smul_eq_mul]
    have hsum :
        (∑ x : Fin 3, 1 / 2 * (c * z.1 t x + c * z.2.1 t x) * x3DPQ x) =
        c * ∑ x : Fin 3, 1 / 2 * (z.1 t x + z.2.1 t x) * x3DPQ x := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    ring

/-- Exact Fréchet derivative of `bondStabilizedVelGrad` composed with differentiable node
velocity gradients and bond velocity state reproduces Eq. `\label{eqn:del-bondL}`. -/
theorem hasFDerivAt_bondStabilizedVelGrad_single {P : Type*} [Finite P] [DecidableEq P]
    {gradVP gradVQ : (P → Vec3) → Mat3} {v3DPQ : (P → Vec3) → Vec3}
    {DP DQ : (P → Vec3) →L[ℝ] Mat3} {Dv : (P → Vec3) →L[ℝ] Vec3}
    {v2D : P → Vec3} (hP : HasFDerivAt gradVP DP v2D) (hQ : HasFDerivAt gradVQ DQ v2D)
    (hv : HasFDerivAt v3DPQ Dv v2D) (x3DPQ : Vec3) (r : P) (t u j : Fin 3) :
    ∃ DL : (P → Vec3) →L[ℝ] Mat3,
      HasFDerivAt (fun vel : P → Vec3 ↦ bondStabilizedVelGrad (gradVP vel) (gradVQ vel) x3DPQ
        (v3DPQ vel)) DL v2D ∧
      DL (unitNodePerturb r j) t u =
        dBondStabilizedVelGradDV2D x3DPQ
          (fun t' j' ↦ Dv (unitNodePerturb r j') t')
          (fun t' v' j' ↦ DP (unitNodePerturb r j') t' v')
          (fun t' v' j' ↦ DQ (unitNodePerturb r j') t' v') t u j := by
  let _ := Fintype.ofFinite P
  let L := bondStabilizedVelGradLinear x3DPQ
  have hQv : HasFDerivAt (fun vel ↦ (gradVQ vel, v3DPQ vel)) (DQ.prod Dv) v2D :=
    HasFDerivAt.prodMk (f₁ := fun vel ↦ gradVQ vel) (f₂ := fun vel ↦ v3DPQ vel) hQ hv
  have htuple : HasFDerivAt (fun vel ↦ (gradVP vel, (gradVQ vel, v3DPQ vel)))
      (DP.prod (DQ.prod Dv)) v2D :=
    HasFDerivAt.prodMk (f₁ := fun vel ↦ gradVP vel)
      (f₂ := fun vel ↦ (gradVQ vel, v3DPQ vel)) hP hQv
  refine ⟨L.toContinuousLinearMap.comp (DP.prod (DQ.prod Dv)),
    L.toContinuousLinearMap.hasFDerivAt.comp v2D htuple, ?_⟩
  change bondStabilizedVelGrad (DP (unitNodePerturb r j)) (DQ (unitNodePerturb r j)) x3DPQ
    (Dv (unitNodePerturb r j)) t u = _
  rw [bondStabilizedVelGrad_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    outer3_apply, PiLp.sub_apply, dBondStabilizedVelGradDV2D_def, matMulVec3_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, deltaIdx]
  fin_cases u <;> simp <;> ring

private noncomputable def intForceLayerLinear {P : Type*} (s : Finset P) (area : P → ℝ)
    (invF : P → Mat3) (gamma : P → P → Mat3)
    (beta : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ) (p q : P) :
    ((P → P → Vec3) × (P → P → Mat3)) →ₗ[ℝ] Vec3 where
  toFun ab := intForceStateLayerDisc s area ab.1 ab.2 invF gamma beta p q
  map_add' ab₁ ab₂ := by
    ext i
    have hA :
        (∑ k : Fin 3, (∑ r ∈ s, area r * ((ab₁.1 r p).ofLp k + (ab₂.1 r p).ofLp k -
          ((ab₁.1 p r).ofLp k + (ab₂.1 p r).ofLp k))) * gamma p q k i) =
        (∑ k : Fin 3, (∑ r ∈ s, area r * ((ab₁.1 r p).ofLp k - (ab₁.1 p r).ofLp k)) *
          gamma p q k i) +
        (∑ k : Fin 3, (∑ r ∈ s, area r * ((ab₂.1 r p).ofLp k - (ab₂.1 p r).ofLp k)) *
          gamma p q k i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [← add_mul, ← Finset.sum_add_distrib]
      refine congrArg (· * gamma p q k i) (Finset.sum_congr rfl fun r _ ↦ by ring)
    have hB :
        (∑ l : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          (∑ r ∈ s, area r * (ab₁.2 p r l k + ab₂.2 p r l k + (ab₁.2 r p l k + ab₂.2 r p l k))) *
            beta p q l i m * invF p m k) =
        (∑ l : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          (∑ r ∈ s, area r * (ab₁.2 p r l k + ab₁.2 r p l k)) * beta p q l i m * invF p m k) +
        (∑ l : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
          (∑ r ∈ s, area r * (ab₂.2 p r l k + ab₂.2 r p l k)) * beta p q l i m * invF p m k) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [← add_mul, ← Finset.sum_add_distrib]
      refine congrArg (fun z ↦ z * beta p q l i m * invF p m k)
        (Finset.sum_congr rfl fun r _ ↦ by ring)
    simp only [intForceStateLayerDisc_apply, barAuxADisc_apply, barAuxBDisc_apply,
      Prod.fst_add, Prod.snd_add, Pi.add_apply, PiLp.add_apply, Matrix.add_apply]
    rw [hA, hB]
    ring
  map_smul' c ab := by
    ext i
    simp only [intForceStateLayerDisc_apply, barAuxADisc_apply, barAuxBDisc_apply,
      Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, PiLp.smul_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    simp only [mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring
    · refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ by ring

/-- Exact Fréchet derivative of `intForceStateLayerDisc` along a single-node unit velocity
perturbation reproduces Eq. `\label{eqn:del_T}`. -/
theorem hasFDerivAt_intForceStateLayerDisc_single {P : Type*} [Finite P] [DecidableEq P]
    (s : Finset P) (area : P → ℝ) (invF : P → Mat3) (gamma : P → P → Mat3)
    (beta : P → P → Fin 3 → Fin 3 → Fin 3 → ℝ)
    {aFn : (P → Vec3) → P → P → Vec3} {bFn : (P → Vec3) → P → P → Mat3}
    {Da : (P → Vec3) →L[ℝ] P → P → Vec3} {Db : (P → Vec3) →L[ℝ] P → P → Mat3}
    {v2D : P → Vec3} (ha : HasFDerivAt aFn Da v2D) (hb : HasFDerivAt bFn Db v2D)
    (p q r : P) (i j : Fin 3) :
    ∃ DT : (P → Vec3) →L[ℝ] Vec3,
      HasFDerivAt (fun vel : P → Vec3 ↦
        intForceStateLayerDisc s area (aFn vel) (bFn vel) invF gamma beta p q) DT v2D ∧
      DT (unitNodePerturb r j) i =
        dIntForceLayerDV2D s area invF gamma beta
          (fun p' q' i' j' ↦ Da (unitNodePerturb r j') p' q' i')
          (fun p' q' l' m' j' ↦ Db (unitNodePerturb r j') p' q' l' m') p q r i j := by
  let _ := Fintype.ofFinite P
  let L := intForceLayerLinear s area invF gamma beta p q
  have hab : HasFDerivAt (fun vel ↦ (aFn vel, bFn vel)) (Da.prod Db) v2D :=
    HasFDerivAt.prodMk (f₁ := fun vel ↦ aFn vel) (f₂ := fun vel ↦ bFn vel) ha hb
  refine ⟨L.toContinuousLinearMap.comp (Da.prod Db),
    L.toContinuousLinearMap.hasFDerivAt.comp v2D hab, ?_⟩
  change intForceStateLayerDisc s area (Da (unitNodePerturb r j)) (Db (unitNodePerturb r j))
    invF gamma beta p q i = _
  rw [dIntForceLayerDV2D_eq_direct, intForceStateLayerDisc_def, barAuxADisc_def, barAuxBDisc_def]
  simp only [sum_vec3_apply_lin, PiLp.smul_apply, PiLp.sub_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]

private noncomputable def staticResidualLinear {P : Type*} (s : Finset P) (area : P → ℝ)
    (p : P) : (P → P → Vec3) →ₗ[ℝ] Vec3 where
  toFun T := area p • nodalInternalForceDisc s area T p
  map_add' T₁ T₂ := by
    ext i
    simp only [PiLp.smul_apply, nodalInternalForceDisc_apply, Pi.add_apply, PiLp.add_apply,
      smul_eq_mul, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  map_smul' c T := by
    ext i
    simp only [PiLp.smul_apply, nodalInternalForceDisc_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- Main theorem of Appendix B: when `T` is Fréchet differentiable
with respect to the midsurface velocity field `v2D` (holding positions fixed), the static
residual `staticResidualDisc` is Fréchet differentiable and its exact partial derivative
$\partial R^{(k)}_{i(\mathrm{P})} / \partial v^{\mathrm{2D}}_{j(\mathrm{R})}$ equals
`tangentStiffnessEntry` (Eqs. `\label{eqn:K_def}`). -/
theorem hasFDerivAt_staticResidualDisc_single {P : Type*} [Finite P] [DecidableEq P]
    (s : Finset P) (area : P → ℝ) (b : P → Vec3)
    {TFn : (P → Vec3) → P → P → Vec3} {DT : (P → Vec3) →L[ℝ] P → P → Vec3}
    {v2D : P → Vec3} (hT : HasFDerivAt TFn DT v2D) (p r : P) (i j : Fin 3) :
    ∃ DR : (P → Vec3) →L[ℝ] Vec3,
      HasFDerivAt (fun vel : P → Vec3 ↦ staticResidualDisc s area (TFn vel) b p) DR v2D ∧
      DR (unitNodePerturb r j) i =
        tangentStiffnessEntry s area (fun p' q' r' i' j' ↦ DT (unitNodePerturb r' j') p' q' i')
          p r i j := by
  let _ := Fintype.ofFinite P
  let L := staticResidualLinear s area p
  have hshift :
      (fun vel : P → Vec3 ↦ staticResidualDisc s area (TFn vel) b p) =
        fun vel : P → Vec3 ↦ L (TFn vel) + area p • b p := by
    ext vel
    simp only [staticResidualDisc_def, L, staticResidualLinear, LinearMap.coe_mk, AddHom.coe_mk,
      smul_add]
  refine ⟨L.toContinuousLinearMap.comp DT, ?_, ?_⟩
  · rw [hshift]
    exact (L.toContinuousLinearMap.hasFDerivAt.comp v2D hT).add_const (area p • b p)
  · change (area p • nodalInternalForceDisc s area (DT (unitNodePerturb r j)) p) i = _
    rw [PiLp.smul_apply, nodalInternalForceDisc_apply, smul_eq_mul, tangentStiffnessEntry_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- Rigid-body velocity translation invariance: summing `tangentStiffnessEntry` over all
column nodes `r ∈ s` vanishes when bond sensitivities are invariant under uniform translations
($\sum_{r \in s} \partial T_{i\langle\mathrm{P}-\mathrm{Q}\rangle}/
\partial v^{\mathrm{2D}}_{j(\mathrm{R})} = 0$). -/
theorem sum_tangentStiffnessEntry_right_eq_zero {P : Type*} (s : Finset P) (area : P → ℝ)
    (dT : P → P → P → Fin 3 → Fin 3 → ℝ)
    (hRigid : ∀ p q i j, ∑ r ∈ s, dT p q r i j = 0) (p : P) (i j : Fin 3) :
    ∑ r ∈ s, tangentStiffnessEntry s area dT p r i j = 0 := by
  simp only [tangentStiffnessEntry_def]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  simp only [← Finset.sum_mul, Finset.sum_sub_distrib, hRigid, sub_self, zero_mul]

/-- Linear momentum conservation of the tangent stiffness matrix: summing `tangentStiffnessEntry`
over all row nodes `p ∈ s` vanishes identically because internal bond force variations cancel
pairwise. -/
theorem sum_tangentStiffnessEntry_left_eq_zero {P : Type*} (s : Finset P) (area : P → ℝ)
    (dT : P → P → P → Fin 3 → Fin 3 → ℝ) (r : P) (i j : Fin 3) :
    ∑ p ∈ s, tangentStiffnessEntry s area dT p r i j = 0 := by
  simp only [tangentStiffnessEntry_def, sub_mul, Finset.sum_sub_distrib]
  have hswap :
      (∑ p ∈ s, ∑ q ∈ s, dT q p r i j * area q * area p) =
        ∑ p ∈ s, ∑ q ∈ s, dT p q r i j * area q * area p := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hswap, sub_self]

end Papers.arxiv_2107_13062
