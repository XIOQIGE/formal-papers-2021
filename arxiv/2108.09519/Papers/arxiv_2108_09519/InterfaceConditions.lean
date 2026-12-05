module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Xia, Jeffrey W. Banks, William D.
   Henshaw, Alexander V. Kildishev, Gregor Kovačič, Ludmila J. Prokopeva, Donald W. Schwendeman,
   "High-order accurate schemes for Maxwell's equations with nonlinear active media and material
   interfaces", arXiv:2108.09519, https://arxiv.org/abs/2108.09519, DOI:
   https://doi.org/10.1016/j.jcp.2022.111051. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09519.GoverningEquations
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Material Interface Jump Conditions, Compatibility Conditions, and Ghost-Point Systems

Formalization of the primary Maxwell–MLA interface jump conditions (Section 2), the
time-differentiated second-order and fourth-order compatibility jump conditions (Section 3.3),
the 3D normal–tangential projector equivalence (Section 3.3.2, Remark 3.1), and the local
$4 \times 4$ Cartesian ghost-point linear system (Appendix E).

## Main declarations

* `Papers.arxiv_2108_09519.cross3`, `Papers.arxiv_2108_09519.interfaceJump`: 3D vector
  cross product on `Euclid3` and interface jump operator $[f]_I = f_L - f_R$.
* `Papers.arxiv_2108_09519.PrimaryInterfaceJump`,
  `Papers.arxiv_2108_09519.DerivedPrimaryInterfaceJump`,
  `Papers.arxiv_2108_09519.FourthOrderAdditionalInterfaceJump`: primary and PDE-derived
  second- and fourth-order jump conditions.
* `Papers.arxiv_2108_09519.derivedPrimaryInterfaceJump_of_pde`,
  `Papers.arxiv_2108_09519.derivedFourthOrderInterfaceJump_of_pde`: derivation of spatial
  compatibility jump conditions from time differentiation and Maxwell's equations.
* `Papers.arxiv_2108_09519.tangentialProj`,
  `Papers.arxiv_2108_09519.normal_add_tangentialProj_eq_zero_iff`,
  `Papers.arxiv_2108_09519.ic4_iff_ic4_3d`: 3D equivalence between the eight fourth-order
  interface conditions and the four combined vector equations (Section 3.3.2, Remark 3.1).
* `Papers.arxiv_2108_09519.cartesianInterfaceMatrix2DVertical`,
  `Papers.arxiv_2108_09519.cartesianInterfaceMatrix2DVertical_det`,
  `Papers.arxiv_2108_09519.cartesianInterfaceMatrix2DVertical_isUnit_det`: local $4 \times 4$
  Cartesian ghost-point system and nonsingularity proof.

## Source correspondence

* Section 2 (`tex/eqns.tex`, primary interface jump conditions)
* Section 3.3 (`tex/interface.tex`, primary, derived, and fourth-order jump conditions; Remark 3.1)
* Appendix E (`tex/mlaInterfaceAlgorithmOrder2.tex`, lines 104–190)

## Formalization notes

* The fourth-order normal compatibility condition in Section 3.3.2 (`tex/interface.tex`, line 97)
  writes $[\mathbf{n}\cdot \varepsilon_0(c^4 \Delta^2\mathbf{E} - c^2\Delta
  \partial_t^2\mathbf{P})]_I = 0$, whereas differentiating $\varepsilon_0 \partial_t^2\mathbf{E}
  + \partial_t^2\mathbf{P} = \varepsilon_0 c^2 \Delta\mathbf{E}$ gives
  $\varepsilon_0 \partial_t^4\mathbf{E} + \partial_t^4\mathbf{P} = \varepsilon_0 c^4 \Delta^2
  \mathbf{E} - c^2 \Delta \partial_t^2\mathbf{P}$ (without $\varepsilon_0$ multiplying
  $c^2 \Delta \partial_t^2\mathbf{P}$). `FourthOrderAdditionalInterfaceJump.jump_add_2` and
  `derivedFourthOrderInterfaceJump_of_pde` use the exact compatibility identity, and
  `paper_eqn_add_ic_2_false` (`ExamplesAndCounterexamples.lean`) witnesses the discrepancy.
-/

public section

namespace Papers.arxiv_2108_09519

/-- Standard 3D cross product $\mathbf{u} \times \mathbf{v}$ on `Euclid3`. -/
@[expose] noncomputable def cross3 (u v : Euclid3) : Euclid3 :=
  WithLp.toLp 2
    ![u 1 * v 2 - u 2 * v 1,
      u 2 * v 0 - u 0 * v 2,
      u 0 * v 1 - u 1 * v 0]

@[simp]
lemma cross3_apply_zero (u v : Euclid3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl

@[simp]
lemma cross3_apply_one (u v : Euclid3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl

@[simp]
lemma cross3_apply_two (u v : Euclid3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Linearity of `cross3` in the second argument: $\mathbf{n} \times (\mathbf{u} - \mathbf{v}) =
\mathbf{n} \times \mathbf{u} - \mathbf{n} \times \mathbf{v}$. -/
lemma cross3_sub_right (n u v : Euclid3) :
    cross3 n (u - v) = cross3 n u - cross3 n v := by
  ext i
  fin_cases i <;> simp <;> ring

/-- Interface jump operator $[f]_I = f_L - f_R$ across a material interface (`tex/eqns.tex`,
`\label{eqn:primary-ic}`). -/
@[expose] def interfaceJump {V : Type*} [Sub V] (fL fR : V) : V :=
  fL - fR

lemma interfaceJump_def {V : Type*} [Sub V] (fL fR : V) :
    interfaceJump fL fR = fL - fR := rfl

@[simp]
lemma interfaceJump_eq_zero_iff {V : Type*} [AddGroup V] (fL fR : V) :
    interfaceJump fL fR = 0 ↔ fL = fR :=
  sub_eq_zero

/-- Primary Maxwell–MLA interface jump conditions (`tex/eqns.tex`, `\label{eqn:primary-ic}`):
$[\mathbf{n} \times \mathbf{E}]_I = 0$,
$[\mathbf{n} \cdot (\varepsilon_0 \mathbf{E} + \mathbf{P})]_I = 0$,
$[\mu_0^{-1} \mathbf{n} \times (\nabla \times \mathbf{E})]_I = 0$,
$[\nabla \cdot \mathbf{E}]_I = 0$. -/
structure PrimaryInterfaceJump (n : Euclid3)
    (epsL epsR muL muR : ℝ)
    (EL ER PL PR curlEL curlER : Euclid3)
    (divEL divER : ℝ) : Prop where
  /-- Tangential electric-field continuity `\eqref{eqn:ic-1}`. -/
  jump_cross_E : interfaceJump (cross3 n EL) (cross3 n ER) = 0
  /-- Normal electric-displacement continuity `\eqref{eqn:ic-2}`. -/
  jump_dot_D : interfaceJump
    (inner ℝ n (epsL • EL + PL)) (inner ℝ n (epsR • ER + PR)) = 0
  /-- Tangential magnetic-field rate continuity `\eqref{eqn:ic-3}`. -/
  jump_cross_curl_E : interfaceJump
    (muL⁻¹ • cross3 n curlEL) (muR⁻¹ • cross3 n curlER) = 0
  /-- Divergence continuity `\eqref{eqn:ic-4}`. -/
  jump_div_E : interfaceJump divEL divER = 0

/-- Spatial primary interface jump conditions obtained by differentiating `\eqref{eqn:ic-1}` and
`\eqref{eqn:ic-2}` twice in time and substituting Maxwell's equations (`tex/interface.tex`,
`\label{eq:ic-primary}`). -/
structure DerivedPrimaryInterfaceJump (n : Euclid3)
    (epsL epsR muL muR cL cR : ℝ)
    (lapEL lapER dttPL dttPR curlEL curlER : Euclid3)
    (divEL divER : ℝ) : Prop where
  /-- Time-differentiated tangential jump `\eqref{eqn:ic-1-primary}`. -/
  jump_cross_wave : interfaceJump
    (cross3 n (cL ^ 2 • lapEL - epsL⁻¹ • dttPL))
    (cross3 n (cR ^ 2 • lapER - epsR⁻¹ • dttPR)) = 0
  /-- Time-differentiated normal jump `\eqref{eqn:ic-2-primary}`. -/
  jump_dot_lap : interfaceJump
    (inner ℝ n ((epsL * cL ^ 2) • lapEL))
    (inner ℝ n ((epsR * cR ^ 2) • lapER)) = 0
  /-- Tangential curl jump `\eqref{eqn:ic-3-primary}`. -/
  jump_cross_curl_E : interfaceJump
    (muL⁻¹ • cross3 n curlEL) (muR⁻¹ • cross3 n curlER) = 0
  /-- Divergence jump `\eqref{eqn:ic-4-primary}`. -/
  jump_div_E : interfaceJump divEL divER = 0

/-- Compatibility derivation of `\eqref{eq:ic-primary}` from second time derivatives of
`\eqref{eqn:ic-1}` and `\eqref{eqn:ic-2}` together with Maxwell's PDE
$\partial_t^2 \mathbf{E} = c^2 \Delta \mathbf{E} - \varepsilon_0^{-1} \partial_t^2 \mathbf{P}$
(`tex/interface.tex`, lines 12–27). -/
theorem derivedPrimaryInterfaceJump_of_pde (n : Euclid3)
    {epsL epsR muL muR cL cR : ℝ} (hepsL : epsL ≠ 0) (hepsR : epsR ≠ 0)
    {dttEL dttER lapEL lapER dttPL dttPR curlEL curlER : Euclid3}
    {divEL divER : ℝ}
    (hpdeL : dttEL = cL ^ 2 • lapEL - epsL⁻¹ • dttPL)
    (hpdeR : dttER = cR ^ 2 • lapER - epsR⁻¹ • dttPR)
    (h_dtt_cross : interfaceJump (cross3 n dttEL) (cross3 n dttER) = 0)
    (h_dtt_dot : interfaceJump
      (inner ℝ n (epsL • dttEL + dttPL)) (inner ℝ n (epsR • dttER + dttPR)) = 0)
    (h_curl : interfaceJump (muL⁻¹ • cross3 n curlEL) (muR⁻¹ • cross3 n curlER) = 0)
    (h_div : interfaceJump divEL divER = 0) :
    DerivedPrimaryInterfaceJump n epsL epsR muL muR cL cR
      lapEL lapER dttPL dttPR curlEL curlER divEL divER := by
  refine
    { jump_cross_wave := ?_
      jump_dot_lap := ?_
      jump_cross_curl_E := h_curl
      jump_div_E := h_div }
  · rwa [← hpdeL, ← hpdeR]
  · have hL : epsL • dttEL + dttPL = (epsL * cL ^ 2) • lapEL := by
      rw [hpdeL, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hepsL, one_smul, sub_add_cancel]
    have hR : epsR • dttER + dttPR = (epsR * cR ^ 2) • lapER := by
      rw [hpdeR, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hepsR, one_smul, sub_add_cancel]
    rwa [← hL, ← hR]

/-- Additional four fourth-order interface jump conditions (`tex/interface.tex`,
`\label{eqn:add-ic}`). -/
structure FourthOrderAdditionalInterfaceJump (n : Euclid3)
    (epsL epsR muL muR cL cR : ℝ)
    (lap2EL lap2ER lapDttPL lapDttPR dttttPL dttttPR
      curlLapEL curlLapER curlDttPL curlDttPR : Euclid3)
    (divLapEL divLapER divDttPL divDttPR : ℝ) : Prop where
  /-- Fourth-order tangential biharmonic–polarization jump `\eqref{eqn:add-ic-1}`. -/
  jump_add_1 : interfaceJump
    (cross3 n (cL ^ 4 • lap2EL - (cL ^ 2 * epsL⁻¹) • lapDttPL - epsL⁻¹ • dttttPL))
    (cross3 n (cR ^ 4 • lap2ER - (cR ^ 2 * epsR⁻¹) • lapDttPR - epsR⁻¹ • dttttPR)) = 0
  /-- Fourth-order normal biharmonic–polarization jump (repaired `\eqref{eqn:add-ic-2}`:
  $[\mathbf{n} \cdot (\varepsilon_0 c^4 \Delta^2 \mathbf{E} - c^2 \Delta \partial_t^2
  \mathbf{P})]_I = 0$). -/
  jump_add_2 : interfaceJump
    (inner ℝ n ((epsL * cL ^ 4) • lap2EL - cL ^ 2 • lapDttPL))
    (inner ℝ n ((epsR * cR ^ 4) • lap2ER - cR ^ 2 • lapDttPR)) = 0
  /-- Fourth-order tangential curl-wave jump `\eqref{eqn:add-ic-3}`. -/
  jump_add_3 : interfaceJump
    (muL⁻¹ • cross3 n (cL ^ 2 • curlLapEL - epsL⁻¹ • curlDttPL))
    (muR⁻¹ • cross3 n (cR ^ 2 • curlLapER - epsR⁻¹ • curlDttPR)) = 0
  /-- Fourth-order divergence-wave jump `\eqref{eqn:add-ic-4}`. -/
  jump_add_4 : interfaceJump
    (cL ^ 2 * divLapEL - epsL⁻¹ * divDttPL)
    (cR ^ 2 * divLapER - epsR⁻¹ * divDttPR) = 0

/-- Compatibility derivation of `\eqref{eqn:add-ic}` (`tex/interface.tex`, lines 84–101) from
the time-differentiated primary jump conditions
`[\mathbf{n} \times \partial_t^4 \mathbf{E}]_I = 0`,
`[\mathbf{n} \cdot (\varepsilon_0 \partial_t^4 \mathbf{E} + \partial_t^4 \mathbf{P})]_I = 0`,
`[\mu_0^{-1} \mathbf{n} \times (\nabla \times \partial_t^2 \mathbf{E})]_I = 0`,
`[\nabla \cdot \partial_t^2 \mathbf{E}]_I = 0`, and Maxwell's wave equations
$\partial_t^2 \mathbf{E} = c^2 \Delta \mathbf{E} - \varepsilon_0^{-1} \partial_t^2 \mathbf{P}$
and
$\partial_t^4 \mathbf{E} = c^4 \Delta^2 \mathbf{E} - c^2 \varepsilon_0^{-1}
\Delta \partial_t^2 \mathbf{P} - \varepsilon_0^{-1} \partial_t^4 \mathbf{P}$
(repairing the missing $\varepsilon_0^{-1}$ factor on $\Delta \partial_t^2 \mathbf{P}$ in
`\eqref{eqn:add-ic-2}`). -/
theorem derivedFourthOrderInterfaceJump_of_pde (n : Euclid3)
    {epsL epsR muL muR cL cR : ℝ} (hepsL : epsL ≠ 0) (hepsR : epsR ≠ 0)
    {dttttEL dttttER lap2EL lap2ER lapDttPL lapDttPR dttttPL dttttPR
      curlDttEL curlDttER curlLapEL curlLapER curlDttPL curlDttPR : Euclid3}
    {divDttEL divDttER divLapEL divLapER divDttPL divDttPR : ℝ}
    (hpde4L : dttttEL = cL ^ 4 • lap2EL - (cL ^ 2 * epsL⁻¹) • lapDttPL - epsL⁻¹ • dttttPL)
    (hpde4R : dttttER = cR ^ 4 • lap2ER - (cR ^ 2 * epsR⁻¹) • lapDttPR - epsR⁻¹ • dttttPR)
    (hcurlL : curlDttEL = cL ^ 2 • curlLapEL - epsL⁻¹ • curlDttPL)
    (hcurlR : curlDttER = cR ^ 2 • curlLapER - epsR⁻¹ • curlDttPR)
    (hdivL : divDttEL = cL ^ 2 * divLapEL - epsL⁻¹ * divDttPL)
    (hdivR : divDttER = cR ^ 2 * divLapER - epsR⁻¹ * divDttPR)
    (h_dtttt_cross : interfaceJump (cross3 n dttttEL) (cross3 n dttttER) = 0)
    (h_dtttt_dot : interfaceJump
      (inner ℝ n (epsL • dttttEL + dttttPL)) (inner ℝ n (epsR • dttttER + dttttPR)) = 0)
    (h_dtt_curl : interfaceJump (muL⁻¹ • cross3 n curlDttEL) (muR⁻¹ • cross3 n curlDttER) = 0)
    (h_dtt_div : interfaceJump divDttEL divDttER = 0) :
    FourthOrderAdditionalInterfaceJump n epsL epsR muL muR cL cR
      lap2EL lap2ER lapDttPL lapDttPR dttttPL dttttPR
      curlLapEL curlLapER curlDttPL curlDttPR divLapEL divLapER divDttPL divDttPR := by
  refine
    { jump_add_1 := ?_
      jump_add_2 := ?_
      jump_add_3 := ?_
      jump_add_4 := ?_ }
  · rwa [← hpde4L, ← hpde4R]
  · have hL : epsL • dttttEL + dttttPL = (epsL * cL ^ 4) • lap2EL - cL ^ 2 • lapDttPL := by
      rw [hpde4L, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
      have hmul : epsL * (cL ^ 2 * epsL⁻¹) = cL ^ 2 := by
        rw [mul_left_comm, mul_inv_cancel₀ hepsL, mul_one]
      rw [hmul, mul_inv_cancel₀ hepsL, one_smul, sub_add_cancel]
    have hR : epsR • dttttER + dttttPR = (epsR * cR ^ 4) • lap2ER - cR ^ 2 • lapDttPR := by
      rw [hpde4R, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
      have hmul : epsR * (cR ^ 2 * epsR⁻¹) = cR ^ 2 := by
        rw [mul_left_comm, mul_inv_cancel₀ hepsR, mul_one]
      rw [hmul, mul_inv_cancel₀ hepsR, one_smul, sub_add_cancel]
    rwa [← hL, ← hR]
  · rwa [← hcurlL, ← hcurlR]
  · rwa [← hdivL, ← hdivR]

/-- Tangential projection $(I - \mathbf{n}\mathbf{n}^T)\mathbf{v} =
\mathbf{v} - (\mathbf{n} \cdot \mathbf{v})\mathbf{n}$ orthogonal to $\mathbf{n} \in \mathbb{R}^3$
(`tex/interface.tex`, `\label{eqn:ic4-3d}`). -/
@[expose] noncomputable def tangentialProj (n v : Euclid3) : Euclid3 :=
  v - (inner ℝ n v) • n

/-- For a unit normal $\mathbf{n} \in \mathbb{R}^3$ ($\|\mathbf{n}\| = 1$),
$\mathbf{n} \times \mathbf{v} = 0$ if and only if $(I - \mathbf{n}\mathbf{n}^T)\mathbf{v} = 0$. -/
theorem cross3_eq_zero_iff_tangentialProj_eq_zero {n v : Euclid3} (hn : ‖n‖ = 1) :
    cross3 n v = 0 ↔ tangentialProj n v = 0 := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
  have hinner : inner ℝ n v = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_three, RCLike.inner_apply, mul_comm]
  constructor
  · intro hcross
    have hc0 : n 1 * v 2 - n 2 * v 1 = 0 := congr_arg (fun w : Euclid3 ↦ w 0) hcross
    have hc1 : n 2 * v 0 - n 0 * v 2 = 0 := congr_arg (fun w : Euclid3 ↦ w 1) hcross
    have hc2 : n 0 * v 1 - n 1 * v 0 = 0 := congr_arg (fun w : Euclid3 ↦ w 2) hcross
    ext i
    fin_cases i
    · simp only [tangentialProj, hinner, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      calc
        v 0 - (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 0
          = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * v 0 -
              (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 0 := by rw [hn_sq, one_mul]
        _ = n 1 * (n 1 * v 0 - n 0 * v 1) + n 2 * (n 2 * v 0 - n 0 * v 2) := by ring
        _ = n 1 * (- (n 0 * v 1 - n 1 * v 0)) + n 2 * (n 2 * v 0 - n 0 * v 2) := by ring
        _ = 0 := by rw [hc2, hc1]; ring
    · simp only [tangentialProj, hinner, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      calc
        v 1 - (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 1
          = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * v 1 -
              (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 1 := by rw [hn_sq, one_mul]
        _ = n 0 * (n 0 * v 1 - n 1 * v 0) + n 2 * (n 2 * v 1 - n 1 * v 2) := by ring
        _ = n 0 * (n 0 * v 1 - n 1 * v 0) + n 2 * (- (n 1 * v 2 - n 2 * v 1)) := by ring
        _ = 0 := by rw [hc2, hc0]; ring
    · simp only [tangentialProj, hinner, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      calc
        v 2 - (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 2
          = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * v 2 -
              (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 2 := by rw [hn_sq, one_mul]
        _ = n 0 * (n 0 * v 2 - n 2 * v 0) + n 1 * (n 1 * v 2 - n 2 * v 1) := by ring
        _ = n 0 * (- (n 2 * v 0 - n 0 * v 2)) + n 1 * (n 1 * v 2 - n 2 * v 1) := by ring
        _ = 0 := by rw [hc1, hc0]; ring
  · intro hproj
    have hp0 : v 0 - (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 0 = 0 := by
      simpa [tangentialProj, hinner] using congr_arg (fun w : Euclid3 ↦ w 0) hproj
    have hp1 : v 1 - (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 1 = 0 := by
      simpa [tangentialProj, hinner] using congr_arg (fun w : Euclid3 ↦ w 1) hproj
    have hp2 : v 2 - (n 0 * v 0 + n 1 * v 1 + n 2 * v 2) * n 2 = 0 := by
      simpa [tangentialProj, hinner] using congr_arg (fun w : Euclid3 ↦ w 2) hproj
    let c := n 0 * v 0 + n 1 * v 1 + n 2 * v 2
    have hv0 : v 0 = c * n 0 := sub_eq_zero.mp hp0
    have hv1 : v 1 = c * n 1 := sub_eq_zero.mp hp1
    have hv2 : v 2 = c * n 2 := sub_eq_zero.mp hp2
    ext i
    fin_cases i <;> simp [cross3, hv0, hv1, hv2] <;> ring

/-- Orthogonal decomposition equivalence for a unit normal $\mathbf{n} \in \mathbb{R}^3$:
$s\,\mathbf{n} + (I - \mathbf{n}\mathbf{n}^T)\mathbf{v} = 0$ if and only if $s = 0$ and
$\mathbf{n} \times \mathbf{v} = 0$ (`tex/interface.tex`, Remark `\label{eqn:ic4-3d}`). -/
theorem normal_add_tangentialProj_eq_zero_iff {n v : Euclid3} (hn : ‖n‖ = 1) (s : ℝ) :
    s • n + tangentialProj n v = 0 ↔ s = 0 ∧ cross3 n v = 0 := by
  have hnn : inner ℝ n n = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have horth : inner ℝ n (tangentialProj n v) = 0 := by
    simp [tangentialProj, inner_sub_right, inner_smul_right, hn]
  constructor
  · intro hsum
    have hs : s = 0 := by
      have hdot := congr_arg (fun w : Euclid3 ↦ inner ℝ n w) hsum
      simp only [inner_add_right, inner_smul_right, hnn, mul_one, horth, add_zero,
        inner_zero_right] at hdot
      exact hdot
    have hproj : tangentialProj n v = 0 := by
      simpa [hs] using hsum
    exact ⟨hs, (cross3_eq_zero_iff_tangentialProj_eq_zero hn).mpr hproj⟩
  · rintro ⟨hs, hcross⟩
    have hproj : tangentialProj n v = 0 :=
      (cross3_eq_zero_iff_tangentialProj_eq_zero hn).mp hcross
    simp [hs, hproj]

/-- Equivalence in 3D between the eight scalar/cross-product interface jump conditions
`\eqref{eqn:ic4-1}`–`\eqref{eqn:ic4-8}` and the four combined normal–tangential vector jump
equations `\eqref{eqn:ic4-3d-1}`–`\eqref{eqn:ic4-3d-4}` (`tex/interface.tex`, Remark
`\label{eqn:ic4-3d}`). -/
theorem ic4_iff_ic4_3d {n : Euclid3} (hn : ‖n‖ = 1)
    (s1 s2 s3 s4 : ℝ) (v1 v2 v3 v4 : Euclid3) :
    (cross3 n v1 = 0 ∧ s1 = 0 ∧ cross3 n v2 = 0 ∧ s2 = 0 ∧
     cross3 n v3 = 0 ∧ s3 = 0 ∧ cross3 n v4 = 0 ∧ s4 = 0) ↔
    (s2 • n + tangentialProj n v2 = 0 ∧
     s1 • n + tangentialProj n v1 = 0 ∧
     s4 • n + tangentialProj n v4 = 0 ∧
     s3 • n + tangentialProj n v3 = 0) := by
  rw [normal_add_tangentialProj_eq_zero_iff hn,
      normal_add_tangentialProj_eq_zero_iff hn,
      normal_add_tangentialProj_eq_zero_iff hn,
      normal_add_tangentialProj_eq_zero_iff hn]
  tauto

/-- Local $4 \times 4$ linear system matrix for second-order Cartesian vertical interfaces
(`tex/mlaInterfaceAlgorithmOrder2.tex`, lines 109–144). -/
noncomputable def cartesianInterfaceMatrix2DVertical
    (is1 js1 dx1 dx2 mu1 mu2 beta1 epsmu1 beta2 epsmu2 : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![-is1 / (2 * dx1), 0, js1 / (2 * dx2), 0],
      ![0, -is1 / (2 * dx1), 0, js1 / (2 * dx2)],
      ![1 / (dx1 ^ 2 * mu1), 0, -1 / (dx2 ^ 2 * mu2), 0],
      ![0, (beta1 / epsmu1) / dx1 ^ 2, 0, -(beta2 / epsmu2) / dx2 ^ 2]]

/-- Exact determinant formula for the $4 \times 4$ local Cartesian interface matrix
`cartesianInterfaceMatrix2DVertical`. -/
theorem cartesianInterfaceMatrix2DVertical_det
    (is1 js1 dx1 dx2 mu1 mu2 beta1 epsmu1 beta2 epsmu2 : ℝ) :
    (cartesianInterfaceMatrix2DVertical is1 js1 dx1 dx2 mu1 mu2 beta1 epsmu1 beta2 epsmu2).det =
      (is1 / (2 * dx1 * dx2 ^ 2 * mu2) - js1 / (2 * dx2 * dx1 ^ 2 * mu1)) *
      (is1 * (beta2 / epsmu2) / (2 * dx1 * dx2 ^ 2) -
        js1 * (beta1 / epsmu1) / (2 * dx2 * dx1 ^ 2)) := by
  simp [cartesianInterfaceMatrix2DVertical, Matrix.det_succ_row_zero,
    Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove]
  ring

/-- With outward grid signs $i_{s1} = -1$, $j_{s1} = 1$ and positive mesh/material parameters,
the local $4 \times 4$ Cartesian interface system matrix has strictly positive determinant and is
therefore uniquely invertible (`tex/mlaInterfaceAlgorithmOrder2.tex`, lines 206–212). -/
theorem cartesianInterfaceMatrix2DVertical_isUnit_det
    {dx1 dx2 mu1 mu2 beta1 epsmu1 beta2 epsmu2 : ℝ}
    (hdx1 : 0 < dx1) (hdx2 : 0 < dx2) (hmu1 : 0 < mu1) (hmu2 : 0 < mu2)
    (hb1 : 0 < beta1) (he1 : 0 < epsmu1) (hb2 : 0 < beta2) (he2 : 0 < epsmu2) :
    IsUnit (cartesianInterfaceMatrix2DVertical (-1) 1 dx1 dx2 mu1 mu2
      beta1 epsmu1 beta2 epsmu2).det := by
  rw [cartesianInterfaceMatrix2DVertical_det]
  have h1 : (-1 : ℝ) / (2 * dx1 * dx2 ^ 2 * mu2) - 1 / (2 * dx2 * dx1 ^ 2 * mu1) < 0 := by
    have ha : (-1 : ℝ) / (2 * dx1 * dx2 ^ 2 * mu2) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) (by positivity)
    have hb : 0 < 1 / (2 * dx2 * dx1 ^ 2 * mu1) := by positivity
    linarith
  have h2 : (-1 : ℝ) * (beta2 / epsmu2) / (2 * dx1 * dx2 ^ 2) -
      1 * (beta1 / epsmu1) / (2 * dx2 * dx1 ^ 2) < 0 := by
    have hdiv : 0 < beta2 / epsmu2 := div_pos hb2 he2
    have ha : (-1 : ℝ) * (beta2 / epsmu2) / (2 * dx1 * dx2 ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hb : 0 < 1 * (beta1 / epsmu1) / (2 * dx2 * dx1 ^ 2) := by positivity
    linarith
  exact IsUnit.mk0 _ (ne_of_gt (mul_pos_of_neg_of_neg h1 h2))

end Papers.arxiv_2108_09519
