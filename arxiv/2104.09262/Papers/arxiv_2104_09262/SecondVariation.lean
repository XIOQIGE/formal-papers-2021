module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Jirásek, Emma La Malfa Ribolla,
   Martin Horák, "Efficient formulation of a geometrically nonlinear beam element",
   arXiv:2104.09262v1, https://arxiv.org/abs/2104.09262. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_09262.FundamentalEquations
public import Papers.arxiv_2104_09262.Kinematics

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Uniform Axial Compression and Second Variation of the Beam Potential Energy

Formalization in Lean under standard Lean axioms of the uniform axial compression equilibrium
state, the geometrically exact Biot-strain and curvature total potential energy functional,
the integration bridges to the two-dimensional fiber kinematics and first-order fundamental beam
ODE system, the Appendix B sign counterexample for the printed uniform compression displacement
formula, and the exact second Gateaux derivative $\delta^2 E_p(\delta u_s, \delta w_s)$ from
Jirásek, La Malfa Ribolla, and Horák (`arXiv:2104.09262v1`).

## Main declarations

* `uniformCompressionStretch`, `uniformCompressionDispU`, `uniformCompressionDispW`,
  `sourceUniformCompressionDispU`, `beamCenterlineCurvature`, `beamPotentialEnergy`,
  `secondVariationUniformCompression`, `secondVariationUniformCompression_eq_integral`.
* `uniformCompression_hasDerivAt_and_stretch`, `erratum_sourceUniformCompression_counterexample`,
  `secondVariation_uniformCompression_eq`.
* `deriv_rotation_eq_beamCenterlineCurvature`, `beamPotentialEnergy_eq_beamStrainEnergy_sub_work`,
  `uniformCompression_isFundamentalBeamODE`.

## Source correspondence

* Section 2.1--2.3 (`\label{eq:Ep}`, `\label{e212}`--`\label{e214}`), Section 4.3, and Appendix
  B (`\label{appC}`, lines 2381--2418): kinematic and potential-energy bridges, uniform axial
  compression ODE solution, and second Gateaux variation of the beam potential energy.

## Formalization Notes

* In Appendix B (line 2395 of `wileyNJD-AMA.tex`), the uniform compression axial displacement is
  written as $u_s(x) = (\lambda_s - 1)(L - x)$ with $\lambda_s = 1 - P/EA < 1$, giving
  $u_s'(x) = P/EA > 0$, $u_s(0) = -PL/EA < 0$, and centerline stretch $1 + P/EA \ne \lambda_s$.
  The equilibrium state is $u_s(x) = (1 - \lambda_s)(L - x) = (P/EA)(L - x)$, formalized in
  `uniformCompressionDispU` and contrasted in `erratum_sourceUniformCompression_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2104_09262

open Real MeasureTheory Filter Topology
open scoped Interval

/-- Uniform axial stretch $\lambda_s = 1 - P / EA$ of a straight cantilever of axial stiffness
$EA$ subjected to compressive axial tip load $P$. -/
noncomputable def uniformCompressionStretch (EA P : ℝ) : ℝ :=
  1 - P / EA

/-- Equilibrium axial displacement $u_s(x) = (1 - \lambda_s)(L - x) = (P / EA)(L - x)$ of a
cantilever of length $L$ fixed at $x = L$ and compressed by axial force $P$ at $x = 0$. -/
noncomputable def uniformCompressionDispU (L EA P x : ℝ) : ℝ :=
  (1 - uniformCompressionStretch EA P) * (L - x)

/-- Zero transverse displacement $w_s(x) = 0$ in the unbuckled uniform compression state. -/
def uniformCompressionDispW (_L _EA _P _x : ℝ) : ℝ :=
  0

/-- Source axial displacement expression $u_{\mathrm{src}}(x) = (\lambda_s - 1)(L - x)$ printed in
Appendix B of the paper, which carries the opposite sign to compressive shortening. -/
noncomputable def sourceUniformCompressionDispU (L EA P x : ℝ) : ℝ :=
  (uniformCompressionStretch EA P - 1) * (L - x)

@[simp]
theorem uniformCompressionStretch_eq (EA P : ℝ) :
    uniformCompressionStretch EA P = 1 - P / EA := rfl

lemma uniformCompressionDispU_def (L EA P x : ℝ) :
    uniformCompressionDispU L EA P x = (1 - uniformCompressionStretch EA P) * (L - x) := rfl

@[simp]
lemma uniformCompressionDispU_right (L EA P : ℝ) :
    uniformCompressionDispU L EA P L = 0 := by
  simp [uniformCompressionDispU]

@[simp]
lemma uniformCompressionDispW_eq_zero (L EA P x : ℝ) :
    uniformCompressionDispW L EA P x = 0 := rfl

/-- Geometrically exact centerline curvature
$\varphi'(x) = (w_s'(x) u_s''(x) - (1 + u_s'(x)) w_s''(x)) / ((1 + u_s'(x))^2 + w_s'(x)^2)$
derived from $\tan\varphi = -w_s' / (1 + u_s')$. -/
noncomputable def beamCenterlineCurvature (u' u'' w' w'' : ℝ → ℝ) (x : ℝ) : ℝ :=
  (w' x * u'' x - (1 + u' x) * w'' x) / ((1 + u' x) ^ 2 + w' x ^ 2)

/-- Total potential energy $E_p(u_s, w_s)$ of a cantilever of length $L$ fixed at $x = L$ and
loaded by axial compressive force $P$ at $x = 0$, with Biot-strain axial energy and quadratic
curvature bending energy. -/
noncomputable def beamPotentialEnergy (L EA EI P : ℝ) (u w : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L,
    ((1 / 2 : ℝ) * EA * (centerlineStretch u w x - 1) ^ 2 +
     (1 / 2 : ℝ) * EI *
       (beamCenterlineCurvature (deriv u) (deriv (deriv u))
         (deriv w) (deriv (deriv w)) x) ^ 2)) -
  P * u 0

/-- Second variation functional $\delta^2 E_p(\delta u_s, \delta w_s)$ evaluated at the uniform
compression state $\lambda_s = 1 - P / EA$. -/
noncomputable def secondVariationUniformCompression (L EA EI P : ℝ) (δu δw : ℝ → ℝ) : ℝ :=
  let lamS := uniformCompressionStretch EA P
  ∫ x in (0 : ℝ)..L,
    (EA * (deriv δu x ^ 2 + ((lamS - 1) / lamS) * deriv δw x ^ 2) +
     (EI / lamS ^ 2) * deriv (deriv δw) x ^ 2)

@[simp]
theorem secondVariationUniformCompression_eq_integral (L EA EI P : ℝ) (δu δw : ℝ → ℝ) :
    secondVariationUniformCompression L EA EI P δu δw =
      ∫ x in (0 : ℝ)..L,
        (EA * (deriv δu x ^ 2 +
          ((uniformCompressionStretch EA P - 1) / uniformCompressionStretch EA P) *
            deriv δw x ^ 2) +
         (EI / uniformCompressionStretch EA P ^ 2) * deriv (deriv δw) x ^ 2) := rfl

private lemma hasDerivAt_var (h : ℝ) :
    HasDerivAt (fun t : ℝ => t) 1 h :=
  hasDerivAt_id h

private lemma hasDerivAt_sub_left (L x : ℝ) :
    HasDerivAt (fun t : ℝ => L - t) (-1) x := by
  convert (hasDerivAt_const x L).sub (hasDerivAt_var x) using 1
  ring

/-- The equilibrium uniform-compression displacement $u_s(x) = (1 - \lambda_s)(L - x)$ satisfies
$u_s'(x) = \lambda_s - 1 = -P / EA$ and realizes exact centerline stretch $\lambda_s$. -/
theorem uniformCompression_hasDerivAt_and_stretch {L EA P : ℝ} (hEA : 0 < EA) (hP : P < EA)
    (x : ℝ) :
    HasDerivAt (uniformCompressionDispU L EA P) (uniformCompressionStretch EA P - 1) x ∧
      centerlineStretch (uniformCompressionDispU L EA P)
        (uniformCompressionDispW L EA P) x = uniformCompressionStretch EA P := by
  have hd : HasDerivAt (uniformCompressionDispU L EA P)
      (uniformCompressionStretch EA P - 1) x := by
    convert (hasDerivAt_sub_left L x).const_mul (1 - uniformCompressionStretch EA P) using 1
    · ext t
      simp [uniformCompressionDispU]
    · ring
  refine ⟨hd, ?_⟩
  have hlam : 0 ≤ uniformCompressionStretch EA P := by
    rw [uniformCompressionStretch_eq, sub_nonneg, div_le_one hEA]
    exact hP.le
  have hdw : deriv (uniformCompressionDispW L EA P) x = 0 := by
    change deriv (fun _ : ℝ => (0 : ℝ)) x = 0
    simp
  rw [centerlineStretch_def, hd.deriv, hdw]
  have hsq : (1 + (uniformCompressionStretch EA P - 1)) ^ 2 + 0 ^ 2 =
      uniformCompressionStretch EA P ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hlam]

/-- Erratum counterexample for Appendix B: the printed formula
$u_{\mathrm{src}}(x) = (\lambda_s - 1)(L - x)$ with $\lambda_s = 1 - P/EA$ under compressive
load $P > 0$ has positive slope $P / EA > 0$, negative left-end displacement $-P L / EA < 0$, and
centerline stretch $1 + P / EA \ne \lambda_s$, demonstrated both for general compressive parameters
and on the concrete benchmark $(L, EA, P) = (1, 100, 1)$. -/
theorem erratum_sourceUniformCompression_counterexample :
    (∀ {L EA P : ℝ}, 0 < L → 0 < EA → 0 < P → P < EA →
      (∀ x : ℝ, HasDerivAt (sourceUniformCompressionDispU L EA P) (P / EA) x) ∧
      0 < P / EA ∧
      sourceUniformCompressionDispU L EA P 0 = -(P * L / EA) ∧
      sourceUniformCompressionDispU L EA P 0 < 0 ∧
      ∀ x : ℝ, centerlineStretch (sourceUniformCompressionDispU L EA P)
        (fun _ => 0) x = 1 + P / EA ∧
      1 + P / EA ≠ uniformCompressionStretch EA P) ∧
    (sourceUniformCompressionDispU 1 100 1 0 = -(1 / 100) ∧
      centerlineStretch (sourceUniformCompressionDispU 1 100 1) (fun _ => 0) 0 =
        101 / 100 ∧
      uniformCompressionStretch 100 1 = 99 / 100) := by
  have hgen : ∀ {L EA P : ℝ}, 0 < L → 0 < EA → 0 < P → P < EA →
      (∀ x : ℝ, HasDerivAt (sourceUniformCompressionDispU L EA P) (P / EA) x) ∧
      0 < P / EA ∧
      sourceUniformCompressionDispU L EA P 0 = -(P * L / EA) ∧
      sourceUniformCompressionDispU L EA P 0 < 0 ∧
      ∀ x : ℝ, centerlineStretch (sourceUniformCompressionDispU L EA P)
        (fun _ => 0) x = 1 + P / EA ∧
      1 + P / EA ≠ uniformCompressionStretch EA P := by
    intro L EA P hL hEA hP _hPEA
    have hd : ∀ x : ℝ, HasDerivAt (sourceUniformCompressionDispU L EA P) (P / EA) x := by
      intro x
      convert (hasDerivAt_sub_left L x).const_mul (uniformCompressionStretch EA P - 1) using 1
      · ext t
        simp [sourceUniformCompressionDispU, uniformCompressionStretch_eq]
      · rw [uniformCompressionStretch_eq]
        ring
    have hpos : 0 < P / EA := div_pos hP hEA
    have h0 : sourceUniformCompressionDispU L EA P 0 = -(P * L / EA) := by
      simp only [sourceUniformCompressionDispU, uniformCompressionStretch_eq, sub_zero]
      ring
    have h0_neg : sourceUniformCompressionDispU L EA P 0 < 0 := by
      rw [h0, neg_lt_zero]
      exact div_pos (mul_pos hP hL) hEA
    refine ⟨hd, hpos, h0, h0_neg, fun x => ⟨?_, ?_⟩⟩
    · have hdw : deriv (fun _ : ℝ => (0 : ℝ)) x = 0 := deriv_const x 0
      rw [centerlineStretch_def, (hd x).deriv, hdw]
      have hsq : (1 + P / EA) ^ 2 + (0 : ℝ) ^ 2 = (1 + P / EA) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]
    · rw [uniformCompressionStretch_eq]
      linarith
  refine ⟨hgen, ?_⟩
  obtain ⟨_, _, h0, _, hst⟩ := hgen (L := 1) (EA := 100) (P := 1)
    one_pos (by norm_num) one_pos (by norm_num)
  obtain ⟨hst0, _⟩ := hst 0
  refine ⟨?_, ?_, ?_⟩
  · simpa using h0
  · linarith
  · norm_num [uniformCompressionStretch]

private def svS (lamS du dw h : ℝ) : ℝ :=
  (lamS + h * du) ^ 2 + (h * dw) ^ 2

private def svS₁ (lamS du dw h : ℝ) : ℝ :=
  2 * (lamS + h * du) * du + 2 * h * dw ^ 2

private def svS₂ (du dw : ℝ) : ℝ :=
  2 * (du ^ 2 + dw ^ 2)

private noncomputable def svLam (lamS du dw h : ℝ) : ℝ :=
  Real.sqrt (svS lamS du dw h)

private noncomputable def svLam₁ (lamS du dw h : ℝ) : ℝ :=
  svS₁ lamS du dw h / (2 * svLam lamS du dw h)

private noncomputable def svLam₂ (lamS du dw h : ℝ) : ℝ :=
  (svS₂ du dw * (2 * svLam lamS du dw h) -
    svS₁ lamS du dw h * (2 * svLam₁ lamS du dw h)) / (2 * svLam lamS du dw h) ^ 2

private def svNum (lamS du ddu dw ddw h : ℝ) : ℝ :=
  h * (dw * ddu - du * ddw) - lamS * ddw

private def svNum₁ (du ddu dw ddw : ℝ) : ℝ :=
  dw * ddu - du * ddw

private noncomputable def svQ (lamS du ddu dw ddw h : ℝ) : ℝ :=
  svNum lamS du ddu dw ddw h / svS lamS du dw h

private noncomputable def svQ₁ (lamS du ddu dw ddw h : ℝ) : ℝ :=
  (svNum₁ du ddu dw ddw * svS lamS du dw h -
    svNum lamS du ddu dw ddw h * svS₁ lamS du dw h) / svS lamS du dw h ^ 2

private noncomputable def svQ₂ (lamS du ddu dw ddw h : ℝ) : ℝ :=
  ((svNum₁ du ddu dw ddw * svS₁ lamS du dw h -
      (svNum₁ du ddu dw ddw * svS₁ lamS du dw h + svNum lamS du ddu dw ddw h * svS₂ du dw)) *
      svS lamS du dw h ^ 2 -
    (svNum₁ du ddu dw ddw * svS lamS du dw h - svNum lamS du ddu dw ddw h * svS₁ lamS du dw h) *
      (2 * svS lamS du dw h * svS₁ lamS du dw h)) / (svS lamS du dw h ^ 2) ^ 2

private noncomputable def svF (EA EI lamS du ddu dw ddw h : ℝ) : ℝ :=
  (1 / 2 : ℝ) * EA * (svLam lamS du dw h - 1) ^ 2 +
    (1 / 2 : ℝ) * EI * (h * svQ lamS du ddu dw ddw h) ^ 2

private noncomputable def svF₁ (EA EI lamS du ddu dw ddw h : ℝ) : ℝ :=
  EA * (svLam lamS du dw h - 1) * svLam₁ lamS du dw h +
    EI * (h * svQ lamS du ddu dw ddw h) *
      (svQ lamS du ddu dw ddw h + h * svQ₁ lamS du ddu dw ddw h)

private noncomputable def svF₂ (EA EI lamS du ddu dw ddw h : ℝ) : ℝ :=
  EA * (svLam₁ lamS du dw h ^ 2 + (svLam lamS du dw h - 1) * svLam₂ lamS du dw h) +
    EI * ((svQ lamS du ddu dw ddw h + h * svQ₁ lamS du ddu dw ddw h) ^ 2 +
      (h * svQ lamS du ddu dw ddw h) *
        (2 * svQ₁ lamS du ddu dw ddw h + h * svQ₂ lamS du ddu dw ddw h))

private lemma hasDerivAt_svS (lamS du dw h : ℝ) :
    HasDerivAt (svS lamS du dw) (svS₁ lamS du dw h) h := by
  have hl1 : HasDerivAt (fun t => lamS + t * du) du h := by
    convert (hasDerivAt_const h lamS).add ((hasDerivAt_var h).mul_const du) using 1
    ring
  have h1 : HasDerivAt (fun t => (lamS + t * du) ^ 2) (2 * (lamS + h * du) * du) h := by
    convert hl1.pow 2 using 1
    ring
  have hl2 : HasDerivAt (fun t => t * dw) dw h := by
    convert (hasDerivAt_var h).mul_const dw using 1
    ring
  have h2 : HasDerivAt (fun t => (t * dw) ^ 2) (2 * h * dw ^ 2) h := by
    convert hl2.pow 2 using 1
    ring
  exact h1.add h2

private lemma hasDerivAt_svS₁ (lamS du dw h : ℝ) :
    HasDerivAt (svS₁ lamS du dw) (svS₂ du dw) h := by
  have hl1 : HasDerivAt (fun t => lamS + t * du) du h := by
    convert (hasDerivAt_const h lamS).add ((hasDerivAt_var h).mul_const du) using 1
    ring
  have h1 : HasDerivAt (fun t => 2 * (lamS + t * du) * du) (2 * du ^ 2) h := by
    convert (hl1.const_mul 2).mul_const du using 1
    ring
  have h2 : HasDerivAt (fun t => 2 * t * dw ^ 2) (2 * dw ^ 2) h := by
    convert ((hasDerivAt_var h).const_mul 2).mul_const (dw ^ 2) using 1
    ring
  convert h1.add h2 using 1
  · ext t
    simp [svS₁]
  · simp [svS₂]
    ring

private lemma hasDerivAt_svNum (lamS du ddu dw ddw h : ℝ) :
    HasDerivAt (svNum lamS du ddu dw ddw) (svNum₁ du ddu dw ddw) h := by
  convert ((hasDerivAt_var h).mul_const (svNum₁ du ddu dw ddw)).sub_const (lamS * ddw) using 1
  · ext t
    simp [svNum, svNum₁]
  · ring

private lemma hasDerivAt_svF (EA EI lamS du ddu dw ddw h : ℝ)
    (hS : svS lamS du dw h ≠ 0) :
    HasDerivAt (svF EA EI lamS du ddu dw ddw) (svF₁ EA EI lamS du ddu dw ddw h) h := by
  have hd_lam : HasDerivAt (svLam lamS du dw) (svLam₁ lamS du dw h) h :=
    (hasDerivAt_svS lamS du dw h).sqrt hS
  have hd_Q : HasDerivAt (svQ lamS du ddu dw ddw) (svQ₁ lamS du ddu dw ddw h) h :=
    (hasDerivAt_svNum lamS du ddu dw ddw h).div (hasDerivAt_svS lamS du dw h) hS
  have hd_hQ : HasDerivAt (fun t => t * svQ lamS du ddu dw ddw t)
      (svQ lamS du ddu dw ddw h + h * svQ₁ lamS du ddu dw ddw h) h := by
    convert (hasDerivAt_var h).mul hd_Q using 1
    ring
  have hd1 : HasDerivAt (fun t => (1 / 2 : ℝ) * EA * (svLam lamS du dw t - 1) ^ 2)
      (EA * (svLam lamS du dw h - 1) * svLam₁ lamS du dw h) h := by
    convert (((hd_lam.sub_const 1).pow 2).const_mul ((1 / 2 : ℝ) * EA)) using 1
    ring
  have hd2 : HasDerivAt (fun t => (1 / 2 : ℝ) * EI * (t * svQ lamS du ddu dw ddw t) ^ 2)
      (EI * (h * svQ lamS du ddu dw ddw h) *
        (svQ lamS du ddu dw ddw h + h * svQ₁ lamS du ddu dw ddw h)) h := by
    convert ((hd_hQ.pow 2).const_mul ((1 / 2 : ℝ) * EI)) using 1
    ring
  exact hd1.add hd2

private lemma hasDerivAt_svF₁ (EA EI lamS du ddu dw ddw h : ℝ)
    (hS : svS lamS du dw h ≠ 0) (hlam : 2 * svLam lamS du dw h ≠ 0) :
    HasDerivAt (svF₁ EA EI lamS du ddu dw ddw) (svF₂ EA EI lamS du ddu dw ddw h) h := by
  have hd_S := hasDerivAt_svS lamS du dw h
  have hd_S₁ := hasDerivAt_svS₁ lamS du dw h
  have hd_lam : HasDerivAt (svLam lamS du dw) (svLam₁ lamS du dw h) h := hd_S.sqrt hS
  have hd_lam₁ : HasDerivAt (svLam₁ lamS du dw) (svLam₂ lamS du dw h) h :=
    hd_S₁.div (hd_lam.const_mul 2) hlam
  have hd_num := hasDerivAt_svNum lamS du ddu dw ddw h
  have hd_Q : HasDerivAt (svQ lamS du ddu dw ddw) (svQ₁ lamS du ddu dw ddw h) h :=
    hd_num.div hd_S hS
  have hd_Qnum : HasDerivAt
      (fun t => svNum₁ du ddu dw ddw * svS lamS du dw t -
        svNum lamS du ddu dw ddw t * svS₁ lamS du dw t)
      (svNum₁ du ddu dw ddw * svS₁ lamS du dw h -
        (svNum₁ du ddu dw ddw * svS₁ lamS du dw h + svNum lamS du ddu dw ddw h * svS₂ du dw)) h :=
    (hd_S.const_mul (svNum₁ du ddu dw ddw)).sub (hd_num.mul hd_S₁)
  have hd_Q₁ : HasDerivAt (svQ₁ lamS du ddu dw ddw) (svQ₂ lamS du ddu dw ddw h) h := by
    convert hd_Qnum.div (hd_S.pow 2) (pow_ne_zero 2 hS) using 1
    · ext t
      simp [svQ₁]
    · simp [svQ₂]
  have hd_hQ : HasDerivAt (fun t => t * svQ lamS du ddu dw ddw t)
      (svQ lamS du ddu dw ddw h + h * svQ₁ lamS du ddu dw ddw h) h := by
    convert (hasDerivAt_var h).mul hd_Q using 1
    ring
  have hd_QhQ₁ : HasDerivAt (fun t => svQ lamS du ddu dw ddw t + t * svQ₁ lamS du ddu dw ddw t)
      (2 * svQ₁ lamS du ddu dw ddw h + h * svQ₂ lamS du ddu dw ddw h) h := by
    convert hd_Q.add ((hasDerivAt_var h).mul hd_Q₁) using 1
    ring
  have hd1 : HasDerivAt (fun t => EA * (svLam lamS du dw t - 1) * svLam₁ lamS du dw t)
      (EA * (svLam₁ lamS du dw h ^ 2 + (svLam lamS du dw h - 1) * svLam₂ lamS du dw h)) h := by
    convert ((hd_lam.sub_const 1).const_mul EA).mul hd_lam₁ using 1
    ring
  have hd2 : HasDerivAt
      (fun t => EI * (t * svQ lamS du ddu dw ddw t) *
        (svQ lamS du ddu dw ddw t + t * svQ₁ lamS du ddu dw ddw t))
      (EI * ((svQ lamS du ddu dw ddw h + h * svQ₁ lamS du ddu dw ddw h) ^ 2 +
        (h * svQ lamS du ddu dw ddw h) *
          (2 * svQ₁ lamS du ddu dw ddw h + h * svQ₂ lamS du ddu dw ddw h))) h := by
    convert (hd_hQ.const_mul EI).mul hd_QhQ₁ using 1
    ring
  exact hd1.add hd2

/-- Exact second Gateaux derivative of the total potential energy $E_p$ at the uniform axial
compression equilibrium $(u_0, 0)$ along any $C^2$ variations $(\delta u_s, \delta w_s)$:
$\frac{\mathrm{d}^2}{\mathrm{d}h^2}\big|_{h=0} E_p(u_0 + h\,\delta u_s, h\,\delta w_s) =
\delta^2 E_p(\delta u_s, \delta w_s)$. -/
theorem secondVariation_uniformCompression_eq {L EA EI P : ℝ} (hL : 0 < L) (hEA : 0 < EA)
    (hP : P < EA) (δu δw : ℝ → ℝ) (hδu : ContDiff ℝ 2 δu) (hδw : ContDiff ℝ 2 δw) :
    let u₀ := uniformCompressionDispU L EA P
    let E_p_h : ℝ → ℝ := fun h =>
      beamPotentialEnergy L EA EI P (fun x => u₀ x + h * δu x) (fun x => h * δw x)
    HasDerivAt (deriv E_p_h) (secondVariationUniformCompression L EA EI P δu δw) 0 ∧
      deriv (deriv E_p_h) 0 = secondVariationUniformCompression L EA EI P δu δw := by
  intro u₀ E_p_h
  set lamS := uniformCompressionStretch EA P
  have hlamS_pos : 0 < lamS := by
    dsimp [lamS, uniformCompressionStretch]
    rw [sub_pos, div_lt_one hEA]
    exact hP
  have hδu1 : Differentiable ℝ δu := hδu.differentiable (by decide)
  have hδw1 : Differentiable ℝ δw := hδw.differentiable (by decide)
  have hδu2 : Differentiable ℝ (deriv δu) := hδu.differentiable_deriv_two
  have hδw2 : Differentiable ℝ (deriv δw) := hδw.differentiable_deriv_two
  have hdu_cont : Continuous (deriv δu) := hδu.continuous_deriv (by decide)
  have hdw_cont : Continuous (deriv δw) := hδw.continuous_deriv (by decide)
  have hddu_cont : Continuous (deriv (deriv δu)) :=
    (hδu.deriv' : ContDiff ℝ 1 (deriv δu)).continuous_deriv_one
  have hddw_cont : Continuous (deriv (deriv δw)) :=
    (hδw.deriv' : ContDiff ℝ 1 (deriv δw)).continuous_deriv_one
  have hu₀ : ∀ x : ℝ, HasDerivAt u₀ (lamS - 1) x := by
    intro x
    convert (hasDerivAt_sub_left L x).const_mul (1 - lamS) using 1
    · ext t; simp [u₀, uniformCompressionDispU, lamS]
    · ring
  set du := deriv δu
  set ddu := deriv (deriv δu)
  set dw := deriv δw
  set ddw := deriv (deriv δw)
  have hderiv_u : ∀ h x : ℝ, deriv (fun y => u₀ y + h * δu y) x = (lamS - 1) + h * du x := by
    intro h x
    exact ((hu₀ x).add ((hδu1 x).hasDerivAt.const_mul h)).deriv
  have hdderiv_u : ∀ h x : ℝ,
      deriv (deriv (fun y => u₀ y + h * δu y)) x = h * ddu x := by
    intro h x
    have hfn : deriv (fun y => u₀ y + h * δu y) = fun y => (lamS - 1) + h * du y :=
      funext (hderiv_u h)
    rw [hfn]
    have hd := (hasDerivAt_const x (lamS - 1)).add ((hδu2 x).hasDerivAt.const_mul h)
    simp [ddu, du]
  have hderiv_w : ∀ h x : ℝ, deriv (fun y => h * δw y) x = h * dw x := by
    intro h x
    exact ((hδw1 x).hasDerivAt.const_mul h).deriv
  have hdderiv_w : ∀ h x : ℝ, deriv (deriv (fun y => h * δw y)) x = h * ddw x := by
    intro h x
    have hfn : deriv (fun y => h * δw y) = fun y => h * dw y := funext (hderiv_w h)
    rw [hfn]
    exact ((hδw2 x).hasDerivAt.const_mul h).deriv
  let F : ℝ → ℝ → ℝ := fun h x => svF EA EI lamS (du x) (ddu x) (dw x) (ddw x) h
  let F₁ : ℝ → ℝ → ℝ := fun h x => svF₁ EA EI lamS (du x) (ddu x) (dw x) (ddw x) h
  let F₂ : ℝ → ℝ → ℝ := fun h x => svF₂ EA EI lamS (du x) (ddu x) (dw x) (ddw x) h
  have hF_eq : ∀ h x : ℝ,
      (1 / 2 : ℝ) * EA *
          (centerlineStretch (fun y => u₀ y + h * δu y)
            (fun y => h * δw y) x - 1) ^ 2 +
        (1 / 2 : ℝ) * EI *
          (beamCenterlineCurvature (deriv (fun y => u₀ y + h * δu y))
            (deriv (deriv (fun y => u₀ y + h * δu y)))
            (deriv (fun y => h * δw y))
            (deriv (deriv (fun y => h * δw y))) x) ^ 2 = F h x := by
    intro h x
    simp only [centerlineStretch_def, beamCenterlineCurvature, hderiv_u, hdderiv_u,
      hderiv_w, hdderiv_w, F, svF, svLam, svQ, svNum, svS]
    have h1 : 1 + ((lamS - 1) + h * du x) = lamS + h * du x := by ring
    have h2 : (h * dw x * (h * ddu x) - (lamS + h * du x) * (h * ddw x)) /
        ((lamS + h * du x) ^ 2 + (h * dw x) ^ 2) =
        h * ((h * (dw x * ddu x - du x * ddw x) - lamS * ddw x) /
          ((lamS + h * du x) ^ 2 + (h * dw x) ^ 2)) := by ring
    rw [h1, h2]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hdu_cont.abs.continuousOn (s := Set.Icc 0 L))
  set M₀ := max M 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right M 0
  have hdu_bound : ∀ x ∈ Set.Icc 0 L, |du x| ≤ M₀ := fun x hx => by
    have hbx := hM x hx
    rw [Real.norm_eq_abs, abs_abs] at hbx
    exact hbx.trans (le_max_left M 0)
  set r := lamS / (2 * (M₀ + 1))
  have hr_pos : 0 < r := div_pos hlamS_pos (by positivity)
  have hS_pos : ∀ h ∈ Metric.closedBall (0 : ℝ) r, ∀ x ∈ Set.Icc 0 L,
      lamS ^ 2 / 4 ≤ svS lamS (du x) (dw x) h := by
    intro h hh x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hh
    have hmul : |h * du x| ≤ lamS / 2 := by
      rw [abs_mul]
      calc
        |h| * |du x| ≤ r * M₀ := mul_le_mul hh (hdu_bound x hx) (abs_nonneg _) hr_pos.le
        _ = (lamS / 2) * (M₀ / (M₀ + 1)) := by dsimp [r]; field_simp
        _ ≤ (lamS / 2) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
        _ = lamS / 2 := mul_one _
    have hlin : lamS / 2 ≤ lamS + h * du x := by linarith [neg_abs_le (h * du x)]
    have hsq : (lamS / 2) ^ 2 ≤ (lamS + h * du x) ^ 2 := sq_le_sq' (by linarith) hlin
    have hsq2 : 0 ≤ (h * dw x) ^ 2 := sq_nonneg _
    dsimp [svS]
    linarith
  have hS_strict : ∀ h ∈ Metric.closedBall (0 : ℝ) r, ∀ x ∈ Set.Icc 0 L,
      0 < svS lamS (du x) (dw x) h :=
    fun h hh x hx => lt_of_lt_of_le (by positivity) (hS_pos h hh x hx)
  have hlam_strict : ∀ h ∈ Metric.closedBall (0 : ℝ) r, ∀ x ∈ Set.Icc 0 L,
      0 < svLam lamS (du x) (dw x) h :=
    fun h hh x hx => Real.sqrt_pos.mpr (hS_strict h hh x hx)
  set K := Metric.closedBall (0 : ℝ) r ×ˢ Set.Icc (0 : ℝ) L
  have hK_compact : IsCompact K := (isCompact_closedBall 0 r).prod isCompact_Icc
  have hc_h : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
  have hc_du : Continuous (fun p : ℝ × ℝ => du p.2) := hdu_cont.comp continuous_snd
  have hc_ddu : Continuous (fun p : ℝ × ℝ => ddu p.2) := hddu_cont.comp continuous_snd
  have hc_dw : Continuous (fun p : ℝ × ℝ => dw p.2) := hdw_cont.comp continuous_snd
  have hc_ddw : Continuous (fun p : ℝ × ℝ => ddw p.2) := hddw_cont.comp continuous_snd
  have hc_S : Continuous (fun p : ℝ × ℝ => svS lamS (du p.2) (dw p.2) p.1) :=
    ((continuous_const.add (hc_h.mul hc_du)).pow 2).add ((hc_h.mul hc_dw).pow 2)
  have hc_S₁ : Continuous (fun p : ℝ × ℝ => svS₁ lamS (du p.2) (dw p.2) p.1) :=
    (((continuous_const.mul (continuous_const.add (hc_h.mul hc_du))).mul hc_du).add
      ((continuous_const.mul hc_h).mul (hc_dw.pow 2)))
  have hc_S₂ : Continuous (fun p : ℝ × ℝ => svS₂ (du p.2) (dw p.2)) :=
    continuous_const.mul ((hc_du.pow 2).add (hc_dw.pow 2))
  have hc_lam : Continuous (fun p : ℝ × ℝ => svLam lamS (du p.2) (dw p.2) p.1) := hc_S.sqrt
  have hc_lam₁ : ContinuousOn (fun p : ℝ × ℝ => svLam₁ lamS (du p.2) (dw p.2) p.1) K :=
    hc_S₁.continuousOn.div (continuous_const.mul hc_lam).continuousOn
      (fun p hp => mul_ne_zero two_ne_zero (hlam_strict p.1 hp.1 p.2 hp.2).ne')
  have hc_lam₂ : ContinuousOn (fun p : ℝ × ℝ => svLam₂ lamS (du p.2) (dw p.2) p.1) K := by
    refine ContinuousOn.div ?_ ((continuous_const.mul hc_lam).pow 2).continuousOn
      (fun p hp => pow_ne_zero 2 (mul_ne_zero two_ne_zero (hlam_strict p.1 hp.1 p.2 hp.2).ne'))
    exact (hc_S₂.continuousOn.mul (continuous_const.mul hc_lam).continuousOn).sub
      (hc_S₁.continuousOn.mul (continuousOn_const.mul hc_lam₁))
  have hc_num : Continuous
      (fun p : ℝ × ℝ => svNum lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1) :=
    (hc_h.mul ((hc_dw.mul hc_ddu).sub (hc_du.mul hc_ddw))).sub (continuous_const.mul hc_ddw)
  have hc_num₁ : Continuous (fun p : ℝ × ℝ => svNum₁ (du p.2) (ddu p.2) (dw p.2) (ddw p.2)) :=
    (hc_dw.mul hc_ddu).sub (hc_du.mul hc_ddw)
  have hc_Q : ContinuousOn
      (fun p : ℝ × ℝ => svQ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1) K :=
    hc_num.continuousOn.div hc_S.continuousOn
      (fun p hp => (hS_strict p.1 hp.1 p.2 hp.2).ne')
  have hc_Q₁ : ContinuousOn
      (fun p : ℝ × ℝ => svQ₁ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1) K := by
    refine ContinuousOn.div ?_ (hc_S.pow 2).continuousOn
      (fun p hp => pow_ne_zero 2 (hS_strict p.1 hp.1 p.2 hp.2).ne')
    exact (hc_num₁.continuousOn.mul hc_S.continuousOn).sub
      (hc_num.continuousOn.mul hc_S₁.continuousOn)
  have hc_Q₂ : ContinuousOn
      (fun p : ℝ × ℝ => svQ₂ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1) K := by
    refine ContinuousOn.div ?_ ((hc_S.pow 2).pow 2).continuousOn
      (fun p hp => pow_ne_zero 2 (pow_ne_zero 2 (hS_strict p.1 hp.1 p.2 hp.2).ne'))
    have hnum_sub : ContinuousOn (fun p : ℝ × ℝ =>
        svNum₁ (du p.2) (ddu p.2) (dw p.2) (ddw p.2) * svS lamS (du p.2) (dw p.2) p.1 -
          svNum lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1 *
            svS₁ lamS (du p.2) (dw p.2) p.1) K :=
      (hc_num₁.continuousOn.mul hc_S.continuousOn).sub
        (hc_num.continuousOn.mul hc_S₁.continuousOn)
    have hleft : ContinuousOn (fun p : ℝ × ℝ =>
        (svNum₁ (du p.2) (ddu p.2) (dw p.2) (ddw p.2) * svS₁ lamS (du p.2) (dw p.2) p.1 -
          (svNum₁ (du p.2) (ddu p.2) (dw p.2) (ddw p.2) * svS₁ lamS (du p.2) (dw p.2) p.1 +
            svNum lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1 * svS₂ (du p.2) (dw p.2))) *
          svS lamS (du p.2) (dw p.2) p.1 ^ 2) K :=
      ((hc_num₁.continuousOn.mul hc_S₁.continuousOn).sub
        ((hc_num₁.continuousOn.mul hc_S₁.continuousOn).add
          (hc_num.continuousOn.mul hc_S₂.continuousOn))).mul (hc_S.pow 2).continuousOn
    have hright : ContinuousOn (fun p : ℝ × ℝ =>
        (svNum₁ (du p.2) (ddu p.2) (dw p.2) (ddw p.2) * svS lamS (du p.2) (dw p.2) p.1 -
          svNum lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1 *
            svS₁ lamS (du p.2) (dw p.2) p.1) *
          (2 * svS lamS (du p.2) (dw p.2) p.1 * svS₁ lamS (du p.2) (dw p.2) p.1)) K :=
      hnum_sub.mul (((continuous_const.mul hc_S).mul hc_S₁).continuousOn)
    exact hleft.sub hright
  have hc_F : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) K := by
    have hA : ContinuousOn (fun p : ℝ × ℝ =>
        (1 / 2 : ℝ) * EA * (svLam lamS (du p.2) (dw p.2) p.1 - 1) ^ 2) K :=
      (continuous_const.mul ((hc_lam.sub continuous_const).pow 2)).continuousOn
    have hB : ContinuousOn (fun p : ℝ × ℝ =>
        (1 / 2 : ℝ) * EI * (p.1 * svQ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1) ^ 2) K :=
      continuousOn_const.mul ((hc_h.continuousOn.mul hc_Q).pow 2)
    exact hA.add hB
  have hc_F₁ : ContinuousOn (fun p : ℝ × ℝ => F₁ p.1 p.2) K := by
    have hA : ContinuousOn (fun p : ℝ × ℝ =>
        EA * (svLam lamS (du p.2) (dw p.2) p.1 - 1) *
          svLam₁ lamS (du p.2) (dw p.2) p.1) K :=
      ((continuous_const.mul (hc_lam.sub continuous_const)).continuousOn).mul hc_lam₁
    have hB : ContinuousOn (fun p : ℝ × ℝ =>
        EI * (p.1 * svQ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1) *
          (svQ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1 +
            p.1 * svQ₁ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1)) K :=
      (continuousOn_const.mul (hc_h.continuousOn.mul hc_Q)).mul
        (hc_Q.add (hc_h.continuousOn.mul hc_Q₁))
    exact hA.add hB
  have hc_F₂ : ContinuousOn (fun p : ℝ × ℝ => F₂ p.1 p.2) K := by
    have hA : ContinuousOn (fun p : ℝ × ℝ =>
        EA * (svLam₁ lamS (du p.2) (dw p.2) p.1 ^ 2 +
          (svLam lamS (du p.2) (dw p.2) p.1 - 1) * svLam₂ lamS (du p.2) (dw p.2) p.1)) K :=
      continuousOn_const.mul
        ((hc_lam₁.pow 2).add ((hc_lam.sub continuous_const).continuousOn.mul hc_lam₂))
    have hq1 := hc_Q.add (hc_h.continuousOn.mul hc_Q₁)
    have hB : ContinuousOn (fun p : ℝ × ℝ =>
        EI * ((svQ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1 +
            p.1 * svQ₁ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1) ^ 2 +
          (p.1 * svQ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1) *
            (2 * svQ₁ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1 +
              p.1 * svQ₂ lamS (du p.2) (ddu p.2) (dw p.2) (ddw p.2) p.1))) K :=
      continuousOn_const.mul
        ((hq1.pow 2).add ((hc_h.continuousOn.mul hc_Q).mul
          ((continuousOn_const.mul hc_Q₁).add (hc_h.continuousOn.mul hc_Q₂))))
    exact hA.add hB
  obtain ⟨C₁, hC₁⟩ := hK_compact.exists_bound_of_continuousOn hc_F₁
  obtain ⟨C₂, hC₂⟩ := hK_compact.exists_bound_of_continuousOn hc_F₂
  have hIoc_sub : Ι (0 : ℝ) L ⊆ Set.Icc (0 : ℝ) L := by
    rw [Set.uIoc_of_le hL.le]
    exact Set.Ioc_subset_Icc_self
  have h_meas_of_cont : ∀ (G : ℝ → ℝ → ℝ), ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) K →
      ∀ h ∈ Metric.ball (0 : ℝ) r, AEStronglyMeasurable (G h) (volume.restrict (Ι 0 L)) := by
    intro G hcG h hh
    have hc_Gh : ContinuousOn (G h) (Set.Icc 0 L) :=
      hcG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨Metric.ball_subset_closedBall hh, hx⟩)
    exact (hc_Gh.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono hIoc_sub le_rfl)
  have h_int_of_cont : ∀ (G : ℝ → ℝ → ℝ), ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) K →
      ∀ h ∈ Metric.ball (0 : ℝ) r, IntervalIntegrable (G h) volume 0 L := by
    intro G hcG h hh
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le]
    have hc_Gh : ContinuousOn (G h) (Set.Icc 0 L) :=
      hcG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x hx => ⟨Metric.ball_subset_closedBall hh, hx⟩)
    exact hc_Gh.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hBall_mem : ∀ h ∈ Metric.ball (0 : ℝ) r, Metric.ball (0 : ℝ) r ∈ 𝓝 h :=
    fun _ hh => Metric.isOpen_ball.mem_nhds hh
  have hd_int1 : ∀ h ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun t => ∫ x in (0 : ℝ)..L, F t x) (∫ x in (0 : ℝ)..L, F₁ h x) h := by
    intro h hh
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F₁)
      (bound := fun _ => C₁) (hBall_mem h hh) ?_ (h_int_of_cont F hc_F h hh)
      (h_meas_of_cont F₁ hc_F₁ h hh) ?_ intervalIntegrable_const ?_).2
    · filter_upwards [hBall_mem h hh] with t ht
      exact h_meas_of_cont F hc_F t ht
    · filter_upwards with x hx t ht
      exact hC₁ (t, x) ⟨Metric.ball_subset_closedBall ht, hIoc_sub hx⟩
    · filter_upwards with x hx t ht
      have hx' := hIoc_sub hx
      have ht' := Metric.ball_subset_closedBall ht
      exact hasDerivAt_svF EA EI lamS (du x) (ddu x) (dw x) (ddw x) t
        (hS_strict t ht' x hx').ne'
  have hd_int2 : HasDerivAt (fun t => ∫ x in (0 : ℝ)..L, F₁ t x)
      (∫ x in (0 : ℝ)..L, F₂ 0 x) 0 := by
    have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr_pos
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F₁) (F' := F₂)
      (bound := fun _ => C₂) (hBall_mem 0 h0_mem) ?_ (h_int_of_cont F₁ hc_F₁ 0 h0_mem)
      (h_meas_of_cont F₂ hc_F₂ 0 h0_mem) ?_ intervalIntegrable_const ?_).2
    · filter_upwards [hBall_mem 0 h0_mem] with t ht
      exact h_meas_of_cont F₁ hc_F₁ t ht
    · filter_upwards with x hx t ht
      exact hC₂ (t, x) ⟨Metric.ball_subset_closedBall ht, hIoc_sub hx⟩
    · filter_upwards with x hx t ht
      have hx' := hIoc_sub hx
      have ht' := Metric.ball_subset_closedBall ht
      exact hasDerivAt_svF₁ EA EI lamS (du x) (ddu x) (dw x) (ddw x) t
        (hS_strict t ht' x hx').ne'
        (mul_ne_zero two_ne_zero (hlam_strict t ht' x hx').ne')
  have hEp_eq : E_p_h = fun h => (∫ x in (0 : ℝ)..L, F h x) - P * (u₀ 0 + h * δu 0) := by
    ext h
    simp only [E_p_h, beamPotentialEnergy, hF_eq]
  have hderiv_Ep : ∀ᶠ h in 𝓝 (0 : ℝ),
      deriv E_p_h h = (∫ x in (0 : ℝ)..L, F₁ h x) - P * δu 0 := by
    filter_upwards [hBall_mem 0 (Metric.mem_ball_self hr_pos)] with h hh
    have hd_ext : HasDerivAt (fun t => P * (u₀ 0 + t * δu 0)) (P * δu 0) h := by
      have hl : HasDerivAt (fun t => u₀ 0 + t * δu 0) (δu 0) h := by
        convert (hasDerivAt_const h (u₀ 0)).add ((hasDerivAt_var h).mul_const (δu 0)) using 1
        ring
      exact hl.const_mul P
    rw [hEp_eq]
    exact ((hd_int1 h hh).sub hd_ext).deriv
  have hd_second_raw : HasDerivAt (deriv E_p_h) (∫ x in (0 : ℝ)..L, F₂ 0 x) 0 :=
    (hd_int2.sub_const (P * δu 0)).congr_of_eventuallyEq hderiv_Ep
  have hint_eq : (∫ x in (0 : ℝ)..L, F₂ 0 x) =
      secondVariationUniformCompression L EA EI P δu δw := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hS0 : svS lamS (du x) (dw x) 0 = lamS ^ 2 := by simp [svS]
    have hlam0 : svLam lamS (du x) (dw x) 0 = lamS := by
      dsimp [svLam]
      rw [hS0, Real.sqrt_sq hlamS_pos.le]
    have hS₁0 : svS₁ lamS (du x) (dw x) 0 = 2 * lamS * du x := by simp [svS₁]
    have hlam₁0 : svLam₁ lamS (du x) (dw x) 0 = du x := by
      dsimp [svLam₁]
      rw [hS₁0, hlam0]
      field_simp
    have hlam₂0 : svLam₂ lamS (du x) (dw x) 0 = dw x ^ 2 / lamS := by
      dsimp [svLam₂]
      rw [hlam0, hS₁0, hlam₁0]
      dsimp [svS₂]
      field_simp
      ring
    have hQ0 : svQ lamS (du x) (ddu x) (dw x) (ddw x) 0 = -ddw x / lamS := by
      dsimp [svQ]
      rw [hS0]
      dsimp [svNum]
      field_simp
      ring
    dsimp [F₂, svF₂]
    rw [hlam0, hlam₁0, hlam₂0, hQ0]
    simp only [zero_mul, add_zero]
    dsimp [du, dw, ddw, lamS, uniformCompressionStretch]
    have hlam_ne : 1 - P / EA ≠ 0 := hlamS_pos.ne'
    field_simp
  rw [hint_eq] at hd_second_raw
  exact ⟨hd_second_raw, hd_second_raw.deriv⟩

/-! ### Integration bridges to planar kinematics and fundamental beam ODEs -/

/-- Under cross-sectional perpendicularity in a neighborhood of `x` and positive centerline
stretch at `x`, the rotation derivative `deriv φ x` equals the geometrically exact centerline
curvature `beamCenterlineCurvature`. -/
theorem deriv_rotation_eq_beamCenterlineCurvature {u_s w_s φ : ℝ → ℝ} {x : ℝ}
    (hu' : DifferentiableAt ℝ (deriv u_s) x) (hw' : DifferentiableAt ℝ (deriv w_s) x)
    (hφ : DifferentiableAt ℝ φ x)
    (hperp : ∀ᶠ t in 𝓝 x, IsPerpendicularSection u_s w_s φ t)
    (hlam : 0 < centerlineStretch u_s w_s x) :
    deriv φ x =
      beamCenterlineCurvature (deriv u_s) (deriv (deriv u_s))
        (deriv w_s) (deriv (deriv w_s)) x := by
  let g : ℝ → ℝ := fun t ↦
    (1 + deriv u_s t) * Real.sin (φ t) + deriv w_s t * Real.cos (φ t)
  have hg_zero : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hperp] with t ht
    obtain ⟨hc, hs⟩ := (isPerpendicularSection_iff u_s w_s φ t).1 ht
    dsimp only [g]
    rw [hc, hs]
    ring
  have hd_zero : HasDerivAt g 0 x :=
    (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hg_zero
  have hd1 : HasDerivAt (fun t ↦ 1 + deriv u_s t) (deriv (deriv u_s) x) x :=
    ((hasDerivAt_const x (1 : ℝ)).add hu'.hasDerivAt).congr_deriv (zero_add _)
  have hdsin : HasDerivAt (fun t ↦ Real.sin (φ t)) (Real.cos (φ x) * deriv φ x) x :=
    hφ.hasDerivAt.sin
  have hdcos : HasDerivAt (fun t ↦ Real.cos (φ t)) (-Real.sin (φ x) * deriv φ x) x :=
    hφ.hasDerivAt.cos
  have hd_g : HasDerivAt g
      (deriv (deriv u_s) x * Real.sin (φ x) +
        (1 + deriv u_s x) * (Real.cos (φ x) * deriv φ x) +
        (deriv (deriv w_s) x * Real.cos (φ x) +
          deriv w_s x * (-Real.sin (φ x) * deriv φ x))) x :=
    (hd1.mul hdsin).add (hw'.hasDerivAt.mul hdcos)
  have hd_eq : deriv (deriv u_s) x * Real.sin (φ x) +
      (1 + deriv u_s x) * (Real.cos (φ x) * deriv φ x) +
      (deriv (deriv w_s) x * Real.cos (φ x) +
        deriv w_s x * (-Real.sin (φ x) * deriv φ x)) = 0 :=
    hd_g.unique hd_zero
  obtain ⟨hc_x, hs_x⟩ := (isPerpendicularSection_iff u_s w_s φ x).1 hperp.self_of_nhds
  have hden_pos : 0 < (1 + deriv u_s x) ^ 2 + deriv w_s x ^ 2 := by
    rw [← centerlineStretch_sq]
    exact sq_pos_of_pos hlam
  rw [beamCenterlineCurvature, eq_div_iff hden_pos.ne']
  linear_combination
    centerlineStretch u_s w_s x * hd_eq +
      ((1 + deriv u_s x) * deriv φ x + deriv (deriv w_s) x) * hc_x +
      (deriv w_s x * deriv φ x - deriv (deriv u_s) x) * hs_x

/-- For any smooth planar beam configuration satisfying cross-sectional perpendicularity, positive
centerline stretch, and almost-everywhere nonnegative fiber stretch on `[0, beam.length]`, the 1D
total potential energy `beamPotentialEnergy` equals the 2D fiber-integrated `beamStrainEnergy`
minus the axial tip-load work `P * u_s 0`. -/
theorem beamPotentialEnergy_eq_beamStrainEnergy_sub_work (beam : PlanarBeam) (P : ℝ)
    (u_s w_s φ : ℝ → ℝ) (hu : ContDiff ℝ 2 u_s) (hw : ContDiff ℝ 2 w_s)
    (hφ : ContDiff ℝ 1 φ)
    (hperp : ∀ x ∈ Set.Icc 0 beam.length, IsPerpendicularSection u_s w_s φ x)
    (hlam : ∀ x ∈ Set.Icc 0 beam.length, 0 < centerlineStretch u_s w_s x)
    (hnonneg : ∀ x ∈ Set.Icc 0 beam.length, ∀ᵐ z ∂beam.section.measure,
      0 ≤ centerlineStretch u_s w_s x + z * deriv φ x) :
    beamPotentialEnergy beam.length beam.axialStiffness beam.flexuralStiffness P u_s w_s =
      beamStrainEnergy beam u_s w_s φ - P * u_s 0 := by
  have hu1 : Differentiable ℝ u_s := hu.differentiable (by decide)
  have hw1 : Differentiable ℝ w_s := hw.differentiable (by decide)
  have hφ1 : Differentiable ℝ φ := hφ.differentiable (by decide)
  have hu2 : Differentiable ℝ (deriv u_s) := hu.differentiable_deriv_two
  have hw2 : Differentiable ℝ (deriv w_s) := hw.differentiable_deriv_two
  rw [beamStrainEnergy_eq_double_integral beam u_s w_s φ
    (fun x _ ↦ hu1 x) (fun x _ ↦ hw1 x) (fun x _ ↦ hφ1 x) hperp hnonneg]
  rw [beamPotentialEnergy]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ beam.length := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx_ne hx
  rw [Set.uIoc_of_le beam.length_pos.le] at hx
  have hx_oo : x ∈ Set.Ioo 0 beam.length := ⟨hx.1, lt_of_le_of_ne hx.2 hx_ne⟩
  have hx_cc : x ∈ Set.Icc 0 beam.length := Set.Ioo_subset_Icc_self hx_oo
  have hperp_nhds : ∀ᶠ t in 𝓝 x, IsPerpendicularSection u_s w_s φ t :=
    Filter.eventually_of_mem (Icc_mem_nhds hx_oo.1 hx_oo.2) hperp
  rw [← biotStrain_def,
    ← deriv_rotation_eq_beamCenterlineCurvature (hu2 x) (hw2 x) (hφ1 x)
      hperp_nhds (hlam x hx_cc)]

/-- The straight uniform axial compression state `u_s = uniformCompressionDispU L EA P`,
`w_s = uniformCompressionDispW L EA P`, `φ = 0` solves the exact first-order fundamental beam ODE
system `IsFundamentalBeamODE` with axial force `X_ab = P`, zero shear and end moment, and left-end
displacement `u_a = P * L / EA`. -/
theorem uniformCompression_isFundamentalBeamODE {EI EA P L : ℝ} (hEI : EI ≠ 0) (hEA : EA ≠ 0) :
    IsFundamentalBeamODE EI EA P 0 0 (P * L / EA) 0 L
      (uniformCompressionDispU L EA P) (uniformCompressionDispW L EA P) (fun _ ↦ 0) := by
  rw [isFundamentalBeamODE_iff]
  refine ⟨hEI, hEA, fun x _ ↦ ?_⟩
  have hdu : HasDerivAt (uniformCompressionDispU L EA P)
      (uniformCompressionStretch EA P - 1) x := by
    convert (hasDerivAt_sub_left L x).const_mul (1 - uniformCompressionStretch EA P) using 1
    · ext t
      simp [uniformCompressionDispU]
    · ring
  have hdw : HasDerivAt (uniformCompressionDispW L EA P) 0 x := hasDerivAt_const x 0
  have hdφ : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 x := hasDerivAt_const x 0
  refine ⟨hdφ.differentiableAt, hdu.differentiableAt, hdw.differentiableAt, ?_, ?_, ?_⟩
  · rw [hdφ.deriv, uniformCompressionDispW_eq_zero]
    ring
  · rw [hdu.deriv, uniformCompressionStretch_eq, Real.cos_zero, Real.sin_zero]
    field_simp
    ring
  · rw [hdw.deriv, Real.sin_zero, mul_zero]

end Papers.arxiv_2104_09262
