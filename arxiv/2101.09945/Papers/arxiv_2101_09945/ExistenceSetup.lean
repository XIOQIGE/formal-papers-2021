module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruki Tadano, Yoshihiko Susuki, Atsushi
   Ishigame, "Asymptotic Assessment of Distribution Voltage Profile Using a Nonlinear ODE
   Model", arXiv:2101.09945 (v1), https://arxiv.org/abs/2101.09945, DOI:
   https://doi.org/10.1587/nolta.13.149. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09945.PerturbationTheorems
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Appendix A Reduction, Shooting Formulation, and Phase Reconstruction

This module formalizes Steps 1–2 and phase reconstruction of Appendix A (``)
of Haruki Tadano, Yoshihiko Susuki, and Atsushi Ishigame, *Asymptotic Assessment of Distribution
Voltage Profile Using a Nonlinear ODE Model* (`arXiv:2101.09945v1`):

1. Exact integration and $C^1([0, L])$ uniqueness of $s(x)$ (`exactSProfile`,
   `eq_exactSProfile_of_derivWithin`).
2. The reduced $(v, w)$ nonlinear TPBV system (`IsReducedVWTPBVSolution`, `\eqref{eqn:ode_vw}`)
   and initial-value shooting formulation (`IsShootingIVPSolution`, `\eqref{eqn:ode2}`), including
   existence and uniqueness of the unperturbed $\lambda = 0$ shooting trajectory and derivation of
   the endpoint map $\phi(\eta, 0) = \eta$ with $\phi(0, 0) = 0$ and $\partial_\eta \phi(0, 0) = 1$.
3. Counterexample to Appendix A line 936's unneeded claim $(\mathrm{d}\eta^\ast/\mathrm{d}\lambda)
   |_{\lambda = 0} \neq 0$ (`erratum_appendixA_shootingBranch_deriv_zero`).
4. Reconstruction of $\theta(x) = \int_0^x -s(\xi)/v(\xi)^2\,d\xi$ and lifting to a full
   four-dimensional `IsNonlinearTPBVSolution` (`reconstructedThetaProfile`,
   `isNonlinearTPBVSolution_of_isReducedVWTPBVSolution`).

## Main declarations

- `Papers.arxiv_2101_09945.exactSProfile`, `Papers.arxiv_2101_09945.contDiffOn_exactSProfile`,
  `Papers.arxiv_2101_09945.derivWithin_exactSProfile`,
  `Papers.arxiv_2101_09945.eq_exactSProfile_of_derivWithin`
- `Papers.arxiv_2101_09945.IsReducedVWTPBVSolution`,
  `Papers.arxiv_2101_09945.IsShootingIVPSolution`,
  `Papers.arxiv_2101_09945.isReducedVWTPBVSolution_of_isShootingIVPSolution`
- `Papers.arxiv_2101_09945.isShootingIVPSolution_lambda_zero`,
  `Papers.arxiv_2101_09945.eqOn_of_isShootingIVPSolution_lambda_zero`,
  `Papers.arxiv_2101_09945.shootingEndpointLambdaZero`,
  `Papers.arxiv_2101_09945.hasDerivAt_shootingEndpoint_lambda_zero`,
  `Papers.arxiv_2101_09945.erratum_appendixA_shootingBranch_deriv_zero`
- `Papers.arxiv_2101_09945.reconstructedThetaProfile`,
  `Papers.arxiv_2101_09945.isNonlinearTPBVSolution_of_isReducedVWTPBVSolution`

## Source correspondence

- Appendix A (``, lines 874–879) $\leftrightarrow$ `exactSProfile`,
  `contDiffOn_exactSProfile`, `derivWithin_exactSProfile`, `eq_exactSProfile_of_derivWithin`
- Appendix A (``, ``, ``, lines 882–938)
  $\leftrightarrow$ `IsReducedVWTPBVSolution`, `IsShootingIVPSolution`,
  `isShootingIVPSolution_lambda_zero`, `eqOn_of_isShootingIVPSolution_lambda_zero`,
  `shootingEndpointLambdaZero`, `hasDerivAt_shootingEndpoint_lambda_zero`,
  `erratum_appendixA_shootingBranch_deriv_zero`
- Appendix A (lines 942–943) $\leftrightarrow$ `reconstructedThetaProfile`,
  `isNonlinearTPBVSolution_of_isReducedVWTPBVSolution`

## Formalization notes

In Appendix A line 936 of `arXiv:2101.09945v1`, the paper asserts $(\mathrm{d}\eta^\ast /
\mathrm{d}\lambda)_{\lambda = 0} \neq 0$ from the implicit function theorem. This fails whenever
$\int_0^L (G \tilde{p} + B \tilde{q})\,dx = 0$ (e.g., $\tilde{p} = \tilde{q} = 0$, proved in
`erratum_appendixA_shootingBranch_deriv_zero`), though it is unnecessary for Theorem 3.1.
See `Papers/arxiv_2101_09945/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2101_09945

/-! ### Appendix A Step 1: Explicit Self-Consistent Solution for $s(x)$ -/

/-- The explicit self-consistent ancillary profile
$$s(x) = \int_L^x \varepsilon \frac{B \tilde{p}(\xi) - G \tilde{q}(\xi)}{G^2 + B^2}\,d\xi$$
solving $s'(x) = \varepsilon (B \tilde{p}(x) - G \tilde{q}(x))/(G^2 + B^2)$ with terminal boundary
condition $s(L) = 0$ (Appendix A, lines 874–879). -/
noncomputable def exactSProfile (L G B ε : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in L..x, ε * ((B * pTilde ξ - G * qTilde ξ) / (G ^ 2 + B ^ 2))

theorem exactSProfile_def (L G B ε : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactSProfile L G B ε pTilde qTilde x =
      ∫ ξ in L..x, ε * ((B * pTilde ξ - G * qTilde ξ) / (G ^ 2 + B ^ 2)) := by
  rfl

@[simp, grind =]
theorem exactSProfile_apply (L G B ε : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactSProfile L G B ε pTilde qTilde x =
      ∫ ξ in L..x, ε * ((B * pTilde ξ - G * qTilde ξ) / (G ^ 2 + B ^ 2)) := by
  rfl

theorem exactSProfile_at_L (L G B ε : ℝ) (pTilde qTilde : ℝ → ℝ) :
    exactSProfile L G B ε pTilde qTilde L = 0 := by
  simp

theorem exactSProfile_zero_eps (L G B : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactSProfile L G B 0 pTilde qTilde x = 0 := by
  simp

theorem exactSProfile_eq_mul_one (L G B ε : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactSProfile L G B ε pTilde qTilde x =
      ε * exactSProfile L G B 1 pTilde qTilde x := by
  simp [intervalIntegral.integral_const_mul]

/-- The explicit profile `exactSProfile` scales as $\varepsilon s_1(x)$ where
$s_1 = \mathrm{pertS1}$. -/
theorem exactSProfile_eq_mul_pertS1 (L G B ε : ℝ) (pTilde qTilde : ℝ → ℝ) (x : ℝ) :
    exactSProfile L G B ε pTilde qTilde x =
      ε * pertS1 L G B pTilde qTilde x := by
  simp [intervalIntegral.integral_const_mul]

theorem contDiffOn_exactSProfile {L : ℝ} (hL : 0 < L) (G B ε : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContDiffOn ℝ 1 (exactSProfile L G B ε pTilde qTilde) (Set.Icc 0 L) := by
  have hcont : ContinuousOn
      (fun ξ ↦ ε * ((B * pTilde ξ - G * qTilde ξ) / (G ^ 2 + B ^ 2))) (Set.Icc 0 L) :=
    continuousOn_const.mul
      (((continuousOn_const.mul hp).sub (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2))
  exact contDiffOn_integral_right_of_continuousOn_Icc hL hcont

theorem continuousOn_exactSProfile {L : ℝ} (hL : 0 < L) (G B ε : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L)) :
    ContinuousOn (exactSProfile L G B ε pTilde qTilde) (Set.Icc 0 L) :=
  (contDiffOn_exactSProfile hL G B ε hp hq).continuousOn

theorem derivWithin_exactSProfile {L : ℝ} (hL : 0 < L) (G B ε : ℝ) {pTilde qTilde : ℝ → ℝ}
    (hp : ContinuousOn pTilde (Set.Icc 0 L)) (hq : ContinuousOn qTilde (Set.Icc 0 L))
    {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    derivWithin (exactSProfile L G B ε pTilde qTilde) (Set.Icc 0 L) x =
      (constSusceptance B x * scaledPower ε pTilde x -
        constConductance G x * scaledPower ε qTilde x) /
        (constConductance G x ^ 2 + constSusceptance B x ^ 2) := by
  have hcont : ContinuousOn
      (fun ξ ↦ ε * ((B * pTilde ξ - G * qTilde ξ) / (G ^ 2 + B ^ 2))) (Set.Icc 0 L) :=
    continuousOn_const.mul
      (((continuousOn_const.mul hp).sub (continuousOn_const.mul hq)).div_const (G ^ 2 + B ^ 2))
  have hd := derivWithin_integral_right_of_continuousOn_Icc hL hcont hx
  change derivWithin (exactSProfile L G B ε pTilde qTilde) (Set.Icc 0 L) x = _ at hd
  rw [hd]
  simp only [constSusceptance_apply, constConductance_apply, scaledPower_apply]
  ring

/-- Uniqueness of $s(x)$ in Appendix A (line 879): any $C^1([0, L])$ function $s$ satisfying
`\eqref{eqn:ds/dx}` on $[0, L]$ with terminal condition $s(L) = 0$ coincides with `exactSProfile`
on $[0, L]$. -/
theorem eq_exactSProfile_of_derivWithin {L : ℝ} (hL : 0 < L) (G B ε : ℝ)
    {pTilde qTilde s : ℝ → ℝ} (hp : ContinuousOn pTilde (Set.Icc 0 L))
    (hq : ContinuousOn qTilde (Set.Icc 0 L)) (hs : ContDiffOn ℝ 1 s (Set.Icc 0 L))
    (hds : ∀ x ∈ Set.Icc 0 L, derivWithin s (Set.Icc 0 L) x =
      (constSusceptance B x * scaledPower ε pTilde x -
        constConductance G x * scaledPower ε qTilde x) /
        (constConductance G x ^ 2 + constSusceptance B x ^ 2))
    (hsL : s L = 0) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    s x = exactSProfile L G B ε pTilde qTilde x :=
  eqOn_of_derivWithin_eq_of_eq_right hL hs (contDiffOn_exactSProfile hL G B ε hp hq)
    (fun y hy ↦ by rw [hds y hy, derivWithin_exactSProfile hL G B ε hp hq hy])
    (hsL.trans (exactSProfile_at_L L G B ε pTilde qTilde).symm) hx

/-! ### Appendix A Step 2: Reduced $(v, w)$ TPBV Problem and Shooting IVP -/

/-- Predicate stating that $(v, w)$ is a $C^1([0, L])$ solution with $v > 0$ and
$G^2 + B^2 \neq 0$ of the reduced two-dimensional nonlinear TPBV problem `\eqref{eqn:ode_vw}` on
$[0, L]$ (Appendix A, lines 882–895). -/
def IsReducedVWTPBVSolution (L G B ε : ℝ) (pTilde qTilde s v w : ℝ → ℝ) : Prop :=
  G ^ 2 + B ^ 2 ≠ 0 ∧
  ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 w (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, 0 < v x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin v (Set.Icc 0 L) x = w x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x =
    (s x) ^ 2 / (v x) ^ 3 - ε * ((G * pTilde x + B * qTilde x) / (v x * (G ^ 2 + B ^ 2)))) ∧
  v 0 = 1 ∧ w L = 0

theorem isReducedVWTPBVSolution_def (L G B ε : ℝ) (pTilde qTilde s v w : ℝ → ℝ) :
    IsReducedVWTPBVSolution L G B ε pTilde qTilde s v w =
      (G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 w (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, 0 < v x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v (Set.Icc 0 L) x = w x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x =
        (s x) ^ 2 / (v x) ^ 3 - ε * ((G * pTilde x + B * qTilde x) / (v x * (G ^ 2 + B ^ 2)))) ∧
      v 0 = 1 ∧ w L = 0) := by
  rfl

@[simp, grind =]
theorem isReducedVWTPBVSolution_iff (L G B ε : ℝ) (pTilde qTilde s v w : ℝ → ℝ) :
    IsReducedVWTPBVSolution L G B ε pTilde qTilde s v w ↔
      G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 w (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, 0 < v x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v (Set.Icc 0 L) x = w x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x =
        (s x) ^ 2 / (v x) ^ 3 - ε * ((G * pTilde x + B * qTilde x) / (v x * (G ^ 2 + B ^ 2)))) ∧
      v 0 = 1 ∧ w L = 0 := by
  rfl

/-- Predicate stating that $(v, w)$ is a $C^1([0, L])$ solution with $v > 0$ and
$G^2 + B^2 \neq 0$ of the shooting initial-value problem `\eqref{eqn:ode2}` on $[0, L]$ with
initial data $v(0) = 1$, $w(0) = \eta$ and parameter $\lambda$ (`lambdaParam`) (Appendix A, lines
900–915). -/
def IsShootingIVPSolution (L G B η lambdaParam : ℝ) (pTilde qTilde s v w : ℝ → ℝ) : Prop :=
  G ^ 2 + B ^ 2 ≠ 0 ∧
  ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
  ContDiffOn ℝ 1 w (Set.Icc 0 L) ∧
  (∀ x ∈ Set.Icc 0 L, 0 < v x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin v (Set.Icc 0 L) x = w x) ∧
  (∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x =
    (s x) ^ 2 / (v x) ^ 3 -
      lambdaParam * ((G * pTilde x + B * qTilde x) / (v x * (G ^ 2 + B ^ 2)))) ∧
  v 0 = 1 ∧ w 0 = η

theorem isShootingIVPSolution_def (L G B η lambdaParam : ℝ) (pTilde qTilde s v w : ℝ → ℝ) :
    IsShootingIVPSolution L G B η lambdaParam pTilde qTilde s v w =
      (G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 w (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, 0 < v x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v (Set.Icc 0 L) x = w x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x =
        (s x) ^ 2 / (v x) ^ 3 -
          lambdaParam * ((G * pTilde x + B * qTilde x) / (v x * (G ^ 2 + B ^ 2)))) ∧
      v 0 = 1 ∧ w 0 = η) := by
  rfl

@[simp, grind =]
theorem isShootingIVPSolution_iff (L G B η lambdaParam : ℝ) (pTilde qTilde s v w : ℝ → ℝ) :
    IsShootingIVPSolution L G B η lambdaParam pTilde qTilde s v w ↔
      G ^ 2 + B ^ 2 ≠ 0 ∧
      ContDiffOn ℝ 1 v (Set.Icc 0 L) ∧
      ContDiffOn ℝ 1 w (Set.Icc 0 L) ∧
      (∀ x ∈ Set.Icc 0 L, 0 < v x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin v (Set.Icc 0 L) x = w x) ∧
      (∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x =
        (s x) ^ 2 / (v x) ^ 3 -
          lambdaParam * ((G * pTilde x + B * qTilde x) / (v x * (G ^ 2 + B ^ 2)))) ∧
      v 0 = 1 ∧ w 0 = η := by
  rfl

/-- Any solution $(v, w)$ of the shooting IVP `\eqref{eqn:ode2}` at parameter
$\lambda = \varepsilon$ whose terminal value satisfies $\phi(\eta, \varepsilon) := w(L) = 0$
(`\eqref{eqn:goal}`) solves the reduced $(v, w)$ TPBV problem `\eqref{eqn:ode_vw}`. -/
theorem isReducedVWTPBVSolution_of_isShootingIVPSolution {L G B η ε : ℝ}
    {pTilde qTilde s v w : ℝ → ℝ}
    (hshoot : IsShootingIVPSolution L G B η ε pTilde qTilde s v w) (hwL : w L = 0) :
    IsReducedVWTPBVSolution L G B ε pTilde qTilde s v w := by
  rcases hshoot with ⟨hGB, hv, hw, hpos, hdv, hdw, hv0, _⟩
  exact ⟨hGB, hv, hw, hpos, hdv, hdw, hv0, hwL⟩

/-- At the unperturbed parameter $\lambda = 0$ (where $s = 0$), for any initial slope $\eta$ with
$1 + \eta L > 0$ and $G^2 + B^2 \neq 0$, the affine voltage profile $v(x) = 1 + \eta x$ and
constant gradient $w(x) = \eta$ solve the shooting IVP `\eqref{eqn:ode2}` on $[0, L]$
(Appendix A, line 919). -/
theorem isShootingIVPSolution_lambda_zero {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) (η : ℝ) (hη : 0 < 1 + η * L) (pTilde qTilde : ℝ → ℝ) :
    IsShootingIVPSolution L G B η 0 pTilde qTilde 0 (fun x ↦ 1 + η * x) (fun _ ↦ η) := by
  have hU : UniqueDiffOn ℝ (Set.Icc 0 L) := uniqueDiffOn_Icc hL
  refine ⟨hGB, contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id), contDiffOn_const,
    ?_, ?_, ?_, by ring, rfl⟩
  · intro x hx
    rcases le_or_gt 0 η with hη0 | hη0
    · have : 0 ≤ η * x := mul_nonneg hη0 hx.1
      linarith
    · have : η * L ≤ η * x := mul_le_mul_of_nonpos_left hx.2 hη0.le
      linarith
  · intro x hx
    have hd : HasDerivWithinAt (fun y ↦ 1 + η * y) (0 + η * 1) (Set.Icc 0 L) x :=
      (hasDerivWithinAt_const x (Set.Icc 0 L) (1 : ℝ)).add
        ((hasDerivWithinAt_id x (Set.Icc 0 L)).const_mul η)
    simpa using hd.derivWithin (hU x hx)
  · intro x hx
    rw [(hasDerivWithinAt_const x (Set.Icc 0 L) η).derivWithin (hU x hx)]
    simp

/-- Uniqueness of the unperturbed $\lambda = 0$ shooting IVP (Appendix A, lines 919, 925): every
solution $(v, w)$ of `IsShootingIVPSolution` at $\lambda = 0$ and $s = 0$ on $[0, L]$ ($L > 0$)
satisfies $w(x) = \eta$ and $v(x) = 1 + \eta x$ on $[0, L]$, and hence $w(L) = \eta$. -/
theorem eqOn_of_isShootingIVPSolution_lambda_zero {L : ℝ} (hL : 0 < L) {G B η : ℝ}
    {pTilde qTilde v w : ℝ → ℝ}
    (h : IsShootingIVPSolution L G B η 0 pTilde qTilde 0 v w) :
    Set.EqOn w (fun _ ↦ η) (Set.Icc 0 L) ∧
    Set.EqOn v (fun x ↦ 1 + η * x) (Set.Icc 0 L) ∧
    w L = η := by
  rcases h with ⟨_, hv, hw, _, hdv, hdw, hv0, hw0⟩
  have hU : UniqueDiffOn ℝ (Set.Icc 0 L) := uniqueDiffOn_Icc hL
  have hEqW : Set.EqOn w (fun _ ↦ η) (Set.Icc 0 L) := by
    refine eqOn_of_derivWithin_eq_of_eq_zero hL hw contDiffOn_const (fun x hx ↦ ?_) hw0
    rw [hdw x hx, (hasDerivWithinAt_const x (Set.Icc 0 L) η).derivWithin (hU x hx)]
    simp
  have hEqV : Set.EqOn v (fun x ↦ 1 + η * x) (Set.Icc 0 L) := by
    refine eqOn_of_derivWithin_eq_of_eq_zero hL hv
      (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) (fun x hx ↦ ?_) (by simp [hv0])
    have hd : HasDerivWithinAt (fun y ↦ 1 + η * y) (0 + η * 1) (Set.Icc 0 L) x :=
      (hasDerivWithinAt_const x (Set.Icc 0 L) (1 : ℝ)).add
        ((hasDerivWithinAt_id x (Set.Icc 0 L)).const_mul η)
    rw [hdv x hx, hEqW hx]
    simpa using (hd.derivWithin (hU x hx)).symm
  exact ⟨hEqW, hEqV, hEqW ⟨hL.le, le_rfl⟩⟩

/-- The unperturbed ($\lambda = 0$) shooting endpoint map $\phi(\eta, 0) := w(L, 0, (1, \eta), 0) =
\eta$ of Appendix A (lines 919, 925, 933–935), justified by
`eqOn_of_isShootingIVPSolution_lambda_zero`. -/
def shootingEndpointLambdaZero (η : ℝ) : ℝ :=
  η

theorem shootingEndpointLambdaZero_def (η : ℝ) :
    shootingEndpointLambdaZero η = η := by
  rfl

@[simp, grind =]
theorem shootingEndpointLambdaZero_apply (η : ℝ) :
    shootingEndpointLambdaZero η = η := by
  rfl

theorem shootingEndpointLambdaZero_eq_of_isShootingIVPSolution {L : ℝ} (hL : 0 < L) {G B η : ℝ}
    {pTilde qTilde v w : ℝ → ℝ}
    (h : IsShootingIVPSolution L G B η 0 pTilde qTilde 0 v w) :
    w L = shootingEndpointLambdaZero η :=
  (eqOn_of_isShootingIVPSolution_lambda_zero hL h).2.2

theorem shootingEndpointLambdaZero_zero :
    shootingEndpointLambdaZero 0 = 0 := by
  rfl

theorem hasDerivAt_shootingEndpoint_lambda_zero :
    HasDerivAt shootingEndpointLambdaZero 1 0 :=
  hasDerivAt_id 0

theorem deriv_shootingEndpoint_lambda_zero_ne_zero :
    deriv shootingEndpointLambdaZero 0 ≠ 0 := by
  rw [hasDerivAt_shootingEndpoint_lambda_zero.deriv]
  exact one_ne_zero

/-- Erratum counterexample for Appendix A line 936 of `arXiv:2101.09945v1`: under the valid
standing assumptions $L > 0$, $G^2 + B^2 \neq 0$, and $\tilde{p} = \tilde{q} = 0 \in C^0[0, L]$,
the constant flat profile $(v, w) \equiv (1, 0)$ solves the shooting IVP `\eqref{eqn:ode2}` with
$\eta^\ast(\lambda) = 0$ and $w(L) = 0$ for every $\lambda \in \mathbb{R}$; conversely, for any
$\delta > 0$, any local shooting branch $\eta^\ast : \mathbb{R} \to \mathbb{R}$ solving
`\eqref{eqn:ode2}` with $w(L) = 0$ on the open interval $(-\delta, \delta)$ vanishes identically
on $(-\delta, \delta)$, so `HasDerivAt ηStar 0 0` and
$(\mathrm{d}\eta^\ast / \mathrm{d}\lambda)|_{\lambda = 0} = 0$, refuting the paper's claim
$(\mathrm{d}\eta^\ast / \mathrm{d}\lambda)_{\lambda = 0} \neq 0$. -/
theorem erratum_appendixA_shootingBranch_deriv_zero {L : ℝ} (hL : 0 < L) {G B : ℝ}
    (hGB : G ^ 2 + B ^ 2 ≠ 0) :
    (∀ lam : ℝ,
      IsShootingIVPSolution L G B 0 lam 0 0 (exactSProfile L G B lam 0 0)
        (fun _ ↦ 1) (fun _ ↦ 0) ∧ (fun _ : ℝ ↦ (0 : ℝ)) L = 0) ∧
    ∀ δ : ℝ, 0 < δ → ∀ ηStar : ℝ → ℝ,
      (∀ lam ∈ Set.Ioo (-δ) δ, ∃ v w : ℝ → ℝ,
        IsShootingIVPSolution L G B (ηStar lam) lam 0 0 (exactSProfile L G B lam 0 0) v w ∧
          w L = 0) →
      (∀ lam ∈ Set.Ioo (-δ) δ, ηStar lam = 0) ∧ HasDerivAt ηStar 0 0 ∧ deriv ηStar 0 = 0 := by
  constructor
  · intro lam
    refine ⟨⟨hGB, contDiffOn_const, contDiffOn_const, fun _ _ ↦ by norm_num, ?_, ?_, rfl, rfl⟩,
      rfl⟩
    · intro x hx
      exact (hasDerivWithinAt_const x (Set.Icc 0 L) (1 : ℝ)).derivWithin (uniqueDiffOn_Icc hL x hx)
    · intro x hx
      rw [(hasDerivWithinAt_const x (Set.Icc 0 L) (0 : ℝ)).derivWithin (uniqueDiffOn_Icc hL x hx)]
      simp [exactSProfile_apply]
  · intro δ hδ ηStar hbranch
    have hzero : ∀ lam ∈ Set.Ioo (-δ) δ, ηStar lam = 0 := by
      intro lam hlam
      rcases hbranch lam hlam with ⟨v, w, hshoot, hwL⟩
      rcases hshoot with ⟨_, _, hw_cd, _, _, hdw, _, hw0⟩
      have hdw_zero : ∀ x ∈ Set.Icc 0 L, derivWithin w (Set.Icc 0 L) x = 0 := by
        intro x hx
        rw [hdw x hx]
        simp [exactSProfile_apply]
      have hEq := eqOn_zero_of_derivWithin_eq_zero_of_eq_right hL hw_cd hdw_zero hwL
      have h0 := hEq ⟨le_rfl, hL.le⟩
      exact hw0.symm.trans h0
    have hnhds : Set.Ioo (-δ) δ ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) hδ
    have hev : ηStar =ᶠ[nhds (0 : ℝ)] fun _ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem hnhds hzero
    have hderiv : HasDerivAt ηStar 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
    exact ⟨hzero, hderiv, hderiv.deriv⟩

/-! ### Phase Reconstruction and Bridge to the 4D Nonlinear TPBV Problem -/

/-- The reconstructed voltage phase profile
$$\theta(x) = \int_0^x -\frac{s(\xi)}{v(\xi)^2}\,d\xi$$
solving the initial-value problem $\theta'(x) = -s(x)/v(x)^2$ with $\theta(0) = 0$ (Appendix A,
line 942). -/
noncomputable def reconstructedThetaProfile (s v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..x, - s ξ / (v ξ) ^ 2

theorem reconstructedThetaProfile_def (s v : ℝ → ℝ) (x : ℝ) :
    reconstructedThetaProfile s v x = ∫ ξ in (0 : ℝ)..x, - s ξ / (v ξ) ^ 2 := by
  rfl

@[simp, grind =]
theorem reconstructedThetaProfile_apply (s v : ℝ → ℝ) (x : ℝ) :
    reconstructedThetaProfile s v x = ∫ ξ in (0 : ℝ)..x, - s ξ / (v ξ) ^ 2 := by
  rfl

theorem reconstructedThetaProfile_zero (s v : ℝ → ℝ) :
    reconstructedThetaProfile s v 0 = 0 := by
  simp

theorem contDiffOn_reconstructedThetaProfile {L : ℝ} (hL : 0 < L) {s v : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc 0 L)) (hv : ContinuousOn v (Set.Icc 0 L))
    (hpos : ∀ x ∈ Set.Icc 0 L, 0 < v x) :
    ContDiffOn ℝ 1 (reconstructedThetaProfile s v) (Set.Icc 0 L) := by
  have hcont : ContinuousOn (fun ξ ↦ - s ξ / (v ξ) ^ 2) (Set.Icc 0 L) :=
    hs.neg.div (hv.pow 2) (fun x hx ↦ pow_ne_zero 2 (ne_of_gt (hpos x hx)))
  exact contDiffOn_integral_zero_of_continuousOn_Icc hL hcont

theorem derivWithin_reconstructedThetaProfile {L : ℝ} (hL : 0 < L) {s v : ℝ → ℝ}
    (hs : ContinuousOn s (Set.Icc 0 L)) (hv : ContinuousOn v (Set.Icc 0 L))
    (hpos : ∀ x ∈ Set.Icc 0 L, 0 < v x) {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    derivWithin (reconstructedThetaProfile s v) (Set.Icc 0 L) x = - s x / (v x) ^ 2 := by
  have hcont : ContinuousOn (fun ξ ↦ - s ξ / (v ξ) ^ 2) (Set.Icc 0 L) :=
    hs.neg.div (hv.pow 2) (fun y hy ↦ pow_ne_zero 2 (ne_of_gt (hpos y hy)))
  exact derivWithin_integral_zero_of_continuousOn_Icc hL hcont hx

/-- Bridge theorem (Appendix A, lines 942–943): any solution $(v, w)$ of the reduced nonlinear TPBV
problem `IsReducedVWTPBVSolution` with $s = \mathrm{exactSProfile}$ lifts via
$\theta = \mathrm{reconstructedThetaProfile}\ s\ v$ to a full $C^1([0, L])$ solution
$(\theta, v, s, w)$ of the four-dimensional nonlinear TPBV problem `IsNonlinearTPBVSolution`. -/
theorem isNonlinearTPBVSolution_of_isReducedVWTPBVSolution {L : ℝ} (hL : 0 < L) {G B : ℝ} (ε : ℝ)
    {pTilde qTilde v w : ℝ → ℝ} (hp : ContinuousOn pTilde (Set.Icc 0 L))
    (hq : ContinuousOn qTilde (Set.Icc 0 L))
    (hvw : IsReducedVWTPBVSolution L G B ε pTilde qTilde
      (exactSProfile L G B ε pTilde qTilde) v w) :
    IsNonlinearTPBVSolution L (constConductance G) (constSusceptance B)
      (scaledPower ε pTilde) (scaledPower ε qTilde)
      (reconstructedThetaProfile (exactSProfile L G B ε pTilde qTilde) v)
      v (exactSProfile L G B ε pTilde qTilde) w := by
  rcases hvw with ⟨hGB, hv_cd, hw_cd, hv_pos, hdv, hdw, hv0, hwL⟩
  let s := exactSProfile L G B ε pTilde qTilde
  have hs_cd : ContDiffOn ℝ 1 s (Set.Icc 0 L) := contDiffOn_exactSProfile hL G B ε hp hq
  have hθ_cd : ContDiffOn ℝ 1 (reconstructedThetaProfile s v) (Set.Icc 0 L) :=
    contDiffOn_reconstructedThetaProfile hL hs_cd.continuousOn hv_cd.continuousOn hv_pos
  rw [isNonlinearTPBVSolution_iff, isNonlinearODESolution_iff, hasTPBVBoundary_iff]
  refine ⟨⟨hθ_cd, hv_cd, hs_cd, hw_cd,
      fun _ _ ↦ by simpa [constConductance_apply, constSusceptance_apply] using hGB,
      hv_pos, ?_, hdv, ?_, ?_⟩,
    reconstructedThetaProfile_zero s v, hv0, exactSProfile_at_L L G B ε pTilde qTilde, hwL⟩
  · intro x hx
    exact derivWithin_reconstructedThetaProfile hL hs_cd.continuousOn hv_cd.continuousOn hv_pos hx
  · intro x hx
    exact derivWithin_exactSProfile hL G B ε hp hq hx
  · intro x hx
    rw [hdw x hx]
    simp only [constConductance_apply, constSusceptance_apply, scaledPower_apply]
    ring

end Papers.arxiv_2101_09945
