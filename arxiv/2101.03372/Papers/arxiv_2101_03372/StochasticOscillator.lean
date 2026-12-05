module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele D'Ambrosio, Carmela Scalone, "On
   the numerical solution of stochastic oscillators driven by time-varying and random forces",
   arXiv:2101.03372, https://arxiv.org/abs/2101.03372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts
public import Papers.arxiv_2101_03372.Propagator

import TauCeti.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Stochastic Harmonic Oscillator, Variation-of-Constants Solution, and Discretizations

Exact continuous $L^2(P)$ variation-of-constants solution and stochastic trigonometric
semi-discretization for the second-order undamped linear stochastic harmonic oscillator driven by a
deterministic time-varying forcing $g(t)$ and additive Gaussian white noise $\varepsilon\,\dot{W}_t$
from Section 2 of R. D'Ambrosio and C. Scalone, *On the numerical solution of stochastic oscillators
driven by time-varying and random forces* (`arXiv:2101.03372v1`):
$$
  \mathrm{d}X_t = V_t\,\mathrm{d}t, \qquad
  \mathrm{d}V_t = -\omega^2 X_t\,\mathrm{d}t + g(t)\,\mathrm{d}t + \varepsilon\,\mathrm{d}W_t,
$$
where $\omega > 0$ and $W$ is a standard real pre-Brownian motion (`IsPreBrownianReal W P`).

## Main declarations

* `Papers.«arxiv-2101.03372».sinKernelL2`, `Papers.«arxiv-2101.03372».cosKernelL2`: trigonometric
  kernels $s \mapsto \sin((t - s)\omega)$ and $s \mapsto \cos((t - s)\omega)$ in
  `Lp ℝ 2 (timeMeasure t)`.
* `Papers.«arxiv-2101.03372».stochPositionL2`, `Papers.«arxiv-2101.03372».stochVelocityL2`:
  Paley–Wiener–Zygmund $L^2(P)$ stochastic integrals
  $\varepsilon\omega^{-1}\int_0^t \sin((t - s)\omega)\,\mathrm{d}W_s$ and
  $\varepsilon\int_0^t \cos((t - s)\omega)\,\mathrm{d}W_s$, together with their integration-by-parts
  identities (`stochPositionL2_eq_integral_toL2`, `stochVelocityL2_eq_sub_integral_toL2`).
* `Papers.«arxiv-2101.03372».exactPositionL2`, `Papers.«arxiv-2101.03372».exactVelocityL2`: exact
  variation-of-constants trajectory $(X_t, V_t)$ in `Lp ℝ 2 P` (`\eqref{var_constant}`),
  together with exact integrated $L^2(P)$ SDE verification (`\eqref{syst_XV}`:
  `exactPositionL2_eq_add_intervalIntegral_exactVelocityL2`,
  `exactVelocityL2_eq_add_intervalIntegral_exactPositionL2`).
* `Papers.«arxiv-2101.03372».wienerStepL2`, `Papers.«arxiv-2101.03372».fullyDiscrStateL2`,
  `Papers.«arxiv-2101.03372».semiDiscrStateL2`, `Papers.«arxiv-2101.03372».linearDiscrStateL2`:
  semi-discretized (`\eqref{semidiscr}`), general quadrature-discretized, and linear stochastic
  trigonometric schemes with closed-form unrolling (`fullyDiscrStateL2_eq_unrolled`).

## Source correspondence

* `oscill_arxiv.tex` (`arXiv:2101.03372v1`):
  - Section 2 (`\label{var_const}`): Equations `\eqref{oscillator}`, `\eqref{syst_XV}`,
    `\eqref{var_constant}`, and `\eqref{semidiscr}`.

## Formalization notes

None in Section 2; sign and scaling discrepancies in the unrolled formulas inside the proof of
Theorem 1 in Section 4 are noted under `## Formalization Notes` in
`Papers/arxiv-2101.03372/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03372

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal ENNReal

section StochasticOscillator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Sine kernel $s \mapsto \sin((t - s)\omega)$ as an element of `Lp ℝ 2 (timeMeasure t)`. -/
def sinKernelL2 (ω : ℝ) (t : ℝ≥0) : Lp ℝ 2 (timeMeasure t) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure t
    (g := fun s : ℝ≥0 ↦ Real.sin (((t : ℝ) - (s : ℝ)) * ω)) (by fun_prop)).toLp _

/-- Cosine kernel $s \mapsto \cos((t - s)\omega)$ as an element of `Lp ℝ 2 (timeMeasure t)`. -/
def cosKernelL2 (ω : ℝ) (t : ℝ≥0) : Lp ℝ 2 (timeMeasure t) :=
  (IsPreBrownianReal.memLp_continuous_timeMeasure t
    (g := fun s : ℝ≥0 ↦ Real.cos (((t : ℝ) - (s : ℝ)) * ω)) (by fun_prop)).toLp _

lemma coeFn_sinKernelL2 (ω : ℝ) (t : ℝ≥0) :
    ⇑(sinKernelL2 ω t) =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.sin (((t : ℝ) - (s : ℝ)) * ω) :=
  MemLp.coeFn_toLp _

lemma coeFn_cosKernelL2 (ω : ℝ) (t : ℝ≥0) :
    ⇑(cosKernelL2 ω t) =ᵐ[timeMeasure t] fun s : ℝ≥0 ↦ Real.cos (((t : ℝ) - (s : ℝ)) * ω) :=
  MemLp.coeFn_toLp _

/-- Exact stochastic position integral in `Lp ℝ 2 P`:
$\varepsilon \omega^{-1} \int_0^t \sin((t - s)\omega)\,\mathrm{d}W_s$. -/
def stochPositionL2 (hW : IsPreBrownianReal W P) (ω ε : ℝ) (t : ℝ≥0) : Lp ℝ 2 P :=
  (ε * ω⁻¹) • hW.wienerIntegralL2 t (sinKernelL2 ω t)

/-- Exact stochastic velocity integral in `Lp ℝ 2 P`:
$\varepsilon \int_0^t \cos((t - s)\omega)\,\mathrm{d}W_s$. -/
def stochVelocityL2 (hW : IsPreBrownianReal W P) (ω ε : ℝ) (t : ℝ≥0) : Lp ℝ 2 P :=
  ε • hW.wienerIntegralL2 t (cosKernelL2 ω t)

theorem stochPositionL2_def (hW : IsPreBrownianReal W P) (ω ε : ℝ) (t : ℝ≥0) :
    stochPositionL2 hW ω ε t = (ε * ω⁻¹) • hW.wienerIntegralL2 t (sinKernelL2 ω t) := by rfl

theorem stochVelocityL2_def (hW : IsPreBrownianReal W P) (ω ε : ℝ) (t : ℝ≥0) :
    stochVelocityL2 hW ω ε t = ε • hW.wienerIntegralL2 t (cosKernelL2 ω t) := by rfl

@[simp, grind =] lemma stochPositionL2_zero (hW : IsPreBrownianReal W P) (ω ε : ℝ) :
    stochPositionL2 hW ω ε 0 = 0 := by
  simp [stochPositionL2]

@[simp, grind =] lemma stochVelocityL2_zero (hW : IsPreBrownianReal W P) (ω ε : ℝ) :
    stochVelocityL2 hW ω ε 0 = 0 := by
  simp [stochVelocityL2]

/-- Integration-by-parts formula for `stochPositionL2`:
$\varepsilon \omega^{-1} \int_0^t \sin((t - s)\omega)\,\mathrm{d}W_s =
 \varepsilon \int_0^t \cos((t - u)\omega)\,W_u\,\mathrm{d}u$ in `Lp ℝ 2 P` ($\omega \ne 0$). -/
theorem stochPositionL2_eq_integral_toL2 (hW : IsPreBrownianReal W P) {ω : ℝ} (hω : ω ≠ 0)
    (ε : ℝ) (t : ℝ≥0) :
    stochPositionL2 hW ω ε t =
      ε • ∫ u in (0 : ℝ)..t, Real.cos (((t : ℝ) - u) * ω) • hW.toL2 u.toNNReal := by
  rw [stochPositionL2_def]
  have hφ : ContDiff ℝ 1 (fun u : ℝ ↦ Real.sin (((t : ℝ) - u) * ω)) := by fun_prop
  have hibp := hW.wienerIntegralL2_contDiff_eq_sub_intervalIntegral t hφ (coeFn_sinKernelL2 ω t)
  rw [hibp, sub_self, zero_mul, Real.sin_zero, zero_smul, zero_sub]
  have hderiv : ∀ u : ℝ, deriv (fun x : ℝ ↦ Real.sin (((t : ℝ) - x) * ω)) u =
      -ω * Real.cos (((t : ℝ) - u) * ω) := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ((t : ℝ) - x) * ω) (-ω) u := by
      simpa using ((hasDerivAt_const u (t : ℝ)).sub (hasDerivAt_id' u)).mul_const ω
    rw [h1.sin.deriv]; ring
  simp_rw [hderiv]
  have hint_eq : ∫ u in (0 : ℝ)..t, (-ω * Real.cos (((t : ℝ) - u) * ω)) • hW.toL2 u.toNNReal =
      (-ω) • ∫ u in (0 : ℝ)..t, Real.cos (((t : ℝ) - u) * ω) • hW.toL2 u.toNNReal := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [smul_smul]
  rw [hint_eq, neg_smul, neg_neg, smul_smul]
  have hscalar : (ε * ω⁻¹) * ω = ε := by field_simp [hω]
  rw [hscalar]

/-- Integration-by-parts formula for `stochVelocityL2`:
$\varepsilon \int_0^t \cos((t - s)\omega)\,\mathrm{d}W_s =
 \varepsilon W_t - \varepsilon\omega \int_0^t \sin((t - u)\omega)\,W_u\,\mathrm{d}u$
in `Lp ℝ 2 P`. -/
theorem stochVelocityL2_eq_sub_integral_toL2 (hW : IsPreBrownianReal W P) (ω ε : ℝ) (t : ℝ≥0) :
    stochVelocityL2 hW ω ε t =
      ε • hW.toL2 t -
        (ε * ω) • ∫ u in (0 : ℝ)..t, Real.sin (((t : ℝ) - u) * ω) • hW.toL2 u.toNNReal := by
  rw [stochVelocityL2_def]
  have hφ : ContDiff ℝ 1 (fun u : ℝ ↦ Real.cos (((t : ℝ) - u) * ω)) := by fun_prop
  have hibp := hW.wienerIntegralL2_contDiff_eq_sub_intervalIntegral t hφ (coeFn_cosKernelL2 ω t)
  rw [hibp, sub_self, zero_mul, Real.cos_zero, one_smul]
  have hderiv : ∀ u : ℝ, deriv (fun x : ℝ ↦ Real.cos (((t : ℝ) - x) * ω)) u =
      ω * Real.sin (((t : ℝ) - u) * ω) := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ ((t : ℝ) - x) * ω) (-ω) u := by
      simpa using ((hasDerivAt_const u (t : ℝ)).sub (hasDerivAt_id' u)).mul_const ω
    rw [h1.cos.deriv]; ring
  simp_rw [hderiv]
  have hint_eq : ∫ u in (0 : ℝ)..t, (ω * Real.sin (((t : ℝ) - u) * ω)) • hW.toL2 u.toNNReal =
      ω • ∫ u in (0 : ℝ)..t, Real.sin (((t : ℝ) - u) * ω) • hW.toL2 u.toNNReal := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [smul_smul]
  rw [hint_eq, smul_sub, smul_smul]

/-- Constant scalar embedded in `Lp ℝ 2 P` using the probability measure carried by
`hW : IsPreBrownianReal W P`. -/
def lpConstOfPreBrownian (hW : IsPreBrownianReal W P) (c : ℝ) : Lp ℝ 2 P :=
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  Lp.const 2 P c

theorem lpConstOfPreBrownian_def (hW : IsPreBrownianReal W P) (c : ℝ) :
    lpConstOfPreBrownian hW c =
      let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
      Lp.const 2 P c := by rfl

/-- Exact $L^2(P)$ position variation-of-constants solution $X_t$ (Equation `\eqref{var_constant}`)
for deterministic initial state $(X_0, V_0) \in \mathbb{R}^2$, forcing $g$, frequency $\omega$, and
noise amplitude $\varepsilon$. -/
def exactPositionL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (t : ℝ≥0) :
    Lp ℝ 2 P :=
  lpConstOfPreBrownian hW (detPosition ω X₀ V₀ g t) + stochPositionL2 hW ω ε t

/-- Exact $L^2(P)$ velocity variation-of-constants solution $V_t$
(Equation `\eqref{var_constant}`). -/
def exactVelocityL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (t : ℝ≥0) :
    Lp ℝ 2 P :=
  lpConstOfPreBrownian hW (detVelocity ω X₀ V₀ g t) + stochVelocityL2 hW ω ε t

theorem exactPositionL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (t : ℝ≥0) :
    exactPositionL2 hW ω ε X₀ V₀ g t =
      lpConstOfPreBrownian hW (detPosition ω X₀ V₀ g t) + stochPositionL2 hW ω ε t := by rfl

theorem exactVelocityL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (t : ℝ≥0) :
    exactVelocityL2 hW ω ε X₀ V₀ g t =
      lpConstOfPreBrownian hW (detVelocity ω X₀ V₀ g t) + stochVelocityL2 hW ω ε t := by rfl

@[simp, grind =] lemma exactPositionL2_zero (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ)
    (g : ℝ → ℝ) :
    exactPositionL2 hW ω ε X₀ V₀ g 0 = lpConstOfPreBrownian hW X₀ := by
  simp [exactPositionL2]

@[simp, grind =] lemma exactVelocityL2_zero (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ)
    (g : ℝ → ℝ) :
    exactVelocityL2 hW ω ε X₀ V₀ g 0 = lpConstOfPreBrownian hW V₀ := by
  simp [exactVelocityL2]

private def lpConstCLM (hW : IsPreBrownianReal W P) : ℝ →L[ℝ] Lp ℝ 2 P :=
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  Lp.constL 2 P ℝ

private lemma lpConstCLM_apply (hW : IsPreBrownianReal W P) (c : ℝ) :
    lpConstCLM hW c = lpConstOfPreBrownian hW c := rfl

private def stochPosCont (hW : IsPreBrownianReal W P) (ω ε t : ℝ) : Lp ℝ 2 P :=
  ε • (Real.cos (t * ω) • (∫ u in (0 : ℝ)..t, Real.cos (u * ω) • hW.toL2 u.toNNReal) +
    Real.sin (t * ω) • (∫ u in (0 : ℝ)..t, Real.sin (u * ω) • hW.toL2 u.toNNReal))

private def stochVelIntCont (hW : IsPreBrownianReal W P) (ω ε t : ℝ) : Lp ℝ 2 P :=
  -(ε * ω) • (Real.sin (t * ω) • (∫ u in (0 : ℝ)..t, Real.cos (u * ω) • hW.toL2 u.toNNReal) -
    Real.cos (t * ω) • (∫ u in (0 : ℝ)..t, Real.sin (u * ω) • hW.toL2 u.toNNReal))

private lemma continuous_const_smul_lp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {f : ℝ → F} (hf : Continuous f) :
    Continuous fun x : ℝ ↦ c • f x :=
  (continuous_const : Continuous fun _ : ℝ ↦ c).smul hf

private lemma continuous_toNNReal : Continuous (fun s : ℝ ↦ (s.toNNReal : ℝ)) :=
  continuous_subtype_val.comp continuous_real_toNNReal

private lemma continuous_trigSmul (hW : IsPreBrownianReal W P) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous fun u : ℝ ↦ f u • hW.toL2 u.toNNReal :=
  hf.smul hW.continuous_toL2_toNNReal

private lemma hasDerivAt_trigSmulIntegral (hW : IsPreBrownianReal W P)
    (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, f u • hW.toL2 u.toNNReal)
      (f s • hW.toL2 s.toNNReal) s :=
  intervalIntegral.integral_hasDerivAt_right ((continuous_trigSmul hW f hf).intervalIntegrable 0 s)
    ((continuous_trigSmul hW f hf).stronglyMeasurableAtFilter volume (nhds s))
    (continuous_trigSmul hW f hf).continuousAt

private lemma hasDerivAt_stochPosCont (hW : IsPreBrownianReal W P) (ω ε s : ℝ) :
    HasDerivAt (stochPosCont hW ω ε) (ε • hW.toL2 s.toNNReal + stochVelIntCont hW ω ε s) s := by
  have hd_Ic := hasDerivAt_trigSmulIntegral hW (fun u ↦ Real.cos (u * ω)) (by fun_prop) s
  have hd_Is := hasDerivAt_trigSmulIntegral hW (fun u ↦ Real.sin (u * ω)) (by fun_prop) s
  have hd_lin : HasDerivAt (fun x : ℝ ↦ x * ω) ω s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const ω
  refine (((hd_lin.cos.smul hd_Ic).add (hd_lin.sin.smul hd_Is)).const_smul ε).congr_deriv ?_
  set Ic := ∫ u in (0 : ℝ)..s, Real.cos (u * ω) • hW.toL2 u.toNNReal
  set Is := ∫ u in (0 : ℝ)..s, Real.sin (u * ω) • hW.toL2 u.toNNReal
  set W_s := hW.toL2 s.toNNReal
  have h1 : (Real.cos (s * ω) • (Real.cos (s * ω) • W_s) + (-Real.sin (s * ω) * ω) • Ic) +
      (Real.sin (s * ω) • (Real.sin (s * ω) • W_s) + (Real.cos (s * ω) * ω) • Is) =
      W_s + (-ω) • (Real.sin (s * ω) • Ic - Real.cos (s * ω) • Is) := by
    rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
      show Real.cos (s * ω) * Real.cos (s * ω) = Real.cos (s * ω) ^ 2 by ring,
      show Real.sin (s * ω) * Real.sin (s * ω) = Real.sin (s * ω) ^ 2 by ring,
      show -ω * Real.sin (s * ω) = -Real.sin (s * ω) * ω by ring,
      show -ω * Real.cos (s * ω) = -(Real.cos (s * ω) * ω) by ring, neg_smul]
    conv_rhs => rw [← one_smul ℝ W_s, ← Real.cos_sq_add_sin_sq (s * ω), add_smul]
    abel
  rw [h1, smul_add, smul_smul, show ε * -ω = -(ε * ω) by ring]
  rfl

private lemma hasDerivAt_stochVelIntCont (hW : IsPreBrownianReal W P) (ω ε s : ℝ) :
    HasDerivAt (stochVelIntCont hW ω ε) ((-ω ^ 2) • stochPosCont hW ω ε s) s := by
  have hd_Ic := hasDerivAt_trigSmulIntegral hW (fun u ↦ Real.cos (u * ω)) (by fun_prop) s
  have hd_Is := hasDerivAt_trigSmulIntegral hW (fun u ↦ Real.sin (u * ω)) (by fun_prop) s
  have hd_lin : HasDerivAt (fun x : ℝ ↦ x * ω) ω s := by
    simpa only [one_mul] using (hasDerivAt_id' s).mul_const ω
  refine (((hd_lin.sin.smul hd_Ic).sub
    (hd_lin.cos.smul hd_Is)).const_smul (-(ε * ω))).congr_deriv ?_
  set Ic := ∫ u in (0 : ℝ)..s, Real.cos (u * ω) • hW.toL2 u.toNNReal
  set Is := ∫ u in (0 : ℝ)..s, Real.sin (u * ω) • hW.toL2 u.toNNReal
  have h1 : (Real.sin (s * ω) • (Real.cos (s * ω) • hW.toL2 s.toNNReal) +
      (Real.cos (s * ω) * ω) • Ic) -
      (Real.cos (s * ω) • (Real.sin (s * ω) • hW.toL2 s.toNNReal) +
      (-Real.sin (s * ω) * ω) • Is) =
      ω • (Real.cos (s * ω) • Ic + Real.sin (s * ω) • Is) := by
    rw [smul_smul, smul_smul, smul_add, smul_smul, smul_smul,
      show Real.sin (s * ω) * Real.cos (s * ω) = Real.cos (s * ω) * Real.sin (s * ω) by ring,
      show ω * Real.cos (s * ω) = Real.cos (s * ω) * ω by ring,
      show ω * Real.sin (s * ω) = -(-Real.sin (s * ω) * ω) by ring, neg_smul]
    abel
  rw [h1, smul_smul, show -(ε * ω) * ω = (-ω ^ 2) * ε by ring, ← smul_smul]
  rfl

private lemma continuous_stochPosCont (hW : IsPreBrownianReal W P) (ω ε : ℝ) :
    Continuous (stochPosCont hW ω ε) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_stochPosCont hW ω ε s).continuousAt

private lemma continuous_stochVelIntCont (hW : IsPreBrownianReal W P) (ω ε : ℝ) :
    Continuous (stochVelIntCont hW ω ε) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_stochVelIntCont hW ω ε s).continuousAt

private lemma stochPositionL2_eq_stochPosCont (hW : IsPreBrownianReal W P)
    {ω : ℝ} (hω : ω ≠ 0) (ε : ℝ) (t : ℝ≥0) :
    stochPositionL2 hW ω ε t = stochPosCont hW ω ε t := by
  rw [stochPositionL2_eq_integral_toL2 hW hω ε t, intervalIntegral.integral_congr
      (g := fun u : ℝ ↦ Real.cos ((t : ℝ) * ω) • (Real.cos (u * ω) • hW.toL2 u.toNNReal) +
        Real.sin ((t : ℝ) * ω) • (Real.sin (u * ω) • hW.toL2 u.toNNReal))
      fun u _ ↦ by dsimp only; rw [sub_mul, Real.cos_sub, add_smul, smul_smul, smul_smul],
    intervalIntegral.integral_add
      ((continuous_const_smul_lp _
        (continuous_trigSmul hW _ (by fun_prop))).intervalIntegrable 0 t)
      ((continuous_const_smul_lp _
        (continuous_trigSmul hW _ (by fun_prop))).intervalIntegrable 0 t),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  rfl

private lemma stochVelocityL2_eq_add_stochVelIntCont (hW : IsPreBrownianReal W P)
    (ω ε : ℝ) (t : ℝ≥0) :
    stochVelocityL2 hW ω ε t = ε • hW.toL2 t + stochVelIntCont hW ω ε t := by
  rw [stochVelocityL2_eq_sub_integral_toL2 hW ω ε t, intervalIntegral.integral_congr
      (g := fun u : ℝ ↦ Real.sin ((t : ℝ) * ω) • (Real.cos (u * ω) • hW.toL2 u.toNNReal) -
        Real.cos ((t : ℝ) * ω) • (Real.sin (u * ω) • hW.toL2 u.toNNReal))
      fun u _ ↦ by dsimp only; rw [sub_mul, Real.sin_sub, sub_smul, smul_smul, smul_smul],
    intervalIntegral.integral_sub
      ((continuous_const_smul_lp _
        (continuous_trigSmul hW _ (by fun_prop))).intervalIntegrable 0 t)
      ((continuous_const_smul_lp _
        (continuous_trigSmul hW _ (by fun_prop))).intervalIntegrable 0 t),
    intervalIntegral.integral_smul, intervalIntegral.integral_smul, sub_eq_add_neg, ← neg_smul]
  rfl

private lemma stochPositionL2_eq_intervalIntegral_stochVelocityL2 (hW : IsPreBrownianReal W P)
    {ω : ℝ} (hω : ω ≠ 0) (ε : ℝ) (t : ℝ≥0) :
    stochPositionL2 hW ω ε t =
      ∫ s in (0 : ℝ)..(t : ℝ), stochVelocityL2 hW ω ε s.toNNReal := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ ε • hW.toL2 s.toNNReal + stochVelIntCont hW ω ε s) volume 0 (t : ℝ) :=
    ((continuous_const_smul_lp ε hW.continuous_toL2_toNNReal).add
      (continuous_stochVelIntCont hW ω ε)).intervalIntegrable 0 (t : ℝ)
  have hint_deriv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_stochPosCont hW ω ε s) hint
  rw [show stochPosCont hW ω ε 0 = 0 by simp [stochPosCont], sub_zero,
    ← stochPositionL2_eq_stochPosCont hW hω ε t] at hint_deriv
  rw [← hint_deriv]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [stochVelocityL2_eq_add_stochVelIntCont,
      Real.coe_toNNReal s (Set.uIcc_of_le t.coe_nonneg ▸ hs).1]

private lemma stochVelocityL2_eq_add_intervalIntegral_stochPositionL2 (hW : IsPreBrownianReal W P)
    {ω : ℝ} (hω : ω ≠ 0) (ε : ℝ) (t : ℝ≥0) :
    stochVelocityL2 hW ω ε t =
      (-ω ^ 2) • (∫ s in (0 : ℝ)..(t : ℝ), stochPositionL2 hW ω ε s.toNNReal) +
        ε • hW.toL2 t := by
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ (-ω ^ 2) • stochPosCont hW ω ε s) volume 0 (t : ℝ) :=
    (continuous_const_smul_lp (-ω ^ 2)
      (continuous_stochPosCont hW ω ε)).intervalIntegrable 0 (t : ℝ)
  have hint_deriv := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_stochVelIntCont hW ω ε s) hint
  rw [show stochVelIntCont hW ω ε 0 = 0 by simp [stochVelIntCont], sub_zero,
    intervalIntegral.integral_smul] at hint_deriv
  rw [stochVelocityL2_eq_add_stochVelIntCont hW ω ε t, ← hint_deriv, add_comm,
    intervalIntegral.integral_congr (g := fun s ↦ stochPositionL2 hW ω ε s.toNNReal) fun s hs ↦ by
      dsimp only
      rw [stochPositionL2_eq_stochPosCont hW hω ε,
        Real.coe_toNNReal s (Set.uIcc_of_le t.coe_nonneg ▸ hs).1]]

private lemma continuous_lpConst_toNNReal (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun s : ℝ ↦ lpConstOfPreBrownian hW (f s.toNNReal) :=
  (lpConstCLM hW).continuous.comp (hf.comp continuous_toNNReal)

private lemma lpConst_intervalIntegral_toNNReal (hW : IsPreBrownianReal W P)
    {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    ∫ s in (0 : ℝ)..(t : ℝ), lpConstOfPreBrownian hW (f s.toNNReal) =
      lpConstOfPreBrownian hW (∫ s in (0 : ℝ)..(t : ℝ), f s) := by
  rw [intervalIntegral.integral_congr (g := fun s ↦ (lpConstCLM hW) (f s)) fun s hs ↦ by
      rw [Real.coe_toNNReal s (Set.uIcc_of_le t.coe_nonneg ▸ hs).1]; rfl,
    ContinuousLinearMap.intervalIntegral_comp_comm (lpConstCLM hW)
      (hf.intervalIntegrable 0 t), lpConstCLM_apply]

/-- Exact integrated $L^2(P)$ position equation from `\eqref{syst_XV}`:
$X_t - X_0 = \int_0^t V_s\,\mathrm{d}s$ in `Lp ℝ 2 P` for continuous forcing $g$ and
$\omega \ne 0$. -/
theorem exactPositionL2_eq_add_intervalIntegral_exactVelocityL2
    (hW : IsPreBrownianReal W P) {ω : ℝ} (hω : ω ≠ 0) (ε X₀ V₀ : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    exactPositionL2 hW ω ε X₀ V₀ g t - lpConstOfPreBrownian hW X₀ =
      ∫ s in (0 : ℝ)..(t : ℝ), exactVelocityL2 hW ω ε X₀ V₀ g s.toNNReal := by
  have hstoch_cont : Continuous fun s : ℝ ↦ stochVelocityL2 hW ω ε s.toNNReal := by
    simp_rw [stochVelocityL2_eq_add_stochVelIntCont hW ω ε]
    exact (continuous_const_smul_lp ε hW.continuous_toL2_toNNReal).add
      ((continuous_stochVelIntCont hW ω ε).comp continuous_toNNReal)
  simp_rw [exactVelocityL2_def]
  rw [intervalIntegral.integral_add
      ((continuous_lpConst_toNNReal hW (continuous_detVelocity ω X₀ V₀ hg)).intervalIntegrable 0 t)
      (hstoch_cont.intervalIntegrable 0 t),
    lpConst_intervalIntegral_toNNReal hW (continuous_detVelocity ω X₀ V₀ hg) t,
    ← detPosition_eq_add_intervalIntegral_detVelocity hω X₀ V₀ hg t,
    ← lpConstCLM_apply hW (detPosition ω X₀ V₀ g t - X₀), map_sub,
    lpConstCLM_apply, lpConstCLM_apply,
    ← stochPositionL2_eq_intervalIntegral_stochVelocityL2 hW hω ε t,
    exactPositionL2_def, add_sub_right_comm]

/-- Exact integrated $L^2(P)$ velocity equation from `\eqref{syst_XV}`:
$V_t - V_0 = -\omega^2 \int_0^t X_s\,\mathrm{d}s + \int_0^t g(s)\,\mathrm{d}s + \varepsilon W_t$
in `Lp ℝ 2 P` for continuous forcing $g$ and $\omega \ne 0$. -/
theorem exactVelocityL2_eq_add_intervalIntegral_exactPositionL2
    (hW : IsPreBrownianReal W P) {ω : ℝ} (hω : ω ≠ 0) (ε X₀ V₀ : ℝ)
    {g : ℝ → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    exactVelocityL2 hW ω ε X₀ V₀ g t - lpConstOfPreBrownian hW V₀ =
      (-ω ^ 2) • (∫ s in (0 : ℝ)..(t : ℝ), exactPositionL2 hW ω ε X₀ V₀ g s.toNNReal) +
        lpConstOfPreBrownian hW (∫ s in (0 : ℝ)..(t : ℝ), g s) + ε • hW.toL2 t := by
  have hstoch_cont : Continuous fun s : ℝ ↦ stochPositionL2 hW ω ε s.toNNReal := by
    simp_rw [stochPositionL2_eq_stochPosCont hW hω ε]
    exact (continuous_stochPosCont hW ω ε).comp continuous_toNNReal
  simp_rw [exactPositionL2_def]
  rw [intervalIntegral.integral_add
      ((continuous_lpConst_toNNReal hW (continuous_detPosition ω X₀ V₀ hg)).intervalIntegrable 0 t)
      (hstoch_cont.intervalIntegrable 0 t), smul_add,
    lpConst_intervalIntegral_toNNReal hW (continuous_detPosition ω X₀ V₀ hg) t,
    ← lpConstCLM_apply hW (∫ s in (0 : ℝ)..(t : ℝ), detPosition ω X₀ V₀ g s),
    ← lpConstCLM_apply hW (∫ s in (0 : ℝ)..(t : ℝ), g s),
    ← map_smul, smul_eq_mul,
    add_right_comm ((lpConstCLM hW) (-ω ^ 2 * ∫ s in (0 : ℝ)..(t : ℝ), detPosition ω X₀ V₀ g s)),
    ← map_add, ← detVelocity_eq_add_intervalIntegral_detPosition hω X₀ V₀ hg t,
    map_sub, lpConstCLM_apply, lpConstCLM_apply, add_assoc,
    ← stochVelocityL2_eq_add_intervalIntegral_stochPositionL2 hW hω ε t,
    exactVelocityL2_def, add_sub_right_comm]

/-- Step-wise piecewise-constant Wiener increment $\Delta W_m = W(t_{m+1}) - W(t_m)$ in `Lp ℝ 2 P`
on the uniform mesh $t_m = m h$ ($h \in \mathbb{R}_{\ge 0}$). -/
def wienerStepL2 (hW : IsPreBrownianReal W P) (h : ℝ≥0) (m : ℕ) : Lp ℝ 2 P :=
  hW.toL2 ((m + 1) * h) - hW.toL2 (m * h)

theorem wienerStepL2_def (hW : IsPreBrownianReal W P) (h : ℝ≥0) (m : ℕ) :
    wienerStepL2 hW h m = hW.toL2 ((m + 1) * h) - hW.toL2 (m * h) := by rfl

/-- General fully-discretized stochastic trigonometric scheme in `Lp ℝ 2 P × Lp ℝ 2 P` using
arbitrary subinterval sine and cosine quadrature operators $q^S, q^C : \mathbb{N} \to \mathbb{R}$
for step $m$ on $[m h, (m + 1) h]$. -/
def fullyDiscrStateL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (qS qC : ℕ → ℝ) : ℕ → Lp ℝ 2 P × Lp ℝ 2 P
  | 0 => (lpConstOfPreBrownian hW X₀, lpConstOfPreBrownian hW V₀)
  | m + 1 =>
    let z := fullyDiscrStateL2 hW ω ε X₀ V₀ h qS qC m
    let c := Real.cos ((h : ℝ) * ω)
    let s := Real.sin ((h : ℝ) * ω)
    let dW := wienerStepL2 hW h m
    (c • z.1 + (ω⁻¹ * s) • z.2 + lpConstOfPreBrownian hW (ω⁻¹ * qS m) + (ε * ω⁻¹ * s) • dW,
      (-ω * s) • z.1 + c • z.2 + lpConstOfPreBrownian hW (qC m) + (ε * c) • dW)

/-- Position component of `fullyDiscrStateL2`. -/
def fullyDiscrPosL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (qS qC : ℕ → ℝ) (n : ℕ) : Lp ℝ 2 P :=
  (fullyDiscrStateL2 hW ω ε X₀ V₀ h qS qC n).1

theorem fullyDiscrPosL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (qS qC : ℕ → ℝ) (n : ℕ) :
    fullyDiscrPosL2 hW ω ε X₀ V₀ h qS qC n = (fullyDiscrStateL2 hW ω ε X₀ V₀ h qS qC n).1 := by rfl

/-- Velocity component of `fullyDiscrStateL2`. -/
def fullyDiscrVelL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (qS qC : ℕ → ℝ) (n : ℕ) : Lp ℝ 2 P :=
  (fullyDiscrStateL2 hW ω ε X₀ V₀ h qS qC n).2

theorem fullyDiscrVelL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (qS qC : ℕ → ℝ) (n : ℕ) :
    fullyDiscrVelL2 hW ω ε X₀ V₀ h qS qC n = (fullyDiscrStateL2 hW ω ε X₀ V₀ h qS qC n).2 := by rfl

/-- Semi-discretized stochastic trigonometric scheme (Equation `\eqref{semidiscr}`), obtained from
`fullyDiscrStateL2` by using the exact subinterval deterministic forcing integrals on
$[m h, (m + 1) h]$. -/
def semiDiscrStateL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (h : ℝ≥0)
    (n : ℕ) : Lp ℝ 2 P × Lp ℝ 2 P :=
  fullyDiscrStateL2 hW ω ε X₀ V₀ h
    (fun m ↦ ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
      Real.sin ((((m + 1 : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s)
    (fun m ↦ ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
      Real.cos ((((m + 1 : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s) n

theorem semiDiscrStateL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (h : ℝ≥0)
    (n : ℕ) :
    semiDiscrStateL2 hW ω ε X₀ V₀ g h n =
      fullyDiscrStateL2 hW ω ε X₀ V₀ h
        (fun m ↦ ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
          Real.sin ((((m + 1 : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s)
        (fun m ↦ ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
          Real.cos ((((m + 1 : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s) n := by rfl

/-- Linear stochastic trigonometric scheme ($g \equiv 0$, Proposition 1 / Equation (4.1)). -/
def linearDiscrStateL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (n : ℕ) : Lp ℝ 2 P × Lp ℝ 2 P :=
  fullyDiscrStateL2 hW ω ε X₀ V₀ h (fun _ ↦ 0) (fun _ ↦ 0) n

/-- Position component of `linearDiscrStateL2`. -/
def linearDiscrPosL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (n : ℕ) : Lp ℝ 2 P :=
  (linearDiscrStateL2 hW ω ε X₀ V₀ h n).1

/-- Velocity component of `linearDiscrStateL2`. -/
def linearDiscrVelL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (n : ℕ) : Lp ℝ 2 P :=
  (linearDiscrStateL2 hW ω ε X₀ V₀ h n).2

theorem linearDiscrStateL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (n : ℕ) :
    linearDiscrStateL2 hW ω ε X₀ V₀ h n =
      fullyDiscrStateL2 hW ω ε X₀ V₀ h (fun _ ↦ 0) (fun _ ↦ 0) n := by rfl

theorem linearDiscrPosL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (n : ℕ) :
    linearDiscrPosL2 hW ω ε X₀ V₀ h n =
      fullyDiscrPosL2 hW ω ε X₀ V₀ h (fun _ ↦ 0) (fun _ ↦ 0) n := by rfl

theorem linearDiscrVelL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (h : ℝ≥0)
    (n : ℕ) :
    linearDiscrVelL2 hW ω ε X₀ V₀ h n =
      fullyDiscrVelL2 hW ω ε X₀ V₀ h (fun _ ↦ 0) (fun _ ↦ 0) n := by rfl

private lemma lpConst_add (hW : IsPreBrownianReal W P) (a b : ℝ) :
    lpConstOfPreBrownian hW (a + b) = lpConstOfPreBrownian hW a + lpConstOfPreBrownian hW b := by
  simp only [← lpConstCLM_apply hW, map_add]

private lemma lpConst_smul (hW : IsPreBrownianReal W P) (c a : ℝ) :
    c • lpConstOfPreBrownian hW a = lpConstOfPreBrownian hW (c * a) := by
  simp only [← lpConstCLM_apply hW, ← map_smul, smul_eq_mul]

/-- Closed-form unrolling of `fullyDiscrStateL2` (exact corrected version of the Section 4
decomposition of $(X_n, V_n)$): for $\omega \ne 0$,
$$
  X_n = \cos(nh\omega) X_0 + \omega^{-1}\sin(nh\omega) V_0 + d_1 + s_1, \quad
  V_n = -\omega\sin(nh\omega) X_0 + \cos(nh\omega) V_0 + d_2 + s_2,
$$
where
$d_1 = \omega^{-1}\sum_{j=0}^{n-1}(\cos(jh\omega) q^S_{n-j-1} + \sin(jh\omega) q^C_{n-j-1})$,
$s_1 = \varepsilon\omega^{-1}\sum_{j=0}^{n-1}\sin((j+1)h\omega)\,\Delta W_{n-j-1}$,
$d_2 = \sum_{j=0}^{n-1}(-\sin(jh\omega) q^S_{n-j-1} + \cos(jh\omega) q^C_{n-j-1})$, and
$s_2 = \varepsilon\sum_{j=0}^{n-1}\cos((j+1)h\omega)\,\Delta W_{n-j-1}$. -/
theorem fullyDiscrStateL2_eq_unrolled (hW : IsPreBrownianReal W P) {ω : ℝ} (hω : ω ≠ 0)
    (ε X₀ V₀ : ℝ) (h : ℝ≥0) (qS qC : ℕ → ℝ) (n : ℕ) :
    fullyDiscrStateL2 hW ω ε X₀ V₀ h qS qC n =
      (lpConstOfPreBrownian hW (Real.cos (n * (h : ℝ) * ω) * X₀ +
          ω⁻¹ * Real.sin (n * (h : ℝ) * ω) * V₀ +
          ω⁻¹ * ∑ m ∈ Finset.range n,
            (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
              Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m)) +
          (ε * ω⁻¹) • ∑ m ∈ Finset.range n,
            Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m,
        lpConstOfPreBrownian hW (-ω * Real.sin (n * (h : ℝ) * ω) * X₀ +
          Real.cos (n * (h : ℝ) * ω) * V₀ +
          ∑ m ∈ Finset.range n,
            (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
              Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m)) +
          ε • ∑ m ∈ Finset.range n,
            Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m) := by
  induction n with
  | zero =>
    simp [fullyDiscrStateL2]
  | succ n ih =>
    simp only [fullyDiscrStateL2, ih]
    set c := Real.cos ((h : ℝ) * ω)
    set s := Real.sin ((h : ℝ) * ω)
    set dW := wienerStepL2 hW h n
    have hcast_succ : ((n + 1 : ℕ) : ℝ) * (h : ℝ) * ω =
        (h : ℝ) * ω + (n : ℝ) * (h : ℝ) * ω := by push_cast; ring
    have hcos_succ : Real.cos (((n + 1 : ℕ) : ℝ) * (h : ℝ) * ω) =
        c * Real.cos (n * (h : ℝ) * ω) - s * Real.sin (n * (h : ℝ) * ω) := by
      rw [hcast_succ, Real.cos_add]
    have hsin_succ : Real.sin (((n + 1 : ℕ) : ℝ) * (h : ℝ) * ω) =
        s * Real.cos (n * (h : ℝ) * ω) + c * Real.sin (n * (h : ℝ) * ω) := by
      rw [hcast_succ, Real.sin_add]
    ext1
    · have hdet :
          c * (Real.cos (n * (h : ℝ) * ω) * X₀ + ω⁻¹ * Real.sin (n * (h : ℝ) * ω) * V₀ +
              ω⁻¹ * ∑ m ∈ Finset.range n,
                (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                  Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m)) +
            ω⁻¹ * s * (-ω * Real.sin (n * (h : ℝ) * ω) * X₀ + Real.cos (n * (h : ℝ) * ω) * V₀ +
              ∑ m ∈ Finset.range n,
                (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                  Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m)) +
            ω⁻¹ * qS n =
          Real.cos (((n + 1 : ℕ) : ℝ) * (h : ℝ) * ω) * X₀ +
            ω⁻¹ * Real.sin (((n + 1 : ℕ) : ℝ) * (h : ℝ) * ω) * V₀ +
            ω⁻¹ * ∑ m ∈ Finset.range (n + 1),
              (Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) := by
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul,
          Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, hcos_succ, hsin_succ]
        have hsum_eq :
            ∑ m ∈ Finset.range n,
              (Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) =
            c * ∑ m ∈ Finset.range n,
                (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                  Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) +
              s * ∑ m ∈ Finset.range n,
                (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                  Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmn : m < n := Finset.mem_range.mp hm
          have hstep : (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) =
              (h : ℝ) * ω + (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) := by
            have : n - m = (n - 1 - m) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hstep, Real.cos_add, Real.sin_add]; ring
        rw [hsum_eq]
        field_simp [hω]
        ring
      have hstoch :
          c • (ε * ω⁻¹) • ∑ m ∈ Finset.range n,
              Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m +
            (ω⁻¹ * s) • ε • ∑ m ∈ Finset.range n,
              Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m +
            (ε * ω⁻¹ * s) • dW =
          (ε * ω⁻¹) • ∑ m ∈ Finset.range (n + 1),
            Real.sin (((n + 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m := by
        rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, Nat.cast_one, one_mul,
          smul_add, smul_smul, smul_smul, smul_smul,
          show c * (ε * ω⁻¹) = (ε * ω⁻¹) * c by ring,
          show ω⁻¹ * s * ε = (ε * ω⁻¹) * s by ring,
          ← smul_smul (ε * ω⁻¹) c, ← smul_smul (ε * ω⁻¹) s, ← smul_add]
        congr 1
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m < n := Finset.mem_range.mp hm
        have hstep : (((n + 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) =
            (h : ℝ) * ω + (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) := by
          have : n + 1 - m = (n - m) + 1 := by omega
          rw [this]; push_cast; ring
        rw [smul_smul, smul_smul, ← add_smul, hstep, Real.sin_add]
        congr 1; ring
      simp only [smul_add, lpConst_smul, Nat.add_sub_cancel]
      set a1 := c * (Real.cos (n * (h : ℝ) * ω) * X₀ + ω⁻¹ * Real.sin (n * (h : ℝ) * ω) * V₀ +
          ω⁻¹ * ∑ m ∈ Finset.range n,
            (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
              Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m))
      set a2 := ω⁻¹ * s * (-ω * Real.sin (n * (h : ℝ) * ω) * X₀ +
          Real.cos (n * (h : ℝ) * ω) * V₀ +
          ∑ m ∈ Finset.range n,
            (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
              Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m))
      set a3 := ω⁻¹ * qS n
      set b1 := c • (ε * ω⁻¹) • ∑ m ∈ Finset.range n,
          Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m
      set b2 := (ω⁻¹ * s) • ε • ∑ m ∈ Finset.range n,
          Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m
      set b3 := (ε * ω⁻¹ * s) • dW
      calc (lpConstOfPreBrownian hW a1 + b1) + (lpConstOfPreBrownian hW a2 + b2) +
              lpConstOfPreBrownian hW a3 + b3
          = (lpConstOfPreBrownian hW a1 + lpConstOfPreBrownian hW a2 +
              lpConstOfPreBrownian hW a3) + (b1 + b2 + b3) := by abel
        _ = lpConstOfPreBrownian hW (a1 + a2 + a3) + (b1 + b2 + b3) := by
              rw [← lpConst_add, ← lpConst_add]
        _ = _ := by rw [hdet, hstoch]
    · have hdet :
          -ω * s * (Real.cos (n * (h : ℝ) * ω) * X₀ + ω⁻¹ * Real.sin (n * (h : ℝ) * ω) * V₀ +
              ω⁻¹ * ∑ m ∈ Finset.range n,
                (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                  Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m)) +
            c * (-ω * Real.sin (n * (h : ℝ) * ω) * X₀ + Real.cos (n * (h : ℝ) * ω) * V₀ +
              ∑ m ∈ Finset.range n,
                (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                  Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m)) +
            qC n =
          -ω * Real.sin (((n + 1 : ℕ) : ℝ) * (h : ℝ) * ω) * X₀ +
            Real.cos (((n + 1 : ℕ) : ℝ) * (h : ℝ) * ω) * V₀ +
            ∑ m ∈ Finset.range (n + 1),
              (-Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) := by
        rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul,
          Real.cos_zero, Real.sin_zero, neg_zero, zero_mul, one_mul, zero_add,
          hcos_succ, hsin_succ]
        have hsum_eq :
            ∑ m ∈ Finset.range n,
              (-Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) =
            (-s) * ∑ m ∈ Finset.range n,
                (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                  Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) +
              c * ∑ m ∈ Finset.range n,
                (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
                  Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmn : m < n := Finset.mem_range.mp hm
          have hstep : (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) =
              (h : ℝ) * ω + (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) := by
            have : n - m = (n - 1 - m) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hstep, Real.cos_add, Real.sin_add]; ring
        rw [hsum_eq]
        field_simp [hω]
        ring
      have hstoch :
          (-ω * s) • (ε * ω⁻¹) • ∑ m ∈ Finset.range n,
              Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m +
            c • ε • ∑ m ∈ Finset.range n,
              Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m +
            (ε * c) • dW =
          ε • ∑ m ∈ Finset.range (n + 1),
            Real.cos (((n + 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m := by
        rw [Finset.sum_range_succ, show n + 1 - n = 1 by omega, Nat.cast_one, one_mul,
          smul_add, smul_smul, smul_smul, smul_smul,
          show (-ω * s) * (ε * ω⁻¹) = ε * (-s) by field_simp [hω],
          show c * ε = ε * c by ring,
          ← smul_smul ε (-s), ← smul_smul ε c, ← smul_add]
        congr 1
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m < n := Finset.mem_range.mp hm
        have hstep : (((n + 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) =
            (h : ℝ) * ω + (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) := by
          have : n + 1 - m = (n - m) + 1 := by omega
          rw [this]; push_cast; ring
        rw [smul_smul, smul_smul, ← add_smul, hstep, Real.cos_add]
        congr 1; ring
      simp only [smul_add, lpConst_smul, Nat.add_sub_cancel]
      set a1 := -ω * s * (Real.cos (n * (h : ℝ) * ω) * X₀ + ω⁻¹ * Real.sin (n * (h : ℝ) * ω) * V₀ +
          ω⁻¹ * ∑ m ∈ Finset.range n,
            (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
              Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m))
      set a2 := c * (-ω * Real.sin (n * (h : ℝ) * ω) * X₀ +
          Real.cos (n * (h : ℝ) * ω) * V₀ +
          ∑ m ∈ Finset.range n,
            (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
              Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m))
      set a3 := qC n
      set b1 := (-ω * s) • (ε * ω⁻¹) • ∑ m ∈ Finset.range n,
          Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m
      set b2 := c • ε • ∑ m ∈ Finset.range n,
          Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m
      set b3 := (ε * c) • dW
      calc (lpConstOfPreBrownian hW a1 + b1) + (lpConstOfPreBrownian hW a2 + b2) +
              lpConstOfPreBrownian hW a3 + b3
          = (lpConstOfPreBrownian hW a1 + lpConstOfPreBrownian hW a2 +
              lpConstOfPreBrownian hW a3) + (b1 + b2 + b3) := by abel
        _ = lpConstOfPreBrownian hW (a1 + a2 + a3) + (b1 + b2 + b3) := by
              rw [← lpConst_add, ← lpConst_add]
        _ = _ := by rw [hdet, hstoch]

end StochasticOscillator

end Papers.arxiv_2101_03372
