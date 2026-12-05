module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Yafaev, "Semiclassical analysis in
   the limit circle case", arXiv:2106.04196, https://arxiv.org/abs/2106.04196. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04196.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semiclassical Analysis in the Limit Circle Case: Jost Solutions

Construction of the semiclassical Jost solutions $f_z(x)$ via the Liouville–Green Volterra
equation, phase divergence, and Weyl's limit-circle criterion at infinity for D. R. Yafaev,
*Semiclassical analysis in the limit circle case* (`arXiv:2106.04196`, Sections 2.1–2.2), under
standard Lean axioms.

## Main declarations

* `scAmp_pos`, `scFreq_pos`, `scAmp_mul_scFreq_sq`, `contDiffOn_scAmp`, `contDiffOn_scFreq`,
  `hasDerivWithinAt_scPhase`, `continuousOn_scPerturb`, `integrableOn_scPerturb`,
  `tendsto_scPhase_atTop`: coefficient and phase properties.
* `jost_ansatz_ode_equiv`: Lemma `JOST1` equivalence for $\psi = f / A$.
* `jostVolterraPsi`, `jostVolterraPsiDeriv`, `jost_volterra_unique_and_ode`,
  `differentiable_jostVolterraPsi`, `differentiable_jostVolterraPsiDeriv`: Lemma `JOST2`.
* `jostSol`, `jostSolDeriv`, `isSol_jostSol`, `jostSol_asymp`, `jostSolDeriv_asymp`,
  `isSol_jostSolConj`, `wronskian_jostSol_jostSolConj`, `jostSol_unique_of_asymp`,
  `differentiable_jostSol`, `differentiable_jostSolDeriv`: Theorem `JOST`.
* `isSemiclassicalTailCoeff_unitP_iff`, `hasVanishingAmpFlux_unitP_iff`,
  `hasVanishingAmpFlux_unitP_iff_of_tail`, `isLimitCircleAtInf_of_semiclassical`:
  Remark `JOSTr` and Proposition `JOLC`.

## Source correspondence

* `main.tex` (`\label{eq:Jo1}`–`\label{eq:Jo8}`, `JOST`, `JOSTr`,
  `JOLC`): Sections 2.1–2.2.
-/

public section
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace Papers.arxiv_2106_04196

/-! ### 1. Semiclassical Coefficients and Identities -/

private lemma pos_p_of_mem_Ici {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {x : ℝ} (hx : x ∈ Set.Ici x₀) : 0 < p x :=
  hcoeff.pos_p (htail.hx₀_pos.le.trans hx)

/-- Strict positivity of the semiclassical amplitude $a(x) = (p(x) q(x))^{-1/4}$ on
$[x_0, \infty)$. -/
theorem scAmp_pos {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    0 < scAmp p q x := by
  rw [scAmp_apply]
  exact Real.rpow_pos_of_pos (mul_pos (pos_p_of_mem_Ici hcoeff htail hx) (htail.hq_pos x hx)) _

/-- Nonvanishing of the semiclassical amplitude $a(x) \ne 0$ on $[x_0, \infty)$. -/
theorem scAmp_ne_zero {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) {x : ℝ} (hx : x ∈ Set.Ici x₀) : scAmp p q x ≠ 0 :=
  (scAmp_pos hcoeff htail hx).ne'

/-- Strict positivity of the semiclassical local frequency $\xi(x) = \sqrt{q(x) / p(x)}$ on
$[x_0, \infty)$. -/
theorem scFreq_pos {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    0 < scFreq p q x := by
  rw [scFreq_apply]
  exact Real.sqrt_pos.mpr (div_pos (htail.hq_pos x hx) (pos_p_of_mem_Ici hcoeff htail hx))

/-- Nonvanishing of the semiclassical local frequency $\xi(x) \ne 0$ on $[x_0, \infty)$. -/
theorem scFreq_ne_zero {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) {x : ℝ} (hx : x ∈ Set.Ici x₀) : scFreq p q x ≠ 0 :=
  (scFreq_pos hcoeff htail hx).ne'

/-- Nonvanishing of the Liouville–Green ansatz $A(x) = a(x) e^{i\Xi(x)}$ on $[x_0, \infty)$. -/
theorem scAnsatz_ne_zero {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    scAnsatz p q x₀ x ≠ 0 := by
  rw [scAnsatz_apply]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail hx))
    (Complex.exp_ne_zero _)

/-- Algebraic identity $p(x)\,\xi(x)\,a(x)^2 = 1$ on $[x_0, \infty)$. -/
theorem scAmp_mul_scFreq_sq {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    p x * scFreq p q x * scAmp p q x ^ 2 = 1 := by
  have hp := pos_p_of_mem_Ici hcoeff htail hx; have hq := htail.hq_pos x hx
  have ha := scAmp_pos hcoeff htail hx; have hξ := scFreq_pos hcoeff htail hx
  refine (sq_eq_sq₀ (by positivity) zero_le_one).mp ?_
  have ha4 : scAmp p q x ^ 4 = (p x * q x)⁻¹ := by
    rw [scAmp_apply, ← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hp hq).le]
    norm_num; rw [Real.rpow_neg_one, mul_inv_rev]
  have hξ2 : scFreq p q x ^ 2 = q x / p x := by
    rw [scFreq_apply, Real.sq_sqrt (div_nonneg hq.le hp.le)]
  calc (p x * scFreq p q x * scAmp p q x ^ 2) ^ 2
      = p x ^ 2 * scFreq p q x ^ 2 * scAmp p q x ^ 4 := by ring
    _ = p x ^ 2 * (q x / p x) * (p x * q x)⁻¹ := by rw [hξ2, ha4]
    _ = 1 ^ 2 := by rw [mul_inv_rev]; field_simp [hp.ne', hq.ne']

/-- Twice continuous differentiability $a \in C^2([x_0, \infty))$. -/
theorem contDiffOn_scAmp {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) : ContDiffOn ℝ 2 (scAmp p q) (Set.Ici x₀) :=
  (htail.hp_contDiff.mul htail.hq_contDiff).rpow_const_of_ne fun x hx ↦
    mul_ne_zero (pos_p_of_mem_Ici hcoeff htail hx).ne' (htail.hq_pos x hx).ne'

/-- Twice continuous differentiability $\xi \in C^2([x_0, \infty))$. -/
theorem contDiffOn_scFreq {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) : ContDiffOn ℝ 2 (scFreq p q) (Set.Ici x₀) :=
  (htail.hq_contDiff.div htail.hp_contDiff fun _ hx ↦
    (pos_p_of_mem_Ici hcoeff htail hx).ne').sqrt fun x hx ↦
      div_ne_zero (htail.hq_pos x hx).ne' (pos_p_of_mem_Ici hcoeff htail hx).ne'

/-- Derivative $\Xi'(x) = \xi(x)$ within $[x_0, \infty)$. -/
theorem hasDerivWithinAt_scPhase {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    HasDerivWithinAt (scPhase p q x₀) (scFreq p q x) (Set.Ici x₀) x := by
  have hξ_cont := (contDiffOn_scFreq hcoeff htail).continuousOn
  have hint : IntervalIntegrable (scFreq p q) volume x₀ x :=
    (hξ_cont.mono (Icc_subset_Ici_self (a := x) (b := x₀))).intervalIntegrable_of_Icc hx
  rcases hx.out.eq_or_lt with rfl | hlt
  · exact intervalIntegral.integral_hasDerivWithinAt_right hint
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hξ_cont.aestronglyMeasurable measurableSet_Ici)
        (Filter.mem_of_superset self_mem_nhdsWithin (Ioi_subset_Ici le_rfl)))
      ((hξ_cont x₀ self_mem_Ici).mono (Ioi_subset_Ici le_rfl))
  · exact (intervalIntegral.integral_hasDerivAt_right hint
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hξ_cont.aestronglyMeasurable measurableSet_Ici) (Ici_mem_nhds hlt))
      ((hξ_cont x hx).continuousAt (Ici_mem_nhds hlt))).hasDerivWithinAt

/-- Continuity of the perturbation $\rho_z(x) = a(x)(p(x) a'(x))' + z a(x)^2$ on $[x_0, \infty)$. -/
theorem continuousOn_scPerturb {p q : ℝ → ℝ} {x₀ : ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀) (z : ℂ) :
    ContinuousOn (scPerturb p q x₀ z) (Set.Ici x₀) := by
  have ha_c2 : ContDiffOn ℝ ((1 : ℕ) + 1) (scAmp p q) (Set.Ici x₀) := contDiffOn_scAmp hcoeff htail
  have ha_c1 := ha_c2.of_le one_le_two
  have ha'_c1 := ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici x₀)).mp ha_c2).2.2
  have hpa''_cont := ((htail.hp_contDiff.of_le one_le_two).mul ha'_c1).continuousOn_derivWithin
    (uniqueDiffOn_Ici x₀) le_rfl
  exact (Complex.continuous_ofReal.comp_continuousOn (ha_c1.continuousOn.mul hpa''_cont)).add
    (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn (ha_c1.continuousOn.pow 2)))

/-- Integrability $\rho_z \in L^1(x_0, \infty)$ of the semiclassical perturbation. -/
theorem integrableOn_scPerturb {p q : ℝ → ℝ} {x₀ : ℝ} (htail : IsSemiclassicalTailCoeff p q x₀)
    (z : ℂ) : IntegrableOn (scPerturb p q x₀ z) (Set.Ici x₀) :=
  (Complex.ofRealCLM.integrable_comp htail.hapa_int).add
    ((Complex.ofRealCLM.integrable_comp htail.ha_sq_int).const_mul z)

/-! ### 2. Lemma `JOST1`: Liouville–Green Ansatz Transformation -/

private lemma hasDerivWithinAt_of_c2 {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffOn ℝ 2 f (Set.Ici x₀))
    {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    HasDerivWithinAt f (derivWithin f (Set.Ici x₀) x) (Set.Ici x₀) x :=
  (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici x₀)).mp
    (hf.of_le one_le_two)).1 x hx).hasDerivWithinAt

private lemma hasDerivWithinAt_p_mul_deriv_scAmp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    HasDerivWithinAt (fun t ↦ p t * derivWithin (scAmp p q) (Set.Ici x₀) t)
      (derivWithin (fun t ↦ p t * derivWithin (scAmp p q) (Set.Ici x₀) t) (Set.Ici x₀) x)
      (Set.Ici x₀) x := by
  have ha_c2 : ContDiffOn ℝ ((1 : ℕ) + 1) (scAmp p q) (Set.Ici x₀) := contDiffOn_scAmp hcoeff htail
  have ha'_c1 := ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici x₀)).mp ha_c2).2.2
  exact (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici x₀)).mp
    ((htail.hp_contDiff.of_le one_le_two).mul ha'_c1)).1 x hx).hasDerivWithinAt

private lemma logDeriv_scAmp_freq_id {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    2 * (derivWithin (scAmp p q) (Set.Ici x₀) x / scAmp p q x) +
      derivWithin p (Set.Ici x₀) x / p x =
      -(derivWithin (scFreq p q) (Set.Ici x₀) x / scFreq p q x) := by
  have hp := (pos_p_of_mem_Ici hcoeff htail hx).ne'; have hq := (htail.hq_pos x hx).ne'
  have ha := scAmp_ne_zero hcoeff htail hx; have hξ := scFreq_ne_zero hcoeff htail hx
  have hid1 : 4 * scAmp p q x ^ 3 * derivWithin (scAmp p q) (Set.Ici x₀) x * (p x * q x) +
      scAmp p q x ^ 4 * (derivWithin p (Set.Ici x₀) x * q x + p x * derivWithin q (Set.Ici x₀) x) =
      0 := by
    have hcongr : (fun _ ↦ (1 : ℝ)) =ᶠ[𝓝[Set.Ici x₀] x] (scAmp p q ^ 4 * (p * q)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hpt := pos_p_of_mem_Ici hcoeff htail ht; have hqt := htail.hq_pos t ht
      change 1 = scAmp p q t ^ 4 * (p t * q t)
      rw [scAmp_apply, ← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hpt hqt).le]
      norm_num; rw [Real.rpow_neg_one]; exact (inv_mul_cancel₀ (mul_ne_zero hpt.ne' hqt.ne')).symm
    have h0 := ((((hasDerivWithinAt_of_c2 (contDiffOn_scAmp hcoeff htail) hx).pow 4).mul
      ((hasDerivWithinAt_of_c2 htail.hp_contDiff hx).mul
        (hasDerivWithinAt_of_c2 htail.hq_contDiff hx))).congr_of_eventuallyEq hcongr
      (hcongr.self_of_nhdsWithin hx)).derivWithin (uniqueDiffOn_Ici x₀ x hx)
    norm_num [Pi.mul_apply, Pi.pow_apply] at h0; exact h0.symm
  have hid2 : 2 * scFreq p q x * derivWithin (scFreq p q) (Set.Ici x₀) x * p x +
      scFreq p q x ^ 2 * derivWithin p (Set.Ici x₀) x = derivWithin q (Set.Ici x₀) x := by
    have hcongr : q =ᶠ[𝓝[Set.Ici x₀] x] (scFreq p q ^ 2 * p) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hpt := pos_p_of_mem_Ici hcoeff htail ht; change q t = scFreq p q t ^ 2 * p t
      rw [scFreq_apply, Real.sq_sqrt (div_nonneg (htail.hq_pos t ht).le hpt.le),
        div_mul_cancel₀ _ hpt.ne']
    have h0 := ((((hasDerivWithinAt_of_c2 (contDiffOn_scFreq hcoeff htail) hx).pow 2).mul
      (hasDerivWithinAt_of_c2 htail.hp_contDiff hx)).congr_of_eventuallyEq hcongr
      (hcongr.self_of_nhdsWithin hx)).derivWithin (uniqueDiffOn_Ici x₀ x hx)
    norm_num [Pi.pow_apply] at h0; exact h0.symm
  have h1' : 4 * (derivWithin (scAmp p q) (Set.Ici x₀) x / scAmp p q x) +
      derivWithin p (Set.Ici x₀) x / p x + derivWithin q (Set.Ici x₀) x / q x = 0 := by
    have hdiv := congrArg (fun u ↦ u / (scAmp p q x ^ 4 * (p x * q x))) hid1
    rw [zero_div] at hdiv; convert hdiv using 1; field_simp [ha, hp, hq]; ring
  have h2' : 2 * (derivWithin (scFreq p q) (Set.Ici x₀) x / scFreq p q x) +
      derivWithin p (Set.Ici x₀) x / p x = derivWithin q (Set.Ici x₀) x / q x := by
    have hξ2 : scFreq p q x ^ 2 * p x = q x := by
      rw [scFreq_apply, Real.sq_sqrt (div_nonneg (htail.hq_pos x hx).le
        (pos_p_of_mem_Ici hcoeff htail hx).le), div_mul_cancel₀ _ hp]
    have hdiv := congrArg (fun u ↦ u / q x) hid2
    conv_lhs at hdiv => rw [← hξ2]
    convert hdiv using 1; field_simp [hξ, hp, hq]
  linarith

private lemma hasDerivWithinAt_scAnsatz {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    HasDerivWithinAt (scAnsatz p q x₀)
      (scAnsatz p q x₀ x * (Complex.I * (scFreq p q x : ℂ) +
        ((derivWithin (scAmp p q) (Set.Ici x₀) x : ℝ) : ℂ) / (scAmp p q x : ℂ)))
      (Set.Ici x₀) x := by
  have ha_ne : (scAmp p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail hx)
  refine (((hasDerivWithinAt_of_c2 (contDiffOn_scAmp hcoeff htail) hx).ofReal_comp).mul
    (((hasDerivWithinAt_scPhase hcoeff htail hx).ofReal_comp.const_mul
      Complex.I).cexp)).congr_deriv ?_
  rw [scAnsatz_apply]; field_simp [ha_ne]; ring

/-- **Lemma `JOST1`**: For $f(x) = A(x)\psi(x)$ with $A = \mathrm{scAnsatz}\;p\;q\;x_0$, $f$
solves $-(p f')' - q f = z f$ on $[x_0, \infty)$ if and only if $\psi$ solves
$\psi'' + (2i\xi - \xi'/\xi)\psi' + \rho_z \xi \psi = 0$ on $[x_0, \infty)$. -/
theorem jost_ansatz_ode_equiv {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (z : ℂ) {ψ ψ' ψ'' : ℝ → ℂ}
    (hψ₁ : ∀ x ∈ Set.Ici x₀, HasDerivWithinAt ψ (ψ' x) (Set.Ici x₀) x)
    (hψ₂ : ∀ x ∈ Set.Ici x₀, HasDerivWithinAt ψ' (ψ'' x) (Set.Ici x₀) x) :
    SturmLiouville.IsSolOn p q z (Set.Ici x₀)
        (fun x ↦ scAnsatz p q x₀ x * ψ x)
        (fun x ↦ scAnsatz p q x₀ x *
          (ψ' x + (Complex.I * (scFreq p q x : ℂ) +
            ((derivWithin (scAmp p q) (Set.Ici x₀) x : ℝ) : ℂ) / (scAmp p q x : ℂ)) * ψ x)) ↔
      ∀ x ∈ Set.Ici x₀,
        ψ'' x +
          (2 * Complex.I * (scFreq p q x : ℂ) -
            ((derivWithin (scFreq p q) (Set.Ici x₀) x : ℝ) : ℂ) / (scFreq p q x : ℂ)) * ψ' x +
          scPerturb p q x₀ z x * (scFreq p q x : ℂ) * ψ x = 0 := by
  let a := scAmp p q; let a' := derivWithin a (Set.Ici x₀)
  let ξ := scFreq p q; let ξ' := derivWithin ξ (Set.Ici x₀); let A := scAnsatz p q x₀
  let f := fun x ↦ A x * ψ x
  let f' := fun x ↦ A x * (ψ' x + (Complex.I * (ξ x : ℂ) + ((a' x : ℝ) : ℂ) / (a x : ℂ)) * ψ x)
  have hf_deriv : ∀ x ∈ Set.Ici x₀, HasDerivWithinAt f (f' x) (Set.Ici x₀) x := fun x hx ↦ by
    refine ((hasDerivWithinAt_scAnsatz hcoeff htail hx).mul (hψ₁ x hx)).congr_deriv ?_
    dsimp [f', A, a, a', ξ]; ring
  have hpf'_eq : ∀ t ∈ Set.Ici x₀, (p t : ℂ) * f' t =
      (p t : ℂ) * A t * ψ' t + (((p t * a' t : ℝ) : ℂ) + Complex.I * ((a t : ℂ))⁻¹) *
        Complex.exp (Complex.I * (scPhase p q x₀ t : ℂ)) * ψ t := fun t ht ↦ by
    have ha_ne : (a t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail ht)
    have hrel : (p t : ℂ) * (ξ t : ℂ) * (a t : ℂ) ^ 2 = 1 := by
      exact_mod_cast scAmp_mul_scFreq_sq hcoeff htail ht
    simp only [f', A, scAnsatz_apply]; push_cast
    calc (p t : ℂ) * ((a t : ℂ) * Complex.exp (Complex.I * (scPhase p q x₀ t : ℂ)) *
          (ψ' t + (Complex.I * (ξ t : ℂ) + (a' t : ℂ) / (a t : ℂ)) * ψ t))
        = (p t : ℂ) * ((a t : ℂ) * Complex.exp (Complex.I * (scPhase p q x₀ t : ℂ))) * ψ' t +
            ((p t : ℂ) * (a' t : ℂ) + Complex.I * ((p t : ℂ) * (ξ t : ℂ) * (a t : ℂ) ^ 2) *
              ((a t : ℂ))⁻¹) * Complex.exp (Complex.I * (scPhase p q x₀ t : ℂ)) * ψ t := by
          field_simp [ha_ne]; ring
      _ = _ := by rw [hrel]; ring
  have hpf'_deriv : ∀ x ∈ Set.Ici x₀, HasDerivWithinAt (fun t ↦ (p t : ℂ) * f' t)
      ((p x : ℂ) * A x *
          (ψ'' x + (2 * Complex.I * (ξ x : ℂ) - ((ξ' x : ℝ) : ℂ) / (ξ x : ℂ)) * ψ' x +
            scPerturb p q x₀ z x * (ξ x : ℂ) * ψ x) -
        ((q x : ℂ) + z) * f x) (Set.Ici x₀) x := fun x hx ↦ by
    have hp_ne : (p x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pos_p_of_mem_Ici hcoeff htail hx).ne'
    have ha_ne : (a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail hx)
    have hrel : (p x : ℂ) * (ξ x : ℂ) * (a x : ℂ) ^ 2 = 1 := by
      exact_mod_cast scAmp_mul_scFreq_sq hcoeff htail hx
    have hξ2 : (ξ x : ℂ) ^ 2 = (q x : ℂ) / (p x : ℂ) := by
      have h0 : ξ x ^ 2 = q x / p x :=
        Real.sq_sqrt (div_nonneg (htail.hq_pos x hx).le (pos_p_of_mem_Ici hcoeff htail hx).le)
      exact_mod_cast h0
    have hlog : 2 * (((a' x : ℝ) : ℂ) / (a x : ℂ)) +
        ((derivWithin p (Set.Ici x₀) x : ℝ) : ℂ) / (p x : ℂ) =
        -(((ξ' x : ℝ) : ℂ) / (ξ x : ℂ)) := by exact_mod_cast logDeriv_scAmp_freq_id hcoeff htail hx
    have hd_a := (hasDerivWithinAt_of_c2 (contDiffOn_scAmp hcoeff htail) hx).ofReal_comp
    have hd_A : HasDerivWithinAt A ((a x : ℂ) * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) *
        (Complex.I * (ξ x : ℂ) + ((a' x : ℝ) : ℂ) / (a x : ℂ))) (Set.Ici x₀) x := by
      simpa only [A, scAnsatz_apply] using hasDerivWithinAt_scAnsatz hcoeff htail hx
    have hd_e := ((hasDerivWithinAt_scPhase hcoeff htail hx).ofReal_comp.const_mul Complex.I).cexp
    refine (((((hasDerivWithinAt_of_c2 htail.hp_contDiff hx).ofReal_comp.mul hd_A).mul
        (hψ₂ x hx)).add
      ((((hasDerivWithinAt_p_mul_deriv_scAmp hcoeff htail hx).ofReal_comp.add
        ((hd_a.inv ha_ne).const_mul Complex.I)).mul hd_e).mul (hψ₁ x hx))).congr
      hpf'_eq (hpf'_eq x hx)).congr_deriv ?_
    simp only [f, A, a', ξ', scAnsatz_apply, scPerturb_apply]; push_cast
    let e := Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))
    let dpa := ((derivWithin (fun t ↦ p t * derivWithin a (Set.Ici x₀) t) (Set.Ici x₀) x : ℝ) : ℂ)
    let da := ((derivWithin a (Set.Ici x₀) x : ℝ) : ℂ)
    let dp := ((derivWithin p (Set.Ici x₀) x : ℝ) : ℂ)
    have hcoeff1 : (p x : ℂ) * (a x : ℂ) *
        (2 * Complex.I * (ξ x : ℂ) - ((derivWithin ξ (Set.Ici x₀) x : ℝ) : ℂ) / (ξ x : ℂ)) =
        dp * (a x : ℂ) + (p x : ℂ) * ((a x : ℂ) * (Complex.I * (ξ x : ℂ) + da / (a x : ℂ))) +
        ((p x : ℂ) * da + Complex.I * ((a x : ℂ))⁻¹) := by
      have hsub : 2 * Complex.I * (ξ x : ℂ) -
          ((derivWithin ξ (Set.Ici x₀) x : ℝ) : ℂ) / (ξ x : ℂ) =
          2 * (da / (a x : ℂ)) + dp / (p x : ℂ) +
            Complex.I * (ξ x : ℂ) + Complex.I * (ξ x : ℂ) := by
        linear_combination -hlog
      have hxi_inv : Complex.I * (ξ x : ℂ) * ((p x : ℂ) * (a x : ℂ)) =
          Complex.I * ((a x : ℂ))⁻¹ := by
        calc Complex.I * (ξ x : ℂ) * ((p x : ℂ) * (a x : ℂ))
            = Complex.I * ((p x : ℂ) * (ξ x : ℂ) * (a x : ℂ) ^ 2) * ((a x : ℂ))⁻¹ := by
                field_simp [ha_ne]
          _ = _ := by rw [hrel]; ring
      rw [hsub]
      calc (p x : ℂ) * (a x : ℂ) *
            (2 * (da / (a x : ℂ)) + dp / (p x : ℂ) + Complex.I * (ξ x : ℂ) + Complex.I * (ξ x : ℂ))
          = dp * (a x : ℂ) + (p x : ℂ) * ((a x : ℂ) * (Complex.I * (ξ x : ℂ) + da / (a x : ℂ))) +
              (p x : ℂ) * da + Complex.I * (ξ x : ℂ) * ((p x : ℂ) * (a x : ℂ)) := by
              field_simp [hp_ne, ha_ne]; ring
        _ = _ := by rw [hxi_inv]; ring
    have hcoeff0 : (p x : ℂ) * (a x : ℂ) * (((a x : ℂ) * dpa + z * (a x : ℂ) ^ 2) * (ξ x : ℂ)) -
        ((q x : ℂ) + z) * (a x : ℂ) =
        dpa + Complex.I * (-da / (a x : ℂ) ^ 2) +
          ((p x : ℂ) * da + Complex.I * ((a x : ℂ))⁻¹) * (Complex.I * (ξ x : ℂ)) := by
      have hq_eq : (q x : ℂ) = (p x : ℂ) * (ξ x : ℂ) ^ 2 := by rw [hξ2, mul_div_cancel₀ _ hp_ne]
      have hq_term : -((q x : ℂ) * (a x : ℂ)) =
          (Complex.I * ((a x : ℂ))⁻¹) * (Complex.I * (ξ x : ℂ)) := by
        calc -((q x : ℂ) * (a x : ℂ))
            = -((ξ x : ℂ) * ((p x : ℂ) * (ξ x : ℂ) * (a x : ℂ) ^ 2) * ((a x : ℂ))⁻¹) := by
                rw [hq_eq]; field_simp [ha_ne]
          _ = _ := by rw [hrel]; linear_combination -((ξ x : ℂ) * ((a x : ℂ))⁻¹) * Complex.I_mul_I
      have hicanc : Complex.I * (-da / (a x : ℂ) ^ 2) +
          ((p x : ℂ) * da) * (Complex.I * (ξ x : ℂ)) = 0 := by
        calc Complex.I * (-da / (a x : ℂ) ^ 2) + ((p x : ℂ) * da) * (Complex.I * (ξ x : ℂ))
            = Complex.I * (da / (a x : ℂ) ^ 2) * ((p x : ℂ) * (ξ x : ℂ) * (a x : ℂ) ^ 2 - 1) := by
                field_simp [ha_ne]; ring
          _ = 0 := by rw [hrel]; ring
      calc (p x : ℂ) * (a x : ℂ) * (((a x : ℂ) * dpa + z * (a x : ℂ) ^ 2) * (ξ x : ℂ)) -
            ((q x : ℂ) + z) * (a x : ℂ)
          = ((p x : ℂ) * (ξ x : ℂ) * (a x : ℂ) ^ 2) * (dpa + z * (a x : ℂ)) -
              (q x : ℂ) * (a x : ℂ) - z * (a x : ℂ) := by ring
        _ = dpa + (-((q x : ℂ) * (a x : ℂ))) + 0 := by rw [hrel, one_mul]; ring
        _ = _ := by rw [hq_term, ← hicanc]; ring
    have hsplit : (dp * ((a x : ℂ) * e) +
          (p x : ℂ) * ((a x : ℂ) * e * (Complex.I * (ξ x : ℂ) + da / (a x : ℂ)))) * ψ' x +
        (p x : ℂ) * ((a x : ℂ) * e) * ψ'' x +
        ((dpa + Complex.I * (-da / (a x : ℂ) ^ 2)) * e +
          ((p x : ℂ) * da + Complex.I * ((a x : ℂ))⁻¹) * (e * (Complex.I * (ξ x : ℂ)))) * ψ x +
        ((p x : ℂ) * da + Complex.I * ((a x : ℂ))⁻¹) * e * ψ' x =
        e * (((p x : ℂ) * (a x : ℂ)) * ψ'' x +
          (dp * (a x : ℂ) + (p x : ℂ) * ((a x : ℂ) * (Complex.I * (ξ x : ℂ) + da / (a x : ℂ))) +
            ((p x : ℂ) * da + Complex.I * ((a x : ℂ))⁻¹)) * ψ' x +
          (dpa + Complex.I * (-da / (a x : ℂ) ^ 2) +
            ((p x : ℂ) * da + Complex.I * ((a x : ℂ))⁻¹) * (Complex.I * (ξ x : ℂ))) * ψ x) := by
      ring
    simp only [Pi.mul_apply, Pi.add_apply, Pi.inv_apply, scAnsatz_apply]
    dsimp only [a, ξ, e, dpa, da, dp] at hsplit hcoeff1 hcoeff0 ⊢
    linear_combination hsplit -
      (Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) * ψ' x) * hcoeff1 -
      (Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) * ψ x) * hcoeff0
  refine ⟨fun hsol x hx ↦ ?_, fun hode x hx ↦ ⟨hf_deriv x hx, ?_⟩⟩
  · have heq := ((hsol x hx).2.derivWithin (uniqueDiffOn_Ici x₀ x hx)).symm.trans
      ((hpf'_deriv x hx).derivWithin (uniqueDiffOn_Ici x₀ x hx))
    have hpA : (p x : ℂ) * A x ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (pos_p_of_mem_Ici hcoeff htail hx).ne')
      (scAnsatz_ne_zero hcoeff htail hx)
    have hmul : (p x : ℂ) * A x *
        (ψ'' x + (2 * Complex.I * (ξ x : ℂ) - ((ξ' x : ℝ) : ℂ) / (ξ x : ℂ)) * ψ' x +
          scPerturb p q x₀ z x * (ξ x : ℂ) * ψ x) = 0 := by linear_combination -heq
    exact (mul_eq_zero.mp hmul).resolve_left hpA
  · change HasDerivWithinAt (fun t ↦ (p t : ℂ) * f' t) (-((q x : ℂ) + z) * f x) (Set.Ici x₀) x
    exact (hpf'_deriv x hx).congr_deriv (by rw [hode x hx]; ring)

/-! ### 3. Lemma `JOST2`: Oscillatory Tail Volterra Solution $\psi_z$ -/

/-- The Liouville–Green Volterra amplitude factor $\psi_z(x)$ solving
$\psi_z(x) = 1 + (2i)^{-1}\int_x^\infty (1 - e^{-2i\Xi(x)}e^{2i\Xi(y)})\rho_z(y)\psi_z(y)\,dy$ on
$[x_0, \infty)$. -/
@[expose] def jostVolterraPsi (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : ℝ → ℂ :=
  SturmLiouville.lgVolterraSol (scPhase p q x₀) (scPerturb p q x₀ z)

theorem jostVolterraPsi_def (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : jostVolterraPsi p q x₀ z =
    SturmLiouville.lgVolterraSol (scPhase p q x₀) (scPerturb p q x₀ z) := rfl

@[simp, grind =]
theorem jostVolterraPsi_apply (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) (x : ℝ) : jostVolterraPsi p q x₀ z x =
    SturmLiouville.lgVolterraSol (scPhase p q x₀) (scPerturb p q x₀ z) x := rfl

/-- Explicit derivative $\psi_z'(x)$ of `jostVolterraPsi p q x₀ z` on $[x_0, \infty)$. -/
@[expose] def jostVolterraPsiDeriv (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : ℝ → ℂ :=
  SturmLiouville.lgVolterraSolDeriv (scPhase p q x₀) (scFreq p q) (scPerturb p q x₀ z)

theorem jostVolterraPsiDeriv_def (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : jostVolterraPsiDeriv p q x₀ z =
    SturmLiouville.lgVolterraSolDeriv (scPhase p q x₀) (scFreq p q) (scPerturb p q x₀ z) := rfl

@[simp, grind =]
theorem jostVolterraPsiDeriv_apply (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) (x : ℝ) :
    jostVolterraPsiDeriv p q x₀ z x =
      SturmLiouville.lgVolterraSolDeriv (scPhase p q x₀) (scFreq p q) (scPerturb p q x₀ z) x := rfl

/-- **Lemma `JOST2`**: Under the semiclassical tail hypotheses, `jostVolterraPsi` is the unique
bounded continuous solution of the Liouville–Green Volterra equation on $[x_0, \infty)$, solves
$\psi_z'' + (2i\xi - \xi'/\xi)\psi_z' + \rho_z \xi \psi_z = 0$, and satisfies $\psi_z(x) \to 1$ and
$\psi_z'(x) = o(\xi(x))$ as $x \to \infty$. -/
theorem jost_volterra_unique_and_ode {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (z : ℂ) :
    SturmLiouville.IsTailVolterraSolOn (SturmLiouville.lgKernel (scPhase p q x₀))
        (scPerturb p q x₀ z) (fun _ ↦ 1) (jostVolterraPsi p q x₀ z) x₀ ∧
      (∀ u, SturmLiouville.IsTailVolterraSolOn (SturmLiouville.lgKernel (scPhase p q x₀))
          (scPerturb p q x₀ z) (fun _ ↦ 1) u x₀ →
        Set.EqOn u (jostVolterraPsi p q x₀ z) (Set.Ici x₀)) ∧
      (∀ x ∈ Set.Ici x₀,
        HasDerivWithinAt (jostVolterraPsi p q x₀ z) (jostVolterraPsiDeriv p q x₀ z x)
          (Set.Ici x₀) x) ∧
      (∃ ψ'' : ℝ → ℂ,
        (∀ x ∈ Set.Ici x₀,
          HasDerivWithinAt (jostVolterraPsiDeriv p q x₀ z) (ψ'' x) (Set.Ici x₀) x) ∧
        ∀ x ∈ Set.Ici x₀,
          ψ'' x +
            (2 * Complex.I * (scFreq p q x : ℂ) -
              ((derivWithin (scFreq p q) (Set.Ici x₀) x : ℝ) : ℂ) / (scFreq p q x : ℂ)) *
              jostVolterraPsiDeriv p q x₀ z x +
            scPerturb p q x₀ z x * (scFreq p q x : ℂ) * jostVolterraPsi p q x₀ z x = 0) ∧
      Tendsto (jostVolterraPsi p q x₀ z) atTop (𝓝 1) ∧
      jostVolterraPsiDeriv p q x₀ z =o[atTop] fun x ↦ (scFreq p q x : ℂ) := by
  have hΞ_deriv : ∀ t ∈ Set.Ici x₀,
      HasDerivWithinAt (scPhase p q x₀) (scFreq p q t) (Set.Ici x₀) t :=
    fun _ ht ↦ hasDerivWithinAt_scPhase hcoeff htail ht
  have hΞ_cont : ContinuousOn (scPhase p q x₀) (Set.Ici x₀) :=
    fun t ht ↦ (hΞ_deriv t ht).continuousWithinAt
  have hξ_deriv : ∀ t ∈ Set.Ici x₀,
      HasDerivWithinAt (scFreq p q) (derivWithin (scFreq p q) (Set.Ici x₀) t) (Set.Ici x₀) t :=
    fun _ ht ↦ hasDerivWithinAt_of_c2 (contDiffOn_scFreq hcoeff htail) ht
  have hρ_cont := continuousOn_scPerturb hcoeff htail z
  have hρ_int := integrableOn_scPerturb htail z
  refine ⟨SturmLiouville.isTailVolterraSolOn_lgVolterraSol hΞ_cont hρ_cont hρ_int,
    fun u hu ↦ SturmLiouville.eqOn_lgVolterraSol_of_isTailVolterraSolOn hu hΞ_cont hρ_cont hρ_int,
    fun _ hx ↦ SturmLiouville.hasDerivWithinAt_lgVolterraSol hΞ_deriv hρ_cont hρ_int hx,
    ⟨SturmLiouville.lgVolterraSolDeriv₂ (scPhase p q x₀) (scFreq p q)
        (derivWithin (scFreq p q) (Set.Ici x₀)) (scPerturb p q x₀ z),
      fun _ hx ↦ SturmLiouville.hasDerivWithinAt_lgVolterraSolDeriv hξ_deriv hΞ_deriv
        hρ_cont hρ_int hx,
      fun _ hx ↦ SturmLiouville.lgVolterraSol_ode (fun _ ht ↦ scFreq_pos hcoeff htail ht) hx⟩,
    SturmLiouville.tendsto_lgVolterraSol_one hΞ_cont hρ_cont hρ_int,
    SturmLiouville.isLittleO_lgVolterraSolDeriv hΞ_cont hρ_cont hρ_int⟩

private lemma continuousOn_scPhase {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀) :
    ContinuousOn (scPhase p q x₀) (Set.Ici x₀) :=
  fun _ ht ↦ (hasDerivWithinAt_scPhase hcoeff htail ht).continuousWithinAt

private lemma scPerturb_affine_parts {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀) :
    ∃ ρ₀ ρ₁ : ℝ → ℂ,
      ContinuousOn ρ₀ (Set.Ici x₀) ∧ IntegrableOn ρ₀ (Set.Ici x₀) ∧
      ContinuousOn ρ₁ (Set.Ici x₀) ∧ IntegrableOn ρ₁ (Set.Ici x₀) ∧
      ∀ (z : ℂ) (y : ℝ), scPerturb p q x₀ z y = ρ₀ y + z * ρ₁ y :=
  ⟨scPerturb p q x₀ 0, fun y ↦ ((scAmp p q y ^ 2 : ℝ) : ℂ),
    continuousOn_scPerturb hcoeff htail 0, integrableOn_scPerturb htail 0,
    Complex.continuous_ofReal.comp_continuousOn
      ((contDiffOn_scAmp hcoeff htail).continuousOn.pow 2),
    Complex.ofRealCLM.integrable_comp (φ := fun y ↦ scAmp p q y ^ 2) htail.ha_sq_int,
    fun _ _ ↦ by simp only [scPerturb_apply, zero_mul, add_zero]⟩

/-- Entire holomorphic dependence of `jostVolterraPsi p q x₀ z x` in $z \in \mathbb{C}$ for
$x \ge x_0$. -/
theorem differentiable_jostVolterraPsi {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    Differentiable ℂ (fun z ↦ jostVolterraPsi p q x₀ z x) := by
  obtain ⟨ρ₀, ρ₁, hρ₀_c, hρ₀_i, hρ₁_c, hρ₁_i, hρ_eq⟩ := scPerturb_affine_parts hcoeff htail
  have h := SturmLiouville.differentiable_lgVolterraSol_affine
    (continuousOn_scPhase hcoeff htail) hρ₀_c hρ₀_i hρ₁_c hρ₁_i hx
  refine fun z ↦ (h z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [jostVolterraPsi_apply]; congr 1; ext y; exact hρ_eq w y

/-- Entire holomorphic dependence of `jostVolterraPsiDeriv p q x₀ z x` in $z \in \mathbb{C}$ for
$x \ge x_0$. -/
theorem differentiable_jostVolterraPsiDeriv {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {x : ℝ} (hx : x ∈ Set.Ici x₀) :
    Differentiable ℂ (fun z ↦ jostVolterraPsiDeriv p q x₀ z x) := by
  obtain ⟨ρ₀, ρ₁, hρ₀_c, hρ₀_i, hρ₁_c, hρ₁_i, hρ_eq⟩ := scPerturb_affine_parts hcoeff htail
  have h := SturmLiouville.differentiable_lgVolterraSolDeriv_affine
    (ξ := scFreq p q) (continuousOn_scPhase hcoeff htail) hρ₀_c hρ₀_i hρ₁_c hρ₁_i hx
  refine fun z ↦ (h z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [jostVolterraPsiDeriv_apply]; congr 1; ext y; exact hρ_eq w y

/-! ### 4. Theorem `JOST`: Global Half-Line Jost Solutions -/

/-- The Liouville–Green tail ansatz $A(x)\psi_z(x)$ on $[x_0, \infty)$. -/
@[expose] def jostTail (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  scAnsatz p q x₀ x * jostVolterraPsi p q x₀ z x

/-- The derivative expression for $A(x)\psi_z(x)$ on $[x_0, \infty)$. -/
@[expose] def jostTailDeriv (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  scAnsatz p q x₀ x *
    (jostVolterraPsiDeriv p q x₀ z x +
      (Complex.I * (scFreq p q x : ℂ) +
        ((derivWithin (scAmp p q) (Set.Ici x₀) x : ℝ) : ℂ) / (scAmp p q x : ℂ)) *
        jostVolterraPsi p q x₀ z x)

/-- The global half-line Jost solution $f_z(x)$ on $[0, \infty)$, extending
$A(x)\psi_z(x)$ from $[x_0, \infty)$ via the Cauchy IVP propagator `SturmLiouville.solIVP`. -/
@[expose] def jostSol (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : ℝ → ℂ :=
  SturmLiouville.solIVP p q z x₀ (jostTail p q x₀ z x₀) (jostTailDeriv p q x₀ z x₀)

theorem jostSol_def (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : jostSol p q x₀ z =
    SturmLiouville.solIVP p q z x₀ (jostTail p q x₀ z x₀) (jostTailDeriv p q x₀ z x₀) := rfl

@[simp, grind =]
theorem jostSol_apply (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) (x : ℝ) : jostSol p q x₀ z x =
    SturmLiouville.solIVP p q z x₀ (jostTail p q x₀ z x₀) (jostTailDeriv p q x₀ z x₀) x := rfl

/-- The derivative profile $f_z'(x)$ of the global half-line Jost solution `jostSol`. -/
@[expose] def jostSolDeriv (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : ℝ → ℂ :=
  SturmLiouville.solIVPDeriv p q z x₀ (jostTail p q x₀ z x₀) (jostTailDeriv p q x₀ z x₀)

theorem jostSolDeriv_def (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) : jostSolDeriv p q x₀ z =
    SturmLiouville.solIVPDeriv p q z x₀ (jostTail p q x₀ z x₀) (jostTailDeriv p q x₀ z x₀) :=
  rfl

@[simp, grind =]
theorem jostSolDeriv_apply (p q : ℝ → ℝ) (x₀ : ℝ) (z : ℂ) (x : ℝ) : jostSolDeriv p q x₀ z x =
    SturmLiouville.solIVPDeriv p q z x₀ (jostTail p q x₀ z x₀) (jostTailDeriv p q x₀ z x₀) x :=
  rfl

private lemma jostSol_eqOn_jostTail {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (z : ℂ) :
    Set.EqOn (jostSol p q x₀ z) (jostTail p q x₀ z) (Set.Ici x₀) ∧
      Set.EqOn (jostSolDeriv p q x₀ z) (jostTailDeriv p q x₀ z) (Set.Ici x₀) := by
  obtain ⟨_, _, hψ₁, ⟨_, hψ₂, hode⟩, _, _⟩ := jost_volterra_unique_and_ode hcoeff htail z
  exact ((SturmLiouville.isSol_solIVP hcoeff z x₀ _ _).mono
    (Ici_subset_Ici.mpr htail.hx₀_pos.le)).eqOn_of_init ordConnected_Ici
    (Ici_subset_Ici.mpr htail.hx₀_pos.le) hcoeff
    ((jost_ansatz_ode_equiv hcoeff htail z hψ₁ hψ₂).mpr hode) self_mem_Ici
    (SturmLiouville.solIVP_at_init hcoeff z x₀ _ _)
    (SturmLiouville.solIVPDeriv_at_init hcoeff z x₀ _ _)

/-- **Theorem `JOST` (existence)**: `(jostSol, jostSolDeriv)` is a global half-line solution of
$-(p u')' - q u = z u$ on $[0, \infty)$ for every $z \in \mathbb{C}$. -/
theorem isSol_jostSol {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (z : ℂ) :
    SturmLiouville.IsSol p q z (jostSol p q x₀ z) (jostSolDeriv p q x₀ z) :=
  SturmLiouville.isSol_solIVP hcoeff z x₀ _ _

/-- **Theorem `JOST` (leading asymptotics `\label{eq:Jo2}`)**: $f_z(x) / A(x) \to 1$ as
$x \to \infty$ for every $z \in \mathbb{C}$. -/
theorem jostSol_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (z : ℂ) :
    Tendsto (fun x ↦ jostSol p q x₀ z x / scAnsatz p q x₀ x) atTop (𝓝 1) := by
  refine (jost_volterra_unique_and_ode hcoeff htail z).2.2.2.2.1.congr' ?_
  filter_upwards [Ici_mem_atTop x₀] with x hx
  rw [(jostSol_eqOn_jostTail hcoeff htail z).1 hx, jostTail,
    mul_div_cancel_left₀ _ (scAnsatz_ne_zero hcoeff htail hx)]

/-- **Theorem `JOST` (derivative asymptotics `\label{eq:Jo2+}`)**: if $\lim_{x \to \infty} p(x)
a'(x) a(x) = 0$, then $f_z'(x) / (i \xi(x) A(x)) \to 1$ as $x \to \infty$. -/
theorem jostSolDeriv_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (z : ℂ) :
    Tendsto (fun x ↦ jostSolDeriv p q x₀ z x / (Complex.I * (scFreq p q x : ℂ) * scAnsatz p q x₀ x))
      atTop (𝓝 1) := by
  have hψ_lim := (jost_volterra_unique_and_ode hcoeff htail z).2.2.2.2.1
  have hψ'_lim : Tendsto (fun x ↦ jostVolterraPsiDeriv p q x₀ z x / (scFreq p q x : ℂ))
      atTop (𝓝 0) :=
    SturmLiouville.tendsto_lgVolterraSolDeriv_div_xi (continuousOn_scPhase hcoeff htail)
      (continuousOn_scPerturb hcoeff htail z) (integrableOn_scPerturb htail z)
  have hflux_c : Tendsto
      (fun x ↦ ((p x * derivWithin (scAmp p q) (Set.Ici x₀) x * scAmp p q x : ℝ) : ℂ))
      atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp hflux; rwa [Complex.ofReal_zero] at h
  have hlim_rhs : Tendsto (fun x ↦ jostVolterraPsi p q x₀ z x +
      (jostVolterraPsiDeriv p q x₀ z x / (scFreq p q x : ℂ)) / Complex.I +
      (((p x * derivWithin (scAmp p q) (Set.Ici x₀) x * scAmp p q x : ℝ) : ℂ) / Complex.I) *
        jostVolterraPsi p q x₀ z x) atTop (𝓝 1) := by
    simpa only [zero_div, add_zero, zero_mul] using (hψ_lim.add (hψ'_lim.div_const Complex.I)).add
      ((hflux_c.div_const Complex.I).mul hψ_lim)
  refine hlim_rhs.congr' ?_
  filter_upwards [Ici_mem_atTop x₀] with x hx
  have hA_ne := scAnsatz_ne_zero hcoeff htail hx
  have ha_ne : (scAmp p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail hx)
  have hξ_ne : (scFreq p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scFreq_ne_zero hcoeff htail hx)
  have hrel : (p x : ℂ) * (scFreq p q x : ℂ) * (scAmp p q x : ℂ) ^ 2 = 1 := by
    exact_mod_cast scAmp_mul_scFreq_sq hcoeff htail hx
  rw [(jostSol_eqOn_jostTail hcoeff htail z).2 hx, jostTailDeriv]; push_cast
  have h1 : (p x : ℂ) * ((derivWithin (scAmp p q) (Set.Ici x₀) x : ℝ) : ℂ) * (scAmp p q x : ℂ) =
      (((derivWithin (scAmp p q) (Set.Ici x₀) x : ℝ) : ℂ) / (scAmp p q x : ℂ)) /
        (scFreq p q x : ℂ) := by
    calc (p x : ℂ) * ((derivWithin (scAmp p q) (Set.Ici x₀) x : ℝ) : ℂ) * (scAmp p q x : ℂ)
        = ((p x : ℂ) * (scFreq p q x : ℂ) * (scAmp p q x : ℂ) ^ 2) *
            ((((derivWithin (scAmp p q) (Set.Ici x₀) x : ℝ) : ℂ) / (scAmp p q x : ℂ)) /
              (scFreq p q x : ℂ)) := by field_simp [ha_ne, hξ_ne]
      _ = _ := by rw [hrel, one_mul]
  rw [h1]; field_simp [hA_ne, hξ_ne, Complex.I_ne_zero]; ring

/-- The conjugate Jost solution $x \mapsto \overline{f_{\bar{z}}(x)}$ solves
$-(p u')' - q u = z u$ on $[0, \infty)$. -/
theorem isSol_jostSolConj {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (z : ℂ) :
    SturmLiouville.IsSol p q z
      (fun x ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) x))
      (fun x ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) x)) := by
  have h := (isSol_jostSol (x₀ := x₀) hcoeff (starRingEnd ℂ z)).conj
  rwa [starRingEnd_self_apply] at h

private lemma norm_cexp_I_scPhase (p q : ℝ → ℝ) (x₀ x : ℝ) :
    ‖Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma scAnsatz_mul_star (p q : ℝ → ℝ) (x₀ x : ℝ) :
    scAnsatz p q x₀ x * starRingEnd ℂ (scAnsatz p q x₀ x) = ((scAmp p q x ^ 2 : ℝ) : ℂ) := by
  rw [scAnsatz_apply, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, mul_mul_mul_comm,
    ← Complex.exp_add]
  have h0 : Complex.I * (scPhase p q x₀ x : ℂ) +
      starRingEnd ℂ (Complex.I * (scPhase p q x₀ x : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  rw [h0, Complex.exp_zero, mul_one]; push_cast; ring

/-- **Wronskian identity (`\label{eq:Jo1B}`)**: $\{f_z, \overline{f_{\bar{z}}}\}(x) = 2i$ for all
$x \in [0, \infty)$. -/
theorem wronskian_jostSol_jostSolConj {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (z : ℂ) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    SturmLiouville.wronskian p (jostSol p q x₀ z) (jostSolDeriv p q x₀ z)
      (fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t))
      (fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)) x = 2 * Complex.I := by
  let W := SturmLiouville.wronskian p (jostSol p q x₀ z) (jostSolDeriv p q x₀ z)
    (fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t))
    (fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t))
  have hW_const : ∀ t ∈ Set.Ici (0 : ℝ), W t = W 0 := fun t ht ↦
    (isSol_jostSol hcoeff z).wronskian_eq ordConnected_Ici (isSol_jostSolConj hcoeff z) ht
      self_mem_Ici
  let u₁ : ℝ → ℂ := fun t ↦ jostSol p q x₀ z t / scAnsatz p q x₀ t
  let v₁ : ℝ → ℂ := fun t ↦
    jostSolDeriv p q x₀ z t / (Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t)
  let u₂ : ℝ → ℂ := fun t ↦
    starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t / scAnsatz p q x₀ t)
  let v₂ : ℝ → ℂ := fun t ↦ starRingEnd ℂ
    (jostSolDeriv p q x₀ (starRingEnd ℂ z) t / (Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t))
  have hu₂ : Tendsto u₂ atTop (𝓝 1) := by
    have h := (Complex.continuous_conj.tendsto 1).comp
      (jostSol_asymp hcoeff htail (starRingEnd ℂ z)); rwa [map_one] at h
  have hv₂ : Tendsto v₂ atTop (𝓝 1) := by
    have h := (Complex.continuous_conj.tendsto 1).comp
      (jostSolDeriv_asymp hcoeff htail hflux (starRingEnd ℂ z)); rwa [map_one] at h
  have hlim_W : Tendsto W atTop (𝓝 (2 * Complex.I)) := by
    have hlim' : Tendsto (fun t ↦ Complex.I * (v₁ t * u₂ t + u₁ t * v₂ t))
        atTop (𝓝 (2 * Complex.I)) := by
      convert (((jostSolDeriv_asymp hcoeff htail hflux z).mul hu₂).add
        ((jostSol_asymp hcoeff htail z).mul hv₂)).const_mul Complex.I using 2; ring
    refine hlim'.congr' ?_
    filter_upwards [Ici_mem_atTop x₀] with t ht
    have hA_ne := scAnsatz_ne_zero hcoeff htail ht
    have hIA_ne : Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t ≠ 0 :=
      mul_ne_zero (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (scFreq_ne_zero hcoeff htail ht))) hA_ne
    have hrel : (p t : ℂ) * (scFreq p q t : ℂ) * ((scAmp p q t ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast scAmp_mul_scFreq_sq hcoeff htail ht
    have hf : jostSol p q x₀ z t = scAnsatz p q x₀ t * u₁ t := (mul_div_cancel₀ _ hA_ne).symm
    have hf' : jostSolDeriv p q x₀ z t =
        (Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t) * v₁ t :=
      (mul_div_cancel₀ _ hIA_ne).symm
    have hg : starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t) =
        starRingEnd ℂ (scAnsatz p q x₀ t) * u₂ t := by
      dsimp only [u₂]; rw [← map_mul, mul_div_cancel₀ _ hA_ne]
    have hg' : starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t) =
        (-Complex.I * (scFreq p q t : ℂ) * starRingEnd ℂ (scAnsatz p q x₀ t)) * v₂ t := by
      have hconj : starRingEnd ℂ (Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t) =
          -Complex.I * (scFreq p q t : ℂ) * starRingEnd ℂ (scAnsatz p q x₀ t) := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      dsimp only [v₂]; rw [← hconj, ← map_mul, mul_div_cancel₀ _ hIA_ne]
    dsimp only [W]; rw [SturmLiouville.wronskian_apply, hf, hf', hg, hg']
    calc Complex.I * (v₁ t * u₂ t + u₁ t * v₂ t)
        = ((p t : ℂ) * (scFreq p q t : ℂ) *
            (scAnsatz p q x₀ t * starRingEnd ℂ (scAnsatz p q x₀ t))) *
            (Complex.I * (v₁ t * u₂ t + u₁ t * v₂ t)) := by rw [scAnsatz_mul_star, hrel, one_mul]
      _ = _ := by ring
  have hlim_const : Tendsto W atTop (𝓝 (W 0)) := tendsto_const_nhds.congr'
    (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; exact (hW_const t ht).symm)
  change W x = 2 * Complex.I; rw [hW_const x hx]; exact tendsto_nhds_unique hlim_const hlim_W

/-- Uniqueness of the Jost solution $f_z$ among half-line solutions satisfying the asymptotics
`\label{eq:Jo2}` and `\label{eq:Jo2+}`. -/
theorem jostSol_unique_of_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (z : ℂ) {u u' : ℝ → ℂ}
    (hu : SturmLiouville.IsSol p q z u u')
    (hu_asymp : Tendsto (fun x ↦ u x / scAnsatz p q x₀ x) atTop (𝓝 1))
    (hu'_asymp :
      Tendsto (fun x ↦ u' x / (Complex.I * (scFreq p q x : ℂ) * scAnsatz p q x₀ x)) atTop (𝓝 1)) :
    Set.EqOn u (jostSol p q x₀ z) (Set.Ici 0) ∧
      Set.EqOn u' (jostSolDeriv p q x₀ z) (Set.Ici 0) := by
  let W := SturmLiouville.wronskian p (jostSol p q x₀ z) (jostSolDeriv p q x₀ z) u u'
  have hW_const : ∀ t ∈ Set.Ici (0 : ℝ), W t = W 0 := fun t ht ↦
    (isSol_jostSol hcoeff z).wronskian_eq ordConnected_Ici hu ht self_mem_Ici
  let u₁ : ℝ → ℂ := fun t ↦ jostSol p q x₀ z t / scAnsatz p q x₀ t
  let v₁ : ℝ → ℂ := fun t ↦
    jostSolDeriv p q x₀ z t / (Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t)
  let w₁ : ℝ → ℂ := fun t ↦ u t / scAnsatz p q x₀ t
  let w₂ : ℝ → ℂ := fun t ↦ u' t / (Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t)
  have hW_zero : W 0 = 0 := by
    have hdiff_lim : Tendsto (fun t ↦ v₁ t * w₁ t - u₁ t * w₂ t) atTop (𝓝 0) := by
      simpa only [u₁, v₁, w₁, w₂, mul_one, sub_self] using
        ((jostSolDeriv_asymp hcoeff htail hflux z).mul hu_asymp).sub
          ((jostSol_asymp hcoeff htail z).mul hu'_asymp)
    have hnorm_lim : Tendsto (fun t ↦ ‖W t‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (tendsto_zero_iff_norm_tendsto_zero.mp hdiff_lim)
      filter_upwards [Ici_mem_atTop x₀] with t ht
      have hA_ne := scAnsatz_ne_zero hcoeff htail ht
      have hIA_ne : Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t ≠ 0 :=
        mul_ne_zero (mul_ne_zero Complex.I_ne_zero
          (Complex.ofReal_ne_zero.mpr (scFreq_ne_zero hcoeff htail ht))) hA_ne
      have hf : jostSol p q x₀ z t = scAnsatz p q x₀ t * u₁ t := (mul_div_cancel₀ _ hA_ne).symm
      have hf' : jostSolDeriv p q x₀ z t =
          (Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t) * v₁ t :=
        (mul_div_cancel₀ _ hIA_ne).symm
      have hu_eq : u t = scAnsatz p q x₀ t * w₁ t := (mul_div_cancel₀ _ hA_ne).symm
      have hu'_eq : u' t = (Complex.I * (scFreq p q t : ℂ) * scAnsatz p q x₀ t) * w₂ t :=
        (mul_div_cancel₀ _ hIA_ne).symm
      have hnorm_pref : ‖(p t : ℂ) * (scFreq p q t : ℂ) * scAnsatz p q x₀ t ^ 2‖ = 1 := by
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (pos_p_of_mem_Ici hcoeff htail ht).le,
          Real.norm_of_nonneg (scFreq_pos hcoeff htail ht).le, scAnsatz_apply, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (scAmp_pos hcoeff htail ht).le,
          norm_cexp_I_scPhase, mul_one]
        exact scAmp_mul_scFreq_sq hcoeff htail ht
      have hWt : W t = ((p t : ℂ) * (scFreq p q t : ℂ) * scAnsatz p q x₀ t ^ 2) *
          Complex.I * (v₁ t * w₁ t - u₁ t * w₂ t) := by
        dsimp only [W]; rw [SturmLiouville.wronskian_apply, hf, hf', hu_eq, hu'_eq]; ring
      rw [hWt, norm_mul, norm_mul, hnorm_pref, Complex.norm_I, one_mul, one_mul]
    have hnorm_const : Tendsto (fun t ↦ ‖W t‖) atTop (𝓝 ‖W 0‖) := tendsto_const_nhds.congr'
      (by filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht; rw [hW_const t ht])
    exact norm_eq_zero.mp (tendsto_nhds_unique hnorm_const hnorm_lim)
  obtain ⟨c₁, c₂, hne, hdep⟩ :=
    ((isSol_jostSol hcoeff z).wronskian_eq_zero_iff_proportional ordConnected_Ici subset_rfl
      hcoeff hu self_mem_Ici).mp hW_zero
  have hsum_c : c₁ + c₂ = 0 := by
    have hlim_zero : Tendsto (fun t ↦ c₁ * u₁ t + c₂ * w₁ t) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ici_mem_atTop x₀] with t ht
      have h0 := (hdep t (htail.hx₀_pos.le.trans ht)).1
      calc (0 : ℂ) = (c₁ * jostSol p q x₀ z t + c₂ * u t) / scAnsatz p q x₀ t := by
              rw [h0, zero_div]
        _ = _ := by dsimp only [u₁, w₁]; ring
    have hlim_c : Tendsto (fun t ↦ c₁ * u₁ t + c₂ * w₁ t) atTop (𝓝 (c₁ + c₂)) := by
      simpa only [u₁, w₁, mul_one] using
        ((jostSol_asymp hcoeff htail z).const_mul c₁).add (hu_asymp.const_mul c₂)
    exact tendsto_nhds_unique hlim_c hlim_zero
  have hc₂ : c₂ ≠ 0 := fun h0 ↦
    hne.elim (fun hc1 ↦ hc1 (by linear_combination hsum_c - h0)) (fun hc2 ↦ hc2 h0)
  have hc₁ : c₁ = -c₂ := eq_neg_of_add_eq_zero_left hsum_c
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have h0 := (hdep t ht).1; rw [hc₁] at h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h0 :
      c₂ * (u t - jostSol p q x₀ z t) = 0)).resolve_left hc₂)
  · have h1 := (hdep t ht).2; rw [hc₁] at h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1 :
      c₂ * (u' t - jostSolDeriv p q x₀ z t) = 0)).resolve_left hc₂)

private lemma solIVP_and_deriv_eq_linear_comb {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (z : ℂ) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ici (0 : ℝ))
    (u0 u1 : ℂ) {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    SturmLiouville.solIVP p q z x₀ u0 u1 x =
      u0 * SturmLiouville.solIVP p q z x₀ 1 0 x + u1 * SturmLiouville.solIVP p q z x₀ 0 1 x ∧
    SturmLiouville.solIVPDeriv p q z x₀ u0 u1 x =
      u0 * SturmLiouville.solIVPDeriv p q z x₀ 1 0 x +
        u1 * SturmLiouville.solIVPDeriv p q z x₀ 0 1 x := by
  have heq := SturmLiouville.eqOn_solIVP_of_isSol hcoeff
    (((SturmLiouville.isSol_solIVP hcoeff z x₀ 1 0).const_mul u0).add
      ((SturmLiouville.isSol_solIVP hcoeff z x₀ 0 1).const_mul u1)) hx₀
  have h1 := heq.1 hx; have h2 := heq.2 hx
  simp only [Pi.add_apply, SturmLiouville.solIVP_at_init hcoeff z x₀ 1 0,
    SturmLiouville.solIVP_at_init hcoeff z x₀ 0 1,
    SturmLiouville.solIVPDeriv_at_init hcoeff z x₀ 1 0,
    SturmLiouville.solIVPDeriv_at_init hcoeff z x₀ 0 1, mul_one, mul_zero, add_zero, zero_add]
    at h1 h2
  exact ⟨h1.symm, h2.symm⟩

private lemma differentiable_jostSol_and_deriv {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    Differentiable ℂ (fun z ↦ jostSol p q x₀ z x) ∧
      Differentiable ℂ (fun z ↦ jostSolDeriv p q x₀ z x) := by
  have hu0 : Differentiable ℂ (fun z ↦ jostTail p q x₀ z x₀) :=
    (differentiable_jostVolterraPsi hcoeff htail self_mem_Ici).const_mul _
  have hu1 : Differentiable ℂ (fun z ↦ jostTailDeriv p q x₀ z x₀) :=
    ((differentiable_jostVolterraPsiDeriv hcoeff htail self_mem_Ici).add
      ((differentiable_jostVolterraPsi hcoeff htail self_mem_Ici).const_mul _)).const_mul _
  refine ⟨fun z ↦ (((hu0.mul (SturmLiouville.differentiable_solIVP_param hcoeff x₀ 1 0 x)).add
      (hu1.mul (SturmLiouville.differentiable_solIVP_param hcoeff x₀ 0 1 x)))
        z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
          simp only [Pi.add_apply, Pi.mul_apply]; rw [jostSol_apply]
          exact (solIVP_and_deriv_eq_linear_comb hcoeff w htail.hx₀_pos.le _ _ hx).1),
    fun z ↦ (((hu0.mul (SturmLiouville.differentiable_solIVPDeriv_param hcoeff x₀ 1 0 x)).add
      (hu1.mul (SturmLiouville.differentiable_solIVPDeriv_param hcoeff x₀ 0 1 x)))
        z).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
          simp only [Pi.add_apply, Pi.mul_apply]; rw [jostSolDeriv_apply]
          exact (solIVP_and_deriv_eq_linear_comb hcoeff w htail.hx₀_pos.le _ _ hx).2)⟩

/-- Entire holomorphic dependence of $z \mapsto f_z(x)$ on $\mathbb{C}$ for $x \ge 0$. -/
theorem differentiable_jostSol {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    Differentiable ℂ (fun z ↦ jostSol p q x₀ z x) :=
  (differentiable_jostSol_and_deriv hcoeff htail hx).1

/-- Entire holomorphic dependence of $z \mapsto f_z'(x)$ on $\mathbb{C}$ for $x \ge 0$. -/
theorem differentiable_jostSolDeriv {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    Differentiable ℂ (fun z ↦ jostSolDeriv p q x₀ z x) :=
  (differentiable_jostSol_and_deriv hcoeff htail hx).2

/-! ### 5. Remark `JOSTr` and Proposition `JOLC`: Weyl Limit-Circle Criterion -/

/-- **Remark `JOSTr`**: specialization of `IsSemiclassicalTailCoeff` to $p(x) \equiv 1$. -/
theorem isSemiclassicalTailCoeff_unitP_iff (q : ℝ → ℝ) (x₀ : ℝ) :
    IsSemiclassicalTailCoeff (fun _ ↦ 1) q x₀ ↔
      0 < x₀ ∧ (∀ x ∈ Set.Ici x₀, 0 < q x) ∧ ContDiffOn ℝ 2 q (Set.Ici x₀) ∧
        IntegrableOn (fun x ↦ (q x) ^ (-(1 / 2 : ℝ))) (Set.Ici x₀) ∧
        IntegrableOn (fun x ↦ (q x) ^ (-(1 / 4 : ℝ)) *
          derivWithin (derivWithin (fun t ↦ (q t) ^ (-(1 / 4 : ℝ))) (Set.Ici x₀)) (Set.Ici x₀) x)
          (Set.Ici x₀) := by
  have ha_eq : scAmp (fun _ ↦ 1) q = fun x ↦ (q x) ^ (-(1 / 4 : ℝ)) := by
    ext x; simp [scAmp_apply]
  have hpa'_eq : (fun t ↦ (1 : ℝ) * derivWithin (scAmp (fun _ ↦ 1) q) (Set.Ici x₀) t) =
      derivWithin (fun t ↦ (q t) ^ (-(1 / 4 : ℝ))) (Set.Ici x₀) := by ext t; simp [ha_eq]
  have hsq_eq : ∀ {x : ℝ}, 0 < q x → scAmp (fun _ ↦ 1) q x ^ 2 = (q x) ^ (-(1 / 2 : ℝ)) :=
    fun hqx ↦ by rw [ha_eq, ← Real.rpow_natCast, ← Real.rpow_mul hqx.le]; norm_num
  refine ⟨fun h ↦ ⟨h.hx₀_pos, h.hq_pos, h.hq_contDiff,
      h.ha_sq_int.congr_fun (fun _ hx ↦ hsq_eq (h.hq_pos _ hx)) measurableSet_Ici,
      by have hapa := h.hapa_int; rwa [hpa'_eq, ha_eq] at hapa⟩,
    fun ⟨hx₀, hq_pos, hq_c2, ha2, hapa⟩ ↦ ⟨hx₀, hq_pos, contDiffOn_const, hq_c2,
      ha2.congr_fun (fun _ hx ↦ (hsq_eq (hq_pos _ hx)).symm) measurableSet_Ici,
      by rw [hpa'_eq, ha_eq]; exact hapa⟩⟩

/-- **Remark `JOSTr`** (flux condition): for $p \equiv 1$,
$\lim_{x \to \infty} p(x) a'(x) a(x) = 0$ reduces to $\lim_{x \to \infty} q(x)^{-3/2} q'(x) = 0$.
-/
theorem hasVanishingAmpFlux_unitP_iff {q : ℝ → ℝ} {x₀ : ℝ}
    (hq_pos : ∀ x ∈ Set.Ici x₀, 0 < q x)
    (hq_diff : DifferentiableOn ℝ q (Set.Ici x₀)) :
    HasVanishingAmpFlux (fun _ ↦ 1) q x₀ ↔
      Tendsto (fun x ↦ q x ^ (-(3 / 2 : ℝ)) * derivWithin q (Set.Ici x₀) x)
        atTop (𝓝 0) := by
  have heq : ∀ x ∈ Set.Ici x₀,
      (1 : ℝ) * derivWithin (scAmp (fun _ ↦ 1) q) (Set.Ici x₀) x * scAmp (fun _ ↦ 1) q x =
        -(1 / 4 : ℝ) * (q x ^ (-(3 / 2 : ℝ)) * derivWithin q (Set.Ici x₀) x) := by
    intro x hx
    have hq_ne : q x ≠ 0 := (hq_pos x hx).ne'
    have ha_eq : scAmp (fun _ ↦ 1) q = fun t ↦ q t ^ (-(1 / 4 : ℝ)) := by
      ext t; simp [scAmp_apply]
    have hderiv : HasDerivWithinAt (scAmp (fun _ ↦ 1) q)
        (-(1 / 4 : ℝ) * q x ^ (-(1 / 4 : ℝ) - 1) * derivWithin q (Set.Ici x₀) x)
        (Set.Ici x₀) x := by
      rw [ha_eq]
      exact (Real.hasDerivAt_rpow_const (Or.inl hq_ne)).comp_hasDerivWithinAt x
        (hq_diff x hx).hasDerivWithinAt
    rw [hderiv.derivWithin (uniqueDiffOn_Ici x₀ x hx), ha_eq]
    dsimp only
    have hrpow : q x ^ (-(1 / 4 : ℝ) - 1) * q x ^ (-(1 / 4 : ℝ)) = q x ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add (hq_pos x hx)]; norm_num
    calc (1 : ℝ) * (-(1 / 4 : ℝ) * q x ^ (-(1 / 4 : ℝ) - 1) *
            derivWithin q (Set.Ici x₀) x) * q x ^ (-(1 / 4 : ℝ))
        = -(1 / 4 : ℝ) * ((q x ^ (-(1 / 4 : ℝ) - 1) * q x ^ (-(1 / 4 : ℝ))) *
            derivWithin q (Set.Ici x₀) x) := by ring
      _ = _ := by rw [hrpow]
  rw [hasVanishingAmpFlux_def]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h4 : Tendsto
        (fun x ↦ -(4 : ℝ) * ((1 : ℝ) * derivWithin (scAmp (fun _ ↦ 1) q) (Set.Ici x₀) x *
          scAmp (fun _ ↦ 1) q x)) atTop (𝓝 0) := by
      simpa using h.const_mul (-(4 : ℝ))
    refine h4.congr' ?_
    filter_upwards [Ici_mem_atTop x₀] with x hx
    rw [heq x hx]; ring
  · have h4 : Tendsto
        (fun x ↦ -(1 / 4 : ℝ) * (q x ^ (-(3 / 2 : ℝ)) * derivWithin q (Set.Ici x₀) x))
        atTop (𝓝 0) := by
      simpa using h.const_mul (-(1 / 4 : ℝ))
    refine h4.congr' ?_
    filter_upwards [Ici_mem_atTop x₀] with x hx
    exact (heq x hx).symm

/-- **Remark `JOSTr`** (flux condition under `IsSemiclassicalTailCoeff`): specialization of
`hasVanishingAmpFlux_unitP_iff` using positivity and $C^2$ regularity from `htail`. -/
theorem hasVanishingAmpFlux_unitP_iff_of_tail {q : ℝ → ℝ} {x₀ : ℝ}
    (htail : IsSemiclassicalTailCoeff (fun _ ↦ 1) q x₀) :
    HasVanishingAmpFlux (fun _ ↦ 1) q x₀ ↔
      Tendsto (fun x ↦ q x ^ (-(3 / 2 : ℝ)) * derivWithin q (Set.Ici x₀) x)
        atTop (𝓝 0) :=
  hasVanishingAmpFlux_unitP_iff htail.hq_pos (htail.hq_contDiff.differentiableOn (by simp))

private lemma integrableOn_norm_sq_jostSol {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (w : ℂ) :
    IntegrableOn (fun x ↦ ‖jostSol p q x₀ w x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
  obtain ⟨D, hD⟩ := (SturmLiouville.isTailVolterraSolOn_lgVolterraSol
    (continuousOn_scPhase hcoeff htail) (continuousOn_scPerturb hcoeff htail w)
    (integrableOn_scPerturb htail w)).2.1
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD ⟨x₀, self_mem_Ici, rfl⟩)
  have hf_cont : ContinuousOn (fun x ↦ ‖jostSol p q x₀ w x‖ ^ 2) (Set.Ici (0 : ℝ)) :=
    ((isSol_jostSol hcoeff w).continuousOn_u.norm).pow 2
  have h_ioi : IntegrableOn (fun x ↦ ‖jostSol p q x₀ w x‖ ^ 2) (Set.Ioi x₀) := by
    refine ((htail.ha_sq_int.mono_set Ioi_subset_Ici_self).const_mul (D ^ 2)).mono'
      ((hf_cont.aestronglyMeasurable measurableSet_Ici).mono_set
        (Ioi_subset_Ici htail.hx₀_pos.le)) ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
    have hx_ici : x ∈ Set.Ici x₀ := hx.out.le
    rw [Real.norm_of_nonneg (sq_nonneg _), (jostSol_eqOn_jostTail hcoeff htail w).1 hx_ici,
      jostTail, norm_mul, mul_pow, scAnsatz_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (scAmp_pos hcoeff htail hx_ici).le,
      norm_cexp_I_scPhase, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) hD0).mpr (hD ⟨x, hx_ici, rfl⟩)) (sq_nonneg _)
  rw [← Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := x₀) htail.hx₀_pos.le]
  exact ((hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).union h_ioi

/-- **Proposition `JOLC`**: Under the semiclassical tail assumptions and $\lim_{x \to \infty}
p(x) a'(x) a(x) = 0$, every half-line solution of $-(p u')' - q u = z u$ belongs to
$L^2(\mathbb{R}_+)$ for every $z \in \mathbb{C}$ (Weyl limit-circle case at infinity). -/
theorem isLimitCircleAtInf_of_semiclassical {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) : IsLimitCircleAtInf p q := by
  intro z u u' hu
  let f₁ := jostSol p q x₀ z; let f₁' := jostSolDeriv p q x₀ z
  let f₂ := fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t)
  let f₂' := fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)
  have hW_ne : SturmLiouville.wronskian p f₁ f₁' f₂ f₂' 0 ≠ 0 := by
    rw [wronskian_jostSol_jostSolConj hcoeff htail hflux z self_mem_Ici]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  obtain ⟨hu_comb, _⟩ := (isSol_jostSol hcoeff z).eq_linear_comb_of_wronskian_ne_zero
    ordConnected_Ici subset_rfl hcoeff (isSol_jostSolConj hcoeff z) hu self_mem_Ici hW_ne
  let c₁ : ℂ := SturmLiouville.wronskian p u u' f₂ f₂' 0 /
    SturmLiouville.wronskian p f₁ f₁' f₂ f₂' 0
  let c₂ : ℂ := SturmLiouville.wronskian p u u' f₁ f₁' 0 /
    SturmLiouville.wronskian p f₁ f₁' f₂ f₂' 0
  have hint2 : IntegrableOn (fun x ↦ (2 * ‖c₂‖ ^ 2) * ‖f₂ x‖ ^ 2) (Set.Ioi (0 : ℝ)) := by
    simp only [f₂, Complex.norm_conj]
    exact (integrableOn_norm_sq_jostSol hcoeff htail (starRingEnd ℂ z)).const_mul (2 * ‖c₂‖ ^ 2)
  refine (((integrableOn_norm_sq_jostSol hcoeff htail z).const_mul (2 * ‖c₁‖ ^ 2)).add hint2).mono'
    (((hu.continuousOn_u.norm.pow 2).aestronglyMeasurable measurableSet_Ici).mono_set
      Ioi_subset_Ici_self) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _), hu_comb hx.out.le]
  dsimp only [c₁, c₂, f₁]
  calc ‖c₁ * jostSol p q x₀ z x - c₂ * f₂ x‖ ^ 2
      ≤ (‖c₁‖ * ‖jostSol p q x₀ z x‖ + ‖c₂‖ * ‖f₂ x‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
            ((norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul]))
    _ ≤ 2 * (‖c₁‖ * ‖jostSol p q x₀ z x‖) ^ 2 + 2 * (‖c₂‖ * ‖f₂ x‖) ^ 2 := by
          nlinarith [sq_nonneg (‖c₁‖ * ‖jostSol p q x₀ z x‖ - ‖c₂‖ * ‖f₂ x‖)]
    _ = 2 * ‖c₁‖ ^ 2 * ‖jostSol p q x₀ z x‖ ^ 2 + 2 * ‖c₂‖ ^ 2 * ‖f₂ x‖ ^ 2 := by ring

/-- Divergence of the semiclassical phase $\Xi(x) = \int_{x_0}^x \xi(y)\,dy \to \infty$ as
$x \to \infty$ under `IsSemiclassicalTailCoeff` and `HasVanishingAmpFlux`. -/
theorem tendsto_scPhase_atTop {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) :
    Tendsto (scPhase p q x₀) atTop atTop := by
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hflux 1 zero_lt_one
  let X₁ : ℝ := max x₀ M₀
  have hX₁_ge : x₀ ≤ X₁ := le_max_left x₀ M₀
  let a := scAmp p q
  let a' := derivWithin a (Set.Ici x₀)
  let ξ := scFreq p q
  let Ξ := scPhase p q x₀
  let g : ℝ → ℝ := fun t ↦ Real.log (a t) + Ξ t
  have hg_deriv : ∀ t ∈ Set.Ici X₁,
      HasDerivWithinAt g ((p t * a' t * a t + 1) * ξ t) (Set.Ici X₁) t := by
    intro t ht
    have ht₀ : t ∈ Set.Ici x₀ := hX₁_ge.trans ht
    have ha_pos : 0 < a t := scAmp_pos hcoeff htail ht₀
    have ha_deriv : HasDerivWithinAt a (a' t) (Set.Ici X₁) t :=
      (hasDerivWithinAt_of_c2 (contDiffOn_scAmp hcoeff htail) ht₀).mono
        (Ici_subset_Ici.mpr hX₁_ge)
    have hlog : HasDerivWithinAt (fun s ↦ Real.log (a s)) (a' t / a t) (Set.Ici X₁) t :=
      ((Real.hasDerivAt_log ha_pos.ne').comp_hasDerivWithinAt t ha_deriv).congr_deriv
        (by rw [div_eq_mul_inv, mul_comm])
    have hΞ : HasDerivWithinAt Ξ (ξ t) (Set.Ici X₁) t :=
      (hasDerivWithinAt_scPhase hcoeff htail ht₀).mono (Ici_subset_Ici.mpr hX₁_ge)
    refine (hlog.add hΞ).congr_deriv ?_
    have hrel : p t * ξ t * a t ^ 2 = 1 := scAmp_mul_scFreq_sq hcoeff htail ht₀
    have ha_ne : a t ≠ 0 := ha_pos.ne'
    calc a' t / a t + ξ t
        = (a' t / a t) * (p t * ξ t * a t ^ 2) + ξ t := by rw [hrel, mul_one]
      _ = (p t * a' t * a t + 1) * ξ t := by field_simp [ha_ne]
  have hg_mono : MonotoneOn g (Set.Ici X₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ (p t * a' t * a t + 1) * ξ t)
      (convex_Ici X₁) (fun t ht ↦ (hg_deriv t ht).continuousWithinAt) ?_ ?_
    · intro t ht
      exact (hg_deriv t (interior_subset ht)).mono interior_subset
    · intro t ht
      have ht' : t ∈ Set.Ici X₁ := interior_subset ht
      have ht₀ : t ∈ Set.Ici x₀ := hX₁_ge.trans ht'
      have hlt := hM₀ t ((le_max_right x₀ M₀).trans ht')
      rw [Real.dist_eq, sub_zero] at hlt
      have h1 : 0 ≤ p t * a' t * a t + 1 := by linarith [(abs_lt.mp hlt).1]
      exact mul_nonneg h1 (scFreq_pos hcoeff htail ht₀).le
  have hΞ_mono : MonotoneOn Ξ (Set.Ici x₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := ξ) (convex_Ici x₀)
      (continuousOn_scPhase hcoeff htail) ?_ ?_
    · intro t ht
      exact (hasDerivWithinAt_scPhase hcoeff htail (interior_subset ht)).mono interior_subset
    · intro t ht
      exact (scFreq_pos hcoeff htail (interior_subset ht)).le
  by_contra hnot
  rw [tendsto_atTop_atTop] at hnot
  push Not at hnot
  obtain ⟨M, hM⟩ := hnot
  have hΞ_le : ∀ x ∈ Set.Ici x₀, Ξ x ≤ M := by
    intro x hx
    obtain ⟨y, hy_ge, hy_lt⟩ := hM (max x x₀)
    exact (hΞ_mono hx (le_trans (le_max_right x x₀) hy_ge)
      (le_trans (le_max_left x x₀) hy_ge)).trans hy_lt.le
  let c : ℝ := Real.exp (g X₁ - M) ^ 2
  have hc_pos : 0 < c := by positivity
  have hc_le : ∀ x ∈ Set.Ici X₁, c ≤ a x ^ 2 := by
    intro x hx
    have hx₀ : x ∈ Set.Ici x₀ := hX₁_ge.trans hx
    have hgx : g X₁ ≤ Real.log (a x) + M :=
      (hg_mono self_mem_Ici hx hx).trans (add_le_add_right (hΞ_le x hx₀) _)
    have hexp : Real.exp (g X₁ - M) ≤ a x := by
      calc Real.exp (g X₁ - M)
          ≤ Real.exp (Real.log (a x)) := Real.exp_le_exp.mpr (by linarith)
        _ = a x := Real.exp_log (scAmp_pos hcoeff htail hx₀)
    exact (sq_le_sq₀ (Real.exp_pos _).le (scAmp_pos hcoeff htail hx₀).le).mpr hexp
  have hsq_int : IntegrableOn (fun x ↦ a x ^ 2) (Set.Ici X₁) :=
    htail.ha_sq_int.mono_set (Ici_subset_Ici.mpr hX₁_ge)
  have hc_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ici X₁) := by
    refine hsq_int.mono' aestronglyMeasurable_const ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    rw [Real.norm_of_nonneg hc_pos.le]
    exact hc_le x hx
  have hvol : volume (Set.Ici X₁) < ⊤ :=
    ((integrableOn_const_iff (C := c)).mp hc_int).resolve_left (by simp [hc_pos.ne'])
  exact hvol.ne Real.volume_Ici

end Papers.arxiv_2106_04196
