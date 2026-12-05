module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.NonUniformStability
public import Papers.arxiv_2105_08439.CompactnessAndSemigroup
public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.IntegrationByParts
public import Papers.arxiv_2105_08439.InverseOperator
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.Poincare
public import Papers.arxiv_2105_08439.StateSpace
public import Papers.arxiv_2105_08439.VolterraLift

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.CauchyProblem.Basic
import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Genuine-Carrier Counterexamples for Verified Source Discrepancies

This module constructs formal, genuine-carrier counterexamples under standard Lean axioms for the
four mathematical discrepancies identified in `Asymptotic.tex`
(recorded in `README.md#formalization-notes`):

1. **Ambient state space `X` vs. compatibility hyperplane `X₀`** (`Asymptotic.tex`, eq.
   `\eqref{infdim}`, line 220, and Theorem 2, line 478): the coupled flow preserves
   `p(t) - u(l₀, t)` on `[0, ∞)`, so the nonzero incompatible state `(0, 0, 1, 0) ∈ X \ X₀`
   cannot converge to `0` under any flow satisfying `\dot{p} = q = \dot{u}(l₀)`.
2. **Real-space impossibility in Corollary 2** (`Asymptotic.tex`, ``, lines 346–348):
   because the real open-loop operator `A` is skew-symmetric and injective on `X₀`, `A` has no
   nonzero real eigenvectors, so no real eigenbasis of `A` exists in `X₀` (Corollary 2 holds only
   after complexification `X_{0,ℂ}`, as proved in `ComplexSpectrum.lean`).
3. **Repeated-eigenvalue counterexample to literal Theorem 2** (`Asymptotic.tex`, ``,
   lines 477–479): on `(0, 2)` with `l₀ = 1`, `E = I = ρ = m = α₀ = α₁ = 1`, stiffness
   `ϰ = 4 π³ cosh(π) / sinh(π) + π⁴`, and antisymmetric actuator shape
   `ψ₀(x) = b(x) - b(1 - x)` supported inside `[1 / 8, 7 / 8]`, the eigenvalue `λ = i π²` of `A_ℂ`
   has geometric multiplicity at least two, spanned by an unobservable mode `z₁` (`v₁(1) = 0`,
   `∫₀² ψ₀'' v₁ dx = 0`) and an observable mode `z₂` (`v₂(1) = π² sinh(π) ≠ 0`). The rotated
   eigenvectors `z_a = z₂ + z₁` and `z_b = z₂ - z₁` are linearly independent and both satisfy
   `v(1) ≠ 0`, yet the closed-loop semigroup `{\tilde{S}(t)}_{t ≥ 0}` executes undamped harmonic
   oscillation on the real part of `z₁` and is therefore not strongly stable.
4. **Proof-body matrix and determinant slips in Lemma 1** (`Asymptotic.tex`, lines 281–289):
   row 3 of the printed `4 × 4` matrix `K` and its displayed determinant formula disagree with the
   `C²`-interface equations on `unitBeamShaker`.

## Main declarations

* `Papers.arxiv_2105_08439.ambient_compatibility_invariant_of_coupled_flow`,
  `Papers.arxiv_2105_08439.ambient_kinematic_compatibility_invariant`,
  `Papers.arxiv_2105_08439.ambient_incompatible_state_not_tendsto_zero`: Erratum 1
  counterexample on `BeamAmbientSpace P`.
* `Papers.arxiv_2105_08439.undampedBeamOp_no_real_eigenvector`,
  `Papers.arxiv_2105_08439.not_exists_real_eigenbasis_undampedBeamOp`: Erratum 2
  counterexample on `BeamStateSpace P`.
* `Papers.arxiv_2105_08439.repeatedEigenvalueKappa`,
  `Papers.arxiv_2105_08439.repeatedEigenvalueBeamShaker`,
  `Papers.arxiv_2105_08439.repeatedEigenvalue_two_observable_eigenvectors`,
  `Papers.arxiv_2105_08439.repeatedEigenvalue_not_stronglyStable`: Erratum 3 repeated-eigenvalue
  counterexample on `(0, 2)`.
* `Papers.arxiv_2105_08439.paperPrintedInterfaceMatrix`,
  `Papers.arxiv_2105_08439.paperPrintedDetFormula`,
  `Papers.arxiv_2105_08439.unitBeamShaker_printedMatrix_discrepancy`: proof-body matrix `K` and
  `det K` discrepancy witness on `unitBeamShaker`.

## Source correspondence

* `Asymptotic.tex`:
  * Section 3 (`lines 153, 220`): `ambient_compatibility_invariant_of_coupled_flow`,
    `ambient_incompatible_state_not_tendsto_zero`.
  * Lemma 1 (``, `lines 281–289`): `unitBeamShaker_printedMatrix_discrepancy`.
  * Corollary 2 (``, `lines 346–348`): `undampedBeamOp_no_real_eigenvector`,
    `not_exists_real_eigenbasis_undampedBeamOp`.
  * Theorem 2 (``, `lines 477–479`): `repeatedEigenvalueBeamShaker`,
    `repeatedEigenvalue_two_observable_eigenvectors`, `repeatedEigenvalue_not_stronglyStable`.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Erratum 1: Ambient Space `X` vs. Compatibility Hyperplane `X₀` -/

section AmbientCompatibility

variable {k : ℕ} (P : BeamShaker k)

/-- Along any curve `γ : ℝ → BeamAmbientSpace P` whose compatibility defect `p(t) - u(l₀, t)` has
zero derivative within `[0, ∞)` for all `t ≥ 0` (in particular, any coupled flow satisfying
`\dot{p} = q` and `\dot{u}(l₀) = q`), `compatibilityMap P (γ t)` is invariant for `t ≥ 0`. -/
theorem ambient_compatibility_invariant_of_coupled_flow {γ : ℝ → BeamAmbientSpace P}
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ compatibilityMap P (γ s)) 0 (Ici 0) t) :
    ∀ t ≥ 0, compatibilityMap P (γ t) = compatibilityMap P (γ 0) := by
  let f : ℝ → ℝ := fun s ↦ compatibilityMap P (γ s)
  have hf_diff : DifferentiableOn ℝ f (Ici 0) := fun t ht ↦
    (hderiv t ht).differentiableWithinAt
  have hf_deriv : ∀ t ∈ Ici (0 : ℝ), fderivWithin ℝ f (Ici 0) t = 0 := by
    intro t ht
    rw [(hderiv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)]
    simp
  intro t ht
  exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hf_diff hf_deriv ht self_mem_Ici

/-- Kinematic corollary: if `\dot{p}(t) = q(t)` and `\dot{u}(l₀, t) = q(t)` on `[0, ∞)`, then
`compatibilityMap P (γ t) = compatibilityMap P (γ 0)` for all `t ≥ 0`. -/
theorem ambient_kinematic_compatibility_invariant {γ : ℝ → BeamAmbientSpace P}
    (hp : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ (γ s).p) (γ t).q (Ici 0) t)
    (hu : ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ (γ s).u.evalAt P.l_pos (ptl0Full P)) (γ t).q (Ici 0) t) :
    ∀ t ≥ 0, compatibilityMap P (γ t) = compatibilityMap P (γ 0) := by
  refine ambient_compatibility_invariant_of_coupled_flow P fun t ht ↦ ?_
  simp_rw [compatibilityMap_apply]
  have hsub : HasDerivWithinAt (fun s ↦ (γ s).p - (γ s).u.evalAt P.l_pos (ptl0Full P))
      ((γ t).q - (γ t).q) (Ici 0) t :=
    (hp t ht).sub (hu t ht)
  rw [sub_self] at hsub
  exact hsub

/-- **Erratum 1 Counterexample (`Asymptotic.tex`, line 220 & Theorem 2, line 478):** The nonzero
pure-shaker state `ξ₀ = (0, 0, 1, 0) ∈ BeamAmbientSpace P` lies outside `compatibilitySubmodule P`,
and no trajectory `γ : ℝ → BeamAmbientSpace P` starting at `ξ₀` that preserves `compatibilityMap P`
on `[0, ∞)` can converge to `0` as `t → ∞`. -/
theorem ambient_incompatible_state_not_tendsto_zero :
    let ξ₀ : BeamAmbientSpace P := ⟨0, 0, 1, 0⟩
    ξ₀ ≠ 0 ∧ ξ₀ ∉ compatibilitySubmodule P ∧
      ∀ γ : ℝ → BeamAmbientSpace P,
        γ 0 = ξ₀ →
        (∀ t ≥ 0, compatibilityMap P (γ t) = compatibilityMap P ξ₀) →
        ¬ Tendsto γ atTop (𝓝 0) := by
  dsimp only
  refine ⟨incompatible_lumped_witness_ne_zero P, incompatible_lumped_witness_not_mem P, ?_⟩
  intro γ _ hinv htend
  have hcomp_tend : Tendsto (fun t : ℝ ↦ compatibilityMap P (γ t)) atTop
      (𝓝 (compatibilityMap P 0)) :=
    (compatibilityMap P).continuous.continuousAt.tendsto.comp htend
  have hval0 : compatibilityMap P 0 = 0 := map_zero (compatibilityMap P)
  have hvalξ₀ : compatibilityMap P ⟨0, 0, 1, 0⟩ = 1 := by
    rw [compatibilityMap_apply]
    simp [map_zero]
  have hev : (fun t : ℝ ↦ compatibilityMap P (γ t)) =ᶠ[atTop] fun _ : ℝ ↦ (1 : ℝ) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hinv t ht, hvalξ₀]
  rw [hval0] at hcomp_tend
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds (hcomp_tend.congr' hev)
  norm_num at h10

end AmbientCompatibility

/-! ### Erratum 2: Nonexistence of Real Eigenvectors and Real Eigenbasis in Corollary 2 -/

section RealEigenbasisImpossibility

variable {k : ℕ} (P : BeamShaker k)

/-- **Erratum 2a (`Asymptotic.tex`, Corollary 2, lines 346–348):** Because `undampedBeamOp P` is
skew-symmetric and injective on the real Hilbert space `BeamStateSpace P`, every real eigenvector of
`undampedBeamOp P` is zero. -/
theorem undampedBeamOp_no_real_eigenvector (lam : ℝ) (ξ : (undampedBeamOp P).domain)
    (heig : undampedBeamOp P ξ = lam • (ξ : BeamStateSpace P)) :
    (ξ : BeamStateSpace P) = 0 := by
  have hinner := inner_undampedBeamOp_self P ξ
  rw [heig, real_inner_smul_left, real_inner_self_eq_norm_sq] at hinner
  rcases mul_eq_zero.mp hinner with hlam | hnorm
  · subst hlam
    rw [zero_smul] at heig
    have hξ0 : ξ = 0 := undampedBeamOp_injective P (heig.trans (undampedBeamOp P).map_zero.symm)
    exact congrArg Subtype.val hξ0
  · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- **Erratum 2b (`Asymptotic.tex`, Corollary 2, lines 346–348):** There exists no sequence of
eigenvectors of the real operator `undampedBeamOp P` whose span is dense in `BeamStateSpace P`. -/
theorem not_exists_real_eigenbasis_undampedBeamOp :
    ¬ ∃ (ξ : ℕ → (undampedBeamOp P).domain) (lam : ℕ → ℝ),
      (∀ n : ℕ, undampedBeamOp P (ξ n) = lam n • (ξ n : BeamStateSpace P)) ∧
      (Submodule.span ℝ
        (Set.range fun n : ℕ ↦ (ξ n : BeamStateSpace P))).topologicalClosure = ⊤ := by
  rintro ⟨ξ, lam, heig, hdense⟩
  have hrange :
      Set.range (fun n : ℕ ↦ (ξ n : BeamStateSpace P)) ⊆ ({0} : Set (BeamStateSpace P)) := by
    rintro _ ⟨n, rfl⟩
    simp [undampedBeamOp_no_real_eigenvector P (lam n) (ξ n) (heig n)]
  have hspan : Submodule.span ℝ (Set.range fun n : ℕ ↦ (ξ n : BeamStateSpace P)) = ⊥ :=
    le_bot_iff.mp ((Submodule.span_mono hrange).trans (by simp))
  rw [hspan, (isClosed_singleton (x := (0 : BeamStateSpace P))).submodule_topologicalClosure_eq]
    at hdense
  have hsub : Subsingleton (BeamStateSpace P) := by
    refine ⟨fun x y ↦ ?_⟩
    have hx : x ∈ (⊥ : Submodule ℝ (BeamStateSpace P)) := hdense.symm ▸ Submodule.mem_top
    have hy : y ∈ (⊥ : Submodule ℝ (BeamStateSpace P)) := hdense.symm ▸ Submodule.mem_top
    rw [Submodule.mem_bot] at hx hy
    rw [hx, hy]
  exact BeamStateSpace.not_finiteDimensional P inferInstance

end RealEigenbasisImpossibility

/-! ### Erratum 3: Repeated-Eigenvalue Counterexample to Literal Theorem 2 -/

section RepeatedEigenvalueCounterexample

private def repeatedBump : ContDiffBump (1 / 4 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

/-- Positive shaker spring stiffness `ϰ = 4 π³ cosh(π) / sinh(π) + π⁴` balancing the interface
shear jump and shaker inertia `u₂'''(1-) - u₂'''(1+) - ϰ u₂(1) = -π⁴ u₂(1)` at `λ = i π²`. -/
def repeatedEigenvalueKappa : ℝ :=
  4 * Real.pi ^ 3 * Real.cosh Real.pi / Real.sinh Real.pi + Real.pi ^ 4

/-- Concrete `BeamShaker 1` parameter set on `(0, 2)` with shaker at `l₀ = 1`, stiffness
`ϰ = 4 π³ cosh(π) / sinh(π) + π⁴`, and antisymmetric actuator shape `ψ₀(x) = b(x) - b(1 - x)`
supported inside `[1 / 8, 7 / 8]`, producing a repeated eigenvalue `λ = i π²` of `A_ℂ`. -/
def repeatedEigenvalueBeamShaker : BeamShaker 1 where
  l := 2
  l₀ := 1
  E := 1
  I := 1
  rho := 1
  m := 1
  kappa := repeatedEigenvalueKappa
  alpha0 := 1
  alpha _ := 1
  psi _ x := repeatedBump x - repeatedBump (1 - x)
  l_pos := by norm_num
  l₀_pos := zero_lt_one
  l₀_lt_l := by norm_num
  E_pos := zero_lt_one
  I_pos := zero_lt_one
  rho_pos := zero_lt_one
  m_pos := zero_lt_one
  kappa_pos := by
    rw [repeatedEigenvalueKappa]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsinh : 0 < Real.sinh Real.pi := Real.sinh_pos_iff.mpr hpi
    positivity
  alpha0_pos := zero_lt_one
  alpha_pos _ := zero_lt_one
  psi_contDiff _ := by
    have h1 : ContDiff ℝ ∞ (fun x : ℝ ↦ repeatedBump x) := repeatedBump.contDiff
    have h2 : ContDiff ℝ ∞ (fun x : ℝ ↦ repeatedBump (1 - x)) :=
      repeatedBump.contDiff.comp (contDiff_const.sub contDiff_id)
    exact ((h1.sub h2).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
  psi_support _ := by
    have havoid : ∀ y : ℝ, y ∉ Metric.closedBall (1 / 4 : ℝ) repeatedBump.rOut →
        1 - y ∉ Metric.closedBall (1 / 4 : ℝ) repeatedBump.rOut →
        y ∉ tsupport (fun x : ℝ ↦ repeatedBump x - repeatedBump (1 - x)) := by
      intro y hy1 hy2
      rw [← repeatedBump.tsupport_eq] at hy1 hy2
      rw [notMem_tsupport_iff_eventuallyEq]
      have ev1 : (fun x : ℝ ↦ repeatedBump x) =ᶠ[𝓝 y] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hy1
      have ev2 : (fun x : ℝ ↦ repeatedBump (1 - x)) =ᶠ[𝓝 y] 0 := by
        have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x) y :=
          (continuous_const.sub continuous_id).continuousAt
        exact hcont.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp hy2)
      filter_upwards [ev1, ev2] with x hx1 hx2
      simp [hx1, hx2]
    refine ⟨havoid 0 ?_ ?_, havoid 1 ?_ ?_, havoid 2 ?_ ?_⟩ <;>
      simp [repeatedBump, Metric.mem_closedBall, Real.dist_eq] <;> norm_num

private lemma deriv_comp_const_mul (f : ℝ → ℝ) (hf : Differentiable ℝ f) (a x : ℝ) :
    deriv (fun t ↦ f (a * t)) x = a * deriv f (a * x) := by
  have h1 : HasDerivAt (fun t ↦ f (a * t)) (deriv f (a * x) * (a * 1)) x :=
    (hf (a * x)).hasDerivAt.comp x ((hasDerivAt_id x).const_mul a)
  rw [h1.deriv]
  ring

private lemma deriv_comp_const_sub (f : ℝ → ℝ) (hf : Differentiable ℝ f) (c x : ℝ) :
    deriv (fun t ↦ f (c - t)) x = -deriv f (c - x) := by
  have h1 : HasDerivAt (fun t ↦ f (c - t)) (deriv f (c - x) * (-1)) x :=
    (hf (c - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub c)
  rw [h1.deriv]
  ring

private lemma iteratedDeriv_comp_const_sub :
    ∀ (n : ℕ) (f : ℝ → ℝ), ContDiff ℝ n f → ∀ (c x : ℝ),
      iteratedDeriv n (fun t ↦ f (c - t)) x = (-1 : ℝ) ^ n * iteratedDeriv n f (c - x)
  | 0, f, _, c, x => by simp
  | n + 1, f, hf, c, x => by
    rw [iteratedDeriv_succ]
    have hfn : ContDiff ℝ n f := hf.of_le (by norm_cast; omega)
    have hfun : iteratedDeriv n (fun s ↦ f (c - s)) =
        fun t ↦ (-1 : ℝ) ^ n * iteratedDeriv n f (c - t) :=
      funext fun t ↦ iteratedDeriv_comp_const_sub n f hfn c t
    rw [hfun]
    have hdiff_n : Differentiable ℝ (iteratedDeriv n f) :=
      hf.differentiable_iteratedDeriv n (by norm_cast; omega)
    have h1 : HasDerivAt (fun t ↦ iteratedDeriv n f (c - t))
        (deriv (iteratedDeriv n f) (c - x) * (-1)) x :=
      (hdiff_n (c - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub c)
    have hd : HasDerivAt (fun t ↦ (-1 : ℝ) ^ n * iteratedDeriv n f (c - t))
        ((-1 : ℝ) ^ n * (deriv (iteratedDeriv n f) (c - x) * (-1))) x :=
      h1.const_mul ((-1 : ℝ) ^ n)
    rw [hd.deriv, ← iteratedDeriv_succ, pow_succ']
    ring

private def mode1Fn : ℝ → ℝ :=
  fun x ↦ Real.sin (Real.pi * x)

private lemma mode1Fn_def : mode1Fn = fun x ↦ Real.sin (Real.pi * x) := rfl

private lemma mode1Fn_contDiff : ContDiff ℝ 4 mode1Fn := by
  rw [mode1Fn_def]
  exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private lemma mode1Fn_deriv1 (x : ℝ) : deriv mode1Fn x = Real.pi * Real.cos (Real.pi * x) := by
  rw [mode1Fn_def, deriv_comp_const_mul Real.sin Real.differentiable_sin, Real.deriv_sin]

private lemma mode1Fn_deriv2 (x : ℝ) :
    iteratedDeriv 2 mode1Fn x = -(Real.pi ^ 2 * Real.sin (Real.pi * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv mode1Fn = fun t ↦ Real.pi * Real.cos (Real.pi * t) from funext mode1Fn_deriv1]
  have h1 : HasDerivAt (fun t ↦ Real.pi * Real.cos (Real.pi * t))
      (Real.pi * (-Real.sin (Real.pi * x) * (Real.pi * 1))) x :=
    ((Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)).const_mul
      Real.pi
  rw [h1.deriv]
  ring

private lemma mode1Fn_deriv3 (x : ℝ) :
    iteratedDeriv 3 mode1Fn x = -(Real.pi ^ 3 * Real.cos (Real.pi * x)) := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 mode1Fn = fun t ↦ -(Real.pi ^ 2 * Real.sin (Real.pi * t)) from
      funext mode1Fn_deriv2]
  have h1 : HasDerivAt (fun t ↦ -(Real.pi ^ 2 * Real.sin (Real.pi * t)))
      (-(Real.pi ^ 2 * (Real.cos (Real.pi * x) * (Real.pi * 1)))) x :=
    (((Real.hasDerivAt_sin (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)).const_mul
      (Real.pi ^ 2)).neg
  rw [h1.deriv]
  ring

private lemma mode1Fn_deriv4 (x : ℝ) :
    iteratedDeriv 4 mode1Fn x = (Real.pi ^ 2) ^ 2 * mode1Fn x := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 3 mode1Fn = fun t ↦ -(Real.pi ^ 3 * Real.cos (Real.pi * t)) from
      funext mode1Fn_deriv3]
  have h1 : HasDerivAt (fun t ↦ -(Real.pi ^ 3 * Real.cos (Real.pi * t)))
      (-(Real.pi ^ 3 * (-Real.sin (Real.pi * x) * (Real.pi * 1)))) x :=
    (((Real.hasDerivAt_cos (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)).const_mul
      (Real.pi ^ 3)).neg
  rw [h1.deriv, mode1Fn_def]
  ring

private def mode2LeftFn : ℝ → ℝ :=
  fun x ↦ Real.sinh (Real.pi * x) + Real.cosh Real.pi * Real.sin (Real.pi * x)

private def mode2RightFn : ℝ → ℝ :=
  fun x ↦ mode2LeftFn (2 - x)

private lemma mode2LeftFn_def :
    mode2LeftFn = fun x ↦ Real.sinh (Real.pi * x) + Real.cosh Real.pi * Real.sin (Real.pi * x) :=
  rfl

private lemma mode2RightFn_def : mode2RightFn = fun x ↦ mode2LeftFn (2 - x) := rfl

private lemma mode2LeftFn_contDiff : ContDiff ℝ 4 mode2LeftFn := by
  rw [mode2LeftFn_def]
  exact (Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).add
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))

private lemma mode2RightFn_contDiff : ContDiff ℝ 4 mode2RightFn := by
  rw [mode2RightFn_def]
  exact mode2LeftFn_contDiff.comp (contDiff_const.sub contDiff_id)

private lemma mode2LeftFn_deriv1 (x : ℝ) :
    deriv mode2LeftFn x =
      Real.pi * Real.cosh (Real.pi * x) + Real.cosh Real.pi * Real.pi * Real.cos (Real.pi * x) := by
  rw [mode2LeftFn_def]
  have h1 : HasDerivAt (fun t ↦ Real.sinh (Real.pi * t))
      (Real.cosh (Real.pi * x) * (Real.pi * 1)) x :=
    (Real.hasDerivAt_sinh (Real.pi * x)).comp x ((hasDerivAt_id x).const_mul Real.pi)
  have h2 : HasDerivAt (fun t ↦ Real.cosh Real.pi * Real.sin (Real.pi * t))
      (Real.cosh Real.pi * (Real.cos (Real.pi * x) * (Real.pi * 1))) x :=
    ((Real.hasDerivAt_sin (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi)).const_mul (Real.cosh Real.pi)
  have h12 : HasDerivAt
      (fun t ↦ Real.sinh (Real.pi * t) + Real.cosh Real.pi * Real.sin (Real.pi * t))
      (Real.cosh (Real.pi * x) * (Real.pi * 1) +
        Real.cosh Real.pi * (Real.cos (Real.pi * x) * (Real.pi * 1))) x := h1.add h2
  rw [h12.deriv]
  ring

private lemma mode2LeftFn_deriv2 (x : ℝ) :
    iteratedDeriv 2 mode2LeftFn x =
      Real.pi ^ 2 * Real.sinh (Real.pi * x) -
        Real.cosh Real.pi * Real.pi ^ 2 * Real.sin (Real.pi * x) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv mode2LeftFn = fun t ↦ Real.pi * Real.cosh (Real.pi * t) +
      Real.cosh Real.pi * Real.pi * Real.cos (Real.pi * t) from funext mode2LeftFn_deriv1]
  have h1 : HasDerivAt (fun t ↦ Real.pi * Real.cosh (Real.pi * t))
      (Real.pi * (Real.sinh (Real.pi * x) * (Real.pi * 1))) x :=
    ((Real.hasDerivAt_cosh (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi)).const_mul Real.pi
  have h2 : HasDerivAt (fun t ↦ Real.cosh Real.pi * Real.pi * Real.cos (Real.pi * t))
      (Real.cosh Real.pi * Real.pi * (-Real.sin (Real.pi * x) * (Real.pi * 1))) x :=
    ((Real.hasDerivAt_cos (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi)).const_mul (Real.cosh Real.pi * Real.pi)
  have h12 : HasDerivAt (fun t ↦ Real.pi * Real.cosh (Real.pi * t) +
        Real.cosh Real.pi * Real.pi * Real.cos (Real.pi * t))
      (Real.pi * (Real.sinh (Real.pi * x) * (Real.pi * 1)) +
        Real.cosh Real.pi * Real.pi * (-Real.sin (Real.pi * x) * (Real.pi * 1))) x := h1.add h2
  rw [h12.deriv]
  ring

private lemma mode2LeftFn_deriv3 (x : ℝ) :
    iteratedDeriv 3 mode2LeftFn x =
      Real.pi ^ 3 * Real.cosh (Real.pi * x) -
        Real.cosh Real.pi * Real.pi ^ 3 * Real.cos (Real.pi * x) := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 2 mode2LeftFn = fun t ↦ Real.pi ^ 2 * Real.sinh (Real.pi * t) -
      Real.cosh Real.pi * Real.pi ^ 2 * Real.sin (Real.pi * t) from funext mode2LeftFn_deriv2]
  have h1 : HasDerivAt (fun t ↦ Real.pi ^ 2 * Real.sinh (Real.pi * t))
      (Real.pi ^ 2 * (Real.cosh (Real.pi * x) * (Real.pi * 1))) x :=
    ((Real.hasDerivAt_sinh (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi)).const_mul (Real.pi ^ 2)
  have h2 : HasDerivAt (fun t ↦ Real.cosh Real.pi * Real.pi ^ 2 * Real.sin (Real.pi * t))
      (Real.cosh Real.pi * Real.pi ^ 2 * (Real.cos (Real.pi * x) * (Real.pi * 1))) x :=
    ((Real.hasDerivAt_sin (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi)).const_mul (Real.cosh Real.pi * Real.pi ^ 2)
  have h12 : HasDerivAt (fun t ↦ Real.pi ^ 2 * Real.sinh (Real.pi * t) -
        Real.cosh Real.pi * Real.pi ^ 2 * Real.sin (Real.pi * t))
      (Real.pi ^ 2 * (Real.cosh (Real.pi * x) * (Real.pi * 1)) -
        Real.cosh Real.pi * Real.pi ^ 2 * (Real.cos (Real.pi * x) * (Real.pi * 1))) x := h1.sub h2
  rw [h12.deriv]
  ring

private lemma mode2LeftFn_deriv4 (x : ℝ) :
    iteratedDeriv 4 mode2LeftFn x = (Real.pi ^ 2) ^ 2 * mode2LeftFn x := by
  rw [iteratedDeriv_succ,
    show iteratedDeriv 3 mode2LeftFn = fun t ↦ Real.pi ^ 3 * Real.cosh (Real.pi * t) -
      Real.cosh Real.pi * Real.pi ^ 3 * Real.cos (Real.pi * t) from funext mode2LeftFn_deriv3]
  have h1 : HasDerivAt (fun t ↦ Real.pi ^ 3 * Real.cosh (Real.pi * t))
      (Real.pi ^ 3 * (Real.sinh (Real.pi * x) * (Real.pi * 1))) x :=
    ((Real.hasDerivAt_cosh (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi)).const_mul (Real.pi ^ 3)
  have h2 : HasDerivAt (fun t ↦ Real.cosh Real.pi * Real.pi ^ 3 * Real.cos (Real.pi * t))
      (Real.cosh Real.pi * Real.pi ^ 3 * (-Real.sin (Real.pi * x) * (Real.pi * 1))) x :=
    ((Real.hasDerivAt_cos (Real.pi * x)).comp x
      ((hasDerivAt_id x).const_mul Real.pi)).const_mul (Real.cosh Real.pi * Real.pi ^ 3)
  have h12 : HasDerivAt (fun t ↦ Real.pi ^ 3 * Real.cosh (Real.pi * t) -
        Real.cosh Real.pi * Real.pi ^ 3 * Real.cos (Real.pi * t))
      (Real.pi ^ 3 * (Real.sinh (Real.pi * x) * (Real.pi * 1)) -
        Real.cosh Real.pi * Real.pi ^ 3 * (-Real.sin (Real.pi * x) * (Real.pi * 1))) x := h1.sub h2
  rw [h12.deriv, mode2LeftFn_def]
  ring

private def buildSmoothMode (qL qR : ℝ → ℝ) (hqL : ContDiff ℝ 4 qL) (hqR : ContDiff ℝ 4 qR)
    (h0 : qL 0 = 0) (hl : qR 2 = 0) (hval : qL 1 = qR 1) (hder : deriv qL 1 = deriv qR 1) :
    BeamDeflection repeatedEigenvalueBeamShaker.l :=
  let P := repeatedEigenvalueBeamShaker
  let uL := polyWkp4 0 1 zero_lt_one qL hqL
  let uR := polyWkp4 1 2 one_lt_two qR hqR
  glueBeamDeflection P uL uR
    ((polyWkp4_rep_apply 0 1 zero_lt_one qL hqL (pt0L P)).trans h0)
    ((polyWkp4_rep_apply 1 2 one_lt_two qR hqR (ptlR P)).trans hl)
    ((polyWkp4_rep_apply 0 1 zero_lt_one qL hqL (ptl0L P)).trans
      (hval.trans (polyWkp4_rep_apply 1 2 one_lt_two qR hqR (ptl0R P)).symm))
    ((polyWkp4_derivRep_apply 0 1 zero_lt_one qL hqL (ptl0L P)).trans
      (hder.trans (polyWkp4_derivRep_apply 1 2 one_lt_two qR hqR (ptl0R P)).symm))

private lemma buildSmoothMode_evalAt_one (qL qR : ℝ → ℝ) (hqL : ContDiff ℝ 4 qL)
    (hqR : ContDiff ℝ 4 qR) (h0 : qL 0 = 0) (hl : qR 2 = 0) (hval : qL 1 = qR 1)
    (hder : deriv qL 1 = deriv qR 1) :
    (buildSmoothMode qL qR hqL hqR h0 hl hval hder).evalAt
      repeatedEigenvalueBeamShaker.l_pos (ptl0Full repeatedEigenvalueBeamShaker) = qL 1 := by
  let P := repeatedEigenvalueBeamShaker
  let u := buildSmoothMode qL qR hqL hqR h0 hl hval hder
  let uL := polyWkp4 0 1 zero_lt_one qL hqL
  let uR := polyWkp4 1 2 one_lt_two qR hqR
  have h1 := intervalRepresentativeL_restrictL_eq P P.l₀_pos le_rfl P.l₀_lt_l.le u (ptl0L P)
  have hae : (W1p.value (W1p.restrictL (beam_sub_left_le P)
      (Wkp.lowerOrder 1 u.toWkp)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] qL := by
    have hr := W1p.value_restrictL_ae (beam_sub_left_le P) (Wkp.lowerOrder 1 u.toWkp)
    have hl_ae : (Wkp.value 4 uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        Wkp.value 2 u.toWkp :=
      glueBeamDeflection_left_ae P uL uR _ _ _ _
    have hq_ae := polyWkp4_value_ae 0 1 zero_lt_one qL hqL
    filter_upwards [hr, hl_ae, hq_ae] with x hrx hlx hqx
    rw [hrx, Wkp.value_lowerOrder_one, ← hlx, hqx]
  have h2 := intervalRepresentativeL_eq_of_continuousOn 0 1 P.l₀_pos
    hqL.continuous.continuousOn hae (ptl0L P)
  rw [BeamDeflection.evalAt_apply]
  exact h1.symm.trans h2

private lemma smooth_eigenmode_real_system (qL qR : ℝ → ℝ) (hqL : ContDiff ℝ 4 qL)
    (hqR : ContDiff ℝ 4 qR) (h0 : qL 0 = 0) (hl : qR 2 = 0) (hval : qL 1 = qR 1)
    (hder : deriv qL 1 = deriv qR 1) (h2_0 : iteratedDeriv 2 qL 0 = 0)
    (h2_l : iteratedDeriv 2 qR 2 = 0) (h2_if : iteratedDeriv 2 qL 1 = iteratedDeriv 2 qR 1)
    (h4L : ∀ x : ℝ, iteratedDeriv 4 qL x = (Real.pi ^ 2) ^ 2 * qL x)
    (h4R : ∀ x : ℝ, iteratedDeriv 4 qR x = (Real.pi ^ 2) ^ 2 * qR x)
    (hjump : iteratedDeriv 3 qL 1 - iteratedDeriv 3 qR 1 -
      repeatedEigenvalueBeamShaker.kappa * qL 1 = -((Real.pi ^ 2) ^ 2 * qL 1)) :
    let P := repeatedEigenvalueBeamShaker
    let ω₀ := Real.pi ^ 2
    let u := buildSmoothMode qL qR hqL hqR h0 hl hval hder
    let ξ_re : BeamStateSpace P :=
      ⟨⟨u, 0, qL 1, 0⟩, (mem_compatibilitySubmodule_iff P _).mpr
        (buildSmoothMode_evalAt_one qL qR hqL hqR h0 hl hval hder).symm⟩
    let ξ_im : BeamStateSpace P :=
      ⟨⟨0, ω₀ • Wkp.value 2 u.toWkp, 0, ω₀ * qL 1⟩,
        (mem_compatibilitySubmodule_iff P _).mpr
          (map_zero (BeamDeflection.evalAt P.l_pos (ptl0Full P))).symm⟩
    ∃ (hre : ξ_re ∈ beamDomain P) (him : ξ_im ∈ beamDomain P),
      undampedBeamOp P ⟨ξ_re, (undampedBeamOp_domain P).symm ▸ hre⟩ = -(ω₀ • ξ_im) ∧
      undampedBeamOp P ⟨ξ_im, (undampedBeamOp_domain P).symm ▸ him⟩ = ω₀ • ξ_re := by
  let P := repeatedEigenvalueBeamShaker
  let ω₀ := Real.pi ^ 2
  let u := buildSmoothMode qL qR hqL hqR h0 hl hval hder
  let uL := polyWkp4 0 repeatedEigenvalueBeamShaker.l₀
    repeatedEigenvalueBeamShaker.l₀_pos qL hqL
  let uR := polyWkp4 repeatedEigenvalueBeamShaker.l₀ repeatedEigenvalueBeamShaker.l
    repeatedEigenvalueBeamShaker.l₀_lt_l qR hqR
  let ξ_re : BeamStateSpace P :=
    ⟨⟨u, 0, qL 1, 0⟩, (mem_compatibilitySubmodule_iff P _).mpr
      (buildSmoothMode_evalAt_one qL qR hqL hqR h0 hl hval hder).symm⟩
  let ξ_im : BeamStateSpace P :=
    ⟨⟨0, ω₀ • Wkp.value 2 u.toWkp, 0, ω₀ * qL 1⟩,
      (mem_compatibilitySubmodule_iff P _).mpr
        (map_zero (BeamDeflection.evalAt P.l_pos (ptl0Full P))).symm⟩
  have huL_ae : (Wkp.value 4 uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l₀)]
      Wkp.value 2 u.toWkp :=
    glueBeamDeflection_left_ae P uL uR _ _ _ _
  have huR_ae : (Wkp.value 4 uR : ℝ → ℝ) =ᵐ[volume.restrict (Ioo P.l₀ P.l)]
      Wkp.value 2 u.toWkp :=
    glueBeamDeflection_right_ae P uL uR _ _ _ _
  have hre : ξ_re ∈ beamDomain P := by
    rw [mem_beamDomain_iff, isInBeamDomain_iff]
    refine ⟨⟨uL, huL_ae, ?_, uR, huR_ae, ?_, ?_⟩, ⟨0, ?_, ?_⟩⟩
    · exact (polyWkp4_secondRep_apply 0 1 zero_lt_one qL hqL
        (pt0L repeatedEigenvalueBeamShaker)).trans h2_0
    · exact (polyWkp4_secondRep_apply 1 2 one_lt_two qR hqR
        (ptlR repeatedEigenvalueBeamShaker)).trans h2_l
    · exact (polyWkp4_secondRep_apply 0 1 zero_lt_one qL hqL
        (ptl0L repeatedEigenvalueBeamShaker)).trans
        (h2_if.trans (polyWkp4_secondRep_apply 1 2 one_lt_two qR hqR
          (ptl0R repeatedEigenvalueBeamShaker)).symm)
    · rw [BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero]
    · exact (map_zero (BeamDeflection.evalAt P.l_pos (ptl0Full P))).symm
  have him : ξ_im ∈ beamDomain P := by
    rw [mem_beamDomain_iff, isInBeamDomain_iff]
    refine ⟨⟨0, ?_, ?_, 0, ?_, ?_, ?_⟩, ⟨ω₀ • u, ?_, ?_⟩⟩
    · rw [← Wkp.valueL_apply, map_zero, BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero]
      exact (Lp.coeFn_zero ℝ 2 _).trans ((Lp.coeFn_zero ℝ 2 _).filter_mono
        (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))).symm
    · rw [wkp4SecondDerivW1p_zero, map_zero]; rfl
    · rw [← Wkp.valueL_apply, map_zero, BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero]
      exact (Lp.coeFn_zero ℝ 2 _).trans ((Lp.coeFn_zero ℝ 2 _).filter_mono
        (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))).symm
    · rw [wkp4SecondDerivW1p_zero, map_zero]; rfl
    · simp [wkp4SecondDerivW1p_zero]
    · rw [BeamDeflection.toWkp_smul, Wkp.value_smul]
    · change ω₀ * qL 1 = (ω₀ • u).evalAt P.l_pos (ptl0Full P)
      rw [map_smul, smul_eq_mul, buildSmoothMode_evalAt_one]
  refine ⟨hre, him, ?_, ?_⟩
  · have huL_eq : beamDomainUL P hre = uL := beamDomainUL_eq P hre huL_ae
    have huR_eq : beamDomainUR P hre = uR := beamDomainUR_eq P hre huR_ae
    have hvH_eq : beamDomainVH P hre = 0 := by
      apply beamDomainVH_eq P hre
      rw [BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero]
    have hjump_eq : beamJump P hre =
        P.E * P.I * (iteratedDeriv 3 qL 1 - iteratedDeriv 3 qR 1) := by
      rw [beamJump_def]
      have hL : (W1p.intervalRepresentativeL P.l₀_pos
          (wkp4ThirdDerivW1p (beamDomainUL P hre))) (ptl0L P) = iteratedDeriv 3 qL 1 := by
        dsimp only [P] at huL_eq ⊢
        rw [huL_eq]
        exact polyWkp4_thirdRep_apply 0 1 zero_lt_one qL hqL (ptl0L repeatedEigenvalueBeamShaker)
      have hR : (W1p.intervalRepresentativeL P.l₀_lt_l
          (wkp4ThirdDerivW1p (beamDomainUR P hre))) (ptl0R P) = iteratedDeriv 3 qR 1 := by
        dsimp only [P] at huR_eq ⊢
        rw [huR_eq]
        exact polyWkp4_thirdRep_apply 1 2 one_lt_two qR hqR (ptl0R repeatedEigenvalueBeamShaker)
      rw [hL, hR]
    have hacc_eq : beamUndampedAccel P hre = -(ω₀ • (ω₀ • Wkp.value 2 u.toWkp)) := by
      apply Lp.ext
      refine ae_restrict_Ioo_of_split P ?_ ?_
      · have h1 := beamUndampedAccel_ae_left P hre
        dsimp only [P] at huL_eq h1 ⊢
        rw [huL_eq] at h1
        have h2 := polyWkp4_fourthDeriv_ae 0 repeatedEigenvalueBeamShaker.l₀
          repeatedEigenvalueBeamShaker.l₀_pos qL hqL
        have h3 := polyWkp4_value_ae 0 repeatedEigenvalueBeamShaker.l₀
          repeatedEigenvalueBeamShaker.l₀_pos qL hqL
        have hs1 : ((-(ω₀ • (ω₀ • Wkp.value 2 u.toWkp)) : L2Interval P.l) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo 0 P.l₀)]
            fun x ↦ -(ω₀ * (ω₀ * Wkp.value 2 u.toWkp x)) := by
          have hm := ae_mono (Measure.restrict_mono (μ := volume) (ν := volume)
            (beam_sub_left_le P) le_rfl)
          filter_upwards [(Lp.coeFn_neg (ω₀ • (ω₀ • Wkp.value 2 u.toWkp))).filter_mono hm,
            (Lp.coeFn_smul ω₀ (ω₀ • Wkp.value 2 u.toWkp)).filter_mono hm,
            (Lp.coeFn_smul ω₀ (Wkp.value 2 u.toWkp)).filter_mono hm] with x hn hs1 hs2
          rw [hn, Pi.neg_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul]
        dsimp only [P] at hs1
        filter_upwards [h1, h2, h3, huL_ae, hs1] with x hx1 hx2 hx3 hxu hxs
        dsimp only [uL] at hx1 hxu
        rw [hx1, hx2, h4L x, ← hx3, hxu, hxs]
        change -(1 * 1 / 1) * (ω₀ ^ 2 * Wkp.value 2 u.toWkp x) =
          -(ω₀ * (ω₀ * Wkp.value 2 u.toWkp x))
        ring
      · have h1 := beamUndampedAccel_ae_right P hre
        dsimp only [P] at huR_eq h1 ⊢
        rw [huR_eq] at h1
        have h2 := polyWkp4_fourthDeriv_ae repeatedEigenvalueBeamShaker.l₀
          repeatedEigenvalueBeamShaker.l repeatedEigenvalueBeamShaker.l₀_lt_l qR hqR
        have h3 := polyWkp4_value_ae repeatedEigenvalueBeamShaker.l₀
          repeatedEigenvalueBeamShaker.l repeatedEigenvalueBeamShaker.l₀_lt_l qR hqR
        have hs1 : ((-(ω₀ • (ω₀ • Wkp.value 2 u.toWkp)) : L2Interval P.l) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo P.l₀ P.l)]
            fun x ↦ -(ω₀ * (ω₀ * Wkp.value 2 u.toWkp x)) := by
          have hm := ae_mono (Measure.restrict_mono (μ := volume) (ν := volume)
            (beam_sub_right_le P) le_rfl)
          filter_upwards [(Lp.coeFn_neg (ω₀ • (ω₀ • Wkp.value 2 u.toWkp))).filter_mono hm,
            (Lp.coeFn_smul ω₀ (ω₀ • Wkp.value 2 u.toWkp)).filter_mono hm,
            (Lp.coeFn_smul ω₀ (Wkp.value 2 u.toWkp)).filter_mono hm] with x hn hs1 hs2
          rw [hn, Pi.neg_apply, hs1, Pi.smul_apply, smul_eq_mul, hs2, Pi.smul_apply, smul_eq_mul]
        dsimp only [P] at hs1
        filter_upwards [h1, h2, h3, huR_ae, hs1] with x hx1 hx2 hx3 hxu hxs
        dsimp only [uR] at hx1 hxu
        rw [hx1, hx2, h4R x, ← hx3, hxu, hxs]
        change -(1 * 1 / 1) * (ω₀ ^ 2 * Wkp.value 2 u.toWkp x) =
          -(ω₀ * (ω₀ * Wkp.value 2 u.toWkp x))
        ring
    apply Subtype.ext
    rw [undampedBeamOp_apply]
    apply BeamAmbientSpace.ext
    · change beamDomainVH P hre = -(ω₀ • (0 : BeamDeflection P.l))
      rw [hvH_eq, smul_zero, neg_zero]
    · exact hacc_eq
    · change (0 : ℝ) = -(ω₀ * (0 : ℝ)); ring
    · change (1 / P.m) * (beamJump P hre - P.kappa * qL 1) = -(ω₀ * (ω₀ * qL 1))
      rw [hjump_eq]
      have hEI : P.E = 1 ∧ P.I = 1 ∧ P.m = 1 ∧ P.kappa = repeatedEigenvalueBeamShaker.kappa :=
        ⟨rfl, rfl, rfl, rfl⟩
      rw [hEI.1, hEI.2.1, hEI.2.2.1, hEI.2.2.2]
      dsimp only [ω₀]
      linear_combination hjump
  · have huL_eq : beamDomainUL P him = 0 := by
      apply beamDomainUL_eq P him
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 P.l₀)),
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 P.l))).filter_mono
          (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))] with x hx1 hx2
      rw [← Wkp.valueL_apply, map_zero, BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero,
        hx1, hx2]
    have huR_eq : beamDomainUR P him = 0 := by
      apply beamDomainUR_eq P him
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo P.l₀ P.l)),
        (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 P.l))).filter_mono
          (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))] with x hx1 hx2
      rw [← Wkp.valueL_apply, map_zero, BeamDeflection.toWkp_zero, ← Wkp.valueL_apply, map_zero,
        hx1, hx2]
    have hvH_eq : beamDomainVH P him = ω₀ • u := by
      apply beamDomainVH_eq P him
      rw [BeamDeflection.toWkp_smul, Wkp.value_smul]
    have hjump_eq : beamJump P him = 0 := by
      rw [beamJump_def, huL_eq, huR_eq, wkp4ThirdDerivW1p_zero, wkp4ThirdDerivW1p_zero]
      simp
    have hacc_eq : beamUndampedAccel P him = 0 := by
      apply Lp.ext
      refine ae_restrict_Ioo_of_split P ?_ ?_
      · have h1 := beamUndampedAccel_ae_left P him
        have hg0 : Wkp.iteratedGradient 3 (0 : Wkp volume (subInterval 0 P.l₀) 2 4) = 0 := by
          rw [← Wkp.iteratedGradientL_apply]; exact map_zero (Wkp.iteratedGradientL 3)
        have hz : (ContinuousLinearMap.compLpL 2 (volume.restrict (Ioo 0 P.l₀)) (evalIG 3))
            (Wkp.iteratedGradient 3 (0 : Wkp volume (subInterval 0 P.l₀) 2 4)) = 0 := by
          rw [hg0]; exact ContinuousLinearMap.map_zero _
        rw [huL_eq, wkp4FourthDeriv_def, hz] at h1
        have h0' := (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 P.l))).filter_mono
          (ae_mono (Measure.restrict_mono (beam_sub_left_le P) le_rfl))
        filter_upwards [h1, h0',
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 P.l₀))] with x hx1 hx0 hx0L
        rw [hx1, hx0L, Pi.zero_apply, mul_zero, hx0, Pi.zero_apply]
      · have h1 := beamUndampedAccel_ae_right P him
        have hg0 : Wkp.iteratedGradient 3 (0 : Wkp volume (subInterval P.l₀ P.l) 2 4) = 0 := by
          rw [← Wkp.iteratedGradientL_apply]; exact map_zero (Wkp.iteratedGradientL 3)
        have hz : (ContinuousLinearMap.compLpL 2 (volume.restrict (Ioo P.l₀ P.l)) (evalIG 3))
            (Wkp.iteratedGradient 3 (0 : Wkp volume (subInterval P.l₀ P.l) 2 4)) = 0 := by
          rw [hg0]; exact ContinuousLinearMap.map_zero _
        rw [huR_eq, wkp4FourthDeriv_def, hz] at h1
        have h0' := (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 P.l))).filter_mono
          (ae_mono (Measure.restrict_mono (beam_sub_right_le P) le_rfl))
        filter_upwards [h1, h0',
          Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo P.l₀ P.l))] with x hx1 hx0 hx0R
        rw [hx1, hx0R, Pi.zero_apply, mul_zero, hx0, Pi.zero_apply]
    apply Subtype.ext
    rw [undampedBeamOp_apply]
    apply BeamAmbientSpace.ext
    · exact hvH_eq
    · dsimp only [P, ω₀] at hacc_eq ⊢
      rw [hacc_eq]
      exact (smul_zero _).symm
    · rfl
    · dsimp only [P, ω₀] at hjump_eq ⊢
      change (1 / repeatedEigenvalueBeamShaker.m) *
        (beamJump repeatedEigenvalueBeamShaker him - repeatedEigenvalueBeamShaker.kappa * 0) =
        Real.pi ^ 2 * 0
      rw [hjump_eq]; ring

private def eigenmode1U : BeamDeflection repeatedEigenvalueBeamShaker.l :=
  buildSmoothMode mode1Fn mode1Fn mode1Fn_contDiff mode1Fn_contDiff
    (by simp [mode1Fn]) (by simp [mode1Fn, mul_comm Real.pi 2]) rfl rfl

private lemma mode2_deriv1_eq : deriv mode2LeftFn 1 = deriv mode2RightFn 1 := by
  rw [mode2RightFn_def, deriv_comp_const_sub mode2LeftFn
    (mode2LeftFn_contDiff.differentiable (by norm_num))]
  norm_num [mode2LeftFn_deriv1]
  ring

private def eigenmode2U : BeamDeflection repeatedEigenvalueBeamShaker.l :=
  buildSmoothMode mode2LeftFn mode2RightFn mode2LeftFn_contDiff mode2RightFn_contDiff
    (by simp [mode2LeftFn]) (by simp [mode2RightFn, mode2LeftFn])
    (by simp [mode2RightFn]; norm_num) mode2_deriv1_eq

private def mode1ReState : BeamStateSpace repeatedEigenvalueBeamShaker :=
  ⟨⟨eigenmode1U, 0, 0, 0⟩, (mem_compatibilitySubmodule_iff repeatedEigenvalueBeamShaker _).mpr (by
    have h := buildSmoothMode_evalAt_one mode1Fn mode1Fn mode1Fn_contDiff mode1Fn_contDiff
      (by simp [mode1Fn]) (by simp [mode1Fn, mul_comm Real.pi 2]) rfl rfl
    simp only [mode1Fn_def, mul_one, Real.sin_pi] at h
    exact h.symm)⟩

private def mode1ImState : BeamStateSpace repeatedEigenvalueBeamShaker :=
  ⟨⟨0, (Real.pi ^ 2) • Wkp.value 2 eigenmode1U.toWkp, 0, 0⟩,
    (mem_compatibilitySubmodule_iff repeatedEigenvalueBeamShaker _).mpr
      (map_zero (BeamDeflection.evalAt repeatedEigenvalueBeamShaker.l_pos
        (ptl0Full repeatedEigenvalueBeamShaker))).symm⟩

private lemma mode1_real_system :
    let P := repeatedEigenvalueBeamShaker
    let ω₀ := Real.pi ^ 2
    ∃ (hre : mode1ReState ∈ beamDomain P) (him : mode1ImState ∈ beamDomain P),
      undampedBeamOp P ⟨mode1ReState, (undampedBeamOp_domain P).symm ▸ hre⟩ =
        -(ω₀ • mode1ImState) ∧
      undampedBeamOp P ⟨mode1ImState, (undampedBeamOp_domain P).symm ▸ him⟩ =
        ω₀ • mode1ReState := by
  have hs := smooth_eigenmode_real_system mode1Fn mode1Fn mode1Fn_contDiff mode1Fn_contDiff
    (by simp [mode1Fn]) (by simp [mode1Fn, mul_comm Real.pi 2]) rfl rfl
    (by simp [mode1Fn_deriv2]) (by simp [mode1Fn_deriv2, mul_comm Real.pi 2]) rfl
    mode1Fn_deriv4 mode1Fn_deriv4 (by simp [mode1Fn])
  simpa [mode1Fn, eigenmode1U, mode1ReState, mode1ImState] using hs

private lemma mode2_real_system :
    let P := repeatedEigenvalueBeamShaker
    let ω₀ := Real.pi ^ 2
    let ξ₂_re : BeamStateSpace P :=
      ⟨⟨eigenmode2U, 0, Real.sinh Real.pi, 0⟩, (mem_compatibilitySubmodule_iff P _).mpr (by
        have h := buildSmoothMode_evalAt_one mode2LeftFn mode2RightFn mode2LeftFn_contDiff
          mode2RightFn_contDiff (by simp [mode2LeftFn]) (by simp [mode2RightFn, mode2LeftFn])
          (by simp [mode2RightFn]; norm_num) mode2_deriv1_eq
        simp only [mode2LeftFn_def, mul_one, Real.sin_pi, mul_zero, add_zero] at h
        exact h.symm)⟩
    let ξ₂_im : BeamStateSpace P :=
      ⟨⟨0, ω₀ • Wkp.value 2 eigenmode2U.toWkp, 0, ω₀ * Real.sinh Real.pi⟩,
        (mem_compatibilitySubmodule_iff P _).mpr
          (map_zero (BeamDeflection.evalAt P.l_pos (ptl0Full P))).symm⟩
    ∃ (hre : ξ₂_re ∈ beamDomain P) (him : ξ₂_im ∈ beamDomain P),
      undampedBeamOp P ⟨ξ₂_re, (undampedBeamOp_domain P).symm ▸ hre⟩ = -(ω₀ • ξ₂_im) ∧
      undampedBeamOp P ⟨ξ₂_im, (undampedBeamOp_domain P).symm ▸ him⟩ = ω₀ • ξ₂_re := by
  have hjump2 : iteratedDeriv 3 mode2LeftFn 1 - iteratedDeriv 3 mode2RightFn 1 -
      repeatedEigenvalueBeamShaker.kappa * mode2LeftFn 1 =
      -((Real.pi ^ 2) ^ 2 * mode2LeftFn 1) := by
    have h3L : iteratedDeriv 3 mode2LeftFn 1 = 2 * Real.pi ^ 3 * Real.cosh Real.pi := by
      rw [mode2LeftFn_deriv3]
      simp only [mul_one, Real.cos_pi]
      ring
    have h3R : iteratedDeriv 3 mode2RightFn 1 = -(2 * Real.pi ^ 3 * Real.cosh Real.pi) := by
      rw [mode2RightFn_def, iteratedDeriv_comp_const_sub 3 mode2LeftFn
        (mode2LeftFn_contDiff.of_le (by norm_num))]
      norm_num [h3L]
    have hval1 : mode2LeftFn 1 = Real.sinh Real.pi := by simp [mode2LeftFn]
    have hsinh : Real.sinh Real.pi ≠ 0 := (Real.sinh_pos_iff.mpr Real.pi_pos).ne'
    change iteratedDeriv 3 mode2LeftFn 1 - iteratedDeriv 3 mode2RightFn 1 -
      repeatedEigenvalueKappa * mode2LeftFn 1 = -((Real.pi ^ 2) ^ 2 * mode2LeftFn 1)
    rw [repeatedEigenvalueKappa, h3L, h3R, hval1]
    field_simp [hsinh]
    ring
  have hs := smooth_eigenmode_real_system mode2LeftFn mode2RightFn mode2LeftFn_contDiff
    mode2RightFn_contDiff (by simp [mode2LeftFn]) (by simp [mode2RightFn, mode2LeftFn])
    (by simp [mode2RightFn]; norm_num) mode2_deriv1_eq
    (by simp [mode2LeftFn_deriv2])
    (by
      rw [mode2RightFn_def, iteratedDeriv_comp_const_sub 2 mode2LeftFn
        (mode2LeftFn_contDiff.of_le (by norm_num))]
      norm_num [mode2LeftFn_deriv2])
    (by
      rw [mode2RightFn_def, iteratedDeriv_comp_const_sub 2 mode2LeftFn
        (mode2LeftFn_contDiff.of_le (by norm_num))]
      norm_num)
    mode2LeftFn_deriv4
    (fun x ↦ by
      rw [mode2RightFn_def, iteratedDeriv_comp_const_sub 4 mode2LeftFn mode2LeftFn_contDiff,
        mode2LeftFn_deriv4]
      ring)
    hjump2
  simpa [mode2LeftFn, eigenmode2U] using hs

private lemma eigenmode1U_ne_zero : eigenmode1U ≠ 0 := by
  intro h0
  let P := repeatedEigenvalueBeamShaker
  have h12_l : (1 / 2 : ℝ) ∈ Icc 0 P.l := ⟨by norm_num, by change (1 / 2 : ℝ) ≤ 2; norm_num⟩
  have h12_l0 : (1 / 2 : ℝ) ∈ Icc 0 P.l₀ := ⟨by norm_num, by change (1 / 2 : ℝ) ≤ 1; norm_num⟩
  have hev : eigenmode1U.contRep P.l_pos ⟨1 / 2, h12_l⟩ = 0 := by
    have h := congrArg (fun u : BeamDeflection P.l ↦ u.evalAt P.l_pos ⟨1 / 2, h12_l⟩) h0
    rw [BeamDeflection.evalAt_apply, map_zero] at h
    exact h
  have h1 := intervalRepresentativeL_restrictL_eq P P.l₀_pos le_rfl P.l₀_lt_l.le eigenmode1U
    ⟨1 / 2, h12_l0⟩
  let uL := polyWkp4 0 1 zero_lt_one mode1Fn mode1Fn_contDiff
  let uR := polyWkp4 1 2 one_lt_two mode1Fn mode1Fn_contDiff
  have hae : (W1p.value (W1p.restrictL (beam_sub_left_le P)
      (Wkp.lowerOrder 1 eigenmode1U.toWkp)) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] mode1Fn := by
    have hr := W1p.value_restrictL_ae (beam_sub_left_le P) (Wkp.lowerOrder 1 eigenmode1U.toWkp)
    have hl_ae : (Wkp.value 4 uL : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        Wkp.value 2 eigenmode1U.toWkp :=
      glueBeamDeflection_left_ae P uL uR _ _ _ _
    have hq_ae := polyWkp4_value_ae 0 1 zero_lt_one mode1Fn mode1Fn_contDiff
    filter_upwards [hr, hl_ae, hq_ae] with x hrx hlx hqx
    rw [hrx, Wkp.value_lowerOrder_one, ← hlx, hqx]
  have h2 := intervalRepresentativeL_eq_of_continuousOn 0 1 P.l₀_pos
    mode1Fn_contDiff.continuous.continuousOn hae ⟨1 / 2, h12_l0⟩
  have hval : mode1Fn (1 / 2) = 0 := h2.symm.trans (h1.trans hev)
  simp only [mode1Fn_def, mul_one_div, Real.sin_pi_div_two] at hval
  norm_num at hval

private lemma actuator_integral_mode1_eq_zero :
    ∫ x in Ioo 0 repeatedEigenvalueBeamShaker.l,
      repeatedEigenvalueBeamShaker.secondDeriv 0 x * mode1Fn x = 0 := by
  let P := repeatedEigenvalueBeamShaker
  have hcont : Continuous (fun x : ℝ ↦ P.secondDeriv 0 x * mode1Fn x) := by
    have hp : ContDiff ℝ 2 (P.psi 0) :=
      ((repeatedBump.contDiff.sub (repeatedBump.contDiff.comp
        (contDiff_const.sub contDiff_id))).of_le (WithTop.coe_le_coe.mpr le_top))
    exact (hp.continuous_iteratedDeriv 2 le_rfl).mul mode1Fn_contDiff.continuous
  have hsplit : ∫ x in Ioo (0 : ℝ) 2, P.secondDeriv 0 x * mode1Fn x =
      (∫ x in (0 : ℝ)..1, P.secondDeriv 0 x * mode1Fn x) +
        ∫ x in (1 : ℝ)..2, P.secondDeriv 0 x * mode1Fn x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 1) (hcont.intervalIntegrable 1 2)).symm
  have h01 : ∫ x in (0 : ℝ)..1, P.secondDeriv 0 x * mode1Fn x = 0 := by
    have hsymm : ∀ x : ℝ, P.secondDeriv 0 (1 - x) * mode1Fn (1 - x) =
        -(P.secondDeriv 0 x * mode1Fn x) := by
      intro x
      have hpsi_sym : (fun t : ℝ ↦ P.psi 0 (1 - t)) = fun t : ℝ ↦ -P.psi 0 t := by
        ext t
        change repeatedBump (1 - t) - repeatedBump (1 - (1 - t)) =
          -(repeatedBump t - repeatedBump (1 - t))
        ring_nf
      have h2_sym : P.secondDeriv 0 (1 - x) = -P.secondDeriv 0 x := by
        rw [BeamShaker.secondDeriv_def]
        have hcomp := iteratedDeriv_comp_const_sub 2 (P.psi 0)
          ((repeatedBump.contDiff.sub (repeatedBump.contDiff.comp
            (contDiff_const.sub contDiff_id))).of_le (WithTop.coe_le_coe.mpr le_top)) 1 x
        rw [hpsi_sym] at hcomp
        have hneg : iteratedDeriv 2 (fun t : ℝ ↦ -P.psi 0 t) x = -iteratedDeriv 2 (P.psi 0) x := by
          have hd1 : deriv (fun t : ℝ ↦ -P.psi 0 t) = fun t ↦ -deriv (P.psi 0) t := by
            ext t; exact deriv.neg
          rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd1]
          have hd2 : deriv (fun t : ℝ ↦ -deriv (P.psi 0) t) x = -deriv (deriv (P.psi 0)) x :=
            deriv.neg
          rw [hd2, ← iteratedDeriv_one, ← iteratedDeriv_succ']
        rw [hneg] at hcomp
        linarith
      have hsin_sym : mode1Fn (1 - x) = mode1Fn x := by
        simp only [mode1Fn_def, mul_sub, mul_one, Real.sin_pi_sub]
      rw [h2_sym, hsin_sym]
      ring
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun x ↦ P.secondDeriv 0 x * mode1Fn x) (1 : ℝ) (a := 0) (b := 1)
    norm_num at hcomp
    have hneg : (∫ x in (0 : ℝ)..1, P.secondDeriv 0 (1 - x) * mode1Fn (1 - x)) =
        -(∫ x in (0 : ℝ)..1, P.secondDeriv 0 x * mode1Fn x) := by
      simp_rw [hsymm]
      exact intervalIntegral.integral_neg
    linarith
  have h12 : ∫ x in (1 : ℝ)..2, P.secondDeriv 0 x * mode1Fn x = 0 := by
    have hzero : EqOn (fun x ↦ P.secondDeriv 0 x * mode1Fn x) 0 (uIcc 1 2) := by
      intro x hx
      rw [uIcc_of_le one_le_two] at hx
      have hx1 : x ∉ Metric.closedBall (1 / 4 : ℝ) repeatedBump.rOut := by
        simp only [repeatedBump, Metric.mem_closedBall, Real.dist_eq, not_le]
        rw [abs_of_pos (by linarith [hx.1])]
        linarith [hx.1]
      have hx2 : 1 - x ∉ Metric.closedBall (1 / 4 : ℝ) repeatedBump.rOut := by
        simp only [repeatedBump, Metric.mem_closedBall, Real.dist_eq, not_le]
        rw [abs_of_neg (by linarith [hx.1])]
        linarith [hx.1]
      rw [← repeatedBump.tsupport_eq] at hx1 hx2
      have ev1 : (fun t : ℝ ↦ repeatedBump t) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hx1
      have ev2 : (fun t : ℝ ↦ repeatedBump (1 - t)) =ᶠ[𝓝 x] 0 := by
        have hcont : ContinuousAt (fun t : ℝ ↦ 1 - t) x :=
          (continuous_const.sub continuous_id).continuousAt
        exact hcont.tendsto.eventually (notMem_tsupport_iff_eventuallyEq.mp hx2)
      have evpsi : P.psi 0 =ᶠ[𝓝 x] 0 := by
        filter_upwards [ev1, ev2] with t ht1 ht2
        change repeatedBump t - repeatedBump (1 - t) = 0
        simp [ht1, ht2]
      have h2x : P.secondDeriv 0 x = 0 := by
        rw [BeamShaker.secondDeriv_def, evpsi.iteratedDeriv_eq 2]
        simp
      simp [h2x]
    rw [intervalIntegral.integral_congr hzero]
    simp
  change ∫ x in Ioo (0 : ℝ) 2, P.secondDeriv 0 x * mode1Fn x = 0
  rw [hsplit, h01, h12, add_zero]

/-- **Erratum 3a (`Asymptotic.tex`, Theorem 2, ``, lines 477–479):** For
`P = repeatedEigenvalueBeamShaker`, there exist two `ℂ`-linearly independent eigenvectors `z_a`
and `z_b` in `BeamStateComplex P` sharing the **same** repeated eigenvalue
`λ = i π²` (`A (Re z) = -π² Im z`, `A (Im z) = π² Re z`) such that **both** satisfy the modal
observability condition `v(l₀) ≠ 0` (encoded in `D(A)` via `q_im ≠ 0`). -/
theorem repeatedEigenvalue_two_observable_eigenvectors :
    let P := repeatedEigenvalueBeamShaker
    let ω₀ := Real.pi ^ 2
    ∃ z_a z_b : BeamStateComplex P,
      LinearIndependent ℂ ![z_a, z_b] ∧
      ∃ (ha_re : z_a.ofLp.re ∈ beamDomain P) (ha_im : z_a.ofLp.im ∈ beamDomain P)
        (hb_re : z_b.ofLp.re ∈ beamDomain P) (hb_im : z_b.ofLp.im ∈ beamDomain P),
        undampedBeamOp P ⟨z_a.ofLp.re, (undampedBeamOp_domain P).symm ▸ ha_re⟩ =
          -(ω₀ • z_a.ofLp.im) ∧
        undampedBeamOp P ⟨z_a.ofLp.im, (undampedBeamOp_domain P).symm ▸ ha_im⟩ =
          ω₀ • z_a.ofLp.re ∧
        undampedBeamOp P ⟨z_b.ofLp.re, (undampedBeamOp_domain P).symm ▸ hb_re⟩ =
          -(ω₀ • z_b.ofLp.im) ∧
        undampedBeamOp P ⟨z_b.ofLp.im, (undampedBeamOp_domain P).symm ▸ hb_im⟩ =
          ω₀ • z_b.ofLp.re ∧
        (z_a.ofLp.im).1.q ≠ 0 ∧ (z_b.ofLp.im).1.q ≠ 0 := by
  let P := repeatedEigenvalueBeamShaker
  let ω₀ := Real.pi ^ 2
  let ξ₁_re : BeamStateSpace P := mode1ReState
  let ξ₁_im : BeamStateSpace P := mode1ImState
  let ξ₂_re : BeamStateSpace P :=
    ⟨⟨eigenmode2U, 0, Real.sinh Real.pi, 0⟩, (mem_compatibilitySubmodule_iff P _).mpr (by
      have h := buildSmoothMode_evalAt_one mode2LeftFn mode2RightFn mode2LeftFn_contDiff
        mode2RightFn_contDiff (by simp [mode2LeftFn]) (by simp [mode2RightFn, mode2LeftFn])
        (by simp [mode2RightFn]; norm_num) mode2_deriv1_eq
      simp only [mode2LeftFn_def, mul_one, Real.sin_pi, mul_zero, add_zero] at h
      exact h.symm)⟩
  let ξ₂_im : BeamStateSpace P :=
    ⟨⟨0, ω₀ • Wkp.value 2 eigenmode2U.toWkp, 0, ω₀ * Real.sinh Real.pi⟩,
      (mem_compatibilitySubmodule_iff P _).mpr
        (map_zero (BeamDeflection.evalAt P.l_pos (ptl0Full P))).symm⟩
  obtain ⟨h1re, h1im, hop1_re, hop1_im⟩ := mode1_real_system
  obtain ⟨h2re, h2im, hop2_re, hop2_im⟩ := mode2_real_system
  let z₁ : BeamStateComplex P := WithLp.toLp 2 ⟨ξ₁_re, ξ₁_im⟩
  let z₂ : BeamStateComplex P := WithLp.toLp 2 ⟨ξ₂_re, ξ₂_im⟩
  let z_a : BeamStateComplex P := z₂ + z₁
  let z_b : BeamStateComplex P := z₂ - z₁
  have ha_re : z_a.ofLp.re ∈ beamDomain P := (beamDomain P).add_mem h2re h1re
  have ha_im : z_a.ofLp.im ∈ beamDomain P := (beamDomain P).add_mem h2im h1im
  have hb_re : z_b.ofLp.re ∈ beamDomain P := (beamDomain P).sub_mem h2re h1re
  have hb_im : z_b.ofLp.im ∈ beamDomain P := (beamDomain P).sub_mem h2im h1im
  have heig_a_re : undampedBeamOp P ⟨z_a.ofLp.re, (undampedBeamOp_domain P).symm ▸ ha_re⟩ =
      -(ω₀ • z_a.ofLp.im) := by
    have hsub : (⟨z_a.ofLp.re, (undampedBeamOp_domain P).symm ▸ ha_re⟩ :
        (undampedBeamOp P).domain) =
        ⟨ξ₂_re, (undampedBeamOp_domain P).symm ▸ h2re⟩ +
          ⟨ξ₁_re, (undampedBeamOp_domain P).symm ▸ h1re⟩ := Subtype.ext rfl
    rw [hsub, (undampedBeamOp P).map_add, hop2_re, hop1_re]
    change -(ω₀ • ξ₂_im) + -(ω₀ • ξ₁_im) = -(ω₀ • (ξ₂_im + ξ₁_im))
    rw [smul_add, neg_add]
  have heig_a_im : undampedBeamOp P ⟨z_a.ofLp.im, (undampedBeamOp_domain P).symm ▸ ha_im⟩ =
      ω₀ • z_a.ofLp.re := by
    have hsub : (⟨z_a.ofLp.im, (undampedBeamOp_domain P).symm ▸ ha_im⟩ :
        (undampedBeamOp P).domain) =
        ⟨ξ₂_im, (undampedBeamOp_domain P).symm ▸ h2im⟩ +
          ⟨ξ₁_im, (undampedBeamOp_domain P).symm ▸ h1im⟩ := Subtype.ext rfl
    rw [hsub, (undampedBeamOp P).map_add, hop2_im, hop1_im]
    change ω₀ • ξ₂_re + ω₀ • ξ₁_re = ω₀ • (ξ₂_re + ξ₁_re)
    rw [smul_add]
  have heig_b_re : undampedBeamOp P ⟨z_b.ofLp.re, (undampedBeamOp_domain P).symm ▸ hb_re⟩ =
      -(ω₀ • z_b.ofLp.im) := by
    have hsub : (⟨z_b.ofLp.re, (undampedBeamOp_domain P).symm ▸ hb_re⟩ :
        (undampedBeamOp P).domain) =
        ⟨ξ₂_re, (undampedBeamOp_domain P).symm ▸ h2re⟩ -
          ⟨ξ₁_re, (undampedBeamOp_domain P).symm ▸ h1re⟩ := Subtype.ext rfl
    rw [hsub, (undampedBeamOp P).map_sub, hop2_re, hop1_re]
    change -(ω₀ • ξ₂_im) - -(ω₀ • ξ₁_im) = -(ω₀ • (ξ₂_im - ξ₁_im))
    rw [smul_sub, neg_sub, sub_neg_eq_add]
    abel
  have heig_b_im : undampedBeamOp P ⟨z_b.ofLp.im, (undampedBeamOp_domain P).symm ▸ hb_im⟩ =
      ω₀ • z_b.ofLp.re := by
    have hsub : (⟨z_b.ofLp.im, (undampedBeamOp_domain P).symm ▸ hb_im⟩ :
        (undampedBeamOp P).domain) =
        ⟨ξ₂_im, (undampedBeamOp_domain P).symm ▸ h2im⟩ -
          ⟨ξ₁_im, (undampedBeamOp_domain P).symm ▸ h1im⟩ := Subtype.ext rfl
    rw [hsub, (undampedBeamOp P).map_sub, hop2_im, hop1_im]
    change ω₀ • ξ₂_re - ω₀ • ξ₁_re = ω₀ • (ξ₂_re - ξ₁_re)
    rw [smul_sub]
  have hq_val : ω₀ * Real.sinh Real.pi ≠ 0 := by
    dsimp only [ω₀]
    exact mul_ne_zero (pow_ne_zero 2 Real.pi_ne_zero) (Real.sinh_pos_iff.mpr Real.pi_pos).ne'
  have hqa : (z_a.ofLp.im).1.q ≠ 0 := by
    change ω₀ * Real.sinh Real.pi + 0 ≠ 0
    simpa using hq_val
  have hqb : (z_b.ofLp.im).1.q ≠ 0 := by
    change ω₀ * Real.sinh Real.pi - 0 ≠ 0
    simpa using hq_val
  have hlin : LinearIndependent ℂ ![z_a, z_b] := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
    have hre_q := congrArg (fun w : BeamStateComplex P ↦ (w.ofLp.re).1.q) hsum
    have him_q := congrArg (fun w : BeamStateComplex P ↦ (w.ofLp.im).1.q) hsum
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
      TauCeti.Complexification.add_re, TauCeti.Complexification.smul_re,
      TauCeti.Complexification.smul_re] at hre_q
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul,
      TauCeti.Complexification.add_im, TauCeti.Complexification.smul_im,
      TauCeti.Complexification.smul_im] at him_q
    have hqa_re : (z_a.ofLp.re).1.q = 0 := by change (0 : ℝ) + 0 = 0; ring
    have hqb_re : (z_b.ofLp.re).1.q = 0 := by change (0 : ℝ) - 0 = 0; ring
    have hqa_im : (z_a.ofLp.im).1.q = ω₀ * Real.sinh Real.pi := by
      change ω₀ * Real.sinh Real.pi + 0 = _; ring
    have hqb_im : (z_b.ofLp.im).1.q = ω₀ * Real.sinh Real.pi := by
      change ω₀ * Real.sinh Real.pi - 0 = _; ring
    change (c 0).re * (z_a.ofLp.re).1.q - (c 0).im * (z_a.ofLp.im).1.q +
      ((c 1).re * (z_b.ofLp.re).1.q - (c 1).im * (z_b.ofLp.im).1.q) = 0 at hre_q
    change (c 0).im * (z_a.ofLp.re).1.q + (c 0).re * (z_a.ofLp.im).1.q +
      ((c 1).im * (z_b.ofLp.re).1.q + (c 1).re * (z_b.ofLp.im).1.q) = 0 at him_q
    rw [hqa_re, hqb_re, hqa_im, hqb_im] at hre_q him_q
    simp only [mul_zero, zero_sub, zero_add] at hre_q him_q
    have hc_im : (c 0).im + (c 1).im = 0 := by
      have h1 : -(((c 0).im + (c 1).im) * (ω₀ * Real.sinh Real.pi)) = 0 := by linarith
      exact (mul_eq_zero.mp (neg_eq_zero.mp h1)).resolve_right hq_val
    have hc_re : (c 0).re + (c 1).re = 0 := by
      have h1 : ((c 0).re + (c 1).re) * (ω₀ * Real.sinh Real.pi) = 0 := by linarith
      exact (mul_eq_zero.mp h1).resolve_right hq_val
    have hc1 : c 1 = -c 0 := by
      apply Complex.ext
      · simp; linarith
      · simp; linarith
    rw [hc1, neg_smul, ← sub_eq_add_neg, ← smul_sub] at hsum
    have hdiff : z_a - z_b = (2 : ℂ) • z₁ := by
      dsimp only [z_a, z_b]
      rw [two_smul]
      abel
    rw [hdiff, smul_smul] at hsum
    have hz₁_ne : z₁ ≠ 0 := by
      intro hz0
      have hre0 : ξ₁_re = 0 := congrArg (fun w : BeamStateComplex P ↦ w.ofLp.re) hz0
      exact eigenmode1U_ne_zero (congrArg (fun x : BeamStateSpace P ↦ x.1.u) hre0)
    have hcoeff0 : c 0 * 2 = 0 := (smul_eq_zero.mp hsum).resolve_right hz₁_ne
    have hc0_zero : c 0 = 0 := (mul_eq_zero.mp hcoeff0).resolve_right (by norm_num)
    intro i
    fin_cases i
    · exact hc0_zero
    · simp [hc1, hc0_zero]
  exact ⟨z_a, z_b, hlin, ha_re, ha_im, hb_re, hb_im, heig_a_re, heig_a_im, heig_b_re, heig_b_im,
    hqa, hqb⟩

/-- **Erratum 3b (`Asymptotic.tex`, Theorem 2, ``, lines 477–479):** For
`P = repeatedEigenvalueBeamShaker`, the nonzero real state `ξ₀ = (u₁, 0, 0, 0) ∈ beamDomain P`
generates a purely periodic closed-loop trajectory
`\tilde{S}(t) ξ₀ = cos(π² t) ξ₀ + (π²)⁻¹ sin(π² t) A ξ₀` for all `t ≥ 0`, so the closed-loop
`C₀`-semigroup `dampedBeamSemigroup P` is **not** strongly stable. -/
theorem repeatedEigenvalue_not_stronglyStable :
    let P := repeatedEigenvalueBeamShaker
    let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
    ∃ (ξ₀ : BeamStateSpace P) (hξ₀ : ξ₀ ∈ beamDomain P),
      ξ₀ ≠ 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        S.realOperator t ξ₀ =
          Real.cos (Real.pi ^ 2 * t) • ξ₀ +
            ((Real.pi ^ 2)⁻¹ * Real.sin (Real.pi ^ 2 * t)) •
              undampedBeamOp P ⟨ξ₀, (undampedBeamOp_domain P).symm ▸ hξ₀⟩) ∧
      ¬ S.IsStronglyStable := by
  let P := repeatedEigenvalueBeamShaker
  let S := (dampedBeamSemigroup P).toStronglyContinuousSemigroup
  let ω₀ := Real.pi ^ 2
  let ξ₀ : BeamStateSpace P := mode1ReState
  let η₀ : BeamStateSpace P := mode1ImState
  obtain ⟨hξ₀, hη₀, hop_re, hop_im⟩ := mode1_real_system
  have hξ₀_ne : ξ₀ ≠ 0 := fun h0 ↦
    eigenmode1U_ne_zero (congrArg (fun x : BeamStateSpace P ↦ x.1.u) h0)
  have hK_re : beamFeedbackCLM P ξ₀ = 0 := by
    apply Subtype.ext
    apply BeamAmbientSpace.ext
    · exact beamFeedbackCLM_apply_u P ξ₀
    · rw [beamFeedbackCLM_apply_v, Finset.sum_eq_single 0]
      · have hv0 : ξ₀.1.v = 0 := rfl
        rw [hv0]
        have hint0 : ∫ x in Ioo 0 P.l, P.secondDeriv 0 x * (0 : L2Interval P.l) x = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 P.l))] with x hx
          rw [hx, Pi.zero_apply, mul_zero]
        rw [hint0, mul_zero, zero_smul]
        rfl
      · intro j _ hj
        exact False.elim (hj (Fin.eq_zero j))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
    · exact (beamFeedbackCLM_apply_p P ξ₀).trans rfl
    · rw [beamFeedbackCLM_apply_q]
      simp [ξ₀, mode1ReState]
  have hK_im : beamFeedbackCLM P η₀ = 0 := by
    apply Subtype.ext
    apply BeamAmbientSpace.ext
    · exact beamFeedbackCLM_apply_u P η₀
    · rw [beamFeedbackCLM_apply_v, Finset.sum_eq_single 0]
      · have hint : ∫ x in Ioo 0 P.l, P.secondDeriv 0 x * η₀.1.v x = 0 := by
          let uL := polyWkp4 0 1 zero_lt_one mode1Fn mode1Fn_contDiff
          let uR := polyWkp4 1 2 one_lt_two mode1Fn mode1Fn_contDiff
          have hae_val : (Wkp.value 2 eigenmode1U.toWkp : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
              mode1Fn := by
            refine ae_restrict_Ioo_of_split P ?_ ?_
            · exact (glueBeamDeflection_left_ae P uL uR _ _ _ _).symm.trans
                (polyWkp4_value_ae 0 1 zero_lt_one mode1Fn mode1Fn_contDiff)
            · exact (glueBeamDeflection_right_ae P uL uR _ _ _ _).symm.trans
                (polyWkp4_value_ae 1 2 one_lt_two mode1Fn mode1Fn_contDiff)
          have hae_v : (η₀.1.v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 P.l)]
              fun x ↦ ω₀ * mode1Fn x := by
            filter_upwards [Lp.coeFn_smul ω₀ (Wkp.value 2 eigenmode1U.toWkp), hae_val] with x hs hv
            change (ω₀ • Wkp.value 2 eigenmode1U.toWkp : L2Interval P.l) x = _
            rw [hs, Pi.smul_apply, smul_eq_mul, hv]
          have hcongr : ∫ x in Ioo 0 P.l, P.secondDeriv 0 x * η₀.1.v x =
              ∫ x in Ioo 0 P.l, ω₀ * (P.secondDeriv 0 x * mode1Fn x) := by
            refine integral_congr_ae ?_
            filter_upwards [hae_v] with x hx
            rw [hx]
            ring
          rw [hcongr, MeasureTheory.integral_const_mul, actuator_integral_mode1_eq_zero, mul_zero]
        rw [hint, mul_zero, zero_smul]
        exact rfl
      · intro j _ hj
        exact False.elim (hj (Fin.eq_zero j))
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
    · exact (beamFeedbackCLM_apply_p P η₀).trans rfl
    · rw [beamFeedbackCLM_apply_q]
      simp [η₀, mode1ImState]
  have hd_re : dampedBeamOp P ⟨ξ₀, (dampedBeamOp_domain P).symm ▸ hξ₀⟩ = -(ω₀ • η₀) := by
    rw [dampedBeamOp_apply, hK_re, zero_add]
    exact hop_re
  have hd_im : dampedBeamOp P ⟨η₀, (dampedBeamOp_domain P).symm ▸ hη₀⟩ = ω₀ • ξ₀ := by
    rw [dampedBeamOp_apply, hK_im, zero_add]
    exact hop_im
  let γ : ℝ → BeamStateSpace P := fun t ↦ Real.cos (ω₀ * t) • ξ₀ - Real.sin (ω₀ * t) • η₀
  have hγ_dom : ∀ t : ℝ, γ t ∈ beamDomain P := fun t ↦
    (beamDomain P).sub_mem ((beamDomain P).smul_mem _ hξ₀) ((beamDomain P).smul_mem _ hη₀)
  have hγ_op : ∀ t : ℝ,
      dampedBeamOp P ⟨γ t, (dampedBeamOp_domain P).symm ▸ hγ_dom t⟩ =
        (-ω₀ * Real.sin (ω₀ * t)) • ξ₀ - (ω₀ * Real.cos (ω₀ * t)) • η₀ := by
    intro t
    have hsub : (⟨γ t, (dampedBeamOp_domain P).symm ▸ hγ_dom t⟩ : (dampedBeamOp P).domain) =
        Real.cos (ω₀ * t) • ⟨ξ₀, (dampedBeamOp_domain P).symm ▸ hξ₀⟩ -
          Real.sin (ω₀ * t) • ⟨η₀, (dampedBeamOp_domain P).symm ▸ hη₀⟩ := Subtype.ext rfl
    rw [hsub, (dampedBeamOp P).map_sub, (dampedBeamOp P).map_smul, (dampedBeamOp P).map_smul,
      hd_re, hd_im]
    module
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ
      ((-ω₀ * Real.sin (ω₀ * t)) • ξ₀ - (ω₀ * Real.cos (ω₀ * t)) • η₀) t := by
    intro t
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (ω₀ * s)) (-ω₀ * Real.sin (ω₀ * t)) t := by
      have h1 := ((hasDerivAt_id t).const_mul ω₀).cos
      convert h1 using 1
      · ext s; simp
      · simp; ring
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω₀ * s)) (ω₀ * Real.cos (ω₀ * t)) t := by
      have h1 := ((hasDerivAt_id t).const_mul ω₀).sin
      convert h1 using 1
      · ext s; simp
      · simp; ring
    exact (hcos.smul_const ξ₀).sub (hsin.smul_const η₀)
  have hsol : TauCeti.Semigroups.IsClassicalSolution S.generator ξ₀ γ := by
    rw [TauCeti.Semigroups.isClassicalSolution_iff]
    refine ⟨by simp [γ],
      fun t : ℝ ↦ (-ω₀ * Real.sin (ω₀ * t)) • ξ₀ - (ω₀ * Real.cos (ω₀ * t)) • η₀, ?_,
      fun t _ ↦ ?_⟩
    · fun_prop
    · have hmem : γ t ∈ S.generator.domain := by
        dsimp only [S]
        rw [dampedBeamSemigroup_generator, dampedBeamOp_domain]
        exact hγ_dom t
      refine ⟨hmem, (hγ_deriv t).hasDerivWithinAt, ?_⟩
      have heq_gen : S.generator ⟨γ t, hmem⟩ =
          dampedBeamOp P ⟨γ t, (dampedBeamOp_domain P).symm ▸ hγ_dom t⟩ := by
        revert hmem; rw [dampedBeamSemigroup_generator]; intro _; rfl
      rw [heq_gen, hγ_op t]
  have hω_ne : ω₀ ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have horbit : ∀ t : ℝ, 0 ≤ t →
      S.realOperator t ξ₀ =
        Real.cos (ω₀ * t) • ξ₀ +
          (ω₀⁻¹ * Real.sin (ω₀ * t)) •
            undampedBeamOp P ⟨ξ₀, (undampedBeamOp_domain P).symm ▸ hξ₀⟩ := by
    intro t ht
    rw [← hsol.eq_realOperator ht]
    dsimp only [γ, ω₀]
    rw [hop_re]
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
    have hcoeff : -Real.sin (Real.pi ^ 2 * t) =
        ((Real.pi ^ 2)⁻¹ * Real.sin (Real.pi ^ 2 * t)) * -(Real.pi ^ 2) := by
      field_simp [hpi2]
    rw [sub_eq_add_neg, ← neg_smul, hcoeff, mul_smul]
    dsimp only [η₀, ω₀]
    rw [neg_smul]
  refine ⟨ξ₀, hξ₀, hξ₀_ne, horbit, fun hstab ↦ ?_⟩
  have htend0 := hstab ξ₀
  let seq : ℕ → ℝ := fun n ↦ (2 * (n : ℝ)) / Real.pi
  have hseq_top : Tendsto seq atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const
      Real.pi_pos
  have hcomp : Tendsto (fun n : ℕ ↦ S.realOperator (seq n) ξ₀) atTop (𝓝 0) :=
    htend0.comp hseq_top
  have hconst : (fun n : ℕ ↦ S.realOperator (seq n) ξ₀) = fun _ : ℕ ↦ ξ₀ := by
    funext n
    have hnonneg : 0 ≤ seq n := by dsimp only [seq]; positivity
    rw [← hsol.eq_realOperator hnonneg]
    dsimp only [γ, seq, ω₀]
    have harg : Real.pi ^ 2 * (2 * (n : ℝ) / Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      push_cast
      field_simp [hpi]
    rw [harg, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    simp
  rw [hconst] at hcomp
  exact hξ₀_ne (tendsto_nhds_unique hcomp (tendsto_const_nhds (x := ξ₀))).symm

end RepeatedEigenvalueCounterexample

/-! ### Proof-Body Formula Discrepancies (`Asymptotic.tex`, Lemma 1, Lines 281–289) -/

section MatrixFormulaDiscrepancy

/-- Literal `4 × 4` matrix `K` printed in `Asymptotic.tex` (`lines 281–286`), whose row 3 reads
`(0, 1, 0, l - l₀)` instead of `(0, l₀, 0, l - l₀)`. -/
def paperPrintedInterfaceMatrix {k : ℕ} (P : BeamShaker k) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ match i with
    | 0 => ![P.l₀, P.l₀ ^ 3, P.l - P.l₀, (P.l - P.l₀) ^ 3] j
    | 1 => ![1, 3 * P.l₀ ^ 2, -1, -3 * (P.l - P.l₀) ^ 2] j
    | 2 => ![0, 1, 0, P.l - P.l₀] j
    | 3 => ![-P.kappa * P.l₀, 6 * P.E * P.I - P.kappa * P.l₀ ^ 3, 0, -6 * P.E * P.I] j

/-- Determinant formula reported in `Asymptotic.tex` (`line 289`). -/
def paperPrintedDetFormula {k : ℕ} (P : BeamShaker k) : ℝ :=
  -P.E * P.I * P.l * (P.l - P.l₀ + 1) - (P.kappa / 3) * P.l₀ * (P.l - P.l₀) ^ 2 *
    (P.l - P.l₀ + P.l₀ ^ 2)

/-- On the concrete witness `unitBeamShaker` (`l = 1, l₀ = 1/2, E = I = ϰ = 1`), the printed
matrix `K` from `Asymptotic.tex` (lines 281–289) disagrees with `interfaceMatrix` in entry `(2, 1)`,
its true determinant disagrees with both `paperPrintedDetFormula` and `det (interfaceMatrix _)`,
and row 3 of `K` fails the `u''(l₀-) = u''(l₀+)` equation `B₂ · (6 l₀) = B₄ · (6 (l - l₀))`
whenever `B₂ ≠ 0`. -/
theorem unitBeamShaker_printedMatrix_discrepancy :
    let P := unitBeamShaker
    paperPrintedInterfaceMatrix P 2 1 ≠ interfaceMatrix P 2 1 ∧
    (paperPrintedInterfaceMatrix P).det ≠ paperPrintedDetFormula P ∧
    (paperPrintedInterfaceMatrix P).det ≠ (interfaceMatrix P).det ∧
    ∀ B₂ B₄ : ℝ, B₂ ≠ 0 →
      B₂ * 1 + B₄ * (P.l - P.l₀) = 0 →
        B₂ * (6 * P.l₀) ≠ B₄ * (6 * (P.l - P.l₀)) := by
  intro P
  have hentry : paperPrintedInterfaceMatrix P 2 1 ≠ interfaceMatrix P 2 1 := by
    rw [paperPrintedInterfaceMatrix, interfaceMatrix_def, Matrix.of_apply, Matrix.of_apply]
    simp [P]
  have hdet_printed : (paperPrintedInterfaceMatrix P).det = -147 / 16 := by
    rw [paperPrintedInterfaceMatrix, Matrix.det_fin_four]
    dsimp only [P]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      unitBeamShaker_l, unitBeamShaker_l0, unitBeamShaker_E, unitBeamShaker_I,
      unitBeamShaker_kappa]
    norm_num
  have hdet_formula : paperPrintedDetFormula P = -49 / 32 := by
    rw [paperPrintedDetFormula]
    dsimp only [P]
    simp only [unitBeamShaker_l, unitBeamShaker_l0, unitBeamShaker_E, unitBeamShaker_I,
      unitBeamShaker_kappa]
    norm_num
  have hdet_exact : (interfaceMatrix P).det = -49 / 8 := by
    rw [det_interfaceMatrix]
    dsimp only [P]
    simp only [unitBeamShaker_l, unitBeamShaker_l0, unitBeamShaker_E, unitBeamShaker_I,
      unitBeamShaker_kappa]
    norm_num
  refine ⟨hentry, ?_, ?_, fun B₂ B₄ hB₂ hrow3 ↦ ?_⟩
  · rw [hdet_printed, hdet_formula]; norm_num
  · rw [hdet_printed, hdet_exact]; norm_num
  · dsimp only [P] at hrow3 ⊢
    simp only [unitBeamShaker_l, unitBeamShaker_l0] at hrow3 ⊢
    intro heq
    have hB4 : B₄ = -2 * B₂ := by linarith
    rw [hB4] at heq
    apply hB₂
    linarith

end MatrixFormulaDiscrepancy

end

end Papers.arxiv_2105_08439

end
