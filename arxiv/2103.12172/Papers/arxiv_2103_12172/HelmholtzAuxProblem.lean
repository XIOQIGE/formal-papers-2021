module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan North, Semyon Tsynkov, Eli Turkel,
   "Non-iterative domain decomposition for the Helmholtz equation using the method of difference
   potentials", arXiv:2103.12172 (v1), https://arxiv.org/abs/2103.12172. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_12172.TransmissionFoundations

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.ODE.SecondOrder

/-!
# Lions Modal Convergence, Després Complex Robin Subproblems, and MDP Auxiliary Problem

This module formalizes:
1. Exact Fourier sine mode contraction `ρ = (p - μ coth(μ L)) / (p + μ coth(μ L))` and geometric
   convergence of Lions' parallel Robin Schwarz iteration to the exact global Poisson solution.
2. Resonant Dirichlet Helmholtz eigenmodes versus Després' complex Robin transmission subproblems
   (`p₁ = p₂ = i k`, `k ≠ 0`), proved via the imaginary-part Green boundary flux identity,
   vertical sine moment ODEs (`TauCeti.max_norm_le_exp_of_second_order`), and Fourier sine
   completeness (`TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero`).
3. The continuous Method of Difference Potentials (MDP) auxiliary problem on `auxRect L = (-L, L)²`
   (instantiated at `auxHalfWidth = 11 / 10` around `baseSquare = (-1, 1)²`) with non-degenerate
   smooth witnesses and full `C²` uniqueness for every real wavenumber `k ∈ ℝ`.

## Main declarations

* `Papers.arxiv_2103_12172.verticalFreq`, `sineMode2D`, `lionsModeContraction`,
  `abs_lionsModeContraction_lt_one`, `isPoissonDirichletSol_poissonModeExact`,
  `isLionsStepSol_modeIter`, `tendsto_lions_mode_iter`.
* `Papers.arxiv_2103_12172.IsHelmholtzDirichletSol`, `rectEigenvalueSq`, `rectEigenmode`,
  `helmholtzDirichlet_nonunique_at_resonance`, `IsDespresCoupledSol`, `despres_interface_iff`,
  `IsDespresLeftSubproblemSol`, `IsDespresRightSubproblemSol`,
  `exists_nontrivial_despresSubproblemSol`, `IsDespresLeftSubproblemSol.unique`,
  `IsDespresRightSubproblemSol.unique`.
* `Papers.arxiv_2103_12172.IsContinuousAuxProblemSol`, `IsPaperAuxProblemSol`, `auxWitnessSol`,
  `exists_nontrivial_continuousAuxProblemSol`, `exists_nontrivial_paperAuxProblemSol`,
  `IsContinuousAuxProblemSol.unique_of_ne_zero`, `IsContinuousAuxProblemSol.unique`,
  `IsPaperAuxProblemSol.unique`.

## Source correspondence

`EvanNorth-elsevier.tex` (`arXiv:2103.12172v1`):
* `` (lines 250–309): ``.
* `` (lines 317–343): ``,
  ``, ``–`b`.
* ``, ``, `` (lines 365–385,
  430–454): ``, ``, ``,
  ``.
-/

public section

open MeasureTheory Set Filter Complex intervalIntegral
open scoped Laplacian Topology ContDiff Interval

namespace Papers.arxiv_2103_12172

/-! ### Section 5: Fourier Sine Modes and Lions' Parallel Schwarz Convergence -/

/-- Vertical Fourier sine wavenumber `ℓ π / (y₁ - y₀)` on `[y₀, y₁]`. -/
noncomputable def verticalFreq (y₀ y₁ : ℝ) (ℓ : ℕ) : ℝ :=
  (ℓ : ℝ) * Real.pi / (y₁ - y₀)

/-- Definitional unfolding of `verticalFreq`. -/
theorem verticalFreq_def (y₀ y₁ : ℝ) (ℓ : ℕ) :
    verticalFreq y₀ y₁ ℓ = (ℓ : ℝ) * Real.pi / (y₁ - y₀) := by rfl

/-- Positivity of `verticalFreq y₀ y₁ ℓ` for `y₀ < y₁` and `1 ≤ ℓ`. -/
theorem verticalFreq_pos {y₀ y₁ : ℝ} {ℓ : ℕ} (hy : y₀ < y₁) (hℓ : 1 ≤ ℓ) :
    0 < verticalFreq y₀ y₁ ℓ := by
  have hℓpos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact div_pos (mul_pos hℓpos Real.pi_pos) (sub_pos.mpr hy)

/-- Separable planar Fourier sine mode `v(x) sin(ℓ π (y - y₀) / (y₁ - y₀))`. -/
noncomputable def sineMode2D (y₀ y₁ : ℝ) (ℓ : ℕ) (v : ℝ → ℂ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  v (p 0) * (Real.sin (verticalFreq y₀ y₁ ℓ * (p 1 - y₀)) : ℂ)

/-- Definitional unfolding of `sineMode2D`. -/
theorem sineMode2D_def (y₀ y₁ : ℝ) (ℓ : ℕ) (v : ℝ → ℂ) (p : EuclideanSpace ℝ (Fin 2)) :
    sineMode2D y₀ y₁ ℓ v p = v (p 0) * (Real.sin (verticalFreq y₀ y₁ ℓ * (p 1 - y₀)) : ℂ) := by
  rfl

private lemma contDiff_sineMode2D {y₀ y₁ : ℝ} {ℓ : ℕ} {v : ℝ → ℂ} {n : WithTop ℕ∞}
    (hv : ContDiff ℝ n v) : ContDiff ℝ n (sineMode2D y₀ y₁ ℓ v) := by
  have hp0 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
  have hp1 : ContDiff ℝ n (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
  exact (hv.comp hp0).mul <| Complex.ofRealCLM.contDiff.comp <|
    Real.contDiff_sin.comp (contDiff_const.mul (hp1.sub contDiff_const))

private lemma hasDerivAt_sin_y {y₀ : ℝ} (μ t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (Real.sin (μ * (r - y₀)) : ℂ))
      ((μ * Real.cos (μ * (t - y₀)) : ℝ) : ℂ) t := by
  have hr : HasDerivAt (fun r : ℝ ↦ Real.sin (μ * (r - y₀))) (Real.cos (μ * (t - y₀)) * μ) t := by
    simpa using (((hasDerivAt_id t).sub_const y₀).const_mul μ).sin
  simpa [Function.comp_def, mul_comm] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr

private lemma hasDerivAt_cos_y {y₀ : ℝ} (μ t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ((μ * Real.cos (μ * (r - y₀)) : ℝ) : ℂ))
      ((-(μ ^ 2 * Real.sin (μ * (t - y₀))) : ℝ) : ℂ) t := by
  have hr : HasDerivAt (fun r : ℝ ↦ μ * Real.cos (μ * (r - y₀)))
      (-(μ ^ 2 * Real.sin (μ * (t - y₀)))) t := by
    simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm, pow_two] using
      ((((hasDerivAt_id t).sub_const y₀).const_mul μ).cos).const_mul μ
  simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hr

private lemma normalDeriv_e₁_sineMode2D {y₀ y₁ : ℝ} {ℓ : ℕ} {v : ℝ → ℂ}
    (hv : Differentiable ℝ v) (p : EuclideanSpace ℝ (Fin 2)) :
    normalDeriv (sineMode2D y₀ y₁ ℓ v) e₁ p =
      deriv v (p 0) * (Real.sin (verticalFreq y₀ y₁ ℓ * (p 1 - y₀)) : ℂ) := by
  rw [← point2D_eta p, normalDeriv_e₁_eq_slice_deriv]
  · simp only [point2D_apply_zero, point2D_apply_one, sineMode2D]
    exact (hv.differentiableAt.hasDerivAt.mul_const _).deriv
  · have hp0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ v (q 0))
        (point2D (p 0) (p 1)) :=
      (hv (p 0)).comp (point2D (p 0) (p 1))
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).differentiableAt
    have hp1 : DifferentiableAt ℝ
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ (Real.sin (verticalFreq y₀ y₁ ℓ * (q 1 - y₀)) : ℂ))
        (point2D (p 0) (p 1)) :=
      ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp
        (contDiff_const.mul
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.sub contDiff_const)))) :
        ContDiff ℝ 1 _).differentiable one_ne_zero _
    exact hp0.mul hp1

private lemma laplacian_sineMode2D {y₀ y₁ : ℝ} {ℓ : ℕ} {v : ℝ → ℂ}
    (hv : ContDiff ℝ 2 v) (p : EuclideanSpace ℝ (Fin 2)) :
    Δ (sineMode2D y₀ y₁ ℓ v) p =
      (deriv (deriv v) (p 0) - (verticalFreq y₀ y₁ ℓ : ℂ) ^ 2 * v (p 0)) *
        (Real.sin (verticalFreq y₀ y₁ ℓ * (p 1 - y₀)) : ℂ) := by
  have hu2 : ContDiffAt ℝ 2 (sineMode2D y₀ y₁ ℓ v) (point2D (p 0) (p 1)) :=
    (contDiff_sineMode2D hv).contDiffAt
  rw [← point2D_eta p, laplacian_eq_slice_deriv_sum hu2]
  simp only [point2D_apply_zero, point2D_apply_one, sineMode2D]
  set μ := verticalFreq y₀ y₁ ℓ
  set c_sin : ℂ := (Real.sin (μ * (p 1 - y₀)) : ℂ)
  have hvd1 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hvd2 : Differentiable ℝ (deriv v) := (hv.deriv' (n := 1)).differentiable one_ne_zero
  have hx1 : (fun s ↦ deriv (fun r ↦ v r * c_sin) s) = fun s ↦ deriv v s * c_sin :=
    funext fun s ↦ (hvd1.differentiableAt.hasDerivAt.mul_const c_sin).deriv
  have hx2 : deriv (deriv fun r ↦ v r * c_sin) (p 0) = deriv (deriv v) (p 0) * c_sin := by
    change deriv (fun s ↦ deriv (fun r ↦ v r * c_sin) s) (p 0) = _
    rw [hx1]
    exact (hvd2.differentiableAt.hasDerivAt.mul_const c_sin).deriv
  have hy1 : (fun t ↦ deriv (fun r ↦ v (p 0) * (Real.sin (μ * (r - y₀)) : ℂ)) t) =
      fun t ↦ v (p 0) * ((μ * Real.cos (μ * (t - y₀)) : ℝ) : ℂ) :=
    funext fun t ↦ ((hasDerivAt_sin_y μ t).const_mul (v (p 0))).deriv
  have hy2 : deriv (deriv fun r ↦ v (p 0) * (Real.sin (μ * (r - y₀)) : ℂ)) (p 1) =
      -(μ : ℂ) ^ 2 * v (p 0) * c_sin := by
    change deriv (fun t ↦ deriv (fun r ↦ v (p 0) * (Real.sin (μ * (r - y₀)) : ℂ)) t) (p 1) = _
    rw [hy1, ((hasDerivAt_cos_y μ (p 1)).const_mul (v (p 0))).deriv]
    simp only [c_sin]; push_cast; ring
  rw [hx2, hy2]; ring

/-- Exact Lions mode contraction factor `ρ = (p - μ coth(μ L)) / (p + μ coth(μ L))` on a subdomain
of width `L` at vertical sine frequency `μ`. -/
noncomputable def lionsModeContraction (p μ L : ℝ) : ℝ :=
  (p - μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) /
    (p + μ * (Real.cosh (μ * L) / Real.sinh (μ * L)))

/-- Definitional unfolding of `lionsModeContraction`. -/
theorem lionsModeContraction_def (p μ L : ℝ) :
    lionsModeContraction p μ L =
      (p - μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) /
        (p + μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) := by rfl

/-- Strict contractivity `|lionsModeContraction p μ L| < 1` for every `p > 0`, `μ > 0`, `L > 0`. -/
theorem abs_lionsModeContraction_lt_one {p μ L : ℝ} (hp : 0 < p) (hμ : 0 < μ) (hL : 0 < L) :
    |lionsModeContraction p μ L| < 1 := by
  set α := μ * (Real.cosh (μ * L) / Real.sinh (μ * L))
  have hα : 0 < α := mul_pos hμ (div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (mul_pos hμ hL)))
  have hden : 0 < p + α := by linarith
  rw [lionsModeContraction_def, abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Normalized left harmonic boundary-layer profile `sinh(μ(x + L)) / sinh(μ L)` on `[-L, 0]`. -/
noncomputable def leftHarmonicProfile (μ L x : ℝ) : ℂ :=
  ((Real.sinh (μ * (x + L)) / Real.sinh (μ * L) : ℝ) : ℂ)

/-- Normalized right harmonic boundary-layer profile `sinh(μ(L - x)) / sinh(μ L)` on `[0, L]`. -/
noncomputable def rightHarmonicProfile (μ L x : ℝ) : ℂ :=
  ((Real.sinh (μ * (L - x)) / Real.sinh (μ * L) : ℝ) : ℂ)

/-- Exact global Poisson Dirichlet mode solution on `[-L, L] × [y₀, y₁]` for forcing
`c * sin(ℓ π (y - y₀) / (y₁ - y₀))`. -/
noncomputable def poissonModeExact (L y₀ y₁ : ℝ) (ℓ : ℕ) (c : ℂ) :
    EuclideanSpace ℝ (Fin 2) → ℂ :=
  let μ := verticalFreq y₀ y₁ ℓ
  sineMode2D y₀ y₁ ℓ fun x ↦
    (c / (μ : ℂ) ^ 2) * (((Real.cosh (μ * x) / Real.cosh (μ * L) - 1 : ℝ) : ℂ))

private lemma hasDerivAt_leftHarmonicProfile (μ L x : ℝ) :
    HasDerivAt (leftHarmonicProfile μ L)
      (((μ * Real.cosh (μ * (x + L)) / Real.sinh (μ * L) : ℝ) : ℂ)) x := by
  have hr : HasDerivAt (fun s : ℝ ↦ Real.sinh (μ * (s + L)) / Real.sinh (μ * L))
      (μ * Real.cosh (μ * (x + L)) / Real.sinh (μ * L)) x := by
    have hcomp := ((((hasDerivAt_id x).add_const L).const_mul μ).sinh).div_const
      (Real.sinh (μ * L))
    simpa [id, mul_comm, mul_assoc, mul_left_comm] using hcomp
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr

private lemma hasDerivAt_rightHarmonicProfile (μ L x : ℝ) :
    HasDerivAt (rightHarmonicProfile μ L)
      (((-μ * Real.cosh (μ * (L - x)) / Real.sinh (μ * L) : ℝ) : ℂ)) x := by
  have hr : HasDerivAt (fun s : ℝ ↦ Real.sinh (μ * (L - s)) / Real.sinh (μ * L))
      (-μ * Real.cosh (μ * (L - x)) / Real.sinh (μ * L)) x := by
    have hcomp := ((((hasDerivAt_const x L).sub (hasDerivAt_id x)).const_mul
      μ).sinh).div_const (Real.sinh (μ * L))
    simpa [id, mul_comm, mul_assoc, mul_left_comm] using hcomp
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr

private lemma sin_top_eq_zero {y₀ y₁ : ℝ} (hy : y₀ < y₁) (ℓ : ℕ) :
    Real.sin (verticalFreq y₀ y₁ ℓ * (y₁ - y₀)) = 0 := by
  have hne : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.ne'
  have harg : verticalFreq y₀ y₁ ℓ * (y₁ - y₀) = (ℓ : ℝ) * Real.pi := by
    simp [verticalFreq]; field_simp [hne]
  rw [harg]
  exact Real.sin_nat_mul_pi ℓ

/-- `poissonModeExact` is the classical `C²` solution of `IsPoissonDirichletSol` on
`[-L, L] × [y₀, y₁]` for forcing `sineMode2D y₀ y₁ ℓ (fun _ ↦ c)`. -/
theorem isPoissonDirichletSol_poissonModeExact {L y₀ y₁ : ℝ} {ℓ : ℕ}
    (_hL : 0 < L) (hy : y₀ < y₁) (hℓ : 1 ≤ ℓ) (c : ℂ) :
    IsPoissonDirichletSol (-L) L y₀ y₁ (sineMode2D y₀ y₁ ℓ fun _ ↦ c)
      (poissonModeExact L y₀ y₁ ℓ c) := by
  set μ := verticalFreq y₀ y₁ ℓ
  have hμ : 0 < μ := verticalFreq_pos hy hℓ
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  set v : ℝ → ℂ := fun x ↦
    (c / (μ : ℂ) ^ 2) * (((Real.cosh (μ * x) / Real.cosh (μ * L) - 1 : ℝ) : ℂ))
  have hv_cd : ContDiff ℝ 2 v :=
    contDiff_const.mul <| Complex.ofRealCLM.contDiff.comp <|
      ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).div_const _).sub contDiff_const
  have hd1 : ∀ x : ℝ, HasDerivAt v
      ((c / (μ : ℂ) ^ 2) * (((μ * Real.sinh (μ * x) / Real.cosh (μ * L) : ℝ) : ℂ))) x := fun x ↦ by
    have hr : HasDerivAt (fun s : ℝ ↦ Real.cosh (μ * s) / Real.cosh (μ * L) - 1)
        (μ * Real.sinh (μ * x) / Real.cosh (μ * L)) x := by
      have hcomp := ((((hasDerivAt_id x).const_mul μ).cosh).div_const
        (Real.cosh (μ * L))).sub_const 1
      simpa [id, mul_comm, mul_assoc, mul_left_comm] using hcomp
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr).const_mul _
  have hd2 : ∀ x : ℝ, HasDerivAt
      (fun s : ℝ ↦ (c / (μ : ℂ) ^ 2) * (((μ * Real.sinh (μ * s) / Real.cosh (μ * L) : ℝ) : ℂ)))
      ((c / (μ : ℂ) ^ 2) * (((μ ^ 2 * Real.cosh (μ * x) / Real.cosh (μ * L) : ℝ) : ℂ))) x :=
    fun x ↦ by
      have hr : HasDerivAt (fun s : ℝ ↦ μ * Real.sinh (μ * s) / Real.cosh (μ * L))
          (μ ^ 2 * Real.cosh (μ * x) / Real.cosh (μ * L)) x := by
        have hcomp := (((((hasDerivAt_id x).const_mul μ).sinh).const_mul μ)).div_const
          (Real.cosh (μ * L))
        simpa [id, pow_two, mul_comm, mul_assoc, mul_left_comm] using hcomp
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr).const_mul _
  refine ⟨fun p _ ↦ (contDiff_sineMode2D hv_cd).contDiffAt, fun p _ ↦ ?_, fun p hp ↦ ?_⟩
  · change Δ (sineMode2D y₀ y₁ ℓ v) p = sineMode2D y₀ y₁ ℓ (fun _ ↦ c) p
    rw [laplacian_sineMode2D hv_cd p]
    have hdd : deriv (deriv v) (p 0) =
        (c / (μ : ℂ) ^ 2) * (((μ ^ 2 * Real.cosh (μ * p 0) / Real.cosh (μ * L) : ℝ) : ℂ)) := by
      rw [funext fun s ↦ (hd1 s).deriv, (hd2 (p 0)).deriv]
    rw [hdd]; simp only [sineMode2D, v]
    push_cast; field_simp [hμc]; ring
  · obtain ⟨_, hwalls⟩ := mem_rectBoundary_iff.mp hp
    simp only [poissonModeExact, sineMode2D]
    rcases hwalls with hx0 | hx1 | hy0 | hy1
    · rw [hx0]; simp [div_self (Real.cosh_pos _).ne']
    · rw [hx1]; simp [div_self (Real.cosh_pos _).ne']
    · rw [hy0]; simp
    · rw [hy1, sin_top_eq_zero hy ℓ]; simp

/-- Amplitude recurrence `(A_n, B_n)` for Lions' parallel Schwarz mode iterates starting from
initial modal error amplitudes `(A₀, B₀)`. -/
noncomputable def lionsAmpPair (p₁ p₂ μ L : ℝ) (A₀ B₀ : ℂ) : ℕ → ℂ × ℂ
  | 0 => (A₀, B₀)
  | n + 1 =>
      let prev := lionsAmpPair p₁ p₂ μ L A₀ B₀ n
      ((lionsModeContraction p₁ μ L : ℂ) * prev.2,
        (lionsModeContraction p₂ μ L : ℂ) * prev.1)

/-- Left subdomain mode iterate `u₁^{(n)}` of Lions' parallel Robin Schwarz method. -/
noncomputable def lionsLeftModeIter (L y₀ y₁ p₁ p₂ : ℝ) (ℓ : ℕ) (c A₀ B₀ : ℂ) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  poissonModeExact L y₀ y₁ ℓ c p +
    (lionsAmpPair p₁ p₂ (verticalFreq y₀ y₁ ℓ) L A₀ B₀ n).1 *
      sineMode2D y₀ y₁ ℓ (leftHarmonicProfile (verticalFreq y₀ y₁ ℓ) L) p

/-- Right subdomain mode iterate `u₂^{(n)}` of Lions' parallel Robin Schwarz method. -/
noncomputable def lionsRightModeIter (L y₀ y₁ p₁ p₂ : ℝ) (ℓ : ℕ) (c A₀ B₀ : ℂ) (n : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  poissonModeExact L y₀ y₁ ℓ c p +
    (lionsAmpPair p₁ p₂ (verticalFreq y₀ y₁ ℓ) L A₀ B₀ n).2 *
      sineMode2D y₀ y₁ ℓ (rightHarmonicProfile (verticalFreq y₀ y₁ ℓ) L) p

/-- At every step `n`, `(lionsLeftModeIter ... (n + 1), lionsRightModeIter ... (n + 1))` uniquely
solves the parallel Robin half-step BVPs `IsLionsLeftStepSol` and `IsLionsRightStepSol` from step
`n` when `p₁ > 0`, `p₂ > 0`, `L > 0`, `y₀ < y₁`, and `1 ≤ ℓ`. -/
theorem isLionsStepSol_modeIter {L y₀ y₁ p₁ p₂ : ℝ} {ℓ : ℕ}
    (hL : 0 < L) (hy : y₀ < y₁) (hℓ : 1 ≤ ℓ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (c A₀ B₀ : ℂ) (n : ℕ) :
    IsLionsLeftStepSol L y₀ y₁ p₁ (sineMode2D y₀ y₁ ℓ fun _ ↦ c)
        (lionsRightModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ n)
        (lionsLeftModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ (n + 1)) ∧
      IsLionsRightStepSol L y₀ y₁ p₂ (sineMode2D y₀ y₁ ℓ fun _ ↦ c)
        (lionsLeftModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ n)
        (lionsRightModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ (n + 1)) := by
  set μ := verticalFreq y₀ y₁ ℓ
  have hμ : 0 < μ := verticalFreq_pos hy hℓ
  have hsh : Real.sinh (μ * L) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hμ hL)).ne'
  have hexact := (isPoissonDirichletSol_poissonModeExact hL hy hℓ c).toTwoDomainPoissonSol
    (x₁ := 0) (by linarith) hL.le
  have hprofL_cd : ContDiff ℝ 2 (leftHarmonicProfile μ L) :=
    Complex.ofRealCLM.contDiff.comp <|
      (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).div_const _
  have hprofR_cd : ContDiff ℝ 2 (rightHarmonicProfile μ L) :=
    Complex.ofRealCLM.contDiff.comp <|
      (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))).div_const _
  set Φ₁ := sineMode2D y₀ y₁ ℓ (leftHarmonicProfile μ L)
  set Φ₂ := sineMode2D y₀ y₁ ℓ (rightHarmonicProfile μ L)
  have hΦ₁_cd : ContDiff ℝ 2 Φ₁ := contDiff_sineMode2D hprofL_cd
  have hΦ₂_cd : ContDiff ℝ 2 Φ₂ := contDiff_sineMode2D hprofR_cd
  have hΔΦ₁ : ∀ p, Δ Φ₁ p = 0 := fun p ↦ by
    rw [laplacian_sineMode2D hprofL_cd p]
    have hd2 : deriv (deriv (leftHarmonicProfile μ L)) (p 0) =
        (μ : ℂ) ^ 2 * leftHarmonicProfile μ L (p 0) := by
      have hd1_eq : deriv (leftHarmonicProfile μ L) =
          fun x ↦ (((μ * Real.cosh (μ * (x + L)) / Real.sinh (μ * L) : ℝ) : ℂ)) :=
        funext fun x ↦ (hasDerivAt_leftHarmonicProfile μ L x).deriv
      have hr : HasDerivAt (fun s : ℝ ↦ μ * Real.cosh (μ * (s + L)) / Real.sinh (μ * L))
          (μ ^ 2 * Real.sinh (μ * (p 0 + L)) / Real.sinh (μ * L)) (p 0) := by
        have hcomp := (((((hasDerivAt_id (p 0)).add_const L).const_mul μ).cosh).const_mul
          μ).div_const (Real.sinh (μ * L))
        simpa [id, pow_two, mul_comm, mul_assoc, mul_left_comm] using hcomp
      have hc : HasDerivAt (fun x ↦ (((μ * Real.cosh (μ * (x + L)) / Real.sinh (μ * L) : ℝ) : ℂ)))
          (((μ ^ 2 * Real.sinh (μ * (p 0 + L)) / Real.sinh (μ * L) : ℝ) : ℂ)) (p 0) := by
        simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (p 0) hr
      rw [hd1_eq, hc.deriv]
      simp [leftHarmonicProfile]; ring
    rw [hd2, sub_self, zero_mul]
  have hΔΦ₂ : ∀ p, Δ Φ₂ p = 0 := fun p ↦ by
    rw [laplacian_sineMode2D hprofR_cd p]
    have hd2 : deriv (deriv (rightHarmonicProfile μ L)) (p 0) =
        (μ : ℂ) ^ 2 * rightHarmonicProfile μ L (p 0) := by
      have hd1_eq : deriv (rightHarmonicProfile μ L) =
          fun x ↦ (((-μ * Real.cosh (μ * (L - x)) / Real.sinh (μ * L) : ℝ) : ℂ)) :=
        funext fun x ↦ (hasDerivAt_rightHarmonicProfile μ L x).deriv
      have hr : HasDerivAt (fun s : ℝ ↦ -μ * Real.cosh (μ * (L - s)) / Real.sinh (μ * L))
          (μ ^ 2 * Real.sinh (μ * (L - p 0)) / Real.sinh (μ * L)) (p 0) := by
        have hcomp := (((((hasDerivAt_const (p 0) L).sub (hasDerivAt_id (p 0))).const_mul
          μ).cosh).const_mul (-μ)).div_const (Real.sinh (μ * L))
        simpa [id, pow_two, mul_comm, mul_assoc, mul_left_comm] using hcomp
      have hc : HasDerivAt (fun x ↦ (((-μ * Real.cosh (μ * (L - x)) / Real.sinh (μ * L) : ℝ) : ℂ)))
          (((μ ^ 2 * Real.sinh (μ * (L - p 0)) / Real.sinh (μ * L) : ℝ) : ℂ)) (p 0) := by
        simpa [Function.comp_def] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (p 0) hr
      rw [hd1_eq, hc.deriv]
      simp [rightHarmonicProfile]; ring
    rw [hd2, sub_self, zero_mul]
  set A_n := (lionsAmpPair p₁ p₂ μ L A₀ B₀ n).1
  set B_n := (lionsAmpPair p₁ p₂ μ L A₀ B₀ n).2
  set A_next := (lionsAmpPair p₁ p₂ μ L A₀ B₀ (n + 1)).1
  set B_next := (lionsAmpPair p₁ p₂ μ L A₀ B₀ (n + 1)).2
  have hα_pos : 0 < μ * (Real.cosh (μ * L) / Real.sinh (μ * L)) :=
    mul_pos hμ (div_pos (Real.cosh_pos _) (Real.sinh_pos_iff.mpr (mul_pos hμ hL)))
  have hden₁_ne : p₁ + μ * (Real.cosh (μ * L) / Real.sinh (μ * L)) ≠ 0 := by linarith
  have hden₂_ne : p₂ + μ * (Real.cosh (μ * L) / Real.sinh (μ * L)) ≠ 0 := by linarith
  constructor
  · refine ⟨fun p hp ↦ (hexact.reg₁ p hp).add (contDiffAt_const.mul hΦ₁_cd.contDiffAt),
      fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hpc := openRect_subset_closedRect (-L) 0 y₀ y₁ hp
      have hfun : lionsLeftModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ (n + 1) =
          poissonModeExact L y₀ y₁ ℓ c + A_next • Φ₁ := rfl
      have hadd : Δ (poissonModeExact L y₀ y₁ ℓ c + A_next • Φ₁) p =
          Δ (poissonModeExact L y₀ y₁ ℓ c) p + Δ (A_next • Φ₁) p :=
        (hexact.reg₁ p hpc).laplacian_add (hΦ₁_cd.contDiffAt.const_smul A_next)
      rw [hfun, hadd, hexact.pde₁ p hp,
        InnerProductSpace.laplacian_smul A_next (hΦ₁_cd.contDiffAt (x := p)),
        hΔΦ₁ p, smul_zero, add_zero]
    · simp only [lionsLeftModeIter, hexact.bc₁ p hp, zero_add]
      obtain ⟨_, hwalls⟩ := mem_rectBoundary_iff.mp hp.2
      simp only [sineMode2D, leftHarmonicProfile]
      rcases hwalls with hx0 | hx1 | hy0 | hy1
      · rw [hx0]; simp
      · linarith [hp.1.2.1, hx1]
      · rw [hy0]; simp
      · rw [hy1, sin_top_eq_zero hy ℓ]; simp
    · have hp1 : p ∈ closedRect (-L) 0 y₀ y₁ :=
        ⟨hp.1 ▸ (neg_lt_zero.mpr hL).le, hp.1.le, hp.2.1, hp.2.2⟩
      have hu_d := (hexact.reg₁ p hp1).differentiableAt (by norm_num)
      have hΦ₁_d := hΦ₁_cd.differentiable (by norm_num) p
      have hΦ₂_d := hΦ₂_cd.differentiable (by norm_num) p
      have hndL : normalDeriv (lionsLeftModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ (n + 1)) n₁ p =
          normalDeriv (poissonModeExact L y₀ y₁ ℓ c) e₁ p + A_next * normalDeriv Φ₁ e₁ p := by
        change fderiv ℝ (poissonModeExact L y₀ y₁ ℓ c + fun q ↦ A_next * Φ₁ q) p e₁ = _
        rw [fderiv_add hu_d (hΦ₁_d.const_mul A_next)]
        simp [normalDeriv_def, fderiv_const_mul hΦ₁_d]
      have hndR : normalDeriv (lionsRightModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ n) n₁ p =
          normalDeriv (poissonModeExact L y₀ y₁ ℓ c) e₁ p + B_n * normalDeriv Φ₂ e₁ p := by
        change fderiv ℝ (poissonModeExact L y₀ y₁ ℓ c + fun q ↦ B_n * Φ₂ q) p e₁ = _
        rw [fderiv_add hu_d (hΦ₂_d.const_mul B_n)]
        simp [normalDeriv_def, fderiv_const_mul hΦ₂_d]
      rw [hndL, hndR]
      simp only [lionsLeftModeIter, lionsRightModeIter]
      change normalDeriv (poissonModeExact L y₀ y₁ ℓ c) e₁ p + A_next * normalDeriv Φ₁ e₁ p +
          (p₁ : ℂ) * (poissonModeExact L y₀ y₁ ℓ c p + A_next * Φ₁ p) =
        normalDeriv (poissonModeExact L y₀ y₁ ℓ c) e₁ p + B_n * normalDeriv Φ₂ e₁ p +
          (p₁ : ℂ) * (poissonModeExact L y₀ y₁ ℓ c p + B_n * Φ₂ p)
      have hA_def : A_next = (lionsModeContraction p₁ μ L : ℂ) * B_n := rfl
      rw [hA_def]
      dsimp only [Φ₁, Φ₂]
      rw [normalDeriv_e₁_sineMode2D (hprofL_cd.differentiable (by norm_num)) p,
        normalDeriv_e₁_sineMode2D (hprofR_cd.differentiable (by norm_num)) p,
        (hasDerivAt_leftHarmonicProfile μ L (p 0)).deriv,
        (hasDerivAt_rightHarmonicProfile μ L (p 0)).deriv]
      simp only [sineMode2D, leftHarmonicProfile, rightHarmonicProfile, hp.1, zero_add, sub_zero,
        lionsModeContraction_def]
      simp only [show verticalFreq y₀ y₁ ℓ = μ from rfl]
      have h1 : (((p₁ - μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) /
            (p₁ + μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) : ℝ) : ℂ) *
          (((μ * Real.cosh (μ * L) / Real.sinh (μ * L) : ℝ) : ℂ)) +
          (p₁ : ℂ) * ((((p₁ - μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) /
            (p₁ + μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) : ℝ) : ℂ) *
            (((Real.sinh (μ * L) / Real.sinh (μ * L) : ℝ) : ℂ))) =
          (((-μ * Real.cosh (μ * L) / Real.sinh (μ * L) : ℝ) : ℂ)) +
            (p₁ : ℂ) * (((Real.sinh (μ * L) / Real.sinh (μ * L) : ℝ) : ℂ)) := by
        norm_cast
        field_simp [hden₁_ne, hsh]
        ring
      linear_combination (B_n * (Real.sin (μ * (p 1 - y₀)) : ℂ)) * h1
  · refine ⟨fun p hp ↦ (hexact.reg₂ p hp).add (contDiffAt_const.mul hΦ₂_cd.contDiffAt),
      fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · have hpc := openRect_subset_closedRect 0 L y₀ y₁ hp
      have hfun : lionsRightModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ (n + 1) =
          poissonModeExact L y₀ y₁ ℓ c + B_next • Φ₂ := rfl
      have hadd : Δ (poissonModeExact L y₀ y₁ ℓ c + B_next • Φ₂) p =
          Δ (poissonModeExact L y₀ y₁ ℓ c) p + Δ (B_next • Φ₂) p :=
        (hexact.reg₂ p hpc).laplacian_add (hΦ₂_cd.contDiffAt.const_smul B_next)
      rw [hfun, hadd, hexact.pde₂ p hp,
        InnerProductSpace.laplacian_smul B_next (hΦ₂_cd.contDiffAt (x := p)),
        hΔΦ₂ p, smul_zero, add_zero]
    · simp only [lionsRightModeIter, hexact.bc₂ p hp, zero_add]
      obtain ⟨_, hwalls⟩ := mem_rectBoundary_iff.mp hp.2
      simp only [sineMode2D, rightHarmonicProfile]
      rcases hwalls with hx0 | hx1 | hy0 | hy1
      · linarith [hp.1.1, hx0]
      · rw [hx1]; simp
      · rw [hy0]; simp
      · rw [hy1, sin_top_eq_zero hy ℓ]; simp
    · have hp1 : p ∈ closedRect (-L) 0 y₀ y₁ :=
        ⟨hp.1 ▸ (neg_lt_zero.mpr hL).le, hp.1.le, hp.2.1, hp.2.2⟩
      have hu_d := (hexact.reg₁ p hp1).differentiableAt (by norm_num)
      have hΦ₁_d := hΦ₁_cd.differentiable (by norm_num) p
      have hΦ₂_d := hΦ₂_cd.differentiable (by norm_num) p
      simp only [n₂_def, normalDeriv_neg]
      have hndR : normalDeriv (lionsRightModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ (n + 1)) e₁ p =
          normalDeriv (poissonModeExact L y₀ y₁ ℓ c) e₁ p + B_next * normalDeriv Φ₂ e₁ p := by
        change fderiv ℝ (poissonModeExact L y₀ y₁ ℓ c + fun q ↦ B_next * Φ₂ q) p e₁ = _
        rw [fderiv_add hu_d (hΦ₂_d.const_mul B_next)]
        simp [normalDeriv_def, fderiv_const_mul hΦ₂_d]
      have hndL : normalDeriv (lionsLeftModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ n) e₁ p =
          normalDeriv (poissonModeExact L y₀ y₁ ℓ c) e₁ p + A_n * normalDeriv Φ₁ e₁ p := by
        change fderiv ℝ (poissonModeExact L y₀ y₁ ℓ c + fun q ↦ A_n * Φ₁ q) p e₁ = _
        rw [fderiv_add hu_d (hΦ₁_d.const_mul A_n)]
        simp [normalDeriv_def, fderiv_const_mul hΦ₁_d]
      rw [hndR, hndL]
      simp only [lionsLeftModeIter, lionsRightModeIter]
      change -(normalDeriv (poissonModeExact L y₀ y₁ ℓ c) e₁ p + B_next * normalDeriv Φ₂ e₁ p) +
          (p₂ : ℂ) * (poissonModeExact L y₀ y₁ ℓ c p + B_next * Φ₂ p) =
        -(normalDeriv (poissonModeExact L y₀ y₁ ℓ c) e₁ p + A_n * normalDeriv Φ₁ e₁ p) +
          (p₂ : ℂ) * (poissonModeExact L y₀ y₁ ℓ c p + A_n * Φ₁ p)
      have hB_def : B_next = (lionsModeContraction p₂ μ L : ℂ) * A_n := rfl
      rw [hB_def]
      dsimp only [Φ₁, Φ₂]
      rw [normalDeriv_e₁_sineMode2D (hprofL_cd.differentiable (by norm_num)) p,
        normalDeriv_e₁_sineMode2D (hprofR_cd.differentiable (by norm_num)) p,
        (hasDerivAt_leftHarmonicProfile μ L (p 0)).deriv,
        (hasDerivAt_rightHarmonicProfile μ L (p 0)).deriv]
      simp only [sineMode2D, leftHarmonicProfile, rightHarmonicProfile, hp.1, zero_add, sub_zero,
        lionsModeContraction_def]
      simp only [show verticalFreq y₀ y₁ ℓ = μ from rfl]
      have h2 : -((((p₂ - μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) /
            (p₂ + μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) : ℝ) : ℂ) *
          (((-μ * Real.cosh (μ * L) / Real.sinh (μ * L) : ℝ) : ℂ))) +
          (p₂ : ℂ) * ((((p₂ - μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) /
            (p₂ + μ * (Real.cosh (μ * L) / Real.sinh (μ * L))) : ℝ) : ℂ) *
            (((Real.sinh (μ * L) / Real.sinh (μ * L) : ℝ) : ℂ))) =
          -(((μ * Real.cosh (μ * L) / Real.sinh (μ * L) : ℝ) : ℂ)) +
            (p₂ : ℂ) * (((Real.sinh (μ * L) / Real.sinh (μ * L) : ℝ) : ℂ)) := by
        norm_cast
        field_simp [hden₂_ne, hsh]
        ring
      linear_combination (A_n * (Real.sin (μ * (p 1 - y₀)) : ℂ)) * h2

/-- Geometric convergence `Tendsto ... atTop (nhds 0)` of Lions' parallel Robin Schwarz mode
iterates to the exact global Poisson mode solution `poissonModeExact` on both closed subdomains
for all `p₁ > 0`, `p₂ > 0`, `L > 0`, `y₀ < y₁`, and `1 ≤ ℓ`. -/
theorem tendsto_lions_mode_iter {L y₀ y₁ p₁ p₂ : ℝ} {ℓ : ℕ}
    (hL : 0 < L) (hy : y₀ < y₁) (hℓ : 1 ≤ ℓ) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (c A₀ B₀ : ℂ) :
    (∀ p ∈ closedRect (-L) 0 y₀ y₁,
      Tendsto (fun n ↦ lionsLeftModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ n p -
        poissonModeExact L y₀ y₁ ℓ c p) atTop (nhds 0)) ∧
    (∀ p ∈ closedRect 0 L y₀ y₁,
      Tendsto (fun n ↦ lionsRightModeIter L y₀ y₁ p₁ p₂ ℓ c A₀ B₀ n p -
        poissonModeExact L y₀ y₁ ℓ c p) atTop (nhds 0)) := by
  set μ := verticalFreq y₀ y₁ ℓ
  have hμ : 0 < μ := verticalFreq_pos hy hℓ
  set r := max |lionsModeContraction p₁ μ L| |lionsModeContraction p₂ μ L|
  have hr_nonneg : 0 ≤ r := le_max_of_le_left (abs_nonneg _)
  have hr_lt_one : r < 1 := max_lt (abs_lionsModeContraction_lt_one hp₁ hμ hL)
    (abs_lionsModeContraction_lt_one hp₂ hμ hL)
  set M := max ‖A₀‖ ‖B₀‖
  have hamp : ∀ n : ℕ,
      ‖(lionsAmpPair p₁ p₂ μ L A₀ B₀ n).1‖ ≤ r ^ n * M ∧
      ‖(lionsAmpPair p₁ p₂ μ L A₀ B₀ n).2‖ ≤ r ^ n * M := by
    intro n
    induction n with
    | zero => exact ⟨by simp [lionsAmpPair, M], by simp [lionsAmpPair, M]⟩
    | succ n ih =>
        simp only [lionsAmpPair, norm_mul, Complex.norm_real, Real.norm_eq_abs, pow_succ]
        exact ⟨(mul_le_mul (le_max_left _ _) ih.2 (norm_nonneg _) hr_nonneg).trans_eq (by ring),
          (mul_le_mul (le_max_right _ _) ih.1 (norm_nonneg _) hr_nonneg).trans_eq (by ring)⟩
  have hsh_pos : 0 < Real.sinh (μ * L) := Real.sinh_pos_iff.mpr (mul_pos hμ hL)
  have htend : Tendsto (fun n : ℕ ↦ r ^ n * M) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).mul_const M
  constructor
  · intro p hp
    refine squeeze_zero_norm (fun n ↦ ?_) htend
    simp only [lionsLeftModeIter, add_sub_cancel_left, norm_mul]
    have hx_nn : 0 ≤ μ * (p 0 + L) := mul_nonneg hμ.le (by linarith [hp.1])
    have hx_le : μ * (p 0 + L) ≤ μ * L := mul_le_mul_of_nonneg_left (by linarith [hp.2.1]) hμ.le
    have hprof_le : ‖sineMode2D y₀ y₁ ℓ (leftHarmonicProfile μ L) p‖ ≤ 1 := by
      simp only [sineMode2D, leftHarmonicProfile, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hsh_pos, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx_nn)]
      exact (mul_le_mul ((div_le_one hsh_pos).mpr (Real.sinh_le_sinh.mpr hx_le))
        (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul (hamp n).1 hprof_le (norm_nonneg _)
      (mul_nonneg (pow_nonneg hr_nonneg n) (le_max_of_le_left (norm_nonneg _)))).trans_eq
      (mul_one _)
  · intro p hp
    refine squeeze_zero_norm (fun n ↦ ?_) htend
    simp only [lionsRightModeIter, add_sub_cancel_left, norm_mul]
    have hx_nn : 0 ≤ μ * (L - p 0) := mul_nonneg hμ.le (by linarith [hp.2.1])
    have hx_le : μ * (L - p 0) ≤ μ * L := mul_le_mul_of_nonneg_left (by linarith [hp.1]) hμ.le
    have hprof_le : ‖sineMode2D y₀ y₁ ℓ (rightHarmonicProfile μ L) p‖ ≤ 1 := by
      simp only [sineMode2D, rightHarmonicProfile, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hsh_pos, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hx_nn)]
      exact (mul_le_mul ((div_le_one hsh_pos).mpr (Real.sinh_le_sinh.mpr hx_le))
        (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    exact (mul_le_mul (hamp n).2 hprof_le (norm_nonneg _)
      (mul_nonneg (pow_nonneg hr_nonneg n) (le_max_of_le_left (norm_nonneg _)))).trans_eq
      (mul_one _)

/-! ### Section 6: Després' Complex Robin Transmission for Helmholtz vs Dirichlet Resonance -/

/-- Classical `C²` solution of the homogeneous-Dirichlet Helmholtz boundary value problem
`Δ u + k² u = f` in `openRect x₀ x₁ y₀ y₁`, `u = 0` on `rectBoundary x₀ x₁ y₀ y₁`. -/
structure IsHelmholtzDirichletSol (x₀ x₁ y₀ y₁ : ℝ) (k : ℂ)
    (f u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg : ∀ p ∈ closedRect x₀ x₁ y₀ y₁, ContDiffAt ℝ 2 u p
  pde : ∀ p ∈ openRect x₀ x₁ y₀ y₁, helmholtzPdeOp k u p = f p
  bc : ∀ p ∈ rectBoundary x₀ x₁ y₀ y₁, u p = 0

/-- Dirichlet Laplacian eigenvalue `(m π / (x₁ - x₀))² + (ℓ π / (y₁ - y₀))²` on
`[x₀, x₁] × [y₀, y₁]`. -/
noncomputable def rectEigenvalueSq (x₀ x₁ y₀ y₁ : ℝ) (m ℓ : ℕ) : ℝ :=
  verticalFreq x₀ x₁ m ^ 2 + verticalFreq y₀ y₁ ℓ ^ 2

/-- Separable Dirichlet Laplacian eigenfunction `sin(m π (x - x₀)/(x₁ - x₀)) *
sin(ℓ π (y - y₀)/(y₁ - y₀))` on `[x₀, x₁] × [y₀, y₁]`. -/
noncomputable def rectEigenmode (x₀ x₁ y₀ y₁ : ℝ) (m ℓ : ℕ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  sineMode2D y₀ y₁ ℓ (fun x ↦ (Real.sin (verticalFreq x₀ x₁ m * (x - x₀)) : ℂ)) p

/-- At every Dirichlet eigenvalue `k² = rectEigenvalueSq x₀ x₁ y₀ y₁ m ℓ` (`m, ℓ ≥ 1`), the
homogeneous-Dirichlet Helmholtz problem on `openRect x₀ x₁ y₀ y₁` fails to be uniquely solvable:
`rectEigenmode` is a smooth nonzero solution of the homogeneous BVP (`f = 0`). -/
theorem helmholtzDirichlet_nonunique_at_resonance {x₀ x₁ y₀ y₁ : ℝ}
    (hx : x₀ < x₁) (hy : y₀ < y₁) {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {k : ℝ} (hk : k ^ 2 = rectEigenvalueSq x₀ x₁ y₀ y₁ m ℓ) :
    IsHelmholtzDirichletSol x₀ x₁ y₀ y₁ (k : ℂ) 0 (rectEigenmode x₀ x₁ y₀ y₁ m ℓ) ∧
      ∃ p ∈ openRect x₀ x₁ y₀ y₁, rectEigenmode x₀ x₁ y₀ y₁ m ℓ p ≠ 0 := by
  set ν := verticalFreq x₀ x₁ m
  set v : ℝ → ℂ := fun x ↦ (Real.sin (ν * (x - x₀)) : ℂ)
  have hv_cd : ContDiff ℝ 2 v :=
    Complex.ofRealCLM.contDiff.comp <|
      Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  constructor
  · refine ⟨fun p _ ↦ (contDiff_sineMode2D hv_cd).contDiffAt, fun p _ ↦ ?_, fun p hp ↦ ?_⟩
    · simp only [helmholtzPdeOp_def, rectEigenmode, Pi.zero_apply]
      change Δ (sineMode2D y₀ y₁ ℓ v) p + (k : ℂ) ^ 2 * sineMode2D y₀ y₁ ℓ v p = 0
      rw [laplacian_sineMode2D hv_cd p]
      have hdd : deriv (deriv v) (p 0) = -(ν : ℂ) ^ 2 * v (p 0) := by
        have hd1_eq : deriv v = fun x ↦ ((ν * Real.cos (ν * (x - x₀)) : ℝ) : ℂ) :=
          funext fun x ↦ (hasDerivAt_sin_y ν x).deriv
        rw [hd1_eq, (hasDerivAt_cos_y ν (p 0)).deriv]
        simp [v]
      have hk_c : (k : ℂ) ^ 2 = (ν : ℂ) ^ 2 + (verticalFreq y₀ y₁ ℓ : ℂ) ^ 2 := by
        exact_mod_cast hk
      rw [hdd, hk_c]; simp only [sineMode2D]; ring
    · obtain ⟨_, hwalls⟩ := mem_rectBoundary_iff.mp hp
      simp only [rectEigenmode, sineMode2D]
      rcases hwalls with hx0 | hx1 | hy0 | hy1
      · rw [hx0]; simp
      · rw [hx1, sin_top_eq_zero hx m]; simp
      · rw [hy0]; simp
      · rw [hy1, sin_top_eq_zero hy ℓ]; simp
  · let px := x₀ + (x₁ - x₀) / (2 * (m : ℝ))
    let py := y₀ + (y₁ - y₀) / (2 * (ℓ : ℝ))
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr (by omega)
    have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    have hℓ_ge : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ
    refine ⟨point2D px py, ?_, ?_⟩
    · simp only [mem_openRect, point2D_apply_zero, point2D_apply_one, px, py]
      have hdx : 0 < (x₁ - x₀) / (2 * (m : ℝ)) := div_pos (sub_pos.mpr hx) (by positivity)
      have hdy : 0 < (y₁ - y₀) / (2 * (ℓ : ℝ)) := div_pos (sub_pos.mpr hy) (by positivity)
      have hdx_lt : (x₁ - x₀) / (2 * (m : ℝ)) < x₁ - x₀ :=
        div_lt_self (sub_pos.mpr hx) (by linarith)
      have hdy_lt : (y₁ - y₀) / (2 * (ℓ : ℝ)) < y₁ - y₀ :=
        div_lt_self (sub_pos.mpr hy) (by linarith)
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · simp only [rectEigenmode, sineMode2D, point2D_apply_zero, point2D_apply_one]
      have hx_arg : verticalFreq x₀ x₁ m * (px - x₀) = Real.pi / 2 := by
        have hne : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.ne'
        simp only [verticalFreq, px, add_sub_cancel_left]
        field_simp [hne, hm_pos.ne']
      have hy_arg : verticalFreq y₀ y₁ ℓ * (py - y₀) = Real.pi / 2 := by
        have hne : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.ne'
        simp only [verticalFreq, py, add_sub_cancel_left]
        field_simp [hne, hℓ_pos.ne']
      rw [hx_arg, hy_arg, Real.sin_pi_div_two]
      simp

/-- Coupled two-subdomain Helmholtz formulation using Després' complex Robin transmission
conditions (`p₁ = p₂ = i k`). -/
structure IsDespresCoupledSol (x₀ x₁ x₂ y₀ y₁ : ℝ) (k : ℝ)
    (f u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg₁ : ∀ p ∈ closedRect x₀ x₁ y₀ y₁, ContDiffAt ℝ 2 u₁ p
  reg₂ : ∀ p ∈ closedRect x₁ x₂ y₀ y₁, ContDiffAt ℝ 2 u₂ p
  pde₁ : ∀ p ∈ openRect x₀ x₁ y₀ y₁, helmholtzPdeOp (k : ℂ) u₁ p = f p
  bc₁ : ∀ p ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁, u₁ p = 0
  robin₁ : ∀ p ∈ interfaceSeg x₁ y₀ y₁,
    normalDeriv u₁ n₁ p + I * (k : ℂ) * u₁ p = normalDeriv u₂ n₁ p + I * (k : ℂ) * u₂ p
  pde₂ : ∀ p ∈ openRect x₁ x₂ y₀ y₁, helmholtzPdeOp (k : ℂ) u₂ p = f p
  bc₂ : ∀ p ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁, u₂ p = 0
  robin₂ : ∀ p ∈ interfaceSeg x₁ y₀ y₁,
    normalDeriv u₂ n₂ p + I * (k : ℂ) * u₂ p = normalDeriv u₁ n₂ p + I * (k : ℂ) * u₁ p

/-- Pointwise equivalence of Després' complex Robin interface conditions (`p₁ = p₂ = i k`, `k ≠ 0`)
and Cauchy trace/flux continuity across `Σ`. -/
theorem despres_interface_iff {k : ℝ} (hk : k ≠ 0)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ} (p : EuclideanSpace ℝ (Fin 2)) :
    (normalDeriv u₁ n₁ p + I * (k : ℂ) * u₁ p = normalDeriv u₂ n₁ p + I * (k : ℂ) * u₂ p ∧
      normalDeriv u₂ n₂ p + I * (k : ℂ) * u₂ p = normalDeriv u₁ n₂ p + I * (k : ℂ) * u₁ p) ↔
    (u₁ p = u₂ p ∧ normalDeriv u₁ n₁ p = -normalDeriv u₂ n₂ p) := by
  have hsum : I * (k : ℂ) + I * (k : ℂ) ≠ 0 := by
    have : I * (k : ℂ) + I * (k : ℂ) = 2 * I * (k : ℂ) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr hk)
  exact lions_interface_iff hsum p

/-- Any classical `C²` global solution of `IsHelmholtzDirichletSol` restricts to `(u, u)` solving
`IsDespresCoupledSol`. -/
theorem IsHelmholtzDirichletSol.toDespresCoupledSol {x₀ x₁ x₂ y₀ y₁ k : ℝ}
    {f u : EuclideanSpace ℝ (Fin 2) → ℂ} (hx₀ : x₀ ≤ x₁) (hx₂ : x₁ ≤ x₂)
    (hu : IsHelmholtzDirichletSol x₀ x₂ y₀ y₁ (k : ℂ) f u) :
    IsDespresCoupledSol x₀ x₁ x₂ y₀ y₁ k f u u where
  reg₁ p hp := hu.reg p ⟨hp.1, hp.2.1.trans hx₂, hp.2.2.1, hp.2.2.2⟩
  reg₂ p hp := hu.reg p ⟨hx₀.trans hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  pde₁ p hp := hu.pde p ⟨hp.1, hp.2.1.trans_le hx₂, hp.2.2.1, hp.2.2.2⟩
  bc₁ _ hp := hu.bc _ hp.2
  robin₁ _ _ := rfl
  pde₂ p hp := hu.pde p ⟨hx₀.trans_lt hp.1, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  bc₂ _ hp := hu.bc _ hp.2
  robin₂ _ _ := rfl

/-- Left Després subdomain boundary value problem on `Ω₁ = openRect x₀ x₁ y₀ y₁` with complex
radiation Robin condition `(∂_{n₁} + i k) u = g` on `interfaceSeg x₁ y₀ y₁`. -/
structure IsDespresLeftSubproblemSol (x₀ x₁ x₂ y₀ y₁ k : ℝ)
    (f g u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg : ∀ p ∈ closedRect x₀ x₁ y₀ y₁, ContDiffAt ℝ 2 u p
  pde : ∀ p ∈ openRect x₀ x₁ y₀ y₁, helmholtzPdeOp (k : ℂ) u p = f p
  bc_outer : ∀ p ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁, u p = 0
  bc_robin : ∀ p ∈ interfaceSeg x₁ y₀ y₁, normalDeriv u n₁ p + I * (k : ℂ) * u p = g p

/-- Right Després subdomain boundary value problem on `Ω₂ = openRect x₁ x₂ y₀ y₁` with complex
radiation Robin condition `(∂_{n₂} + i k) u = g` on `interfaceSeg x₁ y₀ y₁`. -/
structure IsDespresRightSubproblemSol (x₀ x₁ x₂ y₀ y₁ k : ℝ)
    (f g u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg : ∀ p ∈ closedRect x₁ x₂ y₀ y₁, ContDiffAt ℝ 2 u p
  pde : ∀ p ∈ openRect x₁ x₂ y₀ y₁, helmholtzPdeOp (k : ℂ) u p = f p
  bc_outer : ∀ p ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁, u p = 0
  bc_robin : ∀ p ∈ interfaceSeg x₁ y₀ y₁, normalDeriv u n₂ p + I * (k : ℂ) * u p = g p

/-- Non-degenerate joint witness for `IsDespresLeftSubproblemSol` and `IsDespresRightSubproblemSol`
on `[0, π / 2] × [0, π]` and `[π / 2, π] × [0, π]` at `k = 5`, `f = 0`,
`u(x, y) = sin(3 x) sin(4 y)`, and `g(x, y) = -5 i sin(4 y)`. -/
theorem exists_nontrivial_despresSubproblemSol :
    ∃ g u : EuclideanSpace ℝ (Fin 2) → ℂ,
      IsDespresLeftSubproblemSol 0 (Real.pi / 2) Real.pi 0 Real.pi 5 0 g u ∧
      IsDespresRightSubproblemSol 0 (Real.pi / 2) Real.pi 0 Real.pi 5 0 g u ∧
      u (point2D (Real.pi / 6) (Real.pi / 8)) ≠ 0 ∧
      u (point2D (5 * Real.pi / 6) (Real.pi / 8)) ≠ 0 := by
  let u := rectEigenmode 0 Real.pi 0 Real.pi 3 4
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ -5 * I * (Real.sin (4 * p 1) : ℂ)
  have hpi := Real.pi_pos
  have hv_eq : ∀ n : ℕ, verticalFreq 0 Real.pi n = n := fun n ↦ by
    rw [verticalFreq_def, sub_zero]; exact mul_div_cancel_right₀ (n : ℝ) hpi.ne'
  have hk : (5 : ℝ) ^ 2 = rectEigenvalueSq 0 Real.pi 0 Real.pi 3 4 := by
    rw [rectEigenvalueSq, hv_eq, hv_eq]; norm_num
  have hC : IsDespresCoupledSol 0 (Real.pi / 2) Real.pi 0 Real.pi 5 0 u u :=
    (helmholtzDirichlet_nonunique_at_resonance hpi hpi (by omega)
      (by omega) hk).1.toDespresCoupledSol (by linarith) (by linarith)
  have hu_val : ∀ p, u p = (Real.sin (3 * p 0) : ℂ) * (Real.sin (4 * p 1) : ℂ) := fun p ↦ by
    simp only [u, rectEigenmode, sineMode2D_def, hv_eq, Nat.cast_ofNat, sub_zero]
  have hv_deriv : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ (Real.sin (3 * r) : ℂ))
      ((3 * Real.cos (3 * x) : ℝ) : ℂ) x := fun x ↦ by
    have hr : HasDerivAt (fun r : ℝ ↦ Real.sin (3 * r)) (Real.cos (3 * x) * 3) x := by
      simpa using ((hasDerivAt_id x).const_mul (3 : ℝ)).sin
    simpa [Function.comp_def, mul_comm] using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr
  have h3pi2 : 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 := by ring
  have hnd_e1 : ∀ p ∈ interfaceSeg (Real.pi / 2) 0 Real.pi, normalDeriv u e₁ p = 0 :=
    fun p hp ↦ by
      have hu_eq : u = sineMode2D 0 Real.pi 4 (fun r ↦ (Real.sin (3 * r) : ℂ)) := by
        ext q; simp only [hu_val, sineMode2D_def, hv_eq, Nat.cast_ofNat, sub_zero]
      rw [hu_eq, normalDeriv_e₁_sineMode2D (fun x ↦ (hv_deriv x).differentiableAt) p,
        (hv_deriv (p 0)).deriv, hp.1, h3pi2, Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]; simp
  have hu_seg : ∀ p ∈ interfaceSeg (Real.pi / 2) 0 Real.pi, u p = -(Real.sin (4 * p 1) : ℂ) :=
    fun p hp ↦ by rw [hu_val, hp.1, h3pi2, Real.sin_add_pi_div_two, Real.cos_pi]; simp
  refine ⟨g, u, ⟨hC.reg₁, hC.pde₁, hC.bc₁, fun p hp ↦ ?_⟩,
    ⟨hC.reg₂, hC.pde₂, hC.bc₂, fun p hp ↦ ?_⟩, ?_, ?_⟩
  · rw [n₁_def, hnd_e1 p hp, hu_seg p hp]; dsimp only [g]; push_cast; ring
  · rw [n₂_def, normalDeriv_neg, hnd_e1 p hp, neg_zero, hu_seg p hp]
    dsimp only [g]; push_cast; ring
  · rw [hu_val, point2D_apply_zero, point2D_apply_one,
      show (3 * (Real.pi / 6) : ℝ) = Real.pi / 2 by ring,
      show (4 * (Real.pi / 8) : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · rw [hu_val, point2D_apply_zero, point2D_apply_one,
      show (3 * (5 * Real.pi / 6) : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      show (4 * (Real.pi / 8) : ℝ) = Real.pi / 2 by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two]
    norm_num

private lemma eq_zero_closedRect_of_helmholtz_cauchy_line
    {a b c d k x_c : ℝ} (hab : a ≤ b) (hcd : c < d) (hxc : x_c ∈ Icc a b)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 w p)
    (hpde : ∀ p ∈ openRect a b c d, helmholtzPdeOp (k : ℂ) w p = 0)
    (hy_bot : ∀ x ∈ Icc a b, w (point2D x c) = 0)
    (hy_top : ∀ x ∈ Icc a b, w (point2D x d) = 0)
    (h_tr : ∀ y ∈ Icc c d, w (point2D x_c y) = 0)
    (h_fl : ∀ y ∈ Icc c d, normalDeriv w e₁ (point2D x_c y) = 0) :
    ∀ p ∈ closedRect a b c d, w p = 0 := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · intro p hp
    have hx : p 0 = a := le_antisymm hp.2.1 hp.1
    rw [← point2D_eta p, hx, show a = x_c from le_antisymm hxc.1 hxc.2]
    exact h_tr (p 1) ⟨hp.2.2.1, hp.2.2.2⟩
  obtain ⟨W, hWo, hsubW, hwW⟩ := exists_isOpen_contDiffOn_of_closedRect hw
  obtain ⟨hw_c, _, hw2_c, _, hw22_c, hwΔ_c⟩ := contDiffOn_closedRect_of_contDiffAt hw
  have hpde_closed : ∀ p ∈ closedRect a b c d, Δ w p + (k : ℂ) ^ 2 * w p = 0 := by
    have hc : ContinuousOn (fun p ↦ Δ w p + (k : ℂ) ^ 2 * w p) (closedRect a b c d) :=
      hwΔ_c.add (continuousOn_const.mul hw_c)
    exact eqOn_closedRect_of_openRect hab_lt hcd hc continuousOn_const hpde
  have hmode_zero : ∀ ℓ : ℕ, 0 < ℓ → ∀ x ∈ Icc a b,
      (∫ y in c..d, w (point2D x y) *
        (Real.sin ((ℓ : ℝ) * Real.pi * (y - c) / (d - c)) : ℂ)) = 0 := by
    intro ℓ hℓ
    set μ := verticalFreq c d ℓ
    have hsin_eq : ∀ y : ℝ, (ℓ : ℝ) * Real.pi * (y - c) / (d - c) = μ * (y - c) := by
      intro y; simp [μ, verticalFreq]; ring
    simp_rw [hsin_eq]
    let ψ : ℝ → ℂ := fun y ↦ (Real.sin (μ * (y - c)) : ℂ)
    have hψ_cd : ContDiff ℝ 2 ψ :=
      Complex.ofRealCLM.contDiff.comp <|
        Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    let F0 : ℝ → ℝ → ℂ := fun x y ↦ w (point2D x y) * ψ y
    let F1 : ℝ → ℝ → ℂ := fun x y ↦ normalDeriv w e₁ (point2D x y) * ψ y
    let F2 : ℝ → ℝ → ℂ := fun x y ↦
      normalDeriv (fun r ↦ normalDeriv w e₁ r) e₁ (point2D x y) * ψ y
    have hf1W : ContDiffOn ℝ 1 (fun q ↦ normalDeriv w e₁ q) W :=
      (hwW.fderiv_of_isOpen hWo (by norm_num)).clm_apply contDiffOn_const
    let U2 : Set (ℝ × ℝ) := pairToPoint2DCLM ⁻¹' W
    have hU2o : IsOpen U2 := hWo.preimage pairToPoint2DCLM.continuous
    have hU2_map : MapsTo (fun z : ℝ × ℝ ↦ point2D z.1 z.2) U2 W := fun z hz ↦ by
      change pairToPoint2DCLM z ∈ W at hz
      rwa [pairToPoint2DCLM_apply] at hz
    have hF0_cd1 : ContDiffOn ℝ 1 F0.uncurry U2 :=
      ((hwW.of_le (by norm_num)).comp
        (pairToPoint2DCLM.contDiff.contDiffOn.congr fun z _ ↦ (pairToPoint2DCLM_apply z).symm)
        hU2_map).mul ((hψ_cd.of_le (by norm_num)).comp contDiff_snd |>.contDiffOn)
    have hF1_cd1 : ContDiffOn ℝ 1 F1.uncurry U2 :=
      (hf1W.comp
        (pairToPoint2DCLM.contDiff.contDiffOn.congr fun z _ ↦ (pairToPoint2DCLM_apply z).symm)
        hU2_map).mul ((hψ_cd.of_le (by norm_num)).comp contDiff_snd |>.contDiffOn)
    let Y : ℝ → ℂ := fun x ↦ ∫ y in c..d, F0 x y
    let V : ℝ → ℂ := fun x ↦ ∫ y in c..d, F1 x y
    let V' : ℝ → ℂ := fun x ↦ ∫ y in c..d, F2 x y
    have hseg_U2 : ∀ x ∈ Icc a b, {x} ×ˢ [[c, d]] ⊆ U2 := fun x hx z hz ↦ by
      rw [mem_prod, mem_singleton_iff, uIcc_of_le hcd.le] at hz
      have hmem : point2D z.1 z.2 ∈ closedRect a b c d :=
        ⟨hz.1 ▸ hx.1, hz.1 ▸ hx.2, hz.2.1, hz.2.2⟩
      exact show pairToPoint2DCLM z ∈ W by rw [pairToPoint2DCLM_apply]; exact hsubW hmem
    have hdY : ∀ x ∈ Icc a b, HasDerivAt Y (V x) x := fun x hx ↦ by
      have hfd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU2o hF0_cd1
        (hseg_U2 x hx)).2
      have hcongr : ∀ y ∈ [[c, d]], fderiv ℝ F0.uncurry (x, y) (1, 0) = F1 x y := fun y hy ↦ by
        rw [uIcc_of_le hcd.le] at hy
        have hxy : (x, y) ∈ U2 := hseg_U2 x hx ⟨rfl, by rwa [uIcc_of_le hcd.le]⟩
        have hf0 : HasFDerivAt F0.uncurry (fderiv ℝ F0.uncurry (x, y)) (x, y) :=
          ((hF0_cd1.differentiableOn one_ne_zero _ hxy).differentiableAt
            (hU2o.mem_nhds hxy)).hasFDerivAt
        have harg : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
        have hslice := hf0.comp_hasDerivAt x harg
        have hslice2 := (hasDerivAt_slice_x
          ((hw _ ⟨hx.1, hx.2, hy.1, hy.2⟩).differentiableAt (by norm_num))).mul_const (ψ y)
        exact hslice.unique hslice2
      simpa [Y, V, intervalIntegral.integral_congr hcongr] using hfd
    have hdV : ∀ x ∈ Icc a b, HasDerivAt V (V' x) x := fun x hx ↦ by
      have hfd := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU2o hF1_cd1
        (hseg_U2 x hx)).2
      have hcongr : ∀ y ∈ [[c, d]], fderiv ℝ F1.uncurry (x, y) (1, 0) = F2 x y := fun y hy ↦ by
        rw [uIcc_of_le hcd.le] at hy
        have hxy : (x, y) ∈ U2 := hseg_U2 x hx ⟨rfl, by rwa [uIcc_of_le hcd.le]⟩
        have hf1 : HasFDerivAt F1.uncurry (fderiv ℝ F1.uncurry (x, y)) (x, y) :=
          ((hF1_cd1.differentiableOn one_ne_zero _ hxy).differentiableAt
            (hU2o.mem_nhds hxy)).hasFDerivAt
        have harg : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) x :=
          (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
        have hslice := hf1.comp_hasDerivAt x harg
        have hslice2 := (hasDerivAt_normalDeriv_e₁_slice_x
          (hw _ ⟨hx.1, hx.2, hy.1, hy.2⟩)).mul_const (ψ y)
        exact hslice.unique hslice2
      simpa [V, V', intervalIntegral.integral_congr hcongr] using hfd
    have hODE : ∀ x ∈ Icc a b, V' x = (((μ ^ 2 - k ^ 2 : ℝ) : ℂ)) * Y x := by
      intro x hx
      have hpde_x : ∀ y ∈ [[c, d]], F2 x y =
          -((k : ℂ) ^ 2 * w (point2D x y) * ψ y) -
            normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y) * ψ y := fun y hy ↦ by
        rw [uIcc_of_le hcd.le] at hy
        have hp : point2D x y ∈ closedRect a b c d := ⟨hx.1, hx.2, hy.1, hy.2⟩
        have hsum := laplacian_eq_partial_sum (hw _ hp)
        have hzero := hpde_closed _ hp
        linear_combination (hzero - hsum) * ψ y
      have hibp_y : (∫ y in c..d,
          normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y) * ψ y) =
          -((μ : ℂ) ^ 2 * Y x) := by
        let ψ' : ℝ → ℂ := fun y ↦ ((μ * Real.cos (μ * (y - c)) : ℝ) : ℂ)
        let ψ'' : ℝ → ℂ := fun y ↦ ((-(μ ^ 2 * Real.sin (μ * (y - c))) : ℝ) : ℂ)
        have hd_ψ : ∀ y ∈ [[c, d]], HasDerivAt ψ (ψ' y) y :=
          fun y _ ↦ hasDerivAt_sin_y μ y
        have hd_ψ' : ∀ y ∈ [[c, d]], HasDerivAt ψ' (ψ'' y) y :=
          fun y _ ↦ hasDerivAt_cos_y μ y
        have hd_w : ∀ y ∈ [[c, d]], HasDerivAt (fun t ↦ w (point2D x t))
            (normalDeriv w e₂ (point2D x y)) y := fun y hy ↦ by
          rw [uIcc_of_le hcd.le] at hy
          exact hasDerivAt_slice_y ((hw _ ⟨hx.1, hx.2, hy.1, hy.2⟩).differentiableAt (by norm_num))
        have hd_wy : ∀ y ∈ [[c, d]], HasDerivAt (fun t ↦ normalDeriv w e₂ (point2D x t))
            (normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y)) y := fun y hy ↦ by
          rw [uIcc_of_le hcd.le] at hy
          exact hasDerivAt_normalDeriv_e₂_slice_y (hw _ ⟨hx.1, hx.2, hy.1, hy.2⟩)
        have hcx : Continuous fun t : ℝ ↦ point2D x t :=
          continuous_pairToPoint2D.comp (continuous_const.prodMk continuous_id)
        have hi_wy : IntervalIntegrable (fun t ↦ normalDeriv w e₂ (point2D x t)) volume c d := by
          refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hcd.le]
          exact hw2_c.comp hcx.continuousOn fun _ ht ↦ ⟨hx.1, hx.2, ht.1, ht.2⟩
        have hi_wyy : IntervalIntegrable
            (fun t ↦ normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x t)) volume c d := by
          refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hcd.le]
          exact hw22_c.comp hcx.continuousOn fun _ ht ↦ ⟨hx.1, hx.2, ht.1, ht.2⟩
        have hi_ψ' : IntervalIntegrable ψ' volume c d :=
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.mul
              (continuous_id.sub continuous_const))))).intervalIntegrable c d
        have hi_ψ'' : IntervalIntegrable ψ'' volume c d :=
          (Complex.continuous_ofReal.comp (Continuous.neg (continuous_const.mul
            (Real.continuous_sin.comp (continuous_const.mul
              (continuous_id.sub continuous_const)))))).intervalIntegrable c d
        have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_ψ hd_wy hi_ψ' hi_wyy
        have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_w hd_ψ' hi_wy hi_ψ''
        have hψc : ψ c = 0 := by simp [ψ]
        have hψd : ψ d = 0 := by
          simp only [ψ, show μ = verticalFreq c d ℓ from rfl, sin_top_eq_zero hcd ℓ,
            Complex.ofReal_zero]
        have hwc : w (point2D x c) = 0 := hy_bot x hx
        have hwd : w (point2D x d) = 0 := hy_top x hx
        have h1 : (∫ y in c..d,
            normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y) * ψ y) =
            -∫ y in c..d, ψ' y * normalDeriv w e₂ (point2D x y) := by
          have hc_mul : ∀ y ∈ [[c, d]],
              normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y) * ψ y =
                ψ y * normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y) :=
            fun _ _ ↦ mul_comm _ _
          rw [intervalIntegral.integral_congr hc_mul, hibp1, hψc, hψd]
          simp
        have h2 : (∫ y in c..d, ψ' y * normalDeriv w e₂ (point2D x y)) =
            (μ : ℂ) ^ 2 * Y x := by
          have hc_mul : ∀ y ∈ [[c, d]],
              ψ' y * normalDeriv w e₂ (point2D x y) = normalDeriv w e₂ (point2D x y) * ψ' y :=
            fun _ _ ↦ mul_comm _ _
          have hc_ψ'' : ∀ y ∈ [[c, d]], w (point2D x y) * ψ'' y =
              -((μ : ℂ) ^ 2 * F0 x y) := fun y _ ↦ by
            simp only [ψ'', F0, ψ]; push_cast; ring
          rw [← intervalIntegral.integral_congr hc_mul] at hibp2
          have hbd0 : w (point2D x d) * ψ' d - w (point2D x c) * ψ' c = 0 := by
            simp [hwc, hwd]
          rw [hbd0, zero_sub, intervalIntegral.integral_congr hc_ψ''] at hibp2
          simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at hibp2
          exact neg_inj.mp hibp2.symm
        rw [h1, h2]
      have hcx : Continuous fun t : ℝ ↦ point2D x t :=
        continuous_pairToPoint2D.comp (continuous_const.prodMk continuous_id)
      have hmap_x : MapsTo (fun t ↦ point2D x t) (Icc c d) (closedRect a b c d) :=
        fun _ ht ↦ ⟨hx.1, hx.2, ht.1, ht.2⟩
      have hi_k : IntervalIntegrable (fun y ↦ -((k : ℂ) ^ 2 * w (point2D x y) * ψ y))
          volume c d := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hcd.le]
        exact ContinuousOn.neg <| (continuousOn_const.mul
          (hw_c.comp hcx.continuousOn hmap_x)).mul hψ_cd.continuous.continuousOn
      have hi_wyyψ : IntervalIntegrable
          (fun y ↦ normalDeriv (fun r ↦ normalDeriv w e₂ r) e₂ (point2D x y) * ψ y)
          volume c d := by
        refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hcd.le]
        exact (hw22_c.comp hcx.continuousOn hmap_x).mul hψ_cd.continuous.continuousOn
      change (∫ y in c..d, F2 x y) = _
      rw [intervalIntegral.integral_congr hpde_x, intervalIntegral.integral_sub hi_k hi_wyyψ,
        hibp_y]
      have hkY : (∫ y in c..d, -((k : ℂ) ^ 2 * w (point2D x y) * ψ y)) = -(k : ℂ) ^ 2 * Y x := by
        have hc : ∀ y ∈ [[c, d]], -((k : ℂ) ^ 2 * w (point2D x y) * ψ y) =
            -((k : ℂ) ^ 2 * F0 x y) := fun _ _ ↦ by simp [F0, mul_assoc]
        rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg,
          intervalIntegral.integral_const_mul]
        simp only [Y]; ring
      rw [hkY]; push_cast; ring
    have hY_xc : Y x_c = 0 := intervalIntegral_eq_zero_of_forall fun y hy ↦ by
      rw [uIcc_of_le hcd.le] at hy; simp [F0, h_tr y hy]
    have hV_xc : V x_c = 0 := intervalIntegral_eq_zero_of_forall fun y hy ↦ by
      rw [uIcc_of_le hcd.le] at hy; simp [F1, h_fl y hy]
    set C := |μ ^ 2 - k ^ 2|
    intro x hx
    rcases le_total x_c x with hge | hle
    · have hmax := TauCeti.max_norm_le_exp_of_second_order (a := x_c) (b := b) (C := C)
        (fun s hs ↦ (hdY s ⟨hxc.1.trans hs.1, hs.2⟩).hasDerivWithinAt)
        (fun s hs ↦ (hdV s ⟨hxc.1.trans hs.1, hs.2⟩).hasDerivWithinAt)
        (fun s hs ↦ by
          rw [hODE s ⟨hxc.1.trans hs.1, hs.2⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs])
        ⟨hge, hx.2⟩
      simp only [hY_xc, hV_xc, norm_zero, max_self, zero_mul] at hmax
      exact norm_le_zero_iff.mp ((le_max_left _ _).trans hmax)
    · let Yb : ℝ → ℂ := fun t ↦ Y (-t)
      let Vb : ℝ → ℂ := fun t ↦ -V (-t)
      let Vb' : ℝ → ℂ := fun t ↦ V' (-t)
      have hdYb : ∀ s ∈ Icc (-x_c) (-a), HasDerivWithinAt Yb (Vb s) (Icc (-x_c) (-a)) s := by
        intro s hs
        have hmem : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, hxc.2]⟩
        have hc := (hdY (-s) hmem).scomp s (hasDerivAt_neg s)
        simpa [Yb, Vb, Function.comp_def] using hc.hasDerivWithinAt
      have hdVb : ∀ s ∈ Icc (-x_c) (-a), HasDerivWithinAt Vb (Vb' s) (Icc (-x_c) (-a)) s := by
        intro s hs
        have hmem : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, hxc.2]⟩
        have hc := ((hdV (-s) hmem).scomp s (hasDerivAt_neg s)).neg
        simpa [Vb, Vb', Function.comp_def, Pi.neg_def] using hc.hasDerivWithinAt
      have hmax := TauCeti.max_norm_le_exp_of_second_order (a := -x_c) (b := -a) (C := C)
        hdYb hdVb
        (fun s hs ↦ by
          have hmem : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, hxc.2]⟩
          simp only [Yb, Vb', hODE (-s) hmem, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact le_rfl)
        (t := -x) ⟨by linarith, by linarith [hx.1]⟩
      simp only [Yb, Vb, neg_neg, hY_xc, hV_xc, neg_zero, norm_zero, max_self, zero_mul] at hmax
      exact norm_le_zero_iff.mp ((le_max_left _ _).trans hmax)
  intro p hp
  have hx : p 0 ∈ Icc a b := ⟨hp.1, hp.2.1⟩
  have hslice_c : ContinuousOn (fun y ↦ w (point2D (p 0) y)) (Icc c d) :=
    hw_c.comp (continuous_pairToPoint2D.comp (continuous_const.prodMk continuous_id)).continuousOn
      fun _ hy ↦ ⟨hx.1, hx.2, hy.1, hy.2⟩
  have hre_c : ContinuousOn (fun y ↦ (w (point2D (p 0) y)).re) (Icc c d) :=
    Complex.continuous_re.comp_continuousOn hslice_c
  have him_c : ContinuousOn (fun y ↦ (w (point2D (p 0) y)).im) (Icc c d) :=
    Complex.continuous_im.comp_continuousOn hslice_c
  have integrableOn_of_cont : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc c d) →
      IntegrableOn g (Ioc c d) volume := fun hg ↦
    hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpart_sin : ∀ (L : ℂ →L[ℝ] ℝ) (hL_real : ∀ (z : ℂ) (r : ℝ), L (z * (r : ℂ)) = L z * r)
      (ℓ : ℕ), 0 < ℓ → (∫ y in c..d, L (w (point2D (p 0) y)) *
        Real.sin ((ℓ : ℝ) * Real.pi * (y - c) / (d - c))) = 0 := by
    intro L hL_real ℓ hℓ
    have hL0 := congrArg L (hmode_zero ℓ hℓ (p 0) hx)
    rw [map_zero, ← L.intervalIntegral_comp_comm] at hL0
    · refine (intervalIntegral.integral_congr fun y _ ↦ ?_).trans hL0
      exact (hL_real _ _).symm
    · refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le hcd.le]
      exact hslice_c.mul (Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp ((continuous_const.mul
          (continuous_id.sub continuous_const)).div_const _))).continuousOn
  have hre_zero := eqOn_zero_Icc_of_ae_restrict_Ioc hcd hre_c
    (TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (integrableOn_of_cont hre_c)
      (hpart_sin Complex.reCLM fun z r ↦ by
        simp [Complex.reCLM_apply, Complex.mul_re]))
    (p 1) ⟨hp.2.2.1, hp.2.2.2⟩
  have him_zero := eqOn_zero_Icc_of_ae_restrict_Ioc hcd him_c
    (TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (integrableOn_of_cont him_c)
      (hpart_sin Complex.imCLM fun z r ↦ by
        simp [Complex.imCLM_apply, Complex.mul_im]))
    (p 1) ⟨hp.2.2.1, hp.2.2.2⟩
  rw [← point2D_eta p]
  exact Complex.ext hre_zero him_zero

private lemma im_lhs_helmholtz_eq_zero {a b c d k : ℝ} (hab : a < b) (hcd : c < d)
    {w : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hw_reg : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 w p)
    (hw_pde_open : ∀ p ∈ openRect a b c d, helmholtzPdeOp (k : ℂ) w p = 0) :
    (∫ x in a..b, ∫ y in c..d,
      starRingEnd ℂ (w (point2D x y)) * Δ w (point2D x y)).im = 0 := by
  obtain ⟨hw_c, _, _, _, _, hwΔ_c⟩ := contDiffOn_closedRect_of_contDiffAt hw_reg
  have hw_pde_closed : ∀ p ∈ closedRect a b c d, Δ w p = -(k : ℂ) ^ 2 * w p := by
    have hc : ContinuousOn (fun p ↦ Δ w p + (k : ℂ) ^ 2 * w p) (closedRect a b c d) :=
      hwΔ_c.add (continuousOn_const.mul hw_c)
    have h0 := eqOn_closedRect_of_openRect hab hcd hc continuousOn_const hw_pde_open
    exact fun p hp ↦ by linear_combination h0 p hp
  have hcongr : ∀ x ∈ [[a, b]],
      (∫ y in c..d, starRingEnd ℂ (w (point2D x y)) * Δ w (point2D x y)) =
      -((k ^ 2 * ∫ y in c..d, ‖w (point2D x y)‖ ^ 2 : ℝ) : ℂ) := fun x hx' ↦ by
    rw [uIcc_of_le hab.le] at hx'
    have hc : ∀ y ∈ [[c, d]],
        starRingEnd ℂ (w (point2D x y)) * Δ w (point2D x y) =
        -(((k ^ 2 * ‖w (point2D x y)‖ ^ 2 : ℝ) : ℂ)) := fun y hy' ↦ by
      rw [uIcc_of_le hcd.le] at hy'
      rw [hw_pde_closed _ ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩]
      have hsq : w (point2D x y) * starRingEnd ℂ (w (point2D x y)) =
          ((‖w (point2D x y)‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; ring
      rw [Complex.ofReal_mul, Complex.ofReal_pow]
      linear_combination -((k : ℂ) ^ 2) * hsq
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_neg]
    simp_rw [Complex.ofReal_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg,
    intervalIntegral.integral_ofReal, Complex.neg_im, Complex.ofReal_im, neg_zero]

private lemma helmholtzPdeOp_sub_eq_zero {a b c d k : ℝ} {f u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu_reg : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 u p)
    (hv_reg : ∀ p ∈ closedRect a b c d, ContDiffAt ℝ 2 v p)
    (hu_pde : ∀ p ∈ openRect a b c d, helmholtzPdeOp (k : ℂ) u p = f p)
    (hv_pde : ∀ p ∈ openRect a b c d, helmholtzPdeOp (k : ℂ) v p = f p) :
    ∀ p ∈ openRect a b c d, helmholtzPdeOp (k : ℂ) (u - v) p = 0 := fun p hp ↦ by
  have hpc := openRect_subset_closedRect a b c d hp
  have hd : Δ (u - v) p = Δ u p - Δ v p := (hu_reg p hpc).laplacian_sub (hv_reg p hpc)
  have hup := hu_pde p hp; have hvp := hv_pde p hp
  simp only [helmholtzPdeOp_def] at hup hvp ⊢
  have hw_sub : (u - v) p = u p - v p := rfl
  linear_combination hd + hup - hvp + (k : ℂ) ^ 2 * hw_sub

private lemma integral_const_mul_ofReal_mul {a b k : ℝ} (s : ℂ) {g : ℝ → ℂ} {φ : ℝ → ℝ}
    (hc : ∀ y ∈ [[a, b]], g y = s * (((k * φ y : ℝ) : ℂ))) :
    (∫ y in a..b, g y) = s * (((k * ∫ y in a..b, φ y : ℝ) : ℂ)) := by
  rw [intervalIntegral.integral_congr hc]
  simp_rw [Complex.ofReal_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal]

private lemma integral_eq_zero_of_helmholtz_green_im {a b c d : ℝ} {lhs bx by_ : ℂ}
    {g : ℝ → ℝ → ℝ} {k Ival : ℝ} (hk : k ≠ 0) (hlhs : lhs.im = 0)
    (hgreen : lhs = bx + by_ - ∫ x in a..b, ∫ y in c..d, ((g x y : ℝ) : ℂ))
    (hbx : bx = -I * (((k * Ival : ℝ) : ℂ))) (hby : by_ = 0) :
    Ival = 0 := by
  rw [hby, hbx, add_zero] at hgreen
  simp_rw [intervalIntegral.integral_ofReal] at hgreen
  have him := congrArg Complex.im hgreen
  rw [hlhs] at him
  simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, neg_mul, Complex.neg_im,
    Complex.I_mul_im, Complex.ofReal_re] at him
  exact (mul_eq_zero.mp (neg_eq_zero.mp him.symm)).resolve_left hk

/-- Imaginary-part boundary flux identity and full classical `C²` uniqueness for Després' left
Helmholtz subproblem `IsDespresLeftSubproblemSol` whenever `k ≠ 0` (`x₀ < x₁ ≤ x₂`, `y₀ < y₁`). -/
theorem IsDespresLeftSubproblemSol.unique {x₀ x₁ x₂ y₀ y₁ k : ℝ}
    (hx₁ : x₀ < x₁) (hx₂ : x₁ ≤ x₂) (hy : y₀ < y₁) (hk : k ≠ 0)
    {f g u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsDespresLeftSubproblemSol x₀ x₁ x₂ y₀ y₁ k f g u)
    (hv : IsDespresLeftSubproblemSol x₀ x₁ x₂ y₀ y₁ k f g v) :
    ∀ p ∈ closedRect x₀ x₁ y₀ y₁, u p = v p := by
  let w : EuclideanSpace ℝ (Fin 2) → ℂ := u - v
  have hw_reg : ∀ p ∈ closedRect x₀ x₁ y₀ y₁, ContDiffAt ℝ 2 w p :=
    fun p hp ↦ (hu.reg p hp).sub (hv.reg p hp)
  obtain ⟨hw_c, _, _, _, _, _⟩ := contDiffOn_closedRect_of_contDiffAt hw_reg
  have hw_pde_open : ∀ p ∈ openRect x₀ x₁ y₀ y₁, helmholtzPdeOp (k : ℂ) w p = 0 :=
    helmholtzPdeOp_sub_eq_zero hu.reg hv.reg hu.pde hv.pde
  have hgreen := rect_green_first_identity hx₁.le hy.le hw_reg
  have hlhs_im := im_lhs_helmholtz_eq_zero hx₁ hy hw_reg hw_pde_open
  have hy_bot : ∀ x ∈ Icc x₀ x₁, w (point2D x y₀) = 0 := fun x hx' ↦ by
    have hp : point2D x y₀ ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨hx'.1, hx'.2, le_rfl, hy.le⟩, mem_rectBoundary_iff.mpr
        ⟨⟨hx'.1, hx'.2.trans hx₂, le_rfl, hy.le⟩, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    simp [w, hu.bc_outer _ hp, hv.bc_outer _ hp]
  have hy_top : ∀ x ∈ Icc x₀ x₁, w (point2D x y₁) = 0 := fun x hx' ↦ by
    have hp : point2D x y₁ ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨hx'.1, hx'.2, hy.le, le_rfl⟩, mem_rectBoundary_iff.mpr
        ⟨⟨hx'.1, hx'.2.trans hx₂, hy.le, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩⟩
    simp [w, hu.bc_outer _ hp, hv.bc_outer _ hp]
  have hy_bd : (∫ x in x₀..x₁,
      (starRingEnd ℂ (w (point2D x y₁)) * normalDeriv w e₂ (point2D x y₁) -
        starRingEnd ℂ (w (point2D x y₀)) * normalDeriv w e₂ (point2D x y₀))) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ by
      rw [uIcc_of_le hx₁.le] at hx'; simp [hy_bot x hx', hy_top x hx']
  have hrob : ∀ y ∈ Icc y₀ y₁,
      normalDeriv w e₁ (point2D x₁ y) = -I * (k : ℂ) * w (point2D x₁ y) := fun y hy' ↦ by
    have hseg : point2D x₁ y ∈ interfaceSeg x₁ y₀ y₁ := ⟨rfl, hy'.1, hy'.2⟩
    have hp1 : point2D x₁ y ∈ closedRect x₀ x₁ y₀ y₁ := ⟨hx₁.le, le_rfl, hy'.1, hy'.2⟩
    have hd := fderiv_sub ((hu.reg _ hp1).differentiableAt (by norm_num))
      ((hv.reg _ hp1).differentiableAt (by norm_num))
    have hdiff := sub_eq_zero.mpr ((hu.bc_robin _ hseg).trans (hv.bc_robin _ hseg).symm)
    have hnd : normalDeriv w n₁ (point2D x₁ y) =
        normalDeriv u n₁ (point2D x₁ y) - normalDeriv v n₁ (point2D x₁ y) := by
      simp [w, normalDeriv_def, hd]
    change normalDeriv w n₁ (point2D x₁ y) = _
    change _ = (0 : ℂ) at hdiff
    have hw_sub : w (point2D x₁ y) = u (point2D x₁ y) - v (point2D x₁ y) := rfl
    linear_combination hnd + hdiff + I * (k : ℂ) * hw_sub
  have hx_bd : (∫ y in y₀..y₁,
      (starRingEnd ℂ (w (point2D x₁ y)) * normalDeriv w e₁ (point2D x₁ y) -
        starRingEnd ℂ (w (point2D x₀ y)) * normalDeriv w e₁ (point2D x₀ y))) =
      -I * (((k * ∫ y in y₀..y₁, ‖w (point2D x₁ y)‖ ^ 2 : ℝ) : ℂ)) := by
    refine integral_const_mul_ofReal_mul (-I) fun y hy' ↦ ?_
    rw [uIcc_of_le hy.le] at hy'
    have hleft : point2D x₀ y ∈ closedRect x₀ x₁ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨le_rfl, hx₁.le, hy'.1, hy'.2⟩, mem_rectBoundary_iff.mpr
        ⟨⟨le_rfl, hx₁.le.trans hx₂, hy'.1, hy'.2⟩, Or.inl rfl⟩⟩
    have hw0 : w (point2D x₀ y) = 0 := by simp [w, hu.bc_outer _ hleft, hv.bc_outer _ hleft]
    rw [hw0, map_zero, zero_mul, sub_zero, hrob y hy']
    have hc : w (point2D x₁ y) * starRingEnd ℂ (w (point2D x₁ y)) =
        ((‖w (point2D x₁ y)‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; ring
    rw [Complex.ofReal_mul]
    linear_combination (-I * (k : ℂ)) * hc
  have hint_zero : (∫ y in y₀..y₁, ‖w (point2D x₁ y)‖ ^ 2) = 0 :=
    integral_eq_zero_of_helmholtz_green_im hk hlhs_im hgreen hx_bd hy_bd
  have hcy : Continuous fun t : ℝ ↦ point2D x₁ t :=
    continuous_pairToPoint2D.comp (continuous_const.prodMk continuous_id)
  have hmap_y : MapsTo (fun t ↦ point2D x₁ t) (Icc y₀ y₁) (closedRect x₀ x₁ y₀ y₁) :=
    fun _ hy' ↦ ⟨hx₁.le, le_rfl, hy'.1, hy'.2⟩
  have hc_norm : ContinuousOn (fun y ↦ ‖w (point2D x₁ y)‖ ^ 2) (Icc y₀ y₁) :=
    (continuous_norm.comp_continuousOn <| hw_c.comp hcy.continuousOn hmap_y).pow 2
  have htr_zero : ∀ y ∈ Icc y₀ y₁, w (point2D x₁ y) = 0 := fun y hy' ↦
    norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      eq_zero_on_Icc_of_intervalIntegral_eq_zero hy hc_norm (fun _ _ ↦ sq_nonneg _) hint_zero y hy'
  have hfl_zero : ∀ y ∈ Icc y₀ y₁, normalDeriv w e₁ (point2D x₁ y) = 0 := fun y hy' ↦ by
    rw [hrob y hy', htr_zero y hy', mul_zero]
  exact fun p hp ↦ sub_eq_zero.mp <|
    eq_zero_closedRect_of_helmholtz_cauchy_line hx₁.le hy ⟨hx₁.le, le_rfl⟩ hw_reg hw_pde_open
      hy_bot hy_top htr_zero hfl_zero p hp

/-- Full classical `C²` uniqueness for Després' right Helmholtz subproblem
`IsDespresRightSubproblemSol` whenever `k ≠ 0` (`x₀ ≤ x₁ < x₂`, `y₀ < y₁`). -/
theorem IsDespresRightSubproblemSol.unique {x₀ x₁ x₂ y₀ y₁ k : ℝ}
    (hx₀ : x₀ ≤ x₁) (hx₂ : x₁ < x₂) (hy : y₀ < y₁) (hk : k ≠ 0)
    {f g u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsDespresRightSubproblemSol x₀ x₁ x₂ y₀ y₁ k f g u)
    (hv : IsDespresRightSubproblemSol x₀ x₁ x₂ y₀ y₁ k f g v) :
    ∀ p ∈ closedRect x₁ x₂ y₀ y₁, u p = v p := by
  let w : EuclideanSpace ℝ (Fin 2) → ℂ := u - v
  have hw_reg : ∀ p ∈ closedRect x₁ x₂ y₀ y₁, ContDiffAt ℝ 2 w p :=
    fun p hp ↦ (hu.reg p hp).sub (hv.reg p hp)
  obtain ⟨hw_c, _, _, _, _, _⟩ := contDiffOn_closedRect_of_contDiffAt hw_reg
  have hw_pde_open : ∀ p ∈ openRect x₁ x₂ y₀ y₁, helmholtzPdeOp (k : ℂ) w p = 0 :=
    helmholtzPdeOp_sub_eq_zero hu.reg hv.reg hu.pde hv.pde
  have hgreen := rect_green_first_identity hx₂.le hy.le hw_reg
  have hlhs_im := im_lhs_helmholtz_eq_zero hx₂ hy hw_reg hw_pde_open
  have hy_bot : ∀ x ∈ Icc x₁ x₂, w (point2D x y₀) = 0 := fun x hx' ↦ by
    have hp : point2D x y₀ ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨hx'.1, hx'.2, le_rfl, hy.le⟩, mem_rectBoundary_iff.mpr
        ⟨⟨hx₀.trans hx'.1, hx'.2, le_rfl, hy.le⟩, Or.inr (Or.inr (Or.inl rfl))⟩⟩
    simp [w, hu.bc_outer _ hp, hv.bc_outer _ hp]
  have hy_top : ∀ x ∈ Icc x₁ x₂, w (point2D x y₁) = 0 := fun x hx' ↦ by
    have hp : point2D x y₁ ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨hx'.1, hx'.2, hy.le, le_rfl⟩, mem_rectBoundary_iff.mpr
        ⟨⟨hx₀.trans hx'.1, hx'.2, hy.le, le_rfl⟩, Or.inr (Or.inr (Or.inr rfl))⟩⟩
    simp [w, hu.bc_outer _ hp, hv.bc_outer _ hp]
  have hy_bd : (∫ x in x₁..x₂,
      (starRingEnd ℂ (w (point2D x y₁)) * normalDeriv w e₂ (point2D x y₁) -
        starRingEnd ℂ (w (point2D x y₀)) * normalDeriv w e₂ (point2D x y₀))) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ by
      rw [uIcc_of_le hx₂.le] at hx'; simp [hy_bot x hx', hy_top x hx']
  have hrob : ∀ y ∈ Icc y₀ y₁,
      normalDeriv w e₁ (point2D x₁ y) = I * (k : ℂ) * w (point2D x₁ y) := fun y hy' ↦ by
    have hseg : point2D x₁ y ∈ interfaceSeg x₁ y₀ y₁ := ⟨rfl, hy'.1, hy'.2⟩
    have hp2 : point2D x₁ y ∈ closedRect x₁ x₂ y₀ y₁ := ⟨le_rfl, hx₂.le, hy'.1, hy'.2⟩
    have hd := fderiv_sub ((hu.reg _ hp2).differentiableAt (by norm_num))
      ((hv.reg _ hp2).differentiableAt (by norm_num))
    have hdiff := sub_eq_zero.mpr ((hu.bc_robin _ hseg).trans (hv.bc_robin _ hseg).symm)
    have hnd : normalDeriv w n₂ (point2D x₁ y) =
        normalDeriv u n₂ (point2D x₁ y) - normalDeriv v n₂ (point2D x₁ y) := by
      simp [w, normalDeriv_def, hd]
    simp only [n₂_def, normalDeriv_neg] at hnd hdiff
    change _ = (0 : ℂ) at hdiff
    have hw_sub : w (point2D x₁ y) = u (point2D x₁ y) - v (point2D x₁ y) := rfl
    linear_combination -hnd - hdiff - I * (k : ℂ) * hw_sub
  have hx_bd : (∫ y in y₀..y₁,
      (starRingEnd ℂ (w (point2D x₂ y)) * normalDeriv w e₁ (point2D x₂ y) -
        starRingEnd ℂ (w (point2D x₁ y)) * normalDeriv w e₁ (point2D x₁ y))) =
      -I * (((k * ∫ y in y₀..y₁, ‖w (point2D x₁ y)‖ ^ 2 : ℝ) : ℂ)) := by
    refine integral_const_mul_ofReal_mul (-I) fun y hy' ↦ ?_
    rw [uIcc_of_le hy.le] at hy'
    have hright : point2D x₂ y ∈ closedRect x₁ x₂ y₀ y₁ ∩ rectBoundary x₀ x₂ y₀ y₁ :=
      ⟨⟨hx₂.le, le_rfl, hy'.1, hy'.2⟩, mem_rectBoundary_iff.mpr
        ⟨⟨hx₀.trans hx₂.le, le_rfl, hy'.1, hy'.2⟩, Or.inr (Or.inl rfl)⟩⟩
    have hw2 : w (point2D x₂ y) = 0 := by simp [w, hu.bc_outer _ hright, hv.bc_outer _ hright]
    rw [hw2, map_zero, zero_mul, zero_sub, hrob y hy']
    have hc : w (point2D x₁ y) * starRingEnd ℂ (w (point2D x₁ y)) =
        ((‖w (point2D x₁ y)‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; ring
    rw [Complex.ofReal_mul]
    linear_combination (-I * (k : ℂ)) * hc
  have hint_zero : (∫ y in y₀..y₁, ‖w (point2D x₁ y)‖ ^ 2) = 0 :=
    integral_eq_zero_of_helmholtz_green_im hk hlhs_im hgreen hx_bd hy_bd
  have hcy : Continuous fun t : ℝ ↦ point2D x₁ t :=
    continuous_pairToPoint2D.comp (continuous_const.prodMk continuous_id)
  have hmap_y : MapsTo (fun t ↦ point2D x₁ t) (Icc y₀ y₁) (closedRect x₁ x₂ y₀ y₁) :=
    fun _ hy' ↦ ⟨le_rfl, hx₂.le, hy'.1, hy'.2⟩
  have hc_norm : ContinuousOn (fun y ↦ ‖w (point2D x₁ y)‖ ^ 2) (Icc y₀ y₁) :=
    (continuous_norm.comp_continuousOn <| hw_c.comp hcy.continuousOn hmap_y).pow 2
  have htr_zero : ∀ y ∈ Icc y₀ y₁, w (point2D x₁ y) = 0 := fun y hy' ↦
    norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
      eq_zero_on_Icc_of_intervalIntegral_eq_zero hy hc_norm (fun _ _ ↦ sq_nonneg _) hint_zero y hy'
  have hfl_zero : ∀ y ∈ Icc y₀ y₁, normalDeriv w e₁ (point2D x₁ y) = 0 := fun y hy' ↦ by
    rw [hrob y hy', htr_zero y hy', mul_zero]
  exact fun p hp ↦ sub_eq_zero.mp <|
    eq_zero_closedRect_of_helmholtz_cauchy_line hx₂.le hy ⟨le_rfl, hx₂.le⟩ hw_reg hw_pde_open
      hy_bot hy_top htr_zero hfl_zero p hp

/-! ### Section 7: Continuous Method of Difference Potentials Auxiliary Problem -/

/-- Classical `C²` solution of the continuous MDP auxiliary problem on `auxRect L = (-L, L)²`:
`Δ u + k² u = f` in `(-L, L)²`, homogeneous Dirichlet conditions `u(x, ±L) = 0` on the horizontal
walls, and first-order Sommerfeld radiation conditions `∂_x u(-L, y) - i k u(-L, y) = 0` and
`∂_x u(L, y) + i k u(L, y) = 0` on the vertical walls. -/
structure IsContinuousAuxProblemSol (L k : ℝ)
    (f u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop where
  reg : ∀ p ∈ closedRect (-L) L (-L) L, ContDiffAt ℝ 2 u p
  pde : ∀ p ∈ auxRect L, helmholtzPdeOp (k : ℂ) u p = f p
  bc_y_neg : ∀ x ∈ Icc (-L) L, u (point2D x (-L)) = 0
  bc_y_pos : ∀ x ∈ Icc (-L) L, u (point2D x L) = 0
  bc_x_neg : ∀ y ∈ Icc (-L) L,
    normalDeriv u e₁ (point2D (-L) y) - I * (k : ℂ) * u (point2D (-L) y) = 0
  bc_x_pos : ∀ y ∈ Icc (-L) L,
    normalDeriv u e₁ (point2D L y) + I * (k : ℂ) * u (point2D L y) = 0

/-- Paper-parameterized specialization of `IsContinuousAuxProblemSol` at `L = auxHalfWidth = 11/10`
(`[-1.1, 1.1]²` surrounding `baseSquare = (-1, 1)²`). -/
abbrev IsPaperAuxProblemSol (k : ℝ) (f u : EuclideanSpace ℝ (Fin 2) → ℂ) : Prop :=
  IsContinuousAuxProblemSol auxHalfWidth k f u

/-- Smooth non-degenerate witness profile `(x² - L²)² * sin(π (y + L) / (2 L))` satisfying all
homogeneous Sommerfeld/Dirichlet boundary conditions of `IsContinuousAuxProblemSol` and strictly
nonzero at the origin `(0, 0) ∈ baseSquare`. -/
noncomputable def auxWitnessSol (L : ℝ) : EuclideanSpace ℝ (Fin 2) → ℂ :=
  sineMode2D (-L) L 1 fun x ↦ (((x ^ 2 - L ^ 2) ^ 2 : ℝ) : ℂ)

/-- Non-vacuity of `IsContinuousAuxProblemSol` on real wavenumbers `k`: there exist smooth nonzero
functions `u` and smooth forcings `f` on `ℝ²` satisfying `IsContinuousAuxProblemSol L k f u`
with `u (0, 0) ≠ 0`. -/
theorem exists_nontrivial_continuousAuxProblemSol {L : ℝ} (hL : 0 < L) (k : ℝ) :
    ∃ f u : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ u ∧
      IsContinuousAuxProblemSol L k f u ∧ u (point2D 0 0) ≠ 0 := by
  let v : ℝ → ℂ := fun x ↦ (((x ^ 2 - L ^ 2) ^ 2 : ℝ) : ℂ)
  let u : EuclideanSpace ℝ (Fin 2) → ℂ := auxWitnessSol L
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := helmholtzPdeOp (k : ℂ) u
  have hv_top : ContDiff ℝ ⊤ v :=
    Complex.ofRealCLM.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).pow 2)
  have hu_top : ContDiff ℝ ⊤ u := contDiff_sineMode2D hv_top
  have hf_top : ContDiff ℝ ⊤ f :=
    ((hu_top.of_le (by simp) : ContDiff ℝ ⊤ u).laplacian (m := ⊤) (by simp)).add
      (contDiff_const.mul hu_top)
  have hd_v : ∀ x : ℝ, HasDerivAt v (((4 * x * (x ^ 2 - L ^ 2) : ℝ) : ℂ)) x := fun x ↦ by
    have hr : HasDerivAt (fun s : ℝ ↦ (s ^ 2 - L ^ 2) ^ 2) (4 * x * (x ^ 2 - L ^ 2)) x := by
      have hcomp := ((hasDerivAt_pow 2 x).sub_const (L ^ 2)).pow 2
      convert hcomp using 1
      ring
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hr
  have hnegL_lt : -L < L := by linarith
  refine ⟨f, u, hf_top, hu_top, ⟨fun p _ ↦ (hu_top.of_le (by simp)).contDiffAt,
    fun _ _ ↦ rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x _; simp [u, auxWitnessSol, sineMode2D]
  · intro x _
    have hsin : Real.sin (verticalFreq (-L) L 1 * (L - -L)) = 0 := sin_top_eq_zero hnegL_lt 1
    simp only [u, auxWitnessSol, sineMode2D, point2D_apply_one, hsin, Complex.ofReal_zero,
      mul_zero]
  · intro y _
    change normalDeriv (sineMode2D (-L) L 1 v) e₁ (point2D (-L) y) -
      I * (k : ℂ) * sineMode2D (-L) L 1 v (point2D (-L) y) = 0
    rw [normalDeriv_e₁_sineMode2D ((hv_top.of_le (by simp)).differentiable one_ne_zero)]
    simp only [point2D_apply_zero, (hd_v (-L)).deriv, sineMode2D, v]
    simp
  · intro y _
    change normalDeriv (sineMode2D (-L) L 1 v) e₁ (point2D L y) +
      I * (k : ℂ) * sineMode2D (-L) L 1 v (point2D L y) = 0
    rw [normalDeriv_e₁_sineMode2D ((hv_top.of_le (by simp)).differentiable one_ne_zero)]
    simp only [point2D_apply_zero, (hd_v L).deriv, sineMode2D, v]
    simp
  · simp only [u, auxWitnessSol, sineMode2D, point2D_apply_zero, point2D_apply_one]
    have harg : verticalFreq (-L) L 1 * (0 - -L) = Real.pi / 2 := by
      simp only [verticalFreq, Nat.cast_one, one_mul, sub_neg_eq_add, zero_add]
      field_simp [hL.ne']
      ring
    rw [harg, Real.sin_pi_div_two]
    simp [hL.ne']

/-- Instantiated non-vacuity of `IsPaperAuxProblemSol` (`L = 11 / 10`) on real wavenumbers `k`. -/
theorem exists_nontrivial_paperAuxProblemSol (k : ℝ) :
    ∃ f u : EuclideanSpace ℝ (Fin 2) → ℂ,
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ u ∧
      IsPaperAuxProblemSol k f u ∧ u (point2D 0 0) ≠ 0 :=
  exists_nontrivial_continuousAuxProblemSol (by norm_num [auxHalfWidth_def]) k

/-- Classical `C²` uniqueness for the continuous auxiliary problem `IsContinuousAuxProblemSol`
at every nonzero real wavenumber `k ≠ 0` (`L > 0`). -/
theorem IsContinuousAuxProblemSol.unique_of_ne_zero {L k : ℝ} (hL : 0 < L) (hk : k ≠ 0)
    {f u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsContinuousAuxProblemSol L k f u)
    (hv : IsContinuousAuxProblemSol L k f v) :
    ∀ p ∈ closedRect (-L) L (-L) L, u p = v p := by
  let w : EuclideanSpace ℝ (Fin 2) → ℂ := u - v
  have hw_reg : ∀ p ∈ closedRect (-L) L (-L) L, ContDiffAt ℝ 2 w p :=
    fun p hp ↦ (hu.reg p hp).sub (hv.reg p hp)
  have hnegL : -L < L := by linarith
  obtain ⟨hw_c, _, _, _, _, _⟩ := contDiffOn_closedRect_of_contDiffAt hw_reg
  have hw_pde_open : ∀ p ∈ openRect (-L) L (-L) L, helmholtzPdeOp (k : ℂ) w p = 0 :=
    helmholtzPdeOp_sub_eq_zero hu.reg hv.reg hu.pde hv.pde
  have hgreen := rect_green_first_identity hnegL.le hnegL.le hw_reg
  have hlhs_im := im_lhs_helmholtz_eq_zero hnegL hnegL hw_reg hw_pde_open
  have hy_bot : ∀ x ∈ Icc (-L) L, w (point2D x (-L)) = 0 :=
    fun x hx ↦ by simp [w, hu.bc_y_neg x hx, hv.bc_y_neg x hx]
  have hy_top : ∀ x ∈ Icc (-L) L, w (point2D x L) = 0 :=
    fun x hx ↦ by simp [w, hu.bc_y_pos x hx, hv.bc_y_pos x hx]
  have hy_bd : (∫ x in (-L)..L,
      (starRingEnd ℂ (w (point2D x L)) * normalDeriv w e₂ (point2D x L) -
        starRingEnd ℂ (w (point2D x (-L))) * normalDeriv w e₂ (point2D x (-L)))) = 0 :=
    intervalIntegral_eq_zero_of_forall fun x hx' ↦ by
      rw [uIcc_of_le hnegL.le] at hx'; simp [hy_bot x hx', hy_top x hx']
  have hrob_pos : ∀ y ∈ Icc (-L) L,
      normalDeriv w e₁ (point2D L y) = -I * (k : ℂ) * w (point2D L y) := fun y hy ↦ by
    have hpL : point2D L y ∈ closedRect (-L) L (-L) L := ⟨hnegL.le, le_rfl, hy.1, hy.2⟩
    have hd := fderiv_sub ((hu.reg _ hpL).differentiableAt (by norm_num))
      ((hv.reg _ hpL).differentiableAt (by norm_num))
    have hnd : normalDeriv w e₁ (point2D L y) =
        normalDeriv u e₁ (point2D L y) - normalDeriv v e₁ (point2D L y) := by
      simp [w, normalDeriv_def, hd]
    have hw_sub : w (point2D L y) = u (point2D L y) - v (point2D L y) := rfl
    linear_combination hnd + hu.bc_x_pos y hy - hv.bc_x_pos y hy + I * (k : ℂ) * hw_sub
  have hrob_neg : ∀ y ∈ Icc (-L) L,
      normalDeriv w e₁ (point2D (-L) y) = I * (k : ℂ) * w (point2D (-L) y) := fun y hy ↦ by
    have hpL : point2D (-L) y ∈ closedRect (-L) L (-L) L := ⟨le_rfl, hnegL.le, hy.1, hy.2⟩
    have hd := fderiv_sub ((hu.reg _ hpL).differentiableAt (by norm_num))
      ((hv.reg _ hpL).differentiableAt (by norm_num))
    have hnd : normalDeriv w e₁ (point2D (-L) y) =
        normalDeriv u e₁ (point2D (-L) y) - normalDeriv v e₁ (point2D (-L) y) := by
      simp [w, normalDeriv_def, hd]
    have hw_sub : w (point2D (-L) y) = u (point2D (-L) y) - v (point2D (-L) y) := rfl
    linear_combination hnd + hu.bc_x_neg y hy - hv.bc_x_neg y hy - I * (k : ℂ) * hw_sub
  have hx_bd : (∫ y in (-L)..L,
      (starRingEnd ℂ (w (point2D L y)) * normalDeriv w e₁ (point2D L y) -
        starRingEnd ℂ (w (point2D (-L) y)) * normalDeriv w e₁ (point2D (-L) y))) =
      -I * (((k * ∫ y in (-L)..L,
        (‖w (point2D L y)‖ ^ 2 + ‖w (point2D (-L) y)‖ ^ 2) : ℝ) : ℂ)) := by
    refine integral_const_mul_ofReal_mul (-I) fun y hy ↦ ?_
    rw [uIcc_of_le hnegL.le] at hy
    rw [hrob_pos y hy, hrob_neg y hy]
    have h1 : w (point2D L y) * starRingEnd ℂ (w (point2D L y)) =
        ((‖w (point2D L y)‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; ring
    have h2 : w (point2D (-L) y) * starRingEnd ℂ (w (point2D (-L) y)) =
        ((‖w (point2D (-L) y)‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; ring
    rw [Complex.ofReal_mul, Complex.ofReal_add]
    linear_combination (-I * (k : ℂ)) * (h1 + h2)
  have hint_zero : (∫ y in (-L)..L,
      (‖w (point2D L y)‖ ^ 2 + ‖w (point2D (-L) y)‖ ^ 2)) = 0 :=
    integral_eq_zero_of_helmholtz_green_im hk hlhs_im hgreen hx_bd hy_bd
  have hcL : Continuous fun t : ℝ ↦ point2D L t :=
    continuous_pairToPoint2D.comp (continuous_const.prodMk continuous_id)
  have hcmL : Continuous fun t : ℝ ↦ point2D (-L) t :=
    continuous_pairToPoint2D.comp (continuous_const.prodMk continuous_id)
  have hmapL : MapsTo (fun t ↦ point2D L t) (Icc (-L) L) (closedRect (-L) L (-L) L) :=
    fun _ hy ↦ ⟨hnegL.le, le_rfl, hy.1, hy.2⟩
  have hmapmL : MapsTo (fun t ↦ point2D (-L) t) (Icc (-L) L) (closedRect (-L) L (-L) L) :=
    fun _ hy ↦ ⟨le_rfl, hnegL.le, hy.1, hy.2⟩
  have hc_sum : ContinuousOn
      (fun y ↦ ‖w (point2D L y)‖ ^ 2 + ‖w (point2D (-L) y)‖ ^ 2) (Icc (-L) L) :=
    ((continuous_norm.comp_continuousOn <| hw_c.comp hcL.continuousOn hmapL).pow 2).add
    ((continuous_norm.comp_continuousOn <| hw_c.comp hcmL.continuousOn hmapmL).pow 2)
  have hsum_zero := eq_zero_on_Icc_of_intervalIntegral_eq_zero hnegL hc_sum
    (fun _ _ ↦ by positivity) hint_zero
  have htr_pos : ∀ y ∈ Icc (-L) L, w (point2D L y) = 0 := fun y hy ↦ by
    have h1 : ‖w (point2D L y)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖w (point2D L y)‖, sq_nonneg ‖w (point2D (-L) y)‖, hsum_zero y hy]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have hfl_pos : ∀ y ∈ Icc (-L) L, normalDeriv w e₁ (point2D L y) = 0 := fun y hy ↦ by
    rw [hrob_pos y hy, htr_pos y hy, mul_zero]
  exact fun p hp ↦ sub_eq_zero.mp <|
    eq_zero_closedRect_of_helmholtz_cauchy_line hnegL.le hnegL ⟨hnegL.le, le_rfl⟩ hw_reg
      hw_pde_open hy_bot hy_top htr_pos hfl_pos p hp

/-- Classical `C²` uniqueness for the continuous auxiliary problem `IsContinuousAuxProblemSol`
for **all** real wavenumbers `k ∈ ℝ` (`L > 0`). -/
theorem IsContinuousAuxProblemSol.unique {L k : ℝ} (hL : 0 < L)
    {f u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsContinuousAuxProblemSol L k f u)
    (hv : IsContinuousAuxProblemSol L k f v) :
    ∀ p ∈ closedRect (-L) L (-L) L, u p = v p := by
  by_cases hk : k = 0
  · subst hk
    let w : EuclideanSpace ℝ (Fin 2) → ℂ := u - v
    have hnegL : -L < L := by linarith
    have hw_reg : ∀ p ∈ closedRect (-L) L (-L) L, ContDiffAt ℝ 2 w p :=
      fun p hp ↦ (hu.reg p hp).sub (hv.reg p hp)
    obtain ⟨_, _, _, _, _, hwΔ_c⟩ := contDiffOn_closedRect_of_contDiffAt hw_reg
    have hw_pde : ∀ p ∈ closedRect (-L) L (-L) L, Δ w p = 0 :=
      eqOn_closedRect_of_openRect hnegL hnegL hwΔ_c continuousOn_const fun q hq ↦ by
        have hqc := openRect_subset_closedRect (-L) L (-L) L hq
        have hup := hu.pde q hq; have hvp := hv.pde q hq
        simp only [Complex.ofReal_zero, helmholtzPdeOp_zero] at hup hvp
        rw [(hu.reg q hqc).laplacian_sub (hv.reg q hqc), hup, hvp, sub_self]
    have hgreen := rect_green_first_identity hnegL.le hnegL.le hw_reg
    have hlhs : (∫ x in (-L)..L, ∫ y in (-L)..L,
        starRingEnd ℂ (w (point2D x y)) * Δ w (point2D x y)) = 0 :=
      intervalIntegral_eq_zero_of_forall fun x hx' ↦
        intervalIntegral_eq_zero_of_forall fun y hy' ↦ by
          rw [uIcc_of_le hnegL.le] at hx'; rw [uIcc_of_le hnegL.le] at hy'
          rw [hw_pde _ ⟨hx'.1, hx'.2, hy'.1, hy'.2⟩, mul_zero]
    have hy_bot : ∀ x ∈ Icc (-L) L, w (point2D x (-L)) = 0 :=
      fun x hx ↦ by simp [w, hu.bc_y_neg x hx, hv.bc_y_neg x hx]
    have hy_bd : (∫ x in (-L)..L,
        (starRingEnd ℂ (w (point2D x L)) * normalDeriv w e₂ (point2D x L) -
          starRingEnd ℂ (w (point2D x (-L))) * normalDeriv w e₂ (point2D x (-L)))) = 0 :=
      intervalIntegral_eq_zero_of_forall fun x hx' ↦ by
        rw [uIcc_of_le hnegL.le] at hx'
        simp [w, hu.bc_y_pos x hx', hv.bc_y_pos x hx', hy_bot x hx']
    have hx_bd : (∫ y in (-L)..L,
        (starRingEnd ℂ (w (point2D L y)) * normalDeriv w e₁ (point2D L y) -
          starRingEnd ℂ (w (point2D (-L) y)) * normalDeriv w e₁ (point2D (-L) y))) = 0 :=
      intervalIntegral_eq_zero_of_forall fun (y : ℝ) hy' ↦ by
        rw [uIcc_of_le hnegL.le] at hy'
        have hyIcc : y ∈ Icc (-L) L := hy'
        have hd_pos := fderiv_sub
          ((hu.reg (point2D L y) ⟨hnegL.le, le_rfl, hyIcc.1, hyIcc.2⟩).differentiableAt
            (by norm_num))
          ((hv.reg (point2D L y) ⟨hnegL.le, le_rfl, hyIcc.1, hyIcc.2⟩).differentiableAt
            (by norm_num))
        have hd_neg := fderiv_sub
          ((hu.reg (point2D (-L) y) ⟨le_rfl, hnegL.le, hyIcc.1, hyIcc.2⟩).differentiableAt
            (by norm_num))
          ((hv.reg (point2D (-L) y) ⟨le_rfl, hnegL.le, hyIcc.1, hyIcc.2⟩).differentiableAt
            (by norm_num))
        have hp := hu.bc_x_pos y hyIcc; have vp := hv.bc_x_pos y hyIcc
        have hn := hu.bc_x_neg y hyIcc; have vn := hv.bc_x_neg y hyIcc
        simp only [Complex.ofReal_zero, mul_zero, zero_mul, add_zero, sub_zero] at hp vp hn vn
        have hw_pos : normalDeriv w e₁ (point2D L y) = 0 := by
          simp only [w, normalDeriv_def, hd_pos, sub_apply]
          rw [show (fderiv ℝ u (point2D L y)) e₁ = 0 from hp,
            show (fderiv ℝ v (point2D L y)) e₁ = 0 from vp, sub_zero]
        have hw_neg : normalDeriv w e₁ (point2D (-L) y) = 0 := by
          simp only [w, normalDeriv_def, hd_neg, sub_apply]
          rw [show (fderiv ℝ u (point2D (-L) y)) e₁ = 0 from hn,
            show (fderiv ℝ v (point2D (-L) y)) e₁ = 0 from vn, sub_zero]
        simp [hw_pos, hw_neg]
    rw [hlhs, hx_bd, hy_bd, add_zero, zero_sub] at hgreen
    have hgreen0 := neg_eq_zero.mp hgreen.symm
    simp_rw [intervalIntegral.integral_ofReal] at hgreen0
    exact fun p hp ↦ sub_eq_zero.mp <|
      eq_zero_closedRect_of_energy_eq_zero hnegL hnegL hw_reg hy_bot
        (Complex.ofReal_eq_zero.mp hgreen0) p hp
  · exact hu.unique_of_ne_zero hL hk hv

/-- Uniqueness of classical `C²` solutions of the paper's `L = 11 / 10` continuous auxiliary
problem `IsPaperAuxProblemSol` for every real wavenumber `k ∈ ℝ`. -/
theorem IsPaperAuxProblemSol.unique {k : ℝ} {f u v : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hu : IsPaperAuxProblemSol k f u) (hv : IsPaperAuxProblemSol k f v) :
    ∀ p ∈ closedRect (-auxHalfWidth) auxHalfWidth (-auxHalfWidth) auxHalfWidth, u p = v p :=
  IsContinuousAuxProblemSol.unique (by norm_num [auxHalfWidth_def]) hu hv

end Papers.arxiv_2103_12172
