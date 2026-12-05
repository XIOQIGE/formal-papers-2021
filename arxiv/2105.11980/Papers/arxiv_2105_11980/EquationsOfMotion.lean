module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Polekhin, "The Spherical
   Kapitza-Whitney Pendulum", arXiv:2105.11980, https://arxiv.org/abs/2105.11980, DOI:
   https://doi.org/10.1134/s1560354722010075. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.OscillatoryAveraging
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Equations of Motion of the Spherical Kapitza–Whitney Pendulum

This module formalizes in Lean under standard Lean axioms the mechanical model, phase-space
kinematics, Lagrangian derivation, smooth boundary-layer cutoff modification, fast-time averaging
identity, and benchmark horizontal forcing fields of Ivan Polekhin, *The Spherical Kapitza-Whitney
Pendulum* (`arXiv:2105.11980`, Sections 2–3).

1. **Phase-space coordinates (`PhasePoint`)**: states $(\theta, \varphi, p_\theta, p_\varphi)$ in
   `EuclideanSpace ℝ (Fin 4)` with `mkPhasePoint`, continuous linear projections, `norm_sq_eq`, and
   componentwise `HasDerivAt` and `Function.Periodic` characterizations.
2. **Pivot kinematics, averaging integrals, and spherical mechanics**: `pivotDisplacement`,
   `pivotVelocity`, period averages of $\dot h$ and $\dot h^2$, `pendulumPosition` with unit
   distance to $(0, h, 0)$, `kineticEnergy`, `potentialEnergy`, `lagrangian`,
   `viscousFrictionForce`, `horizontalForce`, and conjugate momenta `conjMomentumTheta`,
   `conjMomentumPhi` with $\partial T / \partial \dot\theta = p_\theta$ and
   $\partial T / \partial \dot\varphi = p_\varphi$.
3. **Original system and Euler–Lagrange equivalence**: `kapitzaWhitneyField`,
   `IsKapitzaWhitneySolution`, `isKapitzaWhitneySolution_iff_nonautPeriodic`, and
   `eulerLagrange_iff_kapitzaWhitney`.
4. **Smooth cutoffs and modified system**: `rodHeight`, `momentumEnergy`, `phaseRegion`, $C^\infty$
   cutoffs `annularCutoff`, `sigmaCutoff`, `rhoCutoff`, `chiCutoff`, vector fields
   `modifiedFieldWithChi` and `modifiedField`, smoothness on $\{\cos\theta \ne 0\}$, and coincidence
   with `kapitzaWhitneyField` where $\chi = 1$ and $\cos\theta \ne 0$.
5. **Averaged system**: `averagedField`, 5D autonomous `averagedExtendedField`, and fast-time
   period average `periodTimeAverage_modifiedFieldWithChi_eq_averagedField`.
6. **Section 3 horizontal force fields**: $2\pi$-periodic $C^\infty$ rotating (`rotatingForceX`,
   `rotatingForceZ`) and oscillating (`oscillatingForceX`, `oscillatingForceZ`) fields of norm
   $|A|$.

## Main declarations

- `Papers.arxiv_2105_11980.PhasePoint`, `Papers.arxiv_2105_11980.mkPhasePoint`,
  `Papers.arxiv_2105_11980.hasDerivAt_mkPhasePoint_iff`,
  `Papers.arxiv_2105_11980.periodic_mkPhasePoint_iff`.
- `Papers.arxiv_2105_11980.pivotDisplacement`, `Papers.arxiv_2105_11980.pivotVelocity`,
  `Papers.arxiv_2105_11980.hasDerivAt_pivotDisplacement`,
  `Papers.arxiv_2105_11980.avg_fastPivotVelocity_eq_zero`,
  `Papers.arxiv_2105_11980.avg_fastPivotVelocity_sq`.
- `Papers.arxiv_2105_11980.pendulumPosition`,
  `Papers.arxiv_2105_11980.norm_pendulumPosition_sub_pivot`,
  `Papers.arxiv_2105_11980.kineticEnergy`, `Papers.arxiv_2105_11980.potentialEnergy`,
  `Papers.arxiv_2105_11980.viscousFrictionForce`,
  `Papers.arxiv_2105_11980.conjMomentumTheta`, `Papers.arxiv_2105_11980.conjMomentumPhi`.
- `Papers.arxiv_2105_11980.kapitzaWhitneyField`,
  `Papers.arxiv_2105_11980.IsKapitzaWhitneySolution`,
  `Papers.arxiv_2105_11980.isKapitzaWhitneySolution_iff_nonautPeriodic`,
  `Papers.arxiv_2105_11980.eulerLagrange_iff_kapitzaWhitney`.
- `Papers.arxiv_2105_11980.rodHeight`, `Papers.arxiv_2105_11980.momentumEnergy`,
  `Papers.arxiv_2105_11980.phaseRegion`, `Papers.arxiv_2105_11980.annularCutoff`,
  `Papers.arxiv_2105_11980.sigmaCutoff`, `Papers.arxiv_2105_11980.rhoCutoff`,
  `Papers.arxiv_2105_11980.chiCutoff`, `Papers.arxiv_2105_11980.modifiedFieldWithChi`,
  `Papers.arxiv_2105_11980.modifiedField`,
  `Papers.arxiv_2105_11980.modifiedFieldWithChi_const_one_eq_kapitzaWhitneyField`,
  `Papers.arxiv_2105_11980.modifiedField_eq_kapitzaWhitneyField_of_far`.
- `Papers.arxiv_2105_11980.averagedField`, `Papers.arxiv_2105_11980.averagedExtendedField`,
  `Papers.arxiv_2105_11980.periodTimeAverage_modifiedFieldWithChi_eq_averagedField`.
- `Papers.arxiv_2105_11980.rotatingForceX`, `Papers.arxiv_2105_11980.rotatingForceZ`,
  `Papers.arxiv_2105_11980.oscillatingForceX`, `Papers.arxiv_2105_11980.oscillatingForceZ`.

## Source correspondence

- Source file: `main.tex` (`arXiv:2105.11980`).
- Section 2 (`lines 58–183`): `pivotDisplacement`, `pivotVelocity` (`line 64`); `pendulumPosition`,
  `kineticEnergy`, `potentialEnergy`, `viscousFrictionForce`, `conjMomentumTheta`, `conjMomentumPhi`
  (`lines 68–105`, `\eqref{eq4}`); `kapitzaWhitneyField`, `IsKapitzaWhitneySolution`,
  `eulerLagrange_iff_kapitzaWhitney` (`lines 107–118`, `\eqref{eq5}`); `rodHeight`,
  `momentumEnergy`, `phaseRegion`, `annularCutoff`, `sigmaCutoff`, `rhoCutoff`, `chiCutoff`,
  `modifiedFieldWithChi`, `modifiedField` (`lines 127–148`, `\eqref{eq6}`, Remark 1, `\eqref{eq7}`,
  `\eqref{eq9}`); `averagedField`, `averagedExtendedField`,
  `periodTimeAverage_modifiedFieldWithChi_eq_averagedField` (`lines 162–181`, `\eqref{eq8}`).
- Section 3 (`lines 303–310`): `rotatingForceX`, `rotatingForceZ`, `oscillatingForceX`,
  `oscillatingForceZ`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology ContDiff InnerProductSpace

namespace Papers.arxiv_2105_11980

/-! ## 1. Phase-Space Carrier and Coordinates -/

/-- Phase space $\mathbb{R}^4$ (`EuclideanSpace ℝ (Fin 4)`) carrying state vectors
$(\theta, \varphi, p_\theta, p_\varphi)$. -/
abbrev PhasePoint : Type := EuclideanSpace ℝ (Fin 4)

/-- First coordinate $\theta = q_0$ of $q \in \mathrm{PhasePoint}$. -/
def thetaCoord (q : PhasePoint) : ℝ := q 0
/-- Second coordinate $\varphi = q_1$ of $q \in \mathrm{PhasePoint}$. -/
def phiCoord (q : PhasePoint) : ℝ := q 1
/-- Third coordinate $p_\theta = q_2$ of $q \in \mathrm{PhasePoint}$. -/
def pThetaCoord (q : PhasePoint) : ℝ := q 2
/-- Fourth coordinate $p_\varphi = q_3$ of $q \in \mathrm{PhasePoint}$. -/
def pPhiCoord (q : PhasePoint) : ℝ := q 3

@[simp, grind =] theorem thetaCoord_apply (q : PhasePoint) : thetaCoord q = q 0 := rfl
@[simp, grind =] theorem phiCoord_apply (q : PhasePoint) : phiCoord q = q 1 := rfl
@[simp, grind =] theorem pThetaCoord_apply (q : PhasePoint) : pThetaCoord q = q 2 := rfl
@[simp, grind =] theorem pPhiCoord_apply (q : PhasePoint) : pPhiCoord q = q 3 := rfl

/-- Construct a `PhasePoint` from four coordinates $(\theta, \varphi, p_\theta, p_\varphi)$. -/
noncomputable def mkPhasePoint (θ φ pθ pφ : ℝ) : PhasePoint := WithLp.toLp 2 ![θ, φ, pθ, pφ]

theorem mkPhasePoint_def (θ φ pθ pφ : ℝ) :
    mkPhasePoint θ φ pθ pφ = WithLp.toLp 2 ![θ, φ, pθ, pφ] := rfl
@[simp, grind =] theorem mkPhasePoint_zero (θ φ pθ pφ : ℝ) : mkPhasePoint θ φ pθ pφ 0 = θ := rfl
@[simp, grind =] theorem mkPhasePoint_one (θ φ pθ pφ : ℝ) : mkPhasePoint θ φ pθ pφ 1 = φ := rfl
@[simp, grind =] theorem mkPhasePoint_two (θ φ pθ pφ : ℝ) : mkPhasePoint θ φ pθ pφ 2 = pθ := rfl
@[simp, grind =] theorem mkPhasePoint_three (θ φ pθ pφ : ℝ) : mkPhasePoint θ φ pθ pφ 3 = pφ := rfl

/-- Coordinatewise extensionality for `PhasePoint`. -/
theorem phasePoint_ext {p q : PhasePoint} (h0 : p 0 = q 0) (h1 : p 1 = q 1)
    (h2 : p 2 = q 2) (h3 : p 3 = q 3) : p = q := by ext i; fin_cases i <;> assumption

@[simp, grind =] theorem mkPhasePoint_coords (q : PhasePoint) :
    mkPhasePoint (q 0) (q 1) (q 2) (q 3) = q := phasePoint_ext rfl rfl rfl rfl

/-- Squared Euclidean norm of a `PhasePoint` as the sum of squares of its coordinates. -/
theorem norm_sq_eq (q : PhasePoint) : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]

/-- Continuous linear projection onto $\theta = q_0$. -/
noncomputable def thetaProj : PhasePoint →L[ℝ] ℝ := EuclideanSpace.proj 0
/-- Continuous linear projection onto $\varphi = q_1$. -/
noncomputable def phiProj : PhasePoint →L[ℝ] ℝ := EuclideanSpace.proj 1
/-- Continuous linear projection onto $p_\theta = q_2$. -/
noncomputable def pThetaProj : PhasePoint →L[ℝ] ℝ := EuclideanSpace.proj 2
/-- Continuous linear projection onto $p_\varphi = q_3$. -/
noncomputable def pPhiProj : PhasePoint →L[ℝ] ℝ := EuclideanSpace.proj 3

@[simp, grind =] theorem thetaProj_apply (q : PhasePoint) : thetaProj q = q 0 := rfl
@[simp, grind =] theorem phiProj_apply (q : PhasePoint) : phiProj q = q 1 := rfl
@[simp, grind =] theorem pThetaProj_apply (q : PhasePoint) : pThetaProj q = q 2 := rfl
@[simp, grind =] theorem pPhiProj_apply (q : PhasePoint) : pPhiProj q = q 3 := rfl

/-- Every coordinate projection `q ↦ q i` on `PhasePoint` is $C^n$ smooth. -/
theorem contDiff_coord {n : WithTop ℕ∞} (i : Fin 4) : ContDiff ℝ n (fun q : PhasePoint ↦ q i) :=
  (EuclideanSpace.proj i : PhasePoint →L[ℝ] ℝ).contDiff

private lemma continuous_mkPhasePoint {α : Type*} [TopologicalSpace α] {f₀ f₁ f₂ f₃ : α → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) :
    Continuous (fun x ↦ mkPhasePoint (f₀ x) (f₁ x) (f₂ x) (f₃ x)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> assumption)

/-- Assembling four $C^n$-on-$S$ maps into `PhasePoint` via `mkPhasePoint` is $C^n$ on $S$. -/
theorem contDiffOn_mkPhasePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {S : Set E} {f₀ f₁ f₂ f₃ : E → ℝ}
    (h₀ : ContDiffOn ℝ n f₀ S) (h₁ : ContDiffOn ℝ n f₁ S)
    (h₂ : ContDiffOn ℝ n f₂ S) (h₃ : ContDiffOn ℝ n f₃ S) :
    ContDiffOn ℝ n (fun x ↦ mkPhasePoint (f₀ x) (f₁ x) (f₂ x) (f₃ x)) S :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 ↦ ℝ)).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ by fin_cases i <;> assumption)

/-- Componentwise characterization of `HasDerivAt` for curves in `PhasePoint`. -/
theorem hasDerivAt_phasePoint_iff {γ : ℝ → PhasePoint} {v : PhasePoint} {t : ℝ} :
    HasDerivAt γ v t ↔
      HasDerivAt (fun s ↦ γ s 0) (v 0) t ∧ HasDerivAt (fun s ↦ γ s 1) (v 1) t ∧
      HasDerivAt (fun s ↦ γ s 2) (v 2) t ∧ HasDerivAt (fun s ↦ γ s 3) (v 3) t := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, fun ⟨h0, h1, h2, h3⟩ ↦ ?_⟩
  · exact (EuclideanSpace.proj (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt t h
  · exact (EuclideanSpace.proj (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt t h
  · exact (EuclideanSpace.proj (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt t h
  · exact (EuclideanSpace.proj (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt t h
  · exact (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 4 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr fun i ↦ by fin_cases i <;> assumption)

/-- Componentwise characterization of `HasDerivAt` for `mkPhasePoint` curves. -/
theorem hasDerivAt_mkPhasePoint_iff {θ φ pθ pφ : ℝ → ℝ} {θ' φ' pθ' pφ' t : ℝ} :
    HasDerivAt (fun s ↦ mkPhasePoint (θ s) (φ s) (pθ s) (pφ s)) (mkPhasePoint θ' φ' pθ' pφ') t ↔
      HasDerivAt θ θ' t ∧ HasDerivAt φ φ' t ∧ HasDerivAt pθ pθ' t ∧ HasDerivAt pφ pφ' t := by
  simpa using hasDerivAt_phasePoint_iff (γ := fun s ↦ mkPhasePoint (θ s) (φ s) (pθ s) (pφ s))
    (v := mkPhasePoint θ' φ' pθ' pφ') (t := t)

/-- Componentwise characterization of `Function.Periodic` for `mkPhasePoint` curves. -/
theorem periodic_mkPhasePoint_iff {θ φ pθ pφ : ℝ → ℝ} {T : ℝ} :
    Function.Periodic (fun t ↦ mkPhasePoint (θ t) (φ t) (pθ t) (pφ t)) T ↔
      Function.Periodic θ T ∧ Function.Periodic φ T ∧
      Function.Periodic pθ T ∧ Function.Periodic pφ T :=
  ⟨fun h ↦ ⟨fun t ↦ congrArg (· 0) (h t), fun t ↦ congrArg (· 1) (h t),
      fun t ↦ congrArg (· 2) (h t), fun t ↦ congrArg (· 3) (h t)⟩,
    fun ⟨hθ, hφ, hpθ, hpφ⟩ t ↦ phasePoint_ext (hθ t) (hφ t) (hpθ t) (hpφ t)⟩

/-! ## 2. Pivot Motion, Averaging Integrals, and Spherical Kinematics -/

/-- Vertical displacement $h(t) = a \varepsilon \sin((2\pi / T)(t / \varepsilon))$ of the pivot. -/
noncomputable def pivotDisplacement (a T ε t : ℝ) : ℝ :=
  a * ε * Real.sin (2 * Real.pi / T * (t / ε))

/-- Vertical velocity $\dot h(t) = a (2\pi / T) \cos((2\pi / T)(t / \varepsilon))$ of the pivot. -/
noncomputable def pivotVelocity (a T ε t : ℝ) : ℝ :=
  a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * (t / ε))

theorem pivotDisplacement_def (a T ε t : ℝ) :
    pivotDisplacement a T ε t = a * ε * Real.sin (2 * Real.pi / T * (t / ε)) := rfl
theorem pivotVelocity_def (a T ε t : ℝ) :
    pivotVelocity a T ε t = a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * (t / ε)) := rfl

/-- For nonzero $\varepsilon$, `pivotDisplacement a T ε` has derivative `pivotVelocity a T ε t`. -/
theorem hasDerivAt_pivotDisplacement (a T : ℝ) {ε : ℝ} (hε : ε ≠ 0) (t : ℝ) :
    HasDerivAt (pivotDisplacement a T ε) (pivotVelocity a T ε t) t := by
  refine (((Real.hasDerivAt_sin _).comp t
    (((hasDerivAt_id t).div_const ε).const_mul (2 * Real.pi / T))).const_mul (a * ε)).congr_deriv ?_
  rw [pivotVelocity_def, id_eq]; field_simp [hε]

/-- Smoothness ($C^n$ for all $n$) of `pivotDisplacement a T ε` in time. -/
theorem contDiff_pivotDisplacement (a T ε : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (pivotDisplacement a T ε) :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.div_const ε)))

/-- Smoothness ($C^n$ for all $n$) of `pivotVelocity a T ε` in time. -/
theorem contDiff_pivotVelocity (a T ε : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (pivotVelocity a T ε) :=
  contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.div_const ε)))

/-- Uniform amplitude bound $|\dot h(t)| \le |a| (2\pi / T)$ for $T > 0$. -/
theorem abs_pivotVelocity_le (a : ℝ) {T : ℝ} (hT : 0 < T) (ε t : ℝ) :
    |pivotVelocity a T ε t| ≤ |a| * (2 * Real.pi / T) := by
  rw [pivotVelocity_def, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / T)]
  exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq (mul_one _)

/-- Uniform squared-velocity bound $\dot h(t)^2 \le a^2 (2\pi / T)^2$. -/
theorem sq_pivotVelocity_le (a T ε t : ℝ) :
    pivotVelocity a T ε t ^ 2 ≤ a ^ 2 * (2 * Real.pi / T) ^ 2 := by
  rw [pivotVelocity_def, mul_pow, mul_pow]
  exact (mul_le_mul_of_nonneg_left (Real.cos_sq_le_one _) (by positivity)).trans_eq (mul_one _)

/-- For $\varepsilon = 1 / k$ ($k \in \mathbb{N}$), `pivotDisplacement a T (1 / k)` is
$T$-periodic. -/
theorem periodic_pivotDisplacement_of_nat (a T : ℝ) (k : ℕ) :
    Function.Periodic (pivotDisplacement a T (1 / (k : ℝ))) T := fun t ↦ by
  by_cases hT : T = 0
  · subst hT; simp
  · simp only [pivotDisplacement_def, one_div, div_inv_eq_mul]
    rw [show 2 * Real.pi / T * ((t + T) * (k : ℝ)) =
      2 * Real.pi / T * (t * (k : ℝ)) + (k : ℝ) * (2 * Real.pi) by field_simp [hT],
      Real.sin_add_nat_mul_two_pi]

/-- For $\varepsilon = 1 / k$ ($k \in \mathbb{N}$), `pivotVelocity a T (1 / k)` is $T$-periodic. -/
theorem periodic_pivotVelocity_of_nat (a T : ℝ) (k : ℕ) :
    Function.Periodic (pivotVelocity a T (1 / (k : ℝ))) T := fun t ↦ by
  by_cases hT : T = 0
  · subst hT; simp
  · simp only [pivotVelocity_def, one_div, div_inv_eq_mul]
    rw [show 2 * Real.pi / T * ((t + T) * (k : ℝ)) =
      2 * Real.pi / T * (t * (k : ℝ)) + (k : ℝ) * (2 * Real.pi) by field_simp [hT],
      Real.cos_add_nat_mul_two_pi]

private lemma integral_cos_mul_two_pi_div (m : ℕ) (hm : m ≠ 0) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, Real.cos ((m : ℝ) * (2 * Real.pi) / T * t) = 0 := by
  by_cases hT : T = 0
  · subst hT; simp
  · have hc : (m : ℝ) * (2 * Real.pi) / T ≠ 0 :=
      div_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hm) (by positivity)) hT
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hc, mul_zero,
      div_mul_cancel₀ _ hT, integral_cos, Real.sin_zero, sub_zero,
      show (m : ℝ) * (2 * Real.pi) = 0 + (m : ℝ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero, smul_zero]

/-- Period integral of $a (2\pi / T) \cos((2\pi / T) t)$ over $[0, T]$ vanishes. -/
theorem integral_fastPivotVelocity_eq_zero (a T : ℝ) :
    ∫ t in (0 : ℝ)..T, a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * t) = 0 := by
  rw [intervalIntegral.integral_const_mul]
  simpa using congrArg ((a * (2 * Real.pi / T)) * ·) (integral_cos_mul_two_pi_div 1 one_ne_zero T)

/-- Normalized period average of $a (2\pi / T) \cos((2\pi / T) t)$ over $[0, T]$ vanishes. -/
theorem avg_fastPivotVelocity_eq_zero (a T : ℝ) :
    (1 / T) * ∫ t in (0 : ℝ)..T, a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * t) = 0 := by
  rw [integral_fastPivotVelocity_eq_zero, mul_zero]

/-- Normalized period average of $\cos^2((2\pi / T) t)$ over $[0, T]$ equals $1 / 2$ ($T \ne 0$). -/
theorem avg_cos_sq_two_pi_div {T : ℝ} (hT : T ≠ 0) :
    T⁻¹ * ∫ t in (0 : ℝ)..T, Real.cos (2 * Real.pi / T * t) ^ 2 = 1 / 2 := by
  have heq : (fun t : ℝ ↦ Real.cos (2 * Real.pi / T * t) ^ 2) =
      fun t : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((2 : ℕ) * (2 * Real.pi) / T * t) := by
    ext t; rw [Real.cos_sq]; push_cast; ring_nf
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((2 : ℕ) * (2 * Real.pi) / T * t)) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const hint,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_cos_mul_two_pi_div 2 two_ne_zero T, smul_eq_mul]
  field_simp [hT]; ring

/-- Normalized period average of $(a (2\pi / T) \cos((2\pi / T) t))^2$ over $[0, T]$ ($T \ne 0$). -/
theorem avg_fastPivotVelocity_sq (a : ℝ) {T : ℝ} (hT : T ≠ 0) :
    (1 / T) * ∫ t in (0 : ℝ)..T,
        (a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * t)) ^ 2 =
      (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2 := by
  have heq : (fun t : ℝ ↦ (a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * t)) ^ 2) =
      fun t : ℝ ↦ (a ^ 2 * (2 * Real.pi / T) ^ 2) * Real.cos (2 * Real.pi / T * t) ^ 2 := by
    ext t; ring
  rw [heq, intervalIntegral.integral_const_mul, one_div]
  linear_combination a ^ 2 * (2 * Real.pi / T) ^ 2 * avg_cos_sq_two_pi_div hT

/-- Cartesian position $(\cos\theta\cos\varphi,\; h + \cos\theta\sin\varphi,\; \sin\theta)$
in $\mathbb{R}^3$ of the pendulum bob when the pivot height is $h$. -/
noncomputable def pendulumPosition (h θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, h + Real.cos θ * Real.sin φ, Real.sin θ]

theorem pendulumPosition_def (h θ φ : ℝ) :
    pendulumPosition h θ φ =
      WithLp.toLp 2 ![Real.cos θ * Real.cos φ, h + Real.cos θ * Real.sin φ, Real.sin θ] := rfl
@[simp, grind =] theorem pendulumPosition_zero (h θ φ : ℝ) :
    pendulumPosition h θ φ 0 = Real.cos θ * Real.cos φ := rfl
@[simp, grind =] theorem pendulumPosition_one (h θ φ : ℝ) :
    pendulumPosition h θ φ 1 = h + Real.cos θ * Real.sin φ := rfl
@[simp, grind =] theorem pendulumPosition_two (h θ φ : ℝ) :
    pendulumPosition h θ φ 2 = Real.sin θ := rfl

/-- Unit-sphere constraint: distance from `pendulumPosition h θ φ` to $(0, h, 0)$ equals $1$. -/
theorem norm_pendulumPosition_sub_pivot (h θ φ : ℝ) :
    ‖pendulumPosition h θ φ - WithLp.toLp 2 ![0, h, 0]‖ = 1 := by
  have hsq : ‖pendulumPosition h θ φ - WithLp.toLp 2 ![0, h, 0]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, pendulumPosition_zero, pendulumPosition_one, pendulumPosition_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_zero, add_sub_cancel_left]
    linear_combination Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ
  nlinarith [norm_nonneg (pendulumPosition h θ φ - WithLp.toLp 2 ![0, h, 0])]

/-- Reduced kinetic energy of the spherical pendulum with moving pivot velocity $\dot h$. -/
noncomputable def kineticEnergy (hDot θ φ θDot φDot : ℝ) : ℝ :=
  (1 / 2) * (θDot ^ 2 + φDot ^ 2 * Real.cos θ ^ 2 -
    2 * hDot * θDot * Real.sin θ * Real.sin φ + 2 * hDot * φDot * Real.cos θ * Real.cos φ)

theorem kineticEnergy_def (hDot θ φ θDot φDot : ℝ) :
    kineticEnergy hDot θ φ θDot φDot = (1 / 2) * (θDot ^ 2 + φDot ^ 2 * Real.cos θ ^ 2 -
      2 * hDot * θDot * Real.sin θ * Real.sin φ + 2 * hDot * φDot * Real.cos θ * Real.cos φ) := rfl

/-- Gravitational potential energy $\Pi = \cos\theta\sin\varphi$ of the unit-mass pendulum. -/
noncomputable def potentialEnergy (θ φ : ℝ) : ℝ := Real.cos θ * Real.sin φ
theorem potentialEnergy_def (θ φ : ℝ) : potentialEnergy θ φ = Real.cos θ * Real.sin φ := rfl

/-- Lagrangian $L = T - \Pi$ of the spherical pendulum with moving pivot. -/
noncomputable def lagrangian (hDot θ φ θDot φDot : ℝ) : ℝ :=
  kineticEnergy hDot θ φ θDot φDot - potentialEnergy θ φ
theorem lagrangian_def (hDot θ φ θDot φDot : ℝ) :
    lagrangian hDot θ φ θDot φDot = kineticEnergy hDot θ φ θDot φDot - potentialEnergy θ φ := rfl

/-- Linear viscous resistance force $F = -\mu v_{\mathrm{rel}} \in \mathbb{R}^3$. -/
noncomputable def viscousFrictionForce (μ θ φ θDot φDot : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  -μ • WithLp.toLp 2 ![-θDot * Real.sin θ * Real.cos φ - φDot * Real.cos θ * Real.sin φ,
    -θDot * Real.sin θ * Real.sin φ + φDot * Real.cos θ * Real.cos φ, θDot * Real.cos θ]

theorem viscousFrictionForce_def (μ θ φ θDot φDot : ℝ) :
    viscousFrictionForce μ θ φ θDot φDot =
      -μ • WithLp.toLp 2 ![-θDot * Real.sin θ * Real.cos φ - φDot * Real.cos θ * Real.sin φ,
        -θDot * Real.sin θ * Real.sin φ + φDot * Real.cos θ * Real.cos φ,
        θDot * Real.cos θ] := rfl

/-- External horizontal force vector $(P_x, 0, P_z) \in \mathbb{R}^3$. -/
noncomputable def horizontalForce (Px Pz : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Px, 0, Pz]
theorem horizontalForce_def (Px Pz : ℝ) : horizontalForce Px Pz = WithLp.toLp 2 ![Px, 0, Pz] := rfl

/-- Conjugate momentum $p_\theta = \dot\theta - \dot h \sin\theta\sin\varphi$. -/
noncomputable def conjMomentumTheta (hDot θ φ θDot : ℝ) : ℝ :=
  θDot - hDot * Real.sin θ * Real.sin φ
/-- Conjugate momentum $p_\varphi = \dot\varphi \cos^2\theta + \dot h \cos\theta\cos\varphi$. -/
noncomputable def conjMomentumPhi (hDot θ φ φDot : ℝ) : ℝ :=
  φDot * Real.cos θ ^ 2 + hDot * Real.cos θ * Real.cos φ

theorem conjMomentumTheta_def (hDot θ φ θDot : ℝ) :
    conjMomentumTheta hDot θ φ θDot = θDot - hDot * Real.sin θ * Real.sin φ := rfl
theorem conjMomentumPhi_def (hDot θ φ φDot : ℝ) :
    conjMomentumPhi hDot θ φ φDot = φDot * Real.cos θ ^ 2 + hDot * Real.cos θ * Real.cos φ := rfl

/-- Partial derivative identity $\partial T / \partial \dot\theta = p_\theta$. -/
theorem hasDerivAt_kineticEnergy_thetaDot (hDot θ φ θDot φDot : ℝ) :
    HasDerivAt (fun u ↦ kineticEnergy hDot θ φ u φDot)
      (conjMomentumTheta hDot θ φ θDot) θDot := by
  simp only [kineticEnergy_def]
  exact ((((((hasDerivAt_id θDot).fun_pow 2).add_const (φDot ^ 2 * Real.cos θ ^ 2)).fun_sub
    ((((hasDerivAt_id θDot).const_mul (2 * hDot)).mul_const (Real.sin θ)).mul_const
      (Real.sin φ))).add_const
    (2 * hDot * φDot * Real.cos θ * Real.cos φ)).const_mul (1 / 2)).congr_deriv
    (by rw [conjMomentumTheta_def, id_eq]; ring)

/-- Partial derivative identity $\partial T / \partial \dot\varphi = p_\varphi$. -/
theorem hasDerivAt_kineticEnergy_phiDot (hDot θ φ θDot φDot : ℝ) :
    HasDerivAt (fun v ↦ kineticEnergy hDot θ φ θDot v)
      (conjMomentumPhi hDot θ φ φDot) φDot := by
  simp only [kineticEnergy_def]
  exact ((((((hasDerivAt_const φDot (θDot ^ 2)).fun_add
    (((hasDerivAt_id φDot).fun_pow 2).mul_const (Real.cos θ ^ 2))).sub_const
    (2 * hDot * θDot * Real.sin θ * Real.sin φ)).fun_add
    ((((hasDerivAt_id φDot).const_mul (2 * hDot)).mul_const (Real.cos θ)).mul_const
      (Real.cos φ))).const_mul (1 / 2))).congr_deriv
    (by rw [conjMomentumPhi_def, id_eq]; ring)

private lemma deriv_lagrangian_theta (hDot θ φ θDot φDot : ℝ) :
    deriv (fun u ↦ lagrangian hDot u φ θDot φDot) θ =
      -φDot ^ 2 * Real.cos θ * Real.sin θ - hDot * θDot * Real.cos θ * Real.sin φ -
        hDot * φDot * Real.sin θ * Real.cos φ + Real.sin θ * Real.sin φ := by
  refine HasDerivAt.deriv ?_; simp only [lagrangian_def, kineticEnergy_def, potentialEnergy_def]
  exact ((((((hasDerivAt_const θ (θDot ^ 2)).fun_add
    (((Real.hasDerivAt_cos θ).fun_pow 2).const_mul (φDot ^ 2))).fun_sub
    (((Real.hasDerivAt_sin θ).const_mul (2 * hDot * θDot)).mul_const (Real.sin φ))).fun_add
    (((Real.hasDerivAt_cos θ).const_mul (2 * hDot * φDot)).mul_const (Real.cos φ))).const_mul
    (1 / 2)).fun_sub ((Real.hasDerivAt_cos θ).mul_const (Real.sin φ))).congr_deriv (by ring)

private lemma deriv_lagrangian_phi (hDot θ φ θDot φDot : ℝ) :
    deriv (fun v ↦ lagrangian hDot θ v θDot φDot) φ =
      -hDot * θDot * Real.sin θ * Real.cos φ - hDot * φDot * Real.cos θ * Real.sin φ -
        Real.cos θ * Real.cos φ := by
  refine HasDerivAt.deriv ?_; simp only [lagrangian_def, kineticEnergy_def, potentialEnergy_def]
  exact (((((hasDerivAt_const φ (θDot ^ 2 + φDot ^ 2 * Real.cos θ ^ 2)).fun_sub
    ((Real.hasDerivAt_sin φ).const_mul (2 * hDot * θDot * Real.sin θ))).fun_add
    ((Real.hasDerivAt_cos φ).const_mul (2 * hDot * φDot * Real.cos θ))).const_mul
    (1 / 2)).fun_sub ((Real.hasDerivAt_sin φ).const_mul (Real.cos θ))).congr_deriv (by ring)

private lemma inner_force_vec3 (μ Px Pz θ φ θDot φDot a₀ a₁ a₂ : ℝ) :
    ⟪viscousFrictionForce μ θ φ θDot φDot + horizontalForce Px Pz,
      WithLp.toLp 2 ![a₀, a₁, a₂]⟫_ℝ =
      a₀ * (-μ * (-θDot * Real.sin θ * Real.cos φ - φDot * Real.cos θ * Real.sin φ) + Px) +
      a₁ * (-μ * (-θDot * Real.sin θ * Real.sin φ + φDot * Real.cos θ * Real.cos φ)) +
      a₂ * (-μ * (θDot * Real.cos θ) + Pz) := by
  rw [viscousFrictionForce_def, horizontalForce_def,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_zero]

private lemma inner_force_deriv_pendulumPosition_theta (μ Px Pz h θ φ θDot φDot : ℝ) :
    ⟪viscousFrictionForce μ θ φ θDot φDot + horizontalForce Px Pz,
      deriv (fun u ↦ pendulumPosition h u φ) θ⟫_ℝ =
      -μ * θDot - Px * Real.sin θ * Real.cos φ + Pz * Real.cos θ := by
  have hd : deriv (fun u ↦ pendulumPosition h u φ) θ =
      WithLp.toLp 2 ![-Real.sin θ * Real.cos φ, -Real.sin θ * Real.sin φ, Real.cos θ] :=
    HasDerivAt.deriv <| (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ <|
      hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · simpa using (Real.hasDerivAt_cos θ).mul_const (Real.cos φ)
        · simpa using ((Real.hasDerivAt_cos θ).mul_const (Real.sin φ)).const_add h
        · simpa using Real.hasDerivAt_sin θ
  rw [hd, inner_force_vec3]
  linear_combination -μ * θDot * Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq φ -
    μ * θDot * Real.sin_sq_add_cos_sq θ

private lemma inner_force_deriv_pendulumPosition_phi (μ Px Pz h θ φ θDot φDot : ℝ) :
    ⟪viscousFrictionForce μ θ φ θDot φDot + horizontalForce Px Pz,
      deriv (fun v ↦ pendulumPosition h θ v) φ⟫_ℝ =
      -μ * φDot * Real.cos θ ^ 2 - Px * Real.cos θ * Real.sin φ := by
  have hd : deriv (fun v ↦ pendulumPosition h θ v) φ =
      WithLp.toLp 2 ![-Real.cos θ * Real.sin φ, Real.cos θ * Real.cos φ, 0] :=
    HasDerivAt.deriv <| (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt φ <|
      hasDerivAt_pi.mpr fun i ↦ by
        fin_cases i
        · simpa [mul_neg] using (Real.hasDerivAt_cos φ).const_mul (Real.cos θ)
        · simpa using ((Real.hasDerivAt_sin φ).const_mul (Real.cos θ)).const_add h
        · simpa using hasDerivAt_const φ (Real.sin θ)
  rw [hd, inner_force_vec3]
  linear_combination -μ * φDot * Real.cos θ ^ 2 * Real.sin_sq_add_cos_sq φ

/-! ## 3. Original Equations of Motion and Euler–Lagrange Equivalence -/

/-- Phase-space vector field on `PhasePoint` for the original system `\eqref{eq5}`. -/
noncomputable def kapitzaWhitneyField (μ : ℝ) (hDot Px Pz : ℝ → ℝ) (t : ℝ)
    (q : PhasePoint) : PhasePoint :=
  let θ := q 0; let φ := q 1; let pθ := q 2; let pφ := q 3; let hd := hDot t
  let θDot := pθ + hd * Real.sin θ * Real.sin φ
  let φDot := (pφ - hd * Real.cos θ * Real.cos φ) / Real.cos θ ^ 2
  mkPhasePoint θDot φDot
    (-φDot ^ 2 * Real.cos θ * Real.sin θ - hd * θDot * Real.cos θ * Real.sin φ -
      hd * φDot * Real.sin θ * Real.cos φ - μ * θDot + Real.sin θ * Real.sin φ -
      Px t * Real.sin θ * Real.cos φ + Pz t * Real.cos θ)
    (-hd * θDot * Real.sin θ * Real.cos φ - hd * φDot * Real.cos θ * Real.sin φ -
      Real.cos θ * Real.cos φ - μ * φDot * Real.cos θ ^ 2 - Px t * Real.cos θ * Real.sin φ)

@[simp, grind =] theorem kapitzaWhitneyField_zero (μ : ℝ) (hDot Px Pz : ℝ → ℝ) (t : ℝ)
    (q : PhasePoint) :
    kapitzaWhitneyField μ hDot Px Pz t q 0 = q 2 + hDot t * Real.sin (q 0) * Real.sin (q 1) := rfl

@[simp, grind =] theorem kapitzaWhitneyField_one (μ : ℝ) (hDot Px Pz : ℝ → ℝ) (t : ℝ)
    (q : PhasePoint) :
    kapitzaWhitneyField μ hDot Px Pz t q 1 =
      (q 3 - hDot t * Real.cos (q 0) * Real.cos (q 1)) / Real.cos (q 0) ^ 2 := rfl

@[simp, grind =] theorem kapitzaWhitneyField_two (μ : ℝ) (hDot Px Pz : ℝ → ℝ) (t : ℝ)
    (q : PhasePoint) :
    kapitzaWhitneyField μ hDot Px Pz t q 2 =
      -((q 3 - hDot t * Real.cos (q 0) * Real.cos (q 1)) / Real.cos (q 0) ^ 2) ^ 2 *
          Real.cos (q 0) * Real.sin (q 0) -
        hDot t * (q 2 + hDot t * Real.sin (q 0) * Real.sin (q 1)) * Real.cos (q 0) *
          Real.sin (q 1) -
        hDot t * ((q 3 - hDot t * Real.cos (q 0) * Real.cos (q 1)) / Real.cos (q 0) ^ 2) *
          Real.sin (q 0) * Real.cos (q 1) -
        μ * (q 2 + hDot t * Real.sin (q 0) * Real.sin (q 1)) + Real.sin (q 0) * Real.sin (q 1) -
        Px t * Real.sin (q 0) * Real.cos (q 1) + Pz t * Real.cos (q 0) := rfl

@[simp, grind =] theorem kapitzaWhitneyField_three (μ : ℝ) (hDot Px Pz : ℝ → ℝ) (t : ℝ)
    (q : PhasePoint) :
    kapitzaWhitneyField μ hDot Px Pz t q 3 =
      -hDot t * (q 2 + hDot t * Real.sin (q 0) * Real.sin (q 1)) * Real.sin (q 0) *
          Real.cos (q 1) -
        hDot t * ((q 3 - hDot t * Real.cos (q 0) * Real.cos (q 1)) / Real.cos (q 0) ^ 2) *
          Real.cos (q 0) * Real.sin (q 1) - Real.cos (q 0) * Real.cos (q 1) -
        μ * ((q 3 - hDot t * Real.cos (q 0) * Real.cos (q 1)) / Real.cos (q 0) ^ 2) *
          Real.cos (q 0) ^ 2 - Px t * Real.cos (q 0) * Real.sin (q 1) := rfl

theorem kapitzaWhitneyField_def (μ : ℝ) (hDot Px Pz : ℝ → ℝ) (t : ℝ) (q : PhasePoint) :
    kapitzaWhitneyField μ hDot Px Pz t q = mkPhasePoint
      (kapitzaWhitneyField μ hDot Px Pz t q 0) (kapitzaWhitneyField μ hDot Px Pz t q 1)
      (kapitzaWhitneyField μ hDot Px Pz t q 2) (kapitzaWhitneyField μ hDot Px Pz t q 3) :=
  (mkPhasePoint_coords _).symm

/-- Time periodicity of `kapitzaWhitneyField` when `hDot`, `Px`, and `Pz` are $T$-periodic. -/
theorem periodic_kapitzaWhitneyField {μ T : ℝ} {hDot Px Pz : ℝ → ℝ}
    (hh : Function.Periodic hDot T) (hPx : Function.Periodic Px T)
    (hPz : Function.Periodic Pz T) (q : PhasePoint) :
    Function.Periodic (fun t ↦ kapitzaWhitneyField μ hDot Px Pz t q) T := fun t ↦
  phasePoint_ext (by simp [hh t]) (by simp [hh t])
    (by simp [hh t, hPx t, hPz t]) (by simp [hh t, hPx t])

/-- Four-tuple solution predicate for system `\eqref{eq5}` on $\{\cos\theta(t) \ne 0\}$. -/
def IsKapitzaWhitneySolution (μ a T ε : ℝ) (Px Pz θ φ pθ pφ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    let hd := pivotVelocity a T ε t
    let θDot := pθ t + hd * Real.sin (θ t) * Real.sin (φ t)
    let φDot := (pφ t - hd * Real.cos (θ t) * Real.cos (φ t)) / Real.cos (θ t) ^ 2
    Real.cos (θ t) ≠ 0 ∧ HasDerivAt θ θDot t ∧ HasDerivAt φ φDot t ∧
    HasDerivAt pθ (-φDot ^ 2 * Real.cos (θ t) * Real.sin (θ t) -
      hd * θDot * Real.cos (θ t) * Real.sin (φ t) - hd * φDot * Real.sin (θ t) * Real.cos (φ t) -
      μ * θDot + Real.sin (θ t) * Real.sin (φ t) - Px t * Real.sin (θ t) * Real.cos (φ t) +
      Pz t * Real.cos (θ t)) t ∧
    HasDerivAt pφ (-hd * θDot * Real.sin (θ t) * Real.cos (φ t) -
      hd * φDot * Real.cos (θ t) * Real.sin (φ t) - Real.cos (θ t) * Real.cos (φ t) -
      μ * φDot * Real.cos (θ t) ^ 2 - Px t * Real.cos (θ t) * Real.sin (φ t)) t

/-- Equivalence between `IsKapitzaWhitneySolution` and `HasDerivAt` for the bundled `PhasePoint`
trajectory against `kapitzaWhitneyField`. -/
theorem isKapitzaWhitneySolution_iff_hasDerivAt {μ a T ε : ℝ} {Px Pz θ φ pθ pφ : ℝ → ℝ} :
    IsKapitzaWhitneySolution μ a T ε Px Pz θ φ pθ pφ ↔
      (∀ t, Real.cos (θ t) ≠ 0) ∧
      ∀ t, HasDerivAt (fun s ↦ mkPhasePoint (θ s) (φ s) (pθ s) (pφ s))
        (kapitzaWhitneyField μ (pivotVelocity a T ε) Px Pz t
          (mkPhasePoint (θ t) (φ t) (pθ t) (pφ t))) t := by
  refine ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ ?_⟩, fun ⟨hcos, hderiv⟩ t ↦ ⟨hcos t, ?_⟩⟩
  · rw [kapitzaWhitneyField_def, hasDerivAt_mkPhasePoint_iff]; simpa using (h t).2
  · have ht := hderiv t; rw [kapitzaWhitneyField_def, hasDerivAt_mkPhasePoint_iff] at ht
    simpa using ht

/-- Equivalence between $T$-periodic solutions of `\eqref{eq5}` and `ODE.IsNonautPeriodicODESol`. -/
theorem isKapitzaWhitneySolution_iff_nonautPeriodic {μ a T ε : ℝ} {Px Pz θ φ pθ pφ : ℝ → ℝ} :
    ((Function.Periodic θ T ∧ Function.Periodic φ T ∧
        Function.Periodic pθ T ∧ Function.Periodic pφ T) ∧
      IsKapitzaWhitneySolution μ a T ε Px Pz θ φ pθ pφ) ↔
      (ODE.IsNonautPeriodicODESol T (kapitzaWhitneyField μ (pivotVelocity a T ε) Px Pz)
        (fun t ↦ mkPhasePoint (θ t) (φ t) (pθ t) (pφ t)) ∧ ∀ t, Real.cos (θ t) ≠ 0) := by
  rw [ODE.isNonautPeriodicODESol_iff, periodic_mkPhasePoint_iff,
    isKapitzaWhitneySolution_iff_hasDerivAt]
  tauto

/-- Forced damped Lagrange–d'Alembert equations for angle curves $(\theta, \varphi)$ with
velocities $(\theta', \varphi')$, pivot motion $h$, friction $\mu$, and force $(P_x, 0, P_z)$. -/
def IsEulerLagrangeSolution (μ : ℝ) (h hDot Px Pz θ φ θ' φ' : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt θ (θ' t) t ∧ HasDerivAt φ (φ' t) t ∧
    HasDerivAt (fun s ↦ deriv (fun u ↦ lagrangian (hDot s) (θ s) (φ s) u (φ' s)) (θ' s))
      (deriv (fun u ↦ lagrangian (hDot t) u (φ t) (θ' t) (φ' t)) (θ t) +
        ⟪viscousFrictionForce μ (θ t) (φ t) (θ' t) (φ' t) + horizontalForce (Px t) (Pz t),
          deriv (fun u ↦ pendulumPosition (h t) u (φ t)) (θ t)⟫_ℝ) t ∧
    HasDerivAt (fun s ↦ deriv (fun v ↦ lagrangian (hDot s) (θ s) (φ s) (θ' s) v) (φ' s))
      (deriv (fun v ↦ lagrangian (hDot t) (θ t) v (θ' t) (φ' t)) (φ t) +
        ⟪viscousFrictionForce μ (θ t) (φ t) (θ' t) (φ' t) + horizontalForce (Px t) (Pz t),
          deriv (fun v ↦ pendulumPosition (h t) (θ t) v) (φ t)⟫_ℝ) t

/-- **Euler–Lagrange derivation of `\eqref{eq5}`**: when $\cos\theta(t) \ne 0$ for all $t$,
$(\theta, \varphi)$ satisfies `IsEulerLagrangeSolution` iff $(\theta, \varphi, p_\theta, p_\varphi)$
defined by `\eqref{eq4}` satisfies `IsKapitzaWhitneySolution`. -/
theorem eulerLagrange_iff_kapitzaWhitney {μ a T ε : ℝ} {Px Pz θ φ : ℝ → ℝ}
    (hcos : ∀ t, Real.cos (θ t) ≠ 0) :
    IsEulerLagrangeSolution μ (pivotDisplacement a T ε) (pivotVelocity a T ε) Px Pz
        θ φ (deriv θ) (deriv φ) ↔
      IsKapitzaWhitneySolution μ a T ε Px Pz θ φ
        (fun t ↦ conjMomentumTheta (pivotVelocity a T ε t) (θ t) (φ t) (deriv θ t))
        (fun t ↦ conjMomentumPhi (pivotVelocity a T ε t) (θ t) (φ t) (deriv φ t)) := by
  have hpθ_eq : (fun s ↦ deriv (fun u ↦ lagrangian (pivotVelocity a T ε s) (θ s) (φ s)
      u (deriv φ s)) (deriv θ s)) =
      fun s ↦ conjMomentumTheta (pivotVelocity a T ε s) (θ s) (φ s) (deriv θ s) := funext fun s ↦
    HasDerivAt.deriv <| by simpa only [lagrangian_def, sub_zero] using
      (hasDerivAt_kineticEnergy_thetaDot _ (θ s) (φ s) (deriv θ s) (deriv φ s)).sub_const _
  have hpφ_eq : (fun s ↦ deriv (fun v ↦ lagrangian (pivotVelocity a T ε s) (θ s) (φ s)
      (deriv θ s) v) (deriv φ s)) =
      fun s ↦ conjMomentumPhi (pivotVelocity a T ε s) (θ s) (φ s) (deriv φ s) := funext fun s ↦
    HasDerivAt.deriv <| by simpa only [lagrangian_def, sub_zero] using
      (hasDerivAt_kineticEnergy_phiDot _ (θ s) (φ s) (deriv θ s) (deriv φ s)).sub_const _
  refine forall_congr' fun t ↦ ?_
  have hc := hcos t
  have hθ_inv : deriv θ t = conjMomentumTheta (pivotVelocity a T ε t) (θ t) (φ t) (deriv θ t) +
      pivotVelocity a T ε t * Real.sin (θ t) * Real.sin (φ t) := by
    rw [conjMomentumTheta_def]; ring
  have hφ_inv : deriv φ t =
      (conjMomentumPhi (pivotVelocity a T ε t) (θ t) (φ t) (deriv φ t) -
        pivotVelocity a T ε t * Real.cos (θ t) * Real.cos (φ t)) / Real.cos (θ t) ^ 2 := by
    rw [conjMomentumPhi_def]; field_simp [hc]; ring
  dsimp only
  rw [hpθ_eq, hpφ_eq, deriv_lagrangian_theta, deriv_lagrangian_phi,
    inner_force_deriv_pendulumPosition_theta, inner_force_deriv_pendulumPosition_phi,
    ← hθ_inv, ← hφ_inv, show -deriv φ t ^ 2 * Real.cos (θ t) * Real.sin (θ t) -
      pivotVelocity a T ε t * deriv θ t * Real.cos (θ t) * Real.sin (φ t) -
      pivotVelocity a T ε t * deriv φ t * Real.sin (θ t) * Real.cos (φ t) +
      Real.sin (θ t) * Real.sin (φ t) +
      (-μ * deriv θ t - Px t * Real.sin (θ t) * Real.cos (φ t) + Pz t * Real.cos (θ t)) =
      -deriv φ t ^ 2 * Real.cos (θ t) * Real.sin (θ t) -
      pivotVelocity a T ε t * deriv θ t * Real.cos (θ t) * Real.sin (φ t) -
      pivotVelocity a T ε t * deriv φ t * Real.sin (θ t) * Real.cos (φ t) -
      μ * deriv θ t + Real.sin (θ t) * Real.sin (φ t) -
      Px t * Real.sin (θ t) * Real.cos (φ t) + Pz t * Real.cos (θ t) by ring,
    show -pivotVelocity a T ε t * deriv θ t * Real.sin (θ t) * Real.cos (φ t) -
      pivotVelocity a T ε t * deriv φ t * Real.cos (θ t) * Real.sin (φ t) -
      Real.cos (θ t) * Real.cos (φ t) +
      (-μ * deriv φ t * Real.cos (θ t) ^ 2 - Px t * Real.cos (θ t) * Real.sin (φ t)) =
      -pivotVelocity a T ε t * deriv θ t * Real.sin (θ t) * Real.cos (φ t) -
      pivotVelocity a T ε t * deriv φ t * Real.cos (θ t) * Real.sin (φ t) -
      Real.cos (θ t) * Real.cos (φ t) - μ * deriv φ t * Real.cos (θ t) ^ 2 -
      Px t * Real.cos (θ t) * Real.sin (φ t) by ring]
  exact ⟨fun h ↦ ⟨hc, h⟩, fun h ↦ h.2⟩

/-! ## 4. Phase Region, Smooth Cutoffs, and Modified System -/

/-- Relative vertical height $\cos\theta\sin\varphi$ of the pendulum bob above the pivot. -/
noncomputable def rodHeight (θ φ : ℝ) : ℝ := Real.cos θ * Real.sin φ
theorem rodHeight_def (θ φ : ℝ) : rodHeight θ φ = Real.cos θ * Real.sin φ := rfl

/-- Uniform bound $|\cos\theta\sin\varphi| \le 1$. -/
theorem abs_rodHeight_le_one (θ φ : ℝ) : |rodHeight θ φ| ≤ 1 := by
  rw [rodHeight_def, abs_mul]
  exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (abs_nonneg _)).trans
    (by linarith [Real.abs_cos_le_one θ])

/-- Whenever $\delta > 0$ and $\delta \le \cos\theta\sin\varphi$, $\cos\theta \ne 0$. -/
theorem cos_ne_zero_of_pos_le_rodHeight {δ θ φ : ℝ} (hδ : 0 < δ) (h : δ ≤ rodHeight θ φ) :
    Real.cos θ ≠ 0 := fun h0 ↦ by rw [rodHeight_def, h0, zero_mul] at h; linarith

/-- Time derivative of `rodHeight (θ s) (φ s)` along differentiable angle curves. -/
theorem hasDerivAt_rodHeight {θ φ : ℝ → ℝ} {θ' φ' t : ℝ}
    (hθ : HasDerivAt θ θ' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ rodHeight (θ s) (φ s))
      (-θ' * Real.sin (θ t) * Real.sin (φ t) + φ' * Real.cos (θ t) * Real.cos (φ t)) t :=
  (((Real.hasDerivAt_cos (θ t)).comp t hθ).mul
    ((Real.hasDerivAt_sin (φ t)).comp t hφ)).congr_deriv (by simp only [Function.comp_apply]; ring)

/-- Quadratic momentum functional $(p_\theta^2 + p_\varphi^2 / \cos^2\theta) / 2$. -/
noncomputable def momentumEnergy (θ pθ pφ : ℝ) : ℝ := (pθ ^ 2 + pφ ^ 2 / Real.cos θ ^ 2) / 2
theorem momentumEnergy_def (θ pθ pφ : ℝ) :
    momentumEnergy θ pθ pφ = (pθ ^ 2 + pφ ^ 2 / Real.cos θ ^ 2) / 2 := rfl

/-- Time derivative of `momentumEnergy` along a trajectory with $\cos\theta(t) \ne 0$. -/
theorem hasDerivAt_momentumEnergy {θ pθ pφ : ℝ → ℝ} {θ' pθ' pφ' t : ℝ}
    (hcos : Real.cos (θ t) ≠ 0) (hθ : HasDerivAt θ θ' t)
    (hpθ : HasDerivAt pθ pθ' t) (hpφ : HasDerivAt pφ pφ' t) :
    HasDerivAt (fun s ↦ momentumEnergy (θ s) (pθ s) (pφ s))
      (pθ t * pθ' + pφ t * pφ' / Real.cos (θ t) ^ 2 +
        pφ t ^ 2 * Real.sin (θ t) * θ' / Real.cos (θ t) ^ 3) t := by
  refine (((hpθ.fun_pow 2).fun_add ((hpφ.fun_pow 2).div
    (((Real.hasDerivAt_cos (θ t)).comp t hθ).fun_pow 2) (pow_ne_zero 2 hcos))).div_const
    2).congr_deriv (by simp only [Function.comp_apply]; field_simp [hcos]; ring)

/-- Non-falling bounded-momentum phase-space set $M_{c,\delta}$ (`\eqref{eq9}`). -/
def phaseRegion (c δ : ℝ) : Set PhasePoint :=
  {q | δ ≤ rodHeight (q 0) (q 1) ∧ momentumEnergy (q 0) (q 2) (q 3) ≤ c ^ 2}

@[simp, grind =] theorem mem_phaseRegion_iff {c δ : ℝ} {q : PhasePoint} :
    q ∈ phaseRegion c δ ↔
      δ ≤ rodHeight (q 0) (q 1) ∧ momentumEnergy (q 0) (q 2) (q 3) ≤ c ^ 2 := Iff.rfl

/-- Every point of `phaseRegion c δ` with $\delta > 0$ satisfies $\cos(q_0) \ne 0$. -/
theorem cos_ne_zero_of_mem_phaseRegion {c δ : ℝ} (hδ : 0 < δ) {q : PhasePoint}
    (hq : q ∈ phaseRegion c δ) : Real.cos (q 0) ≠ 0 :=
  cos_ne_zero_of_pos_le_rodHeight hδ hq.1

/-- Smooth symmetric annular cutoff built from `Real.smoothTransition`. -/
noncomputable def annularCutoff (Δ u : ℝ) : ℝ :=
  Real.smoothTransition ((u - Δ) / Δ) + Real.smoothTransition ((-u - Δ) / Δ)

theorem annularCutoff_def (Δ u : ℝ) :
    annularCutoff Δ u =
      Real.smoothTransition ((u - Δ) / Δ) + Real.smoothTransition ((-u - Δ) / Δ) := rfl

/-- $C^\infty$ smoothness (`ContDiff ℝ n` for all `n : ℕ∞`) of `annularCutoff Δ`. -/
theorem contDiff_annularCutoff (Δ : ℝ) {n : ℕ∞} : ContDiff ℝ n (annularCutoff Δ) := by
  rw [show annularCutoff Δ = _ from funext (annularCutoff_def Δ)]; fun_prop

theorem annularCutoff_nonneg (Δ u : ℝ) : 0 ≤ annularCutoff Δ u :=
  add_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem annularCutoff_le_one (Δ u : ℝ) : annularCutoff Δ u ≤ 1 := by
  rw [annularCutoff_def]
  by_cases hΔ : Δ = 0
  · subst hΔ; simp
  · have hsum : (u - Δ) / Δ + (-u - Δ) / Δ = -2 := by field_simp [hΔ]; ring
    rcases le_or_gt ((u - Δ) / Δ) 0 with h1 | h1
    · rw [Real.smoothTransition.zero_of_nonpos h1, zero_add]; exact Real.smoothTransition.le_one _
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : (-u - Δ) / Δ ≤ 0), add_zero]
      exact Real.smoothTransition.le_one _

/-- `annularCutoff Δ u = 0` inside $|u| \le \Delta$ for $\Delta > 0$. -/
theorem annularCutoff_eq_zero_of_abs_le {Δ u : ℝ} (hΔ : 0 < Δ) (hu : |u| ≤ Δ) :
    annularCutoff Δ u = 0 := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  rw [annularCutoff_def,
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le),
    add_zero]

/-- `annularCutoff Δ u = 1` outside $(-2\Delta, 2\Delta)$ ($2\Delta \le |u|$) for $\Delta > 0$. -/
theorem annularCutoff_eq_one_of_two_mul_le_abs {Δ u : ℝ} (hΔ : 0 < Δ) (hu : 2 * Δ ≤ |u|) :
    annularCutoff Δ u = 1 := by
  rw [annularCutoff_def]
  rcases le_abs.mp hu with hpos | hneg
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div hΔ).mpr (by linarith)),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le),
      add_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hΔ.le),
      Real.smoothTransition.one_of_one_le ((one_le_div hΔ).mpr (by linarith)), zero_add]

/-- Smooth cutoff $\sigma_\delta(\theta, \varphi)$ around $\cos\theta\sin\varphi = \delta$. -/
noncomputable def sigmaCutoff (δ Δ θ φ : ℝ) : ℝ := annularCutoff Δ (rodHeight θ φ - δ)
theorem sigmaCutoff_def (δ Δ θ φ : ℝ) :
    sigmaCutoff δ Δ θ φ = annularCutoff Δ (rodHeight θ φ - δ) := rfl

/-- Joint $C^\infty$ smoothness of `(θ, φ) ↦ sigmaCutoff δ Δ θ φ` on $\mathbb{R}^2$. -/
theorem contDiff_sigmaCutoff (δ Δ : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ sigmaCutoff δ Δ p.1 p.2) :=
  (contDiff_annularCutoff Δ).comp
    (((Real.contDiff_cos.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)).sub
      contDiff_const)

theorem sigmaCutoff_nonneg (δ Δ θ φ : ℝ) : 0 ≤ sigmaCutoff δ Δ θ φ := annularCutoff_nonneg Δ _
theorem sigmaCutoff_le_one (δ Δ θ φ : ℝ) : sigmaCutoff δ Δ θ φ ≤ 1 := annularCutoff_le_one Δ _
theorem sigmaCutoff_eq_zero {δ Δ θ φ : ℝ} (hΔ : 0 < Δ) (h : |rodHeight θ φ - δ| ≤ Δ) :
    sigmaCutoff δ Δ θ φ = 0 := annularCutoff_eq_zero_of_abs_le hΔ h
theorem sigmaCutoff_eq_one {δ Δ θ φ : ℝ} (hΔ : 0 < Δ) (h : 2 * Δ ≤ |rodHeight θ φ - δ|) :
    sigmaCutoff δ Δ θ φ = 1 := annularCutoff_eq_one_of_two_mul_le_abs hΔ h

/-- Smooth cutoff $\rho_c(\theta, p_\theta, p_\varphi)$ around
$(p_\theta^2 + p_\varphi^2/\cos^2\theta)/2 = c^2$. -/
noncomputable def rhoCutoff (c Δ θ pθ pφ : ℝ) : ℝ :=
  annularCutoff Δ (momentumEnergy θ pθ pφ - c ^ 2)
theorem rhoCutoff_def (c Δ θ pθ pφ : ℝ) :
    rhoCutoff c Δ θ pθ pφ = annularCutoff Δ (momentumEnergy θ pθ pφ - c ^ 2) := rfl

/-- $C^\infty$ smoothness of `q ↦ rhoCutoff c Δ (q 0) (q 2) (q 3)` on `{cos (q 0) ≠ 0}`. -/
theorem contDiffOn_rhoCutoff (c Δ : ℝ) {n : ℕ∞} :
    ContDiffOn ℝ n (fun q : PhasePoint ↦ rhoCutoff c Δ (q 0) (q 2) (q 3))
      {q : PhasePoint | Real.cos (q 0) ≠ 0} := by
  have hquot : ContDiffOn ℝ n (fun q : PhasePoint ↦ q 3 ^ 2 / Real.cos (q 0) ^ 2)
      {q : PhasePoint | Real.cos (q 0) ≠ 0} :=
    ((contDiff_coord 3).pow 2).contDiffOn.div
      (((Real.contDiff_cos.comp (contDiff_coord 0)).pow 2).contDiffOn) fun _ hq ↦ pow_ne_zero 2 hq
  exact (contDiff_annularCutoff Δ).comp_contDiffOn
    (((((contDiff_coord 2).pow 2).contDiffOn.add hquot).div_const 2).sub contDiffOn_const)

theorem rhoCutoff_nonneg (c Δ θ pθ pφ : ℝ) : 0 ≤ rhoCutoff c Δ θ pθ pφ := annularCutoff_nonneg Δ _
theorem rhoCutoff_le_one (c Δ θ pθ pφ : ℝ) : rhoCutoff c Δ θ pθ pφ ≤ 1 := annularCutoff_le_one Δ _
theorem rhoCutoff_eq_zero {c Δ θ pθ pφ : ℝ} (hΔ : 0 < Δ)
    (h : |momentumEnergy θ pθ pφ - c ^ 2| ≤ Δ) : rhoCutoff c Δ θ pθ pφ = 0 :=
  annularCutoff_eq_zero_of_abs_le hΔ h
theorem rhoCutoff_eq_one {c Δ θ pθ pφ : ℝ} (hΔ : 0 < Δ)
    (h : 2 * Δ ≤ |momentumEnergy θ pθ pφ - c ^ 2|) : rhoCutoff c Δ θ pθ pφ = 1 :=
  annularCutoff_eq_one_of_two_mul_le_abs hΔ h

/-- Combined cutoff $\chi_{c,\delta}(q) = \sigma_\delta(q_0, q_1) \cdot \rho_c(q_0, q_2, q_3)$. -/
noncomputable def chiCutoff (c δ Δ : ℝ) (q : PhasePoint) : ℝ :=
  sigmaCutoff δ Δ (q 0) (q 1) * rhoCutoff c Δ (q 0) (q 2) (q 3)
theorem chiCutoff_def (c δ Δ : ℝ) (q : PhasePoint) :
    chiCutoff c δ Δ q = sigmaCutoff δ Δ (q 0) (q 1) * rhoCutoff c Δ (q 0) (q 2) (q 3) := rfl

/-- $C^\infty$ smoothness of `chiCutoff c δ Δ` on `{q | Real.cos (q 0) ≠ 0}`. -/
theorem contDiffOn_chiCutoff (c δ Δ : ℝ) {n : ℕ∞} :
    ContDiffOn ℝ n (chiCutoff c δ Δ) {q : PhasePoint | Real.cos (q 0) ≠ 0} :=
  ((contDiff_annularCutoff Δ).comp (((Real.contDiff_cos.comp (contDiff_coord 0)).mul
    (Real.contDiff_sin.comp (contDiff_coord 1))).sub contDiff_const)).contDiffOn.mul
    (contDiffOn_rhoCutoff c Δ)

theorem chiCutoff_nonneg (c δ Δ : ℝ) (q : PhasePoint) : 0 ≤ chiCutoff c δ Δ q :=
  mul_nonneg (sigmaCutoff_nonneg _ _ _ _) (rhoCutoff_nonneg _ _ _ _ _)
theorem chiCutoff_le_one (c δ Δ : ℝ) (q : PhasePoint) : chiCutoff c δ Δ q ≤ 1 :=
  (mul_le_mul_of_nonneg_left (rhoCutoff_le_one _ _ _ _ _) (sigmaCutoff_nonneg _ _ _ _)).trans
    (by linarith [sigmaCutoff_le_one δ Δ (q 0) (q 1)])
theorem chiCutoff_eq_zero_of_sigma {c δ Δ : ℝ} {q : PhasePoint} (hΔ : 0 < Δ)
    (h : |rodHeight (q 0) (q 1) - δ| ≤ Δ) : chiCutoff c δ Δ q = 0 := by
  rw [chiCutoff_def, sigmaCutoff_eq_zero hΔ h, zero_mul]
theorem chiCutoff_eq_zero_of_rho {c δ Δ : ℝ} {q : PhasePoint} (hΔ : 0 < Δ)
    (h : |momentumEnergy (q 0) (q 2) (q 3) - c ^ 2| ≤ Δ) : chiCutoff c δ Δ q = 0 := by
  rw [chiCutoff_def, rhoCutoff_eq_zero hΔ h, mul_zero]
theorem chiCutoff_eq_one_of_far {c δ Δ : ℝ} {q : PhasePoint} (hΔ : 0 < Δ)
    (hσ : 2 * Δ ≤ |rodHeight (q 0) (q 1) - δ|)
    (hρ : 2 * Δ ≤ |momentumEnergy (q 0) (q 2) (q 3) - c ^ 2|) : chiCutoff c δ Δ q = 1 := by
  rw [chiCutoff_def, sigmaCutoff_eq_one hΔ hσ, rhoCutoff_eq_one hΔ hρ, mul_one]

/-- Parametric modified vector field `\eqref{eq6}` for an arbitrary phase-space cutoff
$\chi : \mathrm{PhasePoint} \to \mathbb{R}$ (Remark 1). -/
noncomputable def modifiedFieldWithChi (μ : ℝ) (χ : PhasePoint → ℝ) (hDot Px Pz : ℝ → ℝ)
    (t : ℝ) (q : PhasePoint) : PhasePoint :=
  let θ := q 0; let φ := q 1; let pθ := q 2; let pφ := q 3; let hd := hDot t; let ch := χ q
  let θDot := pθ + ch * hd * Real.sin θ * Real.sin φ
  let φDot := (pφ - ch * hd * Real.cos θ * Real.cos φ) / Real.cos θ ^ 2
  mkPhasePoint θDot φDot
    (-(pφ ^ 2 - 2 * ch * pφ * hd * Real.cos φ * Real.cos θ +
          hd ^ 2 * Real.cos φ ^ 2 * Real.cos θ ^ 2) * Real.sin θ / Real.cos θ ^ 3 -
      μ * θDot + Real.sin θ * Real.sin φ - Px t * Real.sin θ * Real.cos φ + Pz t * Real.cos θ -
      hd ^ 2 * Real.sin θ * Real.cos θ * Real.sin φ ^ 2 +
      hd ^ 2 * Real.sin θ * Real.cos φ ^ 2 / Real.cos θ - ch * hd * pθ * Real.cos θ * Real.sin φ -
      ch * hd * pφ * Real.sin θ * Real.cos φ / Real.cos θ ^ 2)
    (-Real.cos θ * Real.cos φ - μ * φDot * Real.cos θ ^ 2 - Px t * Real.cos θ * Real.sin φ -
      hd ^ 2 * Real.sin θ ^ 2 * Real.cos φ * Real.sin φ + hd ^ 2 * Real.cos φ * Real.sin φ -
      ch * hd * pθ * Real.sin θ * Real.cos φ - ch * hd * pφ * Real.sin φ / Real.cos θ)

@[simp, grind =] theorem modifiedFieldWithChi_zero (μ : ℝ) (χ : PhasePoint → ℝ)
    (hDot Px Pz : ℝ → ℝ) (t : ℝ) (q : PhasePoint) :
    modifiedFieldWithChi μ χ hDot Px Pz t q 0 =
      q 2 + χ q * hDot t * Real.sin (q 0) * Real.sin (q 1) := rfl

@[simp, grind =] theorem modifiedFieldWithChi_one (μ : ℝ) (χ : PhasePoint → ℝ)
    (hDot Px Pz : ℝ → ℝ) (t : ℝ) (q : PhasePoint) :
    modifiedFieldWithChi μ χ hDot Px Pz t q 1 =
      (q 3 - χ q * hDot t * Real.cos (q 0) * Real.cos (q 1)) / Real.cos (q 0) ^ 2 := rfl

@[simp, grind =] theorem modifiedFieldWithChi_two (μ : ℝ) (χ : PhasePoint → ℝ)
    (hDot Px Pz : ℝ → ℝ) (t : ℝ) (q : PhasePoint) :
    modifiedFieldWithChi μ χ hDot Px Pz t q 2 =
      -(q 3 ^ 2 - 2 * χ q * q 3 * hDot t * Real.cos (q 1) * Real.cos (q 0) +
          hDot t ^ 2 * Real.cos (q 1) ^ 2 * Real.cos (q 0) ^ 2) *
          Real.sin (q 0) / Real.cos (q 0) ^ 3 -
        μ * (q 2 + χ q * hDot t * Real.sin (q 0) * Real.sin (q 1)) +
        Real.sin (q 0) * Real.sin (q 1) - Px t * Real.sin (q 0) * Real.cos (q 1) +
        Pz t * Real.cos (q 0) - hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2 +
        hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 1) ^ 2 / Real.cos (q 0) -
        χ q * hDot t * q 2 * Real.cos (q 0) * Real.sin (q 1) -
        χ q * hDot t * q 3 * Real.sin (q 0) * Real.cos (q 1) / Real.cos (q 0) ^ 2 := rfl

@[simp, grind =] theorem modifiedFieldWithChi_three (μ : ℝ) (χ : PhasePoint → ℝ)
    (hDot Px Pz : ℝ → ℝ) (t : ℝ) (q : PhasePoint) :
    modifiedFieldWithChi μ χ hDot Px Pz t q 3 =
      -Real.cos (q 0) * Real.cos (q 1) -
        μ * ((q 3 - χ q * hDot t * Real.cos (q 0) * Real.cos (q 1)) / Real.cos (q 0) ^ 2) *
          Real.cos (q 0) ^ 2 -
        Px t * Real.cos (q 0) * Real.sin (q 1) -
        hDot t ^ 2 * Real.sin (q 0) ^ 2 * Real.cos (q 1) * Real.sin (q 1) +
        hDot t ^ 2 * Real.cos (q 1) * Real.sin (q 1) -
        χ q * hDot t * q 2 * Real.sin (q 0) * Real.cos (q 1) -
        χ q * hDot t * q 3 * Real.sin (q 1) / Real.cos (q 0) := rfl

theorem modifiedFieldWithChi_def (μ : ℝ) (χ : PhasePoint → ℝ) (hDot Px Pz : ℝ → ℝ)
    (t : ℝ) (q : PhasePoint) :
    modifiedFieldWithChi μ χ hDot Px Pz t q = mkPhasePoint
      (modifiedFieldWithChi μ χ hDot Px Pz t q 0) (modifiedFieldWithChi μ χ hDot Px Pz t q 1)
      (modifiedFieldWithChi μ χ hDot Px Pz t q 2) (modifiedFieldWithChi μ χ hDot Px Pz t q 3) :=
  (mkPhasePoint_coords _).symm

/-- Time periodicity of `modifiedFieldWithChi` when `hDot`, `Px`, and `Pz` are $T$-periodic. -/
theorem periodic_modifiedFieldWithChi {μ T : ℝ} {χ : PhasePoint → ℝ} {hDot Px Pz : ℝ → ℝ}
    (hh : Function.Periodic hDot T) (hPx : Function.Periodic Px T)
    (hPz : Function.Periodic Pz T) (q : PhasePoint) :
    Function.Periodic (fun t ↦ modifiedFieldWithChi μ χ hDot Px Pz t q) T := fun t ↦
  phasePoint_ext (by simp [hh t]) (by simp [hh t])
    (by simp [hh t, hPx t, hPz t]) (by simp [hh t, hPx t])

/-- Joint $C^n$ smoothness of `modifiedFieldWithChi` on $\mathbb{R} \times \{\cos(q_0) \ne 0\}$. -/
theorem contDiffOn_modifiedFieldWithChi {n : WithTop ℕ∞} (μ : ℝ) {χ : PhasePoint → ℝ}
    {hDot Px Pz : ℝ → ℝ}
    (hχ : ContDiffOn ℝ n χ {q : PhasePoint | Real.cos (q 0) ≠ 0})
    (hh : ContDiff ℝ n hDot) (hPx : ContDiff ℝ n Px) (hPz : ContDiff ℝ n Pz) :
    ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ modifiedFieldWithChi μ χ hDot Px Pz p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) := by
  let S : Set (ℝ × PhasePoint) := univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}
  have hc (i : Fin 4) : ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ p.2 i) S :=
    ((contDiff_coord i).comp contDiff_snd).contDiffOn
  have hs0 := Real.contDiff_sin.comp_contDiffOn (hc 0)
  have hcs0 := Real.contDiff_cos.comp_contDiffOn (hc 0)
  have hs1 := Real.contDiff_sin.comp_contDiffOn (hc 1)
  have hcs1 := Real.contDiff_cos.comp_contDiffOn (hc 1)
  have hchi : ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ χ p.2) S :=
    hχ.comp contDiff_snd.contDiffOn fun _ hp ↦ hp.2
  have hhd : ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ hDot p.1) S :=
    (hh.comp contDiff_fst).contDiffOn
  have hpx : ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ Px p.1) S :=
    (hPx.comp contDiff_fst).contDiffOn
  have hpz : ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ Pz p.1) S :=
    (hPz.comp contDiff_fst).contDiffOn
  have hne (k : ℕ) : ∀ p ∈ S, Real.cos (p.2 0) ^ k ≠ 0 := fun _ hp ↦ pow_ne_zero k hp.2
  have hf0 := (hc 2).add (((hchi.mul hhd).mul hs0).mul hs1)
  have hf1 := ((hc 3).sub (((hchi.mul hhd).mul hcs0).mul hcs1)).div (hcs0.pow 2) (hne 2)
  refine contDiffOn_mkPhasePoint hf0 hf1 ?_ ?_
  · exact ((((((((((((hc 3).pow 2).sub (((((contDiffOn_const.mul hchi).mul (hc 3)).mul hhd).mul
        hcs1).mul hcs0)).add (((hhd.pow 2).mul (hcs1.pow 2)).mul (hcs0.pow 2))).neg.mul hs0).div
        (hcs0.pow 3) (hne 3)).sub (contDiffOn_const.mul hf0)).add (hs0.mul hs1)).sub
        ((hpx.mul hs0).mul hcs1)).add (hpz.mul hcs0)).sub
        ((((hhd.pow 2).mul hs0).mul hcs0).mul (hs1.pow 2))).add
        ((((hhd.pow 2).mul hs0).mul (hcs1.pow 2)).div hcs0 fun _ hp ↦ hp.2)).sub
        ((((hchi.mul hhd).mul (hc 2)).mul hcs0).mul hs1) |>.sub
        (((((hchi.mul hhd).mul (hc 3)).mul hs0).mul hcs1).div (hcs0.pow 2) (hne 2))
  · exact (((((((hcs0.neg.mul hcs1).sub ((contDiffOn_const.mul hf1).mul (hcs0.pow 2))).sub
        ((hpx.mul hcs0).mul hs1)).sub ((((hhd.pow 2).mul (hs0.pow 2)).mul hcs1).mul hs1)).add
        (((hhd.pow 2).mul hcs1).mul hs1)).sub ((((hchi.mul hhd).mul (hc 2)).mul hs0).mul hcs1)).sub
        ((((hchi.mul hhd).mul (hc 3)).mul hs1).div hcs0 fun _ hp ↦ hp.2))

/-- **Key algebraic coincidence identity**: when $\chi(q) = 1$ and $\cos(q_0) \ne 0$,
`modifiedFieldWithChi` equals `kapitzaWhitneyField`. -/
theorem modifiedFieldWithChi_const_one_eq_kapitzaWhitneyField {μ : ℝ} {χ : PhasePoint → ℝ}
    {hDot Px Pz : ℝ → ℝ} {t : ℝ} {q : PhasePoint}
    (hχ : χ q = 1) (hcos : Real.cos (q 0) ≠ 0) :
    modifiedFieldWithChi μ χ hDot Px Pz t q = kapitzaWhitneyField μ hDot Px Pz t q := by
  refine phasePoint_ext (by simp [hχ]) (by simp [hχ]) ?_ ?_
  · simp only [modifiedFieldWithChi_two, kapitzaWhitneyField_two, hχ]; field_simp [hcos]; ring
  · simp only [modifiedFieldWithChi_three, kapitzaWhitneyField_three, hχ]; field_simp [hcos]; ring

/-- Joint $C^n$ smoothness of `kapitzaWhitneyField` on $\mathbb{R} \times \{\cos(q_0) \ne 0\}$. -/
theorem contDiffOn_kapitzaWhitneyField {n : WithTop ℕ∞} (μ : ℝ) {hDot Px Pz : ℝ → ℝ}
    (hh : ContDiff ℝ n hDot) (hPx : ContDiff ℝ n Px) (hPz : ContDiff ℝ n Pz) :
    ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ kapitzaWhitneyField μ hDot Px Pz p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) :=
  (contDiffOn_modifiedFieldWithChi μ contDiffOn_const hh hPx hPz).congr fun _ hp ↦
    (modifiedFieldWithChi_const_one_eq_kapitzaWhitneyField rfl hp.2).symm

/-- Simplified form of `modifiedFieldWithChi` when $\chi(q) = 0$ and $\cos(q_0) \ne 0$. -/
theorem modifiedFieldWithChi_of_chi_eq_zero {μ : ℝ} {χ : PhasePoint → ℝ}
    {hDot Px Pz : ℝ → ℝ} {t : ℝ} {q : PhasePoint}
    (hχ : χ q = 0) (hcos : Real.cos (q 0) ≠ 0) :
    modifiedFieldWithChi μ χ hDot Px Pz t q = mkPhasePoint (q 2) (q 3 / Real.cos (q 0) ^ 2)
      (-(q 3 ^ 2 + hDot t ^ 2 * Real.cos (q 1) ^ 2 * Real.cos (q 0) ^ 2) *
          Real.sin (q 0) / Real.cos (q 0) ^ 3 - μ * q 2 + Real.sin (q 0) * Real.sin (q 1) -
        Px t * Real.sin (q 0) * Real.cos (q 1) + Pz t * Real.cos (q 0) -
        hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2 +
        hDot t ^ 2 * Real.sin (q 0) * Real.cos (q 1) ^ 2 / Real.cos (q 0))
      (-Real.cos (q 0) * Real.cos (q 1) - μ * q 3 - Px t * Real.cos (q 0) * Real.sin (q 1) -
        hDot t ^ 2 * Real.sin (q 0) ^ 2 * Real.cos (q 1) * Real.sin (q 1) +
        hDot t ^ 2 * Real.cos (q 1) * Real.sin (q 1)) := by
  refine phasePoint_ext (by simp [hχ]) (by simp [hχ]) ?_ ?_
  · simp only [modifiedFieldWithChi_two, mkPhasePoint_two, hχ]; ring
  · simp only [modifiedFieldWithChi_three, mkPhasePoint_three, hχ]; field_simp [hcos]; ring

/-- Concrete modified vector field `\eqref{eq6}` with cutoff `chiCutoff c δ Δ`. -/
noncomputable def modifiedField (μ c δ Δ : ℝ) (hDot Px Pz : ℝ → ℝ)
    (t : ℝ) (q : PhasePoint) : PhasePoint :=
  modifiedFieldWithChi μ (chiCutoff c δ Δ) hDot Px Pz t q

@[simp, grind =] theorem modifiedField_apply (μ c δ Δ : ℝ) (hDot Px Pz : ℝ → ℝ) (t : ℝ)
    (q : PhasePoint) :
    modifiedField μ c δ Δ hDot Px Pz t q =
      modifiedFieldWithChi μ (chiCutoff c δ Δ) hDot Px Pz t q := rfl

/-- Time periodicity of `modifiedField` when `hDot`, `Px`, and `Pz` are $T$-periodic. -/
theorem periodic_modifiedField {μ c δ Δ T : ℝ} {hDot Px Pz : ℝ → ℝ}
    (hh : Function.Periodic hDot T) (hPx : Function.Periodic Px T)
    (hPz : Function.Periodic Pz T) (q : PhasePoint) :
    Function.Periodic (fun t ↦ modifiedField μ c δ Δ hDot Px Pz t q) T :=
  periodic_modifiedFieldWithChi hh hPx hPz q

/-- Joint $C^\infty$ smoothness of `modifiedField` on $\mathbb{R} \times \{\cos(q_0) \ne 0\}$. -/
theorem contDiffOn_modifiedField {n : ℕ∞} (μ c δ Δ : ℝ) {hDot Px Pz : ℝ → ℝ}
    (hh : ContDiff ℝ n hDot) (hPx : ContDiff ℝ n Px) (hPz : ContDiff ℝ n Pz) :
    ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ modifiedField μ c δ Δ hDot Px Pz p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) :=
  contDiffOn_modifiedFieldWithChi μ (contDiffOn_chiCutoff c δ Δ) hh hPx hPz

/-- Outside the $2\Delta$-neighborhoods of both boundary level sets ($\Delta > 0$) on
$\{\cos(q_0) \ne 0\}$, `modifiedField` coincides with `kapitzaWhitneyField`. -/
theorem modifiedField_eq_kapitzaWhitneyField_of_far {μ c δ Δ : ℝ} {hDot Px Pz : ℝ → ℝ}
    {t : ℝ} {q : PhasePoint} (hΔ : 0 < Δ) (hσ : 2 * Δ ≤ |rodHeight (q 0) (q 1) - δ|)
    (hρ : 2 * Δ ≤ |momentumEnergy (q 0) (q 2) (q 3) - c ^ 2|) (hcos : Real.cos (q 0) ≠ 0) :
    modifiedField μ c δ Δ hDot Px Pz t q = kapitzaWhitneyField μ hDot Px Pz t q :=
  modifiedFieldWithChi_const_one_eq_kapitzaWhitneyField (chiCutoff_eq_one_of_far hΔ hσ hρ) hcos

/-! ## 5. Averaged System and Exact Fast-Time Period Average -/

/-- Phase-space vector field on `PhasePoint` for the averaged system `\eqref{eq8}` at slow time
$s \in \mathbb{R}$ ($\dot h \mapsto 0$, $\dot h^2 \mapsto \frac{1}{2} a^2 (2\pi / T)^2$). -/
noncomputable def averagedField (μ a T : ℝ) (Px Pz : ℝ → ℝ) (s : ℝ)
    (q : PhasePoint) : PhasePoint :=
  let θ := q 0; let φ := q 1; let pθ := q 2; let pφ := q 3
  let κ := (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2
  mkPhasePoint pθ (pφ / Real.cos θ ^ 2)
    (-(pφ ^ 2 + κ * Real.cos φ ^ 2 * Real.cos θ ^ 2) * Real.sin θ / Real.cos θ ^ 3 -
      μ * pθ + Real.sin θ * Real.sin φ - Px s * Real.sin θ * Real.cos φ +
      Pz s * Real.cos θ - κ * Real.sin θ * Real.cos θ * Real.sin φ ^ 2 +
      κ * Real.sin θ * Real.cos φ ^ 2 / Real.cos θ)
    (-Real.cos θ * Real.cos φ - μ * pφ - Px s * Real.cos θ * Real.sin φ -
      κ * Real.sin θ ^ 2 * Real.cos φ * Real.sin φ + κ * Real.cos φ * Real.sin φ)

@[simp, grind =] theorem averagedField_zero (μ a T : ℝ) (Px Pz : ℝ → ℝ) (s : ℝ)
    (q : PhasePoint) : averagedField μ a T Px Pz s q 0 = q 2 := rfl
@[simp, grind =] theorem averagedField_one (μ a T : ℝ) (Px Pz : ℝ → ℝ) (s : ℝ)
    (q : PhasePoint) : averagedField μ a T Px Pz s q 1 = q 3 / Real.cos (q 0) ^ 2 := rfl

@[simp, grind =] theorem averagedField_two (μ a T : ℝ) (Px Pz : ℝ → ℝ) (s : ℝ)
    (q : PhasePoint) :
    averagedField μ a T Px Pz s q 2 =
      -(q 3 ^ 2 + (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2 *
          Real.cos (q 1) ^ 2 * Real.cos (q 0) ^ 2) * Real.sin (q 0) / Real.cos (q 0) ^ 3 -
        μ * q 2 + Real.sin (q 0) * Real.sin (q 1) - Px s * Real.sin (q 0) * Real.cos (q 1) +
        Pz s * Real.cos (q 0) - (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2 *
          Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2 +
        (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2 *
          Real.sin (q 0) * Real.cos (q 1) ^ 2 / Real.cos (q 0) := rfl

@[simp, grind =] theorem averagedField_three (μ a T : ℝ) (Px Pz : ℝ → ℝ) (s : ℝ)
    (q : PhasePoint) :
    averagedField μ a T Px Pz s q 3 =
      -Real.cos (q 0) * Real.cos (q 1) - μ * q 3 - Px s * Real.cos (q 0) * Real.sin (q 1) -
        (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2 *
          Real.sin (q 0) ^ 2 * Real.cos (q 1) * Real.sin (q 1) +
        (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2 * Real.cos (q 1) * Real.sin (q 1) := rfl

theorem averagedField_def (μ a T : ℝ) (Px Pz : ℝ → ℝ) (s : ℝ) (q : PhasePoint) :
    averagedField μ a T Px Pz s q = mkPhasePoint
      (averagedField μ a T Px Pz s q 0) (averagedField μ a T Px Pz s q 1)
      (averagedField μ a T Px Pz s q 2) (averagedField μ a T Px Pz s q 3) :=
  (mkPhasePoint_coords _).symm

/-- Time periodicity of `averagedField` when `Px` and `Pz` are $T$-periodic. -/
theorem periodic_averagedField {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    (hPx : Function.Periodic Px T) (hPz : Function.Periodic Pz T) (q : PhasePoint) :
    Function.Periodic (fun s ↦ averagedField μ a T Px Pz s q) T := fun s ↦
  phasePoint_ext rfl rfl (by simp [hPx s, hPz s]) (by simp [hPx s])

/-- Joint $C^n$ smoothness of `averagedField` on $\mathbb{R} \times \{\cos(q_0) \ne 0\}$. -/
theorem contDiffOn_averagedField {n : WithTop ℕ∞} (μ a T : ℝ) {Px Pz : ℝ → ℝ}
    (hPx : ContDiff ℝ n Px) (hPz : ContDiff ℝ n Pz) :
    ContDiffOn ℝ n (fun p : ℝ × PhasePoint ↦ averagedField μ a T Px Pz p.1 p.2)
      (univ ×ˢ {q : PhasePoint | Real.cos (q 0) ≠ 0}) := by
  refine (contDiffOn_modifiedFieldWithChi μ (χ := fun _ ↦ 0)
    (hDot := fun _ ↦ Real.sqrt (1 / 2) * a * (2 * Real.pi / T))
    contDiffOn_const contDiff_const hPx hPz).congr fun p hp ↦ ?_
  rw [modifiedFieldWithChi_of_chi_eq_zero rfl hp.2, averagedField_def]
  have hsq : (Real.sqrt (1 / 2) * a * (2 * Real.pi / T)) ^ 2 =
      (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine phasePoint_ext rfl rfl ?_ ?_
  · simp only [mkPhasePoint_two, averagedField_two]; rw [hsq]
  · simp only [mkPhasePoint_three, averagedField_three]; rw [hsq]

/-- Autonomous 5D vector field on `PhasePoint × ℝ` for `\eqref{eq8}` with $\dot s = 1$. -/
noncomputable def averagedExtendedField (μ a T : ℝ) (Px Pz : ℝ → ℝ)
    (p : PhasePoint × ℝ) : PhasePoint × ℝ :=
  (averagedField μ a T Px Pz p.2 p.1, 1)

@[simp, grind =] theorem averagedExtendedField_fst (μ a T : ℝ) (Px Pz : ℝ → ℝ)
    (p : PhasePoint × ℝ) :
    (averagedExtendedField μ a T Px Pz p).1 = averagedField μ a T Px Pz p.2 p.1 := rfl
@[simp, grind =] theorem averagedExtendedField_snd (μ a T : ℝ) (Px Pz : ℝ → ℝ)
    (p : PhasePoint × ℝ) : (averagedExtendedField μ a T Px Pz p).2 = 1 := rfl

/-- Componentwise derivative characterization of solutions to `averagedExtendedField`. -/
theorem hasDerivAt_averagedExtendedField_iff {μ a T : ℝ} {Px Pz : ℝ → ℝ}
    {γ : ℝ → PhasePoint} {σ : ℝ → ℝ} {t : ℝ} :
    HasDerivAt (fun r ↦ (γ r, σ r)) (averagedExtendedField μ a T Px Pz (γ t, σ t)) t ↔
      HasDerivAt γ (averagedField μ a T Px Pz (σ t) (γ t)) t ∧ HasDerivAt σ 1 t :=
  ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

private lemma avg_quadratic_fastPivotVelocity (a : ℝ) {T : ℝ} (hT : T ≠ 0) (C₀ C₁ C₂ : ℝ) :
    T⁻¹ * ∫ τ in (0 : ℝ)..T,
        (C₀ + C₁ * (a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * τ)) +
          C₂ * (a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * τ)) ^ 2) =
      C₀ + C₂ * ((1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2) := by
  have hv : Continuous (fun τ ↦ a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * τ)) := by
    fun_prop
  have hlin : IntervalIntegrable
      (fun τ ↦ C₁ * (a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * τ))) volume 0 T :=
    (continuous_const.mul hv).intervalIntegrable 0 T
  have hsq_int : IntervalIntegrable
      (fun τ ↦ C₂ * (a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * τ)) ^ 2) volume 0 T :=
    (continuous_const.mul (hv.pow 2)).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hlin) hsq_int,
    intervalIntegral.integral_add intervalIntegrable_const hlin, intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_const_mul C₁, intervalIntegral.integral_const_mul C₂,
    integral_fastPivotVelocity_eq_zero, mul_zero, add_zero]
  have hsq : T⁻¹ * ∫ τ in (0 : ℝ)..T,
      (a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * τ)) ^ 2 =
      (1 / 2) * a ^ 2 * (2 * Real.pi / T) ^ 2 := by
    simpa only [one_div] using avg_fastPivotVelocity_sq a hT
  linear_combination C₀ * inv_mul_cancel₀ hT + C₂ * hsq

/-- **Exact fast-time period average of `\eqref{eq6}`**: for $T > 0$, any cutoff $\chi$, any slow
time $s$, and any $q$ with $\cos(q_0) \ne 0$, `ODE.periodTimeAverage` of `modifiedFieldWithChi`
equals `averagedField`. -/
theorem periodTimeAverage_modifiedFieldWithChi_eq_averagedField (μ a : ℝ) {T : ℝ} (hT : 0 < T)
    (χ : PhasePoint → ℝ) (Px Pz : ℝ → ℝ) (s : ℝ) {q : PhasePoint} (hcos : Real.cos (q 0) ≠ 0) :
    ODE.periodTimeAverage T
      (fun t τ q' ↦ modifiedFieldWithChi μ χ
        (fun _ ↦ a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * τ)) Px Pz t q') s q =
      averagedField μ a T Px Pz s q := by
  let v : ℝ → ℝ := fun τ ↦ a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * τ)
  let g : ℝ → PhasePoint := fun τ ↦ modifiedFieldWithChi μ χ (fun _ ↦ v τ) Px Pz s q
  have hv_cont : Continuous v := by fun_prop
  have hg_int : IntervalIntegrable g volume 0 T :=
    (continuous_mkPhasePoint (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).intervalIntegrable 0 T
  have hcoord (i : Fin 4) : ODE.periodTimeAverage T (fun t τ q' ↦
      modifiedFieldWithChi μ χ (fun _ ↦ v τ) Px Pz t q') s q i =
      T⁻¹ * ∫ τ in (0 : ℝ)..T, g τ i := by
    rw [ODE.periodTimeAverage_apply]
    change EuclideanSpace.proj i (T⁻¹ • ∫ τ in (0 : ℝ)..T, g τ) = _
    rw [map_smul, smul_eq_mul,
      ← (EuclideanSpace.proj i : PhasePoint →L[ℝ] ℝ).intervalIntegral_comp_comm hg_int]; rfl
  refine phasePoint_ext ?_ ?_ ?_ ?_
  · rw [hcoord 0, averagedField_zero, show (fun τ ↦ g τ 0) =
      fun τ ↦ q 2 + (χ q * Real.sin (q 0) * Real.sin (q 1)) * v τ + 0 * v τ ^ 2 by
      ext τ; simp only [g, modifiedFieldWithChi_zero]; ring,
      avg_quadratic_fastPivotVelocity a hT.ne']; ring
  · rw [hcoord 1, averagedField_one, show (fun τ ↦ g τ 1) = fun τ ↦ q 3 / Real.cos (q 0) ^ 2 +
      (-χ q * Real.cos (q 0) * Real.cos (q 1) / Real.cos (q 0) ^ 2) * v τ + 0 * v τ ^ 2 by
      ext τ; simp only [g, modifiedFieldWithChi_one]; ring,
      avg_quadratic_fastPivotVelocity a hT.ne']; ring
  · rw [hcoord 2, averagedField_two, show (fun τ ↦ g τ 2) = fun τ ↦
      (-(q 3 ^ 2) * Real.sin (q 0) / Real.cos (q 0) ^ 3 - μ * q 2 +
        Real.sin (q 0) * Real.sin (q 1) - Px s * Real.sin (q 0) * Real.cos (q 1) +
        Pz s * Real.cos (q 0)) +
      (2 * χ q * q 3 * Real.cos (q 1) * Real.cos (q 0) * Real.sin (q 0) / Real.cos (q 0) ^ 3 -
        μ * χ q * Real.sin (q 0) * Real.sin (q 1) - χ q * q 2 * Real.cos (q 0) * Real.sin (q 1) -
        χ q * q 3 * Real.sin (q 0) * Real.cos (q 1) / Real.cos (q 0) ^ 2) * v τ +
      (-Real.cos (q 1) ^ 2 * Real.cos (q 0) ^ 2 * Real.sin (q 0) / Real.cos (q 0) ^ 3 -
        Real.sin (q 0) * Real.cos (q 0) * Real.sin (q 1) ^ 2 +
        Real.sin (q 0) * Real.cos (q 1) ^ 2 / Real.cos (q 0)) * v τ ^ 2 by
      ext τ; simp only [g, modifiedFieldWithChi_two]; ring,
      avg_quadratic_fastPivotVelocity a hT.ne']; ring
  · rw [hcoord 3, averagedField_three, show (fun τ ↦ g τ 3) = fun τ ↦
      (-Real.cos (q 0) * Real.cos (q 1) - μ * q 3 - Px s * Real.cos (q 0) * Real.sin (q 1)) +
      (μ * χ q * Real.cos (q 0) * Real.cos (q 1) - χ q * q 2 * Real.sin (q 0) * Real.cos (q 1) -
        χ q * q 3 * Real.sin (q 1) / Real.cos (q 0)) * v τ +
      (-Real.sin (q 0) ^ 2 * Real.cos (q 1) * Real.sin (q 1) +
        Real.cos (q 1) * Real.sin (q 1)) * v τ ^ 2 by
      ext τ; simp only [g, modifiedFieldWithChi_three]; field_simp [hcos]; ring,
      avg_quadratic_fastPivotVelocity a hT.ne']; ring

/-- Specialization of `periodTimeAverage_modifiedFieldWithChi_eq_averagedField` to
`modifiedField`. -/
theorem periodTimeAverage_modifiedField_eq_averagedField (μ c δ Δ a : ℝ) {T : ℝ} (hT : 0 < T)
    (Px Pz : ℝ → ℝ) (s : ℝ) {q : PhasePoint} (hcos : Real.cos (q 0) ≠ 0) :
    ODE.periodTimeAverage T
      (fun t τ q' ↦ modifiedField μ c δ Δ
        (fun _ ↦ a * (2 * Real.pi / T) * Real.cos (2 * Real.pi / T * τ)) Px Pz t q') s q =
      averagedField μ a T Px Pz s q :=
  periodTimeAverage_modifiedFieldWithChi_eq_averagedField μ a hT (chiCutoff c δ Δ) Px Pz s hcos

/-! ## 6. Concrete Horizontal Force Fields from Section 3 -/

/-- $Ox$-component $P_x(t) = A \cos t$ of the rotating horizontal force field of Section 3. -/
noncomputable def rotatingForceX (A t : ℝ) : ℝ := A * Real.cos t
/-- $Oz$-component $P_z(t) = A \sin t$ of the rotating horizontal force field of Section 3. -/
noncomputable def rotatingForceZ (A t : ℝ) : ℝ := A * Real.sin t

theorem rotatingForceX_def (A t : ℝ) : rotatingForceX A t = A * Real.cos t := rfl
theorem rotatingForceZ_def (A t : ℝ) : rotatingForceZ A t = A * Real.sin t := rfl

/-- $2\pi$-periodicity of `rotatingForceX A`. -/
theorem periodic_rotatingForceX (A : ℝ) :
    Function.Periodic (rotatingForceX A) (2 * Real.pi) := fun t ↦ by simp [rotatingForceX_def]
/-- $2\pi$-periodicity of `rotatingForceZ A`. -/
theorem periodic_rotatingForceZ (A : ℝ) :
    Function.Periodic (rotatingForceZ A) (2 * Real.pi) := fun t ↦ by simp [rotatingForceZ_def]

/-- $C^n$ smoothness of `rotatingForceX A` (including $C^\infty$). -/
theorem contDiff_rotatingForceX (A : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (rotatingForceX A) :=
  contDiff_const.mul Real.contDiff_cos
/-- $C^n$ smoothness of `rotatingForceZ A` (including $C^\infty$). -/
theorem contDiff_rotatingForceZ (A : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (rotatingForceZ A) :=
  contDiff_const.mul Real.contDiff_sin

@[simp, grind =] theorem rotatingForce_sq_add_sq (A t : ℝ) :
    rotatingForceX A t ^ 2 + rotatingForceZ A t ^ 2 = A ^ 2 := by
  rw [rotatingForceX_def, rotatingForceZ_def]; linear_combination A ^ 2 * Real.sin_sq_add_cos_sq t

/-- Euclidean norm $|A|$ of the 3D rotating horizontal force vector $(A \cos t, 0, A \sin t)$. -/
theorem norm_horizontalForce_rotating (A t : ℝ) :
    ‖horizontalForce (rotatingForceX A t) (rotatingForceZ A t)‖ = |A| := by
  have hsq : ‖horizontalForce (rotatingForceX A t) (rotatingForceZ A t)‖ ^ 2 = |A| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, horizontalForce_def, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith [rotatingForce_sq_add_sq A t]
  nlinarith [norm_nonneg (horizontalForce (rotatingForceX A t) (rotatingForceZ A t)), abs_nonneg A]

/-- $Ox$-component $P_x^\alpha(t) = A \cos(\alpha - \alpha \cos t)$ of the oscillating field. -/
noncomputable def oscillatingForceX (A α t : ℝ) : ℝ := A * Real.cos (α - α * Real.cos t)
/-- $Oz$-component $P_z^\alpha(t) = A \sin(\alpha - \alpha \cos t)$ of the oscillating field. -/
noncomputable def oscillatingForceZ (A α t : ℝ) : ℝ := A * Real.sin (α - α * Real.cos t)

theorem oscillatingForceX_def (A α t : ℝ) :
    oscillatingForceX A α t = A * Real.cos (α - α * Real.cos t) := rfl
theorem oscillatingForceZ_def (A α t : ℝ) :
    oscillatingForceZ A α t = A * Real.sin (α - α * Real.cos t) := rfl

/-- $2\pi$-periodicity of `oscillatingForceX A α`. -/
theorem periodic_oscillatingForceX (A α : ℝ) :
    Function.Periodic (oscillatingForceX A α) (2 * Real.pi) := fun t ↦ by
  simp [oscillatingForceX_def]
/-- $2\pi$-periodicity of `oscillatingForceZ A α`. -/
theorem periodic_oscillatingForceZ (A α : ℝ) :
    Function.Periodic (oscillatingForceZ A α) (2 * Real.pi) := fun t ↦ by
  simp [oscillatingForceZ_def]

/-- $C^n$ smoothness of `oscillatingForceX A α` (including $C^\infty$). -/
theorem contDiff_oscillatingForceX (A α : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (oscillatingForceX A α) :=
  contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)))
/-- $C^n$ smoothness of `oscillatingForceZ A α` (including $C^\infty$). -/
theorem contDiff_oscillatingForceZ (A α : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (oscillatingForceZ A α) :=
  contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos)))

@[simp, grind =] theorem oscillatingForce_sq_add_sq (A α t : ℝ) :
    oscillatingForceX A α t ^ 2 + oscillatingForceZ A α t ^ 2 = A ^ 2 := by
  rw [oscillatingForceX_def, oscillatingForceZ_def]
  linear_combination A ^ 2 * Real.sin_sq_add_cos_sq (α - α * Real.cos t)

/-- Euclidean norm $|A|$ of $(A \cos(\alpha - \alpha\cos t), 0, A \sin(\alpha - \alpha\cos t))$. -/
theorem norm_horizontalForce_oscillating (A α t : ℝ) :
    ‖horizontalForce (oscillatingForceX A α t) (oscillatingForceZ A α t)‖ = |A| := by
  have hsq : ‖horizontalForce (oscillatingForceX A α t) (oscillatingForceZ A α t)‖ ^ 2 =
      |A| ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, horizontalForce_def, sq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linarith [oscillatingForce_sq_add_sq A α t]
  nlinarith [norm_nonneg (horizontalForce (oscillatingForceX A α t) (oscillatingForceZ A α t)),
    abs_nonneg A]

end Papers.arxiv_2105_11980
