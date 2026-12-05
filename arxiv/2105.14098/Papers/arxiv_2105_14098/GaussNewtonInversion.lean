module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Javaherian, Ben Cox, "Ray-based
   inversion accounting for scattering for biomedical ultrasound computed tomography",
   arXiv:2105.14098 (v2), https://arxiv.org/abs/2105.14098, DOI:
   https://doi.org/10.1088/1361-6420/ac28ed. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.NormalConjugateGradient
public import PaperLib.NumericalAnalysis.Approximation.RelativeL2Error
public import Papers.arxiv_2105_14098.BSplineInterpolation
public import Papers.arxiv_2105_14098.ForwardModel
public import Papers.arxiv_2105_14098.RayDiscretization
public import Papers.arxiv_2105_14098.RayHamiltonian
public import Papers.arxiv_2105_14098.RayTransport
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gauss–Newton Inversion, Matrix-Free Normal-Equation CG, and Ray–Green's–TOF Bridges

Mathematical formalization of Section 4.0 (``), Section 4.3
(``, Algorithm 1 ``), subproblem and CG
initialization sign analysis (`` and Algorithm 1), and the
Section 5.0 and Section 7 cross-module bridges, reversed-ray invariance, and percentage
relative `ℓ²` error of Ashkan Javaherian and Ben Cox, *Ray-based inversion accounting for
scattering for biomedical ultrasound tomography* (`arXiv:2105.14098v2`,
`RayToWave_v3.tex`).

## Main declarations

All declarations below reside in the `Papers.arxiv_2105_14098` namespace:

* **Section 4.0 — Real Hilbert-space misfit, Taylor linearization, and Gauss–Newton subproblem**:
  `hilbertMisfitObjective`, `discretePressureToHilbert`, `inner_discretePressureToHilbert`,
  `norm_sq_discretePressureToHilbert`, `discreteMisfitObjective_eq_hilbertMisfitObjective`,
  `hasFDerivAt_hilbertMisfitObjective`, `hasGradientAt_hilbertMisfitObjective`,
  `hilbertMisfitObjective_taylor_isLittleO`, `gaussNewtonOperator`,
  `isSelfAdjoint_gaussNewtonOperator`, `inner_gaussNewtonOperator_eq_norm_sq`,
  `inner_gaussNewtonOperator_nonneg`, `linearisedGradient`, `linearisedGradient_id_eq_zero_iff`,
  `inner_grad_steepestDescent_neg`, `eventually_hilbertMisfitObjective_lt_steepestDescent`,
  `gaussNewtonSubproblemObjective`, `gaussNewtonSubproblemObjective_eq_quadratic`,
  `hasGradientAt_gaussNewtonSubproblemObjective`, `isMinOn_univ_gaussNewtonSubproblemObjective_iff`,
  `inner_grad_neg_of_gaussNewtonNormalEq`,
  `eventually_hilbertMisfitObjective_lt_of_gaussNewtonNormalEq`.
* **Sections 4.0 & 4.3 — Subproblem and CG sign disproof**:
  `literalSubproblemObjective`, `isMinOn_univ_literalSubproblemObjective_iff`,
  `literalSubproblem_strict_ascent`,
  `exists_discreteMisfitObjective_literalSubproblem_strict_ascent`.
* **Section 4.3 — Matrix-free Gauss–Newton Conjugate Gradient (Algorithm 1)**:
  `gaussNewtonCGIter`, `gaussNewtonSoundSpeedUpdate`, `literalAlg1CGIter`,
  `gaussNewtonCGIter_eq_neg_literalAlg1CGIter`,
  `sub_literalAlg1CGIter_eq_gaussNewtonSoundSpeedUpdate`,
  `gaussNewtonCGIter_stepAlpha_eq_inner_div_hessian`, `gaussNewtonCGIter_succ_x`,
  `gaussNewtonCGIter_succ_q`, `gaussNewtonCGIter_succ_d`, `gaussNewtonCGIter_inner_q_eq_zero`,
  `gaussNewtonCGIter_hessian_conjugate`, `gaussNewtonSubproblemObjective_gaussNewtonCGIter_succ_lt`,
  `inner_grad_gaussNewtonCGIter_neg`, `eventually_hilbertMisfitObjective_lt_gaussNewtonCGIter`,
  `exists_gaussNewtonCGIter_normalEq_of_finite`, `exists_multiFreq_gaussNewtonCG_descent_witness`.
* **Sections 5.0 & 7 — Cross-module Ray–B-Spline–Green's–TOF bridges**:
  `greensAsymp2D_eq_wkbField`, `sampledDiscretisedGreens2D_straightPolarRay_homog`,
  `homogAmplitude2D_mul_sampledDiscretisedGreens2D_straightPolarRay`, `raySlownessIntegral`,
  `acousticLength_szabo_two_eq_freq_mul_raySlownessIntegral`,
  `sampledRayPhase_szabo_sub_water_div_freq_eq`, `sampledRayPhase_szabo_two_sub_water_div_freq`,
  `sampledRayPhase_szabo_two_sub_water_div_freq_straightPolarRay`,
  `exists_curvedRay_homogPhase_ne_sampledRayPhase`,
  `uniformCubicBSpline2D_rayHeun_stage_unit`,
  `exists_curvedRay_heterogeneous_heunStep_local_error`.
* **Section 7 — Reversed-ray invariance and percentage relative `ℓ²` error (`RE`)**:
  `sampledRayAbsorption_reversedRay`, `sampledRayPhase_reversedRay`, `imageRelativeError`,
  `imageRelativeError_def`, `imageRelativeError_eq_mul_relativeL2Error`,
  `imageRelativeError_nonneg`, `imageRelativeError_self`, `imageRelativeError_init`,
  `imageRelativeError_eq_zero_iff`.

## Source correspondence

* `RayToWave_v3.tex`, Section 4.0 (``, lines 395–432):
  ``, ``,
  ``, ``,
  ``.
* `RayToWave_v3.tex`, Section 4.3 (``, Algorithm 1
  ``, lines 506–542).
* `RayToWave_v3.tex`, Section 5.0 (line 545), Section 5.2 (``, lines 578–598),
  and Section 7 (``, lines 888, 928, 942, 944, 951).

## Formalization notes

1. **Section 4.0 (``, line 428) and Algorithm 1 (lines 515, 527,
   536)**: Since `p(c + δc) - p̂ ≈ δp_res + J δc`, minimizing `(1 / 2) ‖p(c + δc) - p̂‖²` to first
   order minimizes `(1 / 2) ‖J δc + δp_res‖²` (`gaussNewtonSubproblemObjective`, solving
   `∇ℱ^{(n)} + H_GN δc = 0`). Line 428 writes `|δp(δc) - δp_res|²` (`literalSubproblemObjective`)
   and Algorithm 1 initializes `r_0 ← +∇ℱ^{(n)}` (line 515), updates `r_{l+1} ← r_l - α_l z_l`
   (line 527), and outputs `c^{(n+1)} ← c^{(n)} + δc_*^{(n)}` (line 536; `literalAlg1CGIter`).
   Theorems `literalSubproblem_strict_ascent` and
   `exists_discreteMisfitObjective_literalSubproblem_strict_ascent` prove this produces strict
   ascent (`⟪∇ℱ^{(n)}, δc⟫_ℝ = ‖J δc‖² > 0`) whenever `∇ℱ^{(n)} ≠ 0`, whereas
   `gaussNewtonSubproblemObjective` and `gaussNewtonCGIter` strictly decrease the misfit.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Interval RealInnerProductSpace Topology

namespace Papers.arxiv_2105_14098

/-! ### 1. Hilbert-Space Misfit Objective and `PiLp 2` Discrete-Array Encoding -/

section HilbertMisfitDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₂]

/-- Nonlinear least-squares misfit functional `(1 / 2) * ‖F c - pHat‖ ^ 2`. -/
noncomputable def hilbertMisfitObjective (F : H₁ → H₂) (pHat : H₂) (c : H₁) : ℝ :=
  (1 / 2 : ℝ) * ‖F c - pHat‖ ^ 2

@[grind =] theorem hilbertMisfitObjective_def (F : H₁ → H₂) (pHat : H₂) (c : H₁) :
    hilbertMisfitObjective F pHat c = (1 / 2 : ℝ) * ‖F c - pHat‖ ^ 2 := by rfl
@[simp, grind =] theorem hilbertMisfitObjective_self (F : H₁ → H₂) (c : H₁) :
    hilbertMisfitObjective F (F c) c = 0 := by simp [hilbertMisfitObjective_def]

/-- Nonnegativity `0 ≤ hilbertMisfitObjective F pHat c`. -/
theorem hilbertMisfitObjective_nonneg (F : H₁ → H₂) (pHat : H₂) (c : H₁) :
    0 ≤ hilbertMisfitObjective F pHat c := by exact mul_nonneg (by positivity) (sq_nonneg _)

/-- Exact zero characterization `hilbertMisfitObjective F pHat c = 0 ↔ F c = pHat`. -/
theorem hilbertMisfitObjective_eq_zero_iff (F : H₁ → H₂) (pHat : H₂) (c : H₁) :
    hilbertMisfitObjective F pHat c = 0 ↔ F c = pHat := by
  rw [hilbertMisfitObjective_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

end HilbertMisfitDefs

section DiscretePressureEncoding

/-- Real-linear `PiLp 2` Hilbert encoding of a multi-frequency complex receiver–emitter array
`P : ℝ → Rec → Emit → ℂ` on `freqs : Finset ℝ` into
`EuclideanSpace ℝ (↥freqs × Rec × Emit × Fin 2)`. -/
def discretePressureToHilbert {Emit Rec : Type*} (freqs : Finset ℝ) :
    (ℝ → Rec → Emit → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (↥freqs × Rec × Emit × Fin 2) where
  toFun P := WithLp.toLp 2 fun idx ↦
    if idx.2.2.2 = 0 then (P idx.1.1 idx.2.1 idx.2.2.1).re else (P idx.1.1 idx.2.1 idx.2.2.1).im
  map_add' P Q := by ext idx; dsimp; split_ifs <;> rfl
  map_smul' a P := by
    ext idx
    simp only [PiLp.smul_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

@[simp, grind =] theorem discretePressureToHilbert_apply {Emit Rec : Type*} (freqs : Finset ℝ)
    (P : ℝ → Rec → Emit → ℂ) (idx : ↥freqs × Rec × Emit × Fin 2) :
    discretePressureToHilbert freqs P idx =
      if idx.2.2.2 = 0 then (P idx.1.1 idx.2.1 idx.2.2.1).re
      else (P idx.1.1 idx.2.1 idx.2.2.1).im := by rfl

/-- Real inner product on `discretePressureToHilbert` equals
`∑_{ω ∈ freqs} ∑_{e, r} Re(P(ω, r, e) * conj(Q(ω, r, e)))`. -/
theorem inner_discretePressureToHilbert {Emit Rec : Type*} [Fintype Emit] [Fintype Rec]
    (freqs : Finset ℝ) (P Q : ℝ → Rec → Emit → ℂ) :
    ⟪discretePressureToHilbert freqs P, discretePressureToHilbert freqs Q⟫_ℝ =
      ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec, (P ω r e * starRingEnd ℂ (Q ω r e)).re := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  rw [Finset.univ_eq_attach, ← Finset.sum_attach freqs]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [discretePressureToHilbert_apply, Fin.isValue, ↓reduceIte,
    show ¬((1 : Fin 2) = 0) by decide, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Isometric norm-squared identity for `discretePressureToHilbert`. -/
theorem norm_sq_discretePressureToHilbert {Emit Rec : Type*} [Fintype Emit] [Fintype Rec]
    (freqs : Finset ℝ) (P : ℝ → Rec → Emit → ℂ) :
    ‖discretePressureToHilbert freqs P‖ ^ 2 =
      ∑ ω ∈ freqs, ∑ e : Emit, ∑ r : Rec, ‖P ω r e‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_discretePressureToHilbert]
  refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun e _ ↦
    Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Exact isometric bridge from `discreteMisfitObjective` to `hilbertMisfitObjective` via
`discretePressureToHilbert`. -/
theorem discreteMisfitObjective_eq_hilbertMisfitObjective {Emit Rec : Type*}
    [Fintype Emit] [Fintype Rec] {C : Type*} (freqs : Finset ℝ)
    (A : C → ℝ → Rec → Emit → ℂ) (pHat : ℝ → Rec → Emit → ℂ) (c : C) :
    discreteMisfitObjective freqs A pHat c =
      hilbertMisfitObjective (fun c' ↦ discretePressureToHilbert freqs (A c'))
        (discretePressureToHilbert freqs pHat) c := by
  rw [discreteMisfitObjective_def, hilbertMisfitObjective_def, ← map_sub,
    norm_sq_discretePressureToHilbert]; rfl

end DiscretePressureEncoding

/-! ### 2. Linearized Gradient, Subproblem Objectives, and Gauss–Newton Normal Equation -/

section SubproblemDefs

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]

/-- Linearized objective gradient `grad + H δc` at perturbation `δc`. -/
def linearisedGradient (grad : H₁) (H : H₁ →L[ℝ] H₁) (δc : H₁) : H₁ := grad + H δc

@[grind =] theorem linearisedGradient_def (grad : H₁) (H : H₁ →L[ℝ] H₁) (δc : H₁) :
    linearisedGradient grad H δc = grad + H δc := by rfl
@[simp, grind =] theorem linearisedGradient_zero (grad : H₁) (H : H₁ →L[ℝ] H₁) :
    linearisedGradient grad H 0 = grad := by simp [linearisedGradient_def]
theorem linearisedGradient_eq_zero_iff (grad : H₁) (H : H₁ →L[ℝ] H₁) (δc : H₁) :
    linearisedGradient grad H δc = 0 ↔ H δc = -grad := by
  rw [linearisedGradient_def, add_comm, add_eq_zero_iff_eq_neg]

/-- Steepest-descent specialization: replacing `H` by `id` in `linearisedGradient grad H δc = 0`
yields `δc = -grad`. -/
theorem linearisedGradient_id_eq_zero_iff (grad δc : H₁) :
    linearisedGradient grad (ContinuousLinearMap.id ℝ H₁) δc = 0 ↔ δc = -grad := by
  rw [linearisedGradient_eq_zero_iff, ContinuousLinearMap.id_apply]

/-- Strict descent property of the steepest-descent search direction `-grad` whenever `grad ≠ 0`. -/
theorem inner_grad_steepestDescent_neg {grad : H₁} (hgrad : grad ≠ 0) :
    ⟪grad, -grad⟫_ℝ = -‖grad‖ ^ 2 ∧ ⟪grad, -grad⟫_ℝ < 0 := by
  have h : ⟪grad, -grad⟫_ℝ = -‖grad‖ ^ 2 := by rw [inner_neg_right, real_inner_self_eq_norm_sq]
  exact ⟨h, h ▸ neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hgrad))⟩

/-- Repaired linearized Gauss–Newton subproblem objective `(1 / 2) * ‖J δc + δP_res‖ ^ 2`. -/
noncomputable def gaussNewtonSubproblemObjective (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) : ℝ :=
  (1 / 2 : ℝ) * ‖J δc + δP_res‖ ^ 2

@[grind =] theorem gaussNewtonSubproblemObjective_def (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) :
    gaussNewtonSubproblemObjective J δP_res δc = (1 / 2 : ℝ) * ‖J δc + δP_res‖ ^ 2 := by rfl
@[simp, grind =] theorem gaussNewtonSubproblemObjective_zero (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    gaussNewtonSubproblemObjective J δP_res 0 = (1 / 2 : ℝ) * ‖δP_res‖ ^ 2 := by
  simp [gaussNewtonSubproblemObjective_def]
theorem gaussNewtonSubproblemObjective_nonneg (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) :
    0 ≤ gaussNewtonSubproblemObjective J δP_res δc := by
  exact mul_nonneg (by positivity) (sq_nonneg _)

/-- Literal minus-sign linearized subproblem objective `(1 / 2) * ‖J δc - δP_res‖ ^ 2`. -/
noncomputable def literalSubproblemObjective (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) : ℝ :=
  (1 / 2 : ℝ) * ‖J δc - δP_res‖ ^ 2

@[grind =] theorem literalSubproblemObjective_def (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) :
    literalSubproblemObjective J δP_res δc = (1 / 2 : ℝ) * ‖J δc - δP_res‖ ^ 2 := by rfl
@[simp, grind =] theorem literalSubproblemObjective_zero (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    literalSubproblemObjective J δP_res 0 = (1 / 2 : ℝ) * ‖δP_res‖ ^ 2 := by
  simp [literalSubproblemObjective_def]
theorem literalSubproblemObjective_nonneg (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) :
    0 ≤ literalSubproblemObjective J δP_res δc := by
  exact mul_nonneg (by positivity) (sq_nonneg _)

end SubproblemDefs

section HilbertGaussNewton

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Exact Fréchet derivative of `hilbertMisfitObjective F pHat` at `c` when `HasFDerivAt F J c`. -/
theorem hasFDerivAt_hilbertMisfitObjective {F : H₁ → H₂} {J : H₁ →L[ℝ] H₂}
    (pHat : H₂) {c : H₁} (hF : HasFDerivAt F J c) :
    HasFDerivAt (hilbertMisfitObjective F pHat) (toDual ℝ H₁ (J.adjoint (F c - pHat))) c := by
  have hsq : HasFDerivAt ((fun y : H₂ ↦ ‖y‖ ^ 2) ∘ fun c' ↦ F c' - pHat)
      ((2 • innerSL ℝ (F c - pHat)).comp J) c :=
    (hasStrictFDerivAt_norm_sq (F c - pHat)).hasFDerivAt.comp c (hF.sub_const pHat)
  refine (hsq.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    toDual_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, J.adjoint_inner_left]
  ring

/-- Exact Hilbert-space gradient `∇(hilbertMisfitObjective F pHat)(c) = J.adjoint (F c - pHat)`. -/
theorem hasGradientAt_hilbertMisfitObjective {F : H₁ → H₂} {J : H₁ →L[ℝ] H₂}
    (pHat : H₂) {c : H₁} (hF : HasFDerivAt F J c) :
    HasGradientAt (hilbertMisfitObjective F pHat) (J.adjoint (F c - pHat)) c := by
  exact hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_hilbertMisfitObjective pHat hF)

/-- First-order Taylor expansion of `hilbertMisfitObjective`:
`ℱ(c + δc) - (ℱ(c) + ⟪J.adjoint (F c - pHat), δc⟫_ℝ) = o(‖δc‖)` as `δc → 0`. -/
theorem hilbertMisfitObjective_taylor_isLittleO {F : H₁ → H₂} {J : H₁ →L[ℝ] H₂}
    (pHat : H₂) {c : H₁} (hF : HasFDerivAt F J c) :
    (fun δc : H₁ ↦ hilbertMisfitObjective F pHat (c + δc) -
        (hilbertMisfitObjective F pHat c + ⟪J.adjoint (F c - pHat), δc⟫_ℝ)) =o[𝓝 0]
      fun δc : H₁ ↦ δc := by
  have hshift : HasFDerivAt (fun δc : H₁ ↦ c + δc) (ContinuousLinearMap.id ℝ H₁) 0 := by
    simpa using (hasFDerivAt_id (0 : H₁)).const_add c
  have hc0 : HasFDerivAt (hilbertMisfitObjective F pHat)
      (toDual ℝ H₁ (J.adjoint (F c - pHat))) (c + 0) := by
    simpa only [add_zero] using hasFDerivAt_hilbertMisfitObjective pHat hF
  simpa only [Function.comp_def, ContinuousLinearMap.comp_id, add_zero, sub_zero,
    toDual_apply_apply, sub_add_eq_sub_sub] using (hc0.comp (0 : H₁) hshift).isLittleO

private lemma eventually_lt_of_hasGradientAt_inner_neg {φ : H₁ → ℝ} {g c d : H₁}
    (hφ : HasGradientAt φ g c) (hneg : ⟪g, d⟫_ℝ < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (c + t • d) < φ c := by
  have hline : HasDerivAt (fun t : ℝ ↦ c + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add c
  have hφ0 : HasFDerivAt φ (toDual ℝ H₁ g) (c + (0 : ℝ) • d) := by simpa using hφ.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ φ (c + t • d)) ⟪g, d⟫_ℝ 0 := by
    simpa only [Function.comp_def, toDual_apply_apply] using hφ0.comp_hasDerivAt 0 hline
  have hslope := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
    (nhdsWithin_mono (0 : ℝ) fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦
      Set.mem_compl_singleton_iff.mpr (ne_of_gt ht))
  filter_upwards [self_mem_nhdsWithin, hslope.eventually (Iio_mem_nhds hneg)] with t ht hlt
  simp only [zero_add, smul_eq_mul] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt ht
  rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, mul_zero, sub_lt_zero] at hmul
  simpa using hmul

/-- Small positive steps along `-J.adjoint (F c - pHat)` strictly decrease
`hilbertMisfitObjective F pHat` whenever `J.adjoint (F c - pHat) ≠ 0`. -/
theorem eventually_hilbertMisfitObjective_lt_steepestDescent {F : H₁ → H₂} {J : H₁ →L[ℝ] H₂}
    {pHat : H₂} {c : H₁} (hF : HasFDerivAt F J c) (hgrad : J.adjoint (F c - pHat) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      hilbertMisfitObjective F pHat (c + t • (-J.adjoint (F c - pHat))) <
        hilbertMisfitObjective F pHat c := by
  exact eventually_lt_of_hasGradientAt_inner_neg (hasGradientAt_hilbertMisfitObjective pHat hF)
    (inner_grad_steepestDescent_neg hgrad).2

/-- Gauss–Newton approximate Hessian operator `H_GN = J.adjoint ∘L J : H₁ →L[ℝ] H₁`. -/
noncomputable def gaussNewtonOperator (J : H₁ →L[ℝ] H₂) : H₁ →L[ℝ] H₁ := J.adjoint.comp J

theorem gaussNewtonOperator_def (J : H₁ →L[ℝ] H₂) :
    gaussNewtonOperator J = J.adjoint.comp J := by rfl
@[grind =] theorem gaussNewtonOperator_apply (J : H₁ →L[ℝ] H₂) (u : H₁) :
    gaussNewtonOperator J u = J.adjoint (J u) := by rfl
@[simp, grind =] theorem adjoint_gaussNewtonOperator (J : H₁ →L[ℝ] H₂) :
    (gaussNewtonOperator J).adjoint = gaussNewtonOperator J := by
  rw [gaussNewtonOperator_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

/-- Self-adjointness of `gaussNewtonOperator J` on `H₁`. -/
theorem isSelfAdjoint_gaussNewtonOperator (J : H₁ →L[ℝ] H₂) :
    IsSelfAdjoint (gaussNewtonOperator J) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_gaussNewtonOperator]

/-- Exact quadratic-form identity `⟪u, gaussNewtonOperator J u⟫_ℝ = ‖J u‖ ^ 2`. -/
@[simp, grind =] theorem inner_gaussNewtonOperator_eq_norm_sq (J : H₁ →L[ℝ] H₂) (u : H₁) :
    ⟪u, gaussNewtonOperator J u⟫_ℝ = ‖J u‖ ^ 2 := by
  rw [gaussNewtonOperator_apply, J.adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness `0 ≤ ⟪u, gaussNewtonOperator J u⟫_ℝ` of `gaussNewtonOperator J`. -/
theorem inner_gaussNewtonOperator_nonneg (J : H₁ →L[ℝ] H₂) (u : H₁) :
    0 ≤ ⟪u, gaussNewtonOperator J u⟫_ℝ := by
  rw [inner_gaussNewtonOperator_eq_norm_sq]; exact sq_nonneg _

/-- Nullspace coincidence `gaussNewtonOperator J u = 0 ↔ J u = 0`. -/
theorem gaussNewtonOperator_eq_zero_iff_apply_eq_zero (J : H₁ →L[ℝ] H₂) (u : H₁) :
    gaussNewtonOperator J u = 0 ↔ J u = 0 := by
  refine ⟨fun h ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp ?_, fun h ↦ ?_⟩
  · rw [← inner_gaussNewtonOperator_eq_norm_sq, h, inner_zero_right]
  · rw [gaussNewtonOperator_apply, h, map_zero]

/-- Exact quadratic expansion of `gaussNewtonSubproblemObjective` in terms of `J.adjoint δP_res`
and `gaussNewtonOperator J`. -/
theorem gaussNewtonSubproblemObjective_eq_quadratic (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) :
    gaussNewtonSubproblemObjective J δP_res δc =
      (1 / 2 : ℝ) * ‖δP_res‖ ^ 2 + ⟪J.adjoint δP_res, δc⟫_ℝ +
        (1 / 2 : ℝ) * ⟪δc, gaussNewtonOperator J δc⟫_ℝ := by
  rw [gaussNewtonSubproblemObjective_def, norm_add_sq_real, inner_gaussNewtonOperator_eq_norm_sq,
    ← J.adjoint_inner_right, real_inner_comm δc (J.adjoint δP_res)]
  ring

/-- Exact increment identity for `gaussNewtonSubproblemObjective` around any point `δc`. -/
theorem gaussNewtonSubproblemObjective_add_sub (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc h : H₁) :
    gaussNewtonSubproblemObjective J δP_res (δc + h) - gaussNewtonSubproblemObjective J δP_res δc =
      ⟪linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J) δc, h⟫_ℝ +
        (1 / 2 : ℝ) * ‖J h‖ ^ 2 := by
  rw [gaussNewtonSubproblemObjective_def, gaussNewtonSubproblemObjective_def, map_add,
    show J δc + J h + δP_res = (J δc + δP_res) + J h by abel, norm_add_sq_real,
    ← J.adjoint_inner_left, map_add, linearisedGradient_def, gaussNewtonOperator_apply,
    add_comm (J.adjoint (J δc)) (J.adjoint δP_res)]
  ring

/-- Exact gradient `∇(gaussNewtonSubproblemObjective J δP_res)(δc) = J.adjoint δP_res + H_GN δc`. -/
theorem hasGradientAt_gaussNewtonSubproblemObjective (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) :
    HasGradientAt (gaussNewtonSubproblemObjective J δP_res)
      (linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J) δc) δc := by
  have hg := hasGradientAt_hilbertMisfitObjective (-δP_res) (J.hasFDerivAt (x := δc))
  have hfun : hilbertMisfitObjective J (-δP_res) = gaussNewtonSubproblemObjective J δP_res := by
    ext u; rw [hilbertMisfitObjective_def, gaussNewtonSubproblemObjective_def, sub_neg_eq_add]
  have hgrad : J.adjoint (J δc - -δP_res) =
      linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J) δc := by
    rw [sub_neg_eq_add, map_add, add_comm, linearisedGradient_def, gaussNewtonOperator_apply]
  rwa [hfun, hgrad] at hg

/-- Global minimization of `gaussNewtonSubproblemObjective J δP_res` over `H₁` is equivalent to the
Gauss–Newton normal equation `linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J) δc = 0`.
-/
theorem isMinOn_univ_gaussNewtonSubproblemObjective_iff (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) :
    IsMinOn (gaussNewtonSubproblemObjective J δP_res) Set.univ δc ↔
      linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J) δc = 0 := by
  constructor
  · intro hmin
    have hfd := (hasGradientAt_gaussNewtonSubproblemObjective J δP_res δc).hasFDerivAt
    have hz : toDual ℝ H₁ (linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J) δc) = 0 :=
      hfd.fderiv ▸ (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
    exact (toDual ℝ H₁).map_eq_zero_iff.mp hz
  · intro hGN z _
    change gaussNewtonSubproblemObjective J δP_res δc ≤ gaussNewtonSubproblemObjective J δP_res z
    have hdiff := gaussNewtonSubproblemObjective_add_sub J δP_res δc (z - δc)
    rw [add_sub_cancel, hGN, inner_zero_left, zero_add] at hdiff
    linarith [sq_nonneg ‖J (z - δc)‖]

/-- Every solution `δc` of `linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J) δc = 0`
at `J.adjoint δP_res ≠ 0` satisfies `⟪J.adjoint δP_res, δc⟫_ℝ = -‖J δc‖ ^ 2 < 0`. -/
theorem inner_grad_neg_of_gaussNewtonNormalEq {J : H₁ →L[ℝ] H₂} {δP_res : H₂} {δc : H₁}
    (hGN : linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J) δc = 0)
    (hgrad : J.adjoint δP_res ≠ 0) :
    ⟪J.adjoint δP_res, δc⟫_ℝ = -‖J δc‖ ^ 2 ∧ ⟪J.adjoint δP_res, δc⟫_ℝ < 0 := by
  have heq : J.adjoint δP_res = -gaussNewtonOperator J δc :=
    neg_eq_iff_eq_neg.mp ((linearisedGradient_eq_zero_iff _ _ _).mp hGN).symm
  have hJne : J δc ≠ 0 := fun h0 ↦ hgrad <| by
    rw [heq, (gaussNewtonOperator_eq_zero_iff_apply_eq_zero J δc).mpr h0, neg_zero]
  have hinner : ⟪J.adjoint δP_res, δc⟫_ℝ = -‖J δc‖ ^ 2 := by
    rw [heq, inner_neg_left, gaussNewtonOperator_apply, J.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  exact ⟨hinner, hinner ▸ neg_neg_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hJne))⟩

/-- Small positive steps along any Gauss–Newton normal-equation solution `δc` strictly decrease
`hilbertMisfitObjective F pHat` whenever `J.adjoint (F c - pHat) ≠ 0`. -/
theorem eventually_hilbertMisfitObjective_lt_of_gaussNewtonNormalEq {F : H₁ → H₂}
    {J : H₁ →L[ℝ] H₂} {pHat : H₂} {c δc : H₁} (hF : HasFDerivAt F J c)
    (hGN : linearisedGradient (J.adjoint (F c - pHat)) (gaussNewtonOperator J) δc = 0)
    (hgrad : J.adjoint (F c - pHat) ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      hilbertMisfitObjective F pHat (c + t • δc) < hilbertMisfitObjective F pHat c := by
  exact eventually_lt_of_hasGradientAt_inner_neg (hasGradientAt_hilbertMisfitObjective pHat hF)
    (inner_grad_neg_of_gaussNewtonNormalEq hGN hgrad).2

/-! ### 3. Disproof of Literal Minus-Sign Linearised Subproblem -/

/-- Minimizing `literalSubproblemObjective J δP_res` over `H₁` solves the sign-inverted equation
`gaussNewtonOperator J δc = +J.adjoint δP_res` rather than `-J.adjoint δP_res`. -/
theorem isMinOn_univ_literalSubproblemObjective_iff (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (δc : H₁) :
    IsMinOn (literalSubproblemObjective J δP_res) Set.univ δc ↔
      gaussNewtonOperator J δc = J.adjoint δP_res := by
  have hfun : literalSubproblemObjective J δP_res = gaussNewtonSubproblemObjective J (-δP_res) := by
    ext u; rw [literalSubproblemObjective_def, gaussNewtonSubproblemObjective_def, sub_eq_add_neg]
  rw [hfun, isMinOn_univ_gaussNewtonSubproblemObjective_iff, linearisedGradient_eq_zero_iff,
    map_neg, neg_neg]

/-- Whenever `δc` minimizes `literalSubproblemObjective J δP_res` and `J.adjoint δP_res ≠ 0`, `δc`
has strictly positive inner product `⟪J.adjoint δP_res, δc⟫_ℝ = ‖J δc‖ ^ 2 > 0` with the gradient.
-/
theorem inner_grad_pos_of_isMinOn_literalSubproblemObjective {J : H₁ →L[ℝ] H₂} {δP_res : H₂}
    {δc : H₁} (hmin : IsMinOn (literalSubproblemObjective J δP_res) Set.univ δc)
    (hgrad : J.adjoint δP_res ≠ 0) :
    ⟪J.adjoint δP_res, δc⟫_ℝ = ‖J δc‖ ^ 2 ∧ 0 < ⟪J.adjoint δP_res, δc⟫_ℝ := by
  have hop := (isMinOn_univ_literalSubproblemObjective_iff J δP_res δc).mp hmin
  have hJne : J δc ≠ 0 := fun h0 ↦
    hgrad (hop ▸ (gaussNewtonOperator_eq_zero_iff_apply_eq_zero J δc).mpr h0)
  have hinner : ⟪J.adjoint δP_res, δc⟫_ℝ = ‖J δc‖ ^ 2 := by
    rw [← hop, gaussNewtonOperator_apply, J.adjoint_inner_left, real_inner_self_eq_norm_sq]
  exact ⟨hinner, hinner ▸ sq_pos_of_pos (norm_pos_iff.mpr hJne)⟩

/-- **Strict ascent of the minus-residual linearised subproblem**: for any linear forward operator
`J : H₁ →L[ℝ] H₂` with `J.adjoint (J c - pHat) ≠ 0`, any global minimizer `δc` of
`literalSubproblemObjective J (J c - pHat)` has `⟪J.adjoint (J c - pHat), δc⟫_ℝ = ‖J δc‖ ^ 2 > 0`
and strictly increases `hilbertMisfitObjective J pHat` by `(3 / 2) * ‖J δc‖ ^ 2 > 0`, whereas
`-δc` globally minimizes `gaussNewtonSubproblemObjective J (J c - pHat)` and strictly decreases
`hilbertMisfitObjective J pHat` by `(1 / 2) * ‖J δc‖ ^ 2 > 0`. -/
theorem literalSubproblem_strict_ascent (J : H₁ →L[ℝ] H₂) (pHat : H₂) (c : H₁) {δc : H₁}
    (hmin : IsMinOn (literalSubproblemObjective J (J c - pHat)) Set.univ δc)
    (hgrad : J.adjoint (J c - pHat) ≠ 0) :
    ⟪J.adjoint (J c - pHat), δc⟫_ℝ = ‖J δc‖ ^ 2 ∧ 0 < ⟪J.adjoint (J c - pHat), δc⟫_ℝ ∧
      hilbertMisfitObjective J pHat (c + δc) =
        hilbertMisfitObjective J pHat c + (3 / 2 : ℝ) * ‖J δc‖ ^ 2 ∧
      hilbertMisfitObjective J pHat c < hilbertMisfitObjective J pHat (c + δc) ∧
      IsMinOn (gaussNewtonSubproblemObjective J (J c - pHat)) Set.univ (-δc) ∧
      hilbertMisfitObjective J pHat (c + -δc) =
        hilbertMisfitObjective J pHat c - (1 / 2 : ℝ) * ‖J δc‖ ^ 2 ∧
      hilbertMisfitObjective J pHat (c + -δc) < hilbertMisfitObjective J pHat c := by
  obtain ⟨hinner, hpos⟩ := inner_grad_pos_of_isMinOn_literalSubproblemObjective hmin hgrad
  have hsq_pos : 0 < ‖J δc‖ ^ 2 := hinner ▸ hpos
  have hop := (isMinOn_univ_literalSubproblemObjective_iff J (J c - pHat) δc).mp hmin
  have hcod_inner : ⟪J c - pHat, J δc⟫_ℝ = ‖J δc‖ ^ 2 := by rw [← J.adjoint_inner_left, hinner]
  have hascent : hilbertMisfitObjective J pHat (c + δc) =
      hilbertMisfitObjective J pHat c + (3 / 2 : ℝ) * ‖J δc‖ ^ 2 := by
    rw [hilbertMisfitObjective_def, hilbertMisfitObjective_def, map_add,
      show J c + J δc - pHat = (J c - pHat) + J δc by abel, norm_add_sq_real, hcod_inner]; ring
  have hmin_rep : IsMinOn (gaussNewtonSubproblemObjective J (J c - pHat)) Set.univ (-δc) := by
    rw [isMinOn_univ_gaussNewtonSubproblemObjective_iff, linearisedGradient_def, map_neg, hop,
      add_neg_cancel]
  have hdescent : hilbertMisfitObjective J pHat (c + -δc) =
      hilbertMisfitObjective J pHat c - (1 / 2 : ℝ) * ‖J δc‖ ^ 2 := by
    rw [hilbertMisfitObjective_def, hilbertMisfitObjective_def, map_add, map_neg,
      show J c + -J δc - pHat = (J c - pHat) - J δc by abel, norm_sub_sq_real, hcod_inner]; ring
  exact ⟨hinner, hpos, hascent, by linarith, hmin_rep, hdescent, by linarith⟩

end HilbertGaussNewton

section ConcreteDiscreteSubproblemSignWitness

/-- **Frequency-domain ascent witness on `discreteMisfitObjective`**: there exist `freqs`, a
complex-valued additive forward map `A : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → Fin 2 → ℂ`,
data `pHat`, initial sound speed `c`, minus-residual subproblem minimizer `δc_lit`, and
plus-residual subproblem minimizer `δc_rep` such that `δc_lit` globally minimizes the
minus-residual subproblem yet strictly increases `discreteMisfitObjective`, while `c + δc_rep`
achieves `0`. -/
theorem exists_discreteMisfitObjective_literalSubproblem_strict_ascent :
    ∃ (freqs : Finset ℝ) (A : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → Fin 2 → ℂ)
      (pHat : ℝ → Fin 2 → Fin 2 → ℂ) (c δc_lit δc_rep : EuclideanSpace ℝ (Fin 2)),
      (∀ u v, A (u + v) = A u + A v) ∧
      IsMinOn (discreteMisfitObjective freqs A (pressureResidual (A c) pHat)) Set.univ δc_lit ∧
      IsMinOn (discreteMisfitObjective freqs A (-pressureResidual (A c) pHat)) Set.univ δc_rep ∧
      0 < discreteMisfitObjective freqs A pHat c ∧
      discreteMisfitObjective freqs A pHat c <
        discreteMisfitObjective freqs A pHat (c + δc_lit) ∧
      discreteMisfitObjective freqs A pHat (c + δc_rep) = 0 := by
  let freqs : Finset ℝ := {1, 2}
  let A : EuclideanSpace ℝ (Fin 2) → ℝ → Fin 2 → Fin 2 → ℂ :=
    fun u ω r e ↦ if r = e then ((ω : ℂ) + Complex.I) * (u e : ℂ) else 0
  let cStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2 + EuclideanSpace.single 1 3
  let pHat : ℝ → Fin 2 → Fin 2 → ℂ := A cStar
  let δc_lit : EuclideanSpace ℝ (Fin 2) := c - cStar
  let δc_rep : EuclideanSpace ℝ (Fin 2) := cStar - c
  have hA_add : ∀ u v : EuclideanSpace ℝ (Fin 2), A (u + v) = A u + A v := fun u v ↦ by
    ext ω r e; simp only [A, Pi.add_apply, PiLp.add_apply, Complex.ofReal_add]; split_ifs <;> ring
  have hA_sub : ∀ u v : EuclideanSpace ℝ (Fin 2), A (u - v) = A u - A v := fun u v ↦ by
    ext ω r e; simp only [A, Pi.sub_apply, PiLp.sub_apply, Complex.ofReal_sub]; split_ifs <;> ring
  have hres : pressureResidual (A c) pHat = A δc_lit := by
    ext ω r e; rw [pressureResidual_def, hA_sub]; rfl
  have hres_neg : -pressureResidual (A c) pHat = A δc_rep := by
    ext ω r e; rw [hA_sub]; dsimp only [Pi.neg_apply, Pi.sub_apply, pHat]
    rw [pressureResidual_def, neg_sub]
  have hmin_lit : IsMinOn (discreteMisfitObjective freqs A (pressureResidual (A c) pHat))
      Set.univ δc_lit := fun z _ ↦ by
    change discreteMisfitObjective freqs A (pressureResidual (A c) pHat) δc_lit ≤ _
    rw [hres, discreteMisfitObjective_self]; exact discreteMisfitObjective_nonneg freqs A _ z
  have hmin_rep : IsMinOn (discreteMisfitObjective freqs A (-pressureResidual (A c) pHat))
      Set.univ δc_rep := fun z _ ↦ by
    change discreteMisfitObjective freqs A (-pressureResidual (A c) pHat) δc_rep ≤ _
    rw [hres_neg, discreteMisfitObjective_self]; exact discreteMisfitObjective_nonneg freqs A _ z
  have hpos_c : 0 < discreteMisfitObjective freqs A pHat c := by
    by_contra hle
    have hz := le_antisymm (not_lt.mp hle) (discreteMisfitObjective_nonneg freqs A pHat c)
    have h10 := (discreteMisfitObjective_eq_zero_iff freqs A pHat c).mp hz 1 (by simp [freqs]) 0 0
    have hc0 : c 0 = 2 := by simp [c, EuclideanSpace.single]
    have hs0 : cStar 0 = 1 := by simp [cStar, EuclideanSpace.single]
    simp only [A, pHat, ↓reduceIte, hc0, hs0] at h10
    have hre := congrArg Complex.re h10; norm_num at hre
  have hquad : discreteMisfitObjective freqs A pHat (c + δc_lit) =
      4 * discreteMisfitObjective freqs A pHat c := by
    have hdiff : ∀ ω r e, A (c + δc_lit) ω r e - pHat ω r e =
        (2 : ℂ) * (A c ω r e - pHat ω r e) := fun ω r e ↦ by
      have h1 := congrFun (congrFun (congrFun (hA_add c δc_lit) ω) r) e
      have h2 := congrFun (congrFun (congrFun (hA_sub c cStar) ω) r) e
      simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
      dsimp only [δc_lit, pHat] at h1 ⊢; rw [h1, h2]; ring
    rw [discreteMisfitObjective_def, discreteMisfitObjective_def]
    simp_rw [hdiff, norm_mul, Complex.norm_ofNat, mul_pow]; norm_num [← Finset.mul_sum]; ring
  exact ⟨freqs, A, pHat, c, δc_lit, δc_rep, hA_add, hmin_lit, hmin_rep, hpos_c, by linarith,
    by rw [add_sub_cancel c cStar, discreteMisfitObjective_self]⟩

end ConcreteDiscreteSubproblemSignWitness

/-! ### 4. Section 4.3: Matrix-Free Gauss–Newton Conjugate Gradient (Algorithm 1) -/

section GaussNewtonConjugateGradient

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Matrix-free Gauss–Newton Conjugate Gradient iterate `l` solving the normal equation
`J.adjoint (J δc) = -J.adjoint δP_res` from `δc₀ = 0` via `J.normalCGIter (-δP_res) 0 l`. -/
noncomputable def gaussNewtonCGIter (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) : NormalCGState H₁ H₂ :=
  J.normalCGIter (-δP_res) 0 l

theorem gaussNewtonCGIter_def (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) :
    gaussNewtonCGIter J δP_res l = J.normalCGIter (-δP_res) 0 l := by rfl
@[simp, grind =] theorem gaussNewtonCGIter_zero_x (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    (gaussNewtonCGIter J δP_res 0).x = 0 := by simp [gaussNewtonCGIter_def]
@[simp, grind =] theorem gaussNewtonCGIter_zero_r (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    (gaussNewtonCGIter J δP_res 0).r = -δP_res := by simp [gaussNewtonCGIter_def]
@[simp, grind =] theorem gaussNewtonCGIter_zero_q (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    (gaussNewtonCGIter J δP_res 0).q = -J.adjoint δP_res := by simp [gaussNewtonCGIter_def]
@[simp, grind =] theorem gaussNewtonCGIter_zero_d (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    (gaussNewtonCGIter J δP_res 0).d = -J.adjoint δP_res := by simp [gaussNewtonCGIter_def]

/-- Updated sound-speed iterate `c^{(n + 1)} = c^{(n)} + δc_{lMax}^{(n)}` after `lMax` inner
Gauss–Newton CG iterations. -/
noncomputable def gaussNewtonSoundSpeedUpdate (c_n : H₁) (J : H₁ →L[ℝ] H₂) (δP_res : H₂)
    (lMax : ℕ) : H₁ :=
  c_n + (gaussNewtonCGIter J δP_res lMax).x

@[grind =] theorem gaussNewtonSoundSpeedUpdate_def (c_n : H₁) (J : H₁ →L[ℝ] H₂) (δP_res : H₂)
    (lMax : ℕ) :
    gaussNewtonSoundSpeedUpdate c_n J δP_res lMax =
      c_n + (gaussNewtonCGIter J δP_res lMax).x := by rfl
@[simp, grind =] theorem gaussNewtonSoundSpeedUpdate_zero (c_n : H₁) (J : H₁ →L[ℝ] H₂)
    (δP_res : H₂) :
    gaussNewtonSoundSpeedUpdate c_n J δP_res 0 = c_n := by simp [gaussNewtonSoundSpeedUpdate_def]

/-- Positive-gradient-initialized normal-equation CG trajectory `J.normalCGIter δP_res 0 l`
starting from `r₀ = +J.adjoint δP_res`. -/
noncomputable def literalAlg1CGIter (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) : NormalCGState H₁ H₂ :=
  J.normalCGIter δP_res 0 l

theorem literalAlg1CGIter_def (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) :
    literalAlg1CGIter J δP_res l = J.normalCGIter δP_res 0 l := by rfl
@[simp, grind =] theorem literalAlg1CGIter_zero_x (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    (literalAlg1CGIter J δP_res 0).x = 0 := by simp [literalAlg1CGIter_def]
@[simp, grind =] theorem literalAlg1CGIter_zero_r (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    (literalAlg1CGIter J δP_res 0).r = δP_res := by simp [literalAlg1CGIter_def]
@[simp, grind =] theorem literalAlg1CGIter_zero_q (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    (literalAlg1CGIter J δP_res 0).q = J.adjoint δP_res := by simp [literalAlg1CGIter_def]
@[simp, grind =] theorem literalAlg1CGIter_zero_d (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    (literalAlg1CGIter J δP_res 0).d = J.adjoint δP_res := by simp [literalAlg1CGIter_def]

/-- Exact componentwise sign-reversal symmetry between `gaussNewtonCGIter` and `literalAlg1CGIter`
at every iteration `l`. -/
theorem gaussNewtonCGIter_eq_neg_literalAlg1CGIter (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) :
    gaussNewtonCGIter J δP_res l =
      ⟨-(literalAlg1CGIter J δP_res l).x, -(literalAlg1CGIter J δP_res l).r,
        -(literalAlg1CGIter J δP_res l).q, -(literalAlg1CGIter J δP_res l).d⟩ := by
  rw [gaussNewtonCGIter_def, literalAlg1CGIter_def]
  induction l with
  | zero => ext <;> simp
  | succ k ih =>
    rw [ContinuousLinearMap.normalCGIter_succ, ContinuousLinearMap.normalCGIter_succ, ih]
    set st := J.normalCGIter δP_res 0 k
    by_cases hq : st.q = 0
    · have hnq : (-st.q : H₁) = 0 := by simp [hq]
      rw [ContinuousLinearMap.normalCGStep_eq_self_of_q_eq_zero J hq,
        ContinuousLinearMap.normalCGStep_eq_self_of_q_eq_zero J hnq]
    · have hnq : (-st.q : H₁) ≠ 0 := neg_ne_zero.mpr hq
      have hα : NormalCGState.stepAlpha J ⟨-st.x, -st.r, -st.q, -st.d⟩ = st.stepAlpha J := by
        simp [NormalCGState.stepAlpha_def]
      have hr : -st.r - st.stepAlpha J • J (-st.d) = -(st.r - st.stepAlpha J • J st.d) := by
        rw [map_neg, smul_neg]; abel
      rw [ContinuousLinearMap.normalCGStep_of_q_ne_zero J hq,
        ContinuousLinearMap.normalCGStep_of_q_ne_zero J hnq]
      ext <;> dsimp only
      · rw [hα, smul_neg, ← neg_add]
      · rw [hα, hr]
      · rw [hα, hr, map_neg]
      · rw [hα, hr, map_neg, NormalCGState.stepBeta_def, NormalCGState.stepBeta_def, norm_neg,
          norm_neg, smul_neg, ← neg_add]

/-- Subtracting `literalAlg1CGIter` from `c_n` recovers `gaussNewtonSoundSpeedUpdate` identically.
-/
theorem sub_literalAlg1CGIter_eq_gaussNewtonSoundSpeedUpdate (c_n : H₁) (J : H₁ →L[ℝ] H₂)
    (δP_res : H₂) (lMax : ℕ) :
    c_n - (literalAlg1CGIter J δP_res lMax).x =
      gaussNewtonSoundSpeedUpdate c_n J δP_res lMax := by
  rw [gaussNewtonSoundSpeedUpdate_def, gaussNewtonCGIter_eq_neg_literalAlg1CGIter, sub_eq_add_neg]

/-- Codomain residual invariant `(st_l).r = -(J (st_l).x + δP_res)` along `gaussNewtonCGIter`. -/
theorem gaussNewtonCGIter_r_eq (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) :
    (gaussNewtonCGIter J δP_res l).r = -(J (gaussNewtonCGIter J δP_res l).x + δP_res) := by
  rw [gaussNewtonCGIter_def, J.normalCGIter_r_eq]; abel

/-- Normal-equation residual invariant `(st_l).q = -linearisedGradient (J† δP_res) H_GN (st_l).x`.
-/
theorem gaussNewtonCGIter_q_eq_neg_linearisedGradient (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) :
    (gaussNewtonCGIter J δP_res l).q =
      -linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J)
        (gaussNewtonCGIter J δP_res l).x := by
  rw [gaussNewtonCGIter_def, J.normalCGIter_q_eq, ← gaussNewtonCGIter_def, gaussNewtonCGIter_r_eq,
    map_neg, map_add, linearisedGradient_def, gaussNewtonOperator_apply, add_comm]

/-- Inner-product quotient form `α_l = ⟪q_l, q_l⟫_ℝ / ⟪d_l, H_GN d_l⟫_ℝ` of the CG step size. -/
theorem gaussNewtonCGIter_stepAlpha_eq_inner_div_hessian (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) :
    (gaussNewtonCGIter J δP_res l).stepAlpha J =
      ⟪(gaussNewtonCGIter J δP_res l).q, (gaussNewtonCGIter J δP_res l).q⟫_ℝ /
        ⟪(gaussNewtonCGIter J δP_res l).d,
          gaussNewtonOperator J (gaussNewtonCGIter J δP_res l).d⟫_ℝ := by
  rw [NormalCGState.stepAlpha_def, real_inner_self_eq_norm_sq,
    inner_gaussNewtonOperator_eq_norm_sq]

/-- Sound-speed perturbation update recurrence `δc_{l+1} = δc_l + α_l • d_l`. -/
theorem gaussNewtonCGIter_succ_x (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) :
    (gaussNewtonCGIter J δP_res (l + 1)).x =
      (gaussNewtonCGIter J δP_res l).x +
        (gaussNewtonCGIter J δP_res l).stepAlpha J • (gaussNewtonCGIter J δP_res l).d := by
  rw [gaussNewtonCGIter_def, ContinuousLinearMap.normalCGIter_succ,
    ContinuousLinearMap.normalCGStep_x, ← gaussNewtonCGIter_def]

/-- Normal-residual update recurrence `q_{l+1} = q_l - α_l • gaussNewtonOperator J d_l`. -/
theorem gaussNewtonCGIter_succ_q (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) :
    (gaussNewtonCGIter J δP_res (l + 1)).q =
      (gaussNewtonCGIter J δP_res l).q -
        (gaussNewtonCGIter J δP_res l).stepAlpha J •
          gaussNewtonOperator J (gaussNewtonCGIter J δP_res l).d := by
  rw [gaussNewtonCGIter_def, J.normalCGIter_succ_q, ← gaussNewtonCGIter_def,
    gaussNewtonOperator_apply]

/-- Conjugate search-direction recurrence `d_{l+1} = q_{l+1} + β_l • d_l`. -/
theorem gaussNewtonCGIter_succ_d (J : H₁ →L[ℝ] H₂) (δP_res : H₂) (l : ℕ) :
    (gaussNewtonCGIter J δP_res (l + 1)).d =
      (gaussNewtonCGIter J δP_res (l + 1)).q +
        NormalCGState.stepBeta (gaussNewtonCGIter J δP_res l).q
          (gaussNewtonCGIter J δP_res (l + 1)).q • (gaussNewtonCGIter J δP_res l).d := by
  rw [gaussNewtonCGIter_def, J.normalCGIter_succ_d, ← gaussNewtonCGIter_def,
    ← gaussNewtonCGIter_def]

/-- Mutual orthogonality `⟪q_j, q_l⟫_ℝ = 0` (`j < l`) of inner normal residuals. -/
theorem gaussNewtonCGIter_inner_q_eq_zero (J : H₁ →L[ℝ] H₂) (δP_res : H₂) {j l : ℕ} (hjl : j < l) :
    ⟪(gaussNewtonCGIter J δP_res j).q, (gaussNewtonCGIter J δP_res l).q⟫_ℝ = 0 := by
  exact J.normalCGIter_inner_q_eq_zero (-δP_res) 0 hjl

/-- Mutual `gaussNewtonOperator J`-conjugacy `⟪d_j, gaussNewtonOperator J d_l⟫_ℝ = 0` (`j < l`). -/
theorem gaussNewtonCGIter_hessian_conjugate (J : H₁ →L[ℝ] H₂) (δP_res : H₂) {j l : ℕ}
    (hjl : j < l) :
    ⟪(gaussNewtonCGIter J δP_res j).d,
      gaussNewtonOperator J (gaussNewtonCGIter J δP_res l).d⟫_ℝ = 0 := by
  rw [gaussNewtonOperator_apply, J.adjoint_inner_right]
  exact J.normalCGIter_inner_apply_d_eq_zero (-δP_res) 0 hjl

/-- Exact equality `gaussNewtonSubproblemObjective J δP_res (st_l).x = (1 / 2) * ‖(st_l).r‖ ^ 2`. -/
theorem gaussNewtonSubproblemObjective_gaussNewtonCGIter_eq (J : H₁ →L[ℝ] H₂) (δP_res : H₂)
    (l : ℕ) :
    gaussNewtonSubproblemObjective J δP_res (gaussNewtonCGIter J δP_res l).x =
      (1 / 2 : ℝ) * ‖(gaussNewtonCGIter J δP_res l).r‖ ^ 2 := by
  rw [gaussNewtonCGIter_r_eq, norm_neg, gaussNewtonSubproblemObjective_def]

/-- Strict monotonic decrease of `gaussNewtonSubproblemObjective` at every active CG step. -/
theorem gaussNewtonSubproblemObjective_gaussNewtonCGIter_succ_lt (J : H₁ →L[ℝ] H₂) (δP_res : H₂)
    {l : ℕ} (hq : (gaussNewtonCGIter J δP_res l).q ≠ 0) :
    gaussNewtonSubproblemObjective J δP_res (gaussNewtonCGIter J δP_res (l + 1)).x <
      gaussNewtonSubproblemObjective J δP_res (gaussNewtonCGIter J δP_res l).x := by
  rw [gaussNewtonSubproblemObjective_gaussNewtonCGIter_eq,
    gaussNewtonSubproblemObjective_gaussNewtonCGIter_eq]
  exact mul_lt_mul_of_pos_left (J.normalCGIter_norm_succ_r_sq_lt (-δP_res) 0 hq) (by positivity)

/-- Monotonic nonincrease of `gaussNewtonSubproblemObjective` across all CG iterations `l : ℕ`. -/
theorem gaussNewtonSubproblemObjective_gaussNewtonCGIter_antitone (J : H₁ →L[ℝ] H₂)
    (δP_res : H₂) :
    Antitone fun l ↦
      gaussNewtonSubproblemObjective J δP_res (gaussNewtonCGIter J δP_res l).x := by
  intro j l hjl; dsimp only
  rw [gaussNewtonSubproblemObjective_gaussNewtonCGIter_eq,
    gaussNewtonSubproblemObjective_gaussNewtonCGIter_eq]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (J.normalCGIter_norm_r_antitone (-δP_res) 0 hjl) 2)
    (by positivity)

/-- **Truncated CG Strict Descent Theorem**: for every truncation budget `l ≥ 1`, if
`J.adjoint δP_res ≠ 0`, then `⟪J.adjoint δP_res, (gaussNewtonCGIter J δP_res l).x⟫_ℝ < 0`. -/
theorem inner_grad_gaussNewtonCGIter_neg (J : H₁ →L[ℝ] H₂) {δP_res : H₂}
    (hgrad : J.adjoint δP_res ≠ 0) {l : ℕ} (hl : 1 ≤ l) :
    ⟪J.adjoint δP_res, (gaussNewtonCGIter J δP_res l).x⟫_ℝ < 0 := by
  have hq0 : (gaussNewtonCGIter J δP_res 0).q ≠ 0 := by
    rw [gaussNewtonCGIter_zero_q]; exact neg_ne_zero.mpr hgrad
  have hlt1 := gaussNewtonSubproblemObjective_gaussNewtonCGIter_succ_lt J δP_res hq0
  rw [gaussNewtonCGIter_zero_x, gaussNewtonSubproblemObjective_zero] at hlt1
  have hlt : gaussNewtonSubproblemObjective J δP_res (gaussNewtonCGIter J δP_res l).x <
      (1 / 2 : ℝ) * ‖δP_res‖ ^ 2 :=
    (gaussNewtonSubproblemObjective_gaussNewtonCGIter_antitone J δP_res hl).trans_lt hlt1
  rw [gaussNewtonSubproblemObjective_eq_quadratic] at hlt
  linarith [inner_gaussNewtonOperator_nonneg J (gaussNewtonCGIter J δP_res l).x]

/-- Every truncated Gauss–Newton CG iterate `l ≥ 1` yields a strict descent direction for
`hilbertMisfitObjective F pHat` whenever `J.adjoint (F c - pHat) ≠ 0`. -/
theorem eventually_hilbertMisfitObjective_lt_gaussNewtonCGIter {F : H₁ → H₂} {J : H₁ →L[ℝ] H₂}
    {pHat : H₂} {c : H₁} (hF : HasFDerivAt F J c) (hgrad : J.adjoint (F c - pHat) ≠ 0)
    {l : ℕ} (hl : 1 ≤ l) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      hilbertMisfitObjective F pHat (c + t • (gaussNewtonCGIter J (F c - pHat) l).x) <
        hilbertMisfitObjective F pHat c := by
  exact eventually_lt_of_hasGradientAt_inner_neg (hasGradientAt_hilbertMisfitObjective pHat hF)
    (inner_grad_gaussNewtonCGIter_neg J hgrad hl)

/-- Finite-dimensional termination of `gaussNewtonCGIter` in `k ≤ Module.finrank ℝ H₁` steps. -/
theorem exists_gaussNewtonCGIter_normalEq_of_finite [Module.Finite ℝ H₁]
    (J : H₁ →L[ℝ] H₂) (δP_res : H₂) :
    ∃ k ≤ Module.finrank ℝ H₁,
      (gaussNewtonCGIter J δP_res k).q = 0 ∧
      linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J)
        (gaussNewtonCGIter J δP_res k).x = 0 ∧
      IsMinOn (gaussNewtonSubproblemObjective J δP_res) Set.univ
        (gaussNewtonCGIter J δP_res k).x := by
  obtain ⟨k, hk_le, hqk⟩ := J.exists_normalCGIter_q_eq_zero_of_finiteDimensional (-δP_res) 0
  have hqk' : (gaussNewtonCGIter J δP_res k).q = 0 := hqk
  have hGN : linearisedGradient (J.adjoint δP_res) (gaussNewtonOperator J)
      (gaussNewtonCGIter J δP_res k).x = 0 := by
    have h := gaussNewtonCGIter_q_eq_neg_linearisedGradient J δP_res k
    rw [hqk'] at h; exact neg_eq_zero.mp h.symm
  exact ⟨k, hk_le, hqk', hGN,
    (isMinOn_univ_gaussNewtonSubproblemObjective_iff J δP_res _).mpr hGN⟩

end GaussNewtonConjugateGradient

section MultiFreqUSTNonVacuity

/-- Anisotropic two-parameter non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` verifying two-step
CG activity (`q₀ ≠ 0`, `q₁ ≠ 0`, `q₂ = 0`), Krylov orthogonality, `H_GN`-conjugacy, strict descent
for both `l = 1` and `l = 2`, exact zero misfit at `gaussNewtonSoundSpeedUpdate ... 2`, and strict
ascent along `literalAlg1CGIter`. -/
theorem exists_multiFreq_gaussNewtonCG_descent_witness :
    let J := ContinuousLinearMap.normalCGDiagFinTwo
    let cStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let c₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 2 + EuclideanSpace.single 1 2
    let pHat := J cStar
    let δP_res := J c₀ - pHat
    let st := gaussNewtonCGIter J δP_res
    (st 0).q ≠ 0 ∧ (st 1).q ≠ 0 ∧ (st 2).q = 0 ∧
      ⟪(st 0).q, (st 1).q⟫_ℝ = 0 ∧ ⟪(st 0).d, gaussNewtonOperator J (st 1).d⟫_ℝ = 0 ∧
      ⟪J.adjoint δP_res, (st 1).x⟫_ℝ < 0 ∧ ⟪J.adjoint δP_res, (st 2).x⟫_ℝ < 0 ∧
      hilbertMisfitObjective J pHat (gaussNewtonSoundSpeedUpdate c₀ J δP_res 2) = 0 ∧
      hilbertMisfitObjective J pHat c₀ <
        hilbertMisfitObjective J pHat (c₀ + (literalAlg1CGIter J δP_res 2).x) := by
  intro J cStar c₀ pHat δP_res st
  obtain ⟨hq0_w, hq1_w, _, _, hq2_w, hx2_w⟩ := ContinuousLinearMap.normalCGIter_diagFinTwo_witness
  let b : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 2
  have hsub : c₀ - cStar = cStar := by
    ext i; fin_cases i <;> simp [c₀, cStar, EuclideanSpace.single] <;> ring
  have hJcStar : J cStar = b := by
    simpa [J, cStar, b] using ContinuousLinearMap.normalCGDiagFinTwo_apply_add_single 1 1
  have hres_eq : δP_res = b := by change J c₀ - J cStar = b; rw [← map_sub, hsub, hJcStar]
  have hst_neg : ∀ l, st l = ⟨-(J.normalCGIter b 0 l).x, -(J.normalCGIter b 0 l).r,
      -(J.normalCGIter b 0 l).q, -(J.normalCGIter b 0 l).d⟩ := fun l ↦ by
    simpa only [st, literalAlg1CGIter_def, hres_eq] using
      gaussNewtonCGIter_eq_neg_literalAlg1CGIter J δP_res l
  have hq0 : (st 0).q ≠ 0 := by rw [hst_neg 0]; exact neg_ne_zero.mpr hq0_w
  have hgrad : J.adjoint δP_res ≠ 0 := by
    have h := hq0; rwa [gaussNewtonCGIter_zero_q, neg_ne_zero] at h
  have hupd2 : gaussNewtonSoundSpeedUpdate c₀ J δP_res 2 = cStar := by
    rw [gaussNewtonSoundSpeedUpdate_def, show (gaussNewtonCGIter J δP_res 2).x = (st 2).x from rfl,
      hst_neg 2, hx2_w, ← sub_eq_add_neg]
    ext i; fin_cases i <;> simp [c₀, cStar, EuclideanSpace.single] <;> ring
  have hmin_lit : IsMinOn (literalSubproblemObjective J (J c₀ - pHat)) Set.univ
      (literalAlg1CGIter J δP_res 2).x := by
    rw [isMinOn_univ_literalSubproblemObjective_iff]
    change J.adjoint (J (J.normalCGIter δP_res 0 2).x) = J.adjoint δP_res
    rw [hres_eq, hx2_w, hJcStar]
  exact ⟨hq0, by rw [hst_neg 1]; exact neg_ne_zero.mpr hq1_w, by rw [hst_neg 2, hq2_w, neg_zero],
    gaussNewtonCGIter_inner_q_eq_zero J δP_res Nat.zero_lt_one,
    gaussNewtonCGIter_hessian_conjugate J δP_res Nat.zero_lt_one,
    inner_grad_gaussNewtonCGIter_neg J hgrad le_rfl,
    inner_grad_gaussNewtonCGIter_neg J hgrad (by decide),
    by rw [hupd2]; exact hilbertMisfitObjective_self J cStar,
    (literalSubproblem_strict_ascent J pHat c₀ hmin_lit hgrad).2.2.2.1⟩

end MultiFreqUSTNonVacuity

/-! ### 5. Cross-Module Ray–B-Spline–Green's–TOF Bridges (Sections 5.0 & 7) -/

section GreensAndWKBBridges

/-- Exact bridge identifying `greensAsymp2D` (`ForwardModel`) with `wkbField` (`RayTransport`) at
the cylindrical `π / 4` phase shift. -/
theorem greensAsymp2D_eq_wkbField {d : ℕ}
    (A φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    greensAsymp2D A φ x x' = wkbField (fun y ↦ A y x') (fun y ↦ φ y x') (Real.pi / 4) x := by
  rw [greensAsymp2D_def, wkbField_def]; push_cast; rfl

/-- **Homogeneous 2D Consistency of `sampledDiscretisedGreens2D`**: in a homogeneous 2D medium
(`c ≡ c₀ > 0`, `α ≡ α₀`, `k ≡ k₀`) along `straightPolarRay x_e` with `0 < s₁` and `0 < sₘ`,
`sampledDiscretisedGreens2D` recovers the exact product of `homogAbsorptionFactor`, cylindrical
spreading `√(s₁ / sₘ)`, and complex oscillatory phase `exp(i (homogPhase k₀ x x_e + π / 4))`. -/
theorem sampledDiscretisedGreens2D_straightPolarRay_homog
    (x_e : EuclideanSpace ℝ (Fin 2)) {c₀ s₁ sₘ : ℝ} (hc₀ : 0 < c₀) (hs₁ : 0 < s₁) (hsₘ : 0 < sₘ)
    (α₀ k₀ θ : ℝ) :
    sampledDiscretisedGreens2D (fun _ ↦ c₀) (fun _ ↦ α₀) (fun _ ↦ k₀)
        (straightPolarRay x_e) 0 s₁ sₘ θ 0 0 =
      ((homogAbsorptionFactor (α₀ • polarUnitVec θ) (straightPolarRay x_e sₘ θ) x_e *
          Real.sqrt (s₁ / sₘ) : ℝ) : ℂ) *
        Complex.exp (Complex.I *
          ((homogPhase k₀ (straightPolarRay x_e sₘ θ) x_e : ℂ) + (Real.pi / 4 : ℂ))) := by
  have habs : sampledRayAbsorption (fun _ ↦ α₀) (straightPolarRay x_e) 0 sₘ θ =
      homogAbsorptionFactor (α₀ • polarUnitVec θ) (straightPolarRay x_e sₘ θ) x_e := by
    rw [sampledRayAbsorption_apply, ← rayAbsorptionFactor_def (fun _ ↦ α₀)
      (fun s ↦ x_e + s • polarUnitVec θ),
      rayAbsorptionFactor_straight_eq_homogAbsorptionFactor α₀ (norm_polarUnitVec θ) sₘ,
      ← straightPolarRay_apply]
  have hphase : sampledRayPhase (fun _ ↦ k₀) (straightPolarRay x_e) 0 sₘ θ 0 0 =
      homogPhase k₀ (straightPolarRay x_e sₘ θ) x_e := by
    rw [sampledRayPhase_apply, homogPhase_def, straightPolarRay_apply, add_sub_cancel_left,
      norm_smul, norm_polarUnitVec, mul_one, Real.norm_eq_abs, abs_of_pos hsₘ,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; simp [mul_comm]
  rw [sampledDiscretisedGreens2D_def]; dsimp only
  rw [sampledGreens2D_apply, habs, sampledGeomAmplitude_straightPolarRay x_e hc₀ hs₁ hsₘ θ, hphase]

/-- Reference-point amplitude closure in a homogeneous 2D medium (`0 < k₀`, `0 < c₀`, `0 < s₁`,
`0 < sₘ`): scaling `sampledDiscretisedGreens2D` by `homogAmplitude2D k₀ s₁` recovers
`greensAsymp2D` with `homogAmp2D` and `homogAbsorptionFactor` at `straightPolarRay x_e sₘ θ`. -/
theorem homogAmplitude2D_mul_sampledDiscretisedGreens2D_straightPolarRay
    (x_e : EuclideanSpace ℝ (Fin 2)) {c₀ k₀ s₁ sₘ : ℝ} (hc₀ : 0 < c₀) (hk₀ : 0 < k₀)
    (hs₁ : 0 < s₁) (hsₘ : 0 < sₘ) (α₀ θ : ℝ) :
    (homogAmplitude2D k₀ s₁ : ℂ) *
        sampledDiscretisedGreens2D (fun _ ↦ c₀) (fun _ ↦ α₀) (fun _ ↦ k₀)
          (straightPolarRay x_e) 0 s₁ sₘ θ 0 0 =
      greensAsymp2D
        (fun y z ↦ homogAbsorptionFactor (α₀ • polarUnitVec θ) y z * homogAmp2D k₀ y z)
        (homogPhase k₀) (straightPolarRay x_e sₘ θ) x_e := by
  rw [sampledDiscretisedGreens2D_straightPolarRay_homog x_e hc₀ hs₁ hsₘ α₀ k₀ θ, greensAsymp2D_def]
  have hdist : ‖straightPolarRay x_e sₘ θ - x_e‖ = sₘ := by
    rw [straightPolarRay_apply, add_sub_cancel_left, norm_smul, norm_polarUnitVec, mul_one,
      Real.norm_eq_abs, abs_of_pos hsₘ]
  have hamp : homogAmplitude2D k₀ s₁ * Real.sqrt (s₁ / sₘ) =
      homogAmp2D k₀ (straightPolarRay x_e sₘ θ) x_e := by
    have h8 : 0 < 8 * Real.pi * k₀ := by positivity
    rw [homogAmplitude2D_def, homogAmp2D_eq_rpow_mul_norm, hdist, Real.sqrt_mul h8.le,
      Real.sqrt_div hs₁.le, mul_inv, show -(1 / 2 : ℝ) = -((1 / 2 : ℝ)) by ring,
      Real.rpow_neg (mul_pos h8 hsₘ).le, ← Real.sqrt_eq_rpow, Real.sqrt_mul h8.le, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hs₁).ne']
  rw [← mul_assoc, ← Complex.ofReal_mul]; congr 1; exact_mod_cast (by rw [← hamp]; ring)

end GreensAndWKBBridges

private lemma norm_single_unit_fin2 (i : Fin 2) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

private lemma norm_pair_basis_fin2 (a b : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  have heq : ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      norm_single_unit_fin2, norm_single_unit_fin2]
    simp only [Real.norm_eq_abs, sq_abs, mul_one, EuclideanSpace.inner_single_left]
    have h01 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by
      simp [EuclideanSpace.single]
    rw [h01]; ring
  rw [← heq, Real.sqrt_sq (norm_nonneg _)]

section SlownessAndBroadbandPhaseBridges

/-- Ray slowness (time-of-flight) integral `∫ s in s₀..sₘ, (c (xRay s θ))⁻¹` along a linked 2D ray.
-/
noncomputable def raySlownessIntegral (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ sₘ θ : ℝ) : ℝ :=
  ∫ s in s₀..sₘ, (c (xRay s θ))⁻¹

@[grind =] theorem raySlownessIntegral_def (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ sₘ θ : ℝ) :
    raySlownessIntegral c xRay s₀ sₘ θ = ∫ s in s₀..sₘ, (c (xRay s θ))⁻¹ := by rfl
@[simp, grind =] theorem raySlownessIntegral_same (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (s₀ θ : ℝ) :
    raySlownessIntegral c xRay s₀ s₀ θ = 0 := by simp [raySlownessIntegral_def]

/-- In a homogeneous medium `c ≡ c₀`, `raySlownessIntegral` evaluates to `(sₘ - s₀) / c₀`. -/
theorem raySlownessIntegral_const (c₀ : ℝ) (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s₀ sₘ θ : ℝ) :
    raySlownessIntegral (fun _ ↦ c₀) xRay s₀ sₘ θ = (sₘ - s₀) / c₀ := by
  rw [raySlownessIntegral_def, intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv]

/-- Bridge between Fermat's `acousticLength` (`RayHamiltonian`) at Szabo exponent `y = 2` and
`ω * raySlownessIntegral` along any unit-speed ray trajectory. -/
theorem acousticLength_szabo_two_eq_freq_mul_raySlownessIntegral
    (c α : EuclideanSpace ℝ (Fin 2) → ℝ) (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    {s₀ sₘ θ : ℝ} (ω : ℝ) (hunit : ∀ s ∈ [[s₀, sₘ]], ‖deriv (fun s' ↦ xRay s' θ) s‖ = 1) :
    acousticLength (fun x ↦ szaboRealWavenumber (c x) (α x) 2 ω) (fun s ↦ xRay s θ) s₀ sₘ =
      ω * raySlownessIntegral c xRay s₀ sₘ θ := by
  rw [acousticLength_def, raySlownessIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [szaboRealWavenumber_two, hunit s hs, mul_one, div_eq_mul_inv]

/-- General Szabo phase-discrepancy-over-frequency identity for arbitrary power-law exponent `y`,
subtracting the homogeneous water phase `homogPhase (ω / c₀) (xRay sₘ θ) (xRay s₀ θ)`
(`eq:phase-homogenous`): `(φ(ω) - φ₀(ω)) / ω` decomposes into
`raySlownessIntegral c xRay s₀ sₘ θ - ‖xRay sₘ θ - xRay s₀ θ‖ / c₀` plus the dispersive term
`(tan(π y / 2) / ω) * ∫_{s₀}^{sₘ} α(x(s, θ)) ds`. -/
theorem sampledRayPhase_szabo_sub_water_div_freq_eq
    (c α : EuclideanSpace ℝ (Fin 2) → ℝ) (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    {s₀ sₘ θ y c₀ ω : ℝ} (hω : ω ≠ 0)
    (hc_int : IntervalIntegrable (fun s ↦ (c (xRay s θ))⁻¹) volume s₀ sₘ)
    (hα_int : IntervalIntegrable (fun s ↦ α (xRay s θ)) volume s₀ sₘ) :
    (sampledRayPhase (fun x ↦ szaboRealWavenumber (c x) (α x) y ω) xRay s₀ sₘ θ 0 0 -
        homogPhase (ω / c₀) (xRay sₘ θ) (xRay s₀ θ)) / ω =
      raySlownessIntegral c xRay s₀ sₘ θ - ‖xRay sₘ θ - xRay s₀ θ‖ / c₀ +
        (Real.tan (Real.pi * y / 2) / ω) * ∫ s in s₀..sₘ, α (xRay s θ) := by
  have heq : (fun s ↦ szaboRealWavenumber (c (xRay s θ)) (α (xRay s θ)) y ω) =
      fun s ↦ ω * (c (xRay s θ))⁻¹ + Real.tan (Real.pi * y / 2) * α (xRay s θ) := by
    ext s; rw [szaboRealWavenumber_def]; ring
  rw [sampledRayPhase_apply, homogPhase_def, heq,
    intervalIntegral.integral_add (hc_int.const_mul ω)
      (hα_int.const_mul (Real.tan (Real.pi * y / 2))),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← raySlownessIntegral_def]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  rw [div_eq_mul_inv ω c₀, div_eq_mul_inv ‖xRay sₘ θ - xRay s₀ θ‖ c₀,
    div_eq_mul_inv (Real.tan (Real.pi * y / 2)) ω, div_eq_mul_inv (_ - _) ω]
  calc (ω * raySlownessIntegral c xRay s₀ sₘ θ +
          Real.tan (Real.pi * y / 2) * (∫ s in s₀..sₘ, α (xRay s θ)) -
          ω * c₀⁻¹ * ‖xRay sₘ θ - xRay s₀ θ‖) * ω⁻¹
      = (ω * ω⁻¹) * (raySlownessIntegral c xRay s₀ sₘ θ - ‖xRay sₘ θ - xRay s₀ θ‖ * c₀⁻¹) +
          Real.tan (Real.pi * y / 2) * ω⁻¹ * ∫ s in s₀..sₘ, α (xRay s θ) := by ring
    _ = raySlownessIntegral c xRay s₀ sₘ θ - ‖xRay sₘ θ - xRay s₀ θ‖ * c₀⁻¹ +
          Real.tan (Real.pi * y / 2) * ω⁻¹ * ∫ s in s₀..sₘ, α (xRay s θ) := by
        rw [mul_inv_cancel₀ hω, one_mul]

/-- **Dispersionless `y = 2` Broadband Phase-to-TOF Invariance**: at Szabo exponent `y = 2`,
`(sampledRayPhase (szaboRealWavenumber · · 2 ω) - homogPhase (ω / c₀)) / ω` equals
`raySlownessIntegral c xRay s₀ sₘ θ - ‖xRay sₘ θ - xRay s₀ θ‖ / c₀`, completely independent of
both angular frequency `ω ≠ 0` and absorption map `α`. -/
theorem sampledRayPhase_szabo_two_sub_water_div_freq
    (c α : EuclideanSpace ℝ (Fin 2) → ℝ) (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2))
    (s₀ sₘ θ c₀ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (sampledRayPhase (fun x ↦ szaboRealWavenumber (c x) (α x) 2 ω) xRay s₀ sₘ θ 0 0 -
        homogPhase (ω / c₀) (xRay sₘ θ) (xRay s₀ θ)) / ω =
      raySlownessIntegral c xRay s₀ sₘ θ - ‖xRay sₘ θ - xRay s₀ θ‖ / c₀ := by
  rw [sampledRayPhase_apply, homogPhase_def]
  simp_rw [szaboRealWavenumber_two, div_eq_mul_inv, intervalIntegral.integral_const_mul,
    ← raySlownessIntegral_def]
  simp only [Nat.cast_zero, mul_zero, add_zero]
  calc (ω * raySlownessIntegral c xRay s₀ sₘ θ - ω * c₀⁻¹ * ‖xRay sₘ θ - xRay s₀ θ‖) * ω⁻¹
      = (ω * ω⁻¹) * (raySlownessIntegral c xRay s₀ sₘ θ - ‖xRay sₘ θ - xRay s₀ θ‖ * c₀⁻¹) := by
        ring
    _ = raySlownessIntegral c xRay s₀ sₘ θ - ‖xRay sₘ θ - xRay s₀ θ‖ * c₀⁻¹ := by
        rw [mul_inv_cancel₀ hω, one_mul]

/-- Specialization of `sampledRayPhase_szabo_two_sub_water_div_freq` to a straight polar ray
`straightPolarRay x_e` with `s₀ = 0` and `0 ≤ sₘ`, where the Euclidean chord distance equals `sₘ`.
-/
theorem sampledRayPhase_szabo_two_sub_water_div_freq_straightPolarRay
    (c α : EuclideanSpace ℝ (Fin 2) → ℝ) (x_e : EuclideanSpace ℝ (Fin 2))
    {sₘ : ℝ} (hsₘ : 0 ≤ sₘ) (θ c₀ : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (sampledRayPhase (fun x ↦ szaboRealWavenumber (c x) (α x) 2 ω)
          (straightPolarRay x_e) 0 sₘ θ 0 0 -
        homogPhase (ω / c₀) (straightPolarRay x_e sₘ θ) x_e) / ω =
      raySlownessIntegral c (straightPolarRay x_e) 0 sₘ θ - sₘ / c₀ := by
  have hx0 : straightPolarRay x_e 0 θ = x_e := by
    rw [straightPolarRay_apply, zero_smul, add_zero]
  have hdist : ‖straightPolarRay x_e sₘ θ - straightPolarRay x_e 0 θ‖ = sₘ := by
    rw [hx0, straightPolarRay_apply, add_sub_cancel_left, norm_smul, norm_polarUnitVec, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hsₘ]
  have hmain := sampledRayPhase_szabo_two_sub_water_div_freq
    c α (straightPolarRay x_e) 0 sₘ θ c₀ hω
  rwa [hdist, hx0] at hmain

/-- **Straight-chord vs. bent-arc-length separation**: for the unit-speed semicircular ray
`xRay s _ = cos s • e₀ + sin s • e₁` on `[0, π]`, the Euclidean chord distance is
`‖xRay π 0 - xRay 0 0‖ = 2`, whereas `sampledRayPhase` integrates along the arc length `π`; hence
for any `ω ≠ 0` and `c₀ ≠ 0`,
`(sampledRayPhase (fun _ ↦ ω / c₀) xRay 0 π 0 0 0 - homogPhase (ω / c₀) (xRay π 0) (xRay 0 0)) / ω`
equals `(π - 2) / c₀ ≠ 0`. -/
theorem exists_curvedRay_homogPhase_ne_sampledRayPhase :
    ∃ xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ s, ‖deriv (fun s' ↦ xRay s' 0) s‖ = 1) ∧
      ‖xRay Real.pi 0 - xRay 0 0‖ = 2 ∧
      ∀ ω c₀ : ℝ, ω ≠ 0 → c₀ ≠ 0 →
        (sampledRayPhase (fun _ ↦ ω / c₀) xRay 0 Real.pi 0 0 0 -
            homogPhase (ω / c₀) (xRay Real.pi 0) (xRay 0 0)) / ω =
          (Real.pi - 2) / c₀ ∧
        (sampledRayPhase (fun _ ↦ ω / c₀) xRay 0 Real.pi 0 0 0 -
            homogPhase (ω / c₀) (xRay Real.pi 0) (xRay 0 0)) / ω ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun s _ ↦ Real.cos s • e₀ + Real.sin s • e₁
  have hchord : ‖xRay Real.pi 0 - xRay 0 0‖ = 2 := by
    have hdiff : xRay Real.pi 0 - xRay 0 0 = (-2 : ℝ) • e₀ := by
      simp only [xRay, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, zero_smul, add_zero]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
    dsimp only [e₀]
    rw [norm_single_unit_fin2 0, mul_one]
  refine ⟨xRay, ?_, hchord, ?_⟩
  · intro s
    have hd : HasDerivAt (fun s' ↦ xRay s' 0) ((-Real.sin s) • e₀ + Real.cos s • e₁) s :=
      ((Real.hasDerivAt_cos s).smul_const e₀).add ((Real.hasDerivAt_sin s).smul_const e₁)
    rw [hd.deriv]
    dsimp only [e₀, e₁]
    rw [norm_pair_basis_fin2, neg_sq, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  · intro ω c₀ hω hc₀
    have heq : (sampledRayPhase (fun _ ↦ ω / c₀) xRay 0 Real.pi 0 0 0 -
          homogPhase (ω / c₀) (xRay Real.pi 0) (xRay 0 0)) / ω = (Real.pi - 2) / c₀ := by
      rw [sampledRayPhase_apply, homogPhase_def, hchord, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul]
      simp only [Nat.cast_zero, mul_zero, add_zero]
      calc (Real.pi * (ω / c₀) - (ω / c₀) * 2) / ω
          = (ω / ω) * ((Real.pi - 2) / c₀) := by ring
        _ = (Real.pi - 2) / c₀ := by rw [div_self hω, one_mul]
    have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    have hne : (Real.pi - 2) / c₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hpi.ne') hc₀
    exact ⟨heq, by rw [heq]; exact hne⟩

end SlownessAndBroadbandPhaseBridges

section BSplineHeunBridge

/-- **Uniform Cubic B-Spline + Normalized Heun Ray-Step Bridge**: for `0 < Δx` and any 2D wavenumber
control grid `Q : ℤ → ℤ → ℝ` bounded below by `0 < k_min`, the interpolated field
`k = uniformCubicBSpline2D x₀ Δx Q` is globally `C²`, bounded below everywhere by `k_min > 0`, and
at every phase-space state `y` with `y.2 ≠ 0` and `normalizedRayAuxRawWavevec k Δs y ≠ 0`,
`normalizedRayHeunStep k Δs y` preserves exact unit Euclidean norm on both stage directions and
advances position by at most `|Δs|`. -/
theorem uniformCubicBSpline2D_rayHeun_stage_unit
    (x₀ : EuclideanSpace ℝ (Fin 2)) {Δx k_min : ℝ} (hΔx : 0 < Δx) (hk_min : 0 < k_min)
    {Q : ℤ → ℤ → ℝ} (hQ : ∀ m₁ m₂, k_min ≤ Q m₁ m₂) (Δs : ℝ)
    {y : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)} (hy2 : y.2 ≠ 0)
    (hraw : normalizedRayAuxRawWavevec (uniformCubicBSpline2D x₀ Δx Q) Δs y ≠ 0) :
    let k := uniformCubicBSpline2D x₀ Δx Q
    ContDiff ℝ 2 k ∧ (∀ z, k_min ≤ k z) ∧
      ‖normalizedRayFirstPosDir k y‖ = 1 ∧ ‖normalizedRaySecondPosDir k Δs y‖ = 1 ∧
      ‖(normalizedRayHeunStep k Δs y).1 - y.1‖ ≤ |Δs| := by
  intro k
  have hk_lb : ∀ z, k_min ≤ k z := uniformCubicBSpline2D_pos x₀ hΔx hQ
  obtain ⟨hd1, hd2, hstep⟩ := norm_normalizedRayHeunStep_fst_sub_le
    (hk_min.trans_le (hk_lb y.1)) hy2
    (hk_min.trans_le (hk_lb (normalizedRayAuxPos k Δs y))) hraw
  exact ⟨contDiff_two_uniformCubicBSpline2D x₀ hΔx Q, hk_lb, hd1, hd2, hstep⟩

private lemma gradient_inv_coord1_fin2 {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≠ 0) :
    gradient (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1)⁻¹) x =
      (-(x 1 ^ 2)⁻¹) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  have hfderiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1)⁻¹)
      ((-(x 1 ^ 2)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x := by
    have h := (hasDerivAt_inv hx).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    exact h.congr_fderiv (by ext v; simp)
  have hgrad : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1)⁻¹)
      ((-(x 1 ^ 2)⁻¹) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfderiv.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  exact hgrad.gradient

private theorem norm_rayPhaseVectorField_inv_coord1_sub_le :
    ∀ u ∈ ({x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ x 1 ∧ x 1 ≤ 2} ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2),
    ∀ v ∈ ({x : EuclideanSpace ℝ (Fin 2) | 1 / 2 ≤ x 1 ∧ x 1 ≤ 2} ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2),
      ‖rayPhaseVectorField (fun x ↦ (x 1)⁻¹) u - rayPhaseVectorField (fun x ↦ (x 1)⁻¹) v‖ ≤
        max ((1 / 2 : ℝ)⁻¹ + 2 * 4 / (1 / 2) ^ 2) 64 * ‖u - v‖ := by
  refine norm_rayPhaseVectorField_sub_le_on (k_min := 1 / 2) (K_max := 2) (L_k := 4)
    (L_grad := 64) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
  · intro x hx
    have hpos : (0 : ℝ) < x 1 := by linarith [hx.1]
    simpa [one_div] using one_div_le_one_div_of_le hpos hx.2
  · intro x hx z hz
    have hx1 : (0 : ℝ) < x 1 := by linarith [hx.1]
    have hz1 : (0 : ℝ) < z 1 := by linarith [hz.1]
    have hprod : (1 / 4 : ℝ) ≤ x 1 * z 1 := by nlinarith [hx.1, hz.1]
    have hcoord : |x 1 - z 1| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) 1
    rw [inv_sub_inv hx1.ne' hz1.ne', abs_div, abs_sub_comm, abs_mul, abs_of_pos hx1,
      abs_of_pos hz1]
    calc |x 1 - z 1| / (x 1 * z 1) ≤ |x 1 - z 1| / (1 / 4) :=
          div_le_div₀ (abs_nonneg _) le_rfl (by norm_num) hprod
      _ = 4 * |x 1 - z 1| := by ring
      _ ≤ 4 * ‖x - z‖ := mul_le_mul_of_nonneg_left hcoord (by norm_num)
  · intro x hx z hz
    have hx1 : (0 : ℝ) < x 1 := by linarith [hx.1]
    have hz1 : (0 : ℝ) < z 1 := by linarith [hz.1]
    rw [gradient_inv_coord1_fin2 hx1.ne', gradient_inv_coord1_fin2 hz1.ne', ← sub_smul, norm_smul,
      Real.norm_eq_abs, show ‖(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))‖ = 1
        from norm_single_unit_fin2 1, mul_one,
      show -(x 1 ^ 2)⁻¹ - -(z 1 ^ 2)⁻¹ = (z 1 ^ 2)⁻¹ - (x 1 ^ 2)⁻¹ by ring,
      inv_sub_inv (pow_ne_zero 2 hz1.ne') (pow_ne_zero 2 hx1.ne'), abs_div,
      abs_of_pos (mul_pos (sq_pos_of_pos hz1) (sq_pos_of_pos hx1))]
    have hden : (1 / 16 : ℝ) ≤ z 1 ^ 2 * x 1 ^ 2 := by
      have h1 : (1 / 4 : ℝ) ≤ z 1 ^ 2 := by nlinarith [hz.1]
      have h2 : (1 / 4 : ℝ) ≤ x 1 ^ 2 := by nlinarith [hx.1]
      nlinarith
    have hnum : |x 1 ^ 2 - z 1 ^ 2| ≤ 4 * ‖x - z‖ := by
      have hcoord : |x 1 - z 1| ≤ ‖x - z‖ := by simpa using PiLp.norm_apply_le (x - z) 1
      have hsum_pos : 0 < x 1 + z 1 := by linarith
      rw [show x 1 ^ 2 - z 1 ^ 2 = (x 1 - z 1) * (x 1 + z 1) by ring, abs_mul,
        abs_of_pos hsum_pos]
      calc |x 1 - z 1| * (x 1 + z 1) ≤ |x 1 - z 1| * 4 :=
            mul_le_mul_of_nonneg_left (by linarith [hx.2, hz.2]) (abs_nonneg _)
        _ ≤ ‖x - z‖ * 4 := mul_le_mul_of_nonneg_right hcoord (by norm_num)
        _ = 4 * ‖x - z‖ := by ring
    calc |x 1 ^ 2 - z 1 ^ 2| / (z 1 ^ 2 * x 1 ^ 2) ≤ (4 * ‖x - z‖) / (1 / 16) :=
          div_le_div₀ (by positivity) hnum (by norm_num) hden
      _ = 64 * ‖x - z‖ := by ring

/-- **Heterogeneous Curved-Ray Witness for `norm_rayHeunStep_local_error_le`**: in `ℝ²` with the
genuinely heterogeneous positive wavenumber field `k(x) = (x 1)⁻¹` on `U₁ = {x | 1/2 ≤ x 1 ≤ 2}`,
`rayPhaseVectorField k` is `L`-Lipschitz on `U₁ ×ˢ closedBall 0 2` and the circular dispersion-shell
ray `y(s) = ((sin s, cos s), (1, -tan s))` satisfies the coupled ray ODE with non-zero curvature
`y''(0) ≠ 0` and `O((Δs) ^ 3)` Heun local truncation error for every `Δs ∈ (0, 1 / 4]`. -/
theorem exists_curvedRay_heterogeneous_heunStep_local_error :
    ∃ (k : EuclideanSpace ℝ (Fin 2) → ℝ) (U₁ : Set (EuclideanSpace ℝ (Fin 2)))
      (y : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (L : ℝ),
      0 < L ∧ (∀ x ∈ U₁, 0 < k x) ∧ (∃ p₁ ∈ U₁, ∃ p₂ ∈ U₁, k p₁ ≠ k p₂) ∧
      (∀ u ∈ U₁ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
        ∀ v ∈ U₁ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2,
          ‖rayPhaseVectorField k u - rayPhaseVectorField k v‖ ≤ L * ‖u - v‖) ∧
      ∀ Δs ∈ Set.Ioc (0 : ℝ) (1 / 4),
        (∀ s ∈ Set.Icc 0 Δs, y s ∈ U₁ ×ˢ Metric.closedBall 0 2 ∧ ‖(y s).2‖ = k (y s).1 ∧
          HasDerivWithinAt y (rayPhaseVectorField k (y s)) (Set.Icc 0 Δs) s) ∧
        iteratedDerivWithin 2 y (Set.Icc 0 Δs) 0 ≠ 0 ∧
        ∃ M₂ M₃ : ℝ,
          (∀ s ∈ Set.Icc 0 Δs, ‖iteratedDerivWithin 2 y (Set.Icc 0 Δs) s‖ ≤ M₂) ∧
          (∀ s ∈ Set.Icc 0 Δs, ‖iteratedDerivWithin 3 y (Set.Icc 0 Δs) s‖ ≤ M₃) ∧
          ‖heunStep (rayPhaseVectorField k) Δs (y 0) - y Δs‖ ≤
            (L * M₂ / 4 + M₃ / 12) * Δs ^ 3 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let k : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 1)⁻¹
  let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 / 2 ≤ x 1 ∧ x 1 ≤ 2}
  let y : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun s ↦
    (Real.sin s • e₀ + Real.cos s • e₁, (1 : ℝ) • e₀ + (-Real.tan s) • e₁)
  let L : ℝ := max ((1 / 2 : ℝ)⁻¹ + 2 * 4 / (1 / 2) ^ 2) 64
  have hkLip := norm_rayPhaseVectorField_inv_coord1_sub_le
  refine ⟨k, U₁, y, L, by norm_num [L], ?_, ?_, hkLip, ?_⟩
  · intro x hx; exact inv_pos.mpr (by linarith [hx.1])
  · refine ⟨e₁, ?_, (2 : ℝ) • e₁, ?_, ?_⟩
    · have h1 : e₁ 1 = 1 := by simp [e₁]
      exact ⟨by linarith, by linarith⟩
    · have h2 : ((2 : ℝ) • e₁) 1 = 2 := by simp [e₁]
      exact ⟨by linarith, by linarith⟩
    · simp [k, e₁]
  · intro Δs ⟨hΔs0, hΔs1⟩
    have hcos_lb : ∀ s ∈ Set.Icc (0 : ℝ) Δs, 1 / 2 ≤ Real.cos s := fun s hs ↦ by
      have hpi : 2 ≤ Real.pi := Real.two_le_pi
      have hle : s ≤ Real.pi / 3 := by linarith [hs.2]
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨hs.1, by linarith [hs.2]⟩ ⟨by positivity, by linarith⟩ hle
      simpa [Real.cos_pi_div_three] using hanti
    have hcos_ne : ∀ s ∈ Set.Icc (0 : ℝ) Δs, Real.cos s ≠ 0 := fun s hs ↦ by
      linarith [hcos_lb s hs]
    have hmem_shell : ∀ s ∈ Set.Icc (0 : ℝ) Δs,
        y s ∈ U₁ ×ˢ Metric.closedBall 0 2 ∧ ‖(y s).2‖ = k (y s).1 := fun s hs ↦ by
      have hc_lb := hcos_lb s hs
      have hc_pos : 0 < Real.cos s := by linarith
      have hy1_coord : (y s).1 1 = Real.cos s := by simp [y, e₀, e₁]
      have hnorm2 : ‖(y s).2‖ = (Real.cos s)⁻¹ := by
        dsimp [y]
        rw [norm_pair_basis_fin2, one_pow, neg_sq, Real.tan_eq_sin_div_cos, div_pow]
        have hsum : 1 + Real.sin s ^ 2 / Real.cos s ^ 2 = (Real.cos s)⁻¹ ^ 2 := by
          field_simp [hc_pos.ne']
          linarith [Real.sin_sq_add_cos_sq s]
        rw [hsum, Real.sqrt_sq (inv_nonneg.mpr hc_pos.le)]
      refine ⟨⟨⟨by rw [hy1_coord]; exact hc_lb,
        by rw [hy1_coord]; exact (Real.cos_le_one s).trans (by norm_num)⟩, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right, hnorm2]
        simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 2) hc_lb
      · rw [hnorm2]; simp [k, hy1_coord]
    have hvf_eq : ∀ s, Real.cos s ≠ 0 → rayPhaseVectorField k (y s) =
        (Real.cos s • e₀ + (-Real.sin s) • e₁, (-(Real.cos s ^ 2)⁻¹) • e₁) := fun s hcs ↦ by
      have hy1_coord : (y s).1 1 = Real.cos s := by simp [y, e₀, e₁]
      rw [rayPhaseVectorField_apply, gradient_inv_coord1_fin2 (hy1_coord ▸ hcs)]
      simp only [k, hy1_coord, inv_inv]
      ext i
      · dsimp [y]
        rw [Real.tan_eq_sin_div_cos]
        have hc_mul : Real.cos s * (-(Real.sin s / Real.cos s)) = -Real.sin s := by
          field_simp [hcs]
        linear_combination (e₁ i) * hc_mul
      · rfl
    have hy_deriv : ∀ s, Real.cos s ≠ 0 → HasDerivAt y (rayPhaseVectorField k (y s)) s :=
      fun s hcs ↦ by
        have hpos_d : HasDerivAt (fun t ↦ Real.sin t • e₀ + Real.cos t • e₁)
            (Real.cos s • e₀ + (-Real.sin s) • e₁) s :=
          ((Real.hasDerivAt_sin s).smul_const e₀).add ((Real.hasDerivAt_cos s).smul_const e₁)
        have hmom_d : HasDerivAt (fun t ↦ (1 : ℝ) • e₀ + (-Real.tan t) • e₁)
            ((-(Real.cos s ^ 2)⁻¹) • e₁) s := by
          have h1 := (hasDerivAt_const s (1 : ℝ)).smul_const e₀
          have h2 := ((Real.hasDerivAt_tan hcs).neg).smul_const e₁
          exact (h1.fun_add h2).congr_deriv (by simp [one_div])
        rw [hvf_eq s hcs]
        exact hpos_d.prodMk hmom_d
    have hy_cd : ContDiffOn ℝ (⊤ : ℕ∞) y (Set.Icc 0 Δs) := by
      refine ContDiffOn.prodMk ?_ ?_
      · exact (Real.contDiff_sin.contDiffOn.smul contDiffOn_const).add
          (Real.contDiff_cos.contDiffOn.smul contDiffOn_const)
      · have htan : ContDiffOn ℝ (⊤ : ℕ∞) Real.tan (Set.Icc 0 Δs) :=
          (Real.contDiff_sin.contDiffOn.div Real.contDiff_cos.contDiffOn hcos_ne).congr
            (fun s _ ↦ Real.tan_eq_sin_div_cos s)
        exact ((contDiffOn_const (c := (1 : ℝ))).smul contDiffOn_const).add
          (htan.neg.smul contDiffOn_const)
    have hy_curved : iteratedDerivWithin 2 y (Set.Icc 0 Δs) 0 ≠ 0 := by
      let g1 : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
        fun s ↦ (Real.cos s • e₀ + (-Real.sin s) • e₁, (-(Real.cos s ^ 2)⁻¹) • e₁)
      have hy1_on : Set.EqOn (iteratedDerivWithin 1 y (Set.Icc 0 Δs)) g1 (Set.Icc 0 Δs) := by
        intro s hs
        rw [iteratedDerivWithin_one,
          (hy_deriv s (hcos_ne s hs)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hΔs0 s hs),
          hvf_eq s (hcos_ne s hs)]
      have hg1_d : HasDerivAt g1 ((-1 : ℝ) • e₁, 0) 0 := by
        have hp : HasDerivAt (fun s ↦ Real.cos s • e₀ + (-Real.sin s) • e₁)
            ((-1 : ℝ) • e₁) 0 := by
          have h := ((Real.hasDerivAt_cos 0).smul_const e₀).fun_add
            (((Real.hasDerivAt_sin 0).neg).smul_const e₁)
          exact h.congr_deriv (by simp)
        have hm : HasDerivAt (fun s ↦ (-(Real.cos s ^ 2)⁻¹) • e₁) 0 0 := by
          have hsq : HasDerivAt (fun s ↦ Real.cos s ^ 2) 0 0 := by
            have h := (hasDerivAt_pow 2 (Real.cos 0)).comp 0 (Real.hasDerivAt_cos 0)
            exact h.congr_deriv (by simp)
          have hinv := ((hsq.inv (by norm_num)).neg).smul_const e₁
          exact hinv.congr_deriv (by simp)
        exact hp.prodMk hm
      have hd2 : iteratedDerivWithin 2 y (Set.Icc 0 Δs) 0 = ((-1 : ℝ) • e₁, 0) := by
        rw [iteratedDerivWithin_succ]
        exact (hg1_d.hasDerivWithinAt.congr hy1_on (hy1_on ⟨le_rfl, hΔs0.le⟩)).derivWithin
          (uniqueDiffOn_Icc hΔs0 0 ⟨le_rfl, hΔs0.le⟩)
      rw [hd2]
      intro h0
      have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 1) h0
      simp [e₁] at hc
    have hpred : y 0 + Δs • rayPhaseVectorField k (y 0) ∈ U₁ ×ˢ Metric.closedBall 0 2 := by
      have hvf0 : rayPhaseVectorField k (y 0) = ((1 : ℝ) • e₀, (-1 : ℝ) • e₁) := by
        rw [hvf_eq 0 (by norm_num)]
        simp
      rw [hvf0]
      have hfst1 : (y 0 + Δs • ((1 : ℝ) • e₀, (-1 : ℝ) • e₁)).1 1 = 1 := by simp [y, e₀, e₁]
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsnd : (y 0 + Δs • ((1 : ℝ) • e₀, (-1 : ℝ) • e₁)).2 =
          (1 : ℝ) • e₀ + (-Δs) • e₁ := by simp [y]
      rw [hsnd, norm_pair_basis_fin2, one_pow, neg_sq]
      have hle : 1 + Δs ^ 2 ≤ 2 ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by norm_num))
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hy_cd.continuousOn_iteratedDerivWithin (m := 2) (by decide) (uniqueDiffOn_Icc hΔs0))
    obtain ⟨M₃, hM₃⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hy_cd.continuousOn_iteratedDerivWithin (m := 3) (by decide) (uniqueDiffOn_Icc hΔs0))
    refine ⟨fun s hs ↦ ⟨(hmem_shell s hs).1, (hmem_shell s hs).2,
      (hy_deriv s (hcos_ne s hs)).hasDerivWithinAt⟩, hy_curved, M₂, M₃, hM₂, hM₃, ?_⟩
    exact norm_rayHeunStep_local_error_le hΔs0 (by norm_num [L]) hkLip hpred
      (hmem_shell Δs ⟨hΔs0.le, le_rfl⟩).1 (hy_cd.of_le (by decide))
      (fun s hs ↦ (hy_deriv s (hcos_ne s hs)).hasDerivWithinAt) hM₂ hM₃

end BSplineHeunBridge

/-! ### 6. Section 7: Reversed-Ray Parameterization and Image Relative $\ell^2$ Error (`RE`) -/

section ReversedRayInvariance

private lemma intervalIntegral_comp_sub_left_self (f : ℝ → ℝ) (L : ℝ)
    (hf : IntervalIntegrable f volume 0 L) :
    ∫ s in 0..L, f (L - s) = ∫ s in 0..L, f s := by
  have hmid : L / 2 ∈ [[(0 : ℝ), L]] := by
    have h := convex_uIcc (0 : ℝ) L Set.left_mem_uIcc Set.right_mem_uIcc
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [smul_zero, zero_add, smul_eq_mul, one_div_mul_eq_div] at h
  have hf1 : IntervalIntegrable f volume 0 (L / 2) :=
    hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmid)
  have hf2 : IntervalIntegrable f volume (L / 2) L :=
    hf.mono_set (Set.uIcc_subset_uIcc hmid Set.right_mem_uIcc)
  have hg1 : IntervalIntegrable (fun s ↦ f (L - s)) volume 0 (L / 2) := by
    have h := (hf2.comp_sub_left L).symm
    rwa [show L - L = 0 by ring, show L - L / 2 = L / 2 by ring] at h
  have hg2 : IntervalIntegrable (fun s ↦ f (L - s)) volume (L / 2) L := by
    have h := (hf1.comp_sub_left L).symm
    rwa [show L - L / 2 = L / 2 by ring, sub_zero] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals hg1 hg2,
    ← intervalIntegral.integral_add_adjacent_intervals hf1 hf2,
    intervalIntegral.integral_comp_sub_left f L,
    intervalIntegral.integral_comp_sub_left f L,
    show L - L / 2 = L / 2 by ring, sub_zero, sub_self, add_comm]

/-- Reversing the ray parameter along `s ↦ xRay (L - s) θ` preserves `sampledRayAbsorption`
over `[0, L]`. -/
theorem sampledRayAbsorption_reversedRay (α : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (L θ : ℝ)
    (hα : IntervalIntegrable (fun s ↦ α (xRay s θ)) volume 0 L) :
    sampledRayAbsorption α (fun s θ' ↦ xRay (L - s) θ') 0 L θ =
      sampledRayAbsorption α xRay 0 L θ := by
  rw [sampledRayAbsorption_apply, sampledRayAbsorption_apply,
    intervalIntegral_comp_sub_left_self (fun s ↦ α (xRay s θ)) L hα]

/-- Reversing the ray parameter along `s ↦ xRay (L - s) θ` preserves `sampledRayPhase` over
`[0, L]` with `φ₀ = 0` and `K = 0`. -/
theorem sampledRayPhase_reversedRay (k : EuclideanSpace ℝ (Fin 2) → ℝ)
    (xRay : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (L θ : ℝ)
    (hk : IntervalIntegrable (fun s ↦ k (xRay s θ)) volume 0 L) :
    sampledRayPhase k (fun s θ' ↦ xRay (L - s) θ') 0 L θ 0 0 =
      sampledRayPhase k xRay 0 L θ 0 0 := by
  rw [sampledRayPhase_apply, sampledRayPhase_apply,
    intervalIntegral_comp_sub_left_self (fun s ↦ k (xRay s θ)) L hk]

end ReversedRayInvariance

section ImageRelativeError

variable {ι : Type*} [Fintype ι]

/-- Percentage relative discrete `ℓ²` reconstruction error
`(l2GridNorm (cImage - cPhantom) / l2GridNorm (c₀ - cPhantom)) * 100` comparing a reconstructed
sound speed map `cImage` to ground truth `cPhantom` and initial homogeneous background `c₀`. -/
noncomputable def imageRelativeError (cImage cPhantom c₀ : ι → ℝ) : ℝ :=
  (NumericalAnalysis.l2GridNorm (cImage - cPhantom) /
    NumericalAnalysis.l2GridNorm (c₀ - cPhantom)) * 100
theorem imageRelativeError_def (cImage cPhantom c₀ : ι → ℝ) :
    imageRelativeError cImage cPhantom c₀ =
      (NumericalAnalysis.l2GridNorm (cImage - cPhantom) /
        NumericalAnalysis.l2GridNorm (c₀ - cPhantom)) * 100 := by rfl

/-- Exact bridge between `imageRelativeError` and `100 * NumericalAnalysis.relativeL2Error` on the
sound-speed contrast fields `cPhantom - c₀` and `cImage - c₀`. -/
theorem imageRelativeError_eq_mul_relativeL2Error (cImage cPhantom c₀ : ι → ℝ) :
    imageRelativeError cImage cPhantom c₀ =
      100 * NumericalAnalysis.relativeL2Error (cPhantom - c₀) (cImage - c₀) := by
  rw [imageRelativeError_def, NumericalAnalysis.relativeL2Error_def,
    show (cPhantom - c₀) - (cImage - c₀) = cPhantom - cImage by abel,
    NumericalAnalysis.l2GridNorm_sub_comm cPhantom cImage,
    NumericalAnalysis.l2GridNorm_sub_comm cPhantom c₀, mul_comm]

/-- Nonnegativity `0 ≤ imageRelativeError cImage cPhantom c₀`. -/
theorem imageRelativeError_nonneg (cImage cPhantom c₀ : ι → ℝ) :
    0 ≤ imageRelativeError cImage cPhantom c₀ := by
  rw [imageRelativeError_eq_mul_relativeL2Error]
  exact mul_nonneg (by positivity) (NumericalAnalysis.relativeL2Error_nonneg _ _)

/-- Exact reconstruction (`cImage = cPhantom`) achieves zero relative error. -/
@[simp, grind =] theorem imageRelativeError_self (cPhantom c₀ : ι → ℝ) :
    imageRelativeError cPhantom cPhantom c₀ = 0 := by
  rw [imageRelativeError_eq_mul_relativeL2Error, NumericalAnalysis.relativeL2Error_self, mul_zero]

/-- At the homogeneous initial guess `cImage = c₀`, `imageRelativeError` evaluates to `100`
whenever `c₀ ≠ cPhantom`. -/
theorem imageRelativeError_init {cPhantom c₀ : ι → ℝ} (hne : c₀ ≠ cPhantom) :
    imageRelativeError c₀ cPhantom c₀ = 100 := by
  have hpos : 0 < NumericalAnalysis.l2GridNorm (c₀ - cPhantom) :=
    (NumericalAnalysis.l2GridNorm_pos_iff _).mpr (sub_ne_zero.mpr hne)
  rw [imageRelativeError_def, div_self hpos.ne', one_mul]

/-- When `c₀ ≠ cPhantom`, `imageRelativeError cImage cPhantom c₀ = 0` iff `cImage = cPhantom`. -/
theorem imageRelativeError_eq_zero_iff {cImage cPhantom c₀ : ι → ℝ} (hne : c₀ ≠ cPhantom) :
    imageRelativeError cImage cPhantom c₀ = 0 ↔ cImage = cPhantom := by
  have hsub : cPhantom - c₀ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [imageRelativeError_eq_mul_relativeL2Error, mul_eq_zero,
    or_iff_right (by norm_num : (100 : ℝ) ≠ 0),
    NumericalAnalysis.relativeL2Error_eq_zero_iff hsub, sub_left_inj]

end ImageRelativeError

end Papers.arxiv_2105_14098
