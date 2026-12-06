module

/- Source paper attribution (adapted work):
   Adapted from: Jonas Nicodemus, Jonas Kneifl, Jörg Fehr, and Benjamin Unger,
   "Physics-informed Neural Networks-based Model Predictive Control for Multi-link
   Manipulators", arXiv:2109.10793 (v1), https://arxiv.org/abs/2109.10793.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Sampling Domains, Latin Hypercube Quadrature, and Explicit Euler Step-Size Stability

This module formalizes the hyperrectangular state, control, and spatio-temporal collocation domains,
Latin Hypercube sampling stratification and marginal quadrature bounds, stage-cost weight matrices,
and explicit Euler sub-stepping stability analysis from Section 4 of Jonas Nicodemus, Jonas Kneifl,
Jörg Fehr, and Benjamin Unger, *Physics-informed Neural Networks-based Model Predictive Control for
Multi-link Manipulators* (`arXiv:2109.10793v1`).

## Main declarations

- **Sampling periods, collocation hyperparameters, and Euclidean hyperboxes**:
  `Papers.arxiv_2109_10793.mpcSamplingPeriod`, `Papers.arxiv_2109_10793.pinnTrainingHorizon`,
  `Papers.arxiv_2109_10793.eulerStepSize`, `Papers.arxiv_2109_10793.section4HorizonWidth`,
  `Papers.arxiv_2109_10793.section4OpenLoopSteps`, `Papers.arxiv_2109_10793.section4NumData`,
  `Papers.arxiv_2109_10793.section4NumPhys`, `Papers.arxiv_2109_10793.section4NumLayers`,
  `Papers.arxiv_2109_10793.section4HiddenWidth`, `Papers.arxiv_2109_10793.section4Epochs`,
  `Papers.arxiv_2109_10793.section4ResampleEpoch`, `Papers.arxiv_2109_10793.euclidBox`,
  `Papers.arxiv_2109_10793.section4StateBox`, `Papers.arxiv_2109_10793.section4ControlBox`,
  `Papers.arxiv_2109_10793.section4SamplingBox`, `Papers.arxiv_2109_10793.section4EvalBox`,
  `Papers.arxiv_2109_10793.section4EvalBox_ssubset_section4SamplingBox`.
- **Latin Hypercube sampling and marginal quadrature**:
  `Papers.arxiv_2109_10793.lhsStratum`, `Papers.arxiv_2109_10793.lhsStratumIco`,
  `Papers.arxiv_2109_10793.IsLatinHypercubeSample`, `Papers.arxiv_2109_10793.midpointLHS`,
  `Papers.arxiv_2109_10793.mem_euclidBox_of_isLatinHypercubeSample`,
  `Papers.arxiv_2109_10793.isLatinHypercubeSample_midpointLHS`,
  `Papers.arxiv_2109_10793.existsUnique_mem_lhsStratumIco_midpointLHS`,
  `Papers.arxiv_2109_10793.abs_mean_sub_integral_div_le_of_isLatinHypercubeSample`,
  `Papers.arxiv_2109_10793.section4CollocationSample`,
  `Papers.arxiv_2109_10793.isLatinHypercubeSample_section4CollocationSample`,
  `Papers.arxiv_2109_10793.mem_section4SamplingBox_collocationSample`.
- **Stage-cost weight matrices**:
  `Papers.arxiv_2109_10793.section4Q`, `Papers.arxiv_2109_10793.section4R`,
  `Papers.arxiv_2109_10793.posSemidef_section4Q`,
  `Papers.arxiv_2109_10793.not_posDef_section4Q`,
  `Papers.arxiv_2109_10793.posDef_section4R`, `Papers.arxiv_2109_10793.posSemidef_section4R`,
  `Papers.arxiv_2109_10793.dotProduct_section4Q_mulVec`,
  `Papers.arxiv_2109_10793.dotProduct_section4R_mulVec`.
- **Explicit Euler sub-stepping and damped joint-mode Schur stability**:
  `Papers.arxiv_2109_10793.eulerSubstepPropagator`,
  `Papers.arxiv_2109_10793.dampedJointMatrix`,
  `Papers.arxiv_2109_10793.eulerJointStepMatrix`,
  `Papers.arxiv_2109_10793.mechanicalJointEnergy`,
  `Papers.arxiv_2109_10793.hasDerivAt_mechanicalJointEnergy`,
  `Papers.arxiv_2109_10793.det_eulerJointStepMatrix`, `Papers.arxiv_2109_10793.modalEnergy`,
  `Papers.arxiv_2109_10793.modalEnergy_mulVec_eulerJointStepMatrix`,
  `Papers.arxiv_2109_10793.modalEnergy_pow_mulVec_eulerJointStepMatrix`,
  `Papers.arxiv_2109_10793.modalEnergy_pos_of_ne_zero`,
  `Papers.arxiv_2109_10793.isSchurStable_eulerJointStepMatrix_iff`,
  `Papers.arxiv_2109_10793.tendsto_modalEnergy_atTop_of_gt`,
  `Papers.arxiv_2109_10793.not_isSchurStable_eulerJointStepMatrix_mpcSamplingPeriod`,
  `Papers.arxiv_2109_10793.isSchurStable_eulerJointStepMatrix_eulerStepSize`.

## Source correspondence

Corresponds to `NicKFU21.tex` (`arXiv:2109.10793v1`):

- Section 4.1 (*Network topology and training*) and Section 4.2
  (*PINN in self-loop prediction*): network architecture and training hyperparameters
  (`section4NumLayers`, `section4HiddenWidth`, `section4NumData`, `section4NumPhys`,
  `section4Epochs`, `section4ResampleEpoch`, `section4OpenLoopSteps`), extended training horizon
  $\widetilde{\tau} = 0.25\,\mathrm{s} > 0.2\,\mathrm{s} = \tau$ (`pinnTrainingHorizon`,
  `mpcSamplingPeriod`, `mpcSamplingPeriod_lt_pinnTrainingHorizon`), compact convex state, control,
  and 7-dimensional collocation hyperboxes (`euclidBox`, `section4StateBox`, `section4ControlBox`,
  `section4SamplingBox`, `section4EvalBox`, `section4EvalBox_ssubset_section4SamplingBox`), and
  Latin Hypercube collocation sampling (`lhsStratum`, `lhsStratumIco`, `IsLatinHypercubeSample`,
  `midpointLHS`, `existsUnique_mem_lhsStratumIco_midpointLHS`,
  `abs_mean_sub_integral_div_le_of_isLatinHypercubeSample`, `section4CollocationSample`).
- Section 4.3 (*PINN in closed-loop*, Table 1):
  prediction horizon `section4HorizonWidth`, diagonal stage-cost matrices $\boldsymbol{Q}$ and
  $\boldsymbol{R}$ (`section4Q`, `section4R`, `posSemidef_section4Q`, `not_posDef_section4Q`,
  `posDef_section4R`, `dotProduct_section4Q_mulVec`, `dotProduct_section4R_mulVec`), explicit Euler
  sub-stepping at $h = 0.02\,\mathrm{s}$ (`eulerStepSize`,
  `eulerStepSize_mul_ten_eq_mpcSamplingPeriod`, `eulerSubstepPropagator`), and the sharp Schur
  stability threshold $h < 2\zeta/\omega_0$ contrasting explicit Euler instability at the full
  sampling period $h = \tau = 0.2\,\mathrm{s}$ against Schur stability at the sub-stepped step size
  $h = 0.02\,\mathrm{s}$ (`dampedJointMatrix`, `eulerJointStepMatrix`, `modalEnergy`,
  `isSchurStable_eulerJointStepMatrix_iff`,
  `not_isSchurStable_eulerJointStepMatrix_mpcSamplingPeriod`,
  `isSchurStable_eulerJointStepMatrix_eulerStepSize`).

## Formalization Notes

- `not_isSchurStable_eulerJointStepMatrix_mpcSamplingPeriod` and
  `isSchurStable_eulerJointStepMatrix_eulerStepSize` illustrate the general stability threshold
  `isSchurStable_eulerJointStepMatrix_iff` on representative synthetic underdamped joint-mode
  parameters `ζ = 1 / 2`, `ω₀ = 10` (`NicKFU21.tex` discusses explicit Euler instability at
  `h = τ = 0.2` vs. stability at `h = 0.02` without tabulating linearized modal parameters).
-/

public section

open Filter MeasureTheory Set
open scoped Topology Matrix

namespace Papers.arxiv_2109_10793

/-! ### Section 4.1: Sampling Periods, Hyperparameters, and Euclidean Hyperboxes -/

/-- Nominal Model Predictive Control sampling period $\tau = 1/5 = 0.2\,\mathrm{s}$. -/
@[expose] noncomputable def mpcSamplingPeriod : ℝ := 1 / 5

/-- Extended Physics-Informed Neural Network training horizon
$\widetilde{\tau} = 1/4 = 0.25\,\mathrm{s}$. -/
@[expose] noncomputable def pinnTrainingHorizon : ℝ := 1 / 4

/-- Explicit Euler and fourth-order Runge–Kutta integration sub-step size
$h = 1/50 = 0.02\,\mathrm{s}$. -/
@[expose] noncomputable def eulerStepSize : ℝ := 1 / 50

/-- Moving-horizon prediction width $H = 5$ in closed-loop tracking. -/
@[expose] def section4HorizonWidth : ℕ := 5

/-- Number of open-loop self-loop prediction iterations ($20$ steps of $\tau = 0.2\,\mathrm{s}$). -/
@[expose] def section4OpenLoopSteps : ℕ := 20

/-- Number of initial-value data points $N_{\mathrm{data}} = 100$ in $L_{\mathrm{data}}$. -/
@[expose] def section4NumData : ℕ := 100

/-- Number of Latin Hypercube physics collocation points $M_{\mathrm{phys}} = 20000$ in
$L_{\mathrm{phys}}$. -/
@[expose] def section4NumPhys : ℕ := 20000

/-- Number of layers ($4$) in the hyperbolic-tangent feedforward surrogate network. -/
@[expose] def section4NumLayers : ℕ := 4

/-- Hidden-layer neuron width ($64$) per hidden layer of the surrogate network. -/
@[expose] def section4HiddenWidth : ℕ := 64

/-- Total L-BFGS full-batch optimization iterations ($800000$ epochs). -/
@[expose] def section4Epochs : ℕ := 800000

/-- Epoch count ($400000$) after which data and collocation points are resampled. -/
@[expose] def section4ResampleEpoch : ℕ := 400000

/-- Definitional value of `mpcSamplingPeriod`. -/
lemma mpcSamplingPeriod_def : mpcSamplingPeriod = 1 / 5 := rfl

/-- Definitional value of `pinnTrainingHorizon`. -/
lemma pinnTrainingHorizon_def : pinnTrainingHorizon = 1 / 4 := rfl

/-- Definitional value of `eulerStepSize`. -/
lemma eulerStepSize_def : eulerStepSize = 1 / 50 := rfl

/-- The nominal MPC sampling period $\tau = 0.2\,\mathrm{s}$ is strictly positive. -/
theorem mpcSamplingPeriod_pos : 0 < mpcSamplingPeriod := by norm_num [mpcSamplingPeriod]

/-- The extended PINN training horizon $\widetilde{\tau} = 0.25\,\mathrm{s}$ is strictly
positive. -/
theorem pinnTrainingHorizon_pos : 0 < pinnTrainingHorizon := by norm_num [pinnTrainingHorizon]

/-- The explicit Euler sub-step size $h = 0.02\,\mathrm{s}$ is strictly positive. -/
theorem eulerStepSize_pos : 0 < eulerStepSize := by norm_num [eulerStepSize]

/-- The MPC sampling period $\tau = 0.2\,\mathrm{s}$ is strictly smaller than the PINN training
horizon $\widetilde{\tau} = 0.25\,\mathrm{s}$. -/
theorem mpcSamplingPeriod_lt_pinnTrainingHorizon :
    mpcSamplingPeriod < pinnTrainingHorizon := by
  norm_num [mpcSamplingPeriod, pinnTrainingHorizon]

/-- Ten explicit Euler sub-steps of size $h = 0.02\,\mathrm{s}$ equal one MPC sampling period
$\tau = 0.2\,\mathrm{s}$. -/
theorem eulerStepSize_mul_ten_eq_mpcSamplingPeriod :
    10 * eulerStepSize = mpcSamplingPeriod := by
  norm_num [eulerStepSize, mpcSamplingPeriod]

section EuclidBox

/-- Axis-aligned closed hyperrectangle $\prod_{i=0}^{d-1} [\mathrm{lo}_i, \mathrm{hi}_i]$ inside
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] def euclidBox {d : ℕ} (lo hi : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x.ofLp i ∈ Set.Icc (lo i) (hi i)}

/-- Definitional unfolding of `euclidBox`. -/
lemma euclidBox_def {d : ℕ} (lo hi : Fin d → ℝ) :
    euclidBox lo hi = {x | ∀ i, x.ofLp i ∈ Set.Icc (lo i) (hi i)} := rfl

@[grind =]
lemma mem_euclidBox_iff {d : ℕ} {lo hi : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclidBox lo hi ↔ ∀ i, x.ofLp i ∈ Set.Icc (lo i) (hi i) := Iff.rfl

/-- Every Euclidean hyperbox `euclidBox lo hi` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_euclidBox {d : ℕ} (lo hi : Fin d → ℝ) : IsCompact (euclidBox lo hi) := by
  have heq : euclidBox lo hi =
      (WithLp.equiv 2 (Fin d → ℝ)).symm '' (Set.univ.pi fun i ↦ Set.Icc (lo i) (hi i)) := by
    ext x
    simp only [mem_euclidBox_iff, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_const]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy⟩
  rw [heq]
  exact (isCompact_univ_pi fun i ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))

/-- Every Euclidean hyperbox `euclidBox lo hi` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_euclidBox {d : ℕ} (lo hi : Fin d → ℝ) : IsClosed (euclidBox lo hi) :=
  (isCompact_euclidBox lo hi).isClosed

/-- Every Euclidean hyperbox `euclidBox lo hi` is convex over `ℝ`. -/
theorem convex_euclidBox {d : ℕ} (lo hi : Fin d → ℝ) : Convex ℝ (euclidBox lo hi) := by
  intro x hx y hy a b ha hb hab i
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact convex_Icc (lo i) (hi i) (hx i) (hy i) ha hb hab

/-- A Euclidean hyperbox `euclidBox lo hi` is nonempty if and only if `lo i ≤ hi i` for every
coordinate `i`. -/
theorem nonempty_euclidBox_iff {d : ℕ} {lo hi : Fin d → ℝ} :
    (euclidBox lo hi).Nonempty ↔ ∀ i, lo i ≤ hi i :=
  ⟨fun ⟨_, hx⟩ i ↦ (hx i).1.trans (hx i).2, fun h ↦ ⟨WithLp.toLp 2 lo, fun i ↦ ⟨le_rfl, h i⟩⟩⟩

/-- The origin belongs to `euclidBox lo hi` if and only if `lo i ≤ 0 ∧ 0 ≤ hi i` for all `i`. -/
theorem zero_mem_euclidBox_iff {d : ℕ} {lo hi : Fin d → ℝ} :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ euclidBox lo hi ↔ ∀ i, lo i ≤ 0 ∧ 0 ≤ hi i := by
  simp [mem_euclidBox_iff]

end EuclidBox

/-! ### Concrete State, Control, and 7D Spatio-Temporal Collocation Domains -/

/-- Lower coordinate bounds $[-\pi, -\pi, -5/2, -5/2]^\top$ of the 4D manipulator state box. -/
@[expose] noncomputable def section4StateLo : Fin 4 → ℝ := ![-Real.pi, -Real.pi, -5 / 2, -5 / 2]

/-- Upper coordinate bounds $[\pi, \pi, 5/2, 5/2]^\top$ of the 4D manipulator state box. -/
@[expose] noncomputable def section4StateHi : Fin 4 → ℝ := ![Real.pi, Real.pi, 5 / 2, 5 / 2]

/-- Compact 4D state domain $\mathcal{X} = [-\pi, \pi]^2 \times [-2.5, 2.5]^2$ in
`EuclideanSpace ℝ (Fin 4)`. -/
@[expose] noncomputable def section4StateBox : Set (EuclideanSpace ℝ (Fin 4)) :=
  euclidBox section4StateLo section4StateHi

/-- Lower coordinate bounds $[-1/2, -1/2]^\top$ of the 2D motor-current control box. -/
@[expose] noncomputable def section4ControlLo : Fin 2 → ℝ := ![-1 / 2, -1 / 2]

/-- Upper coordinate bounds $[1/2, 1/2]^\top$ of the 2D motor-current control box. -/
@[expose] noncomputable def section4ControlHi : Fin 2 → ℝ := ![1 / 2, 1 / 2]

/-- Compact 2D admissible control set $\mathcal{U} = [-0.5, 0.5]^2$ in
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def section4ControlBox : Set (EuclideanSpace ℝ (Fin 2)) :=
  euclidBox section4ControlLo section4ControlHi

/-- Lower coordinate bounds $[0, -\pi, -\pi, -5/2, -5/2, -1/2, -1/2]^\top$ of the 7D PINN
spatio-temporal collocation box. -/
@[expose] noncomputable def section4SamplingLo : Fin 7 → ℝ :=
  ![0, -Real.pi, -Real.pi, -5 / 2, -5 / 2, -1 / 2, -1 / 2]

/-- Upper coordinate bounds $[\widetilde{\tau}, \pi, \pi, 5/2, 5/2, 1/2, 1/2]^\top$ of the 7D PINN
training collocation box. -/
@[expose] noncomputable def section4SamplingHi : Fin 7 → ℝ :=
  ![pinnTrainingHorizon, Real.pi, Real.pi, 5 / 2, 5 / 2, 1 / 2, 1 / 2]

/-- Compact 7D PINN training collocation domain $[0, \widetilde{\tau}] \times \mathcal{X} \times
\mathcal{U}$ in `EuclideanSpace ℝ (Fin 7)`. -/
@[expose] noncomputable def section4SamplingBox : Set (EuclideanSpace ℝ (Fin 7)) :=
  euclidBox section4SamplingLo section4SamplingHi

/-- Upper coordinate bounds $[\tau, \pi, \pi, 5/2, 5/2, 1/2, 1/2]^\top$ of the 7D MPC evaluation
domain. -/
@[expose] noncomputable def section4EvalHi : Fin 7 → ℝ :=
  ![mpcSamplingPeriod, Real.pi, Real.pi, 5 / 2, 5 / 2, 1 / 2, 1 / 2]

/-- Compact 7D MPC evaluation domain $[0, \tau] \times \mathcal{X} \times \mathcal{U}$ in
`EuclideanSpace ℝ (Fin 7)`. -/
@[expose] noncomputable def section4EvalBox : Set (EuclideanSpace ℝ (Fin 7)) :=
  euclidBox section4SamplingLo section4EvalHi

/-- Compactness of the 4D manipulator state box `section4StateBox`. -/
theorem isCompact_section4StateBox : IsCompact section4StateBox :=
  isCompact_euclidBox section4StateLo section4StateHi

/-- Closedness of the 4D manipulator state box `section4StateBox`. -/
theorem isClosed_section4StateBox : IsClosed section4StateBox :=
  isClosed_euclidBox section4StateLo section4StateHi

/-- Convexity of the 4D manipulator state box `section4StateBox`. -/
theorem convex_section4StateBox : Convex ℝ section4StateBox :=
  convex_euclidBox section4StateLo section4StateHi

/-- The zero state lies inside `section4StateBox`. -/
theorem zero_mem_section4StateBox : (0 : EuclideanSpace ℝ (Fin 4)) ∈ section4StateBox := by
  rw [section4StateBox, zero_mem_euclidBox_iff]
  intro i; fin_cases i <;> simp [section4StateLo, section4StateHi, Real.pi_nonneg] <;> norm_num

/-- Compactness of the 2D control box `section4ControlBox`. -/
theorem isCompact_section4ControlBox : IsCompact section4ControlBox :=
  isCompact_euclidBox section4ControlLo section4ControlHi

/-- Closedness of the 2D control box `section4ControlBox`. -/
theorem isClosed_section4ControlBox : IsClosed section4ControlBox :=
  isClosed_euclidBox section4ControlLo section4ControlHi

/-- Convexity of the 2D control box `section4ControlBox`. -/
theorem convex_section4ControlBox : Convex ℝ section4ControlBox :=
  convex_euclidBox section4ControlLo section4ControlHi

/-- The zero control input lies inside `section4ControlBox`. -/
theorem zero_mem_section4ControlBox : (0 : EuclideanSpace ℝ (Fin 2)) ∈ section4ControlBox := by
  rw [section4ControlBox, zero_mem_euclidBox_iff]
  intro i; fin_cases i <;> norm_num [section4ControlLo, section4ControlHi]

/-- Compactness of the 7D PINN training collocation box `section4SamplingBox`. -/
theorem isCompact_section4SamplingBox : IsCompact section4SamplingBox :=
  isCompact_euclidBox section4SamplingLo section4SamplingHi

private lemma section4SamplingLo_lt_hi (j : Fin 7) :
    section4SamplingLo j < section4SamplingHi j := by
  fin_cases j <;>
    simp [section4SamplingLo, section4SamplingHi, pinnTrainingHorizon, Real.pi_pos] <;>
    linarith [Real.pi_pos]

/-- Strict inclusion $[0, \tau] \times \mathcal{X} \times \mathcal{U} \subset
[0, \widetilde{\tau}] \times \mathcal{X} \times \mathcal{U}$ of the MPC evaluation box inside the
extended PINN training collocation box. -/
theorem section4EvalBox_ssubset_section4SamplingBox :
    section4EvalBox ⊂ section4SamplingBox := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx i ↦ ?_, fun heq ↦ ?_⟩
  · fin_cases i
    · exact ⟨(hx 0).1, (hx 0).2.trans mpcSamplingPeriod_lt_pinnTrainingHorizon.le⟩
    all_goals exact hx _
  · let z : EuclideanSpace ℝ (Fin 7) :=
      WithLp.toLp 2 (fun i ↦ if i = 0 then pinnTrainingHorizon else 0)
    have hz_samp : z ∈ section4SamplingBox := by
      intro i
      fin_cases i <;>
        simp [z, section4SamplingLo, section4SamplingHi, pinnTrainingHorizon_pos.le,
          Real.pi_nonneg] <;> norm_num
    have h0 := ((heq.symm ▸ hz_samp : z ∈ section4EvalBox) 0).2
    simp only [z, ↓reduceIte, section4EvalHi, Matrix.cons_val_zero] at h0
    exact not_lt_of_ge h0 mpcSamplingPeriod_lt_pinnTrainingHorizon

/-! ### Section 4.1: Latin Hypercube Sampling and Marginal Quadrature -/

section LatinHypercube

/-- Closed univariate coordinate stratum
$[\mathrm{lo}_j + \frac{m}{M}(\mathrm{hi}_j - \mathrm{lo}_j),
\mathrm{lo}_j + \frac{m+1}{M}(\mathrm{hi}_j - \mathrm{lo}_j)]$ along axis $j$ of an $M$-point Latin
Hypercube design. -/
@[expose] noncomputable def lhsStratum {d : ℕ} (lo hi : Fin d → ℝ) (M : ℕ) (j : Fin d) (m : Fin M) :
    Set ℝ :=
  Set.Icc (lo j + (m.1 : ℝ) / (M : ℝ) * (hi j - lo j))
    (lo j + ((m.1 : ℝ) + 1) / (M : ℝ) * (hi j - lo j))

/-- Half-open univariate coordinate stratum
$[\mathrm{lo}_j + \frac{m}{M}(\mathrm{hi}_j - \mathrm{lo}_j),
\mathrm{lo}_j + \frac{m+1}{M}(\mathrm{hi}_j - \mathrm{lo}_j))$ along axis $j$ of an $M$-point Latin
Hypercube design, partitioning $[\mathrm{lo}_j, \mathrm{hi}_j)$ into pairwise disjoint strata. -/
@[expose]
noncomputable def lhsStratumIco {d : ℕ} (lo hi : Fin d → ℝ) (M : ℕ) (j : Fin d) (m : Fin M) :
    Set ℝ :=
  Set.Ico (lo j + (m.1 : ℝ) / (M : ℝ) * (hi j - lo j))
    (lo j + ((m.1 : ℝ) + 1) / (M : ℝ) * (hi j - lo j))

/-- Definitional unfolding of `lhsStratum`. -/
lemma lhsStratum_def {d : ℕ} (lo hi : Fin d → ℝ) (M : ℕ) (j : Fin d) (m : Fin M) :
    lhsStratum lo hi M j m =
      Set.Icc (lo j + (m.1 : ℝ) / (M : ℝ) * (hi j - lo j))
        (lo j + ((m.1 : ℝ) + 1) / (M : ℝ) * (hi j - lo j)) := rfl

/-- Definitional unfolding of `lhsStratumIco`. -/
lemma lhsStratumIco_def {d : ℕ} (lo hi : Fin d → ℝ) (M : ℕ) (j : Fin d) (m : Fin M) :
    lhsStratumIco lo hi M j m =
      Set.Ico (lo j + (m.1 : ℝ) / (M : ℝ) * (hi j - lo j))
        (lo j + ((m.1 : ℝ) + 1) / (M : ℝ) * (hi j - lo j)) := rfl

/-- Predicate stating that `pts : Fin M → EuclideanSpace ℝ (Fin d)` is a Latin Hypercube sample on
`euclidBox lo hi` (McKay, Beckman, and Conover, 1979): along each coordinate $j$, a permutation
$\sigma_j \in \mathfrak{S}_M$ assigns point $i$ to stratum $\sigma_j(i)$. -/
@[expose] def IsLatinHypercubeSample {d M : ℕ} (lo hi : Fin d → ℝ)
    (pts : Fin M → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin d, ∃ σ : Equiv.Perm (Fin M), ∀ i : Fin M, (pts i).ofLp j ∈ lhsStratum lo hi M j (σ i)

/-- Definitional unfolding of `IsLatinHypercubeSample`. -/
lemma isLatinHypercubeSample_def {d M : ℕ} (lo hi : Fin d → ℝ)
    (pts : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsLatinHypercubeSample lo hi pts =
      (∀ j : Fin d, ∃ σ : Equiv.Perm (Fin M),
        ∀ i : Fin M, (pts i).ofLp j ∈ lhsStratum lo hi M j (σ i)) := rfl

@[grind =]
lemma isLatinHypercubeSample_iff {d M : ℕ} {lo hi : Fin d → ℝ}
    {pts : Fin M → EuclideanSpace ℝ (Fin d)} :
    IsLatinHypercubeSample lo hi pts ↔
      ∀ j : Fin d, ∃ σ : Equiv.Perm (Fin M),
        ∀ i : Fin M, (pts i).ofLp j ∈ lhsStratum lo hi M j (σ i) := Iff.rfl

/-- Canonical midpoint Latin Hypercube sample placing the $j$-th coordinate of point $i$ at the
center of stratum $\sigma_j(i)$. -/
@[expose]
noncomputable def midpointLHS {d M : ℕ} (lo hi : Fin d → ℝ) (σ : Fin d → Equiv.Perm (Fin M))
    (i : Fin M) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ lo j + (((σ j i).1 : ℝ) + 1 / 2) / (M : ℝ) * (hi j - lo j))

/-- Definitional unfolding of `midpointLHS`. -/
lemma midpointLHS_def {d M : ℕ} (lo hi : Fin d → ℝ) (σ : Fin d → Equiv.Perm (Fin M))
    (i : Fin M) :
    midpointLHS lo hi σ i =
      WithLp.toLp 2 (fun j ↦ lo j + (((σ j i).1 : ℝ) + 1 / 2) / (M : ℝ) * (hi j - lo j)) := rfl

@[simp, grind =]
lemma midpointLHS_ofLp {d M : ℕ} (lo hi : Fin d → ℝ) (σ : Fin d → Equiv.Perm (Fin M))
    (i : Fin M) (j : Fin d) :
    (midpointLHS lo hi σ i).ofLp j =
      lo j + (((σ j i).1 : ℝ) + 1 / 2) / (M : ℝ) * (hi j - lo j) := rfl

private lemma lhsStratum_subset_Icc {d : ℕ} {lo hi : Fin d → ℝ} {M : ℕ} {j : Fin d}
    (hj : lo j ≤ hi j) (m : Fin M) :
    lhsStratum lo hi M j m ⊆ Set.Icc (lo j) (hi j) := by
  intro s hs
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.zero_lt_of_lt m.2)
  have hdiff : 0 ≤ hi j - lo j := sub_nonneg.mpr hj
  have hm_le : (m.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.2
  have hle : ((m.1 : ℝ) + 1) / (M : ℝ) * (hi j - lo j) ≤ 1 * (hi j - lo j) :=
    mul_le_mul_of_nonneg_right ((div_le_one hM_pos).mpr hm_le) hdiff
  exact ⟨by linarith [hs.1, show 0 ≤ (m.1 : ℝ) / (M : ℝ) * (hi j - lo j) by positivity],
    by linarith [hs.2]⟩

/-- Every point of a Latin Hypercube sample on a valid box (`∀ j, lo j ≤ hi j`) lies inside
`euclidBox lo hi`. -/
theorem mem_euclidBox_of_isLatinHypercubeSample {d M : ℕ} {lo hi : Fin d → ℝ}
    {pts : Fin M → EuclideanSpace ℝ (Fin d)} (hbox : ∀ j, lo j ≤ hi j)
    (hlhs : IsLatinHypercubeSample lo hi pts) (i : Fin M) :
    pts i ∈ euclidBox lo hi := by
  intro j
  obtain ⟨σ, hσ⟩ := hlhs j
  exact lhsStratum_subset_Icc (hbox j) (σ i) (hσ i)

/-- For any box with `∀ j, lo j ≤ hi j` and any coordinate permutation tuple `σ`, `midpointLHS`
is a Latin Hypercube sample. -/
theorem isLatinHypercubeSample_midpointLHS {d M : ℕ} {lo hi : Fin d → ℝ}
    (hbox : ∀ j, lo j ≤ hi j) (σ : Fin d → Equiv.Perm (Fin M)) :
    IsLatinHypercubeSample lo hi (midpointLHS lo hi σ) := by
  intro j
  refine ⟨σ j, fun i ↦ ?_⟩
  have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hdiff : 0 ≤ hi j - lo j := sub_nonneg.mpr (hbox j)
  have hlo : (σ j i : ℝ) / (M : ℝ) ≤ ((σ j i : ℝ) + 1 / 2) / (M : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hM_nonneg
  have hhi : ((σ j i : ℝ) + 1 / 2) / (M : ℝ) ≤ ((σ j i : ℝ) + 1) / (M : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hM_nonneg
  rw [midpointLHS_ofLp, lhsStratum_def]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hlo hdiff],
    by linarith [mul_le_mul_of_nonneg_right hhi hdiff]⟩

/-- **Exact one-per-stratum marginal stratification**: when `lo j < hi j`, every half-open
coordinate stratum `lhsStratumIco lo hi M j m` contains the $j$-th coordinate of a unique sample
point of `midpointLHS lo hi σ`. -/
theorem existsUnique_mem_lhsStratumIco_midpointLHS {d M : ℕ} {lo hi : Fin d → ℝ} {j : Fin d}
    (hj : lo j < hi j) (σ : Fin d → Equiv.Perm (Fin M)) (m : Fin M) :
    ∃! i : Fin M, (midpointLHS lo hi σ i).ofLp j ∈ lhsStratumIco lo hi M j m := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.zero_lt_of_lt m.2)
  have hdiff : 0 < hi j - lo j := sub_pos.mpr hj
  refine ⟨(σ j).symm m, ?_, fun i hi_mem ↦ ?_⟩
  · simp only [midpointLHS_ofLp, lhsStratumIco_def, Equiv.apply_symm_apply, Set.mem_Ico]
    have hlo : (m.1 : ℝ) / (M : ℝ) ≤ ((m.1 : ℝ) + 1 / 2) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hM_pos.le
    have hhi : ((m.1 : ℝ) + 1 / 2) / (M : ℝ) < ((m.1 : ℝ) + 1) / (M : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hM_pos
    exact ⟨by linarith [mul_le_mul_of_nonneg_right hlo hdiff.le],
      by linarith [mul_lt_mul_of_pos_right hhi hdiff]⟩
  · simp only [midpointLHS_ofLp, lhsStratumIco_def, Set.mem_Ico] at hi_mem
    have h1 : (m.1 : ℝ) / (M : ℝ) * (hi j - lo j) ≤
        (((σ j i).1 : ℝ) + 1 / 2) / (M : ℝ) * (hi j - lo j) := by linarith [hi_mem.1]
    have h2 : (((σ j i).1 : ℝ) + 1 / 2) / (M : ℝ) * (hi j - lo j) <
        ((m.1 : ℝ) + 1) / (M : ℝ) * (hi j - lo j) := by linarith [hi_mem.2]
    have h1' : (m.1 : ℝ) ≤ ((σ j i).1 : ℝ) + 1 / 2 :=
      (div_le_div_iff_of_pos_right hM_pos).mp (le_of_mul_le_mul_right h1 hdiff)
    have h2' : ((σ j i).1 : ℝ) + 1 / 2 < (m.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hM_pos).mp (lt_of_mul_lt_mul_right h2 hdiff.le)
    have hnat_lt1 : m.1 < (σ j i).1 + 1 := by
      by_contra hle; push Not at hle
      linarith [show ((σ j i).1 : ℝ) + 1 ≤ (m.1 : ℝ) by exact_mod_cast hle]
    have hnat_lt2 : (σ j i).1 < m.1 + 1 := by
      by_contra hle; push Not at hle
      linarith [show (m.1 : ℝ) + 1 ≤ ((σ j i).1 : ℝ) by exact_mod_cast hle]
    exact (σ j).injective (by simp [show σ j i = m from Fin.ext (by omega)])

/-- **Univariate marginal quadrature bound for Latin Hypercube sampling**: along any non-degenerate
coordinate `lo j < hi j` with `0 < M`, the empirical sample average of a `K`-Lipschitz test
function `g` on `[lo j, hi j]` approximates its uniform continuous expectation on `[lo j, hi j]`
within `(K : ℝ) * (hi j - lo j) / M`. -/
theorem abs_mean_sub_integral_div_le_of_isLatinHypercubeSample {d M : ℕ} {lo hi : Fin d → ℝ}
    {pts : Fin M → EuclideanSpace ℝ (Fin d)} {j : Fin d} {K : NNReal} {g : ℝ → ℝ}
    (hM : 0 < M) (hj : lo j < hi j) (hlhs : IsLatinHypercubeSample lo hi pts)
    (hg : LipschitzOnWith K g (Set.Icc (lo j) (hi j))) :
    |(∑ i : Fin M, g ((pts i).ofLp j)) / (M : ℝ) -
        (∫ s in lo j..hi j, g s) / (hi j - lo j)| ≤
      (K : ℝ) * (hi j - lo j) / (M : ℝ) := by
  obtain ⟨σ, hσ⟩ := hlhs j
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hdiff : 0 < hi j - lo j := sub_pos.mpr hj
  let hstep : ℝ := (hi j - lo j) / (M : ℝ)
  have hhstep_pos : 0 < hstep := div_pos hdiff hM_pos
  let a : ℕ → ℝ := fun k ↦ lo j + (k : ℝ) * hstep
  have ha0 : a 0 = lo j := by simp [a]
  have haM : a M = hi j := by simp only [a, hstep]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring
  have ha_sub : ∀ k ≤ M, a k ∈ Set.Icc (lo j) (hi j) := fun k hk ↦ by
    have hk_le : (k : ℝ) ≤ M := by exact_mod_cast hk
    refine ⟨?_, ?_⟩
    · simp only [a]; linarith [mul_nonneg (Nat.cast_nonneg k) hhstep_pos.le]
    · simp only [a] at haM ⊢; linarith [mul_le_mul_of_nonneg_right hk_le hhstep_pos.le]
  have hint_sub : ∀ k < M, IntervalIntegrable g volume (a k) (a (k + 1)) := fun k hk ↦ by
    have hak_le : a k ≤ a (k + 1) := by simp only [a, Nat.cast_add, Nat.cast_one]; linarith
    exact (hg.continuousOn.mono (Set.Icc_subset_Icc (ha_sub k hk.le).1 (ha_sub (k + 1) hk).2))
      |>.intervalIntegrable_of_Icc hak_le
  have hsum_int : (∑ m : Fin M, ∫ s in a m.1..a (m.1 + 1), g s) = ∫ s in lo j..hi j, g s := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ ∫ s in a k..a (k + 1), g s) M,
      intervalIntegral.sum_integral_adjacent_intervals hint_sub, ha0, haM]
  have hsum_pts : (∑ i : Fin M, g ((pts i).ofLp j)) =
      ∑ m : Fin M, g ((pts (σ.symm m)).ofLp j) :=
    (Equiv.sum_comp σ.symm (fun i ↦ g ((pts i).ofLp j))).symm
  have hstratum_bound : ∀ m : Fin M,
      |hstep * g ((pts (σ.symm m)).ofLp j) - ∫ s in a m.1..a (m.1 + 1), g s| ≤
        (K : ℝ) * hstep ^ 2 := fun m ↦ by
    let p : ℝ := (pts (σ.symm m)).ofLp j
    have hp_strat : p ∈ lhsStratum lo hi M j m := by simpa [p] using hσ (σ.symm m)
    have hp_Icc : p ∈ Set.Icc (lo j) (hi j) := lhsStratum_subset_Icc hj.le m hp_strat
    have ham_eq : a m.1 = lo j + (m.1 : ℝ) / (M : ℝ) * (hi j - lo j) := by
      simp only [a, hstep]; ring
    have ham1_eq : a (m.1 + 1) = lo j + ((m.1 : ℝ) + 1) / (M : ℝ) * (hi j - lo j) := by
      simp only [a, hstep, Nat.cast_add, Nat.cast_one]; ring
    have ham_le : a m.1 ≤ a (m.1 + 1) := by simp only [a, Nat.cast_add, Nat.cast_one]; linarith
    have hlen : a (m.1 + 1) - a m.1 = hstep := by simp only [a, Nat.cast_add, Nat.cast_one]; ring
    have hdiff_int : hstep * g p - (∫ s in a m.1..a (m.1 + 1), g s) =
        ∫ s in a m.1..a (m.1 + 1), (g p - g s) := by
      have hconst : ∫ _ in a m.1..a (m.1 + 1), g p = hstep * g p := by
        rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
      rw [← hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub m.1 m.2)]
    rw [hdiff_int, ← Real.norm_eq_abs]
    have hpointwise : ∀ s ∈ Set.uIoc (a m.1) (a (m.1 + 1)), ‖g p - g s‖ ≤ (K : ℝ) * hstep := by
      intro s hs
      rw [Set.uIoc_of_le ham_le] at hs
      have hs_Icc : s ∈ Set.Icc (lo j) (hi j) :=
        ⟨(ha_sub m.1 m.2.le).1.trans hs.1.le, hs.2.trans (ha_sub (m.1 + 1) m.2).2⟩
      have hps : |p - s| ≤ hstep := by
        rw [lhsStratum_def, ← ham_eq, ← ham1_eq] at hp_strat
        have hp1 : a m.1 ≤ p := hp_strat.1; have hp2 : p ≤ a (m.1 + 1) := hp_strat.2
        have hs1 : a m.1 < s := hs.1; have hs2 : s ≤ a (m.1 + 1) := hs.2
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hlip := hg.dist_le_mul p hp_Icc s hs_Icc
      rw [Real.dist_eq, Real.dist_eq] at hlip
      rw [Real.norm_eq_abs]
      exact hlip.trans (mul_le_mul_of_nonneg_left hps K.coe_nonneg)
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hpointwise
    rw [hlen, abs_of_pos hhstep_pos] at hint_norm
    exact hint_norm.trans_eq (by ring)
  have htotal_diff :
      |(∑ m : Fin M, hstep * g ((pts (σ.symm m)).ofLp j)) -
          ∑ m : Fin M, ∫ s in a m.1..a (m.1 + 1), g s| ≤
        (M : ℝ) * ((K : ℝ) * hstep ^ 2) := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun m _ ↦ hstratum_bound m).trans_eq (by simp))
  rw [← Finset.mul_sum, ← hsum_pts, hsum_int] at htotal_diff
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hdiff_ne : hi j - lo j ≠ 0 := hdiff.ne'
  have hscale :
      (∑ i : Fin M, g ((pts i).ofLp j)) / (M : ℝ) - (∫ s in lo j..hi j, g s) / (hi j - lo j) =
        (hstep * ∑ i : Fin M, g ((pts i).ofLp j) - ∫ s in lo j..hi j, g s) / (hi j - lo j) := by
    simp only [hstep]; field_simp
  rw [hscale, abs_div, abs_of_pos hdiff]
  exact (div_le_div_of_nonneg_right htotal_diff hdiff.le).trans_eq
    (by simp only [hstep]; field_simp)

end LatinHypercube

/-- Concrete $M_{\mathrm{phys}} = 20000$-point midpoint Latin Hypercube collocation sample on the
7D PINN training box $[0, \widetilde{\tau}] \times \mathcal{X} \times \mathcal{U}$. -/
@[expose] noncomputable def section4CollocationSample :
    Fin section4NumPhys → EuclideanSpace ℝ (Fin 7) :=
  midpointLHS section4SamplingLo section4SamplingHi (fun _ ↦ Equiv.refl _)

/-- `section4CollocationSample` satisfies `IsLatinHypercubeSample` on `section4SamplingBox`. -/
theorem isLatinHypercubeSample_section4CollocationSample :
    IsLatinHypercubeSample section4SamplingLo section4SamplingHi section4CollocationSample :=
  isLatinHypercubeSample_midpointLHS (fun j ↦ (section4SamplingLo_lt_hi j).le) _

/-- Every collocation point of `section4CollocationSample` belongs to `section4SamplingBox`. -/
theorem mem_section4SamplingBox_collocationSample (i : Fin section4NumPhys) :
    section4CollocationSample i ∈ section4SamplingBox :=
  mem_euclidBox_of_isLatinHypercubeSample (fun j ↦ (section4SamplingLo_lt_hi j).le)
    isLatinHypercubeSample_section4CollocationSample i

/-! ### Section 4.3: Stage-Cost Weight Matrices $\boldsymbol{Q}$ and $\boldsymbol{R}$ -/

/-- State stage-cost diagonal matrix $\boldsymbol{Q} = \mathrm{diag}(1, 1, 0, 0)$ penalizing only
joint-angle tracking errors while leaving angular velocities unpenalized. -/
@[expose] noncomputable def section4Q : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 0, 0]

/-- Control stage-cost diagonal matrix $\boldsymbol{R} = \mathrm{diag}(10^{-6}, 10^{-6})$. -/
@[expose] noncomputable def section4R : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![1 / 1000000, 1 / 1000000]

/-- Definitional unfolding of `section4Q`. -/
lemma section4Q_def : section4Q = Matrix.diagonal ![1, 1, 0, 0] := rfl

/-- Definitional unfolding of `section4R`. -/
lemma section4R_def : section4R = Matrix.diagonal ![1 / 1000000, 1 / 1000000] := rfl

/-- The state weight matrix `section4Q` is positive semidefinite. -/
theorem posSemidef_section4Q : section4Q.PosSemidef := by
  rw [section4Q, Matrix.posSemidef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- The state weight matrix `section4Q` is not positive definite because its velocity diagonal
entries vanish. -/
theorem not_posDef_section4Q : ¬ section4Q.PosDef := by
  rw [section4Q, Matrix.posDef_diagonal_iff]; intro h; have h2 := h 2; norm_num at h2

/-- The control weight matrix `section4R` is strictly positive definite. -/
theorem posDef_section4R : section4R.PosDef := by
  rw [section4R, Matrix.posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num

/-- The control weight matrix `section4R` is positive semidefinite. -/
theorem posSemidef_section4R : section4R.PosSemidef := posDef_section4R.posSemidef

/-- Quadratic form evaluation $v^\top \boldsymbol{Q} v = v_0^2 + v_1^2$ isolating the two joint
angle coordinates. -/
theorem dotProduct_section4Q_mulVec (v : Fin 4 → ℝ) :
    dotProduct v (section4Q.mulVec v) = v 0 ^ 2 + v 1 ^ 2 := by
  simp only [section4Q, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_four, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Quadratic form evaluation $u^\top \boldsymbol{R} u = 10^{-6}(u_0^2 + u_1^2)$. -/
theorem dotProduct_section4R_mulVec (u : Fin 2 → ℝ) :
    dotProduct u (section4R.mulVec u) = (1 / 1000000) * (u 0 ^ 2 + u 1 ^ 2) := by
  simp only [section4R, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### Section 4.3: Explicit Euler Sub-Stepping vs. Full-Sampling-Period Instability -/

section EulerStability

/-- Multi-step explicit Euler propagator advancing autonomous dynamics `f : E → E` across a
sampling interval `τ` via `N` uniform sub-steps of size `τ / N`. -/
@[expose] noncomputable def eulerSubstepPropagator {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (τ : ℝ) (N : ℕ) : E → E :=
  (forwardEulerStep f (τ / (N : ℝ)))^[N]

/-- Definitional unfolding of `eulerSubstepPropagator`. -/
lemma eulerSubstepPropagator_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (τ : ℝ) (N : ℕ) :
    eulerSubstepPropagator f τ N = (forwardEulerStep f (τ / (N : ℝ)))^[N] := rfl

/-- With `N = 1` sub-step, `eulerSubstepPropagator f τ 1` reduces to a single `forwardEulerStep`
of full step size `τ`. -/
@[simp, grind =]
theorem eulerSubstepPropagator_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) (τ : ℝ) : eulerSubstepPropagator f τ 1 = forwardEulerStep f τ := by
  simp [eulerSubstepPropagator]

/-- Across one MPC sampling period `mpcSamplingPeriod` ($\tau = 0.2\,\mathrm{s}$), taking $N = 10$
explicit Euler sub-steps iterates `forwardEulerStep f eulerStepSize` ($h = 0.02\,\mathrm{s}$) ten
times. -/
theorem eulerSubstepPropagator_ten_mpcSamplingPeriod {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E → E) :
    eulerSubstepPropagator f mpcSamplingPeriod 10 = (forwardEulerStep f eulerStepSize)^[10] := by
  have hdiv : mpcSamplingPeriod / ((10 : ℕ) : ℝ) = eulerStepSize := by
    norm_num [mpcSamplingPeriod, eulerStepSize]
  rw [eulerSubstepPropagator_def, hdiv]

/-- Continuous-time state matrix $\begin{bmatrix} 0 & 1 \\ -\omega_0^2 & -2\zeta\omega_0
\end{bmatrix}$ of a damped second-order linearized robotic joint mode $\ddot{q} + 2\zeta\omega_0
\dot{q} + \omega_0^2 q = 0$. -/
@[expose] def dampedJointMatrix (ζ ω₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j ↦
    match i.1, j.1 with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -ω₀ ^ 2 | _, _ => -2 * ζ * ω₀)

/-- Explicit Euler one-step transition matrix $I + h A(\zeta, \omega_0)$ for step size $h$. -/
@[expose] def eulerJointStepMatrix (ζ ω₀ h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 + h • dampedJointMatrix ζ ω₀

/-- Definitional unfolding of `dampedJointMatrix`. -/
lemma dampedJointMatrix_def (ζ ω₀ : ℝ) :
    dampedJointMatrix ζ ω₀ = Matrix.of (fun i j ↦
      match i.1, j.1 with | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => -ω₀ ^ 2 | _, _ => -2 * ζ * ω₀) := rfl

/-- Definitional unfolding of `eulerJointStepMatrix`. -/
lemma eulerJointStepMatrix_def (ζ ω₀ h : ℝ) :
    eulerJointStepMatrix ζ ω₀ h = 1 + h • dampedJointMatrix ζ ω₀ := rfl

/-- Applying `forwardEulerStep` to the linear vector field `x ↦ (dampedJointMatrix ζ ω₀).mulVec x`
agrees with multiplication by `eulerJointStepMatrix ζ ω₀ h`. -/
@[grind =]
theorem forwardEulerStep_dampedJointMatrix_eq_mulVec (ζ ω₀ h : ℝ) (x : Fin 2 → ℝ) :
    forwardEulerStep (fun y ↦ (dampedJointMatrix ζ ω₀).mulVec y) h x =
      (eulerJointStepMatrix ζ ω₀ h).mulVec x := by
  simp [eulerJointStepMatrix, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Iterating `forwardEulerStep` $k$ times on the damped joint mode equals multiplying by the
matrix power `(eulerJointStepMatrix ζ ω₀ h) ^ k`. -/
theorem iterate_forwardEulerStep_dampedJointMatrix (ζ ω₀ h : ℝ) (k : ℕ) (x : Fin 2 → ℝ) :
    (forwardEulerStep (fun y ↦ (dampedJointMatrix ζ ω₀).mulVec y) h)^[k] x =
      ((eulerJointStepMatrix ζ ω₀ h) ^ k).mulVec x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, forwardEulerStep_dampedJointMatrix_eq_mulVec, ih,
      Matrix.mulVec_mulVec, ← pow_succ]

/-- Mechanical energy $E(q, v) = \frac{1}{2}(\omega_0^2 q^2 + v^2)$ of a linear joint mode. -/
@[expose] noncomputable def mechanicalJointEnergy (ω₀ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  (1 / 2) * (ω₀ ^ 2 * x 0 ^ 2 + x 1 ^ 2)

/-- Definitional unfolding of `mechanicalJointEnergy`. -/
lemma mechanicalJointEnergy_def (ω₀ : ℝ) (x : Fin 2 → ℝ) :
    mechanicalJointEnergy ω₀ x = (1 / 2) * (ω₀ ^ 2 * x 0 ^ 2 + x 1 ^ 2) := rfl

/-- **Continuous-time mechanical energy dissipation**: along any differentiable trajectory
$(q(t), v(t))$ solving $\dot{q}(t) = v(t)$ and $\dot{v}(t) = -\omega_0^2 q(t) - 2\zeta\omega_0
v(t)$, the time derivative of `mechanicalJointEnergy` equals $-2\zeta\omega_0 v(t)^2$ (non-positive
whenever $\zeta \ge 0$ and $\omega_0 \ge 0$). -/
theorem hasDerivAt_mechanicalJointEnergy {ζ ω₀ t : ℝ} {q v : ℝ → ℝ}
    (hq : HasDerivAt q (v t) t)
    (hv : HasDerivAt v (-ω₀ ^ 2 * q t - 2 * ζ * ω₀ * v t) t) :
    HasDerivAt (fun s ↦ mechanicalJointEnergy ω₀ ![q s, v s])
      (-2 * ζ * ω₀ * (v t) ^ 2) t ∧
      (0 ≤ ζ → 0 ≤ ω₀ → -2 * ζ * ω₀ * (v t) ^ 2 ≤ 0) := by
  refine ⟨?_, fun hζ hω ↦ by nlinarith [sq_nonneg (v t), mul_nonneg hζ hω]⟩
  have hfun : (fun s ↦ mechanicalJointEnergy ω₀ ![q s, v s]) =
      fun s ↦ (1 / 2) * (ω₀ ^ 2 * (q s) ^ 2 + (v s) ^ 2) := by ext s; simp [mechanicalJointEnergy]
  rw [hfun]
  convert (((hq.pow 2).const_mul (ω₀ ^ 2)).add (hv.pow 2)).const_mul (1 / 2 : ℝ) using 1
  ring

private lemma dampedJointMatrix_zero_zero (ζ ω₀ : ℝ) : dampedJointMatrix ζ ω₀ 0 0 = 0 := rfl
private lemma dampedJointMatrix_zero_one (ζ ω₀ : ℝ) : dampedJointMatrix ζ ω₀ 0 1 = 1 := rfl
private lemma dampedJointMatrix_one_zero (ζ ω₀ : ℝ) : dampedJointMatrix ζ ω₀ 1 0 = -ω₀ ^ 2 := rfl
private lemma dampedJointMatrix_one_one (ζ ω₀ : ℝ) :
    dampedJointMatrix ζ ω₀ 1 1 = -2 * ζ * ω₀ := rfl

/-- Exact determinant formula $\det(I + h A(\zeta, \omega_0)) = 1 - 2 h \zeta \omega_0 + h^2
\omega_0^2$ for the explicit Euler joint step matrix. -/
theorem det_eulerJointStepMatrix (ζ ω₀ h : ℝ) :
    (eulerJointStepMatrix ζ ω₀ h).det = 1 - 2 * h * ζ * ω₀ + h ^ 2 * ω₀ ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [eulerJointStepMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, dampedJointMatrix_zero_zero, dampedJointMatrix_zero_one,
    dampedJointMatrix_one_zero, dampedJointMatrix_one_one, Fin.isValue, ↓reduceIte,
    Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]
  norm_num; ring

/-- Exact quadratic Lyapunov / modal eigen-norm
$V_{\zeta, \omega_0}(x) = \omega_0^2 x_0^2 + 2\zeta\omega_0 x_0 x_1 + x_1 ^ 2$ scaled uniformly by
the amplification factor $1 - 2 h \zeta \omega_0 + h^2 \omega_0^2$ under every explicit Euler
step. -/
@[expose] def modalEnergy (ζ ω₀ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  ω₀ ^ 2 * x 0 ^ 2 + 2 * ζ * ω₀ * x 0 * x 1 + x 1 ^ 2

/-- Definitional unfolding of `modalEnergy`. -/
lemma modalEnergy_def (ζ ω₀ : ℝ) (x : Fin 2 → ℝ) :
    modalEnergy ζ ω₀ x = ω₀ ^ 2 * x 0 ^ 2 + 2 * ζ * ω₀ * x 0 * x 1 + x 1 ^ 2 := rfl

@[simp, grind =]
lemma modalEnergy_zero (ζ ω₀ : ℝ) : modalEnergy ζ ω₀ 0 = 0 := by simp [modalEnergy]

/-- Exact single-step multiplicative scaling of `modalEnergy` under `eulerJointStepMatrix`:
$V_{\zeta,\omega_0}(M_h x) = (1 - 2 h \zeta \omega_0 + h^2 \omega_0^2) V_{\zeta,\omega_0}(x)$. -/
theorem modalEnergy_mulVec_eulerJointStepMatrix (ζ ω₀ h : ℝ) (x : Fin 2 → ℝ) :
    modalEnergy ζ ω₀ ((eulerJointStepMatrix ζ ω₀ h).mulVec x) =
      (1 - 2 * h * ζ * ω₀ + h ^ 2 * ω₀ ^ 2) * modalEnergy ζ ω₀ x := by
  simp only [modalEnergy, eulerJointStepMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    dampedJointMatrix_zero_zero, dampedJointMatrix_zero_one, dampedJointMatrix_one_zero,
    dampedJointMatrix_one_one, Fin.isValue, ↓reduceIte, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff]
  norm_num; ring

/-- Exact $k$-step power identity for `modalEnergy` along explicit Euler iterations:
$V_{\zeta,\omega_0}(M_h^k x) = (1 - 2 h \zeta \omega_0 + h^2 \omega_0^2)^k
V_{\zeta,\omega_0}(x)$. -/
theorem modalEnergy_pow_mulVec_eulerJointStepMatrix (ζ ω₀ h : ℝ) (k : ℕ) (x : Fin 2 → ℝ) :
    modalEnergy ζ ω₀ (((eulerJointStepMatrix ζ ω₀ h) ^ k).mulVec x) =
      (1 - 2 * h * ζ * ω₀ + h ^ 2 * ω₀ ^ 2) ^ k * modalEnergy ζ ω₀ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, modalEnergy_mulVec_eulerJointStepMatrix, ih, pow_succ']
    ring

/-- Lower coercive bound `(1 - ζ ^ 2) * ω₀ ^ 2 * x 0 ^ 2 ≤ modalEnergy ζ ω₀ x` on the position
coordinate. -/
theorem mul_sq_zero_le_modalEnergy (ζ ω₀ : ℝ) (x : Fin 2 → ℝ) :
    (1 - ζ ^ 2) * ω₀ ^ 2 * x 0 ^ 2 ≤ modalEnergy ζ ω₀ x := by
  have hid : modalEnergy ζ ω₀ x =
      (1 - ζ ^ 2) * ω₀ ^ 2 * x 0 ^ 2 + (ζ * ω₀ * x 0 + x 1) ^ 2 := by rw [modalEnergy_def]; ring
  linarith [sq_nonneg (ζ * ω₀ * x 0 + x 1)]

private lemma mul_sq_one_le_modalEnergy (ζ ω₀ : ℝ) (x : Fin 2 → ℝ) :
    (1 - ζ ^ 2) * x 1 ^ 2 ≤ modalEnergy ζ ω₀ x := by
  have hid : modalEnergy ζ ω₀ x =
      (1 - ζ ^ 2) * x 1 ^ 2 + (ω₀ * x 0 + ζ * x 1) ^ 2 := by rw [modalEnergy_def]; ring
  linarith [sq_nonneg (ω₀ * x 0 + ζ * x 1)]

/-- Strict positive definiteness of `modalEnergy ζ ω₀` in the underdamped regime `0 < ζ < 1` and
`0 < ω₀`: for every nonzero state `x ≠ 0`, `0 < modalEnergy ζ ω₀ x`. -/
theorem modalEnergy_pos_of_ne_zero {ζ ω₀ : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hω : 0 < ω₀)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    0 < modalEnergy ζ ω₀ x := by
  have h1ζ : 0 < 1 - ζ ^ 2 := by nlinarith
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx (by ext i; fin_cases i <;> assumption)
    exact (mul_pos h1ζ (sq_pos_of_ne_zero hx1)).trans_le (mul_sq_one_le_modalEnergy ζ ω₀ x)
  · exact (mul_pos (mul_pos h1ζ (sq_pos_of_pos hω)) (sq_pos_of_ne_zero hx0)).trans_le
      (mul_sq_zero_le_modalEnergy ζ ω₀ x)

private lemma continuous_modalEnergy (ζ ω₀ : ℝ) : Continuous (modalEnergy ζ ω₀) := by
  unfold modalEnergy; fun_prop

private lemma tendsto_coord_zero_of_sq_le {u : ℕ → ℝ} {r c V : ℝ}
    (hc : 0 < c) (hr_lim : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0))
    (hle : ∀ k : ℕ, c * (u k) ^ 2 ≤ r ^ k * V) :
    Tendsto u atTop (𝓝 0) := by
  have hupper : Tendsto (fun k : ℕ ↦ c⁻¹ * (r ^ k * V)) atTop (𝓝 0) := by
    simpa using (hr_lim.mul_const V).const_mul c⁻¹
  have hsq_lim : Tendsto (fun k : ℕ ↦ (u k) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ (le_inv_mul_iff₀ hc).mpr (hle k)) hupper
  have habs_lim : Tendsto (fun k : ℕ ↦ |u k|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp
      hsq_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using habs_lim.neg) habs_lim
    (fun k ↦ neg_abs_le (u k)) (fun k ↦ le_abs_self (u k))

/-- **Sharp Schur stability characterization for explicit Euler on an underdamped joint mode**:
for `0 < ζ < 1`, `0 < ω₀`, and `0 < h`, the explicit Euler transition matrix
`eulerJointStepMatrix ζ ω₀ h` is Schur stable (`A ^ k → 0`) if and only if `h < 2 * ζ / ω₀`. -/
theorem isSchurStable_eulerJointStepMatrix_iff {ζ ω₀ h : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hω : 0 < ω₀) (hh : 0 < h) :
    Matrix.IsSchurStable (eulerJointStepMatrix ζ ω₀ h) ↔ h < 2 * ζ / ω₀ := by
  set r : ℝ := 1 - 2 * h * ζ * ω₀ + h ^ 2 * ω₀ ^ 2
  have hr_pos : 0 < r := by
    have hsq : r = (1 - h * ζ * ω₀) ^ 2 + h ^ 2 * ω₀ ^ 2 * (1 - ζ ^ 2) := by dsimp only [r]; ring
    have hterm2 : 0 < h ^ 2 * ω₀ ^ 2 * (1 - ζ ^ 2) :=
      mul_pos (mul_pos (sq_pos_of_pos hh) (sq_pos_of_pos hω)) (by nlinarith)
    linarith [sq_nonneg (1 - h * ζ * ω₀)]
  have h1ζ : 0 < 1 - ζ ^ 2 := by nlinarith
  refine ⟨fun hschur ↦ ?_, fun hh_lt ↦ ?_⟩
  · rw [Matrix.isSchurStable_iff] at hschur
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have he₀_ne : e₀ ≠ 0 := fun heq ↦ by have h0 := congrFun heq 0; norm_num [e₀] at h0
    have hV_pos : 0 < modalEnergy ζ ω₀ e₀ := modalEnergy_pos_of_ne_zero hζ0 hζ1 hω he₀_ne
    have hvec_lim : Tendsto (fun k : ℕ ↦ ((eulerJointStepMatrix ζ ω₀ h) ^ k).mulVec e₀)
        atTop (𝓝 0) := by
      rw [tendsto_pi_nhds]; intro i
      have hcont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.mulVec e₀ i) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fun_prop
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hschur
    have hV_lim : Tendsto (fun k : ℕ ↦ modalEnergy ζ ω₀
        (((eulerJointStepMatrix ζ ω₀ h) ^ k).mulVec e₀)) atTop (𝓝 0) := by
      simpa [Function.comp_def, modalEnergy_zero] using
        ((continuous_modalEnergy ζ ω₀).tendsto 0).comp hvec_lim
    simp_rw [modalEnergy_pow_mulVec_eulerJointStepMatrix] at hV_lim
    have hr_lim : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) := by
      simpa [mul_inv_cancel_right₀ hV_pos.ne'] using hV_lim.mul_const (modalEnergy ζ ω₀ e₀)⁻¹
    have hr_lt_one : r < 1 := by
      by_contra hr_ge; push Not at hr_ge
      linarith [ge_of_tendsto hr_lim (Eventually.of_forall fun _ : ℕ ↦ one_le_pow₀ hr_ge)]
    have hprod : h * ω₀ * (h * ω₀ - 2 * ζ) < 0 := by dsimp only [r] at hr_lt_one; nlinarith
    have hsub_neg : h * ω₀ - 2 * ζ < 0 := by have := mul_pos hh hω; nlinarith
    rw [lt_div_iff₀ hω]; linarith
  · have hr_lt_one : r < 1 := by
      have hhω_lt : h * ω₀ < 2 * ζ := (lt_div_iff₀ hω).mp hh_lt
      have hprod_neg : (h * ω₀) * (h * ω₀ - 2 * ζ) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hh hω) (sub_neg.mpr hhω_lt)
      dsimp only [r]; nlinarith
    have hr_tendsto : Tendsto (fun k : ℕ ↦ r ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt_one
    have hvec_tendsto : ∀ x : Fin 2 → ℝ,
        Tendsto (fun k : ℕ ↦ ((eulerJointStepMatrix ζ ω₀ h) ^ k).mulVec x) atTop (𝓝 0) := by
      intro x; rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_coord_zero_of_sq_le (mul_pos h1ζ (sq_pos_of_pos hω)) hr_tendsto fun k ↦ by
          simpa [modalEnergy_pow_mulVec_eulerJointStepMatrix] using
            mul_sq_zero_le_modalEnergy ζ ω₀ (((eulerJointStepMatrix ζ ω₀ h) ^ k).mulVec x)
      · exact tendsto_coord_zero_of_sq_le h1ζ hr_tendsto fun k ↦ by
          simpa [modalEnergy_pow_mulVec_eulerJointStepMatrix] using
            mul_sq_one_le_modalEnergy ζ ω₀ (((eulerJointStepMatrix ζ ω₀ h) ^ k).mulVec x)
    rw [Matrix.isSchurStable_iff]
    refine (tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)).mpr fun i j ↦ ?_
    let ej : Fin 2 → ℝ := Pi.single j 1
    have hcol : ∀ k : ℕ, ((eulerJointStepMatrix ζ ω₀ h) ^ k) i j =
        ((eulerJointStepMatrix ζ ω₀ h) ^ k).mulVec ej i := fun k ↦ by simp [ej]
    simp_rw [hcol]
    exact (tendsto_pi_nhds.mp (hvec_tendsto ej)) i

/-- **Exponential modal blow-up above the Euler stability threshold**: when `2 * ζ / ω₀ < h` in the
underdamped regime `0 < ζ < 1`, `0 < ω₀`, `modalEnergy` diverges to `+∞` along explicit Euler
iterations from every nonzero initial state `x ≠ 0`. -/
theorem tendsto_modalEnergy_atTop_of_gt {ζ ω₀ h : ℝ}
    (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hω : 0 < ω₀) (hh_gt : 2 * ζ / ω₀ < h)
    {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    Tendsto (fun k : ℕ ↦ modalEnergy ζ ω₀ (((eulerJointStepMatrix ζ ω₀ h) ^ k).mulVec x))
      atTop atTop := by
  have hh_pos : 0 < h := (div_pos (by positivity) hω).trans hh_gt
  have hr_gt_one : 1 < 1 - 2 * h * ζ * ω₀ + h ^ 2 * ω₀ ^ 2 := by
    have hprod_pos : 0 < (h * ω₀) * (h * ω₀ - 2 * ζ) :=
      mul_pos (mul_pos hh_pos hω) (sub_pos.mpr ((div_lt_iff₀ hω).mp hh_gt))
    nlinarith
  simp_rw [modalEnergy_pow_mulVec_eulerJointStepMatrix]
  exact (tendsto_pow_atTop_atTop_of_one_lt hr_gt_one).atTop_mul_const
    (modalEnergy_pos_of_ne_zero hζ0 hζ1 hω hx)

/-- Concrete joint-mode instability witness at the full MPC sampling period
$h = \tau = 0.2\,\mathrm{s}$ ($\zeta = 1/2$, $\omega_0 = 10$, threshold $2\zeta/\omega_0 = 0.1 <
0.2$): `eulerJointStepMatrix (1 / 2) 10 mpcSamplingPeriod` is **not** Schur stable. -/
theorem not_isSchurStable_eulerJointStepMatrix_mpcSamplingPeriod :
    ¬ Matrix.IsSchurStable (eulerJointStepMatrix (1 / 2) 10 mpcSamplingPeriod) := by
  rw [isSchurStable_eulerJointStepMatrix_iff (by norm_num) (by norm_num) (by norm_num)
    mpcSamplingPeriod_pos]
  norm_num [mpcSamplingPeriod]

/-- Concrete joint-mode stability witness at the sub-stepped explicit Euler step size
$h = 0.02\,\mathrm{s}$ ($\zeta = 1/2$, $\omega_0 = 10$, $0.02 < 0.1 = 2\zeta/\omega_0$):
`eulerJointStepMatrix (1 / 2) 10 eulerStepSize` **is** Schur stable. -/
theorem isSchurStable_eulerJointStepMatrix_eulerStepSize :
    Matrix.IsSchurStable (eulerJointStepMatrix (1 / 2) 10 eulerStepSize) := by
  rw [isSchurStable_eulerJointStepMatrix_iff (by norm_num) (by norm_num) (by norm_num)
    eulerStepSize_pos]
  norm_num [eulerStepSize]

end EulerStability

end Papers.arxiv_2109_10793
