module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Size Control and Convergence Criterion for IFOSMONDI-JFM

Formalization of Section 3.4 of Yohan Eguillon,
Bruno Lacabanne, and Damien Tromeur-Dervout, *IFOSMONDI Co-simulation Algorithm with Jacobian-Free
Methods in PETSc* (`arXiv:2101.04485v1`,
`EguillonLacabanneTromeurDervout_IFOSMONDI_JFM.tex`), covering:

1. The Euclidean convergence criterion (Eq. (27)), its explicit
   $\sqrt{d}$ form, its relation to the componentwise criterion via Cauchy–Schwarz, monotonicity
   in tolerances, and the equal-tolerance specialization $\varepsilon_{\mathrm{abs}} =
   \varepsilon_{\mathrm{rel}} = \varepsilon$.
2. The adaptive macro-step size control rule (Eq. (28)), including formal
   counterexamples documenting the `max` vs `min` discrepancy in the displayed formula and full
   invariant, rejection-halving, time-advance, and multi-step trajectory analysis for the
   repaired rule matching the paper's prose specification.

## Main declarations

- **Convergence criterion**:
  `Papers.«arxiv-2101.04485».ConvergenceCriterion`,
  `Papers.«arxiv-2101.04485».ComponentwiseConvergenceCriterion`,
  `Papers.«arxiv-2101.04485».norm_ones_piLp`,
  `Papers.«arxiv-2101.04485».convergenceCriterion_iff_sqrt`,
  `Papers.«arxiv-2101.04485».convergenceCriterion_zero_residual`,
  `Papers.«arxiv-2101.04485».componentwiseConvergenceCriterion_zero_residual`,
  `Papers.«arxiv-2101.04485».convergenceCriterion_of_componentwise`,
  `Papers.«arxiv-2101.04485».convergenceCriterion_mono`,
  `Papers.«arxiv-2101.04485».componentwiseConvergenceCriterion_mono`,
  `Papers.«arxiv-2101.04485».convergenceCriterion_equal_tol_iff`,
  `Papers.«arxiv-2101.04485».componentwiseConvergenceCriterion_equal_tol_iff`.
- **Step-size adaptation and compiled-source discrepancy**:
  `Papers.«arxiv-2101.04485».nextStepLiteral`, `Papers.«arxiv-2101.04485».nextStep`,
  `Papers.«arxiv-2101.04485».erratum_nextStepLiteral_exceeds_dtRef`,
  `Papers.«arxiv-2101.04485».erratum_nextStepLiteral_paper_witness`,
  `Papers.«arxiv-2101.04485».erratum_nextStepLiteral_halved_jumps_to_dtRef`.
- **Repaired step-size control and trajectories**:
  `Papers.«arxiv-2101.04485».nextStep_converged_size_le_dtRef`,
  `Papers.«arxiv-2101.04485».nextStep_converged_size_eq_growth`,
  `Papers.«arxiv-2101.04485».nextStep_diverged_size_eq_half`,
  `Papers.«arxiv-2101.04485».nextStep_preserves_invariants`,
  `Papers.«arxiv-2101.04485».nextStep_paper_witness`,
  `Papers.«arxiv-2101.04485».iterated_reject_size`,
  `Papers.«arxiv-2101.04485».iterated_accept_size_le`,
  `Papers.«arxiv-2101.04485».iterated_accept_step_lower_bound`,
  `Papers.«arxiv-2101.04485».adaptiveTrajectory`,
  `Papers.«arxiv-2101.04485».adaptiveTrajectory_invariants`,
  `Papers.«arxiv-2101.04485».adaptiveTrajectory_halted`,
  `Papers.«arxiv-2101.04485».adaptiveTrajectory_fst_mono`,
  `Papers.«arxiv-2101.04485».adaptiveTrajectory_advance_le`.

## Source correspondence

- Section 3.4 (`lines 705–772`):
  - Eq. (27) (`lines 714–750, 771`):
    `Papers.«arxiv-2101.04485».ConvergenceCriterion`,
    `Papers.«arxiv-2101.04485».ComponentwiseConvergenceCriterion`,
    `Papers.«arxiv-2101.04485».norm_ones_piLp`,
    `Papers.«arxiv-2101.04485».convergenceCriterion_iff_sqrt`,
    `Papers.«arxiv-2101.04485».convergenceCriterion_zero_residual`,
    `Papers.«arxiv-2101.04485».componentwiseConvergenceCriterion_zero_residual`,
    `Papers.«arxiv-2101.04485».convergenceCriterion_of_componentwise`,
    `Papers.«arxiv-2101.04485».convergenceCriterion_mono`,
    `Papers.«arxiv-2101.04485».componentwiseConvergenceCriterion_mono`,
    `Papers.«arxiv-2101.04485».convergenceCriterion_equal_tol_iff`,
    `Papers.«arxiv-2101.04485».componentwiseConvergenceCriterion_equal_tol_iff`.
  - Eq. (28) (`lines 710, 752–770`):
    `Papers.«arxiv-2101.04485».nextStepLiteral`, `Papers.«arxiv-2101.04485».nextStep`,
    `Papers.«arxiv-2101.04485».erratum_nextStepLiteral_exceeds_dtRef`,
    `Papers.«arxiv-2101.04485».erratum_nextStepLiteral_paper_witness`,
    `Papers.«arxiv-2101.04485».erratum_nextStepLiteral_halved_jumps_to_dtRef`,
    `Papers.«arxiv-2101.04485».nextStep_converged_size_le_dtRef`,
    `Papers.«arxiv-2101.04485».nextStep_converged_size_eq_growth`,
    `Papers.«arxiv-2101.04485».nextStep_diverged_size_eq_half`,
    `Papers.«arxiv-2101.04485».nextStep_preserves_invariants`,
    `Papers.«arxiv-2101.04485».nextStep_paper_witness`,
    `Papers.«arxiv-2101.04485».iterated_reject_size`,
    `Papers.«arxiv-2101.04485».iterated_accept_size_le`,
    `Papers.«arxiv-2101.04485».iterated_accept_step_lower_bound`,
    `Papers.«arxiv-2101.04485».adaptiveTrajectory`,
    `Papers.«arxiv-2101.04485».adaptiveTrajectory_invariants`,
    `Papers.«arxiv-2101.04485».adaptiveTrajectory_halted`,
    `Papers.«arxiv-2101.04485».adaptiveTrajectory_fst_mono`,
    `Papers.«arxiv-2101.04485».adaptiveTrajectory_advance_le`.

## Formalization notes

In `arXiv:2101.04485v1` (Eq. (28), line 761), the converged branch of the
displayed formula writes $\max\{\delta t_{\mathrm{ref}}, 1.3\,(\sup(\tau_{\mathrm{old}}) -
\inf(\tau_{\mathrm{old}}))\}$, whereas the surrounding prose (lines 710 and 752) specifies that
$\delta t_{\mathrm{ref}}$ acts as the maximum macro-step size and that a converged step tries to
increase its length by $30\%$ without exceeding $\delta t_{\mathrm{ref}}$. As witnessed by
`Papers.«arxiv-2101.04485».erratum_nextStepLiteral_exceeds_dtRef`,
`Papers.«arxiv-2101.04485».erratum_nextStepLiteral_paper_witness`, and
`Papers.«arxiv-2101.04485».erratum_nextStepLiteral_halved_jumps_to_dtRef`, the literal `max` formula
exceeds $\delta t_{\mathrm{ref}}$ whenever the previous step has length $\delta t_{\mathrm{ref}}$
and jumps directly to $\delta t_{\mathrm{ref}}$ after a single halving; replacing `max` by `min`
(`Papers.«arxiv-2101.04485».nextStep`) restores the stated bound and gradual $30\%$ growth.
-/

namespace Papers.arxiv_2101_04485

public section

/-! ### Convergence criterion (Eq. (27)) -/

/-- Euclidean convergence criterion for the Jacobian-free iterative solver on a vector `z` and its
callback residual `r` with absolute tolerance `εAbs` and relative tolerance `εRel`:
$\|r\|_2 < \|z\|_2\,\varepsilon_{\mathrm{rel}} + \|(1,\dots,1)\|_2\,\varepsilon_{\mathrm{abs}}$. -/
def ConvergenceCriterion {d : ℕ} (εAbs εRel : ℝ) (z r : Fin d → ℝ) : Prop :=
  ‖WithLp.toLp 2 r‖ <
    ‖WithLp.toLp 2 z‖ * εRel + ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ * εAbs

/-- Componentwise convergence criterion requiring $|r_i| < |z_i|\,\varepsilon_{\mathrm{rel}} +
\varepsilon_{\mathrm{abs}}$ in every coordinate $i \in \mathrm{Fin}\,d$. -/
def ComponentwiseConvergenceCriterion {d : ℕ} (εAbs εRel : ℝ) (z r : Fin d → ℝ) : Prop :=
  ∀ i, |r i| < |z i| * εRel + εAbs

/-- Unfolding lemma for `ConvergenceCriterion`. -/
theorem convergenceCriterion_def {d : ℕ} (εAbs εRel : ℝ) (z r : Fin d → ℝ) :
    ConvergenceCriterion εAbs εRel z r ↔
      ‖WithLp.toLp 2 r‖ <
        ‖WithLp.toLp 2 z‖ * εRel + ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ * εAbs :=
  Iff.rfl

/-- Unfolding lemma for `ComponentwiseConvergenceCriterion`. -/
theorem componentwiseConvergenceCriterion_def {d : ℕ} (εAbs εRel : ℝ) (z r : Fin d → ℝ) :
    ComponentwiseConvergenceCriterion εAbs εRel z r ↔ ∀ i, |r i| < |z i| * εRel + εAbs :=
  Iff.rfl

/-- The Euclidean ($L^2$) norm of the all-ones vector in $\mathbb{R}^d$ equals $\sqrt{d}$. -/
@[simp]
theorem norm_ones_piLp (d : ℕ) :
    ‖WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))‖ = Real.sqrt d := by
  rw [PiLp.norm_eq_of_L2]
  simp

/-- Explicit square-root form of the Euclidean convergence criterion:
$\|r\|_2 < \|z\|_2\,\varepsilon_{\mathrm{rel}} + \sqrt{d}\,\varepsilon_{\mathrm{abs}}$. -/
theorem convergenceCriterion_iff_sqrt {d : ℕ} (εAbs εRel : ℝ) (z r : Fin d → ℝ) :
    ConvergenceCriterion εAbs εRel z r ↔
      ‖WithLp.toLp 2 r‖ < ‖WithLp.toLp 2 z‖ * εRel + Real.sqrt d * εAbs := by
  rw [convergenceCriterion_def, norm_ones_piLp]

/-- A vanishing residual satisfies `ConvergenceCriterion` whenever `0 < d`, `0 < εAbs`, and
`0 ≤ εRel`. -/
theorem convergenceCriterion_zero_residual {d : ℕ} {εAbs εRel : ℝ}
    (hd : 0 < d) (hAbs : 0 < εAbs) (hRel : 0 ≤ εRel) (z : Fin d → ℝ) :
    ConvergenceCriterion εAbs εRel z 0 := by
  rw [convergenceCriterion_iff_sqrt]
  have hzero : ‖WithLp.toLp 2 (0 : Fin d → ℝ)‖ = 0 := by
    change ‖(0 : EuclideanSpace ℝ (Fin d))‖ = 0
    exact norm_zero
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
  have h1 : 0 ≤ ‖WithLp.toLp 2 z‖ * εRel := mul_nonneg (norm_nonneg _) hRel
  have h2 : 0 < Real.sqrt d * εAbs := mul_pos hsqrt hAbs
  linarith

/-- A vanishing residual satisfies `ComponentwiseConvergenceCriterion` whenever `0 < εAbs` and
`0 ≤ εRel`. -/
theorem componentwiseConvergenceCriterion_zero_residual {d : ℕ} {εAbs εRel : ℝ}
    (hAbs : 0 < εAbs) (hRel : 0 ≤ εRel) (z : Fin d → ℝ) :
    ComponentwiseConvergenceCriterion εAbs εRel z 0 := by
  intro i
  simp only [Pi.zero_apply, abs_zero]
  have h1 : 0 ≤ |z i| * εRel := mul_nonneg (abs_nonneg _) hRel
  linarith

/-- The componentwise convergence criterion implies the Euclidean convergence criterion for
`0 < d`, `0 ≤ εAbs`, and `0 ≤ εRel`, via the Cauchy–Schwarz inequality. -/
theorem convergenceCriterion_of_componentwise {d : ℕ} {εAbs εRel : ℝ} {z r : Fin d → ℝ}
    (hd : 0 < d) (hAbs : 0 ≤ εAbs) (hRel : 0 ≤ εRel)
    (hcomp : ComponentwiseConvergenceCriterion εAbs εRel z r) :
    ConvergenceCriterion εAbs εRel z r := by
  rw [convergenceCriterion_iff_sqrt]
  have hsq_lt : ∀ i : Fin d, (r i) ^ 2 < (|z i| * εRel + εAbs) ^ 2 := fun i ↦ by
    have habs : |r i| ^ 2 < (|z i| * εRel + εAbs) ^ 2 :=
      pow_lt_pow_left₀ (hcomp i) (abs_nonneg _) (by decide)
    simpa only [sq_abs] using habs
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩
  have hsum_lt :
      ∑ i : Fin d, (r i) ^ 2 < ∑ i : Fin d, (|z i| * εRel + εAbs) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ ↦ hsq_lt i)
  have hcs :
      ∑ i : Fin d, |z i| * (1 : ℝ) ≤
        Real.sqrt (∑ i : Fin d, |z i| ^ 2) * Real.sqrt (∑ _i : Fin d, (1 : ℝ) ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ |z i|) (fun _ ↦ (1 : ℝ))
  have hnorm_z : Real.sqrt (∑ i : Fin d, |z i| ^ 2) = ‖WithLp.toLp 2 z‖ := by
    rw [PiLp.norm_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hnorm_ones : Real.sqrt (∑ _i : Fin d, (1 : ℝ) ^ 2) = Real.sqrt d := by
    simp
  have hcs' : ∑ i : Fin d, |z i| ≤ ‖WithLp.toLp 2 z‖ * Real.sqrt d := by
    simpa only [mul_one, hnorm_z, hnorm_ones] using hcs
  have hnorm_r_sq : ‖WithLp.toLp 2 r‖ ^ 2 = ∑ i : Fin d, (r i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hnorm_z_sq : ‖WithLp.toLp 2 z‖ ^ 2 = ∑ i : Fin d, (z i) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs]
  have hexpand :
      ∑ i : Fin d, (|z i| * εRel + εAbs) ^ 2 =
        ‖WithLp.toLp 2 z‖ ^ 2 * εRel ^ 2 +
          2 * εRel * εAbs * (∑ i : Fin d, |z i|) + (d : ℝ) * εAbs ^ 2 := by
    have hterm : ∀ i : Fin d,
        (|z i| * εRel + εAbs) ^ 2 =
          (z i) ^ 2 * εRel ^ 2 + 2 * εRel * εAbs * |z i| + εAbs ^ 2 := fun i ↦ by
      have hsq : |z i| ^ 2 = (z i) ^ 2 := sq_abs (z i)
      nlinarith
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp [hnorm_z_sq]
  have hrhs_sq :
      (‖WithLp.toLp 2 z‖ * εRel + Real.sqrt d * εAbs) ^ 2 =
        ‖WithLp.toLp 2 z‖ ^ 2 * εRel ^ 2 +
          2 * εRel * εAbs * (‖WithLp.toLp 2 z‖ * Real.sqrt d) + (d : ℝ) * εAbs ^ 2 := by
    have hsqrt_sq : (Real.sqrt d) ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
    nlinarith [hsqrt_sq]
  have hcross_le :
      ∑ i : Fin d, (|z i| * εRel + εAbs) ^ 2 ≤
        (‖WithLp.toLp 2 z‖ * εRel + Real.sqrt d * εAbs) ^ 2 := by
    rw [hexpand, hrhs_sq]
    have hcoef : 0 ≤ 2 * εRel * εAbs := by positivity
    have hmul : 2 * εRel * εAbs * (∑ i : Fin d, |z i|) ≤
        2 * εRel * εAbs * (‖WithLp.toLp 2 z‖ * Real.sqrt d) :=
      mul_le_mul_of_nonneg_left hcs' hcoef
    linarith
  have hr_sq_lt :
      ‖WithLp.toLp 2 r‖ ^ 2 < (‖WithLp.toLp 2 z‖ * εRel + Real.sqrt d * εAbs) ^ 2 := by
    rw [hnorm_r_sq]
    exact lt_of_lt_of_le hsum_lt hcross_le
  have hrhs_nonneg : 0 ≤ ‖WithLp.toLp 2 z‖ * εRel + Real.sqrt d * εAbs := by positivity
  nlinarith [norm_nonneg (WithLp.toLp 2 r), hrhs_nonneg, hr_sq_lt]

/-- `ConvergenceCriterion` is monotone in both the absolute and relative tolerances. -/
theorem convergenceCriterion_mono {d : ℕ} {εAbs εAbs' εRel εRel' : ℝ} {z r : Fin d → ℝ}
    (hAbs : εAbs ≤ εAbs') (hRel : εRel ≤ εRel')
    (hconv : ConvergenceCriterion εAbs εRel z r) :
    ConvergenceCriterion εAbs' εRel' z r := by
  rw [convergenceCriterion_iff_sqrt] at hconv ⊢
  have h1 : ‖WithLp.toLp 2 z‖ * εRel ≤ ‖WithLp.toLp 2 z‖ * εRel' :=
    mul_le_mul_of_nonneg_left hRel (norm_nonneg _)
  have h2 : Real.sqrt d * εAbs ≤ Real.sqrt d * εAbs' :=
    mul_le_mul_of_nonneg_left hAbs (Real.sqrt_nonneg _)
  linarith

/-- `ComponentwiseConvergenceCriterion` is monotone in both the absolute and relative
tolerances. -/
theorem componentwiseConvergenceCriterion_mono {d : ℕ} {εAbs εAbs' εRel εRel' : ℝ}
    {z r : Fin d → ℝ} (hAbs : εAbs ≤ εAbs') (hRel : εRel ≤ εRel')
    (hconv : ComponentwiseConvergenceCriterion εAbs εRel z r) :
    ComponentwiseConvergenceCriterion εAbs' εRel' z r := fun i ↦ by
  have hi := hconv i
  have h1 : |z i| * εRel ≤ |z i| * εRel' :=
    mul_le_mul_of_nonneg_left hRel (abs_nonneg _)
  linarith

/-- Specialization of `ConvergenceCriterion` when $\varepsilon_{\mathrm{abs}} =
\varepsilon_{\mathrm{rel}} = \varepsilon$. -/
theorem convergenceCriterion_equal_tol_iff {d : ℕ} (ε : ℝ) (z r : Fin d → ℝ) :
    ConvergenceCriterion ε ε z r ↔
      ‖WithLp.toLp 2 r‖ < (‖WithLp.toLp 2 z‖ + Real.sqrt d) * ε := by
  rw [convergenceCriterion_iff_sqrt, add_mul]

/-- Specialization of `ComponentwiseConvergenceCriterion` when $\varepsilon_{\mathrm{abs}} =
\varepsilon_{\mathrm{rel}} = \varepsilon$. -/
theorem componentwiseConvergenceCriterion_equal_tol_iff {d : ℕ} (ε : ℝ) (z r : Fin d → ℝ) :
    ComponentwiseConvergenceCriterion ε ε z r ↔ ∀ i, |r i| < (|z i| + 1) * ε := by
  simp only [componentwiseConvergenceCriterion_def, add_mul, one_mul]

/-! ### Step-size adaptation rule (Eq. (28)) -/

/-- Literal displayed step-size adaptation rule from Eq. (28) (using `max` in
the converged branch). Kept to document the `max` vs `min` discrepancy with the surrounding prose
specification. -/
noncomputable def nextStepLiteral (tEnd dtRef tStart tStop : ℝ) (converged : Bool) : ℝ × ℝ :=
  if converged then
    (tStop, min tEnd (tStop + max dtRef ((13 / 10 : ℝ) * (tStop - tStart))))
  else
    (tStart, tStart + (tStop - tStart) / 2)

/-- Repaired step-size adaptation rule matching the prose specification of
Section 3.4: upon convergence, advance to `tStop` and attempt a $30\%$
step-size increase capped above by `dtRef` and the final time `tEnd`; upon divergence, retry from
`tStart` with half the previous macro-step length. -/
noncomputable def nextStep (tEnd dtRef tStart tStop : ℝ) (converged : Bool) : ℝ × ℝ :=
  if converged then
    (tStop, min tEnd (tStop + min dtRef ((13 / 10 : ℝ) * (tStop - tStart))))
  else
    (tStart, tStart + (tStop - tStart) / 2)

@[simp]
theorem nextStepLiteral_true (tEnd dtRef tStart tStop : ℝ) :
    nextStepLiteral tEnd dtRef tStart tStop true =
      (tStop, min tEnd (tStop + max dtRef ((13 / 10 : ℝ) * (tStop - tStart)))) := by
  simp [nextStepLiteral]

@[simp]
theorem nextStepLiteral_false (tEnd dtRef tStart tStop : ℝ) :
    nextStepLiteral tEnd dtRef tStart tStop false =
      (tStart, tStart + (tStop - tStart) / 2) := by
  simp [nextStepLiteral]

@[simp]
theorem nextStep_true (tEnd dtRef tStart tStop : ℝ) :
    nextStep tEnd dtRef tStart tStop true =
      (tStop, min tEnd (tStop + min dtRef ((13 / 10 : ℝ) * (tStop - tStart)))) := by
  simp [nextStep]

@[simp]
theorem nextStep_false (tEnd dtRef tStart tStop : ℝ) :
    nextStep tEnd dtRef tStart tStop false =
      (tStart, tStart + (tStop - tStart) / 2) := by
  simp [nextStep]

/-! #### Compiled-source discrepancy counterexamples for Eq. (28) -/

/-- Counterexample to the literal `max` formula in Eq. (28): starting from a
macro-step of length `dtRef` away from `tEnd`, `nextStepLiteral` produces a converged next step of
length `(13 / 10) * dtRef > dtRef`, violating the standing maximum step-size bound `≤ dtRef`. -/
theorem erratum_nextStepLiteral_exceeds_dtRef {tEnd dtRef tStart tStop : ℝ}
    (hdt : 0 < dtRef) (hlen : tStop - tStart = dtRef)
    (hend : tStop + (13 / 10 : ℝ) * dtRef ≤ tEnd) :
    (nextStepLiteral tEnd dtRef tStart tStop true).2 -
        (nextStepLiteral tEnd dtRef tStart tStop true).1 = (13 / 10 : ℝ) * dtRef ∧
      dtRef <
        (nextStepLiteral tEnd dtRef tStart tStop true).2 -
          (nextStepLiteral tEnd dtRef tStart tStop true).1 := by
  simp only [nextStepLiteral_true, hlen]
  have hmax : max dtRef ((13 / 10 : ℝ) * dtRef) = (13 / 10 : ℝ) * dtRef :=
    max_eq_right (by linarith)
  rw [hmax, min_eq_right hend]
  constructor <;> linarith

/-- Concrete witness with the simulation parameters of the paper's test case
($t^{\mathrm{init}} = 0$, $t^{\mathrm{end}} = 10$, $\delta t_{\mathrm{ref}} = 10^{-2}$): after
a converged initial step $[0, 1/100[$, `nextStepLiteral` yields a macro-step of length
$13/1000 > 1/100 = \delta t_{\mathrm{ref}}$. -/
theorem erratum_nextStepLiteral_paper_witness :
    let s := nextStepLiteral 10 (1 / 100) 0 (1 / 100) true
    s = (1 / 100, 23 / 1000) ∧ s.2 - s.1 = 13 / 1000 ∧ (1 / 100 : ℝ) < s.2 - s.1 := by
  simp only [nextStepLiteral_true]
  have hmax : max (1 / 100 : ℝ) ((13 / 10 : ℝ) * (1 / 100 - 0)) = 13 / 1000 := by
    rw [max_eq_right] <;> norm_num
  rw [hmax]
  have hmin : min (10 : ℝ) (1 / 100 + 13 / 1000) = 23 / 1000 := by
    rw [min_eq_right] <;> norm_num
  rw [hmin]
  refine ⟨rfl, ?_, ?_⟩ <;> norm_num

/-- Second discrepancy witness for `nextStepLiteral`: after a single step halving
(`tStop - tStart = dtRef / 2`), a converged step under `nextStepLiteral` jumps immediately to
length `dtRef` instead of growing by $30\%$ to `(13 / 20) * dtRef` (as `nextStep` does). -/
theorem erratum_nextStepLiteral_halved_jumps_to_dtRef {tEnd dtRef tStart tStop : ℝ}
    (hdt : 0 < dtRef) (hlen : tStop - tStart = dtRef / 2) (hend : tStop + dtRef ≤ tEnd) :
    (nextStepLiteral tEnd dtRef tStart tStop true).2 -
        (nextStepLiteral tEnd dtRef tStart tStop true).1 = dtRef ∧
      (13 / 10 : ℝ) * (tStop - tStart) <
        (nextStepLiteral tEnd dtRef tStart tStop true).2 -
          (nextStepLiteral tEnd dtRef tStart tStop true).1 ∧
      (nextStep tEnd dtRef tStart tStop true).2 -
        (nextStep tEnd dtRef tStart tStop true).1 = (13 / 20 : ℝ) * dtRef := by
  simp only [nextStepLiteral_true, nextStep_true, hlen]
  have hmax : max dtRef ((13 / 10 : ℝ) * (dtRef / 2)) = dtRef :=
    max_eq_left (by linarith)
  have hmin_growth : min dtRef ((13 / 10 : ℝ) * (dtRef / 2)) = (13 / 20 : ℝ) * dtRef := by
    rw [min_eq_right (by linarith)]
    ring
  have hend_growth : tStop + (13 / 20 : ℝ) * dtRef ≤ tEnd := by linarith
  rw [hmax, min_eq_right hend, hmin_growth, min_eq_right hend_growth]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-! #### Properties of the repaired step-size rule `nextStep` -/

/-- On a converged step strictly before `tEnd`, the repaired rule `nextStep` produces a positive
step length bounded above by `dtRef`. -/
theorem nextStep_converged_size_le_dtRef {tEnd dtRef tStart tStop : ℝ}
    (hdt : 0 < dtRef) (hstep : tStart < tStop) (hend : tStop < tEnd) :
    0 < (nextStep tEnd dtRef tStart tStop true).2 -
        (nextStep tEnd dtRef tStart tStop true).1 ∧
      (nextStep tEnd dtRef tStart tStop true).2 -
        (nextStep tEnd dtRef tStart tStop true).1 ≤ dtRef := by
  simp only [nextStep_true]
  constructor
  · have hgrow : 0 < (13 / 10 : ℝ) * (tStop - tStart) := by linarith
    have hmin_pos : 0 < min dtRef ((13 / 10 : ℝ) * (tStop - tStart)) := lt_min hdt hgrow
    have hlt : tStop < min tEnd (tStop + min dtRef ((13 / 10 : ℝ) * (tStop - tStart))) :=
      lt_min hend (by linarith)
    linarith
  · have hle1 : min tEnd (tStop + min dtRef ((13 / 10 : ℝ) * (tStop - tStart))) ≤
        tStop + min dtRef ((13 / 10 : ℝ) * (tStop - tStart)) := min_le_right _ _
    have hle2 : min dtRef ((13 / 10 : ℝ) * (tStop - tStart)) ≤ dtRef := min_le_left _ _
    linarith

/-- When neither the `dtRef` cap nor the `tEnd` cap is active, a converged step grows by exactly
$30\%$. -/
theorem nextStep_converged_size_eq_growth {tEnd dtRef tStart tStop : ℝ}
    (hcap : (13 / 10 : ℝ) * (tStop - tStart) ≤ dtRef)
    (hend : tStop + (13 / 10 : ℝ) * (tStop - tStart) ≤ tEnd) :
    (nextStep tEnd dtRef tStart tStop true).2 -
      (nextStep tEnd dtRef tStart tStop true).1 = (13 / 10 : ℝ) * (tStop - tStart) := by
  simp only [nextStep_true, min_eq_right hcap, min_eq_right hend]
  ring

/-- When a macro-step diverges, `nextStep` keeps `tStart` fixed and halves the step length. -/
theorem nextStep_diverged_size_eq_half (tEnd dtRef tStart tStop : ℝ) :
    (nextStep tEnd dtRef tStart tStop false).1 = tStart ∧
      (nextStep tEnd dtRef tStart tStop false).2 -
        (nextStep tEnd dtRef tStart tStop false).1 = (tStop - tStart) / 2 := by
  simp only [nextStep_false, true_and]
  ring

/-- Single-step invariant preservation for the repaired rule `nextStep`: if the current macro-step
lies in `[tInit, tEnd]` with positive length `≤ dtRef` (and `tStop < tEnd` when converged), then
the next macro-step preserves all four invariants. -/
theorem nextStep_preserves_invariants {tInit tEnd dtRef tStart tStop : ℝ} {converged : Bool}
    (hdt : 0 < dtRef) (hinit : tInit ≤ tStart) (hstep : tStart < tStop)
    (hend : tStop ≤ tEnd) (hsize : tStop - tStart ≤ dtRef)
    (hconv_end : converged = true → tStop < tEnd) :
    let s := nextStep tEnd dtRef tStart tStop converged
    tInit ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ tEnd ∧ s.2 - s.1 ≤ dtRef := by
  cases converged with
  | false =>
    simp only [nextStep_false]
    refine ⟨hinit, ?_, ?_, ?_⟩ <;> linarith
  | true =>
    have hlt : tStop < tEnd := hconv_end rfl
    have ⟨hpos, hle⟩ := nextStep_converged_size_le_dtRef hdt hstep hlt
    simp only [nextStep_true] at hpos hle ⊢
    refine ⟨by linarith, by linarith, min_le_left _ _, hle⟩

/-- Concrete non-vacuity witness on the paper's test-case parameters ($t^{\mathrm{init}} = 0$,
$t^{\mathrm{end}} = 10$, $\delta t_{\mathrm{ref}} = 10^{-2}$): the repaired rule `nextStep`
preserves the reference step size $1/100$. -/
theorem nextStep_paper_witness :
    let s := nextStep 10 (1 / 100) 0 (1 / 100) true
    s = (1 / 100, 1 / 50) ∧ s.2 - s.1 = 1 / 100 := by
  simp only [nextStep_true]
  have hmin1 : min (1 / 100 : ℝ) ((13 / 10 : ℝ) * (1 / 100 - 0)) = 1 / 100 :=
    min_eq_left (by norm_num)
  rw [hmin1]
  have hmin2 : min (10 : ℝ) (1 / 100 + 1 / 100) = 1 / 50 := by
    rw [min_eq_right (by norm_num)]
    norm_num
  rw [hmin2]
  exact ⟨rfl, by norm_num⟩

/-- After `k` consecutive step rejections (`converged = false`), the starting time remains
`tStart` and the macro-step length is halved `k` times to `(tStop - tStart) / 2 ^ k`. -/
theorem iterated_reject_size (tEnd dtRef tStart tStop : ℝ) (k : ℕ) :
    ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 false)^[k] (tStart, tStop)).1 = tStart ∧
      ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 false)^[k] (tStart, tStop)).2 -
        ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 false)^[k] (tStart, tStop)).1 =
          (tStop - tStart) / (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep :=
      nextStep_diverged_size_eq_half tEnd dtRef
        ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 false)^[k] (tStart, tStop)).1
        ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 false)^[k] (tStart, tStop)).2
    refine ⟨hstep.1.trans ih.1, ?_⟩
    rw [hstep.2, ih.2, pow_succ]
    ring

private lemma nextStep_true_size_le (tEnd dtRef tStart tStop : ℝ) :
    (nextStep tEnd dtRef tStart tStop true).2 -
      (nextStep tEnd dtRef tStart tStop true).1 ≤ dtRef := by
  simp only [nextStep_true]
  have h1 : min tEnd (tStop + min dtRef ((13 / 10 : ℝ) * (tStop - tStart))) ≤
      tStop + min dtRef ((13 / 10 : ℝ) * (tStop - tStart)) := min_le_right _ _
  have h2 : min dtRef ((13 / 10 : ℝ) * (tStop - tStart)) ≤ dtRef := min_le_left _ _
  linarith

private lemma iterated_accept_step_size_le (tEnd dtRef tStart tStop : ℝ)
    (hsize : tStop - tStart ≤ dtRef) (m : ℕ) :
    ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 true)^[m] (tStart, tStop)).2 -
      ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 true)^[m] (tStart, tStop)).1 ≤ dtRef := by
  cases m with
  | zero => simpa using hsize
  | succ m =>
    rw [Function.iterate_succ_apply']
    exact nextStep_true_size_le tEnd dtRef _ _

/-- After `m` consecutive converged steps starting from a macro-step of length `≤ dtRef`, the
total time advanced from `tStart` is at most `m * dtRef`. -/
theorem iterated_accept_size_le (tEnd dtRef tStart tStop : ℝ)
    (hsize : tStop - tStart ≤ dtRef) (m : ℕ) :
    ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 true)^[m] (tStart, tStop)).1 - tStart ≤
      (m : ℝ) * dtRef := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hfst :
        (nextStep tEnd dtRef
          ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 true)^[m] (tStart, tStop)).1
          ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 true)^[m] (tStart, tStop)).2 true).1 =
        ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 true)^[m] (tStart, tStop)).2 := rfl
    have hcur := iterated_accept_step_size_le tEnd dtRef tStart tStop hsize m
    rw [hfst, Nat.cast_succ]
    linarith

/-- Lower bound on the number of converged steps needed to cover `[tInit, tEnd]`: if `N`
consecutive accepted steps starting from `(tInit, min tEnd (tInit + dtRef))` reach or pass `tEnd`,
then `tEnd - tInit ≤ N * dtRef`. -/
theorem iterated_accept_step_lower_bound (tInit tEnd dtRef : ℝ) (N : ℕ)
    (hcover :
      tEnd ≤
        ((fun p : ℝ × ℝ ↦ nextStep tEnd dtRef p.1 p.2 true)^[N]
          (tInit, min tEnd (tInit + dtRef))).1) :
    tEnd - tInit ≤ (N : ℝ) * dtRef := by
  have hsize : min tEnd (tInit + dtRef) - tInit ≤ dtRef := by
    have hle : min tEnd (tInit + dtRef) ≤ tInit + dtRef := min_le_right _ _
    linarith
  have hadv := iterated_accept_size_le tEnd dtRef tInit (min tEnd (tInit + dtRef)) hsize N
  linarith

/-! #### Multi-step adaptive trajectory -/

/-- Auxiliary multi-step adaptive macro-step trajectory starting from
`(tInit, min tEnd (tInit + dtRef))` under a convergence schedule `converged : ℕ → Bool`. This
driver halts whenever `s.2 = tEnd` (even if `converged k = false` on a step touching `tEnd`),
whereas Eq. (28) specifies only the single-step transition `nextStep`. -/
noncomputable def adaptiveTrajectory (tInit tEnd dtRef : ℝ) (converged : ℕ → Bool) :
    ℕ → ℝ × ℝ
  | 0 => (tInit, min tEnd (tInit + dtRef))
  | k + 1 =>
    let s := adaptiveTrajectory tInit tEnd dtRef converged k
    @ite (ℝ × ℝ) (s.2 = tEnd) (Classical.propDecidable _) s
      (nextStep tEnd dtRef s.1 s.2 (converged k))

@[simp]
theorem adaptiveTrajectory_zero (tInit tEnd dtRef : ℝ) (converged : ℕ → Bool) :
    adaptiveTrajectory tInit tEnd dtRef converged 0 = (tInit, min tEnd (tInit + dtRef)) := by
  simp [adaptiveTrajectory]

/-- Step-transition equation for `adaptiveTrajectory` when the right endpoint has already reached
`tEnd`. -/
theorem adaptiveTrajectory_succ_of_eq (tInit tEnd dtRef : ℝ) (converged : ℕ → Bool) {k : ℕ}
    (h : (adaptiveTrajectory tInit tEnd dtRef converged k).2 = tEnd) :
    adaptiveTrajectory tInit tEnd dtRef converged (k + 1) =
      adaptiveTrajectory tInit tEnd dtRef converged k := by
  simp only [adaptiveTrajectory, h, ↓reduceIte]

/-- Step-transition equation for `adaptiveTrajectory` before the right endpoint reaches `tEnd`. -/
theorem adaptiveTrajectory_succ_of_ne (tInit tEnd dtRef : ℝ) (converged : ℕ → Bool) {k : ℕ}
    (h : (adaptiveTrajectory tInit tEnd dtRef converged k).2 ≠ tEnd) :
    adaptiveTrajectory tInit tEnd dtRef converged (k + 1) =
      nextStep tEnd dtRef
        (adaptiveTrajectory tInit tEnd dtRef converged k).1
        (adaptiveTrajectory tInit tEnd dtRef converged k).2
        (converged k) := by
  simp only [adaptiveTrajectory, h, ↓reduceIte]

/-- Every macro-step of `adaptiveTrajectory` satisfies the standing invariants
`tInit ≤ tStart < tStop ≤ tEnd` and `tStop - tStart ≤ dtRef` whenever `tInit < tEnd` and
`0 < dtRef`. -/
theorem adaptiveTrajectory_invariants {tInit tEnd dtRef : ℝ} (hdom : tInit < tEnd)
    (hdt : 0 < dtRef) (converged : ℕ → Bool) (k : ℕ) :
    let s := adaptiveTrajectory tInit tEnd dtRef converged k
    tInit ≤ s.1 ∧ s.1 < s.2 ∧ s.2 ≤ tEnd ∧ s.2 - s.1 ≤ dtRef := by
  induction k with
  | zero =>
    simp only [adaptiveTrajectory_zero]
    have hlt : tInit < min tEnd (tInit + dtRef) := lt_min hdom (by linarith)
    have hle : min tEnd (tInit + dtRef) ≤ tInit + dtRef := min_le_right _ _
    exact ⟨le_rfl, hlt, min_le_left _ _, by linarith⟩
  | succ k ih =>
    obtain ⟨hinit, hstep, hend, hsize⟩ := ih
    by_cases hreach : (adaptiveTrajectory tInit tEnd dtRef converged k).2 = tEnd
    · rw [adaptiveTrajectory_succ_of_eq tInit tEnd dtRef converged hreach]
      exact ⟨hinit, hstep, hend, hsize⟩
    · rw [adaptiveTrajectory_succ_of_ne tInit tEnd dtRef converged hreach]
      have hlt : (adaptiveTrajectory tInit tEnd dtRef converged k).2 < tEnd :=
        lt_of_le_of_ne hend hreach
      exact nextStep_preserves_invariants hdt hinit hstep hend hsize (fun _ ↦ hlt)

/-- Once `adaptiveTrajectory` reaches `tEnd`, it remains constant at all subsequent iterations. -/
theorem adaptiveTrajectory_halted (tInit tEnd dtRef : ℝ) (converged : ℕ → Bool) {k m : ℕ}
    (hreach : (adaptiveTrajectory tInit tEnd dtRef converged k).2 = tEnd) (hkm : k ≤ m) :
    adaptiveTrajectory tInit tEnd dtRef converged m =
      adaptiveTrajectory tInit tEnd dtRef converged k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← Nat.add_assoc,
      adaptiveTrajectory_succ_of_eq tInit tEnd dtRef converged (by rw [ih, hreach])]
    exact ih

/-- The starting time of `adaptiveTrajectory` is non-decreasing across iterations whenever
`tInit < tEnd` and `0 < dtRef`. -/
theorem adaptiveTrajectory_fst_mono {tInit tEnd dtRef : ℝ} (hdom : tInit < tEnd)
    (hdt : 0 < dtRef) (converged : ℕ → Bool) :
    Monotone (fun k ↦ (adaptiveTrajectory tInit tEnd dtRef converged k).1) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have ⟨_, hstep, _, _⟩ := adaptiveTrajectory_invariants hdom hdt converged k
  by_cases hreach : (adaptiveTrajectory tInit tEnd dtRef converged k).2 = tEnd
  · rw [adaptiveTrajectory_succ_of_eq tInit tEnd dtRef converged hreach]
  · rw [adaptiveTrajectory_succ_of_ne tInit tEnd dtRef converged hreach]
    cases converged k with
    | false => simp
    | true =>
      simp only [nextStep_true]
      exact hstep.le

/-- After `k` iterations of `adaptiveTrajectory`, the starting time has advanced by at most
`((Finset.range k).filter fun i ↦ converged i).card * dtRef` from `tInit`. -/
theorem adaptiveTrajectory_advance_le {tInit tEnd dtRef : ℝ} (hdom : tInit < tEnd)
    (hdt : 0 < dtRef) (converged : ℕ → Bool) (k : ℕ) :
    (adaptiveTrajectory tInit tEnd dtRef converged k).1 - tInit ≤
      (((Finset.range k).filter fun i ↦ converged i).card : ℝ) * dtRef := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have ⟨_, _, _, hsize⟩ := adaptiveTrajectory_invariants hdom hdt converged k
    have hcard :
        ((Finset.range (k + 1)).filter fun i ↦ converged i).card =
          ((Finset.range k).filter fun i ↦ converged i).card +
            if converged k then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with hck
      · rw [Finset.card_insert_of_notMem]
        simp
      · simp
    by_cases hreach : (adaptiveTrajectory tInit tEnd dtRef converged k).2 = tEnd
    · rw [adaptiveTrajectory_succ_of_eq tInit tEnd dtRef converged hreach, hcard]
      cases hck : converged k with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih
      | true =>
        simp only [↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith
    · rw [adaptiveTrajectory_succ_of_ne tInit tEnd dtRef converged hreach, hcard]
      cases hck : converged k with
      | false =>
        simp only [nextStep_false, Bool.false_eq_true, ↓reduceIte, add_zero]
        exact ih
      | true =>
        simp only [nextStep_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        linarith

end

end Papers.arxiv_2101_04485
