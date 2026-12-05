module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Harrington, Mark A. Lewis, P. van
   den Driessche, "A framework for studying transients in marine metapopulations",
   arXiv:2103.09747 (v1), https://arxiv.org/abs/2103.09747, DOI:
   https://doi.org/10.1137/21M140451X. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.LinearAlgebra.Matrix.InverseMMatrix
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Core Definitions for Marine Metapopulation Transient Dynamics

This module formalizes the foundational state trajectories, transient growth and decay measures,
source-sink reproductive indices, and juvenile-adult block structures from Peter D. Harrington,
Mark A. Lewis, and P. van den Driessche, *A Framework for Studying Transients in Marine
Metapopulations* (`arXiv:2103.09747v1`), verified under standard Lean axioms:

1. **Linearized metapopulation ODE and orthant invariance**: the matrix-exponential solution
   `metapopSolution` of $x' = A x$ (Eq. (1)), its time derivative and semigroup laws,
   and equivalence between nonnegativity of trajectories for nonnegative initial data and
   `A.IsMetzler`.
2. **Canonical $\ell_1$ norm, reactivity, attenuation, and patch initial growth rate**: the total
   population norm `l1Norm` via `PiLp 1`, right-hand initial growth rate `l1InitialGrowthRate`,
   nonnegative-cone reactivity `l1Reactivity` (Eq. (2)) and attenuation
   `l1Attenuation`, and patch-specific initial growth rate `patchInitialGrowthRate` ($\lambda_j =
   \sum_i a_{ij}$).
3. **Amplification envelope and maximum amplification**: the $\ell_1$ amplification envelope
   `l1AmplificationEnvelope` (Eq. (4)), its closed-form characterization as the maximum
   column sum of $e^{t A}$ for Metzler matrices at $t \ge 0$, and the all-time maximum
   amplification `l1MaxAmplification` (Eq. (5)).
4. **Euclidean $\ell_2$ transient measures and symmetric part**: the real symmetric part
   `symmPart` ($H(A) = (A + A^T)/2$), initial $\ell_2$ growth rate `l2InitialGrowthRate`, and
   $\ell_2$ reactivity and attenuation predicates.
5. **Next-generation matrix and source-sink classification**: the next-generation matrix
   `nextGenMatrix` ($K = F V^{-1}$), basic reproduction number `basicReprodNumber`
   ($\mathcal{R}_0 = \rho(K)$), patch reproduction number `patchReprodNumber` ($R_j = \sum_i
   k_{ij}$), source and sink patch predicates, and Metzler compatibility of $A = F - V$.
6. **Stage-structured juvenile-adult operators and $g$-reactivity**: the $2n \times 2n$ block
   matrices `stageBirthMatrix`, `stageTransferMatrix`, and `stageMatrix` (Eqs. (13)–(14)),
   unweighted and survival-weighted initial adult-patch growth rates,
   juvenile survival probability `juvenileSurvivalProb` (Eq. (15)), rescaling matrix
   `stageScalingMatrix`, and output-transformed $\ell_1$ generalized reactivity `gReactivityL1`.
-/

@[expose] public section

namespace Papers.arxiv_2103_09747

open Matrix NormedSpace Set
open scoped Matrix

/-! ### 1. Linear metapopulation trajectories and Metzler orthant invariance -/

section LinearSystem

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Trajectory $x(t) = e^{t A} x_0$ of the linear $n$-patch metapopulation system $x' = A x$
starting from initial patch-population vector `x₀`. -/
noncomputable def metapopSolution (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) : ι → ℝ :=
  NormedSpace.exp (t • A) *ᵥ x₀

/-- Definitional expansion of `metapopSolution`. -/
theorem metapopSolution_def (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    metapopSolution A x₀ t = NormedSpace.exp (t • A) *ᵥ x₀ :=
  rfl

/-- At $t = 0$, the metapopulation trajectory equals the initial population distribution `x₀`. -/
@[simp, grind =]
theorem metapopSolution_zero (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    metapopSolution A x₀ 0 = x₀ := by
  simp [metapopSolution]

/-- Starting from the zero initial population produces the identically zero trajectory. -/
@[simp, grind =]
theorem metapopSolution_zero_vec (A : Matrix ι ι ℝ) (t : ℝ) :
    metapopSolution A 0 t = 0 := by
  simp [metapopSolution]

/-- Linearity of `metapopSolution` with respect to scalar multiplication of the initial state. -/
theorem metapopSolution_smul (A : Matrix ι ι ℝ) (c : ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    metapopSolution A (c • x₀) t = c • metapopSolution A x₀ t :=
  Matrix.mulVec_smul (NormedSpace.exp (t • A)) c x₀

/-- Linearity of `metapopSolution` with respect to addition of initial states. -/
theorem metapopSolution_add_vec (A : Matrix ι ι ℝ) (x₀ y₀ : ι → ℝ) (t : ℝ) :
    metapopSolution A (x₀ + y₀) t = metapopSolution A x₀ t + metapopSolution A y₀ t :=
  Matrix.mulVec_add (NormedSpace.exp (t • A)) x₀ y₀

/-- Semigroup property of `metapopSolution` in time: advancing by `s + t` equals advancing by `t`
and then by `s`. -/
theorem metapopSolution_add_time (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (s t : ℝ) :
    metapopSolution A x₀ (s + t) = metapopSolution A (metapopSolution A x₀ t) s := by
  have hcomm : Commute (s • A) (t • A) := ((Commute.refl A).smul_left s).smul_right t
  rw [metapopSolution, metapopSolution, metapopSolution, add_smul,
    Matrix.exp_add_of_commute _ _ hcomm, Matrix.mulVec_mulVec]

private lemma exp_smul_mul_comm (A : Matrix ι ι ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * A = A * NormedSpace.exp (t • A) := by
  open scoped Matrix.Norms.Operator in
  exact (((Commute.refl A).smul_right t).exp_right).eq.symm

/-- Coordinatewise time derivative of `metapopSolution`: each patch coordinate satisfies
$x_i'(t) = (A x(t))_i$. -/
theorem hasDerivAt_metapopSolution_apply (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) (i : ι) :
    HasDerivAt (fun s : ℝ ↦ metapopSolution A x₀ s i) ((A *ᵥ metapopSolution A x₀ t) i) t := by
  have hfun : (fun s : ℝ ↦ metapopSolution A x₀ s i) =
      fun s : ℝ ↦ ∑ j : ι, NormedSpace.exp (s • A) i j * x₀ j := by
    funext s
    simp [metapopSolution, Matrix.mulVec, dotProduct]
  rw [hfun]
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ j : ι, NormedSpace.exp (s • A) i j * x₀ j)
      (∑ j : ι, (NormedSpace.exp (t • A) * A) i j * x₀ j) t := by
    simpa using HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (Matrix.hasDerivAt_exp_smul_const_apply A t i j).mul_const (x₀ j)
  refine hsum.congr_deriv ?_
  calc ∑ j : ι, (NormedSpace.exp (t • A) * A) i j * x₀ j
    _ = ((NormedSpace.exp (t • A) * A) *ᵥ x₀) i := by rfl
    _ = ((A * NormedSpace.exp (t • A)) *ᵥ x₀) i := by rw [exp_smul_mul_comm]
    _ = (A *ᵥ metapopSolution A x₀ t) i := by rw [← Matrix.mulVec_mulVec, metapopSolution]

/-- Vector-valued time derivative of `metapopSolution`: $x'(t) = A x(t)$. -/
theorem hasDerivAt_metapopSolution (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (metapopSolution A x₀) (A *ᵥ metapopSolution A x₀ t) t :=
  hasDerivAt_pi.mpr (hasDerivAt_metapopSolution_apply A x₀ t)

/-- Coordinatewise derivative of `metapopSolution` at arbitrary time `t`. -/
theorem deriv_metapopSolution_apply (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (t : ℝ) (i : ι) :
    deriv (fun s : ℝ ↦ metapopSolution A x₀ s i) t = (A *ᵥ metapopSolution A x₀ t) i :=
  (hasDerivAt_metapopSolution_apply A x₀ t i).deriv

/-- At $t = 0$, the initial rate of change of patch `i` equals $(A x_0)_i$. -/
theorem deriv_metapopSolution_apply_zero (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (i : ι) :
    deriv (fun s : ℝ ↦ metapopSolution A x₀ s i) 0 = (A *ᵥ x₀) i := by
  simpa [metapopSolution_zero] using deriv_metapopSolution_apply A x₀ 0 i

/-- All forward trajectories from nonnegative initial conditions remain coordinatewise nonnegative
if and only if `A` is a Metzler (essentially nonnegative) matrix. -/
theorem metapopSolution_nonneg_iff_isMetzler (A : Matrix ι ι ℝ) :
    (∀ t : ℝ, 0 ≤ t → ∀ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) → ∀ i, 0 ≤ metapopSolution A x₀ t i) ↔
      A.IsMetzler :=
  (Matrix.isMetzler_iff_forall_exp_mulVec_nonneg A).symm

/-- Forward orthant invariance of `metapopSolution` for a Metzler matrix `A`. -/
theorem metapopSolution_nonneg_of_isMetzler {A : Matrix ι ι ℝ} (hA : A.IsMetzler) {t : ℝ}
    (ht : 0 ≤ t) {x₀ : ι → ℝ} (hx₀ : ∀ j, 0 ≤ x₀ j) (i : ι) :
    0 ≤ metapopSolution A x₀ t i :=
  (metapopSolution_nonneg_iff_isMetzler A).mpr hA t ht x₀ hx₀ i

end LinearSystem

/-! ### 2. Canonical $\ell_1$ norm, reactivity, attenuation, and patch growth rates -/

section L1TransientMeasures

/-- Total metapopulation $\ell_1$ norm $\|x\|_1 = \sum_i |x_i|$ defined via the canonical
`PiLp 1` norm on `ι → ℝ`. -/
noncomputable def l1Norm {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ :=
  ‖WithLp.toLp 1 x‖

/-- Definitional expansion of `l1Norm` in terms of `WithLp.toLp 1`. -/
theorem l1Norm_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l1Norm x = ‖WithLp.toLp 1 x‖ :=
  rfl

/-- Explicit coordinate expansion $\|x\|_1 = \sum_i |x_i|$. -/
@[grind =]
theorem l1Norm_eq_sum_abs {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    l1Norm x = ∑ i : ι, |x i| := by
  rw [l1Norm_def, PiLp.norm_eq_of_L1]
  simp [Real.norm_eq_abs]

/-- For a coordinatewise nonnegative population vector, `l1Norm x` equals the total population size
$\sum_i x_i$. -/
theorem l1Norm_of_nonneg {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) :
    l1Norm x = ∑ i : ι, x i := by
  rw [l1Norm_eq_sum_abs]
  exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

/-- Nonnegativity of the $\ell_1$ norm. -/
theorem l1Norm_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ l1Norm x :=
  norm_nonneg (WithLp.toLp 1 x)

/-- The $\ell_1$ norm of the zero vector is zero. -/
@[simp, grind =]
theorem l1Norm_zero {ι : Type*} [Fintype ι] : l1Norm (0 : ι → ℝ) = 0 := by
  simp [l1Norm_def]

/-- Characterization of vanishing $\ell_1$ norm. -/
@[simp]
theorem l1Norm_eq_zero_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ h ▸ rfl⟩

/-- Strict positivity of `l1Norm x` holds if and only if `x` is nonzero. -/
theorem l1Norm_pos_iff {ι : Type*} [Fintype ι] {x : ι → ℝ} :
    0 < l1Norm x ↔ x ≠ 0 :=
  (l1Norm_nonneg x).lt_iff_ne'.trans (not_congr l1Norm_eq_zero_iff)

/-- Absolute homogeneity of `l1Norm` under real scalar multiplication. -/
theorem l1Norm_smul {ι : Type*} [Fintype ι] (c : ℝ) (x : ι → ℝ) :
    l1Norm (c • x) = |c| * l1Norm x := by
  rw [l1Norm_eq_sum_abs, l1Norm_eq_sum_abs, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ abs_mul c (x i)

/-- Triangle inequality for `l1Norm`. -/
theorem l1Norm_add_le {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    l1Norm (x + y) ≤ l1Norm x + l1Norm y := by
  rw [l1Norm_eq_sum_abs, l1Norm_eq_sum_abs, l1Norm_eq_sum_abs, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)

/-- A unit perturbation concentrated on a single patch `j` has $\ell_1$ norm equal to `1`. -/
@[simp, grind =]
theorem l1Norm_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (j : ι) :
    l1Norm (Pi.single j (1 : ℝ)) = 1 := by
  rw [l1Norm_eq_sum_abs, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Per-capita right-hand initial $\ell_1$ growth rate
$\frac{1}{\|x_0\|_1}\frac{d\|x(t)\|_1}{dt}\big|_{t = 0^+}$ of the linear system $x' = A x$ from
initial population `x₀`. -/
noncomputable def l1InitialGrowthRate (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) : ℝ :=
  derivWithin (fun t : ℝ ↦ l1Norm (metapopSolution A x₀ t)) (Set.Ici 0) 0 / l1Norm x₀

/-- Definitional expansion of `l1InitialGrowthRate`. -/
theorem l1InitialGrowthRate_def (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) :
    l1InitialGrowthRate A x₀ =
      derivWithin (fun t : ℝ ↦ l1Norm (metapopSolution A x₀ t)) (Set.Ici 0) 0 / l1Norm x₀ :=
  rfl

/-- For a Metzler matrix `A` and nonnegative initial vector `x₀`, the right-hand derivative of
`t ↦ l1Norm (metapopSolution A x₀ t)` at `t = 0` along $[0, \infty)$ equals $\sum_i (A x_0)_i$. -/
theorem hasDerivWithinAt_l1Norm_metapopSolution_zero {A : Matrix ι ι ℝ} (hA : A.IsMetzler)
    {x₀ : ι → ℝ} (hx₀ : ∀ j, 0 ≤ x₀ j) :
    HasDerivWithinAt (fun t : ℝ ↦ l1Norm (metapopSolution A x₀ t))
      (∑ i : ι, (A *ᵥ x₀) i) (Set.Ici 0) 0 := by
  have hsum : HasDerivAt (fun t : ℝ ↦ ∑ i : ι, metapopSolution A x₀ t i)
      (∑ i : ι, (A *ᵥ x₀) i) 0 := by
    simpa [metapopSolution_zero] using
      HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hasDerivAt_metapopSolution_apply A x₀ 0 i
  refine hsum.hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
  · exact l1Norm_of_nonneg (metapopSolution_nonneg_of_isMetzler hA ht hx₀)
  · simpa [metapopSolution_zero] using l1Norm_of_nonneg hx₀

/-- Explicit closed form of `l1InitialGrowthRate` on the nonnegative orthant for a Metzler matrix:
$(\sum_i (A x_0)_i) / (\sum_j x_{0,j})$. -/
theorem l1InitialGrowthRate_of_nonneg {A : Matrix ι ι ℝ} (hA : A.IsMetzler)
    {x₀ : ι → ℝ} (hx₀ : ∀ j, 0 ≤ x₀ j) :
    l1InitialGrowthRate A x₀ = (∑ i : ι, (A *ᵥ x₀) i) / (∑ j : ι, x₀ j) := by
  rw [l1InitialGrowthRate_def,
    (hasDerivWithinAt_l1Norm_metapopSolution_zero hA hx₀).derivWithin
      (uniqueDiffOn_Ici 0 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)),
    l1Norm_of_nonneg hx₀]

/-- Reactivity $\bar{\sigma}$ of a metapopulation matrix `A` under the $\ell_1$ norm over nonzero
nonnegative initial population distributions. -/
noncomputable def l1Reactivity (A : Matrix ι ι ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) ∧ x₀ ≠ 0 ∧ l1InitialGrowthRate A x₀ = r}

/-- Definitional expansion of `l1Reactivity`. -/
theorem l1Reactivity_def (A : Matrix ι ι ℝ) :
    l1Reactivity A =
      sSup {r : ℝ | ∃ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) ∧ x₀ ≠ 0 ∧ l1InitialGrowthRate A x₀ = r} :=
  rfl

/-- Predicate asserting that the metapopulation system $x' = A x$ is reactive in the $\ell_1$ norm
(`0 < l1Reactivity A`). -/
def IsL1Reactive (A : Matrix ι ι ℝ) : Prop :=
  0 < l1Reactivity A

/-- Definitional expansion of `IsL1Reactive`. -/
theorem isL1Reactive_def (A : Matrix ι ι ℝ) :
    IsL1Reactive A = (0 < l1Reactivity A) :=
  rfl

/-- Equivalence characterization of `IsL1Reactive`. -/
@[simp, grind =]
theorem isL1Reactive_iff {A : Matrix ι ι ℝ} :
    IsL1Reactive A ↔ 0 < l1Reactivity A :=
  Iff.rfl

/-- Attenuation $\underline{\sigma}$ of a metapopulation matrix `A` under the $\ell_1$ norm over
nonzero nonnegative initial population distributions. -/
noncomputable def l1Attenuation (A : Matrix ι ι ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) ∧ x₀ ≠ 0 ∧ l1InitialGrowthRate A x₀ = r}

/-- Definitional expansion of `l1Attenuation`. -/
theorem l1Attenuation_def (A : Matrix ι ι ℝ) :
    l1Attenuation A =
      sInf {r : ℝ | ∃ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) ∧ x₀ ≠ 0 ∧ l1InitialGrowthRate A x₀ = r} :=
  rfl

/-- Predicate asserting that the metapopulation system $x' = A x$ attenuates in the $\ell_1$ norm
(`l1Attenuation A < 0`). -/
def AttenuatesL1 (A : Matrix ι ι ℝ) : Prop :=
  l1Attenuation A < 0

/-- Definitional expansion of `AttenuatesL1`. -/
theorem attenuatesL1_def (A : Matrix ι ι ℝ) :
    AttenuatesL1 A = (l1Attenuation A < 0) :=
  rfl

/-- Equivalence characterization of `AttenuatesL1`. -/
@[simp, grind =]
theorem attenuatesL1_iff {A : Matrix ι ι ℝ} :
    AttenuatesL1 A ↔ l1Attenuation A < 0 :=
  Iff.rfl

/-- Patch-specific initial growth rate $\lambda_j = \sum_i x_i'(0)$ when starting with one
individual on patch `j` ($x(0) = e_j$). -/
noncomputable def patchInitialGrowthRate (A : Matrix ι ι ℝ) (j : ι) : ℝ :=
  ∑ i : ι, deriv (fun t : ℝ ↦ metapopSolution A (Pi.single j 1) t i) 0

/-- Definitional expansion of `patchInitialGrowthRate`. -/
theorem patchInitialGrowthRate_def (A : Matrix ι ι ℝ) (j : ι) :
    patchInitialGrowthRate A j =
      ∑ i : ι, deriv (fun t : ℝ ↦ metapopSolution A (Pi.single j 1) t i) 0 :=
  rfl

/-- The patch-specific initial growth rate $\lambda_j$ equals the $j$-th column sum
$\sum_i A_{ij}$. -/
@[simp, grind =]
theorem patchInitialGrowthRate_eq_colSum (A : Matrix ι ι ℝ) (j : ι) :
    patchInitialGrowthRate A j = ∑ i : ι, A i j := by
  rw [patchInitialGrowthRate_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deriv_metapopSolution_apply_zero, Matrix.mulVec_single_one]
  rfl

end L1TransientMeasures

/-! ### 3. $\ell_1$ amplification envelope and maximum amplification -/

section AmplificationEnvelope

private lemma l1Norm_mulVec_le_sum_abs_mul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (x : ι → ℝ) :
    l1Norm (M *ᵥ x) ≤ ∑ j : ι, (∑ i : ι, |M i j|) * |x j| := by
  calc l1Norm (M *ᵥ x)
    _ = ∑ i : ι, |∑ j : ι, M i j * x j| := by
        rw [l1Norm_eq_sum_abs]; rfl
    _ ≤ ∑ i : ι, ∑ j : ι, |M i j * x j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, ∑ i : ι, |M i j| * |x j| := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun i _ ↦ abs_mul (M i j) (x j)
    _ = ∑ j : ι, (∑ i : ι, |M i j|) * |x j| :=
        Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The $\ell_1$ amplification envelope $\rho(t) = \sup_{x_0 \ne 0} \|x(t)\|_1 / \|x_0\|_1$ of the
linear metapopulation system $x' = A x$ at time `t`. -/
noncomputable def l1AmplificationEnvelope (A : Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x₀ : ι → ℝ, x₀ ≠ 0 ∧ l1Norm (metapopSolution A x₀ t) / l1Norm x₀ = r}

/-- Definitional expansion of `l1AmplificationEnvelope`. -/
theorem l1AmplificationEnvelope_def (A : Matrix ι ι ℝ) (t : ℝ) :
    l1AmplificationEnvelope A t =
      sSup {r : ℝ | ∃ x₀ : ι → ℝ, x₀ ≠ 0 ∧ l1Norm (metapopSolution A x₀ t) / l1Norm x₀ = r} :=
  rfl

/-- The set of amplification ratios $\|x(t)\|_1 / \|x_0\|_1$ over $x_0 \ne 0$ is bounded above for
every matrix `A` and time `t`. -/
theorem bddAbove_l1AmplificationEnvelope_set (A : Matrix ι ι ℝ) (t : ℝ) :
    BddAbove {r : ℝ | ∃ x₀ : ι → ℝ, x₀ ≠ 0 ∧ l1Norm (metapopSolution A x₀ t) / l1Norm x₀ = r} := by
  let M : Matrix ι ι ℝ := NormedSpace.exp (t • A)
  refine ⟨∑ j : ι, ∑ i : ι, |M i j|, ?_⟩
  rintro r ⟨x₀, hx₀, rfl⟩
  have hpos : 0 < l1Norm x₀ := l1Norm_pos_iff.mpr hx₀
  rw [div_le_iff₀ hpos, metapopSolution_def]
  calc l1Norm (M *ᵥ x₀)
    _ ≤ ∑ j : ι, (∑ i : ι, |M i j|) * |x₀ j| := l1Norm_mulVec_le_sum_abs_mul M x₀
    _ ≤ ∑ j : ι, (∑ k : ι, ∑ i : ι, |M i k|) * |x₀ j| := by
        refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg (x₀ j))
        exact Finset.single_le_sum (f := fun k : ι ↦ ∑ i : ι, |M i k|)
          (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (M i k)) (Finset.mem_univ j)
    _ = (∑ k : ι, ∑ i : ι, |M i k|) * l1Norm x₀ := by
        rw [← Finset.mul_sum, l1Norm_eq_sum_abs]

/-- On a nonempty patch set, the $\ell_1$ amplification envelope equals the maximum absolute column
sum $\max_j \sum_i |(e^{t A})_{ij}|$ (the $\ell_1 \to \ell_1$ operator norm of $e^{t A}$). -/
theorem l1AmplificationEnvelope_eq_sup_abs_colSum [Nonempty ι] (A : Matrix ι ι ℝ) (t : ℝ) :
    l1AmplificationEnvelope A t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : ι ↦ ∑ i : ι, |NormedSpace.exp (t • A) i j|) := by
  let M : Matrix ι ι ℝ := NormedSpace.exp (t • A)
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ ∑ i : ι, |M i j|)
  change l1AmplificationEnvelope A t = S
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  have hj₀_ne : (Pi.single j₀ (1 : ℝ) : ι → ℝ) ≠ 0 := fun h ↦ by
    have h1 := congrFun h j₀
    simp at h1
  have hne : {r : ℝ | ∃ x₀ : ι → ℝ, x₀ ≠ 0 ∧
      l1Norm (metapopSolution A x₀ t) / l1Norm x₀ = r}.Nonempty :=
    ⟨_, Pi.single j₀ 1, hj₀_ne, rfl⟩
  rw [l1AmplificationEnvelope_def]
  refine le_antisymm (csSup_le hne ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · rintro r ⟨x₀, hx₀, rfl⟩
    have hpos : 0 < l1Norm x₀ := l1Norm_pos_iff.mpr hx₀
    rw [div_le_iff₀ hpos, metapopSolution_def]
    calc l1Norm (M *ᵥ x₀)
      _ ≤ ∑ j : ι, (∑ i : ι, |M i j|) * |x₀ j| := l1Norm_mulVec_le_sum_abs_mul M x₀
      _ ≤ ∑ j : ι, S * |x₀ j| := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg (x₀ j))
          exact Finset.le_sup' (fun k : ι ↦ ∑ i : ι, |M i k|) (Finset.mem_univ j)
      _ = S * l1Norm x₀ := by rw [← Finset.mul_sum, l1Norm_eq_sum_abs]
  · have hj_ne : (Pi.single j (1 : ℝ) : ι → ℝ) ≠ 0 := fun h ↦ by
      have h1 := congrFun h j
      simp at h1
    refine le_csSup (bddAbove_l1AmplificationEnvelope_set A t) ⟨Pi.single j 1, hj_ne, ?_⟩
    rw [l1Norm_single_one, div_one, metapopSolution_def, l1Norm_eq_sum_abs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_single_one]
    rfl

/-- For a Metzler matrix `A` and $t \ge 0$ on a nonempty patch set, the $\ell_1$ amplification
envelope equals the maximum column sum $\max_j \sum_i (e^{t A})_{ij}$. -/
theorem l1AmplificationEnvelope_eq_sup_colSum [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.IsMetzler)
    {t : ℝ} (ht : 0 ≤ t) :
    l1AmplificationEnvelope A t =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : ι ↦ ∑ i : ι, NormedSpace.exp (t • A) i j) := by
  have hnn : (NormedSpace.exp (t • A)).IsEntrywiseNonneg :=
    (Matrix.isMetzler_iff_forall_exp_nonneg A).mp hA t ht
  rw [l1AmplificationEnvelope_eq_sup_abs_colSum]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact abs_of_nonneg (hnn i j)

/-- At $t = 0$ on a nonempty patch set, the amplification envelope equals `1`. -/
@[simp]
theorem l1AmplificationEnvelope_zero [Nonempty ι] (A : Matrix ι ι ℝ) :
    l1AmplificationEnvelope A 0 = 1 := by
  rw [l1AmplificationEnvelope_eq_sup_abs_colSum]
  simp only [zero_smul, NormedSpace.exp_zero]
  have hcol : ∀ j : ι, (∑ i : ι, |(1 : Matrix ι ι ℝ) i j|) = 1 := fun j ↦ by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Matrix.one_apply_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp [hcol]

/-- Maximum $\ell_1$ amplification $\rho_{\max} = \sup_{t \ge 0} \rho(t)$ over all forward times. -/
noncomputable def l1MaxAmplification (A : Matrix ι ι ℝ) : ℝ :=
  sSup (l1AmplificationEnvelope A '' Set.Ici 0)

/-- Definitional expansion of `l1MaxAmplification`. -/
theorem l1MaxAmplification_def (A : Matrix ι ι ℝ) :
    l1MaxAmplification A = sSup (l1AmplificationEnvelope A '' Set.Ici 0) :=
  rfl

end AmplificationEnvelope

/-! ### 4. Euclidean $\ell_2$ reactivity, attenuation, and symmetric part $H(A)$ -/

section L2TransientMeasures

/-- Symmetric (Hermitian) part $H(A) = \frac{1}{2}(A + A^T)$ of a real square matrix `A`. -/
noncomputable def symmPart {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Definitional expansion of `symmPart`. -/
theorem symmPart_def {ι : Type*} (A : Matrix ι ι ℝ) :
    symmPart A = (1 / 2 : ℝ) • (A + Aᵀ) :=
  rfl

/-- Entrywise formula for `symmPart`. -/
@[simp, grind =]
theorem symmPart_apply {ι : Type*} (A : Matrix ι ι ℝ) (i j : ι) :
    symmPart A i j = (1 / 2 : ℝ) * (A i j + A j i) := by
  simp [symmPart]

/-- The symmetric part $H(A)$ of any real square matrix is symmetric. -/
theorem isSymm_symmPart {ι : Type*} (A : Matrix ι ι ℝ) : (symmPart A).IsSymm := by
  ext i j
  simp [symmPart_apply, add_comm]

/-- The symmetric part $H(A)$ of any real square matrix is Hermitian. -/
theorem isHermitian_symmPart {ι : Type*} (A : Matrix ι ι ℝ) : (symmPart A).IsHermitian := by
  ext i j
  simp [symmPart_apply, add_comm]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Per-capita initial $\ell_2$ growth rate
$\frac{1}{\|x_0\|_2}\frac{d\|x(t)\|_2}{dt}\big|_{t = 0}$ for an initial state
`x₀ : EuclideanSpace ℝ ι`. -/
noncomputable def l2InitialGrowthRate (A : Matrix ι ι ℝ) (x₀ : EuclideanSpace ℝ ι) : ℝ :=
  deriv (fun t : ℝ ↦ ‖(NormedSpace.exp (t • A)).toEuclideanLin x₀‖) 0 / ‖x₀‖

/-- Definitional expansion of `l2InitialGrowthRate`. -/
theorem l2InitialGrowthRate_def (A : Matrix ι ι ℝ) (x₀ : EuclideanSpace ℝ ι) :
    l2InitialGrowthRate A x₀ =
      deriv (fun t : ℝ ↦ ‖(NormedSpace.exp (t • A)).toEuclideanLin x₀‖) 0 / ‖x₀‖ :=
  rfl

/-- Reactivity of $x' = A x$ in the Euclidean $\ell_2$ norm over nonzero initial vectors. -/
noncomputable def l2Reactivity (A : Matrix ι ι ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x₀ : EuclideanSpace ℝ ι, x₀ ≠ 0 ∧ l2InitialGrowthRate A x₀ = r}

/-- Definitional expansion of `l2Reactivity`. -/
theorem l2Reactivity_def (A : Matrix ι ι ℝ) :
    l2Reactivity A =
      sSup {r : ℝ | ∃ x₀ : EuclideanSpace ℝ ι, x₀ ≠ 0 ∧ l2InitialGrowthRate A x₀ = r} :=
  rfl

/-- Predicate asserting that $x' = A x$ is reactive in the $\ell_2$ norm (`0 < l2Reactivity A`). -/
def IsL2Reactive (A : Matrix ι ι ℝ) : Prop :=
  0 < l2Reactivity A

/-- Definitional expansion of `IsL2Reactive`. -/
theorem isL2Reactive_def (A : Matrix ι ι ℝ) :
    IsL2Reactive A = (0 < l2Reactivity A) :=
  rfl

/-- Equivalence characterization of `IsL2Reactive`. -/
@[simp, grind =]
theorem isL2Reactive_iff {A : Matrix ι ι ℝ} :
    IsL2Reactive A ↔ 0 < l2Reactivity A :=
  Iff.rfl

/-- Attenuation of $x' = A x$ in the Euclidean $\ell_2$ norm over nonzero initial vectors. -/
noncomputable def l2Attenuation (A : Matrix ι ι ℝ) : ℝ :=
  sInf {r : ℝ | ∃ x₀ : EuclideanSpace ℝ ι, x₀ ≠ 0 ∧ l2InitialGrowthRate A x₀ = r}

/-- Definitional expansion of `l2Attenuation`. -/
theorem l2Attenuation_def (A : Matrix ι ι ℝ) :
    l2Attenuation A =
      sInf {r : ℝ | ∃ x₀ : EuclideanSpace ℝ ι, x₀ ≠ 0 ∧ l2InitialGrowthRate A x₀ = r} :=
  rfl

/-- Predicate asserting that $x' = A x$ attenuates in the $\ell_2$ norm (`l2Attenuation A < 0`). -/
def AttenuatesL2 (A : Matrix ι ι ℝ) : Prop :=
  l2Attenuation A < 0

/-- Definitional expansion of `AttenuatesL2`. -/
theorem attenuatesL2_def (A : Matrix ι ι ℝ) :
    AttenuatesL2 A = (l2Attenuation A < 0) :=
  rfl

/-- Equivalence characterization of `AttenuatesL2`. -/
@[simp, grind =]
theorem attenuatesL2_iff {A : Matrix ι ι ℝ} :
    AttenuatesL2 A ↔ l2Attenuation A < 0 :=
  Iff.rfl

end L2TransientMeasures

/-! ### 5. Next-generation matrix and source-sink classification -/

section NextGeneration

/-- If `F` is entrywise nonnegative and `V` is a Z-matrix (nonpositive off-diagonal entries), then
$A = F - V$ is a Metzler matrix. -/
theorem isMetzler_sub_of_isEntrywiseNonneg_of_isZMatrix {ι : Type*} {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsZMatrix) :
    (F - V).IsMetzler := by
  intro i j hij
  simp only [Matrix.sub_apply]
  linarith [hF i j, hV.offDiag_nonpos hij]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `F` is entrywise nonnegative and `V` is a nonsingular M-matrix, then $A = F - V$ is a
Metzler matrix. -/
theorem isMetzler_sub_of_isEntrywiseNonneg_of_isNonsingularMMatrix {F V : Matrix ι ι ℝ}
    (hF : F.IsEntrywiseNonneg) (hV : V.IsNonsingularMMatrix) :
    (F - V).IsMetzler :=
  isMetzler_sub_of_isEntrywiseNonneg_of_isZMatrix hF hV.isZMatrix

/-- Next-generation matrix $K = F V^{-1}$ associated with the birth-transfer splitting
$A = F - V$. -/
noncomputable def nextGenMatrix (F V : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  F * V⁻¹

/-- Definitional expansion of `nextGenMatrix`. -/
theorem nextGenMatrix_def (F V : Matrix ι ι ℝ) :
    nextGenMatrix F V = F * V⁻¹ :=
  rfl

/-- When `F` is entrywise nonnegative and `V` is a nonsingular M-matrix, the next-generation matrix
`nextGenMatrix F V` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_nextGenMatrix {F V : Matrix ι ι ℝ} (hF : F.IsEntrywiseNonneg)
    (hV : V.IsNonsingularMMatrix) :
    (nextGenMatrix F V).IsEntrywiseNonneg :=
  hF.mul (fun i j ↦ hV.inv_nonneg i j)

/-- Basic reproduction number $\mathcal{R}_0 = \rho(F V^{-1})$, defined via the Perron root
(spectral radius) of `nextGenMatrix F V`. -/
noncomputable def basicReprodNumber (F V : Matrix ι ι ℝ) : ℝ :=
  (nextGenMatrix F V).perronRoot

/-- Definitional expansion of `basicReprodNumber`. -/
theorem basicReprodNumber_def (F V : Matrix ι ι ℝ) :
    basicReprodNumber F V = (nextGenMatrix F V).perronRoot :=
  rfl

/-- Expected lifetime offspring $R_j = \sum_i (F V^{-1})_{ij}$ produced across all patches by one
individual starting on patch `j`. -/
noncomputable def patchReprodNumber (F V : Matrix ι ι ℝ) (j : ι) : ℝ :=
  ∑ i : ι, nextGenMatrix F V i j

/-- Definitional expansion of `patchReprodNumber`. -/
theorem patchReprodNumber_def (F V : Matrix ι ι ℝ) (j : ι) :
    patchReprodNumber F V j = ∑ i : ι, nextGenMatrix F V i j :=
  rfl

/-- Patch `j` is classified as a **source** if its patch reproduction number satisfies $R_j > 1$. -/
def IsSourcePatch (F V : Matrix ι ι ℝ) (j : ι) : Prop :=
  1 < patchReprodNumber F V j

/-- Definitional expansion of `IsSourcePatch`. -/
theorem isSourcePatch_def (F V : Matrix ι ι ℝ) (j : ι) :
    IsSourcePatch F V j = (1 < patchReprodNumber F V j) :=
  rfl

/-- Equivalence characterization of `IsSourcePatch`. -/
@[simp, grind =]
theorem isSourcePatch_iff {F V : Matrix ι ι ℝ} {j : ι} :
    IsSourcePatch F V j ↔ 1 < patchReprodNumber F V j :=
  Iff.rfl

/-- Patch `j` is classified as a **sink** if its patch reproduction number satisfies $R_j < 1$. -/
def IsSinkPatch (F V : Matrix ι ι ℝ) (j : ι) : Prop :=
  patchReprodNumber F V j < 1

/-- Definitional expansion of `IsSinkPatch`. -/
theorem isSinkPatch_def (F V : Matrix ι ι ℝ) (j : ι) :
    IsSinkPatch F V j = (patchReprodNumber F V j < 1) :=
  rfl

/-- Equivalence characterization of `IsSinkPatch`. -/
@[simp, grind =]
theorem isSinkPatch_iff {F V : Matrix ι ι ℝ} {j : ι} :
    IsSinkPatch F V j ↔ patchReprodNumber F V j < 1 :=
  Iff.rfl

end NextGeneration

/-! ### 6. Stage-structured juvenile-adult operators and generalized reactivity -/

section StageStructure

/-- Block birth matrix $F = \begin{bmatrix} 0 & F_{12} \\ 0 & 0 \end{bmatrix}$ on juvenile-adult
state space `ι ⊕ ι`, where adults (`Sum.inr`) produce juveniles (`Sum.inl`). -/
def stageBirthMatrix {ι : Type*} (F₁₂ : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks 0 F₁₂ 0 0

/-- Definitional expansion of `stageBirthMatrix`. -/
theorem stageBirthMatrix_def {ι : Type*} (F₁₂ : Matrix ι ι ℝ) :
    stageBirthMatrix F₁₂ = Matrix.fromBlocks 0 F₁₂ 0 0 :=
  rfl

/-- Block transfer-and-mortality matrix
$V = \begin{bmatrix} V_{11} & 0 \\ V_{21} & V_{22} \end{bmatrix}$ on juvenile-adult state space
`ι ⊕ ι`. -/
def stageTransferMatrix {ι : Type*} (V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks V₁₁ 0 V₂₁ V₂₂

/-- Definitional expansion of `stageTransferMatrix`. -/
theorem stageTransferMatrix_def {ι : Type*} (V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) :
    stageTransferMatrix V₁₁ V₂₁ V₂₂ = Matrix.fromBlocks V₁₁ 0 V₂₁ V₂₂ :=
  rfl

/-- Stage-structured metapopulation generator $A = F - V$ on `ι ⊕ ι`. -/
def stageMatrix {ι : Type*} (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  stageBirthMatrix F₁₂ - stageTransferMatrix V₁₁ V₂₁ V₂₂

/-- Definitional expansion of `stageMatrix`. -/
theorem stageMatrix_def {ι : Type*} (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) :
    stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ = stageBirthMatrix F₁₂ - stageTransferMatrix V₁₁ V₂₁ V₂₂ :=
  rfl

/-- Explicit block decomposition of `stageMatrix`:
$\begin{bmatrix} -V_{11} & F_{12} \\ -V_{21} & -V_{22} \end{bmatrix}$. -/
theorem stageMatrix_eq_fromBlocks {ι : Type*} (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) :
    stageMatrix F₁₂ V₁₁ V₂₁ V₂₂ = Matrix.fromBlocks (-V₁₁) F₁₂ (-V₂₁) (-V₂₂) := by
  ext (i | i) (j | j) <;> simp [stageMatrix, stageBirthMatrix, stageTransferMatrix]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Unweighted $\ell_1$ initial population growth rate $\tilde{\lambda}_j$ when starting with one
adult on patch `j` ($x(0) = e_{\mathrm{inr}(j)}$). -/
noncomputable def stageUnweightedGrowthRate (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) (j : ι) : ℝ :=
  (∑ i : ι, deriv (fun t : ℝ ↦
      metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t (Sum.inl i)) 0) +
    (∑ i : ι, deriv (fun t : ℝ ↦
      metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t (Sum.inr i)) 0)

/-- Definitional expansion of `stageUnweightedGrowthRate`. -/
theorem stageUnweightedGrowthRate_def (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) (j : ι) :
    stageUnweightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j =
      (∑ i : ι, deriv (fun t : ℝ ↦
          metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t
            (Sum.inl i)) 0) +
        (∑ i : ι, deriv (fun t : ℝ ↦
          metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t
            (Sum.inr i)) 0) :=
  rfl

/-- Patch-specific juvenile survival-to-adulthood probability
$s_i = \sum_k (-V_{21} V_{11}^{-1})_{ki}$. -/
noncomputable def juvenileSurvivalProb (V₁₁ V₂₁ : Matrix ι ι ℝ) (i : ι) : ℝ :=
  ∑ k : ι, ((-V₂₁) * V₁₁⁻¹) k i

/-- Definitional expansion of `juvenileSurvivalProb`. -/
theorem juvenileSurvivalProb_def (V₁₁ V₂₁ : Matrix ι ι ℝ) (i : ι) :
    juvenileSurvivalProb V₁₁ V₂₁ i = ∑ k : ι, ((-V₂₁) * V₁₁⁻¹) k i :=
  rfl

/-- Patch-weighted $\ell_1$ initial population growth rate $\tilde{\lambda}_j^p$ when starting with
one adult on patch `j`, weighting juvenile growth on patch `i` by `juvenileSurvivalProb V₁₁ V₂₁ i`
and adult growth by `1`. -/
noncomputable def stagePatchWeightedGrowthRate (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) (j : ι) : ℝ :=
  (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * deriv (fun t : ℝ ↦
      metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t (Sum.inl i)) 0) +
    (∑ i : ι, deriv (fun t : ℝ ↦
      metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t (Sum.inr i)) 0)

/-- Definitional expansion of `stagePatchWeightedGrowthRate`. -/
theorem stagePatchWeightedGrowthRate_def (F₁₂ V₁₁ V₂₁ V₂₂ : Matrix ι ι ℝ) (j : ι) :
    stagePatchWeightedGrowthRate F₁₂ V₁₁ V₂₁ V₂₂ j =
      (∑ i : ι, juvenileSurvivalProb V₁₁ V₂₁ i * deriv (fun t : ℝ ↦
          metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t
            (Sum.inl i)) 0) +
        (∑ i : ι, deriv (fun t : ℝ ↦
          metapopSolution (stageMatrix F₁₂ V₁₁ V₂₁ V₂₂) (Pi.single (Sum.inr j) 1) t
            (Sum.inr i)) 0) :=
  rfl

/-- Block diagonal scaling matrix $C = \begin{bmatrix} S & 0 \\ 0 & I \end{bmatrix}$ on `ι ⊕ ι`
with $S = \mathrm{diag}(s_i)$. -/
noncomputable def stageScalingMatrix (V₁₁ V₂₁ : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.diagonal (juvenileSurvivalProb V₁₁ V₂₁)) 0 0 1

/-- Definitional expansion of `stageScalingMatrix`. -/
theorem stageScalingMatrix_def (V₁₁ V₂₁ : Matrix ι ι ℝ) :
    stageScalingMatrix V₁₁ V₂₁ =
      Matrix.fromBlocks (Matrix.diagonal (juvenileSurvivalProb V₁₁ V₂₁)) 0 0 1 :=
  rfl

/-- Generalized reactivity ($g$-reactivity) in the $\ell_1$ norm for linear output $y(t) = C x(t)$
over nonnegative initial states $x_0 \ge 0$ with $C x_0 \ne 0$. -/
noncomputable def gReactivityL1 {κ : Type*} [Fintype κ] (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) ∧ C *ᵥ x₀ ≠ 0 ∧
    derivWithin (fun t : ℝ ↦ l1Norm (C *ᵥ metapopSolution A x₀ t)) (Set.Ici 0) 0 /
      l1Norm (C *ᵥ x₀) = r}

/-- Definitional expansion of `gReactivityL1`. -/
theorem gReactivityL1_def {κ : Type*} [Fintype κ] (A : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) :
    gReactivityL1 A C =
      sSup {r : ℝ | ∃ x₀ : ι → ℝ, (∀ j, 0 ≤ x₀ j) ∧ C *ᵥ x₀ ≠ 0 ∧
        derivWithin (fun t : ℝ ↦ l1Norm (C *ᵥ metapopSolution A x₀ t)) (Set.Ici 0) 0 /
          l1Norm (C *ᵥ x₀) = r} :=
  rfl

end StageStructure

end Papers.arxiv_2103_09747
