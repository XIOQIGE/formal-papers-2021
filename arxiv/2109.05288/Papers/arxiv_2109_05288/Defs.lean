module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cocconi, Guillaume Salbreux, Gunnar
   Pruessner, "Scaling of Entropy Production under Coarse Graining in Active Disordered Media",
   arXiv:2109.05288 (v2), https://arxiv.org/abs/2109.05288, DOI:
   https://doi.org/10.1103/PhysRevE.105.L042601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.MarkovEntropyProduction
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions for Disordered Driven-Diffusion Entropy Production Scaling

Shared mathematical definitions and basic API lemmas for the formalization of Cocconi, Salbreux,
and Pruessner, *"Scaling of Entropy Production under Coarse Graining in Active Disordered Media"*,
`arXiv:2109.05288v2` (2021), DOI `10.1103/PhysRevE.105.L042601`.

## Main declarations

* `mesoEntropyPerState`, `mesoEntropyPerStateAsymp`: entropy production rate per mesostate and its
  large-block interface-variance approximation.
* `ringJumpRate`, `derridaR`, `derridaCurrent`, `derridaSteadyState`, `derridaSteadyMeasure`,
  `ringCycle`, `ringBlockPartition`, `ringDiscreteDeriv`, `ringDiscreteLaplacian`,
  `ringBondCurrent`, `ringSymmLocalCurrent`: 1D periodic ring Markov model, Derrida's exact
  steady state and current, block coarse-graining, and discrete calculus operators.
* `latticeDiscreteDeriv`, `latticeDiscreteLaplacian`, `latticeJumpRate`, `latticeBlockPartition`:
  $d$-dimensional periodic hypercubic lattice operators and nearest-neighbor jump kernel.
* `continuumCurrentSpectralTensor`, `interfaceSpectralDensityCoeff`, `interfaceSpectralDensity`,
  `regularizedInterfaceCorrIntegral`, `regularizedInterfaceCorrExact`,
  `regularizedInterfaceCorrD2Exact`, `torquatoBallOverlap`, `torquatoLinearCoeff`,
  `interfaceFluxVariance`: continuum spectral density tensor, UV-regularized interface correlation
  functions, $(d - 1)$-ball Torquato overlap fraction, and integrated interface current variance.

## Source correspondence

* `main.tex:244-298` (`eq:master_eq`, `eq:si_def`, `eq:def_smeso`, `eq:curr_meso`, `eq:si_meso`,
  `eq:affinity_definition`, `eq:perturb_rates`): general framework and perturbed lattice rates.
* `main.tex:310-360`, `supp.tex:253-280` (`eq:derrida_v`, `eq:st_st_flux1d`, `eq:st_st_etrprd1d`,
  `eq:hurst_scaling`): 1D ring model, Derrida solution, and block coarse-graining.
* `main.tex:365-445` (`eq:conv_ft`–`eq:main_res`), Appendices A–C (`supp.tex`): higher-dimensional
  spectral density, regularized correlation functions, Torquato overlap, and scaling laws.

## Formalization Notes

Formalization notes and source repairs for `arXiv:2109.05288v2` are documented in
`README.md#formalization-notes` and proved across the companion modules.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2109_05288

/-! ### 1. Coarse-grained entropy production per mesostate -/

section CoarseGraining

/-- Effective mesoscopic entropy production per mesostate
$\dot{s}_i^{(\mathrm{meso})} = \dot{S}_i^{(\mathrm{meso})} / N^{(\mathrm{meso})}$. -/
def mesoEntropyPerState {S M : Type*} [Fintype S] [Fintype M] [MeasurableSpace S]
    (μ : Measure S) (q : S → S → ℝ) (p : S → M) : ℝ :=
  coarseGrainedEntropyProduction μ q p / (Fintype.card M : ℝ)

/-- Definitional expansion of `mesoEntropyPerState`. -/
theorem mesoEntropyPerState_def {S M : Type*} [Fintype S] [Fintype M] [MeasurableSpace S]
    (μ : Measure S) (q : S → S → ℝ) (p : S → M) :
    mesoEntropyPerState μ q p = coarseGrainedEntropyProduction μ q p / (Fintype.card M : ℝ) := by
  rfl

/-- Pointwise evaluation of `mesoEntropyPerState`. -/
@[simp, grind =] theorem mesoEntropyPerState_apply {S M : Type*} [Fintype S] [Fintype M]
    [MeasurableSpace S] (μ : Measure S) (q : S → S → ℝ) (p : S → M) :
    mesoEntropyPerState μ q p = coarseGrainedEntropyProduction μ q p / (Fintype.card M : ℝ) := by
  rfl

/-- Nonnegativity of `mesoEntropyPerState` when off-diagonal jump rates are nonnegative. -/
theorem mesoEntropyPerState_nonneg {S M : Type*} [Fintype S] [Fintype M] [MeasurableSpace S]
    (μ : Measure S) {q : S → S → ℝ} (hq : HasNonnegOffDiag q) (p : S → M) :
    0 ≤ mesoEntropyPerState μ q p := by
  rw [mesoEntropyPerState_apply]
  exact div_nonneg (coarseGrainedEntropyProduction_nonneg μ hq p) (Nat.cast_nonneg _)

/-- Large-block asymptotic formula $(d N^d / (h L^{d-1})) \sigma_J^2(L)$ for the mean
mesoscopic entropy production per mesostate on a $d$-dimensional hypercubic lattice. -/
def mesoEntropyPerStateAsymp (d N : ℕ) (h L varJ : ℝ) : ℝ :=
  (d : ℝ) * (N : ℝ) ^ d / (h * L ^ (d - 1)) * varJ

/-- Definitional expansion of `mesoEntropyPerStateAsymp`. -/
theorem mesoEntropyPerStateAsymp_def (d N : ℕ) (h L varJ : ℝ) :
    mesoEntropyPerStateAsymp d N h L varJ =
      (d : ℝ) * (N : ℝ) ^ d / (h * L ^ (d - 1)) * varJ := by
  rfl

/-- Pointwise evaluation of `mesoEntropyPerStateAsymp`. -/
@[simp, grind =] theorem mesoEntropyPerStateAsymp_apply (d N : ℕ) (h L varJ : ℝ) :
    mesoEntropyPerStateAsymp d N h L varJ =
      (d : ℝ) * (N : ℝ) ^ d / (h * L ^ (d - 1)) * varJ := by
  rfl

end CoarseGraining

/-! ### 2. One-dimensional periodic ring Markov model and Derrida formulas -/

section Ring1D

/-- Nearest-neighbor continuous-time Markov jump rate kernel on the periodic ring `ZMod N`,
with clockwise hopping rates `wFwd n` (`n ↦ n + 1`) and counter-clockwise hopping rates
`wBwd n` (`n + 1 ↦ n`). Diagonal entries are set so rows sum to zero. -/
def ringJumpRate {N : ℕ} (wFwd wBwd : ZMod N → ℝ) (x y : ZMod N) : ℝ :=
  if x = y then -(wFwd x + wBwd (x - 1))
  else (if y = x + 1 then wFwd x else 0) + (if x = y + 1 then wBwd y else 0)

/-- Definitional expansion of `ringJumpRate`. -/
theorem ringJumpRate_def {N : ℕ} (wFwd wBwd : ZMod N → ℝ) (x y : ZMod N) :
    ringJumpRate wFwd wBwd x y =
      if x = y then -(wFwd x + wBwd (x - 1))
      else (if y = x + 1 then wFwd x else 0) + (if x = y + 1 then wBwd y else 0) := by
  rfl

/-- Pointwise evaluation of `ringJumpRate`. -/
@[simp, grind =] theorem ringJumpRate_apply {N : ℕ} (wFwd wBwd : ZMod N → ℝ)
    (x y : ZMod N) :
    ringJumpRate wFwd wBwd x y =
      if x = y then -(wFwd x + wBwd (x - 1))
      else (if y = x + 1 then wFwd x else 0) + (if x = y + 1 then wBwd y else 0) := by
  rfl

/-- `ringJumpRate` has nonnegative off-diagonal entries whenever `wFwd` and `wBwd` are
nonnegative. -/
theorem ringJumpRate_hasNonnegOffDiag {N : ℕ} {wFwd wBwd : ZMod N → ℝ}
    (hf : ∀ n, 0 ≤ wFwd n) (hb : ∀ n, 0 ≤ wBwd n) :
    HasNonnegOffDiag (ringJumpRate wFwd wBwd) := by
  intro x y hxy
  rw [ringJumpRate_apply, ite_eq_right_iff.mpr (fun h ↦ False.elim (hxy h))]
  refine add_nonneg ?_ ?_
  · split_ifs <;> [exact hf x; exact le_rfl]
  · split_ifs <;> [exact hb y; exact le_rfl]

/-- Derrida's unnormalized steady-state weight $r_n$ on a periodic $N$-site ring with forward
rates `wFwd` and backward rates `wBwd`. -/
def derridaR {N : ℕ} (wFwd wBwd : ZMod N → ℝ) (n : ZMod N) : ℝ :=
  (wFwd n)⁻¹ *
    (1 + ∑ ℓ ∈ Finset.Ico 1 N,
      ∏ j ∈ Finset.Ico 1 (ℓ + 1), wBwd (n + (j : ZMod N) - 1) / wFwd (n + (j : ZMod N)))

/-- Definitional expansion of `derridaR`. -/
theorem derridaR_def {N : ℕ} (wFwd wBwd : ZMod N → ℝ) (n : ZMod N) :
    derridaR wFwd wBwd n =
      (wFwd n)⁻¹ *
        (1 + ∑ ℓ ∈ Finset.Ico 1 N,
          ∏ j ∈ Finset.Ico 1 (ℓ + 1),
            wBwd (n + (j : ZMod N) - 1) / wFwd (n + (j : ZMod N))) := by
  rfl

/-- Pointwise evaluation of `derridaR`. -/
@[simp, grind =] theorem derridaR_apply {N : ℕ} (wFwd wBwd : ZMod N → ℝ) (n : ZMod N) :
    derridaR wFwd wBwd n =
      (wFwd n)⁻¹ *
        (1 + ∑ ℓ ∈ Finset.Ico 1 N,
          ∏ j ∈ Finset.Ico 1 (ℓ + 1),
            wBwd (n + (j : ZMod N) - 1) / wFwd (n + (j : ZMod N))) := by
  rfl

/-- Repaired Derrida steady-state net probability current $J$ on a periodic $N$-site ring,
using the full-ring product over all edges `m : ZMod N`. -/
def derridaCurrent {N : ℕ} [NeZero N] (wFwd wBwd : ZMod N → ℝ) : ℝ :=
  (1 - ∏ m : ZMod N, wBwd m / wFwd m) / ∑ n : ZMod N, derridaR wFwd wBwd n

/-- Definitional expansion of `derridaCurrent`. -/
theorem derridaCurrent_def {N : ℕ} [NeZero N] (wFwd wBwd : ZMod N → ℝ) :
    derridaCurrent wFwd wBwd =
      (1 - ∏ m : ZMod N, wBwd m / wFwd m) / ∑ n : ZMod N, derridaR wFwd wBwd n := by
  rfl

/-- Derrida steady-state probability mass function $\pi_n = r_n / \sum_k r_k$ on `ZMod N`. -/
def derridaSteadyState {N : ℕ} [NeZero N] (wFwd wBwd : ZMod N → ℝ) (n : ZMod N) : ℝ :=
  derridaR wFwd wBwd n / ∑ k : ZMod N, derridaR wFwd wBwd k

/-- Definitional expansion of `derridaSteadyState`. -/
theorem derridaSteadyState_def {N : ℕ} [NeZero N] (wFwd wBwd : ZMod N → ℝ) (n : ZMod N) :
    derridaSteadyState wFwd wBwd n =
      derridaR wFwd wBwd n / ∑ k : ZMod N, derridaR wFwd wBwd k := by
  rfl

/-- Pointwise evaluation of `derridaSteadyState`. -/
@[simp, grind =] theorem derridaSteadyState_apply {N : ℕ} [NeZero N] (wFwd wBwd : ZMod N → ℝ)
    (n : ZMod N) :
    derridaSteadyState wFwd wBwd n =
      derridaR wFwd wBwd n / ∑ k : ZMod N, derridaR wFwd wBwd k := by
  rfl

/-- Derrida steady-state probability measure on `ZMod N`. -/
def derridaSteadyMeasure {N : ℕ} [NeZero N] (wFwd wBwd : ZMod N → ℝ) : Measure (ZMod N) :=
  Measure.sum fun n : ZMod N ↦ ENNReal.ofReal (derridaSteadyState wFwd wBwd n) • Measure.dirac n

/-- Definitional expansion of `derridaSteadyMeasure`. -/
theorem derridaSteadyMeasure_def {N : ℕ} [NeZero N] (wFwd wBwd : ZMod N → ℝ) :
    derridaSteadyMeasure wFwd wBwd =
      Measure.sum fun n : ZMod N ↦
        ENNReal.ofReal (derridaSteadyState wFwd wBwd n) • Measure.dirac n := by
  rfl

/-- Fundamental forward-backward ring cycle `[0, 1, ..., N - 1]` on `ZMod N`. -/
def ringCycle (N : ℕ) : List (ZMod N) :=
  (List.range N).map fun k : ℕ ↦ (k : ZMod N)

/-- Definitional expansion of `ringCycle`. -/
theorem ringCycle_def (N : ℕ) :
    ringCycle N = (List.range N).map fun k : ℕ ↦ (k : ZMod N) := by
  rfl

/-- Block coarse-graining map partitioning `ZMod N` into `K` contiguous blocks of size `L`
(`n ↦ ⌊n.val / L⌋ mod K`). -/
def ringBlockPartition (N L K : ℕ) (n : ZMod N) : ZMod K :=
  ((n.val / L : ℕ) : ZMod K)

/-- Definitional expansion of `ringBlockPartition`. -/
theorem ringBlockPartition_def (N L K : ℕ) (n : ZMod N) :
    ringBlockPartition N L K n = ((n.val / L : ℕ) : ZMod K) := by
  rfl

/-- Pointwise evaluation of `ringBlockPartition`. -/
@[simp, grind =] theorem ringBlockPartition_apply (N L K : ℕ) (n : ZMod N) :
    ringBlockPartition N L K n = ((n.val / L : ℕ) : ZMod K) := by
  rfl

/-- Centered discrete first derivative $\partial_d \phi_i = \frac{1}{2}(\phi_{i+1} - \phi_{i-1})$
on the periodic ring `ZMod N`. -/
def ringDiscreteDeriv {N : ℕ} (f : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (f (i + 1) - f (i - 1)) / 2

/-- Definitional expansion of `ringDiscreteDeriv`. -/
theorem ringDiscreteDeriv_def {N : ℕ} (f : ZMod N → ℝ) (i : ZMod N) :
    ringDiscreteDeriv f i = (f (i + 1) - f (i - 1)) / 2 := by
  rfl

/-- Pointwise evaluation of `ringDiscreteDeriv`. -/
@[simp, grind =] theorem ringDiscreteDeriv_apply {N : ℕ} (f : ZMod N → ℝ) (i : ZMod N) :
    ringDiscreteDeriv f i = (f (i + 1) - f (i - 1)) / 2 := by
  rfl

/-- Discrete Laplacian $\partial_d^2 \phi_i = \phi_{i+1} - 2 \phi_i + \phi_{i-1}$ on `ZMod N`. -/
def ringDiscreteLaplacian {N : ℕ} (f : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  f (i + 1) - 2 * f i + f (i - 1)

/-- Definitional expansion of `ringDiscreteLaplacian`. -/
theorem ringDiscreteLaplacian_def {N : ℕ} (f : ZMod N → ℝ) (i : ZMod N) :
    ringDiscreteLaplacian f i = f (i + 1) - 2 * f i + f (i - 1) := by
  rfl

/-- Pointwise evaluation of `ringDiscreteLaplacian`. -/
@[simp, grind =] theorem ringDiscreteLaplacian_apply {N : ℕ} (f : ZMod N → ℝ) (i : ZMod N) :
    ringDiscreteLaplacian f i = f (i + 1) - 2 * f i + f (i - 1) := by
  rfl

/-- Directed bond net probability current $J_{i,i+1} = w_{i,i+1} \phi_i - w_{i+1,i} \phi_{i+1}$
on `ZMod N`. -/
def ringBondCurrent {N : ℕ} (wFwd wBwd φ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  wFwd i * φ i - wBwd i * φ (i + 1)

/-- Definitional expansion of `ringBondCurrent`. -/
theorem ringBondCurrent_def {N : ℕ} (wFwd wBwd φ : ZMod N → ℝ) (i : ZMod N) :
    ringBondCurrent wFwd wBwd φ i = wFwd i * φ i - wBwd i * φ (i + 1) := by
  rfl

/-- Pointwise evaluation of `ringBondCurrent`. -/
@[simp, grind =] theorem ringBondCurrent_apply {N : ℕ} (wFwd wBwd φ : ZMod N → ℝ) (i : ZMod N) :
    ringBondCurrent wFwd wBwd φ i = wFwd i * φ i - wBwd i * φ (i + 1) := by
  rfl

/-- Symmetrized local average current $J_i = \frac{1}{2}(J_{i,i+1} + J_{i-1,i})$ under the
antisymmetric rate perturbation `wFwd i = h + ζ i`, `wBwd i = h - ζ (i + 1)`. -/
def ringSymmLocalCurrent {N : ℕ} (h : ℝ) (ζ φ : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  (1 / 2 : ℝ) *
    (h * (φ (i - 1) - φ (i + 1)) +
      ζ (i - 1) * φ (i - 1) + ζ (i + 1) * φ (i + 1) + 2 * ζ i * φ i)

/-- Definitional expansion of `ringSymmLocalCurrent`. -/
theorem ringSymmLocalCurrent_def {N : ℕ} (h : ℝ) (ζ φ : ZMod N → ℝ) (i : ZMod N) :
    ringSymmLocalCurrent h ζ φ i =
      (1 / 2 : ℝ) *
        (h * (φ (i - 1) - φ (i + 1)) +
          ζ (i - 1) * φ (i - 1) + ζ (i + 1) * φ (i + 1) + 2 * ζ i * φ i) := by
  rfl

/-- Pointwise evaluation of `ringSymmLocalCurrent`. -/
@[simp, grind =] theorem ringSymmLocalCurrent_apply {N : ℕ} (h : ℝ) (ζ φ : ZMod N → ℝ)
    (i : ZMod N) :
    ringSymmLocalCurrent h ζ φ i =
      (1 / 2 : ℝ) *
        (h * (φ (i - 1) - φ (i + 1)) +
          ζ (i - 1) * φ (i - 1) + ζ (i + 1) * φ (i + 1) + 2 * ζ i * φ i) := by
  rfl

end Ring1D

/-! ### 3. Higher-dimensional lattice, continuum spectral tensor, and Torquato overlap -/

section HigherDim

/-- Centered discrete partial derivative along coordinate axis `a : Fin d` on the periodic
hypercubic lattice `Fin d → ZMod N`. -/
def latticeDiscreteDeriv {d N : ℕ} (a : Fin d) (f : (Fin d → ZMod N) → ℝ)
    (x : Fin d → ZMod N) : ℝ :=
  (f (x + Pi.single a 1) - f (x - Pi.single a 1)) / 2

/-- Definitional expansion of `latticeDiscreteDeriv`. -/
theorem latticeDiscreteDeriv_def {d N : ℕ} (a : Fin d) (f : (Fin d → ZMod N) → ℝ)
    (x : Fin d → ZMod N) :
    latticeDiscreteDeriv a f x = (f (x + Pi.single a 1) - f (x - Pi.single a 1)) / 2 := by
  rfl

/-- Pointwise evaluation of `latticeDiscreteDeriv`. -/
@[simp, grind =] theorem latticeDiscreteDeriv_apply {d N : ℕ} (a : Fin d)
    (f : (Fin d → ZMod N) → ℝ) (x : Fin d → ZMod N) :
    latticeDiscreteDeriv a f x = (f (x + Pi.single a 1) - f (x - Pi.single a 1)) / 2 := by
  rfl

/-- Discrete Laplacian $\Delta_d f(x) = \sum_{a} (f(x + e_a) - 2 f(x) + f(x - e_a))$ on the
periodic hypercubic lattice `Fin d → ZMod N`. -/
def latticeDiscreteLaplacian {d N : ℕ} (f : (Fin d → ZMod N) → ℝ) (x : Fin d → ZMod N) : ℝ :=
  ∑ a : Fin d, (f (x + Pi.single a 1) - 2 * f x + f (x - Pi.single a 1))

/-- Definitional expansion of `latticeDiscreteLaplacian`. -/
theorem latticeDiscreteLaplacian_def {d N : ℕ} (f : (Fin d → ZMod N) → ℝ) (x : Fin d → ZMod N) :
    latticeDiscreteLaplacian f x =
      ∑ a : Fin d, (f (x + Pi.single a 1) - 2 * f x + f (x - Pi.single a 1)) := by
  rfl

/-- Pointwise evaluation of `latticeDiscreteLaplacian`. -/
@[simp, grind =] theorem latticeDiscreteLaplacian_apply {d N : ℕ} (f : (Fin d → ZMod N) → ℝ)
    (x : Fin d → ZMod N) :
    latticeDiscreteLaplacian f x =
      ∑ a : Fin d, (f (x + Pi.single a 1) - 2 * f x + f (x - Pi.single a 1)) := by
  rfl

/-- Nearest-neighbor continuous-time Markov jump rate kernel on the $d$-dimensional periodic
hypercubic lattice `Fin d → ZMod N`, with forward perturbation `ζFwd x a` along `+e_a` and
backward perturbation `ζBwd y a` from `y + e_a` to `y`. -/
def latticeJumpRate {d N : ℕ} (h : ℝ)
    (ζFwd ζBwd : (Fin d → ZMod N) → Fin d → ℝ) (x y : Fin d → ZMod N) : ℝ :=
  if x = y then
    -∑ a : Fin d, ((h + ζFwd x a) + (h + ζBwd (x - Pi.single a 1) a))
  else
    ∑ a : Fin d,
      ((if y = x + Pi.single a 1 then h + ζFwd x a else 0) +
       (if x = y + Pi.single a 1 then h + ζBwd y a else 0))

/-- Definitional expansion of `latticeJumpRate`. -/
theorem latticeJumpRate_def {d N : ℕ} (h : ℝ)
    (ζFwd ζBwd : (Fin d → ZMod N) → Fin d → ℝ) (x y : Fin d → ZMod N) :
    latticeJumpRate h ζFwd ζBwd x y =
      if x = y then
        -∑ a : Fin d, ((h + ζFwd x a) + (h + ζBwd (x - Pi.single a 1) a))
      else
        ∑ a : Fin d,
          ((if y = x + Pi.single a 1 then h + ζFwd x a else 0) +
           (if x = y + Pi.single a 1 then h + ζBwd y a else 0)) := by
  rfl

/-- Pointwise evaluation of `latticeJumpRate`. -/
@[simp, grind =] theorem latticeJumpRate_apply {d N : ℕ} (h : ℝ)
    (ζFwd ζBwd : (Fin d → ZMod N) → Fin d → ℝ) (x y : Fin d → ZMod N) :
    latticeJumpRate h ζFwd ζBwd x y =
      if x = y then
        -∑ a : Fin d, ((h + ζFwd x a) + (h + ζBwd (x - Pi.single a 1) a))
      else
        ∑ a : Fin d,
          ((if y = x + Pi.single a 1 then h + ζFwd x a else 0) +
           (if x = y + Pi.single a 1 then h + ζBwd y a else 0)) := by
  rfl

/-- `latticeJumpRate` has nonnegative off-diagonal entries whenever all perturbed hopping rates
`h + ζFwd x a` and `h + ζBwd y a` are nonnegative. -/
theorem latticeJumpRate_hasNonnegOffDiag {d N : ℕ} {h : ℝ}
    {ζFwd ζBwd : (Fin d → ZMod N) → Fin d → ℝ}
    (hf : ∀ x a, 0 ≤ h + ζFwd x a) (hb : ∀ y a, 0 ≤ h + ζBwd y a) :
    HasNonnegOffDiag (latticeJumpRate h ζFwd ζBwd) := by
  intro x y hxy
  rw [latticeJumpRate_apply, ite_eq_right_iff.mpr (fun h' ↦ False.elim (hxy h'))]
  refine Finset.sum_nonneg fun a _ ↦ add_nonneg ?_ ?_
  · split_ifs <;> [exact hf x a; exact le_rfl]
  · split_ifs <;> [exact hb y a; exact le_rfl]

/-- Block coarse-graining map partitioning `Fin d → ZMod N` into `(Fin d → ZMod K)` blocks of
linear size `L`. -/
def latticeBlockPartition (d N L K : ℕ) (x : Fin d → ZMod N) : Fin d → ZMod K :=
  fun a ↦ ((x a).val / L : ℕ)

/-- Definitional expansion of `latticeBlockPartition`. -/
theorem latticeBlockPartition_def (d N L K : ℕ) (x : Fin d → ZMod N) :
    latticeBlockPartition d N L K x = fun a ↦ (((x a).val / L : ℕ) : ZMod K) := by
  rfl

/-- Pointwise evaluation of `latticeBlockPartition`. -/
@[simp, grind =] theorem latticeBlockPartition_apply (d N L K : ℕ) (x : Fin d → ZMod N)
    (a : Fin d) :
    latticeBlockPartition d N L K x a = (((x a).val / L : ℕ) : ZMod K) := by
  rfl

/-- Tree-level continuum current spectral density tensor
$(4 \tilde{\lambda} / V)(\delta_{ab} - k_a k_b / |\mathbf{k}|^2) |\mathbf{k}|^{-\eta}$
for nonzero wavevector `k : EuclideanSpace ℝ (Fin d)`. -/
def continuumCurrentSpectralTensor {d : ℕ} (lam V η : ℝ) (k : EuclideanSpace ℝ (Fin d))
    (a b : Fin d) : ℝ :=
  if k = 0 then 0
  else (4 * lam / V) * ((if a = b then (1 : ℝ) else 0) - k a * k b / ‖k‖ ^ 2) * ‖k‖ ^ (-η)

/-- Definitional expansion of `continuumCurrentSpectralTensor`. -/
theorem continuumCurrentSpectralTensor_def {d : ℕ} (lam V η : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    continuumCurrentSpectralTensor lam V η k a b =
      if k = 0 then 0
      else (4 * lam / V) * ((if a = b then (1 : ℝ) else 0) - k a * k b / ‖k‖ ^ 2) *
        ‖k‖ ^ (-η) := by
  rfl

/-- Pointwise evaluation of `continuumCurrentSpectralTensor`. -/
@[simp, grind =] theorem continuumCurrentSpectralTensor_apply {d : ℕ} (lam V η : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    continuumCurrentSpectralTensor lam V η k a b =
      if k = 0 then 0
      else (4 * lam / V) * ((if a = b then (1 : ℝ) else 0) - k a * k b / ‖k‖ ^ 2) *
        ‖k‖ ^ (-η) := by
  rfl

/-- Numerical prefactor of the reduced $(d - 1)$-dimensional interface current spectral density
after integrating out the normal wavevector component $k_x$. -/
def interfaceSpectralDensityCoeff (lam V η : ℝ) : ℝ :=
  2 * lam * Real.Gamma ((1 + η) / 2) / (V ^ 2 * √Real.pi * Real.Gamma (1 + η / 2))

/-- Definitional expansion of `interfaceSpectralDensityCoeff`. -/
theorem interfaceSpectralDensityCoeff_def (lam V η : ℝ) :
    interfaceSpectralDensityCoeff lam V η =
      2 * lam * Real.Gamma ((1 + η) / 2) / (V ^ 2 * √Real.pi * Real.Gamma (1 + η / 2)) := by
  rfl

/-- Reduced spectral density of the normal interface current in $(d - 1)$-dimensional wavevector
space `EuclideanSpace ℝ (Fin m)` (`m = d - 1`), proportional to `‖kTilde‖ ^ (1 - η)`. -/
def interfaceSpectralDensity {m : ℕ} (lam V η : ℝ) (kTilde : EuclideanSpace ℝ (Fin m)) : ℝ :=
  interfaceSpectralDensityCoeff lam V η * ‖kTilde‖ ^ (1 - η)

/-- Definitional expansion of `interfaceSpectralDensity`. -/
theorem interfaceSpectralDensity_def {m : ℕ} (lam V η : ℝ)
    (kTilde : EuclideanSpace ℝ (Fin m)) :
    interfaceSpectralDensity lam V η kTilde =
      interfaceSpectralDensityCoeff lam V η * ‖kTilde‖ ^ (1 - η) := by
  rfl

/-- Pointwise evaluation of `interfaceSpectralDensity`. -/
@[simp, grind =] theorem interfaceSpectralDensity_apply {m : ℕ} (lam V η : ℝ)
    (kTilde : EuclideanSpace ℝ (Fin m)) :
    interfaceSpectralDensity lam V η kTilde =
      interfaceSpectralDensityCoeff lam V η * ‖kTilde‖ ^ (1 - η) := by
  rfl

/-- UV-regularized interface current correlation function $C_{xx}^R(0, \tilde{\mathbf{r}}; \beta)$
defined as the Fourier integral over `EuclideanSpace ℝ (Fin m)` (`m = d - 1`) with exponential
soft cutoff `exp (-β ‖kTilde‖)`. -/
def regularizedInterfaceCorrIntegral {m : ℕ} (lam V η β : ℝ)
    (rTilde : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (2 * Real.pi) ^ (-(m : ℝ)) *
    (∫ kTilde : EuclideanSpace ℝ (Fin m),
      Complex.exp (Complex.I * (inner ℝ kTilde rTilde : ℂ)) *
        ((interfaceSpectralDensity lam V η kTilde * Real.exp (-β * ‖kTilde‖) : ℝ) : ℂ)).re

/-- Definitional expansion of `regularizedInterfaceCorrIntegral`. -/
theorem regularizedInterfaceCorrIntegral_def {m : ℕ} (lam V η β : ℝ)
    (rTilde : EuclideanSpace ℝ (Fin m)) :
    regularizedInterfaceCorrIntegral lam V η β rTilde =
      (2 * Real.pi) ^ (-(m : ℝ)) *
        (∫ kTilde : EuclideanSpace ℝ (Fin m),
          Complex.exp (Complex.I * (inner ℝ kTilde rTilde : ℂ)) *
            ((interfaceSpectralDensity lam V η kTilde *
              Real.exp (-β * ‖kTilde‖) : ℝ) : ℂ)).re := by
  rfl

/-- Exact closed-form evaluation of the UV-regularized interface current correlation function in
lattice dimension `d ≥ 2` using the Pfaff-extended Gauss hypergeometric function. -/
def regularizedInterfaceCorrExact (d : ℕ) (lam V η β rNorm : ℝ) : ℝ :=
  interfaceSpectralDensityCoeff lam V η *
    (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
    (2 * Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)) *
    Real.Gamma ((d : ℝ) - η) * β ^ (η - (d : ℝ)) *
    Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
      (((d : ℝ) - 1) / 2) (-(rNorm ^ 2 / β ^ 2))

/-- Definitional expansion of `regularizedInterfaceCorrExact`. -/
theorem regularizedInterfaceCorrExact_def (d : ℕ) (lam V η β rNorm : ℝ) :
    regularizedInterfaceCorrExact d lam V η β rNorm =
      interfaceSpectralDensityCoeff lam V η *
        (2 * Real.pi) ^ (-((d - 1 : ℕ) : ℝ)) *
        (2 * Real.pi ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d - 1 : ℕ) : ℝ) / 2)) *
        Real.Gamma ((d : ℝ) - η) * β ^ (η - (d : ℝ)) *
        Real.ordinaryHypergeometricPfaff (((d : ℝ) - η) / 2) (((d : ℝ) - η + 1) / 2)
          (((d : ℝ) - 1) / 2) (-(rNorm ^ 2 / β ^ 2)) := by
  rfl

/-- Exact closed-form evaluation of the UV-regularized interface current correlation function
at `d = 2` (1D interface). -/
def regularizedInterfaceCorrD2Exact (lam V η β r : ℝ) : ℝ :=
  (interfaceSpectralDensityCoeff lam V η / Real.pi) * Real.Gamma (2 - η) * β ^ (η - 2) *
    (1 + r ^ 2 / β ^ 2) ^ ((η - 2) / 2) *
    Real.cos ((2 - η) * Real.arctan (|r| / β))

/-- Definitional expansion of `regularizedInterfaceCorrD2Exact`. -/
theorem regularizedInterfaceCorrD2Exact_def (lam V η β r : ℝ) :
    regularizedInterfaceCorrD2Exact lam V η β r =
      (interfaceSpectralDensityCoeff lam V η / Real.pi) * Real.Gamma (2 - η) * β ^ (η - 2) *
        (1 + r ^ 2 / β ^ 2) ^ ((η - 2) / 2) *
        Real.cos ((2 - η) * Real.arctan (|r| / β)) := by
  rfl

/-- Torquato overlap fraction $\gamma(\tilde{\mathbf{r}}; B_L)$ of an open `m`-dimensional
Euclidean ball of radius `L` shifted by `rTilde`. -/
def torquatoBallOverlap (m : ℕ) (L : ℝ) (rTilde : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) L)).toReal⁻¹ *
    ∫ x : EuclideanSpace ℝ (Fin m),
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator
        (1 : EuclideanSpace ℝ (Fin m) → ℝ) x *
      (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator
        (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + rTilde)

/-- Definitional expansion of `torquatoBallOverlap`. -/
theorem torquatoBallOverlap_def (m : ℕ) (L : ℝ) (rTilde : EuclideanSpace ℝ (Fin m)) :
    torquatoBallOverlap m L rTilde =
      (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) L)).toReal⁻¹ *
        ∫ x : EuclideanSpace ℝ (Fin m),
          (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator
            (1 : EuclideanSpace ℝ (Fin m) → ℝ) x *
          (Metric.ball (0 : EuclideanSpace ℝ (Fin m)) L).indicator
            (1 : EuclideanSpace ℝ (Fin m) → ℝ) (x + rTilde) := by
  rfl

/-- Exact linear small-displacement coefficient $\Gamma(1 + m/2)/(\sqrt{\pi}\Gamma((m+1)/2))$
in Torquato's overlap fraction $\gamma_m(r; L) = 1 - c_m r / L + \cdots$ for an
$m$-dimensional ball of radius $L$ (with $m = d - 1$ for a $d$-dimensional lattice). -/
def torquatoLinearCoeff (m : ℕ) : ℝ :=
  Real.Gamma (1 + (m : ℝ) / 2) / (√Real.pi * Real.Gamma (((m : ℝ) + 1) / 2))

/-- Definitional expansion of `torquatoLinearCoeff`. -/
theorem torquatoLinearCoeff_def (m : ℕ) :
    torquatoLinearCoeff m =
      Real.Gamma (1 + (m : ℝ) / 2) / (√Real.pi * Real.Gamma (((m : ℝ) + 1) / 2)) := by
  rfl

/-- Variance of the integrated normal current across an interface `Ω` in `ℝ^m` for a
translation-invariant covariance kernel `C`. -/
def interfaceFluxVariance {m : ℕ} (C : EuclideanSpace ℝ (Fin m) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) : ℝ :=
  ∫ x in Ω, ∫ y in Ω, C (x - y)

/-- Definitional expansion of `interfaceFluxVariance`. -/
theorem interfaceFluxVariance_def {m : ℕ} (C : EuclideanSpace ℝ (Fin m) → ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin m))) :
    interfaceFluxVariance C Ω = ∫ x in Ω, ∫ y in Ω, C (x - y) := by
  rfl

end HigherDim

end Papers.arxiv_2109_05288

end
