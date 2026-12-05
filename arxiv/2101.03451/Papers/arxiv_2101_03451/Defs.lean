module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Gyuyoung Hwang, Hansol Park,
   "Emergent behaviors of homogeneous Lohe Hermitian sphere particles under time-delayed
   interactions", arXiv:2101.03451 (v1), https://arxiv.org/abs/2101.03451. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.Analysis.ODE.ConstantDelay
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Lohe Hermitian Sphere Model with Time Delay: Carriers, Equations, and Observables

This module introduces the mathematical carriers, delay differential equations, ensemble
observables, and well-posedness foundations for the homogeneous Lohe Hermitian sphere (LHS) model
with constant time delay (`arXiv:2101.03451v1`, Sections 1–4):

1. **Canonical carriers**: the complex Hilbert space `HS d = EuclideanSpace ℂ (Fin d)` equipped
   with its standard Hermitian inner product `inner ℂ w z` (conjugate-linear in `w`, linear in
   `z`), the ensemble phase space `Ensemble d N = Fin N → HS d`, skew-adjoint free-flow matrices
   `Ω ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ)`, and `Matrix.entryMaxNorm` from
   `PaperLib.Analysis.Matrix.SymmVec`.
2. **Delayed LHS systems and reductions**: the general delayed LHS equation (`IsGlobalLHSSol`), its
   complete-graph zero-free-flow specialization (`IsGlobalCompleteLHSSol`), the Stuart–Landau
   coupling gain specialization `κ₁ = -κ₀ / 2` (`IsGlobalSLLHSSol`), the close-to-SL
   parametrization `κ̃ = κ₀ / 2 + κ₁` (`IsGlobalCloseSLLHSSol`), the zero-delay and reduced
   systems (`IsGlobalZeroDelayLHSSol`, `IsGlobalReducedZeroDelaySol`), and the real delayed Lohe
   sphere and Kuramoto systems (`IsGlobalDelayedLSSol`, `IsGlobalDelayedKuramotoSol`).
3. **Ensemble observables, aggregation definitions, and algebraic identities**: the order parameter
   `ensembleOrderParam`, spatial diameter `ensembleDiam`, delayed diameter
   `delayedEnsembleDiam`, pairwise Gram deficits `pairDeficit` / `ensemblePairDeficit`, complete
   and practical aggregation predicates (`IsCompleteAggregation`, `IsPracticalAggregation`), and
   the Stuart–Landau / close-to-SL vector-field identities `\eqref{C-1-1}` and `\eqref{C-7-1}`.

## Main declarations

* `HS`, `Ensemble`, `RealSphereVec`
* `lhsRHS`, `slRHS`, `closeSLRHS`, `IsGlobalLHSSol`, `IsGlobalCompleteLHSSol`,
  `IsGlobalSLLHSSol`, `IsGlobalCloseSLLHSSol`, `IsGlobalZeroDelayLHSSol`,
  `IsGlobalReducedZeroDelaySol`, `IsGlobalDelayedLSSol`, `IsGlobalDelayedKuramotoSol`
* `ensembleCenter`, `ensembleOrderParam`, `ensembleDiam`, `realEnsembleDiam`,
  `delayedEnsembleDiam`, `pairGram`, `delayedPairGram`, `pairDeficit`, `delayedPairDeficit`,
  `ensemblePairDeficit`, `IsCompleteAggregation`, `IsPracticalAggregation`
* `slDelayConst`, `completeDelayConst`, `omegaOpDiam`, `omegaEntryDiam`, `generalOpDelayConst`,
  `generalEntryDelayConst`, `unscaledEntryDelayConst`
* `lhsRHS_complete_eq_closeSLRHS`, `lhsRHS_sl_eq_slRHS`, `norm_eq_one_of_isGlobalLHSSol`,
  `norm_eq_one_of_isGlobalCloseSLLHSSol`, `norm_eq_one_of_isGlobalSLLHSSol`

## Source correspondence

* `arXiv:2101.03451v1`, Section 1 (`\eqref{A-1}`–`\eqref{A-3}`, Definition `D1.1`):
  `HS`, `Ensemble`, `lhsRHS`, `IsGlobalLHSSol`, `IsGlobalCompleteLHSSol`,
  `slRHS`, `IsGlobalSLLHSSol`, `closeSLRHS`, `IsGlobalCloseSLLHSSol`, `ensembleCenter`,
  `ensembleOrderParam`, `ensembleDiam`, `IsCompleteAggregation`, `IsPracticalAggregation`.
* `arXiv:2101.03451v1`, Section 2 (`Lemma L2.1`, `\eqref{B-2-1}`, `\eqref{B-4}`, `\eqref{B-5}`,
  `\eqref{B-6}`, `\eqref{B-7}`): `norm_eq_one_of_isGlobalLHSSol`,
  `norm_eq_one_of_isGlobalCloseSLLHSSol`, `norm_eq_one_of_isGlobalSLLHSSol`, `RealSphereVec`,
  `IsGlobalDelayedLSSol`, `IsGlobalDelayedKuramotoSol`,
  `IsGlobalZeroDelayLHSSol`, `IsGlobalReducedZeroDelaySol`, `delayedEnsembleDiam`.
* `arXiv:2101.03451v1`, Sections 3–4 (`\eqref{C-1}`–`\eqref{C-2}`, `\eqref{C-5}`,
  `\eqref{C-7-1}`–`\eqref{C-8}`, `\eqref{D-1}`–`\eqref{D-2}`, `\eqref{D-6}`–`\eqref{D-7}`):
  `lhsRHS_sl_eq_slRHS`, `lhsRHS_complete_eq_closeSLRHS`, `norm_sub_sq_of_norm_eq_one`,
  `slDelayConst`, `completeDelayConst`, `pairGram`, `delayedPairGram`, `pairDeficit`,
  `delayedPairDeficit`, `ensemblePairDeficit`, `omegaOpDiam`, `omegaEntryDiam`,
  `generalOpDelayConst`, `generalEntryDelayConst`, `unscaledEntryDelayConst`.

## Formalization notes

* `generalOpDelayConst` and `generalEntryDelayConst` include the `ℓ²` operator norm and the
  dimension factor `d` needed for the entrywise maximum norm `Matrix.entryMaxNorm`, whereas
  `unscaledEntryDelayConst` records the unscaled constant printed in `arXiv:2101.03451v1`,
  Lemma `L4.7` (disproved for `d ≥ 2` in `Counterexamples/EntryMaxNorm.lean`).
-/

@[expose] public section

open Filter Finset Function Metric Real Set Topology
open scoped BigOperators ComplexConjugate Matrix NNReal

namespace Papers.arxiv_2101_03451

/-! ### 1. Canonical Carriers -/

/-- The `d`-dimensional complex Hilbert space `ℂ^d` carrying the unit Hermitian sphere `ℍ𝕊^{d-1}`
under `‖z‖ = 1` and Hermitian inner product `inner ℂ w z = ∑ α, conj (w α) * z α`. -/
abbrev HS (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Ensemble state space of `N` particles on `ℂ^d`. -/
abbrev Ensemble (d N : ℕ) := Fin N → HS d

/-- The `d`-dimensional real Euclidean space carrying the real unit sphere `𝕊^{d-1}`. -/
abbrev RealSphereVec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 2. Delayed LHS System and Specializations -/

/-- Right-hand side vector field of the general delayed Lohe Hermitian sphere system at current
ensemble state `z` and delayed ensemble state `zτ`. -/
noncomputable def lhsRHS (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (z zτ : Ensemble d N) : Ensemble d N :=
  fun j ↦
    (Ω j).toEuclideanLin (z j) +
      ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
        ∑ k ∈ Finset.univ.erase j,
          ((a j k : ℝ) : ℂ) • (inner ℂ (z j) (z j) • zτ k - inner ℂ (zτ k) (z j) • z j) +
      ((κ₁ / (N : ℝ) : ℝ) : ℂ) •
        ∑ k ∈ Finset.univ.erase j,
          ((a j k : ℝ) : ℂ) • (inner ℂ (z j) (zτ k) - inner ℂ (zτ k) (z j)) • z j

/-- Particlewise expansion of `lhsRHS`. -/
@[simp]
theorem lhsRHS_apply (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (z zτ : Ensemble d N) (j : Fin N) :
    lhsRHS κ₀ κ₁ a Ω z zτ j =
      (Ω j).toEuclideanLin (z j) +
        ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
          ∑ k ∈ Finset.univ.erase j,
            ((a j k : ℝ) : ℂ) • (inner ℂ (z j) (z j) • zτ k - inner ℂ (zτ k) (z j) • z j) +
        ((κ₁ / (N : ℝ) : ℝ) : ℂ) •
          ∑ k ∈ Finset.univ.erase j,
            ((a j k : ℝ) : ℂ) • (inner ℂ (z j) (zτ k) - inner ℂ (zτ k) (z j)) • z j :=
  rfl

/-- Right-hand side vector field of the Stuart–Landau delayed LHS system (`a ≡ 1`, `Ω ≡ 0`,
`κ₁ = -κ₀ / 2`, unit-sphere simplified). -/
noncomputable def slRHS (κ₀ : ℝ) {d N : ℕ} (z zτ : Ensemble d N) : Ensemble d N :=
  fun j ↦
    ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
      ∑ k ∈ Finset.univ.erase j, (zτ k - ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) • z j)

/-- Particlewise expansion of `slRHS`. -/
@[simp]
theorem slRHS_apply (κ₀ : ℝ) {d N : ℕ} (z zτ : Ensemble d N) (j : Fin N) :
    slRHS κ₀ z zτ j =
      ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
        ∑ k ∈ Finset.univ.erase j,
          (zτ k - ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) • z j) :=
  rfl

/-- Right-hand side vector field of the close-to-SL delayed LHS system with coupling parameter
`κtilde = κ₀ / 2 + κ₁`. -/
noncomputable def closeSLRHS (κ₀ κtilde : ℝ) {d N : ℕ} (z zτ : Ensemble d N) : Ensemble d N :=
  fun j ↦
    ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
      ∑ k ∈ Finset.univ.erase j,
        (inner ℂ (z j) (z j) • zτ k -
          ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) • z j) +
    ((κtilde / (N : ℝ) : ℝ) : ℂ) •
      ∑ k ∈ Finset.univ.erase j, (inner ℂ (z j) (zτ k) - inner ℂ (zτ k) (z j)) • z j

/-- Particlewise expansion of `closeSLRHS`. -/
@[simp]
theorem closeSLRHS_apply (κ₀ κtilde : ℝ) {d N : ℕ} (z zτ : Ensemble d N) (j : Fin N) :
    closeSLRHS κ₀ κtilde z zτ j =
      ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
        ∑ k ∈ Finset.univ.erase j,
          (inner ℂ (z j) (z j) • zτ k -
            ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) • z j) +
      ((κtilde / (N : ℝ) : ℝ) : ℂ) •
        ∑ k ∈ Finset.univ.erase j, (inner ℂ (z j) (zτ k) - inner ℂ (zτ k) (z j)) • z j :=
  rfl

/-- A curve `z : ℝ → Ensemble d N` is a global solution to the general delayed LHS Cauchy problem
on `[-τ, ∞)` with initial history `φ` on `[-τ, 0]`. -/
def IsGlobalLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → Ensemble d N) (τ : ℝ)
    (z : ℝ → Ensemble d N) : Prop :=
  ODE.IsGlobalConstantDelaySol τ (fun _ ↦ lhsRHS κ₀ κ₁ a Ω) φ z

/-- Definitional unfolding for `IsGlobalLHSSol`. -/
theorem isGlobalLHSSol_def (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → Ensemble d N) (τ : ℝ)
    (z : ℝ → Ensemble d N) :
    IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z =
      ODE.IsGlobalConstantDelaySol τ (fun _ ↦ lhsRHS κ₀ κ₁ a Ω) φ z :=
  rfl

private lemma hasDerivAt_ensemble_iff {d N : ℕ} {z : ℝ → Ensemble d N}
    {z' : Ensemble d N} {t : ℝ} :
    HasDerivAt z z' t ↔ ∀ j : Fin N, HasDerivAt (fun s ↦ z s j) (z' j) t := by
  constructor
  · intro h j
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ HS d) j).hasFDerivAt.comp
        t h).hasDerivAt
  · intro h
    rw [hasDerivAt_iff_hasFDerivAt]
    have hpi : HasFDerivAt (fun s j ↦ z s j)
        (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.toSpanSingleton ℝ (z' j)) t :=
      hasFDerivAt_pi.mpr h
    convert hpi using 1
    ext x j
    simp

/-- Coordinatewise characterization of `IsGlobalLHSSol`. -/
@[simp, grind =]
theorem isGlobalLHSSol_iff (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (φ : ℝ → Ensemble d N) (τ : ℝ)
    (z : ℝ → Ensemble d N) :
    IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z ↔
      (∀ t ∈ Set.Icc (-τ) 0, z t = φ t) ∧
      (∀ j : Fin N, ContinuousOn (fun t ↦ z t j) (Set.Ici (-τ))) ∧
      (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
        HasDerivAt (fun s ↦ z s j) (lhsRHS κ₀ κ₁ a Ω (z t) (z (t - τ)) j) t) := by
  rw [isGlobalLHSSol_def, ODE.isGlobalConstantDelaySol_iff, Set.EqOn, continuousOn_pi]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h j t ht ↦ hasDerivAt_ensemble_iff.mp (h t ht) j,
     fun h t ht ↦ hasDerivAt_ensemble_iff.mpr fun j ↦ h j t ht⟩)

/-- Global solution to the complete-graph zero-free-flow delayed LHS system (`a ≡ 1`, `Ω ≡ 0`). -/
def IsGlobalCompleteLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N) (τ : ℝ)
    (z : ℝ → Ensemble d N) : Prop :=
  IsGlobalLHSSol κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0) φ τ z

/-- Unfolding lemma for `IsGlobalCompleteLHSSol`. -/
@[simp, grind =]
theorem isGlobalCompleteLHSSol_iff (κ₀ κ₁ : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N) (τ : ℝ)
    (z : ℝ → Ensemble d N) :
    IsGlobalCompleteLHSSol κ₀ κ₁ φ τ z ↔
      IsGlobalLHSSol κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0) φ τ z :=
  Iff.rfl

/-- Global solution to the Stuart–Landau delayed LHS system. -/
def IsGlobalSLLHSSol (κ₀ : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N) (τ : ℝ)
    (z : ℝ → Ensemble d N) : Prop :=
  ODE.IsGlobalConstantDelaySol τ (fun _ ↦ slRHS κ₀) φ z

/-- Coordinatewise characterization of `IsGlobalSLLHSSol`. -/
@[simp, grind =]
theorem isGlobalSLLHSSol_iff (κ₀ : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N) (τ : ℝ)
    (z : ℝ → Ensemble d N) :
    IsGlobalSLLHSSol κ₀ φ τ z ↔
      (∀ t ∈ Set.Icc (-τ) 0, z t = φ t) ∧
      (∀ j : Fin N, ContinuousOn (fun t ↦ z t j) (Set.Ici (-τ))) ∧
      (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
        HasDerivAt (fun s ↦ z s j) (slRHS κ₀ (z t) (z (t - τ)) j) t) := by
  rw [IsGlobalSLLHSSol, ODE.isGlobalConstantDelaySol_iff, Set.EqOn, continuousOn_pi]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h j t ht ↦ hasDerivAt_ensemble_iff.mp (h t ht) j,
     fun h t ht ↦ hasDerivAt_ensemble_iff.mpr fun j ↦ h j t ht⟩)

/-- Global solution to the close-to-SL delayed LHS system. -/
def IsGlobalCloseSLLHSSol (κ₀ κtilde : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N) (τ : ℝ)
    (z : ℝ → Ensemble d N) : Prop :=
  ODE.IsGlobalConstantDelaySol τ (fun _ ↦ closeSLRHS κ₀ κtilde) φ z

/-- Coordinatewise characterization of `IsGlobalCloseSLLHSSol`. -/
@[simp, grind =]
theorem isGlobalCloseSLLHSSol_iff (κ₀ κtilde : ℝ) {d N : ℕ} (φ : ℝ → Ensemble d N) (τ : ℝ)
    (z : ℝ → Ensemble d N) :
    IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z ↔
      (∀ t ∈ Set.Icc (-τ) 0, z t = φ t) ∧
      (∀ j : Fin N, ContinuousOn (fun t ↦ z t j) (Set.Ici (-τ))) ∧
      (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
        HasDerivAt (fun s ↦ z s j) (closeSLRHS κ₀ κtilde (z t) (z (t - τ)) j) t) := by
  rw [IsGlobalCloseSLLHSSol, ODE.isGlobalConstantDelaySol_iff, Set.EqOn, continuousOn_pi]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ⟨fun h j t ht ↦ hasDerivAt_ensemble_iff.mp (h t ht) j,
     fun h t ht ↦ hasDerivAt_ensemble_iff.mpr fun j ↦ h j t ht⟩)

/-- Global solution to the zero-delay complete-graph LHS system on `[0, ∞)` (including diagonal
`k = j` terms, which vanish identically). -/
def IsGlobalZeroDelayLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (z0 : Ensemble d N)
    (z : ℝ → Ensemble d N) : Prop :=
  z 0 = z0 ∧
    (∀ j : Fin N, ContinuousOn (fun t ↦ z t j) (Set.Ici 0)) ∧
    (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
      HasDerivAt (fun s ↦ z s j)
        ((Ω j).toEuclideanLin (z t j) +
          ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
            ∑ k : Fin N, (inner ℂ (z t j) (z t j) • z t k - inner ℂ (z t k) (z t j) • z t j) +
          ((κ₁ / (N : ℝ) : ℝ) : ℂ) •
            ∑ k : Fin N, (inner ℂ (z t j) (z t k) - inner ℂ (z t k) (z t j)) • z t j) t)

/-- Unfolding lemma for `IsGlobalZeroDelayLHSSol`. -/
@[simp, grind =]
theorem isGlobalZeroDelayLHSSol_iff (κ₀ κ₁ : ℝ) {d N : ℕ}
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (z0 : Ensemble d N)
    (z : ℝ → Ensemble d N) :
    IsGlobalZeroDelayLHSSol κ₀ κ₁ Ω z0 z ↔
      z 0 = z0 ∧
        (∀ j : Fin N, ContinuousOn (fun t ↦ z t j) (Set.Ici 0)) ∧
        (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
          HasDerivAt (fun s ↦ z s j)
            ((Ω j).toEuclideanLin (z t j) +
              ((κ₀ / (N : ℝ) : ℝ) : ℂ) •
                ∑ k : Fin N,
                  (inner ℂ (z t j) (z t j) • z t k - inner ℂ (z t k) (z t j) • z t j) +
              ((κ₁ / (N : ℝ) : ℝ) : ℂ) •
                ∑ k : Fin N, (inner ℂ (z t j) (z t k) - inner ℂ (z t k) (z t j)) • z t j) t) :=
  Iff.rfl

/-- Global solution to the zero-free-flow reduced zero-delay LHS system. -/
def IsGlobalReducedZeroDelaySol (κ₀ κ₁ : ℝ) {d N : ℕ} (w0 : Ensemble d N)
    (w : ℝ → Ensemble d N) : Prop :=
  IsGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ 0) w0 w

/-- Unfolding lemma for `IsGlobalReducedZeroDelaySol`. -/
@[simp, grind =]
theorem isGlobalReducedZeroDelaySol_iff (κ₀ κ₁ : ℝ) {d N : ℕ} (w0 : Ensemble d N)
    (w : ℝ → Ensemble d N) :
    IsGlobalReducedZeroDelaySol κ₀ κ₁ w0 w ↔
      IsGlobalZeroDelayLHSSol κ₀ κ₁ (fun _ ↦ 0) w0 w :=
  Iff.rfl

/-- Global solution to the delayed real Lohe sphere system on `ℝ^d`. -/
def IsGlobalDelayedLSSol (κ : ℝ) {d N : ℕ} (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (φ : ℝ → Fin N → RealSphereVec d) (τ : ℝ) (x : ℝ → Fin N → RealSphereVec d) : Prop :=
  (∀ t ∈ Set.Icc (-τ) 0, x t = φ t) ∧
    (∀ j : Fin N, ContinuousOn (fun t ↦ x t j) (Set.Ici (-τ))) ∧
    (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
      HasDerivAt (fun s ↦ x s j)
        ((Ω j).toEuclideanLin (x t j) +
          (κ / (N : ℝ)) •
            ∑ k ∈ Finset.univ.erase j,
              (‖x t j‖ ^ 2 • x (t - τ) k - inner ℝ (x (t - τ) k) (x t j) • x t j)) t)

/-- Unfolding lemma for `IsGlobalDelayedLSSol`. -/
@[simp, grind =]
theorem isGlobalDelayedLSSol_iff (κ : ℝ) {d N : ℕ} (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (φ : ℝ → Fin N → RealSphereVec d) (τ : ℝ) (x : ℝ → Fin N → RealSphereVec d) :
    IsGlobalDelayedLSSol κ Ω φ τ x ↔
      (∀ t ∈ Set.Icc (-τ) 0, x t = φ t) ∧
        (∀ j : Fin N, ContinuousOn (fun t ↦ x t j) (Set.Ici (-τ))) ∧
        (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
          HasDerivAt (fun s ↦ x s j)
            ((Ω j).toEuclideanLin (x t j) +
              (κ / (N : ℝ)) •
                ∑ k ∈ Finset.univ.erase j,
                  (‖x t j‖ ^ 2 • x (t - τ) k - inner ℝ (x (t - τ) k) (x t j) • x t j)) t) :=
  Iff.rfl

/-- Global solution to the delayed Kuramoto phase oscillator system. -/
def IsGlobalDelayedKuramotoSol (κ : ℝ) {N : ℕ} (ν : Fin N → ℝ) (α : ℝ → Fin N → ℝ)
    (τ : ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (-τ) 0, θ t = α t) ∧
    (∀ j : Fin N, ContinuousOn (fun t ↦ θ t j) (Set.Ici (-τ))) ∧
    (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
      HasDerivAt (fun s ↦ θ s j)
        (ν j + (κ / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ (t - τ) k - θ t j)) t)

/-- Unfolding lemma for `IsGlobalDelayedKuramotoSol`. -/
@[simp, grind =]
theorem isGlobalDelayedKuramotoSol_iff (κ : ℝ) {N : ℕ} (ν : Fin N → ℝ) (α : ℝ → Fin N → ℝ)
    (τ : ℝ) (θ : ℝ → Fin N → ℝ) :
    IsGlobalDelayedKuramotoSol κ ν α τ θ ↔
      (∀ t ∈ Set.Icc (-τ) 0, θ t = α t) ∧
        (∀ j : Fin N, ContinuousOn (fun t ↦ θ t j) (Set.Ici (-τ))) ∧
        (∀ j : Fin N, ∀ t ∈ Set.Ioi 0,
          HasDerivAt (fun s ↦ θ s j)
            (ν j + (κ / (N : ℝ)) * ∑ k ∈ Finset.univ.erase j, Real.sin (θ (t - τ) k - θ t j)) t) :=
  Iff.rfl

/-! ### 3. Ensemble Observables, Constants, and Aggregation Predicates -/

/-- Ensemble centroid `z_c = (1 / N) ∑_{k=1}^N z_k`. -/
noncomputable def ensembleCenter {d N : ℕ} (z : Ensemble d N) : HS d :=
  (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin N, z k

/-- Definitional unfolding for `ensembleCenter`. -/
theorem ensembleCenter_def {d N : ℕ} (z : Ensemble d N) :
    ensembleCenter z = (((N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ k : Fin N, z k :=
  rfl

/-- Ensemble order parameter `ρ = ‖z_c‖`. -/
noncomputable def ensembleOrderParam {d N : ℕ} (z : Ensemble d N) : ℝ :=
  ‖ensembleCenter z‖

/-- Definitional unfolding for `ensembleOrderParam`. -/
theorem ensembleOrderParam_def {d N : ℕ} (z : Ensemble d N) :
    ensembleOrderParam z = ‖ensembleCenter z‖ :=
  rfl

/-- Ensemble diameter `𝒟(Z) = max_{i,j} ‖z_i - z_j‖`. -/
noncomputable def ensembleDiam {d N : ℕ} (hN : 0 < N) (z : Ensemble d N) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun p ↦ ‖z p.1 - z p.2‖)

/-- Definitional unfolding for `ensembleDiam`. -/
theorem ensembleDiam_def {d N : ℕ} (hN : 0 < N) (z : Ensemble d N) :
    ensembleDiam hN z =
      (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        (fun p ↦ ‖z p.1 - z p.2‖) :=
  rfl

/-- Nonnegativity of `ensembleDiam`. -/
theorem ensembleDiam_nonneg {d N : ℕ} (hN : 0 < N) (z : Ensemble d N) :
    0 ≤ ensembleDiam hN z :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖z p.1 - z p.2‖)
      (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))

/-- Pairwise distance is bounded above by `ensembleDiam`. -/
theorem norm_sub_le_ensembleDiam {d N : ℕ} (hN : 0 < N) (z : Ensemble d N) (i j : Fin N) :
    ‖z i - z j‖ ≤ ensembleDiam hN z :=
  Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖z p.1 - z p.2‖) (Finset.mem_univ (i, j))

/-- Universal upper bound characterization of `ensembleDiam`. -/
theorem ensembleDiam_le {d N : ℕ} (hN : 0 < N) {z : Ensemble d N} {c : ℝ}
    (h : ∀ i j : Fin N, ‖z i - z j‖ ≤ c) :
    ensembleDiam hN z ≤ c :=
  Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2

/-- Strict universal upper bound characterization of `ensembleDiam`. -/
theorem ensembleDiam_lt {d N : ℕ} (hN : 0 < N) {z : Ensemble d N} {c : ℝ}
    (h : ∀ i j : Fin N, ‖z i - z j‖ < c) :
    ensembleDiam hN z < c := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun q : Fin N × Fin N ↦ ‖z q.1 - z q.2‖)
  rw [ensembleDiam_def, hp]
  exact h p.1 p.2

/-- Existence of an attaining pair `(i, j)` for `ensembleDiam`. -/
theorem exists_eq_ensembleDiam {d N : ℕ} (hN : 0 < N) (z : Ensemble d N) :
    ∃ i j : Fin N, ensembleDiam hN z = ‖z i - z j‖ := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ (fun q : Fin N × Fin N ↦ ‖z q.1 - z q.2‖)
  exact ⟨p.1, p.2, hp⟩

/-- Real ensemble diameter `𝒟(X) = max_{i,j} ‖x_i - x_j‖` for real Lohe sphere ensembles. -/
noncomputable def realEnsembleDiam {d N : ℕ} (hN : 0 < N) (x : Fin N → RealSphereVec d) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun p ↦ ‖x p.1 - x p.2‖)

/-- Definitional unfolding for `realEnsembleDiam`. -/
theorem realEnsembleDiam_def {d N : ℕ} (hN : 0 < N) (x : Fin N → RealSphereVec d) :
    realEnsembleDiam hN x =
      (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        (fun p ↦ ‖x p.1 - x p.2‖) :=
  rfl

/-- Delayed ensemble diameter `D^{0,τ}(t) = max_{i,j} ‖z_i(t) - z_j(t - τ)‖`. -/
noncomputable def delayedEnsembleDiam {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N)
    (τ t : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun p ↦ ‖z t p.1 - z (t - τ) p.2‖)

/-- Definitional unfolding for `delayedEnsembleDiam`. -/
theorem delayedEnsembleDiam_def {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N) (τ t : ℝ) :
    delayedEnsembleDiam hN z τ t =
      (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        (fun p ↦ ‖z t p.1 - z (t - τ) p.2‖) :=
  rfl

/-- Nonnegativity of `delayedEnsembleDiam`. -/
theorem delayedEnsembleDiam_nonneg {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N) (τ t : ℝ) :
    0 ≤ delayedEnsembleDiam hN z τ t :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖z t p.1 - z (t - τ) p.2‖)
      (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))

/-- Pairwise delayed distance is bounded above by `delayedEnsembleDiam`. -/
theorem norm_sub_delayed_le_delayedEnsembleDiam {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N)
    (τ t : ℝ) (i j : Fin N) :
    ‖z t i - z (t - τ) j‖ ≤ delayedEnsembleDiam hN z τ t :=
  Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖z t p.1 - z (t - τ) p.2‖) (Finset.mem_univ (i, j))

/-- Universal upper bound characterization of `delayedEnsembleDiam`. -/
theorem delayedEnsembleDiam_le {d N : ℕ} (hN : 0 < N) {z : ℝ → Ensemble d N} {τ t c : ℝ}
    (h : ∀ i j : Fin N, ‖z t i - z (t - τ) j‖ ≤ c) :
    delayedEnsembleDiam hN z τ t ≤ c :=
  Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2

/-- Strict universal upper bound characterization of `delayedEnsembleDiam`. -/
theorem delayedEnsembleDiam_lt {d N : ℕ} (hN : 0 < N) {z : ℝ → Ensemble d N} {τ t c : ℝ}
    (h : ∀ i j : Fin N, ‖z t i - z (t - τ) j‖ < c) :
    delayedEnsembleDiam hN z τ t < c := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun q : Fin N × Fin N ↦ ‖z t q.1 - z (t - τ) q.2‖)
  rw [delayedEnsembleDiam_def, hp]
  exact h p.1 p.2

/-- Existence of an attaining pair `(i, j)` for `delayedEnsembleDiam`. -/
theorem exists_eq_delayedEnsembleDiam {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N)
    (τ t : ℝ) :
    ∃ i j : Fin N, delayedEnsembleDiam hN z τ t = ‖z t i - z (t - τ) j‖ := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun q : Fin N × Fin N ↦ ‖z t q.1 - z (t - τ) q.2‖)
  exact ⟨p.1, p.2, hp⟩

/-- Pairwise inner product `G_{ij}(t) = inner ℂ (z_i(t)) (z_j(t))`. -/
noncomputable def pairGram {d N : ℕ} (z : ℝ → Ensemble d N) (i j : Fin N) (t : ℝ) : ℂ :=
  inner ℂ (z t i) (z t j)

/-- Definitional unfolding for `pairGram`. -/
theorem pairGram_def {d N : ℕ} (z : ℝ → Ensemble d N) (i j : Fin N) (t : ℝ) :
    pairGram z i j t = inner ℂ (z t i) (z t j) :=
  rfl

/-- Delayed pairwise inner product `G_{ij}^τ(t) = inner ℂ (z_i(t - τ)) (z_j(t))`. -/
noncomputable def delayedPairGram {d N : ℕ} (z : ℝ → Ensemble d N) (τ : ℝ)
    (i j : Fin N) (t : ℝ) : ℂ :=
  inner ℂ (z (t - τ) i) (z t j)

/-- Definitional unfolding for `delayedPairGram`. -/
theorem delayedPairGram_def {d N : ℕ} (z : ℝ → Ensemble d N) (τ : ℝ) (i j : Fin N) (t : ℝ) :
    delayedPairGram z τ i j t = inner ℂ (z (t - τ) i) (z t j) :=
  rfl

/-- Pairwise alignment deficit `L_{ij}(t) = 1 - G_{ij}(t)`. -/
noncomputable def pairDeficit {d N : ℕ} (z : ℝ → Ensemble d N) (i j : Fin N) (t : ℝ) : ℂ :=
  1 - pairGram z i j t

/-- Definitional unfolding for `pairDeficit`. -/
theorem pairDeficit_def {d N : ℕ} (z : ℝ → Ensemble d N) (i j : Fin N) (t : ℝ) :
    pairDeficit z i j t = 1 - inner ℂ (z t i) (z t j) :=
  rfl

/-- Delayed pairwise alignment deficit `L_{ij}^τ(t) = 1 - G_{ij}^τ(t)`. -/
noncomputable def delayedPairDeficit {d N : ℕ} (z : ℝ → Ensemble d N) (τ : ℝ)
    (i j : Fin N) (t : ℝ) : ℂ :=
  1 - delayedPairGram z τ i j t

/-- Definitional unfolding for `delayedPairDeficit`. -/
theorem delayedPairDeficit_def {d N : ℕ} (z : ℝ → Ensemble d N) (τ : ℝ) (i j : Fin N) (t : ℝ) :
    delayedPairDeficit z τ i j t = 1 - inner ℂ (z (t - τ) i) (z t j) :=
  rfl

/-- Maximum pairwise alignment deficit `L(t) = max_{i,j} |1 - inner ℂ (z_i(t)) (z_j(t))|`. -/
noncomputable def ensemblePairDeficit {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N)
    (t : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun p ↦ ‖pairDeficit z p.1 p.2 t‖)

/-- Definitional unfolding for `ensemblePairDeficit`. -/
theorem ensemblePairDeficit_def {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N) (t : ℝ) :
    ensemblePairDeficit hN z t =
      (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        (fun p ↦ ‖pairDeficit z p.1 p.2 t‖) :=
  rfl

/-- Nonnegativity of `ensemblePairDeficit`. -/
theorem ensemblePairDeficit_nonneg {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N) (t : ℝ) :
    0 ≤ ensemblePairDeficit hN z t :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖pairDeficit z p.1 p.2 t‖)
      (Finset.mem_univ (⟨0, hN⟩, ⟨0, hN⟩)))

/-- Pairwise deficit modulus is bounded above by `ensemblePairDeficit`. -/
theorem norm_pairDeficit_le {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N)
    (t : ℝ) (i j : Fin N) :
    ‖pairDeficit z i j t‖ ≤ ensemblePairDeficit hN z t :=
  Finset.le_sup' (f := fun p : Fin N × Fin N ↦ ‖pairDeficit z p.1 p.2 t‖)
    (Finset.mem_univ (i, j))

/-- Universal upper bound characterization of `ensemblePairDeficit`. -/
theorem ensemblePairDeficit_le {d N : ℕ} (hN : 0 < N) {z : ℝ → Ensemble d N} {t c : ℝ}
    (h : ∀ i j : Fin N, ‖pairDeficit z i j t‖ ≤ c) :
    ensemblePairDeficit hN z t ≤ c :=
  Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2

/-- Existence of an attaining pair `(i, j)` for `ensemblePairDeficit`. -/
theorem exists_eq_ensemblePairDeficit {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N)
    (t : ℝ) :
    ∃ i j : Fin N, ensemblePairDeficit hN z t = ‖pairDeficit z i j t‖ := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun q : Fin N × Fin N ↦ ‖pairDeficit z q.1 q.2 t‖)
  exact ⟨p.1, p.2, hp⟩

/-- Delay Lipschitz constant `2 ((N - 1) / N) min(κ₀ + |κ₁|, κ₀ + |κ₀ / 2 + κ₁|)` for the
close-to-SL complete-graph system. -/
noncomputable def slDelayConst (κ₀ κ₁ : ℝ) (N : ℕ) : ℝ :=
  2 * (((N : ℝ) - 1) / (N : ℝ)) * min (κ₀ + |κ₁|) (κ₀ + |κ₀ / 2 + κ₁|)

/-- Definitional unfolding for `slDelayConst`. -/
theorem slDelayConst_def (κ₀ κ₁ : ℝ) (N : ℕ) :
    slDelayConst κ₀ κ₁ N = 2 * (((N : ℝ) - 1) / (N : ℝ)) * min (κ₀ + |κ₁|) (κ₀ + |κ₀ / 2 + κ₁|) :=
  rfl

/-- Delay Lipschitz constant `2 ((N - 1) / N) (κ₀ + |κ₁|)` for the complete-graph zero-free-flow
delayed LHS system. -/
noncomputable def completeDelayConst (κ₀ κ₁ : ℝ) (N : ℕ) : ℝ :=
  2 * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₁|)

/-- Definitional unfolding for `completeDelayConst`. -/
theorem completeDelayConst_def (κ₀ κ₁ : ℝ) (N : ℕ) :
    completeDelayConst κ₀ κ₁ N = 2 * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₁|) :=
  rfl

/-- Free-flow diameter `max_{i,j} ‖Ω_i - Ω_j‖_op` under the `ℓ²` operator norm. -/
noncomputable def omegaOpDiam {d N : ℕ} (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((Finset.univ.sup
    (fun p : Fin N × Fin N ↦ ‖(Ω p.1 - Ω p.2).toEuclideanLin.toContinuousLinearMap‖₊) : ℝ≥0) : ℝ)

/-- Definitional unfolding for `omegaOpDiam`. -/
theorem omegaOpDiam_def {d N : ℕ} (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    omegaOpDiam Ω = ((Finset.univ.sup
      (fun p : Fin N × Fin N ↦ ‖(Ω p.1 - Ω p.2).toEuclideanLin.toContinuousLinearMap‖₊) : ℝ≥0) :
      ℝ) :=
  rfl

/-- Nonnegativity of `omegaOpDiam`. -/
theorem omegaOpDiam_nonneg {d N : ℕ} (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ omegaOpDiam Ω :=
  NNReal.coe_nonneg _

/-- Entrywise free-flow diameter `max_{i,j} ‖Ω_i - Ω_j‖_∞` under `Matrix.entryMaxNorm`. -/
noncomputable def omegaEntryDiam {d N : ℕ} (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((Finset.univ.sup (fun p : Fin N × Fin N ↦
    ‖Matrix.entryMaxNorm ((Ω p.1 - Ω p.2).map norm)‖₊) : ℝ≥0) : ℝ)

/-- Definitional unfolding for `omegaEntryDiam`. -/
theorem omegaEntryDiam_def {d N : ℕ} (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    omegaEntryDiam Ω =
      ((Finset.univ.sup (fun p : Fin N × Fin N ↦
        ‖Matrix.entryMaxNorm ((Ω p.1 - Ω p.2).map norm)‖₊) : ℝ≥0) : ℝ) :=
  rfl

/-- General delay Lipschitz constant using the `ℓ²` operator norm on `Ω_i`. -/
noncomputable def generalOpDelayConst (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((Finset.univ.sup
    (fun i : Fin N ↦ ‖(Ω i).toEuclideanLin.toContinuousLinearMap‖₊) : ℝ≥0) : ℝ) +
    2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₁|)

/-- Definitional unfolding for `generalOpDelayConst`. -/
theorem generalOpDelayConst_def (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    generalOpDelayConst κ₀ κ₁ a Ω =
      ((Finset.univ.sup
        (fun i : Fin N ↦ ‖(Ω i).toEuclideanLin.toContinuousLinearMap‖₊) : ℝ≥0) : ℝ) +
        2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₁|) :=
  rfl

/-- General delay Lipschitz constant using `Matrix.entryMaxNorm` on `Ω_i` with the sharp
dimension factor `d` (`max_i d ‖Ω_i‖_∞ + 2 ‖A‖_∞ ((N - 1) / N) (κ₀ + |κ₁|)`). -/
noncomputable def generalEntryDelayConst (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (d : ℝ) * ((Finset.univ.sup
    (fun i : Fin N ↦ ‖Matrix.entryMaxNorm ((Ω i).map norm)‖₊) : ℝ≥0) : ℝ) +
    2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₁|)

/-- Definitional unfolding for `generalEntryDelayConst`. -/
theorem generalEntryDelayConst_def (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    generalEntryDelayConst κ₀ κ₁ a Ω =
      (d : ℝ) * ((Finset.univ.sup
        (fun i : Fin N ↦ ‖Matrix.entryMaxNorm ((Ω i).map norm)‖₊) : ℝ≥0) : ℝ) +
        2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₁|) :=
  rfl

/-- Unscaled entrywise constant `max_i ‖Ω_i‖_∞ + 2 ‖A‖_∞ ((N - 1) / N) (κ₀ + |κ₁|)` omitting the
dimension factor `d`. -/
noncomputable def unscaledEntryDelayConst (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ((Finset.univ.sup (fun i : Fin N ↦ ‖Matrix.entryMaxNorm ((Ω i).map norm)‖₊) : ℝ≥0) : ℝ) +
    2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₁|)

/-- Definitional unfolding for `unscaledEntryDelayConst`. -/
theorem unscaledEntryDelayConst_def (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    unscaledEntryDelayConst κ₀ κ₁ a Ω =
      ((Finset.univ.sup (fun i : Fin N ↦ ‖Matrix.entryMaxNorm ((Ω i).map norm)‖₊) : ℝ≥0) : ℝ) +
        2 * Matrix.entryMaxNorm (Matrix.of a) * (((N : ℝ) - 1) / (N : ℝ)) * (κ₀ + |κ₁|) :=
  rfl

/-- An ensemble trajectory `z` exhibits asymptotic complete aggregation if
`lim_{t → ∞} ensembleDiam hN (z t) = 0`. -/
def IsCompleteAggregation {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N) : Prop :=
  Tendsto (fun t ↦ ensembleDiam hN (z t)) atTop (𝓝 0)

/-- Unfolding lemma for `IsCompleteAggregation`. -/
@[simp, grind =]
theorem isCompleteAggregation_iff {d N : ℕ} (hN : 0 < N) (z : ℝ → Ensemble d N) :
    IsCompleteAggregation hN z ↔ Tendsto (fun t ↦ ensembleDiam hN (z t)) atTop (𝓝 0) :=
  Iff.rfl

/-- A delay-parametrized ensemble family `z τ` exhibits asymptotic practical aggregation with
respect to time delay `τ → 0⁺` if `lim_{τ → 0⁺} limsup_{t → ∞} ensembleDiam hN (z τ t) = 0`. -/
def IsPracticalAggregation {d N : ℕ} (hN : 0 < N) (z : ℝ → ℝ → Ensemble d N) : Prop :=
  Tendsto (fun τ ↦ limsup (fun t ↦ ensembleDiam hN (z τ t)) atTop) (𝓝[>] 0) (𝓝 0)

/-- Unfolding lemma for `IsPracticalAggregation`. -/
@[simp, grind =]
theorem isPracticalAggregation_iff {d N : ℕ} (hN : 0 < N) (z : ℝ → ℝ → Ensemble d N) :
    IsPracticalAggregation hN z ↔
      Tendsto (fun τ ↦ limsup (fun t ↦ ensembleDiam hN (z τ t)) atTop) (𝓝[>] 0) (𝓝 0) :=
  Iff.rfl

/-! ### 4. Continuity and Algebraic Equivalence Lemmas -/

private lemma continuousOn_finset_sup' {ι : Type*} (s : Finset ι)
    (hs : s.Nonempty) (f : ι → ℝ → ℝ) (A : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) A) :
    ContinuousOn (fun t ↦ s.sup' hs (fun i ↦ f i t)) A := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | @insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hf a (Finset.mem_singleton_self a)
    · have heq : (fun t ↦ (insert a s).sup' hs (fun i ↦ f i t)) =
          (fun t ↦ f a t ⊔ s.sup' hs' (fun i ↦ f i t)) := by
        ext t; exact Finset.sup'_insert hs' (f := fun i ↦ f i t)
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).sup
        (ih hs' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of the spatial diameter `t ↦ ensembleDiam hN (z t)` on `s : Set ℝ`. -/
theorem continuousOn_ensembleDiam {d N : ℕ} (hN : 0 < N) {z : ℝ → Ensemble d N} {s : Set ℝ}
    (hz : ContinuousOn z s) :
    ContinuousOn (fun t ↦ ensembleDiam hN (z t)) s := by
  have hz_coord : ∀ j : Fin N, ContinuousOn (fun t ↦ z t j) s :=
    continuousOn_pi.mp hz
  have hsup := continuousOn_finset_sup' Finset.univ ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun p : Fin N × Fin N ↦ fun t ↦ ‖z t p.1 - z t p.2‖) s fun p _ ↦
      ((hz_coord p.1).sub (hz_coord p.2)).norm
  simpa only [ensembleDiam_def] using hsup

/-- Continuity of the delayed diameter `t ↦ delayedEnsembleDiam hN z τ t` on `[0, ∞)` when
`0 ≤ τ` and `z` is continuous on `[-τ, ∞)`. -/
theorem continuousOn_delayedEnsembleDiam {d N : ℕ} (hN : 0 < N) {z : ℝ → Ensemble d N}
    {τ : ℝ} (hτ : 0 ≤ τ) (hz : ContinuousOn z (Set.Ici (-τ))) :
    ContinuousOn (fun t ↦ delayedEnsembleDiam hN z τ t) (Set.Ici 0) := by
  have hz_coord : ∀ j : Fin N, ContinuousOn (fun t ↦ z t j) (Set.Ici (-τ)) :=
    continuousOn_pi.mp hz
  have hdel_coord : ∀ j : Fin N, ContinuousOn (fun t ↦ z (t - τ) j) (Set.Ici 0) := by
    intro j
    refine (hz_coord j).comp (continuous_id.sub continuous_const).continuousOn fun t ht ↦ ?_
    simp only [Set.mem_Ici] at ht ⊢
    linarith
  have hsub_set : Set.Ici (0 : ℝ) ⊆ Set.Ici (-τ) := fun t (ht : 0 ≤ t) ↦ by
    change -τ ≤ t; linarith
  have hsup := continuousOn_finset_sup' Finset.univ ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    (fun p : Fin N × Fin N ↦ fun t ↦ ‖z t p.1 - z (t - τ) p.2‖) (Set.Ici 0) fun p _ ↦
      ((hz_coord p.1).mono hsub_set).sub (hdel_coord p.2) |>.norm
  simpa only [delayedEnsembleDiam_def] using hsup

/-- Continuity of `t ↦ ensemblePairDeficit hN z t` on `s : Set ℝ`. -/
theorem continuousOn_ensemblePairDeficit {d N : ℕ} (hN : 0 < N) {z : ℝ → Ensemble d N}
    {s : Set ℝ} (hz : ContinuousOn z s) :
    ContinuousOn (fun t ↦ ensemblePairDeficit hN z t) s := by
  have hz_coord : ∀ j : Fin N, ContinuousOn (fun t ↦ z t j) s :=
    continuousOn_pi.mp hz
  have hpair : ∀ p : Fin N × Fin N, ContinuousOn (fun t ↦ ‖pairDeficit z p.1 p.2 t‖) s := by
    intro p
    refine ContinuousOn.norm (continuousOn_const.sub ?_)
    exact (hz_coord p.1).inner (hz_coord p.2)
  simpa only [ensemblePairDeficit_def] using
    continuousOn_finset_sup' Finset.univ ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
      (fun p : Fin N × Fin N ↦ fun t ↦ ‖pairDeficit z p.1 p.2 t‖) s fun p _ ↦ hpair p

/-- Algebraic decomposition rewriting `lhsRHS` on the complete graph with zero free flow in terms
of `closeSLRHS` with `κtilde = κ₀ / 2 + κ₁`. -/
theorem lhsRHS_complete_eq_closeSLRHS (κ₀ κ₁ : ℝ) {d N : ℕ} (z zτ : Ensemble d N) :
    lhsRHS κ₀ κ₁ (fun _ _ ↦ 1) (fun _ ↦ 0) z zτ =
      closeSLRHS κ₀ (κ₀ / 2 + κ₁) z zτ := by
  funext j
  simp only [lhsRHS_apply, closeSLRHS_apply, map_zero, LinearMap.zero_apply, zero_add,
    Complex.ofReal_one, one_smul]
  rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hre : ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) =
      ((1 / 2 : ℝ) : ℂ) * (inner ℂ (zτ k) (z j) + inner ℂ (z j) (zτ k)) := by
    have hconj : starRingEnd ℂ (inner ℂ (zτ k) (z j)) = inner ℂ (z j) (zτ k) :=
      inner_conj_symm (z j) (zτ k)
    have h2 : ((2 : ℝ) : ℂ) * ((Complex.re (inner ℂ (zτ k) (z j)) : ℝ) : ℂ) =
        inner ℂ (zτ k) (z j) + inner ℂ (z j) (zτ k) := by
      have hadd := Complex.add_conj (inner ℂ (zτ k) (z j))
      rw [hconj] at hadd
      simpa [Complex.ofReal_ofNat] using hadd.symm
    rw [← h2]
    push_cast
    ring
  rw [hre]
  simp only [smul_sub, smul_smul, sub_smul]
  push_cast
  module

/-- Algebraic identity reducing `lhsRHS` with Stuart–Landau coupling gain `κ₁ = -κ₀ / 2` to
`slRHS κ₀` whenever `‖z j‖ = 1` for all `j`. -/
theorem lhsRHS_sl_eq_slRHS (κ₀ : ℝ) {d N : ℕ} {z zτ : Ensemble d N}
    (hz : ∀ j : Fin N, ‖z j‖ = 1) :
    lhsRHS κ₀ (-κ₀ / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) z zτ = slRHS κ₀ z zτ := by
  rw [lhsRHS_complete_eq_closeSLRHS]
  have htilde : κ₀ / 2 + -κ₀ / 2 = 0 := by ring
  rw [htilde]
  ext j α
  have hinner : inner ℂ (z j) (z j) = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hz j]; norm_num
  simp only [closeSLRHS_apply, slRHS_apply, hinner, one_smul, Complex.ofReal_zero, zero_div,
    zero_smul, add_zero]

/-! ### 5. Unit-Sphere Geometry, Calculus Helpers, and Conservation of Modulus -/

private lemma real_inner_hs_eq_re {d : ℕ} (z w : HS d) :
    inner ℝ z w = (inner ℂ z w).re := by
  simp only [PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply]

/-- Squared Euclidean distance identity on the Hermitian unit sphere: if `‖z‖ = 1` and `‖w‖ = 1`,
then `‖z - w‖ ^ 2 = 2 * (1 - (inner ℂ z w).re)`. -/
theorem norm_sub_sq_of_norm_eq_one {d : ℕ} {z w : HS d} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖z - w‖ ^ 2 = 2 * (1 - (inner ℂ z w).re) := by
  rw [norm_sub_sq_real, hz, hw, real_inner_hs_eq_re]
  ring

/-- Unit-sphere imaginary inner product bound: if `‖w‖ = 1`, then `|(inner ℂ z w).im| ≤ ‖z - w‖`. -/
theorem abs_im_inner_le_norm_sub {d : ℕ} {z w : HS d} (hw : ‖w‖ = 1) :
    |(inner ℂ z w).im| ≤ ‖z - w‖ := by
  have him : (inner ℂ z w).im = (inner ℂ (z - w) w).im := by
    rw [inner_sub_left, Complex.sub_im]
    have hww : inner ℂ w w = Complex.ofReal (‖w‖ ^ 2) := by simp
    rw [hww, Complex.ofReal_im, sub_zero]
  rw [him]
  calc
    |(inner ℂ (z - w) w).im| ≤ ‖inner ℂ (z - w) w‖ := Complex.abs_im_le_norm _
    _ ≤ ‖z - w‖ * ‖w‖ := norm_inner_le_norm _ _
    _ = ‖z - w‖ := by rw [hw, mul_one]

/-- Derivative of squared Hilbert norm `s ↦ ‖f s‖ ^ 2` along a curve `f : ℝ → HS d`. -/
theorem hasDerivAt_norm_sq {d : ℕ} {f : ℝ → HS d} {f' : HS d} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (inner ℂ (f t) f').re) t := by
  have h1 : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ inner ℝ (f s) (f s) :=
    funext fun s ↦ (real_inner_self_eq_norm_sq (f s)).symm
  rw [h1]
  refine (HasDerivAt.inner ℝ hf hf).congr_deriv ?_
  rw [real_inner_hs_eq_re, real_inner_hs_eq_re]
  have hconj : (inner ℂ f' (f t)).re = (inner ℂ (f t) f').re := by
    rw [← inner_conj_symm (𝕜 := ℂ) (f t) f', Complex.conj_re]
  rw [hconj]
  ring

/-- Skew-Hermitian quadratic form identity: if `M ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ)`
(`Mᴴ = -M`), then `(inner ℂ z (M.toEuclideanLin z)).re = 0` for all `z : HS d`. -/
theorem re_inner_self_of_skewAdjoint {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : M ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ)) (z : HS d) :
    (inner ℂ z (M.toEuclideanLin z)).re = 0 := by
  have hskew_mat : Mᴴ = -M := by
    simpa [Matrix.star_eq_conjTranspose] using skewAdjoint.mem_iff.mp hM
  have hskew : ∀ α β : Fin d, starRingEnd ℂ (M α β) = -M β α := fun α β ↦ by
    have h := congr_fun (congr_fun hskew_mat β) α
    simpa [Matrix.conjTranspose_apply, Matrix.neg_apply] using h
  have hsum : (inner ℂ z (M.toEuclideanLin z)).re =
      ∑ α : Fin d, ∑ β : Fin d, (starRingEnd ℂ (z α) * M α β * z β).re := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmulVec : (M.toEuclideanLin z) α = (M *ᵥ z.ofLp) α := rfl
    rw [hmulVec, RCLike.inner_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp [mul_assoc, mul_left_comm, mul_comm]
  have hswap : (∑ α : Fin d, ∑ β : Fin d, (starRingEnd ℂ (z α) * M α β * z β).re) =
      - ∑ α : Fin d, ∑ β : Fin d, (starRingEnd ℂ (z α) * M α β * z β).re := by
    calc
      (∑ α : Fin d, ∑ β : Fin d, (starRingEnd ℂ (z α) * M α β * z β).re)
          = ∑ α : Fin d, ∑ β : Fin d, (starRingEnd ℂ (z β) * M β α * z α).re := by
            rw [Finset.sum_comm]
      _ = ∑ α : Fin d, ∑ β : Fin d, -(starRingEnd ℂ (z α) * M α β * z β).re := by
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            have hterm : starRingEnd ℂ (starRingEnd ℂ (z β) * M β α * z α) =
                -(starRingEnd ℂ (z α) * M α β * z β) := by
              rw [map_mul, map_mul, starRingEnd_self_apply, hskew β α]
              ring
            calc
              (starRingEnd ℂ (z β) * M β α * z α).re
                  = (starRingEnd ℂ (starRingEnd ℂ (z β) * M β α * z α)).re :=
                    (Complex.conj_re _).symm
              _ = (-(starRingEnd ℂ (z α) * M α β * z β)).re := by rw [hterm]
              _ = -(starRingEnd ℂ (z α) * M α β * z β).re := Complex.neg_re _
      _ = - ∑ α : Fin d, ∑ β : Fin d, (starRingEnd ℂ (z α) * M α β * z β).re := by
            simp
  linarith

/-- The inner product of `z j` with `lhsRHS κ₀ κ₁ a Ω z zτ j` has zero real part whenever `Ω j` is
skew-Hermitian. -/
theorem re_inner_lhsRHS_eq_zero (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (z zτ : Ensemble d N) (j : Fin N) :
    (inner ℂ (z j) (lhsRHS κ₀ κ₁ a Ω z zτ j)).re = 0 := by
  simp only [lhsRHS_apply, inner_add_right, Complex.add_re,
    re_inner_self_of_skewAdjoint (hΩ j) (z j), zero_add, inner_smul_right, inner_sum]
  have him_sum :
      (∑ x ∈ Finset.univ.erase j, ((a j x : ℝ) : ℂ) *
        (inner ℂ (z j) (zτ x) - starRingEnd ℂ (inner ℂ (z j) (zτ x)))).re = 0 := by
    rw [Complex.re_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hdiff : inner ℂ (z j) (zτ x) - starRingEnd ℂ (inner ℂ (z j) (zτ x)) =
        Complex.ofReal (2 * (inner ℂ (z j) (zτ x)).im) * Complex.I := by
      rw [Complex.sub_conj]
    rw [hdiff, mul_left_comm, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    simp
  have hself : inner ℂ (z j) (z j) = Complex.ofReal (‖z j‖ ^ 2) := by simp
  have h1 : ∑ x ∈ Finset.univ.erase j,
      ((a j x : ℝ) : ℂ) * inner ℂ (z j) (inner ℂ (z j) (z j) • zτ x -
        inner ℂ (zτ x) (z j) • z j) =
      inner ℂ (z j) (z j) * ∑ x ∈ Finset.univ.erase j, ((a j x : ℝ) : ℂ) *
        (inner ℂ (z j) (zτ x) - starRingEnd ℂ (inner ℂ (z j) (zτ x))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [inner_sub_right, inner_smul_right, inner_smul_right, ← inner_conj_symm (z j) (zτ x),
      starRingEnd_self_apply]
    ring
  have h2 : ∑ x ∈ Finset.univ.erase j,
      ((a j x : ℝ) : ℂ) *
        ((inner ℂ (z j) (zτ x) - inner ℂ (zτ x) (z j)) * inner ℂ (z j) (z j)) =
      inner ℂ (z j) (z j) * ∑ x ∈ Finset.univ.erase j, ((a j x : ℝ) : ℂ) *
        (inner ℂ (z j) (zτ x) - starRingEnd ℂ (inner ℂ (z j) (zτ x))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← inner_conj_symm (z j) (zτ x), starRingEnd_self_apply]
    ring
  have hprod1 :
      (((κ₀ / (N : ℝ) : ℝ) : ℂ) *
        (inner ℂ (z j) (z j) * ∑ x ∈ Finset.univ.erase j, ((a j x : ℝ) : ℂ) *
          (inner ℂ (z j) (zτ x) - starRingEnd ℂ (inner ℂ (z j) (zτ x))))).re = 0 := by
    rw [hself, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, him_sum, mul_zero, zero_mul, sub_zero]
  have hprod2 :
      (((κ₁ / (N : ℝ) : ℝ) : ℂ) *
        (inner ℂ (z j) (z j) * ∑ x ∈ Finset.univ.erase j, ((a j x : ℝ) : ℂ) *
          (inner ℂ (z j) (zτ x) - starRingEnd ℂ (inner ℂ (z j) (zτ x))))).re = 0 := by
    rw [hself, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, him_sum, mul_zero, zero_mul, sub_zero]
  rw [h1, h2, hprod1, hprod2, add_zero]

/-- Conservation of modulus for the general delayed LHS system: if `Ω_j` are skew-Hermitian and
`‖φ t j‖ = 1` on `[-τ, 0]` (`0 ≤ τ`), then any global solution `z` satisfies `‖z t j‖ = 1` for all
`t ≥ 0` and `j`. -/
theorem norm_eq_one_of_isGlobalLHSSol (κ₀ κ₁ : ℝ) {d N : ℕ} (a : Fin N → Fin N → ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (hΩ : ∀ j : Fin N, Ω j ∈ skewAdjoint (Matrix (Fin d) (Fin d) ℂ))
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ)
    (hφ : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalLHSSol κ₀ κ₁ a Ω φ τ z)
    (j : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    ‖z t j‖ = 1 := by
  rw [isGlobalLHSSol_iff] at hz
  rcases hz with ⟨hinit, hcont, hderiv⟩
  have hderiv_sq : ∀ s ∈ Set.Ioi 0, HasDerivAt (fun u ↦ ‖z u j‖ ^ 2) 0 s := by
    intro s hs
    have hd_norm := hasDerivAt_norm_sq (hderiv j s hs)
    have hzero := re_inner_lhsRHS_eq_zero κ₀ κ₁ a Ω hΩ (z s) (z (s - τ)) j
    rw [hzero, mul_zero] at hd_norm
    exact hd_norm
  have hcont_sq : ContinuousOn (fun u ↦ ‖z u j‖ ^ 2) (Set.Ici 0) :=
    ((hcont j).mono (Set.Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))).norm.pow 2
  have hanti : AntitoneOn (fun u ↦ ‖z u j‖ ^ 2) (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) (hcont_sq.mono Icc_subset_Ici_self)
      (fun u (hu : u ∈ interior (Set.Icc 0 t)) ↦
        (hderiv_sq u (by rw [interior_Icc] at hu; exact hu.1)).differentiableAt
          |>.differentiableWithinAt)
      (fun u (hu : u ∈ interior (Set.Icc 0 t)) ↦ by
        rw [(hderiv_sq u (by rw [interior_Icc] at hu; exact hu.1)).deriv])
  have hmono : MonotoneOn (fun u ↦ ‖z u j‖ ^ 2) (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t) (hcont_sq.mono Icc_subset_Ici_self)
      (fun u (hu : u ∈ interior (Set.Icc 0 t)) ↦
        (hderiv_sq u (by rw [interior_Icc] at hu; exact hu.1)).differentiableAt
          |>.differentiableWithinAt)
      (fun u (hu : u ∈ interior (Set.Icc 0 t)) ↦ by
        rw [(hderiv_sq u (by rw [interior_Icc] at hu; exact hu.1)).deriv])
  have hsq_eq : ‖z t j‖ ^ 2 = ‖z 0 j‖ ^ 2 :=
    le_antisymm (hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)
      (hmono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht)
  have hz0 : ‖z 0 j‖ = 1 := by
    rw [hinit 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩]
    exact hφ j 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩
  rw [hz0, one_pow] at hsq_eq
  nlinarith [norm_nonneg (z t j)]

/-- Conservation of modulus for global solutions to the close-to-SL delayed LHS system. -/
theorem norm_eq_one_of_isGlobalCloseSLLHSSol (κ₀ κtilde : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ)
    (hφ : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalCloseSLLHSSol κ₀ κtilde φ τ z)
    (j : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    ‖z t j‖ = 1 := by
  have hz_lhs : IsGlobalLHSSol κ₀ (κtilde - κ₀ / 2) (fun _ _ ↦ 1) (fun _ ↦ 0) φ τ z := by
    rw [isGlobalLHSSol_iff]
    rw [isGlobalCloseSLLHSSol_iff] at hz
    rcases hz with ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun k s hs ↦ ?_⟩
    have heq := lhsRHS_complete_eq_closeSLRHS κ₀ (κtilde - κ₀ / 2) (z s) (z (s - τ))
    have hring : κ₀ / 2 + (κtilde - κ₀ / 2) = κtilde := by ring
    rw [hring] at heq
    rw [heq]
    exact h3 k s hs
  exact norm_eq_one_of_isGlobalLHSSol κ₀ (κtilde - κ₀ / 2) (fun _ _ ↦ 1) (fun _ ↦ 0)
    (fun _ ↦ zero_mem _) φ τ hτ hφ hz_lhs j t ht

/-- Conservation of modulus for global solutions to the Stuart–Landau delayed LHS system. -/
theorem norm_eq_one_of_isGlobalSLLHSSol (κ₀ : ℝ) {d N : ℕ}
    (φ : ℝ → Ensemble d N) (τ : ℝ) (hτ : 0 ≤ τ)
    (hφ : ∀ j : Fin N, ∀ t ∈ Set.Icc (-τ) 0, ‖φ t j‖ = 1)
    {z : ℝ → Ensemble d N} (hz : IsGlobalSLLHSSol κ₀ φ τ z)
    (j : Fin N) (t : ℝ) (ht : 0 ≤ t) :
    ‖z t j‖ = 1 := by
  have hz_close : IsGlobalCloseSLLHSSol κ₀ 0 φ τ z := by
    rw [isGlobalCloseSLLHSSol_iff]
    rw [isGlobalSLLHSSol_iff] at hz
    rcases hz with ⟨h1, h2, h3⟩
    have hnorm : ∀ k : Fin N, ∀ s : ℝ, 0 ≤ s → ‖z s k‖ = 1 := by
      intro k s hs
      have hre_deriv : ∀ u ∈ Set.Ioi 0,
          HasDerivAt (fun r ↦ ‖z r k‖ ^ 2 - 1)
            ((-2 * (κ₀ / (N : ℝ)) *
              ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) *
              (‖z u k‖ ^ 2 - 1)) u := by
        intro u hu
        have hnsq := (hasDerivAt_norm_sq (h3 k u hu)).sub_const (1 : ℝ)
        have hre : 2 * (inner ℂ (z u k) (slRHS κ₀ (z u) (z (u - τ)) k)).re =
            (-2 * (κ₀ / (N : ℝ)) *
              ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) *
              (‖z u k‖ ^ 2 - 1) := by
          simp only [slRHS_apply, inner_smul_right, inner_sum]
          have hself : inner ℂ (z u k) (z u k) = Complex.ofReal (‖z u k‖ ^ 2) := by simp
          have hre_k : ∀ x : Fin N,
              (inner ℂ (z u k) (z (u - τ) x)).re = (inner ℂ (z (u - τ) x) (z u k)).re := by
            intro x
            have hconj := inner_conj_symm (𝕜 := ℂ) (z (u - τ) x) (z u k)
            rw [← hconj, Complex.conj_re]
          have hsum_re :
              (∑ x ∈ Finset.univ.erase k,
                inner ℂ (z u k) (z (u - τ) x -
                  ((Complex.re (inner ℂ (z (u - τ) x) (z u k)) : ℝ) : ℂ) • z u k)).re =
              (1 - ‖z u k‖ ^ 2) *
                ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re := by
            rw [Complex.re_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [inner_sub_right, inner_smul_right, hself, Complex.sub_re, hre_k x]
            have hmul : (((Complex.re (inner ℂ (z (u - τ) x) (z u k)) : ℝ) : ℂ) *
                Complex.ofReal (‖z u k‖ ^ 2)) =
                Complex.ofReal ((inner ℂ (z (u - τ) x) (z u k)).re * ‖z u k‖ ^ 2) := by
              rw [← Complex.ofReal_mul]
            rw [hmul, Complex.ofReal_re]
            ring
          have hprod : (((κ₀ / (N : ℝ) : ℝ) : ℂ) *
              ∑ x ∈ Finset.univ.erase k,
                inner ℂ (z u k) (z (u - τ) x -
                  ((Complex.re (inner ℂ (z (u - τ) x) (z u k)) : ℝ) : ℂ) • z u k)).re =
              (κ₀ / (N : ℝ)) *
                ((1 - ‖z u k‖ ^ 2) *
                  ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) := by
            rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
              sub_zero, hsum_re]
          rw [hprod]
          ring
        rw [hre] at hnsq
        exact hnsq
      have hcont_z : ContinuousOn z (Set.Icc (-τ) s) :=
        (continuousOn_pi.mpr h2).mono Icc_subset_Ici_self
      obtain ⟨M_all, hM_all⟩ :=
        (isCompact_Icc (a := -τ) (b := s)).exists_bound_of_continuousOn hcont_z
      have hM_nonneg : 0 ≤ M_all :=
        le_trans (norm_nonneg _) (hM_all (-τ) ⟨le_rfl, by linarith⟩)
      set K : ℝ := 2 * |κ₀ / (N : ℝ)| * ((N : ℝ) * (M_all * M_all)) + 1
      have hc_le : ∀ u ∈ Set.Icc 0 s,
          (-2 * (κ₀ / (N : ℝ)) *
            ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) ≤ K := by
        intro u hu
        have hsum_le :
            |∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re| ≤
              (N : ℝ) * (M_all * M_all) := by
          calc
            |∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re|
                ≤ ∑ x ∈ Finset.univ.erase k, |(inner ℂ (z (u - τ) x) (z u k)).re| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _x ∈ Finset.univ.erase k, M_all * M_all := by
                  refine Finset.sum_le_sum fun x _ ↦ ?_
                  calc
                    |(inner ℂ (z (u - τ) x) (z u k)).re|
                        ≤ ‖inner ℂ (z (u - τ) x) (z u k)‖ := Complex.abs_re_le_norm _
                    _ ≤ ‖z (u - τ) x‖ * ‖z u k‖ := norm_inner_le_norm _ _
                    _ ≤ M_all * M_all := by
                        refine mul_le_mul ?_ ?_ (norm_nonneg _) hM_nonneg
                        · exact le_trans (norm_le_pi_norm (z (u - τ)) x)
                            (hM_all (u - τ) ⟨by linarith [hu.1], by linarith [hu.2]⟩)
                        · exact le_trans (norm_le_pi_norm (z u) k)
                            (hM_all u ⟨by linarith [hu.1], hu.2⟩)
            _ = ((Finset.univ.erase k).card : ℝ) * (M_all * M_all) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) * (M_all * M_all) := by
                  refine mul_le_mul_of_nonneg_right ?_ (mul_self_nonneg M_all)
                  exact_mod_cast Finset.card_erase_le.trans_eq (Finset.card_fin N)
        have habs_mul :
            |-2 * (κ₀ / (N : ℝ)) *
                ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re| =
              2 * |κ₀ / (N : ℝ)| *
                |∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re| := by
          rw [abs_mul, abs_mul]
          norm_num
        have h1 : (-2 * (κ₀ / (N : ℝ)) *
            ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) ≤
            2 * |κ₀ / (N : ℝ)| *
              |∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re| := by
          rw [← habs_mul]; exact le_abs_self _
        have h2' : 2 * |κ₀ / (N : ℝ)| *
            |∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re| ≤
            2 * |κ₀ / (N : ℝ)| * ((N : ℝ) * (M_all * M_all)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        linarith
      let V : ℝ → ℝ := fun r ↦ Real.exp (-2 * K * r) * (‖z r k‖ ^ 2 - 1) ^ 2
      have hV_deriv : ∀ u ∈ Set.Ioo 0 s,
          HasDerivAt V
            (2 * Real.exp (-2 * K * u) *
              ((-2 * (κ₀ / (N : ℝ)) *
                ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) - K) *
              (‖z u k‖ ^ 2 - 1) ^ 2) u := by
        intro u hu
        have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * K * r))
            (Real.exp (-2 * K * u) * (-2 * K)) u := by
          simpa using ((hasDerivAt_id u).const_mul (-2 * K)).exp
        have hsq : HasDerivAt (fun r ↦ (‖z r k‖ ^ 2 - 1) ^ 2)
            (2 * (‖z u k‖ ^ 2 - 1) ^ 1 *
              ((-2 * (κ₀ / (N : ℝ)) *
                ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) *
                (‖z u k‖ ^ 2 - 1))) u :=
          (hre_deriv u hu.1).pow 2
        refine (hexp.mul hsq).congr_deriv ?_
        ring
      have hV_cont : ContinuousOn V (Set.Icc 0 s) := by
        refine Continuous.continuousOn
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)) |>.mul ?_
        exact ((((h2 k).mono (Set.Ici_subset_Ici.mpr (neg_nonpos.mpr hτ))).norm.pow 2).sub
          continuousOn_const).pow 2 |>.mono Icc_subset_Ici_self
      have hV_anti : AntitoneOn V (Set.Icc 0 s) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hV_cont
          (fun u hu ↦
            (hV_deriv u (by simpa [interior_Icc] using hu)).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ ?_)
        have hu' : u ∈ Set.Ioo 0 s := by simpa [interior_Icc] using hu
        rw [(hV_deriv u hu').deriv]
        have hck : (-2 * (κ₀ / (N : ℝ)) *
            ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) - K ≤ 0 :=
          sub_nonpos.mpr (hc_le u ⟨hu'.1.le, hu'.2.le⟩)
        have hexp_pos : 0 < Real.exp (-2 * K * u) := Real.exp_pos _
        have hsq_nonneg : 0 ≤ (‖z u k‖ ^ 2 - 1) ^ 2 := sq_nonneg _
        have hmul_nonpos :
            ((-2 * (κ₀ / (N : ℝ)) *
              ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) - K) *
              (‖z u k‖ ^ 2 - 1) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hck hsq_nonneg
        have hmul_nonpos2 :
            2 * Real.exp (-2 * K * u) *
              (((-2 * (κ₀ / (N : ℝ)) *
                ∑ x ∈ Finset.univ.erase k, (inner ℂ (z (u - τ) x) (z u k)).re) - K) *
                (‖z u k‖ ^ 2 - 1) ^ 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hmul_nonpos
        linarith
      have hVs_le : V s ≤ V 0 := hV_anti (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
      have hz0 : ‖z 0 k‖ = 1 := by
        rw [h1 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩]
        exact hφ k 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩
      have hV0 : V 0 = 0 := by simp [V, hz0]
      rw [hV0] at hVs_le
      have hVs_zero : (‖z s k‖ ^ 2 - 1) ^ 2 = 0 := by
        have h1' : Real.exp (-2 * K * s) * (‖z s k‖ ^ 2 - 1) ^ 2 ≤ 0 := hVs_le
        have hexp_pos : 0 < Real.exp (-2 * K * s) := Real.exp_pos _
        nlinarith [sq_nonneg (‖z s k‖ ^ 2 - 1)]
      have hsq1 : ‖z s k‖ ^ 2 = 1 := by nlinarith
      nlinarith [norm_nonneg (z s k)]
    refine ⟨h1, h2, fun k s hs ↦ ?_⟩
    have hinner1 : inner ℂ (z s k) (z s k) = 1 := by
      have hself : inner ℂ (z s k) (z s k) = ((‖z s k‖ ^ 2 : ℝ) : ℂ) := by simp
      rw [hself, hnorm k s hs.le]
      norm_num
    have hclose0 : closeSLRHS κ₀ 0 (z s) (z (s - τ)) k = slRHS κ₀ (z s) (z (s - τ)) k := by
      simp only [closeSLRHS_apply, slRHS_apply, hinner1, one_smul, zero_div, Complex.ofReal_zero,
        zero_smul, add_zero]
    rw [hclose0]
    exact h3 k s hs
  exact norm_eq_one_of_isGlobalCloseSLLHSSol κ₀ 0 φ τ hτ hφ hz_close j t ht

end Papers.arxiv_2101_03451
