/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aryan Deshwal, Syrine Belakaria, Janardhan Rao Doppa, "Bayesian Optimization over Hybrid Spaces",
arXiv:2106.04682 (v1), https://arxiv.org/abs/2106.04682. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# HyBO Algorithm, GP Surrogate Posterior, and Real-World Benchmark Domains

Formalization of the Bayesian optimization loop, Gaussian process surrogate posterior,
hyperparameter marginalization, and real-world benchmark domains from *Bayesian Optimization over
Hybrid Spaces* (`arXiv:2106.04682v1`), proved under standard Lean axioms:

1. **Gaussian process surrogate and hyperparameter marginalization (§2, Eq. 4.12)**:
   regularized Gram matrix `gpGramMatrix`, positive definiteness under positive noise variance
   (`gpGramMatrix_posDef`) and under strict positive definiteness with nonnegative noise
   (`gpGramMatrix_posDef_of_isStrictlyPosDef`), posterior mean `gpPosteriorMean`, posterior
   variance `gpPosteriorVar` and its nonnegativity (`gpPosteriorVar_nonneg`), and marginalized
   acquisition function `marginalizedAF` (`marginalizedAF_const`).
2. **HyBO alternating acquisition loop (Algorithm 1, `files/related_work.tex:17-43`)**:
   alternating continuous-then-discrete acquisition step `hyboAlternatingStep`, dataset trajectory
   `hyboRun` (allowing an arbitrary per-iteration discrete initialization `seedDisc : ℕ → Xd`),
   incumbent value `hyboBestValue` with monotonicity `hyboBestValue_mono`, and incumbent
   maximizer `hyboBestPair` / `hyboBestPoint` with membership and optimality theorems.
3. **Real-world benchmark domains and objectives (Appendix B.1)**:
   pressure vessel, welded beam, speed reducer, robot pushing, environmental calibration, and
   hyper-parameter optimization domains, analytical objectives, and nonemptiness witnesses.

## Main declarations

* `Papers.arxiv_2106_04682.gpGramMatrix`, `Papers.arxiv_2106_04682.gpGramMatrix_posDef`,
  `Papers.arxiv_2106_04682.gpGramMatrix_posDef_of_isStrictlyPosDef`
* `Papers.arxiv_2106_04682.gpPosteriorMean`, `Papers.arxiv_2106_04682.gpPosteriorVar`,
  `Papers.arxiv_2106_04682.gpPosteriorVar_nonneg`
* `Papers.arxiv_2106_04682.marginalizedAF`, `Papers.arxiv_2106_04682.marginalizedAF_const`
* `Papers.arxiv_2106_04682.hyboAlternatingStep`, `Papers.arxiv_2106_04682.hyboRun`,
  `Papers.arxiv_2106_04682.hyboBestValue`, `Papers.arxiv_2106_04682.hyboBestValue_mono`,
  `Papers.arxiv_2106_04682.hyboBestPair`, `Papers.arxiv_2106_04682.hyboBestPoint`
* `Papers.arxiv_2106_04682.pressureVesselDomain`, `Papers.arxiv_2106_04682.pressureVesselObj`,
  `Papers.arxiv_2106_04682.weldedBeamDomain`, `Papers.arxiv_2106_04682.weldedBeamObj`,
  `Papers.arxiv_2106_04682.speedReducerDomain`, `Papers.arxiv_2106_04682.speedReducerObj`,
  `Papers.arxiv_2106_04682.robotPushingDomain`,
  `Papers.arxiv_2106_04682.environmentalCalibrationDomain`,
  `Papers.arxiv_2106_04682.hpoDomain`

## Source correspondence

* `files/related_work.tex`:
  - §2 and Algorithm 1 (`lines 17–43`): `gpGramMatrix`, `gpGramMatrix_posDef`,
    `gpGramMatrix_posDef_of_isStrictlyPosDef`, `gpPosteriorMean`, `gpPosteriorVar`,
    `gpPosteriorVar_nonneg`, `hyboAlternatingStep`, `hyboRun`, `hyboBestValue`, `hyboBestPair`,
    `hyboBestPoint`.
* `files/technical_section.tex`:
  - Eq. (4.12) (`line 103`): `marginalizedAF`, `marginalizedAF_const`.
* `files/appendix.tex`:
  - §B.1 real-world benchmarks: `pressureVesselDomain`, `pressureVesselObj`, `weldedBeamDomain`,
    `weldedBeamObj`, `speedReducerDomain`, `speedReducerObj`, `robotPushingDomain`,
    `environmentalCalibrationDomain`, `hpoDomain`, and their nonemptiness theorems.
-/

public section

namespace Papers.arxiv_2106_04682

open Finset Matrix MeasureTheory Real
open scoped BigOperators MatrixOrder

/-! ### 1. HyBO Algorithm, GP Surrogate Posterior, and Hyperparameter Marginalization -/

section HyBOAlgorithm

/-- Noisy Gaussian process Gram matrix `K(xᵢ, xⱼ) + λ δᵢⱼ` over `N` observations. -/
noncomputable def gpGramMatrix {X : Type*} (K : X → X → ℝ) {N : ℕ} (xs : Fin N → X)
    (noiseSq : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (Matrix.of fun i j ↦ K (xs i) (xs j)) + noiseSq • (1 : Matrix (Fin N) (Fin N) ℝ)

/-- Definitional expansion of `gpGramMatrix`. -/
theorem gpGramMatrix_def {X : Type*} (K : X → X → ℝ) {N : ℕ} (xs : Fin N → X)
    (noiseSq : ℝ) :
    gpGramMatrix K xs noiseSq =
      (Matrix.of fun i j ↦ K (xs i) (xs j)) + noiseSq • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  unfold gpGramMatrix
  rfl

/-- Whenever `K` is positive semidefinite and observation noise variance `noiseSq > 0`, the
regularized GP Gram matrix is strictly positive definite and hence invertible. -/
theorem gpGramMatrix_posDef {X : Type*} {K : X → X → ℝ} (hK : Matrix.PosSemidef K) {N : ℕ}
    (xs : Fin N → X) {noiseSq : ℝ} (hnoise : 0 < noiseSq) :
    (gpGramMatrix K xs noiseSq).PosDef := by
  have hsub : (Matrix.of fun i j ↦ K (xs i) (xs j)).PosSemidef := hK.submatrix xs
  have h1 : (noiseSq • (1 : Matrix (Fin N) (Fin N) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hnoise
  exact Matrix.PosDef.posSemidef_add hsub h1

/-- Whenever `K` is strictly positive definite, observation inputs `xs` are pairwise distinct,
and observation noise variance satisfies `0 ≤ noiseSq`, the GP Gram matrix is strictly positive
definite and hence invertible. -/
theorem gpGramMatrix_posDef_of_isStrictlyPosDef {X : Type*} {K : X → X → ℝ}
    (hK : Matrix.IsStrictlyPosDef K) {N : ℕ} {xs : Fin N → X} (hxs : Function.Injective xs)
    {noiseSq : ℝ} (hnoise : 0 ≤ noiseSq) :
    (gpGramMatrix K xs noiseSq).PosDef := by
  have hsub : (Matrix.of fun i j ↦ K (xs i) (xs j)).PosDef := hK.posDef_submatrix hxs
  have h1 : (noiseSq • (1 : Matrix (Fin N) (Fin N) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hnoise
  exact hsub.add_posSemidef h1

/-- GP posterior mean `μ(x_*) = k_*ᵀ (K_XX + λ I)⁻¹ y` given observation inputs `xs`, targets
`ys`, kernel `K`, and nugget `noiseSq`. -/
noncomputable def gpPosteriorMean {X : Type*} (K : X → X → ℝ) {N : ℕ} (xs : Fin N → X)
    (ys : Fin N → ℝ) (noiseSq : ℝ) (x : X) : ℝ :=
  let kStar : Fin N → ℝ := fun i ↦ K x (xs i)
  kStar ⬝ᵥ ((gpGramMatrix K xs noiseSq)⁻¹ *ᵥ ys)

/-- Definitional expansion of `gpPosteriorMean`. -/
theorem gpPosteriorMean_def {X : Type*} (K : X → X → ℝ) {N : ℕ} (xs : Fin N → X)
    (ys : Fin N → ℝ) (noiseSq : ℝ) (x : X) :
    gpPosteriorMean K xs ys noiseSq x =
      (fun i ↦ K x (xs i)) ⬝ᵥ ((gpGramMatrix K xs noiseSq)⁻¹ *ᵥ ys) := by
  unfold gpPosteriorMean
  rfl

/-- GP posterior variance `σ²(x_*) = k(x_*, x_*) - k_*ᵀ (K_XX + λ I)⁻¹ k_*`. -/
noncomputable def gpPosteriorVar {X : Type*} (K : X → X → ℝ) {N : ℕ} (xs : Fin N → X)
    (noiseSq : ℝ) (x : X) : ℝ :=
  let kStar : Fin N → ℝ := fun i ↦ K x (xs i)
  K x x - kStar ⬝ᵥ ((gpGramMatrix K xs noiseSq)⁻¹ *ᵥ kStar)

/-- Definitional expansion of `gpPosteriorVar`. -/
theorem gpPosteriorVar_def {X : Type*} (K : X → X → ℝ) {N : ℕ} (xs : Fin N → X)
    (noiseSq : ℝ) (x : X) :
    gpPosteriorVar K xs noiseSq x =
      K x x - (fun i ↦ K x (xs i)) ⬝ᵥ ((gpGramMatrix K xs noiseSq)⁻¹ *ᵥ fun i ↦ K x (xs i)) := by
  unfold gpPosteriorVar
  rfl

/-- For any positive semidefinite kernel `K` and positive noise variance `noiseSq > 0`, the GP
posterior variance `σ²(x)` is nonnegative at every query point `x`. -/
theorem gpPosteriorVar_nonneg {X : Type*} {K : X → X → ℝ} (hK : Matrix.PosSemidef K)
    {N : ℕ} (xs : Fin N → X) {noiseSq : ℝ} (hnoise : 0 < noiseSq) (x : X) :
    0 ≤ gpPosteriorVar K xs noiseSq x := by
  let A : Matrix (Fin N) (Fin N) ℝ := gpGramMatrix K xs noiseSq
  have hA : A.PosDef := gpGramMatrix_posDef hK xs hnoise
  let kStar : Fin N → ℝ := fun i ↦ K x (xs i)
  let w : Fin N → ℝ := A⁻¹ *ᵥ kStar
  have hAw : A *ᵥ w = kStar := by
    have hdet : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
    calc
      A *ᵥ w = (A * A⁻¹) *ᵥ kStar := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ kStar := by rw [Matrix.mul_nonsing_inv A hdet]
      _ = kStar := Matrix.one_mulVec kStar
  have hsym : ∀ y z : X, K y z = K z y := fun y z ↦ by
    have h : (Matrix.of K)ᴴ z y = (Matrix.of K) z y := congr_fun (congr_fun hK.isHermitian z) y
    simpa [Matrix.conjTranspose_apply, Matrix.of_apply] using h
  let f : Option (Fin N) → X := Option.elim' x xs
  let d : Option (Fin N) → ℝ := Option.elim' 0 fun _ ↦ noiseSq
  let M : Matrix (Option (Fin N)) (Option (Fin N)) ℝ :=
    (Matrix.of fun a b ↦ K (f a) (f b)) + Matrix.diagonal d
  have hdiag : (Matrix.diagonal d).PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun a ↦ ?_
    cases a with
    | none => exact le_rfl
    | some _ => exact hnoise.le
  have hM : M.PosSemidef := (hK.submatrix f).add hdiag
  let v : Option (Fin N) → ℝ := Option.elim' 1 fun i ↦ -w i
  have hquad : 0 ≤ star v ⬝ᵥ (M *ᵥ v) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 v
  have hMv_none : (M *ᵥ v) none = K x x - kStar ⬝ᵥ w := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option]
    simp only [M, f, d, v, kStar, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Option.elim'_none, Option.elim'_some, ↓reduceIte, add_zero, mul_one,
      reduceCtorEq, mul_neg, Finset.sum_neg_distrib]
    ring
  have hMv_some : ∀ i : Fin N, (M *ᵥ v) (some i) = 0 := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option]
    have hAi : (∑ j : Fin N, M (some i) (some j) * v (some j)) = -(A *ᵥ w) i := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [M, A, gpGramMatrix, f, d, v, Matrix.add_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, Option.elim'_some,
        Option.some.injEq, smul_eq_mul]
      by_cases hij : i = j
      · subst hij; simp [mul_neg]
      · simp [hij, mul_neg]
    rw [hAi, hAw]
    simp only [M, f, d, v, kStar, Matrix.add_apply, Matrix.of_apply, Matrix.diagonal_apply,
      Option.elim'_some, Option.elim'_none, reduceCtorEq, ↓reduceIte, add_zero, mul_one]
    rw [hsym (xs i) x]
    ring
  have hval : star v ⬝ᵥ (M *ᵥ v) = gpPosteriorVar K xs noiseSq x := by
    simp only [dotProduct, Fintype.sum_option, Pi.star_apply, star_trivial, hMv_none, hMv_some,
      mul_zero, Finset.sum_const_zero, add_zero, v, Option.elim'_none, one_mul]
    rfl
  rwa [hval] at hquad

/-- Marginalized acquisition function: `AF(x; D) = ∫ AF(x; D, θ) d p(θ | D)`. -/
noncomputable def marginalizedAF {X Θ : Type*} [MeasurableSpace Θ] (pPost : Measure Θ)
    (af : X → Θ → ℝ) (x : X) : ℝ :=
  ∫ θ : Θ, af x θ ∂pPost

/-- Definitional expansion of `marginalizedAF`. -/
theorem marginalizedAF_def {X Θ : Type*} [MeasurableSpace Θ] (pPost : Measure Θ)
    (af : X → Θ → ℝ) (x : X) :
    marginalizedAF pPost af x = ∫ θ : Θ, af x θ ∂pPost := by
  unfold marginalizedAF
  rfl

/-- Marginalizing a constant acquisition function against any probability posterior returns the
constant value. -/
theorem marginalizedAF_const {X Θ : Type*} [MeasurableSpace Θ] (pPost : Measure Θ)
    [IsProbabilityMeasure pPost] (c : ℝ) (x : X) :
    marginalizedAF pPost (fun _ _ ↦ c) x = c := by
  rw [marginalizedAF_def, MeasureTheory.integral_const, probReal_univ, one_smul]

/-- One alternating continuous-then-discrete acquisition step of HyBO: given current discrete seed
`x_d`, optimize over continuous `x_c`, then optimize over discrete `x_d'` conditioned on `x_c`. -/
def hyboAlternatingStep {Xd Xc : Type*}
    (optCont : (Xc → ℝ) → Xc) (optDisc : (Xd → ℝ) → Xd)
    (af : Xd × Xc → ℝ) (seedDisc : Xd) : Xd × Xc :=
  let xcNext := optCont fun xc ↦ af (seedDisc, xc)
  let xdNext := optDisc fun xd ↦ af (xd, xcNext)
  (xdNext, xcNext)

/-- Definitional expansion of `hyboAlternatingStep`. -/
theorem hyboAlternatingStep_def {Xd Xc : Type*}
    (optCont : (Xc → ℝ) → Xc) (optDisc : (Xd → ℝ) → Xd)
    (af : Xd × Xc → ℝ) (seedDisc : Xd) :
    hyboAlternatingStep optCont optDisc af seedDisc =
      (optDisc fun xd ↦ af (xd, optCont fun xc ↦ af (seedDisc, xc)),
        optCont fun xc ↦ af (seedDisc, xc)) := by
  unfold hyboAlternatingStep
  rfl

/-- Aggregate dataset trajectory of `T` iterations of HyBO: at step `t`, learns model/acquisition
from `D_t`, runs alternating subspace optimization from the per-iteration discrete seed
`seedDisc t` to pick `x_{t+1}`, evaluates `F x_{t+1}`, and appends `(x_{t+1}, F x_{t+1})`. -/
def hyboRun {Xd Xc M : Type*} (F : Xd × Xc → ℝ) (gpLearn : List ((Xd × Xc) × ℝ) → M)
    (acq : M → Xd × Xc → ℝ) (optCont : (Xc → ℝ) → Xc) (optDisc : (Xd → ℝ) → Xd)
    (seedDisc : ℕ → Xd) : ℕ → List ((Xd × Xc) × ℝ) → List ((Xd × Xc) × ℝ)
  | 0, D => D
  | t + 1, D =>
    let D' := hyboRun F gpLearn acq optCont optDisc seedDisc t D
    let model := gpLearn D'
    let xNext := hyboAlternatingStep optCont optDisc (acq model) (seedDisc t)
    (xNext, F xNext) :: D'

/-- Base case of `hyboRun`. -/
@[simp]
theorem hyboRun_zero {Xd Xc M : Type*} (F : Xd × Xc → ℝ)
    (gpLearn : List ((Xd × Xc) × ℝ) → M) (acq : M → Xd × Xc → ℝ)
    (optCont : (Xc → ℝ) → Xc) (optDisc : (Xd → ℝ) → Xd)
    (seedDisc : ℕ → Xd) (D : List ((Xd × Xc) × ℝ)) :
    hyboRun F gpLearn acq optCont optDisc seedDisc 0 D = D := by
  simp [hyboRun]

/-- Recursive step of `hyboRun`. -/
@[simp]
theorem hyboRun_succ {Xd Xc M : Type*} (F : Xd × Xc → ℝ)
    (gpLearn : List ((Xd × Xc) × ℝ) → M) (acq : M → Xd × Xc → ℝ)
    (optCont : (Xc → ℝ) → Xc) (optDisc : (Xd → ℝ) → Xd)
    (seedDisc : ℕ → Xd) (t : ℕ) (D : List ((Xd × Xc) × ℝ)) :
    hyboRun F gpLearn acq optCont optDisc seedDisc (t + 1) D =
      let D' := hyboRun F gpLearn acq optCont optDisc seedDisc t D
      let xNext := hyboAlternatingStep optCont optDisc (acq (gpLearn D')) (seedDisc t)
      (xNext, F xNext) :: D' := by
  rw [hyboRun]

/-- Definitional characterization of `hyboRun`. -/
theorem hyboRun_def {Xd Xc M : Type*} (F : Xd × Xc → ℝ)
    (gpLearn : List ((Xd × Xc) × ℝ) → M) (acq : M → Xd × Xc → ℝ)
    (optCont : (Xc → ℝ) → Xc) (optDisc : (Xd → ℝ) → Xd)
    (seedDisc : ℕ → Xd) (T : ℕ) (D : List ((Xd × Xc) × ℝ)) :
    hyboRun F gpLearn acq optCont optDisc seedDisc T D =
      match T with
      | 0 => D
      | t + 1 =>
        let D' := hyboRun F gpLearn acq optCont optDisc seedDisc t D
        let xNext := hyboAlternatingStep optCont optDisc (acq (gpLearn D')) (seedDisc t)
        (xNext, F xNext) :: D' := by
  cases T with
  | zero => exact hyboRun_zero F gpLearn acq optCont optDisc seedDisc D
  | succ t => exact hyboRun_succ F gpLearn acq optCont optDisc seedDisc t D

/-- Best observed objective value over a nonempty dataset `D` (returning `0` on `[]`). -/
def hyboBestValue {X : Type*} : List (X × ℝ) → ℝ
  | [] => 0
  | (_, y) :: [] => y
  | (_, y) :: t => max y (hyboBestValue t)

/-- Definitional characterization of `hyboBestValue`. -/
theorem hyboBestValue_def {X : Type*} (D : List (X × ℝ)) :
    hyboBestValue D =
      match D with
      | [] => 0
      | [(_, y)] => y
      | (_, y) :: q :: qs => max y (hyboBestValue (q :: qs)) := by
  cases D with
  | nil => simp [hyboBestValue]
  | cons p ps =>
    cases ps with
    | nil => simp [hyboBestValue]
    | cons q qs => simp [hyboBestValue]

/-- Along `hyboRun`, the best observed objective value is nondecreasing across iterations when the
initial dataset is nonempty. -/
theorem hyboBestValue_mono {Xd Xc M : Type*} (F : Xd × Xc → ℝ)
    (gpLearn : List ((Xd × Xc) × ℝ) → M) (acq : M → Xd × Xc → ℝ)
    (optCont : (Xc → ℝ) → Xc) (optDisc : (Xd → ℝ) → Xd)
    (seedDisc : ℕ → Xd) {D₀ : List ((Xd × Xc) × ℝ)} (hD₀ : D₀ ≠ []) (t : ℕ) :
    hyboBestValue (hyboRun F gpLearn acq optCont optDisc seedDisc t D₀) ≤
      hyboBestValue (hyboRun F gpLearn acq optCont optDisc seedDisc (t + 1) D₀) := by
  have hne : ∀ k, hyboRun F gpLearn acq optCont optDisc seedDisc k D₀ ≠ [] := by
    intro k
    induction k with
    | zero => exact hD₀
    | succ k _ => simp [hyboRun]
  rw [hyboRun]
  cases h : hyboRun F gpLearn acq optCont optDisc seedDisc t D₀ with
  | nil => exact absurd h (hne t)
  | cons p ps =>
    cases ps with
    | nil => exact le_max_right _ _
    | cons q qs => exact le_max_right _ _

/-- Incumbent observation pair `(x_best, y_best)` achieving the maximum observed objective value in
`D`, defaulting to `(x₀, 0)` on the empty dataset. -/
noncomputable def hyboBestPair {X : Type*} (x₀ : X) : List (X × ℝ) → X × ℝ
  | [] => (x₀, 0)
  | [p] => p
  | p :: q :: qs =>
    let best := hyboBestPair x₀ (q :: qs)
    if best.2 ≤ p.2 then p else best

/-- Definitional characterization of `hyboBestPair`. -/
theorem hyboBestPair_def {X : Type*} (x₀ : X) (D : List (X × ℝ)) :
    hyboBestPair x₀ D =
      match D with
      | [] => (x₀, 0)
      | [p] => p
      | p :: q :: qs =>
        let best := hyboBestPair x₀ (q :: qs)
        if best.2 ≤ p.2 then p else best := by
  cases D with
  | nil => simp [hyboBestPair]
  | cons p ps =>
    cases ps with
    | nil => simp [hyboBestPair]
    | cons q qs => simp [hyboBestPair]

/-- Incumbent design point `x_best = arg max_{(x_t, y_t) ∈ D} y_t`, defaulting to `x₀` on `[]`. -/
noncomputable def hyboBestPoint {X : Type*} (x₀ : X) (D : List (X × ℝ)) : X :=
  (hyboBestPair x₀ D).1

/-- Definitional expansion of `hyboBestPoint`. -/
theorem hyboBestPoint_def {X : Type*} (x₀ : X) (D : List (X × ℝ)) :
    hyboBestPoint x₀ D = (hyboBestPair x₀ D).1 := by
  unfold hyboBestPoint
  rfl

/-- On any nonempty dataset `D`, the objective value of `hyboBestPair` coincides with
`hyboBestValue D`. -/
theorem hyboBestPair_snd_eq_hyboBestValue {X : Type*} (x₀ : X) {D : List (X × ℝ)}
    (hD : D ≠ []) : (hyboBestPair x₀ D).2 = hyboBestValue D := by
  induction D with
  | nil => exact absurd rfl hD
  | cons p ps ih =>
    cases ps with
    | nil => rfl
    | cons q qs =>
      have hih : (hyboBestPair x₀ (q :: qs)).2 = hyboBestValue (q :: qs) :=
        ih (List.cons_ne_nil q qs)
      simp only [hyboBestPair, hyboBestValue]
      split_ifs with h
      · rw [← hih, max_eq_left h]
      · rw [← hih, max_eq_right (le_of_not_ge h)]

/-- On any nonempty dataset `D`, the incumbent pair returned by `hyboBestPair` belongs to `D`. -/
theorem hyboBestPair_mem {X : Type*} (x₀ : X) {D : List (X × ℝ)} (hD : D ≠ []) :
    hyboBestPair x₀ D ∈ D := by
  induction D with
  | nil => exact absurd rfl hD
  | cons p ps ih =>
    cases ps with
    | nil => exact List.mem_singleton_self p
    | cons q qs =>
      simp only [hyboBestPair]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (ih (List.cons_ne_nil q qs))

/-- Every observed pair `p ∈ D` has objective value at most the value of `hyboBestPair x₀ D`. -/
theorem hyboBestPair_ge_of_mem {X : Type*} (x₀ : X) {D : List (X × ℝ)} {p : X × ℝ}
    (hp : p ∈ D) : p.2 ≤ (hyboBestPair x₀ D).2 := by
  induction D with
  | nil => cases hp
  | cons a as ih =>
    cases as with
    | nil =>
      rw [List.mem_singleton.mp hp]
      exact le_rfl
    | cons b bs =>
      simp only [hyboBestPair]
      rcases List.mem_cons.mp hp with rfl | hp'
      · split_ifs with h
        · exact le_rfl
        · exact le_of_not_ge h
      · have hle : p.2 ≤ (hyboBestPair x₀ (b :: bs)).2 := ih hp'
        split_ifs with h
        · exact le_trans hle h
        · exact hle

end HyBOAlgorithm

/-! ### 2. Real-World Benchmark Domains and Objective Functions -/

section RealWorldBenchmarks

/-- Pressure vessel design domain: shell/head thicknesses in `{1, ..., 100}` and
radius/length in `[10, 200] × [10, 240]`. -/
def pressureVesselDomain : Set ((ℕ × ℕ) × (ℝ × ℝ)) :=
  {x | x.1.1 ∈ Set.Icc 1 100 ∧ x.1.2 ∈ Set.Icc 1 100 ∧
    x.2.1 ∈ Set.Icc 10 200 ∧ x.2.2 ∈ Set.Icc 10 240}

/-- Definitional characterization of `pressureVesselDomain`. -/
theorem pressureVesselDomain_def :
    pressureVesselDomain =
      {x : (ℕ × ℕ) × (ℝ × ℝ) | x.1.1 ∈ Set.Icc 1 100 ∧ x.1.2 ∈ Set.Icc 1 100 ∧
        x.2.1 ∈ Set.Icc 10 200 ∧ x.2.2 ∈ Set.Icc 10 240} := by
  unfold pressureVesselDomain
  rfl

/-- Pressure vessel cost objective function. -/
noncomputable def pressureVesselObj (x : (ℕ × ℕ) × (ℝ × ℝ)) : ℝ :=
  0.6224 * (x.1.1 : ℝ) * x.2.1 * x.2.2 + 1.7781 * (x.1.2 : ℝ) * x.2.1 ^ 2 +
    3.1661 * (x.1.1 : ℝ) ^ 2 * x.2.2 + 19.84 * (x.1.1 : ℝ) ^ 2 * x.2.1

/-- Definitional expansion of `pressureVesselObj`. -/
theorem pressureVesselObj_def (x : (ℕ × ℕ) × (ℝ × ℝ)) :
    pressureVesselObj x =
      0.6224 * (x.1.1 : ℝ) * x.2.1 * x.2.2 + 1.7781 * (x.1.2 : ℝ) * x.2.1 ^ 2 +
        3.1661 * (x.1.1 : ℝ) ^ 2 * x.2.2 + 19.84 * (x.1.1 : ℝ) ^ 2 * x.2.1 := by
  unfold pressureVesselObj
  rfl

/-- Welded beam design domain: `(x₁ ∈ {0, 1}, x₂ ∈ Fin 4)` discrete and
`(x₃ ∈ [0.0625, 2], x₄ ∈ [0, 20], x₅ ∈ [2, 20], x₆ ∈ [0.0625, 2])` continuous. -/
def weldedBeamDomain : Set ((Fin 2 × Fin 4) × (ℝ × ℝ × ℝ × ℝ)) :=
  {x | x.2.1 ∈ Set.Icc 0.0625 2 ∧ x.2.2.1 ∈ Set.Icc 0 20 ∧
    x.2.2.2.1 ∈ Set.Icc 2 20 ∧ x.2.2.2.2 ∈ Set.Icc 0.0625 2}

/-- Definitional characterization of `weldedBeamDomain`. -/
theorem weldedBeamDomain_def :
    weldedBeamDomain =
      {x : (Fin 2 × Fin 4) × (ℝ × ℝ × ℝ × ℝ) | x.2.1 ∈ Set.Icc 0.0625 2 ∧
        x.2.2.1 ∈ Set.Icc 0 20 ∧ x.2.2.2.1 ∈ Set.Icc 2 20 ∧ x.2.2.2.2 ∈ Set.Icc 0.0625 2} := by
  unfold weldedBeamDomain
  rfl

/-- Welded beam fabrication cost objective parametrized by material constants
`G₁ G₂ L : Fin 4 → ℝ`. -/
noncomputable def weldedBeamObj (G₁ G₂ L : Fin 4 → ℝ)
    (x : (Fin 2 × Fin 4) × (ℝ × ℝ × ℝ × ℝ)) : ℝ :=
  (1 + G₁ x.1.2) * ((x.1.1 : ℝ) * x.2.2.2.1 + x.2.2.1) * x.2.1 ^ 2 +
    G₂ x.1.2 * x.2.2.2.1 * x.2.2.2.2 * (L x.1.2 + x.2.2.1)

/-- Definitional expansion of `weldedBeamObj`. -/
theorem weldedBeamObj_def (G₁ G₂ L : Fin 4 → ℝ)
    (x : (Fin 2 × Fin 4) × (ℝ × ℝ × ℝ × ℝ)) :
    weldedBeamObj G₁ G₂ L x =
      (1 + G₁ x.1.2) * ((x.1.1 : ℝ) * x.2.2.2.1 + x.2.2.1) * x.2.1 ^ 2 +
        G₂ x.1.2 * x.2.2.2.1 * x.2.2.2.2 * (L x.1.2 + x.2.2.1) := by
  unfold weldedBeamObj
  rfl

/-- Speed reducer design domain: pinion teeth `x₁ ∈ {17, ..., 28}` and six
continuous geometry variables. -/
def speedReducerDomain : Set (ℕ × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) :=
  {x | x.1 ∈ Set.Icc 17 28 ∧ x.2.1 ∈ Set.Icc 2.6 3.6 ∧ x.2.2.1 ∈ Set.Icc 0.7 0.8 ∧
    x.2.2.2.1 ∈ Set.Icc 7.3 8.3 ∧ x.2.2.2.2.1 ∈ Set.Icc 0.7 0.8 ∧
    x.2.2.2.2.2.1 ∈ Set.Icc 2.9 3.9 ∧ x.2.2.2.2.2.2 ∈ Set.Icc 5 5.5}

/-- Definitional characterization of `speedReducerDomain`. -/
theorem speedReducerDomain_def :
    speedReducerDomain =
      {x : ℕ × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) | x.1 ∈ Set.Icc 17 28 ∧ x.2.1 ∈ Set.Icc 2.6 3.6 ∧
        x.2.2.1 ∈ Set.Icc 0.7 0.8 ∧ x.2.2.2.1 ∈ Set.Icc 7.3 8.3 ∧
        x.2.2.2.2.1 ∈ Set.Icc 0.7 0.8 ∧ x.2.2.2.2.2.1 ∈ Set.Icc 2.9 3.9 ∧
        x.2.2.2.2.2.2 ∈ Set.Icc 5 5.5} := by
  unfold speedReducerDomain
  rfl

/-- Speed reducer weight objective function. -/
noncomputable def speedReducerObj (x : ℕ × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) : ℝ :=
  let x₁ : ℝ := (x.1 : ℝ)
  let x₂ := x.2.1
  let x₃ := x.2.2.1
  let x₄ := x.2.2.2.1
  let x₅ := x.2.2.2.2.1
  let x₆ := x.2.2.2.2.2.1
  let x₇ := x.2.2.2.2.2.2
  0.79 * x₂ * x₃ ^ 2 * (3.33 * x₁ ^ 3 + 14.93 * x₁ - 43.09) -
    1.51 * x₂ * (x₆ ^ 2 + x₇ ^ 2) + 7.48 * (x₆ ^ 3 + x₇ ^ 3) +
    0.79 * (x₄ * x₆ ^ 2 + x₅ * x₇ ^ 2)

/-- Definitional expansion of `speedReducerObj`. -/
theorem speedReducerObj_def (x : ℕ × (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ)) :
    speedReducerObj x =
      0.79 * x.2.1 * x.2.2.1 ^ 2 * (3.33 * (x.1 : ℝ) ^ 3 + 14.93 * (x.1 : ℝ) - 43.09) -
        1.51 * x.2.1 * (x.2.2.2.2.2.1 ^ 2 + x.2.2.2.2.2.2 ^ 2) +
        7.48 * (x.2.2.2.2.2.1 ^ 3 + x.2.2.2.2.2.2 ^ 3) +
        0.79 * (x.2.2.2.1 * x.2.2.2.2.2.1 ^ 2 + x.2.2.2.2.1 * x.2.2.2.2.2.2 ^ 2) := by
  unfold speedReducerObj
  rfl

/-- Hybrid robot pushing domain (10 discrete + continuous orientation parameters in
`[0, 2π]`). -/
def robotPushingDomain : Set ((Fin 4 → ℤ) × (Fin 4 → ℤ) × (Fin 2 → ℕ) × (Fin 2 → ℝ)) :=
  {x | (∀ i, x.1 i ∈ Set.Icc (-5) 5) ∧ (∀ i, x.2.1 i ∈ Set.Icc (-10) 10) ∧
    (∀ i, x.2.2.1 i ∈ Set.Icc 2 30) ∧ (∀ i, x.2.2.2 i ∈ Set.Icc 0 (2 * Real.pi))}

/-- Definitional characterization of `robotPushingDomain`. -/
theorem robotPushingDomain_def :
    robotPushingDomain =
      {x : (Fin 4 → ℤ) × (Fin 4 → ℤ) × (Fin 2 → ℕ) × (Fin 2 → ℝ) |
        (∀ i, x.1 i ∈ Set.Icc (-5) 5) ∧ (∀ i, x.2.1 i ∈ Set.Icc (-10) 10) ∧
        (∀ i, x.2.2.1 i ∈ Set.Icc 2 30) ∧ (∀ i, x.2.2.2 i ∈ Set.Icc 0 (2 * Real.pi))} := by
  unfold robotPushingDomain
  rfl

/-- Calibration of environmental model domain: `Fin 284` discrete parameter and
three continuous parameters in `[7, 13] × [0.02, 0.12] × [0.01, 3]`. -/
def environmentalCalibrationDomain : Set (Fin 284 × (ℝ × ℝ × ℝ)) :=
  {x | x.2.1 ∈ Set.Icc 7 13 ∧ x.2.2.1 ∈ Set.Icc 0.02 0.12 ∧ x.2.2.2 ∈ Set.Icc 0.01 3}

/-- Definitional characterization of `environmentalCalibrationDomain`. -/
theorem environmentalCalibrationDomain_def :
    environmentalCalibrationDomain =
      {x : Fin 284 × (ℝ × ℝ × ℝ) |
        x.2.1 ∈ Set.Icc 7 13 ∧ x.2.2.1 ∈ Set.Icc 0.02 0.12 ∧ x.2.2.2 ∈ Set.Icc 0.01 3} := by
  unfold environmentalCalibrationDomain
  rfl

/-- Neural network hyper-parameter optimization domain: five discrete
hyperparameters (`14` hidden layer sizes, `4` activation functions, `9` batch sizes, `3` learning
rate schedules, `Bool` early stopping) and three continuous hyperparameters. -/
def hpoDomain : Set ((Fin 14 × Fin 4 × Fin 9 × Fin 3 × Bool) × (ℝ × ℝ × ℝ)) :=
  {x | x.2.1 ∈ Set.Icc 0.001 1 ∧ x.2.2.1 ∈ Set.Icc 0.5 1 ∧ x.2.2.2 ∈ Set.Icc 0.0001 1}

/-- Definitional characterization of `hpoDomain`. -/
theorem hpoDomain_def :
    hpoDomain =
      {x : (Fin 14 × Fin 4 × Fin 9 × Fin 3 × Bool) × (ℝ × ℝ × ℝ) |
        x.2.1 ∈ Set.Icc 0.001 1 ∧ x.2.2.1 ∈ Set.Icc 0.5 1 ∧ x.2.2.2 ∈ Set.Icc 0.0001 1} := by
  unfold hpoDomain
  rfl

/-- The pressure vessel design domain is nonempty. -/
theorem pressureVesselDomain_nonempty : pressureVesselDomain.Nonempty :=
  ⟨((1, 1), (10, 10)), by norm_num [pressureVesselDomain]⟩

/-- The welded beam design domain is nonempty. -/
theorem weldedBeamDomain_nonempty : weldedBeamDomain.Nonempty :=
  ⟨((0, 0), (0.0625, 0, 2, 0.0625)), by norm_num [weldedBeamDomain]⟩

/-- The speed reducer design domain is nonempty. -/
theorem speedReducerDomain_nonempty : speedReducerDomain.Nonempty :=
  ⟨(17, (2.6, 0.7, 7.3, 0.7, 2.9, 5)), by norm_num [speedReducerDomain]⟩

/-- The hybrid robot pushing domain is nonempty. -/
theorem robotPushingDomain_nonempty : robotPushingDomain.Nonempty :=
  ⟨(fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 2, fun _ ↦ 0), by
    refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ ?_⟩
    exact ⟨le_rfl, mul_nonneg (by norm_num) Real.pi_nonneg⟩⟩

/-- The environmental calibration domain is nonempty. -/
theorem environmentalCalibrationDomain_nonempty : environmentalCalibrationDomain.Nonempty :=
  ⟨(0, (7, 0.02, 0.01)), by norm_num [environmentalCalibrationDomain]⟩

/-- The neural network hyper-parameter optimization domain is nonempty. -/
theorem hpoDomain_nonempty : hpoDomain.Nonempty :=
  ⟨((0, 0, 0, 0, false), (0.001, 0.5, 0.0001)), by norm_num [hpoDomain]⟩

end RealWorldBenchmarks

end Papers.arxiv_2106_04682
