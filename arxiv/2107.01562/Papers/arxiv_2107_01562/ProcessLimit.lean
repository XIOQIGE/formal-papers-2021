module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Hanin, "Random neural networks in the
   infinite width limit as Gaussian processes", arXiv:2107.01562,
   https://arxiv.org/abs/2107.01562, DOI: https://doi.org/10.1214/23-aap1933. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Functional Gaussian Process Limit via Prokhorov and FDD Convergence

This module provides the self-contained functional-limit bridge on
`C(T, EuclideanSpace ℝ (Fin nOut))` turning tightness and convergence of finite-dimensional
distributions into weak convergence to a unique centered Gaussian process with i.i.d. coordinates
and prescribed positive-semidefinite covariance kernel `K`.

## Main declarations

- **Finite-dimensional evaluation and coordinate projection**:
  `Papers.«arxiv-2107.01562».evalRows` (with `_def`, `_apply`, `continuous_evalRows`,
  `measurable_evalRows`), `Papers.«arxiv-2107.01562».coordProj` (with `_def`, `_apply`,
  `continuous_coordProj`, `measurable_coordProj`).
- **Finite-dimensional determination of Borel probability measures**:
  `Papers.«arxiv-2107.01562».measure_eq_of_map_evalRows_eq`,
  `Papers.«arxiv-2107.01562».probabilityMeasure_eq_of_map_evalRows_eq`.
- **Gaussian process characterization from finite-dimensional distributions**:
  `Papers.«arxiv-2107.01562».isGaussianProcess_eval_of_map_evalRows_eq`,
  `Papers.«arxiv-2107.01562».isGaussianProcess_coord_of_map_evalRows_eq`,
  `Papers.«arxiv-2107.01562».integral_eval_coord_of_map_evalRows_eq`,
  `Papers.«arxiv-2107.01562».covariance_eval_coord_of_map_evalRows_eq`,
  `Papers.«arxiv-2107.01562».iIndepFun_coordProj_of_map_evalRows_eq`,
  `Papers.«arxiv-2107.01562».identDistrib_coordProj_of_map_evalRows_eq`,
  `Papers.«arxiv-2107.01562».isGaussianProcess_of_map_evalRows_eq`.
- **Main Prokhorov and FDD functional limit**:
  `Papers.«arxiv-2107.01562».existsUnique_tendsto_gaussianProcess_of_tight_of_fdd`.

## Source correspondence

Formalizes the weak-convergence assembly in `C(T, ℝ^{nOut})` combining tightness (Proposition
`P:tightness`) and convergence of finite-dimensional distributions (Proposition `P:fdd`) to
establish the functional Gaussian process limit in Theorem `T:NNGP` of Boris Hanin, *Random Neural
Networks in the Infinite Width Limit as Gaussian Processes*
(`NN_GP.tex`).

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2107_01562

/-! ### Finite-dimensional evaluation maps and coordinate projections -/

section EvaluationMaps

/-- Evaluate a continuous path `γ : C(T, EuclideanSpace ℝ (Fin nOut))` at a family of points
`x : ι → T`, arranging the outputs as `nOut` rows in `EuclideanSpace ℝ ι`. -/
def evalRows {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ} {ι : Type*}
    (x : ι → T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) :
    Fin nOut → EuclideanSpace ℝ ι :=
  fun i ↦ WithLp.toLp 2 fun α ↦ γ (x α) i

/-- Definitional unfolding of `evalRows`. -/
theorem evalRows_def {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ} {ι : Type*}
    (x : ι → T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) :
    evalRows x γ = fun i ↦ WithLp.toLp 2 fun α ↦ γ (x α) i :=
  rfl

/-- Pointwise evaluation of `evalRows` at coordinate `i` and sample index `α`. -/
@[simp, grind =]
theorem evalRows_apply {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ} {ι : Type*}
    (x : ι → T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) (i : Fin nOut) (α : ι) :
    evalRows x γ i α = γ (x α) i :=
  rfl

/-- `evalRows x` is continuous in the compact-open topology on `C(T, EuclideanSpace ℝ (Fin nOut))`
for any finite sample index type `ι`. -/
theorem continuous_evalRows {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ}
    {ι : Type*} [Finite ι] (x : ι → T) :
    Continuous (evalRows (T := T) (nOut := nOut) x) := by
  let := Fintype.ofFinite ι
  exact continuous_pi fun i ↦ (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun α ↦ (PiLp.continuous_apply 2 _ i).comp (continuous_eval_const (x α))

/-- `evalRows x` is Borel measurable on `C(T, EuclideanSpace ℝ (Fin nOut))` for any finite
sample index type `ι`. -/
theorem measurable_evalRows {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ}
    {ι : Type*} [Finite ι] (x : ι → T) :
    Measurable (evalRows (T := T) (nOut := nOut) x) :=
  (continuous_evalRows x).measurable

/-- Project a continuous vector-valued path `γ : C(T, EuclideanSpace ℝ (Fin nOut))` onto its
`i`-th real coordinate path in `C(T, ℝ)`. -/
def coordProj {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ}
    (i : Fin nOut) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) : C(T, ℝ) :=
  ⟨fun x ↦ γ x i, (PiLp.continuous_apply 2 _ i).comp γ.continuous⟩

/-- Definitional unfolding of `coordProj`. -/
theorem coordProj_def {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ}
    (i : Fin nOut) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) :
    coordProj i γ = ⟨fun x ↦ γ x i, (PiLp.continuous_apply 2 _ i).comp γ.continuous⟩ :=
  rfl

/-- Pointwise evaluation of `coordProj`. -/
@[simp, grind =]
theorem coordProj_apply {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ}
    (i : Fin nOut) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) (x : T) :
    coordProj i γ x = γ x i :=
  rfl

/-- `coordProj i` is continuous in the compact-open topology. -/
theorem continuous_coordProj {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ}
    (i : Fin nOut) :
    Continuous (coordProj (T := T) (nOut := nOut) i) :=
  ContinuousMap.continuous_postcomp ⟨fun v : EuclideanSpace ℝ (Fin nOut) ↦ v i,
    PiLp.continuous_apply 2 _ i⟩

/-- `coordProj i` is Borel measurable. -/
theorem measurable_coordProj {E : Type*} [TopologicalSpace E] {T : Set E} {nOut : ℕ}
    (i : Fin nOut) :
    Measurable (coordProj (T := T) (nOut := nOut) i) :=
  (continuous_coordProj i).measurable

/-- Scalar finite-dimensional evaluation on `C(T, ℝ)`. -/
private def evalVec {E : Type*} [TopologicalSpace E] {T : Set E} {ι : Type*}
    (x : ι → T) (g : C(T, ℝ)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun α ↦ g (x α)

private theorem measurable_evalVec {E : Type*} [TopologicalSpace E] {T : Set E}
    {ι : Type*} [Finite ι] (x : ι → T) :
    Measurable (evalVec (T := T) x) := by
  let := Fintype.ofFinite ι
  exact ((PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun α ↦ continuous_eval_const (x α)).measurable

/-- Measurable equivalence identifying `C(T, EuclideanSpace ℝ (Fin nOut))` with the `nOut`-fold
product `Fin nOut → C(T, ℝ)`. -/
private def coordMeasurableEquiv {n₀ nOut : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T) :
    C(T, EuclideanSpace ℝ (Fin nOut)) ≃ᵐ (Fin nOut → C(T, ℝ)) where
  toFun γ i := coordProj i γ
  invFun f := ⟨fun x ↦ WithLp.toLp 2 fun i ↦ f i x,
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (f i).continuous)⟩
  left_inv γ := by ext x i; rfl
  right_inv f := by ext i x; rfl
  measurable_toFun := measurable_pi_iff.mpr fun i ↦ measurable_coordProj i
  measurable_invFun := by
    have : CompactSpace T := isCompact_iff_compactSpace.mp hT
    refine ContinuousMap.measurable_iff_eval.mpr fun x ↦ ?_
    exact (PiLp.continuous_toLp 2 _).measurable.comp <|
      measurable_pi_iff.mpr fun i ↦ (ContinuousMap.measurable_eval x).comp (measurable_pi_apply i)

end EvaluationMaps

/-! ### Finite-dimensional determination of Borel probability measures -/

section FiniteDimDetermination

/-- Two Borel probability measures on `C(X, Y)` (with `X` locally compact second-countable and `Y`
regular second-countable) agree whenever all their finite-dimensional evaluation pushforwards
agree. -/
private theorem measure_eq_of_map_finEval_eq {X Y : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [RegularSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ₁ μ₂ : Measure C(X, Y)} [IsProbabilityMeasure μ₁]
    (h : ∀ (n : ℕ) (x : Fin n → X),
      μ₁.map (fun γ (k : Fin n) ↦ γ (x k)) = μ₂.map (fun γ (k : Fin n) ↦ γ (x k))) :
    μ₁ = μ₂ := by
  classical
  let m : X → MeasurableSpace C(X, Y) := fun x ↦
    (inferInstance : MeasurableSpace Y).comap (fun γ : C(X, Y) ↦ γ x)
  let C : Set (Set C(X, Y)) :=
    piiUnionInter (fun x ↦ {s : Set C(X, Y) | MeasurableSet[m x] s}) Set.univ
  have hgen : (inferInstance : MeasurableSpace C(X, Y)) = MeasurableSpace.generateFrom C := by
    change (inferInstance : MeasurableSpace C(X, Y)) =
      MeasurableSpace.generateFrom (piiUnionInter (fun x ↦ {s | MeasurableSet[m x] s}) Set.univ)
    rw [generateFrom_piiUnionInter_measurableSet m Set.univ,
      ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp [m]
  have hpi : IsPiSystem C :=
    isPiSystem_piiUnionInter (fun x ↦ {s : Set C(X, Y) | MeasurableSet[m x] s})
      (fun x _ hs _ ht _ ↦ @MeasurableSet.inter _ (m x) _ _ hs ht) Set.univ
  have huniv : Set.univ ∈ C :=
    ⟨∅, by simp, fun _ ↦ Set.univ, fun _ hmem ↦ (Finset.notMem_empty _ hmem).elim, by simp⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ ↦ Set.univ) hgen hpi
    (Set.iUnion_const Set.univ) (fun _ ↦ huniv) (fun _ ↦ measure_ne_top μ₁ Set.univ) fun s hs ↦ ?_
  rcases hs with ⟨I, -, f, hf, rfl⟩
  have hA_ex : ∀ t : I, ∃ A : Set Y, MeasurableSet A ∧ (fun γ : C(X, Y) ↦ γ t.1) ⁻¹' A = f t.1 :=
    fun t ↦ hf t.1 t.2
  choose A hA_meas hA_eq using hA_ex
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let x : Fin (Fintype.card I) → X := fun k ↦ (e k).1
  let B : Set (Fin (Fintype.card I) → Y) := Set.univ.pi fun k ↦ A (e k)
  have hB_meas : MeasurableSet B := MeasurableSet.univ_pi fun k ↦ hA_meas (e k)
  have hpre : (fun γ (k : Fin (Fintype.card I)) ↦ γ (x k)) ⁻¹' B = ⋂ t ∈ I, f t := by
    ext γ
    simp only [B, x, Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter]
    constructor
    · intro hγ t ht
      rw [← hA_eq ⟨t, ht⟩]
      simpa using hγ (e.symm ⟨t, ht⟩)
    · intro hγ k
      have hk := hγ (e k).1 (e k).2
      rwa [← hA_eq (e k)] at hk
  have heval_meas : Measurable (fun (γ : C(X, Y)) (k : Fin (Fintype.card I)) ↦ γ (x k)) :=
    measurable_pi_iff.mpr fun k ↦ ContinuousMap.measurable_eval (x k)
  calc μ₁ (⋂ t ∈ I, f t)
      = μ₁ ((fun γ (k : Fin (Fintype.card I)) ↦ γ (x k)) ⁻¹' B) := by rw [hpre]
    _ = (μ₁.map (fun γ (k : Fin (Fintype.card I)) ↦ γ (x k))) B :=
        (Measure.map_apply heval_meas hB_meas).symm
    _ = (μ₂.map (fun γ (k : Fin (Fintype.card I)) ↦ γ (x k))) B := by rw [h (Fintype.card I) x]
    _ = μ₂ ((fun γ (k : Fin (Fintype.card I)) ↦ γ (x k)) ⁻¹' B) :=
        Measure.map_apply heval_meas hB_meas
    _ = μ₂ (⋂ t ∈ I, f t) := by rw [hpre]

/-- Two Borel probability measures on `C(T, EuclideanSpace ℝ (Fin nOut))` over a compact subset
`T ⊆ ℝ^{n₀}` agree whenever all their finite-dimensional pushforwards under `evalRows` agree. -/
theorem measure_eq_of_map_evalRows_eq {n₀ nOut : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {μ₁ μ₂ : Measure C(T, EuclideanSpace ℝ (Fin nOut))}
    [IsProbabilityMeasure μ₁]
    (h : ∀ (n : ℕ) (x : Fin n → T), μ₁.map (evalRows x) = μ₂.map (evalRows x)) :
    μ₁ = μ₂ := by
  have : CompactSpace T := isCompact_iff_compactSpace.mp hT
  refine measure_eq_of_map_finEval_eq fun n x ↦ ?_
  let fromRows : (Fin nOut → EuclideanSpace ℝ (Fin n)) → Fin n → EuclideanSpace ℝ (Fin nOut) :=
    fun z k ↦ WithLp.toLp 2 fun i ↦ z i k
  have hfrom_cont : Continuous fromRows :=
    continuous_pi fun k : Fin n ↦ (PiLp.continuous_toLp 2 (fun _ : Fin nOut ↦ ℝ)).comp <|
      continuous_pi fun i : Fin nOut ↦
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) k).comp (continuous_apply i)
  have hfrom_meas : Measurable fromRows := hfrom_cont.measurable
  have hcomp : (fun (γ : C(T, EuclideanSpace ℝ (Fin nOut))) (k : Fin n) ↦ γ (x k)) =
      fromRows ∘ evalRows x := by
    ext γ k i; rfl
  rw [hcomp, ← Measure.map_map hfrom_meas (measurable_evalRows x),
    ← Measure.map_map hfrom_meas (measurable_evalRows x), h n x]

/-- Two `ProbabilityMeasure`s on `C(T, EuclideanSpace ℝ (Fin nOut))` over a compact subset
`T ⊆ ℝ^{n₀}` are equal whenever all their finite-dimensional pushforwards under `evalRows`
agree. -/
theorem probabilityMeasure_eq_of_map_evalRows_eq {n₀ nOut : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {μ₁ μ₂ : ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin nOut))}
    (h : ∀ (n : ℕ) (x : Fin n → T),
      (μ₁ : Measure C(T, EuclideanSpace ℝ (Fin nOut))).map (evalRows x) =
        (μ₂ : Measure C(T, EuclideanSpace ℝ (Fin nOut))).map (evalRows x)) :
    μ₁ = μ₂ :=
  ProbabilityMeasure.toMeasure_injective (measure_eq_of_map_evalRows_eq hT h)

end FiniteDimDetermination

/-! ### Gaussian process characterization from finite-dimensional distributions -/

section GaussianProcessCharacterization

/-- A finite product of multivariate Gaussian measures is jointly Gaussian. -/
private lemma isGaussian_pi_multivariateGaussian {nOut n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    IsGaussian (Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 M) := by
  let P : Measure (Fin nOut → EuclideanSpace ℝ (Fin n)) :=
    Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 M
  have hX1 : ∀ i : Fin nOut, HasGaussianLaw (fun z : Fin nOut → EuclideanSpace ℝ (Fin n) ↦ z i) P :=
    fun i ↦
      { aemeasurable := (measurable_pi_apply i).aemeasurable
        isGaussian_map := by
          rw [(measurePreserving_eval (fun _ : Fin nOut ↦ multivariateGaussian 0 M) i).map_eq]
          infer_instance }
  have hX2 : iIndepFun (fun (i : Fin nOut) (z : Fin nOut → EuclideanSpace ℝ (Fin n)) ↦ z i) P :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hG : HasGaussianLaw (id : (Fin nOut → EuclideanSpace ℝ (Fin n)) → _) P :=
    hX2.hasGaussianLaw hX1
  simpa only [Measure.map_id] using hG.isGaussian_map

/-- If all finite-dimensional `evalRows` pushforwards of `μ` are independent centered multivariate
Gaussians with covariance matrix generated by `K`, then the canonical evaluation process on
`C(T, EuclideanSpace ℝ (Fin nOut))` is a Gaussian process. -/
theorem isGaussianProcess_eval_of_map_evalRows_eq {E : Type*} [TopologicalSpace E]
    {T : Set E} {nOut : ℕ} {μ : Measure C(T, EuclideanSpace ℝ (Fin nOut))}
    {K : T → T → ℝ}
    (hFDD : ∀ (n : ℕ) (x : Fin n → T),
      μ.map (evalRows x) =
        Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b))) :
    IsGaussianProcess (fun (x : T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) ↦ γ x) μ where
  hasGaussianLaw I := by
    classical
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let x : Fin (Fintype.card I) → T := fun k ↦ (e k).1
    let M : Matrix (Fin (Fintype.card I)) (Fin (Fintype.card I)) ℝ :=
      Matrix.of fun a b ↦ K (x a) (x b)
    have hEval : HasGaussianLaw (evalRows (T := T) (nOut := nOut) x) μ :=
      { aemeasurable := (measurable_evalRows x).aemeasurable
        isGaussian_map := by
          rw [hFDD (Fintype.card I) x]
          exact isGaussian_pi_multivariateGaussian M }
    let L : (Fin nOut → EuclideanSpace ℝ (Fin (Fintype.card I))) →L[ℝ]
        (I → EuclideanSpace ℝ (Fin nOut)) :=
      { toFun := fun z t ↦ WithLp.toLp 2 fun i ↦ z i (e.symm t)
        map_add' := fun z₁ z₂ ↦ by ext t i; rfl
        map_smul' := fun c z ↦ by ext t i; rfl
        cont := continuous_pi fun t ↦ (PiLp.continuous_toLp 2 _).comp <|
          continuous_pi fun i ↦
            (PiLp.continuous_apply 2 _ (e.symm t)).comp (continuous_apply i) }
    have hcomp : (fun γ : C(T, EuclideanSpace ℝ (Fin nOut)) ↦ I.restrict (fun u ↦ γ u)) =
        L ∘ evalRows x := by
      ext γ t i
      simp [L, x]
    rw [hcomp]
    exact hEval.map L

/-- Each coordinate process `γ ↦ γ x i` of the vector-valued Gaussian process is a real-valued
Gaussian process. -/
theorem isGaussianProcess_coord_of_map_evalRows_eq {E : Type*} [TopologicalSpace E]
    {T : Set E} {nOut : ℕ} {μ : Measure C(T, EuclideanSpace ℝ (Fin nOut))}
    {K : T → T → ℝ}
    (hFDD : ∀ (n : ℕ) (x : Fin n → T),
      μ.map (evalRows x) =
        Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b)))
    (i : Fin nOut) :
    IsGaussianProcess (fun (x : T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) ↦ γ x i) μ :=
  (isGaussianProcess_eval_of_map_evalRows_eq hFDD).comp_left fun _ ↦ EuclideanSpace.proj i

/-- Every marginal `γ ↦ γ x i` has zero mean when all finite-dimensional `evalRows` pushforwards
are centered products of multivariate Gaussians. -/
theorem integral_eval_coord_of_map_evalRows_eq {E : Type*} [TopologicalSpace E]
    {T : Set E} {nOut : ℕ} {μ : Measure C(T, EuclideanSpace ℝ (Fin nOut))}
    {K : T → T → ℝ}
    (hFDD : ∀ (n : ℕ) (x : Fin n → T),
      μ.map (evalRows x) =
        Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b)))
    (x : T) (i : Fin nOut) :
    ∫ γ, γ x i ∂μ = 0 := by
  let x₁ : Fin 1 → T := fun _ ↦ x
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun a b ↦ K (x₁ a) (x₁ b)
  let proj : (Fin nOut → EuclideanSpace ℝ (Fin 1)) → ℝ := fun z ↦ z i 0
  have hproj_cont : Continuous proj :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_apply i)
  have h1 : (fun γ : C(T, EuclideanSpace ℝ (Fin nOut)) ↦ γ x i) = proj ∘ evalRows x₁ := by
    ext γ; rfl
  have h2 : ∫ γ, γ x i ∂μ = ∫ z, proj z ∂(μ.map (evalRows x₁)) := by
    rw [integral_map (measurable_evalRows x₁).aemeasurable hproj_cont.aestronglyMeasurable, h1]
    rfl
  rw [h2, hFDD 1 x₁]
  have h3 : ∫ z, proj z ∂(Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 M) =
      ∫ v, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) v ∂(multivariateGaussian 0 M) := by
    conv_rhs =>
      rw [← (measurePreserving_eval (fun _ : Fin nOut ↦ multivariateGaussian 0 M) i).map_eq]
    rw [integral_map (measurable_pi_apply i).aemeasurable
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.aestronglyMeasurable]
    rfl
  rw [h3, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_id_comm IsGaussian.integrable_id,
    integral_id_multivariateGaussian, map_zero]

/-- Pairwise covariances of `γ ↦ γ x i` and `γ ↦ γ y j` match `if i = j then K x y else 0` when
all finite-dimensional `evalRows` pushforwards are independent centered multivariate Gaussians
with positive-semidefinite kernel `K`. -/
theorem covariance_eval_coord_of_map_evalRows_eq {E : Type*} [TopologicalSpace E]
    {T : Set E} {nOut : ℕ} {μ : Measure C(T, EuclideanSpace ℝ (Fin nOut))}
    {K : T → T → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → T), (Matrix.of fun a b ↦ K (x a) (x b)).PosSemidef)
    (hFDD : ∀ (n : ℕ) (x : Fin n → T),
      μ.map (evalRows x) =
        Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b)))
    (x y : T) (i j : Fin nOut) :
    cov[fun γ ↦ γ x i, fun γ ↦ γ y j; μ] = if i = j then K x y else 0 := by
  let xy : Fin 2 → T := ![x, y]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun a b ↦ K (xy a) (xy b)
  have hM : M.PosSemidef := hK_psd 2 xy
  let f : (Fin nOut → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦ z i 0
  let g : (Fin nOut → EuclideanSpace ℝ (Fin 2)) → ℝ := fun z ↦ z j 1
  have hf_cont : Continuous f := (PiLp.continuous_apply 2 _ 0).comp (continuous_apply i)
  have hg_cont : Continuous g := (PiLp.continuous_apply 2 _ 1).comp (continuous_apply j)
  have hf_comp : f ∘ evalRows xy = fun γ ↦ γ x i := by ext γ; rfl
  have hg_comp : g ∘ evalRows xy = fun γ ↦ γ y j := by ext γ; rfl
  have hcov : cov[fun γ ↦ γ x i, fun γ ↦ γ y j; μ] =
      cov[f, g; Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 M] := by
    rw [← hf_comp, ← hg_comp, ← covariance_map hf_cont.aestronglyMeasurable
      hg_cont.aestronglyMeasurable (measurable_evalRows xy).aemeasurable, hFDD 2 xy]
  rw [hcov]
  split_ifs with hij
  · subst hij
    let f' : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 0
    let g' : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ v 1
    have hf'_cont : Continuous f' := PiLp.continuous_apply 2 _ 0
    have hg'_cont : Continuous g' := PiLp.continuous_apply 2 _ 1
    have hmap := (measurePreserving_eval (fun _ : Fin nOut ↦ multivariateGaussian 0 M) i).map_eq
    have hcov_i : cov[f, g; Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 M] =
        cov[f', g'; multivariateGaussian 0 M] := by
      conv_rhs => rw [← hmap]
      rw [covariance_map hf'_cont.aestronglyMeasurable hg'_cont.aestronglyMeasurable
        (measurable_pi_apply i).aemeasurable]
      rfl
    rw [hcov_i, covariance_eval_multivariateGaussian hM 0 1]
    rfl
  · let P : Measure (Fin nOut → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 M
    have hind : iIndepFun (fun (k : Fin nOut) (z : Fin nOut → EuclideanSpace ℝ (Fin 2)) ↦ z k) P :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
    have hfg_ind : f ⟂ᵢ[P] g :=
      (hind.indepFun hij).comp (PiLp.continuous_apply 2 _ (0 : Fin 2)).measurable
        (PiLp.continuous_apply 2 _ (1 : Fin 2)).measurable
    have hf_L2 : MemLp f 2 P :=
      (IsGaussian.memLp_dual (multivariateGaussian 0 M) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
        2 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin nOut ↦ multivariateGaussian 0 M) i)
    have hg_L2 : MemLp g 2 P :=
      (IsGaussian.memLp_dual (multivariateGaussian 0 M) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
        2 (by simp)).comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin nOut ↦ multivariateGaussian 0 M) j)
    exact hfg_ind.covariance_eq_zero hf_L2 hg_L2

/-- The coordinate path projections `coordProj i : C(T, EuclideanSpace ℝ (Fin nOut)) → C(T, ℝ)`
are mutually independent when all finite-dimensional `evalRows` pushforwards factor as products
across `Fin nOut`. -/
theorem iIndepFun_coordProj_of_map_evalRows_eq {n₀ nOut : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {μ : Measure C(T, EuclideanSpace ℝ (Fin nOut))} [IsProbabilityMeasure μ]
    {K : T → T → ℝ}
    (hFDD : ∀ (n : ℕ) (x : Fin n → T),
      μ.map (evalRows x) =
        Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b))) :
    iIndepFun (fun i : Fin nOut ↦ coordProj (T := T) i) μ := by
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (measurable_coordProj i).aemeasurable]
  let e := coordMeasurableEquiv (nOut := nOut) hT
  let ν : Measure C(T, EuclideanSpace ℝ (Fin nOut)) :=
    (Measure.pi fun i : Fin nOut ↦ μ.map (coordProj (T := T) i)).map e.symm
  have hμ_eq_ν : μ = ν := by
    refine measure_eq_of_map_evalRows_eq hT fun n x ↦ ?_
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ K (x a) (x b)
    have hcomp : evalRows x ∘ e.symm = fun f i ↦ evalVec x (f i) := by
      ext f i α; rfl
    have hcoord_eval : ∀ i : Fin nOut,
        (μ.map (coordProj (T := T) i)).map (evalVec x) = multivariateGaussian 0 M := fun i ↦ by
      rw [Measure.map_map (measurable_evalVec x) (measurable_coordProj i)]
      have hfact : evalVec x ∘ coordProj (T := T) i = Function.eval i ∘ evalRows x := by
        ext γ α; rfl
      rw [hfact, ← Measure.map_map (measurable_pi_apply i) (measurable_evalRows x), hFDD n x,
        (measurePreserving_eval (fun _ : Fin nOut ↦ multivariateGaussian 0 M) i).map_eq]
    have hν_map : ν.map (evalRows x) =
        Measure.pi fun _ : Fin nOut ↦ multivariateGaussian 0 M := by
      dsimp only [ν]
      rw [Measure.map_map (measurable_evalRows x) e.symm.measurable, hcomp,
        Measure.pi_map_pi fun i ↦ (measurable_evalVec x).aemeasurable]
      congr 1; funext i; exact hcoord_eval i
    rw [hFDD n x, hν_map]
  have hmap_e : μ.map e = Measure.pi fun i : Fin nOut ↦ μ.map (coordProj (T := T) i) := by
    conv_lhs => rw [hμ_eq_ν]
    dsimp only [ν]
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]
  exact hmap_e

/-- All coordinate path projections `coordProj i` and `coordProj j` are identically distributed
when all finite-dimensional `evalRows` pushforwards are i.i.d. across `Fin nOut`. -/
theorem identDistrib_coordProj_of_map_evalRows_eq {n₀ nOut : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {μ : Measure C(T, EuclideanSpace ℝ (Fin nOut))} [IsProbabilityMeasure μ]
    {K : T → T → ℝ}
    (hFDD : ∀ (n : ℕ) (x : Fin n → T),
      μ.map (evalRows x) =
        Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b)))
    (i j : Fin nOut) :
    IdentDistrib (coordProj (T := T) i) (coordProj (T := T) j) μ μ where
  aemeasurable_fst := (measurable_coordProj i).aemeasurable
  aemeasurable_snd := (measurable_coordProj j).aemeasurable
  map_eq := by
    have : CompactSpace T := isCompact_iff_compactSpace.mp hT
    refine measure_eq_of_map_finEval_eq fun n x ↦ ?_
    let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b ↦ K (x a) (x b)
    have hcoord : ∀ k : Fin nOut,
        (μ.map (coordProj (T := T) k)).map (fun (g : C(T, ℝ)) (α : Fin n) ↦ g (x α)) =
          (multivariateGaussian 0 M).map WithLp.ofLp := fun k ↦ by
      have hmeas_ev : Measurable (fun (g : C(T, ℝ)) (α : Fin n) ↦ g (x α)) :=
        measurable_pi_iff.mpr fun α ↦ ContinuousMap.measurable_eval (x α)
      rw [Measure.map_map hmeas_ev (measurable_coordProj k)]
      have hfact : (fun (g : C(T, ℝ)) (α : Fin n) ↦ g (x α)) ∘ coordProj (T := T) k =
          (WithLp.ofLp ∘ Function.eval k) ∘ evalRows x := by
        ext γ α; rfl
      rw [hfact, ← Measure.map_map ((PiLp.continuous_ofLp 2 _).measurable.comp
            (measurable_pi_apply k)) (measurable_evalRows x), hFDD n x,
        ← Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (measurable_pi_apply k),
        (measurePreserving_eval (fun _ : Fin nOut ↦ multivariateGaussian 0 M) k).map_eq]
    rw [hcoord i, hcoord j]

/-- Full Gaussian process characterization from finite-dimensional distributions: a Borel
probability measure on `C(T, EuclideanSpace ℝ (Fin nOut))` whose `evalRows` pushforwards are
`nOut`-fold products of centered multivariate Gaussians with positive-semidefinite kernel `K`
defines a centered Gaussian process with covariance `(if i = j then K x y else 0)` and i.i.d.
real-valued Gaussian coordinate processes. -/
theorem isGaussianProcess_of_map_evalRows_eq {n₀ nOut : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {μ : Measure C(T, EuclideanSpace ℝ (Fin nOut))} [IsProbabilityMeasure μ]
    {K : T → T → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → T), (Matrix.of fun a b ↦ K (x a) (x b)).PosSemidef)
    (hFDD : ∀ (n : ℕ) (x : Fin n → T),
      μ.map (evalRows x) =
        Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b))) :
    IsGaussianProcess (fun (x : T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) ↦ γ x) μ ∧
    (∀ (x : T) (i : Fin nOut), ∫ γ, γ x i ∂μ = 0) ∧
    (∀ (x y : T) (i j : Fin nOut),
      cov[fun γ ↦ γ x i, fun γ ↦ γ y j; μ] = if i = j then K x y else 0) ∧
    iIndepFun (fun i : Fin nOut ↦ coordProj (T := T) i) μ ∧
    (∀ i j : Fin nOut, IdentDistrib (coordProj (T := T) i) (coordProj (T := T) j) μ μ) ∧
    (∀ i : Fin nOut,
      IsGaussianProcess (fun (x : T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) ↦ γ x i) μ) :=
  ⟨isGaussianProcess_eval_of_map_evalRows_eq hFDD,
   integral_eval_coord_of_map_evalRows_eq hFDD,
   covariance_eval_coord_of_map_evalRows_eq hK_psd hFDD,
   iIndepFun_coordProj_of_map_evalRows_eq hT hFDD,
   identDistrib_coordProj_of_map_evalRows_eq hT hFDD,
   isGaussianProcess_coord_of_map_evalRows_eq hFDD⟩

end GaussianProcessCharacterization

/-! ### Main Prokhorov + FDD functional Gaussian process limit -/

section ProkhorovFDDLimit

/-- **Prokhorov + FDD functional Gaussian process limit**: if a family `μ` of Borel probability
measures on `C(T, EuclideanSpace ℝ (Fin nOut))` (with `T ⊆ ℝ^{n₀}` compact) is tight along a
nontrivial filter `l` and its finite-dimensional `evalRows` pushforwards converge weakly to `nOut`
i.i.d. centered multivariate Gaussians with positive-semidefinite covariance kernel `K`, then `μ`
converges weakly along `l` to a unique Borel probability measure `μ_lim`, which is the law of a
centered Gaussian process with i.i.d. coordinate processes and covariance
`cov[γ x i, γ y j] = if i = j then K x y else 0`. -/
theorem existsUnique_tendsto_gaussianProcess_of_tight_of_fdd
    {n₀ nOut : ℕ} {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {α : Type*} {l : Filter α} [l.NeBot]
    (μ : α → ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin nOut)))
    (hTight : ∃ s ∈ l,
      IsTightMeasureSet ((fun a ↦ (μ a : Measure C(T, EuclideanSpace ℝ (Fin nOut)))) '' s))
    (K : T → T → ℝ)
    (hK_psd : ∀ (n : ℕ) (x : Fin n → T), (Matrix.of fun a b ↦ K (x a) (x b)).PosSemidef)
    (hFDD : ∀ (n : ℕ) (x : Fin n → T),
      Tendsto (fun a ↦ ProbabilityMeasure.map (μ a) (evalRows x)) l
        (𝓝 ⟨Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b)), inferInstance⟩)) :
    ∃! μ_lim : ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin nOut)),
      Tendsto μ l (𝓝 μ_lim) ∧
      (∀ (n : ℕ) (x : Fin n → T),
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))).map (evalRows x) =
          Measure.pi fun _ : Fin nOut ↦
            multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b))) ∧
      IsGaussianProcess (fun (x : T) (γ : C(T, EuclideanSpace ℝ (Fin nOut))) ↦ γ x)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))) ∧
      iIndepFun (fun i : Fin nOut ↦ coordProj (T := T) i)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))) ∧
      (∀ i j : Fin nOut, IdentDistrib (coordProj (T := T) i) (coordProj (T := T) j)
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut)))
        (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut)))) ∧
      (∀ (x : T) (i : Fin nOut),
        ∫ γ, γ x i ∂(μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut))) = 0) ∧
      (∀ (x y : T) (i j : Fin nOut),
        cov[fun γ ↦ γ x i, fun γ ↦ γ y j; (μ_lim : Measure C(T, EuclideanSpace ℝ (Fin nOut)))] =
          if i = j then K x y else 0) := by
  obtain ⟨s, hs_mem, hs_tight⟩ := hTight
  have hS_tight : IsTightMeasureSet
      {((ν : ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin nOut))) :
        Measure C(T, EuclideanSpace ℝ (Fin nOut))) | ν ∈ μ '' s} := by
    convert hs_tight using 1
    ext ρ
    simp
  have hC_comp : IsCompact (closure (μ '' s)) :=
    isCompact_closure_of_isTightMeasureSet hS_tight
  have hC_mem : closure (μ '' s) ∈ Filter.map μ l :=
    Filter.mem_map.mpr (Filter.mem_of_superset hs_mem fun a ha ↦ subset_closure ⟨a, ha, rfl⟩)
  have : (Filter.map μ l).NeBot := Filter.map_neBot
  obtain ⟨μ_lim, -, hμ_lim_cl⟩ := hC_comp.exists_clusterPt (Filter.le_principal_iff.mpr hC_mem)
  have hcl_fdd : ∀ ν : ProbabilityMeasure C(T, EuclideanSpace ℝ (Fin nOut)),
      ClusterPt ν (Filter.map μ l) →
      ∀ (n : ℕ) (x : Fin n → T),
        (ν : Measure C(T, EuclideanSpace ℝ (Fin nOut))).map (evalRows x) =
          Measure.pi fun _ : Fin nOut ↦
            multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b)) := by
    intro ν hν n x
    have hcl_map : ClusterPt (ProbabilityMeasure.map ν (evalRows x))
        (𝓝 ⟨Measure.pi fun _ : Fin nOut ↦
          multivariateGaussian 0 (Matrix.of fun a b ↦ K (x a) (x b)), inferInstance⟩) :=
      hν.map (ProbabilityMeasure.continuous_map (continuous_evalRows x)).continuousAt
        (Filter.tendsto_map'_iff.mpr (hFDD n x))
    exact congr_arg ProbabilityMeasure.toMeasure (eq_of_nhds_neBot hcl_map.neBot)
  have hμ_lim_fdd := hcl_fdd μ_lim hμ_lim_cl
  have hTendsto : Tendsto μ l (𝓝 μ_lim) :=
    hC_comp.le_nhds_of_unique_clusterPt hC_mem fun ν _ hν ↦
      probabilityMeasure_eq_of_map_evalRows_eq hT fun n x ↦
        (hcl_fdd ν hν n x).trans (hμ_lim_fdd n x).symm
  obtain ⟨hGP, hMean, hCov, hIndep, hIdent, -⟩ :=
    isGaussianProcess_of_map_evalRows_eq hT hK_psd hμ_lim_fdd
  refine ⟨μ_lim, ⟨hTendsto, hμ_lim_fdd, hGP, hIndep, hIdent, hMean, hCov⟩, ?_⟩
  intro ν ⟨_, hν_fdd, _, _, _, _, _⟩
  exact probabilityMeasure_eq_of_map_evalRows_eq hT fun n x ↦
    (hν_fdd n x).trans (hμ_lim_fdd n x).symm

end ProkhorovFDDLimit

end Papers.arxiv_2107_01562
