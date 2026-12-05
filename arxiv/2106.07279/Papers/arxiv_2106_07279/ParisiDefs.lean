module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Kistler, Giulia Sebastiani, "On a
   nonhierarchical generalization of the Perceptron GREM", arXiv:2106.07279,
   https://arxiv.org/abs/2106.07279, DOI: https://doi.org/10.1016/j.spa.2023.05.008. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07279.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Variational and Parisi Definitions for the Nonhierarchical Perceptron GREM

Side-constraint sets, quenched rate functions, Boltzmann-Gibbs variational values, the Parisi
simplex and functional recursion, and the generalized Gibbs measure density.

## Main declarations

- `constraintSet`, `strictConstraintSet`, `feasibleSet`, `chainFeasibleSet`:
  entropic side-constraints `C_J` and intersections.
- `quenchedRate`, `chainQuenchedRate`, `gibbsObjective`, `gibbsValue`, `chainGibbsValue`:
  quenched rate functions and Boltzmann-Gibbs variational free energies.
- `parisiSimplex`, `patchCoord`, `parisiPhi`, `parisiPhiZero`, `parisiFunctional`,
  `normalizedParisiFunctional`, `gibbsDensity`, `gibbsStepDensity`, `gibbsRawMeasure`:
  Parisi recursion, functionals, and generalized Gibbs density.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 2: `\label{def_cond}`, `\label{def_J_T}`.
- Section 4: `\label{G_meas}`, `\label{G_marginal_P}`.

## Formalization Notes

See `README.md#formalization-notes` for the `- log 2` normalization shift between
`partition_function`/`def_Z_F_T` and `func_Par`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 1. Side constraints, quenched rate functions, and Gibbs values -/

section Variational

/-- Side-constraint set `C_J` with marginal KL divergence at most `(|J| / n) * log 2`. -/
def constraintSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n)) :
    Set (ProbabilityMeasure (PSet n → S)) :=
  { ν | klDiv (psetMarginal ν J : Measure (subPSet J → S))
      (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) ≤
    ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) }

theorem constraintSet_def (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n)) :
    constraintSet n μ J =
      { ν | klDiv (psetMarginal ν J : Measure (subPSet J → S))
          (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) ≤
        ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) } := by rfl

@[simp]
theorem mem_constraintSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n))
    (ν : ProbabilityMeasure (PSet n → S)) :
    ν ∈ constraintSet n μ J ↔
      klDiv (psetMarginal ν J : Measure (subPSet J → S))
          (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) ≤
        ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) := by exact Iff.rfl

/-- Strict side-constraint set `C_J^\circ` used in lower-tail counting. -/
def strictConstraintSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n)) :
    Set (ProbabilityMeasure (PSet n → S)) :=
  { ν | klDiv (psetMarginal ν J : Measure (subPSet J → S))
      (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) <
    ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) }

theorem strictConstraintSet_def (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n)) :
    strictConstraintSet n μ J =
      { ν | klDiv (psetMarginal ν J : Measure (subPSet J → S))
          (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) <
        ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) } := by rfl

@[simp]
theorem mem_strictConstraintSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (J : Finset (Fin n))
    (ν : ProbabilityMeasure (PSet n → S)) :
    ν ∈ strictConstraintSet n μ J ↔
      klDiv (psetMarginal ν J : Measure (subPSet J → S))
          (psetMarginal (productPSet μ) J : Measure (subPSet J → S)) <
        ENNReal.ofReal ((J.card : ℝ) / (n : ℝ) * Real.log 2) := by exact Iff.rfl

/-- Nonhierarchical feasible constraint intersection `\bigcap_{J \in \mathcal{P}_n} C_J`. -/
def feasibleSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) : Set (ProbabilityMeasure (PSet n → S)) :=
  ⋂ J : PSet n, constraintSet n μ J.1

theorem feasibleSet_def (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) :
    feasibleSet n μ = ⋂ J : PSet n, constraintSet n μ J.1 := by rfl

@[simp]
theorem mem_feasibleSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (ν : ProbabilityMeasure (PSet n → S)) :
    ν ∈ feasibleSet n μ ↔ ∀ J : PSet n, ν ∈ constraintSet n μ J.1 := by
  simp [feasibleSet_def]

/-- Chain-feasible constraint intersection `\bigcap_{k=1}^n C_{A_k^T}`. -/
def chainFeasibleSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    Set (ProbabilityMeasure (PSet n → S)) :=
  ⋂ k : Fin n, constraintSet n μ (T.level k.succ)

theorem chainFeasibleSet_def (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    chainFeasibleSet n μ T = ⋂ k : Fin n, constraintSet n μ (T.level k.succ) := by rfl

@[simp]
theorem mem_chainFeasibleSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n)
    (ν : ProbabilityMeasure (PSet n → S)) :
    ν ∈ chainFeasibleSet n μ T ↔ ∀ k : Fin n, ν ∈ constraintSet n μ (T.level k.succ) := by
  simp [chainFeasibleSet_def]

theorem feasibleSet_subset_chainFeasibleSet (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    feasibleSet n μ ⊆ chainFeasibleSet n μ T := by
  intro ν hν
  rw [mem_chainFeasibleSet]
  intro k
  have hk_ne : (T.level k.succ).Nonempty := by
    rw [← Finset.card_pos, T.card_level]
    exact Nat.succ_pos k.1
  exact (mem_feasibleSet n μ ν).1 hν ⟨T.level k.succ, hk_ne⟩

/-- Quenched rate function `\mathfrak{J}(\nu)`. -/
def quenchedRate (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (ν : ProbabilityMeasure (PSet n → S)) : ℝ≥0∞ := by
  classical
  exact if ν ∈ feasibleSet n μ then
    klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))
  else ∞

theorem quenchedRate_of_mem {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ feasibleSet n μ) :
    quenchedRate n μ ν =
      klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) := by
  classical
  simp [quenchedRate, hν]

theorem quenchedRate_of_not_mem {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∉ feasibleSet n μ) :
    quenchedRate n μ ν = ∞ := by
  classical
  simp [quenchedRate, hν]

/-- Chain quenched rate function `\mathfrak{J}^T(\nu)`. -/
def chainQuenchedRate (n : ℕ) {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n)
    (ν : ProbabilityMeasure (PSet n → S)) : ℝ≥0∞ := by
  classical
  exact if ν ∈ chainFeasibleSet n μ T then
    klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))
  else ∞

theorem chainQuenchedRate_of_mem {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {T : Chain n} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∈ chainFeasibleSet n μ T) :
    chainQuenchedRate n μ T ν =
      klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) := by
  classical
  simp [chainQuenchedRate, hν]

theorem chainQuenchedRate_of_not_mem {n : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : PSet n → ProbabilityMeasure S} {T : Chain n} {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∉ chainFeasibleSet n μ T) :
    chainQuenchedRate n μ T ν = ∞ := by
  classical
  simp [chainQuenchedRate, hν]

/-- Gibbs variational objective `\int \phi \, d\nu - H(\nu \mid \mu)` on finite-KL measures. -/
def gibbsObjective {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ)
    (ν : ProbabilityMeasure (PSet n → S)) : ℝ :=
  (∫ x, φ x ∂(ν : Measure (PSet n → S))) -
    (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal

theorem gibbsObjective_def {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ)
    (ν : ProbabilityMeasure (PSet n → S)) :
    gibbsObjective μ φ ν = (∫ x, φ x ∂(ν : Measure (PSet n → S))) -
      (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal := by rfl

/-- Limiting nonhierarchical free energy via the Boltzmann-Gibbs variational principle. -/
def gibbsValue (n : ℕ) {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ) : ℝ :=
  sSup (gibbsObjective μ φ '' feasibleSet n μ)

theorem gibbsValue_def (n : ℕ) {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ) :
    gibbsValue n μ φ = sSup (gibbsObjective μ φ '' feasibleSet n μ) := by rfl

/-- Limiting free energy associated to a chain `T` via its Boltzmann-Gibbs principle. -/
def chainGibbsValue (n : ℕ) {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (φ : (PSet n → S) →ᵇ ℝ) : ℝ :=
  sSup (gibbsObjective μ φ '' chainFeasibleSet n μ T)

theorem chainGibbsValue_def (n : ℕ) {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (φ : (PSet n → S) →ᵇ ℝ) :
    chainGibbsValue n μ T φ = sSup (gibbsObjective μ φ '' chainFeasibleSet n μ T) := by rfl

end Variational

/-! ### 2. Parisi simplex, recursion, functional, and generalized Gibbs measure -/

section Parisi

/-- The Parisi simplex `\Delta = \{ m : 0 < m_1 \le \dots \le m_n \le 1 \}`. -/
def parisiSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  { m | (∀ k : Fin n, 0 < m k) ∧ Monotone m ∧ (∀ k : Fin n, m k ≤ 1) }

theorem parisiSimplex_def (n : ℕ) :
    parisiSimplex n = { m : Fin n → ℝ | (∀ k, 0 < m k) ∧ Monotone m ∧ (∀ k, m k ≤ 1) } := by
  rfl

@[simp]
theorem mem_parisiSimplex {n : ℕ} {m : Fin n → ℝ} :
    m ∈ parisiSimplex n ↔ (∀ k : Fin n, 0 < m k) ∧ Monotone m ∧ (∀ k : Fin n, m k ≤ 1) := by
  exact Iff.rfl

theorem ones_mem_parisiSimplex (n : ℕ) : (fun _ : Fin n ↦ (1 : ℝ)) ∈ parisiSimplex n :=
  ⟨fun _ ↦ one_pos, monotone_const, fun _ ↦ le_rfl⟩

/-- Patch coordinates in `B : Finset ι` by `y : B → S`, preserving coordinates outside `B`. -/
def patchCoord {ι : Type*} {S : Type*} (B : Finset ι) (x : ι → S) (y : B → S) : ι → S :=
  fun i ↦ @dite _ (i ∈ B) (Classical.propDecidable _) (fun hi ↦ y ⟨i, hi⟩) (fun _ ↦ x i)

@[simp]
theorem patchCoord_apply_mem {ι : Type*} {S : Type*} {B : Finset ι} (x : ι → S) (y : B → S)
    {i : ι} (hi : i ∈ B) : patchCoord B x y i = y ⟨i, hi⟩ := by
  simp [patchCoord, hi]

@[simp]
theorem patchCoord_apply_not_mem {ι : Type*} {S : Type*} {B : Finset ι} (x : ι → S) (y : B → S)
    {i : ι} (hi : i ∉ B) : patchCoord B x y i = x i := by
  simp [patchCoord, hi]

theorem continuous_patchCoord {ι : Type*} {S : Type*} [TopologicalSpace S] (B : Finset ι) :
    Continuous (fun p : (ι → S) × (B → S) ↦ patchCoord B p.1 p.2) := by
  classical
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ B
  · have hfn : (fun p : (ι → S) × (B → S) ↦ patchCoord B p.1 p.2 i) =
        (fun q : B → S ↦ q ⟨i, hi⟩) ∘ Prod.snd := by
      ext p; exact patchCoord_apply_mem p.1 p.2 hi
    rw [hfn]
    exact (continuous_apply (⟨i, hi⟩ : B)).comp continuous_snd
  · have hfn : (fun p : (ι → S) × (B → S) ↦ patchCoord B p.1 p.2 i) =
        (fun q : ι → S ↦ q i) ∘ Prod.fst := by
      ext p; exact patchCoord_apply_not_mem p.1 p.2 hi
    rw [hfn]
    exact (continuous_apply i).comp continuous_fst

/-- Auxiliary downward step count `r ↦ \phi^T_{n - r}` in the Parisi recursion. -/
private noncomputable def parisiPhiDown {n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) → ℝ) : ℕ → (PSet n → S) → ℝ
  | 0, x => φ x
  | r + 1, x =>
    if hk : n - (r + 1) < n then
      let k : Fin n := ⟨n - (r + 1), hk⟩
      (m k)⁻¹ * Real.log (∫ y : levelSet T k → S,
        Real.exp (m k * parisiPhiDown μ T m φ r (patchCoord (levelSet T k) x y))
        ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S)))
    else 0

/-- Parisi recursive potentials `\phi^T_k` for `0 ≤ k ≤ n` (indexed by `Fin (n + 1)`). -/
def parisiPhi {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin (n + 1)) (x : PSet n → S) : ℝ :=
  parisiPhiDown μ T m φ (n - k.1) x

theorem parisiPhi_last {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (x : PSet n → S) :
    parisiPhi μ T m φ (Fin.last n) x = φ x := by
  simp [parisiPhi, parisiPhiDown]

theorem parisiPhi_castSucc {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (x : PSet n → S) :
    parisiPhi μ T m φ k.castSucc x =
      (m k)⁻¹ * Real.log (∫ y : levelSet T k → S,
        Real.exp (m k * parisiPhi μ T m φ k.succ (patchCoord (levelSet T k) x y))
        ∂(marginal (productPSet μ) (levelSet T k) : Measure (levelSet T k → S))) := by
  have hk_sub : n - k.castSucc.1 = (n - k.succ.1) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]; omega
  have hsub2 : n - (n - k.succ.1 + 1) = k.1 := by
    simp only [Fin.val_succ]; omega
  have hk_lt : n - (n - k.succ.1 + 1) < n := by omega
  rw [parisiPhi, hk_sub, parisiPhiDown]
  simp only [hk_lt, ↓reduceDIte]
  generalize hk' : (⟨n - (n - k.succ.1 + 1), hk_lt⟩ : Fin n) = k'
  obtain rfl : k' = k := by rw [← hk']; exact Fin.ext hsub2
  rfl

/-- Level-0 Parisi value `\phi^T_0(m)` defined by integrating `\phi^T_0` against `\mu`. -/
def parisiPhiZero {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) : ℝ :=
  ∫ x, parisiPhi μ T m φ 0 x ∂(productPSet μ : Measure (PSet n → S))

theorem parisiPhiZero_def {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) :
    parisiPhiZero μ T m φ =
      ∫ x, parisiPhi μ T m φ 0 x ∂(productPSet μ : Measure (PSet n → S)) := by rfl

/-- Parisi functional `P^T(m) = \frac{\log 2}{n} \sum_{k=1}^n \frac{1}{m_k} + \phi^T_0(m)`. -/
def parisiFunctional (n : ℕ) {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) : ℝ :=
  (Real.log 2 / (n : ℝ)) * (∑ k : Fin n, (m k)⁻¹) + parisiPhiZero μ T m φ

theorem parisiFunctional_def (n : ℕ) {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) :
    parisiFunctional n μ T m φ =
      (Real.log 2 / (n : ℝ)) * (∑ k : Fin n, (m k)⁻¹) + parisiPhiZero μ T m φ := by rfl

/-- Normalized Parisi functional `P^T(m) - \log 2` matching the `2^{-N}`-normalized free energy. -/
def normalizedParisiFunctional (n : ℕ) {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) : ℝ :=
  parisiFunctional n μ T m φ - Real.log 2

theorem normalizedParisiFunctional_def (n : ℕ) {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) :
    normalizedParisiFunctional n μ T m φ = parisiFunctional n μ T m φ - Real.log 2 := by rfl

/-- Radon-Nikodym density of the generalized Gibbs measure `G^T(m)` with respect to `\mu`. -/
def gibbsDensity {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (x : PSet n → S) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ k : Fin n, m k *
    (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)))

theorem gibbsDensity_def {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (x : PSet n → S) :
    gibbsDensity μ T m φ x = ENNReal.ofReal (Real.exp (∑ k : Fin n, m k *
      (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x))) := by rfl

/-- Level-wise transition density `\exp(m_k(\phi^T_{k+1} - \phi^T_k))` for `K^T_k`. -/
def gibbsStepDensity {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (x : PSet n → S) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (m k *
    (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x)))

theorem gibbsStepDensity_def {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (k : Fin n) (x : PSet n → S) :
    gibbsStepDensity μ T m φ k x = ENNReal.ofReal (Real.exp (m k *
      (parisiPhi μ T m φ k.succ x - parisiPhi μ T m φ k.castSucc x))) := by rfl

theorem gibbsDensity_eq_prod {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) (x : PSet n → S) :
    gibbsDensity μ T m φ x = ∏ k : Fin n, gibbsStepDensity μ T m φ k x := by
  rw [gibbsDensity_def, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le)]
  simp only [gibbsStepDensity_def]

/-- Unnormalized measure `G^T_{\mathrm{raw}}(m)` with density `gibbsDensity` w.r.t. `\mu`. -/
def gibbsRawMeasure {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) : Measure (PSet n → S) :=
  (productPSet μ : Measure (PSet n → S)).withDensity (gibbsDensity μ T m φ)

theorem gibbsRawMeasure_def {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (m : Fin n → ℝ)
    (φ : (PSet n → S) →ᵇ ℝ) :
    gibbsRawMeasure μ T m φ =
      (productPSet μ : Measure (PSet n → S)).withDensity (gibbsDensity μ T m φ) := by rfl

end Parisi

end Papers.arxiv_2106_07279
