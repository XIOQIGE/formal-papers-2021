module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond John Higham, Henry-Louis de
   Kergorlay, "Epidemics on Hypergraphs: Spectral Thresholds for Extinction", arXiv:2103.07319
   (v1), https://arxiv.org/abs/2103.07319, DOI: https://doi.org/10.1098/rspa.2021.0232. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07319.HypergraphModel
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.MarkovProcess.AbsorbedHitting

import PaperLib.Probability.MarkovProcess.ForwardKolmogorov
import PaperLib.Probability.MarkovProcess.RateEvolution
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exact Individual-Level Stochastic Hypergraph SIS Model and Extinction Bounds

Formalizes the exact continuous-time Markov chain SIS model on finite (unpartitioned and
category-partitioned) hypergraphs and proves the exponential extinction bounds and expected
extinction time estimates of Higham and de Kergorlay (`arXiv:2103.07319v1`, Sections 3.2, 3.3,
and 8.1) under standard Lean axioms.

## Source correspondence
- Section 3.2 (`main.tex`, Eq. 3, l. 436–438): `infectionRate`,
  `sisGenerator`; Section 3.3 (Eq. 4, l. 468–470): `partitionedInfectionRate`,
  `partitionedSisGenerator`.
- Theorem 8.1 (l. 1187–1198): `exponential_decay_concave`, `exponential_decay_concave_tendsto`;
  Corollary 8.2 (l. 1253–1261): `expected_extinctionTime_le_concave`.
- Theorem 8.3 (l. 1272–1285): `generalized_exponential_decay_concave`,
  `generalized_exponential_decay_concave_tendsto`; Corollary 8.4 (l. 1289–1297):
  `generalized_expected_extinctionTime_le_concave`.

## Formalization Notes
In Theorem 8.3 (`main.tex`, l. 1278), the displayed bound omits `t`
in `n i_0 exp(β λ(∑_k f_k'(0) W^{(k)}) - δ)`; `generalized_exponential_decay_concave` proves the
corrected inequality with `exp((β λ(∑_k f_k'(0) W^{(k)}) - δ) t)`.
-/

public section

open Filter Finset MeasureTheory NormedSpace ProbabilityTheory
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2103_07319
attribute [local instance] instFintypeHypergraphEdgeSet

/-! ### 1. State-Space Encoding and Exact SIS Markov Generators -/
section SisGenerators
variable {V : Type*}
/-- Coordinate infection indicator `X_i ∈ {0, 1}` for a configuration `x : V → Bool`. -/
def stateIndicator (x : V → Bool) (i : V) : ℝ := if x i then 1 else 0
@[simp] theorem stateIndicator_apply (x : V → Bool) (i : V) :
    stateIndicator x i = if x i then 1 else 0 := by rfl
theorem stateIndicator_nonneg (x : V → Bool) (i : V) : 0 ≤ stateIndicator x i := by
  simp only [stateIndicator_apply]; split_ifs <;> norm_num
/-- Disease-free absorbing configuration in which every node is susceptible (`false`). -/
def zeroState : V → Bool := fun _ ↦ false
@[simp] theorem zeroState_apply (i : V) : (zeroState : V → Bool) i = false := by rfl
theorem stateIndicator_zeroState (i : V) :
    stateIndicator (zeroState : V → Bool) i = 0 := by simp [stateIndicator_apply, zeroState_apply]
variable [Fintype V]
/-- Number of infected nodes `∑_i X_i` in a configuration `x : V → Bool`. -/
def infectedCount (x : V → Bool) : ℕ := (univ.filter fun i ↦ x i = true).card
theorem infectedCount_def (x : V → Bool) :
    infectedCount x = (univ.filter fun i ↦ x i = true).card := by rfl
theorem infectedCount_pos_iff_ne_zeroState (x : V → Bool) :
    0 < infectedCount x ↔ x ≠ zeroState := by
  rw [infectedCount_def, card_pos]
  refine ⟨fun ⟨_, hi⟩ h ↦ by simp_all [zeroState_apply], fun hne ↦ ?_⟩
  by_contra h; push Not at h; apply hne; funext i
  have hi := eq_empty_iff_forall_notMem.mp h i; cases hxi : x i <;> simp_all [zeroState_apply]
theorem infectedCount_cast_eq_sum (x : V → Bool) :
    (infectedCount x : ℝ) = ∑ i : V, stateIndicator x i := by
  simp [infectedCount_def, stateIndicator_apply, sum_boole]
/-- Nonlinear hypergraph infection rate at susceptible node `i`. -/
noncomputable def infectionRate (H : Hypergraph V) (β : ℝ) (f : ℝ → ℝ)
    (x : V → Bool) (i : V) : ℝ :=
  β * ∑ h : H.edgeSet, incidenceMatrix H i h *
    f (∑ j : V, stateIndicator x j * incidenceMatrix H j h)
@[simp] theorem infectionRate_apply (H : Hypergraph V) (β : ℝ) (f : ℝ → ℝ) (x : V → Bool)
    (i : V) : infectionRate H β f x i = β * ∑ h : H.edgeSet, incidenceMatrix H i h *
      f (∑ j : V, stateIndicator x j * incidenceMatrix H j h) := by rfl
theorem infectionRate_nonneg (H : Hypergraph V) {β : ℝ} (hβ : 0 ≤ β) {f : ℝ → ℝ}
    (hf : ∀ r ≥ 0, 0 ≤ f r) (x : V → Bool) (i : V) : 0 ≤ infectionRate H β f x i :=
  mul_nonneg hβ (sum_nonneg fun h _ ↦ mul_nonneg (incidenceMatrix_nonneg H i h)
    (hf _ (sum_nonneg fun j _ ↦ mul_nonneg (stateIndicator_nonneg x j)
      (incidenceMatrix_nonneg H j h))))
theorem infectionRate_zeroState (H : Hypergraph V) (β : ℝ) {f : ℝ → ℝ} (hf0 : f 0 = 0) (i : V) :
    infectionRate H β f zeroState i = 0 := by simp [infectionRate_apply, hf0]
/-- Partitioned hypergraph infection rate at susceptible node `i` across categories `κ`. -/
noncomputable def partitionedInfectionRate {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) (β : ℝ) (f : κ → ℝ → ℝ) (x : V → Bool) (i : V) : ℝ :=
  β * ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
    f k (∑ j : V, stateIndicator x j * categoryIncidenceMatrix H cat k j h)
@[simp] theorem partitionedInfectionRate_apply {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) (β : ℝ) (f : κ → ℝ → ℝ) (x : V → Bool) (i : V) :
    partitionedInfectionRate H cat β f x i =
      β * ∑ k : κ, ∑ h : H.edgeSet, categoryIncidenceMatrix H cat k i h *
        f k (∑ j : V, stateIndicator x j * categoryIncidenceMatrix H cat k j h) := by rfl
theorem partitionedInfectionRate_nonneg {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) {β : ℝ} (hβ : 0 ≤ β) {f : κ → ℝ → ℝ} (hf : ∀ k, ∀ r ≥ 0, 0 ≤ f k r)
    (x : V → Bool) (i : V) : 0 ≤ partitionedInfectionRate H cat β f x i :=
  mul_nonneg hβ (sum_nonneg fun k _ ↦ sum_nonneg fun h _ ↦
    mul_nonneg (categoryIncidenceMatrix_nonneg H cat k i h) (hf k _ (sum_nonneg fun j _ ↦
      mul_nonneg (stateIndicator_nonneg x j) (categoryIncidenceMatrix_nonneg H cat k j h))))
theorem partitionedInfectionRate_zeroState {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) (β : ℝ) {f : κ → ℝ → ℝ} (hf0 : ∀ k, f k 0 = 0) (i : V) :
    partitionedInfectionRate H cat β f zeroState i = 0 := by
  simp [partitionedInfectionRate_apply, hf0]
variable [DecidableEq V]
/-- Single-flip SIS Markov generator matrix with infection rate `rate` and recovery rate `δ`. -/
def sisGeneratorOfRates (rate : (V → Bool) → V → ℝ) (δ : ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  Matrix.of fun x y ↦ if x = y then -(∑ i : V, if x i then δ else rate x i)
    else ∑ i : V, if y = Function.update x i (!x i) then (if x i then δ else rate x i) else 0
theorem sisGeneratorOfRates_apply (rate : (V → Bool) → V → ℝ) (δ : ℝ) (x y : V → Bool) :
    sisGeneratorOfRates rate δ x y = if x = y then -(∑ i : V, if x i then δ else rate x i)
      else ∑ i : V, if y = Function.update x i (!x i) then
        (if x i then δ else rate x i) else 0 := by rfl
/-- Exact SIS generator matrix for an unpartitioned hypergraph `H` with infection function `f`. -/
noncomputable def sisGenerator (H : Hypergraph V) (β δ : ℝ) (f : ℝ → ℝ) :
    Matrix (V → Bool) (V → Bool) ℝ := sisGeneratorOfRates (infectionRate H β f) δ
theorem sisGenerator_def (H : Hypergraph V) (β δ : ℝ) (f : ℝ → ℝ) :
    sisGenerator H β δ f = sisGeneratorOfRates (infectionRate H β f) δ := by rfl
/-- Exact SIS generator matrix for a category-partitioned hypergraph `H`. -/
noncomputable def partitionedSisGenerator {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) (β δ : ℝ) (f : κ → ℝ → ℝ) : Matrix (V → Bool) (V → Bool) ℝ :=
  sisGeneratorOfRates (partitionedInfectionRate H cat β f) δ
theorem partitionedSisGenerator_def {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) (β δ : ℝ) (f : κ → ℝ → ℝ) : partitionedSisGenerator H cat β δ f =
      sisGeneratorOfRates (partitionedInfectionRate H cat β f) δ := by rfl
/-- Action of a single-flip SIS generator on an arbitrary observable `φ : (V → Bool) → ℝ`. -/
theorem sisGeneratorOfRates_mulVec (rate : (V → Bool) → V → ℝ) (δ : ℝ)
    (φ : (V → Bool) → ℝ) (x : V → Bool) :
    (sisGeneratorOfRates rate δ *ᵥ φ) x =
      ∑ i : V, (if x i then δ else rate x i) * (φ (Function.update x i (!x i)) - φ x) := by
  simp only [Matrix.mulVec, dotProduct]; rw [← add_sum_erase _ _ (mem_univ x),
    show sisGeneratorOfRates rate δ x x * φ x = -(∑ i, (if x i then δ else rate x i) * φ x) by
      simp [sisGeneratorOfRates_apply, sum_mul],
    show ∑ y ∈ univ.erase x, sisGeneratorOfRates rate δ x y * φ y =
        ∑ i, (if x i then δ else rate x i) * φ (Function.update x i (!x i)) by
      rw [show ∑ y ∈ univ.erase x, sisGeneratorOfRates rate δ x y * φ y =
          ∑ y ∈ univ.erase x, ∑ i, if y = Function.update x i (!x i)
            then (if x i then δ else rate x i) * φ y else 0 from sum_congr rfl fun y hy ↦ by
          simp [sisGeneratorOfRates_apply, (ne_of_mem_erase hy).symm, sum_mul, ite_mul], sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      have hne : Function.update x i (!x i) ≠ x := fun h ↦ by
        have hi := congrFun h i; cases hxi : x i <;> simp_all
      rw [sum_ite_eq' (univ.erase x) _ (fun y ↦ (if x i then δ else rate x i) * φ y)]
      simp [mem_erase.mpr ⟨hne, mem_univ _⟩],
    neg_add_eq_sub, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
/-- Action of a single-flip SIS generator on the coordinate infection indicator `X_i`. -/
theorem sisGeneratorOfRates_mulVec_stateIndicator (rate : (V → Bool) → V → ℝ) (δ : ℝ)
    (i : V) (x : V → Bool) :
    (sisGeneratorOfRates rate δ *ᵥ (fun y ↦ stateIndicator y i)) x =
      if x i then -δ else rate x i := by
  rw [sisGeneratorOfRates_mulVec, sum_eq_single i]
  · simp only [stateIndicator_apply, Function.update_self]; cases x i <;> simp
  · intro j _ hji; simp [stateIndicator_apply, Function.update_of_ne (Ne.symm hji)]
  · exact fun hi ↦ absurd (mem_univ i) hi
/-- Any single-flip SIS generator with nonnegative rates is a valid Markov generator. -/
theorem isMarkovGenerator_sisGeneratorOfRates {rate : (V → Bool) → V → ℝ} {δ : ℝ}
    (hr : ∀ x i, 0 ≤ rate x i) (hδ : 0 ≤ δ) : (sisGeneratorOfRates rate δ).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff]
  refine ⟨(Matrix.isMetzler_iff).mpr fun x y hxy ↦ ?_, fun x ↦ ?_⟩
  · simp only [sisGeneratorOfRates_apply, hxy, ↓reduceIte]
    exact sum_nonneg fun i _ ↦ by split_ifs <;> [exact hδ; exact hr x i; exact le_rfl]
  · simpa [Matrix.mulVec, dotProduct] using sisGeneratorOfRates_mulVec rate δ (fun _ ↦ (1 : ℝ)) x
theorem isMarkovGenerator_sisGenerator (H : Hypergraph V) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    {f : ℝ → ℝ} (hf : ∀ r ≥ 0, 0 ≤ f r) : (sisGenerator H β δ f).IsMarkovGenerator :=
  isMarkovGenerator_sisGeneratorOfRates (infectionRate_nonneg H hβ hf) hδ
theorem isMarkovGenerator_partitionedSisGenerator {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) {f : κ → ℝ → ℝ}
    (hf : ∀ k, ∀ r ≥ 0, 0 ≤ f k r) : (partitionedSisGenerator H cat β δ f).IsMarkovGenerator :=
  isMarkovGenerator_sisGeneratorOfRates (partitionedInfectionRate_nonneg H cat hβ hf) hδ
/-- If infection rates vanish at the disease-free state, row `zeroState` of the generator is 0. -/
theorem sisGeneratorOfRates_zero_row {rate : (V → Bool) → V → ℝ} (δ : ℝ)
    (h0 : ∀ i, rate zeroState i = 0) (y : V → Bool) :
    sisGeneratorOfRates rate δ zeroState y = 0 := by
  simp only [sisGeneratorOfRates_apply, zeroState_apply, Bool.false_eq_true, ↓reduceIte, h0]
  split_ifs <;> simp
/-- For any finite vertex set `V` and matrix `Q`, there exists a positive uniformization rate
`Λ > 0` dominating all departure rates of `Q`. -/
theorem exists_uniformizationRate (Q : Matrix (V → Bool) (V → Bool) ℝ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ x, Matrix.departureRate Q x ≤ Λ := by
  refine ⟨1 + ∑ x : V → Bool, |Matrix.departureRate Q x|, by positivity, fun x ↦ ?_⟩
  have h1 : Matrix.departureRate Q x ≤ |Matrix.departureRate Q x| := le_abs_self _
  have h2 : |Matrix.departureRate Q x| ≤ ∑ y : V → Bool, |Matrix.departureRate Q y| :=
    Finset.single_le_sum (f := fun y : V → Bool ↦ |Matrix.departureRate Q y|)
      (fun y _ ↦ abs_nonneg _) (Finset.mem_univ x)
  linarith
end SisGenerators

/-! ### 2. Continuous-Time Markov Process, Marginals, and Extinction Time -/
section StochasticProcess
variable {V : Type*}
/-- Discrete initial probability measure on `V → Bool` induced by weights `ν₀`. -/
noncomputable def initialMeasure (ν₀ : (V → Bool) → ℝ) : Measure (V → Bool) :=
  Measure.sum fun x ↦ ENNReal.ofReal (ν₀ x) • Measure.dirac x
theorem initialMeasure_def (ν₀ : (V → Bool) → ℝ) :
    initialMeasure ν₀ = Measure.sum fun x ↦ ENNReal.ofReal (ν₀ x) • Measure.dirac x := by rfl
/-- Product probability measure on `(V → Bool) × JumpChainSample` for initial law `ν₀` and
uniformization rate `Λ`. -/
noncomputable def sisMeasure (ν₀ : (V → Bool) → ℝ) (Λ : ℝ) :
    Measure ((V → Bool) × JumpChainSample) := (initialMeasure ν₀).prod (jumpChainMeasure Λ)
theorem sisMeasure_def (ν₀ : (V → Bool) → ℝ) (Λ : ℝ) :
    sisMeasure ν₀ Λ = (initialMeasure ν₀).prod (jumpChainMeasure Λ) := by rfl
/-- Product Bernoulli(`i₀`) initial distribution on `V → Bool`. -/
def bernoulliProductDist [Fintype V] (i₀ : ℝ) (x : V → Bool) : ℝ :=
  ∏ j : V, if x j then i₀ else 1 - i₀
@[simp] theorem bernoulliProductDist_apply [Fintype V] (i₀ : ℝ) (x : V → Bool) :
    bernoulliProductDist i₀ x = ∏ j : V, if x j then i₀ else 1 - i₀ := by rfl
private lemma measurableSet_of_slices [Finite V] {S : Set ((V → Bool) × JumpChainSample)}
    (hS : ∀ x₀, MeasurableSet (Prod.mk x₀ ⁻¹' S)) : MeasurableSet S := by
  rw [show S = ⋃ x₀, ({x₀} : Set (V → Bool)) ×ˢ (Prod.mk x₀ ⁻¹' S) by ext ⟨_, _⟩; simp]
  exact MeasurableSet.iUnion fun x₀ ↦ (MeasurableSet.singleton x₀).prod (hS x₀)
private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
variable [Fintype V] [DecidableEq V]
private lemma continuous_nonZero_row (Q : Matrix (V → Bool) (V → Bool) ℝ) (x₀ : V → Bool) :
    Continuous (fun t : ℝ ↦ ∑ y, if y ≠ zeroState then exp (t • Q) x₀ y else 0) :=
  continuous_sum_finset univ fun y _ ↦ by
    split_ifs <;> [exact (continuous_apply y).comp
      ((continuous_apply x₀).comp (Matrix.continuous_exp_smul Q)); exact continuous_const]
/-- Predicate for a discrete probability distribution `ν₀` on `V → Bool`. -/
def IsInitialDist (ν₀ : (V → Bool) → ℝ) : Prop := (∀ x, 0 ≤ ν₀ x) ∧ ∑ x, ν₀ x = 1
theorem isInitialDist_def (ν₀ : (V → Bool) → ℝ) :
    IsInitialDist ν₀ = ((∀ x, 0 ≤ ν₀ x) ∧ ∑ x, ν₀ x = 1) := by rfl
theorem isInitialDist_bernoulliProductDist {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) :
    IsInitialDist (bernoulliProductDist (V := V) i₀) := by
  refine ⟨fun x ↦ prod_nonneg fun j _ ↦ by split_ifs <;> linarith [hi₀.1, hi₀.2], ?_⟩
  simp only [bernoulliProductDist_apply]
  rw [← Fintype.prod_sum (fun (_ : V) (b : Bool) ↦ if b then i₀ else 1 - i₀)]
  exact prod_eq_one fun _ _ ↦ by simp
theorem bernoulliProductDist_marginal (i₀ : ℝ) (j : V) :
    ∑ x : V → Bool, bernoulliProductDist i₀ x * stateIndicator x j = i₀ := by
  have hterm (x : V → Bool) : bernoulliProductDist i₀ x * stateIndicator x j =
      ∏ k, if k = j then (if x k then i₀ else 0) else (if x k then i₀ else 1 - i₀) := by
    rw [bernoulliProductDist_apply, stateIndicator_apply, ← mul_prod_erase _ _ (mem_univ j),
      ← mul_prod_erase _ _ (mem_univ j), show (∏ k ∈ univ.erase j, if k = j then
        (if x k then i₀ else 0) else (if x k then i₀ else 1 - i₀)) = ∏ k ∈ univ.erase j,
        if x k then i₀ else 1 - i₀ from prod_congr rfl fun k hk ↦ by simp [ne_of_mem_erase hk]]
    simp only [↓reduceIte]; cases x j <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (k : V) (b : Bool) ↦
    if k = j then (if b then i₀ else 0) else (if b then i₀ else 1 - i₀)),
    ← mul_prod_erase _ _ (mem_univ j),
    prod_eq_one fun k hk ↦ by simp [ne_of_mem_erase hk], mul_one]; simp
private lemma isProbabilityMeasure_initialMeasure {ν₀ : (V → Bool) → ℝ} (hν : IsInitialDist ν₀) :
    IsProbabilityMeasure (initialMeasure ν₀) := ⟨by
  simp only [initialMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hν.1 x), hν.2, ENNReal.ofReal_one]⟩
private lemma lintegral_initialMeasure (ν₀ : (V → Bool) → ℝ) (f : (V → Bool) → ℝ≥0∞) :
    ∫⁻ x, f x ∂initialMeasure ν₀ = ∑ x : V → Bool, ENNReal.ofReal (ν₀ x) * f x := by
  rw [initialMeasure_def, lintegral_sum_measure, tsum_fintype]
  exact sum_congr rfl fun _ _ ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_countable f), smul_eq_mul]
theorem isProbabilityMeasure_sisMeasure {ν₀ : (V → Bool) → ℝ} (hν : IsInitialDist ν₀) (Λ : ℝ) :
    IsProbabilityMeasure (sisMeasure ν₀ Λ) := by
  have := isProbabilityMeasure_initialMeasure hν; rw [sisMeasure_def]; infer_instance
/-- Continuous-time SIS Markov process on `(V → Bool) × JumpChainSample`. -/
noncomputable def sisProcess (Q : Matrix (V → Bool) (V → Bool) ℝ) (Λ : ℝ) (t : ℝ)
    (p : (V → Bool) × JumpChainSample) : V → Bool :=
  inhomogeneousJumpChain (fun _ ↦ Q) Λ p.1 t p.2
@[simp] theorem sisProcess_apply (Q : Matrix (V → Bool) (V → Bool) ℝ) (Λ : ℝ) (t : ℝ)
    (p : (V → Bool) × JumpChainSample) :
    sisProcess Q Λ t p = inhomogeneousJumpChain (fun _ ↦ Q) Λ p.1 t p.2 := by rfl
/-- Extinction time `τ = inf {t ≥ 0 | X(t) = 0}` as an `ℝ≥0∞`-valued stopping time. -/
noncomputable def extinctionTime (Q : Matrix (V → Bool) (V → Bool) ℝ) (Λ : ℝ)
    (p : (V → Bool) × JumpChainSample) : ℝ≥0∞ :=
  jumpHittingTime ({zeroState} : Set (V → Bool)) (inhomogeneousJumpChain (fun _ ↦ Q) Λ p.1) p.2
@[simp] theorem extinctionTime_apply (Q : Matrix (V → Bool) (V → Bool) ℝ) (Λ : ℝ)
    (p : (V → Bool) × JumpChainSample) :
    extinctionTime Q Λ p = jumpHittingTime ({zeroState} : Set (V → Bool))
      (inhomogeneousJumpChain (fun _ ↦ Q) Λ p.1) p.2 := by rfl

private lemma sisMeasure_real_eq_sum {ν₀ : (V → Bool) → ℝ} (hν : IsInitialDist ν₀) (Λ : ℝ)
    {S : Set ((V → Bool) × JumpChainSample)} (hS : ∀ x₀, MeasurableSet (Prod.mk x₀ ⁻¹' S)) :
    (sisMeasure ν₀ Λ).real S =
      ∑ x₀ : V → Bool, ν₀ x₀ * (jumpChainMeasure Λ).real (Prod.mk x₀ ⁻¹' S) := by
  have := isProbabilityMeasure_initialMeasure hν
  rw [Measure.real, sisMeasure_def, Measure.prod_apply (measurableSet_of_slices hS),
    lintegral_initialMeasure, ENNReal.toReal_sum
      fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
  exact sum_congr rfl fun x₀ _ ↦ by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hν.1 x₀)]; rfl
private lemma zeroState_row_sum_eq_zero {Q : Matrix (V → Bool) (V → Bool) ℝ}
    (hzero : ∀ y, Q zeroState y = 0) (t : ℝ) :
    (∑ y : V → Bool, if y ≠ zeroState then exp (t • Q) zeroState y else 0) = 0 :=
  sum_eq_zero fun y _ ↦ by
    split_ifs with hy
    · have hd (s : ℝ) : HasDerivAt (fun u ↦ exp (u • Q) zeroState y) 0 s := by
        have h := Matrix.hasDerivAt_exp_smul_const_apply Q s zeroState y
        rw [Matrix.exp_smul_mul_self Q s, Matrix.mul_apply] at h; simpa [hzero] using h
      rw [is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0,
        zero_smul, exp_zero, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hy.symm]
    · rfl
private lemma absorbed_survival_eq {Q : Matrix (V → Bool) (V → Bool) ℝ} (hQ : Q.IsMarkovGenerator)
    (hzero : ∀ y, Q zeroState y = 0) {t : ℝ} (ht : 0 ≤ t) (x₀ : V → Bool) :
    1 - ∑ y ∈ univ.filter (· ∈ ({zeroState} : Set (V → Bool))),
        Matrix.markovEvolution (Matrix.absorbedGenerator ({zeroState} : Set _) (fun _ ↦ Q))
          0 t x₀ y =
      ∑ y : V → Bool, if y ≠ zeroState then exp (t • Q) x₀ y else 0 := by
  rw [show Matrix.absorbedGenerator ({zeroState} : Set (V → Bool)) (fun _ ↦ Q) = fun _ ↦ Q by
      funext _; ext i j; rw [Matrix.absorbedGenerator_apply]
      split_ifs with hi <;> [exact (Set.mem_singleton_iff.mp hi ▸ (hzero j).symm); rfl],
    show (univ.filter (· ∈ ({zeroState} : Set (V → Bool)))) = {zeroState} by ext y; simp,
    sum_singleton, Matrix.markovEvolution_const hQ le_rfl ht, sub_zero]
  have hsum1 := (Matrix.isStochasticMatrix_exp_smul hQ ht).row_sum x₀
  rw [← add_sum_erase _ _ (mem_univ zeroState),
    show ∑ y ∈ univ.erase zeroState, exp (t • Q) x₀ y =
      ∑ y, if y ≠ zeroState then exp (t • Q) x₀ y else 0 by
    rw [← sum_filter]; exact sum_congr (by ext y; simp) fun _ _ ↦ rfl] at hsum1; linarith
private lemma jumpHittingTime_zeroState_eq_zero (Q : Matrix (V → Bool) (V → Bool) ℝ) (Λ : ℝ)
    (ω : JumpChainSample) : jumpHittingTime ({zeroState} : Set (V → Bool))
      (inhomogeneousJumpChain (fun _ ↦ Q) Λ zeroState) ω = 0 := by
  rw [← nonpos_iff_eq_zero, jumpHittingTime_def]
  exact iInf_le (fun s : {s : NNReal | inhomogeneousJumpChain (fun _ ↦ Q) Λ zeroState s ω ∈
    ({zeroState} : Set (V → Bool))} ↦ (s.1 : ℝ≥0∞)) ⟨0, by simp [inhomogeneousJumpChain_zero]⟩

section ProcessMarginals
variable {Q : Matrix (V → Bool) (V → Bool) ℝ} (hQ : Q.IsMarkovGenerator) {Λ : ℝ} (hΛ : 0 < Λ)
  (hbdd : ∀ x, Matrix.departureRate Q x ≤ Λ) {ν₀ : (V → Bool) → ℝ} (hν : IsInitialDist ν₀)
include hQ hΛ hbdd hν
/-- Exact finite-time marginal probability of `sisProcess Q Λ t ∈ A` for any `t ≥ 0`. -/
theorem sisMeasure_real_state_eq {t : ℝ} (ht : 0 ≤ t) (A : Set (V → Bool))
    [DecidablePred (· ∈ A)] :
    (sisMeasure ν₀ Λ).real {p | sisProcess Q Λ t p ∈ A} =
      ∑ x₀ : V → Bool, ν₀ x₀ * ∑ y : V → Bool, if y ∈ A then exp (t • Q) x₀ y else 0 := by
  have hunion (x₀ : V → Bool) : Prod.mk x₀ ⁻¹' {p | sisProcess Q Λ t p ∈ A} =
      ⋃ y ∈ univ.filter (· ∈ A), {ω | inhomogeneousJumpChain (fun _ ↦ Q) Λ x₀ t ω = y} := by
    ext ω; simp [sisProcess_apply]
  have hmeas (x₀ y) :=
    measurableSet_inhomogeneousJumpChain_eq (Q := fun _ ↦ Q) measurable_const Λ x₀ t y
  rw [sisMeasure_real_eq_sum hν Λ fun x₀ ↦ by
    rw [hunion x₀]; exact MeasurableSet.biUnion (countable_toSet _) fun y _ ↦ hmeas x₀ y]
  refine sum_congr rfl fun x₀ _ ↦ congrArg (ν₀ x₀ * ·) ?_
  have hdisj : Set.PairwiseDisjoint ((univ.filter (· ∈ A) : Finset (V → Bool)) : Set (V → Bool))
      (fun y ↦ {ω | inhomogeneousJumpChain (fun _ ↦ Q) Λ x₀ t ω = y}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  rw [hunion x₀, measureReal_biUnion_finset hdisj fun y _ ↦ hmeas x₀ y, sum_filter]
  exact sum_congr rfl fun y _ ↦ by
    split_ifs <;> [rw [inhomogeneousJumpChain_prob_eq_markovEvolution
      (Matrix.isLocallyIntegrableGenerator_const hQ) hΛ (fun _ _ ↦ hbdd) x₀ y ht,
      Matrix.markovEvolution_const hQ le_rfl ht, sub_zero]; rfl]
/-- Probability of positive infected count equals the non-zero-state marginal sum. -/
theorem sisMeasure_real_infectedCount_pos_eq {t : ℝ} (ht : 0 ≤ t) :
    (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess Q Λ t p)} =
      ∑ x₀ : V → Bool, ν₀ x₀ * ∑ y : V → Bool, if y ≠ zeroState then exp (t • Q) x₀ y else 0 := by
  rw [show {p | 0 < infectedCount (sisProcess Q Λ t p)} =
      {p | sisProcess Q Λ t p ∈ {y : V → Bool | y ≠ zeroState}} from
    Set.ext fun p ↦ infectedCount_pos_iff_ne_zeroState (sisProcess Q Λ t p)]
  simpa using sisMeasure_real_state_eq hQ hΛ hbdd hν ht {y : V → Bool | y ≠ zeroState}
/-- When `zeroState` is absorbing, `{τ > t}` has the same probability as `{∑_i X_i(t) > 0}`. -/
theorem sisMeasure_real_nonExtinction_eq (hzero : ∀ y, Q zeroState y = 0) {t : ℝ} (ht : 0 ≤ t) :
    (sisMeasure ν₀ Λ).real {p | ENNReal.ofReal t < extinctionTime Q Λ p} =
      (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess Q Λ t p)} := by
  rw [sisMeasure_real_infectedCount_pos_eq hQ hΛ hbdd hν ht,
    sisMeasure_real_eq_sum hν Λ fun x₀ ↦ measurableSet_lt measurable_const
      (measurable_jumpHittingTime ({zeroState} : Set _) measurable_const Λ x₀)]
  refine sum_congr rfl fun x₀ _ ↦ congrArg (ν₀ x₀ * ·) ?_
  by_cases hx₀ : x₀ = zeroState
  · subst hx₀
    rw [show Prod.mk zeroState ⁻¹' {p | ENNReal.ofReal t < extinctionTime Q Λ p} = ∅ by
      ext ω; simp [jumpHittingTime_zeroState_eq_zero], measureReal_empty,
      zeroState_row_sum_eq_zero hzero t]
  · change (jumpChainMeasure Λ).real {ω | ENNReal.ofReal t < jumpHittingTime ({zeroState} : Set _)
      (inhomogeneousJumpChain (fun _ ↦ Q) Λ x₀) ω} = _
    rw [jumpChainMeasure_real_lt_jumpHittingTime ({zeroState} : Set _)
      (Matrix.isLocallyIntegrableGenerator_const hQ) hΛ (fun _ _ ↦ hbdd) (by simpa using hx₀) ht,
      absorbed_survival_eq hQ hzero ht x₀]
/-- Layer-cake identity expressing expected extinction time `𝔼[τ]` as the improper integral of
`ℙ(∑_i X_i(t) > 0)` over `(0, ∞)`, together with finiteness of the `ℝ≥0∞` expectation. -/
theorem lintegral_extinctionTime_eq_ofReal_setIntegral (hzero : ∀ y, Q zeroState y = 0)
    (hint : IntegrableOn
      (fun t ↦ (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess Q Λ t p)}) (Set.Ioi 0)) :
    ∫⁻ p, extinctionTime Q Λ p ∂sisMeasure ν₀ Λ =
      ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ),
        (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess Q Λ t p)}) := by
  have := isProbabilityMeasure_initialMeasure hν
  let row (x₀ : V → Bool) (t : ℝ) : ℝ := ∑ y, if y ≠ zeroState then exp (t • Q) x₀ y else 0
  have hterm (x₀ : V → Bool) : ∫⁻ ω, extinctionTime Q Λ (x₀, ω) ∂jumpChainMeasure Λ =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (row x₀ t) := by
    by_cases hx₀ : x₀ = zeroState
    · subst hx₀; simp_rw [show ∀ t, row zeroState t = 0 from zeroState_row_sum_eq_zero hzero]
      simp [extinctionTime_apply, jumpHittingTime_zeroState_eq_zero]
    · change ∫⁻ ω, jumpHittingTime ({zeroState} : Set _)
        (inhomogeneousJumpChain (fun _ ↦ Q) Λ x₀) ω ∂jumpChainMeasure Λ = _
      rw [lintegral_jumpHittingTime_eq_setLIntegral ({zeroState} : Set _)
        (Matrix.isLocallyIntegrableGenerator_const hQ) hΛ (fun _ _ ↦ hbdd) (by simpa using hx₀)]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [absorbed_survival_eq hQ hzero ht.le x₀]
  have hmeas_row (x₀ : V → Bool) : Measurable (fun t : ℝ ↦ ENNReal.ofReal (row x₀ t)) :=
    ENNReal.measurable_ofReal.comp (continuous_nonZero_row Q x₀).measurable
  have hlint : ∫⁻ p, extinctionTime Q Λ p ∂sisMeasure ν₀ Λ = ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess Q Λ t p)}) := by
    rw [sisMeasure_def, lintegral_prod _ (show Measurable (extinctionTime Q Λ) from fun _ hs ↦
      measurableSet_of_slices fun x₀ ↦
        (measurable_jumpHittingTime ({zeroState} : Set _) measurable_const Λ x₀) hs).aemeasurable,
      lintegral_initialMeasure]; simp_rw [hterm, ← lintegral_const_mul _ (hmeas_row _)]
    rw [← tsum_fintype (L := SummationFilter.unconditional _),
      ← MeasureTheory.lintegral_tsum fun x₀ ↦ ((hmeas_row x₀).const_mul _).aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [tsum_fintype, ← sisMeasure_def, sisMeasure_real_infectedCount_pos_eq hQ hΛ hbdd hν ht.le,
      ENNReal.ofReal_sum_of_nonneg fun x₀ _ ↦ mul_nonneg (hν.1 x₀) (sum_nonneg fun y _ ↦ by
        split_ifs <;> [exact (Matrix.isStochasticMatrix_exp_smul hQ ht.le).nonneg x₀ y;
          exact le_rfl])]
    exact sum_congr rfl fun x₀ _ ↦ (ENNReal.ofReal_mul (hν.1 x₀)).symm
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
/-- Layer-cake identity expressing expected extinction time `𝔼[τ]` as the improper integral of
`ℙ(∑_i X_i(t) > 0)` over `(0, ∞)`. -/
theorem toReal_lintegral_extinctionTime_eq_setIntegral (hzero : ∀ y, Q zeroState y = 0)
    (hint : IntegrableOn
      (fun t ↦ (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess Q Λ t p)}) (Set.Ioi 0)) :
    (∫⁻ p, extinctionTime Q Λ p ∂sisMeasure ν₀ Λ).toReal =
      ∫ t in Set.Ioi (0 : ℝ),
        (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess Q Λ t p)} := by
  rw [lintegral_extinctionTime_eq_ofReal_setIntegral hQ hΛ hbdd hν hzero hint,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ measureReal_nonneg)]
end ProcessMarginals
end StochasticProcess

/-! ### 3. General Linear-Rate Domination Engine -/
section LinearDomination
variable {V : Type*} [Fintype V] [DecidableEq V]
/-- Entrywise nonnegativity of `exp (t • M)` for a Metzler matrix `M` and `t ≥ 0`. -/
theorem exp_smul_nonneg_of_offDiag_nonneg {M : Matrix V V ℝ} (hM : ∀ i j, i ≠ j → 0 ≤ M i j)
    {t : ℝ} (ht : 0 ≤ t) (i j : V) : 0 ≤ exp (t • M) i j :=
  ((Matrix.isMetzler_iff_forall_exp_nonneg M).mp ((Matrix.isMetzler_iff).mpr hM) t ht).apply i j
/-- Euclidean-norm growth bound for `exp (t • M) *ᵥ v` in terms of `largestEigenvalue hM`. -/
theorem norm_exp_smul_mulVec_le_of_isHermitian [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {t : ℝ} (ht : 0 ≤ t) (v : V → ℝ) :
    (exp (t • M) *ᵥ v) ⬝ᵥ (exp (t • M) *ᵥ v) ≤
      Real.exp (2 * largestEigenvalue hM * t) * (v ⬝ᵥ v) := by
  let lam := largestEigenvalue hM; let w : ℝ → V → ℝ := fun s ↦ exp (s • M) *ᵥ v
  let u : ℝ → ℝ := fun s ↦ Real.exp (-(2 * lam * s)) * (w s ⬝ᵥ w s)
  have hw (s : ℝ) (i : V) : HasDerivAt (fun r ↦ w r i) ((M *ᵥ w s) i) s := by
    have hsum : HasDerivAt (fun r ↦ ∑ j : V, exp (r • M) i j * v j)
        (∑ j : V, (exp (s • M) * M) i j * v j) s :=
      HasDerivAt.fun_sum (u := univ) fun j _ ↦
        (Matrix.hasDerivAt_exp_smul_const_apply M s i j).mul_const (v j)
    refine hsum.congr_deriv ?_
    rw [Matrix.exp_smul_mul_self M s]
    simpa [w, Matrix.mulVec, dotProduct] using
      (congrFun (Matrix.mulVec_mulVec v M (exp (s • M))) i).symm
  have hu (s : ℝ) : HasDerivAt u
      (Real.exp (-(2 * lam * s)) * (2 * (w s ⬝ᵥ (M *ᵥ w s) - lam * (w s ⬝ᵥ w s)))) s := by
    have hdot : HasDerivAt (fun r ↦ w r ⬝ᵥ w r) (2 * (w s ⬝ᵥ (M *ᵥ w s))) s := by
      have hsum : HasDerivAt (fun r ↦ ∑ i : V, w r i * w r i)
          (∑ i : V, ((M *ᵥ w s) i * w s i + w s i * (M *ᵥ w s) i)) s :=
        HasDerivAt.fun_sum (u := univ) fun i _ ↦ (hw s i).mul (hw s i)
      refine hsum.congr_deriv ?_
      simp only [dotProduct, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    convert (by simpa using ((hasDerivAt_id s).const_mul (2 * lam)).fun_neg :
      HasDerivAt (fun r ↦ -(2 * lam * r)) (-(2 * lam)) s).exp.mul hdot using 1; ring
  have hle : u t ≤ v ⬝ᵥ v := by
    simpa [u, w] using antitone_of_deriv_nonpos (fun s ↦ (hu s).differentiableAt) (fun s ↦ by
      rw [(hu s).deriv]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (by linarith [dotProduct_mulVec_le_largestEigenvalue hM (w s)])) ht
  simpa [u, ← mul_assoc, ← Real.exp_add] using
    mul_le_mul_of_nonneg_left hle (Real.exp_pos (2 * lam * t)).le
private lemma marginal_le_exp_majorant {rate : (V → Bool) → V → ℝ} {δ : ℝ}
    (hr : ∀ x i, 0 ≤ rate x i) (hδ : 0 ≤ δ) {A : Matrix V V ℝ} (hA_nn : ∀ i j, 0 ≤ A i j)
    (hmaj : ∀ x i, x i = false → rate x i ≤ ∑ j : V, A i j * stateIndicator x j)
    {ν₀ : (V → Bool) → ℝ} (hν : IsInitialDist ν₀) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    (∑ x₀, ν₀ x₀ * ∑ y, exp (t • sisGeneratorOfRates rate δ) x₀ y * stateIndicator y i) ≤
      (exp (t • (A - Matrix.diagonal fun _ ↦ δ)) *ᵥ
        (fun j ↦ ∑ x₀, ν₀ x₀ * stateIndicator x₀ j)) i := by
  let Q := sisGeneratorOfRates rate δ; let M := A - Matrix.diagonal (fun _ : V ↦ δ)
  let p : ℝ → V → ℝ := fun s k ↦ ∑ x₀, ν₀ x₀ * ∑ y, exp (s • Q) x₀ y * stateIndicator y k
  let p' : ℝ → V → ℝ := fun s k ↦ ∑ x₀, ν₀ x₀ * ∑ y, (exp (s • Q) * Q) x₀ y * stateIndicator y k
  have hQ := isMarkovGenerator_sisGeneratorOfRates hr hδ
  have hp_deriv (s : ℝ) (k : V) : HasDerivAt (fun r ↦ p r k) (p' s k) s :=
    HasDerivAt.fun_sum fun x₀ _ ↦ (HasDerivAt.fun_sum fun y _ ↦
      (Matrix.hasDerivAt_exp_smul_const_apply Q s x₀ y).mul_const
        (stateIndicator y k)).const_mul (ν₀ x₀)
  have hp'_le (s : ℝ) (hs : 0 ≤ s) (k : V) : p' s k ≤ (M *ᵥ p s) k := by
    rw [show (M *ᵥ p s) k = ∑ x₀, ν₀ x₀ * ∑ z,
        exp (s • Q) x₀ z * ((∑ j, A k j * stateIndicator z j) - δ * stateIndicator z k) by
      rw [show (M *ᵥ p s) k = (∑ j, A k j * p s j) - δ * p s k by
        dsimp only [M]; rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_diagonal]; rfl]
      simp only [p, mul_sum, mul_sub, sum_sub_distrib]; congr 1
      · rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      · exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring]
    refine sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_left ?_ (hν.1 x₀)
    rw [show ∑ y, (exp (s • Q) * Q) x₀ y * stateIndicator y k =
        ∑ z, exp (s • Q) x₀ z * (if z k then -δ else rate z k) by
      simp only [Matrix.mul_apply, sum_mul]; rw [sum_comm]; refine sum_congr rfl fun z _ ↦ ?_
      rw [← sisGeneratorOfRates_mulVec_stateIndicator rate δ k z]
      simp only [Matrix.mulVec, dotProduct, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring]
    refine sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_
      ((Matrix.isStochasticMatrix_exp_smul hQ hs).nonneg x₀ z)
    cases hzk : z k <;> rw [stateIndicator_apply, hzk]
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]; exact hmaj z k hzk
    · simp only [↓reduceIte, mul_one]; linarith [sum_nonneg fun j (_ : j ∈ univ) ↦
        mul_nonneg (hA_nn k j) (stateIndicator_nonneg z j)]
  let g : ℝ → ℝ := fun s ↦ (exp ((t - s) • M) *ᵥ p s) i
  have hg_deriv (s : ℝ) :
      HasDerivAt g (∑ k, exp ((t - s) • M) i k * (p' s k - (M *ᵥ p s) k)) s := by
    have hsum := HasDerivAt.fun_sum fun k (_ : k ∈ univ) ↦
      (show HasDerivAt (fun r ↦ exp ((t - r) • M) i k) (-((exp ((t - s) • M) * M) i k)) s from
        (HasDerivAt.comp s
          (Matrix.hasDerivAt_exp_smul_const_apply M (t - s) i k)
          (by simpa using (hasDerivAt_const s t).fun_sub (hasDerivAt_id s))).congr_deriv
          (by ring)).mul (hp_deriv s k)
    have hassoc : ∑ k, (exp ((t - s) • M) * M) i k * p s k =
        ∑ k, exp ((t - s) • M) i k * (M *ᵥ p s) k := by
      simpa [Matrix.mulVec, dotProduct] using
        (congrFun (Matrix.mulVec_mulVec (p s) (exp ((t - s) • M)) M) i).symm
    exact hsum.congr_deriv (by
      simp only [mul_sub, sum_sub_distrib, sum_add_distrib, neg_mul, sum_neg_distrib, hassoc]; ring)
  have hle := antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
    (fun s _ ↦ (hg_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hg_deriv s).deriv]
      exact sum_nonpos fun k _ ↦ mul_nonpos_of_nonneg_of_nonpos
        (exp_smul_nonneg_of_offDiag_nonneg (fun a b hab ↦ by
          simp [M, Matrix.sub_apply, hab, hA_nn a b]) (by linarith [hs.2]) i k)
        (sub_nonpos.mpr (hp'_le s hs.1.le k))) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hp0 : p 0 = fun j ↦ ∑ x₀, ν₀ x₀ * stateIndicator x₀ j := by
    funext j; simp only [p, zero_smul, exp_zero, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte]
  rwa [show g t = p t i by simp [g], show g 0 = (exp (t • M) *ᵥ
    fun j ↦ ∑ x₀, ν₀ x₀ * stateIndicator x₀ j) i by simp [g, hp0]] at hle
section LinearMajorant
variable [Nonempty V] {rate : (V → Bool) → V → ℝ} {δ : ℝ} (hr : ∀ x i, 0 ≤ rate x i) (hδ : 0 < δ)
  {A : Matrix V V ℝ} (hA : A.IsHermitian) (hA_nn : ∀ i j, 0 ≤ A i j)
  (hmaj : ∀ x i, x i = false → rate x i ≤ ∑ j : V, A i j * stateIndicator x j)
  {Λ : ℝ} (hΛ : 0 < Λ) (hbdd : ∀ x, Matrix.departureRate (sisGeneratorOfRates rate δ) x ≤ Λ)
  {ν₀ : (V → Bool) → ℝ} (hν : IsInitialDist ν₀)
include hr hδ hA hA_nn hmaj hΛ hbdd hν
/-- General linear-majorant bound on the non-extinction probability `ℙ(∑_i X_i(t) > 0)`. -/
theorem nonExtinction_prob_le_of_linear_majorant {t : ℝ} (ht : 0 ≤ t) :
    let p₀ : V → ℝ := fun j ↦ ∑ x : V → Bool, ν₀ x * stateIndicator x j
    (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess (sisGeneratorOfRates rate δ) Λ t p)} ≤
      Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (p₀ ⬝ᵥ p₀) *
        Real.exp ((largestEigenvalue hA - δ) * t) := by
  intro p₀; let Q := sisGeneratorOfRates rate δ; let M := A - Matrix.diagonal (fun _ : V ↦ δ)
  have hQ := isMarkovGenerator_sisGeneratorOfRates hr hδ.le
  have hst := Matrix.isStochasticMatrix_exp_smul hQ ht
  have hmarkov : (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess Q Λ t p)} ≤
      ∑ i : V, ∑ x₀, ν₀ x₀ * ∑ y, exp (t • Q) x₀ y * stateIndicator y i := by
    rw [sisMeasure_real_infectedCount_pos_eq hQ hΛ hbdd hν ht,
      show ∑ i : V, ∑ x₀, ν₀ x₀ * ∑ y, exp (t • Q) x₀ y * stateIndicator y i =
        ∑ x₀, ν₀ x₀ * ∑ y, exp (t • Q) x₀ y * ∑ i, stateIndicator y i by
        rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_
        rw [← mul_sum]; congr 1; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm]
    refine sum_le_sum fun x₀ _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun y _ ↦ ?_) (hν.1 x₀)
    split_ifs with hy
    · simpa using mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ ∑ i, stateIndicator y i by
        rw [← infectedCount_cast_eq_sum]
        exact_mod_cast (infectedCount_pos_iff_ne_zeroState y).mpr hy) (hst.nonneg x₀ y)
    · exact mul_nonneg (hst.nonneg x₀ y) (sum_nonneg fun i _ ↦ stateIndicator_nonneg y i)
  let w : V → ℝ := exp (t • M) *ᵥ p₀
  have hcs : ∑ i, w i ≤ Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (w ⬝ᵥ w) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans ((Real.sqrt_le_sqrt
      (by simpa [dotProduct, sq] using sum_mul_sq_le_sq_mul_sq univ (fun _ ↦ (1 : ℝ)) w)).trans_eq
      (Real.sqrt_mul (Nat.cast_nonneg _) _)))
  have hnorm :=
    norm_exp_smul_mulVec_le_of_isHermitian (isHermitian_sub_diagonal hA (fun _ ↦ δ)) ht p₀
  rw [largestEigenvalue_sub_scalar hA δ] at hnorm
  have hsqrt : Real.sqrt (w ⬝ᵥ w) ≤
      Real.sqrt (p₀ ⬝ᵥ p₀) * Real.exp ((largestEigenvalue hA - δ) * t) :=
    (Real.sqrt_le_sqrt hnorm).trans_eq (by
      rw [Real.sqrt_mul (Real.exp_pos _).le, show Real.exp (2 * (largestEigenvalue hA - δ) * t) =
        (Real.exp ((largestEigenvalue hA - δ) * t)) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; ring,
        Real.sqrt_sq (Real.exp_pos _).le, mul_comm])
  linarith [hmarkov, sum_le_sum fun i (_ : i ∈ univ) ↦
    marginal_le_exp_majorant hr hδ.le hA_nn hmaj hν ht i, hcs,
    mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg (Fintype.card V))]
/-- Specialized linear-majorant bound for uniform initial marginals `p₀ j = i₀`. -/
theorem nonExtinction_prob_le_of_linear_majorant_uniform {i₀ : ℝ} (hi₀ : 0 ≤ i₀)
    (hmarg : ∀ j : V, ∑ x : V → Bool, ν₀ x * stateIndicator x j = i₀) {t : ℝ} (ht : 0 ≤ t) :
    (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess (sisGeneratorOfRates rate δ) Λ t p)} ≤
      (Fintype.card V : ℝ) * i₀ * Real.exp ((largestEigenvalue hA - δ) * t) := by
  have h := nonExtinction_prob_le_of_linear_majorant hr hδ hA hA_nn hmaj hΛ hbdd hν ht
  dsimp only at h
  rwa [show (fun j : V ↦ ∑ x, ν₀ x * stateIndicator x j) ⬝ᵥ
        (fun j : V ↦ ∑ x, ν₀ x * stateIndicator x j) = (Fintype.card V : ℝ) * i₀ ^ 2 by
      simp only [dotProduct, hmarg, sum_const, card_univ, nsmul_eq_mul, sq],
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hi₀, ← mul_assoc,
    Real.mul_self_sqrt (Nat.cast_nonneg _)] at h
/-- General expected extinction time bound under a subcritical linear majorant `λ(A) < δ`,
including finiteness of the `ℝ≥0∞` expectation. -/
theorem expected_extinctionTime_le_of_linear_majorant (h0 : ∀ i, rate zeroState i = 0)
    (hsub : largestEigenvalue hA < δ) :
    (∫⁻ p, extinctionTime (sisGeneratorOfRates rate δ) Λ p ∂sisMeasure ν₀ Λ) ≠ ⊤ ∧
    (∫⁻ p, extinctionTime (sisGeneratorOfRates rate δ) Λ p ∂sisMeasure ν₀ Λ).toReal ≤
      (Real.log (Fintype.card V : ℝ) + 1) / (δ - largestEigenvalue hA) := by
  have := isProbabilityMeasure_sisMeasure hν Λ
  let Q := sisGeneratorOfRates rate δ; let n : ℝ := (Fintype.card V : ℝ)
  let a : ℝ := δ - largestEigenvalue hA
  let P : ℝ → ℝ := fun t ↦ (sisMeasure ν₀ Λ).real {p | 0 < infectedCount (sisProcess Q Λ t p)}
  have hQ := isMarkovGenerator_sisGeneratorOfRates hr hδ.le; have ha_pos : 0 < a := sub_pos.mpr hsub
  have hn_ge1 : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := V))
  have hn_pos : 0 < n := by linarith
  have hP_le_exp (t : ℝ) (ht : 0 ≤ t) : P t ≤ n * Real.exp (-a * t) := by
    let p₀ : V → ℝ := fun j ↦ ∑ x, ν₀ x * stateIndicator x j
    have h := nonExtinction_prob_le_of_linear_majorant hr hδ hA hA_nn hmaj hΛ hbdd hν ht
    have hdot_le : p₀ ⬝ᵥ p₀ ≤ n := (sum_le_sum (g := fun _ : V ↦ (1 : ℝ)) fun j _ ↦ by
      have hnn : 0 ≤ p₀ j := sum_nonneg fun x _ ↦ mul_nonneg (hν.1 x) (stateIndicator_nonneg x j)
      have h1 : p₀ j ≤ 1 := (sum_le_sum (g := fun x ↦ ν₀ x * 1) fun x _ ↦ mul_le_mul_of_nonneg_left
        (by simp only [stateIndicator_apply]; split_ifs <;> norm_num) (hν.1 x)).trans_eq
        (by simp only [mul_one]; exact hν.2)
      nlinarith).trans_eq (by simp [n])
    rw [show (largestEigenvalue hA - δ) * t = -a * t by dsimp only [a]; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt hdot_le) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hn_pos.le))
      (Real.exp_pos _).le)
  have hP_cont : ContinuousOn P (Set.Ioi (0 : ℝ)) :=
    (continuous_sum_finset univ fun x₀ _ ↦ continuous_const.mul (continuous_nonZero_row Q x₀)
      ).continuousOn.congr fun t ht ↦ sisMeasure_real_infectedCount_pos_eq hQ hΛ hbdd hν ht.le
  have hP_int : IntegrableOn P (Set.Ioi (0 : ℝ)) :=
    Integrable.mono' ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha_pos) 0).const_mul n)
      (hP_cont.aestronglyMeasurable measurableSet_Ioi) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact hP_le_exp t ht.le)
  refine ⟨?_, ?_⟩
  · rw [lintegral_extinctionTime_eq_ofReal_setIntegral hQ hΛ hbdd hν
      (sisGeneratorOfRates_zero_row δ h0) hP_int]
    exact ENNReal.ofReal_ne_top
  · rw [toReal_lintegral_extinctionTime_eq_setIntegral hQ hΛ hbdd hν
      (sisGeneratorOfRates_zero_row δ h0) hP_int]
    let T : ℝ := Real.log n / a; have hT_nn : 0 ≤ T := div_nonneg (Real.log_nonneg hn_ge1) ha_pos.le
    rw [(Set.Ioc_union_Ioi_eq_Ioi hT_nn).symm, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hP_int.mono_set Set.Ioc_subset_Ioi_self)
      (hP_int.mono_set (Set.Ioi_subset_Ioi hT_nn))]
    have hpart1 : ∫ t in Set.Ioc (0 : ℝ) T, P t ≤ T := by
      simpa [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hT_nn] using
        (setIntegral_mono_on (hP_int.mono_set Set.Ioc_subset_Ioi_self)
          (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc
          fun _ _ ↦ (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ :
          ∫ t in Set.Ioc (0 : ℝ) T, P t ≤ ∫ _ in Set.Ioc (0 : ℝ) T, (1 : ℝ))
    have hpart2 : ∫ t in Set.Ioi T, P t ≤ 1 / a := by
      refine (setIntegral_mono_on (hP_int.mono_set (Set.Ioi_subset_Ioi hT_nn))
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha_pos) T).const_mul n)
        measurableSet_Ioi fun t ht ↦ hP_le_exp t (hT_nn.trans ht.le)).trans_eq ?_
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr ha_pos) T,
        show -a * T = -Real.log n by dsimp only [T]; field_simp [ha_pos.ne'],
        Real.exp_neg, Real.exp_log hn_pos]; field_simp [ha_pos.ne', hn_pos.ne']
    linarith [show T + 1 / a = (Real.log n + 1) / a by dsimp only [T]; ring]
end LinearMajorant
end LinearDomination

/-! ### 4. Concave Hypergraph Extinction Thresholds and Expected Extinction Time -/
section Section8_1
private lemma deriv_zero_nonneg_of_nonneg {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf_nn : ∀ r ≥ 0, 0 ≤ f r) (hf_diff : DifferentiableAt ℝ f 0) : 0 ≤ deriv f 0 :=
  ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).mono_left
    (nhdsGT_le_nhdsNE 0)) (by
      filter_upwards [self_mem_nhdsWithin] with t (ht : (0 : ℝ) < t)
      rw [slope_def_field, hf0, sub_zero, sub_zero]; exact div_nonneg (hf_nn t ht.le) ht.le)
private lemma concave_le_deriv_zero_mul {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf0 : f 0 = 0) (hf_diff : DifferentiableAt ℝ f 0) {x : ℝ} (hx : 0 ≤ x) :
    f x ≤ deriv f 0 * x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [hf0]
  · have htend : Tendsto (fun t : ℝ ↦ slope f 0 (t * x)) (𝓝[>] 0) (𝓝 (deriv f 0)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hf_diff.hasDerivAt).mono_left (nhdsGT_le_nhdsNE 0)).comp
        (tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((continuous_id.mul_const x).continuousAt
          (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos ht hx_pos⟩)
    refine (div_le_iff₀ hx_pos).mp (ge_of_tendsto htend ?_)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hcv := hconc.2 (le_refl (0 : ℝ)) hx_pos.le (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, hf0] at hcv
    rw [slope_def_field, hf0, sub_zero, sub_zero, div_le_div_iff₀ hx_pos (mul_pos ht.1 hx_pos)]
    nlinarith
private lemma tendsto_zero_of_exp_bound {P : ℝ → ℝ} {C r : ℝ} (hnn : ∀ t, 0 ≤ P t) (hr : r < 0)
    (hb : ∀ t ≥ 0, P t ≤ C * Real.exp (r * t)) : Tendsto P atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall hnn) (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hb t ht) (by
    simpa using (Real.tendsto_exp_atBot.comp
      (Tendsto.const_mul_atTop_of_neg hr tendsto_id)).const_mul C)
variable {V : Type*} [Fintype V]
private lemma infectionRate_le_linear_cooccurrence (H : Hypergraph V) {β : ℝ} (hβ : 0 ≤ β)
    {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0)
    (hf_diff : DifferentiableAt ℝ f 0) (x : V → Bool) (i : V) :
    infectionRate H β f x i ≤
      ∑ j : V, ((β * deriv f 0) • cooccurrenceMatrix H) i j * stateIndicator x j := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left
    (concave_le_deriv_zero_mul hconc hf0 hf_diff (sum_nonneg fun j _ ↦
      mul_nonneg (stateIndicator_nonneg x j) (incidenceMatrix_nonneg H j h)))
    (incidenceMatrix_nonneg H i h)) hβ).trans_eq ?_
  simp only [Matrix.smul_apply, smul_eq_mul, cooccurrenceMatrix_apply, mul_sum, sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
/-- Category-weighted co-occurrence matrix `∑_k f_k'(0) W^{(k)}` for a partitioned hypergraph. -/
noncomputable def weightedCooccurrenceMatrix {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) (f : κ → ℝ → ℝ) : Matrix V V ℝ :=
  ∑ k : κ, deriv (f k) 0 • categoryCooccurrenceMatrix H cat k
theorem weightedCooccurrenceMatrix_def {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) (f : κ → ℝ → ℝ) : weightedCooccurrenceMatrix H cat f =
      ∑ k : κ, deriv (f k) 0 • categoryCooccurrenceMatrix H cat k := by rfl
theorem weightedCooccurrenceMatrix_isHermitian {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) (f : κ → ℝ → ℝ) : (weightedCooccurrenceMatrix H cat f).IsHermitian := by
  rw [weightedCooccurrenceMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact sum_congr rfl fun k _ ↦
    (categoryCooccurrenceMatrix_isHermitian H cat k).smul (IsSelfAdjoint.all (deriv (f k) 0))
private lemma weightedCooccurrenceMatrix_nonneg {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) {f : κ → ℝ → ℝ} (hf0 : ∀ k, f k 0 = 0)
    (hf_nn : ∀ k, ∀ r ≥ 0, 0 ≤ f k r) (hf_diff : ∀ k, DifferentiableAt ℝ (f k) 0) (i j : V) :
    0 ≤ weightedCooccurrenceMatrix H cat f i j := by
  simp only [weightedCooccurrenceMatrix_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact sum_nonneg fun k _ ↦ mul_nonneg
    (deriv_zero_nonneg_of_nonneg (hf0 k) (hf_nn k) (hf_diff k))
    (categoryCooccurrenceMatrix_nonneg H cat k i j)
private lemma partitionedInfectionRate_le_linear {κ : Type*} [Fintype κ] (H : Hypergraph V)
    (cat : H.edgeSet → κ) {β : ℝ} (hβ : 0 ≤ β) {f : κ → ℝ → ℝ}
    (hconc : ∀ k, ConcaveOn ℝ (Set.Ici 0) (f k)) (hf0 : ∀ k, f k 0 = 0)
    (hf_diff : ∀ k, DifferentiableAt ℝ (f k) 0) (x : V → Bool) (i : V) :
    partitionedInfectionRate H cat β f x i ≤
      ∑ j : V, (β • weightedCooccurrenceMatrix H cat f) i j * stateIndicator x j := by
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ ↦ sum_le_sum fun h _ ↦
    mul_le_mul_of_nonneg_left (concave_le_deriv_zero_mul (hconc k) (hf0 k) (hf_diff k)
      (sum_nonneg fun j _ ↦ mul_nonneg (stateIndicator_nonneg x j)
        (categoryIncidenceMatrix_nonneg H cat k j h)))
      (categoryIncidenceMatrix_nonneg H cat k i h)) hβ).trans_eq ?_
  simp only [weightedCooccurrenceMatrix_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    categoryCooccurrenceMatrix_apply, mul_sum, sum_mul]
  symm; rw [sum_comm]; refine sum_congr rfl fun k _ ↦ ?_; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
section ConcaveUnpartitioned
variable [DecidableEq V] [Nonempty V] (H : Hypergraph V) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ)
  {f : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Ici 0) f) (hf0 : f 0 = 0) (hf_nn : ∀ r ≥ 0, 0 ≤ f r)
  (hf_diff : DifferentiableAt ℝ f 0) {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ : 0 < Λ)
  (hbdd : ∀ x, Matrix.departureRate (sisGenerator H β δ f) x ≤ Λ)
include hβ hδ hconc hf0 hf_nn hf_diff hi₀ hΛ hbdd
/-- Exponential upper bound on the probability of non-extinction for concave infection `f`. -/
theorem exponential_decay_concave {t : ℝ} (ht : 0 ≤ t) :
    (sisMeasure (bernoulliProductDist i₀) Λ).real
        {p | 0 < infectedCount (sisProcess (sisGenerator H β δ f) Λ t p)} ≤
      (Fintype.card V : ℝ) * i₀ * Real.exp
        ((β * deriv f 0 * largestEigenvalue (cooccurrenceMatrix_isHermitian H) - δ) * t) := by
  have hc : 0 ≤ β * deriv f 0 := mul_nonneg hβ (deriv_zero_nonneg_of_nonneg hf0 hf_nn hf_diff)
  have h := nonExtinction_prob_le_of_linear_majorant_uniform (infectionRate_nonneg H hβ hf_nn) hδ
    ((cooccurrenceMatrix_isHermitian H).smul (IsSelfAdjoint.all (β * deriv f 0)))
    (fun i j ↦ mul_nonneg hc (cooccurrenceMatrix_nonneg H i j))
    (fun x i _ ↦ infectionRate_le_linear_cooccurrence H hβ hconc hf0 hf_diff x i)
    hΛ hbdd (isInitialDist_bernoulliProductDist hi₀) hi₀.1 (bernoulliProductDist_marginal i₀) ht
  rwa [largestEigenvalue_smul_nonneg (cooccurrenceMatrix_isHermitian H) hc] at h
/-- Under `λ(W) f'(0) β / δ < 1`, the probability of infection vanishes as `t → ∞`. -/
theorem exponential_decay_concave_tendsto
    (hsub : largestEigenvalue (cooccurrenceMatrix_isHermitian H) * deriv f 0 * β / δ < 1) :
    Tendsto (fun t ↦ (sisMeasure (bernoulliProductDist i₀) Λ).real
      {p | 0 < infectedCount (sisProcess (sisGenerator H β δ f) Λ t p)}) atTop (𝓝 0) :=
  tendsto_zero_of_exp_bound (fun _ ↦ measureReal_nonneg) (by linarith [(div_lt_one hδ).mp hsub])
    fun _ ht ↦ exponential_decay_concave H hβ hδ hconc hf0 hf_nn hf_diff hi₀ hΛ hbdd ht
/-- Expected extinction time upper bound for concave `f` when `λ(W) f'(0) β < δ`. -/
theorem expected_extinctionTime_le_concave
    (hsub : largestEigenvalue (cooccurrenceMatrix_isHermitian H) * deriv f 0 * β < δ) :
    (∫⁻ p, extinctionTime (sisGenerator H β δ f) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ) ≠ ⊤ ∧
    (∫⁻ p, extinctionTime (sisGenerator H β δ f) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ).toReal ≤
      (Real.log (Fintype.card V : ℝ) + 1) /
        (δ - deriv f 0 * β * largestEigenvalue (cooccurrenceMatrix_isHermitian H)) := by
  have hc : 0 ≤ β * deriv f 0 := mul_nonneg hβ (deriv_zero_nonneg_of_nonneg hf0 hf_nn hf_diff)
  have h := expected_extinctionTime_le_of_linear_majorant (infectionRate_nonneg H hβ hf_nn) hδ
    ((cooccurrenceMatrix_isHermitian H).smul (IsSelfAdjoint.all (β * deriv f 0)))
    (fun i j ↦ mul_nonneg hc (cooccurrenceMatrix_nonneg H i j))
    (fun x i _ ↦ infectionRate_le_linear_cooccurrence H hβ hconc hf0 hf_diff x i) hΛ hbdd
    (isInitialDist_bernoulliProductDist hi₀) (infectionRate_zeroState H β hf0)
    (by rw [largestEigenvalue_smul_nonneg (cooccurrenceMatrix_isHermitian H) hc]; linarith)
  rw [largestEigenvalue_smul_nonneg (cooccurrenceMatrix_isHermitian H) hc] at h
  rw [sisGenerator_def]
  exact ⟨h.1, by simpa [mul_comm, mul_left_comm, mul_assoc] using h.2⟩
end ConcaveUnpartitioned
section ConcavePartitioned
variable [DecidableEq V] [Nonempty V] {κ : Type*} [Fintype κ] (H : Hypergraph V)
  (cat : H.edgeSet → κ) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) {f : κ → ℝ → ℝ}
  (hconc : ∀ k, ConcaveOn ℝ (Set.Ici 0) (f k)) (hf0 : ∀ k, f k 0 = 0)
  (hf_nn : ∀ k, ∀ r ≥ 0, 0 ≤ f k r) (hf_diff : ∀ k, DifferentiableAt ℝ (f k) 0)
  {i₀ : ℝ} (hi₀ : i₀ ∈ Set.Icc (0 : ℝ) 1) {Λ : ℝ} (hΛ : 0 < Λ)
  (hbdd : ∀ x, Matrix.departureRate (partitionedSisGenerator H cat β δ f) x ≤ Λ)
include hβ hδ hconc hf0 hf_nn hf_diff hi₀ hΛ hbdd
/-- Exponential upper bound on the non-extinction probability for partitioned hypergraphs. -/
theorem generalized_exponential_decay_concave {t : ℝ} (ht : 0 ≤ t) :
    (sisMeasure (bernoulliProductDist i₀) Λ).real
        {p | 0 < infectedCount (sisProcess (partitionedSisGenerator H cat β δ f) Λ t p)} ≤
      (Fintype.card V : ℝ) * i₀ * Real.exp
        ((β * largestEigenvalue (weightedCooccurrenceMatrix_isHermitian H cat f) - δ) * t) := by
  have h := nonExtinction_prob_le_of_linear_majorant_uniform
    (partitionedInfectionRate_nonneg H cat hβ hf_nn) hδ
    ((weightedCooccurrenceMatrix_isHermitian H cat f).smul (IsSelfAdjoint.all β))
    (fun i j ↦ mul_nonneg hβ (weightedCooccurrenceMatrix_nonneg H cat hf0 hf_nn hf_diff i j))
    (fun x i _ ↦ partitionedInfectionRate_le_linear H cat hβ hconc hf0 hf_diff x i)
    hΛ hbdd (isInitialDist_bernoulliProductDist hi₀) hi₀.1 (bernoulliProductDist_marginal i₀) ht
  rwa [largestEigenvalue_smul_nonneg (weightedCooccurrenceMatrix_isHermitian H cat f) hβ] at h
/-- Under `λ(∑_k f_k'(0) W^{(k)}) β / δ < 1`, partitioned hypergraph infection vanishes. -/
theorem generalized_exponential_decay_concave_tendsto
    (hsub : largestEigenvalue (weightedCooccurrenceMatrix_isHermitian H cat f) * β / δ < 1) :
    Tendsto (fun t ↦ (sisMeasure (bernoulliProductDist i₀) Λ).real
      {p | 0 < infectedCount (sisProcess (partitionedSisGenerator H cat β δ f) Λ t p)})
      atTop (𝓝 0) :=
  tendsto_zero_of_exp_bound (fun _ ↦ measureReal_nonneg) (by linarith [(div_lt_one hδ).mp hsub])
    fun _ ht ↦ generalized_exponential_decay_concave H cat hβ hδ hconc hf0 hf_nn hf_diff
      hi₀ hΛ hbdd ht
/-- Partitioned expected extinction time bound when `λ(∑_k f_k'(0) W^{(k)}) β / δ < 1`. -/
theorem generalized_expected_extinctionTime_le_concave
    (hsub : largestEigenvalue (weightedCooccurrenceMatrix_isHermitian H cat f) * β / δ < 1) :
    (∫⁻ p, extinctionTime (partitionedSisGenerator H cat β δ f) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ) ≠ ⊤ ∧
    (∫⁻ p, extinctionTime (partitionedSisGenerator H cat β δ f) Λ p
        ∂sisMeasure (bernoulliProductDist i₀) Λ).toReal ≤
      (Real.log (Fintype.card V : ℝ) + 1) /
        (δ - β * largestEigenvalue (weightedCooccurrenceMatrix_isHermitian H cat f)) := by
  have h := expected_extinctionTime_le_of_linear_majorant
    (partitionedInfectionRate_nonneg H cat hβ hf_nn) hδ
    ((weightedCooccurrenceMatrix_isHermitian H cat f).smul (IsSelfAdjoint.all β))
    (fun i j ↦ mul_nonneg hβ (weightedCooccurrenceMatrix_nonneg H cat hf0 hf_nn hf_diff i j))
    (fun x i _ ↦ partitionedInfectionRate_le_linear H cat hβ hconc hf0 hf_diff x i)
    hΛ hbdd (isInitialDist_bernoulliProductDist hi₀)
    (partitionedInfectionRate_zeroState H cat β hf0)
    (by rw [largestEigenvalue_smul_nonneg (weightedCooccurrenceMatrix_isHermitian H cat f) hβ]
        linarith [(div_lt_one hδ).mp hsub])
  rw [largestEigenvalue_smul_nonneg (weightedCooccurrenceMatrix_isHermitian H cat f) hβ] at h
  rw [partitionedSisGenerator_def]
  exact h
end ConcavePartitioned
end Section8_1
end Papers.arxiv_2103_07319
