module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aravind Gollakota, Daniel Liang, "On the
   Hardness of PAC-learning Stabilizer States with Noise", arXiv:2102.05174,
   https://arxiv.org/abs/2102.05174, DOI: https://doi.org/10.22331/q-2022-02-02-640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.MachineLearning.StatisticalQuery.Basic
public import CslibFrontier.Probability.Product
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Languages.Probabilistic.QueriesWith
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for PAC and SQ Learning of Quantum States

This module sets up the foundational definitions for arXiv:2102.05174
(*On the Hardness of PAC-learning Stabilizer States with Noise*, Section 2):

* `QuantumState n` and `TwoOutcomePOVM n`: `n`-qubit density matrices and two-outcome POVMs,
  reusing `Cslib.Quantum.IsDensityMatrix` and `Cslib.Quantum.POVM`.
* `maximallyMixed n`: the `n`-qubit maximally mixed state `I / 2^n`.
* `quantumPConcept`: the conditional mean function `f_ρ(E) = 2 Tr(E ρ) - 1 ∈ [-1, 1]`.
* Finite-distribution (`PMF`) and general-measure (`Measure`) probabilistic-concept (p-concept)
  statistical query (SQ) and PAC learning models (Definitions 2.1 and 2.2), interoperating with
  `Cslib.MachineLearning.StatisticalQuery.Query` and `OracleComp`.
* `avgCorr` and `sda`: average un-normalized correlation `ρ_D(C)` and statistical dimension on
  average `SDA_D(C, γ)` (Definition 2.3).
-/

public section

namespace Papers.arxiv_2102_05174

open Matrix Finset MeasureTheory
open Cslib Cslib.Quantum Cslib.MachineLearning.StatisticalQuery Cslib.Probability
open scoped ENNReal BigOperators ComplexOrder

/-! ### `n`-qubit states and two-outcome measurements -/

/-- An `n`-qubit quantum mixed state: a `2^n × 2^n` density matrix indexed by `Fin n → Bool`. -/
abbrev QuantumState (n : ℕ) : Type :=
  { ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ // IsDensityMatrix ρ }

/-- A two-outcome `n`-qubit POVM `{E, I - E}`, where `false` corresponds to the accepting outcome
`+1` (effect `E`) and `true` corresponds to the rejecting outcome `-1` (effect `I - E`). -/
abbrev TwoOutcomePOVM (n : ℕ) : Type :=
  POVM Bool (Fin n → Bool)

/-- The `n`-qubit maximally mixed state `I / 2^n`. -/
noncomputable def maximallyMixedMatrix (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

theorem maximallyMixedMatrix_eq (n : ℕ) :
    maximallyMixedMatrix n = ((2 : ℂ) ^ n)⁻¹ • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rfl

/-- The maximally mixed matrix `I / 2^n` is a valid density matrix. -/
theorem isDensityMatrix_maximallyMixedMatrix (n : ℕ) :
    IsDensityMatrix (maximallyMixedMatrix n) := by
  refine ⟨?_, ?_⟩
  · have hnnR : (0 : ℝ) ≤ ((2 : ℝ) ^ n)⁻¹ := by positivity
    have hnn : (0 : ℂ) ≤ ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) :=
      Complex.nonneg_iff.mpr ⟨hnnR, rfl⟩
    have hcast : ((((2 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by push_cast; rfl
    rw [hcast] at hnn
    exact Matrix.PosSemidef.one.smul hnn
  · simp [maximallyMixedMatrix, Matrix.trace_smul, Matrix.trace_one, Fintype.card_bool,
      Fintype.card_fin]

/-- The `n`-qubit maximally mixed state as a `QuantumState n`. -/
noncomputable def maximallyMixed (n : ℕ) : QuantumState n :=
  ⟨maximallyMixedMatrix n, isDensityMatrix_maximallyMixedMatrix n⟩

/-- The conditional mean function (p-concept) `f_ρ(M) = 2 Tr(M.effect false · ρ) - 1` associated
with a matrix `ρ` and a two-outcome POVM `M`. -/
noncomputable def quantumPConcept {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (M : POVM Bool ι) : ℝ :=
  2 * M.densityProb ρ false - 1

theorem quantumPConcept_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (M : POVM Bool ι) :
    quantumPConcept ρ M = 2 * M.densityProb ρ false - 1 := by
  rfl

/-- `f_ρ(M)` equals the expectation `Re Tr(M.observable · ρ)` of the `±1` observable
`E_false - E_true` on any density matrix `ρ`. -/
theorem quantumPConcept_eq_observable_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (M : POVM Bool ι) :
    quantumPConcept ρ M = (M.observable * ρ).trace.re := by
  have hsum : M.densityProb ρ false + M.densityProb ρ true = 1 := by
    have h := M.sum_densityProb ρ
    rw [Fintype.sum_bool, hρ.trace_eq_one, Complex.one_re] at h
    linarith
  have hobs : (M.observable * ρ).trace.re = M.densityProb ρ false - M.densityProb ρ true := by
    simp [POVM.observable, POVM.densityProb, Matrix.sub_mul, Matrix.trace_sub]
  unfold quantumPConcept
  linarith

/-- For any density matrix `ρ` and two-outcome POVM `M`, the acceptance probability lies in
`[0, 1]`. -/
theorem densityProb_mem_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (M : POVM Bool ι) (b : Bool) :
    M.densityProb ρ b ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨M.densityProb_nonneg hρ.posSemidef b, ?_⟩
  have hsum : ∑ a : Bool, M.densityProb ρ a = 1 := by
    rw [M.sum_densityProb, hρ.trace_eq_one, Complex.one_re]
  calc M.densityProb ρ b ≤ ∑ a : Bool, M.densityProb ρ a :=
        Finset.single_le_sum (fun a _ => M.densityProb_nonneg hρ.posSemidef a) (Finset.mem_univ b)
    _ = 1 := hsum

/-- For any density matrix `ρ` and two-outcome POVM `M`, `|f_ρ(M)| ≤ 1`. -/
theorem abs_quantumPConcept_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (M : POVM Bool ι) :
    |quantumPConcept ρ M| ≤ 1 := by
  have h := densityProb_mem_Icc hρ M false
  rw [quantumPConcept, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- Convex combinations of density matrices act affinely on `quantumPConcept`. -/
theorem quantumPConcept_convex_comb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ℝ) (hab : a + b = 1) (ρ σ : Matrix ι ι ℂ) (M : POVM Bool ι) :
    quantumPConcept ((a : ℂ) • ρ + (b : ℂ) • σ) M =
      a * quantumPConcept ρ M + b * quantumPConcept σ M := by
  have hprob : M.densityProb ((a : ℂ) • ρ + (b : ℂ) • σ) false =
      a * M.densityProb ρ false + b * M.densityProb σ false := by
    rw [POVM.densityProb_add]
    have ha : (a : ℂ) • ρ = a • ρ := Complex.coe_smul a ρ
    have hb : (b : ℂ) • σ = b • σ := Complex.coe_smul b σ
    rw [ha, hb, POVM.densityProb_smul, POVM.densityProb_smul]
  simp only [quantumPConcept, hprob]
  linear_combination hab

/-- Difference of p-concepts for two matrices is twice the trace difference. -/
theorem quantumPConcept_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ σ : Matrix ι ι ℂ) (M : POVM Bool ι) :
    quantumPConcept ρ M - quantumPConcept σ M =
      2 * (M.densityProb ρ false - M.densityProb σ false) := by
  unfold quantumPConcept
  ring

/-! ### Probabilistic concepts (p-concepts) over finite distributions (`PMF`) -/

/-- A function `c : X → ℝ` is a valid p-concept if its conditional means lie in `[-1, 1]`. -/
@[expose] def IsPConcept {X : Type*} (c : X → ℝ) : Prop :=
  ∀ x, |c x| ≤ 1

/-- The conditional label distribution `Y ∼ c(x)` on `Bool`, where `false` encodes `+1`
(probability `(1 + c x) / 2`) and `true` encodes `-1` (probability `(1 - c x) / 2`). -/
noncomputable def pconceptLabelPMF (p : ℝ) (hp : |p| ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b : Bool => ENNReal.ofReal (if b then (1 - p) / 2 else (1 + p) / 2)) <| by
    have h1 : 0 ≤ (1 + p) / 2 := by linarith [(abs_le.mp hp).1]
    have h2 : 0 ≤ (1 - p) / 2 := by linarith [(abs_le.mp hp).2]
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add h2 h1]
    have : (1 - p) / 2 + (1 + p) / 2 = 1 := by ring
    rw [this, ENNReal.ofReal_one]

theorem pconceptLabelPMF_false (p : ℝ) (hp : |p| ≤ 1) :
    pconceptLabelPMF p hp false = ENNReal.ofReal ((1 + p) / 2) := by
  simp [pconceptLabelPMF]

theorem pconceptLabelPMF_true (p : ℝ) (hp : |p| ≤ 1) :
    pconceptLabelPMF p hp true = ENNReal.ofReal ((1 - p) / 2) := by
  simp [pconceptLabelPMF]

/-- The joint distribution `(x, Y)` with `x ∼ D` and `Y ∼ c(x)` for a p-concept `c`. -/
noncomputable def pconceptExamplePMF {X : Type*} (D : PMF X) (c : X → ℝ) (hc : IsPConcept c) :
    PMF (X × Bool) :=
  D.bind fun x => (pconceptLabelPMF (c x) (hc x)).map fun y => (x, y)

theorem pconceptExamplePMF_apply {X : Type*} (D : PMF X) (c : X → ℝ) (hc : IsPConcept c)
    (x : X) (b : Bool) :
    pconceptExamplePMF D c hc (x, b) = D x * pconceptLabelPMF (c x) (hc x) b := by
  classical
  rw [pconceptExamplePMF, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'
      simp [hb'.symm]
  · intro x' hx'
    have h0 : ((pconceptLabelPMF (c x') (hc x')).map fun y => (x', y)) (x, b) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro y
      simp [hx'.symm]
    rw [h0, mul_zero]

/-- On a two-outcome POVM `M` and density matrix `ρ`, `pconceptLabelPMF (quantumPConcept ρ M)`
equals `M.measureDensity ρ hρ`. -/
theorem pconceptLabelPMF_quantumPConcept {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (M : POVM Bool ι) :
    pconceptLabelPMF (quantumPConcept ρ M) (abs_quantumPConcept_le_one hρ M) =
      M.measureDensity ρ hρ := by
  ext b
  have hsum : M.densityProb ρ false + M.densityProb ρ true = 1 := by
    have h := M.sum_densityProb ρ
    rw [Fintype.sum_bool, hρ.trace_eq_one, Complex.one_re] at h
    linarith
  cases b
  · rw [pconceptLabelPMF_false, POVM.measureDensity_apply, quantumPConcept]
    congr 1; ring
  · rw [pconceptLabelPMF_true, POVM.measureDensity_apply, quantumPConcept]
    congr 1; linarith

/-- The conditional expectation `E_{Y ∼ p}[φ(x, Y)]` of a query `φ` at point `x` given conditional
mean `p ∈ [-1, 1]`. -/
noncomputable def queryCondExpect {X : Type} (φ : Query X) (x : X) (p : ℝ) : ℝ :=
  (φ x false + φ x true) / 2 + (φ x false - φ x true) / 2 * p

theorem queryCondExpect_eq {X : Type} (φ : Query X) (x : X) (p : ℝ) :
    queryCondExpect φ x p = (φ x false + φ x true) / 2 + (φ x false - φ x true) / 2 * p := by
  rfl

/-- The conditional expectation equals `(1 + p)/2 · φ(x, false) + (1 - p)/2 · φ(x, true)`. -/
theorem queryCondExpect_eq_weighted {X : Type} (φ : Query X) (x : X) (p : ℝ) :
    queryCondExpect φ x p =
      (1 + p) / 2 * φ x false + (1 - p) / 2 * φ x true := by
  unfold queryCondExpect
  ring

/-- For a Boolean concept `c : X → Bool`, `queryCondExpect φ x (signVal (c x)) = φ x (c x)`. -/
theorem queryCondExpect_signVal {X : Type} (φ : Query X) (x : X) (b : Bool) :
    queryCondExpect φ x (Cslib.BitString.signVal b) = φ x b := by
  cases b <;>
    simp [queryCondExpect, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true] <;>
    ring

/-- The query expectation `E_{x ∼ D, Y ∼ c(x)}[φ(x, Y)]` of a statistical query `φ` for a p-concept
`c` under a finite distribution `D : PMF X`. -/
noncomputable def pconceptExpect {X : Type} [Fintype X] (D : PMF X) (c : X → ℝ) (φ : Query X) :
    ℝ :=
  ∑ x, (D x).toReal * queryCondExpect φ x (c x)

theorem pconceptExpect_eq_sum {X : Type} [Fintype X] (D : PMF X) (c : X → ℝ) (φ : Query X) :
    pconceptExpect D c φ = ∑ x, (D x).toReal * queryCondExpect φ x (c x) := by
  rfl

/-- The p-concept query expectation equals the expectation of `φ` under `pconceptExamplePMF`. -/
theorem pconceptExpect_eq_sum_examplePMF {X : Type} [Fintype X] (D : PMF X) (c : X → ℝ)
    (hc : IsPConcept c) (φ : Query X) :
    pconceptExpect D c φ =
      ∑ p : X × Bool, (pconceptExamplePMF D c hc p).toReal * φ p.1 p.2 := by
  rw [Fintype.sum_prod_type]
  unfold pconceptExpect
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  simp only [pconceptExamplePMF_apply, pconceptLabelPMF_false, pconceptLabelPMF_true,
    ENNReal.toReal_mul]
  have h1 : 0 ≤ (1 + c x) / 2 := by linarith [(abs_le.mp (hc x)).1]
  have h2 : 0 ≤ (1 - c x) / 2 := by linarith [(abs_le.mp (hc x)).2]
  rw [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2, queryCondExpect_eq_weighted]
  ring

/-- On a Boolean concept `c : X → Bool` encoded as `signVal ∘ c`, `pconceptExpect` coincides with
`Cslib.MachineLearning.StatisticalQuery.expect`. -/
theorem pconceptExpect_signVal {X : Type} [Fintype X] (D : PMF X) (c : X → Bool) (φ : Query X) :
    pconceptExpect D (fun x => Cslib.BitString.signVal (c x)) φ =
      Cslib.MachineLearning.StatisticalQuery.expect D c φ := by
  simp only [pconceptExpect, Cslib.MachineLearning.StatisticalQuery.expect,
    queryCondExpect_signVal]

/-- The `L^2(D)` inner product `⟨f, g⟩_D = E_{x ∼ D}[f(x) g(x)]` over a finite distribution `D`. -/
noncomputable def pconceptInner {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) : ℝ :=
  ∑ x, (D x).toReal * (f x * g x)

theorem pconceptInner_eq_sum {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) :
    pconceptInner D f g = ∑ x, (D x).toReal * (f x * g x) := by
  rfl

theorem pconceptInner_smul_left {X : Type*} [Fintype X] (D : PMF X) (a : ℝ) (f g : X → ℝ) :
    pconceptInner D (fun x => a * f x) g = a * pconceptInner D f g := by
  simp only [pconceptInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- The `L^2(D)` squared norm `‖f‖_D^2 = ⟨f, f⟩_D`. -/
noncomputable def pconceptNormSq {X : Type*} [Fintype X] (D : PMF X) (f : X → ℝ) : ℝ :=
  pconceptInner D f f

theorem pconceptNormSq_eq_inner {X : Type*} [Fintype X] (D : PMF X) (f : X → ℝ) :
    pconceptNormSq D f = pconceptInner D f f := by
  rfl

theorem pconceptNormSq_eq_sum {X : Type*} [Fintype X] (D : PMF X) (f : X → ℝ) :
    pconceptNormSq D f = ∑ x, (D x).toReal * (f x * f x) := by
  rfl

theorem pconceptNormSq_smul {X : Type*} [Fintype X] (D : PMF X) (a : ℝ) (f : X → ℝ) :
    pconceptNormSq D (fun x => a * f x) = a ^ 2 * pconceptNormSq D f := by
  simp only [pconceptNormSq, pconceptInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

/-- The squared loss `E_{x ∼ D}[(f(x) - g(x))^2]` over a finite distribution `D`. -/
noncomputable def pconceptSqLoss {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) : ℝ :=
  pconceptNormSq D (fun x => f x - g x)

theorem pconceptSqLoss_eq_sum {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) :
    pconceptSqLoss D f g = ∑ x, (D x).toReal * ((f x - g x) * (f x - g x)) := by
  rfl

@[simp] theorem pconceptSqLoss_self {X : Type*} [Fintype X] (D : PMF X) (f : X → ℝ) :
    pconceptSqLoss D f f = 0 := by
  simp [pconceptSqLoss, pconceptNormSq, pconceptInner]

theorem pconceptSqLoss_zero_left {X : Type*} [Fintype X] (D : PMF X) (f : X → ℝ) :
    pconceptSqLoss D (fun _ => 0) f = pconceptNormSq D f := by
  simp [pconceptSqLoss, pconceptNormSq, pconceptInner]

theorem pconceptInner_comm {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) :
    pconceptInner D f g = pconceptInner D g f := by
  simp only [pconceptInner, mul_comm (f _)]

theorem pconceptNormSq_nonneg {X : Type*} [Fintype X] (D : PMF X) (f : X → ℝ) :
    0 ≤ pconceptNormSq D f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (mul_self_nonneg _)

theorem pconceptSqLoss_nonneg {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) :
    0 ≤ pconceptSqLoss D f g :=
  pconceptNormSq_nonneg D _

theorem pconceptSqLoss_comm {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) :
    pconceptSqLoss D f g = pconceptSqLoss D g f := by
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem pconceptSqLoss_expand {X : Type*} [Fintype X] (D : PMF X) (f g : X → ℝ) :
    pconceptSqLoss D f g =
      pconceptNormSq D f - 2 * pconceptInner D f g + pconceptNormSq D g := by
  simp only [pconceptSqLoss, pconceptNormSq, pconceptInner, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-! ### SQ and PAC learning definitions (Definitions 2.1 and 2.2) -/

/-- Valid SQ oracle answers within tolerance `τ` of `pconceptExpect D c φ`. -/
@[expose] def pconceptValid {X : Type} [Fintype X] (D : PMF X) (c : X → ℝ) (τ : ℝ)
    (φ : Query X) : Set ℝ :=
  { a | |a - pconceptExpect D c φ| ≤ τ }

theorem mem_pconceptValid_iff {X : Type} [Fintype X] {D : PMF X} {c : X → ℝ} {τ : ℝ}
    {φ : Query X} {a : ℝ} :
    a ∈ pconceptValid D c τ φ ↔ |a - pconceptExpect D c φ| ≤ τ :=
  Iff.rfl

/-- A deterministic statistical query learner on domain `X` outputting a hypothesis of type `H`. -/
abbrev SQAlgorithm (X H : Type) : Type :=
  OracleComp (spec X) H

/-- Running an SQ learner against a fixed (stateless) answer function. -/
@[expose] def runSQ {X H : Type} (A : SQAlgorithm X H) (answer : Query X → ℝ) : H :=
  OracleComp.interpret (m := Id) answer A

theorem runSQ_eq {X H : Type} (A : SQAlgorithm X H) (answer : Query X → ℝ) :
    runSQ A answer = OracleComp.interpret (m := Id) answer A :=
  rfl

/-- **SQ-learnability of a p-concept class** (adaptive oracle): for every target `c ∈ C` and every
adaptive oracle returning answers within `τ` of `pconceptExpect D c φ`, the output hypothesis
`h : H` achieves squared loss at most `ε` via the interpretation `eval : H → X → ℝ`. -/
@[expose] def PConceptSQLearns {X H : Type} [Fintype X] (A : SQAlgorithm X H) (eval : H → X → ℝ)
    (D : PMF X) (C : Set (X → ℝ)) (τ ε : ℝ) : Prop :=
  ∀ c ∈ C, ∀ h ∈ OracleComp.supportWith (pconceptValid D c τ) A,
    pconceptSqLoss D (eval h) c ≤ ε

/-- **Stateless SQ-learnability of a p-concept class**: weaker than `PConceptSQLearns` (only tests
fixed answer functions within `τ`), so lower bounds for `PConceptSQLearnsStateless` immediately
apply to `PConceptSQLearns`. -/
@[expose] def PConceptSQLearnsStateless {X H : Type} [Fintype X] (A : SQAlgorithm X H)
    (eval : H → X → ℝ) (D : PMF X) (C : Set (X → ℝ)) (τ ε : ℝ) : Prop :=
  ∀ c ∈ C, ∀ answer : Query X → ℝ, (∀ φ, |answer φ - pconceptExpect D c φ| ≤ τ) →
    pconceptSqLoss D (eval (runSQ A answer)) c ≤ ε

theorem PConceptSQLearns.stateless {X H : Type} [Fintype X] {A : SQAlgorithm X H}
    {eval : H → X → ℝ} {D : PMF X} {C : Set (X → ℝ)} {τ ε : ℝ}
    (h : PConceptSQLearns A eval D C τ ε) :
    PConceptSQLearnsStateless A eval D C τ ε :=
  fun c hc _ hanswer => h c hc _ (OracleComp.interpret_id_mem_supportWith hanswer A)

theorem PConceptSQLearns.mono {X H : Type} [Fintype X] {A : SQAlgorithm X H}
    {eval : H → X → ℝ} {D : PMF X} {C C' : Set (X → ℝ)} {τ τ' ε ε' : ℝ}
    (h : PConceptSQLearns A eval D C τ ε) (hC : C' ⊆ C) (hτ : τ' ≤ τ) (hε : ε ≤ ε') :
    PConceptSQLearns A eval D C' τ' ε' := by
  intro c hc g hg
  have hsub : ∀ φ, pconceptValid D c τ' φ ⊆ pconceptValid D c τ φ :=
    fun _ _ ha => le_trans ha hτ
  exact (h c (hC hc) g (OracleComp.supportWith_mono hsub A hg)).trans hε

theorem PConceptSQLearnsStateless.mono {X H : Type} [Fintype X] {A : SQAlgorithm X H}
    {eval : H → X → ℝ} {D : PMF X} {C C' : Set (X → ℝ)} {τ τ' ε ε' : ℝ}
    (h : PConceptSQLearnsStateless A eval D C τ ε) (hC : C' ⊆ C) (hτ : τ' ≤ τ) (hε : ε ≤ ε') :
    PConceptSQLearnsStateless A eval D C' τ' ε' :=
  fun c hc ans hans => (h c (hC hc) ans fun φ => (hans φ).trans hτ).trans hε

/-- **Definition 2.2 (SQ-learnability of quantum states, finite measurement distribution)**:
a class `F` of `n`-qubit states is SQ-learnable under a distribution `D` over a finite measurement
index `E` (`meas : E → TwoOutcomePOVM n`) using `A : SQAlgorithm E (QuantumState n)` with
tolerance `τ` and squared loss `ε`. -/
@[expose] def QuantumSQLearns {n : ℕ} {E : Type} [Fintype E] (meas : E → TwoOutcomePOVM n)
    (A : SQAlgorithm E (QuantumState n)) (D : PMF E) (F : Set (QuantumState n)) (τ ε : ℝ) :
    Prop :=
  PConceptSQLearns A (fun σ e => quantumPConcept σ.val (meas e)) D
    ((fun ρ : QuantumState n => fun e => quantumPConcept ρ.val (meas e)) '' F) τ ε

/-- Stateless version of `QuantumSQLearns`. -/
@[expose] def QuantumSQLearnsStateless {n : ℕ} {E : Type} [Fintype E] (meas : E → TwoOutcomePOVM n)
    (A : SQAlgorithm E (QuantumState n)) (D : PMF E) (F : Set (QuantumState n)) (τ ε : ℝ) :
    Prop :=
  PConceptSQLearnsStateless A (fun σ e => quantumPConcept σ.val (meas e)) D
    ((fun ρ : QuantumState n => fun e => quantumPConcept ρ.val (meas e)) '' F) τ ε

theorem QuantumSQLearns.stateless {n : ℕ} {E : Type} [Fintype E] {meas : E → TwoOutcomePOVM n}
    {A : SQAlgorithm E (QuantumState n)} {D : PMF E} {F : Set (QuantumState n)} {τ ε : ℝ}
    (h : QuantumSQLearns meas A D F τ ε) :
    QuantumSQLearnsStateless meas A D F τ ε :=
  PConceptSQLearns.stateless h

/-- **Definition 2.1 (PAC-learnability of quantum states, randomized learner)**:
a randomized learner `L : (Fin m → E × Bool) → PMF (QuantumState n)` learns `F` under `D` from `m`
measurement-outcome examples up to squared loss `ε` with failure probability at most `δ`. -/
@[expose] def QuantumPACLearns {n m : ℕ} {E : Type} [Fintype E] (meas : E → TwoOutcomePOVM n)
    (L : (Fin m → E × Bool) → PMF (QuantumState n)) (D : PMF E) (F : Set (QuantumState n))
    (ε : ℝ) (δ : ℝ≥0∞) : Prop :=
  ∀ ρ ∈ F,
    let exPMF := pconceptExamplePMF D (fun e => quantumPConcept ρ.val (meas e))
      (fun e => abs_quantumPConcept_le_one ρ.prop (meas e))
    ((PMF.pi fun _ : Fin m => exPMF).bind L).toOuterMeasure
      { σ | ε < pconceptSqLoss D (fun e => quantumPConcept σ.val (meas e))
          (fun e => quantumPConcept ρ.val (meas e)) } ≤ δ

/-! ### Statistical dimension on average (Definition 2.3) -/

/-- **Average (un-normalized) correlation** (Definition 2.3):
`ρ_D(C) = (1 / |C|^2) ∑_{c, c' ∈ C} |⟨c, c'⟩_D|`. -/
noncomputable def avgCorr {X : Type*} [Fintype X] (D : PMF X) (C : Finset (X → ℝ)) : ℝ :=
  (∑ c ∈ C, ∑ c' ∈ C, |pconceptInner D c c'|) / (C.card : ℝ) ^ 2

theorem avgCorr_eq_sum_div {X : Type*} [Fintype X] (D : PMF X) (C : Finset (X → ℝ)) :
    avgCorr D C = (∑ c ∈ C, ∑ c' ∈ C, |pconceptInner D c c'|) / (C.card : ℝ) ^ 2 := by
  rfl

@[simp] theorem avgCorr_empty {X : Type*} [Fintype X] (D : PMF X) :
    avgCorr D (∅ : Finset (X → ℝ)) = 0 := by
  simp [avgCorr]

theorem avgCorr_nonneg {X : Type*} [Fintype X] (D : PMF X) (C : Finset (X → ℝ)) :
    0 ≤ avgCorr D C :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (sq_nonneg _)

/-- **Statistical dimension on average** `SDA_D(C, γ)` (Definition 2.3):
the largest natural number `d ≤ |C|` such that every nonempty subset `C' ⊆ C` with
`|C'| ≥ |C| / d` (equivalently `|C| ≤ d · |C'|`) satisfies `ρ_D(C') ≤ γ`. -/
noncomputable def sda {X : Type*} [Fintype X] (D : PMF X) (C : Finset (X → ℝ)) (γ : ℝ) : ℕ :=
  sSup { d : ℕ | d ≤ C.card ∧
    ∀ C' ⊆ C, (C.card : ℝ) ≤ (d : ℝ) * C'.card → C'.Nonempty → avgCorr D C' ≤ γ }

private theorem sda_set_bddAbove {X : Type*} [Fintype X] (D : PMF X) (C : Finset (X → ℝ))
    (γ : ℝ) :
    BddAbove { d : ℕ | d ≤ C.card ∧
      ∀ C' ⊆ C, (C.card : ℝ) ≤ (d : ℝ) * C'.card → C'.Nonempty → avgCorr D C' ≤ γ } :=
  ⟨C.card, fun _ hd => hd.1⟩

private theorem sda_set_nonempty {X : Type*} [Fintype X] (D : PMF X) (C : Finset (X → ℝ))
    (γ : ℝ) :
    { d : ℕ | d ≤ C.card ∧
      ∀ C' ⊆ C, (C.card : ℝ) ≤ (d : ℝ) * C'.card → C'.Nonempty → avgCorr D C' ≤ γ }.Nonempty := by
  refine ⟨0, Nat.zero_le _, fun C' hsub hle hne => ?_⟩
  have hpos : (0 : ℝ) < C.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (hne.mono hsub))
  simp only [Nat.cast_zero, zero_mul] at hle
  linarith

theorem sda_le_card {X : Type*} [Fintype X] (D : PMF X) (C : Finset (X → ℝ)) (γ : ℝ) :
    sda D C γ ≤ C.card :=
  csSup_le (sda_set_nonempty D C γ) (fun _ hd => hd.1)

theorem le_sda {X : Type*} [Fintype X] {D : PMF X} {C : Finset (X → ℝ)} {γ : ℝ} {d : ℕ}
    (hd : d ≤ C.card)
    (h : ∀ C' ⊆ C, (C.card : ℝ) ≤ (d : ℝ) * C'.card → C'.Nonempty → avgCorr D C' ≤ γ) :
    d ≤ sda D C γ :=
  le_csSup (sda_set_bddAbove D C γ) ⟨hd, h⟩

theorem sda_spec {X : Type*} [Fintype X] (D : PMF X) (C : Finset (X → ℝ)) (γ : ℝ) :
    ∀ C' ⊆ C, (C.card : ℝ) ≤ (sda D C γ : ℝ) * C'.card → C'.Nonempty → avgCorr D C' ≤ γ :=
  (Nat.sSup_mem (sda_set_nonempty D C γ) (sda_set_bddAbove D C γ)).2

theorem sda_mono {X : Type*} [Fintype X] (D : PMF X) (C : Finset (X → ℝ)) {γ₁ γ₂ : ℝ}
    (hγ : γ₁ ≤ γ₂) :
    sda D C γ₁ ≤ sda D C γ₂ :=
  le_sda (sda_le_card D C γ₁) fun C' hsub hcard hne =>
    (sda_spec D C γ₁ C' hsub hcard hne).trans hγ

/-! ### General probability-measure SQ framework (for continuous measurement distributions) -/

/-- Query expectation under an arbitrary probability measure `μ` on `X`. -/
noncomputable def measurePConceptExpect {X : Type} [MeasurableSpace X] (μ : Measure X)
    (c : X → ℝ) (φ : Query X) : ℝ :=
  ∫ x, queryCondExpect φ x (c x) ∂μ

theorem measurePConceptExpect_eq_integral {X : Type} [MeasurableSpace X] (μ : Measure X)
    (c : X → ℝ) (φ : Query X) :
    measurePConceptExpect μ c φ = ∫ x, queryCondExpect φ x (c x) ∂μ := by
  rfl

/-- Squared loss under an arbitrary probability measure `μ` on `X`. -/
noncomputable def measureSqLoss {X : Type} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ) : ℝ :=
  ∫ x, (f x - g x) ^ 2 ∂μ

theorem measureSqLoss_eq_integral {X : Type} [MeasurableSpace X] (μ : Measure X) (f g : X → ℝ) :
    measureSqLoss μ f g = ∫ x, (f x - g x) ^ 2 ∂μ := by
  rfl

/-- Valid SQ oracle answers within tolerance `τ` under a general probability measure `μ`. -/
@[expose] def measurePConceptValid {X : Type} [MeasurableSpace X] (μ : Measure X) (c : X → ℝ)
    (τ : ℝ) (φ : Query X) : Set ℝ :=
  { a | |a - measurePConceptExpect μ c φ| ≤ τ }

theorem mem_measurePConceptValid_iff {X : Type} [MeasurableSpace X] {μ : Measure X} {c : X → ℝ}
    {τ : ℝ} {φ : Query X} {a : ℝ} :
    a ∈ measurePConceptValid μ c τ φ ↔ |a - measurePConceptExpect μ c φ| ≤ τ :=
  Iff.rfl

/-- Measure-level SQ-learnability of a p-concept class (adaptive oracle). -/
@[expose] def MeasurePConceptSQLearns {X H : Type} [MeasurableSpace X] (A : SQAlgorithm X H)
    (eval : H → X → ℝ) (μ : Measure X) (C : Set (X → ℝ)) (τ ε : ℝ) : Prop :=
  ∀ c ∈ C, ∀ h ∈ OracleComp.supportWith (measurePConceptValid μ c τ) A,
    measureSqLoss μ (eval h) c ≤ ε

/-- Measure-level stateless SQ-learnability of a p-concept class. -/
@[expose] def MeasurePConceptSQLearnsStateless {X H : Type} [MeasurableSpace X]
    (A : SQAlgorithm X H) (eval : H → X → ℝ) (μ : Measure X) (C : Set (X → ℝ)) (τ ε : ℝ) :
    Prop :=
  ∀ c ∈ C, ∀ answer : Query X → ℝ, (∀ φ, |answer φ - measurePConceptExpect μ c φ| ≤ τ) →
    measureSqLoss μ (eval (runSQ A answer)) c ≤ ε

theorem MeasurePConceptSQLearns.stateless {X H : Type} [MeasurableSpace X] {A : SQAlgorithm X H}
    {eval : H → X → ℝ} {μ : Measure X} {C : Set (X → ℝ)} {τ ε : ℝ}
    (h : MeasurePConceptSQLearns A eval μ C τ ε) :
    MeasurePConceptSQLearnsStateless A eval μ C τ ε :=
  fun c hc _ hanswer => h c hc _ (OracleComp.interpret_id_mem_supportWith hanswer A)

/-- Measure-level SQ-learnability of quantum states under a general probability measure `μ` over
measurements `meas : E → TwoOutcomePOVM n`. -/
@[expose] def MeasureQuantumSQLearns {n : ℕ} {E : Type} [MeasurableSpace E]
    (meas : E → TwoOutcomePOVM n) (A : SQAlgorithm E (QuantumState n)) (μ : Measure E)
    (F : Set (QuantumState n)) (τ ε : ℝ) : Prop :=
  MeasurePConceptSQLearns A (fun σ e => quantumPConcept σ.val (meas e)) μ
    ((fun ρ : QuantumState n => fun e => quantumPConcept ρ.val (meas e)) '' F) τ ε

/-- Stateless version of `MeasureQuantumSQLearns`. -/
@[expose] def MeasureQuantumSQLearnsStateless {n : ℕ} {E : Type} [MeasurableSpace E]
    (meas : E → TwoOutcomePOVM n) (A : SQAlgorithm E (QuantumState n)) (μ : Measure E)
    (F : Set (QuantumState n)) (τ ε : ℝ) : Prop :=
  MeasurePConceptSQLearnsStateless A (fun σ e => quantumPConcept σ.val (meas e)) μ
    ((fun ρ : QuantumState n => fun e => quantumPConcept ρ.val (meas e)) '' F) τ ε

/-- Bridge: on a finite type with discrete measurable space, `measurePConceptExpect D.toMeasure`
coincides with `pconceptExpect D`. -/
theorem measurePConceptExpect_toMeasure {X : Type} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (D : PMF X) (c : X → ℝ) (φ : Query X) :
    measurePConceptExpect D.toMeasure c φ = pconceptExpect D c φ := by
  unfold measurePConceptExpect pconceptExpect
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), smul_eq_mul]

/-- Bridge: on a finite type with discrete measurable space, `measureSqLoss D.toMeasure` coincides
with `pconceptSqLoss D`. -/
theorem measureSqLoss_toMeasure {X : Type} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (D : PMF X) (f g : X → ℝ) :
    measureSqLoss D.toMeasure f g = pconceptSqLoss D f g := by
  unfold measureSqLoss pconceptSqLoss pconceptNormSq pconceptInner
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x), smul_eq_mul, sq]

end Papers.arxiv_2102_05174
