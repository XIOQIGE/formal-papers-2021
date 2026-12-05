module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudesh K. Agrawal, John J. Hasenbein,
   "Detecting Viruses in Contact Networks with Unreliable Detectors", arXiv:2106.07788,
   https://arxiv.org/abs/2106.07788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Probability.MarkovChain.BlockChernoff
public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Process.HittingTime
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Virus Spread Dynamics, Virtual Detection, and Detection-Time Objectives

This module builds the foundational definitions and objective representations for stochastic virus
detection in contact networks with false-negative detector errors (`arXiv:2106.07788`, Sections 3
and 4):

1. **Submodularity and supermodularity**: incremental diminishing-returns characterization of
   `TauCeti.IsSubmodular` on `Finset V → ℝ` and the companion theory `IsSupermodular` (`-f`
   submodular).
2. **Concrete finite-graph spread processes**:
   * **TN11C** (transiting simple random walk with independent per-visit virtual-detection coins):
     `tn11cPathLaw`, `tn11cPrefixSet`, `visitCoinLaw`, `tn11cJointLaw`, `tn11cInfected`,
     `tn11cVirtDetect`.
   * **RA1PC** (replicating single-neighbor percolation with independent per-node coins):
     `ra1pcStepPMF`, `ra1pcKernel`, `ra1pcPathLaw`, `ra1pcPathLaw_ae_mono`, `nodeCoinLaw`,
     `ra1pcJointLaw`.
   * **RAEPC** (replicating all-neighbor percolation with independent per-node coins):
     `raepcStepPMF`, `raepcKernel`, `raepcPathLaw`, `raepcPathLaw_ae_mono`, `raepcJointLaw`.
3. **Virtual detection, hitting times, and MPT/MET objectives**: `detectedAt`,
   `successfulDetectionAt`, `activeDetected`, `virtuallyDetectedBy`, `hittingTime`,
   `firstDetectionTime`, `mptFnObj`, `mptObj`, `mptFnOptVal`, `metFnExtObj`, `metFnObj`,
   `metObj`, and the layer-cake integral representation `metFnObj_eq_integral_Ioi`.

## Main declarations

* `isSubmodular_iff_insert_sub_le`, `IsSupermodular`, `isSupermodular_def`,
  `isSupermodular_iff`, `isSupermodular_iff_lattice`, `isSupermodular_iff_insert_sub_le`,
  `IsSupermodular.marginalReturn_le_of_subset`.
* `tn11cPathLaw`, `visitCoinLaw`, `tn11cJointLaw`, `tn11cInfected`, `tn11cVirtDetect`.
* `ra1pcStepPMF`, `ra1pcKernel`, `ra1pcPathLaw`, `ra1pcPathLaw_ae_mono`, `ra1pcJointLaw`.
* `raepcStepPMF`, `raepcKernel`, `raepcPathLaw`, `raepcPathLaw_ae_mono`, `raepcJointLaw`.
* `detectedAt`, `successfulDetectionAt`, `virtuallyDetectedBy`, `hittingTime`,
  `firstDetectionTime`, `mptFnObj`, `mptObj`, `mptFnOptVal`, `metFnExtObj`, `metFnObj`,
  `metFnObj_eq_integral_Ioi`.

## Source correspondence

Formalizes `falsenegative.tex` Sections 3 and 4:
* Section 3.1 (Definitions 1--2): `isSubmodular_iff_insert_sub_le`, `IsSupermodular`.
* Section 3.1 (Table 1) and Section 4 (simulation models): `tn11cJointLaw`,
  `ra1pcJointLaw`, `raepcJointLaw`.
* Section 3.2 (Equations (1), (3), (5), (6) and Definitions 3--4): `detectedAt`,
  `successfulDetectionAt`, `hittingTime`, `firstDetectionTime`, `mptObj`, `mptFnObj`, `metFnObj`,
  `metFnObj_eq_integral_Ioi`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2106_07788

/-! ### 1. Submodular and supermodular set functions -/

section SubmodularSupermodular

variable {V : Type*} [DecidableEq V]

/-- Incremental diminishing-returns characterization of `TauCeti.IsSubmodular` on `Finset V → ℝ`:
`f` is submodular if and only if adding an element `j ∉ S₂` to a larger set `S₂ ⊇ S₁` yields no
more marginal value than adding `j` to `S₁`. -/
theorem isSubmodular_iff_insert_sub_le (f : Finset V → ℝ) :
    TauCeti.IsSubmodular f ↔
      ∀ S₁ S₂ : Finset V, ∀ j : V,
        S₁ ⊆ S₂ → j ∉ S₂ → f (insert j S₂) - f S₂ ≤ f (insert j S₁) - f S₁ := by
  rw [isSubmodular_iff_marginalReturn_antitone]
  constructor
  · intro h S₁ S₂ j hS hj
    simpa only [marginalReturn_def] using h hS hj
  · intro h S₁ S₂ hS j hj
    simpa only [marginalReturn_def] using h S₁ S₂ j hS hj

/-- A set function `f : Finset V → ℝ` is supermodular if `-f` is submodular. -/
def IsSupermodular (f : Finset V → ℝ) : Prop :=
  TauCeti.IsSubmodular (-f)

/-- Definitional equality for `IsSupermodular`. -/
theorem isSupermodular_def (f : Finset V → ℝ) :
    IsSupermodular f = TauCeti.IsSubmodular (-f) := rfl

/-- Characterization of `IsSupermodular f` as submodularity of `-f`. -/
@[simp, grind =]
theorem isSupermodular_iff (f : Finset V → ℝ) :
    IsSupermodular f ↔ TauCeti.IsSubmodular (-f) := Iff.rfl

/-- Negation equivalence between supermodularity and submodularity. -/
theorem isSupermodular_neg_iff (f : Finset V → ℝ) :
    IsSupermodular (-f) ↔ TauCeti.IsSubmodular f := by
  simp [isSupermodular_iff]

/-- Extract the supermodular lattice inequality `f S + f T ≤ f (S ∪ T) + f (S ∩ T)`. -/
theorem IsSupermodular.apply {f : Finset V → ℝ} (hf : IsSupermodular f) (S T : Finset V) :
    f S + f T ≤ f (S ∪ T) + f (S ∩ T) := by
  have h := TauCeti.IsSubmodular.apply hf S T
  simp only [Pi.neg_apply] at h
  linarith

/-- Lattice characterization of supermodularity on `Finset V → ℝ`. -/
theorem isSupermodular_iff_lattice (f : Finset V → ℝ) :
    IsSupermodular f ↔ ∀ S T : Finset V, f S + f T ≤ f (S ∪ T) + f (S ∩ T) := by
  refine ⟨fun hf ↦ hf.apply, fun h ↦ ?_⟩
  rw [isSupermodular_iff, TauCeti.isSubmodular_def]
  intro S T
  simp only [Pi.neg_apply]
  linarith [h S T]

/-- Increasing marginal returns for a supermodular function: if `S₁ ⊆ S₂` and `j ∉ S₂`, then
`f (insert j S₁) - f S₁ ≤ f (insert j S₂) - f S₂`. -/
theorem IsSupermodular.marginalReturn_le_of_subset {f : Finset V → ℝ} (hf : IsSupermodular f)
    {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) {j : V} (hj : j ∉ S₂) :
    f (insert j S₁) - f S₁ ≤ f (insert j S₂) - f S₂ := by
  have h := (isSubmodular_iff_insert_sub_le (-f)).mp hf S₁ S₂ j hS hj
  simp only [Pi.neg_apply] at h
  linarith

/-- Incremental characterization of `IsSupermodular` on `Finset V → ℝ`: a set function is
supermodular if and only if its marginal increments are monotone with respect to inclusion. -/
theorem isSupermodular_iff_insert_sub_le (f : Finset V → ℝ) :
    IsSupermodular f ↔
      ∀ S₁ S₂ : Finset V, ∀ j : V,
        S₁ ⊆ S₂ → j ∉ S₂ → f (insert j S₁) - f S₁ ≤ f (insert j S₂) - f S₂ := by
  rw [isSupermodular_iff, isSubmodular_iff_insert_sub_le]
  constructor
  · intro h S₁ S₂ j hS hj
    have h1 := h S₁ S₂ j hS hj
    simp only [Pi.neg_apply] at h1
    linarith
  · intro h S₁ S₂ j hS hj
    simp only [Pi.neg_apply]
    linarith [h S₁ S₂ j hS hj]

/-- Pointwise sum of two supermodular functions is supermodular. -/
theorem IsSupermodular.add {f g : Finset V → ℝ} (hf : IsSupermodular f)
    (hg : IsSupermodular g) : IsSupermodular (fun S ↦ f S + g S) := by
  rw [isSupermodular_iff_lattice]
  intro S T
  linarith [hf.apply S T, hg.apply S T]

/-- Nonnegative scalar multiplication preserves supermodularity. -/
theorem IsSupermodular.smul {f : Finset V → ℝ} (hf : IsSupermodular f) {c : ℝ} (hc : 0 ≤ c) :
    IsSupermodular (fun S ↦ c * f S) := by
  rw [isSupermodular_iff_lattice]
  intro S T
  nlinarith [hf.apply S T]

end SubmodularSupermodular

/-! ### 2. Concrete finite-graph spread dynamics: TN11C, RA1PC, and RAEPC -/

section SpreadDynamics

/-- Two-point real probability weights for a Bernoulli(`p`) trial on `Bool`. -/
def bernoulliWeights (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

/-- `bernoulliWeights p` is a probability distribution on `Bool` whenever `p ∈ [0, 1]`. -/
theorem isProbDist_bernoulliWeights {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsProbDist (bernoulliWeights p) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
  · cases b <;> simp [bernoulliWeights, hp0, sub_nonneg.mpr hp1]
  · simp [bernoulliWeights]

/-- Bernoulli(`p`) probability mass function on `Bool`, built via `IsProbDist.toPMF`. -/
noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  (isProbDist_bernoulliWeights hp0 hp1).toPMF

/-- Evaluation of `bernoulliPMF` at `true`. -/
@[simp]
theorem bernoulliPMF_true {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 true = ENNReal.ofReal p := rfl

/-- Evaluation of `bernoulliPMF` at `false`. -/
@[simp]
theorem bernoulliPMF_false {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := rfl

section CoinMeasures

variable {V : Type*}

/-- Per-visit independent virtual-detection coin law on `(ℕ × V → Bool)`: at each time `t` and
vertex `j`, a detector at `j` signals presence independently with probability `1 - r j`. -/
noncomputable def visitCoinLaw (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    Measure (ℕ × V → Bool) :=
  Measure.infinitePi fun q : ℕ × V ↦
    ProbabilityTheory.bernoulliMeasure true false
      ⟨1 - r q.2, by linarith [(hr q.2).2], by linarith [(hr q.2).1]⟩

/-- Definitional formula for `visitCoinLaw`. -/
theorem visitCoinLaw_def (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    visitCoinLaw r hr =
      Measure.infinitePi fun q : ℕ × V ↦
        ProbabilityTheory.bernoulliMeasure true false
          ⟨1 - r q.2, by linarith [(hr q.2).2], by linarith [(hr q.2).1]⟩ := rfl

/-- Cylinder probability under `visitCoinLaw` for all-false outcomes on a finite index set `I`. -/
theorem visitCoinLaw_pi_false (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1)
    (I : Finset (ℕ × V)) :
    visitCoinLaw r hr ((I : Set (ℕ × V)).pi fun _ ↦ ({false} : Set Bool)) =
      ∏ q ∈ I, ENNReal.ofReal (r q.2) := by
  rw [visitCoinLaw_def]
  erw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
    (MeasurableSet.singleton false) (by simp) rfl, ← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [unitInterval.coe_symm_eq]

/-- Cylinder probability under `visitCoinLaw` for all-true outcomes on a finite index set `I`. -/
theorem visitCoinLaw_pi_true (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1)
    (I : Finset (ℕ × V)) :
    visitCoinLaw r hr ((I : Set (ℕ × V)).pi fun _ ↦ ({true} : Set Bool)) =
      ∏ q ∈ I, ENNReal.ofReal (1 - r q.2) := by
  rw [visitCoinLaw_def]
  erw [Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
    (MeasurableSet.singleton true) rfl (by simp), ← ENNReal.ofReal_coe_nnreal]
  congr 1

/-- `visitCoinLaw r hr` is a probability measure. -/
instance instIsProbabilityMeasureVisitCoinLaw (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    IsProbabilityMeasure (visitCoinLaw r hr) := by
  unfold visitCoinLaw
  infer_instance

/-- Per-node independent virtual-detection coin law on `(V → Bool)`: each vertex `j` receives a
single independent Bernoulli(`1 - r j`) virtual-detection coin. -/
noncomputable def nodeCoinLaw (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    Measure (V → Bool) :=
  Measure.infinitePi fun j : V ↦
    ProbabilityTheory.bernoulliMeasure true false
      ⟨1 - r j, by linarith [(hr j).2], by linarith [(hr j).1]⟩

/-- `nodeCoinLaw r hr` is a probability measure. -/
instance instIsProbabilityMeasureNodeCoinLaw (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    IsProbabilityMeasure (nodeCoinLaw r hr) := by
  unfold nodeCoinLaw
  infer_instance

end CoinMeasures

section MarkovSupportHelper

private lemma markovChainLaw_ae_step_of_support {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) (q : α → PMF α)
    (R : α → α → Prop) (hsupp : ∀ a b, b ∈ (q a).support → R a b) :
    ∀ᵐ ω ∂(TauCeti.Probability.markovChainLaw ν (ProbabilityTheory.Kernel.ofPMF q)),
      ∀ t : ℕ, R (ω t) (ω (t + 1)) := by
  classical
  let P := TauCeti.Probability.markovChainLaw ν (ProbabilityTheory.Kernel.ofPMF q)
  have hsingle : ∀ t : ℕ, P {ω | ¬ R (ω t) (ω (t + 1))} = 0 := fun t ↦ by
    let A : Set (α × α) := {p | ¬ R p.1 p.2}
    have hA : MeasurableSet A := MeasurableSet.of_discrete
    have hmap : P.map (fun ω ↦ (ω t, ω (t + 1))) = (P.map fun ω ↦ ω t) ⊗ₘ
        ProbabilityTheory.Kernel.ofPMF q :=
      TauCeti.Probability.markovChainLaw_map_pair_succ ν (ProbabilityTheory.Kernel.ofPMF q) t
    have hmeas_pair : Measurable fun ω : ℕ → α ↦ (ω t, ω (t + 1)) :=
      (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
    rw [← Set.preimage_ofPred_eq (p := fun p : α × α ↦ ¬ R p.1 p.2)
        (f := fun ω : ℕ → α ↦ (ω t, ω (t + 1))),
      ← Measure.map_apply hmeas_pair hA, hmap, Measure.compProd_apply hA]
    refine (lintegral_eq_zero_iff (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA)).mpr
      (Filter.Eventually.of_forall fun a ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [ProbabilityTheory.Kernel.ofPMF_apply]
    have hpre : Prod.mk a ⁻¹' A = {b | ¬ R a b} := rfl
    rw [hpre, PMF.toMeasure_apply (q a) MeasurableSet.of_discrete]
    refine tsum_eq_zero_iff.mpr fun b ↦ ?_
    by_cases hR : R a b
    · simp [hR]
    · have hnb : b ∉ (q a).support := fun hs ↦ hR (hsupp a b hs)
      rw [PMF.mem_support_iff, not_not] at hnb
      simp [hnb]
  refine ae_all_iff.mpr fun t ↦ ?_
  rw [ae_iff]
  exact hsingle t

end MarkovSupportHelper

section TN11C

variable {V : Type*}

/-- Path law of the TN11C simple random walk virus spread process on a locally finite graph `G`
with positive vertex degrees and initial vertex distribution `w`. -/
noncomputable def tn11cPathLaw [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {w : V → ℝ} (hw : ProbabilityTheory.IsProbDist w) : Measure (ℕ → V) :=
  TauCeti.Probability.markovChainLaw hw.toPMF.toMeasure (G.srwKernel hdeg)

/-- Definitional formula for `tn11cPathLaw`. -/
theorem tn11cPathLaw_def [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {w : V → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    tn11cPathLaw G hdeg hw =
      TauCeti.Probability.markovChainLaw hw.toPMF.toMeasure (G.srwKernel hdeg) := rfl

/-- `tn11cPathLaw G hdeg hw` is a probability measure on path space `ℕ → V`. -/
instance instIsProbabilityMeasureTn11cPathLaw [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {w : V → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    IsProbabilityMeasure (tn11cPathLaw G hdeg hw) := by
  unfold tn11cPathLaw
  infer_instance

/-- Cumulative set of vertices visited by a TN11C virus trajectory `ω` up to time `t₀`. -/
def tn11cPrefixSet [DecidableEq V] (ω : ℕ → V) (t₀ : ℕ) : Finset V :=
  (Finset.range (t₀ + 1)).image ω

/-- Joint probability measure of the TN11C trajectory and independent per-visit virtual-detection
Bernoulli coins with false-negative probabilities `r : V → [0, 1)`. -/
noncomputable def tn11cJointLaw [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : SimpleGraph V) [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v)
    {w : V → ℝ} (hw : ProbabilityTheory.IsProbDist w)
    (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    Measure ((ℕ → V) × (ℕ × V → Bool)) :=
  (tn11cPathLaw G hdeg hw).prod (visitCoinLaw r hr)

/-- `tn11cJointLaw` is a probability measure. -/
instance instIsProbabilityMeasureTn11cJointLaw [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) {w : V → ℝ} (hw : ProbabilityTheory.IsProbDist w)
    (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    IsProbabilityMeasure (tn11cJointLaw G hdeg hw r hr) := by
  unfold tn11cJointLaw
  infer_instance

/-- Active infected set `{ω.1 t}` at time `t` under TN11C dynamics. -/
def tn11cInfected (ω : (ℕ → V) × (ℕ × V → Bool)) (t : ℕ) : Finset V :=
  {ω.1 t}

/-- Evaluation lemma for `tn11cInfected`. -/
@[simp, grind =]
theorem tn11cInfected_apply (ω : (ℕ → V) × (ℕ × V → Bool)) (t : ℕ) :
    tn11cInfected ω t = {ω.1 t} := rfl

/-- Per-visit virtual-detection indicator `ω.2 (t, j)` under TN11C dynamics. -/
def tn11cVirtDetect (ω : (ℕ → V) × (ℕ × V → Bool)) (t : ℕ) (j : V) : Bool :=
  ω.2 (t, j)

/-- Evaluation lemma for `tn11cVirtDetect`. -/
@[simp, grind =]
theorem tn11cVirtDetect_apply (ω : (ℕ → V) × (ℕ × V → Bool)) (t : ℕ) (j : V) :
    tn11cVirtDetect ω t j = ω.2 (t, j) := rfl

/-- Measurability of the event `j ∈ tn11cInfected ω t`. -/
theorem measurableSet_tn11cInfected [MeasurableSpace V] [MeasurableSingletonClass V]
    (t : ℕ) (j : V) :
    MeasurableSet {ω : (ℕ → V) × (ℕ × V → Bool) | j ∈ tn11cInfected ω t} := by
  have heq : {ω : (ℕ → V) × (ℕ × V → Bool) | j ∈ tn11cInfected ω t} =
      (fun ω : (ℕ → V) × (ℕ × V → Bool) ↦ ω.1 t) ⁻¹' {j} := by
    ext ω
    simp [tn11cInfected, eq_comm]
  rw [heq]
  exact (measurableSet_singleton j).preimage ((measurable_pi_apply t).comp measurable_fst)

/-- Measurability of the event `tn11cVirtDetect ω t j = true`. -/
theorem measurableSet_tn11cVirtDetect [MeasurableSpace V] (t : ℕ) (j : V) :
    MeasurableSet {ω : (ℕ → V) × (ℕ × V → Bool) | tn11cVirtDetect ω t j = true} :=
  (measurableSet_singleton true).preimage ((measurable_pi_apply (t, j)).comp measurable_snd)

end TN11C

section RA1PC

variable {V : Type*}

/-- Single-node transmission attempt PMF in the RA1PC model: if `u ∈ I`, `u` transmits with
probability `p` to a uniformly chosen neighbor in `G`; if `u ∉ I`, it produces `none`. -/
noncomputable def ra1pcNodeChoicePMF (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset V) (u : V) : PMF (Option V) :=
  let _ := Classical.propDecidable
  if u ∈ I then
    (bernoulliPMF p hp0 hp1).bind fun b ↦
      (G.srwPMF hdeg u).map fun v ↦ if b then some v else none
  else PMF.pure none

/-- One-step transition PMF on infected vertex sets `Finset V` under RA1PC dynamics. -/
noncomputable def ra1pcStepPMF [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset V) : PMF (Finset V) :=
  let _ := Classical.decEq V
  let _ := Fintype.ofFinite V
  (ProbabilityTheory.prodPMF (ra1pcNodeChoicePMF G hdeg p hp0 hp1 I)).map fun choice ↦
    I ∪ Finset.univ.biUnion fun u ↦ (choice u).toFinset

/-- Every infected set reachable in one RA1PC step contains the previous infected set `I`. -/
theorem ra1pcStepPMF_subset [Finite V] (G : SimpleGraph V) [G.LocallyFinite]
    (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {I I' : Finset V}
    (hI' : I' ∈ (ra1pcStepPMF G hdeg p hp0 hp1 I).support) : I ⊆ I' := by
  classical
  rw [ra1pcStepPMF, PMF.support_map] at hI'
  obtain ⟨choice, _, rfl⟩ := hI'
  exact Finset.subset_union_left

/-- Markov transition kernel on `Finset V` for RA1PC dynamics. -/
noncomputable def ra1pcKernel [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.Kernel (Finset V) (Finset V) :=
  let _ : Countable V := Finite.to_countable
  ProbabilityTheory.Kernel.ofPMF (ra1pcStepPMF G hdeg p hp0 hp1)

/-- `ra1pcKernel` is a Markov kernel. -/
instance instIsMarkovKernelRa1pcKernel [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsMarkovKernel (ra1pcKernel G hdeg p hp0 hp1) := by
  let _ : Countable V := Finite.to_countable
  unfold ra1pcKernel
  infer_instance

/-- Singleton initial infection distribution on `Finset V` induced by `w : V → ℝ`. -/
noncomputable def singletonInitPMF [Fintype V] {w : V → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    PMF (Finset V) :=
  hw.toPMF.map fun v ↦ ({v} : Finset V)

/-- Path law of the RA1PC Markov process on `ℕ → Finset V` with initial set distribution `ν₀`. -/
noncomputable def ra1pcPathLaw [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ν₀ : PMF (Finset V)) : Measure (ℕ → Finset V) :=
  TauCeti.Probability.markovChainLaw ν₀.toMeasure (ra1pcKernel G hdeg p hp0 hp1)

/-- `ra1pcPathLaw` is a probability measure. -/
instance instIsProbabilityMeasureRa1pcPathLaw [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ν₀ : PMF (Finset V)) :
    IsProbabilityMeasure (ra1pcPathLaw G hdeg p hp0 hp1 ν₀) := by
  unfold ra1pcPathLaw
  infer_instance

/-- Almost every RA1PC trajectory is nested (`ω t ⊆ ω (t + 1)` for all `t`). -/
theorem ra1pcPathLaw_ae_step_subset [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ν₀ : PMF (Finset V)) :
    ∀ᵐ ω ∂(ra1pcPathLaw G hdeg p hp0 hp1 ν₀), ∀ t : ℕ, ω t ⊆ ω (t + 1) := by
  have : Countable V := Finite.to_countable
  dsimp only [ra1pcPathLaw, ra1pcKernel]
  exact markovChainLaw_ae_step_of_support ν₀.toMeasure (ra1pcStepPMF G hdeg p hp0 hp1)
    (fun I I' ↦ I ⊆ I') fun _ _ ↦ ra1pcStepPMF_subset G hdeg p hp0 hp1

/-- Almost every RA1PC trajectory is monotone nondecreasing in `Finset V`. -/
theorem ra1pcPathLaw_ae_mono [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ν₀ : PMF (Finset V)) :
    ∀ᵐ ω ∂(ra1pcPathLaw G hdeg p hp0 hp1 ν₀), Monotone ω := by
  filter_upwards [ra1pcPathLaw_ae_step_subset G hdeg p hp0 hp1 ν₀] with ω hω
  exact monotone_nat_of_le_succ hω

/-- Joint probability measure of the RA1PC process and per-node independent Bernoulli(`1 - r j`)
virtual-detection coins. -/
noncomputable def ra1pcJointLaw [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ν₀ : PMF (Finset V)) (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    Measure ((ℕ → Finset V) × (V → Bool)) :=
  (ra1pcPathLaw G hdeg p hp0 hp1 ν₀).prod (nodeCoinLaw r hr)

/-- `ra1pcJointLaw` is a probability measure. -/
instance instIsProbabilityMeasureRa1pcJointLaw [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (hdeg : ∀ v, 0 < G.degree v) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ν₀ : PMF (Finset V)) (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    IsProbabilityMeasure (ra1pcJointLaw G hdeg p hp0 hp1 ν₀ r hr) := by
  unfold ra1pcJointLaw
  infer_instance

end RA1PC

section RAEPC

variable {V : Type*}

/-- Directed-edge transmission attempt PMF in the RAEPC model: for `e = (u, v)` with `u ∈ I`
and `G.Adj u v`, transmission succeeds with probability `p`; otherwise `false`. -/
noncomputable def raepcEdgeAttemptPMF (G : SimpleGraph V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset V) (e : V × V) : PMF Bool :=
  let _ := Classical.propDecidable
  if e.1 ∈ I ∧ G.Adj e.1 e.2 then bernoulliPMF p hp0 hp1 else PMF.pure false

/-- One-step transition PMF on infected vertex sets `Finset V` under RAEPC dynamics. -/
noncomputable def raepcStepPMF [Finite V] (G : SimpleGraph V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (I : Finset V) : PMF (Finset V) :=
  let _ := Classical.decEq V
  let _ := Classical.propDecidable
  let _ := Fintype.ofFinite V
  (ProbabilityTheory.prodPMF (raepcEdgeAttemptPMF G p hp0 hp1 I)).map fun attempt ↦
    I ∪ Finset.univ.filter fun v ↦
      ∃ u ∈ I, G.Adj u v ∧ attempt (u, v) = true

/-- Every infected set reachable in one RAEPC step contains the previous infected set `I`. -/
theorem raepcStepPMF_subset [Finite V] (G : SimpleGraph V) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {I I' : Finset V} (hI' : I' ∈ (raepcStepPMF G p hp0 hp1 I).support) : I ⊆ I' := by
  classical
  rw [raepcStepPMF, PMF.support_map] at hI'
  obtain ⟨attempt, _, rfl⟩ := hI'
  exact Finset.subset_union_left

/-- Markov transition kernel on `Finset V` for RAEPC dynamics. -/
noncomputable def raepcKernel [Finite V] (G : SimpleGraph V)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.Kernel (Finset V) (Finset V) :=
  let _ : Countable V := Finite.to_countable
  ProbabilityTheory.Kernel.ofPMF (raepcStepPMF G p hp0 hp1)

/-- `raepcKernel` is a Markov kernel. -/
instance instIsMarkovKernelRaepcKernel [Finite V] (G : SimpleGraph V)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ProbabilityTheory.IsMarkovKernel (raepcKernel G p hp0 hp1) := by
  let _ : Countable V := Finite.to_countable
  unfold raepcKernel
  infer_instance

/-- Path law of the RAEPC Markov process on `ℕ → Finset V` with initial set distribution `ν₀`. -/
noncomputable def raepcPathLaw [Finite V] (G : SimpleGraph V)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₀ : PMF (Finset V)) : Measure (ℕ → Finset V) :=
  TauCeti.Probability.markovChainLaw ν₀.toMeasure (raepcKernel G p hp0 hp1)

/-- `raepcPathLaw` is a probability measure. -/
instance instIsProbabilityMeasureRaepcPathLaw [Finite V] (G : SimpleGraph V)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₀ : PMF (Finset V)) :
    IsProbabilityMeasure (raepcPathLaw G p hp0 hp1 ν₀) := by
  unfold raepcPathLaw
  infer_instance

/-- Almost every RAEPC trajectory is nested (`ω t ⊆ ω (t + 1)` for all `t`). -/
theorem raepcPathLaw_ae_step_subset [Finite V] (G : SimpleGraph V)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₀ : PMF (Finset V)) :
    ∀ᵐ ω ∂(raepcPathLaw G p hp0 hp1 ν₀), ∀ t : ℕ, ω t ⊆ ω (t + 1) := by
  have : Countable V := Finite.to_countable
  dsimp only [raepcPathLaw, raepcKernel]
  exact markovChainLaw_ae_step_of_support ν₀.toMeasure (raepcStepPMF G p hp0 hp1)
    (fun I I' ↦ I ⊆ I') fun _ _ ↦ raepcStepPMF_subset G p hp0 hp1

/-- Almost every RAEPC trajectory is monotone nondecreasing in `Finset V`. -/
theorem raepcPathLaw_ae_mono [Finite V] (G : SimpleGraph V)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₀ : PMF (Finset V)) :
    ∀ᵐ ω ∂(raepcPathLaw G p hp0 hp1 ν₀), Monotone ω := by
  filter_upwards [raepcPathLaw_ae_step_subset G p hp0 hp1 ν₀] with ω hω
  exact monotone_nat_of_le_succ hω

/-- Joint probability measure of the RAEPC process and per-node independent Bernoulli(`1 - r j`)
virtual-detection coins. -/
noncomputable def raepcJointLaw [Finite V] (G : SimpleGraph V)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₀ : PMF (Finset V))
    (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    Measure ((ℕ → Finset V) × (V → Bool)) :=
  (raepcPathLaw G p hp0 hp1 ν₀).prod (nodeCoinLaw r hr)

/-- `raepcJointLaw` is a probability measure. -/
instance instIsProbabilityMeasureRaepcJointLaw [Finite V] (G : SimpleGraph V)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ν₀ : PMF (Finset V))
    (r : V → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j < 1) :
    IsProbabilityMeasure (raepcJointLaw G p hp0 hp1 ν₀ r hr) := by
  unfold raepcJointLaw
  infer_instance

/-- Active infected set `ω.1 t` at time `t` for set-valued spread joint paths `(ℕ → Finset V) ×
(V → Bool)`. -/
def setProcessInfected (ω : (ℕ → Finset V) × (V → Bool)) (t : ℕ) : Finset V :=
  ω.1 t

/-- Per-node virtual-detection indicator `ω.2 j` for set-valued spread joint paths. -/
def setProcessVirtDetect (ω : (ℕ → Finset V) × (V → Bool)) (_t : ℕ) (j : V) : Bool :=
  ω.2 j

/-- Measurability of the event `j ∈ setProcessInfected ω t`. -/
theorem measurableSet_setProcessInfected (t : ℕ) (j : V) :
    MeasurableSet {ω : (ℕ → Finset V) × (V → Bool) | j ∈ setProcessInfected ω t} := by
  have heq : {ω : (ℕ → Finset V) × (V → Bool) | j ∈ setProcessInfected ω t} =
      (fun ω : (ℕ → Finset V) × (V → Bool) ↦ j ∈ ω.1 t) ⁻¹' {True} := by
    ext ω
    simp [setProcessInfected]
  rw [heq]
  exact (measurableSet_singleton True).preimage
    ((measurable_finset_mem j).comp ((measurable_pi_apply t).comp measurable_fst))

/-- Measurability of the event `setProcessVirtDetect ω t j = true`. -/
theorem measurableSet_setProcessVirtDetect (t : ℕ) (j : V) :
    MeasurableSet {ω : (ℕ → Finset V) × (V → Bool) | setProcessVirtDetect ω t j = true} :=
  (measurableSet_singleton true).preimage ((measurable_pi_apply j).comp measurable_snd)

end RAEPC

end SpreadDynamics

/-! ### 3. Virtual detection, hitting/first-detection times, and MPT/MET objectives -/

section DetectionAndObjectives

variable {V Ω : Type*}

/-- A node `j` virtually detects the virus at time `t` on path `ω` when `j` is infected at time
`t` and the virtual detection indicator `virtDetect ω t j` is `true`. -/
def detectedAt (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (ω : Ω) (t : ℕ) (j : V) : Prop :=
  j ∈ infected ω t ∧ virtDetect ω t j = true

/-- Equivalence characterization for `detectedAt`. -/
@[simp, grind =]
theorem detectedAt_iff (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (ω : Ω) (t : ℕ) (j : V) :
    detectedAt infected virtDetect ω t j ↔
      j ∈ infected ω t ∧ virtDetect ω t j = true := Iff.rfl

/-- Successful detection occurs for detector set `S` at time `t` on path `ω` if some `j ∈ S`
satisfies `detectedAt`. -/
def successfulDetectionAt (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (S : Finset V) (ω : Ω) (t : ℕ) : Prop :=
  ∃ j ∈ S, detectedAt infected virtDetect ω t j

/-- Equivalence characterization for `successfulDetectionAt`. -/
@[simp, grind =]
theorem successfulDetectionAt_iff (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (S : Finset V) (ω : Ω) (t : ℕ) :
    successfulDetectionAt infected virtDetect S ω t ↔
      ∃ j ∈ S, detectedAt infected virtDetect ω t j := Iff.rfl

/-- The finite set of vertices where virtual detection occurs at time `t` on path `ω`. -/
def activeDetected (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (ω : Ω) (t : ℕ) : Finset V :=
  (infected ω t).filter fun j ↦ virtDetect ω t j = true

/-- Membership characterization for `activeDetected`. -/
@[simp]
theorem mem_activeDetected (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (ω : Ω) (t : ℕ) (j : V) :
    j ∈ activeDetected infected virtDetect ω t ↔ detectedAt infected virtDetect ω t j := by
  simp [activeDetected, detectedAt]

/-- The set `P_{FN, ω}` of vertices that virtually detect the virus at least once up to `t₀`. -/
noncomputable def virtuallyDetectedBy [Fintype V] (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) (t₀ : ℕ) (ω : Ω) : Finset V :=
  let _ := Classical.propDecidable
  Finset.univ.filter fun j ↦ ∃ t ≤ t₀, detectedAt infected virtDetect ω t j

/-- Membership characterization for `virtuallyDetectedBy`. -/
@[simp]
theorem mem_virtuallyDetectedBy [Fintype V] (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) (t₀ : ℕ) (ω : Ω) (j : V) :
    j ∈ virtuallyDetectedBy infected virtDetect t₀ ω ↔
      ∃ t ≤ t₀, detectedAt infected virtDetect ω t j := by
  classical
  simp [virtuallyDetectedBy]

/-- First-passage (hitting) time `T_S` for the infected set process to meet `S`. -/
noncomputable def hittingTime [DecidableEq V] (infected : Ω → ℕ → Finset V)
    (S : Finset V) : Ω → WithTop ℕ :=
  MeasureTheory.hittingAfter (fun t ω ↦ infected ω t) {I : Finset V | (S ∩ I).Nonempty} 0

/-- First-detection time `T_S^d` after the virus hits `S`, allowing false negatives. -/
noncomputable def firstDetectionTime [DecidableEq V] (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) (S : Finset V) : Ω → WithTop ℕ :=
  hittingTime (activeDetected infected virtDetect) S

/-- When detectors are completely reliable (`virtDetect = fun _ _ _ ↦ true`), `T_S^d` coincides
with the hitting time `T_S`. -/
theorem firstDetectionTime_eq_hittingTime_of_reliable [DecidableEq V]
    (infected : Ω → ℕ → Finset V) (S : Finset V) :
    firstDetectionTime infected (fun _ _ _ ↦ true) S = hittingTime infected S := by
  have h : activeDetected infected (fun _ _ _ ↦ true) = infected := by
    ext ω t j
    simp [activeDetected]
  rw [firstDetectionTime, h]

/-- At `S = ∅`, no detection can occur, so `T_∅^d = ⊤` identically. -/
@[simp]
theorem firstDetectionTime_empty [DecidableEq V] (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) :
    firstDetectionTime infected virtDetect (∅ : Finset V) = fun _ ↦ ⊤ := by
  have heq : {I : Finset V | ((∅ : Finset V) ∩ I).Nonempty} = ∅ := by ext; simp
  rw [firstDetectionTime, hittingTime, heq, MeasureTheory.hittingAfter_empty]

/-- At `S = ∅`, the hitting time `T_∅` is `⊤` identically. -/
@[simp]
theorem hittingTime_empty [DecidableEq V] (infected : Ω → ℕ → Finset V) :
    hittingTime infected (∅ : Finset V) = fun _ ↦ ⊤ := by
  rw [← firstDetectionTime_eq_hittingTime_of_reliable infected ∅, firstDetectionTime_empty]

/-- Characterization of `T_S^d ω ≤ t₀` as successful detection at some `t ≤ t₀`. -/
theorem firstDetectionTime_le_iff [DecidableEq V] (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) (S : Finset V) (t₀ : ℕ) (ω : Ω) :
    firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ) ↔
      ∃ t ≤ t₀, successfulDetectionAt infected virtDetect S ω t := by
  rw [firstDetectionTime, hittingTime,
    show ((t₀ : ℕ) : WithTop ℕ) = WithTop.some t₀ from rfl,
    MeasureTheory.hittingAfter_le_iff]
  constructor
  · rintro ⟨t, ⟨_, ht⟩, j, hj⟩
    rw [Finset.mem_inter, mem_activeDetected] at hj
    exact ⟨t, ht, j, hj.1, hj.2⟩
  · rintro ⟨t, ht, j, hjS, hdet⟩
    exact ⟨t, ⟨Nat.zero_le t, ht⟩, j, Finset.mem_inter.mpr ⟨hjS, (mem_activeDetected ..).mpr hdet⟩⟩

/-- Characterization of `T_S^d ω ≤ t₀` via `S ∩ virtuallyDetectedBy ... ≠ ∅`. -/
theorem firstDetectionTime_le_iff_inter_nonempty [Fintype V] [DecidableEq V]
    (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool) (S : Finset V) (t₀ : ℕ)
    (ω : Ω) :
    firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ) ↔
      (S ∩ virtuallyDetectedBy infected virtDetect t₀ ω).Nonempty := by
  rw [firstDetectionTime_le_iff]
  constructor
  · rintro ⟨t, ht, j, hjS, hdet⟩
    exact ⟨j, Finset.mem_inter.mpr ⟨hjS, (mem_virtuallyDetectedBy ..).mpr ⟨t, ht, hdet⟩⟩⟩
  · rintro ⟨j, hj⟩
    rw [Finset.mem_inter, mem_virtuallyDetectedBy] at hj
    obtain ⟨hjS, t, ht, hdet⟩ := hj
    exact ⟨t, ht, j, hjS, hdet⟩

/-- `firstDetectionTime` is antitone with respect to the detector set `S`. -/
theorem firstDetectionTime_anti [DecidableEq V] (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) (ω : Ω) :
    firstDetectionTime infected virtDetect S₂ ω ≤ firstDetectionTime infected virtDetect S₁ ω := by
  dsimp only [firstDetectionTime, hittingTime]
  refine MeasureTheory.hittingAfter_anti _ (0 : ℕ) (fun I hI ↦ ?_) ω
  exact Finset.Nonempty.mono (Finset.inter_subset_inter hS Subset.rfl) hI

/-- For TN11C paths, `hittingTime tn11cInfected S` coincides with Mathlib's `hittingAfter` into
`S`. -/
theorem hittingTime_tn11c_eq_hittingAfter [DecidableEq V] (S : Finset V)
    (ω : (ℕ → V) × (ℕ × V → Bool)) :
    hittingTime tn11cInfected S ω =
      MeasureTheory.hittingAfter (fun (t : ℕ) (ω' : (ℕ → V) × (ℕ × V → Bool)) ↦ ω'.1 t)
        (S : Set V) (0 : ℕ) ω := by
  classical
  simp only [hittingTime, tn11cInfected, MeasureTheory.hittingAfter, Set.mem_ofPred_eq,
    Finset.mem_coe]
  have hiff : ∀ t : ℕ, (S ∩ {ω.1 t}).Nonempty ↔ ω.1 t ∈ S := fun t ↦ by
    constructor
    · rintro ⟨j, hj⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hj
      exact hj.2 ▸ hj.1
    · intro hj
      exact ⟨ω.1 t, Finset.mem_inter.mpr ⟨hj, Finset.mem_singleton_self _⟩⟩
  simp_rw [hiff]

section MeasurabilityAndObjectives

variable [DecidableEq V] [MeasurableSpace Ω]

/-- Measurability of `{ω | firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ)}`. -/
theorem measurableSet_firstDetectionTime_le (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (S : Finset V) (t₀ : ℕ) :
    MeasurableSet {ω | firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ)} := by
  have heq : {ω | firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ)} =
      ⋃ j ∈ S, ⋃ t ∈ Finset.range (t₀ + 1),
        ({ω | j ∈ infected ω t} ∩ {ω | virtDetect ω t j = true}) := by
    ext ω
    simp only [Set.mem_ofPred_eq, firstDetectionTime_le_iff, successfulDetectionAt, detectedAt,
      Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, Set.mem_inter_iff, exists_prop]
    exact ⟨fun ⟨t, ht, j, hjS, h1, h2⟩ ↦ ⟨j, hjS, t, ht, h1, h2⟩,
      fun ⟨j, hjS, t, ht, h1, h2⟩ ↦ ⟨t, ht, j, hjS, h1, h2⟩⟩
  rw [heq]
  exact Finset.measurableSet_biUnion S fun j _ ↦
    Finset.measurableSet_biUnion (Finset.range (t₀ + 1)) fun t _ ↦
      (hInf t j).inter (hDet t j)

/-- Measurability of `{ω | (k : WithTop ℕ) < firstDetectionTime infected virtDetect S ω}`. -/
theorem measurableSet_lt_firstDetectionTime (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (S : Finset V) (k : ℕ) :
    MeasurableSet {ω | (k : WithTop ℕ) < firstDetectionTime infected virtDetect S ω} := by
  have heq : {ω | (k : WithTop ℕ) < firstDetectionTime infected virtDetect S ω} =
      {ω | firstDetectionTime infected virtDetect S ω ≤ (k : WithTop ℕ)}ᶜ := by
    ext ω
    simp [not_le]
  rw [heq]
  exact (measurableSet_firstDetectionTime_le infected virtDetect hInf hDet S k).compl

/-- Embed `WithTop ℕ` into `ℝ≥0∞`, sending `⊤` to `⊤` and `(n : WithTop ℕ)` to `(n : ℝ≥0∞)`. -/
def withTopNatToENNReal : WithTop ℕ → ℝ≥0∞
  | ⊤ => ⊤
  | some n => (n : ℝ≥0∞)

/-- Embed `WithTop ℕ` into `ℕ`, sending `⊤` to `0` and `(n : WithTop ℕ)` to `n`. -/
def withTopNatToNat (x : WithTop ℕ) : ℕ :=
  x.untopD 0

@[simp, grind =]
theorem withTopNatToENNReal_top : withTopNatToENNReal ⊤ = ⊤ := rfl

@[simp, grind =]
theorem withTopNatToENNReal_coe (n : ℕ) :
    withTopNatToENNReal (n : WithTop ℕ) = (n : ℝ≥0∞) := rfl

@[simp, grind =]
theorem withTopNatToNat_top : withTopNatToNat ⊤ = 0 := rfl

@[simp, grind =]
theorem withTopNatToNat_coe (n : ℕ) :
    withTopNatToNat (n : WithTop ℕ) = n := rfl

private theorem withTopNatToENNReal_eq_tsum (x : WithTop ℕ) :
    withTopNatToENNReal x = ∑' k : ℕ, if (k : WithTop ℕ) < x then (1 : ℝ≥0∞) else 0 := by
  rcases eq_or_ne x ⊤ with rfl | hx
  · have hlt : ∀ k : ℕ, (k : WithTop ℕ) < ⊤ := fun _ ↦ WithTop.coe_lt_top _
    simp only [withTopNatToENNReal_top, hlt, ↓reduceIte]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  · rcases WithTop.ne_top_iff_exists.mp hx with ⟨n, rfl⟩
    change withTopNatToENNReal (n : WithTop ℕ) =
      ∑' k : ℕ, if (k : WithTop ℕ) < (n : WithTop ℕ) then (1 : ℝ≥0∞) else 0
    rw [withTopNatToENNReal_coe]
    have hsum : (∑' k : ℕ, if (k : WithTop ℕ) < (n : WithTop ℕ) then (1 : ℝ≥0∞) else 0) =
        ∑ k ∈ Finset.range n, (1 : ℝ≥0∞) := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        simp [hk]
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        simp [hk]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

/-- The MPT-FN objective `f(S) = ℙ(T_S^d ≤ t₀)` maximizing successful detection probability by time
`t₀` under unreliable detectors. -/
noncomputable def mptFnObj (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) (t₀ : ℕ) (S : Finset V) : ℝ :=
  μ.real {ω | firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ)}

/-- The reliable-detector MPT objective `f(S) = ℙ(T_S ≤ t₀)`. -/
noncomputable def mptObj (infected : Ω → ℕ → Finset V) (μ : Measure Ω) (t₀ : ℕ)
    (S : Finset V) : ℝ :=
  mptFnObj infected (fun _ _ _ ↦ true) μ t₀ S

/-- Definitional formula for `mptFnObj`. -/
theorem mptFnObj_def (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) (t₀ : ℕ) (S : Finset V) :
    mptFnObj infected virtDetect μ t₀ S =
      μ.real {ω | firstDetectionTime infected virtDetect S ω ≤ (t₀ : WithTop ℕ)} := rfl

/-- `mptObj` agrees with `μ.real {ω | hittingTime infected S ω ≤ t₀}`. -/
theorem mptObj_eq_hittingTime (infected : Ω → ℕ → Finset V) (μ : Measure Ω) (t₀ : ℕ)
    (S : Finset V) :
    mptObj infected μ t₀ S = μ.real {ω | hittingTime infected S ω ≤ (t₀ : WithTop ℕ)} := by
  rw [mptObj, mptFnObj, firstDetectionTime_eq_hittingTime_of_reliable]

/-- On the empty detector set `∅`, `mptFnObj` vanishes. -/
@[simp]
theorem mptFnObj_empty (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) (t₀ : ℕ) :
    mptFnObj infected virtDetect μ t₀ ∅ = 0 := by
  simp [mptFnObj]

/-- `mptFnObj` is nonnegative. -/
theorem mptFnObj_nonneg (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) (t₀ : ℕ) (S : Finset V) :
    0 ≤ mptFnObj infected virtDetect μ t₀ S :=
  measureReal_nonneg

/-- For a probability measure `μ`, `mptFnObj` is at most `1`. -/
theorem mptFnObj_le_one (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (t₀ : ℕ) (S : Finset V) :
    mptFnObj infected virtDetect μ t₀ S ≤ 1 :=
  measureReal_le_one

/-- `mptFnObj` is monotone with respect to detector set inclusion. -/
theorem mptFnObj_mono (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) [IsFiniteMeasure μ] (t₀ : ℕ) :
    Monotone (mptFnObj infected virtDetect μ t₀) := fun _ _ hS ↦
  measureReal_mono (fun _ h ↦ (firstDetectionTime_anti _ _ hS _).trans h) (measure_ne_top μ _)

/-- Union representation of `mptFnObj` over per-vertex detection events. -/
theorem mptFnObj_eq_measureReal_biUnion (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) (μ : Measure Ω) (t₀ : ℕ) (S : Finset V) :
    mptFnObj infected virtDetect μ t₀ S =
      μ.real (⋃ j ∈ S, {ω | ∃ t ≤ t₀, detectedAt infected virtDetect ω t j}) := by
  rw [mptFnObj_def]
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq, firstDetectionTime_le_iff, successfulDetectionAt, Set.mem_iUnion,
    exists_prop]
  exact ⟨fun ⟨t, ht, j, hjS, hdet⟩ ↦ ⟨j, hjS, t, ht, hdet⟩,
    fun ⟨j, hjS, t, ht, hdet⟩ ↦ ⟨t, ht, j, hjS, hdet⟩⟩

/-- Optimal MPT-FN probability over detector sets of cardinality `k` (`z_{P_{FN}}^*`). -/
noncomputable def mptFnOptVal [Fintype V] (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) (μ : Measure Ω) (t₀ k : ℕ) (hk : k ≤ Fintype.card V) :
    ℝ :=
  ((Finset.univ : Finset V).powersetCard k).sup'
    (Finset.powersetCard_nonempty.mpr (by simpa using hk))
    (mptFnObj infected virtDetect μ t₀)

/-- Definitional formula for `mptFnOptVal`. -/
theorem mptFnOptVal_def [Fintype V] (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool) (μ : Measure Ω) (t₀ k : ℕ) (hk : k ≤ Fintype.card V) :
    mptFnOptVal infected virtDetect μ t₀ k hk =
      ((Finset.univ : Finset V).powersetCard k).sup'
        (Finset.powersetCard_nonempty.mpr (by simpa using hk))
        (mptFnObj infected virtDetect μ t₀) := rfl

/-- Extended `[0, ∞]`-valued expected first-detection time `∫⁻ ω, T_S^d ω ∂μ`. -/
noncomputable def metFnExtObj (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) (S : Finset V) : ℝ≥0∞ :=
  ∫⁻ ω, withTopNatToENNReal (firstDetectionTime infected virtDetect S ω) ∂μ

/-- Real-valued expected first-detection time `g(S) = ∫ ω, withTopNatToNat (T_S^d ω) ∂μ`
(intended for nonempty `S` where `T_S^d` is a.s. finite and integrable). -/
noncomputable def metFnObj (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) (S : Finset V) : ℝ :=
  ∫ ω, (withTopNatToNat (firstDetectionTime infected virtDetect S ω) : ℝ) ∂μ

/-- Real-valued expected hitting time `g(S) = 𝔼[T_S]` for completely reliable detectors. -/
noncomputable def metObj (infected : Ω → ℕ → Finset V) (μ : Measure Ω) (S : Finset V) : ℝ :=
  metFnObj infected (fun _ _ _ ↦ true) μ S

/-- Definitional formula for `metFnObj`. -/
theorem metFnObj_def (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) (S : Finset V) :
    metFnObj infected virtDetect μ S =
      ∫ ω, (withTopNatToNat (firstDetectionTime infected virtDetect S ω) : ℝ) ∂μ := rfl

/-- Definitional formula for `metObj`. -/
theorem metObj_def (infected : Ω → ℕ → Finset V) (μ : Measure Ω) (S : Finset V) :
    metObj infected μ S = metFnObj infected (fun _ _ _ ↦ true) μ S := rfl

/-- At `S = ∅`, `metFnExtObj` equals `⊤` on any probability space. -/
@[simp]
theorem metFnExtObj_empty (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    metFnExtObj infected virtDetect μ ∅ = ⊤ := by
  simp [metFnExtObj]

/-- At `S = ∅`, real-valued `metFnObj` totalizes to `0`. -/
@[simp]
theorem metFnObj_empty (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) :
    metFnObj infected virtDetect μ ∅ = 0 := by
  simp [metFnObj]

/-- At `S = ∅`, real-valued `metObj` totalizes to `0`. -/
@[simp]
theorem metObj_empty (infected : Ω → ℕ → Finset V) (μ : Measure Ω) :
    metObj infected μ ∅ = 0 :=
  metFnObj_empty infected (fun _ _ _ ↦ true) μ

/-- `metFnExtObj` is antitone with respect to `S`. -/
theorem metFnExtObj_anti (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (μ : Measure Ω) {S₁ S₂ : Finset V} (hS : S₁ ⊆ S₂) :
    metFnExtObj infected virtDetect μ S₂ ≤ metFnExtObj infected virtDetect μ S₁ := by
  refine lintegral_mono fun ω ↦ ?_
  have hle := firstDetectionTime_anti infected virtDetect hS ω
  cases h1 : firstDetectionTime infected virtDetect S₁ ω <;>
    cases h2 : firstDetectionTime infected virtDetect S₂ ω <;>
    simp_all [withTopNatToENNReal]

/-- Tail-sum representation of `metFnExtObj`: `metFnExtObj ... S = ∑' k, μ {ω | k < T_S^d ω}`. -/
theorem metFnExtObj_eq_tsum (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    (μ : Measure Ω) (S : Finset V) :
    metFnExtObj infected virtDetect μ S =
      ∑' k : ℕ, μ {ω | (k : WithTop ℕ) < firstDetectionTime infected virtDetect S ω} := by
  have hmeas : ∀ k : ℕ, Measurable fun ω ↦
      if (k : WithTop ℕ) < firstDetectionTime infected virtDetect S ω then (1 : ℝ≥0∞) else 0 :=
    fun k ↦ Measurable.ite (measurableSet_lt_firstDetectionTime infected virtDetect hInf hDet S k)
      measurable_const measurable_const
  simp_rw [metFnExtObj, withTopNatToENNReal_eq_tsum,
    lintegral_tsum fun k ↦ (hmeas k).aemeasurable]
  refine tsum_congr fun k ↦ ?_
  have hind : (fun ω ↦ if (k : WithTop ℕ) < firstDetectionTime infected virtDetect S ω
      then (1 : ℝ≥0∞) else 0) =
      {ω | (k : WithTop ℕ) < firstDetectionTime infected virtDetect S ω}.indicator 1 := by
    ext ω
    simp [Set.indicator]
  rw [hind, lintegral_indicator_one
    (measurableSet_lt_firstDetectionTime infected virtDetect hInf hDet S k)]

private lemma measurable_firstDetectionTime_top (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true}) (S : Finset V) :
    @Measurable Ω (WithTop ℕ) _ ⊤ (firstDetectionTime infected virtDetect S) := by
  intro s _
  have heq : firstDetectionTime infected virtDetect S ⁻¹' s =
      ⋃ x ∈ s, firstDetectionTime infected virtDetect S ⁻¹' {x} := by
    ext ω
    simp
  rw [heq]
  refine MeasurableSet.biUnion s.to_countable fun x _ ↦ ?_
  rcases eq_or_ne x (⊤ : WithTop ℕ) with rfl | hx
  · have heq_top : firstDetectionTime infected virtDetect S ⁻¹' {(⊤ : WithTop ℕ)} =
        (⋃ k : ℕ, {ω | firstDetectionTime infected virtDetect S ω ≤ (k : WithTop ℕ)})ᶜ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        not_exists]
      constructor
      · intro h k
        simp [h]
      · intro h
        by_contra hne
        rcases WithTop.ne_top_iff_exists.mp hne with ⟨n, hn⟩
        have hle : firstDetectionTime infected virtDetect S ω ≤ (n : WithTop ℕ) := by
          rw [← hn]
          exact le_rfl
        exact h n hle
    rw [heq_top]
    exact (MeasurableSet.iUnion fun k ↦
      measurableSet_firstDetectionTime_le infected virtDetect hInf hDet S k).compl
  · rcases WithTop.ne_top_iff_exists.mp hx with ⟨n, rfl⟩
    cases n with
    | zero =>
      have heq0 : firstDetectionTime infected virtDetect S ⁻¹' {((0 : ℕ) : WithTop ℕ)} =
          {ω | firstDetectionTime infected virtDetect S ω ≤ (0 : WithTop ℕ)} := by
        ext ω
        simp
      change MeasurableSet (firstDetectionTime infected virtDetect S ⁻¹' {((0 : ℕ) : WithTop ℕ)})
      rw [heq0]
      exact measurableSet_firstDetectionTime_le infected virtDetect hInf hDet S 0
    | succ m =>
      have heqm : firstDetectionTime infected virtDetect S ⁻¹' {((m + 1 : ℕ) : WithTop ℕ)} =
          {ω | firstDetectionTime infected virtDetect S ω ≤ ((m + 1 : ℕ) : WithTop ℕ)} \
            {ω | firstDetectionTime infected virtDetect S ω ≤ (m : WithTop ℕ)} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        cases h : firstDetectionTime infected virtDetect S ω with
        | top =>
          simp only [top_le_iff]
          exact ⟨fun h' ↦ absurd h'.symm (WithTop.natCast_ne_top _),
            fun h' ↦ absurd h'.1 (WithTop.natCast_ne_top _)⟩
        | coe k =>
          change ((k : ℕ) : WithTop ℕ) = ((m + 1 : ℕ) : WithTop ℕ) ↔
            ((k : ℕ) : WithTop ℕ) ≤ ((m + 1 : ℕ) : WithTop ℕ) ∧
              ¬ ((k : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ)
          norm_cast
          omega
      change MeasurableSet
        (firstDetectionTime infected virtDetect S ⁻¹' {((m + 1 : ℕ) : WithTop ℕ)})
      rw [heqm]
      exact (measurableSet_firstDetectionTime_le infected virtDetect hInf hDet S (m + 1)).diff
        (measurableSet_firstDetectionTime_le infected virtDetect hInf hDet S m)

private lemma measurable_withTopNatToNat_real (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true}) (S : Finset V) :
    Measurable fun ω ↦ (withTopNatToNat (firstDetectionTime infected virtDetect S ω) : ℝ) := by
  intro s _
  change MeasurableSet
    (((fun x : WithTop ℕ ↦ (withTopNatToNat x : ℝ)) ∘
      firstDetectionTime infected virtDetect S) ⁻¹' s)
  rw [Set.preimage_comp]
  exact measurable_firstDetectionTime_top infected virtDetect hInf hDet S
    (show @MeasurableSet (WithTop ℕ) ⊤ _ from trivial)

/-- When `metFnExtObj` is finite, `T_S^d` is a.s. finite, `withTopNatToNat ∘ T_S^d` is
integrable, and `metFnObj` equals `(metFnExtObj).toReal`. -/
theorem metFnObj_eq_toReal_of_ne_top (infected : Ω → ℕ → Finset V)
    (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    {μ : Measure Ω} {S : Finset V}
    (hfin : metFnExtObj infected virtDetect μ S ≠ ⊤) :
    (∀ᵐ ω ∂μ, firstDetectionTime infected virtDetect S ω ≠ ⊤) ∧
      Integrable (fun ω ↦ (withTopNatToNat (firstDetectionTime infected virtDetect S ω) : ℝ)) μ ∧
      metFnObj infected virtDetect μ S = (metFnExtObj infected virtDetect μ S).toReal := by
  have hmeas_top :
      Measurable fun ω ↦ withTopNatToENNReal (firstDetectionTime infected virtDetect S ω) := by
    intro s _
    change MeasurableSet
      ((withTopNatToENNReal ∘ firstDetectionTime infected virtDetect S) ⁻¹' s)
    rw [Set.preimage_comp]
    exact measurable_firstDetectionTime_top infected virtDetect hInf hDet S
      (show @MeasurableSet (WithTop ℕ) ⊤ _ from trivial)
  have hae : ∀ᵐ ω ∂μ, firstDetectionTime infected virtDetect S ω ≠ ⊤ := by
    have hlt := ae_lt_top hmeas_top hfin
    filter_upwards [hlt] with ω hω htop
    simp [htop] at hω
  have hreal_meas := measurable_withTopNatToNat_real infected virtDetect hInf hDet S
  have hint :
      Integrable
        (fun ω ↦ (withTopNatToNat (firstDetectionTime infected virtDetect S ω) : ℝ)) μ := by
    refine ⟨hreal_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hle :
        ∫⁻ ω, ‖(withTopNatToNat (firstDetectionTime infected virtDetect S ω) : ℝ)‖ₑ ∂μ ≤
        metFnExtObj infected virtDetect μ S := by
      refine lintegral_mono_ae ?_
      filter_upwards [hae] with ω hω
      rcases WithTop.ne_top_iff_exists.mp hω with ⟨n, hn⟩
      rw [← hn]
      change ‖(withTopNatToNat (n : WithTop ℕ) : ℝ)‖ₑ ≤ withTopNatToENNReal (n : WithTop ℕ)
      simp
    exact hle.trans_lt hfin.lt_top
  have heq : metFnObj infected virtDetect μ S = (metFnExtObj infected virtDetect μ S).toReal := by
    have hnn :
        0 ≤ᵐ[μ] fun ω ↦ (withTopNatToNat (firstDetectionTime infected virtDetect S ω) : ℝ) :=
      Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
    rw [metFnObj, integral_eq_lintegral_of_nonneg_ae hnn hreal_meas.aestronglyMeasurable,
      metFnExtObj]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rcases WithTop.ne_top_iff_exists.mp hω with ⟨n, hn⟩
    rw [← hn]
    change ENNReal.ofReal (withTopNatToNat (n : WithTop ℕ) : ℝ) =
      withTopNatToENNReal (n : WithTop ℕ)
    simp
  exact ⟨hae, hint, heq⟩

/-- Layer-cake representation of the MET-FN objective:
`g(S) = ∫ t in (0, ∞), (1 - mptFnObj ... ⌊t⌋₊ S)`. -/
theorem metFnObj_eq_integral_Ioi (infected : Ω → ℕ → Finset V) (virtDetect : Ω → ℕ → V → Bool)
    (hInf : ∀ t j, MeasurableSet {ω | j ∈ infected ω t})
    (hDet : ∀ t j, MeasurableSet {ω | virtDetect ω t j = true})
    {μ : Measure Ω} [IsProbabilityMeasure μ] {S : Finset V}
    (hfin : metFnExtObj infected virtDetect μ S ≠ ⊤) :
    metFnObj infected virtDetect μ S =
      ∫ t in Set.Ioi (0 : ℝ), (1 - mptFnObj infected virtDetect μ ⌊t⌋₊ S) := by
  obtain ⟨hae, hint, _⟩ := metFnObj_eq_toReal_of_ne_top infected virtDetect hInf hDet hfin
  rw [metFnObj,
    hint.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := le_of_lt ht
  have hset : {ω | t < (withTopNatToNat (firstDetectionTime infected virtDetect S ω) : ℝ)} =ᵐ[μ]
      {ω | firstDetectionTime infected virtDetect S ω ≤ (⌊t⌋₊ : WithTop ℕ)}ᶜ := by
    refine Filter.Eventually.mono hae fun ω hω ↦ ?_
    rcases WithTop.ne_top_iff_exists.mp hω with ⟨n, hn⟩
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
    rw [← hn]
    change t < (n : ℝ) ↔ (⌊t⌋₊ : WithTop ℕ) < (n : WithTop ℕ)
    rw [Nat.cast_lt (α := WithTop ℕ)]
    exact (Nat.floor_lt ht0).symm
  rw [measureReal_congr hset,
    measureReal_compl (measurableSet_firstDetectionTime_le infected virtDetect hInf hDet S ⌊t⌋₊),
    probReal_univ, mptFnObj_def]

end MeasurabilityAndObjectives

end DetectionAndObjectives

end Papers.arxiv_2106_07788
