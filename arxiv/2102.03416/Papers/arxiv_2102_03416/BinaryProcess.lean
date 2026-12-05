module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. M. B. Nascimento, "Multiple Phase
   Transitions for an Infinite System of Spiking Neurons", arXiv:2102.03416,
   https://arxiv.org/abs/2102.03416, DOI: https://doi.org/10.1007/s10955-022-02931-5. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03416.ProcessSurvival

import Mathlib.Data.Finsupp.Encodable
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Auxiliary Binary Spiking Process, Monotone Coupling, and Measurability

This module constructs the auxiliary $\{0, 1\}$-valued spiking process $\eta_t$ (Ferrari et al.,
`arXiv:2102.03416`, Section 3), proves its finite-box stabilization, measurability, Markov restart,
right-continuity, zero absorption, and monotone coupling $\eta_t^\eta \le \xi_t^\xi$ whenever
$\eta \le \xi$ and $\eta \le 1$, and establishes survival-probability comparisons, critical-value
inequalities $\gamma_1 \le \gamma_l$ and $\gamma_2 \le \gamma_g$, and subgraph embedding
monotonicity.

## Main declarations

* `Papers.«arxiv-2102.03416».etaSpikeJumpOn`, `Papers.«arxiv-2102.03416».etaBoxLeakEvents`,
  `Papers.«arxiv-2102.03416».etaBoxProcess`, `Papers.«arxiv-2102.03416».etaProcess`: finite-box
  and full-graph binary spiking neuron process $\eta_t$.
* `Papers.«arxiv-2102.03416».etaBoxProcess_le_boxNeuronProcess`,
  `Papers.«arxiv-2102.03416».ae_etaProcess_le_neuronProcess`: monotone coupling `\eqref{d1}` with
  the general spiking neuron process $\xi_t$.
* `Papers.«arxiv-2102.03416».etaGlobalSurvivalEvent`,
  `Papers.«arxiv-2102.03416».etaLocalSurvivalEvent`,
  `Papers.«arxiv-2102.03416».probEtaGlobalSurvival`,
  `Papers.«arxiv-2102.03416».probEtaLocalSurvival`,
  `Papers.«arxiv-2102.03416».gammaEtaLocal`, `Papers.«arxiv-2102.03416».gammaEtaGlobal`,
  `Papers.«arxiv-2102.03416».gammaEtaLocal_le_gammaLocal`,
  `Papers.«arxiv-2102.03416».gammaEtaGlobal_le_gammaGlobal`: survival events, critical parameters
  $\gamma_1, \gamma_2$, and comparisons with $\gamma_l, \gamma_g$.
* `Papers.«arxiv-2102.03416».ae_etaProcess_comap_le`,
  `Papers.«arxiv-2102.03416».probEtaLocalSurvival_le_of_embedding`: subgraph monotonicity along
  graph embeddings `ι : H ↪g G`.

## Source correspondence

* `main.tex`: Section `\label{SEC3}` (auxiliary process $\eta_t$,
  coupling `\eqref{d1}`, and `Application` critical-value inequalities).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

/-! ### Auxiliary binary jump operator and finite-box simulator `etaBoxProcess` -/

section BinarySimulator

/-- Binary spike jump on box `W`: if `i ∈ W ∧ 1 ≤ η i`, resets `i` to `0`, sets every
`j ∈ W ∩ G.neighborFinset i` to `1`, and leaves all other vertices unchanged. -/
def etaSpikeJumpOn {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (W : Finset V) (i : V) (η : NeuronConfig V) : NeuronConfig V :=
  if i ∈ W ∧ 1 ≤ η i then
    Finsupp.onFinset (η.support ∪ (W ∩ G.neighborFinset i))
      (fun j ↦ if j = i then 0 else if j ∈ W ∩ G.neighborFinset i then 1 else η j)
      (fun j hj ↦ by
        simp only [Finset.mem_union, Finsupp.mem_support_iff, ne_eq]
        split_ifs at hj with hji hmem
        · exact absurd rfl hj
        · exact Or.inr hmem
        · exact Or.inl hj)
  else η

/-- Definitional expansion of `etaSpikeJumpOn`. -/
theorem etaSpikeJumpOn_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (W : Finset V) (i : V) (η : NeuronConfig V) :
    etaSpikeJumpOn G W i η =
      if i ∈ W ∧ 1 ≤ η i then
        Finsupp.onFinset (η.support ∪ (W ∩ G.neighborFinset i))
          (fun j ↦ if j = i then 0 else if j ∈ W ∩ G.neighborFinset i then 1 else η j)
          (fun j hj ↦ by
            simp only [Finset.mem_union, Finsupp.mem_support_iff, ne_eq]
            split_ifs at hj with hji hmem
            · exact absurd rfl hj
            · exact Or.inr hmem
            · exact Or.inl hj)
      else η := by unfold etaSpikeJumpOn; rfl

/-- Pointwise evaluation of `etaSpikeJumpOn`. -/
@[simp]
theorem etaSpikeJumpOn_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (W : Finset V) (i j : V) (η : NeuronConfig V) :
    etaSpikeJumpOn G W i η j =
      if i ∈ W ∧ 1 ≤ η i then
        if j = i then 0 else if j ∈ W ∩ G.neighborFinset i then 1 else η j
      else η j := by
  by_cases h : i ∈ W ∧ 1 ≤ η i <;> simp [etaSpikeJumpOn_def, h]

/-- Outside `W`, `etaSpikeJumpOn` leaves `η` unchanged. -/
theorem etaSpikeJumpOn_of_not_mem {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] {W : Finset V} {i : V} (hi : i ∉ W) (η : NeuronConfig V) :
    etaSpikeJumpOn G W i η = η := by
  simp [etaSpikeJumpOn_def, hi]

/-- At a quiescent vertex, `etaSpikeJumpOn` leaves `η` unchanged. -/
theorem etaSpikeJumpOn_of_eq_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (W : Finset V) {i : V} {η : NeuronConfig V} (h : η i = 0) :
    etaSpikeJumpOn G W i η = η := by
  simp [etaSpikeJumpOn_def, h]

/-- `etaSpikeJumpOn` preserves values bounded by `1`. -/
theorem etaSpikeJumpOn_le_one {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (W : Finset V) (i : V) {η : NeuronConfig V} (hη : ∀ j, η j ≤ 1) (j : V) :
    etaSpikeJumpOn G W i η j ≤ 1 := by
  rw [etaSpikeJumpOn_apply]
  split_ifs <;> [exact Nat.zero_le 1; exact le_rfl; exact hη j; exact hη j]

/-- `etaSpikeJumpOn` is monotone when the lower configuration is `{0, 1}`-valued. -/
theorem etaSpikeJumpOn_mono_config {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (W : Finset V) (i : V) {η₁ η₂ : NeuronConfig V} (h1 : ∀ j, η₁ j ≤ 1)
    (h : η₁ ≤ η₂) : etaSpikeJumpOn G W i η₁ ≤ etaSpikeJumpOn G W i η₂ := by
  intro j
  rw [etaSpikeJumpOn_apply, etaSpikeJumpOn_apply]
  by_cases hiW : i ∈ W
  · by_cases h1i : 1 ≤ η₁ i
    · have h2i : 1 ≤ η₂ i := h1i.trans (h i)
      simp only [hiW, h1i, h2i, and_self, ↓reduceIte]
      split_ifs <;> [exact le_rfl; exact le_rfl; exact h j]
    · have h10 : η₁ i = 0 := by omega
      rw [ite_eq_right (fun hc ↦ h1i hc.2)]
      split_ifs with h2 hji hmem
      · subst hji; simp [h10]
      · exact h1 j
      · exact h j
      · exact h j
  · simp [hiW, h j]

/-- `etaSpikeJumpOn` preserves support containment inside `W`. -/
theorem support_etaSpikeJumpOn_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] {W : Finset V} (i : V) {η : NeuronConfig V} (hsupp : η.support ⊆ W) :
    (etaSpikeJumpOn G W i η).support ⊆ W := by
  intro j hj
  rw [Finsupp.mem_support_iff, etaSpikeJumpOn_apply] at hj
  by_cases hjW : j ∈ W
  · exact hjW
  · exfalso
    have hj0 : η j = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ hjW (hsupp hm)
    split_ifs at hj with hc hji hmem
    · exact hj rfl
    · exact hjW (Finset.mem_inter.mp hmem).1
    · exact hj hj0
    · exact hj hj0

/-- `etaSpikeJumpOn` is monotone in the box `W₁ ⊆ W₂` whenever `η` is supported in `W₁`. -/
theorem etaSpikeJumpOn_mono_box {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) (i : V) {η : NeuronConfig V} (hsupp : η.support ⊆ W₁) :
    etaSpikeJumpOn G W₁ i η ≤ etaSpikeJumpOn G W₂ i η := by
  intro j
  rw [etaSpikeJumpOn_apply, etaSpikeJumpOn_apply]
  by_cases hi1 : i ∈ W₁
  · have hi2 : i ∈ W₂ := hW hi1
    by_cases h1 : 1 ≤ η i
    · simp only [hi1, hi2, h1, and_self, ↓reduceIte]
      by_cases hji : j = i
      · simp [hji]
      · by_cases hm1 : j ∈ W₁ ∩ G.neighborFinset i
        · have hm2 : j ∈ W₂ ∩ G.neighborFinset i :=
            Finset.mem_inter.mpr ⟨hW (Finset.mem_inter.mp hm1).1, (Finset.mem_inter.mp hm1).2⟩
          simp [hji, hm1, hm2]
        · by_cases hm2 : j ∈ W₂ ∩ G.neighborFinset i
          · have hjnot : j ∉ W₁ := fun hjW ↦
              hm1 (Finset.mem_inter.mpr ⟨hjW, (Finset.mem_inter.mp hm2).2⟩)
            have hj0 : η j = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ hjnot (hsupp hm)
            simp [hji, hm1, hm2, hj0]
          · simp [hji, hm1, hm2]
    · simp [h1]
  · have hi0 : η i = 0 := Finsupp.notMem_support_iff.mp fun hm ↦ hi1 (hsupp hm)
    simp [hi1, hi0]

/-- Under any valid weight matrix `w`, `etaSpikeJumpOn G W i η ≤ spikeJumpOn G w W i ξ` whenever
`η ≤ ξ`. -/
theorem etaSpikeJumpOn_le_spikeJumpOn {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (W : Finset V) (i : V)
    {η ξ : NeuronConfig V} (h : η ≤ ξ) :
    etaSpikeJumpOn G W i η ≤ spikeJumpOn G w W i ξ := by
  intro j
  rw [etaSpikeJumpOn_apply, spikeJumpOn_apply]
  by_cases hiW : i ∈ W
  · by_cases h1 : 1 ≤ η i
    · have h2 : 1 ≤ ξ i := h1.trans (h i)
      simp only [hiW, h1, h2, and_self, ↓reduceIte]
      split_ifs with hji hmem
      · exact le_rfl
      · exact le_add_of_le_right (IsValidWeightMatrix.pos_on_adj
          ((G.mem_neighborFinset i j).mp (Finset.mem_inter.mp hmem).2))
      · exact h j
    · have h10 : η i = 0 := by omega
      rw [ite_eq_right (fun hc ↦ h1 hc.2)]
      split_ifs with h2 hji hmem
      · subst hji; simp [h10]
      · exact (h j).trans (Nat.le_add_right _ _)
      · exact h j
      · exact h j
  · simp [hiW, h j]

/-- Binary leakage clock arrivals `(.inr (i, 0), n)` inside `W` during `(0, t]`. -/
def etaBoxLeakEvents {V : Type*} [DecidableEq V] (γ : ℝ) (W : Finset V)
    (ω : NeuronClockSample V) (t : ℝ) : Finset (NeuronClockIndex V × ℕ) :=
  @Finset.filter _ (fun p ↦ 0 < clockArrivalTime γ ω p ∧ clockArrivalTime γ ω p ≤ t)
    (Classical.decPred _)
    (W.biUnion fun i ↦
      (Finset.range (renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i, 0))))).image
        fun n ↦ (Sum.inr (i, 0), n))

/-- Membership characterization for `etaBoxLeakEvents`. -/
theorem mem_etaBoxLeakEvents_iff {V : Type*} [DecidableEq V] {γ : ℝ} {W : Finset V}
    {ω : NeuronClockSample V} {t : ℝ} {p : NeuronClockIndex V × ℕ} :
    p ∈ etaBoxLeakEvents γ W ω t ↔
      ∃ i ∈ W, ∃ n < renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i, 0))),
        p = (.inr (i, 0), n) ∧ 0 < streamArrival γ n (ω (.inr (i, 0))) ∧
          streamArrival γ n (ω (.inr (i, 0))) ≤ t := by
  simp only [etaBoxLeakEvents, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, n, hn, rfl⟩, h0, ht⟩; exact ⟨i, hi, n, hn, rfl, h0, ht⟩
  · rintro ⟨i, hi, n, hn, rfl, h0, ht⟩; exact ⟨⟨i, hi, n, hn, rfl⟩, h0, ht⟩

/-- Under nonexplosive clocks, membership in `etaBoxLeakEvents` reduces to `0 < τ ≤ t`. -/
theorem mem_etaBoxLeakEvents_le_iff {V : Type*} [DecidableEq V] {γ : ℝ} {W : Finset V}
    {ω : NeuronClockSample V} {t : ℝ}
    (hlim : ∀ c : NeuronClockIndex V, Tendsto (fun n ↦ arrival streamCoord n (ω c)) atTop atTop)
    {p : NeuronClockIndex V × ℕ} :
    p ∈ etaBoxLeakEvents γ W ω t ↔
      ∃ i ∈ W, ∃ n : ℕ, p = (.inr (i, 0), n) ∧
        0 < streamArrival γ n (ω (.inr (i, 0))) ∧
          streamArrival γ n (ω (.inr (i, 0))) ≤ t := by
  constructor
  · intro hp
    obtain ⟨i, hi, n, _, rfl, h0, hle⟩ := mem_etaBoxLeakEvents_iff.mp hp
    exact ⟨i, hi, n, rfl, h0, hle⟩
  · rintro ⟨i, hi, n, rfl, h0, hle⟩
    have hposγ : 0 < γ := by
      by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
    have ht0 : 0 ≤ t := h0.le.trans hle
    have harr : arrival streamCoord (n + 1) (ω (.inr (i, 0))) ≤ (γ * t).toNNReal := by
      have : (arrival streamCoord (n + 1) (ω (.inr (i, 0))) : ℝ) ≤ ((γ * t).toNNReal : ℝ) := by
        rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hposγ.le ht0)]
        rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle
        linarith
      exact_mod_cast this
    exact mem_etaBoxLeakEvents_iff.mpr
      ⟨i, hi, n, Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, 0)))).mpr harr),
        rfl, h0, hle⟩

/-- `etaBoxLeakEvents` is monotone in the box `W₁ ⊆ W₂`. -/
theorem etaBoxLeakEvents_subset_of_subset {V : Type*} [DecidableEq V] (γ : ℝ) {W₁ W₂ : Finset V}
    (hW : W₁ ⊆ W₂) (ω : NeuronClockSample V) (t : ℝ) :
    etaBoxLeakEvents γ W₁ ω t ⊆ etaBoxLeakEvents γ W₂ ω t := fun _ hp ↦ by
  obtain ⟨i, hi, n, hn, rfl, h0, ht⟩ := mem_etaBoxLeakEvents_iff.mp hp
  exact mem_etaBoxLeakEvents_iff.mpr ⟨i, hW hi, n, hn, rfl, h0, ht⟩

/-- `etaBoxLeakEvents` is empty whenever `t ≤ 0`. -/
theorem etaBoxLeakEvents_eq_empty_of_nonpos {V : Type*} [DecidableEq V] (γ : ℝ) (W : Finset V)
    (ω : NeuronClockSample V) {t : ℝ} (ht : t ≤ 0) : etaBoxLeakEvents γ W ω t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨_, _, _, _, _, h0, hle⟩ := mem_etaBoxLeakEvents_iff.mp hp
  linarith

/-- `etaBoxLeakEvents` is empty whenever `γ ≤ 0`. -/
theorem etaBoxLeakEvents_eq_empty_of_nonpos_rate {V : Type*} [DecidableEq V] {γ : ℝ}
    (hγ : γ ≤ 0) (W : Finset V) (ω : NeuronClockSample V) (t : ℝ) :
    etaBoxLeakEvents γ W ω t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨_, _, _, _, _, h0, _⟩ := mem_etaBoxLeakEvents_iff.mp hp
  rw [streamArrival_def, ite_eq_right (not_lt.mpr hγ)] at h0
  linarith

/-- Single binary clock event update on box `W`. -/
def applyEtaBoxEvent {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (W : Finset V) (η : NeuronConfig V) (p : NeuronClockIndex V × ℕ) : NeuronConfig V :=
  match p.1 with
  | .inl i => etaSpikeJumpOn G W i η
  | .inr (i, k) => leakJump i k η

/-- `applyEtaBoxEvent` acts as `etaSpikeJumpOn` on spiking marks. -/
@[simp]
theorem applyEtaBoxEvent_inl {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (W : Finset V) (η : NeuronConfig V) (i : V) (n : ℕ) :
    applyEtaBoxEvent G W η (.inl i, n) = etaSpikeJumpOn G W i η := by unfold applyEtaBoxEvent; rfl

/-- `applyEtaBoxEvent` acts as `leakJump` on leakage marks. -/
@[simp]
theorem applyEtaBoxEvent_inr {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (W : Finset V) (η : NeuronConfig V) (i : V) (k n : ℕ) :
    applyEtaBoxEvent G W η (.inr (i, k), n) = leakJump i k η := by unfold applyEtaBoxEvent; rfl

/-- Finite-box chronological simulator `etaBoxProcess`: folds `applyEtaBoxEvent` chronologically
over `boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t`. -/
def etaBoxProcess {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (γ : ℝ) (W : Finset V) (η : NeuronConfig V) (ω : NeuronClockSample V) (t : ℝ) :
    NeuronConfig V :=
  let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
  let evs := (boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t).sort (· ≤ ·)
  evs.foldl (applyEtaBoxEvent G W) η

/-- Definitional expansion of `etaBoxProcess`. -/
theorem etaBoxProcess_def {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (γ : ℝ) (W : Finset V) (η : NeuronConfig V) (ω : NeuronClockSample V) (t : ℝ) :
    etaBoxProcess G γ W η ω t =
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
      ((boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t).sort (· ≤ ·)).foldl
        (applyEtaBoxEvent G W) η := by unfold etaBoxProcess; rfl

/-- For `t ≤ 0`, `etaBoxProcess` equals `η`. -/
theorem etaBoxProcess_of_nonpos {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (γ : ℝ) (W : Finset V) (η : NeuronConfig V) (ω : NeuronClockSample V) {t : ℝ}
    (ht : t ≤ 0) : etaBoxProcess G γ W η ω t = η := by
  simp [etaBoxProcess, boxSpikeEvents_eq_empty_of_nonpos W ω ht,
    etaBoxLeakEvents_eq_empty_of_nonpos γ W ω ht]

/-- At `t = 0`, `etaBoxProcess` equals `η`. -/
@[simp]
theorem etaBoxProcess_zero {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (γ : ℝ) (W : Finset V) (η : NeuronConfig V) (ω : NeuronClockSample V) :
    etaBoxProcess G γ W η ω 0 = η :=
  etaBoxProcess_of_nonpos G γ W η ω le_rfl

/-- Starting from `0`, `etaBoxProcess` stays `0`. -/
@[simp]
theorem etaBoxProcess_zero_init {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (W : Finset V) (ω : NeuronClockSample V) (t : ℝ) :
    etaBoxProcess G γ W 0 ω t = 0 := by
  rw [etaBoxProcess_def]
  have hfold : ∀ l : List (NeuronClockIndex V × ℕ),
      l.foldl (applyEtaBoxEvent G W) (0 : NeuronConfig V) = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons p l ih =>
      rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
      · rw [List.foldl_cons, applyEtaBoxEvent_inl, etaSpikeJumpOn_of_eq_zero G W (by simp), ih]
      · rw [List.foldl_cons, applyEtaBoxEvent_inr, leakJump_of_le i (Nat.zero_le k), ih]
  exact hfold _

/-- `etaBoxProcess` preserves support inside `W`. -/
theorem support_etaBoxProcess_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) {W : Finset V} {η : NeuronConfig V} (hsupp : η.support ⊆ W)
    (ω : NeuronClockSample V) (t : ℝ) :
    (etaBoxProcess G γ W η ω t).support ⊆ W := by
  rw [etaBoxProcess_def]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      ξ.support ⊆ W → (l.foldl (applyEtaBoxEvent G W) ξ).support ⊆ W := by
    intro l
    induction l with
    | nil => exact fun _ hξ ↦ hξ
    | cons p l ih =>
      intro ξ hξ
      apply ih
      rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
      · exact support_etaSpikeJumpOn_subset G i hξ
      · exact (support_leakJump_subset i k ξ).trans hξ
  exact hfold _ η hsupp

/-- `etaBoxProcess` stays `{0, 1}`-valued whenever `η` is `{0, 1}`-valued. -/
theorem etaBoxProcess_le_one {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (γ : ℝ) (W : Finset V) {η : NeuronConfig V} (hη : ∀ i, η i ≤ 1)
    (ω : NeuronClockSample V) (t : ℝ) (i : V) :
    etaBoxProcess G γ W η ω t i ≤ 1 := by
  rw [etaBoxProcess_def]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      (∀ j, ξ j ≤ 1) → ∀ j, l.foldl (applyEtaBoxEvent G W) ξ j ≤ 1 := by
    intro l
    induction l with
    | nil => exact fun _ hξ ↦ hξ
    | cons p l ih =>
      intro ξ hξ
      apply ih
      rcases p with ⟨c, n⟩; rcases c with u | ⟨u, k⟩
      · exact etaSpikeJumpOn_le_one G W u hξ
      · exact fun j ↦ (leakJump_le u k ξ j).trans (hξ j)
  exact hfold _ η hη i

private lemma finset_sort_eq_filter_of_subset' {α : Type*} (lo : LinearOrder α)
    {E₁ E₂ : Finset α} (hsub : E₁ ⊆ E₂) [DecidablePred (· ∈ E₁)] :
    E₁.sort (· ≤ ·) = (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁)) := by
  let l := (E₂.sort (· ≤ ·)).filter (fun e ↦ decide (e ∈ E₁))
  have hnodup : l.Nodup := (E₂.sort_nodup (· ≤ ·)).filter _
  have hpair : l.Pairwise (· ≤ ·) := (E₂.pairwise_sort (· ≤ ·)).filter _
  have htoFin : l.toFinset = E₁ := by
    classical
    ext x
    simp only [l, List.mem_toFinset, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
  have hsort : l.toFinset.sort (· ≤ ·) = l := (List.toFinset_sort (· ≤ ·) hnodup).mpr hpair
  rwa [htoFin] at hsort

/-- Initial-configuration monotonicity of `etaBoxProcess` when `η₁` is `{0, 1}`-valued. -/
theorem etaBoxProcess_mono_init {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (γ : ℝ) (W : Finset V) {η₁ η₂ : NeuronConfig V} (h1 : ∀ i, η₁ i ≤ 1) (hη : η₁ ≤ η₂)
    (ω : NeuronClockSample V) (t : ℝ) :
    etaBoxProcess G γ W η₁ ω t ≤ etaBoxProcess G γ W η₂ ω t := by
  rw [etaBoxProcess_def, etaBoxProcess_def]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ₁ ξ₂ : NeuronConfig V),
      (∀ i, ξ₁ i ≤ 1) → ξ₁ ≤ ξ₂ →
      l.foldl (applyEtaBoxEvent G W) ξ₁ ≤ l.foldl (applyEtaBoxEvent G W) ξ₂ := by
    intro l
    induction l with
    | nil => exact fun _ _ _ hξ ↦ hξ
    | cons p l ih =>
      intro ξ₁ ξ₂ hξ1 hξ
      rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
      · exact ih _ _ (etaSpikeJumpOn_le_one G W i hξ1) (etaSpikeJumpOn_mono_config G W i hξ1 hξ)
      · exact ih _ _ (fun j ↦ (leakJump_le i k ξ₁ j).trans (hξ1 j)) (leakJump_mono i k hξ)
  exact hfold _ η₁ η₂ h1 hη

/-- Box monotonicity of `etaBoxProcess` when `η` is `{0, 1}`-valued and supported in `W₁`. -/
theorem etaBoxProcess_mono_box {V : Type*} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (γ : ℝ) {W₁ W₂ : Finset V} (hW : W₁ ⊆ W₂) {η : NeuronConfig V} (h1 : ∀ i, η i ≤ 1)
    (hsupp : η.support ⊆ W₁) (ω : NeuronClockSample V) (t : ℝ) :
    etaBoxProcess G γ W₁ η ω t ≤ etaBoxProcess G γ W₂ η ω t := by
  classical
  rw [etaBoxProcess_def, etaBoxProcess_def]
  let lo := neuronEventLinearOrder γ ω
  let E₁ := boxSpikeEvents W₁ ω t ∪ etaBoxLeakEvents γ W₁ ω t
  let E₂ := boxSpikeEvents W₂ ω t ∪ etaBoxLeakEvents γ W₂ ω t
  have hEsub : E₁ ⊆ E₂ :=
    Finset.union_subset_union (boxSpikeEvents_subset_of_subset hW ω t)
      (etaBoxLeakEvents_subset_of_subset γ hW ω t)
  let q : NeuronClockIndex V × ℕ → Bool := fun p ↦ decide (p ∈ E₁)
  change (let _ := lo; E₁.sort (· ≤ ·)).foldl (applyEtaBoxEvent G W₁) η ≤
    (let _ := lo; E₂.sort (· ≤ ·)).foldl (applyEtaBoxEvent G W₂) η
  rw [finset_sort_eq_filter_of_subset' lo hEsub]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ₁ ξ₂ : NeuronConfig V),
      (∀ i, ξ₁ i ≤ 1) → ξ₁ ≤ ξ₂ → ξ₁.support ⊆ W₁ →
      (∀ p ∈ l, q p = false → match p.1 with
        | .inl i => i ∉ W₁
        | .inr (i, _) => i ∉ W₁) →
      (l.filter q).foldl (applyEtaBoxEvent G W₁) ξ₁ ≤
        l.foldl (applyEtaBoxEvent G W₂) ξ₂ := by
    intro l
    induction l with
    | nil => exact fun _ _ _ hξ _ _ ↦ hξ
    | cons p l ih =>
      intro ξ₁ ξ₂ hξ1 hξ hs₁ hout
      by_cases hqp : q p = true
      · simp only [List.filter_cons, hqp, ↓reduceIte, List.foldl_cons]
        rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
        · have hstep : etaSpikeJumpOn G W₁ i ξ₁ ≤ etaSpikeJumpOn G W₂ i ξ₂ :=
            (etaSpikeJumpOn_mono_box G hW i hs₁).trans
              (etaSpikeJumpOn_mono_config G W₂ i hξ1 hξ)
          exact ih _ _ (etaSpikeJumpOn_le_one G W₁ i hξ1) hstep
            (support_etaSpikeJumpOn_subset G i hs₁) fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
        · exact ih _ _ (fun j ↦ (leakJump_le i k ξ₁ j).trans (hξ1 j)) (leakJump_mono i k hξ)
            ((support_leakJump_subset i k ξ₁).trans hs₁)
            fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
      · have hqf : q p = false := Bool.eq_false_iff.mpr hqp
        simp only [List.filter_cons, hqp, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
        have hp_out := hout p List.mem_cons_self hqf
        have hstep : ξ₁ ≤ applyEtaBoxEvent G W₂ ξ₂ p := by
          rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
          · have hi0 : ξ₁ i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hp_out (hs₁ h)
            intro j
            rw [applyEtaBoxEvent_inl, etaSpikeJumpOn_apply]
            by_cases hji : j = i
            · subst hji; rw [hi0]; exact Nat.zero_le _
            · split_ifs <;> [exact hξ1 j; exact hξ j; exact hξ j]
          · have hi0 : ξ₁ i = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hp_out (hs₁ h)
            intro j
            rw [applyEtaBoxEvent_inr, leakJump_apply]
            split_ifs with hc
            · rw [hc.2]; exact le_trans (le_of_eq hi0) (Nat.zero_le _)
            · exact hξ j
        exact ih _ _ hξ1 hstep hs₁ fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
  refine hfold (E₂.sort (· ≤ ·)) η η h1 le_rfl hsupp fun p hp hqf ↦ ?_
  have hpE₂ : p ∈ E₂ := (E₂.mem_sort (· ≤ ·)).mp hp
  have hpnot : p ∉ E₁ := fun hmem ↦ by simp [q, hmem] at hqf
  rcases Finset.mem_union.mp hpE₂ with hpS | hpL
  · obtain ⟨i, _, n, hn, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
    intro hi1
    exact hpnot (Finset.mem_union_left _
      (mem_boxSpikeEvents_iff.mpr ⟨i, hi1, n, hn, rfl, h0, hle⟩))
  · obtain ⟨i, _, n, hn, rfl, h0, hle⟩ := mem_etaBoxLeakEvents_iff.mp hpL
    intro hi1
    exact hpnot (Finset.mem_union_right _
      (mem_etaBoxLeakEvents_iff.mpr ⟨i, hi1, n, hn, rfl, h0, hle⟩))

/-- **Monotone Coupling `\eqref{d1}` on finite boxes**: if `∀ i, η i ≤ 1` and `η ≤ ξ`, then
`etaBoxProcess G γ W η ω t ≤ boxNeuronProcess G w γ W ξ ω t` for every valid weight matrix `w`. -/
theorem etaBoxProcess_le_boxNeuronProcess {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ) (W : Finset V)
    {η ξ : NeuronConfig V} (h1 : ∀ i, η i ≤ 1) (hηξ : η ≤ ξ) (ω : NeuronClockSample V)
    (t : ℝ) :
    etaBoxProcess G γ W η ω t ≤ boxNeuronProcess G w γ W ξ ω t := by
  by_cases hη0 : η = 0
  · subst hη0; rw [etaBoxProcess_zero_init]; exact bot_le
  classical
  rw [etaBoxProcess_def, boxNeuronProcess_def]
  let lo := neuronEventLinearOrder γ ω
  let E₁ := boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t
  let E₂ := boxSpikeEvents W ω t ∪ boxLeakEvents G w γ W ξ ω t
  have hKpos : 0 < totalPotential ξ + lambdaSup G w * (boxSpikeEvents W ω t).card := by
    have hη_pos : 0 < totalPotential η := totalPotential_pos_iff.mpr hη0
    exact lt_of_lt_of_le (hη_pos.trans_le (totalPotential_le_of_le hηξ)) (Nat.le_add_right _ _)
  have hEsub : E₁ ⊆ E₂ := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hpS | hpL
    · exact Finset.mem_union_left _ hpS
    · obtain ⟨i, hi, n, hn, rfl, h0, hle⟩ := mem_etaBoxLeakEvents_iff.mp hpL
      exact Finset.mem_union_right _
        ((mem_boxLeakEvents_iff G w).mpr ⟨i, hi, 0, hKpos, n, hn, rfl, h0, hle⟩)
  let q : NeuronClockIndex V × ℕ → Bool := fun p ↦ decide (p ∈ E₁)
  change (let _ := lo; E₁.sort (· ≤ ·)).foldl (applyEtaBoxEvent G W) η ≤
    (let _ := lo; E₂.sort (· ≤ ·)).foldl (applyBoxEvent G w W) ξ
  rw [finset_sort_eq_filter_of_subset' lo hEsub]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (η' ξ' : NeuronConfig V),
      (∀ i, η' i ≤ 1) → η' ≤ ξ' →
      (∀ p ∈ l, q p = false → ∃ (i : V) (k n : ℕ), p = (.inr (i, k), n) ∧ 1 ≤ k) →
      (l.filter q).foldl (applyEtaBoxEvent G W) η' ≤
        l.foldl (applyBoxEvent G w W) ξ' := by
    intro l
    induction l with
    | nil => exact fun _ _ _ hle _ ↦ hle
    | cons p l ih =>
      intro η' ξ' hη'1 hle hout
      by_cases hqp : q p = true
      · simp only [List.filter_cons, hqp, ↓reduceIte, List.foldl_cons]
        rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
        · exact ih _ _ (etaSpikeJumpOn_le_one G W i hη'1)
            (etaSpikeJumpOn_le_spikeJumpOn G w W i hle)
            fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
        · exact ih _ _ (fun j ↦ (leakJump_le i k η' j).trans (hη'1 j)) (leakJump_mono i k hle)
            fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
      · have hqf : q p = false := Bool.eq_false_iff.mpr hqp
        simp only [List.filter_cons, hqp, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
        obtain ⟨i, k, n, rfl, hk⟩ := hout p List.mem_cons_self hqf
        have hstep : η' ≤ applyBoxEvent G w W ξ' (.inr (i, k), n) := by
          intro j
          rw [applyBoxEvent_inr, leakJump_apply]
          split_ifs with hc
          · rw [hc.2]
            have := hη'1 i
            omega
          · exact hle j
        exact ih _ _ hη'1 hstep fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
  refine hfold (E₂.sort (· ≤ ·)) η ξ h1 hηξ fun p hp hqf ↦ ?_
  have hpE₂ : p ∈ E₂ := (E₂.mem_sort (· ≤ ·)).mp hp
  have hpnot : p ∉ E₁ := fun hmem ↦ by simp [q, hmem] at hqf
  rcases Finset.mem_union.mp hpE₂ with hpS | hpL
  · exact absurd (Finset.mem_union_left _ hpS) hpnot
  · obtain ⟨i, hi, k, _, n, hn, rfl, h0, hle⟩ := (mem_boxLeakEvents_iff G w).mp hpL
    refine ⟨i, k, n, rfl, Nat.pos_of_ne_zero fun hk0 ↦ ?_⟩
    subst hk0
    exact hpnot (Finset.mem_union_right _
      (mem_etaBoxLeakEvents_iff.mpr ⟨i, hi, n, hn, rfl, h0, hle⟩))

end BinarySimulator

/-! ### Full-graph process `etaProcess`, stabilization, Markov restart, and coupling -/

section EtaProcessAndCoupling

private lemma pairwise_clockArrivalTime_sort {V : Type*} (γ : ℝ) (ω : NeuronClockSample V)
    (E : Finset (NeuronClockIndex V × ℕ)) :
    let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
    (E.sort (· ≤ ·)).Pairwise (fun p q ↦ clockArrivalTime γ ω p ≤ clockArrivalTime γ ω q) := by
  intro _
  classical
  refine (E.pairwise_sort (· ≤ ·)).imp ?_
  intro p q hpq
  let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  change neuronEventKey γ ω p ≤ neuronEventKey γ ω q at hpq
  rcases p with ⟨c₁, n₁⟩; rcases q with ⟨c₂, n₂⟩
  rcases c₁ with i₁ | ⟨i₁, k₁⟩ <;> rcases c₂ with i₂ | ⟨i₂, k₂⟩ <;>
    exact (Prod.Lex.toLex_le_toLex.mp hpq).elim le_of_lt (fun h ↦ le_of_eq h.1)

private lemma foldl_applyEtaBoxEvent_spikeReach {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (W : Finset V) (η : NeuronConfig V) (ω : NeuronClockSample V)
    (γ t : ℝ) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V) (s : ℝ),
      0 ≤ s → s ≤ t →
      l.Pairwise (fun p q ↦ clockArrivalTime γ ω p ≤ clockArrivalTime γ ω q) →
      (∀ p ∈ l, s ≤ clockArrivalTime γ ω p ∧ 0 < clockArrivalTime γ ω p ∧
        clockArrivalTime γ ω p ≤ t) →
      (∀ x ∈ ξ.support, ∃ u ∈ η.support, HasSpikePath G ω 0 u s x) →
      ∀ x ∈ (l.foldl (applyEtaBoxEvent G W) ξ).support,
        ∃ u ∈ η.support, HasSpikePath G ω 0 u t x := by
  intro l
  induction l with
  | nil =>
    intro ξ s _ hst _ _ hξ x hx
    obtain ⟨u, hu, hp⟩ := hξ x hx
    exact ⟨u, hu, hp.mono_right hst⟩
  | cons p l ih =>
    intro ξ s hs hst hpair hbounds hξ x hx
    have hp_b := hbounds p List.mem_cons_self
    have hp_pair := (List.pairwise_cons.mp hpair).1
    have hξ' : ∀ y ∈ (applyEtaBoxEvent G W ξ p).support,
        ∃ u ∈ η.support, HasSpikePath G ω 0 u (clockArrivalTime γ ω p) y := by
      intro y hy
      rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
      · simp only [applyEtaBoxEvent_inl] at hy
        rw [Finsupp.mem_support_iff, etaSpikeJumpOn_apply] at hy
        by_cases hi : i ∈ W ∧ 1 ≤ ξ i
        · simp only [hi, and_self, ↓reduceIte] at hy
          by_cases hyi : y = i
          · subst hyi; simp at hy
          · simp only [hyi, ↓reduceIte] at hy
            by_cases hym : y ∈ W ∩ G.neighborFinset i
            · obtain ⟨u, hu, hpi⟩ := hξ i (Finsupp.mem_support_iff.mpr (by omega))
              have hadj : G.Adj i y := (G.mem_neighborFinset i y).mp (Finset.mem_inter.mp hym).2
              exact ⟨u, hu, hpi.trans (.step n hp_b.2.1 hp_b.1 le_rfl hadj rfl
                (.refl y le_rfl))⟩
            · simp only [hym, ↓reduceIte] at hy
              obtain ⟨u, hu, hpy⟩ := hξ y (Finsupp.mem_support_iff.mpr hy)
              exact ⟨u, hu, hpy.mono_right hp_b.1⟩
        · simp only [hi, ↓reduceIte] at hy
          obtain ⟨u, hu, hpy⟩ := hξ y (Finsupp.mem_support_iff.mpr hy)
          exact ⟨u, hu, hpy.mono_right hp_b.1⟩
      · simp only [applyEtaBoxEvent_inr] at hy
        obtain ⟨u, hu, hpy⟩ := hξ y (support_leakJump_subset i k ξ hy)
        exact ⟨u, hu, hpy.mono_right hp_b.1⟩
    exact ih (applyEtaBoxEvent G W ξ p) (clockArrivalTime γ ω p) hp_b.2.1.le hp_b.2.2
      (List.pairwise_cons.mp hpair).2
      (fun q hq ↦ ⟨hp_pair q hq, (hbounds q (List.mem_cons_of_mem _ hq)).2⟩)
      hξ' x hx

private lemma etaBoxProcess_eq_of_spikeReach {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) {F W : Finset V} {η : NeuronConfig V}
    {ω : NeuronClockSample V} {t : ℝ}
    (hreach : ∀ v, (∃ u ∈ η.support, HasSpikePath G ω 0 u t v) → v ∈ F)
    (hKW : F ∪ F.biUnion (fun v ↦ G.neighborFinset v) ⊆ W) :
    etaBoxProcess G γ W η ω t =
      etaBoxProcess G γ (F ∪ F.biUnion fun v ↦ G.neighborFinset v) η ω t := by
  by_cases ht : t ≤ 0
  · rw [etaBoxProcess_of_nonpos G γ W η ω ht, etaBoxProcess_of_nonpos G γ _ η ω ht]
  have htpos : 0 ≤ t := (not_le.mp ht).le
  let K₁ := F ∪ F.biUnion fun v ↦ G.neighborFinset v
  change etaBoxProcess G γ W η ω t = etaBoxProcess G γ K₁ η ω t
  symm
  rw [etaBoxProcess_def, etaBoxProcess_def]
  let lo := neuronEventLinearOrder γ ω
  let E₁ := boxSpikeEvents K₁ ω t ∪ etaBoxLeakEvents γ K₁ ω t
  let E₂ := boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t
  have hEsub : E₁ ⊆ E₂ :=
    Finset.union_subset_union (boxSpikeEvents_subset_of_subset hKW ω t)
      (etaBoxLeakEvents_subset_of_subset γ hKW ω t)
  let q : NeuronClockIndex V × ℕ → Bool := fun p ↦ decide (p ∈ E₁)
  change (let _ := lo; E₁.sort (· ≤ ·)).foldl (applyEtaBoxEvent G K₁) η =
    (let _ := lo; E₂.sort (· ≤ ·)).foldl (applyEtaBoxEvent G W) η
  rw [finset_sort_eq_filter_of_subset' lo hEsub]
  have hfold : ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V) (s : ℝ),
      0 ≤ s → s ≤ t →
      l.Pairwise (fun p q ↦ clockArrivalTime γ ω p ≤ clockArrivalTime γ ω q) →
      (∀ p ∈ l, s ≤ clockArrivalTime γ ω p ∧ 0 < clockArrivalTime γ ω p ∧
        clockArrivalTime γ ω p ≤ t) →
      (∀ x ∈ ξ.support, ∃ u ∈ η.support, HasSpikePath G ω 0 u s x) →
      (∀ p ∈ l, q p = false → match p.1 with
        | .inl i => i ∉ K₁
        | .inr (i, _) => i ∉ K₁) →
      (l.filter q).foldl (applyEtaBoxEvent G K₁) ξ = l.foldl (applyEtaBoxEvent G W) ξ := by
    intro l
    induction l with
    | nil => exact fun _ _ _ _ _ _ _ _ ↦ rfl
    | cons p l ih =>
      intro ξ s hs hst hpair hbounds hξ hout
      have hp_b := hbounds p List.mem_cons_self
      have hp_pair := (List.pairwise_cons.mp hpair).1
      have hξ_sub : ξ.support ⊆ F := fun x hx ↦ by
        obtain ⟨u, hu, hp⟩ := hξ x hx
        exact hreach x ⟨u, hu, hp.mono_right hst⟩
      by_cases hqp : q p = true
      · simp only [List.filter_cons, hqp, ↓reduceIte, List.foldl_cons]
        rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
        · have hjump : etaSpikeJumpOn G K₁ i ξ = etaSpikeJumpOn G W i ξ := by
            by_cases h1 : 1 ≤ ξ i
            · have hiF : i ∈ F := hξ_sub (Finsupp.mem_support_iff.mpr (by omega))
              have hNK : G.neighborFinset i ⊆ K₁ := fun j hj ↦
                Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiF, hj⟩)
              have hNW : G.neighborFinset i ⊆ W := hNK.trans hKW
              have h1K : K₁ ∩ G.neighborFinset i = G.neighborFinset i :=
                Finset.inter_eq_right.mpr hNK
              have h1W : W ∩ G.neighborFinset i = G.neighborFinset i :=
                Finset.inter_eq_right.mpr hNW
              ext j
              rw [etaSpikeJumpOn_apply, etaSpikeJumpOn_apply]
              have hiK : i ∈ K₁ := Finset.mem_union_left _ hiF
              simp only [hiK, hKW hiK, h1, and_self, ↓reduceIte, h1K, h1W]
            · have h0 : ξ i = 0 := by omega
              rw [etaSpikeJumpOn_of_eq_zero G K₁ h0, etaSpikeJumpOn_of_eq_zero G W h0]
          rw [applyEtaBoxEvent_inl, applyEtaBoxEvent_inl, hjump]
          have hξ' : ∀ y ∈ (etaSpikeJumpOn G W i ξ).support,
              ∃ u ∈ η.support, HasSpikePath G ω 0 u (clockArrivalTime γ ω (.inl i, n)) y := by
            intro y hy
            rw [Finsupp.mem_support_iff, etaSpikeJumpOn_apply] at hy
            by_cases hi : i ∈ W ∧ 1 ≤ ξ i
            · simp only [hi, and_self, ↓reduceIte] at hy
              by_cases hyi : y = i
              · subst hyi; simp at hy
              · simp only [hyi, ↓reduceIte] at hy
                by_cases hym : y ∈ W ∩ G.neighborFinset i
                · obtain ⟨u, hu, hpi⟩ := hξ i (Finsupp.mem_support_iff.mpr (by omega))
                  have hadj : G.Adj i y := (G.mem_neighborFinset i y).mp (Finset.mem_inter.mp hym).2
                  exact ⟨u, hu, hpi.trans (.step n hp_b.2.1 hp_b.1 le_rfl hadj rfl
                    (.refl y le_rfl))⟩
                · simp only [hym, ↓reduceIte] at hy
                  obtain ⟨u, hu, hpy⟩ := hξ y (Finsupp.mem_support_iff.mpr hy)
                  exact ⟨u, hu, hpy.mono_right hp_b.1⟩
            · simp only [hi, ↓reduceIte] at hy
              obtain ⟨u, hu, hpy⟩ := hξ y (Finsupp.mem_support_iff.mpr hy)
              exact ⟨u, hu, hpy.mono_right hp_b.1⟩
          exact ih (etaSpikeJumpOn G W i ξ) (clockArrivalTime γ ω (.inl i, n))
            hp_b.2.1.le hp_b.2.2 (List.pairwise_cons.mp hpair).2
            (fun r hr ↦ ⟨hp_pair r hr, (hbounds r (List.mem_cons_of_mem _ hr)).2⟩)
            hξ' fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
        · have hξ' : ∀ y ∈ (leakJump i k ξ).support,
              ∃ u ∈ η.support,
                HasSpikePath G ω 0 u (clockArrivalTime γ ω (.inr (i, k), n)) y := by
            intro y hy
            obtain ⟨u, hu, hpy⟩ := hξ y (support_leakJump_subset i k ξ hy)
            exact ⟨u, hu, hpy.mono_right hp_b.1⟩
          exact ih (leakJump i k ξ) (clockArrivalTime γ ω (.inr (i, k), n))
            hp_b.2.1.le hp_b.2.2 (List.pairwise_cons.mp hpair).2
            (fun r hr ↦ ⟨hp_pair r hr, (hbounds r (List.mem_cons_of_mem _ hr)).2⟩)
            hξ' fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
      · have hqfalse : q p = false := Bool.eq_false_iff.mpr hqp
        simp only [List.filter_cons, hqp, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
        have hp_out := hout p List.mem_cons_self hqfalse
        have hnoop : applyEtaBoxEvent G W ξ p = ξ := by
          rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
          · have hi0 : ξ i = 0 := Finsupp.notMem_support_iff.mp fun h ↦
              hp_out (Finset.mem_union_left _ (hξ_sub h))
            rw [applyEtaBoxEvent_inl, etaSpikeJumpOn_of_eq_zero G W hi0]
          · have hi0 : ξ i = 0 := Finsupp.notMem_support_iff.mp fun h ↦
              hp_out (Finset.mem_union_left _ (hξ_sub h))
            rw [applyEtaBoxEvent_inr, leakJump_of_le i (by omega)]
        rw [hnoop]
        have hξ' : ∀ y ∈ ξ.support,
            ∃ u ∈ η.support, HasSpikePath G ω 0 u (clockArrivalTime γ ω p) y := fun y hy ↦ by
          obtain ⟨u, hu, hpy⟩ := hξ y hy
          exact ⟨u, hu, hpy.mono_right hp_b.1⟩
        exact ih ξ (clockArrivalTime γ ω p) hp_b.2.1.le hp_b.2.2
          (List.pairwise_cons.mp hpair).2
          (fun r hr ↦ ⟨hp_pair r hr, (hbounds r (List.mem_cons_of_mem _ hr)).2⟩)
          hξ' fun r hr ↦ hout r (List.mem_cons_of_mem _ hr)
  refine hfold (E₂.sort (· ≤ ·)) η 0 le_rfl htpos (pairwise_clockArrivalTime_sort γ ω E₂) ?_
    (fun x hx ↦ ⟨x, hx, .refl x le_rfl⟩) ?_
  · intro p hp
    have hpE := (E₂.mem_sort (· ≤ ·)).mp hp
    rcases Finset.mem_union.mp hpE with hpS | hpL
    · obtain ⟨i, _, n, _, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
      exact ⟨h0.le, h0, hle⟩
    · obtain ⟨i, _, n, _, rfl, h0, hle⟩ := mem_etaBoxLeakEvents_iff.mp hpL
      exact ⟨h0.le, h0, hle⟩
  · intro p hp hpq
    have hpE₂ : p ∈ E₂ := (E₂.mem_sort (· ≤ ·)).mp hp
    have hpnot : p ∉ E₁ := fun hmem ↦ by simp [q, hmem] at hpq
    rcases Finset.mem_union.mp hpE₂ with hpS | hpL
    · obtain ⟨i, _, n, hn, rfl, h0, hle⟩ := mem_boxSpikeEvents_iff.mp hpS
      intro hi1
      exact hpnot (Finset.mem_union_left _ (mem_boxSpikeEvents_iff.mpr ⟨i, hi1, n, hn, rfl, h0,
        hle⟩))
    · obtain ⟨i, _, n, hn, rfl, h0, hle⟩ := mem_etaBoxLeakEvents_iff.mp hpL
      intro hi1
      exact hpnot (Finset.mem_union_right _
        (mem_etaBoxLeakEvents_iff.mpr ⟨i, hi1, n, hn, rfl, h0, hle⟩))

/-- Full-graph auxiliary binary spiking process `η_t^{η, γ}` on a countable locally finite graph.
-/
def etaProcess {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V) [G.LocallyFinite]
    (γ : ℝ) (η : NeuronConfig V) (ω : NeuronClockSample V) (t : ℝ) : NeuronConfig V :=
  let B (n : ℕ) := etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t
  @dite _ (∃ N : ℕ, ∀ n ≥ N, B n = B N) (Classical.propDecidable _) (fun h ↦ B h.choose) (fun _ ↦ η)

/-- Definitional expansion of `etaProcess`. -/
theorem etaProcess_def {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) (ω : NeuronClockSample V) (t : ℝ) :
    etaProcess G γ η ω t =
      let B (n : ℕ) := etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t
      @dite _ (∃ N : ℕ, ∀ n ≥ N, B n = B N) (Classical.propDecidable _)
        (fun h ↦ B h.choose) (fun _ ↦ η) := by unfold etaProcess; rfl

/-- For `t ≤ 0`, `etaProcess` equals `η`. -/
theorem etaProcess_of_nonpos {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) (ω : NeuronClockSample V) {t : ℝ}
    (ht : t ≤ 0) : etaProcess G γ η ω t = η := by
  dsimp only [etaProcess]
  have hconst : ∀ n : ℕ, etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t = η :=
    fun n ↦ etaBoxProcess_of_nonpos G γ _ η ω ht
  have hex : ∃ N : ℕ, ∀ n ≥ N,
      etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t =
        etaBoxProcess G γ (canonExhaustion V N ∪ η.support) η ω t :=
    ⟨0, fun n _ ↦ by rw [hconst n, hconst 0]⟩
  rw [dite_eq_left hex, hconst]

/-- At `t = 0`, `etaProcess` equals `η`. -/
@[simp]
theorem etaProcess_zero {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) (ω : NeuronClockSample V) :
    etaProcess G γ η ω 0 = η :=
  etaProcess_of_nonpos G γ η ω le_rfl

/-- Starting from `0`, `etaProcess` stays `0`. -/
@[simp]
theorem etaProcess_zero_init {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (ω : NeuronClockSample V) (t : ℝ) :
    etaProcess G γ 0 ω t = 0 := by
  dsimp only [etaProcess]
  have h0 : ∀ n : ℕ,
      etaBoxProcess G γ (canonExhaustion V n ∪ (0 : NeuronConfig V).support) 0 ω t = 0 :=
    fun n ↦ etaBoxProcess_zero_init G γ _ ω t
  have hex : ∃ N : ℕ, ∀ n ≥ N,
      etaBoxProcess G γ (canonExhaustion V n ∪ (0 : NeuronConfig V).support) 0 ω t =
        etaBoxProcess G γ (canonExhaustion V N ∪ (0 : NeuronConfig V).support) 0 ω t :=
    ⟨0, fun n _ ↦ by rw [h0 n, h0 0]⟩
  rw [dite_eq_left hex, h0]

/-- `etaProcess` stays `{0, 1}`-valued whenever `η` is `{0, 1}`-valued. -/
theorem etaProcess_le_one {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) {η : NeuronConfig V} (hη : ∀ i, η i ≤ 1)
    (ω : NeuronClockSample V) (t : ℝ) (i : V) :
    etaProcess G γ η ω t i ≤ 1 := by
  rw [etaProcess_def]
  by_cases hex : ∃ N : ℕ, ∀ n ≥ N,
      etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t =
        etaBoxProcess G γ (canonExhaustion V N ∪ η.support) η ω t
  · rw [dite_eq_left hex]; exact etaBoxProcess_le_one G γ _ hη ω t i
  · rw [dite_eq_right hex]; exact hη i

private lemma etaProcess_eq_of_spikeReach {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (γ : ℝ) {F : Finset V} {η : NeuronConfig V}
    {ω : NeuronClockSample V} {t : ℝ}
    (hreach : ∀ v, (∃ u ∈ η.support, HasSpikePath G ω 0 u t v) → v ∈ F) :
    let K₁ := F ∪ F.biUnion fun v ↦ G.neighborFinset v
    etaProcess G γ η ω t = etaBoxProcess G γ K₁ η ω t ∧
      ∀ W : Finset V, K₁ ⊆ W → etaBoxProcess G γ W η ω t = etaBoxProcess G γ K₁ η ω t := by
  intro K₁
  have hstab : ∀ W : Finset V, K₁ ⊆ W →
      etaBoxProcess G γ W η ω t = etaBoxProcess G γ K₁ η ω t :=
    fun W hKW ↦ etaBoxProcess_eq_of_spikeReach G γ hreach hKW
  obtain ⟨N₀, hN₀⟩ := exists_subset_canonExhaustion K₁
  have hB : ∀ n ≥ N₀, etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t =
      etaBoxProcess G γ K₁ η ω t := fun n hn ↦
    hstab _ (hN₀.trans ((canonExhaustion_mono V hn).trans Finset.subset_union_left))
  have hex : ∃ N : ℕ, ∀ n ≥ N,
      etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t =
        etaBoxProcess G γ (canonExhaustion V N ∪ η.support) η ω t :=
    ⟨N₀, fun n hn ↦ (hB n hn).trans (hB N₀ le_rfl).symm⟩
  refine ⟨?_, hstab⟩
  dsimp only [etaProcess]
  rw [dite_eq_left hex]
  let m := max hex.choose N₀
  exact (hex.choose_spec m (le_max_left _ _)).symm.trans (hB m (le_max_right _ _))

/-- Almost surely under `neuronGraphicalMeasure V`, the finite-box binary simulators stabilize
simultaneously for all `t ≤ T` to `etaProcess`. -/
theorem ae_eventually_etaBoxProcess_eq_etaProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ)
    (γ : ℝ) (η : NeuronConfig V) (T : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T,
      etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t = etaProcess G γ η ω t := by
  filter_upwards [ae_finite_spikeReach G hdeg η.support (max T 0)] with ω hfin
  let F := hfin.toFinset ∪ η.support
  let K₁ := F ∪ F.biUnion fun v ↦ G.neighborFinset v
  obtain ⟨N, hN⟩ := exists_subset_canonExhaustion K₁
  refine ⟨N, fun n hn t ht ↦ ?_⟩
  have hreach : ∀ v, (∃ u ∈ η.support, HasSpikePath G ω 0 u t v) → v ∈ F := by
    rintro v ⟨u, hu, hp⟩
    exact Finset.mem_union_left _ (hfin.mem_toFinset.mpr
      ⟨u, hu, hp.mono_right (ht.trans (le_max_left T 0))⟩)
  obtain ⟨hnp, hstab⟩ := etaProcess_eq_of_spikeReach G γ hreach
  rw [hnp, hstab _ (hN.trans ((canonExhaustion_mono V hn).trans Finset.subset_union_left))]

/-- Simultaneous non-explosion stabilization for `etaProcess` across all initial configurations and
time horizons. -/
theorem ae_forall_eventually_etaBoxProcess_eq_etaProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) (T : ℝ),
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ T,
        etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t = etaProcess G γ η ω t := by
  have hall : ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ (η : NeuronConfig V) (k : ℕ),
      ∃ N : ℕ, ∀ n ≥ N, ∀ t ≤ (k : ℝ),
        etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t = etaProcess G γ η ω t :=
    ae_all_iff.mpr fun η ↦ ae_all_iff.mpr fun k ↦
      ae_eventually_etaBoxProcess_eq_etaProcess G hdeg γ η (k : ℝ)
  filter_upwards [hall] with ω hω η T
  obtain ⟨k, hk⟩ := exists_nat_ge T
  obtain ⟨N, hN⟩ := hω η k
  exact ⟨N, fun n hn t ht ↦ hN n hn t (ht.trans hk)⟩

/-- Monotonicity of `etaProcess` in the initial `{0, 1}`-valued configuration whenever both
finite-box approximations stabilize. -/
theorem etaProcess_mono_init {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) {η₁ η₂ : NeuronConfig V} (h1 : ∀ i, η₁ i ≤ 1) (hη : η₁ ≤ η₂)
    (ω : NeuronClockSample V) (t : ℝ)
    (h₁ : ∃ N₁ : ℕ, ∀ n ≥ N₁,
      etaBoxProcess G γ (canonExhaustion V n ∪ η₁.support) η₁ ω t = etaProcess G γ η₁ ω t)
    (h₂ : ∃ N₂ : ℕ, ∀ n ≥ N₂,
      etaBoxProcess G γ (canonExhaustion V n ∪ η₂.support) η₂ ω t = etaProcess G γ η₂ ω t) :
    etaProcess G γ η₁ ω t ≤ etaProcess G γ η₂ ω t := by
  obtain ⟨N₁, hN₁⟩ := h₁
  obtain ⟨N₂, hN₂⟩ := h₂
  let N := max N₁ N₂
  rw [← hN₁ N (le_max_left _ _), ← hN₂ N (le_max_right _ _)]
  have hbox : canonExhaustion V N ∪ η₁.support ⊆ canonExhaustion V N ∪ η₂.support :=
    Finset.union_subset_union_right (Finsupp.support_mono hη)
  exact (etaBoxProcess_mono_box G γ hbox h1 Finset.subset_union_right ω t).trans
    (etaBoxProcess_mono_init G γ _ h1 hη ω t)

/-- Almost-sure initial-configuration monotonicity of `etaProcess` across `{0, 1}`-valued initial
configurations. -/
theorem ae_etaProcess_mono_init {V : Type*} [DecidableEq V] [Countable V] (G : SimpleGraph V)
    [G.LocallyFinite] {Δ : ℕ} (hdeg : ∀ v : V, G.degree v ≤ Δ) (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ ⦃η₁ η₂ : NeuronConfig V⦄,
      (∀ i, η₁ i ≤ 1) → η₁ ≤ η₂ → ∀ t : ℝ,
      etaProcess G γ η₁ ω t ≤ etaProcess G γ η₂ ω t := by
  filter_upwards [ae_forall_eventually_etaBoxProcess_eq_etaProcess G hdeg γ] with ω hω η₁ η₂
    h1 hη t
  obtain ⟨N₁, hN₁⟩ := hω η₁ t
  obtain ⟨N₂, hN₂⟩ := hω η₂ t
  exact etaProcess_mono_init G γ h1 hη ω t
    ⟨N₁, fun n hn ↦ hN₁ n hn t le_rfl⟩ ⟨N₂, fun n hn ↦ hN₂ n hn t le_rfl⟩

/-- **Monotone Coupling `\eqref{d1}`**: almost surely under `neuronGraphicalMeasure V`,
for all `{0, 1}`-valued `η ≤ ξ` and all `t ≥ 0`, `etaProcess G γ η ω t ≤ neuronProcess G w γ ξ ω t`.
-/
theorem ae_etaProcess_le_neuronProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) [IsValidWeightMatrix G w] (γ : ℝ) :
    ∀ᵐ ω ∂(neuronGraphicalMeasure V), ∀ ⦃η ξ : NeuronConfig V⦄,
      (∀ i, η i ≤ 1) → η ≤ ξ → ∀ t : ℝ, 0 ≤ t →
      etaProcess G γ η ω t ≤ neuronProcess G w γ ξ ω t := by
  have hdeg := degree_le_lambdaSup (G := G) (w := w)
  filter_upwards [ae_forall_eventually_etaBoxProcess_eq_etaProcess G hdeg γ,
    ae_forall_eventually_boxNeuronProcess_eq_neuronProcess G w hdeg γ] with ω hηs hξs η ξ
      h1 hηξ t _
  obtain ⟨N₁, hN₁⟩ := hηs η t
  obtain ⟨N₂, hN₂⟩ := hξs ξ t
  let N := max N₁ N₂
  rw [← hN₁ N (le_max_left _ _) t le_rfl, ← hN₂ N (le_max_right _ _) t le_rfl]
  have hbox : canonExhaustion V N ∪ η.support ⊆ canonExhaustion V N ∪ ξ.support :=
    Finset.union_subset_union_right (Finsupp.support_mono hηξ)
  exact (etaBoxProcess_mono_box G γ hbox h1 Finset.subset_union_right ω t).trans
    (etaBoxProcess_le_boxNeuronProcess G w γ _ h1 hηξ ω t)

/-! ### Measurability, Markov restart, right-continuity, and zero absorption for `etaProcess` -/

section EtaProperties

private lemma measurableSet_etaEventKey_le {V : Type*} (γ : ℝ)
    (p q : NeuronClockIndex V × ℕ) :
    MeasurableSet {ω : NeuronClockSample V |
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
      p ≤ q} := by
  let tag : NeuronClockIndex V × ℕ → Bool ×ₗ (V ×ₗ (ℕ ×ₗ ℕ))
    | (.inl i, n) => toLex (false, toLex (i, toLex (0, n)))
    | (.inr (i, k), n) => toLex (true, toLex (i, toLex (k, n)))
  have hle_iff (ω : NeuronClockSample V) :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω; p ≤ q) ↔
        clockArrivalTime γ ω p < clockArrivalTime γ ω q ∨
          (clockArrivalTime γ ω p = clockArrivalTime γ ω q ∧
            let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
            tag p ≤ tag q) := by
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    have hkey (r : NeuronClockIndex V × ℕ) :
        neuronEventKey γ ω r = toLex (clockArrivalTime γ ω r, tag r) := by
      rcases r with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
    change neuronEventKey γ ω p ≤ neuronEventKey γ ω q ↔ _
    rw [hkey p, hkey q]
    exact Prod.Lex.toLex_le_toLex
  have hmeas_arr (r : NeuronClockIndex V × ℕ) :
      Measurable fun ω : NeuronClockSample V ↦ clockArrivalTime γ ω r := by
    rcases r with ⟨c, n⟩; rcases c with i | ⟨i, k⟩
    · exact (measurable_streamArrival 1 n).comp (measurable_pi_apply (Sum.inl i))
    · exact (measurable_streamArrival γ n).comp (measurable_pi_apply (Sum.inr (i, k)))
  have heq : {ω : NeuronClockSample V |
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω; p ≤ q} =
      {ω | clockArrivalTime γ ω p < clockArrivalTime γ ω q} ∪
        ({ω | clockArrivalTime γ ω p = clockArrivalTime γ ω q} ∩
          {ω | let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
               tag p ≤ tag q}) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff]; exact hle_iff ω
  exact (congrArg MeasurableSet heq).mpr ((measurableSet_lt (hmeas_arr p) (hmeas_arr q)).union
    ((measurableSet_eq_fun (hmeas_arr p) (hmeas_arr q)).inter (MeasurableSet.const _)))

private lemma measurableSet_mem_boxSpikeEvents_eta {V : Type*} [DecidableEq V] (W : Finset V)
    (t : ℝ) (i : ↥W) (n : ℕ) :
    MeasurableSet {ω : NeuronClockSample V | (.inl i.1, n) ∈ boxSpikeEvents W ω t} := by
  have heq : {ω : NeuronClockSample V | (.inl i.1, n) ∈ boxSpikeEvents W ω t} =
      {ω | n < renewalCountNat streamCoord t.toNNReal (ω (.inl i.1))} ∩
        {ω | 0 < streamArrival 1 n (ω (.inl i.1))} ∩
        {ω | streamArrival 1 n (ω (.inl i.1)) ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_boxSpikeEvents_iff, Set.mem_inter_iff]
    constructor
    · rintro ⟨j, _, m, hm, hEq, h0, hle⟩
      have h1 : j = i.1 := (Sum.inl.inj (Prod.mk.inj hEq).1).symm
      have h2 : m = n := (Prod.mk.inj hEq).2.symm
      subst h1; subst h2; exact ⟨⟨hm, h0⟩, hle⟩
    · rintro ⟨⟨hm, h0⟩, hle⟩
      exact ⟨i.1, i.2, n, hm, rfl, h0, hle⟩
  rw [heq]
  have hrc : Measurable fun ω : NeuronClockSample V ↦
      renewalCountNat streamCoord t.toNNReal (ω (.inl i.1)) :=
    (measurable_renewalCountNat measurable_streamCoord t.toNNReal).comp
      (measurable_pi_apply (Sum.inl i.1))
  have har : Measurable fun ω : NeuronClockSample V ↦ streamArrival 1 n (ω (.inl i.1)) :=
    (measurable_streamArrival 1 n).comp (measurable_pi_apply (Sum.inl i.1))
  exact ((measurableSet_lt measurable_const hrc).inter
    (measurableSet_lt measurable_const har)).inter (measurableSet_le har measurable_const)

private lemma measurableSet_mem_etaBoxLeakEvents {V : Type*} [DecidableEq V] (γ : ℝ)
    (W : Finset V) (t : ℝ) (i : ↥W) (n : ℕ) :
    MeasurableSet {ω : NeuronClockSample V | (.inr (i.1, 0), n) ∈ etaBoxLeakEvents γ W ω t} := by
  have heq : {ω : NeuronClockSample V | (.inr (i.1, 0), n) ∈ etaBoxLeakEvents γ W ω t} =
      {ω | n < renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i.1, 0)))} ∩
        {ω | 0 < streamArrival γ n (ω (.inr (i.1, 0)))} ∩
        {ω | streamArrival γ n (ω (.inr (i.1, 0))) ≤ t} := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_etaBoxLeakEvents_iff, Set.mem_inter_iff]
    constructor
    · rintro ⟨j, _, m, hm, hEq, h0, hle⟩
      have h1 : j = i.1 := (Prod.mk.inj (Sum.inr.inj (Prod.mk.inj hEq).1)).1.symm
      have h2 : m = n := (Prod.mk.inj hEq).2.symm
      subst h1; subst h2; exact ⟨⟨hm, h0⟩, hle⟩
    · rintro ⟨⟨hm, h0⟩, hle⟩
      exact ⟨i.1, i.2, n, hm, rfl, h0, hle⟩
  rw [heq]
  have hrc : Measurable fun ω : NeuronClockSample V ↦
      renewalCountNat streamCoord (γ * t).toNNReal (ω (.inr (i.1, 0))) :=
    (measurable_renewalCountNat measurable_streamCoord (γ * t).toNNReal).comp
      (measurable_pi_apply (Sum.inr (i.1, 0)))
  have har : Measurable fun ω : NeuronClockSample V ↦
      streamArrival γ n (ω (.inr (i.1, 0))) :=
    (measurable_streamArrival γ n).comp (measurable_pi_apply (Sum.inr (i.1, 0)))
  exact ((measurableSet_lt measurable_const hrc).inter
    (measurableSet_lt measurable_const har)).inter (measurableSet_le har measurable_const)

private lemma exists_list_map_eq' {α β : Type*} (f : α → β) :
    ∀ s : List β, (∀ p ∈ s, ∃ c : α, f c = p) → ∃ l : List α, l.map f = s
  | [], _ => ⟨[], rfl⟩
  | p :: ps, h => by
    obtain ⟨c, hc⟩ := h p List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_list_map_eq' f ps fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    exact ⟨c :: l', by simp [hc, hl']⟩

private lemma measurableSet_list_biInter' {α β : Type*} [MeasurableSpace α]
    (s : List β) (P : β → Set α) (hP : ∀ b ∈ s, MeasurableSet (P b)) :
    MeasurableSet (⋂ b ∈ s, P b) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have heq : (⋂ b ∈ (a :: s), P b) = P a ∩ ⋂ b ∈ s, P b := by ext x; simp
    rw [heq]
    exact (hP a List.mem_cons_self).inter (ih fun b hb ↦ hP b (List.mem_cons_of_mem _ hb))

private lemma sort_eq_map_of_list' {α β : Type*} (lo : LinearOrder β)
    (E : Finset β) (f : α → β) (hf : Function.Injective f) (l : List α)
    (hnd : l.Nodup) (hin : ∀ c ∈ l, f c ∈ E) (hout : ∀ p ∈ E, ∃ c ∈ l, f c = p)
    (hpair : l.Pairwise fun c₁ c₂ ↦ f c₁ ≤ f c₂) :
    E.sort (· ≤ ·) = l.map f := by
  classical
  have hnd' : (l.map f).Nodup := hnd.map hf
  have hpair' : (l.map f).Pairwise (· ≤ ·) := List.pairwise_map.mpr hpair
  have hto : (l.map f).toFinset = E := by
    ext p
    simp only [List.mem_toFinset, List.mem_map]
    exact ⟨fun ⟨c, hc, hfc⟩ ↦ hfc ▸ hin c hc, hout p⟩
  rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) hnd').mpr hpair'

/-- Measurability of `{ω | etaBoxProcess G γ W η ω t = ξ}`. -/
theorem measurableSet_eq_etaBoxProcess {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (γ : ℝ) (W : Finset V) (η : NeuronConfig V) (t : ℝ)
    (ξ : NeuronConfig V) :
    MeasurableSet {ω : NeuronClockSample V | etaBoxProcess G γ W η ω t = ξ} := by
  let C := (↥W × ℕ) ⊕ (↥W × ℕ)
  let _ : Countable C := inferInstance
  let _ : Countable (List C) := inferInstance
  let toEv : C → NeuronClockIndex V × ℕ
    | .inl (i, n) => (.inl i.1, n)
    | .inr (i, n) => (.inr (i.1, 0), n)
  have htoEv_inj : Function.Injective toEv := by
    intro a b h
    rcases a with ⟨i₁, n₁⟩ | ⟨i₁, n₁⟩ <;> rcases b with ⟨i₂, n₂⟩ | ⟨i₂, n₂⟩
    · simp only [toEv, Sum.inl.injEq, Prod.mk.injEq, Subtype.coe_inj] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · simp only [toEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [toEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [toEv, Sum.inr.injEq, Prod.mk.injEq, Subtype.coe_inj] at h
      rcases h with ⟨⟨rfl, _⟩, rfl⟩; rfl
  let E (ω : NeuronClockSample V) := boxSpikeEvents W ω t ∪ etaBoxLeakEvents γ W ω t
  let SortMatch (l : List C) : Set (NeuronClockSample V) :=
    {ω | l.Nodup ∧ (∀ c ∈ l, toEv c ∈ E ω) ∧ (∀ c : C, toEv c ∈ E ω → c ∈ l) ∧
      l.Pairwise fun c₁ c₂ ↦
        let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
        toEv c₁ ≤ toEv c₂}
  have hSortMatch_meas (l : List C) : MeasurableSet (SortMatch l) := by
    have hmem_meas (c : C) : MeasurableSet {ω : NeuronClockSample V | toEv c ∈ E ω} := by
      rcases c with ⟨i, n⟩ | ⟨i, n⟩
      · have : {ω | toEv (.inl (i, n)) ∈ E ω} = {ω | (.inl i.1, n) ∈ boxSpikeEvents W ω t} := by
          ext ω; simp only [Set.mem_ofPred_eq, E, Finset.mem_union, toEv]
          constructor
          · intro h
            rcases h with hS | hL
            · exact hS
            · obtain ⟨_, _, _, _, hEq, _⟩ := mem_etaBoxLeakEvents_iff.mp hL; cases hEq
          · exact Or.inl
        rw [this]; exact measurableSet_mem_boxSpikeEvents_eta W t i n
      · have : {ω | toEv (.inr (i, n)) ∈ E ω} =
            {ω | (.inr (i.1, 0), n) ∈ etaBoxLeakEvents γ W ω t} := by
          ext ω; simp only [Set.mem_ofPred_eq, E, Finset.mem_union, toEv]
          constructor
          · intro h
            rcases h with hS | hL
            · obtain ⟨_, _, _, _, hEq, _⟩ := mem_boxSpikeEvents_iff.mp hS; cases hEq
            · exact hL
          · exact Or.inr
        rw [this]; exact measurableSet_mem_etaBoxLeakEvents γ W t i n
    have hpair_meas : MeasurableSet {ω : NeuronClockSample V |
        l.Pairwise fun c₁ c₂ ↦
          let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
          toEv c₁ ≤ toEv c₂} := by
      induction l with
      | nil => simp
      | cons a l' ih =>
        have : {ω : NeuronClockSample V |
            (a :: l').Pairwise fun c₁ c₂ ↦
              let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
              toEv c₁ ≤ toEv c₂} =
            (⋂ b ∈ l', {ω |
              let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
              toEv a ≤ toEv b}) ∩
            {ω | l'.Pairwise fun c₁ c₂ ↦
              let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
              toEv c₁ ≤ toEv c₂} := by
          ext ω; simp only [Set.mem_ofPred_eq, List.pairwise_cons, Set.mem_inter_iff,
            Set.mem_iInter]
        rw [this]
        exact (measurableSet_list_biInter' l' _ fun b _ ↦
          measurableSet_etaEventKey_le γ (toEv a) (toEv b)).inter ih
    have heq : SortMatch l =
        {ω | l.Nodup} ∩ (⋂ c ∈ l, {ω | toEv c ∈ E ω}) ∩
          (⋂ c : C, {ω | toEv c ∈ E ω → c ∈ l}) ∩
          {ω | l.Pairwise fun c₁ c₂ ↦
            let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
            toEv c₁ ≤ toEv c₂} := by
      ext ω; simp [SortMatch, and_assoc]
    rw [heq]
    refine (((MeasurableSet.const _).inter
      (measurableSet_list_biInter' l _ fun c _ ↦ hmem_meas c)).inter
      (MeasurableSet.iInter fun c ↦ ?_)).inter hpair_meas
    by_cases hcl : c ∈ l
    · have : {ω : NeuronClockSample V | toEv c ∈ E ω → c ∈ l} = Set.univ := by
        ext ω; simp [hcl]
      rw [this]; exact MeasurableSet.univ
    · have : {ω : NeuronClockSample V | toEv c ∈ E ω → c ∈ l} =
          {ω : NeuronClockSample V | toEv c ∈ E ω}ᶜ := by
        ext ω; simp [hcl]
      rw [this]; exact (hmem_meas c).compl
  have hbox_eq : {ω : NeuronClockSample V | etaBoxProcess G γ W η ω t = ξ} =
      ⋃ l : {l : List C // (l.map toEv).foldl (applyEtaBoxEvent G W) η = ξ},
        SortMatch l.1 := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hξ
      let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
      have hin_range : ∀ p ∈ (E ω).sort (· ≤ ·), ∃ c : C, toEv c = p := by
        intro p hp
        rcases Finset.mem_union.mp ((Finset.mem_sort _).mp hp) with hpS | hpL
        · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
          exact ⟨.inl (⟨i, hi⟩, n), rfl⟩
        · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_etaBoxLeakEvents_iff.mp hpL
          exact ⟨.inr (⟨i, hi⟩, n), rfl⟩
      obtain ⟨l, hl⟩ := exists_list_map_eq' toEv ((E ω).sort (· ≤ ·)) hin_range
      refine ⟨l, ?_, ?_⟩
      · rw [etaBoxProcess_def] at hξ; rwa [hl]
      · refine ⟨?_, ?_, ?_, ?_⟩
        · exact ((hl ▸ (E ω).sort_nodup (· ≤ ·)) : (l.map toEv).Nodup).of_map _
        · intro c hc; rw [← Finset.mem_sort (· ≤ ·), ← hl]; exact List.mem_map_of_mem hc
        · intro c hc
          rw [← Finset.mem_sort (· ≤ ·), ← hl, List.mem_map] at hc
          obtain ⟨c', hc', heq⟩ := hc
          rwa [htoEv_inj heq] at hc'
        · have hp := (E ω).pairwise_sort (· ≤ ·)
          rw [← hl] at hp
          exact (List.pairwise_map.mp hp).imp fun h ↦ h
    · rintro ⟨l, hfold, hnd, hin, hout, hpair⟩
      have hsort := sort_eq_map_of_list' (neuronEventLinearOrder γ ω) (E ω) toEv htoEv_inj l hnd hin
        (fun p hp ↦ by
          rcases Finset.mem_union.mp hp with hpS | hpL
          · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
            exact ⟨.inl (⟨i, hi⟩, n), hout _ hp, rfl⟩
          · obtain ⟨i, hi, n, _, rfl, _⟩ := mem_etaBoxLeakEvents_iff.mp hpL
            exact ⟨.inr (⟨i, hi⟩, n), hout _ hp, rfl⟩)
        hpair
      rw [etaBoxProcess_def]; dsimp only; rwa [hsort]
  rw [hbox_eq]
  exact MeasurableSet.iUnion fun l ↦ hSortMatch_meas l.1

/-- Measurability of `{ω | etaProcess G γ η ω t = ξ}`. -/
theorem measurableSet_eq_etaProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) (t : ℝ)
    (ξ : NeuronConfig V) :
    MeasurableSet {ω : NeuronClockSample V | etaProcess G γ η ω t = ξ} := by
  classical
  let B (n : ℕ) (ω : NeuronClockSample V) :=
    etaBoxProcess G γ (canonExhaustion V n ∪ η.support) η ω t
  let Stab (ω : NeuronClockSample V) : Prop := ∃ N : ℕ, ∀ n ≥ N, B n ω = B N ω
  have hB_meas (n : ℕ) (ζ : NeuronConfig V) : MeasurableSet {ω | B n ω = ζ} :=
    measurableSet_eq_etaBoxProcess G γ _ η t ζ
  have hB_eq_meas (m n : ℕ) : MeasurableSet {ω | B m ω = B n ω} := by
    have : {ω | B m ω = B n ω} = ⋃ ζ : NeuronConfig V, ({ω | B m ω = ζ} ∩ {ω | B n ω = ζ}) := by
      ext ω; simp [eq_comm]
    rw [this]; exact MeasurableSet.iUnion fun ζ ↦ (hB_meas m ζ).inter (hB_meas n ζ)
  have hStab_meas : MeasurableSet {ω | Stab ω} := by
    have : {ω | Stab ω} = ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), {ω | B n ω = B N ω} := by
      ext ω; simp [Stab]
    rw [this]
    exact MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
      hB_eq_meas n N
  have hStab_lim : {ω | Stab ω ∧ etaProcess G γ η ω t = ξ} =
      {ω | Stab ω} ∩ ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), {ω | B n ω = ξ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨hS, hξ⟩
      refine ⟨hS, hS.choose, fun n hn ↦ ?_⟩
      have hnp : etaProcess G γ η ω t = B hS.choose ω := by
        rw [etaProcess_def]; exact dite_eq_left hS
      rw [← hξ, hnp]
      exact hS.choose_spec n hn
    · rintro ⟨hS, N, hN⟩
      refine ⟨hS, ?_⟩
      have hnp : etaProcess G γ η ω t = B hS.choose ω := by
        rw [etaProcess_def]; exact dite_eq_left hS
      let m := max hS.choose N
      rw [hnp, ← hS.choose_spec m (le_max_left _ _), hN m (le_max_right _ _)]
  have heq : {ω | etaProcess G γ η ω t = ξ} =
      ({ω | Stab ω} ∩ ⋃ N : ℕ, ⋂ (n : ℕ) (_ : N ≤ n), {ω | B n ω = ξ}) ∪
        ({ω | Stab ω}ᶜ ∩ {ω | η = ξ}) := by
    ext ω
    by_cases hS : Stab ω
    · have h1 : ω ∈ {ω | Stab ω ∧ etaProcess G γ η ω t = ξ} ↔ etaProcess G γ η ω t = ξ := by
        simp [hS]
      simp only [Set.mem_ofPred_eq]
      rw [← h1, hStab_lim]; simp [hS]
    · have hnp : etaProcess G γ η ω t = η := by rw [etaProcess_def]; exact dite_eq_right hS
      simp [hS, hnp]
  rw [heq]
  exact (hStab_meas.inter (MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ hB_meas n ξ)).union
    (hStab_meas.compl.inter (MeasurableSet.const _))

/-- Any observable evaluated on `etaProcess` is measurable on countable graphs. -/
theorem measurable_comp_etaProcess {V β : Type*} [DecidableEq V] [Countable V]
    [MeasurableSpace β] (G : SimpleGraph V) [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V)
    (t : ℝ) (f : NeuronConfig V → β) :
    Measurable fun ω : NeuronClockSample V ↦ f (etaProcess G γ η ω t) := by
  intro s _
  have heq : (fun ω ↦ f (etaProcess G γ η ω t)) ⁻¹' s =
      ⋃ ξ : {ξ : NeuronConfig V // f ξ ∈ s},
        {ω : NeuronClockSample V | etaProcess G γ η ω t = ξ.1} := by
    ext ω; simp
  rw [heq]
  exact MeasurableSet.iUnion fun ξ ↦ measurableSet_eq_etaProcess G γ η t ξ.1

/-- Coordinate potential `ω ↦ etaProcess G γ η ω t v` is measurable. -/
theorem measurable_etaProcess_apply {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) (t : ℝ) (v : V) :
    Measurable fun ω : NeuronClockSample V ↦ etaProcess G γ η ω t v :=
  measurable_comp_etaProcess G γ η t fun ξ ↦ ξ v

/-- Total potential `ω ↦ totalPotential (etaProcess G γ η ω t)` is measurable. -/
theorem measurable_totalPotential_etaProcess {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (γ : ℝ) (η : NeuronConfig V) (t : ℝ) :
    Measurable fun ω : NeuronClockSample V ↦ totalPotential (etaProcess G γ η ω t) :=
  measurable_comp_etaProcess G γ η t totalPotential


end EtaProperties

end EtaProcessAndCoupling

end Papers.arxiv_2102_03416
