module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudeep Salgia, Qing Zhao, Lang Tong, "As
   Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing", arXiv:2110.06325,
   https://arxiv.org/abs/2110.06325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.ProductMeasure
public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Discrete Definitions and Sequential Coincidence Test (SCT)

Core discrete hypothesis-testing definitions, the Sequential Coincidence Test (Algorithm 1), and
the empirical alternating distribution family from S. Salgia, Q. Zhao, and L. Tong, "As Easy as
ABC: Adaptive Binning Coincidence Test for Uniformity Testing" (`arXiv:2110.06325v1`).

## Main declarations

- `Papers.arxiv_2110_06325.firstRejectEpoch`: earliest epoch in `{1, ..., κ}` triggering a
  rejection predicate, or `κ + 1` otherwise.
- `Papers.arxiv_2110_06325.discreteAltSet`: composite alternative set `C(ε)` of discrete
  distributions on `Fin m` at total variation distance strictly exceeding `ε` from uniform.
- `Papers.arxiv_2110_06325.coincidenceCount`: coincidence statistic `K₁(S)` counting symbols
  appearing exactly once in a finite sample tuple.
- `Papers.arxiv_2110_06325.expectedUniformCoincidence`: expected coincidence `c_u(n)` under
  i.i.d. uniform sampling on `Fin m`.
- `Papers.arxiv_2110_06325.sctDecision`, `Papers.arxiv_2110_06325.sctSampleCount`: Sequential
  Coincidence Test (Algorithm 1) decision and random stopping sample count on i.i.d. streams.
- `Papers.arxiv_2110_06325.simAltPMF`: explicit alternating discrete distribution family `p^γ`
  at `ℓ₁` distance `γ` from uniform.

## Source correspondence

- `discrete_distributions.tex` (`\label{sec:discrete}`, `\label{sub:discrete_prob_des}`,
  `\label{sub:sct_des}`, `\label{alg:SCT}`, `\label{thm:sct_samp_complexity}`) and
  `simulations.tex` of `arXiv:2110.06325v1`.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2110_06325

/-! ### Stopping-Epoch Helpers -/

/-- Earliest epoch `k ∈ {1, ..., κ}` at which `P k ω` holds, or `κ + 1` if none triggers. -/
def firstRejectEpoch {Ω : Type*} (κ : ℕ) (P : ℕ → Ω → Prop) (ω : Ω) : ℕ :=
  sInf ({k : ℕ | 1 ≤ k ∧ k ≤ κ ∧ P k ω} ∪ {κ + 1})

/-- Definitional unfolding of `firstRejectEpoch`. -/
lemma firstRejectEpoch_def {Ω : Type*} (κ : ℕ) (P : ℕ → Ω → Prop) (ω : Ω) :
    firstRejectEpoch κ P ω = sInf ({k : ℕ | 1 ≤ k ∧ k ≤ κ ∧ P k ω} ∪ {κ + 1}) := by rfl

/-- `firstRejectEpoch κ P ω ≤ κ` iff some epoch `k ∈ Finset.Icc 1 κ` satisfies `P k ω`. -/
lemma firstRejectEpoch_le_iff {Ω : Type*} {κ : ℕ} {P : ℕ → Ω → Prop} {ω : Ω} :
    firstRejectEpoch κ P ω ≤ κ ↔ ∃ k ∈ Finset.Icc 1 κ, P k ω := by
  rw [firstRejectEpoch_def]
  constructor
  · intro hle
    have hne : ({k : ℕ | 1 ≤ k ∧ k ≤ κ ∧ P k ω} ∪ {κ + 1}).Nonempty := ⟨κ + 1, Or.inr rfl⟩
    rcases Nat.sInf_mem hne with ⟨hk1, hkκ, hpk⟩ | hlast
    · exact ⟨_, Finset.mem_Icc.mpr ⟨hk1, hkκ⟩, hpk⟩
    · rw [mem_singleton_iff] at hlast
      omega
  · rintro ⟨k, hk, hpk⟩
    rw [Finset.mem_Icc] at hk
    have hmem : k ∈ {k : ℕ | 1 ≤ k ∧ k ≤ κ ∧ P k ω} ∪ {κ + 1} := Or.inl ⟨hk.1, hk.2, hpk⟩
    exact (Nat.sInf_le hmem).trans hk.2

/-- Upper bound `firstRejectEpoch κ P ω ≤ κ + 1`. -/
lemma firstRejectEpoch_le_succ {Ω : Type*} {κ : ℕ} {P : ℕ → Ω → Prop} {ω : Ω} :
    firstRejectEpoch κ P ω ≤ κ + 1 := by
  rw [firstRejectEpoch_def]
  exact Nat.sInf_le (Or.inr rfl)

/-- Upper bound `firstRejectEpoch κ P ω ≤ k` whenever `1 ≤ k ≤ κ` and `P k ω`. -/
lemma firstRejectEpoch_le_of_holds {Ω : Type*} {κ : ℕ} {P : ℕ → Ω → Prop} {ω : Ω}
    {k : ℕ} (hk1 : 1 ≤ k) (hkκ : k ≤ κ) (hpk : P k ω) :
    firstRejectEpoch κ P ω ≤ k := by
  rw [firstRejectEpoch_def]
  exact Nat.sInf_le (Or.inl ⟨hk1, hkκ, hpk⟩)

/-- If `firstRejectEpoch κ P ω = k ≤ κ`, then `P k ω` holds. -/
lemma firstRejectEpoch_holds_of_eq {Ω : Type*} {κ : ℕ} {P : ℕ → Ω → Prop} {ω : Ω}
    {k : ℕ} (hk : k ≤ κ) (heq : firstRejectEpoch κ P ω = k) : P k ω := by
  have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ κ ∧ P j ω} ∪ {κ + 1}).Nonempty := ⟨κ + 1, Or.inr rfl⟩
  have hmem := Nat.sInf_mem hne
  have heq' : sInf ({j : ℕ | 1 ≤ j ∧ j ≤ κ ∧ P j ω} ∪ {κ + 1}) = k := heq
  rw [heq'] at hmem
  rcases hmem with ⟨_, _, hpk⟩ | hlast
  · exact hpk
  · rw [mem_singleton_iff] at hlast; omega

/-- If `firstRejectEpoch κ P ω = k ≤ κ`, then `1 ≤ k`. -/
lemma one_le_firstRejectEpoch_of_le {Ω : Type*} {κ : ℕ} {P : ℕ → Ω → Prop} {ω : Ω}
    (hle : firstRejectEpoch κ P ω ≤ κ) : 1 ≤ firstRejectEpoch κ P ω := by
  have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ κ ∧ P j ω} ∪ {κ + 1}).Nonempty := ⟨κ + 1, Or.inr rfl⟩
  rcases Nat.sInf_mem hne with ⟨hk1, _, _⟩ | hlast
  · exact hk1
  · rw [← firstRejectEpoch_def] at hlast
    rw [mem_singleton_iff] at hlast
    omega

/-- Measurability of `firstRejectEpoch κ P` when each epoch event `P k` is measurable. -/
lemma measurable_firstRejectEpoch {Ω : Type*} [MeasurableSpace Ω] (κ : ℕ)
    (P : ℕ → Ω → Prop) (hP : ∀ k ∈ Finset.Icc 1 κ, MeasurableSet {ω | P k ω}) :
    Measurable (firstRejectEpoch κ P) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hmem : ∀ ω j, j ∈ {i : ℕ | 1 ≤ i ∧ i ≤ κ ∧ P i ω} ∪ {κ + 1} →
      firstRejectEpoch κ P ω ≤ j := fun ω j hj ↦ Nat.sInf_le hj
  by_cases hk : k ≤ κ
  · by_cases hk1 : 1 ≤ k
    · have heq : firstRejectEpoch κ P ⁻¹' {k} =
          {ω | P k ω} ∩ ⋂ j ∈ Finset.Ico 1 k, {ω | ¬ P j ω} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]
        constructor
        · intro hstop
          refine ⟨firstRejectEpoch_holds_of_eq hk hstop, fun j hj hjp ↦ ?_⟩
          rw [Finset.mem_Ico] at hj
          have hle := hmem ω j (Or.inl ⟨hj.1, hj.2.le.trans hk, hjp⟩)
          omega
        · rintro ⟨hpk, hprev⟩
          refine le_antisymm (hmem ω k (Or.inl ⟨hk1, hk, hpk⟩)) ?_
          have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ κ ∧ P j ω} ∪ {κ + 1}).Nonempty := ⟨κ + 1, Or.inr rfl⟩
          rcases Nat.sInf_mem hne with ⟨hj1, hjκ, hpj⟩ | hlast
          · by_contra hlt
            push Not at hlt
            exact hprev _ (Finset.mem_Ico.mpr ⟨hj1, hlt⟩) hpj
          · rw [mem_singleton_iff] at hlast
            change firstRejectEpoch κ P ω = κ + 1 at hlast
            have hle := hmem ω k (Or.inl ⟨hk1, hk, hpk⟩)
            omega
      rw [heq]
      refine (hP k (Finset.mem_Icc.mpr ⟨hk1, hk⟩)).inter ?_
      refine MeasurableSet.biInter (Finset.Ico 1 k).countable_toSet fun j hj ↦ ?_
      exact (hP j (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2.le.trans hk⟩)).compl
    · have heq : firstRejectEpoch κ P ⁻¹' {k} = ∅ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hstop
        have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ κ ∧ P j ω} ∪ {κ + 1}).Nonempty := ⟨κ + 1, Or.inr rfl⟩
        have hinf := Nat.sInf_mem hne
        have hstop' : sInf ({j : ℕ | 1 ≤ j ∧ j ≤ κ ∧ P j ω} ∪ {κ + 1}) = k := hstop
        rw [hstop'] at hinf
        rcases hinf with ⟨hk1', _⟩ | hlast
        · omega
        · rw [mem_singleton_iff] at hlast; omega
      rw [heq]
      exact MeasurableSet.empty
  · by_cases hkeq : k = κ + 1
    · subst hkeq
      have heq : firstRejectEpoch κ P ⁻¹' {κ + 1} =
          ⋂ j ∈ Finset.Icc 1 κ, {ω | ¬ P j ω} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
        constructor
        · intro hstop j hj hpj
          rw [Finset.mem_Icc] at hj
          have hle := hmem ω j (Or.inl ⟨hj.1, hj.2, hpj⟩)
          omega
        · intro hno
          refine le_antisymm (hmem ω (κ + 1) (Or.inr rfl)) ?_
          have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ κ ∧ P j ω} ∪ {κ + 1}).Nonempty := ⟨κ + 1, Or.inr rfl⟩
          rcases Nat.sInf_mem hne with ⟨hj1, hjκ, hpj⟩ | hlast
          · exact False.elim (hno _ (Finset.mem_Icc.mpr ⟨hj1, hjκ⟩) hpj)
          · rw [mem_singleton_iff] at hlast
            exact le_of_eq hlast.symm
      rw [heq]
      exact MeasurableSet.biInter (Finset.Icc 1 κ).countable_toSet fun j hj ↦ (hP j hj).compl
    · have heq : firstRejectEpoch κ P ⁻¹' {k} = ∅ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
        intro hstop
        have hne : ({j : ℕ | 1 ≤ j ∧ j ≤ κ ∧ P j ω} ∪ {κ + 1}).Nonempty := ⟨κ + 1, Or.inr rfl⟩
        have hinf := Nat.sInf_mem hne
        have hstop' : sInf ({j : ℕ | 1 ≤ j ∧ j ≤ κ ∧ P j ω} ∪ {κ + 1}) = k := hstop
        rw [hstop'] at hinf
        rcases hinf with ⟨_, hkκ, _⟩ | hlast
        · omega
        · rw [mem_singleton_iff] at hlast; exact hkeq hlast
      rw [heq]
      exact MeasurableSet.empty

/-! ### Discrete Uniformity Testing & Coincidence Statistic -/

/-- The composite alternative class `C(ε)` of discrete probability distributions on `Fin m` whose
`ℓ₁` (total variation) distance to the uniform distribution exceeds `ε`. -/
def discreteAltSet (m : ℕ) [NeZero m] (ε : ℝ) : Set (PMF (Fin m)) :=
  {q | ε < tvDist q.toMeasure (PMF.uniformFintype (Fin m)).toMeasure}

/-- Definitional unfolding of `discreteAltSet`. -/
lemma discreteAltSet_def (m : ℕ) [NeZero m] (ε : ℝ) :
    discreteAltSet m ε = {q | ε < tvDist q.toMeasure (PMF.uniformFintype (Fin m)).toMeasure} := by
  rfl

/-- Membership characterization for `discreteAltSet`. -/
@[simp, grind =]
lemma mem_discreteAltSet_iff {m : ℕ} [NeZero m] {ε : ℝ} {q : PMF (Fin m)} :
    q ∈ discreteAltSet m ε ↔ ε < tvDist q.toMeasure (PMF.uniformFintype (Fin m)).toMeasure := by
  rfl

/-- Total variation distance between two PMFs on `Fin m` equals the `ℓ₁` sum of point mass
differences. -/
theorem tvDist_pmf_eq_sum {m : ℕ} (p q : PMF (Fin m)) :
    tvDist p.toMeasure q.toMeasure = ∑ j : Fin m, |(p j).toReal - (q j).toReal| := by
  rw [tvDist_eq_tsum_abs_singleton, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [measureReal_def]

/-- Total variation distance from `q : PMF (Fin m)` to the uniform PMF equals
`∑ j : Fin m, |(q j).toReal - (m : ℝ)⁻¹|`. -/
@[simp]
theorem tvDist_pmf_uniform_eq_sum {m : ℕ} [NeZero m] (q : PMF (Fin m)) :
    tvDist q.toMeasure (PMF.uniformFintype (Fin m)).toMeasure =
      ∑ j : Fin m, |(q j).toReal - (m : ℝ)⁻¹| := by
  rw [tvDist_pmf_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [PMF.uniformFintype_apply, ENNReal.toReal_inv]

/-- Total variation distance between any two PMFs on `Fin m` is at most `2`. -/
theorem tvDist_pmf_le_two {m : ℕ} (p q : PMF (Fin m)) :
    tvDist p.toMeasure q.toMeasure ≤ 2 := by
  rw [tvDist_pmf_eq_sum]
  have hsum_one : ∀ r : PMF (Fin m), ∑ j : Fin m, (r j).toReal = 1 := fun r ↦ by
    have hr : ∑ j : Fin m, r j = 1 := by
      have ht := r.tsum_coe
      rwa [tsum_fintype] at ht
    rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), hr, ENNReal.toReal_one]
  calc
    ∑ j : Fin m, |(p j).toReal - (q j).toReal|
      ≤ ∑ j : Fin m, ((p j).toReal + (q j).toReal) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg])
    _ = (∑ j : Fin m, (p j).toReal) + ∑ j : Fin m, (q j).toReal := Finset.sum_add_distrib
    _ = 1 + 1 := by rw [hsum_one p, hsum_one q]
    _ = 2 := by norm_num

/-- Symbol frequency `n_j(S)`: the number of occurrences of symbol `j` in sample tuple `S`. -/
def symbolCount {m n : ℕ} (S : Fin n → Fin m) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ S i = j).card

/-- Definitional unfolding of `symbolCount`. -/
lemma symbolCount_def {m n : ℕ} (S : Fin n → Fin m) (j : Fin m) :
    symbolCount S j = (Finset.univ.filter fun i : Fin n ↦ S i = j).card := by rfl

/-- Coincidence statistic `K₁(S)`: number of symbols appearing exactly once in `S`. -/
def coincidenceCount {m n : ℕ} (S : Fin n → Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ symbolCount S j = 1).card

/-- Definitional unfolding of `coincidenceCount`. -/
lemma coincidenceCount_def {m n : ℕ} (S : Fin n → Fin m) :
    coincidenceCount S = (Finset.univ.filter fun j : Fin m ↦ symbolCount S j = 1).card := by rfl

/-- Sum-of-indicators form of `coincidenceCount`. -/
lemma coincidenceCount_eq_sum {m n : ℕ} (S : Fin n → Fin m) :
    coincidenceCount S = ∑ j : Fin m, if symbolCount S j = 1 then 1 else 0 := by
  rw [coincidenceCount_def, Finset.card_filter]

/-- `coincidenceCount S ≤ n` since each singly-occurring symbol uses a distinct sample index. -/
lemma coincidenceCount_le_samples {m n : ℕ} (S : Fin n → Fin m) :
    coincidenceCount S ≤ n := by
  rw [coincidenceCount_eq_sum]
  have hle : ∀ j : Fin m, (if symbolCount S j = 1 then 1 else 0) ≤ symbolCount S j := fun j ↦ by
    split_ifs with h <;> omega
  calc
    ∑ j : Fin m, (if symbolCount S j = 1 then 1 else 0)
      ≤ ∑ j : Fin m, symbolCount S j := Finset.sum_le_sum fun j _ ↦ hle j
    _ = n := by
        simp only [symbolCount_def, Finset.card_filter]
        rw [Finset.sum_comm]
        simp

/-- `coincidenceCount S ≤ m` since at most `m` symbols exist. -/
lemma coincidenceCount_le_support {m n : ℕ} (S : Fin n → Fin m) :
    coincidenceCount S ≤ m := by
  rw [coincidenceCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)

/-- Product measure of `n` i.i.d. draws from a discrete distribution `p : PMF (Fin m)`. -/
def discreteSampleMeasure {m : ℕ} (p : PMF (Fin m)) (n : ℕ) : Measure (Fin n → Fin m) :=
  Measure.pi fun _ : Fin n ↦ p.toMeasure

/-- Definitional unfolding of `discreteSampleMeasure`. -/
lemma discreteSampleMeasure_def {m : ℕ} (p : PMF (Fin m)) (n : ℕ) :
    discreteSampleMeasure p n = Measure.pi fun _ : Fin n ↦ p.toMeasure := by rfl

instance instIsProbabilityMeasureDiscreteSample {m : ℕ} (p : PMF (Fin m)) (n : ℕ) :
    IsProbabilityMeasure (discreteSampleMeasure p n) := by
  rw [discreteSampleMeasure_def]
  infer_instance

/-- Infinite i.i.d. sample stream measure `p^ℕ` on `ℕ → Fin m`. -/
def discreteStreamMeasure {m : ℕ} (p : PMF (Fin m)) : Measure (ℕ → Fin m) :=
  Measure.infinitePi fun _ : ℕ ↦ p.toMeasure

/-- Definitional unfolding of `discreteStreamMeasure`. -/
lemma discreteStreamMeasure_def {m : ℕ} (p : PMF (Fin m)) :
    discreteStreamMeasure p = Measure.infinitePi fun _ : ℕ ↦ p.toMeasure := by rfl

instance instIsProbabilityMeasureDiscreteStream {m : ℕ} (p : PMF (Fin m)) :
    IsProbabilityMeasure (discreteStreamMeasure p) := by
  rw [discreteStreamMeasure_def]
  infer_instance

/-- Prefix projection from an infinite sample stream `ω : ℕ → α` to its first `n` samples. -/
def samplePrefix {α : Type*} (ω : ℕ → α) (n : ℕ) : Fin n → α :=
  fun i ↦ ω i.1

/-- Definitional unfolding of `samplePrefix`. -/
lemma samplePrefix_def {α : Type*} (ω : ℕ → α) (n : ℕ) :
    samplePrefix ω n = fun i : Fin n ↦ ω i.1 := by rfl

/-- Pointwise evaluation of `samplePrefix`. -/
@[simp, grind =]
lemma samplePrefix_apply {α : Type*} (ω : ℕ → α) (n : ℕ) (i : Fin n) :
    samplePrefix ω n i = ω i.1 := by rfl

/-- Measurability of `samplePrefix · n`. -/
lemma measurable_samplePrefix {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (fun ω : ℕ → α ↦ samplePrefix ω n) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply i.1

/-- Pushforward of `Measure.infinitePi (fun _ ↦ μ)` under `samplePrefix · n` is `Measure.pi`. -/
theorem infinitePi_map_samplePrefix {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω ↦ samplePrefix ω n) =
      Measure.pi (fun _ : Fin n ↦ μ) := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_samplePrefix n) (MeasurableSet.univ_pi hs)]
  have hpre : (fun ω : ℕ → α ↦ samplePrefix ω n) ⁻¹' Set.pi Set.univ s =
      Set.pi (Finset.range n) (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) := by
    ext ω
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, samplePrefix_apply,
      Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h k hk
      simp only [hk, ↓reduceDIte]
      exact h ⟨k, hk⟩
    · intro h ⟨k, hk⟩
      have hk' := h k hk
      simpa only [hk, ↓reduceDIte] using hk'
  rw [hpre, Measure.infinitePi_pi]
  · calc
      ∏ k ∈ Finset.range n, μ (if hk : k < n then s ⟨k, hk⟩ else Set.univ)
        = ∏ k ∈ Finset.range n, (if hk : k < n then μ (s ⟨k, hk⟩) else 1) := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_range] at hk
          simp [hk]
      _ = ∏ i : Fin n, (if hk : i.1 < n then μ (s ⟨i.1, hk⟩) else 1) :=
          (Fin.prod_univ_eq_prod_range (fun k ↦ if hk : k < n then μ (s ⟨k, hk⟩) else 1) n).symm
      _ = ∏ i : Fin n, μ (s i) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [i.2]
  · intro k hk
    rw [Finset.mem_range] at hk
    simp only [hk, ↓reduceDIte]
    exact hs ⟨k, hk⟩

/-- Pushforward of `discreteStreamMeasure p` under `samplePrefix · n` is
`discreteSampleMeasure p n`. -/
theorem discreteStreamMeasure_map_samplePrefix {m : ℕ} (p : PMF (Fin m)) (n : ℕ) :
    (discreteStreamMeasure p).map (fun ω ↦ samplePrefix ω n) = discreteSampleMeasure p n := by
  rw [discreteStreamMeasure_def, discreteSampleMeasure_def]
  exact infinitePi_map_samplePrefix p.toMeasure n

/-- Expected coincidence number `c_u(n)` of `n` i.i.d. uniform samples on `Fin m`. -/
def expectedUniformCoincidence (m n : ℕ) [NeZero m] : ℝ :=
  ∫ S : Fin n → Fin m, (coincidenceCount S : ℝ) ∂
    (discreteSampleMeasure (PMF.uniformFintype (Fin m)) n)

/-- Definitional unfolding of `expectedUniformCoincidence`. -/
lemma expectedUniformCoincidence_def (m n : ℕ) [NeZero m] :
    expectedUniformCoincidence m n =
      ∫ S : Fin n → Fin m, (coincidenceCount S : ℝ) ∂
        (discreteSampleMeasure (PMF.uniformFintype (Fin m)) n) := by rfl

/-! ### Sequential Coincidence Test (Algorithm 1) -/

/-- Support-size threshold `m₀(ε, δ) = min {l ≥ 1 : 1123 l^{1/4} e^{-0.25 √l} ≤ δ ε²}`. -/
def sctMinSupport (ε δ : ℝ) : ℕ :=
  sInf {l : ℕ | 0 < l ∧
    1123 * (l : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (l : ℝ)) ≤ δ * ε ^ 2}

/-- Definitional unfolding of `sctMinSupport`. -/
lemma sctMinSupport_def (ε δ : ℝ) :
    sctMinSupport ε δ = sInf {l : ℕ | 0 < l ∧
      1123 * (l : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-0.25 * Real.sqrt (l : ℝ)) ≤ δ * ε ^ 2} := by
  rfl

/-- Maximum number of epochs `κ = ⌊112 ε⁻²⌋` in SCT. -/
def sctMaxEpoch (ε : ℝ) : ℕ :=
  Nat.floor (112 / ε ^ 2)

/-- Definitional unfolding of `sctMaxEpoch`. -/
lemma sctMaxEpoch_def (ε : ℝ) : sctMaxEpoch ε = Nat.floor (112 / ε ^ 2) := by rfl

/-- Cumulative sample count `n_k = ⌈k √(m log(k + 2/δ))⌉` at SCT epoch `k`. -/
def sctEpochSamples (m : ℕ) (δ : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil ((k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ)))

/-- Definitional unfolding of `sctEpochSamples`. -/
lemma sctEpochSamples_def (m : ℕ) (δ : ℝ) (k : ℕ) :
    sctEpochSamples m δ k =
      Nat.ceil ((k : ℝ) * Real.sqrt ((m : ℝ) * Real.log ((k : ℝ) + 2 / δ))) := by rfl

/-- Rejection threshold `τ_k = 7 n_k √(log(k + 2/δ) / m)` at SCT epoch `k`. -/
def sctThreshold (m : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  7 * (sctEpochSamples m δ k : ℝ) * Real.sqrt (Real.log ((k : ℝ) + 2 / δ) / (m : ℝ))

/-- Definitional unfolding of `sctThreshold`. -/
lemma sctThreshold_def (m : ℕ) (δ : ℝ) (k : ℕ) :
    sctThreshold m δ k =
      7 * (sctEpochSamples m δ k : ℝ) * Real.sqrt (Real.log ((k : ℝ) + 2 / δ) / (m : ℝ)) := by rfl

/-- Epoch-`k` rejection condition `c_u(n_k) - K₁(S_{n_k}) > τ_k` in SCT. -/
def sctRejectsAt (m : ℕ) [NeZero m] (δ : ℝ) (k : ℕ) (ω : ℕ → Fin m) : Prop :=
  sctThreshold m δ k <
    expectedUniformCoincidence m (sctEpochSamples m δ k) -
      (coincidenceCount (samplePrefix ω (sctEpochSamples m δ k)) : ℝ)

/-- Definitional unfolding of `sctRejectsAt`. -/
lemma sctRejectsAt_def (m : ℕ) [NeZero m] (δ : ℝ) (k : ℕ) (ω : ℕ → Fin m) :
    sctRejectsAt m δ k ω = (sctThreshold m δ k <
      expectedUniformCoincidence m (sctEpochSamples m δ k) -
        (coincidenceCount (samplePrefix ω (sctEpochSamples m δ k)) : ℝ)) := by rfl

/-- SCT stopping epoch: first epoch `k ∈ {1, ..., κ}` where `sctRejectsAt` holds, or `κ + 1`
when the test reaches `H₀`. -/
def sctStopEpoch (m : ℕ) [NeZero m] (ε δ : ℝ) (ω : ℕ → Fin m) : ℕ :=
  firstRejectEpoch (sctMaxEpoch ε) (fun k x ↦ sctRejectsAt m δ k x) ω

/-- Definitional unfolding of `sctStopEpoch`. -/
lemma sctStopEpoch_def (m : ℕ) [NeZero m] (ε δ : ℝ) (ω : ℕ → Fin m) :
    sctStopEpoch m ε δ ω =
      firstRejectEpoch (sctMaxEpoch ε) (fun k x ↦ sctRejectsAt m δ k x) ω := by rfl

/-- SCT output decision (`true` for `H₁`, `false` for `H₀`). -/
def sctDecision (m : ℕ) [NeZero m] (ε δ : ℝ) (ω : ℕ → Fin m) : Bool :=
  decide (sctStopEpoch m ε δ ω ≤ sctMaxEpoch ε)

/-- Definitional unfolding of `sctDecision`. -/
lemma sctDecision_def (m : ℕ) [NeZero m] (ε δ : ℝ) (ω : ℕ → Fin m) :
    sctDecision m ε δ ω = decide (sctStopEpoch m ε δ ω ≤ sctMaxEpoch ε) := by rfl

/-- Random sample complexity `Γ` of SCT on stream `ω`. -/
def sctSampleCount (m : ℕ) [NeZero m] (ε δ : ℝ) (ω : ℕ → Fin m) : ℕ :=
  if sctStopEpoch m ε δ ω ≤ sctMaxEpoch ε then
    sctEpochSamples m δ (sctStopEpoch m ε δ ω)
  else sctEpochSamples m δ (sctMaxEpoch ε)

/-- Definitional unfolding of `sctSampleCount`. -/
lemma sctSampleCount_def (m : ℕ) [NeZero m] (ε δ : ℝ) (ω : ℕ → Fin m) :
    sctSampleCount m ε δ ω =
      if sctStopEpoch m ε δ ω ≤ sctMaxEpoch ε then
        sctEpochSamples m δ (sctStopEpoch m ε δ ω)
      else sctEpochSamples m δ (sctMaxEpoch ε) := by rfl

/-- `sctDecision = true` iff `sctStopEpoch ≤ sctMaxEpoch`. -/
lemma sctDecision_eq_true_iff_stopEpoch_le {m : ℕ} [NeZero m] {ε δ : ℝ} {ω : ℕ → Fin m} :
    sctDecision m ε δ ω = true ↔ sctStopEpoch m ε δ ω ≤ sctMaxEpoch ε := by
  simp [sctDecision_def]

/-- `sctDecision = true` iff some epoch `k ∈ {1, ..., κ}` triggers rejection. -/
@[simp]
lemma sctDecision_eq_true_iff {m : ℕ} [NeZero m] {ε δ : ℝ} {ω : ℕ → Fin m} :
    sctDecision m ε δ ω = true ↔
      ∃ k ∈ Finset.Icc 1 (sctMaxEpoch ε), sctRejectsAt m δ k ω := by
  rw [sctDecision_eq_true_iff_stopEpoch_le, sctStopEpoch_def, firstRejectEpoch_le_iff]

/-- If `sctStopEpoch = k ≤ sctMaxEpoch`, then `sctRejectsAt m δ k ω` holds. -/
lemma sctRejectsAt_of_stopEpoch_eq {m : ℕ} [NeZero m] {ε δ : ℝ} {ω : ℕ → Fin m} {k : ℕ}
    (hk_le : k ≤ sctMaxEpoch ε) (hstop : sctStopEpoch m ε δ ω = k) :
    sctRejectsAt m δ k ω :=
  firstRejectEpoch_holds_of_eq hk_le hstop

/-- If `sctRejectsAt m δ k ω` holds for `1 ≤ k ≤ sctMaxEpoch ε`, then `sctStopEpoch ≤ k`. -/
lemma sctStopEpoch_le_of_rejectsAt {m : ℕ} [NeZero m] {ε δ : ℝ} {ω : ℕ → Fin m} {k : ℕ}
    (hk1 : 1 ≤ k) (hkκ : k ≤ sctMaxEpoch ε) (hrej : sctRejectsAt m δ k ω) :
    sctStopEpoch m ε δ ω ≤ k :=
  firstRejectEpoch_le_of_holds hk1 hkκ hrej

/-- Measurability of `sctRejectsAt m δ k`. -/
lemma measurable_sctRejectsAt {m : ℕ} [NeZero m] (δ : ℝ) (k : ℕ) :
    MeasurableSet {ω : ℕ → Fin m | sctRejectsAt m δ k ω} := by
  simp only [sctRejectsAt_def]
  have hmeas : Measurable (fun ω : ℕ → Fin m ↦
      expectedUniformCoincidence m (sctEpochSamples m δ k) -
        (coincidenceCount (samplePrefix ω (sctEpochSamples m δ k)) : ℝ)) := by
    refine measurable_const.sub ?_
    have hdisc : Measurable (fun S : Fin (sctEpochSamples m δ k) → Fin m ↦
        (coincidenceCount S : ℝ)) := measurable_of_finite _
    exact hdisc.comp (measurable_samplePrefix (sctEpochSamples m δ k))
  exact measurableSet_lt measurable_const hmeas

/-- Measurability of `sctStopEpoch m ε δ`. -/
lemma measurable_sctStopEpoch {m : ℕ} [NeZero m] (ε δ : ℝ) :
    Measurable (sctStopEpoch m ε δ) :=
  measurable_firstRejectEpoch (sctMaxEpoch ε) (fun k x ↦ sctRejectsAt m δ k x)
    fun k _ ↦ measurable_sctRejectsAt δ k

/-- Measurability of `sctSampleCount m ε δ`. -/
lemma measurable_sctSampleCount {m : ℕ} [NeZero m] (ε δ : ℝ) :
    Measurable (sctSampleCount m ε δ) := by
  have heq : sctSampleCount m ε δ = fun ω ↦
      if sctStopEpoch m ε δ ω ≤ sctMaxEpoch ε then
        sctEpochSamples m δ (sctStopEpoch m ε δ ω)
      else sctEpochSamples m δ (sctMaxEpoch ε) := funext fun ω ↦ sctSampleCount_def m ε δ ω
  rw [heq]
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le (measurable_sctStopEpoch ε δ) measurable_const
  · have htop : Measurable (sctEpochSamples m δ) := measurable_from_top
    exact htop.comp (measurable_sctStopEpoch ε δ)

/-! ### Simulation Benchmark Family (`simulations.tex`) -/

private lemma sum_fin_add_self_ite_even (k : ℕ) (a b : ℝ) :
    ∑ j : Fin (k + k), (if Even j.1 then a else b) = (k : ℝ) * (a + b) := by
  rw [Fin.sum_univ_eq_sum_range (fun x ↦ if Even x then a else b)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + (k + 1) = (k + k) + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have hev : Even (k + k) := ⟨k, rfl⟩
    have hodd : ¬ Even (k + k + 1) := by rintro ⟨t, ht⟩; omega
    simp only [hev, ↓reduceIte, hodd]
    push_cast
    ring

/-- Alternating discrete distribution `p^γ` with `p^γ_{2i} = (1 + γ)/m` and
`p^γ_{2i+1} = (1 - γ)/m` for even `m` and `γ ∈ [0, 1]`. -/
def simAltPMF (m : ℕ) [NeZero m] (hm : Even m) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : PMF (Fin m) :=
  PMF.ofFintype
    (fun j : Fin m ↦ ENNReal.ofReal (if Even j.1 then (1 + γ) / m else (1 - γ) / m))
    (by
      rcases hm with ⟨k, rfl⟩
      have hm_pos : 0 < k + k := NeZero.pos (k + k)
      have hnn : ∀ j : Fin (k + k), 0 ≤ if Even j.1 then (1 + γ) / ((k + k : ℕ) : ℝ) else
          (1 - γ) / ((k + k : ℕ) : ℝ) := fun j ↦ by
        split_ifs <;> positivity
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hnn j)]
      suffices hsum : ∑ j : Fin (k + k),
          (if Even j.1 then (1 + γ) / ((k + k : ℕ) : ℝ) else
            (1 - γ) / ((k + k : ℕ) : ℝ)) = 1 by
        rw [hsum, ENNReal.ofReal_one]
      rw [sum_fin_add_self_ite_even]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
      ring)

/-- Pointwise evaluation of `simAltPMF`. -/
@[simp]
lemma simAltPMF_apply {m : ℕ} [NeZero m] (hm : Even m) (γ : ℝ)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (j : Fin m) :
    simAltPMF m hm γ hγ0 hγ1 j =
      ENNReal.ofReal (if Even j.1 then (1 + γ) / m else (1 - γ) / m) := by rfl

/-- Total variation (`ℓ₁`) distance of `simAltPMF` to the uniform distribution equals `γ`. -/
theorem tvDist_simAltPMF_eq {m : ℕ} [NeZero m] (hm : Even m) {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    tvDist (simAltPMF m hm γ hγ0 hγ1).toMeasure (PMF.uniformFintype (Fin m)).toMeasure = γ := by
  rw [tvDist_pmf_uniform_eq_sum]
  simp only [simAltPMF_apply]
  rcases hm with ⟨k, rfl⟩
  have hm_pos : 0 < k + k := NeZero.pos (k + k)
  have hm_real : (0 : ℝ) < (k + k : ℕ) := by exact_mod_cast hm_pos
  have hterm : ∀ j : Fin (k + k),
      |(ENNReal.ofReal (if Even j.1 then (1 + γ) / ↑(k + k) else (1 - γ) / ↑(k + k))).toReal -
        (↑(k + k) : ℝ)⁻¹| = γ / ↑(k + k) := fun j ↦ by
    have hnn : 0 ≤ if Even j.1 then (1 + γ) / (↑(k + k) : ℝ) else (1 - γ) / ↑(k + k) := by
      split_ifs <;> positivity
    rw [ENNReal.toReal_ofReal hnn]
    split_ifs
    · have : (1 + γ) / (↑(k + k) : ℝ) - (↑(k + k) : ℝ)⁻¹ = γ / ↑(k + k) := by
        field_simp; ring
      rw [this, abs_of_nonneg (by positivity)]
    · have : (1 - γ) / (↑(k + k) : ℝ) - (↑(k + k) : ℝ)⁻¹ = -(γ / ↑(k + k)) := by
        field_simp; ring
      rw [this, abs_neg, abs_of_nonneg (by positivity)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

end Papers.arxiv_2110_06325
