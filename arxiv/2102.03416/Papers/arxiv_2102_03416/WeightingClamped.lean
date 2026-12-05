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
public import Papers.arxiv_2102_03416.WeightingGenerator

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Renewal.Exponential.Basic

/-!
# Clamped Box Process One-Step Bound and Semigroup Restart

This module establishes the one-step generator expansion bound and the exact graphical
past/restart Markov identities for the clamped finite-box spiking-neuron process
`clampedBoxProcess`, used to derive the exponential moment bounds in Lemma 2 (`\label{Lem2}`).

## Main declarations

* `Papers.«arxiv-2102.03416».exists_one_step_weightFun_clampedBoxProcess_le`: one-step
  `O(h^2)` expansion for `∫ ω, weightFun α (clampedBoxProcess ... h)` from the generator bound.
* `Papers.«arxiv-2102.03416».clampedBoxProcess_neuronBefore_eq`: past measurability identity
  for `clampedBoxProcess` under `neuronBefore`.
* `Papers.«arxiv-2102.03416».clampedBoxProcess_add_eq_neuronRestart`: exact semigroup/restart
  identity `clampedBoxProcess ... (s + t) = clampedBoxProcess ... (clampedBoxProcess ... s)
  (neuronRestart γ s ω) t` on `GoodNeuronSample V`.

## Source correspondence

* `main.tex`: Section `\label{SEC3}` (preliminaries to
  `\label{Lem2}`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_03416

section ClampedBoxStep

private def activeClocks {V : Type*} [DecidableEq V] (γ : ℝ) (W : Finset V) (M : ℕ) :
    Finset (NeuronClockIndex V) :=
  if 0 < γ then
    (W.image Sum.inl) ∪ (W.biUnion fun i ↦ (Finset.range M).image fun k ↦ Sum.inr (i, k))
  else W.image Sum.inl

private def clockRateNN {V : Type*} (γ : ℝ) : NeuronClockIndex V → ℝ≥0
  | .inl _ => 1
  | .inr _ => γ.toNNReal

private lemma clockRateNN_pos {V : Type*} [DecidableEq V] {γ : ℝ} (W : Finset V) (M : ℕ)
    {c : NeuronClockIndex V} (hc : c ∈ activeClocks γ W M) : 0 < clockRateNN γ c := by
  dsimp only [activeClocks] at hc
  split_ifs at hc with hγ
  · rcases Finset.mem_union.mp hc with hL | hR
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hL; exact one_pos
    · obtain ⟨i, _, hk⟩ := Finset.mem_biUnion.mp hR
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hk
      exact Real.toNNReal_pos.mpr hγ
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc; exact one_pos

private lemma coe_clockRateNN {V : Type*} {γ : ℝ} (hγ : 0 ≤ γ) (c : NeuronClockIndex V) :
    (clockRateNN γ c : ℝ) = match c with | .inl _ => 1 | .inr _ => γ := by
  cases c with
  | inl _ => simp [clockRateNN]
  | inr _ => simp [clockRateNN, hγ]

private def clockCount {V : Type*} (γ h : ℝ) (ω : NeuronClockSample V)
    (c : NeuronClockIndex V) : ℕ :=
  renewalCountNat streamCoord (clockRateNN γ c * h.toNNReal) (ω c)

private lemma measurable_clockCount {V : Type*} (γ h : ℝ) (c : NeuronClockIndex V) :
    Measurable fun ω : NeuronClockSample V ↦ clockCount γ h ω c :=
  (measurable_renewalCountNat measurable_streamCoord _).comp (measurable_pi_apply c)

private lemma iIndepFun_clockCount {V : Type*} (γ h : ℝ) :
    iIndepFun (fun c ω ↦ clockCount γ h ω c) (neuronGraphicalMeasure V) := by
  rw [neuronGraphicalMeasure_def]
  exact iIndepFun_infinitePi
    (X := fun c w ↦ renewalCountNat streamCoord (clockRateNN γ c * h.toNNReal) w)
    fun c ↦ measurable_renewalCountNat measurable_streamCoord _

private lemma measureReal_clockCount_eq {V : Type*} {γ h : ℝ}
    (hh : 0 ≤ h) (c : NeuronClockIndex V) (m : ℕ) :
    (neuronGraphicalMeasure V).real {ω | clockCount γ h ω c = m} =
      Real.exp (-((clockRateNN γ c : ℝ) * h)) * ((clockRateNN γ c : ℝ) * h) ^ m /
        (m.factorial : ℝ) := by
  have hmp := measurePreserving_eval_infinitePi
    (fun _ : NeuronClockIndex V ↦ poissonStreamMeasure) c
  have hmeas : MeasurableSet
      {w : ℕ → ℝ | renewalCountNat streamCoord (clockRateNN γ c * h.toNNReal) w = m} :=
    (measurable_renewalCountNat measurable_streamCoord _) (measurableSet_singleton m)
  have hpre : {ω : NeuronClockSample V | clockCount γ h ω c = m} =
      (fun ω ↦ ω c) ⁻¹'
        {w | renewalCountNat streamCoord (clockRateNN γ c * h.toNNReal) w = m} := rfl
  have hreal_eq : (neuronGraphicalMeasure V).real {ω | clockCount γ h ω c = m} =
      poissonStreamMeasure.real
        {w | renewalCountNat streamCoord (clockRateNN γ c * h.toNNReal) w = m} := by
    rw [hpre, neuronGraphicalMeasure_def, Measure.real_def,
      hmp.measure_preimage hmeas.nullMeasurableSet, ← Measure.real_def]
  rw [hreal_eq]
  have hind : iIndepFun streamCoord poissonStreamMeasure := by
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    rw [poissonStreamMeasure_def]
    exact iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) fun _ ↦ measurable_real_toNNReal
  have hlaw : ∀ k, HasLaw (fun w ↦ (streamCoord k w : ℝ)) (expMeasure (1 : ℝ≥0))
      poissonStreamMeasure := fun k ↦ by
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    have hev : HasLaw (fun w : ℕ → ℝ ↦ w k) (expMeasure 1) poissonStreamMeasure :=
      ⟨(measurable_pi_apply k).aemeasurable, by
        rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]⟩
    exact hev.congr <|
      (ae_pos_of_hasLaw_expMeasure hev).mono fun w hw ↦ Real.coe_toNNReal (w k) hw.le
  rw [measureReal_renewalCountNat_eq_of_expMeasure hind hlaw]
  simp [Real.coe_toNNReal h hh]

private lemma one_sub_one_add_mul_exp_neg_le_sq {x : ℝ} (hx : 0 ≤ x) :
    1 - (1 + x) * Real.exp (-x) ≤ x ^ 2 := by
  by_cases hx1 : x ≤ 1
  · have habs : |x| ≤ 1 := abs_le.mpr ⟨by linarith, hx1⟩
    have hexp : Real.exp x - 1 - x ≤ x ^ 2 :=
      (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le habs)
    have hmul : Real.exp (-x) * (Real.exp x - 1 - x) ≤ Real.exp (-x) * x ^ 2 :=
      mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
    have hid : Real.exp (-x) * (Real.exp x - 1 - x) = 1 - (1 + x) * Real.exp (-x) := by
      rw [mul_sub, mul_sub, mul_one, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
    have hle1 : Real.exp (-x) * x ^ 2 ≤ 1 * x ^ 2 :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) (sq_nonneg x)
    linarith
  · have h1x : 1 < x ^ 2 := by nlinarith
    have hpos : 0 ≤ (1 + x) * Real.exp (-x) := mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith

private lemma abs_exp_neg_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - 1| ≤ x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma clampedBoxProcess_eq_self_of_zero_counts {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) {γ h : ℝ} (hγ : 0 ≤ γ)
    (W : Finset V) (M : ℕ) (ξ : NeuronConfig V) {ω : NeuronClockSample V}
    (hc0 : ∀ c ∈ activeClocks γ W M, clockCount γ h ω c = 0) :
    clampedBoxProcess G w γ W M ξ ω h = ξ := by
  have hsp : boxSpikeEvents W ω h = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨i, hi, n, hn, _⟩ := mem_boxSpikeEvents_iff.mp hp
    have hmem : Sum.inl i ∈ activeClocks γ W M := by
      dsimp only [activeClocks]
      split_ifs
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
      · exact Finset.mem_image_of_mem _ hi
    have hzero := hc0 _ hmem
    simp only [clockCount, clockRateNN, one_mul] at hzero
    omega
  have hlk : clampedBoxLeakEvents γ W M ω h = ∅ := by
    by_cases hpos : 0 < γ
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      obtain ⟨i, hi, k, hk, n, hn, _⟩ := mem_clampedBoxLeakEvents_iff.mp hp
      have hmem : Sum.inr (i, k) ∈ activeClocks γ W M := by
        simp only [activeClocks, hpos, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_range]
        exact Or.inr ⟨i, hi, k, hk, rfl⟩
      have hzero := hc0 _ hmem
      simp only [clockCount, clockRateNN, ← Real.toNNReal_mul hγ] at hzero
      omega
    · exact clampedBoxLeakEvents_eq_empty_of_nonpos_gamma (not_lt.mp hpos) W M ω h
  rw [clampedBoxProcess_def, hsp, hlk]
  simp

private lemma clampedBoxProcess_eq_step_of_single_count {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) {γ h : ℝ} (hγ : 0 ≤ γ) (hh : 0 ≤ h)
    (W : Finset V) (M : ℕ) (ξ : NeuronConfig V) {ω : NeuronClockSample V}
    (hgood : ω ∈ GoodNeuronSample V) {c₀ : NeuronClockIndex V}
    (hc₀ : c₀ ∈ activeClocks γ W M) (hc1 : clockCount γ h ω c₀ = 1)
    (hc0 : ∀ c ∈ activeClocks γ W M, c ≠ c₀ → clockCount γ h ω c = 0) :
    clampedBoxProcess G w γ W M ξ ω h = applyClampedBoxEvent G w W M ξ (c₀, 0) := by
  have hpos := (mem_goodNeuronSample_iff.mp hgood).1
  have hlim := (mem_goodNeuronSample_iff.mp hgood).2.1
  have hpair : boxSpikeEvents W ω h ∪ clampedBoxLeakEvents γ W M ω h = {(c₀, 0)} := by
    ext p
    rw [Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (hpS | hpL)
      · obtain ⟨i, hi, n, hn, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
        have hmem : Sum.inl i ∈ activeClocks γ W M := by
          dsimp only [activeClocks]
          split_ifs
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
          · exact Finset.mem_image_of_mem _ hi
        by_cases heq : Sum.inl i = c₀
        · subst heq
          have hn' : n < clockCount γ h ω (.inl i) := by
            simpa [clockCount, clockRateNN] using hn
          rw [hc1] at hn'
          have : n = 0 := by omega
          subst this; rfl
        · have hzero := hc0 _ hmem heq
          simp only [clockCount, clockRateNN, one_mul] at hzero; omega
      · obtain ⟨i, hi, k, hk, n, hn, rfl, h0, _⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
        have hposγ : 0 < γ := by
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
        have hmem : Sum.inr (i, k) ∈ activeClocks γ W M := by
          simp only [activeClocks, hposγ, ↓reduceIte, Finset.mem_union, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_range]
          exact Or.inr ⟨i, hi, k, hk, rfl⟩
        have hrate : γ.toNNReal * h.toNNReal = (γ * h).toNNReal := by
          rw [← Real.toNNReal_mul hγ]
        by_cases heq : Sum.inr (i, k) = c₀
        · subst heq
          have hn' : n < clockCount γ h ω (.inr (i, k)) := by
            simpa [clockCount, clockRateNN, hrate] using hn
          rw [hc1] at hn'
          have : n = 0 := by omega
          subst this; rfl
        · have hzero := hc0 _ hmem heq
          simp only [clockCount, clockRateNN, hrate] at hzero; omega
    · rintro rfl
      have hpos_arr : ∀ (r : ℝ), 0 < r → 0 < streamArrival r 0 (ω c₀) := fun r hr ↦ by
        rw [streamArrival_def, ite_eq_left hr]
        exact div_pos (by simpa [streamPartialSum_succ, streamPartialSum_zero] using hpos c₀ 0) hr
      have hle_arr : ∀ (r : ℝ≥0), 0 < (r : ℝ) →
          renewalCountNat streamCoord (r * h.toNNReal) (ω c₀) = 1 →
          streamArrival (r : ℝ) 0 (ω c₀) ≤ h := fun r hr hrc ↦ by
        have hle := arrival_renewalCountNat_le (hlim c₀) (r * h.toNNReal)
        rw [hrc] at hle
        have h1 : (arrival streamCoord 1 (ω c₀) : ℝ) ≤ ((r * h.toNNReal : ℝ≥0) : ℝ) := by
          exact_mod_cast hle
        rw [coe_arrival_streamCoord, NNReal.coe_mul, Real.coe_toNNReal h hh] at h1
        rw [streamArrival_def, ite_eq_left hr, div_le_iff₀ hr]
        linarith
      dsimp only [activeClocks] at hc₀
      split_ifs at hc₀ with hposγ
      · rcases Finset.mem_union.mp hc₀ with hL | hR
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
          left
          have hrc : renewalCountNat streamCoord h.toNNReal (ω (.inl i)) = 1 := by
            simpa [clockCount, clockRateNN] using hc1
          exact mem_boxSpikeEvents_iff.mpr ⟨i, hi, 0, by omega, rfl, hpos_arr 1 one_pos,
            by simpa using hle_arr 1 one_pos (by simpa using hrc)⟩
        · obtain ⟨i, hi, hki⟩ := Finset.mem_biUnion.mp hR
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hki
          right
          have hkM : k < M := Finset.mem_range.mp hk
          have hrate : γ.toNNReal * h.toNNReal = (γ * h).toNNReal := by
            rw [← Real.toNNReal_mul hγ]
          have hrc : renewalCountNat streamCoord (γ * h).toNNReal (ω (.inr (i, k))) = 1 := by
            simpa [clockCount, clockRateNN, hrate] using hc1
          have hle_lk : streamArrival γ 0 (ω (.inr (i, k))) ≤ h := by
            have h1 := hle_arr γ.toNNReal (by simpa [Real.coe_toNNReal γ hγ] using hposγ)
              (by simpa [hrate] using hrc)
            simpa [Real.coe_toNNReal γ hγ] using h1
          exact mem_clampedBoxLeakEvents_iff.mpr ⟨i, hi, k, hkM, 0, by omega, rfl,
            hpos_arr γ hposγ, hle_lk⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc₀
        left
        have hrc : renewalCountNat streamCoord h.toNNReal (ω (.inl i)) = 1 := by
          simpa [clockCount, clockRateNN] using hc1
        exact mem_boxSpikeEvents_iff.mpr ⟨i, hi, 0, by omega, rfl, hpos_arr 1 one_pos,
          by simpa using hle_arr 1 one_pos (by simpa using hrc)⟩
  rw [clampedBoxProcess_def, hpair]
  simp

private lemma integral_weightFun_clampedBoxProcess_one_step_le {V : Type*} [DecidableEq V]
    [Countable V] (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {c : ℝ}
    (hc : ∀ i, ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ c * α i)
    (W : Finset V) (M : ℕ) {h : ℝ} (hh : 0 ≤ h) {ξ : NeuronConfig V}
    (hξ : IsBoxBounded W M ξ) :
    let R : ℝ := ∑ e ∈ activeClocks γ W M, (clockRateNN γ e : ℝ)
    let B : ℝ := (M : ℝ) * ∑ i ∈ W, α i
    let C_err : ℝ := (R ^ 2 + |c - 1 - γ| * R) * B
    ∫ ω, weightFun α (clampedBoxProcess G w γ W M ξ ω h) ∂(neuronGraphicalMeasure V) ≤
      (1 + (c - 1 - γ) * h) * weightFun α ξ + C_err * h ^ 2 := by
  intro R B C_err
  let P := neuronGraphicalMeasure V
  let S := activeClocks γ W M
  let f : NeuronClockSample V → ℝ := fun ω ↦ weightFun α (clampedBoxProcess G w γ W M ξ ω h)
  have hf_int : Integrable f P := integrable_weightFun_clampedBoxProcess G w γ hα hξ h
  let E₀ : Set (NeuronClockSample V) := {ω | ∀ e ∈ S, clockCount γ h ω e = 0}
  let E₁ (e₀ : NeuronClockIndex V) : Set (NeuronClockSample V) :=
    {ω | clockCount γ h ω e₀ = 1 ∧ ∀ e ∈ S, e ≠ e₀ → clockCount γ h ω e = 0}
  let E₂ : Set (NeuronClockSample V) := (E₀ ∪ ⋃ e₀ ∈ S, E₁ e₀)ᶜ
  have hE₀_meas : MeasurableSet E₀ := by
    have : E₀ = ⋂ e ∈ S, {ω | clockCount γ h ω e = 0} := by ext ω; simp [E₀]
    rw [this]
    exact MeasurableSet.biInter S.countable_toSet fun e _ ↦
      (measurable_clockCount γ h e) (measurableSet_singleton 0)
  have hE₁_meas (e₀ : NeuronClockIndex V) : MeasurableSet (E₁ e₀) := by
    have : E₁ e₀ = {ω | clockCount γ h ω e₀ = 1} ∩
        ⋂ e ∈ S.erase e₀, {ω | clockCount γ h ω e = 0} := by
      ext ω
      simp only [E₁, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_erase]
      exact ⟨fun ⟨h1, h0⟩ ↦ ⟨h1, fun e he ↦ h0 e he.2 he.1⟩,
        fun ⟨h1, h0⟩ ↦ ⟨h1, fun e he hne ↦ h0 e ⟨hne, he⟩⟩⟩
    rw [this]
    exact ((measurable_clockCount γ h e₀) (measurableSet_singleton 1)).inter
      (MeasurableSet.biInter (S.erase e₀).countable_toSet fun e _ ↦
        (measurable_clockCount γ h e) (measurableSet_singleton 0))
  have hE₁_union_meas : MeasurableSet (⋃ e₀ ∈ S, E₁ e₀) :=
    MeasurableSet.biUnion S.countable_toSet fun e₀ _ ↦ hE₁_meas e₀
  have hE₂_meas : MeasurableSet E₂ := (hE₀_meas.union hE₁_union_meas).compl
  have hdisj_E₁ : Set.Pairwise (S : Set (NeuronClockIndex V)) (Disjoint on E₁) := by
    intro e₁ _ e₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have := h1.2 e₂ (by assumption) hne.symm
    have := h2.1
    omega
  have hdisj_01 : Disjoint E₀ (⋃ e₀ ∈ S, E₁ e₀) := by
    rw [Set.disjoint_left]
    intro ω h0 h1
    rw [Set.mem_iUnion₂] at h1
    rcases h1 with ⟨e₀, he₀, h1⟩
    have := h0 e₀ he₀
    have := h1.1
    omega
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have hB_nn : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hα i)
  have hprob_E₀ : P.real E₀ = Real.exp (-(R * h)) := by
    have hind := iIndepFun_clockCount (V := V) γ h
    have hpre : E₀ = ⋂ e ∈ S, (fun ω ↦ clockCount γ h ω e) ⁻¹' {0} := by
      ext ω; simp [E₀]
    have hmeas_pre : ∀ e ∈ S, MeasurableSet ((fun ω ↦ clockCount γ h ω e) ⁻¹' {0}) := fun e _ ↦
      (measurable_clockCount γ h e) (measurableSet_singleton 0)
    have hm := hind.measure_inter_preimage_eq_mul S (sets := fun _ ↦ {0})
      (fun _ _ ↦ measurableSet_singleton 0)
    rw [← hpre] at hm
    have hr : P.real E₀ = ∏ e ∈ S, P.real {ω | clockCount γ h ω e = 0} := by
      simp only [Measure.real_def]
      rw [hm, ENNReal.toReal_prod]; rfl
    rw [hr]
    have hterm : ∀ e ∈ S, P.real {ω | clockCount γ h ω e = 0} =
        Real.exp (-((clockRateNN γ e : ℝ) * h)) := fun e _ ↦ by
      rw [measureReal_clockCount_eq hh e 0]
      simp
    rw [Finset.prod_congr rfl hterm, ← Real.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hprob_E₁ (e₀ : NeuronClockIndex V) (he₀ : e₀ ∈ S) :
      P.real (E₁ e₀) = (clockRateNN γ e₀ : ℝ) * h * Real.exp (-(R * h)) := by
    have hind := iIndepFun_clockCount (V := V) γ h
    let sets : NeuronClockIndex V → Set ℕ := fun e ↦ if e = e₀ then {1} else {0}
    have hpre : E₁ e₀ = ⋂ e ∈ S, (fun ω ↦ clockCount γ h ω e) ⁻¹' sets e := by
      ext ω
      simp only [E₁, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, sets]
      constructor
      · intro ⟨h1, h0⟩ e he
        by_cases hee : e = e₀
        · subst hee; simpa using h1
        · simp [hee, h0 e he hee]
      · intro hall
        refine ⟨by simpa using hall e₀ he₀, fun e he hne ↦ by simpa [hne] using hall e he⟩
    have hm := hind.measure_inter_preimage_eq_mul S (sets := sets) fun e _ ↦ by
      dsimp [sets]; split_ifs <;> exact measurableSet_singleton _
    rw [← hpre] at hm
    have hr : P.real (E₁ e₀) = ∏ e ∈ S, P.real {ω | clockCount γ h ω e ∈ sets e} := by
      simp only [Measure.real_def]
      rw [hm, ENNReal.toReal_prod]; rfl
    rw [hr, ← Finset.mul_prod_erase S _ he₀]
    have hfirst : P.real {ω | clockCount γ h ω e₀ ∈ sets e₀} =
        (clockRateNN γ e₀ : ℝ) * h * Real.exp (-((clockRateNN γ e₀ : ℝ) * h)) := by
      simp only [sets, ↓reduceIte, Set.mem_singleton_iff]
      rw [measureReal_clockCount_eq hh e₀ 1]
      simp [mul_comm]
    have hrest : ∀ e ∈ S.erase e₀, P.real {ω | clockCount γ h ω e ∈ sets e} =
        Real.exp (-((clockRateNN γ e : ℝ) * h)) := fun e he ↦ by
      have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
      simp only [sets, hne, ↓reduceIte, Set.mem_singleton_iff]
      rw [measureReal_clockCount_eq hh e 0]
      simp
    rw [hfirst, Finset.prod_congr rfl hrest, ← Real.exp_sum, mul_assoc, ← Real.exp_add]
    congr 2
    have hsum := Finset.add_sum_erase S (fun e ↦ -((clockRateNN γ e : ℝ) * h)) he₀
    rw [hsum, Finset.sum_neg_distrib, ← Finset.sum_mul]
  have hprob_E₂ : P.real E₂ ≤ (R * h) ^ 2 := by
    have hunion : P.real (E₀ ∪ ⋃ e₀ ∈ S, E₁ e₀) =
        P.real E₀ + ∑ e₀ ∈ S, P.real (E₁ e₀) := by
      rw [measureReal_union hdisj_01 hE₁_union_meas (measure_ne_top P _) (measure_ne_top P _),
        measureReal_biUnion_finset hdisj_E₁ (fun e₀ _ ↦ hE₁_meas e₀)]
    have hsum1 : ∑ e₀ ∈ S, P.real (E₁ e₀) = R * h * Real.exp (-(R * h)) := by
      rw [Finset.sum_congr rfl fun e₀ he₀ ↦ hprob_E₁ e₀ he₀, ← Finset.sum_mul, ← Finset.sum_mul]
    have hcomp : P.real E₂ = 1 - (1 + R * h) * Real.exp (-(R * h)) := by
      dsimp only [E₂]
      rw [probReal_compl_eq_one_sub (hE₀_meas.union hE₁_union_meas), hunion, hprob_E₀, hsum1]
      ring
    rw [hcomp]
    exact one_sub_one_add_mul_exp_neg_le_sq (mul_nonneg hR_nn hh)
  have hsplit_int : ∫ ω, f ω ∂P = (∫ ω in E₀, f ω ∂P) +
      (∑ e₀ ∈ S, ∫ ω in E₁ e₀, f ω ∂P) + ∫ ω in E₂, f ω ∂P := by
    have h1 : ∫ ω, f ω ∂P = (∫ ω in E₀ ∪ ⋃ e₀ ∈ S, E₁ e₀, f ω ∂P) + ∫ ω in E₂, f ω ∂P := by
      have hu : (E₀ ∪ ⋃ e₀ ∈ S, E₁ e₀) ∪ E₂ = Set.univ := Set.union_compl_self _
      rw [← setIntegral_univ (f := f) (μ := P), ← hu,
        setIntegral_union disjoint_compl_right hE₂_meas hf_int.integrableOn hf_int.integrableOn]
    have h2 : ∫ ω in E₀ ∪ ⋃ e₀ ∈ S, E₁ e₀, f ω ∂P =
        (∫ ω in E₀, f ω ∂P) + ∫ ω in ⋃ e₀ ∈ S, E₁ e₀, f ω ∂P :=
      setIntegral_union hdisj_01 hE₁_union_meas hf_int.integrableOn hf_int.integrableOn
    have h3 : ∫ ω in ⋃ e₀ ∈ S, E₁ e₀, f ω ∂P = ∑ e₀ ∈ S, ∫ ω in E₁ e₀, f ω ∂P :=
      integral_biUnion_finset S (fun e₀ _ ↦ hE₁_meas e₀) hdisj_E₁ fun _ _ ↦ hf_int.integrableOn
    linarith
  have hint_E₀ : ∫ ω in E₀, f ω ∂P = Real.exp (-(R * h)) * weightFun α ξ := by
    have hcongr : Set.EqOn f (fun _ ↦ weightFun α ξ) E₀ := fun ω hω ↦ by
      simp [f, clampedBoxProcess_eq_self_of_zero_counts G w hγ W M ξ hω]
    rw [setIntegral_congr_fun hE₀_meas hcongr, setIntegral_const, smul_eq_mul, hprob_E₀]
  have hint_E₁ (e₀ : NeuronClockIndex V) (he₀ : e₀ ∈ S) :
      ∫ ω in E₁ e₀, f ω ∂P = (clockRateNN γ e₀ : ℝ) * h * Real.exp (-(R * h)) *
        weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) := by
    have hae : ∀ᵐ ω ∂(P.restrict (E₁ e₀)),
        f ω = weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) := by
      filter_upwards [ae_restrict_of_ae (ae_mem_goodNeuronSample (V := V)),
        ae_restrict_mem (μ := P) (hE₁_meas e₀)] with ω hgood hω
      simp [f, clampedBoxProcess_eq_step_of_single_count G w hγ hh W M ξ hgood he₀ hω.1 hω.2]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, hprob_E₁ e₀ he₀]
  have hint_E₂ : ∫ ω in E₂, f ω ∂P ≤ (R * h) ^ 2 * B := by
    have hbound : ∫ ω in E₂, f ω ∂P ≤ ∫ _ in E₂, B ∂P := by
      refine setIntegral_mono_on hf_int.integrableOn (integrable_const B).integrableOn
        hE₂_meas fun ω _ ↦ ?_
      exact weightFun_clampedBoxProcess_le G w γ hα hξ ω h
    rw [setIntegral_const, smul_eq_mul] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right hprob_E₂ hB_nn)
  have hgen_sum : ∑ e₀ ∈ S, (clockRateNN γ e₀ : ℝ) *
      (weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) - weightFun α ξ) ≤
      (c - 1 - γ) * weightFun α ξ := by
    have hsp_part : ∑ e₀ ∈ W.image Sum.inl, (clockRateNN γ e₀ : ℝ) *
        (weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) - weightFun α ξ) =
        ∑ i ∈ W, (weightFun α (spikeJumpClamp G w W M i ξ) - weightFun α ξ) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [clockRateNN]
    by_cases hpos : 0 < γ
    · have hS_eq : S = (W.image Sum.inl) ∪
          (W.biUnion fun i ↦ (Finset.range M).image fun k ↦ Sum.inr (i, k)) := by
        simp [S, activeClocks, hpos]
      have hdisj : Disjoint (W.image Sum.inl)
          (W.biUnion fun i ↦ (Finset.range M).image fun k ↦ Sum.inr (i, k)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx2
        obtain ⟨k, _, hEq⟩ := Finset.mem_image.mp hj
        cases hEq
      have hlk_part : ∑ e₀ ∈ (W.biUnion fun i ↦ (Finset.range M).image fun k ↦ Sum.inr (i, k)),
          (clockRateNN γ e₀ : ℝ) *
            (weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) - weightFun α ξ) =
          γ * ∑ i ∈ W, ∑ k ∈ Finset.range M, (weightFun α (leakJump i k ξ) - weightFun α ξ) := by
        rw [Finset.sum_biUnion]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [coe_clockRateNN hγ]
        · intro i₁ _ i₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp hx1
          obtain ⟨k₂, _, hEq⟩ := Finset.mem_image.mp hx2
          exact hne (Prod.mk.inj (Sum.inr.inj hEq)).1.symm
      rw [hS_eq, Finset.sum_union hdisj, hsp_part, hlk_part]
      exact clampedGenerator_weightFun_le G w γ hα hc hξ
    · have hγ0 : γ = 0 := le_antisymm (not_lt.mp hpos) hγ
      have hS_eq : S = W.image Sum.inl := by simp [S, activeClocks, hpos]
      rw [hS_eq, hsp_part]
      simpa [hγ0] using clampedGenerator_weightFun_le G w 0 hα hc hξ
  have hsum_step : ∑ e₀ ∈ S, (clockRateNN γ e₀ : ℝ) *
      weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) ≤
      (R + (c - 1 - γ)) * weightFun α ξ := by
    have hid : ∑ e₀ ∈ S, (clockRateNN γ e₀ : ℝ) *
        weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) =
        R * weightFun α ξ + ∑ e₀ ∈ S, (clockRateNN γ e₀ : ℝ) *
          (weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) - weightFun α ξ) := by
      have hR_sum : R * weightFun α ξ = ∑ e₀ ∈ S, (clockRateNN γ e₀ : ℝ) * weightFun α ξ := by
        dsimp only [R]; rw [Finset.sum_mul]
      rw [hR_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e₀ _ ↦ by ring
    linarith
  have hsum_E₁ : ∑ e₀ ∈ S, ∫ ω in E₁ e₀, f ω ∂P ≤
      h * Real.exp (-(R * h)) * ((R + (c - 1 - γ)) * weightFun α ξ) := by
    rw [Finset.sum_congr rfl fun e₀ he₀ ↦ hint_E₁ e₀ he₀]
    have hfac : ∑ e₀ ∈ S, (clockRateNN γ e₀ : ℝ) * h * Real.exp (-(R * h)) *
        weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) =
        h * Real.exp (-(R * h)) * ∑ e₀ ∈ S, (clockRateNN γ e₀ : ℝ) *
          weightFun α (applyClampedBoxEvent G w W M ξ (e₀, 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₀ _ ↦ by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left hsum_step (mul_nonneg hh (Real.exp_pos _).le)
  have hmain_exp : Real.exp (-(R * h)) * weightFun α ξ +
      h * Real.exp (-(R * h)) * ((R + (c - 1 - γ)) * weightFun α ξ) =
      (Real.exp (-(R * h)) * (1 + R * h)) * weightFun α ξ +
        Real.exp (-(R * h)) * ((c - 1 - γ) * h * weightFun α ξ) := by ring
  have h1 : Real.exp (-(R * h)) * (1 + R * h) ≤ 1 := by
    have hle := Real.add_one_le_exp (R * h)
    have hexp : Real.exp (-(R * h)) * Real.exp (R * h) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc Real.exp (-(R * h)) * (1 + R * h)
        ≤ Real.exp (-(R * h)) * Real.exp (R * h) := by
          gcongr; linarith
      _ = 1 := hexp
  have hξ_nn : 0 ≤ weightFun α ξ := weightFun_nonneg hα ξ
  have hξ_le : weightFun α ξ ≤ B :=
    weightFun_le_of_support_subset hα (isBoxBounded_iff.mp hξ).1 (isBoxBounded_iff.mp hξ).2
  have h2 : Real.exp (-(R * h)) * ((c - 1 - γ) * h * weightFun α ξ) ≤
      (c - 1 - γ) * h * weightFun α ξ + |c - 1 - γ| * R * B * h ^ 2 := by
    have hdiff : (Real.exp (-(R * h)) - 1) * ((c - 1 - γ) * h * weightFun α ξ) ≤
        |c - 1 - γ| * R * B * h ^ 2 := by
      calc (Real.exp (-(R * h)) - 1) * ((c - 1 - γ) * h * weightFun α ξ)
          ≤ |(Real.exp (-(R * h)) - 1) * ((c - 1 - γ) * h * weightFun α ξ)| := le_abs_self _
        _ = |Real.exp (-(R * h)) - 1| * (|c - 1 - γ| * |h| * |weightFun α ξ|) := by
            rw [abs_mul, abs_mul, abs_mul]
        _ ≤ (R * h) * (|c - 1 - γ| * h * B) := by
            rw [abs_of_nonneg hh, abs_of_nonneg hξ_nn]
            gcongr
            exact abs_exp_neg_sub_one_le (mul_nonneg hR_nn hh)
        _ = |c - 1 - γ| * R * B * h ^ 2 := by ring
    linarith
  have hterm1 : (Real.exp (-(R * h)) * (1 + R * h)) * weightFun α ξ ≤ weightFun α ξ :=
    mul_le_of_le_one_left hξ_nn h1
  calc ∫ ω, f ω ∂P
      = Real.exp (-(R * h)) * weightFun α ξ +
          (∑ e₀ ∈ S, ∫ ω in E₁ e₀, f ω ∂P) + ∫ ω in E₂, f ω ∂P := by
        rw [hsplit_int, hint_E₀]
    _ ≤ Real.exp (-(R * h)) * weightFun α ξ +
          h * Real.exp (-(R * h)) * ((R + (c - 1 - γ)) * weightFun α ξ) +
          (R * h) ^ 2 * B := by linarith [hsum_E₁, hint_E₂]
    _ = (Real.exp (-(R * h)) * (1 + R * h)) * weightFun α ξ +
          Real.exp (-(R * h)) * ((c - 1 - γ) * h * weightFun α ξ) + (R * h) ^ 2 * B := by
        linarith [hmain_exp]
    _ ≤ weightFun α ξ + ((c - 1 - γ) * h * weightFun α ξ + |c - 1 - γ| * R * B * h ^ 2) +
          (R * h) ^ 2 * B := by linarith [hterm1, h2]
    _ = (1 + (c - 1 - γ) * h) * weightFun α ξ + C_err * h ^ 2 := by
        dsimp only [C_err]; ring

private lemma streamArrival_streamBefore_eq_of_le_all {r s t : ℝ} (hr : 0 < r)
    (hts : t ≤ s) (w : ℕ → ℝ) :
    renewalCountNat streamCoord (r * t).toNNReal (streamBefore (r * s).toNNReal w) =
      renewalCountNat streamCoord (r * t).toNNReal w ∧
    ∀ n < renewalCountNat streamCoord (r * t).toNNReal w,
      streamArrival r n (streamBefore (r * s).toNNReal w) = streamArrival r n w := by
  let a : ℝ≥0 := (r * s).toNNReal
  let b : ℝ≥0 := (r * t).toNNReal
  have hba : b ≤ a := Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left hts hr.le)
  by_cases hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop
  · have hpart_lt (n : ℕ) (hn : n < renewalCountNat streamCoord a w) :
        streamPartialSum (n + 1) (streamBefore a w) = streamPartialSum (n + 1) w := by
      have hsum : ∀ m, streamPartialSum m (streamBefore a w) =
          ∑ k ∈ Finset.range m, max (streamBefore a w k) 0 := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => simp [Finset.sum_range_succ, ih]
      have hsum2 : ∀ m, streamPartialSum m w = ∑ k ∈ Finset.range m, max (w k) 0 := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih => simp [Finset.sum_range_succ, ih]
      rw [hsum, hsum2]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN : k < renewalCountNat streamCoord a w :=
        lt_of_lt_of_le (Finset.mem_range.mp hk) hn
      simp [streamBefore_apply, hkN, streamCoord_apply, Real.coe_toNNReal']
    have hnb_le : renewalCountNat streamCoord b w ≤ renewalCountNat streamCoord a w :=
      monotone_renewalCountNat streamCoord w hba
    have hstream_sb : streamBefore a (streamBefore a w) = streamBefore a w :=
      streamBefore_streamBefore_of_le le_rfl w
    have hlim_bef : Tendsto (fun n ↦ arrival streamCoord n (streamBefore a w)) atTop atTop := by
      refine tendsto_atTop.mpr fun C ↦ ?_
      obtain ⟨K, hK⟩ := exists_nat_ge (C : ℝ)
      let N := renewalCountNat streamCoord a w
      refine Filter.eventually_atTop.mpr ⟨N + K + 1, fun m hm ↦ ?_⟩
      cases m with
      | zero => omega
      | succ n =>
        have hn : N ≤ n := by omega
        have hge : (C : ℝ) ≤ (arrival streamCoord (n + 1) (streamBefore a w) : ℝ) := by
          have hsum : ∀ p, streamPartialSum p (streamBefore a w) =
              ∑ k ∈ Finset.range p, max (streamBefore a w k) 0 := fun p ↦ by
            induction p with
            | zero => simp
            | succ p ih => simp [Finset.sum_range_succ, ih]
          rw [coe_arrival_streamCoord, hsum]
          have hsub : Finset.Ico N (n + 1) ⊆ Finset.range (n + 1) := fun k hk ↦ by
            simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; exact hk.2
          have hterm : ∀ k ∈ Finset.Ico N (n + 1),
              (1 : ℝ) ≤ max (streamBefore a w k) 0 := fun k hk ↦ by
            have hkN : ¬ k < N := not_lt.mpr (Finset.mem_Ico.mp hk).1
            rw [streamBefore_apply]
            change ¬ k < N at hkN
            rw [ite_eq_right hkN]
            exact le_max_of_le_left (by linarith [NNReal.coe_nonneg a])
          have h1 : (K : ℝ) ≤ ((n + 1 - N : ℕ) : ℝ) := by exact_mod_cast (by omega : K ≤ n + 1 - N)
          calc (C : ℝ) ≤ (K : ℝ) := hK
            _ ≤ ((n + 1 - N : ℕ) : ℝ) := h1
            _ = ∑ _k ∈ Finset.Ico N (n + 1), (1 : ℝ) := by simp [Nat.card_Ico]
            _ ≤ ∑ k ∈ Finset.Ico N (n + 1), max (streamBefore a w k) 0 := Finset.sum_le_sum hterm
            _ ≤ ∑ k ∈ Finset.range (n + 1), max (streamBefore a w k) 0 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ le_max_right _ 0
        exact_mod_cast hge
    have hcount : renewalCountNat streamCoord b (streamBefore a w) =
        renewalCountNat streamCoord b w := by
      refine le_antisymm ?_ ?_
      · refine Nat.le_of_not_lt fun hlt ↦ ?_
        have harr := (le_renewalCountNat_iff hlim_bef).mp (Nat.succ_le_of_lt hlt)
        by_cases hltN : renewalCountNat streamCoord b w < renewalCountNat streamCoord a w
        · have h1 : (arrival streamCoord (renewalCountNat streamCoord b w + 1)
              (streamBefore a w) : ℝ) ≤ (b : ℝ) := by exact_mod_cast harr
          rw [coe_arrival_streamCoord, hpart_lt _ hltN, ← coe_arrival_streamCoord] at h1
          have hsucc := (le_renewalCountNat_iff hlim).mpr (by exact_mod_cast h1)
          omega
        · have hge : renewalCountNat streamCoord a w ≤ renewalCountNat streamCoord b w :=
            not_lt.mp hltN
          have hle_a : (a : ℝ) + 1 ≤
              (arrival streamCoord (renewalCountNat streamCoord b w + 1)
                (streamBefore a w) : ℝ) := by
            have hsum : ∀ p, streamPartialSum p (streamBefore a w) =
                ∑ k ∈ Finset.range p, max (streamBefore a w k) 0 := fun p ↦ by
              induction p with
              | zero => simp
              | succ p ih => simp [Finset.sum_range_succ, ih]
            rw [coe_arrival_streamCoord, hsum]
            have hmem : renewalCountNat streamCoord a w ∈
                Finset.range (renewalCountNat streamCoord b w + 1) :=
              Finset.mem_range.mpr (Nat.lt_succ_of_le hge)
            have hsingle := Finset.single_le_sum
              (f := fun k ↦ max (streamBefore a w k) 0)
              (fun _ _ ↦ le_max_right _ (0 : ℝ)) hmem
            have hval : streamBefore a w (renewalCountNat streamCoord a w) = (a : ℝ) + 1 := by
              simp [streamBefore_apply]
            rw [hval] at hsingle
            exact (le_max_left _ _).trans hsingle
          have h1 : (arrival streamCoord (renewalCountNat streamCoord b w + 1)
              (streamBefore a w) : ℝ) ≤ (b : ℝ) := by exact_mod_cast harr
          have hba_r : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
          linarith
      · refine (Nat.eq_zero_or_pos (renewalCountNat streamCoord b w)).elim
          (fun h0 ↦ h0 ▸ Nat.zero_le _) fun hpos ↦ ?_
        have hpred : (renewalCountNat streamCoord b w - 1) + 1 ≤ renewalCountNat streamCoord b w :=
          by omega
        have harr := (le_renewalCountNat_iff hlim).mp hpred
        have hltN : renewalCountNat streamCoord b w - 1 < renewalCountNat streamCoord a w := by
          omega
        have h1 : (arrival streamCoord ((renewalCountNat streamCoord b w - 1) + 1)
            (streamBefore a w) : ℝ) ≤ (b : ℝ) := by
          rw [coe_arrival_streamCoord, hpart_lt _ hltN, ← coe_arrival_streamCoord]
          exact_mod_cast harr
        have h2 := (le_renewalCountNat_iff hlim_bef).mpr (by exact_mod_cast h1)
        omega
    refine ⟨hcount, fun n hn ↦ ?_⟩
    rw [streamArrival_def, ite_eq_left hr, streamArrival_def, ite_eq_left hr,
      hpart_lt n (hn.trans_le hnb_le)]
  · have hnb : renewalCountNat streamCoord b w = 0 :=
      renewalCountNat_eq_zero_of_not_tendsto streamCoord hlim b
    have hna : renewalCountNat streamCoord a w = 0 :=
      renewalCountNat_eq_zero_of_not_tendsto streamCoord hlim a
    have hsb : streamBefore a w = fun _ ↦ (a : ℝ) + 1 := by
      funext k; simp [streamBefore_apply, hna]
    have hcoord : ∀ k, streamCoord k (streamBefore a w) = a + 1 := fun k ↦ by
      ext; simp [hsb, streamCoord_apply]
    have hlim_bef : Tendsto (fun n ↦ arrival streamCoord n (streamBefore a w)) atTop atTop := by
      have harr (n : ℕ) : arrival streamCoord n (streamBefore a w) = n • (a + 1) := by
        rw [arrival_def, Finset.sum_congr rfl fun i _ ↦ hcoord i, Finset.sum_const,
          Finset.card_range]
      simp_rw [harr]
      refine tendsto_atTop_atTop.mpr fun B ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (B : ℝ)
      refine ⟨N, fun n hn ↦ ?_⟩
      change (B : ℝ) ≤ ((n • (a + 1) : ℝ≥0) : ℝ)
      rw [NNReal.coe_nsmul, nsmul_eq_mul, NNReal.coe_add, NNReal.coe_one]
      have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have ha' : (1 : ℝ) ≤ (a : ℝ) + 1 := by linarith [a.coe_nonneg]
      nlinarith
    have hcount_bef : renewalCountNat streamCoord b (streamBefore a w) = 0 := by
      refine (renewalCountNat_eq_iff hlim_bef).mpr ⟨by simp, ?_⟩
      rw [arrival_succ, arrival_zero, zero_add, hcoord 0]
      exact lt_of_le_of_lt hba (lt_add_one a)
    exact ⟨hcount_bef.trans hnb.symm, fun n hn ↦ by rw [hnb] at hn; omega⟩

private lemma sort_eq_sort_of_imp' {α : Type*} (lo₁ lo₂ : LinearOrder α) (E : Finset α)
    (hord : ∀ a ∈ E, ∀ b ∈ E, lo₁.le a b → lo₂.le a b) :
    (let _ := lo₁; E.sort (· ≤ ·)) = (let _ := lo₂; E.sort (· ≤ ·)) := by
  let L₁ : List α := by let _ := lo₁; exact E.sort (· ≤ ·)
  let L₂ : List α := by let _ := lo₂; exact E.sort (· ≤ ·)
  have hnd₁ : L₁.Nodup := by let _ := lo₁; exact E.sort_nodup (· ≤ ·)
  have hnd₂ : L₂.Nodup := by let _ := lo₂; exact E.sort_nodup (· ≤ ·)
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun x ↦ by
    have hm1 : x ∈ L₁ ↔ x ∈ E := by let _ := lo₁; exact E.mem_sort (· ≤ ·)
    have hm2 : x ∈ L₂ ↔ x ∈ E := by let _ := lo₂; exact E.mem_sort (· ≤ ·)
    exact hm1.trans hm2.symm
  have hpair₁ : L₁.Pairwise lo₂.le := by
    have hp1 : L₁.Pairwise lo₁.le := by let _ := lo₁; exact E.pairwise_sort (· ≤ ·)
    refine hp1.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have haE : a ∈ E := by let _ := lo₁; exact (E.mem_sort (· ≤ ·)).mp ha
    have hbE : b ∈ E := by let _ := lo₁; exact (E.mem_sort (· ≤ ·)).mp hb
    exact hord a haE b hbE hab
  have hpair₂ : L₂.Pairwise lo₂.le := by let _ := lo₂; exact E.pairwise_sort (· ≤ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ lo₂.le_antisymm _ _ h1 h2) hpair₁ hpair₂

/-- Past-clock invariance of `clampedBoxProcess` on `[0, s]`. -/
theorem clampedBoxProcess_neuronBefore_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) {γ s t : ℝ} (hts : t ≤ s)
    (W : Finset V) (M : ℕ) (η : NeuronConfig V) (ω : NeuronClockSample V) :
    clampedBoxProcess G w γ W M η (neuronBefore γ s ω) t =
      clampedBoxProcess G w γ W M η ω t := by
  have hsp : boxSpikeEvents W (neuronBefore γ s ω) t = boxSpikeEvents W ω t := by
    ext p
    simp only [mem_boxSpikeEvents_iff, neuronBefore_inl]
    constructor
    · rintro ⟨i, hi, n, hn, rfl, h0, hle⟩
      have heq := streamArrival_streamBefore_eq_of_le_all one_pos hts (ω (.inl i))
      simp only [one_mul] at heq
      rw [heq.1] at hn; rw [heq.2 n hn] at h0 hle
      exact ⟨i, hi, n, hn, rfl, h0, hle⟩
    · rintro ⟨i, hi, n, hn, rfl, h0, hle⟩
      have heq := streamArrival_streamBefore_eq_of_le_all one_pos hts (ω (.inl i))
      simp only [one_mul] at heq
      refine ⟨i, hi, n, heq.1 ▸ hn, rfl, ?_, ?_⟩ <;> rwa [heq.2 n hn]
  have hlk : clampedBoxLeakEvents γ W M (neuronBefore γ s ω) t =
      clampedBoxLeakEvents γ W M ω t := by
    by_cases hpos : 0 < γ
    · ext p
      simp only [mem_clampedBoxLeakEvents_iff, neuronBefore_inr]
      constructor
      · rintro ⟨i, hi, k, hk, n, hn, rfl, h0, hle⟩
        have heq := streamArrival_streamBefore_eq_of_le_all hpos hts (ω (.inr (i, k)))
        rw [heq.1] at hn; rw [heq.2 n hn] at h0 hle
        exact ⟨i, hi, k, hk, n, hn, rfl, h0, hle⟩
      · rintro ⟨i, hi, k, hk, n, hn, rfl, h0, hle⟩
        have heq := streamArrival_streamBefore_eq_of_le_all hpos hts (ω (.inr (i, k)))
        refine ⟨i, hi, k, hk, n, heq.1 ▸ hn, rfl, ?_, ?_⟩ <;> rwa [heq.2 n hn]
    · rw [clampedBoxLeakEvents_eq_empty_of_nonpos_gamma (not_lt.mp hpos),
        clampedBoxLeakEvents_eq_empty_of_nonpos_gamma (not_lt.mp hpos)]
  let E := boxSpikeEvents W ω t ∪ clampedBoxLeakEvents γ W M ω t
  have hkey : ∀ p ∈ E, neuronEventKey γ (neuronBefore γ s ω) p = neuronEventKey γ ω p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hpS | hpL
    · obtain ⟨i, _, n, hn, rfl, _⟩ := mem_boxSpikeEvents_iff.mp hpS
      have heq := streamArrival_streamBefore_eq_of_le_all one_pos hts (ω (.inl i))
      simp only [one_mul] at heq
      have h1 : neuronEventKey γ (neuronBefore γ s ω) (.inl i, n) =
          toLex (streamArrival 1 n (neuronBefore γ s ω (.inl i)),
            toLex (false, toLex (i, toLex (0, n)))) := rfl
      have h2 : neuronEventKey γ ω (.inl i, n) =
          toLex (streamArrival 1 n (ω (.inl i)), toLex (false, toLex (i, toLex (0, n)))) := rfl
      rw [h1, h2, neuronBefore_inl, heq.2 n hn]
    · obtain ⟨i, _, k, _, n, hn, rfl, h0, _⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
      have hpos : 0 < γ := by
        by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      have heq := streamArrival_streamBefore_eq_of_le_all hpos hts (ω (.inr (i, k)))
      have h1 : neuronEventKey γ (neuronBefore γ s ω) (.inr (i, k), n) =
          toLex (streamArrival γ n (neuronBefore γ s ω (.inr (i, k))),
            toLex (true, toLex (i, toLex (k, n)))) := rfl
      have h2 : neuronEventKey γ ω (.inr (i, k), n) =
          toLex (streamArrival γ n (ω (.inr (i, k))),
            toLex (true, toLex (i, toLex (k, n)))) := rfl
      rw [h1, h2, neuronBefore_inr, heq.2 n hn]
  have hsort :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) :=
         neuronEventLinearOrder γ (neuronBefore γ s ω)
       E.sort (· ≤ ·)) =
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E.sort (· ≤ ·)) := by
    refine sort_eq_sort_of_imp' (neuronEventLinearOrder γ (neuronBefore γ s ω))
      (neuronEventLinearOrder γ ω) E fun a ha b hb hab ↦ ?_
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    change neuronEventKey γ ω a ≤ neuronEventKey γ ω b
    rw [← hkey a ha, ← hkey b hb]
    exact hab
  rw [clampedBoxProcess_def, clampedBoxProcess_def, hsp, hlk]
  change (let _ := neuronEventLinearOrder γ (neuronBefore γ s ω); E.sort (· ≤ ·)).foldl _ η =
    (let _ := neuronEventLinearOrder γ ω; E.sort (· ≤ ·)).foldl _ η
  rw [hsort]

private lemma add_streamArrival_streamRestart_eq' {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    {w : ℕ → ℝ} (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) (n : ℕ) :
    s + streamArrival r n (streamRestart (r * s).toNNReal w) =
      streamArrival r (renewalCountNat streamCoord (r * s).toNNReal w + n) w := by
  let t : ℝ≥0 := (r * s).toNNReal
  have ht_coe : (t : ℝ) = r * s := Real.coe_toNNReal (r * s) (mul_nonneg hr.le hs)
  have hsum : ∀ p, streamPartialSum p (streamRestart t w) =
      ∑ k ∈ Finset.range p, max (streamRestart t w k) 0 := fun p ↦ by
    induction p with
    | zero => simp
    | succ p ih => simp [Finset.sum_range_succ, ih]
  have hpart : streamPartialSum (n + 1) (streamRestart t w) =
      (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ) := by
    rw [hsum]
    simp only [arrival_def, NNReal.coe_sum, streamRestart_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ max_eq_left (NNReal.coe_nonneg _)
  rw [streamArrival_def, ite_eq_left hr, streamArrival_def, ite_eq_left hr, hpart]
  have hadd := congrArg NNReal.toReal (add_arrival_renewalRestart hlim t n)
  simp only [NNReal.coe_add, ht_coe, coe_arrival_streamCoord] at hadd
  rw [show s + (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ) / r =
      (r * s + (arrival (renewalRestart streamCoord t) (n + 1) w : ℝ)) / r by field_simp,
    hadd]

private lemma tendsto_arrival_streamRestart_atTop' {a : ℝ≥0} {w : ℕ → ℝ}
    (hlim : Tendsto (fun n ↦ arrival streamCoord n w) atTop atTop) :
    Tendsto (fun n ↦ arrival streamCoord n (streamRestart a w)) atTop atTop := by
  have hpart (n : ℕ) : arrival streamCoord (n + 1) (streamRestart a w) =
      arrival (renewalRestart streamCoord a) (n + 1) w := by
    simp only [arrival_def, streamCoord_apply, streamRestart_apply, Real.toNNReal_coe]
  refine tendsto_atTop.mpr fun B ↦ ?_
  let N := renewalCountNat streamCoord a w
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hlim (a + B))
  refine Filter.eventually_atTop.mpr ⟨M + 1, fun m hm ↦ ?_⟩
  cases m with
  | zero => omega
  | succ n =>
    rw [hpart n]
    have hadd := add_arrival_renewalRestart hlim a n
    have hge : a + B ≤ arrival streamCoord (N + n + 1) w := hM (N + n + 1) (by omega)
    dsimp only [N] at hge
    rw [← hadd] at hge
    exact le_of_add_le_add_left hge

private lemma strictMono_streamArrival_of_pos' {rate : ℝ} (hr : 0 < rate) {w : ℕ → ℝ}
    (hpos : ∀ k, 0 < w k) : StrictMono fun n ↦ streamArrival rate n w :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [streamArrival_def, ite_eq_left hr, streamArrival_def, ite_eq_left hr,
      streamPartialSum_succ (n + 1)]
    exact div_lt_div_of_pos_right (lt_add_of_pos_right _ (lt_max_of_lt_left (hpos (n + 1)))) hr

private lemma finset_sort_split_filter'' {α : Type*} (lo : LinearOrder α)
    (E : Finset α) (p : α → Prop) [DecidablePred p]
    (hlt : ∀ a ∈ E, ∀ b ∈ E, p a → ¬ p b → lo.lt a b) :
    E.sort (· ≤ ·) = (E.filter p).sort (· ≤ ·) ++ (E.filter fun a ↦ ¬ p a).sort (· ≤ ·) := by
  classical
  let L := (E.filter p).sort (· ≤ ·) ++ (E.filter fun a ↦ ¬ p a).sort (· ≤ ·)
  have hdisj : ∀ a ∈ (E.filter p).sort (· ≤ ·),
      ∀ b ∈ (E.filter fun a ↦ ¬ p a).sort (· ≤ ·), a ≠ b := by
    intro a ha b hb hab; subst hab
    have h1 := Finset.mem_filter.mp (((E.filter p).mem_sort (· ≤ ·)).mp ha)
    have h2 := Finset.mem_filter.mp (((E.filter fun a ↦ ¬ p a).mem_sort (· ≤ ·)).mp hb)
    exact h2.2 h1.2
  have hnd : L.Nodup := List.nodup_append.mpr
    ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, hdisj⟩
  have hpair : L.Pairwise (· ≤ ·) := by
    refine List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _, ?_⟩
    intro a ha b hb
    have ha' := Finset.mem_filter.mp (((E.filter p).mem_sort (· ≤ ·)).mp ha)
    have hb' := Finset.mem_filter.mp (((E.filter fun a ↦ ¬ p a).mem_sort (· ≤ ·)).mp hb)
    exact (hlt a ha'.1 b hb'.1 ha'.2 hb'.2).le
  have hto : L.toFinset = E := by
    ext x; simp only [L, List.mem_toFinset, List.mem_append, Finset.mem_sort, Finset.mem_filter]
    tauto
  conv_lhs => rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) hnd).mpr hpair

private lemma sort_eq_map_of_order' {α β : Type*} (lo₁ : LinearOrder α)
    (lo₂ : LinearOrder β) (E₁ : Finset α) (E₂ : Finset β) (f : α → β)
    (hf : Function.Injective f) (himg : ∀ b, b ∈ E₂ ↔ ∃ a ∈ E₁, f a = b)
    (hord : ∀ a ∈ E₁, ∀ b ∈ E₁, lo₁.le a b ↔ lo₂.le (f a) (f b)) :
    (let _ := lo₁; E₁.sort (· ≤ ·)).map f = (let _ := lo₂; E₂.sort (· ≤ ·)) := by
  let L₁ : List β := (let _ := lo₁; E₁.sort (· ≤ ·)).map f
  let L₂ : List β := by let _ := lo₂; exact E₂.sort (· ≤ ·)
  have hnd₁ : L₁.Nodup := by let _ := lo₁; exact (E₁.sort_nodup (· ≤ ·)).map hf
  have hnd₂ : L₂.Nodup := by let _ := lo₂; exact E₂.sort_nodup (· ≤ ·)
  have hperm : L₁.Perm L₂ := (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun b ↦ by
    simp only [L₁, L₂, List.mem_map]
    have hm1 : ∀ a : α, a ∈ (let _ := lo₁; E₁.sort (· ≤ ·)) ↔ a ∈ E₁ := fun a ↦ by
      let _ := lo₁; exact E₁.mem_sort (· ≤ ·)
    have hm2 : b ∈ (let _ := lo₂; E₂.sort (· ≤ ·)) ↔ b ∈ E₂ := by
      let _ := lo₂; exact E₂.mem_sort (· ≤ ·)
    simp_rw [hm1, hm2]
    exact (himg b).symm
  have hpair₁ : L₁.Pairwise lo₂.le := by
    rw [List.pairwise_map]
    have hp1 : (let _ := lo₁; E₁.sort (· ≤ ·)).Pairwise lo₁.le := by
      let _ := lo₁; exact E₁.pairwise_sort (· ≤ ·)
    refine hp1.imp_of_mem fun {a b} ha hb hab ↦ ?_
    have haE : a ∈ E₁ := by let _ := lo₁; exact (E₁.mem_sort (· ≤ ·)).mp ha
    have hbE : b ∈ E₁ := by let _ := lo₁; exact (E₁.mem_sort (· ≤ ·)).mp hb
    exact (hord a haE b hbE).mp hab
  have hpair₂ : L₂.Pairwise lo₂.le := by let _ := lo₂; exact E₂.pairwise_sort (· ≤ ·)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ lo₂.le_antisymm _ _ h1 h2) hpair₁ hpair₂

private lemma foldl_map_applyClampedBoxEvent {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) (W : Finset V) (M : ℕ)
    (f : NeuronClockIndex V × ℕ → NeuronClockIndex V × ℕ) (hf : ∀ p, (f p).1 = p.1) :
    ∀ (l : List (NeuronClockIndex V × ℕ)) (ξ : NeuronConfig V),
      (l.map f).foldl (applyClampedBoxEvent G w W M) ξ =
        l.foldl (applyClampedBoxEvent G w W M) ξ
  | [], _ => rfl
  | p :: l, ξ => by
    have hstep : applyClampedBoxEvent G w W M ξ (f p) = applyClampedBoxEvent G w W M ξ p := by
      have hf' : (f p).1 = p.1 := hf p
      rcases h1 : f p with ⟨c', n'⟩
      rcases p with ⟨c, n⟩
      have hc : c' = c := by rw [h1] at hf'; exact hf'
      subst c'
      rcases c with i | ⟨i, k⟩ <;> simp
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep]
    exact foldl_map_applyClampedBoxEvent G w W M f hf l _

/-- Exact graphical restart identity for `clampedBoxProcess` on `GoodNeuronSample V`. -/
theorem clampedBoxProcess_add_eq_neuronRestart {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (w : V → V → ℕ) {γ s t : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (W : Finset V) (M : ℕ) (η : NeuronConfig V) {ω : NeuronClockSample V}
    (hgood : ω ∈ GoodNeuronSample V) :
    clampedBoxProcess G w γ W M η ω (s + t) =
      clampedBoxProcess G w γ W M (clampedBoxProcess G w γ W M η ω s)
        (neuronRestart γ s ω) t := by
  classical
  have hpos := (mem_goodNeuronSample_iff.mp hgood).1
  have hlim := (mem_goodNeuronSample_iff.mp hgood).2.1
  let E_st := boxSpikeEvents W ω (s + t) ∪ clampedBoxLeakEvents γ W M ω (s + t)
  let E_s := boxSpikeEvents W ω s ∪ clampedBoxLeakEvents γ W M ω s
  let E_r := boxSpikeEvents W (neuronRestart γ s ω) t ∪
    clampedBoxLeakEvents γ W M (neuronRestart γ s ω) t
  let E_le := E_st.filter fun p ↦ clockArrivalTime γ ω p ≤ s
  let E_gt := E_st.filter fun p ↦ s < clockArrivalTime γ ω p
  have hEs_eq : E_s = E_le := by
    ext p
    simp only [E_s, E_le, E_st, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro (hpS | hpL)
      · obtain ⟨i, hi, n, rfl, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
        exact ⟨Or.inl ((mem_boxSpikeEvents_le_iff hlim).mpr
          ⟨i, hi, n, rfl, h0, hle.trans (le_add_of_nonneg_right ht)⟩), hle⟩
      · obtain ⟨i, hi, k, hk, n, _, rfl, h0, hle⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
        have hposγ : 0 < γ := by
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
        have hle' := hle.trans (le_add_of_nonneg_right ht)
        have harr : arrival streamCoord (n + 1) (ω (.inr (i, k))) ≤ (γ * (s + t)).toNNReal := by
          have : (arrival streamCoord (n + 1) (ω (.inr (i, k))) : ℝ) ≤
              ((γ * (s + t)).toNNReal : ℝ) := by
            rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hγ (add_nonneg hs ht))]
            rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle'
            nlinarith
          exact_mod_cast this
        exact ⟨Or.inr (mem_clampedBoxLeakEvents_iff.mpr
          ⟨i, hi, k, hk, n,
            Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr),
            rfl, h0, hle'⟩), hle⟩
    · rintro ⟨hpS | hpL, hle_s⟩
      · obtain ⟨i, hi, n, rfl, h0, _⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
        exact Or.inl ((mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, n, rfl, h0, hle_s⟩)
      · obtain ⟨i, hi, k, hk, n, _, rfl, h0, _⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
        have hposγ : 0 < γ := by
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
        have harr : arrival streamCoord (n + 1) (ω (.inr (i, k))) ≤ (γ * s).toNNReal := by
          have : (arrival streamCoord (n + 1) (ω (.inr (i, k))) : ℝ) ≤ ((γ * s).toNNReal : ℝ) := by
            rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hγ hs)]
            have hle_s' : streamArrival γ n (ω (.inr (i, k))) ≤ s := hle_s
            rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle_s'
            linarith
          exact_mod_cast this
        exact Or.inr (mem_clampedBoxLeakEvents_iff.mpr
          ⟨i, hi, k, hk, n,
            Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr),
            rfl, h0, hle_s⟩)
  let mapEv : NeuronClockIndex V × ℕ → NeuronClockIndex V × ℕ
    | (.inl i, n) => (.inl i, renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n)
    | (.inr (i, k), n) =>
      (.inr (i, k), renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n)
  have hmap_fst (p : NeuronClockIndex V × ℕ) : (mapEv p).1 = p.1 := by
    rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
  have hmap_inj : Function.Injective mapEv := by
    rintro ⟨c₁, n₁⟩ ⟨c₂, n₂⟩ h
    rcases c₁ with i₁ | ⟨i₁, k₁⟩ <;> rcases c₂ with i₂ | ⟨i₂, k₂⟩
    · simp only [mapEv, Prod.mk.injEq, Sum.inl.injEq] at h
      rcases h with ⟨rfl, hn⟩; congr 1; omega
    · simp only [mapEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [mapEv, Prod.mk.injEq, reduceCtorEq, false_and] at h
    · simp only [mapEv, Prod.mk.injEq, Sum.inr.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hn⟩; congr 1; omega
  have hlim_r (c : NeuronClockIndex V) :
      Tendsto (fun n ↦ arrival streamCoord n (neuronRestart γ s ω c)) atTop atTop := by
    rcases c with i | ⟨i, k⟩
    · exact tendsto_arrival_streamRestart_atTop' (hlim (.inl i))
    · exact tendsto_arrival_streamRestart_atTop' (hlim (.inr (i, k)))
  have hEr_img : E_r.image mapEv = E_gt := by
    ext p
    simp only [E_r, E_gt, E_st, Finset.mem_image, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨⟨c, n⟩, hpS | hpL, rfl⟩
      · obtain ⟨i, hi, n', hEq, h0, hle⟩ := (mem_boxSpikeEvents_le_iff hlim_r).mp hpS
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        rw [neuronRestart_inl] at h0 hle
        have hadd := add_streamArrival_streamRestart_eq' one_pos hs (hlim (.inl i)) n
        simp only [one_mul] at hadd
        have h0' : 0 < streamArrival 1
            (renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n) (ω (.inl i)) := by
          rw [← hadd]; exact add_pos_of_nonneg_of_pos hs h0
        have hs' : s < streamArrival 1
            (renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n) (ω (.inl i)) := by
          rw [← hadd]; linarith
        have hle' : streamArrival 1
            (renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n) (ω (.inl i)) ≤ s + t := by
          rw [← hadd]; linarith
        exact ⟨Or.inl ((mem_boxSpikeEvents_le_iff hlim).mpr ⟨i, hi, _, rfl, h0', hle'⟩), hs'⟩
      · obtain ⟨i, hi, k, hk, n', _, hEq, h0, hle⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        have hposγ : 0 < γ := by
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
        rw [neuronRestart_inr] at h0 hle
        have hadd := add_streamArrival_streamRestart_eq' hposγ hs (hlim (.inr (i, k))) n
        have h0' : 0 < streamArrival γ
            (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n)
            (ω (.inr (i, k))) := by
          rw [← hadd]; exact add_pos_of_nonneg_of_pos hs h0
        have hs' : s < streamArrival γ
            (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n)
            (ω (.inr (i, k))) := by
          rw [← hadd]; linarith
        have hle' : streamArrival γ
            (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n)
            (ω (.inr (i, k))) ≤ s + t := by
          rw [← hadd]; linarith
        have harr : arrival streamCoord
            (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n + 1)
            (ω (.inr (i, k))) ≤ (γ * (s + t)).toNNReal := by
          have : (arrival streamCoord
              (renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n + 1)
              (ω (.inr (i, k))) : ℝ) ≤ ((γ * (s + t)).toNNReal : ℝ) := by
            rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hγ (add_nonneg hs ht))]
            rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle'
            nlinarith
          exact_mod_cast this
        exact ⟨Or.inr (mem_clampedBoxLeakEvents_iff.mpr ⟨i, hi, k, hk, _,
          Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim (.inr (i, k)))).mpr harr),
          rfl, h0', hle'⟩), hs'⟩
    · rintro ⟨hpS | hpL, hgt⟩
      · obtain ⟨i, hi, m, rfl, _, hle⟩ := (mem_boxSpikeEvents_le_iff hlim).mp hpS
        have hm_ge : renewalCountNat streamCoord s.toNNReal (ω (.inl i)) ≤ m := by
          by_contra hlt
          have harr := (le_renewalCountNat_iff (hlim (.inl i))).mp
            (Nat.succ_le_of_lt (not_le.mp hlt))
          have hle_s : streamArrival 1 m (ω (.inl i)) ≤ s := by
            rw [streamArrival_def, ite_eq_left one_pos, div_one, ← coe_arrival_streamCoord]
            have : (arrival streamCoord (m + 1) (ω (.inl i)) : ℝ) ≤ (s.toNNReal : ℝ) := by
              exact_mod_cast harr
            rwa [Real.coe_toNNReal s hs] at this
          rw [clockArrivalTime_inl] at hgt; linarith
        let n := m - renewalCountNat streamCoord s.toNNReal (ω (.inl i))
        have hm_eq : renewalCountNat streamCoord s.toNNReal (ω (.inl i)) + n = m :=
          Nat.add_sub_of_le hm_ge
        have hadd := add_streamArrival_streamRestart_eq' one_pos hs (hlim (.inl i)) n
        simp only [one_mul, hm_eq] at hadd
        rw [clockArrivalTime_inl] at hgt
        refine ⟨(.inl i, n), Or.inl ((mem_boxSpikeEvents_le_iff hlim_r).mpr
          ⟨i, hi, n, rfl, by rw [neuronRestart_inl]; linarith,
            by rw [neuronRestart_inl]; linarith⟩),
          by simp [mapEv, hm_eq]⟩
      · obtain ⟨i, hi, k, hk, m, _, rfl, h0, hle⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
        have hposγ : 0 < γ := by
          by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
        have hm_ge : renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) ≤ m := by
          by_contra hlt
          have harr := (le_renewalCountNat_iff (hlim (.inr (i, k)))).mp
            (Nat.succ_le_of_lt (not_le.mp hlt))
          have hle_s : streamArrival γ m (ω (.inr (i, k))) ≤ s := by
            rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ, ← coe_arrival_streamCoord]
            have : (arrival streamCoord (m + 1) (ω (.inr (i, k))) : ℝ) ≤
                ((γ * s).toNNReal : ℝ) := by exact_mod_cast harr
            rw [Real.coe_toNNReal _ (mul_nonneg hγ hs)] at this
            linarith
          rw [clockArrivalTime_inr] at hgt; linarith
        let n := m - renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k)))
        have hm_eq : renewalCountNat streamCoord (γ * s).toNNReal (ω (.inr (i, k))) + n = m :=
          Nat.add_sub_of_le hm_ge
        have hadd := add_streamArrival_streamRestart_eq' hposγ hs (hlim (.inr (i, k))) n
        rw [hm_eq] at hadd
        rw [clockArrivalTime_inr] at hgt
        have h0' : 0 < streamArrival γ n (neuronRestart γ s ω (.inr (i, k))) := by
          rw [neuronRestart_inr]; linarith
        have hle' : streamArrival γ n (neuronRestart γ s ω (.inr (i, k))) ≤ t := by
          rw [neuronRestart_inr]; linarith
        have harr : arrival streamCoord (n + 1) (neuronRestart γ s ω (.inr (i, k))) ≤
            (γ * t).toNNReal := by
          have : (arrival streamCoord (n + 1) (neuronRestart γ s ω (.inr (i, k))) : ℝ) ≤
              ((γ * t).toNNReal : ℝ) := by
            rw [coe_arrival_streamCoord, Real.coe_toNNReal _ (mul_nonneg hγ ht)]
            rw [streamArrival_def, ite_eq_left hposγ, div_le_iff₀ hposγ] at hle'
            linarith
          exact_mod_cast this
        refine ⟨(.inr (i, k), n), Or.inr (mem_clampedBoxLeakEvents_iff.mpr
          ⟨i, hi, k, hk, n,
            Nat.lt_of_succ_le ((le_renewalCountNat_iff (hlim_r (.inr (i, k)))).mpr harr),
            rfl, h0', hle'⟩), by simp [mapEv, hm_eq]⟩
  have hadd_arr (p : NeuronClockIndex V × ℕ) (hp : p ∈ E_r) :
      clockArrivalTime γ ω (mapEv p) = s + clockArrivalTime γ (neuronRestart γ s ω) p := by
    rcases Finset.mem_union.mp hp with hpS | hpL
    · obtain ⟨i, _, n, _, rfl, _, _⟩ := mem_boxSpikeEvents_iff.mp hpS
      simpa [one_mul, mapEv] using
        (add_streamArrival_streamRestart_eq' one_pos hs (hlim (.inl i)) n).symm
    · obtain ⟨i, _, k, _, n, _, rfl, h0, _⟩ := mem_clampedBoxLeakEvents_iff.mp hpL
      have hposγ : 0 < γ := by
        by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      simpa [mapEv] using (add_streamArrival_streamRestart_eq' hposγ hs (hlim (.inr (i, k))) n).symm
  have hord : ∀ a ∈ E_r, ∀ b ∈ E_r,
      (neuronEventLinearOrder γ (neuronRestart γ s ω)).le a b ↔
        (neuronEventLinearOrder γ ω).le (mapEv a) (mapEv b) := by
    intro a ha b hb
    let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
    change neuronEventKey γ (neuronRestart γ s ω) a ≤ neuronEventKey γ (neuronRestart γ s ω) b ↔
      neuronEventKey γ ω (mapEv a) ≤ neuronEventKey γ ω (mapEv b)
    have hkey_le (ω' : NeuronClockSample V) (p q : NeuronClockIndex V × ℕ) :
        neuronEventKey γ ω' p ≤ neuronEventKey γ ω' q ↔
          clockArrivalTime γ ω' p < clockArrivalTime γ ω' q ∨
            (clockArrivalTime γ ω' p = clockArrivalTime γ ω' q ∧
              (match p.1 with
              | .inl i => toLex (false, toLex (i, toLex (0, p.2)))
              | .inr (i, k) => toLex (true, toLex (i, toLex (k, p.2)))) ≤
              (match q.1 with
              | .inl i => toLex (false, toLex (i, toLex (0, q.2)))
              | .inr (i, k) => toLex (true, toLex (i, toLex (k, q.2))))) := by
      have h1 : neuronEventKey γ ω' p = toLex (clockArrivalTime γ ω' p,
          match p.1 with
          | .inl i => toLex (false, toLex (i, toLex (0, p.2)))
          | .inr (i, k) => toLex (true, toLex (i, toLex (k, p.2)))) := by
        rcases p with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
      have h2 : neuronEventKey γ ω' q = toLex (clockArrivalTime γ ω' q,
          match q.1 with
          | .inl i => toLex (false, toLex (i, toLex (0, q.2)))
          | .inr (i, k) => toLex (true, toLex (i, toLex (k, q.2)))) := by
        rcases q with ⟨c, n⟩; rcases c with i | ⟨i, k⟩ <;> rfl
      rw [h1, h2]
      exact Prod.Lex.toLex_le_toLex
    rw [hkey_le _ a b, hkey_le _ (mapEv a) (mapEv b), hadd_arr a ha, hadd_arr b hb]
    by_cases hcab : a.1 = b.1
    · rcases a with ⟨ca, na⟩; rcases b with ⟨cb, nb⟩
      dsimp only at hcab; subst hcab
      have hr : 0 < match ca with | .inl _ => (1 : ℝ) | .inr _ => γ := by
        rcases ca with i | ⟨i, k⟩
        · exact one_pos
        · rcases Finset.mem_union.mp ha with haS | haL
          · obtain ⟨_, _, _, _, hEq, _⟩ := mem_boxSpikeEvents_iff.mp haS; cases hEq
          · obtain ⟨_, _, _, _, _, _, _, h0, _⟩ := mem_clampedBoxLeakEvents_iff.mp haL
            by_contra hnp; rw [streamArrival_def, ite_eq_right hnp] at h0; linarith
      have hcmp (n₁ n₂ : ℕ) (h12 : n₁ < n₂) (h1 : (ca, n₁) ∈ E_r) (h2 : (ca, n₂) ∈ E_r) :
          clockArrivalTime γ (neuronRestart γ s ω) (ca, n₁) <
            clockArrivalTime γ (neuronRestart γ s ω) (ca, n₂) := by
        have hlt_orig : clockArrivalTime γ ω (mapEv (ca, n₁)) <
            clockArrivalTime γ ω (mapEv (ca, n₂)) := by
          rcases ca with i | ⟨i, k⟩
          · exact strictMono_streamArrival_of_pos' one_pos (hpos (.inl i))
              (Nat.add_lt_add_left h12 _)
          · exact strictMono_streamArrival_of_pos' hr (hpos (.inr (i, k)))
              (Nat.add_lt_add_left h12 _)
        rw [hadd_arr (ca, n₁) h1, hadd_arr (ca, n₂) h2] at hlt_orig
        linarith
      rcases lt_trichotomy na nb with hlt | rfl | hgt
      · have hc := hcmp na nb hlt ha hb; simp [hc, hc.ne, add_lt_add_iff_left]
      · simp
      · have hc := hcmp nb na hgt hb ha; simp [hc.not_gt, hc.ne', add_lt_add_iff_left]
    · have htag_iff :
          ((match a.1 with
            | .inl i => toLex (false, toLex (i, toLex (0, a.2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, a.2)))) ≤
            (match b.1 with
            | .inl i => toLex (false, toLex (i, toLex (0, b.2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, b.2))))) ↔
          ((match (mapEv a).1 with
            | .inl i => toLex (false, toLex (i, toLex (0, (mapEv a).2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, (mapEv a).2)))) ≤
            (match (mapEv b).1 with
            | .inl i => toLex (false, toLex (i, toLex (0, (mapEv b).2)))
            | .inr (i, k) => toLex (true, toLex (i, toLex (k, (mapEv b).2))))) := by
        rcases a with ⟨ca, na⟩; rcases b with ⟨cb, nb⟩
        rcases ca with ia | ⟨ia, ka⟩ <;> rcases cb with ib | ⟨ib, kb⟩ <;> simp only [mapEv]
        · have hne : ia ≠ ib := fun h ↦ hcab (congrArg Sum.inl h)
          simp only [Prod.Lex.toLex_le_toLex, lt_self_iff_false, false_and, false_or, true_and,
            hne]
        · simp [Prod.Lex.toLex_le_toLex]
        · simp [Prod.Lex.toLex_le_toLex]
        · have hne : (ia, ka) ≠ (ib, kb) := fun h ↦ hcab (congrArg Sum.inr h)
          by_cases hia : ia = ib
          · subst hia
            have hkne : ka ≠ kb := fun h ↦ hne (congrArg (Prod.mk ia) h)
            simp [Prod.Lex.toLex_le_toLex, hkne]
          · simp [Prod.Lex.toLex_le_toLex, hia]
      simp only [add_lt_add_iff_left, add_left_cancel_iff, htag_iff]
  have hsplit :
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_st.sort (· ≤ ·)) =
      (let _ : LinearOrder (NeuronClockIndex V × ℕ) := neuronEventLinearOrder γ ω
       E_le.sort (· ≤ ·) ++ E_gt.sort (· ≤ ·)) := by
    let lo := neuronEventLinearOrder γ ω
    have heq := finset_sort_split_filter'' lo E_st (fun p ↦ clockArrivalTime γ ω p ≤ s)
      fun a _ b _ ha hb ↦ by
        rw [not_le] at hb
        let _ : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
        have hlt_arr : clockArrivalTime γ ω a < clockArrivalTime γ ω b := lt_of_le_of_lt ha hb
        have hlt_key : neuronEventKey γ ω a < neuronEventKey γ ω b := by
          rcases a with ⟨ca, na⟩; rcases b with ⟨cb, nb⟩
          rcases ca with ia | ⟨ia, ka⟩ <;> rcases cb with ib | ⟨ib, kb⟩ <;>
            exact Prod.Lex.lt_iff.mpr (Or.inl hlt_arr)
        refine lt_of_le_of_ne hlt_key.le fun h ↦ ?_
        have hab : a = b := injective_neuronEventKey γ ω h
        subst hab; linarith
    have hgt_eq : E_st.filter (fun p ↦ ¬ clockArrivalTime γ ω p ≤ s) = E_gt := by
      ext p; simp [E_gt, not_le]
    rwa [hgt_eq] at heq
  have hmap_sort := sort_eq_map_of_order' (neuronEventLinearOrder γ (neuronRestart γ s ω))
    (neuronEventLinearOrder γ ω) E_r E_gt mapEv hmap_inj
    (fun b ↦ by rw [← hEr_img, Finset.mem_image]) hord
  rw [clampedBoxProcess_def, clampedBoxProcess_def, clampedBoxProcess_def]
  change (let _ := neuronEventLinearOrder γ ω; E_st.sort (· ≤ ·)).foldl _ η =
    (let _ := neuronEventLinearOrder γ (neuronRestart γ s ω); E_r.sort (· ≤ ·)).foldl _
      ((let _ := neuronEventLinearOrder γ ω; E_s.sort (· ≤ ·)).foldl _ η)
  rw [hsplit, List.foldl_append, ← hEs_eq, ← hmap_sort,
    foldl_map_applyClampedBoxEvent G w W M mapEv hmap_fst]


/-- One-step generator expansion bound for `clampedBoxProcess` with a uniform quadratic error
constant `C ≥ 0` independent of the step size `h ≥ 0` and the bounded initial state `ξ`. -/
theorem exists_one_step_weightFun_clampedBoxProcess_le {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) [G.LocallyFinite] (w : V → V → ℕ) {γ : ℝ} (hγ : 0 ≤ γ)
    {α : V → ℝ} (hα : ∀ i, 0 ≤ α i) {c : ℝ}
    (hc : ∀ i, ∑ j ∈ G.neighborFinset i, (w i j : ℝ) * α j ≤ c * α i)
    (W : Finset V) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 ≤ h → ∀ {ξ : NeuronConfig V}, IsBoxBounded W M ξ →
      ∫ ω, weightFun α (clampedBoxProcess G w γ W M ξ ω h) ∂(neuronGraphicalMeasure V) ≤
        (1 + (c - 1 - γ) * h) * weightFun α ξ + C * h ^ 2 := by
  let R : ℝ := ∑ e ∈ activeClocks γ W M, (clockRateNN γ e : ℝ)
  let B : ℝ := (M : ℝ) * ∑ i ∈ W, α i
  refine ⟨(R ^ 2 + |c - 1 - γ| * R) * B, ?_, fun {_} hh {_} hξ ↦
    integral_weightFun_clampedBoxProcess_one_step_le G w hγ hα hc W M hh hξ⟩
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ NNReal.coe_nonneg _
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ hα i)
  positivity

end ClampedBoxStep

end Papers.arxiv_2102_03416
