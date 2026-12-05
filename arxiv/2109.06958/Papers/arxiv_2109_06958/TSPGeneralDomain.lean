module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPSubsetUnitSquare

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# General-Domain Beardwood–Halton–Hammersley Theorem

This module proves the full 2D Beardwood–Halton–Hammersley theorem on any bounded measurable
region `S ⊆ ℝ²` with positive Lebesgue measure, via affine similarity rescaling and
rejection-sampling law transfer on `Measure.infinitePi`, together with the expected TSP
convergence on arbitrary rectangles via dominated convergence.

## Main results

- `beardwood_halton_hammersley`: a.s. BHH convergence `tspCost (sampleFinset X n ω) / √(vol S * n)`
  `→ tspBeta` on any bounded measurable `S ⊆ ℝ²` with `0 < volume S`.
- `tendsto_expect_tspCost_rect`: expected TSP tour length on any positive-area rectangle `R`
  divided by `√(R.area * n)` converges to `tspBeta`.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Nat Pointwise

public section

namespace Papers.arxiv_2109_06958

section GeneralBoundedDomains

/-- The process law of any `IsUniformIID P X S` sequence equals `Measure.infinitePi`. -/
private theorem process_law_eq_infinitePi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} {S : Set Plane} (hX : IsUniformIID P X S)
    [IsProbabilityMeasure (uniformMeasure S)] :
    AEMeasurable (fun ω (i : ℕ) ↦ X i ω) P ∧
      P.map (fun ω (i : ℕ) ↦ X i ω) = Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure S) := by
  rw [isUniformIID_iff] at hX
  obtain ⟨hProb, hInd, hLaw⟩ := hX
  have hmeas : ∀ i : ℕ, AEMeasurable (fun ω ↦ X i ω) P := fun i ↦ (hLaw i).aemeasurable
  have haem : AEMeasurable (fun ω (i : ℕ) ↦ X i ω) P := aemeasurable_pi_iff.mpr hmeas
  refine ⟨haem, Measure.eq_infinitePi (fun _ : ℕ ↦ uniformMeasure S) fun s t ht ↦ ?_⟩
  have hm_pi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [Measure.map_apply_of_aemeasurable haem hm_pi]
  let e := s.equivFin.symm
  have hInd_fin : iIndepFun (fun (k : Fin s.card) ω ↦ X (e k).1 ω) P :=
    hInd.precomp fun k₁ k₂ h ↦ e.injective (Subtype.ext h)
  have hmap_fin : P.map (fun ω (k : Fin s.card) ↦ X (e k).1 ω) =
      Measure.pi (fun _ : Fin s.card ↦ uniformMeasure S) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ hmeas (e k).1)).mp hInd_fin]
    congr 1; funext k; exact (hLaw (e k).1).map_eq
  have hpre : (fun ω (i : ℕ) ↦ X i ω) ⁻¹' Set.pi (s : Set ℕ) t =
      (fun ω (k : Fin s.card) ↦ X (e k).1 ω) ⁻¹' Set.pi Set.univ (fun k ↦ t (e k).1) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, forall_true_left]
    exact ⟨fun h k ↦ h (e k).1 (e k).2, fun h i hi ↦ by
      have := h (e.symm ⟨i, hi⟩); simpa using this⟩
  have hm_fin : MeasurableSet (Set.pi Set.univ fun k : Fin s.card ↦ t (e k).1) :=
    MeasurableSet.univ_pi fun k ↦ ht (e k).1
  rw [hpre, ← Measure.map_apply_of_aemeasurable
    (aemeasurable_pi_iff.mpr fun k ↦ hmeas (e k).1) hm_fin, hmap_fin, Measure.pi_pi]
  calc ∏ k : Fin s.card, uniformMeasure S (t (e k).1)
      = ∏ i : { i : ℕ // i ∈ s }, uniformMeasure S (t i.1) :=
        Fintype.prod_equiv e _ _ fun _ ↦ rfl
    _ = ∏ i ∈ s, uniformMeasure S (t i) := Finset.prod_coe_sort s fun i ↦ uniformMeasure S (t i)

/-- Measurable hitting-time extraction for rejection sampling from `A ⊆ [0, 1]²`. -/
private noncomputable def hitTime (A : Set Plane) (z : ℕ → Plane) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ t : ℕ, z t ∈ A ∧ ((Finset.range t).filter (fun i ↦ z i ∈ A)).card = k then
    Nat.find h
  else 0

/-- Uniqueness of the `k`-th hitting time when it exists. -/
private theorem hitTime_unique {A : Set Plane} {z : ℕ → Plane} {k t₁ t₂ : ℕ}
    (h1 : z t₁ ∈ A ∧
      (@Finset.filter ℕ (fun i ↦ z i ∈ A) (Classical.decPred _) (Finset.range t₁)).card = k)
    (h2 : z t₂ ∈ A ∧
      (@Finset.filter ℕ (fun i ↦ z i ∈ A) (Classical.decPred _) (Finset.range t₂)).card = k) :
    t₁ = t₂ := by
  classical
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub : insert t₁ ((Finset.range t₁).filter (fun i ↦ z i ∈ A)) ⊆
        (Finset.range t₂).filter (fun i ↦ z i ∈ A) := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, h1.1⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hi' ⊢
        exact ⟨lt_trans hi'.1 hlt, hi'.2⟩
    have hnot : t₁ ∉ (Finset.range t₁).filter (fun i ↦ z i ∈ A) := fun h ↦
      lt_irrefl t₁ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, h1.2, h2.2] at hcard
    omega
  · have hsub : insert t₂ ((Finset.range t₂).filter (fun i ↦ z i ∈ A)) ⊆
        (Finset.range t₁).filter (fun i ↦ z i ∈ A) := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgt, h2.1⟩
      · rw [Finset.mem_filter, Finset.mem_range] at hi' ⊢
        exact ⟨lt_trans hi'.1 hgt, hi'.2⟩
    have hnot : t₂ ∉ (Finset.range t₂).filter (fun i ↦ z i ∈ A) := fun h ↦
      lt_irrefl t₂ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, h1.2, h2.2] at hcard
    omega

/-- If the empirical frequency of hits in `A` converges to a positive limit `c > 0`, then every
`k`-th hitting time exists. -/
private theorem exists_hit_of_tendsto_freq {A : Set Plane} {z : ℕ → Plane} {c : ℝ} (hc : 0 < c)
    (hz : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ •
      ∑ i ∈ Finset.range n, A.indicator (1 : Plane → ℝ) (z i)) atTop (𝓝 c)) (k : ℕ) :
    ∃ t : ℕ, z t ∈ A ∧
      (@Finset.filter ℕ (fun i ↦ z i ∈ A) (Classical.decPred _) (Finset.range t)).card = k := by
  classical
  have hev := (Metric.tendsto_atTop.mp hz) (c / 2) (by linarith)
  obtain ⟨M₀, hM₀⟩ := hev
  let M := max (max M₀ 1) (⌈(2 * ((k + 1 : ℕ) : ℝ)) / c⌉₊ + 1)
  have hM_ge : M₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    have : 1 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    exact_mod_cast this
  have hdist := hM₀ M hM_ge
  rw [Real.dist_eq, smul_eq_mul] at hdist
  have hsum_ge : c / 2 * (M : ℝ) < ∑ i ∈ Finset.range M, A.indicator (1 : Plane → ℝ) (z i) := by
    have h1 : c / 2 < (M : ℝ)⁻¹ * ∑ i ∈ Finset.range M, A.indicator (1 : Plane → ℝ) (z i) := by
      linarith [(abs_lt.mp hdist).1]
    have h2 := mul_lt_mul_of_pos_left h1 hM_pos
    rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul] at h2
    linarith
  have hsum_card : ∑ i ∈ Finset.range M, A.indicator (1 : Plane → ℝ) (z i) =
      (((Finset.range M).filter (fun i ↦ z i ∈ A)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : z i ∈ A <;> simp [h]
  have hcard_gt : k < ((Finset.range M).filter (fun i ↦ z i ∈ A)).card := by
    have hM2 : 2 * ((k + 1 : ℕ) : ℝ) / c < (M : ℝ) := by
      set B := ⌈(2 * ((k + 1 : ℕ) : ℝ)) / c⌉₊
      have h1 : B + 1 ≤ M := le_max_right _ _
      have h2 : 2 * ((k + 1 : ℕ) : ℝ) / c ≤ (B : ℝ) := Nat.le_ceil _
      have h3 : ((B + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h1
      push_cast at h3; linarith
    have hprod : ((k + 1 : ℕ) : ℝ) < c / 2 * (M : ℝ) := by
      have h1 := (div_lt_iff₀ hc).mp hM2
      linarith
    have hltR : (k : ℝ) < (((Finset.range M).filter (fun i ↦ z i ∈ A)).card : ℝ) := by
      push_cast at hprod; linarith
    exact_mod_cast hltR
  have hex_m : ∃ m : ℕ, k < ((Finset.range m).filter (fun i ↦ z i ∈ A)).card := ⟨M, hcard_gt⟩
  let m := Nat.find hex_m
  have hm_gt : k < ((Finset.range m).filter (fun i ↦ z i ∈ A)).card := Nat.find_spec hex_m
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0; have hm0 : m = 0 := by omega
    rw [hm0] at hm_gt; simp at hm_gt
  let t := m - 1
  have ht_le : ((Finset.range t).filter (fun i ↦ z i ∈ A)).card ≤ k :=
    not_lt.mp (Nat.find_min hex_m (by omega))
  have hstep : Finset.range m = insert t (Finset.range t) := by
    rw [show m = t + 1 by omega, Finset.range_add_one]
  rw [hstep, Finset.filter_insert] at hm_gt
  by_cases hzt : z t ∈ A
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hzt).elim,
      Finset.card_insert_of_notMem (fun h ↦
        lt_irrefl t (Finset.mem_range.mp (Finset.mem_filter.mp h).1))] at hm_gt
    exact ⟨t, hzt, by omega⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ (hzt h).elim] at hm_gt
    omega

/-- Measurability of the event `{z | z t ∈ A ∧ #{i < t | z i ∈ A} = k}`. -/
private theorem measurableSet_hitAt {A : Set Plane} (hA : MeasurableSet A) (t k : ℕ) :
    MeasurableSet { z : ℕ → Plane |
      z t ∈ A ∧
        (@Finset.filter ℕ (fun i ↦ z i ∈ A) (Classical.decPred _) (Finset.range t)).card = k } := by
  classical
  have heq : { z : ℕ → Plane | z t ∈ A ∧ ((Finset.range t).filter (fun i ↦ z i ∈ A)).card = k } =
      ((fun z : ℕ → Plane ↦ z t) ⁻¹' A) ∩
        ⋃ I ∈ (Finset.range t).powersetCard k,
          Set.pi ((Finset.range t : Finset ℕ) : Set ℕ) (fun i ↦ if i ∈ I then A else Aᶜ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion,
      Finset.mem_powersetCard, exists_prop, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · rintro ⟨hz, hcard⟩
      refine ⟨hz, (Finset.range t).filter (fun i ↦ z i ∈ A), ⟨Finset.filter_subset _ _, hcard⟩,
        fun i hi ↦ ?_⟩
      by_cases h : z i ∈ A <;> simp [h, hi]
    · rintro ⟨hz, I, ⟨hIsub, hIcard⟩, hpi⟩
      refine ⟨hz, ?_⟩
      have hfilt : (Finset.range t).filter (fun i ↦ z i ∈ A) = I := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hi, hzi⟩
          by_contra hiI
          have h1 := hpi i hi
          rw [ite_eq_right_iff.mpr fun h ↦ (hiI h).elim] at h1
          exact h1 hzi
        · intro hiI
          have hi : i < t := Finset.mem_range.mp (hIsub hiI)
          have h1 := hpi i hi
          rw [ite_eq_left_iff.mpr fun h ↦ (h hiI).elim] at h1
          exact ⟨hi, h1⟩
      rw [hfilt, hIcard]
  rw [heq]
  refine (measurable_pi_apply t hA).inter
    (Finset.measurableSet_biUnion _ fun I _ ↦ MeasurableSet.pi (Finset.countable_toSet _)
      fun i _ ↦ by split_ifs <;> [exact hA; exact hA.compl])

/-- `hitTime A · k` is measurable whenever `A` is measurable. -/
private theorem measurable_hitTime {A : Set Plane} (hA : MeasurableSet A) (k : ℕ) :
    Measurable (fun z : ℕ → Plane ↦ hitTime A z k) := by
  classical
  have hsing : ∀ t : ℕ, MeasurableSet ((fun z : ℕ → Plane ↦ hitTime A z k) ⁻¹' {t}) := by
    intro t
    by_cases ht0 : t = 0
    · subst ht0
      have heq : (fun z : ℕ → Plane ↦ hitTime A z k) ⁻¹' {0} =
          { z : ℕ → Plane | z 0 ∈ A ∧ ((Finset.range 0).filter (fun i ↦ z i ∈ A)).card = k } ∪
            (⋃ s : ℕ, { z : ℕ → Plane | z s ∈ A ∧
              ((Finset.range s).filter (fun i ↦ z i ∈ A)).card = k })ᶜ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq,
          Set.mem_compl_iff, Set.mem_iUnion, not_exists, hitTime]
        split_ifs with h
        · have hspec := Nat.find_spec h
          constructor
          · intro h0; left; rwa [← h0]
          · rintro (h0 | hnone)
            · exact hitTime_unique hspec h0
            · obtain ⟨s, hs⟩ := h; exact (hnone s hs).elim
        · exact ⟨fun _ ↦ Or.inr fun s hs ↦ h ⟨s, hs⟩, fun _ ↦ rfl⟩
      rw [heq]
      exact (measurableSet_hitAt hA 0 k).union
        (MeasurableSet.iUnion fun s ↦ measurableSet_hitAt hA s k).compl
    · have heq : (fun z : ℕ → Plane ↦ hitTime A z k) ⁻¹' {t} =
          { z : ℕ → Plane | z t ∈ A ∧ ((Finset.range t).filter (fun i ↦ z i ∈ A)).card = k } := by
        ext z
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, hitTime]
        split_ifs with h
        · have hspec := Nat.find_spec h
          exact ⟨fun heq ↦ heq ▸ hspec, fun ht ↦ hitTime_unique hspec ht⟩
        · exact ⟨fun heq ↦ (ht0 heq.symm).elim, fun ht ↦ (h ⟨t, ht⟩).elim⟩
      rw [heq]; exact measurableSet_hitAt hA t k
  intro S _
  rw [← Set.biUnion_of_singleton S, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable S) fun t _ ↦ hsing t

/-- The rejection-sampled process `z ↦ (fun k ↦ z (hitTime A z k))` is measurable. -/
private theorem measurable_extractSubseq {A : Set Plane} (hA : MeasurableSet A) :
    Measurable (fun (z : ℕ → Plane) (k : ℕ) ↦ z (hitTime A z k)) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  intro B hB
  have heq : (fun z : ℕ → Plane ↦ z (hitTime A z k)) ⁻¹' B =
      ⋃ t : ℕ, ((fun z ↦ hitTime A z k) ⁻¹' {t}) ∩ ((fun z ↦ z t) ⁻¹' B) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    exact ⟨fun hz ↦ ⟨hitTime A z k, rfl, hz⟩, fun ⟨t, ht, hz⟩ ↦ ht ▸ hz⟩
  rw [heq]
  exact MeasurableSet.iUnion fun t ↦
    (measurable_hitTime hA k (measurableSet_singleton t)).inter (measurable_pi_apply t hB)

/-- Gap-sum formula for strictly increasing `N`-tuples of hitting times:
`gapTime d k = k + ∑_{j ≤ k} d j`. -/
private def gapTime {N : ℕ} (d : Fin N → ℕ) (k : Fin N) : ℕ :=
  k.val + ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j ≤ k), d j

private theorem gapTime_strictMono {N : ℕ} (d : Fin N → ℕ) : StrictMono (gapTime d) := by
  intro k₁ k₂ hlt
  dsimp only [gapTime]
  have hsub : Finset.univ.filter (fun j : Fin N ↦ j ≤ k₁) ⊆
      Finset.univ.filter (fun j : Fin N ↦ j ≤ k₂) :=
    fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, le_trans (Finset.mem_filter.mp hj).2 (le_of_lt hlt)⟩
  have hsum := Finset.sum_le_sum_of_subset hsub (f := d)
  have hk : k₁.val < k₂.val := hlt
  omega

/-- Rejection sampling from `Measure.infinitePi (uniformMeasure [0,1]²)` onto any measurable
`A ⊆ [0, 1]²` with `0 < volume A` has law `Measure.infinitePi (uniformMeasure A)`. -/
private theorem map_extractSubseq_eq_infinitePi {A : Set Plane} (hA : MeasurableSet A)
    (hAsub : A ⊆ unitSquare) (hApos : 0 < volume A) :
    have : IsProbabilityMeasure (uniformMeasure A) :=
      isProbabilityMeasure_uniformMeasure hApos.ne'
        (ne_top_of_le_ne_top (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)
          (measure_mono hAsub))
    (Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure unitSquare)).map
        (fun (z : ℕ → Plane) (k : ℕ) ↦ z (hitTime A z k)) =
      Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure A) := by
  classical
  have hAfin : volume A ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono hAsub)
  have hprobA : IsProbabilityMeasure (uniformMeasure A) :=
    isProbabilityMeasure_uniformMeasure hApos.ne' hAfin
  have hprobU : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  let Q_U : Measure (ℕ → Plane) := Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure unitSquare)
  let Y : (ℕ → Plane) → (ℕ → Plane) := fun z k ↦ z (hitTime A z k)
  have hY_meas : Measurable Y := measurable_extractSubseq hA
  set p : ℝ≥0∞ := volume A
  have hp_pos : 0 < p := hApos
  have hp_le1 : p ≤ 1 := by
    rw [← volume_unitSquare]; exact measure_mono hAsub
  have hμ_A : uniformMeasure unitSquare A = p := by
    rw [uniformMeasure_unitSquare, Measure.restrict_apply hA, Set.inter_eq_left.mpr hAsub]
  have hμ_Ac : uniformMeasure unitSquare Aᶜ = 1 - p := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ, hμ_A]
  have hμ_inter : ∀ B : Set Plane, MeasurableSet B →
      uniformMeasure unitSquare (A ∩ B) = p * uniformMeasure A B := fun B hB ↦ by
    rw [uniformMeasure_unitSquare, Measure.restrict_apply (hA.inter hB),
      Set.inter_eq_left.mpr (Set.Subset.trans Set.inter_subset_left hAsub),
      uniformMeasure_eq, smul_apply, smul_eq_mul, Measure.restrict_apply hB, ← mul_assoc,
      ENNReal.mul_inv_cancel hp_pos.ne' hAfin, one_mul, Set.inter_comm]
  -- Almost surely under `Q_U`, every `k`-th hitting time exists.
  have hae_inf : ∀ᵐ z ∂Q_U, ∀ k : ℕ, ∃ t : ℕ,
      z t ∈ A ∧ ((Finset.range t).filter (fun i ↦ z i ∈ A)).card = k := by
    have hmean_pos : 0 < ∫ x, A.indicator (1 : Plane → ℝ) x ∂uniformMeasure unitSquare := by
      rw [integral_indicator_one hA, uniformMeasure_unitSquare, Measure.real,
        Measure.restrict_apply hA, Set.inter_eq_left.mpr hAsub]
      exact ENNReal.toReal_pos hp_pos.ne' hAfin
    have hint : Integrable (A.indicator (1 : Plane → ℝ)) (uniformMeasure unitSquare) :=
      Integrable.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x ↦ by by_cases h : x ∈ A <;> simp [h])
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi (uniformMeasure unitSquare) hint]
      with z hz k
    exact exists_hit_of_tendsto_freq hmean_pos hz k
  -- Verify finite-cylinder probabilities via `Measure.eq_infinitePi`.
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ uniformMeasure A) fun s B hB ↦ ?_
  have hpi_meas : MeasurableSet (Set.pi (s : Set ℕ) B) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ hB i
  rw [Measure.map_apply hY_meas hpi_meas]
  let N : ℕ := s.sup id + 1
  have hs_sub : ∀ i ∈ s, i < N := fun i hi ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  let B' : ℕ → Set Plane := fun k ↦ if k ∈ s then B k else Set.univ
  have hB'_meas : ∀ k, MeasurableSet (B' k) := fun k ↦ by
    dsimp only [B']; split_ifs <;> [exact hB k; exact MeasurableSet.univ]
  have hprod_eq : ∏ k ∈ s, uniformMeasure A (B k) =
      ∏ k : Fin N, uniformMeasure A (B' k.val) := by
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ uniformMeasure A (B' k)) N]
    rw [← Finset.prod_subset (fun i hi ↦ Finset.mem_range.mpr (hs_sub i hi))]
    · refine Finset.prod_congr rfl fun k hk ↦ ?_
      simp only [B', ite_eq_left_iff.mpr fun h ↦ (h hk).elim]
    · intro k _ hk
      simp only [B', ite_eq_right_iff.mpr fun h ↦ (hk h).elim, measure_univ]
  have hset_eq : Y ⁻¹' Set.pi (s : Set ℕ) B = Y ⁻¹' Set.pi (Finset.range N : Set ℕ) B' := by
    ext z
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, B']
    constructor
    · intro hz k _
      by_cases hk : k ∈ s
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hk).elim]; exact hz k hk
      · rw [ite_eq_right_iff.mpr fun h ↦ (hk h).elim]; trivial
    · intro hz k hk
      have h1 := hz k (hs_sub k hk)
      rwa [ite_eq_left_iff.mpr fun h ↦ (h hk).elim] at h1
  rw [hset_eq, hprod_eq]
  cases N with
  | zero =>
    simp [Finset.range_zero]
  | succ N' =>
    let E : (Fin (N' + 1) → ℕ) → Set (ℕ → Plane) := fun d ↦
      Set.pi ((Finset.range (gapTime d (Fin.last N') + 1) : Finset ℕ) : Set ℕ) fun i ↦
        if h : ∃ k : Fin (N' + 1), gapTime d k = i then A ∩ B' h.choose.val else Aᶜ
    have hE_meas : ∀ d, MeasurableSet (E d) := fun d ↦
      MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ by
        split_ifs
        · exact hA.inter (hB'_meas _)
        · exact hA.compl
    have hE_disj : Pairwise (fun d₁ d₂ ↦ Disjoint (E d₁) (E d₂)) := by
      intro d₁ d₂ hne
      rw [Set.disjoint_left]
      intro z hz₁ hz₂
      have hhit_eq : ∀ d, z ∈ E d → ∀ k : Fin (N' + 1),
          z (gapTime d k) ∈ A ∧
            ((Finset.range (gapTime d k)).filter (fun i ↦ z i ∈ A)).card = k.val := by
        intro d hzd k
        have hlt_last : gapTime d k < gapTime d (Fin.last N') + 1 :=
          Nat.lt_succ_of_le ((gapTime_strictMono d).monotone (Fin.le_last k))
        have hz_mem := hzd (gapTime d k) (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt_last))
        dsimp only at hz_mem
        split_ifs at hz_mem with hex
        · refine ⟨hz_mem.1, ?_⟩
          have hfilt_eq : (Finset.range (gapTime d k)).filter (fun i ↦ z i ∈ A) =
              (Finset.univ.filter (fun j : Fin (N' + 1) ↦ j < k)).image (gapTime d) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
              true_and]
            constructor
            · rintro ⟨hi_lt, hzi⟩
              have hi_last : i < gapTime d (Fin.last N') + 1 := lt_trans hi_lt hlt_last
              have h1 := hzd i (Finset.mem_coe.mpr (Finset.mem_range.mpr hi_last))
              dsimp only at h1
              split_ifs at h1 with hex'
              · obtain ⟨j, hj⟩ := hex'
                exact ⟨j, (gapTime_strictMono d).lt_iff_lt.mp (hj.symm ▸ hi_lt), hj⟩
              · exact (h1 hzi).elim
            · rintro ⟨j, hjk, rfl⟩
              refine ⟨gapTime_strictMono d hjk, ?_⟩
              have hj_last : gapTime d j < gapTime d (Fin.last N') + 1 :=
                lt_trans (gapTime_strictMono d hjk) hlt_last
              have h1 := hzd (gapTime d j) (Finset.mem_coe.mpr (Finset.mem_range.mpr hj_last))
              dsimp only at h1
              split_ifs at h1 with hex'
              · exact h1.1
              · exact (hex' ⟨j, rfl⟩).elim
          rw [hfilt_eq, Finset.card_image_of_injective _ (gapTime_strictMono d).injective]
          have hcard_lt : (Finset.univ.filter (fun j : Fin (N' + 1) ↦ j < k)).card = k.val := by
            have : Finset.univ.filter (fun j : Fin (N' + 1) ↦ j < k) =
                (Finset.range k.val).attach.image (fun m ↦ ⟨m.1, lt_trans (Finset.mem_range.mp m.2)
                  k.isLt⟩) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩,
                fun ⟨m, hm, hmj⟩ ↦ by rw [← hmj]; exact hm⟩
            rw [this, Finset.card_image_of_injective _ (fun a b h ↦ by
              have := congrArg Fin.val h; exact Subtype.ext this), Finset.card_attach,
              Finset.card_range]
          exact hcard_lt
        · exact (hex ⟨k, rfl⟩).elim
      have hall : ∀ k : Fin (N' + 1), gapTime d₁ k = gapTime d₂ k := fun k ↦
        hitTime_unique (hhit_eq d₁ hz₁ k) (hhit_eq d₂ hz₂ k)
      apply hne
      funext k
      have h1 := hall k
      by_cases hk0 : k.val = 0
      · have hk_eq : k = ⟨0, Nat.succ_pos N'⟩ := Fin.ext hk0
        subst hk_eq
        have hf : Finset.univ.filter (fun j : Fin (N' + 1) ↦ j ≤ ⟨0, Nat.succ_pos N'⟩) =
            {⟨0, Nat.succ_pos N'⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.le_iff_val_le_val, Fin.ext_iff]; omega
        dsimp only [gapTime] at h1
        rw [hf, Finset.sum_singleton, Finset.sum_singleton] at h1
        omega
      · let k' : Fin (N' + 1) := ⟨k.val - 1, by omega⟩
        have h2 := hall k'
        have hf : ∀ d : Fin (N' + 1) → ℕ,
            gapTime d k = gapTime d k' + 1 + d k := fun d ↦ by
          dsimp only [gapTime]
          have hsub : Finset.univ.filter (fun j : Fin (N' + 1) ↦ j ≤ k) =
              insert k (Finset.univ.filter (fun j : Fin (N' + 1) ↦ j ≤ k')) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.le_iff_val_le_val, Fin.ext_iff, k']
            omega
          have hnot : k ∉ Finset.univ.filter (fun j : Fin (N' + 1) ↦ j ≤ k') := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val, k']
            omega
          rw [hsub, Finset.sum_insert hnot]
          dsimp only [k']; omega
        rw [hf d₁, hf d₂, h2] at h1
        omega
    have hae_eq_union : (Y ⁻¹' Set.pi (Finset.range (N' + 1) : Set ℕ) B' : Set (ℕ → Plane))
        =ᵐ[Q_U] (⋃ d : Fin (N' + 1) → ℕ, E d : Set (ℕ → Plane)) := by
      filter_upwards [hae_inf] with z hz
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, Set.mem_iUnion]
      constructor
      · intro hY_in
        have hspec : ∀ k : ℕ, z (hitTime A z k) ∈ A ∧
            ((Finset.range (hitTime A z k)).filter (fun i ↦ z i ∈ A)).card = k := fun k ↦ by
          dsimp only [hitTime]
          split_ifs with h
          · exact Nat.find_spec h
          · exact (h (hz k)).elim
        have hmono : StrictMono (fun k : ℕ ↦ hitTime A z k) := by
          intro k₁ k₂ hlt
          by_contra hge; push Not at hge
          have hsub : (Finset.range (hitTime A z k₂)).filter (fun i ↦ z i ∈ A) ⊆
              (Finset.range (hitTime A z k₁)).filter (fun i ↦ z i ∈ A) :=
            Finset.filter_subset_filter _ (Finset.range_mono hge)
          have hcard := Finset.card_le_card hsub
          rw [(hspec k₁).2, (hspec k₂).2] at hcard; omega
        let d : Fin (N' + 1) → ℕ := fun k ↦
          if h : k.val = 0 then hitTime A z 0
          else hitTime A z k.val - hitTime A z (k.val - 1) - 1
        have hd_gap : ∀ k : Fin (N' + 1), gapTime d k = hitTime A z k.val := by
          intro k
          obtain ⟨kv, hkv⟩ := k
          induction kv with
          | zero =>
            dsimp only [gapTime]
            have hf : Finset.univ.filter (fun j : Fin (N' + 1) ↦ j ≤ ⟨0, hkv⟩) =
                {⟨0, hkv⟩} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                Fin.le_iff_val_le_val, Fin.ext_iff]; omega
            rw [hf, Finset.sum_singleton]; simp [d]
          | succ m ih =>
            have hm_lt : m < N' + 1 := Nat.lt_of_succ_lt hkv
            have hstep : gapTime d ⟨m + 1, hkv⟩ =
                gapTime d ⟨m, hm_lt⟩ + 1 + d ⟨m + 1, hkv⟩ := by
              dsimp only [gapTime]
              have hsub : Finset.univ.filter (fun j : Fin (N' + 1) ↦ j ≤ ⟨m + 1, hkv⟩) =
                  insert ⟨m + 1, hkv⟩
                    (Finset.univ.filter (fun j : Fin (N' + 1) ↦ j ≤ ⟨m, hm_lt⟩)) := by
                ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                  Fin.le_iff_val_le_val, Fin.ext_iff]; omega
              have hnot : (⟨m + 1, hkv⟩ : Fin (N' + 1)) ∉
                  Finset.univ.filter (fun j : Fin (N' + 1) ↦ j ≤ ⟨m, hm_lt⟩) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
                omega
              rw [hsub, Finset.sum_insert hnot]; omega
            have hlt_hit : hitTime A z m < hitTime A z (m + 1) := hmono (Nat.lt_succ_self m)
            have hd_m : d ⟨m + 1, hkv⟩ = hitTime A z (m + 1) - hitTime A z m - 1 := by simp [d]
            have hih : gapTime d ⟨m, hm_lt⟩ = hitTime A z m := ih hm_lt
            change gapTime d ⟨m + 1, hkv⟩ = hitTime A z (m + 1)
            rw [hstep, hih, hd_m]; omega
        refine ⟨d, fun i hi ↦ ?_⟩
        rw [Finset.mem_coe, Finset.mem_range] at hi
        dsimp only
        split_ifs with hex
        · set k0 := hex.choose
          have hk : hitTime A z k0.val = i := by rw [← hd_gap k0]; exact hex.choose_spec
          have h1 : z (hitTime A z k0.val) ∈ A := (hspec k0.val).1
          have h2 : z (hitTime A z k0.val) ∈ B' k0.val := hY_in k0.val k0.isLt
          rw [hk] at h1 h2
          exact ⟨h1, h2⟩
        · intro hzi
          set c := ((Finset.range i).filter (fun j ↦ z j ∈ A)).card
          have hc_le : c ≤ N' := by
            have hlt_last : i ≤ hitTime A z N' := by
              have h1 : gapTime d (Fin.last N') = hitTime A z N' := hd_gap (Fin.last N')
              omega
            have hsub : (Finset.range i).filter (fun j ↦ z j ∈ A) ⊆
                (Finset.range (hitTime A z N')).filter (fun j ↦ z j ∈ A) :=
              Finset.filter_subset_filter _ (Finset.range_mono hlt_last)
            have hcard := Finset.card_le_card hsub
            rw [(hspec N').2] at hcard; exact hcard
          have hi_eq : hitTime A z c = i := hitTime_unique (hspec c) ⟨hzi, rfl⟩
          exact hex ⟨⟨c, Nat.lt_succ_of_le hc_le⟩,
            (hd_gap ⟨c, Nat.lt_succ_of_le hc_le⟩).trans hi_eq⟩
      · rintro ⟨d, hzd⟩ k hk
        let kf : Fin (N' + 1) := ⟨k, hk⟩
        have hlt_last : gapTime d kf < gapTime d (Fin.last N') + 1 :=
          Nat.lt_succ_of_le ((gapTime_strictMono d).monotone (Fin.le_last kf))
        have h1 := hzd (gapTime d kf) (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt_last))
        dsimp only at h1
        split_ifs at h1 with hex
        · have hchoose : hex.choose = kf := (gapTime_strictMono d).injective hex.choose_spec
          have hhit_kf : hitTime A z k = gapTime d kf := by
            have hspec : z (hitTime A z k) ∈ A ∧
                ((Finset.range (hitTime A z k)).filter (fun i ↦ z i ∈ A)).card = k := by
              dsimp only [hitTime]; split_ifs with h
              · exact Nat.find_spec h
              · exact (h (hz k)).elim
            have hfilt_eq : (Finset.range (gapTime d kf)).filter (fun i ↦ z i ∈ A) =
                (Finset.univ.filter (fun j : Fin (N' + 1) ↦ j < kf)).image (gapTime d) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
                true_and]
              constructor
              · rintro ⟨hi_lt, hzi⟩
                have h2 := hzd i (Finset.mem_coe.mpr
                  (Finset.mem_range.mpr (lt_trans hi_lt hlt_last)))
                dsimp only at h2
                split_ifs at h2 with hex'
                · obtain ⟨j, hj⟩ := hex'
                  exact ⟨j, (gapTime_strictMono d).lt_iff_lt.mp (hj.symm ▸ hi_lt), hj⟩
                · exact (h2 hzi).elim
              · rintro ⟨j, hjk, rfl⟩
                refine ⟨gapTime_strictMono d hjk, ?_⟩
                have h2 := hzd (gapTime d j) (Finset.mem_coe.mpr (Finset.mem_range.mpr
                  (lt_trans (gapTime_strictMono d hjk) hlt_last)))
                dsimp only at h2
                split_ifs at h2 with hex'
                · exact h2.1
                · exact (hex' ⟨j, rfl⟩).elim
            have hcard : ((Finset.range (gapTime d kf)).filter (fun i ↦ z i ∈ A)).card = k := by
              rw [hfilt_eq, Finset.card_image_of_injective _ (gapTime_strictMono d).injective]
              have : Finset.univ.filter (fun j : Fin (N' + 1) ↦ j < kf) =
                  (Finset.range k).attach.image
                    (fun m ↦ ⟨m.1, lt_trans (Finset.mem_range.mp m.2) hk⟩) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range, kf, Fin.lt_def]
                exact ⟨fun hj ↦ ⟨j.val, hj, Fin.ext rfl⟩,
                  fun ⟨m, hm, hmj⟩ ↦ by rw [← hmj]; exact hm⟩
              rw [this, Finset.card_image_of_injective _ (fun a b h ↦ by
                have := congrArg Fin.val h; exact Subtype.ext this), Finset.card_attach,
                Finset.card_range]
            exact hitTime_unique hspec ⟨h1.1, hcard⟩
          dsimp only [Y]; rw [hhit_kf]; rw [hchoose] at h1; exact h1.2
        · exact (hex ⟨kf, rfl⟩).elim
    have hE_val : ∀ d : Fin (N' + 1) → ℕ,
        Q_U (E d) = ∏ k : Fin (N' + 1), (p * (1 - p) ^ (d k) * uniformMeasure A (B' k.val)) := by
      intro d
      let R := Finset.range (gapTime d (Fin.last N') + 1)
      let hits : Finset ℕ := Finset.univ.image (gapTime d)
      have hhits_sub : hits ⊆ R := fun i hi ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((gapTime_strictMono d).monotone (Fin.le_last k)))
      have hQ_pi : Q_U (E d) = ∏ i ∈ R, uniformMeasure unitSquare
          (if h : ∃ k : Fin (N' + 1), gapTime d k = i then A ∩ B' h.choose.val else Aᶜ) :=
        Measure.infinitePi_pi (fun _ : ℕ ↦ uniformMeasure unitSquare) fun i _ ↦ by
          split_ifs
          · exact hA.inter (hB'_meas _)
          · exact hA.compl
      rw [hQ_pi, ← Finset.prod_sdiff hhits_sub]
      have hprod_hits : ∏ i ∈ hits, uniformMeasure unitSquare
            (if h : ∃ k : Fin (N' + 1), gapTime d k = i then A ∩ B' h.choose.val else Aᶜ) =
          ∏ k : Fin (N' + 1), (p * uniformMeasure A (B' k.val)) := by
        rw [Finset.prod_image fun a _ b _ h ↦ (gapTime_strictMono d).injective h]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        split_ifs with hex
        · have hch : hex.choose = k := (gapTime_strictMono d).injective hex.choose_spec
          rw [hch]
          exact hμ_inter (B' k.val) (hB'_meas k.val)
        · exact (hex ⟨k, rfl⟩).elim
      have hprod_miss : ∏ i ∈ R \ hits, uniformMeasure unitSquare
            (if h : ∃ k : Fin (N' + 1), gapTime d k = i then A ∩ B' h.choose.val else Aᶜ) =
          ∏ k : Fin (N' + 1), (1 - p) ^ (d k) := by
        have hterm : ∀ i ∈ R \ hits, uniformMeasure unitSquare
            (if h : ∃ k : Fin (N' + 1), gapTime d k = i then A ∩ B' h.choose.val else Aᶜ) =
            1 - p := fun i hi ↦ by
          have hnot : ¬ ∃ k : Fin (N' + 1), gapTime d k = i := by
            rintro ⟨k, hk⟩
            exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
          split_ifs
          exact hμ_Ac
        rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hhits_sub, Finset.card_range,
          Finset.card_image_of_injective _ (gapTime_strictMono d).injective,
          Finset.card_univ, Fintype.card_fin]
        have hlast_eq : gapTime d (Fin.last N') + 1 - (N' + 1) = ∑ k : Fin (N' + 1), d k := by
          dsimp only [gapTime]
          have hfilt : Finset.univ.filter (fun j : Fin (N' + 1) ↦ j ≤ Fin.last N') = Finset.univ :=
            Finset.filter_true_of_mem fun j _ ↦ Fin.le_last j
          rw [hfilt]; dsimp only [Fin.last]; omega
        rw [hlast_eq, Finset.prod_pow_eq_pow_sum]
      rw [hprod_miss, hprod_hits, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ by ring
    have hgeom : ∀ c : ℝ≥0∞, ∑' m : ℕ, p * (1 - p) ^ m * c = c := fun c ↦ by
      have h1 : ∀ m : ℕ, p * (1 - p) ^ m * c = (p * c) * (1 - p) ^ m := fun m ↦ by ring
      simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      have hsub_eq : 1 - (1 - p) = p := ENNReal.sub_sub_cancel ENNReal.one_ne_top hp_le1
      rw [hsub_eq, mul_comm p c, mul_assoc, ENNReal.mul_inv_cancel hp_pos.ne' hAfin, mul_one]
    have htsum_prod : ∀ (M : ℕ) (f : Fin M → ℕ → ℝ≥0∞),
        ∑' d : Fin M → ℕ, ∏ k : Fin M, f k (d k) = ∏ k : Fin M, ∑' m : ℕ, f k m := by
      intro M
      induction M with
      | zero =>
        intro f
        rw [tsum_fintype]
        simp
      | succ M ih =>
        intro f
        let eqv : (ℕ × (Fin M → ℕ)) ≃ (Fin (M + 1) → ℕ) :=
          { toFun := fun q ↦ Fin.cons q.1 q.2
            invFun := fun d ↦ (d 0, fun j ↦ d j.succ)
            left_inv := fun ⟨a, d'⟩ ↦ by ext <;> simp
            right_inv := fun d ↦ by ext k; refine Fin.cases ?_ ?_ k <;> simp }
        rw [← eqv.tsum_eq]
        have hstep : ∀ q : ℕ × (Fin M → ℕ),
            ∏ k : Fin (M + 1), f k (eqv q k) =
              f 0 q.1 * ∏ j : Fin M, f j.succ (q.2 j) := fun ⟨a, d'⟩ ↦ by
          rw [Fin.prod_univ_succ]; rfl
        simp_rw [hstep, tsum_prod', ENNReal.tsum_mul_left, ih (fun j ↦ f j.succ),
          ENNReal.tsum_mul_right, Fin.prod_univ_succ]
    rw [measure_congr hae_eq_union, measure_iUnion hE_disj hE_meas]
    simp_rw [hE_val]
    rw [htsum_prod (N' + 1) (fun k m ↦ p * (1 - p) ^ m * uniformMeasure A (B' k.val))]
    refine Finset.prod_congr rfl fun k _ ↦ hgeom _

/-- Almost-sure BHH convergence for any `IsUniformIID` sequence on a measurable subset
`A ⊆ [0, 1]²` with positive area. -/
private theorem beardwood_halton_hammersley_unitSquare_subset {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → Plane} {A : Set Plane} (hA : MeasurableSet A)
    (hAsub : A ⊆ unitSquare) (hApos : 0 < volume A) (hX : IsUniformIID P X A) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ tspCost (sampleFinset X n ω) / Real.sqrt (volume.real A * (n : ℝ)))
        atTop (𝓝 tspBeta) := by
  classical
  have hAfin : volume A ≠ ⊤ := ne_top_of_le_ne_top
    (by rw [volume_unitSquare]; exact ENNReal.one_ne_top) (measure_mono hAsub)
  have hprobA : IsProbabilityMeasure (uniformMeasure A) :=
    isProbabilityMeasure_uniformMeasure hApos.ne' hAfin
  have hprobU : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  have hvolA_pos : 0 < volume.real A := ENNReal.toReal_pos hApos.ne' hAfin
  let Q_U : Measure (ℕ → Plane) := Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure unitSquare)
  let Q_A : Measure (ℕ → Plane) := Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure A)
  let Y : (ℕ → Plane) → (ℕ → Plane) := fun z k ↦ z (hitTime A z k)
  have hY_meas : Measurable Y := measurable_extractSubseq hA
  have hEvent_meas : MeasurableSet { w : ℕ → Plane |
      Tendsto (fun n : ℕ ↦ tspCost ((Finset.range n).image w) /
        Real.sqrt (volume.real A * (n : ℝ))) atTop (𝓝 tspBeta) } := by
    have hf_meas : ∀ n : ℕ, Measurable (fun w : ℕ → Plane ↦
        tspCost ((Finset.range n).image w) / Real.sqrt (volume.real A * (n : ℝ))) := fun n ↦ by
      have heq : (fun w : ℕ → Plane ↦
            tspCost ((Finset.range n).image w) / Real.sqrt (volume.real A * (n : ℝ))) =
          fun w ↦ tspCostFin n (fun i : Fin n ↦ w i.val) / Real.sqrt (volume.real A * (n : ℝ)) := by
        ext w; congr 1; rw [tspCostFin_eq]; congr 1; ext p
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hp⟩ ↦ ⟨⟨i, hi⟩, hp⟩, fun ⟨i, hp⟩ ↦ ⟨i.val, i.isLt, hp⟩⟩
      rw [heq]
      exact ((measurable_tspCostFin n).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)).div_const _
    exact measurableSet_tendsto (𝓝 tspBeta) hf_meas
  have hX_U : IsUniformIID Q_U (fun i (z : ℕ → Plane) ↦ z i) unitSquare :=
    isUniformIID_iff.mpr ⟨inferInstance,
      TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ uniformMeasure unitSquare),
      fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformMeasure unitSquare) i⟩⟩
  have hQU_sub := tspCost_subset_unitSquare_tendsto_ae hX_U hA hAsub
  have hint_A : Integrable (A.indicator (1 : Plane → ℝ)) (uniformMeasure unitSquare) :=
    Integrable.of_bound (measurable_const.indicator hA).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by by_cases h : x ∈ A <;> simp [h])
  have hmean_A : ∫ x, A.indicator (1 : Plane → ℝ) x ∂uniformMeasure unitSquare = volume.real A := by
    rw [integral_indicator_one hA, uniformMeasure_unitSquare, Measure.real,
      Measure.restrict_apply hA, Set.inter_eq_left.mpr hAsub]; rfl
  have hQU_slln := TauCeti.Probability.strong_law_ae_infinitePi (uniformMeasure unitSquare) hint_A
  rw [hmean_A] at hQU_slln
  have hQU_Y : ∀ᵐ z ∂Q_U, Y z ∈ { w : ℕ → Plane |
      Tendsto (fun n : ℕ ↦ tspCost ((Finset.range n).image w) /
        Real.sqrt (volume.real A * (n : ℝ))) atTop (𝓝 tspBeta) } := by
    filter_upwards [hQU_sub, hQU_slln] with z hsub_z hslln_z
    have hex_hit : ∀ k : ℕ, ∃ t : ℕ,
        z t ∈ A ∧ ((Finset.range t).filter (fun i ↦ z i ∈ A)).card = k :=
      exists_hit_of_tendsto_freq hvolA_pos hslln_z
    have hspec : ∀ k : ℕ, z (hitTime A z k) ∈ A ∧
        ((Finset.range (hitTime A z k)).filter (fun i ↦ z i ∈ A)).card = k := fun k ↦ by
      dsimp only [hitTime]
      split_ifs with h
      · exact Nat.find_spec h
      · exact (h (hex_hit k)).elim
    have hmono : StrictMono (fun k : ℕ ↦ hitTime A z k) := by
      intro k₁ k₂ hlt
      by_contra hge; push Not at hge
      have hcard := Finset.card_le_card
        (Finset.filter_subset_filter (fun i ↦ z i ∈ A) (Finset.range_mono hge))
      rw [(hspec k₁).2, (hspec k₂).2] at hcard; omega
    have hhit_ge : ∀ k : ℕ, k ≤ hitTime A z k := hmono.id_le
    have htau_top : Tendsto (fun n : ℕ ↦ hitTime A z (n - 1) + 1) atTop atTop :=
      Filter.tendsto_atTop.mpr fun K ↦ Filter.eventually_atTop.mpr
        ⟨K + 1, fun n hn ↦ by have := hhit_ge (n - 1); omega⟩
    have hcount_tau : ∀ n : ℕ, 1 ≤ n →
        ∑ i ∈ Finset.range (hitTime A z (n - 1) + 1), A.indicator (1 : Plane → ℝ) (z i) =
          (n : ℝ) := by
      intro n hn
      have hsum_card : ∑ i ∈ Finset.range (hitTime A z (n - 1) + 1),
            A.indicator (1 : Plane → ℝ) (z i) =
          (((Finset.range (hitTime A z (n - 1) + 1)).filter (fun i ↦ z i ∈ A)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : z i ∈ A <;> simp [h]
      rw [hsum_card, Finset.range_add_one, Finset.filter_insert,
        ite_eq_left_iff.mpr fun h ↦ (h (hspec (n - 1)).1).elim,
        Finset.card_insert_of_notMem (fun h ↦
          lt_irrefl _ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)),
        (hspec (n - 1)).2]
      exact_mod_cast Nat.sub_add_cancel hn
    have hrat_lim : Tendsto (fun n : ℕ ↦
        ((hitTime A z (n - 1) + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 ((volume.real A)⁻¹)) := by
      have hinv := hslln_z.comp htau_top
      have hinv2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((hitTime A z (n - 1) + 1 : ℕ) : ℝ))
          atTop (𝓝 (volume.real A)) := by
        refine hinv.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        dsimp only [Function.comp_def]
        rw [smul_eq_mul, hcount_tau n hn, inv_mul_eq_div]
      simpa [inv_div] using hinv2.inv₀ hvolA_pos.ne'
    have himg_eq : ∀ n : ℕ, 1 ≤ n →
        (Finset.range n).image (Y z) =
          (sampleFinset (fun i w ↦ w i) (hitTime A z (n - 1) + 1) z).filter (· ∈ A) := by
      intro n hn
      rw [sampleFinset_eq_image_range]
      ext p
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Y]
      constructor
      · rintro ⟨k, hkn, rfl⟩
        have hk_le : k ≤ n - 1 := by omega
        exact ⟨⟨hitTime A z k, Nat.lt_succ_of_le (hmono.monotone hk_le), rfl⟩, (hspec k).1⟩
      · rintro ⟨⟨i, hi, rfl⟩, hzi⟩
        set c := ((Finset.range i).filter (fun j ↦ z j ∈ A)).card
        have hc_lt : c < n := by
          have hsub : (Finset.range i).filter (fun j ↦ z j ∈ A) ⊆
              (Finset.range (hitTime A z (n - 1))).filter (fun j ↦ z j ∈ A) :=
            Finset.filter_subset_filter _ (Finset.range_mono (Nat.lt_succ_iff.mp hi))
          have hcard := Finset.card_le_card hsub
          rw [(hspec (n - 1)).2] at hcard; omega
        exact ⟨c, hc_lt, by rw [hitTime_unique (hspec c) ⟨hzi, rfl⟩]⟩
    have h1 := hsub_z.comp htau_top
    have h2 : Tendsto (fun n : ℕ ↦
        Real.sqrt (((hitTime A z (n - 1) + 1 : ℕ) : ℝ) / (n : ℝ)) / Real.sqrt (volume.real A))
        atTop (𝓝 ((volume.real A)⁻¹)) := by
      have hsq := ((Real.continuous_sqrt.tendsto _).comp hrat_lim).div_const
        (Real.sqrt (volume.real A))
      have hval : Real.sqrt (volume.real A)⁻¹ / Real.sqrt (volume.real A) = (volume.real A)⁻¹ := by
        rw [Real.sqrt_inv, div_eq_mul_inv, ← mul_inv, Real.mul_self_sqrt (le_of_lt hvolA_pos)]
      rwa [hval] at hsq
    have hprod := h1.mul h2
    have hval : tspBeta * volume.real A * (volume.real A)⁻¹ = tspBeta := by
      rw [mul_assoc, mul_inv_cancel₀ hvolA_pos.ne', mul_one]
    rw [hval] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    dsimp only [Function.comp_def]
    rw [himg_eq n hn, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (le_of_lt hvolA_pos)]
    have hsq_tau : Real.sqrt ((hitTime A z (n - 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hsq_n : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    have hsq_v : Real.sqrt (volume.real A) ≠ 0 := (Real.sqrt_pos.mpr hvolA_pos).ne'
    field_simp [hsq_tau, hsq_n, hsq_v]
  have hQA_ev : Q_A { w : ℕ → Plane |
      Tendsto (fun n : ℕ ↦ tspCost ((Finset.range n).image w) /
        Real.sqrt (volume.real A * (n : ℝ))) atTop (𝓝 tspBeta) }ᶜ = 0 := by
    have hmap_Y : Q_U.map Y = Q_A := map_extractSubseq_eq_infinitePi hA hAsub hApos
    rw [← hmap_Y, Measure.map_apply hY_meas hEvent_meas.compl]
    exact ae_iff.mp hQU_Y
  obtain ⟨haemX, hmapX⟩ := process_law_eq_infinitePi hX
  rw [ae_iff]
  have hpre : { ω | ¬ Tendsto (fun n : ℕ ↦ tspCost (sampleFinset X n ω) /
        Real.sqrt (volume.real A * (n : ℝ))) atTop (𝓝 tspBeta) } =
      (fun ω (i : ℕ) ↦ X i ω) ⁻¹' { w : ℕ → Plane |
        Tendsto (fun n : ℕ ↦ tspCost ((Finset.range n).image w) /
          Real.sqrt (volume.real A * (n : ℝ))) atTop (𝓝 tspBeta) }ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff]
    simp_rw [sampleFinset_eq_image_range]
  rw [hpre, ← Measure.map_apply_of_aemeasurable haemX hEvent_meas.compl, hmapX]
  exact hQA_ev

/-- **Beardwood–Halton–Hammersley theorem** (1959) on any bounded measurable region `S ⊆ ℝ²`
with `0 < volume S`: for i.i.d. uniform points `X 0, X 1, ...` on `S`,
`tspCost (sampleFinset X n ω) / √(volume.real S * n) → tspBeta` almost surely. -/
theorem beardwood_halton_hammersley {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} {S : Set Plane} (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) (hS_pos : 0 < volume S) (hX : IsUniformIID P X S) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ tspCost (sampleFinset X n ω) / Real.sqrt (volume.real S * (n : ℝ)))
        atTop (𝓝 tspBeta) := by
  classical
  obtain ⟨R, hR_pos, hS_ball⟩ := hS_bdd.subset_closedBall_lt 0 0
  set L : ℝ := 2 * R
  have hL_pos : 0 < L := by positivity
  let shift : Plane := !₂[R, R]
  let affMap : Plane → Plane := fun p ↦ (1 / L) • (p + shift)
  let affInv : Plane → Plane := fun q ↦ L • q - shift
  have haff_left : Function.LeftInverse affInv affMap := fun p ↦ by
    dsimp only [affMap, affInv]
    rw [smul_smul, mul_one_div_cancel hL_pos.ne', one_smul, add_sub_cancel_right]
  have haff_right : Function.RightInverse affInv affMap := fun q ↦ by
    dsimp only [affMap, affInv]
    rw [sub_add_cancel, smul_smul, one_div_mul_cancel hL_pos.ne', one_smul]
  have haff_meas : Measurable affMap := by fun_prop
  have hinv_meas : Measurable affInv := by fun_prop
  let A : Set Plane := affInv ⁻¹' S
  have hA_meas : MeasurableSet A := hinv_meas hS_meas
  have hA_eq_img : A = affMap '' S := by
    ext q
    simp only [A, Set.mem_preimage, Set.mem_image]
    exact ⟨fun hq ↦ ⟨affInv q, hq, haff_right q⟩,
      fun ⟨p, hp, hqp⟩ ↦ by rw [← hqp, haff_left p]; exact hp⟩
  have hA_sub : A ⊆ unitSquare := by
    intro q hq
    rw [hA_eq_img] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hS_ball hp
    have h0 : |p 0| ≤ R :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 0) hnorm
    have h1 : |p 1| ≤ R :=
      le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 1) hnorm
    have h0' := abs_le.mp h0
    have h1' := abs_le.mp h1
    rw [mem_unitSquare_iff]
    change (1 / L) * (p 0 + R) ∈ Set.Icc 0 1 ∧ (1 / L) * (p 1 + R) ∈ Set.Icc 0 1
    dsimp only [L]
    exact ⟨⟨by nlinarith [one_div_pos.mpr hL_pos], by
        rw [one_div_mul_eq_div, div_le_one hL_pos]; linarith⟩,
      ⟨by nlinarith [one_div_pos.mpr hL_pos], by
        rw [one_div_mul_eq_div, div_le_one hL_pos]; linarith⟩⟩
  have hmap_vol : Measure.map affMap volume = ENNReal.ofReal (L ^ 2) • volume := by
    have hadd : Measure.map (fun p : Plane ↦ p + shift) volume = volume := by
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs]
      exact measure_preimage_add_right volume shift s
    have hscale : Measure.map (fun p : Plane ↦ (1 / L) • p) volume =
        ENNReal.ofReal (L ^ 2) • volume := by
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, smul_apply, smul_eq_mul]
      have hpre : (fun p : Plane ↦ (1 / L) • p) ⁻¹' s = L • s := by
        ext p; simp only [Set.mem_preimage, Set.mem_smul_set]
        exact ⟨fun hp ↦ ⟨(1 / L) • p, hp, by
            rw [smul_smul, mul_one_div_cancel hL_pos.ne', one_smul]⟩,
          fun ⟨q, hq, hp⟩ ↦ by
            rw [← hp, smul_smul, one_div_mul_cancel hL_pos.ne', one_smul]; exact hq⟩
      rw [hpre, Measure.addHaar_smul_of_nonneg volume (le_of_lt hL_pos)]
      have hfr : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace.trans (Fintype.card_fin 2)
      rw [hfr]
    have hcomp : affMap = (fun p ↦ (1 / L) • p) ∘ (fun p ↦ p + shift) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hadd, hscale]
  have hvol_A : volume A = ENNReal.ofReal ((L ^ 2)⁻¹) * volume S := by
    have hpre_A : affMap ⁻¹' A = S := by ext p; simp [A, haff_left p]
    have h1 := Measure.map_apply haff_meas hA_meas (μ := volume)
    rw [hmap_vol, smul_apply, smul_eq_mul, hpre_A] at h1
    have hL2_ne : ENNReal.ofReal (L ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    calc volume A = (ENNReal.ofReal (L ^ 2))⁻¹ * (ENNReal.ofReal (L ^ 2) * volume A) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hL2_ne ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal ((L ^ 2)⁻¹) * volume S := by
          rw [← h1, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hA_pos : 0 < volume A := by
    rw [hvol_A]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' hS_pos.ne'
  have hvol_real_A : volume.real A = volume.real S / L ^ 2 := by
    rw [Measure.real, Measure.real, hvol_A, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), inv_mul_eq_div]
  have hmp_aff : Measure.map affMap (uniformMeasure S) = uniformMeasure A := by
    ext B hB
    rw [Measure.map_apply haff_meas hB, uniformMeasure_eq, smul_apply, smul_eq_mul,
      Measure.restrict_apply (haff_meas hB), uniformMeasure_eq, smul_apply, smul_eq_mul,
      Measure.restrict_apply hB]
    have hpre_inter : affMap ⁻¹' (B ∩ A) = affMap ⁻¹' B ∩ S := by
      ext p; simp [A, haff_left p]
    have h1 := Measure.map_apply haff_meas (hB.inter hA_meas) (μ := volume)
    rw [hmap_vol, smul_apply, smul_eq_mul, hpre_inter] at h1
    rw [← h1, hvol_A, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.mul_inv (Or.inl (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top))
        (Or.inl (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')),
      inv_inv]
    ring
  have hY_iid : IsUniformIID P (fun i ω ↦ affMap (X i ω)) A := by
    rw [isUniformIID_iff] at hX ⊢
    obtain ⟨hProb, hInd, hLaw⟩ := hX
    refine ⟨hProb, hInd.comp (fun _ ↦ affMap) (fun _ ↦ haff_meas), fun i ↦ ?_⟩
    refine ⟨haff_meas.comp_aemeasurable (hLaw i).aemeasurable, ?_⟩
    change P.map (affMap ∘ X i) = uniformMeasure A
    rw [← AEMeasurable.map_map_of_aemeasurable haff_meas.aemeasurable (hLaw i).aemeasurable,
      (hLaw i).map_eq, hmp_aff]
  filter_upwards [beardwood_halton_hammersley_unitSquare_subset hA_meas hA_sub hA_pos hY_iid]
    with ω hω
  refine hω.congr fun n ↦ ?_
  have himg : sampleFinset (fun i ω ↦ affMap (X i ω)) n ω =
      ((sampleFinset X n ω).image (fun p ↦ p + shift)).image (fun p ↦ (1 / L) • p) := by
    ext q
    simp only [Finset.mem_image, mem_sampleFinset_iff, affMap]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨X i ω + shift, ⟨X i ω, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, rfl⟩; exact ⟨i, hi, rfl⟩
  rw [himg, tspCost_image_smul (by positivity), tspCost_image_add, hvol_real_A]
  have hsq_eq : Real.sqrt (volume.real S / L ^ 2 * (n : ℝ)) =
      Real.sqrt (volume.real S * (n : ℝ)) / L := by
    rw [div_mul_eq_mul_div, Real.sqrt_div (mul_nonneg measureReal_nonneg (Nat.cast_nonneg n)),
      Real.sqrt_sq (le_of_lt hL_pos)]
  rw [hsq_eq]
  field_simp [hL_pos.ne']

/-- Expected optimal TSP tour length of `n` i.i.d. uniform points in any positive-area rectangle
`R`, divided by `√(R.area * n)`, converges to `tspBeta`. -/
theorem tendsto_expect_tspCost_rect {R : Rect} (hw : 0 < R.w) (hh : 0 < R.h) :
    Tendsto (fun n : ℕ ↦
        (∫ x : Fin n → Plane, tspCostFin n x
            ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure R.toSet)) /
          Real.sqrt (R.area * (n : ℝ)))
      atTop (𝓝 tspBeta) := by
  have harea_pos : 0 < R.area := by rw [Rect.area_eq]; exact mul_pos hw hh
  have hvol_R : volume R.toSet = ENNReal.ofReal R.area := R.volume_toSet
  have hvol_pos : 0 < volume R.toSet := by rw [hvol_R]; exact ENNReal.ofReal_pos.mpr harea_pos
  have hvol_real : volume.real R.toSet = R.area := by
    rw [Measure.real, hvol_R, ENNReal.toReal_ofReal (le_of_lt harea_pos)]
  have hprobR : IsProbabilityMeasure (uniformMeasure R.toSet) :=
    isProbabilityMeasure_uniformMeasure hvol_pos.ne' (by rw [hvol_R]; exact ENNReal.ofReal_ne_top)
  let Q : Measure (ℕ → Plane) := Measure.infinitePi (fun _ : ℕ ↦ uniformMeasure R.toSet)
  have hX_R : IsUniformIID Q (fun i (z : ℕ → Plane) ↦ z i) R.toSet :=
    isUniformIID_iff.mpr ⟨inferInstance,
      TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ uniformMeasure R.toSet),
      fun i ↦ ⟨(measurable_pi_apply i).aemeasurable,
        Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformMeasure R.toSet) i⟩⟩
  have hR_bdd : Bornology.IsBounded R.toSet := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|R.x0| + |R.y0| + R.w + R.h, fun p hp ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Rect.mem_toSet_iff] at hp
    have h0 : |p 0| ≤ |R.x0| + R.w := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le R.x0, le_abs_self R.x0, hp.1.1, hp.1.2, R.hw]
    have h1 : |p 1| ≤ |R.y0| + R.h := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le R.y0, le_abs_self R.y0, hp.2.1, hp.2.2, R.hh]
    have hl1 := dist_plane_le_l1 p 0
    simp only [dist_zero_right, PiLp.zero_apply, sub_zero] at hl1
    linarith
  have hae_lim := beardwood_halton_hammersley R.measurableSet_toSet hR_bdd hvol_pos hX_R
  rw [hvol_real] at hae_lim
  let F : ℕ → (ℕ → Plane) → ℝ := fun n z ↦
    tspCost (sampleFinset (fun i w ↦ w i) n z) / Real.sqrt (R.area * (n : ℝ))
  have hF_eq : ∀ (n : ℕ) (z : ℕ → Plane),
      F n z = tspCostFin n (fun i : Fin n ↦ z i.val) / Real.sqrt (R.area * (n : ℝ)) := fun n z ↦ by
    dsimp only [F]; rw [tspCostFin_eq, sampleFinset_eq_image_fin]
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) Q := fun n ↦ by
    have : F n = fun z ↦ tspCostFin n (fun i : Fin n ↦ z i.val) / Real.sqrt (R.area * (n : ℝ)) :=
      funext (hF_eq n)
    rw [this]
    exact (((measurable_tspCostFin n).comp
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val)).div_const _).aestronglyMeasurable
  have hae_mem : ∀ᵐ z ∂Q, ∀ i : ℕ, z i ∈ R.toSet := by
    refine ae_all_iff.mpr fun i ↦ ?_
    have hmp := measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ uniformMeasure R.toSet) i
    have h1 : ∀ᵐ p : Plane ∂uniformMeasure R.toSet, p ∈ R.toSet := by
      rw [ae_iff]; change uniformMeasure R.toSet R.toSetᶜ = 0
      rw [uniformMeasure_eq, smul_apply, Measure.restrict_apply R.measurableSet_toSet.compl]
      simp
    exact hmp.quasiMeasurePreserving.ae h1
  set B : ℝ := 3 + (3 * R.w + 3 * R.h) / Real.sqrt R.area
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hF_bd : ∀ n : ℕ, ∀ᵐ z ∂Q, ‖F n z‖ ≤ B := fun n ↦ by
    filter_upwards [hae_mem] with z hz
    rw [Real.norm_of_nonneg (div_nonneg (tspCost_nonneg _) (Real.sqrt_nonneg _))]
    by_cases hn0 : n = 0
    · subst hn0; simp [sampleFinset_zero, hB_nn]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
      have hsq_pos : 0 < Real.sqrt (R.area * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
      have hsq_area : 0 < Real.sqrt R.area := Real.sqrt_pos.mpr harea_pos
      have hle := tspCost_rect_le (R := R) (S := sampleFinset (fun i w ↦ w i) n z) (fun p hp ↦ by
        obtain ⟨i, _, rfl⟩ := mem_sampleFinset_iff.mp hp; exact hz i)
      have hcard : ((sampleFinset (fun i w ↦ w i) n z).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast card_sampleFinset_le (fun i w ↦ w i) n z
      have hsq_card : Real.sqrt (R.w * R.h * ((sampleFinset (fun i w ↦ w i) n z).card : ℝ)) ≤
          Real.sqrt (R.area * (n : ℝ)) := by
        rw [Rect.area_eq]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hcard (by positivity))
      have hsq_n1 : Real.sqrt R.area ≤ Real.sqrt (R.area * (n : ℝ)) :=
        Real.sqrt_le_sqrt (by nlinarith)
      have h1 : (3 * Real.sqrt (R.area * (n : ℝ)) + (3 * R.w + 3 * R.h)) /
          Real.sqrt (R.area * (n : ℝ)) ≤ B := by
        rw [add_div, mul_div_cancel_right₀ _ hsq_pos.ne']
        have h2 : (3 * R.w + 3 * R.h) / Real.sqrt (R.area * (n : ℝ)) ≤
            (3 * R.w + 3 * R.h) / Real.sqrt R.area :=
          div_le_div_of_nonneg_left (by positivity) hsq_area hsq_n1
        dsimp only [B]; linarith
      exact le_trans (div_le_div_of_nonneg_right (by linarith) (le_of_lt hsq_pos)) h1
  have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ B) hF_meas (integrable_const B)
    hF_bd hae_lim
  rw [integral_const, probReal_univ, one_smul] at hdct
  refine hdct.congr fun n ↦ ?_
  have hmap_n : Q.map (fun (z : ℕ → Plane) (i : Fin n) ↦ z i.val) =
      Measure.pi (fun _ : Fin n ↦ uniformMeasure R.toSet) := by
    have hInd_fin : iIndepFun (fun (i : Fin n) (z : ℕ → Plane) ↦ z i.val) Q :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ ↦ uniformMeasure R.toSet)).precomp
        Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (measurable_pi_apply i.val).aemeasurable)).mp
      hInd_fin]
    congr 1; funext i
    exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ uniformMeasure R.toSet) i.val
  have hmeas_n : Measurable (fun (z : ℕ → Plane) (i : Fin n) ↦ z i.val) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val
  have heq_int : ∫ z, F n z ∂Q =
      (∫ x : Fin n → Plane, tspCostFin n x
          ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure R.toSet)) /
        Real.sqrt (R.area * (n : ℝ)) := by
    have h1 : F n = fun z ↦ tspCostFin n (fun i : Fin n ↦ z i.val) /
        Real.sqrt (R.area * (n : ℝ)) := funext (hF_eq n)
    rw [h1, integral_div, ← hmap_n, integral_map hmeas_n.aemeasurable
      (measurable_tspCostFin n).aestronglyMeasurable]
  exact heq_int

end GeneralBoundedDomains

end Papers.arxiv_2109_06958
