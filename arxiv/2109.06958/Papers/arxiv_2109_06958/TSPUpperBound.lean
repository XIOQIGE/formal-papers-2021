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

public import Papers.arxiv_2109_06958.TSPGeneralDomain
public import Papers.arxiv_2109_06958.TSPLowerBound
public import Papers.arxiv_2109_06958.TSPUpperBoundStrip

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Strict Upper Bound `tspBeta < 0.92117` and Lemma 4 (`lem:TSP`)

This module combines the single-strip expectation upper bound `stripExp_typical_upper_bound` with
strip-assignment conditioning (`tspMean_le_stripAvg`) and Binomial Chebyshev concentration to prove
`tspBeta < betaUpper` (`β < 0.92117`), completing Lemma 4 (`lem:TSP`) of Mathieu–Zhou (2021).

## Main results

- `tspBeta_lt_betaUpper`: strict upper bound `tspBeta < betaUpper` (`β < 0.92117`).
- `lemma_TSP`: Beardwood–Halton–Hammersley strong law of large numbers for 2D Euclidean TSP on
  bounded positive-measure supports together with `0.62866 < β < 0.92117` (`lem:TSP`).
-/

open Filter MeasureTheory Topology
open scoped ENNReal

public section

namespace Papers.arxiv_2109_06958

section StripConditioningAndBetaUpper

/-- Binomial weight `C(n, r) * (1/m)^r * (1 - 1/m)^(n - r)` for `Bin(n, 1/m)`. -/
private noncomputable def binomStripProb (m n r : ℕ) : ℝ :=
  (n.choose r : ℝ) * (1 / (m : ℝ)) ^ r * (1 - 1 / (m : ℝ)) ^ (n - r)

/-- Expectation of `f` under `Bin(n, 1/m)`. -/
private noncomputable def binomStripAvg (m n : ℕ) (f : ℕ → ℝ) : ℝ :=
  ∑ r ∈ Finset.range (n + 1), binomStripProb m n r * f r

/-- Half-open horizontal strips of height `1 / m` are pairwise disjoint. -/
private theorem stripRect_halfOpen_pairwise_disjoint (m : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin m)) (fun j ↦ (stripRect m j).halfOpen) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (stripRect m j₁).halfOpen (stripRect m j₂).halfOpen
  rw [Set.disjoint_left]
  intro p h1 h2
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) j₁.isLt)
  rw [Rect.mem_halfOpen_iff, stripRect_y0, stripRect_h] at h1 h2
  have hlt1 : (j₁.val : ℝ) < (j₂.val : ℝ) + 1 := by
    have : (j₁.val : ℝ) / (m : ℝ) < ((j₂.val : ℝ) + 1) / (m : ℝ) := by
      rw [add_div]; exact lt_of_le_of_lt h1.2.1 h2.2.2
    exact (div_lt_div_iff_of_pos_right hm_pos).mp this
  have hlt2 : (j₂.val : ℝ) < (j₁.val : ℝ) + 1 := by
    have : (j₂.val : ℝ) / (m : ℝ) < ((j₁.val : ℝ) + 1) / (m : ℝ) := by
      rw [add_div]; exact lt_of_le_of_lt h2.2.1 h1.2.2
    exact (div_lt_div_iff_of_pos_right hm_pos).mp this
  have h1' : j₁.val < j₂.val + 1 := by exact_mod_cast hlt1
  have h2' : j₂.val < j₁.val + 1 := by exact_mod_cast hlt2
  exact hne (Fin.ext (by omega))

/-- Uniform measure on `[0, 1]²` equals the uniform mixture of `m` horizontal strips. -/
private theorem measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem uniformMeasure_unitSquare_eq_stripAvg {m : ℕ} (hm : 1 ≤ m) :
    uniformMeasure unitSquare =
      ENNReal.ofReal (1 / (m : ℝ)) • ∑ j : Fin m, uniformMeasure (stripRect m j).halfOpen := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hstrip_vol : ∀ j : Fin m,
      volume (stripRect m j).halfOpen = ENNReal.ofReal (1 / (m : ℝ)) := fun j ↦ by
    rw [Rect.volume_halfOpen, Rect.area_eq, stripRect_w, stripRect_h, one_mul]
  have hstrip_u : ∀ j : Fin m,
      ENNReal.ofReal (1 / (m : ℝ)) • uniformMeasure (stripRect m j).halfOpen =
        volume.restrict (stripRect m j).halfOpen := fun j ↦ by
    rw [uniformMeasure_eq, hstrip_vol, smul_smul, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    have hmul : 1 / (m : ℝ) * (1 / (m : ℝ))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    rw [hmul, ENNReal.ofReal_one, one_smul]
  rw [Finset.smul_sum]
  simp_rw [hstrip_u]
  have hdisj := stripRect_halfOpen_pairwise_disjoint m
  have hunion_eq : ∑ j : Fin m, volume.restrict (stripRect m j).halfOpen =
      volume.restrict (⋃ j ∈ (Finset.univ : Finset (Fin m)), (stripRect m j).halfOpen) := by
    ext s hs
    rw [measure_finset_sum_apply, Measure.restrict_apply hs, Set.inter_iUnion₂,
      measure_biUnion_finset]
    · simp_rw [Measure.restrict_apply hs]
    · intro j₁ _ j₂ _ hne
      exact (hdisj (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
        Set.inter_subset_right Set.inter_subset_right
    · intro j _
      exact hs.inter (stripRect m j).measurableSet_halfOpen
  rw [hunion_eq, uniformMeasure_unitSquare]
  let uRect : Rect := ⟨0, 1, 0, 1, zero_le_one, zero_le_one⟩
  have hu_toSet : uRect.toSet = unitSquare := by
    ext p; simp [uRect, Rect.mem_toSet_iff, mem_unitSquare_iff]
  have hset_eq : (⋃ j ∈ (Finset.univ : Finset (Fin m)), (stripRect m j).halfOpen) =
      uRect.halfOpen := by
    ext p
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Rect.mem_halfOpen_iff,
      stripRect_x0, stripRect_w, stripRect_y0, stripRect_h, uRect, zero_add]
    constructor
    · rintro ⟨j, ⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩
      have hj : (j.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.isLt
      have h1hi : (j.val : ℝ) / (m : ℝ) + 1 / (m : ℝ) ≤ 1 := by
        rw [← add_div, div_le_one hm_pos]; exact hj
      exact ⟨⟨h0l, h0r⟩, ⟨le_trans (by positivity) h1l, lt_of_lt_of_le h1r h1hi⟩⟩
    · rintro ⟨⟨h0l, h0r⟩, ⟨h1l, h1r⟩⟩
      have hfl1 : ⌊p 1 * (m : ℝ)⌋₊ < m := by
        rw [Nat.floor_lt (mul_nonneg h1l (le_of_lt hm_pos))]; nlinarith
      refine ⟨⟨⌊p 1 * (m : ℝ)⌋₊, hfl1⟩, ⟨h0l, h0r⟩,
        ⟨(div_le_iff₀ hm_pos).mpr (Nat.floor_le (by positivity)), ?_⟩⟩
      rw [← add_div, lt_div_iff₀ hm_pos]; exact Nat.lt_floor_add_one _
  rw [hset_eq]
  have hae : (uRect.halfOpen : Set Plane) =ᵐ[volume] unitSquare := by
    rw [← hu_toSet, MeasureTheory.ae_eq_set]
    have hsub : uRect.halfOpen ⊆ uRect.toSet := uRect.halfOpen_subset_toSet
    refine ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], ?_⟩
    have hdiff : volume (uRect.toSet \ uRect.halfOpen) =
        volume uRect.toSet - volume uRect.halfOpen :=
      measure_sdiff hsub uRect.measurableSet_halfOpen.nullMeasurableSet
        (by rw [uRect.volume_halfOpen]; exact ENNReal.ofReal_ne_top)
    rw [hdiff, uRect.volume_toSet, uRect.volume_halfOpen, tsub_self]
  exact (Measure.restrict_congr_set hae).symm

/-- Expanding an integral against a product of uniform finite mixtures over `Fin n`. -/
private theorem integral_pi_finset_avg {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (hι : 0 < Fintype.card ι) (μ : ι → Measure α) [∀ c, IsProbabilityMeasure (μ c)] :
    ∀ (n : ℕ) {f : (Fin n → α) → ℝ}, Measurable f → ∀ {B : ℝ}, (∀ x, |f x| ≤ B) →
      ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦
          ENNReal.ofReal (1 / (Fintype.card ι : ℝ)) • ∑ c : ι, μ c) =
        (1 / (Fintype.card ι : ℝ)) ^ n *
          ∑ c : Fin n → ι, ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t)) := by
  set M : ℝ := (Fintype.card ι : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr hι
  set ν : Measure α := ENNReal.ofReal (1 / M) • ∑ c : ι, μ c
  have : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [smul_apply, measure_finset_sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    have : 1 / M * M = 1 := one_div_mul_cancel hM_pos.ne'
    rw [this, ENNReal.ofReal_one]
  intro n
  induction n with
  | zero =>
    intro f _ _ _
    have hu : (Finset.univ : Finset (Fin 0 → ι)) = {Fin.elim0} := by
      ext c
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (funext fun i ↦ i.elim0), fun _ ↦ Finset.mem_univ _⟩
    rw [hu, Finset.sum_singleton, pow_zero, one_mul]
    have hpi : (Measure.pi fun _ : Fin 0 ↦ ν) = Measure.pi (fun t : Fin 0 ↦ μ (Fin.elim0 t)) := by
      congr 1; funext t; exact t.elim0
    rw [hpi]
  | succ n ih =>
    intro f hf B hB
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0
    have hF_meas : Measurable (fun q : α × (Fin n → α) ↦ f (e.symm q)) := hf.comp e.symm.measurable
    have hF_int : Integrable (fun q ↦ f (e.symm q)) (ν.prod (Measure.pi fun _ : Fin n ↦ ν)) :=
      Integrable.of_bound hF_meas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hB _)
    rw [← (hmp.symm e).integral_comp' (g := f), integral_prod _ hF_int]
    have hinner_eq : ∀ a : α,
        ∫ y, f (e.symm (a, y)) ∂Measure.pi (fun _ : Fin n ↦ ν) =
          (1 / M) ^ n * ∑ c' : Fin n → ι,
            ∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t)) := fun a ↦
      ih (hF_meas.comp (measurable_const.prodMk measurable_id)) fun y ↦ hB _
    simp_rw [hinner_eq, integral_const_mul]
    have hsum_int : ∀ c' : Fin n → ι,
        Integrable (fun a ↦ ∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) ν := by
      intro c'
      have hFc' : Integrable (fun q ↦ f (e.symm q)) (ν.prod (Measure.pi fun t ↦ μ (c' t))) :=
        Integrable.of_bound hF_meas.aestronglyMeasurable B
          (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hB _)
      exact hFc'.integral_prod_left
    rw [integral_finsetSum _ fun c' _ ↦ hsum_int c']
    have houter : ∀ c' : Fin n → ι,
        ∫ a, (∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) ∂ν =
          (1 / M) * ∑ c₀ : ι,
            ∫ a, (∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) ∂μ c₀ := by
      intro c'
      have hInt_c₀ : ∀ c₀ : ι,
          Integrable (fun a ↦ ∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) (μ c₀) :=
        fun c₀ ↦ (Integrable.of_bound hF_meas.aestronglyMeasurable B
          (Filter.Eventually.of_forall fun q ↦ by
            rw [Real.norm_eq_abs]; exact hB _)).integral_prod_left
      dsimp only [ν]
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        integral_finsetSum_measure fun c₀ _ ↦ hInt_c₀ c₀]
    simp_rw [houter, ← Finset.mul_sum]
    have hback : ∀ (c₀ : ι) (c' : Fin n → ι),
        ∫ a, (∫ y, f (e.symm (a, y)) ∂Measure.pi (fun t ↦ μ (c' t))) ∂μ c₀ =
          ∫ x, f x ∂Measure.pi (fun t : Fin (n + 1) ↦ μ (Fin.cons (α := fun _ ↦ ι) c₀ c' t)) := by
      intro c₀ c'
      have hFc : Integrable (fun q ↦ f (e.symm q))
          ((μ c₀).prod (Measure.pi fun t ↦ μ (c' t))) :=
        Integrable.of_bound hF_meas.aestronglyMeasurable B
          (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_eq_abs]; exact hB _)
      rw [← integral_prod _ hFc]
      have hmp_c := (measurePreserving_piFinSuccAbove
        (fun t : Fin (n + 1) ↦ μ (Fin.cons (α := fun _ ↦ ι) c₀ c' t)) 0).symm e
      have hpi_eq : ((μ c₀).prod (Measure.pi fun t ↦ μ (c' t))) =
          (μ (Fin.cons (α := fun _ ↦ ι) c₀ c' 0)).prod
            (Measure.pi fun j : Fin n ↦
              μ (Fin.cons (α := fun _ ↦ ι) c₀ c' ((0 : Fin (n + 1)).succAbove j))) := by
        congr 2
      rw [hpi_eq]
      exact hmp_c.integral_comp' (g := f)
    simp_rw [hback]
    let eqv : (Fin n → ι) × ι ≃ (Fin (n + 1) → ι) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ι) p.2 p.1
        invFun := fun c ↦ (fun j ↦ c j.succ, c 0)
        left_inv := fun ⟨c', c₀⟩ ↦ by ext <;> simp
        right_inv := fun c ↦ by ext t; refine Fin.cases ?_ ?_ t <;> simp }
    have hsum_eq : ∑ c' : Fin n → ι, ∑ c₀ : ι,
        ∫ x, f x ∂Measure.pi (fun t : Fin (n + 1) ↦ μ (Fin.cons (α := fun _ ↦ ι) c₀ c' t)) =
        ∑ c : Fin (n + 1) → ι, ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t)) := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv eqv _ _ fun ⟨c', c₀⟩ ↦ rfl
    rw [hsum_eq]
    ring

/-- Averaging `g (#{t | c t = j₀})` over uniform assignments `c : Fin n → Fin m` yields
`binomStripAvg m n g`. -/
private theorem sum_assign_count_eq_binom_strip {m n : ℕ} (hm : 1 ≤ m) (j₀ : Fin m)
    (g : ℕ → ℝ) :
    (1 / (m : ℝ)) ^ n *
      ∑ c : Fin n → Fin m, g (Finset.univ.filter fun t ↦ c t = j₀).card =
      binomStripAvg m n g := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hgroup : ∑ c : Fin n → Fin m, g (Finset.univ.filter fun t ↦ c t = j₀).card =
      ∑ A : Finset (Fin n),
        ∑ _c ∈ Finset.univ.filter (fun c : Fin n → Fin m ↦
          Finset.univ.filter (fun t ↦ c t = j₀) = A), g A.card := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun c : Fin n → Fin m ↦
        Finset.univ.filter fun t ↦ c t = j₀) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun c hc ↦ ?_
    rw [(Finset.mem_filter.mp hc).2]
  have hfiber_card : ∀ A : Finset (Fin n),
      (Finset.univ.filter (fun c : Fin n → Fin m ↦
        Finset.univ.filter (fun t ↦ c t = j₀) = A)).card = (m - 1) ^ (n - A.card) := by
    intro A
    let B := (Finset.univ : Finset (Fin n)) \ A
    let Other := (Finset.univ : Finset (Fin m)).erase j₀
    have hOther_card : Other.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    have hB_card : B.card = n - A.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      dsimp only [B]; omega
    let e : { c : Fin n → Fin m // Finset.univ.filter (fun t ↦ c t = j₀) = A } ≃
        (B → Other) :=
      { toFun := fun ⟨c, hc⟩ ⟨t, ht⟩ ↦ ⟨c t, Finset.mem_erase.mpr ⟨by
          intro heq
          have htA : t ∈ A := by rw [← hc]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, heq⟩
          exact (Finset.mem_sdiff.mp ht).2 htA, Finset.mem_univ _⟩⟩
        invFun := fun f ↦ ⟨fun t ↦ if h : t ∈ B then (f ⟨t, h⟩).1 else j₀, by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases ht : t ∈ A
          · have hnot : t ∉ B := fun hb ↦ (Finset.mem_sdiff.mp hb).2 ht
            simp [hnot, ht]
          · have hmem : t ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
            have hne : (f ⟨t, hmem⟩).1 ≠ j₀ := (Finset.mem_erase.mp (f ⟨t, hmem⟩).2).1
            simp [hmem, hne, ht]⟩
        left_inv := fun ⟨c, hc⟩ ↦ by
          apply Subtype.ext; funext t
          by_cases ht : t ∈ B
          · simp [ht]
          · have htA : t ∈ A := by
              by_contra hnot; exact ht (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, hnot⟩)
            have hct : c t = j₀ := by
              rw [← hc] at htA; exact (Finset.mem_filter.mp htA).2
            simp [ht, hct]
        right_inv := fun f ↦ by
          funext ⟨t, ht⟩; apply Subtype.ext; simp [ht] }
    have h1 : (Finset.univ.filter (fun c : Fin n → Fin m ↦
        Finset.univ.filter (fun t ↦ c t = j₀) = A)).card =
        Fintype.card { c : Fin n → Fin m // Finset.univ.filter (fun t ↦ c t = j₀) = A } :=
      (Fintype.card_subtype _).symm
    rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
      hOther_card, hB_card]
  rw [hgroup]
  simp_rw [Finset.sum_const, hfiber_card, nsmul_eq_mul, Nat.cast_pow]
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n + 1))
    (g := fun A : Finset (Fin n) ↦ A.card)
    (fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ A)))]
  have hfib_r : ∀ r ∈ Finset.range (n + 1),
      ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = r),
        ((m - 1 : ℕ) : ℝ) ^ (n - A.card) * g A.card =
        (n.choose r : ℝ) * ((m - 1 : ℕ) : ℝ) ^ (n - r) * g r := by
    intro r _
    have hcongr : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = r),
        ((m - 1 : ℕ) : ℝ) ^ (n - A.card) * g A.card =
        ∑ _A ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
          ((m - 1 : ℕ) : ℝ) ^ (n - r) * g r := by
      have hset : Finset.univ.filter (fun A : Finset (Fin n) ↦ A.card = r) =
          Finset.powersetCard r (Finset.univ : Finset (Fin n)) := by
        ext A; simp [Finset.mem_powersetCard]
      rw [hset]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [(Finset.mem_powersetCard.mp hA).2]
    rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl hfib_r, Finset.mul_sum]
  dsimp only [binomStripAvg, binomStripProb]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  rw [hsub_cast]
  have hpow_split : (1 / (m : ℝ)) ^ n = (1 / (m : ℝ)) ^ r * (1 / (m : ℝ)) ^ (n - r) := by
    rw [← pow_add, Nat.add_sub_of_le hrn]
  have h1sub : (1 / (m : ℝ)) * ((m : ℝ) - 1) = 1 - 1 / (m : ℝ) := by field_simp [hm_pos.ne']
  calc (1 / (m : ℝ)) ^ n * ((n.choose r : ℝ) * ((m : ℝ) - 1) ^ (n - r) * g r)
      = (1 / (m : ℝ)) ^ r * (1 / (m : ℝ)) ^ (n - r) *
          ((n.choose r : ℝ) * ((m : ℝ) - 1) ^ (n - r) * g r) := by rw [hpow_split]
    _ = (n.choose r : ℝ) * (1 / (m : ℝ)) ^ r *
          ((1 / (m : ℝ)) * ((m : ℝ) - 1)) ^ (n - r) * g r := by rw [mul_pow]; ring
    _ = (n.choose r : ℝ) * (1 / (m : ℝ)) ^ r * (1 - 1 / (m : ℝ)) ^ (n - r) * g r := by rw [h1sub]

/-- Expected TSP tour length upper bound by conditioning on `m` horizontal strips. -/
private theorem tspMean_le_stripAvg {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    tspMean n ≤ (m : ℝ) * binomStripAvg m n (stripExp m) + 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let μ : Fin m → Measure Plane := fun j ↦ uniformMeasure (stripRect m j).halfOpen
  have : ∀ j : Fin m, IsProbabilityMeasure (μ j) := fun j ↦
    isProbabilityMeasure_uniformMeasure
      (by rw [Rect.volume_halfOpen, Rect.area_eq, stripRect_w, stripRect_h]; positivity)
      (by rw [Rect.volume_halfOpen]; exact ENNReal.ofReal_ne_top)
  have hν_eq : uniformMeasure unitSquare =
      ENNReal.ofReal (1 / (Fintype.card (Fin m) : ℝ)) • ∑ j : Fin m, μ j := by
    simpa [Fintype.card_fin] using uniformMeasure_unitSquare_eq_stripAvg hm
  have hcard_pos : 0 < Fintype.card (Fin m) := by simp only [Fintype.card_fin]; exact hm
  set B := 3 * Real.sqrt (n : ℝ) + 6
  let f : (Fin n → Plane) → ℝ := fun x ↦ min (tspCostFin n x) B
  have hf_meas : Measurable f := (measurable_tspCostFin n).min measurable_const
  have hf_bd : ∀ x, |f x| ≤ B := fun x ↦ by
    rw [abs_of_nonneg (le_min (tspCostFin_nonneg n x) (by positivity))]
    exact min_le_right _ _
  have hmean_eq : tspMean n = ∫ x, f x ∂Measure.pi (fun _ : Fin n ↦ uniformMeasure unitSquare) := by
    rw [tspMean_eq]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_unitSquare_pi n] with x hx
    exact (min_eq_left (tspCostFin_le_of_mem_unitSquare hx)).symm
  rw [hmean_eq, hν_eq, integral_pi_finset_avg hcard_pos μ n hf_meas hf_bd]
  simp only [Fintype.card_fin]
  have hstrip_bound : ∀ c : Fin n → Fin m,
      ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t)) ≤
        (∑ j : Fin m, stripExp m (Finset.univ.filter fun t ↦ c t = j).card) + 3 := by
    intro c
    have hf_int : Integrable f (Measure.pi fun t ↦ μ (c t)) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bd x)
    have hterm_eq : ∀ j : Fin m,
        let A := Finset.univ.filter fun t : Fin n ↦ c t = j
        Integrable (fun x : Fin n → Plane ↦
            stripTourCost m j (fun i : Fin A.card ↦ x (A.equivFin.symm i).1))
          (Measure.pi fun t ↦ μ (c t)) ∧
        ∫ x : Fin n → Plane,
            stripTourCost m j (fun i : Fin A.card ↦ x (A.equivFin.symm i).1)
            ∂Measure.pi (fun t ↦ μ (c t)) = stripExp m A.card := by
      intro j A
      let emb : Fin A.card ↪ Fin n :=
        ⟨fun i ↦ (A.equivFin.symm i).1,
         fun a b hab ↦ A.equivFin.symm.injective (Subtype.ext hab)⟩
      have hmp_proj : MeasurePreserving
          (fun (x : Fin n → Plane) (i : Fin A.card) ↦ x (emb i))
          (Measure.pi fun t ↦ μ (c t)) (Measure.pi fun _ : Fin A.card ↦ μ j) := by
        have h0 := TauCeti.measurePreserving_pi_comp_embedding (fun t : Fin n ↦ μ (c t)) emb
        have hμ_eq : (fun i : Fin A.card ↦ μ (c (emb i))) = fun _ : Fin A.card ↦ μ j :=
          funext fun i ↦ by
            change μ (c (A.equivFin.symm i).1) = μ j
            rw [(Finset.mem_filter.mp (A.equivFin.symm i).2).2]
        simpa only [hμ_eq] using h0
      have hbase := integral_stripTourCost_eq_stripExp hm j A.card
      refine ⟨(hmp_proj.integrable_comp
        (measurable_stripTourCost m j A.card).aestronglyMeasurable).mpr hbase.1, ?_⟩
      rw [← hbase.2, ← hmp_proj.map_eq, integral_map hmp_proj.measurable.aemeasurable
        (measurable_stripTourCost m j A.card).aestronglyMeasurable]
      rfl
    have hpt : ∀ x : Fin n → Plane, f x ≤ (∑ j : Fin m,
          let A := Finset.univ.filter fun t : Fin n ↦ c t = j
          stripTourCost m j (fun i : Fin A.card ↦ x (A.equivFin.symm i).1)) + 3 := fun x ↦
      (min_le_left _ _).trans (tspCostFin_le_sum_stripTourCost hm x c)
    calc ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t))
        ≤ ∫ x, ((∑ j : Fin m,
            let A := Finset.univ.filter fun t : Fin n ↦ c t = j
            stripTourCost m j (fun i : Fin A.card ↦ x (A.equivFin.symm i).1)) + 3)
            ∂Measure.pi (fun t ↦ μ (c t)) :=
          integral_mono hf_int
            ((integrable_finsetSum _ fun j _ ↦ (hterm_eq j).1).add (integrable_const 3)) hpt
      _ = (∑ j : Fin m, stripExp m (Finset.univ.filter fun t ↦ c t = j).card) + 3 := by
          rw [integral_add (integrable_finsetSum _ fun j _ ↦ (hterm_eq j).1) (integrable_const 3),
            integral_finsetSum _ fun j _ ↦ (hterm_eq j).1, integral_const, probReal_univ, one_smul]
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ (hterm_eq j).2
  have hsum_le : (1 / (m : ℝ)) ^ n * ∑ c : Fin n → Fin m, ∫ x, f x ∂Measure.pi (fun t ↦ μ (c t)) ≤
      (1 / (m : ℝ)) ^ n * ∑ c : Fin n → Fin m,
        ((∑ j : Fin m, stripExp m (Finset.univ.filter fun t ↦ c t = j).card) + 3) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ hstrip_bound c) (by positivity)
  have hconst_avg : (1 / (m : ℝ)) ^ n * ∑ _c : Fin n → Fin m, (3 : ℝ) = 3 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, ← mul_assoc]
    have hpow : (1 / (m : ℝ)) ^ n * ((m ^ n : ℕ) : ℝ) = 1 := by
      push_cast; rw [← mul_pow, one_div_mul_cancel hm_pos.ne', one_pow]
    rw [hpow, one_mul]
  have hmain_avg : (1 / (m : ℝ)) ^ n * ∑ c : Fin n → Fin m,
        ∑ j : Fin m, stripExp m (Finset.univ.filter fun t ↦ c t = j).card =
      (m : ℝ) * binomStripAvg m n (stripExp m) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [sum_assign_count_eq_binom_strip hm _ (stripExp m), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_add_distrib, mul_add, hmain_avg, hconst_avg] at hsum_le
  exact hsum_le

/-- Pascal recursion for `∑_{r=0}^{n+1} C(n+1, r) p^r q^{n+1-r} f r`. -/
private theorem binom_sum_succ (p q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    ∑ r ∈ Finset.range (n + 2), ((n + 1).choose r : ℝ) * p ^ r * q ^ (n + 1 - r) * f r =
      q * (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * q ^ (n - r) * f r) +
      p * (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * q ^ (n - r) * f (r + 1)) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ, Nat.choose_zero_right, Nat.choose_self]
  simp only [Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero, Nat.sub_self]
  have hmid : ∑ k ∈ Finset.range n,
        ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n + 1 - (k + 1)) * f (k + 1) =
      (∑ k ∈ Finset.range n, (n.choose k : ℝ) * p ^ (k + 1) * q ^ (n - k) * f (k + 1)) +
      (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - k) * f (k + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ]
    ring
  rw [hmid]
  have h1 : q * (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * q ^ (n - r) * f r) =
      (∑ k ∈ Finset.range n, (n.choose (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - k) * f (k + 1)) +
        q ^ (n + 1) * f 0 := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k + 1 ≤ n := Finset.mem_range.mp hk
      have hpow : q * q ^ (n - (k + 1)) = q ^ (n - k) := by
        rw [← pow_succ', show n - (k + 1) + 1 = n - k by omega]
      calc q * ((n.choose (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - (k + 1)) * f (k + 1))
          = (n.choose (k + 1) : ℝ) * p ^ (k + 1) * (q * q ^ (n - (k + 1))) * f (k + 1) := by ring
        _ = (n.choose (k + 1) : ℝ) * p ^ (k + 1) * q ^ (n - k) * f (k + 1) := by rw [hpow]
    · simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul, Nat.sub_zero]
      rw [pow_succ']; ring
  have h2 : p * (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * q ^ (n - r) * f (r + 1)) =
      (∑ k ∈ Finset.range n, (n.choose k : ℝ) * p ^ (k + 1) * q ^ (n - k) * f (k + 1)) +
        p ^ (n + 1) * f (n + 1) := by
    rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ']; ring
    · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
      rw [pow_succ']; ring
  rw [h1, h2]
  ring

/-- Zeroth, first, and second central moments of `Bin(n, p)` (`0 ≤ p ≤ 1`). -/
private theorem binom_moments (p : ℝ) (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) = 1) ∧
    (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) * (r : ℝ) =
      (n : ℝ) * p) ∧
    (∑ r ∈ Finset.range (n + 1), (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) *
        ((r : ℝ) - (n : ℝ) * p) ^ 2 = (n : ℝ) * p * (1 - p)) := by
  have h012 : ∀ k : ℕ,
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) = 1) ∧
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) * (r : ℝ) =
        (k : ℝ) * p) ∧
      (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) * (r : ℝ) ^ 2 =
        (k : ℝ) * p * (1 - p) + ((k : ℝ) * p) ^ 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ih0, ih1, ih2⟩ := ih
      have hs0 : ∑ r ∈ Finset.range (k + 2),
            ((k + 1).choose r : ℝ) * p ^ r * (1 - p) ^ (k + 1 - r) = 1 := by
        have h := binom_sum_succ p (1 - p) k (fun _ ↦ 1)
        simp only [mul_one] at h
        rw [h, ih0]; ring
      have hs1 : ∑ r ∈ Finset.range (k + 2),
            ((k + 1).choose r : ℝ) * p ^ r * (1 - p) ^ (k + 1 - r) * (r : ℝ) =
          ((k + 1 : ℕ) : ℝ) * p := by
        have h := binom_sum_succ p (1 - p) k (fun r ↦ (r : ℝ))
        have hshift : ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) * ((r + 1 : ℕ) : ℝ) =
            (k : ℝ) * p + 1 := by
          have hEq : ∀ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) * ((r + 1 : ℕ) : ℝ) =
              (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) * (r : ℝ) +
              (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) := fun r _ ↦ by push_cast; ring
          rw [Finset.sum_congr rfl hEq, Finset.sum_add_distrib, ih1, ih0]
        rw [h, ih1, hshift]; push_cast; ring
      have hs2 : ∑ r ∈ Finset.range (k + 2),
            ((k + 1).choose r : ℝ) * p ^ r * (1 - p) ^ (k + 1 - r) * (r : ℝ) ^ 2 =
          ((k + 1 : ℕ) : ℝ) * p * (1 - p) + (((k + 1 : ℕ) : ℝ) * p) ^ 2 := by
        have h := binom_sum_succ p (1 - p) k (fun r ↦ (r : ℝ) ^ 2)
        have hshift : ∑ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) * ((r + 1 : ℕ) : ℝ) ^ 2 =
            ((k : ℝ) * p * (1 - p) + ((k : ℝ) * p) ^ 2) + 2 * ((k : ℝ) * p) + 1 := by
          have hEq : ∀ r ∈ Finset.range (k + 1),
              (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) * ((r + 1 : ℕ) : ℝ) ^ 2 =
              ((k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) * (r : ℝ) ^ 2 +
                2 * ((k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) * (r : ℝ))) +
              (k.choose r : ℝ) * p ^ r * (1 - p) ^ (k - r) := fun r _ ↦ by push_cast; ring
          rw [Finset.sum_congr rfl hEq, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ih2, ih1, ih0]
        rw [h, ih2, hshift]; push_cast; ring
      exact ⟨hs0, hs1, hs2⟩
  obtain ⟨h0, h1, h2⟩ := h012 n
  refine ⟨h0, h1, ?_⟩
  have hEq : ∀ r ∈ Finset.range (n + 1),
      (n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) * ((r : ℝ) - (n : ℝ) * p) ^ 2 =
      ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) * (r : ℝ) ^ 2 -
        (2 * (n : ℝ) * p) * ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r) * (r : ℝ))) +
      ((n : ℝ) * p) ^ 2 * ((n.choose r : ℝ) * p ^ r * (1 - p) ^ (n - r)) := fun r _ ↦ by ring
  rw [Finset.sum_congr rfl hEq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h2, h1, h0]
  ring

/-- Limit of `swapBlockLower δ s` as `s → ∞` for fixed `δ`. -/
private noncomputable def swapBlockLim (δ : ℝ) : ℝ :=
  (4 / 81 : ℝ) *
    (((7 / 6 : ℝ) ^ 2 *
        ((1 - Real.exp (-stripW * (1 - δ) * (1 / 2)) - Real.exp (-stripW * (1 - δ) * (2 / 5)) +
            Real.exp (-stripW * (1 + δ) * (9 / 10))) / (259 / 100) +
          ((Real.exp (-stripW * (1 + δ) * (1 / 2)) - Real.exp (-stripW * (1 - δ) * (3 / 2))) -
            (Real.exp (-stripW * (1 - δ) * (9 / 10)) -
              Real.exp (-stripW * (1 + δ) * (19 / 10)))) / (392 / 100))) -
      (1 / (stripW * (1 - δ))) *
        (1 - Real.exp (-stripW * (1 + δ) * (2 / 5)) * (1 + stripW * (1 - δ) * (2 / 5))))

private theorem swapBlockLim_zero : swapBlockLim 0 = 3 * swapSavingExp := by
  dsimp only [swapBlockLim]
  rw [swapSavingExp_eq]
  have hw := stripW_pos
  have he9 : Real.exp (-stripW * (1 + 0) * (9 / 10)) =
      Real.exp (-stripW * (1 / 2)) * Real.exp (-stripW * (2 / 5)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he19 : Real.exp (-stripW * (1 + 0) * (19 / 10)) =
      Real.exp (-stripW * (3 / 2)) * Real.exp (-stripW * (2 / 5)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he9' : Real.exp (-stripW * (1 - 0) * (9 / 10)) =
      Real.exp (-stripW * (1 / 2)) * Real.exp (-stripW * (2 / 5)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he9, he19, he9']
  simp only [sub_zero, add_zero, mul_one]
  field_simp [hw.ne']
  ring

private theorem tendsto_swapBlockLower (δ : ℝ) :
    Tendsto (fun s : ℝ ↦ swapBlockLower δ s) atTop (𝓝 (swapBlockLim δ)) := by
  let G : ℝ → ℝ := fun r ↦
    (4 / 81 : ℝ) *
      (((7 / 6 : ℝ) ^ 2 *
          ((1 - Real.exp (-stripW * (1 - δ) * (1 / 2)) - Real.exp (-stripW * (1 - δ) * (2 / 5)) +
              Real.exp (-stripW * (1 + δ) * (9 / 10) - r * (9 / 10) ^ 2)) / (259 / 100) +
            ((Real.exp (-stripW * (1 + δ) * (1 / 2) - r * (1 / 2) ^ 2) -
                Real.exp (-stripW * (1 - δ) * (3 / 2))) -
              (Real.exp (-stripW * (1 - δ) * (9 / 10)) -
                Real.exp (-stripW * (1 + δ) * (19 / 10) - r * (19 / 10) ^ 2))) / (392 / 100))) -
        (1 / (stripW * (1 - δ))) *
          (1 - Real.exp (-stripW * (1 + δ) * (2 / 5) - r * (2 / 5) ^ 2) *
            (1 + stripW * (1 - δ) * (2 / 5))))
  have hG_cont : Continuous G := by dsimp only [G]; fun_prop
  have hG0 : G 0 = swapBlockLim δ := by simp [G, swapBlockLim]
  have hEq : (fun s : ℝ ↦ swapBlockLower δ s) = fun s ↦ G (stripW * (1 + δ) / s) :=
    funext fun s ↦ swapBlockLower_eq δ s
  have hr : Tendsto (fun s : ℝ ↦ stripW * (1 + δ) / s) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [hEq, ← hG0]
  exact hG_cont.continuousAt.tendsto.comp hr

/-- Limiting upper bound on `tspBeta` as a function of tolerance `δ ∈ (0, 1 / 2)`. -/
private noncomputable def upperLim (δ : ℝ) : ℝ :=
  ((1 + δ) ^ 2 / (1 - δ) ^ 2) * stripMeanExp - (1 / 3) * swapBlockLim δ +
    (δ / 3) * |swapBlockLim δ|

/-- Helper: asymptotic strip parameter bounds for `m n = ⌈√n / stripW⌉₊`, `s n = m n * stripW`,
`μ n = n / m n`. -/
private theorem stripParam_bounds {n : ℕ} (hn : 4 ≤ n) :
    let m : ℕ := Nat.ceil (Real.sqrt (n : ℝ) / stripW)
    let s : ℝ := (m : ℝ) * stripW
    let μ : ℝ := (n : ℝ) / (m : ℝ)
    Real.sqrt (n : ℝ) ≤ s ∧ s < Real.sqrt (n : ℝ) + stripW ∧
      μ ≤ s * stripW ∧ s * stripW - μ ≤ 3 * stripW ^ 2 := by
  intro m s μ
  have hw := stripW_pos
  have hn1 : 1 ≤ n := by omega
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
  have hm_ge : Real.sqrt (n : ℝ) / stripW ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < Real.sqrt (n : ℝ) / stripW + 1 := Nat.ceil_lt_add_one (by positivity)
  have hs_ge : Real.sqrt (n : ℝ) ≤ s := (div_le_iff₀ hw).mp hm_ge
  have hs_lt : s < Real.sqrt (n : ℝ) + stripW := by
    have h1 := mul_lt_mul_of_pos_right hm_lt hw
    rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h1
    exact h1
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (div_pos hsq_pos hw) hm_ge
  have h1 : (n : ℝ) ≤ s ^ 2 := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  refine ⟨hs_ge, hs_lt, ?_, ?_⟩
  · dsimp only [μ]
    rw [div_le_iff₀ hm_pos]
    have hmul : s * stripW * (m : ℝ) = s ^ 2 := by dsimp only [s]; ring
    linarith
  · dsimp only [μ]
    have hdiff : s * stripW - (n : ℝ) / (m : ℝ) = (s ^ 2 - (n : ℝ)) / (m : ℝ) := by
      dsimp only [s]; field_simp [hm_pos.ne']
    rw [hdiff, div_le_iff₀ hm_pos]
    have hs2 : s ^ 2 - (n : ℝ) ≤ stripW * (2 * Real.sqrt (n : ℝ) + stripW) := by
      have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
      nlinarith
    have h2_le_sq : 2 ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hn
    have hw_le_sq : stripW ≤ Real.sqrt (n : ℝ) := by rw [stripW_eq]; linarith
    have hm_lb : Real.sqrt (n : ℝ) ≤ stripW * (m : ℝ) := by dsimp only [s] at hs_ge; linarith
    nlinarith [hw]

/-- Explicit finite-`n` upper-bound sequence converging to `upperLim δ`. -/
private noncomputable def upperSeqT (δ : ℝ) (n : ℕ) : ℝ :=
  let s : ℝ := (Nat.ceil (Real.sqrt (n : ℝ) / stripW) : ℝ) * stripW
  s * (((1 + δ) ^ 2 / (1 - δ) ^ 2) * stripMeanExp - (1 / 3) * swapBlockLower δ s +
      (δ / 3) * |swapBlockLower δ s|) +
    (2 / (stripW ^ 2 * (1 - δ)) + 2 + |swapBlockLower δ s| / stripW)

private noncomputable def upperSeqA (δ : ℝ) (n : ℕ) : ℝ :=
  let m : ℕ := Nat.ceil (Real.sqrt (n : ℝ) / stripW)
  let μ : ℝ := (n : ℝ) / (m : ℝ)
  ((m : ℝ) + μ + 1) / ((δ / 2) * μ) ^ 2 + 1 / ((δ / 2) * μ)

private theorem tendsto_upperSeq {δ : ℝ} (hδ0 : 0 < δ) :
    Tendsto (fun n : ℕ ↦
        (upperSeqT δ n + upperSeqA δ n * ((n : ℝ) / (Nat.ceil (Real.sqrt (n : ℝ) / stripW) : ℝ)) +
          3) / Real.sqrt (n : ℝ))
      atTop (𝓝 (upperLim δ)) := by
  have hw := stripW_pos
  let m : ℕ → ℕ := fun n ↦ Nat.ceil (Real.sqrt (n : ℝ) / stripW)
  let s : ℕ → ℝ := fun n ↦ (m n : ℝ) * stripW
  let μ : ℕ → ℝ := fun n ↦ (n : ℝ) / (m n : ℝ)
  have hm_ge : ∀ n : ℕ, Real.sqrt (n : ℝ) / stripW ≤ (m n : ℝ) := fun n ↦ Nat.le_ceil _
  have hm_lt : ∀ n : ℕ, (m n : ℝ) < Real.sqrt (n : ℝ) / stripW + 1 := fun n ↦
    Nat.ceil_lt_add_one (by positivity)
  have hs_ge : ∀ n : ℕ, Real.sqrt (n : ℝ) ≤ s n := fun n ↦ (div_le_iff₀ hw).mp (hm_ge n)
  have hs_lt : ∀ n : ℕ, s n < Real.sqrt (n : ℝ) + stripW := fun n ↦ by
    have h1 := mul_lt_mul_of_pos_right (hm_lt n) hw
    rw [add_mul, div_mul_cancel₀ _ hw.ne', one_mul] at h1
    exact h1
  have hsqrt_atTop : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil ((max b 0) ^ 2), fun n hn ↦ by
      have h1 : (max b 0) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (le_max_right b 0)] at h2
      exact (le_max_left b 0).trans h2⟩
  have hs_atTop : Tendsto s atTop atTop := tendsto_atTop_mono hs_ge hsqrt_atTop
  have hs_div_sqrt : Tendsto (fun n : ℕ ↦ s n / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
    have hhi : Tendsto (fun n : ℕ ↦ 1 + stripW / Real.sqrt (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      exact (one_le_div hsq_pos).mpr (hs_ge n)
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      rw [show 1 + stripW / Real.sqrt (n : ℝ) = (Real.sqrt (n : ℝ) + stripW) / Real.sqrt (n : ℝ) by
        field_simp [hsq_pos.ne']]
      exact div_le_div_of_nonneg_right (le_of_lt (hs_lt n)) (le_of_lt hsq_pos)
  have hL_lim : Tendsto (fun n : ℕ ↦ swapBlockLower δ (s n)) atTop (𝓝 (swapBlockLim δ)) :=
    (tendsto_swapBlockLower δ).comp hs_atTop
  have hcoeff_lim : Tendsto (fun n : ℕ ↦
        ((1 + δ) ^ 2 / (1 - δ) ^ 2) * stripMeanExp - (1 / 3) * swapBlockLower δ (s n) +
          (δ / 3) * |swapBlockLower δ (s n)|) atTop (𝓝 (upperLim δ)) := by
    unfold upperLim
    exact (tendsto_const_nhds.sub (hL_lim.const_mul _)).add
      ((continuous_abs.continuousAt.tendsto.comp hL_lim).const_mul _)
  have hT_div : Tendsto (fun n : ℕ ↦ upperSeqT δ n / Real.sqrt (n : ℝ)) atTop (𝓝 (upperLim δ)) := by
    have hEq : (fun n : ℕ ↦ upperSeqT δ n / Real.sqrt (n : ℝ)) = fun n ↦
        (s n / Real.sqrt (n : ℝ)) *
          (((1 + δ) ^ 2 / (1 - δ) ^ 2) * stripMeanExp - (1 / 3) * swapBlockLower δ (s n) +
            (δ / 3) * |swapBlockLower δ (s n)|) +
        (2 / (stripW ^ 2 * (1 - δ)) + 2 + |swapBlockLower δ (s n)| / stripW) /
          Real.sqrt (n : ℝ) := funext fun n ↦ by dsimp only [upperSeqT, s, m]; ring
    rw [hEq]
    have h1 := hs_div_sqrt.mul hcoeff_lim
    have h2_num : Tendsto (fun n : ℕ ↦
          2 / (stripW ^ 2 * (1 - δ)) + 2 + |swapBlockLower δ (s n)| / stripW) atTop
        (𝓝 (2 / (stripW ^ 2 * (1 - δ)) + 2 + |swapBlockLim δ| / stripW)) :=
      tendsto_const_nhds.add ((continuous_abs.continuousAt.tendsto.comp hL_lim).div_const _)
    have h2 := h2_num.div_atTop hsqrt_atTop
    simpa using h1.add h2
  have hAμ_div : Tendsto (fun n : ℕ ↦ (upperSeqA δ n * μ n + 3) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
    have hμ_ge : ∀ᶠ n : ℕ in atTop, Real.sqrt (n : ℝ) * (stripW / 2) ≤ μ n := by
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ((6 * stripW) ^ 2) + 4)] with n hn
      have hn4 : 4 ≤ n := by omega
      have hsq6 : 6 * stripW ≤ Real.sqrt (n : ℝ) := by
        have h1 : (6 * stripW) ^ 2 ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((6 * stripW) ^ 2) ≤ n))
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity)] at h2
      have hmb := (stripParam_bounds hn4).2.2.2
      have hs1 := hs_ge n
      nlinarith [hw]
    have hbound : ∀ᶠ n : ℕ in atTop,
        0 ≤ (upperSeqA δ n * μ n + 3) / Real.sqrt (n : ℝ) ∧
        (upperSeqA δ n * μ n + 3) / Real.sqrt (n : ℝ) ≤
          (((4 / stripW ^ 2 + 2) / (δ / 2) ^ 2 + 1 / (δ / 2)) + 3) / Real.sqrt (n : ℝ) := by
      filter_upwards [hμ_ge, Filter.eventually_ge_atTop 4] with n hμ_lo hn4
      have hn1 : 1 ≤ n := by omega
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
      have hsq_ge2 : 2 ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]; exact_mod_cast hn4
      have hμ_pos : 0 < μ n := lt_of_lt_of_le (by positivity) hμ_lo
      have hm_pos : (0 : ℝ) < (m n : ℝ) := lt_of_lt_of_le (by positivity) (hm_ge n)
      have hA_nn : 0 ≤ upperSeqA δ n := by dsimp only [upperSeqA]; positivity
      refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (le_of_lt hsq_pos)⟩
      have hAμ : upperSeqA δ n * μ n =
          ((m n : ℝ) / μ n + 1 + 1 / μ n) / (δ / 2) ^ 2 + 1 / (δ / 2) := by
        dsimp only [upperSeqA, μ, m]; field_simp [hμ_pos.ne', hδ0.ne']
      rw [hAμ]
      have hm_div_μ : (m n : ℝ) / μ n ≤ 4 / stripW ^ 2 := by
        rw [div_le_div_iff₀ hμ_pos (sq_pos_of_pos hw)]
        have hm_up : (m n : ℝ) ≤ Real.sqrt (n : ℝ) / stripW + 1 := le_of_lt (hm_lt n)
        have h1_le : 1 ≤ Real.sqrt (n : ℝ) / stripW := by
          rw [one_le_div hw, stripW_eq]; linarith
        have hm_2 : (m n : ℝ) ≤ 2 * (Real.sqrt (n : ℝ) / stripW) := by linarith
        have hmul : (m n : ℝ) * stripW ^ 2 ≤ 2 * Real.sqrt (n : ℝ) * stripW := by
          have := mul_le_mul_of_nonneg_right hm_2 (sq_nonneg stripW)
          have hr : 2 * (Real.sqrt (n : ℝ) / stripW) * stripW ^ 2 =
              2 * Real.sqrt (n : ℝ) * stripW := by field_simp [hw.ne']
          linarith
        linarith
      have h1_div_μ : 1 / μ n ≤ 1 := by
        rw [div_le_one hμ_pos, stripW_eq] at *
        nlinarith
      have hnum_le : ((m n : ℝ) / μ n + 1 + 1 / μ n) / (δ / 2) ^ 2 ≤
          (4 / stripW ^ 2 + 2) / (δ / 2) ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop hsqrt_atTop)
      (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
  have hEq : (fun n : ℕ ↦ (upperSeqT δ n + upperSeqA δ n * μ n + 3) / Real.sqrt (n : ℝ)) =
      fun n ↦ upperSeqT δ n / Real.sqrt (n : ℝ) + (upperSeqA δ n * μ n + 3) / Real.sqrt (n : ℝ) :=
    funext fun n ↦ by ring
  change Tendsto (fun n : ℕ ↦ (upperSeqT δ n + upperSeqA δ n * μ n + 3) / Real.sqrt (n : ℝ))
    atTop (𝓝 (upperLim δ))
  rw [hEq]
  simpa using hT_div.add hAμ_div

private theorem stripExp_typical_mul_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    {n : ℕ} (hn4 : 4 ≤ n)
    (hδ_s : 10 * stripW ^ 2 ≤ δ * ((Nat.ceil (Real.sqrt (n : ℝ) / stripW) : ℝ) * stripW * stripW))
    (hδ_s1 : 10 ≤ δ * ((Nat.ceil (Real.sqrt (n : ℝ) / stripW) : ℝ) * stripW * stripW))
    (hsq4 : 4 ≤ Real.sqrt (n : ℝ))
    {r : ℕ} (hr : |(r : ℝ) - (n : ℝ) / (Nat.ceil (Real.sqrt (n : ℝ) / stripW) : ℝ)| ≤
      (δ / 2) * ((n : ℝ) / (Nat.ceil (Real.sqrt (n : ℝ) / stripW) : ℝ))) :
    (Nat.ceil (Real.sqrt (n : ℝ) / stripW) : ℝ) *
        stripExp (Nat.ceil (Real.sqrt (n : ℝ) / stripW)) r ≤ upperSeqT δ n := by
  have hw := stripW_pos
  have hα : 0 < 1 - δ := by linarith
  have hstripMean_nn : 0 ≤ stripMeanExp := by
    rw [stripMeanExp_eq]
    refine setIntegral_nonneg measurableSet_Ioo fun y hy ↦ mul_nonneg ?_ ?_
    · have : 0 ≤ stripW - y := by linarith [hy.2]
      positivity
    · exact setIntegral_nonneg measurableSet_Ioi fun x _ ↦ by positivity
  let m : ℕ := Nat.ceil (Real.sqrt (n : ℝ) / stripW)
  let s : ℝ := (m : ℝ) * stripW
  let μ : ℝ := (n : ℝ) / (m : ℝ)
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := by linarith
  obtain ⟨hs_ge_sq, _, hμ_le, hμ_diff⟩ := stripParam_bounds hn4
  have hs4 : 4 ≤ s := le_trans hsq4 hs_ge_sq
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have h : Real.sqrt (n : ℝ) / stripW ≤ (m : ℝ) := Nat.le_ceil _
    rw [h0, Nat.cast_zero] at h
    have : 0 < Real.sqrt (n : ℝ) / stripW := div_pos hsq_pos hw
    linarith)
  have hr_lo : s * stripW * (1 - δ) + 1 ≤ (r : ℝ) := by
    have h1 : μ - (δ / 2) * μ ≤ (r : ℝ) := by linarith [(abs_le.mp hr).1]
    nlinarith [hμ_diff, hδ_s, hδ_s1]
  have hr_hi : (r : ℝ) ≤ s * stripW * (1 + δ) := by
    have h1 : (r : ℝ) ≤ μ + (δ / 2) * μ := by linarith [(abs_le.mp hr).2]
    nlinarith [hμ_le, hδ_s]
  have hr4 : 4 ≤ r := by
    have h4 : (4 : ℝ) ≤ (r : ℝ) := by
      have hs_w : 7 ≤ s * stripW := by rw [stripW_eq]; linarith
      nlinarith
    exact_mod_cast h4
  have htyp := stripExp_typical_upper_bound hm1 hδ0 (by linarith : δ < 1) hs4 hr4 hr_lo hr_hi
  have hm_eq : (m : ℝ) = s / stripW := by dsimp only [s]; field_simp [hw.ne']
  have hmul : (m : ℝ) * stripExp m r = (1 / stripW) * (s * stripExp m r) := by
    rw [hm_eq]; ring
  change (m : ℝ) * stripExp m r ≤ upperSeqT δ n
  rw [hmul]
  have hterm1 : 2 * s / ((r : ℝ) + 1) ≤ 2 / (stripW * (1 - δ)) := by
    rw [div_le_div_iff₀ (by positivity) (mul_pos hw hα)]
    nlinarith [hr_lo, hs4]
  have hterm2 : ((r - 1 : ℕ) : ℝ) * (((1 + δ) / (1 - δ) ^ 2) * stripMeanExp) ≤
      s * stripW * (((1 + δ) ^ 2 / (1 - δ) ^ 2) * stripMeanExp) := by
    have hr1_le : ((r - 1 : ℕ) : ℝ) ≤ s * stripW * (1 + δ) := by
      have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
      linarith
    have hfac : s * stripW * (((1 + δ) ^ 2 / (1 - δ) ^ 2) * stripMeanExp) =
        (s * stripW * (1 + δ)) * (((1 + δ) / (1 - δ) ^ 2) * stripMeanExp) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_right hr1_le (by positivity)
  have hterm3 : -(((r - 1) / 3 : ℕ) : ℝ) * swapBlockLower δ s ≤
      -(s * stripW / 3) * swapBlockLower δ s +
        (δ * (s * stripW / 3) + 1) * |swapBlockLower δ s| := by
    have hq_le : (((r - 1) / 3 : ℕ) : ℝ) ≤ ((r : ℝ) - 1) / 3 := by
      have h1 : (3 : ℕ) * ((r - 1) / 3) ≤ r - 1 := Nat.mul_div_le (r - 1) 3
      have h2 : (3 : ℝ) * (((r - 1) / 3 : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
      linarith
    have hq_ge : ((r : ℝ) - 3) / 3 ≤ (((r - 1) / 3 : ℕ) : ℝ) := by
      have h1 : r - 1 ≤ 3 * ((r - 1) / 3) + 2 := by omega
      have h2 : ((r - 1 : ℕ) : ℝ) ≤ (3 : ℝ) * (((r - 1) / 3 : ℕ) : ℝ) + 2 := by
        exact_mod_cast h1
      have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
      linarith
    have habs_q : |(((r - 1) / 3 : ℕ) : ℝ) - s * stripW / 3| ≤
        δ * (s * stripW / 3) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h1 : -((((r - 1) / 3 : ℕ) : ℝ) - s * stripW / 3) * swapBlockLower δ s ≤
        |(((r - 1) / 3 : ℕ) : ℝ) - s * stripW / 3| * |swapBlockLower δ s| := by
      have := neg_le_abs
        (((((r - 1) / 3 : ℕ) : ℝ) - s * stripW / 3) * swapBlockLower δ s)
      rw [abs_mul] at this; linarith
    have h2 : |(((r - 1) / 3 : ℕ) : ℝ) - s * stripW / 3| * |swapBlockLower δ s| ≤
        (δ * (s * stripW / 3) + 1) * |swapBlockLower δ s| :=
      mul_le_mul_of_nonneg_right habs_q (abs_nonneg _)
    linarith
  have hdiv_w : (1 / stripW) * (2 / (stripW * (1 - δ)) + 2 * stripW +
        s * stripW * (((1 + δ) ^ 2 / (1 - δ) ^ 2) * stripMeanExp) -
        (s * stripW / 3) * swapBlockLower δ s +
        (δ * (s * stripW / 3) + 1) * |swapBlockLower δ s|) = upperSeqT δ n := by
    dsimp only [upperSeqT, s, m]; field_simp [hw.ne', hα.ne']; ring
  have hsum_ineq : s * stripExp m r ≤
      2 / (stripW * (1 - δ)) + 2 * stripW +
        s * stripW * (((1 + δ) ^ 2 / (1 - δ) ^ 2) * stripMeanExp) -
        (s * stripW / 3) * swapBlockLower δ s +
        (δ * (s * stripW / 3) + 1) * |swapBlockLower δ s| := by
    linarith only [htyp, hterm1, hterm2, hterm3]
  calc (1 / stripW) * (s * stripExp m r)
      ≤ (1 / stripW) * (2 / (stripW * (1 - δ)) + 2 * stripW +
          s * stripW * (((1 + δ) ^ 2 / (1 - δ) ^ 2) * stripMeanExp) -
          (s * stripW / 3) * swapBlockLower δ s +
          (δ * (s * stripW / 3) + 1) * |swapBlockLower δ s|) :=
        mul_le_mul_of_nonneg_left hsum_ineq (by positivity)
    _ = upperSeqT δ n := hdiv_w

private theorem tspBeta_le_upperLim {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    tspBeta ≤ upperLim δ := by
  have hw := stripW_pos
  let m : ℕ → ℕ := fun n ↦ Nat.ceil (Real.sqrt (n : ℝ) / stripW)
  let s : ℕ → ℝ := fun n ↦ (m n : ℝ) * stripW
  let μ : ℕ → ℝ := fun n ↦ (n : ℝ) / (m n : ℝ)
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      tspMean n / Real.sqrt (n : ℝ) ≤
        (upperSeqT δ n + upperSeqA δ n * μ n + 3) / Real.sqrt (n : ℝ) := by
    let C₀ : ℝ := max 4 (max (10 / (δ * stripW)) (10 * stripW / δ))
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (C₀ ^ 2) + 4)] with n hn
    have hn4 : 4 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    have hsq_ge_C0 : C₀ ≤ Real.sqrt (n : ℝ) := by
      have hC0_nn : 0 ≤ C₀ := le_trans (by norm_num) (le_max_left _ _)
      have h1 : C₀ ^ 2 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (C₀ ^ 2) ≤ n))
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq hC0_nn] at h2
    have hsq4 : 4 ≤ Real.sqrt (n : ℝ) := le_trans (le_max_left _ _) hsq_ge_C0
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := by linarith
    obtain ⟨hs_ge_sq, _, _, hμ_diff⟩ := stripParam_bounds hn4
    have hm1 : 1 ≤ m n := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have h : Real.sqrt (n : ℝ) / stripW ≤ (m n : ℝ) := Nat.le_ceil _
      rw [h0, Nat.cast_zero] at h
      have : 0 < Real.sqrt (n : ℝ) / stripW := div_pos hsq_pos hw
      linarith)
    have hm_pos : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr hm1
    have hμ_pos : 0 < μ n := div_pos (Nat.cast_pos.mpr hn1) hm_pos
    have hδ_sw : 10 ≤ δ * stripW * Real.sqrt (n : ℝ) := by
      have h1 : 10 / (δ * stripW) ≤ Real.sqrt (n : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsq_ge_C0
      have := (div_le_iff₀ (mul_pos hδ0 hw)).mp h1
      linarith
    have hδ_w2 : 10 * stripW ^ 2 ≤ δ * stripW * Real.sqrt (n : ℝ) := by
      have h1 : 10 * stripW / δ ≤ Real.sqrt (n : ℝ) :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hsq_ge_C0
      have h2 : 10 * stripW ≤ δ * Real.sqrt (n : ℝ) := by
        have := (div_le_iff₀ hδ0).mp h1; linarith
      nlinarith [hw]
    have hδ_s : 10 * stripW ^ 2 ≤ δ * (s n * stripW) := by nlinarith [hw]
    have hδ_s1 : 10 ≤ δ * (s n * stripW) := by nlinarith [hw]
    have htypical : ∀ r : ℕ, |(r : ℝ) - μ n| ≤ (δ / 2) * μ n →
        (m n : ℝ) * stripExp (m n) r ≤ upperSeqT δ n := fun r hr ↦
      stripExp_typical_mul_le hδ0 hδ1 hn4 hδ_s hδ_s1 hsq4 hr
    have hT_nn : 0 ≤ upperSeqT δ n := by
      let r0 : ℕ := Nat.floor (μ n)
      have hr0 : |(r0 : ℝ) - μ n| ≤ (δ / 2) * μ n := by
        have h1 : (r0 : ℝ) ≤ μ n := Nat.floor_le (le_of_lt hμ_pos)
        have h2 : μ n < (r0 : ℝ) + 1 := Nat.lt_floor_add_one (μ n)
        have h3 : 1 ≤ (δ / 2) * μ n := by nlinarith [hμ_diff, hδ_s, hδ_s1]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact le_trans (mul_nonneg (Nat.cast_nonneg _) (stripExp_bounds hm1 r0).1) (htypical r0 hr0)
    have hA_nn : 0 ≤ upperSeqA δ n := by dsimp only [upperSeqA]; positivity
    have hpt_all : ∀ r : ℕ,
        (m n : ℝ) * stripExp (m n) r ≤ upperSeqT δ n + upperSeqA δ n * ((r : ℝ) - μ n) ^ 2 := by
      intro r
      by_cases hr : |(r : ℝ) - μ n| ≤ (δ / 2) * μ n
      · linarith only [htypical r hr, mul_nonneg hA_nn (sq_nonneg ((r : ℝ) - μ n))]
      · push Not at hr
        have hbd := (stripExp_bounds hm1 r).2
        have hmul_bd : (m n : ℝ) * stripExp (m n) r ≤ ((m n : ℝ) + μ n + 1) + |(r : ℝ) - μ n| := by
          have h1 : (m n : ℝ) * (1 + ((r : ℝ) + 1) / (m n : ℝ)) = (m n : ℝ) + (r : ℝ) + 1 := by
            field_simp [hm_pos.ne']; ring
          have h2 : (m n : ℝ) * stripExp (m n) r ≤ (m n : ℝ) + (r : ℝ) + 1 := by
            rw [← h1]; exact mul_le_mul_of_nonneg_left hbd (le_of_lt hm_pos)
          linarith only [h2, le_abs_self ((r : ℝ) - μ n)]
        have hc_pos : 0 < (δ / 2) * μ n := by positivity
        have h1_le : 1 ≤ ((r : ℝ) - μ n) ^ 2 / ((δ / 2) * μ n) ^ 2 := by
          rw [one_le_div (pow_pos hc_pos 2), ← sq_abs ((r : ℝ) - μ n)]
          exact sq_le_sq' (by linarith [abs_nonneg ((r : ℝ) - μ n)]) (le_of_lt hr)
        have habs_le : |(r : ℝ) - μ n| ≤ ((r : ℝ) - μ n) ^ 2 / ((δ / 2) * μ n) := by
          rw [le_div_iff₀ hc_pos, ← sq_abs ((r : ℝ) - μ n), sq]
          exact mul_le_mul_of_nonneg_left (le_of_lt hr) (abs_nonneg _)
        have hA_bd : ((m n : ℝ) + μ n + 1) + |(r : ℝ) - μ n| ≤
            upperSeqA δ n * ((r : ℝ) - μ n) ^ 2 := by
          have h1 : ((m n : ℝ) + μ n + 1) * 1 ≤
              ((m n : ℝ) + μ n + 1) * (((r : ℝ) - μ n) ^ 2 / ((δ / 2) * μ n) ^ 2) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
          dsimp only [upperSeqA, μ, m]
          have heq1 : ((m n : ℝ) + μ n + 1) / ((δ / 2) * μ n) ^ 2 * ((r : ℝ) - μ n) ^ 2 =
              ((m n : ℝ) + μ n + 1) * (((r : ℝ) - μ n) ^ 2 / ((δ / 2) * μ n) ^ 2) := by ring
          have heq2 : 1 / ((δ / 2) * μ n) * ((r : ℝ) - μ n) ^ 2 =
              ((r : ℝ) - μ n) ^ 2 / ((δ / 2) * μ n) := by ring
          dsimp only [μ, m] at h1 habs_le heq1 heq2
          linarith only [h1, habs_le, heq1, heq2]
        linarith only [hT_nn, hmul_bd, hA_bd]
    have hprob_nn : ∀ r : ℕ, 0 ≤ binomStripProb (m n) n r := fun r ↦ by
      dsimp only [binomStripProb]
      have h1m : 0 ≤ 1 - 1 / (m n : ℝ) :=
        sub_nonneg.mpr ((div_le_one hm_pos).mpr (by exact_mod_cast hm1))
      positivity
    have hmom := binom_moments (1 / (m n : ℝ)) n
    have hnp_eq : (n : ℝ) * (1 / (m n : ℝ)) = μ n := by dsimp only [μ]; ring
    have hvar_le : ∑ r ∈ Finset.range (n + 1),
          binomStripProb (m n) n r * ((r : ℝ) - μ n) ^ 2 ≤ μ n := by
      have hvar_eq : ∑ r ∈ Finset.range (n + 1),
            binomStripProb (m n) n r * ((r : ℝ) - μ n) ^ 2 =
          μ n * (1 - 1 / (m n : ℝ)) := by
        rw [← hnp_eq]; exact hmom.2.2
      rw [hvar_eq]
      nlinarith [div_pos zero_lt_one hm_pos]
    have havg_le : (m n : ℝ) * binomStripAvg (m n) n (stripExp (m n)) ≤
        upperSeqT δ n + upperSeqA δ n * μ n := by
      dsimp only [binomStripAvg]
      rw [Finset.mul_sum]
      have h1 :
          ∑ r ∈ Finset.range (n + 1), (m n : ℝ) * (binomStripProb (m n) n r * stripExp (m n) r) =
          ∑ r ∈ Finset.range (n + 1), binomStripProb (m n) n r * ((m n : ℝ) * stripExp (m n) r) :=
        Finset.sum_congr rfl fun r _ ↦ by ring
      have h2 :
          ∑ r ∈ Finset.range (n + 1), binomStripProb (m n) n r * ((m n : ℝ) * stripExp (m n) r) ≤
          ∑ r ∈ Finset.range (n + 1),
            binomStripProb (m n) n r * (upperSeqT δ n + upperSeqA δ n * ((r : ℝ) - μ n) ^ 2) :=
        Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hpt_all r) (hprob_nn r)
      have h3 : ∑ r ∈ Finset.range (n + 1),
            binomStripProb (m n) n r * (upperSeqT δ n + upperSeqA δ n * ((r : ℝ) - μ n) ^ 2) =
          upperSeqT δ n * (∑ r ∈ Finset.range (n + 1), binomStripProb (m n) n r) +
            upperSeqA δ n * (∑ r ∈ Finset.range (n + 1),
              binomStripProb (m n) n r * ((r : ℝ) - μ n) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have h4 : ∑ r ∈ Finset.range (n + 1), binomStripProb (m n) n r = 1 := hmom.1
      rw [h4, mul_one] at h3
      have h5 : upperSeqA δ n * ∑ r ∈ Finset.range (n + 1),
            binomStripProb (m n) n r * ((r : ℝ) - μ n) ^ 2 ≤ upperSeqA δ n * μ n :=
        mul_le_mul_of_nonneg_left hvar_le hA_nn
      linarith only [h1, h2, h3, h5]
    have hmean_le : tspMean n ≤ upperSeqT δ n + upperSeqA δ n * μ n + 3 :=
      (tspMean_le_stripAvg hm1 n).trans (by linarith only [havg_le])
    exact div_le_div_of_nonneg_right hmean_le (le_of_lt hsq_pos)
  exact le_of_tendsto_of_tendsto tendsto_tspMean_div_sqrt (tendsto_upperSeq hδ0) hle_ev

/-- Strict upper bound `tspBeta < betaUpper` (`β < 0.92117`). -/
theorem tspBeta_lt_betaUpper : tspBeta < betaUpper := by
  have hcont : ContinuousAt upperLim 0 := by
    have hcont_lim : ContinuousAt swapBlockLim 0 := by
      unfold swapBlockLim
      have hne : stripW * (1 - (0 : ℝ)) ≠ 0 := by simp [stripW_pos.ne']
      fun_prop (disch := assumption)
    unfold upperLim
    have hne : (1 - (0 : ℝ)) ^ 2 ≠ 0 := by norm_num
    exact (((continuousAt_id.const_add 1).pow 2).div
      (((continuousAt_const.sub continuousAt_id).pow 2)) hne).mul continuousAt_const
      |>.sub (continuousAt_const.mul hcont_lim)
      |>.add ((continuousAt_id.div_const 3).mul (continuous_abs.continuousAt.comp hcont_lim))
  have h0 : upperLim 0 = stripMeanExp - swapSavingExp := by
    unfold upperLim
    rw [swapBlockLim_zero]
    ring
  have hlt : upperLim 0 < betaUpper := by rw [h0]; exact stripMeanExp_sub_swapSavingExp_lt_betaUpper
  have hev : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), upperLim δ < betaUpper :=
    hcont.tendsto.eventually (gt_mem_nhds hlt)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp hev
  let δ : ℝ := min (1 / 4) (r / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_lt : upperLim δ < betaUpper := by
    apply hr_ball
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  exact lt_of_le_of_lt (tspBeta_le_upperLim hδ0 hδ1) hδ_lt

/-- Lemma 4 (`lem:TSP`, `main.tex` lines 247–254): Beardwood–Halton–Hammersley strong law of large
numbers for 2D Euclidean TSP on any bounded measurable positive-measure support `S ⊆ ℝ²`, together
with the strict universal bounds `betaLower < tspBeta < betaUpper` (`0.62866 < β < 0.92117`). -/
theorem lemma_TSP {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Plane} {S : Set Plane} (hS_meas : MeasurableSet S)
    (hS_bdd : Bornology.IsBounded S) (hS_pos : 0 < volume S) (hX : IsUniformIID P X S) :
    (∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ tspCost (sampleFinset X n ω) / Real.sqrt (volume.real S * (n : ℝ)))
        atTop (𝓝 tspBeta)) ∧
    betaLower < tspBeta ∧ tspBeta < betaUpper :=
  ⟨beardwood_halton_hammersley hS_meas hS_bdd hS_pos hX,
    betaLower_lt_tspBeta, tspBeta_lt_betaUpper⟩

end StripConditioningAndBetaUpper

end Papers.arxiv_2109_06958
