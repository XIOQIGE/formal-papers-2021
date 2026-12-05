module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamol Pender, Sergio Palomo, "Overlap Times
   in the Infinite Server Queue", arXiv:2104.14437v1, https://arxiv.org/abs/2104.14437v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic
public import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
public import TauCeti.Probability.PointProcess.Poisson.Basic

import PaperLib.Probability.StochasticGeometry.CampbellMecke.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Measure.IntegerValued.Enumeration.Basic
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Measurability
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.HasLaw
import TauCeti.Probability.PointProcess.Poisson.Construction

/-!
# Marked Point-Process Disintegration, Intensity Evaluations, and Canonical Realizations

This module provides measurability, conditional Poisson disintegration, product-intensity
evaluation, finite point-configuration ordering, and canonical probability-space realization
results for marked Poisson arrival processes and renewal-service sequences in infinite-server
queues (`arXiv:2104.14437`).

## Main declarations

- `Papers.arxiv_2104_14437.measurable_natFloor_eval`,
  `Papers.arxiv_2104_14437.aemeasurable_natFloor_Ioc_add_posPart`,
  `Papers.arxiv_2104_14437.aemeasurable_natFloor_Ioc_sub_posPart`: measurability and
  almost-everywhere measurability of natural-valued point-process counts over random service-time
  windows.
- `Papers.arxiv_2104_14437.hasLaw_sum_disjoint_count_with_tag`,
  `Papers.arxiv_2104_14437.hasLaw_single_count_with_tag`,
  `Papers.arxiv_2104_14437.measureReal_sum_disjoint_count_with_tag_eq`,
  `Papers.arxiv_2104_14437.integral_sum_disjoint_count_with_tag`,
  `Papers.arxiv_2104_14437.variance_sum_disjoint_count_with_tag`,
  `Papers.arxiv_2104_14437.measureReal_single_count_with_tag_eq`,
  `Papers.arxiv_2104_14437.integral_single_count_with_tag`,
  `Papers.arxiv_2104_14437.variance_single_count_with_tag`: product-measure Poisson
  disintegration into `mixedPoissonMeasure` together with exact probability mass, expectation,
  and variance formulas.
- `Papers.arxiv_2104_14437.prod_withDensity_Ioc_prod`,
  `Papers.arxiv_2104_14437.prod_withDensity_Ioc_prod_lt_top`,
  `Papers.arxiv_2104_14437.prod_withDensity_queue_set`,
  `Papers.arxiv_2104_14437.prod_withDensity_queue_set_lt_top`,
  `Papers.arxiv_2104_14437.prod_withDensity_residual_queue_set`,
  `Papers.arxiv_2104_14437.prod_withDensity_residual_queue_set_lt_top`: product-intensity
  evaluations for time-mark rectangles, active infinite-server queue sets, and residual overlap
  regions.
- `Papers.arxiv_2104_14437.exists_ordered_points_of_finite_integer`,
  `Papers.arxiv_2104_14437.exists_marked_poisson_process_with_tag`,
  `Papers.arxiv_2104_14437.exists_iid_renewal_and_service_process`: time-ordered finite Dirac
  decompositions and canonical probability-space realizations for marked Poisson processes and
  independent renewal/service sequences.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{Stoc:Model}`): `exists_iid_renewal_and_service_process`.
  - Section 3 (`\label{Sec:Overlaps}`): `measurable_natFloor_eval`,
    `aemeasurable_natFloor_Ioc_add_posPart`, `hasLaw_sum_disjoint_count_with_tag`,
    `hasLaw_single_count_with_tag`, `measureReal_sum_disjoint_count_with_tag_eq`,
    `integral_sum_disjoint_count_with_tag`, `variance_sum_disjoint_count_with_tag`,
    `measureReal_single_count_with_tag_eq`, `integral_single_count_with_tag`,
    `variance_single_count_with_tag`, `prod_withDensity_Ioc_prod`,
    `prod_withDensity_queue_set`, `exists_ordered_points_of_finite_integer`,
    `exists_marked_poisson_process_with_tag`.
  - Section 4 (Residual Overlap Time): `aemeasurable_natFloor_Ioc_sub_posPart`,
    `prod_withDensity_residual_queue_set`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2104_14437

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Measurability and A.E. Finiteness of Marked Point-Process Counts -/

/-- Evaluating a point measure on a measurable space-mark set and flooring its `ℝ≥0` mass to `ℕ`
is Giry-measurable. -/
theorem measurable_natFloor_eval {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) :
    Measurable (fun μ : Measure (ℝ × ℝ) ↦ ⌊(μ B).toNNReal⌋₊) :=
  (Measure.measurable_coe hB).ennreal_toNNReal.nat_floor

private def windowProxy (t : ℝ) (φ : ℝ → ℝ) (B_mark : Set ℝ)
    (n : ℕ) (q : ℝ × Measure (ℝ × ℝ)) : ℝ≥0∞ :=
  {p : ℝ × Measure (ℝ × ℝ) | p.2 (Ioc t (t + (n : ℝ)) ×ˢ univ) < ∞}.indicator
    (fun p ↦ ∫⁻ x in Ioc t (t + (n : ℝ)) ×ˢ univ,
      {r : ℝ × (ℝ × ℝ) | r.2 ∈ Ioc t (t + max (φ r.1) 0) ×ˢ B_mark}.indicator 1 (p.1, x) ∂p.2)
    q

private lemma measurable_windowProxy (t : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {B_mark : Set ℝ} (hB : MeasurableSet B_mark) (n : ℕ) :
    Measurable (windowProxy t φ B_mark n) := by
  let S : Set (ℝ × (ℝ × ℝ)) :=
    {r : ℝ × (ℝ × ℝ) | r.2 ∈ Ioc t (t + max (φ r.1) 0) ×ˢ B_mark}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {r : ℝ × (ℝ × ℝ) | t < r.2.1} :=
      measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
    have h2 : MeasurableSet {r : ℝ × (ℝ × ℝ) | r.2.1 ≤ t + max (φ r.1) 0} :=
      measurableSet_le (measurable_fst.comp measurable_snd)
        (measurable_const.add ((hφ.comp measurable_fst).max measurable_const))
    have h3 : MeasurableSet ((fun r : ℝ × (ℝ × ℝ) ↦ r.2.2) ⁻¹' B_mark) :=
      hB.preimage (measurable_snd.comp measurable_snd)
    have heq : S = {r : ℝ × (ℝ × ℝ) | t < r.2.1} ∩
        {r : ℝ × (ℝ × ℝ) | r.2.1 ≤ t + max (φ r.1) 0} ∩
        ((fun r : ℝ × (ℝ × ℝ) ↦ r.2.2) ⁻¹' B_mark) := by
      ext ⟨s, u, v⟩; simp [S, and_assoc]
    rw [heq]; exact (h1.inter h2).inter h3
  have hg : Measurable fun q : ℝ × (ℝ × ℝ) × Measure (ℝ × ℝ) ↦
      S.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (q.1, q.2.1) :=
    (measurable_one.indicator hS).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact Measure.measurable_indicator_lt_top_setLIntegral_param
    (measurableSet_Ioc.prod MeasurableSet.univ) hg

private lemma iSup_windowProxy_eq (t : ℝ) (φ : ℝ → ℝ) {B_mark : Set ℝ}
    (hB : MeasurableSet B_mark) (s : ℝ) {μ : Measure (ℝ × ℝ)}
    (hfin : ∀ n : ℕ, μ (Ioc t (t + (n : ℝ)) ×ˢ univ) < ∞) :
    (⨆ n : ℕ, windowProxy t φ B_mark n (s, μ)) = μ (Ioc t (t + max (φ s) 0) ×ˢ B_mark) := by
  let A_s : Set (ℝ × ℝ) := Ioc t (t + max (φ s) 0) ×ˢ B_mark
  have hA_s : MeasurableSet A_s := measurableSet_Ioc.prod hB
  let S : Set (ℝ × (ℝ × ℝ)) := {r : ℝ × (ℝ × ℝ) | r.2 ∈ Ioc t (t + max (φ r.1) 0) ×ˢ B_mark}
  have hterm (n : ℕ) :
      windowProxy t φ B_mark n (s, μ) = μ (A_s ∩ (Ioc t (t + (n : ℝ)) ×ˢ univ)) := by
    have hmem : (s, μ) ∈ {q : ℝ × Measure (ℝ × ℝ) | q.2 (Ioc t (t + (n : ℝ)) ×ˢ univ) < ∞} :=
      hfin n
    dsimp [windowProxy]
    rw [indicator_of_mem hmem]
    have hsec : (fun x : ℝ × ℝ ↦ S.indicator (1 : ℝ × (ℝ × ℝ) → ℝ≥0∞) (s, x)) =
        A_s.indicator 1 := by
      ext x
      by_cases hx : x ∈ A_s
      · rw [indicator_of_mem hx, indicator_of_mem (show (s, x) ∈ S from hx)]; rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem (show (s, x) ∉ S from hx)]
    rw [hsec, lintegral_indicator_one hA_s, Measure.restrict_apply hA_s]
  rw [iSup_congr hterm]
  refine le_antisymm (iSup_le fun n ↦ measure_mono inter_subset_left) ?_
  have hsub : A_s ⊆ Ioc t (t + (⌈max (φ s) 0⌉₊ : ℝ)) ×ˢ univ := by
    rintro ⟨u, v⟩ ⟨⟨htu, hut⟩, _⟩
    exact ⟨⟨htu, hut.trans (add_le_add_right (Nat.le_ceil _) t)⟩, mem_univ v⟩
  calc μ A_s = μ (A_s ∩ (Ioc t (t + (⌈max (φ s) 0⌉₊ : ℝ)) ×ˢ univ)) := by
        rw [inter_eq_left.mpr hsub]
    _ ≤ ⨆ n : ℕ, μ (A_s ∩ (Ioc t (t + (n : ℝ)) ×ˢ univ)) :=
        le_iSup (fun n : ℕ ↦ μ (A_s ∩ (Ioc t (t + (n : ℝ)) ×ˢ univ))) ⌈max (φ s) 0⌉₊

private lemma measurable_iSup_windowProxy (t : ℝ) {φ : ℝ → ℝ} (hφ : Measurable φ)
    {B_mark : Set ℝ} (hB : MeasurableSet B_mark) :
    Measurable fun q : ℝ × Measure (ℝ × ℝ) ↦ ⌊(⨆ n : ℕ, windowProxy t φ B_mark n q).toNNReal⌋₊ :=
  (Measurable.iSup (measurable_windowProxy t hφ hB)).ennreal_toNNReal.nat_floor

private lemma aemeasurable_natFloor_Ioc_posPart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ} {B_mark : Set ℝ}
    (hN : AEMeasurable N P) (hS : AEMeasurable S_tag P) (hB : MeasurableSet B_mark)
    (t : ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hfin : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (Ioc t (t + n) ×ˢ univ) < ∞) :
    AEMeasurable (fun ω ↦ ⌊(N ω (Ioc t (t + max (φ (S_tag ω)) 0) ×ˢ B_mark)).toNNReal⌋₊) P := by
  have hm : AEMeasurable
      (fun ω ↦ ⌊(⨆ n : ℕ, windowProxy t φ B_mark n (S_tag ω, N ω)).toNNReal⌋₊) P :=
    (measurable_iSup_windowProxy t hφ hB).comp_aemeasurable (hS.prodMk hN)
  refine hm.congr (hfin.mono fun ω hω ↦ ?_)
  exact congrArg (fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊) (iSup_windowProxy_eq t φ hB (S_tag ω) hω)

/-- Almost-everywhere measurability of the natural-valued point count in `(t, t + S⁺] × B_mark`
when the point process is almost surely finite on bounded forward time intervals. -/
theorem aemeasurable_natFloor_Ioc_add_posPart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ} {B_mark : Set ℝ}
    (hN : AEMeasurable N P) (hS : AEMeasurable S_tag P) (hB : MeasurableSet B_mark) (t : ℝ)
    (hfin : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (Ioc t (t + n) ×ˢ univ) < ∞) :
    AEMeasurable (fun ω ↦ ⌊(N ω (Ioc t (t + max (S_tag ω) 0) ×ˢ B_mark)).toNNReal⌋₊) P := by
  simpa only [id_eq] using
    aemeasurable_natFloor_Ioc_posPart hN hS hB t id measurable_id hfin

/-- Almost-everywhere measurability of the natural-valued point count in
`(t, t + (S - δ)⁺] × B_mark` when the point process is almost surely finite on bounded forward
time intervals. -/
theorem aemeasurable_natFloor_Ioc_sub_posPart {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure (ℝ × ℝ)} {S_tag : Ω → ℝ} {B_mark : Set ℝ}
    (hN : AEMeasurable N P) (hS : AEMeasurable S_tag P) (hB : MeasurableSet B_mark) (t δ : ℝ)
    (hfin : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (Ioc t (t + n) ×ˢ univ) < ∞) :
    AEMeasurable
      (fun ω ↦ ⌊(N ω (Ioc t (t + max (S_tag ω - δ) 0) ×ˢ B_mark)).toNNReal⌋₊) P :=
  aemeasurable_natFloor_Ioc_posPart hN hS hB t (fun x ↦ x - δ) (measurable_id.sub_const δ) hfin

/-! ### Product-Measure Poisson Disintegration into `mixedPoissonMeasure` -/

private lemma ioc_posPart_lt_top {Λ : Measure (ℝ × ℝ)} (t : ℝ) (s : ℝ)
    {B_mark : Set ℝ} (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞) :
    Λ (Ioc t (t + max s 0) ×ˢ B_mark) < ∞ := by
  have hsub : Ioc t (t + max s 0) ×ˢ B_mark ⊆ Ioc t (t + (⌈max s 0⌉₊ : ℝ)) ×ˢ univ := by
    rintro ⟨u, v⟩ ⟨⟨htu, hut⟩, _⟩
    exact ⟨⟨htu, hut.trans (add_le_add_right (Nat.le_ceil _) t)⟩, mem_univ v⟩
  exact (measure_mono hsub).trans_lt (hΛ_fwd ⌈max s 0⌉₊)

private lemma hasLaw_fixed_tag_sum_disjoint {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Λ : Measure (ℝ × ℝ)} {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) (t : ℝ) {φ : ℝ → ℝ}
    {B_mark : Set ℝ} (hB_mark : MeasurableSet B_mark)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) (w : ℝ → Bool)
    (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞) (hΛ_B : Λ B < ∞)
    (hdisj : ∀ s : ℝ, Disjoint (Ioc t (t + max (φ s) 0) ×ˢ B_mark) B) (s : ℝ) :
    HasLaw
      (fun ω ↦ ⌊(N ω (Ioc t (t + max (φ s) 0) ×ˢ B_mark)).toNNReal⌋₊ +
        if w s then ⌊(N ω B).toNNReal⌋₊ else 0)
      (poissonMeasure
        ((Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark)).toNNReal +
          if w s then (Λ B).toNNReal else 0)) P := by
  let _ := hN.isProbabilityMeasure
  let A_s : Set (ℝ × ℝ) := Ioc t (t + max (φ s) 0) ×ˢ B_mark
  have hA_s : MeasurableSet A_s := measurableSet_Ioc.prod hB_mark
  have hΛ_As : Λ A_s < ∞ := ioc_posPart_lt_top t (φ s) hΛ_fwd
  let D : Fin 2 → Set (ℝ × ℝ) := ![A_s, B]
  have hD_meas : ∀ i, MeasurableSet (D i) := Fin.forall_fin_two.mpr ⟨hA_s, hB⟩
  have hD_fin : ∀ i, Λ (D i) < ∞ := Fin.forall_fin_two.mpr ⟨hΛ_As, hΛ_B⟩
  have hD_disj : Pairwise (Disjoint on D) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · exact hdisj s
    · exact (hdisj s).symm
    · exact False.elim (hij rfl)
  let g : Fin 2 → ℝ≥0∞ → ℕ :=
    fun i x ↦ if i = 0 then ⌊x.toNNReal⌋₊ else if w s then ⌊x.toNNReal⌋₊ else 0
  have hg_meas : ∀ i, Measurable (g i) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change Measurable fun x : ℝ≥0∞ ↦ ⌊x.toNNReal⌋₊; fun_prop
    · change Measurable fun x : ℝ≥0∞ ↦ if w s = true then ⌊x.toNNReal⌋₊ else 0
      split_ifs <;> fun_prop
  have hind : iIndepFun (fun i ω ↦ g i (N ω (D i))) P :=
    (hN.iIndepFun hD_meas hD_fin hD_disj).comp g hg_meas
  let rate : Fin 2 → ℝ≥0 :=
    fun i ↦ if i = 0 then (Λ A_s).toNNReal else if w s then (Λ B).toNNReal else 0
  have hlaw : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      HasLaw (fun ω ↦ g i (N ω (D i))) (poissonMeasure (rate i)) P := by
    intro i _
    fin_cases i
    · simpa [g, rate, D] using hN.hasLaw_natFloor hA_s hΛ_As
    · change HasLaw (fun ω ↦ if w s = true then ⌊(N ω B).toNNReal⌋₊ else 0)
        (poissonMeasure (if w s = true then (Λ B).toNNReal else 0)) P
      by_cases hws : w s = true
      · simp only [hws, ite_true]; exact hN.hasLaw_natFloor hB hΛ_B
      · simp_rw [ite_eq_right hws]; rw [poissonMeasure_zero]
        exact ⟨aemeasurable_const, by simp⟩
  have hsum := hind.hasLaw_sum_poissonMeasure (s := Finset.univ) hlaw
  simpa only [Fin.sum_univ_two, Fin.isValue, ite_true, one_ne_zero, ite_false,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, D, g, rate] using hsum

/-- Conditioning a marked Poisson random measure on an independent tag random variable yields a
mixed Poisson law for the sum of counts over a tag-dependent forward window and a disjoint
tag-independent set. -/
theorem hasLaw_sum_disjoint_count_with_tag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : Measure (ℝ × ℝ)} {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {S_tag : Ω → ℝ} {G : Measure ℝ}
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B_mark : Set ℝ} (hB_mark : MeasurableSet B_mark)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) {w : ℝ → Bool} (hw : Measurable w)
    (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞) (hΛ_B : Λ B < ∞)
    (hdisj : ∀ s : ℝ, Disjoint (Ioc t (t + max (φ s) 0) ×ˢ B_mark) B)
    {r : ℝ → ℝ≥0} (hr_meas : Measurable r)
    (hr_eq : ∀ᵐ s ∂G, (r s : ℝ≥0∞) =
      Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark) + if w s then Λ B else 0) :
    HasLaw
      (fun ω ↦ ⌊(N ω (Ioc t (t + max (φ (S_tag ω)) 0) ×ˢ B_mark)).toNNReal⌋₊ +
        if w (S_tag ω) then ⌊(N ω B).toNNReal⌋₊ else 0)
      (mixedPoissonMeasure (G.map r)) P := by
  let P_N : Measure (Measure (ℝ × ℝ)) := P.map N
  have hPN_prob : IsProbabilityMeasure P_N :=
    (Measure.isProbabilityMeasure_map_iff hN.measurable.aemeasurable).mpr ‹_›
  have hG_prob : IsProbabilityMeasure G := hS.isProbabilityMeasure_iff.1 ‹_›
  have hpair_law : P.map (fun ω ↦ (N ω, S_tag ω)) = P_N.prod G := by
    rw [hind.map_prod_eq_prod_map_map hN.measurable.aemeasurable hS.aemeasurable, hS.map_eq]
  let Ψ : Measure (ℝ × ℝ) × ℝ → ℕ := fun p ↦
    ⌊(⨆ n : ℕ, windowProxy t φ B_mark n (p.2, p.1)).toNNReal⌋₊ +
      if w p.2 then ⌊(p.1 B).toNNReal⌋₊ else 0
  have hΨ_meas : Measurable Ψ := by
    have h1 : Measurable fun p : Measure (ℝ × ℝ) × ℝ ↦
        ⌊(⨆ n : ℕ, windowProxy t φ B_mark n (p.2, p.1)).toNNReal⌋₊ :=
      (measurable_iSup_windowProxy t hφ hB_mark).comp (measurable_snd.prodMk measurable_fst)
    have h2 : Measurable fun p : Measure (ℝ × ℝ) × ℝ ↦
        if w p.2 then ⌊(p.1 B).toNNReal⌋₊ else 0 :=
      ((measurable_natFloor_eval hB).comp measurable_fst).ite
        ((hw.comp measurable_snd) (measurableSet_singleton true)) measurable_const
    exact h1.add h2
  have hfin_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, N ω (Ioc t (t + (n : ℝ)) ×ˢ univ) < ∞ :=
    ae_all_iff.2 fun n ↦ hN.ae_lt_top (measurableSet_Ioc.prod MeasurableSet.univ) (hΛ_fwd n)
  have hsec_law (s : ℝ) :
      HasLaw (fun ω ↦ Ψ (N ω, s))
        (poissonMeasure
          ((Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark)).toNNReal +
            if w s then (Λ B).toNNReal else 0)) P := by
    refine (hasLaw_fixed_tag_sum_disjoint hN t hB_mark hB w hΛ_fwd hΛ_B hdisj s).congr ?_
    filter_upwards [hfin_ae] with ω hω
    dsimp [Ψ]
    rw [iSup_windowProxy_eq t φ hB_mark s hω]
  have hrate_ae : ∀ᵐ s ∂G,
      r s = (Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark)).toNNReal +
        if w s then (Λ B).toNNReal else 0 := by
    filter_upwards [hr_eq] with s hs
    have hcoe := congrArg ENNReal.toNNReal hs
    rw [ENNReal.toNNReal_coe] at hcoe
    by_cases hws : w s = true
    · simp only [hws, ite_true] at hcoe ⊢
      rwa [ENNReal.toNNReal_add (ioc_posPart_lt_top t (φ s) hΛ_fwd).ne hΛ_B.ne] at hcoe
    · simpa only [Bool.eq_false_iff.mpr hws, Bool.false_eq_true, ite_false, add_zero] using hcoe
  have hprod_map : (P_N.prod G).map Ψ = mixedPoissonMeasure (G.map r) := by
    apply Measure.ext_of_singleton
    intro k
    rw [Measure.map_apply hΨ_meas (measurableSet_singleton k),
      Measure.prod_apply_symm (hΨ_meas (measurableSet_singleton k))]
    have hae_k : (fun s : ℝ ↦ P_N ((fun μ ↦ (μ, s)) ⁻¹' (Ψ ⁻¹' {k}))) =ᵐ[G]
        fun s : ℝ ↦ poissonMeasure (r s) {k} := by
      filter_upwards [hrate_ae] with s hs
      have hlaw_s : HasLaw (fun ω ↦ Ψ (N ω, s)) (poissonMeasure (r s)) P := by
        simpa only [← hs] using hsec_law s
      have hm_sec : MeasurableSet {μ : Measure (ℝ × ℝ) | Ψ (μ, s) = k} :=
        measurableSet_eq_fun (hΨ_meas.comp measurable_prodMk_right) measurable_const
      change P_N {μ : Measure (ℝ × ℝ) | Ψ (μ, s) = k} = poissonMeasure (r s) {k}
      rw [Measure.map_apply hN.measurable hm_sec]
      exact hlaw_s.measure_eq (measurableSet_singleton k)
    rw [lintegral_congr_ae hae_k]
    have hcomp_po : (fun s : ℝ ↦ poissonMeasure (r s) {k}) =
        (fun s : ℝ ↦ (fun μ : Measure ℕ ↦ μ {k}) (poissonMeasure (r s))) := rfl
    rw [hcomp_po, ← lintegral_map (f := fun x : ℝ≥0 ↦ poissonMeasure x {k})
        ((Measure.measurable_coe (measurableSet_singleton k)).comp measurable_poissonMeasure)
        hr_meas,
      mixedPoissonMeasure_def,
      Measure.bind_apply (measurableSet_singleton k) measurable_poissonMeasure.aemeasurable]
  have hcomp_law : HasLaw (fun ω ↦ Ψ (N ω, S_tag ω)) (mixedPoissonMeasure (G.map r)) P := by
    have hpair_meas : AEMeasurable (fun ω ↦ (N ω, S_tag ω)) P :=
      hN.measurable.aemeasurable.prodMk hS.aemeasurable
    refine ⟨hΨ_meas.comp_aemeasurable hpair_meas, ?_⟩
    rw [← Function.comp_def Ψ (fun ω ↦ (N ω, S_tag ω)),
      ← AEMeasurable.map_map_of_aemeasurable hΨ_meas.aemeasurable hpair_meas,
      hpair_law, hprod_map]
  refine hcomp_law.congr (hfin_ae.mono fun ω hω ↦ ?_)
  dsimp [Ψ]
  rw [iSup_windowProxy_eq t φ hB_mark (S_tag ω) hω]

/-- Specialization of `hasLaw_sum_disjoint_count_with_tag` to a single tag-dependent forward
window count with no secondary disjoint region. -/
theorem hasLaw_single_count_with_tag {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Λ : Measure (ℝ × ℝ)} {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {S_tag : Ω → ℝ} {G : Measure ℝ}
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B_mark : Set ℝ} (hB_mark : MeasurableSet B_mark)
    (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞)
    {r : ℝ → ℝ≥0} (hr_meas : Measurable r)
    (hr_eq : ∀ᵐ s ∂G, (r s : ℝ≥0∞) = Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark)) :
    HasLaw (fun ω ↦ ⌊(N ω (Ioc t (t + max (φ (S_tag ω)) 0) ×ˢ B_mark)).toNNReal⌋₊)
      (mixedPoissonMeasure (G.map r)) P := by
  have hr_eq' : ∀ᵐ s ∂G, (r s : ℝ≥0∞) =
      Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark) + if false then Λ ∅ else 0 :=
    hr_eq.mono fun _ hs ↦ by simpa using hs
  simpa using hasLaw_sum_disjoint_count_with_tag hN hS hind t hφ hB_mark MeasurableSet.empty
    measurable_const hΛ_fwd (by simp) (fun _ ↦ disjoint_empty _) hr_meas hr_eq'

private lemma hasLaw_mixedPoissonMeasure_measureReal_singleton {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C : Ω → ℕ} {G : Measure ℝ} {r : ℝ → ℝ≥0}
    (hr_meas : Measurable r) (hC : HasLaw C (mixedPoissonMeasure (G.map r)) P) (k : ℕ) :
    P.real {ω | C ω = k} =
      ∫ s, Real.exp (-(r s : ℝ)) * (r s : ℝ) ^ k / (Nat.factorial k : ℝ) ∂G := by
  rw [hC.measureReal_eq (measurableSet_singleton k)]
  change (mixedPoissonMeasure (G.map r)).real {k} = _
  rw [mixedPoissonMeasure_real_singleton, integral_map hr_meas.aemeasurable]
  exact Measurable.aestronglyMeasurable (by fun_prop)

private lemma hasLaw_mixedPoissonMeasure_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C : Ω → ℕ} {G : Measure ℝ} {r : ℝ → ℝ≥0}
    (hr_meas : Measurable r) (hC : HasLaw C (mixedPoissonMeasure (G.map r)) P) :
    ∫ ω, (C ω : ℝ) ∂P = ∫ s, (r s : ℝ) ∂G := by
  rw [← Function.comp_def (Nat.cast : ℕ → ℝ) C,
    hC.integral_comp (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_natCast_mixedPoissonMeasure,
    integral_map hr_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]

private lemma hasLaw_mixedPoissonMeasure_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {C : Ω → ℕ} {G : Measure ℝ} [IsProbabilityMeasure G] {r : ℝ → ℝ≥0}
    (hr_meas : Measurable r) (hr_memLp : MemLp (fun s ↦ (r s : ℝ)) 2 G)
    (hC : HasLaw C (mixedPoissonMeasure (G.map r)) P) :
    variance (fun ω ↦ (C ω : ℝ)) P = (∫ s, (r s : ℝ) ∂G) + variance (fun s ↦ (r s : ℝ)) G := by
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hcast : HasLaw (fun ω ↦ (C ω : ℝ))
      ((mixedPoissonMeasure (G.map r)).map (Nat.cast : ℕ → ℝ)) P :=
    (hasLaw_map hm_cast.aemeasurable).comp hC
  have hprob_map : IsProbabilityMeasure (G.map r) :=
    (Measure.isProbabilityMeasure_map_iff hr_meas.aemeasurable).mpr ‹_›
  have hmemLp_map : MemLp (fun x : ℝ≥0 ↦ (x : ℝ)) 2 (G.map r) :=
    (memLp_map_measure_iff (Measurable.aestronglyMeasurable (by fun_prop))
      hr_meas.aemeasurable).mpr hr_memLp
  rw [hcast.variance_eq, variance_map aemeasurable_id hm_cast.aemeasurable, Function.id_comp,
    variance_mixedPoissonMeasure (G.map r) hmemLp_map,
    integral_map hr_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    variance_map (Measurable.aestronglyMeasurable (by fun_prop)).aemeasurable hr_meas.aemeasurable]
  rfl

/-- Probability mass function formula for the disjoint two-region marked Poisson count with an
independent tag variable. -/
theorem measureReal_sum_disjoint_count_with_tag_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure (ℝ × ℝ)} {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {S_tag : Ω → ℝ} {G : Measure ℝ}
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B_mark : Set ℝ} (hB_mark : MeasurableSet B_mark)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) {w : ℝ → Bool} (hw : Measurable w)
    (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞) (hΛ_B : Λ B < ∞)
    (hdisj : ∀ s : ℝ, Disjoint (Ioc t (t + max (φ s) 0) ×ˢ B_mark) B)
    {r : ℝ → ℝ≥0} (hr_meas : Measurable r)
    (hr_eq : ∀ᵐ s ∂G, (r s : ℝ≥0∞) =
      Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark) + if w s then Λ B else 0) (k : ℕ) :
    P.real {ω | ⌊(N ω (Ioc t (t + max (φ (S_tag ω)) 0) ×ˢ B_mark)).toNNReal⌋₊ +
        (if w (S_tag ω) then ⌊(N ω B).toNNReal⌋₊ else 0) = k} =
      ∫ s, Real.exp (-(r s : ℝ)) * (r s : ℝ) ^ k / (Nat.factorial k : ℝ) ∂G :=
  hasLaw_mixedPoissonMeasure_measureReal_singleton hr_meas
    (hasLaw_sum_disjoint_count_with_tag hN hS hind t hφ hB_mark hB hw hΛ_fwd hΛ_B hdisj
      hr_meas hr_eq) k

/-- Expectation formula for the disjoint two-region marked Poisson count with an independent tag
variable. -/
theorem integral_sum_disjoint_count_with_tag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure (ℝ × ℝ)} {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {S_tag : Ω → ℝ} {G : Measure ℝ}
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B_mark : Set ℝ} (hB_mark : MeasurableSet B_mark)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) {w : ℝ → Bool} (hw : Measurable w)
    (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞) (hΛ_B : Λ B < ∞)
    (hdisj : ∀ s : ℝ, Disjoint (Ioc t (t + max (φ s) 0) ×ˢ B_mark) B)
    {r : ℝ → ℝ≥0} (hr_meas : Measurable r)
    (hr_eq : ∀ᵐ s ∂G, (r s : ℝ≥0∞) =
      Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark) + if w s then Λ B else 0) :
    ∫ ω, ((⌊(N ω (Ioc t (t + max (φ (S_tag ω)) 0) ×ˢ B_mark)).toNNReal⌋₊ +
        if w (S_tag ω) then ⌊(N ω B).toNNReal⌋₊ else 0 : ℕ) : ℝ) ∂P =
      ∫ s, (r s : ℝ) ∂G :=
  hasLaw_mixedPoissonMeasure_integral hr_meas
    (hasLaw_sum_disjoint_count_with_tag hN hS hind t hφ hB_mark hB hw hΛ_fwd hΛ_B hdisj
      hr_meas hr_eq)

/-- Variance decomposition formula `Var(C) = E[r(S)] + Var(r(S))` for the disjoint two-region
marked Poisson count with an independent tag variable. -/
theorem variance_sum_disjoint_count_with_tag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure (ℝ × ℝ)} {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {S_tag : Ω → ℝ} {G : Measure ℝ}
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B_mark : Set ℝ} (hB_mark : MeasurableSet B_mark)
    {B : Set (ℝ × ℝ)} (hB : MeasurableSet B) {w : ℝ → Bool} (hw : Measurable w)
    (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞) (hΛ_B : Λ B < ∞)
    (hdisj : ∀ s : ℝ, Disjoint (Ioc t (t + max (φ s) 0) ×ˢ B_mark) B)
    {r : ℝ → ℝ≥0} (hr_meas : Measurable r)
    (hr_eq : ∀ᵐ s ∂G, (r s : ℝ≥0∞) =
      Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark) + if w s then Λ B else 0)
    (hr_memLp : MemLp (fun s ↦ (r s : ℝ)) 2 G) :
    variance (fun ω ↦ ((⌊(N ω (Ioc t (t + max (φ (S_tag ω)) 0) ×ˢ B_mark)).toNNReal⌋₊ +
        if w (S_tag ω) then ⌊(N ω B).toNNReal⌋₊ else 0 : ℕ) : ℝ)) P =
      (∫ s, (r s : ℝ) ∂G) + variance (fun s ↦ (r s : ℝ)) G :=
  let _ : IsProbabilityMeasure G := hS.isProbabilityMeasure_iff.1 ‹_›
  hasLaw_mixedPoissonMeasure_variance hr_meas hr_memLp
    (hasLaw_sum_disjoint_count_with_tag hN hS hind t hφ hB_mark hB hw hΛ_fwd hΛ_B hdisj
      hr_meas hr_eq)

/-- Probability mass function formula for a single tag-dependent forward window count. -/
theorem measureReal_single_count_with_tag_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure (ℝ × ℝ)} {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {S_tag : Ω → ℝ} {G : Measure ℝ}
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B_mark : Set ℝ} (hB_mark : MeasurableSet B_mark)
    (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞)
    {r : ℝ → ℝ≥0} (hr_meas : Measurable r)
    (hr_eq : ∀ᵐ s ∂G, (r s : ℝ≥0∞) = Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark)) (k : ℕ) :
    P.real {ω | ⌊(N ω (Ioc t (t + max (φ (S_tag ω)) 0) ×ˢ B_mark)).toNNReal⌋₊ = k} =
      ∫ s, Real.exp (-(r s : ℝ)) * (r s : ℝ) ^ k / (Nat.factorial k : ℝ) ∂G :=
  hasLaw_mixedPoissonMeasure_measureReal_singleton hr_meas
    (hasLaw_single_count_with_tag hN hS hind t hφ hB_mark hΛ_fwd hr_meas hr_eq) k

/-- Expectation formula for a single tag-dependent forward window count. -/
theorem integral_single_count_with_tag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure (ℝ × ℝ)} {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {S_tag : Ω → ℝ} {G : Measure ℝ}
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B_mark : Set ℝ} (hB_mark : MeasurableSet B_mark)
    (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞)
    {r : ℝ → ℝ≥0} (hr_meas : Measurable r)
    (hr_eq : ∀ᵐ s ∂G, (r s : ℝ≥0∞) = Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark)) :
    ∫ ω, (⌊(N ω (Ioc t (t + max (φ (S_tag ω)) 0) ×ˢ B_mark)).toNNReal⌋₊ : ℝ) ∂P =
      ∫ s, (r s : ℝ) ∂G :=
  hasLaw_mixedPoissonMeasure_integral hr_meas
    (hasLaw_single_count_with_tag hN hS hind t hφ hB_mark hΛ_fwd hr_meas hr_eq)

/-- Variance decomposition formula for a single tag-dependent forward window count. -/
theorem variance_single_count_with_tag {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Λ : Measure (ℝ × ℝ)} {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N Λ) {S_tag : Ω → ℝ} {G : Measure ℝ}
    (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {B_mark : Set ℝ} (hB_mark : MeasurableSet B_mark)
    (hΛ_fwd : ∀ n : ℕ, Λ (Ioc t (t + n) ×ˢ univ) < ∞)
    {r : ℝ → ℝ≥0} (hr_meas : Measurable r)
    (hr_eq : ∀ᵐ s ∂G, (r s : ℝ≥0∞) = Λ (Ioc t (t + max (φ s) 0) ×ˢ B_mark))
    (hr_memLp : MemLp (fun s ↦ (r s : ℝ)) 2 G) :
    variance (fun ω ↦ (⌊(N ω (Ioc t (t + max (φ (S_tag ω)) 0) ×ˢ B_mark)).toNNReal⌋₊ : ℝ)) P =
      (∫ s, (r s : ℝ) ∂G) + variance (fun s ↦ (r s : ℝ)) G :=
  let _ : IsProbabilityMeasure G := hS.isProbabilityMeasure_iff.1 ‹_›
  hasLaw_mixedPoissonMeasure_variance hr_meas hr_memLp
    (hasLaw_single_count_with_tag hN hS hind t hφ hB_mark hΛ_fwd hr_meas hr_eq)

/-! ### Product-Intensity Evaluation Lemmas -/

/-- Product-intensity evaluation on a space-mark rectangle `Ioc a b ×ˢ B_mark`. -/
theorem prod_withDensity_Ioc_prod {lam : ℝ → ℝ}
    (hlam_nn : ∀ u, 0 ≤ lam u) {a b : ℝ} (hlam_int : IntegrableOn lam (Ioc a b))
    (G : Measure ℝ) [IsFiniteMeasure G] (B_mark : Set ℝ) :
    ((volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G) (Ioc a b ×ˢ B_mark) =
      ENNReal.ofReal (∫ u in Ioc a b, lam u) * G B_mark := by
  rw [Measure.prod_prod, withDensity_apply _ measurableSet_Ioc,
    ofReal_integral_eq_lintegral_ofReal hlam_int (ae_of_all _ hlam_nn)]

/-- Finiteness of the product intensity on any bounded space-mark rectangle `Ioc a b ×ˢ B_mark`. -/
theorem prod_withDensity_Ioc_prod_lt_top {lam : ℝ → ℝ} {a b : ℝ}
    (hlam_int : IntegrableOn lam (Ioc a b)) (G : Measure ℝ) [IsFiniteMeasure G]
    (B_mark : Set ℝ) :
    ((volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G) (Ioc a b ×ˢ B_mark) < ∞ := by
  rw [Measure.prod_prod, withDensity_apply _ measurableSet_Ioc]
  exact ENNReal.mul_lt_top hlam_int.lintegral_lt_top (measure_lt_top G B_mark)

/-- Mean queue-size integral formula for the active-customer region `{0 < u < t < u + s}` under
an inhomogeneous arrival rate `lam` and service law `G`. -/
theorem prod_withDensity_queue_set {lam : ℝ → ℝ} (hlam_meas : Measurable lam)
    (hlam_nn : ∀ u, 0 ≤ lam u) {t : ℝ} (hlam_int : IntegrableOn lam (Ioc 0 t))
    (G : Measure ℝ) [IsProbabilityMeasure G] :
    (((volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < t ∧ t < p.1 + p.2}).toReal =
      ∫ u in Ioc 0 t, G.real (Ioi (t - u)) * lam u := by
  let Q : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < t ∧ t < p.1 + p.2}
  have hQ : MeasurableSet Q :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
  have hprod : ((volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G) Q =
      ∫⁻ u in Ioc 0 t, ENNReal.ofReal (G.real (Ioi (t - u)) * lam u) ∂volume := by
    rw [Measure.prod_apply hQ,
      lintegral_withDensity_eq_lintegral_mul volume hlam_meas.ennreal_ofReal
        (measurable_measure_prodMk_left hQ)]
    have hpt : ((fun u : ℝ ↦ ENNReal.ofReal (lam u)) * fun u ↦ G (Prod.mk u ⁻¹' Q)) =
        (Ioo 0 t).indicator (fun u ↦ ENNReal.ofReal (G.real (Ioi (t - u)) * lam u)) := by
      ext u
      by_cases hu : u ∈ Ioo 0 t
      · have hpre : Prod.mk u ⁻¹' Q = Ioi (t - u) := by
          ext v; simp only [mem_preimage, Q, mem_ofPred_eq, mem_Ioi]
          exact ⟨fun h ↦ by linarith, fun h ↦ ⟨hu.1, hu.2, by linarith⟩⟩
        rw [Pi.mul_apply, indicator_of_mem hu, hpre, ENNReal.ofReal_mul measureReal_nonneg,
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top G _), mul_comm]
      · have hpre : Prod.mk u ⁻¹' Q = ∅ := by
          ext v; simp only [mem_preimage, Q, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h ↦ hu ⟨h.1, h.2.1⟩
        simp [Pi.mul_apply, hu, hpre]
    rw [hpt, lintegral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hmono : Monotone (fun u : ℝ ↦ G.real (Ioi (t - u))) :=
    fun _ _ huv ↦ measureReal_mono (Ioi_subset_Ioi (sub_le_sub_left huv t))
  have hf_int : IntegrableOn (fun u ↦ G.real (Ioi (t - u)) * lam u) (Ioc 0 t) volume := by
    refine hlam_int.mono' (hmono.measurable.mul hlam_meas).aestronglyMeasurable.restrict
      (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg (hlam_nn u)]
    exact mul_le_of_le_one_left (hlam_nn u) measureReal_le_one
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] fun u ↦ G.real (Ioi (t - u)) * lam u :=
    ae_of_all _ fun u ↦ mul_nonneg measureReal_nonneg (hlam_nn u)
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun u _ ↦
      mul_nonneg measureReal_nonneg (hlam_nn u))]

/-- Finiteness of the product intensity on the active-customer region `{0 < u < t < u + s}`. -/
theorem prod_withDensity_queue_set_lt_top {lam : ℝ → ℝ} {t : ℝ}
    (hlam_int : IntegrableOn lam (Ioc 0 t)) (G : Measure ℝ) [IsFiniteMeasure G] :
    ((volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < t ∧ t < p.1 + p.2} < ∞ := by
  refine (measure_mono ?_).trans_lt (prod_withDensity_Ioc_prod_lt_top hlam_int G univ)
  rintro p hp
  exact ⟨⟨hp.1, hp.2.1.le⟩, mem_univ p.2⟩

/-- Mean residual-overlap integral formula on `{0 < u ≤ t ∧ δ ≤ (u + s - t)⁺}` for constant
arrival rate `r ≥ 0` and threshold `δ > 0`. -/
theorem prod_withDensity_residual_queue_set {r : ℝ} (hr : 0 ≤ r) {t δ : ℝ} (hδ : 0 < δ)
    (G : Measure ℝ) [IsProbabilityMeasure G] :
    (((volume.withDensity fun _ ↦ ENNReal.ofReal r).prod G)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t ∧ δ ≤ max (p.1 + p.2 - t) 0}).toReal =
      r * ∫ u in Ioc 0 t, G.real (Ici (t + δ - u)) := by
  let R_set : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t ∧ δ ≤ max (p.1 + p.2 - t) 0}
  have hR : MeasurableSet R_set :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le measurable_const
          (((measurable_fst.add measurable_snd).sub_const t).max measurable_const)))
  have hprod : ((volume.withDensity fun _ ↦ ENNReal.ofReal r).prod G) R_set =
      ∫⁻ u in Ioc 0 t, ENNReal.ofReal (r * G.real (Ici (t + δ - u))) ∂volume := by
    rw [Measure.prod_apply hR,
      lintegral_withDensity_eq_lintegral_mul volume measurable_const
        (measurable_measure_prodMk_left hR)]
    have hpt : ((fun _ : ℝ ↦ ENNReal.ofReal r) * fun u ↦ G (Prod.mk u ⁻¹' R_set)) =
        (Ioc 0 t).indicator (fun u ↦ ENNReal.ofReal (r * G.real (Ici (t + δ - u)))) := by
      ext u
      by_cases hu : u ∈ Ioc 0 t
      · have hpre : Prod.mk u ⁻¹' R_set = Ici (t + δ - u) := by
          ext v; simp only [mem_preimage, R_set, mem_ofPred_eq, mem_Ici]
          refine ⟨fun h ↦ ?_, fun h ↦ ⟨hu.1, hu.2, le_max_of_le_left (by linarith)⟩⟩
          have hmax := (le_max_iff.mp h.2.2).resolve_right (not_le_of_gt hδ)
          linarith
        rw [Pi.mul_apply, indicator_of_mem hu, hpre, ENNReal.ofReal_mul hr,
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top G _)]
      · have hpre : Prod.mk u ⁻¹' R_set = ∅ := by
          ext v; simp only [mem_preimage, R_set, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h ↦ hu ⟨h.1, h.2.1⟩
        simp [Pi.mul_apply, hu, hpre]
    rw [hpt, lintegral_indicator measurableSet_Ioc]
  have hmono : Monotone (fun u : ℝ ↦ G.real (Ici (t + δ - u))) :=
    fun _ _ huv ↦ measureReal_mono (Ici_subset_Ici.mpr (sub_le_sub_left huv (t + δ)))
  have hf_int : IntegrableOn (fun u ↦ r * G.real (Ici (t + δ - u))) (Ioc 0 t) volume := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ r) (Ioc 0 t) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' (hmono.measurable.const_mul r).aestronglyMeasurable.restrict
      (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg hr, Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right hr measureReal_le_one
  have hf_nn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] fun u ↦ r * G.real (Ici (t + δ - u)) :=
    ae_of_all _ fun _ ↦ mul_nonneg hr measureReal_nonneg
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      mul_nonneg hr measureReal_nonneg),
    integral_const_mul]

/-- Finiteness of the product intensity on the residual-overlap region
`{0 < u ≤ t ∧ δ ≤ (u + s - t)⁺}`. -/
theorem prod_withDensity_residual_queue_set_lt_top (r t δ : ℝ) (G : Measure ℝ)
    [IsFiniteMeasure G] :
    ((volume.withDensity fun _ ↦ ENNReal.ofReal r).prod G)
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ t ∧ δ ≤ max (p.1 + p.2 - t) 0} < ∞ := by
  refine (measure_mono ?_).trans_lt
    (prod_withDensity_Ioc_prod_lt_top
      (integrableOn_const (s := Ioc 0 t) (hs := measure_Ioc_lt_top.ne)) G univ)
  rintro p hp
  exact ⟨⟨hp.1, hp.2.1⟩, mem_univ p.2⟩

/-! ### Point-Configuration Finite-Sum Bridge and Canonical Realizations -/

/-- Any finite integer-valued measure on `ℝ × ℝ` decomposes as a finite sum of Dirac masses
ordered monotonically by their first (arrival-time) coordinate. -/
theorem exists_ordered_points_of_finite_integer (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hint : μ.IsIntegerValued) :
    ∃ x : Fin ⌊(μ univ).toNNReal⌋₊ → ℝ × ℝ,
      Monotone (fun j ↦ (x j).1) ∧ μ = ∑ j : Fin ⌊(μ univ).toNNReal⌋₊, Measure.dirac (x j) := by
  classical
  obtain ⟨e, _, henone, hsum⟩ := Measurable.exists_finite_occurrence_enumeration
    (α := Unit) (μ := fun _ : Unit ↦ μ) measurable_const (fun _ ↦ inferInstance) (fun _ ↦ hint)
  obtain ⟨m, hm⟩ := hint.exists_eq_natCast MeasurableSet.univ (measure_lt_top μ univ)
  let k : ℕ := ⌊(μ univ).toNNReal⌋₊
  have hk_eq : k = m := by
    dsimp [k]; rw [hm, ENNReal.toNNReal_natCast, Nat.floor_natCast]
  have hμ_univ : μ univ = k := by rw [hm, hk_eq]
  have hex : ∀ j : Fin k, ∃ z : ℝ × ℝ, e () j = some z := by
    intro j
    refine Option.ne_none_iff_exists'.mp fun heq ↦ ?_
    have hle := (henone () j).mp heq
    rw [hμ_univ, Nat.cast_le] at hle
    exact (not_le_of_gt j.isLt) hle
  let y : Fin k → ℝ × ℝ := fun j ↦ (hex j).choose
  have hμ_sum : μ = ∑ j : Fin k, Measure.dirac (y j) := by
    rw [hsum ()]
    ext s hs
    rw [Measure.sum_apply _ hs, ← Measure.sum_fintype (fun j : Fin k ↦ Measure.dirac (y j)),
      Measure.sum_apply _ hs, tsum_eq_sum (s := Finset.range k)]
    · rw [tsum_fintype, ← Fin.sum_univ_eq_sum_range
        (fun n : ℕ ↦ ((e () n).elim (0 : Measure (ℝ × ℝ)) Measure.dirac) s)]
      congr 1; funext j
      rw [(hex j).choose_spec, Option.elim_some]
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hnone' : e () n = none := (henone () n).mpr (by rw [hμ_univ]; exact_mod_cast hn)
      simp [hnone']
  let σ : Equiv.Perm (Fin k) := Tuple.sort (fun i : Fin k ↦ (y i).1)
  refine ⟨y ∘ σ, Tuple.monotone_sort (fun i : Fin k ↦ (y i).1), ?_⟩
  exact hμ_sum.trans (Equiv.sum_comp σ (fun i : Fin k ↦ Measure.dirac (y i))).symm

/-- Existence of a canonical probability space carrying a marked Poisson random measure `N` with
intensity `(volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G` and an independent tag
random variable `S_tag` with law `G`. -/
theorem exists_marked_poisson_process_with_tag (lam : ℝ → ℝ)
    (G : Measure ℝ) [IsProbabilityMeasure G] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure (ℝ × ℝ)) (S_tag : Ω → ℝ),
      IsPoissonRandomMeasure P N ((volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G) ∧
        HasLaw S_tag G P ∧ IndepFun N S_tag P := by
  let Λ : Measure (ℝ × ℝ) := (volume.withDensity fun u ↦ ENNReal.ofReal (lam u)).prod G
  refine ⟨Measure (ℝ × ℝ) × ℝ, inferInstance, Λ.poissonLaw.prod G, inferInstance,
    Prod.fst, Prod.snd, ?_, measurePreserving_snd.hasLaw,
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id⟩
  have hident : IdentDistrib id Prod.fst Λ.poissonLaw (Λ.poissonLaw.prod G) :=
    ⟨aemeasurable_id, measurable_fst.aemeasurable, by simp⟩
  exact (isPoissonRandomMeasure_poissonLaw Λ).of_identDistrib measurable_fst hident

/-- Existence of a canonical probability space carrying an i.i.d. sequence of pairs `(T_n, S_n)`
with marginal laws `F` and `G`. -/
theorem exists_iid_renewal_and_service_process (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T S : ℕ → Ω → ℝ),
      iIndepFun (fun n ω ↦ (T n ω, S n ω)) P ∧
        (∀ n, HasLaw (T n) F P) ∧ (∀ n, HasLaw (S n) G P) := by
  let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ F.prod G)
  have hcoord (n : ℕ) : HasLaw (fun ω : ℕ → ℝ × ℝ ↦ ω n) (F.prod G) P :=
    ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
  exact ⟨ℕ → ℝ × ℝ, inferInstance, P, inferInstance,
    fun n ω ↦ (ω n).1, fun n ω ↦ (ω n).2,
    iIndepFun_infinitePi (X := fun _ : ℕ ↦ (id : ℝ × ℝ → ℝ × ℝ)) (fun _ ↦ measurable_id),
    fun n ↦ measurePreserving_fst.hasLaw.comp (hcoord n),
    fun n ↦ measurePreserving_snd.hasLaw.comp (hcoord n)⟩

end Papers.arxiv_2104_14437

end
