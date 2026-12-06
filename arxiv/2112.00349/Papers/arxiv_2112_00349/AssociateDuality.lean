module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ciesielski, Grzegorz Lewicki,
   "Admissibility of Frechet spaces", arXiv:2112.00349, https://arxiv.org/abs/2112.00349.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00349.AssociateSpace
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
import TauCeti.Analysis.Normed.Module.ApproximationProperty.Transport
import TauCeti.Analysis.LocallyConvex.Mazur

/-!
# Order-Continuous Duality and Metric Approximation Property of $E^*$

This module establishes the isometric duality characterization $E' \simeq E^*$ for symmetric Banach
function spaces on $I = [0, \alpha)$ and deduces the metric approximation property for $E^*$
required in Section 5, Corollary 5.2 of Maciej Ciesielski and Grzegorz Lewicki, *Admissibility of
Fréchet spaces* (`arXiv:2112.00349v1`), under standard Lean axioms:

* Radon–Nikodym integral representation (`surjective_associateToDual_of_isOrderContinuous`): when a
  symmetric Banach function space $E$ on $I$ is order continuous, every continuous linear
  functional $\Lambda \in E^*$ is represented by integration against an element of any associate
  space $E'$ of $E$;
* converse characterization (`isOrderContinuous_of_surjective_associateToDual`,
  `surjective_associateToDual_iff`): `associateToDual : E' →ₗᵢ[ℝ] StrongDual ℝ E` is surjective if
  and only if $E$ is order continuous;
* the resulting linear isometric isomorphism `associateDualEquiv : E' ≃ₗᵢ[ℝ] StrongDual ℝ E` and
  transfer of the metric approximation property from order-continuous $E'$ to `StrongDual ℝ E`
  (`hasMetricApproximationProperty_strongDual_of_isAssociateSpace`).

## Main declarations

* `surjective_associateToDual_of_isOrderContinuous`,
  `isOrderContinuous_of_surjective_associateToDual`, `surjective_associateToDual_iff`,
  `associateDualEquiv`: characterization of $E' \simeq E^*$ via order continuity of $E$.
* `hasMetricApproximationProperty_strongDual_of_isAssociateSpace`,
  `hasMetricApproximationProperty_strongDual_of_associateSpace`: metric approximation property of
  `StrongDual ℝ E` when both $E$ and its associate space $E'$ are order continuous.

## Source correspondence

* Section 5, Corollary 5.2 (`main.tex:972-978`):
  `surjective_associateToDual_iff`, `associateDualEquiv`,
  `hasMetricApproximationProperty_strongDual_of_isAssociateSpace`.

## Formalization notes

* Section 5, Corollary 5.2 (`main.tex`, lines 972–978) treats $E^*$ directly as a symmetric Banach
  function space on $I$ so Theorem 5.1 applies to $E^*$. By `surjective_associateToDual_iff`, the
  Banach dual $E^*$ coincides with the symmetric associate space $E' \subset L^0(I)$ if and only if
  $E$ is order continuous (see `README.md#formalization-notes`, Section 4).
-/

public section

open Filter Function MeasureTheory Set NormedSpace
open scoped ENNReal NNReal Topology MeasureTheory

namespace Papers.arxiv_2112_00349

section OrderContinuousDuality

variable {α : IntervalEndpoint} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [BanachFunctionSpace α E] [IsSymmetricSpace α E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [BanachFunctionSpace α E']

private theorem eapprox_apply_le {f : α.Elem → ℝ≥0∞} (hf : Measurable f) (N : ℕ) (t : α.Elem) :
    SimpleFunc.eapprox f N t ≤ f t := by
  rw [← SimpleFunc.iSup_eapprox_apply hf t]
  exact le_iSup (fun k ↦ SimpleFunc.eapprox f k t) N

private theorem integrable_and_integral_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → α.Elem → ℝ) (hf : ∀ i ∈ s, Integrable (f i) α.measure) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) α.measure ∧
      (∫ t, (∑ i ∈ s, f i t) ∂α.measure) = ∑ i ∈ s, ∫ t, f i t ∂α.measure := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp
  | insert a s' ha ih =>
    have hf_a : Integrable (f a) α.measure := hf a (Finset.mem_insert_self a s')
    obtain ⟨hint_s', heq_s'⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun t ↦ ∑ i ∈ insert a s', f i t) = fun t ↦ f a t + ∑ i ∈ s', f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    refine ⟨hf_a.add hint_s', ?_⟩
    rw [integral_add hf_a hint_s', heq_s', Finset.sum_insert ha]

private theorem indicatorElem_congr {A B : Set α.Elem} (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) (hAf : α.measure A < ⊤) (hBf : α.measure B < ⊤)
    (hae : (A : Set α.Elem) =ᵐ[α.measure] B) :
    indicatorElem α E A hAm hAf = indicatorElem α E B hBm hBf := by
  apply BanachFunctionSpace.toL0_injective (α := α)
  rw [toL0_indicatorElem, toL0_indicatorElem]
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_mk (A.indicator fun _ ↦ (1 : ℝ)) _,
    AEEqFun.coeFn_mk (B.indicator fun _ ↦ (1 : ℝ)) _, hae.mem_iff] with t htA htB hiff
  rw [htA, htB]
  by_cases hA : t ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem (hiff.mp hA)]
  · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem (mt hiff.mpr hA)]

private theorem indicatorElem_congr_eq {A B : Set α.Elem} (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) (hAf : α.measure A < ⊤) (hBf : α.measure B < ⊤) (h : A = B) :
    indicatorElem α E A hAm hAf = indicatorElem α E B hBm hBf := by
  subst h; rfl

private theorem indicatorElem_empty :
    indicatorElem α E ∅ MeasurableSet.empty (by simp) = 0 := by
  apply BanachFunctionSpace.toL0_injective (α := α)
  rw [toL0_indicatorElem, map_zero]
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_mk ((∅ : Set α.Elem).indicator fun _ ↦ (1 : ℝ)) _,
    AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht h0
  rw [ht, h0, Set.indicator_empty, Pi.zero_apply]

private theorem indicatorElem_eq_zero_of_measure_zero {A : Set α.Elem} (hAm : MeasurableSet A)
    (hAf : α.measure A < ⊤) (h0 : α.measure A = 0) :
    indicatorElem α E A hAm hAf = 0 := by
  rw [← indicatorElem_empty (α := α) (E := E)]
  refine indicatorElem_congr hAm MeasurableSet.empty hAf (by simp) ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with t ht
  exact ⟨fun h ↦ (ht h).elim, False.elim⟩

private theorem indicatorElem_union_disjoint {A B : Set α.Elem} (hAm : MeasurableSet A)
    (hBm : MeasurableSet B) (hAf : α.measure A < ⊤) (hBf : α.measure B < ⊤)
    (hdisj : Disjoint A B) :
    indicatorElem α E (A ∪ B) (hAm.union hBm)
      ((measure_union_le A B).trans_lt (ENNReal.add_lt_top.mpr ⟨hAf, hBf⟩)) =
      indicatorElem α E A hAm hAf + indicatorElem α E B hBm hBf := by
  apply BanachFunctionSpace.toL0_injective (α := α)
  rw [map_add, toL0_indicatorElem, toL0_indicatorElem, toL0_indicatorElem]
  apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_mk ((A ∪ B).indicator fun _ ↦ (1 : ℝ)) _,
    AEEqFun.coeFn_add (AEEqFun.mk (A.indicator fun _ ↦ (1 : ℝ)) _)
      (AEEqFun.mk (B.indicator fun _ ↦ (1 : ℝ)) _),
    AEEqFun.coeFn_mk (A.indicator fun _ ↦ (1 : ℝ)) _,
    AEEqFun.coeFn_mk (B.indicator fun _ ↦ (1 : ℝ)) _] with t hAB hadd hA hB
  rw [hAB, hadd, Pi.add_apply, hA, hB, Set.indicator_union_of_disjoint hdisj]

private theorem indicatorElem_biUnion_finset {ι : Type*} (s : Finset ι)
    {A : ι → Set α.Elem} (hAm : ∀ i ∈ s, MeasurableSet (A i))
    (hAf : ∀ i ∈ s, α.measure (A i) < ⊤) (hdisj : (s : Set ι).PairwiseDisjoint A)
    (hUf : α.measure (⋃ i ∈ s, A i) < ⊤) :
    indicatorElem α E (⋃ i ∈ s, A i) (s.measurableSet_biUnion hAm) hUf =
      ∑ i ∈ s.attach, indicatorElem α E (A i.1) (hAm i.1 i.2) (hAf i.1 i.2) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa using indicatorElem_empty (α := α) (E := E)
  | insert a s' ha ih =>
    have hAm' : ∀ i ∈ s', MeasurableSet (A i) := fun i hi ↦ hAm i (Finset.mem_insert_of_mem hi)
    have hAf' : ∀ i ∈ s', α.measure (A i) < ⊤ := fun i hi ↦ hAf i (Finset.mem_insert_of_mem hi)
    have hdisj' : (s' : Set ι).PairwiseDisjoint A :=
      hdisj.subset (Finset.subset_insert a s')
    have hUf' : α.measure (⋃ i ∈ s', A i) < ⊤ :=
      (measure_mono (biUnion_subset_biUnion_left (Finset.subset_insert a s'))).trans_lt hUf
    have hdisj_a : Disjoint (A a) (⋃ i ∈ s', A i) :=
      Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hdisj (Finset.mem_insert_self a s') (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi))
    have hunion : indicatorElem α E (⋃ i ∈ insert a s', A i)
        ((insert a s').measurableSet_biUnion hAm) hUf =
        indicatorElem α E (A a) (hAm a (Finset.mem_insert_self a s'))
          (hAf a (Finset.mem_insert_self a s')) +
          indicatorElem α E (⋃ i ∈ s', A i) (s'.measurableSet_biUnion hAm') hUf' := by
      rw [← indicatorElem_union_disjoint (hAm a (Finset.mem_insert_self a s'))
        (s'.measurableSet_biUnion hAm') (hAf a (Finset.mem_insert_self a s')) hUf' hdisj_a]
      exact indicatorElem_congr_eq _ _ _ _ (Finset.set_biUnion_insert a s' A)
    rw [hunion, ih hAm' hAf' hdisj' hUf', Finset.attach_insert,
      Finset.sum_insert (fun hmem ↦ by
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
        exact ha (Subtype.mk.inj hb ▸ b.2)), Finset.sum_image
        (fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h))]

private theorem toL0_finset_sum_smul_indicatorElem (F : Finset ℝ) {S : ℝ → Set α.Elem}
    (hSm : ∀ c, MeasurableSet (S c)) (hSf : ∀ c, α.measure (S c) < ⊤) :
    ⇑(BanachFunctionSpace.toL0 (α := α)
      (∑ c ∈ F, c • indicatorElem α E (S c) (hSm c) (hSf c))) =ᵐ[α.measure]
      fun t ↦ ∑ c ∈ F, (S c).indicator (fun _ ↦ c) t := by
  classical
  rw [map_sum]
  induction F using Finset.induction with
  | empty =>
    filter_upwards [AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht
    simp [ht]
  | insert a F' ha ih =>
    rw [Finset.sum_insert ha]
    let u₀ := BanachFunctionSpace.toL0 (α := α) (indicatorElem α E (S a) (hSm a) (hSf a))
    let rest := ∑ c ∈ F', BanachFunctionSpace.toL0 (α := α)
      (c • indicatorElem α E (S c) (hSm c) (hSf c))
    have hsm : ⇑(BanachFunctionSpace.toL0 (α := α)
        (a • indicatorElem α E (S a) (hSm a) (hSf a))) =ᵐ[α.measure]
        fun t ↦ (S a).indicator (fun _ ↦ a) t := by
      rw [map_smul]
      filter_upwards [AEEqFun.coeFn_smul a u₀,
        show ⇑u₀ =ᵐ[α.measure] (S a).indicator fun _ ↦ (1 : ℝ) by
          dsimp [u₀]; rw [toL0_indicatorElem]
          exact AEEqFun.coeFn_mk ((S a).indicator fun _ ↦ (1 : ℝ)) _] with t h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      by_cases ht : t ∈ S a <;> simp [ht]
    filter_upwards [AEEqFun.coeFn_add (BanachFunctionSpace.toL0 (α := α)
      (a • indicatorElem α E (S a) (hSm a) (hSf a))) rest, hsm, ih] with t hadd hta hF'
    rw [hadd, Pi.add_apply, hta, hF', Finset.sum_insert ha]

private noncomputable def cellSignedMeasure (hOC : IsOrderContinuous α E)
    (Λ : StrongDual ℝ E) (n : ℕ) : SignedMeasure α.Elem where
  measureOf' S := by
    classical
    exact if hS : MeasurableSet S then
      Λ (indicatorElem α E (S ∩ unitCell α n)
        (hS.inter (measurableSet_unitCell α n))
        ((measure_mono inter_subset_right).trans_lt (measure_unitCell_lt_top α n)))
    else 0
  empty' := by
    rw [dite_eq_left MeasurableSet.empty]
    have hemp : (∅ ∩ unitCell α n : Set α.Elem) = ∅ := Set.empty_inter _
    rw [indicatorElem_congr_eq _ MeasurableSet.empty _ (by simp) hemp,
      indicatorElem_empty, map_zero]
  not_measurable' _ hS := dite_eq_right hS
  m_iUnion' f hf_m hf_disj := by
    classical
    simp_rw [dite_eq_left (hf_m _), dite_eq_left (MeasurableSet.iUnion hf_m)]
    let B := unitCell α n
    have hBm : MeasurableSet B := measurableSet_unitCell α n
    have hBf : α.measure B < ⊤ := measure_unitCell_lt_top α n
    let eB : E := indicatorElem α E B hBm hBf
    let fk (k : ℕ) : Set α.Elem := f k ∩ B
    have hfk_m (k : ℕ) : MeasurableSet (fk k) := (hf_m k).inter hBm
    have hfk_f (k : ℕ) : α.measure (fk k) < ⊤ := (measure_mono inter_subset_right).trans_lt hBf
    have hfk_disj : Pairwise (Disjoint on fk) :=
      fun i j hij ↦ (hf_disj hij).mono inter_subset_left inter_subset_left
    let val (k : ℕ) : ℝ := Λ (indicatorElem α E (fk k) (hfk_m k) (hfk_f k))
    have hsub_le {S : Finset ℕ} :
        ‖indicatorElem α E (⋃ k ∈ S, fk k) (S.measurableSet_biUnion fun k _ ↦ hfk_m k)
          ((measure_mono (iUnion₂_subset fun k _ ↦ inter_subset_right)).trans_lt hBf)‖ ≤ ‖eB‖ := by
      refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
      rw [toL0_indicatorElem, toL0_indicatorElem]
      filter_upwards [AEEqFun.coeFn_mk ((⋃ k ∈ S, fk k).indicator fun _ ↦ (1 : ℝ)) _,
        AEEqFun.coeFn_mk (B.indicator fun _ ↦ (1 : ℝ)) _] with t htU htB
      rw [htU, htB]
      by_cases ht : t ∈ ⋃ k ∈ S, fk k
      · obtain ⟨k, _, htk⟩ := mem_iUnion₂.mp ht
        simp [ht, htk.2]
      · simp [ht]
    have hfin_sum (S : Finset ℕ) : (∑ k ∈ S, val k) =
        Λ (indicatorElem α E (⋃ k ∈ S, fk k) (S.measurableSet_biUnion fun k _ ↦ hfk_m k)
          ((measure_mono (iUnion₂_subset fun k _ ↦ inter_subset_right)).trans_lt hBf)) := by
      rw [indicatorElem_biUnion_finset S (fun k _ ↦ hfk_m k) (fun k _ ↦ hfk_f k)
        (fun i _ j _ hij ↦ hfk_disj hij), map_sum]
      exact (Finset.sum_attach S val).symm
    have hsumm : Summable val := by
      refine Summable.of_norm (summable_of_sum_le (fun _ ↦ norm_nonneg _)
        (c := 2 * (‖Λ‖ * ‖eB‖)) fun S ↦ ?_)
      let Sp := S.filter fun k ↦ 0 ≤ val k
      let Sn_set := S.filter fun k ↦ val k < 0
      have hsplit : (∑ k ∈ S, ‖val k‖) = (∑ k ∈ Sp, val k) + ∑ k ∈ Sn_set, (-val k) := by
        rw [← Finset.sum_filter_add_sum_filter_not S (fun k ↦ 0 ≤ val k)]
        congr 1
        · exact Finset.sum_congr rfl fun k hk ↦
            (Real.norm_eq_abs _).trans (abs_of_nonneg (Finset.mem_filter.mp hk).2)
        · refine Finset.sum_congr (by ext k; simp [Sn_set]) fun k hk ↦ ?_
          rw [Real.norm_eq_abs, abs_of_neg (Finset.mem_filter.mp hk).2]
      have hp_le : (∑ k ∈ Sp, val k) ≤ ‖Λ‖ * ‖eB‖ := by
        rw [hfin_sum Sp]
        exact (le_abs_self _).trans ((Λ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hsub_le (norm_nonneg Λ)))
      have hn_le : (∑ k ∈ Sn_set, -val k) ≤ ‖Λ‖ * ‖eB‖ := by
        rw [Finset.sum_neg_distrib, hfin_sum Sn_set]
        exact (neg_le_abs _).trans ((Λ.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hsub_le (norm_nonneg Λ)))
      linarith
    rw [hsumm.hasSum_iff_tendsto_nat]
    let tail (N : ℕ) : Set α.Elem := ⋃ k ≥ N, fk k
    have htail_m (N : ℕ) : MeasurableSet (tail N) :=
      MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hfk_m k
    have htail_sub (N : ℕ) : tail N ⊆ B :=
      iUnion₂_subset fun _ _ ↦ inter_subset_right
    have htail_f (N : ℕ) : α.measure (tail N) < ⊤ :=
      (measure_mono (htail_sub N)).trans_lt hBf
    let rem (N : ℕ) : E := indicatorElem α E (tail N) (htail_m N) (htail_f N)
    have hrem_zero : Tendsto (fun N ↦ ‖rem N‖) atTop (𝓝 0) := by
      have hpt := isOrderContinuous_def.mp hOC eB
      rw [isOrderContinuousPoint_def] at hpt
      refine hpt rem (fun N ↦ ?_) ?_
      · rw [toL0_indicatorElem, toL0_indicatorElem]
        filter_upwards [AEEqFun.coeFn_mk ((tail N).indicator fun _ ↦ (1 : ℝ)) _,
          AEEqFun.coeFn_mk (B.indicator fun _ ↦ (1 : ℝ)) _] with t htT htB
        rw [htT, htB]
        by_cases ht : t ∈ tail N
        · simp [ht, htail_sub N ht]
        · simp [ht]
      · have hall : ∀ᵐ t ∂α.measure, ∀ N : ℕ,
            BanachFunctionSpace.toL0 (α := α) (rem N) t =
              (tail N).indicator (fun _ ↦ (1 : ℝ)) t :=
          ae_all_iff.mpr fun N ↦ by
            dsimp [rem]; rw [toL0_indicatorElem]
            exact AEEqFun.coeFn_mk ((tail N).indicator fun _ ↦ (1 : ℝ)) _
        filter_upwards [hall] with t ht
        by_cases hex : ∃ k, t ∈ fk k
        · obtain ⟨k₀, htk₀⟩ := hex
          refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
          rw [ht N, Set.indicator_of_notMem]
          intro ht_tail
          obtain ⟨k, hkN, htk⟩ := mem_iUnion₂.mp ht_tail
          exact Set.disjoint_left.mp (hfk_disj (by omega : k₀ ≠ k)) htk₀ htk
        · push Not at hex
          refine tendsto_const_nhds.congr fun N ↦ ?_
          rw [ht N, Set.indicator_of_notMem]
          intro ht_tail
          obtain ⟨k, _, htk⟩ := mem_iUnion₂.mp ht_tail
          exact hex k htk
    have hsplit_N (N : ℕ) :
        indicatorElem α E ((⋃ k, f k) ∩ B)
          ((MeasurableSet.iUnion hf_m).inter hBm)
          ((measure_mono inter_subset_right).trans_lt hBf) =
          indicatorElem α E (⋃ k ∈ Finset.range N, fk k)
            ((Finset.range N).measurableSet_biUnion fun k _ ↦ hfk_m k)
            ((measure_mono (iUnion₂_subset fun k _ ↦ inter_subset_right)).trans_lt hBf) +
            rem N := by
      have hdisj_N : Disjoint (⋃ k ∈ Finset.range N, fk k) (tail N) :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ by
          obtain ⟨k₁, hk₁, htk₁⟩ := mem_iUnion₂.mp ht1
          obtain ⟨k₂, hk₂, htk₂⟩ := mem_iUnion₂.mp ht2
          exact Set.disjoint_left.mp
            (hfk_disj (ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk₁) hk₂))) htk₁ htk₂
      rw [← indicatorElem_union_disjoint _ _ _ _ hdisj_N]
      refine indicatorElem_congr_eq _ _ _ _ ?_
      ext t; simp only [mem_inter_iff, mem_iUnion, mem_union, Finset.mem_range, tail, fk]
      refine ⟨fun ⟨⟨k, htk⟩, htB⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases hk : k < N
        · exact Or.inl ⟨k, hk, htk, htB⟩
        · exact Or.inr ⟨k, not_lt.mp hk, htk, htB⟩
      · rcases h with ⟨k, _, htk, htB⟩ | ⟨k, _, htk, htB⟩ <;> exact ⟨⟨k, htk⟩, htB⟩
    have hΛ_rem : Tendsto (fun N ↦ Λ (rem N)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun N ↦ Λ.le_opNorm (rem N))
        (by simpa using hrem_zero.const_mul ‖Λ‖)
    have hsum_eq (N : ℕ) : (∑ k ∈ Finset.range N, val k) =
        Λ (indicatorElem α E ((⋃ k, f k) ∩ B) ((MeasurableSet.iUnion hf_m).inter hBm)
          ((measure_mono inter_subset_right).trans_lt hBf)) - Λ (rem N) := by
      rw [hfin_sum (Finset.range N), hsplit_N N, map_add, add_sub_cancel_right]
    simpa [hsum_eq] using tendsto_const_nhds.sub hΛ_rem

private theorem cellSignedMeasure_apply (hOC : IsOrderContinuous α E) (Λ : StrongDual ℝ E)
    (n : ℕ) {S : Set α.Elem} (hS : MeasurableSet S) :
    cellSignedMeasure hOC Λ n S =
      Λ (indicatorElem α E (S ∩ unitCell α n)
        (hS.inter (measurableSet_unitCell α n))
        ((measure_mono inter_subset_right).trans_lt (measure_unitCell_lt_top α n))) := by
  classical
  exact dite_eq_left hS

private theorem cellSignedMeasure_ac (hOC : IsOrderContinuous α E) (Λ : StrongDual ℝ E) (n : ℕ) :
    cellSignedMeasure hOC Λ n ≪ᵥ α.measure.toENNRealVectorMeasure := by
  refine VectorMeasure.AbsolutelyContinuous.mk fun S hS h0 ↦ ?_
  rw [Measure.toENNRealVectorMeasure_apply_measurable hS] at h0
  rw [cellSignedMeasure_apply hOC Λ n hS,
    indicatorElem_eq_zero_of_measure_zero _ _
      (le_antisymm ((measure_mono inter_subset_left).trans_eq h0) zero_le),
    map_zero]

/-- When $E$ is an order-continuous symmetric Banach function space on $I = [0, \alpha)$, the
canonical integral pairing `associateToDual` from any associate space $E'$ onto $E^*$ is
surjective. -/
theorem surjective_associateToDual_of_isOrderContinuous
    (hAssoc : IsAssociateSpace α E E') (hOC : IsOrderContinuous α E) :
    Function.Surjective (associateToDual hAssoc) := by
  classical
  intro Λ
  let sn (n : ℕ) : SignedMeasure α.Elem := cellSignedMeasure hOC Λ n
  have hsn_rn (n : ℕ) : α.measure.withDensityᵥ ((sn n).rnDeriv α.measure) = sn n :=
    SignedMeasure.withDensityᵥ_rnDeriv_eq (sn n) α.measure (cellSignedMeasure_ac hOC Λ n)
  let g_raw (t : α.Elem) : ℝ := (sn ⌊(t : ℝ)⌋₊).rnDeriv α.measure t
  have hg_meas : Measurable g_raw := by
    have hlim : ∀ t, Tendsto (fun K ↦ ∑ n ∈ Finset.range K,
        (unitCell α n).indicator ((sn n).rnDeriv α.measure) t) atTop (𝓝 (g_raw t)) := fun t ↦ by
      refine tendsto_atTop_of_eventually_const (i₀ := ⌊(t : ℝ)⌋₊ + 1) fun K hK ↦ ?_
      rw [Finset.sum_eq_single ⌊(t : ℝ)⌋₊]
      · exact Set.indicator_of_mem (mem_unitCell_natFloor t) _
      · intro m _ hm
        exact Set.indicator_of_notMem (fun htm ↦ hm (eq_natFloor_of_mem_unitCell htm).symm) _
      · intro hmem; exact (hmem (Finset.mem_range.mpr hK)).elim
    exact measurable_of_tendsto_metrizable
      (fun K ↦ Finset.measurable_sum _ fun n _ ↦
        ((sn n).measurable_rnDeriv α.measure).indicator (measurableSet_unitCell α n))
      (tendsto_pi_nhds.mpr hlim)
  let g : α.Elem →ₘ[α.measure] ℝ := AEEqFun.mk g_raw hg_meas.aestronglyMeasurable
  have hg_cell_int (n : ℕ) : IntegrableOn g (unitCell α n) α.measure := by
    refine ((sn n).integrable_rnDeriv α.measure).integrableOn.congr_fun_ae ?_
    filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_mk g_raw hg_meas.aestronglyMeasurable),
      ae_restrict_mem (measurableSet_unitCell α n)] with t ht htn
    rw [ht]; dsimp [g_raw]; rw [eq_natFloor_of_mem_unitCell htn]
  have hg_cell_apply (n : ℕ) {A : Set α.Elem} (hAm : MeasurableSet A) (hAsub : A ⊆ unitCell α n) :
      (∫ t in A, g t ∂α.measure) =
        Λ (indicatorElem α E A hAm
          ((measure_mono hAsub).trans_lt (measure_unitCell_lt_top α n))) := by
    have hcongr : ∀ᵐ t ∂α.measure.restrict A, g t = (sn n).rnDeriv α.measure t := by
      filter_upwards [ae_restrict_of_ae (AEEqFun.coeFn_mk g_raw hg_meas.aestronglyMeasurable),
        ae_restrict_mem hAm] with t ht htA
      rw [ht]; dsimp [g_raw]; rw [eq_natFloor_of_mem_unitCell (hAsub htA)]
    rw [integral_congr_ae hcongr,
      ← withDensityᵥ_apply ((sn n).integrable_rnDeriv α.measure) hAm,
      hsn_rn n, cellSignedMeasure_apply hOC Λ n hAm]
    congr 1
    exact indicatorElem_congr_eq _ _ _ _ (Set.inter_eq_left.mpr hAsub)
  let Sn (N : ℕ) : Set α.Elem := Subtype.val ⁻¹' Set.Iio ((N : ℝ) + 1)
  have hSn_m (N : ℕ) : MeasurableSet (Sn N) := measurable_subtype_coe measurableSet_Iio
  have hSn_f (N : ℕ) : α.measure (Sn N) < ⊤ := α.measure_preimage_Iio_lt_top _
  have hSn_eq (N : ℕ) : Sn N = ⋃ n ∈ Finset.range (N + 1), unitCell α n := by
    ext t
    simp only [Sn, unitCell_def, mem_preimage, mem_Iio, mem_iUnion, Finset.mem_range, mem_Ico]
    refine ⟨fun hlt ↦ ⟨⌊(t : ℝ)⌋₊, ?_, Nat.floor_le (α.set_subset_Ici t.2),
        Nat.lt_floor_add_one (t : ℝ)⟩,
      fun ⟨n, hn, _, htn⟩ ↦ htn.trans_le (by exact_mod_cast hn)⟩
    have : (⌊(t : ℝ)⌋₊ : ℝ) < (N : ℝ) + 1 := (Nat.floor_le (α.set_subset_Ici t.2)).trans_lt hlt
    exact_mod_cast this
  have hg_Sn_int (N : ℕ) : IntegrableOn g (Sn N) α.measure := by
    rw [hSn_eq N, integrableOn_finset_iUnion]
    exact fun n _ ↦ hg_cell_int n
  have hg_Sn_apply (N : ℕ) {A : Set α.Elem} (hAm : MeasurableSet A) (hAsub : A ⊆ Sn N) :
      (∫ t in A, g t ∂α.measure) =
        Λ (indicatorElem α E A hAm ((measure_mono hAsub).trans_lt (hSn_f N))) := by
    have hAU : A = ⋃ n ∈ Finset.range (N + 1), A ∩ unitCell α n := by
      rw [← Set.inter_iUnion₂, ← hSn_eq N, Set.inter_eq_left.mpr hAsub]
    have hdisj : ((Finset.range (N + 1) : Set ℕ)).PairwiseDisjoint (fun n ↦ A ∩ unitCell α n) :=
      fun i _ j _ hij ↦ (pairwiseDisjoint_unitCell α hij).mono inter_subset_right inter_subset_right
    have hint : IntegrableOn g A α.measure := (hg_Sn_int N).mono_set hAsub
    have hInt_lhs : (∫ t in A, g t ∂α.measure) =
        ∑ n ∈ Finset.range (N + 1), ∫ t in A ∩ unitCell α n, g t ∂α.measure := by
      conv_lhs => rw [hAU]
      exact integral_biUnion_finset (Finset.range (N + 1))
        (fun n _ ↦ hAm.inter (measurableSet_unitCell α n)) hdisj
        (fun _ _ ↦ hint.mono_set inter_subset_left)
    have hind_eq : indicatorElem α E A hAm ((measure_mono hAsub).trans_lt (hSn_f N)) =
        ∑ n ∈ (Finset.range (N + 1)).attach,
          indicatorElem α E (A ∩ unitCell α n) (hAm.inter (measurableSet_unitCell α n))
            ((measure_mono inter_subset_right).trans_lt (measure_unitCell_lt_top α n)) := by
      rw [← indicatorElem_biUnion_finset (Finset.range (N + 1))
        (fun n _ ↦ hAm.inter (measurableSet_unitCell α n))
        (fun n _ ↦ (measure_mono inter_subset_right).trans_lt (measure_unitCell_lt_top α n)) hdisj
        (hAU ▸ (measure_mono hAsub).trans_lt (hSn_f N))]
      exact indicatorElem_congr_eq _ _ _ _ hAU
    rw [hInt_lhs, hind_eq, map_sum, ← Finset.sum_attach (Finset.range (N + 1))]
    exact Finset.sum_congr rfl fun n _ ↦
      hg_cell_apply n.1 (hAm.inter (measurableSet_unitCell α n.1)) inter_subset_right
  have hsimple_pair (N : ℕ) (w : SimpleFunc α.Elem ℝ)
      (hw_supp : ∀ t ∉ Sn N, w t = 0) :
      Integrable (fun t ↦ w t * g t) α.measure ∧
        (∫ t, w t * g t ∂α.measure) =
          Λ (∑ c ∈ w.range, c • indicatorElem α E (Sn N ∩ w ⁻¹' {c})
            ((hSn_m N).inter (w.measurableSet_fiber c))
            ((measure_mono inter_subset_left).trans_lt (hSn_f N))) := by
    have hsum_w (t : α.Elem) : w t * g t =
        ∑ c ∈ w.range, (Sn N ∩ w ⁻¹' {c}).indicator (fun s ↦ c * g s) t := by
      by_cases htS : t ∈ Sn N
      · rw [Finset.sum_eq_single (w t)]
        · exact (Set.indicator_of_mem (show t ∈ Sn N ∩ w ⁻¹' {w t} from ⟨htS, rfl⟩)
            (fun s ↦ w t * g s)).symm
        · intro c _ hc
          exact Set.indicator_of_notMem
            (fun hmem : t ∈ Sn N ∩ w ⁻¹' {c} ↦ hc hmem.2.symm) _
        · intro hm; exact (hm (w.mem_range_self t)).elim
      · rw [hw_supp t htS, zero_mul]
        exact (Finset.sum_eq_zero fun c _ ↦
          Set.indicator_of_notMem (fun hmem : t ∈ Sn N ∩ w ⁻¹' {c} ↦ htS hmem.1) _).symm
    have hint_c (c : ℝ) :
        Integrable ((Sn N ∩ w ⁻¹' {c}).indicator (fun s ↦ c * g s)) α.measure := by
      rw [integrable_indicator_iff ((hSn_m N).inter (w.measurableSet_fiber c))]
      exact ((hg_Sn_int N).mono_set inter_subset_left).const_mul c
    obtain ⟨hint_all, hint_sum⟩ := integrable_and_integral_finset_sum w.range
      (fun c t ↦ (Sn N ∩ w ⁻¹' {c}).indicator (fun s ↦ c * g s) t) (fun c _ ↦ hint_c c)
    rw [funext hsum_w]
    refine ⟨hint_all, ?_⟩
    rw [hint_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [integral_indicator ((hSn_m N).inter (w.measurableSet_fiber c)), integral_const_mul,
      hg_Sn_apply N ((hSn_m N).inter (w.measurableSet_fiber c)) inter_subset_left,
      map_smul, smul_eq_mul]
  have hg_lt : associateENorm α E g < ⊤ := by
    rw [associateENorm_def]
    refine (iSup₂_le fun x hx ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := ‖Λ‖))
    let fx (t : α.Elem) : ℝ≥0∞ := ENNReal.ofReal |BanachFunctionSpace.toL0 x t|
    have hfx_m : Measurable fx := ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp (BanachFunctionSpace.toL0 x).measurable)
    classical
    have hpos_m : MeasurableSet {t : α.Elem | 0 ≤ g t} := g.measurable measurableSet_Ici
    let sgn_g : SimpleFunc α.Elem ℝ :=
      SimpleFunc.piecewise {t | 0 ≤ g t} hpos_m
        (SimpleFunc.const _ 1) (SimpleFunc.const _ (-1))
    have hsgn_abs (t : α.Elem) : |sgn_g t| = 1 := by
      change |(SimpleFunc.piecewise {t | 0 ≤ g t} hpos_m
        (SimpleFunc.const _ 1) (SimpleFunc.const _ (-1))) t| = 1
      rw [SimpleFunc.piecewise_apply]
      by_cases h : 0 ≤ g t <;> simp [h]
    have hsgn_mul (t : α.Elem) : sgn_g t * g t = |g t| := by
      change (SimpleFunc.piecewise {t | 0 ≤ g t} hpos_m
        (SimpleFunc.const _ 1) (SimpleFunc.const _ (-1))) t * g t = |g t|
      rw [SimpleFunc.piecewise_apply]
      by_cases h : 0 ≤ g t
      · simp [h, abs_of_nonneg h]
      · simp [h, abs_of_neg (not_le.mp h)]
    let wn (N : ℕ) : SimpleFunc α.Elem ℝ :=
      ((SimpleFunc.eapprox fx N).map ENNReal.toReal).restrict (Sn N) * sgn_g
    have hwn_supp (N : ℕ) : ∀ t ∉ Sn N, wn N t = 0 := fun t ht ↦ by
      change ((SimpleFunc.eapprox fx N).map ENNReal.toReal).restrict (Sn N) t * sgn_g t = 0
      rw [SimpleFunc.restrict_apply _ (hSn_m N), Set.indicator_of_notMem ht, zero_mul]
    have hwn_le (N : ℕ) (t : α.Elem) : |wn N t| ≤ |BanachFunctionSpace.toL0 x t| := by
      change |((SimpleFunc.eapprox fx N).map ENNReal.toReal).restrict (Sn N) t * sgn_g t| ≤ _
      rw [abs_mul, hsgn_abs, mul_one, SimpleFunc.restrict_apply _ (hSn_m N)]
      by_cases ht : t ∈ Sn N
      · rw [Set.indicator_of_mem ht]
        have hle := eapprox_apply_le hfx_m N t
        change |((SimpleFunc.eapprox fx N t).toReal)| ≤ _
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        simpa [fx, ENNReal.toReal_ofReal (abs_nonneg _)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      · rw [Set.indicator_of_notMem ht, abs_zero]; exact abs_nonneg _
    have hwn_nn (N : ℕ) (t : α.Elem) : 0 ≤ wn N t * g t := by
      change 0 ≤ (((SimpleFunc.eapprox fx N).map ENNReal.toReal).restrict (Sn N) t * sgn_g t) * g t
      rw [mul_assoc, hsgn_mul, SimpleFunc.restrict_apply _ (hSn_m N)]
      by_cases ht : t ∈ Sn N
      · rw [Set.indicator_of_mem ht]; exact mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)
      · rw [Set.indicator_of_notMem ht, zero_mul]
    have hwn_bound (N : ℕ) :
        ∫⁻ t, ENNReal.ofReal (wn N t * g t) ∂α.measure ≤ ENNReal.ofReal ‖Λ‖ := by
      obtain ⟨hint, hpair⟩ := hsimple_pair N (wn N) (hwn_supp N)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (hwn_nn N)), hpair]
      let xN : E := ∑ c ∈ (wn N).range, c • indicatorElem α E (Sn N ∩ wn N ⁻¹' {c})
        ((hSn_m N).inter ((wn N).measurableSet_fiber c))
        ((measure_mono inter_subset_left).trans_lt (hSn_f N))
      have hxN_le1 : ‖xN‖ ≤ 1 := by
        refine (BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) (y := x) ?_).trans hx
        filter_upwards [toL0_finset_sum_smul_indicatorElem (E := E) (wn N).range
          (fun c ↦ (hSn_m N).inter ((wn N).measurableSet_fiber c))
          (fun _ ↦ (measure_mono inter_subset_left).trans_lt (hSn_f N))] with t ht
        rw [ht]
        have hval : (∑ c ∈ (wn N).range, (Sn N ∩ wn N ⁻¹' {c}).indicator (fun _ ↦ c) t) =
            wn N t := by
          by_cases htS : t ∈ Sn N
          · rw [Finset.sum_eq_single (wn N t)]
            · exact Set.indicator_of_mem (show t ∈ Sn N ∩ wn N ⁻¹' {wn N t} from ⟨htS, rfl⟩) _
            · intro c _ hc
              exact Set.indicator_of_notMem
                (fun hmem : t ∈ Sn N ∩ wn N ⁻¹' {c} ↦ hc hmem.2.symm) _
            · intro hm; exact (hm ((wn N).mem_range_self t)).elim
          · rw [hwn_supp N t htS]
            exact Finset.sum_eq_zero fun c _ ↦
              Set.indicator_of_notMem (fun hmem : t ∈ Sn N ∩ wn N ⁻¹' {c} ↦ htS hmem.1) _
        rw [hval]
        exact hwn_le N t
      exact ENNReal.ofReal_le_ofReal ((le_abs_self (Λ xN)).trans
        ((Λ.le_opNorm xN).trans (mul_le_of_le_one_right (norm_nonneg Λ) hxN_le1)))
    have hwn_lim (t : α.Elem) :
        ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ≤
          Filter.liminf (fun N ↦ ENNReal.ofReal (wn N t * g t)) atTop := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t : ℝ)
      have ht_eapprox : Tendsto (fun N ↦ ((SimpleFunc.eapprox fx N t).toReal) * |g t|) atTop
          (𝓝 (|BanachFunctionSpace.toL0 x t| * |g t|)) := by
        refine Tendsto.mul_const |g t| ?_
        have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
          (SimpleFunc.tendsto_eapprox hfx_m t)
        have htarget : (fx t).toReal = |BanachFunctionSpace.toL0 x t| :=
          ENNReal.toReal_ofReal (abs_nonneg _)
        rw [htarget] at h1
        exact h1.congr fun _ ↦ rfl
      have ht_wn : Tendsto (fun N ↦ ENNReal.ofReal (wn N t * g t)) atTop
          (𝓝 (ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t|)) := by
        rw [abs_mul]
        refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_eapprox).congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with N hN
        have htS : t ∈ Sn N := hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hN)
        change ENNReal.ofReal (_ * _) = ENNReal.ofReal ((((SimpleFunc.eapprox fx N).map
          ENNReal.toReal).restrict (Sn N) t * sgn_g t) * g t)
        rw [mul_assoc, hsgn_mul, SimpleFunc.restrict_apply _ (hSn_m N), Set.indicator_of_mem htS]
        rfl
      exact ht_wn.liminf_eq.symm.le
    calc ∫⁻ t, ENNReal.ofReal |BanachFunctionSpace.toL0 x t * g t| ∂α.measure
        ≤ ∫⁻ t, Filter.liminf (fun N ↦ ENNReal.ofReal (wn N t * g t)) atTop ∂α.measure :=
          lintegral_mono hwn_lim
      _ ≤ Filter.liminf (fun N ↦ ∫⁻ t, ENNReal.ofReal (wn N t * g t) ∂α.measure) atTop :=
          lintegral_liminf_le fun N ↦ ENNReal.measurable_ofReal.comp
            ((wn N).measurable.mul g.measurable)
      _ ≤ ENNReal.ofReal ‖Λ‖ :=
          (Filter.liminf_le_liminf (Eventually.of_forall hwn_bound)).trans_eq (liminf_const _)
  obtain ⟨y, hy_L0⟩ := (hAssoc.1 g).mpr hg_lt
  refine ⟨y, ContinuousLinearMap.ext fun x ↦ ?_⟩
  let fx : α.Elem → ℝ := BanachFunctionSpace.toL0 x
  have hfx_m : Measurable fx := (BanachFunctionSpace.toL0 x).measurable
  let fp : α.Elem → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (max (fx t) 0)
  let fm : α.Elem → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (max (-fx t) 0)
  have hfp_m : Measurable fp := ENNReal.measurable_ofReal.comp (hfx_m.max measurable_const)
  have hfm_m : Measurable fm := ENNReal.measurable_ofReal.comp (hfx_m.neg.max measurable_const)
  let qn (N : ℕ) : SimpleFunc α.Elem ℝ :=
    ((SimpleFunc.eapprox fp N).map ENNReal.toReal -
      (SimpleFunc.eapprox fm N).map ENNReal.toReal).restrict (Sn N)
  have hqn_supp (N : ℕ) : ∀ t ∉ Sn N, qn N t = 0 := fun t ht ↦ by
    dsimp [qn]; rw [SimpleFunc.restrict_apply _ (hSn_m N), Set.indicator_of_notMem ht]
  have hqn_dom (N : ℕ) (t : α.Elem) : |qn N t| ≤ |fx t| := by
    dsimp [qn]; rw [SimpleFunc.restrict_apply _ (hSn_m N)]
    by_cases ht : t ∈ Sn N
    · rw [Set.indicator_of_mem ht]
      let gp := (SimpleFunc.eapprox fp N t).toReal
      let gm := (SimpleFunc.eapprox fm N t).toReal
      have hple : gp ≤ max (fx t) 0 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eapprox_apply_le hfp_m N t)).trans_eq
          (ENNReal.toReal_ofReal (le_max_right (fx t) 0))
      have hmle : gm ≤ max (-fx t) 0 :=
        (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eapprox_apply_le hfm_m N t)).trans_eq
          (ENNReal.toReal_ofReal (le_max_right (-fx t) 0))
      change |gp - gm| ≤ |fx t|
      rcases le_total 0 (fx t) with hp | hn
      · rw [le_antisymm (hmle.trans (by simp [hp])) ENNReal.toReal_nonneg, sub_zero,
          abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hp]
        exact hple.trans (max_eq_left hp).le
      · rw [le_antisymm (hple.trans (by simp [hn])) ENNReal.toReal_nonneg, zero_sub, abs_neg,
          abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonpos hn]
        exact hmle.trans (max_eq_left (neg_nonneg.mpr hn)).le
    · rw [Set.indicator_of_notMem ht, abs_zero]; exact abs_nonneg _
  have hqn_lim (t : α.Elem) : Tendsto (fun N ↦ qn N t) atTop (𝓝 (fx t)) := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (t : ℝ)
    have hp : Tendsto (fun N ↦ (SimpleFunc.eapprox fp N t).toReal) atTop (𝓝 (max (fx t) 0)) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
        (SimpleFunc.tendsto_eapprox hfp_m t)
      have htarget : (fp t).toReal = max (fx t) 0 :=
        ENNReal.toReal_ofReal (le_max_right (fx t) 0)
      rw [htarget] at h1
      exact h1.congr fun _ ↦ rfl
    have hm : Tendsto (fun N ↦ (SimpleFunc.eapprox fm N t).toReal) atTop (𝓝 (max (-fx t) 0)) := by
      have h1 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp
        (SimpleFunc.tendsto_eapprox hfm_m t)
      have htarget : (fm t).toReal = max (-fx t) 0 :=
        ENNReal.toReal_ofReal (le_max_right (-fx t) 0)
      rw [htarget] at h1
      exact h1.congr fun _ ↦ rfl
    have hdiff : Tendsto (fun N ↦ (SimpleFunc.eapprox fp N t).toReal -
        (SimpleFunc.eapprox fm N t).toReal) atTop (𝓝 (fx t)) := by
      simpa [max_zero_sub_max_neg_zero_eq_self] using hp.sub hm
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have htS : t ∈ Sn N := hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hN)
    dsimp [qn]; rw [SimpleFunc.restrict_apply _ (hSn_m N), Set.indicator_of_mem htS]; rfl
  let xN (N : ℕ) : E := ∑ c ∈ (qn N).range, c • indicatorElem α E (Sn N ∩ qn N ⁻¹' {c})
    ((hSn_m N).inter ((qn N).measurableSet_fiber c))
    ((measure_mono inter_subset_left).trans_lt (hSn_f N))
  have hxN_ae (N : ℕ) : ⇑(BanachFunctionSpace.toL0 (α := α) (xN N)) =ᵐ[α.measure] qn N := by
    filter_upwards [toL0_finset_sum_smul_indicatorElem (E := E) (qn N).range
      (fun c ↦ (hSn_m N).inter ((qn N).measurableSet_fiber c))
      (fun _ ↦ (measure_mono inter_subset_left).trans_lt (hSn_f N))] with t ht
    rw [ht]
    by_cases htS : t ∈ Sn N
    · rw [Finset.sum_eq_single (qn N t)]
      · exact Set.indicator_of_mem (show t ∈ Sn N ∩ qn N ⁻¹' {qn N t} from ⟨htS, rfl⟩) _
      · intro c _ hc
        exact Set.indicator_of_notMem
          (fun hmem : t ∈ Sn N ∩ qn N ⁻¹' {c} ↦ hc hmem.2.symm) _
      · intro hm; exact (hm ((qn N).mem_range_self t)).elim
    · rw [hqn_supp N t htS]
      exact Finset.sum_eq_zero fun c _ ↦
        Set.indicator_of_notMem (fun hmem : t ∈ Sn N ∩ qn N ⁻¹' {c} ↦ htS hmem.1) _
  have hxN_lim : Tendsto xN atTop (𝓝 x) :=
    hOC.tendsto_of_ae_tendsto (y := x)
      (fun N ↦ (hxN_ae N).mono fun t ht ↦ ht ▸ hqn_dom N t)
      ((ae_all_iff.mpr hxN_ae).mono fun t ht ↦ (hqn_lim t).congr fun N ↦ (ht N).symm)
  have heq_N (N : ℕ) : associateToDual hAssoc y (xN N) = Λ (xN N) := by
    rw [associateToDual_apply, hy_L0, ← (hsimple_pair N (qn N) (hqn_supp N)).2]
    exact integral_congr_ae ((hxN_ae N).mono fun t ht ↦ by dsimp only; rw [ht])
  exact tendsto_nhds_unique
    (((associateToDual hAssoc y).continuous.tendsto x).comp hxN_lim)
    (((Λ.continuous.tendsto x).comp hxN_lim).congr fun N ↦ (heq_N N).symm)

omit [IsSymmetricSpace α E] in
/-- Conversely, if `associateToDual hAssoc : E' →ₗᵢ[ℝ] StrongDual ℝ E` is surjective, then $E$ is
order continuous. -/
theorem isOrderContinuous_of_surjective_associateToDual
    (hAssoc : IsAssociateSpace α E E') (hSurj : Function.Surjective (associateToDual hAssoc)) :
    IsOrderContinuous α E := by
  rw [isOrderContinuous_def]; intro x
  rw [isOrderContinuousPoint_def]; intro xn hdom hlim
  let fn (n : ℕ) (t : α.Elem) : ℝ :=
    max 0 (min |BanachFunctionSpace.toL0 x t| (BanachFunctionSpace.toL0 (xn n) t))
  have hfn_m (n : ℕ) : Measurable (fn n) :=
    measurable_const.max ((continuous_abs.measurable.comp
      (BanachFunctionSpace.toL0 x).measurable).min (BanachFunctionSpace.toL0 (xn n)).measurable)
  have hfn_bdd (k : ℕ) (t : α.Elem) : BddAbove (Set.range fun j : ℕ ↦ fn (k + j) t) :=
    ⟨|BanachFunctionSpace.toL0 x t|, by
      rintro _ ⟨j, rfl⟩; exact max_le (abs_nonneg _) (min_le_left _ _)⟩
  let gk (k : ℕ) (t : α.Elem) : ℝ := ⨆ j : ℕ, fn (k + j) t
  have hgk_m (k : ℕ) : Measurable (gk k) := Measurable.iSup fun j ↦ hfn_m (k + j)
  have hgk_nonneg (k : ℕ) (t : α.Elem) : 0 ≤ gk k t :=
    le_ciSup_of_le (hfn_bdd k t) 0 (le_max_left _ _)
  have hgk_le_x (k : ℕ) (t : α.Elem) : gk k t ≤ |BanachFunctionSpace.toL0 x t| :=
    ciSup_le fun j ↦ max_le (abs_nonneg _) (min_le_left _ _)
  have hgk_anti : Antitone gk := fun k₁ k₂ h12 t ↦
    ciSup_le fun j ↦ by
      rw [show k₂ + j = k₁ + ((k₂ - k₁) + j) by omega]
      exact le_ciSup (hfn_bdd k₁ t) ((k₂ - k₁) + j)
  choose yk hyk_L0 _ using fun k : ℕ ↦
    BanachFunctionSpace.ideal (AEEqFun.mk (gk k) (hgk_m k).aestronglyMeasurable) x (by
      filter_upwards [AEEqFun.coeFn_mk (gk k) (hgk_m k).aestronglyMeasurable] with t ht
      rw [ht, abs_of_nonneg (hgk_nonneg k t)]; exact hgk_le_x k t)
  have hyk_ae (k : ℕ) : ⇑(BanachFunctionSpace.toL0 (yk k)) =ᵐ[α.measure] gk k := by
    rw [hyk_L0 k]; exact AEEqFun.coeFn_mk _ _
  have hxn_le_yk (k : ℕ) : ‖xn k‖ ≤ ‖yk k‖ := by
    refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
    filter_upwards [hdom k, hyk_ae k] with t hdt hyt
    rw [abs_of_nonneg hdt.1, hyt, abs_of_nonneg (hgk_nonneg k t)]
    have hfk : BanachFunctionSpace.toL0 (xn k) t = fn k t := by
      simp [fn, min_eq_right hdt.2, max_eq_right hdt.1]
    exact hfk ▸ (Nat.add_zero k ▸ le_ciSup (hfn_bdd k t) 0)
  have hyk_norm_anti : Antitone (fun k ↦ ‖yk k‖) := fun k₁ k₂ h12 ↦ by
    refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
    filter_upwards [hyk_ae k₁, hyk_ae k₂] with t ht₁ ht₂
    rw [ht₁, ht₂, abs_of_nonneg (hgk_nonneg k₂ t), abs_of_nonneg (hgk_nonneg k₁ t)]
    exact hgk_anti h12 t
  have hgk_lim : ∀ᵐ t ∂α.measure, Tendsto (fun k ↦ gk k t) atTop (𝓝 0) := by
    filter_upwards [hlim, ae_all_iff.mpr hdom] with t ht hdt
    rw [Metric.tendsto_atTop] at ht ⊢; intro ε hε
    obtain ⟨N, hN⟩ := ht (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hgk_nonneg k t)]
    have hsup : gk k t ≤ ε / 2 := ciSup_le fun j ↦ by
      have hj := hN (k + j) (Nat.le_trans hk (Nat.le_add_right k j))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdt (k + j)).1] at hj
      exact max_le (half_pos hε).le ((min_le_right _ _).trans hj.le)
    linarith
  have hweak : Tendsto (fun k ↦ toWeakSpace ℝ E (yk k)) atTop (𝓝 (toWeakSpace ℝ E 0)) := by
    refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ E).flip
      fun u₁ u₂ h ↦ by_contra fun hne ↦ by
        obtain ⟨f, hf⟩ := SeparatingDual.exists_separating_of_ne (R := ℝ) hne
        exact hf congr($h f)).mpr fun Λ ↦ ?_
    obtain ⟨y, rfl⟩ := hSurj Λ
    have hlt_y : associateENorm α E (BanachFunctionSpace.toL0 y) < ⊤ :=
      (hAssoc.1 _).mp ⟨y, rfl⟩
    change Tendsto (fun k ↦ associateToDual hAssoc y (yk k)) atTop
      (𝓝 (associateToDual hAssoc y 0))
    rw [map_zero]
    simp_rw [associateToDual_apply]
    have hzero_int : (0 : ℝ) = ∫ _ : α.Elem, (0 : ℝ) ∂α.measure :=
      (MeasureTheory.integral_zero α.Elem ℝ).symm
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence
      (fun t ↦ |BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y t|)
      (fun k ↦ (BanachFunctionSpace.toL0 (yk k)).aestronglyMeasurable.mul
        (BanachFunctionSpace.toL0 y).aestronglyMeasurable)
      (integrable_mul_of_associateENorm_lt_top hlt_y x).1.abs
      (fun k ↦ ?_) ?_
    · filter_upwards [hyk_ae k] with t hyt
      rw [Real.norm_eq_abs, abs_mul, abs_mul, hyt, abs_of_nonneg (hgk_nonneg k t)]
      exact mul_le_mul_of_nonneg_right (hgk_le_x k t) (abs_nonneg _)
    · filter_upwards [ae_all_iff.mpr hyk_ae, hgk_lim] with t hyt hgt
      simpa using (hgt.mul_const (BanachFunctionSpace.toL0 y t)).congr fun k ↦ by rw [hyt k]
  obtain ⟨s, w, hw_nonneg, hw_sum, hwn_lim⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak hweak
  let wn (n : ℕ) : E := ∑ i ∈ s n, w n i • yk (n + i)
  have hwn_ae (n : ℕ) : ⇑(BanachFunctionSpace.toL0 (α := α) (wn n)) =ᵐ[α.measure]
      fun t ↦ ∑ i ∈ s n, w n i * gk (n + i) t := by
    rw [show BanachFunctionSpace.toL0 (α := α) (wn n) =
        ∑ i ∈ s n, w n i • BanachFunctionSpace.toL0 (yk (n + i)) by simp [wn, map_sum]]
    have hsum_fn : ∀ (F : Finset ℕ),
        ⇑(∑ i ∈ F, w n i • BanachFunctionSpace.toL0 (α := α) (yk (n + i))) =ᵐ[α.measure]
          fun t ↦ ∑ i ∈ F, w n i * gk (n + i) t := by
      intro F; classical
      induction F using Finset.induction with
      | empty =>
        filter_upwards [AEEqFun.coeFn_zero (α := α.Elem) (β := ℝ) (μ := α.measure)] with t ht
        simp [ht]
      | insert a F' ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [AEEqFun.coeFn_add (w n a • BanachFunctionSpace.toL0 (yk (n + a))) _,
          AEEqFun.coeFn_smul (w n a) (BanachFunctionSpace.toL0 (yk (n + a))),
          hyk_ae (n + a), ih] with t hadd hsm hy hF'
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hy, hF', Finset.sum_insert ha]
    exact hsum_fn (s n)
  let M (n : ℕ) : ℕ := n + ∑ i ∈ s n, i
  have hyM_le (n : ℕ) : ‖yk (M n)‖ ≤ ‖wn n‖ := by
    refine BanachFunctionSpace.norm_le_of_abs_le_ae (α := α) ?_
    filter_upwards [hyk_ae (M n), hwn_ae n] with t hy hw
    have hnn : 0 ≤ ∑ i ∈ s n, w n i * gk (n + i) t :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw_nonneg _ _ hi) (hgk_nonneg _ t)
    rw [hy, hw, abs_of_nonneg (hgk_nonneg _ t), abs_of_nonneg hnn]
    calc gk (M n) t
        = ∑ i ∈ s n, w n i * gk (M n) t := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ ∑ i ∈ s n, w n i * gk (n + i) t := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left
            (hgk_anti (Nat.add_le_add_left
              (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi) n) t)
            (hw_nonneg _ _ hi)
  have hyk_zero : Tendsto (fun k ↦ ‖yk k‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp (tendsto_norm_zero.comp hwn_lim) ε hε
    refine ⟨M n, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hwn_lt : ‖wn n‖ < ε := by simpa using hn n le_rfl
    exact (hyk_norm_anti hk).trans_lt ((hyM_le n).trans_lt hwn_lt)
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hxn_le_yk hyk_zero

/-- Characterization of associate-dual surjectivity for symmetric Banach function spaces on
$I = [0, \alpha)$: `associateToDual hAssoc` is surjective onto $E^*$ if and only if $E$ is order
continuous. -/
theorem surjective_associateToDual_iff (hAssoc : IsAssociateSpace α E E') :
    Function.Surjective (associateToDual hAssoc) ↔ IsOrderContinuous α E :=
  ⟨isOrderContinuous_of_surjective_associateToDual hAssoc,
    surjective_associateToDual_of_isOrderContinuous hAssoc⟩

/-- Canonical linear isometric isomorphism $E' \simeq E^*$ between any associate space $E'$ of an
order-continuous symmetric Banach function space $E$ on $I$ and the continuous dual $E^*$. -/
noncomputable def associateDualEquiv (hAssoc : IsAssociateSpace α E E')
    (hOC : IsOrderContinuous α E) : E' ≃ₗᵢ[ℝ] StrongDual ℝ E :=
  LinearIsometryEquiv.ofSurjective (associateToDual hAssoc)
    (surjective_associateToDual_of_isOrderContinuous hAssoc hOC)

@[simp, grind =]
theorem associateDualEquiv_apply (hAssoc : IsAssociateSpace α E E') (hOC : IsOrderContinuous α E)
    (y : E') (x : E) :
    associateDualEquiv hAssoc hOC y x =
      ∫ t, BanachFunctionSpace.toL0 x t * BanachFunctionSpace.toL0 y t ∂α.measure := by
  change associateToDual hAssoc y x = _
  exact associateToDual_apply hAssoc y x

/-- When $E$ is an order-continuous symmetric Banach function space on $I$ and an associate space
$E'$ of $E$ is order continuous, the continuous dual $E^*$ has the metric approximation property
(Theorem 5.1 applied to symmetric $E'$ and transported along $E' \simeq E^*$). -/
theorem hasMetricApproximationProperty_strongDual_of_isAssociateSpace
    (hOC_E : IsOrderContinuous α E) (hAssoc : IsAssociateSpace α E E')
    (hOC_E' : IsOrderContinuous α E') :
    TauCeti.HasMetricApproximationProperty ℝ (StrongDual ℝ E) := by
  have : IsSymmetricSpace α E' := isSymmetricSpace_of_isAssociateSpace hAssoc
  exact (associateDualEquiv hAssoc hOC_E).hasMetricApproximationProperty_iff.mp
    (hasMetricApproximationProperty_of_isOrderContinuous hOC_E')

/-- Specialization of `hasMetricApproximationProperty_strongDual_of_isAssociateSpace` to the
canonical associate space `AssociateSpace α E`. -/
theorem hasMetricApproximationProperty_strongDual_of_associateSpace
    (hOC_E : IsOrderContinuous α E) (hOC_dual : IsOrderContinuous α (AssociateSpace α E)) :
    TauCeti.HasMetricApproximationProperty ℝ (StrongDual ℝ E) :=
  hasMetricApproximationProperty_strongDual_of_isAssociateSpace hOC_E
    (isAssociateSpace_associateSpace α E) hOC_dual

end OrderContinuousDuality

end Papers.arxiv_2112_00349
