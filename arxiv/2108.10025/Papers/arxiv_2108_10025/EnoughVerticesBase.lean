module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pinaki Mandal and Souvik Roy,
"On percolation in a generalized backbend process", arXiv:2108.10025 (v1),
https://arxiv.org/abs/2108.10025. Original paper copyright (c) 2021 Pinaki Mandal
and Souvik Roy, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10025.ClusterProps

import PaperLib.Probability.Percolation.BernoulliProduct
import PaperLib.Probability.Percolation.CorrelationInequality

/-!
# Orthant Splitting, First-Exit Cut Extinction, and Slab-Level Survival (Claim A.1)

This module provides the finite-intersection FKG/symmetry infrastructure and the stopping-time
cut-extinction machinery needed for the boundary vertex lemmas:
- **Section 1**: Measurability, upper/lower-set monotonicity, and `DependsOnEdges` invariance for
  cluster-cardinality events on both arbitrary (via `Set.encard`) and finite (via `Set.ncard`)
  target sets; finite-product Harris–FKG inequalities; hyperoctahedral symmetry invariance on top
  and lateral face orthants; and generic FKG orthant splitting.
- **Section 2**: First-exit path decomposition (`exists_first_exit_step`), boundary exit edges
  out of `bccCylBox`, unified geometric-decay cut extinction along monotone regions, and
  almost-everywhere exhaustion (`exists_index_measureReal_gt_of_inf_bad_eq_zero`).
- **Section 3**: **Claim A.1** (`claim_survives_prob_zero_case1`), proving that in Case 1
  ($\theta^\beta_{\mathbb{S}_t}(p) = 0$ for all $t > 0$, $p < 1$), conditional on infinite
  half-space survival, the level intersections $C^\beta_{\mathbb{S}_t}(D^*) \cap T(\infty, t)$
  have size $< N$ at only finitely many levels $t$ almost surely.

## Main declarations

- `measurableSet_encard_ge_bccBackbendCluster`, `measurableSet_ncard_ge_bccBackbendCluster`,
  `isUpperSet_ncard_ge_bccBackbendCluster`, `dependsOnEdges_ncard_ge_bccBackbendCluster`:
  measurability, monotonicity, and edge-dependence of cluster-intersection counts.
- `prod_bondMeasure_real_le_inter_of_isUpperSet`,
  `prod_bondMeasure_real_le_inter_of_isLowerSet`, `bondMeasure_real_orthant_split_lt`,
  `bondMeasure_real_bccTopOrthant_ge_of_bccTopFace_lt`,
  `bondMeasure_real_bccPosSideOrthant_ge_of_bccSideFace_lt`: FKG product and orthant splitting.
- `exists_first_exit_step`, `exists_exit_bccCylBox`,
  `bondMeasure_real_survive_and_inf_bad_eq_zero`,
  `exists_index_measureReal_gt_of_inf_bad_eq_zero`: unified geometric-decay cut extinction.
- `claim_survives_prob_zero_case1`: Claim A.1.

## Source correspondence

Corresponds to Pinaki Mandal and Souvik Roy, *"On percolation in a generalized backbend process"*,
`arXiv:2108.10025v1`:
- `\label{claim survives prob 0 case 1}`: `claim_survives_prob_zero_case1`.
- `\label{appendix Proof of lemma enough vertices case 1}`: orthant FKG/symmetry splitting and
  stopping-time cut-extinction machinery.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_10025

open MeasureTheory ProbabilityTheory SimpleGraph Filter Topology unitInterval
open scoped ENNReal ProbabilityTheory

/-! ### 1. Cardinality Events, FKG Products, Symmetries, and Orthant Splitting -/

section CardinalityAndOrthantSplitting

theorem finite_bccTopFace (d l t : ℕ) : (bccTopFace d l t).Finite :=
  (finite_bccCylBox d l t).subset fun _ hx ↦ (mem_bccTopFace_iff.mp hx).1

theorem finite_bccSideFace (d l t : ℕ) : (bccSideFace d l t).Finite :=
  (finite_bccCylBox d l t).subset fun _ hx ↦ (mem_bccSideFace_iff.mp hx).1

theorem finite_bccPosSideFace (d l t : ℕ) : (bccPosSideFace d l t).Finite :=
  (finite_bccSideFace d l t).subset fun _ hx ↦ (mem_bccPosSideFace_iff.mp hx).1

theorem finite_bccTopOrthant {d : ℕ} (u : Fin (d - 1) → Bool) (l t : ℕ) :
    (bccTopOrthant u l t).Finite :=
  (finite_bccTopFace d l t).subset fun _ hx ↦ (mem_bccTopOrthant_iff.mp hx).1

theorem finite_bccPosSideOrthant {d : ℕ} (v : Fin (d - 2) → Bool) (l t : ℕ) :
    (bccPosSideOrthant v l t).Finite :=
  (finite_bccPosSideFace d l t).subset fun _ hx ↦ (mem_bccPosSideOrthant_iff.mp hx).1

theorem finite_bccTopFace_union_bccSideFace (d l t : ℕ) :
    (bccTopFace d l t ∪ bccSideFace d l t).Finite :=
  (finite_bccTopFace d l t).union (finite_bccSideFace d l t)

theorem le_encard_inter_iff {α : Type*} {C L : Set α} (n : ℕ) :
    (n : ℕ∞) ≤ (C ∩ L).encard ↔
      ∃ T : Finset α, (T : Set α) ⊆ L ∧ T.card = n ∧ ∀ x ∈ T, x ∈ C := by
  classical
  constructor
  · intro hn
    by_cases hfin : (C ∩ L).Finite
    · have hle : n ≤ hfin.toFinset.card := by
        rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_le] at hn
        exact hn
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hle
      have hT_set : (T : Set α) ⊆ C ∩ L := by
        intro x hx
        exact hfin.mem_toFinset.mp (hTsub hx)
      exact ⟨T, fun x hx ↦ (hT_set hx).2, hTcard, fun x hx ↦ (hT_set hx).1⟩
    · obtain ⟨t, ht_sub, ht_fin, ht_card⟩ := Set.Infinite.exists_subset_ncard_eq hfin n
      refine ⟨ht_fin.toFinset, fun x hx ↦ (ht_sub (ht_fin.mem_toFinset.mp hx)).2,
        ?_, fun x hx ↦ (ht_sub (ht_fin.mem_toFinset.mp hx)).1⟩
      simpa [Set.ncard_eq_toFinset_card _ ht_fin] using ht_card
  · rintro ⟨T, hTL, rfl, hTC⟩
    have hsub : (T : Set α) ⊆ C ∩ L := fun x hx ↦ ⟨hTC x (Finset.mem_coe.mp hx), hTL hx⟩
    simpa [Set.encard_coe_eq_coe_finsetCard] using Set.encard_mono hsub

theorem le_ncard_inter_iff {α : Type*} {C S : Set α} (hS : S.Finite) (n : ℕ) :
    n ≤ (C ∩ S).ncard ↔ (n : ℕ∞) ≤ (C ∩ S).encard := by
  have hfin : (C ∩ S).Finite := hS.inter_of_right C
  rw [hfin.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hfin, Nat.cast_le]

private lemma encard_ge_set_eq {d : ℕ} (β : BackbendSeq) (V D L : Set (BCCVertex d)) (n : ℕ) :
    {ω : BCCBondConfig d | (n : ℕ∞) ≤ (bccBackbendCluster ω β V D ∩ L).encard} =
      ⋃ T : {T : Finset (BCCVertex d) // (T : Set (BCCVertex d)) ⊆ L ∧ T.card = n},
        ⋂ x ∈ T.1, {ω : BCCBondConfig d | x ∈ bccBackbendCluster ω β V D} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Subtype.exists]
  exact (le_encard_inter_iff n).trans
    ⟨fun ⟨T, hTL, hTcard, hTC⟩ ↦ ⟨T, ⟨hTL, hTcard⟩, hTC⟩,
     fun ⟨T, ⟨hTL, hTcard⟩, hTC⟩ ↦ ⟨T, hTL, hTcard, hTC⟩⟩

theorem measurableSet_encard_ge_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D L : Set (BCCVertex d)) (n : ℕ) :
    MeasurableSet {ω : BCCBondConfig d | (n : ℕ∞) ≤ (bccBackbendCluster ω β V D ∩ L).encard} := by
  rw [encard_ge_set_eq]
  exact MeasurableSet.iUnion fun T ↦ Finset.measurableSet_biInter T.1 fun x _ ↦
    measurableSet_mem_bccBackbendCluster β V D x

theorem measurableSet_encard_lt_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D L : Set (BCCVertex d)) (n : ℕ) :
    MeasurableSet {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ L).encard < (n : ℕ∞)} := by
  rw [show {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ L).encard < (n : ℕ∞)} =
      {ω : BCCBondConfig d | (n : ℕ∞) ≤ (bccBackbendCluster ω β V D ∩ L).encard}ᶜ by
    ext; simp]
  exact (measurableSet_encard_ge_bccBackbendCluster β V D L n).compl

theorem isUpperSet_encard_ge_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D L : Set (BCCVertex d)) (n : ℕ) :
    IsUpperSet {ω : BCCBondConfig d | (n : ℕ∞) ≤ (bccBackbendCluster ω β V D ∩ L).encard} := by
  rw [encard_ge_set_eq]
  exact isUpperSet_iUnion fun T ↦ isUpperSet_iInter₂ fun x _ ↦
    isUpperSet_mem_bccBackbendCluster β V D x

theorem isLowerSet_encard_lt_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D L : Set (BCCVertex d)) (n : ℕ) :
    IsLowerSet {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ L).encard < (n : ℕ∞)} := by
  rw [show {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ L).encard < (n : ℕ∞)} =
      {ω : BCCBondConfig d | (n : ℕ∞) ≤ (bccBackbendCluster ω β V D ∩ L).encard}ᶜ by
    ext; simp]
  exact (isUpperSet_encard_ge_bccBackbendCluster β V D L n).compl

theorem dependsOnEdges_encard_ge_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D L : Set (BCCVertex d)) (n : ℕ) :
    DependsOnEdges (bccVertexEdges V)
      {ω : BCCBondConfig d | (n : ℕ∞) ≤ (bccBackbendCluster ω β V D ∩ L).encard} := by
  rw [encard_ge_set_eq]
  exact DependsOnEdges.iUnion fun T ↦ DependsOnEdges.iInter fun x ↦
    DependsOnEdges.iInter fun _ ↦ dependsOnEdges_mem_bccBackbendCluster β V D x

theorem dependsOnEdges_encard_lt_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D L : Set (BCCVertex d)) (n : ℕ) :
    DependsOnEdges (bccVertexEdges V)
      {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ L).encard < (n : ℕ∞)} := by
  rw [show {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ L).encard < (n : ℕ∞)} =
      {ω : BCCBondConfig d | (n : ℕ∞) ≤ (bccBackbendCluster ω β V D ∩ L).encard}ᶜ by
    ext; simp]
  exact (dependsOnEdges_encard_ge_bccBackbendCluster β V D L n).compl

theorem measurableSet_ncard_ge_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) {S : Set (BCCVertex d)} (hS : S.Finite) (n : ℕ) :
    MeasurableSet {ω : BCCBondConfig d | n ≤ (bccBackbendCluster ω β V D ∩ S).ncard} := by
  simpa only [le_ncard_inter_iff hS] using measurableSet_encard_ge_bccBackbendCluster β V D S n

theorem measurableSet_ncard_lt_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) {S : Set (BCCVertex d)} (hS : S.Finite) (n : ℕ) :
    MeasurableSet {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ S).ncard < n} := by
  rw [show {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ S).ncard < n} =
      {ω : BCCBondConfig d | n ≤ (bccBackbendCluster ω β V D ∩ S).ncard}ᶜ by ext; simp]
  exact (measurableSet_ncard_ge_bccBackbendCluster β V D hS n).compl

theorem isUpperSet_ncard_ge_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) {S : Set (BCCVertex d)} (hS : S.Finite) (n : ℕ) :
    IsUpperSet {ω : BCCBondConfig d | n ≤ (bccBackbendCluster ω β V D ∩ S).ncard} := by
  simpa only [le_ncard_inter_iff hS] using isUpperSet_encard_ge_bccBackbendCluster β V D S n

theorem isLowerSet_ncard_lt_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) {S : Set (BCCVertex d)} (hS : S.Finite) (n : ℕ) :
    IsLowerSet {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ S).ncard < n} := by
  rw [show {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ S).ncard < n} =
      {ω : BCCBondConfig d | n ≤ (bccBackbendCluster ω β V D ∩ S).ncard}ᶜ by ext; simp]
  exact (isUpperSet_ncard_ge_bccBackbendCluster β V D hS n).compl

theorem dependsOnEdges_ncard_ge_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) {S : Set (BCCVertex d)} (hS : S.Finite) (n : ℕ) :
    DependsOnEdges (bccVertexEdges V)
      {ω : BCCBondConfig d | n ≤ (bccBackbendCluster ω β V D ∩ S).ncard} := by
  simpa only [le_ncard_inter_iff hS] using dependsOnEdges_encard_ge_bccBackbendCluster β V D S n

theorem dependsOnEdges_ncard_lt_bccBackbendCluster {d : ℕ} (β : BackbendSeq)
    (V D : Set (BCCVertex d)) {S : Set (BCCVertex d)} (hS : S.Finite) (n : ℕ) :
    DependsOnEdges (bccVertexEdges V)
      {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ S).ncard < n} := by
  rw [show {ω : BCCBondConfig d | (bccBackbendCluster ω β V D ∩ S).ncard < n} =
      {ω : BCCBondConfig d | n ≤ (bccBackbendCluster ω β V D ∩ S).ncard}ᶜ by ext; simp]
  exact (dependsOnEdges_ncard_ge_bccBackbendCluster β V D hS n).compl

/-- Finite-family Harris–FKG inequality for upper sets under `bondMeasure p`. -/
theorem prod_bondMeasure_real_le_inter_of_isUpperSet {d : ℕ} {α : Type*} (s : Finset α)
    {A : α → Set (BCCBondConfig d)} (hA : ∀ i ∈ s, IsUpperSet (A i))
    (hmA : ∀ i ∈ s, MeasurableSet (A i)) (p : unitInterval) :
    ∏ i ∈ s, ((bccGraph d).bondMeasure p).real (A i) ≤
      ((bccGraph d).bondMeasure p).real (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hAa : IsUpperSet (A a) := hA a (Finset.mem_insert_self a t)
    have hmAa : MeasurableSet (A a) := hmA a (Finset.mem_insert_self a t)
    have hAt : ∀ i ∈ t, IsUpperSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hmAt : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hmA i (Finset.mem_insert_of_mem hi)
    have hUt : IsUpperSet (⋂ i ∈ t, A i) := isUpperSet_iInter₂ hAt
    have hmUt : MeasurableSet (⋂ i ∈ t, A i) := Finset.measurableSet_biInter t hmAt
    have hfkg := bernoulliProdMeasure_real_mul_le_inter_of_isUpperSet
      (fun _ : (bccGraph d).edgeSet ↦ p) hAa hUt hmAa hmUt
    rw [← bernoulliHomMeasure_def, ← bondMeasure_def] at hfkg
    rw [Finset.prod_insert hat, Finset.set_biInter_insert]
    exact (mul_le_mul_of_nonneg_left (ih hAt hmAt) measureReal_nonneg).trans hfkg

/-- Finite-family Harris–FKG inequality for lower sets under `bondMeasure p`. -/
theorem prod_bondMeasure_real_le_inter_of_isLowerSet {d : ℕ} {α : Type*} (s : Finset α)
    {A : α → Set (BCCBondConfig d)} (hA : ∀ i ∈ s, IsLowerSet (A i))
    (hmA : ∀ i ∈ s, MeasurableSet (A i)) (p : unitInterval) :
    ∏ i ∈ s, ((bccGraph d).bondMeasure p).real (A i) ≤
      ((bccGraph d).bondMeasure p).real (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hAa : IsLowerSet (A a) := hA a (Finset.mem_insert_self a t)
    have hmAa : MeasurableSet (A a) := hmA a (Finset.mem_insert_self a t)
    have hAt : ∀ i ∈ t, IsLowerSet (A i) := fun i hi ↦ hA i (Finset.mem_insert_of_mem hi)
    have hmAt : ∀ i ∈ t, MeasurableSet (A i) := fun i hi ↦ hmA i (Finset.mem_insert_of_mem hi)
    have hUt : IsLowerSet (⋂ i ∈ t, A i) := isLowerSet_iInter₂ hAt
    have hmUt : MeasurableSet (⋂ i ∈ t, A i) := Finset.measurableSet_biInter t hmAt
    have hfkg := bernoulliProdMeasure_real_mul_le_inter_of_isLowerSet
      (fun _ : (bccGraph d).edgeSet ↦ p) hAa hUt hmAa hmUt
    rw [← bernoulliHomMeasure_def, ← bondMeasure_def] at hfkg
    rw [Finset.prod_insert hat, Finset.set_biInter_insert]
    exact (mul_le_mul_of_nonneg_left (ih hAt hmAt) measureReal_nonneg).trans hfkg

private lemma bccBackbendCluster_inter_image_iso {d : ℕ} (φ : bccGraph d ≃g bccGraph d)
    (hφ : ∀ z, bccLastCoord d (φ z) = bccLastCoord d z) (ω : BCCBondConfig d) (β : BackbendSeq)
    {V D S : Set (BCCVertex d)} (hV : φ '' V = V) (hD : φ '' D = D) :
    (bccBackbendCluster (bccBondIsoMap φ ω) β V D ∩ S).ncard =
      (bccBackbendCluster ω β V D ∩ (φ '' S)).ncard := by
  have himg : φ '' (bccBackbendCluster (bccBondIsoMap φ ω) β V D ∩ S) =
      bccBackbendCluster ω β V D ∩ (φ '' S) := by
    rw [bccBackbendCluster_bccBondIsoMap φ hφ ω β V D, hV, hD]
    ext y
    simp only [Set.mem_image, Set.mem_inter_iff]
    constructor
    · rintro ⟨x, ⟨⟨z, hz, hzx⟩, hxS⟩, rfl⟩
      exact ⟨by simpa [← hzx] using hz, ⟨x, hxS, rfl⟩⟩
    · rintro ⟨hyC, x, hxS, rfl⟩
      exact ⟨x, ⟨⟨φ x, hyC, φ.symm_apply_apply x⟩, hxS⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

/-- Invariance of cluster-cardinality lower/upper probabilities under vertical-preserving graph
automorphisms fixing `V` and `D`. -/
theorem bondMeasure_real_ncard_lt_of_iso {d : ℕ} (φ : bccGraph d ≃g bccGraph d)
    (hφ : ∀ z, bccLastCoord d (φ z) = bccLastCoord d z) (β : BackbendSeq)
    {V D S : Set (BCCVertex d)} (hV : φ '' V = V) (hD : φ '' D = D) (hS : S.Finite)
    (M : ℕ) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β V D ∩ (φ '' S)).ncard < M} =
      ((bccGraph d).bondMeasure p).real {ω | (bccBackbendCluster ω β V D ∩ S).ncard < M} := by
  have hpre : bccBondIsoMap φ ⁻¹' {ω | (bccBackbendCluster ω β V D ∩ S).ncard < M} =
      {ω | (bccBackbendCluster ω β V D ∩ (φ '' S)).ncard < M} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      bccBackbendCluster_inter_image_iso φ hφ ω β hV hD]
  rw [← hpre, ← map_measureReal_apply (measurable_bccBondIsoMap φ)
    (measurableSet_ncard_lt_bccBackbendCluster β V D hS M), map_bccBondIsoMap_bondMeasure]

theorem bondMeasure_real_ncard_lt_bccTopOrthant_eq {d : ℕ} (u₁ u₂ : Fin (d - 1) → Bool)
    (β : BackbendSeq) (r l t M : ℕ) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
          bccTopOrthant u₂ l t).ncard < M} =
      ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
          bccTopOrthant u₁ l t).ncard < M} := by
  let sgn : Fin (d - 1) → Bool := fun i ↦ xor (u₁ i) (u₂ i)
  rw [← bccSpatialFlipIso_image_bccTopOrthant u₁ u₂ l t]
  exact bondMeasure_real_ncard_lt_of_iso (bccSpatialFlipIso sgn)
    (bccLastCoord_bccSpatialFlipIso sgn) β (bccSpatialFlipIso_image_bccCylBox sgn l t)
    (bccSpatialFlipIso_image_bccSeedBox sgn r) (finite_bccTopOrthant u₁ l t) M p

theorem bondMeasure_real_ncard_lt_bccPosSideOrthant_image_eq {d : ℕ} (hd : 2 ≤ d)
    (k : Fin (d - 1)) (s : Bool) (v v₀ : Fin (d - 2) → Bool)
    (β : BackbendSeq) (r l t M : ℕ) (p : unitInterval) :
    ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
          ((fun z ↦ bccSpatialSwapIso (Equiv.swap k ⟨d - 2, by omega⟩)
            (bccSpatialFlipIso (fun j ↦ if j = ⟨d - 2, by omega⟩ then s else false) z)) ''
            bccPosSideOrthant v l t)).ncard < M} =
      ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
          bccPosSideOrthant v₀ l t).ncard < M} := by
  let π := Equiv.swap k ⟨d - 2, by omega⟩
  let sgn₁ : Fin (d - 1) → Bool := fun j ↦ if j = ⟨d - 2, by omega⟩ then s else false
  let sgn₂ : Fin (d - 1) → Bool :=
    fun i ↦ if h : i.1 < d - 2 then xor (v₀ ⟨i.1, h⟩) (v ⟨i.1, h⟩) else false
  have hcomp :
      (fun z ↦ bccSpatialSwapIso π (bccSpatialFlipIso sgn₁ z)) '' bccPosSideOrthant v l t =
        (bccSpatialSwapIso π) '' ((bccSpatialFlipIso sgn₁) '' bccPosSideOrthant v l t) := by
    change (⇑(bccSpatialSwapIso π) ∘ ⇑(bccSpatialFlipIso sgn₁)) '' bccPosSideOrthant v l t = _
    rw [Set.image_comp]
  rw [hcomp,
    bondMeasure_real_ncard_lt_of_iso (bccSpatialSwapIso π) (bccLastCoord_bccSpatialSwapIso π) β
      (bccSpatialSwapIso_image_bccCylBox π l t) (bccSpatialSwapIso_image_bccSeedBox π r)
      ((finite_bccPosSideOrthant v l t).image _) M p,
    bondMeasure_real_ncard_lt_of_iso (bccSpatialFlipIso sgn₁)
      (bccLastCoord_bccSpatialFlipIso sgn₁) β (bccSpatialFlipIso_image_bccCylBox sgn₁ l t)
      (bccSpatialFlipIso_image_bccSeedBox sgn₁ r) (finite_bccPosSideOrthant v l t) M p,
    ← bccSpatialFlipIso_image_bccPosSideOrthant hd v₀ v l t]
  exact bondMeasure_real_ncard_lt_of_iso (bccSpatialFlipIso sgn₂)
    (bccLastCoord_bccSpatialFlipIso sgn₂) β (bccSpatialFlipIso_image_bccCylBox sgn₂ l t)
    (bccSpatialFlipIso_image_bccSeedBox sgn₂ r) (finite_bccPosSideOrthant v₀ l t) M p

private lemma ncard_iUnion_le_sum {α β : Type*} [Fintype α] {S : α → Set β}
    (hS : ∀ a, (S a).Finite) : (⋃ a, S a).ncard ≤ ∑ a : α, (S a).ncard := by
  classical
  have hU : (⋃ a, S a).Finite := Set.finite_iUnion hS
  have hsub : hU.toFinset ⊆ Finset.univ.biUnion fun a ↦ (hS a).toFinset := by
    intro x hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hU.mem_toFinset.mp hx)
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, (hS a).mem_toFinset.mpr ha⟩
  rw [Set.ncard_eq_toFinset_card _ hU]
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  exact Finset.sum_le_sum fun a _ ↦ by rw [Set.ncard_eq_toFinset_card _ (hS a)]

/-- **FKG orthant splitting**: if `U = ⋃ a, S a` over a nonempty finite type `α`, all events
`{|C ∩ S a| < M}` have equal probability `q`, and `P(|C ∩ U| < |α| * M) < c ^ |α|` with
`0 ≤ c`, then `q < c`. -/
theorem bondMeasure_real_orthant_split_lt {d : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (β : BackbendSeq) (V D U : Set (BCCVertex d)) (S : α → Set (BCCVertex d))
    (hS : ∀ a, (S a).Finite) (hU : U = ⋃ a, S a) (p : unitInterval) (M : ℕ) {q c : ℝ}
    (hc : 0 ≤ c)
    (hq : ∀ a, ((bccGraph d).bondMeasure p).real
      {ω | (bccBackbendCluster ω β V D ∩ S a).ncard < M} = q)
    (hlt : ((bccGraph d).bondMeasure p).real
      {ω | (bccBackbendCluster ω β V D ∩ U).ncard < Fintype.card α * M} <
        c ^ Fintype.card α) :
    q < c := by
  let μ := (bccGraph d).bondMeasure p
  let A : α → Set (BCCBondConfig d) := fun a ↦
    {ω | (bccBackbendCluster ω β V D ∩ S a).ncard < M}
  have hU_fin : U.Finite := hU ▸ Set.finite_iUnion hS
  have hsub : (⋂ a ∈ (Finset.univ : Finset α), A a) ⊆
      {ω | (bccBackbendCluster ω β V D ∩ U).ncard < Fintype.card α * M} := by
    intro ω hω
    simp only [Set.mem_iInter, Finset.mem_univ, true_implies, A, Set.mem_ofPred_eq] at hω
    have hsplit :
        bccBackbendCluster ω β V D ∩ U = ⋃ a : α, (bccBackbendCluster ω β V D ∩ S a) := by
      rw [hU, Set.inter_iUnion]
    have hcard_le : (bccBackbendCluster ω β V D ∩ U).ncard ≤
        ∑ a : α, (bccBackbendCluster ω β V D ∩ S a).ncard := by
      rw [hsplit]
      exact ncard_iUnion_le_sum fun a ↦ (hS a).inter_of_right _
    have hsum_lt : (∑ a : α, (bccBackbendCluster ω β V D ∩ S a).ncard) < ∑ _a : α, M :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hω a
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_lt
    exact hcard_le.trans_lt hsum_lt
  have hfkg := prod_bondMeasure_real_le_inter_of_isLowerSet (Finset.univ : Finset α)
    (fun a _ ↦ isLowerSet_ncard_lt_bccBackbendCluster β V D (hS a) M)
    (fun a _ ↦ measurableSet_ncard_lt_bccBackbendCluster β V D (hS a) M) p
  have hprod_eq : ∏ a ∈ (Finset.univ : Finset α), μ.real (A a) = q ^ Fintype.card α := by
    simp [μ, A, hq]
  have hmono := measureReal_mono (μ := μ) hsub (measure_ne_top μ _)
  have hpow : q ^ Fintype.card α < c ^ Fintype.card α := by
    calc q ^ Fintype.card α
        = ∏ a ∈ (Finset.univ : Finset α), μ.real (A a) := hprod_eq.symm
      _ ≤ μ.real (⋂ a ∈ (Finset.univ : Finset α), A a) := hfkg
      _ ≤ μ.real {ω | (bccBackbendCluster ω β V D ∩ U).ncard < Fintype.card α * M} := hmono
      _ < c ^ Fintype.card α := hlt
  have hq0 : 0 ≤ q := by rw [← hq (Classical.arbitrary α)]; exact measureReal_nonneg
  by_contra! hle
  have := pow_le_pow_left₀ hc hle (Fintype.card α)
  linarith

theorem two_mul_pred_mul_pow_sub_two {d : ℕ} (hd : 2 ≤ d) :
    2 * (d - 1) * 2 ^ (d - 2) = (d - 1) * 2 ^ (d - 1) := by
  have hexp : d - 1 = (d - 2) + 1 := by omega
  rw [hexp, pow_succ]; ring

theorem bondMeasure_real_bccTopOrthant_ge_of_bccTopFace_lt {d : ℕ}
    (β : BackbendSeq) (r l t M : ℕ) (p : unitInterval) {c : ℝ} (hc : 0 ≤ c)
    (hlt : ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
          bccTopFace d l t).ncard < 2 ^ (d - 1) * M} < c ^ (2 ^ (d - 1))) :
    ∀ u : Fin (d - 1) → Bool,
      1 - c < ((bccGraph d).bondMeasure p).real
        {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
          bccTopOrthant u l t).ncard} := by
  intro u
  have hcard : Fintype.card (Fin (d - 1) → Bool) = 2 ^ (d - 1) := by simp
  have hsplit : ((bccGraph d).bondMeasure p).real
      {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
        bccTopOrthant u l t).ncard < M} < c := by
    refine bondMeasure_real_orthant_split_lt β (bccCylBox d l t) (bccSeedBox d r)
      (bccTopFace d l t) (fun u' ↦ bccTopOrthant u' l t) (fun u' ↦ finite_bccTopOrthant u' l t)
      (bccTopFace_eq_iUnion_bccTopOrthant d l t) p M hc ?_ (hcard ▸ hlt)
    intro u'
    exact bondMeasure_real_ncard_lt_bccTopOrthant_eq u u' β r l t M p
  have hcompl := probReal_compl_eq_one_sub
    (μ := (bccGraph d).bondMeasure p)
    (measurableSet_ncard_ge_bccBackbendCluster β (bccCylBox d l t) (bccSeedBox d r)
      (finite_bccTopOrthant u l t) M)
  have hcompl_eq : ({ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
      bccTopOrthant u l t).ncard} : Set (BCCBondConfig d))ᶜ =
      {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
        bccTopOrthant u l t).ncard < M} := by
    ext ω; simp
  rw [hcompl_eq] at hcompl
  linarith

theorem bondMeasure_real_bccPosSideOrthant_ge_of_bccSideFace_lt {d : ℕ} (hd : 2 ≤ d)
    (β : BackbendSeq) (r l t M : ℕ) (p : unitInterval) {c : ℝ} (hc : 0 ≤ c)
    (hlt : ((bccGraph d).bondMeasure p).real
        {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
          bccSideFace d l t).ncard < (d - 1) * 2 ^ (d - 1) * M} <
        c ^ ((d - 1) * 2 ^ (d - 1))) :
    ∀ v : Fin (d - 2) → Bool,
      1 - c < ((bccGraph d).bondMeasure p).real
        {ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
          bccPosSideOrthant v l t).ncard} := by
  intro v
  let α := Fin (d - 1) × Bool × (Fin (d - 2) → Bool)
  have : Nonempty α := ⟨⟨⟨0, by omega⟩, true, fun _ ↦ true⟩⟩
  have hcard : Fintype.card α = (d - 1) * 2 ^ (d - 1) := by
    simp only [α, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
    have hmul : (d - 1) * (2 * 2 ^ (d - 2)) = 2 * (d - 1) * 2 ^ (d - 2) := by ring
    rw [hmul, two_mul_pred_mul_pow_sub_two hd]
  let S : α → Set (BCCVertex d) := fun ⟨k, s, v'⟩ ↦
    (fun z ↦ bccSpatialSwapIso (Equiv.swap k ⟨d - 2, by omega⟩)
      (bccSpatialFlipIso (fun j ↦ if j = ⟨d - 2, by omega⟩ then s else false) z)) ''
      bccPosSideOrthant v' l t
  have hU : bccSideFace d l t = ⋃ a : α, S a := by
    rw [bccSideFace_eq_iUnion_bccPosSideOrthant_images hd l t]
    ext x
    simp [α, S]
  have hsplit : ((bccGraph d).bondMeasure p).real
      {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
        bccPosSideOrthant v l t).ncard < M} < c := by
    refine bondMeasure_real_orthant_split_lt β (bccCylBox d l t) (bccSeedBox d r)
      (bccSideFace d l t) S (fun ⟨_, _, v'⟩ ↦ (finite_bccPosSideOrthant v' l t).image _) hU p M
      hc ?_ (hcard ▸ hlt)
    rintro ⟨k, s, v'⟩
    exact bondMeasure_real_ncard_lt_bccPosSideOrthant_image_eq hd k s v' v β r l t M p
  have hcompl := probReal_compl_eq_one_sub
    (μ := (bccGraph d).bondMeasure p)
    (measurableSet_ncard_ge_bccBackbendCluster β (bccCylBox d l t) (bccSeedBox d r)
      (finite_bccPosSideOrthant v l t) M)
  have hcompl_eq : ({ω | M ≤ (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
      bccPosSideOrthant v l t).ncard} : Set (BCCBondConfig d))ᶜ =
      {ω | (bccBackbendCluster ω β (bccCylBox d l t) (bccSeedBox d r) ∩
        bccPosSideOrthant v l t).ncard < M} := by
    ext ω; simp
  rw [hcompl_eq] at hcompl
  linarith

end CardinalityAndOrthantSplitting

/-! ### 2. First-Exit Step and Unified Geometric-Decay Cut Extinction -/

section FirstExitAndCutExtinction

theorem IsOpenBackbendPathFromTo.mono_set_mem {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {V₀ V₁ : Set (BCCVertex d)} {x y : BCCVertex d} {π : List (BCCVertex d)}
    (h : IsOpenBackbendPathFromTo ω β V₁ x y π) (hmem : ∀ u ∈ π, u ∈ V₀) :
    IsOpenBackbendPathFromTo ω β V₀ x y π := by
  obtain ⟨hback, hopen⟩ := isOpenBackbendPathFromTo_iff.mp h
  have h1 := isBackbendPathFromTo_iff.mp hback
  have hp := isBCCPath_iff.mp h1.2.1
  have ho := isOpenBCCPath_iff.mp hopen
  refine isOpenBackbendPathFromTo_iff.mpr ⟨?_, ?_⟩
  · exact isBackbendPathFromTo_iff.mpr
      ⟨h1.1, isBCCPath_iff.mpr ⟨hp.1, hp.2.1, hmem, hp.2.2.2⟩,
        h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
  · exact isOpenBCCPath_iff.mpr ⟨isBCCPath_iff.mpr ⟨hp.1, hp.2.1, hmem, hp.2.2.2⟩, ho.2⟩

/-- Along any open $\beta$-backbend path in $V_1$ starting at $x_0 \in V_0$ and ending at
$z \notin V_0$, the first exit yields $x \in V_0$ reachable from $x_0$ inside $V_0$ and an open
edge to $y \in V_1 \setminus V_0$. -/
theorem exists_first_exit_step {d : ℕ} {ω : BCCBondConfig d} {β : BackbendSeq}
    {V₀ V₁ : Set (BCCVertex d)} {x₀ z : BCCVertex d} {π : List (BCCVertex d)}
    (hπ : IsOpenBackbendPathFromTo ω β V₁ x₀ z π) (hx₀ : x₀ ∈ V₀) (hz : z ∉ V₀) :
    ∃ x ∈ V₀, ∃ y ∈ V₁ \ V₀, ∃ π₀ : List (BCCVertex d),
      IsOpenBackbendPathFromTo ω β V₀ x₀ x π₀ ∧
        ∃ hadj : (bccGraph d).Adj x y,
          ω ⟨s(x, y), (bccGraph d).mem_edgeSet.mpr hadj⟩ = true := by
  classical
  obtain ⟨hback, hopen⟩ := isOpenBackbendPathFromTo_iff.mp hπ
  have hback' := isBackbendPathFromTo_iff.mp hback
  have hpath' := isBCCPath_iff.mp hback'.2.1
  have hopen' := isOpenBCCPath_iff.mp hopen
  have hne : π ≠ [] := hpath'.1
  have hlen_pos : 0 < π.length := List.length_pos_iff.mpr hne
  let S : Finset (Fin π.length) := Finset.univ.filter fun j ↦ π[j.1] ∉ V₀
  have hlast : π[π.length - 1]'(Nat.sub_lt hlen_pos Nat.one_pos) = z := by
    have hl := hback'.2.2.2.1
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hl
    exact hl
  have hS : S.Nonempty := ⟨⟨π.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hlast] using hz⟩⟩
  let j : Fin π.length := S.min' hS
  have hj_mem : π[j.1] ∉ V₀ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hj_min : ∀ i : Fin π.length, π[i.1] ∉ V₀ → j ≤ i := fun i hi ↦
    Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have h0 : π[0]'hlen_pos = x₀ := by
    cases π with | nil => contradiction | cons a xs => simpa using hback'.2.2.1
  have hj_pos : 0 < j.1 := by
    by_contra! hle
    have hj0 : j.1 = 0 := Nat.le_zero.mp hle
    exact hj_mem (by simpa [hj0, h0] using hx₀)
  have hj_lt : j.1 < π.length := j.2
  have hlt_prev : ∀ (i : ℕ) (hi : i < j.1), π[i]'(hi.trans hj_lt) ∈ V₀ := by
    intro i hi
    by_contra hnot
    exact absurd (hj_min ⟨i, hi.trans hj_lt⟩ hnot) (Fin.not_le.mpr hi)
  let π₀ : List (BCCVertex d) := π.take j.1
  have hπ₀_ne : π₀ ≠ [] := by
    intro hnil
    have : π₀.length = 0 := by simp [hnil]
    rw [List.length_take, Nat.min_eq_left hj_lt.le] at this
    omega
  have hπ₀_len : π₀.length = j.1 := by simp [π₀]
  have hπ₀_last : π₀.getLast? = some (π[j.1 - 1]'(by omega)) := by
    rw [List.getLast?_eq_some_getLast hπ₀_ne, List.getLast_eq_getElem, List.getElem_take]
    congr 2; omega
  have hπ₀_mem : ∀ u ∈ π₀, u ∈ V₀ := fun u hu ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
    rw [List.getElem_take]
    exact hlt_prev i (by omega)
  have hopen_adj : ((bccGraph d).bondOpenGraph ω).Adj
      (π[j.1 - 1]'(by omega)) (π[j.1]'j.2) := by
    have := List.IsChain.getElem hopen'.2 (j.1 - 1) (by omega)
    simpa [Nat.sub_add_cancel hj_pos] using this
  obtain ⟨hadj, hω⟩ := (bondOpenGraph_adj _ _ _ _).mp hopen_adj
  exact ⟨π[j.1 - 1], hlt_prev (j.1 - 1) (by omega), π[j.1],
    ⟨hpath'.2.2.1 _ (List.getElem_mem _), hj_mem⟩, π₀,
    (hπ.of_isPrefix hπ₀_ne (List.take_prefix _ _) hπ₀_last).mono_set_mem hπ₀_mem, hadj, hω⟩

/-- First exit out of `bccCylBox d l t` inside `V₁ ⊆ bccHalfSpace d` hits `bccTopFace d l t ∪
bccSideFace d l t`, and hits `bccSideFace d l t` whenever `V₁ ⊆ bccSlab d t`. -/
theorem exists_exit_bccCylBox {d : ℕ} (hd : 1 ≤ d) {ω : BCCBondConfig d} {β : BackbendSeq}
    {V₁ : Set (BCCVertex d)} (hV₁ : V₁ ⊆ bccHalfSpace d) {r l t : ℕ} (hrl : r ≤ l)
    {x₀ z : BCCVertex d} (hx₀ : x₀ ∈ bccSeedBox d r) (hz : z ∉ bccCylBox d l t)
    {π : List (BCCVertex d)} (hπ : IsOpenBackbendPathFromTo ω β V₁ x₀ z π) :
    ∃ x ∈ bccCylBox d l t, ∃ y ∈ V₁ \ bccCylBox d l t, ∃ π₀ : List (BCCVertex d),
      IsOpenBackbendPathFromTo ω β (bccCylBox d l t) x₀ x π₀ ∧
        (x ∈ bccTopFace d l t ∨ x ∈ bccSideFace d l t) ∧
        (V₁ ⊆ bccSlab d t → x ∈ bccSideFace d l t) ∧
        ∃ hadj : (bccGraph d).Adj x y,
          ω ⟨s(x, y), (bccGraph d).mem_edgeSet.mpr hadj⟩ = true := by
  obtain ⟨x, hx, y, hy, π₀, hπ₀, hadj, hω⟩ :=
    exists_first_exit_step hπ (bccSeedBox_subset_bccCylBox hrl hx₀) hz
  have hy_half : 0 ≤ bccLastCoord d y := mem_bccHalfSpace_iff.mp (hV₁ hy.1)
  have hface : x ∈ bccTopFace d l t ∨ x ∈ bccSideFace d l t := by
    by_cases htop : (t : ℤ) < bccLastCoord d y
    · left
      have hdiff := abs_bccLastCoord_sub_eq_one_of_adj hd hadj
      have hle := (mem_bccCylBox_iff.mp hx).2.2
      exact mem_bccTopFace_iff.mpr
        ⟨hx, by have := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hdiff; omega⟩
    · right
      have hfail : ∃ i : Fin d, i.1 < d - 1 ∧ (l : ℤ) < |y.1 i| := by
        by_contra! hok
        exact hy.2 (mem_bccCylBox_iff.mpr ⟨fun i hi ↦ hok i hi, hy_half, not_lt.mp htop⟩)
      obtain ⟨i, hi, hlt⟩ := hfail
      have hxi := (mem_bccCylBox_iff.mp hx).1 i hi
      have hstep := (bccGraph_adj.mp hadj).2 i
      refine mem_bccSideFace_iff.mpr ⟨hx, i, hi, ?_⟩
      have h1 := abs_le.mp hxi
      have h2 := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hstep
      rcases lt_abs.mp hlt with hgt | hlt_neg
      · have hxeq : x.1 i = (l : ℤ) := by omega
        rw [hxeq, abs_of_nonneg (Nat.cast_nonneg l)]
      · have hxeq : x.1 i = -(l : ℤ) := by omega
        rw [hxeq, abs_neg, abs_of_nonneg (Nat.cast_nonneg l)]
  refine ⟨x, hx, y, hy, π₀, hπ₀, hface, fun hslab ↦ ?_, hadj, hω⟩
  have htop_false : ¬((t : ℤ) < bccLastCoord d y) :=
    not_lt.mpr (mem_bccSlab_iff.mp (hslab hy.1)).2
  have hfail : ∃ i : Fin d, i.1 < d - 1 ∧ (l : ℤ) < |y.1 i| := by
    by_contra! hok
    exact hy.2 (mem_bccCylBox_iff.mpr ⟨fun i hi ↦ hok i hi, hy_half, not_lt.mp htop_false⟩)
  obtain ⟨i, hi, hlt⟩ := hfail
  have hxi := (mem_bccCylBox_iff.mp hx).1 i hi
  have hstep := (bccGraph_adj.mp hadj).2 i
  refine mem_bccSideFace_iff.mpr ⟨hx, i, hi, ?_⟩
  have h1 := abs_le.mp hxi
  have h2 := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hstep
  rcases lt_abs.mp hlt with hgt | hlt_neg
  · have hxeq : x.1 i = (l : ℤ) := by omega
    rw [hxeq, abs_of_nonneg (Nat.cast_nonneg l)]
  · have hxeq : x.1 i = -(l : ℤ) := by omega
    rw [hxeq, abs_neg, abs_of_nonneg (Nat.cast_nonneg l)]

private noncomputable def cutOutEdges {d : ℕ} (V₀ : Set (BCCVertex d))
    (S : Finset (BCCVertex d)) : Finset (bccGraph d).edgeSet := by
  classical
  exact S.biUnion fun x ↦ ((bccNeighbors x).filter (· ∉ V₀)).attach.image fun y ↦
    ⟨s(x, y.1), (bccGraph d).mem_edgeSet.mpr
      (mem_bccNeighbors_iff.mp (Finset.mem_filter.mp y.2).1)⟩

private lemma mem_cutOutEdges {d : ℕ} {V₀ : Set (BCCVertex d)} {S : Finset (BCCVertex d)}
    {x y : BCCVertex d} (hx : x ∈ S) (hy : y ∉ V₀) (hadj : (bccGraph d).Adj x y) :
    (⟨s(x, y), (bccGraph d).mem_edgeSet.mpr hadj⟩ : (bccGraph d).edgeSet) ∈ cutOutEdges V₀ S := by
  classical
  rw [cutOutEdges, Finset.mem_biUnion]
  exact ⟨x, hx, Finset.mem_image.mpr
    ⟨⟨y, Finset.mem_filter.mpr ⟨mem_bccNeighbors_iff.mpr hadj, hy⟩⟩, Finset.mem_attach _ _, rfl⟩⟩

private lemma card_cutOutEdges_le {d : ℕ} (hd : 1 ≤ d) (V₀ : Set (BCCVertex d))
    (S : Finset (BCCVertex d)) : (cutOutEdges V₀ S).card ≤ S.card * 2 ^ d := by
  classical
  rw [cutOutEdges]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ x ∈ S, (((bccNeighbors x).filter (· ∉ V₀)).attach.image fun y ↦
          (⟨s(x, y.1), (bccGraph d).mem_edgeSet.mpr
            (mem_bccNeighbors_iff.mp (Finset.mem_filter.mp y.2).1)⟩ :
            (bccGraph d).edgeSet)).card
      ≤ ∑ _x ∈ S, 2 ^ d := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_attach]
        exact (Finset.card_filter_le _ _).trans (card_bccNeighbors_of_pos hd x).le
    _ = S.card * 2 ^ d := by simp

private lemma disjoint_cutOutEdges_bccVertexEdges {d : ℕ} (V₀ : Set (BCCVertex d))
    (S : Finset (BCCVertex d)) :
    Disjoint (cutOutEdges V₀ S : Set (bccGraph d).edgeSet) (bccVertexEdges V₀) := by
  classical
  rw [Set.disjoint_left]
  intro e he1 he2
  rw [Finset.mem_coe, cutOutEdges, Finset.mem_biUnion] at he1
  obtain ⟨x, _, hm⟩ := he1
  obtain ⟨⟨y, hy⟩, _, rfl⟩ := Finset.mem_image.mp hm
  have hy_not : y ∉ V₀ := (Finset.mem_filter.mp hy).2
  have hadj : (bccGraph d).Adj x y := mem_bccNeighbors_iff.mp (Finset.mem_filter.mp hy).1
  exact hy_not ((mem_bccVertexEdges_iff hadj).mp he2).2

/-- **Unified geometric-decay cut extinction**: along any monotone family $V_t$ with slices
$L_t$ satisfying one-step boundary exit (`hexit`), surviving at every stage while hitting
$0 < |C_{V_t}(D) \cap L_t| < N$ infinitely often has probability $0$ for $p < 1$. -/
theorem bondMeasure_real_survive_and_inf_bad_eq_zero {d : ℕ} (hd : 1 ≤ d)
    (β : BackbendSeq) (D : Set (BCCVertex d)) (V L : ℕ → Set (BCCVertex d))
    (hV_mono : Monotone V) (N : ℕ)
    {p : unitInterval} (hp : (p : ℝ) < 1)
    (hexit : ∀ t ω, (bccBackbendCluster ω β (V (t + 1)) D ∩ L (t + 1)).Nonempty →
      ∃ x ∈ bccBackbendCluster ω β (V t) D ∩ L t,
        ∃ y ∉ V t, ∃ hadj : (bccGraph d).Adj x y,
          ω ⟨s(x, y), (bccGraph d).mem_edgeSet.mpr hadj⟩ = true) :
    ((bccGraph d).bondMeasure p).real
      {ω | (∀ t : ℕ, (bccBackbendCluster ω β (V t) D ∩ L t).Nonempty) ∧
        {t : ℕ | (bccBackbendCluster ω β (V t) D ∩ L t).encard < (N : ℕ∞)}.Infinite} = 0 := by
  classical
  let μ := (bccGraph d).bondMeasure p
  let C : ℕ → BCCBondConfig d → Set (BCCVertex d) := fun t ω ↦ bccBackbendCluster ω β (V t) D
  let Alive : ℕ → BCCBondConfig d → Prop := fun t ω ↦ (C t ω ∩ L t).Nonempty
  let BadAt : ℕ → BCCBondConfig d → Prop := fun t ω ↦
    Alive t ω ∧ (C t ω ∩ L t).encard < (N : ℕ∞)
  let PrefixAlive : ℕ → BCCBondConfig d → Prop := fun T ω ↦ ∀ t ≤ T, Alive t ω
  let countBad : BCCBondConfig d → ℕ → ℕ := fun ω T ↦
    ((Finset.range T).filter fun t ↦ BadAt t ω).card
  let HitAt : ℕ → ℕ → Set (BCCBondConfig d) := fun m t ↦
    {ω | PrefixAlive t ω ∧ BadAt t ω ∧ countBad ω t = m}
  let Good : ℕ → Set (BCCBondConfig d) := fun m ↦ ⋃ t : ℕ, HitAt m t
  have hAlive_meas : ∀ t, MeasurableSet {ω | Alive t ω} := fun t ↦ by
    simpa only [Alive, C, ← Set.one_le_encard_iff_nonempty, Nat.cast_one] using
      measurableSet_encard_ge_bccBackbendCluster β (V t) D (L t) 1
  have hAlive_dep : ∀ t, DependsOnEdges (bccVertexEdges (V t)) {ω | Alive t ω} := fun t ↦ by
    simpa only [Alive, C, ← Set.one_le_encard_iff_nonempty, Nat.cast_one] using
      dependsOnEdges_encard_ge_bccBackbendCluster β (V t) D (L t) 1
  have hBad_meas : ∀ t, MeasurableSet {ω | BadAt t ω} := fun t ↦
    (hAlive_meas t).inter (measurableSet_encard_lt_bccBackbendCluster β (V t) D (L t) N)
  have hBad_dep : ∀ t, DependsOnEdges (bccVertexEdges (V t)) {ω | BadAt t ω} := fun t ↦
    (hAlive_dep t).inter (dependsOnEdges_encard_lt_bccBackbendCluster β (V t) D (L t) N)
  have hPrefix_meas : ∀ T, MeasurableSet {ω | PrefixAlive T ω} := fun T ↦ by
    rw [show {ω | PrefixAlive T ω} = ⋂ t ∈ Finset.Iic T, {ω | Alive t ω} by
      ext; simp [PrefixAlive]]
    exact Finset.measurableSet_biInter (Finset.Iic T) fun t _ ↦ hAlive_meas t
  have hPrefix_dep : ∀ T, DependsOnEdges (bccVertexEdges (V T)) {ω | PrefixAlive T ω} :=
    fun T ↦ by
      rw [show {ω | PrefixAlive T ω} = ⋂ t ∈ Finset.Iic T, {ω | Alive t ω} by
        ext; simp [PrefixAlive]]
      exact DependsOnEdges.iInter fun t ↦ DependsOnEdges.iInter fun ht ↦
        (hAlive_dep t).mono (bccVertexEdges_mono (hV_mono (Finset.mem_Iic.mp ht)))
  have hcount_eq : ∀ T m, {ω | countBad ω T = m} =
      ⋃ K ∈ (Finset.range T).powersetCard m,
        (⋂ t ∈ K, {ω | BadAt t ω}) ∩ (⋂ t ∈ Finset.range T \ K, {ω | ¬BadAt t ω}) := by
    intro T m
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_powersetCard, Finset.mem_sdiff]
    constructor
    · intro hm
      refine ⟨(Finset.range T).filter fun t ↦ BadAt t ω,
        ⟨Finset.filter_subset _ _, hm⟩, fun t ht ↦ (Finset.mem_filter.mp ht).2,
        fun t ⟨htr, htnot⟩ ↦ ?_⟩
      intro hb
      exact htnot (Finset.mem_filter.mpr ⟨htr, hb⟩)
    · rintro ⟨K, ⟨hKsub, rfl⟩, hKpos, hKneg⟩
      have hfilt : ((Finset.range T).filter fun t ↦ BadAt t ω) = K := by
        ext t
        rw [Finset.mem_filter]
        exact ⟨fun ⟨htr, htb⟩ ↦ by_contra fun htn ↦ hKneg t ⟨htr, htn⟩ htb,
          fun ht ↦ ⟨hKsub ht, hKpos t ht⟩⟩
      dsimp only [countBad]
      rw [hfilt]
  have hcount_meas : ∀ T m, MeasurableSet {ω | countBad ω T = m} := fun T m ↦ by
    rw [hcount_eq]
    refine Finset.measurableSet_biUnion _ fun K _ ↦ MeasurableSet.inter
      (Finset.measurableSet_biInter K fun t _ ↦ hBad_meas t)
      (Finset.measurableSet_biInter (Finset.range T \ K) fun t _ ↦ (hBad_meas t).compl)
  have hcount_dep : ∀ T m, DependsOnEdges (bccVertexEdges (V T)) {ω | countBad ω T = m} :=
    fun T m ↦ by
      rw [hcount_eq]
      refine DependsOnEdges.iUnion fun K ↦ DependsOnEdges.iUnion fun hK ↦ DependsOnEdges.inter
        (DependsOnEdges.iInter fun t ↦ DependsOnEdges.iInter fun ht ↦
          (hBad_dep t).mono (bccVertexEdges_mono (hV_mono
            (Finset.mem_range.mp ((Finset.mem_powersetCard.mp hK).1 ht)).le)))
        (DependsOnEdges.iInter fun t ↦ DependsOnEdges.iInter fun ht ↦
          (hBad_dep t).compl.mono (bccVertexEdges_mono (hV_mono
            (Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1).le)))
  have hHit_meas : ∀ m t, MeasurableSet (HitAt m t) := fun m t ↦
    (hPrefix_meas t).inter ((hBad_meas t).inter (hcount_meas t m))
  have hHit_dep : ∀ m t, DependsOnEdges (bccVertexEdges (V t)) (HitAt m t) := fun m t ↦
    (hPrefix_dep t).inter ((hBad_dep t).inter (hcount_dep t m))
  have hcount_succ : ∀ ω t, countBad ω (t + 1) = countBad ω t + if BadAt t ω then 1 else 0 := by
    intro ω t
    simp only [countBad, Finset.range_add_one, Finset.filter_insert]
    split_ifs with hb
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rfl
  have hcount_mono : ∀ ω, Monotone (countBad ω) := fun ω ↦
    monotone_nat_of_le_succ fun t ↦ by rw [hcount_succ]; omega
  have hHit_disj : ∀ m, Pairwise fun t₁ t₂ ↦ Disjoint (HitAt m t₁) (HitAt m t₂) := by
    intro m t₁ t₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hc1 : countBad ω (t₁ + 1) = m + 1 := by
        rw [hcount_succ]; simp [h1.2.1, h1.2.2]
      have hle : m + 1 ≤ countBad ω t₂ := hc1 ▸ hcount_mono ω (Nat.succ_le_of_lt hlt)
      have := h2.2.2
      omega
    · have hc2 : countBad ω (t₂ + 1) = m + 1 := by
        rw [hcount_succ]; simp [h2.2.1, h2.2.2]
      have hle : m + 1 ≤ countBad ω t₁ := hc2 ▸ hcount_mono ω (Nat.succ_le_of_lt hlt)
      have := h1.2.2
      omega
  have hfind_hit : ∀ {ω T m}, m + 1 ≤ countBad ω T →
      ∃ t < T, BadAt t ω ∧ countBad ω t = m := by
    intro ω T m hle
    have hex : ∃ s, m + 1 ≤ countBad ω s := ⟨T, hle⟩
    let s₀ := Nat.find hex
    have hs₀_pos : 0 < s₀ := by
      by_contra! hs0
      have hs0_eq : Nat.find hex = 0 := Nat.le_zero.mp hs0
      have hmin := Nat.find_spec hex
      rw [hs0_eq] at hmin
      simp [countBad] at hmin
    have hs₀_le : s₀ ≤ T := Nat.find_le hle
    have hprev : countBad ω (s₀ - 1) < m + 1 :=
      Nat.lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hs₀_pos Nat.one_pos))
    have hcur : m + 1 ≤ countBad ω s₀ := Nat.find_spec hex
    have hstep := hcount_succ ω (s₀ - 1)
    rw [Nat.sub_add_cancel hs₀_pos] at hstep
    have hb : BadAt (s₀ - 1) ω := by
      by_contra hn
      simp [hn] at hstep
      omega
    simp [hb] at hstep
    exact ⟨s₀ - 1, by omega, hb, by omega⟩
  have hGood_step_sub : ∀ m, Good (m + 1) ⊆ ⋃ t : ℕ, (HitAt m t ∩ {ω | Alive (t + 1) ω}) := by
    intro m ω hω
    obtain ⟨t₂, hpre₂, hb₂, hc₂⟩ := Set.mem_iUnion.mp hω
    obtain ⟨t₁, ht₁_lt, hb₁, hc₁⟩ := hfind_hit (ω := ω) (T := t₂) (m := m) (le_of_eq hc₂.symm)
    refine Set.mem_iUnion.mpr ⟨t₁, ⟨fun s hs ↦ hpre₂ s (hs.trans ht₁_lt.le), hb₁, hc₁⟩,
      hpre₂ (t₁ + 1) ht₁_lt⟩
  let α : ℝ := 1 - (1 - (p : ℝ)) ^ (N * 2 ^ d)
  have hα_nonneg : 0 ≤ α := by
    dsimp [α]
    have h1 : 1 - (p : ℝ) ≤ 1 := sub_le_self _ p.2.1
    have h2 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    linarith [pow_le_one₀ h2 h1 (n := N * 2 ^ d)]
  have hα_lt : α < 1 := by
    dsimp [α]
    linarith [pow_pos (sub_pos.mpr hp) (N * 2 ^ d)]
  have hstep_t : ∀ m t, μ.real (HitAt m t ∩ {ω | Alive (t + 1) ω}) ≤ α * μ.real (HitAt m t) := by
    intro m t
    let BadFin := {S : Finset (BCCVertex d) // (S : Set (BCCVertex d)) ⊆ L t ∧
      0 < S.card ∧ S.card < N}
    let Piece : BadFin → Set (BCCBondConfig d) := fun S ↦
      HitAt m t ∩ {ω | C t ω ∩ L t = (S.1 : Set (BCCVertex d))}
    have hHit_eq : HitAt m t = ⋃ S : BadFin, Piece S := by
      ext ω
      simp only [Piece, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨fun hω ↦ ?_, fun ⟨_, h1, _⟩ ↦ h1⟩
      have hfin : (C t ω ∩ L t).Finite :=
        Set.encard_lt_top_iff.mp (lt_trans hω.2.1.2 (ENat.natCast_lt_top N))
      let S₀ := hfin.toFinset
      have hS₀_eq : (S₀ : Set (BCCVertex d)) = C t ω ∩ L t := hfin.coe_toFinset
      have hS₀_pos : 0 < S₀.card := Finset.card_pos.mpr
        (by simpa [← Finset.coe_nonempty, hS₀_eq] using hω.2.1.1)
      have hS₀_lt : S₀.card < N := by
        have := hω.2.1.2
        rwa [← hS₀_eq, Set.encard_coe_eq_coe_finsetCard, Nat.cast_lt] at this
      exact ⟨⟨S₀, hS₀_eq ▸ Set.inter_subset_right, hS₀_pos, hS₀_lt⟩, hω, hS₀_eq.symm⟩
    have hPiece_disj : Pairwise fun S₁ S₂ : BadFin ↦ Disjoint (Piece S₁) (Piece S₂) := by
      intro S₁ S₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      apply hne
      apply Subtype.ext
      exact Finset.coe_injective (h1.2.symm.trans h2.2)
    have hEq_char : ∀ S : BadFin, {ω | C t ω ∩ L t = (S.1 : Set (BCCVertex d))} =
        (⋂ x ∈ S.1, {ω | x ∈ C t ω}) ∩
          (⋂ y : {y : BCCVertex d // y ∈ L t ∧ y ∉ S.1}, {ω | y.1 ∉ C t ω}) := by
      intro S
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · intro h
        refine ⟨fun x hx ↦ ?_, fun ⟨y, hyL, hynot⟩ hyC ↦ hynot ?_⟩
        · have hx' : x ∈ C t ω ∩ L t := h ▸ hx
          exact hx'.1
        · exact Finset.mem_coe.mp (h ▸ (⟨hyC, hyL⟩ : y ∈ C t ω ∩ L t))
      · rintro ⟨hin, hout⟩
        ext y
        refine ⟨fun ⟨hyC, hyL⟩ ↦ ?_, fun hyS ↦ ⟨hin y hyS, S.2.1 hyS⟩⟩
        by_contra hynot
        exact hout ⟨y, hyL, hynot⟩ hyC
    have hPiece_meas : ∀ S : BadFin, MeasurableSet (Piece S) := fun S ↦ by
      refine (hHit_meas m t).inter ?_
      rw [hEq_char S]
      exact (Finset.measurableSet_biInter S.1 fun x _ ↦
        measurableSet_mem_bccBackbendCluster β (V t) D x).inter
        (MeasurableSet.iInter fun y ↦ (measurableSet_mem_bccBackbendCluster β (V t) D y.1).compl)
    have hPiece_dep : ∀ S : BadFin, DependsOnEdges (bccVertexEdges (V t)) (Piece S) := fun S ↦ by
      refine (hHit_dep m t).inter ?_
      rw [hEq_char S]
      exact (DependsOnEdges.iInter fun x ↦ DependsOnEdges.iInter fun _ ↦
        dependsOnEdges_mem_bccBackbendCluster β (V t) D x).inter
        (DependsOnEdges.iInter fun y ↦
          (dependsOnEdges_mem_bccBackbendCluster β (V t) D y.1).compl)
    have hPiece_bound : ∀ S : BadFin,
        μ.real ({ω | Alive (t + 1) ω} ∩ Piece S) ≤ α * μ.real (Piece S) := by
      intro S
      let Cut : Set (BCCBondConfig d) := {ω | ∀ e ∈ cutOutEdges (V t) S.1, ω e = false}
      have hCut_dep : DependsOnEdges (cutOutEdges (V t) S.1 : Set (bccGraph d).edgeSet) Cut :=
        (dependsOnEdges_def _ _).mpr fun ω₁ ω₂ heq ↦ by
          simp only [Cut, Set.mem_ofPred_eq]
          exact forall₂_congr fun e he ↦ by rw [heq e he]
      have hCut_meas : MeasurableSet Cut :=
        (continuous_bondMeasure_real_of_dependsOnEdges_finset (cutOutEdges (V t) S.1) hCut_dep).1
      have hsub_cut : {ω | Alive (t + 1) ω} ∩ Piece S ⊆ Cutᶜ ∩ Piece S := by
        rintro ω ⟨hAlive, _, hEqS⟩
        refine ⟨?_, ⟨‹_›, hEqS⟩⟩
        obtain ⟨x, hxCL, y, hyV, hadj, hω⟩ := hexit t ω hAlive
        have hxS : x ∈ S.1 := by rw [← Finset.mem_coe, ← hEqS]; exact hxCL
        intro hclosed
        have hfalse := hclosed _ (mem_cutOutEdges hxS hyV hadj)
        rw [hω] at hfalse
        exact Bool.noConfusion hfalse
      have hind := bondMeasure_real_inter_eq_mul_of_dependsOnEdges_disjoint
        (disjoint_cutOutEdges_bccVertexEdges (V t) S.1) hCut_meas.compl (hPiece_meas S)
        hCut_dep.compl (hPiece_dep S) p
      have hCut_compl : μ.real Cutᶜ ≤ α := by
        rw [probReal_compl_eq_one_sub hCut_meas, show μ.real Cut =
          (1 - (p : ℝ)) ^ (cutOutEdges (V t) S.1).card from bondMeasure_real_forall_closed _ _]
        have hle_card : (cutOutEdges (V t) S.1).card ≤ N * 2 ^ d :=
          (card_cutOutEdges_le hd (V t) S.1).trans (Nat.mul_le_mul_right _ S.2.2.2.le)
        have hpow_le := pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (by linarith [p.2.1]) hle_card
        dsimp [α]; linarith
      calc μ.real ({ω | Alive (t + 1) ω} ∩ Piece S)
          ≤ μ.real (Cutᶜ ∩ Piece S) := measureReal_mono hsub_cut (measure_ne_top μ _)
        _ = μ.real Cutᶜ * μ.real (Piece S) := hind
        _ ≤ α * μ.real (Piece S) := mul_le_mul_of_nonneg_right hCut_compl measureReal_nonneg
    have hsum := measureReal_inter_iUnion_le_of_forall (hAlive_meas (t + 1)) hPiece_meas
      hPiece_disj hPiece_bound
    rwa [← hHit_eq, Set.inter_comm] at hsum
  have hGood_decay : ∀ m : ℕ, μ.real (Good (m + 1)) ≤ α * μ.real (Good m) := by
    intro m
    let B : ℕ → Set (BCCBondConfig d) := fun t ↦ HitAt m t ∩ {ω | Alive (t + 1) ω}
    have hB_meas : ∀ t, MeasurableSet (B t) := fun t ↦ (hHit_meas m t).inter (hAlive_meas (t + 1))
    have hB_disj : Pairwise fun t₁ t₂ ↦ Disjoint (B t₁) (B t₂) := fun t₁ t₂ hne ↦
      (hHit_disj m hne).mono Set.inter_subset_left Set.inter_subset_left
    have hsumB : Summable fun t ↦ μ.real (B t) := ENNReal.summable_toReal (by
      rw [← measure_iUnion hB_disj hB_meas]; exact measure_ne_top μ _)
    have hsumH : Summable fun t ↦ μ.real (HitAt m t) := ENNReal.summable_toReal (by
      rw [← measure_iUnion (hHit_disj m) (hHit_meas m)]; exact measure_ne_top μ _)
    have h1 : μ.real (⋃ t, B t) = ∑' t, μ.real (B t) := by
      rw [measureReal_def, measure_iUnion hB_disj hB_meas,
        ENNReal.tsum_toReal_eq (fun t ↦ measure_ne_top μ _)]
      rfl
    have h2 : μ.real (Good m) = ∑' t, μ.real (HitAt m t) := by
      rw [measureReal_def, measure_iUnion (hHit_disj m) (hHit_meas m),
        ENNReal.tsum_toReal_eq (fun t ↦ measure_ne_top μ _)]
      rfl
    calc μ.real (Good (m + 1))
        ≤ μ.real (⋃ t, B t) := measureReal_mono (hGood_step_sub m) (measure_ne_top μ _)
      _ = ∑' t, μ.real (B t) := h1
      _ ≤ ∑' t, α * μ.real (HitAt m t) := hsumB.tsum_le_tsum (hstep_t m) (hsumH.mul_left α)
      _ = α * μ.real (Good m) := by rw [tsum_mul_left, ← h2]
  have hGood_pow : ∀ m : ℕ, μ.real (Good m) ≤ α ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc μ.real (Good (m + 1))
          ≤ α * μ.real (Good m) := hGood_decay m
        _ ≤ α * α ^ m := mul_le_mul_of_nonneg_left ih hα_nonneg
        _ = α ^ (m + 1) := by ring
  have hTarget_sub : ∀ m : ℕ,
      {ω | (∀ t : ℕ, Alive t ω) ∧ {t : ℕ | (C t ω ∩ L t).encard < (N : ℕ∞)}.Infinite} ⊆
        Good m := by
    intro m ω ⟨hAll, hInf⟩
    have hBad_inf : {t : ℕ | BadAt t ω}.Infinite := by
      refine hInf.mono fun t ht ↦ ⟨hAll t, ht⟩
    have hunb : ∃ T : ℕ, m + 1 ≤ countBad ω T := by
      obtain ⟨F, hFsub, hFcard⟩ := hBad_inf.exists_subset_card_eq (m + 1)
      let T : ℕ := F.sup id + 1
      have hF_sub_filt : F ⊆ (Finset.range T).filter fun t ↦ BadAt t ω := fun t ht ↦
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)), hFsub ht⟩
      exact ⟨T, hFcard ▸ Finset.card_le_card hF_sub_filt⟩
    obtain ⟨T, hT⟩ := hunb
    obtain ⟨t, _, hb, hc⟩ := hfind_hit hT
    exact Set.mem_iUnion.mpr ⟨t, fun s _ ↦ hAll s, hb, hc⟩
  refine le_antisymm ?_ measureReal_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hα_lt
  have hle := (measureReal_mono (hTarget_sub m) (measure_ne_top μ _)).trans (hGood_pow m)
  linarith

/-- Exhaustion helper: if $A$ has measure $> c$ and $\mu(A \cap \{k \mid \neg P_k\} \text{ i.o.})
= 0$, then some cutoff $k_0$ satisfies $\mu(\forall j \ge k_0,\, P_j) > c$. -/
theorem exists_index_measureReal_gt_of_inf_bad_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω} {P : ℕ → Ω → Prop}
    (hP : ∀ k : ℕ, MeasurableSet {ω | P k ω}) {c : ℝ} (hc : c < μ.real A)
    (hzero : μ.real {ω | ω ∈ A ∧ {k : ℕ | ¬ P k ω}.Infinite} = 0) :
    ∃ k₀ : ℕ, c < μ.real {ω | ∀ j ≥ k₀, P j ω} := by
  classical
  let B : ℕ → Set Ω := fun k ↦ {ω | ∀ j ≥ k, P j ω}
  have hB_mono : Monotone B := fun k₁ k₂ hle ω hω j hj ↦ hω j (hle.trans hj)
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ by
    rw [show B k = ⋂ (j : ℕ) (_ : k ≤ j), {ω | P j ω} by ext; simp [B]]
    exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ hP j
  have hA_sub : A ⊆ (⋃ k, B k) ∪ {ω | ω ∈ A ∧ {k : ℕ | ¬ P k ω}.Infinite} := by
    intro ω hωA
    by_cases hinf : {k : ℕ | ¬ P k ω}.Infinite
    · exact Or.inr ⟨hωA, hinf⟩
    · left
      have hfin : {k : ℕ | ¬ P k ω}.Finite := Set.not_infinite.mp hinf
      refine Set.mem_iUnion.mpr ⟨hfin.toFinset.sup id + 1, fun j hj ↦ ?_⟩
      by_contra hn
      have hj_le := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hn)
      dsimp at hj_le
      omega
  have hA_le : μ.real A ≤ μ.real (⋃ k, B k) := by
    calc μ.real A
        ≤ μ.real ((⋃ k, B k) ∪ {ω | ω ∈ A ∧ {k : ℕ | ¬ P k ω}.Infinite}) :=
          measureReal_mono hA_sub (measure_ne_top μ _)
      _ ≤ μ.real (⋃ k, B k) + μ.real {ω | ω ∈ A ∧ {k : ℕ | ¬ P k ω}.Infinite} :=
          measureReal_union_le _ _
      _ = μ.real (⋃ k, B k) := by rw [hzero, add_zero]
  have htend_enn : Tendsto (fun k ↦ μ (B k)) atTop (𝓝 (μ (⋃ k, B k))) :=
    tendsto_measure_iUnion_atTop hB_mono
  have htend_real : Tendsto (fun k ↦ μ.real (B k)) atTop (𝓝 (μ.real (⋃ k, B k))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp htend_enn
  obtain ⟨k₀, hk₀⟩ :=
    Filter.eventually_atTop.mp (htend_real.eventually (Ioi_mem_nhds (hc.trans_le hA_le)))
  exact ⟨k₀, hk₀ k₀ le_rfl⟩

end FirstExitAndCutExtinction

/-! ### 3. Claim A.1: Slab-Level Survival Bound in Case 1 -/

section ClaimA1

/-- **Claim A.1**: in Case 1
($\theta^\beta_{\mathbb{S}_t}(p) = 0$ for all $t > 0$) with $p < 1$ and $d \ge 1$, the event that
$C^\beta_{\mathbb{H}}(D^*)$ is infinite while
$|C^\beta_{\mathbb{S}_t}(D^*) \cap T(\infty, t)| < N$ for infinitely many $t \in \mathbb{N}$
has probability $0$. -/
theorem claim_survives_prob_zero_case1 {d : ℕ} (hd : 1 ≤ d) (β : BackbendSeq)
    {p : unitInterval} (hp : (p : ℝ) < 1)
    (hslab0 : ∀ t : ℕ, 0 < t → bccTheta d β (bccSlab d t) p = 0)
    (rStar N : ℕ) :
    ((bccGraph d).bondMeasure p).real
      {ω | (bccBackbendCluster ω β (bccHalfSpace d) (bccSeedBox d rStar)).Infinite ∧
        {t : ℕ | (bccBackbendCluster ω β (bccSlab d t) (bccSeedBox d rStar) ∩
          bccSlabLevel d t).encard < (N : ℕ∞)}.Infinite} = 0 := by
  let μ := (bccGraph d).bondMeasure p
  let V : ℕ → Set (BCCVertex d) := fun t ↦ bccSlab d (t + 1)
  let L : ℕ → Set (BCCVertex d) := fun t ↦ bccSlabLevel d (t + 1)
  have hV_mono : Monotone V := fun _ _ h ↦ bccSlab_mono (Nat.add_le_add_right h 1)
  have hexit : ∀ t ω,
      (bccBackbendCluster ω β (V (t + 1)) (bccSeedBox d rStar) ∩ L (t + 1)).Nonempty →
      ∃ x ∈ bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩ L t,
        ∃ y ∉ V t, ∃ hadj : (bccGraph d).Adj x y,
          ω ⟨s(x, y), (bccGraph d).mem_edgeSet.mpr hadj⟩ = true := by
    intro t ω ⟨z, hzC, hzL⟩
    obtain ⟨x₀, hx₀, π, hπ⟩ := mem_bccBackbendCluster_iff.mp hzC
    have hx₀_mem : x₀ ∈ V t := mem_bccSlab_iff.mpr
      ⟨by rw [(mem_bccSeedBox_iff.mp hx₀).2], by rw [(mem_bccSeedBox_iff.mp hx₀).2]; omega⟩
    have hz_not : z ∉ V t := fun hzV ↦ by
      have hz1 := mem_bccSlabLevel_iff.mp hzL
      have hz2 := (mem_bccSlab_iff.mp hzV).2
      omega
    obtain ⟨x, hxV, y, ⟨hyV1, hy_not⟩, π₀, hπ₀, hadj, hω⟩ :=
      exists_first_exit_step hπ hx₀_mem hz_not
    have hy_eq : bccLastCoord d y = ((t + 2 : ℕ) : ℤ) := by
      have h1 := mem_bccSlab_iff.mp hyV1
      have h2 : ¬(bccLastCoord d y ≤ ((t + 1 : ℕ) : ℤ)) :=
        fun hle ↦ hy_not (mem_bccSlab_iff.mpr ⟨h1.1, hle⟩)
      omega
    have hx_eq : bccLastCoord d x = ((t + 1 : ℕ) : ℤ) := by
      have hdiff := abs_bccLastCoord_sub_eq_one_of_adj hd hadj
      have hx2 := (mem_bccSlab_iff.mp hxV).2
      have hcases := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hdiff
      omega
    exact ⟨x, ⟨mem_bccBackbendCluster_iff.mpr ⟨x₀, hx₀, π₀, hπ₀⟩,
      mem_bccSlabLevel_iff.mpr hx_eq⟩, y, hy_not, hadj, hω⟩
  have hB2 : μ.real {ω | (∀ t : ℕ, (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩
      L t).Nonempty) ∧ {t : ℕ | (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩
      L t).encard < (N : ℕ∞)}.Infinite} = 0 :=
    bondMeasure_real_survive_and_inf_bad_eq_zero hd β (bccSeedBox d rStar) V L hV_mono N
      hp hexit
  let B3t : ℕ → Set (BCCBondConfig d) := fun t ↦
    {ω | (bccBackbendCluster ω β (bccHalfSpace d) (bccSeedBox d rStar)).Infinite ∧
      bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩ L t = ∅}
  have hB3t_null : ∀ t : ℕ, μ (B3t t) = 0 := fun t ↦ by
    have hsub_inf : B3t t ⊆
        ⋃ x ∈ bccSeedFinset d rStar,
          {ω | (bccBackbendCluster ω β (V t) {x}).Infinite} := by
      intro ω ⟨hinf, hemtpy⟩
      have hsub_H : bccBackbendCluster ω β (bccHalfSpace d) (bccSeedBox d rStar) ⊆
          bccBackbendCluster ω β (V t) (bccSeedBox d rStar) := by
        intro z hz
        obtain ⟨x₀, hx₀, π, hπ⟩ := mem_bccBackbendCluster_iff.mp hz
        by_cases hmem_all : ∀ u ∈ π, u ∈ V t
        · exact mem_bccBackbendCluster_iff.mpr ⟨x₀, hx₀, π, hπ.mono_set_mem hmem_all⟩
        · push Not at hmem_all
          obtain ⟨u, hu_mem, hu_not⟩ := hmem_all
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu_mem
          let πu := π.take (i + 1)
          have hπu_ne : πu ≠ [] := by
            intro hnil
            have : πu.length = 0 := by simp [hnil]
            rw [List.length_take, Nat.min_eq_left (by omega)] at this
            omega
          have hπu_last : πu.getLast? = some (π[i]'hi) := by
            rw [List.getLast?_eq_some_getLast hπu_ne, List.getLast_eq_getElem, List.getElem_take]
            congr 2
            simp [πu, Nat.min_eq_left (by omega : i + 1 ≤ π.length)]
          have hx₀_mem : x₀ ∈ V t := mem_bccSlab_iff.mpr
            ⟨by rw [(mem_bccSeedBox_iff.mp hx₀).2], by rw [(mem_bccSeedBox_iff.mp hx₀).2]; omega⟩
          obtain ⟨x, hxV, y, ⟨hyH, hy_not⟩, π₀, hπ₀, hadj, _⟩ :=
            exists_first_exit_step (hπ.of_isPrefix hπu_ne (List.take_prefix _ _) hπu_last)
              hx₀_mem hu_not
          have hy_gt : ((t + 1 : ℕ) : ℤ) < bccLastCoord d y := by
            by_contra! hle
            exact hy_not (mem_bccSlab_iff.mpr ⟨mem_bccHalfSpace_iff.mp hyH, hle⟩)
          have hx_eq : bccLastCoord d x = ((t + 1 : ℕ) : ℤ) := by
            have hdiff := abs_bccLastCoord_sub_eq_one_of_adj hd hadj
            have hx2 := (mem_bccSlab_iff.mp hxV).2
            have hcases := (abs_eq (by decide : (0 : ℤ) ≤ 1)).mp hdiff
            omega
          have hnon : (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩ L t).Nonempty :=
            ⟨x, mem_bccBackbendCluster_iff.mpr ⟨x₀, hx₀, π₀, hπ₀⟩,
              mem_bccSlabLevel_iff.mpr hx_eq⟩
          rw [hemtpy] at hnon
          exact False.elim (Set.not_nonempty_empty hnon)
      have hVt_inf : (bccBackbendCluster ω β (V t) (bccSeedBox d rStar)).Infinite :=
        hinf.mono hsub_H
      have hcluster_eq : bccBackbendCluster ω β (V t) (bccSeedBox d rStar) =
          ⋃ x ∈ bccSeedFinset d rStar, bccBackbendCluster ω β (V t) {x} := by
        ext y
        simp only [mem_bccBackbendCluster_iff, Set.mem_iUnion, exists_prop,
          ← Finset.mem_coe, coe_bccSeedFinset, Set.mem_singleton_iff, exists_eq_left]
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.not_infinite, not_exists] at hnot
      have hfin_uni :
          (⋃ x ∈ bccSeedFinset d rStar, bccBackbendCluster ω β (V t) {x}).Finite :=
        (bccSeedFinset d rStar).finite_toSet.biUnion fun x hx ↦ hnot x hx
      rw [← hcluster_eq] at hfin_uni
      exact hVt_inf hfin_uni
    have hzero_x : ∀ x ∈ bccSeedFinset d rStar,
        μ {ω | (bccBackbendCluster ω β (V t) {x}).Infinite} = 0 := fun x hx ↦ by
      have hx0 : bccLastCoord d x = 0 := by
        rw [← Finset.mem_coe, coe_bccSeedFinset] at hx
        exact (mem_bccSeedBox_iff.mp hx).2
      have hreal : μ.real {ω | (bccBackbendCluster ω β (V t) {x}).Infinite} = 0 := by
        have htr := bondMeasure_real_infinite_bccBackbendCluster_translate β (V t) hx0 p
        rw [bccTranslateSet_bccSlab_of_lastCoord_zero hx0] at htr
        rw [htr, hslab0 (t + 1) (Nat.succ_pos t)]
      exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hreal
    exact measure_mono_null hsub_inf
      ((measure_biUnion_null_iff (bccSeedFinset d rStar).countable_toSet).mpr hzero_x)
  have hB3_null : μ (⋃ t : ℕ, B3t t) = 0 := measure_iUnion_null hB3t_null
  have hB1_sub :
      {ω | (bccBackbendCluster ω β (bccHalfSpace d) (bccSeedBox d rStar)).Infinite ∧
        {t : ℕ | (bccBackbendCluster ω β (bccSlab d t) (bccSeedBox d rStar) ∩
          bccSlabLevel d t).encard < (N : ℕ∞)}.Infinite} ⊆
        {ω | (∀ t : ℕ, (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩
            L t).Nonempty) ∧ {t : ℕ | (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩
            L t).encard < (N : ℕ∞)}.Infinite} ∪ (⋃ t : ℕ, B3t t) := by
    intro ω ⟨hinf, hbad⟩
    by_cases hall : ∀ t : ℕ, (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩ L t).Nonempty
    · left
      refine ⟨hall, ?_⟩
      have hsub_inj : Set.Infinite {t : ℕ | (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩
          L t).encard < (N : ℕ∞)} := by
        have h0_fin : ({0} : Set ℕ).Finite := Set.finite_singleton 0
        have hpos_inf : {t : ℕ | 0 < t ∧ (bccBackbendCluster ω β (bccSlab d t)
            (bccSeedBox d rStar) ∩ bccSlabLevel d t).encard < (N : ℕ∞)}.Infinite := by
          refine Set.Infinite.mono (fun t ht ↦ ?_) (hbad.sdiff h0_fin)
          exact ⟨Nat.pos_of_ne_zero fun h0 ↦ ht.2 (Set.mem_singleton_iff.mpr h0), ht.1⟩
        have h_eq : {t : ℕ | 0 < t ∧ (bccBackbendCluster ω β (bccSlab d t) (bccSeedBox d rStar) ∩
            bccSlabLevel d t).encard < (N : ℕ∞)} =
            Nat.succ '' {t : ℕ | (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩
              L t).encard < (N : ℕ∞)} := by
          ext t
          cases t with
          | zero => simp
          | succ t => simp [V, L]
        rw [h_eq] at hpos_inf
        exact hpos_inf.of_image Nat.succ
      exact hsub_inj
    · right
      push Not at hall
      obtain ⟨t, ht⟩ := hall
      exact Set.mem_iUnion.mpr ⟨t, hinf, ht⟩
  refine le_antisymm ?_ measureReal_nonneg
  calc μ.real _
      ≤ μ.real ({ω | (∀ t : ℕ, (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩
            L t).Nonempty) ∧ {t : ℕ | (bccBackbendCluster ω β (V t) (bccSeedBox d rStar) ∩
            L t).encard < (N : ℕ∞)}.Infinite} ∪ (⋃ t : ℕ, B3t t)) :=
          measureReal_mono hB1_sub (measure_ne_top μ _)
    _ ≤ μ.real _ + μ.real (⋃ t : ℕ, B3t t) := measureReal_union_le _ _
    _ = 0 := by rw [hB2, measureReal_def, hB3_null, ENNReal.toReal_zero, add_zero]

end ClaimA1

end Papers.arxiv_2108_10025
