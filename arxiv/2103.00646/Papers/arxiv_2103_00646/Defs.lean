module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Dieter Jungnickel,
   "Partitioned difference families: the storm has not yet passed", arXiv:2103.00646,
   https://arxiv.org/abs/2103.00646. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.DifferenceMatrix
public import PaperLib.Combinatorics.DifferenceFamily.Defs

import Mathlib.Data.Nat.Factorization.PrimePow

/-!
# Foundations for Partitioned Difference Families and Difference Matrices

Core definitions, transfer lemmas, and algebraic carriers for `arXiv:2103.00646` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. General `(v, K, λ)`-difference families (`IsGeneralDifferenceFamily`) and uniform bridge.
2. Uniform `(v, k, λ)`-DDFs (`IsDisjointDifferenceFamily`), invariance, union counting, and the
   unique uncovered element lemma when `λ = k - 1` and `2 ≤ k`.
3. `(v, K, λ)`-PDFs (`IsPartitionedDifferenceFamily`) and DDF→PDF singleton extension.
4. Direct-product ring `R_v` (`PrimePowerField`, `RingOfPrimePowers`), unit equivalences, and
   `Fintype.card (RingOfPrimePowers v) = v`.
5. Row-oriented `(v, k, 1)`-DMs and HDMs (`IsRowDifferenceMatrix`,
   `IsHomogeneousDifferenceMatrix`), bridged to `Matrix.IsDifferenceMatrix`, with HDM ↔ DM.

Source: `main.tex` (`arXiv:2103.00646`), lines 59–66, 82–83, 139–143.
-/

public section

namespace Papers.arxiv_2103_00646

open Finset
open scoped Matrix

section GeneralDF
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- A general `(v, K, lam)`-difference family in `G` has `|G| = v`, block-size multiset `K`,
and every nonzero `g ∈ G` appearing `lam` times as `x - y` across blocks. -/
def IsGeneralDifferenceFamily (v : ℕ) (K : Multiset ℕ) (lam : ℕ) (F : ι → Finset G) : Prop :=
  Fintype.card G = v ∧ (Finset.univ.val.map fun i ↦ #(F i)) = K ∧
    ∀ g : G, g ≠ 0 → ∑ i : ι, Finset.addDiffCount (F i) (F i) g = lam

/-- Definitional unfolding of `IsGeneralDifferenceFamily`. -/
lemma isGeneralDifferenceFamily_def (v : ℕ) (K : Multiset ℕ) (lam : ℕ) (F : ι → Finset G) :
    IsGeneralDifferenceFamily v K lam F = (Fintype.card G = v ∧
      (Finset.univ.val.map fun i ↦ #(F i)) = K ∧
        ∀ g : G, g ≠ 0 → ∑ i : ι, Finset.addDiffCount (F i) (F i) g = lam) := by rfl

/-- Characterization of `IsGeneralDifferenceFamily`. -/
@[simp, grind =] lemma isGeneralDifferenceFamily_iff {v : ℕ} {K : Multiset ℕ} {lam : ℕ}
    {F : ι → Finset G} : IsGeneralDifferenceFamily v K lam F ↔ (Fintype.card G = v ∧
      (Finset.univ.val.map fun i ↦ #(F i)) = K ∧
        ∀ g : G, g ≠ 0 → ∑ i : ι, Finset.addDiffCount (F i) (F i) g = lam) := by
  exact Iff.rfl

/-- The ambient group of a `(v, K, lam)`-difference family has order `v`. -/
lemma IsGeneralDifferenceFamily.card_group {v : ℕ} {K : Multiset ℕ} {lam : ℕ}
    {F : ι → Finset G} (hF : IsGeneralDifferenceFamily v K lam F) : Fintype.card G = v := hF.1
/-- The multiset of block cardinalities of a `(v, K, lam)`-difference family equals `K`. -/
lemma IsGeneralDifferenceFamily.blockSizes_eq {v : ℕ} {K : Multiset ℕ} {lam : ℕ}
    {F : ι → Finset G} (hF : IsGeneralDifferenceFamily v K lam F) :
    (Finset.univ.val.map fun i ↦ #(F i)) = K := hF.2.1
/-- Every nonzero group element appears `lam` times in the difference list of `F`. -/
lemma IsGeneralDifferenceFamily.sum_addDiffCount_eq {v : ℕ} {K : Multiset ℕ} {lam : ℕ}
    {F : ι → Finset G} (hF : IsGeneralDifferenceFamily v K lam F) {g : G} (hg : g ≠ 0) :
    ∑ i : ι, Finset.addDiffCount (F i) (F i) g = lam := hF.2.2 g hg

/-- A uniform `(v, k, lam)`-DF is a `(v, K, lam)`-DF with `K = replicate |ι| k`. -/
theorem isGeneralDifferenceFamily_replicate_of_isDifferenceFamily {v k lam : ℕ}
    {F : ι → Finset G} (hF : Finset.IsDifferenceFamily v k lam F) :
    IsGeneralDifferenceFamily v (Multiset.replicate (Fintype.card ι) k) lam F := by
  refine isGeneralDifferenceFamily_iff.mpr
    ⟨(Finset.isDifferenceFamily_iff.mp hF).1, ?_, fun g hg ↦ hF.sum_diffCount_eq hg⟩
  have hfun : (fun i : ι ↦ #(F i)) = fun _ ↦ k := funext fun i ↦ hF.card_block i
  rw [hfun, Multiset.map_const', ← Finset.card_def, Finset.card_univ]

/-- Equivalence between `IsGeneralDifferenceFamily` with `K = replicate |ι| k` and uniform DFs. -/
theorem isGeneralDifferenceFamily_replicate_iff_isDifferenceFamily {v k lam : ℕ}
    {F : ι → Finset G} :
    IsGeneralDifferenceFamily v (Multiset.replicate (Fintype.card ι) k) lam F ↔
      Finset.IsDifferenceFamily v k lam F := by
  constructor
  · intro hF
    refine (Finset.isDifferenceFamily_iff).mpr ⟨hF.card_group, fun i ↦ ?_, hF.2.2⟩
    have hmem : #(F i) ∈ Multiset.replicate (Fintype.card ι) k :=
      hF.blockSizes_eq ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    exact (Multiset.mem_replicate.mp hmem).2
  · exact isGeneralDifferenceFamily_replicate_of_isDifferenceFamily

end GeneralDF

section DisjointDF
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- A uniform `(v, k, lam)`-DDF is a `(v, k, lam)`-DF with pairwise disjoint blocks. -/
def IsDisjointDifferenceFamily (v k lam : ℕ) (F : ι → Finset G) : Prop :=
  Finset.IsDifferenceFamily v k lam F ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j))

/-- Definitional unfolding of `IsDisjointDifferenceFamily`. -/
lemma isDisjointDifferenceFamily_def (v k lam : ℕ) (F : ι → Finset G) :
    IsDisjointDifferenceFamily v k lam F =
      (Finset.IsDifferenceFamily v k lam F ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j))) := by rfl
/-- Characterization of `IsDisjointDifferenceFamily`. -/
@[simp, grind =] lemma isDisjointDifferenceFamily_iff {v k lam : ℕ} {F : ι → Finset G} :
    IsDisjointDifferenceFamily v k lam F ↔
      Finset.IsDifferenceFamily v k lam F ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) := by
  exact Iff.rfl
/-- Underlying uniform difference family of a DDF. -/
lemma IsDisjointDifferenceFamily.isDifferenceFamily {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) : Finset.IsDifferenceFamily v k lam F := hF.1
/-- Pairwise disjointness of the blocks of a DDF. -/
lemma IsDisjointDifferenceFamily.pairwise_disjoint {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) : Pairwise (fun i j ↦ Disjoint (F i) (F j)) :=
  hF.2
/-- The ambient group of a `(v, k, lam)`-DDF has order `v`. -/
lemma IsDisjointDifferenceFamily.card_group {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) : Fintype.card G = v :=
  (Finset.isDifferenceFamily_iff.mp hF.isDifferenceFamily).1
/-- Every block of a `(v, k, lam)`-DDF has cardinality `k`. -/
lemma IsDisjointDifferenceFamily.card_block {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) (i : ι) : #(F i) = k :=
  hF.isDifferenceFamily.card_block i
/-- Every nonzero element occurs `lam` times as a difference in a `(v, k, lam)`-DDF. -/
lemma IsDisjointDifferenceFamily.sum_addDiffCount_eq {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) {g : G} (hg : g ≠ 0) :
    ∑ i : ι, Finset.addDiffCount (F i) (F i) g = lam :=
  hF.isDifferenceFamily.sum_diffCount_eq hg

/-- Counting identity for a `(v, k, lam)`-DDF: `|ι| * (k * (k - 1)) = lam * (v - 1)`. -/
theorem IsDisjointDifferenceFamily.counting_eq {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) :
    Fintype.card ι * (k * (k - 1)) = lam * (v - 1) := hF.isDifferenceFamily.counting_eq

/-- Viewing a `(v, k, lam)`-DDF as a general `(v, K, lam)`-difference family. -/
theorem IsDisjointDifferenceFamily.isGeneralDifferenceFamily {v k lam : ℕ}
    {F : ι → Finset G} (hF : IsDisjointDifferenceFamily v k lam F) :
    IsGeneralDifferenceFamily v (Multiset.replicate (Fintype.card ι) k) lam F :=
  isGeneralDifferenceFamily_replicate_of_isDifferenceFamily hF.isDifferenceFamily

/-- Transport along an additive group isomorphism preserves and reflects DDFs. -/
theorem isDisjointDifferenceFamily_map_addEquiv_iff {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] (e : G ≃+ H) {v k lam : ℕ} {F : ι → Finset G} :
    IsDisjointDifferenceFamily v k lam (fun i ↦ (F i).map e.toEmbedding) ↔
      IsDisjointDifferenceFamily v k lam F := by
  simp only [isDisjointDifferenceFamily_iff, AddEquiv.isDifferenceFamily_map_iff]
  exact and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ Finset.disjoint_map e.toEmbedding

/-- Reindexing along an equivalence `σ : ι' ≃ ι` preserves and reflects DDFs. -/
theorem isDisjointDifferenceFamily_comp_equiv_iff {ι' : Type*} [Fintype ι'] (σ : ι' ≃ ι)
    {v k lam : ℕ} {F : ι → Finset G} :
    IsDisjointDifferenceFamily v k lam (fun i ↦ F (σ i)) ↔
      IsDisjointDifferenceFamily v k lam F := by
  simp only [isDisjointDifferenceFamily_iff, Finset.isDifferenceFamily_iff]
  refine and_congr (and_congr_right fun _ ↦ and_congr ?_ ?_) ?_
  · exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩
  · exact forall₂_congr fun g _ ↦ by
      rw [Equiv.sum_comp σ (fun i ↦ Finset.addDiffCount (F i) (F i) g)]
  · exact ⟨fun h i j hij ↦ by simpa using h (σ.symm.injective.ne hij),
      fun h i j hij ↦ h (σ.injective.ne hij)⟩

/-- Over a `Unique` index type, a `(v, k, lam)`-DDF is equivalent to a `(v, k, lam)`-DS. -/
theorem isDisjointDifferenceFamily_unique_iff_isDifferenceSet [Unique ι] {v k lam : ℕ}
    {F : ι → Finset G} :
    IsDisjointDifferenceFamily v k lam F ↔ (F default).IsDifferenceSet v k lam := by
  rw [isDisjointDifferenceFamily_iff, Finset.isDifferenceFamily_unique_iff]
  exact and_iff_left fun i j hij ↦ False.elim (hij (Subsingleton.elim i j))

/-- Simultaneous right translation by a fixed `c : G` preserves DDFs. -/
theorem IsDisjointDifferenceFamily.image_add_right {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) (c : G) :
    IsDisjointDifferenceFamily v k lam (fun i ↦ (F i).image (· + c)) :=
  ⟨hF.isDifferenceFamily.image_add_right (fun _ ↦ c), fun _ _ hij ↦
    (Finset.disjoint_image (add_left_injective c)).mpr (hF.pairwise_disjoint hij)⟩

/-- The union of the blocks of a `(v, k, lam)`-DDF has cardinality `|ι| * k`. -/
theorem IsDisjointDifferenceFamily.card_biUnion {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) :
    #(Finset.univ.biUnion F) = Fintype.card ι * k := by
  rw [Finset.card_biUnion (fun _ _ _ _ hij ↦ hF.pairwise_disjoint hij)]
  simp only [hF.card_block, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- For a `(u, k, k - 1)`-DDF with `2 ≤ k`, the union of all blocks covers `u - 1` elements. -/
theorem IsDisjointDifferenceFamily.card_biUnion_eq_pred {u k : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily u k (k - 1) F) (hk : 2 ≤ k) :
    #(Finset.univ.biUnion F) = u - 1 := by
  have hcount : (Fintype.card ι * k) * (k - 1) = (u - 1) * (k - 1) := by
    calc (Fintype.card ι * k) * (k - 1) = Fintype.card ι * (k * (k - 1)) := Nat.mul_assoc _ _ _
      _ = (k - 1) * (u - 1) := hF.counting_eq
      _ = (u - 1) * (k - 1) := Nat.mul_comm _ _
  rw [hF.card_biUnion, Nat.mul_right_cancel (by omega) hcount]

/-- For a `(u, k, k - 1)`-DDF with `2 ≤ k`, there is a unique element not in any block. -/
theorem IsDisjointDifferenceFamily.existsUnique_notMem_of_index_pred {u k : ℕ}
    {F : ι → Finset G} (hF : IsDisjointDifferenceFamily u k (k - 1) F) (hk : 2 ≤ k) :
    ∃! g : G, g ∉ Finset.univ.biUnion F := by
  have hu : 0 < u := hF.card_group ▸ Fintype.card_pos
  have hdiff : #(Finset.univ \ Finset.univ.biUnion F) = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hF.card_group,
      hF.card_biUnion_eq_pred hk]; omega
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hdiff
  refine ⟨g, (Finset.mem_sdiff.mp (hg ▸ Finset.mem_singleton_self g)).2, fun g' hg' ↦ ?_⟩
  have hmem : g' ∈ Finset.univ \ Finset.univ.biUnion F :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ g', hg'⟩
  rw [hg] at hmem; exact Finset.mem_singleton.mp hmem

end DisjointDF

section PartitionedDF
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- A `(v, K, lam)`-PDF is a `(v, K, lam)`-DF whose blocks partition `G`. -/
def IsPartitionedDifferenceFamily (v : ℕ) (K : Multiset ℕ) (lam : ℕ) (F : ι → Finset G) : Prop :=
  IsGeneralDifferenceFamily v K lam F ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
    Finset.univ.biUnion F = Finset.univ

/-- Definitional unfolding of `IsPartitionedDifferenceFamily`. -/
lemma isPartitionedDifferenceFamily_def (v : ℕ) (K : Multiset ℕ) (lam : ℕ) (F : ι → Finset G) :
    IsPartitionedDifferenceFamily v K lam F = (IsGeneralDifferenceFamily v K lam F ∧
      Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧ Finset.univ.biUnion F = Finset.univ) := by rfl
/-- Characterization of `IsPartitionedDifferenceFamily`. -/
@[simp, grind =] lemma isPartitionedDifferenceFamily_iff {v : ℕ} {K : Multiset ℕ} {lam : ℕ}
    {F : ι → Finset G} : IsPartitionedDifferenceFamily v K lam F ↔
      (IsGeneralDifferenceFamily v K lam F ∧ Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧
        Finset.univ.biUnion F = Finset.univ) := by exact Iff.rfl
/-- Underlying general difference family of a PDF. -/
lemma IsPartitionedDifferenceFamily.isGeneralDifferenceFamily {v : ℕ} {K : Multiset ℕ}
    {lam : ℕ} {F : ι → Finset G} (hF : IsPartitionedDifferenceFamily v K lam F) :
    IsGeneralDifferenceFamily v K lam F := hF.1
/-- Pairwise disjointness of the blocks of a PDF. -/
lemma IsPartitionedDifferenceFamily.pairwise_disjoint {v : ℕ} {K : Multiset ℕ} {lam : ℕ}
    {F : ι → Finset G} (hF : IsPartitionedDifferenceFamily v K lam F) :
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) := hF.2.1
/-- The blocks of a PDF cover all elements of `G`. -/
lemma IsPartitionedDifferenceFamily.biUnion_eq_univ {v : ℕ} {K : Multiset ℕ} {lam : ℕ}
    {F : ι → Finset G} (hF : IsPartitionedDifferenceFamily v K lam F) :
    Finset.univ.biUnion F = Finset.univ := hF.2.2

omit [Fintype G] in
private lemma addDiffCount_singleton_self_of_ne_zero (a : G) {g : G} (hg : g ≠ 0) :
    Finset.addDiffCount ({a} : Finset G) {a} g = 0 := by
  rw [Finset.addDiffCount_singleton, add_neg_cancel]; simp [hg.symm]

/-- Extending a `(v, k, lam)`-DDF by singletons `{g}` for all uncovered `g ∉ ⋃ i, F i`
produces a `(v, K, lam)`-PDF on `ι ⊕ {g : G // g ∉ Finset.univ.biUnion F}`. -/
theorem isPartitionedDifferenceFamily_sumElim_singletons {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) :
    IsPartitionedDifferenceFamily v
      (Multiset.replicate (Fintype.card ι) k + Multiset.replicate (v - Fintype.card ι * k) 1)
      lam (Sum.elim F fun g : {g : G // g ∉ Finset.univ.biUnion F} ↦ {g.1}) := by
  classical
  let U : Finset G := Finset.univ.biUnion F
  let ι' := ι ⊕ {g : G // g ∉ U}
  let F' : ι' → Finset G := Sum.elim F fun g ↦ {g.1}
  have hUnc : Fintype.card {g : G // g ∉ U} = v - Fintype.card ι * k := by
    rw [Fintype.card_subtype_compl, hF.card_group, Fintype.card_coe U, hF.card_biUnion]
  refine isPartitionedDifferenceFamily_iff.mpr
    ⟨isGeneralDifferenceFamily_iff.mpr ⟨hF.card_group, ?_, fun g hg ↦ ?_⟩, ?_, ?_⟩
  · have hsumUniv : (Finset.univ : Finset ι').val = (Finset.univ : Finset ι).val.map Sum.inl +
        (Finset.univ : Finset {g : G // g ∉ U}).val.map Sum.inr := by
      have hunivEq : (Finset.univ : Finset ι') =
          (Finset.univ : Finset ι).disjSum (Finset.univ : Finset {g : G // g ∉ U}) := by
        ext x; cases x <;> simp
      rw [hunivEq, Finset.val_disjSum]; rfl
    rw [hsumUniv, Multiset.map_add, Multiset.map_map, Multiset.map_map]
    refine congrArg₂ (· + ·) hF.isGeneralDifferenceFamily.blockSizes_eq ?_
    change (Finset.univ : Finset {g : G // g ∉ U}).val.map (fun x ↦ #(F' (Sum.inr x))) = _
    have hfun : (fun x : {g : G // g ∉ U} ↦ #(F' (Sum.inr x))) = fun _ ↦ 1 :=
      funext fun x ↦ Finset.card_singleton x.1
    rw [hfun, Multiset.map_const', ← Finset.card_def, Finset.card_univ, hUnc]
  · rw [Fintype.sum_sum_type]
    have hzero : (∑ x : {g : G // g ∉ U},
        Finset.addDiffCount (F' (Sum.inr x)) (F' (Sum.inr x)) g) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ addDiffCount_singleton_self_of_ne_zero x.1 hg
    change (∑ i : ι, Finset.addDiffCount (F i) (F i) g) +
        (∑ x : {g : G // g ∉ U}, Finset.addDiffCount (F' (Sum.inr x)) (F' (Sum.inr x)) g) = lam
    rw [hzero, add_zero]; exact hF.sum_addDiffCount_eq hg
  · intro x y hxy; rcases x with i | x <;> rcases y with j | y
    · exact hF.pairwise_disjoint (fun h ↦ hxy (congrArg Sum.inl h))
    · exact Finset.disjoint_singleton_right.mpr fun hx ↦
        y.2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hx⟩)
    · exact Finset.disjoint_singleton_left.mpr fun hy ↦
        x.2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hy⟩)
    · exact Finset.disjoint_singleton.mpr fun h ↦ hxy (congrArg Sum.inr (Subtype.ext h))
  · ext a; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    by_cases ha : a ∈ U
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha; exact ⟨Sum.inl i, hi⟩
    · exact ⟨Sum.inr ⟨a, ha⟩, Finset.mem_singleton_self a⟩

end PartitionedDF

section PartitionedDFExtension
universe u₁ u₂

/-- Every `(v, k, lam)`-DDF can be extended to a `(v, K, lam)`-PDF by adjoining singletons. -/
theorem IsDisjointDifferenceFamily.exists_partitioned_extension {G : Type u₁} [AddGroup G]
    [Fintype G] [DecidableEq G] {ι : Type u₂} [Fintype ι] {v k lam : ℕ} {F : ι → Finset G}
    (hF : IsDisjointDifferenceFamily v k lam F) :
    ∃ (ι' : Type (max u₁ u₂)) (_ : Fintype ι') (F' : ι' → Finset G),
      IsPartitionedDifferenceFamily v
        (Multiset.replicate (Fintype.card ι) k + Multiset.replicate (v - Fintype.card ι * k) 1)
        lam F' :=
  ⟨ι ⊕ {g : G // g ∉ Finset.univ.biUnion F}, inferInstance,
    Sum.elim F (fun g ↦ {g.1}), isPartitionedDifferenceFamily_sumElim_singletons hF⟩

end PartitionedDFExtension

section RingOfPrimePowers

/-- The Galois field factor of order `p ^ v.factorization p` at `p ∈ v.primeFactors`. -/
def PrimePowerField (v : ℕ) (p : v.primeFactors) : Type :=
  @GaloisField p.1 ⟨Nat.prime_of_mem_primeFactors p.2⟩ (v.factorization p.1)

noncomputable instance instFieldPrimePowerField (v : ℕ) (p : v.primeFactors) :
    Field (PrimePowerField v p) := by
  let _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  exact inferInstanceAs (Field (GaloisField p.1 (v.factorization p.1)))
noncomputable instance instFintypePrimePowerField (v : ℕ) (p : v.primeFactors) :
    Fintype (PrimePowerField v p) := by
  let _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have : Finite (PrimePowerField v p) :=
    inferInstanceAs (Finite (GaloisField p.1 (v.factorization p.1)))
  exact Fintype.ofFinite (PrimePowerField v p)
noncomputable instance instDecidableEqPrimePowerField (v : ℕ) (p : v.primeFactors) :
    DecidableEq (PrimePowerField v p) := Classical.decEq _
noncomputable instance instInhabitedPrimePowerField (v : ℕ) (p : v.primeFactors) :
    Inhabited (PrimePowerField v p) := ⟨0⟩
noncomputable instance instCharPPrimePowerField (v : ℕ) (p : v.primeFactors) :
    CharP (PrimePowerField v p) p.1 := by
  let _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  exact inferInstanceAs (CharP (GaloisField p.1 (v.factorization p.1)) p.1)

/-- Each prime-power field factor `PrimePowerField v p` has order `p ^ (v.factorization p)`. -/
theorem card_primePowerField {v : ℕ} (p : v.primeFactors) :
    Fintype.card (PrimePowerField v p) = p.1 ^ (v.factorization p.1) := by
  let _ : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have hne : v.factorization p.1 ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact p.2)
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p.1 (v.factorization p.1) hne

/-- Ring isomorphism `PrimePowerField v p ≃+* GaloisField p.1 (v.factorization p.1)`. -/
noncomputable def primePowerFieldEquivGaloisField {v : ℕ} (p : v.primeFactors)
    [hp : Fact p.1.Prime] : PrimePowerField v p ≃+* GaloisField p.1 (v.factorization p.1) := by
  let inst : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
  have heq : hp = inst := Subsingleton.elim _ _; subst heq; exact RingEquiv.refl _

/-- Canonical direct-product ring `R_v` of order `v` over the prime-power Galois fields of `v`. -/
@[ext] structure RingOfPrimePowers (v : ℕ) where
  /-- Coordinate projection onto `PrimePowerField v p` at `p ∈ v.primeFactors`. -/
  val : ∀ p : v.primeFactors, PrimePowerField v p

noncomputable instance instCommRingRingOfPrimePowers (v : ℕ) : CommRing (RingOfPrimePowers v) :=
  let _ : Zero (RingOfPrimePowers v) := ⟨⟨0⟩⟩; let _ : One (RingOfPrimePowers v) := ⟨⟨1⟩⟩
  let _ : Add (RingOfPrimePowers v) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
  let _ : Mul (RingOfPrimePowers v) := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩
  let _ : Neg (RingOfPrimePowers v) := ⟨fun x ↦ ⟨-x.val⟩⟩
  let _ : Sub (RingOfPrimePowers v) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
  let _ : SMul ℕ (RingOfPrimePowers v) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
  let _ : SMul ℤ (RingOfPrimePowers v) := ⟨fun z x ↦ ⟨z • x.val⟩⟩
  let _ : Pow (RingOfPrimePowers v) ℕ := ⟨fun x n ↦ ⟨x.val ^ n⟩⟩
  let _ : NatCast (RingOfPrimePowers v) := ⟨fun n ↦ ⟨n⟩⟩
  let _ : IntCast (RingOfPrimePowers v) := ⟨fun z ↦ ⟨z⟩⟩
  Function.Injective.commRing RingOfPrimePowers.val (fun _ _ ↦ RingOfPrimePowers.ext)
    rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
noncomputable instance instFintypeRingOfPrimePowers (v : ℕ) : Fintype (RingOfPrimePowers v) :=
  Fintype.ofEquiv (∀ p : v.primeFactors, PrimePowerField v p)
    ⟨RingOfPrimePowers.mk, RingOfPrimePowers.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
noncomputable instance instDecidableEqRingOfPrimePowers (v : ℕ) :
    DecidableEq (RingOfPrimePowers v) := Classical.decEq _
noncomputable instance instInhabitedRingOfPrimePowers (v : ℕ) :
    Inhabited (RingOfPrimePowers v) := ⟨0⟩

@[simp] lemma RingOfPrimePowers.val_mk {v : ℕ}
    (f : ∀ p : v.primeFactors, PrimePowerField v p) : (RingOfPrimePowers.mk f).val = f := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_zero (v : ℕ) (p : v.primeFactors) :
    (0 : RingOfPrimePowers v).val p = 0 := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_one (v : ℕ) (p : v.primeFactors) :
    (1 : RingOfPrimePowers v).val p = 1 := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_add {v : ℕ} (x y : RingOfPrimePowers v)
    (p : v.primeFactors) : (x + y).val p = x.val p + y.val p := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_mul {v : ℕ} (x y : RingOfPrimePowers v)
    (p : v.primeFactors) : (x * y).val p = x.val p * y.val p := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_neg {v : ℕ} (x : RingOfPrimePowers v)
    (p : v.primeFactors) : (-x).val p = -x.val p := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_sub {v : ℕ} (x y : RingOfPrimePowers v)
    (p : v.primeFactors) : (x - y).val p = x.val p - y.val p := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_nsmul {v : ℕ} (n : ℕ) (x : RingOfPrimePowers v)
    (p : v.primeFactors) : (n • x).val p = n • x.val p := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_zsmul {v : ℕ} (z : ℤ) (x : RingOfPrimePowers v)
    (p : v.primeFactors) : (z • x).val p = z • x.val p := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_npow {v : ℕ} (x : RingOfPrimePowers v) (n : ℕ)
    (p : v.primeFactors) : (x ^ n).val p = x.val p ^ n := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_natCast (v n : ℕ) (p : v.primeFactors) :
    (n : RingOfPrimePowers v).val p = n := rfl
@[simp, grind =] lemma RingOfPrimePowers.val_intCast (v : ℕ) (z : ℤ) (p : v.primeFactors) :
    (z : RingOfPrimePowers v).val p = z := rfl

/-- Canonical ring isomorphism `RingOfPrimePowers v ≃+* ∀ p, PrimePowerField v p`. -/
noncomputable def RingOfPrimePowers.equivPi (v : ℕ) :
    RingOfPrimePowers v ≃+* ∀ p : v.primeFactors, PrimePowerField v p where
  toFun := RingOfPrimePowers.val; invFun := RingOfPrimePowers.mk
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

@[simp, grind =] lemma RingOfPrimePowers.equivPi_apply {v : ℕ} (x : RingOfPrimePowers v) :
    RingOfPrimePowers.equivPi v x = x.val := by rfl
@[simp, grind =] lemma RingOfPrimePowers.equivPi_symm_apply {v : ℕ}
    (f : ∀ p : v.primeFactors, PrimePowerField v p) :
    (RingOfPrimePowers.equivPi v).symm f = ⟨f⟩ := by rfl

/-- Canonical unit-group isomorphism `(RingOfPrimePowers v)ˣ ≃* ∀ p, (PrimePowerField v p)ˣ`. -/
noncomputable def RingOfPrimePowers.unitsEquivPi (v : ℕ) :
    (RingOfPrimePowers v)ˣ ≃* ∀ p : v.primeFactors, (PrimePowerField v p)ˣ :=
  (Units.mapEquiv (RingOfPrimePowers.equivPi v).toMulEquiv).trans MulEquiv.piUnits

@[simp, grind =] lemma RingOfPrimePowers.unitsEquivPi_apply {v : ℕ}
    (u : (RingOfPrimePowers v)ˣ) (p : v.primeFactors) :
    ((RingOfPrimePowers.unitsEquivPi v u p : (PrimePowerField v p)ˣ) : PrimePowerField v p) =
      (u : RingOfPrimePowers v).val p := by rfl
@[simp, grind =] lemma RingOfPrimePowers.unitsEquivPi_symm_val {v : ℕ}
    (u : ∀ p : v.primeFactors, (PrimePowerField v p)ˣ) (p : v.primeFactors) :
    ((RingOfPrimePowers.unitsEquivPi v).symm u : RingOfPrimePowers v).val p = (u p : _) := by rfl

/-- Characterization of units in `RingOfPrimePowers v` by nonvanishing coordinates. -/
theorem RingOfPrimePowers.isUnit_iff {v : ℕ} (x : RingOfPrimePowers v) :
    IsUnit x ↔ ∀ p : v.primeFactors, x.val p ≠ 0 := by
  constructor
  · rintro ⟨u, rfl⟩ p
    have hu : IsUnit ((u : RingOfPrimePowers v).val p) :=
      ⟨RingOfPrimePowers.unitsEquivPi v u p, rfl⟩
    exact hu.ne_zero
  · intro hx
    refine ⟨(RingOfPrimePowers.unitsEquivPi v).symm fun p ↦ Units.mk0 (x.val p) (hx p), ?_⟩
    ext p; simp

/-- For every positive integer `v`, `RingOfPrimePowers v` has cardinality `v`. -/
theorem card_ringOfPrimePowers {v : ℕ} (hv : 0 < v) :
    Fintype.card (RingOfPrimePowers v) = v := by
  rw [Fintype.card_congr (RingOfPrimePowers.equivPi v).toEquiv, Fintype.card_pi]
  simp only [card_primePowerField]
  rw [Finset.prod_coe_sort v.primeFactors (fun p ↦ p ^ v.factorization p),
    ← Nat.support_factorization v]
  exact Nat.prod_factorization_pow_eq_self hv.ne'

/-- For every integer `v > 1`, `RingOfPrimePowers v` is nontrivial. -/
theorem nontrivial_ringOfPrimePowers {v : ℕ} (hv : 1 < v) :
    Nontrivial (RingOfPrimePowers v) :=
  Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_ringOfPrimePowers (by omega)]; exact hv)

end RingOfPrimePowers

section DifferenceMatrix
variable {H : Type*} [AddGroup H] [Fintype H]

/-- A `k × v` matrix `M` over `H` (`|H| = v`) is a row-oriented `(v, k, 1)`-difference matrix
if `Mᵀ` is a `Matrix.IsDifferenceMatrix 1`. -/
def IsRowDifferenceMatrix (v k : ℕ) (M : Matrix (Fin k) (Fin v) H) : Prop :=
  Fintype.card H = v ∧ Mᵀ.IsDifferenceMatrix 1

/-- Definitional unfolding of `IsRowDifferenceMatrix`. -/
lemma isRowDifferenceMatrix_def (v k : ℕ) (M : Matrix (Fin k) (Fin v) H) :
    IsRowDifferenceMatrix v k M = (Fintype.card H = v ∧ Mᵀ.IsDifferenceMatrix 1) := by rfl
/-- Characterization of `IsRowDifferenceMatrix`. -/
@[simp, grind =] lemma isRowDifferenceMatrix_iff {v k : ℕ} {M : Matrix (Fin k) (Fin v) H} :
    IsRowDifferenceMatrix v k M ↔ Fintype.card H = v ∧ Mᵀ.IsDifferenceMatrix 1 := by
  exact Iff.rfl
/-- The group underlying a `(v, k, 1)`-difference matrix has order `v`. -/
lemma IsRowDifferenceMatrix.card_group {v k : ℕ} {M : Matrix (Fin k) (Fin v) H}
    (hM : IsRowDifferenceMatrix v k M) : Fintype.card H = v := hM.1
/-- The transpose of a `(v, k, 1)`-DM satisfies `Matrix.IsDifferenceMatrix 1`. -/
lemma IsRowDifferenceMatrix.transpose_isDifferenceMatrix {v k : ℕ}
    {M : Matrix (Fin k) (Fin v) H} (hM : IsRowDifferenceMatrix v k M) :
    Mᵀ.IsDifferenceMatrix 1 := hM.2

/-- A `k × v` matrix over `H` is a `(v, k, 1)`-DM iff `|H| = v` and every difference of two
distinct rows is a bijection `Fin v → H`. -/
theorem isRowDifferenceMatrix_iff_bijective {v k : ℕ} {M : Matrix (Fin k) (Fin v) H} :
    IsRowDifferenceMatrix v k M ↔ Fintype.card H = v ∧
      ∀ i₁ i₂ : Fin k, i₁ ≠ i₂ → Function.Bijective (fun j : Fin v ↦ M i₁ j - M i₂ j) := by
  let _ : DecidableEq H := Classical.decEq H
  rw [isRowDifferenceMatrix_iff, Matrix.isDifferenceMatrix_iff]
  constructor
  · rintro ⟨hv, _, hdiff⟩
    refine ⟨hv, fun i₁ i₂ hi ↦ ⟨fun j₁ j₂ hj ↦ ?_, fun d ↦ ?_⟩⟩
    · have hcard := hdiff i₁ i₂ hi (M i₁ j₁ - M i₂ j₁)
      exact Finset.card_le_one.mp hcard.le j₁
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, by simp⟩) j₂ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ j₂, by simpa [Matrix.transpose_apply] using hj.symm⟩)
    · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hdiff i₁ i₂ hi d)
      have hmem : j ∈ Finset.univ.filter fun i : Fin v ↦ Mᵀ i i₁ - Mᵀ i i₂ = d :=
        hj ▸ Finset.mem_singleton_self j
      exact ⟨j, by simpa [Matrix.transpose_apply] using (Finset.mem_filter.mp hmem).2⟩
  · rintro ⟨hv, hbij⟩
    refine ⟨hv, ⟨by simp [hv], fun i₁ i₂ hi d ↦ ?_⟩⟩
    obtain ⟨j₀, hj₀⟩ := (hbij i₁ i₂ hi).2 d
    have hset : (Finset.univ.filter fun j : Fin v ↦ Mᵀ j i₁ - Mᵀ j i₂ = d) = {j₀} := by
      refine Finset.ext fun j ↦ ?_
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, Matrix.transpose_apply]
      exact ⟨fun hj ↦ (hbij i₁ i₂ hi).1 (hj.trans hj₀.symm), fun hj ↦ hj ▸ hj₀⟩
    rw [hset, Finset.card_singleton]

/-- Every difference of two distinct rows of a `(v, k, 1)`-DM is a bijection `Fin v → H`. -/
lemma IsRowDifferenceMatrix.bijective_sub {v k : ℕ} {M : Matrix (Fin k) (Fin v) H}
    (hM : IsRowDifferenceMatrix v k M) {i₁ i₂ : Fin k} (hi : i₁ ≠ i₂) :
    Function.Bijective (fun j : Fin v ↦ M i₁ j - M i₂ j) :=
  (isRowDifferenceMatrix_iff_bijective.mp hM).2 i₁ i₂ hi

/-- A `(v, k, 1)`-DM is homogeneous if every row is also a bijection `Fin v → H`. -/
def IsHomogeneousDifferenceMatrix (v k : ℕ) (M : Matrix (Fin k) (Fin v) H) : Prop :=
  IsRowDifferenceMatrix v k M ∧ ∀ i : Fin k, Function.Bijective (fun j : Fin v ↦ M i j)

/-- Definitional unfolding of `IsHomogeneousDifferenceMatrix`. -/
lemma isHomogeneousDifferenceMatrix_def (v k : ℕ) (M : Matrix (Fin k) (Fin v) H) :
    IsHomogeneousDifferenceMatrix v k M = (IsRowDifferenceMatrix v k M ∧
      ∀ i : Fin k, Function.Bijective (fun j : Fin v ↦ M i j)) := by rfl
/-- Characterization of `IsHomogeneousDifferenceMatrix`. -/
@[simp, grind =] lemma isHomogeneousDifferenceMatrix_iff {v k : ℕ}
    {M : Matrix (Fin k) (Fin v) H} : IsHomogeneousDifferenceMatrix v k M ↔
      (IsRowDifferenceMatrix v k M ∧ ∀ i : Fin k, Function.Bijective (fun j : Fin v ↦ M i j)) := by
  exact Iff.rfl
/-- Underlying row-oriented difference matrix of a homogeneous difference matrix. -/
lemma IsHomogeneousDifferenceMatrix.isRowDifferenceMatrix {v k : ℕ}
    {M : Matrix (Fin k) (Fin v) H} (hM : IsHomogeneousDifferenceMatrix v k M) :
    IsRowDifferenceMatrix v k M := hM.1
/-- Each row of a homogeneous difference matrix is a bijection `Fin v → H`. -/
lemma IsHomogeneousDifferenceMatrix.bijective_row {v k : ℕ} {M : Matrix (Fin k) (Fin v) H}
    (hM : IsHomogeneousDifferenceMatrix v k M) (i : Fin k) :
    Function.Bijective (fun j : Fin v ↦ M i j) := hM.2 i
/-- The group underlying a `(v, k, 1)`-HDM has order `v`. -/
lemma IsHomogeneousDifferenceMatrix.card_group {v k : ℕ} {M : Matrix (Fin k) (Fin v) H}
    (hM : IsHomogeneousDifferenceMatrix v k M) : Fintype.card H = v :=
  hM.isRowDifferenceMatrix.card_group

/-- Adding a `0`-row as row `0` to a `(v, k, 1)`-HDM produces a `(v, k + 1, 1)`-DM. -/
theorem isRowDifferenceMatrix_consZero_of_homogeneous {v k : ℕ}
    {M : Matrix (Fin k) (Fin v) H} (hM : IsHomogeneousDifferenceMatrix v k M) :
    IsRowDifferenceMatrix v (k + 1) (Matrix.of (Fin.cons (fun _ ↦ (0 : H)) (fun i ↦ M i))) := by
  let M' := Matrix.of (Fin.cons (fun _ ↦ (0 : H)) (fun i ↦ M i))
  rw [isRowDifferenceMatrix_iff_bijective]
  refine ⟨hM.card_group, fun i₁ i₂ hi ↦ ?_⟩
  cases i₁ using Fin.cases with
  | zero => cases i₂ using Fin.cases with
    | zero => exact False.elim (hi rfl)
    | succ j₂ =>
      have heq : (fun j : Fin v ↦ M' 0 j - M' j₂.succ j) = (-·) ∘ (fun j ↦ M j₂ j) := by
        ext j; simp [M', zero_sub]
      rw [heq]; exact (Equiv.neg H).bijective.comp (hM.bijective_row j₂)
  | succ j₁ => cases i₂ using Fin.cases with
    | zero =>
      have heq : (fun j : Fin v ↦ M' j₁.succ j - M' 0 j) = fun j ↦ M j₁ j := by
        ext j; simp [M', sub_zero]
      rw [heq]; exact hM.bijective_row j₁
    | succ j₂ =>
      have heq : (fun j : Fin v ↦ M' j₁.succ j - M' j₂.succ j) = fun j ↦ M j₁ j - M j₂ j := by
        ext j; simp [M']
      rw [heq]; exact hM.isRowDifferenceMatrix.bijective_sub fun h ↦ hi (congrArg Fin.succ h)

/-- Normalizing a `(v, k + 1, 1)`-DM by right-subtracting row `0` preserves
`IsRowDifferenceMatrix` and produces a `0`-row at index `0`. -/
theorem isRowDifferenceMatrix_sub_rowZero {v k : ℕ} {M : Matrix (Fin (k + 1)) (Fin v) H}
    (hM : IsRowDifferenceMatrix v (k + 1) M) :
    IsRowDifferenceMatrix v (k + 1) (Matrix.of fun i j ↦ M i j - M 0 j) ∧
      ∀ j : Fin v, (Matrix.of fun i j ↦ M i j - M 0 j) 0 j = 0 := by
  refine ⟨isRowDifferenceMatrix_iff_bijective.mpr ⟨hM.card_group, fun i₁ i₂ hi ↦ ?_⟩, ?_⟩
  · have heq : (fun j : Fin v ↦ (M i₁ j - M 0 j) - (M i₂ j - M 0 j)) =
        fun j : Fin v ↦ M i₁ j - M i₂ j := by ext j; simp [sub_eq_add_neg, add_assoc]
    simpa only [Matrix.of_apply, heq] using hM.bijective_sub hi
  · intro j; simp [sub_self]

/-- Deleting row `0` after normalizing a `(v, k + 1, 1)`-DM yields a `(v, k, 1)`-HDM. -/
theorem isHomogeneousDifferenceMatrix_normalize_of_rowDM {v k : ℕ}
    {M : Matrix (Fin (k + 1)) (Fin v) H} (hM : IsRowDifferenceMatrix v (k + 1) M) :
    IsHomogeneousDifferenceMatrix v k (Matrix.of fun i j ↦ M i.succ j - M 0 j) := by
  refine ⟨isRowDifferenceMatrix_iff_bijective.mpr ⟨hM.card_group, fun i₁ i₂ hi ↦ ?_⟩, fun i ↦ ?_⟩
  · have heq : (fun j : Fin v ↦ (M i₁.succ j - M 0 j) - (M i₂.succ j - M 0 j)) =
        fun j : Fin v ↦ M i₁.succ j - M i₂.succ j := by ext j; simp [sub_eq_add_neg, add_assoc]
    simpa only [Matrix.of_apply, heq] using hM.bijective_sub (Fin.succ_injective _ |>.ne hi)
  · simpa only [Matrix.of_apply] using hM.bijective_sub (Fin.succ_ne_zero i)

/-- Equivalence between the existence of a `(v, k, 1)`-HDM and a `(v, k + 1, 1)`-DM over `H`. -/
theorem exists_isHomogeneousDifferenceMatrix_iff_exists_isRowDifferenceMatrix_succ (v k : ℕ) :
    (∃ M : Matrix (Fin k) (Fin v) H, IsHomogeneousDifferenceMatrix v k M) ↔
      (∃ M : Matrix (Fin (k + 1)) (Fin v) H, IsRowDifferenceMatrix v (k + 1) M) :=
  ⟨fun ⟨_, hM⟩ ↦ ⟨_, isRowDifferenceMatrix_consZero_of_homogeneous hM⟩,
    fun ⟨_, hM⟩ ↦ ⟨_, isHomogeneousDifferenceMatrix_normalize_of_rowDM hM⟩⟩

end DifferenceMatrix

end Papers.arxiv_2103_00646
