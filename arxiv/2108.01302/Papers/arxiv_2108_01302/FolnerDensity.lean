module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Bohr Neighborhoods in
   Generalized Difference Sets", arXiv:2108.01302, https://arxiv.org/abs/2108.01302, DOI:
   https://doi.org/10.37236/10622. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.AbelianFolnerDensity
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Complex

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Følner Sequences, Upper Banach Density, and Convergence in Density on Abelian Groups

This module formalizes Følner sequences, upper Banach density, finite-index and infinite-index
subgroup densities, and convergence to zero in density on commutative additive groups `G` from
`BohrNhoodsGeneralDiffs.tex`, delegating the core Følner and
upper Banach density theory to `PaperLib.Combinatorics.Additive.AbelianFolnerDensity`:

1. **Følner sequences and upper Banach density**: `IsFolnerSeq`, existence on countable abelian
   groups (`exists_isFolnerSeq`), upper Følner density (`folnerUpperDensity`), upper Banach
   density (`folnerUpperBanachDensity`), finite-coset vanishing, `1 / H.index` evaluation on
   finite-index subgroups, infinite-index coset vanishing, and benchmarks.
2. **Convergence to zero in density**: `TendstoInDensity`, Markov superlevel vanishing, bounded
   superlevel equivalence, and vector-space permanence.

## Main declarations

- `IsFolnerSeq`, `exists_isFolnerSeq`
- `folnerUpperDensity`, `folnerUpperBanachDensity`,
  `folnerUpperBanachDensity_addSubgroup_of_finiteIndex`,
  `tendsto_folner_coset_zero_of_infiniteIndex`,
  `folnerUpperBanachDensity_coset_eq_zero_of_infiniteIndex`
- `TendstoInDensity`, `tendstoInDensity_iff_upperBanachDensity_eq_zero`

## Source correspondence

- `BohrNhoodsGeneralDiffs.tex`: `\label{sec:Densities}` line 337;
  line 395.

## Formalization notes

None. Line 395 states the superlevel equivalence of `TendstoInDensity` for bounded correlation
sequences; the forward implication holds unconditionally while the converse assumes boundedness.
-/

public section

noncomputable section

open Filter Finset Set
open scoped BigOperators ENNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2108_01302

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {u : ι → ℕ → ℝ}
    (hu : ∀ i ∈ s, Filter.Tendsto (u i) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, u i n) Filter.atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hu a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-! ### 1. Følner sequences and upper Banach density -/

section FolnerAndDensity

private lemma folnerDensityRatio_nonneg {G : Type*} (F : ℕ → Finset G) (A : Set G) (n : ℕ) :
    0 ≤ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ)) := by positivity

private lemma folnerDensityRatio_le_one {G : Type*} (F : ℕ → Finset G) (A : Set G) (n : ℕ) :
    ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ)) ≤ 1 := by
  by_cases h0 : (F n).card = 0
  · simp [h0]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    have hle : ((F n : Set G) ∩ A).ncard ≤ (F n).card := by
      simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard Set.inter_subset_left (F n).finite_toSet
    exact_mod_cast hle

private lemma isBoundedUnder_folnerDensityRatio {G : Type*} (F : ℕ → Finset G) (A : Set G) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun n ↦ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ))) :=
  Filter.isBoundedUnder_of ⟨1, folnerDensityRatio_le_one F A⟩

/-- The upper density of `A ⊆ G` along `F : ℕ → Finset G`, defined as
`limsup_{n → ∞} |(F n) ∩ A| / |F n|`. -/
abbrev folnerUpperDensity {G : Type*} (F : ℕ → Finset G) (A : Set G) : ℝ :=
  AddCommGroup.folnerUpperDensity F A

/-- Definitional unfolding of `folnerUpperDensity`. -/
theorem folnerUpperDensity_def {G : Type*} (F : ℕ → Finset G) (A : Set G) :
    folnerUpperDensity F A =
      Filter.limsup (fun n ↦ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ)))
        Filter.atTop := by
  rw [folnerUpperDensity, AddCommGroup.folnerUpperDensity_def]
  simp_rw [AddCommGroup.folnerRelDensity_def, Set.inter_comm]

/-- Upper density along any sequence of finite sets is nonnegative. -/
theorem folnerUpperDensity_nonneg {G : Type*} (F : ℕ → Finset G) (A : Set G) :
    0 ≤ folnerUpperDensity F A :=
  AddCommGroup.folnerUpperDensity_nonneg F A

/-- Upper density along any sequence of finite sets is at most `1`. -/
theorem folnerUpperDensity_le_one {G : Type*} (F : ℕ → Finset G) (A : Set G) :
    folnerUpperDensity F A ≤ 1 :=
  AddCommGroup.folnerUpperDensity_le_one F A

/-- The empty set has upper density `0` along every sequence of finite sets. -/
theorem folnerUpperDensity_empty {G : Type*} (F : ℕ → Finset G) :
    folnerUpperDensity F ∅ = 0 :=
  AddCommGroup.folnerUpperDensity_empty F

/-- Monotonicity of `folnerUpperDensity` in `A`. -/
theorem folnerUpperDensity_mono {G : Type*} (F : ℕ → Finset G) {A B : Set G}
    (hAB : A ⊆ B) : folnerUpperDensity F A ≤ folnerUpperDensity F B :=
  AddCommGroup.folnerUpperDensity_mono F hAB

/-- Finite subadditivity of `folnerUpperDensity`. -/
theorem folnerUpperDensity_union_le {G : Type*} (F : ℕ → Finset G) (A B : Set G) :
    folnerUpperDensity F (A ∪ B) ≤ folnerUpperDensity F A + folnerUpperDensity F B :=
  AddCommGroup.folnerUpperDensity_union_le F A B

/-- A sequence `F : ℕ → Finset G` of finite subsets of `G` is a Følner sequence if every `F n` is
nonempty and `|(F n) ∆ (g +ᵥ F n)| / |F n| → 0` for every `g : G`. -/
abbrev IsFolnerSeq {G : Type*} [AddCommGroup G] (F : ℕ → Finset G) : Prop :=
  AddCommGroup.IsFolnerSeq F

variable {G : Type*} [AddCommGroup G]

private lemma symmDiff_vadd_ncard_add_two_mul_inter (F : Finset G) (g : G) :
    (((F : Set G) ∆ (g +ᵥ (F : Set G))).ncard : ℝ) +
      2 * (((F : Set G) ∩ ((g + ·) '' (F : Set G))).ncard : ℝ) = 2 * (F.card : ℝ) := by
  let S : Set G := (F : Set G)
  let T : Set G := (g + ·) '' (F : Set G)
  have hgv : g +ᵥ (F : Set G) = T := Set.image_vadd
  have hS_fin : S.Finite := F.finite_toSet
  have hT_fin : T.Finite := hS_fin.image _
  have hT_card : T.ncard = F.card := by
    rw [Set.ncard_image_of_injective _ (add_right_injective g), Set.ncard_coe_finset]
  have hdiff_eq : (S ∪ T) \ (S ∩ T) = S ∆ T := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_symmDiff]; tauto
  have h1 : (S ∆ T).ncard + (S ∩ T).ncard = (S ∪ T).ncard := by
    rw [← hdiff_eq]
    exact Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_left.trans Set.subset_union_left) (hS_fin.union hT_fin)
  have h2 : (S ∪ T).ncard + (S ∩ T).ncard = F.card + F.card := by
    rw [Set.ncard_union_add_ncard_inter S T hS_fin hT_fin, Set.ncard_coe_finset, hT_card]
  have hnat : (S ∆ T).ncard + 2 * (S ∩ T).ncard = 2 * F.card := by omega
  have hcast : (((S ∆ T).ncard + 2 * (S ∩ T).ncard : ℕ) : ℝ) = ((2 * F.card : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  push_cast at hcast
  simpa only [hgv] using hcast

/-- Symmetric-difference characterization of `IsFolnerSeq`. -/
theorem isFolnerSeq_iff {F : ℕ → Finset G} :
    IsFolnerSeq F ↔ (∀ n, (F n).Nonempty) ∧ ∀ g : G, Filter.Tendsto
      (fun n ↦ ((((F n : Set G) ∆ (g +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ)))
      Filter.atTop (nhds 0) := by
  rw [IsFolnerSeq, AddCommGroup.isFolnerSeq_iff]
  refine and_congr_right fun hne ↦ forall_congr' fun g ↦ ?_
  have hrel : ∀ n : ℕ,
      ((((F n : Set G) ∆ (g +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ)) =
        2 * (1 - (((F n : Set G) ∩ ((g + ·) '' (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ)) := by
    intro n
    have hpos : ((F n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hne n).card_pos.ne'
    have hid := symmDiff_vadd_ncard_add_two_mul_inter (F n) g
    field_simp
    linarith
  constructor
  · intro h1
    have hlim : Filter.Tendsto
        (fun n ↦ 2 * (1 - (((F n : Set G) ∩ ((g + ·) '' (F n : Set G))).ncard : ℝ) /
          ((F n).card : ℝ)))
        Filter.atTop (nhds (2 * (1 - 1))) :=
      (tendsto_const_nhds (x := (1 : ℝ)) |>.sub h1).const_mul 2
    rw [sub_self, mul_zero] at hlim
    exact hlim.congr fun n ↦ (hrel n).symm
  · intro h0
    have hhalf : Filter.Tendsto
        (fun n ↦ 1 - (((F n : Set G) ∩ ((g + ·) '' (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ))
        Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto
          (fun n ↦ (2⁻¹ : ℝ) *
            ((((F n : Set G) ∆ (g +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ)))
          Filter.atTop (nhds ((2⁻¹ : ℝ) * 0)) := h0.const_mul (2⁻¹ : ℝ)
      rw [mul_zero] at hmul
      exact hmul.congr fun n ↦ by rw [hrel n]; ring
    have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hhalf
    rw [sub_zero] at hsub
    exact hsub.congr fun n ↦ by ring

/-- Definitional unfolding of `IsFolnerSeq` in symmetric-difference form. -/
theorem isFolnerSeq_def (F : ℕ → Finset G) :
    IsFolnerSeq F = ((∀ n, (F n).Nonempty) ∧ ∀ g : G, Filter.Tendsto
      (fun n ↦ ((((F n : Set G) ∆ (g +ᵥ (F n : Set G))).ncard : ℝ) / ((F n).card : ℝ)))
      Filter.atTop (nhds 0)) :=
  propext isFolnerSeq_iff

/-- Every set in a Følner sequence is nonempty. -/
theorem IsFolnerSeq.nonempty {F : ℕ → Finset G} (hF : IsFolnerSeq F) (n : ℕ) : (F n).Nonempty :=
  AddCommGroup.IsFolnerSeq.nonempty hF n

/-- Every set in a Følner sequence has positive cardinality. -/
theorem IsFolnerSeq.card_pos {F : ℕ → Finset G} (hF : IsFolnerSeq F) (n : ℕ) : 0 < (F n).card :=
  (hF.nonempty n).card_pos

/-- Precomposing a Følner sequence with `k : ℕ → ℕ` tending to `∞` yields a Følner sequence. -/
theorem IsFolnerSeq.comp_tendsto {F : ℕ → Finset G} (hF : IsFolnerSeq F) {k : ℕ → ℕ}
    (hk : Filter.Tendsto k Filter.atTop Filter.atTop) : IsFolnerSeq (F ∘ k) :=
  ⟨fun n ↦ hF.1 (k n), fun g ↦ (hF.2 g).comp hk⟩

/-- Under `[DecidableEq G]`, `IsFolnerSeq` is expressed via `Finset` symmetric
difference `(F n) ∆ (g +ᵥ F n)`. -/
theorem isFolnerSeq_iff_finset_symmDiff [DecidableEq G] {F : ℕ → Finset G} :
    IsFolnerSeq F ↔ (∀ n, (F n).Nonempty) ∧ ∀ g : G, Filter.Tendsto
      (fun n ↦ ((((F n) ∆ (g +ᵥ F n)).card : ℝ) / ((F n).card : ℝ))) Filter.atTop (nhds 0) := by
  rw [isFolnerSeq_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun g ↦ Filter.tendsto_congr fun n ↦ ?_
  rw [← Finset.coe_vadd_finset, ← Finset.coe_symmDiff, Set.ncard_coe_finset]

variable (G) in
/-- Every countable additive commutative group admits a Følner sequence. -/
theorem exists_isFolnerSeq [Countable G] : ∃ F : ℕ → Finset G, IsFolnerSeq F :=
  AddCommGroup.exists_isFolnerSeq G

/-- Along any Følner sequence, the upper density of `Set.univ` is `1`. -/
theorem IsFolnerSeq.folnerUpperDensity_univ {F : ℕ → Finset G} (hF : IsFolnerSeq F) :
    folnerUpperDensity F Set.univ = 1 :=
  AddCommGroup.folnerUpperDensity_univ hF.1

/-- Along a Følner sequence, the density difference between `g +ᵥ A` and `A` tends to `0`. -/
theorem IsFolnerSeq.tendsto_folnerDensityRatio_vadd_sub {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (g : G) (A : Set G) :
    Filter.Tendsto (fun n ↦ ((((F n : Set G) ∩ (g +ᵥ A)).ncard : ℝ) / ((F n).card : ℝ)) -
      ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ))) Filter.atTop (nhds 0) := by
  have hv : g +ᵥ A = (g + ·) '' A := by
    ext x; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
  have h := AddCommGroup.IsFolnerSeq.tendsto_folnerRelDensity_image_add_left_sub hF A g
  simpa only [AddCommGroup.folnerRelDensity_def, Set.inter_comm, hv] using h

/-- Translation invariance of `folnerUpperDensity` along a Følner sequence. -/
theorem IsFolnerSeq.folnerUpperDensity_vadd {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (g : G) (A : Set G) : folnerUpperDensity F (g +ᵥ A) = folnerUpperDensity F A := by
  rw [folnerUpperDensity, ← Set.image_vadd]
  exact AddCommGroup.IsFolnerSeq.folnerUpperDensity_image_add_left hF g A

/-- The upper Banach density `d*(A)` of `A ⊆ G`, defined as the supremum of
`folnerUpperDensity F A` over all Følner sequences `F` in `G`. -/
abbrev folnerUpperBanachDensity (A : Set G) : ℝ :=
  AddCommGroup.upperBanachDensity A

/-- Definitional unfolding of `folnerUpperBanachDensity`. -/
theorem folnerUpperBanachDensity_def (A : Set G) :
    folnerUpperBanachDensity A =
      sSup (Set.range fun F : {F : ℕ → Finset G // IsFolnerSeq F} ↦ folnerUpperDensity F.1 A) := by
  rw [folnerUpperBanachDensity, AddCommGroup.upperBanachDensity_def, iSup]

/-- Upper density along any Følner sequence is at most upper Banach density. -/
theorem IsFolnerSeq.folnerUpperDensity_le_folnerUpperBanachDensity {F : ℕ → Finset G}
    (hF : IsFolnerSeq F) (A : Set G) : folnerUpperDensity F A ≤ folnerUpperBanachDensity A :=
  AddCommGroup.folnerUpperDensity_le_upperBanachDensity hF A

/-- Upper Banach density is nonnegative. -/
theorem folnerUpperBanachDensity_nonneg (A : Set G) : 0 ≤ folnerUpperBanachDensity A :=
  AddCommGroup.upperBanachDensity_nonneg A

/-- Upper Banach density is at most `1`. -/
theorem folnerUpperBanachDensity_le_one (A : Set G) : folnerUpperBanachDensity A ≤ 1 :=
  AddCommGroup.upperBanachDensity_le_one A

/-- The empty set has upper Banach density `0`. -/
theorem folnerUpperBanachDensity_empty : folnerUpperBanachDensity (∅ : Set G) = 0 :=
  AddCommGroup.upperBanachDensity_empty

@[simp] theorem folnerUpperBanachDensity_univ [Countable G] :
    folnerUpperBanachDensity (Set.univ : Set G) = 1 :=
  AddCommGroup.upperBanachDensity_univ

/-- Monotonicity of `folnerUpperBanachDensity`. -/
theorem folnerUpperBanachDensity_mono {A B : Set G} (hAB : A ⊆ B) :
    folnerUpperBanachDensity A ≤ folnerUpperBanachDensity B :=
  AddCommGroup.upperBanachDensity_mono hAB

/-- Finite subadditivity of `folnerUpperBanachDensity`. -/
theorem folnerUpperBanachDensity_union_le (A B : Set G) :
    folnerUpperBanachDensity (A ∪ B) ≤
      folnerUpperBanachDensity A + folnerUpperBanachDensity B :=
  AddCommGroup.upperBanachDensity_union_le A B

/-- Translation invariance of `folnerUpperBanachDensity`. -/
@[simp] theorem folnerUpperBanachDensity_vadd (g : G) (A : Set G) :
    folnerUpperBanachDensity (g +ᵥ A) = folnerUpperBanachDensity A := by
  rw [folnerUpperBanachDensity, ← Set.image_vadd]
  exact AddCommGroup.upperBanachDensity_image_add_left g A

/-- Any subset of positive upper Banach density is nonempty. -/
theorem nonempty_of_folnerUpperBanachDensity_pos {A : Set G}
    (hA : 0 < folnerUpperBanachDensity A) : A.Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty.mp h, folnerUpperBanachDensity_empty] at hA
  exact lt_irrefl 0 hA

/-- On an infinite additive commutative group, `(F n).card → ∞` along any Følner sequence `F`. -/
theorem IsFolnerSeq.tendsto_card_atTop [Infinite G] {F : ℕ → Finset G} (hF : IsFolnerSeq F) :
    Filter.Tendsto (fun n ↦ (F n).card) Filter.atTop Filter.atTop :=
  AddCommGroup.IsFolnerSeq.tendsto_card_atTop hF

/-- On an infinite additive commutative group, the density of any finite set along any Følner
sequence tends to `0`. -/
theorem IsFolnerSeq.tendsto_folner_zero_of_finite [Infinite G] {F : ℕ → Finset G}
    (hF : IsFolnerSeq F) {A : Set G} (hA : A.Finite) :
    Filter.Tendsto (fun n ↦ ((((F n : Set G) ∩ A).ncard : ℝ) / ((F n).card : ℝ)))
      Filter.atTop (nhds 0) :=
  squeeze_zero (folnerDensityRatio_nonneg F A)
    (fun _ ↦ div_le_div_of_nonneg_right
      ((Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard Set.inter_subset_right hA))
      (Nat.cast_nonneg _))
    (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hF.tendsto_card_atTop))

/-- On an infinite additive commutative group, every finite subset has upper Banach density `0`. -/
theorem folnerUpperBanachDensity_eq_zero_of_finite [Infinite G] {A : Set G} (hA : A.Finite) :
    folnerUpperBanachDensity A = 0 := by
  refine le_antisymm ?_ (folnerUpperBanachDensity_nonneg A)
  refine AddCommGroup.upperBanachDensity_le_of_forall le_rfl fun F hF ↦ ?_
  rw [← folnerUpperDensity, folnerUpperDensity_def]
  exact (IsFolnerSeq.tendsto_folner_zero_of_finite hF hA).limsup_eq.le

/-- On an infinite additive commutative group, any set of positive upper Banach density is
infinite. -/
theorem infinite_of_folnerUpperBanachDensity_pos [Infinite G] {A : Set G}
    (hA : 0 < folnerUpperBanachDensity A) : A.Infinite := by
  intro hfin; rw [folnerUpperBanachDensity_eq_zero_of_finite hfin] at hA; exact lt_irrefl 0 hA

/-- On an infinite additive commutative group, every coset `g +ᵥ H` of a finite subgroup `H` has
Følner density `0` along every Følner sequence. -/
theorem tendsto_folner_coset_zero_of_finite [Infinite G] {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    {H : AddSubgroup G} (hH : (H : Set G).Finite) (g : G) :
    Filter.Tendsto (fun n ↦ ((((F n : Set G) ∩ (g +ᵥ (H : Set G))).ncard : ℝ) / ((F n).card : ℝ)))
      Filter.atTop (nhds 0) :=
  hF.tendsto_folner_zero_of_finite (hH.image _)

/-- On an infinite additive commutative group, every coset `g +ᵥ H` of a finite subgroup `H` has
upper Banach density `0`. -/
theorem folnerUpperBanachDensity_coset_eq_zero_of_finite [Infinite G] {H : AddSubgroup G}
    (hH : (H : Set G).Finite) (g : G) : folnerUpperBanachDensity (g +ᵥ (H : Set G)) = 0 :=
  folnerUpperBanachDensity_eq_zero_of_finite (hH.image _)

/-- Along every Følner sequence, the density of a finite-index subgroup `H ≤ G` converges to
`1 / H.index`. -/
theorem tendsto_folner_addSubgroup_of_finiteIndex {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (H : AddSubgroup G) [H.FiniteIndex] :
    Filter.Tendsto (fun n ↦ ((((F n : Set G) ∩ (H : Set G)).ncard : ℝ) / ((F n).card : ℝ)))
      Filter.atTop (nhds (1 / (H.index : ℝ))) := by
  have h := AddCommGroup.IsFolnerSeq.tendsto_folnerRelDensity_coset H hF 0
  simpa only [AddCommGroup.folnerRelDensity_def, Set.inter_comm, zero_add, Set.image_id'] using h

/-- On a countable additive commutative group, every finite-index subgroup `H ≤ G` has upper Banach
density `1 / H.index`. -/
theorem folnerUpperBanachDensity_addSubgroup_of_finiteIndex [Countable G]
    (H : AddSubgroup G) [H.FiniteIndex] :
    folnerUpperBanachDensity (H : Set G) = 1 / (H.index : ℝ) := by
  simpa only [folnerUpperBanachDensity, zero_add, Set.image_id'] using
    AddCommGroup.upperBanachDensity_coset H 0

/-- Along every Følner sequence, the density of any coset `g +ᵥ H` of an infinite-index subgroup
`H ≤ G` tends to `0`. -/
theorem tendsto_folner_coset_zero_of_infiniteIndex {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (H : AddSubgroup G) [Infinite (G ⧸ H)] (g : G) :
    Filter.Tendsto
      (fun n ↦ ((((F n : Set G) ∩ (g +ᵥ (H : Set G))).ncard : ℝ) / ((F n).card : ℝ)))
      Filter.atTop (nhds 0) := by
  classical
  let u : ℕ → ℝ := fun n ↦ ((((F n : Set G) ∩ (H : Set G)).ncard : ℝ) / ((F n).card : ℝ))
  have hu_zero : Filter.Tendsto u Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    let m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    let f : Fin m ↪ G ⧸ H := (Fin.valEmbedding (n := m)).trans (Infinite.natEmbedding (G ⧸ H))
    let r : Fin m → G := fun i ↦ Quotient.out (f i)
    let ur : Fin m → ℕ → ℝ := fun i n ↦
      ((((F n : Set G) ∩ (r i +ᵥ (H : Set G))).ncard : ℝ) / ((F n).card : ℝ))
    have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin m ↦ r i +ᵥ (H : Set G)) := by
      intro i j hij
      change Disjoint (r i +ᵥ (H : Set G)) (r j +ᵥ (H : Set G))
      rw [Set.disjoint_left]
      rintro x ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, hEq⟩
      have hq : f i = f j := by
        have hmk := congrArg (QuotientAddGroup.mk : G → G ⧸ H) hEq
        simp only [vadd_eq_add, QuotientAddGroup.mk_add,
          (QuotientAddGroup.eq_zero_iff h₁).mpr hh₁,
          (QuotientAddGroup.eq_zero_iff h₂).mpr hh₂, add_zero, r, Quotient.out_eq] at hmk
        exact hmk.symm
      exact hij (f.injective hq)
    have hsum_le : ∀ n, ∑ i : Fin m, ur i n ≤ 1 := fun n ↦ by
      have hpos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hF.card_pos n)
      let S : Fin m → Finset G := fun i ↦ (F n).filter (fun x ↦ x ∈ r i +ᵥ (H : Set G))
      have hfib : ∀ i : Fin m, ((F n : Set G) ∩ (r i +ᵥ (H : Set G))).ncard = (S i).card := by
        intro i
        have hset : (F n : Set G) ∩ (r i +ᵥ (H : Set G)) = ((S i : Finset G) : Set G) := by
          ext x; simp [S]
        rw [hset, Set.ncard_coe_finset]
      have hcard_sum : ∑ i : Fin m, (S i).card ≤ (F n).card := by
        have hpw : Pairwise (Function.onFun Disjoint S) := fun i j hij ↦ by
          change Disjoint (S i) (S j)
          rw [Finset.disjoint_left]
          intro x hxi hxj
          exact Set.disjoint_left.mp (hdisj hij) (Finset.mem_filter.mp hxi).2
            (Finset.mem_filter.mp hxj).2
        rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hpw hij)]
        exact Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ Finset.filter_subset _ _)
      simp only [ur, hfib, ← Finset.sum_div]
      rw [div_le_one hpos]
      exact_mod_cast hcard_sum
    have hdiff : Filter.Tendsto (fun n ↦ ∑ i : Fin m, (ur i n - u n)) Filter.atTop (nhds 0) :=
      tendsto_finset_sum_zero Finset.univ fun i _ ↦
        hF.tendsto_folnerDensityRatio_vadd_sub (r i) (H : Set G)
    have hδ : 0 < (m : ℝ) * ε - 1 := by
      have h1 : 1 / (m : ℝ) < ε := by simpa [m] using hk
      have := (div_lt_iff₀ hm_pos).mp h1
      linarith
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hdiff) ((m : ℝ) * ε - 1) hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have hbd := hN n hn
    rw [Real.dist_eq, sub_zero] at hbd ⊢
    have habs : |∑ i : Fin m, (ur i n - u n)| < (m : ℝ) * ε - 1 := hbd
    have hsum_eq : ∑ i : Fin m, (ur i n - u n) = (∑ i : Fin m, ur i n) - (m : ℝ) * u n := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hneg := (abs_lt.mp habs).1
    rw [hsum_eq] at hneg
    have hmu : (m : ℝ) * u n < (m : ℝ) * ε := by linarith [hsum_le n]
    rw [abs_of_nonneg (folnerDensityRatio_nonneg F (H : Set G) n)]
    exact lt_of_mul_lt_mul_left hmu hm_pos.le
  have hshift := (hF.tendsto_folnerDensityRatio_vadd_sub g (H : Set G)).add hu_zero
  simpa [u] using hshift

/-- On an additive commutative group, every coset `g +ᵥ H` of an infinite-index subgroup `H ≤ G`
has upper Banach density `0`. -/
theorem folnerUpperBanachDensity_coset_eq_zero_of_infiniteIndex (H : AddSubgroup G)
    [Infinite (G ⧸ H)] (g : G) :
    folnerUpperBanachDensity (g +ᵥ (H : Set G)) = 0 := by
  refine le_antisymm ?_ (folnerUpperBanachDensity_nonneg _)
  refine AddCommGroup.upperBanachDensity_le_of_forall le_rfl fun F hF ↦ ?_
  rw [← folnerUpperDensity, folnerUpperDensity_def]
  exact ((tendsto_folner_coset_zero_of_infiniteIndex hF H g).limsup_eq).le

end FolnerAndDensity

/-- Benchmark evaluation: the set of even integers in `ℤ` has upper Banach density `1 / 2`. -/
theorem folnerUpperBanachDensity_even_int :
    folnerUpperBanachDensity {n : ℤ | Even n} = 1 / 2 := by
  let φ : ℤ →+ ZMod 2 := Int.castAddHom (ZMod 2)
  have hsurj : Function.Surjective φ := ZMod.intCast_surjective
  have hset : {n : ℤ | Even n} = (φ.ker : Set ℤ) := by
    ext n; simp [φ, AddMonoidHom.mem_ker, ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  have hidx : φ.ker.index = 2 := by
    rw [AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv, Nat.card_zmod]
  rw [hset, folnerUpperBanachDensity_addSubgroup_of_finiteIndex φ.ker, hidx]; norm_num

/-- Benchmark evaluation for Remark 1.6(iii): the set of odd integers in `ℤ` has upper Banach
density `1 / 2`. -/
theorem folnerUpperBanachDensity_odd_int :
    folnerUpperBanachDensity {n : ℤ | Odd n} = 1 / 2 := by
  have hset : {n : ℤ | Odd n} = (1 : ℤ) +ᵥ {n : ℤ | Even n} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k + k, ⟨k, rfl⟩, by omega⟩
    · rintro ⟨m, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, by omega⟩
  rw [hset, folnerUpperBanachDensity_vadd, folnerUpperBanachDensity_even_int]

/-- Benchmark evaluation on infinite countable torsion groups: in `ℕ →₀ ZMod p` (`p ≠ 0`), the
coordinate-zero hyperplane `{v | v 0 = 0}` has upper Banach density `1 / p`. -/
theorem folnerUpperBanachDensity_coordZero_finsupp (p : ℕ) [NeZero p] :
    folnerUpperBanachDensity {v : ℕ →₀ ZMod p | v 0 = 0} = 1 / (p : ℝ) := by
  let ψ : (ℕ →₀ ZMod p) →+ ZMod p :=
    { toFun := fun v ↦ v 0, map_zero' := Finsupp.zero_apply,
      map_add' := fun u v ↦ Finsupp.add_apply u v 0 }
  have hsurj : Function.Surjective ψ := fun a ↦ ⟨Finsupp.single 0 a, by simp [ψ]⟩
  have hset : {v : ℕ →₀ ZMod p | v 0 = 0} = (ψ.ker : Set (ℕ →₀ ZMod p)) := rfl
  have hidx : ψ.ker.index = p := by
    rw [AddSubgroup.index,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj).toEquiv, Nat.card_zmod]
  rw [hset, folnerUpperBanachDensity_addSubgroup_of_finiteIndex ψ.ker, hidx]

/-! ### 2. Convergence to zero in density -/

section TendstoInDensity

variable {G : Type*} [AddCommGroup G]

/-- A function `ψ : G → ℂ` tends to `0` in density if along every Følner sequence `F` in `G`,
the normalized averages `|F n|⁻¹ * ∑ g ∈ F n, ‖ψ g‖` converge to `0`. -/
def TendstoInDensity (ψ : G → ℂ) : Prop :=
  ∀ F : ℕ → Finset G, IsFolnerSeq F →
    Filter.Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ‖ψ g‖)) Filter.atTop (nhds 0)

/-- Definitional unfolding of `TendstoInDensity`. -/
theorem tendstoInDensity_def (ψ : G → ℂ) :
    TendstoInDensity ψ = (∀ F : ℕ → Finset G, IsFolnerSeq F →
      Filter.Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ‖ψ g‖))
        Filter.atTop (nhds 0)) := by rfl

@[simp, grind =]
theorem tendstoInDensity_iff {ψ : G → ℂ} :
    TendstoInDensity ψ ↔ ∀ F : ℕ → Finset G, IsFolnerSeq F →
      Filter.Tendsto (fun n ↦ (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ‖ψ g‖))
        Filter.atTop (nhds 0) := by rfl

/-- If `ψ : G → ℂ` tends to `0` in density, then for every `ε > 0`, `{g : G | ε < ‖ψ g‖}` has upper
Banach density `0`. -/
theorem folnerUpperBanachDensity_gt_eq_zero_of_tendstoInDensity {ψ : G → ℂ}
    (hψ : TendstoInDensity ψ) {ε : ℝ} (hε : 0 < ε) :
    folnerUpperBanachDensity {g : G | ε < ‖ψ g‖} = 0 := by
  classical
  refine le_antisymm ?_ (folnerUpperBanachDensity_nonneg _)
  refine AddCommGroup.upperBanachDensity_le_of_forall le_rfl fun F hF ↦ ?_
  rw [← folnerUpperDensity, folnerUpperDensity_def]
  have hdom : Filter.Tendsto
      (fun n ↦ ε⁻¹ * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ‖ψ g‖)) Filter.atTop (nhds 0) := by
    simpa using (hψ F hF).const_mul ε⁻¹
  refine le_of_eq (squeeze_zero (folnerDensityRatio_nonneg F _) (fun n ↦ ?_) hdom).limsup_eq
  let Sn : Finset G := (F n).filter (fun g ↦ ε < ‖ψ g‖)
  have hset : (F n : Set G) ∩ {g : G | ε < ‖ψ g‖} = (Sn : Set G) := by ext g; simp [Sn]
  rw [hset, Set.ncard_coe_finset, div_eq_inv_mul]
  have hmarkov : (Sn.card : ℝ) * ε ≤ ∑ g ∈ F n, ‖ψ g‖ := by
    calc (Sn.card : ℝ) * ε = ∑ _g ∈ Sn, ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ g ∈ Sn, ‖ψ g‖ := Finset.sum_le_sum fun g hg ↦ (Finset.mem_filter.mp hg).2.le
      _ ≤ ∑ g ∈ F n, ‖ψ g‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ norm_nonneg _
  rw [← le_div_iff₀ hε, div_eq_inv_mul] at hmarkov
  exact (mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq
    (by ring)

/-- For a bounded function `ψ : G → ℂ`, `ψ` tends to `0` in density if and only if for every
`ε > 0`, `{g : G | ε < ‖ψ g‖}` has upper Banach density `0`. -/
theorem tendstoInDensity_iff_upperBanachDensity_eq_zero {ψ : G → ℂ}
    (hψ : ∃ M : ℝ, ∀ g, ‖ψ g‖ ≤ M) :
    TendstoInDensity ψ ↔
      ∀ ε : ℝ, 0 < ε → folnerUpperBanachDensity {g : G | ε < ‖ψ g‖} = 0 := by
  refine ⟨fun h ε hε ↦ folnerUpperBanachDensity_gt_eq_zero_of_tendstoInDensity h hε,
    fun h F hF ↦ ?_⟩
  classical
  obtain ⟨M₀, hM₀⟩ := hψ
  let M : ℝ := max M₀ 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hM : ∀ g, ‖ψ g‖ ≤ M := fun g ↦ (hM₀ g).trans (le_max_left M₀ 1)
  rw [Metric.tendsto_atTop]; intro δ hδ
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hd0 : folnerUpperDensity F {g : G | ε < ‖ψ g‖} = 0 :=
    le_antisymm ((hF.folnerUpperDensity_le_folnerUpperBanachDensity _).trans_eq (h ε hε))
      (folnerUpperDensity_nonneg F _)
  have hev : ∀ᶠ n in Filter.atTop,
      ((((F n : Set G) ∩ {g : G | ε < ‖ψ g‖}).ncard : ℝ) / ((F n).card : ℝ)) < (δ / 2) / M := by
    refine Filter.eventually_lt_of_limsup_lt ?_ (isBoundedUnder_folnerDensityRatio F _)
    rw [← folnerUpperDensity_def, hd0]; exact div_pos hε hMpos
  obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))]
  let S_hi : Finset G := (F n).filter (fun g ↦ ε < ‖ψ g‖)
  let S_lo : Finset G := (F n).filter (fun g ↦ ¬ε < ‖ψ g‖)
  have hsplit : ∑ g ∈ F n, ‖ψ g‖ ≤
      ε * ((F n).card : ℝ) + M * (((F n : Set G) ∩ {g : G | ε < ‖ψ g‖}).ncard : ℝ) := by
    have hset : (F n : Set G) ∩ {g : G | ε < ‖ψ g‖} = (S_hi : Set G) := by ext g; simp [S_hi]
    rw [hset, Set.ncard_coe_finset,
      ← Finset.sum_filter_add_sum_filter_not (F n) (fun g ↦ ε < ‖ψ g‖)]
    have h1 : ∑ g ∈ S_hi, ‖ψ g‖ ≤ M * (S_hi.card : ℝ) := by
      calc ∑ g ∈ S_hi, ‖ψ g‖ ≤ ∑ _g ∈ S_hi, M := Finset.sum_le_sum fun g _ ↦ hM g
        _ = M * (S_hi.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have h2 : ∑ g ∈ S_lo, ‖ψ g‖ ≤ ε * ((F n).card : ℝ) := by
      calc ∑ g ∈ S_lo, ‖ψ g‖
          ≤ ∑ _g ∈ S_lo, ε := Finset.sum_le_sum fun g hg ↦ le_of_not_gt (Finset.mem_filter.mp hg).2
        _ = ε * (S_lo.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ε * ((F n).card : ℝ) :=
            mul_le_mul_of_nonneg_left ((Nat.cast_le (α := ℝ)).mpr (Finset.card_filter_le _ _)) hε.le
    linarith
  have hpos_ne : ((F n).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hF.card_pos n).ne'
  have hrat_lt : M * ((((F n : Set G) ∩ {g : G | ε < ‖ψ g‖}).ncard : ℝ) / ((F n).card : ℝ)) <
      δ / 2 := (mul_lt_mul_of_pos_left (hN n hn) hMpos).trans_eq (mul_div_cancel₀ _ hMpos.ne')
  have hstep1 : (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ‖ψ g‖) ≤
      ε + M * ((((F n : Set G) ∩ {g : G | ε < ‖ψ g‖}).ncard : ℝ) / ((F n).card : ℝ)) :=
    (mul_le_mul_of_nonneg_left hsplit (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq (by
      rw [mul_add, ← mul_assoc, mul_comm (((F n).card : ℝ)⁻¹) ε, mul_assoc,
        inv_mul_cancel₀ hpos_ne, mul_one, ← mul_assoc, mul_comm (((F n).card : ℝ)⁻¹) M,
        mul_assoc, div_eq_inv_mul])
  dsimp [ε] at hstep1 ⊢; linarith

/-- The zero function tends to `0` in density. -/
theorem TendstoInDensity.zero : TendstoInDensity (0 : G → ℂ) := fun _ _ ↦ by simp
/-- Norm domination preserves `TendstoInDensity`. -/
theorem TendstoInDensity.mono {φ ψ : G → ℂ} (hle : ∀ g, ‖φ g‖ ≤ ‖ψ g‖)
    (hψ : TendstoInDensity ψ) : TendstoInDensity φ := fun F hF ↦
  squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (fun _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hle g)
      (inv_nonneg.mpr (Nat.cast_nonneg _))) (hψ F hF)
/-- Closure of `TendstoInDensity` under pointwise addition. -/
theorem TendstoInDensity.add {φ ψ : G → ℂ} (hφ : TendstoInDensity φ)
    (hψ : TendstoInDensity ψ) : TendstoInDensity (φ + ψ) := fun F hF ↦ by
  refine squeeze_zero (fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (fun _ ↦ ?_)
    (by simpa using (hφ F hF).add (hψ F hF))
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ norm_add_le (φ g) (ψ g))
    (inv_nonneg.mpr (Nat.cast_nonneg _))
/-- Closure of `TendstoInDensity` under negation. -/
theorem TendstoInDensity.neg {ψ : G → ℂ} (hψ : TendstoInDensity ψ) : TendstoInDensity (-ψ) :=
  hψ.mono fun g ↦ by simp
/-- Closure of `TendstoInDensity` under subtraction. -/
theorem TendstoInDensity.sub {φ ψ : G → ℂ} (hφ : TendstoInDensity φ)
    (hψ : TendstoInDensity ψ) : TendstoInDensity (φ - ψ) := sub_eq_add_neg φ ψ ▸ hφ.add hψ.neg
/-- Closure of `TendstoInDensity` under complex scalar multiplication. -/
theorem TendstoInDensity.smul (c : ℂ) {ψ : G → ℂ} (hψ : TendstoInDensity ψ) :
    TendstoInDensity (c • ψ) := fun F hF ↦ by
  have hlim : Filter.Tendsto (fun n ↦ ‖c‖ * (((F n).card : ℝ)⁻¹ * ∑ g ∈ F n, ‖ψ g‖))
      Filter.atTop (nhds 0) := by simpa using (hψ F hF).const_mul ‖c‖
  refine hlim.congr fun n ↦ ?_; simp only [Pi.smul_apply, norm_smul, ← Finset.mul_sum]; ring
/-- Closure of `TendstoInDensity` under finite sums. -/
theorem TendstoInDensity.finset_sum {ι : Type*} {s : Finset ι} {f : ι → G → ℂ}
    (hf : ∀ i ∈ s, TendstoInDensity (f i)) : TendstoInDensity (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

end TendstoInDensity

end Papers.arxiv_2108_01302

end
