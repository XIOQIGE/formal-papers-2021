module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Kurt Mehlhorn, Golnoosh Shahkarami, Quentin Vermande, "Nash Social Welfare for 2-value
   Instances", arXiv:2106.14816, https://arxiv.org/abs/2106.14816. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import CslibFrontier.GameTheory.FairDivision.Indivisible.NashWelfare
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Lex
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Nash Social Welfare on 2-Value Instances

Core mathematical definitions for arXiv:2106.14816 ("Nash Social Welfare for 2-value Instances"
by H. Akrami, B. R. Chaudhury, K. Mehlhorn, G. Shahkarami, Q. Vermande), built directly on the
canonical indivisible-goods fair division carriers `BundleAllocation`, `AdditiveValuation`, and
`AdditiveValuation.IsMaxNashWelfare` from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2106_14816.IsTwoValueValuation`: additive valuations taking values in `{1, p}`.
* `Papers.arxiv_2106_14816.heavyPart`, `IsHeavyOnly`, `heavyDegree`, `heavyCard`,
  `lightBundle` (Section 2.1, Definition 1).
* `Papers.arxiv_2106_14816.nashSocialWelfare`, `posNashSocialWelfare`, `IsHeavyMaxNashWelfare`:
  geometric-mean Nash social welfare and heavy-only maximum Nash welfare.
* `Papers.arxiv_2106_14816.utilityProfile`, `heavyProfile`, `LexGt`, `IsLeximaxIn`,
  `IsLeximaxHeavyOfCard`, `IsLeximaxHeavy`: sorted utility profiles and leximax order (Section 2.1).
* `Papers.arxiv_2106_14816.allocEdges`, `symmDiffEdges`, `allocDist` (Definition 4).
* `Papers.arxiv_2106_14816.IsBipartitePath`, `IsAltPath`, `IsHeavyAltPath` (Definition 2),
  `IsTwoAllocAltPath` (Definition 3), and `IsTwoAllocAltCycle`.
* Allocation editing operations (`removeGood`, `swapGoods`, `toggleEdges`) and their utility
  accounting lemmas.
-/

public section

namespace Papers.arxiv_2106_14816

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### 2-value valuations, heavy/light edges, and Definition 1 -/

section TwoValueDefs

variable {n m : ℕ} {R : Type*} [CommRing R] [LinearOrder R]

/-- An additive valuation `W` is `2`-valued with parameters `{1, p}` when every agent values every
good at either `1` or `p` (Section 2, `main.tex:152`). -/
def IsTwoValueValuation (W : AdditiveValuation n m R) (p : R) : Prop :=
  ∀ (i : Fin n) (g : Fin m), W.weight i g = 1 ∨ W.weight i g = p

/-- Edge `(i, g)` is heavy when agent `i` values good `g` at `p` (Section 2.1, `main.tex:158`). -/
def isHeavyEdge (W : AdditiveValuation n m R) (p : R) (i : Fin n) (g : Fin m) : Prop :=
  W.weight i g = p

/-- Edge `(i, g)` is light when agent `i` does not value good `g` at `p` (i.e., values it at `1`
for a `2`-value instance with `1 < p`; Section 2.1, `main.tex:158`). -/
def isLightEdge (W : AdditiveValuation n m R) (p : R) (i : Fin n) (g : Fin m) : Prop :=
  W.weight i g ≠ p

/-- An allocation `A` is *heavy-only* if every assigned good is heavy for its owner
(Definition 1, `main.tex:164-166`). -/
def IsHeavyOnly (W : AdditiveValuation n m R) (p : R) (A : BundleAllocation n m) : Prop :=
  ∀ (i : Fin n) (g : Fin m), g ∈ A.bundle i → W.weight i g = p

/-- The heavy part `A^H` of an allocation `A`: restriction of each bundle to goods heavy for its
owner (Definition 1, `main.tex:164-166`). -/
def heavyPart [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : BundleAllocation n m where
  bundle i := (A.bundle i).filter fun g => W.weight i g = p
  pairwiseDisjoint _ _ hij :=
    (A.pairwiseDisjoint hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

/-- The bundle of light goods owned by agent `i` in allocation `A`. -/
def lightBundle [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) : Finset (Fin m) :=
  (A.bundle i).filter fun g => W.weight i g ≠ p

/-- The heavy degree `deg_H(i, A) = |A^H_i|` of agent `i` in `A` (Section 2.1, `main.tex:170`). -/
def heavyDegree [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) : ℕ :=
  ((heavyPart W p A).bundle i).card

/-- The number `|A^H|` of heavy edges in allocation `A`. -/
def heavyCard [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : ℕ :=
  (heavyPart W p A).allocatedGoods.card

/-- The number `|A^L|` of light edges in allocation `A`. -/
def lightCard [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : ℕ :=
  ∑ i : Fin n, (lightBundle W p A i).card

/-- The set of goods allocated as light goods to their owners in `A`. -/
def lightGoods [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : Finset (Fin m) :=
  Finset.univ.biUnion fun i => lightBundle W p A i

/-- The heavy-only valuation obtained from `W` by keeping weight `p` on heavy edges and setting
light edges to `0`. -/
def heavyOnlyValuation [DecidableEq R] (W : AdditiveValuation n m R) (p : R) (hp : 0 ≤ p) :
    AdditiveValuation n m R where
  weight i g := if W.weight i g = p then p else 0
  weight_nonneg _ _ := by
    split_ifs
    · exact hp
    · exact le_rfl

/-- The binary `{0, 1}` valuation `u'_i(g) = ⌊u_i(g)/p⌋` used in Phase 1 of Algorithm 2
(`main.tex:682`). -/
def binaryValuation [DecidableEq R] (W : AdditiveValuation n m R) (p : R) :
    AdditiveValuation n m ℤ where
  weight i g := if W.weight i g = p then 1 else 0
  weight_nonneg _ _ := by
    split_ifs <;> omega

/-- Cast an integer additive valuation `W : AdditiveValuation n m ℤ` to `ℝ`. -/
def toRealValuation (W : AdditiveValuation n m ℤ) : AdditiveValuation n m ℝ where
  weight i g := (W.weight i g : ℝ)
  weight_nonneg i g := Int.cast_nonneg (W.weight_nonneg i g)

theorem isTwoValueValuation_iff {W : AdditiveValuation n m R} {p : R} :
    IsTwoValueValuation W p ↔ ∀ (i : Fin n) (g : Fin m), W.weight i g = 1 ∨ W.weight i g = p :=
  Iff.rfl

theorem isHeavyEdge_iff {W : AdditiveValuation n m R} {p : R} {i : Fin n} {g : Fin m} :
    isHeavyEdge W p i g ↔ W.weight i g = p := Iff.rfl

theorem isLightEdge_iff {W : AdditiveValuation n m R} {p : R} {i : Fin n} {g : Fin m} :
    isLightEdge W p i g ↔ W.weight i g ≠ p := Iff.rfl

theorem isHeavyOnly_iff {W : AdditiveValuation n m R} {p : R} {A : BundleAllocation n m} :
    IsHeavyOnly W p A ↔ ∀ (i : Fin n) (g : Fin m), g ∈ A.bundle i → W.weight i g = p := Iff.rfl

theorem isHeavyOnly_empty (W : AdditiveValuation n m R) (p : R) :
    IsHeavyOnly W p BundleAllocation.empty := fun _ _ hg => by simp at hg

@[simp]
theorem mem_heavyPart_bundle [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {i : Fin n} {g : Fin m} :
    g ∈ (heavyPart W p A).bundle i ↔ g ∈ A.bundle i ∧ W.weight i g = p := by
  simp [heavyPart]

@[simp]
theorem mem_lightBundle [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {i : Fin n} {g : Fin m} :
    g ∈ lightBundle W p A i ↔ g ∈ A.bundle i ∧ W.weight i g ≠ p := by
  simp [lightBundle]

theorem isHeavyOnly_heavyPart [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : IsHeavyOnly W p (heavyPart W p A) :=
  fun _ _ hg => (mem_heavyPart_bundle.1 hg).2

theorem isHeavyOnly_iff_heavyPart_eq [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} :
    IsHeavyOnly W p A ↔ heavyPart W p A = A := by
  constructor
  · intro h
    ext i g
    simp only [mem_heavyPart_bundle, and_iff_left_iff_imp]
    exact h i g
  · intro h i g hg
    rw [← h] at hg
    exact (mem_heavyPart_bundle.1 hg).2

@[simp]
theorem heavyPart_heavyPart [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    heavyPart W p (heavyPart W p A) = heavyPart W p A :=
  isHeavyOnly_iff_heavyPart_eq.1 (isHeavyOnly_heavyPart W p A)

theorem heavyPart_eq_self [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} (hA : IsHeavyOnly W p A) :
    heavyPart W p A = A :=
  isHeavyOnly_iff_heavyPart_eq.1 hA

theorem heavyDegree_eq_card_heavyPart [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) :
    heavyDegree W p A i = ((heavyPart W p A).bundle i).card := by rfl

theorem heavyDegree_heavyPart [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) :
    heavyDegree W p (heavyPart W p A) i = heavyDegree W p A i := by
  rw [heavyDegree_eq_card_heavyPart, heavyPart_heavyPart, ← heavyDegree_eq_card_heavyPart]

theorem heavyDegree_of_isHeavyOnly [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} (hA : IsHeavyOnly W p A) (i : Fin n) :
    heavyDegree W p A i = (A.bundle i).card := by
  rw [heavyDegree_eq_card_heavyPart, heavyPart_eq_self hA]

theorem heavyCard_eq_card_heavyPart [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    heavyCard W p A = (heavyPart W p A).allocatedGoods.card := by rfl

theorem heavyCard_heavyPart [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    heavyCard W p (heavyPart W p A) = heavyCard W p A := by
  rw [heavyCard_eq_card_heavyPart, heavyPart_heavyPart, ← heavyCard_eq_card_heavyPart]

theorem heavyCard_of_isHeavyOnly [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} (hA : IsHeavyOnly W p A) :
    heavyCard W p A = A.allocatedGoods.card := by
  rw [heavyCard_eq_card_heavyPart, heavyPart_eq_self hA]

theorem lightBundle_subset_bundle [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) :
    lightBundle W p A i ⊆ A.bundle i := by
  exact Finset.filter_subset _ _

theorem lightCard_eq_sum [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    lightCard W p A = ∑ i : Fin n, (lightBundle W p A i).card := by rfl

theorem lightBundle_eq_empty_of_isHeavyOnly [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} (hA : IsHeavyOnly W p A) (i : Fin n) :
    lightBundle W p A i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  exact (mem_lightBundle.1 hg).2 (hA i g (mem_lightBundle.1 hg).1)

theorem disjoint_heavyPart_lightBundle [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) :
    Disjoint ((heavyPart W p A).bundle i) (lightBundle W p A i) :=
  Finset.disjoint_left.2 fun _ h1 h2 => (mem_lightBundle.1 h2).2 (mem_heavyPart_bundle.1 h1).2

theorem union_heavyPart_lightBundle [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) :
    (heavyPart W p A).bundle i ∪ lightBundle W p A i = A.bundle i := by
  ext g
  simp only [Finset.mem_union, mem_heavyPart_bundle, mem_lightBundle]
  tauto

theorem card_allocatedGoods_eq_sum_card (A : BundleAllocation n m) :
    A.allocatedGoods.card = ∑ i : Fin n, (A.bundle i).card := by
  rw [BundleAllocation.allocatedGoods, Finset.card_biUnion]
  intro i _ j _ hij
  exact A.pairwiseDisjoint hij

theorem heavyCard_eq_sum_heavyDegree [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    heavyCard W p A = ∑ i : Fin n, heavyDegree W p A i :=
  card_allocatedGoods_eq_sum_card (heavyPart W p A)

theorem card_bundle_eq_heavy_add_light [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) :
    (A.bundle i).card = heavyDegree W p A i + (lightBundle W p A i).card := by
  rw [← union_heavyPart_lightBundle W p A i,
    Finset.card_union_of_disjoint (disjoint_heavyPart_lightBundle W p A i), heavyDegree]

theorem allocatedGoods_card_eq_heavy_add_light [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    A.allocatedGoods.card = heavyCard W p A + lightCard W p A := by
  rw [card_allocatedGoods_eq_sum_card, heavyCard_eq_sum_heavyDegree, lightCard,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => card_bundle_eq_heavy_add_light W p A i

theorem heavyCard_add_lightCard_of_isComplete [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    {A : BundleAllocation n m} (hA : A.IsComplete) :
    heavyCard W p A + lightCard W p A = m := by
  rw [← allocatedGoods_card_eq_heavy_add_light,
    BundleAllocation.isComplete_iff_allocatedGoods_eq_univ.1 hA, Finset.card_univ, Fintype.card_fin]

theorem mem_lightGoods [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {g : Fin m} :
    g ∈ lightGoods W p A ↔ ∃ i : Fin n, g ∈ lightBundle W p A i := by
  simp [lightGoods]

theorem lightGoods_card_eq_lightCard [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    (lightGoods W p A).card = lightCard W p A := by
  rw [lightGoods, lightCard, Finset.card_biUnion]
  intro i _ j _ hij
  exact (A.pairwiseDisjoint hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem disjoint_heavyPart_lightGoods [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    Disjoint (heavyPart W p A).allocatedGoods (lightGoods W p A) := by
  refine Finset.disjoint_left.2 fun g hH hL => ?_
  obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hH
  obtain ⟨j, hj⟩ := mem_lightGoods.1 hL
  have hij : i = j := A.eq_of_mem_bundle (mem_heavyPart_bundle.1 hi).1 (mem_lightBundle.1 hj).1
  subst hij
  exact (mem_lightBundle.1 hj).2 (mem_heavyPart_bundle.1 hi).2

theorem union_heavyPart_lightGoods [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    (heavyPart W p A).allocatedGoods ∪ lightGoods W p A = A.allocatedGoods := by
  ext g
  simp only [Finset.mem_union, BundleAllocation.mem_allocatedGoods, mem_lightGoods,
    mem_heavyPart_bundle, mem_lightBundle]
  constructor
  · rintro (⟨i, hi, _⟩ | ⟨i, hi, _⟩) <;> exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    by_cases hw : W.weight i g = p
    · exact Or.inl ⟨i, hi, hw⟩
    · exact Or.inr ⟨i, hi, hw⟩

theorem bundleVal_heavyPart [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) :
    W.bundleVal i ((heavyPart W p A).bundle i) = (heavyDegree W p A i : R) * p := by
  rw [AdditiveValuation.bundleVal, heavyDegree]
  calc ∑ g ∈ (heavyPart W p A).bundle i, W.weight i g
      = ∑ _g ∈ (heavyPart W p A).bundle i, p :=
        Finset.sum_congr rfl fun g hg => (mem_heavyPart_bundle.1 hg).2
    _ = ((heavyPart W p A).bundle i).card • p := Finset.sum_const _
    _ = (((heavyPart W p A).bundle i).card : R) * p := nsmul_eq_mul _ _

theorem bundleVal_lightBundle [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    (h2v : IsTwoValueValuation W p) (A : BundleAllocation n m) (i : Fin n) :
    W.bundleVal i (lightBundle W p A i) = ((lightBundle W p A i).card : R) := by
  rw [AdditiveValuation.bundleVal]
  calc ∑ g ∈ lightBundle W p A i, W.weight i g
      = ∑ _g ∈ lightBundle W p A i, (1 : R) := by
        refine Finset.sum_congr rfl fun g hg => ?_
        rcases h2v i g with h1 | hp
        · exact h1
        · exact absurd hp (mem_lightBundle.1 hg).2
    _ = (lightBundle W p A i).card • (1 : R) := Finset.sum_const _
    _ = ((lightBundle W p A i).card : R) := by rw [nsmul_eq_mul, mul_one]

theorem bundleVal_eq_heavy_add_light [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    (h2v : IsTwoValueValuation W p) (A : BundleAllocation n m) (i : Fin n) :
    W.bundleVal i (A.bundle i) =
      (heavyDegree W p A i : R) * p + ((lightBundle W p A i).card : R) := by
  rw [← union_heavyPart_lightBundle W p A i, AdditiveValuation.bundleVal,
    Finset.sum_union (disjoint_heavyPart_lightBundle W p A i)]
  exact congrArg₂ (· + ·) (bundleVal_heavyPart W p A i) (bundleVal_lightBundle h2v A i)

theorem bundleVal_of_isHeavyOnly [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} (hA : IsHeavyOnly W p A) (i : Fin n) :
    W.bundleVal i (A.bundle i) = (heavyDegree W p A i : R) * p := by
  conv_lhs => rw [← heavyPart_eq_self hA]
  exact bundleVal_heavyPart W p A i

theorem bundleVal_heavyOnlyValuation [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (hp : 0 ≤ p) (A : BundleAllocation n m) (i : Fin n) :
    (heavyOnlyValuation W p hp).bundleVal i (A.bundle i) = (heavyDegree W p A i : R) * p := by
  rw [← union_heavyPart_lightBundle W p A i, AdditiveValuation.bundleVal,
    Finset.sum_union (disjoint_heavyPart_lightBundle W p A i)]
  have h1 : ∑ g ∈ (heavyPart W p A).bundle i, (heavyOnlyValuation W p hp).weight i g =
      (heavyDegree W p A i : R) * p := by
    calc ∑ g ∈ (heavyPart W p A).bundle i, (heavyOnlyValuation W p hp).weight i g
        = ∑ _g ∈ (heavyPart W p A).bundle i, p :=
          Finset.sum_congr rfl fun g hg => by
            simp [heavyOnlyValuation, (mem_heavyPart_bundle.1 hg).2]
      _ = ((heavyPart W p A).bundle i).card • p := Finset.sum_const _
      _ = (heavyDegree W p A i : R) * p := by rw [nsmul_eq_mul, heavyDegree]
  have h2 : ∑ g ∈ lightBundle W p A i, (heavyOnlyValuation W p hp).weight i g = 0 :=
    Finset.sum_eq_zero fun g hg => by
      simp [heavyOnlyValuation, (mem_lightBundle.1 hg).2]
  rw [h1, h2, add_zero]

theorem bundleVal_binaryValuation [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (i : Fin n) :
    (binaryValuation W p).bundleVal i (A.bundle i) = (heavyDegree W p A i : ℤ) := by
  rw [← union_heavyPart_lightBundle W p A i, AdditiveValuation.bundleVal,
    Finset.sum_union (disjoint_heavyPart_lightBundle W p A i)]
  have h1 : ∑ g ∈ (heavyPart W p A).bundle i, (binaryValuation W p).weight i g =
      (heavyDegree W p A i : ℤ) := by
    calc ∑ g ∈ (heavyPart W p A).bundle i, (binaryValuation W p).weight i g
        = ∑ _g ∈ (heavyPart W p A).bundle i, (1 : ℤ) :=
          Finset.sum_congr rfl fun g hg => by
            simp [binaryValuation, (mem_heavyPart_bundle.1 hg).2]
      _ = ((heavyPart W p A).bundle i).card • (1 : ℤ) := Finset.sum_const _
      _ = (heavyDegree W p A i : ℤ) := by rw [nsmul_eq_mul, mul_one, heavyDegree]
  have h2 : ∑ g ∈ lightBundle W p A i, (binaryValuation W p).weight i g = 0 :=
    Finset.sum_eq_zero fun g hg => by
      simp [binaryValuation, (mem_lightBundle.1 hg).2]
  rw [h1, h2, add_zero]

theorem toRealValuation_weight (W : AdditiveValuation n m ℤ) (i : Fin n) (g : Fin m) :
    (toRealValuation W).weight i g = (W.weight i g : ℝ) := by
  rfl

theorem toRealValuation_bundleVal (W : AdditiveValuation n m ℤ) (i : Fin n)
    (S : Finset (Fin m)) :
    (toRealValuation W).bundleVal i S = (W.bundleVal i S : ℝ) := by
  simp [toRealValuation, AdditiveValuation.bundleVal]

theorem isTwoValueValuation_toReal {W : AdditiveValuation n m ℤ} {p : ℤ}
    (h2v : IsTwoValueValuation W p) :
    IsTwoValueValuation (toRealValuation W) (p : ℝ) := by
  intro i g
  rcases h2v i g with h | h
  · left; simp [toRealValuation, h]
  · right; simp [toRealValuation, h]

theorem weight_pos_of_isTwoValue [IsStrictOrderedRing R] {W : AdditiveValuation n m R} {p : R}
    (h2v : IsTwoValueValuation W p) (hp : 0 < p) (i : Fin n) (g : Fin m) :
    0 < W.weight i g := by
  rcases h2v i g with h | h <;> rw [h]
  · exact zero_lt_one
  · exact hp

theorem posAgents_eq_nonempty_of_isTwoValue [IsStrictOrderedRing R]
    {W : AdditiveValuation n m R} {p : R} (h2v : IsTwoValueValuation W p) (hp : 0 < p)
    (A : BundleAllocation n m) :
    W.posAgents A = Finset.univ.filter fun i => (A.bundle i).Nonempty := by
  ext i
  simp only [AdditiveValuation.mem_posAgents, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, W.bundleVal_empty] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨g, hg⟩
    rw [AdditiveValuation.bundleVal]
    exact Finset.sum_pos (fun x _ => weight_pos_of_isTwoValue h2v hp i x) ⟨g, hg⟩

end TwoValueDefs

/-! ### Nash social welfare (geometric mean and heavy-only MNW) -/

section NSWDefs

variable {n m : ℕ}

/-- The Nash social welfare `NSW(A, W) = (∏_{i=1}^n u_i(A_i))^{1/n}` of an allocation `A`
(Section 2, `main.tex:154`). -/
noncomputable def nashSocialWelfare (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : ℝ :=
  (∏ i : Fin n, W.bundleVal i (A.bundle i)) ^ ((n : ℝ)⁻¹)

theorem nashSocialWelfare_eq (W : AdditiveValuation n m ℝ) (A : BundleAllocation n m) :
    nashSocialWelfare W A = (∏ i : Fin n, W.bundleVal i (A.bundle i)) ^ ((n : ℝ)⁻¹) := by
  rfl

/-- The geometric mean of utilities restricted to agents receiving positive utility,
`(∏_{i ∈ posAgents(A)} u_i(A_i))^{1 / |posAgents(A)|}` (coinciding with `nashSocialWelfare`
when every agent has positive utility). -/
noncomputable def posNashSocialWelfare (W : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : ℝ :=
  (W.nashProduct A) ^ (((W.posAgents A).card : ℝ)⁻¹)

theorem nashSocialWelfare_nonneg (W : AdditiveValuation n m ℝ) (A : BundleAllocation n m) :
    0 ≤ nashSocialWelfare W A :=
  Real.rpow_nonneg (Finset.prod_nonneg fun i _ => W.bundleVal_nonneg i (A.bundle i)) _

theorem posNashSocialWelfare_nonneg (W : AdditiveValuation n m ℝ) (A : BundleAllocation n m) :
    0 ≤ posNashSocialWelfare W A :=
  Real.rpow_nonneg
    (Finset.prod_nonneg fun i _ => W.bundleVal_nonneg i (A.bundle i)) _

theorem nashSocialWelfare_eq_zero_of_exists_zero {W : AdditiveValuation n m ℝ}
    {A : BundleAllocation n m} (hn : 0 < n)
    (h0 : ∃ i : Fin n, W.bundleVal i (A.bundle i) = 0) :
    nashSocialWelfare W A = 0 := by
  obtain ⟨i, hi⟩ := h0
  rw [nashSocialWelfare, Finset.prod_eq_zero (Finset.mem_univ i) hi,
    Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.2 hn.ne'))]

theorem nashSocialWelfare_le_iff {W : AdditiveValuation n m ℝ}
    {A B : BundleAllocation n m} (hn : 0 < n) :
    nashSocialWelfare W A ≤ nashSocialWelfare W B ↔
      ∏ i : Fin n, W.bundleVal i (A.bundle i) ≤ ∏ i : Fin n, W.bundleVal i (B.bundle i) := by
  have hinv : 0 < ((n : ℝ)⁻¹) := inv_pos.2 (Nat.cast_pos.2 hn)
  have hA : 0 ≤ ∏ i : Fin n, W.bundleVal i (A.bundle i) :=
    Finset.prod_nonneg fun i _ => W.bundleVal_nonneg i (A.bundle i)
  have hB : 0 ≤ ∏ i : Fin n, W.bundleVal i (B.bundle i) :=
    Finset.prod_nonneg fun i _ => W.bundleVal_nonneg i (B.bundle i)
  rw [nashSocialWelfare, nashSocialWelfare, Real.rpow_le_rpow_iff hA hB hinv]

theorem isMaxNashWelfare_toReal_iff {W : AdditiveValuation n m ℤ} {A : BundleAllocation n m} :
    (toRealValuation W).IsMaxNashWelfare A ↔ W.IsMaxNashWelfare A := by
  have hpos (B : BundleAllocation n m) : (toRealValuation W).posAgents B = W.posAgents B := by
    ext i
    simp [AdditiveValuation.mem_posAgents, toRealValuation_bundleVal]
  have hprod (B : BundleAllocation n m) :
      (toRealValuation W).nashProduct B = (W.nashProduct B : ℝ) := by
    simp [AdditiveValuation.nashProduct, hpos, toRealValuation_bundleVal]
  simp only [AdditiveValuation.IsMaxNashWelfare, hpos, hprod, Int.cast_le]

theorem nashSocialWelfare_le_of_isMaxNashWelfare {W : AdditiveValuation n m ℝ}
    {A B : BundleAllocation n m} (hn : 0 < n)
    (hA : W.IsMaxNashWelfare A) (hB : B.IsComplete) :
    nashSocialWelfare W B ≤ nashSocialWelfare W A := by
  by_cases hBall : ∀ i : Fin n, 0 < W.bundleVal i (B.bundle i)
  · have hBpos : (W.posAgents B).card = n := by
      have : W.posAgents B = Finset.univ := Finset.ext fun i => by simp [hBall i]
      rw [this, Finset.card_univ, Fintype.card_fin]
    have hApos : (W.posAgents A).card = n :=
      le_antisymm (by simpa using Finset.card_le_univ (W.posAgents A))
        (le_trans (le_of_eq hBpos.symm) (hA.2.1 B hB))
    have hAuniv : W.posAgents A = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using hApos)
    have hAall : ∀ i : Fin n, 0 < W.bundleVal i (A.bundle i) := fun i =>
      W.mem_posAgents.1 (hAuniv ▸ Finset.mem_univ i)
    rw [nashSocialWelfare_le_iff hn, ← W.nashProduct_eq_prod_univ hBall,
      ← W.nashProduct_eq_prod_univ hAall]
    exact hA.2.2 B hB (hBpos.trans hApos.symm)
  · push Not at hBall
    obtain ⟨i, hi⟩ := hBall
    have hzero : W.bundleVal i (B.bundle i) = 0 := le_antisymm hi (W.bundleVal_nonneg i _)
    rw [nashSocialWelfare_eq_zero_of_exists_zero hn ⟨i, hzero⟩]
    exact nashSocialWelfare_nonneg W A

/-- Two-stage Maximum Nash Welfare optimality restricted to heavy-only allocations (used in
Theorem `binaryNSW`, `main.tex:614-616`): `A` is heavy-only, maximizes the number of agents with
positive heavy degree, and subject to that maximizes the product of positive heavy degrees. -/
def IsHeavyMaxNashWelfare {R : Type*} [CommRing R] [LinearOrder R] [DecidableEq R]
    (W : AdditiveValuation n m R) (p : R) (A : BundleAllocation n m) : Prop :=
  IsHeavyOnly W p A ∧
    (∀ B : BundleAllocation n m, IsHeavyOnly W p B →
      ((binaryValuation W p).posAgents B).card ≤ ((binaryValuation W p).posAgents A).card) ∧
    (∀ B : BundleAllocation n m, IsHeavyOnly W p B →
      ((binaryValuation W p).posAgents B).card = ((binaryValuation W p).posAgents A).card →
      (binaryValuation W p).nashProduct B ≤ (binaryValuation W p).nashProduct A)

/-- Two-stage optimality comparison `A ≼_MNW B` for an additive valuation `W`. -/
def LeMNW {R : Type*} [CommRing R] [LinearOrder R]
    (W : AdditiveValuation n m R) (A B : BundleAllocation n m) : Prop :=
  (W.posAgents A).card < (W.posAgents B).card ∨
    ((W.posAgents A).card = (W.posAgents B).card ∧ W.nashProduct A ≤ W.nashProduct B)

/-- Strict two-stage optimality comparison `A ≺_MNW B` for an additive valuation `W`. -/
def LtMNW {R : Type*} [CommRing R] [LinearOrder R]
    (W : AdditiveValuation n m R) (A B : BundleAllocation n m) : Prop :=
  (W.posAgents A).card < (W.posAgents B).card ∨
    ((W.posAgents A).card = (W.posAgents B).card ∧ W.nashProduct A < W.nashProduct B)

theorem isHeavyMaxNashWelfare_iff {R : Type*} [CommRing R] [LinearOrder R] [DecidableEq R]
    {W : AdditiveValuation n m R} {p : R} {A : BundleAllocation n m} :
    IsHeavyMaxNashWelfare W p A ↔
      IsHeavyOnly W p A ∧
        (∀ B : BundleAllocation n m, IsHeavyOnly W p B →
          ((binaryValuation W p).posAgents B).card ≤ ((binaryValuation W p).posAgents A).card) ∧
        (∀ B : BundleAllocation n m, IsHeavyOnly W p B →
          ((binaryValuation W p).posAgents B).card = ((binaryValuation W p).posAgents A).card →
          (binaryValuation W p).nashProduct B ≤ (binaryValuation W p).nashProduct A) := Iff.rfl

theorem leMNW_iff {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {A B : BundleAllocation n m} :
    LeMNW W A B ↔
      (W.posAgents A).card < (W.posAgents B).card ∨
        ((W.posAgents A).card = (W.posAgents B).card ∧ W.nashProduct A ≤ W.nashProduct B) := Iff.rfl

theorem ltMNW_iff {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {A B : BundleAllocation n m} :
    LtMNW W A B ↔
      (W.posAgents A).card < (W.posAgents B).card ∨
        ((W.posAgents A).card = (W.posAgents B).card ∧ W.nashProduct A < W.nashProduct B) := Iff.rfl

theorem LeMNW.refl {R : Type*} [CommRing R] [LinearOrder R]
    (W : AdditiveValuation n m R) (A : BundleAllocation n m) : LeMNW W A A :=
  Or.inr ⟨rfl, le_rfl⟩

theorem LeMNW.trans {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {A B C : BundleAllocation n m}
    (hAB : LeMNW W A B) (hBC : LeMNW W B C) : LeMNW W A C := by
  rcases hAB with h1 | ⟨e1, p1⟩ <;> rcases hBC with h2 | ⟨e2, p2⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, p1.trans p2⟩

theorem LtMNW.le {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {A B : BundleAllocation n m} (h : LtMNW W A B) :
    LeMNW W A B :=
  h.imp_right fun ⟨he, hp⟩ => ⟨he, hp.le⟩

theorem not_isMaxNashWelfare_of_ltMNW {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {A B : BundleAllocation n m}
    (hB : B.IsComplete) (hlt : LtMNW W A B) : ¬ W.IsMaxNashWelfare A := by
  intro hA
  rcases hlt with hcard | ⟨heq, hprod⟩
  · exact not_lt_of_ge (hA.2.1 B hB) hcard
  · exact not_lt_of_ge (hA.2.2 B hB heq.symm) hprod

theorem isMaxNashWelfare_of_leMNW {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {A B : BundleAllocation n m}
    (hA : W.IsMaxNashWelfare A) (hB : B.IsComplete) (hAB : LeMNW W A B) :
    W.IsMaxNashWelfare B := by
  refine ⟨hB, fun C hC => ?_, fun C hC hcard => ?_⟩
  · rcases hAB with hlt | ⟨heq, _⟩
    · exact (hA.2.1 C hC).trans hlt.le
    · exact heq ▸ hA.2.1 C hC
  · rcases hAB with hlt | ⟨heq, hprod⟩
    · exact absurd hlt (not_lt_of_ge (hA.2.1 B hB))
    · exact (hA.2.2 C hC (hcard.trans heq.symm)).trans hprod

end NSWDefs

/-! ### Sorted utility profiles, leximax order, min/max utilities -/

section ProfileDefs

variable {n m : ℕ} {R : Type*} [CommRing R] [LinearOrder R]

/-- The sorted (non-decreasing) list of values of `f : Fin n → α`. -/
def sortedVec {α : Type*} [LinearOrder α] [DecidableLE α] (f : Fin n → α) : List α :=
  ((List.finRange n).map f).mergeSort (fun a b => decide (a ≤ b))

/-- The sorted (non-decreasing) utility profile of allocation `A` under valuation `W`
(Section 2.1, `main.tex:162`). -/
def utilityProfile [DecidableLE R] (W : AdditiveValuation n m R)
    (A : BundleAllocation n m) : List R :=
  sortedVec fun i => W.bundleVal i (A.bundle i)

/-- The sorted (non-decreasing) list of heavy degrees `deg_H(i, A)` across agents `i : Fin n`. -/
def heavyProfile [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : List ℕ :=
  sortedVec (heavyDegree W p A)

theorem utilityProfile_eq_sortedVec [DecidableLE R] (W : AdditiveValuation n m R)
    (A : BundleAllocation n m) :
    utilityProfile W A = sortedVec fun i => W.bundleVal i (A.bundle i) := by rfl

theorem heavyProfile_eq_sortedVec [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) :
    heavyProfile W p A = sortedVec (heavyDegree W p A) := by rfl

theorem sortedVec_eq_mergeSort {α : Type*} [LinearOrder α] [DecidableLE α] (f : Fin n → α) :
    sortedVec f = ((List.finRange n).map f).mergeSort (fun a b => decide (a ≤ b)) := by rfl

/-- Strict lexicographic dominance `l₁ ≻_lex l₂` on equal-length lists (`main.tex:162`). -/
def LexGt {α : Type*} [LT α] (l₁ l₂ : List α) : Prop :=
  l₁.length = l₂.length ∧ List.Lex (· < ·) l₂ l₁

theorem lexGt_iff {α : Type*} [LT α] {l₁ l₂ : List α} :
    LexGt l₁ l₂ ↔ l₁.length = l₂.length ∧ List.Lex (· < ·) l₂ l₁ := Iff.rfl

/-- Allocation `A` is leximax in family `F` under valuation `W` (`main.tex:162`). -/
def IsLeximaxIn [DecidableLE R] (W : AdditiveValuation n m R)
    (F : Set (BundleAllocation n m)) (A : BundleAllocation n m) : Prop :=
  A ∈ F ∧ ∀ B ∈ F, ¬ LexGt (utilityProfile W B) (utilityProfile W A)

theorem isLeximaxIn_iff [DecidableLE R] {W : AdditiveValuation n m R}
    {F : Set (BundleAllocation n m)} {A : BundleAllocation n m} :
    IsLeximaxIn W F A ↔ A ∈ F ∧ ∀ B ∈ F, ¬ LexGt (utilityProfile W B) (utilityProfile W A) :=
  Iff.rfl

/-- Heavy-only allocation `A` is leximax among all heavy-only allocations of cardinality `|A^H|`
(Theorem `heavysim`, Lemma `lemmaOne`, Lemma `importantLemma.c`). -/
def IsLeximaxHeavyOfCard [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : Prop :=
  IsHeavyOnly W p A ∧
    ∀ B : BundleAllocation n m, IsHeavyOnly W p B →
      B.allocatedGoods.card = A.allocatedGoods.card →
      ¬ LexGt (heavyProfile W p B) (heavyProfile W p A)

theorem isLeximaxHeavyOfCard_iff [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} :
    IsLeximaxHeavyOfCard W p A ↔
      IsHeavyOnly W p A ∧
        ∀ B : BundleAllocation n m, IsHeavyOnly W p B →
          B.allocatedGoods.card = A.allocatedGoods.card →
          ¬ LexGt (heavyProfile W p B) (heavyProfile W p A) := Iff.rfl

/-- Heavy-only allocation `A` is leximax among all heavy-only allocations (regardless of
cardinality; Theorem `binaryNSW`). -/
def IsLeximaxHeavy [DecidableEq R] (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) : Prop :=
  IsHeavyOnly W p A ∧
    ∀ B : BundleAllocation n m, IsHeavyOnly W p B →
      ¬ LexGt (heavyProfile W p B) (heavyProfile W p A)

theorem isLeximaxHeavy_iff [DecidableEq R] {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} :
    IsLeximaxHeavy W p A ↔
      IsHeavyOnly W p A ∧
        ∀ B : BundleAllocation n m, IsHeavyOnly W p B →
          ¬ LexGt (heavyProfile W p B) (heavyProfile W p A) := Iff.rfl

/-- Minimum bundle utility `min(A) = min_{i ∈ N} u_i(A_i)` (Section 3, `main.tex:387`). -/
def minUtility (W : AdditiveValuation n m R) (A : BundleAllocation n m) (hn : 0 < n) : R :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n => W.bundleVal i (A.bundle i)

/-- Maximum bundle utility `max_{i ∈ N} u_i(A_i)`. -/
def maxUtility (W : AdditiveValuation n m R) (A : BundleAllocation n m) (hn : 0 < n) : R :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n => W.bundleVal i (A.bundle i)

theorem minUtility_le (W : AdditiveValuation n m R) (A : BundleAllocation n m) (hn : 0 < n)
    (i : Fin n) : minUtility W A hn ≤ W.bundleVal i (A.bundle i) := by
  unfold minUtility
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_eq_minUtility (W : AdditiveValuation n m R) (A : BundleAllocation n m)
    (hn : 0 < n) : ∃ i : Fin n, W.bundleVal i (A.bundle i) = minUtility W A hn := by
  unfold minUtility
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i : Fin n => W.bundleVal i (A.bundle i))
  exact ⟨i, hi.symm⟩

theorem le_maxUtility (W : AdditiveValuation n m R) (A : BundleAllocation n m) (hn : 0 < n)
    (i : Fin n) : W.bundleVal i (A.bundle i) ≤ maxUtility W A hn := by
  unfold maxUtility
  exact Finset.le_sup' (f := fun j : Fin n => W.bundleVal j (A.bundle j)) (Finset.mem_univ i)

theorem exists_eq_maxUtility (W : AdditiveValuation n m R) (A : BundleAllocation n m)
    (hn : 0 < n) : ∃ i : Fin n, W.bundleVal i (A.bundle i) = maxUtility W A hn := by
  unfold maxUtility
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset (Fin n))) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    (fun i : Fin n => W.bundleVal i (A.bundle i))
  exact ⟨i, hi.symm⟩

end ProfileDefs

/-! ### Edge sets, symmetric difference, distance (Definition 4), and alternating paths -/

section GraphDefs

variable {n m : ℕ}

/-- The finite set of bipartite edges `(i, g)` present in allocation `A` (Section 2.1). -/
def allocEdges (A : BundleAllocation n m) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun e => e.2 ∈ A.bundle e.1

@[simp]
theorem mem_allocEdges {A : BundleAllocation n m} {i : Fin n} {g : Fin m} :
    (i, g) ∈ allocEdges A ↔ g ∈ A.bundle i := by
  simp [allocEdges]

theorem allocEdges_card_eq_allocatedGoods (A : BundleAllocation n m) :
    (allocEdges A).card = A.allocatedGoods.card := by
  refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
  · intro e he
    exact BundleAllocation.mem_allocatedGoods.2 ⟨e.1, mem_allocEdges.1 he⟩
  · intro e₁ he₁ e₂ he₂ hEq
    have h1 := mem_allocEdges.1 he₁
    have h2 := mem_allocEdges.1 he₂
    exact Prod.ext (A.eq_of_mem_bundle h1 (hEq ▸ h2)) hEq
  · intro g hg
    obtain ⟨i, hi⟩ := BundleAllocation.mem_allocatedGoods.1 hg
    exact ⟨(i, g), mem_allocEdges.2 hi, rfl⟩

/-- The symmetric difference `A ⊕ B` of edge sets of two allocations (`main.tex:334`). -/
def symmDiffEdges (A B : BundleAllocation n m) : Finset (Fin n × Fin m) :=
  symmDiff (allocEdges A) (allocEdges B)

/-- The distance `|A ⊕ B|` between two allocations (Definition 4, `main.tex:376-379`). -/
def allocDist (A B : BundleAllocation n m) : ℕ :=
  (symmDiffEdges A B).card

theorem mem_symmDiffEdges {A B : BundleAllocation n m} {e : Fin n × Fin m} :
    e ∈ symmDiffEdges A B ↔
      (e.2 ∈ A.bundle e.1 ∧ e.2 ∉ B.bundle e.1) ∨
        (e.2 ∈ B.bundle e.1 ∧ e.2 ∉ A.bundle e.1) := by
  rcases e with ⟨i, g⟩
  simp [symmDiffEdges, Finset.mem_symmDiff]

theorem mem_symmDiffEdges_sdiff {A B : BundleAllocation n m} {e : Fin n × Fin m} :
    e ∈ symmDiffEdges A B ↔
      e ∈ allocEdges A \ allocEdges B ∨ e ∈ allocEdges B \ allocEdges A := by
  rw [mem_symmDiffEdges]
  rcases e with ⟨i, g⟩
  simp [Finset.mem_sdiff]

theorem symmDiffEdges_comm (A B : BundleAllocation n m) :
    symmDiffEdges A B = symmDiffEdges B A := by
  simp [symmDiffEdges, symmDiff_comm]

theorem allocDist_eq_card (A B : BundleAllocation n m) :
    allocDist A B = (symmDiffEdges A B).card := by rfl

theorem allocDist_comm (A B : BundleAllocation n m) : allocDist A B = allocDist B A := by
  simp [allocDist, symmDiffEdges, symmDiff_comm]

theorem allocDist_eq_zero_iff {A B : BundleAllocation n m} :
    allocDist A B = 0 ↔ A = B := by
  rw [allocDist, Finset.card_eq_zero, symmDiffEdges, ← Finset.bot_eq_empty, symmDiff_eq_bot]
  constructor
  · intro h
    ext i g
    have := Finset.ext_iff.1 h (i, g)
    simpa using this
  · intro h
    rw [h]

/-- Canonical undirected edge between two vertices in the complete bipartite graph on
`Fin n ⊕ Fin m`, returning `none` if both endpoints lie on the same side. -/
def bipEdge : Fin n ⊕ Fin m → Fin n ⊕ Fin m → Option (Fin n × Fin m)
  | Sum.inl i, Sum.inr g => some (i, g)
  | Sum.inr g, Sum.inl i => some (i, g)
  | _, _ => none

@[simp]
theorem bipEdge_inl_inr (i : Fin n) (g : Fin m) :
    bipEdge (Sum.inl i) (Sum.inr g) = some (i, g) := by rfl

@[simp]
theorem bipEdge_inr_inl (g : Fin m) (i : Fin n) :
    bipEdge (Sum.inr g) (Sum.inl i) = some (i, g) := by rfl

@[simp]
theorem bipEdge_inl_inl (i j : Fin n) :
    bipEdge (m := m) (Sum.inl i) (Sum.inl j) = none := by rfl

@[simp]
theorem bipEdge_inr_inr (g₁ g₂ : Fin m) :
    bipEdge (n := n) (Sum.inr g₁) (Sum.inr g₂) = none := by rfl

/-- Consecutive bipartite edges along a vertex sequence `vs : List (Fin n ⊕ Fin m)`. -/
def walkEdges : List (Fin n ⊕ Fin m) → List (Fin n × Fin m)
  | u :: v :: rest =>
    match bipEdge u v with
    | some e => e :: walkEdges (v :: rest)
    | none => walkEdges (v :: rest)
  | _ => []

@[simp]
theorem walkEdges_nil : walkEdges (n := n) (m := m) [] = [] := by rfl

@[simp]
theorem walkEdges_singleton (u : Fin n ⊕ Fin m) : walkEdges [u] = [] := by rfl

theorem walkEdges_cons_cons (u v : Fin n ⊕ Fin m) (rest : List (Fin n ⊕ Fin m)) :
    walkEdges (u :: v :: rest) =
      match bipEdge u v with
      | some e => e :: walkEdges (v :: rest)
      | none => walkEdges (v :: rest) := by rfl

/-- Predicate that every consecutive pair of vertices in `vs` crosses the bipartition. -/
def IsBipartiteWalk : List (Fin n ⊕ Fin m) → Prop
  | [] => False
  | [_] => True
  | u :: v :: rest => (bipEdge u v).isSome ∧ IsBipartiteWalk (v :: rest)

@[simp]
theorem isBipartiteWalk_nil : ¬ IsBipartiteWalk (n := n) (m := m) [] := id

@[simp]
theorem isBipartiteWalk_singleton (u : Fin n ⊕ Fin m) : IsBipartiteWalk [u] := trivial

theorem isBipartiteWalk_cons_cons (u v : Fin n ⊕ Fin m) (rest : List (Fin n ⊕ Fin m)) :
    IsBipartiteWalk (u :: v :: rest) ↔ (bipEdge u v).isSome ∧ IsBipartiteWalk (v :: rest) :=
  Iff.rfl

/-- A simple bipartite path of positive length (at least one edge) in `G = (N ∪ M, E)`. -/
def IsBipartitePath (vs : List (Fin n ⊕ Fin m)) : Prop :=
  IsBipartiteWalk vs ∧ vs.Nodup ∧ 2 ≤ vs.length

theorem isBipartitePath_iff {vs : List (Fin n ⊕ Fin m)} :
    IsBipartitePath vs ↔ IsBipartiteWalk vs ∧ vs.Nodup ∧ 2 ≤ vs.length := Iff.rfl

/-- Consecutive edges in `es` alternate membership in edge set `S`. -/
def EdgesAlternate (S : Finset (Fin n × Fin m)) : List (Fin n × Fin m) → Prop
  | [] => True
  | [_] => True
  | e₁ :: e₂ :: rest => ((e₁ ∈ S) ↔ (e₂ ∉ S)) ∧ EdgesAlternate S (e₂ :: rest)

@[simp]
theorem edgesAlternate_nil (S : Finset (Fin n × Fin m)) : EdgesAlternate S [] := trivial

@[simp]
theorem edgesAlternate_singleton (S : Finset (Fin n × Fin m)) (e : Fin n × Fin m) :
    EdgesAlternate S [e] := trivial

theorem edgesAlternate_cons_cons (S : Finset (Fin n × Fin m)) (e₁ e₂ : Fin n × Fin m)
    (rest : List (Fin n × Fin m)) :
    EdgesAlternate S (e₁ :: e₂ :: rest) ↔
      ((e₁ ∈ S) ↔ (e₂ ∉ S)) ∧ EdgesAlternate S (e₂ :: rest) := Iff.rfl

/-- Alternating path with respect to allocation `A` (Definition 2, `main.tex:252-254`). -/
def IsAltPath (A : BundleAllocation n m) (vs : List (Fin n ⊕ Fin m)) : Prop :=
  IsBipartitePath vs ∧ EdgesAlternate (allocEdges A) (walkEdges vs)

theorem isAltPath_iff {A : BundleAllocation n m} {vs : List (Fin n ⊕ Fin m)} :
    IsAltPath A vs ↔ IsBipartitePath vs ∧ EdgesAlternate (allocEdges A) (walkEdges vs) := Iff.rfl

/-- Heavy alternating path with respect to allocation `A` (Definition 2, `main.tex:252-254`):
an alternating path all of whose edges are heavy (`W.weight i g = p`). -/
def IsHeavyAltPath {R : Type*} [CommRing R] [LinearOrder R]
    (W : AdditiveValuation n m R) (p : R)
    (A : BundleAllocation n m) (vs : List (Fin n ⊕ Fin m)) : Prop :=
  IsAltPath A vs ∧ ∀ e ∈ walkEdges vs, W.weight e.1 e.2 = p

theorem isHeavyAltPath_iff {R : Type*} [CommRing R] [LinearOrder R]
    {W : AdditiveValuation n m R} {p : R}
    {A : BundleAllocation n m} {vs : List (Fin n ⊕ Fin m)} :
    IsHeavyAltPath W p A vs ↔ IsAltPath A vs ∧ ∀ e ∈ walkEdges vs, W.weight e.1 e.2 = p := Iff.rfl

/-- Alternating path with respect to two allocations `A` and `B` (Definition 3,
`main.tex:329-332`): a bipartite path whose edges lie in `A ⊕ B` and alternate between
`A \ B` and `B \ A`. -/
def IsTwoAllocAltPath (A B : BundleAllocation n m) (vs : List (Fin n ⊕ Fin m)) : Prop :=
  IsBipartitePath vs ∧
    (∀ e ∈ walkEdges vs, e ∈ symmDiffEdges A B) ∧
    EdgesAlternate (allocEdges A \ allocEdges B) (walkEdges vs)

theorem isTwoAllocAltPath_iff {A B : BundleAllocation n m} {vs : List (Fin n ⊕ Fin m)} :
    IsTwoAllocAltPath A B vs ↔
      IsBipartitePath vs ∧
        (∀ e ∈ walkEdges vs, e ∈ symmDiffEdges A B) ∧
        EdgesAlternate (allocEdges A \ allocEdges B) (walkEdges vs) := Iff.rfl

/-- Alternating cycle with respect to two allocations `A` and `B` (`main.tex:431-433`):
a closed cyclic sequence of distinct vertices (length `≥ 4`, even) whose edges alternate between
`A \ B` and `B \ A`. -/
def IsTwoAllocAltCycle (A B : BundleAllocation n m) (vs : List (Fin n ⊕ Fin m)) : Prop :=
  4 ≤ vs.length ∧ vs.Nodup ∧
    ∃ u, vs.head? = some u ∧
      IsBipartiteWalk (vs ++ [u]) ∧
      (∀ e ∈ walkEdges (vs ++ [u]), e ∈ symmDiffEdges A B) ∧
      EdgesAlternate (allocEdges A \ allocEdges B) (walkEdges (vs ++ [u])) ∧
      ∃ e₁ e₂, (walkEdges (vs ++ [u])).head? = some e₁ ∧
        (walkEdges (vs ++ [u])).getLast? = some e₂ ∧
        ((e₁ ∈ allocEdges A \ allocEdges B) ↔ (e₂ ∉ allocEdges A \ allocEdges B))

theorem isTwoAllocAltCycle_iff {A B : BundleAllocation n m} {vs : List (Fin n ⊕ Fin m)} :
    IsTwoAllocAltCycle A B vs ↔
      4 ≤ vs.length ∧ vs.Nodup ∧
        ∃ u, vs.head? = some u ∧
          IsBipartiteWalk (vs ++ [u]) ∧
          (∀ e ∈ walkEdges (vs ++ [u]), e ∈ symmDiffEdges A B) ∧
          EdgesAlternate (allocEdges A \ allocEdges B) (walkEdges (vs ++ [u])) ∧
          ∃ e₁ e₂, (walkEdges (vs ++ [u])).head? = some e₁ ∧
            (walkEdges (vs ++ [u])).getLast? = some e₂ ∧
            ((e₁ ∈ allocEdges A \ allocEdges B) ↔ (e₂ ∉ allocEdges A \ allocEdges B)) := Iff.rfl

end GraphDefs

/-! ### Allocation editing helpers (`removeGood`, `swapGoods`, `allocOfEdges`) -/

section AllocOps

variable {n m : ℕ}

/-- Remove good `g` from whichever bundle owns it (leaving all other goods untouched). -/
def removeGood (A : BundleAllocation n m) (g : Fin m) : BundleAllocation n m where
  bundle i := A.bundle i \ {g}
  pairwiseDisjoint _ _ hij :=
    (A.pairwiseDisjoint hij).mono Finset.sdiff_subset Finset.sdiff_subset

@[simp]
theorem removeGood_bundle (A : BundleAllocation n m) (g : Fin m) (i : Fin n) :
    (removeGood A g).bundle i = A.bundle i \ {g} := by rfl

theorem removeGood_allocatedGoods (A : BundleAllocation n m) (g : Fin m) :
    (removeGood A g).allocatedGoods = A.allocatedGoods \ {g} := by
  ext x
  simp only [BundleAllocation.mem_allocatedGoods, removeGood_bundle, Finset.mem_sdiff,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, hi, hne⟩; exact ⟨⟨i, hi⟩, hne⟩
  · rintro ⟨⟨i, hi⟩, hne⟩; exact ⟨i, hi, hne⟩

/-- Swap good `g₁ ∈ A.bundle i` with good `g₂ ∈ A.bundle j` between distinct agents `i ≠ j`. -/
def swapGoods (A : BundleAllocation n m) {i j : Fin n} (hij : i ≠ j)
    {g₁ g₂ : Fin m} (hg₁ : g₁ ∈ A.bundle i) (hg₂ : g₂ ∈ A.bundle j) :
    BundleAllocation n m where
  bundle k :=
    if k = i then insert g₂ (A.bundle i \ {g₁})
    else if k = j then insert g₁ (A.bundle j \ {g₂})
    else A.bundle k
  pairwiseDisjoint x y hxy := by
    have hg₁₂ : g₁ ≠ g₂ := fun h => hij (A.eq_of_mem_bundle hg₁ (h ▸ hg₂))
    have hg₁_not : ∀ k ≠ i, g₁ ∉ A.bundle k := fun k hk hmem => hk (A.eq_of_mem_bundle hmem hg₁)
    have hg₂_not : ∀ k ≠ j, g₂ ∉ A.bundle k := fun k hk hmem => hk (A.eq_of_mem_bundle hmem hg₂)
    dsimp only
    by_cases hxi : x = i
    · subst hxi
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hxy)]
      by_cases hyj : y = j
      · subst hyj
        rw [ite_eq_left rfl]
        refine Finset.disjoint_left.2 fun g hgx hgy => ?_
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hgx hgy
        rcases hgx with rfl | ⟨hgxA, hgxne⟩ <;> rcases hgy with rfl | ⟨hgyA, hgyne⟩
        · exact hg₁₂ rfl
        · exact hgyne rfl
        · exact hgxne rfl
        · exact Finset.disjoint_left.1 (A.pairwiseDisjoint hij) hgxA hgyA
      · rw [ite_eq_right hyj]
        refine Finset.disjoint_left.2 fun g hgx hgy => ?_
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hgx
        rcases hgx with rfl | ⟨hgxA, _⟩
        · exact hg₂_not y hyj hgy
        · exact Finset.disjoint_left.1 (A.pairwiseDisjoint hxy) hgxA hgy
    · rw [ite_eq_right hxi]
      by_cases hyi : y = i
      · subst hyi
        rw [ite_eq_left rfl]
        by_cases hxj : x = j
        · subst hxj
          rw [ite_eq_left rfl]
          refine Finset.disjoint_left.2 fun g hgx hgy => ?_
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hgx hgy
          rcases hgx with rfl | ⟨hgxA, hgxne⟩ <;> rcases hgy with rfl | ⟨hgyA, hgyne⟩
          · exact hg₁₂ rfl
          · exact hgyne rfl
          · exact hgxne rfl
          · exact Finset.disjoint_left.1 (A.pairwiseDisjoint hxy) hgxA hgyA
        · rw [ite_eq_right hxj]
          refine Finset.disjoint_left.2 fun g hgx hgy => ?_
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hgy
          rcases hgy with rfl | ⟨hgyA, _⟩
          · exact hg₂_not x hxj hgx
          · exact Finset.disjoint_left.1 (A.pairwiseDisjoint hxy) hgx hgyA
      · rw [ite_eq_right hyi]
        by_cases hxj : x = j <;> by_cases hyj : y = j
        · exact absurd (hxj.trans hyj.symm) hxy
        · subst hxj
          rw [ite_eq_left rfl, ite_eq_right hyj]
          refine Finset.disjoint_left.2 fun g hgx hgy => ?_
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hgx
          rcases hgx with rfl | ⟨hgxA, _⟩
          · exact hg₁_not y hyi hgy
          · exact Finset.disjoint_left.1 (A.pairwiseDisjoint hxy) hgxA hgy
        · subst hyj
          rw [ite_eq_right hxj, ite_eq_left rfl]
          refine Finset.disjoint_left.2 fun g hgx hgy => ?_
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton] at hgy
          rcases hgy with rfl | ⟨hgyA, _⟩
          · exact hg₁_not x hxi hgx
          · exact Finset.disjoint_left.1 (A.pairwiseDisjoint hxy) hgx hgyA
        · rw [ite_eq_right hxj, ite_eq_right hyj]
          exact A.pairwiseDisjoint hxy

theorem swapGoods_bundle_left (A : BundleAllocation n m) {i j : Fin n} (hij : i ≠ j)
    {g₁ g₂ : Fin m} (hg₁ : g₁ ∈ A.bundle i) (hg₂ : g₂ ∈ A.bundle j) :
    (swapGoods A hij hg₁ hg₂).bundle i = insert g₂ (A.bundle i \ {g₁}) := by
  exact ite_eq_left rfl

theorem swapGoods_bundle_right (A : BundleAllocation n m) {i j : Fin n} (hij : i ≠ j)
    {g₁ g₂ : Fin m} (hg₁ : g₁ ∈ A.bundle i) (hg₂ : g₂ ∈ A.bundle j) :
    (swapGoods A hij hg₁ hg₂).bundle j = insert g₁ (A.bundle j \ {g₂}) := by
  simp [swapGoods, hij.symm]

theorem swapGoods_bundle_other (A : BundleAllocation n m) {i j k : Fin n} (hij : i ≠ j)
    {g₁ g₂ : Fin m} (hg₁ : g₁ ∈ A.bundle i) (hg₂ : g₂ ∈ A.bundle j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (swapGoods A hij hg₁ hg₂).bundle k = A.bundle k := by
  simp [swapGoods, hki, hkj]

theorem isComplete_swapGoods {A : BundleAllocation n m} {i j : Fin n} (hij : i ≠ j)
    {g₁ g₂ : Fin m} (hg₁ : g₁ ∈ A.bundle i) (hg₂ : g₂ ∈ A.bundle j) (hA : A.IsComplete) :
    (swapGoods A hij hg₁ hg₂).IsComplete := fun g => by
  by_cases hg1 : g = g₁
  · subst hg1
    exact ⟨j, by rw [swapGoods_bundle_right]; exact Finset.mem_insert_self _ _⟩
  · by_cases hg2 : g = g₂
    · subst hg2
      exact ⟨i, by rw [swapGoods_bundle_left]; exact Finset.mem_insert_self _ _⟩
    · obtain ⟨k, hk⟩ := hA g
      refine ⟨k, ?_⟩
      by_cases hki : k = i
      · subst hki
        rw [swapGoods_bundle_left]
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hk, Finset.notMem_singleton.2 hg1⟩)
      · by_cases hkj : k = j
        · subst hkj
          rw [swapGoods_bundle_right]
          exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hk, Finset.notMem_singleton.2 hg2⟩)
        · rw [swapGoods_bundle_other A hij hg₁ hg₂ hki hkj]
          exact hk

/-- Build a `BundleAllocation` from an edge set `E : Finset (Fin n × Fin m)` in which every good
has degree at most `1`. -/
def allocOfEdges (E : Finset (Fin n × Fin m))
    (huniq : ∀ i j g, (i, g) ∈ E → (j, g) ∈ E → i = j) : BundleAllocation n m where
  bundle i := Finset.univ.filter fun g => (i, g) ∈ E
  pairwiseDisjoint i j hij := Finset.disjoint_left.2 fun g hgi hgj =>
    hij (huniq i j g (Finset.mem_filter.1 hgi).2 (Finset.mem_filter.1 hgj).2)

@[simp]
theorem mem_allocOfEdges_bundle {E : Finset (Fin n × Fin m)}
    {huniq : ∀ i j g, (i, g) ∈ E → (j, g) ∈ E → i = j} {i : Fin n} {g : Fin m} :
    g ∈ (allocOfEdges E huniq).bundle i ↔ (i, g) ∈ E := by
  simp [allocOfEdges]

@[simp]
theorem allocEdges_allocOfEdges {E : Finset (Fin n × Fin m)}
    (huniq : ∀ i j g, (i, g) ∈ E → (j, g) ∈ E → i = j) :
    allocEdges (allocOfEdges E huniq) = E := by
  ext ⟨i, g⟩
  simp

/-- Symmetric difference toggle `A ⊕ K` of an allocation `A` with an edge set `K`, given that
every good still has degree at most `1` in `allocEdges A ∆ K`. -/
def toggleEdges (A : BundleAllocation n m) (K : Finset (Fin n × Fin m))
    (huniq : ∀ i j g, (i, g) ∈ symmDiff (allocEdges A) K →
      (j, g) ∈ symmDiff (allocEdges A) K → i = j) : BundleAllocation n m :=
  allocOfEdges (symmDiff (allocEdges A) K) huniq

@[simp]
theorem allocEdges_toggleEdges (A : BundleAllocation n m) (K : Finset (Fin n × Fin m))
    (huniq : ∀ i j g, (i, g) ∈ symmDiff (allocEdges A) K →
      (j, g) ∈ symmDiff (allocEdges A) K → i = j) :
    allocEdges (toggleEdges A K huniq) = symmDiff (allocEdges A) K :=
  allocEdges_allocOfEdges huniq

theorem allocDist_toggleEdges_subset (A B : BundleAllocation n m) (K : Finset (Fin n × Fin m))
    (hK : K ⊆ symmDiffEdges A B)
    (huniq : ∀ i j g, (i, g) ∈ symmDiff (allocEdges A) K →
      (j, g) ∈ symmDiff (allocEdges A) K → i = j) :
    allocDist (toggleEdges A K huniq) B = allocDist A B - K.card := by
  have hsd : symmDiffEdges (toggleEdges A K huniq) B = symmDiffEdges A B \ K := by
    ext e
    simp only [symmDiffEdges, allocEdges_toggleEdges, Finset.mem_symmDiff, Finset.mem_sdiff]
    have hKe : e ∈ K →
        (e ∈ allocEdges A ∧ e ∉ allocEdges B) ∨ (e ∈ allocEdges B ∧ e ∉ allocEdges A) :=
      fun he => Finset.mem_symmDiff.1 (hK he)
    by_cases h1 : e ∈ allocEdges A <;> by_cases h2 : e ∈ allocEdges B <;>
      by_cases h3 : e ∈ K <;> simp_all
  rw [allocDist, allocDist, hsd, Finset.card_sdiff_of_subset hK]

end AllocOps

end Papers.arxiv_2106_14816
