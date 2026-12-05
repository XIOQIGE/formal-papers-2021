module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uli Fahrenberg, Christian Johnsen, Georg
   Struth, Krzysztof Ziemiański, "lr-Multisemigroups and Modal Convolution Algebras",
   arXiv:2105.00188 (v1), https://arxiv.org/abs/2105.00188. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Atoms
public import Papers.arxiv_2105_00188.Carriers
public import Papers.arxiv_2105_00188.LRMultisemigroup
public import Papers.arxiv_2105_00188.ModalQuantale

/-!
# Powerset Prequantales, Quantales, and Modal Powerset Liftings

This module formalizes the powerset quantale and modal powerset quantale liftings of Uli
Fahrenberg, Christian Johnsen, Georg Struth, and Krzysztof Ziemiański,
*$\ell r$-Multisemigroups and Modal Convolution Algebras* (`arXiv:2105.00188v1`), proved under
standard Lean axioms on top of `PowQuantale`:

1. **Powerset prequantales and quantales**: arbitrary union distributivity of `mcompSet`, two-sided
   unit laws for `leftUnits X`, associativity over multisemigroups, and the atomic complete Boolean
   unital quantale structure on `PowQuantale X` over any $\ell r$-multisemigroup, with atoms
   characterized as singletons `PowQuantale.ofSet {x}`.
2. **Modal powerset liftings**: Jónsson–Tarski relational-graph diamond characterizations of
   `leftImage` and `rightImage`, all seven $\ell r$-multimagma lifting laws on both `Set X` and
   `PowQuantale X`, weak and strong locality liftings over $\ell r$-multisemigroups and local
   $\ell r$-multisemigroups, the three-stage lifting theorem (`ModalPrequantale`,
   `WeaklyLocalModalQuantale`, `ModalQuantale`), and equality of `domElements (PowQuantale X)` with
   all subsets of `leftUnits X`.
3. **Failure of twisted laws and the functional-graph exception**: counterexamples on the
   walking-arrow category `WalkingArrow` and on binary relations over `Bool × Bool` refuting both
   twisted laws at the powerset level, together with composition and twisted laws for relational
   graphs `graphRel f` / `graphPow f` of total functions `f, g : X → X`.

## Main declarations

- `Papers.arxiv_2105_00188.mcompSet_iUnion_left`, `mcompSet_iUnion_right`,
  `mcompSet_sUnion_left`, `mcompSet_sUnion_right`, `leftUnits_mcompSet`, `mcompSet_leftUnits`,
  `mcompSet_assoc`.
- `Papers.arxiv_2105_00188.PowQuantale.instNonUnitalPrequantale`, `PowQuantale.instMulOneClass`,
  `PowQuantale.instPrequantale`, `PowQuantale.instSemigroup`, `PowQuantale.instIsQuantale`,
  `PowQuantale.instMonoid`, `PowQuantale.instUnitalQuantale`,
  `PowQuantale.isAtom_iff_exists_singleton`, `PowQuantale.lrMultisemigroup_booleanQuantale`.
- `Papers.arxiv_2105_00188.leftGraph`, `rightGraph`, `mem_leftImage_graph_iff`,
  `mem_rightImage_graph_iff`, `leftImage_rightImage`, `rightImage_leftImage`,
  `leftImage_mcompSet_self`, `self_mcompSet_rightImage`, `leftImage_sUnion`, `rightImage_sUnion`,
  `leftImage_mcompSet_rightImage_comm`, `leftImage_mcompSet_leftImage_comm`,
  `rightImage_mcompSet_rightImage_comm`, `leftImage_subset_leftUnits`,
  `rightImage_subset_rightUnits`, `leftImage_mcompSet_leftImage`, `rightImage_mcompSet_rightImage`.
- `Papers.arxiv_2105_00188.leftImage_mcompSet_subset`, `rightImage_mcompSet_subset`,
  `leftImage_mcompSet_eq`, `rightImage_mcompSet_eq`, `PowQuantale.instModalPrequantale`,
  `PowQuantale.instWeaklyLocalModalQuantale`, `PowQuantale.instModalQuantale`,
  `PowQuantale.domElements_eq_subidentities`.
- `Papers.arxiv_2105_00188.WalkingArrow`, `WalkingArrow.mul_powDom_ne`,
  `WalkingArrow.powCod_mul_ne`, `relCounter_mul_powDom_ne`, `relCounter_powCod_mul_ne`,
  `graphRel`, `graphPow`, `graphRel_mcompSet`, `graphPow_mul`, `graphPow_mul_powDom`,
  `powCod_mul_graphPow_of_injective`, `exists_graphPow_powCod_mul_ne`.

## Source correspondence

- `chantale.tex` (`arXiv:2105.00188v1`):
  - Section 4 (`\label{P:lr-pow}` and following remark, lines 970–990).
  - Section 6 (`\label{S:lr-pow}`, and closing remark, lines 1336–1573).
  - Appendix A.3 (`\label{A:three}`, lines 3339–3411).

## Formalization Notes

- In the closing remark of Section 6 (`chantale.tex`, line 1572), the dual codomain twisted
  identity $\mathrm{cod}(G(f)) \odot G(g) = G(g) \odot \mathrm{cod}(G(f) \odot G(g))$ on relational
  graphs of total functions holds when $g$ is injective (`powCod_mul_graphPow_of_injective`),
  matching the authors' own note for monomorphisms in Example `\ref{ex:no-twisted}`(2) (line 1539),
  and fails for non-injective $g$ (`exists_graphPow_powCod_mul_ne`).
-/

public section

namespace Papers.arxiv_2105_00188

open Multimagma (mcomp)
open LRMultimagma (leftMap rightMap)

universe u

/-! ### 1. Powerset Prequantales and Quantales -/

section MultimagmaPowerset

variable {X : Type u} [Multimagma X]

/-- Left distributivity of `mcompSet` over indexed unions `⋃ i, f i`. -/
theorem mcompSet_iUnion_left {ι : Sort*} (f : ι → Set X) (B : Set X) :
    mcompSet (⋃ i, f i) B = ⋃ i, mcompSet (f i) B := by
  ext z
  simp only [mem_mcompSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, ⟨i, ha⟩, b, hb, hz⟩ ↦ ⟨i, a, ha, b, hb, hz⟩,
    fun ⟨i, a, ha, b, hb, hz⟩ ↦ ⟨a, ⟨i, ha⟩, b, hb, hz⟩⟩

/-- Right distributivity of `mcompSet` over indexed unions `⋃ i, g i`. -/
theorem mcompSet_iUnion_right {ι : Sort*} (A : Set X) (g : ι → Set X) :
    mcompSet A (⋃ i, g i) = ⋃ i, mcompSet A (g i) := by
  ext z
  simp only [mem_mcompSet_iff, Set.mem_iUnion]
  exact ⟨fun ⟨a, ha, b, ⟨i, hb⟩, hz⟩ ↦ ⟨i, a, ha, b, hb, hz⟩,
    fun ⟨i, a, ha, b, hb, hz⟩ ↦ ⟨a, ha, b, ⟨i, hb⟩, hz⟩⟩

/-- Left distributivity of `mcompSet` over arbitrary set unions `⋃₀ 𝒜`. -/
theorem mcompSet_sUnion_left (𝒜 : Set (Set X)) (B : Set X) :
    mcompSet (⋃₀ 𝒜) B = ⋃ A ∈ 𝒜, mcompSet A B := by
  rw [Set.sUnion_eq_biUnion, mcompSet_iUnion_left]
  simp only [mcompSet_iUnion_left]

/-- Right distributivity of `mcompSet` over arbitrary set unions `⋃₀ ℬ`. -/
theorem mcompSet_sUnion_right (A : Set X) (ℬ : Set (Set X)) :
    mcompSet A (⋃₀ ℬ) = ⋃ B ∈ ℬ, mcompSet A B := by
  rw [Set.sUnion_eq_biUnion, mcompSet_iUnion_right]
  simp only [mcompSet_iUnion_right]

end MultimagmaPowerset

section LRMultimagmaUnits

variable {X : Type u} [LRMultimagma X]

/-- Left unit law `X_ℓ ⊙ A = A` on subsets of an $\ell r$-multimagma. -/
@[simp]
theorem leftUnits_mcompSet (A : Set X) : mcompSet (leftUnits X) A = A := by
  ext z
  simp only [mem_mcompSet_iff]
  refine ⟨fun ⟨e, he, a, ha, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · exact ((mem_mcomp_of_mem_leftUnits he).mp hz).2 ▸ ha
  · refine ⟨leftMap z, by simp, z, hz, ?_⟩
    rw [LRMultimagma.leftMap_mcomp_self]
    exact Set.mem_singleton z

/-- Right unit law `A ⊙ X_r = A` on subsets of an $\ell r$-multimagma. -/
@[simp]
theorem mcompSet_rightUnits (A : Set X) : mcompSet A (rightUnits X) = A := by
  ext z
  simp only [mem_mcompSet_iff]
  refine ⟨fun ⟨a, ha, e, he, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · exact ((mem_mcomp_of_mem_rightUnits he).mp hz).2 ▸ ha
  · refine ⟨z, hz, rightMap z, by simp, ?_⟩
    rw [LRMultimagma.self_mcomp_rightMap]
    exact Set.mem_singleton z

/-- Right unit law `A ⊙ X_ℓ = A` on subsets of an $\ell r$-multimagma. -/
@[simp]
theorem mcompSet_leftUnits (A : Set X) : mcompSet A (leftUnits X) = A := by
  rw [leftUnits_eq_rightUnits, mcompSet_rightUnits]

end LRMultimagmaUnits

/-- Setwise associativity `(A ⊙ B) ⊙ C = A ⊙ (B ⊙ C)` in any multisemigroup. -/
theorem mcompSet_assoc {X : Type u} [Multisemigroup X] (A B C : Set X) :
    mcompSet (mcompSet A B) C = mcompSet A (mcompSet B C) := by
  simp only [mcompSet_def]
  exact Hyperop.IsAssoc.hopSet_assoc Multisemigroup.mcomp_assoc A B C

namespace PowQuantale

variable {X : Type u}

/-- Non-unital prequantale structure on `PowQuantale X` over any multimagma `X`. -/
instance instNonUnitalPrequantale [Multimagma X] : NonUnitalPrequantale (PowQuantale X) where
  mul_sSup_distrib A S := by
    ext z
    simp [toSet_sSup, mcompSet_iUnion_right]
  sSup_mul_distrib S B := by
    ext z
    simp [toSet_sSup, mcompSet_iUnion_left]

/-- Multiplicative identity laws on `PowQuantale X` with unit `1 = ofSet (leftUnits X)` over any
$\ell r$-multimagma `X`. -/
instance instMulOneClass [LRMultimagma X] : MulOneClass (PowQuantale X) where
  one_mul A := by apply PowQuantale.ext; simp
  mul_one A := by apply PowQuantale.ext; simp

/-- Unital prequantale structure on `PowQuantale X` over any $\ell r$-multimagma `X`. -/
instance instPrequantale [LRMultimagma X] : Prequantale (PowQuantale X) where
  mul_sSup_distrib := NonUnitalPrequantale.mul_sSup_distrib
  sSup_mul_distrib := NonUnitalPrequantale.sSup_mul_distrib

/-- Semigroup structure on `PowQuantale X` over any multisemigroup `X`. -/
instance instSemigroup [Multisemigroup X] : Semigroup (PowQuantale X) where
  mul_assoc A B C := by apply PowQuantale.ext; simp [mcompSet_assoc]

/-- Quantale structure (`IsQuantale`) on `PowQuantale X` over any multisemigroup `X`. -/
instance instIsQuantale [Multisemigroup X] : IsQuantale (PowQuantale X) where
  mul_sSup_distrib := NonUnitalPrequantale.mul_sSup_distrib
  sSup_mul_distrib := NonUnitalPrequantale.sSup_mul_distrib

/-- Monoid structure on `PowQuantale X` over any $\ell r$-multisemigroup `X`. -/
instance instMonoid [LRMultisemigroup X] : Monoid (PowQuantale X) where
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one

/-- Unital quantale structure on `PowQuantale X` over any $\ell r$-multisemigroup `X`. -/
instance instUnitalQuantale [LRMultisemigroup X] : UnitalQuantale (PowQuantale X) where
  mul_sSup_distrib := IsQuantale.mul_sSup_distrib
  sSup_mul_distrib := IsQuantale.sSup_mul_distrib

/-- Atoms of `PowQuantale X` are precisely the singleton subsets `ofSet {x}`. -/
theorem isAtom_iff_exists_singleton {A : PowQuantale X} :
    IsAtom A ↔ ∃ x : X, A = ofSet {x} := by
  rw [IsAtom]
  refine ⟨fun ⟨hne, hmin⟩ ↦ ?_, ?_⟩
  · have hne' : A.toSet.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
      hne (PowQuantale.ext (by simpa using h))
    rcases hne' with ⟨x, hx⟩
    have hle : ofSet {x} ≤ A := le_iff.mpr (Set.singleton_subset_iff.mpr hx)
    refine ⟨x, (eq_of_le_of_not_lt hle fun hlt ↦ ?_).symm⟩
    have hbot := congrArg toSet (hmin (ofSet {x}) hlt)
    simp at hbot
  · rintro ⟨x, rfl⟩
    refine ⟨fun h ↦ by have h' := congrArg toSet h; simp at h', fun B hlt ↦ PowQuantale.ext ?_⟩
    have hss : B.toSet ⊂ {x} := lt_iff_le_not_ge.mp hlt
    simpa using Set.ssubset_singleton_iff.mp hss

/-- Over any $\ell r$-multisemigroup `X`, `PowQuantale X` forms an atomic complete Boolean unital
quantale whose atoms are precisely the singleton elements `ofSet {x}`. -/
theorem lrMultisemigroup_booleanQuantale (X : Type u) [LRMultisemigroup X] :
    (∀ A B C : PowQuantale X, A * B * C = A * (B * C)) ∧
      (∀ A : PowQuantale X, 1 * A = A ∧ A * 1 = A) ∧
      (∀ (A : PowQuantale X) (S : Set (PowQuantale X)), A * sSup S = ⨆ B ∈ S, A * B) ∧
      (∀ (S : Set (PowQuantale X)) (B : PowQuantale X), sSup S * B = ⨆ A ∈ S, A * B) ∧
      (∀ A : PowQuantale X, A = ⨆ b ∈ {b : PowQuantale X | IsAtom b ∧ b ≤ A}, b) ∧
      ∀ A : PowQuantale X, IsAtom A ↔ ∃ x : X, A = ofSet {x} := by
  refine ⟨mul_assoc, fun A ↦ ⟨one_mul A, mul_one A⟩, IsQuantale.mul_sSup_distrib,
    IsQuantale.sSup_mul_distrib, fun A ↦ ?_, fun _ ↦ isAtom_iff_exists_singleton⟩
  · refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun _ h ↦ h.2)
    change x ∈ (⨆ b ∈ {b : PowQuantale X | IsAtom b ∧ b ≤ A}, b).toSet
    rw [PowQuantale.toSet_iSup]
    refine Set.mem_iUnion.mpr ⟨ofSet {x}, ?_⟩
    rw [PowQuantale.toSet_iSup]
    exact Set.mem_iUnion.mpr ⟨⟨isAtom_iff_exists_singleton.mpr ⟨x, rfl⟩,
      le_iff.mpr (Set.singleton_subset_iff.mpr hx)⟩, rfl⟩

end PowQuantale

/-! ### 2. Modal Powerset Liftings -/

section LRMultimagmaLift

/-- Functional binary relation `ℛ(ℓ) = {(x, y) : X × X | y = ℓ(x)}` (the graph of `leftMap`). -/
def leftGraph (X : Type u) [LRMultimagma X] : Set (X × X) :=
  {p : X × X | p.2 = leftMap p.1}

/-- Definitional unfolding of `leftGraph`. -/
lemma leftGraph_def (X : Type u) [LRMultimagma X] :
    leftGraph X = {p : X × X | p.2 = leftMap p.1} := by rfl

/-- Functional binary relation `ℛ(r) = {(x, y) : X × X | y = r(x)}` (the graph of `rightMap`). -/
def rightGraph (X : Type u) [LRMultimagma X] : Set (X × X) :=
  {p : X × X | p.2 = rightMap p.1}

/-- Definitional unfolding of `rightGraph`. -/
lemma rightGraph_def (X : Type u) [LRMultimagma X] :
    rightGraph X = {p : X × X | p.2 = rightMap p.1} := by rfl

variable {X : Type u} [LRMultimagma X]

/-- Membership characterization for `leftGraph`. -/
@[simp, grind =]
lemma mem_leftGraph_iff {p : X × X} : p ∈ leftGraph X ↔ p.2 = leftMap p.1 := by rfl

/-- Membership characterization for `rightGraph`. -/
@[simp, grind =]
lemma mem_rightGraph_iff {p : X × X} : p ∈ rightGraph X ↔ p.2 = rightMap p.1 := by rfl

/-- Relational-graph diamond characterization `y ∈ ℓ(A) ↔ ∃ x ∈ A, (x, y) ∈ ℛ(ℓ)`. -/
theorem mem_leftImage_graph_iff {A : Set X} {y : X} :
    y ∈ leftImage A ↔ ∃ x ∈ A, (x, y) ∈ leftGraph X := by
  simp [eq_comm]

/-- Relational-graph diamond characterization `y ∈ r(A) ↔ ∃ x ∈ A, (x, y) ∈ ℛ(r)`. -/
theorem mem_rightImage_graph_iff {A : Set X} {y : X} :
    y ∈ rightImage A ↔ ∃ x ∈ A, (x, y) ∈ rightGraph X := by
  simp [eq_comm]

/-- Powerset compatibility law `ℓ(r(A)) = r(A)` in an $\ell r$-multimagma. -/
@[simp]
theorem leftImage_rightImage (A : Set X) : leftImage (rightImage A) = rightImage A := by
  rw [leftImage_def, rightImage_def, Set.image_image]
  simp

/-- Powerset compatibility law `r(ℓ(A)) = ℓ(A)` in an $\ell r$-multimagma. -/
@[simp]
theorem rightImage_leftImage (A : Set X) : rightImage (leftImage A) = leftImage A := by
  rw [rightImage_def, leftImage_def, Set.image_image]
  simp

/-- Idempotence `ℓ(ℓ(A)) = ℓ(A)` on subsets of an $\ell r$-multimagma. -/
@[simp]
theorem leftImage_idem (A : Set X) : leftImage (leftImage A) = leftImage A := by
  rw [← rightImage_leftImage A, leftImage_rightImage, rightImage_leftImage]

/-- Idempotence `r(r(A)) = r(A)` on subsets of an $\ell r$-multimagma. -/
@[simp]
theorem rightImage_idem (A : Set X) : rightImage (rightImage A) = rightImage A := by
  rw [← leftImage_rightImage A, rightImage_leftImage, leftImage_rightImage]

/-- Left absorption law `ℓ(A) ⊙ A = A` on subsets of an $\ell r$-multimagma. -/
@[simp]
theorem leftImage_mcompSet_self (A : Set X) : mcompSet (leftImage A) A = A := by
  ext z
  simp only [mem_mcompSet_iff, mem_leftImage_iff]
  refine ⟨?_, fun hz ↦ ⟨leftMap z, ⟨z, hz, rfl⟩, z, hz, ?_⟩⟩
  · rintro ⟨_, ⟨x, _, rfl⟩, y, hy, hz⟩
    have hxy : leftMap x = leftMap y := by
      simpa using LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hz⟩)
    rw [hxy, LRMultimagma.leftMap_mcomp_self] at hz
    exact Set.mem_singleton_iff.mp hz ▸ hy
  · rw [LRMultimagma.leftMap_mcomp_self]
    exact Set.mem_singleton z

/-- Right absorption law `A ⊙ r(A) = A` on subsets of an $\ell r$-multimagma. -/
@[simp]
theorem self_mcompSet_rightImage (A : Set X) : mcompSet A (rightImage A) = A := by
  ext z
  simp only [mem_mcompSet_iff, mem_rightImage_iff]
  refine ⟨?_, fun hz ↦ ⟨z, hz, rightMap z, ⟨z, hz, rfl⟩, ?_⟩⟩
  · rintro ⟨x, hx, _, ⟨y, _, rfl⟩, hz⟩
    have hxy : rightMap x = rightMap y := by
      simpa using LRMultimagma.defined_imp_right_eq_left (defined_iff.mpr ⟨z, hz⟩)
    rw [← hxy, LRMultimagma.self_mcomp_rightMap] at hz
    exact Set.mem_singleton_iff.mp hz ▸ hx
  · rw [LRMultimagma.self_mcomp_rightMap]
    exact Set.mem_singleton z

/-- Indexed union preservation `ℓ(⋃ i, f i) = ⋃ i, ℓ(f i)`. -/
theorem leftImage_iUnion {ι : Sort*} (f : ι → Set X) :
    leftImage (⋃ i, f i) = ⋃ i, leftImage (f i) := by
  ext y
  simp only [mem_leftImage_iff, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hx⟩, hy⟩ ↦ ⟨i, x, hx, hy⟩, fun ⟨i, x, hx, hy⟩ ↦ ⟨x, ⟨i, hx⟩, hy⟩⟩

/-- Indexed union preservation `r(⋃ i, f i) = ⋃ i, r(f i)`. -/
theorem rightImage_iUnion {ι : Sort*} (f : ι → Set X) :
    rightImage (⋃ i, f i) = ⋃ i, rightImage (f i) := by
  ext y
  simp only [mem_rightImage_iff, Set.mem_iUnion]
  exact ⟨fun ⟨x, ⟨i, hx⟩, hy⟩ ↦ ⟨i, x, hx, hy⟩, fun ⟨i, x, hx, hy⟩ ↦ ⟨x, ⟨i, hx⟩, hy⟩⟩

/-- Arbitrary union preservation `ℓ(⋃₀ 𝒜) = ⋃ A ∈ 𝒜, ℓ(A)`. -/
theorem leftImage_sUnion (𝒜 : Set (Set X)) : leftImage (⋃₀ 𝒜) = ⋃ A ∈ 𝒜, leftImage A := by
  rw [Set.sUnion_eq_biUnion, leftImage_iUnion]
  simp only [leftImage_iUnion]

/-- Arbitrary union preservation `r(⋃₀ 𝒜) = ⋃ A ∈ 𝒜, r(A)`. -/
theorem rightImage_sUnion (𝒜 : Set (Set X)) : rightImage (⋃₀ 𝒜) = ⋃ A ∈ 𝒜, rightImage A := by
  rw [Set.sUnion_eq_biUnion, rightImage_iUnion]
  simp only [rightImage_iUnion]

/-- Binary union preservation `ℓ(A ∪ B) = ℓ(A) ∪ ℓ(B)`. -/
theorem leftImage_union (A B : Set X) : leftImage (A ∪ B) = leftImage A ∪ leftImage B := by
  rw [← Set.sUnion_pair, leftImage_sUnion, Set.biUnion_pair]

/-- Binary union preservation `r(A ∪ B) = r(A) ∪ r(B)`. -/
theorem rightImage_union (A B : Set X) : rightImage (A ∪ B) = rightImage A ∪ rightImage B := by
  rw [← Set.sUnion_pair, rightImage_sUnion, Set.biUnion_pair]

/-- Strictness `ℓ(∅) = ∅`. -/
@[simp]
theorem leftImage_empty : leftImage (∅ : Set X) = ∅ := by
  rw [← Set.sUnion_empty, leftImage_sUnion]
  simp

/-- Strictness `r(∅) = ∅`. -/
@[simp]
theorem rightImage_empty : rightImage (∅ : Set X) = ∅ := by
  rw [← Set.sUnion_empty, rightImage_sUnion]
  simp

/-- Commutativity law `ℓ(A) ⊙ r(B) = r(B) ⊙ ℓ(A)` in an $\ell r$-multimagma. -/
theorem leftImage_mcompSet_rightImage_comm (A B : Set X) :
    mcompSet (leftImage A) (rightImage B) = mcompSet (rightImage B) (leftImage A) := by
  ext z
  simp only [mem_mcompSet_iff, mem_leftImage_iff, mem_rightImage_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hz⟩
    rw [← rightMap_mcomp_leftMap_comm] at hz
    exact ⟨rightMap y, ⟨y, hy, rfl⟩, leftMap x, ⟨x, hx, rfl⟩, hz⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, hz⟩
    rw [rightMap_mcomp_leftMap_comm] at hz
    exact ⟨leftMap x, ⟨x, hx, rfl⟩, rightMap y, ⟨y, hy, rfl⟩, hz⟩

/-- Commutativity law `r(A) ⊙ ℓ(B) = ℓ(B) ⊙ r(A)` in an $\ell r$-multimagma. -/
theorem rightImage_mcompSet_leftImage_comm (A B : Set X) :
    mcompSet (rightImage A) (leftImage B) = mcompSet (leftImage B) (rightImage A) := by
  exact (leftImage_mcompSet_rightImage_comm B A).symm

/-- Commutativity law `ℓ(A) ⊙ ℓ(B) = ℓ(B) ⊙ ℓ(A)` in an $\ell r$-multimagma. -/
theorem leftImage_mcompSet_leftImage_comm (A B : Set X) :
    mcompSet (leftImage A) (leftImage B) = mcompSet (leftImage B) (leftImage A) := by
  rw [← rightImage_leftImage B, leftImage_mcompSet_rightImage_comm]

/-- Commutativity law `r(A) ⊙ r(B) = r(B) ⊙ r(A)` in an $\ell r$-multimagma. -/
theorem rightImage_mcompSet_rightImage_comm (A B : Set X) :
    mcompSet (rightImage A) (rightImage B) = mcompSet (rightImage B) (rightImage A) := by
  rw [← leftImage_rightImage A, leftImage_mcompSet_rightImage_comm]

/-- Subidentity law `ℓ(A) ⊆ X_ℓ` in an $\ell r$-multimagma. -/
theorem leftImage_subset_leftUnits (A : Set X) : leftImage A ⊆ leftUnits X := by
  intro w hw
  rcases mem_leftImage_iff.mp hw with ⟨x, _, rfl⟩
  simp

/-- Subidentity law `r(A) ⊆ X_r` in an $\ell r$-multimagma. -/
theorem rightImage_subset_rightUnits (A : Set X) : rightImage A ⊆ rightUnits X := by
  intro w hw
  rcases mem_rightImage_iff.mp hw with ⟨x, _, rfl⟩
  simp

/-- Left export law `ℓ(ℓ(A) ⊙ B) = ℓ(A) ⊙ ℓ(B)` in an $\ell r$-multimagma. -/
theorem leftImage_mcompSet_leftImage (A B : Set X) :
    leftImage (mcompSet (leftImage A) B) = mcompSet (leftImage A) (leftImage B) := by
  ext w
  simp only [mem_leftImage_iff, mem_mcompSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨_, ⟨x, hx, rfl⟩, y, hy, hz⟩, rfl⟩
    have hw : leftMap z ∈ mcomp (leftMap x) (leftMap y) :=
      leftImage_mcomp_leftMap x y ▸ mem_leftImage_iff.mpr ⟨z, hz, rfl⟩
    exact ⟨leftMap x, ⟨x, hx, rfl⟩, leftMap y, ⟨y, hy, rfl⟩, hw⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hw⟩
    rw [← leftImage_mcomp_leftMap] at hw
    rcases mem_leftImage_iff.mp hw with ⟨z, hz, rfl⟩
    exact ⟨z, ⟨leftMap x, ⟨x, hx, rfl⟩, y, hy, hz⟩, rfl⟩

/-- Right export law `r(A ⊙ r(B)) = r(A) ⊙ r(B)` in an $\ell r$-multimagma. -/
theorem rightImage_mcompSet_rightImage (A B : Set X) :
    rightImage (mcompSet A (rightImage B)) = mcompSet (rightImage A) (rightImage B) := by
  ext w
  simp only [mem_rightImage_iff, mem_mcompSet_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨x, hx, _, ⟨y, hy, rfl⟩, hz⟩, rfl⟩
    have hw : rightMap z ∈ mcomp (rightMap x) (rightMap y) :=
      rightImage_mcomp_rightMap x y ▸ mem_rightImage_iff.mpr ⟨z, hz, rfl⟩
    exact ⟨rightMap x, ⟨x, hx, rfl⟩, rightMap y, ⟨y, hy, rfl⟩, hw⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hw⟩
    rw [← rightImage_mcomp_rightMap] at hw
    rcases mem_rightImage_iff.mp hw with ⟨z, hz, rfl⟩
    exact ⟨z, ⟨x, hx, rightMap y, ⟨y, hy, rfl⟩, hz⟩, rfl⟩

/-- Subsets fixed by `leftImage` are precisely subsets of `leftUnits X`. -/
theorem leftImage_eq_self_iff_subset_leftUnits {A : Set X} :
    leftImage A = A ↔ A ⊆ leftUnits X := by
  refine ⟨fun h ↦ h ▸ leftImage_subset_leftUnits A, fun h ↦ ?_⟩
  ext x
  simp only [mem_leftImage_iff]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ (hxy.symm.trans (mem_leftUnits_iff.mp (h hy))) ▸ hy,
    fun hx ↦ ⟨x, hx, mem_leftUnits_iff.mp (h hx)⟩⟩

end LRMultimagmaLift

section LRMultisemigroupLift

variable {X : Type u} [LRMultisemigroup X]

/-- Weak left locality `ℓ(A ⊙ B) ⊆ ℓ(A ⊙ ℓ(B))` on subsets of an $\ell r$-multisemigroup. -/
theorem leftImage_mcompSet_subset (A B : Set X) :
    leftImage (mcompSet A B) ⊆ leftImage (mcompSet A (leftImage B)) := by
  intro w hw
  rcases mem_leftImage_iff.mp hw with ⟨z, hz, rfl⟩
  rcases mem_mcompSet_iff.mp hz with ⟨x, hx, y, hy, hzxy⟩
  have hw' := weak_locality_left x y (mem_leftImage_iff.mpr ⟨z, hzxy, rfl⟩)
  rcases mem_leftImage_iff.mp hw' with ⟨z', hz', hwz'⟩
  exact mem_leftImage_iff.mpr
    ⟨z', mem_mcompSet_iff.mpr ⟨x, hx, leftMap y, mem_leftImage_iff.mpr ⟨y, hy, rfl⟩, hz'⟩, hwz'⟩

/-- Weak right locality `r(A ⊙ B) ⊆ r(r(A) ⊙ B)` on subsets of an $\ell r$-multisemigroup. -/
theorem rightImage_mcompSet_subset (A B : Set X) :
    rightImage (mcompSet A B) ⊆ rightImage (mcompSet (rightImage A) B) := by
  intro w hw
  rcases mem_rightImage_iff.mp hw with ⟨z, hz, rfl⟩
  rcases mem_mcompSet_iff.mp hz with ⟨x, hx, y, hy, hzxy⟩
  have hw' := weak_locality_right x y (mem_rightImage_iff.mpr ⟨z, hzxy, rfl⟩)
  rcases mem_rightImage_iff.mp hw' with ⟨z', hz', hwz'⟩
  exact mem_rightImage_iff.mpr
    ⟨z', mem_mcompSet_iff.mpr ⟨rightMap x, mem_rightImage_iff.mpr ⟨x, hx, rfl⟩, y, hy, hz'⟩, hwz'⟩

end LRMultisemigroupLift

section LocalLRMultisemigroupLift

variable {X : Type u} [LocalLRMultisemigroup X]

/-- Converse left locality inclusion `ℓ(A ⊙ ℓ(B)) ⊆ ℓ(A ⊙ B)` in a local
$\ell r$-multisemigroup. -/
theorem leftImage_mcompSet_leftImage_subset (A B : Set X) :
    leftImage (mcompSet A (leftImage B)) ⊆ leftImage (mcompSet A B) := by
  intro w hw
  rcases mem_leftImage_iff.mp hw with ⟨z, hz, rfl⟩
  rcases mem_mcompSet_iff.mp hz with ⟨x, hx, u, hu, hzxu⟩
  rcases mem_leftImage_iff.mp hu with ⟨y, hy, rfl⟩
  have hw' : leftMap z ∈ leftImage (mcomp x y) := by
    rw [locality_left]
    exact mem_leftImage_iff.mpr ⟨z, hzxu, rfl⟩
  rcases mem_leftImage_iff.mp hw' with ⟨z', hz', hwz'⟩
  exact mem_leftImage_iff.mpr ⟨z', mem_mcompSet_iff.mpr ⟨x, hx, y, hy, hz'⟩, hwz'⟩

/-- Converse right locality inclusion `r(r(A) ⊙ B) ⊆ r(A ⊙ B)` in a local
$\ell r$-multisemigroup. -/
theorem rightImage_mcompSet_rightImage_subset (A B : Set X) :
    rightImage (mcompSet (rightImage A) B) ⊆ rightImage (mcompSet A B) := by
  intro w hw
  rcases mem_rightImage_iff.mp hw with ⟨z, hz, rfl⟩
  rcases mem_mcompSet_iff.mp hz with ⟨u, hu, y, hy, hzuy⟩
  rcases mem_rightImage_iff.mp hu with ⟨x, hx, rfl⟩
  have hw' : rightMap z ∈ rightImage (mcomp x y) := by
    rw [locality_right]
    exact mem_rightImage_iff.mpr ⟨z, hzuy, rfl⟩
  rcases mem_rightImage_iff.mp hw' with ⟨z', hz', hwz'⟩
  exact mem_rightImage_iff.mpr ⟨z', mem_mcompSet_iff.mpr ⟨x, hx, y, hy, hz'⟩, hwz'⟩

/-- Full left locality `ℓ(A ⊙ B) = ℓ(A ⊙ ℓ(B))` on subsets of a local $\ell r$-multisemigroup. -/
theorem leftImage_mcompSet_eq (A B : Set X) :
    leftImage (mcompSet A B) = leftImage (mcompSet A (leftImage B)) := by
  exact Set.Subset.antisymm (leftImage_mcompSet_subset A B)
    (leftImage_mcompSet_leftImage_subset A B)

/-- Full right locality `r(A ⊙ B) = r(r(A) ⊙ B)` on subsets of a local $\ell r$-multisemigroup. -/
theorem rightImage_mcompSet_eq (A B : Set X) :
    rightImage (mcompSet A B) = rightImage (mcompSet (rightImage A) B) := by
  exact Set.Subset.antisymm (rightImage_mcompSet_subset A B)
    (rightImage_mcompSet_rightImage_subset A B)

end LocalLRMultisemigroupLift

namespace PowQuantale

section ModalMagmaLaws

variable {X : Type u} [LRMultimagma X]

/-- Compatibility `powDom (powCod A) = powCod A` on `PowQuantale X`. -/
@[simp]
theorem powDom_powCod (A : PowQuantale X) : powDom (powCod A) = powCod A := by
  apply PowQuantale.ext; simp

/-- Compatibility `powCod (powDom A) = powDom A` on `PowQuantale X`. -/
@[simp]
theorem powCod_powDom (A : PowQuantale X) : powCod (powDom A) = powDom A := by
  apply PowQuantale.ext; simp

/-- Left absorption `powDom A * A = A` on `PowQuantale X`. -/
@[simp]
theorem powDom_mul_self (A : PowQuantale X) : powDom A * A = A := by
  apply PowQuantale.ext; simp

/-- Right absorption `A * powCod A = A` on `PowQuantale X`. -/
@[simp]
theorem self_mul_powCod (A : PowQuantale X) : A * powCod A = A := by
  apply PowQuantale.ext; simp

/-- Arbitrary supremum preservation `powDom (sSup S) = ⨆ A ∈ S, powDom A` on `PowQuantale X`. -/
theorem powDom_sSup (S : Set (PowQuantale X)) : powDom (sSup S) = ⨆ A ∈ S, powDom A := by
  ext y
  simp [toSet_sSup, leftImage_iUnion]

/-- Arbitrary supremum preservation `powCod (sSup S) = ⨆ A ∈ S, powCod A` on `PowQuantale X`. -/
theorem powCod_sSup (S : Set (PowQuantale X)) : powCod (sSup S) = ⨆ A ∈ S, powCod A := by
  ext y
  simp [toSet_sSup, rightImage_iUnion]

/-- Binary supremum preservation `powDom (A ⊔ B) = powDom A ⊔ powDom B` on `PowQuantale X`. -/
theorem powDom_sup (A B : PowQuantale X) : powDom (A ⊔ B) = powDom A ⊔ powDom B := by
  apply PowQuantale.ext; simp [leftImage_union]

/-- Binary supremum preservation `powCod (A ⊔ B) = powCod A ⊔ powCod B` on `PowQuantale X`. -/
theorem powCod_sup (A B : PowQuantale X) : powCod (A ⊔ B) = powCod A ⊔ powCod B := by
  apply PowQuantale.ext; simp [rightImage_union]

/-- Strictness `powDom ⊥ = ⊥` on `PowQuantale X`. -/
@[simp]
theorem powDom_bot : powDom (⊥ : PowQuantale X) = ⊥ := by
  apply PowQuantale.ext; simp

/-- Strictness `powCod ⊥ = ⊥` on `PowQuantale X`. -/
@[simp]
theorem powCod_bot : powCod (⊥ : PowQuantale X) = ⊥ := by
  apply PowQuantale.ext; simp

/-- Commutativity `powDom A * powCod B = powCod B * powDom A` on `PowQuantale X`. -/
theorem powDom_mul_powCod_comm (A B : PowQuantale X) :
    powDom A * powCod B = powCod B * powDom A := by
  apply PowQuantale.ext; simp [leftImage_mcompSet_rightImage_comm]

/-- Commutativity `powCod A * powDom B = powDom B * powCod A` on `PowQuantale X`. -/
theorem powCod_mul_powDom_comm (A B : PowQuantale X) :
    powCod A * powDom B = powDom B * powCod A := by
  apply PowQuantale.ext; simp [rightImage_mcompSet_leftImage_comm]

/-- Commutativity `powDom A * powDom B = powDom B * powDom A` on `PowQuantale X`. -/
theorem powDom_mul_powDom_comm (A B : PowQuantale X) :
    powDom A * powDom B = powDom B * powDom A := by
  apply PowQuantale.ext; simp [leftImage_mcompSet_leftImage_comm]

/-- Commutativity `powCod A * powCod B = powCod B * powCod A` on `PowQuantale X`. -/
theorem powCod_mul_powCod_comm (A B : PowQuantale X) :
    powCod A * powCod B = powCod B * powCod A := by
  apply PowQuantale.ext; simp [rightImage_mcompSet_rightImage_comm]

/-- Subidentity bound `powDom A ≤ 1` on `PowQuantale X`. -/
theorem powDom_le_one (A : PowQuantale X) : powDom A ≤ 1 := by
  rw [le_iff, toSet_powDom, toSet_one]
  exact leftImage_subset_leftUnits A.toSet

/-- Subidentity bound `powCod A ≤ 1` on `PowQuantale X`. -/
theorem powCod_le_one (A : PowQuantale X) : powCod A ≤ 1 := by
  rw [le_iff, toSet_powCod, toSet_one, leftUnits_eq_rightUnits]
  exact rightImage_subset_rightUnits A.toSet

/-- Left export law `powDom (powDom A * B) = powDom A * powDom B` on `PowQuantale X`. -/
theorem powDom_export (A B : PowQuantale X) : powDom (powDom A * B) = powDom A * powDom B := by
  apply PowQuantale.ext; simp [leftImage_mcompSet_leftImage]

/-- Right export law `powCod (A * powCod B) = powCod A * powCod B` on `PowQuantale X`. -/
theorem powCod_export (A B : PowQuantale X) : powCod (A * powCod B) = powCod A * powCod B := by
  apply PowQuantale.ext; simp [rightImage_mcompSet_rightImage]

/-- Modal prequantale structure on `PowQuantale X` over any $\ell r$-multimagma `X`, with
`dom = powDom` and `cod = powCod`. -/
instance instModalPrequantale : ModalPrequantale (PowQuantale X) where
  dom := powDom
  cod := powCod
  le_dom_mul A := (powDom_mul_self A).symm.le
  dom_export := powDom_export
  dom_le_one := powDom_le_one
  dom_sSup := powDom_sSup
  le_mul_cod A := (self_mul_powCod A).symm.le
  cod_export := powCod_export
  cod_le_one := powCod_le_one
  cod_sSup := powCod_sSup
  dom_cod := powDom_powCod
  cod_dom := powCod_powDom

/-- Definitional unfolding of `ModalPrequantale.dom` on `PowQuantale X`. -/
lemma dom_apply (A : PowQuantale X) : ModalPrequantale.dom A = powDom A := by rfl

/-- Definitional unfolding of `ModalPrequantale.cod` on `PowQuantale X`. -/
lemma cod_apply (A : PowQuantale X) : ModalPrequantale.cod A = powCod A := by rfl

/-- In `PowQuantale X`, the domain elements coincide with all subsets of `leftUnits X`
(that is, all subidentities below `1`). -/
theorem domElements_eq_subidentities :
    domElements (PowQuantale X) = {A : PowQuantale X | A.toSet ⊆ leftUnits X} := by
  ext A
  rw [mem_domElements_iff, dom_apply, PowQuantale.ext_iff, toSet_powDom, Set.mem_ofPred_eq]
  exact leftImage_eq_self_iff_subset_leftUnits

end ModalMagmaLaws

section ModalSemigroupLaws

variable {X : Type u}

/-- Weak domain locality `powDom (A * B) ≤ powDom (A * powDom B)` over an
$\ell r$-multisemigroup. -/
theorem powDom_mul_le [LRMultisemigroup X] (A B : PowQuantale X) :
    powDom (A * B) ≤ powDom (A * powDom B) := by
  rw [le_iff]
  simpa using leftImage_mcompSet_subset A.toSet B.toSet

/-- Weak codomain locality `powCod (A * B) ≤ powCod (powCod A * B)` over an
$\ell r$-multisemigroup. -/
theorem powCod_mul_le [LRMultisemigroup X] (A B : PowQuantale X) :
    powCod (A * B) ≤ powCod (powCod A * B) := by
  rw [le_iff]
  simpa using rightImage_mcompSet_subset A.toSet B.toSet

/-- Weakly local modal quantale structure on `PowQuantale X` over any $\ell r$-multisemigroup. -/
instance instWeaklyLocalModalQuantale [LRMultisemigroup X] :
    WeaklyLocalModalQuantale (PowQuantale X) where

/-- Full domain locality `powDom (A * powDom B) = powDom (A * B)` over a local
$\ell r$-multisemigroup. -/
theorem powDom_locality [LocalLRMultisemigroup X] (A B : PowQuantale X) :
    powDom (A * powDom B) = powDom (A * B) := by
  apply PowQuantale.ext
  simpa using (leftImage_mcompSet_eq A.toSet B.toSet).symm

/-- Full codomain locality `powCod (powCod A * B) = powCod (A * B)` over a local
$\ell r$-multisemigroup. -/
theorem powCod_locality [LocalLRMultisemigroup X] (A B : PowQuantale X) :
    powCod (powCod A * B) = powCod (A * B) := by
  apply PowQuantale.ext
  simpa using (rightImage_mcompSet_eq A.toSet B.toSet).symm

/-- Boolean modal quantale structure on `PowQuantale X` over any local $\ell r$-multisemigroup. -/
instance instModalQuantale [LocalLRMultisemigroup X] : ModalQuantale (PowQuantale X) where
  dom_locality := powDom_locality
  cod_locality := powCod_locality

end ModalSemigroupLaws

end PowQuantale

/-! ### 3. Failure of Twisted Laws at Powerset Level & Functional Graph Exception -/

/-- The three-element walking-arrow category `1 → 2` with objects `one`, `two` and arrow `arr`. -/
inductive WalkingArrow : Type
  | /-- Identity morphism on object `1`. -/ one
  | /-- Non-identity morphism `1 → 2`. -/ arr
  | /-- Identity morphism on object `2`. -/ two
  deriving DecidableEq

namespace WalkingArrow

/-- Partial categorical composition on `WalkingArrow`: `1 ⊙ 1 = {1}`, `1 ⊙ a = {a}`,
`a ⊙ 2 = {a}`, `2 ⊙ 2 = {2}`, and `∅` otherwise. -/
def comp : WalkingArrow → WalkingArrow → Set WalkingArrow
  | .one, .one => {.one}
  | .one, .arr => {.arr}
  | .arr, .two => {.arr}
  | .two, .two => {.two}
  | _, _ => ∅

/-- Source map `ℓ` on `WalkingArrow` (`ℓ(1) = ℓ(a) = 1`, `ℓ(2) = 2`). -/
def left : WalkingArrow → WalkingArrow
  | .one => .one
  | .arr => .one
  | .two => .two

/-- Target map `r` on `WalkingArrow` (`r(1) = 1`, `r(a) = r(2) = 2`). -/
def right : WalkingArrow → WalkingArrow
  | .one => .one
  | .arr => .two
  | .two => .two

/-- Multimagma structure on `WalkingArrow`. -/
instance instMultimagma : Multimagma WalkingArrow where
  mcomp := comp

/-- Partiality (`|x ⊙ y| ≤ 1`) of composition on `WalkingArrow`. -/
theorem isPartialOp : IsPartialOp WalkingArrow := by
  rw [isPartialOp_iff]
  intro x y
  cases x <;> cases y <;> simp [mcomp, comp, Set.subsingleton_singleton, Set.subsingleton_empty]

/-- Multisemigroup structure on `WalkingArrow`. -/
instance instMultisemigroup : Multisemigroup WalkingArrow where
  mcomp_assoc a b c := by
    ext z
    cases a <;> cases b <;> cases c <;> cases z <;> simp [mcomp, comp]

/-- $\ell r$-multimagma structure on `WalkingArrow`. -/
instance instLRMultimagma : LRMultimagma WalkingArrow where
  leftMap := left
  rightMap := right
  defined_imp_right_eq_left x y h := by
    rcases defined_iff.mp h with ⟨z, hz⟩
    cases x <;> cases y <;> cases z <;> simp [mcomp, comp, left, right] at hz ⊢
  leftMap_mcomp_self x := by cases x <;> rfl
  self_mcomp_rightMap x := by cases x <;> rfl

@[simp]
private lemma leftMap_eq (x : WalkingArrow) : leftMap x = left x := by rfl

@[simp]
private lemma rightMap_eq (x : WalkingArrow) : rightMap x = right x := by rfl

/-- $\ell r$-multisemigroup structure on `WalkingArrow`. -/
instance instLRMultisemigroup : LRMultisemigroup WalkingArrow where

/-- Local $\ell r$-multisemigroup structure on `WalkingArrow`. -/
instance instLocalLRMultisemigroup : LocalLRMultisemigroup WalkingArrow where
  lr_local := isLRLocal_iff.mpr fun x y h ↦ by
    cases x <;> cases y <;> simp only [rightMap_eq, leftMap_eq, left, right] at h <;>
      try exact absurd h (by decide)
    · exact defined_iff.mpr ⟨.one, by simp [mcomp, comp]⟩
    · exact defined_iff.mpr ⟨.arr, by simp [mcomp, comp]⟩
    · exact defined_iff.mpr ⟨.arr, by simp [mcomp, comp]⟩
    · exact defined_iff.mpr ⟨.two, by simp [mcomp, comp]⟩

/-- Subset `A = {1, a}` of `WalkingArrow` refuting the domain twisted law. -/
def setA : PowQuantale WalkingArrow := .ofSet {.one, .arr}

/-- Subset `B = {2}` of `WalkingArrow` refuting the domain twisted law. -/
def setB : PowQuantale WalkingArrow := .ofSet {.two}

/-- Subset `A' = {1}` of `WalkingArrow` refuting the codomain twisted law. -/
def dualA : PowQuantale WalkingArrow := .ofSet {.one}

/-- Subset `B' = {a, 2}` of `WalkingArrow` refuting the codomain twisted law. -/
def dualB : PowQuantale WalkingArrow := .ofSet {.arr, .two}

/-- In `PowQuantale WalkingArrow`, `A = {1, a}` and `B = {2}` satisfy `A * powDom B = {a}` while
`powDom (A * B) * A = A`, refuting `A * powDom B = powDom (A * B) * A`. -/
theorem mul_powDom_ne :
    setA * PowQuantale.powDom setB = .ofSet {.arr} ∧
      PowQuantale.powDom (setA * setB) * setA = setA ∧
      setA * PowQuantale.powDom setB ≠ PowQuantale.powDom (setA * setB) * setA := by
  refine ⟨PowQuantale.ext ?_, PowQuantale.ext ?_, fun h ↦ ?_⟩
  · ext z
    cases z <;> simp [setA, setB, mcomp, comp, left]
  · ext z
    cases z <;> simp [setA, setB, mcomp, comp, left]
  · have hmem : WalkingArrow.one ∈ (PowQuantale.powDom (setA * setB) * setA).toSet := by
      simp [setA, setB, mcomp, comp, left]
    rw [← h] at hmem
    simp [setA, setB, mcomp, comp, left] at hmem

/-- Dual refutation on `PowQuantale WalkingArrow`: `dualA = {1}` and `dualB = {a, 2}` satisfy
`powCod dualA * dualB = {a}` while `dualB * powCod (dualA * dualB) = dualB`, refuting
`powCod A * B = B * powCod (A * B)`. -/
theorem powCod_mul_ne :
    PowQuantale.powCod dualA * dualB = .ofSet {.arr} ∧
      dualB * PowQuantale.powCod (dualA * dualB) = dualB ∧
      PowQuantale.powCod dualA * dualB ≠ dualB * PowQuantale.powCod (dualA * dualB) := by
  refine ⟨PowQuantale.ext ?_, PowQuantale.ext ?_, fun h ↦ ?_⟩
  · ext z
    cases z <;> simp [dualA, dualB, mcomp, comp, right]
  · ext z
    cases z <;> simp [dualA, dualB, mcomp, comp, right]
  · have hmem : WalkingArrow.two ∈ (dualB * PowQuantale.powCod (dualA * dualB)).toSet := by
      simp [dualA, dualB, mcomp, comp, right]
    rw [← h] at hmem
    simp [dualA, dualB, mcomp, comp, right] at hmem

end WalkingArrow

section PairGroupoidRelations

/-- Pair-groupoid multimagma on `X × X`: `(w, x) ⊙ (y, z) = {(w, z)}` if `x = y`, and `∅`
otherwise. -/
instance instPairGroupoidMultimagma {X : Type u} : Multimagma (X × X) where
  mcomp p q := {r : X × X | p.2 = q.1 ∧ r = (p.1, q.2)}

@[simp]
private lemma mem_pair_mcomp {X : Type u} {p q r : X × X} :
    r ∈ mcomp p q ↔ p.2 = q.1 ∧ r = (p.1, q.2) := by rfl

/-- Partiality of pair-groupoid composition on `X × X`. -/
theorem isPartialOp_pairGroupoid (X : Type u) : IsPartialOp (X × X) := by
  rw [isPartialOp_iff]
  exact fun _ _ _ ⟨_, hr₁⟩ _ ⟨_, hr₂⟩ ↦ hr₁.trans hr₂.symm

/-- Multisemigroup structure on the pair groupoid `X × X`. -/
instance instPairGroupoidMultisemigroup {X : Type u} : Multisemigroup (X × X) where
  mcomp_assoc a b c := by
    ext r
    simp only [Hyperop.mem_hopRight_iff, Hyperop.mem_hopLeft_iff, mem_pair_mcomp]
    grind

/-- $\ell r$-multimagma structure on the pair groupoid `X × X` with `ℓ(x, y) = (x, x)` and
`r(x, y) = (y, y)`. -/
instance instPairGroupoidLRMultimagma {X : Type u} : LRMultimagma (X × X) where
  leftMap p := (p.1, p.1)
  rightMap p := (p.2, p.2)
  defined_imp_right_eq_left _ _ h := by
    rcases defined_iff.mp h with ⟨_, hpq, _⟩
    exact Prod.ext hpq hpq
  leftMap_mcomp_self p := by ext r; simp
  self_mcomp_rightMap p := by ext r; simp

@[simp]
private lemma pair_leftMap {X : Type u} (p : X × X) : leftMap p = (p.1, p.1) := by rfl

@[simp]
private lemma pair_rightMap {X : Type u} (p : X × X) : rightMap p = (p.2, p.2) := by rfl

/-- $\ell r$-multisemigroup structure on the pair groupoid `X × X`. -/
instance instPairGroupoidLRMultisemigroup {X : Type u} : LRMultisemigroup (X × X) where

/-- Local $\ell r$-multisemigroup structure on the pair groupoid `X × X`. -/
instance instPairGroupoidLocalLRMultisemigroup {X : Type u} : LocalLRMultisemigroup (X × X) where
  lr_local := isLRLocal_iff.mpr fun p q h ↦
    defined_iff.mpr ⟨(p.1, q.2), (Prod.mk.inj h).1, rfl⟩

/-- Relational composition formula for `mcompSet` on binary relations `Set (X × X)`. -/
theorem mem_pairGroupoid_mcompSet_iff {X : Type u} {R S : Set (X × X)} {p : X × X} :
    p ∈ mcompSet R S ↔ ∃ y : X, (p.1, y) ∈ R ∧ (y, p.2) ∈ S := by
  simp only [mem_mcompSet_iff, mem_pair_mcomp]
  refine ⟨fun ⟨⟨a₁, a₂⟩, ha, ⟨b₁, b₂⟩, hb, hab, hp⟩ ↦ ?_,
    fun ⟨y, ha, hb⟩ ↦ ⟨(p.1, y), ha, (y, p.2), hb, rfl, rfl⟩⟩
  subst hab hp
  exact ⟨a₂, ha, hb⟩

/-- Relational domain characterization `p ∈ leftImage R ↔ p.1 = p.2 ∧ ∃ y, (p.1, y) ∈ R`. -/
theorem mem_pairGroupoid_leftImage_iff {X : Type u} {R : Set (X × X)} {p : X × X} :
    p ∈ leftImage R ↔ p.1 = p.2 ∧ ∃ y : X, (p.1, y) ∈ R := by
  simp only [mem_leftImage_iff, pair_leftMap, Prod.ext_iff, Prod.exists]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ⟨ha.symm.trans hb, b, ha ▸ hab⟩,
    fun ⟨hp, y, hy⟩ ↦ ⟨p.1, y, hy, rfl, hp⟩⟩

/-- Relational codomain characterization `p ∈ rightImage R ↔ p.1 = p.2 ∧ ∃ x, (x, p.1) ∈ R`. -/
theorem mem_pairGroupoid_rightImage_iff {X : Type u} {R : Set (X × X)} {p : X × X} :
    p ∈ rightImage R ↔ p.1 = p.2 ∧ ∃ x : X, (x, p.1) ∈ R := by
  simp only [mem_rightImage_iff, pair_rightMap, Prod.ext_iff, Prod.exists]
  exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ⟨ha.symm.trans hb, a, ha ▸ hab⟩,
    fun ⟨hp, x, hx⟩ ↦ ⟨x, p.1, hx, rfl, hp⟩⟩

/-- Binary relation `R = {(false, false), (false, true)}` on `Bool` encoding the walking arrow. -/
def relCounterR : PowQuantale (Bool × Bool) := .ofSet {(false, false), (false, true)}

/-- Binary relation `S = {(true, true)}` on `Bool` encoding the target loop. -/
def relCounterS : PowQuantale (Bool × Bool) := .ofSet {(true, true)}

/-- Converse binary relation `R˘ = {(false, false), (true, false)}` on `Bool`. -/
def relCounterRConv : PowQuantale (Bool × Bool) := .ofSet {(false, false), (true, false)}

/-- On binary relations `PowQuantale (Bool × Bool)`, `R * powDom S = {(false, true)}` whereas
`powDom (R * S) * R = R`, refuting `R * powDom S = powDom (R * S) * R`. -/
theorem relCounter_mul_powDom_ne :
    relCounterR * PowQuantale.powDom relCounterS = .ofSet {(false, true)} ∧
      PowQuantale.powDom (relCounterR * relCounterS) * relCounterR = relCounterR ∧
      relCounterR * PowQuantale.powDom relCounterS ≠
        PowQuantale.powDom (relCounterR * relCounterS) * relCounterR := by
  refine ⟨PowQuantale.ext ?_, PowQuantale.ext ?_, fun h ↦ ?_⟩
  · ext ⟨u, v⟩
    cases u <;> cases v <;> simp [relCounterR, relCounterS]
  · ext ⟨u, v⟩
    cases u <;> cases v <;> simp [relCounterR, relCounterS]
  · have hmem : (false, false) ∈
        (PowQuantale.powDom (relCounterR * relCounterS) * relCounterR).toSet := by
      simp [relCounterR, relCounterS]
    rw [← h] at hmem
    simp [relCounterR, relCounterS] at hmem

/-- Dual relation counterexample on `PowQuantale (Bool × Bool)` using the converse relation
`relCounterRConv`: `powCod S * R˘ = {(true, false)}` whereas `R˘ * powCod (S * R˘) = R˘`. -/
theorem relCounter_powCod_mul_ne :
    PowQuantale.powCod relCounterS * relCounterRConv = .ofSet {(true, false)} ∧
      relCounterRConv * PowQuantale.powCod (relCounterS * relCounterRConv) = relCounterRConv ∧
      PowQuantale.powCod relCounterS * relCounterRConv ≠
        relCounterRConv * PowQuantale.powCod (relCounterS * relCounterRConv) := by
  refine ⟨PowQuantale.ext ?_, PowQuantale.ext ?_, fun h ↦ ?_⟩
  · ext ⟨u, v⟩
    cases u <;> cases v <;> simp [relCounterRConv, relCounterS]
  · ext ⟨u, v⟩
    cases u <;> cases v <;> simp [relCounterRConv, relCounterS]
  · have hmem : (false, false) ∈
        (relCounterRConv * PowQuantale.powCod (relCounterS * relCounterRConv)).toSet := by
      simp [relCounterRConv, relCounterS]
    rw [← h] at hmem
    simp [relCounterRConv, relCounterS] at hmem

/-- Relational graph `G(f) = {(x, f x) | x : X}` of a total function `f : X → X`. -/
def graphRel {X : Type u} (f : X → X) : Set (X × X) :=
  {(x, f x) | x : X}

/-- Definitional unfolding of `graphRel`. -/
lemma graphRel_def {X : Type u} (f : X → X) : graphRel f = {(x, f x) | x : X} := by rfl

/-- Membership characterization `p ∈ graphRel f ↔ p.2 = f p.1`. -/
@[simp, grind =]
lemma mem_graphRel_iff {X : Type u} {f : X → X} {p : X × X} :
    p ∈ graphRel f ↔ p.2 = f p.1 := by
  simp only [graphRel_def, Set.mem_ofPred_eq, Prod.ext_iff]
  exact ⟨fun ⟨x, hx₁, hx₂⟩ ↦ hx₂.symm.trans (congrArg f hx₁), fun hp ↦ ⟨p.1, rfl, hp.symm⟩⟩

/-- Element of the binary-relation powerset quantale `PowQuantale (X × X)` given by the graph of
`f : X → X`. -/
def graphPow {X : Type u} (f : X → X) : PowQuantale (X × X) :=
  PowQuantale.ofSet (graphRel f)

/-- Definitional unfolding of `graphPow`. -/
lemma graphPow_def {X : Type u} (f : X → X) : graphPow f = PowQuantale.ofSet (graphRel f) := by rfl

/-- Underlying subset of `graphPow f`. -/
@[simp]
lemma toSet_graphPow {X : Type u} (f : X → X) : (graphPow f).toSet = graphRel f := by rfl

/-- Composition of functional graphs `G(f) ⊙ G(g) = G(g ∘ f)` on `Set (X × X)`. -/
theorem graphRel_mcompSet {X : Type u} (f g : X → X) :
    mcompSet (graphRel f) (graphRel g) = graphRel (g ∘ f) := by
  ext ⟨u, v⟩
  simp

/-- Composition of functional graphs `graphPow f * graphPow g = graphPow (g ∘ f)` in
`PowQuantale (X × X)`. -/
theorem graphPow_mul {X : Type u} (f g : X → X) :
    graphPow f * graphPow g = graphPow (g ∘ f) := by
  apply PowQuantale.ext
  simpa using graphRel_mcompSet f g

/-- The relational domain of the graph of any total function `f : X → X` is the identity relation
`leftUnits (X × X)`. -/
@[simp]
theorem leftImage_graphRel {X : Type u} (f : X → X) :
    leftImage (graphRel f) = leftUnits (X × X) := by
  ext p
  simp [mem_leftUnits_iff, Prod.ext_iff]

/-- In `PowQuantale (X × X)`, `powDom (graphPow f) = 1` for every total function `f : X → X`. -/
@[simp]
theorem powDom_graphPow {X : Type u} (f : X → X) : PowQuantale.powDom (graphPow f) = 1 := by
  apply PowQuantale.ext
  simp

/-- Domain twisted identity `G(f) ⊙ ℓ(G(g)) = ℓ(G(f) ⊙ G(g)) ⊙ G(f)` on graphs of total functions
`f, g : X → X`. -/
theorem graphRel_mcompSet_leftImage {X : Type u} (f g : X → X) :
    mcompSet (graphRel f) (leftImage (graphRel g)) =
      mcompSet (leftImage (mcompSet (graphRel f) (graphRel g))) (graphRel f) := by
  rw [graphRel_mcompSet, leftImage_graphRel, leftImage_graphRel, mcompSet_leftUnits,
    leftUnits_mcompSet]

/-- Domain twisted identity `graphPow f * powDom (graphPow g) =
powDom (graphPow f * graphPow g) * graphPow f` in `PowQuantale (X × X)`. -/
theorem graphPow_mul_powDom {X : Type u} (f g : X → X) :
    graphPow f * PowQuantale.powDom (graphPow g) =
      PowQuantale.powDom (graphPow f * graphPow g) * graphPow f := by
  apply PowQuantale.ext
  simpa using graphRel_mcompSet_leftImage f g

/-- Codomain twisted identity `r(G(f)) ⊙ G(g) = G(g) ⊙ r(G(f) ⊙ G(g))` on functional graphs when
`g` is injective. -/
theorem rightImage_mcompSet_graphRel_of_injective {X : Type u} (f : X → X) {g : X → X}
    (hg : Function.Injective g) :
    mcompSet (rightImage (graphRel f)) (graphRel g) =
      mcompSet (graphRel g) (rightImage (mcompSet (graphRel f) (graphRel g))) := by
  rw [graphRel_mcompSet]
  ext ⟨u, v⟩
  simp only [mem_pairGroupoid_mcompSet_iff, mem_pairGroupoid_rightImage_iff, mem_graphRel_iff,
    Function.comp_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, ⟨rfl, x, rfl⟩, rfl⟩
    exact ⟨g (f x), rfl, rfl, x, rfl⟩
  · rintro ⟨y, rfl, rfl, x, hgfx⟩
    exact ⟨u, ⟨rfl, x, hg hgfx⟩, rfl⟩

/-- Codomain twisted identity `powCod (graphPow f) * graphPow g =
graphPow g * powCod (graphPow f * graphPow g)` in `PowQuantale (X × X)` when `g` is injective. -/
theorem powCod_mul_graphPow_of_injective {X : Type u} (f : X → X) {g : X → X}
    (hg : Function.Injective g) :
    PowQuantale.powCod (graphPow f) * graphPow g =
      graphPow g * PowQuantale.powCod (graphPow f * graphPow g) := by
  apply PowQuantale.ext
  simpa using rightImage_mcompSet_graphRel_of_injective f hg

/-- Without injectivity of `g`, the codomain twisted identity fails on functional graphs over
`Bool`: for constant `f = g = fun _ ↦ false`, `powCod (graphPow f) * graphPow g ≠
graphPow g * powCod (graphPow f * graphPow g)`. -/
theorem exists_graphPow_powCod_mul_ne :
    ∃ f g : Bool → Bool,
      PowQuantale.powCod (graphPow f) * graphPow g ≠
        graphPow g * PowQuantale.powCod (graphPow f * graphPow g) := by
  refine ⟨fun _ ↦ false, fun _ ↦ false, fun h ↦ ?_⟩
  have hmem : (true, false) ∈
      (graphPow (fun _ : Bool ↦ false) *
        PowQuantale.powCod (graphPow (fun _ : Bool ↦ false) *
          graphPow (fun _ : Bool ↦ false))).toSet := by
    simp [graphPow_mul]
  rw [← h] at hmem
  simp at hmem

end PairGroupoidRelations

end Papers.arxiv_2105_00188
