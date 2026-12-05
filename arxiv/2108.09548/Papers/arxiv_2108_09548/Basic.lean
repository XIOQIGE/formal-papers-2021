module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda and Helmut Länger,
   "Implication in finite posets with pseudocomplemented sections", arXiv:2108.09548v1,
   https://arxiv.org/abs/2108.09548v1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Mathlib.Order.Antichain
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.LatticeIntervals
public import Mathlib.Order.Preorder.Finite

/-!
# Posets with Pseudocomplemented Sections and Unsharp Implication

This module formalizes the foundational order-theoretic definitions and Section 2–3 properties of
finite posets with pseudocomplemented sections and bounded pseudocomplemented posets:

## Main declarations

- Minimal and maximal element operators `Order.minElts` and `Order.maxElts` on subsets of a
  partial order, together with finiteness existence and singleton/interval characterizations.
- `Order.PseudocomplementedPoset`: posets with bottom element equipped with pseudocomplementation
  `pcompl`, satisfying the negation laws `(P1)–(P4)` (`Order.PseudocomplementedPoset.pcompl_bot`,
  `pcompl_top`, `pcompl_anti`, `le_pcompl_pcompl`, `pcompl_pcompl_pcompl`), Glivenko's theorem for
  bounded pseudocomplemented posets (`Order.RegularSubposet`, `Order.IsComplementedPoset`,
  `Order.RegularSubposet.isComplementedPoset`), and relative/sectional pseudocomplements
  (`Order.IsRelativePseudocompl`, `Order.IsSectionalPseudocompl`,
  `Order.sectionalPseudocompl_le_sectionPseudocompl`).
- `Order.SecPseudocomplPoset`: posets with top element `1` whose principal upper sections `[y, 1]`
  are pseudocomplemented, with sectional pseudocomplement `Order.secCompl`, set-valued unsharp
  implication `Order.secImp`, set liftings `Order.secImpSetRight` and `Order.secImpSetLeft`, and
  their elementary calculus.

## Source correspondence

From `main.tex` (`arXiv:2108.09548`):
- Section 2 (`L(A)`, `U(A)`, `Min A`, `Max A`, pseudocomplemented poset, Definition of finite poset
  with pseudocomplemented sections, `\label{rem1}`, `\label{lem1}`, `\label{prop1}`, Proposition
  2.5, definitions of relative and sectional pseudocomplement, Remark 2.6).
- Section 3 (`(P1)–(P4)`, Remark 3.6, Proposition 3.7).

## Formalization notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2108_09548

namespace Order

section MinMaxElts

variable {P : Type*} [PartialOrder P] {s : Set P} {a b x : P}

/-- The set of minimal elements of a subset `s` of a partial order `P`. -/
def minElts (s : Set P) : Set P :=
  {y : P | Minimal (· ∈ s) y}

/-- The set of maximal elements of a subset `s` of a partial order `P`. -/
def maxElts (s : Set P) : Set P :=
  {y : P | Maximal (· ∈ s) y}

/-- Definitional unfolding of `Order.minElts`. -/
theorem minElts_def (s : Set P) : minElts s = {y : P | Minimal (· ∈ s) y} := rfl

/-- Definitional unfolding of `Order.maxElts`. -/
theorem maxElts_def (s : Set P) : maxElts s = {y : P | Maximal (· ∈ s) y} := rfl

@[simp, grind =]
lemma mem_minElts_iff : x ∈ minElts s ↔ x ∈ s ∧ ∀ ⦃y : P⦄, y ∈ s → y ≤ x → x = y :=
  minimal_mem_iff

@[simp, grind =]
lemma mem_maxElts_iff : x ∈ maxElts s ↔ x ∈ s ∧ ∀ ⦃y : P⦄, y ∈ s → x ≤ y → x = y :=
  maximal_mem_iff

/-- Every element of `Order.minElts s` belongs to `s`. -/
theorem minElts_subset (s : Set P) : minElts s ⊆ s :=
  setOfPred_minimal_subset s

/-- Every element of `Order.maxElts s` belongs to `s`. -/
theorem maxElts_subset (s : Set P) : maxElts s ⊆ s :=
  setOfPred_maximal_subset s

/-- `Order.minElts s` is an antichain. -/
theorem isAntichain_minElts (s : Set P) : IsAntichain (· ≤ ·) (minElts s) :=
  fun _ hx _ hy hne hxy ↦ hne ((mem_minElts_iff.mp hy).2 (mem_minElts_iff.mp hx).1 hxy).symm

/-- `Order.maxElts s` is an antichain. -/
theorem isAntichain_maxElts (s : Set P) : IsAntichain (· ≤ ·) (maxElts s) :=
  fun _ hx _ hy hne hxy ↦ hne ((mem_maxElts_iff.mp hx).2 (mem_maxElts_iff.mp hy).1 hxy)

/-- Taking minimal elements of `Order.minElts s` returns `Order.minElts s`. -/
@[simp, grind =]
theorem minElts_idem (s : Set P) : minElts (minElts s) = minElts s := by
  ext y
  simp only [mem_minElts_iff]
  exact ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, fun z hz hzy ↦ hy.2 hz.1 hzy⟩⟩

/-- Taking maximal elements of `Order.maxElts s` returns `Order.maxElts s`. -/
@[simp, grind =]
theorem maxElts_idem (s : Set P) : maxElts (maxElts s) = maxElts s := by
  ext y
  simp only [mem_maxElts_iff]
  exact ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, fun z hz hyz ↦ hy.2 hz.1 hyz⟩⟩

/-- In a finite partial order, every element of `s` lies above some minimal element of `s`. -/
theorem exists_ge_mem_minElts_of_finite [Finite P] (hx : x ∈ s) :
    ∃ m ∈ minElts s, m ≤ x :=
  let ⟨m, hmx, hm⟩ := Set.Finite.exists_le_minimal (Set.toFinite s) hx
  ⟨m, hm, hmx⟩

/-- In a finite partial order, every element of `s` lies below some maximal element of `s`. -/
theorem exists_le_mem_maxElts_of_finite [Finite P] (hx : x ∈ s) :
    ∃ m ∈ maxElts s, x ≤ m :=
  let ⟨m, hxm, hm⟩ := Set.Finite.exists_le_maximal (Set.toFinite s) hx
  ⟨m, hm, hxm⟩

/-- Every nonempty subset of a finite partial order has a minimal element. -/
theorem minElts_nonempty_of_finite [Finite P] (hs : s.Nonempty) : (minElts s).Nonempty :=
  let ⟨m, hm⟩ := Set.Finite.exists_minimal (Set.toFinite s) hs
  ⟨m, hm⟩

/-- Every nonempty subset of a finite partial order has a maximal element. -/
theorem maxElts_nonempty_of_finite [Finite P] (hs : s.Nonempty) : (maxElts s).Nonempty :=
  let ⟨m, hm⟩ := Set.Finite.exists_maximal (Set.toFinite s) hs
  ⟨m, hm⟩

/-- If `a` is the least element of `s`, then `Order.minElts s = {a}`. -/
theorem isLeast_minElts_eq (ha : IsLeast s a) : minElts s = {a} :=
  Set.ext fun _ ↦ IsLeast.minimal_iff ha

/-- If `a` is the greatest element of `s`, then `Order.maxElts s = {a}`. -/
theorem isGreatest_maxElts_eq (ha : IsGreatest s a) : maxElts s = {a} :=
  Set.ext fun _ ↦ IsGreatest.maximal_iff ha

@[simp, grind =]
lemma minElts_singleton (a : P) : minElts ({a} : Set P) = {a} :=
  isLeast_minElts_eq isLeast_singleton

@[simp, grind =]
lemma maxElts_singleton (a : P) : maxElts ({a} : Set P) = {a} :=
  isGreatest_maxElts_eq isGreatest_singleton

@[simp, grind =]
lemma minElts_Ici (a : P) : minElts (Set.Ici a) = {a} :=
  isLeast_minElts_eq isLeast_Ici

@[simp, grind =]
lemma maxElts_Iic (a : P) : maxElts (Set.Iic a) = {a} :=
  isGreatest_maxElts_eq isGreatest_Iic

/-- If `s` is the least upper bound of `{a, b}`, then `Order.minElts (upperBounds {a, b}) = {s}`. -/
theorem isLUB_minElts_upperBounds_eq {s : P} (hs : IsLUB {a, b} s) :
    minElts (upperBounds {a, b}) = {s} :=
  isLeast_minElts_eq hs

/-- If `i` is the greatest lower bound of `{a, b}`, then
`Order.maxElts (lowerBounds {a, b}) = {i}`. -/
theorem isGLB_maxElts_lowerBounds_eq {i : P} (hi : IsGLB {a, b} i) :
    maxElts (lowerBounds {a, b}) = {i} :=
  isGreatest_maxElts_eq hi

/-- When `a ≤ b`, the minimal upper bounds of `{a, b}` form the singleton `{b}`. -/
theorem minElts_upperBounds_pair_of_le (hab : a ≤ b) :
    minElts (upperBounds {a, b}) = {b} := by
  have hU : upperBounds {a, b} = Set.Ici b := by
    ext x
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Set.mem_Ici]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hab.trans h, h⟩⟩
  rw [hU, minElts_Ici]

/-- When `a ≤ b`, the maximal lower bounds of `{a, b}` form the singleton `{a}`. -/
theorem maxElts_lowerBounds_pair_of_le (hab : a ≤ b) :
    maxElts (lowerBounds {a, b}) = {a} := by
  have hL : lowerBounds {a, b} = Set.Iic a := by
    ext x
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Set.mem_Iic]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.trans hab⟩⟩
  rw [hL, maxElts_Iic]

/-- In a finite poset with top element `⊤`, `Order.minElts (upperBounds {a, b})` is nonempty. -/
theorem minElts_upperBounds_pair_nonempty [OrderTop P] [Finite P] (a b : P) :
    (minElts (upperBounds {a, b})).Nonempty :=
  minElts_nonempty_of_finite ⟨⊤, fun _ _ ↦ le_top⟩

/-- In a finite poset with bottom element `⊥`, `Order.maxElts (lowerBounds {a, b})` is nonempty. -/
theorem maxElts_lowerBounds_pair_nonempty [OrderBot P] [Finite P] (a b : P) :
    (maxElts (lowerBounds {a, b})).Nonempty :=
  maxElts_nonempty_of_finite ⟨⊥, fun _ _ ↦ bot_le⟩

/-- In a poset with top element `⊤`, the minimal upper bounds of `{⊤, a}` form `{⊤}`. -/
@[grind =]
theorem minElts_upperBounds_top_left [OrderTop P] (a : P) :
    minElts (upperBounds {(⊤ : P), a}) = {⊤} := by
  rw [Set.pair_comm]
  exact minElts_upperBounds_pair_of_le le_top

/-- In a poset with bottom element `⊥`, the maximal lower bounds of `{a, ⊥}` form `{⊥}`. -/
@[grind =]
theorem maxElts_lowerBounds_bot_right [OrderBot P] (a : P) :
    maxElts (lowerBounds {a, (⊥ : P)}) = {⊥} := by
  rw [Set.pair_comm]
  exact maxElts_lowerBounds_pair_of_le bot_le

end MinMaxElts

section PseudocomplementedPosetDefs

/-- A pseudocomplemented poset `(P, ≤, pcompl, ⊥)` is a partial order with bottom element `⊥`
and unary operation `pcompl` such that for each `x : P`, `pcompl x` is the greatest element of
`P` satisfying `lowerBounds {x, pcompl x} = {⊥}`. -/
@[ext]
class PseudocomplementedPoset (P : Type*) [PartialOrder P] [OrderBot P] where
  /-- Pseudocomplement operation `x ↦ x^*`. -/
  pcompl : P → P
  /-- For every `x`, `pcompl x` is the greatest element satisfying `L(x, x^*) = {⊥}`. -/
  isGreatest_pcompl : ∀ x : P, IsGreatest {y : P | lowerBounds {x, y} = {⊥}} (pcompl x)

namespace PseudocomplementedPoset

section Basic

variable {P : Type*} [PartialOrder P] [OrderBot P] [PseudocomplementedPoset P] {x y : P}

/-- `L(x, pcompl x) = {⊥}` in any pseudocomplemented poset. -/
theorem lowerBounds_pair_pcompl (x : P) : lowerBounds {x, pcompl x} = {⊥} :=
  (isGreatest_pcompl x).1

/-- Universal characterization of `y ≤ pcompl x` via `L(x, y) = {⊥}`. -/
@[simp, grind =]
theorem le_pcompl_iff : y ≤ pcompl x ↔ lowerBounds {x, y} = {⊥} := by
  refine ⟨fun hy ↦ ?_, fun hy ↦ (isGreatest_pcompl x).2 hy⟩
  ext z
  simp only [Set.mem_singleton_iff, mem_lowerBounds, Set.mem_insert_iff, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨hzx, hzy⟩ ↦ ?_, fun h ↦ h ▸ ⟨bot_le, bot_le⟩⟩
  have hmem : z ∈ lowerBounds {x, pcompl x} := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨hzx, hzy.trans hy⟩
  rw [lowerBounds_pair_pcompl] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-- In a poset with bottom `⊥`, `L(x, y) = {⊥}` means `⊥` is the greatest lower bound `x ∧ y`. -/
theorem lowerBounds_pair_eq_singleton_bot_iff_isGLB {Q : Type*} [PartialOrder Q] [OrderBot Q]
    (a b : Q) : lowerBounds {a, b} = {⊥} ↔ IsGLB {a, b} (⊥ : Q) := by
  refine ⟨fun h ↦ ⟨fun _ _ ↦ bot_le, fun z hz ↦ ?_⟩, fun h ↦ ?_⟩
  · have hz' : z ∈ lowerBounds {a, b} := hz
    rw [h] at hz'
    exact (Set.mem_singleton_iff.mp hz').le
  · ext z
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hz ↦ le_antisymm (h.2 hz) bot_le, fun hz ↦ hz ▸ fun _ _ ↦ bot_le⟩

/-- In a pseudocomplemented poset, the meet `x ∧ pcompl x` exists and equals `⊥`. -/
theorem isGLB_pair_pcompl (x : P) : IsGLB {x, pcompl x} (⊥ : P) :=
  (lowerBounds_pair_eq_singleton_bot_iff_isGLB x (pcompl x)).mp (lowerBounds_pair_pcompl x)

/-- Uniqueness of the pseudocomplement of `x`. -/
theorem pcompl_unique (hy : IsGreatest {z : P | lowerBounds {x, z} = {⊥}} y) : y = pcompl x :=
  hy.unique (isGreatest_pcompl x)

/-- `(P2)`: Pseudocomplementation is antitone (`x ≤ y → y^* ≤ x^*`). -/
theorem pcompl_anti (hxy : x ≤ y) : pcompl y ≤ pcompl x := by
  rw [le_pcompl_iff]
  ext z
  simp only [Set.mem_singleton_iff, mem_lowerBounds, Set.mem_insert_iff, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨hzx, hzp⟩ ↦ ?_, fun h ↦ h ▸ ⟨bot_le, bot_le⟩⟩
  have hmem : z ∈ lowerBounds {y, pcompl y} := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨hzx.trans hxy, hzp⟩
  rw [lowerBounds_pair_pcompl] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-- `(P3)`: Every element lies below its double pseudocomplement (`x ≤ x^{**}`). -/
theorem le_pcompl_pcompl (x : P) : x ≤ pcompl (pcompl x) := by
  rw [le_pcompl_iff, Set.pair_comm]
  exact lowerBounds_pair_pcompl x

/-- `(P4)`: Triple pseudocomplementation collapses (`x^{***} = x^*`). -/
@[simp, grind =]
theorem pcompl_pcompl_pcompl (x : P) : pcompl (pcompl (pcompl x)) = pcompl x :=
  le_antisymm (pcompl_anti (le_pcompl_pcompl x)) (le_pcompl_pcompl (pcompl x))

/-- `(P1)` (bottom): In a bounded pseudocomplemented poset, `⊥^* = ⊤`. -/
@[simp, grind =]
theorem pcompl_bot [OrderTop P] : pcompl (⊥ : P) = ⊤ := by
  refine top_unique ?_
  rw [le_pcompl_iff]
  ext z
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hz, _⟩ ↦ le_antisymm hz bot_le, fun h ↦ h ▸ ⟨le_rfl, le_top⟩⟩

/-- `(P1)` (top): In a bounded pseudocomplemented poset, `⊤^* = ⊥`. -/
@[simp, grind =]
theorem pcompl_top [OrderTop P] : pcompl (⊤ : P) = ⊥ := by
  refine le_antisymm ?_ bot_le
  have hmem : pcompl (⊤ : P) ∈ lowerBounds {(⊤ : P), pcompl (⊤ : P)} := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨le_top, le_rfl⟩
  rw [lowerBounds_pair_pcompl] at hmem
  exact (Set.mem_singleton_iff.mp hmem).le

end Basic

end PseudocomplementedPoset

section GlivenkoAndRelative

/-- The regular subposet `P' := {x^* | x ∈ P}` of a pseudocomplemented poset. -/
def RegularSubposet (P : Type*) [PartialOrder P] [OrderBot P] [PseudocomplementedPoset P] :
    Type _ :=
  {x : P // x ∈ Set.range (PseudocomplementedPoset.pcompl : P → P)}

namespace RegularSubposet

variable {P : Type*} [PartialOrder P] [OrderBot P] [PseudocomplementedPoset P]

/-- Induced subposet order on `Order.RegularSubposet P`. -/
instance : PartialOrder (RegularSubposet P) :=
  Subtype.partialOrder _

/-- Coercion from `Order.RegularSubposet P` to `P`. -/
instance : CoeOut (RegularSubposet P) P :=
  ⟨Subtype.val⟩

/-- Extensionality for `Order.RegularSubposet P`: equality is determined by coercion to `P`. -/
@[ext]
theorem ext {a b : RegularSubposet P} (h : (a : P) = (b : P)) : a = b :=
  Subtype.ext h

/-- Definitional characterization of `Order.RegularSubposet`. -/
theorem regularSubposet_def :
    RegularSubposet P = {x : P // x ∈ Set.range (PseudocomplementedPoset.pcompl : P → P)} := rfl

/-- In any pseudocomplemented poset, `P' = {x ∈ P | x^{**} = x}`. -/
@[grind =]
theorem mem_range_pcompl_iff {x : P} :
    x ∈ Set.range (PseudocomplementedPoset.pcompl : P → P) ↔
      PseudocomplementedPoset.pcompl (PseudocomplementedPoset.pcompl x) = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ PseudocomplementedPoset.pcompl_pcompl_pcompl y,
   fun hx ↦ ⟨PseudocomplementedPoset.pcompl x, hx⟩⟩

/-- Every element `a` of `RegularSubposet P` satisfies `a^{**} = a`. -/
@[simp, grind =]
theorem pcompl_pcompl_val (a : RegularSubposet P) :
    PseudocomplementedPoset.pcompl (PseudocomplementedPoset.pcompl (a : P)) = (a : P) :=
  mem_range_pcompl_iff.mp a.2

/-- Complement operation on `Order.RegularSubposet P` induced by `pcompl`. -/
def compl (a : RegularSubposet P) : RegularSubposet P :=
  ⟨PseudocomplementedPoset.pcompl a.1, a.1, rfl⟩

/-- Definitional unfolding of `RegularSubposet.compl`. -/
theorem compl_def (a : RegularSubposet P) :
    compl a = ⟨PseudocomplementedPoset.pcompl a.1, a.1, rfl⟩ := rfl

@[simp, grind =]
lemma coe_compl (a : RegularSubposet P) : ((compl a : RegularSubposet P) : P) =
    PseudocomplementedPoset.pcompl (a : P) := rfl

/-- `RegularSubposet.compl` is involutive on `Order.RegularSubposet P`. -/
@[simp, grind =]
theorem compl_compl (a : RegularSubposet P) : compl (compl a) = a :=
  ext (pcompl_pcompl_val a)

/-- `RegularSubposet.compl` is antitone on `Order.RegularSubposet P`. -/
theorem compl_anti : Antitone (compl : RegularSubposet P → RegularSubposet P) :=
  fun _ _ hab ↦ PseudocomplementedPoset.pcompl_anti (P := P) hab

/-- Bounded order instance on `Order.RegularSubposet P` when `P` has a top element. -/
instance [OrderTop P] : BoundedOrder (RegularSubposet P) where
  top := ⟨⊤, ⊥, PseudocomplementedPoset.pcompl_bot⟩
  le_top _ := le_top
  bot := ⟨⊥, ⊤, PseudocomplementedPoset.pcompl_top⟩
  bot_le _ := bot_le

@[simp, grind =]
lemma coe_top [OrderTop P] : ((⊤ : RegularSubposet P) : P) = ⊤ := rfl

@[simp, grind =]
lemma coe_bot [OrderTop P] : ((⊥ : RegularSubposet P) : P) = ⊥ := rfl

/-- In `Order.RegularSubposet P`, `L(a, a') = {⊥}`. -/
theorem lowerBounds_pair_compl [OrderTop P] (a : RegularSubposet P) :
    lowerBounds {a, compl a} = {⊥} := by
  ext b
  simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨hba, hbac⟩ ↦ ?_, fun hb ↦ hb ▸ ⟨bot_le, bot_le⟩⟩
  have hmem : (b : P) ∈ lowerBounds {(a : P), PseudocomplementedPoset.pcompl (a : P)} := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨hba, hbac⟩
  rw [PseudocomplementedPoset.lowerBounds_pair_pcompl] at hmem
  exact ext (Set.mem_singleton_iff.mp hmem)

/-- In `Order.RegularSubposet P`, `U(a, a') = {⊤}`. -/
theorem upperBounds_pair_compl [OrderTop P] (a : RegularSubposet P) :
    upperBounds {a, compl a} = {⊤} := by
  ext b
  simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq]
  refine ⟨fun ⟨hab, hacb⟩ ↦ ?_, fun hb ↦ hb ▸ ⟨le_top, le_top⟩⟩
  have h1 : compl b ≤ a := by
    have h := compl_anti hacb
    simpa only [compl_compl] using h
  have h2 : compl b ≤ compl a := compl_anti hab
  have hmem : compl b ∈ lowerBounds {a, compl a} := by
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨h1, h2⟩
  rw [lowerBounds_pair_compl] at hmem
  have hcb : compl b = ⊥ := Set.mem_singleton_iff.mp hmem
  have hb' : b = compl ⊥ := by rw [← hcb, compl_compl]
  rw [hb']
  exact ext PseudocomplementedPoset.pcompl_bot

end RegularSubposet

/-- Predicate asserting that a bounded poset `(Q, ≤, ⊥, ⊤)` equipped with an operation `c : Q → Q`
is a complemented poset (`L(a, c a) = {⊥}` and `U(a, c a) = {⊤}` for every `a : Q`). -/
def IsComplementedPoset (Q : Type*) [PartialOrder Q] [BoundedOrder Q] (c : Q → Q) : Prop :=
  ∀ a : Q, lowerBounds {a, c a} = {⊥} ∧ upperBounds {a, c a} = {⊤}

/-- Definitional unfolding of `Order.IsComplementedPoset`. -/
@[simp, grind =]
theorem isComplementedPoset_iff {Q : Type*} [PartialOrder Q] [BoundedOrder Q] (c : Q → Q) :
    IsComplementedPoset Q c ↔ ∀ a : Q, lowerBounds {a, c a} = {⊥} ∧ upperBounds {a, c a} = {⊤} :=
  Iff.rfl

/-- Glivenko's theorem for bounded pseudocomplemented posets: the regular subposet
`(P', ≤, compl, ⊥, ⊤)` is a complemented poset. -/
theorem RegularSubposet.isComplementedPoset (P : Type*) [PartialOrder P] [BoundedOrder P]
    [PseudocomplementedPoset P] :
    IsComplementedPoset (RegularSubposet P) RegularSubposet.compl :=
  fun a ↦ ⟨RegularSubposet.lowerBounds_pair_compl a, RegularSubposet.upperBounds_pair_compl a⟩

/-- `x` is the relative pseudocomplement `a * b` of `a` with respect to `b` if `x` is the greatest
element satisfying `L(a, x) ⊆ L(b)`. -/
def IsRelativePseudocompl {P : Type*} [PartialOrder P] (a b x : P) : Prop :=
  IsGreatest {y : P | lowerBounds {a, y} ⊆ lowerBounds {b}} x

/-- Definitional unfolding of `Order.IsRelativePseudocompl`. -/
@[simp, grind =]
theorem isRelativePseudocompl_iff {P : Type*} [PartialOrder P] {a b x : P} :
    IsRelativePseudocompl a b x ↔ IsGreatest {y : P | lowerBounds {a, y} ⊆ lowerBounds {b}} x :=
  Iff.rfl

/-- A poset is relatively pseudocomplemented if every pair `(a, b)` admits a relative
pseudocomplement `a * b`. -/
def IsRelativelyPseudocomplemented (P : Type*) [PartialOrder P] : Prop :=
  ∀ a b : P, ∃ x : P, IsRelativePseudocompl a b x

/-- Definitional unfolding of `Order.IsRelativelyPseudocomplemented`. -/
@[simp, grind =]
theorem isRelativelyPseudocomplemented_iff {P : Type*} [PartialOrder P] :
    IsRelativelyPseudocomplemented P ↔ ∀ a b : P, ∃ x : P, IsRelativePseudocompl a b x :=
  Iff.rfl

/-- `x` is the sectional pseudocomplement `a ∘ b` of `a` with respect to `b` if `x` is the
greatest element satisfying `L(U(a, b), x) = L(b)`. -/
def IsSectionalPseudocompl {P : Type*} [PartialOrder P] (a b x : P) : Prop :=
  IsGreatest {y : P | lowerBounds (insert y (upperBounds {a, b})) = lowerBounds {b}} x

/-- Definitional unfolding of `Order.IsSectionalPseudocompl`. -/
@[simp, grind =]
theorem isSectionalPseudocompl_iff {P : Type*} [PartialOrder P] {a b x : P} :
    IsSectionalPseudocompl a b x ↔
      IsGreatest {y : P | lowerBounds (insert y (upperBounds {a, b})) = lowerBounds {b}} x :=
  Iff.rfl

/-- A poset is sectionally pseudocomplemented if every pair `(a, b)` admits a sectional
pseudocomplement `a ∘ b`. -/
def IsSectionallyPseudocomplemented (P : Type*) [PartialOrder P] : Prop :=
  ∀ a b : P, ∃ x : P, IsSectionalPseudocompl a b x

/-- Definitional unfolding of `Order.IsSectionallyPseudocomplemented`. -/
@[simp, grind =]
theorem isSectionallyPseudocomplemented_iff {P : Type*} [PartialOrder P] :
    IsSectionallyPseudocomplemented P ↔ ∀ a b : P, ∃ x : P, IsSectionalPseudocompl a b x :=
  Iff.rfl

/-- Whenever `b ≤ a` in a poset, if both the sectional pseudocomplement `a ∘ b` and the
pseudocomplement `a^b` in `[b, ⊤]` exist, then `a ∘ b ≤ a^b`. -/
theorem sectionalPseudocompl_le_sectionPseudocompl {P : Type*} [PartialOrder P]
    {a b x : P} {y : Set.Ici b} (hba : b ≤ a) (hx : IsSectionalPseudocompl a b x)
    (hy : IsGreatest {z : Set.Ici b | lowerBounds {(⟨a, hba⟩ : Set.Ici b), z} = {⊥}} y) :
    x ≤ (y : P) := by
  have hbx : b ≤ x := by
    have hb_mem : b ∈ lowerBounds {b} := by simp
    rw [← hx.1] at hb_mem
    exact hb_mem (Set.mem_insert x _)
  have hU : upperBounds {a, b} = Set.Ici a := by
    ext u
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq, Set.mem_Ici]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hba.trans h⟩⟩
  have hL : lowerBounds {(⟨a, hba⟩ : Set.Ici b), ⟨x, hbx⟩} = {⊥} := by
    ext ⟨z, hbz⟩
    refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
    · have hza : z ≤ a := hz (Set.mem_insert _ _)
      have hzx : z ≤ x := hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hz_mem : z ∈ lowerBounds (insert x (upperBounds {a, b})) := by
        rw [hU]
        intro u hu
        rcases Set.mem_insert_iff.mp hu with rfl | huIci
        · exact hzx
        · exact hza.trans huIci
      rw [hx.1] at hz_mem
      have hzb : z ≤ b := hz_mem (Set.mem_singleton b)
      exact Set.mem_singleton_iff.mpr (Subtype.ext (le_antisymm hzb hbz))
    · rw [Set.mem_singleton_iff.mp h]
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact hba
      · rw [Set.mem_singleton_iff.mp hw]
        exact hbx
  exact hy.2 hL

end GlivenkoAndRelative

end PseudocomplementedPosetDefs

section SecPseudocomplPosetDefs

/-- A poset with pseudocomplemented sections is a partial order `P` with top element `⊤`
such that every principal section `[y, ⊤]` is a pseudocomplemented poset under `scompl y`. -/
class SecPseudocomplPoset (P : Type*) [PartialOrder P] [OrderTop P] where
  /-- Sectional pseudocomplement operation on each principal section `[y, ⊤]`. -/
  scompl : (y : P) → Set.Ici y → Set.Ici y
  /-- For every `y` and `x ∈ [y, ⊤]`, `scompl y x` is the greatest element of `[y, ⊤]` with
  `L(x, scompl y x) ∩ [y, ⊤] = {y}`. -/
  isGreatest_scompl : ∀ (y : P) (x : Set.Ici y),
    IsGreatest {z : Set.Ici y | lowerBounds {x, z} = {⊥}} (scompl y x)

namespace SecPseudocomplPoset

/-- Every section `[y, ⊤]` of a `SecPseudocomplPoset` is a `PseudocomplementedPoset`. -/
@[instance_reducible]
def sectionPseudocomplementedPoset {P : Type*} [PartialOrder P] [OrderTop P]
    [SecPseudocomplPoset P] (y : P) :
    PseudocomplementedPoset (Set.Ici y) where
  pcompl := scompl y
  isGreatest_pcompl := isGreatest_scompl y

/-- On a fixed partial order with top element, `Order.SecPseudocomplPoset` is a subsingleton. -/
@[ext]
theorem ext {P : Type*} [PartialOrder P] [OrderTop P] (P₁ P₂ : SecPseudocomplPoset P) :
    P₁ = P₂ := by
  cases P₁; cases P₂
  rename_i sc₁ h₁ sc₂ h₂
  congr
  funext y x
  exact (h₁ y x).unique (h₂ y x)

end SecPseudocomplPoset

/-- Bundled structure packaging a partial order with top element and pseudocomplemented sections
on a carrier type `P` (used for the correspondence with implication algebras). -/
structure SecPseudocomplOrder (P : Type*) where
  /-- Underlying partial order on `P`. -/
  toPartialOrder : PartialOrder P
  /-- Top element `⊤` on `(P, toPartialOrder)`. -/
  toOrderTop : @OrderTop P toPartialOrder.toLE
  /-- Sectional pseudocomplemented poset structure on `(P, toPartialOrder, toOrderTop)`. -/
  toSecPseudocompl : @SecPseudocomplPoset P toPartialOrder toOrderTop

namespace SecPseudocomplOrder

/-- Helper: `OrderTop` is a subsingleton on a fixed `PartialOrder`. -/
private theorem orderTop_subsingleton {P : Type*} [PartialOrder P] (t₁ t₂ : OrderTop P) :
    t₁ = t₂ := by
  cases t₁; cases t₂
  rename_i top₁ h₁ top₂ h₂
  have h : top₁ = top₂ := by
    cases top₁; cases top₂
    congr
    exact le_antisymm (h₂ _) (h₁ _)
  subst h
  rfl

/-- Extensionality for `Order.SecPseudocomplOrder`: two structures on the same carrier `P` with
the same order relation `≤` are equal. -/
@[ext]
theorem ext {P : Type*} {P₁ P₂ : SecPseudocomplOrder P}
    (hle : ∀ x y : P, P₁.toPartialOrder.le x y ↔ P₂.toPartialOrder.le x y) : P₁ = P₂ := by
  have hpo : P₁.toPartialOrder = P₂.toPartialOrder := by
    let _ := P₁.toPartialOrder
    exact PartialOrder.ext hle
  cases P₁; cases P₂
  rename_i po₁ top₁ sc₁ po₂ top₂ sc₂
  dsimp only at hpo
  subst hpo
  have htop : top₁ = top₂ := orderTop_subsingleton top₁ top₂
  subst htop
  congr
  exact @SecPseudocomplPoset.ext P po₁ top₁ sc₁ sc₂

end SecPseudocomplOrder

section SectionAPI

variable {P : Type*} [PartialOrder P] [OrderTop P] [SecPseudocomplPoset P]

/-- The sectional pseudocomplement `x^y` of `x` in `[y, ⊤]`, for `y ≤ x`. -/
def secCompl (x y : P) (hyx : y ≤ x) : P :=
  (SecPseudocomplPoset.scompl y ⟨x, hyx⟩ : P)

/-- Definitional unfolding of `Order.secCompl`. -/
theorem secCompl_def (x y : P) (hyx : y ≤ x) :
    secCompl x y hyx = (SecPseudocomplPoset.scompl y ⟨x, hyx⟩ : P) := rfl

/-- `y ≤ secCompl x y hyx` for every `y ≤ x`. -/
theorem le_secCompl (x y : P) (hyx : y ≤ x) : y ≤ secCompl x y hyx :=
  (SecPseudocomplPoset.scompl y ⟨x, hyx⟩).2

omit [OrderTop P] [SecPseudocomplPoset P] in
/-- Characterization of `L(a, x) ∩ [b, ⊤] = {b}` via the section `Set.Ici b`. -/
theorem lowerBounds_pair_inter_Ici_iff {a b x : P} (hba : b ≤ a) (hbx : b ≤ x) :
    lowerBounds {a, x} ∩ Set.Ici b = {b} ↔
      lowerBounds {(⟨a, hba⟩ : Set.Ici b), ⟨x, hbx⟩} = {⊥} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · ext ⟨z, hbz⟩
    refine ⟨fun hz ↦ ?_, fun hzb ↦ ?_⟩
    · have hza : z ≤ a := hz (Set.mem_insert _ _)
      have hzx : z ≤ x := hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hmem : z ∈ lowerBounds {a, x} ∩ Set.Ici b := by
        refine ⟨?_, hbz⟩
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact hza
        · rw [Set.mem_singleton_iff.mp hw]
          exact hzx
      rw [h] at hmem
      exact Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hmem))
    · rw [Set.mem_singleton_iff.mp hzb]
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact hba
      · rw [Set.mem_singleton_iff.mp hw]
        exact hbx
  · ext z
    refine ⟨fun ⟨hz, hbz⟩ ↦ ?_, fun hzb ↦ ?_⟩
    · have hza : z ≤ a := hz (Set.mem_insert _ _)
      have hzx : z ≤ x := hz (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hmem : (⟨z, hbz⟩ : Set.Ici b) ∈ lowerBounds {(⟨a, hba⟩ : Set.Ici b), ⟨x, hbx⟩} := by
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact hza
        · rw [Set.mem_singleton_iff.mp hw]
          exact hzx
      rw [h] at hmem
      exact Set.mem_singleton_iff.mpr (Subtype.ext_iff.mp (Set.mem_singleton_iff.mp hmem))
    · rw [Set.mem_singleton_iff.mp hzb]
      refine ⟨?_, le_rfl⟩
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact hba
      · rw [Set.mem_singleton_iff.mp hw]
        exact hbx

/-- `a^b = max {x ∈ P | L(a, x) ∩ [b, ⊤] = {b}}` for `b ≤ a`. -/
theorem isGreatest_secCompl (a b : P) (hba : b ≤ a) :
    IsGreatest {x : P | lowerBounds {a, x} ∩ Set.Ici b = {b}} (secCompl a b hba) := by
  have hsc := SecPseudocomplPoset.isGreatest_scompl b ⟨a, hba⟩
  refine ⟨?_, fun x hx ↦ ?_⟩
  · exact (lowerBounds_pair_inter_Ici_iff hba (le_secCompl a b hba)).mpr hsc.1
  · have hbx : b ≤ x := by
      have hb_mem : b ∈ ({b} : Set P) := Set.mem_singleton b
      rw [← hx] at hb_mem
      exact hb_mem.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    exact hsc.2 ((lowerBounds_pair_inter_Ici_iff hba hbx).mp hx)

/-- `L(a, a^b) ∩ [b, ⊤] = {b}` whenever `b ≤ a`. -/
theorem lowerBounds_pair_secCompl_inter_Ici (a b : P) (hba : b ≤ a) :
    lowerBounds {a, secCompl a b hba} ∩ Set.Ici b = {b} :=
  (isGreatest_secCompl a b hba).1

/-- Universal characterization of `x ≤ a^b` for `b ≤ a` and `b ≤ x`. -/
theorem le_secCompl_iff {a b x : P} (hba : b ≤ a) (hbx : b ≤ x) :
    x ≤ secCompl a b hba ↔ lowerBounds {a, x} ∩ Set.Ici b = {b} := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ (isGreatest_secCompl a b hba).2 hx⟩
  rw [lowerBounds_pair_inter_Ici_iff hba hbx]
  exact (@PseudocomplementedPoset.le_pcompl_iff (Set.Ici b) _ _
    (SecPseudocomplPoset.sectionPseudocomplementedPoset b) ⟨a, hba⟩ ⟨x, hbx⟩).mp hx

/-- Uniqueness of `a^b` for `b ≤ a`. -/
theorem secCompl_unique {a b x : P} (hba : b ≤ a)
    (hx : IsGreatest {z : P | lowerBounds {a, z} ∩ Set.Ici b = {b}} x) :
    x = secCompl a b hba :=
  hx.unique (isGreatest_secCompl a b hba)

/-- `b^b = ⊤` in any poset with pseudocomplemented sections. -/
@[simp, grind =]
theorem secCompl_self (b : P) : secCompl b b le_rfl = ⊤ := by
  have h := @PseudocomplementedPoset.pcompl_bot (Set.Ici b) _ _
    (SecPseudocomplPoset.sectionPseudocomplementedPoset b) Set.Ici.orderTop
  exact congrArg Subtype.val h

/-- `⊤^b = b` in any poset with pseudocomplemented sections. -/
@[simp, grind =]
theorem secCompl_top (b : P) : secCompl ⊤ b le_top = b := by
  have h := @PseudocomplementedPoset.pcompl_top (Set.Ici b) _ _
    (SecPseudocomplPoset.sectionPseudocomplementedPoset b) Set.Ici.orderTop
  exact congrArg Subtype.val h

/-- Sectional pseudocomplementation is antitone in the first argument on `[y, ⊤]`. -/
theorem secCompl_anti {y a b : P} (hya : y ≤ a) (hab : a ≤ b) :
    secCompl b y (hya.trans hab) ≤ secCompl a y hya :=
  @PseudocomplementedPoset.pcompl_anti (Set.Ici y) _ _
    (SecPseudocomplPoset.sectionPseudocomplementedPoset y)
    ⟨a, hya⟩ ⟨b, hya.trans hab⟩ hab

/-- `a ≤ (a^y)^y` for `y ≤ a`. -/
theorem le_secCompl_secCompl {y a : P} (hya : y ≤ a) :
    a ≤ secCompl (secCompl a y hya) y (le_secCompl a y hya) :=
  @PseudocomplementedPoset.le_pcompl_pcompl (Set.Ici y) _ _
    (SecPseudocomplPoset.sectionPseudocomplementedPoset y) ⟨a, hya⟩

/-- `((a^y)^y)^y = a^y` for `y ≤ a`. -/
@[simp, grind =]
theorem secCompl_secCompl_secCompl {y a : P} (hya : y ≤ a) :
    secCompl (secCompl (secCompl a y hya) y (le_secCompl a y hya)) y (le_secCompl _ y _) =
      secCompl a y hya :=
  congrArg Subtype.val (@PseudocomplementedPoset.pcompl_pcompl_pcompl (Set.Ici y) _ _
    (SecPseudocomplPoset.sectionPseudocomplementedPoset y) ⟨a, hya⟩)

/-- For `y ∈ P` and `B ⊆ [y, ⊤]`, `setSecCompl y B := {b^y | b ∈ B}`. -/
def setSecCompl (y : P) (B : Set P) : Set P :=
  {w : P | ∃ b ∈ B, ∃ hyb : y ≤ b, secCompl b y hyb = w}

/-- Definitional unfolding of `Order.setSecCompl`. -/
theorem setSecCompl_def (y : P) (B : Set P) :
    setSecCompl y B = {w : P | ∃ b ∈ B, ∃ hyb : y ≤ b, secCompl b y hyb = w} := rfl

@[simp, grind =]
lemma mem_setSecCompl_iff {y w : P} {B : Set P} :
    w ∈ setSecCompl y B ↔ ∃ b ∈ B, ∃ hyb : y ≤ b, secCompl b y hyb = w := Iff.rfl

/-- Unsharp implication `x → y := (Min U(x, y))^y` on a poset with pseudocomplemented sections. -/
def secImp (x y : P) : Set P :=
  setSecCompl y (minElts (upperBounds {x, y}))

/-- Definitional unfolding of `Order.secImp`. -/
theorem secImp_def (x y : P) :
    secImp x y = setSecCompl y (minElts (upperBounds {x, y})) := rfl

@[simp, grind =]
lemma mem_secImp_iff {x y w : P} :
    w ∈ secImp x y ↔
      ∃ b ∈ minElts (upperBounds {x, y}), ∃ hyb : y ≤ b, secCompl b y hyb = w := Iff.rfl

/-- In a finite poset with pseudocomplemented sections, `x → y` is always nonempty. -/
theorem secImp_nonempty [Finite P] (x y : P) : (secImp x y).Nonempty := by
  obtain ⟨b, hb⟩ := minElts_upperBounds_pair_nonempty x y
  have hyb : y ≤ b := (minElts_subset _ hb) (by simp)
  exact ⟨secCompl b y hyb, b, hb, hyb, rfl⟩

/-- Right set-lifting `x → B := ⋃ y ∈ B, (x → y)`. -/
def secImpSetRight (x : P) (B : Set P) : Set P :=
  ⋃ y ∈ B, secImp x y

/-- Left set-lifting `A → y := ⋃ x ∈ A, (x → y)`. -/
def secImpSetLeft (A : Set P) (y : P) : Set P :=
  ⋃ x ∈ A, secImp x y

/-- Definitional unfolding of `Order.secImpSetRight`. -/
theorem secImpSetRight_def (x : P) (B : Set P) :
    secImpSetRight x B = ⋃ y ∈ B, secImp x y := rfl

/-- Definitional unfolding of `Order.secImpSetLeft`. -/
theorem secImpSetLeft_def (A : Set P) (y : P) :
    secImpSetLeft A y = ⋃ x ∈ A, secImp x y := rfl

@[simp, grind =]
lemma mem_secImpSetRight_iff {x w : P} {B : Set P} :
    w ∈ secImpSetRight x B ↔ ∃ y ∈ B, w ∈ secImp x y := by
  simp only [secImpSetRight_def, Set.mem_iUnion, exists_prop]

@[simp, grind =]
lemma mem_secImpSetLeft_iff {y w : P} {A : Set P} :
    w ∈ secImpSetLeft A y ↔ ∃ x ∈ A, w ∈ secImp x y := by
  simp only [secImpSetLeft_def, Set.mem_iUnion, exists_prop]

@[simp, grind =]
lemma secImpSetRight_singleton (x y : P) : secImpSetRight x {y} = secImp x y := by
  ext w; simp

@[simp, grind =]
lemma secImpSetLeft_singleton (x y : P) : secImpSetLeft {x} y = secImp x y := by
  ext w; simp

/-- If `s` is the join `a ∨ b` in `P`, then `a → b = {s^b}`. -/
theorem secImp_eq_of_isLUB {a b s : P} (hs : IsLUB {a, b} s) :
    secImp a b = {secCompl s b (hs.1 (by simp))} := by
  ext w
  simp only [mem_secImp_iff, isLUB_minElts_upperBounds_eq hs, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, h1, _, h2⟩ ↦ h1 ▸ h2.symm, fun h ↦ ⟨s, rfl, hs.1 (by simp), h.symm⟩⟩

/-- If `b ≤ a`, then `a → b = {a^b}`. -/
theorem secImp_eq_of_le {a b : P} (hba : b ≤ a) :
    secImp a b = {secCompl a b hba} :=
  secImp_eq_of_isLUB ⟨fun _ hx ↦ by
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact le_rfl
    · exact (Set.mem_singleton_iff.mp hx).symm ▸ hba, fun _ hc ↦ hc (by simp)⟩

/-- `a ≤ b` if and only if `a → b = {⊤}` (in a finite poset with pseudocomplemented
sections). -/
theorem secImp_eq_singleton_top_iff [Finite P] {a b : P} :
    secImp a b = {⊤} ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · obtain ⟨x, hx⟩ := minElts_upperBounds_pair_nonempty a b
    have hbx : b ≤ x := (minElts_subset _ hx) (by simp)
    have hmem : secCompl x b hbx ∈ secImp a b := ⟨x, hx, hbx, rfl⟩
    rw [h, Set.mem_singleton_iff] at hmem
    have hxb : x = b := by
      have hx_mem : x ∈ lowerBounds {x, secCompl x b hbx} ∩ Set.Ici b := by
        refine ⟨?_, hbx⟩
        intro w hw
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact le_rfl
        · rw [Set.mem_singleton_iff.mp hw, hmem]
          exact le_top
      rw [lowerBounds_pair_secCompl_inter_Ici x b hbx] at hx_mem
      exact Set.mem_singleton_iff.mp hx_mem
    have ha_mem : x ∈ upperBounds {a, b} := minElts_subset _ hx
    rw [hxb] at ha_mem
    exact ha_mem (by simp)
  · rw [secImp_def, minElts_upperBounds_pair_of_le hab]
    ext w
    simp only [mem_setSecCompl_iff, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun ⟨_, h⟩ ↦ by simpa [secCompl_self] using h.symm,
      fun h ↦ ⟨le_rfl, by simpa [secCompl_self] using h.symm⟩⟩

/-- If `s = a ∨ b` exists, then `s → b = a → b`. -/
theorem secImp_sup_eq_of_isLUB {a b s : P} (hs : IsLUB {a, b} s) :
    secImp s b = secImp a b := by
  have hbs : b ≤ s := hs.1 (by simp)
  rw [secImp_eq_of_le hbs, secImp_eq_of_isLUB hs]

/-- `⊤ → a = {a}` for every `a : P`. -/
@[simp, grind =]
theorem secImp_top_left (a : P) : secImp (⊤ : P) a = {a} := by
  rw [secImp_eq_of_le (le_top : a ≤ ⊤), secCompl_top]

/-- Every element of `b → a` lies above `a`. -/
theorem le_mem_secImp (a b : P) : ∀ w ∈ secImp b a, a ≤ w := by
  rintro w ⟨x, _, hax, rfl⟩
  exact le_secCompl x a hax

/-- For all `a, b` in a finite poset with pseudocomplemented sections, `a → (b → a) = {⊤}`. -/
theorem secImpSetRight_secImp [Finite P] (a b : P) :
    secImpSetRight a (secImp b a) = {⊤} := by
  ext w
  simp only [mem_secImpSetRight_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨y, hy, hyw⟩
    have hay : a ≤ y := le_mem_secImp a b y hy
    rw [secImp_eq_singleton_top_iff.mpr hay, Set.mem_singleton_iff] at hyw
    exact hyw
  · obtain ⟨y, hy⟩ := secImp_nonempty b a
    have hay : a ≤ y := le_mem_secImp a b y hy
    refine ⟨y, hy, ?_⟩
    rw [secImp_eq_singleton_top_iff.mpr hay, Set.mem_singleton_iff]
    exact h

/-- If `a ≤ b` and `s = a ∨ c` exists, then `u ≤ v` for all `u ∈ b → c` and `v ∈ a → c`. -/
theorem secImp_anti_left_of_isLUB {a b c s : P} (hab : a ≤ b) (hs : IsLUB {a, c} s) :
    ∀ u ∈ secImp b c, ∀ v ∈ secImp a c, u ≤ v := by
  intro u ⟨x, hx, hcx, hxu⟩ v hv
  rw [secImp_eq_of_isLUB hs, Set.mem_singleton_iff] at hv
  subst hxu hv
  have hx_ub : x ∈ upperBounds {a, c} := by
    have hx' : x ∈ upperBounds {b, c} := minElts_subset _ hx
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact hab.trans (hx' (by simp))
    · exact (Set.mem_singleton_iff.mp hz) ▸ hcx
  exact secCompl_anti (hs.1 (by simp)) (hs.2 hx_ub)

/-- If `s = a ∨ b` exists, then `a ≤ w` for every `w ∈ (a → b) → b`. -/
theorem le_mem_secImp_secImp_of_isLUB {a b s : P} (hs : IsLUB {a, b} s) :
    ∀ w ∈ secImpSetLeft (secImp a b) b, a ≤ w := by
  intro w hw
  rw [secImp_eq_of_isLUB hs, secImpSetLeft_singleton] at hw
  have hsb : b ≤ secCompl s b (hs.1 (by simp)) := le_secCompl s b (hs.1 (by simp))
  rw [secImp_eq_of_le hsb, Set.mem_singleton_iff] at hw
  subst hw
  exact (hs.1 (by simp)).trans (le_secCompl_secCompl (hs.1 (by simp)))

/-- If `s = a ∨ b` exists, then `((a → b) → b) → b = a → b`. -/
theorem secImp_involution_of_isLUB {a b s : P} (hs : IsLUB {a, b} s) :
    secImp a b = secImpSetLeft (secImpSetLeft (secImp a b) b) b := by
  have hbs : b ≤ s := hs.1 (by simp)
  have h1 : b ≤ secCompl s b hbs := le_secCompl s b hbs
  have h2 : b ≤ secCompl (secCompl s b hbs) b h1 := le_secCompl _ b h1
  rw [secImp_eq_of_isLUB hs, secImpSetLeft_singleton, secImp_eq_of_le h1,
    secImpSetLeft_singleton, secImp_eq_of_le h2, secCompl_secCompl_secCompl hbs]

/-- When `P` also has bottom element `⊥`, `P` is a `PseudocomplementedPoset` via
`x ↦ x^⊥`. -/
@[instance_reducible]
def toPseudocomplementedPoset [OrderBot P] : PseudocomplementedPoset P where
  pcompl x := secCompl x ⊥ bot_le
  isGreatest_pcompl x := by
    have h := isGreatest_secCompl x (⊥ : P) bot_le
    simpa only [Set.Ici_bot, Set.inter_univ] using h

/-- For `x : P` in a bounded poset with pseudocomplemented sections, `x → ⊥ = {x^⊥}`. -/
theorem secImp_bot [OrderBot P] (x : P) : secImp x (⊥ : P) = {secCompl x ⊥ bot_le} :=
  secImp_eq_of_le bot_le

/-- Contraposition law for `¬ x := x^⊥`: if `x → y = {⊤}`, then `¬ y → ¬ x = {⊤}`. -/
theorem secImp_contraposition [OrderBot P] [Finite P] {x y : P} (hxy : secImp x y = {⊤}) :
    secImp (secCompl y ⊥ bot_le) (secCompl x ⊥ bot_le) = {⊤} := by
  rw [secImp_eq_singleton_top_iff] at hxy ⊢
  exact secCompl_anti bot_le hxy

end SectionAPI

end SecPseudocomplPosetDefs

end Order

end Papers.arxiv_2108_09548
