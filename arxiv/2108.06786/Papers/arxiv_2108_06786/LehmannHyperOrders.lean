module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Danilov, Gleb A. Koshevoy,
   "Stable sets of contracts in two-sided markets", arXiv:2108.06786,
   https://arxiv.org/abs/2108.06786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Disjoint
public import Papers.arxiv_2108_06786.PlottFunctions
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.BooleanAlgebra.Set

/-!
# Lehmann Hyper-Orders and the Plott Choice Bijection

This module formalizes Lehmann hyper-orders on subsets of a contract set `C` and establishes
their canonical bijection with Plott choice functions under standard Lean axioms, following the
Appendix of Vladimir I. Danilov and Gleb A. Koshevoy, *"Stable sets of contracts in two-sided
markets"*, `arXiv:2108.06786v1`.

## Main declarations

* `Papers.arxiv_2108_06786.ChoiceFunction.lehmannLT`: the strict Lehmann hyper-relation
  $A \prec_G B$ associated with a choice function $G$, defined by $G(B) \neq \emptyset$ and
  $G(A \cup B) \cap A = \emptyset$.
* `Papers.arxiv_2108_06786.IsEssential`, `Papers.arxiv_2108_06786.IsInsignificant`: essential
  ($\emptyset \prec B$) and insignificant ($\neg (\emptyset \prec B)$) subsets with respect to a
  hyper-relation, together with recovery of $G(B)$ from $\prec_G$
  (`ChoiceFunction.apply_eq_empty_of_isInsignificant`,
  `ChoiceFunction.IsPlott.apply_eq_diff_of_isEssential`,
  `ChoiceFunction.IsPlott.apply_eq_ite_lehmannLT`, and
  `ChoiceFunction.IsPlott.eq_of_lehmannLT_eq`).
* `Papers.arxiv_2108_06786.IsLehmannHyperOrder`, `Papers.arxiv_2108_06786.LehmannHyperOrder`:
  axiomatic characterization of Lehmann hyper-orders (irreflexivity, left weakening, nonempty
  union stability, right strengthening, cancellation, and domination), verification that $\prec_G$
  is a Lehmann hyper-order for every Plott function $G$
  (`ChoiceFunction.IsPlott.isLehmannHyperOrder_lehmannLT`), transitivity
  (`IsLehmannHyperOrder.trans`), and stability of insignificant sets under arbitrary unions
  (`IsLehmannHyperOrder.isInsignificant_sUnion`, `IsLehmannHyperOrder.isInsignificant_iUnion`).
* `Papers.arxiv_2108_06786.lehmannNegligible`, `Papers.arxiv_2108_06786.lehmannLower`,
  `Papers.arxiv_2108_06786.choiceOfLehmann`: the set $D$ of negligible elements, the lower
  operator $L(A) = D \cup \{c \in C \mid \{c\} \prec A\}$, their identification with
  $\mathrm{Nil}(G)$ and $G^*(A) \setminus G(A)$
  (`ChoiceFunction.IsPlott.lehmannNegligible_lehmannLT`,
  `ChoiceFunction.IsPlott.lehmannLower_lehmannLT`), monotonicity under $A \subseteq L(A) \cup B$
  (`IsLehmannHyperOrder.lehmannLower_subset_of_subset_union`), and the induced Plott choice
  function $T_\prec(A) = A \setminus L(A)$ (`IsLehmannHyperOrder.isPlott_choiceOfLehmann`).
* `Papers.arxiv_2108_06786.plottEquivLehmannHyperOrder`: the mutual-inverse equivalence between
  Plott choice functions on `C` and Lehmann hyper-orders on `Set C`
  (`ChoiceFunction.IsPlott.choiceOfLehmann_lehmannLT`,
  `IsLehmannHyperOrder.lehmannLT_choiceOfLehmann`, `nonempty_lehmannHyperOrder`).

## Source correspondence

* Appendix, strict hyper-order $\prec_G$, essential/insignificant sets, and recovery of $G(B)$
  (`main.tex` lines 563–583): `ChoiceFunction.lehmannLT`, `ChoiceFunction.lehmannLT_imp_blairLE`,
  `ChoiceFunction.IsPlott.apply_union_eq_of_lehmannLT`,
  `ChoiceFunction.IsPlott.lehmannLT_iff_subset_closureSet_diff`, `IsEssential`, `IsInsignificant`,
  `ChoiceFunction.apply_eq_empty_of_isInsignificant`,
  `ChoiceFunction.IsPlott.apply_eq_diff_of_isEssential`,
  `ChoiceFunction.IsPlott.apply_eq_ite_lehmannLT`, `ChoiceFunction.IsPlott.eq_of_lehmannLT_eq`.
* Appendix, Proposition A1 and Definition of Lehmann hyper-order L0–L5 (`main.tex` lines 585–612):
  `IsLehmannHyperOrder`, `IsLehmannHyperOrder.iUnion_lt`, `IsLehmannHyperOrder.union_lt`,
  `ChoiceFunction.IsPlott.isLehmannHyperOrder_lehmannLT`.
* Appendix, qualitative-measure Remark and Lemma A1 (`main.tex` lines 613–620):
  `IsLehmannHyperOrder.trans`, `IsLehmannHyperOrder.isStrictOrder`,
  `IsLehmannHyperOrder.isInsignificant_sUnion`, `IsLehmannHyperOrder.isInsignificant_iUnion`.
* Appendix, negligible elements $D$, operator $L(A)$, and Lemma A2 (`main.tex` lines 621–634):
  `lehmannNegligible`, `lehmannLower`, `IsLehmannHyperOrder.isInsignificant_lehmannNegligible`,
  `IsLehmannHyperOrder.isInsignificant_iff_subset_lehmannNegligible`,
  `IsLehmannHyperOrder.lehmannLower_eq_of_isInsignificant`,
  `IsLehmannHyperOrder.lehmannLower_lt_of_isEssential`,
  `IsLehmannHyperOrder.lt_iff_subset_lehmannLower_of_isEssential`,
  `IsLehmannHyperOrder.lehmannLower_mono`,
  `IsLehmannHyperOrder.lehmannLower_subset_of_subset_union`.
* Appendix, choice function $T_\prec$, Proposition A3, and bijection (`main.tex` lines 635–658):
  `choiceOfLehmann`, `IsLehmannHyperOrder.isPlott_choiceOfLehmann`,
  `ChoiceFunction.IsPlott.choiceOfLehmann_lehmannLT`,
  `IsLehmannHyperOrder.lehmannLT_choiceOfLehmann`, `LehmannHyperOrder`,
  `plottEquivLehmannHyperOrder`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06786

/-! ### Essential and Insignificant Sets -/

section EssentialAndInsignificant

variable {C : Type*}

/-- A subset `B` is essential with respect to a hyper-relation `r` if `r ∅ B` holds. -/
def IsEssential (r : Set C → Set C → Prop) (B : Set C) : Prop := r ∅ B

/-- Unfolding lemma for `IsEssential`. -/
theorem isEssential_def {r : Set C → Set C → Prop} {B : Set C} :
    IsEssential r B ↔ r ∅ B := by rfl

/-- A subset `B` is insignificant (negligible) with respect to `r` if `¬ r ∅ B`. -/
def IsInsignificant (r : Set C → Set C → Prop) (B : Set C) : Prop := ¬ r ∅ B

/-- Unfolding lemma for `IsInsignificant`. -/
theorem isInsignificant_def {r : Set C → Set C → Prop} {B : Set C} :
    IsInsignificant r B ↔ ¬ r ∅ B := by rfl

/-- A subset is insignificant with respect to `r` if and only if it is not essential. -/
theorem isInsignificant_iff_not_isEssential {r : Set C → Set C → Prop} {B : Set C} :
    IsInsignificant r B ↔ ¬ IsEssential r B := by rfl

/-- A subset is essential with respect to `r` if and only if it is not insignificant. -/
theorem isEssential_iff_not_isInsignificant {r : Set C → Set C → Prop} {B : Set C} :
    IsEssential r B ↔ ¬ IsInsignificant r B :=
  not_not.symm

end EssentialAndInsignificant

/-! ### Strict Hyper-Order $\prec_G$ and Recovery of a Plott Function -/

namespace ChoiceFunction

section LehmannLT

variable {C : Type*}

/-- The strict Lehmann hyper-relation `A ≺_G B` associated with a choice function `G`, holding
when `G B` is nonempty and `G (A ∪ B)` is disjoint from `A`. -/
def lehmannLT (G : ChoiceFunction C) (A B : Set C) : Prop :=
  (G B).Nonempty ∧ Disjoint (G (A ∪ B)) A

/-- Unfolding lemma for `ChoiceFunction.lehmannLT`. -/
theorem lehmannLT_def {G : ChoiceFunction C} {A B : Set C} :
    G.lehmannLT A B ↔ (G B).Nonempty ∧ Disjoint (G (A ∪ B)) A := by rfl

/-- The strict Lehmann hyper-relation `G.lehmannLT A B` implies the Blair hyper-relation
`G.blairLE A B`. -/
theorem lehmannLT_imp_blairLE {G : ChoiceFunction C} {A B : Set C} (h : G.lehmannLT A B) :
    G.blairLE A B :=
  blairLE_def.mpr fun _ hx ↦
    (G.apply_subset (A ∪ B) hx).resolve_left (Set.disjoint_left.mp h.2 hx)

/-- For a Plott function `G`, `G.lehmannLT A B` implies `G (A ∪ B) = G B`. -/
theorem IsPlott.apply_union_eq_of_lehmannLT {G : ChoiceFunction C} (hG : G.IsPlott)
    {A B : Set C} (h : G.lehmannLT A B) : G (A ∪ B) = G B :=
  hG.blairLE_iff_apply_union_eq.mp (G.lehmannLT_imp_blairLE h)

/-- Closure characterization of `G.lehmannLT A B` for a Plott function `G`: `G B` is nonempty
and `A` lies in `G.closureSet B \ G B`. -/
theorem IsPlott.lehmannLT_iff_subset_closureSet_diff {G : ChoiceFunction C} (hG : G.IsPlott)
    {A B : Set C} : G.lehmannLT A B ↔ (G B).Nonempty ∧ A ⊆ G.closureSet B \ G B := by
  constructor
  · intro h
    have hcl : A ⊆ G.closureSet B :=
      hG.blairLE_iff_subset_closureSet.mp (G.lehmannLT_imp_blairLE h)
    have heq : G (A ∪ B) = G B := hG.apply_union_eq_of_lehmannLT h
    exact ⟨h.1, fun a ha ↦ ⟨hcl ha, fun haGB ↦ Set.disjoint_left.mp h.2 (heq ▸ haGB) ha⟩⟩
  · rintro ⟨hB, hA⟩
    have hcl : A ⊆ G.closureSet B := fun a ha ↦ (hA ha).1
    have heq : G (A ∪ B) = G B :=
      hG.blairLE_iff_apply_union_eq.mp (hG.blairLE_iff_subset_closureSet.mpr hcl)
    refine ⟨hB, Set.disjoint_left.mpr fun a haG haA ↦ ?_⟩
    exact (hA haA).2 (heq ▸ haG)

/-- A subset `B` is essential for `G.lehmannLT` if and only if `G B` is nonempty. -/
@[simp]
theorem isEssential_lehmannLT_iff {G : ChoiceFunction C} {B : Set C} :
    IsEssential G.lehmannLT B ↔ (G B).Nonempty := by
  simp [IsEssential, lehmannLT]

/-- A subset `B` is insignificant for `G.lehmannLT` if and only if `G B = ∅`. -/
@[simp]
theorem isInsignificant_lehmannLT_iff {G : ChoiceFunction C} {B : Set C} :
    IsInsignificant G.lehmannLT B ↔ G B = ∅ := by
  simp [IsInsignificant, lehmannLT, Set.not_nonempty_iff_eq_empty]

/-- If `B` is insignificant with respect to `G.lehmannLT`, then `G B = ∅`. -/
theorem apply_eq_empty_of_isInsignificant {G : ChoiceFunction C} {B : Set C}
    (hB : IsInsignificant G.lehmannLT B) : G B = ∅ :=
  isInsignificant_lehmannLT_iff.mp hB

/-- If `B` is essential with respect to `G.lehmannLT` for a Plott function `G`, then `G B` is
recovered by removing from `B` all elements `a ∈ B` with `G.lehmannLT {a} B`. -/
theorem IsPlott.apply_eq_diff_of_isEssential {G : ChoiceFunction C} (hG : G.IsPlott) {B : Set C}
    (hB : IsEssential G.lehmannLT B) : G B = B \ {a ∈ B | G.lehmannLT {a} B} := by
  have hne : (G B).Nonempty := isEssential_lehmannLT_iff.mp hB
  ext x
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, hG.lehmannLT_iff_subset_closureSet_diff, hne,
    true_and, Set.singleton_subset_iff]
  refine ⟨fun hx ↦ ⟨G.apply_subset B hx, fun ⟨_, _, hxnot⟩ ↦ hxnot hx⟩, fun ⟨hxB, hnot⟩ ↦ ?_⟩
  by_contra hxGB
  exact hnot ⟨hxB, G.subset_closureSet B hxB, hxGB⟩

/-- Unconditional recovery formula expressing a Plott function `G` on any subset `B` strictly in
terms of its Lehmann hyper-order `G.lehmannLT`. -/
theorem IsPlott.apply_eq_ite_lehmannLT {G : ChoiceFunction C} (hG : G.IsPlott) (B : Set C)
    [Decidable (IsEssential G.lehmannLT B)] :
    G B = if IsEssential G.lehmannLT B then B \ {a ∈ B | G.lehmannLT {a} B} else ∅ := by
  split_ifs with hB
  · exact hG.apply_eq_diff_of_isEssential hB
  · exact G.apply_eq_empty_of_isInsignificant hB

/-- Two Plott functions with the same Lehmann hyper-order are equal. -/
theorem IsPlott.eq_of_lehmannLT_eq {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (h : F.lehmannLT = G.lehmannLT) : F = G := by
  classical
  ext B x
  rw [hF.apply_eq_ite_lehmannLT B, hG.apply_eq_ite_lehmannLT B]
  simp [h]

end LehmannLT

end ChoiceFunction

/-! ### Axioms and Properties of Lehmann Hyper-Orders -/

section LehmannHyperOrderAxioms

/-- A binary relation `r` on subsets of `C` is a Lehmann hyper-order if it satisfies
irreflexivity, left weakening, stability under nonempty set unions, right strengthening,
cancellation, and domination of insignificant sets by essential sets. -/
structure IsLehmannHyperOrder {C : Type*} (r : Set C → Set C → Prop) : Prop where
  /-- Irreflexivity: no subset strictly precedes itself. -/
  irrefl : ∀ A : Set C, ¬ r A A
  /-- Left weakening: subsets of a strictly smaller set remain strictly smaller. -/
  left_weakening : ∀ ⦃A' A B : Set C⦄, A' ⊆ A → r A B → r A' B
  /-- Union: nonempty unions of strictly smaller sets remain strictly smaller. -/
  sUnion_lt : ∀ ⦃S : Set (Set C)⦄ ⦃B : Set C⦄, S.Nonempty → (∀ A ∈ S, r A B) → r (⋃₀ S) B
  /-- Right strengthening: supersets of a strictly larger set remain strictly larger. -/
  right_strengthening : ∀ ⦃A B B' : Set C⦄, r A B → B ⊆ B' → r A B'
  /-- Cancellation: `r A (A ∪ B)` implies `r A B`. -/
  cancel : ∀ ⦃A B : Set C⦄, r A (A ∪ B) → r A B
  /-- Domination: every essential set strictly dominates every insignificant set. -/
  domination : ∀ ⦃A B : Set C⦄, IsEssential r A → IsInsignificant r B → r B A

/-- Indexed union stability for a Lehmann hyper-order over any nonempty index sort `ι`. -/
theorem IsLehmannHyperOrder.iUnion_lt {C : Type*} {ι : Sort*} [Nonempty ι]
    {r : Set C → Set C → Prop} (hr : IsLehmannHyperOrder r) {A : ι → Set C} {B : Set C}
    (h : ∀ i, r (A i) B) : r (⋃ i, A i) B := by
  rw [← Set.sUnion_range]
  exact hr.sUnion_lt (Set.range_nonempty A) (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Binary union stability for a Lehmann hyper-order: `r A₁ B` and `r A₂ B` imply
`r (A₁ ∪ A₂) B`. -/
theorem IsLehmannHyperOrder.union_lt {C : Type*} {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A₁ A₂ B : Set C} (h₁ : r A₁ B) (h₂ : r A₂ B) :
    r (A₁ ∪ A₂) B := by
  have hpair : ⋃₀ ({A₁, A₂} : Set (Set C)) = A₁ ∪ A₂ := by simp
  rw [← hpair]
  exact hr.sUnion_lt ⟨A₁, by simp⟩ (by rintro _ (rfl | rfl) <;> assumption)

/-- The empty set is insignificant under any Lehmann hyper-order. -/
theorem IsLehmannHyperOrder.isInsignificant_empty {C : Type*} {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) : IsInsignificant r ∅ :=
  hr.irrefl ∅

/-- Any set strictly dominating another under a Lehmann hyper-order is essential. -/
theorem IsLehmannHyperOrder.isEssential_of_lt {C : Type*} {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A B : Set C} (h : r A B) : IsEssential r B :=
  hr.left_weakening (Set.empty_subset A) h

/-- An insignificant set cannot strictly dominate any subset under a Lehmann hyper-order. -/
theorem IsLehmannHyperOrder.not_lt_of_isInsignificant {C : Type*} {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A B : Set C} (hB : IsInsignificant r B) : ¬ r A B :=
  fun h ↦ hB (hr.isEssential_of_lt h)

/-- Supersets of essential sets are essential under a Lehmann hyper-order. -/
theorem IsLehmannHyperOrder.isEssential_mono {C : Type*} {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A B : Set C} (hA : IsEssential r A) (hAB : A ⊆ B) :
    IsEssential r B :=
  hr.right_strengthening hA hAB

/-- Subsets of insignificant sets are insignificant under a Lehmann hyper-order. -/
theorem IsLehmannHyperOrder.isInsignificant_anti {C : Type*} {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A B : Set C} (hAB : A ⊆ B) (hB : IsInsignificant r B) :
    IsInsignificant r A :=
  fun hA ↦ hB (hr.isEssential_mono hA hAB)

/-- For every Plott choice function `G`, the hyper-relation `G.lehmannLT` is a Lehmann
hyper-order. -/
theorem ChoiceFunction.IsPlott.isLehmannHyperOrder_lehmannLT {C : Type*} {G : ChoiceFunction C}
    (hG : G.IsPlott) : IsLehmannHyperOrder G.lehmannLT where
  irrefl A h := by
    obtain ⟨x, hx⟩ := h.1
    have hdisj : Disjoint (G (A ∪ A)) A := h.2
    rw [Set.union_self] at hdisj
    exact Set.disjoint_left.mp hdisj hx (G.apply_subset A hx)
  left_weakening A' A B hA' h := by
    rw [hG.lehmannLT_iff_subset_closureSet_diff] at h ⊢
    exact ⟨h.1, hA'.trans h.2⟩
  sUnion_lt S B hS h := by
    obtain ⟨A₀, hA₀⟩ := hS
    rw [hG.lehmannLT_iff_subset_closureSet_diff]
    exact ⟨(h A₀ hA₀).1, Set.sUnion_subset fun A hA ↦
      (hG.lehmannLT_iff_subset_closureSet_diff.mp (h A hA)).2⟩
  right_strengthening A B B' h hBB' := by
    refine ⟨?_, Set.disjoint_left.mpr fun x hxG hxA ↦ ?_⟩
    · by_contra hnot
      rw [Set.not_nonempty_iff_eq_empty] at hnot
      have hGB : G B = ∅ :=
        (ChoiceFunction.isOutcast_def.mp hG.isOutcast (hnot ▸ Set.empty_subset B) hBB').trans hnot
      exact Set.not_nonempty_empty (hGB ▸ h.1)
    · have hxAB : x ∈ G (A ∪ B) :=
        ChoiceFunction.isHereditary_def.mp hG.isHereditary
          (Set.union_subset_union_right A hBB') ⟨hxG, Or.inl hxA⟩
      exact Set.disjoint_left.mp h.2 hxAB hxA
  cancel A B h := by
    have hunion : A ∪ (A ∪ B) = A ∪ B := by rw [← Set.union_assoc, Set.union_self]
    have hdisj : Disjoint (G (A ∪ B)) A := hunion ▸ h.2
    have hsub : G (A ∪ B) ⊆ B := fun x hx ↦
      (G.apply_subset (A ∪ B) hx).resolve_left (Set.disjoint_left.mp hdisj hx)
    have heq : G B = G (A ∪ B) :=
      ChoiceFunction.isOutcast_def.mp hG.isOutcast hsub Set.subset_union_right
    exact ⟨heq.symm ▸ h.1, hdisj⟩
  domination A B hA hB := by
    have hGA : (G A).Nonempty := ChoiceFunction.isEssential_lehmannLT_iff.mp hA
    have hGB : G B = ∅ := ChoiceFunction.isInsignificant_lehmannLT_iff.mp hB
    refine ⟨hGA, Set.disjoint_left.mpr fun b hbG hbB ↦ ?_⟩
    have hbGB : b ∈ G B :=
      ChoiceFunction.isHereditary_def.mp hG.isHereditary Set.subset_union_left ⟨hbG, hbB⟩
    exact Set.notMem_empty b (hGB ▸ hbGB)

/-- Every Lehmann hyper-order is transitive. -/
theorem IsLehmannHyperOrder.trans {C : Type*} {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A B E : Set C} (hAB : r A B) (hBE : r B E) : r A E := by
  have h1 : r A (B ∪ E) := hr.right_strengthening hAB Set.subset_union_left
  have h2 : r B (B ∪ E) := hr.right_strengthening hBE Set.subset_union_right
  have h3 : r (A ∪ B) (B ∪ E) := hr.union_lt h1 h2
  have h4 : r (A ∪ B) ((A ∪ B) ∪ E) :=
    hr.right_strengthening h3 (by rw [Set.union_assoc]; exact Set.subset_union_right)
  exact hr.left_weakening Set.subset_union_left (hr.cancel h4)

/-- Every Lehmann hyper-order is a strict partial order (`IsStrictOrder`) on `Set C`. -/
theorem IsLehmannHyperOrder.isStrictOrder {C : Type*} {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) : IsStrictOrder (Set C) r where
  irrefl := hr.irrefl
  trans _ _ _ := hr.trans

/-- Arbitrary set unions of insignificant sets remain insignificant under a Lehmann hyper-order
(showing that every Lehmann hyper-order is a qualitative measure in Lehmann's sense). -/
theorem IsLehmannHyperOrder.isInsignificant_sUnion {C : Type*} {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {S : Set (Set C)} (h : ∀ A ∈ S, IsInsignificant r A) :
    IsInsignificant r (⋃₀ S) := by
  rw [isInsignificant_iff_not_isEssential]
  intro hEss
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [IsEssential, Set.sUnion_empty] at hEss
    exact hr.irrefl ∅ hEss
  · exact hr.irrefl (⋃₀ S) (hr.sUnion_lt hS fun A hA ↦ hr.domination hEss (h A hA))

/-- Arbitrary indexed unions of insignificant sets remain insignificant under a Lehmann
hyper-order. -/
theorem IsLehmannHyperOrder.isInsignificant_iUnion {C : Type*} {ι : Sort*}
    {r : Set C → Set C → Prop} (hr : IsLehmannHyperOrder r) {A : ι → Set C}
    (h : ∀ i, IsInsignificant r (A i)) : IsInsignificant r (⋃ i, A i) := by
  rw [← Set.sUnion_range]
  exact hr.isInsignificant_sUnion (by rintro _ ⟨i, rfl⟩; exact h i)

end LehmannHyperOrderAxioms

/-! ### Negligible Elements, Lower Operator $L$, Choice Function $T_\prec$, and Bijection -/

section Bijection

variable {C : Type*}

/-- The set `D` of negligible elements of `C` with respect to `r`, consisting of all `c : C`
whose singleton `{c}` is insignificant. -/
def lehmannNegligible (r : Set C → Set C → Prop) : Set C :=
  {c : C | IsInsignificant r {c}}

/-- Unfolding lemma for `lehmannNegligible`. -/
theorem lehmannNegligible_def {r : Set C → Set C → Prop} :
    lehmannNegligible r = {c : C | IsInsignificant r {c}} := by rfl

/-- Membership characterization for `lehmannNegligible r`. -/
@[simp]
theorem mem_lehmannNegligible_iff {r : Set C → Set C → Prop} {c : C} :
    c ∈ lehmannNegligible r ↔ IsInsignificant r {c} := by rfl

/-- The lower operator `L(A) = D ∪ {c ∈ C | r {c} A}` associated with a hyper-relation `r`. -/
def lehmannLower (r : Set C → Set C → Prop) (A : Set C) : Set C :=
  lehmannNegligible r ∪ {c : C | r {c} A}

/-- Unfolding lemma for `lehmannLower`. -/
theorem lehmannLower_def {r : Set C → Set C → Prop} {A : Set C} :
    lehmannLower r A = lehmannNegligible r ∪ {c : C | r {c} A} := by rfl

/-- Membership characterization for `lehmannLower r A`. -/
@[simp]
theorem mem_lehmannLower_iff {r : Set C → Set C → Prop} {A : Set C} {c : C} :
    c ∈ lehmannLower r A ↔ IsInsignificant r {c} ∨ r {c} A := by rfl

/-- Under a Lehmann hyper-order `r`, the set `lehmannNegligible r` of negligible elements is
itself insignificant. -/
theorem IsLehmannHyperOrder.isInsignificant_lehmannNegligible {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) : IsInsignificant r (lehmannNegligible r) := by
  have heq : lehmannNegligible r = ⋃ c : lehmannNegligible r, ({c.1} : Set C) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, hc, hxc⟩ ↦ hxc ▸ hc⟩
  rw [heq]
  exact hr.isInsignificant_iUnion fun c ↦ c.2

/-- Under a Lehmann hyper-order `r`, a subset `A` is insignificant if and only if it is
contained in `lehmannNegligible r`. -/
theorem IsLehmannHyperOrder.isInsignificant_iff_subset_lehmannNegligible
    {r : Set C → Set C → Prop} (hr : IsLehmannHyperOrder r) {A : Set C} :
    IsInsignificant r A ↔ A ⊆ lehmannNegligible r :=
  ⟨fun hA _ hc ↦ hr.isInsignificant_anti (Set.singleton_subset_iff.mpr hc) hA,
    fun hsub ↦ hr.isInsignificant_anti hsub hr.isInsignificant_lehmannNegligible⟩

/-- For an insignificant set `A`, `lehmannLower r A` coincides with `lehmannNegligible r`. -/
theorem IsLehmannHyperOrder.lehmannLower_eq_of_isInsignificant {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A : Set C} (hA : IsInsignificant r A) :
    lehmannLower r A = lehmannNegligible r := by
  ext c
  simp only [mem_lehmannLower_iff, mem_lehmannNegligible_iff, or_iff_left_iff_imp]
  exact fun hc ↦ (hr.not_lt_of_isInsignificant hA hc).elim

/-- For an essential set `A`, `lehmannLower r A` equals `{c : C | r {c} A}`. -/
theorem IsLehmannHyperOrder.lehmannLower_eq_of_isEssential {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A : Set C} (hA : IsEssential r A) :
    lehmannLower r A = {c : C | r {c} A} := by
  ext c
  simp only [mem_lehmannLower_iff, Set.mem_ofPred_eq, or_iff_right_iff_imp]
  exact fun hc ↦ hr.domination hA hc

/-- For an essential set `A`, `lehmannLower r A` strictly precedes `A` under `r`. -/
theorem IsLehmannHyperOrder.lehmannLower_lt_of_isEssential {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A : Set C} (hA : IsEssential r A) :
    r (lehmannLower r A) A := by
  rcases (lehmannLower r A).eq_empty_or_nonempty with hempty | hne
  · exact hempty.symm ▸ hA
  · have : Nonempty (lehmannLower r A) := hne.to_subtype
    have heq : lehmannLower r A = ⋃ c : lehmannLower r A, ({c.1} : Set C) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Subtype.exists]
      exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨_, hc, hxc⟩ ↦ hxc ▸ hc⟩
    have hlt : ∀ c : lehmannLower r A, r {c.1} A := fun c ↦
      (mem_lehmannLower_iff.mp c.2).elim (hr.domination hA) id
    rw [heq]
    exact hr.iUnion_lt hlt

/-- Largest-subset characterization of `lehmannLower r A`: for an essential set `A`, `r X A`
holds if and only if `X ⊆ lehmannLower r A`. -/
theorem IsLehmannHyperOrder.lt_iff_subset_lehmannLower_of_isEssential
    {r : Set C → Set C → Prop} (hr : IsLehmannHyperOrder r) {A X : Set C}
    (hA : IsEssential r A) : r X A ↔ X ⊆ lehmannLower r A :=
  ⟨fun hX _ hx ↦ mem_lehmannLower_iff.mpr
      (Or.inr (hr.left_weakening (Set.singleton_subset_iff.mpr hx) hX)),
    fun hsub ↦ hr.left_weakening hsub (hr.lehmannLower_lt_of_isEssential hA)⟩

/-- Monotonicity of `lehmannLower r`: if `A ⊆ B`, then `lehmannLower r A ⊆ lehmannLower r B`. -/
theorem IsLehmannHyperOrder.lehmannLower_mono {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A B : Set C} (hAB : A ⊆ B) :
    lehmannLower r A ⊆ lehmannLower r B := by
  intro c hc
  rcases mem_lehmannLower_iff.mp hc with hcD | hcA
  · exact mem_lehmannLower_iff.mpr (Or.inl hcD)
  · exact mem_lehmannLower_iff.mpr (Or.inr (hr.right_strengthening hcA hAB))

/-- If `A ⊆ lehmannLower r A ∪ B`, then `lehmannLower r A ⊆ lehmannLower r B`. -/
theorem IsLehmannHyperOrder.lehmannLower_subset_of_subset_union {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) {A B : Set C} (h : A ⊆ lehmannLower r A ∪ B) :
    lehmannLower r A ⊆ lehmannLower r B := by
  by_cases hA : IsEssential r A
  · have hLA : r (lehmannLower r A) A := hr.lehmannLower_lt_of_isEssential hA
    have h1 : r (lehmannLower r A) (lehmannLower r A ∪ B) := hr.right_strengthening hLA h
    have h2 : r (lehmannLower r A) B := hr.cancel h1
    exact (hr.lt_iff_subset_lehmannLower_of_isEssential (hr.isEssential_of_lt h2)).mp h2
  · rw [hr.lehmannLower_eq_of_isInsignificant hA]
    exact Set.subset_union_left

/-- The choice function `T_≺` associated with a hyper-relation `r`, selecting
`A \ lehmannLower r A` from each available subset `A`. -/
def choiceOfLehmann (r : Set C → Set C → Prop) : ChoiceFunction C where
  toFun A := A \ lehmannLower r A
  apply_subset' _ := Set.sdiff_subset

/-- Evaluation of `choiceOfLehmann r` on a subset `A`. -/
@[simp]
theorem choiceOfLehmann_apply (r : Set C → Set C → Prop) (A : Set C) :
    choiceOfLehmann r A = A \ lehmannLower r A := by rfl

/-- Under a Lehmann hyper-order `r`, `choiceOfLehmann r A` is empty if and only if `A` is
insignificant. -/
theorem IsLehmannHyperOrder.choiceOfLehmann_eq_empty_iff_isInsignificant
    {r : Set C → Set C → Prop} (hr : IsLehmannHyperOrder r) {A : Set C} :
    choiceOfLehmann r A = ∅ ↔ IsInsignificant r A := by
  rw [choiceOfLehmann_apply, Set.sdiff_eq_empty]
  refine ⟨fun hsub ↦ ?_, fun hA ↦
    (hr.isInsignificant_iff_subset_lehmannNegligible.mp hA).trans Set.subset_union_left⟩
  rw [isInsignificant_iff_not_isEssential]
  intro hA
  exact hr.irrefl A (hr.left_weakening hsub (hr.lehmannLower_lt_of_isEssential hA))

/-- Under a Lehmann hyper-order `r`, `choiceOfLehmann r A` is nonempty if and only if `A` is
essential. -/
theorem IsLehmannHyperOrder.choiceOfLehmann_nonempty_iff_isEssential
    {r : Set C → Set C → Prop} (hr : IsLehmannHyperOrder r) {A : Set C} :
    (choiceOfLehmann r A).Nonempty ↔ IsEssential r A := by
  rw [Set.nonempty_iff_ne_empty, Ne, hr.choiceOfLehmann_eq_empty_iff_isInsignificant,
    isEssential_iff_not_isInsignificant]

/-- For any Lehmann hyper-order `r`, the induced choice function `choiceOfLehmann r` is a Plott
function. -/
theorem IsLehmannHyperOrder.isPlott_choiceOfLehmann {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) : (choiceOfLehmann r).IsPlott := by
  refine ChoiceFunction.isPlott_iff_isHereditary_and_isOutcast.mpr
    ⟨ChoiceFunction.isHereditary_def.mpr
      fun A B hAB a ⟨haTB, haA⟩ ↦ ⟨haA, fun haLA ↦ haTB.2 (hr.lehmannLower_mono hAB haLA)⟩,
      ChoiceFunction.isOutcast_def.mpr fun A B hTA hBA ↦ ?_⟩
  have hsubA : A ⊆ lehmannLower r A ∪ B := fun x hxA ↦ by
    by_cases hxL : x ∈ lehmannLower r A
    · exact Or.inl hxL
    · exact Or.inr (hTA ⟨hxA, hxL⟩)
  have hL : lehmannLower r B = lehmannLower r A :=
    (hr.lehmannLower_mono hBA).antisymm (hr.lehmannLower_subset_of_subset_union hsubA)
  ext x
  simp only [choiceOfLehmann_apply, Set.mem_sdiff, hL]
  exact ⟨fun ⟨hxB, hxL⟩ ↦ ⟨hBA hxB, hxL⟩, fun hx ↦ ⟨hTA hx, hx.2⟩⟩

/-- Applying `choiceOfLehmann` to the Lehmann hyper-order `G.lehmannLT` of a Plott function `G`
recovers `G`. -/
theorem ChoiceFunction.IsPlott.choiceOfLehmann_lehmannLT {G : ChoiceFunction C}
    (hG : G.IsPlott) : choiceOfLehmann G.lehmannLT = G := by
  have hr : IsLehmannHyperOrder G.lehmannLT := hG.isLehmannHyperOrder_lehmannLT
  ext B x
  by_cases hB : IsEssential G.lehmannLT B
  · rw [choiceOfLehmann_apply, hr.lehmannLower_eq_of_isEssential hB,
      hG.apply_eq_diff_of_isEssential hB]
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hxB, hxnot⟩ ↦ ⟨hxB, fun ⟨_, hlt⟩ ↦ hxnot hlt⟩,
      fun ⟨hxB, hnot⟩ ↦ ⟨hxB, fun hlt ↦ hnot ⟨hxB, hlt⟩⟩⟩
  · have hIns : IsInsignificant G.lehmannLT B := hB
    rw [hr.choiceOfLehmann_eq_empty_iff_isInsignificant.mpr hIns,
      G.apply_eq_empty_of_isInsignificant hIns]

/-- The Lehmann hyper-order of `choiceOfLehmann r` coincides with `r` for every Lehmann
hyper-order `r`. -/
theorem IsLehmannHyperOrder.lehmannLT_choiceOfLehmann {r : Set C → Set C → Prop}
    (hr : IsLehmannHyperOrder r) : (choiceOfLehmann r).lehmannLT = r := by
  ext A B
  rw [ChoiceFunction.lehmannLT_def, hr.choiceOfLehmann_nonempty_iff_isEssential]
  constructor
  · rintro ⟨hB, hdisj⟩
    have hAB_ess : IsEssential r (A ∪ B) := hr.isEssential_mono hB Set.subset_union_right
    have hsub : A ⊆ lehmannLower r (A ∪ B) := fun a haA ↦ by
      by_contra haL
      exact Set.disjoint_left.mp hdisj ⟨Or.inl haA, haL⟩ haA
    exact hr.cancel ((hr.lt_iff_subset_lehmannLower_of_isEssential hAB_ess).mpr hsub)
  · intro hAB
    refine ⟨hr.isEssential_of_lt hAB, Set.disjoint_left.mpr fun a haT haA ↦ haT.2 ?_⟩
    exact mem_lehmannLower_iff.mpr (Or.inr
      (hr.right_strengthening (hr.left_weakening (Set.singleton_subset_iff.mpr haA) hAB)
        Set.subset_union_right))

/-- For a Plott function `G`, the set `lehmannNegligible G.lehmannLT` of negligible elements
coincides with the nil-set `G.nilSet`. -/
theorem ChoiceFunction.IsPlott.lehmannNegligible_lehmannLT {G : ChoiceFunction C}
    (hG : G.IsPlott) : lehmannNegligible G.lehmannLT = G.nilSet := by
  ext c
  rw [mem_lehmannNegligible_iff, ChoiceFunction.isInsignificant_lehmannLT_iff,
    ← hG.subset_nilSet_iff, Set.singleton_subset_iff]

/-- For a Plott function `G` and any subset `A`, `lehmannLower G.lehmannLT A` equals
`G.closureSet A \ G A`. -/
theorem ChoiceFunction.IsPlott.lehmannLower_lehmannLT {G : ChoiceFunction C}
    (hG : G.IsPlott) (A : Set C) :
    lehmannLower G.lehmannLT A = G.closureSet A \ G A := by
  have hr : IsLehmannHyperOrder G.lehmannLT := hG.isLehmannHyperOrder_lehmannLT
  by_cases hA : IsEssential G.lehmannLT A
  · have hne : (G A).Nonempty := ChoiceFunction.isEssential_lehmannLT_iff.mp hA
    ext c
    simp [hr.lehmannLower_eq_of_isEssential hA, hG.lehmannLT_iff_subset_closureSet_diff, hne]
  · have hGA : G A = ∅ := G.apply_eq_empty_of_isInsignificant hA
    rw [hr.lehmannLower_eq_of_isInsignificant hA, hG.lehmannNegligible_lehmannLT, hGA,
      Set.sdiff_empty]
    exact ((hG.apply_eq_iff_subset_closureSet.mp (hG.apply_nilSet.trans hGA.symm)).2).antisymm
      (hG.subset_nilSet_iff.mpr ((hG.apply_closureSet A).trans hGA))

end Bijection

/-- The type of Lehmann hyper-orders on subsets of `C`. -/
abbrev LehmannHyperOrder (C : Type*) :=
  {r : Set C → Set C → Prop // IsLehmannHyperOrder r}

/-- Canonical bijection between Plott choice functions on `C` and Lehmann hyper-orders on
`Set C`, mapping `G` to `G.lehmannLT` and `r` to `choiceOfLehmann r`. -/
def plottEquivLehmannHyperOrder (C : Type*) :
    {G : ChoiceFunction C // G.IsPlott} ≃ LehmannHyperOrder C where
  toFun G := ⟨G.1.lehmannLT, G.2.isLehmannHyperOrder_lehmannLT⟩
  invFun r := ⟨choiceOfLehmann r.1, r.2.isPlott_choiceOfLehmann⟩
  left_inv G := Subtype.ext G.2.choiceOfLehmann_lehmannLT
  right_inv r := Subtype.ext r.2.lehmannLT_choiceOfLehmann

/-- Forward evaluation of `plottEquivLehmannHyperOrder` returns `ChoiceFunction.lehmannLT`. -/
@[simp]
theorem plottEquivLehmannHyperOrder_apply {C : Type*} (G : {G : ChoiceFunction C // G.IsPlott}) :
    (plottEquivLehmannHyperOrder C G).1 = G.1.lehmannLT := by rfl

/-- Inverse evaluation of `plottEquivLehmannHyperOrder` returns `choiceOfLehmann`. -/
@[simp]
theorem plottEquivLehmannHyperOrder_symm_apply {C : Type*} (r : LehmannHyperOrder C) :
    ((plottEquivLehmannHyperOrder C).symm r).1 = choiceOfLehmann r.1 := by rfl

/-- Every contract type `C` admits at least one Lehmann hyper-order. -/
theorem nonempty_lehmannHyperOrder (C : Type*) : Nonempty (LehmannHyperOrder C) :=
  ⟨⟨(⊤ : ChoiceFunction C).lehmannLT, ChoiceFunction.isPlott_top.isLehmannHyperOrder_lehmannLT⟩⟩

end Papers.arxiv_2108_06786
