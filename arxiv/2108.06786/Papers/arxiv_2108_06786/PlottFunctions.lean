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

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Closure
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.Unbundled
public import Mathlib.Order.RelClasses
public import Mathlib.Order.SetNotation
import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.WellFounded
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Order

/-!
# Plott Choice Functions, Noetherian Orders, Closure Operators, and Blair Preorders

This module formalizes the theory of choice functions satisfying path independence (Plott
functions) over an arbitrary contract set `C` under standard Lean axioms, following
Vladimir I. Danilov and Gleb A. Koshevoy, *"Stable sets of contracts in two-sided markets"*,
`arXiv:2108.06786v1`.

## Main declarations

* `Papers.arxiv_2108_06786.ChoiceFunction`: choice functions `G : Set C → Set C` satisfying
  `G X ⊆ X`, equipped with `DFunLike` and a pointwise `CompleteLattice` structure.
* `Papers.arxiv_2108_06786.ChoiceFunction.IsPlott`,
  `Papers.arxiv_2108_06786.ChoiceFunction.IsHereditary`,
  `Papers.arxiv_2108_06786.ChoiceFunction.IsOutcast`,
  `Papers.arxiv_2108_06786.ChoiceFunction.IsSingleOutcast`: path independence `(PI)`,
  heredity (substitutability), outcast (independence of rejected alternatives), and the
  Aizerman–Malishevski equivalence `isPlott_iff_isHereditary_and_isOutcast`.
* `Papers.arxiv_2108_06786.IsNoetherianOrder`,
  `Papers.arxiv_2108_06786.NoetherianLinearOrder`,
  `Papers.arxiv_2108_06786.maxChoice`,
  `Papers.arxiv_2108_06786.singleValuedPlottEquivNoetherian`: Noetherian strict linear orders,
  the maximization choice function, sharpness of the Noetherian hypothesis
  (`isPlott_maxChoice_iff_isNoetherianOrder`), Zermelo existence
  (`nonempty_noetherianLinearOrder`), the bijection with single-valued Plott functions, and the
  Danilov–Koshevoy–Savaglio union representation theorem
  (`ChoiceFunction.IsPlott.eq_iSup_maxChoice_of_isNonemptyValued` and
  `ChoiceFunction.IsPlott.eq_iSup_maxChoice_iff`).
* `Papers.arxiv_2108_06786.ChoiceFunction.closureSet`,
  `Papers.arxiv_2108_06786.ChoiceFunction.IsPlott.closureOperator`,
  `Papers.arxiv_2108_06786.ChoiceFunction.nilSet`: the closure operator $G^*(X)$ of a Plott
  function, the inversion formula `ChoiceFunction.IsPlott.apply_eq_diff_closureSet`, and the
  nil-set $\mathrm{Nil}(G) = G^*(\emptyset)$.
* `Papers.arxiv_2108_06786.ChoiceFunction.blairLE`: the Blair hyper-preorder $\preceq_G$, its
  transitivity (`ChoiceFunction.IsPlott.blairLE_trans`), and stability under arbitrary unions
  (`ChoiceFunction.IsPlott.iUnion_blairLE`).

## Source correspondence

* Section 2 rationality remarks (`main.tex` lines 177–197) and Section 3 (`main.tex` lines
  200–209): `ChoiceFunction`, `ChoiceFunction.IsPlott`, `ChoiceFunction.IsPlott.idem`,
  `ChoiceFunction.isPlott_iff_apply_union_eq`, `ChoiceFunction.IsSingleOutcast`,
  `ChoiceFunction.isOutcast_iff_isSingleOutcast`.
* Section 3.1 (``, `main.tex` lines 211–245): `ChoiceFunction.isPlott_top`,
  `ChoiceFunction.isPlott_bot`, `ChoiceFunction.IsPlott.sup`, `ChoiceFunction.isPlott_iSup`,
  `ChoiceFunction.isPlott_sSup`, `IsNoetherianOrder`, `NoetherianLinearOrder`, `maxChoice`,
  `isPlott_maxChoice_iff_isNoetherianOrder`, `singleValuedPlottEquivNoetherian`,
  `nonempty_noetherianLinearOrder`, `ChoiceFunction.IsPlott.eq_iSup_maxChoice_of_isNonemptyValued`.
* Section 3.2 (``, `main.tex` lines 247–277):
  `ChoiceFunction.IsPlott.apply_union_subset`, `ChoiceFunction.IsPlott.isHereditary`,
  `ChoiceFunction.IsPlott.apply_iUnion_subset`, `ChoiceFunction.IsPlott.isOutcast`,
  `ChoiceFunction.isPlott_iff_isHereditary_and_isOutcast`.
* Section 3.3 (``, `main.tex` lines 279–313):
  `ChoiceFunction.IsPlott.apply_iUnion_eq`, `ChoiceFunction.equivClass`,
  `ChoiceFunction.closureSet`, `ChoiceFunction.IsPlott.apply_eq_iff_subset_closureSet`,
  `ChoiceFunction.IsPlott.closureOperator`, `ChoiceFunction.IsPlott.apply_eq_diff_closureSet`,
  `ChoiceFunction.nilSet`.
* Section 3.4 (`main.tex` lines 314–351, Lemma 3.1 ``, Lemma 3.2 ``):
  `ChoiceFunction.blairLE`, `ChoiceFunction.IsPlott.blairLE_trans`,
  `ChoiceFunction.IsPlott.isPreorder_blairLE`, `ChoiceFunction.IsPlott.iUnion_blairLE`.

## Formalization Notes

* Section 3.3 (`main.tex` lines 300–304) states that $G(Y) = G(X)$ is equivalent to
  $X \subseteq Y \subseteq G^*(X)$. While $X \subseteq Y \subseteq G^*(X)$ implies $G(Y) = G(X)$
  (`ChoiceFunction.IsPlott.apply_eq_of_subset_closureSet`), the converse fails whenever
  $G(X) \subsetneq X$, since $Y = G(X)$ satisfies $G(Y) = G(X)$ by idempotency yet $X \nsubseteq Y$
  (`exists_plott_apply_eq_not_subset`). The exact characterization replaces the lower bound $X$
  with $G(X)$: $G(Y) = G(X) \iff G(X) \subseteq Y \subseteq G^*(X)$
  (`ChoiceFunction.IsPlott.apply_eq_iff_subset_closureSet`), reducing to $X \subseteq Y \subseteq
  G^*(X)$ when $G(X) = X$ (`ChoiceFunction.IsPlott.apply_eq_iff_of_apply_eq_self`).
-/

public section

namespace Papers.arxiv_2108_06786

/-! ### Choice Functions and Pointwise Complete Lattice -/

/-- A choice function on a set of contracts `C` assigns to every available subset `X ⊆ C`
a chosen subset `G X ⊆ X`. -/
structure ChoiceFunction (C : Type*) where
  /-- The underlying choice operator on subsets of `C`. -/
  toFun : Set C → Set C
  /-- Chosen contracts always belong to the available set. -/
  apply_subset' : ∀ X : Set C, toFun X ⊆ X

namespace ChoiceFunction

section Lattice

variable {C : Type*}

/-- Coercion of a `ChoiceFunction C` to a function `Set C → Set C`. -/
instance instDFunLike : DFunLike (ChoiceFunction C) (Set C) (fun _ ↦ Set C) where
  coe G := G.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two choice functions are equal if and only if they agree on every subset of `C`. -/
@[ext]
theorem ext {F G : ChoiceFunction C} (h : ∀ X : Set C, F X = G X) : F = G :=
  DFunLike.ext F G h

/-- Coercing `ChoiceFunction.mk f hf` recovers the underlying function `f`. -/
@[simp]
theorem coe_mk (f : Set C → Set C) (hf : ∀ X : Set C, f X ⊆ X) : ⇑(mk f hf) = f := by rfl

/-- A choice function always selects a subset of the available set `X`. -/
theorem apply_subset (G : ChoiceFunction C) (X : Set C) : G X ⊆ X := G.apply_subset' X

/-- Every choice function maps the empty set to the empty set. -/
@[simp]
theorem apply_empty (G : ChoiceFunction C) : G ∅ = ∅ :=
  Set.subset_empty_iff.mp (G.apply_subset ∅)

/-- Pointwise complete lattice structure on `ChoiceFunction C`, ordered by `F ≤ G ↔ ∀ X, F X ⊆ G X`,
with unions as suprema and `X ∩ ⋂ G ∈ S, G X` as infima. -/
instance instCompleteLattice : CompleteLattice (ChoiceFunction C) where
  le F G := ∀ X : Set C, F X ⊆ G X
  le_refl _ _ := Set.Subset.rfl
  le_trans _ _ _ hFG hGH X := (hFG X).trans (hGH X)
  le_antisymm _ _ hFG hGH := ext fun X ↦ (hFG X).antisymm (hGH X)
  sup F G := ⟨fun X ↦ F X ∪ G X, fun X ↦ Set.union_subset (F.apply_subset X) (G.apply_subset X)⟩
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ hFH hGH X := Set.union_subset (hFH X) (hGH X)
  inf F G := ⟨fun X ↦ F X ∩ G X, fun X ↦ Set.inter_subset_left.trans (F.apply_subset X)⟩
  inf_le_left _ _ _ := Set.inter_subset_left
  inf_le_right _ _ _ := Set.inter_subset_right
  le_inf _ _ _ hFG hFH X := Set.subset_inter (hFG X) (hFH X)
  sSup S :=
    ⟨fun X ↦ ⋃ G ∈ S, G X, fun X z hz ↦ by
      obtain ⟨G, hz⟩ := Set.mem_iUnion.mp hz
      obtain ⟨_, hzG⟩ := Set.mem_iUnion.mp hz
      exact G.apply_subset X hzG⟩
  isLUB_sSup S :=
    ⟨fun G hG X z hz ↦ Set.mem_iUnion.mpr ⟨G, Set.mem_iUnion.mpr ⟨hG, hz⟩⟩,
      fun H hH X z hz ↦ by
        obtain ⟨G, hz⟩ := Set.mem_iUnion.mp hz
        obtain ⟨hG, hzG⟩ := Set.mem_iUnion.mp hz
        exact hH hG X hzG⟩
  sInf S := ⟨fun X ↦ X ∩ ⋂ G ∈ S, G X, fun _ ↦ Set.inter_subset_left⟩
  isGLB_sInf S :=
    ⟨fun G hG X z hz ↦ (Set.mem_iInter.mp (Set.mem_iInter.mp hz.2 G)) hG,
      fun H hH X z hz ↦ ⟨H.apply_subset X hz,
        Set.mem_iInter.mpr fun G ↦ Set.mem_iInter.mpr fun hG ↦ hH hG X hz⟩⟩
  top := ⟨fun X ↦ X, fun _ ↦ Set.Subset.rfl⟩
  le_top F X := F.apply_subset X
  bot := ⟨fun _ ↦ ∅, fun _ ↦ Set.empty_subset _⟩
  bot_le _ _ := Set.empty_subset _

/-- Pointwise characterization of the order on choice functions. -/
theorem le_def {F G : ChoiceFunction C} : F ≤ G ↔ ∀ X : Set C, F X ⊆ G X := by rfl

/-- Alias for `ChoiceFunction.le_def`. -/
theorem le_iff {F G : ChoiceFunction C} : F ≤ G ↔ ∀ X : Set C, F X ⊆ G X := by rfl

/-- The bottom choice function selects the empty set from every available set. -/
@[simp]
theorem bot_apply (X : Set C) : (⊥ : ChoiceFunction C) X = ∅ := by rfl

/-- The top choice function selects the entire available set. -/
@[simp]
theorem top_apply (X : Set C) : (⊤ : ChoiceFunction C) X = X := by rfl

/-- Pointwise evaluation of binary supremum of choice functions. -/
@[simp]
theorem sup_apply (F G : ChoiceFunction C) (X : Set C) : (F ⊔ G) X = F X ∪ G X := by rfl

/-- Pointwise evaluation of binary infimum of choice functions. -/
@[simp]
theorem inf_apply (F G : ChoiceFunction C) (X : Set C) : (F ⊓ G) X = F X ∩ G X := by rfl

/-- Pointwise evaluation of set supremum of choice functions. -/
@[simp]
theorem sSup_apply (S : Set (ChoiceFunction C)) (X : Set C) :
    sSup S X = ⋃ G ∈ S, G X := by rfl

/-- Pointwise evaluation of indexed supremum of choice functions. -/
@[simp]
theorem iSup_apply {ι : Sort*} (f : ι → ChoiceFunction C) (X : Set C) :
    (⨆ i, f i) X = ⋃ i, f i X := by
  change (⋃ G ∈ Set.range f, G X) = ⋃ i, f i X
  ext z
  simp only [Set.mem_iUnion, Set.mem_range]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hz⟩ ↦ ⟨i, hz⟩, fun ⟨i, hz⟩ ↦ ⟨f i, ⟨i, rfl⟩, hz⟩⟩

/-- Pointwise evaluation of set infimum of choice functions. -/
@[simp]
theorem sInf_apply (S : Set (ChoiceFunction C)) (X : Set C) :
    sInf S X = X ∩ ⋂ G ∈ S, G X := by rfl

end Lattice

/-! ### Path Independence (Plott Condition), Heredity, and Outcast -/

section PlottHeredityOutcast

variable {C : Type*}

/-- A choice function `G` is a Plott function if `G (X ∪ Y) = G (G X ∪ Y)` for all `X, Y`. -/
def IsPlott (G : ChoiceFunction C) : Prop :=
  ∀ X Y : Set C, G (X ∪ Y) = G (G X ∪ Y)

/-- Unfolding lemma for `ChoiceFunction.IsPlott`. -/
theorem isPlott_def {G : ChoiceFunction C} :
    G.IsPlott ↔ ∀ X Y : Set C, G (X ∪ Y) = G (G X ∪ Y) := by rfl

/-- A choice function `G` is hereditary if `A ⊆ B` implies `G B ∩ A ⊆ G A`. -/
def IsHereditary (G : ChoiceFunction C) : Prop :=
  ∀ ⦃A B : Set C⦄, A ⊆ B → G B ∩ A ⊆ G A

/-- Unfolding lemma for `ChoiceFunction.IsHereditary`. -/
theorem isHereditary_def {G : ChoiceFunction C} :
    G.IsHereditary ↔ ∀ ⦃A B : Set C⦄, A ⊆ B → G B ∩ A ⊆ G A := by rfl

/-- A choice function `G` satisfies the outcast property if `G X ⊆ Y ⊆ X` implies `G Y = G X`. -/
def IsOutcast (G : ChoiceFunction C) : Prop :=
  ∀ ⦃X Y : Set C⦄, G X ⊆ Y → Y ⊆ X → G Y = G X

/-- Unfolding lemma for `ChoiceFunction.IsOutcast`. -/
theorem isOutcast_def {G : ChoiceFunction C} :
    G.IsOutcast ↔ ∀ ⦃X Y : Set C⦄, G X ⊆ Y → Y ⊆ X → G Y = G X := by rfl

/-- Single-element outcast: removing an unchosen element `c ∈ X \ G X` preserves `G X`. -/
def IsSingleOutcast (G : ChoiceFunction C) : Prop :=
  ∀ (X : Set C) (c : C), c ∈ X → c ∉ G X → G (X \ {c}) = G X

/-- Unfolding lemma for `ChoiceFunction.IsSingleOutcast`. -/
theorem isSingleOutcast_def {G : ChoiceFunction C} :
    G.IsSingleOutcast ↔ ∀ (X : Set C) (c : C), c ∈ X → c ∉ G X → G (X \ {c}) = G X := by rfl

/-- The full outcast property implies single-element outcast on any contract type `C`. -/
theorem IsOutcast.isSingleOutcast {G : ChoiceFunction C} (hG : G.IsOutcast) :
    G.IsSingleOutcast := by
  intro X c _ hcGX
  refine hG (fun x hx ↦ ⟨G.apply_subset X hx, ?_⟩) Set.sdiff_subset
  rintro rfl
  exact hcGX hx

/-- Over a finite contract set `C`, outcast is equivalent to single-element outcast. -/
theorem isOutcast_iff_isSingleOutcast [Finite C] {G : ChoiceFunction C} :
    G.IsOutcast ↔ G.IsSingleOutcast := by
  refine ⟨IsOutcast.isSingleOutcast, fun h X Y hGXY hYX ↦ ?_⟩
  refine Set.Finite.induction_on (motive := fun D _ ↦
      ∀ Z : Set C, G Z ⊆ Y → Y ⊆ Z → Z \ Y = D → G Y = G Z)
    (X \ Y) (Set.toFinite (X \ Y)) ?_ ?_ X hGXY hYX rfl
  · intro Z _ hYZ hZY
    obtain rfl : Y = Z := hYZ.antisymm (Set.sdiff_eq_empty.mp hZY)
    rfl
  · intro c S hcS _ ih Z hGZY hYZ hZY
    have hcdiff : c ∈ Z \ Y := hZY ▸ Set.mem_insert c S
    have hZ' : G (Z \ {c}) = G Z := h Z c hcdiff.1 fun hmem ↦ hcdiff.2 (hGZY hmem)
    have hYZ' : Y ⊆ Z \ {c} := fun y hy ↦ ⟨hYZ hy, fun hyc ↦ hcdiff.2 (hyc ▸ hy)⟩
    have hdiff' : (Z \ {c}) \ Y = S := by
      ext x
      constructor
      · intro hx
        rcases (hZY ▸ ⟨hx.1.1, hx.2⟩ : x ∈ insert c S) with rfl | hxS
        · exact (hx.1.2 rfl).elim
        · exact hxS
      · intro hxS
        have hxZY : x ∈ Z \ Y := hZY ▸ Set.mem_insert_of_mem c hxS
        exact ⟨⟨hxZY.1, fun hxc ↦ hcS (hxc ▸ hxS)⟩, hxZY.2⟩
    exact (ih (Z \ {c}) (hZ'.symm ▸ hGZY) hYZ' hdiff').trans hZ'

/-- A choice function `G` is single-valued if `G X` is a singleton for every nonempty `X`. -/
def IsSingleValued (G : ChoiceFunction C) : Prop :=
  ∀ X : Set C, X.Nonempty → ∃! x, x ∈ G X

/-- A choice function `G` is nonempty-valued if `G X` is nonempty for every nonempty `X`. -/
def IsNonemptyValued (G : ChoiceFunction C) : Prop :=
  ∀ X : Set C, X.Nonempty → (G X).Nonempty

/-- Every single-valued choice function is nonempty-valued. -/
theorem IsSingleValued.isNonemptyValued {G : ChoiceFunction C} (hG : G.IsSingleValued) :
    G.IsNonemptyValued :=
  fun X hX ↦ let ⟨x, hx, _⟩ := hG X hX; ⟨x, hx⟩

/-- Every Plott function is idempotent: `G (G X) = G X`. -/
theorem IsPlott.idem {G : ChoiceFunction C} (hG : G.IsPlott) (X : Set C) :
    G (G X) = G X := by
  simpa using (hG X ∅).symm

/-- Symmetric path-independence characterization: `G (X ∪ Y) = G (G X ∪ G Y)`. -/
theorem isPlott_iff_apply_union_eq {G : ChoiceFunction C} :
    G.IsPlott ↔ ∀ X Y : Set C, G (X ∪ Y) = G (G X ∪ G Y) := by
  constructor
  · intro hG X Y
    rw [hG X Y, Set.union_comm, hG Y (G X), Set.union_comm]
  · intro h X Y
    have hidem : ∀ Z : Set C, G (G Z) = G Z := fun Z ↦ by simpa using (h Z ∅).symm
    rw [h (G X) Y, hidem X, ← h X Y]

/-- Binary union subadditivity for a Plott function: `G (X ∪ Y) ⊆ G X ∪ G Y`. -/
theorem IsPlott.apply_union_subset {G : ChoiceFunction C} (hG : G.IsPlott) (X Y : Set C) :
    G (X ∪ Y) ⊆ G X ∪ G Y := by
  rw [isPlott_iff_apply_union_eq.mp hG X Y]
  exact G.apply_subset (G X ∪ G Y)

/-- Every Plott function satisfies heredity. -/
theorem IsPlott.isHereditary {G : ChoiceFunction C} (hG : G.IsPlott) :
    G.IsHereditary := by
  intro A B hAB x ⟨hxGB, hxA⟩
  rw [← Set.union_sdiff_cancel hAB] at hxGB
  rcases hG.apply_union_subset A (B \ A) hxGB with hxGA | hxGdiff
  · exact hxGA
  · exact ((G.apply_subset (B \ A) hxGdiff).2 hxA).elim

/-- Indexed union subadditivity for a Plott function: `G (⋃ i, X i) ⊆ ⋃ i, G (X i)`. -/
theorem IsPlott.apply_iUnion_subset {ι : Sort*} {G : ChoiceFunction C} (hG : G.IsPlott)
    (X : ι → Set C) : G (⋃ i, X i) ⊆ ⋃ i, G (X i) := by
  intro x hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (G.apply_subset (⋃ i, X i) hx)
  exact Set.mem_iUnion.mpr ⟨i, hG.isHereditary (Set.subset_iUnion X i) ⟨hx, hxi⟩⟩

/-- Every Plott function satisfies the outcast property. -/
theorem IsPlott.isOutcast {G : ChoiceFunction C} (hG : G.IsPlott) :
    G.IsOutcast := by
  intro X Y hGXY hYX
  rw [← Set.union_eq_self_of_subset_left hGXY, ← hG X Y, Set.union_eq_self_of_subset_right hYX]

/-- Aizerman–Malishevski theorem: `G` is Plott if and only if `G` is hereditary and outcast. -/
theorem isPlott_iff_isHereditary_and_isOutcast {G : ChoiceFunction C} :
    G.IsPlott ↔ G.IsHereditary ∧ G.IsOutcast := by
  refine ⟨fun hG ↦ ⟨hG.isHereditary, hG.isOutcast⟩, fun ⟨hHer, hOut⟩ X Y ↦ ?_⟩
  symm
  refine hOut (fun z hz ↦ ?_) (Set.union_subset_union_left Y (G.apply_subset X))
  rcases G.apply_subset (X ∪ Y) hz with hzX | hzY
  · exact Or.inl (hHer Set.subset_union_left ⟨hz, hzX⟩)
  · exact Or.inr hzY

/-- Path independence of a Plott function for arbitrary indexed unions. -/
theorem IsPlott.apply_iUnion_eq {ι : Sort*} {G : ChoiceFunction C} (hG : G.IsPlott)
    (X : ι → Set C) : G (⋃ i, X i) = G (⋃ i, G (X i)) :=
  (hG.isOutcast (hG.apply_iUnion_subset X)
    (Set.iUnion_mono fun i ↦ G.apply_subset (X i))).symm

/-! ### Semilattice of Plott Functions -/

/-- The top choice function `⊤` (`X ↦ X`) is a Plott function. -/
theorem isPlott_top : (⊤ : ChoiceFunction C).IsPlott := fun _ _ ↦ by simp

/-- The bottom choice function `⊥` (`X ↦ ∅`) is a Plott function. -/
theorem isPlott_bot : (⊥ : ChoiceFunction C).IsPlott := fun _ _ ↦ by simp

/-- The set supremum (pointwise union) of any collection of Plott functions is a Plott function. -/
theorem isPlott_sSup {S : Set (ChoiceFunction C)} (hS : ∀ G ∈ S, G.IsPlott) :
    (sSup S).IsPlott := by
  intro X Y
  simp only [sSup_apply]
  refine Set.iUnion₂_congr fun G hG ↦ ?_
  have hsub1 : G (X ∪ Y) ⊆ (⋃ F ∈ S, F X) ∪ Y := by
    rw [hS G hG X Y]
    exact (G.apply_subset (G X ∪ Y)).trans
      (Set.union_subset_union_left Y fun _ hz ↦ Set.mem_biUnion hG hz)
  have hsub2 : (⋃ F ∈ S, F X) ∪ Y ⊆ X ∪ Y :=
    Set.union_subset_union_left Y (Set.iUnion₂_subset fun F _ ↦ F.apply_subset X)
  exact ((hS G hG).isOutcast hsub1 hsub2).symm

/-- The indexed supremum (pointwise union) of any family of Plott functions is a Plott function. -/
theorem isPlott_iSup {ι : Sort*} {f : ι → ChoiceFunction C} (hf : ∀ i, (f i).IsPlott) :
    (⨆ i, f i).IsPlott :=
  isPlott_sSup (by rintro _ ⟨i, rfl⟩; exact hf i)

/-- The binary supremum (pointwise union) of two Plott functions is a Plott function. -/
theorem IsPlott.sup {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott) :
    (F ⊔ G).IsPlott := by
  intro X Y
  simp only [sup_apply]
  have hsub : (F X ∪ G X) ∪ Y ⊆ X ∪ Y :=
    Set.union_subset_union_left Y (Set.union_subset (F.apply_subset X) (G.apply_subset X))
  have hF' : F ((F X ∪ G X) ∪ Y) = F (X ∪ Y) :=
    hF.isOutcast (by
      rw [hF X Y]
      exact (F.apply_subset _).trans (Set.union_subset_union_left Y Set.subset_union_left)) hsub
  have hG' : G ((F X ∪ G X) ∪ Y) = G (X ∪ Y) :=
    hG.isOutcast (by
      rw [hG X Y]
      exact (G.apply_subset _).trans (Set.union_subset_union_left Y Set.subset_union_right)) hsub
  rw [hF', hG']

end PlottHeredityOutcast

end ChoiceFunction

/-! ### Noetherian Linear Orders and Union Representation -/

section NoetherianLinearOrders

/-- A relation `lt` on `C` is Noetherian if there is no infinite strictly increasing sequence. -/
def IsNoetherianOrder {C : Type*} (lt : C → C → Prop) : Prop :=
  ¬ ∃ f : ℕ → C, ∀ n, lt (f n) (f (n + 1))

/-- The type of Noetherian strict linear orders on `C`. -/
abbrev NoetherianLinearOrder (C : Type*) :=
  {lt : C → C → Prop // IsStrictTotalOrder C lt ∧ IsNoetherianOrder lt}

/-- `IsNoetherianOrder lt` holds if and only if `flip lt` is well-founded. -/
theorem isNoetherianOrder_iff_wellFounded_flip {C : Type*} {lt : C → C → Prop} :
    IsNoetherianOrder lt ↔ WellFounded (flip lt) := by
  rw [IsNoetherianOrder, wellFounded_iff_isEmpty_descending_chain, isEmpty_subtype, not_exists]
  exact forall_congr' fun _ ↦ Iff.rfl

/-- A strict total order `lt` is Noetherian if and only if every nonempty subset `X ⊆ C`
possesses a strict maximum element with respect to `lt`. -/
theorem isNoetherianOrder_iff_has_max {C : Type*} {lt : C → C → Prop}
    [IsStrictTotalOrder C lt] :
    IsNoetherianOrder lt ↔ ∀ X : Set C, X.Nonempty → ∃ m ∈ X, ∀ x ∈ X, x ≠ m → lt x m := by
  rw [isNoetherianOrder_iff_wellFounded_flip, WellFounded.wellFounded_iff_has_min]
  refine forall₂_congr fun X _ ↦ exists_congr fun m ↦ and_congr_right fun _ ↦
    forall₂_congr fun x _ ↦ ⟨fun hnot hxm ↦ ?_, fun h hmx ↦ ?_⟩
  · rcases trichotomous_of lt x m with hlt | rfl | hgt
    · exact hlt
    · exact (hxm rfl).elim
    · exact (hnot hgt).elim
  · by_cases hxm : x = m
    · subst hxm
      exact irrefl_of lt x hmx
    · exact irrefl_of lt x (trans_of lt (h hxm) hmx)

/-- For a bundled `LinearOrder C`, `(· < ·)` is Noetherian if and only if `WellFoundedGT C`. -/
theorem isNoetherianOrder_lt_iff_wellFoundedGT {C : Type*} [LinearOrder C] :
    IsNoetherianOrder (· < · : C → C → Prop) ↔ WellFoundedGT C :=
  isNoetherianOrder_iff_wellFounded_flip

/-- The maximization choice function associated to `lt`, selecting from each `X` all elements
strictly dominating every other element of `X`. -/
def maxChoice {C : Type*} (lt : C → C → Prop) : ChoiceFunction C where
  toFun X := {m ∈ X | ∀ x ∈ X, x ≠ m → lt x m}
  apply_subset' _ _ hm := hm.1

/-- Evaluation of `maxChoice lt` on a subset `X`. -/
@[simp]
theorem maxChoice_apply {C : Type*} (lt : C → C → Prop) (X : Set C) :
    maxChoice lt X = {m ∈ X | ∀ x ∈ X, x ≠ m → lt x m} := by rfl

private theorem maxChoice_subsingleton {C : Type*} {lt : C → C → Prop}
    [IsStrictTotalOrder C lt] (X : Set C) : (maxChoice lt X).Subsingleton := by
  intro m₁ hm₁ m₂ hm₂
  by_contra hne
  exact irrefl_of lt m₁ (trans_of lt (hm₂.2 m₁ hm₁.1 hne) (hm₁.2 m₂ hm₂.1 (Ne.symm hne)))

private theorem maxChoice_isHereditary {C : Type*} (lt : C → C → Prop) :
    (maxChoice lt).IsHereditary :=
  fun _ _ hAB _ ⟨hmB, hmA⟩ ↦ ⟨hmA, fun x hxA hxm ↦ hmB.2 x (hAB hxA) hxm⟩

/-- If `lt` is a Noetherian strict linear order, `maxChoice lt` is single-valued. -/
theorem IsNoetherianOrder.isSingleValued_maxChoice {C : Type*} {lt : C → C → Prop}
    [IsStrictTotalOrder C lt] (h : IsNoetherianOrder lt) :
    (maxChoice lt).IsSingleValued := by
  intro X hX
  obtain ⟨m, hmX, hmax⟩ := isNoetherianOrder_iff_has_max.mp h X hX
  exact ⟨m, ⟨hmX, hmax⟩, fun y hy ↦ maxChoice_subsingleton X hy ⟨hmX, hmax⟩⟩

/-- If `lt` is a Noetherian strict linear order, `maxChoice lt` is a Plott function. -/
theorem IsNoetherianOrder.isPlott_maxChoice {C : Type*} {lt : C → C → Prop}
    [IsStrictTotalOrder C lt] (h : IsNoetherianOrder lt) :
    (maxChoice lt).IsPlott := by
  refine ChoiceFunction.isPlott_iff_isHereditary_and_isOutcast.mpr
    ⟨maxChoice_isHereditary lt, fun X Y hXY hYX ↦ ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | hX
  · obtain rfl : Y = ∅ := Set.subset_empty_iff.mp hYX
    rfl
  · obtain ⟨m, hmX, huniq⟩ := h.isSingleValued_maxChoice X hX
    have hmY : m ∈ maxChoice lt Y := ⟨hXY hmX, fun x hxY hxm ↦ hmX.2 x (hYX hxY) hxm⟩
    ext z
    exact ⟨fun hz ↦ maxChoice_subsingleton Y hz hmY ▸ hmX, fun hz ↦ huniq z hz ▸ hmY⟩

/-- Sharpness of the Noetherian condition: for a strict total order `lt`, `maxChoice lt` is a Plott
function if and only if `lt` is Noetherian. -/
theorem isPlott_maxChoice_iff_isNoetherianOrder {C : Type*} {lt : C → C → Prop}
    [IsStrictTotalOrder C lt] :
    (maxChoice lt).IsPlott ↔ IsNoetherianOrder lt := by
  refine ⟨fun hP ↦ ?_, IsNoetherianOrder.isPlott_maxChoice⟩
  rw [isNoetherianOrder_iff_has_max]
  by_contra! hnot
  obtain ⟨X, ⟨y, hyX⟩, hnomax⟩ := hnot
  have hempty : maxChoice lt X = ∅ := by
    ext m
    simp only [maxChoice_apply, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hmX hmax
    obtain ⟨x, hxX, hxm, hnotlt⟩ := hnomax m hmX
    exact hnotlt (hmax x hxX hxm)
  have hsingle : maxChoice lt {y} = {y} := by
    ext z
    simp only [maxChoice_apply, Set.mem_singleton_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    rintro rfl _ rfl hne
    exact (hne rfl).elim
  have heq := hP X {y}
  rw [Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hyX), hempty,
    Set.empty_union, hsingle] at heq
  exact Set.notMem_empty y (heq ▸ Set.mem_singleton y)

/-- Strict preference relation revealed by `G` on pairs: `a ≠ b ∧ G {a, b} = {b}`. -/
def ltOfChoice {C : Type*} (G : ChoiceFunction C) (a b : C) : Prop :=
  a ≠ b ∧ G {a, b} = {b}

private theorem eq_singleton_of_mem_of_isSingleValued {C : Type*} {G : ChoiceFunction C}
    (hS : G.IsSingleValued) {X : Set C} {m : C} (hm : m ∈ G X) : G X = {m} := by
  obtain ⟨x, hx, huniq⟩ := hS X ⟨m, G.apply_subset X hm⟩
  obtain rfl : m = x := huniq m hm
  ext z
  exact ⟨huniq z, fun hz ↦ Set.mem_singleton_iff.mp hz ▸ hx⟩

private theorem isStrictTotalOrder_ltOfChoice {C : Type*} {G : ChoiceFunction C}
    (hP : G.IsPlott) (hS : G.IsSingleValued) : IsStrictTotalOrder C (ltOfChoice G) where
  irrefl _ h := h.1 rfl
  trans a b c hab hbc := by
    have hac : a ≠ c := by
      rintro rfl
      have heq : ({b} : Set C) = {a} := by rw [← hab.2, Set.pair_comm, hbc.2]
      exact hbc.1 (Set.singleton_eq_singleton_iff.mp heq)
    have htriple : G ({a, b} ∪ {c}) = {c} := by
      rw [hP {a, b} {c}, hab.2, Set.singleton_union, hbc.2]
    have hc_mem : c ∈ G {a, c} :=
      hP.isHereditary (by rintro z (rfl | rfl) <;> simp)
        ⟨htriple.symm ▸ Set.mem_singleton c, by simp⟩
    exact ⟨hac, eq_singleton_of_mem_of_isSingleValued hS hc_mem⟩
  trichotomous a b hab hba := by
    by_contra hne
    obtain ⟨m, hm, _⟩ := hS {a, b} ⟨a, by simp⟩
    rcases G.apply_subset {a, b} hm with rfl | rfl
    · exact hba ⟨Ne.symm hne, Set.pair_comm m b ▸ eq_singleton_of_mem_of_isSingleValued hS hm⟩
    · exact hab ⟨hne, eq_singleton_of_mem_of_isSingleValued hS hm⟩

private theorem isNoetherianOrder_ltOfChoice {C : Type*} {G : ChoiceFunction C}
    (hP : G.IsPlott) (hS : G.IsSingleValued) : IsNoetherianOrder (ltOfChoice G) := by
  rintro ⟨f, hf⟩
  obtain ⟨m, hm, _⟩ := hS (Set.range f) ⟨f 0, 0, rfl⟩
  obtain ⟨n, rfl⟩ := G.apply_subset (Set.range f) hm
  have hmem : f n ∈ G {f n, f (n + 1)} :=
    hP.isHereditary (by rintro _ (rfl | rfl) <;> [exact ⟨n, rfl⟩; exact ⟨n + 1, rfl⟩])
      ⟨hm, by simp⟩
  rw [(hf n).2, Set.mem_singleton_iff] at hmem
  exact (hf n).1 hmem

/-- Bijection between single-valued Plott choice functions on `C` and Noetherian strict linear
orders on `C`, pairing `G` with `ltOfChoice G` and `lt` with `maxChoice lt`. -/
def singleValuedPlottEquivNoetherian (C : Type*) :
    {G : ChoiceFunction C // G.IsPlott ∧ G.IsSingleValued} ≃ NoetherianLinearOrder C where
  toFun G := ⟨ltOfChoice G.1, isStrictTotalOrder_ltOfChoice G.2.1 G.2.2,
    isNoetherianOrder_ltOfChoice G.2.1 G.2.2⟩
  invFun lt :=
    have _ := lt.2.1
    ⟨maxChoice lt.1, lt.2.2.isPlott_maxChoice, lt.2.2.isSingleValued_maxChoice⟩
  left_inv := by
    rintro ⟨G, hP, hS⟩
    apply Subtype.ext
    ext X z
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp
    · obtain ⟨m, hm, _⟩ := hS X hX
      have hGX : G X = {m} := eq_singleton_of_mem_of_isSingleValued hS hm
      have hmX : m ∈ X := G.apply_subset X hm
      have _ : IsStrictTotalOrder C (ltOfChoice G) := isStrictTotalOrder_ltOfChoice hP hS
      have hm_max : m ∈ maxChoice (ltOfChoice G) X := by
        refine ⟨hmX, fun x hxX hxm ↦ ⟨hxm, eq_singleton_of_mem_of_isSingleValued hS ?_⟩⟩
        exact hP.isHereditary (by rintro y (rfl | rfl) <;> assumption) ⟨hm, by simp⟩
      rw [hGX]
      exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (maxChoice_subsingleton X hz hm_max),
        fun hz ↦ Set.mem_singleton_iff.mp hz ▸ hm_max⟩
  right_inv := by
    rintro ⟨lt, hSTO, _⟩
    apply Subtype.ext
    funext a b
    apply propext
    refine ⟨fun ⟨hab, heq⟩ ↦ (heq.symm ▸ Set.mem_singleton b : b ∈ maxChoice lt {a, b}).2
      a (by simp) hab, fun hlt ↦ ⟨fun h ↦ irrefl_of lt a (h ▸ hlt), ?_⟩⟩
    have hb : b ∈ maxChoice lt {a, b} := by
      refine ⟨by simp, ?_⟩
      rintro x (rfl | rfl) hxb
      · exact hlt
      · exact (hxb rfl).elim
    ext z
    exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr (maxChoice_subsingleton {a, b} hz hb),
      fun hz ↦ Set.mem_singleton_iff.mp hz ▸ hb⟩

/-- Forward evaluation of `singleValuedPlottEquivNoetherian` returns `ltOfChoice`. -/
@[simp]
theorem singleValuedPlottEquivNoetherian_apply {C : Type*}
    (G : {G : ChoiceFunction C // G.IsPlott ∧ G.IsSingleValued}) :
    (singleValuedPlottEquivNoetherian C G).1 = ltOfChoice G.1 := by rfl

/-- Inverse evaluation of `singleValuedPlottEquivNoetherian` returns `maxChoice`. -/
@[simp]
theorem singleValuedPlottEquivNoetherian_symm_apply {C : Type*}
    (lt : NoetherianLinearOrder C) :
    ((singleValuedPlottEquivNoetherian C).symm lt).1 = maxChoice lt.1 := by rfl

/-- Zermelo existence of a Noetherian linear order on any type `C`. -/
theorem nonempty_noetherianLinearOrder (C : Type*) : Nonempty (NoetherianLinearOrder C) :=
  ⟨⟨flip (@WellOrderingRel C),
    { irrefl := fun a ↦ irrefl_of WellOrderingRel a
      trans := fun _ _ _ hab hbc ↦ trans_of WellOrderingRel hbc hab
      trichotomous := fun a b hab hba ↦
        Std.Trichotomous.trichotomous (r := WellOrderingRel) a b hba hab },
    isNoetherianOrder_iff_wellFounded_flip.mpr WellOrderingRel.isWellOrder.wf⟩⟩

/-! #### Danilov–Koshevoy–Savaglio Union Representation via Zorn's Lemma -/

private def dksTail {C : Type*} (U : Set C) (r : C → C → Prop) (u : C) : Set C :=
  (Set.univ \ U) ∪ {v ∈ U | r u v ∨ u = v}

private def IsDKSPartialOrder {C : Type*} (G : ChoiceFunction C) (X₀ : Set C) (x₀ : C)
    (p : Set C × (C → C → Prop)) : Prop :=
  (∀ a b, p.2 a b → a ∈ p.1 ∧ b ∈ p.1) ∧
  (∀ a, ¬ p.2 a a) ∧
  (∀ a b c, p.2 a b → p.2 b c → p.2 a c) ∧
  (∀ a ∈ p.1, ∀ b ∈ p.1, ¬ p.2 a b → ¬ p.2 b a → a = b) ∧
  WellFounded p.2 ∧
  (∀ u ∈ p.1, u ∈ G (dksTail p.1 p.2 u)) ∧
  ((x₀ ∉ p.1 → Disjoint p.1 X₀) ∧ (x₀ ∈ p.1 → ∀ y ∈ p.1 ∩ X₀, p.2 x₀ y ∨ x₀ = y))

private def DKSEndExt {C : Type*} (p q : Set C × (C → C → Prop)) : Prop :=
  p.1 ⊆ q.1 ∧
  (∀ a ∈ p.1, ∀ b ∈ p.1, (q.2 a b ↔ p.2 a b)) ∧
  (∀ a ∈ p.1, ∀ b ∈ q.1 \ p.1, q.2 a b)

private theorem dksTail_eq_of_endExt {C : Type*} {p q : Set C × (C → C → Prop)}
    (hext : DKSEndExt p q) {u : C} (hu : u ∈ p.1) :
    dksTail q.1 q.2 u = dksTail p.1 p.2 u := by
  ext v
  by_cases hvq : v ∈ q.1
  · by_cases hvp : v ∈ p.1
    · simp only [dksTail, Set.mem_union, Set.mem_sdiff, Set.mem_univ, hvq, hvp, not_true_eq_false,
        and_false, false_or, Set.mem_ofPred_eq, true_and]
      rw [hext.2.1 u hu v hvp]
    · have hruv : q.2 u v := hext.2.2 u hu v ⟨hvq, hvp⟩
      simp [dksTail, hvq, hvp, hruv]
  · have hvp : v ∉ p.1 := fun h ↦ hvq (hext.1 h)
    simp [dksTail, hvq, hvp]

private theorem dksEndExt_trans {C : Type*} {p q s : Set C × (C → C → Prop)}
    (hpq : DKSEndExt p q) (hqs : DKSEndExt q s) : DKSEndExt p s := by
  refine ⟨hpq.1.trans hqs.1, fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_⟩
  · exact (hqs.2.1 a (hpq.1 ha) b (hpq.1 hb)).trans (hpq.2.1 a ha b hb)
  · by_cases hbq : b ∈ q.1
    · exact (hqs.2.1 a (hpq.1 ha) b hbq).mpr (hpq.2.2 a ha b ⟨hbq, hb.2⟩)
    · exact hqs.2.2 a (hpq.1 ha) b ⟨hb.1, hbq⟩

private theorem dks_exists_order_for_elem {C : Type*} {G : ChoiceFunction C}
    (hG : G.IsPlott) (hG_ne : G.IsNonemptyValued) {X₀ : Set C} {x₀ : C} (hx₀ : x₀ ∈ G X₀) :
    ∃ lt : NoetherianLinearOrder C, maxChoice lt.1 ≤ G ∧ x₀ ∈ maxChoice lt.1 X₀ := by
  classical
  have hx₀X₀ : x₀ ∈ X₀ := G.apply_subset X₀ hx₀
  let α := {p : Set C × (C → C → Prop) // IsDKSPartialOrder G X₀ x₀ p}
  let prec : α → α → Prop := fun p q ↦ DKSEndExt p.1 q.1
  have hempty : IsDKSPartialOrder G X₀ x₀ (∅, fun _ _ ↦ False) :=
    ⟨by simp, by simp, by simp, by simp, ⟨fun _ ↦ ⟨_, nofun⟩⟩, by simp,
      ⟨fun _ ↦ Set.empty_disjoint X₀, by simp⟩⟩
  have hrefl : ∀ p : α, prec p p :=
    fun _ ↦ ⟨Set.Subset.rfl, fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ hb ↦ (hb.2 hb.1).elim⟩
  have hchain : ∀ c : Set α, IsChain prec c → ∃ ub : α, ∀ a ∈ c, prec a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | _
    · exact ⟨⟨(∅, fun _ _ ↦ False), hempty⟩, nofun⟩
    · let U_inf : Set C := ⋃ p ∈ c, p.1.1
      let r_inf : C → C → Prop := fun a b ↦ ∃ p ∈ c, p.1.2 a b
      have hdir : ∀ p ∈ c, ∀ q ∈ c, ∃ w ∈ c, prec p w ∧ prec q w := by
        intro p hp q hq
        by_cases hpq : p = q
        · exact hpq ▸ ⟨p, hp, hrefl p, hrefl p⟩
        · rcases hc hp hq hpq with h1 | h2
          · exact ⟨q, hq, h1, hrefl q⟩
          · exact ⟨p, hp, hrefl p, h2⟩
      have hprec_ub : ∀ p ∈ c, DKSEndExt p.1 (U_inf, r_inf) := by
        intro p hp
        refine ⟨fun _ hx ↦ Set.mem_biUnion hp hx, fun a ha b hb ↦ ⟨?_, fun h ↦ ⟨p, hp, h⟩⟩,
          fun a ha b ⟨hbU, hbp⟩ ↦ ?_⟩
        · rintro ⟨q, hq, hqab⟩
          obtain ⟨w, _, hpw, hqw⟩ := hdir p hp q hq
          have ⟨haq, hbq⟩ := q.2.1 a b hqab
          exact (hpw.2.1 a ha b hb).mp ((hqw.2.1 a haq b hbq).mpr hqab)
        · obtain ⟨q, hq, hbq⟩ := Set.mem_iUnion₂.mp hbU
          obtain ⟨w, hw, hpw, hqw⟩ := hdir p hp q hq
          exact ⟨w, hw, hpw.2.2 a ha b ⟨hqw.1 hbq, hbp⟩⟩
      have hpred_iff : ∀ p ∈ c, ∀ a ∈ p.1.1, ∀ b, r_inf b a ↔ p.1.2 b a := by
        intro p hp a ha b
        refine ⟨?_, fun h ↦ ⟨p, hp, h⟩⟩
        rintro ⟨q, hq, hqba⟩
        obtain ⟨w, _, hpw, hqw⟩ := hdir p hp q hq
        obtain ⟨hdom_w, hirr_w, htr_w, _⟩ := w.2
        have ⟨hbq, haq⟩ := q.2.1 b a hqba
        have hwba : w.1.2 b a := (hqw.2.1 b hbq a haq).mpr hqba
        have hbp : b ∈ p.1.1 := by
          by_contra hbp
          exact hirr_w a (htr_w a b a (hpw.2.2 a ha b ⟨hqw.1 hbq, hbp⟩) hwba)
        exact (hpw.2.1 b hbp a ha).mp hwba
      have hwf : WellFounded r_inf := by
        refine ⟨fun a ↦ ?_⟩
        by_cases haU : a ∈ U_inf
        · obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp haU
          obtain ⟨hdom_p, _, _, _, hwf_p, _⟩ := p.2
          have hacc : ∀ z, Acc p.1.2 z → z ∈ p.1.1 → Acc r_inf z := by
            intro z hz
            induction hz with
            | intro z _ ih =>
              intro hzp
              refine Acc.intro z fun b hbz ↦ ?_
              have hpbz : p.1.2 b z := (hpred_iff p hp z hzp b).mp hbz
              exact ih b hpbz (hdom_p b z hpbz).1
          exact hacc a (hwf_p.apply a) hap
        · refine Acc.intro a fun b ⟨p, hp, hpba⟩ ↦ ?_
          exact (haU (Set.mem_biUnion hp (p.2.1 b a hpba).2)).elim
      have hub_good : IsDKSPartialOrder G X₀ x₀ (U_inf, r_inf) := by
        refine ⟨?_, ?_, ?_, ?_, hwf, ?_, ⟨?_, ?_⟩⟩
        · rintro a b ⟨p, hp, hab⟩
          exact ⟨Set.mem_biUnion hp (p.2.1 a b hab).1, Set.mem_biUnion hp (p.2.1 a b hab).2⟩
        · rintro a ⟨p, _, haa⟩
          exact p.2.2.1 a haa
        · rintro a b d ⟨p, hp, hab⟩ ⟨q, hq, hbd⟩
          obtain ⟨w, hw, hpw, hqw⟩ := hdir p hp q hq
          have ⟨hap, hbp⟩ := p.2.1 a b hab
          have ⟨hbq, hdq⟩ := q.2.1 b d hbd
          exact ⟨w, hw, w.2.2.2.1 a b d ((hpw.2.1 a hap b hbp).mpr hab)
            ((hqw.2.1 b hbq d hdq).mpr hbd)⟩
        · intro a ha b hb hn1 hn2
          obtain ⟨p, hp, hap⟩ := Set.mem_iUnion₂.mp ha
          obtain ⟨q, hq, hbq⟩ := Set.mem_iUnion₂.mp hb
          obtain ⟨w, hw, hpw, hqw⟩ := hdir p hp q hq
          exact w.2.2.2.2.1 a (hpw.1 hap) b (hqw.1 hbq) (fun h ↦ hn1 ⟨w, hw, h⟩)
            (fun h ↦ hn2 ⟨w, hw, h⟩)
        · intro u hu
          obtain ⟨p, hp, hup⟩ := Set.mem_iUnion₂.mp hu
          obtain ⟨_, _, _, _, _, htail_p, _⟩ := p.2
          rw [dksTail_eq_of_endExt (hprec_ub p hp) hup]
          exact htail_p u hup
        · intro hx₀U
          rw [Set.disjoint_left]
          intro y hyU hyX₀
          obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp hyU
          obtain ⟨_, _, _, _, _, _, hdisj_p, _⟩ := p.2
          exact Set.disjoint_left.mp (hdisj_p fun h ↦ hx₀U (Set.mem_biUnion hp h)) hyp hyX₀
        · rintro hx₀U y ⟨hyU, hyX₀⟩
          obtain ⟨p, hp, hx₀p⟩ := Set.mem_iUnion₂.mp hx₀U
          obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hyU
          obtain ⟨w, hw, hpw, hqw⟩ := hdir p hp q hq
          obtain ⟨_, _, _, _, _, _, _, hx₀min_w⟩ := w.2
          rcases hx₀min_w (hpw.1 hx₀p) y ⟨hqw.1 hyq, hyX₀⟩ with hlt | heq
          · exact Or.inl ⟨w, hw, hlt⟩
          · exact Or.inr heq
      exact ⟨⟨(U_inf, r_inf), hub_good⟩, hprec_ub⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded hchain
    (fun {_ _ _} hab hbd ↦ dksEndExt_trans hab hbd)
  obtain ⟨⟨U, r⟩, hdom, hirr, htr, htri, hwf_r, htail, hdisj_m, hx₀min⟩ := m
  have hU_univ : U = Set.univ := by
    by_contra hne_univ
    have hR : (Set.univ \ U).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ hne_univ (Set.univ_subset_iff.mp
        (Set.sdiff_eq_empty.mp h))
    have hex_z : ∃ z ∈ G (Set.univ \ U),
        (x₀ ∉ insert z U → Disjoint (insert z U) X₀) ∧
        (x₀ ∈ insert z U → ∀ y ∈ insert z U ∩ X₀,
          (r x₀ y ∨ (x₀ ∈ U ∧ y = z)) ∨ x₀ = y) := by
      by_cases hx₀U : x₀ ∈ U
      · obtain ⟨z, hz⟩ := hG_ne (Set.univ \ U) hR
        refine ⟨z, hz, fun hx₀ins ↦ (hx₀ins (Set.mem_insert_of_mem z hx₀U)).elim, ?_⟩
        rintro _ y ⟨rfl | hyU, hyX₀⟩
        · exact Or.inl (Or.inr ⟨hx₀U, rfl⟩)
        · exact (hx₀min hx₀U y ⟨hyU, hyX₀⟩).imp_left Or.inl
      · have hdisj : Disjoint U X₀ := hdisj_m hx₀U
        have hX₀_sub : X₀ ⊆ Set.univ \ U := fun y hy ↦
          ⟨Set.mem_univ y, fun hyU ↦ Set.disjoint_left.mp hdisj hyU hy⟩
        by_cases hx₀GR : x₀ ∈ G (Set.univ \ U)
        · refine ⟨x₀, hx₀GR, fun hnot ↦ (hnot (Set.mem_insert x₀ U)).elim, ?_⟩
          rintro _ y ⟨rfl | hyU, hyX₀⟩
          · exact Or.inr rfl
          · exact (Set.disjoint_left.mp hdisj hyU hyX₀).elim
        · have hnot_sub : ¬ G (Set.univ \ U) ⊆ X₀ := fun hsub ↦
            hx₀GR (hG.isOutcast hsub hX₀_sub ▸ hx₀)
          obtain ⟨z, hzGR, hzX₀⟩ := Set.not_subset.mp hnot_sub
          have hzx₀ : x₀ ≠ z := fun h ↦ hzX₀ (h ▸ hx₀X₀)
          refine ⟨z, hzGR, fun _ ↦ Set.disjoint_insert_left.mpr ⟨hzX₀, hdisj⟩, ?_⟩
          rintro (rfl | hx₀U')
          · exact (hzx₀ rfl).elim
          · exact (hx₀U hx₀U').elim
    obtain ⟨z, hzGR, hcond2⟩ := hex_z
    have hzU : z ∉ U := (G.apply_subset (Set.univ \ U) hzGR).2
    let U' : Set C := insert z U
    let r' : C → C → Prop := fun a b ↦ r a b ∨ (a ∈ U ∧ b = z)
    have hext : DKSEndExt (U, r) (U', r') := by
      refine ⟨Set.subset_insert z U, fun a _ b hb ↦ ⟨?_, Or.inl⟩, fun a ha b ⟨hbU', hbU⟩ ↦ ?_⟩
      · rintro (hab | ⟨_, rfl⟩)
        · exact hab
        · exact (hzU hb).elim
      · rcases hbU' with rfl | hbU2
        · exact Or.inr ⟨ha, rfl⟩
        · exact (hbU hbU2).elim
    have hwf' : WellFounded r' := by
      have haccU : ∀ a, Acc r a → a ∈ U → Acc r' a := by
        intro a ha
        induction ha with
        | intro a _ ih =>
          intro haU
          refine Acc.intro a fun b hba ↦ ?_
          rcases hba with hrba | ⟨_, rfl⟩
          · exact ih b hrba (hdom b a hrba).1
          · exact (hzU haU).elim
      refine ⟨fun a ↦ ?_⟩
      by_cases haU : a ∈ U
      · exact haccU a (hwf_r.apply a) haU
      · refine Acc.intro a fun b hba ↦ ?_
        rcases hba with hrba | ⟨hbU, _⟩
        · exact (haU (hdom b a hrba).2).elim
        · exact haccU b (hwf_r.apply b) hbU
    have hgood' : IsDKSPartialOrder G X₀ x₀ (U', r') := by
      refine ⟨?_, ?_, ?_, ?_, hwf', ?_, hcond2⟩
      · rintro a b (hab | ⟨haU, hb_eq⟩)
        · exact ⟨Set.mem_insert_of_mem z (hdom a b hab).1,
            Set.mem_insert_of_mem z (hdom a b hab).2⟩
        · exact ⟨Set.mem_insert_of_mem z haU, hb_eq ▸ Set.mem_insert z U⟩
      · rintro a (haa | ⟨haU, ha_eq⟩)
        · exact hirr a haa
        · subst ha_eq
          exact hzU haU
      · rintro a b d (hab | ⟨haU, hb_eq⟩) (hbd | ⟨hbU, hd_eq⟩)
        · exact Or.inl (htr a b d hab hbd)
        · subst hd_eq
          exact Or.inr ⟨(hdom a b hab).1, rfl⟩
        · subst hb_eq
          exact (hzU (hdom b d hbd).1).elim
        · subst hb_eq
          exact (hzU hbU).elim
      · rintro a (ha_eq | haU) b (hb_eq | hbU) hn1 hn2
        · exact ha_eq.trans hb_eq.symm
        · subst ha_eq
          exact (hn2 (Or.inr ⟨hbU, rfl⟩)).elim
        · subst hb_eq
          exact (hn1 (Or.inr ⟨haU, rfl⟩)).elim
        · exact htri a haU b hbU (fun h ↦ hn1 (Or.inl h)) (fun h ↦ hn2 (Or.inl h))
      · rintro u (hu_eq | huU)
        · subst hu_eq
          have htail_z : dksTail U' r' u = Set.univ \ U := by
            ext v
            constructor
            · rintro (⟨_, hvU'⟩ | ⟨_, hrzv | rfl⟩)
              · exact ⟨Set.mem_univ v, fun hvU ↦ hvU' (Set.mem_insert_of_mem u hvU)⟩
              · rcases hrzv with hrz | ⟨hzU', _⟩
                · exact (hzU (hdom u v hrz).1).elim
                · exact (hzU hzU').elim
              · exact ⟨Set.mem_univ u, hzU⟩
            · rintro ⟨_, hvU⟩
              by_cases hvz : v = u
              · subst hvz
                exact Or.inr ⟨Set.mem_insert v U, Or.inr rfl⟩
              · exact Or.inl ⟨Set.mem_univ v, fun hvins ↦ hvins.elim hvz hvU⟩
          exact htail_z.symm ▸ hzGR
        · rw [dksTail_eq_of_endExt hext huU]
          exact htail u huU
    exact hzU ((hm_max ⟨(U', r'), hgood'⟩ hext).1 (Set.mem_insert z U))
  have hmemU : ∀ c : C, c ∈ U := fun c ↦ by rw [hU_univ]; exact Set.mem_univ c
  have hSTO : IsStrictTotalOrder C (flip r) :=
    { irrefl := hirr
      trans := fun a b d hab hbd ↦ htr d b a hbd hab
      trichotomous := fun a b hab hba ↦ htri a (hmemU a) b (hmemU b) hba hab }
  have hNoeth : IsNoetherianOrder (flip r) := isNoetherianOrder_iff_wellFounded_flip.mpr hwf_r
  refine ⟨⟨flip r, hSTO, hNoeth⟩, ChoiceFunction.le_def.mpr fun X y hy ↦ ?_,
    ⟨hx₀X₀, fun y hyX₀ hyx₀ ↦ ?_⟩⟩
  · have hy_mem : y ∈ G (dksTail U r y) := htail y (hmemU y)
    have hX_sub : X ⊆ dksTail U r y := fun x hxX ↦
      Or.inr ⟨hmemU x, if hxy : x = y then Or.inr hxy.symm else Or.inl (hy.2 x hxX hxy)⟩
    exact hG.isHereditary hX_sub ⟨hy_mem, hy.1⟩
  · rcases hx₀min (hmemU x₀) y ⟨hmemU y, hyX₀⟩ with hlt | heq
    · exact hlt
    · exact (hyx₀ heq.symm).elim

/-- Danilov–Koshevoy–Savaglio representation theorem: every nonempty-valued Plott function `G` is
the pointwise union (supremum) of `maxChoice lt` over all Noetherian linear orders `lt` inferior
to `G`. -/
theorem ChoiceFunction.IsPlott.eq_iSup_maxChoice_of_isNonemptyValued {C : Type*}
    {G : ChoiceFunction C} (hG : G.IsPlott) (hG_ne : G.IsNonemptyValued) :
    G = ⨆ (lt : NoetherianLinearOrder C) (_ : maxChoice lt.1 ≤ G), maxChoice lt.1 := by
  refine le_antisymm (ChoiceFunction.le_def.mpr fun X₀ x₀ hx₀ ↦ ?_) (iSup₂_le fun _ hle ↦ hle)
  obtain ⟨lt, hle, hx₀_max⟩ := dks_exists_order_for_elem hG hG_ne hx₀
  simp only [ChoiceFunction.iSup_apply, Set.mem_iUnion]
  exact ⟨lt, hle, hx₀_max⟩

/-- Sharp characterization of union representability by Noetherian linear orders: a Plott function
`G` equals the supremum of all inferior `maxChoice lt` if and only if `G = ⊥` or `G` is
nonempty-valued. -/
theorem ChoiceFunction.IsPlott.eq_iSup_maxChoice_iff {C : Type*} {G : ChoiceFunction C}
    (hG : G.IsPlott) :
    G = (⨆ (lt : NoetherianLinearOrder C) (_ : maxChoice lt.1 ≤ G), maxChoice lt.1) ↔
      G = ⊥ ∨ G.IsNonemptyValued := by
  constructor
  · intro heq
    by_cases hex : ∃ lt : NoetherianLinearOrder C, maxChoice lt.1 ≤ G
    · obtain ⟨lt, hle⟩ := hex
      refine Or.inr fun X hX ↦ ?_
      have _ : IsStrictTotalOrder C lt.1 := lt.2.1
      obtain ⟨m, hm, _⟩ := lt.2.2.isSingleValued_maxChoice X hX
      exact ⟨m, ChoiceFunction.le_def.mp hle X hm⟩
    · push Not at hex
      refine Or.inl ?_
      rw [heq]
      ext X x
      simp only [ChoiceFunction.iSup_apply, ChoiceFunction.bot_apply, Set.mem_iUnion,
        Set.mem_empty_iff_false, iff_false, not_exists]
      exact fun lt hle ↦ (hex lt hle).elim
  · rintro (rfl | hG_ne)
    · ext X x
      simp only [ChoiceFunction.bot_apply, ChoiceFunction.iSup_apply, Set.mem_empty_iff_false,
        Set.mem_iUnion, false_iff, not_exists]
      intro lt hle hmem
      exact ChoiceFunction.le_def.mp hle X hmem
    · exact hG.eq_iSup_maxChoice_of_isNonemptyValued hG_ne

end NoetherianLinearOrders

/-! ### Closure Operator $G^*$, Nil-Set, and Blair Hyper-Preorder -/

namespace ChoiceFunction

section ClosureAndNilSet

variable {C : Type*}

/-- The equivalence class `ℐ(X) = {Y ⊆ C | G Y = G X}` of subsets with the same choice as `X`. -/
def equivClass (G : ChoiceFunction C) (X : Set C) : Set (Set C) := {Y : Set C | G Y = G X}

/-- Membership in `G.equivClass X` holds if and only if `G Y = G X`. -/
@[simp]
theorem mem_equivClass_iff {G : ChoiceFunction C} {X Y : Set C} :
    Y ∈ G.equivClass X ↔ G Y = G X := by rfl

/-- The closure `G*(X) = ⋃₀ {Y ⊆ C | G Y = G X}` associated with a choice function `G`. -/
def closureSet (G : ChoiceFunction C) (X : Set C) : Set C := ⋃₀ G.equivClass X

/-- Every subset `X` is contained in its closure `G.closureSet X`. -/
theorem subset_closureSet (G : ChoiceFunction C) (X : Set C) : X ⊆ G.closureSet X :=
  Set.subset_sUnion_of_mem rfl

/-- For a Plott function `G`, `G (G.closureSet X) = G X`. -/
theorem IsPlott.apply_closureSet {G : ChoiceFunction C} (hG : G.IsPlott) (X : Set C) :
    G (G.closureSet X) = G X := by
  rw [closureSet, Set.sUnion_eq_iUnion, hG.apply_iUnion_eq]
  have hunion : (⋃ Y : G.equivClass X, G Y.1) = G X := Set.ext fun _ ↦
    Set.mem_iUnion.trans ⟨fun ⟨Y, hz⟩ ↦ Y.2 ▸ hz, fun hz ↦ ⟨⟨X, rfl⟩, hz⟩⟩
  rw [hunion, hG.idem X]

/-- Sharp interval characterization of `G Y = G X` for a Plott function `G`. -/
theorem IsPlott.apply_eq_iff_subset_closureSet {G : ChoiceFunction C} (hG : G.IsPlott)
    {X Y : Set C} : G Y = G X ↔ G X ⊆ Y ∧ Y ⊆ G.closureSet X :=
  ⟨fun h ↦ ⟨h ▸ G.apply_subset Y, Set.subset_sUnion_of_mem h⟩, fun ⟨hGXY, hYcl⟩ ↦
    let hcl := hG.apply_closureSet X
    (hG.isOutcast (hcl.symm ▸ hGXY) hYcl).trans hcl⟩

/-- Any set `Y` sandwiched between `X` and `G.closureSet X` satisfies `G Y = G X`. -/
theorem IsPlott.apply_eq_of_subset_closureSet {G : ChoiceFunction C} (hG : G.IsPlott)
    {X Y : Set C} (hXY : X ⊆ Y) (hY : Y ⊆ G.closureSet X) : G Y = G X :=
  hG.apply_eq_iff_subset_closureSet.mpr ⟨(G.apply_subset X).trans hXY, hY⟩

/-- When `G X = X`, `G Y = G X` holds if and only if `X ⊆ Y` and `Y ⊆ G.closureSet X`. -/
theorem IsPlott.apply_eq_iff_of_apply_eq_self {G : ChoiceFunction C} (hG : G.IsPlott)
    {X Y : Set C} (hX : G X = X) : G Y = G X ↔ X ⊆ Y ∧ Y ⊆ G.closureSet X := by
  rw [hG.apply_eq_iff_subset_closureSet, hX]

/-- Pointwise characterization of `G.closureSet X` for a Plott function `G`. -/
theorem IsPlott.mem_closureSet_iff {G : ChoiceFunction C} (hG : G.IsPlott) {X : Set C} {y : C} :
    y ∈ G.closureSet X ↔ G (X ∪ {y}) = G X :=
  ⟨fun hy ↦ hG.apply_eq_of_subset_closureSet Set.subset_union_left
      (Set.union_subset (G.subset_closureSet X) (Set.singleton_subset_iff.mpr hy)),
    fun h ↦ Set.subset_sUnion_of_mem h (Set.mem_union_right X (Set.mem_singleton y))⟩

/-- Monotonicity of `G.closureSet` for a Plott function `G`. -/
theorem IsPlott.closureSet_mono {G : ChoiceFunction C} (hG : G.IsPlott) {X₁ X₂ : Set C}
    (h : X₁ ⊆ X₂) : G.closureSet X₁ ⊆ G.closureSet X₂ := by
  intro y hy
  rw [hG.mem_closureSet_iff] at hy ⊢
  have hunion : X₂ ∪ {y} = (X₁ ∪ {y}) ∪ X₂ := by
    rw [Set.union_right_comm, Set.union_eq_self_of_subset_left h]
  rw [hunion, hG (X₁ ∪ {y}) X₂, hy, ← hG X₁ X₂, Set.union_eq_self_of_subset_left h]

/-- Idempotency of `G.closureSet` for a Plott function `G`. -/
theorem IsPlott.closureSet_idem {G : ChoiceFunction C} (hG : G.IsPlott) (X : Set C) :
    G.closureSet (G.closureSet X) = G.closureSet X := by
  have heq : G.equivClass (G.closureSet X) = G.equivClass X := by
    ext Y; simp [hG.apply_closureSet X]
  rw [closureSet, heq, ← closureSet]

/-- Bundled `ClosureOperator (Set C)` associated to a Plott choice function `G`. -/
def IsPlott.closureOperator {G : ChoiceFunction C} (hG : G.IsPlott) :
    ClosureOperator (Set C) where
  toFun := G.closureSet
  monotone' _ _ h := hG.closureSet_mono h
  le_closure' := G.subset_closureSet
  idempotent' := hG.closureSet_idem

/-- Coercing `hG.closureOperator` to a function yields `G.closureSet`. -/
@[simp]
theorem IsPlott.coe_closureOperator {G : ChoiceFunction C} (hG : G.IsPlott) :
    ⇑hG.closureOperator = G.closureSet := by rfl

/-- Inversion formula recovering a Plott function `G` from its closure operator `G.closureSet`. -/
theorem IsPlott.apply_eq_diff_closureSet {G : ChoiceFunction C} (hG : G.IsPlott) (X : Set C) :
    G X = {x ∈ X | x ∉ G.closureSet (X \ {x})} := by
  ext x
  refine ⟨fun hxGX ↦ ?_, fun ⟨hxX, hxcl⟩ ↦ ?_⟩
  · have hxX : x ∈ X := G.apply_subset X hxGX
    refine ⟨hxX, fun hxcl ↦ ?_⟩
    rw [hG.mem_closureSet_iff, Set.sdiff_union_self,
      Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hxX)] at hxcl
    exact (G.apply_subset (X \ {x}) (hxcl ▸ hxGX)).2 rfl
  · by_contra hxGX
    apply hxcl
    rw [hG.mem_closureSet_iff, Set.sdiff_union_self,
      Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hxX)]
    exact (hG.isOutcast.isSingleOutcast X x hxX hxGX).symm

/-- The nil-set (dummy set) `Nil(G) = G*(∅)` of a choice function `G`. -/
def nilSet (G : ChoiceFunction C) : Set C := G.closureSet ∅

/-- A Plott function selects the empty set from its nil-set. -/
theorem IsPlott.apply_nilSet {G : ChoiceFunction C} (hG : G.IsPlott) : G G.nilSet = ∅ := by
  simpa [nilSet] using hG.apply_closureSet ∅

/-- For a Plott function `G`, `Y ⊆ G.nilSet` holds if and only if `G Y = ∅`. -/
theorem IsPlott.subset_nilSet_iff {G : ChoiceFunction C} (hG : G.IsPlott) {Y : Set C} :
    Y ⊆ G.nilSet ↔ G Y = ∅ := by
  simpa [nilSet] using hG.apply_eq_iff_subset_closureSet (X := ∅) (Y := Y) |>.symm

/-- Adding the nil-set of a Plott function to any set `X` leaves `G X` unchanged. -/
theorem IsPlott.apply_union_nilSet {G : ChoiceFunction C} (hG : G.IsPlott) (X : Set C) :
    G (X ∪ G.nilSet) = G X := by
  rw [Set.union_comm, hG G.nilSet X, hG.apply_nilSet, Set.empty_union]

/-- Removing the nil-set of a Plott function from any set `X` leaves `G X` unchanged. -/
theorem IsPlott.apply_diff_nilSet {G : ChoiceFunction C} (hG : G.IsPlott) (X : Set C) :
    G (X \ G.nilSet) = G X := by
  rw [← hG.apply_union_nilSet (X \ G.nilSet), Set.sdiff_union_self, hG.apply_union_nilSet X]

end ClosureAndNilSet

/-! ### Blair Hyper-Order $\preceq_G$ -/

section BlairPreorder

variable {C : Type*}

/-- The Blair hyper-relation `A ⪯_G B`, defined by `G (A ∪ B) ⊆ B`. -/
def blairLE (G : ChoiceFunction C) (A B : Set C) : Prop := G (A ∪ B) ⊆ B

/-- Unfolding lemma for `ChoiceFunction.blairLE`. -/
theorem blairLE_def {G : ChoiceFunction C} {A B : Set C} :
    G.blairLE A B ↔ G (A ∪ B) ⊆ B := by rfl

/-- Inclusion implies the Blair hyper-relation: if `A ⊆ B`, then `G.blairLE A B`. -/
theorem blairLE_of_subset (G : ChoiceFunction C) {A B : Set C} (h : A ⊆ B) : G.blairLE A B := by
  rw [blairLE, Set.union_eq_self_of_subset_left h]; exact G.apply_subset B

/-- Reflexivity of the Blair hyper-relation. -/
theorem blairLE_refl (G : ChoiceFunction C) (A : Set C) : G.blairLE A A :=
  G.blairLE_of_subset Set.Subset.rfl

/-- The empty set precedes every subset under `G.blairLE`. -/
theorem empty_blairLE (G : ChoiceFunction C) (B : Set C) : G.blairLE ∅ B :=
  G.blairLE_of_subset (Set.empty_subset B)

/-- `G A` precedes `A` under `G.blairLE`. -/
theorem apply_blairLE_self (G : ChoiceFunction C) (A : Set C) : G.blairLE (G A) A :=
  G.blairLE_of_subset (G.apply_subset A)

/-- `A` precedes `G A` under `G.blairLE`. -/
theorem self_blairLE_apply (G : ChoiceFunction C) (A : Set C) : G.blairLE A (G A) := by
  rw [blairLE, Set.union_eq_self_of_subset_right (G.apply_subset A)]

/-- For a Plott function `G`, `G.blairLE A B` holds if and only if `G (A ∪ B) = G B`. -/
theorem IsPlott.blairLE_iff_apply_union_eq {G : ChoiceFunction C} (hG : G.IsPlott)
    {A B : Set C} : G.blairLE A B ↔ G (A ∪ B) = G B :=
  ⟨fun h ↦ (hG.isOutcast h Set.subset_union_right).symm,
    fun h ↦ by rw [blairLE, h]; exact G.apply_subset B⟩

/-- For a Plott function `G`, `G.blairLE A B` holds if and only if `A ⊆ G.closureSet B`. -/
theorem IsPlott.blairLE_iff_subset_closureSet {G : ChoiceFunction C} (hG : G.IsPlott)
    {A B : Set C} : G.blairLE A B ↔ A ⊆ G.closureSet B := by
  rw [hG.blairLE_iff_apply_union_eq]
  exact ⟨fun h ↦ Set.subset_union_left.trans (Set.subset_sUnion_of_mem h), fun h ↦
    hG.apply_eq_of_subset_closureSet Set.subset_union_right
      (Set.union_subset h (G.subset_closureSet B))⟩

/-- For a Plott function `G`, `G.blairLE A B` holds if and only if
`G.closureSet A ⊆ G.closureSet B`. -/
theorem IsPlott.blairLE_iff_closureSet_subset {G : ChoiceFunction C} (hG : G.IsPlott)
    {A B : Set C} : G.blairLE A B ↔ G.closureSet A ⊆ G.closureSet B := by
  rw [hG.blairLE_iff_subset_closureSet]
  exact ⟨fun h ↦ hG.closureSet_idem B ▸ hG.closureSet_mono h,
    fun h ↦ (G.subset_closureSet A).trans h⟩

/-- For a Plott function `G`, `G.closureSet A` precedes `G A` under `G.blairLE`. -/
theorem IsPlott.closureSet_blairLE_apply {G : ChoiceFunction C} (hG : G.IsPlott) (A : Set C) :
    G.blairLE (G.closureSet A) (G A) := by
  rw [hG.blairLE_iff_subset_closureSet]
  have heq : G.equivClass (G A) = G.equivClass A := by ext Y; simp [hG.idem A]
  rw [closureSet, closureSet, heq]

/-- Dot-notation lemma showing `G.blairLE (G A) A` for a Plott function `G`. -/
theorem IsPlott.apply_blairLE_self {G : ChoiceFunction C} (hG : G.IsPlott) (A : Set C) :
    G.blairLE (G A) A :=
  hG.blairLE_iff_apply_union_eq.mpr (by rw [← hG A A, Set.union_self])

/-- Dot-notation lemma showing `G.blairLE A (G A)` for a Plott function `G`. -/
theorem IsPlott.self_blairLE_apply {G : ChoiceFunction C} (hG : G.IsPlott) (A : Set C) :
    G.blairLE A (G A) :=
  hG.blairLE_iff_apply_union_eq.mpr (by rw [Set.union_comm, ← hG A A, Set.union_self, hG.idem A])

/-- Transitivity of the Blair hyper-relation `G.blairLE` for a Plott function `G`. -/
theorem IsPlott.blairLE_trans {G : ChoiceFunction C} (hG : G.IsPlott) {A B D : Set C}
    (hAB : G.blairLE A B) (hBD : G.blairLE B D) : G.blairLE A D :=
  hG.blairLE_iff_closureSet_subset.mpr
    ((hG.blairLE_iff_closureSet_subset.mp hAB).trans
      (hG.blairLE_iff_closureSet_subset.mp hBD))

/-- For a Plott function `G`, the Blair hyper-relation `G.blairLE` is a preorder on `Set C`. -/
theorem IsPlott.isPreorder_blairLE {G : ChoiceFunction C} (hG : G.IsPlott) :
    IsPreorder (Set C) G.blairLE where
  refl := G.blairLE_refl
  trans _ _ _ := hG.blairLE_trans

/-- Arbitrary indexed unions preserve upper bounds under the Blair hyper-preorder `G.blairLE`. -/
theorem IsPlott.iUnion_blairLE {ι : Sort*} {G : ChoiceFunction C} (hG : G.IsPlott)
    {X : ι → Set C} {Y : Set C} (h : ∀ i, G.blairLE (X i) Y) :
    G.blairLE (⋃ i, X i) Y :=
  hG.blairLE_iff_subset_closureSet.mpr
    (Set.iUnion_subset fun i ↦ hG.blairLE_iff_subset_closureSet.mp (h i))

/-- Binary unions preserve upper bounds under the Blair hyper-preorder `G.blairLE`. -/
theorem IsPlott.union_blairLE {G : ChoiceFunction C} (hG : G.IsPlott) {A B Y : Set C}
    (hA : G.blairLE A Y) (hB : G.blairLE B Y) :
    G.blairLE (A ∪ B) Y :=
  hG.blairLE_iff_subset_closureSet.mpr
    (Set.union_subset (hG.blairLE_iff_subset_closureSet.mp hA)
      (hG.blairLE_iff_subset_closureSet.mp hB))

end BlairPreorder

end ChoiceFunction

/-! ### Counterexample to the Naive Lower Bound in the Closure Interval -/

/-- On the two-contract set `Bool`, the single-valued Plott function `maxChoice (· < ·)` admits
subsets `X = Set.univ` and `Y = {true}` with `G Y = G X` and `Y ⊆ G.closureSet X`, while
`¬ X ⊆ Y`. -/
theorem exists_plott_apply_eq_not_subset :
    ∃ G : ChoiceFunction Bool, G.IsPlott ∧ G.IsSingleValued ∧
      ∃ X Y : Set Bool, G Y = G X ∧ Y ⊆ G.closureSet X ∧ ¬ X ⊆ Y := by
  have hNoeth : IsNoetherianOrder (· < · : Bool → Bool → Prop) :=
    isNoetherianOrder_lt_iff_wellFoundedGT.mpr inferInstance
  let G : ChoiceFunction Bool := maxChoice (· < ·)
  refine ⟨G, hNoeth.isPlott_maxChoice, hNoeth.isSingleValued_maxChoice, Set.univ, {true}, ?_⟩
  have hGX : G Set.univ = {true} := by ext b; cases b <;> simp [G]
  have hGY : G {true} = {true} := by ext b; cases b <;> simp [G]
  refine ⟨hGY.trans hGX.symm,
    (hNoeth.isPlott_maxChoice.apply_eq_iff_subset_closureSet.mp (hGY.trans hGX.symm)).2,
    fun hsub ↦ ?_⟩
  have hmem : false ∈ ({true} : Set Bool) := hsub (Set.mem_univ false)
  simp at hmem

end Papers.arxiv_2108_06786
