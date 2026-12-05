module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Boros, Péter Tóth, "Interval chains
   and completeness in ultrapowers of ordered sets", arXiv:2109.09457 (v1),
   https://arxiv.org/abs/2109.09457. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Order.Hom.Basic

/-!
# Free Ultrafilters and Ultrapowers of Ordered Sets

This module formalizes Section 3.1 and Section 3.2 of Zoltán Boros and Péter Tóth, *"Interval
chains and completeness in ultrapowers of ordered sets"* (`arXiv:2109.09457v1`). It bridges the
paper's free ultrafilter definition on infinite index sets to Mathlib's `Ultrafilter` and
`Filter.cofinite`, proves the existence of a free ultrafilter containing a given infinite subset via
the Fréchet filter extension argument, and equips the canonical germ ultrapower
`Filter.Germ (U : Filter α) T` with its linear order, constant order embedding, and order-dual
isomorphism.

## Main declarations

* `Papers.arxiv_2109_09457.IsFreeUltrafilter`: predicate asserting that every element of an
  `Ultrafilter J` is infinite, together with `isFreeUltrafilter_iff_le_cofinite` and
  `isFreeUltrafilter_iff_isPaperUltrafilterOn`.
* `Papers.arxiv_2109_09457.exists_freeUltrafilter_mem`: every infinite subset `K ⊆ J` of an
  infinite set `J` belongs to some free ultrafilter on `J` (via the Fréchet filter `Filter.cofinite`
  and `Filter.cofinite ⊓ Filter.principal K`).
* `Papers.arxiv_2109_09457.exists_freeUltrafilter_nat`: existence of a free ultrafilter on `ℕ`.
* `Papers.arxiv_2109_09457.germLinearOrder` and `instLinearOrderGerm`: linear order on the
  ultrapower `Filter.Germ (U : Filter α) T` of a linear order `T`, extending
  `Filter.Germ.instPartialOrder` without typeclass diamonds.
* `Papers.arxiv_2109_09457.germConstOrderEmbedding` and
  `Papers.arxiv_2109_09457.germOrderDualOrderIso`: canonical embedding of `T` as constant germs
  and order isomorphism commuting `Filter.Germ` with `OrderDual`.

## Source correspondence

* `main.tex` (`arXiv:2109.09457v1`):
  - Section 3.1, Definition 5 (``, `main.tex:350-372`): `IsFreeUltrafilter`,
    `IsPaperFilterOn`, `IsPaperUltrafilterOn`, `isFreeUltrafilter_iff_isPaperUltrafilterOn`.
  - Section 3.1, Theorem 1 (``, `main.tex:387-434`): `exists_freeUltrafilter_mem`.
  - Section 3.1, Corollary (`main.tex:436-437`): `exists_freeUltrafilter_nat`.
  - Section 3.2, Proposition 1 (`main.tex:469-529`): `germSetoid_rel_iff`, `germ_coe_le_iff`,
    `germ_coe_lt_iff`, `germLinearOrder`, `instLinearOrderGerm`, `instNonemptyGerm`.
  - Section 1 (`main.tex:171-174`): `germConstOrderEmbedding`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_09457

section FreeUltrafilter

/-- An ultrafilter `U` on `J` is *free* (nonprincipal) if every set belonging to `U` is infinite. -/
def IsFreeUltrafilter {J : Type*} (U : Ultrafilter J) : Prop :=
  ∀ K ∈ U, K.Infinite

/-- Definitional unfolding of `IsFreeUltrafilter`. -/
theorem isFreeUltrafilter_def {J : Type*} (U : Ultrafilter J) :
    IsFreeUltrafilter U ↔ ∀ K ∈ U, K.Infinite :=
  Iff.rfl

/-- An ultrafilter `U` on `J` is free if and only if no finite subset belongs to `U`. -/
theorem isFreeUltrafilter_iff_not_finite_mem {J : Type*} (U : Ultrafilter J) :
    IsFreeUltrafilter U ↔ ∀ K : Set J, K.Finite → K ∉ U := by
  constructor
  · intro hU K hfin hmem
    exact hU K hmem hfin
  · intro h K hmem hfin
    exact h K hfin hmem

/-- An ultrafilter `U` on `J` is free if and only if `(U : Filter J) ≤ Filter.cofinite`. -/
theorem isFreeUltrafilter_iff_le_cofinite {J : Type*} (U : Ultrafilter J) :
    IsFreeUltrafilter U ↔ (U : Filter J) ≤ Filter.cofinite := by
  rw [isFreeUltrafilter_iff_not_finite_mem]
  constructor
  · intro h S hS
    have hfin : Sᶜ.Finite := hS
    by_contra hnot
    have hcompl : Sᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hnot
    exact h Sᶜ hfin hcompl
  · intro hle K hfin hmem
    have hcompl : Kᶜ ∈ (U : Filter J) := hle hfin.compl_mem_cofinite
    exact Filter.compl_notMem hmem hcompl

/-- Mathlib's `Filter.hyperfilter J` on any infinite type `J` is a free ultrafilter. -/
theorem isFreeUltrafilter_hyperfilter (J : Type*) [Infinite J] :
    IsFreeUltrafilter (Filter.hyperfilter J) :=
  (isFreeUltrafilter_iff_le_cofinite _).mpr Filter.hyperfilter_le_cofinite

/-- Explicit set-family filter predicate on `J`: nonempty, upward closed, closed under finite
intersections, and containing only infinite sets. -/
def IsPaperFilterOn {J : Type*} (ℱ : Set (Set J)) : Prop :=
  ℱ.Nonempty ∧
  (∀ K L : Set J, K ∈ ℱ → K ⊆ L → L ∈ ℱ) ∧
  (∀ K L : Set J, K ∈ ℱ → L ∈ ℱ → K ∩ L ∈ ℱ) ∧
  (∀ K ∈ ℱ, K.Infinite)

/-- Explicit set-family ultrafilter predicate on `J`: a free filter satisfying the subset/complement
dichotomy. -/
def IsPaperUltrafilterOn {J : Type*} (𝒰 : Set (Set J)) : Prop :=
  IsPaperFilterOn 𝒰 ∧ ∀ K : Set J, K ∈ 𝒰 ∨ Kᶜ ∈ 𝒰

/-- An `Ultrafilter J` satisfies `IsFreeUltrafilter U` if and only if its underlying collection of
sets satisfies `IsPaperUltrafilterOn`. -/
theorem isFreeUltrafilter_iff_isPaperUltrafilterOn {J : Type*} (U : Ultrafilter J) :
    IsFreeUltrafilter U ↔ IsPaperUltrafilterOn U.sets := by
  refine ⟨fun hU ↦ ⟨⟨⟨Set.univ, U.univ_mem⟩, ?_, ?_, hU⟩, fun K ↦ U.mem_or_compl_mem K⟩,
    fun h ↦ h.1.2.2.2⟩
  · intro K L hK hKL
    exact Filter.mem_of_superset hK hKL
  · intro K L hK hL
    exact Filter.inter_mem hK hL

/-- Existence of a free ultrafilter containing a given infinite subset `K ⊆ J`, constructed by
extending the Fréchet filter `Filter.cofinite` together with `K`. -/
theorem exists_freeUltrafilter_mem {J : Type*} {K : Set J} (hK : K.Infinite) :
    ∃ U : Ultrafilter J, IsFreeUltrafilter U ∧ K ∈ U := by
  let ℳ : Filter J := Filter.cofinite ⊓ Filter.principal K
  have hM_neBot : Filter.NeBot ℳ := by
    rw [Filter.neBot_iff]
    intro hbot
    have hempty : (∅ : Set J) ∈ ℳ := hbot ▸ Filter.empty_mem_iff_bot.mpr rfl
    rw [Filter.mem_inf_principal] at hempty
    have hcompl_eq : {y : J | y ∈ K → y ∈ (∅ : Set J)}ᶜ = K := by
      ext y
      simp
    have hK_fin : K.Finite := hcompl_eq ▸ hempty
    exact hK hK_fin
  rcases Ultrafilter.exists_le ℳ with ⟨U, hUM⟩
  refine ⟨U, (isFreeUltrafilter_iff_le_cofinite U).mpr (hUM.trans inf_le_left), ?_⟩
  exact (hUM.trans inf_le_right) (Filter.mem_principal_self K)

/-- There exists a free ultrafilter on `ℕ`. -/
theorem exists_freeUltrafilter_nat :
    ∃ U : Ultrafilter ℕ, IsFreeUltrafilter U := by
  rcases exists_freeUltrafilter_mem (Set.infinite_univ (α := ℕ)) with ⟨U, hU, _⟩
  exact ⟨U, hU⟩

end FreeUltrafilter

section UltrapowerOrder

/-- Equivalence in `Filter.germSetoid (U : Filter α) T` unfolds to `{i | a i = b i} ∈ U`. -/
theorem germSetoid_rel_iff {α T : Type*} (U : Ultrafilter α) (a b : α → T) :
    (Filter.germSetoid (U : Filter α) T).r a b ↔ {i : α | a i = b i} ∈ U :=
  Iff.rfl

/-- Order comparison of sequence germs `(a : Filter.Germ (U : Filter α) T) ≤ b` unfolds to
`{i | a i ≤ b i} ∈ U`. -/
theorem germ_coe_le_iff {α T : Type*} [Preorder T] (U : Ultrafilter α) (a b : α → T) :
    (a : Filter.Germ (U : Filter α) T) ≤ (b : Filter.Germ (U : Filter α) T) ↔
      {i : α | a i ≤ b i} ∈ U :=
  Iff.rfl

/-- Strict order comparison of sequence germs `(a : Filter.Germ (U : Filter α) T) < b` unfolds to
`{i | a i < b i} ∈ U`. -/
theorem germ_coe_lt_iff {α T : Type*} [LinearOrder T] (U : Ultrafilter α) (a b : α → T) :
    (a : Filter.Germ (U : Filter α) T) < (b : Filter.Germ (U : Filter α) T) ↔
      {i : α | a i < b i} ∈ U := by
  rw [lt_iff_le_and_ne, germ_coe_le_iff, ne_eq, Filter.Germ.coe_eq]
  change ({i : α | a i ≤ b i} ∈ U ∧ {i : α | a i = b i} ∉ U) ↔ {i : α | a i < b i} ∈ U
  constructor
  · rintro ⟨hle, hne⟩
    have hunion : {i : α | a i ≤ b i} ⊆ {i : α | a i < b i} ∪ {i : α | a i = b i} := by
      intro i hi
      rcases lt_or_eq_of_le hi with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr heq
    have hmem_union : {i : α | a i < b i} ∪ {i : α | a i = b i} ∈ U :=
      Filter.mem_of_superset hle hunion
    rcases (Ultrafilter.union_mem_iff).mp hmem_union with hlt | heq
    · exact hlt
    · exact False.elim (hne heq)
  · intro hlt
    refine ⟨Filter.mem_of_superset hlt fun i hi ↦ le_of_lt hi, fun heq ↦ ?_⟩
    have hinter : {i : α | a i < b i} ∩ {i : α | a i = b i} ∈ U := Filter.inter_mem hlt heq
    rcases Filter.nonempty_of_mem hinter with ⟨i, hi1, hi2⟩
    exact (ne_of_lt hi1) hi2

/-- The ultrapower `Filter.Germ (U : Filter α) T` of a nonempty type `T` is nonempty. -/
scoped instance instNonemptyGerm {α T : Type*} (U : Ultrafilter α) [Nonempty T] :
    Nonempty (Filter.Germ (U : Filter α) T) :=
  let ⟨t⟩ := ‹Nonempty T›
  ⟨(t : Filter.Germ (U : Filter α) T)⟩

/-- Linear order on the ultrapower `Filter.Germ (U : Filter α) T` of a linear order `T` along an
ultrafilter `U`, extending `Filter.Germ.instPartialOrder` without diamonds. -/
@[expose, instance_reducible]
noncomputable def germLinearOrder {α T : Type*} (U : Ultrafilter α) [LinearOrder T] :
    LinearOrder (Filter.Germ (U : Filter α) T) := by
  classical
  exact {
    Filter.Germ.instPartialOrder with
    le_total := fun x y ↦ by
      refine Filter.Germ.inductionOn₂ x y fun a b ↦ ?_
      have huniv : {i : α | a i ≤ b i} ∪ {i : α | b i ≤ a i} = Set.univ := by
        ext i
        simp [le_total]
      have hmem : {i : α | a i ≤ b i} ∪ {i : α | b i ≤ a i} ∈ U := by
        rw [huniv]
        exact U.univ_mem
      exact (Ultrafilter.union_mem_iff).mp hmem
    toDecidableLE := Classical.decRel _
    min := fun x y ↦ if x ≤ y then x else y
    max := fun x y ↦ if x ≤ y then y else x
    min_def := fun _ _ ↦ rfl
    max_def := fun _ _ ↦ rfl
  }

/-- Scoped `LinearOrder` instance on `Filter.Germ (U : Filter α) T` for an ultrafilter `U`. -/
noncomputable scoped instance instLinearOrderGerm {α T : Type*} (U : Ultrafilter α)
    [LinearOrder T] : LinearOrder (Filter.Germ (U : Filter α) T) :=
  germLinearOrder U

/-- Canonical order embedding sending `t : T` to the constant germ
`(t : Filter.Germ (U : Filter α) T)`. -/
@[expose]
def germConstOrderEmbedding {α T : Type*} (U : Ultrafilter α) [LinearOrder T] :
    T ↪o Filter.Germ (U : Filter α) T where
  toFun t := (t : Filter.Germ (U : Filter α) T)
  inj' _ _ hab := Filter.Germ.const_inj.mp hab
  map_rel_iff' := Filter.Germ.const_le_iff

/-- Evaluation of `germConstOrderEmbedding`. -/
@[simp]
theorem germConstOrderEmbedding_apply {α T : Type*} (U : Ultrafilter α) [LinearOrder T] (t : T) :
    germConstOrderEmbedding U t = (t : Filter.Germ (U : Filter α) T) :=
  rfl

/-- Canonical order isomorphism between the ultrapower of `Tᵒᵈ` and the order dual of the
ultrapower of `T`. -/
@[expose]
def germOrderDualOrderIso {α T : Type*} (U : Ultrafilter α) [LinearOrder T] :
    Filter.Germ (U : Filter α) Tᵒᵈ ≃o (Filter.Germ (U : Filter α) T)ᵒᵈ where
  toFun x := OrderDual.toDual (x.map OrderDual.ofDual)
  invFun y := (OrderDual.ofDual y).map OrderDual.toDual
  left_inv x := Filter.Germ.inductionOn x fun _ ↦ rfl
  right_inv y := by
    have h : ((OrderDual.ofDual y).map OrderDual.ofDual).map OrderDual.toDual =
        OrderDual.ofDual y :=
      Filter.Germ.inductionOn (OrderDual.ofDual y) fun _ ↦ rfl
    exact congrArg OrderDual.toDual h
  map_rel_iff' {x y} := by
    refine Filter.Germ.inductionOn₂ x y fun a b ↦ ?_
    rfl

/-- Evaluation of `germOrderDualOrderIso` on sequence germs. -/
@[simp]
theorem germOrderDualOrderIso_coe {α T : Type*} (U : Ultrafilter α) [LinearOrder T]
    (a : α → Tᵒᵈ) :
    germOrderDualOrderIso U (a : Filter.Germ (U : Filter α) Tᵒᵈ) =
      OrderDual.toDual ((fun i ↦ OrderDual.ofDual (a i)) : Filter.Germ (U : Filter α) T) := by
  change OrderDual.toDual ((a : Filter.Germ (U : Filter α) Tᵒᵈ).map OrderDual.ofDual) = _
  rfl

end UltrapowerOrder

end Papers.arxiv_2109_09457
