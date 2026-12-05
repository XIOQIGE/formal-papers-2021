module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Axenovich, Christian Winter, "Poset
   Ramsey numbers: large Boolean lattice versus a fixed poset", arXiv:2110.07648,
   https://arxiv.org/abs/2110.07648. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07648.FactorialShrub
public import Papers.arxiv_2110_07648.StructureAndShift

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Random Frameworks and Colorings with Many Blue $\mathcal{Y}$-Shrubs

This module formalizes Section 4 of Maria Axenovich and Christian Winter,
*Poset Ramsey numbers: large Boolean lattice versus a fixed poset* (`arXiv:2110.07648`):

1. **Up-tree structure of factorial trees and $\mathcal{Y}$-shrubs**:
   `Papers.arxiv_2110_07648.FactorialTree β` is an up-tree
   (`Papers.arxiv_2110_07648.isUpTree_factorialTree`), hence every $\mathcal{Y}$-shrub
   (`Papers.arxiv_2110_07648.IsShrub` or `Papers.arxiv_2110_07648.IsShrubOn`) is an up-tree
   (`Papers.arxiv_2110_07648.IsShrub.isUpTree`, `Papers.arxiv_2110_07648.IsShrubOn.isUpTree`).
2. **$\mathcal{Y}$-frameworks, shifted shrubs, and Claim 3**:
   `Papers.arxiv_2110_07648.ShrubFramework Y` packages a partition $(Y, A, Z)$ of a finite ground
   type together with a subset $X \subseteq Z$; translating a $\mathcal{Y}$-shrub in
   $\mathcal{Q}(A \cup Y)$ by uniting with $X$ yields a $\mathcal{Y}$-shrub in `Finset α`
   (`Papers.arxiv_2110_07648.ShrubFramework.isShrubOn_image_union`), and mutual non-containment
   $X_1 \cap Z_2 \not\subseteq X_2$, $X_2 \cap Z_1 \not\subseteq X_1$ implies subposet independence
   (`Papers.arxiv_2110_07648.indepSubposets_shiftedShrub`,
   `Papers.arxiv_2110_07648.ShrubFramework.indepSubposets_image_union`).
3. **Pure finite-counting existence of pairwise non-contained $\mathcal{Y}$-frameworks (Claims 1–2
   combined)**: exact count `3 ^ D.card` of ordered comparable subset pairs in `D.powerset`
   (`Papers.arxiv_2110_07648.card_filter_subset_powerset_product`), exact product-space identity
   `4 ^ |Z i₁ ∩ Z i₂| * |{ω | ω i₁ ∩ Z i₂ ⊆ ω i₂}| = 3 ^ |Z i₁ ∩ Z i₂| * |Ω|`
   (`Papers.arxiv_2110_07648.card_filter_inter_subset_powerset_pi`), union-bound existence criterion
   (`Papers.arxiv_2110_07648.exists_subset_and_forall_not_inter_subset`), and concrete framework
   family existence for $k \le \frac{10}{216}\frac{N}{\ln N}$
   (`Papers.arxiv_2110_07648.exists_shrubFramework_family_not_inter_subset`).
4. **Blue-shrub Boolean lattice coloring (`\label{thm_LB}`)**: coloring the union of pairwise
   independent $\mathcal{Y}$-shrubs blue (`false`) and all remaining vertices red (`true`) avoids
   blue copies of $\Lambda = \mathrm{FanPoset}\,2$ while realizing a blue $\mathcal{Y}$-shrub for
   every $k$-subset $\mathcal{Y} \subseteq \mathrm{Fin}\,N$
   (`Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_of_pairwise_indep_isShrubOn`,
   `Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn_of_le`,
   `Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn`).

## Main declarations

- `Papers.arxiv_2110_07648.isUpTree_factorialTree`, `Papers.arxiv_2110_07648.IsShrub.isUpTree`,
  `Papers.arxiv_2110_07648.IsShrubOn.isUpTree`: up-tree property of factorial trees and
  $\mathcal{Y}$-shrubs.
- `Papers.arxiv_2110_07648.ShrubFramework`, `Papers.arxiv_2110_07648.ShrubFramework.ofCompl`,
  `Papers.arxiv_2110_07648.ShrubFramework.Z_eq_compl`,
  `Papers.arxiv_2110_07648.ShrubFramework.disjoint_X_A_union_Y`,
  `Papers.arxiv_2110_07648.ShrubFramework.card_Z`,
  `Papers.arxiv_2110_07648.ShrubFramework.isShrubOn_image_union`,
  `Papers.arxiv_2110_07648.ShrubFramework.subset_and_disjoint_of_mem_image_union`,
  `Papers.arxiv_2110_07648.indepSubposets_shiftedShrub`,
  `Papers.arxiv_2110_07648.ShrubFramework.indepSubposets_image_union`: $\mathcal{Y}$-frameworks,
  shifted $\mathcal{Y}$-shrubs, and Claim 3 independence.
- `Papers.arxiv_2110_07648.card_filter_subset_powerset_product`,
  `Papers.arxiv_2110_07648.card_filter_inter_subset_powerset_pi`,
  `Papers.arxiv_2110_07648.exists_subset_and_forall_not_inter_subset`,
  `Papers.arxiv_2110_07648.exists_shrubFramework_family_not_inter_subset`: exact finite-counting
  probabilistic existence of pairwise non-contained $\mathcal{Y}$-frameworks.
- `Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_of_pairwise_indep_isShrubOn`,
  `Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn_of_le`,
  `Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn`,
  `Papers.arxiv_2110_07648.exists_nontrivial_coloring_no_blue_fanPoset_hasMonoShrubOn`:
  $\Lambda$-free blue coloring with blue $\mathcal{Y}$-shrubs for all
  $\mathcal{Y} \in \binom{[N]}{k}$ and joint non-vacuity.

## Source correspondence

Corresponds to `Ramsey_Qn_V-preprint.tex` (Section 4,
`\label{sec_random}`, lines 900–1007):
- Line 1003 (shrubs are up-trees): `Papers.arxiv_2110_07648.isUpTree_factorialTree`,
  `Papers.arxiv_2110_07648.IsShrub.isUpTree`, `Papers.arxiv_2110_07648.IsShrubOn.isUpTree`.
- Section 4, lines 921–926 ($\mathcal{Y}$-frameworks) and lines 979–983 (shifted shrubs):
  `Papers.arxiv_2110_07648.ShrubFramework`, `Papers.arxiv_2110_07648.ShrubFramework.ofCompl`,
  `Papers.arxiv_2110_07648.ShrubFramework.Z_eq_compl`,
  `Papers.arxiv_2110_07648.ShrubFramework.isShrubOn_image_union`,
  `Papers.arxiv_2110_07648.ShrubFramework.subset_and_disjoint_of_mem_image_union`.
- Section 4, Claim 3 (lines 985–990): `Papers.arxiv_2110_07648.indepSubposets_shiftedShrub`,
  `Papers.arxiv_2110_07648.ShrubFramework.indepSubposets_image_union`.
- Section 4, Claims 1–2 & lines 928–977 (existence of pairwise non-contained
  $\mathcal{Y}$-frameworks):
  `Papers.arxiv_2110_07648.card_filter_subset_powerset_product`,
  `Papers.arxiv_2110_07648.card_filter_inter_subset_powerset_pi`,
  `Papers.arxiv_2110_07648.exists_subset_and_forall_not_inter_subset`,
  `Papers.arxiv_2110_07648.exists_shrubFramework_family_not_inter_subset`.
- `\label{thm_LB}` (lines 904–908 & 993–1006):
  `Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_of_pairwise_indep_isShrubOn`,
  `Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn_of_le`,
  `Papers.arxiv_2110_07648.exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn`.
-/

@[expose] public section

namespace Papers.arxiv_2110_07648

open Order

/-! ### 1. Up-Tree Structure of Factorial Trees and $\mathcal{Y}$-Shrubs -/

section ShrubUpTree

/-- Every factorial tree `FactorialTree β` is an up-tree: `⊥` is its unique minimal element and
every principal lower interval `Set.Iic s` is a chain. -/
theorem isUpTree_factorialTree (β : Type*) : IsUpTree (FactorialTree β) :=
  isUpTree_iff.mpr ⟨existsUnique_isMin_factorialTree β, isChain_Iic_factorialTree⟩

/-- Every `Y`-shrub `P` in `↥(X ∪ Y).powerset` is an up-tree. -/
theorem IsShrub.isUpTree {α : Type*} [DecidableEq α] {X Y : Finset α}
    {P : Set ↥(X ∪ Y).powerset} (hP : IsShrub X Y P) : IsUpTree ↥P := by
  obtain ⟨τ, -, rfl⟩ := isShrub_iff.mp hP
  exact (OrderIso.isUpTree_iff τ.orderIso).mp (isUpTree_factorialTree ↥Y)

/-- Every `Y`-shrub `P` in `Finset α` (`IsShrubOn Y P`) is an up-tree. -/
theorem IsShrubOn.isUpTree {α : Type*} [DecidableEq α] {Y : Finset α}
    {P : Set (Finset α)} (hP : IsShrubOn Y P) : IsUpTree ↥P := by
  obtain ⟨τ, -, rfl⟩ := isShrubOn_iff.mp hP
  exact (OrderIso.isUpTree_iff τ.orderIso).mp (isUpTree_factorialTree ↥Y)

end ShrubUpTree

/-! ### 2. $\mathcal{Y}$-Frameworks, Shifted Shrubs, and Claim 3 -/

section ShrubFramework

/-- A `Y`-framework on a finite ground type `α`: finite subsets `A, Z, X : Finset α` such that
`Y`, `A`, and `Z` are pairwise disjoint with `Y ∪ A ∪ Z = Finset.univ`, and `X ⊆ Z`. -/
@[ext]
structure ShrubFramework {α : Type*} [Fintype α] [DecidableEq α] (Y : Finset α) where
  /-- Auxiliary ground subset `A` paired with `Y` to host an unshifted `Y`-shrub. -/
  A : Finset α
  /-- Complement `Z` of `Y ∪ A` inside `Finset.univ`. -/
  Z : Finset α
  /-- Translation subset `X ⊆ Z` added to every vertex of the unshifted `Y`-shrub. -/
  X : Finset α
  /-- Disjointness of `Y` and `A`. -/
  disjoint_Y_A : Disjoint Y A
  /-- Disjointness of `Y` and `Z`. -/
  disjoint_Y_Z : Disjoint Y Z
  /-- Disjointness of `A` and `Z`. -/
  disjoint_A_Z : Disjoint A Z
  /-- Partition identity `Y ∪ A ∪ Z = Finset.univ`. -/
  union_eq_univ : Y ∪ A ∪ Z = Finset.univ
  /-- Containment `X ⊆ Z`. -/
  X_subset_Z : X ⊆ Z

namespace ShrubFramework

section Basic

variable {α : Type*} [Fintype α] [DecidableEq α] {Y : Finset α}

/-- Canonical constructor building a `ShrubFramework Y` from `A` disjoint from `Y` and
`X ⊆ Finset.univ \ (Y ∪ A)`, setting `Z := Finset.univ \ (Y ∪ A)`. -/
def ofCompl (A X : Finset α) (hYA : Disjoint Y A)
    (hX : X ⊆ Finset.univ \ (Y ∪ A)) : ShrubFramework Y where
  A := A
  Z := Finset.univ \ (Y ∪ A)
  X := X
  disjoint_Y_A := hYA
  disjoint_Y_Z := Finset.disjoint_sdiff.mono_left Finset.subset_union_left
  disjoint_A_Z := Finset.disjoint_sdiff.mono_left Finset.subset_union_right
  union_eq_univ := Finset.union_sdiff_of_subset (Finset.subset_univ (Y ∪ A))
  X_subset_Z := hX

@[simp, grind =]
lemma ofCompl_A (A X : Finset α) (hYA : Disjoint Y A) (hX : X ⊆ Finset.univ \ (Y ∪ A)) :
    (ofCompl A X hYA hX).A = A := rfl

@[simp, grind =]
lemma ofCompl_Z (A X : Finset α) (hYA : Disjoint Y A) (hX : X ⊆ Finset.univ \ (Y ∪ A)) :
    (ofCompl A X hYA hX).Z = Finset.univ \ (Y ∪ A) := rfl

@[simp, grind =]
lemma ofCompl_X (A X : Finset α) (hYA : Disjoint Y A) (hX : X ⊆ Finset.univ \ (Y ∪ A)) :
    (ofCompl A X hYA hX).X = X := rfl

/-- Trivial `ShrubFramework Y` with `A = ∅`, `Z = Finset.univ \ Y`, and `X = ∅`. -/
instance instInhabited (Y : Finset α) : Inhabited (ShrubFramework Y) :=
  ⟨ofCompl ∅ ∅ (Finset.disjoint_empty_right Y) (Finset.empty_subset _)⟩

/-- In any `Y`-framework `F`, `F.Z` equals `Finset.univ \ (Y ∪ F.A)`. -/
theorem Z_eq_compl (F : ShrubFramework Y) : F.Z = Finset.univ \ (Y ∪ F.A) := by
  have hdisj : Disjoint (Y ∪ F.A) F.Z :=
    Finset.disjoint_union_left.mpr ⟨F.disjoint_Y_Z, F.disjoint_A_Z⟩
  ext x
  rw [Finset.mem_sdiff]
  refine ⟨fun hxZ ↦ ⟨Finset.mem_univ x, Finset.disjoint_right.mp hdisj hxZ⟩, fun ⟨hxU, hxYA⟩ ↦ ?_⟩
  rw [← F.union_eq_univ, Finset.mem_union] at hxU
  exact hxU.resolve_left hxYA

/-- In any `Y`-framework `F`, `F.Z` is disjoint from `F.A ∪ Y`. -/
theorem disjoint_Z_A_union_Y (F : ShrubFramework Y) : Disjoint F.Z (F.A ∪ Y) :=
  Finset.disjoint_union_right.mpr ⟨F.disjoint_A_Z.symm, F.disjoint_Y_Z.symm⟩

/-- In any `Y`-framework `F`, `F.X` is disjoint from `F.A ∪ Y`. -/
theorem disjoint_X_A_union_Y (F : ShrubFramework Y) : Disjoint F.X (F.A ∪ Y) :=
  F.disjoint_Z_A_union_Y.mono_left F.X_subset_Z

/-- Cardinality identity `|F.Z| = |α| - (|Y| + |F.A|)` for any `Y`-framework `F`. -/
theorem card_Z (F : ShrubFramework Y) :
    F.Z.card = Fintype.card α - (Y.card + F.A.card) := by
  rw [F.Z_eq_compl, Finset.card_sdiff_of_subset (Finset.subset_univ (Y ∪ F.A)),
    Finset.card_univ, Finset.card_union_of_disjoint F.disjoint_Y_A]

/-- Shifting a `Y`-shrub `P'` in `↥(F.A ∪ Y).powerset` along `F.X` produces a `Y`-shrub in
`Finset α` (`IsShrubOn Y`). -/
theorem isShrubOn_image_union {F : ShrubFramework Y} {P' : Set ↥(F.A ∪ Y).powerset}
    (hP' : IsShrub F.A Y P') :
    IsShrubOn Y ((fun u : ↥(F.A ∪ Y).powerset ↦ u.1 ∪ F.X) '' P') :=
  hP'.isShrubOn_image_union F.disjoint_X_A_union_Y

/-- Every vertex `U` obtained by translating a subset in `↥(F.A ∪ Y).powerset` by `F.X` contains
`F.X` and is disjoint from `F.Z \ F.X`. -/
theorem subset_and_disjoint_of_mem_image_union {F : ShrubFramework Y}
    {P' : Set ↥(F.A ∪ Y).powerset} {U : Finset α}
    (hU : U ∈ (fun u : ↥(F.A ∪ Y).powerset ↦ u.1 ∪ F.X) '' P') :
    F.X ⊆ U ∧ Disjoint (F.Z \ F.X) U := by
  obtain ⟨u, -, rfl⟩ := hU
  refine ⟨Finset.subset_union_right, Finset.disjoint_union_right.mpr ⟨?_, Finset.sdiff_disjoint⟩⟩
  exact (F.disjoint_Z_A_union_Y.mono_left Finset.sdiff_subset).mono_right
    (Finset.mem_powerset.mp u.2)

end Basic

end ShrubFramework

/-- If every `U ∈ P₁` contains `F₁.X` and avoids `F₁.Z \ F₁.X`, every `U ∈ P₂` contains `F₂.X`
and avoids `F₂.Z \ F₂.X`, and neither `F₁.X ∩ F₂.Z ⊆ F₂.X` nor `F₂.X ∩ F₁.Z ⊆ F₁.X` holds, then
`P₁` and `P₂` are independent subposets of `Finset α`. -/
theorem indepSubposets_shiftedShrub {α : Type*} [Fintype α] [DecidableEq α]
    {Y₁ Y₂ : Finset α} {F₁ : ShrubFramework Y₁} {F₂ : ShrubFramework Y₂}
    {P₁ P₂ : Set (Finset α)}
    (hP₁ : ∀ U ∈ P₁, F₁.X ⊆ U ∧ Disjoint (F₁.Z \ F₁.X) U)
    (hP₂ : ∀ U ∈ P₂, F₂.X ⊆ U ∧ Disjoint (F₂.Z \ F₂.X) U)
    (h₁₂ : ¬ F₁.X ∩ F₂.Z ⊆ F₂.X) (h₂₁ : ¬ F₂.X ∩ F₁.Z ⊆ F₁.X) :
    IndepSubposets P₁ P₂ := by
  rw [indepSubposets_iff]
  intro U₁ hU₁ U₂ hU₂ hcmp
  rcases hcmp with hsub | hsub
  · obtain ⟨z, hz, hzX₂⟩ := Finset.not_subset.mp h₁₂
    obtain ⟨hzX₁, hzZ₂⟩ := Finset.mem_inter.mp hz
    exact Finset.disjoint_left.mp (hP₂ U₂ hU₂).2 (Finset.mem_sdiff.mpr ⟨hzZ₂, hzX₂⟩)
      (hsub ((hP₁ U₁ hU₁).1 hzX₁))
  · obtain ⟨w, hw, hwX₁⟩ := Finset.not_subset.mp h₂₁
    obtain ⟨hwX₂, hwZ₁⟩ := Finset.mem_inter.mp hw
    exact Finset.disjoint_left.mp (hP₁ U₁ hU₁).2 (Finset.mem_sdiff.mpr ⟨hwZ₁, hwX₁⟩)
      (hsub ((hP₂ U₂ hU₂).1 hwX₂))

/-- Shifted subposets of two frameworks `F₁` and `F₂` satisfying `¬ F₁.X ∩ F₂.Z ⊆ F₂.X` and
`¬ F₂.X ∩ F₁.Z ⊆ F₁.X` are vertexwise incomparable (`IndepSubposets`). -/
theorem ShrubFramework.indepSubposets_image_union {α : Type*} [Fintype α] [DecidableEq α]
    {Y₁ Y₂ : Finset α} {F₁ : ShrubFramework Y₁} {F₂ : ShrubFramework Y₂}
    (P₁' : Set ↥(F₁.A ∪ Y₁).powerset) (P₂' : Set ↥(F₂.A ∪ Y₂).powerset)
    (h₁₂ : ¬ F₁.X ∩ F₂.Z ⊆ F₂.X) (h₂₁ : ¬ F₂.X ∩ F₁.Z ⊆ F₁.X) :
    IndepSubposets ((fun u : ↥(F₁.A ∪ Y₁).powerset ↦ u.1 ∪ F₁.X) '' P₁')
      ((fun u : ↥(F₂.A ∪ Y₂).powerset ↦ u.1 ∪ F₂.X) '' P₂') :=
  indepSubposets_shiftedShrub
    (fun _ hU ↦ F₁.subset_and_disjoint_of_mem_image_union hU)
    (fun _ hU ↦ F₂.subset_and_disjoint_of_mem_image_union hU) h₁₂ h₂₁

end ShrubFramework

/-! ### 3. Pure Finite-Counting Probabilistic Existence of Frameworks -/

section FiniteCountingFrameworks

private def comparablePowersetEquiv {α : Type*} [DecidableEq α] (D : Finset α) :
    {p : Finset α × Finset α // p ∈ (D.powerset ×ˢ D.powerset).filter fun p ↦ p.1 ⊆ p.2} ≃
      (↥D → Fin 3) where
  toFun p x := if x.1 ∈ p.1.1 then 2 else if x.1 ∈ p.1.2 then 1 else 0
  invFun g :=
    ⟨((D.attach.filter fun x ↦ g x = 2).image Subtype.val,
      (D.attach.filter fun x ↦ g x ≠ 0).image Subtype.val), by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro a ha
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
        exact x.2
      · intro a ha
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
        exact x.2
      · intro a ha
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        have hx2 : g x = 2 := (Finset.mem_filter.mp hx).2
        exact Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach D x, by omega⟩, rfl⟩⟩
  left_inv p := by
    obtain ⟨⟨S₁, S₂⟩, hp⟩ := p
    obtain ⟨hprod, hsub⟩ := Finset.mem_filter.mp hp
    obtain ⟨hS₁, hS₂⟩ := Finset.mem_product.mp hprod
    rw [Finset.mem_powerset] at hS₁ hS₂
    apply Subtype.ext; apply Prod.ext <;> ext a
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      refine ⟨fun ⟨x, hval, hxa⟩ ↦ ?_, fun ha₁ ↦ ⟨⟨a, hS₁ ha₁⟩, by simp [ha₁], rfl⟩⟩
      subst hxa
      by_cases ha₁ : x.1 ∈ S₁
      · exact ha₁
      · split_ifs at hval <;> contradiction
    · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      refine ⟨fun ⟨x, hval, hxa⟩ ↦ ?_, fun ha₂ ↦ ⟨⟨a, hS₂ ha₂⟩, ?_, rfl⟩⟩
      · subst hxa
        by_cases ha₁ : x.1 ∈ S₁
        · exact hsub ha₁
        · by_cases ha₂ : x.1 ∈ S₂
          · exact ha₂
          · simp [ha₁, ha₂] at hval
      · by_cases ha₁ : a ∈ S₁ <;> simp [ha₁, ha₂]
  right_inv g := by
    funext x
    have hmem2 : x.1 ∈ (D.attach.filter fun y ↦ g y = 2).image Subtype.val ↔ g x = 2 := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    have hmem0 : x.1 ∈ (D.attach.filter fun y ↦ g y ≠ 0).image Subtype.val ↔ g x ≠ 0 := by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    change (if x.1 ∈ (D.attach.filter fun y ↦ g y = 2).image Subtype.val then (2 : Fin 3)
      else if x.1 ∈ (D.attach.filter fun y ↦ g y ≠ 0).image Subtype.val then 1 else 0) = g x
    rcases (by omega : (g x).val = 0 ∨ (g x).val = 1 ∨ (g x).val = 2) with h0 | h1 | h2
    · have hgx : g x = 0 := Fin.ext h0
      simp [hmem2, hmem0, hgx]
    · have hgx : g x = 1 := Fin.ext h1
      simp [hmem2, hmem0, hgx]
    · have hgx : g x = 2 := Fin.ext h2
      simp [hmem2, hgx]

/-- For any finite set `D : Finset α`, exactly `3 ^ D.card` ordered pairs `(S₁, S₂)` of subsets of
`D` satisfy `S₁ ⊆ S₂`. -/
theorem card_filter_subset_powerset_product {α : Type*} [DecidableEq α] (D : Finset α) :
    ((D.powerset ×ˢ D.powerset).filter fun p ↦ p.1 ⊆ p.2).card = 3 ^ D.card := by
  rw [← Fintype.card_coe, Fintype.card_congr (comparablePowersetEquiv D), Fintype.card_fun,
    Fintype.card_fin, Fintype.card_coe]

private def powersetSplitEquiv {α : Type*} [DecidableEq α] {D Z : Finset α} (hDZ : D ⊆ Z) :
    ↥Z.powerset ≃ ↥D.powerset × ↥(Z \ D).powerset where
  toFun S :=
    (⟨S.1 ∩ D, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
     ⟨S.1 \ D, Finset.mem_powerset.mpr
       (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp S.2) le_rfl)⟩)
  invFun p :=
    ⟨p.1.1 ∪ p.2.1, Finset.mem_powerset.mpr (Finset.union_subset
      ((Finset.mem_powerset.mp p.1.2).trans hDZ)
      ((Finset.mem_powerset.mp p.2.2).trans Finset.sdiff_subset))⟩
  left_inv S := Subtype.ext <| Finset.ext fun a ↦ by
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun haS ↦ if haD : a ∈ D then Or.inl ⟨haS, haD⟩ else Or.inr ⟨haS, haD⟩⟩
  right_inv p := by
    obtain ⟨A, B⟩ := p
    have hAD : A.1 ⊆ D := Finset.mem_powerset.mp A.2
    have hBD : Disjoint B.1 D := Finset.disjoint_sdiff.symm.mono_left (Finset.mem_powerset.mp B.2)
    apply Prod.ext <;> apply Subtype.ext
    · change (A.1 ∪ B.1) ∩ D = A.1
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hAD,
        Finset.disjoint_iff_inter_eq_empty.mp hBD, Finset.union_empty]
    · change (A.1 ∪ B.1) \ D = B.1
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr hAD,
        Finset.empty_union, hBD.sdiff_eq_left]

private def piSplitTwoEquiv {ι : Type*} [DecidableEq ι] (β : ι → Type*) {i₁ i₂ : ι}
    (hne : i₁ ≠ i₂) :
    (∀ i, β i) ≃ β i₁ × β i₂ × (∀ j : {j : ι // j ≠ i₁ ∧ j ≠ i₂}, β j.1) where
  toFun ω := (ω i₁, ω i₂, fun j ↦ ω j.1)
  invFun p i :=
    if h1 : i = i₁ then h1 ▸ p.1
    else if h2 : i = i₂ then h2 ▸ p.2.1
    else p.2.2 ⟨i, ⟨h1, h2⟩⟩
  left_inv ω := by
    ext i
    by_cases h1 : i = i₁
    · subst h1; simp
    · by_cases h2 : i = i₂
      · subst h2; simp [h1]
      · simp [h1, h2]
  right_inv p := by
    obtain ⟨x₁, x₂, r⟩ := p
    refine Prod.ext (by simp) (Prod.ext (by simp [hne.symm]) ?_)
    ext ⟨j, hj₁, hj₂⟩
    simp [hj₁, hj₂]

private lemma inter_subset_iff_inter_inter {α : Type*} [DecidableEq α] {Z₁ Z₂ S₁ S₂ : Finset α}
    (hS₁ : S₁ ⊆ Z₁) :
    S₁ ∩ Z₂ ⊆ S₂ ↔ S₁ ∩ (Z₁ ∩ Z₂) ⊆ S₂ ∩ (Z₁ ∩ Z₂) := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨hxS₁, hxD⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_inter.mpr ⟨h (Finset.mem_inter.mpr ⟨hxS₁, (Finset.mem_inter.mp hxD).2⟩), hxD⟩
  · obtain ⟨hxS₁, hxZ₂⟩ := Finset.mem_inter.mp hx
    have hxD : x ∈ Z₁ ∩ Z₂ := Finset.mem_inter.mpr ⟨hS₁ hxS₁, hxZ₂⟩
    exact (Finset.mem_inter.mp (h (Finset.mem_inter.mpr ⟨hxS₁, hxD⟩))).1

/-- Exact counting identity on the uniform product configuration space
`Ω := ∀ i : ι, ↥(Z i).powerset`: for any two distinct indices `i₁ ≠ i₂` and
`D := Z i₁ ∩ Z i₂`, `4 ^ D.card` times the number of configurations `ω` with
`(ω i₁).1 ∩ Z i₂ ⊆ (ω i₂).1` equals `3 ^ D.card * Fintype.card Ω`. -/
theorem card_filter_inter_subset_powerset_pi {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (Z : ι → Finset α) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    4 ^ (Z i₁ ∩ Z i₂).card *
      (Finset.univ.filter fun ω : ∀ i, ↥(Z i).powerset ↦
        (ω i₁).1 ∩ Z i₂ ⊆ (ω i₂).1).card =
      3 ^ (Z i₁ ∩ Z i₂).card * Fintype.card (∀ i, ↥(Z i).powerset) := by
  let D : Finset α := Z i₁ ∩ Z i₂
  let Aux := ↥(Z i₁ \ D).powerset × ↥(Z i₂ \ D).powerset ×
    (∀ j : {j : ι // j ≠ i₁ ∧ j ≠ i₂}, ↥(Z j.1).powerset)
  let eSplit := piSplitTwoEquiv (fun i ↦ ↥(Z i).powerset) hne
  let e₁ := powersetSplitEquiv (D := D) (Z := Z i₁) Finset.inter_subset_left
  let e₂ := powersetSplitEquiv (D := D) (Z := Z i₂) Finset.inter_subset_right
  let rearrange : (↥D.powerset × ↥(Z i₁ \ D).powerset) ×
      (↥D.powerset × ↥(Z i₂ \ D).powerset) ×
      (∀ j : {j : ι // j ≠ i₁ ∧ j ≠ i₂}, ↥(Z j.1).powerset) ≃
      (↥D.powerset × ↥D.powerset) × Aux :=
    { toFun := fun ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, r⟩ ↦ ((a₁, a₂), (b₁, b₂, r))
      invFun := fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂, r⟩⟩ ↦ ((a₁, b₁), (a₂, b₂), r)
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ ↦ rfl }
  let eΩ : (∀ i, ↥(Z i).powerset) ≃ (↥D.powerset × ↥D.powerset) × Aux :=
    eSplit.trans ((Equiv.prodCongr e₁ (Equiv.prodCongr e₂ (Equiv.refl _))).trans rearrange)
  have hcard_Ω : Fintype.card (∀ i, ↥(Z i).powerset) = 4 ^ D.card * Fintype.card Aux := by
    rw [Fintype.card_congr eΩ, Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
      Finset.card_powerset]
    have h4 : 2 ^ D.card * 2 ^ D.card = 4 ^ D.card := by
      rw [← mul_pow]; norm_num
    rw [h4]
  let GoodPair := {p : ↥D.powerset × ↥D.powerset // p.1.1 ⊆ p.2.1}
  let eGoodPair : GoodPair ≃
      {p : Finset α × Finset α // p ∈ (D.powerset ×ˢ D.powerset).filter fun p ↦ p.1 ⊆ p.2} :=
    { toFun := fun ⟨⟨a₁, a₂⟩, h⟩ ↦
        ⟨(a₁.1, a₂.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a₁.2, a₂.2⟩, h⟩⟩
      invFun := fun ⟨⟨s₁, s₂⟩, h⟩ ↦
        ⟨(⟨s₁, (Finset.mem_product.mp (Finset.mem_filter.mp h).1).1⟩,
          ⟨s₂, (Finset.mem_product.mp (Finset.mem_filter.mp h).1).2⟩),
          (Finset.mem_filter.mp h).2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hcard_good : Fintype.card GoodPair = 3 ^ D.card := by
    rw [Fintype.card_congr eGoodPair, Fintype.card_coe, card_filter_subset_powerset_product]
  have hpred : ∀ ω : ∀ i, ↥(Z i).powerset,
      ((ω i₁).1 ∩ Z i₂ ⊆ (ω i₂).1) ↔ (eΩ ω).1.1.1 ⊆ (eΩ ω).1.2.1 := fun ω ↦
    inter_subset_iff_inter_inter (Finset.mem_powerset.mp (ω i₁).2)
  let eBad : {ω : ∀ i, ↥(Z i).powerset // (ω i₁).1 ∩ Z i₂ ⊆ (ω i₂).1} ≃ GoodPair × Aux :=
    { toFun := fun ω ↦ (⟨(eΩ ω.1).1, (hpred ω.1).mp ω.2⟩, (eΩ ω.1).2)
      invFun := fun y ↦ ⟨eΩ.symm (y.1.1, y.2), (hpred _).mpr (by simp [y.1.2])⟩
      left_inv := fun ω ↦ Subtype.ext (eΩ.symm_apply_apply ω.1)
      right_inv := fun y ↦ Prod.ext (Subtype.ext (by simp)) (by simp) }
  have hcard_bad :
      (Finset.univ.filter fun ω : ∀ i, ↥(Z i).powerset ↦ (ω i₁).1 ∩ Z i₂ ⊆ (ω i₂).1).card =
        3 ^ D.card * Fintype.card Aux := by
    rw [← Fintype.card_subtype, Fintype.card_congr eBad, Fintype.card_prod, hcard_good]
  change 4 ^ D.card * _ = 3 ^ D.card * _
  rw [hcard_bad, hcard_Ω]
  ring

/-- Finite-counting union-bound criterion: if every distinct pair `(i₁, i₂)` satisfies
`d ≤ (Z i₁ ∩ Z i₂).card` and `(Finset.univ.offDiag.card : ℝ) * (3 / 4) ^ d < 1`, then there exists
a choice of subsets `X i ⊆ Z i` such that `X i₁ ∩ Z i₂ ⊈ X i₂` for all `i₁ ≠ i₂`. -/
theorem exists_subset_and_forall_not_inter_subset {ι α : Type*} [Fintype ι]
    [DecidableEq α] (Z : ι → Finset α) {d : ℕ}
    (hd : ∀ i₁ i₂ : ι, i₁ ≠ i₂ → d ≤ (Z i₁ ∩ Z i₂).card)
    (hprob : ((Finset.univ : Finset ι).offDiag.card : ℝ) * ((3 : ℝ) / 4) ^ d < 1) :
    ∃ X : ι → Finset α, (∀ i, X i ⊆ Z i) ∧
      ∀ i₁ i₂ : ι, i₁ ≠ i₂ → ¬ X i₁ ∩ Z i₂ ⊆ X i₂ := by
  classical
  let Ω := ∀ i : ι, ↥(Z i).powerset
  have hΩ_nonempty : Nonempty Ω := ⟨fun i ↦ ⟨∅, Finset.empty_mem_powerset (Z i)⟩⟩
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let offDiag : Finset (ι × ι) := (Finset.univ : Finset ι).offDiag
  let Bad : ι × ι → Finset Ω := fun p ↦
    Finset.univ.filter fun ω : Ω ↦ (ω p.1).1 ∩ Z p.2 ⊆ (ω p.2).1
  have hBad_le : ∀ p ∈ offDiag,
      ((Bad p).card : ℝ) ≤ ((3 : ℝ) / 4) ^ d * (Fintype.card Ω : ℝ) := by
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hident : ((4 : ℝ) ^ (Z p.1 ∩ Z p.2).card) * ((Bad p).card : ℝ) =
        ((3 : ℝ) ^ (Z p.1 ∩ Z p.2).card) * (Fintype.card Ω : ℝ) := by
      exact_mod_cast card_filter_inter_subset_powerset_pi Z hne
    have h4_pos : (0 : ℝ) < (4 : ℝ) ^ (Z p.1 ∩ Z p.2).card := by positivity
    have hBad_eq : ((Bad p).card : ℝ) =
        ((3 : ℝ) / 4) ^ (Z p.1 ∩ Z p.2).card * (Fintype.card Ω : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, eq_div_iff h4_pos.ne']
      linarith
    rw [hBad_eq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (hd p.1 p.2 hne)) hΩ_pos.le
  have hunion_lt : ((offDiag.biUnion Bad).card : ℝ) < (Fintype.card Ω : ℝ) := by
    calc ((offDiag.biUnion Bad).card : ℝ)
        ≤ ((∑ p ∈ offDiag, (Bad p).card : ℕ) : ℝ) :=
          Nat.cast_le.mpr Finset.card_biUnion_le
      _ = ∑ p ∈ offDiag, ((Bad p).card : ℝ) := Nat.cast_sum offDiag _
      _ ≤ ∑ _p ∈ offDiag, (((3 : ℝ) / 4) ^ d * (Fintype.card Ω : ℝ)) :=
          Finset.sum_le_sum hBad_le
      _ = ((offDiag.card : ℝ) * ((3 : ℝ) / 4) ^ d) * (Fintype.card Ω : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ < 1 * (Fintype.card Ω : ℝ) := mul_lt_mul_of_pos_right hprob hΩ_pos
      _ = (Fintype.card Ω : ℝ) := one_mul _
  have hcard_lt : (offDiag.biUnion Bad).card < (Finset.univ : Finset Ω).card := by
    rw [Finset.card_univ]
    exact Nat.cast_lt.mp hunion_lt
  obtain ⟨ω, -, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨fun i ↦ (ω i).1, fun i ↦ Finset.mem_powerset.mp (ω i).2, fun i₁ i₂ hne hsub ↦ hω ?_⟩
  exact Finset.mem_biUnion.mpr
    ⟨(i₁, i₂), Finset.mem_offDiag.mpr ⟨Finset.mem_univ i₁, Finset.mem_univ i₂, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hsub⟩⟩

private lemma two_thirds_lt_log_two_and_lt_one :
    (2 : ℝ) / 3 < Real.log 2 ∧ Real.log 2 < 1 := by
  constructor
  · have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith [Real.exp_pos 1]
    have hlog := Real.log_lt_log (Real.exp_pos 2) hexp2
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  · have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hlog := Real.log_lt_log (by positivity) hexp1
    rwa [Real.log_exp] at hlog

private lemma quarter_lt_log_four_thirds : (1 : ℝ) / 4 < Real.log ((4 : ℝ) / 3) := by
  have hexp : Real.exp 1 < ((4 : ℝ) / 3) ^ 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlog := Real.log_lt_log (Real.exp_pos 1) hexp
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma logb_two_le_three_fourths_mul {y : ℝ} (hy : 0 ≤ y) :
    Real.logb 2 y ≤ (3 / 4 : ℝ) * y := by
  obtain ⟨hlog2_gt, hlog2_lt⟩ := two_thirds_lt_log_two_and_lt_one
  have hlog2_pos : 0 < Real.log 2 := by linarith
  rcases le_or_gt y 1 with hy1 | hy1
  · rcases eq_or_lt_of_le hy with rfl | hy_pos
    · simp
    · rw [Real.logb]
      exact (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hy hy1) hlog2_pos.le).trans
        (by positivity)
  · rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hy2_pos : 0 < y / 2 := by linarith
    have hsub := Real.log_le_sub_one_of_pos hy2_pos
    rw [Real.log_div (by linarith) two_ne_zero] at hsub
    nlinarith

private lemma choose_le_pow (N : ℕ) : ∀ k : ℕ, N.choose k ≤ N ^ k
  | 0 => by simp
  | k + 1 => by
    have hstep : N.choose (k + 1) ≤ N.choose k * N := by
      calc N.choose (k + 1)
          ≤ N.choose (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
        _ = N.choose k * (N - k) := Nat.choose_succ_right_eq N k
        _ ≤ N.choose k * N := Nat.mul_le_mul_left _ (Nat.sub_le N k)
    exact hstep.trans ( by rw [pow_succ]; exact Nat.mul_le_mul_right N (choose_le_pow N k))

private lemma exists_shrubFramework_family_of_ge_256 {N k : ℕ} (hN : 256 ≤ N)
    (hk : (k : ℝ) ≤ (10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ)) :
    let ℐ : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
    ∃ F : ∀ Y : ↥ℐ, ShrubFramework Y.1,
      (∀ Y : ↥ℐ,
        (k : ℝ) * max (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ))) 11 ≤
          ((F Y).A.card : ℝ)) ∧
      ∀ Y₁ Y₂ : ↥ℐ, Y₁ ≠ Y₂ → ¬ (F Y₁).X ∩ (F Y₂).Z ⊆ (F Y₂).X := by
  intro ℐ
  obtain ⟨hlog2_gt, -⟩ := two_thirds_lt_log_two_and_lt_one
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hN_real : (256 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_gt : (16 : ℝ) / 3 < Real.log (N : ℝ) := by
    have h256 : (2 : ℝ) ^ 8 ≤ (N : ℝ) := by norm_num at hN_real ⊢; linarith
    have hlog := Real.log_le_log (by positivity) h256
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hk_logN : (k : ℝ) * Real.log (N : ℝ) ≤ (10 / 216 : ℝ) * (N : ℝ) :=
    (le_div_iff₀ hlogN_pos).mp hk
  have hk_le_frac : (k : ℝ) ≤ (1 / 108 : ℝ) * (N : ℝ) := by
    have h1 : (16 / 3 : ℝ) * (k : ℝ) ≤ (k : ℝ) * Real.log (N : ℝ) :=
      mul_comm ((16 : ℝ) / 3) (k : ℝ) ▸
        mul_le_mul_of_nonneg_left hlogN_gt.le (Nat.cast_nonneg k)
    linarith
  let M : ℝ := max (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ))) 11
  have hM_nonneg : 0 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  have hkM_le : (k : ℝ) * M ≤ (35 / 288 : ℝ) * (N : ℝ) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_pos
      have hk_le_N : (k : ℝ) ≤ (N : ℝ) := by linarith
      let y : ℝ := Real.logb 2 (k : ℝ)
      have hy_nonneg : 0 ≤ y := div_nonneg (Real.log_nonneg hk1) hlog2_pos.le
      have hy_le : y ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) := by
        have hlk : y * Real.log 2 ≤ Real.log (N : ℝ) := by
          dsimp only [y, Real.logb]
          rw [div_mul_cancel₀ _ hlog2_pos.ne']
          exact Real.log_le_log (by positivity) hk_le_N
        nlinarith
      have hy_log : Real.logb 2 y ≤ (3 / 4 : ℝ) * y := logb_two_le_three_fourths_mul hy_nonneg
      have hM_bound : M ≤ (21 / 8 : ℝ) * Real.log (N : ℝ) :=
        max_le (by linarith) (by linarith)
      calc (k : ℝ) * M
          ≤ (k : ℝ) * ((21 / 8 : ℝ) * Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hM_bound (Nat.cast_nonneg k)
        _ = (21 / 8 : ℝ) * ((k : ℝ) * Real.log (N : ℝ)) := by ring
        _ ≤ (21 / 8 : ℝ) * ((10 / 216 : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hk_logN (by positivity)
        _ = (35 / 288 : ℝ) * (N : ℝ) := by ring
  let m : ℕ := ⌈(k : ℝ) * M⌉₊
  have hm_ge : (k : ℝ) * M ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < (k : ℝ) * M + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg k) hM_nonneg)
  have hkm_real : ((k + m : ℕ) : ℝ) < (3 / 20 : ℝ) * (N : ℝ) := by
    rw [Nat.cast_add]; linarith
  have h2km_le_N : 2 * (k + m) ≤ N := by
    have : ((2 * (k + m) : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp this
  have hkm_le_N : k + m ≤ N := by omega
  let d : ℕ := N - 2 * (k + m)
  have hd_real : (7 / 10 : ℝ) * (N : ℝ) ≤ (d : ℝ) := by
    have hd_eq : (d : ℝ) = (N : ℝ) - ((2 * (k + m) : ℕ) : ℝ) := Nat.cast_sub h2km_le_N
    rw [hd_eq]; push_cast at hkm_real ⊢; linarith
  have hA_exists : ∀ Y : ↥ℐ, ∃ A : Finset (Fin N), A ⊆ Finset.univ \ Y.1 ∧ A.card = m := by
    intro Y
    have hY_card : Y.1.card = k := (Finset.mem_powersetCard.mp Y.2).2
    refine Finset.exists_subset_card_eq ?_
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ Y.1), Finset.card_fin, hY_card]
    omega
  classical
  let A : ↥ℐ → Finset (Fin N) := fun Y ↦ (hA_exists Y).choose
  have hA_sub : ∀ Y : ↥ℐ, A Y ⊆ Finset.univ \ Y.1 := fun Y ↦ (hA_exists Y).choose_spec.1
  have hA_card : ∀ Y : ↥ℐ, (A Y).card = m := fun Y ↦ (hA_exists Y).choose_spec.2
  have hYA_disj : ∀ Y : ↥ℐ, Disjoint Y.1 (A Y) := fun Y ↦
    Finset.disjoint_sdiff.mono_right (hA_sub Y)
  let Z : ↥ℐ → Finset (Fin N) := fun Y ↦ Finset.univ \ (Y.1 ∪ A Y)
  have hZ_card : ∀ Y : ↥ℐ, (Z Y).card = N - (k + m) := by
    intro Y
    have hY_card : Y.1.card = k := (Finset.mem_powersetCard.mp Y.2).2
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin,
      Finset.card_union_of_disjoint (hYA_disj Y), hY_card, hA_card Y]
  have hd_inter : ∀ Y₁ Y₂ : ↥ℐ, Y₁ ≠ Y₂ → d ≤ (Z Y₁ ∩ Z Y₂).card := by
    intro Y₁ Y₂ _
    have hunion : (Z Y₁ ∪ Z Y₂).card ≤ N := by
      simpa [Finset.card_fin] using Finset.card_le_univ (Z Y₁ ∪ Z Y₂)
    have hadd := Finset.card_inter_add_card_union (Z Y₁) (Z Y₂)
    rw [hZ_card Y₁, hZ_card Y₂] at hadd
    omega
  have hoff_le : (Finset.univ : Finset ↥ℐ).offDiag.card ≤ N ^ (2 * k) := by
    have hsub : (Finset.univ : Finset ↥ℐ).offDiag ⊆
        (Finset.univ : Finset ↥ℐ) ×ˢ (Finset.univ : Finset ↥ℐ) :=
      fun _ hx ↦ Finset.mem_product.mpr
        ⟨(Finset.mem_offDiag.mp hx).1, (Finset.mem_offDiag.mp hx).2.1⟩
    calc (Finset.univ : Finset ↥ℐ).offDiag.card
        ≤ ((Finset.univ : Finset ↥ℐ) ×ˢ (Finset.univ : Finset ↥ℐ)).card :=
          Finset.card_le_card hsub
      _ = ℐ.card * ℐ.card := by simp [Finset.card_product]
      _ = N.choose k * N.choose k := by simp [ℐ, Finset.card_powersetCard]
      _ ≤ N ^ k * N ^ k := Nat.mul_le_mul (choose_le_pow N k) (choose_le_pow N k)
      _ = N ^ (2 * k) := by rw [← pow_add, two_mul]
  have hprob : ((Finset.univ : Finset ↥ℐ).offDiag.card : ℝ) * ((3 : ℝ) / 4) ^ d < 1 := by
    have hpow_lt : (N : ℝ) ^ (2 * k) < ((4 : ℝ) / 3) ^ d := by
      have hA_pos : (0 : ℝ) < (N : ℝ) ^ (2 * k) := pow_pos hN_pos (2 * k)
      have hB_pos : (0 : ℝ) < ((4 : ℝ) / 3) ^ d := by positivity
      have hlog_lt : Real.log ((N : ℝ) ^ (2 * k)) < Real.log (((4 : ℝ) / 3) ^ d) := by
        rw [Real.log_pow, Real.log_pow]
        have hlog43 := quarter_lt_log_four_thirds
        have h1 : ((2 * k : ℕ) : ℝ) * Real.log (N : ℝ) ≤ (5 / 54 : ℝ) * (N : ℝ) := by
          push_cast; linarith
        have h2 : (7 / 40 : ℝ) * (N : ℝ) ≤ (d : ℝ) * Real.log ((4 : ℝ) / 3) := by nlinarith
        linarith
      by_contra hnot
      exact not_le_of_gt hlog_lt (Real.log_le_log hB_pos (le_of_not_gt hnot))
    have h43_pos : (0 : ℝ) < ((4 : ℝ) / 3) ^ d := by positivity
    have hrecip : ((3 : ℝ) / 4) ^ d * ((4 : ℝ) / 3) ^ d = 1 := by
      rw [← mul_pow]; norm_num
    have hNpow_lt : (N : ℝ) ^ (2 * k) * ((3 : ℝ) / 4) ^ d < 1 := by
      have hmul := mul_lt_mul_of_pos_right hpow_lt (by positivity : (0 : ℝ) < ((3 : ℝ) / 4) ^ d)
      nlinarith
    have hoff_real : ((Finset.univ : Finset ↥ℐ).offDiag.card : ℝ) ≤ (N : ℝ) ^ (2 * k) := by
      exact_mod_cast hoff_le
    exact (mul_le_mul_of_nonneg_right hoff_real (by positivity)).trans_lt hNpow_lt
  obtain ⟨X, hX_sub, hX_not⟩ := exists_subset_and_forall_not_inter_subset Z hd_inter hprob
  refine ⟨fun Y ↦ ShrubFramework.ofCompl (A Y) (X Y) (hYA_disj Y) (hX_sub Y), ?_, ?_⟩
  · intro Y
    rw [ShrubFramework.ofCompl_A, hA_card Y]
    exact hm_ge
  · intro Y₁ Y₂ hne
    rw [ShrubFramework.ofCompl_X, ShrubFramework.ofCompl_Z, ShrubFramework.ofCompl_X]
    exact hX_not Y₁ Y₂ hne

/-- Existence of pairwise non-contained `Y`-frameworks: for sufficiently large `N` (`2 ≤ N₀`) and
any `k : ℕ` with `(k : ℝ) ≤ (10 / 216) * N / ln N`, the family `ℐ := Finset.univ.powersetCard k`
admits a collection of `Y`-frameworks `F Y` (`Y : ↥ℐ`) satisfying the shrub-size bound on `(F Y).A`
and `¬ (F Y₁).X ∩ (F Y₂).Z ⊆ (F Y₂).X` for all `Y₁ ≠ Y₂`. -/
theorem exists_shrubFramework_family_not_inter_subset :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ k : ℕ,
      (k : ℝ) ≤ (10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ) →
      let ℐ : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
      ∃ F : ∀ Y : ↥ℐ, ShrubFramework Y.1,
        (∀ Y : ↥ℐ,
          (k : ℝ) * max (Real.logb 2 (k : ℝ) + Real.logb 2 (Real.logb 2 (k : ℝ))) 11 ≤
            ((F Y).A.card : ℝ)) ∧
        ∀ Y₁ Y₂ : ↥ℐ, Y₁ ≠ Y₂ → ¬ (F Y₁).X ∩ (F Y₂).Z ⊆ (F Y₂).X :=
  ⟨256, by norm_num, fun _ hN _ hk ↦ exists_shrubFramework_family_of_ge_256 hN hk⟩

end FiniteCountingFrameworks

/-! ### 4. Blue-Shrub Coloring Construction and Theorem `thm_LB` -/

section RandomShrubColoring

/-- Coloring the union `⋃ i, P i` of pairwise independent `Y i`-shrubs `P i : Set (Finset α)` blue
(`false`) and all remaining subsets red (`true`) yields a coloring of `Finset α` containing no blue
copy of `FanPoset 2` ($\Lambda$) while containing a blue `Y i`-shrub for every `i : ι`. -/
theorem exists_coloring_no_blue_fanPoset_of_pairwise_indep_isShrubOn {α ι : Type*}
    [DecidableEq α] {Y : ι → Finset α} {P : ι → Set (Finset α)}
    (hshrub : ∀ i, IsShrubOn (Y i) (P i))
    (hindep : Pairwise fun i j ↦ IndepSubposets (P i) (P j)) :
    ∃ χ : Finset α → Bool,
      ¬ HasMonoPosetCopy (FanPoset 2) χ false ∧
      ∀ i, HasMonoShrubOn (Y i) χ false := by
  classical
  let B : Set (Finset α) := ⋃ i, P i
  let χ : Finset α → Bool := fun U ↦ if U ∈ B then false else true
  have hfree : IsPosetPatternFree (FanPoset 2) ↥B :=
    isPosetPatternFree_fanPoset_two_of_iUnion_indep_upTrees
      (fun i ↦ (hshrub i).isUpTree) hindep
  refine ⟨χ, ?_, ?_⟩
  · intro hcopy
    obtain ⟨f, hf⟩ := hasMonoPosetCopy_iff.mp hcopy
    have hfB : ∀ x : FanPoset 2, f x ∈ B := fun x ↦ by
      have hx := hf x
      dsimp only [χ] at hx
      split_ifs at hx with hmem
      exact hmem
    let g : FanPoset 2 ↪o ↥B :=
      ⟨⟨fun x ↦ ⟨f x, hfB x⟩, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩, f.map_rel_iff⟩
    exact (isPosetPatternFree_iff_isEmpty_orderEmbedding.mp hfree).false g
  · intro i
    refine hasMonoShrubOn_iff.mpr ⟨P i, hshrub i, fun U hU ↦ ?_⟩
    have hUB : U ∈ B := Set.mem_iUnion.mpr ⟨i, hU⟩
    simp [χ, hUB]

/-- Parameterized blue-shrub coloring theorem: there exists `N₀ ≥ 2` such that for every `N ≥ N₀`
and every `k : ℕ` satisfying `(k : ℝ) ≤ (10 / 216) * N / ln N`, there is a blue/red (`false`/`true`)
coloring of `Finset (Fin N)` with no blue copy of `FanPoset 2` ($\Lambda$) and with a blue
`Y`-shrub for every `Y ∈ Finset.univ.powersetCard k`. -/
theorem exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn_of_le :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ k : ℕ,
      (k : ℝ) ≤ (10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ) →
      ∃ χ : Finset (Fin N) → Bool,
        ¬ HasMonoPosetCopy (FanPoset 2) χ false ∧
        ∀ Y ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
          HasMonoShrubOn Y χ false := by
  obtain ⟨N₀, hN₀2, hF⟩ := exists_shrubFramework_family_not_inter_subset
  refine ⟨N₀, hN₀2, fun N hN k hk ↦ ?_⟩
  let ℐ : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard k
  obtain ⟨F, hFA, hFX⟩ := hF N hN k hk
  have hP'_ex : ∀ Y : ↥ℐ, ∃ P' : Set ↥((F Y).A ∪ Y.1).powerset, IsShrub (F Y).A Y.1 P' := by
    intro Y
    exact exists_isShrub_of_card_ge_max (Finset.mem_powersetCard.mp Y.2).2
      (F Y).disjoint_Y_A.symm (hFA Y)
  let P' : ∀ Y : ↥ℐ, Set ↥((F Y).A ∪ Y.1).powerset := fun Y ↦ (hP'_ex Y).choose
  let P : ↥ℐ → Set (Finset (Fin N)) := fun Y ↦
    (fun u : ↥((F Y).A ∪ Y.1).powerset ↦ u.1 ∪ (F Y).X) '' P' Y
  have hP_shrub : ∀ Y : ↥ℐ, IsShrubOn Y.1 (P Y) := fun Y ↦
    (F Y).isShrubOn_image_union (hP'_ex Y).choose_spec
  have hP_indep : Pairwise fun Y₁ Y₂ : ↥ℐ ↦ IndepSubposets (P Y₁) (P Y₂) := fun Y₁ Y₂ hne ↦
    ShrubFramework.indepSubposets_image_union (P' Y₁) (P' Y₂) (hFX Y₁ Y₂ hne) (hFX Y₂ Y₁ hne.symm)
  obtain ⟨χ, hno, hmono⟩ :=
    exists_coloring_no_blue_fanPoset_of_pairwise_indep_isShrubOn hP_shrub hP_indep
  exact ⟨χ, hno, fun Y hY ↦ hmono ⟨Y, hY⟩⟩

/-- For sufficiently large `N` (`2 ≤ N₀`), there exists a blue/red (`false`/`true`) coloring
`χ : Finset (Fin N) → Bool` with no blue copy of $\Lambda = \mathrm{FanPoset}\,2$ such that every
`k`-element subset `Y` of `Fin N` with `k = ⌊(10 / 216) * N / ln N⌋₊` admits a blue `Y`-shrub in
`Finset (Fin N)`. -/
theorem exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀,
      ∃ χ : Finset (Fin N) → Bool,
        ¬ HasMonoPosetCopy (FanPoset 2) χ false ∧
        ∀ Y ∈ (Finset.univ : Finset (Fin N)).powersetCard
            ⌊(10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ)⌋₊,
          HasMonoShrubOn Y χ false := by
  obtain ⟨N₀, hN₀2, hLB⟩ := exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn_of_le
  refine ⟨N₀, hN₀2, fun N hN ↦ hLB N hN ⌊(10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ)⌋₊ ?_⟩
  have hN1 : (1 : ℝ) < (N : ℝ) := by
    have : 2 ≤ N := hN₀2.trans hN
    exact_mod_cast (by omega : 1 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  exact Nat.floor_le (by positivity)

end RandomShrubColoring

/-! ### 5. Non-Vacuity Witness in the Intended Domain -/

section BenchmarkWitnesses

/-- Joint intended-domain non-vacuity witness for
`Order.exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn`: there exists `N ≥ 2` such that
`k := ⌊(10 / 216) * N / ln N⌋₊` satisfies `2 ≤ k`, `(Finset.univ : Finset (Fin N)).powersetCard k`
is nonempty, and `Finset (Fin N)` admits a blue/red coloring avoiding blue `FanPoset 2` copies while
containing a blue `Y`-shrub for every `k`-subset `Y`. -/
theorem exists_nontrivial_coloring_no_blue_fanPoset_hasMonoShrubOn :
    ∃ N : ℕ, 2 ≤ N ∧
      2 ≤ ⌊(10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ)⌋₊ ∧
      ((Finset.univ : Finset (Fin N)).powersetCard
        ⌊(10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ)⌋₊).Nonempty ∧
      ∃ χ : Finset (Fin N) → Bool,
        ¬ HasMonoPosetCopy (FanPoset 2) χ false ∧
        ∀ Y ∈ (Finset.univ : Finset (Fin N)).powersetCard
            ⌊(10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ)⌋₊,
          HasMonoShrubOn Y χ false := by
  obtain ⟨N₀, hN₀2, hLB⟩ := exists_coloring_no_blue_fanPoset_forall_hasMonoShrubOn
  let N : ℕ := max N₀ 1024
  have hN2 : 2 ≤ N := hN₀2.trans (le_max_left _ _)
  have hN1024 : (1024 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨hlog2_gt, hlog2_lt⟩ := two_thirds_lt_log_two_and_lt_one
  have hlogN_gt : (16 : ℝ) / 3 < Real.log (N : ℝ) := by
    have h256 : (2 : ℝ) ^ 8 ≤ (N : ℝ) := by norm_num at hN1024 ⊢; linarith
    have hlog := Real.log_le_log (by positivity) h256
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogN_lt : Real.log (N : ℝ) < (7 / 512 : ℝ) * (N : ℝ) := by
    have hdiv_pos : 0 < (N : ℝ) / 128 := by linarith
    have hsub := Real.log_le_sub_one_of_pos hdiv_pos
    have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
    rw [Real.log_div hN_pos.ne' (by norm_num), h128, Real.log_pow] at hsub
    push_cast at hsub
    linarith
  let k : ℕ := ⌊(10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ)⌋₊
  have hk_ge2 : 2 ≤ k := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlogN_pos]
    push_cast
    linarith
  have hk_le_N : k ≤ N := by
    have hk_real : (k : ℝ) ≤ (10 / 216 : ℝ) * (N : ℝ) / Real.log (N : ℝ) :=
      Nat.floor_le (by positivity)
    have hmul : (k : ℝ) * Real.log (N : ℝ) ≤ (10 / 216 : ℝ) * (N : ℝ) :=
      (le_div_iff₀ hlogN_pos).mp hk_real
    have h1 : (16 / 3 : ℝ) * (k : ℝ) ≤ (k : ℝ) * Real.log (N : ℝ) :=
      mul_comm ((16 : ℝ) / 3) (k : ℝ) ▸
        mul_le_mul_of_nonneg_left hlogN_gt.le (Nat.cast_nonneg k)
    have hkN_real : (k : ℝ) ≤ (N : ℝ) := by linarith
    exact Nat.cast_le.mp hkN_real
  obtain ⟨S, hS_sub, hS_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (by simpa [Finset.card_fin] using hk_le_N)
  have hnonempty : ((Finset.univ : Finset (Fin N)).powersetCard k).Nonempty :=
    ⟨S, Finset.mem_powersetCard.mpr ⟨hS_sub, hS_card⟩⟩
  exact ⟨N, hN2, hk_ge2, hnonempty, hLB N (le_max_left _ _)⟩

end BenchmarkWitnesses

end Papers.arxiv_2110_07648
