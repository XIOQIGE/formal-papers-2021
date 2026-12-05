module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Formalised Theorem
   in the Partition Calculus", arXiv:2104.11613 (v2), https://arxiv.org/abs/2104.11613. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ordinal.Hessenberg
public import PaperLib.SetTheory.Ordinal.PartitionCalculus

import Mathlib.Data.Finset.Max

/-!
# Partition Calculus Preliminaries for Erdős–Milner (`arXiv:2104.11613v2`)

This module provides the Section 2 and Section 4.2/4.3 partition calculus recalls together with the
Section 5 auxiliary combinatorial machinery for Paulson's formalization of the Erdős–Milner
ordinal partition theorem (`theorem-partition.tex`):

1. Section 2 and Section 4.2/4.3 recalls: ordinal partition arrows `PartitionArrow` and
   `PartitionArrow₂`, Ramsey's theorem $\omega \to (\omega, \omega)^2$, the negative bound
   $\alpha \not\to (|\alpha| + 1, \omega)^2$, trivial $\alpha \to (\alpha, 2)^2$, failure of
   $\alpha \to (\alpha, 3)^2$ for additively decomposable ordinals, strong order-type block
   decomposition (`strong_ordertype_eq`), and tail extraction (`indecomposable_imp_Ex_less_sets`).
2. Unordered pairs `unorderedPair` without `DecidableEq`, monochromatic neighborhoods `monoNbr`
   ($K_i(x) = \{y : \{x, y\} \in K_i\}$), and monochromatic clique conversion.
3. Hessenberg natural-sum upper bounds for arbitrary and finite unions of well-ordered sets
   (`typeLT_union_le_nadd`), additively indecomposable preservation under finite unions and
   set differences (`IsPrincipal.typeLT_biUnion_lt`, `IsPrincipal.le_typeLT_sdiff_of_lt`).
4. Internal Erdős–Milner Claims `(8)` (`claim8_zero_clique`), `(9)` in both the additively
   indecomposable case (`claim9_of_isPrincipal`) and the general strong-order-type case (`claim9`),
   and the singleton specialization `(9')` (`claim9_singleton`).

## Main declarations

- `Papers.arxiv_2104_11613.PartitionArrow`, `Papers.arxiv_2104_11613.PartitionArrow₂`,
  `Papers.arxiv_2104_11613.partitionArrow₂_omega0_omega0`,
  `Papers.arxiv_2104_11613.not_partitionArrow₂_card_succ_omega0`,
  `Papers.arxiv_2104_11613.partitionArrow₂_self_two`,
  `Papers.arxiv_2104_11613.not_partitionArrow₂_self_three_of_not_isPrincipal_add`,
  `Papers.arxiv_2104_11613.strong_ordertype_eq`,
  `Papers.arxiv_2104_11613.indecomposable_imp_Ex_less_sets`
- `Papers.arxiv_2104_11613.unorderedPair`, `Papers.arxiv_2104_11613.mem_unorderedPair_iff`,
  `Papers.arxiv_2104_11613.unorderedPair_comm`
- `Papers.arxiv_2104_11613.monoNbr`, `Papers.arxiv_2104_11613.monoNbr_def`,
  `Papers.arxiv_2104_11613.mem_monoNbr_iff`, `Papers.arxiv_2104_11613.mem_monoNbr_symm`,
  `Papers.arxiv_2104_11613.isMonochromatic_of_forall_mem_monoNbr`
- `Papers.arxiv_2104_11613.typeLT_union_le_nadd`,
  `Papers.arxiv_2104_11613.IsPrincipal.nadd_lt_of_lt`,
  `Papers.arxiv_2104_11613.IsPrincipal.typeLT_biUnion_lt`,
  `Papers.arxiv_2104_11613.IsPrincipal.le_typeLT_sdiff_of_lt`
- `Papers.arxiv_2104_11613.claim8_zero_clique`
- `Papers.arxiv_2104_11613.monoTargetSet`, `Papers.arxiv_2104_11613.monoTargetSet_def`,
  `Papers.arxiv_2104_11613.mem_monoTargetSet_iff`
- `Papers.arxiv_2104_11613.claim9_of_isPrincipal`, `Papers.arxiv_2104_11613.claim9`,
  `Papers.arxiv_2104_11613.claim9_singleton`

## Source correspondence

- `theorem-partition.tex`, Section 2 and Sections 4.2–4.3:
  `PartitionArrow`, `PartitionArrow₂`, `partitionArrow₂_omega0_omega0`,
  `not_partitionArrow₂_card_succ_omega0`, `partitionArrow₂_self_two`,
  `not_partitionArrow₂_self_three_of_not_isPrincipal_add`, `strong_ordertype_eq`, and
  `indecomposable_imp_Ex_less_sets`.
- `theorem-partition.tex`, Section 5 (lines 276–306):
  Claim `(8)` (`claim8_zero_clique`), definition $K_i(x)$ (`monoNbr`), definition $M(x)$
  (`monoTargetSet`), Claim `(9)` indecomposable (`claim9_of_isPrincipal`), Claim `(9)` general
  (`claim9`), and Claim `(9')` (`claim9_singleton`).

## Formalization notes

All declarations in this module follow the statements in `arXiv:2104.11613v2`.
-/

public section

open Function Ordinal Set
open scoped Cardinal

universe u

namespace Papers.arxiv_2104_11613

section PartitionCalculusRecalls

/-- The general ordinal partition arrow $\alpha \to (\beta_0, \dots, \beta_{k-1})^n$. -/
abbrev PartitionArrow := @Ordinal.PartitionArrow

/-- The two-color pair ordinal partition arrow $\alpha \to (\beta, \gamma)^2$. -/
abbrev PartitionArrow₂ := @Ordinal.PartitionArrow₂

/-- Ramsey's theorem for infinite countable ordinals: $\omega \to (\omega, \omega)^2$. -/
theorem partitionArrow₂_omega0_omega0 : PartitionArrow₂ (ω : Ordinal.{u}) ω ω :=
  Ordinal.partitionArrow₂_omega0_omega0

/-- Negative partition relation $\alpha \not\to (|\alpha| + 1, \omega)^2$. -/
theorem not_partitionArrow₂_card_succ_omega0 (α : Ordinal.{u}) :
    ¬ PartitionArrow₂ α (α.card.ord + 1) ω :=
  Ordinal.not_partitionArrow₂_card_succ_omega0 α

/-- Trivial two-clique partition relation $\alpha \to (\alpha, 2)^2$. -/
theorem partitionArrow₂_self_two (α : Ordinal.{u}) : PartitionArrow₂ α α 2 :=
  Ordinal.partitionArrow₂_self_two α

/-- If $\alpha$ is not additively indecomposable, then $\alpha \not\to (\alpha, 3)^2$. -/
theorem not_partitionArrow₂_self_three_of_not_isPrincipal_add {α : Ordinal.{u}}
    (hnot : ¬ IsPrincipal (· + ·) α) : ¬ PartitionArrow₂ α α 3 :=
  Ordinal.not_partitionArrow₂_self_three_of_not_isPrincipal_add hnot

/-- Strong order-type decomposition of any well-ordered subset `D` into finitely many strictly
increasing, nonempty, additively indecomposable blocks. -/
theorem strong_ordertype_eq {X : Type u} [LinearOrder X] [WellFoundedLT X] (D : Set X) :
    ∃ L : List (Set X), (⋃ Y ∈ L, Y) = D ∧
      L.Pairwise (fun Y₁ Y₂ ↦ ∀ x ∈ Y₁, ∀ y ∈ Y₂, x < y) ∧
      (∀ Y ∈ L, IsPrincipal (· + ·) (typeLT Y) ∧ 0 < typeLT Y) ∧
      ∀ (M : Set X), M ⊆ D →
        (∀ Y ∈ L, typeLT Y ≤ typeLT (M ∩ Y : Set X)) → typeLT M = typeLT D :=
  Ordinal.exists_list_isPrincipal_add_orderType D

/-- Indecomposable tail extraction: if `α > 1` is additively indecomposable and `A₁ ⊆ A` both have
order type `α`, then for every `x ∈ A` there is `A₂ ⊆ A₁` of order type `α` lying strictly above
`x`. -/
theorem indecomposable_imp_Ex_less_sets {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {α : Ordinal.{u}} (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α) {A A₁ : Set X}
    (hA : typeLT A = α) (hA₁ : typeLT A₁ = α) (hsub : A₁ ⊆ A) {x : X} (hx : x ∈ A) :
    ∃ A₂ ⊆ A₁, typeLT A₂ = α ∧ ∀ y ∈ A₂, x < y :=
  hα.exists_subset_typeLT_eq_and_forall_lt hα1 hA hA₁ hsub hx

end PartitionCalculusRecalls

section PairsAndNeighborhoods

/-- Unordered $2$-element subset `{x, y}` packaged as `{s : Finset X // s.card = 2}`, built
via `Multiset` without requiring `[DecidableEq X]`. -/
@[expose] def unorderedPair {X : Type u} (x y : X) (hxy : x ≠ y) :
    {s : Finset X // s.card = 2} :=
  ⟨⟨Quot.mk _ [x, y], by simp [hxy]⟩, rfl⟩

/-- Unfolding identity for `unorderedPair`. -/
lemma unorderedPair_def {X : Type u} (x y : X) (hxy : x ≠ y) :
    unorderedPair x y hxy = ⟨⟨Quot.mk _ [x, y], by simp [hxy]⟩, rfl⟩ := rfl

/-- Membership characterization for `unorderedPair x y hxy`. -/
@[simp, grind =]
lemma mem_unorderedPair_iff {X : Type u} {x y z : X} {hxy : x ≠ y} :
    z ∈ (unorderedPair x y hxy).1 ↔ z = x ∨ z = y := by
  simp [unorderedPair]

/-- Symmetry of `unorderedPair` in its two endpoints. -/
lemma unorderedPair_comm {X : Type u} (x y : X) (hxy : x ≠ y) :
    unorderedPair x y hxy = unorderedPair y x hxy.symm := by
  refine Subtype.ext (Finset.ext fun z ↦ ?_)
  simp [or_comm]

/-- The monochromatic neighborhood $K_i(x) = \{y : \{x, y\} \in K_i\}$ of `x : X` for color
`i : Fin 2` under a pair coloring `c`. -/
@[expose] def monoNbr {X : Type u} (c : {s : Finset X // s.card = 2} → Fin 2) (i : Fin 2)
    (x : X) : Set X :=
  {y : X | ∃ hxy : x ≠ y, c (unorderedPair x y hxy) = i}

/-- Unfolding identity for `monoNbr`. -/
lemma monoNbr_def {X : Type u} (c : {s : Finset X // s.card = 2} → Fin 2) (i : Fin 2) (x : X) :
    monoNbr c i x = {y : X | ∃ hxy : x ≠ y, c (unorderedPair x y hxy) = i} := rfl

/-- Membership characterization for `monoNbr c i x`. -/
@[simp, grind =]
lemma mem_monoNbr_iff {X : Type u} {c : {s : Finset X // s.card = 2} → Fin 2} {i : Fin 2}
    {x y : X} : y ∈ monoNbr c i x ↔ ∃ hxy : x ≠ y, c (unorderedPair x y hxy) = i :=
  Iff.rfl

/-- Color symmetry of monochromatic neighborhoods: `y ∈ monoNbr c i x` implies
`x ∈ monoNbr c i y`. -/
lemma mem_monoNbr_symm {X : Type u} {c : {s : Finset X // s.card = 2} → Fin 2} {i : Fin 2}
    {x y : X} (hy : y ∈ monoNbr c i x) : x ∈ monoNbr c i y := by
  obtain ⟨hxy, hc⟩ := mem_monoNbr_iff.mp hy
  exact mem_monoNbr_iff.mpr ⟨hxy.symm, by rwa [unorderedPair_comm]⟩

/-- Any subset `H : Set X` whose distinct pairs are linked in `monoNbr c i` is `i`-monochromatic
on `{s : Finset X // s.card = 2}`. -/
lemma isMonochromatic_of_forall_mem_monoNbr {X : Type u}
    {c : {s : Finset X // s.card = 2} → Fin 2} {i : Fin 2} {H : Set X}
    (hH : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → y ∈ monoNbr c i x) :
    ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = i := by
  classical
  intro s hs
  obtain ⟨x, y, hxy, hs_eq⟩ := Finset.card_eq_two.mp s.2
  have hxH : x ∈ H := hs (by simp [hs_eq])
  have hyH : y ∈ H := hs (by simp [hs_eq])
  obtain ⟨hxy', hc⟩ := mem_monoNbr_iff.mp (hH x hxH y hyH hxy)
  have hseq : s = unorderedPair x y hxy' := by
    refine Subtype.ext (Finset.ext fun z ↦ ?_)
    simp [hs_eq]
  simpa [hseq] using hc

end PairsAndNeighborhoods

section OrderTypeUnions

/-- Hessenberg natural-sum upper bound for an arbitrary union of two subsets of a well-ordered
type: $\mathrm{tp}(S \cup T) \le \mathrm{tp}(S) \# \mathrm{tp}(T)$. -/
theorem typeLT_union_le_nadd {X : Type u} [LinearOrder X] [WellFoundedLT X] (S T : Set X) :
    typeLT (S ∪ T : Set X) ≤ nadd (typeLT S) (typeLT T) := by
  have hmain : ∀ o : Ordinal.{u}, ∀ A B : Set X,
      nadd (typeLT A) (typeLT B) = o → typeLT (A ∪ B : Set X) ≤ o := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      intro A B ho
      by_contra! hlt
      let z : (A ∪ B : Set X) := enum (α := (A ∪ B : Set X)) (· < ·) ⟨o, hlt⟩
      let A' : Set X := {w ∈ A | w < z.1}
      let B' : Set X := {w ∈ B | w < z.1}
      have hIio : (A' ∪ B' : Set X) ≃o Iio z :=
        { toFun := fun w ↦ ⟨⟨w.1, by
            rcases w.2 with ⟨hw, _⟩ | ⟨hw, _⟩
            · exact Or.inl hw
            · exact Or.inr hw⟩, by
            rcases w.2 with ⟨_, hltw⟩ | ⟨_, hltw⟩ <;> exact hltw⟩
          invFun := fun w ↦ ⟨w.1.1, by
            rcases w.1.2 with hwA | hwB
            · exact Or.inl ⟨hwA, w.2⟩
            · exact Or.inr ⟨hwB, w.2⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          map_rel_iff' := Iff.rfl }
      have h_eq : typeLT (A' ∪ B' : Set X) = o := by
        rw [type_eq.mpr ⟨hIio.toRelIsoLT⟩, type_Iio_lt]
        exact typein_enum (· < ·) hlt
      have hlt_nadd : nadd (typeLT A') (typeLT B') < o := by
        rw [← ho]
        rcases z.2 with hzA | hzB
        · have isoA : A' ≃o Iio (⟨z.1, hzA⟩ : A) :=
            { toFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
              invFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
              map_rel_iff' := Iff.rfl }
          have hA' : typeLT A' < typeLT A := by
            rw [type_eq.mpr ⟨isoA.toRelIsoLT⟩, type_Iio_lt]
            exact typein_lt_type (· < ·) (⟨z.1, hzA⟩ : A)
          have hB' : typeLT B' ≤ typeLT B := typeLT_subset_le fun _ hw ↦ hw.1
          exact nadd_lt_nadd_of_lt_of_le hA' hB'
        · have hA' : typeLT A' ≤ typeLT A := typeLT_subset_le fun _ hw ↦ hw.1
          have isoB : B' ≃o Iio (⟨z.1, hzB⟩ : B) :=
            { toFun := fun w ↦ ⟨⟨w.1, w.2.1⟩, w.2.2⟩
              invFun := fun w ↦ ⟨w.1.1, w.1.2, w.2⟩
              left_inv := fun _ ↦ Subtype.ext rfl
              right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
              map_rel_iff' := Iff.rfl }
          have hB' : typeLT B' < typeLT B := by
            rw [type_eq.mpr ⟨isoB.toRelIsoLT⟩, type_Iio_lt]
            exact typein_lt_type (· < ·) (⟨z.1, hzB⟩ : B)
          exact nadd_lt_nadd_of_le_of_lt hA' hB'
      have hle := ih (nadd (typeLT A') (typeLT B')) hlt_nadd A' B' rfl
      rw [h_eq] at hle
      exact hlt_nadd.not_ge hle
  exact hmain (nadd (typeLT S) (typeLT T)) S T rfl

/-- Additively indecomposable ordinals are closed under the Hessenberg natural sum `nadd`. -/
lemma IsPrincipal.nadd_lt_of_lt {α β γ : Ordinal.{u}} (hα : IsPrincipal (· + ·) α)
    (hβ : β < α) (hγ : γ < α) : nadd β γ < α := by
  rcases isPrincipal_add_iff_zero_or_omega0_opow.mp hα with rfl | ⟨e, rfl⟩
  · exact False.elim (hβ.not_ge (zero_le (a := β)))
  · exact nadd_lt_omega0_opow hβ hγ

/-- Additively indecomposable ordinals `α > 0` are preserved as strict upper bounds under finite
unions. -/
theorem IsPrincipal.typeLT_biUnion_lt {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {ι : Type*} {α : Ordinal.{u}} (hα : IsPrincipal (· + ·) α) (hα0 : 0 < α)
    (s : Finset ι) (f : ι → Set X) (hf : ∀ x ∈ s, typeLT (f x) < α) :
    typeLT (⋃ x ∈ s, f x : Set X) < α := by
  classical
  induction s using Finset.induction with
  | empty =>
    have hempty : (⋃ x ∈ (∅ : Finset ι), f x : Set X) = ∅ := by simp
    rw [hempty]
    simpa using hα0
  | @insert a s has ih =>
    have hsub : (⋃ x ∈ insert a s, f x : Set X) = f a ∪ ⋃ x ∈ s, f x := by
      ext y
      simp
    rw [hsub]
    have hfa : typeLT (f a) < α := hf a (Finset.mem_insert_self a s)
    have hrest : typeLT (⋃ x ∈ s, f x : Set X) < α :=
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    exact (typeLT_union_le_nadd _ _).trans_lt (IsPrincipal.nadd_lt_of_lt hα hfa hrest)

/-- Subtracting a subset of strictly smaller order type from a subset of order type `≥ α`
preserves order type `≥ α` when `α` is additively indecomposable. -/
theorem IsPrincipal.le_typeLT_sdiff_of_lt {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {α : Ordinal.{u}} (hα : IsPrincipal (· + ·) α) {A B : Set X} (hA : α ≤ typeLT A)
    (hB : typeLT B < α) : α ≤ typeLT (A \ B : Set X) := by
  by_contra! hlt
  have hsub : A ⊆ B ∪ (A \ B) := fun x hx ↦ by
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · exact Or.inr ⟨hx, hxB⟩
  have hle : α ≤ nadd (typeLT B) (typeLT (A \ B : Set X)) :=
    hA.trans ((typeLT_subset_le hsub).trans (typeLT_union_le_nadd B (A \ B)))
  exact hle.not_gt (IsPrincipal.nadd_lt_of_lt hα hB hlt)

/-- For an additively indecomposable ordinal `α > 1`, every `Finset` has order type `< α`. -/
private lemma typeLT_finset_coe_lt_of_isPrincipal_one_lt {X : Type u} [LinearOrder X]
    [WellFoundedLT X] {α : Ordinal.{u}} (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    (s : Finset X) :
    typeLT (s : Set X) < α := by
  have : Fintype (s : Set X) := inferInstance
  have htp : typeLT (s : Set X) = (s.card : Ordinal.{u}) := by simp [type_fintype]
  rw [htp]
  simpa using hα.mul_natCast_lt hα1 s.card

end OrderTypeUnions

section SectionFiveClaims

/-- Auxiliary image helper transporting a pair coloring along a `Subtype.val` inclusion from a
subset `A' : Set X` back into `X`. -/
private lemma exists_subset_pullback_image {X : Type u} {A' : Set X} {U' : Set A'}
    {c : {s : Finset X // s.card = 2} → Fin 2} {i : Fin 2}
    (hc : ∀ s : {s : Finset A' // s.card = 2},
      (s.1 : Set A') ⊆ U' → c ⟨s.1.map ⟨Subtype.val, Subtype.val_injective⟩, by simp [s.2]⟩ = i)
    (s : {s : Finset X // s.card = 2}) (hs : (s.1 : Set X) ⊆ Subtype.val '' U') : c s = i := by
  classical
  have hsubA' : (s.1 : Set X) ⊆ A' := hs.trans fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2
  let t : Finset A' := s.1.subtype (· ∈ A')
  have hmap : t.map ⟨Subtype.val, Subtype.val_injective⟩ = s.1 := by
    ext z
    simp only [t, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨z, hsubA' hz⟩, hz, rfl⟩⟩
  have ht_card : t.card = 2 := by
    have := congrArg Finset.card hmap
    simpa [s.2] using this
  have ht_sub : (t : Set A') ⊆ U' := by
    intro w hw
    have hw' : w.1 ∈ Subtype.val '' U' := hs (Finset.mem_subtype.mp (Finset.mem_coe.mp hw))
    obtain ⟨u, hu, huw⟩ := hw'
    have heq : u = w := Subtype.ext huw
    rwa [← heq]
  have hseq : (⟨t.map ⟨Subtype.val, Subtype.val_injective⟩, by simp [ht_card]⟩ :
      {s : Finset X // s.card = 2}) = s := Subtype.ext hmap
  exact hseq ▸ hc ⟨t, ht_card⟩ ht_sub

/-- Under `α → (k, γ)^2`, if a $2$-coloring `c` of pairs in a well-ordered type `X` admits no
$1$-monochromatic subset of order type `γ`, then every subset `A ⊆ X` of order type `≥ α` contains
a $0$-monochromatic $k$-element `Finset`. -/
theorem claim8_zero_clique {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {α γ : Ordinal.{u}} {k : ℕ} {c : {s : Finset X // s.card = 2} → Fin 2}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hno1 : ¬ ∃ H : Set X, typeLT H = γ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)
    {A : Set X} (hA : α ≤ typeLT A) :
    ∃ U : Finset X, U.card = k ∧ (U : Set X) ⊆ A ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ U → c s = 0 := by
  classical
  obtain ⟨A', hA'sub, hA'tp⟩ := exists_subset_typeLT_eq_of_le hA
  let c' : {s : Finset A' // s.card = 2} → Fin 2 := fun s ↦
    c ⟨s.1.map ⟨Subtype.val, Subtype.val_injective⟩, by simp [s.2]⟩
  have htpA' : typeLT (↥A') = α := hA'tp
  rcases (partitionArrow₂_iff_wellOrder htpA').mp hpart c' with
      ⟨U', hU'tp, hc'⟩ | ⟨H', hH'tp, hc'⟩
  · have hfinU' : U'.Finite := by
      rw [← Set.finite_coe_iff, ← Cardinal.lt_aleph0_iff_finite,
        ← card_type (α := U') (r := (· < ·)),
        show type (α := U') (· < ·) = typeLT U' from rfl, hU'tp, card_nat]
      exact Cardinal.natCast_lt_aleph0
    let U'fin : Finset A' := hfinU'.toFinset
    have hU'fin_coe : (U'fin : Set A') = U' := hfinU'.coe_toFinset
    have hU'card : U'fin.card = k := by
      have : Fintype (U'fin : Set A') := inferInstance
      have h1 : typeLT (U'fin : Set A') = (U'fin.card : Ordinal.{u}) := by simp [type_fintype]
      rw [hU'fin_coe, hU'tp] at h1
      exact (Nat.cast_inj (R := Ordinal.{u})).mp h1.symm
    let U : Finset X := U'fin.map ⟨Subtype.val, Subtype.val_injective⟩
    refine ⟨U, by simp [U, hU'card], ?_, ?_⟩
    · intro x hx
      obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
      exact hA'sub (hyx ▸ y.2)
    · intro s hs
      have hs' : (s.1 : Set X) ⊆ Subtype.val '' U' := by
        intro x hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_map.mp (hs hx)
        exact ⟨y, by rwa [← hU'fin_coe], hyx⟩
      exact exists_subset_pullback_image hc' s hs'
  · exfalso
    apply hno1
    have hH_tp : typeLT (Subtype.val '' H' : Set X) = γ := by
      let iso : H' ≃o (Subtype.val '' H' : Set X) :=
        { toFun := fun x ↦ ⟨x.1.1, x.1, x.2, rfl⟩
          invFun := fun y ↦ ⟨⟨y.1, by obtain ⟨x, _, hxy⟩ := y.2; exact hxy ▸ x.2⟩, by
            obtain ⟨x, hx, hxy⟩ := y.2
            have hEq : (⟨y.1, hxy ▸ x.2⟩ : A') = x := Subtype.ext hxy.symm
            rwa [hEq]⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      rw [← type_eq.mpr ⟨iso.toRelIsoLT⟩, hH'tp]
    exact ⟨Subtype.val '' H', hH_tp, fun s hs ↦ exists_subset_pullback_image hc' s hs⟩

/-- Target index set $M(x) = \{\nu \in D : \mathrm{tp}(K_1(x) \cap A_\nu) \ge \alpha\}$ for an
element `x : X` relative to a family `AA : Y → Set X` and index subset `D : Set Y`. -/
@[expose] def monoTargetSet {X : Type u} {Y : Type*}
    (c : {s : Finset X // s.card = 2} → Fin 2) [LinearOrder X] [WellFoundedLT X]
    (α : Ordinal.{u}) (D : Set Y) (AA : Y → Set X) (x : X) : Set Y :=
  {ν ∈ D | α ≤ typeLT (monoNbr c 1 x ∩ AA ν : Set X)}

/-- Unfolding identity for `monoTargetSet`. -/
lemma monoTargetSet_def {X : Type u} {Y : Type*}
    (c : {s : Finset X // s.card = 2} → Fin 2) [LinearOrder X] [WellFoundedLT X]
    (α : Ordinal.{u}) (D : Set Y) (AA : Y → Set X) (x : X) :
    monoTargetSet c α D AA x = {ν ∈ D | α ≤ typeLT (monoNbr c 1 x ∩ AA ν : Set X)} := rfl

/-- Membership characterization for `monoTargetSet`. -/
@[simp, grind =]
lemma mem_monoTargetSet_iff {X : Type u} {Y : Type*}
    {c : {s : Finset X // s.card = 2} → Fin 2} [LinearOrder X] [WellFoundedLT X]
    {α : Ordinal.{u}} {D : Set Y} {AA : Y → Set X} {x : X} {ν : Y} :
    ν ∈ monoTargetSet c α D AA x ↔ ν ∈ D ∧ α ≤ typeLT (monoNbr c 1 x ∩ AA ν : Set X) :=
  Iff.rfl

/-- Given `α → (k, γ)^2` with `α > 1` additively indecomposable, if a $2$-coloring `c` on a
well-ordered type `X` has neither a $0$-monochromatic $(2k)$-element `Finset` nor a
$1$-monochromatic subset of order type `γ`, and if `D ⊆ Y` has additively indecomposable order type,
`tp A ≥ α`, and `tp (AA ν) ≥ α` for all `ν ∈ D`, then `{x ∈ A | tp (M(x)) ≥ tp D}` has order type
`≥ α`. -/
theorem claim9_of_isPrincipal {X : Type u} {Y : Type*}
    [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
    {α γ : Ordinal.{u}} {k : ℕ} {c : {s : Finset X // s.card = 2} → Fin 2}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    (hno0 : ¬ ∃ U : Finset X, U.card = 2 * k ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ U → c s = 0)
    (hno1 : ¬ ∃ H : Set X, typeLT H = γ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)
    {D : Set Y} (hD : IsPrincipal (· + ·) (typeLT D))
    {A : Set X} (hA : α ≤ typeLT A) {AA : Y → Set X} (hAA : ∀ ν ∈ D, α ≤ typeLT (AA ν)) :
    α ≤ typeLT {x ∈ A | typeLT D ≤ typeLT (monoTargetSet c α D AA x)} := by
  classical
  let H₀ : Set X := {x ∈ A | typeLT D ≤ typeLT (monoTargetSet c α D AA x)}
  change α ≤ typeLT H₀
  by_contra! hH₀
  rcases eq_or_ne D ∅ with rfl | hD_ne
  · have hH₀_eq : H₀ = A := by
      ext x
      simp [H₀]
    rw [hH₀_eq] at hH₀
    exact hH₀.not_ge hA
  · have hD_pos : 0 < typeLT D := by
      rw [pos_iff_ne_zero, ne_eq, type_eq_zero_iff_isEmpty, Set.isEmpty_coe_sort]
      exact hD_ne
    have hrem : α ≤ typeLT (A \ H₀ : Set X) := IsPrincipal.le_typeLT_sdiff_of_lt hα hA hH₀
    obtain ⟨U, hUcard, hUA, hcU⟩ := claim8_zero_clique hpart hno1 hrem
    have hM_lt : ∀ x ∈ U, typeLT (monoTargetSet c α D AA x) < typeLT D := by
      intro x hxU
      have hxA : x ∈ A := (hUA hxU).1
      have hxnot : x ∉ H₀ := (hUA hxU).2
      exact lt_of_not_ge fun hge ↦ hxnot ⟨hxA, hge⟩
    have hUnion_lt : typeLT (⋃ x ∈ U, monoTargetSet c α D AA x : Set Y) < typeLT D :=
      IsPrincipal.typeLT_biUnion_lt hD hD_pos U (monoTargetSet c α D AA) hM_lt
    have hD_nonempty : (D \ ⋃ x ∈ U, monoTargetSet c α D AA x).Nonempty := by
      by_contra! hEmp
      rw [Set.sdiff_eq_empty] at hEmp
      exact hUnion_lt.not_ge (typeLT_subset_le hEmp)
    obtain ⟨ν₀, hν₀D, hν₀_not⟩ := hD_nonempty
    have hK_lt : ∀ x ∈ U, typeLT (monoNbr c 1 x ∩ AA ν₀ : Set X) < α := by
      intro x hxU
      by_contra! hge
      exact hν₀_not (Set.mem_iUnion₂.mpr ⟨x, hxU, ⟨hν₀D, hge⟩⟩)
    let bad : Set X := (⋃ x ∈ U, monoNbr c 1 x ∩ AA ν₀) ∪ (U : Set X)
    have hbad_lt : typeLT bad < α := by
      have hU_lt : typeLT (U : Set X) < α := typeLT_finset_coe_lt_of_isPrincipal_one_lt hα hα1 U
      have h1_lt : typeLT (⋃ x ∈ U, monoNbr c 1 x ∩ AA ν₀ : Set X) < α :=
        IsPrincipal.typeLT_biUnion_lt hα (zero_lt_one.trans hα1) U
          (fun x ↦ monoNbr c 1 x ∩ AA ν₀) hK_lt
      exact (typeLT_union_le_nadd _ _).trans_lt (IsPrincipal.nadd_lt_of_lt hα h1_lt hU_lt)
    have hB_ge : α ≤ typeLT (AA ν₀ \ bad : Set X) :=
      IsPrincipal.le_typeLT_sdiff_of_lt hα (hAA ν₀ hν₀D) hbad_lt
    obtain ⟨V, hVcard, hVB, hcV⟩ := claim8_zero_clique hpart hno1 hB_ge
    have hUV_disj : Disjoint U V := by
      refine Finset.disjoint_left.mpr fun x hxU hxV ↦ ?_
      exact (hVB hxV).2 (Or.inr hxU)
    refine hno0 ⟨U ∪ V, ?_, fun s hs ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint hUV_disj, hUcard, hVcard, two_mul]
    · obtain ⟨x, y, hxy, hs_eq⟩ := Finset.card_eq_two.mp s.2
      have hxUV : x ∈ U ∪ V := Finset.mem_coe.mp (hs (by simp [hs_eq]))
      have hyUV : y ∈ U ∪ V := Finset.mem_coe.mp (hs (by simp [hs_eq]))
      have hpair_zero : ∀ u ∈ U, ∀ v ∈ V, ∀ huv : u ≠ v, c (unorderedPair u v huv) = 0 := by
        intro u huU v hvV huv
        have hvAA : v ∈ AA ν₀ := (hVB hvV).1
        have hvnot : v ∉ monoNbr c 1 u ∩ AA ν₀ := fun hvmem ↦
          (hVB hvV).2 (Or.inl (Set.mem_iUnion₂.mpr ⟨u, huU, hvmem⟩))
        have hvnot1 : v ∉ monoNbr c 1 u := fun h ↦ hvnot ⟨h, hvAA⟩
        have hne1 : c (unorderedPair u v huv) ≠ 1 := fun hc1 ↦ hvnot1 ⟨huv, hc1⟩
        have hlt2 := (c (unorderedPair u v huv)).isLt
        omega
      rcases Finset.mem_union.mp hxUV with hxU | hxV <;>
        rcases Finset.mem_union.mp hyUV with hyU | hyV
      · exact hcU s fun z hz ↦ by
          simp only [hs_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
      · have hseq : s = unorderedPair x y hxy := Subtype.ext (Finset.ext fun z ↦ by simp [hs_eq])
        rw [hseq]
        exact hpair_zero x hxU y hyV hxy
      · have hseq : s = unorderedPair y x hxy.symm :=
          Subtype.ext (Finset.ext fun z ↦ by simp [hs_eq, or_comm])
        rw [hseq]
        exact hpair_zero y hyU x hxV hxy.symm
      · exact hcV s fun z hz ↦ by
          simp only [hs_eq, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption

/-- Helper induction over a finite list of additively indecomposable subsets of `D` intersecting
down the set `A` while preserving order type `≥ α`. -/
private lemma claim9_list_fold {X : Type u} {Y : Type*}
    [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
    {α γ : Ordinal.{u}} {k : ℕ} {c : {s : Finset X // s.card = 2} → Fin 2}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    (hno0 : ¬ ∃ U : Finset X, U.card = 2 * k ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ U → c s = 0)
    (hno1 : ¬ ∃ H : Set X, typeLT H = γ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)
    {D : Set Y} {AA : Y → Set X} (hAA : ∀ ν ∈ D, α ≤ typeLT (AA ν)) :
    ∀ L : List (Set Y),
      (∀ Z ∈ L, Z ⊆ D ∧ IsPrincipal (· + ·) (typeLT Z)) →
      ∀ A : Set X, α ≤ typeLT A →
        α ≤ typeLT {x ∈ A | ∀ Z ∈ L, typeLT Z ≤ typeLT (monoTargetSet c α Z AA x)}
  | [], _, A, hA => by
    have hEq : {x ∈ A | ∀ Z ∈ ([] : List (Set Y)),
        typeLT Z ≤ typeLT (monoTargetSet c α Z AA x)} = A := by
      ext x
      simp
    rwa [hEq]
  | Z₀ :: L', hL, A, hA => by
    have hZ₀ : Z₀ ⊆ D ∧ IsPrincipal (· + ·) (typeLT Z₀) := hL Z₀ List.mem_cons_self
    let A₁ : Set X := {x ∈ A | typeLT Z₀ ≤ typeLT (monoTargetSet c α Z₀ AA x)}
    have hA₁ : α ≤ typeLT A₁ :=
      claim9_of_isPrincipal hpart hα hα1 hno0 hno1 hZ₀.2 hA (fun ν hν ↦ hAA ν (hZ₀.1 hν))
    have hrec := claim9_list_fold hpart hα hα1 hno0 hno1 hAA L'
      (fun Z hZ ↦ hL Z (List.mem_cons_of_mem Z₀ hZ)) A₁ hA₁
    refine hrec.trans (typeLT_subset_le fun x hx ↦ ?_)
    refine ⟨hx.1.1, fun Z hZ ↦ ?_⟩
    rw [List.mem_cons] at hZ
    rcases hZ with rfl | hZ
    · exact hx.1.2
    · exact hx.2 Z hZ

/-- Given `α → (k, γ)^2` with `α > 1` additively indecomposable, if a $2$-coloring `c` on a
well-ordered type `X` has neither a $0$-monochromatic $(2k)$-element `Finset` nor a
$1$-monochromatic subset of order type `γ`, and if `D ⊆ Y` is any subset with `tp A ≥ α` and
`tp (AA ν) ≥ α` for all `ν ∈ D`, then `{x ∈ A | tp (M(x)) ≥ tp D}` has order type `≥ α`. -/
theorem claim9 {X : Type u} {Y : Type*}
    [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
    {α γ : Ordinal.{u}} {k : ℕ} {c : {s : Finset X // s.card = 2} → Fin 2}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    (hno0 : ¬ ∃ U : Finset X, U.card = 2 * k ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ U → c s = 0)
    (hno1 : ¬ ∃ H : Set X, typeLT H = γ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)
    {D : Set Y} {A : Set X} (hA : α ≤ typeLT A) {AA : Y → Set X}
    (hAA : ∀ ν ∈ D, α ≤ typeLT (AA ν)) :
    α ≤ typeLT {x ∈ A | typeLT D ≤ typeLT (monoTargetSet c α D AA x)} := by
  obtain ⟨L, hLcov, -, hLind, hLstrong⟩ := exists_list_isPrincipal_add_orderType D
  have hLsub : ∀ Z ∈ L, Z ⊆ D := fun Z hZ ↦ hLcov ▸ Set.subset_iUnion₂_of_subset Z hZ Subset.rfl
  have hfold := claim9_list_fold hpart hα hα1 hno0 hno1 hAA L
    (fun Z hZ ↦ ⟨hLsub Z hZ, (hLind Z hZ).1⟩) A hA
  refine hfold.trans (typeLT_subset_le fun x ⟨hxA, hxL⟩ ↦ ⟨hxA, ?_⟩)
  have hinter : ∀ Z ∈ L, monoTargetSet c α Z AA x = monoTargetSet c α D AA x ∩ Z := by
    intro Z hZ
    ext ν
    simp only [mem_monoTargetSet_iff, Set.mem_inter_iff]
    exact ⟨fun ⟨hνZ, htp⟩ ↦ ⟨⟨hLsub Z hZ hνZ, htp⟩, hνZ⟩,
      fun ⟨⟨_, htp⟩, hνZ⟩ ↦ ⟨hνZ, htp⟩⟩
  have hstrong_le : ∀ Z ∈ L, typeLT Z ≤ typeLT (monoTargetSet c α D AA x ∩ Z : Set Y) := by
    intro Z hZ
    rw [← hinter Z hZ]
    exact hxL Z hZ
  have hMsub : monoTargetSet c α D AA x ⊆ D := fun _ hν ↦ (mem_monoTargetSet_iff.mp hν).1
  rw [hLstrong (monoTargetSet c α D AA x) hMsub hstrong_le]

/-- Singleton specialization: under `α → (k, γ)^2` with `α > 1` additively indecomposable, if
a $2$-coloring `c` on a well-ordered type `X` has neither a $0$-monochromatic $(2k)$-element
`Finset` nor a $1$-monochromatic subset of order type `γ`, and `tp A ≥ α`, `tp A' ≥ α`, then
`{x ∈ A' | α ≤ tp (monoNbr c 1 x ∩ A)}` has order type `≥ α`. -/
theorem claim9_singleton {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {α γ : Ordinal.{u}} {k : ℕ} {c : {s : Finset X // s.card = 2} → Fin 2}
    (hpart : PartitionArrow₂ α (k : Ordinal.{u}) γ)
    (hα : IsPrincipal (· + ·) α) (hα1 : 1 < α)
    (hno0 : ¬ ∃ U : Finset X, U.card = 2 * k ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ U → c s = 0)
    (hno1 : ¬ ∃ H : Set X, typeLT H = γ ∧
      ∀ s : {s : Finset X // s.card = 2}, (s.1 : Set X) ⊆ H → c s = 1)
    {A A' : Set X} (hA : α ≤ typeLT A) (hA' : α ≤ typeLT A') :
    α ≤ typeLT {x ∈ A' | α ≤ typeLT (monoNbr c 1 x ∩ A : Set X)} := by
  have h9 := claim9 (Y := PUnit.{1}) (D := (Set.univ : Set PUnit.{1}))
    hpart hα hα1 hno0 hno1 hA' (AA := fun _ ↦ A) (fun _ _ ↦ hA)
  refine h9.trans (typeLT_subset_le fun x ⟨hxA', hxM⟩ ↦ ⟨hxA', ?_⟩)
  have h1 : (0 : Ordinal.{0}) < typeLT (monoTargetSet c α (Set.univ : Set PUnit.{1})
      (fun _ ↦ A) x) := by
    have hpos : (0 : Ordinal.{0}) < typeLT (Set.univ : Set PUnit.{1}) := by
      rw [typeLT_univ, type_eq_one_of_unique]
      exact zero_lt_one
    exact hpos.trans_le hxM
  rw [pos_iff_ne_zero, ne_eq, type_eq_zero_iff_isEmpty, Set.isEmpty_coe_sort] at h1
  obtain ⟨_, hu⟩ := Set.nonempty_iff_ne_empty.mpr h1
  exact (mem_monoTargetSet_iff.mp hu).2

end SectionFiveClaims

end Papers.arxiv_2104_11613
