module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Lluis Godo, Paula
   Menchón, Ricardo O. Rodriguez, "Algebras and relational frames for G\"{o}del modal logic and
   some of its extensions", arXiv:2110.02528, https://arxiv.org/abs/2110.02528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02528.Defs
public import Papers.arxiv_2110_02528.Representation
public import Papers.arxiv_2110_02528.TwoRelationFrames

import PaperLib.Order.UpperLower.Functoriality

/-!
# Dunn and Fischer Servi Extensions and Basic Frames (`arXiv:2110.02528`)

Formalizes Section 5 (``, excluding the two final separating examples) of
Flaminio, Godo, Menchón, and Rodriguez, *Algebras and relational frames for Gödel modal logic and
some of its extensions* (`arXiv:2110.02528`):
1. Boolean-element closure in Dunn algebras and `(D2) ↔ (FS1)`.
2. Basic frames (`IsBasicFrame`) and `((HeytingSpectrum A)ᵒᵈ, canonicalRel A)`.
3. Canonical correspondence (`CJteo`) for `(D1)`, `(D2)`, `(FS2)` and derived frame conditions.
4. Single-relation representations for Dunn (`dunnCanonicalAlgebra`, `dunnReprHom`,
   `dunnReprEquiv`) and Fischer Servi / HK1 (`fsComplexAlgebra`, `fsCanonicalAlgebra`,
   `fsReprHom`, `fsReprEquiv`) algebras.
5. Finite frame isomorphism (`forestFrameIsoCanonical`) and OR-closure correspondence (`keyD1`).

## Main declarations (`Papers.arxiv_2110_02528`)

`mem_booleanElements_box_of_isDunn`, `mem_booleanElements_diamond_of_isDunn`,
`mem_booleanElements_box_and_diamond_of_isDunn`, `dunn2_iff_fs1`, `IsForestFrame.isBasicFrame_inf`,
`isBasicFrame_iff_exists_isForestFrame`, `canonicalRel_isBasicFrame`,
`dunn1_iff_canonicalBoxRel_eq`, `dunn2_iff_canonicalDiamondRel_eq`, `fs2_iff_canonicalBoxRel_eq`,
`hasP1_canonicalRel_of_dunn1`, `hasP2_canonicalRel_of_dunn2`, `hasCJ1_canonicalRel_of_dunn2`,
`hasCJ2_canonicalRel_of_dunn1`, `isCJForestFrame_canonicalRel_of_isDunn`,
`hasFS1_canonicalRel_of_fs1`, `hasFS2_canonicalRel_of_fs2`,
`isFSForestFrame_canonicalRel_of_isFischerServi`, `dunnCanonicalAlgebra`,
`dunnCanonicalAlgebra_eq_canonicalComplexAlgebra`, `isDunn_dunnCanonicalAlgebra`,
`toLowerSetSpectrum_box_dunn`, `toLowerSetSpectrum_diamond_dunn`, `dunnReprHom`,
`dunnReprHom_injective`, `dunnReprEquiv`, `dunnReprEquiv_box_eq`, `dunnReprEquiv_diamond_eq`,
`fsComplexAlgebra`, `isFischerServi_fsComplexAlgebra`, `fsCanonicalAlgebra`,
`isFischerServi_fsCanonicalAlgebra`, `fsCanonicalAlgebra_eq_canonicalComplexAlgebra`,
`toLowerSetSpectrum_box_fs`, `toLowerSetSpectrum_diamond_fs`, `fsReprHom`, `fsReprHom_injective`,
`fsReprEquiv`, `fsReprEquiv_apply`, `fsReprEquiv_box`, `fsReprEquiv_diamond`,
`bijective_orderIsoSpectrumDual`, `key_box_of_rel`, `key_rel_of_box`, `key_diamond_of_rel`,
`key_rel_of_diamond`, `forestFrameIsoCanonical`, `keyD1_dunn1`, `keyD1_dunn2`, `keyD1_fs2`.

## Source correspondence & errata

`Capitulov2_6.tex` (lines 909–1149, Section 5,
``, `arXiv:2110.02528`). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02528

open HeytingAlgebra HeytingModalAlgebra

/-! ### Boolean elements in Dunn algebras and `(D2) ↔ (FS1)` -/

/-- In any Dunn `HeytingModalAlgebra`, necessity preserves Boolean elements. -/
theorem mem_booleanElements_box_of_isDunn {A : Type*} [HeytingModalAlgebra A] [IsDunn A]
    {a : A} (ha : a ∈ booleanElements A) : box a ∈ booleanElements A := by
  rw [mem_booleanElements_iff] at ha ⊢
  refine eq_top_iff.mpr ((box_top.symm.trans_le (ha ▸ IsDunn.dunn1 a aᶜ)).trans
    (sup_le_sup_left ?_ (box a)))
  rw [← _root_.himp_bot (box a), le_himp_iff, inf_comm]
  exact (IsDunn.dunn2 a aᶜ).trans (by rw [inf_compl_eq_bot, diamond_bot])

/-- In any Dunn `HeytingModalAlgebra`, possibility preserves Boolean elements. -/
theorem mem_booleanElements_diamond_of_isDunn {A : Type*} [HeytingModalAlgebra A] [IsDunn A]
    {a : A} (ha : a ∈ booleanElements A) : diamond a ∈ booleanElements A := by
  rw [mem_booleanElements_iff] at ha ⊢
  refine eq_top_iff.mpr ((box_top.symm.trans_le (((sup_comm aᶜ a).trans ha) ▸
    IsDunn.dunn1 aᶜ a)).trans ((sup_le_sup_right ?_ (diamond a)).trans_eq (sup_comm _ _)))
  rw [← _root_.himp_bot (diamond a), le_himp_iff]
  exact (IsDunn.dunn2 aᶜ a).trans (by rw [compl_inf_eq_bot, diamond_bot])

/-- In any Dunn `HeytingModalAlgebra`, both `box` and `diamond` preserve Boolean elements. -/
theorem mem_booleanElements_box_and_diamond_of_isDunn {A : Type*} [HeytingModalAlgebra A]
    [IsDunn A] {a : A} (ha : a ∈ booleanElements A) :
    box a ∈ booleanElements A ∧ diamond a ∈ booleanElements A :=
  ⟨mem_booleanElements_box_of_isDunn ha, mem_booleanElements_diamond_of_isDunn ha⟩

/-- In any `HeytingModalAlgebra`, `(D2)` is equivalent to `(FS1)`. -/
theorem dunn2_iff_fs1 {A : Type*} [HeytingModalAlgebra A] :
    (∀ a b : A, box a ⊓ diamond b ≤ diamond (a ⊓ b)) ↔
      (∀ a b : A, diamond (a ⇨ b) ≤ box a ⇨ diamond b) := by
  refine ⟨fun h a b ↦ ?_, fun h a b ↦ ?_⟩
  · rw [le_himp_iff, inf_comm]; exact (h a (a ⇨ b)).trans (diamond_mono inf_himp_le)
  · rw [inf_comm, ← le_himp_iff]
    exact (diamond_mono (le_himp_iff.mpr (le_inf inf_le_right inf_le_left))).trans (h a (a ⊓ b))

/-! ### Basic frames -/

/-- Every forest frame `(X, RBox, RDiamond)` induces a basic frame `(X, RBox ⊓ RDiamond)`. -/
theorem IsForestFrame.isBasicFrame_inf {X : Type*} [PartialOrder X]
    {RBox RDiamond : X → X → Prop} (h : IsForestFrame X RBox RDiamond) :
    IsBasicFrame X (RBox ⊓ RDiamond) := ⟨h.1, RBox, RDiamond, h.2.1, h.2.2, rfl⟩

/-- A frame `(X, R)` is a basic frame iff `R = RBox ⊓ RDiamond` for a forest frame. -/
theorem isBasicFrame_iff_exists_isForestFrame {X : Type*} [PartialOrder X] {R : X → X → Prop} :
    IsBasicFrame X R ↔
      ∃ RBox RDiamond : X → X → Prop, IsForestFrame X RBox RDiamond ∧ R = RBox ⊓ RDiamond :=
  ⟨fun ⟨hX, RB, RD, hM, hA, hR⟩ ↦ ⟨RB, RD, isForestFrame_iff.mpr ⟨hX, hM, hA⟩, hR⟩,
    fun ⟨RB, RD, hF, hR⟩ ↦ ⟨hF.1, RB, RD, hF.2.1, hF.2.2, hR⟩⟩

/-- For any Gödel algebra with operators `A`, `((HeytingSpectrum A)ᵒᵈ, canonicalRel A)` is a
basic frame. -/
theorem canonicalRel_isBasicFrame (A : Type*) [HeytingModalAlgebra A]
    [HeytingAlgebra.IsGodelAlgebra A] : IsBasicFrame (HeytingSpectrum A)ᵒᵈ (canonicalRel A) :=
  canonicalRel_eq_inf A ▸ (canonicalForestFrame_isForestFrame (A := A)).isBasicFrame_inf

/-! ### Canonical correspondence for `(D1)`, `(D2)`, and `(FS2)` -/

private lemma canonicalBoxRel_comp_geRel_le {A : Type*} [HeytingModalAlgebra A] :
    canonicalBoxRel A ∘r (· ≥ ·) ≤ canonicalBoxRel A :=
  fun _ _ ⟨_, hxz, hzy⟩ a ha ↦ hzy (canonicalBoxRel_iff.mp hxz a ha)

private lemma canonicalDiamondRel_comp_leRel_le {A : Type*} [HeytingModalAlgebra A] :
    canonicalDiamondRel A ∘r (· ≤ ·) ≤ canonicalDiamondRel A :=
  fun _ _ ⟨_, hxz, hzy⟩ a ha ↦ canonicalDiamondRel_iff.mp hxz a (hzy ha)

private def diamondPreimageComplIdeal {A : Type*} [HeytingModalAlgebra A]
    (f : (HeytingSpectrum A)ᵒᵈ) : Order.Ideal A where
  carrier := {y : A | diamond y ∉ OrderDual.ofDual f}
  lower' := fun _ _ hxy hy hx ↦ hy ((OrderDual.ofDual f).mem_of_le (diamond_mono hxy) hx)
  nonempty' := ⟨⊥, by
    change diamond (⊥ : A) ∉ _; rw [diamond_bot]; exact (OrderDual.ofDual f).bot_notMem⟩
  directed' := fun x hx y hy ↦ ⟨x ⊔ y, by
    change diamond (x ⊔ y) ∉ _; rw [diamond_sup, HeytingSpectrum.sup_mem_iff]
    exact fun h ↦ h.elim hx hy, le_sup_left, le_sup_right⟩

private lemma exists_canonicalDiamondRel_mem_of_diamond_mem {A : Type*} [HeytingModalAlgebra A]
    {f : (HeytingSpectrum A)ᵒᵈ} {a : A} (ha : diamond a ∈ OrderDual.ofDual f) :
    ∃ g : (HeytingSpectrum A)ᵒᵈ, a ∈ OrderDual.ofDual g ∧ canonicalDiamondRel A f g := by
  have hdisj : Disjoint (Order.PFilter.principal a : Set A)
      (diamondPreimageComplIdeal f : Set A) := by
    rw [Set.disjoint_left]; intro x hax hxI
    rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hax
    exact hxI ((OrderDual.ofDual f).mem_of_le (diamond_mono hax) ha)
  obtain ⟨g, hg, hle, hgd⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨OrderDual.toDual ⟨g, hg⟩, hle (Order.PFilter.mem_principal.mpr le_rfl),
    canonicalDiamondRel_iff.mpr fun _ hy ↦ by_contra fun hdy ↦ Set.disjoint_left.mp hgd hy hdy⟩

/-- In any `HeytingModalAlgebra`, `(D1)` iff `canonicalBoxRel A = canonicalRel A ∘r (· ≥ ·)`. -/
theorem dunn1_iff_canonicalBoxRel_eq {A : Type*} [HeytingModalAlgebra A] :
    (∀ a b : A, box (a ⊔ b) ≤ box a ⊔ diamond b) ↔
      canonicalBoxRel A = canonicalRel A ∘r (· ≥ ·) := by
  refine ⟨fun hd1 ↦ le_antisymm (fun f₁ f₂ hf₁₂ ↦ ?_) ?_, fun heq a b ↦ ?_⟩
  · let f₁' := OrderDual.ofDual f₁; let f₂' := OrderDual.ofDual f₂
    let I : Order.Ideal A :=
      { carrier := {x | ∃ c ∉ f₂', ∃ b, diamond b ∉ f₁' ∧ x ≤ c ⊔ b}
        lower' := fun _ _ hxy ⟨c, hc, b, hb, hy⟩ ↦ ⟨c, hc, b, hb, hxy.trans hy⟩
        nonempty' := ⟨⊥, ⊥, f₂'.bot_notMem, ⊥, diamond_bot (A := A).symm ▸ f₁'.bot_notMem, bot_le⟩
        directed' := fun _ ⟨c₁, hc₁, b₁, hb₁, hx₁⟩ _ ⟨c₂, hc₂, b₂, hb₂, hx₂⟩ ↦
          ⟨_, ⟨c₁ ⊔ c₂, fun hc ↦ (f₂'.sup_mem_iff.mp hc).elim hc₁ hc₂, b₁ ⊔ b₂,
            fun hb ↦ (f₁'.sup_mem_iff.mp (diamond_sup b₁ b₂ ▸ hb)).elim hb₁ hb₂,
            sup_le (hx₁.trans (sup_le_sup le_sup_left le_sup_left))
              (hx₂.trans (sup_le_sup le_sup_right le_sup_right))⟩, le_sup_left, le_sup_right⟩ }
    have hdisj : Disjoint (boxPreimageFilter f₁'.toPFilter : Set A) (I : Set A) := by
      rw [Set.disjoint_left]; rintro x hxF ⟨c, hc, b, hb, hxcb⟩
      exact (f₁'.sup_mem_iff.mp (f₁'.mem_of_le ((box_mono hxcb).trans (hd1 c b))
        ((mem_boxPreimageFilter_iff (f := f₁'.toPFilter)).mp hxF))).elim
        (fun hbc ↦ hc (canonicalBoxRel_iff.mp hf₁₂ c hbc)) hb
    obtain ⟨g, hg, hFg, hgd⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    exact ⟨OrderDual.toDual ⟨g, hg⟩, ⟨canonicalBoxRel_iff.mpr fun _ hx ↦ hFg hx,
      canonicalDiamondRel_iff.mpr fun x hx ↦ by_contra fun hdx ↦ Set.disjoint_left.mp hgd hx
        ⟨⊥, f₂'.bot_notMem, x, hdx, le_sup_right⟩⟩,
      fun x hx ↦ by_contra fun hnx ↦ Set.disjoint_left.mp hgd hx
        ⟨x, hnx, ⊥, diamond_bot (A := A).symm ▸ f₁'.bot_notMem, le_sup_left⟩⟩
  · exact (relComp_mono (canonicalRel_le_canonicalBoxRel A) le_rfl).trans
      canonicalBoxRel_comp_geRel_le
  · by_contra hnot
    obtain ⟨f, hf, hfab, hfbd⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
    obtain ⟨g, hg, hfg, hag⟩ := Order.PFilter.exists_isPrime_ge_notMem (boxPreimageFilter f)
      (fun ha ↦ hfbd (f.mem_of_le le_sup_left ((mem_boxPreimageFilter_iff (f := f)).mp ha)))
    obtain ⟨h, hfh, hgh⟩ := heq ▸ (canonicalBoxRel_iff.mpr fun _ hx ↦
      hfg ((mem_boxPreimageFilter_iff (f := f)).mp hx) :
        canonicalBoxRel A (OrderDual.toDual ⟨f, hf⟩) (OrderDual.toDual ⟨g, hg⟩))
    exact ((OrderDual.ofDual h).sup_mem_iff.mp (hfh.1 (a ⊔ b) hfab)).elim
      (fun ha ↦ hag (hgh ha)) (fun hb ↦ hfbd (f.mem_of_le le_sup_right (hfh.2 b hb)))

/-- In any `HeytingModalAlgebra`, `(D2)` iff `canonicalDiamondRel A = canonicalRel A ∘r (· ≤ ·)`. -/
theorem dunn2_iff_canonicalDiamondRel_eq {A : Type*} [HeytingModalAlgebra A] :
    (∀ a b : A, box a ⊓ diamond b ≤ diamond (a ⊓ b)) ↔
      canonicalDiamondRel A = canonicalRel A ∘r (· ≤ ·) := by
  refine ⟨fun hd2 ↦ le_antisymm (fun f₁ f₂ hf₁₂ ↦ ?_) ?_, fun heq a b ↦ ?_⟩
  · let f₁' := OrderDual.ofDual f₁; let f₂' := OrderDual.ofDual f₂
    let F : Order.PFilter A := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
      (F := {x | ∃ u, box u ∈ f₁' ∧ ∃ v ∈ f₂', u ⊓ v ≤ x})
      ⟨⊤, ⊤, box_top (A := A).symm ▸ f₁'.top_mem, ⊤, f₂'.top_mem, by simp⟩
      (fun _ ⟨u₁, hu₁, v₁, hv₁, h₁⟩ _ ⟨u₂, hu₂, v₂, hv₂, h₂⟩ ↦ ⟨_, ⟨u₁ ⊓ u₂,
        (box_inf u₁ u₂).symm ▸ f₁'.toPFilter.inf_mem hu₁ hu₂, v₁ ⊓ v₂, f₂'.toPFilter.inf_mem hv₁
        hv₂, (by ac_rfl : (u₁ ⊓ u₂) ⊓ (v₁ ⊓ v₂) = (u₁ ⊓ v₁) ⊓ (u₂ ⊓ v₂)).trans_le
          (inf_le_inf h₁ h₂)⟩, inf_le_left, inf_le_right⟩)
      (fun hxy ⟨u, hu, v, hv, h⟩ ↦ ⟨u, hu, v, hv, h.trans hxy⟩)
    have hdisj : Disjoint (F : Set A) (diamondPreimageComplIdeal f₁ : Set A) := by
      rw [Set.disjoint_left]; rintro x ⟨u, hu, v, hv, hle⟩ hxI
      exact hxI (f₁'.mem_of_le ((hd2 u v).trans (diamond_mono hle))
        (f₁'.toPFilter.inf_mem hu (canonicalDiamondRel_iff.mp hf₁₂ v hv)))
    obtain ⟨g, hg, hFg, hgd⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    exact ⟨OrderDual.toDual ⟨g, hg⟩, ⟨canonicalBoxRel_iff.mpr fun u hu ↦ hFg
        ⟨u, hu, ⊤, f₂'.top_mem, inf_le_left⟩, canonicalDiamondRel_iff.mpr fun _ hy ↦
        by_contra fun hdy ↦ Set.disjoint_left.mp hgd hy hdy⟩,
      fun v hv ↦ hFg ⟨⊤, box_top (A := A).symm ▸ f₁'.top_mem, v, hv, inf_le_right⟩⟩
  · exact (relComp_mono (canonicalRel_le_canonicalDiamondRel A) le_rfl).trans
      canonicalDiamondRel_comp_leRel_le
  · by_contra hnot
    obtain ⟨f, hf, hfab, hfdab⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
    obtain ⟨g, hbg, hfg⟩ := exists_canonicalDiamondRel_mem_of_diamond_mem
      (f := OrderDual.toDual ⟨f, hf⟩) (f.mem_of_le inf_le_right hfab)
    obtain ⟨h, hfh, hhg⟩ := heq ▸ hfg
    exact hfdab (hfh.2 (a ⊓ b) ((OrderDual.ofDual h).toPFilter.inf_mem
      (hfh.1 a (f.mem_of_le inf_le_left hfab)) (hhg hbg)))

/-- In any `HeytingModalAlgebra`, `(FS2)` iff `canonicalBoxRel A = (· ≥ ·) ∘r canonicalRel A`. -/
theorem fs2_iff_canonicalBoxRel_eq {A : Type*} [HeytingModalAlgebra A] :
    (∀ a b : A, diamond a ⇨ box b ≤ box (a ⇨ b)) ↔
      canonicalBoxRel A = (· ≥ ·) ∘r canonicalRel A := by
  refine ⟨fun hfs2 ↦ le_antisymm (fun f₁ f₂ hf₁₂ ↦ ?_) ?_, fun heq a b ↦ ?_⟩
  · let f₁' := OrderDual.ofDual f₁; let f₂' := OrderDual.ofDual f₂
    let F : Order.PFilter A := Order.IsPFilter.toPFilter <| Order.IsPFilter.of_def
      (F := {x | ∃ u ∈ f₁', ∃ a ∈ f₂', u ⊓ diamond a ≤ x})
      ⟨⊤, ⊤, f₁'.top_mem, ⊤, f₂'.top_mem, inf_le_left⟩
      (fun _ ⟨u₁, hu₁, a₁, ha₁, h₁⟩ _ ⟨u₂, hu₂, a₂, ha₂, h₂⟩ ↦ ⟨_, ⟨u₁ ⊓ u₂,
        f₁'.toPFilter.inf_mem hu₁ hu₂, a₁ ⊓ a₂, f₂'.toPFilter.inf_mem ha₁ ha₂,
        (inf_le_inf_left _ (diamond_inf_le a₁ a₂)).trans ((by ac_rfl : (u₁ ⊓ u₂) ⊓
          (diamond a₁ ⊓ diamond a₂) = (u₁ ⊓ diamond a₁) ⊓ (u₂ ⊓ diamond a₂)).trans_le
            (inf_le_inf h₁ h₂))⟩, inf_le_left, inf_le_right⟩)
      (fun hxy ⟨u, hu, a, ha, h⟩ ↦ ⟨u, hu, a, ha, h.trans hxy⟩)
    let I : Order.Ideal A :=
      { carrier := {y | ∃ b ∉ f₂', y ≤ box b}
        lower' := fun _ _ hxy ⟨b, hb, hy⟩ ↦ ⟨b, hb, hxy.trans hy⟩
        nonempty' := ⟨⊥, ⊥, f₂'.bot_notMem, bot_le⟩
        directed' := fun _ ⟨b₁, hb₁, h₁⟩ _ ⟨b₂, hb₂, h₂⟩ ↦ ⟨_, ⟨b₁ ⊔ b₂, fun hb ↦
          (f₂'.sup_mem_iff.mp hb).elim hb₁ hb₂, (sup_le_sup h₁ h₂).trans (le_box_sup b₁ b₂)⟩,
          le_sup_left, le_sup_right⟩ }
    have hdisj : Disjoint (F : Set A) (I : Set A) := by
      rw [Set.disjoint_left]; rintro x ⟨u, hu, a, ha, h₁⟩ ⟨b, hb, h₂⟩
      exact hb (f₂'.mem_of_le inf_himp_le (f₂'.toPFilter.inf_mem ha
        (canonicalBoxRel_iff.mp hf₁₂ (a ⇨ b) (f₁'.mem_of_le
          ((le_himp_iff.mpr (h₁.trans h₂)).trans (hfs2 a b)) hu))))
    obtain ⟨g, hg, hFg, hgd⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
    exact ⟨OrderDual.toDual ⟨g, hg⟩, fun u hu ↦ hFg ⟨u, hu, ⊤, f₂'.top_mem, inf_le_left⟩,
      canonicalBoxRel_iff.mpr fun b hb ↦ by_contra fun hnb ↦
        Set.disjoint_left.mp hgd hb ⟨b, hnb, le_rfl⟩,
      canonicalDiamondRel_iff.mpr fun a ha ↦ hFg ⟨⊤, f₁'.top_mem, a, ha, inf_le_right⟩⟩
  · exact (relComp_mono le_rfl (canonicalRel_le_canonicalBoxRel A)).trans
      (hasMonoFirst_iff_geRel_comp_le.mp hasMonoFirst_canonicalBoxRel)
  · by_contra hnot
    obtain ⟨f₁, hf₁, hdb, hnb⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnot
    obtain ⟨f₂, hf₂, hf₁₂, haf₂, hbf₂⟩ := Order.PFilter.himp_notMem_iff_exists_isPrime
      (boxPreimageFilter f₁) a b |>.mp fun hm ↦ hnb ((mem_boxPreimageFilter_iff (f := f₁)).mp hm)
    obtain ⟨f₃, hf₁₃, hf₃₂⟩ := heq ▸ (canonicalBoxRel_iff.mpr fun _ hx ↦
      hf₁₂ ((mem_boxPreimageFilter_iff (f := f₁)).mp hx) :
        canonicalBoxRel A (OrderDual.toDual ⟨f₁, hf₁⟩) (OrderDual.toDual ⟨f₂, hf₂⟩))
    exact hbf₂ (hf₃₂.1 b ((OrderDual.ofDual f₃).mem_of_le inf_himp_le
      ((OrderDual.ofDual f₃).toPFilter.inf_mem (hf₃₂.2 a haf₂) (hf₁₃ hdb))))

/-- `(D1)` implies `(P1)` for `canonicalRel A`. -/
theorem hasP1_canonicalRel_of_dunn1 {A : Type*} [HeytingModalAlgebra A]
    (h1 : ∀ a b : A, box (a ⊔ b) ≤ box a ⊔ diamond b) : HasP1 (canonicalRel A) :=
  hasP1_iff.mpr <| (dunn1_iff_canonicalBoxRel_eq.mp h1).symm ▸ (relComp_mono le_rfl
    (canonicalRel_le_canonicalBoxRel A)).trans
    (hasMonoFirst_iff_geRel_comp_le.mp hasMonoFirst_canonicalBoxRel)

/-- `(D2)` implies `(P2)` for `canonicalRel A`. -/
theorem hasP2_canonicalRel_of_dunn2 {A : Type*} [HeytingModalAlgebra A]
    (h2 : ∀ a b : A, box a ⊓ diamond b ≤ diamond (a ⊓ b)) : HasP2 (canonicalRel A) :=
  hasP2_iff.mpr <| (dunn2_iff_canonicalDiamondRel_eq.mp h2).symm ▸ (relComp_mono le_rfl
    (canonicalRel_le_canonicalDiamondRel A)).trans
    (hasAntiFirst_iff_leRel_comp_le.mp hasAntiFirst_canonicalDiamondRel)

/-- `(D2)` implies `(CJ1)` for `canonicalRel A`. -/
theorem hasCJ1_canonicalRel_of_dunn2 {A : Type*} [HeytingModalAlgebra A]
    (h2 : ∀ a b : A, box a ⊓ diamond b ≤ diamond (a ⊓ b)) : HasCJ1 (canonicalRel A) :=
  hasCJ1_iff_hasP2.mpr (hasP2_canonicalRel_of_dunn2 h2)

/-- `(D1)` implies `(CJ2)` for `canonicalRel A`. -/
theorem hasCJ2_canonicalRel_of_dunn1 {A : Type*} [HeytingModalAlgebra A]
    (h1 : ∀ a b : A, box (a ⊔ b) ≤ box a ⊔ diamond b) : HasCJ2 (canonicalRel A) :=
  hasCJ2_iff_hasP1.mpr (hasP1_canonicalRel_of_dunn1 h1)

/-- For any Dunn Gödel algebra with operators `A`, `((HeytingSpectrum A)ᵒᵈ, canonicalRel A)` is a
CJ-forest frame. -/
theorem isCJForestFrame_canonicalRel_of_isDunn (A : Type*) [HeytingModalAlgebra A]
    [HeytingAlgebra.IsGodelAlgebra A] [IsDunn A] :
    IsCJForestFrame (HeytingSpectrum A)ᵒᵈ (canonicalRel A) :=
  ⟨HeytingSpectrum.isForestPoset_orderDual A,
    hasCJ1_canonicalRel_of_dunn2 IsDunn.dunn2, hasCJ2_canonicalRel_of_dunn1 IsDunn.dunn1⟩

/-- `(FS1)` implies `(FS1)` on `canonicalRel A`. -/
theorem hasFS1_canonicalRel_of_fs1 {A : Type*} [HeytingModalAlgebra A]
    (hfs1 : ∀ a b : A, diamond (a ⇨ b) ≤ box a ⇨ diamond b) : HasFS1 (canonicalRel A) :=
  hasFS1_iff_hasP2.mpr (hasP2_canonicalRel_of_dunn2 (dunn2_iff_fs1.mpr hfs1))

/-- `(FS2)` implies `(FS2)` on `canonicalRel A`. -/
theorem hasFS2_canonicalRel_of_fs2 {A : Type*} [HeytingModalAlgebra A]
    (hfs2 : ∀ a b : A, diamond a ⇨ box b ≤ box (a ⇨ b)) : HasFS2 (canonicalRel A) :=
  hasFS2_iff.mpr <| (fs2_iff_canonicalBoxRel_eq.mp hfs2).symm ▸
    (relComp_mono (canonicalRel_le_canonicalBoxRel A) le_rfl).trans canonicalBoxRel_comp_geRel_le

/-- For any Fischer Servi Gödel algebra with operators `A`,
`((HeytingSpectrum A)ᵒᵈ, canonicalRel A)` is an FS-forest frame. -/
theorem isFSForestFrame_canonicalRel_of_isFischerServi (A : Type*) [HeytingModalAlgebra A]
    [HeytingAlgebra.IsGodelAlgebra A] [IsFischerServi A] :
    IsFSForestFrame (HeytingSpectrum A)ᵒᵈ (canonicalRel A) :=
  ⟨HeytingSpectrum.isForestPoset_orderDual A,
    hasFS1_canonicalRel_of_fs1 IsFischerServi.fs1, hasFS2_canonicalRel_of_fs2 IsFischerServi.fs2⟩

private lemma toLowerSetSpectrum_diamond_of_dunn2 {A : Type*} [HeytingModalAlgebra A]
    (hd2 : ∀ a b : A, box a ⊓ diamond b ≤ diamond (a ⊓ b)) (a : A) :
    HeytingAlgebra.toLowerSetSpectrum (diamond a) =
      lowerDiamondOp (canonicalRel A) (hasP2_canonicalRel_of_dunn2 hd2)
        (HeytingAlgebra.toLowerSetSpectrum a) := by
  ext P; simp only [SetLike.mem_coe, HeytingAlgebra.mem_toLowerSetSpectrum_iff,
    mem_lowerDiamondOp_iff]
  refine ⟨fun haP ↦ ?_, fun ⟨_, haQ, hPQ⟩ ↦ (canonicalDiamondRel_iff.mp hPQ.2) a haQ⟩
  obtain ⟨Q, haQ, hPQ⟩ := exists_canonicalDiamondRel_mem_of_diamond_mem haP
  obtain ⟨R, hPR, hRQ⟩ := (dunn2_iff_canonicalDiamondRel_eq.mp hd2 ▸ hPQ); exact ⟨R, hRQ haQ, hPR⟩

/-! ### Single-relation representation for Dunn algebras -/

/-- Single-relation canonical `HeytingModalAlgebra` on `LowerSet (HeytingSpectrum A)ᵒᵈ` induced by
`canonicalRel A` for any Dunn algebra `A`. -/
@[instance_reducible]
def dunnCanonicalAlgebra (A : Type*) [HeytingModalAlgebra A] [IsDunn A] :
    HeytingModalAlgebra (LowerSet (HeytingSpectrum A)ᵒᵈ) :=
  complexHeytingModalAlgebra (hasP1_canonicalRel_of_dunn1 IsDunn.dunn1)
    (hasP2_canonicalRel_of_dunn2 IsDunn.dunn2)

/-- Necessity operator of `dunnCanonicalAlgebra A` acts as `lowerBoxOp (canonicalRel A)`. -/
@[simp, grind =]
lemma dunnCanonicalAlgebra_box (A : Type*) [HeytingModalAlgebra A] [IsDunn A]
    (s : LowerSet (HeytingSpectrum A)ᵒᵈ) :
    @HeytingModalAlgebra.box _ (dunnCanonicalAlgebra A) s =
      lowerBoxOp (canonicalRel A) (hasP1_canonicalRel_of_dunn1 IsDunn.dunn1) s := rfl

/-- Possibility operator of `dunnCanonicalAlgebra A` acts as `lowerDiamondOp (canonicalRel A)`. -/
@[simp, grind =]
lemma dunnCanonicalAlgebra_diamond (A : Type*) [HeytingModalAlgebra A] [IsDunn A]
    (s : LowerSet (HeytingSpectrum A)ᵒᵈ) :
    @HeytingModalAlgebra.diamond _ (dunnCanonicalAlgebra A) s =
      lowerDiamondOp (canonicalRel A) (hasP2_canonicalRel_of_dunn2 IsDunn.dunn2) s := rfl

/-- For every Dunn `HeytingModalAlgebra`, `dunnCanonicalAlgebra A = canonicalComplexAlgebra A`. -/
theorem dunnCanonicalAlgebra_eq_canonicalComplexAlgebra (A : Type*) [HeytingModalAlgebra A]
    [IsDunn A] : dunnCanonicalAlgebra A = canonicalComplexAlgebra A :=
  complexHeytingModalAlgebra_eq_of_eq _ _ _ _
    ((funext (lowerBoxOp_comp_geRel (hasP1_canonicalRel_of_dunn1 IsDunn.dunn1)
      (hasP1_canonicalRel_of_dunn1 IsDunn.dunn1).comp_geRel)).symm.trans
      (lowerBoxOp_eq_of_eq _ _ (dunn1_iff_canonicalBoxRel_eq.mp IsDunn.dunn1).symm))
    ((funext (lowerDiamondOp_comp_leRel (hasP2_canonicalRel_of_dunn2 IsDunn.dunn2)
      (hasP2_canonicalRel_of_dunn2 IsDunn.dunn2).comp_leRel)).symm.trans
      (lowerDiamondOp_eq_of_eq _ _ (dunn2_iff_canonicalDiamondRel_eq.mp IsDunn.dunn2).symm))

/-- The single-relation canonical algebra `dunnCanonicalAlgebra A` satisfies Dunn's axioms. -/
theorem isDunn_dunnCanonicalAlgebra (A : Type*) [HeytingModalAlgebra A] [IsDunn A] :
    @IsDunn _ (dunnCanonicalAlgebra A) :=
  let _ := dunnCanonicalAlgebra A
  { dunn1 := fun a _ P hP ↦ by
      by_cases ha : P ∈ lowerBoxOp (canonicalRel A) (hasP1_canonicalRel_of_dunn1 IsDunn.dunn1) a
      · exact Or.inl ha
      · rw [mem_lowerBoxOp_iff] at ha; push Not at ha; obtain ⟨Q, hPQ, hQa⟩ := ha
        exact Or.inr ⟨Q, ((hP Q hPQ) : Q ∈ a ∨ _).resolve_left hQa, hPQ⟩
    dunn2 := fun _ _ _ ⟨ha, ⟨Q, hQb, hPQ⟩⟩ ↦ ⟨Q, ⟨ha Q hPQ, hQb⟩, hPQ⟩ }

/-- In any Dunn `HeytingModalAlgebra`, `toLowerSetSpectrum` commutes with `box`. -/
theorem toLowerSetSpectrum_box_dunn {A : Type*} [HeytingModalAlgebra A] [IsDunn A] (a : A) :
    HeytingAlgebra.toLowerSetSpectrum (box a) =
      lowerBoxOp (canonicalRel A) (hasP1_canonicalRel_of_dunn1 IsDunn.dunn1)
        (HeytingAlgebra.toLowerSetSpectrum a) := by
  simpa only [dunnCanonicalAlgebra_box, canonicalComplexAlgebra_box] using
    (toLowerSetSpectrum_box a).trans (congrArg (fun inst ↦ @HeytingModalAlgebra.box _ inst
      (HeytingAlgebra.toLowerSetSpectrum a))
      (dunnCanonicalAlgebra_eq_canonicalComplexAlgebra A)).symm

/-- In any Dunn `HeytingModalAlgebra`, `toLowerSetSpectrum` commutes with `diamond`. -/
theorem toLowerSetSpectrum_diamond_dunn {A : Type*} [HeytingModalAlgebra A] [IsDunn A] (a : A) :
    HeytingAlgebra.toLowerSetSpectrum (diamond a) =
      lowerDiamondOp (canonicalRel A) (hasP2_canonicalRel_of_dunn2 IsDunn.dunn2)
        (HeytingAlgebra.toLowerSetSpectrum a) :=
  toLowerSetSpectrum_diamond_of_dunn2 IsDunn.dunn2 a

/-- Canonical embedding of any Dunn `HeytingModalAlgebra` into `dunnCanonicalAlgebra A`. -/
def dunnReprHom (A : Type*) [HeytingModalAlgebra A] [IsDunn A] :
    @HeytingModalHom A (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (dunnCanonicalAlgebra A) :=
  let _ := dunnCanonicalAlgebra A
  { toFun := HeytingAlgebra.toLowerSetSpectrum
    map_sup' := fun _ _ ↦ by ext P; exact HeytingSpectrum.sup_mem_iff
    map_inf' := fun _ _ ↦ by ext P; exact HeytingSpectrum.inf_mem_iff
    map_bot' := by ext P; exact ⟨fun h ↦ (OrderDual.ofDual P).bot_notMem h, False.elim⟩
    map_himp' := fun _ _ ↦ by
      ext P; simp only [SetLike.mem_coe, HeytingAlgebra.mem_toLowerSetSpectrum_iff,
        LowerSet.mem_himp_iff, HeytingSpectrum.himp_mem_iff]
      exact ⟨fun h Q hQP haQ ↦ h (OrderDual.ofDual Q) hQP haQ, fun h _ hPQ haQ ↦ h hPQ haQ⟩
    map_box' := toLowerSetSpectrum_box_dunn
    map_diamond' := toLowerSetSpectrum_diamond_dunn }

/-- Evaluation of `dunnReprHom A` coincides with `HeytingAlgebra.toLowerSetSpectrum`. -/
@[simp, grind =]
lemma dunnReprHom_apply (A : Type*) [HeytingModalAlgebra A] [IsDunn A] (a : A) :
    @DFunLike.coe _ _ _ (@HeytingModalHom.instFunLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (dunnCanonicalAlgebra A)) (dunnReprHom A) a =
      HeytingAlgebra.toLowerSetSpectrum a := rfl

/-- `dunnReprHom A` is injective for every Dunn `HeytingModalAlgebra`. -/
theorem dunnReprHom_injective (A : Type*) [HeytingModalAlgebra A] [IsDunn A] :
    Function.Injective (@DFunLike.coe _ _ _ (@HeytingModalHom.instFunLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (dunnCanonicalAlgebra A)) (dunnReprHom A)) :=
  HeytingAlgebra.toLowerSetSpectrum_injective

/-- Single-relation representation isomorphism between any finite Dunn `HeytingModalAlgebra` and
`dunnCanonicalAlgebra A`. -/
noncomputable def dunnReprEquiv (A : Type*) [HeytingModalAlgebra A] [IsDunn A] [Finite A] :
    @HeytingModalEquiv A (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (dunnCanonicalAlgebra A) :=
  let _ := dunnCanonicalAlgebra A
  { toRelIso := HeytingAlgebra.lowerSetReprOrderIso A
    map_box' := toLowerSetSpectrum_box_dunn
    map_diamond' := toLowerSetSpectrum_diamond_dunn }

/-- Evaluation of `dunnReprEquiv A` coincides with `HeytingAlgebra.toLowerSetSpectrum`. -/
@[simp, grind =]
lemma dunnReprEquiv_apply (A : Type*) [HeytingModalAlgebra A] [IsDunn A] [Finite A] (a : A) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (dunnCanonicalAlgebra A))) (dunnReprEquiv A) a =
      HeytingAlgebra.toLowerSetSpectrum a := rfl

/-- In a finite Dunn algebra `A`, `r (box a) = β (r a) = β_{R_A} (r a)`. -/
theorem dunnReprEquiv_box_eq (A : Type*) [HeytingModalAlgebra A] [IsDunn A] [Finite A] (a : A) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (dunnCanonicalAlgebra A))) (dunnReprEquiv A) (box a) =
      @HeytingModalAlgebra.box _ (canonicalComplexAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A _ _
          (dunnCanonicalAlgebra A))) (dunnReprEquiv A) a) ∧
    @HeytingModalAlgebra.box _ (canonicalComplexAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A _ _
          (dunnCanonicalAlgebra A))) (dunnReprEquiv A) a) =
      @HeytingModalAlgebra.box _ (dunnCanonicalAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A _ _
          (dunnCanonicalAlgebra A))) (dunnReprEquiv A) a) :=
  ⟨toLowerSetSpectrum_box a, congrArg (fun inst ↦ @HeytingModalAlgebra.box _ inst
    (HeytingAlgebra.toLowerSetSpectrum a)) (dunnCanonicalAlgebra_eq_canonicalComplexAlgebra A).symm⟩

/-- In a finite Dunn algebra `A`, `r (diamond a) = δ (r a) = δ_{R_A} (r a)`. -/
theorem dunnReprEquiv_diamond_eq (A : Type*) [HeytingModalAlgebra A] [IsDunn A] [Finite A]
    (a : A) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (dunnCanonicalAlgebra A)))
        (dunnReprEquiv A) (diamond a) =
      @HeytingModalAlgebra.diamond _ (canonicalComplexAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A _ _
          (dunnCanonicalAlgebra A))) (dunnReprEquiv A) a) ∧
    @HeytingModalAlgebra.diamond _ (canonicalComplexAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A _ _
          (dunnCanonicalAlgebra A))) (dunnReprEquiv A) a) =
      @HeytingModalAlgebra.diamond _ (dunnCanonicalAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A _ _
          (dunnCanonicalAlgebra A))) (dunnReprEquiv A) a) :=
  ⟨toLowerSetSpectrum_diamond a, congrArg (fun inst ↦ @HeytingModalAlgebra.diamond _ inst
    (HeytingAlgebra.toLowerSetSpectrum a)) (dunnCanonicalAlgebra_eq_canonicalComplexAlgebra A).symm⟩

/-! ### Fischer Servi / HK1 complex algebras and representation -/

/-- Complex `HeytingModalAlgebra` on `LowerSet X` induced by a single relation `R` satisfying
`(FS1)` using `box := β_{(· ≥ ·) ∘r R}` and `diamond := δ_R`. -/
@[instance_reducible]
def fsComplexAlgebra {X : Type*} [PartialOrder X] {R : X → X → Prop} (hFS1 : HasFS1 R) :
    HeytingModalAlgebra (LowerSet X) := complexHeytingModalAlgebra (hasP1_geRel_comp R) hFS1

/-- Whenever `R` satisfies `(FS1)` and `(FS2)` on a poset `X`, `fsComplexAlgebra hFS1` satisfies
Fischer Servi's axioms. -/
theorem isFischerServi_fsComplexAlgebra {X : Type*} [PartialOrder X] {R : X → X → Prop}
    (hFS1 : HasFS1 R) (hFS2 : HasFS2 R) : @IsFischerServi _ (fsComplexAlgebra hFS1) :=
  let _ := fsComplexAlgebra hFS1
  { fs1 := fun a b y ⟨z, hzab, hyz⟩ ↦ LowerSet.mem_himp_iff.mpr fun x hxy hx ↦ by
      obtain ⟨w, hxw, hwz⟩ := hFS1 x z ⟨y, hxy, hyz⟩
      exact ⟨w, LowerSet.mem_himp_iff.mp ((a ⇨ b).lower hwz hzab) le_rfl
        (hx w ⟨x, le_rfl, hxw⟩), hxw⟩
    fs2 := fun a b y hy w ⟨u, hyu, hwu⟩ ↦ LowerSet.mem_himp_iff.mpr fun t htu hta ↦ by
      obtain ⟨s, hus, hst⟩ := hFS2 u t ⟨w, hwu, htu⟩
      exact (LowerSet.mem_himp_iff.mp hy (hus.trans hyu) ⟨t, hta, hst⟩) t ⟨s, le_rfl, hst⟩ }

/-- Canonical single-relation complex algebra `fsComplexAlgebra` on `(HeytingSpectrum A)ᵒᵈ` for
any Fischer Servi `HeytingModalAlgebra` `A`. -/
@[instance_reducible]
def fsCanonicalAlgebra (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A] :
    HeytingModalAlgebra (LowerSet (HeytingSpectrum A)ᵒᵈ) :=
  fsComplexAlgebra (hasFS1_canonicalRel_of_fs1 IsFischerServi.fs1)

/-- Necessity operator of `fsCanonicalAlgebra A`. -/
@[simp, grind =]
lemma fsCanonicalAlgebra_box (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A]
    (s : LowerSet (HeytingSpectrum A)ᵒᵈ) :
    @HeytingModalAlgebra.box _ (fsCanonicalAlgebra A) s =
      lowerBoxOp ((· ≥ ·) ∘r canonicalRel A) (hasP1_geRel_comp (canonicalRel A)) s := rfl

/-- Possibility operator of `fsCanonicalAlgebra A`. -/
@[simp, grind =]
lemma fsCanonicalAlgebra_diamond (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A]
    (s : LowerSet (HeytingSpectrum A)ᵒᵈ) :
    @HeytingModalAlgebra.diamond _ (fsCanonicalAlgebra A) s =
      lowerDiamondOp (canonicalRel A) (hasFS1_canonicalRel_of_fs1 IsFischerServi.fs1) s := rfl

/-- `fsCanonicalAlgebra A` satisfies Fischer Servi's axioms. -/
theorem isFischerServi_fsCanonicalAlgebra (A : Type*) [HeytingModalAlgebra A]
    [IsFischerServi A] : @IsFischerServi _ (fsCanonicalAlgebra A) :=
  isFischerServi_fsComplexAlgebra
    (hasFS1_canonicalRel_of_fs1 IsFischerServi.fs1) (hasFS2_canonicalRel_of_fs2 IsFischerServi.fs2)

/-- For every Fischer Servi `HeytingModalAlgebra`, `fsCanonicalAlgebra A` coincides with
`canonicalComplexAlgebra A`. -/
theorem fsCanonicalAlgebra_eq_canonicalComplexAlgebra (A : Type*) [HeytingModalAlgebra A]
    [IsFischerServi A] : fsCanonicalAlgebra A = canonicalComplexAlgebra A :=
  complexHeytingModalAlgebra_eq_of_eq _ _ _ _
    (lowerBoxOp_eq_of_eq (hasP1_geRel_comp (canonicalRel A))
      (hasMonoFirst_canonicalBoxRel (A := A)).hasP1
      (fs2_iff_canonicalBoxRel_eq.mp IsFischerServi.fs2).symm)
    ((funext (lowerDiamondOp_comp_leRel (hasFS1_canonicalRel_of_fs1 IsFischerServi.fs1)
      (HasP2.comp_leRel (hasFS1_canonicalRel_of_fs1 IsFischerServi.fs1)))).symm.trans
      (lowerDiamondOp_eq_of_eq _ _
        (dunn2_iff_canonicalDiamondRel_eq.mp (dunn2_iff_fs1.mpr IsFischerServi.fs1)).symm))

/-- In any Fischer Servi `HeytingModalAlgebra`, `toLowerSetSpectrum` commutes with `box`. -/
theorem toLowerSetSpectrum_box_fs {A : Type*} [HeytingModalAlgebra A] [IsFischerServi A] (a : A) :
    HeytingAlgebra.toLowerSetSpectrum (box a) =
      lowerBoxOp ((· ≥ ·) ∘r canonicalRel A) (hasP1_geRel_comp (canonicalRel A))
        (HeytingAlgebra.toLowerSetSpectrum a) := by
  simpa only [fsCanonicalAlgebra_box, canonicalComplexAlgebra_box] using
    (toLowerSetSpectrum_box a).trans (congrArg (fun inst ↦ @HeytingModalAlgebra.box _ inst
      (HeytingAlgebra.toLowerSetSpectrum a))
      (fsCanonicalAlgebra_eq_canonicalComplexAlgebra A)).symm

/-- In any Fischer Servi `HeytingModalAlgebra`, `toLowerSetSpectrum` commutes with `diamond`. -/
theorem toLowerSetSpectrum_diamond_fs {A : Type*} [HeytingModalAlgebra A] [IsFischerServi A]
    (a : A) :
    HeytingAlgebra.toLowerSetSpectrum (diamond a) =
      lowerDiamondOp (canonicalRel A) (hasFS1_canonicalRel_of_fs1 IsFischerServi.fs1)
        (HeytingAlgebra.toLowerSetSpectrum a) :=
  toLowerSetSpectrum_diamond_of_dunn2 (dunn2_iff_fs1.mpr IsFischerServi.fs1) a

/-- Canonical HK1-algebra embedding of any Fischer Servi `HeytingModalAlgebra` into
`fsCanonicalAlgebra A`. -/
def fsReprHom (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A] :
    @HeytingModalHom A (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (fsCanonicalAlgebra A) :=
  let _ := fsCanonicalAlgebra A
  { toFun := HeytingAlgebra.toLowerSetSpectrum
    map_sup' := fun _ _ ↦ by ext P; exact HeytingSpectrum.sup_mem_iff
    map_inf' := fun _ _ ↦ by ext P; exact HeytingSpectrum.inf_mem_iff
    map_bot' := by ext P; exact ⟨fun h ↦ (OrderDual.ofDual P).bot_notMem h, False.elim⟩
    map_himp' := fun _ _ ↦ by
      ext P; simp only [SetLike.mem_coe, HeytingAlgebra.mem_toLowerSetSpectrum_iff,
        LowerSet.mem_himp_iff, HeytingSpectrum.himp_mem_iff]
      exact ⟨fun h Q hQP haQ ↦ h (OrderDual.ofDual Q) hQP haQ, fun h _ hPQ haQ ↦ h hPQ haQ⟩
    map_box' := toLowerSetSpectrum_box_fs
    map_diamond' := toLowerSetSpectrum_diamond_fs }

/-- Evaluation of `fsReprHom A` coincides with `HeytingAlgebra.toLowerSetSpectrum`. -/
@[simp, grind =]
lemma fsReprHom_apply (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A] (a : A) :
    @DFunLike.coe _ _ _ (@HeytingModalHom.instFunLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (fsCanonicalAlgebra A)) (fsReprHom A) a =
      HeytingAlgebra.toLowerSetSpectrum a := rfl

/-- `fsReprHom A` is injective for every Fischer Servi `HeytingModalAlgebra`. -/
theorem fsReprHom_injective (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A] :
    Function.Injective (@DFunLike.coe _ _ _ (@HeytingModalHom.instFunLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (fsCanonicalAlgebra A)) (fsReprHom A)) :=
  HeytingAlgebra.toLowerSetSpectrum_injective

/-- Single-relation representation isomorphism between any finite Fischer Servi
`HeytingModalAlgebra` and `fsCanonicalAlgebra A`. -/
noncomputable def fsReprEquiv (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A] [Finite A] :
    @HeytingModalEquiv A (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (fsCanonicalAlgebra A) :=
  let _ := fsCanonicalAlgebra A
  { toRelIso := HeytingAlgebra.lowerSetReprOrderIso A
    map_box' := toLowerSetSpectrum_box_fs
    map_diamond' := toLowerSetSpectrum_diamond_fs }

/-- Evaluation of `fsReprEquiv A` coincides with `HeytingAlgebra.toLowerSetSpectrum`. -/
@[simp, grind =]
lemma fsReprEquiv_apply (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A] [Finite A]
    (a : A) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (fsCanonicalAlgebra A))) (fsReprEquiv A) a =
      HeytingAlgebra.toLowerSetSpectrum a := rfl

/-- `fsReprEquiv A` commutes with `box`. -/
theorem fsReprEquiv_box (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A] [Finite A]
    (a : A) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (fsCanonicalAlgebra A))) (fsReprEquiv A) (box a) =
      @HeytingModalAlgebra.box _ (fsCanonicalAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A _ _
          (fsCanonicalAlgebra A))) (fsReprEquiv A) a) :=
  let _ := fsCanonicalAlgebra A; HeytingModalHomClass.map_box (fsReprEquiv A) a

/-- `fsReprEquiv A` commutes with `diamond`. -/
theorem fsReprEquiv_diamond (A : Type*) [HeytingModalAlgebra A] [IsFischerServi A] [Finite A]
    (a : A) :
    @DFunLike.coe _ _ _ (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A
      (LowerSet (HeytingSpectrum A)ᵒᵈ) _ (fsCanonicalAlgebra A))) (fsReprEquiv A) (diamond a) =
      @HeytingModalAlgebra.diamond _ (fsCanonicalAlgebra A) (@DFunLike.coe _ _ _
        (@EquivLike.toFunLike _ _ _ (@HeytingModalEquiv.instEquivLike A _ _
          (fsCanonicalAlgebra A))) (fsReprEquiv A) a) :=
  let _ := fsCanonicalAlgebra A; HeytingModalHomClass.map_diamond (fsReprEquiv A) a

/-! ### Frame duality isomorphism and OR-closure correspondence -/

/-- Order isomorphism `X ≃o (HeytingSpectrum (LowerSet X))ᵒᵈ` for any finite poset `X`. -/
noncomputable def bijective_orderIsoSpectrumDual (X : Type*) [PartialOrder X] [Finite X] :
    X ≃o (HeytingSpectrum (LowerSet X))ᵒᵈ := LowerSet.orderIsoSpectrumDual X

/-- Evaluation of `bijective_orderIsoSpectrumDual X` coincides with `LowerSet.toSpectrumDual`. -/
@[simp, grind =]
lemma bijective_orderIsoSpectrumDual_apply (X : Type*) [PartialOrder X] [Finite X] (x : X) :
    bijective_orderIsoSpectrumDual X x = LowerSet.toSpectrumDual x := rfl

/-- If `RBox x y`, then `k x` and `k y` are related by `canonicalBoxRel` on `LowerSet X`. -/
theorem key_box_of_rel {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop}
    (hF : IsForestFrame X RBox RDiamond) {x y : X} (hxy : RBox x y) :
    @canonicalBoxRel (LowerSet X) (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2)
      (LowerSet.toSpectrumDual x) (LowerSet.toSpectrumDual y) :=
  let _ := complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2
  canonicalBoxRel_iff.mpr fun _ hx ↦ hx y hxy

/-- If `RBox ∘r (· ≥ ·) = RBox` and `canonicalBoxRel (k x) (k y)`, then `RBox x y`. -/
theorem key_rel_of_box {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop}
    (hF : IsForestFrame X RBox RDiamond) (hbox : RBox ∘r (· ≥ ·) = RBox) {x y : X}
    (hxy : @canonicalBoxRel (LowerSet X) (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2)
      (LowerSet.toSpectrumDual x) (LowerSet.toSpectrumDual y)) : RBox x y :=
  let _ := complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2
  canonicalBoxRel_iff.mp hxy ⟨{z | RBox x z}, fun _ _ hba ha ↦ hbox ▸ ⟨_, ha, hba⟩⟩ fun _ hz ↦ hz

/-- If `RDiamond x y`, then `k x` and `k y` are related by `canonicalDiamondRel`. -/
theorem key_diamond_of_rel {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop}
    (hF : IsForestFrame X RBox RDiamond) {x y : X} (hxy : RDiamond x y) :
    @canonicalDiamondRel (LowerSet X) (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2)
      (LowerSet.toSpectrumDual x) (LowerSet.toSpectrumDual y) :=
  let _ := complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2
  canonicalDiamondRel_iff.mpr fun _ hy ↦ ⟨y, hy, hxy⟩

/-- If `RDiamond ∘r (· ≤ ·) = RDiamond` and `canonicalDiamondRel (k x) (k y)`, `RDiamond x y`. -/
theorem key_rel_of_diamond {X : Type*} [PartialOrder X] {RBox RDiamond : X → X → Prop}
    (hF : IsForestFrame X RBox RDiamond) (hdia : RDiamond ∘r (· ≤ ·) = RDiamond) {x y : X}
    (hxy : @canonicalDiamondRel (LowerSet X)
      (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2)
      (LowerSet.toSpectrumDual x) (LowerSet.toSpectrumDual y)) : RDiamond x y := by
  let _ := complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2
  obtain ⟨z, hzy, hxz⟩ := canonicalDiamondRel_iff.mp hxy (LowerSet.Iic y)
    (LowerSet.mem_Iic_iff.mpr le_rfl)
  rw [← hdia]; exact ⟨z, hxz, LowerSet.mem_Iic_iff.mp hzy⟩

/-- Any finite forest frame `(X, RBox, RDiamond)` with `RBox ∘r (· ≥ ·) = RBox` and
`RDiamond ∘r (· ≤ ·) = RDiamond` is isomorphic to the canonical frame of `LowerSet X`. -/
noncomputable def forestFrameIsoCanonical {X : Type*} [PartialOrder X] [Finite X]
    {RBox RDiamond : X → X → Prop} (hF : IsForestFrame X RBox RDiamond)
    (hbox : RBox ∘r (· ≥ ·) = RBox) (hdia : RDiamond ∘r (· ≤ ·) = RDiamond) :
    TwoRelFrameIso RBox RDiamond
      (@canonicalBoxRel (LowerSet X) (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2))
      (@canonicalDiamondRel (LowerSet X)
        (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2)) where
  toRelIso := LowerSet.orderIsoSpectrumDual X
  map_boxRel_iff' _ _ := ⟨key_rel_of_box hF hbox, key_box_of_rel hF⟩
  map_diamondRel_iff' _ _ := ⟨key_rel_of_diamond hF hdia, key_diamond_of_rel hF⟩

/-- Evaluation of `forestFrameIsoCanonical` coincides with `LowerSet.toSpectrumDual`. -/
@[simp, grind =]
lemma forestFrameIsoCanonical_apply {X : Type*} [PartialOrder X] [Finite X]
    {RBox RDiamond : X → X → Prop} (hF : IsForestFrame X RBox RDiamond)
    (hbox : RBox ∘r (· ≥ ·) = RBox) (hdia : RDiamond ∘r (· ≤ ·) = RDiamond) (x : X) :
    forestFrameIsoCanonical hF hbox hdia x = LowerSet.toSpectrumDual x := rfl

private lemma rel_eq_comp_iff_of_equiv {X Y : Type*} (e : X ≃ Y) (S₁ T₁ P₁ : X → X → Prop)
    (S₂ T₂ P₂ : Y → Y → Prop) (hS : ∀ x y, S₂ (e x) (e y) ↔ S₁ x y)
    (hT : ∀ x y, T₂ (e x) (e y) ↔ T₁ x y) (hP : ∀ x y, P₂ (e x) (e y) ↔ P₁ x y) :
    S₁ = T₁ ∘r P₁ ↔ S₂ = T₂ ∘r P₂ := by
  refine ⟨fun h ↦ funext fun u ↦ funext fun v ↦ propext ?_,
      fun h ↦ funext fun x ↦ funext fun y ↦ propext ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective u; obtain ⟨y, rfl⟩ := e.surjective v
    rw [hS, h, relComp_iff, relComp_iff]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨e z, (hT _ _).mpr hz, (hP _ _).mpr hzy⟩, fun ⟨w, hw, hwy⟩ ↦ by
      obtain ⟨z, rfl⟩ := e.surjective w; exact ⟨z, (hT _ _).mp hw, (hP _ _).mp hwy⟩⟩
  · rw [← hS, congrFun (congrFun h (e x)) (e y), relComp_iff, relComp_iff]
    exact ⟨fun ⟨w, hw, hwy⟩ ↦ by obtain ⟨z, rfl⟩ := e.surjective w; exact ⟨z, (hT _ _).mp hw,
      (hP _ _).mp hwy⟩, fun ⟨z, hz, hzy⟩ ↦ ⟨e z, (hT _ _).mpr hz, (hP _ _).mpr hzy⟩⟩

private noncomputable def orCloseIso {X : Type*} [PartialOrder X] [Finite X]
    {RBox RDiamond : X → X → Prop} (hF : IsForestFrame X RBox RDiamond) :=
  forestFrameIsoCanonical (isForestFrame_orClose hF)
    (by rw [Relation.comp_assoc, geRel_comp_geRel]) (by rw [Relation.comp_assoc, leRel_comp_leRel])

private lemma orClose_frame_inf_iff {X : Type*} [PartialOrder X] [Finite X]
    {RBox RDiamond : X → X → Prop} (hF : IsForestFrame X RBox RDiamond) (x y : X) :
    @canonicalRel (LowerSet X) (complexHeytingModalAlgebra
      (isForestFrame_orClose hF).2.1.hasP1 (isForestFrame_orClose hF).2.2.hasP2)
      (orCloseIso hF x) (orCloseIso hF y) ↔
      ((RBox ∘r (· ≥ ·)) ⊓ (RDiamond ∘r (· ≤ ·))) x y := by
  let _ := complexHeytingModalAlgebra
    (isForestFrame_orClose hF).2.1.hasP1 (isForestFrame_orClose hF).2.2.hasP2
  rw [canonicalRel_eq_inf]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨(orCloseIso hF).map_boxRel_iff.mp h1, (orCloseIso hF).map_diamondRel_iff.mp h2⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨(orCloseIso hF).map_boxRel_iff.mpr h1, (orCloseIso hF).map_diamondRel_iff.mpr h2⟩⟩

/-- On a finite forest frame, `LowerSet X` satisfies `(D1)` iff `R'Box = R' ∘r (· ≥ ·)`. -/
theorem keyD1_dunn1 {X : Type*} [PartialOrder X] [Finite X] {RBox RDiamond : X → X → Prop}
    (hF : IsForestFrame X RBox RDiamond) :
    (∀ a b : LowerSet X,
      @HeytingModalAlgebra.box _ (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2) (a ⊔ b) ≤
        @HeytingModalAlgebra.box _ (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2) a ⊔
        @HeytingModalAlgebra.diamond _ (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2) b) ↔
      (RBox ∘r (· ≥ ·)) = ((RBox ∘r (· ≥ ·)) ⊓ (RDiamond ∘r (· ≤ ·))) ∘r (· ≥ ·) := by
  have hF' := isForestFrame_orClose hF
  rw [← complexHeytingModalAlgebra_orClose_eq hF.2.1.hasP1 hF.2.2.hasP2 hF'.2.1.hasP1 hF'.2.2.hasP2]
  exact (@dunn1_iff_canonicalBoxRel_eq _ (complexHeytingModalAlgebra hF'.2.1.hasP1
    hF'.2.2.hasP2)).trans (rel_eq_comp_iff_of_equiv (orCloseIso hF).toRelIso.toEquiv _ _ (· ≥ ·) _
    _ (· ≥ ·) (fun _ _ ↦ (orCloseIso hF).map_boxRel_iff) (orClose_frame_inf_iff hF)
    (fun _ _ ↦ LowerSet.toSpectrumDual_le_iff)).symm

/-- On a finite forest frame, `LowerSet X` satisfies `(D2)` iff `R'Diamond = R' ∘r (· ≤ ·)`. -/
theorem keyD1_dunn2 {X : Type*} [PartialOrder X] [Finite X] {RBox RDiamond : X → X → Prop}
    (hF : IsForestFrame X RBox RDiamond) :
    (∀ a b : LowerSet X,
      @HeytingModalAlgebra.box _ (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2) a ⊓
        @HeytingModalAlgebra.diamond _ (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2) b ≤
        @HeytingModalAlgebra.diamond _ (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2)
          (a ⊓ b)) ↔
      (RDiamond ∘r (· ≤ ·)) = ((RBox ∘r (· ≥ ·)) ⊓ (RDiamond ∘r (· ≤ ·))) ∘r (· ≤ ·) := by
  have hF' := isForestFrame_orClose hF
  rw [← complexHeytingModalAlgebra_orClose_eq hF.2.1.hasP1 hF.2.2.hasP2 hF'.2.1.hasP1 hF'.2.2.hasP2]
  exact (@dunn2_iff_canonicalDiamondRel_eq _ (complexHeytingModalAlgebra hF'.2.1.hasP1
    hF'.2.2.hasP2)).trans (rel_eq_comp_iff_of_equiv (orCloseIso hF).toRelIso.toEquiv _ _ (· ≤ ·) _
    _ (· ≤ ·) (fun _ _ ↦ (orCloseIso hF).map_diamondRel_iff) (orClose_frame_inf_iff hF)
    (fun _ _ ↦ LowerSet.toSpectrumDual_le_iff)).symm

/-- On a finite forest frame, `LowerSet X` satisfies `(FS2)` iff `R'Box = (· ≥ ·) ∘r R'`. -/
theorem keyD1_fs2 {X : Type*} [PartialOrder X] [Finite X] {RBox RDiamond : X → X → Prop}
    (hF : IsForestFrame X RBox RDiamond) :
    (∀ a b : LowerSet X,
      (@HeytingModalAlgebra.diamond _ (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2) a ⇨
        @HeytingModalAlgebra.box _ (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2) b) ≤
        @HeytingModalAlgebra.box _ (complexHeytingModalAlgebra hF.2.1.hasP1 hF.2.2.hasP2)
          (a ⇨ b)) ↔
      (RBox ∘r (· ≥ ·)) = (· ≥ ·) ∘r ((RBox ∘r (· ≥ ·)) ⊓ (RDiamond ∘r (· ≤ ·))) := by
  have hF' := isForestFrame_orClose hF
  rw [← complexHeytingModalAlgebra_orClose_eq hF.2.1.hasP1 hF.2.2.hasP2 hF'.2.1.hasP1 hF'.2.2.hasP2]
  exact (@fs2_iff_canonicalBoxRel_eq _ (complexHeytingModalAlgebra hF'.2.1.hasP1
    hF'.2.2.hasP2)).trans (rel_eq_comp_iff_of_equiv (orCloseIso hF).toRelIso.toEquiv _ (· ≥ ·) _ _
    (· ≥ ·) _ (fun _ _ ↦ (orCloseIso hF).map_boxRel_iff)
    (fun _ _ ↦ LowerSet.toSpectrumDual_le_iff) (orClose_frame_inf_iff hF)).symm

end Papers.arxiv_2110_02528
