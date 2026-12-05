module

/- Source paper attribution (adapted work):
   Adapted from: Nathaniel Gallup, "Well-Ordered Flag Spaces as Functors of Points",
   arXiv:2112.00327 (v1), https://arxiv.org/abs/2112.00327. Copyright (c) 2021
   Nathaniel Gallup, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2112_00327.Filtration.Basic

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Projection
import Mathlib.Order.CompactlyGenerated.Basic

/-!
# Intersection Gradations and Constant Relative Position of Well-Ordered Flags

This module formalizes under standard Lean axioms gradations of filtration intersections, constant
(and constant free) relative position of well-ordered flags, successively free flags, and automatic
constant free relative position in vector spaces from Nathaniel Gallup, *Well-Ordered Flag Spaces
as Functors of Points* (`arXiv:2112.00327v1`, Section 8 preamble before Subsection 8.1).

## Main declarations & source correspondence

- `\label{lem: a gradation of the intersection gives a gradation of each filtration}`:
  `Submodule.PosetFiltration.IsAlmostGradation.quotientEquiv`,
  `Submodule.PosetFiltration.projLeftGradation`, `Submodule.PosetFiltration.projRightGradation`,
  `Submodule.PosetFiltration.IsGradation.isGradation_projLeft_and_projRight`,
  `Submodule.PosetFiltration.isGradation_inter_of_top_slices`,
  `Submodule.PosetFiltration.isGradation_inter_of_isEmbedded`.
- Constant relative position &
  `\label{prop: all non chosen pairs are zero for constant relative position}`:
  `Module.IsRankOneProjective`, `Module.IsRankOneFree`,
  `Module.isRankOneFree_iff_nonempty_linearEquiv_self`, `InConstantRelativePosition`,
  `InConstantFreeRelativePosition`, `relPosEquiv`, `relPosEquiv_symm`, `eq_bot_of_ne_relPosEquiv`,
  `CRP`, `CRPFree`.
- `\label{prop: relative position of successively free flags}` &
  `\label{lem: over a field every pair is in constant free relative position}`:
  `Module.IFlag.IsSuccessivelyFree`, `InConstantRelativePosition.isSuccessivelyFree_iff`,
  `InConstantRelativePosition.isSuccessivelyFree_iff_inConstantFreeRelativePosition`,
  `exists_isGradation_inter_of_field`, `existsUnique_finrank_eq_one_of_field`,
  `inConstantFreeRelativePosition_of_field`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_00327
namespace Submodule
open _root_.Submodule
namespace PosetFiltration

section AlmostGradationQuotient
variable {R M P : Type*} [Ring R] [AddCommGroup M] [Module R M] [PartialOrder P]

/-- If `N ⊔ C = L` and `Disjoint N C` in `M`, then `C` is linearly isomorphic to `L ⧸ N`. -/
noncomputable def submoduleEquivQuotientOfSupEq {N C L : Submodule R M}
    (hsup : N ⊔ C = L) (hdisj : Disjoint N C) : ↥C ≃ₗ[R] ↥L ⧸ N.comap L.subtype := by
  have hNL : N ≤ L := le_sup_left.trans_eq hsup
  have hCL : C ≤ L := le_sup_right.trans_eq hsup
  have hCompl : IsCompl (N.comap L.subtype) (C.comap L.subtype) := by
    refine ⟨disjoint_def.mpr fun x hxN hxC ↦ Subtype.ext (hdisj.le_bot ⟨hxN, hxC⟩),
      codisjoint_iff_le_sup.mpr fun x _ ↦ ?_⟩
    have hx : (x : M) ∈ N ⊔ C := by rw [hsup]; exact x.2
    rcases mem_sup.mp hx with ⟨a, ha, b, hb, hab⟩
    have hx_eq : x = (⟨a, hNL ha⟩ : ↥L) + ⟨b, hCL hb⟩ := Subtype.ext hab.symm
    rw [hx_eq]; exact add_mem_sup ha hb
  have hmap : (C.comap L.subtype).map L.subtype = C := by
    simpa [Submodule.map_comap_eq, inf_eq_right] using hCL
  exact (LinearEquiv.ofEq C _ hmap.symm) ≪≫ₗ
    ((C.comap L.subtype).equivMapOfInjective L.subtype Subtype.val_injective).symm ≪≫ₗ
    ((N.comap L.subtype).quotientEquivOfIsCompl (C.comap L.subtype) hCompl).symm

/-- For any almost gradation `C` of a poset filtration `F`, `C p ≃ₗ[R] F p ⧸ F_{< p}`. -/
noncomputable def IsAlmostGradation.quotientEquiv {F : PosetFiltration R M P}
    {C : P → Submodule R M} (hC : F.IsAlmostGradation C) (p : P) :
    ↥(C p) ≃ₗ[R] ↥(F p) ⧸ (F.ltSup p).comap (F p).subtype :=
  submoduleEquivQuotientOfSupEq ((F.isAlmostGradation_def C).mp hC p).1
    ((F.isAlmostGradation_def C).mp hC p).2

/-- Any two gradations `C` and `D` of `F` have linearly isomorphic pieces `C p ≃ₗ[R] D p`. -/
noncomputable def IsGradation.pieceEquiv {F : PosetFiltration R M P} {C D : P → Submodule R M}
    (hC : F.IsGradation C) (hD : F.IsGradation D) (p : P) : ↥(C p) ≃ₗ[R] ↥(D p) :=
  (hC.isAlmostGradation.quotientEquiv p) ≪≫ₗ (hD.isAlmostGradation.quotientEquiv p).symm
end AlmostGradationQuotient

section IntersectionGradations
variable {R M I J : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Left fiber sum `C^1_i = ∑_{j ∈ J} C_{(i, j)}` of a product-indexed family `C`. -/
def projLeftGradation (C : I × J → Submodule R M) (i : I) : Submodule R M := ⨆ j : J, C (i, j)
theorem projLeftGradation_def (C : I × J → Submodule R M) :
    projLeftGradation C = fun i ↦ ⨆ j : J, C (i, j) := rfl
theorem projLeftGradation_apply (C : I × J → Submodule R M) (i : I) :
    projLeftGradation C i = ⨆ j : J, C (i, j) := rfl
theorem le_projLeftGradation (C : I × J → Submodule R M) (i : I) (j : J) :
    C (i, j) ≤ projLeftGradation C i := le_iSup (fun k ↦ C (i, k)) j
/-- Right fiber sum `C^2_j = ∑_{i ∈ I} C_{(i, j)}` of a product-indexed family `C`. -/
def projRightGradation (C : I × J → Submodule R M) (j : J) : Submodule R M := ⨆ i : I, C (i, j)
theorem projRightGradation_def (C : I × J → Submodule R M) :
    projRightGradation C = fun j ↦ ⨆ i : I, C (i, j) := rfl
theorem projRightGradation_apply (C : I × J → Submodule R M) (j : J) :
    projRightGradation C j = ⨆ i : I, C (i, j) := rfl
theorem le_projRightGradation (C : I × J → Submodule R M) (i : I) (j : J) :
    C (i, j) ≤ projRightGradation C j := le_iSup (fun k ↦ C (k, j)) i
@[simp] theorem projLeftGradation_swap (C : I × J → Submodule R M) :
    projLeftGradation (fun ji : J × I ↦ C (ji.2, ji.1)) = projRightGradation C := rfl

theorem iSupIndep_fiber_left {C : I × J → Submodule R M} (hC : _root_.iSupIndep C) (i : I) :
    _root_.iSupIndep (fun j : J ↦ C (i, j)) := hC.comp fun _ _ h ↦ (Prod.mk.inj h).2
theorem iSupIndep_fiber_right {C : I × J → Submodule R M} (hC : _root_.iSupIndep C) (j : J) :
    _root_.iSupIndep (fun i : I ↦ C (i, j)) := hC.comp fun _ _ h ↦ (Prod.mk.inj h).1

/-- If `C : I × J → Submodule R M` is globally independent, so is `projLeftGradation C`. -/
theorem iSupIndep_projLeftGradation {C : I × J → Submodule R M} (hC : _root_.iSupIndep C) :
    _root_.iSupIndep (projLeftGradation C) := by
  rw [iSupIndep_def]; intro i
  have h1 : projLeftGradation C i = ⨆ pq ∈ ({ pq : I × J | pq.1 = i } : Set (I × J)), C pq := by
    refine le_antisymm (iSup_le fun j ↦ le_iSup₂_of_le (i, j) rfl le_rfl) (iSup₂_le fun pq hpq ↦ ?_)
    rw [Set.mem_ofPred_eq] at hpq; rw [← Prod.eta pq, hpq]; exact le_projLeftGradation C i pq.2
  have h2 : (⨆ (k : I) (_ : k ≠ i), projLeftGradation C k) =
      ⨆ pq ∈ ({ pq : I × J | pq.1 ≠ i } : Set (I × J)), C pq := by
    refine le_antisymm (iSup₂_le fun k hki ↦ iSup_le fun j ↦ le_iSup₂_of_le (k, j) hki le_rfl)
      (iSup₂_le fun pq hpq ↦ ?_)
    rw [Set.mem_ofPred_eq] at hpq; rw [← Prod.eta pq]
    exact le_iSup₂_of_le pq.1 hpq (le_projLeftGradation C pq.1 pq.2)
  rw [h1, h2]; exact hC.disjoint_biSup_biSup (Set.disjoint_left.mpr fun _ hA hB ↦ hB hA)

/-- If `C : I × J → Submodule R M` is globally independent, so is `projRightGradation C`. -/
theorem iSupIndep_projRightGradation {C : I × J → Submodule R M} (hC : _root_.iSupIndep C) :
    _root_.iSupIndep (projRightGradation C) :=
  iSupIndep_projLeftGradation (hC.comp Prod.swap_injective)

theorem iSupIndep_of_isGradation_inter [LinearOrder I] [LinearOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    (hC : (E.inter F).IsGradation C) : _root_.iSupIndep C := by
  have _hdir : IsDirectedOrder (I × J) := ⟨fun p q ↦ ⟨(max p.1 q.1, max p.2 q.2),
    ⟨le_max_left _ _, le_max_left _ _⟩, ⟨le_max_right _ _, le_max_right _ _⟩⟩⟩
  exact hC.iSupIndep_of_isDirected

/-- Swapping coordinates turns a gradation of `E ∩ F` into a gradation of `F ∩ E`. -/
theorem IsGradation.inter_swap [LinearOrder I] [LinearOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    (hC : (E.inter F).IsGradation C) :
    (F.inter E).IsGradation (fun ji : J × I ↦ C (ji.2, ji.1)) := by
  refine isGradation_of_spans_of_iSupIndep (fun ⟨j, i⟩ ↦ ?_)
    ((iSupIndep_of_isGradation_inter hC).comp Prod.swap_injective)
  have h1 := (((E.inter F).isGradation_def C).mp hC (i, j)).1
  rw [inter_apply] at h1 ⊢; rw [inf_comm, ← h1]
  exact le_antisymm (iSup₂_le fun ji hji ↦ le_iSup₂_of_le (ji.2, ji.1) ⟨hji.2, hji.1⟩ le_rfl)
    (iSup₂_le fun pq hpq ↦ le_iSup₂_of_le (pq.2, pq.1) ⟨hpq.2, hpq.1⟩ le_rfl)

/-- If `C` is a gradation of `E ∩ F` and `F` attains `⊤` at a greatest element `j_top`, then
`projLeftGradation C` is a gradation of `E`. -/
theorem IsGradation.isGradation_projLeft_of_exists_greatest [LinearOrder I] [LinearOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    (hC : (E.inter F).IsGradation C) (hF : ∃ j_top : J, (∀ j : J, j ≤ j_top) ∧ F j_top = ⊤) :
    E.IsGradation (projLeftGradation C) := by
  obtain ⟨j_top, hj_le, hj_top⟩ := hF
  refine isGradation_of_spans_of_iSupIndep (fun i ↦ ?_)
    (iSupIndep_projLeftGradation (iSupIndep_of_isGradation_inter hC))
  have hslice : (⨆ pq ≤ (i, j_top), C pq) = E i := by
    have h1 := (((E.inter F).isGradation_def C).mp hC (i, j_top)).1
    rwa [inter_apply, hj_top, inf_top_eq] at h1
  rw [← hslice]
  refine le_antisymm
    (iSup₂_le fun k hki ↦ iSup_le fun j ↦ le_iSup₂_of_le (k, j) ⟨hki, hj_le j⟩ le_rfl)
    (iSup₂_le fun pq hpq ↦ ?_)
  rw [← Prod.eta pq]; exact le_iSup₂_of_le pq.1 hpq.1 (le_projLeftGradation C pq.1 pq.2)

/-- If `C` is a gradation of `E ∩ F` and `E` attains `⊤` at a greatest element `i_top`, then
`projRightGradation C` is a gradation of `F`. -/
theorem IsGradation.isGradation_projRight_of_exists_greatest [LinearOrder I] [LinearOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    (hC : (E.inter F).IsGradation C) (hE : ∃ i_top : I, (∀ i : I, i ≤ i_top) ∧ E i_top = ⊤) :
    F.IsGradation (projRightGradation C) := by
  rw [← projLeftGradation_swap]; exact hC.inter_swap.isGradation_projLeft_of_exists_greatest hE

theorem IsGradation.isGradation_projLeft [LinearOrder I] [LinearOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    (hF : F.IsEmbedded) (hC : (E.inter F).IsGradation C) : E.IsGradation (projLeftGradation C) :=
  hC.isGradation_projLeft_of_exists_greatest hF.exists_greatest_eq_top
theorem IsGradation.isGradation_projRight [LinearOrder I] [LinearOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    (hE : E.IsEmbedded) (hC : (E.inter F).IsGradation C) : F.IsGradation (projRightGradation C) :=
  hC.isGradation_projRight_of_exists_greatest hE.exists_greatest_eq_top

/-- Part (1) of the intersection-gradation lemma: for embedded linear filtrations `(E, I)` and
`(F, J)`, any gradation `C` of `E ∩ F` projects to gradations `C^1` of `E` and `C^2` of `F`. -/
theorem IsGradation.isGradation_projLeft_and_projRight [LinearOrder I] [LinearOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    (hE : E.IsEmbedded) (hF : F.IsEmbedded) (hC : (E.inter F).IsGradation C) :
    E.IsGradation (projLeftGradation C) ∧ F.IsGradation (projRightGradation C) :=
  ⟨hC.isGradation_projLeft hF, hC.isGradation_projRight hE⟩

/-- Part (2) of the intersection-gradation lemma (with explicit greatest indices `i_top`, `j_top`):
if `E i = ⨁_{pq ≤ (i, j_top)} C pq` for all `i` and `F j = ⨁_{pq ≤ (i_top, j)} C pq` for all `j`,
then `C` is a gradation of `E ∩ F`. -/
theorem isGradation_inter_of_top_slices [PartialOrder I] [PartialOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    {i_top : I} (hi_top : ∀ i : I, i ≤ i_top) {j_top : J} (hj_top : ∀ j : J, j ≤ j_top)
    (hE : ∀ i : I, (⨆ pq ≤ (i, j_top), C pq) = E i ∧
      _root_.iSupIndep (fun pq : { pq : I × J // pq ≤ (i, j_top) } ↦ C pq.1))
    (hF : ∀ j : J, (⨆ pq ≤ (i_top, j), C pq) = F j ∧
      _root_.iSupIndep (fun pq : { pq : I × J // pq ≤ (i_top, j) } ↦ C pq.1)) :
    (E.inter F).IsGradation C := by
  classical
  let ι : I × J → { pq : I × J // pq ≤ (i_top, j_top) } := fun pq ↦ ⟨pq, ⟨hi_top pq.1, hj_top pq.2⟩⟩
  have hInd : _root_.iSupIndep C :=
    ((hE i_top).2).comp (f := ι) fun _ _ h ↦ congrArg Subtype.val h
  have hC_le : ∀ pq : I × J, C pq ≤ E pq.1 ⊓ F pq.2 := fun pq ↦
    le_inf ((le_iSup₂_of_le pq ⟨le_rfl, hj_top pq.2⟩ le_rfl).trans_eq (hE pq.1).1)
      ((le_iSup₂_of_le pq ⟨hi_top pq.1, le_rfl⟩ le_rfl).trans_eq (hF pq.2).1)
  refine isGradation_of_spans_of_iSupIndep (fun ⟨i, j⟩ ↦ ?_) hInd
  rw [inter_apply]
  refine le_antisymm
    (iSup₂_le fun pq hpq ↦ (hC_le pq).trans (inf_le_inf (E.mono hpq.1) (F.mono hpq.2)))
    fun v ⟨hvE, hvF⟩ ↦ ?_
  have hv_iSup : v ∈ ⨆ pq : { pq : I × J // pq ≤ (i, j_top) }, C pq.1 := by
    rw [iSup_subtype]; rwa [← (hE i).1] at hvE
  obtain ⟨f, hfC, hfsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ v).mp hv_iSup
  let s₁ := f.support.filter (fun pq ↦ pq.1.2 ≤ j)
  let s₂ := f.support.filter (fun pq ↦ ¬ pq.1.2 ≤ j)
  have hsplit : v = (∑ pq ∈ s₁, f pq) + ∑ pq ∈ s₂, f pq := by
    rw [← hfsum, Finsupp.sum,
      ← Finset.sum_filter_add_sum_filter_not f.support (fun pq ↦ pq.1.2 ≤ j) f]
  have hw₁_le : ∑ pq ∈ s₁, f pq ∈ ⨆ pq ≤ (i, j), C pq :=
    Submodule.sum_mem _ fun pq hpq ↦ le_iSup₂_of_le (f := fun q (_ : q ≤ (i, j)) ↦ C q) pq.1
      ⟨pq.2.1, (Finset.mem_filter.mp hpq).2⟩ le_rfl (hfC pq)
  have hw₁_F : ∑ pq ∈ s₁, f pq ∈ F j :=
    (iSup₂_le fun pq hpq ↦ ((hC_le pq).trans inf_le_right).trans (F.mono hpq.2)) hw₁_le
  have hw₂_F : ∑ pq ∈ s₂, f pq ∈ ⨆ pq ∈ ({ pq : I × J | pq ≤ (i_top, j) } : Set (I × J)), C pq := by
    have hsub_mem : v - ∑ pq ∈ s₁, f pq ∈ F j := sub_mem hvF hw₁_F
    rw [eq_sub_of_add_eq' hsplit.symm, ← (hF j).1] at *; exact hsub_mem
  have hw₂_gt : ∑ pq ∈ s₂, f pq ∈ ⨆ pq ∈ ({ pq : I × J | ¬ pq.2 ≤ j } : Set (I × J)), C pq :=
    Submodule.sum_mem _ fun pq hpq ↦
      le_iSup₂_of_le (f := fun q (_ : q ∈ ({ q : I × J | ¬ q.2 ≤ j } : Set (I × J))) ↦ C q) pq.1
        (Finset.mem_filter.mp hpq).2 le_rfl (hfC pq)
  have hdisj := hInd.disjoint_biSup_biSup (s := { pq : I × J | pq ≤ (i_top, j) })
    (t := { pq : I × J | ¬ pq.2 ≤ j }) (Set.disjoint_left.mpr fun _ hA hB ↦ hB hA.2)
  rw [hsplit, hdisj.le_bot ⟨hw₂_F, hw₂_gt⟩, add_zero]; exact hw₁_le

/-- Part (2) of the intersection-gradation lemma for embedded linear filtrations `(E, I)` and
`(F, J)`. -/
theorem isGradation_inter_of_isEmbedded [LinearOrder I] [LinearOrder J]
    {E : PosetFiltration R M I} {F : PosetFiltration R M J} {C : I × J → Submodule R M}
    (hE_emb : E.IsEmbedded) (hF_emb : F.IsEmbedded)
    (hE : ∀ i : I, (⨆ pq ≤ (i, hF_emb.exists_greatest_eq_top.choose), C pq) = E i ∧
      _root_.iSupIndep
        (fun pq : { pq : I × J // pq ≤ (i, hF_emb.exists_greatest_eq_top.choose) } ↦ C pq.1))
    (hF : ∀ j : J, (⨆ pq ≤ (hE_emb.exists_greatest_eq_top.choose, j), C pq) = F j ∧
      _root_.iSupIndep
        (fun pq : { pq : I × J // pq ≤ (hE_emb.exists_greatest_eq_top.choose, j) } ↦ C pq.1)) :
    (E.inter F).IsGradation C :=
  isGradation_inter_of_top_slices hE_emb.exists_greatest_eq_top.choose_spec.1
    hF_emb.exists_greatest_eq_top.choose_spec.1 hE hF
end IntersectionGradations
end PosetFiltration
end Submodule

namespace Module
open _root_.Module
section RankOneModules
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

variable (R M) in
/-- An `R`-module `M` is finitely generated projective of constant stalk rank `1`. -/
def IsRankOneProjective : Prop :=
  Module.Finite R M ∧ Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = 1
theorem isRankOneProjective_def : IsRankOneProjective R M ↔ Module.Finite R M ∧
    Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = 1 := Iff.rfl
theorem IsRankOneProjective.finite (h : IsRankOneProjective R M) : Module.Finite R M := h.1
theorem IsRankOneProjective.projective (h : IsRankOneProjective R M) : Module.Projective R M :=
  h.2.1
theorem IsRankOneProjective.rankAtStalk_eq_one (h : IsRankOneProjective R M)
    (p : PrimeSpectrum R) : Module.rankAtStalk M p = 1 := h.2.2 p
theorem IsRankOneProjective.of_equiv (h : IsRankOneProjective R M) (e : M ≃ₗ[R] N) :
    IsRankOneProjective R N := by
  have _hfin := h.1; have _hproj := h.2.1
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e,
    fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv e) p).symm.trans (h.2.2 p)⟩
theorem isRankOneProjective_iff_of_equiv (e : M ≃ₗ[R] N) :
    IsRankOneProjective R M ↔ IsRankOneProjective R N := ⟨(·.of_equiv e), (·.of_equiv e.symm)⟩
theorem not_isRankOneProjective_of_subsingleton [Nontrivial R] [Subsingleton M] :
    ¬ IsRankOneProjective R M := by
  rintro ⟨-, -, hstalk⟩; obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have h0 : Module.rankAtStalk M p = 0 := by rw [Module.rankAtStalk_eq_zero_of_subsingleton]; rfl
  have h1 := hstalk p; omega

variable (R M) in
/-- An `R`-module `M` is finitely generated free of constant stalk rank `1`. -/
def IsRankOneFree : Prop :=
  Module.Free R M ∧ Module.Finite R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = 1
theorem isRankOneFree_def : IsRankOneFree R M ↔ Module.Free R M ∧ Module.Finite R M ∧
    ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = 1 := Iff.rfl
theorem IsRankOneFree.free (h : IsRankOneFree R M) : Module.Free R M := h.1
theorem IsRankOneFree.finite (h : IsRankOneFree R M) : Module.Finite R M := h.2.1
theorem IsRankOneFree.rankAtStalk_eq_one (h : IsRankOneFree R M) (p : PrimeSpectrum R) :
    Module.rankAtStalk M p = 1 := h.2.2 p
theorem IsRankOneFree.isRankOneProjective (h : IsRankOneFree R M) : IsRankOneProjective R M := by
  have _hfree : Module.Free R M := h.1; exact ⟨h.2.1, inferInstance, h.2.2⟩
theorem IsRankOneProjective.isRankOneFree_iff_free (h : IsRankOneProjective R M) :
    IsRankOneFree R M ↔ Module.Free R M := ⟨IsRankOneFree.free, fun hfree ↦ ⟨hfree, h.1, h.2.2⟩⟩
theorem IsRankOneFree.of_equiv (h : IsRankOneFree R M) (e : M ≃ₗ[R] N) : IsRankOneFree R N := by
  have _hfin : Module.Finite R M := h.2.1
  exact ⟨Module.Free.of_equiv' h.1 e, Module.Finite.equiv e,
    fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv e) p).symm.trans (h.2.2 p)⟩
theorem isRankOneFree_iff_of_equiv (e : M ≃ₗ[R] N) : IsRankOneFree R M ↔ IsRankOneFree R N :=
  ⟨(·.of_equiv e), (·.of_equiv e.symm)⟩
theorem not_isRankOneFree_of_subsingleton [Nontrivial R] [Subsingleton M] : ¬ IsRankOneFree R M :=
  fun h ↦ not_isRankOneProjective_of_subsingleton h.isRankOneProjective
variable (R) in
theorem isRankOneFree_self : IsRankOneFree R R := by
  refine ⟨inferInstance, inferInstance, fun p ↦ ?_⟩
  have _hnt : Nontrivial R := ⟨⟨0, 1, fun h01 ↦ p.isPrime.ne_top <|
    (Ideal.eq_top_iff_one _).mpr (h01 ▸ p.asIdeal.zero_mem)⟩⟩
  exact congrFun (Module.rankAtStalk_self (R := R)) p

/-- Over `[Nontrivial R]`, `IsRankOneFree R M` holds if and only if `M ≃ₗ[R] R`. -/
theorem isRankOneFree_iff_nonempty_linearEquiv_self [Nontrivial R] :
    IsRankOneFree R M ↔ Nonempty (M ≃ₗ[R] R) := by
  refine ⟨fun ⟨_hfree, _, hstalk⟩ ↦ ?_, fun ⟨e⟩ ↦ (isRankOneFree_self R).of_equiv e.symm⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum R))
  have hfinrank : Module.finrank R M = 1 :=
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := R) (M := M)) p).symm.trans (hstalk p)
  obtain ⟨b⟩ := (finrank_eq_one_iff (K := R) (V := M) Unit).mp hfinrank
  exact ⟨b.repr ≪≫ₗ Finsupp.uniqueLinearEquiv R R ()⟩
end RankOneModules

namespace IFlag
section GradationProperties
variable {R M I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]

/-- For any two flags `E` and `F`, any gradation `C` of `E ∩ F` projects to a gradation of `E`. -/
theorem isGradation_projLeftGradation_of_inter {E : IFlag R M I} {F : IFlag R M J}
    {C : I × J → Submodule R M}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C) :
    E.toPosetFiltration.IsGradation (Submodule.PosetFiltration.projLeftGradation C) := by
  by_cases hR : Nontrivial R
  · exact hC.isGradation_projLeft F.isEmbedded
  · have _hsubR : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have _hsubM : Subsingleton M := Module.subsingleton R M
    refine fun i ↦ ⟨Subsingleton.elim _ _, iSupIndep_def.mpr fun k ↦ ?_⟩
    rw [Subsingleton.elim (Submodule.PosetFiltration.projLeftGradation C k.1) ⊥]
    exact disjoint_bot_left
/-- For any two flags `E` and `F`, any gradation `C` of `E ∩ F` projects to a gradation of `F`. -/
theorem isGradation_projRightGradation_of_inter {E : IFlag R M I} {F : IFlag R M J}
    {C : I × J → Submodule R M}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C) :
    F.toPosetFiltration.IsGradation (Submodule.PosetFiltration.projRightGradation C) := by
  rw [← Submodule.PosetFiltration.projLeftGradation_swap]
  exact isGradation_projLeftGradation_of_inter hC.inter_swap
/-- Any gradation of an `I`-flag vanishes outside `I_s`. -/
theorem gradation_eq_bot_of_not_isSuccessorElem {E : IFlag R M I} {C : I → Submodule R M}
    (hC : E.toPosetFiltration.IsGradation C) {i : I} (hi : ¬ Order.IsSuccessorElem i) :
    C i = ⊥ := by
  have hag := (E.toPosetFiltration.isAlmostGradation_def C).mp hC.isAlmostGradation i
  have hlt := E.ltSup_eq_of_isUpperLimit (Order.isUpperLimitElem_def.mpr hi)
  exact eq_bot_iff.mpr fun x hx ↦
    hag.2.le_bot ⟨((le_sup_right.trans_eq hag.1).trans_eq hlt.symm) hx, hx⟩
/-- At every `i ∈ I_s`, the `i`-th piece of any gradation of `E` is rank-`1` projective. -/
theorem isRankOneProjective_gradation_of_isSuccessorElem {E : IFlag R M I}
    {C : I → Submodule R M} (hC : E.toPosetFiltration.IsGradation C) {i : I}
    (hi : Order.IsSuccessorElem i) : Module.IsRankOneProjective R ↥(C i) := by
  have hlt := E.toPosetFiltration.ltSup_eq_of_covBy hi.pred_covBy
  let e := hC.isAlmostGradation.quotientEquiv i ≪≫ₗ Submodule.quotEquivOfEq _ _
    (congrArg (fun N : Submodule R M ↦ N.comap (E i).subtype) hlt)
  exact Module.IsRankOneProjective.of_equiv
    ⟨E.step_finite hi.pred_covBy, E.step_projective hi.pred_covBy,
      E.step_rankAtStalk hi.pred_covBy⟩ e.symm
theorem inter_gradation_eq_bot_of_not_isSuccessorElem_left {E : IFlag R M I} {F : IFlag R M J}
    {C : I × J → Submodule R M} (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    {i : I} (hi : ¬ Order.IsSuccessorElem i) (j : J) : C (i, j) = ⊥ :=
  le_bot_iff.mp <| (Submodule.PosetFiltration.le_projLeftGradation C i j).trans_eq <|
    gradation_eq_bot_of_not_isSuccessorElem (isGradation_projLeftGradation_of_inter hC) hi
theorem inter_gradation_eq_bot_of_not_isSuccessorElem_right {E : IFlag R M I} {F : IFlag R M J}
    {C : I × J → Submodule R M} (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (i : I) {j : J} (hj : ¬ Order.IsSuccessorElem j) : C (i, j) = ⊥ :=
  inter_gradation_eq_bot_of_not_isSuccessorElem_left hC.inter_swap hj i

private noncomputable def supDisjointEquivProd {N₁ N₂ S : Submodule R M}
    (hsup : N₁ ⊔ N₂ = S) (hdisj : Disjoint N₁ N₂) : ↥S ≃ₗ[R] ↥N₁ × ↥N₂ := by
  let f : ↥N₁ × ↥N₂ →ₗ[R] ↥S :=
    { toFun := fun xy ↦
        ⟨(xy.1 : M) + (xy.2 : M), by rw [← hsup]; exact Submodule.add_mem_sup xy.1.2 xy.2.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp; abel)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_add]) }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; rintro ⟨x₁, x₂⟩ h0
    have hadd : (x₁ : M) + (x₂ : M) = 0 := congrArg Subtype.val h0
    have hx₁ : (x₁ : M) = 0 := hdisj.le_bot ⟨x₁.2,
      by rw [add_eq_zero_iff_eq_neg.mp hadd]; exact N₂.neg_mem x₂.2⟩
    exact Prod.ext (Subtype.ext hx₁) (Subtype.ext (by simpa [hx₁] using hadd))
  refine (LinearEquiv.ofBijective f ⟨hinj, fun z ↦ ?_⟩).symm
  have hz : (z : M) ∈ N₁ ⊔ N₂ := by rw [hsup]; exact z.2
  rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, hab⟩
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩

/-- Localization-rank vanishing: if `C` is a gradation of `E ∩ F`, `i ∈ I_s`, and `C (i, j₀)` is
projective of constant rank `1`, then `C (i, j) = ⊥` for every `j ≠ j₀`. -/
theorem inter_gradation_eq_bot_of_ne_of_isRankOneProjective {E : IFlag R M I} {F : IFlag R M J}
    {C : I × J → Submodule R M} (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (i : Order.SuccessorSubtype I) {j₀ j : J}
    (hj₀ : Module.IsRankOneProjective R ↥(C (i.1, j₀))) (hne : j ≠ j₀) : C (i.1, j) = ⊥ := by
  by_cases hR : Nontrivial R
  · have hS := isRankOneProjective_gradation_of_isSuccessorElem
      (isGradation_projLeftGradation_of_inter hC) i.2
    have hIndC := Submodule.PosetFiltration.iSupIndep_fiber_left
      (Submodule.PosetFiltration.iSupIndep_of_isGradation_inter hC) i.1
    let Rest : Submodule R M := ⨆ (k : J) (_ : k ≠ j₀), C (i.1, k)
    have hsup : C (i.1, j₀) ⊔ Rest = Submodule.PosetFiltration.projLeftGradation C i.1 := by
      rw [Submodule.PosetFiltration.projLeftGradation_apply]
      refine le_antisymm (sup_le (le_iSup (fun k ↦ C (i.1, k)) j₀)
        (iSup₂_le fun k _ ↦ le_iSup (fun k ↦ C (i.1, k)) k)) (iSup_le fun k ↦ ?_)
      rcases eq_or_ne k j₀ with rfl | hk0
      · exact le_sup_left
      · exact (le_iSup₂_of_le (f := fun l (_ : l ≠ j₀) ↦ C (i.1, l)) k hk0 le_rfl).trans
          le_sup_right
    let e := supDisjointEquivProd hsup (iSupIndep_def.mp hIndC j₀)
    have _hS_fin := hS.1; have _hS_proj := hS.2.1
    have _hProd_fin : Module.Finite R (↥(C (i.1, j₀)) × ↥Rest) := Module.Finite.equiv e
    have _hProd_proj : Module.Projective R (↥(C (i.1, j₀)) × ↥Rest) := Module.Projective.of_equiv e
    have _hRest_fin : Module.Finite R ↥Rest :=
      Module.Finite.of_surjective (LinearMap.snd R ↥(C (i.1, j₀)) ↥Rest) Prod.snd_surjective
    have _hRest_proj : Module.Projective R ↥Rest :=
      Module.Projective.of_split (LinearMap.inr R ↥(C (i.1, j₀)) ↥Rest)
        (LinearMap.snd R ↥(C (i.1, j₀)) ↥Rest) (LinearMap.ext fun _ ↦ rfl)
    have _hCj0_fin := hj₀.1; have _hCj0_proj := hj₀.2.1
    have hzero : Module.rankAtStalk (R := R) ↥Rest = 0 := by
      ext p; have htot := congrFun (Module.rankAtStalk_eq_of_equiv e) p
      rw [hS.2.2 p, congrFun (Module.rankAtStalk_prod ↥(C (i.1, j₀)) ↥Rest) p,
        Pi.add_apply, hj₀.2.2 p] at htot
      simp only [Pi.zero_apply]; omega
    have hsub : Subsingleton ↥Rest :=
      (Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) (M := ↥Rest)).mp hzero
    have hRest_bot : Rest = ⊥ :=
      eq_bot_iff.mpr fun x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0)
    exact le_bot_iff.mp
      ((le_iSup₂_of_le (f := fun l (_ : l ≠ j₀) ↦ C (i.1, l)) j hne le_rfl).trans_eq hRest_bot)
  · have _hsubR : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have _hsubM : Subsingleton M := Module.subsingleton R M
    exact Subsingleton.elim _ _
/-- An `I`-flag `E` is successively free if `E_i ⧸ E_{< i}` is free for every `i : I`. -/
def IsSuccessivelyFree (E : IFlag R M I) : Prop :=
  ∀ i : I, Module.Free R (↥(E i) ⧸ (E.toPosetFiltration.ltSup i).comap (E i).subtype)
theorem isSuccessivelyFree_def (E : IFlag R M I) : E.IsSuccessivelyFree ↔
    ∀ i : I, Module.Free R (↥(E i) ⧸ (E.toPosetFiltration.ltSup i).comap (E i).subtype) := Iff.rfl
/-- For any gradation `C` of `E`, `E` is successively free iff `C i` is free for all `i ∈ I_s`. -/
theorem isSuccessivelyFree_iff_of_isGradation {E : IFlag R M I} {C : I → Submodule R M}
    (hC : E.toPosetFiltration.IsGradation C) :
    E.IsSuccessivelyFree ↔ ∀ i : Order.SuccessorSubtype I, Module.Free R ↥(C i.1) := by
  rw [isSuccessivelyFree_def]
  refine ⟨fun h i ↦ Module.Free.of_equiv' (h i.1)
    (hC.isAlmostGradation.quotientEquiv i.1).symm, fun h i ↦ ?_⟩
  by_cases hi : Order.IsSuccessorElem i
  · exact Module.Free.of_equiv' (h ⟨i, hi⟩) (hC.isAlmostGradation.quotientEquiv i)
  · have hbot : C i = ⊥ := gradation_eq_bot_of_not_isSuccessorElem hC hi
    have _hsub : Subsingleton ↥(C i) := hbot ▸ inferInstance
    exact Module.Free.of_equiv' (Module.Free.of_subsingleton R ↥(C i))
      (hC.isAlmostGradation.quotientEquiv i)
end GradationProperties
end IFlag
end Module

section RelativePosition
variable {R M I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]

/-- Two well-ordered flags `E` and `F` are in constant relative position if `E ∩ F` admits a
gradation `C` with a unique constant-rank-`1` projective piece in each successor row and column. -/
def InConstantRelativePosition (E : Module.IFlag R M I) (F : Module.IFlag R M J) : Prop :=
  ∃ C : I × J → Submodule R M, (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C ∧
    (∀ i : Order.SuccessorSubtype I,
      ∃! j : Order.SuccessorSubtype J, Module.IsRankOneProjective R ↥(C (i.1, j.1))) ∧
    (∀ j : Order.SuccessorSubtype J,
      ∃! i : Order.SuccessorSubtype I, Module.IsRankOneProjective R ↥(C (i.1, j.1)))
theorem inConstantRelativePosition_def (E : Module.IFlag R M I) (F : Module.IFlag R M J) :
    InConstantRelativePosition E F ↔ ∃ C : I × J → Submodule R M,
      (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C ∧
      (∀ i : Order.SuccessorSubtype I,
        ∃! j : Order.SuccessorSubtype J, Module.IsRankOneProjective R ↥(C (i.1, j.1))) ∧
      (∀ j : Order.SuccessorSubtype J,
        ∃! i : Order.SuccessorSubtype I, Module.IsRankOneProjective R ↥(C (i.1, j.1))) := Iff.rfl
/-- Two well-ordered flags `E` and `F` are in constant free relative position if `E ∩ F` admits a
gradation `C` with a unique constant-rank-`1` free piece in each successor row and column. -/
def InConstantFreeRelativePosition (E : Module.IFlag R M I) (F : Module.IFlag R M J) : Prop :=
  ∃ C : I × J → Submodule R M, (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C ∧
    (∀ i : Order.SuccessorSubtype I,
      ∃! j : Order.SuccessorSubtype J, Module.IsRankOneFree R ↥(C (i.1, j.1))) ∧
    (∀ j : Order.SuccessorSubtype J,
      ∃! i : Order.SuccessorSubtype I, Module.IsRankOneFree R ↥(C (i.1, j.1)))
theorem inConstantFreeRelativePosition_def (E : Module.IFlag R M I) (F : Module.IFlag R M J) :
    InConstantFreeRelativePosition E F ↔ ∃ C : I × J → Submodule R M,
      (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C ∧
      (∀ i : Order.SuccessorSubtype I,
        ∃! j : Order.SuccessorSubtype J, Module.IsRankOneFree R ↥(C (i.1, j.1))) ∧
      (∀ j : Order.SuccessorSubtype J,
        ∃! i : Order.SuccessorSubtype I, Module.IsRankOneFree R ↥(C (i.1, j.1))) := Iff.rfl
/-- Constant relative position is symmetric between `(E, I)` and `(F, J)`. -/
theorem InConstantRelativePosition.symm {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantRelativePosition E F) : InConstantRelativePosition F E :=
  let ⟨C, hC, h1, h2⟩ := h; ⟨fun ji ↦ C (ji.2, ji.1), hC.inter_swap, h2, h1⟩
theorem inConstantRelativePosition_comm {E : Module.IFlag R M I} {F : Module.IFlag R M J} :
    InConstantRelativePosition E F ↔ InConstantRelativePosition F E := ⟨(·.symm), (·.symm)⟩
/-- Constant free relative position is symmetric between `(E, I)` and `(F, J)`. -/
theorem InConstantFreeRelativePosition.symm {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantFreeRelativePosition E F) : InConstantFreeRelativePosition F E :=
  let ⟨C, hC, h1, h2⟩ := h; ⟨fun ji ↦ C (ji.2, ji.1), hC.inter_swap, h2, h1⟩
theorem inConstantFreeRelativePosition_comm {E : Module.IFlag R M I} {F : Module.IFlag R M J} :
    InConstantFreeRelativePosition E F ↔ InConstantFreeRelativePosition F E := ⟨(·.symm), (·.symm)⟩

private lemma existsUnique_proj_of_existsUnique_free {I' J' : Type*}
    [LinearOrder I'] [WellFoundedLT I'] [LinearOrder J'] [WellFoundedLT J']
    {E' : Module.IFlag R M I'} {F' : Module.IFlag R M J'} {C : I' × J' → Submodule R M}
    (hC : (E'.toPosetFiltration.inter F'.toPosetFiltration).IsGradation C)
    (i : Order.SuccessorSubtype I')
    (hi : ∃! j : Order.SuccessorSubtype J', Module.IsRankOneFree R ↥(C (i.1, j.1))) :
    ∃! j : Order.SuccessorSubtype J', Module.IsRankOneProjective R ↥(C (i.1, j.1)) := by
  obtain ⟨j₀, hj₀, huniq⟩ := hi; refine ⟨j₀, hj₀.isRankOneProjective, fun j hj ↦ ?_⟩
  by_cases hR : Nontrivial R
  · by_contra hne
    have hbot := Module.IFlag.inter_gradation_eq_bot_of_ne_of_isRankOneProjective hC i
      hj₀.isRankOneProjective fun heq ↦ hne (Subtype.ext heq)
    have _hsub : Subsingleton ↥(C (i.1, j.1)) := hbot ▸ inferInstance
    exact Module.not_isRankOneProjective_of_subsingleton hj
  · have _hsubR : Subsingleton R := not_nontrivial_iff_subsingleton.mp hR
    have _hsubC : Subsingleton ↥(C (i.1, j.1)) := Module.subsingleton R _
    exact huniq j ⟨Module.Free.of_subsingleton R _,
      Module.Finite.of_surjective (0 : R →ₗ[R] _) fun _ ↦ ⟨0, Subsingleton.elim _ _⟩,
      fun p ↦ (IsEmpty.false p).elim⟩
/-- Constant free relative position implies constant relative position. -/
theorem InConstantFreeRelativePosition.inConstantRelativePosition
    {E : Module.IFlag R M I} {F : Module.IFlag R M J} (h : InConstantFreeRelativePosition E F) :
    InConstantRelativePosition E F :=
  let ⟨C, hC, h1, h2⟩ := h
  ⟨C, hC, fun i ↦ existsUnique_proj_of_existsUnique_free hC i (h1 i),
    fun j ↦ existsUnique_proj_of_existsUnique_free hC.inter_swap j (h2 j)⟩
/-- Every gradation `D` of `E ∩ F` satisfies the unique rank-`1` piece conditions. -/
theorem InConstantRelativePosition.forall_isGradation_spec
    {E : Module.IFlag R M I} {F : Module.IFlag R M J} (h : InConstantRelativePosition E F)
    {D : I × J → Submodule R M}
    (hD : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation D) :
    (∀ i : Order.SuccessorSubtype I,
      ∃! j : Order.SuccessorSubtype J, Module.IsRankOneProjective R ↥(D (i.1, j.1))) ∧
    (∀ j : Order.SuccessorSubtype J,
      ∃! i : Order.SuccessorSubtype I, Module.IsRankOneProjective R ↥(D (i.1, j.1))) := by
  obtain ⟨C, hC, h1, h2⟩ := h
  have heq : ∀ i j, Module.IsRankOneProjective R ↥(C (i, j)) ↔
      Module.IsRankOneProjective R ↥(D (i, j)) := fun i j ↦
    Module.isRankOneProjective_iff_of_equiv (hC.pieceEquiv hD (i, j))
  exact ⟨fun i ↦ by simpa only [heq] using h1 i, fun j ↦ by simpa only [heq] using h2 j⟩
/-- The relative-position bijection `w_{E, F} : I_s ≃ J_s`, independent of gradation choice. -/
noncomputable def relPosEquiv {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantRelativePosition E F) : Order.SuccessorSubtype I ≃ Order.SuccessorSubtype J where
  toFun i := (h.choose_spec.2.1 i).choose
  invFun j := (h.choose_spec.2.2 j).choose
  left_inv i := ((h.choose_spec.2.2 ((h.choose_spec.2.1 i).choose)).choose_spec.2 i
    (h.choose_spec.2.1 i).choose_spec.1).symm
  right_inv j := ((h.choose_spec.2.1 ((h.choose_spec.2.2 j).choose)).choose_spec.2 j
    (h.choose_spec.2.2 j).choose_spec.1).symm
/-- On any gradation `C` of `E ∩ F`, `C (i, j)` is rank-`1` projective iff `j = relPosEquiv h i`. -/
theorem isRankOneProjective_iff_eq_relPosEquiv {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantRelativePosition E F) {C : I × J → Submodule R M}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (i : Order.SuccessorSubtype I) (j : Order.SuccessorSubtype J) :
    Module.IsRankOneProjective R ↥(C (i.1, j.1)) ↔ j = relPosEquiv h i := by
  rw [Module.isRankOneProjective_iff_of_equiv (hC.pieceEquiv h.choose_spec.1 (i.1, j.1))]
  exact ⟨fun hj ↦ (h.choose_spec.2.1 i).choose_spec.2 j hj,
    fun hj ↦ hj ▸ (h.choose_spec.2.1 i).choose_spec.1⟩
theorem isRankOneProjective_of_relPosEquiv {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantRelativePosition E F) {C : I × J → Submodule R M}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (i : Order.SuccessorSubtype I) :
    Module.IsRankOneProjective R ↥(C (i.1, (relPosEquiv h i).1)) :=
  (isRankOneProjective_iff_eq_relPosEquiv h hC i (relPosEquiv h i)).mpr rfl
/-- The relative-position bijections `w_{F, E}` and `w_{E, F}` are inverses of each other. -/
@[simp] theorem relPosEquiv_symm {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantRelativePosition E F) : relPosEquiv h.symm = (relPosEquiv h).symm := by
  refine Equiv.ext fun j ↦ ?_; rw [Equiv.eq_symm_apply]
  exact ((isRankOneProjective_iff_eq_relPosEquiv h h.choose_spec.1 (relPosEquiv h.symm j) j).mp
    (isRankOneProjective_of_relPosEquiv h.symm h.choose_spec.1.inter_swap j)).symm
/-- Proposition:
for any gradation `C` of `E ∩ F`, `C (i, j) = 0` whenever `j ≠ w_{E, F}(i)`. -/
theorem eq_bot_of_ne_relPosEquiv {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantRelativePosition E F) {C : I × J → Submodule R M}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (i : Order.SuccessorSubtype I) {j : J} (hne : j ≠ (relPosEquiv h i).1) : C (i.1, j) = ⊥ :=
  Module.IFlag.inter_gradation_eq_bot_of_ne_of_isRankOneProjective hC i
    (isRankOneProjective_of_relPosEquiv h hC i) hne
theorem eq_bot_of_ne_relPosEquiv_symm {E : Module.IFlag R M I} {F : Module.IFlag R M J}
    (h : InConstantRelativePosition E F) {C : I × J → Submodule R M}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (j : Order.SuccessorSubtype J) {i : I} (hne : i ≠ ((relPosEquiv h).symm j).1) :
    C (i, j.1) = ⊥ := by
  have hne' : i ≠ (relPosEquiv h.symm j).1 := by rwa [relPosEquiv_symm]
  exact eq_bot_of_ne_relPosEquiv h.symm hC.inter_swap j hne'
theorem projLeftGradation_eq_of_inConstantRelativePosition {E : Module.IFlag R M I}
    {F : Module.IFlag R M J} (h : InConstantRelativePosition E F) {C : I × J → Submodule R M}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (i : Order.SuccessorSubtype I) :
    Submodule.PosetFiltration.projLeftGradation C i.1 = C (i.1, (relPosEquiv h i).1) := by
  rw [Submodule.PosetFiltration.projLeftGradation_apply]
  refine le_antisymm (iSup_le fun j ↦ ?_) (le_iSup (fun j ↦ C (i.1, j)) (relPosEquiv h i).1)
  rcases eq_or_ne j (relPosEquiv h i).1 with rfl | hne
  · exact le_rfl
  · rw [eq_bot_of_ne_relPosEquiv h hC i hne]; exact bot_le
theorem projRightGradation_eq_of_inConstantRelativePosition {E : Module.IFlag R M I}
    {F : Module.IFlag R M J} (h : InConstantRelativePosition E F) {C : I × J → Submodule R M}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (j : Order.SuccessorSubtype J) :
    Submodule.PosetFiltration.projRightGradation C j.1 = C (((relPosEquiv h).symm j).1, j.1) := by
  have h0 := projLeftGradation_eq_of_inConstantRelativePosition h.symm hC.inter_swap j
  rwa [Submodule.PosetFiltration.projLeftGradation_swap, relPosEquiv_symm] at h0
theorem isRankOneFree_of_inConstantFreeRelativePosition {E : Module.IFlag R M I}
    {F : Module.IFlag R M J} (h : InConstantFreeRelativePosition E F) {C : I × J → Submodule R M}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (i : Order.SuccessorSubtype I) :
    Module.IsRankOneFree R ↥(C (i.1, (relPosEquiv h.inConstantRelativePosition i).1)) := by
  have ⟨D, hD, h1, _⟩ := h; obtain ⟨j₀, hj₀, -⟩ := h1 i
  have hj₀_eq : j₀ = relPosEquiv h.inConstantRelativePosition i :=
    (isRankOneProjective_iff_eq_relPosEquiv h.inConstantRelativePosition hD i j₀).mp
      hj₀.isRankOneProjective
  subst hj₀_eq; exact hj₀.of_equiv (hD.pieceEquiv hC _)
variable (R M I) in
/-- The subtype `CRP_I(M)` of pairs of `I`-flags in `M` in constant relative position. -/
abbrev CRP : Type _ :=
  { p : Module.IFlag R M I × Module.IFlag R M I // InConstantRelativePosition p.1 p.2 }
variable (R M I) in
/-- The subtype `CRP_I^free(M)` of pairs of `I`-flags in `M` in constant free relative position. -/
abbrev CRPFree : Type _ :=
  { p : Module.IFlag R M I × Module.IFlag R M I // InConstantFreeRelativePosition p.1 p.2 }
end RelativePosition

section SuccessivelyFreeRelativePosition
variable {R M I J : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [LinearOrder I] [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]

/-- Proposition, part 1: if `(F, E)`
is in constant relative position, then `E` is successively free iff `F` is successively free. -/
theorem InConstantRelativePosition.isSuccessivelyFree_iff
    {F : Module.IFlag R M I} {E : Module.IFlag R M J} (h : InConstantRelativePosition F E) :
    E.IsSuccessivelyFree ↔ F.IsSuccessivelyFree := by
  have ⟨C, hC, _, _⟩ := h
  rw [Module.IFlag.isSuccessivelyFree_iff_of_isGradation
      (Module.IFlag.isGradation_projRightGradation_of_inter hC),
    Module.IFlag.isSuccessivelyFree_iff_of_isGradation
      (Module.IFlag.isGradation_projLeftGradation_of_inter hC)]
  refine ⟨fun hE i ↦ ?_, fun hF j ↦ ?_⟩
  · have heq := projLeftGradation_eq_of_inConstantRelativePosition h hC i
    have heq' := projRightGradation_eq_of_inConstantRelativePosition h hC (relPosEquiv h i)
    rw [Equiv.symm_apply_apply] at heq'
    exact Module.Free.of_equiv' (hE (relPosEquiv h i)) (LinearEquiv.ofEq _ _ (heq'.trans heq.symm))
  · have heq' := projRightGradation_eq_of_inConstantRelativePosition h hC j
    have heq := projLeftGradation_eq_of_inConstantRelativePosition h hC ((relPosEquiv h).symm j)
    rw [Equiv.apply_symm_apply] at heq
    exact Module.Free.of_equiv' (hF ((relPosEquiv h).symm j))
      (LinearEquiv.ofEq _ _ (heq.trans heq'.symm))
/-- Proposition, part 2: if `(F, E)`
is in constant relative position, then `E` is successively free iff `(F, E)` is in constant free
relative position. -/
theorem InConstantRelativePosition.isSuccessivelyFree_iff_inConstantFreeRelativePosition
    {F : Module.IFlag R M I} {E : Module.IFlag R M J} (h : InConstantRelativePosition F E) :
    E.IsSuccessivelyFree ↔ InConstantFreeRelativePosition F E := by
  refine ⟨fun hE ↦ ?_, fun hFree ↦ ?_⟩
  · have ⟨C, hC, _, _⟩ := h
    have hF_free := (Module.IFlag.isSuccessivelyFree_iff_of_isGradation
      (Module.IFlag.isGradation_projLeftGradation_of_inter hC)).mp (h.isSuccessivelyFree_iff.mp hE)
    refine ⟨C, hC, fun i ↦ ?_, fun j ↦ ?_⟩
    · refine ⟨relPosEquiv h i, (isRankOneProjective_of_relPosEquiv h hC i).isRankOneFree_iff_free
        |>.mpr (Module.Free.of_equiv' (hF_free i)
          (LinearEquiv.ofEq _ _ (projLeftGradation_eq_of_inConstantRelativePosition h hC i))),
        fun k hk ↦ (isRankOneProjective_iff_eq_relPosEquiv h hC i k).mp hk.isRankOneProjective⟩
    · refine ⟨(relPosEquiv h).symm j, ?_, fun i hi ↦ (Equiv.eq_symm_apply (relPosEquiv h)).mpr
        ((isRankOneProjective_iff_eq_relPosEquiv h hC i j).mp hi.isRankOneProjective).symm⟩
      have hproj : Module.IsRankOneProjective R ↥(C (((relPosEquiv h).symm j).1, j.1)) := by
        have h0 := isRankOneProjective_of_relPosEquiv h hC ((relPosEquiv h).symm j)
        rwa [Equiv.apply_symm_apply] at h0
      have heq := projLeftGradation_eq_of_inConstantRelativePosition h hC ((relPosEquiv h).symm j)
      rw [Equiv.apply_symm_apply] at heq
      exact hproj.isRankOneFree_iff_free.mpr
        (Module.Free.of_equiv' (hF_free ((relPosEquiv h).symm j)) (LinearEquiv.ofEq _ _ heq))
  · have ⟨C, hC, _, _⟩ := hFree
    rw [Module.IFlag.isSuccessivelyFree_iff_of_isGradation
      (Module.IFlag.isGradation_projRightGradation_of_inter hC)]
    intro j
    have heq := projRightGradation_eq_of_inConstantRelativePosition hFree.inConstantRelativePosition
      hC j
    have hfp := (isRankOneFree_of_inConstantFreeRelativePosition hFree hC
      ((relPosEquiv hFree.inConstantRelativePosition).symm j)).1
    rw [Equiv.apply_symm_apply] at hfp
    exact Module.Free.of_equiv' hfp (LinearEquiv.ofEq _ _ heq.symm)
end SuccessivelyFreeRelativePosition

section VectorSpaces
variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  [LinearOrder I] [WellFoundedLT I] [LinearOrder J] [WellFoundedLT J]

/-- Over a field `K`, every `I`-flag is successively free. -/
theorem isSuccessivelyFree_of_field (E : Module.IFlag K V I) : E.IsSuccessivelyFree :=
  fun _ ↦ inferInstance
/-- Over a field `K`, `E ∩ F` admits a gradation for any `I`-flag `E` and `J`-flag `F`. -/
theorem exists_isGradation_inter_of_field (E : Module.IFlag K V I) (F : Module.IFlag K V J) :
    ∃ C : I × J → Submodule K V,
      (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C := by
  let G := E.toPosetFiltration.inter F.toPosetFiltration
  have hex : ∀ p : I × J, ∃ Cp : Submodule K V, G.ltSup p ⊔ Cp = G p ∧ Disjoint (G.ltSup p) Cp :=
    fun p ↦ by
      obtain ⟨C', hC'⟩ := Submodule.exists_isCompl ((G.ltSup p).comap (G p).subtype)
      obtain ⟨-, hsup, hdisj, -⟩ := Submodule.map_subtype_of_isCompl_comap (G.ltSup_le p) hC'
      exact ⟨C'.map (G p).subtype, hsup, hdisj⟩
  choose C hC using hex; exact ⟨C, ((G.isAlmostGradation_def C).mpr hC).isGradation_inter⟩
/-- Lemma: over a
field `K`, for any gradation `C` of `E ∩ F` and each `i ∈ I_s`, there exists a unique `j ∈ J_s`
such that `C (i, j)` has dimension `1`. -/
theorem existsUnique_finrank_eq_one_of_field {E : Module.IFlag K V I} {F : Module.IFlag K V J}
    {C : I × J → Submodule K V}
    (hC : (E.toPosetFiltration.inter F.toPosetFiltration).IsGradation C)
    (i : Order.SuccessorSubtype I) :
    ∃! j : Order.SuccessorSubtype J, Module.finrank K ↥(C (i.1, j.1)) = 1 := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty (PrimeSpectrum K))
  have hS_proj := Module.IFlag.isRankOneProjective_gradation_of_isSuccessorElem
    (Module.IFlag.isGradation_projLeftGradation_of_inter hC) i.2
  have hS_dim : Module.finrank K ↥(Submodule.PosetFiltration.projLeftGradation C i.1) = 1 :=
    (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K)
      (M := ↥(Submodule.PosetFiltration.projLeftGradation C i.1))) p₀).symm.trans (hS_proj.2.2 p₀)
  obtain ⟨v₀, hv₀_ne, hv₀_span⟩ := (finrank_eq_one_iff' (K := K)
    (V := ↥(Submodule.PosetFiltration.projLeftGradation C i.1))).mp hS_dim
  have hv_ne : (v₀ : V) ≠ 0 := fun h0 ↦ hv₀_ne (Subtype.ext h0)
  have hex_ne_bot : ∃ j₀ : J, C (i.1, j₀) ≠ ⊥ := by
    by_contra hall; push Not at hall
    have hbot : Submodule.PosetFiltration.projLeftGradation C i.1 = ⊥ := iSup_eq_bot.mpr hall
    exact hv_ne (by simpa [hbot] using v₀.2)
  obtain ⟨j₀, hj₀_ne_bot⟩ := hex_ne_bot
  have hj₀_succ : Order.IsSuccessorElem j₀ := by
    by_contra hnot
    exact hj₀_ne_bot (Module.IFlag.inter_gradation_eq_bot_of_not_isSuccessorElem_right hC i.1 hnot)
  have hj₀_eq_proj : C (i.1, j₀) = Submodule.PosetFiltration.projLeftGradation C i.1 := by
    refine le_antisymm (Submodule.PosetFiltration.le_projLeftGradation C i.1 j₀) ?_
    obtain ⟨u, huC, hu_ne⟩ := (Submodule.ne_bot_iff (C (i.1, j₀))).mp hj₀_ne_bot
    obtain ⟨c, hc⟩ := hv₀_span ⟨u, Submodule.PosetFiltration.le_projLeftGradation C i.1 j₀ huC⟩
    have hc_val : c • (v₀ : V) = u := congrArg Subtype.val hc
    have hc_ne : c ≠ 0 := fun h0 ↦ hu_ne (by simpa [h0] using hc_val.symm)
    have hv₀_mem : (v₀ : V) ∈ C (i.1, j₀) := by
      have hsmul : c⁻¹ • u ∈ C (i.1, j₀) := (C (i.1, j₀)).smul_mem c⁻¹ huC
      rwa [← hc_val, inv_smul_smul₀ hc_ne] at hsmul
    intro w hw; obtain ⟨d, hd⟩ := hv₀_span ⟨w, hw⟩
    have hd_val : d • (v₀ : V) = w := congrArg Subtype.val hd
    rw [← hd_val]; exact (C (i.1, j₀)).smul_mem d hv₀_mem
  have hIndC := Submodule.PosetFiltration.iSupIndep_fiber_left
    (Submodule.PosetFiltration.iSupIndep_of_isGradation_inter hC) i.1
  refine ⟨⟨j₀, hj₀_succ⟩, ?_, fun j hj_dim ↦ ?_⟩
  · dsimp only; rw [(LinearEquiv.ofEq _ _ hj₀_eq_proj).finrank_eq]; exact hS_dim
  · by_contra hne
    have hdisj : Disjoint (C (i.1, j.1)) (C (i.1, j₀)) :=
      hIndC.pairwiseDisjoint fun h ↦ hne (Subtype.ext h)
    have hle : C (i.1, j.1) ≤ C (i.1, j₀) :=
      (Submodule.PosetFiltration.le_projLeftGradation C i.1 j.1).trans_eq hj₀_eq_proj.symm
    have hbot : C (i.1, j.1) = ⊥ := eq_bot_iff.mpr fun x hx ↦ hdisj.le_bot ⟨hx, hle hx⟩
    have _hsub : Subsingleton ↥(C (i.1, j.1)) := hbot ▸ inferInstance
    have h0 : Module.finrank K ↥(C (i.1, j.1)) = 0 := Module.finrank_zero_of_subsingleton
    omega
private lemma isRankOneFree_iff_finrank_eq_one (W : Submodule K V) :
    Module.IsRankOneFree K ↥W ↔ Module.finrank K ↥W = 1 := by
  rw [Module.isRankOneFree_def]; obtain ⟨p₀⟩ := (inferInstance : Nonempty (PrimeSpectrum K))
  refine ⟨fun ⟨_, _, hstalk⟩ ↦ (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := ↥W))
    p₀).symm.trans (hstalk p₀), fun hdim ↦ ⟨inferInstance, ?_, fun p ↦ ?_⟩⟩
  · obtain ⟨b⟩ := (finrank_eq_one_iff (K := K) (V := ↥W) Unit).mp hdim
    exact Module.Finite.equiv (b.repr ≪≫ₗ Finsupp.uniqueLinearEquiv K K ()).symm
  · exact (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := K) (M := ↥W)) p).trans hdim
/-- Over a field `K`, every pair of well-ordered flags `(E, F)` is in constant free relative
position. -/
theorem inConstantFreeRelativePosition_of_field (E : Module.IFlag K V I) (F : Module.IFlag K V J) :
    InConstantFreeRelativePosition E F := by
  obtain ⟨C, hC⟩ := exists_isGradation_inter_of_field E F
  exact ⟨C, hC, fun i ↦ by
      simpa only [isRankOneFree_iff_finrank_eq_one] using existsUnique_finrank_eq_one_of_field hC i,
    fun j ↦ by
      simpa only [isRankOneFree_iff_finrank_eq_one] using
        existsUnique_finrank_eq_one_of_field hC.inter_swap j⟩
/-- Over a field `K`, every pair of well-ordered flags `(E, F)` is in constant relative
position. -/
theorem inConstantRelativePosition_of_field (E : Module.IFlag K V I) (F : Module.IFlag K V J) :
    InConstantRelativePosition E F :=
  (inConstantFreeRelativePosition_of_field E F).inConstantRelativePosition
end VectorSpaces
end Papers.arxiv_2112_00327
end
