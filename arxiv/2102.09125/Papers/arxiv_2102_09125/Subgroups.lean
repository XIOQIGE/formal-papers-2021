module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Farida Kachapova, "Formalizing Groups in Type Theory",
arXiv:2102.09125 (2021-02-17), https://arxiv.org/abs/2102.09125. Original paper
copyright (c) 2021 Farida Kachapova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Papers.arxiv_2102_09125.GroupDefs

/-!
# Subgroups, Set Products, Cosets, and Permutable Subgroups (`arXiv:2102.09125`)

Lean 4 (`v4.36.0-rc2`, `module` system, standard axioms only) formalization of Section 4
("Subgroups") and its Appendix proofs from Farida Kachapova, *Formalizing Groups in Type Theory*
(`arXiv:2102.09125`, 2021).

This module develops subgroups of total-operation subset groups (`IsSubgroupOn`), the left-coset
congruence relation (`cosetRel`) and its equivalence-relation and partition structure, integer
multiple subgroups (`mZSet`), element-set and set-set products (`leftCoset`, `rightCoset`,
`setMul₁`, `setMul₂`) and set inversion (`setInv`), associativity and inversion laws for cosets and
set products, conjugation of subgroups, and the characterization of permutable subgroups, together
with canonical bridges to Mathlib's `Subgroup`, `OrderIso`, `AddSubgroup.zmultiples`, `Partition`,
and `Set.image2`.

## Main declarations (`namespace Papers.arxiv_2102_09125`)

* Subgroup and coset relation predicates: `Papers.arxiv_2102_09125.cosetRel`,
  `Papers.arxiv_2102_09125.IsSubgroupOn`, with
  `_def`/`_iff` characterizations, projections (`IsSubgroupOn.subset`, `IsSubgroupOn.one_mem`,
  `IsSubgroupOn.closure1`, `IsSubgroupOn.closure2`, `IsSubgroupOn.inv_mem`,
  `IsSubgroupOn.mul_mem`), and Mathlib bridges (`IsSubgroupOn.toSubgroup`,
  `IsSubsetGroup.subgroupOrderIsoIsSubgroupOn`).
* Subgroup properties and lattice operations:
  `Papers.arxiv_2102_09125.IsSubgroupOn.isSubsetGroup`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.of_subset`, `Papers.arxiv_2102_09125.isSubgroupOn_self`,
`Papers.arxiv_2102_09125.isSubgroupOn_singleton_one`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.inter`,
  `Papers.arxiv_2102_09125.isSubgroupOn_sInter`.
* Multiples in `ℤ`: `Papers.arxiv_2102_09125.mZSet`,
  `Papers.arxiv_2102_09125.isSubgroupOn_mZSet`,
  `Papers.arxiv_2102_09125.mZSet_eq_zmultiples`.
* Coset equivalence relation: `Papers.arxiv_2102_09125.IsSubgroupOn.equivRelOn_cosetRel`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.cosetRel_iff_inter_eq`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.leftCoset_eq_cosetRel_inter`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.leftCoset_eq_iff_cosetRel`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.mem_toPartition_cosetRel_iff`.
* Set products, cosets, and set inverses: `Papers.arxiv_2102_09125.leftCoset`,
  `Papers.arxiv_2102_09125.rightCoset`,
`Papers.arxiv_2102_09125.setMul₁`, `Papers.arxiv_2102_09125.setMul₂`,
  `Papers.arxiv_2102_09125.setInv`,
  `Papers.arxiv_2102_09125.setMul₁_eq_setMul₂`, `Papers.arxiv_2102_09125.setMul₁_eq_image2`,
  `Papers.arxiv_2102_09125.leftCoset_eq_image`, `Papers.arxiv_2102_09125.rightCoset_eq_image`,
`Papers.arxiv_2102_09125.setInv_eq_image`, `Papers.arxiv_2102_09125.inv_mem_setInv`,
  `Papers.arxiv_2102_09125.mul_mem_leftCoset`,
  `Papers.arxiv_2102_09125.mul_mem_rightCoset`, `Papers.arxiv_2102_09125.mul_mem_setMul₁`.
* Subset product, inversion, and associativity laws: `Papers.arxiv_2102_09125.one_leftCoset`,
`Papers.arxiv_2102_09125.rightCoset_one`, `Papers.arxiv_2102_09125.setInv_subset`,
  `Papers.arxiv_2102_09125.leftCoset_subset`,
`Papers.arxiv_2102_09125.rightCoset_subset`, `Papers.arxiv_2102_09125.setInv_leftCoset`,
  `Papers.arxiv_2102_09125.setInv_rightCoset`,
  `Papers.arxiv_2102_09125.setMul₁_subset`, `Papers.arxiv_2102_09125.setInv_setMul₁`,
`Papers.arxiv_2102_09125.rightCoset_rightCoset_assoc`,
  `Papers.arxiv_2102_09125.leftCoset_rightCoset_assoc`,
`Papers.arxiv_2102_09125.leftCoset_leftCoset_assoc`,
  `Papers.arxiv_2102_09125.setMul₁_rightCoset_assoc`,
`Papers.arxiv_2102_09125.rightCoset_setMul₁_assoc`,
  `Papers.arxiv_2102_09125.leftCoset_setMul₁_assoc`,
  `Papers.arxiv_2102_09125.setMul₁_assoc`.
* Subgroup cosets, conjugates, and permutability:
  `Papers.arxiv_2102_09125.IsSubgroupOn.setInv_eq_self`,
`Papers.arxiv_2102_09125.IsSubgroupOn.setMul₁_self`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.setInv_setMul₁`,
`Papers.arxiv_2102_09125.IsSubgroupOn.setInv_leftCoset`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.setInv_rightCoset`,
`Papers.arxiv_2102_09125.IsSubgroupOn.conj_isSubgroupOn`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.leftCoset_eq_self_iff`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.rightCoset_eq_self_iff`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.isSubgroupOn_setMul₁_iff_comm`.
* Non-vacuity witnesses: `Papers.arxiv_2102_09125.permStabilizer`,
  `Papers.arxiv_2102_09125.isSubgroupOn_permStabilizer`,
  `Papers.arxiv_2102_09125.section4_nonvacuity_witness` on `permSet (Fin 3)`.

## Source correspondence

From `Groups.tex` (Section 4, lines 1232–1820, and Appendix,
lines 3660–5545):

* ``: `cosetRel`, `cosetRel_def`, `cosetRel_apply`, `IsSubgroupOn`,
  `isSubgroupOn_def`, `isSubgroupOn_iff`, `isSubgroupOn_iff_axioms`, `IsSubgroupOn.of_axioms`,
  `IsSubgroupOn.subset`, `IsSubgroupOn.one_mem`, `IsSubgroupOn.closure1`, `IsSubgroupOn.closure2`,
  `IsSubgroupOn.inv_mem`, `IsSubgroupOn.mul_mem`, plus Mathlib bridges `IsSubgroupOn.toSubgroup`,
  `IsSubgroupOn.mem_toSubgroup_iff`, `IsSubsetGroup.subgroupOrderIsoIsSubgroupOn`.
* ``: `IsSubgroupOn.isSubsetGroup` (part 1) and `IsSubgroupOn.of_subset`
  (part 2, strictly generalized by omitting the unused hypotheses `IsSubsetGroup G mul e inv` and
  `IsSubgroupOn G mul e inv B`).
* ``: `isSubgroupOn_self` (part 1), `isSubgroupOn_singleton_one`
  (part 2), `IsSubgroupOn.inter` (part 3, strictly generalized by omitting the unused hypothesis
  `IsSubsetGroup G mul e inv`), `isSubgroupOn_sInter` (part 4, strictly generalized by omitting the
  unused hypothesis `IsSubsetGroup G mul e inv`).
* ``: `mZSet`, `mZSet_def`, `mem_mZSet_iff`, `isSubgroupOn_mZSet` (proved for all
  `m : ℤ`, strictly generalizing `0 < m`), `mZSet_eq_zmultiples`.
* ``: `IsSubgroupOn.equivRelOn_cosetRel`.
* ``: `IsSubgroupOn.cosetRel_iff_inter_eq`.
* ``: `leftCoset`, `leftCoset_def`, `mem_leftCoset_iff`, `rightCoset`,
  `rightCoset_def`, `mem_rightCoset_iff`, `setMul₁`, `setMul₁_def`, `mem_setMul₁_iff`,
  `mem_setMul₁_iff_exists`, `setMul₂`, `setMul₂_def`, `mem_setMul₂_iff`, `setInv`, `setInv_def`,
  `mem_setInv_iff`, plus image characterizations `leftCoset_eq_image`, `rightCoset_eq_image`,
  `setInv_eq_image`.
* ``: `setMul₁_eq_setMul₂`, `setMul₁_eq_image2`.
* ``: `inv_mem_setInv` (part 1), `mul_mem_leftCoset` (part 2),
  `mul_mem_rightCoset` (part 3), `mul_mem_setMul₁` (part 4).
* ``: `IsSubgroupOn.leftCoset_eq_cosetRel_inter` (part 1),
  `IsSubgroupOn.leftCoset_eq_iff_cosetRel` (part 2), plus
  `IsSubgroupOn.mem_toPartition_cosetRel_iff`.
* ``: `one_leftCoset` (part 1), `rightCoset_one` (part 2), `setInv_subset`
  (part 3), `leftCoset_subset` (part 4), `rightCoset_subset` (part 5), `setInv_leftCoset` (part 6),
  `setInv_rightCoset` (part 7), `setMul₁_subset` (part 8), `setInv_setMul₁` (part 9).
* ``: `rightCoset_rightCoset_assoc` (part 1), `leftCoset_rightCoset_assoc`
  (part 2), `leftCoset_leftCoset_assoc` (part 3), `setMul₁_rightCoset_assoc` (part 4),
  `rightCoset_setMul₁_assoc` (part 5), `leftCoset_setMul₁_assoc` (part 6), `setMul₁_assoc`
  (part 7).
* ``: `IsSubgroupOn.setInv_eq_self` (part 1), `IsSubgroupOn.setMul₁_self`
  (part 2), `IsSubgroupOn.setInv_setMul₁` (part 3), `IsSubgroupOn.setInv_leftCoset` (part 4),
  `IsSubgroupOn.setInv_rightCoset` (part 5), `IsSubgroupOn.conj_isSubgroupOn` (part 6),
  `IsSubgroupOn.leftCoset_eq_self_iff` (part 7), plus `IsSubgroupOn.rightCoset_eq_self_iff`.
* ``: `IsSubgroupOn.isSubgroupOn_setMul₁_iff_comm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_09125

/-! ### Subgroups and the left-coset relation -/

/-- Left-coset congruence relation `cosetRel mul inv H` on `S`, holding at `(x, y)` iff
`mul (inv x) y ∈ H`. -/
def cosetRel {S : Type*} (mul : S → S → S) (inv : S → S) (H : Set S) : S → S → Prop :=
  fun x y ↦ mul (inv x) y ∈ H

lemma cosetRel_def {S : Type*} (mul : S → S → S) (inv : S → S) (H : Set S) :
    cosetRel mul inv H = fun x y ↦ mul (inv x) y ∈ H := rfl

@[simp, grind =]
lemma cosetRel_apply {S : Type*} (mul : S → S → S) (inv : S → S) (H : Set S) (x y : S) :
    cosetRel mul inv H x y ↔ mul (inv x) y ∈ H := Iff.rfl

/-- `IsSubgroupOn G mul e inv H` asserts that `H : Set S` is a subgroup of `G : Set S` with
respect to `(mul, e, inv)`: `H ⊆ G`, `e ∈ H`, `Closure1 H inv`, and `Closure2 H mul`. -/
def IsSubgroupOn {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S) (H : Set S) :
    Prop := H ⊆ G ∧ e ∈ H ∧ Closure1 H inv ∧ Closure2 H mul

lemma isSubgroupOn_def {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S)
    (H : Set S) :
    IsSubgroupOn G mul e inv H = (H ⊆ G ∧ e ∈ H ∧ Closure1 H inv ∧ Closure2 H mul) := rfl

lemma isSubgroupOn_iff {S : Type*} {G : Set S} {mul : S → S → S} {e : S} {inv : S → S}
    {H : Set S} :
    IsSubgroupOn G mul e inv H ↔ H ⊆ G ∧ e ∈ H ∧ Closure1 H inv ∧ Closure2 H mul := Iff.rfl

lemma isSubgroupOn_iff_axioms {S : Type*} {G : Set S} {mul : S → S → S} {e : S}
    {inv : S → S} {H : Set S} :
    IsSubgroupOn G mul e inv H ↔
      H ⊆ G ∧ e ∈ H ∧ (∀ x ∈ H, inv x ∈ H) ∧ (∀ x ∈ H, ∀ y ∈ H, mul x y ∈ H) := by
  rw [isSubgroupOn_iff, closure1_iff, closure2_iff]

section SubgroupAPI

variable {S : Type*} {G B C H : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- Constructor for `Papers.arxiv_2102_09125.IsSubgroupOn` from elementwise closure conditions. -/
lemma IsSubgroupOn.of_axioms (hsub : H ⊆ G) (hone : e ∈ H) (hinv : ∀ x ∈ H, inv x ∈ H)
    (hmul : ∀ x ∈ H, ∀ y ∈ H, mul x y ∈ H) :
    IsSubgroupOn G mul e inv H :=
  isSubgroupOn_iff_axioms.mpr ⟨hsub, hone, hinv, hmul⟩

/-- Subset inclusion `H ⊆ G` from `IsSubgroupOn G mul e inv H`. -/
lemma IsSubgroupOn.subset (hH : IsSubgroupOn G mul e inv H) : H ⊆ G := hH.1

/-- Identity membership `e ∈ H` from `IsSubgroupOn G mul e inv H`. -/
lemma IsSubgroupOn.one_mem (hH : IsSubgroupOn G mul e inv H) : e ∈ H := hH.2.1

/-- Unary closure `Closure1 H inv` from `IsSubgroupOn G mul e inv H`. -/
lemma IsSubgroupOn.closure1 (hH : IsSubgroupOn G mul e inv H) : Closure1 H inv := hH.2.2.1

/-- Binary closure `Closure2 H mul` from `IsSubgroupOn G mul e inv H`. -/
lemma IsSubgroupOn.closure2 (hH : IsSubgroupOn G mul e inv H) : Closure2 H mul := hH.2.2.2

/-- Elementwise closure under `inv` for `IsSubgroupOn G mul e inv H`. -/
lemma IsSubgroupOn.inv_mem (hH : IsSubgroupOn G mul e inv H) {x : S} (hx : x ∈ H) :
    inv x ∈ H := hH.closure1.mem hx

/-- Elementwise closure under `mul` for `IsSubgroupOn G mul e inv H`. -/
lemma IsSubgroupOn.mul_mem (hH : IsSubgroupOn G mul e inv H) {x y : S}
    (hx : x ∈ H) (hy : y ∈ H) : mul x y ∈ H := hH.closure2.mem hx hy

/-- Canonical Mathlib `Subgroup ↥G` induced by `hH : IsSubgroupOn G mul e inv H` under the
`Group ↥G` instance `u.toGroup`. -/
def IsSubgroupOn.toSubgroup (u : IsSubsetGroup G mul e inv) (hH : IsSubgroupOn G mul e inv H) :
    @Subgroup ↥G u.toGroup :=
  let _ : Group ↥G := u.toGroup
  { carrier := {a : ↥G | a.1 ∈ H}
    one_mem' := by
      change ((1 : ↥G) : S) ∈ H
      rw [u.toGroup_coe_one]
      exact hH.one_mem
    mul_mem' := fun {a b} ha hb ↦ by
      change ((a * b : ↥G) : S) ∈ H
      rw [u.toGroup_coe_mul]
      exact hH.mul_mem ha hb
    inv_mem' := fun {a} ha ↦ by
      change ((a⁻¹ : ↥G) : S) ∈ H
      rw [u.toGroup_coe_inv]
      exact hH.inv_mem ha }

/-- Membership characterization for `IsSubgroupOn.toSubgroup`. -/
lemma IsSubgroupOn.mem_toSubgroup_iff (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) (a : ↥G) :
    @Membership.mem ↥G (@Subgroup ↥G u.toGroup)
      (@SetLike.instMembership (@Subgroup ↥G u.toGroup) ↥G (@Subgroup.instSetLike ↥G u.toGroup))
      (hH.toSubgroup u) a ↔ a.1 ∈ H := Iff.rfl

/-- Order isomorphism between Mathlib's `Subgroup ↥G` (with `u.toGroup`) and subsets
`{H : Set S // IsSubgroupOn G mul e inv H}` ordered by inclusion. -/
def IsSubsetGroup.subgroupOrderIsoIsSubgroupOn (u : IsSubsetGroup G mul e inv) :
    @Subgroup ↥G u.toGroup ≃o {H : Set S // IsSubgroupOn G mul e inv H} :=
  let _ : Group ↥G := u.toGroup
  { toEquiv :=
      { toFun := fun K ↦
          ⟨Subtype.val '' (K : Set ↥G), by
            refine IsSubgroupOn.of_axioms ?_ ?_ ?_ ?_
            · rintro _ ⟨a, _, rfl⟩
              exact a.2
            · exact ⟨1, K.one_mem, u.toGroup_coe_one⟩
            · rintro _ ⟨a, ha, rfl⟩
              exact ⟨a⁻¹, K.inv_mem ha, u.toGroup_coe_inv a⟩
            · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
              exact ⟨a * b, K.mul_mem ha hb, u.toGroup_coe_mul a b⟩⟩
        invFun := fun H ↦ H.2.toSubgroup u
        left_inv := fun K ↦ by
          ext a
          exact ⟨fun ⟨b, hb, hba⟩ ↦ Subtype.ext hba ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
        right_inv := fun ⟨H, hH⟩ ↦ by
          apply Subtype.ext
          ext x
          exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hH.subset hx⟩, hx, rfl⟩⟩ }
    map_rel_iff' := fun {K₁ K₂} ↦ by
      dsimp only [Equiv.coe_fn_mk]
      change Subtype.val '' (K₁ : Set ↥G) ⊆ Subtype.val '' (K₂ : Set ↥G) ↔ K₁ ≤ K₂
      rw [Set.image_subset_image_iff Subtype.val_injective, SetLike.coe_subset_coe] }

/-- Evaluation of `IsSubsetGroup.subgroupOrderIsoIsSubgroupOn` on a subgroup `K`. -/
lemma IsSubsetGroup.subgroupOrderIsoIsSubgroupOn_apply_coe (u : IsSubsetGroup G mul e inv)
    (K : @Subgroup ↥G u.toGroup) :
    (u.subgroupOrderIsoIsSubgroupOn K).1 =
      Subtype.val '' (@SetLike.coe (@Subgroup ↥G u.toGroup) ↥G
        (@Subgroup.instSetLike ↥G u.toGroup) K) := rfl

/-- Inverse evaluation of `IsSubsetGroup.subgroupOrderIsoIsSubgroupOn`. -/
lemma IsSubsetGroup.subgroupOrderIsoIsSubgroupOn_symm_apply (u : IsSubsetGroup G mul e inv)
    (H : {H : Set S // IsSubgroupOn G mul e inv H}) :
    (u.subgroupOrderIsoIsSubgroupOn).symm H = H.2.toSubgroup u := rfl

/-! ### Basic properties and intersections of subgroups -/

/-- Every subgroup `H` of a subset group `G` is itself a subset group under `(mul, e, inv)`. -/
theorem IsSubgroupOn.isSubsetGroup (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) :
    IsSubsetGroup H mul e inv :=
  IsSubsetGroup.of_axioms hH.closure2
    (assocOn_iff.mpr fun _ hx _ hy _ hz ↦
      u.mul_assoc_on (hH.subset hx) (hH.subset hy) (hH.subset hz))
    ⟨hH.one_mem, fun _ hx ↦ ⟨u.mul_one_on (hH.subset hx), u.one_mul_on (hH.subset hx)⟩⟩
    hH.closure1
    (fun _ hx ↦ ⟨u.mul_inv_on (hH.subset hx), u.inv_mul_on (hH.subset hx)⟩)

/-- If `C` is a subgroup of `G` and `C ⊆ B`, then `C` is a subgroup of `B`. -/
theorem IsSubgroupOn.of_subset (hC : IsSubgroupOn G mul e inv C) (hCB : C ⊆ B) :
    IsSubgroupOn B mul e inv C := ⟨hCB, hC.one_mem, hC.closure1, hC.closure2⟩

/-- Every subset group `G` is a subgroup of itself. -/
theorem isSubgroupOn_self (u : IsSubsetGroup G mul e inv) : IsSubgroupOn G mul e inv G :=
  IsSubgroupOn.of_axioms Set.Subset.rfl u.one_mem (fun _ hx ↦ u.inv_mem hx)
    (fun _ hx _ hy ↦ u.mul_mem hx hy)

/-- The singleton `{e}` is a subgroup of any subset group `G` with identity `e`. -/
theorem isSubgroupOn_singleton_one (u : IsSubsetGroup G mul e inv) :
    IsSubgroupOn G mul e inv {e} :=
  IsSubgroupOn.of_axioms (by rintro _ rfl; exact u.one_mem) (Set.mem_singleton e)
    (by rintro _ rfl; exact Set.mem_singleton_iff.mpr u.inv_one_on)
    (by rintro _ rfl _ rfl; exact Set.mem_singleton_iff.mpr (u.mul_one_on u.one_mem))

/-- The intersection `B ∩ C` of any two subgroups `B` and `C` of `G` is a subgroup of `G`. -/
theorem IsSubgroupOn.inter (hB : IsSubgroupOn G mul e inv B) (hC : IsSubgroupOn G mul e inv C) :
    IsSubgroupOn G mul e inv (B ∩ C) :=
  IsSubgroupOn.of_axioms (fun _ hx ↦ hB.subset hx.1) ⟨hB.one_mem, hC.one_mem⟩
    (fun _ hx ↦ ⟨hB.inv_mem hx.1, hC.inv_mem hx.2⟩)
    (fun _ hx _ hy ↦ ⟨hB.mul_mem hx.1 hy.1, hC.mul_mem hx.2 hy.2⟩)

/-- The intersection `⋂₀ U` of any nonempty collection `U` of subgroups of `G` is a subgroup
of `G`. -/
theorem isSubgroupOn_sInter {U : Set (Set S)} (hne : U.Nonempty)
    (hU : ∀ X ∈ U, IsSubgroupOn G mul e inv X) :
    IsSubgroupOn G mul e inv (⋂₀ U) := by
  refine IsSubgroupOn.of_axioms ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨X, hX⟩ := hne
    exact (hU X hX).subset (Set.mem_sInter.mp hx X hX)
  · exact Set.mem_sInter.mpr fun X hX ↦ (hU X hX).one_mem
  · exact fun x hx ↦ Set.mem_sInter.mpr fun X hX ↦
      (hU X hX).inv_mem (Set.mem_sInter.mp hx X hX)
  · exact fun x hx y hy ↦ Set.mem_sInter.mpr fun X hX ↦
      (hU X hX).mul_mem (Set.mem_sInter.mp hx X hX) (Set.mem_sInter.mp hy X hX)

end SubgroupAPI

/-! ### Multiples in the additive group of integers -/

/-- Set `mℤ = {x : ℤ | ∃ n : ℤ, x = m * n}` of integer multiples of `m : ℤ`. -/
def mZSet (m : ℤ) : Set ℤ :=
  {x : ℤ | ∃ n : ℤ, x = m * n}

lemma mZSet_def (m : ℤ) : mZSet m = {x : ℤ | ∃ n : ℤ, x = m * n} := rfl

@[simp, grind =]
lemma mem_mZSet_iff {m x : ℤ} : x ∈ mZSet m ↔ ∃ n : ℤ, x = m * n := Iff.rfl

/-- `mZSet m` coincides with the underlying set of Mathlib's `AddSubgroup.zmultiples m`. -/
theorem mZSet_eq_zmultiples (m : ℤ) :
    mZSet m = (AddSubgroup.zmultiples m : Set ℤ) := by
  ext x
  rw [mem_mZSet_iff, SetLike.mem_coe, Int.mem_zmultiples_iff]
  rfl

/-- For every integer `m : ℤ`, `mZSet m` is a subgroup of `(ℤ, +, 0, -)` on `Set.univ`. -/
theorem isSubgroupOn_mZSet (m : ℤ) :
    IsSubgroupOn (Set.univ : Set ℤ) (· + ·) 0 (-·) (mZSet m) := by
  refine IsSubgroupOn.of_axioms (Set.subset_univ _) ⟨0, (Int.mul_zero m).symm⟩ ?_ ?_
  · rintro _ ⟨n, rfl⟩
    exact ⟨-n, (Int.mul_neg m n).symm⟩
  · rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨n₁ + n₂, (Int.mul_add m n₁ n₂).symm⟩

/-! ### Coset congruence as an equivalence relation -/

section CosetEquiv

variable {S : Type*} {G H : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- For any subgroup `H` of a subset group `G`, the relation `cosetRel mul inv H` is an
equivalence relation on `G`. -/
theorem IsSubgroupOn.equivRelOn_cosetRel (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) :
    EquivRelOn G (cosetRel mul inv H) := by
  rw [equivRelOn_iff, reflOn_iff, symmOn_iff, transOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [cosetRel_apply, u.inv_mul_on hx]
    exact hH.one_mem
  · intro x hx y hy hxy
    rw [cosetRel_apply] at hxy ⊢
    have hinv : inv (mul (inv x) y) ∈ H := hH.inv_mem hxy
    rw [u.mul_inv_rev_on (u.inv_mem hx) hy, u.inv_inv_on hx] at hinv
    exact hinv
  · intro x hx y hy z hz hxy hyz
    rw [cosetRel_apply] at hxy hyz ⊢
    have hprod : mul (mul (inv x) y) (mul (inv y) z) ∈ H := hH.mul_mem hxy hyz
    have hcalc : mul (mul (inv x) y) (mul (inv y) z) = mul (inv x) z := by
      calc
        mul (mul (inv x) y) (mul (inv y) z)
            = mul (inv x) (mul y (mul (inv y) z)) :=
              u.mul_assoc_on (u.inv_mem hx) hy (hH.subset hyz)
        _ = mul (inv x) (mul (mul y (inv y)) z) := by
              rw [← u.mul_assoc_on hy (u.inv_mem hy) hz]
        _ = mul (inv x) (mul e z) := by rw [u.mul_inv_on hy]
        _ = mul (inv x) z := by rw [u.one_mul_on hz]
    rwa [hcalc] at hprod

/-- For a subgroup `H` of a subset group `G` and `x, y ∈ G`, `cosetRel mul inv H x y` holds if
and only if `{z | cosetRel mul inv H x z} ∩ G = {z | cosetRel mul inv H y z} ∩ G`. -/
theorem IsSubgroupOn.cosetRel_iff_inter_eq (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) {x y : S} (hx : x ∈ G) (hy : y ∈ G) :
    cosetRel mul inv H x y ↔
      {z : S | cosetRel mul inv H x z} ∩ G = {z : S | cosetRel mul inv H y z} ∩ G := by
  have heqv := hH.equivRelOn_cosetRel u
  constructor
  · intro hxy
    have hyx := heqv.symm hx hy hxy
    ext z
    exact ⟨fun ⟨hxz, hz⟩ ↦ ⟨heqv.trans hy hx hz hyx hxz, hz⟩,
      fun ⟨hyz, hz⟩ ↦ ⟨heqv.trans hx hy hz hxy hyz, hz⟩⟩
  · intro heq
    have hy_mem : y ∈ {z : S | cosetRel mul inv H y z} ∩ G := ⟨heqv.refl hy, hy⟩
    rw [← heq] at hy_mem
    exact hy_mem.1

end CosetEquiv

/-! ### Set products, cosets, and set inversion -/

/-- Left coset / left translation `g · B = {x : S | ∃ b ∈ B, x = mul g b}`. -/
def leftCoset {S : Type*} (mul : S → S → S) (g : S) (B : Set S) : Set S :=
  {x | ∃ b ∈ B, x = mul g b}

lemma leftCoset_def {S : Type*} (mul : S → S → S) (g : S) (B : Set S) :
    leftCoset mul g B = {x | ∃ b ∈ B, x = mul g b} := rfl

@[simp, grind =]
lemma mem_leftCoset_iff {S : Type*} {mul : S → S → S} {g : S} {B : Set S} {x : S} :
    x ∈ leftCoset mul g B ↔ ∃ b ∈ B, x = mul g b := Iff.rfl

/-- `leftCoset mul g B` coincides with the image `(mul g) '' B`. -/
theorem leftCoset_eq_image {S : Type*} (mul : S → S → S) (g : S) (B : Set S) :
    leftCoset mul g B = (mul g) '' B := by
  ext x; rw [mem_leftCoset_iff, Set.mem_image]
  exact ⟨fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩, fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩⟩

/-- Right coset / right translation `B · g = {x : S | ∃ b ∈ B, x = mul b g}`. -/
def rightCoset {S : Type*} (mul : S → S → S) (B : Set S) (g : S) : Set S :=
  {x | ∃ b ∈ B, x = mul b g}

lemma rightCoset_def {S : Type*} (mul : S → S → S) (B : Set S) (g : S) :
    rightCoset mul B g = {x | ∃ b ∈ B, x = mul b g} := rfl

@[simp, grind =]
lemma mem_rightCoset_iff {S : Type*} {mul : S → S → S} {B : Set S} {g x : S} :
    x ∈ rightCoset mul B g ↔ ∃ b ∈ B, x = mul b g := Iff.rfl

/-- `rightCoset mul B g` coincides with the image `(fun b ↦ mul b g) '' B`. -/
theorem rightCoset_eq_image {S : Type*} (mul : S → S → S) (B : Set S) (g : S) :
    rightCoset mul B g = (fun b ↦ mul b g) '' B := by
  ext x; rw [mem_rightCoset_iff, Set.mem_image]
  exact ⟨fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩, fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩⟩

/-- Set product `B · C = {x : S | ∃ c ∈ C, x ∈ rightCoset mul B c}` via right translations. -/
def setMul₁ {S : Type*} (mul : S → S → S) (B C : Set S) : Set S :=
  {x | ∃ c ∈ C, x ∈ rightCoset mul B c}

lemma setMul₁_def {S : Type*} (mul : S → S → S) (B C : Set S) :
    setMul₁ mul B C = {x | ∃ c ∈ C, x ∈ rightCoset mul B c} := rfl

@[simp, grind =]
lemma mem_setMul₁_iff {S : Type*} {mul : S → S → S} {B C : Set S} {x : S} :
    x ∈ setMul₁ mul B C ↔ ∃ c ∈ C, x ∈ rightCoset mul B c := Iff.rfl

/-- Direct two-element existential characterization of membership in
`Papers.arxiv_2102_09125.setMul₁`. -/
lemma mem_setMul₁_iff_exists {S : Type*} {mul : S → S → S} {B C : Set S} {x : S} :
    x ∈ setMul₁ mul B C ↔ ∃ b ∈ B, ∃ c ∈ C, x = mul b c := by
  simp only [mem_setMul₁_iff, mem_rightCoset_iff]
  exact ⟨fun ⟨c, hc, b, hb, hx⟩ ↦ ⟨b, hb, c, hc, hx⟩, fun ⟨b, hb, c, hc, hx⟩ ↦ ⟨c, hc, b, hb, hx⟩⟩

/-- Set product `{x : S | ∃ b ∈ B, x ∈ leftCoset mul b C}` via left translations. -/
def setMul₂ {S : Type*} (mul : S → S → S) (B C : Set S) : Set S :=
  {x | ∃ b ∈ B, x ∈ leftCoset mul b C}

lemma setMul₂_def {S : Type*} (mul : S → S → S) (B C : Set S) :
    setMul₂ mul B C = {x | ∃ b ∈ B, x ∈ leftCoset mul b C} := rfl

@[simp, grind =]
lemma mem_setMul₂_iff {S : Type*} {mul : S → S → S} {B C : Set S} {x : S} :
    x ∈ setMul₂ mul B C ↔ ∃ b ∈ B, x ∈ leftCoset mul b C := Iff.rfl

/-- Elementwise set inverse `B⁻¹ = {x : S | ∃ b ∈ B, x = inv b}`. -/
def setInv {S : Type*} (inv : S → S) (B : Set S) : Set S := {x | ∃ b ∈ B, x = inv b}

lemma setInv_def {S : Type*} (inv : S → S) (B : Set S) :
    setInv inv B = {x | ∃ b ∈ B, x = inv b} := rfl

@[simp, grind =]
lemma mem_setInv_iff {S : Type*} {inv : S → S} {B : Set S} {x : S} :
    x ∈ setInv inv B ↔ ∃ b ∈ B, x = inv b := Iff.rfl

/-- `setInv inv B` coincides with the image `inv '' B`. -/
theorem setInv_eq_image {S : Type*} (inv : S → S) (B : Set S) :
    setInv inv B = inv '' B := by
  ext x
  rw [mem_setInv_iff, Set.mem_image]
  exact ⟨fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩, fun ⟨b, hb, hx⟩ ↦ ⟨b, hb, hx.symm⟩⟩

/-- Equivalence of the right-coset (`setMul₁`) and left-coset (`setMul₂`) definitions of set
multiplication. -/
theorem setMul₁_eq_setMul₂ {S : Type*} (mul : S → S → S) (B C : Set S) :
    setMul₁ mul B C = setMul₂ mul B C := by
  ext x
  rw [mem_setMul₁_iff_exists, mem_setMul₂_iff]
  simp only [mem_leftCoset_iff]

/-- `setMul₁ mul B C` coincides with Mathlib's `Set.image2 mul B C`. -/
theorem setMul₁_eq_image2 {S : Type*} (mul : S → S → S) (B C : Set S) :
    setMul₁ mul B C = Set.image2 mul B C := by
  ext x
  rw [mem_setMul₁_iff_exists, Set.mem_image2]
  exact ⟨fun ⟨b, hb, c, hc, hx⟩ ↦ ⟨b, hb, c, hc, hx.symm⟩,
    fun ⟨b, hb, c, hc, hx⟩ ↦ ⟨b, hb, c, hc, hx.symm⟩⟩

/-- If `b ∈ B`, then `inv b ∈ setInv inv B`. -/
theorem inv_mem_setInv {S : Type*} {inv : S → S} {B : Set S} {b : S} (hb : b ∈ B) :
    inv b ∈ setInv inv B := ⟨b, hb, rfl⟩

/-- If `b ∈ B`, then `mul g b ∈ leftCoset mul g B`. -/
theorem mul_mem_leftCoset {S : Type*} {mul : S → S → S} {B : Set S} {g b : S} (hb : b ∈ B) :
    mul g b ∈ leftCoset mul g B := ⟨b, hb, rfl⟩

/-- If `b ∈ B`, then `mul b g ∈ rightCoset mul B g`. -/
theorem mul_mem_rightCoset {S : Type*} {mul : S → S → S} {B : Set S} {g b : S} (hb : b ∈ B) :
    mul b g ∈ rightCoset mul B g := ⟨b, hb, rfl⟩

/-- If `b ∈ B` and `c ∈ C`, then `mul b c ∈ setMul₁ mul B C`. -/
theorem mul_mem_setMul₁ {S : Type*} {mul : S → S → S} {B C : Set S} {b c : S}
    (hb : b ∈ B) (hc : c ∈ C) :
    mul b c ∈ setMul₁ mul B C := ⟨c, hc, b, hb, rfl⟩

/-! ### Left cosets as equivalence classes -/

section CosetClasses

variable {S : Type*} {G H : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- For a subgroup `H` of a subset group `G` and `x ∈ G`, the left coset `leftCoset mul x H`
coincides with the `cosetRel`-equivalence class `{z | cosetRel mul inv H x z} ∩ G`. -/
theorem IsSubgroupOn.leftCoset_eq_cosetRel_inter (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) {x : S} (hx : x ∈ G) :
    leftCoset mul x H = {z : S | cosetRel mul inv H x z} ∩ G := by
  ext z
  simp only [mem_leftCoset_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, cosetRel_apply]
  constructor
  · rintro ⟨h, hh, rfl⟩
    have hinv_eq : h = mul (inv x) (mul x h) :=
      u.eq_inv_mul_of_mul_eq hx (hH.subset hh) rfl
    exact ⟨hinv_eq ▸ hh, u.mul_mem hx (hH.subset hh)⟩
  · rintro ⟨hxz, hz⟩
    refine ⟨mul (inv x) z, hxz, ?_⟩
    calc
      z = mul e z := (u.one_mul_on hz).symm
      _ = mul (mul x (inv x)) z := by rw [u.mul_inv_on hx]
      _ = mul x (mul (inv x) z) := u.mul_assoc_on hx (u.inv_mem hx) hz

/-- For a subgroup `H` of a subset group `G` and `x, y ∈ G`, the left cosets `leftCoset mul x H`
and `leftCoset mul y H` are equal if and only if `cosetRel mul inv H x y` holds. -/
theorem IsSubgroupOn.leftCoset_eq_iff_cosetRel (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) {x y : S} (hx : x ∈ G) (hy : y ∈ G) :
    leftCoset mul x H = leftCoset mul y H ↔ cosetRel mul inv H x y := by
  rw [hH.leftCoset_eq_cosetRel_inter u hx, hH.leftCoset_eq_cosetRel_inter u hy,
    hH.cosetRel_iff_inter_eq u hx hy]

/-- The parts of the partition of `G` induced by `cosetRel mul inv H` are precisely the left cosets
`leftCoset mul x H` for `x ∈ G`. -/
theorem IsSubgroupOn.mem_toPartition_cosetRel_iff (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) {A : Set S} :
    A ∈ (hH.equivRelOn_cosetRel u).toPartition ↔ ∃ x ∈ G, A = leftCoset mul x H := by
  rw [EquivRelOn.mem_toPartition_iff]
  exact ⟨fun ⟨x, hx, hA⟩ ↦ ⟨x, hx, hA.trans (hH.leftCoset_eq_cosetRel_inter u hx).symm⟩,
    fun ⟨x, hx, hA⟩ ↦ ⟨x, hx, hA.trans (hH.leftCoset_eq_cosetRel_inter u hx)⟩⟩

end CosetClasses

/-! ### Subset product, inversion, and associativity laws -/

section SetOperations

variable {S : Type*} {G B C D : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- Left identity law `leftCoset mul e B = B` for a subset `B ⊆ G` of a subset group `G`. -/
theorem one_leftCoset (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) :
    leftCoset mul e B = B := by
  ext x
  rw [mem_leftCoset_iff]
  exact ⟨fun ⟨b, hb, hx⟩ ↦ (hx.trans (u.one_mul_on (hB hb))) ▸ hb,
    fun hx ↦ ⟨x, hx, (u.one_mul_on (hB hx)).symm⟩⟩

/-- Right identity law `rightCoset mul B e = B` for a subset `B ⊆ G` of a subset group `G`. -/
theorem rightCoset_one (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) :
    rightCoset mul B e = B := by
  ext x
  rw [mem_rightCoset_iff]
  exact ⟨fun ⟨b, hb, hx⟩ ↦ (hx.trans (u.mul_one_on (hB hb))) ▸ hb,
    fun hx ↦ ⟨x, hx, (u.mul_one_on (hB hx)).symm⟩⟩

/-- If `B ⊆ G`, then `setInv inv B ⊆ G`. -/
theorem setInv_subset (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) : setInv inv B ⊆ G :=
  fun _ ⟨_, hb, h⟩ ↦ h ▸ u.inv_mem (hB hb)

/-- If `B ⊆ G` and `g ∈ G`, then `leftCoset mul g B ⊆ G`. -/
theorem leftCoset_subset (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) {g : S} (hg : g ∈ G) :
    leftCoset mul g B ⊆ G := fun _ ⟨_, hb, h⟩ ↦ h ▸ u.mul_mem hg (hB hb)

/-- If `B ⊆ G` and `g ∈ G`, then `rightCoset mul B g ⊆ G`. -/
theorem rightCoset_subset (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) {g : S} (hg : g ∈ G) :
    rightCoset mul B g ⊆ G := fun _ ⟨_, hb, h⟩ ↦ h ▸ u.mul_mem (hB hb) hg

/-- Inversion of a left translate: `(g · B)⁻¹ = B⁻¹ · g⁻¹` for `B ⊆ G` and `g ∈ G`. -/
theorem setInv_leftCoset (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) {g : S} (hg : g ∈ G) :
    setInv inv (leftCoset mul g B) = rightCoset mul (setInv inv B) (inv g) := by
  ext x; simp only [mem_setInv_iff, mem_leftCoset_iff, mem_rightCoset_iff]; constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨inv b, ⟨b, hb, rfl⟩, u.mul_inv_rev_on hg (hB hb)⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨mul g b, ⟨b, hb, rfl⟩, (u.mul_inv_rev_on hg (hB hb)).symm⟩

/-- Inversion of a right translate: `(B · g)⁻¹ = g⁻¹ · B⁻¹` for `B ⊆ G` and `g ∈ G`. -/
theorem setInv_rightCoset (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) {g : S} (hg : g ∈ G) :
    setInv inv (rightCoset mul B g) = leftCoset mul (inv g) (setInv inv B) := by
  ext x; simp only [mem_setInv_iff, mem_rightCoset_iff, mem_leftCoset_iff]; constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨inv b, ⟨b, hb, rfl⟩, u.mul_inv_rev_on (hB hb) hg⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨mul b g, ⟨b, hb, rfl⟩, (u.mul_inv_rev_on (hB hb) hg).symm⟩

/-- If `B ⊆ G` and `C ⊆ G`, then `setMul₁ mul B C ⊆ G`. -/
theorem setMul₁_subset (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) (hC : C ⊆ G) :
    setMul₁ mul B C ⊆ G := fun _ hx ↦
  let ⟨_, hb, _, hc, h⟩ := mem_setMul₁_iff_exists.mp hx; h ▸ u.mul_mem (hB hb) (hC hc)

/-- Inversion of a set product: `(B · C)⁻¹ = C⁻¹ · B⁻¹` for `B ⊆ G` and `C ⊆ G`. -/
theorem setInv_setMul₁ (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) (hC : C ⊆ G) :
    setInv inv (setMul₁ mul B C) = setMul₁ mul (setInv inv C) (setInv inv B) := by
  ext x
  simp only [mem_setInv_iff, mem_setMul₁_iff_exists]
  constructor
  · rintro ⟨_, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨inv c, ⟨c, hc, rfl⟩, inv b, ⟨b, hb, rfl⟩, u.mul_inv_rev_on (hB hb) (hC hc)⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨mul b c, ⟨b, hb, c, hc, rfl⟩, (u.mul_inv_rev_on (hB hb) (hC hc)).symm⟩

/-- Associativity `(B · g) · h = B · (g · h)` for `B ⊆ G` and `g, h ∈ G`. -/
theorem rightCoset_rightCoset_assoc (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) {g h : S}
    (hg : g ∈ G) (hh : h ∈ G) :
    rightCoset mul (rightCoset mul B g) h = rightCoset mul B (mul g h) := by
  ext x; simp only [mem_rightCoset_iff]; constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b, hb, u.mul_assoc_on (hB hb) hg hh⟩
  · rintro ⟨b, hb, rfl⟩; exact ⟨mul b g, ⟨b, hb, rfl⟩, (u.mul_assoc_on (hB hb) hg hh).symm⟩

/-- Mixed associativity `(g · B) · h = g · (B · h)` for `B ⊆ G` and `g, h ∈ G`. -/
theorem leftCoset_rightCoset_assoc (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) {g h : S}
    (hg : g ∈ G) (hh : h ∈ G) :
    rightCoset mul (leftCoset mul g B) h = leftCoset mul g (rightCoset mul B h) := by
  ext x; simp only [mem_rightCoset_iff, mem_leftCoset_iff]; constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨mul b h, ⟨b, hb, rfl⟩, u.mul_assoc_on hg (hB hb) hh⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨mul g b, ⟨b, hb, rfl⟩, (u.mul_assoc_on hg (hB hb) hh).symm⟩

/-- Associativity `(g · h) · B = g · (h · B)` for `B ⊆ G` and `g, h ∈ G`. -/
theorem leftCoset_leftCoset_assoc (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) {g h : S}
    (hg : g ∈ G) (hh : h ∈ G) :
    leftCoset mul (mul g h) B = leftCoset mul g (leftCoset mul h B) := by
  ext x; simp only [mem_leftCoset_iff]; constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨mul h b, ⟨b, hb, rfl⟩, u.mul_assoc_on hg hh (hB hb)⟩
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact ⟨b, hb, (u.mul_assoc_on hg hh (hB hb)).symm⟩

/-- Associativity `(B · C) · g = B · (C · g)` for `B, C ⊆ G` and `g ∈ G`. -/
theorem setMul₁_rightCoset_assoc (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) (hC : C ⊆ G)
    {g : S} (hg : g ∈ G) :
    rightCoset mul (setMul₁ mul B C) g = setMul₁ mul B (rightCoset mul C g) := by
  ext x
  simp only [mem_rightCoset_iff, mem_setMul₁_iff_exists]
  constructor
  · rintro ⟨_, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨b, hb, mul c g, ⟨c, hc, rfl⟩, u.mul_assoc_on (hB hb) (hC hc) hg⟩
  · rintro ⟨b, hb, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨mul b c, ⟨b, hb, c, hc, rfl⟩, (u.mul_assoc_on (hB hb) (hC hc) hg).symm⟩

/-- Associativity `(B · g) · C = B · (g · C)` for `B, C ⊆ G` and `g ∈ G`. -/
theorem rightCoset_setMul₁_assoc (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) (hC : C ⊆ G)
    {g : S} (hg : g ∈ G) :
    setMul₁ mul (rightCoset mul B g) C = setMul₁ mul B (leftCoset mul g C) := by
  ext x
  simp only [mem_setMul₁_iff_exists, mem_rightCoset_iff, mem_leftCoset_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨b, hb, mul g c, ⟨c, hc, rfl⟩, u.mul_assoc_on (hB hb) hg (hC hc)⟩
  · rintro ⟨b, hb, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨mul b g, ⟨b, hb, rfl⟩, c, hc, (u.mul_assoc_on (hB hb) hg (hC hc)).symm⟩

/-- Associativity `(g · B) · C = g · (B · C)` for `B, C ⊆ G` and `g ∈ G`. -/
theorem leftCoset_setMul₁_assoc (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) (hC : C ⊆ G)
    {g : S} (hg : g ∈ G) :
    setMul₁ mul (leftCoset mul g B) C = leftCoset mul g (setMul₁ mul B C) := by
  ext x
  simp only [mem_setMul₁_iff_exists, mem_leftCoset_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨mul b c, ⟨b, hb, c, hc, rfl⟩, u.mul_assoc_on hg (hB hb) (hC hc)⟩
  · rintro ⟨_, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨mul g b, ⟨b, hb, rfl⟩, c, hc, (u.mul_assoc_on hg (hB hb) (hC hc)).symm⟩

/-- Associativity `(B · C) · D = B · (C · D)` of set multiplication for `B, C, D ⊆ G`. -/
theorem setMul₁_assoc (u : IsSubsetGroup G mul e inv) (hB : B ⊆ G) (hC : C ⊆ G) (hD : D ⊆ G) :
    setMul₁ mul (setMul₁ mul B C) D = setMul₁ mul B (setMul₁ mul C D) := by
  ext x
  simp only [mem_setMul₁_iff_exists]
  constructor
  · rintro ⟨_, ⟨b, hb, c, hc, rfl⟩, d, hd, rfl⟩
    exact ⟨b, hb, mul c d, ⟨c, hc, d, hd, rfl⟩, u.mul_assoc_on (hB hb) (hC hc) (hD hd)⟩
  · rintro ⟨b, hb, _, ⟨c, hc, d, hd, rfl⟩, rfl⟩
    exact ⟨mul b c, ⟨b, hb, c, hc, rfl⟩, d, hd, (u.mul_assoc_on (hB hb) (hC hc) (hD hd)).symm⟩

end SetOperations

/-! ### Subgroup cosets, conjugation, and permutable subgroups -/

section SubgroupCosets

variable {S : Type*} {G B C D H : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- For any subgroup `H` of a subset group `G`, `setInv inv H = H`. -/
theorem IsSubgroupOn.setInv_eq_self (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) :
    setInv inv H = H := by
  ext x
  rw [mem_setInv_iff]
  exact ⟨fun ⟨h, hh, hx⟩ ↦ hx ▸ hH.inv_mem hh,
    fun hx ↦ ⟨inv x, hH.inv_mem hx, (u.inv_inv_on (hH.subset hx)).symm⟩⟩

/-- For any subgroup `H` of a subset group `G`, `setMul₁ mul H H = H`. -/
theorem IsSubgroupOn.setMul₁_self (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) :
    setMul₁ mul H H = H := by
  ext x
  rw [mem_setMul₁_iff_exists]
  exact ⟨fun ⟨h₁, hh₁, h₂, hh₂, hx⟩ ↦ hx ▸ hH.mul_mem hh₁ hh₂,
    fun hx ↦ ⟨x, hx, e, hH.one_mem, (u.mul_one_on (hH.subset hx)).symm⟩⟩

/-- For subgroups `H` and `D` of a subset group `G`, `(H · D)⁻¹ = D · H`. -/
theorem IsSubgroupOn.setInv_setMul₁ (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) (hD : IsSubgroupOn G mul e inv D) :
    setInv inv (setMul₁ mul H D) = setMul₁ mul D H := by
  rw [Papers.arxiv_2102_09125.setInv_setMul₁ u hH.subset hD.subset, hD.setInv_eq_self u,
    hH.setInv_eq_self u]

/-- For a subgroup `H` of a subset group `G` and `g ∈ G`, `(g · H)⁻¹ = H · g⁻¹`. -/
theorem IsSubgroupOn.setInv_leftCoset (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) {g : S} (hg : g ∈ G) :
    setInv inv (leftCoset mul g H) = rightCoset mul H (inv g) := by
  rw [Papers.arxiv_2102_09125.setInv_leftCoset u hH.subset hg, hH.setInv_eq_self u]

/-- For a subgroup `H` of a subset group `G` and `g ∈ G`, `(H · g)⁻¹ = g⁻¹ · H`. -/
theorem IsSubgroupOn.setInv_rightCoset (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) {g : S} (hg : g ∈ G) :
    setInv inv (rightCoset mul H g) = leftCoset mul (inv g) H := by
  rw [Papers.arxiv_2102_09125.setInv_rightCoset u hH.subset hg, hH.setInv_eq_self u]

/-- For a subgroup `H` of a subset group `G` and `g ∈ G`, the conjugate `(g⁻¹ · H) · g` is a
subgroup of `G`. -/
theorem IsSubgroupOn.conj_isSubgroupOn (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) {g : S} (hg : g ∈ G) :
    IsSubgroupOn G mul e inv (rightCoset mul (leftCoset mul (inv g) H) g) := by
  have hig : inv g ∈ G := u.inv_mem hg
  have hsubL : leftCoset mul (inv g) H ⊆ G := leftCoset_subset u hH.subset hig
  have hsubK : rightCoset mul (leftCoset mul (inv g) H) g ⊆ G := rightCoset_subset u hsubL hg
  have honeK : e ∈ rightCoset mul (leftCoset mul (inv g) H) g :=
    ⟨inv g, ⟨e, hH.one_mem, (u.mul_one_on hig).symm⟩, (u.inv_mul_on hg).symm⟩
  have hinvK :
      setInv inv (rightCoset mul (leftCoset mul (inv g) H) g) =
        rightCoset mul (leftCoset mul (inv g) H) g := by
    rw [Papers.arxiv_2102_09125.setInv_rightCoset u hsubL hg, hH.setInv_leftCoset u hig,
      u.inv_inv_on hg, ← leftCoset_rightCoset_assoc u hH.subset hig hg]
  have hmulK :
      setMul₁ mul (rightCoset mul (leftCoset mul (inv g) H) g)
        (rightCoset mul (leftCoset mul (inv g) H) g) =
        rightCoset mul (leftCoset mul (inv g) H) g := by
    have hcancel :
        leftCoset mul g (rightCoset mul (leftCoset mul (inv g) H) g) = rightCoset mul H g := by
      rw [← leftCoset_rightCoset_assoc u hsubL hg hg,
        ← leftCoset_leftCoset_assoc u hH.subset hg hig, u.mul_inv_on hg, one_leftCoset u hH.subset]
    rw [rightCoset_setMul₁_assoc u hsubL hsubK hg, hcancel,
      leftCoset_setMul₁_assoc u hH.subset (rightCoset_subset u hH.subset hg) hig,
      ← setMul₁_rightCoset_assoc u hH.subset hH.subset hg, hH.setMul₁_self u,
      ← leftCoset_rightCoset_assoc u hH.subset hig hg]
  refine IsSubgroupOn.of_axioms hsubK honeK (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_)
  · rw [← hinvK]
    exact inv_mem_setInv hx
  · rw [← hmulK]
    exact mul_mem_setMul₁ hx hy

/-- For a subgroup `H` of a subset group `G` and `g ∈ G`, `leftCoset mul g H = H` if and only if
`g ∈ H`. -/
theorem IsSubgroupOn.leftCoset_eq_self_iff (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) {g : S} (hg : g ∈ G) :
    leftCoset mul g H = H ↔ g ∈ H := by
  calc
    leftCoset mul g H = H ↔ leftCoset mul g H = leftCoset mul e H := by
      rw [one_leftCoset u hH.subset]
    _ ↔ cosetRel mul inv H g e := hH.leftCoset_eq_iff_cosetRel u hg u.one_mem
    _ ↔ g ∈ H := by
      rw [cosetRel_apply, u.mul_one_on (u.inv_mem hg)]
      exact ⟨fun h ↦ u.inv_inv_on hg ▸ hH.inv_mem h, hH.inv_mem⟩

/-- For a subgroup `H` of a subset group `G` and `g ∈ G`, `rightCoset mul H g = H` if and only if
`g ∈ H`. -/
theorem IsSubgroupOn.rightCoset_eq_self_iff (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) {g : S} (hg : g ∈ G) :
    rightCoset mul H g = H ↔ g ∈ H := by
  constructor
  · intro h
    have hmem : mul e g ∈ rightCoset mul H g := mul_mem_rightCoset hH.one_mem
    rw [u.one_mul_on hg, h] at hmem
    exact hmem
  · intro hgH
    have heq := (hH.leftCoset_eq_self_iff u (u.inv_mem hg)).mpr (hH.inv_mem hgH)
    have hinv := congrArg (setInv inv) heq
    rw [hH.setInv_leftCoset u (u.inv_mem hg), u.inv_inv_on hg, hH.setInv_eq_self u] at hinv
    exact hinv

/-- For subgroups `B` and `C` of a subset group `G`, the set product `setMul₁ mul B C` is a
subgroup of `G` if and only if `B` and `C` commute as sets (`setMul₁ mul B C = setMul₁ mul C B`). -/
theorem IsSubgroupOn.isSubgroupOn_setMul₁_iff_comm (u : IsSubsetGroup G mul e inv)
    (hB : IsSubgroupOn G mul e inv B) (hC : IsSubgroupOn G mul e inv C) :
    IsSubgroupOn G mul e inv (setMul₁ mul B C) ↔ setMul₁ mul B C = setMul₁ mul C B := by
  constructor
  · intro hBC
    exact (hBC.setInv_eq_self u).symm.trans (hB.setInv_setMul₁ u hC)
  · intro hcomm
    have hsub : setMul₁ mul B C ⊆ G := setMul₁_subset u hB.subset hC.subset
    have hone : e ∈ setMul₁ mul B C := by
      have hee : mul e e ∈ setMul₁ mul B C := mul_mem_setMul₁ hB.one_mem hC.one_mem
      rwa [u.mul_one_on u.one_mem] at hee
    have hinv : setInv inv (setMul₁ mul B C) = setMul₁ mul B C :=
      (hB.setInv_setMul₁ u hC).trans hcomm.symm
    have hmul : setMul₁ mul (setMul₁ mul B C) (setMul₁ mul B C) = setMul₁ mul B C := by
      calc
        setMul₁ mul (setMul₁ mul B C) (setMul₁ mul B C)
            = setMul₁ mul B (setMul₁ mul C (setMul₁ mul B C)) :=
              setMul₁_assoc u hB.subset hC.subset hsub
        _ = setMul₁ mul B (setMul₁ mul (setMul₁ mul C B) C) := by
              rw [← setMul₁_assoc u hC.subset hB.subset hC.subset]
        _ = setMul₁ mul B (setMul₁ mul (setMul₁ mul B C) C) := by rw [← hcomm]
        _ = setMul₁ mul B (setMul₁ mul B (setMul₁ mul C C)) := by
              rw [setMul₁_assoc u hB.subset hC.subset hC.subset]
        _ = setMul₁ mul B (setMul₁ mul B C) := by rw [hC.setMul₁_self u]
        _ = setMul₁ mul (setMul₁ mul B B) C := (setMul₁_assoc u hB.subset hB.subset hC.subset).symm
        _ = setMul₁ mul B C := by rw [hB.setMul₁_self u]
    refine IsSubgroupOn.of_axioms hsub hone (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_)
    · rw [← hinv]
      exact inv_mem_setInv hx
    · rw [← hmul]
      exact mul_mem_setMul₁ hx hy

end SubgroupCosets

/-! ### Non-vacuity witnesses -/

/-- Point stabilizer `{f ∈ permSet M | f a = a}` of an element `a : M` inside `permSet M`. -/
def permStabilizer {M : Type*} (a : M) : Set (M → M) :=
  {f ∈ permSet M | f a = a}

lemma permStabilizer_def {M : Type*} (a : M) :
    permStabilizer a = {f ∈ permSet M | f a = a} := rfl

@[simp, grind =]
lemma mem_permStabilizer_iff {M : Type*} {a : M} {f : M → M} :
    f ∈ permStabilizer a ↔ f ∈ permSet M ∧ f a = a := Iff.rfl

/-- For any type `M` and `a : M`, `permStabilizer a` is a subgroup of `permSet M`. -/
theorem isSubgroupOn_permStabilizer (M : Type*) (a : M) :
    IsSubgroupOn (permSet M) (fun f g : M → M ↦ f ∘ g) id (permTotalInv M)
      (permStabilizer a) := by
  have u := isSubsetGroup_permSet M
  refine IsSubgroupOn.of_axioms (fun _ hf ↦ hf.1) ⟨u.one_mem, rfl⟩ ?_ ?_
  · rintro f ⟨hf, hfa⟩
    refine ⟨u.inv_mem hf, ?_⟩
    calc
      permTotalInv M f a = permTotalInv M f (f a) := by rw [hfa]
      _ = (permTotalInv M f ∘ f) a := rfl
      _ = a := congrFun (permTotalInv_comp_self hf) a
  · rintro f ⟨hf, hfa⟩ g ⟨hg, hga⟩
    exact ⟨u.mul_mem hf hg, by simp [Function.comp_apply, hga, hfa]⟩

/-- Non-vacuity witness for Section 4 on `permSet (Fin 3)` (symmetric group of order `6`):
1. The point stabilizers `stab₀ = permStabilizer (0 : Fin 3)` (order `2`) and
   `stab₁ = permStabilizer (1 : Fin 3)` (order `2`), as well as the cyclic subgroup `A₃` (order
   `3`) generated via `Subgroup.zpowers` and `subgroupOrderIsoIsSubgroupOn` by the 3-cycle
   `x ↦ x + 1`, are proper nontrivial subgroups of `permSet (Fin 3)`.
2. `stab₀` and `A₃` are permutable: their set product `setMul₁ mul stab₀ A₃` equals the entire
   group `permSet (Fin 3)`, is a subgroup of `permSet (Fin 3)`, and equals `setMul₁ mul A₃ stab₀`.
3. `stab₀` and `stab₁` are not permutable: `setMul₁ mul stab₀ stab₁ ≠ setMul₁ mul stab₁ stab₀`,
   and `setMul₁ mul stab₀ stab₁` is not a subgroup of `permSet (Fin 3)`, witnessing the sharpness
   of `IsSubgroupOn.isSubgroupOn_setMul₁_iff_comm`. -/
theorem section4_nonvacuity_witness :
    let G := permSet (Fin 3)
    let mul : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → (Fin 3 → Fin 3) := fun f g ↦ f ∘ g
    let inv := permTotalInv (Fin 3)
    let u := isSubsetGroup_permSet (Fin 3)
    let _ : Group ↥G := u.toGroup
    let c₃ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
    let γ : ↥G := ⟨⇑c₃, mem_permSet_iff.mpr c₃.bijective⟩
    let stab₀ := permStabilizer (0 : Fin 3)
    let stab₁ := permStabilizer (1 : Fin 3)
    let A₃ := (u.subgroupOrderIsoIsSubgroupOn (Subgroup.zpowers γ)).1
    IsSubgroupOn G mul id inv stab₀ ∧
      IsSubgroupOn G mul id inv stab₁ ∧
      IsSubgroupOn G mul id inv A₃ ∧
      stab₀ ≠ {id} ∧ stab₀ ≠ G ∧
      A₃ ≠ {id} ∧ A₃ ≠ G ∧
      setMul₁ mul stab₀ A₃ = G ∧
      IsSubgroupOn G mul id inv (setMul₁ mul stab₀ A₃) ∧
      setMul₁ mul stab₀ A₃ = setMul₁ mul A₃ stab₀ ∧
      setMul₁ mul stab₀ stab₁ ≠ setMul₁ mul stab₁ stab₀ ∧
      ¬ IsSubgroupOn G mul id inv (setMul₁ mul stab₀ stab₁) := by
  intro G mul inv u _ c₃ γ stab₀ stab₁ A₃
  let _ : Group ↥G := u.toGroup
  have hstab₀ : IsSubgroupOn G mul id inv stab₀ := isSubgroupOn_permStabilizer (Fin 3) 0
  have hstab₁ : IsSubgroupOn G mul id inv stab₁ := isSubgroupOn_permStabilizer (Fin 3) 1
  have hA₃ : IsSubgroupOn G mul id inv A₃ :=
    (u.subgroupOrderIsoIsSubgroupOn (Subgroup.zpowers γ)).2
  have hc₃_mem : (⇑c₃ : Fin 3 → Fin 3) ∈ A₃ := ⟨γ, Subgroup.mem_zpowers γ, rfl⟩
  have hc₃_sq_mem : mul (⇑c₃) (⇑c₃) ∈ A₃ := hA₃.mul_mem hc₃_mem hc₃_mem
  let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  have hσ₀_mem : (⇑σ₀ : Fin 3 → Fin 3) ∈ stab₀ :=
    ⟨mem_permSet_iff.mpr σ₀.bijective, by decide⟩
  have hσ₁_mem : (⇑σ₁ : Fin 3 → Fin 3) ∈ stab₁ :=
    ⟨mem_permSet_iff.mpr σ₁.bijective, by decide⟩
  have hstab₀_ne_one : stab₀ ≠ {id} := by
    intro h
    have hmem : (⇑σ₀ : Fin 3 → Fin 3) ∈ ({id} : Set (Fin 3 → Fin 3)) := h ▸ hσ₀_mem
    have h1 : σ₀ 1 = (id : Fin 3 → Fin 3) 1 := congrFun (Set.mem_singleton_iff.mp hmem) 1
    exact absurd h1 (by decide)
  have hstab₀_ne_G : stab₀ ≠ G := by
    intro h
    have hτG : (⇑τ : Fin 3 → Fin 3) ∈ G := mem_permSet_iff.mpr τ.bijective
    have hτ0 : (⇑τ : Fin 3 → Fin 3) ∈ stab₀ := h.symm ▸ hτG
    exact absurd hτ0.2 (by decide)
  have hA₃_ne_one : A₃ ≠ {id} := by
    intro h
    have hmem : (⇑c₃ : Fin 3 → Fin 3) ∈ ({id} : Set (Fin 3 → Fin 3)) := h ▸ hc₃_mem
    have h0 : c₃ 0 = (id : Fin 3 → Fin 3) 0 := congrFun (Set.mem_singleton_iff.mp hmem) 0
    exact absurd h0 (by decide)
  have hA₃_ne_G : A₃ ≠ G := by
    intro h
    let S_shift : Set (Fin 3 → Fin 3) := {f ∈ G | ∀ x : Fin 3, f (x + 1) = f x + 1}
    have hshift : IsSubgroupOn G mul id inv S_shift := by
      refine IsSubgroupOn.of_axioms (fun _ hf ↦ hf.1) ⟨u.one_mem, fun _ ↦ rfl⟩ ?_ ?_
      · rintro f ⟨hf, hfs⟩
        refine ⟨u.inv_mem hf, fun x ↦ ?_⟩
        have hfx : f (inv f x + 1) = x + 1 := by
          rw [hfs (inv f x)]
          exact congrArg (· + 1) (congrFun (self_comp_permTotalInv hf) x)
        calc
          inv f (x + 1) = inv f (f (inv f x + 1)) := by rw [hfx]
          _ = inv f x + 1 := congrFun (permTotalInv_comp_self hf) (inv f x + 1)
      · rintro f ⟨hf, hfs⟩ g ⟨hg, hgs⟩
        exact ⟨u.mul_mem hf hg, fun x ↦ by simp [mul, Function.comp_apply, hgs x, hfs (g x)]⟩
    have hγ_shift : γ ∈ hshift.toSubgroup u := by
      refine (hshift.mem_toSubgroup_iff u γ).mpr ⟨γ.2, fun x ↦ ?_⟩
      fin_cases x <;> decide
    have hle : Subgroup.zpowers γ ≤ hshift.toSubgroup u := Subgroup.zpowers_le.mpr hγ_shift
    have hA₃_sub : A₃ ⊆ S_shift := by
      rintro _ ⟨a, ha, rfl⟩
      exact (hshift.mem_toSubgroup_iff u a).mp (hle ha)
    have hτG : (⇑τ : Fin 3 → Fin 3) ∈ G := mem_permSet_iff.mpr τ.bijective
    have hτ_shift : (⇑τ : Fin 3 → Fin 3) ∈ S_shift := hA₃_sub (h.symm ▸ hτG)
    have h0 := hτ_shift.2 0
    exact absurd h0 (by decide)
  have hprod_eq : setMul₁ mul stab₀ A₃ = G := by
    apply Set.Subset.antisymm (setMul₁_subset u hstab₀.subset hA₃.subset)
    intro f hf
    rw [mem_setMul₁_iff_exists]
    have hfk : f (inv f 0) = 0 := congrFun (self_comp_permTotalInv hf) 0
    have hex : ∃ b ∈ A₃, b (inv f 0) = 0 := by
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) (inv f 0) with hk | hk | hk <;>
        rw [hk]
      · exact ⟨id, hA₃.one_mem, rfl⟩
      · exact ⟨mul (⇑c₃) (⇑c₃), hc₃_sq_mem, by decide⟩
      · exact ⟨⇑c₃, hc₃_mem, by decide⟩
    obtain ⟨b, hbA, hbk⟩ := hex
    have hbG : b ∈ G := hA₃.subset hbA
    have hib0 : inv b 0 = inv f 0 := by
      calc
        inv b 0 = inv b (b (inv f 0)) := by rw [hbk]
        _ = inv f 0 := congrFun (permTotalInv_comp_self hbG) (inv f 0)
    have hinvb : mul (inv b) b = id := u.inv_mul_on hbG
    refine ⟨mul f (inv b), ⟨u.mul_mem hf (u.inv_mem hbG), ?_⟩, b, hbA, ?_⟩
    · change f (inv b 0) = 0
      rw [hib0, hfk]
    · calc
        f = mul f id := (u.mul_one_on hf).symm
        _ = mul f (mul (inv b) b) := by rw [hinvb]
        _ = mul (mul f (inv b)) b := (u.mul_assoc_on hf (u.inv_mem hbG) hbG).symm
  have hprod_sub : IsSubgroupOn G mul id inv (setMul₁ mul stab₀ A₃) := by
    rw [hprod_eq]
    exact isSubgroupOn_self u
  have hprod_comm : setMul₁ mul stab₀ A₃ = setMul₁ mul A₃ stab₀ :=
    (hstab₀.isSubgroupOn_setMul₁_iff_comm u hA₃).mp hprod_sub
  have hnot_comm : setMul₁ mul stab₀ stab₁ ≠ setMul₁ mul stab₁ stab₀ := by
    intro hcomm
    have hmem : mul (⇑σ₀) (⇑σ₁) ∈ setMul₁ mul stab₀ stab₁ :=
      mul_mem_setMul₁ hσ₀_mem hσ₁_mem
    rw [hcomm, mem_setMul₁_iff_exists] at hmem
    obtain ⟨g₁, ⟨hg₁G, hg₁1⟩, g₀, ⟨_, hg₀0⟩, heq⟩ := hmem
    have hval0 : (mul (⇑σ₀) (⇑σ₁)) 0 = (mul g₁ g₀) 0 := congrFun heq 0
    have hlhs : (mul (⇑σ₀) (⇑σ₁)) 0 = (1 : Fin 3) := by decide
    have hrhs : (mul g₁ g₀) 0 = g₁ 0 := by simp [mul, Function.comp_apply, hg₀0]
    have hg₁0 : g₁ 0 = 1 := by rw [← hrhs, ← hval0, hlhs]
    have h01 : (0 : Fin 3) = (1 : Fin 3) :=
      (mem_permSet_iff.mp hg₁G).1 (hg₁0.trans hg₁1.symm)
    exact absurd h01 (by decide)
  have hnot_sub : ¬ IsSubgroupOn G mul id inv (setMul₁ mul stab₀ stab₁) := by
    intro hsub
    exact hnot_comm ((hstab₀.isSubgroupOn_setMul₁_iff_comm u hstab₁).mp hsub)
  exact ⟨hstab₀, hstab₁, hA₃, hstab₀_ne_one, hstab₀_ne_G, hA₃_ne_one, hA₃_ne_G,
    hprod_eq, hprod_sub, hprod_comm, hnot_comm, hnot_sub⟩

end Papers.arxiv_2102_09125
