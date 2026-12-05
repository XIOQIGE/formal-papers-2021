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

public import Mathlib.Data.ZMod.QuotientGroup
public import Papers.arxiv_2102_09125.Subgroups

/-!
# Normal Subgroups and Quotient Groups (`arXiv:2102.09125`)

Lean 4 (`v4.36.0-rc2`, `module` system, standard axioms only) formalization of Section 5
("Normal Subgroups and Quotient Groups") and its Appendix proofs from Farida Kachapova,
*Formalizing Groups in Type Theory* (`arXiv:2102.09125`, 2021).

This module develops conjugation equivalence relations on elements, subsets, and subgroups;
normal subgroups (`IsNormalSubgroupOn`); trivial, abelian, and conjugate-intersection normal
subgroups; the five-way characterization of normality (`isNormalSubgroupOn_tfae`); normal coset
inversion and multiplication laws; products of subgroups with normal subgroups; quotient groups
(`quotientGroupSet`) and the integer residue group `zmodSet m`; and the Correspondence Theorem
(`correspondence_forward`, `correspondence_backward`, `correspondenceOrderIso`), together with
canonical bridges to Mathlib's `Subgroup.Normal`, `QuotientGroup`, `ZMod`, and
`QuotientGroup.comapMk'OrderIso`.

## Main declarations (`namespace Papers.arxiv_2102_09125`)

* Conjugacy relations: `Papers.arxiv_2102_09125.conjElemRel`,
  `Papers.arxiv_2102_09125.conjSetRel`, `Papers.arxiv_2102_09125.subsSet`,
`Papers.arxiv_2102_09125.subgSet`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.equivRelOn_conjElemRel`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.equivRelOn_conjSetRel_subsets`,
  `Papers.arxiv_2102_09125.IsSubsetGroup.equivRelOn_conjSetRel_subgroups`.
* Normal subgroups and Mathlib bridges: `Papers.arxiv_2102_09125.IsNormalSubgroupOn`,
`Papers.arxiv_2102_09125.IsNormalSubgroupOn.toIsSubgroupOn`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.conj_mem`,
`Papers.arxiv_2102_09125.IsNormalSubgroupOn.normal_toSubgroup`,
  `Papers.arxiv_2102_09125.isNormalSubgroupOn_iff_normal`.
* Examples and constructions: `Papers.arxiv_2102_09125.isNormalSubgroupOn_self`,
  `Papers.arxiv_2102_09125.isNormalSubgroupOn_singleton_one`,
  `Papers.arxiv_2102_09125.IsSubsetAbelianGroup.isNormalSubgroupOn`,
  `Papers.arxiv_2102_09125.isNormalSubgroupOn_sInter_conjugates`.
* Normality criteria and coset/product laws:
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.conj_inv_eq_self`,
  `Papers.arxiv_2102_09125.conj_eq_self_of_conj_inv_eq_self`,
  `Papers.arxiv_2102_09125.leftCoset_eq_rightCoset_of_conj_eq_self`,
  `Papers.arxiv_2102_09125.conj_inv_subset_of_leftCoset_eq_rightCoset`,
`Papers.arxiv_2102_09125.isNormalSubgroupOn_of_conj_inv_subset`,
  `Papers.arxiv_2102_09125.isNormalSubgroupOn_tfae`,
  `Papers.arxiv_2102_09125.isNormalSubgroupOn_iff_leftCoset_eq_rightCoset`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.setInv_leftCoset`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.setMul₁_leftCoset`,
  `Papers.arxiv_2102_09125.IsSubgroupOn.inter_normal_left`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.setMul₁_comm_subgroup`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.isSubgroupOn_setMul₁_left`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.isNormalSubgroupOn_setMul₁`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.commute_of_inter_eq_singleton`.
* Quotient groups and `ℤ_m`: `Papers.arxiv_2102_09125.quotientGroupSet`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.isSubsetGroup_quotientGroupSet`,
`Papers.arxiv_2102_09125.IsNormalSubgroupOn.quotientGroupSetMulEquiv`,
  `Papers.arxiv_2102_09125.zmodSet`,
`Papers.arxiv_2102_09125.isNormalSubgroupOn_mZSet`,
  `Papers.arxiv_2102_09125.isSubsetGroup_zmodSet`,
  `Papers.arxiv_2102_09125.zmodSetMulEquivZMod`.
* Correspondence theorem: `Papers.arxiv_2102_09125.IsNormalSubgroupOn.correspondence_forward`,
`Papers.arxiv_2102_09125.correspondencePreimage`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.correspondence_backward`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.exists_correspondence_backward`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.correspondenceOrderIso`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.correspondenceOrderIso_symm_eq_comapMk`,
  `Papers.arxiv_2102_09125.IsNormalSubgroupOn.correspondenceOrderIso_apply_eq_comapMk_symm`.
* Non-vacuity witness: `Papers.arxiv_2102_09125.section5_nonvacuity_witness`.

## Source correspondence

From `Groups.tex` (Section 5, lines 1824–2340, and Appendix,
lines 5548–7793):

* `` & ``: `conjElemRel`, `conjSetRel`, `subsSet`,
  `subgSet`, `IsSubsetGroup.equivRelOn_conjElemRel` (part 1),
  `IsSubsetGroup.equivRelOn_conjSetRel_subsets` (part 2),
  `IsSubsetGroup.equivRelOn_conjSetRel_subgroups` (part 3).
* ``: `IsNormalSubgroupOn`, `isNormalSubgroupOn_def`, `isNormalSubgroupOn_iff`,
  `IsNormalSubgroupOn.toIsSubgroupOn`, `IsNormalSubgroupOn.conj_mem`, plus Mathlib bridges
  `IsNormalSubgroupOn.normal_toSubgroup` and `isNormalSubgroupOn_iff_normal`.
* ``: `isNormalSubgroupOn_self` (part 1),
  `isNormalSubgroupOn_singleton_one` (part 2).
* ``: `IsSubsetAbelianGroup.isNormalSubgroupOn`.
* ``: `isNormalSubgroupOn_sInter_conjugates`.
* ``: `IsNormalSubgroupOn.conj_inv_eq_self` (1→2),
  `conj_eq_self_of_conj_inv_eq_self` (2→3, generalized by omitting the unused `IsSubgroupOn`
  hypothesis), `leftCoset_eq_rightCoset_of_conj_eq_self` (3→4, generalized to `H ⊆ G`),
  `conj_inv_subset_of_leftCoset_eq_rightCoset` (4→5, generalized to `H ⊆ G`),
  `isNormalSubgroupOn_of_conj_inv_subset` (5→1, generalized by omitting unused `IsSubsetGroup`),
  and `isNormalSubgroupOn_tfae`.
* ``: `isNormalSubgroupOn_iff_leftCoset_eq_rightCoset`.
* ``: `IsNormalSubgroupOn.setInv_leftCoset` (part 1),
  `IsNormalSubgroupOn.setMul₁_leftCoset` (part 2).
* ``: `IsSubgroupOn.inter_normal_left` (part 1, strictly
  generalized by omitting the unused `u : IsSubsetGroup G mul e inv` hypothesis),
  `IsNormalSubgroupOn.setMul₁_comm_subgroup` (part 2),
  `IsNormalSubgroupOn.isSubgroupOn_setMul₁_left` (part 3).
* ``: `IsNormalSubgroupOn.isNormalSubgroupOn_setMul₁` (part 1),
  `IsNormalSubgroupOn.commute_of_inter_eq_singleton` (part 2).
* `` & ``: `quotientGroupSet`,
  `IsNormalSubgroupOn.isSubsetGroup_quotientGroupSet`, plus Mathlib bridge
  `IsNormalSubgroupOn.quotientGroupSetMulEquiv`.
* Example (`ℤ_m`, lines 2281–2287): `zmodSet`, `isNormalSubgroupOn_mZSet`,
  `isSubsetGroup_zmodSet`, and `zmodSetMulEquivZMod` (proved for all `m : ℤ`, strictly
  generalizing `0 < m`).
* ``: `IsNormalSubgroupOn.correspondence_forward` (part 1),
  `correspondencePreimage`, `IsNormalSubgroupOn.correspondence_backward` and
  `IsNormalSubgroupOn.exists_correspondence_backward` (part 2), plus Mathlib bridges
  `IsNormalSubgroupOn.correspondenceOrderIso`,
  `IsNormalSubgroupOn.correspondenceOrderIso_symm_eq_comapMk`, and
  `IsNormalSubgroupOn.correspondenceOrderIso_apply_eq_comapMk_symm` (explicit compatibility with
  `QuotientGroup.comapMk'OrderIso`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_09125

/-! ### Conjugacy relations and equivalence relations -/

/-- Element conjugacy relation on `S` relative to `G`: `conjElemRel mul inv G x y` holds when
there exists `g ∈ G` with `y = mul (mul (inv g) x) g`. -/
def conjElemRel {S : Type*} (mul : S → S → S) (inv : S → S) (G : Set S) : S → S → Prop :=
  fun x y ↦ ∃ g ∈ G, y = mul (mul (inv g) x) g

lemma conjElemRel_def {S : Type*} (mul : S → S → S) (inv : S → S) (G : Set S) :
    conjElemRel mul inv G = fun x y ↦ ∃ g ∈ G, y = mul (mul (inv g) x) g := rfl

@[simp, grind =]
lemma conjElemRel_apply {S : Type*} (mul : S → S → S) (inv : S → S) (G : Set S) (x y : S) :
    conjElemRel mul inv G x y ↔ ∃ g ∈ G, y = mul (mul (inv g) x) g := Iff.rfl

/-- Set conjugacy relation on `Set S` relative to `G`: `conjSetRel mul inv G B C` holds when
there exists `g ∈ G` with `C = rightCoset mul (leftCoset mul (inv g) B) g`. -/
def conjSetRel {S : Type*} (mul : S → S → S) (inv : S → S) (G : Set S) :
    Set S → Set S → Prop :=
  fun B C ↦ ∃ g ∈ G, C = rightCoset mul (leftCoset mul (inv g) B) g

lemma conjSetRel_def {S : Type*} (mul : S → S → S) (inv : S → S) (G : Set S) :
    conjSetRel mul inv G = fun B C ↦ ∃ g ∈ G, C = rightCoset mul (leftCoset mul (inv g) B) g :=
  rfl

@[simp, grind =]
lemma conjSetRel_apply {S : Type*} (mul : S → S → S) (inv : S → S) (G : Set S) (B C : Set S) :
    conjSetRel mul inv G B C ↔ ∃ g ∈ G, C = rightCoset mul (leftCoset mul (inv g) B) g :=
  Iff.rfl

/-- Set of all subsets `B ⊆ G`. -/
def subsSet {S : Type*} (G : Set S) : Set (Set S) :=
  {B | B ⊆ G}

lemma subsSet_def {S : Type*} (G : Set S) :
    subsSet G = {B | B ⊆ G} := rfl

@[simp, grind =]
lemma mem_subsSet_iff {S : Type*} {G B : Set S} :
    B ∈ subsSet G ↔ B ⊆ G := Iff.rfl

/-- Set of all subgroups `B` of `G` with respect to `(mul, e, inv)`. -/
def subgSet {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S) : Set (Set S) :=
  {B | IsSubgroupOn G mul e inv B}

lemma subgSet_def {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S) :
    subgSet G mul e inv = {B | IsSubgroupOn G mul e inv B} := rfl

@[simp, grind =]
lemma mem_subgSet_iff {S : Type*} {G B : Set S} {mul : S → S → S} {e : S} {inv : S → S} :
    B ∈ subgSet G mul e inv ↔ IsSubgroupOn G mul e inv B := Iff.rfl

section Conjugacy

variable {S : Type*} {G : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- Element conjugacy `conjElemRel mul inv G` is an equivalence relation on `G`. -/
theorem IsSubsetGroup.equivRelOn_conjElemRel (u : IsSubsetGroup G mul e inv) :
    EquivRelOn G (conjElemRel mul inv G) := by
  rw [equivRelOn_iff, reflOn_iff, symmOn_iff, transOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨e, u.one_mem, ?_⟩
    rw [u.inv_one_on, u.one_mul_on hx, u.mul_one_on hx]
  · rintro x hx y - ⟨g, hg, rfl⟩
    refine ⟨inv g, u.inv_mem hg, ?_⟩
    have hig : inv g ∈ G := u.inv_mem hg
    have hxg : mul x g ∈ G := u.mul_mem hx hg
    rw [u.inv_inv_on hg]
    calc
      x = mul e x := (u.one_mul_on hx).symm
      _ = mul (mul g (inv g)) x := by rw [u.mul_inv_on hg]
      _ = mul g (mul (inv g) x) := u.mul_assoc_on hg hig hx
      _ = mul g (mul (mul (inv g) x) e) := by rw [u.mul_one_on (u.mul_mem hig hx)]
      _ = mul g (mul (mul (inv g) x) (mul g (inv g))) := by rw [u.mul_inv_on hg]
      _ = mul g (mul (mul (mul (inv g) x) g) (inv g)) := by
        rw [← u.mul_assoc_on (u.mul_mem hig hx) hg hig]
      _ = mul (mul g (mul (mul (inv g) x) g)) (inv g) :=
        (u.mul_assoc_on hg (u.mul_mem (u.mul_mem hig hx) hg) hig).symm
  · rintro x hx y - z - ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    refine ⟨mul g h, u.mul_mem hg hh, ?_⟩
    have hig : inv g ∈ G := u.inv_mem hg
    have hih : inv h ∈ G := u.inv_mem hh
    rw [u.mul_inv_rev_on hg hh]
    calc
      mul (mul (inv h) (mul (mul (inv g) x) g)) h
          = mul (mul (inv h) (mul (inv g) (mul x g))) h := by
            rw [u.mul_assoc_on hig hx hg]
      _ = mul (mul (mul (inv h) (inv g)) (mul x g)) h := by
        rw [← u.mul_assoc_on hih hig (u.mul_mem hx hg)]
      _ = mul (mul (mul (inv h) (inv g)) x) (mul g h) := by
        rw [← u.mul_assoc_on (u.mul_mem hih hig) hx hg,
          u.mul_assoc_on (u.mul_mem (u.mul_mem hih hig) hx) hg hh]

/-- Set conjugacy `conjSetRel mul inv G` is an equivalence relation on `subsSet G`. -/
theorem IsSubsetGroup.equivRelOn_conjSetRel_subsets (u : IsSubsetGroup G mul e inv) :
    EquivRelOn (subsSet G) (conjSetRel mul inv G) := by
  rw [equivRelOn_iff, reflOn_iff, symmOn_iff, transOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rw [mem_subsSet_iff] at hB
    refine ⟨e, u.one_mem, ?_⟩
    rw [u.inv_one_on, one_leftCoset u hB, rightCoset_one u hB]
  · rintro B hB C - ⟨g, hg, rfl⟩
    rw [mem_subsSet_iff] at hB
    have hig : inv g ∈ G := u.inv_mem hg
    refine ⟨inv g, hig, ?_⟩
    rw [u.inv_inv_on hg]
    have hBg : rightCoset mul B g ⊆ G := rightCoset_subset u hB hg
    calc
      B = rightCoset mul B e := (rightCoset_one u hB).symm
      _ = rightCoset mul B (mul g (inv g)) := by rw [u.mul_inv_on hg]
      _ = rightCoset mul (rightCoset mul B g) (inv g) :=
        (rightCoset_rightCoset_assoc u hB hg hig).symm
      _ = rightCoset mul (leftCoset mul e (rightCoset mul B g)) (inv g) := by
        rw [one_leftCoset u hBg]
      _ = rightCoset mul (leftCoset mul (mul g (inv g)) (rightCoset mul B g)) (inv g) := by
        rw [u.mul_inv_on hg]
      _ = rightCoset mul
            (leftCoset mul g (leftCoset mul (inv g) (rightCoset mul B g))) (inv g) := by
        rw [leftCoset_leftCoset_assoc u hBg hg hig]
      _ = rightCoset mul
            (leftCoset mul g (rightCoset mul (leftCoset mul (inv g) B) g)) (inv g) := by
        rw [← leftCoset_rightCoset_assoc u hB hig hg]
  · rintro B hB C - D - ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    rw [mem_subsSet_iff] at hB
    have hig : inv g ∈ G := u.inv_mem hg
    have hih : inv h ∈ G := u.inv_mem hh
    have hiB : leftCoset mul (inv g) B ⊆ G := leftCoset_subset u hB hig
    have hgh : mul g h ∈ G := u.mul_mem hg hh
    have hi_gh : leftCoset mul (inv (mul g h)) B ⊆ G :=
      leftCoset_subset u hB (u.inv_mem hgh)
    refine ⟨mul g h, hgh, ?_⟩
    calc
      rightCoset mul (leftCoset mul (inv h) (rightCoset mul (leftCoset mul (inv g) B) g)) h
          = rightCoset mul
              (rightCoset mul (leftCoset mul (inv h) (leftCoset mul (inv g) B)) g) h := by
            rw [leftCoset_rightCoset_assoc u hiB hih hg]
      _ = rightCoset mul (rightCoset mul (leftCoset mul (mul (inv h) (inv g)) B) g) h := by
        rw [leftCoset_leftCoset_assoc u hB hih hig]
      _ = rightCoset mul (rightCoset mul (leftCoset mul (inv (mul g h)) B) g) h := by
        rw [u.mul_inv_rev_on hg hh]
      _ = rightCoset mul (leftCoset mul (inv (mul g h)) B) (mul g h) :=
        rightCoset_rightCoset_assoc u hi_gh hg hh

/-- Set conjugacy `conjSetRel mul inv G` is an equivalence relation on `subgSet G mul e inv`. -/
theorem IsSubsetGroup.equivRelOn_conjSetRel_subgroups (u : IsSubsetGroup G mul e inv) :
    EquivRelOn (subgSet G mul e inv) (conjSetRel mul inv G) := by
  have heqv := u.equivRelOn_conjSetRel_subsets
  rw [equivRelOn_iff, reflOn_iff, symmOn_iff, transOn_iff]
  refine ⟨fun B hB ↦ heqv.refl hB.subset,
    fun B hB C hC hBC ↦ heqv.symm hB.subset hC.subset hBC,
    fun B hB C hC D hD hBC hCD ↦ heqv.trans hB.subset hC.subset hD.subset hBC hCD⟩

end Conjugacy

/-! ### Normal subgroups -/

/-- `IsNormalSubgroupOn G mul e inv H` asserts that `H` is a subgroup of `G` closed under
conjugation `mul (mul (inv g) h) g ∈ H` for all `g ∈ G` and `h ∈ H`. -/
def IsNormalSubgroupOn {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S)
    (H : Set S) : Prop :=
  IsSubgroupOn G mul e inv H ∧ ∀ g ∈ G, ∀ h ∈ H, mul (mul (inv g) h) g ∈ H

lemma isNormalSubgroupOn_def {S : Type*} (G : Set S) (mul : S → S → S) (e : S) (inv : S → S)
    (H : Set S) :
    IsNormalSubgroupOn G mul e inv H =
      (IsSubgroupOn G mul e inv H ∧ ∀ g ∈ G, ∀ h ∈ H, mul (mul (inv g) h) g ∈ H) := rfl

lemma isNormalSubgroupOn_iff {S : Type*} {G : Set S} {mul : S → S → S} {e : S} {inv : S → S}
    {H : Set S} :
    IsNormalSubgroupOn G mul e inv H ↔
      IsSubgroupOn G mul e inv H ∧ ∀ g ∈ G, ∀ h ∈ H, mul (mul (inv g) h) g ∈ H := Iff.rfl

section NormalAPI

variable {S : Type*} {G B C H : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- Underlying `IsSubgroupOn` projection from `Papers.arxiv_2102_09125.IsNormalSubgroupOn`. -/
lemma IsNormalSubgroupOn.toIsSubgroupOn (hH : IsNormalSubgroupOn G mul e inv H) :
    IsSubgroupOn G mul e inv H := hH.1

/-- Conjugation closure projection from `Papers.arxiv_2102_09125.IsNormalSubgroupOn`. -/
lemma IsNormalSubgroupOn.conj_mem (hH : IsNormalSubgroupOn G mul e inv H)
    {g h : S} (hg : g ∈ G) (hh : h ∈ H) : mul (mul (inv g) h) g ∈ H :=
  hH.2 g hg h hh

/-- Mathlib `Subgroup.Normal` instance on `hH.toIsSubgroupOn.toSubgroup u` induced by
`IsNormalSubgroupOn G mul e inv H`. -/
theorem IsNormalSubgroupOn.normal_toSubgroup (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) :
    let _ : Group ↥G := u.toGroup
    (hH.toIsSubgroupOn.toSubgroup u).Normal := by
  let _ : Group ↥G := u.toGroup
  refine ⟨fun n hn g ↦ ?_⟩
  rw [hH.toIsSubgroupOn.mem_toSubgroup_iff u] at hn ⊢
  rw [u.toGroup_coe_mul, u.toGroup_coe_mul, u.toGroup_coe_inv]
  have hconj := hH.conj_mem (u.inv_mem g.2) hn
  rwa [u.inv_inv_on g.2] at hconj

/-- Equivalence between `IsNormalSubgroupOn G mul e inv H` and Mathlib's `Subgroup.Normal` on
`hH.toSubgroup u` for a subgroup `hH : IsSubgroupOn G mul e inv H`. -/
theorem isNormalSubgroupOn_iff_normal (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) :
    let _ : Group ↥G := u.toGroup
    IsNormalSubgroupOn G mul e inv H ↔ (hH.toSubgroup u).Normal := by
  let _ : Group ↥G := u.toGroup
  refine ⟨fun hN ↦ hN.normal_toSubgroup u, fun hN ↦ ⟨hH, fun g hg h hh ↦ ?_⟩⟩
  have hn : (⟨h, hH.subset hh⟩ : ↥G) ∈ hH.toSubgroup u :=
    (hH.mem_toSubgroup_iff u _).mpr hh
  have hconj := hN.conj_mem' ⟨h, hH.subset hh⟩ hn ⟨g, hg⟩
  rw [hH.mem_toSubgroup_iff u, u.toGroup_coe_mul, u.toGroup_coe_mul, u.toGroup_coe_inv] at hconj
  exact hconj

/-- Every subset group `G` is a normal subgroup of itself. -/
theorem isNormalSubgroupOn_self (u : IsSubsetGroup G mul e inv) :
    IsNormalSubgroupOn G mul e inv G :=
  ⟨isSubgroupOn_self u, fun _ hg _ hh ↦ u.mul_mem (u.mul_mem (u.inv_mem hg) hh) hg⟩

/-- The trivial subgroup `{e}` is a normal subgroup of any subset group `G`. -/
theorem isNormalSubgroupOn_singleton_one (u : IsSubsetGroup G mul e inv) :
    IsNormalSubgroupOn G mul e inv {e} := by
  refine ⟨isSubgroupOn_singleton_one u, ?_⟩
  rintro g hg _ rfl
  rw [Set.mem_singleton_iff, u.mul_one_on (u.inv_mem hg), u.inv_mul_on hg]

/-- Every subgroup of an abelian subset group is normal. -/
theorem IsSubsetAbelianGroup.isNormalSubgroupOn (u : IsSubsetAbelianGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) :
    IsNormalSubgroupOn G mul e inv H := by
  refine ⟨hH, fun g hg h hh ↦ ?_⟩
  have hg' := u.toIsSubsetGroup
  have hig : inv g ∈ G := hg'.inv_mem hg
  have hhG : h ∈ G := hH.subset hh
  have heq : mul (mul (inv g) h) g = h := by
    calc
      mul (mul (inv g) h) g = mul (mul h (inv g)) g := by rw [u.mul_comm_on hig hhG]
      _ = mul h (mul (inv g) g) := hg'.mul_assoc_on hhG hig hg
      _ = mul h e := by rw [hg'.inv_mul_on hg]
      _ = h := hg'.mul_one_on hhG
  rwa [heq]

/-- The intersection of all conjugates `rightCoset mul (leftCoset mul (inv x) H) x` (`x ∈ G`) of a
subgroup `H` of `G` is a normal subgroup of `G`. -/
theorem isNormalSubgroupOn_sInter_conjugates (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) :
    IsNormalSubgroupOn G mul e inv
      (⋂₀ {Z : Set S | ∃ x ∈ G, Z = rightCoset mul (leftCoset mul (inv x) H) x}) := by
  let U : Set (Set S) :=
    {Z : Set S | ∃ x ∈ G, Z = rightCoset mul (leftCoset mul (inv x) H) x}
  have hne : U.Nonempty := ⟨rightCoset mul (leftCoset mul (inv e) H) e, e, u.one_mem, rfl⟩
  have hU : ∀ Z ∈ U, IsSubgroupOn G mul e inv Z := by
    rintro Z ⟨x, hx, rfl⟩
    exact hH.conj_isSubgroupOn u hx
  refine ⟨isSubgroupOn_sInter hne hU, fun g hg h hh ↦ Set.mem_sInter.mpr ?_⟩
  rintro Z ⟨x, hx, rfl⟩
  let y : S := mul x (inv g)
  have hig : inv g ∈ G := u.inv_mem hg
  have hyG : y ∈ G := u.mul_mem hx hig
  have hiyG : inv y ∈ G := u.inv_mem hyG
  have hy_mem : h ∈ rightCoset mul (leftCoset mul (inv y) H) y :=
    Set.mem_sInter.mp hh _ ⟨y, hyG, rfl⟩
  have hyg : mul y g = x := by
    calc
      mul (mul x (inv g)) g = mul x (mul (inv g) g) := u.mul_assoc_on hx hig hg
      _ = mul x e := by rw [u.inv_mul_on hg]
      _ = x := u.mul_one_on hx
  have h_inv : mul (inv g) (inv y) = inv x := by
    rw [← u.mul_inv_rev_on hyG hg, hyg]
  have hmem1 : mul (inv g) h ∈ leftCoset mul (inv g) (rightCoset mul (leftCoset mul (inv y) H) y) :=
    mul_mem_leftCoset hy_mem
  have hL_y : leftCoset mul (inv y) H ⊆ G := leftCoset_subset u hH.subset hiyG
  have hL_x : leftCoset mul (inv x) H ⊆ G := leftCoset_subset u hH.subset (u.inv_mem hx)
  have hset1 :
      leftCoset mul (inv g) (rightCoset mul (leftCoset mul (inv y) H) y) =
        rightCoset mul (leftCoset mul (inv x) H) y := by
    rw [← leftCoset_rightCoset_assoc u hL_y hig hyG,
      ← leftCoset_leftCoset_assoc u hH.subset hig hiyG, h_inv]
  rw [hset1] at hmem1
  have hmem2 :
      mul (mul (inv g) h) g ∈ rightCoset mul (rightCoset mul (leftCoset mul (inv x) H) y) g :=
    mul_mem_rightCoset hmem1
  rwa [rightCoset_rightCoset_assoc u hL_x hyG hg, hyg] at hmem2

/-! ### Criteria for normality and coset/product lemmas -/

/-- Forward implication `1 → 2` of the normality criteria: if `H` is normal in `G`, then
`rightCoset mul (leftCoset mul (inv g) H) g = H` for every `g ∈ G`. -/
theorem IsNormalSubgroupOn.conj_inv_eq_self (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) :
    ∀ g ∈ G, rightCoset mul (leftCoset mul (inv g) H) g = H := by
  intro g hg
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact hH.conj_mem hg hh
  · intro h hh
    have hig : inv g ∈ G := u.inv_mem hg
    have hhG : h ∈ G := hH.toIsSubgroupOn.subset hh
    let x : S := mul (mul g h) (inv g)
    have hxH : x ∈ H := by
      have hconj := hH.conj_mem hig hh
      rwa [u.inv_inv_on hg] at hconj
    refine ⟨mul (inv g) x, ⟨x, hxH, rfl⟩, ?_⟩
    exact (calc
      mul (mul (inv g) (mul (mul g h) (inv g))) g
          = mul (mul (mul (inv g) g) (mul h (inv g))) g := by
            rw [u.mul_assoc_on hg hhG hig, ← u.mul_assoc_on hig hg (u.mul_mem hhG hig)]
      _ = mul (mul h (inv g)) g := by
        rw [u.inv_mul_on hg, u.one_mul_on (u.mul_mem hhG hig)]
      _ = mul h (mul (inv g) g) := u.mul_assoc_on hhG hig hg
      _ = h := by rw [u.inv_mul_on hg, u.mul_one_on hhG]).symm

/-- Implication `2 → 3` of the normality criteria (generalized without assuming `IsSubgroupOn`):
if `rightCoset mul (leftCoset mul (inv g) H) g = H` for all `g ∈ G`, then
`rightCoset mul (leftCoset mul g H) (inv g) = H` for all `g ∈ G`. -/
theorem conj_eq_self_of_conj_inv_eq_self (u : IsSubsetGroup G mul e inv)
    (h : ∀ g ∈ G, rightCoset mul (leftCoset mul (inv g) H) g = H) :
    ∀ g ∈ G, rightCoset mul (leftCoset mul g H) (inv g) = H := by
  intro g hg
  have heq := h (inv g) (u.inv_mem hg)
  rwa [u.inv_inv_on hg] at heq

/-- Implication `3 → 4` of the normality criteria (generalized to `H ⊆ G`): if
`rightCoset mul (leftCoset mul g H) (inv g) = H` for all `g ∈ G`, then
`leftCoset mul g H = rightCoset mul H g` for all `g ∈ G`. -/
theorem leftCoset_eq_rightCoset_of_conj_eq_self (u : IsSubsetGroup G mul e inv)
    (hH : H ⊆ G) (h : ∀ g ∈ G, rightCoset mul (leftCoset mul g H) (inv g) = H) :
    ∀ g ∈ G, leftCoset mul g H = rightCoset mul H g := by
  intro g hg
  have hig : inv g ∈ G := u.inv_mem hg
  have hgH : leftCoset mul g H ⊆ G := leftCoset_subset u hH hg
  calc
    leftCoset mul g H = rightCoset mul (leftCoset mul g H) e := (rightCoset_one u hgH).symm
    _ = rightCoset mul (leftCoset mul g H) (mul (inv g) g) := by rw [u.inv_mul_on hg]
    _ = rightCoset mul (rightCoset mul (leftCoset mul g H) (inv g)) g :=
      (rightCoset_rightCoset_assoc u hgH hig hg).symm
    _ = rightCoset mul H g := by rw [h g hg]

/-- Implication `4 → 5` of the normality criteria (generalized to `H ⊆ G`): if
`leftCoset mul g H = rightCoset mul H g` for all `g ∈ G`, then
`rightCoset mul (leftCoset mul (inv g) H) g ⊆ H` for all `g ∈ G`. -/
theorem conj_inv_subset_of_leftCoset_eq_rightCoset (u : IsSubsetGroup G mul e inv)
    (hH : H ⊆ G) (h : ∀ g ∈ G, leftCoset mul g H = rightCoset mul H g) :
    ∀ g ∈ G, rightCoset mul (leftCoset mul (inv g) H) g ⊆ H := by
  intro g hg
  have hig : inv g ∈ G := u.inv_mem hg
  rw [h (inv g) hig, rightCoset_rightCoset_assoc u hH hig hg, u.inv_mul_on hg, rightCoset_one u hH]

/-- Implication `5 → 1` of the normality criteria (generalized by omitting unused
`IsSubsetGroup`): if `H` is a subgroup of `G` and `rightCoset mul (leftCoset mul (inv g) H) g ⊆ H`
for all `g ∈ G`, then `IsNormalSubgroupOn G mul e inv H`. -/
theorem isNormalSubgroupOn_of_conj_inv_subset (hH : IsSubgroupOn G mul e inv H)
    (h : ∀ g ∈ G, rightCoset mul (leftCoset mul (inv g) H) g ⊆ H) :
    IsNormalSubgroupOn G mul e inv H :=
  ⟨hH, fun g hg _ hh ↦ h g hg (mul_mem_rightCoset (mul_mem_leftCoset hh))⟩

/-- Five-way equivalence of normality criteria for a subgroup `H` of a subset group `G`. -/
theorem isNormalSubgroupOn_tfae (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) :
    List.TFAE
      [ IsNormalSubgroupOn G mul e inv H
      , ∀ g ∈ G, rightCoset mul (leftCoset mul (inv g) H) g = H
      , ∀ g ∈ G, rightCoset mul (leftCoset mul g H) (inv g) = H
      , ∀ g ∈ G, leftCoset mul g H = rightCoset mul H g
      , ∀ g ∈ G, rightCoset mul (leftCoset mul (inv g) H) g ⊆ H ] := by
  have h12 : IsNormalSubgroupOn G mul e inv H →
      ∀ g ∈ G, rightCoset mul (leftCoset mul (inv g) H) g = H := fun hN ↦ hN.conj_inv_eq_self u
  have h23 := conj_eq_self_of_conj_inv_eq_self (H := H) u
  have h34 := leftCoset_eq_rightCoset_of_conj_eq_self u hH.subset
  have h45 := conj_inv_subset_of_leftCoset_eq_rightCoset u hH.subset
  have h51 := isNormalSubgroupOn_of_conj_inv_subset hH
  tfae_have 1 → 2 := h12
  tfae_have 2 → 3 := h23
  tfae_have 3 → 4 := h34
  tfae_have 4 → 5 := h45
  tfae_have 5 → 1 := h51
  tfae_finish

/-- For a subgroup `H` of `G`, `H` is normal in `G` if and only if every left coset `g · H`
equals the corresponding right coset `H · g`. -/
theorem isNormalSubgroupOn_iff_leftCoset_eq_rightCoset (u : IsSubsetGroup G mul e inv)
    (hH : IsSubgroupOn G mul e inv H) :
    IsNormalSubgroupOn G mul e inv H ↔ ∀ g ∈ G, leftCoset mul g H = rightCoset mul H g :=
  (isNormalSubgroupOn_tfae u hH).out 1 4

/-- Inversion of a coset of a normal subgroup:
`setInv inv (leftCoset mul x H) = leftCoset mul (inv x) H`. -/
theorem IsNormalSubgroupOn.setInv_leftCoset (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) {x : S} (hx : x ∈ G) :
    setInv inv (leftCoset mul x H) = leftCoset mul (inv x) H := by
  rw [hH.toIsSubgroupOn.setInv_leftCoset u hx,
    (isNormalSubgroupOn_iff_leftCoset_eq_rightCoset u hH.toIsSubgroupOn).mp hH (inv x)
      (u.inv_mem hx)]

/-- Multiplication of cosets of a normal subgroup:
`setMul₁ mul (leftCoset mul x H) (leftCoset mul y H) = leftCoset mul (mul x y) H`. -/
theorem IsNormalSubgroupOn.setMul₁_leftCoset (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) {x y : S} (hx : x ∈ G) (hy : y ∈ G) :
    setMul₁ mul (leftCoset mul x H) (leftCoset mul y H) = leftCoset mul (mul x y) H := by
  have hyH : leftCoset mul y H = rightCoset mul H y :=
    (isNormalSubgroupOn_iff_leftCoset_eq_rightCoset u hH.toIsSubgroupOn).mp hH y hy
  have hsubH : H ⊆ G := hH.toIsSubgroupOn.subset
  have hsubxH : leftCoset mul x H ⊆ G := leftCoset_subset u hsubH hx
  calc
    setMul₁ mul (leftCoset mul x H) (leftCoset mul y H)
        = setMul₁ mul (leftCoset mul x H) (rightCoset mul H y) := by rw [hyH]
    _ = rightCoset mul (setMul₁ mul (leftCoset mul x H) H) y :=
      (setMul₁_rightCoset_assoc u hsubxH hsubH hy).symm
    _ = rightCoset mul (leftCoset mul x (setMul₁ mul H H)) y := by
      rw [leftCoset_setMul₁_assoc u hsubH hsubH hx]
    _ = rightCoset mul (leftCoset mul x H) y := by rw [hH.toIsSubgroupOn.setMul₁_self u]
    _ = leftCoset mul x (rightCoset mul H y) := leftCoset_rightCoset_assoc u hsubH hx hy
    _ = leftCoset mul x (leftCoset mul y H) := by rw [← hyH]
    _ = leftCoset mul (mul x y) H := (leftCoset_leftCoset_assoc u hsubH hx hy).symm

/-- If `B` is a subgroup of `G` and `H` is a normal subgroup of `G`, then `B ∩ H` is a normal
subgroup of `B` (strictly generalizing by omitting unused `IsSubsetGroup G mul e inv`). -/
theorem IsSubgroupOn.inter_normal_left (hB : IsSubgroupOn G mul e inv B)
    (hH : IsNormalSubgroupOn G mul e inv H) :
    IsNormalSubgroupOn B mul e inv (B ∩ H) := by
  refine ⟨(hB.inter hH.toIsSubgroupOn).of_subset Set.inter_subset_left, fun b hb h hh ↦ ?_⟩
  exact ⟨hB.mul_mem (hB.mul_mem (hB.inv_mem hb) hh.1) hb, hH.conj_mem (hB.subset hb) hh.2⟩

/-- If `B` is a subgroup of `G` and `H` is a normal subgroup of `G`, then `B` and `H` commute as
sets (`setMul₁ mul B H = setMul₁ mul H B`). -/
theorem IsNormalSubgroupOn.setMul₁_comm_subgroup (u : IsSubsetGroup G mul e inv)
    (hB : IsSubgroupOn G mul e inv B) (hH : IsNormalSubgroupOn G mul e inv H) :
    setMul₁ mul B H = setMul₁ mul H B := by
  have hcos := (isNormalSubgroupOn_iff_leftCoset_eq_rightCoset u hH.toIsSubgroupOn).mp hH
  ext x
  rw [setMul₁_eq_setMul₂, mem_setMul₂_iff, mem_setMul₁_iff]
  constructor
  · rintro ⟨b, hb, hx⟩
    exact ⟨b, hb, (hcos b (hB.subset hb)) ▸ hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨b, hb, (hcos b (hB.subset hb)).symm ▸ hx⟩

/-- If `B` is a subgroup of `G` and `H` is a normal subgroup of `G`, then `setMul₁ mul B H` is a
subgroup of `G`. -/
theorem IsNormalSubgroupOn.isSubgroupOn_setMul₁_left (u : IsSubsetGroup G mul e inv)
    (hB : IsSubgroupOn G mul e inv B) (hH : IsNormalSubgroupOn G mul e inv H) :
    IsSubgroupOn G mul e inv (setMul₁ mul B H) :=
  (hB.isSubgroupOn_setMul₁_iff_comm u hH.toIsSubgroupOn).mpr (hH.setMul₁_comm_subgroup u hB)

/-- The product `setMul₁ mul B C` of two normal subgroups `B` and `C` of `G` is a normal subgroup
of `G`. -/
theorem IsNormalSubgroupOn.isNormalSubgroupOn_setMul₁ (u : IsSubsetGroup G mul e inv)
    (hB : IsNormalSubgroupOn G mul e inv B) (hC : IsNormalSubgroupOn G mul e inv C) :
    IsNormalSubgroupOn G mul e inv (setMul₁ mul B C) := by
  have hBC : IsSubgroupOn G mul e inv (setMul₁ mul B C) :=
    hC.isSubgroupOn_setMul₁_left u hB.toIsSubgroupOn
  refine (isNormalSubgroupOn_iff_leftCoset_eq_rightCoset u hBC).mpr fun g hg ↦ ?_
  have hBsub := hB.toIsSubgroupOn.subset
  have hCsub := hC.toIsSubgroupOn.subset
  have hBg : leftCoset mul g B = rightCoset mul B g :=
    (isNormalSubgroupOn_iff_leftCoset_eq_rightCoset u hB.toIsSubgroupOn).mp hB g hg
  have hCg : leftCoset mul g C = rightCoset mul C g :=
    (isNormalSubgroupOn_iff_leftCoset_eq_rightCoset u hC.toIsSubgroupOn).mp hC g hg
  calc
    leftCoset mul g (setMul₁ mul B C)
        = setMul₁ mul (leftCoset mul g B) C := (leftCoset_setMul₁_assoc u hBsub hCsub hg).symm
    _ = setMul₁ mul (rightCoset mul B g) C := by rw [hBg]
    _ = setMul₁ mul B (leftCoset mul g C) := rightCoset_setMul₁_assoc u hBsub hCsub hg
    _ = setMul₁ mul B (rightCoset mul C g) := by rw [hCg]
    _ = rightCoset mul (setMul₁ mul B C) g := (setMul₁_rightCoset_assoc u hBsub hCsub hg).symm

/-- Elements of normal subgroups `B` and `C` of `G` with `B ∩ C ⊆ {e}` commute. -/
theorem IsNormalSubgroupOn.commute_of_inter_eq_singleton (u : IsSubsetGroup G mul e inv)
    (hB : IsNormalSubgroupOn G mul e inv B) (hC : IsNormalSubgroupOn G mul e inv C)
    (hinter : ∀ g : S, g ∈ B → g ∈ C → g = e) {b c : S} (hb : b ∈ B) (hc : c ∈ C) :
    mul b c = mul c b := by
  have hbG : b ∈ G := hB.toIsSubgroupOn.subset hb
  have hcG : c ∈ G := hC.toIsSubgroupOn.subset hc
  have hib : inv b ∈ B := hB.toIsSubgroupOn.inv_mem hb
  have hic : inv c ∈ C := hC.toIsSubgroupOn.inv_mem hc
  have hibG : inv b ∈ G := u.inv_mem hbG
  have hicG : inv c ∈ G := u.inv_mem hcG
  have hkB : mul (inv b) (mul (mul (inv c) b) c) ∈ B :=
    hB.toIsSubgroupOn.mul_mem hib (hB.conj_mem hcG hb)
  have hkC : mul (mul (mul (inv b) (inv c)) b) c ∈ C :=
    hC.toIsSubgroupOn.mul_mem (hC.conj_mem hbG hic) hc
  have hk_assoc :
      mul (mul (mul (inv b) (inv c)) b) c = mul (inv b) (mul (mul (inv c) b) c) := by
    calc
      mul (mul (mul (inv b) (inv c)) b) c
          = mul (mul (inv b) (mul (inv c) b)) c := by
            rw [u.mul_assoc_on hibG hicG hbG]
      _ = mul (inv b) (mul (mul (inv c) b) c) :=
        u.mul_assoc_on hibG (u.mul_mem hicG hbG) hcG
  have hk_eq : mul (mul (mul (inv b) (inv c)) b) c = e :=
    hinter _ (hk_assoc ▸ hkB) hkC
  have hcb_eq : mul (inv (mul c b)) (mul b c) = e := by
    rw [u.mul_inv_rev_on hcG hbG]
    calc
      mul (mul (inv b) (inv c)) (mul b c)
          = mul (mul (mul (inv b) (inv c)) b) c :=
            (u.mul_assoc_on (u.mul_mem hibG hicG) hbG hcG).symm
      _ = e := hk_eq
  have h_inv_eq :=
    u.eq_inv_of_mul_eq_one_left (u.mul_mem hbG hcG) (u.inv_mem (u.mul_mem hcG hbG)) hcb_eq
  have heq := congrArg inv h_inv_eq
  rw [u.inv_inv_on (u.mul_mem hcG hbG), u.inv_inv_on (u.mul_mem hbG hcG)] at heq
  exact heq.symm

end NormalAPI

/-! ### Quotient groups and `ℤ_m` -/

/-- The quotient set `G / H = {X : Set S | ∃ x ∈ G, X = leftCoset mul x H}` of left cosets of
`H` in `G`. -/
def quotientGroupSet {S : Type*} (G : Set S) (mul : S → S → S) (H : Set S) : Set (Set S) :=
  {X : Set S | ∃ x ∈ G, X = leftCoset mul x H}

lemma quotientGroupSet_def {S : Type*} (G : Set S) (mul : S → S → S) (H : Set S) :
    quotientGroupSet G mul H = {X : Set S | ∃ x ∈ G, X = leftCoset mul x H} := rfl

@[simp, grind =]
lemma mem_quotientGroupSet_iff {S : Type*} {G H : Set S} {mul : S → S → S} {X : Set S} :
    X ∈ quotientGroupSet G mul H ↔ ∃ x ∈ G, X = leftCoset mul x H := Iff.rfl

section QuotientGroupTheory

variable {S : Type*} {G H : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- For a normal subgroup `H` of a subset group `G`, `quotientGroupSet G mul H` forms an
`IsSubsetGroup` under set multiplication `setMul₁ mul`, identity `leftCoset mul e H`, and set
inversion `setInv inv`. -/
theorem IsNormalSubgroupOn.isSubsetGroup_quotientGroupSet (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) :
    IsSubsetGroup (quotientGroupSet G mul H) (setMul₁ mul) (leftCoset mul e H) (setInv inv) := by
  refine IsSubsetGroup.of_axioms ?_ ?_ ⟨⟨e, u.one_mem, rfl⟩, ?_⟩ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨mul x y, u.mul_mem hx hy, hH.setMul₁_leftCoset u hx hy⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    have hsubH := hH.toIsSubgroupOn.subset
    exact setMul₁_assoc u (leftCoset_subset u hsubH hx) (leftCoset_subset u hsubH hy)
      (leftCoset_subset u hsubH hz)
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hH.setMul₁_leftCoset u hx u.one_mem, u.mul_one_on hx]
    · rw [hH.setMul₁_leftCoset u u.one_mem hx, u.one_mul_on hx]
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨inv x, u.inv_mem hx, hH.setInv_leftCoset u hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hH.setInv_leftCoset u hx, hH.setMul₁_leftCoset u hx (u.inv_mem hx), u.mul_inv_on hx]
    · rw [hH.setInv_leftCoset u hx, hH.setMul₁_leftCoset u (u.inv_mem hx) hx, u.inv_mul_on hx]

/-- Multiplicative equivalence between `↥(quotientGroupSet G mul H)` (under
`(hH.isSubsetGroup_quotientGroupSet u).toGroup`) and Mathlib's
`↥G ⧸ hH.toIsSubgroupOn.toSubgroup u`. -/
noncomputable def IsNormalSubgroupOn.quotientGroupSetMulEquiv (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) :
    let _ : Group ↥(quotientGroupSet G mul H) := (hH.isSubsetGroup_quotientGroupSet u).toGroup
    let _ : Group ↥G := u.toGroup
    let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
    ↥(quotientGroupSet G mul H) ≃* (↥G ⧸ hH.toIsSubgroupOn.toSubgroup u) :=
  let _ : Group ↥(quotientGroupSet G mul H) := (hH.isSubsetGroup_quotientGroupSet u).toGroup
  let _ : Group ↥G := u.toGroup
  let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
  let hSub := hH.toIsSubgroupOn
  let N := hSub.toSubgroup u
  { toFun := fun X ↦
      QuotientGroup.mk ⟨Classical.choose X.2, (Classical.choose_spec X.2).1⟩
    invFun := fun q ↦
      Quotient.liftOn' q
        (fun a ↦ (⟨leftCoset mul a.1 H, a.1, a.2, rfl⟩ : ↥(quotientGroupSet G mul H)))
        fun a b hab ↦ Subtype.ext <| by
          change QuotientGroup.leftRel N a b at hab
          rw [QuotientGroup.leftRel_apply] at hab
          have habH : mul (inv a.1) b.1 ∈ H := by
            simpa [N, hSub.mem_toSubgroup_iff u, u.toGroup_coe_mul, u.toGroup_coe_inv] using hab
          exact (hSub.leftCoset_eq_iff_cosetRel u a.2 b.2).mpr ((cosetRel_apply _ _ _ _ _).mpr habH)
    left_inv := fun X ↦ Subtype.ext (Classical.choose_spec X.2).2.symm
    right_inv := fun q ↦ QuotientGroup.induction_on q fun a ↦ QuotientGroup.eq.mpr <| by
      have hspec := Classical.choose_spec
        (⟨leftCoset mul a.1 H, a.1, a.2, rfl⟩ : ↥(quotientGroupSet G mul H)).2
      have heqv := (hSub.leftCoset_eq_iff_cosetRel u hspec.1 a.2).mp hspec.2.symm
      rw [cosetRel_apply] at heqv
      rw [hSub.mem_toSubgroup_iff u, u.toGroup_coe_mul, u.toGroup_coe_inv]
      exact heqv
    map_mul' := fun X Y ↦ by
      have hx := (Classical.choose_spec X.2).1
      have hX := (Classical.choose_spec X.2).2
      have hy := (Classical.choose_spec Y.2).1
      have hY := (Classical.choose_spec Y.2).2
      have hXY : (X * Y : ↥(quotientGroupSet G mul H)).1 =
          leftCoset mul (mul (Classical.choose X.2) (Classical.choose Y.2)) H :=
        ((hH.isSubsetGroup_quotientGroupSet u).toGroup_coe_mul X Y).trans
          ((congrArg₂ (setMul₁ mul) hX hY).trans (hH.setMul₁_leftCoset u hx hy))
      have hspec := Classical.choose_spec (X * Y : ↥(quotientGroupSet G mul H)).2
      have hcos :
          leftCoset mul (Classical.choose (X * Y : ↥(quotientGroupSet G mul H)).2) H =
            leftCoset mul (mul (Classical.choose X.2) (Classical.choose Y.2)) H :=
        hspec.2.symm.trans hXY
      have hrel := (hSub.leftCoset_eq_iff_cosetRel u hspec.1 (u.mul_mem hx hy)).mp hcos
      rw [cosetRel_apply] at hrel
      refine QuotientGroup.eq.mpr ?_
      rw [hSub.mem_toSubgroup_iff u, u.toGroup_coe_mul, u.toGroup_coe_inv, u.toGroup_coe_mul]
      exact hrel }

/-- Evaluation of `quotientGroupSetMulEquiv` on a left coset `leftCoset mul x H`. -/
lemma IsNormalSubgroupOn.quotientGroupSetMulEquiv_apply_leftCoset
    (u : IsSubsetGroup G mul e inv) (hH : IsNormalSubgroupOn G mul e inv H)
    {x : S} (hx : x ∈ G) :
    let _ : Group ↥(quotientGroupSet G mul H) := (hH.isSubsetGroup_quotientGroupSet u).toGroup
    let _ : Group ↥G := u.toGroup
    let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
    hH.quotientGroupSetMulEquiv u ⟨leftCoset mul x H, x, hx, rfl⟩ =
      QuotientGroup.mk (⟨x, hx⟩ : ↥G) := by
  let _ : Group ↥(quotientGroupSet G mul H) := (hH.isSubsetGroup_quotientGroupSet u).toGroup
  let _ : Group ↥G := u.toGroup
  let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
  refine (hH.quotientGroupSetMulEquiv u).symm.injective ?_
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- Inverse evaluation of `quotientGroupSetMulEquiv` on a Mathlib quotient class. -/
lemma IsNormalSubgroupOn.quotientGroupSetMulEquiv_symm_mk
    (u : IsSubsetGroup G mul e inv) (hH : IsNormalSubgroupOn G mul e inv H)
    {x : S} (hx : x ∈ G) :
    let _ : Group ↥(quotientGroupSet G mul H) := (hH.isSubsetGroup_quotientGroupSet u).toGroup
    let _ : Group ↥G := u.toGroup
    let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
    (hH.quotientGroupSetMulEquiv u).symm (QuotientGroup.mk (⟨x, hx⟩ : ↥G)) =
      ⟨leftCoset mul x H, x, hx, rfl⟩ := rfl

end QuotientGroupTheory

/-! ### Example: cyclic quotient group `ℤ_m` -/

/-- Quotient set `ℤ_m = ℤ / mℤ` for `m : ℤ`. -/
def zmodSet (m : ℤ) : Set (Set ℤ) :=
  quotientGroupSet (Set.univ : Set ℤ) (· + ·) (mZSet m)

lemma zmodSet_def (m : ℤ) :
    zmodSet m = quotientGroupSet (Set.univ : Set ℤ) (· + ·) (mZSet m) := rfl

@[simp, grind =]
lemma mem_zmodSet_iff {m : ℤ} {X : Set ℤ} :
    X ∈ zmodSet m ↔ ∃ x : ℤ, X = leftCoset (· + ·) x (mZSet m) := by
  rw [zmodSet_def, mem_quotientGroupSet_iff]
  simp only [Set.mem_univ, true_and]

/-- For every integer `m : ℤ`, `mZSet m` is a normal subgroup of `(ℤ, +, 0, -)` on `Set.univ`. -/
theorem isNormalSubgroupOn_mZSet (m : ℤ) :
    IsNormalSubgroupOn (Set.univ : Set ℤ) (· + ·) 0 (-·) (mZSet m) :=
  isTypeAbelianGroup_int.isSubsetAbelianGroup_univ.isNormalSubgroupOn (isSubgroupOn_mZSet m)

/-- For every integer `m : ℤ`, `zmodSet m` is a subset group under set addition, identity
`leftCoset (· + ·) 0 (mZSet m)`, and set negation. -/
theorem isSubsetGroup_zmodSet (m : ℤ) :
    IsSubsetGroup (zmodSet m) (setMul₁ (· + ·)) (leftCoset (· + ·) 0 (mZSet m)) (setInv (-·)) :=
  (isNormalSubgroupOn_mZSet m).isSubsetGroup_quotientGroupSet
    isTypeAbelianGroup_int.1.isSubsetGroup_univ

/-- Multiplicative equivalence identifying `↥(zmodSet m)` (under
`(isSubsetGroup_zmodSet m).toGroup`) with `Multiplicative (ZMod m.natAbs)` for every `m : ℤ`. -/
noncomputable def zmodSetMulEquivZMod (m : ℤ) :
    let _ : Group ↥(zmodSet m) := (isSubsetGroup_zmodSet m).toGroup
    ↥(zmodSet m) ≃* Multiplicative (ZMod m.natAbs) :=
  let uZ := isTypeAbelianGroup_int.1.isSubsetGroup_univ
  let hN := isNormalSubgroupOn_mZSet m
  let _ : Group ↥(zmodSet m) := (isSubsetGroup_zmodSet m).toGroup
  let _ : Group ↥(Set.univ : Set ℤ) := uZ.toGroup
  let _ : (hN.toIsSubgroupOn.toSubgroup uZ).Normal := hN.normal_toSubgroup uZ
  let φ : ↥(Set.univ : Set ℤ) →* Multiplicative (ZMod m.natAbs) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (x.1 : ZMod m.natAbs)
      map_one' := by
        change Multiplicative.ofAdd (((1 : ↥(Set.univ : Set ℤ)) : ℤ) : ZMod m.natAbs) = 1
        rw [uZ.toGroup_coe_one, Int.cast_zero, ofAdd_zero]
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (((x * y : ↥(Set.univ : Set ℤ)) : ℤ) : ZMod m.natAbs) =
          Multiplicative.ofAdd (x.1 : ZMod m.natAbs) * Multiplicative.ofAdd (y.1 : ZMod m.natAbs)
        rw [uZ.toGroup_coe_mul, Int.cast_add, ofAdd_add] }
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
    exact ⟨⟨k, Set.mem_univ k⟩, by simp [φ, hk]⟩
  have hker : hN.toIsSubgroupOn.toSubgroup uZ = φ.ker := by
    ext ⟨x, hx⟩
    rw [hN.toIsSubgroupOn.mem_toSubgroup_iff uZ, mem_mZSet_iff, MonoidHom.mem_ker]
    change (∃ n : ℤ, x = m * n) ↔ Multiplicative.ofAdd (x : ZMod m.natAbs) = 1
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.natAbs_dvd]
    exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn⟩⟩
  let e₁ : ↥(zmodSet m) ≃* (↥(Set.univ : Set ℤ) ⧸ hN.toIsSubgroupOn.toSubgroup uZ) :=
    hN.quotientGroupSetMulEquiv uZ
  let e₂ := QuotientGroup.liftEquiv (hN.toIsSubgroupOn.toSubgroup uZ) hsurj hker
  { toFun := fun X ↦ e₂ (e₁ X)
    invFun := fun z ↦ e₁.symm (e₂.symm z)
    left_inv := fun X ↦ by simp
    right_inv := fun z ↦ by simp
    map_mul' := fun X Y ↦ by simp }

/-- Evaluation of `zmodSetMulEquivZMod` on a coset `leftCoset (· + ·) k (mZSet m)`. -/
lemma zmodSetMulEquivZMod_apply_leftCoset (m k : ℤ) :
    let _ : Group ↥(zmodSet m) := (isSubsetGroup_zmodSet m).toGroup
    zmodSetMulEquivZMod m ⟨leftCoset (· + ·) k (mZSet m), mem_zmodSet_iff.mpr ⟨k, rfl⟩⟩ =
      Multiplicative.ofAdd (k : ZMod m.natAbs) := by
  let _ : Group ↥(zmodSet m) := (isSubsetGroup_zmodSet m).toGroup
  let uZ := isTypeAbelianGroup_int.1.isSubsetGroup_univ
  let hN := isNormalSubgroupOn_mZSet m
  let _ : Group ↥(Set.univ : Set ℤ) := uZ.toGroup
  let _ : (hN.toIsSubgroupOn.toSubgroup uZ).Normal := hN.normal_toSubgroup uZ
  dsimp only [zmodSetMulEquivZMod, MulEquiv.coe_mk, Equiv.coe_fn_mk]
  refine (congrArg (QuotientGroup.liftEquiv _ _ _)
    (hN.quotientGroupSetMulEquiv_apply_leftCoset uZ (Set.mem_univ k))).trans ?_
  rfl

/-- Inverse evaluation of `zmodSetMulEquivZMod` on `Multiplicative.ofAdd (k : ZMod m.natAbs)`. -/
lemma zmodSetMulEquivZMod_symm_apply (m k : ℤ) :
    let _ : Group ↥(zmodSet m) := (isSubsetGroup_zmodSet m).toGroup
    (zmodSetMulEquivZMod m).symm (Multiplicative.ofAdd (k : ZMod m.natAbs)) =
      ⟨leftCoset (· + ·) k (mZSet m), mem_zmodSet_iff.mpr ⟨k, rfl⟩⟩ := by
  let _ : Group ↥(zmodSet m) := (isSubsetGroup_zmodSet m).toGroup
  exact (zmodSetMulEquivZMod m).injective (by
    rw [MulEquiv.apply_symm_apply, zmodSetMulEquivZMod_apply_leftCoset])

/-! ### Correspondence theorem -/

/-- Preimage of a subset `C` of `G / H` in `G`: `{x : S | x ∈ G ∧ leftCoset mul x H ∈ C}`. -/
def correspondencePreimage {S : Type*} (G : Set S) (mul : S → S → S) (H : Set S)
    (C : Set (Set S)) : Set S :=
  {x : S | x ∈ G ∧ leftCoset mul x H ∈ C}

lemma correspondencePreimage_def {S : Type*} (G : Set S) (mul : S → S → S) (H : Set S)
    (C : Set (Set S)) :
    correspondencePreimage G mul H C = {x : S | x ∈ G ∧ leftCoset mul x H ∈ C} := rfl

@[simp, grind =]
lemma mem_correspondencePreimage_iff {S : Type*} {G H : Set S} {mul : S → S → S}
    {C : Set (Set S)} {x : S} :
    x ∈ correspondencePreimage G mul H C ↔ x ∈ G ∧ leftCoset mul x H ∈ C := Iff.rfl

section Correspondence

variable {S : Type*} {G H : Set S} {mul : S → S → S} {e : S} {inv : S → S}

/-- Correspondence Theorem (part 1): if `H` is normal in `G` and `B` is a subgroup of `G`
containing `H`, then `H` is normal in `B` and `quotientGroupSet B mul H` is a subgroup of
`quotientGroupSet G mul H`. -/
theorem IsNormalSubgroupOn.correspondence_forward (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) {B : Set S}
    (hB : IsSubgroupOn G mul e inv B) (hHB : H ⊆ B) :
    IsNormalSubgroupOn B mul e inv H ∧
      IsSubgroupOn (quotientGroupSet G mul H) (setMul₁ mul) (leftCoset mul e H) (setInv inv)
        (quotientGroupSet B mul H) := by
  have hinter : B ∩ H = H := Set.inter_eq_right.mpr hHB
  have hHB_norm : IsNormalSubgroupOn B mul e inv H := hinter ▸ hB.inter_normal_left hH
  refine ⟨hHB_norm, IsSubgroupOn.of_axioms ?_ ?_ ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hB.subset hx, rfl⟩
  · exact ⟨e, hB.one_mem, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨inv x, hB.inv_mem hx, hH.setInv_leftCoset u (hB.subset hx)⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨mul x y, hB.mul_mem hx hy,
      hH.setMul₁_leftCoset u (hB.subset hx) (hB.subset hy)⟩

/-- Correspondence Theorem (part 2, constructive form): if `H` is normal in `G` and `C` is a
subgroup of `quotientGroupSet G mul H`, then `B = correspondencePreimage G mul H C` is a subgroup
of `G` with `H` normal in `B` and `C = quotientGroupSet B mul H`. -/
theorem IsNormalSubgroupOn.correspondence_backward (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) {C : Set (Set S)}
    (hC : IsSubgroupOn (quotientGroupSet G mul H) (setMul₁ mul) (leftCoset mul e H) (setInv inv)
      C) :
    IsSubgroupOn G mul e inv (correspondencePreimage G mul H C) ∧
      IsNormalSubgroupOn (correspondencePreimage G mul H C) mul e inv H ∧
      C = quotientGroupSet (correspondencePreimage G mul H C) mul H := by
  have hB : IsSubgroupOn G mul e inv (correspondencePreimage G mul H C) := by
    refine IsSubgroupOn.of_axioms (fun _ hx ↦ hx.1) ⟨u.one_mem, hC.one_mem⟩ ?_ ?_
    · rintro x ⟨hxG, hxC⟩
      refine ⟨u.inv_mem hxG, ?_⟩
      rw [← hH.setInv_leftCoset u hxG]
      exact hC.inv_mem hxC
    · rintro x ⟨hxG, hxC⟩ y ⟨hyG, hyC⟩
      refine ⟨u.mul_mem hxG hyG, ?_⟩
      rw [← hH.setMul₁_leftCoset u hxG hyG]
      exact hC.mul_mem hxC hyC
  have hHB : H ⊆ correspondencePreimage G mul H C := by
    intro x hxH
    have hxG : x ∈ G := hH.toIsSubgroupOn.subset hxH
    refine ⟨hxG, ?_⟩
    rw [(hH.toIsSubgroupOn.leftCoset_eq_self_iff u hxG).mpr hxH,
      ← one_leftCoset u hH.toIsSubgroupOn.subset]
    exact hC.one_mem
  refine ⟨hB, (hH.correspondence_forward u hB hHB).1, ?_⟩
  ext X
  rw [mem_quotientGroupSet_iff]
  constructor
  · intro hXC
    obtain ⟨x, hxG, rfl⟩ := hC.subset hXC
    exact ⟨x, ⟨hxG, hXC⟩, rfl⟩
  · rintro ⟨x, ⟨_, hxC⟩, rfl⟩
    exact hxC

/-- Correspondence Theorem (part 2, existential form matching the paper statement): if `H` is
normal in `G` and `C` is a subgroup of `quotientGroupSet G mul H`, then there exists a subgroup
`B` of `G` such that `H` is normal in `B` and `C = quotientGroupSet B mul H`. -/
theorem IsNormalSubgroupOn.exists_correspondence_backward (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) {C : Set (Set S)}
    (hC : IsSubgroupOn (quotientGroupSet G mul H) (setMul₁ mul) (leftCoset mul e H) (setInv inv)
      C) :
    ∃ B : Set S, IsSubgroupOn G mul e inv B ∧ IsNormalSubgroupOn B mul e inv H ∧
      C = quotientGroupSet B mul H :=
  ⟨correspondencePreimage G mul H C, hH.correspondence_backward u hC⟩

/-- Order isomorphism between subgroups `B` of `G` containing `H` and subgroups `C` of
`quotientGroupSet G mul H`. -/
def IsNormalSubgroupOn.correspondenceOrderIso (u : IsSubsetGroup G mul e inv)
    (hH : IsNormalSubgroupOn G mul e inv H) :
    {B : Set S // IsSubgroupOn G mul e inv B ∧ H ⊆ B} ≃o
      {C : Set (Set S) //
        IsSubgroupOn (quotientGroupSet G mul H) (setMul₁ mul)
          (leftCoset mul e H) (setInv inv) C} where
  toFun B := ⟨quotientGroupSet B.1 mul H, (hH.correspondence_forward u B.2.1 B.2.2).2⟩
  invFun C :=
    ⟨correspondencePreimage G mul H C.1,
      let h := hH.correspondence_backward u C.2
      ⟨h.1, h.2.1.toIsSubgroupOn.subset⟩⟩
  left_inv := fun ⟨B, hB, hHB⟩ ↦ Subtype.ext <| by
    ext x
    rw [mem_correspondencePreimage_iff, mem_quotientGroupSet_iff]
    constructor
    · rintro ⟨hxG, b, hbB, hcos⟩
      have hrel := (hH.toIsSubgroupOn.leftCoset_eq_iff_cosetRel u (hB.subset hbB) hxG).mp hcos.symm
      rw [cosetRel_apply] at hrel
      have hxb := hB.mul_mem hbB (hHB hrel)
      have hcalc : mul b (mul (inv b) x) = x := by
        rw [← u.mul_assoc_on (hB.subset hbB) (u.inv_mem (hB.subset hbB)) hxG,
          u.mul_inv_on (hB.subset hbB), u.one_mul_on hxG]
      rwa [hcalc] at hxb
    · intro hxB
      exact ⟨hB.subset hxB, x, hxB, rfl⟩
  right_inv := fun ⟨C, hC⟩ ↦ Subtype.ext (hH.correspondence_backward u hC).2.2.symm
  map_rel_iff' := fun {B₁ B₂} ↦ by
    change quotientGroupSet B₁.1 mul H ⊆ quotientGroupSet B₂.1 mul H ↔ B₁.1 ⊆ B₂.1
    refine ⟨fun hsub x hx1 ↦ ?_, fun hsub _ ⟨x, hx, hXx⟩ ↦ ⟨x, hsub hx, hXx⟩⟩
    have hxG : x ∈ G := B₁.2.1.subset hx1
    have hmem : leftCoset mul x H ∈ quotientGroupSet B₂.1 mul H := hsub ⟨x, hx1, rfl⟩
    obtain ⟨b, hb2, hcos⟩ := hmem
    have hrel :=
      (hH.toIsSubgroupOn.leftCoset_eq_iff_cosetRel u (B₂.2.1.subset hb2) hxG).mp hcos.symm
    rw [cosetRel_apply] at hrel
    have hxb := B₂.2.1.mul_mem hb2 (B₂.2.2 hrel)
    have hcalc : mul b (mul (inv b) x) = x := by
      rw [← u.mul_assoc_on (B₂.2.1.subset hb2) (u.inv_mem (B₂.2.1.subset hb2)) hxG,
        u.mul_inv_on (B₂.2.1.subset hb2), u.one_mul_on hxG]
    rwa [hcalc] at hxb

/-- Compatibility of the backward map of `correspondenceOrderIso` with Mathlib's
`QuotientGroup.comapMk'OrderIso`, transported through `quotientGroupSetMulEquiv` and
`subgroupOrderIsoIsSubgroupOn`. -/
theorem IsNormalSubgroupOn.correspondenceOrderIso_symm_eq_comapMk
    (u : IsSubsetGroup G mul e inv) (hH : IsNormalSubgroupOn G mul e inv H)
    (K : let _ : Group ↥G := u.toGroup
      let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
      @Subgroup (↥G ⧸ hH.toIsSubgroupOn.toSubgroup u)
        (QuotientGroup.Quotient.group (hH.toIsSubgroupOn.toSubgroup u))) :
    let _ : Group ↥G := u.toGroup
    let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
    let _ : Group ↥(quotientGroupSet G mul H) := (hH.isSubsetGroup_quotientGroupSet u).toGroup
    let C := ((hH.isSubsetGroup_quotientGroupSet u).subgroupOrderIsoIsSubgroupOn
      ((hH.quotientGroupSetMulEquiv u).comapSubgroup K))
    ((hH.correspondenceOrderIso u).symm C).1 =
      (u.subgroupOrderIsoIsSubgroupOn
        (QuotientGroup.comapMk'OrderIso (hH.toIsSubgroupOn.toSubgroup u) K).1).1 := by
  let _ : Group ↥G := u.toGroup
  let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
  let _ : Group ↥(quotientGroupSet G mul H) := (hH.isSubsetGroup_quotientGroupSet u).toGroup
  ext x
  change x ∈ correspondencePreimage G mul H
      ((hH.isSubsetGroup_quotientGroupSet u).subgroupOrderIsoIsSubgroupOn
        ((hH.quotientGroupSetMulEquiv u).comapSubgroup K)).1 ↔
    x ∈ (u.subgroupOrderIsoIsSubgroupOn
      (QuotientGroup.comapMk'OrderIso (hH.toIsSubgroupOn.toSubgroup u) K).1).1
  rw [mem_correspondencePreimage_iff,
    (hH.isSubsetGroup_quotientGroupSet u).subgroupOrderIsoIsSubgroupOn_apply_coe,
    u.subgroupOrderIsoIsSubgroupOn_apply_coe]
  constructor
  · rintro ⟨hxG, X, hXK, hXx⟩
    have hXK' : hH.quotientGroupSetMulEquiv u X ∈ K := hXK
    have hX_eq : X = ⟨leftCoset mul x H, x, hxG, rfl⟩ := Subtype.ext hXx
    rw [hX_eq, hH.quotientGroupSetMulEquiv_apply_leftCoset u hxG] at hXK'
    exact ⟨⟨x, hxG⟩, hXK', rfl⟩
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a.2, ⟨leftCoset mul a.1 H, a.1, a.2, rfl⟩, ?_, rfl⟩
    change hH.quotientGroupSetMulEquiv u ⟨leftCoset mul a.1 H, a.1, a.2, rfl⟩ ∈ K
    rw [hH.quotientGroupSetMulEquiv_apply_leftCoset u a.2]
    exact ha

/-- Compatibility of the forward map of `correspondenceOrderIso` with the inverse of
`QuotientGroup.comapMk'OrderIso`, transported through `subgroupOrderIsoIsSubgroupOn` and
`quotientGroupSetMulEquiv`. -/
theorem IsNormalSubgroupOn.correspondenceOrderIso_apply_eq_comapMk_symm
    (u : IsSubsetGroup G mul e inv) (hH : IsNormalSubgroupOn G mul e inv H)
    (B : {B : Set S // IsSubgroupOn G mul e inv B ∧ H ⊆ B}) :
    let _ : Group ↥G := u.toGroup
    let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
    let _ : Group ↥(quotientGroupSet G mul H) := (hH.isSubsetGroup_quotientGroupSet u).toGroup
    let K_B : @Subgroup ↥G u.toGroup := (u.subgroupOrderIsoIsSubgroupOn).symm ⟨B.1, B.2.1⟩
    have hle : hH.toIsSubgroupOn.toSubgroup u ≤ K_B := fun a ha ↦ by
      rw [hH.toIsSubgroupOn.mem_toSubgroup_iff u] at ha
      exact B.2.2 ha
    (hH.correspondenceOrderIso u B).1 =
      ((hH.isSubsetGroup_quotientGroupSet u).subgroupOrderIsoIsSubgroupOn
        ((hH.quotientGroupSetMulEquiv u).comapSubgroup
          ((QuotientGroup.comapMk'OrderIso (hH.toIsSubgroupOn.toSubgroup u)).symm
            ⟨K_B, hle⟩))).1 := by
  let _ : Group ↥G := u.toGroup
  let _ : (hH.toIsSubgroupOn.toSubgroup u).Normal := hH.normal_toSubgroup u
  let _ : Group ↥(quotientGroupSet G mul H) := (hH.isSubsetGroup_quotientGroupSet u).toGroup
  let K_B : Subgroup ↥G := (u.subgroupOrderIsoIsSubgroupOn).symm ⟨B.1, B.2.1⟩
  have hle : hH.toIsSubgroupOn.toSubgroup u ≤ K_B := fun a ha ↦ by
    rw [hH.toIsSubgroupOn.mem_toSubgroup_iff u] at ha
    exact B.2.2 ha
  let K : Subgroup (↥G ⧸ hH.toIsSubgroupOn.toSubgroup u) :=
    (QuotientGroup.comapMk'OrderIso (hH.toIsSubgroupOn.toSubgroup u)).symm ⟨K_B, hle⟩
  let C := (hH.isSubsetGroup_quotientGroupSet u).subgroupOrderIsoIsSubgroupOn
    ((hH.quotientGroupSetMulEquiv u).comapSubgroup K)
  have hsymm : ((hH.correspondenceOrderIso u).symm C).1 = B.1 := by
    rw [hH.correspondenceOrderIso_symm_eq_comapMk u K]
    change (u.subgroupOrderIsoIsSubgroupOn
        (QuotientGroup.comapMk'OrderIso (hH.toIsSubgroupOn.toSubgroup u) K).1).1 = B.1
    dsimp only [K]
    rw [OrderIso.apply_symm_apply]
    exact congrArg Subtype.val (u.subgroupOrderIsoIsSubgroupOn.apply_symm_apply ⟨B.1, B.2.1⟩)
  exact congrArg Subtype.val
    ((OrderIso.eq_symm_apply (hH.correspondenceOrderIso u)).mp (Subtype.ext hsymm.symm))

end Correspondence

/-! ### Non-vacuity witness -/

private lemma fin3_perm_dichotomy :
    ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (b = a + 1 ∧ c = b + 1 ∧ a = c + 1) ∨ (b = a + 2 ∧ c = b + 2 ∧ a = c + 2) := by
  decide

private lemma fin3_add_two (y : Fin 3) : y + 2 = (y + 1) + 1 := by
  fin_cases y <;> decide

private lemma fin3_add_two_two (y : Fin 3) : y + 2 + 2 = y + 1 := by
  fin_cases y <;> decide

private lemma fin3_add_one_one (y : Fin 3) : y + 1 + 1 = y + 2 := by
  fin_cases y <;> decide

private lemma fin3_add_two_ne_add_one (y : Fin 3) : y + 2 ≠ y + 1 := by
  fin_cases y <;> decide

private lemma permSet_fin3_shift_dichotomy (g : Fin 3 → Fin 3) (hg : g ∈ permSet (Fin 3)) :
    (∀ x : Fin 3, g (x + 1) = g x + 1) ∨ (∀ x : Fin 3, g (x + 1) = g x + 2) := by
  have hinj := (mem_permSet_iff.mp hg).1
  rcases fin3_perm_dichotomy (g 0) (g 1) (g 2) (fun h ↦ absurd (hinj h) (by decide))
      (fun h ↦ absurd (hinj h) (by decide)) (fun h ↦ absurd (hinj h) (by decide)) with
    ⟨h1, h2, h0⟩ | ⟨h1, h2, h0⟩
  · left; intro x; fin_cases x <;> assumption
  · right; intro x; fin_cases x <;> assumption

private lemma isNormalSubgroupOn_permShift3 :
    let G := permSet (Fin 3)
    let mul : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → (Fin 3 → Fin 3) := fun f g ↦ f ∘ g
    let inv := permTotalInv (Fin 3)
    let A₃ : Set (Fin 3 → Fin 3) := {f ∈ G | ∀ x : Fin 3, f (x + 1) = f x + 1}
    IsNormalSubgroupOn G mul id inv A₃ := by
  intro G mul inv A₃
  have u := isSubsetGroup_permSet (Fin 3)
  have hsub : IsSubgroupOn G mul id inv A₃ := by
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
  refine ⟨hsub, fun g hg h ⟨hhG, hhs⟩ ↦ ?_⟩
  refine ⟨u.mul_mem (u.mul_mem (u.inv_mem hg) hhG) hg, fun x ↦ ?_⟩
  have h_inv_id : ∀ y : Fin 3, g (inv g y) = y := congrFun (self_comp_permTotalInv hg)
  have h_id_inv : ∀ y : Fin 3, inv g (g y) = y := congrFun (permTotalInv_comp_self hg)
  rcases permSet_fin3_shift_dichotomy g hg with hg1 | hg2
  · have hg_inv : ∀ y : Fin 3, inv g (y + 1) = inv g y + 1 := fun y ↦ by
      have h1 : g (inv g y + 1) = y + 1 := by rw [hg1, h_inv_id]
      rw [← h1, h_id_inv]
    simp only [mul, Function.comp_apply, hg1 x, hhs (g x), hg_inv]
  · have hg_inv : ∀ y : Fin 3, inv g (y + 1) = inv g y + 2 := fun y ↦ by
      have h1 : g (inv g y + 2) = y + 1 := by
        rw [fin3_add_two, hg2, hg2, h_inv_id, fin3_add_two_two]
      rw [← h1, h_id_inv]
    have hhs2 : ∀ y : Fin 3, h (y + 2) = h y + 2 := fun y ↦ by
      rw [fin3_add_two, hhs, hhs, fin3_add_one_one]
    have hg_inv2 : ∀ y : Fin 3, inv g (y + 2) = inv g y + 1 := fun y ↦ by
      rw [fin3_add_two, hg_inv, hg_inv, fin3_add_two_two]
    simp only [mul, Function.comp_apply, hg2 x, hhs2 (g x), hg_inv2]

private lemma card_quotient_permShift3 :
    let G := permSet (Fin 3)
    let mul : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → (Fin 3 → Fin 3) := fun f g ↦ f ∘ g
    let A₃ : Set (Fin 3 → Fin 3) := {f ∈ G | ∀ x : Fin 3, f (x + 1) = f x + 1}
    Nat.card ↥(quotientGroupSet G mul A₃) = 2 := by
  intro G mul A₃
  classical
  let u := isSubsetGroup_permSet (Fin 3)
  let hA₃_sub := isNormalSubgroupOn_permShift3.toIsSubgroupOn
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  have hτ_mem : (⇑τ : Fin 3 → Fin 3) ∈ G := mem_permSet_iff.mpr τ.bijective
  have hτ_not : (⇑τ : Fin 3 → Fin 3) ∉ A₃ := fun h ↦ absurd (h.2 0) (by decide)
  have hτ_neq : leftCoset mul (⇑τ) A₃ ≠ leftCoset mul id A₃ := fun heq ↦ by
    rw [one_leftCoset u hA₃_sub.subset, hA₃_sub.leftCoset_eq_self_iff u hτ_mem] at heq
    exact hτ_not heq
  have hbij : ↥(quotientGroupSet G mul A₃) ≃ Fin 2 :=
    { toFun := fun X ↦ if X.1 = leftCoset mul id A₃ then 0 else 1
      invFun := fun i ↦
        if i = 0 then ⟨leftCoset mul id A₃, id, u.one_mem, rfl⟩
        else ⟨leftCoset mul (⇑τ) A₃, ⇑τ, hτ_mem, rfl⟩
      left_inv := fun X ↦ Subtype.ext <| by
        dsimp only
        by_cases h : X.1 = leftCoset mul id A₃
        · simp [h]
        · have hne : (if X.1 = leftCoset mul id A₃ then (0 : Fin 2) else 1) ≠ 0 := by
            simp [h]
          rw [ite_eq_right hne]
          obtain ⟨g, hgG, hXg⟩ := X.2
          rcases permSet_fin3_shift_dichotomy g hgG with hg1 | hg2
          · exfalso
            apply h
            rw [hXg, (hA₃_sub.leftCoset_eq_self_iff u hgG).mpr ⟨hgG, hg1⟩,
              one_leftCoset u hA₃_sub.subset]
          · have hτgA : (permTotalInv (Fin 3) (⇑τ) ∘ g) ∈ A₃ := by
              refine ⟨u.mul_mem (u.inv_mem hτ_mem) hgG, fun x ↦ ?_⟩
              have hτ_inv : permTotalInv (Fin 3) (⇑τ) = ⇑τ := by
                have hτ_sq : mul (⇑τ) (⇑τ) = id := funext fun x ↦ by fin_cases x <;> decide
                exact (u.eq_inv_of_mul_eq_one_right hτ_mem hτ_mem hτ_sq).symm
              have hτ_s : ∀ y : Fin 3, τ (y + 1) = τ y + 2 := fun y ↦ by fin_cases y <;> decide
              change permTotalInv (Fin 3) (⇑τ) (g (x + 1)) = permTotalInv (Fin 3) (⇑τ) (g x) + 1
              rw [hτ_inv, hg2 x, fin3_add_two, hτ_s, hτ_s, fin3_add_two_two]
            have hτg_eq : leftCoset mul (⇑τ) A₃ = leftCoset mul g A₃ :=
              (hA₃_sub.leftCoset_eq_iff_cosetRel u hτ_mem hgG).mpr
                ((cosetRel_apply _ _ _ _ _).mpr hτgA)
            exact hτg_eq.trans hXg.symm
      right_inv := fun i ↦ by
        fin_cases i
        · simp
        · simp [hτ_neq] }
  rw [Nat.card_congr hbij, Nat.card_fin]

/-- Concrete non-vacuity witness for Section 5 combining the non-abelian symmetric group
`permSet (Fin 3)` and the additive integers `ℤ`:
1. On `permSet (Fin 3)`: `A₃ = {f ∈ permSet (Fin 3) | ∀ x, f (x + 1) = f x + 1}` is a proper
   nontrivial normal subgroup (`IsNormalSubgroupOn`), whereas `permStabilizer (0 : Fin 3)` is a
   subgroup that is not normal (`¬ IsNormalSubgroupOn`); the quotient `permSet (Fin 3) / A₃` is an
   `IsSubsetGroup` of cardinality `2` isomorphic via `quotientGroupSetMulEquiv` to the Mathlib
   quotient `↥(permSet (Fin 3)) ⧸ hN.toIsSubgroupOn.toSubgroup u`, and the Correspondence
   Theorem identifies `A₃` and `permSet (Fin 3)` with `{E}` and `G / A₃`.
2. On `ℤ`: `6ℤ ⊆ 2ℤ ⊆ ℤ` satisfies `(2ℤ)/(6ℤ) ⩽ ℤ/(6ℤ)` (as a nontrivial proper subgroup of
   `zmodSet 6`), and `zmodSet 6` is an `IsSubsetGroup` of cardinality `6` isomorphic via
   `zmodSetMulEquivZMod 6` to `Multiplicative (ZMod 6)`. -/
theorem section5_nonvacuity_witness :
    let G := permSet (Fin 3)
    let mul : (Fin 3 → Fin 3) → (Fin 3 → Fin 3) → (Fin 3 → Fin 3) := fun f g ↦ f ∘ g
    let inv := permTotalInv (Fin 3)
    let u := isSubsetGroup_permSet (Fin 3)
    let A₃ : Set (Fin 3 → Fin 3) := {f ∈ G | ∀ x : Fin 3, f (x + 1) = f x + 1}
    let stab₀ := permStabilizer (0 : Fin 3)
    IsNormalSubgroupOn G mul id inv A₃ ∧
      A₃ ≠ {id} ∧ A₃ ≠ G ∧
      IsSubgroupOn G mul id inv stab₀ ∧
      ¬ IsNormalSubgroupOn G mul id inv stab₀ ∧
      IsSubsetGroup (quotientGroupSet G mul A₃) (setMul₁ mul) (leftCoset mul id A₃) (setInv inv) ∧
      Nat.card ↥(quotientGroupSet G mul A₃) = 2 ∧
      (∀ hN : IsNormalSubgroupOn G mul id inv A₃,
        let _ : Group ↥G := u.toGroup
        let _ : Group ↥(quotientGroupSet G mul A₃) := (hN.isSubsetGroup_quotientGroupSet u).toGroup
        let _ : (hN.toIsSubgroupOn.toSubgroup u).Normal := hN.normal_toSubgroup u
        Function.Bijective (hN.quotientGroupSetMulEquiv u) ∧
          Nat.card (↥G ⧸ hN.toIsSubgroupOn.toSubgroup u) = 2 ∧
          (hN.correspondenceOrderIso u ⟨A₃, hN.toIsSubgroupOn, Set.Subset.rfl⟩).1 =
            {leftCoset mul id A₃} ∧
          (hN.correspondenceOrderIso u ⟨G, isSubgroupOn_self u, hN.toIsSubgroupOn.subset⟩).1 =
            quotientGroupSet G mul A₃) ∧
      mZSet 6 ⊆ mZSet 2 ∧
      IsNormalSubgroupOn (Set.univ : Set ℤ) (· + ·) 0 (-·) (mZSet 6) ∧
      IsSubgroupOn (Set.univ : Set ℤ) (· + ·) 0 (-·) (mZSet 2) ∧
      IsSubgroupOn (zmodSet 6) (setMul₁ (· + ·)) (leftCoset (· + ·) 0 (mZSet 6)) (setInv (-·))
        (quotientGroupSet (mZSet 2) (· + ·) (mZSet 6)) ∧
      quotientGroupSet (mZSet 2) (· + ·) (mZSet 6) ≠ {leftCoset (· + ·) 0 (mZSet 6)} ∧
      quotientGroupSet (mZSet 2) (· + ·) (mZSet 6) ≠ zmodSet 6 ∧
      IsSubsetGroup (zmodSet 6) (setMul₁ (· + ·)) (leftCoset (· + ·) 0 (mZSet 6)) (setInv (-·)) ∧
      (let _ : Group ↥(zmodSet 6) := (isSubsetGroup_zmodSet 6).toGroup;
        Function.Bijective (zmodSetMulEquivZMod 6) ∧
          zmodSetMulEquivZMod 6 ⟨leftCoset (· + ·) 2 (mZSet 6), mem_zmodSet_iff.mpr ⟨2, rfl⟩⟩ =
            Multiplicative.ofAdd (2 : ZMod 6)) ∧
      Nat.card ↥(zmodSet 6) = 6 := by
  intro G mul inv u A₃ stab₀
  have hA₃_norm : IsNormalSubgroupOn G mul id inv A₃ := isNormalSubgroupOn_permShift3
  let c₃ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  have hc₃_mem : (⇑c₃ : Fin 3 → Fin 3) ∈ A₃ :=
    ⟨mem_permSet_iff.mpr c₃.bijective, fun x ↦ by fin_cases x <;> decide⟩
  have hτ_mem : (⇑τ : Fin 3 → Fin 3) ∈ G := mem_permSet_iff.mpr τ.bijective
  have hA₃_ne_one : A₃ ≠ {id} := fun h ↦ by
    have hmem : (⇑c₃ : Fin 3 → Fin 3) ∈ ({id} : Set (Fin 3 → Fin 3)) := h ▸ hc₃_mem
    have h0 : c₃ 0 = (id : Fin 3 → Fin 3) 0 := congrFun (Set.mem_singleton_iff.mp hmem) 0
    exact absurd h0 (by decide)
  have hA₃_ne_G : A₃ ≠ G := fun h ↦
    absurd ((h.symm ▸ hτ_mem).2 0) (by decide)
  have hstab₀ : IsSubgroupOn G mul id inv stab₀ := isSubgroupOn_permStabilizer (Fin 3) 0
  have hstab₀_not_norm : ¬ IsNormalSubgroupOn G mul id inv stab₀ := by
    intro hN
    let σ₀ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
    have hσ₀ : (⇑σ₀ : Fin 3 → Fin 3) ∈ stab₀ :=
      ⟨mem_permSet_iff.mpr σ₀.bijective, by decide⟩
    have h0 := (hN.conj_mem hτ_mem hσ₀).2
    change inv (⇑τ) (σ₀ (τ 0)) = 0 at h0
    have hτ_inv : inv (⇑τ) = ⇑τ := by
      have hτ_sq : mul (⇑τ) (⇑τ) = id := funext fun x ↦ by fin_cases x <;> decide
      exact (u.eq_inv_of_mul_eq_one_right hτ_mem hτ_mem hτ_sq).symm
    rw [hτ_inv] at h0
    exact absurd h0 (by decide)
  have hQ_grp := hA₃_norm.isSubsetGroup_quotientGroupSet u
  have hQ_card : Nat.card ↥(quotientGroupSet G mul A₃) = 2 := card_quotient_permShift3
  have hN_part : ∀ hN : IsNormalSubgroupOn G mul id inv A₃,
      let _ : Group ↥G := u.toGroup
      let _ : Group ↥(quotientGroupSet G mul A₃) := (hN.isSubsetGroup_quotientGroupSet u).toGroup
      let _ : (hN.toIsSubgroupOn.toSubgroup u).Normal := hN.normal_toSubgroup u
      Function.Bijective (hN.quotientGroupSetMulEquiv u) ∧
        Nat.card (↥G ⧸ hN.toIsSubgroupOn.toSubgroup u) = 2 ∧
        (hN.correspondenceOrderIso u ⟨A₃, hN.toIsSubgroupOn, Set.Subset.rfl⟩).1 =
          {leftCoset mul id A₃} ∧
        (hN.correspondenceOrderIso u ⟨G, isSubgroupOn_self u, hN.toIsSubgroupOn.subset⟩).1 =
          quotientGroupSet G mul A₃ := fun hN ↦ by
    let _ : Group ↥G := u.toGroup
    let _ : Group ↥(quotientGroupSet G mul A₃) := (hN.isSubsetGroup_quotientGroupSet u).toGroup
    let _ : (hN.toIsSubgroupOn.toSubgroup u).Normal := hN.normal_toSubgroup u
    refine ⟨(hN.quotientGroupSetMulEquiv u).bijective, ?_, ?_, rfl⟩
    · rw [← Nat.card_congr (hN.quotientGroupSetMulEquiv u).toEquiv]
      exact hQ_card
    · ext X
      rw [Set.mem_singleton_iff]
      change X ∈ quotientGroupSet A₃ mul A₃ ↔ X = leftCoset mul id A₃
      rw [mem_quotientGroupSet_iff]
      constructor
      · rintro ⟨a, haA, rfl⟩
        rw [(hN.toIsSubgroupOn.leftCoset_eq_self_iff u (hN.toIsSubgroupOn.subset haA)).mpr haA,
          one_leftCoset u hN.toIsSubgroupOn.subset]
      · rintro rfl
        exact ⟨id, hN.toIsSubgroupOn.one_mem, rfl⟩
  have hmZ_sub : mZSet 6 ⊆ mZSet 2 := fun _ ⟨n, hn⟩ ↦ ⟨3 * n, by omega⟩
  have hm6_norm := isNormalSubgroupOn_mZSet 6
  have hm2_sub := isSubgroupOn_mZSet 2
  have hz26_sub :=
    (hm6_norm.correspondence_forward isTypeAbelianGroup_int.1.isSubsetGroup_univ hm2_sub
      hmZ_sub).2
  have hz26_ne_one :
      quotientGroupSet (mZSet 2) (· + ·) (mZSet 6) ≠ {leftCoset (· + ·) 0 (mZSet 6)} := by
    intro heq
    have hmem : leftCoset (· + ·) 2 (mZSet 6) ∈ quotientGroupSet (mZSet 2) (· + ·) (mZSet 6) :=
      ⟨2, ⟨1, rfl⟩, rfl⟩
    rw [heq, Set.mem_singleton_iff] at hmem
    have h2 : (2 : ℤ) ∈ leftCoset (· + ·) 2 (mZSet 6) := ⟨0, ⟨0, rfl⟩, rfl⟩
    rw [hmem, mem_leftCoset_iff] at h2
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h2
    omega
  have hz26_ne_top : quotientGroupSet (mZSet 2) (· + ·) (mZSet 6) ≠ zmodSet 6 := by
    intro heq
    have hmem : leftCoset (· + ·) 1 (mZSet 6) ∈ zmodSet 6 := mem_zmodSet_iff.mpr ⟨1, rfl⟩
    rw [← heq, mem_quotientGroupSet_iff] at hmem
    obtain ⟨b, ⟨k, rfl⟩, hcos⟩ := hmem
    have h1 : (1 : ℤ) ∈ leftCoset (· + ·) 1 (mZSet 6) := ⟨0, ⟨0, rfl⟩, rfl⟩
    rw [hcos, mem_leftCoset_iff] at h1
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h1
    omega
  have hz6_grp := isSubsetGroup_zmodSet 6
  have hz6_equiv :
      let _ : Group ↥(zmodSet 6) := (isSubsetGroup_zmodSet 6).toGroup
      Function.Bijective (zmodSetMulEquivZMod 6) ∧
        zmodSetMulEquivZMod 6 ⟨leftCoset (· + ·) 2 (mZSet 6), mem_zmodSet_iff.mpr ⟨2, rfl⟩⟩ =
          Multiplicative.ofAdd (2 : ZMod 6) := by
    let _ : Group ↥(zmodSet 6) := (isSubsetGroup_zmodSet 6).toGroup
    exact ⟨(zmodSetMulEquivZMod 6).bijective, zmodSetMulEquivZMod_apply_leftCoset 6 2⟩
  have hz6_card : Nat.card ↥(zmodSet 6) = 6 := by
    let _ : Group ↥(zmodSet 6) := (isSubsetGroup_zmodSet 6).toGroup
    rw [Nat.card_congr (zmodSetMulEquivZMod 6).toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod]
    rfl
  exact ⟨hA₃_norm, hA₃_ne_one, hA₃_ne_G, hstab₀, hstab₀_not_norm, hQ_grp, hQ_card, hN_part,
    hmZ_sub, hm6_norm, hm2_sub, hz26_sub, hz26_ne_one, hz26_ne_top, hz6_grp, hz6_equiv, hz6_card⟩

end Papers.arxiv_2102_09125
