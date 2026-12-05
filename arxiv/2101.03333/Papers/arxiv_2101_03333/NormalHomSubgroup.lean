module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_2101_03333.HomGroupHom

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Normal Hom-subgroups, Centralizers, and Normalizers

Formalization of normal Hom-subgroups, the center normality lemma, centralizers, and normalizers
from Section 3.1 of Basdouri, Chouaibi, Makhlouf, and Peyghan,
*Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 1887–2011).

## Main declarations

- `HomSubgroup.leftCoset`, `HomSubgroup.rightCoset`, `HomSubgroup.IsNormal`,
  `IsNormalHomSubgroup`: left and right cosets and normal Hom-subgroups (`\label{AB1}`).
- `HomSubgroup.IsTwistSurjective`, `IsTwistSurjectiveHomSubgroup`,
  `HomSubgroup.toCompatSubgroup`: twist-surjectivity `α(H) = H`, automatic for finite
  Hom-subgroups of regular Hom-groups, and the subgroup bridge to `RegularCompatGroup G`.
- `HomSubgroup.isNormal_iff_conj_eq_twist_sq`, `HomSubgroup.isNormal_iff_conj_mem`
  (`\label{AB2}`): exact characterization of normality and conjugation criterion under `α(H) = H`.
- `HomGroup.center_isNormal`, `HomSubgroup.centralizerSet`, `HomSubgroup.normalizerSet`,
  `HomSubgroup.centralizer`, `HomSubgroup.normalizer`,
  `HomSubgroup.centralizerInNormalizer_isNormal`: normality of `Z(G)`, centralizers, normalizers,
  and `C_G(H) ⊴ N_G(H)`.

## Source correspondence

- Section 3.1 (lines 1889–2011): `HomSubgroup.IsNormal` (`\label{AB1}`),
  `HomSubgroup.isNormal_iff_conj_eq_twist_sq` and `HomSubgroup.isNormal_iff_conj_mem`
  (`\label{AB2}`), `HomGroup.center_isNormal`, `HomSubgroup.centralizerSet`,
  `HomSubgroup.normalizerSet`, `HomSubgroup.centralizer`, `HomSubgroup.normalizer`, and
  `HomSubgroup.centralizerInNormalizer_isNormal`.

## Formalization notes

- Lemma `\label{AB2}` (lines 1897–1902): the forward implication `H ⊴ G → ∀ g, ∀ h ∈ H,
  (g * h) * α(g⁻¹) ∈ H` holds unconditionally in any regular Hom-group, whereas the converse
  requires `α(H) = H`; without `α(H) = H`, the exact equivalence is
  `H ⊴ G ↔ ∀ g, ∀ h ∈ H, ∃ h' ∈ H, (g * h) * α(g⁻¹) = α²(h')`.
- Lemma (lines 1937–1939): closure of `C_G(H)` and `N_G(H)` under `1 * g = α(g)` requires
  `α(H) = H`, and for infinite `H` the one-sided normalizer set needs two-sided symmetry
  `g ∈ N_G(H) ∧ g⁻¹ ∈ N_G(H)` to be closed under inversion.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u

section CosetsAndNormality

namespace HomSubgroup

variable {G : Type u} [HomGroup G]

instance : PartialOrder (HomSubgroup G) :=
  PartialOrder.ofSetLike (HomSubgroup G)

/-- Left coset `gH = {g * h | h ∈ H}` of a Hom-subgroup `H` in `G`. -/
@[expose] def leftCoset (H : HomSubgroup G) (g : G) : Set G :=
  {x : G | ∃ h ∈ H, g * h = x}

theorem leftCoset_def (H : HomSubgroup G) (g : G) :
    H.leftCoset g = {x : G | ∃ h ∈ H, g * h = x} := rfl

@[simp]
theorem mem_leftCoset_iff (H : HomSubgroup G) (g x : G) :
    x ∈ H.leftCoset g ↔ ∃ h ∈ H, g * h = x := Iff.rfl

/-- Right multiplication of `g` by any `h ∈ H` belongs to `H.leftCoset g`. -/
theorem mul_mem_leftCoset (H : HomSubgroup G) (g : G) {h : G} (hh : h ∈ H) :
    g * h ∈ H.leftCoset g := ⟨h, hh, rfl⟩

/-- The element `twist g = g * 1` belongs to `H.leftCoset g`. -/
theorem twist_mem_leftCoset (H : HomSubgroup G) (g : G) :
    HomGroup.twist g ∈ H.leftCoset g := ⟨1, H.one_mem, HomGroup.mul_one_eq g⟩

/-- Right coset `Hg = {h * g | h ∈ H}` of a Hom-subgroup `H` in `G`. -/
@[expose] def rightCoset (H : HomSubgroup G) (g : G) : Set G :=
  {x : G | ∃ h ∈ H, h * g = x}

theorem rightCoset_def (H : HomSubgroup G) (g : G) :
    H.rightCoset g = {x : G | ∃ h ∈ H, h * g = x} := rfl

@[simp]
theorem mem_rightCoset_iff (H : HomSubgroup G) (g x : G) :
    x ∈ H.rightCoset g ↔ ∃ h ∈ H, h * g = x := Iff.rfl

/-- Left multiplication of `g` by any `h ∈ H` belongs to `H.rightCoset g`. -/
theorem mul_mem_rightCoset (H : HomSubgroup G) (g : G) {h : G} (hh : h ∈ H) :
    h * g ∈ H.rightCoset g := ⟨h, hh, rfl⟩

/-- The element `twist g = 1 * g` belongs to `H.rightCoset g`. -/
theorem twist_mem_rightCoset (H : HomSubgroup G) (g : G) :
    HomGroup.twist g ∈ H.rightCoset g := ⟨1, H.one_mem, HomGroup.one_mul_eq g⟩

/-- A Hom-subgroup `H` of `G` is normal (`H ⊴ G`) if `gH = Hg` for every `g : G`. -/
@[expose] def IsNormal (H : HomSubgroup G) : Prop :=
  ∀ g : G, H.leftCoset g = H.rightCoset g

theorem isNormal_def (H : HomSubgroup G) :
    H.IsNormal = ∀ g : G, H.leftCoset g = H.rightCoset g := rfl

@[simp]
theorem isNormal_iff (H : HomSubgroup G) :
    H.IsNormal ↔ ∀ g : G, H.leftCoset g = H.rightCoset g := Iff.rfl

/-- Twist-surjectivity of a Hom-subgroup `H` (`α(H) = H`): every element of `H` is the twist of
some element of `H`. -/
@[expose] def IsTwistSurjective (H : HomSubgroup G) : Prop :=
  ∀ h ∈ H, ∃ h' ∈ H, HomGroup.twist h' = h

theorem isTwistSurjective_def (H : HomSubgroup G) :
    H.IsTwistSurjective = ∀ h ∈ H, ∃ h' ∈ H, HomGroup.twist h' = h := rfl

@[simp]
theorem isTwistSurjective_iff (H : HomSubgroup G) :
    H.IsTwistSurjective ↔ ∀ h ∈ H, ∃ h' ∈ H, HomGroup.twist h' = h := Iff.rfl

/-- Twist-surjectivity is equivalent to the set equality `twist '' H = H`. -/
theorem isTwistSurjective_iff_image_eq (H : HomSubgroup G) :
    H.IsTwistSurjective ↔ HomGroup.twist '' (H : Set G) = (H : Set G) := by
  refine ⟨fun hH => Set.Subset.antisymm ?_ fun h hh => hH h hh, fun heq h hh => ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact H.twist_mem hh
  · rw [← SetLike.mem_coe, ← heq] at hh
    exact hh

end HomSubgroup

/-- Typeclass asserting that a Hom-subgroup `H` is normal in `G`. -/
class IsNormalHomSubgroup {G : Type u} [HomGroup G] (H : HomSubgroup G) : Prop where
  /-- Proof that every left coset of `H` equals the corresponding right coset. -/
  isNormal : H.IsNormal

/-- Typeclass asserting that a Hom-subgroup `H` satisfies `α(H) = H`. -/
class IsTwistSurjectiveHomSubgroup {G : Type u} [HomGroup G] (H : HomSubgroup G) : Prop where
  /-- Proof that `twist` maps `H` onto `H`. -/
  isTwistSurjective : H.IsTwistSurjective

namespace HomSubgroup

variable {G : Type u} [HomGroup G]

/-- Package `H.IsNormal` as an `IsNormalHomSubgroup H` instance. -/
theorem IsNormal.isNormalHomSubgroup {H : HomSubgroup G} (h : H.IsNormal) :
    IsNormalHomSubgroup H := ⟨h⟩

/-- Package `H.IsTwistSurjective` as an `IsTwistSurjectiveHomSubgroup H` instance. -/
theorem IsTwistSurjective.isTwistSurjectiveHomSubgroup {H : HomSubgroup G}
    (h : H.IsTwistSurjective) : IsTwistSurjectiveHomSubgroup H := ⟨h⟩

section RegularBasic

variable [IsRegularHomGroup G]

/-- In a regular Hom-group `G`, `H.IsTwistSurjective` holds iff `H` is closed under
`(twistEquiv G).symm`. -/
theorem isTwistSurjective_iff_twistEquiv_symm_mem (H : HomSubgroup G) :
    H.IsTwistSurjective ↔ ∀ h ∈ H, (HomGroup.twistEquiv G).symm h ∈ H := by
  refine ⟨fun hH h hh => ?_, fun hsymm h hh =>
    ⟨(HomGroup.twistEquiv G).symm h, hsymm h hh, HomGroup.twist_twistEquiv_symm h⟩⟩
  obtain ⟨h', hh', rfl⟩ := hH h hh
  simpa using hh'

/-- Closure of a twist-surjective Hom-subgroup under `(twistEquiv G).symm`. -/
theorem IsTwistSurjective.twistEquiv_symm_mem {H : HomSubgroup G}
    (hH : H.IsTwistSurjective) {h : G} (hh : h ∈ H) :
    (HomGroup.twistEquiv G).symm h ∈ H :=
  (H.isTwistSurjective_iff_twistEquiv_symm_mem.mp hH) h hh

/-- Closure of a twist-surjective Hom-subgroup under arbitrary iterates of
`(twistEquiv G).symm`. -/
theorem IsTwistSurjective.iterate_twistEquiv_symm_mem {H : HomSubgroup G}
    (hH : H.IsTwistSurjective) {h : G} (hh : h ∈ H) (k : ℕ) :
    ((HomGroup.twistEquiv G).symm)^[k] h ∈ H := by
  induction k with
  | zero => exact hh
  | succ k ih => rw [Function.iterate_succ_apply']; exact hH.twistEquiv_symm_mem ih

/-- A Hom-subgroup `H` of a regular Hom-group `G` is itself a regular Hom-group iff
`H.IsTwistSurjective` holds. -/
theorem isRegularHomGroup_iff_isTwistSurjective (H : HomSubgroup G) :
    IsRegularHomGroup H ↔ H.IsTwistSurjective := by
  constructor
  · intro hreg h hh
    obtain ⟨⟨h', hh'⟩, heq⟩ := hreg.bijective_twist.2 ⟨h, hh⟩
    exact ⟨h', hh', congrArg Subtype.val heq⟩
  · intro hH
    refine ⟨⟨fun a b hab => Subtype.ext (HomGroup.twist_injective (congrArg Subtype.val hab)),
      fun ⟨h, hh⟩ => ?_⟩⟩
    obtain ⟨h', hh', rfl⟩ := hH h hh
    exact ⟨⟨h', hh'⟩, rfl⟩

/-- Any twist-surjective Hom-subgroup of a regular Hom-group is a regular Hom-group. -/
theorem IsTwistSurjective.isRegularHomGroup {H : HomSubgroup G}
    (hH : H.IsTwistSurjective) : IsRegularHomGroup H :=
  H.isRegularHomGroup_iff_isTwistSurjective.mpr hH

instance (H : HomSubgroup G) [hH : IsTwistSurjectiveHomSubgroup H] : IsRegularHomGroup H :=
  hH.isTwistSurjective.isRegularHomGroup

/-- Every finite Hom-subgroup of a regular Hom-group automatically satisfies `α(H) = H`. -/
theorem isTwistSurjective_of_finite (H : HomSubgroup G) [Finite H] : H.IsTwistSurjective := by
  rw [← H.isRegularHomGroup_iff_isTwistSurjective]
  have hinj : Injective (HomGroup.twist (G := H)) := fun a b hab =>
    Subtype.ext (HomGroup.twist_injective (congrArg Subtype.val hab))
  exact ⟨⟨hinj, Finite.surjective_of_injective hinj⟩⟩

/-- In a finite regular Hom-group, every Hom-subgroup satisfies `α(H) = H`. -/
theorem isTwistSurjective_of_finite_ambient [Finite G] (H : HomSubgroup G) :
    H.IsTwistSurjective := by
  let _ : Finite H := Finite.of_injective Subtype.val Subtype.val_injective
  exact H.isTwistSurjective_of_finite

instance (H : HomSubgroup G) [Finite H] : IsTwistSurjectiveHomSubgroup H :=
  ⟨H.isTwistSurjective_of_finite⟩

/-- The trivial Hom-subgroup `⊥ = {1}` of a regular Hom-group is twist-surjective. -/
theorem bot_isTwistSurjective : (⊥ : HomSubgroup G).IsTwistSurjective := by
  rintro h rfl; exact ⟨1, rfl, HomGroup.map_one_twist⟩

/-- The trivial Hom-subgroup `⊥ = {1}` of a regular Hom-group is normal. -/
theorem bot_isNormal : (⊥ : HomSubgroup G).IsNormal := fun g => by
  ext x; simp [HomGroup.mul_one_eq, HomGroup.one_mul_eq]

instance : IsTwistSurjectiveHomSubgroup (⊥ : HomSubgroup G) := ⟨bot_isTwistSurjective⟩
instance : IsNormalHomSubgroup (⊥ : HomSubgroup G) := ⟨bot_isNormal⟩

/-- The improper Hom-subgroup `⊤` of a regular Hom-group is twist-surjective. -/
theorem top_isTwistSurjective : (⊤ : HomSubgroup G).IsTwistSurjective := fun h _ =>
  ⟨(HomGroup.twistEquiv G).symm h, trivial, HomGroup.twist_twistEquiv_symm h⟩

/-- Sufficient condition for normality in a regular Hom-group: if `gH ⊆ Hg` for every `g : G`,
then `gH = Hg` for every `g : G` by applying the hypothesis to `g⁻¹` and inverting. -/
theorem isNormal_of_leftCoset_subset_rightCoset {H : HomSubgroup G}
    (hsub : ∀ g : G, H.leftCoset g ⊆ H.rightCoset g) : H.IsNormal := by
  intro g
  refine Set.Subset.antisymm (hsub g) ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨k, hk, hkg⟩ := hsub g⁻¹ ⟨h⁻¹, H.inv_mem hh, rfl⟩
  exact ⟨k⁻¹, H.inv_mem hk, by simpa [HomGroup.mul_inv_rev_eq] using congrArg Inv.inv hkg⟩

/-- The improper Hom-subgroup `⊤` of a regular Hom-group is normal. -/
theorem top_isNormal : (⊤ : HomSubgroup G).IsNormal := by
  refine isNormal_of_leftCoset_subset_rightCoset fun g => ?_
  rintro _ ⟨h, -, rfl⟩
  let u : RegularCompatGroup G :=
    (RegularCompatGroup.twistMulEquiv G).symm ⟨g * h⟩ * (⟨g⟩ : RegularCompatGroup G)⁻¹
  refine ⟨u.val, trivial, ?_⟩
  rw [RegularCompatGroup.hom_mul_eq u ⟨g⟩]
  simp [u]

instance : IsTwistSurjectiveHomSubgroup (⊤ : HomSubgroup G) := ⟨top_isTwistSurjective⟩
instance : IsNormalHomSubgroup (⊤ : HomSubgroup G) := ⟨top_isNormal⟩

/-- Hom-conjugation `(g * x) * twist g⁻¹` in a regular Hom-group equals `twist^[2]` applied to
ordinary conjugation `⟨g⟩ * ⟨x⟩ * ⟨g⟩⁻¹` in `RegularCompatGroup G`. -/
theorem homConj_eq_twist_sq_compatConj (g x : G) :
    (g * x) * HomGroup.twist g⁻¹ =
      HomGroup.twist^[2] ((⟨g⟩ : RegularCompatGroup G) * ⟨x⟩ * (⟨g⟩)⁻¹).val := by
  have hgx : (⟨g * x⟩ : RegularCompatGroup G) =
      RegularCompatGroup.twistMulEquiv G (⟨g⟩ * ⟨x⟩) := by
    ext; exact RegularCompatGroup.hom_mul_eq ⟨g⟩ ⟨x⟩
  have hginv : (⟨HomGroup.twist g⁻¹⟩ : RegularCompatGroup G) =
      RegularCompatGroup.twistMulEquiv G ((⟨g⟩ : RegularCompatGroup G)⁻¹) := rfl
  rw [RegularCompatGroup.hom_mul_eq ⟨g * x⟩ ⟨HomGroup.twist g⁻¹⟩, hgx, hginv, ← map_mul]
  rfl

/-- Any twist-surjective Hom-subgroup `H` of a regular Hom-group `G` forms an ordinary subgroup of
`RegularCompatGroup G` with the same underlying carrier. -/
@[expose] noncomputable def toCompatSubgroup (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    Subgroup (RegularCompatGroup G) where
  carrier := {x : RegularCompatGroup G | x.val ∈ H}
  one_mem' := H.one_mem
  mul_mem' {x y} hx hy := by
    change (HomGroup.twistEquiv G).symm (x.val * y.val) ∈ H
    exact hH.twistEquiv_symm_mem (H.mul_mem hx hy)
  inv_mem' {x} hx := H.inv_mem hx

@[simp]
theorem mem_toCompatSubgroup {H : HomSubgroup G} (hH : H.IsTwistSurjective)
    (x : RegularCompatGroup G) :
    x ∈ H.toCompatSubgroup hH ↔ x.val ∈ H := Iff.rfl

/-- Unconditional forward implication: if `H` is normal in a regular Hom-group `G`, then for all
`g : G` and `h ∈ H` there exists `h' ∈ H` with `(g * h) * twist g⁻¹ = twist^[2] h'`. -/
theorem conj_eq_twist_sq_of_isNormal {H : HomSubgroup G} (hN : H.IsNormal)
    (g : G) {h : G} (hh : h ∈ H) :
    ∃ h' ∈ H, (g * h) * HomGroup.twist g⁻¹ = HomGroup.twist^[2] h' := by
  have hmem : g * h ∈ H.rightCoset g := hN g ▸ H.mul_mem_leftCoset g hh
  obtain ⟨h', hh', heq⟩ := hmem
  refine ⟨h', hh', ?_⟩
  rw [← heq, ← HomGroup.mul_hom_assoc_eq, HomGroup.mul_inv_self, HomGroup.mul_one_eq]
  rfl

/-- Unconditional forward conjugation closure: if `H` is normal in a regular Hom-group `G`, then
`(g * h) * twist g⁻¹ ∈ H` for all `g : G` and `h ∈ H`. -/
theorem conj_mem_of_isNormal {H : HomSubgroup G} (hN : H.IsNormal)
    (g : G) {h : G} (hh : h ∈ H) : (g * h) * HomGroup.twist g⁻¹ ∈ H := by
  obtain ⟨h', hh', heq⟩ := H.conj_eq_twist_sq_of_isNormal hN g hh
  exact heq ▸ H.iterate_twist_mem hh' 2

/-- Unconditional characterization of normality in a regular Hom-group: `H.IsNormal` holds iff
every Hom-conjugate `(g * h) * twist g⁻¹` (`h ∈ H`) lies in `twist^[2] '' H`. -/
theorem isNormal_iff_conj_eq_twist_sq (H : HomSubgroup G) :
    H.IsNormal ↔
      ∀ g : G, ∀ h ∈ H, ∃ h' ∈ H, (g * h) * HomGroup.twist g⁻¹ = HomGroup.twist^[2] h' := by
  refine ⟨fun hN g h hh => H.conj_eq_twist_sq_of_isNormal hN g hh, fun hconj => ?_⟩
  refine isNormal_of_leftCoset_subset_rightCoset fun g => ?_
  rintro _ ⟨h, hh, rfl⟩
  obtain ⟨h', hh', heq⟩ := hconj g h hh
  refine ⟨h', hh', HomGroup.iterate_twist_injective 2 ?_⟩
  have hmul := congrArg (fun z => z * HomGroup.twist^[2] g) heq
  have hL : ((g * h) * HomGroup.twist g⁻¹) * HomGroup.twist^[2] g =
      HomGroup.twist^[2] (g * h) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, ← HomGroup.mul_hom_assoc_eq,
      ← HomGroup.map_mul_twist, HomGroup.inv_mul_self, HomGroup.map_one_twist, HomGroup.mul_one_eq]
    rfl
  rw [hL, ← HomGroup.iterate_twist_mul] at hmul
  exact hmul.symm

/-- Conjugation criterion for normality under `α(H) = H`: when `H.IsTwistSurjective`, `H.IsNormal`
holds iff `(g * h) * twist g⁻¹ ∈ H` for all `g : G` and `h ∈ H`. -/
theorem isNormal_iff_conj_mem {H : HomSubgroup G} (hH : H.IsTwistSurjective) :
    H.IsNormal ↔ ∀ g : G, ∀ h ∈ H, (g * h) * HomGroup.twist g⁻¹ ∈ H := by
  rw [H.isNormal_iff_conj_eq_twist_sq]
  refine ⟨fun h g x hx => ?_, fun h g x hx => ?_⟩
  · obtain ⟨h', hh', heq⟩ := h g x hx
    exact heq ▸ H.iterate_twist_mem hh' 2
  · refine ⟨((HomGroup.twistEquiv G).symm)^[2] ((g * x) * HomGroup.twist g⁻¹),
      hH.iterate_twistEquiv_symm_mem (h g x hx) 2, ?_⟩
    simp [Function.iterate_succ_apply']

/-- Under `H.IsTwistSurjective`, `H` is normal in `G` iff `H.toCompatSubgroup hH` is a normal
subgroup of `RegularCompatGroup G`. -/
theorem isNormal_iff_toCompatSubgroup_normal {H : HomSubgroup G} (hH : H.IsTwistSurjective) :
    H.IsNormal ↔ (H.toCompatSubgroup hH).Normal := by
  rw [H.isNormal_iff_conj_mem hH]
  refine ⟨fun hconj => ⟨fun x hx g => ?_⟩, fun hnorm g h hh => ?_⟩
  · have hmem := hconj g.val x.val hx
    rw [homConj_eq_twist_sq_compatConj] at hmem
    simpa [Function.iterate_succ_apply'] using hH.iterate_twistEquiv_symm_mem hmem 2
  · rw [homConj_eq_twist_sq_compatConj]
    exact H.iterate_twist_mem (hnorm.conj_mem ⟨h⟩ hh ⟨g⟩) 2

end RegularBasic

end HomSubgroup

/-- The center `Z(G)` of any regular Hom-group `G` is twist-surjective (`α(Z(G)) = Z(G)`). -/
theorem HomGroup.center_isTwistSurjective (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    (HomGroup.center G).IsTwistSurjective := by
  rw [HomSubgroup.isTwistSurjective_iff_twistEquiv_symm_mem]
  intro h hh x
  apply HomGroup.twist_injective
  calc
    HomGroup.twist ((HomGroup.twistEquiv G).symm h * x)
        = h * HomGroup.twist x := by simp
    _ = HomGroup.twist x * h := HomGroup.mem_center.mp hh (HomGroup.twist x)
    _ = HomGroup.twist (x * (HomGroup.twistEquiv G).symm h) := by simp

/-- The center `Z(G)` of any regular Hom-group `G` is a normal Hom-subgroup, satisfying
`(g * h) * twist g⁻¹ = twist^[2] h ∈ Z(G)` for every `g : G` and `h ∈ Z(G)`. -/
theorem HomGroup.center_isNormal (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    (HomGroup.center G).IsNormal := fun g => by
  ext x
  simp only [HomSubgroup.mem_leftCoset_iff, HomSubgroup.mem_rightCoset_iff]
  exact ⟨fun ⟨h, hh, hgh⟩ => ⟨h, hh, (HomGroup.mem_center.mp hh g).trans hgh⟩,
    fun ⟨h, hh, hhg⟩ => ⟨h, hh, (HomGroup.mem_center.mp hh g).symm.trans hhg⟩⟩

instance (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    IsTwistSurjectiveHomSubgroup (HomGroup.center G) :=
  ⟨HomGroup.center_isTwistSurjective G⟩

instance (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    IsNormalHomSubgroup (HomGroup.center G) :=
  ⟨HomGroup.center_isNormal G⟩

end CosetsAndNormality

section CentralizerAndNormalizer

namespace HomSubgroup

variable {G : Type u} [HomGroup G]

/-- The centralizer set `C_G(H) = {g ∈ G | ∀ h ∈ H, (g * h) * twist g⁻¹ = twist^[2] h}`. -/
@[expose] def centralizerSet (H : HomSubgroup G) : Set G :=
  {g : G | ∀ h ∈ H, (g * h) * HomGroup.twist g⁻¹ = HomGroup.twist^[2] h}

theorem centralizerSet_def (H : HomSubgroup G) :
    H.centralizerSet =
      {g : G | ∀ h ∈ H, (g * h) * HomGroup.twist g⁻¹ = HomGroup.twist^[2] h} := rfl

@[simp]
theorem mem_centralizerSet_iff (H : HomSubgroup G) (g : G) :
    g ∈ H.centralizerSet ↔
      ∀ h ∈ H, (g * h) * HomGroup.twist g⁻¹ = HomGroup.twist^[2] h := Iff.rfl

/-- The one-sided normalizer set `N_G(H) = {g ∈ G | ∀ h ∈ H, (g * h) * twist g⁻¹ ∈ H}`. -/
@[expose] def normalizerSet (H : HomSubgroup G) : Set G :=
  {g : G | ∀ h ∈ H, (g * h) * HomGroup.twist g⁻¹ ∈ H}

theorem normalizerSet_def (H : HomSubgroup G) :
    H.normalizerSet = {g : G | ∀ h ∈ H, (g * h) * HomGroup.twist g⁻¹ ∈ H} := rfl

@[simp]
theorem mem_normalizerSet_iff (H : HomSubgroup G) (g : G) :
    g ∈ H.normalizerSet ↔ ∀ h ∈ H, (g * h) * HomGroup.twist g⁻¹ ∈ H := Iff.rfl

section Regular

variable [IsRegularHomGroup G]

private lemma compat_mul_eq_twistMulEquiv {a b : G} :
    (⟨a * b⟩ : RegularCompatGroup G) = RegularCompatGroup.twistMulEquiv G (⟨a⟩ * ⟨b⟩) := by
  ext; exact RegularCompatGroup.hom_mul_eq ⟨a⟩ ⟨b⟩

private lemma compat_mk_mul_inv_eq {a b : G} :
    (⟨(a * b)⁻¹⟩ : RegularCompatGroup G) =
      RegularCompatGroup.twistMulEquiv G ((⟨b⟩ : RegularCompatGroup G)⁻¹ * (⟨a⟩)⁻¹) := by
  change (⟨a * b⟩ : RegularCompatGroup G)⁻¹ = _
  rw [compat_mul_eq_twistMulEquiv, ← map_inv, mul_inv_rev]

private lemma twistMulEquiv_mk_symm (x : G) :
    RegularCompatGroup.twistMulEquiv G ⟨(HomGroup.twistEquiv G).symm x⟩ = ⟨x⟩ := by
  ext; simp

private lemma twistMulEquiv_symm_mk_twist (x : G) :
    (RegularCompatGroup.twistMulEquiv G).symm ⟨HomGroup.twist x⟩ = ⟨x⟩ := by
  ext; simp

/-- In `RegularCompatGroup G`, `g ∈ H.centralizerSet` iff `⟨g⟩` commutes with `⟨h⟩` for every
`h ∈ H`. -/
theorem mem_centralizerSet_iff_compat_comm (H : HomSubgroup G) (g : G) :
    g ∈ H.centralizerSet ↔
      ∀ h ∈ H, (⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ = ⟨h⟩ * ⟨g⟩ := by
  simp only [mem_centralizerSet_iff, homConj_eq_twist_sq_compatConj]
  refine ⟨fun hg h hh => ?_, fun hg h hh => ?_⟩
  · have h2 : (⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⟩)⁻¹ = ⟨h⟩ :=
      RegularCompatGroup.ext (HomGroup.iterate_twist_injective 2 (hg h hh))
    exact mul_inv_eq_iff_eq_mul.mp h2
  · have h2 : (⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⟩)⁻¹ = ⟨h⟩ :=
      mul_inv_eq_iff_eq_mul.mpr (hg h hh)
    rw [congrArg RegularCompatGroup.val h2]

/-- Under `α(H) = H`, the centralizer `C_G(H)` is a Hom-subgroup of `G`. -/
@[expose] def centralizer (H : HomSubgroup G) (hH : H.IsTwistSurjective) : HomSubgroup G where
  carrier := H.centralizerSet
  one_mem' := by
    rw [mem_centralizerSet_iff_compat_comm]
    intro h _
    change (1 : RegularCompatGroup G) * ⟨h⟩ = ⟨h⟩ * 1
    simp
  mul_mem' {a b} ha hb := by
    rw [mem_centralizerSet_iff_compat_comm] at ha hb ⊢
    intro h hh
    have hh' : (HomGroup.twistEquiv G).symm h ∈ H := hH.twistEquiv_symm_mem hh
    have hcomm :
        ((⟨a⟩ : RegularCompatGroup G) * ⟨b⟩) * ⟨(HomGroup.twistEquiv G).symm h⟩ =
          ⟨(HomGroup.twistEquiv G).symm h⟩ * (⟨a⟩ * ⟨b⟩) := by
      rw [mul_assoc, hb _ hh', ← mul_assoc, ha _ hh', mul_assoc]
    have htw := congrArg (RegularCompatGroup.twistMulEquiv G) hcomm
    rw [map_mul (RegularCompatGroup.twistMulEquiv G) ((⟨a⟩ : RegularCompatGroup G) * ⟨b⟩),
      map_mul (RegularCompatGroup.twistMulEquiv G) _ ((⟨a⟩ : RegularCompatGroup G) * ⟨b⟩),
      ← compat_mul_eq_twistMulEquiv, twistMulEquiv_mk_symm] at htw
    exact htw
  inv_mem' {a} ha := by
    rw [mem_centralizerSet_iff_compat_comm] at ha ⊢
    intro h hh
    change (⟨a⟩ : RegularCompatGroup G)⁻¹ * ⟨h⟩ = ⟨h⟩ * (⟨a⟩ : RegularCompatGroup G)⁻¹
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha h hh, mul_assoc, mul_inv_cancel, mul_one]

@[simp]
theorem coe_centralizer (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    ((H.centralizer hH : HomSubgroup G) : Set G) = H.centralizerSet := rfl

@[simp]
theorem mem_centralizer_iff (H : HomSubgroup G) (hH : H.IsTwistSurjective) (g : G) :
    g ∈ H.centralizer hH ↔
      ∀ h ∈ H, (g * h) * HomGroup.twist g⁻¹ = HomGroup.twist^[2] h := Iff.rfl

/-- Under `α(H) = H`, `H.centralizer hH` is itself twist-surjective. -/
theorem centralizer_isTwistSurjective (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    (H.centralizer hH).IsTwistSurjective := by
  rw [isTwistSurjective_iff_twistEquiv_symm_mem]
  intro g hg
  change (HomGroup.twistEquiv G).symm g ∈ H.centralizerSet
  change g ∈ H.centralizerSet at hg
  rw [mem_centralizerSet_iff_compat_comm] at hg ⊢
  intro h hh
  have htw : (⟨g⟩ : RegularCompatGroup G) * ⟨HomGroup.twist h⟩ = ⟨HomGroup.twist h⟩ * ⟨g⟩ :=
    hg (HomGroup.twist h) (H.twist_mem hh)
  have hsym := congrArg (RegularCompatGroup.twistMulEquiv G).symm htw
  rw [map_mul, map_mul, twistMulEquiv_symm_mk_twist] at hsym
  exact hsym

instance (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    IsTwistSurjectiveHomSubgroup (H.centralizer hH) :=
  ⟨H.centralizer_isTwistSurjective hH⟩

/-- Under `α(H) = H`, `g ∈ H.normalizerSet` iff `⟨g⟩ * ⟨h⟩ * ⟨g⟩⁻¹ ∈ H` in `RegularCompatGroup G`
for every `h ∈ H`. -/
theorem mem_normalizerSet_iff_compat_conj (H : HomSubgroup G) (hH : H.IsTwistSurjective) (g : G) :
    g ∈ H.normalizerSet ↔
      ∀ h ∈ H, ((⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⟩)⁻¹).val ∈ H := by
  simp only [mem_normalizerSet_iff, homConj_eq_twist_sq_compatConj]
  refine ⟨fun hg h hh => ?_, fun hg h hh => H.iterate_twist_mem (hg h hh) 2⟩
  simpa [Function.iterate_succ_apply'] using hH.iterate_twistEquiv_symm_mem (hg h hh) 2

private lemma compat_conj_mul {H : HomSubgroup G} {u v : RegularCompatGroup G}
    (hu : ∀ h ∈ H, (u * ⟨h⟩ * u⁻¹).val ∈ H)
    (hv : ∀ h ∈ H, (v * ⟨h⟩ * v⁻¹).val ∈ H) :
    ∀ h ∈ H, ((u * v) * ⟨h⟩ * (u * v)⁻¹).val ∈ H := fun h hh => by
  have heq : (u * v) * ⟨h⟩ * (u * v)⁻¹ = u * ⟨(v * ⟨h⟩ * v⁻¹).val⟩ * u⁻¹ := by
    change (u * v) * ⟨h⟩ * (u * v)⁻¹ = u * (v * ⟨h⟩ * v⁻¹) * u⁻¹
    simp only [mul_assoc, mul_inv_rev]
  rw [heq]
  exact hu _ (hv h hh)

private lemma compat_conj_twist {H : HomSubgroup G} (hH : H.IsTwistSurjective)
    {u : RegularCompatGroup G} (hu : ∀ h ∈ H, (u * ⟨h⟩ * u⁻¹).val ∈ H) :
    ∀ h ∈ H, ((RegularCompatGroup.twistMulEquiv G u) * ⟨h⟩ *
      (RegularCompatGroup.twistMulEquiv G u)⁻¹).val ∈ H := fun h hh => by
  have h1 : (u * ⟨(HomGroup.twistEquiv G).symm h⟩ * u⁻¹).val ∈ H :=
    hu _ (hH.twistEquiv_symm_mem hh)
  have heq : (RegularCompatGroup.twistMulEquiv G u) * ⟨h⟩ *
      (RegularCompatGroup.twistMulEquiv G u)⁻¹ =
      RegularCompatGroup.twistMulEquiv G (u * ⟨(HomGroup.twistEquiv G).symm h⟩ * u⁻¹) := by
    rw [← twistMulEquiv_mk_symm h, ← map_inv, ← map_mul, ← map_mul]
  rw [heq, RegularCompatGroup.val_twistMulEquiv]
  exact H.twist_mem h1

private lemma compat_conj_of_eq {H : HomSubgroup G} {u v : RegularCompatGroup G}
    (heq : u = v) (hv : ∀ h ∈ H, (v * ⟨h⟩ * v⁻¹).val ∈ H) :
    ∀ h ∈ H, (u * ⟨h⟩ * u⁻¹).val ∈ H := heq ▸ hv

/-- Under `α(H) = H`, the two-sided normalizer `{g ∈ G | g ∈ N_G(H) ∧ g⁻¹ ∈ N_G(H)}` is a
Hom-subgroup of `G` (coinciding with `H.normalizerSet` whenever `H` is finite, and characterizing
coset equality `gH = Hg`). -/
@[expose] def normalizer (H : HomSubgroup G) (hH : H.IsTwistSurjective) : HomSubgroup G where
  carrier := {g : G | g ∈ H.normalizerSet ∧ g⁻¹ ∈ H.normalizerSet}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, HomGroup.inv_one, and_self,
      mem_normalizerSet_iff_compat_conj H hH]
    intro h hh
    change ((1 : RegularCompatGroup G) * ⟨h⟩ * 1⁻¹).val ∈ H
    simpa using hh
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, mem_normalizerSet_iff_compat_conj H hH] at ha hb ⊢
    exact ⟨compat_conj_of_eq compat_mul_eq_twistMulEquiv
        (compat_conj_twist hH (compat_conj_mul ha.1 hb.1)),
      compat_conj_of_eq compat_mk_mul_inv_eq
        (compat_conj_twist hH (compat_conj_mul hb.2 ha.2))⟩
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, HomGroup.inv_inv] at ha ⊢
    exact ⟨ha.2, ha.1⟩

@[simp]
theorem mem_normalizer_iff (H : HomSubgroup G) (hH : H.IsTwistSurjective) (g : G) :
    g ∈ H.normalizer hH ↔ g ∈ H.normalizerSet ∧ g⁻¹ ∈ H.normalizerSet := Iff.rfl

/-- Under `α(H) = H`, `g ∈ H.normalizer hH` iff `gH = Hg`. -/
theorem mem_normalizer_iff_coset (H : HomSubgroup G) (hH : H.IsTwistSurjective) (g : G) :
    g ∈ H.normalizer hH ↔ H.leftCoset g = H.rightCoset g := by
  rw [mem_normalizer_iff, mem_normalizerSet_iff_compat_conj H hH,
    mem_normalizerSet_iff_compat_conj H hH]
  constructor
  · rintro ⟨hg, hginv⟩
    ext x
    simp only [mem_leftCoset_iff, mem_rightCoset_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨((⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⟩)⁻¹).val, hg h hh, ?_⟩
      rw [RegularCompatGroup.hom_mul_eq, RegularCompatGroup.hom_mul_eq ⟨g⟩ ⟨h⟩]
      simp [mul_assoc]
    · rintro ⟨h, hh, rfl⟩
      refine ⟨((⟨g⟩⁻¹ : RegularCompatGroup G) * ⟨h⟩ * ⟨g⟩).val, ?_, ?_⟩
      · simpa using hginv h hh
      · rw [RegularCompatGroup.hom_mul_eq ⟨g⟩, RegularCompatGroup.hom_mul_eq ⟨h⟩ ⟨g⟩]
        simp [mul_assoc]
  · intro hcoset
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · obtain ⟨h', hh', heq⟩ := hcoset ▸ H.mul_mem_leftCoset g hh
      rw [RegularCompatGroup.hom_mul_eq ⟨h'⟩ ⟨g⟩, RegularCompatGroup.hom_mul_eq ⟨g⟩ ⟨h⟩] at heq
      have hconj : (⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⟩)⁻¹ = ⟨h'⟩ :=
        mul_inv_eq_iff_eq_mul.mpr (RegularCompatGroup.ext (HomGroup.twist_injective heq)).symm
      simpa [hconj] using hh'
    · obtain ⟨h', hh', heq⟩ := hcoset.symm ▸ H.mul_mem_rightCoset g hh
      rw [RegularCompatGroup.hom_mul_eq ⟨g⟩ ⟨h'⟩, RegularCompatGroup.hom_mul_eq ⟨h⟩ ⟨g⟩] at heq
      have heq' : (⟨g⟩ : RegularCompatGroup G) * ⟨h'⟩ = ⟨h⟩ * ⟨g⟩ :=
        RegularCompatGroup.ext (HomGroup.twist_injective heq)
      have hginv : (⟨g⁻¹⟩ : RegularCompatGroup G) = (⟨g⟩)⁻¹ := rfl
      have hconj : (⟨g⁻¹⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⁻¹⟩)⁻¹ = ⟨h'⟩ := by
        rw [hginv, inv_inv, mul_assoc, ← heq', inv_mul_cancel_left]
      simpa [hconj] using hh'

/-- Under `α(H) = H`, `g ∈ H.normalizer hH` iff `h ∈ H ↔ (g * h) * twist g⁻¹ ∈ H` for all
`h : G`. -/
theorem mem_normalizer_iff_conj_iff (H : HomSubgroup G) (hH : H.IsTwistSurjective) (g : G) :
    g ∈ H.normalizer hH ↔ ∀ h : G, h ∈ H ↔ (g * h) * HomGroup.twist g⁻¹ ∈ H := by
  rw [mem_normalizer_iff, mem_normalizerSet_iff_compat_conj H hH,
    mem_normalizerSet_iff_compat_conj H hH]
  constructor
  · rintro ⟨hg, hginv⟩ h
    refine ⟨fun hh => by rw [homConj_eq_twist_sq_compatConj]; exact H.iterate_twist_mem (hg h hh) 2,
      fun hmem => ?_⟩
    rw [homConj_eq_twist_sq_compatConj] at hmem
    have hc : ((⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⟩)⁻¹).val ∈ H := by
      simpa [Function.iterate_succ_apply'] using hH.iterate_twistEquiv_symm_mem hmem 2
    have hginv' : (⟨g⁻¹⟩ : RegularCompatGroup G) = (⟨g⟩)⁻¹ := rfl
    have heq : (⟨g⁻¹⟩ : RegularCompatGroup G) *
        ⟨((⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⟩)⁻¹).val⟩ * (⟨g⁻¹⟩)⁻¹ = ⟨h⟩ := by
      rw [hginv', inv_inv]
      change (⟨g⟩ : RegularCompatGroup G)⁻¹ * (⟨g⟩ * ⟨h⟩ * (⟨g⟩)⁻¹) * ⟨g⟩ = ⟨h⟩
      simp [mul_assoc]
    simpa only [heq] using hginv _ hc
  · intro hiff
    refine ⟨fun h hh => ?_, fun h hh => ?_⟩
    · have hmem := (hiff h).mp hh
      rw [homConj_eq_twist_sq_compatConj] at hmem
      simpa [Function.iterate_succ_apply'] using hH.iterate_twistEquiv_symm_mem hmem 2
    · apply (hiff ((⟨g⁻¹⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⁻¹⟩)⁻¹).val).mpr
      rw [homConj_eq_twist_sq_compatConj]
      have hginv' : (⟨g⁻¹⟩ : RegularCompatGroup G) = (⟨g⟩)⁻¹ := rfl
      have heq : (⟨g⟩ : RegularCompatGroup G) *
          ⟨((⟨g⁻¹⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⁻¹⟩)⁻¹).val⟩ * (⟨g⟩)⁻¹ = ⟨h⟩ := by
        rw [hginv', inv_inv]
        change (⟨g⟩ : RegularCompatGroup G) * ((⟨g⟩)⁻¹ * ⟨h⟩ * ⟨g⟩) * (⟨g⟩)⁻¹ = ⟨h⟩
        simp [mul_assoc]
      rw [congrArg RegularCompatGroup.val heq]
      exact H.iterate_twist_mem hh 2

/-- When `H` is finite, the two-sided normalizer `H.normalizer` has carrier literally equal to
`H.normalizerSet`. -/
theorem normalizer_coe_eq_normalizerSet_of_finite (H : HomSubgroup G) [Finite H] :
    ((H.normalizer H.isTwistSurjective_of_finite : HomSubgroup G) : Set G) =
      H.normalizerSet := by
  have hH := H.isTwistSurjective_of_finite
  ext g
  simp only [SetLike.mem_coe, mem_normalizer_iff]
  refine ⟨fun h => h.1, fun hg => ⟨hg, ?_⟩⟩
  rw [mem_normalizerSet_iff_compat_conj H hH] at hg ⊢
  let φ : H → H := fun x => ⟨((⟨g⟩ : RegularCompatGroup G) * ⟨x.1⟩ * (⟨g⟩)⁻¹).val, hg x.1 x.2⟩
  have hφ_inj : Injective φ := fun x y hxy => by
    have h1 : (⟨g⟩ : RegularCompatGroup G) * ⟨x.1⟩ * (⟨g⟩)⁻¹ =
        ⟨g⟩ * ⟨y.1⟩ * (⟨g⟩)⁻¹ := RegularCompatGroup.ext (congrArg Subtype.val hxy)
    exact Subtype.ext (congrArg RegularCompatGroup.val (mul_left_cancel (mul_right_cancel h1)))
  intro h hh
  obtain ⟨⟨k, hk⟩, hgk⟩ := Finite.surjective_of_injective hφ_inj ⟨h, hh⟩
  have h1 : (⟨g⟩ : RegularCompatGroup G) * ⟨k⟩ * (⟨g⟩)⁻¹ = ⟨h⟩ :=
    RegularCompatGroup.ext (congrArg Subtype.val hgk)
  have hginv : (⟨g⁻¹⟩ : RegularCompatGroup G) = (⟨g⟩)⁻¹ := rfl
  have h2 : (⟨g⁻¹⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨g⁻¹⟩)⁻¹ = ⟨k⟩ := by
    rw [hginv, inv_inv, ← h1]
    simp [mul_assoc]
  simpa [h2] using hk

/-- Under `α(H) = H`, `H.normalizer hH` is itself twist-surjective. -/
theorem normalizer_isTwistSurjective (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    (H.normalizer hH).IsTwistSurjective := by
  rw [isTwistSurjective_iff_twistEquiv_symm_mem]
  intro g hg
  rw [mem_normalizer_iff, mem_normalizerSet_iff_compat_conj H hH,
    mem_normalizerSet_iff_compat_conj H hH] at hg ⊢
  refine ⟨fun h hh => ?_, fun h hh => ?_⟩
  · have h2 := hH.twistEquiv_symm_mem (hg.1 (HomGroup.twist h) (H.twist_mem hh))
    have heq : (⟨(HomGroup.twistEquiv G).symm g⟩ : RegularCompatGroup G) * ⟨h⟩ *
        (⟨(HomGroup.twistEquiv G).symm g⟩)⁻¹ =
        (RegularCompatGroup.twistMulEquiv G).symm (⟨g⟩ * ⟨HomGroup.twist h⟩ * (⟨g⟩)⁻¹) := by
      ext; simp [map_mul]
    simpa [heq] using h2
  · have h2 := hH.twistEquiv_symm_mem (hg.2 (HomGroup.twist h) (H.twist_mem hh))
    have heq : (⟨((HomGroup.twistEquiv G).symm g)⁻¹⟩ : RegularCompatGroup G) * ⟨h⟩ *
        (⟨((HomGroup.twistEquiv G).symm g)⁻¹⟩)⁻¹ =
        (RegularCompatGroup.twistMulEquiv G).symm (⟨g⁻¹⟩ * ⟨HomGroup.twist h⟩ * (⟨g⁻¹⟩)⁻¹) := by
      ext; simp [map_mul]
    simpa [heq] using h2

instance (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    IsTwistSurjectiveHomSubgroup (H.normalizer hH) :=
  ⟨H.normalizer_isTwistSurjective hH⟩

/-- Under `α(H) = H`, `H.centralizer hH ≤ H.normalizer hH`. -/
theorem centralizer_le_normalizer (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    H.centralizer hH ≤ H.normalizer hH := by
  intro g hg
  have hsub : H.centralizerSet ⊆ H.normalizerSet := fun x hx h hh =>
    (hx h hh).symm ▸ H.iterate_twist_mem hh 2
  exact ⟨hsub hg, hsub ((H.centralizer hH).inv_mem hg)⟩

/-- `C_G(H)` viewed as a Hom-subgroup of `N_G(H)` when `α(H) = H`. -/
@[expose] def centralizerInNormalizer (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    HomSubgroup (H.normalizer hH) where
  carrier := {x : H.normalizer hH | x.1 ∈ H.centralizer hH}
  one_mem' := (H.centralizer hH).one_mem
  mul_mem' ha hb := (H.centralizer hH).mul_mem ha hb
  inv_mem' ha := (H.centralizer hH).inv_mem ha

@[simp]
theorem mem_centralizerInNormalizer_iff (H : HomSubgroup G) (hH : H.IsTwistSurjective)
    (x : H.normalizer hH) :
    x ∈ H.centralizerInNormalizer hH ↔ x.1 ∈ H.centralizer hH := Iff.rfl

/-- `C_G(H)` is twist-surjective inside `N_G(H)` when `α(H) = H`. -/
theorem centralizerInNormalizer_isTwistSurjective (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    (H.centralizerInNormalizer hH).IsTwistSurjective := by
  rintro ⟨c, hcN⟩ hcC
  obtain ⟨c', hc'C, rfl⟩ := H.centralizer_isTwistSurjective hH c hcC
  exact ⟨⟨c', H.centralizer_le_normalizer hH hc'C⟩, hc'C, rfl⟩

/-- `C_G(H)` is a normal Hom-subgroup of `N_G(H)` (`C_G(H) ⊴ N_G(H)`) whenever `α(H) = H`. -/
theorem centralizerInNormalizer_isNormal (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    (H.centralizerInNormalizer hH).IsNormal := by
  let _ : IsRegularHomGroup (H.normalizer hH) :=
    (H.normalizer_isTwistSurjective hH).isRegularHomGroup
  rw [(H.centralizerInNormalizer hH).isNormal_iff_conj_mem
    (H.centralizerInNormalizer_isTwistSurjective hH)]
  rintro ⟨n, hn⟩ ⟨c, hcN⟩ hcC
  change (n * c) * HomGroup.twist n⁻¹ ∈ H.centralizer hH
  rw [homConj_eq_twist_sq_compatConj]
  apply (H.centralizer hH).iterate_twist_mem _ 2
  rw [mem_centralizerInNormalizer_iff] at hcC
  change c ∈ H.centralizerSet at hcC
  change ((⟨n⟩ : RegularCompatGroup G) * ⟨c⟩ * (⟨n⟩)⁻¹).val ∈ H.centralizerSet
  rw [mem_centralizerSet_iff_compat_comm] at hcC ⊢
  rw [mem_normalizer_iff, mem_normalizerSet_iff_compat_conj H hH,
    mem_normalizerSet_iff_compat_conj H hH] at hn
  intro h hh
  have hninv : (⟨n⁻¹⟩ : RegularCompatGroup G) = (⟨n⟩)⁻¹ := rfl
  have hconj_eq :
      (⟨n⁻¹⟩ : RegularCompatGroup G) * ⟨h⟩ * (⟨n⁻¹⟩)⁻¹ = (⟨n⟩)⁻¹ * ⟨h⟩ * ⟨n⟩ := by
    rw [hninv, inv_inv]
  have hmem' : ((⟨n⟩ : RegularCompatGroup G)⁻¹ * ⟨h⟩ * ⟨n⟩).val ∈ H := by
    rw [← hconj_eq]; exact hn.2 h hh
  have hcomm : (⟨c⟩ : RegularCompatGroup G) * ((⟨n⟩)⁻¹ * ⟨h⟩ * ⟨n⟩) =
      ((⟨n⟩)⁻¹ * ⟨h⟩ * ⟨n⟩) * ⟨c⟩ := hcC _ hmem'
  calc
    ((⟨n⟩ : RegularCompatGroup G) * ⟨c⟩ * (⟨n⟩)⁻¹) * ⟨h⟩
        = ⟨n⟩ * (⟨c⟩ * ((⟨n⟩)⁻¹ * ⟨h⟩ * ⟨n⟩)) * (⟨n⟩)⁻¹ := by simp [mul_assoc]
    _ = ⟨n⟩ * (((⟨n⟩)⁻¹ * ⟨h⟩ * ⟨n⟩) * ⟨c⟩) * (⟨n⟩)⁻¹ := by rw [hcomm]
    _ = ⟨h⟩ * (⟨n⟩ * ⟨c⟩ * (⟨n⟩)⁻¹) := by simp [mul_assoc]

instance (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    IsTwistSurjectiveHomSubgroup (H.centralizerInNormalizer hH) :=
  ⟨H.centralizerInNormalizer_isTwistSurjective hH⟩

instance (H : HomSubgroup G) (hH : H.IsTwistSurjective) :
    IsNormalHomSubgroup (H.centralizerInNormalizer hH) :=
  ⟨H.centralizerInNormalizer_isNormal hH⟩

end Regular

end HomSubgroup

end CentralizerAndNormalizer

end Papers.arxiv_2101_03333

end
