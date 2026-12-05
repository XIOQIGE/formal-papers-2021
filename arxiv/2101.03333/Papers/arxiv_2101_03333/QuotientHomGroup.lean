module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2101_03333.NormalHomExamples

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Card

/-!
# Quotient Hom-groups and Universal Property

Formalization of left coset criteria, quotient Hom-groups, the universal property, the first
isomorphism theorem, and the `ShiftZMod8HomGroup` counterexample showing necessity of `α(H) = H`,
from Section 3.2 of Basdouri, Chouaibi, Makhlouf, and Peyghan,
*Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2059–2096).

## Main declarations

- `HomSubgroup.leftCosetSetoid`, `HomSubgroup.leftCoset_eq_iff`,
  `HomSubgroup.image2_mul_leftCoset`: coset equality criterion `gH = g'H ↔ g⁻¹ * g' ∈ H` and
  coset product `(g₁H)(g₂H) = (g₁ * g₂)H` under `α(H) = H`.
- `QuotientHomGroup`, `QuotientHomGroup.mk`, `QuotientHomGroup.lift`,
  `QuotientHomGroup.existsUnique_lift`, `QuotientHomGroup.rangeEquiv`: quotient Hom-group,
  universal property, and first isomorphism theorem `G / f.ker ≃ₕ f.range`.
- `ShiftZMod8HomGroup`, `quotientCounterSubgroup`, `quotientCounterSubgroup_not_wellDefined`:
  counterexample showing that without `α(H) = H`, `α̃` and coset multiplication do not descend.

## Source correspondence

- Section 3.2 (lines 2059–2096): `HomSubgroup.leftCoset_eq_iff`,
  `HomSubgroup.image2_mul_leftCoset`, `QuotientHomGroup`, `QuotientHomGroup.mk`,
  `QuotientHomGroup.lift`, `QuotientHomGroup.rangeEquiv`.

## Formalization notes

- Theorem (lines 2072–2079): on `ShiftZMod8HomGroup`, a normal Hom-subgroup `H` with `α(H) ⊊ H`
  admits `g'` with `1 · H = g' · H` while `α(1) · H ≠ α(g') · H` and `(1 · 1) · H ≠ (g' · 1) · H`
  (`quotientCounterSubgroup_not_wellDefined`); under `α(H) = H`, `G / H` is a regular Hom-group.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v

section QuotientHomGroup

namespace HomSubgroup

variable {G : Type u} [HomGroup G]

/-- Equivalence relation `g₁ ≈ g₂ ↔ H.leftCoset g₁ = H.leftCoset g₂` on `G`. -/
@[expose] def leftCosetSetoid (H : HomSubgroup G) : Setoid G where
  r g₁ g₂ := H.leftCoset g₁ = H.leftCoset g₂
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

@[simp]
theorem leftCosetSetoid_rel (H : HomSubgroup G) (g₁ g₂ : G) :
    H.leftCosetSetoid.r g₁ g₂ ↔ H.leftCoset g₁ = H.leftCoset g₂ := Iff.rfl

section Regular

variable [IsRegularHomGroup G]

private lemma compat_mul_eq_twistMulEquiv {a b : G} :
    (⟨a * b⟩ : RegularCompatGroup G) = RegularCompatGroup.twistMulEquiv G (⟨a⟩ * ⟨b⟩) := by
  ext; exact RegularCompatGroup.hom_mul_eq ⟨a⟩ ⟨b⟩

private lemma twist_val_mem_toCompat_iff {H : HomSubgroup G} (hH : H.IsTwistSurjective)
    (u : RegularCompatGroup G) : HomGroup.twist u.val ∈ H ↔ u ∈ H.toCompatSubgroup hH :=
  ⟨fun hm => by simpa [mem_toCompatSubgroup] using hH.twistEquiv_symm_mem hm,
    fun hm => H.twist_mem hm⟩

/-- Under `α(H) = H` in a regular Hom-group `G`, `gH = g'H ↔ g⁻¹ * g' ∈ H`. -/
theorem leftCoset_eq_iff {H : HomSubgroup G} (hH : H.IsTwistSurjective) (g g' : G) :
    H.leftCoset g = H.leftCoset g' ↔ g⁻¹ * g' ∈ H := by
  let H₀ := H.toCompatSubgroup hH
  rw [← RegularCompatGroup.val_inv ⟨g⟩, RegularCompatGroup.hom_mul_eq (⟨g⟩)⁻¹ ⟨g'⟩,
    twist_val_mem_toCompat_iff hH]
  constructor
  · intro heq
    obtain ⟨h, hh, hgh⟩ := heq ▸ H.twist_mem_leftCoset g'
    rw [RegularCompatGroup.hom_mul_eq ⟨g⟩ ⟨h⟩] at hgh
    have hgh' : (⟨g⟩ : RegularCompatGroup G) * ⟨h⟩ = ⟨g'⟩ :=
      RegularCompatGroup.ext (HomGroup.twist_injective hgh)
    rw [inv_mul_eq_iff_eq_mul.mpr hgh'.symm]
    exact hh
  · intro hmem
    ext x
    simp only [mem_leftCoset_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨h, hh, rfl⟩
      let u : RegularCompatGroup G := ((⟨g⟩ : RegularCompatGroup G)⁻¹ * ⟨g'⟩)⁻¹ * ⟨h⟩
      refine ⟨u.val, H₀.mul_mem (H₀.inv_mem hmem) hh, ?_⟩
      rw [RegularCompatGroup.hom_mul_eq ⟨g'⟩ u, RegularCompatGroup.hom_mul_eq ⟨g⟩ ⟨h⟩]
      simp [u, mul_assoc]
    · rintro ⟨h, hh, rfl⟩
      let u : RegularCompatGroup G := ((⟨g⟩ : RegularCompatGroup G)⁻¹ * ⟨g'⟩) * ⟨h⟩
      refine ⟨u.val, H₀.mul_mem hmem hh, ?_⟩
      rw [RegularCompatGroup.hom_mul_eq ⟨g⟩ u, RegularCompatGroup.hom_mul_eq ⟨g'⟩ ⟨h⟩]
      simp [u, mul_assoc]

/-- When `H` is both normal and twist-surjective, `gH = g'H ↔ g * g'⁻¹ ∈ H`. -/
theorem leftCoset_eq_iff_mul_inv {H : HomSubgroup G} (hN : H.IsNormal)
    (hH : H.IsTwistSurjective) (g g' : G) :
    H.leftCoset g = H.leftCoset g' ↔ g * g'⁻¹ ∈ H := by
  rw [leftCoset_eq_iff hH]
  let H₀ := H.toCompatSubgroup hH
  have hnorm : H₀.Normal := (H.isNormal_iff_toCompatSubgroup_normal hH).mp hN
  rw [← RegularCompatGroup.val_inv ⟨g⟩, RegularCompatGroup.hom_mul_eq (⟨g⟩)⁻¹ ⟨g'⟩,
    twist_val_mem_toCompat_iff hH, ← RegularCompatGroup.val_inv ⟨g'⟩,
    RegularCompatGroup.hom_mul_eq ⟨g⟩ (⟨g'⟩)⁻¹, twist_val_mem_toCompat_iff hH]
  refine ⟨fun hm => ?_, fun hm => ?_⟩
  · have h1 := hnorm.conj_mem _ (H₀.inv_mem hm) ⟨g⟩
    have heq : (⟨g⟩ : RegularCompatGroup G) * ((⟨g⟩)⁻¹ * ⟨g'⟩)⁻¹ * (⟨g⟩)⁻¹ =
        ⟨g⟩ * (⟨g'⟩)⁻¹ := by simp [mul_assoc]
    rwa [heq] at h1
  · have h1 := hnorm.conj_mem _ (H₀.inv_mem hm) (⟨g⟩)⁻¹
    have heq : (⟨g⟩ : RegularCompatGroup G)⁻¹ * (⟨g⟩ * (⟨g'⟩)⁻¹)⁻¹ * ((⟨g⟩)⁻¹)⁻¹ =
        (⟨g⟩)⁻¹ * ⟨g'⟩ := by simp [mul_assoc]
    rwa [heq] at h1

/-- Under `α(H) = H`, `twist` descends to left cosets. -/
theorem leftCoset_twist_congr {H : HomSubgroup G} (hH : H.IsTwistSurjective) {g₁ g₂ : G}
    (h : H.leftCoset g₁ = H.leftCoset g₂) :
    H.leftCoset (HomGroup.twist g₁) = H.leftCoset (HomGroup.twist g₂) := by
  rw [leftCoset_eq_iff hH] at h ⊢
  rw [← HomGroup.twist_inv, ← HomGroup.map_mul_twist]
  exact H.twist_mem h

/-- Under `α(H) = H`, `(twistEquiv G).symm` descends to left cosets. -/
theorem leftCoset_twistEquiv_symm_congr {H : HomSubgroup G} (hH : H.IsTwistSurjective)
    {g₁ g₂ : G} (h : H.leftCoset g₁ = H.leftCoset g₂) :
    H.leftCoset ((HomGroup.twistEquiv G).symm g₁) =
      H.leftCoset ((HomGroup.twistEquiv G).symm g₂) := by
  rw [leftCoset_eq_iff hH] at h ⊢
  rw [← HomGroup.twistEquiv_symm_inv, ← HomGroup.twistEquiv_symm_mul]
  exact hH.twistEquiv_symm_mem h

/-- Under `H.IsNormal` and `α(H) = H`, inversion descends to left cosets. -/
theorem leftCoset_inv_congr {H : HomSubgroup G} (hN : H.IsNormal) (hH : H.IsTwistSurjective)
    {g₁ g₂ : G} (h : H.leftCoset g₁ = H.leftCoset g₂) :
    H.leftCoset g₁⁻¹ = H.leftCoset g₂⁻¹ := by
  rw [leftCoset_eq_iff hH, HomGroup.inv_inv]
  exact (leftCoset_eq_iff_mul_inv hN hH g₁ g₂).mp h

/-- Under `H.IsNormal` and `α(H) = H`, multiplication descends to left cosets. -/
theorem leftCoset_mul_congr {H : HomSubgroup G} (hN : H.IsNormal) (hH : H.IsTwistSurjective)
    {a₁ a₂ b₁ b₂ : G} (ha : H.leftCoset a₁ = H.leftCoset a₂)
    (hb : H.leftCoset b₁ = H.leftCoset b₂) :
    H.leftCoset (a₁ * b₁) = H.leftCoset (a₂ * b₂) := by
  let H₀ := H.toCompatSubgroup hH
  have hnorm : H₀.Normal := (H.isNormal_iff_toCompatSubgroup_normal hH).mp hN
  rw [leftCoset_eq_iff hH] at ha hb ⊢
  rw [← RegularCompatGroup.val_inv ⟨a₁⟩, RegularCompatGroup.hom_mul_eq (⟨a₁⟩)⁻¹ ⟨a₂⟩,
    twist_val_mem_toCompat_iff hH] at ha
  rw [← RegularCompatGroup.val_inv ⟨b₁⟩, RegularCompatGroup.hom_mul_eq (⟨b₁⟩)⁻¹ ⟨b₂⟩,
    twist_val_mem_toCompat_iff hH] at hb
  have hc : (⟨b₁⟩ : RegularCompatGroup G)⁻¹ * ((⟨a₁⟩)⁻¹ * ⟨a₂⟩) * ⟨b₁⟩ ∈ H₀ := by
    simpa [mul_assoc] using hnorm.conj_mem _ ha (⟨b₁⟩)⁻¹
  have hprod : ((⟨a₁⟩ : RegularCompatGroup G) * ⟨b₁⟩)⁻¹ * (⟨a₂⟩ * ⟨b₂⟩) ∈ H₀ := by
    have heq : ((⟨a₁⟩ : RegularCompatGroup G) * ⟨b₁⟩)⁻¹ * (⟨a₂⟩ * ⟨b₂⟩) =
        ((⟨b₁⟩)⁻¹ * ((⟨a₁⟩)⁻¹ * ⟨a₂⟩) * ⟨b₁⟩) * ((⟨b₁⟩)⁻¹ * ⟨b₂⟩) := by simp [mul_assoc]
    exact heq ▸ H₀.mul_mem hc hb
  have htw : (⟨a₁ * b₁⟩ : RegularCompatGroup G)⁻¹ * ⟨a₂ * b₂⟩ =
      RegularCompatGroup.twistMulEquiv G
        (((⟨a₁⟩ : RegularCompatGroup G) * ⟨b₁⟩)⁻¹ * (⟨a₂⟩ * ⟨b₂⟩)) := by
    ext
    rw [compat_mul_eq_twistMulEquiv (a := a₁), compat_mul_eq_twistMulEquiv (a := a₂),
      ← map_inv, ← map_mul]
  rw [← RegularCompatGroup.val_inv ⟨a₁ * b₁⟩,
    RegularCompatGroup.hom_mul_eq (⟨a₁ * b₁⟩)⁻¹ ⟨a₂ * b₂⟩, htw,
    RegularCompatGroup.val_twistMulEquiv]
  exact H.iterate_twist_mem hprod 2

/-- Setwise product of left cosets satisfies `(g₁H)(g₂H) = (g₁ * g₂)H` when `H` is normal and
twist-surjective. -/
theorem image2_mul_leftCoset {H : HomSubgroup G} (hN : H.IsNormal) (hH : H.IsTwistSurjective)
    (g₁ g₂ : G) :
    Set.image2 (· * ·) (H.leftCoset g₁) (H.leftCoset g₂) = H.leftCoset (g₁ * g₂) := by
  let H₀ := H.toCompatSubgroup hH
  have hnorm : H₀.Normal := (H.isNormal_iff_toCompatSubgroup_normal hH).mp hN
  ext z
  simp only [Set.mem_image2, mem_leftCoset_iff]
  constructor
  · rintro ⟨_, ⟨h₁, hh₁, rfl⟩, _, ⟨h₂, hh₂, rfl⟩, rfl⟩
    let u : RegularCompatGroup G :=
      RegularCompatGroup.twistMulEquiv G
        (((⟨g₂⟩ : RegularCompatGroup G)⁻¹ * ⟨h₁⟩ * ⟨g₂⟩) * ⟨h₂⟩)
    have hc : (⟨g₂⟩ : RegularCompatGroup G)⁻¹ * ⟨h₁⟩ * ⟨g₂⟩ ∈ H₀ := by
      simpa [mul_assoc] using hnorm.conj_mem _ hh₁ (⟨g₂⟩)⁻¹
    refine ⟨u.val, H.twist_mem (H₀.mul_mem hc hh₂), ?_⟩
    rw [RegularCompatGroup.hom_mul_eq ⟨g₁ * g₂⟩ u,
      RegularCompatGroup.hom_mul_eq ⟨g₁ * h₁⟩ ⟨g₂ * h₂⟩]
    congr 1
    have hl : (⟨g₁ * g₂⟩ : RegularCompatGroup G) * u =
        RegularCompatGroup.twistMulEquiv G (⟨g₁⟩ * ⟨h₁⟩ * ⟨g₂⟩ * ⟨h₂⟩) := by
      rw [compat_mul_eq_twistMulEquiv]; simp only [u, ← map_mul]; congr 1; simp [mul_assoc]
    have hr : (⟨g₁ * h₁⟩ : RegularCompatGroup G) * ⟨g₂ * h₂⟩ =
        RegularCompatGroup.twistMulEquiv G (⟨g₁⟩ * ⟨h₁⟩ * ⟨g₂⟩ * ⟨h₂⟩) := by
      rw [compat_mul_eq_twistMulEquiv (a := g₁), compat_mul_eq_twistMulEquiv (a := g₂), ← map_mul]
      congr 1; simp [mul_assoc]
    exact congrArg RegularCompatGroup.val (hl.trans hr.symm)
  · rintro ⟨h, hh, rfl⟩
    refine ⟨HomGroup.twist g₁, ⟨1, H.one_mem, HomGroup.mul_one_eq g₁⟩,
      g₂ * (HomGroup.twistEquiv G).symm h,
      ⟨(HomGroup.twistEquiv G).symm h, hH.twistEquiv_symm_mem hh, rfl⟩, ?_⟩
    rw [HomGroup.mul_hom_assoc_eq, HomGroup.twist_twistEquiv_symm]

end Regular

end HomSubgroup

/-- The quotient `G / H` of a Hom-group `G` by the left-coset equivalence relation of a
Hom-subgroup `H`. -/
@[expose] def QuotientHomGroup (G : Type u) [HomGroup G] (H : HomSubgroup G) : Type u :=
  Quotient H.leftCosetSetoid

namespace QuotientHomGroup

section Basic

variable {G : Type u} [HomGroup G] (H : HomSubgroup G)

/-- Raw quotient projection sending `g : G` to its left-coset class in `QuotientHomGroup G H`. -/
@[expose] def mkQuot (g : G) : QuotientHomGroup G H :=
  Quotient.mk H.leftCosetSetoid g

/-- Induction principle for `QuotientHomGroup G H`. -/
theorem inductionOn {motive : QuotientHomGroup G H → Prop} (q : QuotientHomGroup G H)
    (h : ∀ g : G, motive (mkQuot H g)) : motive q :=
  Quotient.inductionOn q h

/-- Two-variable induction principle for `QuotientHomGroup G H`. -/
theorem inductionOn₂ {motive : QuotientHomGroup G H → QuotientHomGroup G H → Prop}
    (q₁ q₂ : QuotientHomGroup G H)
    (h : ∀ g₁ g₂ : G, motive (mkQuot H g₁) (mkQuot H g₂)) : motive q₁ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ h

/-- Three-variable induction principle for `QuotientHomGroup G H`. -/
theorem inductionOn₃
    {motive : QuotientHomGroup G H → QuotientHomGroup G H → QuotientHomGroup G H → Prop}
    (q₁ q₂ q₃ : QuotientHomGroup G H)
    (h : ∀ g₁ g₂ g₃ : G, motive (mkQuot H g₁) (mkQuot H g₂) (mkQuot H g₃)) :
    motive q₁ q₂ q₃ :=
  Quotient.inductionOn₃ q₁ q₂ q₃ h

theorem mkQuot_surjective : Surjective (mkQuot H) :=
  Quotient.mk_surjective

@[simp]
theorem mkQuot_eq_mkQuot_iff {g₁ g₂ : G} :
    mkQuot H g₁ = mkQuot H g₂ ↔ H.leftCoset g₁ = H.leftCoset g₂ :=
  Quotient.eq

/-- Canonical bijection between `QuotientHomGroup G H` and the set of left cosets
`{C : Set G // ∃ g : G, C = H.leftCoset g}`. -/
@[expose] noncomputable def cosetEquiv :
    QuotientHomGroup G H ≃ {C : Set G // ∃ g : G, C = H.leftCoset g} where
  toFun := Quotient.lift (fun g => ⟨H.leftCoset g, ⟨g, rfl⟩⟩) fun _ _ h => Subtype.ext h
  invFun C := mkQuot H C.2.choose
  left_inv := fun q => Quotient.inductionOn q fun g =>
    (mkQuot_eq_mkQuot_iff H).mpr
      (Exists.choose_spec (⟨g, rfl⟩ : ∃ x : G, H.leftCoset g = H.leftCoset x)).symm
  right_inv := fun ⟨_C, hC⟩ => Subtype.ext hC.choose_spec.symm

@[simp]
theorem coe_cosetEquiv_mkQuot (g : G) :
    ((cosetEquiv H (mkQuot H g) : {C : Set G // ∃ g : G, C = H.leftCoset g}) : Set G) =
      H.leftCoset g := rfl

end Basic

section Structure

variable {G : Type u} [HomGroup G] [IsRegularHomGroup G]
variable (H : HomSubgroup G) [hN : IsNormalHomSubgroup H] [hH : IsTwistSurjectiveHomSubgroup H]

instance : One (QuotientHomGroup G H) := ⟨mkQuot H 1⟩

instance : Mul (QuotientHomGroup G H) where
  mul := Quotient.map₂ (· * ·) fun _ _ ha _ _ hb =>
    HomSubgroup.leftCoset_mul_congr hN.isNormal hH.isTwistSurjective ha hb

instance : Inv (QuotientHomGroup G H) where
  inv := Quotient.map Inv.inv fun _ _ ha =>
    HomSubgroup.leftCoset_inv_congr hN.isNormal hH.isTwistSurjective ha

/-- The regular Hom-group structure on `G / H` for a normal twist-surjective Hom-subgroup `H` of
a regular Hom-group `G`. -/
instance : HomGroup (QuotientHomGroup G H) :=
  HomGroup.ofMulInv
    (Quotient.map HomGroup.twist fun _ _ ha =>
      HomSubgroup.leftCoset_twist_congr hH.isTwistSurjective ha)
    (fun a b c => Quotient.inductionOn₃ a b c fun g h k =>
      congrArg (mkQuot H) (HomGroup.mul_hom_assoc_eq g h k))
    (fun a b => Quotient.inductionOn₂ a b fun g h =>
      congrArg (mkQuot H) (HomGroup.map_mul_twist g h))
    (fun a => Quotient.inductionOn a fun g => congrArg (mkQuot H) (HomGroup.mul_one_eq g))
    (fun a => Quotient.inductionOn a fun g => congrArg (mkQuot H) (HomGroup.one_mul_eq g))
    (congrArg (mkQuot H) HomGroup.map_one_twist)
    (fun a b => Quotient.inductionOn₂ a b fun g h =>
      congrArg (mkQuot H) (HomGroup.mul_inv_rev_eq g h))
    (fun a => Quotient.inductionOn a fun g => congrArg (mkQuot H) (HomGroup.mul_inv_self g))
    (fun a => Quotient.inductionOn a fun g => congrArg (mkQuot H) (HomGroup.inv_mul_self g))

instance : IsRegularHomGroup (QuotientHomGroup G H) where
  bijective_twist := by
    let invTw : QuotientHomGroup G H → QuotientHomGroup G H :=
      Quotient.map (HomGroup.twistEquiv G).symm fun _ _ ha =>
        HomSubgroup.leftCoset_twistEquiv_symm_congr hH.isTwistSurjective ha
    refine Function.bijective_iff_has_inverse.mpr ⟨invTw, ?_, ?_⟩
    · intro q; exact Quotient.inductionOn q fun g =>
        congrArg (mkQuot H) (HomGroup.twistEquiv_symm_twist g)
    · intro q; exact Quotient.inductionOn q fun g =>
        congrArg (mkQuot H) (HomGroup.twist_twistEquiv_symm g)

instance [IsCommHomGroup G] : IsCommHomGroup (QuotientHomGroup G H) where
  mul_comm a b := Quotient.inductionOn₂ a b fun g h =>
    congrArg (mkQuot H) (HomGroup.mul_comm_eq g h)

/-- Canonical quotient Hom-group homomorphism `π : G →ₕ G / H`. -/
@[expose] def mk : G →ₕ QuotientHomGroup G H where
  toFun := mkQuot H
  map_mul' _ _ := rfl
  map_twist' _ := rfl

end Structure

section QuotientAPI

variable (G : Type u) [HomGroup G] [IsRegularHomGroup G]
variable (H : HomSubgroup G) [hN : IsNormalHomSubgroup H] [hH : IsTwistSurjectiveHomSubgroup H]

theorem mk_apply (g : G) : mk H g = mkQuot H g := rfl

@[simp]
theorem mkQuot_eq_mk (g : G) : mkQuot H g = mk H g := rfl

theorem mk_surjective : Surjective (mk H) :=
  mkQuot_surjective H

variable {G H}

@[simp]
theorem mk_eq_mk_iff {g₁ g₂ : G} : mk H g₁ = mk H g₂ ↔ g₁⁻¹ * g₂ ∈ H :=
  (mkQuot_eq_mkQuot_iff H).trans (HomSubgroup.leftCoset_eq_iff hH.isTwistSurjective g₁ g₂)

theorem mk_eq_mk_iff_mul_inv {g₁ g₂ : G} : mk H g₁ = mk H g₂ ↔ g₁ * g₂⁻¹ ∈ H :=
  (mkQuot_eq_mkQuot_iff H).trans
    (HomSubgroup.leftCoset_eq_iff_mul_inv hN.isNormal hH.isTwistSurjective g₁ g₂)

@[simp]
theorem mk_eq_one_iff {g : G} : mk H g = 1 ↔ g ∈ H := by
  change mk H g = mk H 1 ↔ g ∈ H
  rw [mk_eq_mk_iff, HomGroup.mul_one_eq, HomGroup.twist_inv]
  exact ⟨fun hg => HomGroup.inv_inv g ▸ H.inv_mem
      (by simpa using hH.isTwistSurjective.twistEquiv_symm_mem hg),
    fun hg => HomGroup.twist_inv g ▸ H.twist_mem (H.inv_mem hg)⟩

@[simp]
theorem ker_mk : (mk H).ker = H := by ext g; simp

variable (H)

/-- Descend a Hom-group homomorphism `f : G →ₕ K` (into a regular Hom-group `K`) vanishing on `H`
to `QuotientHomGroup G H →ₕ K`. -/
@[expose] def lift {K : Type v} [HomGroup K] [IsRegularHomGroup K]
    (f : G →ₕ K) (hf : H ≤ f.ker) : QuotientHomGroup G H →ₕ K where
  toFun := Quotient.lift f fun a b hab => by
    have hker : f (a⁻¹ * b) = 1 :=
      hf ((HomSubgroup.leftCoset_eq_iff hH.isTwistSurjective a b).mp hab)
    rw [f.map_mul, f.map_inv] at hker
    have hinv : f b = ((f a)⁻¹)⁻¹ := HomGroup.eq_inv_of_mul_eq_one hker
    rw [HomGroup.inv_inv] at hinv
    exact hinv.symm
  map_mul' a b := Quotient.inductionOn₂ a b fun g₁ g₂ => f.map_mul g₁ g₂
  map_twist' a := Quotient.inductionOn a fun g => f.map_twist g

@[simp]
theorem lift_mk {K : Type v} [HomGroup K] [IsRegularHomGroup K]
    (f : G →ₕ K) (hf : H ≤ f.ker) (g : G) :
    lift H f hf (mk H g) = f g := rfl

@[simp]
theorem lift_comp_mk {K : Type v} [HomGroup K] [IsRegularHomGroup K]
    (f : G →ₕ K) (hf : H ≤ f.ker) :
    (lift H f hf).comp (mk H) = f := rfl

variable {H}

/-- Two Hom-group homomorphisms out of `QuotientHomGroup G H` are equal iff their compositions
with `QuotientHomGroup.mk` are equal. -/
theorem hom_ext {K : Type v} [HomGroup K] {φ ψ : QuotientHomGroup G H →ₕ K}
    (h : φ.comp (mk H) = ψ.comp (mk H)) : φ = ψ := by
  ext q
  exact Quotient.inductionOn q fun g => DFunLike.congr_fun h g

/-- Universal property of the quotient Hom-group: every `f : G →ₕ K` (with `K` regular) vanishing
on `H` factors uniquely through `QuotientHomGroup.mk`. -/
theorem existsUnique_lift {K : Type v} [HomGroup K] [IsRegularHomGroup K]
    (f : G →ₕ K) (hf : H ≤ f.ker) :
    ∃! φ : QuotientHomGroup G H →ₕ K, φ.comp (mk H) = f :=
  ⟨lift H f hf, lift_comp_mk H f hf, fun _ hψ => hom_ext (hψ.trans (lift_comp_mk H f hf).symm)⟩

end QuotientAPI

/-- First isomorphism theorem for regular Hom-groups: `G / f.ker ≃ₕ f.range`. -/
@[expose] noncomputable def rangeEquiv {G : Type u} {K : Type v}
    [HomGroup G] [IsRegularHomGroup G] [HomGroup K] [IsRegularHomGroup K]
    (f : G →ₕ K) : QuotientHomGroup G f.ker ≃ₕ f.range :=
  HomGroupEquiv.ofBijective
    (lift f.ker f.rangeRestrict fun _ hg => Subtype.ext hg)
    ⟨fun a b => Quotient.inductionOn₂ a b fun g₁ g₂ h12 => by
      change mk f.ker g₁ = mk f.ker g₂
      have hfg : f g₁ = f g₂ := congrArg Subtype.val h12
      rw [mk_eq_mk_iff, HomGroupHom.mem_ker, f.map_mul, f.map_inv, hfg, HomGroup.inv_mul_self],
     fun y => let ⟨g, hg⟩ := f.rangeRestrict_surjective y; ⟨mk f.ker g, hg⟩⟩

end QuotientHomGroup

section QuotientCounterexample

/-- Right-shift group automorphism `s ↦ (n ↦ s (n - 1))` on `ℤ → Multiplicative (ZMod 8)`. -/
@[expose] def shiftZMod8Aut :
    (ℤ → Multiplicative (ZMod 8)) ≃* (ℤ → Multiplicative (ZMod 8)) where
  toFun s n := s (n - 1)
  invFun s n := s (n + 1)
  left_inv s := funext fun n => by simp
  right_inv s := funext fun n => by simp
  map_mul' _ _ := rfl

/-- Regular abelian Hom-group on `ℤ → Multiplicative (ZMod 8)` twisted by `shiftZMod8Aut`. -/
abbrev ShiftZMod8HomGroup : Type :=
  TwistHomGroup shiftZMod8Aut.toMonoidHom

instance : IsRegularHomGroup ShiftZMod8HomGroup :=
  TwistHomGroup.isRegular_iff.mpr shiftZMod8Aut.bijective

/-- Normal Hom-subgroup of the regular abelian Hom-group `ShiftZMod8HomGroup` with `α(H) ⊊ H`,
whose coordinate `0` lies in `{0, 4}` and coordinate `1` lies in `{0, 1, 4, 7}`. -/
@[expose] def quotientCounterSubgroup : HomSubgroup ShiftZMod8HomGroup where
  carrier :=
    {x | (∀ n < 0, Multiplicative.toAdd (x.val n) = 0) ∧
      (Multiplicative.toAdd (x.val 0) = 0 ∨ Multiplicative.toAdd (x.val 0) = 4) ∧
      (Multiplicative.toAdd (x.val 1) = 0 ∨ Multiplicative.toAdd (x.val 1) = 1 ∨
        Multiplicative.toAdd (x.val 1) = 4 ∨ Multiplicative.toAdd (x.val 1) = 7)}
  one_mem' := ⟨fun _ _ => rfl, Or.inl rfl, Or.inl rfl⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun n hn => ?_, Or.inl ?_, ?_⟩
    · change Multiplicative.toAdd (a.val (n - 1)) + Multiplicative.toAdd (b.val (n - 1)) = 0
      rw [ha.1 (n - 1) (by omega), hb.1 (n - 1) (by omega), add_zero]
    · change Multiplicative.toAdd (a.val (0 - 1)) + Multiplicative.toAdd (b.val (0 - 1)) = 0
      rw [show (0 : ℤ) - 1 = -1 by omega, ha.1 (-1) (by omega), hb.1 (-1) (by omega), add_zero]
    · change Multiplicative.toAdd (a.val 0) + Multiplicative.toAdd (b.val 0) = 0 ∨
          Multiplicative.toAdd (a.val 0) + Multiplicative.toAdd (b.val 0) = 1 ∨
          Multiplicative.toAdd (a.val 0) + Multiplicative.toAdd (b.val 0) = 4 ∨
          Multiplicative.toAdd (a.val 0) + Multiplicative.toAdd (b.val 0) = 7
      have := ha.2.1
      have := hb.2.1
      generalize Multiplicative.toAdd (a.val 0) = u at *
      generalize Multiplicative.toAdd (b.val 0) = v at *
      revert u v; decide
  inv_mem' {a} ha := by
    refine ⟨fun n hn => ?_, ?_, ?_⟩
    · change -Multiplicative.toAdd (a.val n) = 0; rw [ha.1 n hn, neg_zero]
    · change -Multiplicative.toAdd (a.val 0) = 0 ∨ -Multiplicative.toAdd (a.val 0) = 4
      have := ha.2.1
      generalize Multiplicative.toAdd (a.val 0) = u at *
      revert u; decide
    · change -Multiplicative.toAdd (a.val 1) = 0 ∨ -Multiplicative.toAdd (a.val 1) = 1 ∨
          -Multiplicative.toAdd (a.val 1) = 4 ∨ -Multiplicative.toAdd (a.val 1) = 7
      have := ha.2.2
      generalize Multiplicative.toAdd (a.val 1) = u at *
      revert u; decide

/-- Element of `ShiftZMod8HomGroup` supported at `0` with value `ofAdd 4`. -/
@[expose] def quotientCounterElem : ShiftZMod8HomGroup :=
  ⟨fun n => if n = 0 then Multiplicative.ofAdd 4 else 1⟩

/-- Without `α(H) = H`, a normal Hom-subgroup `H` of a regular abelian Hom-group can satisfy
`1 · H = g' · H` while `α(1) · H ≠ α(g') · H` and `(1 · 1) · H ≠ (g' · 1) · H`, so neither the
quotient twist nor coset multiplication descends to `G / H`. -/
theorem quotientCounterSubgroup_not_wellDefined :
    quotientCounterSubgroup.IsNormal ∧
      ¬ quotientCounterSubgroup.IsTwistSurjective ∧
      quotientCounterSubgroup.leftCoset 1 =
        quotientCounterSubgroup.leftCoset quotientCounterElem ∧
      quotientCounterSubgroup.leftCoset (HomGroup.twist (1 : ShiftZMod8HomGroup)) ≠
        quotientCounterSubgroup.leftCoset (HomGroup.twist quotientCounterElem) ∧
      quotientCounterSubgroup.leftCoset ((1 : ShiftZMod8HomGroup) * 1) ≠
        quotientCounterSubgroup.leftCoset (quotientCounterElem * 1) := by
  have hnorm := quotientCounterSubgroup.isNormal_of_isCommHomGroup
  have hnot_surj : ¬ quotientCounterSubgroup.IsTwistSurjective := by
    intro hsurj
    let h₁ : ShiftZMod8HomGroup := ⟨fun n => if n = 1 then Multiplicative.ofAdd 1 else 1⟩
    have hh₁ : h₁ ∈ quotientCounterSubgroup :=
      ⟨fun n hn => by simp [h₁, show n ≠ 1 by omega],
        Or.inl (by simp [h₁]), Or.inr (Or.inl (by simp [h₁]))⟩
    obtain ⟨h', hh', heq⟩ := hsurj h₁ hh₁
    have h0 : Multiplicative.toAdd (h'.val 0) = 1 := by
      have hv := congrFun (congrArg TwistHomGroup.val heq) 1
      change shiftZMod8Aut h'.val 1 = h₁.val 1 at hv
      simpa [shiftZMod8Aut, h₁] using congrArg Multiplicative.toAdd hv
    rcases hh'.2.1 with h0v | h0v <;> · rw [h0] at h0v; revert h0v; decide
  have hadd4_closed : ∀ u : ZMod 8, (u = 0 ∨ u = 4) → (4 + u = 0 ∨ 4 + u = 4) := by decide
  have hadd4_inv : ∀ u : ZMod 8, 4 + (4 + u) = u := by decide
  have hcoset_eq :
      quotientCounterSubgroup.leftCoset 1 =
        quotientCounterSubgroup.leftCoset quotientCounterElem := by
    ext x
    simp only [HomSubgroup.mem_leftCoset_iff]
    constructor
    · rintro ⟨h, hh, rfl⟩
      let h' : ShiftZMod8HomGroup :=
        ⟨fun n => if n = 0 then Multiplicative.ofAdd 4 * h.val 0 else h.val n⟩
      refine ⟨h', ⟨fun n hn => by simp [h', show n ≠ 0 by omega, hh.1 n hn],
        by simpa [h'] using hadd4_closed _ hh.2.1, hh.2.2⟩, ?_⟩
      ext n
      change (if n - 1 = 0 then Multiplicative.ofAdd (4 : ZMod 8) else 1) *
          (if n - 1 = 0 then Multiplicative.ofAdd 4 * h.val 0 else h.val (n - 1)) =
          1 * h.val (n - 1)
      by_cases hn1 : n - 1 = 0
      · rw [ite_eq_left_iff.mpr (fun hne => absurd hn1 hne),
          ite_eq_left_iff.mpr (fun hne => absurd hn1 hne), hn1, one_mul]
        exact Multiplicative.toAdd.injective (by
          simpa using hadd4_inv (Multiplicative.toAdd (h.val 0)))
      · simp [hn1]
    · rintro ⟨h, hh, rfl⟩
      let h' : ShiftZMod8HomGroup :=
        ⟨fun n => if n = 0 then Multiplicative.ofAdd 4 * h.val 0 else h.val n⟩
      refine ⟨h', ⟨fun n hn => by simp [h', show n ≠ 0 by omega, hh.1 n hn],
        by simpa [h'] using hadd4_closed _ hh.2.1, hh.2.2⟩, ?_⟩
      ext n
      change 1 * (if n - 1 = 0 then Multiplicative.ofAdd 4 * h.val 0 else h.val (n - 1)) =
          (if n - 1 = 0 then Multiplicative.ofAdd (4 : ZMod 8) else 1) * h.val (n - 1)
      by_cases hn1 : n - 1 = 0 <;> simp [hn1]
  have htw_ne :
      quotientCounterSubgroup.leftCoset (HomGroup.twist (1 : ShiftZMod8HomGroup)) ≠
        quotientCounterSubgroup.leftCoset (HomGroup.twist quotientCounterElem) := by
    intro hbad
    let h₁ : ShiftZMod8HomGroup := ⟨fun n => if n = 1 then Multiplicative.ofAdd 1 else 1⟩
    have hh₁ : h₁ ∈ quotientCounterSubgroup :=
      ⟨fun n hn => by simp [h₁, show n ≠ 1 by omega],
        Or.inl (by simp [h₁]), Or.inr (Or.inl (by simp [h₁]))⟩
    obtain ⟨h₂, hh₂, heq⟩ :=
      hbad ▸ quotientCounterSubgroup.mul_mem_leftCoset _ hh₁
    have hval2 : (4 : ZMod 8) + Multiplicative.toAdd (h₂.val 1) = 1 := by
      have hv := congrFun (congrArg TwistHomGroup.val heq) 2
      change shiftZMod8Aut (shiftZMod8Aut quotientCounterElem.val * h₂.val) 2 =
        shiftZMod8Aut (1 * h₁.val) 2 at hv
      simpa [shiftZMod8Aut, quotientCounterElem, h₁] using congrArg Multiplicative.toAdd hv
    exact (by decide : ∀ u : ZMod 8, (u = 0 ∨ u = 1 ∨ u = 4 ∨ u = 7) → 4 + u ≠ 1) _ hh₂.2.2 hval2
  have hmul_ne :
      quotientCounterSubgroup.leftCoset ((1 : ShiftZMod8HomGroup) * 1) ≠
        quotientCounterSubgroup.leftCoset (quotientCounterElem * 1) := by
    rwa [HomGroup.mul_one_eq, HomGroup.mul_one_eq]
  exact ⟨hnorm, hnot_surj, hcoset_eq, htw_ne, hmul_ne⟩

end QuotientCounterexample

end QuotientHomGroup

end Papers.arxiv_2101_03333

end
