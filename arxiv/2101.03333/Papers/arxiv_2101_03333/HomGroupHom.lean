module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.SetNotation
public import Papers.arxiv_2101_03333.HomGroup

import Mathlib.Data.Set.Lattice.Indexed

/-!
# Hom-group Homomorphisms, Hom-subgroups, Centers, and Compatible Groups

Formalization of Sections 1.3–1.4 of Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and
Esmael Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 926–1032).

## Main declarations

- `HomGroupHom`, `AddHomGroupHom`, `WeakHomGroupHom`, `WeakAddHomGroupHom`: Hom-group
  homomorphisms (preserving the binary operation and intertwining `twist`, unconditionally
  preserving the unit via `HomGroupHom.map_one` / `AddHomGroupHom.map_zero`) and weak
  homomorphisms, together with `HomGroupHom.ofMapMulMapOne` and
  `HomGroupHom.isCommHomGroup_iff_sq_isHom`.
- `AddHomGroupHom.instAddHomGroup`: the regular abelian additive Hom-group structure on `G →ₐₕ H`
  for regular abelian additive Hom-groups `G`, `H` (Proposition 1.18).
- `HomGroupEquiv`, `AddHomGroupEquiv`: Hom-group isomorphisms.
- `RegularCompatGroup`, `RegularCompatAddGroup`: the compatible ordinary group / additive group on
  any regular Hom-group `G` with `x * y = α⁻¹(x *_G y)`, and the canonical isomorphism
  `G ≃ₕ TwistHomGroup (RegularCompatGroup.twistMulEquiv G).toMonoidHom`.
- `HomSubgroup`, `AddHomSubgroup`: Hom-subgroups (`SetLike`, lattice operations `⊥`, `⊤`, `⊓`,
  `sInf`, `HomGroup` instance on subtypes, `HomSubgroup.comap` under regularity).
- `TwoElemZeroInvHomGroup`, `nonRegular_preimage_not_homSubgroup`: counterexample showing that
  the preimage of a Hom-subgroup need not be closed under inversion when `H` is non-regular.
- `HomGroup.center`, `HomGroup.twist_mem_center`, `HomGroup.iterate_twist_mem_center`
  (Lemma 1.26), `TwistHomGroup.twistCenter`,
  `TwistHomGroup.subgroupCenter_subset_preimage_image`: centers of regular Hom-groups and
  twisted Hom-groups.

## Source correspondence

- Section 1.3 (Definitions 1.14–1.16, Propositions 1.17–1.18): `HomGroupHom`, `WeakHomGroupHom`,
  `HomGroupHom.toWeakHomGroupHom`, `HomGroupHom.ofMapMulMapOne`, `HomGroupEquiv`,
  `HomGroupHom.isCommHomGroup_iff_sq_isHom`, `AddHomGroupHom.instAddHomGroup` (Proposition 1.18).
- Section 1.4 (Definition 1.19–Proposition 1.27): `HomSubgroup`, `HomSubgroup.mem_homSubgroup_iff`,
  `HomSubgroup.twist_mem`, `HomSubgroup.twistHomGroupSubgroup` (Example 1.22),
  `HomSubgroup.comap`, `HomGroup.center`, `HomGroup.iterate_twist_mem_center` (Lemma 1.26),
  `TwistHomGroup.twistCenter`.

## Formalization Notes

- Example 1.23 claims that for any Hom-group homomorphism `f : G →ₕ H`
  with `f 1 = 1`, the preimage of any Hom-subgroup `K ≤ H` is a Hom-subgroup of `G`. Every
  Hom-group homomorphism satisfies `f 1 = 1` (`HomGroupHom.map_one`), yet when `H` is
  non-regular, `f` need not commute with inversion and `f⁻¹(K)` can fail to be closed under
  inversion (witnessed by `twoElemBadToZeroInv : TwoElemBadHomGroup →ₕ TwoElemZeroInvHomGroup`
  with `K = {0}`). When `H` is regular (so every homomorphism commutes with inversion via
  `HomGroupHom.map_inv`), `HomSubgroup.comap` holds.
-/

@[expose] public section

namespace Papers.arxiv_2101_03333

open Function

universe u v w

section Homomorphisms

/-- A multiplicative Hom-group homomorphism `f : G → H` preserves multiplication and intertwines
the twist maps: `f (g * h) = f g * f h` and `f (twist g) = twist (f g)`. -/
@[ext]
structure HomGroupHom (G : Type u) (H : Type v) [HomGroup G] [HomGroup H] where
  /-- Underlying function. -/
  toFun : G → H
  /-- Multiplicativity: `f (g * h) = f g * f h`. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g * toFun h
  /-- Intertwining with twists: `f (twist g) = twist (f g)`. -/
  map_twist' : ∀ g : G, toFun (HomGroup.twist g) = HomGroup.twist (toFun g)

/-- An additive Hom-group homomorphism `f : G → H` preserves addition and intertwines the twist
maps: `f (g + h) = f g + f h` and `f (twist g) = twist (f g)`. -/
@[ext]
structure AddHomGroupHom (G : Type u) (H : Type v) [AddHomGroup G] [AddHomGroup H] where
  /-- Underlying function. -/
  toFun : G → H
  /-- Additivity: `f (g + h) = f g + f h`. -/
  map_add' : ∀ g h : G, toFun (g + h) = toFun g + toFun h
  /-- Intertwining with twists: `f (twist g) = twist (f g)`. -/
  map_twist' : ∀ g : G, toFun (AddHomGroup.twist g) = AddHomGroup.twist (toFun g)

@[inherit_doc]
scoped infixr:25 " →ₕ " => HomGroupHom

@[inherit_doc]
scoped infixr:25 " →ₐₕ " => AddHomGroupHom

/-- A weak Hom-group homomorphism is a map intertwining the twist maps. -/
@[ext]
structure WeakHomGroupHom (G : Type u) (H : Type v) [HomGroup G] [HomGroup H] where
  /-- Underlying function. -/
  toFun : G → H
  /-- Intertwining with twists: `f (twist g) = twist (f g)`. -/
  map_twist' : ∀ g : G, toFun (HomGroup.twist g) = HomGroup.twist (toFun g)

/-- An additive weak Hom-group homomorphism is a map intertwining the twist maps. -/
@[ext]
structure WeakAddHomGroupHom (G : Type u) (H : Type v) [AddHomGroup G] [AddHomGroup H] where
  /-- Underlying function. -/
  toFun : G → H
  /-- Intertwining with twists: `f (twist g) = twist (f g)`. -/
  map_twist' : ∀ g : G, toFun (AddHomGroup.twist g) = AddHomGroup.twist (toFun g)

namespace WeakHomGroupHom

instance {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] :
    FunLike (WeakHomGroupHom G H) G H where
  coe := WeakHomGroupHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem map_twist {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : WeakHomGroupHom G H) (g : G) : f (HomGroup.twist g) = HomGroup.twist (f g) :=
  f.map_twist' g

end WeakHomGroupHom

namespace WeakAddHomGroupHom

instance {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H] :
    FunLike (WeakAddHomGroupHom G H) G H where
  coe := WeakAddHomGroupHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem map_twist {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : WeakAddHomGroupHom G H) (g : G) : f (AddHomGroup.twist g) = AddHomGroup.twist (f g) :=
  f.map_twist' g

end WeakAddHomGroupHom

namespace HomGroupHom

instance {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] : FunLike (G →ₕ H) G H where
  coe := HomGroupHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G → H) (hmul : ∀ g h : G, f (g * h) = f g * f h)
    (htwist : ∀ g : G, f (HomGroup.twist g) = HomGroup.twist (f g)) :
    ((⟨f, hmul, htwist⟩ : G →ₕ H) : G → H) = f := rfl

@[simp]
theorem map_mul {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G →ₕ H) (g h : G) : f (g * h) = f g * f h := f.map_mul' g h

@[simp]
theorem map_twist {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G →ₕ H) (g : G) : f (HomGroup.twist g) = HomGroup.twist (f g) := f.map_twist' g

@[simp]
theorem map_iterate_twist {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G →ₕ H) (n : ℕ) (g : G) :
    f (HomGroup.twist^[n] g) = HomGroup.twist^[n] (f g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_twist, ih]

/-- Every Hom-group homomorphism is a weak Hom-group homomorphism. -/
def toWeakHomGroupHom {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G →ₕ H) : WeakHomGroupHom G H := ⟨f, f.map_twist⟩

@[simp]
theorem toWeakHomGroupHom_apply {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G →ₕ H) (g : G) : f.toWeakHomGroupHom g = f g := rfl

/-- Any multiplicative map preserving `1` automatically intertwines the twist maps. -/
theorem map_twist_of_map_mul_map_one {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G → H) (hmul : ∀ g h : G, f (g * h) = f g * f h) (h1 : f 1 = 1) (g : G) :
    f (HomGroup.twist g) = HomGroup.twist (f g) := by
  calc
    f (HomGroup.twist g) = f (1 * g) := by rw [HomGroup.one_mul_eq]
    _ = f 1 * f g := hmul 1 g
    _ = 1 * f g := by rw [h1]
    _ = HomGroup.twist (f g) := HomGroup.one_mul_eq (f g)

/-- Construct a Hom-group homomorphism from a multiplicative map preserving `1`, since preserving
`1` automatically implies intertwining the twist maps. -/
def ofMapMulMapOne {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G → H) (hmul : ∀ g h : G, f (g * h) = f g * f h) (h1 : f 1 = 1) : G →ₕ H :=
  ⟨f, hmul, map_twist_of_map_mul_map_one f hmul h1⟩

@[simp]
theorem ofMapMulMapOne_apply {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G → H) (hmul : ∀ g h : G, f (g * h) = f g * f h) (h1 : f 1 = 1) (g : G) :
    ofMapMulMapOne f hmul h1 g = f g := rfl

/-- Every Hom-group homomorphism unconditionally preserves the identity `1`. -/
@[simp]
theorem map_one {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] (f : G →ₕ H) :
    f 1 = 1 := by
  have hfix : HomGroup.twist (f 1) = f 1 := by rw [← f.map_twist, HomGroup.map_one_twist]
  have hsq : f 1 * f 1 = HomGroup.twist (f 1) := by
    rw [← f.map_mul, HomGroup.one_mul_eq, f.map_twist]
  have h2 : HomGroup.twist^[2] (f 1) = f 1 := by simp [Function.iterate_succ_apply', hfix]
  exact HomGroup.eq_one_of_mul_self_eq_twist_of_twist_sq hsq h2

/-- The identity Hom-group homomorphism. -/
def id (G : Type u) [HomGroup G] : G →ₕ G := ⟨_root_.id, fun _ _ => rfl, fun _ => rfl⟩

@[simp] theorem id_apply {G : Type u} [HomGroup G] (g : G) : id G g = g := rfl

/-- Composition of Hom-group homomorphisms. -/
def comp {G : Type u} {H : Type v} {K : Type w} [HomGroup G] [HomGroup H] [HomGroup K]
    (g : H →ₕ K) (f : G →ₕ H) : G →ₕ K :=
  ⟨fun x => g (f x), fun _ _ => by simp, fun _ => by simp⟩

@[simp]
theorem comp_apply {G : Type u} {H : Type v} {K : Type w}
    [HomGroup G] [HomGroup H] [HomGroup K]
    (g : H →ₕ K) (f : G →ₕ H) (x : G) : comp g f x = g (f x) := rfl

/-- Every Hom-group homomorphism into a regular Hom-group commutes with inversion. -/
@[simp]
theorem map_inv {G : Type u} {H : Type v}
    [HomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) (g : G) : f g⁻¹ = (f g)⁻¹ := by
  have h1 : f (HomGroup.twist^[HomGroup.invIndex g] (g * g⁻¹)) =
      HomGroup.twist^[HomGroup.invIndex g] (f g * f g⁻¹) := by
    rw [f.map_iterate_twist, f.map_mul]
  rw [HomGroup.twist_invIndex_mul_inv, f.map_one] at h1
  have hmul : f g * f g⁻¹ = 1 :=
    HomGroup.iterate_twist_injective (HomGroup.invIndex g)
      (by rw [← h1, HomGroup.iterate_twist_one])
  exact HomGroup.eq_inv_of_mul_eq_one hmul

/-- A regular Hom-group `G` is abelian iff `g ↦ g * g` is a Hom-group homomorphism. -/
theorem isCommHomGroup_iff_sq_isHom (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    IsCommHomGroup G ↔ ∃ f : G →ₕ G, ∀ g : G, f g = g * g := by
  constructor
  · intro _
    exact ⟨⟨fun g => g * g, fun g h => (HomGroup.mul_mul_mul_comm g g h h).symm,
      fun g => (HomGroup.map_mul_twist g g).symm⟩, fun _ => rfl⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun g h => ?_⟩
    have hsq : (g * h) * (g * h) = (g * g) * (h * h) := by simpa [hf] using f.map_mul g h
    have h_assoc_inv : ∀ a b c : G,
        (a * b) * c = HomGroup.twist a * (b * (HomGroup.twistEquiv G).symm c) := fun a b c => by
      calc
        (a * b) * c = (a * b) * HomGroup.twist ((HomGroup.twistEquiv G).symm c) := by simp
        _ = HomGroup.twist a * (b * (HomGroup.twistEquiv G).symm c) :=
              (HomGroup.mul_hom_assoc_eq _ _ _).symm
    have h1 : HomGroup.twist g * (h * (HomGroup.twistEquiv G).symm (g * h)) =
        HomGroup.twist g * (g * (HomGroup.twistEquiv G).symm (h * h)) := by
      rw [← h_assoc_inv g h (g * h), ← h_assoc_inv g g (h * h), hsq]
    have h2 : h * (HomGroup.twistEquiv G).symm (g * h) =
        g * (HomGroup.twistEquiv G).symm (h * h) := HomGroup.mul_left_cancel h1
    have h2' := congrArg (HomGroup.twist^[2]) h2
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      HomGroup.map_mul_twist, HomGroup.twist_twistEquiv_symm] at h2'
    have h3 : HomGroup.twist (h * g) * HomGroup.twist^[2] h =
        HomGroup.twist (g * h) * HomGroup.twist^[2] h := by
      calc
        HomGroup.twist (h * g) * HomGroup.twist^[2] h
            = (HomGroup.twist h * HomGroup.twist g) * HomGroup.twist (HomGroup.twist h) := by
                rw [HomGroup.map_mul_twist, Function.iterate_succ_apply', Function.iterate_one]
        _ = HomGroup.twist (HomGroup.twist h) * (HomGroup.twist g * HomGroup.twist h) :=
              (HomGroup.mul_hom_assoc_eq _ _ _).symm
        _ = HomGroup.twist (HomGroup.twist g) * (HomGroup.twist h * HomGroup.twist h) := h2'
        _ = (HomGroup.twist g * HomGroup.twist h) * HomGroup.twist (HomGroup.twist h) :=
              HomGroup.mul_hom_assoc_eq _ _ _
        _ = HomGroup.twist (g * h) * HomGroup.twist^[2] h := by
              rw [HomGroup.map_mul_twist, Function.iterate_succ_apply', Function.iterate_one]
    exact (HomGroup.twist_injective (HomGroup.mul_right_cancel h3)).symm

end HomGroupHom

namespace AddHomGroupHom

instance {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H] :
    FunLike (G →ₐₕ H) G H where
  coe := AddHomGroupHom.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp]
theorem coe_mk {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G → H) (hadd : ∀ g h : G, f (g + h) = f g + f h)
    (htwist : ∀ g : G, f (AddHomGroup.twist g) = AddHomGroup.twist (f g)) :
    ((⟨f, hadd, htwist⟩ : G →ₐₕ H) : G → H) = f := rfl

@[simp]
theorem map_add {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G →ₐₕ H) (g h : G) : f (g + h) = f g + f h := f.map_add' g h

@[simp]
theorem map_twist {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G →ₐₕ H) (g : G) : f (AddHomGroup.twist g) = AddHomGroup.twist (f g) := f.map_twist' g

@[simp]
theorem map_iterate_twist {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G →ₐₕ H) (n : ℕ) (g : G) :
    f (AddHomGroup.twist^[n] g) = AddHomGroup.twist^[n] (f g) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_twist, ih]

/-- Every additive Hom-group homomorphism is a weak additive Hom-group homomorphism. -/
def toWeakAddHomGroupHom {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G →ₐₕ H) : WeakAddHomGroupHom G H := ⟨f, f.map_twist⟩

@[simp]
theorem toWeakAddHomGroupHom_apply {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G →ₐₕ H) (g : G) : f.toWeakAddHomGroupHom g = f g := rfl

/-- Any additive map preserving `0` automatically intertwines the twist maps. -/
theorem map_twist_of_map_add_map_zero {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G → H) (hadd : ∀ g h : G, f (g + h) = f g + f h) (h0 : f 0 = 0) (g : G) :
    f (AddHomGroup.twist g) = AddHomGroup.twist (f g) := by
  calc
    f (AddHomGroup.twist g) = f (0 + g) := by rw [AddHomGroup.zero_add_eq]
    _ = f 0 + f g := hadd 0 g
    _ = 0 + f g := by rw [h0]
    _ = AddHomGroup.twist (f g) := AddHomGroup.zero_add_eq (f g)

/-- Construct an additive Hom-group homomorphism from an additive map preserving `0`, since
preserving `0` automatically implies intertwining the twist maps. -/
def ofMapAddMapZero {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G → H) (hadd : ∀ g h : G, f (g + h) = f g + f h) (h0 : f 0 = 0) : G →ₐₕ H :=
  ⟨f, hadd, map_twist_of_map_add_map_zero f hadd h0⟩

@[simp]
theorem ofMapAddMapZero_apply {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G → H) (hadd : ∀ g h : G, f (g + h) = f g + f h) (h0 : f 0 = 0) (g : G) :
    ofMapAddMapZero f hadd h0 g = f g := rfl

/-- Every additive Hom-group homomorphism unconditionally preserves `0`. -/
@[simp]
theorem map_zero {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H] (f : G →ₐₕ H) :
    f 0 = 0 := by
  have hfix : AddHomGroup.twist (f 0) = f 0 := by rw [← f.map_twist, AddHomGroup.map_zero_twist]
  have hsq : f 0 + f 0 = AddHomGroup.twist (f 0) := by
    rw [← f.map_add, AddHomGroup.zero_add_eq, f.map_twist]
  have h2 : AddHomGroup.twist^[2] (f 0) = f 0 := by simp [Function.iterate_succ_apply', hfix]
  exact AddHomGroup.eq_zero_of_add_self_eq_twist_of_twist_sq hsq h2

/-- The identity additive Hom-group homomorphism. -/
def id (G : Type u) [AddHomGroup G] : G →ₐₕ G := ⟨_root_.id, fun _ _ => rfl, fun _ => rfl⟩

@[simp] theorem id_apply {G : Type u} [AddHomGroup G] (g : G) : id G g = g := rfl

/-- Composition of additive Hom-group homomorphisms. -/
def comp {G : Type u} {H : Type v} {K : Type w} [AddHomGroup G] [AddHomGroup H] [AddHomGroup K]
    (g : H →ₐₕ K) (f : G →ₐₕ H) : G →ₐₕ K :=
  ⟨fun x => g (f x), fun _ _ => by simp, fun _ => by simp⟩

@[simp]
theorem comp_apply {G : Type u} {H : Type v} {K : Type w}
    [AddHomGroup G] [AddHomGroup H] [AddHomGroup K]
    (g : H →ₐₕ K) (f : G →ₐₕ H) (x : G) : comp g f x = g (f x) := rfl

/-- Every additive Hom-group homomorphism into a regular additive Hom-group commutes with
negation. -/
@[simp]
theorem map_neg {G : Type u} {H : Type v}
    [AddHomGroup G] [AddHomGroup H] [IsRegularAddHomGroup H]
    (f : G →ₐₕ H) (g : G) : f (-g) = -(f g) := by
  have h1 : f (AddHomGroup.twist^[AddHomGroup.negIndex g] (g + -g)) =
      AddHomGroup.twist^[AddHomGroup.negIndex g] (f g + f (-g)) := by
    rw [f.map_iterate_twist, f.map_add]
  rw [AddHomGroup.twist_negIndex_add_neg, f.map_zero] at h1
  have hadd : f g + f (-g) = 0 :=
    AddHomGroup.iterate_twist_injective (AddHomGroup.negIndex g)
      (by rw [← h1, AddHomGroup.iterate_twist_zero])
  exact AddHomGroup.eq_neg_of_add_eq_zero hadd

section HomStructure

section Ops

/-- Pointwise addition of additive Hom-group homomorphisms into a regular abelian additive
Hom-group. -/
instance {G : Type u} {H : Type v} [AddHomGroup G]
    [AddHomGroup H] [IsRegularAddHomGroup H] [IsAddCommHomGroup H] : Add (G →ₐₕ H) where
  add f g :=
    { toFun := fun x => f x + g x
      map_add' := fun x y => by rw [f.map_add, g.map_add, AddHomGroup.add_add_add_comm]
      map_twist' := fun x => by simp }

/-- The zero homomorphism `x ↦ 0` between additive Hom-groups. -/
instance {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H] : Zero (G →ₐₕ H) where
  zero := ⟨fun _ => 0, fun _ _ => by simp, fun _ => by simp⟩

/-- Pointwise negation of additive Hom-group homomorphisms into a regular abelian additive
Hom-group. -/
instance {G : Type u} {H : Type v} [AddHomGroup G]
    [AddHomGroup H] [IsRegularAddHomGroup H] [IsAddCommHomGroup H] : Neg (G →ₐₕ H) where
  neg f :=
    { toFun := fun x => -(f x)
      map_add' := fun x y => by rw [f.map_add, AddHomGroup.add_neg_rev_eq, AddHomGroup.add_comm_eq]
      map_twist' := fun x => by rw [f.map_twist, AddHomGroup.twist_neg] }

@[simp]
theorem add_apply {G : Type u} {H : Type v} [AddHomGroup G]
    [AddHomGroup H] [IsRegularAddHomGroup H] [IsAddCommHomGroup H]
    (f g : G →ₐₕ H) (x : G) : (f + g) x = f x + g x := rfl

@[simp]
theorem zero_apply {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H] (x : G) :
    (0 : G →ₐₕ H) x = 0 := rfl

@[simp]
theorem neg_apply {G : Type u} {H : Type v} [AddHomGroup G]
    [AddHomGroup H] [IsRegularAddHomGroup H] [IsAddCommHomGroup H] (f : G →ₐₕ H) (x : G) :
    (-f) x = -(f x) := rfl

end Ops

/-- The abelian additive Hom-group structure on `G →ₐₕ H` for regular abelian additive
Hom-groups `G`, `H`. -/
instance instAddHomGroup {G : Type u} {H : Type v}
    [AddHomGroup G] [AddHomGroup H] [IsRegularAddHomGroup H] [IsAddCommHomGroup H] :
    AddHomGroup (G →ₐₕ H) where
  twist f := ⟨fun x => AddHomGroup.twist (f x), fun _ _ => by simp, fun x => by rw [f.map_twist]⟩
  add_hom_assoc f g h := DFunLike.ext _ _ fun x => AddHomGroup.add_hom_assoc_eq (f x) (g x) (h x)
  map_add f g := DFunLike.ext _ _ fun x => AddHomGroup.map_add_twist (f x) (g x)
  add_zero f := DFunLike.ext _ _ fun x => AddHomGroup.add_zero_eq (f x)
  zero_add f := DFunLike.ext _ _ fun x => AddHomGroup.zero_add_eq (f x)
  map_zero := DFunLike.ext _ _ fun _ => AddHomGroup.map_zero_twist
  add_neg_rev f g := DFunLike.ext _ _ fun x => AddHomGroup.add_neg_rev_eq (f x) (g x)
  exists_neg_index f :=
    ⟨0, DFunLike.ext _ _ fun x => AddHomGroup.add_neg_self (f x),
      DFunLike.ext _ _ fun x => AddHomGroup.neg_add_self (f x)⟩

@[simp]
theorem twist_apply {G : Type u} {H : Type v}
    [AddHomGroup G] [AddHomGroup H] [IsRegularAddHomGroup H] [IsAddCommHomGroup H]
    (f : G →ₐₕ H) (x : G) : (AddHomGroup.twist f) x = AddHomGroup.twist (f x) := rfl

instance {G : Type u} {H : Type v}
    [AddHomGroup G] [AddHomGroup H] [IsRegularAddHomGroup H] [IsAddCommHomGroup H] :
    IsAddCommHomGroup (G →ₐₕ H) where
  add_comm f g := DFunLike.ext _ _ fun x => AddHomGroup.add_comm_eq (f x) (g x)

instance {G : Type u} {H : Type v}
    [AddHomGroup G] [AddHomGroup H] [IsRegularAddHomGroup H] [IsAddCommHomGroup H] :
    IsRegularAddHomGroup (G →ₐₕ H) where
  bijective_twist := by
    refine ⟨fun f g h => ?_, fun f => ?_⟩
    · ext x
      exact AddHomGroup.twist_injective (DFunLike.congr_fun h x)
    · refine ⟨⟨fun x => (AddHomGroup.twistEquiv H).symm (f x),
        fun _ _ => by simp, fun _ => by simp⟩, ?_⟩
      exact DFunLike.ext _ _ fun x => AddHomGroup.twist_twistEquiv_symm (f x)

end HomStructure

end AddHomGroupHom

/-- A multiplicative Hom-group isomorphism `G ≃ₕ H`. -/
structure HomGroupEquiv (G : Type u) (H : Type v) [HomGroup G] [HomGroup H] where
  /-- Forward map. -/
  toFun : G → H
  /-- Inverse map. -/
  invFun : H → G
  /-- Left inverse proof. -/
  left_inv : LeftInverse invFun toFun
  /-- Right inverse proof. -/
  right_inv : RightInverse invFun toFun
  /-- Multiplicativity of forward map. -/
  map_mul' : ∀ g h : G, toFun (g * h) = toFun g * toFun h
  /-- Twist-intertwining of forward map. -/
  map_twist' : ∀ g : G, toFun (HomGroup.twist g) = HomGroup.twist (toFun g)

/-- An additive Hom-group isomorphism `G ≃ₐₕ H`. -/
structure AddHomGroupEquiv (G : Type u) (H : Type v) [AddHomGroup G] [AddHomGroup H] where
  /-- Forward map. -/
  toFun : G → H
  /-- Inverse map. -/
  invFun : H → G
  /-- Left inverse proof. -/
  left_inv : LeftInverse invFun toFun
  /-- Right inverse proof. -/
  right_inv : RightInverse invFun toFun
  /-- Additivity of forward map. -/
  map_add' : ∀ g h : G, toFun (g + h) = toFun g + toFun h
  /-- Twist-intertwining of forward map. -/
  map_twist' : ∀ g : G, toFun (AddHomGroup.twist g) = AddHomGroup.twist (toFun g)

@[inherit_doc] scoped infixl:25 " ≃ₕ " => HomGroupEquiv
@[inherit_doc] scoped infixl:25 " ≃ₐₕ " => AddHomGroupEquiv

namespace HomGroupEquiv

instance {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] : EquivLike (G ≃ₕ H) G H where
  coe := HomGroupEquiv.toFun
  inv := HomGroupEquiv.invFun
  left_inv := HomGroupEquiv.left_inv
  right_inv := HomGroupEquiv.right_inv
  coe_injective' f g _ _ := by cases f; cases g; congr

@[ext]
theorem ext {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] {f g : G ≃ₕ H}
    (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem map_mul {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (e : G ≃ₕ H) (x y : G) : e (x * y) = e x * e y := e.map_mul' x y

@[simp] theorem map_twist {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (e : G ≃ₕ H) (x : G) : e (HomGroup.twist x) = HomGroup.twist (e x) := e.map_twist' x

/-- View a `HomGroupEquiv` as a `HomGroupHom`. -/
def toHomGroupHom {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (e : G ≃ₕ H) : G →ₕ H := ⟨e.toFun, e.map_mul', e.map_twist'⟩

@[simp] theorem toHomGroupHom_apply {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (e : G ≃ₕ H) (x : G) : e.toHomGroupHom x = e x := rfl

/-- View a `HomGroupEquiv` as a `WeakHomGroupHom`. -/
def toWeakHomGroupHom {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (e : G ≃ₕ H) : WeakHomGroupHom G H := e.toHomGroupHom.toWeakHomGroupHom

@[simp] theorem map_one {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] (e : G ≃ₕ H) :
    e 1 = 1 := e.toHomGroupHom.map_one

@[simp] theorem map_inv {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] [IsRegularHomGroup H]
    (e : G ≃ₕ H) (x : G) : e x⁻¹ = (e x)⁻¹ := e.toHomGroupHom.map_inv x

/-- Underlying `Equiv` of a `HomGroupEquiv`. -/
def toEquiv {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] (e : G ≃ₕ H) : G ≃ H :=
  ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

@[simp] theorem toEquiv_apply {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (e : G ≃ₕ H) (x : G) : e.toEquiv x = e x := rfl

/-- Construct a `HomGroupEquiv` from a bijective `HomGroupHom`. -/
noncomputable def ofBijective {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (f : G →ₕ H) (hf : Bijective f) : G ≃ₕ H :=
  ⟨f, (Equiv.ofBijective f hf).symm, (Equiv.ofBijective f hf).left_inv,
    (Equiv.ofBijective f hf).right_inv, f.map_mul, f.map_twist⟩

/-- Identity isomorphism on a Hom-group. -/
def refl (G : Type u) [HomGroup G] : G ≃ₕ G :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

@[simp] theorem refl_apply {G : Type u} [HomGroup G] (g : G) : refl G g = g := rfl

/-- Inverse of a Hom-group isomorphism. -/
def symm {G : Type u} {H : Type v} [HomGroup G] [HomGroup H] (e : G ≃ₕ H) : H ≃ₕ G where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_mul' x y := by
    apply e.toEquiv.injective
    change e.toFun (e.invFun (x * y)) = e.toFun (e.invFun x * e.invFun y)
    rw [e.map_mul', e.right_inv (x * y), e.right_inv x, e.right_inv y]
  map_twist' x := by
    apply e.toEquiv.injective
    change e.toFun (e.invFun (HomGroup.twist x)) = e.toFun (HomGroup.twist (e.invFun x))
    rw [e.map_twist', e.right_inv (HomGroup.twist x), e.right_inv x]

/-- Composition of Hom-group isomorphisms. -/
def trans {G : Type u} {H : Type v} {K : Type w} [HomGroup G] [HomGroup H] [HomGroup K]
    (e₁ : G ≃ₕ H) (e₂ : H ≃ₕ K) : G ≃ₕ K where
  toFun x := e₂ (e₁ x)
  invFun z := e₁.symm (e₂.symm z)
  left_inv x := by
    change e₁.invFun (e₂.invFun (e₂.toFun (e₁.toFun x))) = x
    rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by
    change e₂.toFun (e₁.toFun (e₁.invFun (e₂.invFun z))) = z
    rw [e₁.right_inv, e₂.right_inv]
  map_mul' _ _ := by simp
  map_twist' _ := by simp

@[simp] theorem symm_apply_apply {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (e : G ≃ₕ H) (x : G) : e.symm (e x) = x := e.left_inv x

@[simp] theorem apply_symm_apply {G : Type u} {H : Type v} [HomGroup G] [HomGroup H]
    (e : G ≃ₕ H) (y : H) : e (e.symm y) = y := e.right_inv y

@[simp] theorem trans_apply {G : Type u} {H : Type v} {K : Type w}
    [HomGroup G] [HomGroup H] [HomGroup K]
    (e₁ : G ≃ₕ H) (e₂ : H ≃ₕ K) (x : G) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end HomGroupEquiv

namespace AddHomGroupEquiv

instance {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H] : EquivLike (G ≃ₐₕ H) G H where
  coe := AddHomGroupEquiv.toFun
  inv := AddHomGroupEquiv.invFun
  left_inv := AddHomGroupEquiv.left_inv
  right_inv := AddHomGroupEquiv.right_inv
  coe_injective' f g _ _ := by cases f; cases g; congr

@[ext]
theorem ext {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H] {f g : G ≃ₐₕ H}
    (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem map_add {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) (x y : G) : e (x + y) = e x + e y := e.map_add' x y

@[simp] theorem map_twist {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) (x : G) : e (AddHomGroup.twist x) = AddHomGroup.twist (e x) := e.map_twist' x

/-- View an `AddHomGroupEquiv` as an `AddHomGroupHom`. -/
def toAddHomGroupHom {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) : G →ₐₕ H := ⟨e.toFun, e.map_add', e.map_twist'⟩

@[simp] theorem toAddHomGroupHom_apply {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) (x : G) : e.toAddHomGroupHom x = e x := rfl

/-- View an `AddHomGroupEquiv` as a `WeakAddHomGroupHom`. -/
def toWeakAddHomGroupHom {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) : WeakAddHomGroupHom G H := e.toAddHomGroupHom.toWeakAddHomGroupHom

@[simp] theorem map_zero {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H] (e : G ≃ₐₕ H) :
    e 0 = 0 := e.toAddHomGroupHom.map_zero

@[simp] theorem map_neg {G : Type u} {H : Type v}
    [AddHomGroup G] [AddHomGroup H] [IsRegularAddHomGroup H]
    (e : G ≃ₐₕ H) (x : G) : e (-x) = -(e x) := e.toAddHomGroupHom.map_neg x

/-- Underlying `Equiv` of an `AddHomGroupEquiv`. -/
def toEquiv {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) : G ≃ H := ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩

@[simp] theorem toEquiv_apply {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) (x : G) : e.toEquiv x = e x := rfl

/-- Construct an `AddHomGroupEquiv` from a bijective `AddHomGroupHom`. -/
noncomputable def ofBijective {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (f : G →ₐₕ H) (hf : Bijective f) : G ≃ₐₕ H :=
  ⟨f, (Equiv.ofBijective f hf).symm, (Equiv.ofBijective f hf).left_inv,
    (Equiv.ofBijective f hf).right_inv, f.map_add, f.map_twist⟩

/-- Identity isomorphism on an additive Hom-group. -/
def refl (G : Type u) [AddHomGroup G] : G ≃ₐₕ G :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

@[simp] theorem refl_apply {G : Type u} [AddHomGroup G] (g : G) : refl G g = g := rfl

/-- Inverse of an additive Hom-group isomorphism. -/
def symm {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) : H ≃ₐₕ G where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_add' x y := by
    apply e.toEquiv.injective
    change e.toFun (e.invFun (x + y)) = e.toFun (e.invFun x + e.invFun y)
    rw [e.map_add', e.right_inv (x + y), e.right_inv x, e.right_inv y]
  map_twist' x := by
    apply e.toEquiv.injective
    change e.toFun (e.invFun (AddHomGroup.twist x)) = e.toFun (AddHomGroup.twist (e.invFun x))
    rw [e.map_twist', e.right_inv (AddHomGroup.twist x), e.right_inv x]

/-- Composition of additive Hom-group isomorphisms. -/
def trans {G : Type u} {H : Type v} {K : Type w}
    [AddHomGroup G] [AddHomGroup H] [AddHomGroup K]
    (e₁ : G ≃ₐₕ H) (e₂ : H ≃ₐₕ K) : G ≃ₐₕ K where
  toFun x := e₂ (e₁ x)
  invFun z := e₁.symm (e₂.symm z)
  left_inv x := by
    change e₁.invFun (e₂.invFun (e₂.toFun (e₁.toFun x))) = x
    rw [e₂.left_inv, e₁.left_inv]
  right_inv z := by
    change e₂.toFun (e₁.toFun (e₁.invFun (e₂.invFun z))) = z
    rw [e₁.right_inv, e₂.right_inv]
  map_add' _ _ := by simp
  map_twist' _ := by simp

@[simp] theorem symm_apply_apply {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) (x : G) : e.symm (e x) = x := e.left_inv x

@[simp] theorem apply_symm_apply {G : Type u} {H : Type v} [AddHomGroup G] [AddHomGroup H]
    (e : G ≃ₐₕ H) (y : H) : e (e.symm y) = y := e.right_inv y

@[simp] theorem trans_apply {G : Type u} {H : Type v} {K : Type w}
    [AddHomGroup G] [AddHomGroup H] [AddHomGroup K]
    (e₁ : G ≃ₐₕ H) (e₂ : H ≃ₐₕ K) (x : G) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

end AddHomGroupEquiv

end Homomorphisms

section RegularCompat

/-- The compatible ordinary group associated to a regular Hom-group `G`, equipped with the
untwisted multiplication `x * y = α⁻¹(x *_G y)`, the same unit `1`, and the same inverse `⁻¹`. -/
@[ext]
structure RegularCompatGroup (G : Type u) where
  /-- Underlying Hom-group element. -/
  val : G

/-- The compatible ordinary additive group associated to a regular additive Hom-group `G`,
equipped with the untwisted addition `x + y = α⁻¹(x +_G y)`, the same zero `0`, and the same
negation `-`. -/
@[ext]
structure RegularCompatAddGroup (G : Type u) where
  /-- Underlying additive Hom-group element. -/
  val : G

namespace RegularCompatGroup

/-- Canonical bijection between `RegularCompatGroup G` and `G`. -/
def equiv {G : Type u} : RegularCompatGroup G ≃ G :=
  ⟨RegularCompatGroup.val, RegularCompatGroup.mk, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem equiv_apply {G : Type u} (x : RegularCompatGroup G) : equiv x = x.val := rfl
@[simp] theorem equiv_symm_apply {G : Type u} (g : G) : equiv.symm g = ⟨g⟩ := rfl

section Group

variable {G : Type u} [HomGroup G]

instance : One (RegularCompatGroup G) := ⟨⟨1⟩⟩
instance : Inv (RegularCompatGroup G) := ⟨fun x => ⟨x.val⁻¹⟩⟩

@[simp] theorem val_one : (1 : RegularCompatGroup G).val = 1 := rfl
@[simp] theorem val_inv (x : RegularCompatGroup G) : x⁻¹.val = x.val⁻¹ := rfl

variable [IsRegularHomGroup G]

noncomputable instance : Mul (RegularCompatGroup G) :=
  ⟨fun x y => ⟨(HomGroup.twistEquiv G).symm (x.val * y.val)⟩⟩

theorem val_mul_def (x y : RegularCompatGroup G) :
    (x * y).val = (HomGroup.twistEquiv G).symm (x.val * y.val) := rfl

@[simp]
theorem val_mul (x y : RegularCompatGroup G) :
    (x * y).val = (HomGroup.twistEquiv G).symm x.val * (HomGroup.twistEquiv G).symm y.val :=
  HomGroup.twistEquiv_symm_mul x.val y.val

theorem hom_mul_eq (x y : RegularCompatGroup G) :
    x.val * y.val = HomGroup.twist (x * y).val := by simp

noncomputable instance : Group (RegularCompatGroup G) where
  mul_assoc a b c := by
    ext
    apply HomGroup.iterate_twist_injective 2
    simpa [Function.iterate_succ_apply'] using (HomGroup.mul_hom_assoc_eq a.val b.val c.val).symm
  one_mul a := by ext; simp
  mul_one a := by ext; simp
  inv_mul_cancel a := by ext; simp

@[simp]
theorem val_div (x y : RegularCompatGroup G) :
    (x / y).val = (HomGroup.twistEquiv G).symm x.val * ((HomGroup.twistEquiv G).symm y.val)⁻¹ := by
  rw [div_eq_mul_inv, val_mul, val_inv, HomGroup.twistEquiv_symm_inv]

noncomputable instance [IsCommHomGroup G] : CommGroup (RegularCompatGroup G) where
  mul_comm a b := by ext; apply HomGroup.twist_injective; simp [HomGroup.mul_comm_eq]

end Group

/-- The twist map of a regular Hom-group `G` induces a group automorphism of
`RegularCompatGroup G`. -/
noncomputable def twistMulEquiv (G : Type u) [HomGroup G] [IsRegularHomGroup G] :
    RegularCompatGroup G ≃* RegularCompatGroup G where
  toFun x := ⟨HomGroup.twist x.val⟩
  invFun x := ⟨(HomGroup.twistEquiv G).symm x.val⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp

@[simp] theorem val_twistMulEquiv {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    (x : RegularCompatGroup G) : (twistMulEquiv G x).val = HomGroup.twist x.val := rfl

@[simp] theorem val_twistMulEquiv_symm {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    (x : RegularCompatGroup G) :
    ((twistMulEquiv G).symm x).val = (HomGroup.twistEquiv G).symm x.val := rfl

/-- Every regular Hom-group `G` is canonically isomorphic to the twisted Hom-group of its
compatible group `RegularCompatGroup G` along `twistMulEquiv G`. -/
noncomputable def toTwistHomGroupEquiv {G : Type u} [HomGroup G] [IsRegularHomGroup G] :
    G ≃ₕ TwistHomGroup (twistMulEquiv G).toMonoidHom where
  toFun g := ⟨⟨g⟩⟩
  invFun x := x.val.val
  left_inv _ := rfl
  right_inv x := by cases x with | mk u => cases u; rfl
  map_mul' g h := by
    ext
    change g * h = (twistMulEquiv G (⟨g⟩ * ⟨h⟩)).val
    simp
  map_twist' _ := rfl

theorem val_toTwistHomGroupEquiv {G : Type u} [HomGroup G] [IsRegularHomGroup G] (g : G) :
    (toTwistHomGroupEquiv g).val = ⟨g⟩ := rfl

theorem toTwistHomGroupEquiv_symm_apply {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    (x : TwistHomGroup (twistMulEquiv G).toMonoidHom) :
    toTwistHomGroupEquiv.symm x = x.val.val := rfl

end RegularCompatGroup

namespace RegularCompatAddGroup

/-- Canonical bijection between `RegularCompatAddGroup G` and `G`. -/
def equiv {G : Type u} : RegularCompatAddGroup G ≃ G :=
  ⟨RegularCompatAddGroup.val, RegularCompatAddGroup.mk, fun _ => rfl, fun _ => rfl⟩

@[simp] theorem equiv_apply {G : Type u} (x : RegularCompatAddGroup G) : equiv x = x.val := rfl
@[simp] theorem equiv_symm_apply {G : Type u} (g : G) : equiv.symm g = ⟨g⟩ := rfl

section AddGroup

variable {G : Type u} [AddHomGroup G]

instance : Zero (RegularCompatAddGroup G) := ⟨⟨0⟩⟩
instance : Neg (RegularCompatAddGroup G) := ⟨fun x => ⟨-x.val⟩⟩

@[simp] theorem val_zero : (0 : RegularCompatAddGroup G).val = 0 := rfl
@[simp] theorem val_neg (x : RegularCompatAddGroup G) : (-x).val = -x.val := rfl

variable [IsRegularAddHomGroup G]

noncomputable instance : Add (RegularCompatAddGroup G) :=
  ⟨fun x y => ⟨(AddHomGroup.twistEquiv G).symm (x.val + y.val)⟩⟩

theorem val_add_def (x y : RegularCompatAddGroup G) :
    (x + y).val = (AddHomGroup.twistEquiv G).symm (x.val + y.val) := rfl

@[simp]
theorem val_add (x y : RegularCompatAddGroup G) :
    (x + y).val =
      (AddHomGroup.twistEquiv G).symm x.val + (AddHomGroup.twistEquiv G).symm y.val :=
  AddHomGroup.twistEquiv_symm_add x.val y.val

theorem hom_add_eq (x y : RegularCompatAddGroup G) :
    x.val + y.val = AddHomGroup.twist (x + y).val := by simp

noncomputable instance : AddGroup (RegularCompatAddGroup G) where
  add_assoc a b c := by
    ext
    apply AddHomGroup.iterate_twist_injective 2
    simpa [Function.iterate_succ_apply'] using
      (AddHomGroup.add_hom_assoc_eq a.val b.val c.val).symm
  zero_add a := by ext; simp
  add_zero a := by ext; simp
  neg_add_cancel a := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp]
theorem val_sub (x y : RegularCompatAddGroup G) :
    (x - y).val =
      (AddHomGroup.twistEquiv G).symm x.val + -((AddHomGroup.twistEquiv G).symm y.val) := by
  rw [sub_eq_add_neg, val_add, val_neg, AddHomGroup.twistEquiv_symm_neg]

noncomputable instance [IsAddCommHomGroup G] : AddCommGroup (RegularCompatAddGroup G) where
  add_comm a b := by ext; apply AddHomGroup.twist_injective; simp [AddHomGroup.add_comm_eq]

end AddGroup

/-- The twist map of a regular additive Hom-group `G` induces an additive group automorphism of
`RegularCompatAddGroup G`. -/
noncomputable def twistAddEquiv (G : Type u) [AddHomGroup G] [IsRegularAddHomGroup G] :
    RegularCompatAddGroup G ≃+ RegularCompatAddGroup G where
  toFun x := ⟨AddHomGroup.twist x.val⟩
  invFun x := ⟨(AddHomGroup.twistEquiv G).symm x.val⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_add' x y := by ext; simp

@[simp] theorem val_twistAddEquiv {G : Type u} [AddHomGroup G] [IsRegularAddHomGroup G]
    (x : RegularCompatAddGroup G) : (twistAddEquiv G x).val = AddHomGroup.twist x.val := rfl

@[simp] theorem val_twistAddEquiv_symm {G : Type u} [AddHomGroup G] [IsRegularAddHomGroup G]
    (x : RegularCompatAddGroup G) :
    ((twistAddEquiv G).symm x).val = (AddHomGroup.twistEquiv G).symm x.val := rfl

/-- Every regular additive Hom-group `G` is canonically isomorphic to the additive twisted
Hom-group of its compatible additive group `RegularCompatAddGroup G` along `twistAddEquiv G`. -/
noncomputable def toAddTwistHomGroupEquiv {G : Type u} [AddHomGroup G] [IsRegularAddHomGroup G] :
    G ≃ₐₕ AddTwistHomGroup (twistAddEquiv G).toAddMonoidHom where
  toFun g := ⟨⟨g⟩⟩
  invFun x := x.val.val
  left_inv _ := rfl
  right_inv x := by cases x with | mk u => cases u; rfl
  map_add' g h := by
    ext
    change g + h = (twistAddEquiv G (⟨g⟩ + ⟨h⟩)).val
    simp
  map_twist' _ := rfl

theorem val_toAddTwistHomGroupEquiv {G : Type u} [AddHomGroup G] [IsRegularAddHomGroup G]
    (g : G) : (toAddTwistHomGroupEquiv g).val = ⟨g⟩ := rfl

theorem toAddTwistHomGroupEquiv_symm_apply
    {G : Type u} [AddHomGroup G] [IsRegularAddHomGroup G]
    (x : AddTwistHomGroup (twistAddEquiv G).toAddMonoidHom) :
    toAddTwistHomGroupEquiv.symm x = x.val.val := rfl

end RegularCompatAddGroup

end RegularCompat

section HomSubgroups

/-- A Hom-subgroup of a multiplicative Hom-group `G` is a subset containing `1` and closed under
multiplication and inversion. Note that closure under `twist` follows automatically from
`1 * h = twist h`. -/
structure HomSubgroup (G : Type u) [HomGroup G] where
  /-- Underlying carrier set. -/
  carrier : Set G
  /-- Closure under identity `1`. -/
  one_mem' : (1 : G) ∈ carrier
  /-- Closure under multiplication. -/
  mul_mem' : ∀ {a b : G}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  /-- Closure under inversion. -/
  inv_mem' : ∀ {a : G}, a ∈ carrier → a⁻¹ ∈ carrier

/-- An additive Hom-subgroup of an additive Hom-group `G` is a subset containing `0` and closed
under addition and negation. -/
structure AddHomSubgroup (G : Type u) [AddHomGroup G] where
  /-- Underlying carrier set. -/
  carrier : Set G
  /-- Closure under zero. -/
  zero_mem' : (0 : G) ∈ carrier
  /-- Closure under addition. -/
  add_mem' : ∀ {a b : G}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  /-- Closure under negation. -/
  neg_mem' : ∀ {a : G}, a ∈ carrier → -a ∈ carrier

namespace HomSubgroup

variable {G : Type u} [HomGroup G]

instance : SetLike (HomSubgroup G) G where
  coe H := H.carrier
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr

@[ext]
theorem ext {H K : HomSubgroup G} (h : ∀ g : G, g ∈ H ↔ g ∈ K) : H = K := SetLike.ext h

@[simp]
theorem mem_carrier {H : HomSubgroup G} {g : G} : g ∈ H.carrier ↔ g ∈ H := Iff.rfl

theorem one_mem (H : HomSubgroup G) : (1 : G) ∈ H := H.one_mem'

theorem mul_mem {H : HomSubgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H) : a * b ∈ H :=
  H.mul_mem' ha hb

theorem inv_mem {H : HomSubgroup G} {a : G} (ha : a ∈ H) : a⁻¹ ∈ H := H.inv_mem' ha

/-- Every Hom-subgroup is closed under the twist map: `a ∈ H → twist a ∈ H`. -/
theorem twist_mem {H : HomSubgroup G} {a : G} (ha : a ∈ H) : HomGroup.twist a ∈ H := by
  rw [← HomGroup.one_mul_eq]
  exact H.mul_mem H.one_mem ha

/-- Iterates of the twist map preserve any Hom-subgroup. -/
theorem iterate_twist_mem {H : HomSubgroup G} {a : G} (ha : a ∈ H) (k : ℕ) :
    HomGroup.twist^[k] a ∈ H := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [Function.iterate_succ_apply']; exact H.twist_mem ih

instance (H : HomSubgroup G) : Mul H := ⟨fun x y => ⟨x.1 * y.1, H.mul_mem x.2 y.2⟩⟩
instance (H : HomSubgroup G) : One H := ⟨⟨1, H.one_mem⟩⟩
instance (H : HomSubgroup G) : Inv H := ⟨fun x => ⟨x.1⁻¹, H.inv_mem x.2⟩⟩

@[simp] theorem coe_mul {H : HomSubgroup G} (x y : H) : ((x * y : H) : G) = x.1 * y.1 := rfl
@[simp] theorem coe_one {H : HomSubgroup G} : ((1 : H) : G) = 1 := rfl
@[simp] theorem coe_inv {H : HomSubgroup G} (x : H) : ((x⁻¹ : H) : G) = x.1⁻¹ := rfl

/-- Any Hom-subgroup `H ≤ G` inherits a canonical `HomGroup` structure. -/
instance instHomGroup (H : HomSubgroup G) : HomGroup H where
  twist x := ⟨HomGroup.twist x.1, H.twist_mem x.2⟩
  mul_hom_assoc a b c := Subtype.ext (HomGroup.mul_hom_assoc_eq a.1 b.1 c.1)
  map_mul a b := Subtype.ext (HomGroup.map_mul_twist a.1 b.1)
  mul_one a := Subtype.ext (HomGroup.mul_one_eq a.1)
  one_mul a := Subtype.ext (HomGroup.one_mul_eq a.1)
  map_one := Subtype.ext HomGroup.map_one_twist
  mul_inv_rev a b := Subtype.ext (HomGroup.mul_inv_rev_eq a.1 b.1)
  exists_inv_index a := by
    have hind : ∀ (n : ℕ) (x : H),
        (((fun u : H => (⟨HomGroup.twist u.1, H.twist_mem u.2⟩ : H))^[n] x : H) : G) =
          HomGroup.twist^[n] x.1 := fun n x => by
      induction n generalizing x with
      | zero => rfl
      | succ n ih => simp [Function.iterate_succ_apply', ih]
    exact ⟨HomGroup.invIndex a.1,
      Subtype.ext ((hind _ _).trans (HomGroup.twist_invIndex_mul_inv a.1)),
      Subtype.ext ((hind _ _).trans (HomGroup.twist_invIndex_inv_mul a.1))⟩

@[simp]
theorem coe_twist {H : HomSubgroup G} (x : H) :
    ((HomGroup.twist x : H) : G) = HomGroup.twist x.1 := rfl

/-- The inclusion map `H →ₕ G` of a Hom-subgroup into the ambient Hom-group. -/
def subtype (H : HomSubgroup G) : H →ₕ G where
  toFun := Subtype.val
  map_mul' _ _ := rfl
  map_twist' _ := rfl

@[simp]
theorem subtype_apply {H : HomSubgroup G} (x : H) : H.subtype x = x.1 := rfl

/-- A subset of `G` is a Hom-subgroup iff it contains `1`, is closed under `*`, and is closed
under `⁻¹`. -/
theorem mem_homSubgroup_iff (S : Set G) :
    (∃ H : HomSubgroup G, (H : Set G) = S) ↔
      (1 : G) ∈ S ∧ (∀ a b : G, a ∈ S → b ∈ S → a * b ∈ S) ∧ (∀ a : G, a ∈ S → a⁻¹ ∈ S) := by
  constructor
  · rintro ⟨H, rfl⟩
    exact ⟨H.one_mem, fun _ _ ha hb => H.mul_mem ha hb, fun _ ha => H.inv_mem ha⟩
  · rintro ⟨h1, hmul, hinv⟩
    exact ⟨⟨S, h1, @hmul, @hinv⟩, rfl⟩

/-- The trivial Hom-subgroup `{1}` when `1⁻¹ = 1` (satisfied in particular by any regular
Hom-group). -/
def botOfInvOne (h1 : (1 : G)⁻¹ = 1) : HomSubgroup G where
  carrier := {(1 : G)}
  one_mem' := rfl
  mul_mem' := by rintro a b rfl rfl; simp
  inv_mem' := by rintro a rfl; exact h1

instance [IsRegularHomGroup G] : Bot (HomSubgroup G) := ⟨botOfInvOne HomGroup.inv_one⟩

@[simp]
theorem mem_bot [IsRegularHomGroup G] {g : G} : g ∈ (⊥ : HomSubgroup G) ↔ g = 1 := Iff.rfl

instance : Top (HomSubgroup G) where
  top := ⟨Set.univ, trivial, fun _ _ => trivial, fun _ => trivial⟩

@[simp]
theorem mem_top (g : G) : g ∈ (⊤ : HomSubgroup G) := trivial

instance : Min (HomSubgroup G) where
  min H K :=
    { carrier := (H : Set G) ∩ (K : Set G)
      one_mem' := ⟨H.one_mem, K.one_mem⟩
      mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => ⟨H.mul_mem ha1 hb1, K.mul_mem ha2 hb2⟩
      inv_mem' := fun ⟨ha1, ha2⟩ => ⟨H.inv_mem ha1, K.inv_mem ha2⟩ }

@[simp]
theorem mem_inf {H K : HomSubgroup G} {g : G} : g ∈ H ⊓ K ↔ g ∈ H ∧ g ∈ K := Iff.rfl

instance : InfSet (HomSubgroup G) where
  sInf S :=
    { carrier := ⋂ H ∈ S, (H : Set G)
      one_mem' := Set.mem_iInter₂.mpr fun H _ => H.one_mem
      mul_mem' := fun ha hb => Set.mem_iInter₂.mpr fun H hH =>
        H.mul_mem (Set.mem_iInter₂.mp ha H hH) (Set.mem_iInter₂.mp hb H hH)
      inv_mem' := fun ha => Set.mem_iInter₂.mpr fun H hH =>
        H.inv_mem (Set.mem_iInter₂.mp ha H hH) }

@[simp]
theorem mem_sInf {S : Set (HomSubgroup G)} {g : G} : g ∈ sInf S ↔ ∀ H ∈ S, g ∈ H :=
  Set.mem_iInter₂

/-- For an ordinary group `G`, an endomorphism `φ : G →* G`, and an `φ`-invariant subgroup
`H ≤ G`, the twist `H_φ` is a Hom-subgroup of `G_φ`. -/
def twistHomGroupSubgroup {A : Type u} [Group A] (φ : A →* A)
    (H : Subgroup A) (hH : ∀ x ∈ H, φ x ∈ H) : HomSubgroup (TwistHomGroup φ) where
  carrier := {x : TwistHomGroup φ | x.val ∈ H}
  one_mem' := H.one_mem
  mul_mem' ha hb := hH _ (H.mul_mem ha hb)
  inv_mem' ha := H.inv_mem ha

@[simp]
theorem mem_twistHomGroupSubgroup {A : Type u} [Group A] (φ : A →* A)
    (H : Subgroup A) (hH : ∀ x ∈ H, φ x ∈ H) (x : TwistHomGroup φ) :
    x ∈ twistHomGroupSubgroup φ H hH ↔ x.val ∈ H := Iff.rfl

/-- Preimage of a Hom-subgroup under a Hom-group homomorphism into a regular Hom-group. -/
def comap {H : Type v} [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) (K : HomSubgroup H) : HomSubgroup G where
  carrier := f ⁻¹' (K : Set H)
  one_mem' := by change f 1 ∈ K; rw [f.map_one]; exact K.one_mem
  mul_mem' ha hb := by change f (_ * _) ∈ K; rw [f.map_mul]; exact K.mul_mem ha hb
  inv_mem' ha := by change f _ ∈ K; rw [f.map_inv]; exact K.inv_mem ha

@[simp]
theorem mem_comap {H : Type v} [HomGroup H] [IsRegularHomGroup H]
    (f : G →ₕ H) (K : HomSubgroup H) (g : G) :
    g ∈ K.comap f ↔ f g ∈ K := Iff.rfl

end HomSubgroup

namespace AddHomSubgroup

variable {G : Type u} [AddHomGroup G]

instance : SetLike (AddHomSubgroup G) G where
  coe H := H.carrier
  coe_injective H₁ H₂ h := by cases H₁; cases H₂; congr

@[ext]
theorem ext {H K : AddHomSubgroup G} (h : ∀ g : G, g ∈ H ↔ g ∈ K) : H = K := SetLike.ext h

theorem zero_mem (H : AddHomSubgroup G) : (0 : G) ∈ H := H.zero_mem'

theorem add_mem {H : AddHomSubgroup G} {a b : G} (ha : a ∈ H) (hb : b ∈ H) : a + b ∈ H :=
  H.add_mem' ha hb

theorem neg_mem {H : AddHomSubgroup G} {a : G} (ha : a ∈ H) : -a ∈ H := H.neg_mem' ha

theorem twist_mem {H : AddHomSubgroup G} {a : G} (ha : a ∈ H) : AddHomGroup.twist a ∈ H := by
  rw [← AddHomGroup.zero_add_eq]
  exact H.add_mem H.zero_mem ha

instance (H : AddHomSubgroup G) : Add H := ⟨fun x y => ⟨x.1 + y.1, H.add_mem x.2 y.2⟩⟩
instance (H : AddHomSubgroup G) : Zero H := ⟨⟨0, H.zero_mem⟩⟩
instance (H : AddHomSubgroup G) : Neg H := ⟨fun x => ⟨-x.1, H.neg_mem x.2⟩⟩

@[simp] theorem coe_add {H : AddHomSubgroup G} (x y : H) : ((x + y : H) : G) = x.1 + y.1 := rfl
@[simp] theorem coe_zero {H : AddHomSubgroup G} : ((0 : H) : G) = 0 := rfl
@[simp] theorem coe_neg {H : AddHomSubgroup G} (x : H) : ((-x : H) : G) = -x.1 := rfl

instance instAddHomGroup (H : AddHomSubgroup G) : AddHomGroup H where
  twist x := ⟨AddHomGroup.twist x.1, H.twist_mem x.2⟩
  add_hom_assoc a b c := Subtype.ext (AddHomGroup.add_hom_assoc_eq a.1 b.1 c.1)
  map_add a b := Subtype.ext (AddHomGroup.map_add_twist a.1 b.1)
  add_zero a := Subtype.ext (AddHomGroup.add_zero_eq a.1)
  zero_add a := Subtype.ext (AddHomGroup.zero_add_eq a.1)
  map_zero := Subtype.ext AddHomGroup.map_zero_twist
  add_neg_rev a b := Subtype.ext (AddHomGroup.add_neg_rev_eq a.1 b.1)
  exists_neg_index a := by
    have hind : ∀ (n : ℕ) (x : H),
        (((fun u : H => (⟨AddHomGroup.twist u.1, H.twist_mem u.2⟩ : H))^[n] x : H) : G) =
          AddHomGroup.twist^[n] x.1 := fun n x => by
      induction n generalizing x with
      | zero => rfl
      | succ n ih => simp [Function.iterate_succ_apply', ih]
    exact ⟨AddHomGroup.negIndex a.1,
      Subtype.ext ((hind _ _).trans (AddHomGroup.twist_negIndex_add_neg a.1)),
      Subtype.ext ((hind _ _).trans (AddHomGroup.twist_negIndex_neg_add a.1))⟩

@[simp]
theorem coe_twist {H : AddHomSubgroup G} (x : H) :
    ((AddHomGroup.twist x : H) : G) = AddHomGroup.twist x.1 := rfl

/-- The inclusion map `H →ₐₕ G` of an additive Hom-subgroup into the ambient additive Hom-group. -/
def subtype (H : AddHomSubgroup G) : H →ₐₕ G where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_twist' _ := rfl

@[simp]
theorem subtype_apply {H : AddHomSubgroup G} (x : H) : H.subtype x = x.1 := rfl

instance : Top (AddHomSubgroup G) where
  top := ⟨Set.univ, trivial, fun _ _ => trivial, fun _ => trivial⟩

@[simp]
theorem mem_top (g : G) : g ∈ (⊤ : AddHomSubgroup G) := trivial

instance : Min (AddHomSubgroup G) where
  min H K :=
    { carrier := (H : Set G) ∩ (K : Set G)
      zero_mem' := ⟨H.zero_mem, K.zero_mem⟩
      add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => ⟨H.add_mem ha1 hb1, K.add_mem ha2 hb2⟩
      neg_mem' := fun ⟨ha1, ha2⟩ => ⟨H.neg_mem ha1, K.neg_mem ha2⟩ }

@[simp]
theorem mem_inf {H K : AddHomSubgroup G} {g : G} : g ∈ H ⊓ K ↔ g ∈ H ∧ g ∈ K := Iff.rfl

instance : InfSet (AddHomSubgroup G) where
  sInf S :=
    { carrier := ⋂ H ∈ S, (H : Set G)
      zero_mem' := Set.mem_iInter₂.mpr fun H _ => H.zero_mem
      add_mem' := fun ha hb => Set.mem_iInter₂.mpr fun H hH =>
        H.add_mem (Set.mem_iInter₂.mp ha H hH) (Set.mem_iInter₂.mp hb H hH)
      neg_mem' := fun ha => Set.mem_iInter₂.mpr fun H hH =>
        H.neg_mem (Set.mem_iInter₂.mp ha H hH) }

@[simp]
theorem mem_sInf {S : Set (AddHomSubgroup G)} {g : G} : g ∈ sInf S ↔ ∀ H ∈ S, g ∈ H :=
  Set.mem_iInter₂

/-- Preimage of an additive Hom-subgroup under an additive Hom-group homomorphism into a regular
additive Hom-group. -/
def comap {H : Type v} [AddHomGroup H] [IsRegularAddHomGroup H]
    (f : G →ₐₕ H) (K : AddHomSubgroup H) : AddHomSubgroup G where
  carrier := f ⁻¹' (K : Set H)
  zero_mem' := by change f 0 ∈ K; rw [f.map_zero]; exact K.zero_mem
  add_mem' ha hb := by change f (_ + _) ∈ K; rw [f.map_add]; exact K.add_mem ha hb
  neg_mem' ha := by change f _ ∈ K; rw [f.map_neg]; exact K.neg_mem ha

@[simp]
theorem mem_comap {H : Type v} [AddHomGroup H] [IsRegularAddHomGroup H]
    (f : G →ₐₕ H) (K : AddHomSubgroup H) (g : G) :
    g ∈ K.comap f ↔ f g ∈ K := Iff.rfl

end AddHomSubgroup

end HomSubgroups

section PreimageCounterexample

/-- A 2-element Hom-group on `Fin 2` identical in multiplication, unit `0`, and twist `α _ = 0`
to `TwoElemBadHomGroup`, except with `inv _ = 0`. Together with the identity homomorphism
`TwoElemBadHomGroup →ₕ TwoElemZeroInvHomGroup`, this refutes the general claim that preimages
of Hom-subgroups under Hom-group homomorphisms are Hom-subgroups when `H` is non-regular. -/
@[ext]
structure TwoElemZeroInvHomGroup where
  /-- Underlying `Fin 2` value. -/
  val : Fin 2
  deriving DecidableEq

instance : HomGroup TwoElemZeroInvHomGroup where
  mul x y := ⟨if x.val = 1 ∧ y.val = 1 then 1 else 0⟩
  one := ⟨0⟩
  inv _ := ⟨0⟩
  twist _ := ⟨0⟩
  mul_hom_assoc g h k := by
    cases g with | mk g =>
    cases h with | mk h =>
    cases k with | mk k =>
    have hdec : ∀ a b c : Fin 2,
        (⟨if (0 : Fin 2) = 1 ∧ (if b = 1 ∧ c = 1 then (1 : Fin 2) else 0) = 1 then 1 else 0⟩ :
          TwoElemZeroInvHomGroup) =
        ⟨if (if a = 1 ∧ b = 1 then (1 : Fin 2) else 0) = 1 ∧ (0 : Fin 2) = 1 then 1 else 0⟩ := by
      decide
    exact hdec g h k
  map_mul _ _ := by
    have hdec : (⟨0⟩ : TwoElemZeroInvHomGroup) =
        ⟨if (0 : Fin 2) = 1 ∧ (0 : Fin 2) = 1 then 1 else 0⟩ := by decide
    exact hdec
  mul_one g := by
    cases g with | mk g =>
    have hdec : ∀ a : Fin 2,
        (⟨if a = 1 ∧ (0 : Fin 2) = 1 then 1 else 0⟩ : TwoElemZeroInvHomGroup) = ⟨0⟩ := by decide
    exact hdec g
  one_mul g := by
    cases g with | mk g =>
    have hdec : ∀ a : Fin 2,
        (⟨if (0 : Fin 2) = 1 ∧ a = 1 then 1 else 0⟩ : TwoElemZeroInvHomGroup) = ⟨0⟩ := by decide
    exact hdec g
  map_one := rfl
  mul_inv_rev _ _ := rfl
  exists_inv_index _ := ⟨1, rfl, rfl⟩

/-- The Hom-group homomorphism `TwoElemBadHomGroup →ₕ TwoElemZeroInvHomGroup` given by
`x ↦ ⟨x.val⟩`. -/
def twoElemBadToZeroInv : TwoElemBadHomGroup →ₕ TwoElemZeroInvHomGroup where
  toFun x := ⟨x.val⟩
  map_mul' _ _ := rfl
  map_twist' _ := rfl

/-- Counterexample: `{⟨0⟩}` is a Hom-subgroup of `TwoElemZeroInvHomGroup`, and
`twoElemBadToZeroInv 1 = 1`, yet the preimage of `{⟨0⟩}` is not closed under inversion in
`TwoElemBadHomGroup`. -/
theorem nonRegular_preimage_not_homSubgroup :
    let K : HomSubgroup TwoElemZeroInvHomGroup := HomSubgroup.botOfInvOne rfl
    twoElemBadToZeroInv 1 = 1 ∧
      ¬ ∃ H : HomSubgroup TwoElemBadHomGroup,
        (H : Set TwoElemBadHomGroup) =
          twoElemBadToZeroInv ⁻¹' (K : Set TwoElemZeroInvHomGroup) := by
  intro K
  refine ⟨rfl, ?_⟩
  rintro ⟨H, hH⟩
  have h1 : (1 : TwoElemBadHomGroup)⁻¹ ∈ H := H.inv_mem H.one_mem
  rw [Set.ext_iff] at hH
  have hmem : twoElemBadToZeroInv ((1 : TwoElemBadHomGroup)⁻¹) = 1 :=
    (hH ((1 : TwoElemBadHomGroup)⁻¹)).mp h1
  have hne : twoElemBadToZeroInv ((1 : TwoElemBadHomGroup)⁻¹) ≠ 1 := by decide
  exact hne hmem

end PreimageCounterexample

section Centers

/-- The center `Z(G)` of a regular Hom-group `G`, consisting of elements commuting with every
element of `G`. -/
def HomGroup.center (G : Type u) [HomGroup G] [IsRegularHomGroup G] : HomSubgroup G where
  carrier := {g : G | ∀ x : G, g * x = x * g}
  one_mem' x := by simp [HomGroup.one_mul_eq, HomGroup.mul_one_eq]
  mul_mem' {a b} ha hb x := by
    calc
      (a * b) * x = (a * b) * HomGroup.twist ((HomGroup.twistEquiv G).symm x) := by simp
      _ = HomGroup.twist a * (b * (HomGroup.twistEquiv G).symm x) :=
            (HomGroup.mul_hom_assoc_eq _ _ _).symm
      _ = HomGroup.twist a * ((HomGroup.twistEquiv G).symm x * b) := by
            rw [hb ((HomGroup.twistEquiv G).symm x)]
      _ = HomGroup.twist a * ((HomGroup.twistEquiv G).symm x *
            HomGroup.twist ((HomGroup.twistEquiv G).symm b)) := by simp
      _ = (a * (HomGroup.twistEquiv G).symm x) * HomGroup.twist (HomGroup.twist
            ((HomGroup.twistEquiv G).symm b)) := HomGroup.mul_hom_assoc_eq _ _ _
      _ = ((HomGroup.twistEquiv G).symm x * a) * HomGroup.twist b := by
            rw [ha ((HomGroup.twistEquiv G).symm x), HomGroup.twist_twistEquiv_symm]
      _ = HomGroup.twist ((HomGroup.twistEquiv G).symm x) * (a * b) :=
            (HomGroup.mul_hom_assoc_eq _ _ _).symm
      _ = x * (a * b) := by simp
  inv_mem' {a} ha x := by
    apply HomGroup.mul_right_cancel (g := HomGroup.twist a)
    have hL : (a⁻¹ * x) * HomGroup.twist a = HomGroup.twist a⁻¹ * (x * a) :=
      (HomGroup.mul_hom_assoc_eq a⁻¹ x a).symm
    have hR : (x * a⁻¹) * HomGroup.twist a = HomGroup.twist x * (a⁻¹ * a) :=
      (HomGroup.mul_hom_assoc_eq x a⁻¹ a).symm
    rw [hL, ← ha x, HomGroup.mul_hom_assoc_eq a⁻¹ a x, HomGroup.inv_mul_self,
      HomGroup.one_mul_eq, hR, HomGroup.inv_mul_self, HomGroup.mul_one_eq]

@[simp]
theorem HomGroup.mem_center {G : Type u} [HomGroup G] [IsRegularHomGroup G] {g : G} :
    g ∈ HomGroup.center G ↔ ∀ x : G, g * x = x * g := Iff.rfl

/-- If `g ∈ Z(G)` in a regular Hom-group, then `twist g ∈ Z(G)`. -/
theorem HomGroup.twist_mem_center {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    {g : G} (hg : g ∈ HomGroup.center G) :
    HomGroup.twist g ∈ HomGroup.center G := by
  intro x
  calc
    HomGroup.twist g * x = (1 * g) * HomGroup.twist ((HomGroup.twistEquiv G).symm x) := by
      simp [HomGroup.one_mul_eq]
    _ = HomGroup.twist 1 * (g * (HomGroup.twistEquiv G).symm x) :=
          (HomGroup.mul_hom_assoc_eq _ _ _).symm
    _ = HomGroup.twist 1 * ((HomGroup.twistEquiv G).symm x * g) := by
          rw [hg ((HomGroup.twistEquiv G).symm x)]
    _ = (1 * (HomGroup.twistEquiv G).symm x) * HomGroup.twist g :=
          HomGroup.mul_hom_assoc_eq 1 ((HomGroup.twistEquiv G).symm x) g
    _ = x * HomGroup.twist g := by simp [HomGroup.one_mul_eq]

/-- If `g ∈ Z(G)` in a regular Hom-group, then `twist^[k] g ∈ Z(G)` for all `k : ℕ`. -/
theorem HomGroup.iterate_twist_mem_center {G : Type u} [HomGroup G] [IsRegularHomGroup G]
    {g : G} (hg : g ∈ HomGroup.center G) (k : ℕ) :
    HomGroup.twist^[k] g ∈ HomGroup.center G := by
  induction k with
  | zero => exact hg
  | succ k ih => rw [Function.iterate_succ_apply']; exact HomGroup.twist_mem_center ih

namespace TwistHomGroup

/-- The twisted center `Z_φ(G) = {g ∈ G | ∀ x, φ(g * x) = φ(x * g)}` of a group `G` with
endomorphism `φ`. -/
def twistCenter {G : Type u} [Group G] (φ : G →* G) : Subgroup G where
  carrier := {g : G | ∀ x : G, φ (g * x) = φ (x * g)}
  one_mem' x := by simp
  mul_mem' {a b} ha hb x := by
    simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
    rw [mul_assoc, hb x, ← mul_assoc, ha x, mul_assoc]
  inv_mem' {a} ha x := by
    simp only [Set.mem_ofPred_eq, map_mul, map_inv] at ha ⊢
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ha x, mul_assoc, mul_inv_cancel, mul_one]

@[simp]
theorem mem_twistCenter {G : Type u} [Group G] (φ : G →* G) {g : G} :
    g ∈ twistCenter φ ↔ ∀ x : G, φ (g * x) = φ (x * g) := Iff.rfl

/-- Inclusion `Z(G) ⊆ φ⁻¹(φ(Z(G)))` for any group endomorphism `φ`. -/
theorem subgroupCenter_subset_preimage_image {G : Type u} [Group G] (φ : G →* G) :
    (Subgroup.center G : Set G) ⊆ φ ⁻¹' (φ '' (Subgroup.center G : Set G)) :=
  fun g hg => ⟨g, hg, rfl⟩

/-- Inclusion `φ⁻¹(φ(Z(G))) ⊆ Z_φ(G)` for any group endomorphism `φ`. -/
theorem preimage_image_center_subset_twistCenter {G : Type u} [Group G] (φ : G →* G) :
    φ ⁻¹' (φ '' (Subgroup.center G : Set G)) ⊆ (twistCenter φ : Set G) := by
  rintro g ⟨h, hh, hgh⟩ x
  rw [map_mul, ← hgh, ← map_mul, hh.comm x, map_mul, hgh, ← map_mul]

/-- If `φ` is injective, then `Z_φ(G) = Z(G)`. -/
theorem twistCenter_eq_center_of_injective {G : Type u} [Group G] {φ : G →* G}
    (hinj : Injective φ) : twistCenter φ = Subgroup.center G := by
  ext g
  simp only [mem_twistCenter, Subgroup.mem_center_iff]
  exact ⟨fun hg x => (hinj (hg x)).symm, fun hg x => by rw [hg x]⟩

/-- If `φ` is injective and `φ(Z(G)) ⊆ Z(G)`, then `Z_φ(G)` lifts to a Hom-subgroup of
`TwistHomGroup φ`. -/
def twistCenterHomSubgroup {G : Type u} [Group G] {φ : G →* G}
    (hinj : Injective φ) (hinv : ∀ g ∈ Subgroup.center G, φ g ∈ Subgroup.center G) :
    HomSubgroup (TwistHomGroup φ) :=
  HomSubgroup.twistHomGroupSubgroup φ (twistCenter φ) fun g hg => by
    rw [twistCenter_eq_center_of_injective hinj] at hg ⊢
    exact hinv g hg

end TwistHomGroup

end Centers

end Papers.arxiv_2101_03333

end
