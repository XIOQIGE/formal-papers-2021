module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Manuel Casas, Xabier García-Martínez,
   Natalia Pacheco-Rego, "On some properties of $\mathsf{Lie}$-centroids of Leibniz algebras",
   arXiv:2107.08210, https://arxiv.org/abs/2107.08210. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Preliminaries on Right Leibniz Algebras, Ideals, Liesation, and Lie-Centroids

Foundational Section 2 and core Section 3 infrastructure for the formalization of
Casas–García-Martínez–Pacheco-Rego, *On some properties of $\mathsf{Lie}$-centroids of Leibniz
algebras* (`arXiv:2107.08210`), built directly on `RightLeibnizRing` and `RightLeibnizAlgebra`.

## Main declarations

- `Papers.arxiv_2107_08210.IsLeftIdeal`, `Papers.arxiv_2107_08210.IsRightIdeal`,
  `Papers.arxiv_2107_08210.RightLeibnizIdeal`: left, right, and two-sided ideals, quotients,
  kernels, and ranges of `RightLeibnizHom`.
- `Papers.arxiv_2107_08210.annIdeal`, `Papers.arxiv_2107_08210.Liesation`,
  `Papers.arxiv_2107_08210.liesationMk`, `Papers.arxiv_2107_08210.liesationLift`:
  the annihilator ideal $\mathfrak{g}^{\mathrm{ann}}$ and the Liesation left adjoint functor.
- `Papers.arxiv_2107_08210.lieBracket`, `Papers.arxiv_2107_08210.lieCommutator`,
  `Papers.arxiv_2107_08210.lieCenter`, `Papers.arxiv_2107_08210.lieCentralizer`,
  `Papers.arxiv_2107_08210.leftCenter`, `Papers.arxiv_2107_08210.lowerLieCentralSeries`,
  `Papers.arxiv_2107_08210.IsLieNilpotentRelative`, `Papers.arxiv_2107_08210.IsLieNilpotent`:
  the symmetrized bracket $[x, y]_{\mathsf{Lie}} = [x, y] + [y, x]$, $\mathsf{Lie}$-commutator,
  $\mathsf{Lie}$-centre, $\mathsf{Lie}$-centraliser, left/right/two-sided centres, and lower
  $\mathsf{Lie}$-central series $\gamma_i^{\mathsf{Lie}}$.
- `Papers.arxiv_2107_08210.IsLieDerivation`, `Papers.arxiv_2107_08210.lieDerivSubmodule`,
  `Papers.arxiv_2107_08210.lieDerivLieSubalgebra`,
  `Papers.arxiv_2107_08210.IsLieCentralDerivation`,
  `Papers.arxiv_2107_08210.lieCentralDerivSubmodule`,
  `Papers.arxiv_2107_08210.IsLieCentroid`, `Papers.arxiv_2107_08210.lieCentroidSubalgebra`,
  `Papers.arxiv_2107_08210.lieAd`, `Papers.arxiv_2107_08210.lieCentralDerivSubmodule_eq_inf`,
  `Papers.arxiv_2107_08210.lieCentralDerivEquiv`: core $\mathsf{Lie}$-derivation, central
  $\mathsf{Lie}$-derivation, and $\mathsf{Lie}$-centroid spaces together with the foundational
  characterizations from `[BCP]`.
- `Papers.arxiv_2107_08210.AffineLeibniz2D`, `Papers.arxiv_2107_08210.SqLeibniz2D`:
  canonical 2-dimensional non-Lie right Leibniz algebras for Section 3–6 examples and
  counterexamples.

## Source correspondence

- `main.tex` (Section 2, lines 102–166; Section 3 core definitions
  and `[BCP]` citations, lines 169–228, 601–629).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_08210

universe u v w

/-! ### 1. Left, right, and two-sided ideals of right Leibniz algebras -/

section Ideals

variable (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- A submodule `H` is a left ideal (in the paper's convention) if `⁅h, g⁆ ∈ H` for all `h ∈ H`
and `g : L`. -/
def IsLeftIdeal (H : Submodule R L) : Prop :=
  ∀ ⦃h : L⦄, h ∈ H → ∀ g : L, ⁅h, g⁆ ∈ H

/-- A submodule `H` is a right ideal (in the paper's convention) if `⁅g, h⁆ ∈ H` for all `h ∈ H`
and `g : L`. -/
def IsRightIdeal (H : Submodule R L) : Prop :=
  ∀ ⦃h : L⦄, h ∈ H → ∀ g : L, ⁅g, h⁆ ∈ H

/-- A two-sided ideal of a right Leibniz `R`-algebra `L`. -/
structure RightLeibnizIdeal extends Submodule R L where
  /-- Closure under right multiplication by elements of `L`. -/
  lie_mem_left' : ∀ {h g : L}, h ∈ carrier → ⁅h, g⁆ ∈ carrier
  /-- Closure under left multiplication by elements of `L`. -/
  lie_mem_right' : ∀ {h g : L}, h ∈ carrier → ⁅g, h⁆ ∈ carrier

end Ideals

namespace RightLeibnizIdeal

section Basic

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- `SetLike` instance on `RightLeibnizIdeal`. -/
instance instSetLike : SetLike (RightLeibnizIdeal R L) L where
  coe I := I.carrier
  coe_injective I₁ I₂ h := by
    rcases I₁ with ⟨⟨⟩⟩; rcases I₂ with ⟨⟨⟩⟩; congr; exact SetLike.coe_injective h

/-- Coercion from a two-sided ideal to its underlying `R`-submodule. -/
instance (priority := mid) instCoeOutSubmodule :
    CoeOut (RightLeibnizIdeal R L) (Submodule R L) :=
  ⟨RightLeibnizIdeal.toSubmodule⟩

/-- `PartialOrder` instance on `RightLeibnizIdeal`. -/
instance instPartialOrder : PartialOrder (RightLeibnizIdeal R L) :=
  .ofSetLike (RightLeibnizIdeal R L)

/-- `AddSubgroupClass` instance on `RightLeibnizIdeal`. -/
instance instAddSubgroupClass : AddSubgroupClass (RightLeibnizIdeal R L) L where
  add_mem := Submodule.add_mem _
  zero_mem I := I.zero_mem'
  neg_mem {I} _ hx := show -_ ∈ I.toSubmodule from neg_mem hx

/-- `SMulMemClass` instance on `RightLeibnizIdeal`. -/
instance instSMulMemClass : SMulMemClass (RightLeibnizIdeal R L) R L where
  smul_mem {I} := SMulMemClass.smul_mem (s := I.toSubmodule)

/-- Every two-sided ideal is a right Leibniz ring under the restricted bracket. -/
instance instRightLeibnizRing (I : RightLeibnizIdeal R L) : RightLeibnizRing ↥I where
  bracket x y := ⟨⁅x.1, y.1⁆, I.lie_mem_left' x.2⟩
  add_lie _ _ _ := Subtype.ext (RightLeibnizRing.add_lie _ _ _)
  lie_add _ _ _ := Subtype.ext (RightLeibnizRing.lie_add _ _ _)
  lie_leibniz _ _ _ := Subtype.ext (RightLeibnizRing.lie_leibniz _ _ _)

/-- Every two-sided ideal is a right Leibniz `R`-algebra under the restricted operations. -/
instance instRightLeibnizAlgebra (I : RightLeibnizIdeal R L) : RightLeibnizAlgebra R ↥I where
  smul_lie _ _ _ := Subtype.ext (RightLeibnizAlgebra.smul_lie _ _ _)
  lie_smul _ _ _ := Subtype.ext (RightLeibnizAlgebra.lie_smul _ _ _)

@[simp, norm_cast] theorem coe_bracket (I : RightLeibnizIdeal R L) (x y : I) :
    ((⁅x, y⁆ : I) : L) = ⁅(x : L), (y : L)⁆ := rfl

@[simp] theorem mem_toSubmodule (I : RightLeibnizIdeal R L) {x : L} :
    x ∈ I.toSubmodule ↔ x ∈ I := Iff.rfl

@[simp] theorem toSubmodule_mk (p : Submodule R L) (hl hr) :
    (⟨p, hl, hr⟩ : RightLeibnizIdeal R L).toSubmodule = p := rfl

@[ext] theorem ext {I₁ I₂ : RightLeibnizIdeal R L} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

theorem toSubmodule_injective :
    Function.Injective (RightLeibnizIdeal.toSubmodule : RightLeibnizIdeal R L → Submodule R L) :=
  fun _ _ h ↦ ext fun x ↦ by rw [← mem_toSubmodule, h, mem_toSubmodule]

@[simp] theorem toSubmodule_inj {I₁ I₂ : RightLeibnizIdeal R L} :
    I₁.toSubmodule = I₂.toSubmodule ↔ I₁ = I₂ :=
  toSubmodule_injective.eq_iff

@[simp] theorem toSubmodule_le_toSubmodule {I₁ I₂ : RightLeibnizIdeal R L} :
    I₁.toSubmodule ≤ I₂.toSubmodule ↔ I₁ ≤ I₂ := Iff.rfl

/-- Closure of a two-sided ideal under right multiplication. -/
theorem lie_mem_left (I : RightLeibnizIdeal R L) {h : L} (hh : h ∈ I) (g : L) : ⁅h, g⁆ ∈ I :=
  I.lie_mem_left' hh

/-- Closure of a two-sided ideal under left multiplication. -/
theorem lie_mem_right (I : RightLeibnizIdeal R L) {h : L} (hh : h ∈ I) (g : L) : ⁅g, h⁆ ∈ I :=
  I.lie_mem_right' hh

/-- The inclusion homomorphism `I → L` of a two-sided ideal. -/
def incl (I : RightLeibnizIdeal R L) : RightLeibnizHom R I L where
  toLinearMap := I.toSubmodule.subtype
  map_lie' _ _ := rfl

@[simp] theorem incl_apply (I : RightLeibnizIdeal R L) (x : I) : I.incl x = x := rfl

/-- The bottom (zero) ideal. -/
instance instBot : Bot (RightLeibnizIdeal R L) :=
  ⟨{ toSubmodule := (⊥ : Submodule R L)
     lie_mem_left' := fun {h g} hh ↦ by
       change h ∈ (⊥ : Submodule R L) at hh
       rw [Submodule.mem_bot] at hh
       change ⁅h, g⁆ ∈ (⊥ : Submodule R L)
       rw [Submodule.mem_bot, hh, RightLeibnizRing.zero_lie]
     lie_mem_right' := fun {h g} hh ↦ by
       change h ∈ (⊥ : Submodule R L) at hh
       rw [Submodule.mem_bot] at hh
       change ⁅g, h⁆ ∈ (⊥ : Submodule R L)
       rw [Submodule.mem_bot, hh, RightLeibnizRing.lie_zero] }⟩

/-- The top ideal. -/
instance instTop : Top (RightLeibnizIdeal R L) :=
  ⟨{ toSubmodule := (⊤ : Submodule R L)
     lie_mem_left' := fun _ ↦ Submodule.mem_top
     lie_mem_right' := fun _ ↦ Submodule.mem_top }⟩

/-- `RightLeibnizIdeal R L` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (RightLeibnizIdeal R L) := ⟨⊥⟩

@[simp] theorem bot_toSubmodule : (⊥ : RightLeibnizIdeal R L).toSubmodule = ⊥ := rfl
@[simp] theorem top_toSubmodule : (⊤ : RightLeibnizIdeal R L).toSubmodule = ⊤ := rfl
@[simp] theorem mem_bot {x : L} : x ∈ (⊥ : RightLeibnizIdeal R L) ↔ x = 0 := Submodule.mem_bot R
@[simp] theorem mem_top {x : L} : x ∈ (⊤ : RightLeibnizIdeal R L) := Submodule.mem_top

/-- Intersection of two-sided ideals. -/
instance instInf : Min (RightLeibnizIdeal R L) :=
  ⟨fun I J ↦
    { toSubmodule := I.toSubmodule ⊓ J.toSubmodule
      lie_mem_left' := fun hh ↦ ⟨I.lie_mem_left hh.1 _, J.lie_mem_left hh.2 _⟩
      lie_mem_right' := fun hh ↦ ⟨I.lie_mem_right hh.1 _, J.lie_mem_right hh.2 _⟩ }⟩

@[simp] theorem inf_toSubmodule (I J : RightLeibnizIdeal R L) :
    (I ⊓ J).toSubmodule = I.toSubmodule ⊓ J.toSubmodule := rfl

@[simp] theorem mem_inf {I J : RightLeibnizIdeal R L} {x : L} :
    x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

/-- Sum of two-sided ideals. -/
instance instSup : Max (RightLeibnizIdeal R L) :=
  ⟨fun I J ↦
    { toSubmodule := I.toSubmodule ⊔ J.toSubmodule
      lie_mem_left' := fun {h g} hh ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hh
        rw [RightLeibnizRing.add_lie]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.lie_mem_left ha g))
          (Submodule.mem_sup_right (J.lie_mem_left hb g))
      lie_mem_right' := fun {h g} hh ↦ by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hh
        rw [RightLeibnizRing.lie_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (I.lie_mem_right ha g))
          (Submodule.mem_sup_right (J.lie_mem_right hb g)) }⟩

@[simp] theorem sup_toSubmodule (I J : RightLeibnizIdeal R L) :
    (I ⊔ J).toSubmodule = I.toSubmodule ⊔ J.toSubmodule := rfl

/-- Preimage of a two-sided ideal along a `RightLeibnizHom`. -/
def comap {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) (J : RightLeibnizIdeal R L₂) : RightLeibnizIdeal R L where
  toSubmodule := J.toSubmodule.comap f.toLinearMap
  lie_mem_left' {h g} hh := by
    change f ⁅h, g⁆ ∈ J.toSubmodule
    rw [f.map_lie]
    exact J.lie_mem_left hh (f g)
  lie_mem_right' {h g} hh := by
    change f ⁅g, h⁆ ∈ J.toSubmodule
    rw [f.map_lie]
    exact J.lie_mem_right hh (f g)

@[simp] theorem comap_toSubmodule {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) (J : RightLeibnizIdeal R L₂) :
    (comap f J).toSubmodule = J.toSubmodule.comap f.toLinearMap := rfl

@[simp] theorem mem_comap {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) (J : RightLeibnizIdeal R L₂) {x : L} :
    x ∈ comap f J ↔ f x ∈ J := Iff.rfl

end Basic

end RightLeibnizIdeal

section HomKer

variable {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
  [RightLeibnizRing L₁] [RightLeibnizAlgebra R L₁]
  [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]

/-- The kernel of a right Leibniz algebra homomorphism as a two-sided ideal. -/
def homKer (f : RightLeibnizHom R L₁ L₂) : RightLeibnizIdeal R L₁ :=
  RightLeibnizIdeal.comap f ⊥

@[simp] theorem homKer_toSubmodule (f : RightLeibnizHom R L₁ L₂) :
    (homKer f).toSubmodule = LinearMap.ker f.toLinearMap := rfl

@[simp] theorem mem_homKer (f : RightLeibnizHom R L₁ L₂) {x : L₁} :
    x ∈ homKer f ↔ f x = 0 := Iff.rfl

theorem homKer_eq_bot (f : RightLeibnizHom R L₁ L₂) :
    homKer f = ⊥ ↔ Function.Injective f := by
  rw [← RightLeibnizIdeal.toSubmodule_inj, homKer_toSubmodule, RightLeibnizIdeal.bot_toSubmodule,
    LinearMap.ker_eq_bot, RightLeibnizHom.coe_toLinearMap]

end HomKer

/-! ### 2. Quotient right Leibniz algebras -/

namespace RightLeibnizIdeal

section QuotientInst

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- Quotient of a right Leibniz algebra by a two-sided ideal. -/
def Quotient (I : RightLeibnizIdeal R L) : Type v := L ⧸ I.toSubmodule

namespace Quotient

variable (I : RightLeibnizIdeal R L)

instance instAddCommGroup : AddCommGroup (Quotient I) :=
  inferInstanceAs (AddCommGroup (L ⧸ I.toSubmodule))

instance instModule : Module R (Quotient I) :=
  inferInstanceAs (Module R (L ⧸ I.toSubmodule))

instance instInhabited : Inhabited (Quotient I) := ⟨0⟩

/-- Canonical quotient map `L → Quotient I`. -/
def mk {I : RightLeibnizIdeal R L} : L → Quotient I := Submodule.Quotient.mk

@[elab_as_elim]
theorem induction_on {I : RightLeibnizIdeal R L} {p : Quotient I → Prop} (q : Quotient I)
    (h : ∀ x : L, p (mk x)) : p q :=
  Submodule.Quotient.induction_on I.toSubmodule q h

/-- Bracket operation on the quotient `Quotient I`. -/
instance instBracket : Bracket (Quotient I) (Quotient I) where
  bracket x y :=
    _root_.Quotient.liftOn₂' x y (fun a b ↦ (mk ⁅a, b⁆ : Quotient I)) fun x₁ x₂ y₁ y₂ h₁ h₂ ↦ by
      apply (Submodule.Quotient.eq I.toSubmodule).mpr
      rw [Submodule.quotientRel_def] at h₁ h₂
      have hdiff : ⁅x₁, x₂⁆ - ⁅y₁, y₂⁆ = ⁅x₁, x₂ - y₂⁆ + ⁅x₁ - y₁, y₂⁆ := by
        simp only [RightLeibnizRing.lie_sub, RightLeibnizRing.sub_lie]; abel
      rw [hdiff]
      exact Submodule.add_mem _ (I.lie_mem_right h₂ x₁) (I.lie_mem_left h₁ y₂)

@[simp] theorem mk_bracket {I : RightLeibnizIdeal R L} (x y : L) :
    (mk ⁅x, y⁆ : Quotient I) = ⁅(mk x : Quotient I), (mk y : Quotient I)⁆ := rfl

private theorem quotient_mk_eq (x : L) : _root_.Quotient.mk'' x = (mk x : Quotient I) := rfl

@[simp] theorem mk_zero {I : RightLeibnizIdeal R L} : (mk (0 : L) : Quotient I) = 0 :=
  Submodule.Quotient.mk_zero _

@[simp] theorem mk_add {I : RightLeibnizIdeal R L} (x y : L) :
    (mk (x + y) : Quotient I) = mk x + mk y :=
  I.toSubmodule.mkQ.map_add x y

@[simp] theorem mk_smul {I : RightLeibnizIdeal R L} (r : R) (x : L) :
    (mk (r • x) : Quotient I) = r • mk x :=
  Submodule.Quotient.mk_smul _ _ _

theorem mk_eq_zero_iff {I : RightLeibnizIdeal R L} {x : L} :
    (mk x : Quotient I) = 0 ↔ x ∈ I :=
  Submodule.Quotient.mk_eq_zero _

theorem mk_surjective {I : RightLeibnizIdeal R L} : Function.Surjective (mk (I := I)) :=
  Submodule.Quotient.mk_surjective _

/-- `RightLeibnizRing` instance on `Quotient I`. -/
instance instRightLeibnizRing : RightLeibnizRing (Quotient I) where
  add_lie x y z := by
    induction x, y, z using _root_.Quotient.inductionOn₃' with | _ a b c =>
    simp only [quotient_mk_eq, ← mk_bracket]; exact congrArg mk (RightLeibnizRing.add_lie a b c)
  lie_add x y z := by
    induction x, y, z using _root_.Quotient.inductionOn₃' with | _ a b c =>
    simp only [quotient_mk_eq, ← mk_bracket]; exact congrArg mk (RightLeibnizRing.lie_add a b c)
  lie_leibniz x y z := by
    induction x, y, z using _root_.Quotient.inductionOn₃' with | _ a b c =>
    simp only [quotient_mk_eq, ← mk_bracket]
    exact congrArg mk (RightLeibnizRing.lie_leibniz a b c)

/-- `RightLeibnizAlgebra R` instance on `Quotient I`. -/
instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (Quotient I) where
  smul_lie r x y := by
    induction x, y using _root_.Quotient.inductionOn₂' with | _ a b =>
    simp only [quotient_mk_eq, ← mk_bracket]
    exact congrArg mk (RightLeibnizAlgebra.smul_lie r a b)
  lie_smul r x y := by
    induction x, y using _root_.Quotient.inductionOn₂' with | _ a b =>
    simp only [quotient_mk_eq, ← mk_bracket]
    exact congrArg mk (RightLeibnizAlgebra.lie_smul r a b)

/-- Quotient map `L → Quotient I` as a `RightLeibnizHom`. -/
def mkQ : RightLeibnizHom R L (Quotient I) where
  toLinearMap := I.toSubmodule.mkQ
  map_lie' _ _ := rfl

@[simp] theorem mkQ_apply (x : L) : mkQ I x = mk x := rfl

theorem mkQ_surjective : Function.Surjective (mkQ I) := mk_surjective

@[simp] theorem homKer_mkQ : homKer (mkQ I) = I := by
  ext x; simp [mkQ_apply, mk_eq_zero_iff]

/-- Universal property of the quotient right Leibniz algebra. -/
def liftQ {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) (hf : I ≤ homKer f) : RightLeibnizHom R (Quotient I) L₂ where
  toLinearMap :=
    I.toSubmodule.liftQ f.toLinearMap
      (by simpa only [← homKer_toSubmodule] using
        RightLeibnizIdeal.toSubmodule_le_toSubmodule.mpr hf)
  map_lie' x y := by
    induction x using induction_on with | _ a =>
    induction y using induction_on with | _ b =>
    change f ⁅a, b⁆ = ⁅f a, f b⁆
    exact f.map_lie a b

@[simp] theorem liftQ_mk {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) (hf : I ≤ homKer f) (x : L) :
    liftQ I f hf (mk x) = f x := rfl

/-- Underlying linear equivalence between `Quotient I` and `L ⧸ I.toSubmodule`. -/
def linearEquiv : Quotient I ≃ₗ[R] (L ⧸ I.toSubmodule) := LinearEquiv.refl R _

end Quotient

end QuotientInst

end RightLeibnizIdeal

/-! ### 3. Symmetrized Lie bracket, annihilator ideal, and Liesation functor -/

section LieBracketAndLiesation

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The symmetrized $\mathsf{Lie}$-bracket `[x, y]_Lie = ⁅x, y⁆ + ⁅y, x⁆`. -/
def lieBracket (x y : L) : L := ⁅x, y⁆ + ⁅y, x⁆

theorem lieBracket_def (x y : L) : lieBracket x y = ⁅x, y⁆ + ⁅y, x⁆ := rfl

theorem lieBracket_comm (x y : L) : lieBracket x y = lieBracket y x :=
  add_comm _ _

@[simp] theorem zero_lieBracket (x : L) : lieBracket (0 : L) x = 0 := by
  simp [lieBracket]

@[simp] theorem lieBracket_zero (x : L) : lieBracket x (0 : L) = 0 := by
  simp [lieBracket]

@[simp] theorem add_lieBracket (x y z : L) :
    lieBracket (x + y) z = lieBracket x z + lieBracket y z := by
  simp only [lieBracket, RightLeibnizRing.add_lie, RightLeibnizRing.lie_add]; abel

@[simp] theorem lieBracket_add (x y z : L) :
    lieBracket x (y + z) = lieBracket x y + lieBracket x z := by
  simp only [lieBracket, RightLeibnizRing.add_lie, RightLeibnizRing.lie_add]; abel

@[simp] theorem neg_lieBracket (x y : L) : lieBracket (-x) y = -lieBracket x y := by
  simp only [lieBracket, RightLeibnizRing.neg_lie, RightLeibnizRing.lie_neg, neg_add]

@[simp] theorem lieBracket_neg (x y : L) : lieBracket x (-y) = -lieBracket x y := by
  simp only [lieBracket, RightLeibnizRing.neg_lie, RightLeibnizRing.lie_neg, neg_add]

@[simp] theorem sub_lieBracket (x y z : L) :
    lieBracket (x - y) z = lieBracket x z - lieBracket y z := by
  simp only [lieBracket, RightLeibnizRing.sub_lie, RightLeibnizRing.lie_sub]; abel

@[simp] theorem lieBracket_sub (x y z : L) :
    lieBracket x (y - z) = lieBracket x y - lieBracket x z := by
  simp only [lieBracket, RightLeibnizRing.lie_sub, RightLeibnizRing.sub_lie]; abel

@[simp] theorem smul_lieBracket (r : R) (x y : L) :
    lieBracket (r • x) y = r • lieBracket x y := by
  simp only [lieBracket, RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, smul_add]

@[simp] theorem lieBracket_smul (r : R) (x y : L) :
    lieBracket x (r • y) = r • lieBracket x y := by
  simp only [lieBracket, RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, smul_add]

/-- Remark `R:identity`: `⁅x, lieBracket y z⁆ = 0` in every right Leibniz ring. -/
@[simp] theorem lie_lieBracket (x y z : L) : ⁅x, lieBracket y z⁆ = 0 :=
  RightLeibnizRing.lie_lie_add_swap x y z

/-- Right Leibniz identity for `lieBracket`: `⁅lieBracket x y, z⁆ = lieBracket ⁅x, z⁆ y + ...`. -/
theorem lieBracket_lie_right (x y z : L) :
    ⁅lieBracket x y, z⁆ = lieBracket ⁅x, z⁆ y + lieBracket x ⁅y, z⁆ := by
  simp only [lieBracket]
  have h1 : ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆ := RightLeibnizRing.lie_right_leibniz x y z
  have h2 : ⁅⁅y, x⁆, z⁆ = ⁅⁅y, z⁆, x⁆ + ⁅y, ⁅x, z⁆⁆ := RightLeibnizRing.lie_right_leibniz y x z
  rw [RightLeibnizRing.add_lie, h1, h2]; abel

/-- Bilinear map `(x, y) ↦ lieBracket x y`. -/
def lieBracketBil : L →ₗ[R] L →ₗ[R] L where
  toFun x :=
    { toFun := fun y ↦ lieBracket x y
      map_add' := fun y z ↦ lieBracket_add x y z
      map_smul' := fun r y ↦ lieBracket_smul r x y }
  map_add' x y := LinearMap.ext fun z ↦ add_lieBracket x y z
  map_smul' r x := LinearMap.ext fun z ↦ smul_lieBracket r x z

@[simp] theorem lieBracketBil_apply (x y : L) : lieBracketBil (R := R) x y = lieBracket x y := rfl

@[simp] theorem map_lieBracket {L₂ : Type w} [RightLeibnizRing L₂] [RightLeibnizAlgebra R L₂]
    (f : RightLeibnizHom R L L₂) (x y : L) : f (lieBracket x y) = lieBracket (f x) (f y) := by
  simp [lieBracket]

variable (R L)

/-- The annihilator ideal $\mathfrak{g}^{\mathrm{ann}}$ spanned by `{⁅x, x⁆ | x : L}`. -/
def annIdeal : RightLeibnizIdeal R L where
  toSubmodule := Submodule.span R {w : L | ∃ x : L, ⁅x, x⁆ = w}
  lie_mem_left' {h g} hh := by
    change h ∈ Submodule.span R {w : L | ∃ x : L, ⁅x, x⁆ = w} at hh
    induction hh using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, rfl⟩ := hx
      have hid : ⁅⁅x, x⁆, g⁆ = ⁅x + ⁅x, g⁆, x + ⁅x, g⁆⁆ - ⁅x, x⁆ - ⁅⁅x, g⁆, ⁅x, g⁆⁆ := by
        have h1 : ⁅x, ⁅x, g⁆⁆ = ⁅⁅x, x⁆, g⁆ - ⁅⁅x, g⁆, x⁆ :=
          RightLeibnizRing.lie_leibniz x x g
        simp only [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, h1]; abel
      rw [hid]
      exact Submodule.sub_mem _
        (Submodule.sub_mem _ (Submodule.subset_span ⟨x + ⁅x, g⁆, rfl⟩)
          (Submodule.subset_span ⟨x, rfl⟩))
        (Submodule.subset_span ⟨⁅x, g⁆, rfl⟩)
    | zero => rw [RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [RightLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [RightLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
  lie_mem_right' {h g} hh := by
    change h ∈ Submodule.span R {w : L | ∃ x : L, ⁅x, x⁆ = w} at hh
    induction hh using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x, rfl⟩ := hx
      rw [RightLeibnizRing.lie_lie_self]
      exact Submodule.zero_mem _
    | zero => rw [RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [RightLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [RightLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha

variable {R L}

theorem lie_self_mem_annIdeal (x : L) : ⁅x, x⁆ ∈ annIdeal R L :=
  Submodule.subset_span ⟨x, rfl⟩

theorem lieBracket_mem_annIdeal (x y : L) : lieBracket x y ∈ annIdeal R L := by
  have hid : lieBracket x y = ⁅x + y, x + y⁆ - ⁅x, x⁆ - ⁅y, y⁆ := by
    simp only [lieBracket, RightLeibnizRing.add_lie, RightLeibnizRing.lie_add]; abel
  rw [hid]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (lie_self_mem_annIdeal (x + y))
    (lie_self_mem_annIdeal x)) (lie_self_mem_annIdeal y)

omit [CommRing R] in
theorem lieBracket_eq_zero_of_lieRing {L' : Type v} [LieRing L'] (x y : L') :
    lieBracket x y = 0 := by
  rw [lieBracket, ← lie_skew y x, add_neg_cancel]

theorem lieBracket_eq_zero_iff_lie_self_eq_zero (h2 : ∀ x : L, (2 : R) • x = 0 → x = 0) :
    (∀ x y : L, lieBracket x y = 0) ↔ ∀ x : L, ⁅x, x⁆ = 0 := by
  refine ⟨fun h x ↦ h2 ⁅x, x⁆ ?_, fun h x y ↦ ?_⟩
  · simpa [lieBracket, two_smul] using h x x
  · have hxy := h (x + y)
    simp only [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, h x, h y, zero_add,
      add_zero] at hxy
    rw [lieBracket, add_comm, hxy]

variable (R L)

/-- The Liesation $\mathfrak{g}_{\mathsf{Lie}} = \mathfrak{g}/\mathfrak{g}^{\mathrm{ann}}$. -/
abbrev Liesation : Type v := (annIdeal R L).Quotient

/-- `LieRing` structure on the Liesation `Liesation R L`. -/
instance instLieRingLiesation : LieRing (Liesation R L) :=
  RightLeibnizRing.toLieRingOfLieSelf fun q ↦ by
    induction q using RightLeibnizIdeal.Quotient.induction_on with | _ x =>
    rw [← RightLeibnizIdeal.Quotient.mk_bracket, RightLeibnizIdeal.Quotient.mk_eq_zero_iff]
    exact lie_self_mem_annIdeal x

/-- `LieAlgebra R` structure on the Liesation `Liesation R L`. -/
instance instLieAlgebraLiesation : LieAlgebra R (Liesation R L) where
  lie_smul r x y := RightLeibnizAlgebra.lie_smul r x y

/-- Canonical quotient homomorphism `L → Liesation R L`. -/
def liesationMk : RightLeibnizHom R L (Liesation R L) :=
  RightLeibnizIdeal.Quotient.mkQ (annIdeal R L)

theorem liesationMk_surjective : Function.Surjective (liesationMk R L) :=
  RightLeibnizIdeal.Quotient.mkQ_surjective (annIdeal R L)

/-- Every right Leibniz homomorphism into a Lie algebra vanishes on `annIdeal R L`. -/
theorem annIdeal_le_homKer_of_lie {M : Type w} [LieRing M] [LieAlgebra R M]
    (f : RightLeibnizHom R L M) : annIdeal R L ≤ homKer f := by
  intro h hh
  change h ∈ Submodule.span R {w : L | ∃ x : L, ⁅x, x⁆ = w} at hh
  rw [mem_homKer]
  induction hh using Submodule.span_induction with
  | mem _ hx => obtain ⟨x, rfl⟩ := hx; rw [f.map_lie, lie_self]
  | zero => exact map_zero f
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r _ _ ha => rw [map_smul, ha, smul_zero]

/-- Universal property of Liesation: any homomorphism into a Lie algebra factors uniquely through
`liesationMk R L`. -/
def liesationLift {M : Type w} [LieRing M] [LieAlgebra R M] (f : RightLeibnizHom R L M) :
    Liesation R L →ₗ⁅R⁆ M where
  toLinearMap := (RightLeibnizIdeal.Quotient.liftQ (annIdeal R L) f
    (annIdeal_le_homKer_of_lie R L f)).toLinearMap
  map_lie' {x y} := by
    induction x using RightLeibnizIdeal.Quotient.induction_on with | _ a =>
    induction y using RightLeibnizIdeal.Quotient.induction_on with | _ b =>
    exact (RightLeibnizIdeal.Quotient.liftQ (annIdeal R L) f
      (annIdeal_le_homKer_of_lie R L f)).map_lie _ _

@[simp] theorem liesationLift_mk {M : Type w} [LieRing M] [LieAlgebra R M]
    (f : RightLeibnizHom R L M) (x : L) :
    liesationLift R L f (liesationMk R L x) = f x := by
  change (RightLeibnizIdeal.Quotient.liftQ (annIdeal R L) f
    (annIdeal_le_homKer_of_lie R L f)) (RightLeibnizIdeal.Quotient.mk x) = f x
  exact RightLeibnizIdeal.Quotient.liftQ_mk _ _ _ x

end LieBracketAndLiesation

/-! ### 4. Lie-commutator, centres, centraliser, and lower Lie-central series -/

section CentresAndSeries

variable (R : Type u) (L : Type v) [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- The $\mathsf{Lie}$-commutator `[M, N]_Lie` of two submodules `M` and `N`. -/
def lieCommutator (M N : Submodule R L) : Submodule R L :=
  Submodule.span R {w : L | ∃ m ∈ M, ∃ n ∈ N, lieBracket m n = w}

variable {R L}

theorem lieCommutator_def (M N : Submodule R L) :
    lieCommutator R L M N = Submodule.span R {w : L | ∃ m ∈ M, ∃ n ∈ N, lieBracket m n = w} :=
  rfl

theorem lieBracket_mem_lieCommutator {M N : Submodule R L} {m n : L} (hm : m ∈ M) (hn : n ∈ N) :
    lieBracket m n ∈ lieCommutator R L M N :=
  Submodule.subset_span ⟨m, hm, n, hn, rfl⟩

theorem lieCommutator_le_iff {M N W : Submodule R L} :
    lieCommutator R L M N ≤ W ↔ ∀ m ∈ M, ∀ n ∈ N, lieBracket m n ∈ W := by
  rw [lieCommutator_def, Submodule.span_le]
  exact ⟨fun h m hm n hn ↦ h ⟨m, hm, n, hn, rfl⟩, fun h _ ⟨m, hm, n, hn, hw⟩ ↦ hw ▸ h m hm n hn⟩

theorem lieCommutator_mono {M₁ M₂ N₁ N₂ : Submodule R L} (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) :
    lieCommutator R L M₁ N₁ ≤ lieCommutator R L M₂ N₂ :=
  lieCommutator_le_iff.mpr fun _ hm _ hn ↦ lieBracket_mem_lieCommutator (hM hm) (hN hn)

theorem lieCommutator_comm (M N : Submodule R L) :
    lieCommutator R L M N = lieCommutator R L N M := by
  refine le_antisymm ?_ ?_ <;>
    exact lieCommutator_le_iff.mpr fun a ha b hb ↦ by
      rw [lieBracket_comm]; exact lieBracket_mem_lieCommutator hb ha

/-- The $\mathsf{Lie}$-commutator of two two-sided ideals is a two-sided ideal. -/
def lieCommutatorIdeal (M N : RightLeibnizIdeal R L) : RightLeibnizIdeal R L where
  toSubmodule := lieCommutator R L M.toSubmodule N.toSubmodule
  lie_mem_left' {h g} hh := by
    change h ∈ lieCommutator R L M.toSubmodule N.toSubmodule at hh
    rw [lieCommutator_def] at hh ⊢
    induction hh using Submodule.span_induction with
    | mem _ hmn =>
      obtain ⟨m, hm, n, hn, rfl⟩ := hmn
      rw [lieBracket_lie_right]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨⁅m, g⁆, M.lie_mem_left hm g, n, hn, rfl⟩)
        (Submodule.subset_span ⟨m, hm, ⁅n, g⁆, N.lie_mem_left hn g, rfl⟩)
    | zero => rw [RightLeibnizRing.zero_lie]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [RightLeibnizRing.add_lie]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [RightLeibnizAlgebra.smul_lie]; exact Submodule.smul_mem _ r ha
  lie_mem_right' {h g} hh := by
    change h ∈ lieCommutator R L M.toSubmodule N.toSubmodule at hh
    rw [lieCommutator_def] at hh ⊢
    induction hh using Submodule.span_induction with
    | mem _ hmn =>
      obtain ⟨m, hm, n, hn, rfl⟩ := hmn
      rw [lie_lieBracket]
      exact Submodule.zero_mem _
    | zero => rw [RightLeibnizRing.lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [RightLeibnizRing.lie_add]; exact Submodule.add_mem _ ha hb
    | smul r _ _ ha => rw [RightLeibnizAlgebra.lie_smul]; exact Submodule.smul_mem _ r ha

@[simp] theorem lieCommutatorIdeal_toSubmodule (M N : RightLeibnizIdeal R L) :
    (lieCommutatorIdeal M N).toSubmodule = lieCommutator R L M.toSubmodule N.toSubmodule := rfl

variable (R L)

/-- The $\mathsf{Lie}$-centre $Z^{\mathsf{Lie}}(\mathfrak{g}) = \{z \mid \forall x,\,
[x, z]_{\mathsf{Lie}} = 0\}$ as a two-sided ideal. -/
def lieCenter : RightLeibnizIdeal R L where
  carrier := {z : L | ∀ x : L, lieBracket x z = 0}
  zero_mem' x := lieBracket_zero x
  add_mem' ha hb x := by rw [lieBracket_add, ha x, hb x, add_zero]
  smul_mem' r z hz x := by rw [lieBracket_smul, hz x, smul_zero]
  lie_mem_left' {z g} hz x := by
    have hzg : ⁅z, g⁆ = -⁅g, z⁆ := eq_neg_of_add_eq_zero_right (hz g)
    have hzx : ⁅z, x⁆ = -⁅x, z⁆ := eq_neg_of_add_eq_zero_right (hz x)
    have h1 : ⁅x, ⁅z, g⁆⁆ = -⁅⁅x, g⁆, z⁆ + ⁅⁅x, z⁆, g⁆ := by
      rw [hzg, RightLeibnizRing.lie_neg, RightLeibnizRing.lie_leibniz]; abel
    have h2 : ⁅⁅z, g⁆, x⁆ = ⁅z, ⁅g, x⁆⁆ + ⁅⁅z, x⁆, g⁆ := by
      rw [RightLeibnizRing.lie_leibniz]; abel
    have hxz : ⁅z, ⁅g, x⁆⁆ = -⁅⁅g, x⁆, z⁆ := eq_neg_of_add_eq_zero_right (hz ⁅g, x⁆)
    have hneg : ⁅⁅z, x⁆, g⁆ = -⁅⁅x, z⁆, g⁆ := by rw [hzx, RightLeibnizRing.neg_lie]
    have hzero : ⁅z, lieBracket g x⁆ = 0 := lie_lieBracket z g x
    have hsum : lieBracket x ⁅z, g⁆ = -lieBracket (lieBracket g x) z := by
      rw [lieBracket, h1, h2, hxz, hneg, lieBracket, lieBracket, RightLeibnizRing.add_lie,
        show ⁅z, ⁅g, x⁆ + ⁅x, g⁆⁆ = 0 from hzero]
      abel
    rw [hsum, hz (lieBracket g x), neg_zero]
  lie_mem_right' {z g} hz x := by
    have hgz : ⁅g, z⁆ = -⁅z, g⁆ := eq_neg_of_add_eq_zero_left (hz g)
    have hzg : ⁅z, g⁆ ∈ {w : L | ∀ y : L, lieBracket y w = 0} := by
      intro y
      have hzg' : ⁅z, g⁆ = -⁅g, z⁆ := eq_neg_of_add_eq_zero_right (hz g)
      have hzx : ⁅z, y⁆ = -⁅y, z⁆ := eq_neg_of_add_eq_zero_right (hz y)
      have h1 : ⁅y, ⁅z, g⁆⁆ = -⁅⁅y, g⁆, z⁆ + ⁅⁅y, z⁆, g⁆ := by
        rw [hzg', RightLeibnizRing.lie_neg, RightLeibnizRing.lie_leibniz]; abel
      have h2 : ⁅⁅z, g⁆, y⁆ = ⁅z, ⁅g, y⁆⁆ + ⁅⁅z, y⁆, g⁆ := by
        rw [RightLeibnizRing.lie_leibniz]; abel
      have hxz : ⁅z, ⁅g, y⁆⁆ = -⁅⁅g, y⁆, z⁆ := eq_neg_of_add_eq_zero_right (hz ⁅g, y⁆)
      have hneg : ⁅⁅z, y⁆, g⁆ = -⁅⁅y, z⁆, g⁆ := by rw [hzx, RightLeibnizRing.neg_lie]
      have hzero : ⁅z, lieBracket g y⁆ = 0 := lie_lieBracket z g y
      have hsum : lieBracket y ⁅z, g⁆ = -lieBracket (lieBracket g y) z := by
        rw [lieBracket, h1, h2, hxz, hneg, lieBracket, lieBracket, RightLeibnizRing.add_lie,
          show ⁅z, ⁅g, y⁆ + ⁅y, g⁆⁆ = 0 from hzero]
        abel
      rw [hsum, hz (lieBracket g y), neg_zero]
    rw [hgz, lieBracket_neg, hzg x, neg_zero]

variable {R L}

@[simp] theorem mem_lieCenter_iff {z : L} :
    z ∈ lieCenter R L ↔ ∀ x : L, lieBracket x z = 0 := Iff.rfl

theorem mem_lieCenter_iff_left {z : L} :
    z ∈ lieCenter R L ↔ ∀ x : L, lieBracket z x = 0 := by
  simp only [mem_lieCenter_iff, lieBracket_comm]

theorem center_le_lieCenter :
    RightLeibnizAlgebra.center R L ≤ (lieCenter R L).toSubmodule := fun z hz x ↦ by
  rw [lieBracket, hz.2 x, hz.1 x, add_zero]

variable (R L)

/-- The $\mathsf{Lie}$-centraliser $C_{\mathfrak{g}}^{\mathsf{Lie}}(\mathfrak{m}, \mathfrak{n})
= \{x \in \mathfrak{g} \mid \forall m \in \mathfrak{m},\, [x, m]_{\mathsf{Lie}} \in
\mathfrak{n}\}$. -/
def lieCentralizer (M N : Submodule R L) : Submodule R L where
  carrier := {x : L | ∀ m ∈ M, lieBracket x m ∈ N}
  zero_mem' m _ := by rw [zero_lieBracket]; exact N.zero_mem
  add_mem' ha hb m hm := by rw [add_lieBracket]; exact N.add_mem (ha m hm) (hb m hm)
  smul_mem' r x hx m hm := by rw [smul_lieBracket]; exact N.smul_mem r (hx m hm)

@[simp] theorem mem_lieCentralizer_iff {M N : Submodule R L} {x : L} :
    x ∈ lieCentralizer R L M N ↔ ∀ m ∈ M, lieBracket x m ∈ N := Iff.rfl

theorem lieCentralizer_top_bot :
    lieCentralizer R L ⊤ ⊥ = (lieCenter R L).toSubmodule := by
  ext x; simp [lieBracket_comm]

/-- The left-centre $Z^l(\mathfrak{g}) = \{z \in \mathfrak{g} \mid \forall x,\, [z, x] = 0\}$
as an `R`-submodule. -/
def leftCenter : Submodule R L where
  carrier := {z : L | ∀ x : L, ⁅z, x⁆ = 0}
  zero_mem' x := RightLeibnizRing.zero_lie x
  add_mem' ha hb x := by rw [RightLeibnizRing.add_lie, ha x, hb x, add_zero]
  smul_mem' r z hz x := by rw [RightLeibnizAlgebra.smul_lie, hz x, smul_zero]

@[simp] theorem mem_leftCenter_iff {z : L} : z ∈ leftCenter R L ↔ ∀ x : L, ⁅z, x⁆ = 0 := Iff.rfl

theorem center_eq_leftCenter_inf_rightAnnihilator :
    RightLeibnizAlgebra.center R L = leftCenter R L ⊓ RightLeibnizAlgebra.rightAnnihilator R L :=
  rfl

/-- Auxiliary 0-indexed lower $\mathsf{Lie}$-central series starting at `N`. -/
def lowerLieCentralSeriesAux (N : Submodule R L) : ℕ → Submodule R L
  | 0 => N
  | k + 1 => lieCommutator R L (lowerLieCentralSeriesAux N k) ⊤

/-- The lower $\mathsf{Lie}$-central series $\gamma_i^{\mathsf{Lie}}(\mathfrak{g}, \mathfrak{n})$
with $\gamma_1^{\mathsf{Lie}} = \mathfrak{n}$ and $\gamma_i^{\mathsf{Lie}} =
[\gamma_{i-1}^{\mathsf{Lie}}, \mathfrak{g}]_{\mathsf{Lie}}$ for $i \ge 2$. -/
def lowerLieCentralSeries (N : Submodule R L) (i : ℕ) : Submodule R L :=
  lowerLieCentralSeriesAux R L N (i - 1)

@[simp] theorem lowerLieCentralSeries_zero (N : Submodule R L) :
    lowerLieCentralSeries R L N 0 = N := rfl

@[simp] theorem lowerLieCentralSeries_one (N : Submodule R L) :
    lowerLieCentralSeries R L N 1 = N := rfl

theorem lowerLieCentralSeries_add_one (N : Submodule R L) {i : ℕ} (hi : 1 ≤ i) :
    lowerLieCentralSeries R L N (i + 1) =
      lieCommutator R L (lowerLieCentralSeries R L N i) ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rfl

theorem lowerLieCentralSeries_two (N : Submodule R L) :
    lowerLieCentralSeries R L N 2 = lieCommutator R L N ⊤ := rfl

@[simp] theorem lowerLieCentralSeries_three (N : Submodule R L) :
    lowerLieCentralSeries R L N 3 = lieCommutator R L (lieCommutator R L N ⊤) ⊤ := rfl

theorem lieBracket_mem_lowerLieCentralSeries_two (x y : L) :
    lieBracket x y ∈ lowerLieCentralSeries R L ⊤ 2 :=
  lieBracket_mem_lieCommutator Submodule.mem_top Submodule.mem_top

theorem lowerLieCentralSeries_two_le_iff {W : Submodule R L} :
    lowerLieCentralSeries R L ⊤ 2 ≤ W ↔ ∀ x y : L, lieBracket x y ∈ W := by
  rw [lowerLieCentralSeries_two, lieCommutator_le_iff]
  exact ⟨fun h x y ↦ h x Submodule.mem_top y Submodule.mem_top, fun h x _ y _ ↦ h x y⟩

/-- Every element of $\gamma_2^{\mathsf{Lie}}(\mathfrak{g}, \mathfrak{n})$ lies in the right
annihilator of `L`. -/
theorem lowerLieCentralSeries_two_le_rightAnnihilator (N : Submodule R L) :
    lowerLieCentralSeries R L N 2 ≤ RightLeibnizAlgebra.rightAnnihilator R L := by
  rw [lowerLieCentralSeries_two, lieCommutator_le_iff]
  intro m _ g _ x
  exact lie_lieBracket x m g

/-- When `N` is a two-sided ideal, every term $\gamma_i^{\mathsf{Lie}}(\mathfrak{g}, \mathfrak{n})$
is a two-sided ideal. -/
def lowerLieCentralSeriesIdeal (N : RightLeibnizIdeal R L) : ℕ → RightLeibnizIdeal R L
  | 0 => N
  | 1 => N
  | k + 2 => lieCommutatorIdeal (lowerLieCentralSeriesIdeal N (k + 1)) ⊤

@[simp] theorem lowerLieCentralSeriesIdeal_toSubmodule (N : RightLeibnizIdeal R L) (i : ℕ) :
    (lowerLieCentralSeriesIdeal R L N i).toSubmodule =
      lowerLieCentralSeries R L N.toSubmodule i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
    have ih := lowerLieCentralSeriesIdeal_toSubmodule N (k + 1)
    rw [lowerLieCentralSeries_add_one R L N.toSubmodule (Nat.succ_le_succ (Nat.zero_le k))]
    change lieCommutator R L (lowerLieCentralSeriesIdeal R L N (k + 1)).toSubmodule ⊤ =
      lieCommutator R L (lowerLieCentralSeries R L N.toSubmodule (k + 1)) ⊤
    rw [ih]

/-- When `N` is a two-sided ideal, `lowerLieCentralSeries` is antitone on `i ≥ 1`. -/
theorem lowerLieCentralSeries_succ_le (N : RightLeibnizIdeal R L) (i : ℕ) :
    lowerLieCentralSeries R L N.toSubmodule (i + 1) ≤
      lowerLieCentralSeries R L N.toSubmodule i := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi
    rw [lowerLieCentralSeries_add_one R L N.toSubmodule hi1, lieCommutator_le_iff]
    intro m hm g _
    rw [← lowerLieCentralSeriesIdeal_toSubmodule] at hm ⊢
    rw [RightLeibnizIdeal.mem_toSubmodule, lieBracket]
    exact Submodule.add_mem _
      ((lowerLieCentralSeriesIdeal R L N i).lie_mem_left hm g)
      ((lowerLieCentralSeriesIdeal R L N i).lie_mem_right hm g)

/-- Remark `R:identity` consequence: `[γ_2^Lie(L), γ_2^Lie(L)]_Lie = ⊥`. -/
theorem lieCommutator_lowerLieCentralSeries_two_eq_bot :
    lieCommutator R L (lowerLieCentralSeries R L ⊤ 2) (lowerLieCentralSeries R L ⊤ 2) = ⊥ := by
  rw [eq_bot_iff, lieCommutator_le_iff]
  intro u hu v hv
  have hu' := lowerLieCentralSeries_two_le_rightAnnihilator R L ⊤ hu
  have hv' := lowerLieCentralSeries_two_le_rightAnnihilator R L ⊤ hv
  rw [Submodule.mem_bot, lieBracket, hv' u, hu' v, add_zero]

/-- `L` is $\mathsf{Lie}$-nilpotent relative to `N` of class `c` when
$\gamma_{c+1}^{\mathsf{Lie}} = 0$ and $\gamma_c^{\mathsf{Lie}} \neq 0$. -/
def IsLieNilpotentRelative (N : Submodule R L) (c : ℕ) : Prop :=
  lowerLieCentralSeries R L N (c + 1) = ⊥ ∧ lowerLieCentralSeries R L N c ≠ ⊥

/-- `L` is $\mathsf{Lie}$-nilpotent of class `c` when `IsLieNilpotentRelative R L ⊤ c`. -/
def IsLieNilpotent (c : ℕ) : Prop :=
  IsLieNilpotentRelative R L ⊤ c

theorem isLieNilpotent_two_iff :
    IsLieNilpotent R L 2 ↔
      lowerLieCentralSeries R L ⊤ 3 = ⊥ ∧ lowerLieCentralSeries R L ⊤ 2 ≠ ⊥ := Iff.rfl

/-- Equivalently, $\gamma_3^{\mathsf{Lie}}(\mathfrak{g}) = \bot$ iff
$\gamma_2^{\mathsf{Lie}}(\mathfrak{g}) \le Z^{\mathsf{Lie}}(\mathfrak{g})$. -/
theorem lowerLieCentralSeries_three_eq_bot_iff :
    lowerLieCentralSeries R L ⊤ 3 = ⊥ ↔
      lowerLieCentralSeries R L ⊤ 2 ≤ (lieCenter R L).toSubmodule := by
  rw [lowerLieCentralSeries_three, eq_bot_iff, lieCommutator_le_iff]
  refine ⟨fun h z hz x ↦ ?_, fun h z hz x _ ↦ ?_⟩
  · exact (Submodule.mem_bot R).mp (lieBracket_comm z x ▸ h z hz x Submodule.mem_top)
  · rw [Submodule.mem_bot]; exact (mem_lieCenter_iff_left.mp (h hz)) x

end CentresAndSeries

/-! ### 5. Lie-derivations, central Lie-derivations, and Lie-centroids -/

/-- Scoped `LieRing` instance on `Module.End R L` under the commutator bracket. -/
scoped instance (priority := 100) instLieRingEnd
    {R : Type u} {L : Type v} [CommRing R] [AddCommGroup L] [Module R L] :
    LieRing (Module.End R L) :=
  LieRing.ofAssociativeRing

section DerivationsAndCentroids

variable {R : Type u} {L : Type v} [CommRing R] [RightLeibnizRing L] [RightLeibnizAlgebra R L]

/-- A linear map `d : L →ₗ[R] L` is a $\mathsf{Lie}$-derivation if
`d [x, y]_Lie = [d x, y]_Lie + [x, d y]_Lie` for all `x, y : L`. -/
def IsLieDerivation (d : L →ₗ[R] L) : Prop :=
  ∀ x y : L, d (lieBracket x y) = lieBracket (d x) y + lieBracket x (d y)

@[simp] theorem isLieDerivation_iff {d : L →ₗ[R] L} :
    IsLieDerivation d ↔
      ∀ x y : L, d (lieBracket x y) = lieBracket (d x) y + lieBracket x (d y) := Iff.rfl

/-- A $\mathsf{Lie}$-derivation `d` is $\mathsf{Lie}$-central if its image is contained in
`lieCenter R L`. -/
def IsLieCentralDerivation (d : L →ₗ[R] L) : Prop :=
  IsLieDerivation d ∧ LinearMap.range d ≤ (lieCenter R L).toSubmodule

@[simp] theorem isLieCentralDerivation_iff {d : L →ₗ[R] L} :
    IsLieCentralDerivation d ↔
      IsLieDerivation d ∧ LinearMap.range d ≤ (lieCenter R L).toSubmodule := Iff.rfl

/-- A linear map `d : L →ₗ[R] L` belongs to the $\mathsf{Lie}$-centroid if
`d [x, y]_Lie = [d x, y]_Lie = [x, d y]_Lie` for all `x, y : L`. -/
def IsLieCentroid (d : L →ₗ[R] L) : Prop :=
  ∀ x y : L, d (lieBracket x y) = lieBracket (d x) y ∧ d (lieBracket x y) = lieBracket x (d y)

@[simp] theorem isLieCentroid_iff {d : L →ₗ[R] L} :
    IsLieCentroid d ↔
      ∀ x y : L,
        d (lieBracket x y) = lieBracket (d x) y ∧ d (lieBracket x y) = lieBracket x (d y) :=
  Iff.rfl

theorem isLieCentroid_iff_left {d : L →ₗ[R] L} :
    IsLieCentroid d ↔ ∀ x y : L, d (lieBracket x y) = lieBracket (d x) y :=
  ⟨fun h x y ↦ (h x y).1, fun h x y ↦ ⟨h x y, by rw [lieBracket_comm x y, h y x, lieBracket_comm]⟩⟩

variable (R L)

/-- The `R`-submodule of $\mathsf{Lie}$-derivations `Der^Lie(L)`. -/
def lieDerivSubmodule : Submodule R (Module.End R L) where
  carrier := {d | IsLieDerivation d}
  zero_mem' _ _ := by simp
  add_mem' hd₁ hd₂ x y := by simp only [LinearMap.add_apply, hd₁ x y, hd₂ x y]; simp; abel
  smul_mem' r d hd x y := by simp only [LinearMap.smul_apply, hd x y]; simp

@[simp] theorem mem_lieDerivSubmodule_iff {d : Module.End R L} :
    d ∈ lieDerivSubmodule R L ↔ IsLieDerivation d := Iff.rfl

/-- The Lie subalgebra `Der^Lie(L) ≤ End_R(L)` under commutator `[d₁, d₂] = d₁ ∘ d₂ - d₂ ∘ d₁`. -/
def lieDerivLieSubalgebra : LieSubalgebra R (Module.End R L) :=
  { lieDerivSubmodule R L with
    lie_mem' := fun {d₁ d₂} hd₁ hd₂ x y ↦ by
      change (d₁ * d₂ - d₂ * d₁) (lieBracket x y) =
        lieBracket ((d₁ * d₂ - d₂ * d₁) x) y + lieBracket x ((d₁ * d₂ - d₂ * d₁) y)
      rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hd₂ x y, hd₁ x y]
      rw [map_add, map_add, hd₁, hd₁, hd₂, hd₂]
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, sub_lieBracket, lieBracket_sub]
      abel }

@[simp] theorem lieDerivLieSubalgebra_toSubmodule :
    (lieDerivLieSubalgebra R L : Submodule R (Module.End R L)) = lieDerivSubmodule R L := rfl

@[simp] theorem mem_lieDerivLieSubalgebra_iff {d : Module.End R L} :
    d ∈ lieDerivLieSubalgebra R L ↔ IsLieDerivation d := Iff.rfl

/-- The `R`-submodule of $\mathsf{Lie}$-central derivations `Der_z^Lie(L)`. -/
def lieCentralDerivSubmodule : Submodule R (Module.End R L) where
  carrier := {d | IsLieCentralDerivation d}
  zero_mem' := ⟨fun _ _ ↦ by simp, by simp⟩
  add_mem' {d₁ d₂} hd₁ hd₂ :=
    ⟨(lieDerivSubmodule R L).add_mem hd₁.1 hd₂.1, by
      rintro _ ⟨x, rfl⟩
      exact (lieCenter R L).add_mem (hd₁.2 ⟨x, rfl⟩) (hd₂.2 ⟨x, rfl⟩)⟩
  smul_mem' r d hd :=
    ⟨(lieDerivSubmodule R L).smul_mem r hd.1, by
      rintro _ ⟨x, rfl⟩
      exact (lieCenter R L).smul_mem r (hd.2 ⟨x, rfl⟩)⟩

@[simp] theorem mem_lieCentralDerivSubmodule_iff {d : Module.End R L} :
    d ∈ lieCentralDerivSubmodule R L ↔ IsLieCentralDerivation d := Iff.rfl

/-- The Lie subalgebra `Der_z^Lie(L) ≤ End_R(L)`. -/
def lieCentralDerivLieSubalgebra : LieSubalgebra R (Module.End R L) :=
  { lieCentralDerivSubmodule R L with
    lie_mem' := fun {d₁ d₂} hd₁ hd₂ ↦
      ⟨(lieDerivLieSubalgebra R L).lie_mem hd₁.1 hd₂.1, by
        rintro _ ⟨x, rfl⟩
        change d₁ (d₂ x) - d₂ (d₁ x) ∈ (lieCenter R L).toSubmodule
        exact (lieCenter R L).sub_mem (hd₁.2 ⟨d₂ x, rfl⟩) (hd₂.2 ⟨d₁ x, rfl⟩)⟩ }

@[simp] theorem lieCentralDerivLieSubalgebra_toSubmodule :
    (lieCentralDerivLieSubalgebra R L : Submodule R (Module.End R L)) =
      lieCentralDerivSubmodule R L := rfl

@[simp] theorem mem_lieCentralDerivLieSubalgebra_iff {d : Module.End R L} :
    d ∈ lieCentralDerivLieSubalgebra R L ↔ IsLieCentralDerivation d := Iff.rfl

/-- The associative subalgebra `Γ^Lie(L) ≤ End_R(L)` of $\mathsf{Lie}$-centroid maps. -/
def lieCentroidSubalgebra : Subalgebra R (Module.End R L) where
  carrier := {d | IsLieCentroid d}
  zero_mem' _ _ := by simp
  add_mem' {d₁ d₂} hd₁ hd₂ x y := by
    refine ⟨?_, ?_⟩
    · simp only [LinearMap.add_apply, (hd₁ x y).1, (hd₂ x y).1, add_lieBracket]
    · simp only [LinearMap.add_apply, (hd₁ x y).2, (hd₂ x y).2, lieBracket_add]
  one_mem' _ _ := ⟨rfl, rfl⟩
  mul_mem' {d₁ d₂} hd₁ hd₂ x y := by
    refine ⟨?_, ?_⟩
    · simp only [mul_apply_eq_comp, (hd₂ x y).1, (hd₁ _ _).1]
    · simp only [mul_apply_eq_comp, (hd₂ x y).2, (hd₁ _ _).2]
  algebraMap_mem' r x y := by
    simp [Algebra.algebraMap_eq_smul_one]

@[simp] theorem mem_lieCentroidSubalgebra_iff {d : Module.End R L} :
    d ∈ lieCentroidSubalgebra R L ↔ IsLieCentroid d := Iff.rfl

/-- The `R`-submodule `Γ^Lie(L) ≤ End_R(L)`. -/
abbrev lieCentroidSubmodule : Submodule R (Module.End R L) :=
  (lieCentroidSubalgebra R L).toSubmodule

/-- The operator `(RR + LL)(x) : y ↦ [x, y]_Lie`. -/
def lieAd : L →ₗ[R] Module.End R L := lieBracketBil

@[simp] theorem lieAd_apply (x y : L) : lieAd R L x y = lieBracket x y := rfl

/-- The submodule `(RR + LL)(L) ⊆ End_R(L)`. -/
def lieAdRange : Submodule R (Module.End R L) := LinearMap.range (lieAd R L)

@[simp] theorem mem_lieAdRange_iff {f : Module.End R L} :
    f ∈ lieAdRange R L ↔ ∃ x : L, lieAd R L x = f := Iff.rfl

variable {R L}

/-- Every element of `Der_z^Lie(L)` annihilates `γ_2^Lie(L)`. -/
theorem lowerLieCentralSeries_two_le_ker_of_mem_lieCentralDeriv {d : Module.End R L}
    (hd : d ∈ lieCentralDerivSubmodule R L) :
    lowerLieCentralSeries R L ⊤ 2 ≤ LinearMap.ker d := by
  rw [lowerLieCentralSeries_two_le_iff]
  intro x y
  rw [LinearMap.mem_ker, hd.1 x y,
    mem_lieCenter_iff_left.mp (hd.2 ⟨x, rfl⟩) y, mem_lieCenter_iff.mp (hd.2 ⟨y, rfl⟩) x, add_zero]

/-- Characterization of `Der_z^Lie(L)`: `d ∈ Der_z^Lie(L)` iff `range d ≤ Z^Lie(L)` and
`γ_2^Lie(L) ≤ ker d`. -/
theorem mem_lieCentralDerivSubmodule_iff_range_and_ker {d : Module.End R L} :
    d ∈ lieCentralDerivSubmodule R L ↔
      LinearMap.range d ≤ (lieCenter R L).toSubmodule ∧
        lowerLieCentralSeries R L ⊤ 2 ≤ LinearMap.ker d := by
  refine ⟨fun hd ↦ ⟨hd.2, lowerLieCentralSeries_two_le_ker_of_mem_lieCentralDeriv hd⟩,
    fun ⟨hr, hk⟩ ↦ ⟨fun x y ↦ ?_, hr⟩⟩
  have hxy : d (lieBracket x y) = 0 :=
    LinearMap.mem_ker.mp (hk (lieBracket_mem_lowerLieCentralSeries_two R L x y))
  rw [hxy, mem_lieCenter_iff_left.mp (hr ⟨x, rfl⟩) y, mem_lieCenter_iff.mp (hr ⟨y, rfl⟩) x,
    add_zero]

/-- `[BCP, Proposition 4.2]`: `Der_z^Lie(L) = Der^Lie(L) ∩ Γ^Lie(L)`. -/
theorem lieCentralDerivSubmodule_eq_inf :
    lieCentralDerivSubmodule R L = lieDerivSubmodule R L ⊓ lieCentroidSubmodule R L := by
  ext d
  simp only [mem_lieCentralDerivSubmodule_iff, Submodule.mem_inf, mem_lieDerivSubmodule_iff,
    Subalgebra.mem_toSubmodule, mem_lieCentroidSubalgebra_iff]
  refine ⟨fun ⟨hd, hz⟩ ↦ ⟨hd, fun x y ↦ ?_⟩, fun ⟨hd, hc⟩ ↦ ⟨hd, fun _ ⟨x, hx⟩ y ↦ ?_⟩⟩
  · have hdx : lieBracket (d x) y = 0 := mem_lieCenter_iff_left.mp (hz ⟨x, rfl⟩) y
    have hdy : lieBracket x (d y) = 0 := mem_lieCenter_iff.mp (hz ⟨y, rfl⟩) x
    rw [hd x y, hdx, hdy, add_zero]; exact ⟨rfl, rfl⟩
  · subst hx
    have h1 := hd x y
    rw [← (hc x y).1, ← (hc x y).2] at h1
    have h2 : d (lieBracket x y) = 0 := by
      have hsub := congrArg (· - d (lieBracket x y)) h1
      simpa using hsub.symm
    rw [lieBracket_comm, ← (hc x y).1, h2]

variable (R L)

/-- `[BCP, Lemma 3.5]`: `Der_z^Lie(L) ≃ₗ[R] ((L / γ_2^Lie(L)) →ₗ[R] Z^Lie(L))`. -/
def lieCentralDerivEquiv :
    lieCentralDerivSubmodule R L ≃ₗ[R]
      ((L ⧸ lowerLieCentralSeries R L ⊤ 2) →ₗ[R] lieCenter R L) where
  toFun d :=
    (lowerLieCentralSeries R L ⊤ 2).liftQ
      (d.1.codRestrict (lieCenter R L).toSubmodule fun x ↦ d.2.2 ⟨x, rfl⟩)
      (fun x hx ↦ LinearMap.mem_ker.mpr <| Subtype.ext <|
        LinearMap.mem_ker.mp <|
          lowerLieCentralSeries_two_le_ker_of_mem_lieCentralDeriv d.2 hx)
  map_add' _ _ := LinearMap.ext fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rfl
  map_smul' _ _ := LinearMap.ext fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rfl
  invFun f :=
    ⟨(lieCenter R L).toSubmodule.subtype.comp
        (f.comp (lowerLieCentralSeries R L ⊤ 2).mkQ),
      mem_lieCentralDerivSubmodule_iff_range_and_ker.mpr
        ⟨by rintro _ ⟨x, rfl⟩; exact (f ((lowerLieCentralSeries R L ⊤ 2).mkQ x)).2,
         fun x hx ↦ by
           rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
             Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero, map_zero]⟩⟩
  left_inv d := by
    ext x; rfl
  right_inv f := LinearMap.ext fun q ↦ by
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rfl

@[simp] theorem lieCentralDerivEquiv_apply (d : lieCentralDerivSubmodule R L) (x : L) :
    ((lieCentralDerivEquiv R L d (Submodule.Quotient.mk x) : lieCenter R L) : L) =
      d.1 x := rfl

@[simp] theorem lieCentralDerivEquiv_symm_apply
    (f : (L ⧸ lowerLieCentralSeries R L ⊤ 2) →ₗ[R] lieCenter R L) (x : L) :
    ((lieCentralDerivEquiv R L).symm f).1 x =
      (f ((lowerLieCentralSeries R L ⊤ 2).mkQ x) : L) := rfl

end DerivationsAndCentroids

/-! ### 6. Concrete 2-dimensional non-Lie right Leibniz witnesses -/

section Concrete2D

/-- The 2-dimensional right Leibniz `R`-algebra with basis `{e, f}` and bracket `⁅e, f⁆ = e`
(zero elsewhere), i.e., `⁅(x₁, x₂), (y₁, y₂)⁆ = (x₁ * y₂, 0)`. -/
@[ext]
structure AffineLeibniz2D (R : Type u) where
  /-- Coefficient of `e`. -/
  fst : R
  /-- Coefficient of `f`. -/
  snd : R

namespace AffineLeibniz2D

variable {R : Type u} [CommRing R]

instance instZero : Zero (AffineLeibniz2D R) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (AffineLeibniz2D R) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (AffineLeibniz2D R) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (AffineLeibniz2D R) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instSMul : SMul R (AffineLeibniz2D R) := ⟨fun r x ↦ ⟨r * x.fst, r * x.snd⟩⟩
instance instBracket : Bracket (AffineLeibniz2D R) (AffineLeibniz2D R) :=
  ⟨fun x y ↦ ⟨x.fst * y.snd, 0⟩⟩

@[simp] theorem zero_fst : (0 : AffineLeibniz2D R).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : AffineLeibniz2D R).snd = 0 := rfl
@[simp] theorem add_fst (x y : AffineLeibniz2D R) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : AffineLeibniz2D R) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : AffineLeibniz2D R) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : AffineLeibniz2D R) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst (x y : AffineLeibniz2D R) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd (x y : AffineLeibniz2D R) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem smul_fst (r : R) (x : AffineLeibniz2D R) : (r • x).fst = r * x.fst := rfl
@[simp] theorem smul_snd (r : R) (x : AffineLeibniz2D R) : (r • x).snd = r * x.snd := rfl
@[simp] theorem bracket_fst (x y : AffineLeibniz2D R) : ⁅x, y⁆.fst = x.fst * y.snd := rfl
@[simp] theorem bracket_snd (x y : AffineLeibniz2D R) : ⁅x, y⁆.snd = 0 := rfl

instance instAddCommGroup : AddCommGroup (AffineLeibniz2D R) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRightLeibnizRing : RightLeibnizRing (AffineLeibniz2D R) where
  add_lie _ _ _ := by ext <;> simp [add_mul]
  lie_add _ _ _ := by ext <;> simp [mul_add]
  lie_leibniz _ _ _ := by ext <;> simp [mul_comm, mul_left_comm]

instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (AffineLeibniz2D R) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  smul_lie _ _ _ := by ext <;> simp [mul_assoc]
  lie_smul _ _ _ := by ext <;> simp [mul_left_comm]

@[simp] theorem lieBracket_fst (x y : AffineLeibniz2D R) :
    (lieBracket x y).fst = x.fst * y.snd + y.fst * x.snd := rfl

@[simp] theorem lieBracket_snd (x y : AffineLeibniz2D R) :
    (lieBracket x y).snd = 0 := by simp [lieBracket]

/-- Linear map on `AffineLeibniz2D R` represented by the 2×2 matrix `[[a, b], [c, d]]`. -/
def mat (a b c d : R) : Module.End R (AffineLeibniz2D R) where
  toFun x := ⟨a * x.fst + b * x.snd, c * x.fst + d * x.snd⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

@[simp] theorem mat_fst (a b c d : R) (x : AffineLeibniz2D R) :
    (mat a b c d x).fst = a * x.fst + b * x.snd := rfl

@[simp] theorem mat_snd (a b c d : R) (x : AffineLeibniz2D R) :
    (mat a b c d x).snd = c * x.fst + d * x.snd := rfl

end AffineLeibniz2D

/-- The 2-dimensional right Leibniz `R`-algebra with basis `{e, f}` and bracket `⁅f, f⁆ = lam • e`
(zero elsewhere), i.e., `⁅(x₁, x₂), (y₁, y₂)⁆ = (lam * x₂ * y₂, 0)`. -/
@[ext]
structure SqLeibniz2D (R : Type u) (lam : R) where
  /-- Coefficient of `e`. -/
  fst : R
  /-- Coefficient of `f`. -/
  snd : R

namespace SqLeibniz2D

variable {R : Type u} [CommRing R] {lam : R}

instance instZero : Zero (SqLeibniz2D R lam) := ⟨⟨0, 0⟩⟩
instance instAdd : Add (SqLeibniz2D R lam) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (SqLeibniz2D R lam) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (SqLeibniz2D R lam) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instSMul : SMul R (SqLeibniz2D R lam) := ⟨fun r x ↦ ⟨r * x.fst, r * x.snd⟩⟩
instance instBracket : Bracket (SqLeibniz2D R lam) (SqLeibniz2D R lam) :=
  ⟨fun x y ↦ ⟨lam * x.snd * y.snd, 0⟩⟩

@[simp] theorem zero_fst : (0 : SqLeibniz2D R lam).fst = 0 := rfl
@[simp] theorem zero_snd : (0 : SqLeibniz2D R lam).snd = 0 := rfl
@[simp] theorem add_fst (x y : SqLeibniz2D R lam) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem add_snd (x y : SqLeibniz2D R lam) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem neg_fst (x : SqLeibniz2D R lam) : (-x).fst = -x.fst := rfl
@[simp] theorem neg_snd (x : SqLeibniz2D R lam) : (-x).snd = -x.snd := rfl
@[simp] theorem sub_fst (x y : SqLeibniz2D R lam) : (x - y).fst = x.fst - y.fst := rfl
@[simp] theorem sub_snd (x y : SqLeibniz2D R lam) : (x - y).snd = x.snd - y.snd := rfl
@[simp] theorem smul_fst (r : R) (x : SqLeibniz2D R lam) : (r • x).fst = r * x.fst := rfl
@[simp] theorem smul_snd (r : R) (x : SqLeibniz2D R lam) : (r • x).snd = r * x.snd := rfl
@[simp] theorem bracket_fst (x y : SqLeibniz2D R lam) :
    ⁅x, y⁆.fst = lam * x.snd * y.snd := rfl
@[simp] theorem bracket_snd (x y : SqLeibniz2D R lam) : ⁅x, y⁆.snd = 0 := rfl

instance instAddCommGroup : AddCommGroup (SqLeibniz2D R lam) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  add_comm _ _ := by ext <;> exact add_comm _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instRightLeibnizRing : RightLeibnizRing (SqLeibniz2D R lam) where
  add_lie _ _ _ := by ext <;> simp [mul_add, add_mul]
  lie_add _ _ _ := by ext <;> simp [mul_add]
  lie_leibniz _ _ _ := by ext <;> simp

instance instRightLeibnizAlgebra : RightLeibnizAlgebra R (SqLeibniz2D R lam) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _
  smul_lie _ _ _ := by ext <;> simp [mul_assoc, mul_left_comm]
  lie_smul _ _ _ := by ext <;> simp [mul_left_comm]

@[simp] theorem lieBracket_fst (x y : SqLeibniz2D R lam) :
    (lieBracket x y).fst = 2 * lam * x.snd * y.snd := by
  change lam * x.snd * y.snd + lam * y.snd * x.snd = 2 * lam * x.snd * y.snd
  ring

@[simp] theorem lieBracket_snd (x y : SqLeibniz2D R lam) :
    (lieBracket x y).snd = 0 := by simp [lieBracket]

/-- Linear map on `SqLeibniz2D R lam` represented by the 2×2 matrix `[[a, b], [c, d]]`. -/
def mat (a b c d : R) : Module.End R (SqLeibniz2D R lam) where
  toFun x := ⟨a * x.fst + b * x.snd, c * x.fst + d * x.snd⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

@[simp] theorem mat_fst (a b c d : R) (x : SqLeibniz2D R lam) :
    (mat a b c d x).fst = a * x.fst + b * x.snd := rfl

@[simp] theorem mat_snd (a b c d : R) (x : SqLeibniz2D R lam) :
    (mat a b c d x).snd = c * x.fst + d * x.snd := rfl

end SqLeibniz2D

end Concrete2D

end Papers.arxiv_2107_08210
