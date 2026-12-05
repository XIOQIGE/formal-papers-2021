module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Noncommutative
   Henselizations", arXiv:2101.08098 (v1), https://arxiv.org/abs/2101.08098. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Colimit.DirectLimit
public import Papers.arxiv_2101_08098.LFExtensions

import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.Jacobson.MulOpposite

/-!
# Left and Right Henselizations of Perfect Pairs

This module formalizes Subsection 3.5 (Theorem 3.4, `\label{NHenselCom}`) of Masood Aryapoor,
*Noncommutative Henselizations* (`arXiv:2101.08098v1`):

1. **Direct limit of `LFext(A, I)` in the category of pairs**: for a perfect pair `(A, I)`,
   unique transition morphisms `lfTransitionHom hA h` assemble `(E.Carrier)_{E ∈ LFext(A, I)}`
   into a directed system of noncommutative rings (`instDirectedSystemLFExtension`), yielding
   the colimit pair `(LFColimitRing hA, lfColimitIdeal hA)`, which is a Jacobson pair with
   residue ring canonically isomorphic to `A ⧸ I`.
2. **Existence and universal property of the left Henselization (Theorem 3.4,
   `\label{NHenselCom}`)**: applying the reflector $\digamma : \mathcal{P} \to \mathcal{P}_0$ to
   `(LFColimitRing hA, lfColimitIdeal hA)` produces the left Henselian perfect pair
   `(LeftHenselizationRing hA, leftHenselizationIdeal hA)` together with the canonical morphism of
   pairs `leftHenselizationHom hA : (A, I) → (A^{lh}, I^{lh})`. Every morphism of pairs
   `ϕ : (A, I) → (B, K)` into a left Henselian perfect pair `(B, K)` factors uniquely through
   `leftHenselizationHom hA` (`existsUnique_leftHenselizationLift`), and any two left
   Henselizations of `(A, I)` are uniquely isomorphic (`existsUnique_ringEquiv_leftHenselization`).
3. **Right Henselizations and commutative-residue comparison**: passing to the opposite ring
   `Aᵐᵒᵖ` yields the right Henselization `(RightHenselizationRing hA, rightHenselizationIdeal hA)`
   with its universal property (`existsUnique_rightHenselizationLift`). Whenever `A ⧸ I` is
   commutative, left and right Henselizations coincide up to unique isomorphism
   (`existsUnique_ringEquiv_left_right_of_commQuot`).

## Main declarations

* `Papers.«arxiv-2101.08098».LFColimitRing`, `Papers.«arxiv-2101.08098».lfColimitIdeal`,
  `Papers.«arxiv-2101.08098».ofLFExtension`: direct limit of `LFext(A, I)` in the category of pairs.
* `Papers.«arxiv-2101.08098».LeftHenselizationRing`,
  `Papers.«arxiv-2101.08098».leftHenselizationIdeal`,
  `Papers.«arxiv-2101.08098».leftHenselizationHom`: the left Henselization `(A^{lh}, I^{lh})` and
  canonical morphism `ϕ^{lh} : (A, I) → (A^{lh}, I^{lh})`.
* `Papers.«arxiv-2101.08098».isLeftHenselianPair_leftHenselization`,
  `Papers.«arxiv-2101.08098».isPerfectPair_leftHenselization`,
  `Papers.«arxiv-2101.08098».existsUnique_leftHenselizationLift`: Theorem 3.4
  (`\label{NHenselCom}`).
* `Papers.«arxiv-2101.08098».RightHenselizationRing`,
  `Papers.«arxiv-2101.08098».rightHenselizationIdeal`,
  `Papers.«arxiv-2101.08098».rightHenselizationHom`,
  `Papers.«arxiv-2101.08098».existsUnique_rightHenselizationLift`,
  `Papers.«arxiv-2101.08098».existsUnique_ringEquiv_left_right_of_commQuot`: right Henselizations
  and coincidence with left Henselizations when `A ⧸ I` is commutative.

## Source correspondence

* `Noncommutative_Henselization_Masood_Arxiv.tex`
  (`arXiv:2101.08098v1`):
  - Subsection 3.5 (*Left Henselizations*, `\label{NHenselCom}`): `LFColimitRing`,
    `lfColimitIdeal`, `LeftHenselizationRing`, `leftHenselizationIdeal`, `leftHenselizationHom`,
    `isLeftHenselianPair_leftHenselization`, `existsUnique_leftHenselizationLift`,
    `existsUnique_ringEquiv_leftHenselization`, `RightHenselizationRing`,
    `rightHenselizationIdeal`, `rightHenselizationHom`, `existsUnique_rightHenselizationLift`,
    `existsUnique_ringEquiv_left_right_of_commQuot`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2101_08098

open Polynomial MulOpposite

/-! ### 1. Directed system and colimit of `LFext(A, I)` in the category of pairs -/

section LFColimit

variable {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]

/-- Unique transition morphism `E₁.Carrier →+* E₂.Carrier` for `h : E₁ ≤ E₂` in `LFext(A, I)`
over a perfect pair `(A, I)`. -/
noncomputable def lfTransitionHom (_hA : IsPerfectPair A I) {E₁ E₂ : LFExtension A I}
    (h : E₁ ≤ E₂) : E₁.Carrier →+* E₂.Carrier :=
  Classical.choose h

theorem isPairHom_lfTransitionHom (hA : IsPerfectPair A I) {E₁ E₂ : LFExtension A I}
    (h : E₁ ≤ E₂) :
    IsPairHom E₁.ideal E₂.ideal (lfTransitionHom hA h) :=
  (Classical.choose_spec h).1

@[simp]
theorem lfTransitionHom_comp_hom (hA : IsPerfectPair A I) {E₁ E₂ : LFExtension A I}
    (h : E₁ ≤ E₂) :
    (lfTransitionHom hA h).comp E₁.hom = E₂.hom :=
  (Classical.choose_spec h).2

@[simp]
theorem lfTransitionHom_rfl (hA : IsPerfectPair A I) (E : LFExtension A I) :
    lfTransitionHom hA (le_refl E) = RingHom.id E.Carrier :=
  E.hom_unique hA (isPairHom_lfTransitionHom hA (le_refl E))
    (lfTransitionHom_comp_hom hA (le_refl E))
    (IsPairHom.id E.ideal) (RingHom.id_comp E.hom)

theorem lfTransitionHom_trans (hA : IsPerfectPair A I) {E₁ E₂ E₃ : LFExtension A I}
    (h₁₂ : E₁ ≤ E₂) (h₂₃ : E₂ ≤ E₃) :
    lfTransitionHom hA (h₁₂.trans h₂₃) =
      (lfTransitionHom hA h₂₃).comp (lfTransitionHom hA h₁₂) :=
  E₁.hom_unique hA (isPairHom_lfTransitionHom hA (h₁₂.trans h₂₃))
    (lfTransitionHom_comp_hom hA (h₁₂.trans h₂₃))
    ((isPairHom_lfTransitionHom hA h₂₃).comp (isPairHom_lfTransitionHom hA h₁₂))
    (by rw [RingHom.comp_assoc, lfTransitionHom_comp_hom, lfTransitionHom_comp_hom])

/-- The directed system of rings indexed by `LFExtension A I`. -/
noncomputable instance instDirectedSystemLFExtension [hA : Fact (IsPerfectPair A I)] :
    DirectedSystem (fun E : LFExtension A I ↦ E.Carrier)
      (fun _ _ h ↦ lfTransitionHom hA.out h) where
  map_self E x := DFunLike.congr_fun (lfTransitionHom_rfl hA.out E) x
  map_map _ _ _ h₁₂ h₂₃ x :=
    (DFunLike.congr_fun (lfTransitionHom_trans hA.out h₁₂ h₂₃) x).symm

/-- Direct limit ring `varinjlim_{E ∈ LFext(A, I)} E.Carrier`. -/
noncomputable def LFColimitRing (hA : IsPerfectPair A I) : Type (u + 1) :=
  have : Fact (IsPerfectPair A I) := ⟨hA⟩
  DirectLimit (fun E : LFExtension A I ↦ E.Carrier) (fun _ _ h ↦ lfTransitionHom hA h)

noncomputable instance instRingLFColimitRing (hA : IsPerfectPair A I) :
    Ring (LFColimitRing hA) := by
  have : Fact (IsPerfectPair A I) := ⟨hA⟩
  change Ring (DirectLimit (fun E : LFExtension A I ↦ E.Carrier)
    (fun _ _ h ↦ lfTransitionHom hA h))
  exact inferInstance

/-- Canonical colimit insertion `E.Carrier →+* LFColimitRing hA`. -/
noncomputable def ofLFExtension (hA : IsPerfectPair A I) (E : LFExtension A I) :
    E.Carrier →+* LFColimitRing hA := by
  have : Fact (IsPerfectPair A I) := ⟨hA⟩
  change E.Carrier →+* DirectLimit (fun E : LFExtension A I ↦ E.Carrier)
    (fun _ _ h ↦ lfTransitionHom hA h)
  exact DirectLimit.Ring.of (fun E : LFExtension A I ↦ E.Carrier)
    (fun _ _ h ↦ lfTransitionHom hA h) E

@[simp]
theorem ofLFExtension_transitionHom (hA : IsPerfectPair A I) {E₁ E₂ : LFExtension A I}
    (h : E₁ ≤ E₂) (x : E₁.Carrier) :
    ofLFExtension hA E₂ (lfTransitionHom hA h x) = ofLFExtension hA E₁ x := by
  have : Fact (IsPerfectPair A I) := ⟨hA⟩
  exact DirectLimit.Ring.of_f h x

theorem exists_ofLFExtension (hA : IsPerfectPair A I) (z : LFColimitRing hA) :
    ∃ (E : LFExtension A I) (x : E.Carrier), ofLFExtension hA E x = z := by
  have : Fact (IsPerfectPair A I) := ⟨hA⟩
  let z' : DirectLimit (fun E : LFExtension A I ↦ E.Carrier)
      (fun _ _ h ↦ lfTransitionHom hA h) := z
  change ∃ (E : LFExtension A I) (x : E.Carrier),
    DirectLimit.Ring.of (fun E : LFExtension A I ↦ E.Carrier)
      (fun _ _ h ↦ lfTransitionHom hA h) E x = z'
  induction z' using DirectLimit.induction with
  | _ E x => exact ⟨E, x, rfl⟩

theorem ofLFExtension_eq_ofLFExtension_iff (hA : IsPerfectPair A I)
    {E₁ E₂ : LFExtension A I} {x₁ : E₁.Carrier} {x₂ : E₂.Carrier} :
    ofLFExtension hA E₁ x₁ = ofLFExtension hA E₂ x₂ ↔
      ∃ (E₃ : LFExtension A I) (h₁ : E₁ ≤ E₃) (h₂ : E₂ ≤ E₃),
        lfTransitionHom hA h₁ x₁ = lfTransitionHom hA h₂ x₂ := by
  have : Fact (IsPerfectPair A I) := ⟨hA⟩
  exact Quotient.eq

/-- The direct limit ideal in `LFColimitRing hA`, consisting of elements represented in `E.ideal`
at some stage `E ∈ LFext(A, I)`. -/
noncomputable def lfColimitIdeal (hA : IsPerfectPair A I) : Ideal (LFColimitRing hA) where
  carrier := {z | ∃ (E : LFExtension A I) (x : E.Carrier), ofLFExtension hA E x = z ∧ x ∈ E.ideal}
  zero_mem' := ⟨LFExtension.nil A I, 0, map_zero _, I.zero_mem⟩
  add_mem' := by
    rintro _ _ ⟨E₁, x₁, rfl, hx₁⟩ ⟨E₂, x₂, rfl, hx₂⟩
    obtain ⟨E₃, h₁, h₂⟩ := LFExtension.directed hA E₁ E₂
    refine ⟨E₃, lfTransitionHom hA h₁ x₁ + lfTransitionHom hA h₂ x₂, ?_, E₃.ideal.add_mem
      ((isPairHom_iff.mp (isPairHom_lfTransitionHom hA h₁) x₁).mpr hx₁)
      ((isPairHom_iff.mp (isPairHom_lfTransitionHom hA h₂) x₂).mpr hx₂)⟩
    rw [map_add, ofLFExtension_transitionHom, ofLFExtension_transitionHom]
  smul_mem' := by
    rintro r _ ⟨E₂, x₂, rfl, hx₂⟩
    obtain ⟨E₁, x₁, rfl⟩ := exists_ofLFExtension hA r
    obtain ⟨E₃, h₁, h₂⟩ := LFExtension.directed hA E₁ E₂
    refine ⟨E₃, lfTransitionHom hA h₁ x₁ * lfTransitionHom hA h₂ x₂, ?_, E₃.ideal.mul_mem_left _
      ((isPairHom_iff.mp (isPairHom_lfTransitionHom hA h₂) x₂).mpr hx₂)⟩
    change ofLFExtension hA E₃ _ = ofLFExtension hA E₁ x₁ * ofLFExtension hA E₂ x₂
    rw [map_mul, ofLFExtension_transitionHom, ofLFExtension_transitionHom]

noncomputable instance instIsTwoSidedLFColimitIdeal (hA : IsPerfectPair A I) :
    (lfColimitIdeal hA).IsTwoSided where
  mul_mem_of_left := by
    rintro _ r ⟨E₁, x₁, rfl, hx₁⟩
    obtain ⟨E₂, x₂, rfl⟩ := exists_ofLFExtension hA r
    obtain ⟨E₃, h₁, h₂⟩ := LFExtension.directed hA E₁ E₂
    refine ⟨E₃, lfTransitionHom hA h₁ x₁ * lfTransitionHom hA h₂ x₂, ?_, E₃.ideal.mul_mem_right _
      ((isPairHom_iff.mp (isPairHom_lfTransitionHom hA h₁) x₁).mpr hx₁)⟩
    rw [map_mul, ofLFExtension_transitionHom, ofLFExtension_transitionHom]

/-- Stage-wise membership criterion for `lfColimitIdeal hA`. -/
theorem ofLFExtension_mem_lfColimitIdeal_iff (hA : IsPerfectPair A I) (E : LFExtension A I)
    (x : E.Carrier) :
    ofLFExtension hA E x ∈ lfColimitIdeal hA ↔ x ∈ E.ideal := by
  refine ⟨?_, fun hx ↦ ⟨E, x, rfl, hx⟩⟩
  rintro ⟨E', x', heq, hx'⟩
  obtain ⟨E₃, h₁, h₂, htrans⟩ := (ofLFExtension_eq_ofLFExtension_iff hA).mp heq
  have hx₃ : lfTransitionHom hA h₁ x' ∈ E₃.ideal :=
    (isPairHom_iff.mp (isPairHom_lfTransitionHom hA h₁) x').mpr hx'
  rw [htrans] at hx₃
  exact (isPairHom_iff.mp (isPairHom_lfTransitionHom hA h₂) x).mp hx₃

/-- Every colimit insertion `ofLFExtension hA E` is a morphism of pairs. -/
theorem isPairHom_ofLFExtension (hA : IsPerfectPair A I) (E : LFExtension A I) :
    IsPairHom E.ideal (lfColimitIdeal hA) (ofLFExtension hA E) := by
  rw [isPairHom_iff]
  exact ofLFExtension_mem_lfColimitIdeal_iff hA E

/-- Every stage-induced residual map `E.Carrier ⧸ E.ideal →+* LFColimitRing hA ⧸ lfColimitIdeal hA`
is surjective (hence bijective). -/
theorem quotientMap_ofLFExtension_surjective (hA : IsPerfectPair A I) (E : LFExtension A I) :
    Function.Surjective (isPairHom_ofLFExtension hA E).quotientMap := by
  intro w
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨E', x', rfl⟩ := exists_ofLFExtension hA z
  obtain ⟨E₃, h₁, h₂⟩ := LFExtension.directed hA E E'
  let q₃ : E₃.Carrier ⧸ E₃.ideal := Ideal.Quotient.mk E₃.ideal (lfTransitionHom hA h₂ x')
  obtain ⟨y, hy⟩ := E₃.chain.quotientMap_surjective q₃
  let a : E.Carrier ⧸ E.ideal := E.isPairHom.quotientMap y
  refine ⟨a, ?_⟩
  have hcomp₁ : (isPairHom_ofLFExtension hA E₃).quotientMap.comp
      (isPairHom_lfTransitionHom hA h₁).quotientMap =
      (isPairHom_ofLFExtension hA E).quotientMap := by
    ext u
    change Ideal.Quotient.mk (lfColimitIdeal hA)
        (ofLFExtension hA E₃ (lfTransitionHom hA h₁ u)) =
      Ideal.Quotient.mk (lfColimitIdeal hA) (ofLFExtension hA E u)
    rw [ofLFExtension_transitionHom]
  have hcomp₂ : (isPairHom_ofLFExtension hA E₃).quotientMap.comp
      (isPairHom_lfTransitionHom hA h₂).quotientMap =
      (isPairHom_ofLFExtension hA E').quotientMap := by
    ext u
    change Ideal.Quotient.mk (lfColimitIdeal hA)
        (ofLFExtension hA E₃ (lfTransitionHom hA h₂ u)) =
      Ideal.Quotient.mk (lfColimitIdeal hA) (ofLFExtension hA E' u)
    rw [ofLFExtension_transitionHom]
  have hE₃a : (isPairHom_lfTransitionHom hA h₁).quotientMap a = q₃ := by
    have hcompE : (isPairHom_lfTransitionHom hA h₁).quotientMap.comp E.isPairHom.quotientMap =
        E₃.isPairHom.quotientMap := by
      ext u
      exact congr_arg (Ideal.Quotient.mk E₃.ideal)
        (DFunLike.congr_fun (lfTransitionHom_comp_hom hA h₁) u)
    dsimp [a]
    rw [← RingHom.comp_apply, hcompE, hy]
  calc
    (isPairHom_ofLFExtension hA E).quotientMap a =
        (isPairHom_ofLFExtension hA E₃).quotientMap
          ((isPairHom_lfTransitionHom hA h₁).quotientMap a) := by
      rw [← hcomp₁]; rfl
    _ = (isPairHom_ofLFExtension hA E₃).quotientMap q₃ := by rw [hE₃a]
    _ = (isPairHom_ofLFExtension hA E').quotientMap (Ideal.Quotient.mk E'.ideal x') := by
      rw [← hcomp₂]; rfl
    _ = Ideal.Quotient.mk (lfColimitIdeal hA) (ofLFExtension hA E' x') := rfl

/-- `(LFColimitRing hA, lfColimitIdeal hA)` is a Jacobson pair (`lfColimitIdeal hA ≤ rad`). -/
theorem isJacobsonPair_lfColimit (hA : IsPerfectPair A I) :
    IsJacobsonPair (LFColimitRing hA) (lfColimitIdeal hA) := by
  intro z hz
  obtain ⟨E, x, rfl, hx⟩ := hz
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro r
  obtain ⟨E', y, rfl⟩ := exists_ofLFExtension hA r
  obtain ⟨E₃, h₁, h₂⟩ := LFExtension.directed hA E E'
  let E₄ := E₃.extend (monic_X (R := E₃.Carrier)) (monic_X (R := E₃.Carrier ⧸ E₃.ideal))
    (monic_one (R := E₃.Carrier ⧸ E₃.ideal))
    (isLeftCoprime_iff_exists.mpr ⟨0, 1, by simp⟩) (by simp)
  let h₃₄ : E₃ ≤ E₄ := ⟨simpleLFExtensionHom _ _ _, isPairHom_simpleLFExtensionHom _ _ _, rfl⟩
  let h₁₄ : E ≤ E₄ := h₁.trans h₃₄
  let h₂₄ : E' ≤ E₄ := h₂.trans h₃₄
  have hx₄ : lfTransitionHom hA h₁₄ x ∈ E₄.ideal :=
    (isPairHom_iff.mp (isPairHom_lfTransitionHom hA h₁₄) x).mpr hx
  have hu₄ : IsUnit (1 + lfTransitionHom hA h₂₄ y * lfTransitionHom hA h₁₄ x) :=
    TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp
      (isJacobsonPair_simpleLFExtension _ _ _ hx₄) (lfTransitionHom hA h₂₄ y)
  have heq : ofLFExtension hA E₄ (1 + lfTransitionHom hA h₂₄ y * lfTransitionHom hA h₁₄ x) =
      1 + ofLFExtension hA E' y * ofLFExtension hA E x := by
    rw [map_add, map_one, map_mul, ofLFExtension_transitionHom, ofLFExtension_transitionHom]
  rw [← heq]
  exact hu₄.map (ofLFExtension hA E₄)

/-- If `(A, I)` is a perfect local pair, then `(LFColimitRing hA, lfColimitIdeal hA)` is a
local pair. -/
theorem isLocalPair_lfColimit (hA_perf : IsPerfectPair A I) (hA_loc : IsLocalPair A I) :
    IsLocalPair (LFColimitRing hA_perf) (lfColimitIdeal hA_perf) := by
  have h1_not_mem : (1 : LFColimitRing hA_perf) ∉ lfColimitIdeal hA_perf := by
    intro h1
    have h1' : (1 : (LFExtension.nil A I).Carrier) ∈ (LFExtension.nil A I).ideal :=
      (ofLFExtension_mem_lfColimitIdeal_iff hA_perf (LFExtension.nil A I) 1).mp
        ((map_one (ofLFExtension hA_perf (LFExtension.nil A I))).symm ▸ h1)
    obtain ⟨_, rfl⟩ := hA_loc
    exact h1' isUnit_one
  have htop : lfColimitIdeal hA_perf ≠ ⊤ := fun ht ↦ h1_not_mem (ht ▸ Submodule.mem_top)
  have hnt : Nontrivial (LFColimitRing hA_perf) :=
    nontrivial_of_ne 0 1 (fun h01 ↦ h1_not_mem (h01 ▸ (lfColimitIdeal hA_perf).zero_mem))
  have hloc : IsLocalRing (LFColimitRing hA_perf) :=
    { toNontrivial := hnt
      isUnit_or_isUnit_of_add_one := by
        intro z₁ z₂ hsum
        obtain ⟨E₁, x₁, rfl⟩ := exists_ofLFExtension hA_perf z₁
        obtain ⟨E₂, x₂, rfl⟩ := exists_ofLFExtension hA_perf z₂
        obtain ⟨E₃, h₁, h₂⟩ := LFExtension.directed hA_perf E₁ E₂
        let y₁ := lfTransitionHom hA_perf h₁ x₁
        let y₂ := lfTransitionHom hA_perf h₂ x₂
        have heq₀ : ofLFExtension hA_perf E₃ (y₁ + y₂ - 1) = 0 := by
          rw [map_sub, map_add, map_one, ofLFExtension_transitionHom, ofLFExtension_transitionHom,
            hsum, sub_self]
        have heq₀' : ofLFExtension hA_perf E₃ (y₁ + y₂ - 1) = ofLFExtension hA_perf E₃ 0 :=
          heq₀.trans (map_zero _).symm
        obtain ⟨E₄, h₃₄, _, hzero⟩ := (ofLFExtension_eq_ofLFExtension_iff hA_perf).mp heq₀'
        rw [map_zero, map_sub, map_add, map_one, sub_eq_zero] at hzero
        obtain ⟨hloc₄, _⟩ := E₄.isLocalPair hA_loc
        rcases IsLocalRing.isUnit_or_isUnit_of_add_one hzero with hu₁ | hu₂
        · left
          rw [← ofLFExtension_transitionHom hA_perf (h₁.trans h₃₄) x₁,
            lfTransitionHom_trans hA_perf h₁ h₃₄, RingHom.comp_apply]
          exact hu₁.map (ofLFExtension hA_perf E₄)
        · right
          rw [← ofLFExtension_transitionHom hA_perf (h₂.trans h₃₄) x₂,
            lfTransitionHom_trans hA_perf h₂ h₃₄, RingHom.comp_apply]
          exact hu₂.map (ofLFExtension hA_perf E₄) }
  refine ⟨hloc, le_antisymm (le_nonunitsTwoSidedIdeal_of_ne_top htop) fun z hz ↦ ?_⟩
  obtain ⟨E, x, rfl⟩ := exists_ofLFExtension hA_perf z
  have hx_nonunit : ¬ IsUnit x := fun hxu ↦
    (mem_nonunitsTwoSidedIdeal_iff.mp hz) (hxu.map (ofLFExtension hA_perf E))
  obtain ⟨_, hE_eq⟩ := E.isLocalPair hA_loc
  have hx : x ∈ E.ideal := by
    rw [hE_eq, mem_nonunitsTwoSidedIdeal_iff]
    exact hx_nonunit
  exact ⟨E, x, rfl, hx⟩

end LFColimit

/-! ### 2. Left Henselization `(A^{lh}, I^{lh})` (Theorem 3.4, `\label{NHenselCom}`) -/

section LeftHenselization

variable {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]

/-- The underlying ring `A^{lh} = \digamma(varinjlim_{E ∈ LFext(A, I)} E.Carrier)` of the left
Henselization of a perfect pair `(A, I)`. -/
noncomputable abbrev LeftHenselizationRing (hA : IsPerfectPair A I) : Type (u + 1) :=
  PerfectQuotRing (LFColimitRing hA) (lfColimitIdeal hA)

/-- The ideal `I^{lh}` of the left Henselization `(A^{lh}, I^{lh})`. -/
noncomputable def leftHenselizationIdeal (hA : IsPerfectPair A I) :
    Ideal (LeftHenselizationRing hA) :=
  perfectQuotIdeal (LFColimitRing hA) (lfColimitIdeal hA)

noncomputable instance instIsTwoSidedLeftHenselizationIdeal (hA : IsPerfectPair A I) :
    (leftHenselizationIdeal hA).IsTwoSided :=
  instIsTwoSidedPerfectQuotIdeal _ _

/-- The canonical morphism of pairs `ϕ^{lh} : (A, I) → (A^{lh}, I^{lh})`. -/
noncomputable def leftHenselizationHom (hA : IsPerfectPair A I) :
    A →+* LeftHenselizationRing hA :=
  (Ideal.Quotient.mk (perfectCore (LFColimitRing hA) (lfColimitIdeal hA))).comp
    (ofLFExtension hA (LFExtension.nil A I))

/-- `(A^{lh}, I^{lh})` is a perfect pair. -/
theorem isPerfectPair_leftHenselization (hA : IsPerfectPair A I) :
    IsPerfectPair (LeftHenselizationRing hA) (leftHenselizationIdeal hA) :=
  isPerfectPair_perfectQuot _ _

/-- `(A^{lh}, I^{lh})` is a Jacobson pair (`I^{lh} ≤ rad(A^{lh})`). -/
theorem isJacobsonPair_leftHenselization (hA : IsPerfectPair A I) :
    IsJacobsonPair (LeftHenselizationRing hA) (leftHenselizationIdeal hA) :=
  isJacobsonPair_perfectQuot (isJacobsonPair_lfColimit hA)

/-- `ϕ^{lh} : (A, I) → (A^{lh}, I^{lh})` is a morphism of pairs. -/
theorem isPairHom_leftHenselizationHom (hA : IsPerfectPair A I) :
    IsPairHom I (leftHenselizationIdeal hA) (leftHenselizationHom hA) :=
  (isPairHom_perfectQuotMk _ _).comp (isPairHom_ofLFExtension hA (LFExtension.nil A I))

/-- The residual homomorphism `A ⧸ I →+* A^{lh} ⧸ I^{lh}` induced by `ϕ^{lh}` is bijective. -/
theorem quotientMap_leftHenselizationHom_bijective (hA : IsPerfectPair A I) :
    Function.Bijective (isPairHom_leftHenselizationHom hA).quotientMap := by
  refine ⟨(isPairHom_leftHenselizationHom hA).quotientMap_injective, fun w ↦ ?_⟩
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective w
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, hx⟩ := quotientMap_ofLFExtension_surjective hA (LFExtension.nil A I)
    (Ideal.Quotient.mk (lfColimitIdeal hA) y)
  refine ⟨x, ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hq : Ideal.Quotient.mk (lfColimitIdeal hA) (ofLFExtension hA (LFExtension.nil A I) a) =
      Ideal.Quotient.mk (lfColimitIdeal hA) y := hx
  have hsub : ofLFExtension hA (LFExtension.nil A I) a - y ∈ lfColimitIdeal hA :=
    (Ideal.Quotient.eq).mp hq
  exact (Ideal.Quotient.eq).mpr (Ideal.mem_map_of_mem _ hsub)

private lemma exists_lfExtension_poly (hA : IsPerfectPair A I) (P : (LFColimitRing hA)[X]) :
    ∃ (E : LFExtension A I) (Q : E.Carrier[X]), Q.map (ofLFExtension hA E) = P := by
  induction P using Polynomial.induction_on with
  | C z =>
    obtain ⟨E, x, rfl⟩ := exists_ofLFExtension hA z
    exact ⟨E, C x, Polynomial.map_C _⟩
  | add P₁ P₂ ih₁ ih₂ =>
    obtain ⟨E₁, Q₁, hQ₁⟩ := ih₁
    obtain ⟨E₂, Q₂, hQ₂⟩ := ih₂
    obtain ⟨E₃, h₁, h₂⟩ := LFExtension.directed hA E₁ E₂
    refine ⟨E₃, Q₁.map (lfTransitionHom hA h₁) + Q₂.map (lfTransitionHom hA h₂), ?_⟩
    rw [Polynomial.map_add, Polynomial.map_map, Polynomial.map_map, ← hQ₁, ← hQ₂]
    congr 1 <;> congr 1 <;> ext x <;> exact ofLFExtension_transitionHom hA _ x
  | monomial n z _ =>
    obtain ⟨E, x, rfl⟩ := exists_ofLFExtension hA z
    exact ⟨E, C x * X ^ (n + 1), by simp⟩

private lemma exists_monic_lfExtension_poly (hA : IsPerfectPair A I)
    {P : (LFColimitRing hA)[X]} (hP : P.Monic) :
    ∃ (E : LFExtension A I) (Q : E.Carrier[X]), Q.Monic ∧ Q.map (ofLFExtension hA E) = P := by
  obtain ⟨E, Q₀, hQ₀⟩ := exists_lfExtension_poly hA P
  let d := P.natDegree
  let Q : E.Carrier[X] := X ^ d + ∑ i ∈ Finset.range d, monomial i (Q₀.coeff i)
  have hQ_coeff_lt : ∀ i < d, Q.coeff i = Q₀.coeff i := by
    intro i hi
    dsimp only [Q]
    rw [coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hi), zero_add, finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · rw [coeff_monomial, Finsupp.single_eq_same]
    · intro j _ hji
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right hji]
    · intro hni
      exact False.elim (hni (Finset.mem_range.mpr hi))
  have hQ_coeff_eq : Q.coeff d = 1 := by
    dsimp only [Q]
    rw [coeff_add, coeff_X_pow_self, finsetSum_coeff]
    have hzero : ∑ i ∈ Finset.range d, (monomial i (Q₀.coeff i)).coeff d = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ d := Nat.ne_of_lt (Finset.mem_range.mp hi)
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right hne]
    rw [hzero, add_zero]
  have hQ_coeff_gt : ∀ k, d < k → Q.coeff k = 0 := by
    intro k hk
    dsimp only [Q]
    rw [coeff_add, coeff_X_pow, ite_eq_right (Nat.ne_of_gt hk), zero_add, finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i ≠ k := Nat.ne_of_lt (lt_trans (Finset.mem_range.mp hi) hk)
    rw [coeff_monomial, Finsupp.single_apply, ite_eq_right hne]
  have hQ_monic : Q.Monic := by
    rcases subsingleton_or_nontrivial E.Carrier with _ | _
    · exact Subsingleton.elim _ _
    · have hle : Q.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hQ_coeff_gt
      have hge : d ≤ Q.natDegree := le_natDegree_of_ne_zero (hQ_coeff_eq ▸ one_ne_zero)
      rw [Monic.def, leadingCoeff, le_antisymm hle hge, hQ_coeff_eq]
  refine ⟨E, Q, hQ_monic, ?_⟩
  ext k
  rw [coeff_map]
  rcases lt_trichotomy k d with hlt | rfl | hgt
  · rw [hQ_coeff_lt k hlt, ← coeff_map, hQ₀]
  · rw [hQ_coeff_eq, map_one]
    exact hP.leadingCoeff.symm
  · rw [hQ_coeff_gt k hgt, map_zero, coeff_eq_zero_of_natDegree_lt hgt]

/-- **Theorem 3.4 (`\label{NHenselCom}`, left Henselian property)**: the left Henselization
`(A^{lh}, I^{lh})` of any perfect pair `(A, I)` is a left Henselian pair. -/
theorem isLeftHenselianPair_leftHenselization (hA : IsPerfectPair A I) :
    IsLeftHenselianPair (LeftHenselizationRing hA) (leftHenselizationIdeal hA) := by
  refine ⟨isJacobsonPair_leftHenselization hA, fun F hF f₁ f₂ hf₁ hf₂ hcop hFbar ↦ ?_⟩
  have hlufp : IsLeftUFP (LeftHenselizationRing hA) (leftHenselizationIdeal hA) :=
    (isPerfectPair_leftHenselization hA).isLeftUFP_of_isJacobsonPair
      (isJacobsonPair_leftHenselization hA)
  suffices hex : ∃ p : (LeftHenselizationRing hA)[X] × (LeftHenselizationRing hA)[X],
      p.1.Monic ∧ p.2.Monic ∧ F = p.1 * p.2 ∧
        p.1.map (Ideal.Quotient.mk (leftHenselizationIdeal hA)) = f₁ ∧
        p.2.map (Ideal.Quotient.mk (leftHenselizationIdeal hA)) = f₂ by
    obtain ⟨p, hp⟩ := hex
    refine ⟨p, hp, fun q hq ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hlufp F hF f₁ f₂ hf₁ hf₂ hcop hFbar
      q.1 q.2 p.1 p.2 hq.1 hq.2.1 hp.1 hp.2.1 hq.2.2.1 hp.2.2.1
      hq.2.2.2.1 hq.2.2.2.2 hp.2.2.2.1 hp.2.2.2.2
    exact Prod.ext h1 h2
  let qC := Ideal.Quotient.mk (perfectCore (LFColimitRing hA) (lfColimitIdeal hA))
  obtain ⟨Ftilde, hFtilde, _, hFtilde_map⟩ :=
    exists_monic_map_eq_of_surjective Ideal.Quotient.mk_surjective hF
  obtain ⟨E, F_E, hF_E, hF_E_map⟩ := exists_monic_lfExtension_poly hA hFtilde
  let π_E : E.Carrier →+* LeftHenselizationRing hA := qC.comp (ofLFExtension hA E)
  have hπ_E : IsPairHom E.ideal (leftHenselizationIdeal hA) π_E :=
    (isPairHom_perfectQuotMk _ _).comp (isPairHom_ofLFExtension hA E)
  have hπ_E_bij : Function.Bijective hπ_E.quotientMap := by
    refine ⟨hπ_E.quotientMap_injective, fun w ↦ ?_⟩
    obtain ⟨a, ha⟩ := (quotientMap_leftHenselizationHom_bijective hA).2 w
    refine ⟨E.isPairHom.quotientMap a, ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hnil_le : LFExtension.nil A I ≤ E := ⟨E.hom, E.isPairHom, RingHom.comp_id E.hom⟩
    have htrans_eq : lfTransitionHom hA hnil_le = E.hom :=
      (LFExtension.nil A I).hom_unique hA (isPairHom_lfTransitionHom hA hnil_le)
        (lfTransitionHom_comp_hom hA hnil_le) E.isPairHom (RingHom.comp_id E.hom)
    have hstep : ofLFExtension hA E (E.hom x) =
        ofLFExtension hA (LFExtension.nil A I) x := by
      rw [← htrans_eq]
      exact ofLFExtension_transitionHom hA hnil_le x
    have heq : hπ_E.quotientMap (E.isPairHom.quotientMap (Ideal.Quotient.mk I x)) =
        (isPairHom_leftHenselizationHom hA).quotientMap (Ideal.Quotient.mk I x) := by
      change Ideal.Quotient.mk (leftHenselizationIdeal hA) (qC (ofLFExtension hA E (E.hom x))) =
        Ideal.Quotient.mk (leftHenselizationIdeal hA)
          (qC (ofLFExtension hA (LFExtension.nil A I) x))
      rw [hstep]
    exact heq.trans ha
  let e_E : E.Carrier ⧸ E.ideal ≃+* LeftHenselizationRing hA ⧸ leftHenselizationIdeal hA :=
    RingEquiv.ofBijective hπ_E.quotientMap hπ_E_bij
  let g₁ : (E.Carrier ⧸ E.ideal)[X] := f₁.map (e_E.symm : _ →+* _)
  let g₂ : (E.Carrier ⧸ E.ideal)[X] := f₂.map (e_E.symm : _ →+* _)
  have hg₁ : g₁.Monic := hf₁.map _
  have hg₂ : g₂.Monic := hf₂.map _
  have hcop_g : IsLeftCoprime g₁ g₂ := hcop.map _
  have hF_Ebar : F_E.map (Ideal.Quotient.mk E.ideal) = g₁ * g₂ := by
    apply Polynomial.map_injective
      (e_E : E.Carrier ⧸ E.ideal →+* LeftHenselizationRing hA ⧸ leftHenselizationIdeal hA)
      e_E.injective
    have hq :
        (e_E : E.Carrier ⧸ E.ideal →+* LeftHenselizationRing hA ⧸ leftHenselizationIdeal hA).comp
          (Ideal.Quotient.mk E.ideal) =
        (Ideal.Quotient.mk (leftHenselizationIdeal hA)).comp π_E := rfl
    rw [Polynomial.map_map, hq, ← Polynomial.map_map]
    have hF_E_π : F_E.map π_E = F := by
      dsimp [π_E]
      rw [← Polynomial.map_map, hF_E_map, hFtilde_map]
    rw [hF_E_π, hFbar, Polynomial.map_mul]
    simp [g₁, g₂, Polynomial.map_map]
  let Φ_E := simpleLFExtensionHom hg₁ hg₂ hF_Ebar
  let π_E' : SimpleLFExtensionRing hg₁ hg₂ hF_Ebar →+* LeftHenselizationRing hA :=
    qC.comp (ofLFExtension hA (E.extend hF_E hg₁ hg₂ hcop_g hF_Ebar))
  have hπ_E' : IsPairHom (simpleLFExtensionIdeal hg₁ hg₂ hF_Ebar)
      (leftHenselizationIdeal hA) π_E' :=
    (isPairHom_perfectQuotMk _ _).comp
      (isPairHom_ofLFExtension hA (E.extend hF_E hg₁ hg₂ hcop_g hF_Ebar))
  have hπ_comp : π_E'.comp Φ_E = π_E := by
    ext x
    dsimp [π_E', π_E, Φ_E]
    let hstep_le : E ≤ E.extend hF_E hg₁ hg₂ hcop_g hF_Ebar :=
      ⟨simpleLFExtensionHom hg₁ hg₂ hF_Ebar, isPairHom_simpleLFExtensionHom _ _ _, rfl⟩
    have htrans_eq : lfTransitionHom hA hstep_le = simpleLFExtensionHom hg₁ hg₂ hF_Ebar :=
      E.hom_unique hA (isPairHom_lfTransitionHom hA hstep_le)
        (lfTransitionHom_comp_hom hA hstep_le)
        (isPairHom_simpleLFExtensionHom _ _ _) rfl
    have hstep : ofLFExtension hA (E.extend hF_E hg₁ hg₂ hcop_g hF_Ebar)
        (simpleLFExtensionHom hg₁ hg₂ hF_Ebar x) = ofLFExtension hA E x := by
      rw [← htrans_eq]
      exact ofLFExtension_transitionHom hA hstep_le x
    exact congr_arg qC hstep
  have hquot_comp :
      hπ_E'.quotientMap.comp (isPairHom_simpleLFExtensionHom hg₁ hg₂ hF_Ebar).quotientMap =
      (e_E : _ →+* _) := by
    ext z
    exact congr_arg (Ideal.Quotient.mk (leftHenselizationIdeal hA))
      (DFunLike.congr_fun hπ_comp z)
  refine ⟨⟨(simpleLFFactor₁ hg₁ hg₂ hF_Ebar).map π_E',
      (simpleLFFactor₂ hg₁ hg₂ hF_Ebar).map π_E'⟩,
    (simpleLFFactor₁_monic hg₁ hg₂ hF_Ebar).map π_E',
    (simpleLFFactor₂_monic hg₁ hg₂ hF_Ebar).map π_E', ?_, ?_, ?_⟩
  · rw [← Polynomial.map_mul, ← map_simpleLFExtensionHom_eq_mul hg₁ hg₂ hF_Ebar,
      Polynomial.map_map, hπ_comp]
    dsimp [π_E]
    rw [← Polynomial.map_map, hF_E_map, hFtilde_map]
  · have hq : (Ideal.Quotient.mk (leftHenselizationIdeal hA)).comp π_E' =
        hπ_E'.quotientMap.comp
          (Ideal.Quotient.mk (simpleLFExtensionIdeal hg₁ hg₂ hF_Ebar)) := rfl
    rw [Polynomial.map_map, hq, ← Polynomial.map_map,
      simpleLFFactor₁_map_quotient hg₁ hg₂ hF_Ebar, Polynomial.map_map, hquot_comp]
    simp [g₁, Polynomial.map_map]
  · have hq : (Ideal.Quotient.mk (leftHenselizationIdeal hA)).comp π_E' =
        hπ_E'.quotientMap.comp
          (Ideal.Quotient.mk (simpleLFExtensionIdeal hg₁ hg₂ hF_Ebar)) := rfl
    rw [Polynomial.map_map, hq, ← Polynomial.map_map,
      simpleLFFactor₂_map_quotient hg₁ hg₂ hF_Ebar, Polynomial.map_map, hquot_comp]
    simp [g₂, Polynomial.map_map]

/-- Universal lifting map out of the colimit ring `LFColimitRing hA` into a left Henselian
perfect pair `(B, K)`. -/
noncomputable def lfColimitLift (hA : IsPerfectPair A I)
    {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    {ϕ : A →+* B} (hϕ : IsPairHom I K ϕ) :
    LFColimitRing hA →+* B := by
  have : Fact (IsPerfectPair A I) := ⟨hA⟩
  change DirectLimit (fun E : LFExtension A I ↦ E.Carrier)
    (fun _ _ h ↦ lfTransitionHom hA h) →+* B
  exact DirectLimit.Ring.lift (fun E : LFExtension A I ↦ E.Carrier)
    (fun _ _ h ↦ lfTransitionHom hA h) B
    (fun E ↦ E.liftToLeftHenselian hB_perf hB_lh hϕ)
    (fun E₁ E₂ h x ↦ by
      have huniq := E₁.existsUnique_liftToLeftHenselian hB_perf hB_lh hϕ
      have hcomp : ((E₂.liftToLeftHenselian hB_perf hB_lh hϕ).comp
          (lfTransitionHom hA h)).comp E₁.hom = ϕ := by
        rw [RingHom.comp_assoc, lfTransitionHom_comp_hom,
          E₂.liftToLeftHenselian_comp_hom]
      have heq := (huniq.unique
        ⟨(E₂.isPairHom_liftToLeftHenselian hB_perf hB_lh hϕ).comp
          (isPairHom_lfTransitionHom hA h), hcomp⟩
        ⟨E₁.isPairHom_liftToLeftHenselian hB_perf hB_lh hϕ,
          E₁.liftToLeftHenselian_comp_hom hB_perf hB_lh hϕ⟩)
      exact DFunLike.congr_fun heq x)

lemma isPairHom_lfColimitLift (hA : IsPerfectPair A I)
    {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    {ϕ : A →+* B} (hϕ : IsPairHom I K ϕ) :
    IsPairHom (lfColimitIdeal hA) K (lfColimitLift hA hB_perf hB_lh hϕ) := by
  rw [isPairHom_iff]
  intro z
  obtain ⟨E, x, rfl⟩ := exists_ofLFExtension hA z
  have hval : lfColimitLift hA hB_perf hB_lh hϕ (ofLFExtension hA E x) =
      E.liftToLeftHenselian hB_perf hB_lh hϕ x := by
    dsimp [lfColimitLift, ofLFExtension]
    rfl
  rw [hval, ofLFExtension_mem_lfColimitIdeal_iff,
    isPairHom_iff.mp (E.isPairHom_liftToLeftHenselian hB_perf hB_lh hϕ) x]

/-- The canonical universal morphism `ψ : (A^{lh}, I^{lh}) → (B, K)` induced by a morphism of
pairs `ϕ : (A, I) → (B, K)` into a left Henselian perfect pair `(B, K)`. -/
noncomputable def leftHenselizationLift (hA : IsPerfectPair A I)
    {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    {ϕ : A →+* B} (hϕ : IsPairHom I K ϕ) :
    LeftHenselizationRing hA →+* B :=
  perfectQuotLift hB_perf (isPairHom_lfColimitLift hA hB_perf hB_lh hϕ)

theorem isPairHom_leftHenselizationLift (hA : IsPerfectPair A I)
    {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    {ϕ : A →+* B} (hϕ : IsPairHom I K ϕ) :
    IsPairHom (leftHenselizationIdeal hA) K
      (leftHenselizationLift hA hB_perf hB_lh hϕ) := by
  rw [leftHenselizationIdeal]
  exact isPairHom_perfectQuotLift hB_perf (isPairHom_lfColimitLift hA hB_perf hB_lh hϕ)

@[simp]
theorem leftHenselizationLift_comp_hom (hA : IsPerfectPair A I)
    {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    {ϕ : A →+* B} (hϕ : IsPairHom I K ϕ) :
    (leftHenselizationLift hA hB_perf hB_lh hϕ).comp (leftHenselizationHom hA) = ϕ := by
  ext a
  simp only [RingHom.comp_apply, leftHenselizationLift, leftHenselizationHom]
  dsimp [lfColimitLift, ofLFExtension]
  exact DFunLike.congr_fun
    ((LFExtension.nil A I).liftToLeftHenselian_comp_hom hB_perf hB_lh hϕ) a

/-- **Theorem 3.4 (`\label{NHenselCom}`, universal property)**: for every morphism of pairs
`ϕ : (A, I) → (B, K)` from a perfect pair `(A, I)` to a left Henselian perfect pair `(B, K)`,
there exists a unique morphism of pairs `ψ : (A^{lh}, I^{lh}) → (B, K)` such that
`ψ.comp ϕ^{lh} = ϕ`. -/
theorem existsUnique_leftHenselizationLift (hA : IsPerfectPair A I)
    {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    {ϕ : A →+* B} (hϕ : IsPairHom I K ϕ) :
    ∃! ψ : LeftHenselizationRing hA →+* B,
      IsPairHom (leftHenselizationIdeal hA) K ψ ∧
        ψ.comp (leftHenselizationHom hA) = ϕ := by
  have : Fact (IsPerfectPair A I) := ⟨hA⟩
  refine ⟨leftHenselizationLift hA hB_perf hB_lh hϕ,
    ⟨isPairHom_leftHenselizationLift hA hB_perf hB_lh hϕ,
     leftHenselizationLift_comp_hom hA hB_perf hB_lh hϕ⟩, ?_⟩
  rintro ψ ⟨hψ, hcomp⟩
  apply Ideal.Quotient.ringHom_ext
  let qC := Ideal.Quotient.mk (perfectCore (LFColimitRing hA) (lfColimitIdeal hA))
  let f₁ : DirectLimit (fun E : LFExtension A I ↦ E.Carrier)
      (fun _ _ h ↦ lfTransitionHom hA h) →+* B := ψ.comp qC
  let f₂ : DirectLimit (fun E : LFExtension A I ↦ E.Carrier)
      (fun _ _ h ↦ lfTransitionHom hA h) →+* B := lfColimitLift hA hB_perf hB_lh hϕ
  change f₁ = f₂
  apply DirectLimit.Ring.hom_ext
  intro E
  let ψ_E : E.Carrier →+* B := (ψ.comp qC).comp (ofLFExtension hA E)
  have hψ_E_pair : IsPairHom E.ideal K ψ_E :=
    (hψ.comp (isPairHom_perfectQuotMk _ _)).comp (isPairHom_ofLFExtension hA E)
  have hψ_E_comp : ψ_E.comp E.hom = ϕ := by
    have hE_colim : (ofLFExtension hA E).comp E.hom = ofLFExtension hA (LFExtension.nil A I) := by
      ext (a : (LFExtension.nil A I).Carrier)
      have hnil_le : LFExtension.nil A I ≤ E := ⟨E.hom, E.isPairHom, RingHom.comp_id E.hom⟩
      have htrans_eq : lfTransitionHom hA hnil_le = E.hom :=
        (LFExtension.nil A I).hom_unique hA (isPairHom_lfTransitionHom hA hnil_le)
          (lfTransitionHom_comp_hom hA hnil_le) E.isPairHom (RingHom.comp_id E.hom)
      calc
        ((ofLFExtension hA E).comp E.hom) a =
            ofLFExtension hA E (lfTransitionHom hA hnil_le a) := by
          rw [htrans_eq]
          rfl
        _ = ofLFExtension hA (LFExtension.nil A I) a :=
          ofLFExtension_transitionHom hA hnil_le a
    dsimp [ψ_E]
    rw [RingHom.comp_assoc, RingHom.comp_assoc, hE_colim]
    exact hcomp
  have huniq := E.existsUnique_liftToLeftHenselian hB_perf hB_lh hϕ
  dsimp [ψ_E] at hψ_E_pair hψ_E_comp
  exact huniq.unique ⟨hψ_E_pair, hψ_E_comp⟩
    ⟨E.isPairHom_liftToLeftHenselian hB_perf hB_lh hϕ,
      E.liftToLeftHenselian_comp_hom hB_perf hB_lh hϕ⟩

/-- Uniqueness of the left Henselization up to unique isomorphism of pairs. -/
theorem existsUnique_ringEquiv_leftHenselization (hA : IsPerfectPair A I)
    {B : Type (u + 1)} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_lh : IsLeftHenselianPair B K)
    {ϕ : A →+* B} (hϕ : IsPairHom I K ϕ)
    (huniv : ∀ {C : Type (u + 1)} [Ring C] {L : Ideal C} [L.IsTwoSided],
      IsPerfectPair C L → IsLeftHenselianPair C L →
      ∀ {χ : A →+* C}, IsPairHom I L χ →
      ∃! ψ : B →+* C, IsPairHom K L ψ ∧ ψ.comp ϕ = χ) :
    ∃! e : LeftHenselizationRing hA ≃+* B,
      IsPairHom (leftHenselizationIdeal hA) K (e : LeftHenselizationRing hA →+* B) ∧
        (e : LeftHenselizationRing hA →+* B).comp (leftHenselizationHom hA) = ϕ := by
  let ψ₁ := leftHenselizationLift hA hB_perf hB_lh hϕ
  have hψ₁ := isPairHom_leftHenselizationLift hA hB_perf hB_lh hϕ
  have hc₁ := leftHenselizationLift_comp_hom hA hB_perf hB_lh hϕ
  obtain ⟨ψ₂, ⟨hψ₂, hc₂⟩, _⟩ :=
    huniv (isPerfectPair_leftHenselization hA) (isLeftHenselianPair_leftHenselization hA)
      (isPairHom_leftHenselizationHom hA)
  have hself_lh := existsUnique_leftHenselizationLift hA
    (isPerfectPair_leftHenselization hA) (isLeftHenselianPair_leftHenselization hA)
    (isPairHom_leftHenselizationHom hA)
  have h21 : ψ₂.comp ψ₁ = RingHom.id (LeftHenselizationRing hA) :=
    hself_lh.unique ⟨hψ₂.comp hψ₁, by rw [RingHom.comp_assoc, hc₁, hc₂]⟩
      ⟨IsPairHom.id _, RingHom.id_comp _⟩
  have hself_B := huniv hB_perf hB_lh hϕ
  have h12 : ψ₁.comp ψ₂ = RingHom.id B :=
    hself_B.unique ⟨hψ₁.comp hψ₂, by rw [RingHom.comp_assoc, hc₂, hc₁]⟩
      ⟨IsPairHom.id K, RingHom.id_comp ϕ⟩
  let e : LeftHenselizationRing hA ≃+* B :=
    { toFun := ψ₁
      invFun := ψ₂
      left_inv := DFunLike.congr_fun h21
      right_inv := DFunLike.congr_fun h12
      map_mul' := ψ₁.map_mul
      map_add' := ψ₁.map_add }
  refine ⟨e, ⟨hψ₁, hc₁⟩, fun e' ⟨he', hce'⟩ ↦ ?_⟩
  ext x
  exact DFunLike.congr_fun
    ((existsUnique_leftHenselizationLift hA hB_perf hB_lh hϕ).unique ⟨he', hce'⟩ ⟨hψ₁, hc₁⟩) x

end LeftHenselization

/-! ### 3. Opposite-ring duality for right Henselian pairs and right Henselizations -/

section RightHenselization

private lemma mem_op_ideal_iff {R : Type*} [Ring R] (J : Ideal R) [J.IsTwoSided] (y : Rᵐᵒᵖ) :
    y ∈ J.toTwoSided.op.asIdeal ↔ unop y ∈ J := by
  simp only [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_op_iff, Ideal.mem_toTwoSided]

/-- Opposite-ring invariance of perfectness: `(Aᵐᵒᵖ, Iᵒᵖ)` is a perfect pair if and only if
`(A, I)` is a perfect pair. -/
theorem isPerfectPair_mulOpposite_iff {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided] :
    IsPerfectPair Aᵐᵒᵖ I.toTwoSided.op.asIdeal ↔ IsPerfectPair A I := by
  constructor
  · intro hop
    rw [isPerfectPair_def, eq_bot_iff]
    intro x hx
    have hop_mem : op x ∈ ⨅ n : ℕ, commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal n := by
      refine Ideal.mem_iInf.mpr fun n ↦ ?_
      have hcomm_op : ∀ m : ℕ, (commutatorIdeal A I m).toTwoSided.op.asIdeal ≤
          commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal m := by
        intro m
        induction m with
        | zero => exact le_rfl
        | succ m ihm =>
          intro y hy
          have hy' : unop y ∈ commutatorIdeal A I (m + 1) := (mem_op_ideal_iff _ y).mp hy
          let unopL : Ideal A :=
            { carrier := {z : A | op z ∈ commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal (m + 1)}
              zero_mem' := (commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal (m + 1)).zero_mem
              add_mem' := fun hz₁ hz₂ ↦
                (commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal (m + 1)).add_mem hz₁ hz₂
              smul_mem' := fun a _ hz ↦
                (commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal (m + 1)).mul_mem_right (op a) hz }
          have hunopL_twoSided : unopL.IsTwoSided :=
            ⟨fun {z a} hz ↦
              (commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal (m + 1)).mul_mem_left (op a) hz⟩
          have hsub : commutatorIdeal A I (m + 1) ≤ unopL := by
            refine commutatorStep_le_of_forall_comm fun a w hw ↦ ?_
            have hw_op : op w ∈ commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal m :=
              ihm ((mem_op_ideal_iff _ (op w)).mpr hw)
            have hcomm := commutator_mem_commutatorStep (op a) hw_op
            have heq : op (a * w - w * a) = -(op a * op w - op w * op a) := by
              rw [op_sub, op_mul, op_mul, neg_sub]
            change op (a * w - w * a) ∈ commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal (m + 1)
            rw [heq]
            exact (commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal (m + 1)).neg_mem hcomm
          have hmem : op (unop y) ∈ commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal (m + 1) :=
            hsub hy'
          rwa [op_unop] at hmem
      exact hcomm_op n ((mem_op_ideal_iff _ (op x)).mpr (Ideal.mem_iInf.mp hx n))
    rw [isPerfectPair_def] at hop
    rw [hop, Ideal.mem_bot] at hop_mem
    exact op_injective hop_mem
  · intro hA
    rw [isPerfectPair_def, eq_bot_iff]
    intro y hy
    have hunop_mem : unop y ∈ ⨅ n : ℕ, commutatorIdeal A I n := by
      refine Ideal.mem_iInf.mpr fun n ↦ ?_
      have hcomm_unop : ∀ m : ℕ, commutatorIdeal Aᵐᵒᵖ I.toTwoSided.op.asIdeal m ≤
          (commutatorIdeal A I m).toTwoSided.op.asIdeal := by
        intro m
        induction m with
        | zero => exact le_rfl
        | succ m ihm =>
          refine commutatorStep_le_of_forall_comm fun a w hw ↦ ?_
          have hw' : unop w ∈ commutatorIdeal A I m := (mem_op_ideal_iff _ w).mp (ihm hw)
          have hcomm := commutator_mem_commutatorStep (unop a) hw'
          have heq : unop (a * w - w * a) = -(unop a * unop w - unop w * unop a) := by
            rw [unop_sub, unop_mul, unop_mul, neg_sub]
          rw [mem_op_ideal_iff, heq]
          exact (commutatorIdeal A I (m + 1)).neg_mem hcomm
      exact (mem_op_ideal_iff _ y).mp (hcomm_unop n (Ideal.mem_iInf.mp hy n))
    rw [isPerfectPair_def] at hA
    rw [hA, Ideal.mem_bot] at hunop_mem
    exact unop_injective hunop_mem

/-- Opposite-ring duality for right Henselian pairs: `(A, I)` is right Henselian if and only if
`(Aᵐᵒᵖ, I.toTwoSided.op.asIdeal)` is left Henselian. -/
theorem isRightHenselianPair_iff_mulOpposite (A : Type*) [Ring A] (I : Ideal A) [I.IsTwoSided] :
    IsRightHenselianPair A I ↔ IsLeftHenselianPair Aᵐᵒᵖ I.toTwoSided.op.asIdeal := by
  let J : Ideal Aᵐᵒᵖ := I.toTwoSided.op.asIdeal
  let e : (A ⧸ I)ᵐᵒᵖ ≃+* Aᵐᵒᵖ ⧸ J := quotientMulOppositeRingEquiv I
  refine ⟨fun ⟨hjac, hlift⟩ ↦ ⟨fun x hx ↦ ?_, ?_⟩,
    fun ⟨hjac', hlift'⟩ ↦ ⟨fun x hx ↦ ?_, ?_⟩⟩
  · exact (TauCeti.Ring.mem_jacobson_mulOpposite_iff (X := x)).mpr
      (hjac ((mem_op_ideal_iff I x).mp hx))
  · intro F' hF' f₁' f₂' hf₁' hf₂' hcop' hbar'
    let F : A[X] := unop ((mulOppositeRingEquiv A).symm F')
    let f₁ : (A ⧸ I)[X] :=
      unop ((mulOppositeRingEquiv (A ⧸ I)).symm (f₂'.map (e.symm : Aᵐᵒᵖ ⧸ J →+* (A ⧸ I)ᵐᵒᵖ)))
    let f₂ : (A ⧸ I)[X] :=
      unop ((mulOppositeRingEquiv (A ⧸ I)).symm (f₁'.map (e.symm : Aᵐᵒᵖ ⧸ J →+* (A ⧸ I)ᵐᵒᵖ)))
    have hF_op : mulOppositeRingEquiv A (op F) = F' := by simp [F]
    have hf₁_op : (mulOppositeRingEquiv (A ⧸ I) (op f₁)).map (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) =
        f₂' := by
      simp [f₁, Polynomial.map_map]
    have hf₂_op : (mulOppositeRingEquiv (A ⧸ I) (op f₂)).map (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) =
        f₁' := by
      simp [f₂, Polynomial.map_map]
    have hF : F.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hF_op] using hF')
    have hf₁ : f₁.Monic := by
      apply monic_mulOppositeRingEquiv_iff.mp
      simpa [f₁] using (hf₂'.map (e.symm : Aᵐᵒᵖ ⧸ J →+* (A ⧸ I)ᵐᵒᵖ))
    have hf₂ : f₂.Monic := by
      apply monic_mulOppositeRingEquiv_iff.mp
      simpa [f₂] using (hf₁'.map (e.symm : Aᵐᵒᵖ ⧸ J →+* (A ⧸ I)ᵐᵒᵖ))
    have hcop : IsRightCoprime f₁ f₂ := by
      rw [isRightCoprime_iff_mulOpposite, ← isLeftCoprime_map_ringEquiv_iff e, hf₁_op, hf₂_op]
      exact hcop'.symm
    have hbar : F.map (Ideal.Quotient.mk I) = f₁ * f₂ := by
      apply op_injective
      apply (mulOppositeRingEquiv (A ⧸ I)).injective
      apply Polynomial.map_injective (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) e.injective
      have hcomm_lhs :
          ((mulOppositeRingEquiv (A ⧸ I)) (op (F.map (Ideal.Quotient.mk I)))).map
            (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) = f₁' * f₂' := by
        dsimp [e]
        rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF_op, hbar']
      rw [hcomm_lhs, op_mul, map_mul, Polynomial.map_mul]
      exact (congr_arg₂ (· * ·) hf₂_op hf₁_op).symm
    obtain ⟨⟨F₁, F₂⟩, ⟨hF₁, hF₂, hF12, hF₁b, hF₂b⟩, huniq⟩ := hlift F hF f₁ f₂ hf₁ hf₂ hcop hbar
    let G₁' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op F₂)
    let G₂' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op F₁)
    refine ⟨⟨G₁', G₂'⟩, ⟨monic_mulOppositeRingEquiv_iff.mpr hF₂,
        monic_mulOppositeRingEquiv_iff.mpr hF₁, ?_, ?_, ?_⟩, ?_⟩
    · dsimp [G₁', G₂']
      rw [← hF_op, hF12, op_mul, map_mul]
    · change (G₁'.map (Ideal.Quotient.mk J)) = f₁'
      dsimp [G₁']
      rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₂b]
      exact hf₂_op
    · change (G₂'.map (Ideal.Quotient.mk J)) = f₂'
      dsimp [G₂']
      rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₁b]
      exact hf₁_op
    · rintro ⟨H₁', H₂'⟩ ⟨hH₁', hH₂', hH12', hH₁b', hH₂b'⟩
      let H₁ : A[X] := unop ((mulOppositeRingEquiv A).symm H₂')
      let H₂ : A[X] := unop ((mulOppositeRingEquiv A).symm H₁')
      have hH₁_op : mulOppositeRingEquiv A (op H₁) = H₂' := by simp [H₁]
      have hH₂_op : mulOppositeRingEquiv A (op H₂) = H₁' := by simp [H₂]
      have hH₁ : H₁.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hH₁_op] using hH₂')
      have hH₂ : H₂.Monic := monic_mulOppositeRingEquiv_iff.mp (by simpa [hH₂_op] using hH₁')
      have hH12 : F = H₁ * H₂ := by
        apply op_injective
        apply (mulOppositeRingEquiv A).injective
        rw [hF_op, op_mul, map_mul, hH₁_op, hH₂_op, hH12']
      have hH₁b : H₁.map (Ideal.Quotient.mk I) = f₁ := by
        apply op_injective
        apply (mulOppositeRingEquiv (A ⧸ I)).injective
        apply Polynomial.map_injective (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) e.injective
        have h1 :
            ((mulOppositeRingEquiv (A ⧸ I)) (op (H₁.map (Ideal.Quotient.mk I)))).map
              (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) = f₂' := by
          dsimp [e]
          rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hH₁_op, hH₂b']
        exact h1.trans hf₁_op.symm
      have hH₂b : H₂.map (Ideal.Quotient.mk I) = f₂ := by
        apply op_injective
        apply (mulOppositeRingEquiv (A ⧸ I)).injective
        apply Polynomial.map_injective (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) e.injective
        have h2 :
            ((mulOppositeRingEquiv (A ⧸ I)) (op (H₂.map (Ideal.Quotient.mk I)))).map
              (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) = f₁' := by
          dsimp [e]
          rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hH₂_op, hH₁b']
        exact h2.trans hf₂_op.symm
      have hp := huniq (H₁, H₂) ⟨hH₁, hH₂, hH12, hH₁b, hH₂b⟩
      have h1_eq : H₁ = F₁ := congr_arg Prod.fst hp
      have h2_eq : H₂ = F₂ := congr_arg Prod.snd hp
      exact Prod.ext (by rw [← hH₂_op, h2_eq]) (by rw [← hH₁_op, h1_eq])
  · exact (TauCeti.Ring.mem_jacobson_mulOpposite_iff (X := op x)).mp
      (hjac' ((mem_op_ideal_iff I (op x)).mpr hx))
  · intro F hF f₁ f₂ hf₁ hf₂ hcop hbar
    let F' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op F)
    let f₁' : (Aᵐᵒᵖ ⧸ J)[X] :=
      (mulOppositeRingEquiv (A ⧸ I) (op f₂)).map (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J)
    let f₂' : (Aᵐᵒᵖ ⧸ J)[X] :=
      (mulOppositeRingEquiv (A ⧸ I) (op f₁)).map (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J)
    have hF' : F'.Monic := monic_mulOppositeRingEquiv_iff.mpr hF
    have hf₁' : f₁'.Monic := (monic_mulOppositeRingEquiv_iff.mpr hf₂).map _
    have hf₂' : f₂'.Monic := (monic_mulOppositeRingEquiv_iff.mpr hf₁).map _
    have hcop' : IsLeftCoprime f₁' f₂' :=
      ((isLeftCoprime_map_ringEquiv_iff e).mpr (isRightCoprime_iff_mulOpposite.mp hcop)).symm
    have hbar' : F'.map (Ideal.Quotient.mk J) = f₁' * f₂' := by
      dsimp [F', f₁', f₂', e]
      rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hbar, op_mul, map_mul,
        Polynomial.map_mul]
    obtain ⟨⟨F₁', F₂'⟩, ⟨hF₁', hF₂', hF12', hF₁b', hF₂b'⟩, huniq'⟩ :=
      hlift' F' hF' f₁' f₂' hf₁' hf₂' hcop' hbar'
    let F₁ : A[X] := unop ((mulOppositeRingEquiv A).symm F₂')
    let F₂ : A[X] := unop ((mulOppositeRingEquiv A).symm F₁')
    have hF₁_op : mulOppositeRingEquiv A (op F₁) = F₂' := by simp [F₁]
    have hF₂_op : mulOppositeRingEquiv A (op F₂) = F₁' := by simp [F₂]
    have hF₁_monic : F₁.Monic :=
      monic_mulOppositeRingEquiv_iff.mp
        (((mulOppositeRingEquiv A).apply_symm_apply F₂').symm ▸ hF₂')
    have hF₂_monic : F₂.Monic :=
      monic_mulOppositeRingEquiv_iff.mp
        (((mulOppositeRingEquiv A).apply_symm_apply F₁').symm ▸ hF₁')
    refine ⟨⟨F₁, F₂⟩, ⟨hF₁_monic, hF₂_monic, ?_, ?_, ?_⟩, ?_⟩
    · apply op_injective
      apply (mulOppositeRingEquiv A).injective
      change F' = mulOppositeRingEquiv A (op (F₁ * F₂))
      rw [op_mul, map_mul, hF₁_op, hF₂_op, hF12']
    · apply op_injective
      apply (mulOppositeRingEquiv (A ⧸ I)).injective
      apply Polynomial.map_injective (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) e.injective
      dsimp [e]
      rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₁_op, hF₂b']
    · apply op_injective
      apply (mulOppositeRingEquiv (A ⧸ I)).injective
      apply Polynomial.map_injective (e : (A ⧸ I)ᵐᵒᵖ →+* Aᵐᵒᵖ ⧸ J) e.injective
      dsimp [e]
      rw [map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hF₂_op, hF₁b']
    · rintro ⟨G₁, G₂⟩ ⟨hG₁, hG₂, hG12, hG₁b, hG₂b⟩
      let G₁' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op G₂)
      let G₂' : (Aᵐᵒᵖ)[X] := mulOppositeRingEquiv A (op G₁)
      have hG12' : F' = G₁' * G₂' := by
        dsimp [F', G₁', G₂']
        rw [hG12, op_mul, map_mul]
      have hG₁b' : G₁'.map (Ideal.Quotient.mk J) = f₁' := by
        dsimp [G₁', f₁', e]
        rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hG₂b]
      have hG₂b' : G₂'.map (Ideal.Quotient.mk J) = f₂' := by
        dsimp [G₂', f₂', e]
        rw [← map_quotientMulOppositeRingEquiv_mulOppositeRingEquiv, hG₁b]
      have hp' := huniq' (G₁', G₂') ⟨monic_mulOppositeRingEquiv_iff.mpr hG₂,
        monic_mulOppositeRingEquiv_iff.mpr hG₁, hG12', hG₁b', hG₂b'⟩
      have h1'_eq : G₁' = F₁' := congr_arg Prod.fst hp'
      have h2'_eq : G₂' = F₂' := congr_arg Prod.snd hp'
      exact Prod.ext
        (op_injective ((mulOppositeRingEquiv A).injective (h2'_eq.trans hF₁_op.symm)))
        (op_injective ((mulOppositeRingEquiv A).injective (h1'_eq.trans hF₂_op.symm)))

private theorem isRightHenselianPair_op_of_isLeftHenselianPair {R : Type*} [Ring R]
    {J : Ideal R} [J.IsTwoSided] (hJ : IsLeftHenselianPair R J) :
    IsRightHenselianPair Rᵐᵒᵖ J.toTwoSided.op.asIdeal := by
  let J' : Ideal Rᵐᵒᵖ := J.toTwoSided.op.asIdeal
  let J'' : Ideal (Rᵐᵒᵖ)ᵐᵒᵖ := J'.toTwoSided.op.asIdeal
  rw [isRightHenselianPair_iff_mulOpposite]
  let e : R ≃+* (Rᵐᵒᵖ)ᵐᵒᵖ :=
    { toFun := fun x ↦ op (op x)
      invFun := fun y ↦ unop (unop y)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e_bar : R ⧸ J ≃+* (Rᵐᵒᵖ)ᵐᵒᵖ ⧸ J'' :=
    { toFun := Ideal.Quotient.lift J ((Ideal.Quotient.mk J'').comp (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ))
        (fun x hx ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
          ((mem_op_ideal_iff _ (op (op x))).mpr ((mem_op_ideal_iff _ (op x)).mpr hx)))
      invFun := Ideal.Quotient.lift J'' ((Ideal.Quotient.mk J).comp (e.symm : (Rᵐᵒᵖ)ᵐᵒᵖ →+* R))
        (fun y hy ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr
          ((mem_op_ideal_iff _ (unop y)).mp ((mem_op_ideal_iff _ y).mp hy)))
      left_inv := fun z ↦ by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z; rfl
      right_inv := fun w ↦ by obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w; rfl
      map_mul' := fun z₁ z₂ ↦ by
        obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
        obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
        rfl
      map_add' := fun z₁ z₂ ↦ by
        obtain ⟨x₁, rfl⟩ := Ideal.Quotient.mk_surjective z₁
        obtain ⟨x₂, rfl⟩ := Ideal.Quotient.mk_surjective z₂
        rfl }
  refine ⟨fun y hy ↦ ?_, fun F'' hF'' f₁'' f₂'' hf₁'' hf₂'' hcop'' hbar'' ↦ ?_⟩
  · have hy₀ : unop (unop y) ∈ J :=
      (mem_op_ideal_iff _ (unop y)).mp ((mem_op_ideal_iff _ y).mp hy)
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro r
    have hu : IsUnit (1 + unop (unop r) * unop (unop y)) :=
      TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hJ.1 hy₀) (unop (unop r))
    exact hu.map (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ)
  · let F : R[X] := F''.map (e.symm : (Rᵐᵒᵖ)ᵐᵒᵖ →+* R)
    let f₁ : (R ⧸ J)[X] := f₁''.map (e_bar.symm : (Rᵐᵒᵖ)ᵐᵒᵖ ⧸ J'' →+* R ⧸ J)
    let f₂ : (R ⧸ J)[X] := f₂''.map (e_bar.symm : (Rᵐᵒᵖ)ᵐᵒᵖ ⧸ J'' →+* R ⧸ J)
    have hF : F.Monic := hF''.map _
    have hf₁ : f₁.Monic := hf₁''.map _
    have hf₂ : f₂.Monic := hf₂''.map _
    have hcop : IsLeftCoprime f₁ f₂ := hcop''.map _
    have hbar : F.map (Ideal.Quotient.mk J) = f₁ * f₂ := by
      have hq : (Ideal.Quotient.mk J).comp (e.symm : (Rᵐᵒᵖ)ᵐᵒᵖ →+* R) =
          (e_bar.symm : (Rᵐᵒᵖ)ᵐᵒᵖ ⧸ J'' →+* R ⧸ J).comp (Ideal.Quotient.mk J'') := rfl
      dsimp [F, f₁, f₂]
      rw [Polynomial.map_map, hq, ← Polynomial.map_map, hbar'', Polynomial.map_mul]
    obtain ⟨⟨F₁, F₂⟩, ⟨hF₁, hF₂, hF12, hF₁b, hF₂b⟩, huniq⟩ := hJ.2 F hF f₁ f₂ hf₁ hf₂ hcop hbar
    refine ⟨⟨F₁.map (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ), F₂.map (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ)⟩,
      ⟨hF₁.map _, hF₂.map _, ?_, ?_, ?_⟩, ?_⟩
    · rw [← Polynomial.map_mul, ← hF12]
      ext k
      dsimp only [F]
      rw [coeff_map, coeff_map]
      exact (e.apply_symm_apply (F''.coeff k)).symm
    · have hq : (Ideal.Quotient.mk J'').comp (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ) =
          (e_bar : R ⧸ J →+* (Rᵐᵒᵖ)ᵐᵒᵖ ⧸ J'').comp (Ideal.Quotient.mk J) := rfl
      rw [Polynomial.map_map, hq, ← Polynomial.map_map, hF₁b]
      ext k
      dsimp only [f₁]
      rw [coeff_map, coeff_map]
      exact e_bar.apply_symm_apply (f₁''.coeff k)
    · have hq : (Ideal.Quotient.mk J'').comp (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ) =
          (e_bar : R ⧸ J →+* (Rᵐᵒᵖ)ᵐᵒᵖ ⧸ J'').comp (Ideal.Quotient.mk J) := rfl
      rw [Polynomial.map_map, hq, ← Polynomial.map_map, hF₂b]
      ext k
      dsimp only [f₂]
      rw [coeff_map, coeff_map]
      exact e_bar.apply_symm_apply (f₂''.coeff k)
    · rintro ⟨G₁'', G₂''⟩ ⟨hG₁'', hG₂'', hG12'', hG₁b'', hG₂b''⟩
      let G₁ : R[X] := G₁''.map (e.symm : (Rᵐᵒᵖ)ᵐᵒᵖ →+* R)
      let G₂ : R[X] := G₂''.map (e.symm : (Rᵐᵒᵖ)ᵐᵒᵖ →+* R)
      have hG12 : F = G₁ * G₂ := by
        dsimp [F, G₁, G₂]
        rw [hG12'', Polynomial.map_mul]
      have hG₁b : G₁.map (Ideal.Quotient.mk J) = f₁ := by
        have hq : (Ideal.Quotient.mk J).comp (e.symm : (Rᵐᵒᵖ)ᵐᵒᵖ →+* R) =
            (e_bar.symm : (Rᵐᵒᵖ)ᵐᵒᵖ ⧸ J'' →+* R ⧸ J).comp (Ideal.Quotient.mk J'') := rfl
        dsimp [G₁, f₁]
        rw [Polynomial.map_map, hq, ← Polynomial.map_map, hG₁b'']
      have hG₂b : G₂.map (Ideal.Quotient.mk J) = f₂ := by
        have hq : (Ideal.Quotient.mk J).comp (e.symm : (Rᵐᵒᵖ)ᵐᵒᵖ →+* R) =
            (e_bar.symm : (Rᵐᵒᵖ)ᵐᵒᵖ ⧸ J'' →+* R ⧸ J).comp (Ideal.Quotient.mk J'') := rfl
        dsimp [G₂, f₂]
        rw [Polynomial.map_map, hq, ← Polynomial.map_map, hG₂b'']
      have hp := huniq (G₁, G₂) ⟨hG₁''.map _, hG₂''.map _, hG12, hG₁b, hG₂b⟩
      have h1_eq : G₁ = F₁ := congr_arg Prod.fst hp
      have h2_eq : G₂ = F₂ := congr_arg Prod.snd hp
      refine Prod.ext ?_ ?_
      · ext k
        have h1mk := congr_arg (fun P : (Rᵐᵒᵖ)ᵐᵒᵖ[X] ↦ P.coeff k)
          (congr_arg (Polynomial.map (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ)) h1_eq)
        dsimp only [G₁] at h1mk
        rw [coeff_map, coeff_map] at h1mk
        change e (e.symm (G₁''.coeff k)) = (Polynomial.map (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ) F₁).coeff k at h1mk
        rw [e.apply_symm_apply] at h1mk
        exact h1mk
      · ext k
        have h2mk := congr_arg (fun P : (Rᵐᵒᵖ)ᵐᵒᵖ[X] ↦ P.coeff k)
          (congr_arg (Polynomial.map (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ)) h2_eq)
        dsimp only [G₂] at h2mk
        rw [coeff_map, coeff_map] at h2mk
        change e (e.symm (G₂''.coeff k)) = (Polynomial.map (e : R →+* (Rᵐᵒᵖ)ᵐᵒᵖ) F₂).coeff k at h2mk
        rw [e.apply_symm_apply] at h2mk
        exact h2mk

variable {A : Type u} [Ring A] {I : Ideal A} [I.IsTwoSided]

/-- The underlying ring `A^{rh} = ((A^{op})^{lh})^{op}` of the right Henselization of a perfect
pair `(A, I)`. -/
noncomputable abbrev RightHenselizationRing (hA : IsPerfectPair A I) : Type (u + 1) :=
  (LeftHenselizationRing ((isPerfectPair_mulOpposite_iff I).mpr hA))ᵐᵒᵖ

/-- The ideal `I^{rh}` of the right Henselization `(A^{rh}, I^{rh})`. -/
noncomputable def rightHenselizationIdeal (hA : IsPerfectPair A I) :
    Ideal (RightHenselizationRing hA) :=
  (leftHenselizationIdeal ((isPerfectPair_mulOpposite_iff I).mpr hA)).toTwoSided.op.asIdeal

noncomputable instance instIsTwoSidedRightHenselizationIdeal (hA : IsPerfectPair A I) :
    (rightHenselizationIdeal hA).IsTwoSided :=
  inferInstanceAs
    (leftHenselizationIdeal
      ((isPerfectPair_mulOpposite_iff I).mpr hA)).toTwoSided.op.asIdeal.IsTwoSided

/-- The canonical morphism of pairs `ϕ^{rh} : (A, I) → (A^{rh}, I^{rh})`. -/
noncomputable def rightHenselizationHom (hA : IsPerfectPair A I) :
    A →+* RightHenselizationRing hA where
  toFun a := op (leftHenselizationHom ((isPerfectPair_mulOpposite_iff I).mpr hA) (op a))
  map_one' := by simp
  map_mul' a b := by
    change op (leftHenselizationHom _ (op (a * b))) =
      op (leftHenselizationHom _ (op a)) * op (leftHenselizationHom _ (op b))
    rw [op_mul, map_mul]
    rfl
  map_add' a b := by
    change op (leftHenselizationHom _ (op (a + b))) =
      op (leftHenselizationHom _ (op a)) + op (leftHenselizationHom _ (op b))
    rw [op_add, map_add]
    rfl
  map_zero' := by simp

/-- `(A^{rh}, I^{rh})` is a perfect pair. -/
theorem isPerfectPair_rightHenselization (hA : IsPerfectPair A I) :
    IsPerfectPair (RightHenselizationRing hA) (rightHenselizationIdeal hA) :=
  (isPerfectPair_mulOpposite_iff
    (leftHenselizationIdeal ((isPerfectPair_mulOpposite_iff I).mpr hA))).mpr
    (isPerfectPair_leftHenselization ((isPerfectPair_mulOpposite_iff I).mpr hA))

/-- `(A^{rh}, I^{rh})` is a right Henselian pair. -/
theorem isRightHenselianPair_rightHenselization (hA : IsPerfectPair A I) :
    IsRightHenselianPair (RightHenselizationRing hA) (rightHenselizationIdeal hA) :=
  isRightHenselianPair_op_of_isLeftHenselianPair
    (isLeftHenselianPair_leftHenselization ((isPerfectPair_mulOpposite_iff I).mpr hA))

/-- `ϕ^{rh} : (A, I) → (A^{rh}, I^{rh})` is a morphism of pairs. -/
theorem isPairHom_rightHenselizationHom (hA : IsPerfectPair A I) :
    IsPairHom I (rightHenselizationIdeal hA) (rightHenselizationHom hA) := by
  rw [isPairHom_iff]
  intro a
  rw [rightHenselizationIdeal, mem_op_ideal_iff]
  exact (isPairHom_iff.mp
    (isPairHom_leftHenselizationHom ((isPerfectPair_mulOpposite_iff I).mpr hA)) (op a)).trans
    (mem_op_ideal_iff I (op a))

/-- Universal property of the right Henselization `(A^{rh}, I^{rh})`: every morphism of pairs
`ϕ : (A, I) → (B, K)` into a right Henselian perfect pair `(B, K)` factors uniquely through
`ϕ^{rh}`. -/
theorem existsUnique_rightHenselizationLift (hA : IsPerfectPair A I)
    {B : Type*} [Ring B] {K : Ideal B} [K.IsTwoSided]
    (hB_perf : IsPerfectPair B K) (hB_rh : IsRightHenselianPair B K)
    {ϕ : A →+* B} (hϕ : IsPairHom I K ϕ) :
    ∃! ψ : RightHenselizationRing hA →+* B,
      IsPairHom (rightHenselizationIdeal hA) K ψ ∧
        ψ.comp (rightHenselizationHom hA) = ϕ := by
  have hB_op_perf : IsPerfectPair Bᵐᵒᵖ K.toTwoSided.op.asIdeal :=
    (isPerfectPair_mulOpposite_iff K).mpr hB_perf
  have hB_op_lh : IsLeftHenselianPair Bᵐᵒᵖ K.toTwoSided.op.asIdeal :=
    (isRightHenselianPair_iff_mulOpposite B K).mp hB_rh
  let opHom : (A →+* B) → (Aᵐᵒᵖ →+* Bᵐᵒᵖ) := fun g ↦
    { toFun := fun z ↦ op (g (unop z))
      map_one' := by simp
      map_mul' := fun x y ↦ by rw [unop_mul, map_mul, op_mul]
      map_add' := fun x y ↦ by rw [unop_add, map_add, op_add]
      map_zero' := by simp }
  let opRightHom : (RightHenselizationRing hA →+* B) →
      (LeftHenselizationRing ((isPerfectPair_mulOpposite_iff I).mpr hA) →+* Bᵐᵒᵖ) := fun g ↦
    { toFun := fun z ↦ op (g (op z))
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change op (g (op (x * y))) = op (g (op x)) * op (g (op y))
        rw [op_mul, map_mul]
        rfl
      map_add' := fun x y ↦ by
        change op (g (op (x + y))) = op (g (op x)) + op (g (op y))
        rw [op_add, map_add]
        rfl
      map_zero' := by simp }
  let unopLeftHom :
      (LeftHenselizationRing ((isPerfectPair_mulOpposite_iff I).mpr hA) →+* Bᵐᵒᵖ) →
      (RightHenselizationRing hA →+* B) := fun f ↦
    { toFun := fun z ↦ unop (f (unop z))
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change unop (f (unop (x * y))) = unop (f (unop x)) * unop (f (unop y))
        rw [unop_mul, map_mul]
        rfl
      map_add' := fun x y ↦ by
        change unop (f (unop (x + y))) = unop (f (unop x)) + unop (f (unop y))
        rw [unop_add, map_add]
        rfl
      map_zero' := by simp }
  have hϕ_op : IsPairHom I.toTwoSided.op.asIdeal K.toTwoSided.op.asIdeal (opHom ϕ) := by
    rw [isPairHom_iff]
    intro x
    rw [mem_op_ideal_iff, mem_op_ideal_iff]
    exact isPairHom_iff.mp hϕ (unop x)
  obtain ⟨ψ_op, ⟨hψ_op, hc_op⟩, huniq_op⟩ :=
    existsUnique_leftHenselizationLift ((isPerfectPair_mulOpposite_iff I).mpr hA)
      hB_op_perf hB_op_lh hϕ_op
  refine ⟨unopLeftHom ψ_op, ⟨?_, ?_⟩, ?_⟩
  · rw [isPairHom_iff]
    intro z
    rw [rightHenselizationIdeal, mem_op_ideal_iff]
    have hz : ψ_op (unop z) ∈ K.toTwoSided.op.asIdeal ↔
        unop z ∈ leftHenselizationIdeal ((isPerfectPair_mulOpposite_iff I).mpr hA) :=
      isPairHom_iff.mp hψ_op (unop z)
    rwa [mem_op_ideal_iff] at hz
  · ext a
    exact op_injective (DFunLike.congr_fun hc_op (op a))
  · rintro ψ ⟨hψ, hc⟩
    have hψ_op' : IsPairHom (leftHenselizationIdeal ((isPerfectPair_mulOpposite_iff I).mpr hA))
        K.toTwoSided.op.asIdeal (opRightHom ψ) := by
      rw [isPairHom_iff]
      intro z
      rw [mem_op_ideal_iff]
      have hz := isPairHom_iff.mp hψ (op z)
      rwa [rightHenselizationIdeal, mem_op_ideal_iff] at hz
    have hc_op' :
        (opRightHom ψ).comp (leftHenselizationHom ((isPerfectPair_mulOpposite_iff I).mpr hA)) =
          opHom ϕ := by
      ext x
      have hx : op (unop x) = x := op_unop x
      change op (ψ (op (leftHenselizationHom _ x))) = op (ϕ (unop x))
      rw [← hx]
      exact congr_arg op (DFunLike.congr_fun hc (unop x))
    have heq := huniq_op (opRightHom ψ) ⟨hψ_op', hc_op'⟩
    ext z
    exact op_injective (DFunLike.congr_fun heq (unop z))

/-- When `A ⧸ I` is commutative, the left Henselization `(A^{lh}, I^{lh})` and right
Henselization `(A^{rh}, I^{rh})` are both two-sided Henselian and uniquely isomorphic as pairs
over `(A, I)`. -/
theorem existsUnique_ringEquiv_left_right_of_commQuot (hA : IsPerfectPair A I)
    (hcomm : ∀ a b : A ⧸ I, a * b = b * a) :
    IsHenselianPair (LeftHenselizationRing hA) (leftHenselizationIdeal hA) ∧
      IsHenselianPair (RightHenselizationRing hA) (rightHenselizationIdeal hA) ∧
      ∃! e : LeftHenselizationRing hA ≃+* RightHenselizationRing hA,
        IsPairHom (leftHenselizationIdeal hA) (rightHenselizationIdeal hA)
          (e : LeftHenselizationRing hA →+* RightHenselizationRing hA) ∧
        (e : LeftHenselizationRing hA →+* RightHenselizationRing hA).comp
          (leftHenselizationHom hA) = rightHenselizationHom hA := by
  have hcomm_lh : ∀ x y : LeftHenselizationRing hA ⧸ leftHenselizationIdeal hA, x * y = y * x := by
    intro x y
    obtain ⟨a, rfl⟩ := (quotientMap_leftHenselizationHom_bijective hA).2 x
    obtain ⟨b, rfl⟩ := (quotientMap_leftHenselizationHom_bijective hA).2 y
    rw [← map_mul, ← map_mul, hcomm a b]
  have h_lh_both : IsHenselianPair (LeftHenselizationRing hA) (leftHenselizationIdeal hA) :=
    ⟨isLeftHenselianPair_leftHenselization hA,
      (isLeftHenselianPair_iff_isRightHenselianPair_of_commQuot hcomm_lh).mp
        (isLeftHenselianPair_leftHenselization hA)⟩
  have hcomm_op : ∀ a b : Aᵐᵒᵖ ⧸ I.toTwoSided.op.asIdeal, a * b = b * a := by
    intro a b
    obtain ⟨a₀, ha₀⟩ := (quotientMulOppositeRingEquiv I).surjective a
    obtain ⟨b₀, hb₀⟩ := (quotientMulOppositeRingEquiv I).surjective b
    rw [← ha₀, ← hb₀, ← map_mul, ← map_mul]
    congr 1
    exact congr_arg op (hcomm (unop b₀) (unop a₀))
  have hcomm_rh_op : ∀ x y :
      LeftHenselizationRing ((isPerfectPair_mulOpposite_iff I).mpr hA) ⧸
        leftHenselizationIdeal ((isPerfectPair_mulOpposite_iff I).mpr hA), x * y = y * x := by
    intro x y
    obtain ⟨a, rfl⟩ :=
      (quotientMap_leftHenselizationHom_bijective
        ((isPerfectPair_mulOpposite_iff I).mpr hA)).2 x
    obtain ⟨b, rfl⟩ :=
      (quotientMap_leftHenselizationHom_bijective
        ((isPerfectPair_mulOpposite_iff I).mpr hA)).2 y
    rw [← map_mul, ← map_mul, hcomm_op a b]
  have h_rh_lh_op : IsHenselianPair
      (LeftHenselizationRing ((isPerfectPair_mulOpposite_iff I).mpr hA))
      (leftHenselizationIdeal ((isPerfectPair_mulOpposite_iff I).mpr hA)) :=
    ⟨isLeftHenselianPair_leftHenselization _,
      (isLeftHenselianPair_iff_isRightHenselianPair_of_commQuot hcomm_rh_op).mp
        (isLeftHenselianPair_leftHenselization _)⟩
  have h_rh_both : IsHenselianPair (RightHenselizationRing hA) (rightHenselizationIdeal hA) :=
    ⟨(isRightHenselianPair_iff_mulOpposite
        (LeftHenselizationRing ((isPerfectPair_mulOpposite_iff I).mpr hA))
        (leftHenselizationIdeal ((isPerfectPair_mulOpposite_iff I).mpr hA))).mp h_rh_lh_op.2,
      isRightHenselianPair_rightHenselization hA⟩
  refine ⟨h_lh_both, h_rh_both, ?_⟩
  obtain ⟨ψ₁, ⟨hψ₁, hc₁⟩, huniq₁⟩ := existsUnique_leftHenselizationLift hA
    (isPerfectPair_rightHenselization hA) h_rh_both.1 (isPairHom_rightHenselizationHom hA)
  obtain ⟨ψ₂, ⟨hψ₂, hc₂⟩, _⟩ := existsUnique_rightHenselizationLift hA
    (isPerfectPair_leftHenselization hA) h_lh_both.2 (isPairHom_leftHenselizationHom hA)
  have h21 : ψ₂.comp ψ₁ = RingHom.id (LeftHenselizationRing hA) :=
    (existsUnique_leftHenselizationLift hA (isPerfectPair_leftHenselization hA) h_lh_both.1
      (isPairHom_leftHenselizationHom hA)).unique
      ⟨hψ₂.comp hψ₁, by rw [RingHom.comp_assoc, hc₁, hc₂]⟩
      ⟨IsPairHom.id _, RingHom.id_comp _⟩
  have h12 : ψ₁.comp ψ₂ = RingHom.id (RightHenselizationRing hA) :=
    (existsUnique_rightHenselizationLift hA (isPerfectPair_rightHenselization hA) h_rh_both.2
      (isPairHom_rightHenselizationHom hA)).unique
      ⟨hψ₁.comp hψ₂, by rw [RingHom.comp_assoc, hc₂, hc₁]⟩
      ⟨IsPairHom.id _, RingHom.id_comp _⟩
  let e : LeftHenselizationRing hA ≃+* RightHenselizationRing hA :=
    { toFun := ψ₁
      invFun := ψ₂
      left_inv := DFunLike.congr_fun h21
      right_inv := DFunLike.congr_fun h12
      map_mul' := ψ₁.map_mul
      map_add' := ψ₁.map_add }
  refine ⟨e, ⟨hψ₁, hc₁⟩, fun e' ⟨he', hce'⟩ ↦ ?_⟩
  ext x
  exact DFunLike.congr_fun (huniq₁ e' ⟨he', hce'⟩) x

end RightHenselization

end Papers.arxiv_2101_08098
