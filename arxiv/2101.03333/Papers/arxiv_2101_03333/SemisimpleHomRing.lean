module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, Esmael Peyghan, "Free Hom-groups, Hom-rings
and Semisimple modules", arXiv:2101.03333 (arXiv:2101.03333v1),
https://arxiv.org/abs/2101.03333. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2101_03333.PolyShiftHomRing

import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases

/-!
# Simple and Semisimple Hom-Rings

Formalization of Theorems L2851 (`main.tex:2851–2856`) and `\label{modmod1}`
(`main.tex:2857–2862`) in Section 8 of Imed Basdouri, Sami Chouaibi, Abdenacer Makhlouf, and
Esmael Peyghan, *Free Hom-groups, Hom-rings and Semisimple modules* (`arXiv:2101.03333v1`,
`main.tex`, lines 2848–2862).

## Main declarations

- `FiveElemSimpleNonRegHomRing`, `fiveElemSimpleNonRegHomRing_counterexample`,
  `TwistHomRingType1.isRegular_of_isSimpleHomRing`,
  `HomRingType1.isRegularHomRing_of_isSimple_of_finite`,
  `HomRingType1.isRegularHomRing_of_isSimple_of_surjective`: finite counterexample and sharp
  repairs for Theorem L2851 (`main.tex:2851–2856`).
- `modmod1_ring_literal_counterexample`, `modmod1_ring_simple_counterexample`,
  `isSemisimpleRing_compat_of_isSimple_of_exists_simple`,
  `isSemisimpleRing_compat_of_isSemisimple_of_isArtinian`,
  `isSemisimpleRing_compat_of_isSemisimple_of_finite`,
  `TwistHomRingType1.isSemisimpleHomRing_id_iff`: counterexamples and sharp repairs for Theorem
  `\label{modmod1}` (`main.tex:2857–2862`).

## Source correspondence

- Theorem (lines 2851–2856): `fiveElemSimpleNonRegHomRing_counterexample`,
  `TwistHomRingType1.isRegular_of_isSimpleHomRing`,
  `HomRingType1.isRegularHomRing_of_isSimple_of_surjective`,
  `HomRingType1.isRegularHomRing_of_isSimple_of_finite`.
- Theorem `\label{modmod1}` (lines 2857–2862): `modmod1_ring_literal_counterexample`,
  `modmod1_ring_simple_counterexample`,
  `isSemisimpleRing_compat_of_isSimple_of_exists_simple`,
  `isSemisimpleRing_compat_of_isSemisimple_of_isArtinian`,
  `isSemisimpleRing_compat_of_isSemisimple_of_finite`,
  `TwistHomRingType1.isSemisimpleHomRing_id_iff`.

## Formalization notes

- Theorem (`main.tex:2851–2856`): literal simple unitary `α`-Hom-rings need not be regular when
  `x + -y = 0` does not force `x = y` (`fiveElemSimpleNonRegHomRing_counterexample`). Under
  cancellation + zero-closure + finiteness (or surjective `α`), or for `TwistHomRingType1 α α`,
  simplicity implies regularity.
- Theorem (`main.tex:2857–2862`, duplicate `\label{modmod1}`): the literal statement omits
  simplicity/semisimplicity and regularity (`ℤ_{id, id}` refutes it:
  `modmod1_ring_literal_counterexample`), and even simple regular `α`-Hom-rings need not have a
  semisimple compatible ring (`modmod1_ring_simple_counterexample`). Adding
  `IsArtinianRing (CompatRingType1 A)` (or `[Finite A]`) yields semisimplicity.
-/

public section

namespace Papers.arxiv_2101_03333

open Function

universe u v w

/-! ### Theorem L2851 (`main.tex:2851–2856`): Simple Hom-Rings and Regularity -/

section SimpleHomRingRegularity

/-- Five-element unitary `α`-Hom-ring on `Fin 5` that is simple and zero-closed (`-(0) = 0`,
`a * 0 = 0`) yet non-regular (`α 1 = α 3 = 1`). -/
@[ext]
structure FiveElemSimpleNonRegHomRing where
  /-- Underlying `Fin 5` element. -/
  val : Fin 5
  deriving DecidableEq

namespace FiveElemSimpleNonRegHomRing

/-- Twist table `(0, 1, 2, 1, 2)` on `Fin 5`. -/
@[expose] def twistVal : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 2

/-- Negation table `(0, 2, 1, 4, 1)` on `Fin 5`. -/
@[expose] def negVal : Fin 5 → Fin 5
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 1

/-- Addition table `(twist x + twist y) % 3` in `Fin 5`. -/
@[expose] def addVal (x y : Fin 5) : Fin 5 :=
  ⟨((twistVal x).val + (twistVal y).val) % 3, by omega⟩

/-- Multiplication table with `4 * 2 = 3` and `(twist x * twist y) % 3` otherwise. -/
@[expose] def mulVal (x y : Fin 5) : Fin 5 :=
  if x = 4 ∧ y = 2 then 3
  else ⟨((twistVal x).val * (twistVal y).val) % 3, by omega⟩

/-- Verified finite unitary `α`-Hom-ring axioms for `FiveElemSimpleNonRegHomRing`. -/
theorem axioms_ok :
    (∀ a b c : Fin 5, addVal (twistVal a) (addVal b c) = addVal (addVal a b) (twistVal c)) ∧
      (∀ a b : Fin 5, twistVal (addVal a b) = addVal (twistVal a) (twistVal b)) ∧
      (∀ a : Fin 5, addVal a 0 = twistVal a) ∧
      (∀ a : Fin 5, addVal 0 a = twistVal a) ∧
      (∀ a b : Fin 5, negVal (addVal a b) = addVal (negVal b) (negVal a)) ∧
      (∀ a : Fin 5, addVal a (negVal a) = 0 ∧ addVal (negVal a) a = 0) ∧
      (∀ a b : Fin 5, addVal a b = addVal b a) ∧
      (∀ a b : Fin 5, twistVal (mulVal a b) = mulVal (twistVal a) (twistVal b)) ∧
      (∀ a b c : Fin 5, mulVal (twistVal a) (mulVal b c) = mulVal (mulVal a b) (twistVal c)) ∧
      (∀ a b c : Fin 5, mulVal (twistVal a) (addVal b c) = addVal (mulVal a b) (mulVal a c)) ∧
      (∀ a b c : Fin 5, mulVal (addVal b c) (twistVal a) = addVal (mulVal b a) (mulVal c a)) ∧
      (∀ a : Fin 5, mulVal a 1 = twistVal a) ∧
      (∀ a : Fin 5, mulVal 1 a = twistVal a) := by
  decide

instance : Add FiveElemSimpleNonRegHomRing := ⟨fun x y => ⟨addVal x.val y.val⟩⟩
instance : Zero FiveElemSimpleNonRegHomRing := ⟨⟨0⟩⟩
instance : Neg FiveElemSimpleNonRegHomRing := ⟨fun x => ⟨negVal x.val⟩⟩
instance : Mul FiveElemSimpleNonRegHomRing := ⟨fun x y => ⟨mulVal x.val y.val⟩⟩
instance : One FiveElemSimpleNonRegHomRing := ⟨⟨1⟩⟩

instance : AddHomGroup FiveElemSimpleNonRegHomRing where
  twist x := ⟨twistVal x.val⟩
  add_hom_assoc a b c := congrArg mk (axioms_ok.1 a.val b.val c.val)
  map_add a b := congrArg mk (axioms_ok.2.1 a.val b.val)
  add_zero a := congrArg mk (axioms_ok.2.2.1 a.val)
  zero_add a := congrArg mk (axioms_ok.2.2.2.1 a.val)
  map_zero := rfl
  add_neg_rev a b := congrArg mk (axioms_ok.2.2.2.2.1 a.val b.val)
  exists_neg_index a := ⟨0,
    congrArg mk (axioms_ok.2.2.2.2.2.1 a.val).1,
    congrArg mk (axioms_ok.2.2.2.2.2.1 a.val).2⟩

instance : HomRingType1 FiveElemSimpleNonRegHomRing where
  add_comm a b := congrArg mk (axioms_ok.2.2.2.2.2.2.1 a.val b.val)
  mulTwist x := ⟨twistVal x.val⟩
  mulTwist_add a b := congrArg mk (axioms_ok.2.1 a.val b.val)
  twist_comm_mulTwist _ := rfl
  twist_mul a b := congrArg mk (axioms_ok.2.2.2.2.2.2.2.1 a.val b.val)
  mulTwist_mul a b := congrArg mk (axioms_ok.2.2.2.2.2.2.2.1 a.val b.val)
  mul_hom_assoc a b c := congrArg mk (axioms_ok.2.2.2.2.2.2.2.2.1 a.val b.val c.val)
  left_hom_distrib a b c := congrArg mk (axioms_ok.2.2.2.2.2.2.2.2.2.1 a.val b.val c.val)
  right_hom_distrib a b c := congrArg mk (axioms_ok.2.2.2.2.2.2.2.2.2.2.1 a.val b.val c.val)

instance : UnitaryHomRingType1 FiveElemSimpleNonRegHomRing where
  mul_one_hom a := congrArg mk (axioms_ok.2.2.2.2.2.2.2.2.2.2.2.1 a.val)
  one_mul_hom a := congrArg mk (axioms_ok.2.2.2.2.2.2.2.2.2.2.2.2 a.val)
  twist_one := rfl
  mulTwist_one := rfl

instance : IsAlphaHomRingType1 FiveElemSimpleNonRegHomRing := ⟨fun _ => rfl⟩

end FiveElemSimpleNonRegHomRing

/-- Counterexample to Theorem L2851 (`main.tex:2851–2856`): a finite simple unitary `α`-Hom-ring
with `-(0) = 0` and `∀ a, a * 0 = 0` need not be regular. -/
theorem fiveElemSimpleNonRegHomRing_counterexample :
    ∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A),
      Finite A ∧ IsSimpleHomRing A ∧ -(0 : A) = 0 ∧ (∀ a : A, a * (0 : A) = 0) ∧
        ¬ IsRegularHomRingType1 A := by
  have hfin : Finite FiveElemSimpleNonRegHomRing := Finite.of_equiv (Fin 5)
    ⟨FiveElemSimpleNonRegHomRing.mk, FiveElemSimpleNonRegHomRing.val, fun _ => rfl, fun _ => rfl⟩
  have hS : IsSimpleHomRing FiveElemSimpleNonRegHomRing := by
    refine ⟨⟨⟨0⟩, ⟨1⟩, fun h => absurd (congrArg FiveElemSimpleNonRegHomRing.val h) (by decide)⟩,
      fun N => ?_⟩
    by_cases htriv : ∀ x : FiveElemSimpleNonRegHomRing, x ∈ N → x = 0
    · left; ext x; exact ⟨fun hx => htriv x hx, fun hx => hx ▸ N.zero_mem⟩
    · push Not at htriv; obtain ⟨⟨y⟩, hyN, hy0⟩ := htriv; right
      have h1 : (⟨1⟩ : FiveElemSimpleNonRegHomRing) ∈ N := by
        fin_cases y
        · exact absurd rfl hy0
        · exact hyN
        · have h3 : (⟨3⟩ : FiveElemSimpleNonRegHomRing) ∈ N := N.smul_mem ⟨4⟩ hyN
          have h4 : (⟨4⟩ : FiveElemSimpleNonRegHomRing) ∈ N := N.neg_mem h3
          exact N.neg_mem h4
        · exact N.smul_mem ⟨1⟩ hyN
        · exact N.neg_mem hyN
      have h2 : (⟨2⟩ : FiveElemSimpleNonRegHomRing) ∈ N := N.add_mem h1 h1
      have h3 : (⟨3⟩ : FiveElemSimpleNonRegHomRing) ∈ N := N.smul_mem ⟨4⟩ h2
      have h4 : (⟨4⟩ : FiveElemSimpleNonRegHomRing) ∈ N := N.neg_mem h3
      ext ⟨z⟩; simp only [LeftHomSubmodule.mem_top, iff_true]
      fin_cases z
      · exact N.zero_mem
      · exact h1
      · exact h2
      · exact h3
      · exact h4
  refine ⟨FiveElemSimpleNonRegHomRing, inferInstance, inferInstance, hfin, hS, rfl,
    fun ⟨a⟩ => by apply FiveElemSimpleNonRegHomRing.ext; revert a; decide, fun hreg => ?_⟩
  have h13 : (⟨1⟩ : FiveElemSimpleNonRegHomRing) = ⟨3⟩ := hreg.bijective_twist.1 rfl
  exact absurd (congrArg FiveElemSimpleNonRegHomRing.val h13) (by decide)

/-- Sharp repair 1 for Theorem L2851 (`main.tex:2851–2856`): any simple twisted Hom-ring
`TwistHomRingType1 α α` is automatically regular (`ker α` and `range α` are submodules). -/
theorem TwistHomRingType1.isRegular_of_isSimpleHomRing {R : Type u} [Ring R] (α : R →+* R)
    (hS : IsSimpleHomRing (TwistHomRingType1 α α)) :
    IsRegularHomRingType1 (TwistHomRingType1 α α) := by
  have : Nontrivial (TwistHomRingType1 α α) := hS.1
  have hnt : Nontrivial R := ⟨by
    obtain ⟨⟨x⟩, ⟨y⟩, hxy⟩ := hS.1
    exact ⟨x, y, fun h => hxy (congrArg TwistHomRingType1.mk h)⟩⟩
  have h1ne : (1 : TwistHomRingType1 α α) ≠ 0 := fun h =>
    one_ne_zero (congrArg TwistHomRingType1.val h)
  have hker : Injective α := by
    let K : LeftHomSubmodule (TwistHomRingType1 α α) (TwistHomRingType1 α α) :=
      kerTwistSubmoduleOfZeroClosed (TwistHomRingType1 α α) (TwistHomRingType1 α α)
        (by ext; simp) fun _ => by ext; simp
    have hKne : K ≠ ⊤ := fun htop => by
      have h1K : (1 : TwistHomRingType1 α α) ∈ K := by rw [htop]; trivial
      rw [mem_kerTwistSubmoduleOfZeroClosed] at h1K
      exact h1ne (by simpa using h1K)
    have hKbot := (hS.2 K).resolve_right hKne
    intro x y hxy
    have hsub : (⟨x - y⟩ : TwistHomRingType1 α α) ∈ (K : Set (TwistHomRingType1 α α)) := by
      change (⟨x - y⟩ : TwistHomRingType1 α α) ∈ K
      rw [mem_kerTwistSubmoduleOfZeroClosed]
      ext; simp [hxy]
    rw [hKbot, Set.mem_singleton_iff] at hsub
    exact sub_eq_zero.mp (congrArg TwistHomRingType1.val hsub)
  have hsurj : Surjective α := by
    let Rsub : LeftHomSubmodule (TwistHomRingType1 α α) (TwistHomRingType1 α α) :=
      { carrier := {x : TwistHomRingType1 α α | x.val ∈ Set.range α}
        zero_mem' := ⟨0, map_zero α⟩
        add_mem' := by
          rintro _ _ ⟨x, hx⟩ ⟨y, hy⟩
          exact ⟨α (x + y), by change α (α (x + y)) = α (_ + _); rw [← hx, ← hy, map_add]⟩
        neg_mem' := by rintro _ ⟨x, hx⟩; exact ⟨-x, by change α (-x) = -_; rw [map_neg, hx]⟩
        smul_mem' := fun a ⟨y⟩ _ => ⟨a.val * y, rfl⟩ }
    have hRne : (Rsub : Set (TwistHomRingType1 α α)) ≠ {(0 : TwistHomRingType1 α α)} :=
      fun hbot => by
        have hmem : (1 : TwistHomRingType1 α α) ∈ (Rsub : Set (TwistHomRingType1 α α)) :=
          ⟨1, map_one α⟩
        rw [hbot, Set.mem_singleton_iff] at hmem
        exact h1ne hmem
    have hRtop := (hS.2 Rsub).resolve_left hRne
    intro y
    have hy : (⟨y⟩ : TwistHomRingType1 α α) ∈ Rsub := by rw [hRtop]; trivial
    exact hy
  exact (TwistHomRingType1.isRegular_self_iff α).mpr ⟨hker, hsurj⟩

private lemma one_ne_zero_of_nontrivial_homRing {A : Type u}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [Nontrivial A]
    (hneg : -(0 : A) = 0) (hmul0 : ∀ a : A, a * (0 : A) = 0)
    (hcancel : ∀ x y : A, x + -y = 0 → x = y) : (1 : A) ≠ 0 := by
  intro h10
  obtain ⟨x, y, hxy⟩ := exists_pair_ne A
  have htw : ∀ z : A, AddHomGroup.twist z = 0 := fun z => by
    rw [← HomRingType1.mulTwist_eq_twist_apply, ← HomRingType1.mul_one_eq, h10, hmul0 z]
  have h0 : ∀ z : A, z = 0 := fun z => hcancel z 0 (by
    rw [hneg, AddHomGroup.add_zero_eq, htw z])
  exact hxy ((h0 x).trans (h0 y).symm)

/-- Sharp repair 2 for Theorem L2851 (`main.tex:2851–2856`): any finite zero-closed cancellative
simple unitary `α`-Hom-ring is regular. -/
theorem HomRingType1.isRegularHomRing_of_isSimple_of_finite {A : Type u}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [Finite A]
    (hS : IsSimpleHomRing A) (hneg : -(0 : A) = 0) (hmul0 : ∀ a : A, a * (0 : A) = 0)
    (hcancel : ∀ x y : A, x + -y = 0 → x = y) : IsRegularHomRingType1 A := by
  have : Nontrivial A := hS.1
  have h1ne := one_ne_zero_of_nontrivial_homRing hneg hmul0 hcancel
  have hregAdd := isRegular_of_isSimple_of_zeroClosed_finite (A := A) (M := A)
    hS hneg hmul0 hcancel ⟨1, by rw [HomRingType1.twist_one_eq]; exact h1ne⟩
  exact ⟨hregAdd.bijective_twist, by
    simpa only [show (HomRingType1.mulTwist : A → A) = AddHomGroup.twist from
      funext HomRingType1.mulTwist_eq_twist_apply] using hregAdd.bijective_twist⟩

/-- Sharp repair 3 for Theorem L2851 (`main.tex:2851–2856`): any surjective-twist zero-closed
cancellative simple unitary `α`-Hom-ring is regular. -/
theorem HomRingType1.isRegularHomRing_of_isSimple_of_surjective {A : Type u}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A]
    (hS : IsSimpleHomRing A) (hneg : -(0 : A) = 0) (hmul0 : ∀ a : A, a * (0 : A) = 0)
    (hcancel : ∀ x y : A, x + -y = 0 → x = y)
    (hsurj : Surjective (AddHomGroup.twist (G := A))) : IsRegularHomRingType1 A := by
  have : Nontrivial A := hS.1
  have h1ne := one_ne_zero_of_nontrivial_homRing hneg hmul0 hcancel
  have hregAdd := isRegular_of_isSimple_of_surjective (A := A) (M := A)
    hS hneg hmul0 hcancel ⟨1, by rw [HomRingType1.twist_one_eq]; exact h1ne⟩ hsurj
  exact ⟨hregAdd.bijective_twist, by
    simpa only [show (HomRingType1.mulTwist : A → A) = AddHomGroup.twist from
      funext HomRingType1.mulTwist_eq_twist_apply] using hregAdd.bijective_twist⟩

end SimpleHomRingRegularity

/-! ### Theorem `\label{modmod1}` (`main.tex:2857–2862`): Semisimplicity of `CompatRingType1 A` -/

section ModMod1Ring

/-- Counterexample to the literal Theorem `\label{modmod1}` (`main.tex:2857–2862`): `ℤ_{id, id}`
is a unitary regular `α`-Hom-ring whose compatible ring `≃+* ℤ` is not semisimple. -/
theorem modmod1_ring_literal_counterexample :
    ∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A)
        (_ : IsRegularHomRingType1 A), ¬ IsSemisimpleRing (CompatRingType1 A) := by
  let A := TwistHomRingType1 (RingHom.id ℤ) (RingHom.id ℤ)
  let e : CompatRingType1 A ≃+* ℤ :=
    { toFun := fun x => x.val.val
      invFun := fun n => ⟨⟨n⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun x y => by
        change ((HomRingType1.mulTwistEquiv A).symm (x.val * y.val)).val = x.val.val * y.val.val
        have h := congrArg TwistHomRingType1.val
          (HomRingType1.mulTwist_mulTwistEquiv_symm (x.val * y.val))
        exact h
      map_add' := fun x y => by
        change ((AddHomGroup.twistEquiv A).symm (x.val + y.val)).val = x.val.val + y.val.val
        have h := congrArg TwistHomRingType1.val
          (AddHomGroup.twist_twistEquiv_symm (x.val + y.val))
        exact h }
  refine ⟨A, inferInstance, inferInstance, inferInstance, fun hss => ?_⟩
  have hZ : IsSemisimpleRing ℤ := e.isSemisimpleRing
  obtain ⟨J, hcompl⟩ := exists_isCompl (Ideal.span {(2 : ℤ)})
  by_cases hJ : J = ⊥
  · rw [hJ] at hcompl
    have htop : Ideal.span {(2 : ℤ)} = ⊤ := by simpa using hcompl.sup_eq_top
    have h1 : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := by rw [htop]; trivial
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
    omega
  · obtain ⟨n, hnJ, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    have h2nI : (2 : ℤ) * n ∈ Ideal.span {(2 : ℤ)} :=
      Ideal.mul_mem_right n _ (Ideal.subset_span (Set.mem_singleton _))
    have h2nJ : (2 : ℤ) * n ∈ J := J.smul_mem 2 hnJ
    have hbot : (2 : ℤ) * n ∈ Ideal.span {(2 : ℤ)} ⊓ J := ⟨h2nI, h2nJ⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hbot
    omega

/-- Stronger counterexample to Theorem `\label{modmod1}` (`main.tex:2857–2862`): even a simple
and semisimple regular unitary `α`-Hom-ring (`PolyShiftHomRing`) need not have a semisimple
compatible ring. -/
theorem modmod1_ring_simple_counterexample :
    ∃ (A : Type) (_ : UnitaryHomRingType1 A) (_ : IsAlphaHomRingType1 A)
        (_ : IsRegularHomRingType1 A),
      IsSimpleHomRing A ∧ IsSemisimpleHomRing A ∧ ¬ IsSemisimpleRing (CompatRingType1 A) :=
  ⟨PolyShiftHomRing, inferInstance, inferInstance, inferInstance,
    polyShiftHomRing_isSimpleHomRing,
    polyShiftHomRing_isSimpleHomRing.isSemisimpleHomModule,
    polyShiftHomRing_not_isSemisimpleRing⟩

private noncomputable def compatRingLinearEquivRegular (A : Type u)
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A] :
    RegularCompatAddGroup A ≃ₗ[CompatRingType1 A] CompatRingType1 A where
  toFun m := ⟨m.val⟩
  invFun a := ⟨a.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' x y := by
    apply CompatRingType1.ext
    rw [CompatRingType1.val_add_def, RegularCompatAddGroup.val_add_def]
  map_smul' a m := by
    apply CompatRingType1.ext
    change (AddHomGroup.twistEquiv A).symm (a.val * m.val) =
      (a * ⟨m.val⟩ : CompatRingType1 A).val
    rw [CompatRingType1.val_mul_def]
    apply HomRingType1.mulTwist_injective
    rw [HomRingType1.mulTwist_mulTwistEquiv_symm, HomRingType1.mulTwist_eq_twist_apply,
      AddHomGroup.twist_twistEquiv_symm]

/-- Sharp repair 1 for `\label{modmod1}` (`main.tex:2857–2862`): if `A` is a simple regular
unitary `α`-Hom-ring and `CompatRingType1 A` has a simple left ideal, then `CompatRingType1 A`
is a semisimple ring. -/
theorem isSemisimpleRing_compat_of_isSimple_of_exists_simple {A : Type u}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    (hS : IsSimpleHomRing A)
    (hI : ∃ I : Ideal (CompatRingType1 A), IsSimpleModule (CompatRingType1 A) I) :
    IsSemisimpleRing (CompatRingType1 A) := by
  obtain ⟨I, hI⟩ := hI
  let e := (compatRingLinearEquivRegular A).symm
  have hsub : ∃ S₀ : Submodule (CompatRingType1 A) (RegularCompatAddGroup A),
      IsSimpleModule (CompatRingType1 A) S₀ :=
    ⟨Submodule.map e.toLinearMap I,
      (Submodule.equivMapOfInjective e.toLinearMap e.injective I).isSimpleModule_iff.mp hI⟩
  have hmod := (isSemisimpleModule_compat_iff_exists_simple hS).mpr hsub
  exact (compatRingLinearEquivRegular A).isSemisimpleModule_iff.mp hmod

private lemma isRegularAddHomGroup_of_homModuleDirectSum_equiv {A : Type u} {M : Type v}
    {ι : Type w} {F : ι → Type*}
    [UnitaryHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    [∀ i, AddHomGroup (F i)] [∀ i, IsAddCommHomGroup (F i)] [∀ i, LeftHomModule A (F i)]
    {hneg : ∀ i, -(0 : F i) = 0} {hsmul : ∀ i (a : A), a • (0 : F i) = 0}
    (e : HomModuleDirectSum A F hneg hsmul ≃ₗₕ[A] M) (i : ι) :
    IsRegularAddHomGroup (F i) := by
  classical
  refine ⟨⟨fun x y hxy => ?_, fun y => ?_⟩⟩
  · have hsingle : AddHomGroup.twist (HomModuleDirectSum.singleHom (A := A) (F := F)
        (hneg := hneg) (hsmul := hsmul) i x) =
        AddHomGroup.twist (HomModuleDirectSum.singleHom i y) := by
      apply HomModuleDirectSum.ext; apply DFinsupp.ext; intro j
      by_cases hij : i = j
      · subst hij; simpa using hxy
      · rw [HomModuleDirectSum.val_twist, HomModuleDirectSum.val_twist,
          HomModuleDirectSum.singleHom_apply_ne (Ne.symm hij),
          HomModuleDirectSum.singleHom_apply_ne (Ne.symm hij)]
    have he := congrArg e hsingle
    rw [e.map_twist, e.map_twist] at he
    have hinj := EquivLike.injective e (AddHomGroup.twist_injective he)
    have hval := congrArg (fun z : HomModuleDirectSum A F hneg hsmul => z.val i) hinj
    simpa using hval
  · obtain ⟨m, hm⟩ := AddHomGroup.twist_surjective
      (e (HomModuleDirectSum.singleHom (A := A) (F := F) (hneg := hneg) (hsmul := hsmul) i y))
    have htw : e (AddHomGroup.twist (e.symm m)) =
        e (HomModuleDirectSum.singleHom (A := A) (F := F) (hneg := hneg) (hsmul := hsmul) i y) := by
      rw [e.map_twist, e.apply_symm_apply, hm]
    have hval := congrArg (fun z : HomModuleDirectSum A F hneg hsmul => z.val i)
      (EquivLike.injective e htw)
    exact ⟨(e.symm m).val i, by simpa using hval⟩

private noncomputable def compatDirectSumLinearEquiv {A : Type u} {ι : Type w} {F : ι → Type*}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [∀ i, AddHomGroup (F i)] [∀ i, IsAddCommHomGroup (F i)]
    [∀ i, IsRegularAddHomGroup (F i)] [∀ i, LeftHomModule A (F i)]
    {hneg : ∀ i, -(0 : F i) = 0} {hsmul : ∀ i (a : A), a • (0 : F i) = 0} :
    RegularCompatAddGroup (HomModuleDirectSum A F hneg hsmul) ≃ₗ[CompatRingType1 A]
      Π₀ i : ι, RegularCompatAddGroup (F i) where
  toFun x :=
    DFinsupp.mapRange (fun _ m => (⟨m⟩ : RegularCompatAddGroup _)) (fun _ => rfl) x.val.val
  invFun y := ⟨⟨DFinsupp.mapRange (fun _ m => m.val) (fun _ => rfl) y⟩⟩
  left_inv x := by ext i; rfl
  right_inv y := by ext i; rfl
  map_add' x₁ x₂ := by
    have : IsRegularAddHomGroup (HomModuleDirectSum A F hneg hsmul) := inferInstance
    ext i
    change ((AddHomGroup.twistEquiv (HomModuleDirectSum A F hneg hsmul)).symm
      (x₁.val + x₂.val)).val i =
      ((AddHomGroup.twistEquiv (F i)).symm (x₁.val.val i + x₂.val.val i))
    apply AddHomGroup.twist_injective
    rw [← HomModuleDirectSum.val_twist, AddHomGroup.twist_twistEquiv_symm,
      AddHomGroup.twist_twistEquiv_symm, HomModuleDirectSum.val_add]
  map_smul' a x := by
    have : IsRegularAddHomGroup (HomModuleDirectSum A F hneg hsmul) := inferInstance
    ext i
    change ((AddHomGroup.twistEquiv (HomModuleDirectSum A F hneg hsmul)).symm
      (a.val • x.val)).val i =
      ((AddHomGroup.twistEquiv (F i)).symm (a.val • x.val.val i))
    apply AddHomGroup.twist_injective
    rw [← HomModuleDirectSum.val_twist, AddHomGroup.twist_twistEquiv_symm,
      AddHomGroup.twist_twistEquiv_symm, HomModuleDirectSum.val_smul]

private noncomputable def homModuleEquivToCompatLinearEquiv {A : Type u} {M N : Type*}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    [AddHomGroup M] [IsAddCommHomGroup M] [IsRegularAddHomGroup M] [LeftHomModule A M]
    [AddHomGroup N] [IsAddCommHomGroup N] [IsRegularAddHomGroup N] [LeftHomModule A N]
    (e : M ≃ₗₕ[A] N) :
    RegularCompatAddGroup M ≃ₗ[CompatRingType1 A] RegularCompatAddGroup N where
  toFun m := ⟨e m.val⟩
  invFun n := ⟨e.symm n.val⟩
  left_inv m := RegularCompatAddGroup.ext (e.symm_apply_apply m.val)
  right_inv n := RegularCompatAddGroup.ext (e.apply_symm_apply n.val)
  map_add' x y := by
    apply RegularCompatAddGroup.ext; apply AddHomGroup.twist_injective
    rw [RegularCompatAddGroup.val_add_def, ← e.map_twist,
      AddHomGroup.twist_twistEquiv_symm, e.map_add,
      RegularCompatAddGroup.val_add_def, AddHomGroup.twist_twistEquiv_symm]
  map_smul' a x := by
    apply RegularCompatAddGroup.ext; apply AddHomGroup.twist_injective
    rw [CompatRingType1.val_smul_def, ← e.map_twist,
      AddHomGroup.twist_twistEquiv_symm, e.map_smul,
      CompatRingType1.val_smul_def, AddHomGroup.twist_twistEquiv_symm]
    rfl

/-- Sharp repair 2 for `\label{modmod1}` (`main.tex:2857–2862`): if `A` is a semisimple regular
unitary `α`-Hom-ring and `CompatRingType1 A` is Artinian, then `CompatRingType1 A` is a
semisimple ring. -/
theorem isSemisimpleRing_compat_of_isSemisimple_of_isArtinian {A : Type u}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A]
    (hss : IsSemisimpleHomRing A) [IsArtinianRing (CompatRingType1 A)] :
    IsSemisimpleRing (CompatRingType1 A) := by
  classical
  obtain ⟨ι, S, hneg, hsmul, hSimp, ⟨e⟩⟩ := hss
  have : ∀ i, IsRegularAddHomGroup (S i) := fun i =>
    isRegularAddHomGroup_of_homModuleDirectSum_equiv e i
  let iso : CompatRingType1 A ≃ₗ[CompatRingType1 A] Π₀ i : ι, RegularCompatAddGroup (S i) :=
    (compatRingLinearEquivRegular A).symm.trans
      ((homModuleEquivToCompatLinearEquiv e.symm).trans compatDirectSumLinearEquiv)
  have : IsArtinian (CompatRingType1 A) (Π₀ i : ι, RegularCompatAddGroup (S i)) :=
    isArtinian_of_linearEquiv iso
  have : ∀ i : ι, IsArtinian (CompatRingType1 A) (RegularCompatAddGroup (S i)) := fun i =>
    isArtinian_of_injective
      (DFinsupp.lsingle (R := CompatRingType1 A) (M := fun j => RegularCompatAddGroup (S j)) i)
      fun _ _ hab => DFinsupp.single_injective (i := i) hab
  have : ∀ i : ι, IsSemisimpleModule (CompatRingType1 A) (RegularCompatAddGroup (S i)) := fun i =>
    isSemisimpleModule_compat_of_isSimple_of_isArtinian (hSimp i)
  exact iso.isSemisimpleModule_iff.mpr inferInstance

/-- Sharp repair 3 for `\label{modmod1}` (`main.tex:2857–2862`): every finite semisimple regular
unitary `α`-Hom-ring has a semisimple compatible ring. -/
theorem isSemisimpleRing_compat_of_isSemisimple_of_finite {A : Type u}
    [UnitaryHomRingType1 A] [IsAlphaHomRingType1 A] [IsRegularHomRingType1 A] [Finite A]
    (hss : IsSemisimpleHomRing A) : IsSemisimpleRing (CompatRingType1 A) := by
  have : Finite (CompatRingType1 A) :=
    Finite.of_equiv A ⟨CompatRingType1.mk, CompatRingType1.val, fun _ => rfl, fun _ => rfl⟩
  have : IsArtinianRing (CompatRingType1 A) := isArtinian_of_finite
  exact isSemisimpleRing_compat_of_isSemisimple_of_isArtinian hss

/-- Characterization of semisimple ordinary rings via `id`-twist Hom-rings:
`TwistHomRingType1 (RingHom.id R) (RingHom.id R)` is a semisimple Hom-ring iff `R` is a
semisimple ring. -/
theorem TwistHomRingType1.isSemisimpleHomRing_id_iff {R : Type u} [Ring R] :
    IsSemisimpleHomRing (TwistHomRingType1 (RingHom.id R) (RingHom.id R)) ↔ IsSemisimpleRing R := by
  classical
  let A := TwistHomRingType1 (RingHom.id R) (RingHom.id R)
  have hring : CompatRingType1 A ≃+* R :=
    { toFun := fun x => x.val.val
      invFun := fun r => ⟨⟨r⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun x y => by
        change ((HomRingType1.mulTwistEquiv A).symm (x.val * y.val)).val = x.val.val * y.val.val
        have h := congrArg TwistHomRingType1.val
          (HomRingType1.mulTwist_mulTwistEquiv_symm (x.val * y.val))
        exact h
      map_add' := fun x y => by
        change ((AddHomGroup.twistEquiv A).symm (x.val + y.val)).val = x.val.val + y.val.val
        have h := congrArg TwistHomRingType1.val
          (AddHomGroup.twist_twistEquiv_symm (x.val + y.val))
        exact h }
  constructor
  · intro hss
    obtain ⟨ι, S, hneg, hsmul, hSimp, ⟨e⟩⟩ := hss
    have : ∀ i, IsRegularAddHomGroup (S i) := fun i =>
      isRegularAddHomGroup_of_homModuleDirectSum_equiv e i
    let iso : CompatRingType1 A ≃ₗ[CompatRingType1 A] Π₀ i : ι, RegularCompatAddGroup (S i) :=
      (compatRingLinearEquivRegular A).symm.trans
        ((homModuleEquivToCompatLinearEquiv e.symm).trans compatDirectSumLinearEquiv)
    have : ∀ i : ι, IsSimpleModule (CompatRingType1 A) (RegularCompatAddGroup (S i)) :=
      fun i => by
        have : Nontrivial (RegularCompatAddGroup (S i)) := by
          obtain ⟨x, y, hxy⟩ := (hSimp i).1
          exact ⟨⟨⟨x⟩, ⟨y⟩, fun h => hxy (congrArg RegularCompatAddGroup.val h)⟩⟩
        rw [isSimpleModule_iff, isSimpleOrder_iff]
        refine ⟨⟨⟨⊥, ⊤, bot_ne_top⟩⟩, fun K => ?_⟩
        by_cases hK : K = ⊥
        · exact Or.inl hK
        · right
          let L : LeftHomSubmodule A (S i) :=
            { carrier := {m : S i | (⟨m⟩ : RegularCompatAddGroup (S i)) ∈ K}
              zero_mem' := K.zero_mem
              add_mem' := fun {x y} hx hy => by
                have hadd := K.add_mem hx hy
                have htw : ((⟨x⟩ + ⟨y⟩ : RegularCompatAddGroup (S i)).val) = x + y := by
                  apply Subtype.ext; apply TwistHomRingType1.ext
                  have hz := congrArg (fun z : S i => z.1.val)
                    (AddHomGroup.twist_twistEquiv_symm (x + y))
                  exact hz
                change (⟨x + y⟩ : RegularCompatAddGroup (S i)) ∈ K
                rwa [← htw]
              neg_mem' := fun hx => K.neg_mem hx
              smul_mem' := fun a {x} hx => by
                have hsm := K.smul_mem ⟨a⟩ hx
                have htw : (((⟨a⟩ : CompatRingType1 A) •
                    (⟨x⟩ : RegularCompatAddGroup (S i))).val) = a • x := by
                  apply Subtype.ext; apply TwistHomRingType1.ext
                  have hz := congrArg (fun z : S i => z.1.val)
                    (AddHomGroup.twist_twistEquiv_symm (a • x))
                  exact hz
                change (⟨a • x⟩ : RegularCompatAddGroup (S i)) ∈ K
                rwa [← htw] }
          have hLne : (L : Set (S i)) ≠ {(0 : S i)} := fun hbot => by
            obtain ⟨⟨x⟩, hxK, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
            have hxL : x ∈ (L : Set (S i)) := hxK
            rw [hbot, Set.mem_singleton_iff] at hxL
            exact hx0 (RegularCompatAddGroup.ext hxL)
          have hLtop := ((hSimp i).2 L).resolve_left hLne
          rw [eq_top_iff]; rintro ⟨m⟩ _
          have hm : m ∈ L := by rw [hLtop]; trivial
          exact hm
    have : IsSemisimpleRing (CompatRingType1 A) :=
      iso.isSemisimpleModule_iff.mpr inferInstance
    exact hring.isSemisimpleRing
  · intro hssR
    obtain ⟨s, e, _, hSimp⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R R
    let S : s → LeftHomSubmodule A A := fun I =>
      { carrier := {x : A | x.val ∈ I.1}
        zero_mem' := I.1.zero_mem
        add_mem' := fun {x y} hx hy => I.1.add_mem hx hy
        neg_mem' := fun hx => I.1.neg_mem hx
        smul_mem' := fun a x hx => I.1.smul_mem a.val hx }
    have hneg : ∀ I : s, -(0 : S I) = 0 := fun _ => Subtype.ext (TwistHomRingType1.ext neg_zero)
    have hsmul : ∀ (I : s) (a : A), a • (0 : S I) = 0 := fun _ a =>
      Subtype.ext (TwistHomRingType1.ext (mul_zero a.val))
    have hSimpHom : ∀ I : s, IsSimpleHomModule A (S I) := fun I => by
      have hSI := hSimp I
      have : Nontrivial ↥I.1 := hSI.nontrivial
      refine ⟨?_, fun N => ?_⟩
      · obtain ⟨x, hx0⟩ := exists_ne (0 : I.1)
        exact ⟨0, ⟨⟨x.1⟩, x.2⟩, fun h => hx0 (Subtype.ext (congrArg
          (fun u : S I => u.1.val) h).symm)⟩
      · by_cases hN : ∀ x : S I, x ∈ N → x = 0
        · left; ext x; exact ⟨fun hx => hN x hx, fun hx => hx ▸ N.zero_mem⟩
        · push Not at hN; obtain ⟨x, hxN, hx0⟩ := hN; right
          let K : Submodule R I.1 :=
            { carrier := {y : I.1 | (⟨⟨y.1⟩, y.2⟩ : S I) ∈ N}
              zero_mem' := N.zero_mem
              add_mem' := fun hx₁ hy₁ => N.add_mem hx₁ hy₁
              smul_mem' := fun r y hy => N.smul_mem ⟨r⟩ hy }
          have hKne : K ≠ ⊥ := fun hbot => by
            have hxK : (⟨x.1.val, x.2⟩ : I.1) ∈ K := hxN
            rw [hbot, Submodule.mem_bot] at hxK
            exact hx0 (Subtype.ext (TwistHomRingType1.ext (congrArg Subtype.val hxK)))
          have hKtop : K = ⊤ := (hSI.eq_bot_or_eq_top K).resolve_left hKne
          ext ⟨⟨z⟩, hz⟩; simp only [LeftHomSubmodule.mem_top, iff_true]
          have hzK : (⟨z, hz⟩ : I.1) ∈ K := by rw [hKtop]; trivial
          exact hzK
    let φ : HomModuleDirectSum A (fun I : s => S I) hneg hsmul ≃ₗₕ[A] A :=
      { toFun := fun d => ⟨e.symm (DFinsupp.mapRange (fun I (m : S I) => (⟨m.1.val, m.2⟩ : I.1))
          (fun _ => rfl) d.val)⟩
        invFun := fun a => ⟨DFinsupp.mapRange (fun I (m : I.1) => (⟨⟨m.1⟩, m.2⟩ : S I))
          (fun _ => rfl) (e a.val)⟩
        left_inv := fun d => by
          apply HomModuleDirectSum.ext; apply DFinsupp.ext; intro I
          have h := congrArg (fun f : Π₀ J : s, J.1 => (f I).1) (e.apply_symm_apply
            (DFinsupp.mapRange (fun J (m : S J) => (⟨m.1.val, m.2⟩ : J.1)) (fun _ => rfl) d.val))
          exact Subtype.ext (TwistHomRingType1.ext h)
        right_inv := fun ⟨a⟩ => by
          apply TwistHomRingType1.ext
          have hcomp : DFinsupp.mapRange (fun I (m : S I) => (⟨m.1.val, m.2⟩ : I.1)) (fun _ => rfl)
              (DFinsupp.mapRange (fun I (m : I.1) => (⟨⟨m.1⟩, m.2⟩ : S I)) (fun _ => rfl)
                (e a)) = e a := by
            ext I; rfl
          change e.symm _ = a
          rw [hcomp, e.symm_apply_apply]
        map_add' := fun x y => by
          apply TwistHomRingType1.ext
          change e.symm _ = e.symm _ + e.symm _
          rw [← e.symm.map_add]
          congr 1; ext I; rfl
        map_twist' := fun x => by
          apply TwistHomRingType1.ext
          change e.symm _ = RingHom.id R (e.symm _)
          simp only [RingHom.id_apply]
          congr 1; ext I; rfl
        map_smul' := fun ⟨a⟩ x => by
          apply TwistHomRingType1.ext
          change e.symm _ = a * e.symm _
          have hs := e.symm.map_smul a (DFinsupp.mapRange
            (fun I (m : S I) => (⟨m.1.val, m.2⟩ : I.1)) (fun _ => rfl) x.val)
          rw [smul_eq_mul] at hs
          rw [← hs]
          congr 1; ext I; rfl }
    exact ⟨ULift.{u} s, fun I => S I.down, fun I => hneg I.down, fun I => hsmul I.down,
      fun I => hSimpHom I.down,
      ⟨(HomModuleDirectSum.reindexEquiv Equiv.ulift.symm).symm.trans φ⟩⟩

end ModMod1Ring

end Papers.arxiv_2101_03333

end
