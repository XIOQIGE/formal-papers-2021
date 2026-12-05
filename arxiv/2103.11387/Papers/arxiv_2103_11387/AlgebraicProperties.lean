module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Mohua Banerjee,
   "Topological Representation of Double Boolean Algebras", arXiv:2103.11387,
   https://arxiv.org/abs/2103.11387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11387.Defs
public import PaperLib.Order.CompleteLattice.ObjectOrientedConcept
public import Mathlib.Order.BooleanAlgebra.Basic
import PaperLib.Order.DoubleBooleanAlgebra.PrimeIdeal

/-!
# Algebraic Properties of Double Boolean Algebras

Formalization of Section 2.4 and the first part of Section 3 of Howlader–Banerjee, *Topological
Representation of Double Boolean Algebras* (`arXiv:2103.11387`, `2021-03-21`), under standard
Lean axioms.

## Main declarations

- `ooMotivationRel`, `ooMotivationContext`, `ooMotivationProtoconcept`,
  `ooMotivation_sep_witness`, `isFullyContextual_of_iso`,
  `fullyContextual_not_closed_under_subalgebra`: explicit 6 × 11 formal context separating fully
  contextual and pure double Boolean algebras and showing that fully contextual dBas are not
  closed under subalgebras (hence do not form a variety).
- `inf_dbaLE_bSup_le_sup`, `inf_dbaLE_bInf_le_sup`: sandwich inequalities
  `x ⊓ y ⊑ bSup x y ⊑ x ⊔ y` and `x ⊓ y ⊑ bInf x y ⊑ x ⊔ y`.
- `booleanAlgebra_toDoubleBooleanAlgebra_spec`, `toBooleanAlgebraOfNegEqOpp`,
  `toBooleanAlgebraOfNegEqOpp_le_iff`, `toBooleanAlgebraOfNegEqOpp_compl`: bidirectional
  characterization relating Boolean algebras and double Boolean algebras satisfying
  `neg a = opp a` and `neg (neg a) = a`.
- `pureSubalgebraMap`, `extendOfIsPure`, `extendOfIsPure_unique`, `pureSubalgebra_iso_iff`,
  `nonempty_iso_iff_pureSubalgebra`: restriction and unique extension of dBa isomorphisms between
  pure subalgebras of fully contextual dBas.

## Source correspondence

- `main.tex` (`arXiv:2103.11387`, `2021-03-21`):
  - §2.4: `ooMotivationRel`, `ooMotivationContext`, `ooMotivationProtoconcept`,
    `ooMotivation_sep_witness` (`Example \ref{motivation}`),
    `fullyContextual_not_closed_under_subalgebra` (`Observation`).
  - §3: `inf_dbaLE_bSup_le_sup`, `inf_dbaLE_bInf_le_sup` (`Proposition \ref{meet join}`),
    `booleanAlgebra_toDoubleBooleanAlgebra_spec`, `toBooleanAlgebraOfNegEqOpp`,
    `toBooleanAlgebraOfNegEqOpp_le_iff` (`Theorem \ref{Boolean and dBa}`), `pureSubalgebraMap`,
    `extendOfIsPure`, `extendOfIsPure_unique`, `pureSubalgebra_iso_iff`,
    `nonempty_iso_iff_pureSubalgebra` (`Theorem \ref{iso}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11387

open Set Function Order Concept
open scoped Order.DoubleBooleanAlgebra

/-! ### Section 2.4: Motivating 6 × 11 context and non-variety observation -/

/-- Incidence relation of the 6 × 11 formal context on `Fin 6 × Fin 11` (0-indexed:
$q_1,\dots,q_6$ correspond to $0,\dots,5$ and $s_1,\dots,s_{11}$ to $0,\dots,10$). -/
def ooMotivationRel (q : Fin 6) (s : Fin 11) : Prop :=
  match q, s with
  | 0, 0 | 0, 2 | 0, 4 | 0, 6 | 0, 9 => True
  | 1, 1 | 1, 2 | 1, 3 | 1, 5 | 1, 7 => True
  | 2, 0 | 2, 1 | 2, 3 | 2, 5 | 2, 8 => True
  | 3, 0 | 3, 2 | 3, 4 => True
  | 4, 4 | 4, 7 | 4, 8 | 4, 10 => True
  | 5, 10 => True
  | _, _ => False

/-- Decidability instance for the finite incidence relation `ooMotivationRel`. -/
instance instDecidableOoMotivationRel (q : Fin 6) (s : Fin 11) :
    Decidable (ooMotivationRel q s) := by
  match q, s with
  | 0, 0 | 0, 2 | 0, 4 | 0, 6 | 0, 9
  | 1, 1 | 1, 2 | 1, 3 | 1, 5 | 1, 7
  | 2, 0 | 2, 1 | 2, 3 | 2, 5 | 2, 8
  | 3, 0 | 3, 2 | 3, 4
  | 4, 4 | 4, 7 | 4, 8 | 4, 10
  | 5, 10 => exact isTrue trivial
  | 0, 1 | 0, 3 | 0, 5 | 0, 7 | 0, 8 | 0, 10
  | 1, 0 | 1, 4 | 1, 6 | 1, 8 | 1, 9 | 1, 10
  | 2, 2 | 2, 4 | 2, 6 | 2, 7 | 2, 9 | 2, 10
  | 3, 1 | 3, 3 | 3, 5 | 3, 6 | 3, 7 | 3, 8 | 3, 9 | 3, 10
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6 | 4, 9
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6 | 5, 7 | 5, 8 | 5, 9 =>
    exact isFalse False.elim

/-- The 6 × 11 motivating formal context $\mathbb{K} = (G, S, \Gamma)$. -/
def ooMotivationContext : Context where
  Obj := Fin 6
  PropCarrier := Fin 11
  rel := ooMotivationRel

@[simp, grind =] theorem ooMotivationContext_obj : ooMotivationContext.Obj = Fin 6 := rfl
@[simp, grind =] theorem ooMotivationContext_prop :
    ooMotivationContext.PropCarrier = Fin 11 := rfl
@[simp, grind =] theorem ooMotivationContext_rel (q : Fin 6) (s : Fin 11) :
    ooMotivationContext.rel q s ↔ ooMotivationRel q s := Iff.rfl

/-- Property-possibility image of `{2}` under `ooMotivationRel`. -/
theorem ooMotivation_propPos_B1 : propPos ooMotivationRel {2} = {0, 1, 3} := by
  ext q
  simp only [mem_propPos_iff, mem_singleton_iff, exists_eq_left, mem_insert_iff]
  revert q
  decide

/-- Object-necessity image of `{0, 1, 3, 5}` under `ooMotivationRel`. -/
theorem ooMotivation_objNec_A1 : objNec ooMotivationRel {0, 1, 3, 5} = {2, 6, 9} := by
  ext s
  simp only [mem_objNec_iff, mem_insert_iff, mem_singleton_iff]
  revert s
  decide

/-- Protoconcept condition for `({0, 1, 3, 5}, {2})` in the 6 × 11 motivating context. -/
theorem ooMotivation_propPos_objNec_A1 :
    propPos ooMotivationRel (objNec ooMotivationRel {0, 1, 3, 5}) =
      propPos ooMotivationRel {2} := by
  rw [ooMotivation_objNec_A1, ooMotivation_propPos_B1]
  ext q
  simp only [mem_propPos_iff, mem_insert_iff, mem_singleton_iff]
  revert q
  decide

/-- The distinguished object-oriented protoconcept $(\{q_1, q_2, q_4, q_6\}, \{s_3\})$ in the
6 × 11 motivating context that is neither meet-idempotent nor join-idempotent. -/
def ooMotivationProtoconcept : ObjOrientedProtoconcept (Fin 6) (Fin 11) ooMotivationRel :=
  ⟨{0, 1, 3, 5}, {2}, ooMotivation_propPos_objNec_A1⟩

@[simp, grind =] theorem ooMotivationProtoconcept_extent :
    ooMotivationProtoconcept.extent = {0, 1, 3, 5} := rfl

@[simp, grind =] theorem ooMotivationProtoconcept_intent :
    ooMotivationProtoconcept.intent = {2} := rfl

private lemma ooMotivationProtoconcept_not_infPart :
    ooMotivationProtoconcept ⊓ ooMotivationProtoconcept ≠ ooMotivationProtoconcept := by
  intro h
  have hi := congrArg ObjOrientedProtoconcept.intent h
  simp only [ObjOrientedProtoconcept.inf_intent, ooMotivationProtoconcept_extent,
    ooMotivationProtoconcept_intent, union_self, ooMotivation_objNec_A1] at hi
  have h6 : (6 : Fin 11) ∈ ({2} : Set (Fin 11)) := hi ▸ by simp
  exact absurd h6 (by decide)

private lemma ooMotivationProtoconcept_not_supPart :
    ooMotivationProtoconcept ⊔ ooMotivationProtoconcept ≠ ooMotivationProtoconcept := by
  intro h
  have he := congrArg ObjOrientedProtoconcept.extent h
  simp only [ObjOrientedProtoconcept.sup_extent, ooMotivationProtoconcept_extent,
    ooMotivationProtoconcept_intent, inter_self, ooMotivation_propPos_B1] at he
  have h5 : (5 : Fin 6) ∈ ({0, 1, 3} : Set (Fin 6)) :=
    he.symm ▸ (by simp : (5 : Fin 6) ∈ ({0, 1, 3, 5} : Set (Fin 6)))
  exact absurd h5 (by decide)

/-- Separation witness on the 6 × 11 relation `ooMotivationRel`: its object-oriented protoconcept
algebra is fully contextual yet not pure, while its object-oriented semiconcept algebra is pure
yet not fully contextual. -/
theorem ooMotivation_sep_witness :
    DoubleBooleanAlgebra.IsFullyContextual
        (ObjOrientedProtoconcept (Fin 6) (Fin 11) ooMotivationRel) ∧
      ¬ DoubleBooleanAlgebra.IsPure
        (ObjOrientedProtoconcept (Fin 6) (Fin 11) ooMotivationRel) ∧
      DoubleBooleanAlgebra.IsPure
        (ObjOrientedSemiconcept (Fin 6) (Fin 11) ooMotivationRel) ∧
      ¬ DoubleBooleanAlgebra.IsFullyContextual
        (ObjOrientedSemiconcept (Fin 6) (Fin 11) ooMotivationRel) := by
  refine ⟨inferInstance, ?_, inferInstance, ?_⟩
  · intro hpure
    rcases @DoubleBooleanAlgebra.IsPure.inf_self_or_sup_self _ _ hpure
      ooMotivationProtoconcept with h | h
    · exact ooMotivationProtoconcept_not_infPart h
    · exact ooMotivationProtoconcept_not_supPart h
  · intro hfc
    let y : ObjOrientedSemiconcept (Fin 6) (Fin 11) ooMotivationRel :=
      ⟨{0, 1, 3, 5}, objNec ooMotivationRel {0, 1, 3, 5}, Or.inl rfl⟩
    let x : ObjOrientedSemiconcept (Fin 6) (Fin 11) ooMotivationRel :=
      ⟨propPos ooMotivationRel {2}, {2}, Or.inr rfl⟩
    have hy : y ⊓ y = y := ObjOrientedSemiconcept.ext (by simp [y]) (by simp [y])
    have hx : x ⊔ x = x := ObjOrientedSemiconcept.ext (by simp [x]) (by simp [x])
    have hyx : y ⊔ y = x ⊓ x := ObjOrientedSemiconcept.ext
      (by
        dsimp [y, x]
        rw [inter_self, union_self, ooMotivation_propPos_objNec_A1])
      (by
        dsimp [y, x]
        rw [inter_self, union_self,
          (ooProtoconcept_iff ooMotivationRel).mp ooMotivation_propPos_objNec_A1])
    rcases hfc.exists_unique_of_eq hy hx hyx with ⟨z, ⟨hz1, hz2⟩, _⟩
    have hze : z.extent = {0, 1, 3, 5} := by
      simpa [y] using congrArg ObjOrientedSemiconcept.extent hz1
    have hzi : z.intent = {2} := by
      simpa [x] using congrArg ObjOrientedSemiconcept.intent hz2
    rcases z.objNec_eq_or_propPos_eq with h | h
    · rw [hze, hzi, ooMotivation_objNec_A1] at h
      have h6 : (6 : Fin 11) ∈ ({2} : Set (Fin 11)) := h ▸ by simp
      exact absurd h6 (by decide)
    · rw [hze, hzi, ooMotivation_propPos_B1] at h
      have h5 : (5 : Fin 6) ∈ ({0, 1, 3} : Set (Fin 6)) :=
        h.symm ▸ (by simp : (5 : Fin 6) ∈ ({0, 1, 3, 5} : Set (Fin 6)))
      exact absurd h5 (by decide)

/-- Full contextuality is transported along any double Boolean algebra isomorphism. -/
theorem isFullyContextual_of_iso {D M : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra M]
    [DoubleBooleanAlgebra.IsFullyContextual D] (e : DoubleBooleanIso D M) :
    DoubleBooleanAlgebra.IsFullyContextual M where
  le_antisymm {x y} hxy hyx := by
    have h1 : e.symm x ⊑ e.symm y := (e.symm.map_dbaLE_iff x y).mpr hxy
    have h2 : e.symm y ⊑ e.symm x := (e.symm.map_dbaLE_iff y x).mpr hyx
    have heq := DoubleBooleanAlgebra.IsContextual.le_antisymm h1 h2
    calc
      x = e (e.symm x) := (e.apply_symm_apply x).symm
      _ = e (e.symm y) := congrArg e heq
      _ = y := e.apply_symm_apply y
  exists_unique_of_eq {y x} hy hx hyx := by
    have hy' : e.symm y ⊓ e.symm y = e.symm y := by rw [← e.symm.map_inf, hy]
    have hx' : e.symm x ⊔ e.symm x = e.symm x := by rw [← e.symm.map_sup, hx]
    have hyx' : e.symm y ⊔ e.symm y = e.symm x ⊓ e.symm x := by
      rw [← e.symm.map_sup, ← e.symm.map_inf, hyx]
    rcases DoubleBooleanAlgebra.IsFullyContextual.exists_unique_of_eq hy' hx' hyx' with
      ⟨z, ⟨hz1, hz2⟩, huniq⟩
    refine ⟨e z, ⟨?_, ?_⟩, fun w ⟨hw1, hw2⟩ ↦ ?_⟩
    · rw [← e.map_inf, hz1, e.apply_symm_apply]
    · rw [← e.map_sup, hz2, e.apply_symm_apply]
    · have hwz : e.symm w = z := huniq (e.symm w)
        ⟨by rw [← e.symm.map_inf, hw1], by rw [← e.symm.map_sup, hw2]⟩
      calc
        w = e (e.symm w) := (e.apply_symm_apply w).symm
        _ = e z := congrArg e hwz

/-- The class of fully contextual double Boolean algebras is not closed under subalgebras (hence
does not form a variety): the object-oriented protoconcept algebra on `ooMotivationRel` is fully
contextual, while its subalgebra of object-oriented semiconcepts is not. -/
theorem fullyContextual_not_closed_under_subalgebra :
    let D := ObjOrientedProtoconcept (Fin 6) (Fin 11) ooMotivationRel
    let S : Set D := range (ObjOrientedSemiconcept.toProtoconcept (r := ooMotivationRel))
    ∃ (hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) (hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S)
      (hneg : ∀ x ∈ S, DoubleBooleanAlgebra.neg x ∈ S)
      (hopp : ∀ x ∈ S, DoubleBooleanAlgebra.opp x ∈ S)
      (htop : (⊤ : D) ∈ S) (hbot : (⊥ : D) ∈ S),
      DoubleBooleanAlgebra.IsFullyContextual D ∧
      ¬ @DoubleBooleanAlgebra.IsFullyContextual S
          (DoubleBooleanAlgebra.subalgebra S hinf hsup hneg hopp htop hbot) := by
  dsimp only
  let D := ObjOrientedProtoconcept (Fin 6) (Fin 11) ooMotivationRel
  let S : Set D := range (ObjOrientedSemiconcept.toProtoconcept (r := ooMotivationRel))
  have hinf : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a ⊓ b, ObjOrientedProtoconcept.ext rfl rfl⟩
  have hsup : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a ⊔ b, ObjOrientedProtoconcept.ext rfl rfl⟩
  have hneg : ∀ x ∈ S, DoubleBooleanAlgebra.neg x ∈ S := by
    rintro _ ⟨a, rfl⟩
    exact ⟨DoubleBooleanAlgebra.neg a, ObjOrientedProtoconcept.ext rfl rfl⟩
  have hopp : ∀ x ∈ S, DoubleBooleanAlgebra.opp x ∈ S := by
    rintro _ ⟨a, rfl⟩
    exact ⟨DoubleBooleanAlgebra.opp a, ObjOrientedProtoconcept.ext rfl rfl⟩
  have htop : (⊤ : D) ∈ S := ⟨⊤, ObjOrientedProtoconcept.ext rfl rfl⟩
  have hbot : (⊥ : D) ∈ S := ⟨⊥, ObjOrientedProtoconcept.ext rfl rfl⟩
  refine ⟨hinf, hsup, hneg, hopp, htop, hbot, inferInstance, fun hfc ↦ ?_⟩
  let _ : DoubleBooleanAlgebra S :=
    DoubleBooleanAlgebra.subalgebra S hinf hsup hneg hopp htop hbot
  let eEquiv : S ≃ ObjOrientedSemiconcept (Fin 6) (Fin 11) ooMotivationRel :=
    (Equiv.ofInjective (ObjOrientedSemiconcept.toProtoconcept (r := ooMotivationRel))
      ObjOrientedSemiconcept.toProtoconcept_injective).symm
  have he_val : ∀ s : S, (eEquiv.toFun s).toProtoconcept = s.1 := fun s ↦
    congrArg Subtype.val
      ((Equiv.ofInjective (ObjOrientedSemiconcept.toProtoconcept (r := ooMotivationRel))
        ObjOrientedSemiconcept.toProtoconcept_injective).apply_symm_apply s)
  let e : DoubleBooleanIso S (ObjOrientedSemiconcept (Fin 6) (Fin 11) ooMotivationRel) :=
    { toEquiv := eEquiv
      map_inf' := fun x y ↦ ObjOrientedSemiconcept.toProtoconcept_injective <| by
        rw [he_val]
        exact ObjOrientedProtoconcept.ext
          (by
            change x.1.extent ∪ y.1.extent = (eEquiv.toFun x).extent ∪ (eEquiv.toFun y).extent
            rw [← he_val x, ← he_val y]
            rfl)
          (by
            change objNec ooMotivationRel (x.1.extent ∪ y.1.extent) =
              objNec ooMotivationRel ((eEquiv.toFun x).extent ∪ (eEquiv.toFun y).extent)
            rw [← he_val x, ← he_val y]
            rfl)
      map_sup' := fun x y ↦ ObjOrientedSemiconcept.toProtoconcept_injective <| by
        rw [he_val]
        exact ObjOrientedProtoconcept.ext
          (by
            change propPos ooMotivationRel (x.1.intent ∩ y.1.intent) =
              propPos ooMotivationRel ((eEquiv.toFun x).intent ∩ (eEquiv.toFun y).intent)
            rw [← he_val x, ← he_val y]
            rfl)
          (by
            change x.1.intent ∩ y.1.intent = (eEquiv.toFun x).intent ∩ (eEquiv.toFun y).intent
            rw [← he_val x, ← he_val y]
            rfl)
      map_neg' := fun x ↦ ObjOrientedSemiconcept.toProtoconcept_injective <| by
        rw [he_val]
        exact ObjOrientedProtoconcept.ext
          (by
            change x.1.extentᶜ = (eEquiv.toFun x).extentᶜ
            rw [← he_val x]
            rfl)
          (by
            change objNec ooMotivationRel x.1.extentᶜ =
              objNec ooMotivationRel (eEquiv.toFun x).extentᶜ
            rw [← he_val x]
            rfl)
      map_opp' := fun x ↦ ObjOrientedSemiconcept.toProtoconcept_injective <| by
        rw [he_val]
        exact ObjOrientedProtoconcept.ext
          (by
            change propPos ooMotivationRel x.1.intentᶜ =
              propPos ooMotivationRel (eEquiv.toFun x).intentᶜ
            rw [← he_val x]
            rfl)
          (by
            change x.1.intentᶜ = (eEquiv.toFun x).intentᶜ
            rw [← he_val x]
            rfl)
      map_top' := ObjOrientedSemiconcept.toProtoconcept_injective <| by
        rw [he_val]
        exact ObjOrientedProtoconcept.ext rfl rfl
      map_bot' := ObjOrientedSemiconcept.toProtoconcept_injective <| by
        rw [he_val]
        exact ObjOrientedProtoconcept.ext rfl rfl }
  exact ooMotivation_sep_witness.2.2.2 (@isFullyContextual_of_iso _ _ _ _ hfc e)

/-! ### Section 3: Meet-join inequalities and Boolean algebra characterization -/

section AlgebraicProps

variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Meet-to-join sandwich inequality for derived Boolean join:
$x \sqcap y \sqsubseteq x \vee y \sqsubseteq x \sqcup y$. -/
theorem inf_dbaLE_bSup_le_sup (x y : D) :
    x ⊓ y ⊑ DoubleBooleanAlgebra.bSup x y ∧ DoubleBooleanAlgebra.bSup x y ⊑ x ⊔ y :=
  ⟨DoubleBooleanAlgebra.inf_dbaLE_bSup x y, DoubleBooleanAlgebra.bSup_dbaLE_sup x y⟩

/-- Meet-to-join sandwich inequality for derived Boolean meet:
$x \sqcap y \sqsubseteq x \wedge y \sqsubseteq x \sqcup y$. -/
theorem inf_dbaLE_bInf_le_sup (x y : D) :
    x ⊓ y ⊑ DoubleBooleanAlgebra.bInf x y ∧ DoubleBooleanAlgebra.bInf x y ⊑ x ⊔ y :=
  ⟨DoubleBooleanAlgebra.inf_dbaLE_bInf x y, DoubleBooleanAlgebra.bInf_dbaLE_sup x y⟩

/-- Forward characterization of Boolean algebras as double Boolean algebras: every
`BooleanAlgebra B` induces a fully contextual and pure double Boolean algebra via
`BooleanAlgebra.toDoubleBooleanAlgebra`, with coinciding involutive negations and Wille's
quasi-order agreeing with $\le$. -/
theorem booleanAlgebra_toDoubleBooleanAlgebra_spec {B : Type*} [BooleanAlgebra B] :
    @DoubleBooleanAlgebra.IsFullyContextual B BooleanAlgebra.toDoubleBooleanAlgebra ∧
      @DoubleBooleanAlgebra.IsPure B BooleanAlgebra.toDoubleBooleanAlgebra ∧
      (∀ a : B,
        @DoubleBooleanAlgebra.neg B BooleanAlgebra.toDoubleBooleanAlgebra a =
          @DoubleBooleanAlgebra.opp B BooleanAlgebra.toDoubleBooleanAlgebra a ∧
        @DoubleBooleanAlgebra.neg B BooleanAlgebra.toDoubleBooleanAlgebra
          (@DoubleBooleanAlgebra.neg B BooleanAlgebra.toDoubleBooleanAlgebra a) = a) ∧
      (∀ x y : B,
        @DoubleBooleanAlgebra.dbaLE B BooleanAlgebra.toDoubleBooleanAlgebra x y ↔ x ≤ y) :=
  ⟨BooleanAlgebra.isFullyContextual_toDoubleBooleanAlgebra,
   BooleanAlgebra.isPure_toDoubleBooleanAlgebra,
   fun a ↦ ⟨rfl, compl_compl a⟩,
   BooleanAlgebra.dbaLE_iff_le⟩

/-- Converse characterization: any double Boolean algebra satisfying $\neg a = \lrcorner a$ and
$\neg\neg a = a$ for all $a \in D$ forms a `BooleanAlgebra` with the same `⊓`, `⊔`, `⊤`, `⊥`,
partial order `⊑`, and complement `neg`. -/
@[instance_reducible]
def toBooleanAlgebraOfNegEqOpp
    (hno : ∀ a : D, DoubleBooleanAlgebra.neg a = DoubleBooleanAlgebra.opp a)
    (hnn : ∀ a : D, DoubleBooleanAlgebra.neg (DoubleBooleanAlgebra.neg a) = a) :
    BooleanAlgebra D where
  le := DoubleBooleanAlgebra.dbaLE
  le_refl := DoubleBooleanAlgebra.dbaLE_refl
  le_trans _ _ _ := DoubleBooleanAlgebra.dbaLE_trans
  le_antisymm {x y} hxy hyx := by
    have ⟨hinf, _⟩ := DoubleBooleanAlgebra.dbaLE_antisymm_iff.mp ⟨hxy, hyx⟩
    rw [← DoubleBooleanAlgebra.neg_neg_eq_inf_self x,
      ← DoubleBooleanAlgebra.neg_neg_eq_inf_self y, hnn, hnn] at hinf
    exact hinf
  inf := (· ⊓ ·)
  inf_le_left := DoubleBooleanAlgebra.inf_dbaLE_left
  inf_le_right := DoubleBooleanAlgebra.inf_dbaLE_right
  le_inf {x y z} hxy hxz := by
    have hinf : x ⊓ x = x := (DoubleBooleanAlgebra.neg_neg_eq_inf_self x).symm.trans (hnn x)
    have h1 : x ⊓ y = x := hxy.1.trans hinf
    have h2 : x ⊓ z = x := hxz.1.trans hinf
    exact DoubleBooleanAlgebra.dbaLE_of_inf_eq (by
      rw [DoubleBooleanAlgebra.inf_assoc, h1, h2])
  sup := (· ⊔ ·)
  le_sup_left := DoubleBooleanAlgebra.dbaLE_sup_left
  le_sup_right := DoubleBooleanAlgebra.dbaLE_sup_right
  sup_le {x y z} hxz hyz := by
    have hsup : z ⊔ z = z := by
      rw [← DoubleBooleanAlgebra.opp_opp_eq_sup_self z, ← hno, ← hno, hnn]
    have h1 : x ⊔ z = z := hxz.2.trans hsup
    have h2 : y ⊔ z = z := hyz.2.trans hsup
    exact DoubleBooleanAlgebra.dbaLE_of_sup_eq (by
      rw [← DoubleBooleanAlgebra.sup_assoc, h2, h1])
  le_sup_inf x y z := by
    have hsup_eq : ∀ u v : D, u ⊔ v = DoubleBooleanAlgebra.bSup u v := fun u v ↦ by
      have hle1 : DoubleBooleanAlgebra.bSup u v ⊑ u ⊔ v :=
        DoubleBooleanAlgebra.bSup_dbaLE_sup u v
      have hle2 : u ⊔ v ⊑ DoubleBooleanAlgebra.bSup u v := by
        have h1 : u ⊑ DoubleBooleanAlgebra.bSup u v := by
          have hsub : DoubleBooleanAlgebra.neg u ⊓ DoubleBooleanAlgebra.neg v ⊑
              DoubleBooleanAlgebra.neg u := DoubleBooleanAlgebra.inf_dbaLE_left _ _
          have hneg := ((DoubleBooleanAlgebra.dbaLE_iff_neg_and_opp _ _).mp hsub).1
          rw [hnn] at hneg
          exact hneg
        have h2 : v ⊑ DoubleBooleanAlgebra.bSup u v := by
          have hsub : DoubleBooleanAlgebra.neg u ⊓ DoubleBooleanAlgebra.neg v ⊑
              DoubleBooleanAlgebra.neg v := DoubleBooleanAlgebra.inf_dbaLE_right _ _
          have hneg := ((DoubleBooleanAlgebra.dbaLE_iff_neg_and_opp _ _).mp hsub).1
          rw [hnn] at hneg
          exact hneg
        have hsup_idem :
            DoubleBooleanAlgebra.bSup u v ⊔ DoubleBooleanAlgebra.bSup u v =
              DoubleBooleanAlgebra.bSup u v := by
          rw [← DoubleBooleanAlgebra.opp_opp_eq_sup_self, ← hno, ← hno, hnn]
        have hs1 : u ⊔ DoubleBooleanAlgebra.bSup u v = DoubleBooleanAlgebra.bSup u v :=
          h1.2.trans hsup_idem
        have hs2 : v ⊔ DoubleBooleanAlgebra.bSup u v = DoubleBooleanAlgebra.bSup u v :=
          h2.2.trans hsup_idem
        exact DoubleBooleanAlgebra.dbaLE_of_sup_eq (by
          rw [← DoubleBooleanAlgebra.sup_assoc, hs2, hs1])
      have ⟨hinf, _⟩ := DoubleBooleanAlgebra.dbaLE_antisymm_iff.mp ⟨hle2, hle1⟩
      rw [← DoubleBooleanAlgebra.neg_neg_eq_inf_self, hnn,
        ← DoubleBooleanAlgebra.neg_neg_eq_inf_self, hnn] at hinf
      exact hinf
    have heq :
        DoubleBooleanAlgebra.bSup x y ⊓ DoubleBooleanAlgebra.bSup x z =
          DoubleBooleanAlgebra.bSup x (y ⊓ z) := by
      have hv := congrArg Subtype.val
        (sup_inf_left (DoubleBooleanAlgebra.toInfSubalgebra x)
          (DoubleBooleanAlgebra.toInfSubalgebra y)
          (DoubleBooleanAlgebra.toInfSubalgebra z)).symm
      simpa only [DoubleBooleanAlgebra.InfSubalgebra.coe_inf,
        DoubleBooleanAlgebra.InfSubalgebra.coe_sup, DoubleBooleanAlgebra.toInfSubalgebra_coe,
        DoubleBooleanAlgebra.bSup_def, DoubleBooleanAlgebra.neg_inf_self,
        DoubleBooleanAlgebra.inf_self_inf, DoubleBooleanAlgebra.inf_inf_self] using hv
    rw [hsup_eq x y, hsup_eq x z, hsup_eq x (y ⊓ z), heq]
    exact DoubleBooleanAlgebra.dbaLE_refl _
  compl := DoubleBooleanAlgebra.neg
  top := ⊤
  bot := ⊥
  bot_le := DoubleBooleanAlgebra.bot_dbaLE
  le_top := DoubleBooleanAlgebra.dbaLE_top
  inf_compl_le_bot x := by
    rw [DoubleBooleanAlgebra.inf_neg_self]
    exact DoubleBooleanAlgebra.dbaLE_refl ⊥
  top_le_sup_compl x := by
    rw [hno x, DoubleBooleanAlgebra.sup_opp_self]
    exact DoubleBooleanAlgebra.dbaLE_refl ⊤
  sdiff x y := x ⊓ DoubleBooleanAlgebra.neg y
  himp x y := y ⊔ DoubleBooleanAlgebra.neg x
  sdiff_eq _ _ := rfl
  himp_eq _ _ := rfl

/-- On `toBooleanAlgebraOfNegEqOpp hno hnn`, the Boolean algebra partial order coincides with
Wille's quasi-order `⊑`. -/
@[grind =] theorem toBooleanAlgebraOfNegEqOpp_le_iff
    (hno : ∀ a : D, DoubleBooleanAlgebra.neg a = DoubleBooleanAlgebra.opp a)
    (hnn : ∀ a : D, DoubleBooleanAlgebra.neg (DoubleBooleanAlgebra.neg a) = a) (x y : D) :
    @LE.le D (toBooleanAlgebraOfNegEqOpp hno hnn).toLE x y ↔ x ⊑ y := Iff.rfl

/-- On `toBooleanAlgebraOfNegEqOpp hno hnn`, the Boolean complement coincides with `neg`. -/
@[grind =] theorem toBooleanAlgebraOfNegEqOpp_compl
    (hno : ∀ a : D, DoubleBooleanAlgebra.neg a = DoubleBooleanAlgebra.opp a)
    (hnn : ∀ a : D, DoubleBooleanAlgebra.neg (DoubleBooleanAlgebra.neg a) = a) (x : D) :
    @Compl.compl D (toBooleanAlgebraOfNegEqOpp hno hnn).toCompl x =
      DoubleBooleanAlgebra.neg x := rfl

end AlgebraicProps

/-! ### Section 3: Unique isomorphism extension for fully contextual dBas -/

section IsoExtension

/-- Restriction of a double Boolean algebra isomorphism `f : D ≃_dBa M` to the pure subalgebras
`PureSubalgebra D → PureSubalgebra M`. -/
def pureSubalgebraMap {D M : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra M]
    (f : DoubleBooleanIso D M) :
    DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M) where
  toFun x := ⟨f x.1, by
    rcases x.2 with hx | hx
    · exact Or.inl (by rw [← f.map_inf, hx])
    · exact Or.inr (by rw [← f.map_sup, hx])⟩
  invFun y := ⟨f.symm y.1, by
    rcases y.2 with hy | hy
    · exact Or.inl (by rw [← f.symm.map_inf, hy])
    · exact Or.inr (by rw [← f.symm.map_sup, hy])⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.1)
  right_inv y := Subtype.ext (f.apply_symm_apply y.1)
  map_inf' _ _ := Subtype.ext (f.map_inf _ _)
  map_sup' _ _ := Subtype.ext (f.map_sup _ _)
  map_neg' _ := Subtype.ext (f.map_neg _)
  map_opp' _ := Subtype.ext (f.map_opp _)
  map_top' := Subtype.ext f.map_top
  map_bot' := Subtype.ext f.map_bot

@[simp, grind =] theorem pureSubalgebraMap_apply {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] (f : DoubleBooleanIso D M)
    (x : DoubleBooleanAlgebra.PureSubalgebra D) :
    (pureSubalgebraMap f x).1 = f x.1 := rfl

@[simp, grind =] theorem pureSubalgebraMap_symm_apply {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] (f : DoubleBooleanIso D M)
    (y : DoubleBooleanAlgebra.PureSubalgebra M) :
    ((pureSubalgebraMap f).symm y).1 = f.symm y.1 := rfl

/-- Given an isomorphism between pure subalgebras into a fully contextual double Boolean algebra
`M`, every element `x : D` determines a unique element `z : M` whose meet and join parts match
`h (x ⊓ x)` and `h (x ⊔ x)`. -/
theorem exists_unique_extendOfIsPure {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual M]
    (h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M)) (x : D) :
    ∃! z : M,
      z ⊓ z = (h ⟨x ⊓ x, Or.inl (DoubleBooleanAlgebra.inf_self_idem x)⟩).1 ∧
      z ⊔ z = (h ⟨x ⊔ x, Or.inr (DoubleBooleanAlgebra.sup_self_idem x)⟩).1 := by
  let xinf : DoubleBooleanAlgebra.PureSubalgebra D :=
    ⟨x ⊓ x, Or.inl (DoubleBooleanAlgebra.inf_self_idem x)⟩
  let xsup : DoubleBooleanAlgebra.PureSubalgebra D :=
    ⟨x ⊔ x, Or.inr (DoubleBooleanAlgebra.sup_self_idem x)⟩
  have hy : (h xinf).1 ⊓ (h xinf).1 = (h xinf).1 := by
    have hinf := congrArg Subtype.val (h.map_inf xinf xinf)
    rw [DoubleBooleanAlgebra.PureSubalgebra.coe_inf] at hinf
    have hself : xinf ⊓ xinf = xinf :=
      DoubleBooleanAlgebra.PureSubalgebra.ext (DoubleBooleanAlgebra.inf_self_idem x)
    rw [hself] at hinf
    exact hinf.symm
  have hz : (h xsup).1 ⊔ (h xsup).1 = (h xsup).1 := by
    have hsup := congrArg Subtype.val (h.map_sup xsup xsup)
    rw [DoubleBooleanAlgebra.PureSubalgebra.coe_sup] at hsup
    have hself : xsup ⊔ xsup = xsup :=
      DoubleBooleanAlgebra.PureSubalgebra.ext (DoubleBooleanAlgebra.sup_self_idem x)
    rw [hself] at hsup
    exact hsup.symm
  have hyz : (h xinf).1 ⊔ (h xinf).1 = (h xsup).1 ⊓ (h xsup).1 := by
    have heq : xinf ⊔ xinf = xsup ⊓ xsup :=
      DoubleBooleanAlgebra.PureSubalgebra.ext (DoubleBooleanAlgebra.inf_self_sup_self x)
    have hs := congrArg Subtype.val (h.map_sup xinf xinf)
    rw [DoubleBooleanAlgebra.PureSubalgebra.coe_sup] at hs
    have hi := congrArg Subtype.val (h.map_inf xsup xsup)
    rw [DoubleBooleanAlgebra.PureSubalgebra.coe_inf] at hi
    exact hs.symm.trans ((congrArg (fun p ↦ (h p).1) heq).trans hi)
  exact DoubleBooleanAlgebra.IsFullyContextual.exists_unique_of_eq hy hz hyz

/-- Underlying map of the isomorphism extension from `PureSubalgebra D` to `PureSubalgebra M`. -/
noncomputable def extendOfIsPureFun {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual M]
    (h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M)) (x : D) : M :=
  Classical.choose (exists_unique_extendOfIsPure h x)

private lemma extendOfIsPureFun_spec {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual M]
    (h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M)) (x : D) :
    extendOfIsPureFun h x ⊓ extendOfIsPureFun h x =
        (h ⟨x ⊓ x, Or.inl (DoubleBooleanAlgebra.inf_self_idem x)⟩).1 ∧
      extendOfIsPureFun h x ⊔ extendOfIsPureFun h x =
        (h ⟨x ⊔ x, Or.inr (DoubleBooleanAlgebra.sup_self_idem x)⟩).1 :=
  (Classical.choose_spec (exists_unique_extendOfIsPure h x)).1

private lemma extendOfIsPureFun_eq_of_parts {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual M]
    (h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M)) {x : D} {w : M}
    (hw1 : w ⊓ w = (h ⟨x ⊓ x, Or.inl (DoubleBooleanAlgebra.inf_self_idem x)⟩).1)
    (hw2 : w ⊔ w = (h ⟨x ⊔ x, Or.inr (DoubleBooleanAlgebra.sup_self_idem x)⟩).1) :
    extendOfIsPureFun h x = w := by
  obtain ⟨h1, h2⟩ := extendOfIsPureFun_spec h x
  have hba := DoubleBooleanAlgebra.dbaLE_antisymm_iff.mpr ⟨h1.trans hw1.symm, h2.trans hw2.symm⟩
  exact DoubleBooleanAlgebra.IsContextual.le_antisymm hba.1 hba.2

private lemma extendOfIsPureFun_map_inf {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual M]
    (h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M)) (x y : D) :
    extendOfIsPureFun h (x ⊓ y) = extendOfIsPureFun h x ⊓ extendOfIsPureFun h y := by
  obtain ⟨fx1, _⟩ := extendOfIsPureFun_spec h x
  obtain ⟨fy1, _⟩ := extendOfIsPureFun_spec h y
  let xinf : DoubleBooleanAlgebra.PureSubalgebra D :=
    ⟨x ⊓ x, Or.inl (DoubleBooleanAlgebra.inf_self_idem x)⟩
  let yinf : DoubleBooleanAlgebra.PureSubalgebra D :=
    ⟨y ⊓ y, Or.inl (DoubleBooleanAlgebra.inf_self_idem y)⟩
  have hxy : extendOfIsPureFun h x ⊓ extendOfIsPureFun h y = (h (xinf ⊓ yinf)).1 := by
    rw [h.map_inf, DoubleBooleanAlgebra.PureSubalgebra.coe_inf, ← fx1, ← fy1,
      DoubleBooleanAlgebra.inf_self_inf, DoubleBooleanAlgebra.inf_inf_self]
  refine extendOfIsPureFun_eq_of_parts h ?_ ?_
  · rw [DoubleBooleanAlgebra.inf_idem_inf, hxy]
    congr 2
    apply DoubleBooleanAlgebra.PureSubalgebra.ext
    rw [DoubleBooleanAlgebra.PureSubalgebra.coe_inf]
    change (x ⊓ x) ⊓ (y ⊓ y) = (x ⊓ y) ⊓ (x ⊓ y)
    rw [DoubleBooleanAlgebra.inf_idem_inf, DoubleBooleanAlgebra.inf_self_inf,
      DoubleBooleanAlgebra.inf_inf_self]
  · rw [hxy, ← DoubleBooleanAlgebra.PureSubalgebra.coe_sup, ← h.map_sup]
    congr 2
    apply DoubleBooleanAlgebra.PureSubalgebra.ext
    rw [DoubleBooleanAlgebra.PureSubalgebra.coe_sup, DoubleBooleanAlgebra.PureSubalgebra.coe_inf]
    change ((x ⊓ x) ⊓ (y ⊓ y)) ⊔ ((x ⊓ x) ⊓ (y ⊓ y)) = (x ⊓ y) ⊔ (x ⊓ y)
    rw [DoubleBooleanAlgebra.inf_self_inf, DoubleBooleanAlgebra.inf_inf_self]

private lemma extendOfIsPureFun_map_sup {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual M]
    (h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M)) (x y : D) :
    extendOfIsPureFun h (x ⊔ y) = extendOfIsPureFun h x ⊔ extendOfIsPureFun h y := by
  obtain ⟨_, fx2⟩ := extendOfIsPureFun_spec h x
  obtain ⟨_, fy2⟩ := extendOfIsPureFun_spec h y
  let xsup : DoubleBooleanAlgebra.PureSubalgebra D :=
    ⟨x ⊔ x, Or.inr (DoubleBooleanAlgebra.sup_self_idem x)⟩
  let ysup : DoubleBooleanAlgebra.PureSubalgebra D :=
    ⟨y ⊔ y, Or.inr (DoubleBooleanAlgebra.sup_self_idem y)⟩
  have hxy : extendOfIsPureFun h x ⊔ extendOfIsPureFun h y = (h (xsup ⊔ ysup)).1 := by
    rw [h.map_sup, DoubleBooleanAlgebra.PureSubalgebra.coe_sup, ← fx2, ← fy2,
      DoubleBooleanAlgebra.sup_self_sup, DoubleBooleanAlgebra.sup_sup_self]
  refine extendOfIsPureFun_eq_of_parts h ?_ ?_
  · rw [hxy, ← DoubleBooleanAlgebra.PureSubalgebra.coe_inf, ← h.map_inf]
    congr 2
    apply DoubleBooleanAlgebra.PureSubalgebra.ext
    rw [DoubleBooleanAlgebra.PureSubalgebra.coe_inf, DoubleBooleanAlgebra.PureSubalgebra.coe_sup]
    change ((x ⊔ x) ⊔ (y ⊔ y)) ⊓ ((x ⊔ x) ⊔ (y ⊔ y)) = (x ⊔ y) ⊓ (x ⊔ y)
    rw [DoubleBooleanAlgebra.sup_self_sup, DoubleBooleanAlgebra.sup_sup_self]
  · rw [DoubleBooleanAlgebra.sup_idem_sup, hxy]
    congr 2
    apply DoubleBooleanAlgebra.PureSubalgebra.ext
    rw [DoubleBooleanAlgebra.PureSubalgebra.coe_sup]
    change (x ⊔ x) ⊔ (y ⊔ y) = (x ⊔ y) ⊔ (x ⊔ y)
    rw [DoubleBooleanAlgebra.sup_idem_sup, DoubleBooleanAlgebra.sup_self_sup,
      DoubleBooleanAlgebra.sup_sup_self]

private lemma extendOfIsPureFun_pure {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual M]
    (h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M)) (x : DoubleBooleanAlgebra.PureSubalgebra D) :
    extendOfIsPureFun h x.1 = (h x).1 := by
  obtain ⟨h1, h2⟩ := extendOfIsPureFun_spec h x.1
  rcases x.2 with hx | hx
  · calc
      extendOfIsPureFun h x.1 = extendOfIsPureFun h (x.1 ⊓ x.1) := by rw [hx]
      _ = extendOfIsPureFun h x.1 ⊓ extendOfIsPureFun h x.1 := extendOfIsPureFun_map_inf h x.1 x.1
      _ = (h ⟨x.1 ⊓ x.1, Or.inl (DoubleBooleanAlgebra.inf_self_idem x.1)⟩).1 := h1
      _ = (h x).1 := congrArg (fun p ↦ (h p).1) (DoubleBooleanAlgebra.PureSubalgebra.ext hx)
  · calc
      extendOfIsPureFun h x.1 = extendOfIsPureFun h (x.1 ⊔ x.1) := by rw [hx]
      _ = extendOfIsPureFun h x.1 ⊔ extendOfIsPureFun h x.1 := extendOfIsPureFun_map_sup h x.1 x.1
      _ = (h ⟨x.1 ⊔ x.1, Or.inr (DoubleBooleanAlgebra.sup_self_idem x.1)⟩).1 := h2
      _ = (h x).1 := congrArg (fun p ↦ (h p).1) (DoubleBooleanAlgebra.PureSubalgebra.ext hx)

/-- Extension of an isomorphism $h : D_p \simeq_{\mathrm{dBa}} M_p$ between the pure
subalgebras of two fully contextual double Boolean algebras to an isomorphism
$D \simeq_{\mathrm{dBa}} M$. -/
noncomputable def extendOfIsPure {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual D]
    [DoubleBooleanAlgebra.IsFullyContextual M]
    (h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M)) :
    DoubleBooleanIso D M where
  toFun := extendOfIsPureFun h
  invFun := extendOfIsPureFun h.symm
  left_inv x := by
    obtain ⟨g1, g2⟩ := extendOfIsPureFun_spec h x
    refine extendOfIsPureFun_eq_of_parts h.symm ?_ ?_
    · have hx :
          (⟨extendOfIsPureFun h x ⊓ extendOfIsPureFun h x,
            Or.inl (DoubleBooleanAlgebra.inf_self_idem _)⟩ :
            DoubleBooleanAlgebra.PureSubalgebra M) =
          h ⟨x ⊓ x, Or.inl (DoubleBooleanAlgebra.inf_self_idem x)⟩ :=
        DoubleBooleanAlgebra.PureSubalgebra.ext g1
      rw [hx]
      exact (congrArg Subtype.val
        (h.symm_apply_apply ⟨x ⊓ x, Or.inl (DoubleBooleanAlgebra.inf_self_idem x)⟩)).symm
    · have hx :
          (⟨extendOfIsPureFun h x ⊔ extendOfIsPureFun h x,
            Or.inr (DoubleBooleanAlgebra.sup_self_idem _)⟩ :
            DoubleBooleanAlgebra.PureSubalgebra M) =
          h ⟨x ⊔ x, Or.inr (DoubleBooleanAlgebra.sup_self_idem x)⟩ :=
        DoubleBooleanAlgebra.PureSubalgebra.ext g2
      rw [hx]
      exact (congrArg Subtype.val
        (h.symm_apply_apply ⟨x ⊔ x, Or.inr (DoubleBooleanAlgebra.sup_self_idem x)⟩)).symm
  right_inv y := by
    obtain ⟨g1, g2⟩ := extendOfIsPureFun_spec h.symm y
    refine extendOfIsPureFun_eq_of_parts h ?_ ?_
    · have hy :
          (⟨extendOfIsPureFun h.symm y ⊓ extendOfIsPureFun h.symm y,
            Or.inl (DoubleBooleanAlgebra.inf_self_idem _)⟩ :
            DoubleBooleanAlgebra.PureSubalgebra D) =
          h.symm ⟨y ⊓ y, Or.inl (DoubleBooleanAlgebra.inf_self_idem y)⟩ :=
        DoubleBooleanAlgebra.PureSubalgebra.ext g1
      rw [hy]
      exact (congrArg Subtype.val
        (h.apply_symm_apply ⟨y ⊓ y, Or.inl (DoubleBooleanAlgebra.inf_self_idem y)⟩)).symm
    · have hy :
          (⟨extendOfIsPureFun h.symm y ⊔ extendOfIsPureFun h.symm y,
            Or.inr (DoubleBooleanAlgebra.sup_self_idem _)⟩ :
            DoubleBooleanAlgebra.PureSubalgebra D) =
          h.symm ⟨y ⊔ y, Or.inr (DoubleBooleanAlgebra.sup_self_idem y)⟩ :=
        DoubleBooleanAlgebra.PureSubalgebra.ext g2
      rw [hy]
      exact (congrArg Subtype.val
        (h.apply_symm_apply ⟨y ⊔ y, Or.inr (DoubleBooleanAlgebra.sup_self_idem y)⟩)).symm
  map_inf' x y := by exact extendOfIsPureFun_map_inf h x y
  map_sup' x y := by exact extendOfIsPureFun_map_sup h x y
  map_neg' x := by
    let xinf : DoubleBooleanAlgebra.PureSubalgebra D :=
      ⟨x ⊓ x, Or.inl (DoubleBooleanAlgebra.inf_self_idem x)⟩
    calc
      extendOfIsPureFun h (DoubleBooleanAlgebra.neg x)
          = extendOfIsPureFun h (DoubleBooleanAlgebra.neg xinf).1 := by
            rw [DoubleBooleanAlgebra.PureSubalgebra.coe_neg]
            change extendOfIsPureFun h (DoubleBooleanAlgebra.neg x) =
              extendOfIsPureFun h (DoubleBooleanAlgebra.neg (x ⊓ x))
            rw [DoubleBooleanAlgebra.neg_inf_self]
      _ = (h (DoubleBooleanAlgebra.neg xinf)).1 := extendOfIsPureFun_pure h _
      _ = DoubleBooleanAlgebra.neg (h xinf).1 := by
            rw [h.map_neg, DoubleBooleanAlgebra.PureSubalgebra.coe_neg]
      _ = DoubleBooleanAlgebra.neg (extendOfIsPureFun h x ⊓ extendOfIsPureFun h x) := by
            rw [(extendOfIsPureFun_spec h x).1]
      _ = DoubleBooleanAlgebra.neg (extendOfIsPureFun h x) := DoubleBooleanAlgebra.neg_inf_self _
  map_opp' x := by
    let xsup : DoubleBooleanAlgebra.PureSubalgebra D :=
      ⟨x ⊔ x, Or.inr (DoubleBooleanAlgebra.sup_self_idem x)⟩
    calc
      extendOfIsPureFun h (DoubleBooleanAlgebra.opp x)
          = extendOfIsPureFun h (DoubleBooleanAlgebra.opp xsup).1 := by
            rw [DoubleBooleanAlgebra.PureSubalgebra.coe_opp]
            change extendOfIsPureFun h (DoubleBooleanAlgebra.opp x) =
              extendOfIsPureFun h (DoubleBooleanAlgebra.opp (x ⊔ x))
            rw [DoubleBooleanAlgebra.opp_sup_self]
      _ = (h (DoubleBooleanAlgebra.opp xsup)).1 := extendOfIsPureFun_pure h _
      _ = DoubleBooleanAlgebra.opp (h xsup).1 := by
            rw [h.map_opp, DoubleBooleanAlgebra.PureSubalgebra.coe_opp]
      _ = DoubleBooleanAlgebra.opp (extendOfIsPureFun h x ⊔ extendOfIsPureFun h x) := by
            rw [(extendOfIsPureFun_spec h x).2]
      _ = DoubleBooleanAlgebra.opp (extendOfIsPureFun h x) := DoubleBooleanAlgebra.opp_sup_self _
  map_top' := by
    calc
      extendOfIsPureFun h (⊤ : D) =
          extendOfIsPureFun h (⊤ : DoubleBooleanAlgebra.PureSubalgebra D).1 := by
            rw [DoubleBooleanAlgebra.PureSubalgebra.coe_top]
      _ = (h ⊤).1 := extendOfIsPureFun_pure h ⊤
      _ = ⊤ := by rw [h.map_top, DoubleBooleanAlgebra.PureSubalgebra.coe_top]
  map_bot' := by
    calc
      extendOfIsPureFun h (⊥ : D) =
          extendOfIsPureFun h (⊥ : DoubleBooleanAlgebra.PureSubalgebra D).1 := by
            rw [DoubleBooleanAlgebra.PureSubalgebra.coe_bot]
      _ = (h ⊥).1 := extendOfIsPureFun_pure h ⊥
      _ = ⊥ := by rw [h.map_bot, DoubleBooleanAlgebra.PureSubalgebra.coe_bot]

/-- `extendOfIsPure h` restricts on `PureSubalgebra D` back to `h`. -/
@[simp, grind =] theorem pureSubalgebraMap_extendOfIsPure
    {D M : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra M]
    [DoubleBooleanAlgebra.IsFullyContextual D] [DoubleBooleanAlgebra.IsFullyContextual M]
    (h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
      (DoubleBooleanAlgebra.PureSubalgebra M)) :
    pureSubalgebraMap (extendOfIsPure h) = h := by
  ext x
  exact extendOfIsPureFun_pure h x

/-- Uniqueness of the isomorphism extension from `PureSubalgebra D` to `PureSubalgebra M`. -/
theorem extendOfIsPure_unique {D M : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra M]
    [DoubleBooleanAlgebra.IsContextual M]
    {f₁ f₂ : DoubleBooleanIso D M}
    (h : pureSubalgebraMap f₁ = pureSubalgebraMap f₂) : f₁ = f₂ := by
  ext x
  have h1 : f₁ x ⊓ f₁ x = f₂ x ⊓ f₂ x := by
    rw [← f₁.map_inf, ← f₂.map_inf]
    exact congrArg (fun g ↦ (g ⟨x ⊓ x, Or.inl (DoubleBooleanAlgebra.inf_self_idem x)⟩).1) h
  have h2 : f₁ x ⊔ f₁ x = f₂ x ⊔ f₂ x := by
    rw [← f₁.map_sup, ← f₂.map_sup]
    exact congrArg (fun g ↦ (g ⟨x ⊔ x, Or.inr (DoubleBooleanAlgebra.sup_self_idem x)⟩).1) h
  have hle := DoubleBooleanAlgebra.dbaLE_antisymm_iff.mpr ⟨h1, h2⟩
  exact DoubleBooleanAlgebra.IsContextual.le_antisymm hle.1 hle.2

/-- Extending the restriction of an isomorphism `f` recovers `f`. -/
@[simp, grind =] theorem extendOfIsPure_pureSubalgebraMap
    {D M : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra M]
    [DoubleBooleanAlgebra.IsFullyContextual D] [DoubleBooleanAlgebra.IsFullyContextual M]
    (f : DoubleBooleanIso D M) :
    extendOfIsPure (pureSubalgebraMap f) = f :=
  extendOfIsPure_unique (pureSubalgebraMap_extendOfIsPure (pureSubalgebraMap f))

/-- Equivalence between `DoubleBooleanIso D M` and
`DoubleBooleanIso (PureSubalgebra D) (PureSubalgebra M)` for fully contextual double Boolean
algebras. -/
noncomputable def pureSubalgebra_iso_iff {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual D]
    [DoubleBooleanAlgebra.IsFullyContextual M] :
    DoubleBooleanIso D M ≃
      DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
        (DoubleBooleanAlgebra.PureSubalgebra M) where
  toFun := pureSubalgebraMap
  invFun := extendOfIsPure
  left_inv := extendOfIsPure_pureSubalgebraMap
  right_inv := pureSubalgebraMap_extendOfIsPure

/-- Two fully contextual double Boolean algebras are isomorphic iff their pure subalgebras are
isomorphic, and every pure-subalgebra isomorphism extends uniquely. -/
theorem nonempty_iso_iff_pureSubalgebra {D M : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanAlgebra M] [DoubleBooleanAlgebra.IsFullyContextual D]
    [DoubleBooleanAlgebra.IsFullyContextual M] :
    (Nonempty (DoubleBooleanIso D M) ↔
      Nonempty (DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
        (DoubleBooleanAlgebra.PureSubalgebra M))) ∧
      ∀ h : DoubleBooleanIso (DoubleBooleanAlgebra.PureSubalgebra D)
          (DoubleBooleanAlgebra.PureSubalgebra M),
        ∃! f : DoubleBooleanIso D M, pureSubalgebraMap f = h :=
  ⟨⟨fun ⟨f⟩ ↦ ⟨pureSubalgebraMap f⟩, fun ⟨h⟩ ↦ ⟨extendOfIsPure h⟩⟩,
   fun h ↦ ⟨extendOfIsPure h, pureSubalgebraMap_extendOfIsPure h,
     fun _ hf ↦ extendOfIsPure_unique (hf.trans (pureSubalgebraMap_extendOfIsPure h).symm)⟩⟩

end IsoExtension

end Papers.arxiv_2103_11387
