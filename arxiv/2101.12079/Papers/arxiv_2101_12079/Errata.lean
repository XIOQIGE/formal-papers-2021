module

/- Source paper attribution (adapted work):
Title: Sheffer operation in relational systems
Authors: Ivan Chajda, Helmut Länger
Source: arXiv:2101.12079 (v1), https://arxiv.org/abs/2101.12079
Copyright: Copyright (c) 2021 Ivan Chajda, Helmut Länger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2101_12079.KleeneSystems

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.FinCases

/-!
# Counterexamples, Negated Literal Claims, and Partial Positive Results

This module formalizes compiling counterexamples, explicit negated statements for the un-repaired
compiled-source claims, and sharp partial positive results for the three discrepancies recorded in
`README.md#formalization-notes` (`arXiv:2101.12079v1`):

1. **Parenthesization of `` (Section 4, line 338)**:
   - On the two-element Boolean algebra `Bool` with `x | y := (!x) || (!y)` (`boolNandOp`),
     the induced relation is `≤` (transitive), yet the literal left-associated reading
     `(x | w) | w = w` (with `w = ((x | y) | (x | y)) | z`) fails at `(false, false, false)`
     (`boolNand_fails_left_assoc_equ8`), refuting the literal equivalence
     (`literal_equ8_iff_transitive_false`), whereas the intended right-associated identity
     `x | (w | w) = w` holds (`boolNand_satisfies_right_assoc_equ8`).
2. **Omitted reflexivity in Section 5 twist-product theorem (`Theorem \ref{th5}`, lines 513–519)**:
   - On the directed non-reflexive relational system `(Fin 3, ≠)`, the twist-product relation
     `twistRel (≠)` is not reflexive at `(0, 0)` and `x ↦ (x, 0)` is neither a strong homomorphism
     nor a `RelEmbedding` (`fin3_ne_twistRel_not_reflexive`, `fin3_ne_twistAnchor_not_strongHom`,
     `fin3_ne_twistAnchor_not_relEmbedding`), refuting the literal theorem (`literal_th5_false`).
   - On the directed transitive non-reflexive relational system `(ℤ, <)`, `twistRel (<)` is not
     reflexive at `(0, 0)` and `x ↦ (x, 0)` is neither a strong homomorphism nor a `RelEmbedding`
     (`int_lt_twistRel_not_reflexive`, `int_lt_twistAnchor_not_strongHom`,
     `int_lt_twistAnchor_not_relEmbedding`).
   - Sharp positive residual without reflexivity
     (`twistProduct_directed_and_involution_of_directed`):
     directedness of `(A, R)` alone still guarantees that `(A × A, twistRel R)` is directed and
     `twistInv` is an involution on `(A × A, twistRel R)`.
3. **Omitted reflexivity in Section 5 Kleene embedding theorem (lines 602–608)**:
   - On the directed transitive non-reflexive relational system `(ℤ, <)`, `(0, 0) ∈ P_0(ℤ)` yet
     `paTwistRel (<) 0` fails reflexivity at `(0, 0)` and `x ↦ (x, 0)` is neither a strong
     homomorphism nor a `RelEmbedding` (`int_lt_paTwistRel_not_reflexive`,
     `int_lt_paAnchor_not_strongHom`, `int_lt_paAnchor_not_relEmbedding`), refuting the literal
     Kleene embedding theorem (`literal_kleene_embedding_false`).
   - Sharp positive residual without reflexivity
     (`paKleene_directed_involution_kleene_of_directed_trans`):
     directedness and transitivity of `(A, R)` alone suffice for `(P_a(A), T)` to be directed
     and for `*` to be an antitone Kleene involution on `(P_a(A), T)`.

## Main declarations

- `boolNandOp`, `boolNand_isAssigned_le`, `boolNand_fails_left_assoc_equ8`,
  `boolNand_satisfies_right_assoc_equ8`, `literal_equ8_iff_transitive_false`: Boolean algebra
  counterexample to left-associated ``, refutation of the literal equivalence, and
  verification of the right-associated form.
- `fin3_ne_isRelDirected`, `fin3_ne_twistRel_not_reflexive`, `fin3_ne_twistAnchor_not_strongHom`,
  `fin3_ne_twistAnchor_not_relEmbedding`, `literal_th5_false`: counterexamples and `RelEmbedding`
  refutation of non-reflexive `Theorem \ref{th5}`.
- `int_lt_isRelDirected`, `int_lt_twistRel_not_reflexive`, `int_lt_twistAnchor_not_strongHom`,
  `int_lt_twistAnchor_not_relEmbedding`, `int_lt_paTwistRel_not_reflexive`,
  `int_lt_paAnchor_not_strongHom`, `int_lt_paAnchor_not_relEmbedding`,
  `literal_kleene_embedding_false`: counterexamples and `RelEmbedding` refutations on `(ℤ, <)` for
  `Theorem \ref{th5}` and the Section 5 Kleene embedding theorem without reflexivity.
- `twistProduct_directed_and_involution_of_directed`,
  `paKleene_directed_involution_kleene_of_directed_trans`: sharp partial positive theorems without
  reflexivity.

## Source correspondence

Anchored to `main.tex` (`arXiv:2101.12079v1`):

- Section 4, Equation `` (line 338 vs lines 348–349, 355): `boolNandOp`,
  `boolNand_isAssigned_le`, `boolNand_fails_left_assoc_equ8`, `boolNand_satisfies_right_assoc_equ8`,
  `literal_equ8_iff_transitive_false`.
- Section 5, Theorem `` (lines 513–519): `fin3_ne_twistRel_not_reflexive`,
  `fin3_ne_twistAnchor_not_strongHom`, `fin3_ne_twistAnchor_not_relEmbedding`, `literal_th5_false`,
  `int_lt_twistRel_not_reflexive`, `int_lt_twistAnchor_not_strongHom`,
  `int_lt_twistAnchor_not_relEmbedding`, `twistProduct_directed_and_involution_of_directed`.
- Section 5, Kleene embedding Theorem (lines 602–608): `int_lt_paTwistRel_not_reflexive`,
  `int_lt_paAnchor_not_strongHom`, `int_lt_paAnchor_not_relEmbedding`,
  `literal_kleene_embedding_false`, `paKleene_directed_involution_kleene_of_directed_trans`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical discussion.
-/

@[expose] public section

namespace Papers.arxiv_2101_12079

section Equ8Counterexample

/-- Sheffer NAND operation $x \mid y := x^c \vee y^c$ on `Bool`. -/
def boolNandOp (x y : Bool) : Bool :=
  (!x) || (!y)

/-- `boolNandOp` is assigned to the canonical `DirectedRelSystemWithInv Bool` (`≤`, `!`). -/
theorem boolNand_isAssigned_le :
    IsAssignedShefferOp (DirectedRelSystemWithInv.ofInvolutionLattice Bool) boolNandOp := by
  intro x y
  have hrel : ∀ u v : Bool,
      (DirectedRelSystemWithInv.ofInvolutionLattice Bool).rel u v ↔ u ≤ v :=
    fun _ _ ↦ Iff.rfl
  have hinv : ∀ u : Bool,
      (DirectedRelSystemWithInv.ofInvolutionLattice Bool).inv u = !u :=
    fun _ ↦ rfl
  simp only [mem_upperCone_iff, hrel, hinv]
  cases x <;> cases y <;> simp [boolNandOp]

/-- Counterexample to the literal left-associated reading of the transitivity identity:
on the two-element Boolean algebra `Bool` (whose relation `≤` is transitive),
`let w := ((x | y) | (x | y)) | z` fails `(x | w) | w = w` at `(false, false, false)`. -/
theorem boolNand_fails_left_assoc_equ8 :
    ∃ x y z : Bool,
      let w := boolNandOp (boolNandOp (boolNandOp x y) (boolNandOp x y)) z
      boolNandOp (boolNandOp x w) w ≠ w := by
  refine ⟨false, false, false, ?_⟩
  decide

/-- On `Bool`, the right-associated form `x | (w | w) = w` holds identically, matching
`transitive_iff_sheffer_eq` and `≤` transitivity. -/
theorem boolNand_satisfies_right_assoc_equ8 :
    ∀ x y z : Bool,
      let w := boolNandOp (boolNandOp (boolNandOp x y) (boolNandOp x y)) z
      boolNandOp x (boolNandOp w w) = w := by
  intro x y z
  cases x <;> cases y <;> cases z <;> rfl

/-- Refutation of the literal left-associated transitivity equivalence (``):
`(Bool, ≤, !)` with `boolNandOp` has a transitive relation yet fails `(x | w) | w = w`. -/
theorem literal_equ8_iff_transitive_false :
    ¬ ∀ (A : Type) (S : DirectedRelSystemWithInv A) (op : A → A → A),
      IsAssignedShefferOp S op →
        ((∀ ⦃x y z : A⦄, S.rel x y → S.rel y z → S.rel x z) ↔
          ∀ x y z : A,
            let w := op (op (op x y) (op x y)) z
            op (op x w) w = w) := by
  intro h
  have hiff := h Bool (DirectedRelSystemWithInv.ofInvolutionLattice Bool) boolNandOp
    boolNand_isAssigned_le
  have htrans : ∀ ⦃x y z : Bool⦄,
      (DirectedRelSystemWithInv.ofInvolutionLattice Bool).rel x y →
      (DirectedRelSystemWithInv.ofInvolutionLattice Bool).rel y z →
      (DirectedRelSystemWithInv.ofInvolutionLattice Bool).rel x z :=
    fun _ _ _ h1 h2 ↦ le_trans h1 h2
  obtain ⟨x, y, z, hne⟩ := boolNand_fails_left_assoc_equ8
  exact hne (hiff.mp htrans x y z)

end Equ8Counterexample

section NonReflexiveCounterexamples

/-- `(Fin 3, ≠)` is a directed relational system (yet non-reflexive). -/
theorem fin3_ne_isRelDirected : IsRelDirected (fun x y : Fin 3 ↦ x ≠ y) := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp only [Set.Nonempty, mem_upperCone_iff]
    fin_cases x <;> fin_cases y
    exacts [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩,
            ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
            ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]
  · simp only [Set.Nonempty, mem_lowerCone_iff]
    fin_cases x <;> fin_cases y
    exacts [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩,
            ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩,
            ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩]

/-- Counterexample showing reflexivity is essential for the twist-product: on the directed
non-reflexive system `(Fin 3, ≠)`, `twistRel (≠)` fails reflexivity at `(0, 0)`. -/
theorem fin3_ne_twistRel_not_reflexive :
    ¬ ∀ p : Fin 3 × Fin 3, twistRel (fun x y : Fin 3 ↦ x ≠ y) p p := by
  intro h
  exact (h (0, 0)).1 rfl

/-- Counterexample showing `R a a` is essential for the anchor embedding: on the directed system
`(Fin 3, ≠)`, `x ↦ (x, 0)` is not a strong homomorphism into `(Fin 3 × Fin 3, twistRel (≠))`
because `0 ≠ 1` yet `¬ twistRel (≠) (0, 0) (1, 0)`. -/
theorem fin3_ne_twistAnchor_not_strongHom :
    ¬ IsStrongRelHom (fun x y : Fin 3 ↦ x ≠ y) (twistRel (fun x y : Fin 3 ↦ x ≠ y))
      (fun x ↦ (x, (0 : Fin 3))) := by
  intro h
  have hrel : twistRel (fun x y : Fin 3 ↦ x ≠ y) (0, (0 : Fin 3)) (1, (0 : Fin 3)) :=
    (h 0 1).mp (by decide)
  exact hrel.2 rfl

/-- `RelEmbedding` refutation for `(Fin 3, ≠)`: no `RelEmbedding` into `twistRel (≠)` agrees with
the anchor map `x ↦ (x, 0)`. -/
theorem fin3_ne_twistAnchor_not_relEmbedding :
    ¬ ∃ e : (fun x y : Fin 3 ↦ x ≠ y) ↪r twistRel (fun x y : Fin 3 ↦ x ≠ y),
      ∀ x, e x = (x, (0 : Fin 3)) := by
  rintro ⟨e, he⟩
  refine fin3_ne_twistAnchor_not_strongHom fun x y ↦ ?_
  dsimp only
  rw [← he x, ← he y]
  exact e.map_rel_iff.symm

/-- `(ℤ, <)` is directed and transitive (yet non-reflexive). -/
theorem int_lt_isRelDirected : IsRelDirected (fun x y : ℤ ↦ x < y) :=
  ⟨fun x y ↦ ⟨max x y + 1, by omega, by omega⟩,
   fun x y ↦ ⟨min x y - 1, by omega, by omega⟩⟩

/-- `(ℤ, <)` is transitive. -/
theorem int_lt_transitive : ∀ ⦃x y z : ℤ⦄, x < y → y < z → x < z :=
  fun _ _ _ h1 h2 ↦ lt_trans h1 h2

/-- Counterexample showing reflexivity is essential for the twist-product on `(ℤ, <)`:
`twistRel (<)` is not reflexive. -/
theorem int_lt_twistRel_not_reflexive :
    ¬ ∀ p : ℤ × ℤ, twistRel (fun x y : ℤ ↦ x < y) p p := by
  intro h
  exact lt_irrefl (0 : ℤ) (h (0, 0)).1

/-- Counterexample showing `R a a` is essential for the twist-product embedding on `(ℤ, <)`:
`x ↦ (x, 0)` is not a strong homomorphism because `0 < 1` yet `¬ twistRel (<) (0, 0) (1, 0)`. -/
theorem int_lt_twistAnchor_not_strongHom :
    ¬ IsStrongRelHom (fun x y : ℤ ↦ x < y) (twistRel (fun x y : ℤ ↦ x < y))
      (fun x ↦ (x, (0 : ℤ))) := by
  intro h
  have hrel : twistRel (fun x y : ℤ ↦ x < y) (0, (0 : ℤ)) (1, (0 : ℤ)) :=
    (h 0 1).mp (by omega)
  exact lt_irrefl (0 : ℤ) hrel.2

/-- `RelEmbedding` refutation for `(ℤ, <)`: no `RelEmbedding` into `twistRel (<)` agrees with
the anchor map `x ↦ (x, 0)`. -/
theorem int_lt_twistAnchor_not_relEmbedding :
    ¬ ∃ e : (fun x y : ℤ ↦ x < y) ↪r twistRel (fun x y : ℤ ↦ x < y),
      ∀ x, e x = (x, (0 : ℤ)) := by
  rintro ⟨e, he⟩
  refine int_lt_twistAnchor_not_strongHom fun x y ↦ ?_
  dsimp only
  rw [← he x, ← he y]
  exact e.map_rel_iff.symm

/-- Counterexample showing reflexivity is essential for the Kleene subsystem `(P_a(A), T)`:
on the directed transitive system `(ℤ, <)`, `(0, 0) ∈ P_0(ℤ)` yet `paTwistRel (<) 0` is not
reflexive at `(0, 0)`. -/
theorem int_lt_paTwistRel_not_reflexive :
    ¬ ∀ p : paSubset (fun x y : ℤ ↦ x < y) (0 : ℤ),
      paTwistRel (fun x y : ℤ ↦ x < y) (0 : ℤ) p p := by
  intro h
  have h00 : ((0 : ℤ), (0 : ℤ)) ∈ paSubset (fun x y : ℤ ↦ x < y) (0 : ℤ) :=
    mk_anchor_mem_paSubset 0 0
  exact lt_irrefl (0 : ℤ) (h ⟨((0 : ℤ), (0 : ℤ)), h00⟩).1

/-- Counterexample showing `R a a` is essential for the Kleene anchor embedding: on `(ℤ, <)`,
the map `x ↦ (x, 0)` lands in `P_0(ℤ)` yet fails to be a strong homomorphism at `0 < 1`. -/
theorem int_lt_paAnchor_not_strongHom :
    ¬ IsStrongRelHom (fun x y : ℤ ↦ x < y) (paTwistRel (fun x y : ℤ ↦ x < y) (0 : ℤ))
      (fun x ↦ ⟨(x, (0 : ℤ)), mk_anchor_mem_paSubset x 0⟩) := by
  intro h
  have hrel : paTwistRel (fun x y : ℤ ↦ x < y) (0 : ℤ)
      ⟨(0, 0), mk_anchor_mem_paSubset 0 0⟩
      ⟨(1, 0), mk_anchor_mem_paSubset 1 0⟩ := (h 0 1).mp (by omega)
  exact lt_irrefl (0 : ℤ) hrel.2

/-- `RelEmbedding` refutation for `(ℤ, <)` into `P_0(ℤ)`: no `RelEmbedding` into
`paTwistRel (<) 0` agrees with `x ↦ (x, 0)`. -/
theorem int_lt_paAnchor_not_relEmbedding :
    ¬ ∃ e : (fun x y : ℤ ↦ x < y) ↪r paTwistRel (fun x y : ℤ ↦ x < y) (0 : ℤ),
      ∀ x, e x = ⟨(x, (0 : ℤ)), mk_anchor_mem_paSubset x 0⟩ := by
  rintro ⟨e, he⟩
  refine int_lt_paAnchor_not_strongHom fun x y ↦ ?_
  dsimp only
  rw [← he x, ← he y]
  exact e.map_rel_iff.symm

/-- Refutation of the literal un-repaired `Theorem \ref{th5}` without reflexivity, witnessed by
the directed non-reflexive system `(Fin 3, ≠)`. -/
theorem literal_th5_false :
    ¬ ∀ (A : Type) (_ : Nonempty A) (R : A → A → Prop),
      IsRelDirected R →
        (∀ x : A × A, twistRel R x x) ∧ ∀ a : A, ∃ e : R ↪r twistRel R, ∀ x, e x = (x, a) := by
  intro h
  exact fin3_ne_twistRel_not_reflexive
    (h (Fin 3) ⟨0⟩ (fun x y : Fin 3 ↦ x ≠ y) fin3_ne_isRelDirected).1

/-- Refutation of the literal un-repaired Section 5 Kleene embedding theorem without reflexivity,
witnessed by the directed transitive non-reflexive system `(ℤ, <)` anchored at `0`. -/
theorem literal_kleene_embedding_false :
    ¬ ∀ (A : Type) (_ : Nonempty A) (R : A → A → Prop) (a : A),
      IsRelDirected R →
        (∀ ⦃x y z : A⦄, R x y → R y z → R x z) →
        (∀ x : paSubset R a, paTwistRel R a x x) ∧
          ∃ e : R ↪r paTwistRel R a, ∀ x, e x = ⟨(x, a), mk_anchor_mem_paSubset x a⟩ := by
  intro h
  exact int_lt_paAnchor_not_relEmbedding
    (h ℤ ⟨0⟩ (fun x y : ℤ ↦ x < y) 0 int_lt_isRelDirected int_lt_transitive).2

end NonReflexiveCounterexamples

section SharpPartialPositive

/-- Partial positive version of the twist-product construction without reflexivity: directedness
of `(A, R)` alone guarantees that `(A × A, twistRel R)` is directed and `twistInv` is an
involution on it. -/
theorem twistProduct_directed_and_involution_of_directed {A : Type*} (R : A → A → Prop)
    (hdir : IsRelDirected R) :
    IsRelDirected (twistRel R) ∧ IsRelInvolution (twistRel R) (twistInv (A := A)) := by
  refine ⟨⟨fun p q ↦ ?_, fun p q ↦ ?_⟩, ⟨fun p q hpq ↦ ⟨hpq.2, hpq.1⟩, twistInv_twistInv⟩⟩
  · rw [twistRel_upperCone]
    exact (hdir.1 p.1 q.1).prod (hdir.2 p.2 q.2)
  · rw [twistRel_lowerCone]
    exact (hdir.2 p.1 q.1).prod (hdir.1 p.2 q.2)

/-- Partial positive version of the Kleene twist-product construction without reflexivity:
if `(A, R)` is directed and transitive and `a : A`, then `(P_a(A), T)` is directed (and
nonempty) and `paTwistInv` is a Kleene involution on `(P_a(A), T)`. -/
theorem paKleene_directed_involution_kleene_of_directed_trans {A : Type*} (R : A → A → Prop)
    (a : A) (hdir : IsRelDirected R) (htrans : ∀ ⦃x y z : A⦄, R x y → R y z → R x z) :
    Nonempty (paSubset R a) ∧
      IsRelDirected (paTwistRel R a) ∧
      IsKleeneRelSystem (paTwistRel R a) (paTwistInv (R := R) (a := a)) := by
  refine ⟨⟨⟨(a, a), mk_anchor_mem_paSubset a a⟩⟩, ⟨fun p q ↦ ?_, fun p q ↦ ?_⟩,
    ⟨⟨fun p q hpq ↦ ⟨hpq.2, hpq.1⟩, fun p ↦ Subtype.ext rfl⟩,
      fun ⟨⟨b, c⟩, hbc⟩ ⟨⟨d, e⟩, hde⟩ ⟨⟨z₁, z₂⟩, hz⟩ hzl ⟨⟨v₁, v₂⟩, hv⟩ hvu ↦ ?_⟩⟩
  · obtain ⟨w₁, hw₁b, hw₁d⟩ := hdir.1 p.1.1 q.1.1
    obtain ⟨u, hwu, hau⟩ := hdir.1 w₁ a
    obtain ⟨w₂, hw₂c, hw₂e⟩ := hdir.2 p.1.2 q.1.2
    obtain ⟨v, hvw, hva⟩ := hdir.2 w₂ a
    have hmem : (u, v) ∈ paSubset R a := by
      rw [mem_paSubset_iff]
      exact ⟨fun z hz ↦ htrans hz.2 hva, fun y hy ↦ htrans hau hy.1⟩
    exact ⟨⟨(u, v), hmem⟩, ⟨htrans hw₁b hwu, htrans hvw hw₂c⟩,
      ⟨htrans hw₁d hwu, htrans hvw hw₂e⟩⟩
  · obtain ⟨w₁, hw₁b, hw₁d⟩ := hdir.2 p.1.1 q.1.1
    obtain ⟨u, huw, hua⟩ := hdir.2 w₁ a
    obtain ⟨w₂, hw₂c, hw₂e⟩ := hdir.1 p.1.2 q.1.2
    obtain ⟨v, hwv, hav⟩ := hdir.1 w₂ a
    have hmem : (u, v) ∈ paSubset R a := by
      rw [mem_paSubset_iff]
      exact ⟨fun z hz ↦ htrans hz.1 hua, fun y hy ↦ htrans hav hy.2⟩
    exact ⟨⟨(u, v), hmem⟩, ⟨htrans huw hw₁b, htrans hw₂c hwv⟩,
      ⟨htrans huw hw₁d, htrans hw₂e hwv⟩⟩
  · rw [mem_paSubset_iff] at hbc hde hz hv
    simp only [mem_lowerCone_iff, mem_upperCone_iff, paTwistRel_iff, twistRel_iff,
      paTwistInv_coe, twistInv_mk] at hzl hvu ⊢
    have h1 : z₁ ∈ lowerCone R b c := ⟨hzl.1.1, hzl.2.1⟩
    have h2 : z₂ ∈ upperCone R b c := ⟨hzl.2.2, hzl.1.2⟩
    have h3 : v₁ ∈ upperCone R d e := ⟨hvu.1.1, hvu.2.1⟩
    have h4 : v₂ ∈ lowerCone R d e := ⟨hvu.2.2, hvu.1.2⟩
    exact ⟨htrans (hbc.1 z₁ h1) (hde.2 v₁ h3), htrans (hde.1 v₂ h4) (hbc.2 z₂ h2)⟩

end SharpPartialPositive

end Papers.arxiv_2101_12079
