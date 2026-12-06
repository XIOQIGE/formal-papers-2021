module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "Conditions
   forcing the existence of relative complements in lattices and posets", arXiv:2107.05367 (v1),
   https://arxiv.org/abs/2107.05367. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.RelativeComplement.Basic
public import PaperLib.Order.Lattice.RelativeComplement.Forcing

/-!
# Relative Complements in Lattices

This module formalizes the lattice-theoretic results (Sections 1 and 2) of Ivan Chajda and
Helmut Länger, *"Conditions forcing the existence of relative complements in lattices and posets"*
(`arXiv:2107.05367v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2107_05367.lemma1_unique_complement`: uniqueness of complements `y` and `z` of
  `x` in a bounded lattice when `(x, y, z)` and `(x, z, y)` are distributive triples.
- `Papers.arxiv_2107_05367.modular_lattice_relCompl`: in a bounded modular lattice, `(a ⊔ y) ⊓ b`
  equals `a ⊔ (y ⊓ b)` and is a relative complement of `x ∈ [a, b]` whenever `y` is a complement
  of `x`.
- `Papers.arxiv_2107_05367.complemented_modular_lattice_relatively_complemented`: every bounded
  complemented modular lattice is relatively complemented.
- `Papers.arxiv_2107_05367.th1_relCompl_iff`: characterization of when both `e = (a ⊔ y) ⊓ b` and
  `f = a ⊔ (y ⊓ b)` are relative complements of `x ∈ [a, b]` in an arbitrary lattice.
- `Papers.arxiv_2107_05367.th4_relCompl_iff_modular_triples`: characterization of when both
  `e` and `f` are relative complements of `x ∈ [a, b]` via modularity of `(a, y, x)` and
  `(x, y, b)` when `y` is a complement of `x`.
- `Papers.arxiv_2107_05367.th3_relCompl_iff_of_modular_triple`: collapse `e = f` and relative
  complement characterization via modularity of `(a, y ⊓ b, x)` and `(x, a ⊔ y, b)` when
  `(a, y, b)` is modular and `y` is a complement of `x`.
- `Papers.arxiv_2107_05367.remark_modular_triples_of_three`: modularity of `(a, y ⊓ b, x)` and
  `(x, a ⊔ y, b)` from modularity of `(a, y, b)`, `(a, y, x)`, and `(x, y, b)`.
- `Papers.arxiv_2107_05367.remark_modular_lattice_modular_triples`: automatic modularity of
  `(a, y ⊓ b, x)` and `(x, a ⊔ y, b)` in any modular lattice.

## Source correspondence (`main.tex`, `arXiv:2107.05367v1`)

- Section 1 (``): `lemma1_unique_complement`.
- Section 1 (bounded modular lattices): `modular_lattice_relCompl`,
  `complemented_modular_lattice_relatively_complemented`.
- Section 2 (``): `th1_relCompl_iff`.
- Section 2 (``): `th4_relCompl_iff_modular_triples`.
- Section 2 (``): `th3_relCompl_iff_of_modular_triple`.
- Section 2 (Remark following ``): `remark_modular_triples_of_three`,
  `remark_modular_lattice_modular_triples`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_05367

open PaperLib
open PaperLib.Order

/-- In a bounded lattice `L`, if `y` and `z` are complements of `x` such that `(x, y, z)` and
`(x, z, y)` are lattice distributive triples, then `y = z`. -/
theorem lemma1_unique_complement {L : Type*} [Lattice L] [BoundedOrder L] {x y z : L}
    (hy : IsCompl x y) (hz : IsCompl x z)
    (hxyz : IsLatticeDistribTriple x y z) (hxzy : IsLatticeDistribTriple x z y) :
    y = z :=
  eq_of_isCompl_of_isLatticeDistribTriple hy hz hxyz hxzy

/-- In a bounded modular lattice `L`, if `a ≤ b`, `x ∈ [a, b]`, and `y` is a complement of `x`,
then `(a ⊔ y) ⊓ b = a ⊔ (y ⊓ b)` and this element is a relative complement of `x` in
`[a, b]`. -/
theorem modular_lattice_relCompl {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L]
    {a b x y : L} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hxy : IsCompl x y) :
    (a ⊔ y) ⊓ b = a ⊔ (y ⊓ b) ∧ (a ⊔ y) ⊓ b ∈ relComplSet a b x := by
  refine ⟨sup_inf_assoc_of_le y hab, ?_⟩
  have hmod1 : IsLatticeModularTriple a y x := ⟨hx.1, sup_inf_assoc_of_le y hx.1⟩
  have hmod2 : IsLatticeModularTriple x y b := ⟨hx.2, sup_inf_assoc_of_le y hx.2⟩
  exact (sup_inf_and_inf_sup_mem_relComplSet_iff_of_isCompl hx.1 hx.2 hxy).mpr ⟨hmod1, hmod2⟩ |>.1

/-- Every bounded complemented modular lattice is relatively complemented. -/
theorem complemented_modular_lattice_relatively_complemented {L : Type*} [Lattice L]
    [BoundedOrder L] [IsModularLattice L] [ComplementedLattice L] :
    Order.IsRelativelyComplemented L := by
  rw [Order.isRelativelyComplemented_iff]
  intro a b hab x hx
  obtain ⟨y, hxy⟩ := exists_isCompl x
  exact ⟨(a ⊔ y) ⊓ b, (modular_lattice_relCompl hab hx hxy).2⟩

/-- In a lattice `L`, for `a ≤ b`, `x ∈ [a, b]`, and `y : L`, the elements `e = (a ⊔ y) ⊓ b` and
`f = a ⊔ (y ⊓ b)` satisfy `f ≤ e`, and both `e` and `f` are relative complements of `x` in
`[a, b]` iff `(a ⊔ y) ⊓ x = a` and `x ⊔ (y ⊓ b) = b`. -/
theorem th1_relCompl_iff {L : Type*} [Lattice L] {a b x y : L}
    (hab : a ≤ b) (hx : x ∈ Set.Icc a b) :
    let e := (a ⊔ y) ⊓ b
    let f := a ⊔ (y ⊓ b)
    f ≤ e ∧ ((e ∈ relComplSet a b x ∧ f ∈ relComplSet a b x) ↔
      ((a ⊔ y) ⊓ x = a ∧ x ⊔ (y ⊓ b) = b)) :=
  ⟨sup_le (le_inf le_sup_left hab) (inf_le_inf_right b le_sup_right),
    sup_inf_and_inf_sup_mem_relComplSet_iff hx.1 hx.2⟩

/-- In a bounded lattice `L`, if `a ≤ b`, `x ∈ [a, b]`, and `y` is a complement of `x`, then
`f = a ⊔ (y ⊓ b)` and `e = (a ⊔ y) ⊓ b` satisfy `f ≤ e`, and both `e` and `f` are relative
complements of `x` in `[a, b]` iff `(a, y, x)` and `(x, y, b)` are lattice modular triples. -/
theorem th4_relCompl_iff_modular_triples {L : Type*} [Lattice L] [BoundedOrder L]
    {a b x y : L} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hxy : IsCompl x y) :
    let e := (a ⊔ y) ⊓ b
    let f := a ⊔ (y ⊓ b)
    f ≤ e ∧ ((e ∈ relComplSet a b x ∧ f ∈ relComplSet a b x) ↔
      (IsLatticeModularTriple a y x ∧ IsLatticeModularTriple x y b)) :=
  ⟨(th1_relCompl_iff hab hx (y := y)).1,
    sup_inf_and_inf_sup_mem_relComplSet_iff_of_isCompl hx.1 hx.2 hxy⟩

/-- In a bounded lattice `L`, if `a ≤ b`, `x ∈ [a, b]`, `y` is a complement of `x`, and
`(a, y, b)` is a lattice modular triple, then `(a ⊔ y) ⊓ b = a ⊔ (y ⊓ b)` and this element is a
relative complement of `x` in `[a, b]` iff `(a, y ⊓ b, x)` and `(x, a ⊔ y, b)` are lattice modular
triples. -/
theorem th3_relCompl_iff_of_modular_triple {L : Type*} [Lattice L] [BoundedOrder L]
    {a b x y : L} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hxy : IsCompl x y)
    (hmod : IsLatticeModularTriple a y b) :
    (a ⊔ y) ⊓ b = a ⊔ (y ⊓ b) ∧
      ((a ⊔ y) ⊓ b ∈ relComplSet a b x ↔
        (IsLatticeModularTriple a (y ⊓ b) x ∧ IsLatticeModularTriple x (a ⊔ y) b)) := by
  have hle : a ⊔ (y ⊓ b) ≤ (a ⊔ y) ⊓ b := (th1_relCompl_iff hab hx (y := y)).1
  have heq : (a ⊔ y) ⊓ b = a ⊔ (y ⊓ b) := le_antisymm hmod.2.le hle
  exact ⟨heq, sup_inf_mem_relComplSet_iff_of_isCompl_of_isLatticeModularTriple hx.1 hx.2 hxy hmod⟩

/-- In a lattice `L`, if `a ≤ x ≤ b` and `(a, y, b)`, `(a, y, x)`, and `(x, y, b)` are lattice
modular triples, then `(a, y ⊓ b, x)` and `(x, a ⊔ y, b)` are also lattice modular triples. -/
theorem remark_modular_triples_of_three {L : Type*} [Lattice L] {a b x y : L}
    (hax : a ≤ x) (hxb : x ≤ b) (h1 : IsLatticeModularTriple a y b)
    (h2 : IsLatticeModularTriple a y x) (h3 : IsLatticeModularTriple x y b) :
    IsLatticeModularTriple a (y ⊓ b) x ∧ IsLatticeModularTriple x (a ⊔ y) b :=
  ⟨(isLatticeModularTriple_inf_right_iff hax hxb h1).mpr h2,
    (isLatticeModularTriple_sup_left_iff hax hxb h1).mpr h3⟩

/-- In a modular lattice `L`, if `a ≤ x ≤ b`, then for every `y : L`, both `(a, y ⊓ b, x)` and
`(x, a ⊔ y, b)` are lattice modular triples. -/
theorem remark_modular_lattice_modular_triples {L : Type*} [Lattice L] [IsModularLattice L]
    {a b x y : L} (hax : a ≤ x) (hxb : x ≤ b) :
    IsLatticeModularTriple a (y ⊓ b) x ∧ IsLatticeModularTriple x (a ⊔ y) b :=
  remark_modular_triples_of_three hax hxb
    ⟨hax.trans hxb, sup_inf_assoc_of_le y (hax.trans hxb)⟩
    ⟨hax, sup_inf_assoc_of_le y hax⟩
    ⟨hxb, sup_inf_assoc_of_le y hxb⟩

end Papers.arxiv_2107_05367
