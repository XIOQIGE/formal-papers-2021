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
# Relative Complements in Posets

Formalization under standard Lean axioms of the poset results from Ivan Chajda and Helmut
Länger, *"Conditions forcing the existence of relative complements in lattices and posets"*
(`arXiv:2107.05367v1`), establishing order-convexity of relative complement sets, bounded
characterizations and uniqueness of poset complements via distributive triples, and cone-extremum
forcing criteria for relative complements in general and modular posets.

## Main declarations

- `Papers.arxiv_2107_05367.relComplSet_convex`: order-convexity of `Order.relComplSet a b x`.
- `Papers.arxiv_2107_05367.posetCompl_iff_bounded_compl`: equivalence of `Order.IsPosetCompl`
  and `IsCompl` in bounded posets.
- `Papers.arxiv_2107_05367.prop_distributive_poset_unique_complement`: uniqueness of complements
  in distributive posets.
- `Papers.arxiv_2107_05367.lemma_poset_unique_complement_of_distrib_triples`: uniqueness of
  complements `y` and `z` of `x` when `(x, y, z)` and `(x, z, y)` are distributive triples.
- `Papers.arxiv_2107_05367.prop1_poset_relCompl`: cone-extremum sufficient criterion for
  relative complements in posets.
- `Papers.arxiv_2107_05367.isGreatest_cone_iff`, `Papers.arxiv_2107_05367.isLeast_cone_iff`:
  cone-equality characterizations of the greatest lower and least upper cone extrema.
- `Papers.arxiv_2107_05367.th5_poset_relCompl_iff`: interval bounds `a ≤ f ≤ e ≤ b` and
  necessary-and-sufficient cone criterion for `e, f ∈ Order.relComplSet a b x`.
- `Papers.arxiv_2107_05367.th8_poset_relCompl_iff_modular_triples`: modular-triple equivalence
  for `e, f ∈ Order.relComplSet a b x` when `y` is a poset complement of `x`.
- `Papers.arxiv_2107_05367.th7_isLeast_of_isGreatest`: coincidence `e = f` of the two cone
  extrema when `(a, y, b)` is a modular triple.
- `Papers.arxiv_2107_05367.th7_poset_relCompl_iff_of_modular_triple`: cone criterion for
  `e ∈ Order.relComplSet a b x` when `(a, y, b)` is a modular triple.
- `Papers.arxiv_2107_05367.prop_modular_poset_relCompl`: relative complement forcing in modular
  posets when `y` is a poset complement of `x`.
- `Papers.arxiv_2107_05367.th9_poset_relCompl_iff_of_modular_triple_compl`,
  `Papers.arxiv_2107_05367.th9_poset_relCompl_iff_of_modular_triple_compl'`: cone-equality
  equivalences for `e ∈ Order.relComplSet a b x` when `(a, y, b)` is modular and `y` is a
  poset complement of `x`.

## Source correspondence (`main.tex`, `arXiv:2107.05367v1`)

- Section 1 (Introduction):
  - Order-convexity of `R(a, b, x)`: `relComplSet_convex`.
  - Complements in bounded posets: `posetCompl_iff_bounded_compl`.
- Section 3 (Relative complements in posets):
  - First Proposition (uniqueness in distributive posets):
    `prop_distributive_poset_unique_complement`.
  - First Lemma (uniqueness via distributive triples):
    `lemma_poset_unique_complement_of_distrib_triples`.
  - Proposition ``: `prop1_poset_relCompl`.
  - Cone-extremum remark following ``: `isGreatest_cone_iff`, `isLeast_cone_iff`.
  - Theorem ``: `th5_poset_relCompl_iff`.
  - Theorem ``: `th8_poset_relCompl_iff_modular_triples`.
  - Theorem `` and preceding `e = f` remark: `th7_isLeast_of_isGreatest`,
    `th7_poset_relCompl_iff_of_modular_triple`.
  - Second Proposition (modular posets): `prop_modular_poset_relCompl`.
  - Final Theorem of Section 3: `th9_poset_relCompl_iff_of_modular_triple_compl` (stated
    `L(a, b, x)` form) and `th9_poset_relCompl_iff_of_modular_triple_compl'` (`L(y, b, x)` form).

## Formalization notes

See `Papers/arxiv_2107_05367/README.md` (`## Formalization Notes`) for minor typographical notes
in Section 3 (`main.tex:458, 509, 611, 641, 644, 660`,
`arXiv:2107.05367v1`).
-/

@[expose] public section

namespace Papers.arxiv_2107_05367

open PaperLib
open PaperLib.Order

private lemma lowerBounds_upperBounds_singleton_union_lowerBounds_triple
    {P : Type*} [PartialOrder P] {a b x : P} (hab : a ≤ b) (hax : a ≤ x) :
    lowerBounds (upperBounds ({a} ∪ lowerBounds {a, b, x})) = lowerBounds {a} := by
  have hlow : lowerBounds ({a, b, x} : Set P) = lowerBounds {a} := by
    ext z
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨hza, _⟩ ↦ hza, fun hza ↦ ⟨hza, hza.trans hab, hza.trans hax⟩⟩
  rw [hlow, lowerBounds_singleton, upperBounds_union, upperBounds_singleton, upperBounds_Iic,
    Set.inter_self, lowerBounds_Ici]

private lemma lowerBounds_upperBounds_singleton_union_lowerBounds_compl_triple
    {P : Type*} [PartialOrder P] {a b x y : P} (hxb : x ≤ b) (hxy : IsPosetCompl x y) :
    lowerBounds (upperBounds ({a} ∪ lowerBounds {y, b, x})) = lowerBounds {a} := by
  have hlow : lowerBounds ({y, b, x} : Set P) = lowerBounds {y, x} := by
    ext z
    simp only [mem_lowerBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨hzy, _, hzx⟩ ↦ ⟨hzy, hzx⟩, fun ⟨hzy, hzx⟩ ↦ ⟨hzy, hzx.trans hxb, hzx⟩⟩
  rw [hlow, upperBounds_union, hxy.symm.2, Set.inter_univ, upperBounds_singleton, lowerBounds_Ici,
    lowerBounds_singleton]

private lemma lowerBounds_upperBounds_triple_union_singleton
    {P : Type*} [PartialOrder P] {a b x y : P} (hax : a ≤ x) (hxy : IsPosetCompl x y) :
    lowerBounds (upperBounds {x, a, y} ∪ {b}) = lowerBounds {b} := by
  have hup : upperBounds ({x, a, y} : Set P) = upperBounds {x, y} := by
    ext z
    simp only [mem_upperBounds, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq]
    exact ⟨fun ⟨hxz, _, hyz⟩ ↦ ⟨hxz, hyz⟩, fun ⟨hxz, hyz⟩ ↦ ⟨hxz, hax.trans hxz, hyz⟩⟩
  rw [hup, lowerBounds_union, hxy.1, Set.univ_inter]

private lemma upperBounds_eq_singleton_iff_lowerBounds_singleton_eq
    {P : Type*} [PartialOrder P] (T : Set P) (b : P) :
    upperBounds T = upperBounds {b} ↔ lowerBounds {b} = lowerBounds (upperBounds T) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, upperBounds_singleton, lowerBounds_Ici, lowerBounds_singleton]
  · have hup := congrArg upperBounds h
    rwa [lowerBounds_singleton, upperBounds_Iic, ← upperBounds_singleton,
      upperBounds_lowerBounds_upperBounds, eq_comm] at hup

/-- In any partial order `P`, the set `relComplSet a b x` of relative complements of `x` in
`[a, b]` is order-connected (convex). -/
theorem relComplSet_convex {P : Type*} [PartialOrder P] (a b x : P) :
    (relComplSet a b x).OrdConnected :=
  ordConnected_relComplSet a b x

/-- In a bounded partial order `P`, `a` and `b` are poset complements (`IsPosetCompl a b`) iff
they are complements (`IsCompl a b`). -/
theorem posetCompl_iff_bounded_compl {P : Type*} [PartialOrder P] [BoundedOrder P] {a b : P} :
    IsPosetCompl a b ↔ IsCompl a b :=
  isPosetCompl_iff_isCompl

/-- In a distributive poset `P`, any two poset complements `y` and `z` of `x` are equal. -/
theorem prop_distributive_poset_unique_complement {P : Type*} [PartialOrder P]
    [IsDistributivePoset P] {x y z : P} (hy : IsPosetCompl x y) (hz : IsPosetCompl x z) :
    y = z := by
  have hdist := (isDistributivePoset_iff_forall_isDistribTriple (P := P)).mp inferInstance
  exact eq_of_isPosetCompl_of_isDistribTriple hy hz (hdist x y z) (hdist x z y)

/-- In any partial order `P`, if `y` and `z` are poset complements of `x` such that `(x, y, z)`
and `(x, z, y)` are distributive triples, then `y = z`. -/
theorem lemma_poset_unique_complement_of_distrib_triples {P : Type*} [PartialOrder P]
    {x y z : P} (hy : IsPosetCompl x y) (hz : IsPosetCompl x z)
    (hxyz : IsDistribTriple x y z) (hxzy : IsDistribTriple x z y) :
    y = z :=
  eq_of_isPosetCompl_of_isDistribTriple hy hz hxyz hxzy

/-- Characterization of `e` being the greatest element of `lowerBounds (upperBounds {a, y} ∪ {b})`
as the cone equality `lowerBounds (upperBounds {a, y} ∪ {b}) = lowerBounds {e}`. -/
theorem isGreatest_cone_iff {P : Type*} [PartialOrder P] {a b y e : P} :
    IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e ↔
      lowerBounds (upperBounds {a, y} ∪ {b}) = lowerBounds {e} :=
  (isGreatest_lowerBounds_iff (upperBounds {a, y} ∪ {b}) e).trans eq_comm

/-- Characterization of `f` being the least element of `upperBounds ({a} ∪ lowerBounds {y, b})`
as the cone equality `upperBounds ({a} ∪ lowerBounds {y, b}) = upperBounds {f}`. -/
theorem isLeast_cone_iff {P : Type*} [PartialOrder P] {a b y f : P} :
    IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f ↔
      upperBounds ({a} ∪ lowerBounds {y, b}) = upperBounds {f} :=
  (isLeast_upperBounds_iff ({a} ∪ lowerBounds {y, b}) f).trans eq_comm

/-- Given `a ≤ b`, `x ∈ [a, b]`, `e = max lowerBounds (upperBounds {a, y} ∪ {b})`, and
`f = min upperBounds ({a} ∪ lowerBounds {y, b})`, one has `a ≤ f ≤ e ≤ b`, and `e, f` belong to
`relComplSet a b x` iff `lowerBounds (upperBounds {a, y} ∪ {x}) = lowerBounds {a}` and
`upperBounds ({x} ∪ lowerBounds {y, b}) = upperBounds {b}`. -/
theorem th5_poset_relCompl_iff {P : Type*} [PartialOrder P] {a b x y e f : P}
    (hab : a ≤ b) (hx : x ∈ Set.Icc a b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    (a ≤ f ∧ f ≤ e ∧ e ≤ b) ∧
      ((e ∈ relComplSet a b x ∧ f ∈ relComplSet a b x) ↔
        (lowerBounds (upperBounds {a, y} ∪ {x}) = lowerBounds {a} ∧
          upperBounds ({x} ∪ lowerBounds {y, b}) = upperBounds {b})) :=
  ⟨⟨hf.1 (Set.mem_union_left _ rfl), le_of_isLeast_of_isGreatest hab he hf,
    he.1 (Set.mem_union_right _ rfl)⟩,
    isGreatest_and_isLeast_mem_relComplSet_iff hx.1 hx.2 he hf⟩

/-- Sufficient cone-extremum condition forcing both `e = max lowerBounds (upperBounds {a, y} ∪ {b})`
and `f = min upperBounds ({a} ∪ lowerBounds {y, b})` into `relComplSet a b x`. -/
theorem prop1_poset_relCompl {P : Type*} [PartialOrder P] {a b x y e f : P}
    (hab : a ≤ b) (hx : x ∈ Set.Icc a b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f)
    (h1 : lowerBounds (upperBounds {a, y} ∪ {x}) = lowerBounds {a})
    (h2 : upperBounds ({x} ∪ lowerBounds {y, b}) = upperBounds {b}) :
    e ∈ relComplSet a b x ∧ f ∈ relComplSet a b x :=
  (th5_poset_relCompl_iff hab hx he hf).2.mpr ⟨h1, h2⟩

/-- When `y` is a poset complement of `x ∈ [a, b]` and the cone extrema `e` and `f` exist,
`a ≤ f ≤ e ≤ b` and `e, f ∈ relComplSet a b x` iff `(a, y, x)` and `(x, y, b)` are modular
triples. -/
theorem th8_poset_relCompl_iff_modular_triples {P : Type*} [PartialOrder P] {a b x y e f : P}
    (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hxy : IsPosetCompl x y)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e)
    (hf : IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) f) :
    (a ≤ f ∧ f ≤ e ∧ e ≤ b) ∧
      ((e ∈ relComplSet a b x ∧ f ∈ relComplSet a b x) ↔
        (IsModularTriple a y x ∧ IsModularTriple x y b)) :=
  ⟨⟨hf.1 (Set.mem_union_left _ rfl), le_of_isLeast_of_isGreatest hab he hf,
    he.1 (Set.mem_union_right _ rfl)⟩,
    isGreatest_and_isLeast_mem_relComplSet_iff_of_isPosetCompl hx.1 hx.2 hxy he hf⟩

/-- When `(a, y, b)` is a modular triple, any greatest element `e` of
`lowerBounds (upperBounds {a, y} ∪ {b})` is also the least element of
`upperBounds ({a} ∪ lowerBounds {y, b})` (so `e = f`). -/
theorem th7_isLeast_of_isGreatest {P : Type*} [PartialOrder P] {a b y e : P}
    (hmod : IsModularTriple a y b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    IsLeast (upperBounds ({a} ∪ lowerBounds {y, b})) e :=
  isLeast_of_isGreatest_of_isModularTriple hmod he

/-- When `(a, y, b)` is a modular triple and `e = max lowerBounds (upperBounds {a, y} ∪ {b})`,
`e ∈ relComplSet a b x` iff `lowerBounds (upperBounds ({a} ∪ lowerBounds {y, b}) ∪ {x}) =
lowerBounds {a}` and `upperBounds ({x} ∪ lowerBounds (upperBounds {a, y} ∪ {b})) = upperBounds {b}`.
-/
theorem th7_poset_relCompl_iff_of_modular_triple {P : Type*} [PartialOrder P] {a b x y e : P}
    (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hmod : IsModularTriple a y b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    e ∈ relComplSet a b x ↔
      (lowerBounds (upperBounds ({a} ∪ lowerBounds {y, b}) ∪ {x}) = lowerBounds {a} ∧
        upperBounds ({x} ∪ lowerBounds (upperBounds {a, y} ∪ {b})) = upperBounds {b}) := by
  have hmod' : IsModularTriple a y b := ⟨hab, hmod.2⟩
  have hlow_eq : lowerBounds (upperBounds ({a} ∪ lowerBounds {y, b}) ∪ {x}) =
      lowerBounds (upperBounds {a, y} ∪ {x}) := by
    rw [lowerBounds_union, ← hmod'.2, lowerBounds_union, Set.inter_assoc]
    have hbx : lowerBounds {b} ∩ lowerBounds {x} = lowerBounds {x} :=
      Set.inter_eq_right.mpr (fun z hzx w hw ↦ hw ▸ (hzx rfl).trans hx.2)
    rw [hbx, ← lowerBounds_union]
  have hup_eq : upperBounds ({x} ∪ lowerBounds (upperBounds {a, y} ∪ {b})) =
      upperBounds ({x} ∪ lowerBounds {y, b}) := by
    rw [upperBounds_union, ← hmod'.upperBounds_eq, upperBounds_union, ← Set.inter_assoc]
    have hxa : upperBounds {x} ∩ upperBounds {a} = upperBounds {x} :=
      Set.inter_eq_left.mpr (fun z hxz w hw ↦ hw ▸ hx.1.trans (hxz rfl))
    rw [hxa, ← upperBounds_union]
  rw [hlow_eq, hup_eq]
  exact isGreatest_mem_relComplSet_iff_of_isModularTriple hx.1 hx.2 hmod' he

/-- In a modular poset `P`, if `a ≤ b`, `x ∈ [a, b]`, `IsPosetCompl x y`, and
`e = max lowerBounds (upperBounds {a, y} ∪ {b})`, then `e ∈ relComplSet a b x`. -/
theorem prop_modular_poset_relCompl {P : Type*} [PartialOrder P] [IsModularPoset P]
    {a b x y e : P} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hxy : IsPosetCompl x y)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    e ∈ relComplSet a b x := by
  have hmod := (isModularPoset_iff_forall_isModularTriple (P := P)).mp inferInstance
  exact (isGreatest_mem_relComplSet_iff_of_isPosetCompl_of_isModularTriple hx.1 hx.2 hxy
    (hmod a y b hab) he).mpr ⟨hmod a y x hx.1, hmod x y b hx.2⟩

/-- When `y` is a poset complement of `x ∈ [a, b]`, `(a, y, b)` is a modular triple, and
`e = max lowerBounds (upperBounds {a, y} ∪ {b})`, `e ∈ relComplSet a b x` iff
`lowerBounds (upperBounds ({a} ∪ lowerBounds {y, b}) ∪ {x}) =
lowerBounds (upperBounds ({a} ∪ lowerBounds {a, b, x}))` and
`lowerBounds (upperBounds {x, a, y} ∪ {b}) =
lowerBounds (upperBounds ({x} ∪ lowerBounds (upperBounds {a, y} ∪ {b})))`. -/
theorem th9_poset_relCompl_iff_of_modular_triple_compl {P : Type*} [PartialOrder P]
    {a b x y e : P} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hxy : IsPosetCompl x y)
    (hmod : IsModularTriple a y b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    e ∈ relComplSet a b x ↔
      (lowerBounds (upperBounds ({a} ∪ lowerBounds {y, b}) ∪ {x}) =
          lowerBounds (upperBounds ({a} ∪ lowerBounds {a, b, x})) ∧
        lowerBounds (upperBounds {x, a, y} ∪ {b}) =
          lowerBounds (upperBounds ({x} ∪ lowerBounds (upperBounds {a, y} ∪ {b})))) := by
  rw [th7_poset_relCompl_iff_of_modular_triple hab hx hmod he,
    lowerBounds_upperBounds_singleton_union_lowerBounds_triple hab hx.1,
    upperBounds_eq_singleton_iff_lowerBounds_singleton_eq _ b,
    lowerBounds_upperBounds_triple_union_singleton hx.1 hxy]

/-- Variant of `th9_poset_relCompl_iff_of_modular_triple_compl` with `lowerBounds {y, b, x}` in
place of `lowerBounds {a, b, x}`. -/
theorem th9_poset_relCompl_iff_of_modular_triple_compl' {P : Type*} [PartialOrder P]
    {a b x y e : P} (hab : a ≤ b) (hx : x ∈ Set.Icc a b) (hxy : IsPosetCompl x y)
    (hmod : IsModularTriple a y b)
    (he : IsGreatest (lowerBounds (upperBounds {a, y} ∪ {b})) e) :
    e ∈ relComplSet a b x ↔
      (lowerBounds (upperBounds ({a} ∪ lowerBounds {y, b}) ∪ {x}) =
          lowerBounds (upperBounds ({a} ∪ lowerBounds {y, b, x})) ∧
        lowerBounds (upperBounds {x, a, y} ∪ {b}) =
          lowerBounds (upperBounds ({x} ∪ lowerBounds (upperBounds {a, y} ∪ {b})))) := by
  rw [th7_poset_relCompl_iff_of_modular_triple hab hx hmod he,
    lowerBounds_upperBounds_singleton_union_lowerBounds_compl_triple hx.2 hxy,
    upperBounds_eq_singleton_iff_lowerBounds_singleton_eq _ b,
    lowerBounds_upperBounds_triple_union_singleton hx.1 hxy]

end Papers.arxiv_2107_05367
