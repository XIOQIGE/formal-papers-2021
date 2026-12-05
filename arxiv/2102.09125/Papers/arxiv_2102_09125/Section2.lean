module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Farida Kachapova, "Formalizing Groups in Type Theory",
arXiv:2102.09125 (2021-02-17), https://arxiv.org/abs/2102.09125. Original paper
copyright (c) 2021 Farida Kachapova, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.Group.Even
public import Mathlib.Order.Partition.Basic

/-!
# Binary Relations on Subsets, Partitions, and Function Extensions (`arXiv:2102.09125`)

Lean 4 (`v4.36.0-rc2`, `module` system, standard axioms only) formalization of Section 2
(subsections 2.4–2.6) of Farida Kachapova, *Formalizing Groups in Type Theory*
(`arXiv:2102.09125`, 2021), covering binary relations on subsets, equivalence relations and
partitions on subsets, and total extensions of one- and two-variable functions defined on subsets.
Subsections 2.1–2.3 and 2.5 introduce $\lambda D$'s primitive logic, intensional equality, sets as
predicates, and the $\iota$-descriptor, which correspond directly to Lean's native `Prop`, `Eq`,
`Set`, `ExistsUnique` (`∃!`), and classical choice.

## Main declarations (`namespace Papers.arxiv_2102_09125`)

* `Papers.arxiv_2102_09125.Consistent0`, `Papers.arxiv_2102_09125.consistent0_all`:
  proof-irrelevance consistency for
  dependent binary relations on a subset `G : Set S`.
* `Papers.arxiv_2102_09125.relationExt`, `Papers.arxiv_2102_09125.relationExt_iff`,
`Papers.arxiv_2102_09125.relationExt_iff_of_consistent0`: total extension of a subset binary
  relation to
  `S → S → Prop`.
* `Papers.arxiv_2102_09125.ReflOn`, `Papers.arxiv_2102_09125.SymmOn`,
  `Papers.arxiv_2102_09125.TransOn`, `Papers.arxiv_2102_09125.EquivRelOn`,
`Papers.arxiv_2102_09125.IsPartitionOn`, `Papers.arxiv_2102_09125.equivRelOn_iff_isPartitionOn`:
  reflexivity, symmetry,
  transitivity, equivalence relations, and partitions on `G : Set S`, and their equivalence.
* `Papers.arxiv_2102_09125.equivRelOn_iff_equivalence`,
  `Papers.arxiv_2102_09125.EquivRelOn.toSetoid`,
`Papers.arxiv_2102_09125.EquivRelOn.toPartition`: canonical bridges from `EquivRelOn G R` to
  Lean/Mathlib's
  `Equivalence`, `Setoid ↥G`, and `Partition G`.
* `Papers.arxiv_2102_09125.Consistent1`, `Papers.arxiv_2102_09125.ExtProp1`,
  `Papers.arxiv_2102_09125.Consistent2`,
`Papers.arxiv_2102_09125.ExtProp2`, `Papers.arxiv_2102_09125.consistent1_all`,
  `Papers.arxiv_2102_09125.consistent2_all`:
  proof-irrelevance consistency and extension predicates for one- and two-variable functions on
  `G : Set S`.
* `Papers.arxiv_2102_09125.extendFn1`, `Papers.arxiv_2102_09125.extendFn1_spec`,
  `Papers.arxiv_2102_09125.extendFn1_unique`,
`Papers.arxiv_2102_09125.exists_extProp1`, `Papers.arxiv_2102_09125.existsUnique_extProp1`:
  extension of a unary function
  from `G : Set S` to `S → T` with default value `b : T`.
* `Papers.arxiv_2102_09125.extendFn2`, `Papers.arxiv_2102_09125.extendFn2_spec`,
  `Papers.arxiv_2102_09125.extendFn2_unique`,
`Papers.arxiv_2102_09125.exists_extProp2`, `Papers.arxiv_2102_09125.existsUnique_extProp2`:
  extension of a binary
  function from `G : Set S` to `S → S → T` with default value `b : T`.
* `Papers.arxiv_2102_09125.section2_nonvacuity_witness`: non-vacuity witness instantiating
  congruence mod 4 on
  even integers `{n : ℤ | Even n}` and `extendFn1`/`extendFn2` on `{n : ℤ | (0 : ℤ) ≤ n}`.

## Source correspondence

From `Groups.tex` (Section 2, subsections 2.4–2.6, plus Appendix):

* ``: `Papers.arxiv_2102_09125.Consistent0`,
  `Papers.arxiv_2102_09125.consistent0_def`,
  `Papers.arxiv_2102_09125.consistent0_all`.
* ``: `Papers.arxiv_2102_09125.relationExt`,
  `Papers.arxiv_2102_09125.relationExt_def`,
  `Papers.arxiv_2102_09125.relationExt_apply`, `Papers.arxiv_2102_09125.relationExt_iff`,
`Papers.arxiv_2102_09125.relationExt_iff_of_consistent0`,
  `Papers.arxiv_2102_09125.relationExt_mem_left`,
  `Papers.arxiv_2102_09125.relationExt_mem_right`.
* ``: `Papers.arxiv_2102_09125.ReflOn`,
  `Papers.arxiv_2102_09125.reflOn_def`,
`Papers.arxiv_2102_09125.SymmOn`, `Papers.arxiv_2102_09125.symmOn_def`,
  `Papers.arxiv_2102_09125.TransOn`,
`Papers.arxiv_2102_09125.transOn_def`, `Papers.arxiv_2102_09125.EquivRelOn`,
  `Papers.arxiv_2102_09125.equivRelOn_def`,
  `Papers.arxiv_2102_09125.IsPartitionOn`, `Papers.arxiv_2102_09125.isPartitionOn_def`.
* ``: `Papers.arxiv_2102_09125.equivRelOn_iff_isPartitionOn`, together with
  Mathlib
bridges `Papers.arxiv_2102_09125.equivRelOn_iff_equivalence`,
  `Papers.arxiv_2102_09125.EquivRelOn.toSetoid`, and
  `Papers.arxiv_2102_09125.EquivRelOn.toPartition`.
* ``: Lean's native `ExistsUnique` (`∃!`) and classical choice (`dite`).
* ``: `Papers.arxiv_2102_09125.Consistent1`,
  `Papers.arxiv_2102_09125.consistent1_def`,
`Papers.arxiv_2102_09125.consistent1_all`, `Papers.arxiv_2102_09125.ExtProp1`,
  `Papers.arxiv_2102_09125.extProp1_def`,
`Papers.arxiv_2102_09125.Consistent2`, `Papers.arxiv_2102_09125.consistent2_def`,
  `Papers.arxiv_2102_09125.consistent2_all`,
  `Papers.arxiv_2102_09125.ExtProp2`, `Papers.arxiv_2102_09125.extProp2_def`.
* ``: `Papers.arxiv_2102_09125.extendFn1`,
  `Papers.arxiv_2102_09125.extendFn1_def`,
`Papers.arxiv_2102_09125.extendFn1_apply_mem`, `Papers.arxiv_2102_09125.extendFn1_apply_notMem`,
`Papers.arxiv_2102_09125.extendFn1_spec`, `Papers.arxiv_2102_09125.extendFn1_unique`,
  `Papers.arxiv_2102_09125.exists_extProp1`,
  `Papers.arxiv_2102_09125.existsUnique_extProp1`.
* ``: `Papers.arxiv_2102_09125.extendFn2`,
  `Papers.arxiv_2102_09125.extendFn2_def`,
`Papers.arxiv_2102_09125.extendFn2_apply_mem`, `Papers.arxiv_2102_09125.extendFn2_apply_notMem`,
`Papers.arxiv_2102_09125.extendFn2_spec`, `Papers.arxiv_2102_09125.extendFn2_unique`,
  `Papers.arxiv_2102_09125.exists_extProp2`,
  `Papers.arxiv_2102_09125.existsUnique_extProp2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_09125

/-! ### Binary relations on subsets -/

/-- Proof-irrelevance consistency for a dependent binary relation `R` on `G : Set S`: the value of
`R x p y u` is independent of the membership proofs `p : x ∈ G` and `u : y ∈ G`. -/
def Consistent0 {S : Type*} (G : Set S)
    (R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop) : Prop :=
  ∀ x : S, ∀ p q : x ∈ G, ∀ y : S, ∀ u v : y ∈ G, R x p y u ↔ R x q y v

/-- Definitional equation for `Papers.arxiv_2102_09125.Consistent0`. -/
lemma consistent0_def {S : Type*} (G : Set S)
    (R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop) :
    Consistent0 G R =
      (∀ x : S, ∀ p q : x ∈ G, ∀ y : S, ∀ u v : y ∈ G, R x p y u ↔ R x q y v) :=
  rfl

/-- Every dependent binary relation on `G : Set S` satisfies `Consistent0 G R` unconditionally by
proof irrelevance for `Prop`. -/
theorem consistent0_all {S : Type*} (G : Set S)
    (R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop) : Consistent0 G R :=
  fun _ _ _ _ _ _ ↦ Iff.rfl

/-- Extension of a subset binary relation `R` on `G : Set S` to a total binary relation
`S → S → Prop` that holds iff both elements lie in `G` and `R` holds for all membership proofs. -/
def relationExt {S : Type*} (G : Set S)
    (R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop) : S → S → Prop :=
  fun x y ↦ x ∈ G ∧ y ∈ G ∧ ∀ p : x ∈ G, ∀ q : y ∈ G, R x p y q

/-- Definitional equation for `Papers.arxiv_2102_09125.relationExt`. -/
lemma relationExt_def {S : Type*} (G : Set S)
    (R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop) :
    relationExt G R = fun x y ↦ x ∈ G ∧ y ∈ G ∧ ∀ p : x ∈ G, ∀ q : y ∈ G, R x p y q :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2102_09125.relationExt`. -/
@[simp, grind =]
lemma relationExt_apply {S : Type*} (G : Set S)
    (R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop) (x y : S) :
    relationExt G R x y ↔ x ∈ G ∧ y ∈ G ∧ ∀ p : x ∈ G, ∀ q : y ∈ G, R x p y q :=
  Iff.rfl

/-- Existential characterization of `Papers.arxiv_2102_09125.relationExt`. -/
lemma relationExt_iff {S : Type*} (G : Set S)
    (R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop) (x y : S) :
    relationExt G R x y ↔ ∃ (hx : x ∈ G) (hy : y ∈ G), R x hx y hy :=
  ⟨fun ⟨hx, hy, hR⟩ ↦ ⟨hx, hy, hR hx hy⟩, fun ⟨hx, hy, hR⟩ ↦ ⟨hx, hy, fun _ _ ↦ hR⟩⟩

/-- Left membership extraction from `Papers.arxiv_2102_09125.relationExt`. -/
lemma relationExt_mem_left {S : Type*} {G : Set S}
    {R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop} {x y : S}
    (hxy : relationExt G R x y) : x ∈ G :=
  hxy.1

/-- Right membership extraction from `Papers.arxiv_2102_09125.relationExt`. -/
lemma relationExt_mem_right {S : Type*} {G : Set S}
    {R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop} {x y : S}
    (hxy : relationExt G R x y) : y ∈ G :=
  hxy.2.1

/-- Under `Consistent0 G R`, the total extension `relationExt G R` agrees with `R` on elements
`x, y ∈ G` for any membership proofs `p : x ∈ G` and `q : y ∈ G`. -/
theorem relationExt_iff_of_consistent0 {S : Type*} {G : Set S}
    {R : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → Prop}
    (u : Consistent0 G R) (x y : S) (hx : x ∈ G) (hy : y ∈ G) (p : x ∈ G) (q : y ∈ G) :
    relationExt G R x y ↔ R x p y q :=
  ⟨fun hxy ↦ hxy.2.2 p q, fun hR ↦ ⟨hx, hy, fun p₁ q₁ ↦ (u x p p₁ y q q₁).mp hR⟩⟩

/-! ### Equivalence relations and partitions on a subset -/

/-- Reflexivity of a binary relation `R : S → S → Prop` on `G : Set S`. -/
def ReflOn {S : Type*} (G : Set S) (R : S → S → Prop) : Prop :=
  ∀ x ∈ G, R x x

/-- Definitional equation for `Papers.arxiv_2102_09125.ReflOn`. -/
lemma reflOn_def {S : Type*} (G : Set S) (R : S → S → Prop) :
    ReflOn G R = ∀ x ∈ G, R x x :=
  rfl

/-- Characterization of `Papers.arxiv_2102_09125.ReflOn`. -/
lemma reflOn_iff {S : Type*} {G : Set S} {R : S → S → Prop} :
    ReflOn G R ↔ ∀ x ∈ G, R x x :=
  Iff.rfl

/-- Symmetry of a binary relation `R : S → S → Prop` on `G : Set S`. -/
def SymmOn {S : Type*} (G : Set S) (R : S → S → Prop) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, R x y → R y x

/-- Definitional equation for `Papers.arxiv_2102_09125.SymmOn`. -/
lemma symmOn_def {S : Type*} (G : Set S) (R : S → S → Prop) :
    SymmOn G R = ∀ x ∈ G, ∀ y ∈ G, R x y → R y x :=
  rfl

/-- Characterization of `Papers.arxiv_2102_09125.SymmOn`. -/
lemma symmOn_iff {S : Type*} {G : Set S} {R : S → S → Prop} :
    SymmOn G R ↔ ∀ x ∈ G, ∀ y ∈ G, R x y → R y x :=
  Iff.rfl

/-- Transitivity of a binary relation `R : S → S → Prop` on `G : Set S`. -/
def TransOn {S : Type*} (G : Set S) (R : S → S → Prop) : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, R x y → R y z → R x z

/-- Definitional equation for `Papers.arxiv_2102_09125.TransOn`. -/
lemma transOn_def {S : Type*} (G : Set S) (R : S → S → Prop) :
    TransOn G R = ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, R x y → R y z → R x z :=
  rfl

/-- Characterization of `Papers.arxiv_2102_09125.TransOn`. -/
lemma transOn_iff {S : Type*} {G : Set S} {R : S → S → Prop} :
    TransOn G R ↔ ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, R x y → R y z → R x z :=
  Iff.rfl

/-- `EquivRelOn G R` holds when `R : S → S → Prop` is reflexive, symmetric, and transitive on
`G : Set S`. -/
def EquivRelOn {S : Type*} (G : Set S) (R : S → S → Prop) : Prop :=
  ReflOn G R ∧ SymmOn G R ∧ TransOn G R

/-- Definitional equation for `Papers.arxiv_2102_09125.EquivRelOn`. -/
lemma equivRelOn_def {S : Type*} (G : Set S) (R : S → S → Prop) :
    EquivRelOn G R = (ReflOn G R ∧ SymmOn G R ∧ TransOn G R) :=
  rfl

/-- Characterization of `Papers.arxiv_2102_09125.EquivRelOn`. -/
lemma equivRelOn_iff {S : Type*} {G : Set S} {R : S → S → Prop} :
    EquivRelOn G R ↔ ReflOn G R ∧ SymmOn G R ∧ TransOn G R :=
  Iff.rfl

/-- Reflexivity projection for `Papers.arxiv_2102_09125.EquivRelOn`. -/
lemma EquivRelOn.refl {S : Type*} {G : Set S} {R : S → S → Prop}
    (h : EquivRelOn G R) {x : S} (hx : x ∈ G) : R x x :=
  h.1 x hx

/-- Symmetry projection for `Papers.arxiv_2102_09125.EquivRelOn`. -/
lemma EquivRelOn.symm {S : Type*} {G : Set S} {R : S → S → Prop}
    (h : EquivRelOn G R) {x y : S} (hx : x ∈ G) (hy : y ∈ G) (hxy : R x y) : R y x :=
  h.2.1 x hx y hy hxy

/-- Transitivity projection for `Papers.arxiv_2102_09125.EquivRelOn`. -/
lemma EquivRelOn.trans {S : Type*} {G : Set S} {R : S → S → Prop}
    (h : EquivRelOn G R) {x y z : S} (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G)
    (hxy : R x y) (hyz : R y z) : R x z :=
  h.2.2 x hx y hy z hz hxy hyz

/-- `IsPartitionOn G R` asserts that `R` is reflexive on `G` and any two `R`-sections
`{t : S | R x t} ∩ G` and `{t : S | R y t} ∩ G` for `x, y ∈ G` that share an element `z ∈ G`
are equal. -/
def IsPartitionOn {S : Type*} (G : Set S) (R : S → S → Prop) : Prop :=
  (∀ x ∈ G, R x x) ∧
    ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, R x z → R y z → {t : S | R x t} ∩ G = {t : S | R y t} ∩ G

/-- Definitional equation for `Papers.arxiv_2102_09125.IsPartitionOn`. -/
lemma isPartitionOn_def {S : Type*} (G : Set S) (R : S → S → Prop) :
    IsPartitionOn G R =
      ((∀ x ∈ G, R x x) ∧
        ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, R x z → R y z →
          {t : S | R x t} ∩ G = {t : S | R y t} ∩ G) :=
  rfl

/-- Characterization of `Papers.arxiv_2102_09125.IsPartitionOn`. -/
lemma isPartitionOn_iff {S : Type*} {G : Set S} {R : S → S → Prop} :
    IsPartitionOn G R ↔
      (∀ x ∈ G, R x x) ∧
        ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, R x z → R y z →
          {t : S | R x t} ∩ G = {t : S | R y t} ∩ G :=
  Iff.rfl

/-- A binary relation `R : S → S → Prop` is an equivalence relation on `G : Set S` if and only if
its sections `{t : S | R x t} ∩ G` form a partition of `G`. -/
theorem equivRelOn_iff_isPartitionOn {S : Type*} (G : Set S) (R : S → S → Prop) :
    EquivRelOn G R ↔ IsPartitionOn G R := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ h.refl hx, fun x hx y hy z hz hxz hyz ↦ Set.ext fun t ↦ ?_⟩
    have hyx : R y x := h.trans hy hz hx hyz (h.symm hx hz hxz)
    have hxy : R x y := h.symm hy hx hyx
    exact ⟨fun ⟨hxt, ht⟩ ↦ ⟨h.trans hy hx ht hyx hxt, ht⟩,
      fun ⟨hyt, ht⟩ ↦ ⟨h.trans hx hy ht hxy hyt, ht⟩⟩
  · rintro ⟨hrefl, hpart⟩
    have hsymm : SymmOn G R := by
      intro x hx y hy hxy
      have heq : {t : S | R x t} ∩ G = {t : S | R y t} ∩ G :=
        hpart x hx y hy y hy hxy (hrefl y hy)
      have hx_mem : x ∈ {t : S | R x t} ∩ G := ⟨hrefl x hx, hx⟩
      rw [heq] at hx_mem
      exact hx_mem.1
    refine ⟨hrefl, hsymm, fun x hx y hy z hz hxy hyz ↦ ?_⟩
    have hzy : R z y := hsymm y hy z hz hyz
    have heq : {t : S | R z t} ∩ G = {t : S | R x t} ∩ G :=
      hpart z hz x hx y hy hzy hxy
    have hz_mem : z ∈ {t : S | R z t} ∩ G := ⟨hrefl z hz, hz⟩
    rw [heq] at hz_mem
    exact hz_mem.1

/-- Bridge between `Papers.arxiv_2102_09125.EquivRelOn G R` and Lean's `Equivalence` on the
subtype `↥G`. -/
theorem equivRelOn_iff_equivalence {S : Type*} (G : Set S) (R : S → S → Prop) :
    EquivRelOn G R ↔ Equivalence (fun a b : ↥G ↦ R a b) := by
  constructor
  · intro h
    exact
      { refl := fun a ↦ h.refl a.2
        symm := fun {a b} hab ↦ h.symm a.2 b.2 hab
        trans := fun {a b c} hab hbc ↦ h.trans a.2 b.2 c.2 hab hbc }
  · intro heqv
    refine ⟨fun x hx ↦ heqv.refl ⟨x, hx⟩, ?_, ?_⟩
    · intro x hx y hy hxy
      exact heqv.symm (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy
    · intro x hx y hy z hz hxy hyz
      exact heqv.trans (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (z := ⟨z, hz⟩) hxy hyz

/-- Canonical `Setoid ↥G` induced by `EquivRelOn G R`. -/
@[implicit_reducible]
def EquivRelOn.toSetoid {S : Type*} {G : Set S} {R : S → S → Prop} (h : EquivRelOn G R) :
    Setoid ↥G where
  r a b := R a b
  iseqv := (equivRelOn_iff_equivalence G R).mp h

/-- Evaluation of the `Setoid` relation `h.toSetoid`. -/
lemma EquivRelOn.toSetoid_r {S : Type*} {G : Set S} {R : S → S → Prop}
    (h : EquivRelOn G R) (a b : ↥G) :
    @Setoid.r ↥G h.toSetoid a b ↔ R a b :=
  Iff.rfl

/-- Canonical Mathlib `Partition G` induced by `EquivRelOn G R`, whose parts are the equivalence
classes `{y : S | R x y} ∩ G` for `x ∈ G`. -/
def EquivRelOn.toPartition {S : Type*} {G : Set S} {R : S → S → Prop}
    (h : EquivRelOn G R) : Partition G where
  parts := {A : Set S | ∃ x ∈ G, A = {y | R x y} ∩ G}
  sSupIndep' := by
    rw [sSupIndep_iff_pairwiseDisjoint]
    rintro A ⟨x, hx, rfl⟩ B ⟨y, hy, rfl⟩ hAB
    rw [Function.onFun, id_eq, Set.disjoint_left]
    rintro z ⟨hxz, hz⟩ ⟨hyz, -⟩
    have hpart := (equivRelOn_iff_isPartitionOn G R).mp h
    exact hAB (hpart.2 x hx y hy z hz hxz hyz)
  bot_notMem' := by
    rintro ⟨x, hx, hbot⟩
    have hmem : x ∈ ({y | R x y} ∩ G : Set S) := ⟨h.refl hx, hx⟩
    rw [← hbot] at hmem
    exact Set.notMem_empty x hmem
  sSup_eq' := by
    rw [Set.sSup_eq_sUnion]
    ext t
    refine ⟨?_, fun ht ↦ Set.mem_sUnion.mpr ⟨{y | R t y} ∩ G, ⟨t, ht, rfl⟩, ⟨h.refl ht, ht⟩⟩⟩
    rintro ⟨A, ⟨x, _, rfl⟩, ⟨_, ht⟩⟩
    exact ht

/-- Underlying set of parts of `EquivRelOn.toPartition`. -/
lemma EquivRelOn.toPartition_parts {S : Type*} {G : Set S} {R : S → S → Prop}
    (h : EquivRelOn G R) :
    (h.toPartition : Set (Set S)) = {A : Set S | ∃ x ∈ G, A = {y | R x y} ∩ G} :=
  rfl

/-- Membership characterization for parts of `EquivRelOn.toPartition`. -/
@[simp, grind =]
lemma EquivRelOn.mem_toPartition_iff {S : Type*} {G : Set S} {R : S → S → Prop}
    (h : EquivRelOn G R) {A : Set S} :
    A ∈ h.toPartition ↔ ∃ x ∈ G, A = {y | R x y} ∩ G :=
  Iff.rfl

/-- The relation induced by `h.toPartition` coincides with `R` restricted to `G`. -/
lemma EquivRelOn.toPartition_rel_iff {S : Type*} {G : Set S} {R : S → S → Prop}
    (h : EquivRelOn G R) {x y : S} :
    h.toPartition.Rel x y ↔ x ∈ G ∧ y ∈ G ∧ R x y := by
  constructor
  · rintro ⟨A, hA, hxA, hyA⟩
    obtain ⟨a, ha, rfl⟩ := hA
    exact ⟨hxA.2, hyA.2, h.trans hxA.2 ha hyA.2 (h.symm ha hxA.2 hxA.1) hyA.1⟩
  · rintro ⟨hx, hy, hxy⟩
    exact ⟨{z | R x z} ∩ G, ⟨x, hx, rfl⟩, ⟨h.refl hx, hx⟩, ⟨hxy, hy⟩⟩

/-- For `x ∈ G`, the part of `h.toPartition` containing `x` is `{y : S | R x y} ∩ G`. -/
lemma EquivRelOn.partOf_toPartition {S : Type*} {G : Set S} {R : S → S → Prop}
    (h : EquivRelOn G R) {x : S} (hx : x ∈ G) :
    h.toPartition.partOf x = {y | R x y} ∩ G := by
  ext y
  simp only [Partition.mem_partOf_iff, h.toPartition_rel_iff, Set.mem_inter_iff,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hy, hxy⟩ ↦ ⟨hxy, hy⟩, fun ⟨hxy, hy⟩ ↦ ⟨hx, hy, hxy⟩⟩

/-! ### Extensions of functions on subsets -/

/-- Proof-irrelevance consistency for a unary function `f` defined on proofs of membership in
`G : Set S`: the value `f x p` does not depend on the proof `p : x ∈ G`. -/
def Consistent1 {S T : Type*} (G : Set S) (f : ∀ x : S, x ∈ G → T) : Prop :=
  ∀ x : S, ∀ p q : x ∈ G, f x p = f x q

/-- Definitional equation for `Papers.arxiv_2102_09125.Consistent1`. -/
lemma consistent1_def {S T : Type*} (G : Set S) (f : ∀ x : S, x ∈ G → T) :
    Consistent1 G f = (∀ x : S, ∀ p q : x ∈ G, f x p = f x q) :=
  rfl

/-- Every dependent unary function on `G : Set S` satisfies `Consistent1 G f` unconditionally by
proof irrelevance for `Prop`. -/
theorem consistent1_all {S T : Type*} (G : Set S) (f : ∀ x : S, x ∈ G → T) :
    Consistent1 G f :=
  fun _ _ _ ↦ rfl

/-- Extension predicate stating that `g : S → T` agrees with `f` on `G : Set S` (for every
membership proof `p : x ∈ G`) and takes the default value `b : T` outside `G`. -/
def ExtProp1 {S T : Type*} (G : Set S) (f : ∀ x : S, x ∈ G → T) (b : T) (g : S → T) : Prop :=
  ∀ x : S, (∀ p : x ∈ G, g x = f x p) ∧ (x ∉ G → g x = b)

/-- Definitional equation for `Papers.arxiv_2102_09125.ExtProp1`. -/
lemma extProp1_def {S T : Type*} (G : Set S) (f : ∀ x : S, x ∈ G → T) (b : T) (g : S → T) :
    ExtProp1 G f b g = (∀ x : S, (∀ p : x ∈ G, g x = f x p) ∧ (x ∉ G → g x = b)) :=
  rfl

/-- Characterization of `Papers.arxiv_2102_09125.ExtProp1`. -/
lemma extProp1_iff {S T : Type*} {G : Set S} {f : ∀ x : S, x ∈ G → T} {b : T} {g : S → T} :
    ExtProp1 G f b g ↔ ∀ x : S, (∀ p : x ∈ G, g x = f x p) ∧ (x ∉ G → g x = b) :=
  Iff.rfl

/-- Proof-irrelevance consistency for a binary function `h` defined on proofs of membership in
`G : Set S`: the value `h x p y u` does not depend on `p : x ∈ G` or `u : y ∈ G`. -/
def Consistent2 {S T : Type*} (G : Set S)
    (h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T) : Prop :=
  ∀ x : S, ∀ p q : x ∈ G, ∀ y : S, ∀ u v : y ∈ G, h x p y u = h x q y v

/-- Definitional equation for `Papers.arxiv_2102_09125.Consistent2`. -/
lemma consistent2_def {S T : Type*} (G : Set S)
    (h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T) :
    Consistent2 G h =
      (∀ x : S, ∀ p q : x ∈ G, ∀ y : S, ∀ u v : y ∈ G, h x p y u = h x q y v) :=
  rfl

/-- Every dependent binary function on `G : Set S` satisfies `Consistent2 G h` unconditionally by
proof irrelevance for `Prop`. -/
theorem consistent2_all {S T : Type*} (G : Set S)
    (h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T) : Consistent2 G h :=
  fun _ _ _ _ _ _ ↦ rfl

/-- Extension predicate stating that `g : S → S → T` agrees with `h` when both arguments belong
to `G : Set S` and equals `b : T` whenever `¬(x ∈ G ∧ y ∈ G)`. -/
def ExtProp2 {S T : Type*} (G : Set S)
    (h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T) (b : T) (g : S → S → T) : Prop :=
  ∀ x y : S, (∀ p : x ∈ G, ∀ q : y ∈ G, g x y = h x p y q) ∧ (¬(x ∈ G ∧ y ∈ G) → g x y = b)

/-- Definitional equation for `Papers.arxiv_2102_09125.ExtProp2`. -/
lemma extProp2_def {S T : Type*} (G : Set S)
    (h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T) (b : T) (g : S → S → T) :
    ExtProp2 G h b g =
      (∀ x y : S,
        (∀ p : x ∈ G, ∀ q : y ∈ G, g x y = h x p y q) ∧ (¬(x ∈ G ∧ y ∈ G) → g x y = b)) :=
  rfl

/-- Characterization of `Papers.arxiv_2102_09125.ExtProp2`. -/
lemma extProp2_iff {S T : Type*} {G : Set S}
    {h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T} {b : T} {g : S → S → T} :
    ExtProp2 G h b g ↔
      ∀ x y : S, (∀ p : x ∈ G, ∀ q : y ∈ G, g x y = h x p y q) ∧ (¬(x ∈ G ∧ y ∈ G) → g x y = b) :=
  Iff.rfl

/-- Total extension of a unary subset function `f : ∀ x : S, x ∈ G → T` to `S → T`, equal to
`f x hx` for `x ∈ G` and `b` for `x ∉ G`. -/
noncomputable def extendFn1 {S T : Type*} (G : Set S) (f : ∀ x : S, x ∈ G → T) (b : T) :
    S → T := by
  classical exact fun x ↦ if hx : x ∈ G then f x hx else b

/-- Definitional equation for `Papers.arxiv_2102_09125.extendFn1`. -/
lemma extendFn1_def {S T : Type*} (G : Set S) (f : ∀ x : S, x ∈ G → T) (b : T) :
    extendFn1 G f b = (by classical exact fun x ↦ if hx : x ∈ G then f x hx else b) :=
  rfl

/-- Evaluation of `Papers.arxiv_2102_09125.extendFn1` on an element `x ∈ G`. -/
@[simp, grind =]
lemma extendFn1_apply_mem {S T : Type*} {G : Set S} {f : ∀ x : S, x ∈ G → T} {b : T}
    {x : S} (hx : x ∈ G) : extendFn1 G f b x = f x hx := by
  classical exact dite_eq_left hx

/-- Evaluation of `Papers.arxiv_2102_09125.extendFn1` outside `G`. -/
@[simp, grind =]
lemma extendFn1_apply_notMem {S T : Type*} {G : Set S} {f : ∀ x : S, x ∈ G → T} {b : T}
    {x : S} (hx : x ∉ G) : extendFn1 G f b x = b := by
  classical exact dite_eq_right hx

/-- Under `Consistent1 G f`, `extendFn1 G f b` satisfies `ExtProp1 G f b (extendFn1 G f b)`. -/
theorem extendFn1_spec {S T : Type*} {G : Set S} {f : ∀ x : S, x ∈ G → T}
    (b : T) (u : Consistent1 G f) :
    ExtProp1 G f b (extendFn1 G f b) := by
  intro x
  refine ⟨fun p ↦ ?_, fun hn ↦ extendFn1_apply_notMem hn⟩
  by_cases hx : x ∈ G
  · exact (extendFn1_apply_mem hx).trans (u x hx p)
  · exact absurd p hx

/-- Any function `g : S → T` satisfying `ExtProp1 G f b g` is equal to `extendFn1 G f b`. -/
theorem extendFn1_unique {S T : Type*} {G : Set S} {f : ∀ x : S, x ∈ G → T} {b : T}
    {g : S → T} (hg : ExtProp1 G f b g) :
    g = extendFn1 G f b := by
  funext x
  by_cases hx : x ∈ G
  · exact ((hg x).1 hx).trans (extendFn1_apply_mem hx).symm
  · exact ((hg x).2 hx).trans (extendFn1_apply_notMem hx).symm

/-- Existence of a total extension satisfying `ExtProp1 G f b`. -/
theorem exists_extProp1 {S T : Type*} (G : Set S) (f : ∀ x : S, x ∈ G → T) (b : T) :
    ∃ g : S → T, ExtProp1 G f b g :=
  ⟨extendFn1 G f b, extendFn1_spec b (consistent1_all G f)⟩

/-- Existence and uniqueness of a total extension satisfying `ExtProp1 G f b`. -/
theorem existsUnique_extProp1 {S T : Type*} (G : Set S) (f : ∀ x : S, x ∈ G → T) (b : T) :
    ∃! g : S → T, ExtProp1 G f b g :=
  ⟨extendFn1 G f b, extendFn1_spec b (consistent1_all G f), fun _ hg ↦ extendFn1_unique hg⟩

/-- Total extension of a binary subset function `h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T` to
`S → S → T`, equal to `h x hx y hy` when `x ∈ G ∧ y ∈ G` and `b` otherwise. -/
noncomputable def extendFn2 {S T : Type*} (G : Set S)
    (h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T) (b : T) : S → S → T := by
  classical exact fun x y ↦ if hxy : x ∈ G ∧ y ∈ G then h x hxy.1 y hxy.2 else b

/-- Definitional equation for `Papers.arxiv_2102_09125.extendFn2`. -/
lemma extendFn2_def {S T : Type*} (G : Set S)
    (h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T) (b : T) :
    extendFn2 G h b =
      (by classical exact fun x y ↦ if hxy : x ∈ G ∧ y ∈ G then h x hxy.1 y hxy.2 else b) :=
  rfl

/-- Evaluation of `Papers.arxiv_2102_09125.extendFn2` when both arguments belong to `G`. -/
@[simp, grind =]
lemma extendFn2_apply_mem {S T : Type*} {G : Set S}
    {h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T} {b : T} {x y : S}
    (hx : x ∈ G) (hy : y ∈ G) : extendFn2 G h b x y = h x hx y hy := by
  classical exact dite_eq_left ⟨hx, hy⟩

/-- Evaluation of `Papers.arxiv_2102_09125.extendFn2` when `¬(x ∈ G ∧ y ∈ G)`. -/
@[simp, grind =]
lemma extendFn2_apply_notMem {S T : Type*} {G : Set S}
    {h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T} {b : T} {x y : S}
    (hxy : ¬(x ∈ G ∧ y ∈ G)) : extendFn2 G h b x y = b := by
  classical exact dite_eq_right hxy

/-- Under `Consistent2 G h`, `extendFn2 G h b` satisfies `ExtProp2 G h b (extendFn2 G h b)`. -/
theorem extendFn2_spec {S T : Type*} {G : Set S}
    {h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T} (b : T) (u : Consistent2 G h) :
    ExtProp2 G h b (extendFn2 G h b) := by
  intro x y
  refine ⟨fun p q ↦ ?_, fun hn ↦ extendFn2_apply_notMem hn⟩
  by_cases hxy : x ∈ G ∧ y ∈ G
  · exact (extendFn2_apply_mem hxy.1 hxy.2).trans (u x hxy.1 p y hxy.2 q)
  · exact absurd ⟨p, q⟩ hxy

/-- Any function `g : S → S → T` satisfying `ExtProp2 G h b g` is equal to `extendFn2 G h b`. -/
theorem extendFn2_unique {S T : Type*} {G : Set S}
    {h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T} {b : T} {g : S → S → T}
    (hg : ExtProp2 G h b g) :
    g = extendFn2 G h b := by
  funext x y
  by_cases hxy : x ∈ G ∧ y ∈ G
  · exact ((hg x y).1 hxy.1 hxy.2).trans (extendFn2_apply_mem hxy.1 hxy.2).symm
  · exact ((hg x y).2 hxy).trans (extendFn2_apply_notMem hxy).symm

/-- Existence of a total binary extension satisfying `ExtProp2 G h b`. -/
theorem exists_extProp2 {S T : Type*} (G : Set S)
    (h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T) (b : T) :
    ∃ g : S → S → T, ExtProp2 G h b g :=
  ⟨extendFn2 G h b, extendFn2_spec b (consistent2_all G h)⟩

/-- Existence and uniqueness of a total binary extension satisfying `ExtProp2 G h b`. -/
theorem existsUnique_extProp2 {S T : Type*} (G : Set S)
    (h : ∀ x : S, x ∈ G → ∀ y : S, y ∈ G → T) (b : T) :
    ∃! g : S → S → T, ExtProp2 G h b g :=
  ⟨extendFn2 G h b, extendFn2_spec b (consistent2_all G h), fun _ hg ↦ extendFn2_unique hg⟩

/-! ### Non-vacuity witnesses -/

/-- Congruence modulo `4` is an equivalence relation on the even integers `{n : ℤ | Even n}`. -/
theorem equivRelOn_modFour_even :
    EquivRelOn ({n : ℤ | Even n} : Set ℤ) (fun x y ↦ (4 : ℤ) ∣ x - y) := by
  refine ⟨fun x _ ↦ ⟨0, by omega⟩, fun x _ y _ ⟨k, hk⟩ ↦ ⟨-k, by omega⟩,
    fun x _ y _ z _ ⟨k₁, h₁⟩ ⟨k₂, h₂⟩ ↦ ⟨k₁ + k₂, by omega⟩⟩

/-- Concrete non-vacuity witness for Section 2:
1. Congruence modulo `4` on `{n : ℤ | Even n}` satisfies `Consistent0`, `EquivRelOn`, and
   `IsPartitionOn`, with `relationExt`, `EquivRelOn.toSetoid`, and `EquivRelOn.toPartition`
   separating distinct residue classes (`2` and `6` vs. `4`) and excluding odd integers (`3`).
2. `extendFn1` and `extendFn2` extend unary and binary maps from `{n : ℤ | (0 : ℤ) ≤ n}` to `ℤ`
   with default value `-1`, matching the given formulas inside the domain and `-1` outside. -/
theorem section2_nonvacuity_witness :
    let Ge : Set ℤ := {n : ℤ | Even n}
    let Rsub : ∀ x : ℤ, x ∈ Ge → ∀ y : ℤ, y ∈ Ge → Prop := fun x _ y _ ↦ (4 : ℤ) ∣ x - y
    let R : ℤ → ℤ → Prop := fun x y ↦ (4 : ℤ) ∣ x - y
    let Gn : Set ℤ := {n : ℤ | (0 : ℤ) ≤ n}
    let f : ∀ n : ℤ, n ∈ Gn → ℤ := fun n _ ↦ 2 * n + 1
    let h : ∀ m : ℤ, m ∈ Gn → ∀ n : ℤ, n ∈ Gn → ℤ := fun m _ n _ ↦ m + 2 * n
    Consistent0 Ge Rsub ∧
      relationExt Ge Rsub 2 6 ∧
      ¬ relationExt Ge Rsub 2 4 ∧
      ¬ relationExt Ge Rsub 3 3 ∧
      IsPartitionOn Ge R ∧
      Quotient.mk equivRelOn_modFour_even.toSetoid ⟨2, ⟨1, rfl⟩⟩ =
        Quotient.mk equivRelOn_modFour_even.toSetoid ⟨6, ⟨3, rfl⟩⟩ ∧
      Quotient.mk equivRelOn_modFour_even.toSetoid ⟨2, ⟨1, rfl⟩⟩ ≠
        Quotient.mk equivRelOn_modFour_even.toSetoid ⟨4, ⟨2, rfl⟩⟩ ∧
      equivRelOn_modFour_even.toPartition.partOf 2 =
        equivRelOn_modFour_even.toPartition.partOf 6 ∧
      Disjoint (equivRelOn_modFour_even.toPartition.partOf 2)
        (equivRelOn_modFour_even.toPartition.partOf 4) ∧
      ExtProp1 Gn f (-1 : ℤ) (extendFn1 Gn f (-1 : ℤ)) ∧
      extendFn1 Gn f (-1 : ℤ) 5 = 11 ∧
      extendFn1 Gn f (-1 : ℤ) (-3) = -1 ∧
      ExtProp2 Gn h (-1 : ℤ) (extendFn2 Gn h (-1 : ℤ)) ∧
      extendFn2 Gn h (-1 : ℤ) 2 3 = 8 ∧
      extendFn2 Gn h (-1 : ℤ) 2 (-1) = -1 := by
  intro Ge Rsub R Gn f h
  have h2 : (2 : ℤ) ∈ Ge := ⟨1, rfl⟩
  have h4 : (4 : ℤ) ∈ Ge := ⟨2, rfl⟩
  have h6 : (6 : ℤ) ∈ Ge := ⟨3, rfl⟩
  have h3_not : (3 : ℤ) ∉ Ge := fun ⟨k, hk⟩ ↦ by omega
  have h26 : R 2 6 := ⟨-1, by omega⟩
  have h24_not : ¬ R 2 4 := fun ⟨k, hk⟩ ↦ by omega
  have h5 : (5 : ℤ) ∈ Gn := by simp [Gn]
  have hm3 : (-3 : ℤ) ∉ Gn := by simp [Gn]
  have hm1 : (-1 : ℤ) ∉ Gn := by simp [Gn]
  have h2n : (2 : ℤ) ∈ Gn := by simp [Gn]
  have h3n : (3 : ℤ) ∈ Gn := by simp [Gn]
  refine ⟨consistent0_all Ge Rsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨h2, h6, fun _ _ ↦ h26⟩
  · intro hrel
    exact h24_not (hrel.2.2 h2 h4)
  · intro hrel
    exact h3_not hrel.1
  · exact (equivRelOn_iff_isPartitionOn Ge R).mp equivRelOn_modFour_even
  · exact Quotient.sound ((equivRelOn_modFour_even.toSetoid_r ⟨2, h2⟩ ⟨6, h6⟩).mpr h26)
  · intro hq
    exact h24_not ((equivRelOn_modFour_even.toSetoid_r ⟨2, h2⟩ ⟨4, h4⟩).mp (Quotient.exact hq))
  · rw [← Partition.rel_iff_partOf_eq_partOf_of_mem _ h2 h6,
      equivRelOn_modFour_even.toPartition_rel_iff]
    exact ⟨h2, h6, h26⟩
  · rw [Set.disjoint_left]
    intro z hz2 hz4
    have hrel2 : equivRelOn_modFour_even.toPartition.Rel 2 z := hz2
    have hrel4 : equivRelOn_modFour_even.toPartition.Rel 4 z := hz4
    rw [equivRelOn_modFour_even.toPartition_rel_iff] at hrel2 hrel4
    exact h24_not (equivRelOn_modFour_even.trans h2 hrel2.2.1 h4 hrel2.2.2
      (equivRelOn_modFour_even.symm h4 hrel4.2.1 hrel4.2.2))
  · exact extendFn1_spec (-1 : ℤ) (consistent1_all Gn f)
  · simp [extendFn1_apply_mem h5, f]
  · simp [extendFn1_apply_notMem hm3]
  · exact extendFn2_spec (-1 : ℤ) (consistent2_all Gn h)
  · simp [extendFn2_apply_mem h2n h3n, h]
  · refine extendFn2_apply_notMem ?_
    exact fun p ↦ hm1 p.2

end Papers.arxiv_2102_09125
