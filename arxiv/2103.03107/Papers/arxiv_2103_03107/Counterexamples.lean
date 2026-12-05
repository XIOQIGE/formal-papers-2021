module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niovi Kehayopulu, "Comment to: "Generalized
   hyperideals in locally associative left almost semihypergroups"", arXiv:2103.03107 (v1),
   https://arxiv.org/abs/2103.03107. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.LeftAlmostHyperstructure.Basic

/-!
# Counterexamples to Candidate LA-Hypergroupoid Tables

This module formalizes the finite counterexamples and positive existence witness from
`arXiv:2103.03107v1`, refuting two candidate hypergroupoid tables claimed to be left almost
hypergroupoids ($\mathcal{LA}$-hypergroupoids) and establishing that valid finite multivalued
$\mathcal{LA}$-hypergroupoids exist:

1. **Five-element candidate table (`Table1Elem`, `table1Hop`)**: equips the $5$-element carrier
   $\{a, b, c, d, e\}$ with a total binary hyperoperation (`instHypergroupoidTable1Elem`) and
   verifies the explicit setwise calculation $(d \circ d) * \{b\} = \{b\} \ne \{a, b\} =
   (b \circ d) * \{d\}$, refuting `Hyperop.IsLeftInversive`, ruling out any compatible
   `LeftAlmostHypergroupoid` instance, and refuting the misprinted identity
   $(x \circ y) * \{z\} = (z \circ y) * \{z\}$.
2. **Four-element candidate table (`Table2Elem`, `table2Hop`)**: equips the $4$-element carrier
   $\{a, b, c, d\}$ with a total binary hyperoperation (`instHypergroupoidTable2Elem`) and
   verifies the explicit setwise calculation $(c \circ d) * \{b\} = \{a, b, c, d\} \ne
   \{a, b, c\} = (b \circ d) * \{c\}$, refuting `Hyperop.IsLeftInversive`, ruling out any
   compatible `LeftAlmostHypergroupoid` instance, and refuting the misprinted identity
   $(x \circ y) * \{z\} = (z \circ y) * \{z\}$.
3. **Positive multivalued witness (`exists_valid_multivalued_laHypergroupoid`)**: exhibits a
   finite nontrivial `LeftAlmostHypergroupoid` (`Hyperop.ParityShift6`) whose hyperproducts are
   all nontrivial ($2$-element) sets.

## Main declarations

- `Papers.«arxiv-2103.03107».Table1Elem`, `Papers.«arxiv-2103.03107».instFintypeTable1Elem`,
  `Papers.«arxiv-2103.03107».instNontrivialTable1Elem`,
  `Papers.«arxiv-2103.03107».table1Hop`, `Papers.«arxiv-2103.03107».table1Hop_nonempty`,
  `Papers.«arxiv-2103.03107».instHypergroupoidTable1Elem`,
  `Papers.«arxiv-2103.03107».hop_table1Elem`,
  `Papers.«arxiv-2103.03107».table1_dd_mul_b`, `Papers.«arxiv-2103.03107».table1_bd_mul_d`,
  `Papers.«arxiv-2103.03107».table1_counterexample_ne`,
  `Papers.«arxiv-2103.03107».table1_not_isLeftInversive`,
  `Papers.«arxiv-2103.03107».table1_isEmpty_leftAlmostHypergroupoid`,
  `Papers.«arxiv-2103.03107».table1_not_line86`: five-element candidate hypergroupoid and its
  refutations.
- `Papers.«arxiv-2103.03107».Table2Elem`, `Papers.«arxiv-2103.03107».instFintypeTable2Elem`,
  `Papers.«arxiv-2103.03107».instNontrivialTable2Elem`,
  `Papers.«arxiv-2103.03107».table2Hop`, `Papers.«arxiv-2103.03107».table2Hop_nonempty`,
  `Papers.«arxiv-2103.03107».instHypergroupoidTable2Elem`,
  `Papers.«arxiv-2103.03107».hop_table2Elem`,
  `Papers.«arxiv-2103.03107».table2_cd_mul_b`, `Papers.«arxiv-2103.03107».table2_bd_mul_c`,
  `Papers.«arxiv-2103.03107».table2_counterexample_ne`,
  `Papers.«arxiv-2103.03107».table2_not_isLeftInversive`,
  `Papers.«arxiv-2103.03107».table2_not_leftAlmostHypergroupoid`,
  `Papers.«arxiv-2103.03107».table2_not_line86`: four-element candidate hypergroupoid and its
  refutations.
- `Papers.«arxiv-2103.03107».exists_valid_multivalued_laHypergroupoid`: existence of a finite
  nontrivial `LeftAlmostHypergroupoid` with everywhere nontrivial hyperproducts.

## Source correspondence

- Source preprint: `arXiv:2103.03107v1` (`main.tex`)
  - Five-element candidate hypergroupoid table and left-inversive refutation:
    `Table1Elem`, `instFintypeTable1Elem`, `instNontrivialTable1Elem`, `table1Hop`,
    `table1Hop_nonempty`, `instHypergroupoidTable1Elem`, `hop_table1Elem`, `table1_dd_mul_b`,
    `table1_bd_mul_d`, `table1_counterexample_ne`, `table1_not_isLeftInversive`,
    `table1_isEmpty_leftAlmostHypergroupoid`, `table1_not_line86`.
  - Four-element candidate hypergroupoid table and left-inversive refutation:
    `Table2Elem`, `instFintypeTable2Elem`, `instNontrivialTable2Elem`, `table2Hop`,
    `table2Hop_nonempty`, `instHypergroupoidTable2Elem`, `hop_table2Elem`, `table2_cd_mul_b`,
    `table2_bd_mul_c`, `table2_counterexample_ne`, `table2_not_isLeftInversive`,
    `table2_not_leftAlmostHypergroupoid`, `table2_not_line86`.
  - Valid finite multivalued $\mathcal{LA}$-hypergroupoid existence witness:
    `exists_valid_multivalued_laHypergroupoid`.
-/

@[expose] public section

namespace Papers.arxiv_2103_03107

open PaperLib

/-! ### Section 1: Five-Element Candidate Hypergroupoid -/

/-- Five-element carrier `{a, b, c, d, e}` for the first candidate hypergroupoid table. -/
inductive Table1Elem
  /-- Element `a`. -/
  | a
  /-- Element `b`. -/
  | b
  /-- Element `c`. -/
  | c
  /-- Element `d`. -/
  | d
  /-- Element `e`. -/
  | e
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Table1Elem`. -/
instance instFintypeTable1Elem : Fintype Table1Elem :=
  Fintype.ofList [.a, .b, .c, .d, .e] (fun x ↦ by cases x <;> decide)

/-- `Nontrivial` instance for `Table1Elem` (`a ≠ b`). -/
instance instNontrivialTable1Elem : Nontrivial Table1Elem :=
  ⟨⟨.a, .b, by decide⟩⟩

/-- Binary hyperoperation on `Table1Elem` given by the five-element candidate table. -/
def table1Hop : Table1Elem → Table1Elem → Set Table1Elem
  | .a, _ => {.a}
  | .b, .a => {.a}
  | .b, .b => {.a, .e}
  | .b, .c => {.a, .e}
  | .b, .d => {.a, .c}
  | .b, .e => {.a, .e}
  | .c, .a => {.a}
  | .c, .b => {.a, .e}
  | .c, .c => {.a, .e}
  | .c, .d => {.a, .b}
  | .c, .e => {.a, .e}
  | .d, .a => {.a}
  | .d, .b => {.b}
  | .d, .c => {.c}
  | .d, .d => {.d}
  | .d, .e => {.e}
  | .e, .a => {.a}
  | .e, .b => {.a, .e}
  | .e, .c => {.a, .e}
  | .e, .d => {.a, .e}
  | .e, .e => {.a, .e}

/-- Every hyperproduct `table1Hop x y` on `Table1Elem` is nonempty. -/
theorem table1Hop_nonempty : ∀ x y : Table1Elem, (table1Hop x y).Nonempty
  | .a, _ => ⟨.a, Set.mem_singleton _⟩
  | .b, .a => ⟨.a, Set.mem_singleton _⟩
  | .b, .b | .b, .c | .b, .d | .b, .e => ⟨.a, Set.mem_insert _ _⟩
  | .c, .a => ⟨.a, Set.mem_singleton _⟩
  | .c, .b | .c, .c | .c, .d | .c, .e => ⟨.a, Set.mem_insert _ _⟩
  | .d, .a => ⟨.a, Set.mem_singleton _⟩
  | .d, .b => ⟨.b, Set.mem_singleton _⟩
  | .d, .c => ⟨.c, Set.mem_singleton _⟩
  | .d, .d => ⟨.d, Set.mem_singleton _⟩
  | .d, .e => ⟨.e, Set.mem_singleton _⟩
  | .e, .a => ⟨.a, Set.mem_singleton _⟩
  | .e, .b | .e, .c | .e, .d | .e, .e => ⟨.a, Set.mem_insert _ _⟩

/-- `Hypergroupoid` instance on `Table1Elem` equipped with `table1Hop`. -/
instance instHypergroupoidTable1Elem : Hypergroupoid Table1Elem where
  hop := table1Hop
  hop_nonempty := table1Hop_nonempty

/-- Evaluation of `Hypergroupoid.hop` on `Table1Elem` in terms of `table1Hop`. -/
@[simp, grind =] theorem hop_table1Elem (x y : Table1Elem) :
    Hypergroupoid.hop x y = table1Hop x y := rfl

/-- In `table1Hop`, `(d ∘ d) * {b} = {b}`. -/
theorem table1_dd_mul_b :
    Hyperop.hopSet table1Hop (table1Hop .d .d) {.b} = {.b} :=
  Hyperop.hopSet_singleton_singleton table1Hop .d .b

/-- In `table1Hop`, `(b ∘ d) * {d} = {a, b}`. -/
theorem table1_bd_mul_d :
    Hyperop.hopSet table1Hop (table1Hop .b .d) {.d} = {.a, .b} := by
  ext z
  rw [Hyperop.mem_hopSet_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hz⟩
    rcases Set.mem_singleton_iff.mp hy with rfl
    rcases hx with rfl | hx
    · exact Or.inl (Set.mem_singleton_iff.mp hz)
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact hz
  · intro hz
    rcases hz with rfl | hz
    · exact ⟨.a, Or.inl rfl, .d, rfl, rfl⟩
    · rcases Set.mem_singleton_iff.mp hz with rfl
      exact ⟨.c, Or.inr rfl, .d, rfl, Or.inr rfl⟩

/-- In `table1Hop`, `(d ∘ d) * {b} ≠ (b ∘ d) * {d}`. -/
theorem table1_counterexample_ne :
    Hyperop.hopSet table1Hop (table1Hop .d .d) {.b} ≠
      Hyperop.hopSet table1Hop (table1Hop .b .d) {.d} := by
  rw [table1_dd_mul_b, table1_bd_mul_d]
  intro heq
  have ha : Table1Elem.a ∈ ({.b} : Set Table1Elem) := heq ▸ Or.inl rfl
  cases Set.mem_singleton_iff.mp ha

/-- The binary hyperoperation `table1Hop` fails `Hyperop.IsLeftInversive`. -/
theorem table1_not_isLeftInversive : ¬ Hyperop.IsLeftInversive table1Hop :=
  fun h ↦ table1_counterexample_ne (h .d .d .b)

/-- No `LeftAlmostHypergroupoid` structure on `Table1Elem` has underlying hypergroupoid
`instHypergroupoidTable1Elem`. -/
theorem table1_isEmpty_leftAlmostHypergroupoid :
    ¬ ∃ inst : LeftAlmostHypergroupoid Table1Elem,
      inst.toHypergroupoid = instHypergroupoidTable1Elem := by
  rintro ⟨inst, hto⟩
  have hinv : Hyperop.IsLeftInversive (@Hypergroupoid.hop Table1Elem inst.toHypergroupoid) :=
    inst.hop_left_inversive
  rw [hto] at hinv
  exact table1_not_isLeftInversive hinv

/-- The binary hyperoperation `table1Hop` fails the identity
`(x ∘ y) * {z} = (z ∘ y) * {z}` at `(d, d, b)`. -/
theorem table1_not_line86 :
    ¬ ∀ x y z : Table1Elem,
      Hyperop.hopSet table1Hop (table1Hop x y) {z} =
        Hyperop.hopSet table1Hop (table1Hop z y) {z} := by
  intro h
  have hddb := h .d .d .b
  have haR : Table1Elem.a ∈ Hyperop.hopSet table1Hop (table1Hop .b .d) {.b} :=
    Hyperop.mem_hopSet_iff.mpr ⟨.a, Or.inl rfl, .b, rfl, rfl⟩
  have haL : Table1Elem.a ∈ ({.b} : Set Table1Elem) :=
    (table1_dd_mul_b ▸ hddb).symm ▸ haR
  cases Set.mem_singleton_iff.mp haL

/-! ### Section 2: Four-Element Candidate Hypergroupoid -/

/-- Four-element carrier `{a, b, c, d}` for the second candidate hypergroupoid table. -/
inductive Table2Elem
  /-- Element `a`. -/
  | a
  /-- Element `b`. -/
  | b
  /-- Element `c`. -/
  | c
  /-- Element `d`. -/
  | d
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Table2Elem`. -/
instance instFintypeTable2Elem : Fintype Table2Elem :=
  Fintype.ofList [.a, .b, .c, .d] (fun x ↦ by cases x <;> decide)

/-- `Nontrivial` instance for `Table2Elem` (`a ≠ b`). -/
instance instNontrivialTable2Elem : Nontrivial Table2Elem :=
  ⟨⟨.a, .b, by decide⟩⟩

/-- Binary hyperoperation on `Table2Elem` given by the four-element candidate table. -/
def table2Hop : Table2Elem → Table2Elem → Set Table2Elem
  | .a, _ => {.a}
  | .b, .a => {.a}
  | .b, .b => {.a, .b, .c, .d}
  | .b, .c => {.a, .b, .c}
  | .b, .d => {.a, .b, .c}
  | .c, .a => {.a}
  | .c, .b => {.a, .b, .c}
  | .c, .c => {.a, .b, .c}
  | .c, .d => {.a, .b, .c}
  | .d, .a => {.a}
  | .d, .b => {.a, .b, .c}
  | .d, .c => {.a, .b, .c}
  | .d, .d => {.a, .b, .c}

/-- Every hyperproduct `table2Hop x y` on `Table2Elem` is nonempty. -/
theorem table2Hop_nonempty : ∀ x y : Table2Elem, (table2Hop x y).Nonempty
  | .a, _ => ⟨.a, Set.mem_singleton _⟩
  | .b, .a => ⟨.a, Set.mem_singleton _⟩
  | .b, .b | .b, .c | .b, .d => ⟨.a, Set.mem_insert _ _⟩
  | .c, .a => ⟨.a, Set.mem_singleton _⟩
  | .c, .b | .c, .c | .c, .d => ⟨.a, Set.mem_insert _ _⟩
  | .d, .a => ⟨.a, Set.mem_singleton _⟩
  | .d, .b | .d, .c | .d, .d => ⟨.a, Set.mem_insert _ _⟩

/-- `Hypergroupoid` instance on `Table2Elem` equipped with `table2Hop`. -/
instance instHypergroupoidTable2Elem : Hypergroupoid Table2Elem where
  hop := table2Hop
  hop_nonempty := table2Hop_nonempty

/-- Evaluation of `Hypergroupoid.hop` on `Table2Elem` in terms of `table2Hop`. -/
@[simp, grind =] theorem hop_table2Elem (x y : Table2Elem) :
    Hypergroupoid.hop x y = table2Hop x y := rfl

/-- In `table2Hop`, `(c ∘ d) * {b} = {a, b, c, d}`. -/
theorem table2_cd_mul_b :
    Hyperop.hopSet table2Hop (table2Hop .c .d) {.b} = {.a, .b, .c, .d} := by
  ext z
  rw [Hyperop.mem_hopSet_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hz⟩
    rcases Set.mem_singleton_iff.mp hy with rfl
    rcases hx with rfl | rfl | hx
    · exact Or.inl (Set.mem_singleton_iff.mp hz)
    · exact hz
    · rcases Set.mem_singleton_iff.mp hx with rfl
      rcases hz with rfl | rfl | hz
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases Set.mem_singleton_iff.mp hz with rfl
        exact Or.inr (Or.inr (Or.inl rfl))
  · intro hz
    rcases hz with rfl | rfl | rfl | hz
    · exact ⟨.a, Or.inl rfl, .b, rfl, rfl⟩
    · exact ⟨.b, Or.inr (Or.inl rfl), .b, rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨.b, Or.inr (Or.inl rfl), .b, rfl, Or.inr (Or.inr (Or.inl rfl))⟩
    · rcases Set.mem_singleton_iff.mp hz with rfl
      exact ⟨.b, Or.inr (Or.inl rfl), .b, rfl, Or.inr (Or.inr (Or.inr rfl))⟩

/-- In `table2Hop`, `(b ∘ d) * {c} = {a, b, c}`. -/
theorem table2_bd_mul_c :
    Hyperop.hopSet table2Hop (table2Hop .b .d) {.c} = {.a, .b, .c} := by
  ext z
  rw [Hyperop.mem_hopSet_iff]
  constructor
  · rintro ⟨x, hx, y, hy, hz⟩
    rcases Set.mem_singleton_iff.mp hy with rfl
    rcases hx with rfl | rfl | hx
    · exact Or.inl (Set.mem_singleton_iff.mp hz)
    · exact hz
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact hz
  · intro hz
    exact ⟨.b, Or.inr (Or.inl rfl), .c, rfl, hz⟩

/-- In `table2Hop`, `(c ∘ d) * {b} ≠ (b ∘ d) * {c}`. -/
theorem table2_counterexample_ne :
    Hyperop.hopSet table2Hop (table2Hop .c .d) {.b} ≠
      Hyperop.hopSet table2Hop (table2Hop .b .d) {.c} := by
  rw [table2_cd_mul_b, table2_bd_mul_c]
  intro heq
  have hd : Table2Elem.d ∈ ({.a, .b, .c} : Set Table2Elem) :=
    heq ▸ Or.inr (Or.inr (Or.inr rfl))
  rcases hd with h | h | h <;> cases Set.mem_singleton_iff.mp h

/-- The binary hyperoperation `table2Hop` fails `Hyperop.IsLeftInversive`. -/
theorem table2_not_isLeftInversive : ¬ Hyperop.IsLeftInversive table2Hop :=
  fun h ↦ table2_counterexample_ne (h .c .d .b)

/-- No `LeftAlmostHypergroupoid` structure on `Table2Elem` has underlying hypergroupoid
`instHypergroupoidTable2Elem`. -/
theorem table2_not_leftAlmostHypergroupoid :
    ¬ ∃ inst : LeftAlmostHypergroupoid Table2Elem,
      inst.toHypergroupoid = instHypergroupoidTable2Elem := by
  rintro ⟨inst, hto⟩
  have hinv : Hyperop.IsLeftInversive (@Hypergroupoid.hop Table2Elem inst.toHypergroupoid) :=
    inst.hop_left_inversive
  rw [hto] at hinv
  exact table2_not_isLeftInversive hinv

/-- The binary hyperoperation `table2Hop` fails the identity
`(x ∘ y) * {z} = (z ∘ y) * {z}` at `(a, d, b)`. -/
theorem table2_not_line86 :
    ¬ ∀ x y z : Table2Elem,
      Hyperop.hopSet table2Hop (table2Hop x y) {z} =
        Hyperop.hopSet table2Hop (table2Hop z y) {z} := by
  intro h
  have hadb := h .a .d .b
  have hbR : Table2Elem.b ∈ Hyperop.hopSet table2Hop (table2Hop .b .d) {.b} :=
    Hyperop.mem_hopSet_iff.mpr ⟨.b, Or.inr (Or.inl rfl), .b, rfl, Or.inr (Or.inl rfl)⟩
  have hbL : Table2Elem.b ∈ ({.a} : Set Table2Elem) := by
    change Table2Elem.b ∈ table2Hop .a .b
    rw [← Hyperop.hopSet_singleton_singleton table2Hop .a .b]
    exact hadb.symm ▸ hbR
  cases Set.mem_singleton_iff.mp hbL

/-! ### Section 3: Positive Existence Witness for Valid LA-Hypergroupoids -/

/-- There exists a finite nontrivial left almost hypergroupoid (`Hyperop.ParityShift6`) whose
binary hyperproducts are all nontrivial sets. -/
theorem exists_valid_multivalued_laHypergroupoid :
    ∃ (H : Type) (_ : Fintype H) (_ : Nontrivial H) (_ : LeftAlmostHypergroupoid H),
      ∀ x y : H, (Hypergroupoid.hop x y).Nontrivial :=
  ⟨Hyperop.ParityShift6, inferInstance, inferInstance, inferInstance,
    Hyperop.ParityShift6.hop_nontrivial⟩

end Papers.arxiv_2103_03107
