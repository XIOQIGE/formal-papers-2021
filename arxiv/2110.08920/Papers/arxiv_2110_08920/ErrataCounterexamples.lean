module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Rolfini, "Semantics of
   Conjectures", arXiv:2110.08920 (v1), https://arxiv.org/abs/2110.08920. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08920.FormalModel
public import Papers.arxiv_2110_08920.SimpleInterpretation

/-!
# Compiled-Source Discrepancy Counterexamples and Sharp Repairs

Formalizes concrete counterexamples and sharp repairs for the three discrepancies in
`conj-semantics.tex` (`arXiv:2110.08920v1`):

1. **Universal quantification over $\mathcal{T}$ in Disjointness** (Section 2, item 3, line 110):
   quantifying $(s_j, p_{s,o}, o_k) \in \mathcal{T}$ over the full Cartesian product
   $\mathcal{T}$ is unsatisfiable already on the two-IRI vocabulary `Bool`
   (`errata_sec2_no_literal_conjecturing`), whereas restricting disjointness to
   $\mathrm{range}(conj)$ (`IsConjecturing`) holds on `MintedIRI Bool Empty Unit`
   (`errata_sec2_repaired_canonical_conjecturing`).
2. **Swapped pair orientation in $IEXT(cl)$** (Subsection 5.2, line 370; Subsubsection 8.3.1,
   line 1017): writing $IEXT(cl) = \{(a_1, a_{1\mathrm{cot}})\}$ with $a_1 \ne a_{1\mathrm{cot}}$
   falsifies the collapse triple `:attr1Cot conj:collapses :attr1`
   (`errata_sec5_swapped_collapse_pair_false`), whereas orienting the pair as
   $\{(a_{1\mathrm{cot}}, a_1)\}$ satisfies it (`errata_sec5_repaired_collapse_pair_true`).
3. **Reversed `CONJFORM` argument order** (Subsubsection 8.1.2, lines 774–775; Subsubsection
   8.3.1, line 1055): since $IP \cap IPC = \emptyset$ and $CONJFORM : IP \to IPC$, any
   $cp \in IPC$ satisfies $cp \notin IP$ and cannot be passed to $CONJFORM$, whereas applying
   `I.conjForm` to $p \in IP$ yields $cp \in IPC$ (`errata_sec8_conjform_domain_disjoint`).

## Source correspondence

- `conj-semantics.tex`, Section 2 (line 110), Subsection 5.2
  (lines 281–373), Subsubsection 8.1.2 (lines 773–775), and Subsubsection 8.3.1
  (lines 1017, 1055).
-/

public section

namespace Papers.arxiv_2110_08920

universe u v w

/-! ### Item 1: Universal Quantification over $\mathcal{T}$ in Disjointness (Section 2, line 110) -/

/-- **Erratum 1 counterexample** (Section 2, item 3, line 110): on the concrete two-IRI
vocabulary `IRI = Bool`, `Blank = Empty`, `Literal = Unit`, no conjecturing function
`conj : RDFTriple Bool Empty Unit → RDFTriple Bool Empty Unit` satisfies
`HasLiteralUniversalDisjointness conj`. -/
theorem errata_sec2_no_literal_conjecturing :
    ¬ ∃ conj : RDFTriple Bool Empty Unit → RDFTriple Bool Empty Unit,
      HasLiteralUniversalDisjointness conj := by
  have : Nontrivial (Subject Bool Empty) := ⟨⟨Sum.inl true, Sum.inl false, by decide⟩⟩
  exact not_exists_literal_conjecturing Bool Empty Unit

/-- **Erratum 1 sharp repair** (Section 2, item 3, line 110): restricting disjointness from
all of $\mathcal{T}$ to triples in $\mathrm{range}(conj)$ (`IsConjecturing`) holds for
`canonicalConjecturing` on the two-base-IRI vocabulary `MintedIRI Bool Empty Unit`. -/
theorem errata_sec2_repaired_canonical_conjecturing :
    IsConjecturing (@canonicalConjecturing Bool Empty Unit) :=
  isConjecturing_canonicalConjecturing

/-- Existential form of the Erratum 1 sharp repair on `MintedIRI Bool Empty Unit`. -/
theorem errata_sec2_exists_repaired_conjecturing :
    ∃ conj : RDFTriple (MintedIRI Bool Empty Unit) Empty Unit →
      RDFTriple (MintedIRI Bool Empty Unit) Empty Unit, IsConjecturing conj :=
  ⟨canonicalConjecturing, errata_sec2_repaired_canonical_conjecturing⟩

/-! ### Item 2: Swapped Pair Orientation in $IEXT(cl)$ (Subsection 5.2, line 370) -/

/-- IRIs occurring in the collapse example of Subsection 5.2 (lines 281–373). -/
inductive CollapseExampleIRI : Type
  | attr1
  | hamlet
  | conj003Creator
  | shakespeare
  | isAConjecturalFormOf
  | dcCreator
  | attr1Cot
  | collapses
  deriving DecidableEq

/-- Resources $IR = \{a_1, h, cc3, s, iacf, c, a_{1\mathrm{cot}}, cl\}$ of Subsection 5.2
(line 354). -/
inductive CollapseExampleRes : Type
  | a1
  | h
  | cc3
  | s
  | iacf
  | c
  | a1cot
  | cl
  deriving DecidableEq

/-- Template interpretation for Subsection 5.2 parameterized by the extension $IEXT(cl)$. -/
private def mkCollapseExampleInterp
    (clExt : Set (CollapseExampleRes × CollapseExampleRes)) :
    ConjSimpleInterpretation CollapseExampleIRI Empty where
  ir := CollapseExampleRes
  nonempty_ir := ⟨CollapseExampleRes.h⟩
  ip := {CollapseExampleRes.iacf, CollapseExampleRes.c, CollapseExampleRes.cl}
  iext r := match r with
    | CollapseExampleRes.iacf => {(CollapseExampleRes.cc3, CollapseExampleRes.c)}
    | CollapseExampleRes.c => {(CollapseExampleRes.h, CollapseExampleRes.s)}
    | CollapseExampleRes.cl => clExt
    | _ => ∅
  is i := match i with
    | CollapseExampleIRI.attr1 => CollapseExampleRes.a1
    | CollapseExampleIRI.hamlet => CollapseExampleRes.h
    | CollapseExampleIRI.conj003Creator => CollapseExampleRes.cc3
    | CollapseExampleIRI.shakespeare => CollapseExampleRes.s
    | CollapseExampleIRI.isAConjecturalFormOf => CollapseExampleRes.iacf
    | CollapseExampleIRI.dcCreator => CollapseExampleRes.c
    | CollapseExampleIRI.attr1Cot => CollapseExampleRes.a1cot
    | CollapseExampleIRI.collapses => CollapseExampleRes.cl
  il l := nomatch l
  ipc := {CollapseExampleRes.cc3}
  disjoint_ip_ipc := by
    rw [Set.disjoint_left]
    intro x hx hxc
    rcases hxc with rfl
    rcases hx with h | h | h
    · cases h
    · cases h
    · cases h
  iextc _ := (CollapseExampleRes.h, CollapseExampleRes.s)
  iextc_injective := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ _
    rcases ha with rfl
    rcases hb with rfl
    rfl
  conjForm _ := ⟨CollapseExampleRes.cc3, rfl⟩

/-- Interpretation of Subsection 5.2 with the verbatim swapped extension
$IEXT(cl) = \{(a_1, a_{1\mathrm{cot}})\}$ (line 370), where $a_1 \ne a_{1\mathrm{cot}}$. -/
def swappedCollapseExtInterp : ConjSimpleInterpretation CollapseExampleIRI Empty :=
  mkCollapseExampleInterp {(CollapseExampleRes.a1, CollapseExampleRes.a1cot)}

/-- Repaired interpretation of Subsection 5.2 with $IEXT(cl) = \{(a_{1\mathrm{cot}}, a_1)\}$
matching the subject `:attr1Cot` and object `:attr1` of the collapse triple. -/
def repairedCollapseExtInterp : ConjSimpleInterpretation CollapseExampleIRI Empty :=
  mkCollapseExampleInterp {(CollapseExampleRes.a1cot, CollapseExampleRes.a1)}

/-- The collapse ground triple `:attr1Cot conj:collapses :attr1` of Subsection 5.2 (line 291). -/
def collapseExampleTriple : GroundTriple CollapseExampleIRI Empty :=
  ⟨CollapseExampleIRI.attr1Cot, CollapseExampleIRI.collapses,
    Sum.inl CollapseExampleIRI.attr1⟩

/-- The conjecture triple `:Hamlet conj003:creator :Shakespeare` of Subsection 5.2 (line 283). -/
def collapseExampleConjTriple : GroundTriple CollapseExampleIRI Empty :=
  ⟨CollapseExampleIRI.hamlet, CollapseExampleIRI.conj003Creator,
    Sum.inl CollapseExampleIRI.shakespeare⟩

/-- The collapsing triple `:Hamlet dc:creator :Shakespeare` of Subsection 5.2 (line 288). -/
def collapseExampleEffectiveTriple : GroundTriple CollapseExampleIRI Empty :=
  ⟨CollapseExampleIRI.hamlet, CollapseExampleIRI.dcCreator,
    Sum.inl CollapseExampleIRI.shakespeare⟩

/-- **Erratum 2 counterexample** (Subsection 5.2, line 370; Subsubsection 8.3.1, line 1017):
with $IEXT(cl) = \{(a_1, a_{1\mathrm{cot}})\}$ and $a_1 \ne a_{1\mathrm{cot}}$, the collapse
triple `:attr1Cot conj:collapses :attr1` evaluates to `false` under `evalGroundTriple`. -/
theorem errata_sec5_swapped_collapse_pair_false :
    ¬ evalGroundTriple swappedCollapseExtInterp.toSimpleInterpretation
      ⟨CollapseExampleIRI.attr1Cot, CollapseExampleIRI.collapses,
        Sum.inl CollapseExampleIRI.attr1⟩ := by
  rw [evalGroundTriple_iff]
  rintro ⟨_, oVal, ho, hext⟩
  cases ho
  cases hext

/-- **Erratum 2 sharp repair** (Subsection 5.2, line 370; Subsubsection 8.3.1, line 1017):
orienting $IEXT(cl) = \{(a_{1\mathrm{cot}}, a_1)\}$ makes `:attr1Cot conj:collapses :attr1`
evaluate to `true`. -/
theorem errata_sec5_repaired_collapse_pair_true :
    evalGroundTriple repairedCollapseExtInterp.toSimpleInterpretation
      ⟨CollapseExampleIRI.attr1Cot, CollapseExampleIRI.collapses,
        Sum.inl CollapseExampleIRI.attr1⟩ := by
  rw [evalGroundTriple_iff]
  refine ⟨Or.inr (Or.inr rfl), CollapseExampleRes.a1, rfl, rfl⟩

/-- Complete model verification for Subsection 5.2 under `repairedCollapseExtInterp`: the
conjecture triple, collapsing triple, and collapse triple all evaluate to `true`. -/
theorem errata_sec5_repaired_collapse_model :
    evalConjTriple repairedCollapseExtInterp collapseExampleConjTriple ∧
    evalGroundTriple repairedCollapseExtInterp.toSimpleInterpretation
      collapseExampleEffectiveTriple ∧
    evalGroundTriple repairedCollapseExtInterp.toSimpleInterpretation
      collapseExampleTriple := by
  refine ⟨?_, ?_, errata_sec5_repaired_collapse_pair_true⟩
  · rw [evalConjTriple_iff]
    refine ⟨rfl, CollapseExampleRes.s, rfl, ?_,
      CollapseExampleRes.c, Or.inr (Or.inl rfl), ?_⟩
    · rw [ConjSimpleInterpretation.memIEXTC_iff]
      exact ⟨rfl, rfl⟩
    · exact (ConjSimpleInterpretation.isConjForm_iff _ _ _).mpr ⟨Or.inr (Or.inl rfl), rfl, rfl⟩
  · rw [evalGroundTriple_iff]
    refine ⟨Or.inr (Or.inl rfl), CollapseExampleRes.s, rfl, rfl⟩

/-! ### Item 3: Reversed `CONJFORM` Argument Order (Subsubsections 8.1.2 & 8.3.1) -/

/-- **Erratum 3 counterexample and sharp repair** (Subsubsection 8.1.2, lines 774–775;
Subsubsection 8.3.1, line 1055): for any extended simple interpretation $I$ (`Section 3`, items 3
and 6), $IP \cap IPC = \emptyset$ and $CONJFORM : IP \to IPC$. Thus any conjectural property
$cp \in IPC$ satisfies $cp \notin IP$ and lies outside the domain of `I.conjForm` (ruling out
$CONJFORM(cp) = p$), whereas applying `I.conjForm` to any property $p \in IP$ yields a
conjectural property $cp \in IPC$ with $cp \notin IP$ ($CONJFORM(p) = cp$). -/
theorem errata_sec8_conjform_domain_disjoint {IRI : Type u} {Literal : Type v}
    (I : ConjSimpleInterpretation.{u, v, w} IRI Literal) :
    (∀ cp ∈ I.ipc, cp ∉ I.ip) ∧
    (∀ (p : I.ir) (hp : p ∈ I.ip),
      (I.conjForm ⟨p, hp⟩ : I.ir) ∈ I.ipc ∧ (I.conjForm ⟨p, hp⟩ : I.ir) ∉ I.ip) := by
  refine ⟨?_, ?_⟩
  · intro cp hcp hip
    exact Set.disjoint_left.mp I.disjoint_ip_ipc hip hcp
  · intro p hp
    have hcp : (I.conjForm ⟨p, hp⟩ : I.ir) ∈ I.ipc := (I.conjForm ⟨p, hp⟩).property
    exact ⟨hcp, fun hip ↦ Set.disjoint_left.mp I.disjoint_ip_ipc hip hcp⟩

end Papers.arxiv_2110_08920
