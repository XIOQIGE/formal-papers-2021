module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Gao, Changqing Xi, Jun Yue, "The
   restrained double Roman domination and graph operations", arXiv:2111.04363 (v1),
   https://arxiv.org/abs/2111.04363. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination
public import PaperLib.Computability.Complexity.ExactThreeCover.Defs
public import PaperLib.Computability.Complexity.ExactThreeCover.Gadget
public import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
public import PaperLib.Computability.Complexity.ExactThreeCover.Reduction
public import Papers.arxiv_2111_04363.Defs

import PaperLib.Computability.Complexity.PlanarGraph
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Chordal Restrained Double Roman Domination Decision Problem and $\mathrm{NP}$ Membership

Defines the `RDRD-Problem` decision instance carrier (`RDRDDecisionInstance`), its bit-and-unary
encoding (`encodeRDRDDecision`), general and chordal decision languages (`rdrdDecisionLanguage`,
`chordalRDRDDecisionLanguage`), non-vacuity witnesses, unconditional $\mathrm{NP}$ membership, and
the `X3C`-to-chordal-graph reduction (`x3cChordalGraph`, `exactThreeCoverToChordalRDRD`,
chordality via the identity PEO, and the forward direction `hasExactCover_imp_rdrd_le`).

## Main declarations

- **Decision carrier, encoding, languages, and witnesses**:
  `RDRDDecisionInstance`, `encodeRDRDDecision`, `encodeRDRDDecision_injective`,
  `rdrdDecisionLanguage`, `mem_rdrdDecisionLanguage_iff_exists`,
  `chordalRDRDDecisionLanguage`, `mem_chordalRDRDDecisionLanguage_iff_exists`,
  `yesWitnessChordalRDRD`, `noWitnessChordalRDRD`,
  `exists_mem_and_not_mem_chordalRDRDDecisionLanguage`,
  `exists_mem_and_not_mem_rdrdDecisionLanguage`.
- **Unconditional $\mathrm{NP}$ membership**:
  `rdrdDecisionLanguage_inNP`, `chordalRDRDDecisionLanguage_inNP`.
- **Chordal reduction graph and forward soundness**:
  `x3cEdgeLtBool`, `x3cEdgeLtBool_def`, `x3cChordalGraph`, `x3cChordalGraph_adj`,
  `isChordal_x3cChordalGraph`, `exactThreeCoverToChordalRDRD`, `exactThreeCoverToChordalRDRD_def`,
  `isChordal_exactThreeCoverToChordalRDRD`, `x3cOrder`, `yVert`, `val_yVert`, `xVert`, `val_xVert`,
  `z1Vert`, `val_z1Vert`, `z2Vert`, `val_z2Vert`, `z3Vert`, `val_z3Vert`, `z4Vert`, `val_z4Vert`,
  `zVert`, `val_zVert`, `cVert`, `val_cVert`, `c'Vert`, `val_c'Vert`, `x3cVert_cases`,
  `drdWeight_x3c`, `adj_yVert_iff`, `adj_xVert_cVert_iff`, `adj_xVert_c'Vert_iff`, `adj_xVert_iff`,
  `adj_z1Vert_iff`, `adj_z2Vert_iff`, `adj_z3Vert_iff`, `adj_z4Vert_iff`, `adj_clique_ge`,
  `hasExactCover_imp_rdrd_le`.

## Source correspondence

Corresponds to the problem formulations, $\mathrm{NP}$ membership, chordal gadget construction,
chordality, and forward reduction direction of Section 2 of `arXiv:2111.04363v1`
(`The-restrained-double-Roman-domination-number-and-graph-operations.tex`, lines 97–145).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_04363

/-! ### 1. Decision Instance Carrier, Encoding, Languages, and Non-Vacuity Witnesses -/

/-- Canonical instance carrier for the Restrained Double Roman Domination decision problem: a finite
simple graph `⟨n, G⟩ : SimpleGraph.FinGraph` paired with a target weight bound `k : ℕ`. -/
abbrev RDRDDecisionInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : RDRDDecisionInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `Computability.unaryUnit k`. -/
noncomputable def encodeRDRDDecision : RDRDDecisionInstance → List (Bool ⊕ Unit) :=
  Computability.encodeProdList SimpleGraph.encodeFinGraph Computability.unaryUnit

/-- Unfolding equation for `encodeRDRDDecision`. -/
lemma encodeRDRDDecision_def (I : RDRDDecisionInstance) :
    encodeRDRDDecision I =
      Computability.encodeProdList SimpleGraph.encodeFinGraph Computability.unaryUnit I := rfl

/-- Pointwise evaluation of `encodeRDRDDecision` on `(G, k)`. -/
@[simp, grind =]
lemma encodeRDRDDecision_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeRDRDDecision (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (Computability.unaryUnit k).map Sum.inr :=
  Computability.encodeProdList_apply SimpleGraph.encodeFinGraph Computability.unaryUnit G k

/-- Exact encoding length `(encodeRDRDDecision I).length = n * n + k`. -/
@[simp, grind =]
lemma length_encodeRDRDDecision (I : RDRDDecisionInstance) :
    (encodeRDRDDecision I).length = I.1.1 * I.1.1 + I.2 := by
  simp [encodeRDRDDecision_def]

/-- `encodeRDRDDecision` is injective on `RDRDDecisionInstance`. -/
theorem encodeRDRDDecision_injective : Function.Injective encodeRDRDDecision := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeRDRDDecision_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hk : k₁ = k₂ := by
    have hflt := congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
    simpa [encodeRDRDDecision_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hk

/-- The general Restrained Double Roman Domination decision language: instances `(⟨n, G⟩, k)` with
$\gamma_{rdR}(G) \le k$. -/
def rdrdDecisionLanguage : Set RDRDDecisionInstance :=
  {I | restrainedDoubleRomanDominationNumber I.1.2 ≤ I.2}

/-- Unfolding equation for `rdrdDecisionLanguage`. -/
lemma rdrdDecisionLanguage_def :
    rdrdDecisionLanguage =
      {I : RDRDDecisionInstance | restrainedDoubleRomanDominationNumber I.1.2 ≤ I.2} := rfl

/-- Membership characterization for `rdrdDecisionLanguage`. -/
@[simp, grind =]
lemma mem_rdrdDecisionLanguage_iff {I : RDRDDecisionInstance} :
    I ∈ rdrdDecisionLanguage ↔ restrainedDoubleRomanDominationNumber I.1.2 ≤ I.2 := Iff.rfl

/-- Existential characterization of `rdrdDecisionLanguage`: `(⟨n, G⟩, k)` belongs to
`rdrdDecisionLanguage` if and only if `G` admits an RDRD-function of weight at most `k`. -/
theorem mem_rdrdDecisionLanguage_iff_exists (I : RDRDDecisionInstance) :
    I ∈ rdrdDecisionLanguage ↔
      ∃ f : Fin I.1.1 → ℕ, IsRestrainedDoubleRomanDominating I.1.2 f ∧ drdWeight f ≤ I.2 := by
  rw [mem_rdrdDecisionLanguage_iff]
  refine ⟨fun hle ↦ ?_, fun ⟨f, hf, hle⟩ ↦
    (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating hf).trans hle⟩
  obtain ⟨f, hf, hEq⟩ := exists_isMinRDRDFunction I.1.2
  exact ⟨f, hf, hEq.trans_le hle⟩

/-- The Chordal Restrained Double Roman Domination decision language (`RDRD-Problem` on chordal
graphs): instances `(⟨n, G⟩, k)` such that `G` is chordal and $\gamma_{rdR}(G) \le k$. -/
def chordalRDRDDecisionLanguage : Set RDRDDecisionInstance :=
  {I | I.1.2.IsChordal ∧ restrainedDoubleRomanDominationNumber I.1.2 ≤ I.2}

/-- Unfolding equation for `chordalRDRDDecisionLanguage`. -/
lemma chordalRDRDDecisionLanguage_def :
    chordalRDRDDecisionLanguage =
      {I : RDRDDecisionInstance |
        I.1.2.IsChordal ∧ restrainedDoubleRomanDominationNumber I.1.2 ≤ I.2} := rfl

/-- Membership characterization for `chordalRDRDDecisionLanguage`. -/
@[simp, grind =]
lemma mem_chordalRDRDDecisionLanguage_iff {I : RDRDDecisionInstance} :
    I ∈ chordalRDRDDecisionLanguage ↔
      I.1.2.IsChordal ∧ restrainedDoubleRomanDominationNumber I.1.2 ≤ I.2 := Iff.rfl

/-- Existential characterization of `chordalRDRDDecisionLanguage`: `(⟨n, G⟩, k)` belongs to
`chordalRDRDDecisionLanguage` if and only if `G` is chordal and admits an RDRD-function of weight
at most `k`. -/
theorem mem_chordalRDRDDecisionLanguage_iff_exists (I : RDRDDecisionInstance) :
    I ∈ chordalRDRDDecisionLanguage ↔
      I.1.2.IsChordal ∧
        ∃ f : Fin I.1.1 → ℕ, IsRestrainedDoubleRomanDominating I.1.2 f ∧ drdWeight f ≤ I.2 := by
  rw [mem_chordalRDRDDecisionLanguage_iff, ← mem_rdrdDecisionLanguage_iff,
    mem_rdrdDecisionLanguage_iff_exists]

/-- Inclusion of `chordalRDRDDecisionLanguage` in `rdrdDecisionLanguage`. -/
theorem chordalRDRDDecisionLanguage_subset_rdrdDecisionLanguage :
    chordalRDRDDecisionLanguage ⊆ rdrdDecisionLanguage := fun _ h ↦ h.2

/-- Concrete positive witness for `chordalRDRDDecisionLanguage`: the complete chordal graph $K_3$
with target weight `3` ($\gamma_{rdR}(K_3) = 3$). -/
def yesWitnessChordalRDRD : RDRDDecisionInstance := (⟨3, ⊤⟩, 3)

/-- Concrete negative witness for `chordalRDRDDecisionLanguage`: the complete chordal graph $K_3$
with target weight `2` ($\gamma_{rdR}(K_3) = 3 > 2$). -/
def noWitnessChordalRDRD : RDRDDecisionInstance := (⟨3, ⊤⟩, 2)

/-- `yesWitnessChordalRDRD` belongs to `chordalRDRDDecisionLanguage`. -/
theorem yesWitnessChordalRDRD_mem : yesWitnessChordalRDRD ∈ chordalRDRDDecisionLanguage := by
  rw [mem_chordalRDRDDecisionLanguage_iff,
    show yesWitnessChordalRDRD = ((⟨3, ⊤⟩ : SimpleGraph.FinGraph), 3) from rfl]
  exact ⟨SimpleGraph.isChordal_top,
    (restrainedDoubleRomanDominationNumber_top_of_two_le_card (by simp)).le⟩

/-- `noWitnessChordalRDRD` does not belong to `rdrdDecisionLanguage`. -/
theorem noWitnessChordalRDRD_not_mem_rdrd : noWitnessChordalRDRD ∉ rdrdDecisionLanguage := by
  rw [mem_rdrdDecisionLanguage_iff,
    show noWitnessChordalRDRD = ((⟨3, ⊤⟩ : SimpleGraph.FinGraph), 2) from rfl]
  rw [restrainedDoubleRomanDominationNumber_top_of_two_le_card (by simp)]
  omega

/-- `noWitnessChordalRDRD` does not belong to `chordalRDRDDecisionLanguage`. -/
theorem noWitnessChordalRDRD_not_mem : noWitnessChordalRDRD ∉ chordalRDRDDecisionLanguage :=
  fun h ↦ noWitnessChordalRDRD_not_mem_rdrd h.2

/-- Non-vacuity: `chordalRDRDDecisionLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_chordalRDRDDecisionLanguage :
    ∃ I₁ I₂ : RDRDDecisionInstance,
      I₁ ∈ chordalRDRDDecisionLanguage ∧ I₂ ∉ chordalRDRDDecisionLanguage :=
  ⟨yesWitnessChordalRDRD, noWitnessChordalRDRD,
    yesWitnessChordalRDRD_mem, noWitnessChordalRDRD_not_mem⟩

/-- Non-vacuity: `rdrdDecisionLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_rdrdDecisionLanguage :
    ∃ I₁ I₂ : RDRDDecisionInstance,
      I₁ ∈ rdrdDecisionLanguage ∧ I₂ ∉ rdrdDecisionLanguage :=
  ⟨yesWitnessChordalRDRD, noWitnessChordalRDRD,
    yesWitnessChordalRDRD_mem.2, noWitnessChordalRDRD_not_mem_rdrd⟩

/-! ### 2. Polynomial-Time Combinators and Unconditional $\mathrm{NP}$ Membership -/

section PolyCombinators

open Computability

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pnat [Finite αΓ] (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma ptok {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ nthUnaryToken (f x) (g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_nthUnaryToken

private lemma computableInPolyTime_rdrd_bits :
    ComputableInPolyTime encodeRDRDDecision (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
  (pfst : ComputableInPolyTime encodeRDRDDecision SimpleGraph.encodeFinGraph Prod.fst).comp
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)

private lemma computableInPolyTime_rdrd_numVertices :
    ComputableInPolyTime encodeRDRDDecision unaryUnit (fun I ↦ I.1.1) :=
  ((computableInPolyTime_rdrd_bits.comp
    (computableInPolyTime_length (id : List Bool → List Bool))).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply, id_eq]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma computableInPolyTime_rdrd_target :
    ComputableInPolyTime encodeRDRDDecision unaryUnit Prod.snd := psnd

private lemma getElem?_flatMap_const_len {α' β' : Type*} {f : α' → List β'} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α') (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_len hf as k j hj

private lemma encodeFinGraph_getD_adj (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.1 * G.1 + j.1) false =
      (let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j)) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const_len (m := G.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma length_flatMap_encodeUnaryNat_le_mul (ts : List ℕ) (B : ℕ) (hB : ∀ x ∈ ts, x ≤ B) :
    (ts.flatMap encodeUnaryNat).length ≤ ts.length * (B + 1) := by
  induction ts with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons,
      Nat.add_one_mul]
    have hx := hB x List.mem_cons_self
    have hxs := ih fun y hy ↦ hB y (List.mem_cons_of_mem x hy)
    omega

private lemma count_range_eq_card_univ_filter (m : ℕ) (P : ℕ → Bool) :
    ((List.range m).filter P).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.1 = true).card := by
  have hfr : ((List.finRange m).filter fun i ↦ P i.1).length =
      ((Finset.univ : Finset (Fin m)).filter fun i ↦ P i.1 = true).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange m).filter _)]
    congr 1; ext i; simp
  have hmap : (List.finRange m).map Fin.val = List.range m :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfr, ← hmap, List.filter_map, List.length_map]; rfl

/-- Unconditional $\mathrm{NP}$ membership of `rdrdDecisionLanguage` under `encodeRDRDDecision`. -/
theorem rdrdDecisionLanguage_inNP : Computability.InNP encodeRDRDDecision rdrdDecisionLanguage := by
  let enc := encodeProdList encodeRDRDDecision (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_rdrd_numVertices
  have hk : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) :=
    pfst.comp computableInPolyTime_rdrd_target
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hnU : ComputableInPolyTime encU unaryUnit (fun q ↦ q.1.1.1.1) := pfst.comp hn
  have hwU : ComputableInPolyTime encU (id : List Bool → List Bool) (fun q ↦ q.1.2) := pfst.comp hw
  have huU : ComputableInPolyTime encU unaryUnit Prod.snd := psnd
  have hfuU := ptok hwU huU
  have hBound := hn.forall_lt (ple hfuU (pnat 3))
  have hc1 := hn.count_lt (peq hfuU (pnat 1))
  have hc2 := hn.count_lt (peq hfuU (pnat 2))
  have hc3 := hn.count_lt (peq hfuU (pnat 3))
  have hWeight := ple (padd (padd hc1 (pmul (pnat 2) hc2)) (pmul (pnat 3) hc3)) hk
  have hbitsUV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun r ↦ SimpleGraph.encodeFinGraph r.1.1.1.1) :=
    (pfst.comp (pfst.comp pfst)).comp computableInPolyTime_rdrd_bits
  have hnUV : ComputableInPolyTime encUV unaryUnit (fun r ↦ r.1.1.1.1.1) := pfst.comp hnU
  have hwUV : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    pfst.comp hwU
  have huUV : ComputableInPolyTime encUV unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hvUV : ComputableInPolyTime encUV unaryUnit Prod.snd := psnd
  have hadjUV := pgetD hbitsUV (padd (pmul huUV hnUV) hvUV)
  have hfvUV := ptok hwUV hvUV
  have hcnt2U := hnU.count_lt (hadjUV.and (peq hfvUV (pnat 2)))
  have hex3U := hnU.exists_lt (hadjUV.and (peq hfvUV (pnat 3)))
  have hex0U := hnU.exists_lt (hadjUV.and (peq hfvUV (pnat 0)))
  have hexGe2U := hnU.exists_lt (hadjUV.and (ple (pnat 2) hfvUV))
  have hDom0 := hn.forall_lt
    ((peq hfuU (pnat 0)).not.or (((ple (pnat 2) hcnt2U).or hex3U).and hex0U))
  have hDom1 := hn.forall_lt ((peq hfuU (pnat 1)).not.or hexGe2U)
  have hV := ((hBound.and hWeight).and hDom0).and hDom1
  refine inNP_iff.mpr ⟨Polynomial.C 4 * Polynomial.X, _, hV, fun I ↦ ?_⟩
  rw [mem_rdrdDecisionLanguage_iff_exists]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨f, hf, hwf⟩
    let ts : List ℕ := (List.finRange I.1.1).map f
    let w : List Bool := ts.flatMap encodeUnaryNat
    have htok_eq : ∀ u : Fin I.1.1, nthUnaryToken w u.1 = f u := fun u ↦ by
      rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem _ _ (by simp [ts])]
      simp [ts]
    have hw_len : w.length ≤ 4 * (encodeRDRDDecision I).length := by
      have h1 := length_flatMap_encodeUnaryNat_le_mul ts 3 fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
        exact hf.le_three u
      have hts_len : ts.length = I.1.1 := by simp [ts]
      have hsq : I.1.1 ≤ I.1.1 * I.1.1 := Nat.le_mul_self I.1.1
      rw [length_encodeRDRDDecision]
      change (ts.flatMap encodeUnaryNat).length ≤ 4 * (I.1.1 * I.1.1 + I.2)
      omega
    refine ⟨w, hw_len, ⟨⟨fun u hu ↦ ?_, ?_⟩, fun u hu ↦ ?_⟩, fun u hu ↦ ?_⟩
    · rw [htok_eq ⟨u, hu⟩]; exact hf.le_three ⟨u, hu⟩
    · have hcnt (c : ℕ) :
          ((List.range I.1.1).filter (fun u ↦ decide (nthUnaryToken w u = c))).length =
            (drdLayer f c).card := by
        rw [count_range_eq_card_univ_filter]
        congr 1; ext u; simp [htok_eq u, mem_drdLayer]
      rw [hcnt 1, hcnt 2, hcnt 3, ← drdWeight_eq_card_layers hf.le_three]
      exact hwf
    · by_cases hfu0 : f ⟨u, hu⟩ = 0
      · right
        obtain ⟨v₀, hadj₀, hfv₀⟩ := hf.zero_adj_zero hfu0
        have hadj_bit : ∀ v : Fin I.1.1,
            (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v.1) false = true ↔
              I.1.2.Adj ⟨u, hu⟩ v := fun v ↦ by
          rw [encodeFinGraph_getD_adj I.1 ⟨u, hu⟩ v]; simp
        refine ⟨?_, v₀.1, v₀.2, (hadj_bit v₀).mpr hadj₀, by rw [htok_eq v₀]; exact hfv₀⟩
        rcases hf.zero_dom hfu0 with ⟨u₁, u₂, hne, ha₁, ha₂, hu₁, hu₂⟩ | ⟨v₃, ha₃, hu₃⟩
        · left
          rw [count_range_eq_card_univ_filter]
          have hmem₁ : u₁ ∈ (Finset.univ : Finset (Fin I.1.1)).filter (fun v ↦
              ((SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v.1) false &&
                decide (nthUnaryToken w v.1 = 2)) = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr
              ⟨(hadj_bit u₁).mpr ha₁, decide_eq_true ((htok_eq u₁).trans hu₁)⟩⟩
          have hmem₂ : u₂ ∈ (Finset.univ : Finset (Fin I.1.1)).filter (fun v ↦
              ((SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v.1) false &&
                decide (nthUnaryToken w v.1 = 2)) = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.and_eq_true_iff.mpr
              ⟨(hadj_bit u₂).mpr ha₂, decide_eq_true ((htok_eq u₂).trans hu₂)⟩⟩
          exact Finset.one_lt_card.mpr ⟨u₁, hmem₁, u₂, hmem₂, hne⟩
        · exact Or.inr ⟨v₃.1, v₃.2, (hadj_bit v₃).mpr ha₃, by rw [htok_eq v₃]; exact hu₃⟩
      · left; rw [htok_eq ⟨u, hu⟩]; exact hfu0
    · by_cases hfu1 : f ⟨u, hu⟩ = 1
      · right
        obtain ⟨v, hadj, hfv⟩ := hf.one_dom hfu1
        refine ⟨v.1, v.2, ?_, by rw [htok_eq v]; exact hfv⟩
        rw [encodeFinGraph_getD_adj I.1 ⟨u, hu⟩ v]; simp [hadj]
      · left; rw [htok_eq ⟨u, hu⟩]; exact hfu1
  · rintro ⟨w, _, ⟨⟨hBound, hWeight⟩, hDom0⟩, hDom1⟩
    let f : Fin I.1.1 → ℕ := fun u ↦ nthUnaryToken w u.1
    have hf3 : ∀ u, f u ≤ 3 := fun u ↦ hBound u.1 u.2
    have hadj_bit : ∀ u v : Fin I.1.1,
        (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true ↔
          I.1.2.Adj u v := fun u v ↦ by
      rw [encodeFinGraph_getD_adj I.1 u v]; simp
    refine ⟨f, ⟨⟨hf3, fun u hfu0 ↦ ?_, fun u hfu1 ↦ ?_⟩, fun u hfu0 ↦ ?_⟩, ?_⟩
    · rcases (hDom0 u.1 u.2).resolve_left (not_not_intro hfu0) with ⟨h23, _⟩
      rcases h23 with hcnt2 | ⟨v, hv, hadj, hv3⟩
      · rw [count_range_eq_card_univ_filter] at hcnt2
        obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.mp hcnt2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          decide_eq_true_eq, hadj_bit] at hu₁ hu₂
        exact Or.inl ⟨u₁, u₂, hne, hu₁.1, hu₂.1, hu₁.2, hu₂.2⟩
      · exact Or.inr ⟨⟨v, hv⟩, (hadj_bit u ⟨v, hv⟩).mp hadj, hv3⟩
    · obtain ⟨v, hv, hadj, hv2⟩ := (hDom1 u.1 u.2).resolve_left (not_not_intro hfu1)
      exact ⟨⟨v, hv⟩, (hadj_bit u ⟨v, hv⟩).mp hadj, hv2⟩
    · rcases (hDom0 u.1 u.2).resolve_left (not_not_intro hfu0) with ⟨_, v, hv, hadj, hv0⟩
      exact ⟨⟨v, hv⟩, (hadj_bit u ⟨v, hv⟩).mp hadj, hv0⟩
    · have hcnt (c : ℕ) :
          ((List.range I.1.1).filter (fun u ↦ decide (nthUnaryToken w u = c))).length =
            (drdLayer f c).card := by
        rw [count_range_eq_card_univ_filter]
        refine congrArg Finset.card ?_
        ext u; simp [f, mem_drdLayer]
      rw [drdWeight_eq_card_layers hf3, ← hcnt 1, ← hcnt 2, ← hcnt 3]
      exact hWeight

private lemma chordalInstanceLanguage_inNP :
    Computability.InNP encodeRDRDDecision {I : RDRDDecisionInstance | I.1.2.IsChordal} := by
  let enc := encodeProdList encodeRDRDDecision (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  let encIJ := encodeProdList encI unaryUnit
  let encIJK := encodeProdList encIJ unaryUnit
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_rdrd_numVertices
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd := psnd
  have hnI : ComputableInPolyTime encI unaryUnit (fun q ↦ q.1.1.1.1) := pfst.comp hn
  have hwI : ComputableInPolyTime encI (id : List Bool → List Bool) (fun q ↦ q.1.2) := pfst.comp hw
  have hiI : ComputableInPolyTime encI unaryUnit Prod.snd := psnd
  have hRange := hn.forall_lt (plt (ptok hwI hiI) hnI)
  have hnIJ : ComputableInPolyTime encIJ unaryUnit (fun r ↦ r.1.1.1.1.1) := pfst.comp hnI
  have hwIJ : ComputableInPolyTime encIJ (id : List Bool → List Bool) (fun r ↦ r.1.1.2) :=
    pfst.comp hwI
  have hiIJ : ComputableInPolyTime encIJ unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hjIJ : ComputableInPolyTime encIJ unaryUnit Prod.snd := psnd
  have hInj := hn.forall_lt
    (hnI.forall_lt ((peq hiIJ hjIJ).or (peq (ptok hwIJ hiIJ) (ptok hwIJ hjIJ)).not))
  have hbits3 : ComputableInPolyTime encIJK (id : List Bool → List Bool)
      (fun s ↦ SimpleGraph.encodeFinGraph s.1.1.1.1.1) :=
    (pfst.comp (pfst.comp (pfst.comp pfst))).comp computableInPolyTime_rdrd_bits
  have hn3 : ComputableInPolyTime encIJK unaryUnit (fun s ↦ s.1.1.1.1.1.1) := pfst.comp hnIJ
  have hw3 : ComputableInPolyTime encIJK (id : List Bool → List Bool) (fun s ↦ s.1.1.1.2) :=
    pfst.comp hwIJ
  have hi3 : ComputableInPolyTime encIJK unaryUnit (fun s ↦ s.1.1.2) := pfst.comp hiIJ
  have hj3 : ComputableInPolyTime encIJK unaryUnit (fun s ↦ s.1.2) := pfst.comp psnd
  have hk3 : ComputableInPolyTime encIJK unaryUnit Prod.snd := psnd
  have hti3 := ptok hw3 hi3
  have htj3 := ptok hw3 hj3
  have htk3 := ptok hw3 hk3
  have hadjIJ := pgetD hbits3 (padd (pmul hti3 hn3) htj3)
  have hadjIK := pgetD hbits3 (padd (pmul hti3 hn3) htk3)
  have hadjJK := pgetD hbits3 (padd (pmul htj3 hn3) htk3)
  have hPrem := ((((plt hi3 hj3).and (plt hi3 hk3)).and (peq hj3 hk3).not).and hadjIJ).and hadjIK
  have hPEO := hn.forall_lt (hnI.forall_lt (hnIJ.forall_lt (hPrem.not.or hadjJK)))
  refine inNP_iff.mpr ⟨Polynomial.X, _, (hRange.and hInj).and hPEO, fun I ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, SimpleGraph.isChordal_iff_exists_isPerfectElimination,
    Polynomial.eval_X, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  have hadj_bit : ∀ u v : Fin I.1.1,
      (SimpleGraph.encodeFinGraph I.1).getD (u.1 * I.1.1 + v.1) false = true ↔
        I.1.2.Adj u v := fun u v ↦ by
    rw [encodeFinGraph_getD_adj I.1 u v]; simp
  constructor
  · rintro ⟨σ₀, hσ₀⟩
    let eCard : Fin I.1.1 ≃ Fin (Fintype.card (Fin I.1.1)) := finCongr (Fintype.card_fin I.1.1).symm
    let σ : Fin I.1.1 ≃ Fin I.1.1 := eCard.trans σ₀
    have hσ : I.1.2.IsPerfectElimination σ := fun i j k hij hik hjk haj hak ↦
      hσ₀ (by simpa [eCard] using hij) (by simpa [eCard] using hik) (eCard.injective.ne hjk) haj hak
    let ts : List ℕ := (List.finRange I.1.1).map fun i ↦ (σ i).1
    let w : List Bool := ts.flatMap encodeUnaryNat
    have htok_eq : ∀ i : Fin I.1.1, nthUnaryToken w i.1 = (σ i).1 := fun i ↦ by
      rw [nthUnaryToken_flatMap_encodeUnaryNat, List.getD_eq_getElem _ _ (by simp [ts])]
      simp [ts]
    have hw_len : w.length ≤ (encodeRDRDDecision I).length := by
      rw [length_encodeRDRDDecision]
      rcases Nat.eq_zero_or_pos I.1.1 with hn0 | hnpos
      · have hw0 : w = [] := by simp [w, ts, hn0]
        simp [hw0]
      · have h1 := length_flatMap_encodeUnaryNat_le_mul ts (I.1.1 - 1) fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
          have := (σ i).2; omega
        have hts_len : ts.length = I.1.1 := by simp [ts]
        have hsub : I.1.1 - 1 + 1 = I.1.1 := Nat.sub_add_cancel hnpos
        rw [hts_len, hsub] at h1
        change (ts.flatMap encodeUnaryNat).length ≤ I.1.1 * I.1.1 + I.2
        omega
    refine ⟨w, hw_len, ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩, fun i hi j hj k hk ↦ ?_⟩
    · rw [htok_eq ⟨i, hi⟩]; exact (σ ⟨i, hi⟩).2
    · by_cases hij : i = j
      · exact Or.inl hij
      · right
        rw [htok_eq ⟨i, hi⟩, htok_eq ⟨j, hj⟩]
        exact Fin.val_ne_of_ne (σ.injective.ne (Fin.ne_of_val_ne hij))
    · by_cases hprem :
          (((i < j ∧ i < k) ∧ ¬j = k) ∧
            (SimpleGraph.encodeFinGraph I.1).getD
              (nthUnaryToken w i * I.1.1 + nthUnaryToken w j) false = true) ∧
            (SimpleGraph.encodeFinGraph I.1).getD
              (nthUnaryToken w i * I.1.1 + nthUnaryToken w k) false = true
      · right
        rcases hprem with ⟨⟨⟨⟨hij, hik⟩, hjk⟩, haj⟩, hak⟩
        rw [htok_eq ⟨i, hi⟩, htok_eq ⟨j, hj⟩] at haj
        rw [htok_eq ⟨i, hi⟩, htok_eq ⟨k, hk⟩] at hak
        rw [htok_eq ⟨j, hj⟩, htok_eq ⟨k, hk⟩]
        exact (hadj_bit (σ ⟨j, hj⟩) (σ ⟨k, hk⟩)).mpr
          (hσ (Fin.mk_lt_mk.mpr hij) (Fin.mk_lt_mk.mpr hik) (Fin.ne_of_val_ne hjk)
            ((hadj_bit (σ ⟨i, hi⟩) (σ ⟨j, hj⟩)).mp haj)
            ((hadj_bit (σ ⟨i, hi⟩) (σ ⟨k, hk⟩)).mp hak))
      · left
        simpa [Bool.and_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] using hprem
  · rintro ⟨w, _, ⟨hRange, hInj⟩, hPEO⟩
    let f : Fin I.1.1 → Fin I.1.1 := fun i ↦ ⟨nthUnaryToken w i.1, hRange i.1 i.2⟩
    have hinj : Function.Injective f := fun i j hij ↦ by
      rcases hInj i.1 i.2 j.1 j.2 with heq | hne
      · exact Fin.ext heq
      · exact absurd (congrArg Fin.val hij) hne
    let σ : Fin I.1.1 ≃ Fin I.1.1 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    let eCard : Fin (Fintype.card (Fin I.1.1)) ≃ Fin I.1.1 := finCongr (Fintype.card_fin I.1.1)
    refine ⟨eCard.trans σ, fun i j k hij hik hjk haj hak ↦ ?_⟩
    have hij' : (eCard i).1 < (eCard j).1 := by simpa [eCard] using hij
    have hik' : (eCard i).1 < (eCard k).1 := by simpa [eCard] using hik
    have hjk' : (eCard j).1 ≠ (eCard k).1 := Fin.val_ne_of_ne (eCard.injective.ne hjk)
    have haj_b : (SimpleGraph.encodeFinGraph I.1).getD
        (nthUnaryToken w (eCard i).1 * I.1.1 + nthUnaryToken w (eCard j).1) false = true :=
      (hadj_bit (σ (eCard i)) (σ (eCard j))).mpr haj
    have hak_b : (SimpleGraph.encodeFinGraph I.1).getD
        (nthUnaryToken w (eCard i).1 * I.1.1 + nthUnaryToken w (eCard k).1) false = true :=
      (hadj_bit (σ (eCard i)) (σ (eCard k))).mpr hak
    rcases hPEO (eCard i).1 (eCard i).2 (eCard j).1 (eCard j).2 (eCard k).1 (eCard k).2 with
      hneg | hjk_b
    · simp only [Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
        decide_eq_true_eq] at hneg
      rcases hneg with (((h1 | h2) | h3) | h4) | h5
      · exact absurd hij' h1
      · exact absurd hik' h2
      · exact absurd h3 hjk'
      · rw [haj_b] at h4; cases h4
      · rw [hak_b] at h5; cases h5
    · exact (hadj_bit (σ (eCard j)) (σ (eCard k))).mp hjk_b

/-- Unconditional $\mathrm{NP}$ membership of `chordalRDRDDecisionLanguage` under
`encodeRDRDDecision`. -/
theorem chordalRDRDDecisionLanguage_inNP :
    Computability.InNP encodeRDRDDecision chordalRDRDDecisionLanguage :=
  chordalInstanceLanguage_inNP.inter rdrdDecisionLanguage_inNP

end PolyCombinators

/-! ### 3. Chordal Graph Reduction from Exact-3-Cover (`X3C`) -/

/-- Order $2|X| + 2|\mathcal{C}| + 5$ of the chordal reduction graph `x3cChordalGraph I`. -/
abbrev x3cOrder (I : Computability.ExactThreeCoverInstance) : ℕ :=
  2 * I.numElts + 2 * I.triples.length + 5

/-- Directed upper-triangular adjacency predicate for `x3cChordalGraph`: `(u, v)` is an edge
with `u < v` in the canonical perfect elimination ordering. -/
def x3cEdgeLtBool (I : Computability.ExactThreeCoverInstance) (u v : ℕ) : Bool :=
  let n := I.numElts
  let t := I.triples.length
  (decide (u < n) && decide (v = n + u)) ||
  (decide (n ≤ u) && decide (u < 2 * n) &&
    decide (2 * n + 5 ≤ v) && decide (v < 2 * n + 2 * t + 5) &&
    (let i := u - n
     let j := if v < 2 * n + 5 + t then v - (2 * n + 5) else v - (2 * n + 5 + t)
     decide (i = Computability.tripleA1 I j) ||
       decide (i = Computability.tripleA2 I j) ||
       decide (i = Computability.tripleA3 I j))) ||
  (decide (u = 2 * n) && (decide (v = 2 * n + 1) || decide (v = 2 * n + 4))) ||
  (decide (u = 2 * n + 1) && decide (v = 2 * n + 4)) ||
  (decide (u = 2 * n + 2) && (decide (v = 2 * n + 3) || decide (v = 2 * n + 4))) ||
  (decide (u = 2 * n + 3) && decide (v = 2 * n + 4)) ||
  (decide (2 * n + 4 ≤ u) && decide (u < v) && decide (v < 2 * n + 2 * t + 5))

/-- Unfolding equation for `x3cEdgeLtBool`. -/
lemma x3cEdgeLtBool_def (I : Computability.ExactThreeCoverInstance) (u v : ℕ) :
    x3cEdgeLtBool I u v =
      (let n := I.numElts
       let t := I.triples.length
       (decide (u < n) && decide (v = n + u)) ||
       (decide (n ≤ u) && decide (u < 2 * n) &&
         decide (2 * n + 5 ≤ v) && decide (v < 2 * n + 2 * t + 5) &&
         (let i := u - n
          let j := if v < 2 * n + 5 + t then v - (2 * n + 5) else v - (2 * n + 5 + t)
          decide (i = Computability.tripleA1 I j) ||
            decide (i = Computability.tripleA2 I j) ||
            decide (i = Computability.tripleA3 I j))) ||
       (decide (u = 2 * n) && (decide (v = 2 * n + 1) || decide (v = 2 * n + 4))) ||
       (decide (u = 2 * n + 1) && decide (v = 2 * n + 4)) ||
       (decide (u = 2 * n + 2) && (decide (v = 2 * n + 3) || decide (v = 2 * n + 4))) ||
       (decide (u = 2 * n + 3) && decide (v = 2 * n + 4)) ||
       (decide (2 * n + 4 ≤ u) && decide (u < v) && decide (v < 2 * n + 2 * t + 5))) := rfl

private lemma x3cEdgeLtBool_lt {I : Computability.ExactThreeCoverInstance} {u v : ℕ}
    (h : x3cEdgeLtBool I u v = true) : u < v := by
  dsimp only [x3cEdgeLtBool] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) <;> omega

private lemma x3cEdgeLtBool_eq_false_of_le {I : Computability.ExactThreeCoverInstance} {u v : ℕ}
    (hle : v ≤ u) : x3cEdgeLtBool I u v = false := by
  rcases h : x3cEdgeLtBool I u v with _ | _
  · rfl
  · exact absurd (x3cEdgeLtBool_lt h) (by omega)

/-- The chordal graph of order $2|X| + 2|\mathcal{C}| + 5$ associated with an `X3C` instance `I`,
ordered so that the identity permutation is a perfect elimination ordering:
- `[0, n)`: pendant leaves $y_i$ attached to $x_i$;
- `[n, 2n)`: ground-element vertices $x_i$;
- `2n .. 2n + 3`: triangle gadget vertices $z_1, z_2, z_3, z_4$;
- `2n + 4`: hub vertex $z$;
- `[2n + 5, 2n + 5 + t)` and `[2n + 5 + t, 2n + 2t + 5)`: twin clause clique
  $B = \{c_1, \dots, c_t, c'_1, \dots, c'_t\}$. -/
def x3cChordalGraph (I : Computability.ExactThreeCoverInstance) :
    SimpleGraph (Fin (2 * I.numElts + 2 * I.triples.length + 5)) where
  Adj u v :=
    (x3cEdgeLtBool I u.1 v.1 || x3cEdgeLtBool I v.1 u.1) = true
  symm := ⟨fun _ _ h ↦ by rw [Bool.or_comm]; exact h⟩
  loopless := ⟨fun u h ↦ by
    rcases Bool.or_eq_true_iff.mp h with h1 | h1 <;>
      exact Nat.lt_irrefl u.1 (x3cEdgeLtBool_lt h1)⟩

/-- Adjacency characterization for `x3cChordalGraph`. -/
@[simp, grind =]
lemma x3cChordalGraph_adj (I : Computability.ExactThreeCoverInstance)
    (u v : Fin (2 * I.numElts + 2 * I.triples.length + 5)) :
    (x3cChordalGraph I).Adj u v ↔
      x3cEdgeLtBool I u.1 v.1 = true ∨ x3cEdgeLtBool I v.1 u.1 = true :=
  Bool.or_eq_true_iff

/-- For every `X3C` instance `I`, `x3cChordalGraph I` is chordal (witnessed by the identity
perfect elimination ordering). -/
theorem isChordal_x3cChordalGraph (I : Computability.ExactThreeCoverInstance) :
    (x3cChordalGraph I).IsChordal := by
  rw [SimpleGraph.isChordal_iff_exists_isPerfectElimination]
  let N := 2 * I.numElts + 2 * I.triples.length + 5
  let σ : Fin (Fintype.card (Fin N)) ≃ Fin N := finCongr (Fintype.card_fin N)
  refine ⟨σ, fun i j k hij hik hjk haj hak ↦ ?_⟩
  have hij' : (σ i).1 < (σ j).1 := by simpa [σ] using hij
  have hik' : (σ i).1 < (σ k).1 := by simpa [σ] using hik
  have hjk' : (σ j).1 ≠ (σ k).1 := Fin.val_ne_of_ne (σ.injective.ne hjk)
  have haj' : x3cEdgeLtBool I (σ i).1 (σ j).1 = true := by
    rcases (x3cChordalGraph_adj I (σ i) (σ j)).mp haj with h | h
    · exact h
    · exact absurd (x3cEdgeLtBool_lt h) (by omega)
  have hak' : x3cEdgeLtBool I (σ i).1 (σ k).1 = true := by
    rcases (x3cChordalGraph_adj I (σ i) (σ k)).mp hak with h | h
    · exact h
    · exact absurd (x3cEdgeLtBool_lt h) (by omega)
  have hclique : ∀ {a b : Fin N}, 2 * I.numElts + 4 ≤ a.1 → a.1 < b.1 →
      (x3cChordalGraph I).Adj a b := fun {a b} ha hab ↦ by
    rw [x3cChordalGraph_adj]; left
    dsimp only [x3cEdgeLtBool]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact Or.inr ⟨⟨ha, hab⟩, b.2⟩
  dsimp only [x3cEdgeLtBool] at haj' hak'
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at haj' hak'
  rcases Nat.lt_or_ge (σ i).1 I.numElts with hiY | hiGeN
  · have hj_eq : (σ j).1 = I.numElts + (σ i).1 := by
      rcases haj' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
    have hk_eq : (σ k).1 = I.numElts + (σ i).1 := by
      rcases hak' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
    omega
  · rcases Nat.lt_or_ge (σ i).1 (2 * I.numElts) with hiX | hiGe2N
    · have hjB : 2 * I.numElts + 5 ≤ (σ j).1 := by
        rcases haj' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
      have hkB : 2 * I.numElts + 5 ≤ (σ k).1 := by
        rcases hak' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
      rcases Nat.lt_or_gt_of_ne hjk' with hlt | hgt
      · exact hclique (by omega) hlt
      · exact (hclique (by omega) hgt).symm
    · rcases (by omega : (σ i).1 = 2 * I.numElts ∨ (σ i).1 = 2 * I.numElts + 1 ∨
          (σ i).1 = 2 * I.numElts + 2 ∨ (σ i).1 = 2 * I.numElts + 3 ∨
          2 * I.numElts + 4 ≤ (σ i).1) with h0 | h1 | h2 | h3 | h4
      · have hj0 : (σ j).1 = 2 * I.numElts + 1 ∨ (σ j).1 = 2 * I.numElts + 4 := by
          rcases haj' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
        have hk0 : (σ k).1 = 2 * I.numElts + 1 ∨ (σ k).1 = 2 * I.numElts + 4 := by
          rcases hak' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
        have hz12 : ∀ a b : Fin N, a.1 = 2 * I.numElts + 1 → b.1 = 2 * I.numElts + 4 →
            (x3cChordalGraph I).Adj a b := fun a b ha hb ↦ by
          rw [x3cChordalGraph_adj]; left; dsimp only [x3cEdgeLtBool]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ha, hb⟩)))
        rcases hj0 with hj1 | hj4 <;> rcases hk0 with hk1 | hk4
        · exact absurd (hj1.trans hk1.symm) hjk'
        · exact hz12 _ _ hj1 hk4
        · exact (hz12 _ _ hk1 hj4).symm
        · exact absurd (hj4.trans hk4.symm) hjk'
      · have hj1 : (σ j).1 = 2 * I.numElts + 4 := by
          rcases haj' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
        have hk1 : (σ k).1 = 2 * I.numElts + 4 := by
          rcases hak' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
        omega
      · have hj2 : (σ j).1 = 2 * I.numElts + 3 ∨ (σ j).1 = 2 * I.numElts + 4 := by
          rcases haj' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
        have hk2 : (σ k).1 = 2 * I.numElts + 3 ∨ (σ k).1 = 2 * I.numElts + 4 := by
          rcases hak' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
        have hz34 : ∀ a b : Fin N, a.1 = 2 * I.numElts + 3 → b.1 = 2 * I.numElts + 4 →
            (x3cChordalGraph I).Adj a b := fun a b ha hb ↦ by
          rw [x3cChordalGraph_adj]; left; dsimp only [x3cEdgeLtBool]
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact Or.inl (Or.inr ⟨ha, hb⟩)
        rcases hj2 with hj3 | hj4 <;> rcases hk2 with hk3 | hk4
        · exact absurd (hj3.trans hk3.symm) hjk'
        · exact hz34 _ _ hj3 hk4
        · exact (hz34 _ _ hk3 hj4).symm
        · exact absurd (hj4.trans hk4.symm) hjk'
      · have hj3 : (σ j).1 = 2 * I.numElts + 4 := by
          rcases haj' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
        have hk3 : (σ k).1 = 2 * I.numElts + 4 := by
          rcases hak' with ((((((h | h) | h) | h) | h) | h) | h) <;> omega
        omega
      · rcases Nat.lt_or_gt_of_ne hjk' with hlt | hgt
        · exact hclique (by omega) hlt
        · exact (hclique (by omega) hgt).symm

/-- Total polynomial-time reduction mapping any `I : ExactThreeCoverInstance` to an instance of
`chordalRDRDDecisionLanguage`: well-formed instances map to
`(⟨2 * I.numElts + 2 * I.triples.length + 5, x3cChordalGraph I⟩, 8 * (I.numElts / 3) + 3)`, and
malformed instances map to the fixed chordal no-instance `(⟨1, ⊥⟩, 0)`. -/
def exactThreeCoverToChordalRDRD
    (I : Computability.ExactThreeCoverInstance) : RDRDDecisionInstance :=
  if I.IsWellFormed then
    (⟨2 * I.numElts + 2 * I.triples.length + 5, x3cChordalGraph I⟩, 8 * (I.numElts / 3) + 3)
  else (⟨1, ⊥⟩, 0)

/-- Unfolding equation for `exactThreeCoverToChordalRDRD`. -/
lemma exactThreeCoverToChordalRDRD_def (I : Computability.ExactThreeCoverInstance) :
    exactThreeCoverToChordalRDRD I =
      if I.IsWellFormed then
        (⟨2 * I.numElts + 2 * I.triples.length + 5, x3cChordalGraph I⟩, 8 * (I.numElts / 3) + 3)
      else (⟨1, ⊥⟩, 0) := rfl

/-- For every `I : ExactThreeCoverInstance`, `(exactThreeCoverToChordalRDRD I).1.2` is chordal. -/
theorem isChordal_exactThreeCoverToChordalRDRD (I : Computability.ExactThreeCoverInstance) :
    (exactThreeCoverToChordalRDRD I).1.2.IsChordal := by
  by_cases hI : I.IsWellFormed
  · rw [show exactThreeCoverToChordalRDRD I =
      (⟨2 * I.numElts + 2 * I.triples.length + 5, x3cChordalGraph I⟩, 8 * (I.numElts / 3) + 3)
      from ite_eq_left hI]
    exact isChordal_x3cChordalGraph I
  · rw [show exactThreeCoverToChordalRDRD I = (⟨1, ⊥⟩, 0) from ite_eq_right hI]
    exact SimpleGraph.isChordal_bot

/-- Leaf vertex $y_i$ in `x3cChordalGraph I` for ground element $i \in [n]$. -/
def yVert (I : Computability.ExactThreeCoverInstance) (i : Fin I.numElts) :
    Fin (x3cOrder I) := ⟨i.1, by dsimp [x3cOrder]; have := i.2; omega⟩

/-- Underlying index of `yVert I i`. -/
@[simp, grind =]
lemma val_yVert (I : Computability.ExactThreeCoverInstance) (i : Fin I.numElts) :
    (yVert I i).1 = i.1 := rfl

/-- Ground-element vertex $x_i$ in `x3cChordalGraph I` for $i \in [n]$. -/
def xVert (I : Computability.ExactThreeCoverInstance) (i : Fin I.numElts) :
    Fin (x3cOrder I) := ⟨I.numElts + i.1, by dsimp [x3cOrder]; have := i.2; omega⟩

/-- Underlying index of `xVert I i`. -/
@[simp, grind =]
lemma val_xVert (I : Computability.ExactThreeCoverInstance) (i : Fin I.numElts) :
    (xVert I i).1 = I.numElts + i.1 := rfl

/-- First triangle-gadget vertex $z_1$ in `x3cChordalGraph I`. -/
def z1Vert (I : Computability.ExactThreeCoverInstance) : Fin (x3cOrder I) :=
  ⟨2 * I.numElts, by dsimp [x3cOrder]; omega⟩

/-- Underlying index of `z1Vert I`. -/
@[simp, grind =]
lemma val_z1Vert (I : Computability.ExactThreeCoverInstance) :
    (z1Vert I).1 = 2 * I.numElts := rfl

/-- Second triangle-gadget vertex $z_2$ in `x3cChordalGraph I`. -/
def z2Vert (I : Computability.ExactThreeCoverInstance) : Fin (x3cOrder I) :=
  ⟨2 * I.numElts + 1, by dsimp [x3cOrder]; omega⟩

/-- Underlying index of `z2Vert I`. -/
@[simp, grind =]
lemma val_z2Vert (I : Computability.ExactThreeCoverInstance) :
    (z2Vert I).1 = 2 * I.numElts + 1 := rfl

/-- Third triangle-gadget vertex $z_3$ in `x3cChordalGraph I`. -/
def z3Vert (I : Computability.ExactThreeCoverInstance) : Fin (x3cOrder I) :=
  ⟨2 * I.numElts + 2, by dsimp [x3cOrder]; omega⟩

/-- Underlying index of `z3Vert I`. -/
@[simp, grind =]
lemma val_z3Vert (I : Computability.ExactThreeCoverInstance) :
    (z3Vert I).1 = 2 * I.numElts + 2 := rfl

/-- Fourth triangle-gadget vertex $z_4$ in `x3cChordalGraph I`. -/
def z4Vert (I : Computability.ExactThreeCoverInstance) : Fin (x3cOrder I) :=
  ⟨2 * I.numElts + 3, by dsimp [x3cOrder]; omega⟩

/-- Underlying index of `z4Vert I`. -/
@[simp, grind =]
lemma val_z4Vert (I : Computability.ExactThreeCoverInstance) :
    (z4Vert I).1 = 2 * I.numElts + 3 := rfl

/-- Hub vertex $z$ in `x3cChordalGraph I`. -/
def zVert (I : Computability.ExactThreeCoverInstance) : Fin (x3cOrder I) :=
  ⟨2 * I.numElts + 4, by dsimp [x3cOrder]; omega⟩

/-- Underlying index of `zVert I`. -/
@[simp, grind =]
lemma val_zVert (I : Computability.ExactThreeCoverInstance) :
    (zVert I).1 = 2 * I.numElts + 4 := rfl

/-- First twin clause vertex $c_j$ in `x3cChordalGraph I` for triple $j \in [t]$. -/
def cVert (I : Computability.ExactThreeCoverInstance) (j : Fin I.triples.length) :
    Fin (x3cOrder I) := ⟨2 * I.numElts + 5 + j.1, by dsimp [x3cOrder]; have := j.2; omega⟩

/-- Underlying index of `cVert I j`. -/
@[simp, grind =]
lemma val_cVert (I : Computability.ExactThreeCoverInstance) (j : Fin I.triples.length) :
    (cVert I j).1 = 2 * I.numElts + 5 + j.1 := rfl

/-- Second twin clause vertex $c'_j$ in `x3cChordalGraph I` for triple $j \in [t]$. -/
def c'Vert (I : Computability.ExactThreeCoverInstance) (j : Fin I.triples.length) :
    Fin (x3cOrder I) :=
  ⟨2 * I.numElts + 5 + I.triples.length + j.1, by dsimp [x3cOrder]; have := j.2; omega⟩

/-- Underlying index of `c'Vert I j`. -/
@[simp, grind =]
lemma val_c'Vert (I : Computability.ExactThreeCoverInstance) (j : Fin I.triples.length) :
    (c'Vert I j).1 = 2 * I.numElts + 5 + I.triples.length + j.1 := rfl

/-- Exhaustive block decomposition of vertices of `x3cChordalGraph I`. -/
lemma x3cVert_cases {I : Computability.ExactThreeCoverInstance} (v : Fin (x3cOrder I)) :
    (∃ i : Fin I.numElts, v = yVert I i) ∨
    (∃ i : Fin I.numElts, v = xVert I i) ∨
    v = z1Vert I ∨ v = z2Vert I ∨ v = z3Vert I ∨ v = z4Vert I ∨ v = zVert I ∨
    (∃ j : Fin I.triples.length, v = cVert I j) ∨
    (∃ j : Fin I.triples.length, v = c'Vert I j) := by
  have hv : v.1 < 2 * I.numElts + 2 * I.triples.length + 5 := v.2
  rcases Nat.lt_or_ge v.1 I.numElts with h1 | h1
  · exact Or.inl ⟨⟨v.1, h1⟩, Fin.ext rfl⟩
  · rcases Nat.lt_or_ge v.1 (2 * I.numElts) with h2 | h2
    · exact Or.inr (Or.inl ⟨⟨v.1 - I.numElts, by omega⟩, Fin.ext (by dsimp [xVert]; omega)⟩)
    · rcases (by omega : v.1 = 2 * I.numElts ∨ v.1 = 2 * I.numElts + 1 ∨
          v.1 = 2 * I.numElts + 2 ∨ v.1 = 2 * I.numElts + 3 ∨ v.1 = 2 * I.numElts + 4 ∨
          (2 * I.numElts + 5 ≤ v.1 ∧ v.1 < 2 * I.numElts + 5 + I.triples.length) ∨
          2 * I.numElts + 5 + I.triples.length ≤ v.1) with
        hz1 | hz2 | hz3 | hz4 | hz | hc | hc'
      · exact Or.inr (Or.inr (Or.inl (Fin.ext hz1)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hz2))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hz3)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hz4))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext hz)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨⟨v.1 - (2 * I.numElts + 5), by omega⟩, Fin.ext (by dsimp [cVert]; omega)⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨⟨v.1 - (2 * I.numElts + 5 + I.triples.length), by omega⟩,
            Fin.ext (by dsimp [c'Vert]; omega)⟩)))))))

/-- Block sum decomposition of `drdWeight f` on `x3cChordalGraph I`. -/
lemma drdWeight_x3c (I : Computability.ExactThreeCoverInstance)
    (f : Fin (x3cOrder I) → ℕ) :
    drdWeight f =
      (∑ i : Fin I.numElts, f (yVert I i)) +
      (∑ i : Fin I.numElts, f (xVert I i)) +
      (f (z1Vert I) + f (z2Vert I) + f (z3Vert I) + f (z4Vert I) + f (zVert I)) +
      (∑ j : Fin I.triples.length, f (cVert I j)) +
      (∑ j : Fin I.triples.length, f (c'Vert I j)) := by
  let g : ℕ → ℕ := fun k ↦ if hk : k < x3cOrder I then f ⟨k, hk⟩ else 0
  have hfg : drdWeight f = ∑ k ∈ Finset.range (x3cOrder I), g k := by
    rw [drdWeight_def, ← Fin.sum_univ_eq_sum_range g]
    exact Finset.sum_congr rfl fun u _ ↦ by
      change f u = dite (u.1 < x3cOrder I) (fun hk ↦ f ⟨u.1, hk⟩) (fun _ ↦ 0)
      rw [dite_eq_left u.2]
  rw [hfg, show x3cOrder I =
    I.numElts + I.numElts + 5 + I.triples.length + I.triples.length by dsimp [x3cOrder]; omega]
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add]
  have hy : ∑ k ∈ Finset.range I.numElts, g k = ∑ i : Fin I.numElts, f (yVert I i) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hlt : i.1 < x3cOrder I := by dsimp [x3cOrder]; have := i.2; omega
      exact dite_eq_left hlt
  have hx : ∑ k ∈ Finset.range I.numElts, g (I.numElts + k) =
      ∑ i : Fin I.numElts, f (xVert I i) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (I.numElts + k))]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hlt : I.numElts + i.1 < x3cOrder I := by dsimp [x3cOrder]; have := i.2; omega
      exact dite_eq_left hlt
  have hz : ∑ k ∈ Finset.range 5, g (I.numElts + I.numElts + k) =
      f (z1Vert I) + f (z2Vert I) + f (z3Vert I) + f (z4Vert I) + f (zVert I) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 : I.numElts + I.numElts + 0 = 2 * I.numElts := by omega
    have h1 : I.numElts + I.numElts + 1 = 2 * I.numElts + 1 := by omega
    have h2 : I.numElts + I.numElts + 2 = 2 * I.numElts + 2 := by omega
    have h3 : I.numElts + I.numElts + 3 = 2 * I.numElts + 3 := by omega
    have h4 : I.numElts + I.numElts + 4 = 2 * I.numElts + 4 := by omega
    have hl0 : 2 * I.numElts < x3cOrder I := by dsimp [x3cOrder]; omega
    have hl1 : 2 * I.numElts + 1 < x3cOrder I := by dsimp [x3cOrder]; omega
    have hl2 : 2 * I.numElts + 2 < x3cOrder I := by dsimp [x3cOrder]; omega
    have hl3 : 2 * I.numElts + 3 < x3cOrder I := by dsimp [x3cOrder]; omega
    have hl4 : 2 * I.numElts + 4 < x3cOrder I := by dsimp [x3cOrder]; omega
    simp only [h0, h1, h2, h3, h4, g, dite_eq_left hl0, dite_eq_left hl1, dite_eq_left hl2,
      dite_eq_left hl3, dite_eq_left hl4]
    rfl
  have hc : ∑ k ∈ Finset.range I.triples.length, g (I.numElts + I.numElts + 5 + k) =
      ∑ j : Fin I.triples.length, f (cVert I j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ g (I.numElts + I.numElts + 5 + k))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have heq : I.numElts + I.numElts + 5 + j.1 = 2 * I.numElts + 5 + j.1 := by omega
      have hlt : 2 * I.numElts + 5 + j.1 < x3cOrder I := by dsimp [x3cOrder]; have := j.2; omega
      rw [heq]; exact dite_eq_left hlt
  have hc' : ∑ k ∈ Finset.range I.triples.length,
        g (I.numElts + I.numElts + 5 + I.triples.length + k) =
      ∑ j : Fin I.triples.length, f (c'Vert I j) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ g (I.numElts + I.numElts + 5 + I.triples.length + k))]
    exact Finset.sum_congr rfl fun j _ ↦ by
      have heq : I.numElts + I.numElts + 5 + I.triples.length + j.1 =
        2 * I.numElts + 5 + I.triples.length + j.1 := by omega
      have hlt : 2 * I.numElts + 5 + I.triples.length + j.1 < x3cOrder I := by
        dsimp [x3cOrder]; have := j.2; omega
      rw [heq]; exact dite_eq_left hlt
  rw [hy, hx, hz, hc, hc']

/-- Neighborhood characterization of the pendant leaf $y_i$ in `x3cChordalGraph I`. -/
lemma adj_yVert_iff {I : Computability.ExactThreeCoverInstance} (i : Fin I.numElts)
    (w : Fin (x3cOrder I)) :
    (x3cChordalGraph I).Adj (yVert I i) w ↔ w = xVert I i := by
  rw [x3cChordalGraph_adj]
  dsimp only [yVert, xVert, x3cEdgeLtBool]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  have hi := i.2; have hw := w.2
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | ((((((h | h) | h) | h) | h) | h) | h)) <;> omega
  · intro hw_eq; left; left; left; left; left; left; left; exact ⟨hi, hw_eq⟩

/-- Adjacency between $x_i$ and $c_j$ in `x3cChordalGraph I` holds iff $i \in C_j$. -/
lemma adj_xVert_cVert_iff {I : Computability.ExactThreeCoverInstance}
    (i : Fin I.numElts) (j : Fin I.triples.length) :
    (x3cChordalGraph I).Adj (xVert I i) (cVert I j) ↔
      i ∈ (I.triples[j.1]'j.2).toFinset I.numElts := by
  have hi := i.2; have hj := j.2
  rw [x3cChordalGraph_adj,
    x3cEdgeLtBool_eq_false_of_le (u := (cVert I j).1) (v := (xVert I i).1)
      (by dsimp [xVert, cVert]; omega)]
  have hsub1 : I.numElts + i.1 - I.numElts = i.1 := by omega
  have hlt_c : 2 * I.numElts + 5 + j.1 < 2 * I.numElts + 5 + I.triples.length := by omega
  have hsub2 : 2 * I.numElts + 5 + j.1 - (2 * I.numElts + 5) = j.1 := by omega
  dsimp only [x3cEdgeLtBool, xVert, cVert]
  simp only [Bool.false_eq_true, or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Computability.ExactThreeCoverTriple.mem_toFinset_iff]
  constructor
  · rintro ((((((h | ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hmem⟩) | h) | h) | h) | h) | h) <;> try omega
    rw [hsub1, ite_eq_left hlt_c, hsub2, Computability.tripleA1_of_lt hj,
      Computability.tripleA2_of_lt hj, Computability.tripleA3_of_lt hj] at hmem
    exact or_assoc.mp hmem
  · intro hmem
    left; left; left; left; left; right
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
    rw [hsub1, ite_eq_left hlt_c, hsub2, Computability.tripleA1_of_lt hj,
      Computability.tripleA2_of_lt hj, Computability.tripleA3_of_lt hj]
    exact or_assoc.mpr hmem

/-- Adjacency between $x_i$ and $c'_j$ in `x3cChordalGraph I` holds iff $i \in C_j$. -/
lemma adj_xVert_c'Vert_iff {I : Computability.ExactThreeCoverInstance}
    (i : Fin I.numElts) (j : Fin I.triples.length) :
    (x3cChordalGraph I).Adj (xVert I i) (c'Vert I j) ↔
      i ∈ (I.triples[j.1]'j.2).toFinset I.numElts := by
  have hi := i.2; have hj := j.2
  rw [x3cChordalGraph_adj,
    x3cEdgeLtBool_eq_false_of_le (u := (c'Vert I j).1) (v := (xVert I i).1)
      (by dsimp [xVert, c'Vert]; omega)]
  have hsub1 : I.numElts + i.1 - I.numElts = i.1 := by omega
  have hnlt_c : ¬ (2 * I.numElts + 5 + I.triples.length + j.1 <
      2 * I.numElts + 5 + I.triples.length) := by omega
  have hsub2 : 2 * I.numElts + 5 + I.triples.length + j.1 -
      (2 * I.numElts + 5 + I.triples.length) = j.1 := by omega
  dsimp only [x3cEdgeLtBool, xVert, c'Vert]
  simp only [Bool.false_eq_true, or_false, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Computability.ExactThreeCoverTriple.mem_toFinset_iff]
  constructor
  · rintro ((((((h | ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hmem⟩) | h) | h) | h) | h) | h) <;> try omega
    rw [hsub1, ite_eq_right hnlt_c, hsub2, Computability.tripleA1_of_lt hj,
      Computability.tripleA2_of_lt hj, Computability.tripleA3_of_lt hj] at hmem
    exact or_assoc.mp hmem
  · intro hmem
    left; left; left; left; left; right
    refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
    rw [hsub1, ite_eq_right hnlt_c, hsub2, Computability.tripleA1_of_lt hj,
      Computability.tripleA2_of_lt hj, Computability.tripleA3_of_lt hj]
    exact or_assoc.mpr hmem

/-- Complete neighborhood characterization of $x_i$ in `x3cChordalGraph I`. -/
lemma adj_xVert_iff {I : Computability.ExactThreeCoverInstance}
    (i : Fin I.numElts) (w : Fin (x3cOrder I)) :
    (x3cChordalGraph I).Adj (xVert I i) w ↔
      w = yVert I i ∨
      ∃ j : Fin I.triples.length, (w = cVert I j ∨ w = c'Vert I j) ∧
        i ∈ (I.triples[j.1]'j.2).toFinset I.numElts := by
  rcases x3cVert_cases w with ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
    ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [(x3cChordalGraph I).adj_comm, adj_yVert_iff]
    simp only [yVert, xVert, Fin.ext_iff]
    refine ⟨fun h ↦ Or.inl (by omega), fun h ↦ ?_⟩
    rcases h with h | ⟨j, h, _⟩
    · omega
    · rcases h with h | h <;> [dsimp [cVert] at h; dsimp [c'Vert] at h] <;> omega
  · constructor
    · intro hadj
      rw [x3cChordalGraph_adj] at hadj
      dsimp only [xVert, x3cEdgeLtBool] at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
      rcases hadj with ((((((h | h) | h) | h) | h) | h) | h) |
        ((((((h | h) | h) | h) | h) | h) | h) <;> omega
    · rintro (h | ⟨j, h | h, _⟩) <;>
        [dsimp [xVert, yVert] at h; dsimp [xVert, cVert] at h; dsimp [xVert, c'Vert] at h] <;>
        have := congrArg Fin.val h <;> dsimp at this <;> omega
  · constructor
    · intro hadj; rw [x3cChordalGraph_adj] at hadj
      dsimp only [xVert, z1Vert, x3cEdgeLtBool] at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
      have := i.2
      rcases hadj with ((((((h | h) | h) | h) | h) | h) | h) |
        ((((((h | h) | h) | h) | h) | h) | h) <;> omega
    · rintro (h | ⟨j, h | h, _⟩) <;> have := congrArg Fin.val h <;>
        dsimp [z1Vert, yVert, cVert, c'Vert] at this <;> omega
  · constructor
    · intro hadj; rw [x3cChordalGraph_adj] at hadj
      dsimp only [xVert, z2Vert, x3cEdgeLtBool] at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
      have := i.2
      rcases hadj with ((((((h | h) | h) | h) | h) | h) | h) |
        ((((((h | h) | h) | h) | h) | h) | h) <;> omega
    · rintro (h | ⟨j, h | h, _⟩) <;> have := congrArg Fin.val h <;>
        dsimp [z2Vert, yVert, cVert, c'Vert] at this <;> omega
  · constructor
    · intro hadj; rw [x3cChordalGraph_adj] at hadj
      dsimp only [xVert, z3Vert, x3cEdgeLtBool] at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
      have := i.2
      rcases hadj with ((((((h | h) | h) | h) | h) | h) | h) |
        ((((((h | h) | h) | h) | h) | h) | h) <;> omega
    · rintro (h | ⟨j, h | h, _⟩) <;> have := congrArg Fin.val h <;>
        dsimp [z3Vert, yVert, cVert, c'Vert] at this <;> omega
  · constructor
    · intro hadj; rw [x3cChordalGraph_adj] at hadj
      dsimp only [xVert, z4Vert, x3cEdgeLtBool] at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
      have := i.2
      rcases hadj with ((((((h | h) | h) | h) | h) | h) | h) |
        ((((((h | h) | h) | h) | h) | h) | h) <;> omega
    · rintro (h | ⟨j, h | h, _⟩) <;> have := congrArg Fin.val h <;>
        dsimp [z4Vert, yVert, cVert, c'Vert] at this <;> omega
  · constructor
    · intro hadj; rw [x3cChordalGraph_adj] at hadj
      dsimp only [xVert, zVert, x3cEdgeLtBool] at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
      have := i.2
      rcases hadj with ((((((h | h) | h) | h) | h) | h) | h) |
        ((((((h | h) | h) | h) | h) | h) | h) <;> omega
    · rintro (h | ⟨j, h | h, _⟩) <;> have := congrArg Fin.val h <;>
        dsimp [zVert, yVert, cVert, c'Vert] at this <;> omega
  · rw [adj_xVert_cVert_iff]
    refine ⟨fun h ↦ Or.inr ⟨j, Or.inl rfl, h⟩, ?_⟩
    rintro (h | ⟨j', h | h, hmem⟩)
    · have := congrArg Fin.val h; dsimp [cVert, yVert] at this; have := i.2; omega
    · have hj_eq : j = j' := Fin.ext (by
        have := congrArg Fin.val h; dsimp [cVert] at this; omega)
      exact hj_eq ▸ hmem
    · have := congrArg Fin.val h; dsimp [cVert, c'Vert] at this; have := j.2; omega
  · rw [adj_xVert_c'Vert_iff]
    refine ⟨fun h ↦ Or.inr ⟨j, Or.inr rfl, h⟩, ?_⟩
    rintro (h | ⟨j', h | h, hmem⟩)
    · have := congrArg Fin.val h; dsimp [c'Vert, yVert] at this; have := i.2; omega
    · have := congrArg Fin.val h; dsimp [cVert, c'Vert] at this; have := j'.2; omega
    · have hj_eq : j = j' := Fin.ext (by
        have := congrArg Fin.val h; dsimp [c'Vert] at this; omega)
      exact hj_eq ▸ hmem

/-- Neighborhood characterization of $z_1$ in `x3cChordalGraph I`. -/
lemma adj_z1Vert_iff {I : Computability.ExactThreeCoverInstance} (w : Fin (x3cOrder I)) :
    (x3cChordalGraph I).Adj (z1Vert I) w ↔ w = z2Vert I ∨ w = zVert I := by
  rw [x3cChordalGraph_adj]
  dsimp only [z1Vert, z2Vert, zVert, x3cEdgeLtBool]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  have hw : w.1 < 2 * I.numElts + 2 * I.triples.length + 5 := w.2
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | ((((((h | h) | h) | h) | h) | h) | h)) <;> omega
  · intro h; simp [h]

/-- Neighborhood characterization of $z_2$ in `x3cChordalGraph I`. -/
lemma adj_z2Vert_iff {I : Computability.ExactThreeCoverInstance} (w : Fin (x3cOrder I)) :
    (x3cChordalGraph I).Adj (z2Vert I) w ↔ w = z1Vert I ∨ w = zVert I := by
  rw [x3cChordalGraph_adj]
  dsimp only [z1Vert, z2Vert, zVert, x3cEdgeLtBool]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  have hw : w.1 < 2 * I.numElts + 2 * I.triples.length + 5 := w.2
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | ((((((h | h) | h) | h) | h) | h) | h)) <;> omega
  · rintro (h | h) <;> simp [h]

/-- Neighborhood characterization of $z_3$ in `x3cChordalGraph I`. -/
lemma adj_z3Vert_iff {I : Computability.ExactThreeCoverInstance} (w : Fin (x3cOrder I)) :
    (x3cChordalGraph I).Adj (z3Vert I) w ↔ w = z4Vert I ∨ w = zVert I := by
  rw [x3cChordalGraph_adj]
  dsimp only [z3Vert, z4Vert, zVert, x3cEdgeLtBool]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  have hw : w.1 < 2 * I.numElts + 2 * I.triples.length + 5 := w.2
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | ((((((h | h) | h) | h) | h) | h) | h)) <;> omega
  · intro h; simp [h]

/-- Neighborhood characterization of $z_4$ in `x3cChordalGraph I`. -/
lemma adj_z4Vert_iff {I : Computability.ExactThreeCoverInstance} (w : Fin (x3cOrder I)) :
    (x3cChordalGraph I).Adj (z4Vert I) w ↔ w = z3Vert I ∨ w = zVert I := by
  rw [x3cChordalGraph_adj]
  dsimp only [z3Vert, z4Vert, zVert, x3cEdgeLtBool]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
  have hw : w.1 < 2 * I.numElts + 2 * I.triples.length + 5 := w.2
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | ((((((h | h) | h) | h) | h) | h) | h)) <;> omega
  · rintro (h | h) <;> simp [h]

/-- Distinct vertices in `{z} ∪ B` (indices `≥ 2 * I.numElts + 4`) are adjacent in
`x3cChordalGraph I`. -/
lemma adj_clique_ge {I : Computability.ExactThreeCoverInstance}
    {u v : Fin (x3cOrder I)} (hu : 2 * I.numElts + 4 ≤ u.1) (hv : 2 * I.numElts + 4 ≤ v.1)
    (hne : u ≠ v) : (x3cChordalGraph I).Adj u v := by
  rw [x3cChordalGraph_adj]
  dsimp only [x3cEdgeLtBool]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact Or.inl (Or.inr ⟨⟨hu, hlt⟩, v.2⟩)
  · exact Or.inr (Or.inr ⟨⟨hv, hgt⟩, u.2⟩)

/-- Forward direction of the `X3C` reduction: an exact cover yields an RDRD-function of weight at
most `8 * (I.numElts / 3) + 3` on `x3cChordalGraph I`. -/
lemma hasExactCover_imp_rdrd_le {I : Computability.ExactThreeCoverInstance}
    (hI : I.IsWellFormed) (hcov : I.HasExactCover) :
    restrainedDoubleRomanDominationNumber (x3cChordalGraph I) ≤ 8 * (I.numElts / 3) + 3 := by
  classical
  rcases hcov with ⟨C, hC⟩
  have hdiv : 3 ∣ I.numElts := hI.1
  let q := I.numElts / 3
  have hnq : I.numElts = 3 * q := by omega
  have hC_card : C.card = q := by
    have := hI.card_cover_mul_three hC; omega
  let chooseJ : ∀ S ∈ C, Fin I.triples.length := fun S hS ↦
    let hmem := Computability.ExactThreeCoverInstance.mem_collection_iff.mp (hC.1 hS)
    let tr := Classical.choose hmem
    have htr : tr ∈ I.triples ∧ tr.toFinset I.numElts = S := Classical.choose_spec hmem
    let hget := List.getElem_of_mem htr.1
    ⟨Classical.choose hget, (Classical.choose_spec hget).1⟩
  have hchooseJ_spec : ∀ (S : Finset (Fin I.numElts)) (hS : S ∈ C),
      (I.triples[(chooseJ S hS).1]'(chooseJ S hS).2).toFinset I.numElts = S := fun S hS ↦ by
    dsimp only [chooseJ]
    generalize_proofs hmem hget
    rw [(Classical.choose_spec hget).2]
    exact (Classical.choose_spec hmem).2
  let J : Finset (Fin I.triples.length) := C.attach.image fun x ↦ chooseJ x.1 x.2
  have hJ_card : J.card = q := by
    have hinj : Function.Injective (fun x : {S // S ∈ C} ↦ chooseJ x.1 x.2) := by
      rintro ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩ heq
      apply Subtype.ext
      dsimp only at heq ⊢
      rw [← hchooseJ_spec S₁ hS₁, ← hchooseJ_spec S₂ hS₂, heq]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hC_card]
  let f : Fin (x3cOrder I) → ℕ := fun v ↦
    if v.1 < I.numElts then 2
    else if v.1 = 2 * I.numElts + 4 then 3
    else if h : 2 * I.numElts + 5 ≤ v.1 ∧ v.1 < 2 * I.numElts + 5 + I.triples.length then
      if (⟨v.1 - (2 * I.numElts + 5), by omega⟩ : Fin I.triples.length) ∈ J then 2 else 0
    else 0
  have hfy : ∀ i : Fin I.numElts, f (yVert I i) = 2 := fun i ↦ by
    dsimp only [f, yVert]; exact ite_eq_left i.2
  have hfx : ∀ i : Fin I.numElts, f (xVert I i) = 0 := fun i ↦ by
    have := i.2; dsimp [f, xVert]; split_ifs <;> omega
  have hfz1 : f (z1Vert I) = 0 := by dsimp [f, z1Vert]; split_ifs <;> omega
  have hfz2 : f (z2Vert I) = 0 := by dsimp [f, z2Vert]; split_ifs <;> omega
  have hfz3 : f (z3Vert I) = 0 := by dsimp [f, z3Vert]; split_ifs <;> omega
  have hfz4 : f (z4Vert I) = 0 := by dsimp [f, z4Vert]; split_ifs <;> omega
  have hfz : f (zVert I) = 3 := by dsimp [f, zVert]; split_ifs <;> omega
  have hfc : ∀ j : Fin I.triples.length, f (cVert I j) = if j ∈ J then 2 else 0 := fun j ↦ by
    have hj := j.2
    have hn1 : ¬ (2 * I.numElts + 5 + j.1 < I.numElts) := by omega
    have hn2 : 2 * I.numElts + 5 + j.1 ≠ 2 * I.numElts + 4 := by omega
    have hbd : 2 * I.numElts + 5 ≤ 2 * I.numElts + 5 + j.1 ∧
        2 * I.numElts + 5 + j.1 < 2 * I.numElts + 5 + I.triples.length := ⟨by omega, by omega⟩
    dsimp only [f, cVert]
    rw [ite_eq_right hn1, ite_eq_right hn2, dite_eq_left hbd]
    have hj_eq : (⟨2 * I.numElts + 5 + j.1 - (2 * I.numElts + 5), by omega⟩ :
        Fin I.triples.length) = j := Fin.ext (by dsimp; omega)
    rw [hj_eq]
  have hfc' : ∀ j : Fin I.triples.length, f (c'Vert I j) = 0 := fun j ↦ by
    have := j.2; dsimp [f, c'Vert]; split_ifs <;> omega
  have hf_rdrd : IsRestrainedDoubleRomanDominating (x3cChordalGraph I) f := by
    refine ⟨⟨fun v ↦ ?_, fun v hv0 ↦ ?_, fun v hv1 ↦ ?_⟩, fun v hv0 ↦ ?_⟩
    · dsimp only [f]; split_ifs <;> decide
    · rcases x3cVert_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [hfy] at hv0; omega
      · obtain ⟨S, ⟨hSC, hiS⟩, _⟩ := hC.2 i
        let j := chooseJ S hSC
        have hjJ : j ∈ J := Finset.mem_image.mpr ⟨⟨S, hSC⟩, Finset.mem_attach _ _, rfl⟩
        have hi_tr : i ∈ (I.triples[j.1]'j.2).toFinset I.numElts := by
          rw [hchooseJ_spec S hSC]; exact hiS
        left
        refine ⟨yVert I i, cVert I j, ?_, ?_, (adj_xVert_cVert_iff i j).mpr hi_tr, hfy i, ?_⟩
        · intro heq; have := congrArg Fin.val heq; dsimp [yVert, cVert] at this; have := i.2; omega
        · rw [(x3cChordalGraph I).adj_comm, adj_yVert_iff]
        · rw [hfc, ite_eq_left hjJ]
      · exact Or.inr ⟨zVert I, (adj_z1Vert_iff _).mpr (Or.inr rfl), hfz⟩
      · exact Or.inr ⟨zVert I, (adj_z2Vert_iff _).mpr (Or.inr rfl), hfz⟩
      · exact Or.inr ⟨zVert I, (adj_z3Vert_iff _).mpr (Or.inr rfl), hfz⟩
      · exact Or.inr ⟨zVert I, (adj_z4Vert_iff _).mpr (Or.inr rfl), hfz⟩
      · rw [hfz] at hv0; omega
      · exact Or.inr ⟨zVert I,
          adj_clique_ge (by dsimp [cVert]; omega) (by dsimp [zVert]; omega)
            (Fin.ne_of_val_ne (by dsimp [cVert, zVert]; omega)), hfz⟩
      · exact Or.inr ⟨zVert I,
          adj_clique_ge (by dsimp [c'Vert]; omega) (by dsimp [zVert]; omega)
            (Fin.ne_of_val_ne (by dsimp [c'Vert, zVert]; omega)), hfz⟩
    · dsimp only [f] at hv1; split_ifs at hv1 <;> omega
    · rcases x3cVert_cases v with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl | rfl | rfl | rfl | rfl |
        ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [hfy] at hv0; omega
      · obtain ⟨S, ⟨hSC, hiS⟩, _⟩ := hC.2 i
        let j := chooseJ S hSC
        have hi_tr : i ∈ (I.triples[j.1]'j.2).toFinset I.numElts := by
          rw [hchooseJ_spec S hSC]; exact hiS
        exact ⟨c'Vert I j, (adj_xVert_c'Vert_iff i j).mpr hi_tr, hfc' j⟩
      · exact ⟨z2Vert I, (adj_z1Vert_iff _).mpr (Or.inl rfl), hfz2⟩
      · exact ⟨z1Vert I, (adj_z2Vert_iff _).mpr (Or.inl rfl), hfz1⟩
      · exact ⟨z4Vert I, (adj_z3Vert_iff _).mpr (Or.inl rfl), hfz4⟩
      · exact ⟨z3Vert I, (adj_z4Vert_iff _).mpr (Or.inl rfl), hfz3⟩
      · rw [hfz] at hv0; omega
      · have hwf_j := hI.2 (I.triples[j.1]'j.2) (List.getElem_mem j.2)
        let i₀ : Fin I.numElts := ⟨(I.triples[j.1]'j.2).a₁, hwf_j.a₁_lt⟩
        have hi₀ : i₀ ∈ (I.triples[j.1]'j.2).toFinset I.numElts :=
          Computability.ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inl rfl)
        exact ⟨xVert I i₀, ((x3cChordalGraph I).adj_comm _ _).mp
          ((adj_xVert_cVert_iff i₀ j).mpr hi₀), hfx i₀⟩
      · have hwf_j := hI.2 (I.triples[j.1]'j.2) (List.getElem_mem j.2)
        let i₀ : Fin I.numElts := ⟨(I.triples[j.1]'j.2).a₁, hwf_j.a₁_lt⟩
        have hi₀ : i₀ ∈ (I.triples[j.1]'j.2).toFinset I.numElts :=
          Computability.ExactThreeCoverTriple.mem_toFinset_iff.mpr (Or.inl rfl)
        exact ⟨xVert I i₀, ((x3cChordalGraph I).adj_comm _ _).mp
          ((adj_xVert_c'Vert_iff i₀ j).mpr hi₀), hfx i₀⟩
  have hw_eq : drdWeight f = 8 * q + 3 := by
    rw [drdWeight_x3c]
    have hsum_y : ∑ i : Fin I.numElts, f (yVert I i) = 2 * I.numElts := by
      simp [hfy, Nat.mul_comm]
    have hsum_x : ∑ i : Fin I.numElts, f (xVert I i) = 0 := by simp [hfx]
    have hsum_c : ∑ j : Fin I.triples.length, f (cVert I j) = 2 * J.card := by
      simp_rw [hfc]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hsum_c' : ∑ j : Fin I.triples.length, f (c'Vert I j) = 0 := by simp [hfc']
    rw [hsum_y, hsum_x, hfz1, hfz2, hfz3, hfz4, hfz, hsum_c, hsum_c', hJ_card, hnq]
    omega
  exact (restrainedDoubleRomanDominationNumber_le_of_isRestrainedDoubleRomanDominating
    hf_rdrd).trans_eq hw_eq

end Papers.arxiv_2111_04363
