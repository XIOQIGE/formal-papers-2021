module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oksana Firman and Joachim Spoerhase, "Hypergraph Representation via Axis-Aligned Point-Subspace
Cover", arXiv:2111.13555 (v4), https://arxiv.org/abs/2111.13555 (DOI: 10.46298/dmtcs.11676).
Original paper copyright (c) 2021 Oksana Firman and Joachim Spoerhase, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Computability.Complexity.IndependentSet
public import Papers.arxiv_2111_13555.Defs
public import Papers.arxiv_2111_13555.MatchingReduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Unconditional $\mathrm{NP}$-Hardness of Matching on $(3, 1)$-Hypergraphs

This module completes the formalization of Section 4.1 of Oksana Firman and Joachim Spoerhase,
*Hypergraph Representation via Axis-Aligned Point-Subspace Cover* (`arXiv:2111.13555v4`,
`dmtcs-poin-line-covering.tex`), bridging 3D axis-parallel point matchings
(`IsAxisPointMatching`) to hypergraph matchings of
`pointLineHypergraph 3 P`, defining the canonical 3D point-line matching decision language over a
finite-alphabet encoding, and proving unconditional $\mathrm{NP}$-hardness in Mathlib's
multi-stack Turing machine complexity model (`Computability.IsNPHard`).

## Main declarations

- **Geometric-to-hypergraph matching bridge**:
  `shareAxisLine_iff_inter_pointSubspaceEdge_nonempty`, `isAxisPointMatching_iff_isMatching`,
  `exists_isAxisPointMatching_iff_le_matchingNum`, `le_matchingNum_reductionPointsReal_iff`.
- **Decision language, finite-alphabet encoding, & witnesses**: `PointLineMatching3DInstance`,
  `tripleToFin3`, `tripleToReal`, `instancePoints`, `pointLineMatching3DLanguage`,
  `mem_pointLineMatching3DLanguage_iff_exists_matching`, `encodeTriple`, `encodePointList`,
  `encodePointLineMatching3D`, `decodeZeroUnary`, `decodePointList`,
  `encodePointList_injective`, `encodePointLineMatching3D_injective`,
  `yesWitnessPointLineMatching3D`, `noWitnessPointLineMatching3D`,
  `exists_mem_and_not_mem_pointLineMatching3DLanguage`.
- **Full reduction from Independent Set**: `reductionPointList`,
  `toFinset_image_reductionPointList`, `independentSetToPointLineMatching3D`,
  `independentSetToPointLineMatching3D_mem_iff`.
- **Polynomial-time computability, retract pair, & $\mathrm{NP}$-hardness**:
  `computableInPolyTime_independentSetToPointLineMatching3D`,
  `polyTimeManyOneReducible_independentSet_pointLineMatching3D`, `starGraph`,
  `embedPointLineMatching3D`, `retractPointLineMatching3D`,
  `retractPointLineMatching3D_embedPointLineMatching3D`,
  `computableInPolyTime_embedPointLineMatching3D`,
  `computableInPolyTime_retractPointLineMatching3D`, `pointLineMatching3DLanguage_isNPHard`,
  `independentSetToPointLineMatching3D_yesWitness_mem`,
  `independentSetToPointLineMatching3D_noWitness_not_mem`.

## Source correspondence

- `dmtcs-poin-line-covering.tex`, Section 4.1 ("Complexity of
  Matching on $(3,1)$-Hypergraphs"):
  - Equivalence between 3D axis-parallel point-line matchings and $(3, 1)$-hypergraph matchings:
    `shareAxisLine_iff_inter_pointSubspaceEdge_nonempty`, `isAxisPointMatching_iff_isMatching`,
    `exists_isAxisPointMatching_iff_le_matchingNum`, `le_matchingNum_reductionPointsReal_iff`.
  - Unconditional $\mathrm{NP}$-hardness of the decision problem for matching on
    $(3, 1)$-hypergraphs via polynomial-time reduction from Independent Set:
    `pointLineMatching3DLanguage`, `independentSetToPointLineMatching3D`,
    `independentSetToPointLineMatching3D_mem_iff`,
    `computableInPolyTime_independentSetToPointLineMatching3D`,
    `polyTimeManyOneReducible_independentSet_pointLineMatching3D`,
    `pointLineMatching3DLanguage_isNPHard`.
-/

@[expose] public section

open scoped Hypergraph

namespace Papers.arxiv_2111_13555

/-! ### 1. Bridge Between Geometric Point Matchings and Hypergraph Matchings -/

section HypergraphMatchingBridge

/-- Two points $p, q \in \mathbb{R}^3$ share an axis-parallel line if and only if their associated
$(3, 1)$-hyperedges `pointSubspaceEdge 3 1 p` and `pointSubspaceEdge 3 1 q` have nonempty
intersection. -/
theorem shareAxisLine_iff_inter_pointSubspaceEdge_nonempty {p q : Fin 3 → ℝ} :
    ShareAxisLine p q ↔ (pointSubspaceEdge 3 1 p ∩ pointSubspaceEdge 3 1 q).Nonempty := by
  rw [shareAxisLine_def]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨axisAlignedSubspace {i} p, ?_, ?_⟩
    · exact mem_pointSubspaceEdge_iff.mpr ⟨coordSubsetOneEquiv 3 i, rfl⟩
    · refine mem_pointSubspaceEdge_iff.mpr ⟨coordSubsetOneEquiv 3 i, ?_⟩
      rw [coordSubsetOneEquiv_apply, axisAlignedSubspace_eq_iff]
      exact ⟨rfl, fun j hj ↦ (hi j (Finset.notMem_singleton.mp hj)).symm⟩
  · rintro ⟨S, hSp, hSq⟩
    obtain ⟨Ip, rfl⟩ := mem_pointSubspaceEdge_iff.mp hSp
    obtain ⟨Iq, hEq⟩ := mem_pointSubspaceEdge_iff.mp hSq
    obtain ⟨_, hagree⟩ := axisAlignedSubspace_eq_iff.mp hEq.symm
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp Ip.2
    exact ⟨i, fun j hj ↦ hagree j (hi ▸ Finset.notMem_singleton.mpr hj)⟩

/-- For a subset $M \subseteq P$ of $\mathbb{R}^3$, $M$ is an axis-parallel point matching in $P$
if and only if its hyperedge image `(pointSubspaceEdge 3 1) '' M` is a hypergraph matching in
`pointLineHypergraph 3 P`. -/
theorem isAxisPointMatching_iff_isMatching {P M : Finset (Fin 3 → ℝ)} (hMP : M ⊆ P) :
    IsAxisPointMatching P M ↔
      (pointLineHypergraph 3 P).toHypergraph.IsMatching
        ((pointSubspaceEdge 3 1) '' (M : Set (Fin 3 → ℝ))) := by
  rw [isAxisPointMatching_iff, Hypergraph.isMatching_iff]
  have hsub : ((pointSubspaceEdge 3 1) '' (M : Set (Fin 3 → ℝ))) ⊆
      E((pointLineHypergraph 3 P).toHypergraph) := by
    rintro _ ⟨p, hp, rfl⟩
    exact pointLineHypergraph_mem_edgeSet_iff.mpr ⟨p, hMP hp, rfl⟩
  have hinj : Function.Injective (pointSubspaceEdge 3 1) :=
    pointSubspaceEdge_injective (by omega : 1 < 3)
  refine ⟨fun ⟨_, hdisj⟩ ↦ ⟨hsub, ?_⟩, fun ⟨_, hpair⟩ ↦ ⟨hMP, fun p hp q hq hne hs ↦ ?_⟩⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ he_ne
    have hpq : p ≠ q := fun h ↦ he_ne (congrArg (pointSubspaceEdge 3 1) h)
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
    exact fun hne_inter ↦ hdisj p hp q hq hpq
      (shareAxisLine_iff_inter_pointSubspaceEdge_nonempty.mpr hne_inter)
  · have hdisj := hpair (Set.mem_image_of_mem _ hp) (Set.mem_image_of_mem _ hq) (hinj.ne hne)
    exact Set.not_disjoint_iff_nonempty_inter.mpr
      (shareAxisLine_iff_inter_pointSubspaceEdge_nonempty.mp hs) hdisj

/-- A finite point set $P \subseteq \mathbb{R}^3$ admits an axis-parallel point matching of
cardinality at least $t$ if and only if the extended matching number of
`(pointLineHypergraph 3 P).toHypergraph` is at least $t$. -/
theorem exists_isAxisPointMatching_iff_le_matchingNum (P : Finset (Fin 3 → ℝ)) (t : ℕ) :
    (∃ M, IsAxisPointMatching P M ∧ t ≤ M.card) ↔
      (t : ℕ∞) ≤ (pointLineHypergraph 3 P).toHypergraph.matchingNum := by
  have hinj : Function.Injective (pointSubspaceEdge 3 1) :=
    pointSubspaceEdge_injective (by omega : 1 < 3)
  constructor
  · rintro ⟨M, hM, ht⟩
    have hM' := (isAxisPointMatching_iff_isMatching hM.subset_ground).mp hM
    have hcard : ((pointSubspaceEdge 3 1) '' (M : Set (Fin 3 → ℝ))).encard = (M.card : ℕ∞) := by
      rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard]
    exact (Nat.cast_le.mpr ht).trans (hcard ▸ hM'.encard_le_matchingNum)
  · intro ht
    have hVfin : V((pointLineHypergraph 3 P).toHypergraph).Finite := by
      rw [pointLineHypergraph_def, PartiteHypergraph.relabel_toHypergraph]
      exact pointSubspaceHypergraph_finite_vertexSet 3 1 P
    obtain ⟨F, hF, hFcard⟩ := Hypergraph.exists_finset_matching_encard_eq_matchingNum
      (Hypergraph.matchingNum_lt_top hVfin)
    classical
    let M : Finset (Fin 3 → ℝ) := P.filter fun p ↦ pointSubspaceEdge 3 1 p ∈ F
    have hMP : M ⊆ P := Finset.filter_subset _ P
    have himg_coe : (pointSubspaceEdge 3 1) '' (M : Set (Fin 3 → ℝ)) =
        (F : Set (Set (AffineSubspace ℝ (Fin 3 → ℝ)))) := by
      ext e
      simp only [Set.mem_image, Finset.mem_coe, M, Finset.mem_filter]
      refine ⟨fun ⟨p, ⟨_, hpF⟩, hpe⟩ ↦ hpe ▸ hpF, fun heF ↦ ?_⟩
      obtain ⟨p, hpP, rfl⟩ := pointLineHypergraph_mem_edgeSet_iff.mp (hF.1 heF)
      exact ⟨p, ⟨hpP, heF⟩, rfl⟩
    have himg_fin : M.image (pointSubspaceEdge 3 1) = F :=
      Finset.coe_inj.mp (by rw [Finset.coe_image, himg_coe])
    have hMcard : M.card = F.card := by
      rw [← himg_fin, Finset.card_image_of_injective M hinj]
    have htF : t ≤ F.card := Nat.cast_le.mp (ht.trans_eq hFcard.symm)
    exact ⟨M, (isAxisPointMatching_iff_isMatching hMP).mpr (himg_coe.symm ▸ hF), hMcard ▸ htF⟩

/-- Hypergraph matching formulation of the gadget reduction: for $n \ge 2$, a simple graph $G$ on
`Fin n`, and $\ell \in \mathbb{N}$, the $(3, 1)$-hypergraph generated by `reductionPointsReal G`
has matching number at least $n^2 - 2n + \ell + 2 |E(G)|$ if and only if $G$ admits an independent
set of cardinality at least $\ell$. -/
theorem le_matchingNum_reductionPointsReal_iff {n : ℕ} (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (ℓ : ℕ) :
    ((n ^ 2 - 2 * n + ℓ + 2 * G.edgeFinset.card : ℕ) : ℕ∞) ≤
        (pointLineHypergraph 3 (reductionPointsReal G)).toHypergraph.matchingNum ↔
      ∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ ℓ ≤ I.card := by
  rw [← exists_isAxisPointMatching_iff_le_matchingNum,
    exists_isAxisPointMatching_reductionPointsReal_sq_iff hn G ℓ]

end HypergraphMatchingBridge

/-! ### 2. Canonical Decision Problem, Finite-Alphabet Encoding, and Witnesses -/

section LanguageAndEncoding

/-- Canonical instance carrier for the 3D axis-parallel point-line ($(3, 1)$-hypergraph) matching
decision problem: a finite list of integer grid triples `(x, y, z) : ℕ × ℕ × ℕ` paired with a
target matching threshold `t : ℕ`. -/
abbrev PointLineMatching3DInstance : Type := List (ℕ × ℕ × ℕ) × ℕ

/-- Converts an integer triple `p : ℕ × ℕ × ℕ` to a coordinate vector `Fin 3 → ℕ`. -/
def tripleToFin3 (p : ℕ × ℕ × ℕ) : Fin 3 → ℕ := ![p.1, p.2.1, p.2.2]

lemma tripleToFin3_def (p : ℕ × ℕ × ℕ) : tripleToFin3 p = ![p.1, p.2.1, p.2.2] := rfl
@[simp, grind =] lemma tripleToFin3_zero (p : ℕ × ℕ × ℕ) : tripleToFin3 p 0 = p.1 := rfl
@[simp, grind =] lemma tripleToFin3_one (p : ℕ × ℕ × ℕ) : tripleToFin3 p 1 = p.2.1 := rfl
@[simp, grind =] lemma tripleToFin3_two (p : ℕ × ℕ × ℕ) : tripleToFin3 p 2 = p.2.2 := rfl

/-- `tripleToFin3` is injective. -/
theorem tripleToFin3_injective : Function.Injective tripleToFin3 := fun _ _ h ↦
  Prod.ext (congr_fun h 0) (Prod.ext (congr_fun h 1) (congr_fun h 2))

/-- Embeds an integer triple `p : ℕ × ℕ × ℕ` into $\mathbb{R}^3$ via
`natPtToReal ∘ tripleToFin3`. -/
def tripleToReal (p : ℕ × ℕ × ℕ) : Fin 3 → ℝ := natPtToReal (tripleToFin3 p)

lemma tripleToReal_def (p : ℕ × ℕ × ℕ) : tripleToReal p = natPtToReal (tripleToFin3 p) := rfl

/-- `tripleToReal` is injective. -/
theorem tripleToReal_injective : Function.Injective tripleToReal :=
  natPtToReal_injective.comp tripleToFin3_injective

/-- Finite point set in $\mathbb{R}^3$ induced by a list of integer triples `pts`. -/
noncomputable def instancePoints (pts : List (ℕ × ℕ × ℕ)) : Finset (Fin 3 → ℝ) := by
  classical exact pts.toFinset.image tripleToReal

lemma instancePoints_def (pts : List (ℕ × ℕ × ℕ)) [DecidableEq (Fin 3 → ℝ)] :
    instancePoints pts = pts.toFinset.image tripleToReal := by
  rw [instancePoints]; convert rfl

/-- Decision language for matching on $(3, 1)$-hypergraphs represented by 3D integer point sets:
instances `(pts, t)` whose generated $(3, 1)$-hypergraph
`pointLineHypergraph 3 (instancePoints pts)` has matching number at least `t`. -/
def pointLineMatching3DLanguage : Set PointLineMatching3DInstance :=
  {I | (I.2 : ℕ∞) ≤ (pointLineHypergraph 3 (instancePoints I.1)).toHypergraph.matchingNum}

lemma pointLineMatching3DLanguage_def :
    pointLineMatching3DLanguage =
      {I : PointLineMatching3DInstance |
        (I.2 : ℕ∞) ≤ (pointLineHypergraph 3 (instancePoints I.1)).toHypergraph.matchingNum} := rfl

@[simp, grind =]
lemma mem_pointLineMatching3DLanguage_iff {I : PointLineMatching3DInstance} :
    I ∈ pointLineMatching3DLanguage ↔
      (I.2 : ℕ∞) ≤ (pointLineHypergraph 3 (instancePoints I.1)).toHypergraph.matchingNum := Iff.rfl

/-- Combinatorial characterization of `pointLineMatching3DLanguage` via axis-parallel point
matchings in $\mathbb{N}^3$. -/
theorem mem_pointLineMatching3DLanguage_iff_exists_matching (I : PointLineMatching3DInstance) :
    I ∈ pointLineMatching3DLanguage ↔
      ∃ M, IsAxisPointMatching (I.1.toFinset.image tripleToFin3) M ∧ I.2 ≤ M.card := by
  rw [mem_pointLineMatching3DLanguage_iff, ← exists_isAxisPointMatching_iff_le_matchingNum]
  classical
  have himg : instancePoints I.1 = (I.1.toFinset.image tripleToFin3).image natPtToReal := by
    rw [instancePoints_def, Finset.image_image]; rfl
  rw [himg, exists_isAxisPointMatching_image_natPtToReal_iff]

/-- Encodes a 3D natural-number triple `(x, y, z)` as three `true`-delimited unary `false`-runs
`0^x 1 0^y 1 0^z 1`. -/
def encodeTriple (p : ℕ × ℕ × ℕ) : List Bool :=
  List.replicate p.1 false ++ [true] ++
    List.replicate p.2.1 false ++ [true] ++
    List.replicate p.2.2 false ++ [true]

lemma encodeTriple_def (p : ℕ × ℕ × ℕ) :
    encodeTriple p =
      List.replicate p.1 false ++ [true] ++
        List.replicate p.2.1 false ++ [true] ++
        List.replicate p.2.2 false ++ [true] := rfl

/-- Encodes a list of 3D integer triples by concatenating `encodeTriple` across all entries. -/
def encodePointList (pts : List (ℕ × ℕ × ℕ)) : List Bool :=
  pts.flatMap encodeTriple

lemma encodePointList_def (pts : List (ℕ × ℕ × ℕ)) :
    encodePointList pts = pts.flatMap encodeTriple := rfl

/-- Canonical finite-alphabet encoding of `PointLineMatching3DInstance` over `Bool ⊕ Unit`,
pairing `encodePointList` with `Computability.unaryUnit`. -/
def encodePointLineMatching3D : PointLineMatching3DInstance → List (Bool ⊕ Unit) :=
  Computability.encodeProdList encodePointList Computability.unaryUnit

lemma encodePointLineMatching3D_def (I : PointLineMatching3DInstance) :
    encodePointLineMatching3D I =
      Computability.encodeProdList encodePointList Computability.unaryUnit I := rfl

@[simp, grind =]
lemma encodePointLineMatching3D_apply (pts : List (ℕ × ℕ × ℕ)) (t : ℕ) :
    encodePointLineMatching3D (pts, t) =
      (encodePointList pts).map Sum.inl ++ (Computability.unaryUnit t).map Sum.inr :=
  Computability.encodeProdList_apply encodePointList Computability.unaryUnit pts t

private def encodeZeroUnary (k : ℕ) : List Bool := List.replicate k false ++ [true]

private lemma encodeTriple_eq_encodeZeroUnary (p : ℕ × ℕ × ℕ) :
    encodeTriple p =
      encodeZeroUnary p.1 ++ (encodeZeroUnary p.2.1 ++ encodeZeroUnary p.2.2) := by
  simp [encodeTriple, encodeZeroUnary, List.append_assoc]

/-- Recursive prefix decoder extracting a `true`-terminated unary `false`-run (`0^k 1`). -/
def decodeZeroUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true :: rest => some (0, rest)
  | false :: rest => (decodeZeroUnary rest).map fun p ↦ (p.1 + 1, p.2)

private lemma decodeZeroUnary_encodeZeroUnary_append (k : ℕ) (rest : List Bool) :
    decodeZeroUnary (encodeZeroUnary k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show encodeZeroUnary (k + 1) ++ rest = false :: (encodeZeroUnary k ++ rest) by
      simp [encodeZeroUnary, List.replicate_succ], decodeZeroUnary, ih]; rfl

private lemma eq_encodeZeroUnary_append_of_decodeZeroUnary {u : List Bool} {k : ℕ}
    {rest : List Bool} (h : decodeZeroUnary u = some (k, rest)) :
    u = encodeZeroUnary k ++ rest := by
  induction u generalizing k with
  | nil => cases h
  | cons b bs ih =>
    cases b
    · simp only [decodeZeroUnary, Option.map_eq_some_iff, Prod.exists] at h
      obtain ⟨k', r', hk', hkeq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkeq
      rw [ih hk']; simp [encodeZeroUnary, List.replicate_succ]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl

private lemma count_true_eq_zero_of_decodeZeroUnary_none {u : List Bool}
    (h : decodeZeroUnary u = none) : u.count true = 0 := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [decodeZeroUnary, Option.map_eq_none_iff] at h
      simp [ih h]
    · cases h

/-- Fuel-bounded decoder extracting complete `(x, y, z)` triples from a `true`-delimited bit-string,
discarding any trailing incomplete suffix containing fewer than three `true` bits. -/
def decodePointListAux : ℕ → List Bool → List (ℕ × ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, L =>
    match decodeZeroUnary L with
    | none => []
    | some (x, r1) =>
      match decodeZeroUnary r1 with
      | none => []
      | some (y, r2) =>
        match decodeZeroUnary r2 with
        | none => []
        | some (z, r3) => (x, y, z) :: decodePointListAux fuel r3

/-- Total decoder from `List Bool` to `List (ℕ × ℕ × ℕ)`, inverting `encodePointList` and ignoring
any trailing incomplete suffix with fewer than three `true` delimiter bits. -/
def decodePointList (L : List Bool) : List (ℕ × ℕ × ℕ) :=
  decodePointListAux L.length L

private lemma length_le_encodePointList (pts : List (ℕ × ℕ × ℕ)) :
    pts.length ≤ (encodePointList pts).length := by
  induction pts with
  | nil => simp [encodePointList]
  | cons p ps ih =>
    rw [encodePointList, List.flatMap_cons, List.length_append, ← encodePointList_def]
    have hp : 1 ≤ (encodeTriple p).length := by simp [encodeTriple]; omega
    simp only [List.length_cons]; omega

private lemma decodePointListAux_encodePointList (pts : List (ℕ × ℕ × ℕ)) :
    ∀ fuel, pts.length ≤ fuel → decodePointListAux fuel (encodePointList pts) = pts := by
  induction pts with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons p ps ih =>
    rintro (_ | fuel) hle
    · simp at hle
    · rw [encodePointList, List.flatMap_cons, ← encodePointList_def,
        encodeTriple_eq_encodeZeroUnary, List.append_assoc, List.append_assoc, decodePointListAux]
      simp only [decodeZeroUnary_encodeZeroUnary_append, ih fuel (by simpa using hle)]

/-- Exact left-inverse round-trip: `decodePointList` recovers `pts` from `encodePointList pts`. -/
@[simp]
theorem decodePointList_encodePointList (pts : List (ℕ × ℕ × ℕ)) :
    decodePointList (encodePointList pts) = pts :=
  decodePointListAux_encodePointList pts _ (length_le_encodePointList pts)

/-- `encodePointList` is injective on `List (ℕ × ℕ × ℕ)`. -/
theorem encodePointList_injective : Function.Injective encodePointList :=
  Function.LeftInverse.injective decodePointList_encodePointList

/-- `encodePointLineMatching3D` is injective on `PointLineMatching3DInstance`. -/
theorem encodePointLineMatching3D_injective : Function.Injective encodePointLineMatching3D := by
  rintro ⟨pts₁, t₁⟩ ⟨pts₂, t₂⟩ h
  have hpts : encodePointList pts₁ = encodePointList pts₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodePointLineMatching3D_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have ht : t₁ = t₂ := by
    have hflt := congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
    simpa [encodePointLineMatching3D_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (encodePointList_injective hpts) ht

/-- Concrete positive witness for `pointLineMatching3DLanguage`: two axis-disjoint points
`(0, 0, 0)` and `(1, 1, 1)` with threshold `2`. -/
def yesWitnessPointLineMatching3D : PointLineMatching3DInstance :=
  ([(0, 0, 0), (1, 1, 1)], 2)

/-- Concrete negative witness for `pointLineMatching3DLanguage`: two $z$-collinear points
`(0, 0, 0)` and `(0, 0, 1)` with threshold `2`. -/
def noWitnessPointLineMatching3D : PointLineMatching3DInstance :=
  ([(0, 0, 0), (0, 0, 1)], 2)

/-- `yesWitnessPointLineMatching3D` belongs to `pointLineMatching3DLanguage`. -/
theorem yesWitnessPointLineMatching3D_mem :
    yesWitnessPointLineMatching3D ∈ pointLineMatching3DLanguage := by
  rw [mem_pointLineMatching3DLanguage_iff_exists_matching]
  dsimp only [yesWitnessPointLineMatching3D]
  let P := ([(0, 0, 0), (1, 1, 1)] : List (ℕ × ℕ × ℕ)).toFinset.image tripleToFin3
  refine ⟨P, isAxisPointMatching_iff.mpr ⟨Finset.Subset.rfl, fun p hp q hq hne hs ↦ ?_⟩, ?_⟩
  · simp only [P, List.toFinset_cons, List.toFinset_nil, Finset.image_insert, Finset.image_empty,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact hne rfl
    · rw [shareAxisLine_iff] at hs; simp at hs
    · rw [shareAxisLine_iff] at hs; simp at hs
    · exact hne rfl
  · rw [Finset.card_image_of_injective _ tripleToFin3_injective]; decide

/-- `noWitnessPointLineMatching3D` does not belong to `pointLineMatching3DLanguage`. -/
theorem noWitnessPointLineMatching3D_not_mem :
    noWitnessPointLineMatching3D ∉ pointLineMatching3DLanguage := by
  rw [mem_pointLineMatching3DLanguage_iff_exists_matching]
  dsimp only [noWitnessPointLineMatching3D]
  rintro ⟨M, hM, hcard⟩
  let P := ([(0, 0, 0), (0, 0, 1)] : List (ℕ × ℕ × ℕ)).toFinset.image tripleToFin3
  have hPcard : P.card = 2 := by
    rw [Finset.card_image_of_injective _ tripleToFin3_injective]; decide
  have hMP_eq : M = P :=
    Finset.eq_of_subset_of_card_le hM.subset_ground (hPcard ▸ hcard)
  have hp0 : tripleToFin3 (0, 0, 0) ∈ M := by rw [hMP_eq]; simp [P]
  have hp1 : tripleToFin3 (0, 0, 1) ∈ M := by rw [hMP_eq]; simp [P]
  have hne : tripleToFin3 (0, 0, 0) ≠ tripleToFin3 (0, 0, 1) := fun h ↦ by
    simpa using congr_fun h 2
  exact hM.2 _ hp0 _ hp1 hne (shareAxisLine_iff.mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

/-- Non-vacuity: `pointLineMatching3DLanguage` contains both positive and negative instances. -/
theorem exists_mem_and_not_mem_pointLineMatching3DLanguage :
    ∃ I₁ I₂ : PointLineMatching3DInstance,
      I₁ ∈ pointLineMatching3DLanguage ∧ I₂ ∉ pointLineMatching3DLanguage :=
  ⟨yesWitnessPointLineMatching3D, noWitnessPointLineMatching3D,
    yesWitnessPointLineMatching3D_mem, noWitnessPointLineMatching3D_not_mem⟩

end LanguageAndEncoding

/-! ### 3. Full Reduction Map `independentSetToPointLineMatching3D` and Correctness -/

section ReductionAndCorrectness

/-- Explicit $4$-tuple of 3D integer triples corresponding to `edgeInner n u v` for an oriented
edge $(u, v)$ with $u < v$. -/
def edgeInnerTriples (n u v : ℕ) : List (ℕ × ℕ × ℕ) :=
  let su := u * n + (v - 1)
  let sv := v * n + u
  let xy := n * n + (u * n + v)
  let z := n + (u * n + v)
  [(su, su, z), (xy, su, z), (xy, sv, z), (sv, sv, z)]

/-- Explicit list of 3D integer triples enumerating all type-A vertex-path points, all type-B
vertex-path points, and the $4$ inner edge-gadget points for each oriented edge $(u, v)$ with
$u < v$ of a simple graph $G$ on `Fin n`. -/
def reductionPointList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (ℕ × ℕ × ℕ) :=
  ((List.range (n * (n - 1))).map fun idx ↦
      let w := idx / (n - 1)
      let i := idx % (n - 1)
      (w * n + i, w * n + i, w)) ++
    ((List.range (n * (n - 2))).map fun idx ↦
      let w := idx / (n - 2)
      let j := idx % (n - 2)
      (w * n + j, w * n + j + 1, w)) ++
    ((List.range (n * n)).flatMap fun idx ↦
      let u := idx / n
      let v := idx % n
      if h : u < n ∧ v < n then
        if u < v ∧ G.Adj ⟨u, h.1⟩ ⟨v, h.2⟩ then edgeInnerTriples n u v else []
      else [])

lemma reductionPointList_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    reductionPointList G =
      ((List.range (n * (n - 1))).map fun idx ↦
          let w := idx / (n - 1)
          let i := idx % (n - 1)
          (w * n + i, w * n + i, w)) ++
        ((List.range (n * (n - 2))).map fun idx ↦
          let w := idx / (n - 2)
          let j := idx % (n - 2)
          (w * n + j, w * n + j + 1, w)) ++
        ((List.range (n * n)).flatMap fun idx ↦
          let u := idx / n
          let v := idx % n
          if h : u < n ∧ v < n then
            if u < v ∧ G.Adj ⟨u, h.1⟩ ⟨v, h.2⟩ then edgeInnerTriples n u v else []
          else []) := rfl

private lemma exists_lt_mul_iff (n k : ℕ) {P : ℕ → ℕ → Prop} :
    (∃ idx < n * k, P (idx / k) (idx % k)) ↔ ∃ w < n, ∃ i < k, P w i := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · constructor
    · rintro ⟨idx, hidx, hp⟩
      exact ⟨idx / k, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]),
        idx % k, Nat.mod_lt idx hk, hp⟩
    · rintro ⟨w, hw, i, hi, hp⟩
      refine ⟨k * w + i, ?_, ?_⟩
      · calc
          k * w + i < k * w + k := Nat.add_lt_add_left hi _
          _ = k * (w + 1) := by rw [Nat.mul_succ]
          _ ≤ k * n := Nat.mul_le_mul_left k hw
          _ = n * k := Nat.mul_comm k n
      · rwa [Nat.mul_add_div hk, Nat.div_eq_of_lt hi, Nat.add_zero,
          Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

private lemma mem_map_edgeInnerTriples_iff {n : ℕ} {u v : Fin n} (huv : u.1 < v.1)
    {p : Fin 3 → ℕ} :
    (∃ q ∈ edgeInnerTriples n u.1 v.1, tripleToFin3 q = p) ↔ p ∈ edgeInner n u v := by
  have hsu : slot u v = v.1 - 1 := by
    rw [slot_def, ite_eq_right_iff]; intro h; omega
  have hsv : slot v u = u.1 := by
    rw [slot_def, ite_eq_left_iff]; intro h; exact absurd huv h
  have h1 : tripleToFin3 (u.1 * n + (v.1 - 1), u.1 * n + (v.1 - 1), n + (u.1 * n + v.1)) =
      ptI1 n u v := by ext r; fin_cases r <;> simp [hsu]
  have h2 : tripleToFin3 (n * n + (u.1 * n + v.1), u.1 * n + (v.1 - 1), n + (u.1 * n + v.1)) =
      ptI2 n u v := by ext r; fin_cases r <;> simp [hsu]
  have h3 : tripleToFin3 (n * n + (u.1 * n + v.1), v.1 * n + u.1, n + (u.1 * n + v.1)) =
      ptI3 n u v := by ext r; fin_cases r <;> simp [hsv]
  have h4 : tripleToFin3 (v.1 * n + u.1, v.1 * n + u.1, n + (u.1 * n + v.1)) =
      ptI4 n u v := by ext r; fin_cases r <;> simp [hsv]
  simp only [edgeInnerTriples, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, h1, h2, h3, h4, mem_edgeInner_iff, eq_comm]

/-- The image under `tripleToFin3` of `reductionPointList G` equals `reductionPoints G`. -/
theorem toFinset_image_reductionPointList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (reductionPointList G).toFinset.image tripleToFin3 = reductionPoints G := by
  ext p
  simp only [Finset.mem_image, List.mem_toFinset, reductionPointList_def, List.mem_append,
    List.mem_map, List.mem_range, List.mem_flatMap, mem_reductionPoints_iff, mem_vertexPath_iff,
    mem_setA_iff, mem_setB_iff, mem_orderedEdges_iff]
  have hA : (∃ q, (∃ idx < n * (n - 1),
        (idx / (n - 1) * n + idx % (n - 1), idx / (n - 1) * n + idx % (n - 1),
          idx / (n - 1)) = q) ∧ tripleToFin3 q = p) ↔
      ∃ w : Fin n, ∃ i < n - 1, ptA n w i = p := by
    have hq : (∃ q, (∃ idx < n * (n - 1),
          (idx / (n - 1) * n + idx % (n - 1), idx / (n - 1) * n + idx % (n - 1),
            idx / (n - 1)) = q) ∧ tripleToFin3 q = p) ↔
        ∃ idx < n * (n - 1), tripleToFin3 (idx / (n - 1) * n + idx % (n - 1),
          idx / (n - 1) * n + idx % (n - 1), idx / (n - 1)) = p :=
      ⟨fun ⟨_, ⟨idx, hidx, rfl⟩, hp⟩ ↦ ⟨idx, hidx, hp⟩,
       fun ⟨idx, hidx, hp⟩ ↦ ⟨_, ⟨idx, hidx, rfl⟩, hp⟩⟩
    rw [hq, exists_lt_mul_iff n (n - 1)
      (P := fun w i ↦ tripleToFin3 (w * n + i, w * n + i, w) = p)]
    refine ⟨fun ⟨w, hw, i, hi, hp⟩ ↦ ⟨⟨w, hw⟩, i, hi, ?_⟩,
      fun ⟨w, i, hi, hp⟩ ↦ ⟨w.1, w.2, i, hi, ?_⟩⟩
    · rw [← hp]; ext r; fin_cases r <;> rfl
    · rw [← hp]; ext r; fin_cases r <;> rfl
  have hB : (∃ q, (∃ idx < n * (n - 2),
        (idx / (n - 2) * n + idx % (n - 2), idx / (n - 2) * n + idx % (n - 2) + 1,
          idx / (n - 2)) = q) ∧ tripleToFin3 q = p) ↔
      ∃ w : Fin n, ∃ j < n - 2, ptB n w j = p := by
    have hq : (∃ q, (∃ idx < n * (n - 2),
          (idx / (n - 2) * n + idx % (n - 2), idx / (n - 2) * n + idx % (n - 2) + 1,
            idx / (n - 2)) = q) ∧ tripleToFin3 q = p) ↔
        ∃ idx < n * (n - 2), tripleToFin3 (idx / (n - 2) * n + idx % (n - 2),
          idx / (n - 2) * n + idx % (n - 2) + 1, idx / (n - 2)) = p :=
      ⟨fun ⟨_, ⟨idx, hidx, rfl⟩, hp⟩ ↦ ⟨idx, hidx, hp⟩,
       fun ⟨idx, hidx, hp⟩ ↦ ⟨_, ⟨idx, hidx, rfl⟩, hp⟩⟩
    rw [hq, exists_lt_mul_iff n (n - 2)
      (P := fun w j ↦ tripleToFin3 (w * n + j, w * n + j + 1, w) = p)]
    refine ⟨fun ⟨w, hw, j, hj, hp⟩ ↦ ⟨⟨w, hw⟩, j, hj, ?_⟩,
      fun ⟨w, j, hj, hp⟩ ↦ ⟨w.1, w.2, j, hj, ?_⟩⟩
    · rw [← hp]; ext r; fin_cases r <;> rfl
    · rw [← hp]; ext r; fin_cases r <;> rfl
  have hE : (∃ q, (∃ idx < n * n, q ∈ (if h : idx / n < n ∧ idx % n < n then
        if idx / n < idx % n ∧ G.Adj ⟨idx / n, h.1⟩ ⟨idx % n, h.2⟩ then
          edgeInnerTriples n (idx / n) (idx % n) else [] else [])) ∧ tripleToFin3 q = p) ↔
      ∃ e : Fin n × Fin n, (e.1.1 < e.2.1 ∧ G.Adj e.1 e.2) ∧ p ∈ edgeInner n e.1 e.2 := by
    constructor
    · rintro ⟨q, ⟨idx, hidx, hq⟩, rfl⟩
      split_ifs at hq with hlt hadj
      · exact ⟨(⟨idx / n, hlt.1⟩, ⟨idx % n, hlt.2⟩), hadj,
          (mem_map_edgeInnerTriples_iff hadj.1).mp ⟨q, hq, rfl⟩⟩
      · cases hq
      · cases hq
    · rintro ⟨⟨u, v⟩, hadj, hp⟩
      obtain ⟨q, hq, rfl⟩ := (mem_map_edgeInnerTriples_iff hadj.1).mpr hp
      have hex : ∃ u' < n, ∃ v' < n,
          q ∈ (if h : u' < n ∧ v' < n then
            if u' < v' ∧ G.Adj ⟨u', h.1⟩ ⟨v', h.2⟩ then edgeInnerTriples n u' v' else []
            else []) :=
        ⟨u.1, u.2, v.1, v.2, by simp [u.2, v.2, hadj.1, hadj.2, hq]⟩
      obtain ⟨idx, hidx, hq'⟩ := (exists_lt_mul_iff n n).mpr hex
      exact ⟨q, ⟨idx, hidx, hq'⟩, rfl⟩
  constructor
  · rintro ⟨q, (hqA | hqB) | hqE, hqp⟩
    · obtain ⟨w, i, hi, hp⟩ := hA.mp ⟨q, hqA, hqp⟩
      exact Or.inl ⟨w, Or.inl ⟨i, hi, hp⟩⟩
    · obtain ⟨w, j, hj, hp⟩ := hB.mp ⟨q, hqB, hqp⟩
      exact Or.inl ⟨w, Or.inr ⟨j, hj, hp⟩⟩
    · exact Or.inr (hE.mp ⟨q, hqE, hqp⟩)
  · rintro (⟨w, hpA | hpB⟩ | hpE)
    · obtain ⟨q, hqA, hqp⟩ := hA.mpr ⟨w, hpA⟩
      exact ⟨q, Or.inl (Or.inl hqA), hqp⟩
    · obtain ⟨q, hqB, hqp⟩ := hB.mpr ⟨w, hpB⟩
      exact ⟨q, Or.inl (Or.inr hqB), hqp⟩
    · obtain ⟨q, hqE, hqp⟩ := hE.mpr hpE
      exact ⟨q, Or.inr hqE, hqp⟩

/-- Polynomial-time many-one reduction mapping an Independent Set instance `I = (⟨n, G⟩, ℓ)` to an
equivalent 3D point-line ($(3, 1)$-hypergraph) matching instance. -/
noncomputable def independentSetToPointLineMatching3D
    (I : Computability.IndependentSetInstance) : PointLineMatching3DInstance :=
  let n := I.1.1
  let G := I.1.2
  let ℓ := I.2
  let _ := Classical.decRel G.Adj
  if n < 2 then
    ([], if ℓ ≤ n then 0 else 1)
  else
    (reductionPointList G, n * (n - 2) + ℓ + 2 * (orderedEdges G).card)

lemma independentSetToPointLineMatching3D_def (I : Computability.IndependentSetInstance) :
    independentSetToPointLineMatching3D I =
      (let n := I.1.1
       let G := I.1.2
       let ℓ := I.2
       let _ := Classical.decRel G.Adj
       if n < 2 then
         ([], if ℓ ≤ n then 0 else 1)
       else
         (reductionPointList G, n * (n - 2) + ℓ + 2 * (orderedEdges G).card)) := rfl

/-- Exact soundness and completeness of `independentSetToPointLineMatching3D`: for every
`I : Computability.IndependentSetInstance`, `independentSetToPointLineMatching3D I` belongs to
`pointLineMatching3DLanguage` if and only if `I` belongs to
`Computability.independentSetLanguage`. -/
theorem independentSetToPointLineMatching3D_mem_iff (I : Computability.IndependentSetInstance) :
    independentSetToPointLineMatching3D I ∈ pointLineMatching3DLanguage ↔
      I ∈ Computability.independentSetLanguage := by
  rw [mem_pointLineMatching3DLanguage_iff_exists_matching,
    Computability.mem_independentSetLanguage_iff_exists_isIndepSet_le]
  rcases I with ⟨⟨n, G⟩, ℓ⟩
  let _ := Classical.decRel G.Adj
  dsimp only [independentSetToPointLineMatching3D]
  by_cases hn : n < 2
  · simp only [hn, ↓reduceIte]
    have hindep_small : (∃ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) ∧ ℓ ≤ s.card) ↔
        ℓ ≤ n := by
      refine ⟨fun ⟨s, _, hcard⟩ ↦ hcard.trans (by simpa using s.card_le_univ), fun hle ↦ ?_⟩
      refine ⟨Finset.univ, ?_, by simpa using hle⟩
      intro u _ v _ hne _
      exact hne (Fin.ext (by omega))
    rw [hindep_small]
    simp only [List.toFinset_nil, Finset.image_empty]
    by_cases hℓ : ℓ ≤ n
    · simp only [hℓ, ↓reduceIte, iff_true, Nat.zero_le, and_true]
      exact ⟨∅, isAxisPointMatching_iff.mpr ⟨Finset.Subset.rfl, by simp⟩⟩
    · simp only [hℓ, ↓reduceIte, iff_false, not_exists, not_and]
      intro M hM h1
      have hM0 : M = ∅ := Finset.subset_empty.mp hM.subset_ground
      simp [hM0] at h1
  · simp only [hn, ↓reduceIte]
    rw [toFinset_image_reductionPointList, card_orderedEdges_eq_edgeFinset]
    exact exists_isAxisPointMatching_reductionPoints_iff (by omega) G ℓ

end ReductionAndCorrectness

/-! ### 4. Polynomial-Time Computability, Retract Pair, and Unconditional $\mathrm{NP}$-Hardness -/

section PolyTimeAndNPHardness

open Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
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
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pzeroUnary [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ encodeZeroUnary (f x)) :=
  papp ((hf.prodMk (pconst false)).comp computableInPolyTime_list_replicate) (pconst [true])

private lemma ptriple [Finite αΓ] {fx fy fz : α → ℕ}
    (hx : ComputableInPolyTime ea unaryUnit fx)
    (hy : ComputableInPolyTime ea unaryUnit fy)
    (hz : ComputableInPolyTime ea unaryUnit fz) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeTriple (fx x, fy x, fz x)) :=
  (papp (papp (pzeroUnary hx) (pzeroUnary hy)) (pzeroUnary hz)).of_eq fun x ↦ by
    simp [encodeTriple_eq_encodeZeroUnary, List.append_assoc]

private lemma pprodEncode {eb' : β → List Bool}
    {f₁ : α → List Bool} {f₂ : α → ℕ} {f : α → β × ℕ}
    (hf₁ : ComputableInPolyTime ea (id : List Bool → List Bool) f₁)
    (hf₂ : ComputableInPolyTime ea unaryUnit f₂)
    (h₁ : ∀ x, eb' (f x).1 = f₁ x) (h₂ : ∀ x, (f x).2 = f₂ x) :
    ComputableInPolyTime ea (encodeProdList eb' unaryUnit) f := by
  rcases computableInPolyTime_iff.mp (hf₁.prodMk hf₂) with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time,
       outputsFun := fun x ↦ by
         simpa [encodeProdList_def, h₁ x, h₂ x] using M.outputsFun x }⟩

end LocalCombinators

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (FG : SimpleGraph.FinGraph) (i j : Fin FG.1) :
    (SimpleGraph.encodeFinGraph FG).getD (i.1 * FG.1 + j.1) false =
      let _ := Classical.decRel FG.2.Adj; decide (FG.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := FG.1) (fun _ ↦ by simp) _ i.1 j.1 j.2]
  simp [i.2, j.2]

private lemma encodeFinGraph_getD_idx (FG : SimpleGraph.FinGraph) {idx : ℕ}
    (hidx : idx < FG.1 * FG.1) :
    (SimpleGraph.encodeFinGraph FG).getD idx false =
      let hn : 0 < FG.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx
      let _ := Classical.decRel FG.2.Adj
      decide (FG.2.Adj ⟨idx / FG.1, Nat.div_lt_of_lt_mul hidx⟩
        ⟨idx % FG.1, Nat.mod_lt idx hn⟩) := by
  have hn : 0 < FG.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hidx
  have heq : (idx / FG.1) * FG.1 + idx % FG.1 = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx FG.1
  simpa [heq] using encodeFinGraph_getD_entry FG
    ⟨idx / FG.1, Nat.div_lt_of_lt_mul hidx⟩ ⟨idx % FG.1, Nat.mod_lt idx hn⟩

private lemma count_orderedEdges_eq_filter (FG : SimpleGraph.FinGraph) :
    ((List.range (FG.1 * FG.1)).filter (fun idx ↦
        decide (idx / FG.1 < idx % FG.1) &&
          (SimpleGraph.encodeFinGraph FG).getD idx false)).length =
      let _ := Classical.decRel FG.2.Adj; (orderedEdges FG.2).card := by
  let _ := Classical.decRel FG.2.Adj
  let p : ℕ → Bool := fun idx ↦
    decide (idx / FG.1 < idx % FG.1) && (SimpleGraph.encodeFinGraph FG).getD idx false
  have hnodup : ((List.range (FG.1 * FG.1)).filter p).Nodup := List.nodup_range.filter p
  rw [← List.toFinset_card_of_nodup hnodup]
  have hfin : ((List.range (FG.1 * FG.1)).filter p).toFinset =
      (Finset.range (FG.1 * FG.1)).filter (fun idx ↦ p idx = true) := by
    ext x; simp
  rw [hfin]
  symm
  refine Finset.card_bij (fun e _ ↦ e.1.1 * FG.1 + e.2.1) (fun ⟨u, v⟩ he ↦ ?_) ?_ ?_
  · obtain ⟨huv, hadj⟩ := mem_orderedEdges_iff.mp he
    have hlt : u.1 * FG.1 + v.1 < FG.1 * FG.1 := by
      calc
        u.1 * FG.1 + v.1 < u.1 * FG.1 + FG.1 := Nat.add_lt_add_left v.2 _
        _ = (u.1 + 1) * FG.1 := by rw [Nat.add_one_mul]
        _ ≤ FG.1 * FG.1 := Nat.mul_le_mul_right FG.1 u.2
    have hpos : 0 < FG.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlt
    have hdiv : (u.1 * FG.1 + v.1) / FG.1 = u.1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.2, Nat.add_zero]
    have hmod : (u.1 * FG.1 + v.1) % FG.1 = v.1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨hlt, ?_⟩
    simp only [p, hdiv, hmod, huv, decide_true, Bool.true_and, encodeFinGraph_getD_entry FG u v]
    exact decide_eq_true hadj
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    have hpos : 0 < FG.1 := Nat.zero_lt_of_lt u₁.2
    have hdiv : ∀ u v : Fin FG.1, (u.1 * FG.1 + v.1) / FG.1 = u.1 := fun u v ↦ by
      rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.2, Nat.add_zero]
    have hmod : ∀ u v : Fin FG.1, (u.1 * FG.1 + v.1) % FG.1 = v.1 := fun u v ↦ by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.2]
    have hu : u₁.1 = u₂.1 := by rw [← hdiv u₁ v₁, heq, hdiv u₂ v₂]
    have hv : v₁.1 = v₂.1 := by rw [← hmod u₁ v₁, heq, hmod u₂ v₂]
    exact Prod.ext (Fin.ext hu) (Fin.ext hv)
  · intro idx hidx
    rw [Finset.mem_filter, Finset.mem_range] at hidx
    rcases hidx with ⟨hlt, hp⟩
    have hpos : 0 < FG.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlt
    simp only [p, encodeFinGraph_getD_idx FG hlt, Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨(⟨idx / FG.1, Nat.div_lt_of_lt_mul hlt⟩, ⟨idx % FG.1, Nat.mod_lt idx hpos⟩),
      mem_orderedEdges_iff.mpr ⟨hp.1, hp.2⟩, ?_⟩
    dsimp only
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx FG.1

/-- `independentSetToPointLineMatching3D` is computable in polynomial time from
`Computability.encodeIndependentSet` to `encodePointLineMatching3D`. -/
theorem computableInPolyTime_independentSetToPointLineMatching3D :
    ComputableInPolyTime encodeIndependentSet encodePointLineMatching3D
      independentSetToPointLineMatching3D := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  have hn := computableInPolyTime_numVertices_independentSet
  have hℓ := computableInPolyTime_target_independentSet
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun q : IndependentSetInstance × ℕ ↦ q.1.1.1) :=
    pfst.comp hn
  have hidx : ComputableInPolyTime enc1 unaryUnit (fun q : IndependentSetInstance × ℕ ↦ q.2) :=
    psnd
  have hbits1 : ComputableInPolyTime enc1 (id : List Bool → List Bool)
      (fun q : IndependentSetInstance × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1) :=
    pfst.comp hbits
  have hwA := pdiv hidx (psub hn1 (pconst 1))
  have hiA := pmod hidx (psub hn1 (pconst 1))
  have hcA := padd (pmul hwA hn1) hiA
  have hpartA := (pmul hn (psub hn (pconst 1))).build_flatMap_bool (ptriple hcA hcA hwA)
  have hwB := pdiv hidx (psub hn1 (pconst 2))
  have hjB := pmod hidx (psub hn1 (pconst 2))
  have hxB := padd (pmul hwB hn1) hjB
  have hpartB := (pmul hn (psub hn (pconst 2))).build_flatMap_bool
    (ptriple hxB (padd hxB (pconst 1)) hwB)
  have hu := pdiv hidx hn1
  have hv := pmod hidx hn1
  have hcondE := (plt hu hv).and (pgetD hbits1 hidx)
  have hsu := padd (pmul hu hn1) (psub hv (pconst 1))
  have hsv := padd (pmul hv hn1) hu
  have huvIdx := padd (pmul hu hn1) hv
  have hxy := padd (pmul hn1 hn1) huvIdx
  have hz := padd hn1 huvIdx
  have hfour := papp (papp (papp (ptriple hsu hsu hz) (ptriple hxy hsu hz))
    (ptriple hxy hsv hz)) (ptriple hsv hsv hz)
  have hpartE := (pmul hn hn).build_flatMap_bool (ComputableInPolyTime.ite hcondE hfour (pconst []))
  have hm := (pmul hn hn).count_lt hcondE
  have hf₁ := ComputableInPolyTime.ite (plt hn (pconst 2)) (pconst [])
    (papp (papp hpartA hpartB) hpartE)
  have hf₂ := ComputableInPolyTime.ite (plt hn (pconst 2))
    (ComputableInPolyTime.ite (ple hℓ hn) (pconst 0) (pconst 1))
    (padd (padd (pmul hn (psub hn (pconst 2))) hℓ) (pmul (pconst 2) hm))
  refine pprodEncode hf₁ hf₂ (fun I ↦ ?_) (fun I ↦ ?_)
  · rcases I with ⟨⟨n, G⟩, ℓ⟩
    let _ := Classical.decRel G.Adj
    dsimp only [independentSetToPointLineMatching3D]
    by_cases hn2 : n < 2
    · simp [hn2, encodePointList]
    · simp only [hn2, ↓reduceIte, decide_false, Bool.false_eq_true, encodePointList_def,
        reductionPointList_def, List.flatMap_append, List.flatMap_map, List.flatMap_assoc]
      congr 1
      refine List.flatMap_congr fun idx hmem ↦ ?_
      have hlt : idx < n * n := List.mem_range.mp hmem
      have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hlt
      have hu_lt : idx / n < n := Nat.div_lt_of_lt_mul hlt
      have hv_lt : idx % n < n := Nat.mod_lt idx hpos
      simp only [hu_lt, hv_lt, and_self, ↓reduceDIte, encodeFinGraph_getD_idx ⟨n, G⟩ hlt]
      by_cases hadj : idx / n < idx % n ∧ G.Adj ⟨idx / n, hu_lt⟩ ⟨idx % n, hv_lt⟩
      · simp [hadj, edgeInnerTriples, List.append_assoc]
      · have hL : (if idx / n < idx % n ∧ G.Adj ⟨idx / n, hu_lt⟩ ⟨idx % n, hv_lt⟩ then
            edgeInnerTriples n (idx / n) (idx % n) else []) = [] :=
          ite_eq_right_iff.mpr fun h ↦ False.elim (hadj h)
        have hR_cond : (decide (idx / n < idx % n) &&
            (let _ := hpos
             let _ := Classical.decRel G.Adj
             decide (G.Adj ⟨idx / n, hu_lt⟩ ⟨idx % n, hv_lt⟩))) ≠ true := by
          intro h
          dsimp only at h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact hadj h
        rw [hL, List.flatMap_nil, ite_eq_right_iff.mpr fun h ↦ False.elim (hR_cond h)]
  · rcases I with ⟨⟨n, G⟩, ℓ⟩
    let _ := Classical.decRel G.Adj
    dsimp only [independentSetToPointLineMatching3D]
    by_cases hn2 : n < 2
    · by_cases hℓn : ℓ ≤ n <;> simp [hn2, hℓn]
    · simp only [hn2, ↓reduceIte, decide_false, Bool.false_eq_true]
      have hcnt := count_orderedEdges_eq_filter ⟨n, G⟩
      dsimp only at hcnt
      rw [hcnt]

/-- Polynomial-time many-one reduction from `Computability.independentSetLanguage` to
`pointLineMatching3DLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_pointLineMatching3D :
    PolyTimeManyOneReducible encodeIndependentSet encodePointLineMatching3D
      independentSetLanguage pointLineMatching3DLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToPointLineMatching3D,
      computableInPolyTime_independentSetToPointLineMatching3D,
      fun I ↦ (independentSetToPointLineMatching3D_mem_iff I).symm⟩

/-- Star graph on `Fin (L.length + 1)` encoding a bit-string `L : List Bool`: vertex `0` is
adjacent to vertex `i + 1` (`0 ≤ i < L.length`) if and only if `L.getD i false = true`. -/
def starGraph (L : List Bool) : SimpleGraph (Fin (L.length + 1)) where
  Adj u v :=
    (u.1 = 0 ∧ 0 < v.1 ∧ L.getD (v.1 - 1) false = true) ∨
      (v.1 = 0 ∧ 0 < u.1 ∧ L.getD (u.1 - 1) false = true)
  symm := ⟨fun _ _ h ↦ h.elim Or.inr Or.inl⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h0, hpos, _⟩ | ⟨h0, hpos, _⟩ <;> omega⟩

/-- Polynomial-time section embedding `PointLineMatching3DInstance` into
`Computability.IndependentSetInstance` by encoding `encodePointList pts` in the neighborhood of
vertex `0` of `starGraph`. -/
def embedPointLineMatching3D (y : PointLineMatching3DInstance) : IndependentSetInstance :=
  let L := encodePointList y.1
  (⟨L.length + 1, starGraph L⟩, y.2)

/-- Extracts the bit-string stored in the neighborhood of vertex `0` of a finite graph `FG`
(for indices `0 ≤ i < FG.1 - 1`, bit `i` is `true` iff `0` is adjacent to `i + 1`). -/
noncomputable def extractStarBits (FG : SimpleGraph.FinGraph) : List Bool :=
  let _ := Classical.decRel FG.2.Adj
  (List.range (FG.1 - 1)).map fun i ↦
    if h : i + 1 < FG.1 then decide (FG.2.Adj ⟨0, by omega⟩ ⟨i + 1, h⟩) else false

private lemma extractStarBits_starGraph (L : List Bool) :
    extractStarBits ⟨L.length + 1, starGraph L⟩ = L := by
  dsimp only [extractStarBits]
  rw [Nat.add_sub_cancel]
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  simp only [List.length_map, List.length_range] at hi1
  have hi_succ : i + 1 < L.length + 1 := Nat.succ_lt_succ hi1
  simp only [List.getElem_map, List.getElem_range, hi_succ, ↓reduceDIte, starGraph,
    Nat.succ_pos, Nat.add_sub_cancel, true_and, Nat.succ_ne_zero, false_and, or_false]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, Option.getD_some]
  cases L[i]'hi2 <;> decide

/-- Polynomial-time retraction from `Computability.IndependentSetInstance` to
`PointLineMatching3DInstance`, decoding the star-neighborhood bit-string of vertex `0` via
`decodePointList`. -/
noncomputable def retractPointLineMatching3D
    (I : IndependentSetInstance) : PointLineMatching3DInstance :=
  (decodePointList (extractStarBits I.1), I.2)

/-- Exact section-retraction round-trip:
`retractPointLineMatching3D (embedPointLineMatching3D y) = y` for every
`y : PointLineMatching3DInstance`. -/
@[simp]
theorem retractPointLineMatching3D_embedPointLineMatching3D (y : PointLineMatching3DInstance) :
    retractPointLineMatching3D (embedPointLineMatching3D y) = y := by
  rcases y with ⟨pts, t⟩
  simp [embedPointLineMatching3D, retractPointLineMatching3D, extractStarBits_starGraph]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.1) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

/-- `embedPointLineMatching3D` is computable in polynomial time from `encodePointLineMatching3D` to
`Computability.encodeIndependentSet`. -/
theorem computableInPolyTime_embedPointLineMatching3D :
    ComputableInPolyTime encodePointLineMatching3D encodeIndependentSet
      embedPointLineMatching3D := by
  have hL : ComputableInPolyTime encodePointLineMatching3D (id : List Bool → List Bool)
      (fun y ↦ encodePointList y.1) :=
    (pfst (ea := encodePointList) (eb := unaryUnit)).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hN1 : ComputableInPolyTime encodePointLineMatching3D unaryUnit
      (fun y ↦ (encodePointList y.1).length + 1) :=
    padd (hL.comp (computableInPolyTime_length (id : List Bool → List Bool))) (pconst 1)
  let enc1 := encodeProdList encodePointLineMatching3D unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hL2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (PointLineMatching3DInstance × ℕ) × ℕ ↦ encodePointList q.1.1.1) :=
    (pfst.comp pfst).comp hL
  have hu : ComputableInPolyTime enc2 unaryUnit
      (fun q : (PointLineMatching3DInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hv : ComputableInPolyTime enc2 unaryUnit
      (fun q : (PointLineMatching3DInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hedge :=
    (((peq hu (pconst 0)).and (plt (pconst 0) hv)).and (pgetD hL2 (psub hv (pconst 1)))).or
      (((peq hv (pconst 0)).and (plt (pconst 0) hu)).and (pgetD hL2 (psub hu (pconst 1))))
  have hrow := (pfst.comp hN1).build_bool_list hedge
  have hmat := hN1.build_flatMap_bool hrow
  refine pprodEncode hmat (psnd (ea := encodePointList) (eb := unaryUnit))
      (fun y ↦ ?_) (fun _ ↦ rfl)
  rw [SimpleGraph.encodeFinGraph_def]
  dsimp only [embedPointLineMatching3D]
  refine flatMap_finRange_eq_range ((encodePointList y.1).length + 1) _ _ fun u ↦ ?_
  refine map_finRange_eq_range ((encodePointList y.1).length + 1) _ _ fun v ↦ ?_
  classical
  apply Bool.eq_iff_iff.mpr
  simp [starGraph, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private def truesBefore (L : List Bool) (i : ℕ) : ℕ :=
  ((List.range i).filter (fun j ↦ L.getD j false)).length

private def trimAux (m : ℕ) (L : List Bool) : List Bool :=
  (List.range L.length).flatMap fun i ↦
    if decide (truesBefore L i < m) then [L.getD i false] else []

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma getD_encodeZeroUnary_append_lt (k : ℕ) (rest : List Bool) {j : ℕ} (hj : j < k) :
    (encodeZeroUnary k ++ rest).getD j false = false := by
  rw [encodeZeroUnary, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hj]), List.getElem?_replicate]
  simp [hj]

private lemma getD_encodeZeroUnary_append_eq (k : ℕ) (rest : List Bool) :
    (encodeZeroUnary k ++ rest).getD k false = true := by
  rw [encodeZeroUnary, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

private lemma getD_encodeZeroUnary_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    (encodeZeroUnary k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp [encodeZeroUnary])]
  simp [encodeZeroUnary, show k + 1 + q - (k + 1) = q by omega]

private lemma truesBefore_encodeZeroUnary_append_le (k : ℕ) (rest : List Bool) {i : ℕ}
    (hi : i ≤ k) : truesBefore (encodeZeroUnary k ++ rest) i = 0 := by
  rw [truesBefore, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j hj
  have hjk : j < k := (List.mem_range.mp hj).trans_le hi
  rw [getD_encodeZeroUnary_append_lt k rest hjk]
  decide

private lemma truesBefore_encodeZeroUnary_append_add (k : ℕ) (rest : List Bool) (q : ℕ) :
    truesBefore (encodeZeroUnary k ++ rest) (k + 1 + q) = truesBefore rest q + 1 := by
  rw [truesBefore, list_range_add (k + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range k).filter fun j ↦ (encodeZeroUnary k ++ rest).getD j false).length =
      0 := truesBefore_encodeZeroUnary_append_le k rest le_rfl
  have h2 : ([k].filter fun j ↦ (encodeZeroUnary k ++ rest).getD j false).length = 1 := by
    rw [List.filter_cons, getD_encodeZeroUnary_append_eq]; simp
  have h3 : (((List.range q).map (k + 1 + ·)).filter
      fun j ↦ (encodeZeroUnary k ++ rest).getD j false).length = truesBefore rest q := by
    rw [List.filter_map, List.length_map, truesBefore]
    congr 1; refine List.filter_congr fun j _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [getD_encodeZeroUnary_append_add]
  omega

private lemma trimAux_zero (L : List Bool) : trimAux 0 L = [] := by
  simp [trimAux]

private lemma trimAux_succ_encodeZeroUnary_append (m k : ℕ) (rest : List Bool) :
    trimAux (m + 1) (encodeZeroUnary k ++ rest) = encodeZeroUnary k ++ trimAux m rest := by
  have hlen : (encodeZeroUnary k ++ rest).length = (k + 1) + rest.length := by
    simp [encodeZeroUnary]; omega
  rw [trimAux, hlen, list_range_add (k + 1) rest.length, List.flatMap_append, List.flatMap_map]
  congr 1
  · have hpre : ((List.range (k + 1)).flatMap fun i ↦
        if decide (truesBefore (encodeZeroUnary k ++ rest) i < m + 1) then
          [(encodeZeroUnary k ++ rest).getD i false] else []) =
        (List.range (k + 1)).map fun i ↦ (encodeZeroUnary k).getD i false := by
      rw [List.map_eq_flatMap]
      refine List.flatMap_congr fun i hi ↦ ?_
      have hik : i < k + 1 := List.mem_range.mp hi
      have hlt_pre : i < (encodeZeroUnary k).length := by simp [encodeZeroUnary, hik]
      rw [truesBefore_encodeZeroUnary_append_le k rest (by omega)]
      simp only [Nat.zero_lt_succ, decide_true, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hlt_pre]
    rw [hpre]
    exact List.ext_getElem (by simp [encodeZeroUnary]) fun i hi1 hi2 ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
  · refine List.flatMap_congr fun q _ ↦ ?_
    rw [truesBefore_encodeZeroUnary_append_add, getD_encodeZeroUnary_append_add]
    simp

private lemma trimAux_encodePointList_append (pts : List (ℕ × ℕ × ℕ)) (rem : List Bool) :
    trimAux (3 * pts.length) (encodePointList pts ++ rem) = encodePointList pts := by
  induction pts with
  | nil => simp [encodePointList, trimAux_zero]
  | cons p ps ih =>
    rw [List.length_cons, show 3 * (ps.length + 1) = ((3 * ps.length + 1) + 1) + 1 by omega,
      encodePointList, List.flatMap_cons, ← encodePointList_def, encodeTriple_eq_encodeZeroUnary,
      List.append_assoc, List.append_assoc, List.append_assoc,
      trimAux_succ_encodeZeroUnary_append, trimAux_succ_encodeZeroUnary_append,
      trimAux_succ_encodeZeroUnary_append, ih]
    simp [encodePointList, List.append_assoc]

private lemma count_true_replicate_false (k : ℕ) : (List.replicate k false).count true = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private lemma count_true_encodeZeroUnary (k : ℕ) : (encodeZeroUnary k).count true = 1 := by
  simp [encodeZeroUnary, count_true_replicate_false]

private lemma exists_remainder_decodePointListAux :
    ∀ (fuel : ℕ) (L : List Bool), L.length ≤ 3 * fuel →
      ∃ rem : List Bool, L = encodePointList (decodePointListAux fuel L) ++ rem ∧
        rem.count true < 3
  | 0, L, hlen => by
    have hL : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hL; exact ⟨[], rfl, by decide⟩
  | fuel + 1, L, hlen => by
    rw [decodePointListAux]
    rcases h1 : decodeZeroUnary L with _ | ⟨x, r1⟩
    · dsimp only
      exact ⟨L, by simp [encodePointList],
        by rw [count_true_eq_zero_of_decodeZeroUnary_none h1]; decide⟩
    · dsimp only
      have hL1 := eq_encodeZeroUnary_append_of_decodeZeroUnary h1
      rcases h2 : decodeZeroUnary r1 with _ | ⟨y, r2⟩
      · dsimp only
        refine ⟨L, by simp [encodePointList], ?_⟩
        rw [hL1, List.count_append, count_true_eq_zero_of_decodeZeroUnary_none h2,
          count_true_encodeZeroUnary]
        decide
      · dsimp only
        have hr1 := eq_encodeZeroUnary_append_of_decodeZeroUnary h2
        rcases h3 : decodeZeroUnary r2 with _ | ⟨z, r3⟩
        · dsimp only
          refine ⟨L, by simp [encodePointList], ?_⟩
          rw [hL1, hr1, List.count_append, List.count_append,
            count_true_eq_zero_of_decodeZeroUnary_none h3, count_true_encodeZeroUnary,
            count_true_encodeZeroUnary]
          decide
        · dsimp only
          have hr2 := eq_encodeZeroUnary_append_of_decodeZeroUnary h3
          have hL3 : L = encodeTriple (x, y, z) ++ r3 := by
            rw [hL1, hr1, hr2, encodeTriple_eq_encodeZeroUnary, List.append_assoc,
              List.append_assoc]
          have hr3_len : r3.length ≤ 3 * fuel := by
            have htlen : 3 ≤ (encodeTriple (x, y, z)).length := by simp [encodeTriple]; omega
            rw [hL3, List.length_append] at hlen; omega
          obtain ⟨rem, hrem, hcnt⟩ := exists_remainder_decodePointListAux fuel r3 hr3_len
          refine ⟨rem, ?_, hcnt⟩
          rw [hL3, encodePointList, List.flatMap_cons, ← encodePointList_def,
            List.append_assoc, ← hrem]

private lemma truesBefore_length_eq_count_true (L : List Bool) :
    truesBefore L L.length = L.count true := by
  have hmap_cnt : ∀ (xs : List ℕ) (f : ℕ → Bool),
      (xs.map f).count true = (xs.filter f).length := fun xs f ↦ by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases hx : f x <;> simp [hx, ih]
  have hL : (List.range L.length).map (fun j ↦ L.getD j false) = L :=
    List.ext_getElem (by simp) fun j hj1 hj2 ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
  rw [truesBefore, ← hmap_cnt, hL]

private lemma count_true_encodePointList (pts : List (ℕ × ℕ × ℕ)) :
    (encodePointList pts).count true = 3 * pts.length := by
  induction pts with
  | nil => rfl
  | cons p ps ih =>
    rw [encodePointList, List.flatMap_cons, List.count_append, ← encodePointList_def, ih,
      List.length_cons]
    have hp : (encodeTriple p).count true = 3 := by
      simp [encodeTriple, count_true_replicate_false]
    rw [hp]; omega

private lemma trimAux_eq_encodePointList_decodePointList (L : List Bool) :
    trimAux (3 * (truesBefore L L.length / 3)) L = encodePointList (decodePointList L) := by
  obtain ⟨rem, hL, hrem⟩ :=
    exists_remainder_decodePointListAux L.length L (by omega)
  rw [decodePointList]
  generalize decodePointListAux L.length L = pts at hL ⊢
  have hcnt : truesBefore L L.length / 3 = pts.length := by
    rw [truesBefore_length_eq_count_true, hL, List.count_append, count_true_encodePointList]
    omega
  rw [hcnt, hL, trimAux_encodePointList_append]

/-- `retractPointLineMatching3D` is computable in polynomial time from
`Computability.encodeIndependentSet` to `encodePointLineMatching3D`. -/
theorem computableInPolyTime_retractPointLineMatching3D :
    ComputableInPolyTime encodeIndependentSet encodePointLineMatching3D
      retractPointLineMatching3D := by
  have hn := computableInPolyTime_numVertices_independentSet
  have hbits : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph I.1) :=
    computableInPolyTime_graph_independentSet.comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hstar : ComputableInPolyTime encodeIndependentSet (id : List Bool → List Bool)
      (fun I ↦ extractStarBits I.1) := by
    refine ((psub hn (pconst 1)).build_bool_list
      (pgetD (pfst.comp hbits) (padd psnd (pconst 1)))).of_eq fun I ↦ ?_
    dsimp only [extractStarBits]
    refine List.map_congr_left fun i hi ↦ ?_
    have hi_lt : i < I.1.1 - 1 := List.mem_range.mp hi
    have hsucc : i + 1 < I.1.1 := by omega
    have hentry := encodeFinGraph_getD_entry I.1 ⟨0, by omega⟩ ⟨i + 1, hsucc⟩
    simpa [hsucc] using hentry
  let idB : List Bool → List Bool := id
  have hlen := computableInPolyTime_length idB
  have htot : ComputableInPolyTime idB unaryUnit (fun L ↦ truesBefore L L.length) :=
    hlen.count_lt (pgetD pfst psnd)
  have hkeep : ComputableInPolyTime idB unaryUnit (fun L ↦ 3 * (truesBefore L L.length / 3)) :=
    pmul (pconst 3) (pdiv htot (pconst 3))
  let encLI := encodeProdList idB unaryUnit
  have hbef : ComputableInPolyTime encLI unaryUnit (fun p : List Bool × ℕ ↦ truesBefore p.1 p.2) :=
    psnd.count_lt (pgetD (pfst.comp pfst) psnd)
  have hchunk := ComputableInPolyTime.ite (plt hbef (pfst.comp hkeep))
    ((pgetD pfst psnd).comp computableInPolyTime_list_encodeBool_to_list) (pconst [])
  have htrim : ComputableInPolyTime idB idB
      (fun L ↦ trimAux (3 * (truesBefore L L.length / 3)) L) :=
    hlen.build_flatMap_bool hchunk
  refine pprodEncode (hstar.comp htrim) computableInPolyTime_target_independentSet
    (fun I ↦ by
      dsimp only [Function.comp_apply, retractPointLineMatching3D]
      exact (trimAux_eq_encodePointList_decodePointList (extractStarBits I.1)).symm)
    (fun _ ↦ rfl)

/-- **Unconditional $\mathrm{NP}$-Hardness of Matching on $(3, 1)$-Hypergraphs**: the 3D
axis-parallel point-line ($(3, 1)$-hypergraph) matching decision problem
`pointLineMatching3DLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodePointLineMatching3D`. -/
theorem pointLineMatching3DLanguage_isNPHard :
    IsNPHard encodePointLineMatching3D pointLineMatching3DLanguage :=
  independentSetLanguage_isNPHard.of_retract_manyOneReducible
    polyTimeManyOneReducible_independentSet_pointLineMatching3D
    embedPointLineMatching3D retractPointLineMatching3D
    computableInPolyTime_embedPointLineMatching3D
    computableInPolyTime_retractPointLineMatching3D
    retractPointLineMatching3D_embedPointLineMatching3D

/-- Concrete positive witness transfer under `independentSetToPointLineMatching3D`: the image of
`Computability.yesWitnessIndependentSet` belongs to `pointLineMatching3DLanguage`. -/
theorem independentSetToPointLineMatching3D_yesWitness_mem :
    independentSetToPointLineMatching3D yesWitnessIndependentSet ∈
      pointLineMatching3DLanguage :=
  (independentSetToPointLineMatching3D_mem_iff yesWitnessIndependentSet).mpr
    yesWitnessIndependentSet_mem

/-- Concrete negative witness transfer under `independentSetToPointLineMatching3D`: the image of
`Computability.noWitnessIndependentSet` does not belong to `pointLineMatching3DLanguage`. -/
theorem independentSetToPointLineMatching3D_noWitness_not_mem :
    independentSetToPointLineMatching3D noWitnessIndependentSet ∉
      pointLineMatching3DLanguage :=
  fun h ↦ noWitnessIndependentSet_not_mem
    ((independentSetToPointLineMatching3D_mem_iff noWitnessIndependentSet).mp h)

end PolyTimeAndNPHardness

end Papers.arxiv_2111_13555
