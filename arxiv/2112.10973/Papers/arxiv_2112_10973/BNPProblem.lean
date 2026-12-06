module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2112_10973.CompactKernel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Neighborhood Partitioning (`BNP`) Decision Problem and Encoding

Defines the binary-encoded decision problem `BNP` (`main.tex:645-663`) and its specializations used
in Theorem `thm:hardness-bnp` (`main.tex:669-759`) and Theorem `thm:bnp-fpt` (`main.tex:926-944`):

* `BNPInstance` and binary encoding `encBNPInstance` (`Graph × List ℕ × ℕ`),
* `BNP` (via the equivalent square-sum threshold of Theorem `thm:min-var-square-relation`),
* `BNPMaxDistEqTwo`, `BNPMaxDistLeTwo`, `BNPTwoLandmarks`,
* `BNPBoundedDeg Δ` and the equidistant-vertex parameter `bnpEquidistantCount`.
-/

public section

namespace Papers.arxiv_2112_10973

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of the decision version of Balanced Neighborhood Partitioning (`BNP`,
`main.tex:645-663`): a graph `graph`, landmark list `landmarks`, and integer threshold `bound` on
the square sum `∑ u ∈ L, |A_u|^2` (equivalent to the variance threshold by Theorem
`thm:min-var-square-relation`). -/
@[ext]
structure BNPInstance where
  /-- The input graph. -/
  graph : Graph
  /-- The list of landmark vertex labels. -/
  landmarks : List ℕ
  /-- Upper bound on the piece square sum `∑ u ∈ L, |A_u|^2`. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation of `BNPInstance` used for its binary encoding. -/
private def bnpToTuple (x : BNPInstance) : (Graph × List ℕ) × ℕ :=
  ((x.graph, x.landmarks), x.bound)

/-- Binary encoding of `BNPInstance`. -/
def encBNPInstance : BNPInstance ↪ List Bool :=
  ⟨fun x ↦ encPair (encPair encGraph (encList encNat)) encNat (bnpToTuple x), by
    intro a b h
    have ht := (encPair (encPair encGraph (encList encNat)) encNat).injective h
    rcases a with ⟨g1, l1, b1⟩
    rcases b with ⟨g2, l2, b2⟩
    simp only [bnpToTuple, Prod.mk.injEq] at ht
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ht
    rfl⟩

/-- The encoded graph length is at most the encoded `BNPInstance` length. -/
theorem length_encGraph_le_encBNPInstance (x : BNPInstance) :
    (encGraph x.graph).length ≤ (encBNPInstance x).length := by
  simp only [encBNPInstance, bnpToTuple, Function.Embedding.coeFn_mk, length_encPair]
  omega

/-- Constructing `BNPInstance` from polynomial-time components is polynomial-time. -/
theorem computableInPolyTime_bnpMk {α : Type} {enc : α ↪ List Bool}
    {g : α → Graph} {ls : α → List ℕ} {b : α → ℕ}
    (hg : ComputableInPolyTime g enc encGraph)
    (hls : ComputableInPolyTime ls enc (encList encNat))
    (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun a ↦ BNPInstance.mk (g a) (ls a) (b a)) enc encBNPInstance :=
  ComputableInPolyTime.of_enc_eq ((hg.prod hls).prod hb) fun _ ↦ rfl

private theorem computableInPolyTime_bnpToTuple :
    ComputableInPolyTime bnpToTuple encBNPInstance
      (encPair (encPair encGraph (encList encNat)) encNat) :=
  ComputableInPolyTime.of_enc_eq (id' (encIn := encBNPInstance)) fun _ ↦ rfl

/-- Projecting `BNPInstance.graph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bnpGraph :
    ComputableInPolyTime BNPInstance.graph encBNPInstance encGraph := by
  have h1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ ↦ p.1.1)
      (encPair (encPair encGraph (encList encNat)) encNat) encGraph := by fun_prop
  exact h1.comp computableInPolyTime_bnpToTuple

/-- Projecting `BNPInstance.landmarks` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bnpLandmarks :
    ComputableInPolyTime BNPInstance.landmarks encBNPInstance (encList encNat) := by
  have h1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ ↦ p.1.2)
      (encPair (encPair encGraph (encList encNat)) encNat) (encList encNat) := by fun_prop
  exact h1.comp computableInPolyTime_bnpToTuple

/-- Projecting `BNPInstance.bound` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bnpBound :
    ComputableInPolyTime BNPInstance.bound encBNPInstance encNat := by
  have h1 : ComputableInPolyTime (fun p : (Graph × List ℕ) × ℕ ↦ p.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encNat := by fun_prop
  exact h1.comp computableInPolyTime_bnpToTuple

/-- The finite set of landmark vertices of a `BNPInstance` inside `{v // v ∈ x.graph.vertices}`. -/
noncomputable def bnpLandmarkFinset (x : BNPInstance) : Finset {v // v ∈ x.graph.vertices} :=
  Finset.univ.filter fun v ↦ v.1 ∈ x.landmarks

/-- Membership in `bnpLandmarkFinset`. -/
@[simp]
theorem mem_bnpLandmarkFinset {x : BNPInstance} {v : {u // u ∈ x.graph.vertices}} :
    v ∈ bnpLandmarkFinset x ↔ v.1 ∈ x.landmarks := by
  classical
  simp [bnpLandmarkFinset]

/-- **Balanced Neighborhood Partitioning (`BNP`)** decision problem (`main.tex:645-663`):
nonempty graphs with a valid landmark set `L ⊆ V(G)` admitting a neighborhood partitioning with
square sum `∑_{u ∈ L} |A_u|^2 ≤ bound`. -/
def BNP : Set BNPInstance :=
  { x | x.graph.vertices ≠ [] ∧ (∀ u ∈ x.landmarks, u ∈ x.graph.vertices) ∧
    (bnpLandmarkFinset x).Nonempty ∧
    IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) ∧
    ∃ assign : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices},
      IsNeighborhoodPartition x.graph.induced (bnpLandmarkFinset x) assign ∧
      pieceSquareSum (bnpLandmarkFinset x) assign ≤ x.bound }

/-- Characterization of membership in `BNP`. -/
theorem mem_BNP_iff {x : BNPInstance} :
    x ∈ BNP ↔
      x.graph.vertices ≠ [] ∧ (∀ u ∈ x.landmarks, u ∈ x.graph.vertices) ∧
      (bnpLandmarkFinset x).Nonempty ∧
      IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) ∧
      ∃ assign : {v // v ∈ x.graph.vertices} → {v // v ∈ x.graph.vertices},
        IsNeighborhoodPartition x.graph.induced (bnpLandmarkFinset x) assign ∧
        pieceSquareSum (bnpLandmarkFinset x) assign ≤ x.bound :=
  Iff.rfl

/-- Variance equivalence of the `BNP` threshold via Theorem `thm:min-var-square-relation`. -/
theorem pieceSquareSum_le_iff_pieceVariance_le {V : Type*} [Fintype V] [DecidableEq V]
    {L : Finset V} (hL : L.Nonempty) {assign : V → V} (hmap : ∀ v, assign v ∈ L) (B : ℕ) :
    pieceSquareSum L assign ≤ B ↔
      pieceVariance L assign ≤
        (B : ℝ) / (L.card : ℝ) - ((Fintype.card V : ℝ) / (L.card : ℝ)) ^ 2 := by
  rw [pieceVariance_eq_pieceSquareSum_div hL hmap]
  have hpos : (0 : ℝ) < L.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hL)
  constructor
  · intro h
    have hdiv : (pieceSquareSum L assign : ℝ) / (L.card : ℝ) ≤ (B : ℝ) / (L.card : ℝ) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hpos.le
    linarith
  · intro h
    have hdiv : (pieceSquareSum L assign : ℝ) / (L.card : ℝ) ≤ (B : ℝ) / (L.card : ℝ) := by
      linarith
    have hR : (pieceSquareSum L assign : ℝ) ≤ (B : ℝ) := (div_le_div_iff_of_pos_right hpos).mp hdiv
    exact Nat.cast_le.mp hR

/-- **`BNP` with `max_{v ∈ V} d(v, L) = 2`** (`thm:hardness-bnp`, `main.tex:671`). -/
def BNPMaxDistEqTwo : Set BNPInstance :=
  { x | x ∈ BNP ∧ maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) = 2 }

/-- Characterization of membership in `BNPMaxDistEqTwo`. -/
theorem mem_BNPMaxDistEqTwo_iff {x : BNPInstance} :
    x ∈ BNPMaxDistEqTwo ↔
      x ∈ BNP ∧ maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) = 2 := by
  rfl

/-- **`BNP` with `max_{v ∈ V} d(v, L) ≤ 2`** (Lemma 11, `main.tex:688-690`). -/
def BNPMaxDistLeTwo : Set BNPInstance :=
  { x | x ∈ BNP ∧ maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) ≤ 2 }

/-- Characterization of membership in `BNPMaxDistLeTwo`. -/
theorem mem_BNPMaxDistLeTwo_iff {x : BNPInstance} :
    x ∈ BNPMaxDistLeTwo ↔
      x ∈ BNP ∧ maxDistToLandmarks x.graph.induced (bnpLandmarkFinset x) ≤ 2 := by
  rfl

/-- **`BNP` with `|L| = 2`** (Lemma 12 & `thm:hardness-bnp`, `main.tex:671`, `722-724`). -/
def BNPTwoLandmarks : Set BNPInstance :=
  { x | x ∈ BNP ∧ (bnpLandmarkFinset x).card = 2 }

/-- Characterization of membership in `BNPTwoLandmarks`. -/
theorem mem_BNPTwoLandmarks_iff {x : BNPInstance} :
    x ∈ BNPTwoLandmarks ↔ x ∈ BNP ∧ (bnpLandmarkFinset x).card = 2 := by
  rfl

/-- **`BNP` restricted to graphs of maximum degree at most `Δ`** (`thm:bnp-fpt`,
`main.tex:926-929`). -/
def BNPBoundedDeg (Δ : ℕ) : Set BNPInstance :=
  { x | x ∈ BNP ∧ maxDegree x.graph.induced ≤ Δ }

/-- Characterization of membership in `BNPBoundedDeg`. -/
theorem mem_BNPBoundedDeg_iff {Δ : ℕ} {x : BNPInstance} :
    x ∈ BNPBoundedDeg Δ ↔ x ∈ BNP ∧ maxDegree x.graph.induced ≤ Δ := by
  rfl

/-- Parameter `k` of Theorem `thm:bnp-fpt` (`main.tex:928`): the number of vertices equidistant from
at least two landmarks (zero if `L` is not a landmark set). -/
noncomputable def bnpEquidistantCount (x : BNPInstance) : ℕ := by
  classical
  exact if IsLandmarkSet x.graph.induced (bnpLandmarkFinset x) then
    (equidistantVerts x.graph.induced (bnpLandmarkFinset x)).card
  else 0

/-- Formula for `bnpEquidistantCount` on valid landmark sets. -/
theorem bnpEquidistantCount_of_isLandmarkSet {x : BNPInstance}
    (hL : IsLandmarkSet x.graph.induced (bnpLandmarkFinset x)) :
    bnpEquidistantCount x = (equidistantVerts x.graph.induced (bnpLandmarkFinset x)).card := by
  classical
  simp [bnpEquidistantCount, hL]

/-- `bnpEquidistantCount` defaults to `0` when `x.landmarks` is not a landmark set. -/
theorem bnpEquidistantCount_of_not_isLandmarkSet {x : BNPInstance}
    (hL : ¬ IsLandmarkSet x.graph.induced (bnpLandmarkFinset x)) :
    bnpEquidistantCount x = 0 := by
  classical
  simp [bnpEquidistantCount, hL]

/-- When `|V| = |L| * c`, a partitioning into `|L|` pieces has square sum at most `|L| * c^2` iff
every piece has exact size `c` (equality case of Cauchy–Schwarz). -/
theorem pieceSquareSum_le_mul_sq_iff {V : Type*} [Fintype V] [DecidableEq V]
    {L : Finset V} {assign : V → V} (hmap : ∀ v, assign v ∈ L) {c : ℕ}
    (hcard : Fintype.card V = L.card * c) :
    pieceSquareSum L assign ≤ L.card * c ^ 2 ↔ ∀ u ∈ L, (piece assign u).card = c := by
  have hsum : ∑ u ∈ L, (piece assign u).card = L.card * c := by
    rw [sum_card_piece hmap, hcard]
  have hid : ∑ u ∈ L, (((piece assign u).card : ℤ) - (c : ℤ)) ^ 2 =
      (pieceSquareSum L assign : ℤ) - (L.card : ℤ) * (c : ℤ) ^ 2 := by
    have hexp : ∀ u : V, (((piece assign u).card : ℤ) - (c : ℤ)) ^ 2 =
        ((piece assign u).card : ℤ) ^ 2 - 2 * (c : ℤ) * ((piece assign u).card : ℤ) +
          (c : ℤ) ^ 2 := fun _ ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    rw [pieceSquareSum_eq_sum]
    have hsumZ : (∑ u ∈ L, ((piece assign u).card : ℤ)) = (L.card : ℤ) * (c : ℤ) := by
      exact_mod_cast hsum
    rw [hsumZ]
    push_cast
    ring
  have hnonneg : ∀ u ∈ L, (0 : ℤ) ≤ (((piece assign u).card : ℤ) - (c : ℤ)) ^ 2 :=
    fun _ _ ↦ sq_nonneg _
  constructor
  · intro hle u hu
    have hsum_le : ∑ w ∈ L, (((piece assign w).card : ℤ) - (c : ℤ)) ^ 2 ≤ 0 := by
      rw [hid]
      have hleZ : (pieceSquareSum L assign : ℤ) ≤ (L.card : ℤ) * (c : ℤ) ^ 2 := by
        exact_mod_cast hle
      linarith
    have hsum_eq : ∑ w ∈ L, (((piece assign w).card : ℤ) - (c : ℤ)) ^ 2 = 0 :=
      le_antisymm hsum_le (Finset.sum_nonneg hnonneg)
    have hu0 : (((piece assign u).card : ℤ) - (c : ℤ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_eq u hu
    have hdiff : ((piece assign u).card : ℤ) - (c : ℤ) = 0 := sq_eq_zero_iff.mp hu0
    omega
  · intro hall
    rw [pieceSquareSum_eq_sum]
    have hEq : ∑ u ∈ L, (piece assign u).card ^ 2 = L.card * c ^ 2 := by
      calc ∑ u ∈ L, (piece assign u).card ^ 2
          = ∑ _u ∈ L, c ^ 2 := Finset.sum_congr rfl fun u hu ↦ by rw [hall u hu]
        _ = L.card * c ^ 2 := by simp
    exact hEq.le

end Papers.arxiv_2112_10973
