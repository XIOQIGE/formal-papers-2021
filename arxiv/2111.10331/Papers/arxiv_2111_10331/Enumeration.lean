module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tricia Muldoon Brown, "Maximum arrangements
   of nonattacking kings on the $2n\times 2n$ chessboard", arXiv:2111.10331 (v1),
   https://arxiv.org/abs/2111.10331. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10331.Defs
public import Papers.arxiv_2111_10331.BoardMax
public import Papers.arxiv_2111_10331.StripConcatenation
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Recursive Enumeration of Maximum Nonattacking King Arrangements (`arXiv:2111.10331v1`)

Exact enumeration of maximum nonattacking king arrangements on even-side $2n \times 2n$ square
chessboards and $2n \times 2m$ (and $2m \times 2n$) rectangular chessboards via vertical strip
decomposition and recursive $2^n \times (n + 1)$ counting matrices $M^\ell$, correctness of the
dynamic-programming algorithm, subset-pair complexity identities, and horizontal reflection
symmetry for Tricia Muldoon Brown, *Maximum arrangements of nonattacking kings on the
$2n \times 2n$ chessboard* (`arXiv:2111.10331v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10331.indepSetCount_kingGraph_rectBoard_even`,
  `Papers.arxiv_2111_10331.indepSetCount_kingGraph_rectBoard_even_swap`,
  `Papers.arxiv_2111_10331.card_maximumIndepSet_kingGraph_rectBoard_even`: exact count
  $K(n, m)$ of $(m \cdot n)$-king maximum independent arrangements on `rectBoard (2 * n) (2 * m)`
  and `rectBoard (2 * m) (2 * n)`.
- `Papers.arxiv_2111_10331.indepSetCount_kingGraph_squareBoard_even`,
  `Papers.arxiv_2111_10331.card_maximumIndepSet_kingGraph_squareBoard_even`: exact count
  $K(n) = \sum_{A \subseteq [n]} \sum_{k=1}^{n+1} m^n_{A, k}$ of $n^2$-king maximum independent
  arrangements on `squareBoard (2 * n)`.
- `Papers.arxiv_2111_10331.indepSetCount_kingGraph_squareBoard_two`,
  `Papers.arxiv_2111_10331.indepSetCount_kingGraph_squareBoard_four`,
  `Papers.arxiv_2111_10331.indepSetCount_kingGraph_squareBoard_six`: concrete maximum-arrangement
  counts $K(1) = 4$, $K(2) = 79$, and $K(3) = 3600$ on `squareBoard 2`, `squareBoard 4`, and
  `squareBoard 6`.
- `Papers.arxiv_2111_10331.kingCountAlgorithm_eq_evenBoardKingCount`,
  `Papers.arxiv_2111_10331.kingCountAlgorithm_eq_indepSetCount`: correctness of the explicit
  dynamic-programming algorithm `kingCountAlgorithm n`.
- `Papers.arxiv_2111_10331.sum_choose_mul_two_pow`,
  `Papers.arxiv_2111_10331.sum_card_powerset_topRowPowerset`,
  `Papers.arxiv_2111_10331.card_valid_quadruples_le`: subset-pair identity
  $\sum_{i=0}^n \binom{n}{i} 2^i = 3^n$ and dynamic-programming work bound.
- `Papers.arxiv_2111_10331.lowerColBound_reflect`,
  `Papers.arxiv_2111_10331.upperColBound_reflect`,
  `Papers.arxiv_2111_10331.kingCountMatrix_reflect`,
  `Papers.arxiv_2111_10331.kingCountMatrix_reflectCol_of_self_reflect`,
  `Papers.arxiv_2111_10331.sum_kingCountMatrix_reflectCol`: horizontal reflection symmetry
  $m^\ell_{\mathrm{refl}_n(A),\, n + 2 - k} = m^\ell_{A, k}$ and column-sum equality.

## Source correspondence

- `KingsProblem.tex` (`arXiv:2111.10331v1`):
  - Section 2, Theorem 1 (``, lines 492–504): inductive strip-stacking
    recurrence and enumeration $K(n)$ on the $2n \times 2n$ chessboard.
  - Section 2, Example 2 (lines 506–543): $K(3) = 3600$ on the $6 \times 6$ board (together with
    $K(1) = 4$ and $K(2) = 79$).
  - Section 2, Corollary 1 (lines 548–551): rectangular board enumeration $K(n, m)$ for $2m \times
    2n$ ($m \le n$, generalized to all $m, n \in \mathbb{N}$).
  - Section 2, Algorithm 1 (``, lines 555–562) & complexity/symmetry remarks
    (line 564): correctness of `kingCountAlgorithm`, $\sum_{i=0}^n \binom{n}{i} 2^i = 3^n$, and
    horizontal column reflection $(A, k) \mapsto (\mathrm{refl}_n(A), n + 2 - k)$.

## Formalization notes

See `Papers/arxiv_2111_10331/README.md` (`## Formalization Notes`) for notes on Example 1
(`n = 8` vs `n = 7`) and horizontal reflection symmetry (`(reflectTopRow n A, reflectCol n k)` vs
row-fixed column equality).
-/

public section

namespace Papers.arxiv_2111_10331

open Combinatorics.Chessboard SimpleGraph

/-! ### Multi-strip vertical decomposition and recursive enumeration -/

private abbrev ValidBoardIndep (n m : ℕ) : Type :=
  {S : Finset (rectBoard (2 * n) (2 * m)) //
    (kingGraph (rectBoard (2 * n) (2 * m))).IsNIndepSet (m * n) S}

private def embedLowerBoard (n d : ℕ) :
    rectBoard (2 * n) (2 * d) ↪ rectBoard (2 * n) (2 * (d + 1)) where
  toFun u := ⟨u.1, by
    have hu := mem_rectBoard_iff.mp u.2
    rw [mem_rectBoard_iff]
    omega⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

@[simp]
private theorem coe_embedLowerBoard (n d : ℕ) (u : rectBoard (2 * n) (2 * d)) :
    (embedLowerBoard n d u : ℤ × ℤ) = u.1 := rfl

private theorem kingGraph_adj_embedLowerBoard_iff (n d : ℕ)
    (u₁ u₂ : rectBoard (2 * n) (2 * d)) :
    (kingGraph (rectBoard (2 * n) (2 * (d + 1)))).Adj
        (embedLowerBoard n d u₁) (embedLowerBoard n d u₂) ↔
      (kingGraph (rectBoard (2 * n) (2 * d))).Adj u₁ u₂ := by
  rw [kingGraph_adj, kingGraph_adj]
  rfl

private noncomputable def lowerBoardPart (n d : ℕ)
    (S : Finset (rectBoard (2 * n) (2 * (d + 1)))) :
    Finset (rectBoard (2 * n) (2 * d)) :=
  S.preimage (embedLowerBoard n d) (embedLowerBoard n d).injective.injOn

private noncomputable def topStripPart (n d : ℕ)
    (S : Finset (rectBoard (2 * n) (2 * (d + 1)))) :
    Finset (rectBoard (2 * n) 2) :=
  S.preimage (shiftCellVert (w := 2 * n) (m := d + 1) (r := d) (Nat.lt_succ_self d))
    (shiftCellVert (w := 2 * n) (m := d + 1) (r := d) (Nat.lt_succ_self d)).injective.injOn

private theorem disjoint_top_lower_maps (n d : ℕ)
    (T : Finset (rectBoard (2 * n) 2)) (L : Finset (rectBoard (2 * n) (2 * d))) :
    Disjoint
      (T.map (shiftCellVert (w := 2 * n) (m := d + 1) (r := d) (Nat.lt_succ_self d)))
      (L.map (embedLowerBoard n d)) := by
  rw [Finset.disjoint_left]
  intro v hvT hvL
  rw [Finset.mem_map] at hvT hvL
  obtain ⟨u, -, rfl⟩ := hvT
  obtain ⟨w, -, hw⟩ := hvL
  have hu := mem_rectBoard_iff.mp u.2
  have hwB := mem_rectBoard_iff.mp w.2
  have hy := congr_arg (fun z : rectBoard (2 * n) (2 * (d + 1)) ↦ z.1.2) hw
  simp only [coe_shiftCellVert, coe_embedLowerBoard] at hy
  omega

private theorem map_top_union_map_lower (n d : ℕ)
    (S : Finset (rectBoard (2 * n) (2 * (d + 1)))) :
    (topStripPart n d S).map
        (shiftCellVert (w := 2 * n) (m := d + 1) (r := d) (Nat.lt_succ_self d)) ∪
      (lowerBoardPart n d S).map (embedLowerBoard n d) = S := by
  ext v
  simp only [Finset.mem_union, Finset.mem_map, topStripPart, lowerBoardPart, Finset.mem_preimage]
  constructor
  · rintro (⟨w, hw, rfl⟩ | ⟨u, hu, rfl⟩) <;> assumption
  · intro hv
    have hvB := mem_rectBoard_iff.mp v.2
    rcases le_or_gt v.1.2 (2 * (d : ℤ)) with hle | hgt
    · let u : rectBoard (2 * n) (2 * d) := ⟨v.1, by rw [mem_rectBoard_iff]; omega⟩
      have huv : embedLowerBoard n d u = v := Subtype.ext (coe_embedLowerBoard n d u)
      exact Or.inr ⟨u, by rwa [huv], huv⟩
    · let w : rectBoard (2 * n) 2 :=
        ⟨(v.1.1, v.1.2 - 2 * (d : ℤ)), by rw [mem_rectBoard_iff]; omega⟩
      have hwv : shiftCellVert (w := 2 * n) (m := d + 1) (r := d) (Nat.lt_succ_self d) w = v := by
        ext
        · simp only [coe_shiftCellVert]; dsimp [w]
        · simp only [coe_shiftCellVert]; dsimp [w]; omega
      exact Or.inl ⟨w, by rwa [hwv], hwv⟩

private theorem isIndepSet_topStripPart {n d : ℕ}
    {S : Finset (rectBoard (2 * n) (2 * (d + 1)))}
    (hS : (kingGraph (rectBoard (2 * n) (2 * (d + 1)))).IsIndepSet
      (S : Set (rectBoard (2 * n) (2 * (d + 1))))) :
    (kingGraph (rectBoard (2 * n) 2)).IsIndepSet
      (topStripPart n d S : Set (rectBoard (2 * n) 2)) := by
  intro w₁ hw₁ w₂ hw₂ hne hadj
  rw [Finset.mem_coe, topStripPart, Finset.mem_preimage] at hw₁ hw₂
  exact hS hw₁ hw₂
    (fun heq ↦ hne ((shiftCellVert _).injective heq))
    ((kingGraph_adj_shiftCellVert_iff (Nat.lt_succ_self d) w₁ w₂).mpr hadj)

private theorem isIndepSet_lowerBoardPart {n d : ℕ}
    {S : Finset (rectBoard (2 * n) (2 * (d + 1)))}
    (hS : (kingGraph (rectBoard (2 * n) (2 * (d + 1)))).IsIndepSet
      (S : Set (rectBoard (2 * n) (2 * (d + 1))))) :
    (kingGraph (rectBoard (2 * n) (2 * d))).IsIndepSet
      (lowerBoardPart n d S : Set (rectBoard (2 * n) (2 * d))) := by
  intro u₁ hu₁ u₂ hu₂ hne hadj
  rw [Finset.mem_coe, lowerBoardPart, Finset.mem_preimage] at hu₁ hu₂
  exact hS hu₁ hu₂
    (fun heq ↦ hne ((embedLowerBoard n d).injective heq))
    ((kingGraph_adj_embedLowerBoard_iff n d u₁ u₂).mpr hadj)

private theorem isNIndepSet_parts {n d : ℕ}
    {S : Finset (rectBoard (2 * n) (2 * (d + 1)))}
    (hS : (kingGraph (rectBoard (2 * n) (2 * (d + 1)))).IsNIndepSet ((d + 1) * n) S) :
    (kingGraph (rectBoard (2 * n) 2)).IsNIndepSet n (topStripPart n d S) ∧
      (kingGraph (rectBoard (2 * n) (2 * d))).IsNIndepSet (d * n) (lowerBoardPart n d S) := by
  have hTopInd := isIndepSet_topStripPart hS.isIndepSet
  have hLowInd := isIndepSet_lowerBoardPart hS.isIndepSet
  have hTopLe : (topStripPart n d S).card ≤ n := by
    have h := card_le_of_isIndepSet_kingGraph_rectBoard hTopInd
    have hn : (2 * n + 1) / 2 = n := by omega
    have h2 : (2 + 1) / 2 = 1 := by omega
    rw [hn, h2, mul_one] at h
    exact h
  have hLowLe : (lowerBoardPart n d S).card ≤ d * n := by
    have h := card_le_of_isIndepSet_kingGraph_rectBoard hLowInd
    have hn : (2 * n + 1) / 2 = n := by omega
    have hd : (2 * d + 1) / 2 = d := by omega
    rw [hn, hd] at h
    simpa [Nat.mul_comm] using h
  have hSum : (topStripPart n d S).card + (lowerBoardPart n d S).card = (d + 1) * n := by
    have h := congr_arg Finset.card (map_top_union_map_lower n d S)
    rw [Finset.card_union_of_disjoint (disjoint_top_lower_maps n d _ _),
      Finset.card_map, Finset.card_map, hS.card_eq] at h
    exact h
  have hMul : (d + 1) * n = d * n + n := Nat.succ_mul d n
  exact ⟨⟨hTopInd, by omega⟩, ⟨hLowInd, by omega⟩⟩

private def stackTopStrip (n d : ℕ)
    (T : Finset (rectBoard (2 * n) 2)) (L : Finset (rectBoard (2 * n) (2 * d))) :
    Finset (rectBoard (2 * n) (2 * (d + 1))) :=
  T.map (shiftCellVert (w := 2 * n) (m := d + 1) (r := d) (Nat.lt_succ_self d)) ∪
    L.map (embedLowerBoard n d)

private theorem topStripPart_stackTopStrip (n d : ℕ)
    (T : Finset (rectBoard (2 * n) 2)) (L : Finset (rectBoard (2 * n) (2 * d))) :
    topStripPart n d (stackTopStrip n d T L) = T := by
  ext w
  simp only [topStripPart, stackTopStrip, Finset.mem_preimage, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨w', hw', heq⟩ | ⟨u, -, heq⟩)
    · exact (shiftCellVert _).injective heq ▸ hw'
    · have hwB := mem_rectBoard_iff.mp w.2
      have huB := mem_rectBoard_iff.mp u.2
      have hy := congr_arg (fun z : rectBoard (2 * n) (2 * (d + 1)) ↦ z.1.2) heq
      simp only [coe_shiftCellVert, coe_embedLowerBoard] at hy
      omega
  · intro hw
    exact Or.inl ⟨w, hw, rfl⟩

private theorem lowerBoardPart_stackTopStrip (n d : ℕ)
    (T : Finset (rectBoard (2 * n) 2)) (L : Finset (rectBoard (2 * n) (2 * d))) :
    lowerBoardPart n d (stackTopStrip n d T L) = L := by
  ext u
  simp only [lowerBoardPart, stackTopStrip, Finset.mem_preimage, Finset.mem_union, Finset.mem_map]
  constructor
  · rintro (⟨w, -, heq⟩ | ⟨u', hu', heq⟩)
    · have hwB := mem_rectBoard_iff.mp w.2
      have huB := mem_rectBoard_iff.mp u.2
      have hy := congr_arg (fun z : rectBoard (2 * n) (2 * (d + 1)) ↦ z.1.2) heq
      simp only [coe_shiftCellVert, coe_embedLowerBoard] at hy
      omega
    · exact (embedLowerBoard n d).injective heq ▸ hu'
  · intro hu
    exact Or.inr ⟨u, hu, rfl⟩

private theorem card_stackTopStrip (n d : ℕ)
    (T : Finset (rectBoard (2 * n) 2)) (L : Finset (rectBoard (2 * n) (2 * d))) :
    (stackTopStrip n d T L).card = T.card + L.card := by
  rw [stackTopStrip, Finset.card_union_of_disjoint (disjoint_top_lower_maps n d T L),
    Finset.card_map, Finset.card_map]

private theorem isIndepSet_stackTopStrip_succ_iff (n d : ℕ)
    {T : Finset (rectBoard (2 * n) 2)} {L : Finset (rectBoard (2 * n) (2 * (d + 1)))}
    (hT : (kingGraph (rectBoard (2 * n) 2)).IsIndepSet (T : Set (rectBoard (2 * n) 2)))
    (hL : (kingGraph (rectBoard (2 * n) (2 * (d + 1)))).IsIndepSet
      (L : Set (rectBoard (2 * n) (2 * (d + 1))))) :
    (kingGraph (rectBoard (2 * n) (2 * (d + 2)))).IsIndepSet
        (stackTopStrip n (d + 1) T L : Set (rectBoard (2 * n) (2 * (d + 2)))) ↔
      (kingGraph (rectBoard (2 * n) 4)).IsIndepSet
        (concatTwoStrips T (topStripPart n d L) : Set (rectBoard (2 * n) 4)) := by
  rw [isIndepSet_concatTwoStrips_of_isIndepSet_iff hT (isIndepSet_topStripPart hL)]
  constructor
  · intro hStack u hu w hw ⟨huy, hwy, hx⟩
    rw [topStripPart, Finset.mem_preimage] at hw
    let z := shiftCellVert (w := 2 * n) (m := d + 1) (r := d) (Nat.lt_succ_self d) w
    have hvu : shiftCellVert (w := 2 * n) (m := d + 2) (r := d + 1) (Nat.lt_succ_self _) u ∈
        stackTopStrip n (d + 1) T L := by
      rw [stackTopStrip, Finset.mem_union]
      exact Or.inl (Finset.mem_map_of_mem _ hu)
    have hvz : embedLowerBoard n (d + 1) z ∈ stackTopStrip n (d + 1) T L := by
      rw [stackTopStrip, Finset.mem_union]
      exact Or.inr (Finset.mem_map_of_mem _ hw)
    have hadj : (kingGraph (rectBoard (2 * n) (2 * (d + 2)))).Adj
        (shiftCellVert (w := 2 * n) (m := d + 2) (r := d + 1) (Nat.lt_succ_self _) u)
        (embedLowerBoard n (d + 1) z) := by
      rw [kingGraph_adj, kingAdj_def]
      dsimp only [z]
      simp only [coe_shiftCellVert, coe_embedLowerBoard]
      refine ⟨?_, hx, abs_le.mpr ⟨by omega, by omega⟩⟩
      intro heq
      have hy := congr_arg Prod.snd heq
      dsimp at hy
      omega
    exact hStack hvu hvz hadj.ne hadj
  · intro hNoCross v₁ hv₁ v₂ hv₂ hne hadj
    rw [Finset.mem_coe, stackTopStrip, Finset.mem_union] at hv₁ hv₂
    rcases hv₁ with hv₁ | hv₁ <;> rcases hv₂ with hv₂ | hv₂
    · rw [Finset.mem_map] at hv₁ hv₂
      obtain ⟨u₁, hu₁, rfl⟩ := hv₁
      obtain ⟨u₂, hu₂, rfl⟩ := hv₂
      exact hT hu₁ hu₂ (fun heq ↦ hne (congr_arg _ heq))
        ((kingGraph_adj_shiftCellVert_iff _ u₁ u₂).mp hadj)
    · rw [Finset.mem_map] at hv₁ hv₂
      obtain ⟨u, hu, rfl⟩ := hv₁
      obtain ⟨z, hz, rfl⟩ := hv₂
      have huB := mem_rectBoard_iff.mp u.2
      have hzB := mem_rectBoard_iff.mp z.2
      rw [kingGraph_adj, kingAdj_def] at hadj
      obtain ⟨-, hx, hy⟩ := hadj
      rw [abs_le] at hy
      simp only [coe_shiftCellVert, coe_embedLowerBoard] at hx hy
      let w : rectBoard (2 * n) 2 := ⟨(z.1.1, 2), by rw [mem_rectBoard_iff]; omega⟩
      have hw : w ∈ topStripPart n d L := by
        rw [topStripPart, Finset.mem_preimage]
        have hzw : shiftCellVert (w := 2 * n) (m := d + 1) (r := d) (Nat.lt_succ_self d) w = z := by
          ext
          · simp only [coe_shiftCellVert]; dsimp [w]
          · simp only [coe_shiftCellVert]; dsimp [w]; omega
        rwa [hzw]
      exact hNoCross u hu w hw ⟨by omega, rfl, hx⟩
    · rw [Finset.mem_map] at hv₁ hv₂
      obtain ⟨z, hz, rfl⟩ := hv₁
      obtain ⟨u, hu, rfl⟩ := hv₂
      have huB := mem_rectBoard_iff.mp u.2
      have hzB := mem_rectBoard_iff.mp z.2
      rw [kingGraph_adj, kingAdj_def] at hadj
      obtain ⟨-, hx, hy⟩ := hadj
      rw [abs_le] at hx hy
      simp only [coe_shiftCellVert, coe_embedLowerBoard] at hx hy
      let w : rectBoard (2 * n) 2 := ⟨(z.1.1, 2), by rw [mem_rectBoard_iff]; omega⟩
      have hw : w ∈ topStripPart n d L := by
        rw [topStripPart, Finset.mem_preimage]
        have hzw : shiftCellVert (w := 2 * n) (m := d + 1) (r := d) (Nat.lt_succ_self d) w = z := by
          ext
          · simp only [coe_shiftCellVert]; dsimp [w]
          · simp only [coe_shiftCellVert]; dsimp [w]; omega
        rwa [hzw]
      exact hNoCross u hu w hw ⟨by omega, rfl, by dsimp only [w]; rw [abs_le]; omega⟩
    · rw [Finset.mem_map] at hv₁ hv₂
      obtain ⟨z₁, hz₁, rfl⟩ := hv₁
      obtain ⟨z₂, hz₂, rfl⟩ := hv₂
      exact hL hz₁ hz₂ (fun heq ↦ hne (congr_arg _ heq))
        ((kingGraph_adj_embedLowerBoard_iff n (d + 1) z₁ z₂).mp hadj)

private noncomputable def topStripIdx (n d : ℕ) (S : ValidBoardIndep n (d + 1)) :
    TopRowSubset n × ColIndex n :=
  (stripMatrixEquiv n).symm ⟨topStripPart n d S.1, (isNIndepSet_parts S.2).1⟩

private theorem stripMatrix_topStripIdx (n d : ℕ) (S : ValidBoardIndep n (d + 1)) :
    stripMatrix n (topStripIdx n d S).1 (topStripIdx n d S).2 = topStripPart n d S.1 := by
  rw [← stripMatrixEquiv_apply n (topStripIdx n d S)]
  exact congr_arg Subtype.val ((stripMatrixEquiv n).apply_symm_apply
    ⟨topStripPart n d S.1, (isNIndepSet_parts S.2).1⟩)

private abbrev TopStripFiber (n d : ℕ) (A : TopRowSubset n) (k : ColIndex n) : Type :=
  {S : ValidBoardIndep n (d + 1) // topStripIdx n d S = (A, k)}

private theorem card_topStripFiber_zero (n : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    Nat.card (TopStripFiber n 0 A k) = 1 := by
  let S₀ : Finset (rectBoard (2 * n) (2 * 1)) :=
    stackTopStrip n 0 (stripMatrix n A k) ∅
  have hS₀Ind : (kingGraph (rectBoard (2 * n) (2 * 1))).IsNIndepSet (1 * n) S₀ := by
    rw [SimpleGraph.isNIndepSet_iff]
    refine ⟨?_, ?_⟩
    · have hshift :
          (S₀ : Set (rectBoard (2 * n) (2 * 1))) =
            (shiftStripVert (w := 2 * n) (m := 1) (r := 0) (Nat.lt_succ_self 0)
              (stripMatrix n A k) : Set (rectBoard (2 * n) (2 * 1))) := by
        simp [S₀, stackTopStrip, shiftStripVert_def]
      rw [hshift, isIndepSet_shiftStripVert_iff]
      exact isIndepSet_stripMatrix n A k
    · rw [card_stackTopStrip, stripMatrix_apply, card_stripArrangement, Finset.card_empty]
      omega
  have hS₀Idx : topStripIdx n 0 ⟨S₀, hS₀Ind⟩ = (A, k) := by
    apply (stripMatrixEquiv n).injective
    apply Subtype.ext
    simp [topStripIdx, S₀, topStripPart_stackTopStrip]
  have : Nonempty (TopStripFiber n 0 A k) := ⟨⟨⟨S₀, hS₀Ind⟩, hS₀Idx⟩⟩
  have : Subsingleton (TopStripFiber n 0 A k) := ⟨by
    rintro ⟨⟨S₁, hS₁⟩, hIdx₁⟩ ⟨⟨S₂, hS₂⟩, hIdx₂⟩
    have hLow₁ : lowerBoardPart n 0 S₁ = ∅ := by
      ext u; have hu := mem_rectBoard_iff.mp u.2; omega
    have hLow₂ : lowerBoardPart n 0 S₂ = ∅ := by
      ext u; have hu := mem_rectBoard_iff.mp u.2; omega
    have hTop₁ : topStripPart n 0 S₁ = stripMatrix n A k := by
      rw [← stripMatrix_topStripIdx n 0 ⟨S₁, hS₁⟩, hIdx₁]
    have hTop₂ : topStripPart n 0 S₂ = stripMatrix n A k := by
      rw [← stripMatrix_topStripIdx n 0 ⟨S₂, hS₂⟩, hIdx₂]
    have hEq : S₁ = S₂ := by
      rw [← map_top_union_map_lower n 0 S₁, ← map_top_union_map_lower n 0 S₂,
        hTop₁, hTop₂, hLow₁, hLow₂]
    subst hEq; rfl⟩
  exact Nat.card_unique

private noncomputable def topStripFiberSuccToFun (n d : ℕ) (A : TopRowSubset n) (k : ColIndex n)
    (S : TopStripFiber n (d + 1) A k) :
    Σ B : {B : TopRowSubset n // B.1 ⊆ A.1},
      Σ i : {i : ColIndex n //
        lowerColBound n A.1 B.1.1 k.1 ≤ i.1 ∧ i.1 ≤ upperColBound n A.1 B.1.1 k.1},
        TopStripFiber n d B.1 i.1 :=
  let L : ValidBoardIndep n (d + 1) :=
    ⟨lowerBoardPart n (d + 1) S.1.1, (isNIndepSet_parts S.1.2).2⟩
  let p := topStripIdx n d L
  have hTopS : topStripPart n (d + 1) S.1.1 = stripMatrix n A k := by
    rw [← stripMatrix_topStripIdx n (d + 1) S.1, S.2]
  have hTopL : topStripPart n d L.1 = stripMatrix n p.1 p.2 :=
    (stripMatrix_topStripIdx n d L).symm
  have hStackEq :
      stackTopStrip n (d + 1) (stripMatrix n A k) L.1 = S.1.1 := by
    rw [← hTopS]
    exact map_top_union_map_lower n (d + 1) S.1.1
  have hStackInd :
      (kingGraph (rectBoard (2 * n) (2 * (d + 2)))).IsIndepSet
        (stackTopStrip n (d + 1) (stripMatrix n A k) L.1 :
          Set (rectBoard (2 * n) (2 * (d + 2)))) := by
    rw [hStackEq]
    exact S.1.2.isIndepSet
  have hCompat :
      p.1.1 ⊆ A.1 ∧
        lowerColBound n A.1 p.1.1 k.1 ≤ p.2.1 ∧
        p.2.1 ≤ upperColBound n A.1 p.1.1 k.1 := by
    rw [← isIndepSet_concatTwoStrips_iff A p.1 k p.2, ← hTopL]
    exact (isIndepSet_stackTopStrip_succ_iff n d
      (isIndepSet_stripMatrix n A k) L.2.isIndepSet).mp hStackInd
  ⟨⟨p.1, hCompat.1⟩, ⟨p.2, hCompat.2⟩, ⟨L, Prod.ext rfl rfl⟩⟩

private noncomputable def topStripFiberSuccInvFun (n d : ℕ) (A : TopRowSubset n) (k : ColIndex n)
    (x : Σ B : {B : TopRowSubset n // B.1 ⊆ A.1},
      Σ i : {i : ColIndex n //
        lowerColBound n A.1 B.1.1 k.1 ≤ i.1 ∧ i.1 ≤ upperColBound n A.1 B.1.1 k.1},
        TopStripFiber n d B.1 i.1) :
    TopStripFiber n (d + 1) A k :=
  let ⟨B, i, L⟩ := x
  have hConcat :
      (kingGraph (rectBoard (2 * n) 4)).IsIndepSet
        (concatTwoStrips (stripMatrix n A k) (stripMatrix n B.1 i.1) :
          Set (rectBoard (2 * n) 4)) :=
    (isIndepSet_concatTwoStrips_iff A B.1 k i.1).mpr ⟨B.2, i.2⟩
  have hTopL : topStripPart n d L.1.1 = stripMatrix n B.1 i.1 := by
    rw [← stripMatrix_topStripIdx n d L.1, L.2]
  have hInd :
      (kingGraph (rectBoard (2 * n) (2 * (d + 2)))).IsIndepSet
        (stackTopStrip n (d + 1) (stripMatrix n A k) L.1.1 :
          Set (rectBoard (2 * n) (2 * (d + 2)))) := by
    rw [isIndepSet_stackTopStrip_succ_iff n d
      (isIndepSet_stripMatrix n A k) L.1.2.isIndepSet, hTopL]
    exact hConcat
  have hCard :
      (stackTopStrip n (d + 1) (stripMatrix n A k) L.1.1).card = (d + 2) * n := by
    rw [card_stackTopStrip, stripMatrix_apply, card_stripArrangement, L.1.2.card_eq]
    ring
  let S : ValidBoardIndep n (d + 2) :=
    ⟨stackTopStrip n (d + 1) (stripMatrix n A k) L.1.1,
      (SimpleGraph.isNIndepSet_iff _ _ _).mpr ⟨hInd, hCard⟩⟩
  have hIdx : topStripIdx n (d + 1) S = (A, k) := by
    apply (stripMatrixEquiv n).injective
    apply Subtype.ext
    simp [topStripIdx, S, topStripPart_stackTopStrip]
  ⟨S, hIdx⟩

private theorem fiber_triple_eq {n d : ℕ} {A : TopRowSubset n} {k : ColIndex n}
    {B₁ B₂ : {B : TopRowSubset n // B.1 ⊆ A.1}}
    {i₁ : {i : ColIndex n //
      lowerColBound n A.1 B₁.1.1 k.1 ≤ i.1 ∧ i.1 ≤ upperColBound n A.1 B₁.1.1 k.1}}
    {i₂ : {i : ColIndex n //
      lowerColBound n A.1 B₂.1.1 k.1 ≤ i.1 ∧ i.1 ≤ upperColBound n A.1 B₂.1.1 k.1}}
    {L₁ : TopStripFiber n d B₁.1 i₁.1} {L₂ : TopStripFiber n d B₂.1 i₂.1}
    (hB : B₁.1 = B₂.1) (hi : i₁.1 = i₂.1) (hL : L₁.1 = L₂.1) :
    (⟨B₁, i₁, L₁⟩ : Σ B : {B : TopRowSubset n // B.1 ⊆ A.1},
      Σ i : {i : ColIndex n //
        lowerColBound n A.1 B.1.1 k.1 ≤ i.1 ∧ i.1 ≤ upperColBound n A.1 B.1.1 k.1},
        TopStripFiber n d B.1 i.1) = ⟨B₂, i₂, L₂⟩ := by
  rcases B₁ with ⟨B₁, hB₁⟩; rcases B₂ with ⟨B₂, hB₂⟩
  dsimp at hB; subst hB
  rcases i₁ with ⟨i₁, hi₁⟩; rcases i₂ with ⟨i₂, hi₂⟩
  dsimp at hi; subst hi
  rcases L₁ with ⟨L₁, hL₁⟩; rcases L₂ with ⟨L₂, hL₂⟩
  dsimp at hL; subst hL
  rfl

private noncomputable def topStripFiberSuccEquiv (n d : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    TopStripFiber n (d + 1) A k ≃
      Σ B : {B : TopRowSubset n // B.1 ⊆ A.1},
        Σ i : {i : ColIndex n //
          lowerColBound n A.1 B.1.1 k.1 ≤ i.1 ∧ i.1 ≤ upperColBound n A.1 B.1.1 k.1},
          TopStripFiber n d B.1 i.1 where
  toFun := topStripFiberSuccToFun n d A k
  invFun := topStripFiberSuccInvFun n d A k
  left_inv S := by
    apply Subtype.ext
    apply Subtype.ext
    have hTopS : topStripPart n (d + 1) S.1.1 = stripMatrix n A k := by
      rw [← stripMatrix_topStripIdx n (d + 1) S.1, S.2]
    dsimp [topStripFiberSuccToFun, topStripFiberSuccInvFun]
    rw [← hTopS]
    exact map_top_union_map_lower n (d + 1) S.1.1
  right_inv := fun ⟨⟨B, hB⟩, ⟨i, hi⟩, ⟨⟨L, hLInd⟩, hLIdx⟩⟩ ↦ by
    let S' : ValidBoardIndep n (d + 2) :=
      (topStripFiberSuccInvFun n d A k ⟨⟨B, hB⟩, ⟨i, hi⟩, ⟨⟨L, hLInd⟩, hLIdx⟩⟩).1
    let L' : ValidBoardIndep n (d + 1) :=
      ⟨lowerBoardPart n (d + 1) S'.1, (isNIndepSet_parts S'.2).2⟩
    have hL'Eq : L' = ⟨L, hLInd⟩ := by
      apply Subtype.ext
      exact lowerBoardPart_stackTopStrip n (d + 1) (stripMatrix n A k) L
    have hpEq : topStripIdx n d L' = (B, i) := by
      rw [hL'Eq]
      exact hLIdx
    have hB' : (topStripIdx n d L').1 = B := congr_arg Prod.fst hpEq
    have hi' : (topStripIdx n d L').2 = i := congr_arg Prod.snd hpEq
    dsimp only [topStripFiberSuccToFun]
    exact fiber_triple_eq hB' hi' hL'Eq

private theorem card_topStripFiber (n d : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    Nat.card (TopStripFiber n d A k) = kingCountMatrix n (d + 1) A k := by
  induction d generalizing A k with
  | zero =>
    rw [card_topStripFiber_zero, kingCountMatrix_one]
  | succ d ih =>
    rw [Nat.card_congr (topStripFiberSuccEquiv n d A k),
      Nat.card_sigma, kingCountMatrix_succ_succ]
    simp only [Nat.card_sigma, ih]
    refine Finset.sum_bij (fun B _ ↦ B.1) ?_ ?_ ?_ ?_
    · intro B _
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, B.2⟩
    · intro B₁ _ B₂ _ h
      exact Subtype.ext h
    · intro B hB
      exact ⟨⟨B, (Finset.mem_filter.mp hB).2⟩, Finset.mem_univ _, rfl⟩
    · intro B _
      refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, i.2⟩
      · intro i₁ _ i₂ _ h
        exact Subtype.ext h
      · intro i hi
        exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl

/-- Exact enumeration of maximum $(m \cdot n)$-king independent arrangements on the even
rectangular chessboard `rectBoard (2 * n) (2 * m)`:
`(kingGraph (rectBoard (2 * n) (2 * m))).indepSetCount (m * n) = rectBoardKingCount n m`. -/
theorem indepSetCount_kingGraph_rectBoard_even (n m : ℕ) :
    (kingGraph (rectBoard (2 * n) (2 * m))).indepSetCount (m * n) =
      rectBoardKingCount n m := by
  cases m with
  | zero =>
    rw [zero_mul, SimpleGraph.indepSetCount_zero, rectBoardKingCount_zero]
  | succ d =>
    rw [SimpleGraph.indepSetCount_def, rectBoardKingCount_of_pos (Nat.succ_pos d)]
    have e :
        ValidBoardIndep n (d + 1) ≃
          Σ p : TopRowSubset n × ColIndex n, TopStripFiber n d p.1 p.2 :=
      (Equiv.sigmaFiberEquiv (topStripIdx n d)).symm
    rw [Nat.card_congr e, Nat.card_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    exact card_topStripFiber n d A k

/-- Transposed rectangular board enumeration: `(kingGraph (rectBoard (2 * m) (2 * n))).indepSetCount
(m * n) = rectBoardKingCount n m`. -/
theorem indepSetCount_kingGraph_rectBoard_even_swap (n m : ℕ) :
    (kingGraph (rectBoard (2 * m) (2 * n))).indepSetCount (m * n) =
      rectBoardKingCount n m := by
  let e : kingGraph (rectBoard (2 * m) (2 * n)) ≃g kingGraph (rectBoard (2 * n) (2 * m)) :=
    { toFun := fun w ↦ ⟨Prod.swap w.1, by
        have hw := mem_rectBoard_iff.mp w.2
        rw [mem_rectBoard_iff]
        dsimp
        omega⟩
      invFun := fun z ↦ ⟨Prod.swap z.1, by
        have hz := mem_rectBoard_iff.mp z.2
        rw [mem_rectBoard_iff]
        dsimp
        omega⟩
      left_inv := fun w ↦ Subtype.ext (Prod.swap_swap w.1)
      right_inv := fun z ↦ Subtype.ext (Prod.swap_swap z.1)
      map_rel_iff' := by
        intro w₁ w₂
        rw [kingGraph_adj, kingGraph_adj, kingAdj_def, kingAdj_def]
        simp only [Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap, ne_eq, Prod.ext_iff]
        omega }
  rw [SimpleGraph.Iso.indepSetCount_eq e, indepSetCount_kingGraph_rectBoard_even]

/-- For $1 \le m$ (in particular for $1 \le m \le n$),
`(kingGraph (rectBoard (2 * n) (2 * m))).indepSetCount (m * n)` equals
$\sum_{A \subseteq [n]} \sum_{k=1}^{n+1} m^m_{A, k}$. -/
theorem indepSetCount_kingGraph_rectBoard_even_of_pos {n m : ℕ} (hm1 : 1 ≤ m) :
    (kingGraph (rectBoard (2 * n) (2 * m))).indepSetCount (m * n) =
      ∑ A : TopRowSubset n, ∑ k : ColIndex n, kingCountMatrix n m A k := by
  rw [indepSetCount_kingGraph_rectBoard_even, rectBoardKingCount_of_pos hm1]

/-- Transposed form of `indepSetCount_kingGraph_rectBoard_even_of_pos` on `rectBoard (2 * m)
(2 * n)` for $1 \le m$. -/
theorem indepSetCount_kingGraph_rectBoard_even_swap_of_pos {n m : ℕ} (hm1 : 1 ≤ m) :
    (kingGraph (rectBoard (2 * m) (2 * n))).indepSetCount (m * n) =
      ∑ A : TopRowSubset n, ∑ k : ColIndex n, kingCountMatrix n m A k := by
  rw [indepSetCount_kingGraph_rectBoard_even_swap, rectBoardKingCount_of_pos hm1]

/-- Number of maximum independent sets of `kingGraph (rectBoard (2 * n) (2 * m))` equals
`rectBoardKingCount n m`. -/
theorem card_maximumIndepSet_kingGraph_rectBoard_even (n m : ℕ) :
    Nat.card {S : Finset (rectBoard (2 * n) (2 * m)) //
      (kingGraph (rectBoard (2 * n) (2 * m))).IsMaximumIndepSet S} =
      rectBoardKingCount n m := by
  have e :
      {S : Finset (rectBoard (2 * n) (2 * m)) //
        (kingGraph (rectBoard (2 * n) (2 * m))).IsMaximumIndepSet S} ≃
      {S : Finset (rectBoard (2 * n) (2 * m)) //
        (kingGraph (rectBoard (2 * n) (2 * m))).IsNIndepSet (m * n) S} :=
    Equiv.subtypeEquivRight fun S ↦ by
      rw [isMaximumIndepSet_kingGraph_rectBoard_even_iff n m S, Nat.mul_comm n m]
  rw [Nat.card_congr e, ← SimpleGraph.indepSetCount_def,
    indepSetCount_kingGraph_rectBoard_even]

/-- Exact enumeration of maximum $n^2$-king independent arrangements on the even square
chessboard `squareBoard (2 * n)`:
`(kingGraph (squareBoard (2 * n))).indepSetCount (n ^ 2) = evenBoardKingCount n`. -/
theorem indepSetCount_kingGraph_squareBoard_even (n : ℕ) :
    (kingGraph (squareBoard (2 * n))).indepSetCount (n ^ 2) =
      evenBoardKingCount n := by
  rw [squareBoard_eq_rectBoard, sq, indepSetCount_kingGraph_rectBoard_even, evenBoardKingCount_def]

/-- For $1 \le n$, `(kingGraph (squareBoard (2 * n))).indepSetCount (n ^ 2)` equals
$\sum_{A \subseteq [n]} \sum_{k=1}^{n+1} m^n_{A, k}$. -/
theorem indepSetCount_kingGraph_squareBoard_even_of_pos {n : ℕ} (hn : 1 ≤ n) :
    (kingGraph (squareBoard (2 * n))).indepSetCount (n ^ 2) =
      ∑ A : TopRowSubset n, ∑ k : ColIndex n, kingCountMatrix n n A k := by
  rw [indepSetCount_kingGraph_squareBoard_even, evenBoardKingCount_of_pos hn]

/-- Number of maximum independent sets of `kingGraph (squareBoard (2 * n))` equals
`evenBoardKingCount n`. -/
theorem card_maximumIndepSet_kingGraph_squareBoard_even (n : ℕ) :
    Nat.card {S : Finset (squareBoard (2 * n)) //
      (kingGraph (squareBoard (2 * n))).IsMaximumIndepSet S} =
      evenBoardKingCount n := by
  have e :
      {S : Finset (squareBoard (2 * n)) //
        (kingGraph (squareBoard (2 * n))).IsMaximumIndepSet S} ≃
      {S : Finset (squareBoard (2 * n)) //
        (kingGraph (squareBoard (2 * n))).IsNIndepSet (n ^ 2) S} :=
    Equiv.subtypeEquivRight fun S ↦ isMaximumIndepSet_kingGraph_squareBoard_even_iff n S
  rw [Nat.card_congr e, ← SimpleGraph.indepSetCount_def,
    indepSetCount_kingGraph_squareBoard_even]

/-! ### Concrete small-board counts ($2 \times 2$, $4 \times 4$, and $6 \times 6$) -/

/-- On the $2 \times 2$ chessboard, there are $4$ maximum nonattacking $1$-king arrangements. -/
theorem indepSetCount_kingGraph_squareBoard_two :
    (kingGraph (squareBoard 2)).indepSetCount 1 = 4 := by
  have h := indepSetCount_kingGraph_squareBoard_even 1
  simpa [evenBoardKingCount_small_values.1] using h

/-- On the $4 \times 4$ chessboard, there are $79$ maximum nonattacking $4$-king arrangements. -/
theorem indepSetCount_kingGraph_squareBoard_four :
    (kingGraph (squareBoard 4)).indepSetCount 4 = 79 := by
  have h := indepSetCount_kingGraph_squareBoard_even 2
  simpa [evenBoardKingCount_small_values.2.1] using h

/-- On the $6 \times 6$ chessboard, there are $3600$ maximum nonattacking $9$-king arrangements. -/
theorem indepSetCount_kingGraph_squareBoard_six :
    (kingGraph (squareBoard 6)).indepSetCount 9 = 3600 := by
  have h := indepSetCount_kingGraph_squareBoard_even 3
  simpa [evenBoardKingCount_small_values.2.2.1] using h

/-- On the $6 \times 4$ rectangular chessboard ($n = 3, m = 2$), there are $408$ maximum
nonattacking $6$-king arrangements. -/
theorem indepSetCount_kingGraph_rectBoard_six_four :
    (kingGraph (rectBoard 6 4)).indepSetCount 6 = 408 := by
  have h := indepSetCount_kingGraph_rectBoard_even 3 2
  simpa [rectBoardKingCount_three_two] using h

/-! ### Correctness of `kingCountAlgorithm` -/

private theorem kingCountAlgorithm_iterate_eq (n d : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    let step : (Finset ℕ → ℕ → ℕ) → Finset ℕ → ℕ → ℕ :=
      fun prev A' k' ↦
        ∑ B ∈ A'.powerset,
          ∑ i ∈ Finset.Icc (lowerColBound n A' B k') (upperColBound n A' B k'), prev B i
    Nat.iterate step d (fun _ _ ↦ 1) A.1 k.1 = kingCountMatrix n (d + 1) A k := by
  dsimp only
  induction d generalizing A k with
  | zero =>
    rw [Function.iterate_zero_apply, kingCountMatrix_one]
  | succ d ih =>
    rw [Function.iterate_succ_apply', kingCountMatrix_gt_one (by omega : 1 < d + 2)]
    have hsub : d + 2 - 1 = d + 1 := by omega
    let step : (Finset ℕ → ℕ → ℕ) → Finset ℕ → ℕ → ℕ :=
      fun prev A' k' ↦
        ∑ B ∈ A'.powerset,
          ∑ i ∈ Finset.Icc (lowerColBound n A' B k') (upperColBound n A' B k'), prev B i
    refine Finset.sum_bij (fun B hB ↦ ⟨B, hB⟩) ?_ ?_ ?_ ?_
    · intro B hB; exact Finset.mem_attach _ ⟨B, hB⟩
    · intro B₁ _ B₂ _ h; exact congr_arg Subtype.val h
    · intro B _; exact ⟨B.1, B.2, Subtype.ext rfl⟩
    · intro B hB
      refine Finset.sum_bij (fun i hi ↦ ⟨i, hi⟩) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_attach _ ⟨i, hi⟩
      · intro i₁ _ i₂ _ h; exact congr_arg Subtype.val h
      · intro i _; exact ⟨i.1, i.2, Subtype.ext rfl⟩
      · intro i hi
        rw [hsub]
        exact ih
          ⟨B, mem_topRowPowerset_iff.mpr
            ((Finset.mem_powerset.mp hB).trans (mem_topRowPowerset_iff.mp A.2))⟩
          ⟨i, mem_colIndexFinset_iff.mpr
            ⟨(one_le_lowerColBound n A.1 B k.1).trans (Finset.mem_Icc.mp hi).1,
             (Finset.mem_Icc.mp hi).2.trans (upperColBound_le_succ n A.1 B k.1)⟩⟩

/-- The explicit dynamic-programming procedure `kingCountAlgorithm n` computes
`evenBoardKingCount n` for all $n \in \mathbb{N}$. -/
theorem kingCountAlgorithm_eq_evenBoardKingCount (n : ℕ) :
    kingCountAlgorithm n = evenBoardKingCount n := by
  cases n with
  | zero =>
    rw [kingCountAlgorithm_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
      evenBoardKingCount_zero]
  | succ d =>
    rw [kingCountAlgorithm_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (Nat.succ_ne_zero d h)),
      evenBoardKingCount_of_pos (Nat.succ_pos d)]
    simp only [Nat.succ_sub_one]
    refine Finset.sum_bij (fun A hA ↦ (⟨A, hA⟩ : TopRowSubset (d + 1))) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro A₁ _ A₂ _ h; exact congr_arg Subtype.val h
    · intro A _; exact ⟨A.1, A.2, Subtype.ext rfl⟩
    · intro A hA
      refine Finset.sum_bij (fun k hk ↦ (⟨k, hk⟩ : ColIndex (d + 1))) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ _ k₂ _ h; exact congr_arg Subtype.val h
      · intro k _; exact ⟨k.1, k.2, Subtype.ext rfl⟩
      · intro k hk
        exact kingCountAlgorithm_iterate_eq (d + 1) d ⟨A, hA⟩ ⟨k, hk⟩

/-- `kingCountAlgorithm n` computes the exact number of maximum $n^2$-king independent
arrangements on `squareBoard (2 * n)`. -/
theorem kingCountAlgorithm_eq_indepSetCount (n : ℕ) :
    kingCountAlgorithm n = (kingGraph (squareBoard (2 * n))).indepSetCount (n ^ 2) :=
  (kingCountAlgorithm_eq_evenBoardKingCount n).trans
    (indepSetCount_kingGraph_squareBoard_even n).symm

/-! ### Subset-pair complexity identities -/

/-- Binomial expansion identity $\sum_{i=0}^n \binom{n}{i} 2^i = 3^n$. -/
theorem sum_choose_mul_two_pow (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), Nat.choose n i * 2 ^ i = 3 ^ n := by
  have h := add_pow 2 1 n
  simpa [mul_comm] using h.symm

private theorem sum_card_powerset_aux (s : Finset ℕ) :
    ∑ A ∈ s.powerset, A.powerset.card = 3 ^ s.card := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image,
      Finset.card_insert_of_notMem ha, pow_succ]
    · have hterm :
          ∑ A ∈ s.powerset, (insert a A).powerset.card =
            2 * ∑ A ∈ s.powerset, A.powerset.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A hA ↦ ?_
        have haA : a ∉ A := fun h ↦ ha (Finset.mem_powerset.mp hA h)
        rw [Finset.card_powerset, Finset.card_powerset,
          Finset.card_insert_of_notMem haA, pow_succ']
      rw [hterm, ih]
      omega
    · intro A₁ hA₁ A₂ hA₂ heq
      have ha₁ : a ∉ A₁ := fun h ↦ ha (Finset.mem_powerset.mp hA₁ h)
      have ha₂ : a ∉ A₂ := fun h ↦ ha (Finset.mem_powerset.mp hA₂ h)
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_insert] at hx
      by_cases hxa : x = a
      · subst hxa; simp [ha₁, ha₂]
      · simpa [hxa] using hx
    · rw [Finset.disjoint_left]
      intro B hB₁ hB₂
      rw [Finset.mem_image] at hB₂
      obtain ⟨A, -, rfl⟩ := hB₂
      exact ha (Finset.mem_powerset.mp hB₁ (Finset.mem_insert_self a A))

/-- Total number of subset pairs $(A, B)$ with $B \subseteq A \subseteq \{1, \ldots, n\}$ is
$3^n$. -/
theorem sum_card_powerset_topRowPowerset (n : ℕ) :
    ∑ A ∈ topRowPowerset n, A.powerset.card = 3 ^ n := by
  rw [topRowPowerset_def, sum_card_powerset_aux, Nat.card_Icc]
  simp

/-- Total number of triples $(A, B, k)$ with $B \subseteq A \subseteq \{1, \ldots, n\}$ and
$1 \le k \le n + 1$ is $3^n (n + 1)$. -/
theorem sum_subset_pairs_mul_colIndex (n : ℕ) :
    (∑ A ∈ topRowPowerset n, ∑ _B ∈ A.powerset, (colIndexFinset n).card) =
      3 ^ n * (n + 1) := by
  simp only [Finset.sum_const, smul_eq_mul, card_colIndexFinset, ← Finset.sum_mul,
    sum_card_powerset_topRowPowerset]

/-- Total number of valid quadruples $(A, B, k, i)$ with $B \subseteq A \subseteq \{1, \ldots, n\}$,
$1 \le k \le n + 1$, and $p(A, B, k) \le i \le q(A, B, k)$ is bounded above by $3^n (n + 1)^2$. -/
theorem card_valid_quadruples_le (n : ℕ) :
    (∑ A ∈ topRowPowerset n, ∑ B ∈ A.powerset, ∑ k ∈ colIndexFinset n,
      (Finset.Icc (lowerColBound n A B k) (upperColBound n A B k)).card) ≤
      3 ^ n * (n + 1) ^ 2 := by
  calc
    (∑ A ∈ topRowPowerset n, ∑ B ∈ A.powerset, ∑ k ∈ colIndexFinset n,
        (Finset.Icc (lowerColBound n A B k) (upperColBound n A B k)).card)
      ≤ ∑ A ∈ topRowPowerset n, ∑ _B ∈ A.powerset, ∑ _k ∈ colIndexFinset n, (n + 1) := by
          refine Finset.sum_le_sum fun A _ ↦ Finset.sum_le_sum fun B _ ↦
            Finset.sum_le_sum fun k _ ↦ ?_
          rw [Nat.card_Icc]
          have h1 := one_le_lowerColBound n A B k
          have h2 := upperColBound_le_succ n A B k
          omega
    _ = 3 ^ n * (n + 1) ^ 2 := by
          simp only [Finset.sum_const, smul_eq_mul, card_colIndexFinset, ← Finset.sum_mul,
            sum_card_powerset_topRowPowerset]
          ring

/-! ### Horizontal reflection symmetry -/

/-- Horizontal reflection transforms the lower column bound $p$ into $n + 2 - q$:
$p(\mathrm{refl}_n(A), \mathrm{refl}_n(B), n + 2 - k) = n + 2 - q(A, B, k)$. -/
theorem lowerColBound_reflect {n : ℕ} {A B : Finset ℕ}
    (hB : B ⊆ Finset.Icc 1 n) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    lowerColBound n (reflectSubset n A) (reflectSubset n B) (n + 2 - k) =
      n + 2 - upperColBound n A B k := by
  have hu1 := one_le_upperColBound n A B k
  have hun := upperColBound_le_succ n A B k
  have hl1 := one_le_lowerColBound n (reflectSubset n A) (reflectSubset n B) (n + 2 - k)
  have hln := lowerColBound_le_succ n (reflectSubset n A) (reflectSubset n B) (n + 2 - k)
  have hle :
      lowerColBound n (reflectSubset n A) (reflectSubset n B) (n + 2 - k) ≤
        n + 2 - upperColBound n A B k := by
    rw [lowerColBound_le_iff]
    refine ⟨by omega, fun j hj hjk hjA hjB ↦ ?_⟩
    have hjIcc := Finset.mem_Icc.mp hj
    rw [mem_reflectSubset_iff] at hjB
    have hj_le_n : j ≤ n := by omega
    let j' := n + 2 - j
    have hj'B : j' ∈ B := by
      have heq : n + 1 - (j - 1) = j' := by omega
      rw [← heq]
      exact hjB.2
    have hj'Icc : j' ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hkj' : k < j' := by omega
    have hj'A : j' - 1 ∉ A := by
      intro hmem
      apply hjA
      rw [mem_reflectSubset_iff]
      refine ⟨⟨by omega, hj_le_n⟩, ?_⟩
      have heq : n + 1 - j = j' - 1 := by omega
      rwa [heq]
    have hup := (le_upperColBound_iff.mp le_rfl).2 j' hj'Icc hkj' hj'B hj'A
    omega
  have hge_aux :
      n + 2 - lowerColBound n (reflectSubset n A) (reflectSubset n B) (n + 2 - k) ≤
        upperColBound n A B k := by
    rw [le_upperColBound_iff]
    refine ⟨by omega, fun j hj hkj hjB hjA ↦ ?_⟩
    have hjIcc := Finset.mem_Icc.mp (hB hjB)
    let j' := n + 2 - j
    have hj'Icc : j' ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj'k : j' < n + 2 - k := by omega
    have hj'A : j' ∉ reflectSubset n A := by
      intro hmem
      rw [mem_reflectSubset_iff] at hmem
      apply hjA
      have heq : n + 1 - j' = j - 1 := by omega
      rw [← heq]
      exact hmem.2
    have hj'B : j' - 1 ∈ reflectSubset n B := by
      rw [mem_reflectSubset_iff]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have heq : n + 1 - (j' - 1) = j := by omega
      rwa [heq]
    have hlo := (lowerColBound_le_iff.mp le_rfl).2 j' hj'Icc hj'k hj'A hj'B
    omega
  omega

/-- Horizontal reflection transforms the upper column bound $q$ into $n + 2 - p$:
$q(\mathrm{refl}_n(A), \mathrm{refl}_n(B), n + 2 - k) = n + 2 - p(A, B, k)$. -/
theorem upperColBound_reflect {n : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ Finset.Icc 1 n) (hB : B ⊆ Finset.Icc 1 n)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    upperColBound n (reflectSubset n A) (reflectSubset n B) (n + 2 - k) =
      n + 2 - lowerColBound n A B k := by
  have h := lowerColBound_reflect
    (A := reflectSubset n A) (reflectSubset_subset_Icc n B)
    (k := n + 2 - k) (by omega) (by omega)
  have hk_inv : n + 2 - (n + 2 - k) = k := by omega
  rw [reflectSubset_involutive hA, reflectSubset_involutive hB, hk_inv] at h
  have hup := upperColBound_le_succ n (reflectSubset n A) (reflectSubset n B) (n + 2 - k)
  omega

/-- Horizontal reflection symmetry of the recursive counting matrices:
$m^\ell_{\mathrm{refl}_n(A),\, n + 2 - k} = m^\ell_{A, k}$ for all $n, \ell \in \mathbb{N}$,
$A \subseteq [1, n]$, and $1 \le k \le n + 1$. -/
theorem kingCountMatrix_reflect (n ℓ : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    kingCountMatrix n ℓ (reflectTopRow n A) (reflectCol n k) =
      kingCountMatrix n ℓ A k := by
  cases ℓ with
  | zero =>
    simp only [kingCountMatrix_zero]
  | succ d =>
    induction d generalizing A k with
    | zero =>
      simp only [zero_add, kingCountMatrix_one]
    | succ d ih =>
      rw [kingCountMatrix_succ_succ, kingCountMatrix_succ_succ]
      refine Finset.sum_bij (fun B _ ↦ reflectTopRow n B) ?_ ?_ ?_ ?_
      · intro B hB
        rw [Finset.mem_filter] at hB ⊢
        refine ⟨Finset.mem_attach _ _, fun j hj ↦ ?_⟩
        simp only [coe_reflectTopRow, mem_reflectSubset_iff] at hj
        have hmem := hB.2 hj.2
        simp only [coe_reflectTopRow, mem_reflectSubset_iff] at hmem
        have hsub : n + 1 - (n + 1 - j) = j := by omega
        have hmem' := hmem.2
        rwa [hsub] at hmem'
      · intro B₁ _ B₂ _ h
        have h' := congr_arg (reflectTopRow n) h
        simpa [reflectTopRow_involutive] using h'
      · intro B hB
        rw [Finset.mem_filter] at hB
        refine ⟨reflectTopRow n B, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, fun j hj ↦ ?_⟩,
          reflectTopRow_involutive n B⟩
        simp only [coe_reflectTopRow, mem_reflectSubset_iff] at hj ⊢
        exact ⟨hj.1, hB.2 hj.2⟩
      · intro B _
        have hAsub := mem_topRowPowerset_iff.mp A.2
        have hBsub := mem_topRowPowerset_iff.mp B.2
        have hkIcc := mem_colIndexFinset_iff.mp k.2
        have hlo := lowerColBound_reflect (A := A.1) (reflectSubset_subset_Icc n B.1)
          hkIcc.1 hkIcc.2
        have hup := upperColBound_reflect hAsub (reflectSubset_subset_Icc n B.1)
          hkIcc.1 hkIcc.2
        rw [reflectSubset_involutive hBsub] at hlo hup
        refine Finset.sum_bij (fun i _ ↦ reflectCol n i) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          have hiIcc := mem_colIndexFinset_iff.mp i.2
          refine ⟨Finset.mem_attach _ _, ?_⟩
          simp only [coe_reflectTopRow, coe_reflectCol] at hi ⊢
          rw [hlo, hup] at hi
          have hi1 := one_le_lowerColBound n A.1 (reflectSubset n B.1) k.1
          have hi2 := upperColBound_le_succ n A.1 (reflectSubset n B.1) k.1
          omega
        · intro i₁ _ i₂ _ h
          have h' := congr_arg (reflectCol n) h
          simpa [reflectCol_involutive] using h'
        · intro i hi
          rw [Finset.mem_filter] at hi
          have hiIcc := mem_colIndexFinset_iff.mp i.2
          refine ⟨reflectCol n i, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩,
            reflectCol_involutive n i⟩
          simp only [coe_reflectTopRow, coe_reflectCol] at hi ⊢
          rw [hlo, hup]
          have hi1 := one_le_lowerColBound n A.1 (reflectSubset n B.1) k.1
          have hi2 := upperColBound_le_succ n A.1 (reflectSubset n B.1) k.1
          omega
        · intro i _
          exact (ih B i).symm

/-- On any reflection-symmetric row $\mathrm{refl}_n(A) = A$, columns $k$ and $n + 2 - k$ of
$M^\ell$ agree entrywise. -/
theorem kingCountMatrix_reflectCol_of_self_reflect {n : ℕ} (ℓ : ℕ)
    {A : TopRowSubset n} (hA : reflectTopRow n A = A) (k : ColIndex n) :
    kingCountMatrix n ℓ A (reflectCol n k) = kingCountMatrix n ℓ A k := by
  have h := kingCountMatrix_reflect n ℓ A k
  rwa [hA] at h

/-- Summing over all rows $A \subseteq [1, n]$, columns $k$ and $n + 2 - k$ of $M^\ell$ have
identical column sums. -/
theorem sum_kingCountMatrix_reflectCol (n ℓ : ℕ) (k : ColIndex n) :
    ∑ A : TopRowSubset n, kingCountMatrix n ℓ A (reflectCol n k) =
      ∑ A : TopRowSubset n, kingCountMatrix n ℓ A k := by
  refine Finset.sum_bij (fun A _ ↦ reflectTopRow n A)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun A₁ _ A₂ _ h ↦ by
      have h' := congr_arg (reflectTopRow n) h
      simpa [reflectTopRow_involutive] using h')
    (fun A _ ↦ ⟨reflectTopRow n A, Finset.mem_univ _, reflectTopRow_involutive n A⟩)
    (fun A _ ↦ ?_)
  have h := kingCountMatrix_reflect n ℓ A (reflectCol n k)
  rw [reflectCol_involutive] at h
  exact h.symm

end Papers.arxiv_2111_10331
