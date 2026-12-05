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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Strip Bijection and Vertical Concatenation (`arXiv:2111.10331v1`)

Characterization of independent $n$-king arrangements on the $2 \times 2n$ strip
`rectBoard (2 * n) 2` via the $2^n \times (n + 1)$ matrix $M_{2n}$, invariance and disjointness
of vertical strip shifts, necessary subset containment, and exact column-interval bounds for
independently concatenating two $2 \times 2n$ strips on `rectBoard (2 * n) 4` for Tricia Muldoon
Brown, *Maximum arrangements of nonattacking kings on the $2n \times 2n$ chessboard*
(`arXiv:2111.10331v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10331.isIndepSet_stripArrangement`,
  `Papers.arxiv_2111_10331.isNIndepSet_stripArrangement`: every entry of $M_{2n}$ is an
  independent $n$-king arrangement on `rectBoard (2 * n) 2`.
- `Papers.arxiv_2111_10331.stripMatrixEquiv`,
  `Papers.arxiv_2111_10331.existsUnique_stripMatrix_entry`,
  `Papers.arxiv_2111_10331.indepSetCount_kingGraph_strip`: bijection between index pairs
  $(A, k) \in \mathrm{TopRowSubset}\,n \times \mathrm{ColIndex}\,n$ and $n$-independent sets in
  `kingGraph (rectBoard (2 * n) 2)`, yielding count $2^n (n + 1)$.
- `Papers.arxiv_2111_10331.isIndepSet_shiftStripVert_iff`,
  `Papers.arxiv_2111_10331.disjoint_shiftStripVert`,
  `Papers.arxiv_2111_10331.card_concatTwoStrips_stripMatrix`: vertical shift invariance,
  disjointness across strip bands, and cardinality $2n$ of two-strip concatenations.
- `Papers.arxiv_2111_10331.subset_of_isIndepSet_concatTwoStrips`,
  `Papers.arxiv_2111_10331.subset_not_sufficient_concatTwoStrips_three`: necessity of
  $B \subseteq A$ for independent vertical concatenation and the $n = 3$ counterexample to
  sufficiency.
- `Papers.arxiv_2111_10331.kingAdj_crossStrip_type1_iff`,
  `Papers.arxiv_2111_10331.kingAdj_crossStrip_type2_iff`,
  `Papers.arxiv_2111_10331.isIndepSet_concatTwoStrips_iff`,
  `Papers.arxiv_2111_10331.isNIndepSet_concatTwoStrips_iff`: exact cross-strip conflict types
  and characterization of independent two-strip concatenations via $B \subseteq A$ and
  $p(A, B, k) \le i \le q(A, B, k)$.
- `Papers.arxiv_2111_10331.example1_valid_cols_eight`,
  `Papers.arxiv_2111_10331.example1_valid_cols_seven`: concrete valid-column characterizations
  $i \in \{3, 4, 5\}$ for $(A, 4)$ and $(B, i)$ at $n = 8$ and $n = 7$.

## Source correspondence

- `KingsProblem.tex` (`arXiv:2111.10331v1`):
  - Section 2 (line 157) & Lemma 1 (lines 351–357): left-column count identity and unique
    appearance of every independent $n$-king arrangement on `rectBoard (2 * n) 2` in $M_{2n}$.
  - Section 2, Lemma 2 (``, lines 361–366) & counterexample (line 368):
    necessity of $B \subseteq A$ and non-independence of $(\{2\}, 2)$ below $(\{1, 2\}, 4)$ at
    $n = 3$.
  - Section 2, Proposition 1 (``, lines 377–435) & Figure 4
    (``, ``, ``): Type 1 and Type 2 cross-strip
    conflicts and equivalence with $B \subseteq A \wedge p(A, B, k) \le i \le q(A, B, k)$.
  - Section 2, Example 1 (``, lines 439–487, Figure 5): valid column indices
    $\{3, 4, 5\}$ for $A = \{1, 2, 5, 7, 8\}$, $B = \{1, 2, 5, 7\}$, and $k = 4$.
-/

public section

namespace Papers.arxiv_2111_10331

open Combinatorics.Chessboard SimpleGraph

/-! ### Strip bijection and enumeration on `rectBoard (2 * n) 2` -/

private theorem not_kingAdj_stripSquareCoord (A : Finset ℕ) (k : ℕ) {j₁ j₂ : ℕ}
    (hne : j₁ ≠ j₂) :
    ¬ kingAdj (stripSquareCoord A k j₁) (stripSquareCoord A k j₂) := by
  rw [kingAdj_def]
  rintro ⟨-, hx, -⟩
  rw [abs_le] at hx
  simp only [stripSquareCoord_fst] at hx
  split_ifs at hx <;> omega

/-- Every strip arrangement `stripArrangement n A k` is an independent set in
`kingGraph (rectBoard (2 * n) 2)`. -/
theorem isIndepSet_stripArrangement (n : ℕ) (A : Finset ℕ) (k : ℕ) :
    (kingGraph (rectBoard (2 * n) 2)).IsIndepSet
      (stripArrangement n A k : Set (rectBoard (2 * n) 2)) := by
  rw [SimpleGraph.isIndepSet_iff]
  intro u₁ hu₁ u₂ hu₂ hne hadj
  rw [Finset.mem_coe, mem_stripArrangement_iff] at hu₁ hu₂
  obtain ⟨j₁, -, -, eq₁⟩ := hu₁
  obtain ⟨j₂, -, -, eq₂⟩ := hu₂
  rw [kingGraph_adj, eq₁, eq₂] at hadj
  have hjne : j₁ ≠ j₂ :=
    fun hjeq ↦ hne (Subtype.ext (by rw [eq₁, eq₂, hjeq]))
  exact not_kingAdj_stripSquareCoord A k hjne hadj

/-- Every entry `stripMatrix n A k` of $M_{2n}$ is an independent set in
`kingGraph (rectBoard (2 * n) 2)`. -/
theorem isIndepSet_stripMatrix (n : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    (kingGraph (rectBoard (2 * n) 2)).IsIndepSet
      (stripMatrix n A k : Set (rectBoard (2 * n) 2)) := by
  rw [stripMatrix_apply]
  exact isIndepSet_stripArrangement n A.1 k.1

/-- Every entry `stripMatrix n A k` of $M_{2n}$ is an independent $n$-king arrangement on
`rectBoard (2 * n) 2`. -/
theorem isNIndepSet_stripArrangement (n : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    (kingGraph (rectBoard (2 * n) 2)).IsNIndepSet n (stripMatrix n A k) := by
  rw [SimpleGraph.isNIndepSet_iff, stripMatrix_apply]
  exact ⟨isIndepSet_stripArrangement n A.1 k.1, card_stripArrangement n A.1 k.1⟩

/-- The column index $k$ equals one plus the number of kings in `stripMatrix n A k` occupying
a left column (odd $x$-coordinate) of their $2 \times 2$ square. -/
theorem colIndex_eq_card_left_add_one (n : ℕ) (A : TopRowSubset n) (k : ColIndex n) :
    k.1 = ((stripMatrix n A k).filter (fun u ↦ u.1.1 % 2 = 1)).card + 1 := by
  have hk := mem_colIndexFinset_iff.mp k.2
  rw [stripMatrix_apply, stripArrangement_def, Finset.filter_map, Finset.card_map]
  simp only [Function.comp_def, Function.Embedding.coeFn_mk]
  have hfilter :
      (Finset.Icc 1 n).attach.filter
          (fun j ↦ (stripSquareKing A.1 k.1 j).1.1 % 2 = 1) =
        (Finset.Icc 1 n).attach.filter (fun j ↦ j.1 < k.1) := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, coe_stripSquareKing,
      stripSquareCoord_fst]
    split_ifs <;> omega
  rw [hfilter, ← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩]
  have hmap :
      ((Finset.Icc 1 n).attach.filter (fun j ↦ j.1 < k.1)).map
          ⟨Subtype.val, Subtype.val_injective⟩ =
        Finset.Icc 1 (k.1 - 1) := by
    ext j
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach,
      Function.Embedding.coeFn_mk, Subtype.exists, true_and, exists_prop, Finset.mem_Icc]
    constructor
    · rintro ⟨a, ⟨ha1, -⟩, hak, rfl⟩; omega
    · rintro ⟨hj1, hjk⟩; exact ⟨j, ⟨hj1, by omega⟩, by omega, rfl⟩
  rw [hmap, Nat.card_Icc]
  omega

private theorem stripSquareCoord_eq_of_stripArrangement_eq {n : ℕ} {A₁ A₂ : Finset ℕ}
    {k₁ k₂ j : ℕ} (h : stripArrangement n A₁ k₁ = stripArrangement n A₂ k₂)
    (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    stripSquareCoord A₁ k₁ j = stripSquareCoord A₂ k₂ j := by
  let u : rectBoard (2 * n) 2 :=
    ⟨stripSquareCoord A₁ k₁ j, stripSquareCoord_mem_rectBoard A₁ k₁ hj1 hjn⟩
  have hu₁ : u ∈ stripArrangement n A₁ k₁ :=
    mem_stripArrangement_iff.mpr ⟨j, hj1, hjn, rfl⟩
  have hu₂ : u ∈ stripArrangement n A₂ k₂ := h ▸ hu₁
  obtain ⟨j', -, -, hj'⟩ := mem_stripArrangement_iff.mp hu₂
  have hfst : (stripSquareCoord A₁ k₁ j).1 = (stripSquareCoord A₂ k₂ j').1 :=
    congr_arg Prod.fst hj'
  simp only [stripSquareCoord_fst] at hfst
  have hjeq : j' = j := by split_ifs at hfst <;> omega
  simpa [hjeq] using hj'

/-- The matrix entry map `(A, k) ↦ stripMatrix n A k` is injective on
`TopRowSubset n × ColIndex n`. -/
theorem stripMatrix_injective (n : ℕ) :
    Function.Injective (fun p : TopRowSubset n × ColIndex n ↦ stripMatrix n p.1 p.2) := by
  rintro ⟨A₁, k₁⟩ ⟨A₂, k₂⟩ h
  simp only [stripMatrix_apply] at h
  have hA₁ := mem_topRowPowerset_iff.mp A₁.2
  have hA₂ := mem_topRowPowerset_iff.mp A₂.2
  have hk₁ := mem_colIndexFinset_iff.mp k₁.2
  have hk₂ := mem_colIndexFinset_iff.mp k₂.2
  have hAeq : A₁ = A₂ := by
    ext j
    by_cases hj : j ∈ Finset.Icc 1 n
    · obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
      have hsnd := congr_arg Prod.snd (stripSquareCoord_eq_of_stripArrangement_eq h hj1 hjn)
      simp only [stripSquareCoord_snd] at hsnd
      split_ifs at hsnd <;> simp_all
    · exact ⟨fun h₁ ↦ False.elim (hj (hA₁ h₁)), fun h₂ ↦ False.elim (hj (hA₂ h₂))⟩
  have hkeq : k₁ = k₂ := by
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcoord := stripSquareCoord_eq_of_stripArrangement_eq h hk₁.1 (by omega)
      have hfst := congr_arg Prod.fst hcoord
      simp only [stripSquareCoord_fst] at hfst
      split_ifs at hfst <;> omega
    · have hcoord := stripSquareCoord_eq_of_stripArrangement_eq h hk₂.1 (by omega)
      have hfst := congr_arg Prod.fst hcoord
      simp only [stripSquareCoord_fst] at hfst
      split_ifs at hfst <;> omega
  exact Prod.ext hAeq hkeq

private def squareSlice {n : ℕ} (S : Finset (rectBoard (2 * n) 2)) (j : ℕ) :
    Finset (rectBoard (2 * n) 2) :=
  S.filter (fun u ↦ 2 * (j : ℤ) - 1 ≤ u.1.1 ∧ u.1.1 ≤ 2 * (j : ℤ))

private theorem card_squareSlice_le_one {n : ℕ} {S : Finset (rectBoard (2 * n) 2)}
    (hInd : (kingGraph (rectBoard (2 * n) 2)).IsIndepSet (S : Set (rectBoard (2 * n) 2)))
    (j : ℕ) :
    (squareSlice S j).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro u v hu hv
  by_contra hne
  obtain ⟨huS, hux⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvS, hvx⟩ := Finset.mem_filter.mp hv
  have huB := mem_rectBoard_iff.mp u.2
  have hvB := mem_rectBoard_iff.mp v.2
  have hadj : (kingGraph (rectBoard (2 * n) 2)).Adj u v := by
    rw [kingGraph_adj, kingAdj_def, abs_le, abs_le]
    exact ⟨fun heq ↦ hne (Subtype.ext heq), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  exact hInd huS hvS hne hadj

private theorem biUnion_squareSlice_eq {n : ℕ} (S : Finset (rectBoard (2 * n) 2)) :
    (Finset.Icc 1 n).biUnion (squareSlice S) = S := by
  ext u
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j, -, huj⟩
    exact (Finset.mem_filter.mp huj).1
  · intro huS
    have huB := mem_rectBoard_iff.mp u.2
    let j : ℕ := ((u.1.1 + 1) / 2).toNat
    refine ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨huS, by omega, by omega⟩

private theorem card_squareSlice_eq_one {n : ℕ} {S : Finset (rectBoard (2 * n) 2)}
    (hS : (kingGraph (rectBoard (2 * n) 2)).IsNIndepSet n S) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 n) :
    (squareSlice S j).card = 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 n : Set ℕ) (squareSlice S) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    have hx₁ := (Finset.mem_filter.mp hu₁).2
    have hx₂ := (Finset.mem_filter.mp hu₂).2
    omega
  have hsum : ∑ i ∈ Finset.Icc 1 n, (squareSlice S i).card = n := by
    rw [← Finset.card_biUnion hdisj, biUnion_squareSlice_eq, hS.card_eq]
  have hle : ∀ i ∈ Finset.Icc 1 n, (squareSlice S i).card ≤ 1 :=
    fun i _ ↦ card_squareSlice_le_one hS.isIndepSet i
  by_contra hne1
  have hlt : (squareSlice S j).card < 1 := lt_of_le_of_ne (hle j hj) hne1
  have hsum_lt :
      ∑ i ∈ Finset.Icc 1 n, (squareSlice S i).card < ∑ _i ∈ Finset.Icc 1 n, 1 :=
    Finset.sum_lt_sum hle ⟨j, hj, hlt⟩
  simp only [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hsum_lt
  omega

private theorem downward_closed_eq_Icc_card {n : ℕ} {L : Finset ℕ}
    (hsub : L ⊆ Finset.Icc 1 n)
    (hdown : ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ∈ L → j₁ ∈ L) :
    L = Finset.Icc 1 L.card := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · simp
  · let m := L.max' hne
    have hmL : m ∈ L := Finset.max'_mem L hne
    have hmIcc := Finset.mem_Icc.mp (hsub hmL)
    have hLm : L = Finset.Icc 1 m := by
      ext j
      rw [Finset.mem_Icc]
      constructor
      · intro hjL
        exact ⟨(Finset.mem_Icc.mp (hsub hjL)).1, Finset.le_max' L j hjL⟩
      · rintro ⟨hj1, hjm⟩
        exact hdown j m hj1 hjm hmL
    have hcard : L.card = m := by
      rw [hLm, Nat.card_Icc]
      omega
    rw [hcard, hLm]

private theorem stripMatrix_surjective (n : ℕ)
    (S : {S : Finset (rectBoard (2 * n) 2) //
      (kingGraph (rectBoard (2 * n) 2)).IsNIndepSet n S}) :
    ∃ p : TopRowSubset n × ColIndex n, stripMatrix n p.1 p.2 = S.1 := by
  rcases S with ⟨S, hS⟩
  let A₀ : Finset ℕ :=
    (Finset.Icc 1 n).filter (fun j ↦ ∃ u ∈ squareSlice S j, u.1.2 = 2)
  let L : Finset ℕ :=
    (Finset.Icc 1 n).filter (fun j ↦ ∃ u ∈ S, u.1.1 = 2 * (j : ℤ) - 1)
  have hLsub : L ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
  have hLstep : ∀ j, 1 ≤ j → j + 1 ≤ n → j + 1 ∈ L → j ∈ L := by
    intro j hj1 hjn hj1L
    obtain ⟨_, v, hvS, hvx⟩ := Finset.mem_filter.mp hj1L
    have hjIcc : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
    obtain ⟨u, huSlice⟩ := Finset.card_pos.mp (by rw [card_squareSlice_eq_one hS hjIcc]; omega)
    obtain ⟨huS, hux⟩ := Finset.mem_filter.mp huSlice
    have huB := mem_rectBoard_iff.mp u.2
    have hvB := mem_rectBoard_iff.mp v.2
    have hux_left : u.1.1 = 2 * (j : ℤ) - 1 := by
      by_contra hnot
      have hux_right : u.1.1 = 2 * (j : ℤ) := by omega
      have hadj : (kingGraph (rectBoard (2 * n) 2)).Adj u v := by
        rw [kingGraph_adj, kingAdj_def, abs_le, abs_le]
        refine ⟨fun heq ↦ ?_, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        have := congr_arg Prod.fst heq
        omega
      exact hS.isIndepSet huS hvS hadj.ne hadj
    exact Finset.mem_filter.mpr ⟨hjIcc, u, huS, hux_left⟩
  have hLdown : ∀ j₁ j₂, 1 ≤ j₁ → j₁ ≤ j₂ → j₂ ∈ L → j₁ ∈ L := by
    intro j₁ j₂ hj₁ hle hj₂L
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simpa using hj₂L
    | succ d ih =>
      have hjd_le : j₁ + d + 1 ≤ n := (Finset.mem_Icc.mp (hLsub hj₂L)).2
      exact ih (by omega) (hLstep (j₁ + d) (by omega) hjd_le hj₂L)
  have hLIcc : L = Finset.Icc 1 L.card := downward_closed_eq_Icc_card hLsub hLdown
  have hLcard : L.card ≤ n := by
    have := Finset.card_le_card hLsub
    rw [Nat.card_Icc] at this
    omega
  let A : TopRowSubset n := ⟨A₀, mem_topRowPowerset_iff.mpr (Finset.filter_subset _ _)⟩
  let k : ColIndex n := ⟨L.card + 1, mem_colIndexFinset_iff.mpr ⟨by omega, by omega⟩⟩
  refine ⟨(A, k), ?_⟩
  rw [stripMatrix_apply]
  refine Finset.eq_of_subset_of_card_le ?_ (by rw [hS.card_eq, card_stripArrangement])
  intro w hw
  obtain ⟨j, hj1, hjn, hwEq⟩ := mem_stripArrangement_iff.mp hw
  have hjIcc : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hj1, hjn⟩
  have hcard1 := card_squareSlice_eq_one hS hjIcc
  obtain ⟨u, huSlice⟩ := Finset.card_pos.mp (by rw [hcard1]; omega)
  have huUniq : ∀ u' ∈ squareSlice S j, u' = u :=
    fun u' hu' ↦ Finset.card_le_one_iff.mp (le_of_eq hcard1) hu' huSlice
  obtain ⟨huS, hux⟩ := Finset.mem_filter.mp huSlice
  have huB := mem_rectBoard_iff.mp u.2
  have hfst : u.1.1 = (stripSquareCoord A₀ (L.card + 1) j).1 := by
    rw [stripSquareCoord_fst]
    split_ifs with hjk
    · have hjL : j ∈ L := by
        rw [hLIcc, Finset.mem_Icc]
        omega
      obtain ⟨_, u', hu'S, hu'x⟩ := Finset.mem_filter.mp hjL
      have hu'Slice : u' ∈ squareSlice S j :=
        Finset.mem_filter.mpr ⟨hu'S, by omega, by omega⟩
      rw [← huUniq u' hu'Slice, hu'x]
    · have hjnotL : j ∉ L := by
        rw [hLIcc, Finset.mem_Icc]
        omega
      by_contra hne
      have hleft : u.1.1 = 2 * (j : ℤ) - 1 := by omega
      exact hjnotL (Finset.mem_filter.mpr ⟨hjIcc, u, huS, hleft⟩)
  have hsnd : u.1.2 = (stripSquareCoord A₀ (L.card + 1) j).2 := by
    rw [stripSquareCoord_snd]
    split_ifs with hjA
    · obtain ⟨_, u', hu'Slice, hu'y⟩ := Finset.mem_filter.mp hjA
      rw [← huUniq u' hu'Slice, hu'y]
    · by_contra hne
      have huy2 : u.1.2 = 2 := by omega
      exact hjA (Finset.mem_filter.mpr ⟨hjIcc, u, huSlice, huy2⟩)
  have hwu : w = u := Subtype.ext (hwEq.trans (Prod.ext hfst.symm hsnd.symm))
  exact hwu ▸ huS

/-- Bijection between matrix index pairs `(A, k) : TopRowSubset n × ColIndex n` and independent
$n$-king arrangements on `rectBoard (2 * n) 2`. -/
noncomputable def stripMatrixEquiv (n : ℕ) :
    TopRowSubset n × ColIndex n ≃
      {S : Finset (rectBoard (2 * n) 2) //
        (kingGraph (rectBoard (2 * n) 2)).IsNIndepSet n S} :=
  Equiv.ofBijective
    (fun p ↦ ⟨stripMatrix n p.1 p.2, isNIndepSet_stripArrangement n p.1 p.2⟩)
    ⟨fun p₁ p₂ h ↦ stripMatrix_injective n (congr_arg Subtype.val h),
     fun S ↦ by
       obtain ⟨p, hp⟩ := stripMatrix_surjective n S
       exact ⟨p, Subtype.ext hp⟩⟩

@[simp]
theorem stripMatrixEquiv_apply (n : ℕ) (p : TopRowSubset n × ColIndex n) :
    (stripMatrixEquiv n p).1 = stripMatrix n p.1 p.2 := by rfl

/-- Every independent arrangement of $n$ kings on `rectBoard (2 * n) 2` appears as a unique
entry of the $2^n \times (n + 1)$ matrix $M_{2n}$. -/
theorem existsUnique_stripMatrix_entry {n : ℕ} {S : Finset (rectBoard (2 * n) 2)}
    (hS : (kingGraph (rectBoard (2 * n) 2)).IsNIndepSet n S) :
    ∃! p : TopRowSubset n × ColIndex n, stripMatrix n p.1 p.2 = S := by
  obtain ⟨p, hp, huniq⟩ := (stripMatrixEquiv n).bijective.existsUnique ⟨S, hS⟩
  refine ⟨p, congr_arg Subtype.val hp, fun q hq ↦ huniq q (Subtype.ext hq)⟩

/-- Total number of independent $n$-king arrangements on `rectBoard (2 * n) 2` is
$2^n (n + 1)$. -/
theorem indepSetCount_kingGraph_strip (n : ℕ) :
    (kingGraph (rectBoard (2 * n) 2)).indepSetCount n = 2 ^ n * (n + 1) := by
  rw [SimpleGraph.indepSetCount_def, ← Nat.card_congr (stripMatrixEquiv n),
    Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    card_topRowSubset, card_colIndex]

/-! ### Vertical strip shifting and two-strip concatenation properties -/

/-- Shifting two cells vertically into the same strip band preserves and reflects king
adjacency. -/
theorem kingGraph_adj_shiftCellVert_iff {w m r : ℕ} (hr : r < m)
    (u₁ u₂ : rectBoard w 2) :
    (kingGraph (rectBoard w (2 * m))).Adj (shiftCellVert hr u₁) (shiftCellVert hr u₂) ↔
      (kingGraph (rectBoard w 2)).Adj u₁ u₂ := by
  rw [kingGraph_adj, kingGraph_adj, coe_shiftCellVert, coe_shiftCellVert,
    kingAdj_def, kingAdj_def]
  dsimp only
  have hsub : u₁.1.2 + 2 * (r : ℤ) - (u₂.1.2 + 2 * (r : ℤ)) = u₁.1.2 - u₂.1.2 := by omega
  rw [hsub]
  constructor <;> rintro ⟨hne, hx, hy⟩
  · refine ⟨fun h ↦ hne ?_, hx, hy⟩
    rw [h]
  · refine ⟨fun h ↦ hne ?_, hx, hy⟩
    have h1 := congr_arg Prod.fst h
    have h2 := congr_arg Prod.snd h
    dsimp at h1 h2
    exact Prod.ext h1 (by omega)

/-- Shifting an arrangement on `rectBoard w 2` vertically to strip band $r < m$ preserves and
reflects independence in `kingGraph`. -/
@[simp]
theorem isIndepSet_shiftStripVert_iff {w m r : ℕ} (hr : r < m)
    (S : Finset (rectBoard w 2)) :
    (kingGraph (rectBoard w (2 * m))).IsIndepSet
      (shiftStripVert hr S : Set (rectBoard w (2 * m))) ↔
      (kingGraph (rectBoard w 2)).IsIndepSet (S : Set (rectBoard w 2)) := by
  rw [SimpleGraph.isIndepSet_iff, SimpleGraph.isIndepSet_iff]
  constructor
  · intro h u₁ hu₁ u₂ hu₂ hne hadj
    have hv₁ : shiftCellVert hr u₁ ∈ shiftStripVert hr S := by
      rw [shiftStripVert_def]
      exact Finset.mem_map_of_mem _ hu₁
    have hv₂ : shiftCellVert hr u₂ ∈ shiftStripVert hr S := by
      rw [shiftStripVert_def]
      exact Finset.mem_map_of_mem _ hu₂
    exact h hv₁ hv₂ (fun heq ↦ hne ((shiftCellVert hr).injective heq))
      ((kingGraph_adj_shiftCellVert_iff hr u₁ u₂).mpr hadj)
  · intro h v₁ hv₁ v₂ hv₂ hne hadj
    rw [Finset.mem_coe, shiftStripVert_def, Finset.mem_map] at hv₁ hv₂
    obtain ⟨u₁, hu₁, rfl⟩ := hv₁
    obtain ⟨u₂, hu₂, rfl⟩ := hv₂
    exact h hu₁ hu₂ (fun heq ↦ hne (congr_arg _ heq))
      ((kingGraph_adj_shiftCellVert_iff hr u₁ u₂).mp hadj)

/-- Vertical shifts into distinct strip bands $r₁ \ne r₂$ are disjoint. -/
theorem disjoint_shiftStripVert {w m r₁ r₂ : ℕ} (hr₁ : r₁ < m) (hr₂ : r₂ < m)
    (hne : r₁ ≠ r₂) (S₁ S₂ : Finset (rectBoard w 2)) :
    Disjoint (shiftStripVert hr₁ S₁) (shiftStripVert hr₂ S₂) := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  obtain ⟨u₁, -, eq₁⟩ := (mem_shiftStripVert_iff hr₁).mp hv₁
  obtain ⟨u₂, -, eq₂⟩ := (mem_shiftStripVert_iff hr₂).mp hv₂
  have hu₁ := mem_rectBoard_iff.mp u₁.2
  have hu₂ := mem_rectBoard_iff.mp u₂.2
  have hy : u₁.1.2 + 2 * (r₁ : ℤ) = u₂.1.2 + 2 * (r₂ : ℤ) :=
    (congr_arg Prod.snd eq₁).symm.trans (congr_arg Prod.snd eq₂)
  omega

/-- Vertically shifted strip arrangements separated by at least one intermediate strip band
($r_1 + 2 \le r_2$) have no cross-band king attacks. -/
theorem not_adj_shiftStripVert_of_add_two_le {w m r₁ r₂ : ℕ} (hr₁ : r₁ < m)
    (hr₂ : r₂ < m) (hgap : r₁ + 2 ≤ r₂) {S₁ S₂ : Finset (rectBoard w 2)}
    {v₁ v₂ : rectBoard w (2 * m)} (hv₁ : v₁ ∈ shiftStripVert hr₁ S₁)
    (hv₂ : v₂ ∈ shiftStripVert hr₂ S₂) :
    ¬ (kingGraph (rectBoard w (2 * m))).Adj v₁ v₂ := by
  obtain ⟨u₁, -, eq₁⟩ := (mem_shiftStripVert_iff hr₁).mp hv₁
  obtain ⟨u₂, -, eq₂⟩ := (mem_shiftStripVert_iff hr₂).mp hv₂
  have hu₁ := mem_rectBoard_iff.mp u₁.2
  have hu₂ := mem_rectBoard_iff.mp u₂.2
  rw [kingGraph_adj, eq₁, eq₂, kingAdj_def]
  rintro ⟨-, -, hy⟩
  rw [abs_le] at hy
  dsimp at hy
  omega

/-- Cardinality of `concatTwoStrips upper lower` is `upper.card + lower.card`. -/
@[simp]
theorem card_concatTwoStrips {n : ℕ} (upper lower : Finset (rectBoard (2 * n) 2)) :
    (concatTwoStrips upper lower).card = upper.card + lower.card := by
  rw [concatTwoStrips_def,
    Finset.card_union_of_disjoint (disjoint_shiftStripVert _ _ (by omega) upper lower),
    card_shiftStripVert, card_shiftStripVert]

/-- Concatenating any two entries of `stripMatrix n` produces an arrangement of $2n$ kings on
`rectBoard (2 * n) 4`. -/
theorem card_concatTwoStrips_stripMatrix (n : ℕ) (A B : TopRowSubset n)
    (k i : ColIndex n) :
    (concatTwoStrips (stripMatrix n A k) (stripMatrix n B i)).card = 2 * n := by
  rw [card_concatTwoStrips, stripMatrix_apply, stripMatrix_apply,
    card_stripArrangement, card_stripArrangement]
  omega

/-- Two independent $2 \times 2n$ strip arrangements `upper` and `lower` form an independent
arrangement under `concatTwoStrips` if and only if no bottom-row king of `upper` ($y = 1$,
shifted to $y = 3$) lies within horizontal distance $1$ of a top-row king of `lower` ($y = 2$). -/
theorem isIndepSet_concatTwoStrips_of_isIndepSet_iff {n : ℕ}
    {upper lower : Finset (rectBoard (2 * n) 2)}
    (hUpper : (kingGraph (rectBoard (2 * n) 2)).IsIndepSet
      (upper : Set (rectBoard (2 * n) 2)))
    (hLower : (kingGraph (rectBoard (2 * n) 2)).IsIndepSet
      (lower : Set (rectBoard (2 * n) 2))) :
    (kingGraph (rectBoard (2 * n) 4)).IsIndepSet
      (concatTwoStrips upper lower : Set (rectBoard (2 * n) 4)) ↔
      ∀ u ∈ upper, ∀ w ∈ lower,
        ¬ (u.1.2 = 1 ∧ w.1.2 = 2 ∧ |u.1.1 - w.1.1| ≤ 1) := by
  have hU' : (kingGraph (rectBoard (2 * n) 4)).IsIndepSet
      (shiftStripVert (m := 2) (r := 1) (by omega) upper : Set (rectBoard (2 * n) 4)) :=
    (isIndepSet_shiftStripVert_iff _ upper).mpr hUpper
  have hL' : (kingGraph (rectBoard (2 * n) 4)).IsIndepSet
      (shiftStripVert (m := 2) (r := 0) (by omega) lower : Set (rectBoard (2 * n) 4)) :=
    (isIndepSet_shiftStripVert_iff _ lower).mpr hLower
  constructor
  · intro h u hu w hw ⟨huy, hwy, hx⟩
    have hvu : shiftCellVert (m := 2) (r := 1) (by omega) u ∈ concatTwoStrips upper lower := by
      rw [concatTwoStrips_def, Finset.mem_union]
      exact Or.inl ((mem_shiftStripVert_iff _).mpr ⟨u, hu, coe_shiftCellVert _ u⟩)
    have hvw : shiftCellVert (m := 2) (r := 0) (by omega) w ∈ concatTwoStrips upper lower := by
      rw [concatTwoStrips_def, Finset.mem_union]
      exact Or.inr ((mem_shiftStripVert_iff _).mpr ⟨w, hw, coe_shiftCellVert _ w⟩)
    have hadj : (kingGraph (rectBoard (2 * n) 4)).Adj
        (shiftCellVert (m := 2) (r := 1) (by omega) u)
        (shiftCellVert (m := 2) (r := 0) (by omega) w) := by
      rw [kingGraph_adj, coe_shiftCellVert, coe_shiftCellVert, kingAdj_def]
      dsimp only
      refine ⟨?_, hx, abs_le.mpr ⟨by omega, by omega⟩⟩
      intro heq
      have := congr_arg Prod.snd heq
      dsimp at this
      omega
    exact h hvu hvw hadj.ne hadj
  · intro hNoCross v₁ hv₁ v₂ hv₂ hne hadj
    rw [Finset.mem_coe, concatTwoStrips_def, Finset.mem_union] at hv₁ hv₂
    rcases hv₁ with hv₁ | hv₁ <;> rcases hv₂ with hv₂ | hv₂
    · exact hU' hv₁ hv₂ hne hadj
    · obtain ⟨u, hu, eq₁⟩ := (mem_shiftStripVert_iff _).mp hv₁
      obtain ⟨w, hw, eq₂⟩ := (mem_shiftStripVert_iff _).mp hv₂
      have huB := mem_rectBoard_iff.mp u.2
      have hwB := mem_rectBoard_iff.mp w.2
      rw [kingGraph_adj, eq₁, eq₂, kingAdj_def] at hadj
      obtain ⟨-, hx, hy⟩ := hadj
      rw [abs_le] at hy
      dsimp at hx hy
      exact hNoCross u hu w hw ⟨by omega, by omega, hx⟩
    · obtain ⟨w, hw, eq₁⟩ := (mem_shiftStripVert_iff _).mp hv₁
      obtain ⟨u, hu, eq₂⟩ := (mem_shiftStripVert_iff _).mp hv₂
      have huB := mem_rectBoard_iff.mp u.2
      have hwB := mem_rectBoard_iff.mp w.2
      rw [kingGraph_adj, eq₁, eq₂, kingAdj_def] at hadj
      obtain ⟨-, hx, hy⟩ := hadj
      rw [abs_le] at hx hy
      dsimp at hx hy
      exact hNoCross u hu w hw ⟨by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩⟩
    · exact hL' hv₁ hv₂ hne hadj

/-! ### Necessary subset containment and insufficiency counterexample -/

/-- If `stripMatrix n B i` can be independently concatenated below `stripMatrix n A k` on
`rectBoard (2 * n) 4`, then `B.1 ⊆ A.1`. -/
theorem subset_of_isIndepSet_concatTwoStrips {n : ℕ} {A B : TopRowSubset n}
    {k i : ColIndex n}
    (h : (kingGraph (rectBoard (2 * n) 4)).IsIndepSet
      (concatTwoStrips (stripMatrix n A k) (stripMatrix n B i) :
        Set (rectBoard (2 * n) 4))) :
    B.1 ⊆ A.1 := by
  have hCross := (isIndepSet_concatTwoStrips_of_isIndepSet_iff
    (isIndepSet_stripMatrix n A k) (isIndepSet_stripMatrix n B i)).mp h
  intro j hjB
  have hjIcc := Finset.mem_Icc.mp ((mem_topRowPowerset_iff.mp B.2) hjB)
  by_contra hjA
  let u : rectBoard (2 * n) 2 :=
    ⟨stripSquareCoord A.1 k.1 j, stripSquareCoord_mem_rectBoard A.1 k.1 hjIcc.1 hjIcc.2⟩
  let w : rectBoard (2 * n) 2 :=
    ⟨stripSquareCoord B.1 i.1 j, stripSquareCoord_mem_rectBoard B.1 i.1 hjIcc.1 hjIcc.2⟩
  have hu : u ∈ stripMatrix n A k := by
    rw [stripMatrix_apply, mem_stripArrangement_iff]
    exact ⟨j, hjIcc.1, hjIcc.2, rfl⟩
  have hw : w ∈ stripMatrix n B i := by
    rw [stripMatrix_apply, mem_stripArrangement_iff]
    exact ⟨j, hjIcc.1, hjIcc.2, rfl⟩
  apply hCross u hu w hw
  simp only [u, w, stripSquareCoord_fst, stripSquareCoord_snd, hjA, hjB, ↓reduceIte,
    true_and, abs_le]
  split_ifs <;> omega

/-- Subset containment `B.1 ⊆ A.1` is not sufficient for independent concatenation: at $n = 3$,
placing strip $(\{2\}, 2)$ below $(\{1, 2\}, 4)$ satisfies $\{2\} \subseteq \{1, 2\}$ yet creates
a diagonal king attack between $(4, 2)$ and $(5, 3)$. -/
theorem subset_not_sufficient_concatTwoStrips_three :
    let A : TopRowSubset 3 := ⟨{1, 2}, by rw [mem_topRowPowerset_iff]; decide⟩
    let k : ColIndex 3 := ⟨4, by rw [mem_colIndexFinset_iff]; omega⟩
    let B : TopRowSubset 3 := ⟨{2}, by rw [mem_topRowPowerset_iff]; decide⟩
    let i : ColIndex 3 := ⟨2, by rw [mem_colIndexFinset_iff]; omega⟩
    B.1 ⊆ A.1 ∧
      ¬ (kingGraph (rectBoard 6 4)).IsIndepSet
        (concatTwoStrips (stripMatrix 3 A k) (stripMatrix 3 B i) :
          Set (rectBoard 6 4)) := by
  dsimp only
  refine ⟨by decide, fun h ↦ ?_⟩
  have hCross := (isIndepSet_concatTwoStrips_of_isIndepSet_iff
    (isIndepSet_stripMatrix 3 ⟨{1, 2}, by rw [mem_topRowPowerset_iff]; decide⟩
      ⟨4, by rw [mem_colIndexFinset_iff]; omega⟩)
    (isIndepSet_stripMatrix 3 ⟨{2}, by rw [mem_topRowPowerset_iff]; decide⟩
      ⟨2, by rw [mem_colIndexFinset_iff]; omega⟩)).mp h
  let u : rectBoard 6 2 := ⟨(5, 1), by rw [mem_rectBoard_iff]; omega⟩
  let w : rectBoard 6 2 := ⟨(4, 2), by rw [mem_rectBoard_iff]; omega⟩
  have hu : u ∈ stripMatrix 3
      ⟨{1, 2}, by rw [mem_topRowPowerset_iff]; decide⟩
      ⟨4, by rw [mem_colIndexFinset_iff]; omega⟩ := by
    rw [stripMatrix_apply, mem_stripArrangement_iff]
    exact ⟨3, by omega, by omega, by rw [stripSquareCoord_def]; decide⟩
  have hw : w ∈ stripMatrix 3
      ⟨{2}, by rw [mem_topRowPowerset_iff]; decide⟩
      ⟨2, by rw [mem_colIndexFinset_iff]; omega⟩ := by
    rw [stripMatrix_apply, mem_stripArrangement_iff]
    exact ⟨2, by omega, by omega, by rw [stripSquareCoord_def]; decide⟩
  exact hCross u hu w hw ⟨rfl, rfl, by decide⟩

/-! ### Cross-strip conflict types and column-interval characterization -/

/-- First type of adjacent-square cross-strip conflict: for $j \ge 2$, the shifted upper king in
square $j$ of $(A, k)$ attacks the lower king in square $j - 1$ of $(B, i)$ if and only if
$i < j < k$, $j \notin A$, and $j - 1 \in B$. -/
theorem kingAdj_crossStrip_type1_iff (A B : Finset ℕ) (k i : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    kingAdj ((stripSquareCoord A k j).1, (stripSquareCoord A k j).2 + 2)
      (stripSquareCoord B i (j - 1)) ↔
      i < j ∧ j < k ∧ j ∉ A ∧ j - 1 ∈ B := by
  rw [kingAdj_def]
  simp only [stripSquareCoord_fst, stripSquareCoord_snd, abs_le]
  constructor
  · rintro ⟨-, hx, hy⟩
    refine ⟨by split_ifs at hx <;> omega, by split_ifs at hx <;> omega, ?_, ?_⟩
    · intro hjA; simp only [hjA, ↓reduceIte] at hy; split_ifs at hy <;> omega
    · by_contra hjB; simp only [hjB, ↓reduceIte] at hy; split_ifs at hy <;> omega
  · rintro ⟨hij, hjk, hjA, hjB⟩
    simp only [hjA, hjB, ↓reduceIte]
    refine ⟨?_, by split_ifs <;> omega, by omega⟩
    intro heq
    have hsnd := congr_arg Prod.snd heq
    simp only [stripSquareCoord_snd, hjB, ↓reduceIte] at hsnd
    omega

/-- Second type of adjacent-square cross-strip conflict: for $j \ge 2$, the shifted upper king in
square $j - 1$ of $(A, k)$ attacks the lower king in square $j$ of $(B, i)$ if and only if
$k < j < i$, $j \in B$, and $j - 1 \notin A$. -/
theorem kingAdj_crossStrip_type2_iff (A B : Finset ℕ) (k i : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    kingAdj ((stripSquareCoord A k (j - 1)).1, (stripSquareCoord A k (j - 1)).2 + 2)
      (stripSquareCoord B i j) ↔
      k < j ∧ j < i ∧ j ∈ B ∧ j - 1 ∉ A := by
  rw [kingAdj_def]
  simp only [stripSquareCoord_fst, stripSquareCoord_snd, abs_le]
  constructor
  · rintro ⟨-, hx, hy⟩
    refine ⟨by split_ifs at hx <;> omega, by split_ifs at hx <;> omega, ?_, ?_⟩
    · by_contra hjB; simp only [hjB, ↓reduceIte] at hy; split_ifs at hy <;> omega
    · intro hjA; simp only [hjA, ↓reduceIte] at hy; split_ifs at hy <;> omega
  · rintro ⟨hkj, hji, hjB, hjA⟩
    simp only [hjA, hjB, ↓reduceIte]
    refine ⟨?_, by split_ifs <;> omega, by omega⟩
    intro heq
    have hsnd := congr_arg Prod.snd heq
    simp only [stripSquareCoord_snd, hjB, ↓reduceIte] at hsnd
    omega

/-- Absence of first-type cross-strip conflicts across all square boundaries $2 \le j \le n$ is
equivalent to the lower column bound `lowerColBound n A.1 B.1 k.1 ≤ i.1`. -/
theorem no_type1_conflict_iff_lowerColBound_le {n : ℕ}
    (A B : TopRowSubset n) (k i : ColIndex n) :
    (∀ j ∈ Finset.Icc 2 n,
      ¬ kingAdj ((stripSquareCoord A.1 k.1 j).1, (stripSquareCoord A.1 k.1 j).2 + 2)
        (stripSquareCoord B.1 i.1 (j - 1))) ↔
      lowerColBound n A.1 B.1 k.1 ≤ i.1 := by
  have hk := mem_colIndexFinset_iff.mp k.2
  have hi := mem_colIndexFinset_iff.mp i.2
  rw [lowerColBound_le_iff]
  constructor
  · intro h
    refine ⟨hi.1, fun j hj hjk hjA hjB ↦ ?_⟩
    have hjIcc := Finset.mem_Icc.mp hj
    rcases eq_or_lt_of_le hjIcc.1 with rfl | hj2
    · exact hi.1
    · have hjmem : j ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hj2, by omega⟩
      by_contra hlt
      exact h j hjmem ((kingAdj_crossStrip_type1_iff A.1 B.1 k.1 i.1 hj2).mpr
        ⟨by omega, hjk, hjA, hjB⟩)
  · rintro ⟨-, h⟩ j hj hadj
    have hjIcc := Finset.mem_Icc.mp hj
    obtain ⟨hij, hjk, hjA, hjB⟩ :=
      (kingAdj_crossStrip_type1_iff A.1 B.1 k.1 i.1 hjIcc.1).mp hadj
    have hle := h j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hjk hjA hjB
    omega

/-- Absence of second-type cross-strip conflicts across all square boundaries $2 \le j \le n$ is
equivalent to the upper column bound `i.1 ≤ upperColBound n A.1 B.1 k.1`. -/
theorem no_type2_conflict_iff_le_upperColBound {n : ℕ}
    (A B : TopRowSubset n) (k i : ColIndex n) :
    (∀ j ∈ Finset.Icc 2 n,
      ¬ kingAdj
        ((stripSquareCoord A.1 k.1 (j - 1)).1,
          (stripSquareCoord A.1 k.1 (j - 1)).2 + 2)
        (stripSquareCoord B.1 i.1 j)) ↔
      i.1 ≤ upperColBound n A.1 B.1 k.1 := by
  have hk := mem_colIndexFinset_iff.mp k.2
  have hi := mem_colIndexFinset_iff.mp i.2
  have hB := mem_topRowPowerset_iff.mp B.2
  rw [le_upperColBound_iff]
  constructor
  · intro h
    refine ⟨hi.2, fun j hj hkj hjB hjA ↦ ?_⟩
    have hjB_Icc := Finset.mem_Icc.mp (hB hjB)
    have hj2 : 2 ≤ j := by omega
    have hjmem : j ∈ Finset.Icc 2 n := Finset.mem_Icc.mpr ⟨hj2, hjB_Icc.2⟩
    by_contra hgt
    exact h j hjmem ((kingAdj_crossStrip_type2_iff A.1 B.1 k.1 i.1 hj2).mpr
      ⟨hkj, by omega, hjB, hjA⟩)
  · rintro ⟨-, h⟩ j hj hadj
    have hjIcc := Finset.mem_Icc.mp hj
    obtain ⟨hkj, hji, hjB, hjA⟩ :=
      (kingAdj_crossStrip_type2_iff A.1 B.1 k.1 i.1 hjIcc.1).mp hadj
    have hle := h j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hkj hjB hjA
    omega

/-- Exact characterization of independent vertical strip concatenation: placing
`stripMatrix n B i` below `stripMatrix n A k` yields an independent arrangement on
`rectBoard (2 * n) 4` if and only if `B.1 ⊆ A.1` and
`lowerColBound n A.1 B.1 k.1 ≤ i.1 ≤ upperColBound n A.1 B.1 k.1`. -/
theorem isIndepSet_concatTwoStrips_iff {n : ℕ}
    (A B : TopRowSubset n) (k i : ColIndex n) :
    (kingGraph (rectBoard (2 * n) 4)).IsIndepSet
      (concatTwoStrips (stripMatrix n A k) (stripMatrix n B i) :
        Set (rectBoard (2 * n) 4)) ↔
      B.1 ⊆ A.1 ∧
        lowerColBound n A.1 B.1 k.1 ≤ i.1 ∧
        i.1 ≤ upperColBound n A.1 B.1 k.1 := by
  constructor
  · intro h
    have hsub := subset_of_isIndepSet_concatTwoStrips h
    have hCross := (isIndepSet_concatTwoStrips_of_isIndepSet_iff
      (isIndepSet_stripMatrix n A k) (isIndepSet_stripMatrix n B i)).mp h
    refine ⟨hsub, (no_type1_conflict_iff_lowerColBound_le A B k i).mp ?_,
      (no_type2_conflict_iff_le_upperColBound A B k i).mp ?_⟩
    · intro j hj hadj
      have hjIcc := Finset.mem_Icc.mp hj
      let u : rectBoard (2 * n) 2 :=
        ⟨stripSquareCoord A.1 k.1 j,
          stripSquareCoord_mem_rectBoard A.1 k.1 (by omega) hjIcc.2⟩
      let w : rectBoard (2 * n) 2 :=
        ⟨stripSquareCoord B.1 i.1 (j - 1),
          stripSquareCoord_mem_rectBoard B.1 i.1 (by omega) (by omega)⟩
      have hu : u ∈ stripMatrix n A k := by
        rw [stripMatrix_apply, mem_stripArrangement_iff]
        exact ⟨j, by omega, hjIcc.2, rfl⟩
      have hw : w ∈ stripMatrix n B i := by
        rw [stripMatrix_apply, mem_stripArrangement_iff]
        exact ⟨j - 1, by omega, by omega, rfl⟩
      obtain ⟨-, hx, hy⟩ := (kingAdj_def _ _).mp hadj
      rw [abs_le] at hy
      dsimp at hx hy
      have hu2 : (stripSquareCoord A.1 k.1 j).2 = 1 := by
        simp only [stripSquareCoord_snd] at hy ⊢; split_ifs at hy ⊢ <;> omega
      have hw2 : (stripSquareCoord B.1 i.1 (j - 1)).2 = 2 := by
        simp only [stripSquareCoord_snd] at hy ⊢; split_ifs at hy ⊢ <;> omega
      exact hCross u hu w hw ⟨hu2, hw2, hx⟩
    · intro j hj hadj
      have hjIcc := Finset.mem_Icc.mp hj
      let u : rectBoard (2 * n) 2 :=
        ⟨stripSquareCoord A.1 k.1 (j - 1),
          stripSquareCoord_mem_rectBoard A.1 k.1 (by omega) (by omega)⟩
      let w : rectBoard (2 * n) 2 :=
        ⟨stripSquareCoord B.1 i.1 j,
          stripSquareCoord_mem_rectBoard B.1 i.1 (by omega) hjIcc.2⟩
      have hu : u ∈ stripMatrix n A k := by
        rw [stripMatrix_apply, mem_stripArrangement_iff]
        exact ⟨j - 1, by omega, by omega, rfl⟩
      have hw : w ∈ stripMatrix n B i := by
        rw [stripMatrix_apply, mem_stripArrangement_iff]
        exact ⟨j, by omega, hjIcc.2, rfl⟩
      obtain ⟨-, hx, hy⟩ := (kingAdj_def _ _).mp hadj
      rw [abs_le] at hy
      dsimp at hx hy
      have hu2 : (stripSquareCoord A.1 k.1 (j - 1)).2 = 1 := by
        simp only [stripSquareCoord_snd] at hy ⊢; split_ifs at hy ⊢ <;> omega
      have hw2 : (stripSquareCoord B.1 i.1 j).2 = 2 := by
        simp only [stripSquareCoord_snd] at hy ⊢; split_ifs at hy ⊢ <;> omega
      exact hCross u hu w hw ⟨hu2, hw2, hx⟩
  · rintro ⟨hsub, hlow, hupp⟩
    rw [isIndepSet_concatTwoStrips_of_isIndepSet_iff
      (isIndepSet_stripMatrix n A k) (isIndepSet_stripMatrix n B i)]
    have hno1 := (no_type1_conflict_iff_lowerColBound_le A B k i).mpr hlow
    have hno2 := (no_type2_conflict_iff_le_upperColBound A B k i).mpr hupp
    intro u hu w hw ⟨huy, hwy, hx⟩
    rw [stripMatrix_apply, mem_stripArrangement_iff] at hu hw
    obtain ⟨j₁, hj₁1, hj₁n, eq₁⟩ := hu
    obtain ⟨j₂, hj₂1, hj₂n, eq₂⟩ := hw
    rw [eq₁] at huy hx
    rw [eq₂] at hwy hx
    have hj₁notA : j₁ ∉ A.1 := by
      rw [stripSquareCoord_snd] at huy
      intro hjA; simp [hjA] at huy
    have hj₂B : j₂ ∈ B.1 := by
      rw [stripSquareCoord_snd] at hwy
      by_contra hjB; simp [hjB] at hwy
    have hjne : j₁ ≠ j₂ := fun heq ↦ hj₁notA (heq ▸ hsub hj₂B)
    have hjclose : j₁ = j₂ + 1 ∨ j₂ = j₁ + 1 := by
      rw [abs_le] at hx
      simp only [stripSquareCoord_fst] at hx
      split_ifs at hx <;> omega
    rcases hjclose with rfl | rfl
    · apply hno1 (j₂ + 1) (Finset.mem_Icc.mpr ⟨by omega, hj₁n⟩)
      rw [Nat.add_sub_cancel, kingAdj_def]
      refine ⟨?_, hx, abs_le.mpr ?_⟩
      · intro heq; have := congr_arg Prod.snd heq; dsimp at this; omega
      · dsimp; omega
    · apply hno2 (j₁ + 1) (Finset.mem_Icc.mpr ⟨by omega, hj₂n⟩)
      rw [Nat.add_sub_cancel, kingAdj_def]
      refine ⟨?_, hx, abs_le.mpr ?_⟩
      · intro heq; have := congr_arg Prod.snd heq; dsimp at this; omega
      · dsimp; omega

/-- Bundled $2n$-independent set characterization of two-strip concatenation on
`rectBoard (2 * n) 4`. -/
theorem isNIndepSet_concatTwoStrips_iff {n : ℕ}
    (A B : TopRowSubset n) (k i : ColIndex n) :
    (kingGraph (rectBoard (2 * n) 4)).IsNIndepSet (2 * n)
      (concatTwoStrips (stripMatrix n A k) (stripMatrix n B i)) ↔
      B.1 ⊆ A.1 ∧
        lowerColBound n A.1 B.1 k.1 ≤ i.1 ∧
        i.1 ≤ upperColBound n A.1 B.1 k.1 := by
  rw [SimpleGraph.isNIndepSet_iff, card_concatTwoStrips_stripMatrix, and_iff_left rfl,
    isIndepSet_concatTwoStrips_iff]

/-! ### Concrete valid-column characterizations for $A = \{1, 2, 5, 7, 8\}$ and
$B = \{1, 2, 5, 7\}$ -/

/-- On $n = 8$ ($16 \times 4$ board), the strip `(B, i)` with $B = \{1, 2, 5, 7\}$ can be
independently concatenated below `(A, 4)` with $A = \{1, 2, 5, 7, 8\}$ if and only if
`i.1 ∈ {3, 4, 5}`. -/
theorem example1_valid_cols_eight (i : ColIndex 8) :
    let A : TopRowSubset 8 := ⟨{1, 2, 5, 7, 8}, by rw [mem_topRowPowerset_iff]; decide⟩
    let B : TopRowSubset 8 := ⟨{1, 2, 5, 7}, by rw [mem_topRowPowerset_iff]; decide⟩
    let k : ColIndex 8 := ⟨4, by rw [mem_colIndexFinset_iff]; omega⟩
    (kingGraph (rectBoard (2 * 8) 4)).IsIndepSet
      (concatTwoStrips (stripMatrix 8 A k) (stripMatrix 8 B i) :
        Set (rectBoard (2 * 8) 4)) ↔
      i.1 ∈ ({3, 4, 5} : Finset ℕ) := by
  dsimp only
  rw [isIndepSet_concatTwoStrips_iff]
  have hsub : ({1, 2, 5, 7} : Finset ℕ) ⊆ {1, 2, 5, 7, 8} := by decide
  rw [example1_bounds_eval.1, example1_bounds_eval.2.1]
  simp only [hsub, true_and, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- On $n = 7$ ($14 \times 4$ board), the strip `(B, i)` with $B = \{1, 2, 5, 7\}$ can be
independently concatenated below `(A, 4)` with $A = \{1, 2, 5, 7\}$ if and only if
`i.1 ∈ {3, 4, 5}`. -/
theorem example1_valid_cols_seven (i : ColIndex 7) :
    let A : TopRowSubset 7 := ⟨{1, 2, 5, 7}, by rw [mem_topRowPowerset_iff]; decide⟩
    let B : TopRowSubset 7 := ⟨{1, 2, 5, 7}, by rw [mem_topRowPowerset_iff]; decide⟩
    let k : ColIndex 7 := ⟨4, by rw [mem_colIndexFinset_iff]; omega⟩
    (kingGraph (rectBoard (2 * 7) 4)).IsIndepSet
      (concatTwoStrips (stripMatrix 7 A k) (stripMatrix 7 B i) :
        Set (rectBoard (2 * 7) 4)) ↔
      i.1 ∈ ({3, 4, 5} : Finset ℕ) := by
  dsimp only
  rw [isIndepSet_concatTwoStrips_iff]
  rw [example1_bounds_eval.2.2.2.2.1, example1_bounds_eval.2.2.2.2.2]
  simp only [Finset.Subset.refl, true_and, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- On $n = 7$, the raw strip arrangement `stripArrangement 7 {1, 2, 5, 7, 8} 4` coincides
with `stripArrangement 7 {1, 2, 5, 7} 4`, so concatenating `stripArrangement 7 {1, 2, 5, 7} i.1`
below it is independent on `rectBoard (2 * 7) 4` if and only if `i.1 ∈ {3, 4, 5}`. -/
theorem example1_valid_cols_seven_raw (i : ColIndex 7) :
    (kingGraph (rectBoard (2 * 7) 4)).IsIndepSet
      (concatTwoStrips
        (stripArrangement 7 ({1, 2, 5, 7, 8} : Finset ℕ) 4)
        (stripArrangement 7 ({1, 2, 5, 7} : Finset ℕ) i.1) :
        Set (rectBoard (2 * 7) 4)) ↔
      i.1 ∈ ({3, 4, 5} : Finset ℕ) := by
  have heq :
      stripArrangement 7 ({1, 2, 5, 7, 8} : Finset ℕ) 4 =
        stripArrangement 7 ({1, 2, 5, 7} : Finset ℕ) 4 := by
    ext u
    simp only [mem_stripArrangement_iff, stripSquareCoord_def]
    constructor <;> rintro ⟨j, hj1, hj7, hu⟩ <;> refine ⟨j, hj1, hj7, ?_⟩
    · have hj8 : j ≠ 8 := by omega
      simpa [hj8] using hu
    · have hj8 : j ≠ 8 := by omega
      simpa [hj8] using hu
  rw [heq]
  have h := example1_valid_cols_seven i
  dsimp only at h
  rwa [stripMatrix_apply, stripMatrix_apply] at h

end Papers.arxiv_2111_10331
