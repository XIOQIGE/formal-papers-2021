module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marbarisha M. Kharkongor and
   Joseph Varghese Kureethara, "Maximum Number of Non-Intersecting Diagonals in Square Arrays",
   arXiv:2102.00547, https://arxiv.org/abs/2102.00547 (International Journal of Mathematical
   Archive, Vol. 11, no. 2, pp. 13-21, 2020). Original paper copyright (c) 2020-2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   README.md. -/
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2102_00547.Defs
public import Papers.arxiv_2102_00547.SubpathPacking

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal-Path Partition and Upper Bounds for $D_l(n)$

Formalization of the diagonal lattice paths $P_0, P_r, P'_r$ in the $(n + 1) \times (n + 1)$ grid,
the embedding of positive $l$-diagonals on diagonal line `c` as length-`l` subpaths of
`SimpleGraph.pathGraph (n + 1 - c.natAbs)`, the per-diagonal and total path-partition upper bounds,
the exact closed-form evaluation of the diagonal-path floor sum when `l + 1 ∣ n`, and the resulting
upper bounds on `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals l n` (including the
specializations `l = 1`, `l = 2`, and `l = 3`).

## Main declarations

- **Diagonal lattice paths and subpath projection**:
  - `Papers.arxiv_2102_00547.diagPathVertex`, `Papers.arxiv_2102_00547.diagPathVertex_def`,
    `Papers.arxiv_2102_00547.diagPathVertex_injective`,
    `Papers.arxiv_2102_00547.diagPathVertex_diagIndex`
  - `Papers.arxiv_2102_00547.PosDiagonal.diagIndex_natAbs_le`,
    `Papers.arxiv_2102_00547.PosDiagonal.min_add_len_lt`,
    `Papers.arxiv_2102_00547.PosDiagonal.toDiagSubgraph`,
    `Papers.arxiv_2102_00547.PosDiagonal.toDiagSubgraph_def`,
    `Papers.arxiv_2102_00547.PosDiagonal.subpathOfLength_toDiagSubgraph`,
    `Papers.arxiv_2102_00547.PosDiagonal.mem_verts_toDiagSubgraph_iff`,
    `Papers.arxiv_2102_00547.PosDiagonal.diagPathVertex_mem_latticePoints_iff`,
    `Papers.arxiv_2102_00547.PosDiagonal.diagPathVertex_image_toDiagSubgraph`,
    `Papers.arxiv_2102_00547.PosDiagonal.toDiagSubgraph_injOn_diag`,
    `Papers.arxiv_2102_00547.PosDiagonal.subgraphDistAtLeastOne_toDiagSubgraph`
- **Per-diagonal and total path-partition upper bounds**:
  - `Papers.arxiv_2102_00547.card_filter_diagIndex_le`,
    `Papers.arxiv_2102_00547.card_filter_diagIndex_le_div`,
    `Papers.arxiv_2102_00547.card_le_sum_diagIndex_div`,
    `Papers.arxiv_2102_00547.sum_diagIndex_div_eq_diagPath_div`,
    `Papers.arxiv_2102_00547.card_le_sum_diagPath_div`,
    `Papers.arxiv_2102_00547.sum_Icc_diagPath_div_eq_pred`,
    `Papers.arxiv_2102_00547.card_le_sum_diagPath_div_pred`
- **Closed-form block sum and upper bounds on $D_l(n)$**:
  - `Papers.arxiv_2102_00547.sum_diagPath_div_mul_add`,
    `Papers.arxiv_2102_00547.sum_diagPath_div_eq_nat`,
    `Papers.arxiv_2102_00547.sum_diagPath_div_eq_int`,
    `Papers.arxiv_2102_00547.sum_diagPath_div_eq_rat`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_le_int`,
    `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_le_rat`,
    `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_le_nat`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_le`,
    `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_le_int`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_le`,
    `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_le_int`,
    `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_le_rat`
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_le`,
    `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_le_int`,
    `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_le_rat`
- **Concrete sanity checks**:
  - `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_three`,
    `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_four_le`

## Source correspondence

Read against `main.tex` (`arXiv:2102.00547`):
- Diagonal paths $P_0, P_r, P'_r$ (`lines 670–674`): `Papers.arxiv_2102_00547.diagPathVertex`,
  `Papers.arxiv_2102_00547.PosDiagonal.toDiagSubgraph`.
- Diagonal partition summation (``, `lines 761–770`):
  `Papers.arxiv_2102_00547.card_filter_diagIndex_le`,
  `Papers.arxiv_2102_00547.card_filter_diagIndex_le_div`,
  `Papers.arxiv_2102_00547.card_le_sum_diagIndex_div`,
  `Papers.arxiv_2102_00547.card_le_sum_diagPath_div`.
- Floor-sum bounds for $l = 2$ and $l = 3$ (``, ``):
  `Papers.arxiv_2102_00547.card_le_sum_diagPath_div_pred`.
- Upper half of `` (`lines 771–784`):
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_le`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_one_le_int`.
- Upper bound for $D_2(n)$ (``, `lines 785–901`, generalized to all `n` with
  `3 ∣ n`): `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_le`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_le_int`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_two_le_rat`.
- Upper bound for $D_3(n)$ (``, `lines 903–1046`, generalized to all `n` with
  `4 ∣ n`): `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_le`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_le_int`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_three_le_rat`.
- General upper bound for $D_l(n)$ (``, `lines 1048–1055`):
  `Papers.arxiv_2102_00547.sum_diagPath_div_mul_add`,
  `Papers.arxiv_2102_00547.sum_diagPath_div_eq_int`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_le_int`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_le_rat`,
  `Papers.arxiv_2102_00547.maxNonIntersectingDiagonals_le_nat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_00547

/-! ### 1. Diagonal Lattice Paths and Subpath Projection -/

section DiagonalPaths

/-- The `t`-th lattice point along the slope-$1$ diagonal path of index `c` in the
$(n + 1) \times (n + 1)$ grid. For `0 ≤ c` this enumerates the main or upper diagonal
`(t, c.natAbs + t)`; for `c < 0` it enumerates the lower diagonal `(c.natAbs + t, t)`. -/
@[expose]
def diagPathVertex (n : ℕ) (c : ℤ) (t : Fin (n + 1 - c.natAbs)) :
    Fin (n + 1) × Fin (n + 1) :=
  if 0 ≤ c then
    (⟨t.1, by omega⟩, ⟨c.natAbs + t.1, by omega⟩)
  else
    (⟨c.natAbs + t.1, by omega⟩, ⟨t.1, by omega⟩)

/-- Definitional unfolding of `Papers.arxiv_2102_00547.diagPathVertex`. -/
theorem diagPathVertex_def (n : ℕ) (c : ℤ) (t : Fin (n + 1 - c.natAbs)) :
    diagPathVertex n c t =
      if 0 ≤ c then
        (⟨t.1, by omega⟩, ⟨c.natAbs + t.1, by omega⟩)
      else
        (⟨c.natAbs + t.1, by omega⟩, ⟨t.1, by omega⟩) := by
  rfl

/-- The lattice-point parameterization along diagonal index `c` is injective. -/
theorem diagPathVertex_injective (n : ℕ) (c : ℤ) :
    Function.Injective (diagPathVertex n c) := by
  intro t₁ t₂ h
  rw [diagPathVertex_def, diagPathVertex_def] at h
  split_ifs at h with hc
  · have h1 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ (p.1 : ℕ)) h
    exact Fin.ext h1
  · have h2 := congrArg (fun p : Fin (n + 1) × Fin (n + 1) ↦ (p.2 : ℕ)) h
    exact Fin.ext h2

/-- Every vertex on the diagonal path of index `c` has coordinate difference `y - x = c`. -/
theorem diagPathVertex_diagIndex (n : ℕ) (c : ℤ) (t : Fin (n + 1 - c.natAbs)) :
    ((diagPathVertex n c t).2 : ℤ) - ((diagPathVertex n c t).1 : ℤ) = c := by
  rw [diagPathVertex_def]
  split_ifs with hc
  · dsimp only
    omega
  · dsimp only
    omega

namespace PosDiagonal

/-- The absolute diagonal index of a positive $l$-diagonal satisfies
`d.diagIndex.natAbs + l ≤ n`. -/
theorem diagIndex_natAbs_le {n l : ℕ} (d : PosDiagonal n l) :
    d.diagIndex.natAbs + l ≤ n := by
  rw [PosDiagonal.diagIndex_def]
  have hx := d.x_add_le
  have hy := d.y_add_le
  omega

/-- Along the diagonal path of index `c = d.diagIndex`, the interval
`[min d.x d.y, min d.x d.y + l]` fits strictly inside `Fin (n + 1 - c.natAbs)`. -/
theorem min_add_len_lt {n l : ℕ} (d : PosDiagonal n l) {c : ℤ} (hc : d.diagIndex = c) :
    min d.x d.y + l < n + 1 - c.natAbs := by
  rw [PosDiagonal.diagIndex_def] at hc
  have hx := d.x_add_le
  have hy := d.y_add_le
  omega

/-- The subgraph of `SimpleGraph.pathGraph (n + 1 - c.natAbs)` corresponding to a positive
$l$-diagonal `d` lying on diagonal line `c = d.diagIndex`. -/
@[expose]
def toDiagSubgraph {n l : ℕ} (d : PosDiagonal n l) {c : ℤ} (hc : d.diagIndex = c) :
    (SimpleGraph.pathGraph (n + 1 - c.natAbs)).Subgraph :=
  pathIntervalSubgraph (min d.x d.y) l (d.min_add_len_lt hc)

/-- Definitional unfolding of `Papers.arxiv_2102_00547.PosDiagonal.toDiagSubgraph`. -/
theorem toDiagSubgraph_def {n l : ℕ} (d : PosDiagonal n l) {c : ℤ} (hc : d.diagIndex = c) :
    d.toDiagSubgraph hc =
      pathIntervalSubgraph (min d.x d.y) l (d.min_add_len_lt hc) := by
  rfl

/-- The projected subgraph `d.toDiagSubgraph hc` is a subpath of length `l` in
`SimpleGraph.pathGraph (n + 1 - c.natAbs)`. -/
theorem subpathOfLength_toDiagSubgraph {n l : ℕ} (d : PosDiagonal n l) {c : ℤ}
    (hc : d.diagIndex = c) :
    SubpathOfLength (SimpleGraph.pathGraph (n + 1 - c.natAbs)) l
      (d.toDiagSubgraph hc) := by
  rw [toDiagSubgraph_def]
  exact subpathOfLength_pathIntervalSubgraph _ _ _

/-- Vertex membership characterization for
`Papers.arxiv_2102_00547.PosDiagonal.toDiagSubgraph`. -/
@[simp, grind =]
theorem mem_verts_toDiagSubgraph_iff {n l : ℕ} (d : PosDiagonal n l) {c : ℤ}
    (hc : d.diagIndex = c) {t : Fin (n + 1 - c.natAbs)} :
    t ∈ (d.toDiagSubgraph hc).verts ↔ min d.x d.y ≤ t.1 ∧ t.1 ≤ min d.x d.y + l := by
  rw [toDiagSubgraph_def, mem_verts_pathIntervalSubgraph_iff]

/-- A diagonal-path vertex `diagPathVertex n c t` belongs to `d.latticePoints` if and only if
`t` belongs to `(d.toDiagSubgraph hc).verts`. -/
theorem diagPathVertex_mem_latticePoints_iff {n l : ℕ} (d : PosDiagonal n l) {c : ℤ}
    (hc : d.diagIndex = c) (t : Fin (n + 1 - c.natAbs)) :
    diagPathVertex n c t ∈ d.latticePoints ↔ t ∈ (d.toDiagSubgraph hc).verts := by
  rw [PosDiagonal.mem_latticePoints_iff, mem_verts_toDiagSubgraph_iff, diagPathVertex_def]
  rw [PosDiagonal.diagIndex_def] at hc
  split_ifs with h0
  · dsimp only
    constructor
    · rintro ⟨s, hs, h1, h2⟩
      omega
    · intro ht
      exact ⟨t.1 - d.x, by omega, by omega, by omega⟩
  · dsimp only
    constructor
    · rintro ⟨s, hs, h1, h2⟩
      omega
    · intro ht
      exact ⟨t.1 - d.y, by omega, by omega, by omega⟩

/-- The image of `(d.toDiagSubgraph hc).verts` under `diagPathVertex n c` is precisely the
lattice-point set `d.latticePoints`. -/
theorem diagPathVertex_image_toDiagSubgraph {n l : ℕ} (d : PosDiagonal n l) {c : ℤ}
    (hc : d.diagIndex = c) :
    diagPathVertex n c '' (d.toDiagSubgraph hc).verts =
      (d.latticePoints : Set (Fin (n + 1) × Fin (n + 1))) := by
  ext p
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (diagPathVertex_mem_latticePoints_iff d hc t).mpr ht
  · intro hp
    obtain ⟨s, hs, h1, h2⟩ := PosDiagonal.mem_latticePoints_iff.mp hp
    have hlt : min d.x d.y + s < n + 1 - c.natAbs :=
      lt_of_le_of_lt (Nat.add_le_add_left hs _) (d.min_add_len_lt hc)
    refine ⟨⟨min d.x d.y + s, hlt⟩, ?_, ?_⟩
    · rw [mem_verts_toDiagSubgraph_iff]
      dsimp only
      omega
    · rw [diagPathVertex_def]
      rw [PosDiagonal.diagIndex_def] at hc
      split_ifs with h0
      · ext <;> dsimp only <;> omega
      · ext <;> dsimp only <;> omega

/-- On a fixed diagonal line `c`, `toDiagSubgraph` determines the positive $l$-diagonal uniquely. -/
theorem toDiagSubgraph_injOn_diag {n l : ℕ} {d₁ d₂ : PosDiagonal n l} {c : ℤ}
    (hc₁ : d₁.diagIndex = c) (hc₂ : d₂.diagIndex = c)
    (heq : d₁.toDiagSubgraph hc₁ = d₂.toDiagSubgraph hc₂) : d₁ = d₂ := by
  rw [toDiagSubgraph_def, toDiagSubgraph_def, pathIntervalSubgraph_eq_iff] at heq
  rw [PosDiagonal.diagIndex_def] at hc₁ hc₂
  exact PosDiagonal.ext (by omega) (by omega)

/-- Non-intersecting positive $l$-diagonals on the same diagonal line `c` map to subgraphs at
graph distance at least one in `SimpleGraph.pathGraph (n + 1 - c.natAbs)`. -/
theorem subgraphDistAtLeastOne_toDiagSubgraph {n l : ℕ} {d₁ d₂ : PosDiagonal n l} {c : ℤ}
    (hc₁ : d₁.diagIndex = c) (hc₂ : d₂.diagIndex = c) (hni : ¬ d₁.Intersects d₂) :
    SubgraphDistAtLeastOne (SimpleGraph.pathGraph (n + 1 - c.natAbs))
      (d₁.toDiagSubgraph hc₁) (d₂.toDiagSubgraph hc₂) := by
  rw [subgraphDistAtLeastOne_iff_disjoint, Set.disjoint_left]
  intro t ht₁ ht₂
  have hdisj : Disjoint d₁.latticePoints d₂.latticePoints := by
    simpa only [PosDiagonal.intersects_iff_not_disjoint_latticePoints, not_not] using hni
  exact Finset.disjoint_left.mp hdisj
    ((diagPathVertex_mem_latticePoints_iff d₁ hc₁ t).mpr ht₁)
    ((diagPathVertex_mem_latticePoints_iff d₂ hc₂ t).mpr ht₂)

end PosDiagonal

end DiagonalPaths

/-! ### 2. Per-Diagonal and Total Path-Partition Upper Bounds -/

section PathPartitionBounds

/-- In any non-intersecting arrangement `S`, the number of $l$-diagonals on diagonal line `c` is at
most `Papers.arxiv_2102_00547.maxIndependentSubpaths l (n + 1 - c.natAbs)`. -/
theorem card_filter_diagIndex_le {n l : ℕ} {S : Finset (PosDiagonal n l)}
    (hS : IsNonIntersectingArrangement S) (c : ℤ) :
    (S.filter fun d ↦ d.diagIndex = c).card ≤
      maxIndependentSubpaths l (n + 1 - c.natAbs) := by
  classical
  let Sc := S.filter fun d ↦ d.diagIndex = c
  let f : { d // d ∈ Sc } → (SimpleGraph.pathGraph (n + 1 - c.natAbs)).Subgraph :=
    fun d ↦ d.1.toDiagSubgraph (Finset.mem_filter.mp d.2).2
  have hf_inj : Function.Injective f := by
    intro d₁ d₂ h
    exact Subtype.ext (PosDiagonal.toDiagSubgraph_injOn_diag
      (Finset.mem_filter.mp d₁.2).2 (Finset.mem_filter.mp d₂.2).2 h)
  let ℱ : Finset ((SimpleGraph.pathGraph (n + 1 - c.natAbs)).Subgraph) :=
    Sc.attach.image f
  have hℱ : IsIndependentSubpathSet (n + 1 - c.natAbs) l ℱ := by
    rw [isIndependentSubpathSet_def]
    refine ⟨?_, ?_⟩
    · intro H hH
      rw [Finset.mem_image] at hH
      obtain ⟨d, _, rfl⟩ := hH
      exact d.1.subpathOfLength_toDiagSubgraph (Finset.mem_filter.mp d.2).2
    · intro H₁ hH₁ H₂ hH₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hH₁ hH₂
      obtain ⟨d₁, _, rfl⟩ := hH₁
      obtain ⟨d₂, _, rfl⟩ := hH₂
      have hdne : d₁.1 ≠ d₂.1 := fun h ↦ hne (congrArg f (Subtype.ext h))
      have hd₁S : d₁.1 ∈ S := (Finset.mem_filter.mp d₁.2).1
      have hd₂S : d₂.1 ∈ S := (Finset.mem_filter.mp d₂.2).1
      have hni : ¬ d₁.1.Intersects d₂.1 :=
        (isNonIntersectingArrangement_def S).mp hS hd₁S hd₂S hdne
      exact PosDiagonal.subgraphDistAtLeastOne_toDiagSubgraph
        (Finset.mem_filter.mp d₁.2).2 (Finset.mem_filter.mp d₂.2).2 hni
  have hcard : ℱ.card = Sc.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]
  exact hcard ▸ card_le_maxIndependentSubpaths hℱ

/-- In any non-intersecting arrangement `S`, the number of $l$-diagonals on diagonal line `c` is at
most `(n + 1 - c.natAbs) / (l + 1)`. -/
theorem card_filter_diagIndex_le_div {n l : ℕ} {S : Finset (PosDiagonal n l)}
    (hS : IsNonIntersectingArrangement S) (c : ℤ) :
    (S.filter fun d ↦ d.diagIndex = c).card ≤ (n + 1 - c.natAbs) / (l + 1) := by
  rw [← maxIndependentSubpaths_eq (n + 1 - c.natAbs) l]
  exact card_filter_diagIndex_le hS c

/-- The total number of positive $l$-diagonals in a non-intersecting arrangement `S` is bounded by
the sum of `(n + 1 - c.natAbs) / (l + 1)` over all diagonal indices `c ∈ [-n, n]`. -/
theorem card_le_sum_diagIndex_div {n l : ℕ} {S : Finset (PosDiagonal n l)}
    (hS : IsNonIntersectingArrangement S) :
    S.card ≤ ∑ c ∈ Finset.Icc (-(n : ℤ)) n, (n + 1 - c.natAbs) / (l + 1) := by
  have hmaps : ∀ d ∈ S, d.diagIndex ∈ Finset.Icc (-(n : ℤ)) n := by
    intro d _
    rw [Finset.mem_Icc]
    have hle := d.diagIndex_natAbs_le
    omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_le_sum fun c _ ↦ card_filter_diagIndex_le_div hS c

/-- Folding symmetric positive and negative diagonal indices `c ∈ [-n, n]` rewrites the full
diagonal floor sum as the main-diagonal term plus twice the sum over `x ∈ [1, n]`. -/
theorem sum_diagIndex_div_eq_diagPath_div (n l : ℕ) :
    ∑ c ∈ Finset.Icc (-(n : ℤ)) n, (n + 1 - c.natAbs) / (l + 1) =
      (n + 1) / (l + 1) + 2 * ∑ x ∈ Finset.Icc 1 n, (n + 1 - x) / (l + 1) := by
  let posSet : Finset ℤ := (Finset.Icc 1 n).image (fun x : ℕ ↦ (x : ℤ))
  let negSet : Finset ℤ := (Finset.Icc 1 n).image (fun x : ℕ ↦ -(x : ℤ))
  have hpart : Finset.Icc (-(n : ℤ)) n = ({0} : Finset ℤ) ∪ (posSet ∪ negSet) := by
    ext c
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      posSet, negSet]
    constructor
    · rintro ⟨hlo, hhi⟩
      rcases lt_trichotomy c 0 with hlt | rfl | hgt
      · right; right
        refine ⟨(-c).toNat, ⟨by omega, by omega⟩, by omega⟩
      · left; rfl
      · right; left
        refine ⟨c.toNat, ⟨by omega, by omega⟩, by omega⟩
    · rintro (rfl | ⟨x, ⟨hx1, hxn⟩, rfl⟩ | ⟨x, ⟨hx1, hxn⟩, rfl⟩) <;> omega
  have hdisj_pn : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [Finset.mem_image, Finset.mem_Icc, posSet, negSet] at hc₁ hc₂
    obtain ⟨x, ⟨hx1, _⟩, rfl⟩ := hc₁
    obtain ⟨y, ⟨hy1, _⟩, hy⟩ := hc₂
    omega
  have hdisj_0 : Disjoint ({0} : Finset ℤ) (posSet ∪ negSet) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union]
    simp only [Finset.mem_image, Finset.mem_Icc, posSet, negSet]
    rintro (⟨x, ⟨hx1, _⟩, hx0⟩ | ⟨x, ⟨hx1, _⟩, hx0⟩) <;> omega
  have hsum_pos :
      ∑ c ∈ posSet, (n + 1 - c.natAbs) / (l + 1) =
        ∑ x ∈ Finset.Icc 1 n, (n + 1 - x) / (l + 1) := by
    dsimp only [posSet]
    rw [Finset.sum_image (fun x _ y _ h ↦ Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Int.natAbs_natCast]
  have hsum_neg :
      ∑ c ∈ negSet, (n + 1 - c.natAbs) / (l + 1) =
        ∑ x ∈ Finset.Icc 1 n, (n + 1 - x) / (l + 1) := by
    dsimp only [negSet]
    rw [Finset.sum_image (fun x _ y _ h ↦ Nat.cast_injective (neg_inj.mp h))]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Int.natAbs_neg, Int.natAbs_natCast]
  rw [hpart, Finset.sum_union hdisj_0, Finset.sum_union hdisj_pn, Finset.sum_singleton,
    hsum_pos, hsum_neg]
  simp only [Int.natAbs_zero, Nat.sub_zero, two_mul]

/-- Any non-intersecting arrangement of positive $l$-diagonals in an $n \times n$ array has
cardinality at most `(n + 1) / (l + 1) + 2 * ∑ x ∈ Icc 1 n, (n + 1 - x) / (l + 1)`. -/
theorem card_le_sum_diagPath_div {n l : ℕ} {S : Finset (PosDiagonal n l)}
    (hS : IsNonIntersectingArrangement S) :
    S.card ≤ (n + 1) / (l + 1) + 2 * ∑ x ∈ Finset.Icc 1 n, (n + 1 - x) / (l + 1) := by
  rw [← sum_diagIndex_div_eq_diagPath_div n l]
  exact card_le_sum_diagIndex_div hS

/-- When `1 ≤ l`, the corner term `x = n` contributes `1 / (l + 1) = 0`, so the diagonal-path sum
over `Icc 1 n` equals the sum over `Icc 1 (n - 1)`. -/
theorem sum_Icc_diagPath_div_eq_pred {n l : ℕ} (hl : 1 ≤ l) :
    ∑ x ∈ Finset.Icc 1 n, (n + 1 - x) / (l + 1) =
      ∑ x ∈ Finset.Icc 1 (n - 1), (n + 1 - x) / (l + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    have hzero : (m + 1 + 1 - (m + 1)) / (l + 1) = 0 := by
      rw [Nat.div_eq_of_lt (by omega)]
    rw [hIcc, Finset.sum_insert hnotmem, hzero, zero_add]
    simp

/-- Any non-intersecting arrangement of positive $l$-diagonals in an $n \times n$ array has
cardinality at most `(n + 1) / (l + 1) + 2 * ∑ x ∈ Icc 1 (n - 1), (n + 1 - x) / (l + 1)`. -/
theorem card_le_sum_diagPath_div_pred {n l : ℕ} {S : Finset (PosDiagonal n l)}
    (hS : IsNonIntersectingArrangement S) :
    S.card ≤ (n + 1) / (l + 1) + 2 * ∑ x ∈ Finset.Icc 1 (n - 1), (n + 1 - x) / (l + 1) := by
  by_cases hl : 1 ≤ l
  · rw [← sum_Icc_diagPath_div_eq_pred hl]
    exact card_le_sum_diagPath_div hS
  · have hl0 : l = 0 := by omega
    subst hl0
    have : IsEmpty (PosDiagonal n 0) := PosDiagonal.isEmpty_zero_len n
    simp [Finset.eq_empty_of_isEmpty S]

end PathPartitionBounds

/-! ### 3. Closed-Form Block Sum and Upper Bounds on $D_l(n)$ -/

section ClosedFormAndUpperBounds

private theorem sum_diagPath_div_step {l a : ℕ} (hl : 1 ≤ l) :
    ((l + 1) * (a + 1) + 1) / (l + 1) +
        2 * ∑ x ∈ Finset.Icc 1 ((l + 1) * (a + 1)),
          ((l + 1) * (a + 1) + 1 - x) / (l + 1) =
      (((l + 1) * a + 1) / (l + 1) +
        2 * ∑ x ∈ Finset.Icc 1 ((l + 1) * a), ((l + 1) * a + 1 - x) / (l + 1)) +
        (2 * ((l + 1) * a) + 3) := by
  set n := (l + 1) * a
  have hn' : (l + 1) * (a + 1) = n + (l + 1) := by ring
  rw [hn']
  have hfirst : (n + (l + 1) + 1) / (l + 1) = (n + 1) / (l + 1) + 1 := by
    have : n + (l + 1) + 1 = (n + 1) + (l + 1) := by omega
    rw [this, Nat.add_div_right _ (Nat.succ_pos l)]
  have hsplit :
      Finset.Icc 1 (n + (l + 1)) =
        Finset.Icc 1 n ∪ Finset.Icc (n + 1) (n + (l + 1)) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (n + (l + 1))) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_Icc] at hx₁ hx₂
    omega
  have hsum_lo :
      ∑ x ∈ Finset.Icc 1 n, (n + (l + 1) + 1 - x) / (l + 1) =
        (∑ x ∈ Finset.Icc 1 n, (n + 1 - x) / (l + 1)) + n := by
    have hcongr :
        ∀ x ∈ Finset.Icc 1 n,
          (n + (l + 1) + 1 - x) / (l + 1) = (n + 1 - x) / (l + 1) + 1 := by
      intro x hx
      rw [Finset.mem_Icc] at hx
      have hsub : n + (l + 1) + 1 - x = (n + 1 - x) + (l + 1) := by omega
      rw [hsub, Nat.add_div_right _ (Nat.succ_pos l)]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
      smul_eq_mul, mul_one]
    omega
  have hsum_hi :
      ∑ x ∈ Finset.Icc (n + 1) (n + (l + 1)), (n + (l + 1) + 1 - x) / (l + 1) = 1 := by
    have hmem : n + 1 ∈ Finset.Icc (n + 1) (n + (l + 1)) := by
      rw [Finset.mem_Icc]
      omega
    rw [Finset.sum_eq_single (n + 1)]
    · have hsub : n + (l + 1) + 1 - (n + 1) = l + 1 := by omega
      rw [hsub, Nat.div_self (Nat.succ_pos l)]
    · intro x hx hne
      rw [Finset.mem_Icc] at hx
      exact Nat.div_eq_of_lt (by omega)
    · intro h
      exact absurd hmem h
  rw [hfirst, hsplit, Finset.sum_union hdisj, hsum_lo, hsum_hi]
  omega

/-- Exact polynomial identity for the diagonal-path floor sum at multiples `n = (l + 1) * a`
with `1 ≤ l`: multiplying the sum by `l + 1` and adding `n * l` yields `n ^ 2 + 2 * n`. -/
theorem sum_diagPath_div_mul_add {l a : ℕ} (hl : 1 ≤ l) :
    (l + 1) * (((l + 1) * a + 1) / (l + 1) +
        2 * ∑ x ∈ Finset.Icc 1 ((l + 1) * a), ((l + 1) * a + 1 - x) / (l + 1)) +
      ((l + 1) * a) * l =
      ((l + 1) * a) ^ 2 + 2 * ((l + 1) * a) := by
  induction a with
  | zero =>
    have h1 : 1 / (l + 1) = 0 := Nat.div_eq_of_lt (by omega)
    simp [h1]
  | succ k ih =>
    rw [sum_diagPath_div_step hl]
    linarith [ih]

/-- Natural-number closed form for the diagonal-path floor sum when `1 ≤ l` and `l + 1 ∣ n`. -/
theorem sum_diagPath_div_eq_nat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (n + 1) / (l + 1) + 2 * ∑ x ∈ Finset.Icc 1 n, (n + 1 - x) / (l + 1) =
      (n ^ 2 + 2 * n - n * l) / (l + 1) := by
  obtain ⟨a, rfl⟩ := hdvd
  have hmul := sum_diagPath_div_mul_add (a := a) hl
  have hsub :
      ((l + 1) * a) ^ 2 + 2 * ((l + 1) * a) - ((l + 1) * a) * l =
        (l + 1) * (((l + 1) * a + 1) / (l + 1) +
          2 * ∑ x ∈ Finset.Icc 1 ((l + 1) * a), ((l + 1) * a + 1 - x) / (l + 1)) := by
    omega
  rw [hsub, Nat.mul_div_right _ (Nat.succ_pos l)]

/-- Integer closed form for the diagonal-path floor sum when `1 ≤ l` and `l + 1 ∣ n`. -/
theorem sum_diagPath_div_eq_int {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (((n + 1) / (l + 1) + 2 * ∑ x ∈ Finset.Icc 1 n, (n + 1 - x) / (l + 1) : ℕ) : ℤ) =
      ((n : ℤ) ^ 2 - (n : ℤ) * ((l : ℤ) - 2)) / ((l : ℤ) + 1) := by
  obtain ⟨a, rfl⟩ := hdvd
  have hmul :
      (((l + 1) * (((l + 1) * a + 1) / (l + 1) +
          2 * ∑ x ∈ Finset.Icc 1 ((l + 1) * a), ((l + 1) * a + 1 - x) / (l + 1)) +
        ((l + 1) * a) * l : ℕ) : ℤ) =
      ((((l + 1) * a) ^ 2 + 2 * ((l + 1) * a) : ℕ) : ℤ) :=
    congrArg Nat.cast (sum_diagPath_div_mul_add (a := a) hl)
  set S : ℕ :=
    ((l + 1) * a + 1) / (l + 1) +
      2 * ∑ x ∈ Finset.Icc 1 ((l + 1) * a), ((l + 1) * a + 1 - x) / (l + 1)
  have hnum :
      ((((l + 1) * a : ℕ) : ℤ) ^ 2 - (((l + 1) * a : ℕ) : ℤ) * ((l : ℤ) - 2)) =
        ((l : ℤ) + 1) * (S : ℤ) := by
    push_cast at hmul ⊢
    linarith
  have hpos : ((l : ℤ) + 1) ≠ 0 := by omega
  rw [hnum, Int.mul_ediv_cancel_left _ hpos]

/-- Rational closed form for the diagonal-path floor sum when `1 ≤ l` and `l + 1 ∣ n`. -/
theorem sum_diagPath_div_eq_rat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (((n + 1) / (l + 1) + 2 * ∑ x ∈ Finset.Icc 1 n, (n + 1 - x) / (l + 1) : ℕ) : ℚ) =
      ((n : ℚ) ^ 2 - (n : ℚ) * ((l : ℚ) - 2)) / ((l : ℚ) + 1) := by
  obtain ⟨a, rfl⟩ := hdvd
  have hmul :
      (((l + 1) * (((l + 1) * a + 1) / (l + 1) +
          2 * ∑ x ∈ Finset.Icc 1 ((l + 1) * a), ((l + 1) * a + 1 - x) / (l + 1)) +
        ((l + 1) * a) * l : ℕ) : ℚ) =
      ((((l + 1) * a) ^ 2 + 2 * ((l + 1) * a) : ℕ) : ℚ) :=
    congrArg Nat.cast (sum_diagPath_div_mul_add (a := a) hl)
  set S : ℕ :=
    ((l + 1) * a + 1) / (l + 1) +
      2 * ∑ x ∈ Finset.Icc 1 ((l + 1) * a), ((l + 1) * a + 1 - x) / (l + 1)
  have hnum :
      ((((l + 1) * a : ℕ) : ℚ) ^ 2 - (((l + 1) * a : ℕ) : ℚ) * ((l : ℚ) - 2)) =
        (S : ℚ) * ((l : ℚ) + 1) := by
    push_cast at hmul ⊢
    linarith
  have hne : ((l : ℚ) + 1) ≠ 0 := by positivity
  rw [hnum, mul_div_cancel_right₀ _ hne]

/-- General natural-number upper bound on $D_l(n)$ when `1 ≤ l` and `l + 1 ∣ n`:
`D_l(n) ≤ (n ^ 2 + 2 * n - n * l) / (l + 1)`. -/
theorem maxNonIntersectingDiagonals_le_nat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    maxNonIntersectingDiagonals l n ≤ (n ^ 2 + 2 * n - n * l) / (l + 1) := by
  rw [maxNonIntersectingDiagonals_le_iff]
  intro S hS
  rw [← sum_diagPath_div_eq_nat hl hdvd]
  exact card_le_sum_diagPath_div hS

/-- General integer upper bound on $D_l(n)$ when `1 ≤ l` and `l + 1 ∣ n`:
`(D_l(n) : ℤ) ≤ (n ^ 2 - n * (l - 2)) / (l + 1)`. -/
theorem maxNonIntersectingDiagonals_le_int {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (maxNonIntersectingDiagonals l n : ℤ) ≤
      ((n : ℤ) ^ 2 - (n : ℤ) * ((l : ℤ) - 2)) / ((l : ℤ) + 1) := by
  rw [← sum_diagPath_div_eq_int hl hdvd, Nat.cast_le]
  exact maxNonIntersectingDiagonals_le_iff.mpr fun _ hS ↦ card_le_sum_diagPath_div hS

/-- General rational upper bound on $D_l(n)$ when `1 ≤ l` and `l + 1 ∣ n`:
`(D_l(n) : ℚ) ≤ (n ^ 2 - n * (l - 2)) / (l + 1)`. -/
theorem maxNonIntersectingDiagonals_le_rat {l n : ℕ} (hl : 1 ≤ l) (hdvd : l + 1 ∣ n) :
    (maxNonIntersectingDiagonals l n : ℚ) ≤
      ((n : ℚ) ^ 2 - (n : ℚ) * ((l : ℚ) - 2)) / ((l : ℚ) + 1) := by
  rw [← sum_diagPath_div_eq_rat hl hdvd, Nat.cast_le]
  exact maxNonIntersectingDiagonals_le_iff.mpr fun _ hS ↦ card_le_sum_diagPath_div hS

/-- Upper bound $D_1(n) \le (n^2 + n) / 2$ for every `n : ℕ` divisible by `2`. -/
theorem maxNonIntersectingDiagonals_one_le {n : ℕ} (hdvd : 2 ∣ n) :
    maxNonIntersectingDiagonals 1 n ≤ (n ^ 2 + n) / 2 := by
  have h := maxNonIntersectingDiagonals_le_nat (l := 1) (n := n) (by omega) hdvd
  have hsub : n ^ 2 + 2 * n - n * 1 = n ^ 2 + n := by omega
  simpa only [hsub] using h

/-- Integer upper bound $(D_1(n) : \mathbb{Z}) \le (n^2 + n) / 2$ for every `n : ℕ` divisible by
`2`. -/
theorem maxNonIntersectingDiagonals_one_le_int {n : ℕ} (hdvd : 2 ∣ n) :
    (maxNonIntersectingDiagonals 1 n : ℤ) ≤ ((n : ℤ) ^ 2 + n) / 2 := by
  have h := maxNonIntersectingDiagonals_le_int (l := 1) (n := n) (by omega) hdvd
  convert h using 1
  ring_nf

/-- Upper bound $D_2(n) \le n^2 / 3$ for every `n : ℕ` divisible by `3`. -/
theorem maxNonIntersectingDiagonals_two_le {n : ℕ} (hdvd : 3 ∣ n) :
    maxNonIntersectingDiagonals 2 n ≤ n ^ 2 / 3 := by
  have h := maxNonIntersectingDiagonals_le_nat (l := 2) (n := n) (by omega) hdvd
  have hsub : n ^ 2 + 2 * n - n * 2 = n ^ 2 := by omega
  simpa only [hsub] using h

/-- Integer upper bound $(D_2(n) : \mathbb{Z}) \le n^2 / 3$ for every `n : ℕ` divisible by `3`. -/
theorem maxNonIntersectingDiagonals_two_le_int {n : ℕ} (hdvd : 3 ∣ n) :
    (maxNonIntersectingDiagonals 2 n : ℤ) ≤ (n : ℤ) ^ 2 / 3 := by
  have h := maxNonIntersectingDiagonals_le_int (l := 2) (n := n) (by omega) hdvd
  convert h using 1
  ring_nf

/-- Rational upper bound $(D_2(n) : \mathbb{Q}) \le n^2 / 3$ for every `n : ℕ` divisible by `3`. -/
theorem maxNonIntersectingDiagonals_two_le_rat {n : ℕ} (hdvd : 3 ∣ n) :
    (maxNonIntersectingDiagonals 2 n : ℚ) ≤ (n : ℚ) ^ 2 / 3 := by
  have h := maxNonIntersectingDiagonals_le_rat (l := 2) (n := n) (by omega) hdvd
  convert h using 1
  ring

/-- Upper bound $D_3(n) \le (n^2 - n) / 4$ for every `n : ℕ` divisible by `4`. -/
theorem maxNonIntersectingDiagonals_three_le {n : ℕ} (hdvd : 4 ∣ n) :
    maxNonIntersectingDiagonals 3 n ≤ (n ^ 2 - n) / 4 := by
  have h := maxNonIntersectingDiagonals_le_nat (l := 3) (n := n) (by omega) hdvd
  have hsub : n ^ 2 + 2 * n - n * 3 = n ^ 2 - n := by omega
  simpa only [hsub] using h

/-- Integer upper bound $(D_3(n) : \mathbb{Z}) \le (n^2 - n) / 4$ for every `n : ℕ` divisible by
`4`. -/
theorem maxNonIntersectingDiagonals_three_le_int {n : ℕ} (hdvd : 4 ∣ n) :
    (maxNonIntersectingDiagonals 3 n : ℤ) ≤ ((n : ℤ) ^ 2 - n) / 4 := by
  have h := maxNonIntersectingDiagonals_le_int (l := 3) (n := n) (by omega) hdvd
  convert h using 1
  ring_nf

/-- Rational upper bound $(D_3(n) : \mathbb{Q}) \le (n^2 - n) / 4$ for every `n : ℕ` divisible by
`4`. -/
theorem maxNonIntersectingDiagonals_three_le_rat {n : ℕ} (hdvd : 4 ∣ n) :
    (maxNonIntersectingDiagonals 3 n : ℚ) ≤ ((n : ℚ) ^ 2 - n) / 4 := by
  have h := maxNonIntersectingDiagonals_le_rat (l := 3) (n := n) (by omega) hdvd
  convert h using 1
  ring

end ClosedFormAndUpperBounds

/-! ### 4. Concrete Sanity Checks -/

section SanityChecks

/-- Concrete exact evaluation $D_2(3) = 3$, combining the path-partition upper bound
$D_2(3) \le 3^2 / 3 = 3$ with an explicit three-diagonal witness $3 \le D_2(3)$. -/
theorem maxNonIntersectingDiagonals_two_three :
    maxNonIntersectingDiagonals 2 3 = 3 := by
  refine le_antisymm (maxNonIntersectingDiagonals_two_le (n := 3) (by decide)) ?_
  let d₀ : PosDiagonal 3 2 := PosDiagonal.mk 0 0 (by omega) (by omega) (by omega)
  let d₁ : PosDiagonal 3 2 := PosDiagonal.mk 1 0 (by omega) (by omega) (by omega)
  let d₂ : PosDiagonal 3 2 := PosDiagonal.mk 0 1 (by omega) (by omega) (by omega)
  let S : Finset (PosDiagonal 3 2) := {d₀, d₁, d₂}
  have hS : IsNonIntersectingArrangement S := by
    rw [isNonIntersectingArrangement_def]
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, S] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | exact PosDiagonal.not_intersects_of_diagIndex_ne (by decide)
  have hcard : S.card = 3 := by decide
  exact hcard ▸ card_le_maxNonIntersectingDiagonals hS

/-- Concrete upper-bound evaluation $D_3(4) \le 3$ in a $4 \times 4$ array. -/
theorem maxNonIntersectingDiagonals_three_four_le :
    maxNonIntersectingDiagonals 3 4 ≤ 3 :=
  maxNonIntersectingDiagonals_three_le (n := 4) (by decide)

end SanityChecks

end Papers.arxiv_2102_00547
