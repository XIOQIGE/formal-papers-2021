module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.Defs

/-!
# Structural Bounds and Column Slices for $P_3 \mathbin{\square} P_n$

Grid symmetries, `Fin 8` column-mask checkers, forbidden type-`1` end patterns, empty-column
existence for $k \ge 8$, the universal lower bound $n + 1 \le \gamma_s(P_3 \mathbin{\square} P_n)$,
$n + 1$ upper bounds for $n \in \{2,\dots,7,9\}$, empty-column splitting, and boundary-column
exclusions for $P_3 \mathbin{\square} P_n$, formalized in Lean with standard Lean axioms. (Exact
values
at $n \in \{8, 9, 10\}$, finite branch-and-bound reductions for $11 \le n \le 19$, and the final
theorem across all $n \ge 2$ follow in `P3PathExact.lean`.)

## Main declarations

- **Symmetries, column-mask checkers, and slice splitting**: `gridRowFlip`, `gridColRev`,
  `colMask`, `finsetOfMask`, `finsetOfCols`, `checkColsSecure`, `checkPrefixCols`, `leftSlice`,
  `rightSlice`.
- **Forbidden end patterns and empty-column existence**:
  `not_first_four_colType_one`, `not_last_four_colType_one`,
  `typeCount_zero_pos_of_card_eq_succ`,
  `exists_card_eq_succ_typeCount_zero_eq_zero_fin2`,
  `exists_card_eq_succ_typeCount_zero_eq_zero_fin7`.
- **Universal lower bound and boundary exclusions**:
  `succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph`,
  `not_colType_zero_eq_zero_of_four_le`, `not_colType_last_eq_zero_of_four_le`,
  `not_colFinset_pred_singleton_two`, `not_colFinset_pred_singleton_zero`.

## Source correspondence

- Section 6 (`\label{secp3pn}`): `\label{lem-P3Pnm0}`, `\label{fig-P3Pncases}`, and the
  lower-bound, splitting, and end-column machinery for `\label{thm-P3Pn}`.

## Formalization notes

- **`\label{lem-P3Pnm0}` (`k ≥ 8` threshold)**: The statement of `\label{lem-P3Pnm0}` omits the
  lower bound $k \ge 8$ needed to ensure that the first four copies and the last four copies of
  $P_3$ are disjoint. For $k = 2$ and $k = 7$ there exist secure dominating sets of size $k + 1$
  with $m_0 = 0$ (`exists_card_eq_succ_typeCount_zero_eq_zero_fin2` and
  `exists_card_eq_succ_typeCount_zero_eq_zero_fin7`); the sharp statement for $k \ge 8$ is proved
  in `typeCount_zero_pos_of_card_eq_succ`.
-/

@[expose] public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Grid Symmetries, Adjacency Helpers, and Local Boolean Verification -/

section GridHelpers

private lemma grid_adj_iff {k : ℕ} {r₁ r₂ : Fin 3} {c₁ c₂ : Fin k} :
    (pathGraph 3 □ pathGraph k).Adj (r₁, c₁) (r₂, c₂) ↔
      ((r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val) ∧ c₁.val = c₂.val) ∨
      ((c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val) ∧ r₁.val = r₂.val) := by
  simp [boxProd_adj, pathGraph_adj, Fin.ext_iff]

private lemma prod_ne_snd {k : ℕ} {r₁ r₂ : Fin 3} {c₁ c₂ : Fin k} (h : c₁.val ≠ c₂.val) :
    (r₁, c₁) ≠ (r₂, c₂) := fun heq ↦ h (congrArg (fun p ↦ p.2.val) heq)

/-- Row-reversal automorphism of `pathGraph 3 □ pathGraph k`. -/
def gridRowFlip (k : ℕ) :
    pathGraph 3 □ pathGraph k ≃g pathGraph 3 □ pathGraph k :=
  boxProdCongr rowRevIso (Iso.refl : pathGraph k ≃g pathGraph k)

/-- Column-reversal automorphism of `pathGraph 3 □ pathGraph k`. -/
def gridColRev (k : ℕ) :
    pathGraph 3 □ pathGraph k ≃g pathGraph 3 □ pathGraph k :=
  boxProdCongr (Iso.refl : pathGraph 3 ≃g pathGraph 3) (pathRevIso k)

lemma mem_map_gridRowFlip {k : ℕ} (S : Finset (Fin 3 × Fin k)) (r : Fin 3) (c : Fin k) :
    (r, c) ∈ S.map (gridRowFlip k).toEquiv.toEmbedding ↔ (r.rev, c) ∈ S := by
  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨⟨r', c'⟩, hS, heq⟩ ↦ ?_, fun hS ↦ ⟨(r.rev, c), hS, ?_⟩⟩
  · have hr : r'.rev = r := congrArg Prod.fst heq
    have hc : c' = c := congrArg Prod.snd heq
    subst hc; rw [← hr, Fin.rev_rev]; exact hS
  · change (r.rev.rev, c) = (r, c); rw [Fin.rev_rev]

lemma isSecure_map_gridRowFlip {k : ℕ} {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))) :
    IsSecureDominatingSet (pathGraph 3 □ pathGraph k)
      ((S.map (gridRowFlip k).toEquiv.toEmbedding : Finset _) : Set (Fin 3 × Fin k)) := by
  simpa [Finset.coe_map] using
    (Iso.isSecureDominatingSet_image_iff (gridRowFlip k) (S : Set (Fin 3 × Fin k))).mpr hS

lemma colType_map_gridRowFlip {k : ℕ} (S : Finset (Fin 3 × Fin k)) (c : Fin k) :
    colType (S.map (gridRowFlip k).toEquiv.toEmbedding) c = colType S c := by
  rw [colType_def, colType_def]
  exact Finset.card_bij (fun r _ ↦ r.rev)
    (fun r hr ↦ (mem_colFinset S c r.rev).mpr
      ((mem_map_gridRowFlip S r c).mp ((mem_colFinset _ c r).mp hr)))
    (fun _ _ _ _ h ↦ Fin.rev_inj.mp h)
    (fun r hr ↦ ⟨r.rev, (mem_colFinset _ c r.rev).mpr ((mem_map_gridRowFlip S r.rev c).mpr
      (by rw [Fin.rev_rev]; exact (mem_colFinset S c r).mp hr)), Fin.rev_rev r⟩)

lemma mem_map_gridColRev {k : ℕ} (S : Finset (Fin 3 × Fin k)) (r : Fin 3) (c : Fin k) :
    (r, c) ∈ S.map (gridColRev k).toEquiv.toEmbedding ↔ (r, c.rev) ∈ S := by
  simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨⟨r', c'⟩, hS, heq⟩ ↦ ?_, fun hS ↦ ⟨(r, c.rev), hS, ?_⟩⟩
  · have hr : r' = r := congrArg Prod.fst heq
    have hc : c'.rev = c := congrArg Prod.snd heq
    subst hr; rw [← hc, Fin.rev_rev]; exact hS
  · change (r, c.rev.rev) = (r, c); rw [Fin.rev_rev]

lemma isSecure_map_gridColRev {k : ℕ} {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))) :
    IsSecureDominatingSet (pathGraph 3 □ pathGraph k)
      ((S.map (gridColRev k).toEquiv.toEmbedding : Finset _) : Set (Fin 3 × Fin k)) := by
  simpa [Finset.coe_map] using
    (Iso.isSecureDominatingSet_image_iff (gridColRev k) (S : Set (Fin 3 × Fin k))).mpr hS

lemma colFinset_map_gridColRev {k : ℕ} (S : Finset (Fin 3 × Fin k)) (c : Fin k) :
    colFinset (S.map (gridColRev k).toEquiv.toEmbedding) c = colFinset S c.rev := by
  ext r; rw [mem_colFinset, mem_colFinset, mem_map_gridColRev]

lemma colType_map_gridColRev {k : ℕ} (S : Finset (Fin 3 × Fin k)) (c : Fin k) :
    colType (S.map (gridColRev k).toEquiv.toEmbedding) c = colType S c.rev := by
  rw [colType_def, colType_def, colFinset_map_gridColRev]

/-- Neighbor list of a vertex `r : Fin 3` in `pathGraph 3`. -/
def rowNeighbors : Fin 3 → List (Fin 3)
  | 0 => [1]
  | 1 => [0, 2]
  | 2 => [1]

lemma mem_rowNeighbors_iff {r₁ r₂ : Fin 3} :
    r₂ ∈ rowNeighbors r₁ ↔ (pathGraph 3).Adj r₁ r₂ := by
  fin_cases r₁ <;> fin_cases r₂ <;> decide

/-- Neighbor list of a vertex `c : Fin n` in `pathGraph n`. -/
def colNeighbors {n : ℕ} (c : Fin n) : List (Fin n) :=
  (if h : 0 < c.val then [⟨c.val - 1, by omega⟩] else []) ++
  (if h : c.val + 1 < n then [⟨c.val + 1, by omega⟩] else [])

lemma mem_colNeighbors_iff {n : ℕ} {c₁ c₂ : Fin n} :
    c₂ ∈ colNeighbors c₁ ↔ (pathGraph n).Adj c₁ c₂ := by
  have := c₁.isLt; have := c₂.isLt
  rw [colNeighbors, List.mem_append, pathGraph_adj]
  split_ifs with h1 h2 <;> simp [Fin.ext_iff] <;> omega

/-- Neighbor list of a vertex `v : Fin 3 × Fin n` in `pathGraph 3 □ pathGraph n`. -/
def gridNeighbors {n : ℕ} (v : Fin 3 × Fin n) : List (Fin 3 × Fin n) :=
  (rowNeighbors v.1).map (·, v.2) ++ (colNeighbors v.2).map (v.1, ·)

lemma mem_gridNeighbors_iff {n : ℕ} {v w : Fin 3 × Fin n} :
    w ∈ gridNeighbors v ↔ (pathGraph 3 □ pathGraph n).Adj v w := by
  rcases v with ⟨rv, cv⟩; rcases w with ⟨rw_, cw⟩
  simp only [gridNeighbors, List.mem_append, List.mem_map, Prod.mk.injEq, boxProd_adj]
  constructor
  · rintro (⟨r, hr, rfl, rfl⟩ | ⟨c, hc, rfl, rfl⟩)
    · exact Or.inl ⟨mem_rowNeighbors_iff.mp hr, rfl⟩
    · exact Or.inr ⟨mem_colNeighbors_iff.mp hc, rfl⟩
  · rintro (⟨hr, rfl⟩ | ⟨hc, rfl⟩)
    · exact Or.inl ⟨rw_, mem_rowNeighbors_iff.mpr hr, rfl, rfl⟩
    · exact Or.inr ⟨cw, mem_colNeighbors_iff.mpr hc, rfl, rfl⟩

/-- Executable Boolean adjacency test on `pathGraph 3 □ pathGraph n`. -/
def gridAdjBool {n : ℕ} (x y : Fin 3 × Fin n) : Bool :=
  ((x.1.val + 1 == y.1.val || y.1.val + 1 == x.1.val) && x.2.val == y.2.val) ||
  ((x.2.val + 1 == y.2.val || y.2.val + 1 == x.2.val) && x.1.val == y.1.val)

lemma gridAdjBool_eq_true_iff {n : ℕ} {x y : Fin 3 × Fin n} :
    gridAdjBool x y = true ↔ (pathGraph 3 □ pathGraph n).Adj x y := by
  rcases x with ⟨rx, cx⟩; rcases y with ⟨ry, cy⟩
  rw [grid_adj_iff]
  simp [gridAdjBool]

/-- Tests whether row `r : Fin 3` is set in the `3`-bit column mask `m : Fin 8`. -/
def maskMem (m : Fin 8) (r : Fin 3) : Bool := (m.val >>> r.val) &&& 1 == 1

/-- Number of vertices in `Fin 3` encoded by a `3`-bit column mask `m : Fin 8`. -/
def maskCard : Fin 8 → ℕ := ![0, 1, 1, 2, 1, 2, 2, 3]

/-- Subset of `Fin 3 × Fin n` specified by a column-mask profile `cols : Fin n → Fin 8`. -/
def finsetOfCols {n : ℕ} (cols : Fin n → Fin 8) : Finset (Fin 3 × Fin n) :=
  Finset.univ.filter fun x ↦ maskMem (cols x.2) x.1

lemma mem_finsetOfCols {n : ℕ} (cols : Fin n → Fin 8) (v : Fin 3 × Fin n) :
    v ∈ finsetOfCols cols ↔ maskMem (cols v.2) v.1 = true := by
  simp [finsetOfCols]

lemma colType_finsetOfCols {n : ℕ} (cols : Fin n → Fin 8) (c : Fin n) :
    colType (finsetOfCols cols) c = maskCard (cols c) := by
  rw [colType_def]
  have heq : colFinset (finsetOfCols cols) c =
      Finset.univ.filter (fun r ↦ maskMem (cols c) r) := by
    ext r; simp [mem_colFinset, finsetOfCols]
  rw [heq]
  generalize cols c = m
  revert m; decide

lemma card_finsetOfCols {n : ℕ} (cols : Fin n → Fin 8) :
    (finsetOfCols cols).card = ∑ c : Fin n, maskCard (cols c) := by
  rw [← sum_colType_eq_card]
  exact Finset.sum_congr rfl fun c _ ↦ colType_finsetOfCols cols c

/-- Executable Boolean check deciding whether `finsetOfCols cols` is a secure dominating set of
`pathGraph 3 □ pathGraph n`. -/
def checkColsSecure {n : ℕ} (cols : Fin n → Fin 8) : Bool :=
  (List.finRange 3).all fun r ↦ (List.finRange n).all fun c ↦
    let v := (r, c)
    maskMem (cols c) r || (gridNeighbors v).any fun w ↦
      maskMem (cols w.2) w.1 && (gridNeighbors w).all fun z ↦
        maskMem (cols z.2) z.1 || decide (z = v) || gridAdjBool z v ||
          (gridNeighbors z).any fun u ↦ maskMem (cols u.2) u.1 && decide (u ≠ w)

lemma isSecureDominatingSet_finsetOfCols {n : ℕ} {cols : Fin n → Fin 8}
    (h : checkColsSecure cols = true) :
    IsSecureDominatingSet (pathGraph 3 □ pathGraph n)
      ((finsetOfCols cols : Finset (Fin 3 × Fin n)) : Set (Fin 3 × Fin n)) := by
  refine isSecureDominatingSet_of_local fun ⟨r, c⟩ hv ↦ ?_
  simp only [Finset.mem_coe, mem_finsetOfCols] at hv
  simp only [checkColsSecure, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at h
  rcases h r trivial c trivial with hvS | ⟨w, hw_nb, hwS, hz_all⟩
  · exact absurd hvS hv
  · refine ⟨w, (mem_finsetOfCols cols w).mpr hwS, mem_gridNeighbors_iff.mp hw_nb,
      fun z hzS hzv hzw ↦ ?_⟩
    simp only [Finset.mem_coe, mem_finsetOfCols] at hzS
    have hzw' : z ∈ gridNeighbors w := mem_gridNeighbors_iff.mpr hzw.symm
    rcases hz_all z hzw' with ((hz1 | hz2) | hz3) | ⟨u, hu_nb, huS, huw⟩
    · exact absurd hz1 hzS
    · exact absurd hz2 hzv
    · exact Or.inl (gridAdjBool_eq_true_iff.mp hz3)
    · exact Or.inr ⟨u, (mem_finsetOfCols cols u).mpr huS, huw, mem_gridNeighbors_iff.mp hu_nb⟩

/-- `3`-bit column mask (`Fin 8`) encoding `colFinset S c`. -/
def colMask {n : ℕ} (S : Finset (Fin 3 × Fin n)) (c : Fin n) : Fin 8 :=
  ⟨(if (0, c) ∈ S then 1 else 0) + (if (1, c) ∈ S then 2 else 0) +
    (if (2, c) ∈ S then 4 else 0), by split_ifs <;> omega⟩

lemma maskMem_colMask {n : ℕ} (S : Finset (Fin 3 × Fin n)) (c : Fin n) (r : Fin 3) :
    maskMem (colMask S c) r = decide ((r, c) ∈ S) := by
  by_cases h0 : (0, c) ∈ S <;> by_cases h1 : (1, c) ∈ S <;> by_cases h2 : (2, c) ∈ S <;>
    fin_cases r <;> simp [colMask, maskMem, h0, h1, h2]

/-- Subset of `Fin 3` decoded from a `3`-bit column mask `m : Fin 8`. -/
def finsetOfMask (m : Fin 8) : Finset (Fin 3) :=
  Finset.univ.filter (fun r ↦ maskMem m r)

lemma colFinset_eq_finsetOfMask {n : ℕ} (S : Finset (Fin 3 × Fin n)) (c : Fin n) :
    colFinset S c = finsetOfMask (colMask S c) := by
  ext r; simp [mem_colFinset, finsetOfMask, maskMem_colMask]

lemma finsetOfMask_inj : Function.Injective finsetOfMask := by
  intro m₁ m₂ h; revert h; revert m₁ m₂; decide

lemma colMask_eq_iff_colFinset {n : ℕ} {S : Finset (Fin 3 × Fin n)} {c : Fin n}
    {m : Fin 8} : colMask S c = m ↔ colFinset S c = finsetOfMask m := by
  rw [colFinset_eq_finsetOfMask, finsetOfMask_inj.eq_iff]

lemma colType_eq_maskCard_colMask {n : ℕ} (S : Finset (Fin 3 × Fin n)) (c : Fin n) :
    colType S c = maskCard (colMask S c) := by
  rw [colType_def, colFinset_eq_finsetOfMask]
  generalize colMask S c = m; revert m; decide

lemma colMask_mem_type1_iff {n : ℕ} {S : Finset (Fin 3 × Fin n)} {c : Fin n} :
    colMask S c ∈ ({1, 2, 4} : Finset (Fin 8)) ↔ colType S c = 1 := by
  rw [colType_eq_maskCard_colMask]; generalize colMask S c = m; revert m; decide

lemma colMask_mem_type2_iff {n : ℕ} {S : Finset (Fin 3 × Fin n)} {c : Fin n} :
    colMask S c ∈ ({3, 5, 6} : Finset (Fin 8)) ↔ colType S c = 2 := by
  rw [colType_eq_maskCard_colMask]; generalize colMask S c = m; revert m; decide

lemma colMask_eq_zero_iff {n : ℕ} {S : Finset (Fin 3 × Fin n)} {c : Fin n} :
    colMask S c = 0 ↔ colType S c = 0 := by
  rw [colType_eq_maskCard_colMask]; generalize colMask S c = m; revert m; decide

lemma colMask_eq_seven_iff {n : ℕ} {S : Finset (Fin 3 × Fin n)} {c : Fin n} :
    colMask S c = 7 ↔ colType S c = 3 := by
  rw [colType_eq_maskCard_colMask]; generalize colMask S c = m; revert m; decide

lemma colMask_map_gridColRev {n : ℕ} (S : Finset (Fin 3 × Fin n)) (c : Fin n) :
    colMask (S.map (gridColRev n).toEquiv.toEmbedding) c = colMask S c.rev := by
  apply finsetOfMask_inj
  rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask, colFinset_map_gridColRev]

lemma checkColsSecure_of_isSecure {n : ℕ} {S : Finset (Fin 3 × Fin n)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph n) (S : Set (Fin 3 × Fin n))) :
    checkColsSecure (colMask S) = true := by
  simp only [checkColsSecure, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  intro r _ c _
  by_cases hv : (r, c) ∈ S
  · exact Or.inl (by rw [maskMem_colMask]; exact decide_eq_true hv)
  · obtain ⟨w, hwS, hadj, hdom⟩ := (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (r, c) hv
    refine Or.inr ⟨w, mem_gridNeighbors_iff.mpr hadj,
      by rw [maskMem_colMask]; exact decide_eq_true hwS, fun z hzw ↦ ?_⟩
    by_cases hzS : z ∈ S
    · exact Or.inl (Or.inl (Or.inl (by rw [maskMem_colMask]; exact decide_eq_true hzS)))
    · by_cases hzv : z = (r, c)
      · exact Or.inl (Or.inl (Or.inr hzv))
      · by_cases hz_adj : gridAdjBool z (r, c) = true
        · exact Or.inl (Or.inr hz_adj)
        · have hz_not : z ∉ ((S : Set (Fin 3 × Fin n)) \ {w}) ∪ {(r, c)} := by simp [hzS, hzv]
          obtain ⟨u, (⟨huS, huw⟩ | rfl), hzu⟩ := hdom z hz_not
          · exact Or.inr ⟨u, mem_gridNeighbors_iff.mpr hzu,
              by rw [maskMem_colMask]; exact decide_eq_true huS, huw⟩
          · exact absurd (gridAdjBool_eq_true_iff.mpr hzu) hz_adj

/-- Executable Boolean check verifying the local secure domination condition on columns
`0 .. m - 2` of an `m`-column prefix `cols : Fin m → Fin 8`. -/
def checkPrefixCols {m : ℕ} (cols : Fin m → Fin 8) : Bool :=
  (List.finRange 3).all fun r ↦ (List.finRange m).all fun c ↦
    decide (m ≤ c.val + 1) || maskMem (cols c) r ||
      (gridNeighbors (r, c)).any fun w ↦
        maskMem (cols w.2) w.1 && (gridNeighbors w).all fun z ↦
          decide (m ≤ z.2.val + 1) || maskMem (cols z.2) z.1 ||
            decide (z = (r, c)) || gridAdjBool z (r, c) ||
            (gridNeighbors z).any fun u ↦ maskMem (cols u.2) u.1 && decide (u ≠ w)

lemma checkPrefixCols_of_isSecure {k m : ℕ} (hmk : m ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))) :
    checkPrefixCols (fun i : Fin m ↦ colMask S ⟨i.val, by omega⟩) = true := by
  simp only [checkPrefixCols, List.all_eq_true, List.mem_finRange, Bool.or_eq_true,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  intro r _ c _
  by_cases hc_end : m ≤ c.val + 1
  · exact Or.inl (Or.inl hc_end)
  · by_cases hv : (r, ⟨c.val, by omega⟩) ∈ S
    · exact Or.inl (Or.inr (by rw [maskMem_colMask]; exact decide_eq_true hv))
    · obtain ⟨⟨rw_, cw⟩, hwS, hadj, hdom⟩ :=
        (isSecureDominatingSet_iff_forall_notMem _ _).mp hS (r, ⟨c.val, by omega⟩) hv
      have := cw.isLt
      have hcw_lt : cw.val < m := by rw [grid_adj_iff] at hadj; dsimp at hadj; omega
      let w : Fin 3 × Fin m := (rw_, ⟨cw.val, hcw_lt⟩)
      have hw_nb : w ∈ gridNeighbors (r, c) := by
        rw [mem_gridNeighbors_iff, grid_adj_iff]; rw [grid_adj_iff] at hadj; simpa [w] using hadj
      refine Or.inr ⟨w, hw_nb, by dsimp [w]; rw [maskMem_colMask]; exact decide_eq_true hwS,
        fun ⟨rz, cz⟩ hzw ↦ ?_⟩
      by_cases hz_end : m ≤ cz.val + 1
      · exact Or.inl (Or.inl (Or.inl (Or.inl hz_end)))
      · by_cases hzS : (rz, ⟨cz.val, by omega⟩) ∈ S
        · exact Or.inl (Or.inl (Or.inl (Or.inr
            (by dsimp; rw [maskMem_colMask]; exact decide_eq_true hzS))))
        · by_cases hzv : (rz, cz) = (r, c)
          · exact Or.inl (Or.inl (Or.inr hzv))
          · by_cases hz_adj : gridAdjBool (rz, cz) (r, c) = true
            · exact Or.inl (Or.inr hz_adj)
            · have hz_not : (rz, ⟨cz.val, by omega⟩) ∉
                  ((S : Set (Fin 3 × Fin k)) \ {(rw_, cw)}) ∪ {(r, ⟨c.val, by omega⟩)} := by
                rintro (⟨h1, _⟩ | h2)
                · exact hzS h1
                · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp h2) with ⟨rfl, hcz⟩
                  rw [Fin.ext_iff] at hcz; exact hzv (Prod.ext rfl (Fin.ext hcz))
              obtain ⟨⟨ru, cu⟩, (⟨huS, huw⟩ | hueq), hzu⟩ := hdom _ hz_not
              · have := cu.isLt
                have hcu_lt : cu.val < m := by rw [grid_adj_iff] at hzu; dsimp at hzu; omega
                refine Or.inr ⟨(ru, ⟨cu.val, hcu_lt⟩), ?_,
                  by dsimp; rw [maskMem_colMask]; exact decide_eq_true huS, fun h ↦ ?_⟩
                · rw [mem_gridNeighbors_iff, grid_adj_iff]; rw [grid_adj_iff] at hzu
                  simpa using hzu
                · rcases Prod.mk.injEq .. |>.mp h with ⟨rfl, hcu_eq⟩
                  rw [Fin.ext_iff] at hcu_eq; exact huw (Prod.ext rfl (Fin.ext hcu_eq))
              · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp hueq) with ⟨rfl, hcu⟩
                rw [Fin.ext_iff] at hcu
                have hadj' : (pathGraph 3 □ pathGraph m).Adj (rz, cz) (ru, c) := by
                  rw [grid_adj_iff]; rw [grid_adj_iff] at hzu; dsimp at hcu hzu ⊢; omega
                exact absurd (gridAdjBool_eq_true_iff.mpr hadj') hz_adj

/-! ### 1b. Row-Indexed Domination, Guarding, and Column-Slice Lemmas -/

lemma colFinset_map_gridRowFlip {k : ℕ} (S : Finset (Fin 3 × Fin k)) (c : Fin k) :
    colFinset (S.map (gridRowFlip k).toEquiv.toEmbedding) c =
      (colFinset S c).map Fin.revPerm.toEmbedding := by
  ext r; rw [mem_colFinset, mem_map_gridRowFlip]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.revPerm_apply, mem_colFinset]
  exact ⟨fun h ↦ ⟨r.rev, h, Fin.rev_rev r⟩, fun ⟨x, hx, heq⟩ ↦ by subst heq; rwa [Fin.rev_rev]⟩

private lemma ex_adj_row0 {k c : ℕ} (hc : c < k) {P : Fin 3 × Fin k → Prop} :
    (∃ u, P u ∧ (pathGraph 3 □ pathGraph k).Adj (0, ⟨c, hc⟩) u) →
      P (1, ⟨c, hc⟩) ∨ (∃ h : 0 < c, P (0, ⟨c - 1, by omega⟩)) ∨
        (∃ h : c + 1 < k, P (0, ⟨c + 1, by omega⟩)) := by
  rintro ⟨⟨ru, cu⟩, hP, hadj⟩; have := ru.isLt; have := cu.isLt
  rw [grid_adj_iff] at hadj; simp only [Fin.val_zero] at hadj
  rcases hadj with ⟨hru, hcu⟩ | ⟨hcu | hcu, hru⟩
  · have heq : (ru, cu) = (1, ⟨c, hc⟩) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hcu.symm)
    exact Or.inl (heq ▸ hP)
  · have heq : (ru, cu) = (0, ⟨c + 1, by omega⟩) :=
      Prod.ext (Fin.ext hru.symm) (Fin.ext (by dsimp; omega))
    exact Or.inr (Or.inr ⟨by omega, heq ▸ hP⟩)
  · have heq : (ru, cu) = (0, ⟨c - 1, by omega⟩) :=
      Prod.ext (Fin.ext hru.symm) (Fin.ext (by dsimp; omega))
    exact Or.inr (Or.inl ⟨by omega, heq ▸ hP⟩)

private lemma ex_adj_row1 {k c : ℕ} (hc : c < k) {P : Fin 3 × Fin k → Prop} :
    (∃ u, P u ∧ (pathGraph 3 □ pathGraph k).Adj (1, ⟨c, hc⟩) u) →
      P (0, ⟨c, hc⟩) ∨ P (2, ⟨c, hc⟩) ∨ (∃ h : 0 < c, P (1, ⟨c - 1, by omega⟩)) ∨
        (∃ h : c + 1 < k, P (1, ⟨c + 1, by omega⟩)) := by
  rintro ⟨⟨ru, cu⟩, hP, hadj⟩; have := ru.isLt; have := cu.isLt
  rw [grid_adj_iff] at hadj; simp only [Fin.val_one] at hadj
  rcases hadj with ⟨hru | hru, hcu⟩ | ⟨hcu | hcu, hru⟩
  · have heq : (ru, cu) = (2, ⟨c, hc⟩) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hcu.symm)
    exact Or.inr (Or.inl (heq ▸ hP))
  · have heq : (ru, cu) = (0, ⟨c, hc⟩) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hcu.symm)
    exact Or.inl (heq ▸ hP)
  · have heq : (ru, cu) = (1, ⟨c + 1, by omega⟩) :=
      Prod.ext (Fin.ext hru.symm) (Fin.ext (by dsimp; omega))
    exact Or.inr (Or.inr (Or.inr ⟨by omega, heq ▸ hP⟩))
  · have heq : (ru, cu) = (1, ⟨c - 1, by omega⟩) :=
      Prod.ext (Fin.ext hru.symm) (Fin.ext (by dsimp; omega))
    exact Or.inr (Or.inr (Or.inl ⟨by omega, heq ▸ hP⟩))

private lemma ex_adj_row2 {k c : ℕ} (hc : c < k) {P : Fin 3 × Fin k → Prop} :
    (∃ u, P u ∧ (pathGraph 3 □ pathGraph k).Adj (2, ⟨c, hc⟩) u) →
      P (1, ⟨c, hc⟩) ∨ (∃ h : 0 < c, P (2, ⟨c - 1, by omega⟩)) ∨
        (∃ h : c + 1 < k, P (2, ⟨c + 1, by omega⟩)) := by
  rintro ⟨⟨ru, cu⟩, hP, hadj⟩; have := ru.isLt; have := cu.isLt
  rw [grid_adj_iff] at hadj; simp only [Fin.val_two] at hadj
  rcases hadj with ⟨hru, hcu⟩ | ⟨hcu | hcu, hru⟩
  · have heq : (ru, cu) = (1, ⟨c, hc⟩) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext hcu.symm)
    exact Or.inl (heq ▸ hP)
  · have heq : (ru, cu) = (2, ⟨c + 1, by omega⟩) :=
      Prod.ext (Fin.ext hru.symm) (Fin.ext (by dsimp; omega))
    exact Or.inr (Or.inr ⟨by omega, heq ▸ hP⟩)
  · have heq : (ru, cu) = (2, ⟨c - 1, by omega⟩) :=
      Prod.ext (Fin.ext hru.symm) (Fin.ext (by dsimp; omega))
    exact Or.inr (Or.inl ⟨by omega, heq ▸ hP⟩)

private lemma dom_row0 {k c : ℕ} (hc : c < k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (h0 : (0, ⟨c, hc⟩) ∉ S) :
    (1, ⟨c, hc⟩) ∈ S ∨ (∃ h : 0 < c, (0, ⟨c - 1, by omega⟩) ∈ S) ∨
      (∃ h : c + 1 < k, (0, ⟨c + 1, by omega⟩) ∈ S) :=
  ex_adj_row0 hc (P := (· ∈ S)) (hS.isDominatingSet _ h0)

private lemma dom_row1 {k c : ℕ} (hc : c < k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (h1 : (1, ⟨c, hc⟩) ∉ S) :
    (0, ⟨c, hc⟩) ∈ S ∨ (2, ⟨c, hc⟩) ∈ S ∨ (∃ h : 0 < c, (1, ⟨c - 1, by omega⟩) ∈ S) ∨
      (∃ h : c + 1 < k, (1, ⟨c + 1, by omega⟩) ∈ S) :=
  ex_adj_row1 hc (P := (· ∈ S)) (hS.isDominatingSet _ h1)

private lemma dom_row2 {k c : ℕ} (hc : c < k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (h2 : (2, ⟨c, hc⟩) ∉ S) :
    (1, ⟨c, hc⟩) ∈ S ∨ (∃ h : 0 < c, (2, ⟨c - 1, by omega⟩) ∈ S) ∨
      (∃ h : c + 1 < k, (2, ⟨c + 1, by omega⟩) ∈ S) :=
  ex_adj_row2 hc (P := (· ∈ S)) (hS.isDominatingSet _ h2)

private lemma ex_guard {k : ℕ} {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    {v : Fin 3 × Fin k} (hv : v ∉ S) :
    ∃ w, Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)) w v ∧
      (pathGraph 3 □ pathGraph k).Adj v w := by
  obtain ⟨w, hwS, hadj, hdom⟩ := (isSecureDominatingSet_iff_forall_notMem _ _).mp hS v hv
  exact ⟨w, (guards_iff _ _ _ _).mpr ⟨hwS, hadj, hdom⟩, hadj⟩

private lemma guard_row0 {k c : ℕ} (hc : c < k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (h0 : (0, ⟨c, hc⟩) ∉ S) :
    Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)) (1, ⟨c, hc⟩) (0, ⟨c, hc⟩) ∨
    (∃ h : 0 < c, Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))
      (0, ⟨c - 1, by omega⟩) (0, ⟨c, hc⟩)) ∨
    (∃ h : c + 1 < k, Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))
      (0, ⟨c + 1, by omega⟩) (0, ⟨c, hc⟩)) :=
  ex_adj_row0 hc (ex_guard hS h0)

private lemma guard_row1 {k c : ℕ} (hc : c < k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (h1 : (1, ⟨c, hc⟩) ∉ S) :
    Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)) (0, ⟨c, hc⟩) (1, ⟨c, hc⟩) ∨
    Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)) (2, ⟨c, hc⟩) (1, ⟨c, hc⟩) ∨
    (∃ h : 0 < c, Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))
      (1, ⟨c - 1, by omega⟩) (1, ⟨c, hc⟩)) ∨
    (∃ h : c + 1 < k, Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))
      (1, ⟨c + 1, by omega⟩) (1, ⟨c, hc⟩)) :=
  ex_adj_row1 hc (ex_guard hS h1)

private lemma guards_mem {k : ℕ} {S : Finset (Fin 3 × Fin k)} {w v : Fin 3 × Fin k}
    (hg : Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)) w v) : w ∈ S :=
  (guards_iff _ _ _ _ |>.mp hg).1

private lemma guards_cover {k : ℕ} {S : Finset (Fin 3 × Fin k)} {w v z : Fin 3 × Fin k}
    (hg : Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)) w v)
    (hzS : z ∉ S) (hzv : z ≠ v) :
    (pathGraph 3 □ pathGraph k).Adj z v ∨
      ∃ u, (u ∈ S ∧ u ≠ w) ∧ (pathGraph 3 □ pathGraph k).Adj z u := by
  have hz' : z ∉ ((S : Set (Fin 3 × Fin k)) \ {w}) ∪ {v} := by simp [hzS, hzv]
  obtain ⟨u, (⟨huS, huw⟩ | rfl), hzu⟩ := (guards_iff _ _ _ _ |>.mp hg).2.2 z hz'
  · exact Or.inr ⟨u, ⟨huS, huw⟩, hzu⟩
  · exact Or.inl hzu

private lemma cover_row0 {k c : ℕ} (hc : c < k) {S : Finset (Fin 3 × Fin k)} {w v : Fin 3 × Fin k}
    (hg : Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)) w v)
    (h0 : (0, ⟨c, hc⟩) ∉ S) (hzv : (0, ⟨c, hc⟩) ≠ v) :
    (pathGraph 3 □ pathGraph k).Adj (0, ⟨c, hc⟩) v ∨
    ((1, ⟨c, hc⟩) ∈ S ∧ (1, ⟨c, hc⟩) ≠ w) ∨
    (∃ h : 0 < c, (0, ⟨c - 1, by omega⟩) ∈ S ∧ (0, ⟨c - 1, by omega⟩) ≠ w) ∨
    (∃ h : c + 1 < k, (0, ⟨c + 1, by omega⟩) ∈ S ∧ (0, ⟨c + 1, by omega⟩) ≠ w) :=
  (guards_cover hg h0 hzv).imp_right (ex_adj_row0 hc)

private lemma cover_row1 {k c : ℕ} (hc : c < k) {S : Finset (Fin 3 × Fin k)} {w v : Fin 3 × Fin k}
    (hg : Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)) w v)
    (h1 : (1, ⟨c, hc⟩) ∉ S) (hzv : (1, ⟨c, hc⟩) ≠ v) :
    (pathGraph 3 □ pathGraph k).Adj (1, ⟨c, hc⟩) v ∨
    ((0, ⟨c, hc⟩) ∈ S ∧ (0, ⟨c, hc⟩) ≠ w) ∨ ((2, ⟨c, hc⟩) ∈ S ∧ (2, ⟨c, hc⟩) ≠ w) ∨
    (∃ h : 0 < c, (1, ⟨c - 1, by omega⟩) ∈ S ∧ (1, ⟨c - 1, by omega⟩) ≠ w) ∨
    (∃ h : c + 1 < k, (1, ⟨c + 1, by omega⟩) ∈ S ∧ (1, ⟨c + 1, by omega⟩) ≠ w) :=
  (guards_cover hg h1 hzv).imp_right (ex_adj_row1 hc)

private lemma cover_row2 {k c : ℕ} (hc : c < k) {S : Finset (Fin 3 × Fin k)} {w v : Fin 3 × Fin k}
    (hg : Guards (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)) w v)
    (h2 : (2, ⟨c, hc⟩) ∉ S) (hzv : (2, ⟨c, hc⟩) ≠ v) :
    (pathGraph 3 □ pathGraph k).Adj (2, ⟨c, hc⟩) v ∨
    ((1, ⟨c, hc⟩) ∈ S ∧ (1, ⟨c, hc⟩) ≠ w) ∨
    (∃ h : 0 < c, (2, ⟨c - 1, by omega⟩) ∈ S ∧ (2, ⟨c - 1, by omega⟩) ≠ w) ∨
    (∃ h : c + 1 < k, (2, ⟨c + 1, by omega⟩) ∈ S ∧ (2, ⟨c + 1, by omega⟩) ≠ w) :=
  (guards_cover hg h2 hzv).imp_right (ex_adj_row2 hc)

private lemma colType_eq_one_cases {k : ℕ} {S : Finset (Fin 3 × Fin k)} {i : Fin k}
    (h : colType S i = 1) :
    colFinset S i = {0} ∨ colFinset S i = {1} ∨ colFinset S i = {2} := by
  rw [colType_def] at h; obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h; fin_cases r <;> simp [hr]

private lemma colFinset_eq_singleton_of_mem {k : ℕ} {S : Finset (Fin 3 × Fin k)} {i : Fin k}
    {r : Fin 3} (ht : colType S i = 1) (hm : (r, i) ∈ S) : colFinset S i = {r} := by
  rw [colType_def] at ht; obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ht
  exact (Finset.mem_singleton.mp (hx ▸ (mem_colFinset S i r).mpr hm)) ▸ hx

private lemma mem_iff_of_colFinset_singleton {k : ℕ} {S : Finset (Fin 3 × Fin k)} {i : Fin k}
    {r x : Fin 3} (h : colFinset S i = {r}) : (x, i) ∈ S ↔ x = r := by
  rw [← mem_colFinset, h, Finset.mem_singleton]

private lemma colType_eq_three_iff {k : ℕ} {S : Finset (Fin 3 × Fin k)} {i : Fin k} :
    colType S i = 3 ↔ ∀ r : Fin 3, (r, i) ∈ S := by
  rw [colType_def]
  refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
  · have heq := Finset.eq_univ_of_card (colFinset S i) (h.trans (Fintype.card_fin 3).symm)
    exact (mem_colFinset S i r).mp (heq ▸ Finset.mem_univ r)
  · rw [show colFinset S i = Finset.univ by ext r; simp [mem_colFinset, h],
      Finset.card_univ, Fintype.card_fin]

private lemma typeCount_eq_zero_iff {k t : ℕ} {S : Finset (Fin 3 × Fin k)} :
    typeCount S t = 0 ↔ ∀ i : Fin k, colType S i ≠ t := by
  rw [typeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

end GridHelpers

/-! ### 2. Forbidden Type-1 End Patterns, Empty-Column Existence, and Universal Lower Bound -/

section TypeOneAndLowerBound

private lemma not_first_three_colType_one_of_zero {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (hc0 : colFinset S ⟨0, by omega⟩ = {0})
    (ht1 : colType S ⟨1, by omega⟩ = 1) (ht2 : colType S ⟨2, by omega⟩ = 1) : False := by
  have hm0 : colMask S ⟨0, by omega⟩ = 1 := colMask_eq_iff_colFinset.mpr (by rw [hc0]; decide)
  have hm1 := colMask_mem_type1_iff.mpr ht1
  have hm2 := colMask_mem_type1_iff.mpr ht2
  by_cases hk4 : 4 ≤ k
  · have hpre := checkPrefixCols_of_isSecure (m := 4) hk4 hS
    rw [show (fun i : Fin 4 ↦ colMask S ⟨i.val, by omega⟩) =
      ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩, colMask S ⟨2, by omega⟩,
        colMask S ⟨3, by omega⟩] by ext i; fin_cases i <;> rfl, hm0] at hpre
    have hfalse : ∀ m₁ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₂ ∈ ({1, 2, 4} : Finset (Fin 8)),
        ∀ m₃ : Fin 8, checkPrefixCols ![1, m₁, m₂, m₃] = false := by decide
    exact Bool.noConfusion (hpre.symm.trans (hfalse _ hm1 _ hm2 _))
  · obtain rfl : k = 3 := by omega
    have hsec := checkColsSecure_of_isSecure hS
    rw [show colMask S = ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩,
      colMask S ⟨2, by omega⟩] by ext i; fin_cases i <;> rfl, hm0] at hsec
    have hfalse : ∀ m₁ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₂ ∈ ({1, 2, 4} : Finset (Fin 8)),
        checkColsSecure ![1, m₁, m₂] = false := by decide
    exact Bool.noConfusion (hsec.symm.trans (hfalse _ hm1 _ hm2))

private lemma colFinset_zero_eq_one_of_first_three_colType_one {k : ℕ} (hk : 3 ≤ k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (ht0 : colType S ⟨0, by omega⟩ = 1) (ht1 : colType S ⟨1, by omega⟩ = 1)
    (ht2 : colType S ⟨2, by omega⟩ = 1) : colFinset S ⟨0, by omega⟩ = {1} := by
  rcases colType_eq_one_cases ht0 with hc0 | hc0 | hc0
  · exact False.elim (not_first_three_colType_one_of_zero hk hS hc0 ht1 ht2)
  · exact hc0
  · let S' := S.map (gridRowFlip k).toEquiv.toEmbedding
    exact False.elim (not_first_three_colType_one_of_zero hk (isSecure_map_gridRowFlip hS)
      (S := S') (by rw [colFinset_map_gridRowFlip, hc0]; decide)
      (by rwa [colType_map_gridRowFlip]) (by rwa [colType_map_gridRowFlip]))

/-- In any secure dominating set of `pathGraph 3 □ pathGraph k` (`4 ≤ k`), the first four columns
cannot all have column type `1`. -/
theorem not_first_four_colType_one {k : ℕ} (hk : 4 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))) :
    ¬ (colType S ⟨0, by omega⟩ = 1 ∧ colType S ⟨1, by omega⟩ = 1 ∧
        colType S ⟨2, by omega⟩ = 1 ∧ colType S ⟨3, by omega⟩ = 1) := by
  rintro ⟨ht0, ht1, ht2, ht3⟩
  have hc0 := colFinset_zero_eq_one_of_first_three_colType_one (by omega) hS ht0 ht1 ht2
  have hm0 : colMask S ⟨0, by omega⟩ = 2 := colMask_eq_iff_colFinset.mpr (by rw [hc0]; decide)
  have hm1 := colMask_mem_type1_iff.mpr ht1
  have hm2 := colMask_mem_type1_iff.mpr ht2
  have hm3 := colMask_mem_type1_iff.mpr ht3
  by_cases hk5 : 5 ≤ k
  · have hpre := checkPrefixCols_of_isSecure (m := 5) hk5 hS
    rw [show (fun i : Fin 5 ↦ colMask S ⟨i.val, by omega⟩) =
      ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩, colMask S ⟨2, by omega⟩,
        colMask S ⟨3, by omega⟩, colMask S ⟨4, by omega⟩] by
      ext i; fin_cases i <;> rfl, hm0] at hpre
    have hfalse : ∀ m₁ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₂ ∈ ({1, 2, 4} : Finset (Fin 8)),
        ∀ m₃ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₄ : Fin 8,
        checkPrefixCols ![2, m₁, m₂, m₃, m₄] = false := by decide
    exact Bool.noConfusion (hpre.symm.trans (hfalse _ hm1 _ hm2 _ hm3 _))
  · obtain rfl : k = 4 := by omega
    have hsec := checkColsSecure_of_isSecure hS
    rw [show colMask S = ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩,
      colMask S ⟨2, by omega⟩, colMask S ⟨3, by omega⟩] by ext i; fin_cases i <;> rfl, hm0] at hsec
    have hfalse : ∀ m₁ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₂ ∈ ({1, 2, 4} : Finset (Fin 8)),
        ∀ m₃ ∈ ({1, 2, 4} : Finset (Fin 8)),
        checkColsSecure ![2, m₁, m₂, m₃] = false := by decide
    exact Bool.noConfusion (hsec.symm.trans (hfalse _ hm1 _ hm2 _ hm3))

/-- In any secure dominating set of `pathGraph 3 □ pathGraph k` (`4 ≤ k`), the last four columns
cannot all have column type `1`. -/
theorem not_last_four_colType_one {k : ℕ} (hk : 4 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))) :
    ¬ (colType S ⟨k - 4, by omega⟩ = 1 ∧ colType S ⟨k - 3, by omega⟩ = 1 ∧
        colType S ⟨k - 2, by omega⟩ = 1 ∧ colType S ⟨k - 1, by omega⟩ = 1) := by
  rintro ⟨h4, h3, h2, h1⟩
  let S' := S.map (gridColRev k).toEquiv.toEmbedding
  refine not_first_four_colType_one hk (isSecure_map_gridColRev hS) (S := S') ⟨?_, ?_, ?_, ?_⟩
  · rw [colType_map_gridColRev, show (⟨0, by omega⟩ : Fin k).rev = ⟨k - 1, by omega⟩ by
      ext; simp [Fin.val_rev]]; exact h1
  · rw [colType_map_gridColRev, show (⟨1, by omega⟩ : Fin k).rev = ⟨k - 2, by omega⟩ by
      ext; simp [Fin.val_rev]]; exact h2
  · rw [colType_map_gridColRev, show (⟨2, by omega⟩ : Fin k).rev = ⟨k - 3, by omega⟩ by
      ext; simp [Fin.val_rev]]; exact h3
  · rw [colType_map_gridColRev, show (⟨3, by omega⟩ : Fin k).rev = ⟨k - 4, by omega⟩ by
      ext; simp [Fin.val_rev]]; exact h4

private lemma not_forall_colType_one {k : ℕ} (hk : 2 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k))) :
    ¬ ∀ i : Fin k, colType S i = 1 := by
  intro hall
  by_cases hk4 : 4 ≤ k
  · exact not_first_four_colType_one hk4 hS ⟨hall _, hall _, hall _, hall _⟩
  · have hsec := checkColsSecure_of_isSecure hS
    rcases (show k = 2 ∨ k = 3 by omega) with rfl | rfl
    · rw [show colMask S = ![colMask S 0, colMask S 1] by ext i; fin_cases i <;> rfl] at hsec
      have hfalse : ∀ m₀ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₁ ∈ ({1, 2, 4} : Finset (Fin 8)),
          checkColsSecure ![m₀, m₁] = false := by decide
      exact Bool.noConfusion (hsec.symm.trans (hfalse _ (colMask_mem_type1_iff.mpr (hall 0))
        _ (colMask_mem_type1_iff.mpr (hall 1))))
    · rw [show colMask S = ![colMask S 0, colMask S 1, colMask S 2] by
        ext i; fin_cases i <;> rfl] at hsec
      have hfalse : ∀ m₀ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₁ ∈ ({1, 2, 4} : Finset (Fin 8)),
          ∀ m₂ ∈ ({1, 2, 4} : Finset (Fin 8)), checkColsSecure ![m₀, m₁, m₂] = false := by decide
      exact Bool.noConfusion (hsec.symm.trans (hfalse _ (colMask_mem_type1_iff.mpr (hall 0))
        _ (colMask_mem_type1_iff.mpr (hall 1)) _ (colMask_mem_type1_iff.mpr (hall 2))))

private lemma exists_unique_colType_two_of_typeCount_zero_eq_zero {k : ℕ}
    {S : Finset (Fin 3 × Fin k)} (hcard : S.card = k + 1) (hm0 : typeCount S 0 = 0) :
    ∃ j : Fin k, colType S j = 2 ∧ ∀ i : Fin k, i ≠ j → colType S i = 1 := by
  have hbal := balance_fin3 S
  have hm3 : typeCount S 3 = 0 := by omega
  have hm2 : typeCount S 2 = 1 := by omega
  have hno0 := typeCount_eq_zero_iff.mp hm0
  have hno3 := typeCount_eq_zero_iff.mp hm3
  rw [typeCount_def] at hm2
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hm2
  have hjmem : j ∈ Finset.univ.filter (fun i : Fin k ↦ colType S i = 2) := by
    rw [hj]; exact Finset.mem_singleton_self j
  refine ⟨j, (Finset.mem_filter.mp hjmem).2, fun i hij ↦ ?_⟩
  have hle : colType S i ≤ 3 := by simpa using colType_le_card S i
  have hne2 : colType S i ≠ 2 := fun h2 ↦
    hij (Finset.mem_singleton.mp (hj ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩))
  have := hno0 i; have := hno3 i; omega

/-- For `8 ≤ k`, every secure dominating set `S` of `pathGraph 3 □ pathGraph k` of cardinality
`k + 1` contains at least one empty column (`0 < typeCount S 0`). -/
theorem typeCount_zero_pos_of_card_eq_succ {k : ℕ} (hk : 8 ≤ k) {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) : 0 < typeCount S 0 := by
  by_contra hle
  obtain ⟨j, _, hall⟩ := exists_unique_colType_two_of_typeCount_zero_eq_zero hcard (by omega)
  by_cases hj : 4 ≤ j.val
  · exact not_first_four_colType_one (by omega) hS
      ⟨hall _ (by simp [Fin.ext_iff]; omega), hall _ (by simp [Fin.ext_iff]; omega),
       hall _ (by simp [Fin.ext_iff]; omega), hall _ (by simp [Fin.ext_iff]; omega)⟩
  · exact not_last_four_colType_one (by omega) hS
      ⟨hall _ (by simp [Fin.ext_iff]; omega), hall _ (by simp [Fin.ext_iff]; omega),
       hall _ (by simp [Fin.ext_iff]; omega), hall _ (by simp [Fin.ext_iff]; omega)⟩

/-- Counterexample witness at `k = 2` showing that `0 < typeCount S 0` fails without the `8 ≤ k`
hypothesis: `pathGraph 3 □ pathGraph 2` admits a secure dominating set of size `3` with no empty
column. -/
theorem exists_card_eq_succ_typeCount_zero_eq_zero_fin2 :
    ∃ S : Finset (Fin 3 × Fin 2),
      IsSecureDominatingSet (pathGraph 3 □ pathGraph 2) (S : Set (Fin 3 × Fin 2)) ∧
      S.card = 2 + 1 ∧ typeCount S 0 = 0 := by
  refine ⟨finsetOfCols ![2, 5], isSecureDominatingSet_finsetOfCols rfl, ?_, ?_⟩
  · rw [card_finsetOfCols]; rfl
  · rw [typeCount_eq_zero_iff]; intro i; rw [colType_finsetOfCols]; fin_cases i <;> decide

/-- Sharp counterexample witness at `k = 7` showing that `8 ≤ k` in
`typeCount_zero_pos_of_card_eq_succ` is tight: `pathGraph 3 □ pathGraph 7` admits a secure
dominating set of size `8` with no empty column. -/
theorem exists_card_eq_succ_typeCount_zero_eq_zero_fin7 :
    ∃ S : Finset (Fin 3 × Fin 7),
      IsSecureDominatingSet (pathGraph 3 □ pathGraph 7) (S : Set (Fin 3 × Fin 7)) ∧
      S.card = 7 + 1 ∧ typeCount S 0 = 0 := by
  refine ⟨finsetOfCols ![2, 1, 4, 3, 4, 1, 2], isSecureDominatingSet_finsetOfCols rfl, ?_, ?_⟩
  · rw [card_finsetOfCols]; rfl
  · rw [typeCount_eq_zero_iff]; intro i; rw [colType_finsetOfCols]; fin_cases i <;> decide

private lemma colType_one_eq_three_of_colType_zero_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (h0 : colType S ⟨0, by omega⟩ = 0) : colType S ⟨1, by omega⟩ = 3 := by
  rw [colType_eq_three_iff]
  have hemp := (colType_eq_zero_iff S ⟨0, by omega⟩).mp h0
  intro r; fin_cases r
  · rcases dom_row0 (c := 0) (by omega) hS (hemp 0) with h | ⟨h, _⟩ | ⟨_, h⟩ <;>
      [exact absurd h (hemp 1); omega; exact h]
  · rcases dom_row1 (c := 0) (by omega) hS (hemp 1) with h | h | ⟨h, _⟩ | ⟨_, h⟩ <;>
      [exact absurd h (hemp 0); exact absurd h (hemp 2); omega; exact h]
  · rcases dom_row2 (c := 0) (by omega) hS (hemp 2) with h | ⟨h, _⟩ | ⟨_, h⟩ <;>
      [exact absurd h (hemp 1); omega; exact h]

private lemma colType_sub_two_eq_three_of_last_eq_zero {k : ℕ} (hk : 2 ≤ k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (hlast : colType S ⟨k - 1, by omega⟩ = 0) : colType S ⟨k - 2, by omega⟩ = 3 := by
  let S' := S.map (gridColRev k).toEquiv.toEmbedding
  have h0' : colType S' ⟨0, by omega⟩ = 0 := by
    rw [colType_map_gridColRev, show (⟨0, by omega⟩ : Fin k).rev = ⟨k - 1, by omega⟩ by
      ext; simp [Fin.val_rev]]; exact hlast
  have h1' := colType_one_eq_three_of_colType_zero_eq_zero hk (isSecure_map_gridColRev hS) h0'
  rwa [colType_map_gridColRev, show (⟨1, by omega⟩ : Fin k).rev = ⟨k - 2, by omega⟩ by
    ext; simp [Fin.val_rev]] at h1'

private lemma le_typeCount_of_mem {k t : ℕ} {S : Finset (Fin 3 × Fin k)} {i : Fin k}
    (hi : colType S i = t) : 1 ≤ typeCount S t :=
  typeCount_def S t ▸ Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩

private lemma two_le_typeCount_of_ne {k t : ℕ} {S : Finset (Fin 3 × Fin k)} {i j : Fin k}
    (hij : i ≠ j) (hi : colType S i = t) (hj : colType S j = t) : 2 ≤ typeCount S t := by
  rw [typeCount_def]
  refine (Finset.card_pair hij).symm.trans_le (Finset.card_le_card fun x hx ↦ ?_)
  rcases Finset.mem_insert.mp hx with rfl | hx <;>
    [simp [hi]; simp [Finset.mem_singleton.mp hx, hj]]

/-- Universal lower bound $n + 1 \le \gamma_s(P_3 \mathbin{\square} P_n)$ for all `1 ≤ n`. -/
theorem succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    n + 1 ≤ secureDominationNumber (pathGraph 3 □ pathGraph n) := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq (pathGraph 3 □ pathGraph m)
    rw [← hcard]; by_contra hlt; have hle : S.card ≤ m := by omega
    by_cases hm1 : m = 1
    · subst hm1
      have hcs : S.card = colType S 0 := by rw [← sum_colType_eq_card, Fin.sum_univ_one]
      have hsec := checkColsSecure_of_isSecure hS
      rw [show colMask S = ![colMask S 0] by ext i; fin_cases i; rfl] at hsec
      have hle1 : maskCard (colMask S 0) ≤ 1 := by rw [← colType_eq_maskCard_colMask]; omega
      have hfalse : ∀ m₀ : Fin 8, maskCard m₀ ≤ 1 → checkColsSecure ![m₀] = false := by decide
      exact Bool.noConfusion (hsec.symm.trans (hfalse _ hle1))
    · have hm2 : 2 ≤ m := by omega
      by_cases hint : ∃ c : Fin m, 1 ≤ c.val ∧ c.val ≤ m - 2 ∧ colType S c = 0
      · obtain ⟨c, hc1, hc2, hc0⟩ := hint
        have := path_split_empty_col c.isLt hS hc0
        have := ih c.val (by omega) (by omega)
        have := ih (m - 1 - c.val) (by omega) (by omega)
        omega
      · push Not at hint
        have hsub : Finset.univ.filter (fun i : Fin m ↦ colType S i = 0) ⊆
            ({⟨0, by omega⟩, ⟨m - 1, by omega⟩} : Finset (Fin m)) := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          by_contra hne; push Not at hne
          exact hint i (by omega) (by have := i.isLt; omega) (Finset.mem_filter.mp hi).2
        have hm0_le : typeCount S 0 ≤ 2 := by
          rw [typeCount_def]; exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hbal := balance_fin3 S
        rcases (show typeCount S 0 = 0 ∨ typeCount S 0 = 1 ∨ typeCount S 0 = 2 by omega) with
          hz0 | hz1 | hz2
        · have hm3 : typeCount S 3 = 0 := by omega
          have hm2' : typeCount S 2 = 0 := by omega
          refine not_forall_colType_one hm2 hS fun i ↦ ?_
          have := colType_le_card S i; have := typeCount_eq_zero_iff.mp hz0 i
          have := typeCount_eq_zero_iff.mp hm2' i; have := typeCount_eq_zero_iff.mp hm3 i
          simp only [Fintype.card_fin] at *; omega
        · have hz1' := hz1; rw [typeCount_def] at hz1'
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hz1'
          have hi_mem : i ∈ Finset.univ.filter (fun x : Fin m ↦ colType S x = 0) := by
            rw [hi]; exact Finset.mem_singleton_self i
          have hi0 := (Finset.mem_filter.mp hi_mem).2
          have hm3_pos : 1 ≤ typeCount S 3 := by
            rcases Finset.mem_insert.mp (hsub hi_mem) with rfl | hi_last
            · exact le_typeCount_of_mem (colType_one_eq_three_of_colType_zero_eq_zero hm2 hS hi0)
            · rw [Finset.mem_singleton] at hi_last; subst hi_last
              exact le_typeCount_of_mem (colType_sub_two_eq_three_of_last_eq_zero hm2 hS hi0)
          omega
        · have heq := Finset.eq_of_subset_of_card_le hsub
            (by rw [← typeCount_def, hz2]; exact Finset.card_insert_le _ _)
          have hmem0 : (⟨0, by omega⟩ : Fin m) ∈
              Finset.univ.filter (fun i : Fin m ↦ colType S i = 0) := by
            rw [heq]; exact Finset.mem_insert_self _ _
          have hmem_last : (⟨m - 1, by omega⟩ : Fin m) ∈
              Finset.univ.filter (fun i : Fin m ↦ colType S i = 0) := by
            rw [heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hc_first : colType S ⟨0, by omega⟩ = 0 := (Finset.mem_filter.mp hmem0).2
          have hc_last : colType S ⟨m - 1, by omega⟩ = 0 := (Finset.mem_filter.mp hmem_last).2
          by_cases hm4 : 4 ≤ m
          · have hm3_ge : 2 ≤ typeCount S 3 := two_le_typeCount_of_ne
              (i := ⟨1, by omega⟩) (j := ⟨m - 2, by omega⟩) (by simp [Fin.ext_iff]; omega)
              (colType_one_eq_three_of_colType_zero_eq_zero hm2 hS hc_first)
              (colType_sub_two_eq_three_of_last_eq_zero hm2 hS hc_last)
            omega
          · have hsec := checkColsSecure_of_isSecure hS
            rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl
            · rw [show colMask S = ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩] by
                ext i; fin_cases i <;> rfl, colMask_eq_zero_iff.mpr hc_first,
                colMask_eq_zero_iff.mpr hc_last] at hsec
              exact Bool.noConfusion hsec
            · rw [show colMask S = ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩,
                colMask S ⟨2, by omega⟩] by ext i; fin_cases i <;> rfl,
                colMask_eq_zero_iff.mpr hc_first, colMask_eq_zero_iff.mpr hc_last] at hsec
              have hfalse : ∀ m₁ : Fin 8, checkColsSecure ![0, m₁, 0] = false := by decide
              exact Bool.noConfusion (hsec.symm.trans (hfalse _))

end TypeOneAndLowerBound

/-! ### 3. Explicit Upper Bounds of Size `n + 1` for `n ∈ {2, 3, 4, 5, 6, 7, 9}` -/

section SmallUpperBounds

lemma le_of_cols {n k : ℕ} {cols : Fin n → Fin 8} (hsec : checkColsSecure cols = true)
    (hcard : (∑ c : Fin n, maskCard (cols c)) = k) :
    secureDominationNumber (pathGraph 3 □ pathGraph n) ≤ k :=
  (secureDominationNumber_le_of_isSecureDominatingSet
    (isSecureDominatingSet_finsetOfCols hsec)).trans_eq ((card_finsetOfCols cols).trans hcard)

/-- Explicit upper bound $\gamma_s(P_3 \mathbin{\square} P_n) \le n + 1$ for
`n ∈ {2, 3, 4, 5, 6, 7, 9}`. -/
theorem secureDominationNumber_p3_le_succ_of_small {n : ℕ} (hn2 : 2 ≤ n)
    (hsmall : n ≤ 7 ∨ n = 9) :
    secureDominationNumber (pathGraph 3 □ pathGraph n) ≤ n + 1 := by
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_of_cols (cols := ![2, 5]) rfl rfl
  · exact le_of_cols (cols := ![2, 5, 2]) rfl rfl
  · exact le_of_cols (cols := ![5, 0, 3, 4]) rfl rfl
  · exact le_of_cols (cols := ![2, 5, 0, 2, 5]) rfl rfl
  · exact le_of_cols (cols := ![2, 5, 0, 2, 5, 2]) rfl rfl
  · exact le_of_cols (cols := ![2, 1, 4, 3, 4, 1, 2]) rfl rfl
  · exact le_of_cols (cols := ![2, 5, 0, 2, 5, 2, 0, 5, 2]) rfl rfl

end SmallUpperBounds

/-! ### 4. Empty-Column Splitting, Boundary Exclusions, and Exact Formula -/

section EmptyColSplitting

/-- Restriction of `S ⊆ Fin 3 × Fin k` to the first `a` columns (`0 .. a - 1`). -/
def leftSlice {k : ℕ} (S : Finset (Fin 3 × Fin k)) (a : ℕ) (ha : a ≤ k) :
    Finset (Fin 3 × Fin a) :=
  Finset.univ.filter fun x ↦ (x.1, ⟨x.2.val, by omega⟩) ∈ S

/-- Restriction of `S ⊆ Fin 3 × Fin k` to the last `k - 1 - a` columns (`a + 1 .. k - 1`). -/
def rightSlice {k : ℕ} (S : Finset (Fin 3 × Fin k)) (a : ℕ) (ha : a + 1 ≤ k) :
    Finset (Fin 3 × Fin (k - 1 - a)) :=
  Finset.univ.filter fun x ↦ (x.1, ⟨a + 1 + x.2.val, by omega⟩) ∈ S

lemma mem_leftSlice {k a : ℕ} (ha : a ≤ k) (S : Finset (Fin 3 × Fin k))
    (r : Fin 3) (i : Fin a) :
    (r, i) ∈ leftSlice S a ha ↔ (r, ⟨i.val, by omega⟩) ∈ S := by simp [leftSlice]

lemma mem_rightSlice {k a : ℕ} (ha : a + 1 ≤ k) (S : Finset (Fin 3 × Fin k))
    (r : Fin 3) (j : Fin (k - 1 - a)) :
    (r, j) ∈ rightSlice S a ha ↔ (r, ⟨a + 1 + j.val, by omega⟩) ∈ S := by simp [rightSlice]

lemma colFinset_leftSlice {k a : ℕ} (ha : a ≤ k) (S : Finset (Fin 3 × Fin k)) (i : Fin a) :
    colFinset (leftSlice S a ha) i = colFinset S ⟨i.val, by omega⟩ := by
  ext r; simp [mem_colFinset, leftSlice]

lemma colType_leftSlice {k a : ℕ} (ha : a ≤ k) (S : Finset (Fin 3 × Fin k)) (i : Fin a) :
    colType (leftSlice S a ha) i = colType S ⟨i.val, by omega⟩ := by
  rw [colType_def, colType_def, colFinset_leftSlice]

lemma colFinset_rightSlice {k a : ℕ} (ha : a + 1 ≤ k) (S : Finset (Fin 3 × Fin k))
    (j : Fin (k - 1 - a)) :
    colFinset (rightSlice S a ha) j = colFinset S ⟨a + 1 + j.val, by omega⟩ := by
  ext r; simp [mem_colFinset, rightSlice]

lemma colType_rightSlice {k a : ℕ} (ha : a + 1 ≤ k) (S : Finset (Fin 3 × Fin k))
    (j : Fin (k - 1 - a)) :
    colType (rightSlice S a ha) j = colType S ⟨a + 1 + j.val, by omega⟩ := by
  rw [colType_def, colType_def, colFinset_rightSlice]

private lemma rightSlice_eq_rev_leftSlice {k a : ℕ} (ha : a + 1 ≤ k)
    (S : Finset (Fin 3 × Fin k)) :
    rightSlice S a ha =
      (leftSlice (S.map (gridColRev k).toEquiv.toEmbedding) (k - 1 - a) (by omega)).map
        (gridColRev (k - 1 - a)).toEquiv.toEmbedding := by
  ext ⟨r, j⟩; have := j.isLt
  rw [mem_rightSlice, mem_map_gridColRev, mem_leftSlice, mem_map_gridColRev]
  suffices (⟨a + 1 + j.val, by omega⟩ : Fin k) = (⟨j.rev.val, by omega⟩ : Fin k).rev by rw [this]
  ext; simp only [Fin.val_rev]; omega

lemma isSecureDominatingSet_leftSlice {k a : ℕ} (ha : a < k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (ha0 : colType S ⟨a, ha⟩ = 0) :
    IsSecureDominatingSet (pathGraph 3 □ pathGraph a)
      ((leftSlice S a ha.le : Finset _) : Set (Fin 3 × Fin a)) := by
  have hemp := (colType_eq_zero_iff S ⟨a, ha⟩).mp ha0
  rw [isSecureDominatingSet_iff_forall_notMem] at hS ⊢
  rintro ⟨rv, cv⟩ hv; simp only [Finset.mem_coe, mem_leftSlice] at hv
  obtain ⟨⟨rw_, cw⟩, hwS, hadj, hdom⟩ := hS (rv, ⟨cv.val, by omega⟩) hv
  have := cv.isLt; have := cw.isLt
  have hcw_le : cw.val ≤ cv.val + 1 := by rw [grid_adj_iff] at hadj; dsimp at hadj; omega
  have hcw_ne : cw.val ≠ a := fun h ↦ hemp rw_ ((Fin.ext h : cw = ⟨a, ha⟩) ▸ hwS)
  let w' : Fin 3 × Fin a := (rw_, ⟨cw.val, by omega⟩)
  refine ⟨w', (mem_leftSlice ha.le S rw_ _).mpr hwS,
    by rw [grid_adj_iff] at hadj ⊢; simpa using hadj, fun ⟨rz, cz⟩ hz ↦ ?_⟩
  have := cz.isLt
  have hz' : (rz, ⟨cz.val, by omega⟩) ∉
      ((S : Set (Fin 3 × Fin k)) \ {(rw_, cw)}) ∪ {(rv, ⟨cv.val, by omega⟩)} := by
    rintro (⟨hzS, hzne⟩ | hzeq)
    · exact hz (Or.inl ⟨(mem_leftSlice ha.le S rz cz).mpr hzS, fun hw ↦ by
        rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp hw) with ⟨rfl, hcz⟩
        rw [Fin.ext_iff] at hcz; exact hzne (Prod.ext rfl (Fin.ext hcz))⟩)
    · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp hzeq) with ⟨rfl, hcz⟩
      rw [Fin.ext_iff] at hcz; exact hz (Or.inr (Prod.ext rfl (Fin.ext hcz)))
  obtain ⟨⟨ru, cu⟩, hu_mem, hzu⟩ := hdom (rz, ⟨cz.val, by omega⟩) hz'
  have := cu.isLt
  have hcu_le : cu.val ≤ cz.val + 1 := by rw [grid_adj_iff] at hzu; dsimp at hzu; omega
  rcases hu_mem with ⟨huS, hune⟩ | hueq
  · have hcu_ne : cu.val ≠ a := fun h ↦ hemp ru ((Fin.ext h : cu = ⟨a, ha⟩) ▸ huS)
    refine ⟨(ru, ⟨cu.val, by omega⟩), Or.inl ⟨(mem_leftSlice ha.le S ru _).mpr huS, fun hw ↦ by
      rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp hw) with ⟨rfl, hcu⟩
      rw [Fin.ext_iff] at hcu; exact hune (Prod.ext rfl (Fin.ext hcu))⟩,
      by rw [grid_adj_iff] at hzu ⊢; simpa using hzu⟩
  · rcases Prod.mk.injEq .. |>.mp (Set.mem_singleton_iff.mp hueq) with ⟨rfl, hcu⟩
    rw [Fin.ext_iff] at hcu
    refine ⟨(ru, cv), Or.inr rfl, ?_⟩
    rw [grid_adj_iff] at hzu ⊢; dsimp at hcu hzu ⊢; omega

lemma isSecureDominatingSet_rightSlice {k a : ℕ} (ha : a < k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (ha0 : colType S ⟨a, ha⟩ = 0) :
    IsSecureDominatingSet (pathGraph 3 □ pathGraph (k - 1 - a))
      ((rightSlice S a (by omega) : Finset _) : Set (Fin 3 × Fin (k - 1 - a))) := by
  rw [rightSlice_eq_rev_leftSlice]
  refine isSecure_map_gridColRev (isSecureDominatingSet_leftSlice (by omega)
    (isSecure_map_gridColRev hS) ?_)
  rw [colType_map_gridColRev, show (⟨k - 1 - a, by omega⟩ : Fin k).rev = ⟨a, ha⟩ by
    ext; simp only [Fin.val_rev]; omega]; exact ha0

lemma card_leftSlice_add_card_rightSlice {k a : ℕ} (ha : a < k)
    {S : Finset (Fin 3 × Fin k)} (ha0 : colType S ⟨a, ha⟩ = 0) :
    (leftSlice S a ha.le).card + (rightSlice S a (by omega)).card = S.card := by
  let f : ℕ → ℕ := fun i ↦ if hi : i < k then colType S ⟨i, hi⟩ else 0
  have hL : (leftSlice S a ha.le).card = ∑ i ∈ Finset.range a, f i := by
    rw [← sum_colType_eq_card, Finset.sum_congr rfl fun i _ ↦ colType_leftSlice ha.le S i,
      ← Fin.sum_univ_eq_sum_range f a]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [f, show i.val < k by omega]
  have hR : (rightSlice S a (by omega)).card = ∑ j ∈ Finset.range (k - 1 - a), f (a + 1 + j) := by
    rw [← sum_colType_eq_card, Finset.sum_congr rfl fun j _ ↦ colType_rightSlice (by omega) S j,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ f (a + 1 + j)) (k - 1 - a)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [f, show a + 1 + j.val < k by omega]
  have hAll : S.card = ∑ i ∈ Finset.range (a + 1 + (k - 1 - a)), f i := by
    rw [show a + 1 + (k - 1 - a) = k by omega, ← sum_colType_eq_card,
      ← Fin.sum_univ_eq_sum_range f k]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [f, i.isLt]
  rw [hL, hR, hAll, Finset.sum_range_add f (a + 1) (k - 1 - a), Finset.sum_range_succ f a]
  have hfa : f a = 0 := by simp [f, ha, ha0]
  omega

lemma card_slices_of_card_eq_succ {k a : ℕ} (ha1 : 1 ≤ a) (hak : a + 1 < k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) (ha0 : colType S ⟨a, by omega⟩ = 0) :
    (leftSlice S a (by omega)).card = a + 1 ∧
      (rightSlice S a (by omega)).card = (k - 1 - a) + 1 := by
  have := card_leftSlice_add_card_rightSlice (by omega) ha0
  have := (succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph ha1).trans
    (secureDominationNumber_le_of_isSecureDominatingSet
      (isSecureDominatingSet_leftSlice (by omega) hS ha0))
  have := (succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph (by omega)).trans
    (secureDominationNumber_le_of_isSecureDominatingSet
      (isSecureDominatingSet_rightSlice (by omega) hS ha0))
  omega

lemma mem_adj_of_colType_eq_zero {k a : ℕ} (ha1 : 1 ≤ a) (hak : a + 1 < k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (ha0 : colType S ⟨a, by omega⟩ = 0) (r : Fin 3) :
    (r, ⟨a - 1, by omega⟩) ∈ S ∨ (r, ⟨a + 1, by omega⟩) ∈ S := by
  have hemp := (colType_eq_zero_iff S ⟨a, by omega⟩).mp ha0
  fin_cases r
  · rcases dom_row0 (c := a) (by omega) hS (hemp 0) with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      [exact absurd h (hemp 1); exact Or.inl h; exact Or.inr h]
  · rcases dom_row1 (c := a) (by omega) hS (hemp 1) with h | h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      [exact absurd h (hemp 0); exact absurd h (hemp 2); exact Or.inl h; exact Or.inr h]
  · rcases dom_row2 (c := a) (by omega) hS (hemp 2) with h | ⟨_, h⟩ | ⟨_, h⟩ <;>
      [exact absurd h (hemp 1); exact Or.inl h; exact Or.inr h]

/-! ### 4b. Boundary Exclusion Lemmas -/

lemma eq_two_of_colType_zero_eq_three {m : ℕ} (hm : 1 ≤ m) {S : Finset (Fin 3 × Fin m)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph m) (S : Set (Fin 3 × Fin m)))
    (hcard : S.card = m + 1) (h0 : colType S ⟨0, by omega⟩ = 3) :
    ∃ hm2 : m = 2, colType S ⟨1, by omega⟩ = 0 := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    have hn2 : 2 ≤ n := by
      by_contra hlt; obtain rfl : n = 1 := by omega
      have : S.card = colType S ⟨0, by omega⟩ := by
        rw [← sum_colType_eq_card, Fin.sum_univ_one]; rfl
      omega
    by_cases hint : ∃ c : Fin n, 1 ≤ c.val ∧ c.val ≤ n - 2 ∧ colType S c = 0
    · obtain ⟨c, hc1, hc2, hc0⟩ := hint
      have hLcard := (card_slices_of_card_eq_succ hc1 (by omega) hS hcard hc0).1
      have hLsec := isSecureDominatingSet_leftSlice c.isLt hS hc0
      have hc1_0 : colType S ⟨1, by omega⟩ = 0 := by
        by_cases hc_one : c.val = 1
        · exact (Fin.ext hc_one : c = ⟨1, by omega⟩) ▸ hc0
        · obtain ⟨_, h⟩ := ih c.val c.isLt (by omega) hLsec hLcard
            (by rw [colType_leftSlice]; exact h0)
          rwa [colType_leftSlice] at h
      have := (card_slices_of_card_eq_succ (a := 1) le_rfl (by omega) hS hcard hc1_0).1
      have : (leftSlice S 1 (by omega)).card = colType S ⟨0, by omega⟩ := by
        rw [← sum_colType_eq_card, Fin.sum_univ_one, colType_leftSlice]; rfl
      omega
    · push Not at hint
      have hsub : Finset.univ.filter (fun i : Fin n ↦ colType S i = 0) ⊆
          ({⟨n - 1, by omega⟩} : Finset (Fin n)) := by
        intro i hi; have hi0 := (Finset.mem_filter.mp hi).2
        simp only [Finset.mem_singleton, Fin.ext_iff]; by_contra hne
        have : i.val ≠ 0 := fun h ↦ by
          have : i = ⟨0, by omega⟩ := Fin.ext h; rw [this] at hi0; omega
        exact hint i (by omega) (by have := i.isLt; omega) hi0
      have hm0_le : typeCount S 0 ≤ 1 := by
        rw [typeCount_def]; exact (Finset.card_le_card hsub).trans (by simp)
      have := le_typeCount_of_mem h0; have := balance_fin3 S
      have hm0_eq : typeCount S 0 = 1 := by omega
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [← typeCount_def, hm0_eq]; simp)
      have hmem_last : (⟨n - 1, by omega⟩ : Fin n) ∈
          Finset.univ.filter (fun i : Fin n ↦ colType S i = 0) := by
        rw [heq]; exact Finset.mem_singleton_self _
      have hlast0 : colType S ⟨n - 1, by omega⟩ = 0 := (Finset.mem_filter.mp hmem_last).2
      by_cases hn3 : 3 ≤ n
      · have := two_le_typeCount_of_ne (i := ⟨0, by omega⟩) (j := ⟨n - 2, by omega⟩)
          (by simp [Fin.ext_iff]; omega) h0 (colType_sub_two_eq_three_of_last_eq_zero hn2 hS hlast0)
        omega
      · obtain rfl : n = 2 := by omega
        exact ⟨rfl, hlast0⟩

lemma colType_adj_empty_le_two {k a : ℕ} (ha1 : 1 ≤ a) (hak : a + 1 < k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) (ha0 : colType S ⟨a, by omega⟩ = 0) :
    colType S ⟨a - 1, by omega⟩ ≤ 2 ∧ colType S ⟨a + 1, by omega⟩ ≤ 2 := by
  have hright : ∀ {k' a' : ℕ} (ha1' : 1 ≤ a') (hak' : a' + 1 < k')
      {T : Finset (Fin 3 × Fin k')}
      (hT : IsSecureDominatingSet (pathGraph 3 □ pathGraph k') (T : Set _))
      (hcT : T.card = k' + 1) (ha0' : colType T ⟨a', by omega⟩ = 0),
      colType T ⟨a' + 1, by omega⟩ ≤ 2 := by
    intro k' a' ha1' hak' T hT hcT ha0'
    have hle3 : colType T ⟨a' + 1, by omega⟩ ≤ 3 := by simpa using colType_le_card T _
    by_contra hgt; have ht3 : colType T ⟨a' + 1, by omega⟩ = 3 := by omega
    have hR := card_slices_of_card_eq_succ ha1' hak' hT hcT ha0'
    obtain ⟨hb2, hlast0⟩ := eq_two_of_colType_zero_eq_three (by omega)
      (isSecureDominatingSet_rightSlice (by omega) hT ha0') hR.2
      (by rw [colType_rightSlice]; convert ht3 using 2)
    rw [colType_rightSlice] at hlast0
    obtain rfl : k' = a' + 3 := by omega
    have hpred3 : colType T ⟨a' - 1, by omega⟩ = 3 := by
      let Trev := T.map (gridColRev (a' + 3)).toEquiv.toEmbedding
      have hpre := checkPrefixCols_of_isSecure (m := 4) (by omega) (isSecure_map_gridColRev hT)
      rw [show (fun i : Fin 4 ↦ colMask Trev ⟨i.val, by omega⟩) =
        ![colMask Trev ⟨0, by omega⟩, colMask Trev ⟨1, by omega⟩,
          colMask Trev ⟨2, by omega⟩, colMask Trev ⟨3, by omega⟩] by
        ext i; fin_cases i <;> rfl] at hpre
      have hr0 : colMask Trev ⟨0, by omega⟩ = 0 := by
        rw [colMask_map_gridColRev]; convert colMask_eq_zero_iff.mpr hlast0 using 2; ext; simp
      have hr1 : colMask Trev ⟨1, by omega⟩ = 7 := by
        rw [colMask_map_gridColRev]; convert colMask_eq_seven_iff.mpr ht3 using 2
        ext; simp [Fin.val_rev]
      have hr2 : colMask Trev ⟨2, by omega⟩ = 0 := by
        rw [colMask_map_gridColRev]; convert colMask_eq_zero_iff.mpr ha0' using 2
        ext; simp [Fin.val_rev]
      rw [hr0, hr1, hr2] at hpre
      have hfalse : ∀ m₃ : Fin 8, m₃ ≠ 7 → checkPrefixCols ![0, 7, 0, m₃] = false := by decide
      have hm3_eq7 : colMask Trev ⟨3, by omega⟩ = 7 := by
        by_contra hne7; exact Bool.noConfusion (hpre.symm.trans (hfalse _ hne7))
      rw [colMask_map_gridColRev] at hm3_eq7
      have : (⟨3, by omega⟩ : Fin (a' + 3)).rev = ⟨a' - 1, by omega⟩ := by
        ext; simp only [Fin.val_rev]; omega
      exact colMask_eq_seven_iff.mp (this ▸ hm3_eq7)
    obtain ⟨rfl, h0_empty⟩ := eq_two_of_colType_zero_eq_three ha1'
      (isSecure_map_gridColRev (isSecureDominatingSet_leftSlice (by omega) hT ha0'))
      (by rw [Finset.card_map]; exact hR.1)
      (by rw [colType_map_gridColRev, colType_leftSlice]; simpa [Fin.ext_iff, Fin.val_rev]
        using hpred3)
    rw [colType_map_gridColRev, colType_leftSlice] at h0_empty
    have h0_eq : colType T ⟨0, by omega⟩ = 0 := by simpa [Fin.ext_iff, Fin.val_rev] using h0_empty
    have hsec := checkColsSecure_of_isSecure hT
    rw [show colMask T = ![colMask T ⟨0, by omega⟩, colMask T ⟨1, by omega⟩,
      colMask T ⟨2, by omega⟩, colMask T ⟨3, by omega⟩, colMask T ⟨4, by omega⟩] by
      ext i; fin_cases i <;> rfl] at hsec
    have hl4 : colType T ⟨4, by omega⟩ = 0 := hlast0
    rw [colMask_eq_zero_iff.mpr h0_eq, colMask_eq_seven_iff.mpr hpred3,
      colMask_eq_zero_iff.mpr ha0', colMask_eq_seven_iff.mpr ht3,
      colMask_eq_zero_iff.mpr hl4] at hsec
    exact Bool.noConfusion hsec
  refine ⟨?_, hright ha1 hak hS hcard ha0⟩
  let S' := S.map (gridColRev k).toEquiv.toEmbedding
  have h := hright (a' := k - 1 - a) (by omega) (by omega) (isSecure_map_gridColRev hS)
    (by rw [Finset.card_map]; exact hcard)
    (by rw [colType_map_gridColRev, show (⟨k - 1 - a, by omega⟩ : Fin k).rev = ⟨a, by omega⟩ by
      ext; simp only [Fin.val_rev]; omega]; exact ha0)
  rwa [colType_map_gridColRev, show (⟨k - 1 - a + 1, by omega⟩ : Fin k).rev = ⟨a - 1, by omega⟩ by
    ext; simp only [Fin.val_rev]; omega] at h

/-- For `4 ≤ k`, the first column of a size-`(k + 1)` secure dominating set of
`pathGraph 3 □ pathGraph k` cannot be empty. -/
theorem not_colType_zero_eq_zero_of_four_le {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) : colType S ⟨0, by omega⟩ ≠ 0 := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    intro h0
    have ht1 := colType_one_eq_three_of_colType_zero_eq_zero (by omega) hS h0
    by_cases hint : ∃ c : Fin n, 1 ≤ c.val ∧ c.val ≤ n - 2 ∧ colType S c = 0
    · obtain ⟨c, hc1, hc2, hc0⟩ := hint
      have hc_ne1 : c.val ≠ 1 := fun h ↦ by
        have : c = ⟨1, by omega⟩ := Fin.ext h; rw [this] at hc0; omega
      have hc_ne2 : c.val ≠ 2 := fun h ↦ by
        have hc2_0 : colType S ⟨2, by omega⟩ = 0 := (Fin.ext h : c = ⟨2, by omega⟩) ▸ hc0
        have h1 := (colType_adj_empty_le_two (a := 2) (by omega) (by omega) hS hcard hc2_0).1
        dsimp at h1; omega
      by_cases hc4 : 4 ≤ c.val
      · exact ih c.val c.isLt hc4 (isSecureDominatingSet_leftSlice c.isLt hS hc0)
          (card_slices_of_card_eq_succ hc1 (by omega) hS hcard hc0).1
          (by rw [colType_leftSlice]; exact h0)
      · have hc3_0 : colType S ⟨3, by omega⟩ = 0 := (Fin.ext (by dsimp; omega) : c = ⟨3, _⟩) ▸ hc0
        have hLcard := (card_slices_of_card_eq_succ (a := 3) (by omega) (by omega) hS hcard hc3_0).1
        have hsum3 : (leftSlice S 3 (by omega)).card =
            colType S ⟨0, by omega⟩ + colType S ⟨1, by omega⟩ + colType S ⟨2, by omega⟩ := by
          rw [← sum_colType_eq_card, Fin.sum_univ_three]; simp [colType_leftSlice, Nat.add_assoc]
        have ht2 : colType S ⟨2, by omega⟩ = 1 := by omega
        have ht4_le := (colType_adj_empty_le_two (a := 3) (by omega) (by omega) hS hcard hc3_0).2
        have hpre := checkPrefixCols_of_isSecure (m := 5) (by omega) hS
        rw [show (fun i : Fin 5 ↦ colMask S ⟨i.val, by omega⟩) =
          ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩, colMask S ⟨2, by omega⟩,
            colMask S ⟨3, by omega⟩, colMask S ⟨4, by omega⟩] by
          ext i; fin_cases i <;> rfl, colMask_eq_zero_iff.mpr h0,
          colMask_eq_seven_iff.mpr ht1, colMask_eq_zero_iff.mpr hc3_0] at hpre
        have hm4_ne7 : colMask S ⟨4, by omega⟩ ≠ 7 := fun h7 ↦ by
          have ht4_3 := colMask_eq_seven_iff.mp h7
          have ht4_2 : colType S ⟨4, by omega⟩ ≤ 2 := ht4_le
          omega
        have hfalse : ∀ m₂ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₄ : Fin 8,
            m₄ ≠ 7 → checkPrefixCols ![0, 7, m₂, 0, m₄] = false := by decide
        exact Bool.noConfusion (hpre.symm.trans
          (hfalse _ (colMask_mem_type1_iff.mpr ht2) _ hm4_ne7))
    · push Not at hint
      have hlast_ne0 : colType S ⟨n - 1, by omega⟩ ≠ 0 := fun hlast ↦ by
        have hsub : Finset.univ.filter (fun i : Fin n ↦ colType S i = 0) ⊆
            ({⟨0, by omega⟩, ⟨n - 1, by omega⟩} : Finset (Fin n)) := by
          intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          by_contra hne; push Not at hne
          exact hint i (by omega) (by have := i.isLt; omega) (Finset.mem_filter.mp hi).2
        have hm0_le : typeCount S 0 ≤ 2 := by
          rw [typeCount_def]; exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have := two_le_typeCount_of_ne (i := ⟨1, by omega⟩) (j := ⟨n - 2, by omega⟩)
          (by simp [Fin.ext_iff]; omega) ht1 (colType_sub_two_eq_three_of_last_eq_zero
            (by omega) hS hlast)
        have := balance_fin3 S; omega
      have hm0_eq : typeCount S 0 = 1 := by
        rw [typeCount_def]
        have heq : Finset.univ.filter (fun i : Fin n ↦ colType S i = 0) = {⟨0, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff]
          refine ⟨fun hi0 ↦ ?_, fun hi ↦ (Fin.ext hi : i = ⟨0, by omega⟩) ▸ h0⟩
          by_contra hne; by_cases hlast : i.val = n - 1
          · exact hlast_ne0 ((Fin.ext hlast : i = ⟨n - 1, by omega⟩) ▸ hi0)
          · exact hint i (by omega) (by have := i.isLt; omega) hi0
        rw [heq, Finset.card_singleton]
      have := le_typeCount_of_mem ht1; have := balance_fin3 S
      have hm2_0 : typeCount S 2 = 0 := by omega
      have hcol1 : ∀ c : ℕ, 2 ≤ c → (hc : c < n) → colType S ⟨c, hc⟩ = 1 := by
        intro c hc2 hc_lt
        have hle3 : colType S ⟨c, hc_lt⟩ ≤ 3 := by simpa using colType_le_card S _
        have hne0 : colType S ⟨c, hc_lt⟩ ≠ 0 := by
          by_cases hc_end : c = n - 1
          · convert hlast_ne0 using 2; ext; exact hc_end
          · exact hint ⟨c, hc_lt⟩ (by dsimp; omega) (by dsimp; omega)
        have := typeCount_eq_zero_iff.mp hm2_0 ⟨c, hc_lt⟩
        have hne3 : colType S ⟨c, hc_lt⟩ ≠ 3 := fun h3 ↦ by
          have := two_le_typeCount_of_ne (i := ⟨1, by omega⟩) (j := ⟨c, hc_lt⟩)
            (by simp [Fin.ext_iff]; omega) ht1 h3
          omega
        omega
      by_cases hn6 : 6 ≤ n
      · exact not_last_four_colType_one (by omega) hS
          ⟨hcol1 _ (by omega) _, hcol1 _ (by omega) _, hcol1 _ (by omega) _, hcol1 _ (by omega) _⟩
      · have hsec := checkColsSecure_of_isSecure hS
        rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl
        · rw [show colMask S = ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩,
            colMask S ⟨2, by omega⟩, colMask S ⟨3, by omega⟩] by ext i; fin_cases i <;> rfl,
            colMask_eq_zero_iff.mpr h0, colMask_eq_seven_iff.mpr ht1] at hsec
          have hfalse : ∀ m₂ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₃ ∈ ({1, 2, 4} : Finset (Fin 8)),
              checkColsSecure ![0, 7, m₂, m₃] = false := by decide
          exact Bool.noConfusion (hsec.symm.trans
            (hfalse _ (colMask_mem_type1_iff.mpr (hcol1 2 (by omega) (by omega)))
              _ (colMask_mem_type1_iff.mpr (hcol1 3 (by omega) (by omega)))))
        · rw [show colMask S = ![colMask S ⟨0, by omega⟩, colMask S ⟨1, by omega⟩,
            colMask S ⟨2, by omega⟩, colMask S ⟨3, by omega⟩, colMask S ⟨4, by omega⟩] by
            ext i; fin_cases i <;> rfl,
            colMask_eq_zero_iff.mpr h0, colMask_eq_seven_iff.mpr ht1] at hsec
          have hfalse : ∀ m₂ ∈ ({1, 2, 4} : Finset (Fin 8)), ∀ m₃ ∈ ({1, 2, 4} : Finset (Fin 8)),
              ∀ m₄ ∈ ({1, 2, 4} : Finset (Fin 8)),
              checkColsSecure ![0, 7, m₂, m₃, m₄] = false := by decide
          exact Bool.noConfusion (hsec.symm.trans
            (hfalse _ (colMask_mem_type1_iff.mpr (hcol1 2 (by omega) (by omega)))
              _ (colMask_mem_type1_iff.mpr (hcol1 3 (by omega) (by omega)))
              _ (colMask_mem_type1_iff.mpr (hcol1 4 (by omega) (by omega)))))

/-- For `4 ≤ k`, the last column of a size-`(k + 1)` secure dominating set of
`pathGraph 3 □ pathGraph k` cannot be empty. -/
theorem not_colType_last_eq_zero_of_four_le {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) : colType S ⟨k - 1, by omega⟩ ≠ 0 := by
  intro hlast
  let S' := S.map (gridColRev k).toEquiv.toEmbedding
  refine not_colType_zero_eq_zero_of_four_le hk (isSecure_map_gridColRev hS)
    (by rw [Finset.card_map]; exact hcard) ?_
  rw [colType_map_gridColRev, show (⟨0, by omega⟩ : Fin k).rev = ⟨k - 1, by omega⟩ by
    ext; simp [Fin.val_rev]]; exact hlast

/-- Immediately preceding an internal empty column `a` of a size-`(k + 1)` secure dominating set of
`pathGraph 3 □ pathGraph k`, column `a - 1` cannot be `{2}`. -/
theorem not_colFinset_pred_singleton_two {k a : ℕ} (ha1 : 1 ≤ a) (hak : a + 1 < k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) (ha0 : colType S ⟨a, by omega⟩ = 0)
    (hpred : colFinset S ⟨a - 1, by omega⟩ = {2}) : False := by
  have hemp_a := (colType_eq_zero_iff S ⟨a, by omega⟩).mp ha0
  have h0_pred : (0, ⟨a - 1, by omega⟩) ∉ S := by rw [mem_iff_of_colFinset_singleton hpred]; decide
  have h1_pred : (1, ⟨a - 1, by omega⟩) ∉ S := by rw [mem_iff_of_colFinset_singleton hpred]; decide
  have h0_succ := (mem_adj_of_colType_eq_zero ha1 hak hS ha0 0).resolve_left h0_pred
  have h1_succ := (mem_adj_of_colType_eq_zero ha1 hak hS ha0 1).resolve_left h1_pred
  have ht_succ_le := (colType_adj_empty_le_two ha1 hak hS hcard ha0).2
  have h2_succ : (2, ⟨a + 1, by omega⟩) ∉ S := fun h2 ↦ by
    have : colType S ⟨a + 1, by omega⟩ = 3 := by
      rw [colType_eq_three_iff]; intro r; fin_cases r <;> assumption
    omega
  have ht_succ : colType S ⟨a + 1, by omega⟩ = 2 := by
    rw [colType_def, show colFinset S ⟨a + 1, by omega⟩ = {0, 1} by
      ext r; fin_cases r <;> simp [mem_colFinset, h0_succ, h1_succ, h2_succ]]; decide
  have ⟨hak2, h2_a2⟩ : ∃ h : a + 1 + 1 < k, (2, ⟨a + 2, h⟩) ∈ S := by
    rcases guard_row1 (c := a) (by omega) hS (hemp_a 1) with hg | hg | ⟨_, hg⟩ | ⟨_, hg⟩
    · exact absurd (guards_mem hg) (hemp_a 0)
    · exact absurd (guards_mem hg) (hemp_a 2)
    · exact absurd (guards_mem hg) h1_pred
    · rcases cover_row2 (c := a + 1) (by omega) hg h2_succ
        (prod_ne_snd (by dsimp; omega)) with hadj | ⟨_, hne⟩ | ⟨_, h, _⟩ | ⟨h2, h, _⟩
      · rw [grid_adj_iff] at hadj; dsimp at hadj; omega
      · exact absurd rfl hne
      · exact absurd h (hemp_a 2)
      · exact ⟨h2, h⟩
  let SR := rightSlice S a (by omega)
  have hSR_sec := isSecureDominatingSet_rightSlice (by omega) hS ha0
  have hSR_card : SR.card = (k - 1 - a) + 1 := (card_slices_of_card_eq_succ ha1 hak hS hcard ha0).2
  have hSR_0 : colType SR ⟨0, by omega⟩ = 2 := by rw [colType_rightSlice]; convert ht_succ using 2
  have hSR_1_ne0 : colType SR ⟨1, by omega⟩ ≠ 0 := fun h0' ↦
    (colType_eq_zero_iff SR ⟨1, by omega⟩).mp h0' 2
      ((mem_rightSlice (by omega) S 2 ⟨1, by omega⟩).mpr (by convert h2_a2 using 2))
  have ⟨m, hm2, hmk, hcol1, hbound⟩ : ∃ m : ℕ, ∃ _ : 2 ≤ m, ∃ hmk : a + 1 + m ≤ k,
      (∀ d : ℕ, 1 ≤ d → (hd : d < m) → colType S ⟨a + 1 + d, by omega⟩ = 1) ∧
      (∀ r : Fin 3, ∀ h : a + 1 + m < k, (r, ⟨a + 1 + m, h⟩) ∉ S) := by
    by_cases hm0 : typeCount SR 0 = 0
    · obtain ⟨j, _, hall⟩ := exists_unique_colType_two_of_typeCount_zero_eq_zero hSR_card hm0
      have hj0 : j = ⟨0, by omega⟩ := by
        by_contra hne; have h1 := hall ⟨0, by omega⟩ (Ne.symm hne); rw [hSR_0] at h1; omega
      refine ⟨k - 1 - a, by omega, by omega, fun d _ hdb ↦ ?_, fun _ h ↦ by omega⟩
      have h := hall ⟨d, hdb⟩ (by rw [hj0]; simp [Fin.ext_iff]; omega)
      rwa [colType_rightSlice] at h
    · let Z := Finset.univ.filter (fun i : Fin (k - 1 - a) ↦ colType SR i = 0)
      have hZ : Z.Nonempty := Finset.card_pos.mp (by rw [← typeCount_def]; omega)
      let c := Z.min' hZ
      have hc_lt_b : c.val < k - 1 - a := c.isLt
      have hc0 : colType SR c = 0 := (Finset.mem_filter.mp (Finset.min'_mem Z hZ)).2
      have hc_min : ∀ i : Fin (k - 1 - a), i.val < c.val → colType SR i ≠ 0 := fun i hlt hi0 ↦
        not_le.mpr hlt (Finset.min'_le Z i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩))
      have hc_ge2 : 2 ≤ c.val := by
        by_contra hlt
        rcases (show c.val = 0 ∨ c.val = 1 by omega) with h0 | h1
        · have : c = ⟨0, by omega⟩ := Fin.ext h0; rw [this, hSR_0] at hc0; omega
        · exact hSR_1_ne0 ((Fin.ext h1 : c = ⟨1, by omega⟩) ▸ hc0)
      have hc_lt_last : c.val + 1 < k - 1 - a := by
        by_contra hge
        have hc_last : c = ⟨k - 1 - a - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hlast0 : colType SR ⟨k - 1 - a - 1, by omega⟩ = 0 := hc_last ▸ hc0
        by_cases hb4 : 4 ≤ k - 1 - a
        · exact not_colType_last_eq_zero_of_four_le hb4 hSR_sec hSR_card hlast0
        · have ht1_3 : colType SR ⟨k - 1 - a - 2, by omega⟩ = 3 :=
            colType_sub_two_eq_three_of_last_eq_zero (by omega) hSR_sec hlast0
          have hle_sum : colType SR ⟨0, by omega⟩ + colType SR ⟨1, by omega⟩ ≤ SR.card := by
            rw [← sum_colType_eq_card]
            exact (Finset.sum_pair (by simp [Fin.ext_iff])).symm.trans_le
              (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
          have h1eq : (⟨k - 1 - a - 2, by omega⟩ : Fin (k - 1 - a)) = ⟨1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [h1eq] at ht1_3; omega
      let T := leftSlice SR c.val c.isLt.le
      have hT_card := (card_slices_of_card_eq_succ (by omega) hc_lt_last hSR_sec hSR_card hc0).1
      have hT_m0 : typeCount T 0 = 0 := typeCount_eq_zero_iff.mpr fun i hi0 ↦ by
        rw [colType_leftSlice] at hi0; exact hc_min ⟨i.val, by omega⟩ i.isLt hi0
      obtain ⟨j, _, hall⟩ := exists_unique_colType_two_of_typeCount_zero_eq_zero hT_card hT_m0
      have hj0 : j = ⟨0, by omega⟩ := by
        by_contra hne; have h1 := hall ⟨0, by omega⟩ (Ne.symm hne)
        rw [colType_leftSlice, hSR_0] at h1; omega
      refine ⟨c.val, hc_ge2, by omega, fun d _ hdc ↦ ?_, fun r _ ↦ ?_⟩
      · have h := hall ⟨d, hdc⟩ (by rw [hj0]; simp [Fin.ext_iff]; omega)
        rwa [colType_leftSlice, colType_rightSlice] at h
      · have h0' := hc0; rw [colType_rightSlice] at h0'
        exact (colType_eq_zero_iff S ⟨a + 1 + c.val, by omega⟩).mp h0' r
  have hc_a2 := colFinset_eq_singleton_of_mem (by simpa [Nat.add_assoc] using hcol1 1 le_rfl hm2)
    h2_a2
  have h0_a2 : (0, ⟨a + 2, by omega⟩) ∉ S := by rw [mem_iff_of_colFinset_singleton hc_a2]; decide
  have h1_a2 : (1, ⟨a + 2, by omega⟩) ∉ S := by rw [mem_iff_of_colFinset_singleton hc_a2]; decide
  have ⟨hm3, h0_a3, hm4, h1_a4⟩ : ∃ hm3 : 3 ≤ m, (0, ⟨a + 3, by omega⟩) ∈ S ∧
      ∃ hm4 : 4 ≤ m, (1, ⟨a + 4, by omega⟩) ∈ S := by
    rcases guard_row0 (c := a + 2) (by omega) hS h0_a2 with hg | ⟨_, hg⟩ | ⟨hk3, hg⟩
    · exact absurd (guards_mem hg) h1_a2
    · rcases cover_row0 (c := a) (by omega) hg (hemp_a 0) (prod_ne_snd (by dsimp; omega)) with
        hadj | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, hne⟩
      · rw [grid_adj_iff] at hadj; dsimp at hadj; omega
      · exact absurd h (hemp_a 1)
      · exact absurd h h0_pred
      · exact absurd (Prod.ext rfl (Fin.ext (by dsimp))) hne
    · have h0_3 : (0, ⟨a + 3, hk3⟩) ∈ S := guards_mem hg
      have hm3 : 3 ≤ m := by
        by_contra hlt; exact hbound 0 (by omega) (by convert h0_3 using 2; ext; dsimp; omega)
      have hc_a3 := colFinset_eq_singleton_of_mem (by convert hcol1 2 (by omega) hm3 using 2) h0_3
      have h1_a3 : (1, ⟨a + 3, hk3⟩) ∉ S := by rw [mem_iff_of_colFinset_singleton hc_a3]; decide
      have h2_a3 : (2, ⟨a + 3, hk3⟩) ∉ S := by rw [mem_iff_of_colFinset_singleton hc_a3]; decide
      rcases cover_row1 (c := a + 3) hk3 hg h1_a3 (prod_ne_snd (by dsimp; omega)) with
        hadj | ⟨_, hne⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨hk4, h1_4, _⟩
      · rw [grid_adj_iff] at hadj; dsimp at hadj; omega
      · exact absurd rfl hne
      · exact absurd h h2_a3
      · exact absurd h h1_a2
      · have hm4 : 4 ≤ m := by
          by_contra hlt
          exact hbound 1 (by omega) (by convert h1_4 using 2; ext; dsimp; omega)
        exact ⟨hm3, h0_3, hm4, h1_4⟩
  have hc_a3 := colFinset_eq_singleton_of_mem (by convert hcol1 2 (by omega) hm3 using 2) h0_a3
  have h1_a3 : (1, ⟨a + 3, by omega⟩) ∉ S := by rw [mem_iff_of_colFinset_singleton hc_a3]; decide
  have h2_a3 : (2, ⟨a + 3, by omega⟩) ∉ S := by rw [mem_iff_of_colFinset_singleton hc_a3]; decide
  have h2_a4 : (2, ⟨a + 4, by omega⟩) ∈ S := by
    rcases guard_row1 (c := a + 2) (by omega) hS h1_a2 with hg | hg | ⟨_, hg⟩ | ⟨_, hg⟩
    · exact absurd (guards_mem hg) h0_a2
    · rcases cover_row2 (c := a + 3) (by omega) hg h2_a3 (prod_ne_snd (by dsimp; omega)) with
        hadj | ⟨h, _⟩ | ⟨_, _, hne⟩ | ⟨_, h, _⟩
      · rw [grid_adj_iff] at hadj; dsimp at hadj; omega
      · exact absurd h h1_a3
      · exact absurd rfl hne
      · exact h
    · rcases cover_row1 (c := a) (by omega) hg (hemp_a 1) (prod_ne_snd (by dsimp; omega)) with
        hadj | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, hne⟩
      · rw [grid_adj_iff] at hadj; dsimp at hadj; omega
      · exact absurd h (hemp_a 0)
      · exact absurd h (hemp_a 2)
      · exact absurd h h1_pred
      · exact absurd (Prod.ext rfl (Fin.ext (by dsimp))) hne
    · exact absurd (guards_mem hg) h1_a3
  have hc_a4 := colFinset_eq_singleton_of_mem (by convert hcol1 3 (by omega) hm4 using 2) h1_a4
  have : (2, ⟨a + 4, by omega⟩) ∉ S := by rw [mem_iff_of_colFinset_singleton hc_a4]; decide
  exact this h2_a4

/-- Immediately preceding an internal empty column `a` of a size-`(k + 1)` secure dominating set of
`pathGraph 3 □ pathGraph k`, column `a - 1` cannot be `{0}`. -/
theorem not_colFinset_pred_singleton_zero {k a : ℕ} (ha1 : 1 ≤ a) (hak : a + 1 < k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ pathGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) (ha0 : colType S ⟨a, by omega⟩ = 0)
    (hpred : colFinset S ⟨a - 1, by omega⟩ = {0}) : False := by
  let S' := S.map (gridRowFlip k).toEquiv.toEmbedding
  exact not_colFinset_pred_singleton_two ha1 hak (isSecure_map_gridRowFlip hS)
    (by rw [Finset.card_map]; exact hcard) (by rwa [colType_map_gridRowFlip])
    (by rw [colFinset_map_gridRowFlip, hpred]; decide)

end EmptyColSplitting

end Papers.arxiv_2103_01406
