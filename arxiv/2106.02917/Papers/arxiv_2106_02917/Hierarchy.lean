module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikram Govindan, Wei Xie, "On the
   Stratification of Product Portfolios", arXiv:2106.02917, https://arxiv.org/abs/2106.02917.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.MultiPassStratification
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2106_02917.Stratification

/-!
# Multi-Pass Product Hierarchy Segmentation and Within-Slice Guarantees

Formalizes product hierarchy slices, within-slice cumulative revenue and shares, Equation (3)
under-representation, and Stage-1 unconditional and gated multi-pass algorithms from Section
"Segmentation Along Product Hierarchy Dimensions" of Vikram Govindan and Wei Xie, *On the
Stratification of Product Portfolios* (`arXiv:2106.02917v1`), under standard Lean axioms, reusing
`PaperLib.Optimization.Combinatorial.MultiPassStratification`.

## Main declarations

* `Papers.arxiv_2106_02917.hierarchySlice`, `Papers.arxiv_2106_02917.sliceRevenue`,
  `Papers.arxiv_2106_02917.sliceCumRevenue`, `Papers.arxiv_2106_02917.sliceCumShare`,
  `Papers.arxiv_2106_02917.sliceWeights`, `Papers.arxiv_2106_02917.sliceAClassSet`:
  product hierarchy slices, within-slice cumulative shares, and `Optimization.sliceTierASet`.
* `Papers.arxiv_2106_02917.sliceAShare`, `Papers.arxiv_2106_02917.IsSliceUnderRepresented`,
  `Papers.arxiv_2106_02917.sup'_sliceCumShare_eq_sliceAShare`: Equation (3) under-representation
  (`Optimization.IsSliceUnderRepresented`) and maximum within-slice cumulative share equivalence.
* `Papers.arxiv_2106_02917.multiPassASet`, `Papers.arxiv_2106_02917.partitionTierAPass`,
  `Papers.arxiv_2106_02917.multiPassTierASet`: Stage-1 unconditional and gated multi-pass
  algorithms and slice-level representation guarantees.
-/

public section

namespace Papers.arxiv_2106_02917

/-! ### Part 1: Product Hierarchy Slices, Within-Slice Shares, and Order-Embedding API -/

/-- Fiber slice of all portfolio items assigned to value `c` along `dim : Fin n → α`. -/
def hierarchySlice {n : ℕ} {α : Type*} [DecidableEq α] (dim : Fin n → α) (c : α) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ dim i = c

/-- Definitional unfolding of `hierarchySlice`. -/
theorem hierarchySlice_def {n : ℕ} {α : Type*} [DecidableEq α] (dim : Fin n → α) (c : α) :
    hierarchySlice dim c = Finset.univ.filter fun i ↦ dim i = c := by rfl

@[simp, grind =]
theorem mem_hierarchySlice {n : ℕ} {α : Type*} [DecidableEq α] (dim : Fin n → α) (c : α)
    (i : Fin n) : i ∈ hierarchySlice dim c ↔ dim i = c := by simp [hierarchySlice]

/-- Distinct values of `dim` induce disjoint hierarchy slices. -/
theorem disjoint_hierarchySlice {n : ℕ} {α : Type*} [DecidableEq α] (dim : Fin n → α)
    {c₁ c₂ : α} (hne : c₁ ≠ c₂) : Disjoint (hierarchySlice dim c₁) (hierarchySlice dim c₂) :=
  Finset.disjoint_left.mpr fun _ hi₁ hi₂ ↦
    hne ((mem_hierarchySlice dim c₁ _).mp hi₁ |>.symm.trans ((mem_hierarchySlice dim c₂ _).mp hi₂))

/-- Hierarchy slices over `Finset.univ.image dim` cover `Fin n`. -/
theorem biUnion_hierarchySlice {n : ℕ} {α : Type*} [DecidableEq α] (dim : Fin n → α) :
    (Finset.univ.image dim).biUnion (hierarchySlice dim) = Finset.univ := by
  ext i; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and,
    mem_hierarchySlice, iff_true]; exact ⟨dim i, ⟨i, rfl⟩, rfl⟩

/-- The kernel partition block `(Finpartition.ker dim).part i` equals `hierarchySlice dim (dim i)`.
-/
theorem part_ker_eq_hierarchySlice {n : ℕ} {α : Type*} [DecidableEq α] (dim : Fin n → α)
    (i : Fin n) : (Finpartition.ker dim).part i = hierarchySlice dim (dim i) := by
  ext j; simp only [Finpartition.mem_part_ker_iff, mem_hierarchySlice, eq_comm]

/-- A finset `Q` is a block of `Finpartition.ker dim` iff `Q = hierarchySlice dim c` for some
`c ∈ Finset.univ.image dim`. -/
theorem mem_parts_ker_iff_hierarchySlice {n : ℕ} {α : Type*} [DecidableEq α] (dim : Fin n → α)
    (Q : Finset (Fin n)) :
    Q ∈ (Finpartition.ker dim).parts ↔ ∃ c ∈ Finset.univ.image dim, Q = hierarchySlice dim c := by
  rw [Finpartition.mem_parts_ker_iff]; constructor
  · rintro ⟨i, rfl⟩
    refine ⟨dim i, Finset.mem_image_of_mem dim (Finset.mem_univ i), ?_⟩
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_hierarchySlice, eq_comm]
  · rintro ⟨c, hc, rfl⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨i, by ext j; simp only [mem_hierarchySlice, Finset.mem_filter, Finset.mem_univ,
      true_and, eq_comm]⟩

/-- Total revenue $\sum_{i \in Q} r_i$ within a portfolio slice `Q`. -/
def sliceRevenue {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) : ℝ := ∑ i ∈ Q, r i

/-- Definitional unfolding of `sliceRevenue`. -/
theorem sliceRevenue_def {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) :
    sliceRevenue r Q = ∑ i ∈ Q, r i := by rfl

@[simp] theorem sliceRevenue_empty {n : ℕ} (r : Fin n → ℝ) : sliceRevenue r ∅ = 0 := by
  simp [sliceRevenue]

@[simp] theorem sliceRevenue_univ {n : ℕ} (r : Fin n → ℝ) :
    sliceRevenue r Finset.univ = totalRevenue r := by rw [sliceRevenue_def, totalRevenue_def]

/-- Slice revenue is nonnegative when every item in `Q` has nonnegative revenue. -/
theorem sliceRevenue_nonneg {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)}
    (hr : ∀ i ∈ Q, 0 ≤ r i) : 0 ≤ sliceRevenue r Q := Finset.sum_nonneg hr

/-- Slice revenue is positive when `Q` is nonempty and positive on `Q`. -/
theorem sliceRevenue_pos_of_pos {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)} (hQ : Q.Nonempty)
    (hr : ∀ i ∈ Q, 0 < r i) : 0 < sliceRevenue r Q := Finset.sum_pos hr hQ

/-- Summing `sliceRevenue` across `Finset.univ.image dim` recovers `totalRevenue r`. -/
theorem sum_sliceRevenue_hierarchySlice {n : ℕ} {α : Type*} [DecidableEq α] (r : Fin n → ℝ)
    (dim : Fin n → α) :
    ∑ c ∈ Finset.univ.image dim, sliceRevenue r (hierarchySlice dim c) = totalRevenue r := by
  simp_rw [sliceRevenue_def]; rw [← Finset.sum_biUnion, biUnion_hierarchySlice, totalRevenue_def]
  exact fun _ _ _ _ hne ↦ disjoint_hierarchySlice dim hne

/-- Within-slice prefix cumulative revenue $\sum_{i \in Q,\, i < k} r_i$. -/
def sliceCumRevenue {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) (k : ℕ) : ℝ :=
  ∑ i ∈ Q.filter (fun i : Fin n ↦ (i : ℕ) < k), r i

/-- Definitional unfolding of `sliceCumRevenue`. -/
theorem sliceCumRevenue_def {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) (k : ℕ) :
    sliceCumRevenue r Q k = ∑ i ∈ Q.filter (fun i : Fin n ↦ (i : ℕ) < k), r i := by rfl

@[simp] theorem sliceCumRevenue_zero {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) :
    sliceCumRevenue r Q 0 = 0 := by simp [sliceCumRevenue]

@[simp] theorem sliceCumRevenue_univ {n : ℕ} (r : Fin n → ℝ) (k : ℕ) :
    sliceCumRevenue r Finset.univ k = cumRevenue r k := by rw [sliceCumRevenue_def, cumRevenue_def]

/-- When `n ≤ k`, `sliceCumRevenue r Q k` equals `sliceRevenue r Q`. -/
theorem sliceCumRevenue_of_le {n k : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)} (hk : n ≤ k) :
    sliceCumRevenue r Q k = sliceRevenue r Q := by
  rw [sliceCumRevenue_def, sliceRevenue_def]
  exact Finset.sum_congr (by ext i; simp [Nat.lt_of_lt_of_le i.isLt hk]) fun _ _ ↦ rfl

@[simp] theorem sliceCumRevenue_self {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) :
    sliceCumRevenue r Q n = sliceRevenue r Q := sliceCumRevenue_of_le le_rfl

/-- One-step recurrence for `sliceCumRevenue` across `i ∈ Q`. -/
theorem sliceCumRevenue_succ_of_mem {n : ℕ} (r : Fin n → ℝ) {Q : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ Q) : sliceCumRevenue r Q (i.1 + 1) = sliceCumRevenue r Q i.1 + r i := by
  rw [sliceCumRevenue_def, sliceCumRevenue_def]
  have hfilter : Q.filter (fun j : Fin n ↦ (j : ℕ) < i.1 + 1) =
      insert i (Q.filter (fun j : Fin n ↦ (j : ℕ) < i.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
    exact ⟨fun ⟨hjQ, hjlt⟩ ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjlt)).elim
      (fun h ↦ Or.inr ⟨hjQ, h⟩) Or.inl,
      fun h ↦ h.elim (fun heq ↦ ⟨(Fin.ext heq : j = i) ▸ hi, by omega⟩)
        fun ⟨hjQ, hjlt⟩ ↦ ⟨hjQ, Nat.lt_succ_of_lt hjlt⟩⟩
  rw [hfilter, Finset.sum_insert (by simp), add_comm]

/-- One-step invariance of `sliceCumRevenue` across `k < n` with `⟨k, hk⟩ ∉ Q`. -/
theorem sliceCumRevenue_succ_of_notMem {n k : ℕ} (r : Fin n → ℝ) {Q : Finset (Fin n)}
    (hk : k < n) (hnot : (⟨k, hk⟩ : Fin n) ∉ Q) :
    sliceCumRevenue r Q (k + 1) = sliceCumRevenue r Q k := by
  rw [sliceCumRevenue_def, sliceCumRevenue_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hjQ, hjlt⟩ ↦ ⟨hjQ, by
      have : j.1 ≠ k := fun h ↦ hnot ((Fin.ext h : j = ⟨k, hk⟩) ▸ hjQ); omega⟩,
    fun ⟨hjQ, hjlt⟩ ↦ ⟨hjQ, Nat.lt_succ_of_lt hjlt⟩⟩

/-- Within-slice cumulative revenue is nonnegative for nonnegative revenues on `Q`. -/
theorem sliceCumRevenue_nonneg {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)}
    (hr : ∀ i ∈ Q, 0 ≤ r i) (k : ℕ) : 0 ≤ sliceCumRevenue r Q k :=
  Finset.sum_nonneg fun i hi ↦ hr i (Finset.mem_filter.mp hi).1

/-- Within-slice cumulative revenue never exceeds `sliceRevenue r Q` for nonnegative revenues. -/
theorem sliceCumRevenue_le_sliceRevenue {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)}
    (hr : ∀ i ∈ Q, 0 ≤ r i) (k : ℕ) : sliceCumRevenue r Q k ≤ sliceRevenue r Q :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ Q) fun i hi _ ↦ hr i hi

/-- Within-slice cumulative revenue is monotone in `k` for nonnegative revenues on `Q`. -/
theorem sliceCumRevenue_mono {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)}
    (hr : ∀ i ∈ Q, 0 ≤ r i) : Monotone (sliceCumRevenue r Q) := fun _ _ hab ↦
  Finset.sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ by
      simp only [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, hi.2.trans_le hab⟩)
    fun i hi _ ↦ hr i (Finset.mem_filter.mp hi).1

/-- Normalized within-slice cumulative share $C_k^{(Q)}$. -/
noncomputable def sliceCumShare {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) (k : ℕ) : ℝ :=
  sliceCumRevenue r Q k / sliceRevenue r Q

/-- Definitional unfolding of `sliceCumShare`. -/
theorem sliceCumShare_def {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) (k : ℕ) :
    sliceCumShare r Q k = sliceCumRevenue r Q k / sliceRevenue r Q := by rfl

@[simp] theorem sliceCumShare_zero {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) :
    sliceCumShare r Q 0 = 0 := by simp [sliceCumShare]

@[simp] theorem sliceCumShare_univ {n : ℕ} (r : Fin n → ℝ) (k : ℕ) :
    sliceCumShare r Finset.univ k = cumRevenueShare r k := by
  rw [sliceCumShare_def, sliceCumRevenue_univ, sliceRevenue_univ, cumRevenueShare_def]

/-- Within-slice cumulative share for `n ≤ k` equals `1` when `sliceRevenue r Q ≠ 0`. -/
theorem sliceCumShare_of_le {n k : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)} (hk : n ≤ k)
    (hQ : sliceRevenue r Q ≠ 0) : sliceCumShare r Q k = 1 := by
  rw [sliceCumShare_def, sliceCumRevenue_of_le hk, div_self hQ]

/-- Within-slice cumulative share at `k = n` equals `1` when `sliceRevenue r Q ≠ 0`. -/
theorem sliceCumShare_self {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)}
    (hQ : sliceRevenue r Q ≠ 0) : sliceCumShare r Q n = 1 := sliceCumShare_of_le le_rfl hQ

/-- Within-slice cumulative share is nonnegative for nonnegative revenues on `Q`. -/
theorem sliceCumShare_nonneg {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)}
    (hr : ∀ i ∈ Q, 0 ≤ r i) (k : ℕ) : 0 ≤ sliceCumShare r Q k :=
  div_nonneg (sliceCumRevenue_nonneg hr k) (sliceRevenue_nonneg hr)

/-- Within-slice cumulative share never exceeds `1` for nonnegative revenues on `Q`. -/
theorem sliceCumShare_le_one {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)}
    (hr : ∀ i ∈ Q, 0 ≤ r i) (k : ℕ) : sliceCumShare r Q k ≤ 1 := by
  rcases eq_or_lt_of_le (sliceRevenue_nonneg hr) with hz | hp
  · rw [sliceCumShare_def, ← hz, div_zero]; norm_num
  · exact (div_le_one hp).mpr (sliceCumRevenue_le_sliceRevenue hr k)

/-- Within-slice cumulative share is monotone in `k` for nonnegative revenues on `Q`. -/
theorem sliceCumShare_mono {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)}
    (hr : ∀ i ∈ Q, 0 ≤ r i) : Monotone (sliceCumShare r Q) := fun _ _ hab ↦
  div_le_div_of_nonneg_right (sliceCumRevenue_mono hr hab) (sliceRevenue_nonneg hr)

/-- Within-slice cumulative share strictly increases across a positive item in `Q`. -/
theorem sliceCumShare_lt_succ_of_mem {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ Q) (hri : 0 < r i) (hRQ : 0 < sliceRevenue r Q) :
    sliceCumShare r Q i.1 < sliceCumShare r Q (i.1 + 1) := by
  rw [sliceCumShare_def, sliceCumShare_def, sliceCumRevenue_succ_of_mem r hi]
  exact div_lt_div_of_pos_right (by linarith) hRQ

/-- Order-embedded sub-portfolio `r ∘ Q.orderEmbOfFin rfl`, recalled from `Optimization`. -/
public noncomputable abbrev sliceWeights {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) :
    Fin Q.card → ℝ :=
  Optimization.sliceWeights r Q

/-- Definitional unfolding of `sliceWeights`. -/
theorem sliceWeights_def {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) :
    sliceWeights r Q = r ∘ Q.orderEmbOfFin rfl := Optimization.sliceWeights_def r Q

@[grind =]
theorem sliceWeights_apply {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) (j : Fin Q.card) :
    sliceWeights r Q j = r (Q.orderEmbOfFin rfl j) := Optimization.sliceWeights_apply r Q j

/-- Total revenue of `r ∘ Q.orderEmbOfFin rfl` equals `sliceRevenue r Q`. -/
theorem totalRevenue_comp_orderEmbOfFin {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) :
    totalRevenue (r ∘ Q.orderEmbOfFin rfl) = sliceRevenue r Q := by
  rw [← sliceWeights_def, totalRevenue_def, Optimization.sum_sliceWeights, sliceRevenue_def]

/-- Prefix cumulative revenue at `k : Fin Q.card` agrees with `sliceCumRevenue`. -/
theorem cumRevenue_comp_orderEmbOfFin {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n))
    (k : Fin Q.card) :
    cumRevenue (r ∘ Q.orderEmbOfFin rfl) k.1 = sliceCumRevenue r Q (Q.orderEmbOfFin rfl k).1 := by
  rw [← sliceWeights_def]
  change TauCeti.prefixSum k.1 (sliceWeights r Q) = _
  rw [Optimization.prefixSum_sliceWeights_eq_sum_filter, sliceCumRevenue_def]
  exact Finset.sum_congr (by ext i; simp only [Finset.mem_filter, Fin.lt_def])
    fun _ _ ↦ rfl

/-- Prefix cumulative revenue at `k.1 + 1` agrees with `sliceCumRevenue`. -/
theorem cumRevenue_succ_comp_orderEmbOfFin {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n))
    (k : Fin Q.card) :
    cumRevenue (r ∘ Q.orderEmbOfFin rfl) (k.1 + 1) =
      sliceCumRevenue r Q ((Q.orderEmbOfFin rfl k).1 + 1) := by
  rw [cumRevenue_succ k.isLt, cumRevenue_comp_orderEmbOfFin,
    sliceCumRevenue_succ_of_mem r (Finset.orderEmbOfFin_mem Q rfl k)]; rfl

/-- Cumulative share before `k` on `r ∘ Q.orderEmbOfFin rfl` agrees with `sliceCumShare`. -/
theorem cumRevenueShare_comp_orderEmbOfFin {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n))
    (k : Fin Q.card) :
    cumRevenueShare (r ∘ Q.orderEmbOfFin rfl) k.1 =
      sliceCumShare r Q (Q.orderEmbOfFin rfl k).1 := by
  rw [cumRevenueShare_def, sliceCumShare_def, cumRevenue_comp_orderEmbOfFin,
    totalRevenue_comp_orderEmbOfFin]

/-- Cumulative share through `k` on `r ∘ Q.orderEmbOfFin rfl` agrees with `sliceCumShare`. -/
theorem cumRevenueShare_succ_comp_orderEmbOfFin {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n))
    (k : Fin Q.card) :
    cumRevenueShare (r ∘ Q.orderEmbOfFin rfl) (k.1 + 1) =
      sliceCumShare r Q ((Q.orderEmbOfFin rfl k).1 + 1) := by
  rw [cumRevenueShare_def, sliceCumShare_def, cumRevenue_succ_comp_orderEmbOfFin,
    totalRevenue_comp_orderEmbOfFin]

/-- Items selected as class-`A` within slice `Q` at `ta`, recalled from
`Optimization.sliceTierASet`. -/
public noncomputable abbrev sliceAClassSet {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n))
    (ta : ℝ) : Finset (Fin n) :=
  Optimization.sliceTierASet r ta Q

/-- Definitional unfolding of `sliceAClassSet`. -/
theorem sliceAClassSet_def {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) (ta : ℝ) :
    sliceAClassSet r Q ta =
      (Finset.univ.filter fun j : Fin Q.card ↦
          cumRevenueShare (sliceWeights r Q) j < ta).map
        (Q.orderEmbOfFin rfl).toEmbedding := Optimization.sliceTierASet_def r ta Q

/-- Every item selected by a slice pass lies in `Q`. -/
theorem sliceAClassSet_subset {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) (ta : ℝ) :
    sliceAClassSet r Q ta ⊆ Q := Optimization.sliceTierASet_subset r ta Q

@[simp, grind =]
theorem mem_sliceAClassSet_iff {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n)) (ta : ℝ) (i : Fin n) :
    i ∈ sliceAClassSet r Q ta ↔ i ∈ Q ∧ sliceCumShare r Q i.1 < ta := by
  rw [sliceAClassSet, Optimization.mem_sliceTierASet_iff_share]; rfl

/-- On `Finset.univ`, `sliceAClassSet` recovers the class-`A` items of `abcdClass`. -/
theorem sliceAClassSet_univ {n : ℕ} (r : Fin n → ℝ) (ta tb tc : ℝ) :
    sliceAClassSet r Finset.univ ta =
      Finset.univ.filter fun i ↦ abcdClass r ta tb tc i = .classA := by
  rw [sliceAClassSet, Optimization.sliceTierASet_univ]
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, abcdClass_eq_classA_iff]

/-- Canonical equivalence with `abcdClass` on `r ∘ Q.orderEmbOfFin rfl`. -/
theorem mem_sliceAClassSet_iff_orderEmbOfFin {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n))
    (ta tb tc : ℝ) (k : Fin Q.card) :
    Q.orderEmbOfFin rfl k ∈ sliceAClassSet r Q ta ↔
      abcdClass (r ∘ Q.orderEmbOfFin rfl) ta tb tc k = .classA := by
  rw [mem_sliceAClassSet_iff, abcdClass_eq_classA_iff, cumRevenueShare_comp_orderEmbOfFin]
  simp [Finset.orderEmbOfFin_mem]

/-- Map characterization of `sliceAClassSet` via `Q.orderEmbOfFin`. -/
theorem sliceAClassSet_eq_map_orderEmbOfFin {n : ℕ} (r : Fin n → ℝ) (Q : Finset (Fin n))
    (ta tb tc : ℝ) :
    sliceAClassSet r Q ta =
      (Finset.univ.filter fun k : Fin Q.card ↦
          abcdClass (r ∘ Q.orderEmbOfFin rfl) ta tb tc k = .classA).map
        (Q.orderEmbOfFin rfl).toEmbedding := by
  rw [sliceAClassSet_def]; congr 1; ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, abcdClass_eq_classA_iff,
    sliceWeights_def]

/-- Literal piecewise membership equivalence for `sliceAClassSet` on positive items. -/
theorem mem_sliceAClassSet_iff_lt_of_pos {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)} {ta : ℝ}
    {i : Fin n} (hri : 0 < r i) (hRQ : 0 < sliceRevenue r Q) :
    i ∈ sliceAClassSet r Q ta ↔
      i ∈ Q ∧ (sliceCumShare r Q (i.1 + 1) ≤ ta ∨
        (sliceCumShare r Q i.1 < ta ∧ ta < sliceCumShare r Q (i.1 + 1))) := by
  rw [mem_sliceAClassSet_iff]
  exact ⟨fun ⟨hiQ, hp⟩ ↦ ⟨hiQ, (le_or_gt (sliceCumShare r Q (i.1 + 1)) ta).elim Or.inl
      fun h ↦ Or.inr ⟨hp, h⟩⟩,
    fun ⟨hiQ, h⟩ ↦ ⟨hiQ, h.elim (lt_of_lt_of_le (sliceCumShare_lt_succ_of_mem hiQ hri hRQ))
      And.left⟩⟩

/-! ### Part 2: Eq. (3) Under-Representation and `sup'` Bridge -/

/-- Fraction of slice `Q`'s revenue captured by items in `A`. -/
public noncomputable def sliceAShare {n : ℕ} (r : Fin n → ℝ) (Q A : Finset (Fin n)) : ℝ :=
  (∑ i ∈ Q ∩ A, r i) / sliceRevenue r Q

/-- Definitional unfolding of `sliceAShare`. -/
theorem sliceAShare_def {n : ℕ} (r : Fin n → ℝ) (Q A : Finset (Fin n)) :
    sliceAShare r Q A = (∑ i ∈ Q ∩ A, r i) / sliceRevenue r Q := by rfl

/-- `sliceAShare` is monotone in `A` when items in `Q` have nonnegative revenue. -/
theorem sliceAShare_mono {n : ℕ} {r : Fin n → ℝ} {Q A₁ A₂ : Finset (Fin n)}
    (hr : ∀ i ∈ Q, 0 ≤ r i) (hsub : A₁ ⊆ A₂) : sliceAShare r Q A₁ ≤ sliceAShare r Q A₂ :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.inter_subset_inter_left hsub) fun i hi _ ↦ hr i (Finset.mem_inter.mp hi).1)
    (sliceRevenue_nonneg hr)

/-- Slice `Q` is under-represented by `A` at threshold `ta`, recalled from
`Optimization.IsSliceUnderRepresented`. -/
public abbrev IsSliceUnderRepresented {n : ℕ} (r : Fin n → ℝ) (Q A : Finset (Fin n))
    (ta : ℝ) : Prop :=
  Optimization.IsSliceUnderRepresented r ta A Q

/-- Definitional unfolding of `IsSliceUnderRepresented`. -/
theorem isSliceUnderRepresented_def {n : ℕ} (r : Fin n → ℝ) (Q A : Finset (Fin n)) (ta : ℝ) :
    IsSliceUnderRepresented r Q A ta = (∑ i ∈ A ∩ Q, r i < ta * sliceRevenue r Q) := by
  rw [IsSliceUnderRepresented, Optimization.isSliceUnderRepresented_def, sliceRevenue_def]

@[grind =]
theorem isSliceUnderRepresented_iff {n : ℕ} (r : Fin n → ℝ) (Q A : Finset (Fin n)) (ta : ℝ) :
    IsSliceUnderRepresented r Q A ta ↔ ∑ i ∈ Q ∩ A, r i < ta * sliceRevenue r Q := by
  rw [IsSliceUnderRepresented, Optimization.isSliceUnderRepresented_iff, Finset.inter_comm,
    sliceRevenue_def]

/-- Ratio characterization of `IsSliceUnderRepresented` when `0 < sliceRevenue r Q`. -/
theorem isSliceUnderRepresented_iff_div {n : ℕ} {r : Fin n → ℝ} {Q A : Finset (Fin n)} {ta : ℝ}
    (hRQ : 0 < sliceRevenue r Q) : IsSliceUnderRepresented r Q A ta ↔ sliceAShare r Q A < ta := by
  rw [IsSliceUnderRepresented, Optimization.isSliceUnderRepresented_iff_div r ta A Q hRQ,
    Finset.inter_comm, sliceAShare_def, sliceRevenue_def]

/-- Any positive-revenue slice disjoint from `A` is under-represented for `0 < ta`. -/
theorem isSliceUnderRepresented_of_disjoint {n : ℕ} {r : Fin n → ℝ} {Q A : Finset (Fin n)}
    {ta : ℝ} (hdisj : Disjoint Q A) (hta : 0 < ta) (hRQ : 0 < sliceRevenue r Q) :
    IsSliceUnderRepresented r Q A ta := by
  rw [isSliceUnderRepresented_iff, Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.sum_empty]
  exact mul_pos hta hRQ

/-- For any nonnegative portfolio, the class-`A` set of `abcdClass` is downward-closed on `Q`. -/
theorem classA_downward_closed_on_slice {n : ℕ} {r : Fin n → ℝ} {ta tb tc : ℝ}
    (hr : ∀ k, 0 ≤ r k) (Q : Finset (Fin n)) :
    ∀ i ∈ Q, ∀ j ∈ Q, i ≤ j →
      j ∈ Finset.univ.filter (fun k ↦ abcdClass r ta tb tc k = .classA) →
      i ∈ Finset.univ.filter (fun k ↦ abcdClass r ta tb tc k = .classA) := by
  intro i _ j _ hij hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact abcdClass_eq_classA_of_le hr hij hj

private theorem inter_eq_filter_lt_succ_max' {n : ℕ} {Q A : Finset (Fin n)}
    (hdown : ∀ i ∈ Q, ∀ j ∈ Q, i ≤ j → j ∈ A → i ∈ A) (hQA : (Q ∩ A).Nonempty) :
    Q ∩ A = Q.filter (fun i : Fin n ↦ (i : ℕ) < ((Q ∩ A).max' hQA).1 + 1) := by
  set m := (Q ∩ A).max' hQA
  have hm := Finset.max'_mem (Q ∩ A) hQA
  ext i; simp only [Finset.mem_inter, Finset.mem_filter]
  exact ⟨fun ⟨hiQ, hiA⟩ ↦ ⟨hiQ, Nat.lt_succ_of_le (Finset.le_max' _ i
      (Finset.mem_inter.mpr ⟨hiQ, hiA⟩))⟩,
    fun ⟨hiQ, hilt⟩ ↦ ⟨hiQ, hdown i hiQ m (Finset.mem_inter.mp hm).1
      (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ hilt)) (Finset.mem_inter.mp hm).2⟩⟩

/-- Exact bridge between $\max_{i \in Q \cap A} C_{i+1}^{(Q)}$ and `sliceAShare r Q A`. -/
theorem sup'_sliceCumShare_eq_sliceAShare {n : ℕ} {r : Fin n → ℝ} {Q A : Finset (Fin n)}
    (hr : ∀ i ∈ Q, 0 ≤ r i) (hdown : ∀ i ∈ Q, ∀ j ∈ Q, i ≤ j → j ∈ A → i ∈ A)
    (hQA : (Q ∩ A).Nonempty) :
    (Q ∩ A).sup' hQA (fun i ↦ sliceCumShare r Q (i.1 + 1)) = sliceAShare r Q A := by
  set m := (Q ∩ A).max' hQA
  have hsup : (Q ∩ A).sup' hQA (fun i ↦ sliceCumShare r Q (i.1 + 1)) =
      sliceCumShare r Q (m.1 + 1) :=
    le_antisymm (Finset.sup'_le hQA _ fun i hi ↦
        sliceCumShare_mono hr (Nat.add_le_add_right (Finset.le_max' _ i hi) 1))
      (Finset.le_sup' (fun i : Fin n ↦ sliceCumShare r Q (i.1 + 1)) (Finset.max'_mem _ hQA))
  rw [hsup, sliceCumShare_def, sliceCumRevenue_def, sliceAShare_def,
    ← inter_eq_filter_lt_succ_max' hdown hQA]

/-- Eq. (3) characterization via maximum within-slice cumulative share. -/
theorem sup'_sliceCumShare_lt_iff_isSliceUnderRepresented {n : ℕ} {r : Fin n → ℝ}
    {Q A : Finset (Fin n)} {ta : ℝ} (hr : ∀ i ∈ Q, 0 ≤ r i) (hRQ : 0 < sliceRevenue r Q)
    (hdown : ∀ i ∈ Q, ∀ j ∈ Q, i ≤ j → j ∈ A → i ∈ A) (hQA : (Q ∩ A).Nonempty) :
    (Q ∩ A).sup' hQA (fun i ↦ sliceCumShare r Q (i.1 + 1)) < ta ↔
      IsSliceUnderRepresented r Q A ta := by
  rw [sup'_sliceCumShare_eq_sliceAShare hr hdown hQA, isSliceUnderRepresented_iff_div hRQ]

/-! ### Part 3: Stage-1 Multi-Pass Guarantees (Unconditional & Gated) -/

/-- Stage-1 unconditional cumulative class-`A` set across `(slice, threshold)` passes. -/
noncomputable def multiPassASet {n : ℕ} (r : Fin n → ℝ) (passes : List (Finset (Fin n) × ℝ)) :
    Finset (Fin n) :=
  passes.foldl (fun acc p ↦ acc ∪ sliceAClassSet r p.1 p.2) ∅

/-- Definitional unfolding of `multiPassASet`. -/
theorem multiPassASet_def {n : ℕ} (r : Fin n → ℝ) (passes : List (Finset (Fin n) × ℝ)) :
    multiPassASet r passes =
      passes.foldl (fun acc p ↦ acc ∪ sliceAClassSet r p.1 p.2) ∅ := by rfl

@[simp] theorem multiPassASet_nil {n : ℕ} (r : Fin n → ℝ) : multiPassASet r [] = ∅ := by rfl

private theorem foldl_union_eq {n : ℕ} (r : Fin n → ℝ) (init : Finset (Fin n))
    (passes : List (Finset (Fin n) × ℝ)) :
    passes.foldl (fun acc p ↦ acc ∪ sliceAClassSet r p.1 p.2) init =
      init ∪ multiPassASet r passes := by
  induction passes generalizing init with
  | nil => simp [multiPassASet_def]
  | cons p ps ih =>
    simp only [multiPassASet_def, List.foldl_cons, Finset.empty_union]
    rw [ih (init ∪ sliceAClassSet r p.1 p.2), ih (sliceAClassSet r p.1 p.2), Finset.union_assoc]

/-- Adding a pass at the front unites its class-`A` set with the remaining passes. -/
theorem multiPassASet_cons {n : ℕ} (r : Fin n → ℝ) (p : Finset (Fin n) × ℝ)
    (passes : List (Finset (Fin n) × ℝ)) :
    multiPassASet r (p :: passes) = sliceAClassSet r p.1 p.2 ∪ multiPassASet r passes := by
  rw [multiPassASet_def, List.foldl_cons, Finset.empty_union, foldl_union_eq]

/-- Appending a pass at the end unites its class-`A` set with preceding passes. -/
theorem multiPassASet_concat {n : ℕ} (r : Fin n → ℝ) (passes : List (Finset (Fin n) × ℝ))
    (p : Finset (Fin n) × ℝ) :
    multiPassASet r (passes ++ [p]) = multiPassASet r passes ∪ sliceAClassSet r p.1 p.2 := by
  rw [multiPassASet_def, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

/-- Every pass `(Q, ta) ∈ passes` contributes `sliceAClassSet r Q ta` to `multiPassASet`. -/
theorem subset_multiPassASet_of_mem {n : ℕ} (r : Fin n → ℝ) {passes : List (Finset (Fin n) × ℝ)}
    {Q : Finset (Fin n)} {ta : ℝ} (hp : (Q, ta) ∈ passes) :
    sliceAClassSet r Q ta ⊆ multiPassASet r passes := by
  induction passes with
  | nil => cases hp
  | cons q qs ih =>
    rw [multiPassASet_cons]; rcases List.mem_cons.mp hp with rfl | hm
    · exact Finset.subset_union_left
    · exact (ih hm).trans Finset.subset_union_right

/-- Single-slice class-`A` share lower bound recalled from `Optimization.sum_sliceTierASet_ge`. -/
theorem sliceAShare_sliceAClassSet_ge {n : ℕ} {r : Fin n → ℝ} {Q : Finset (Fin n)} {ta : ℝ}
    (hr : ∀ i ∈ Q, 0 ≤ r i) (hRQ : 0 < sliceRevenue r Q) (hta : ta ≤ 1) :
    ta ≤ sliceAShare r Q (sliceAClassSet r Q ta) := by
  rw [sliceAShare_def, Finset.inter_eq_right.mpr (sliceAClassSet_subset r Q ta), le_div_iff₀ hRQ]
  exact Optimization.sum_sliceTierASet_ge r hr hta

/-- Guarantee 1 (Share form): every pass `(Q, ta) ∈ passes` achieves share at least `ta`. -/
theorem sliceAShare_ge_of_mem_passes {n : ℕ} {r : Fin n → ℝ}
    {passes : List (Finset (Fin n) × ℝ)} {Q : Finset (Fin n)} {ta : ℝ}
    (hmem : (Q, ta) ∈ passes) (hr : ∀ i ∈ Q, 0 ≤ r i) (hRQ : 0 < sliceRevenue r Q)
    (hta : ta ≤ 1) : ta ≤ sliceAShare r Q (multiPassASet r passes) :=
  (sliceAShare_sliceAClassSet_ge hr hRQ hta).trans
    (sliceAShare_mono hr (subset_multiPassASet_of_mem r hmem))

/-- Guarantee 1 (Under-representation form): no pass `(Q, ta) ∈ passes` remains under-represented.
-/
theorem not_isSliceUnderRepresented_multiPassASet {n : ℕ} {r : Fin n → ℝ}
    {passes : List (Finset (Fin n) × ℝ)} {Q : Finset (Fin n)} {ta : ℝ}
    (hmem : (Q, ta) ∈ passes) (hr : ∀ i ∈ Q, 0 ≤ r i) (hta : ta ≤ 1) :
    ¬ IsSliceUnderRepresented r Q (multiPassASet r passes) ta :=
  Optimization.not_isSliceUnderRepresented_of_subset r hr hta (subset_multiPassASet_of_mem r hmem)

/-- Guarantee 2 (Over-represented slice invariance for `sliceAClassSet`). -/
theorem overRepresented_slice_no_additional_classA {n : ℕ} {r : Fin n → ℝ} {Q A : Finset (Fin n)}
    {ta : ℝ} (hdown : ∀ i ∈ Q, ∀ j ∈ Q, i ≤ j → j ∈ A → i ∈ A) (hr : ∀ i ∈ Q, 0 < r i)
    (hover : ta ≤ sliceAShare r Q A) :
    sliceAClassSet r Q ta ⊆ A ∧ A ∪ sliceAClassSet r Q ta = A := by
  have hsub : sliceAClassSet r Q ta ⊆ A := by
    intro i hi; rcases (mem_sliceAClassSet_iff r Q ta i).mp hi with ⟨hiQ, hlt⟩
    have hRQ : 0 < sliceRevenue r Q := sliceRevenue_pos_of_pos ⟨i, hiQ⟩ hr
    by_contra hiA
    have hsub_inter : Q ∩ A ⊆ Q.filter (fun j : Fin n ↦ (j : ℕ) < i.1) := by
      intro j hj; rcases Finset.mem_inter.mp hj with ⟨hjQ, hjA⟩
      refine Finset.mem_filter.mpr ⟨hjQ, ?_⟩
      by_contra hge; push Not at hge; exact hiA (hdown i hiQ j hjQ (Fin.mk_le_mk.mpr hge) hjA)
    have hshare_le : sliceAShare r Q A ≤ sliceCumShare r Q i.1 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub_inter
        fun j hj _ ↦ le_of_lt (hr j (Finset.mem_filter.mp hj).1)) (le_of_lt hRQ)
    linarith
  exact ⟨hsub, Finset.union_eq_left.mpr hsub⟩

/-- Guarantee 3 (Strict expansion on under-represented slices). -/
theorem underRepresented_slice_adds_classA {n : ℕ} {r : Fin n → ℝ} {Q A : Finset (Fin n)} {ta : ℝ}
    (hQ : Q.Nonempty) (hr : ∀ i ∈ Q, 0 < r i) (hta : ta ≤ 1)
    (hunder : IsSliceUnderRepresented r Q A ta) :
    (sliceAClassSet r Q ta \ A).Nonempty ∧ A ⊂ A ∪ sliceAClassSet r Q ta := by
  have hr0 : ∀ i ∈ Q, 0 ≤ r i := fun i hi ↦ le_of_lt (hr i hi)
  have hRQ : 0 < sliceRevenue r Q := sliceRevenue_pos_of_pos hQ hr
  have hge := sliceAShare_sliceAClassSet_ge hr0 hRQ hta
  have hunder_div := (isSliceUnderRepresented_iff_div hRQ).mp hunder
  obtain ⟨i, hiS, hiA⟩ := Finset.not_subset.mp fun hsub ↦
    not_lt_of_ge (hge.trans (sliceAShare_mono hr0 hsub)) hunder_div
  exact ⟨⟨i, Finset.mem_sdiff.mpr ⟨hiS, hiA⟩⟩,
    (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
      ⟨i, Finset.mem_union_right A hiS, hiA⟩⟩

/-- Under-representation-gated single pass over `P`, recalled from `Optimization`. -/
public noncomputable abbrev partitionTierAPass {n : ℕ} (r : Fin n → ℝ) (ta : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (T : Finset (Fin n)) : Finset (Fin n) :=
  Optimization.partitionTierAPass r ta P T

/-- Membership characterization for `partitionTierAPass`. -/
theorem mem_partitionTierAPass_iff {n : ℕ} (r : Fin n → ℝ) (ta : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (T : Finset (Fin n)) (i : Fin n) :
    i ∈ partitionTierAPass r ta P T ↔
      i ∈ T ∨ ∃ S ∈ P.parts, IsSliceUnderRepresented r S T ta ∧ i ∈ sliceAClassSet r S ta :=
  Optimization.mem_partitionTierAPass_iff r ta P T i

/-- `partitionTierAPass` is inflationary. -/
theorem subset_partitionTierAPass {n : ℕ} (r : Fin n → ℝ) (ta : ℝ)
    (P : Finpartition (Finset.univ : Finset (Fin n))) (T : Finset (Fin n)) :
    T ⊆ partitionTierAPass r ta P T := Optimization.subset_partitionTierAPass r ta P T

/-- A single gated pass over `P` eliminates under-representation on every block `S ∈ P.parts`. -/
theorem not_isSliceUnderRepresented_partitionTierAPass {n : ℕ} (r : Fin n → ℝ) {ta : ℝ}
    (hw : ∀ i, 0 ≤ r i) (hta : ta ≤ 1) (T : Finset (Fin n))
    {P : Finpartition (Finset.univ : Finset (Fin n))} {S : Finset (Fin n)} (hS : S ∈ P.parts) :
    ¬ IsSliceUnderRepresented r S (partitionTierAPass r ta P T) ta :=
  Optimization.not_isSliceUnderRepresented_partitionTierAPass r hw hta T hS

/-- Adequately represented slices receive no new items in `partitionTierAPass`. -/
theorem tierA_inter_slice_eq_of_not_underRepresented {n : ℕ} (r : Fin n → ℝ) (ta : ℝ)
    (T : Finset (Fin n)) {P : Finpartition (Finset.univ : Finset (Fin n))}
    {S : Finset (Fin n)} (hS : S ∈ P.parts) (hnot : ¬ IsSliceUnderRepresented r S T ta) :
    partitionTierAPass r ta P T ∩ S = T ∩ S :=
  Optimization.tierA_inter_slice_eq_of_not_underRepresented r ta T hS hnot

/-- Gated sequential multi-pass stratification across `Ps`, recalled from `Optimization`. -/
public noncomputable abbrev multiPassTierASet {n : ℕ} (r : Fin n → ℝ) (ta : ℝ)
    (T₀ : Finset (Fin n)) (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    Finset (Fin n) :=
  Optimization.multiPassTierASet r ta T₀ Ps

/-- Definitional unfolding of `multiPassTierASet`. -/
theorem multiPassTierASet_def {n : ℕ} (r : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n))
    (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    multiPassTierASet r ta T₀ Ps = Ps.foldl (fun T P ↦ partitionTierAPass r ta P T) T₀ :=
  Optimization.multiPassTierASet_def r ta T₀ Ps

theorem multiPassTierASet_nil {n : ℕ} (r : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n)) :
    multiPassTierASet r ta T₀ [] = T₀ := Optimization.multiPassTierASet_nil r ta T₀

theorem multiPassTierASet_cons {n : ℕ} (r : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n))
    (P : Finpartition (Finset.univ : Finset (Fin n)))
    (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    multiPassTierASet r ta T₀ (P :: Ps) =
      multiPassTierASet r ta (partitionTierAPass r ta P T₀) Ps :=
  Optimization.multiPassTierASet_cons r ta T₀ P Ps

/-- Concatenation law for `multiPassTierASet`. -/
theorem multiPassTierASet_append {n : ℕ} (r : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n))
    (Ps₁ Ps₂ : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    multiPassTierASet r ta T₀ (Ps₁ ++ Ps₂) =
      multiPassTierASet r ta (multiPassTierASet r ta T₀ Ps₁) Ps₂ :=
  Optimization.multiPassTierASet_append r ta T₀ Ps₁ Ps₂

/-- `multiPassTierASet` always contains its initial class-`A` set `T₀`. -/
theorem subset_multiPassTierASet {n : ℕ} (r : Fin n → ℝ) (ta : ℝ) (T₀ : Finset (Fin n))
    (Ps : List (Finpartition (Finset.univ : Finset (Fin n)))) :
    T₀ ⊆ multiPassTierASet r ta T₀ Ps := Optimization.subset_multiPassTierASet r ta T₀ Ps

/-- No block of any visited partition remains under-represented after `multiPassTierASet`. -/
theorem not_isSliceUnderRepresented_multiPassTierASet {n : ℕ} (r : Fin n → ℝ) {ta : ℝ}
    (hw : ∀ i, 0 ≤ r i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    {Ps : List (Finpartition (Finset.univ : Finset (Fin n)))}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ Ps)
    {S : Finset (Fin n)} (hS : S ∈ P.parts) :
    ¬ IsSliceUnderRepresented r S (multiPassTierASet r ta T₀ Ps) ta :=
  Optimization.not_isSliceUnderRepresented_multiPassTierASet r hw hta T₀ hP hS

/-- Specialization of `not_isSliceUnderRepresented_multiPassTierASet` to kernel partitions. -/
theorem not_isSliceUnderRepresented_multiPassTierASet_ker {n : ℕ} {α : Type*} [DecidableEq α]
    (r : Fin n → ℝ) {ta : ℝ} (hw : ∀ i, 0 ≤ r i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    {dims : List (Fin n → α)} {dim : Fin n → α} (hdim : dim ∈ dims)
    {S : Finset (Fin n)} (hS : S ∈ (Finpartition.ker dim).parts) :
    ¬ IsSliceUnderRepresented r S (multiPassTierASet r ta T₀ (dims.map Finpartition.ker)) ta :=
  Optimization.not_isSliceUnderRepresented_multiPassTierASet_ker r hw hta T₀ hdim hS

/-- Strict growth on any slice under-represented by `T₀` before `multiPassTierASet`. -/
theorem tierA_inter_slice_ssubset_of_underRepresented {n : ℕ} (r : Fin n → ℝ) {ta : ℝ}
    (hw : ∀ i, 0 ≤ r i) (hta : ta ≤ 1) (T₀ : Finset (Fin n))
    {Ps : List (Finpartition (Finset.univ : Finset (Fin n)))}
    {P : Finpartition (Finset.univ : Finset (Fin n))} (hP : P ∈ Ps)
    {S : Finset (Fin n)} (hS : S ∈ P.parts) (hunder : IsSliceUnderRepresented r S T₀ ta) :
    T₀ ∩ S ⊂ multiPassTierASet r ta T₀ Ps ∩ S :=
  Optimization.tierA_inter_slice_ssubset_of_underRepresented r hw hta T₀ hP hS hunder

end Papers.arxiv_2106_02917

end
