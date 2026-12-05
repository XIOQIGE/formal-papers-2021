module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachel Domagalski, Jinting Liang, Quinn
   Minnich, Bruce E. Sagan, Jamie Schmidt, Alexander Sietsema, "Pinnacle set properties",
   arXiv:2105.10388, https://arxiv.org/abs/2105.10388, DOI:
   https://doi.org/10.1016/j.disc.2022.112882. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BoundedWeakComposition
public import Papers.arxiv_2105_10388.CyclicDales

/-!
# Weak Composition Statistics and Dale Rank Fibers

Weak-composition encodings `C(d)` and `C'(d)` of master dale subsets `B ⊆ D` and higher dale
subsets `B ⊆ D' = D \ {1_l, 1_r}`, composition parameters `r_j`, `b_i`, `o`, and `2 ⊕ α`, exact
bridges to `daleSubRank` and `daleCountGe`, and `2^o` fiber counts under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_10388.daleWeakCompositions`,
  `Papers.arxiv_2105_10388.card_daleWeakCompositions_le`,
  `Papers.arxiv_2105_10388.daleOrderCompositions`,
  `Papers.arxiv_2105_10388.daleOrderCompositions_eq_boundedWeakCompositions`.
- `Papers.arxiv_2105_10388.daleToComp`, `Papers.arxiv_2105_10388.daleToComp_le_two`,
  `Papers.arxiv_2105_10388.sum_daleToComp`,
  `Papers.arxiv_2105_10388.daleToComp_mem_daleWeakCompositions`.
- `Papers.arxiv_2105_10388.compRank`, `Papers.arxiv_2105_10388.compCountGe`,
  `Papers.arxiv_2105_10388.compOnes`, `Papers.arxiv_2105_10388.prependTwo`.
- `Papers.arxiv_2105_10388.compRank_daleToComp`,
  `Papers.arxiv_2105_10388.compCountGe_daleToComp`,
  `Papers.arxiv_2105_10388.card_daleToComp_fiber`,
  `Papers.arxiv_2105_10388.sum_daleWeakCompositions_fiber`.
- `Papers.arxiv_2105_10388.daleHigherSet`, `Papers.arxiv_2105_10388.daleHigherToComp`,
  `Papers.arxiv_2105_10388.daleHigherToComp_mem`,
  `Papers.arxiv_2105_10388.card_daleHigherToComp_fiber`,
  `Papers.arxiv_2105_10388.sum_daleOrderCompositions_fiber`,
  `Papers.arxiv_2105_10388.daleSubRank_eq_compRank_add_one`,
  `Papers.arxiv_2105_10388.daleSubRank_union_eq_compRank_prependTwo`,
  `Papers.arxiv_2105_10388.daleSubRank_eq_compRank_prependTwo_add_two`,
  `Papers.arxiv_2105_10388.daleToComp_daleRankSet_figure_two`.

## Source correspondence

`main.tex` (``):
- Weak compositions `C(d)`, parameters `r_j`, `b_i`, `o`, and `2^o` fibers (Section 4, lines
  1250–1347, ``, ``): `daleWeakCompositions`,
  `card_daleWeakCompositions_le`, `daleToComp`, `compRank`, `compCountGe`, `compOnes`,
  `compRank_daleToComp`, `compCountGe_daleToComp`, `card_daleToComp_fiber`,
  `sum_daleWeakCompositions_fiber`, `daleToComp_daleRankSet_figure_two`.
- Higher dale set `D'`, compositions `C'(d)`, `2 ⊕ α`, and `2^o` fibers (Section 4, lines
  1490–1515, ``): `daleOrderCompositions`, `prependTwo`, `daleHigherSet`,
  `daleHigherToComp`, `daleHigherToComp_mem`, `card_daleHigherToComp_fiber`,
  `sum_daleOrderCompositions_fiber`, `daleSubRank_eq_compRank_add_one`,
  `daleSubRank_union_eq_compRank_prependTwo`, `daleSubRank_eq_compRank_prependTwo_add_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

open Combinatorics

/-! ### Weak composition sets `C(d)` and `C'(d)` -/

/-- The finite set `C(d)` of weak compositions `α : Fin d → ℕ` with coordinatewise parts at most `2`
and total sum `∑ i, α i ≤ d`. -/
def daleWeakCompositions (d : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range 3).filter fun α ↦ ∑ i, α i ≤ d

theorem daleWeakCompositions_def (d : ℕ) :
    daleWeakCompositions d =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range 3).filter fun α ↦ ∑ i, α i ≤ d := rfl

@[simp, grind =]
theorem mem_daleWeakCompositions_iff {d : ℕ} {α : Fin d → ℕ} :
    α ∈ daleWeakCompositions d ↔ (∀ i, α i ≤ 2) ∧ ∑ i, α i ≤ d := by
  simp [daleWeakCompositions_def, Nat.lt_succ_iff]

/-- The number of weak compositions in `C(d)` is at most `3 ^ d`. -/
theorem card_daleWeakCompositions_le (d : ℕ) : (daleWeakCompositions d).card ≤ 3 ^ d := by
  refine (Finset.card_filter_le _ _).trans_eq ?_; simp [Fintype.card_piFinset]

/-- The finite set `C'(d)` of weak compositions `α : Fin (d - 1) → ℕ` with coordinatewise parts at
most `2` and total sum `∑ i, α i = d - 1`. -/
def daleOrderCompositions (d : ℕ) : Finset (Fin (d - 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.range 3).filter fun α ↦ ∑ i, α i = d - 1

theorem daleOrderCompositions_def (d : ℕ) :
    daleOrderCompositions d = (Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.range 3).filter
      fun α ↦ ∑ i, α i = d - 1 := rfl

@[simp, grind =]
theorem mem_daleOrderCompositions_iff {d : ℕ} {α : Fin (d - 1) → ℕ} :
    α ∈ daleOrderCompositions d ↔ (∀ i, α i ≤ 2) ∧ ∑ i, α i = d - 1 := by
  simp [daleOrderCompositions_def, Nat.lt_succ_iff]

/-- Identification of `daleOrderCompositions d` with `boundedWeakCompositions` of `d - 1` under the
constant capacity profile `2`. -/
theorem daleOrderCompositions_eq_boundedWeakCompositions (d : ℕ) :
    daleOrderCompositions d = boundedWeakCompositions (fun _ : Fin (d - 1) ↦ 2) (d - 1) := by
  rw [daleOrderCompositions_def, boundedWeakCompositions_def]

/-! ### Composition parameters (`daleToComp`, `r_j`, `b_i`, `o`, `2 ⊕ α`) -/

private def daleRankPair {d : ℕ} (i : Fin d) : Finset (DaleElem d) := {⟨i, .left⟩, ⟨i, .right⟩}

private lemma mem_daleRankPair_iff {d : ℕ} (i : Fin d) (x : DaleElem d) :
    x ∈ daleRankPair i ↔ x.rank = i := by
  simp only [daleRankPair, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨by rintro (rfl | rfl) <;> rfl, fun hr ↦ ?_⟩
  cases hs : x.side
  · exact Or.inl (DaleElem.ext hr hs)
  · exact Or.inr (DaleElem.ext hr hs)

private lemma card_daleRankPair {d : ℕ} (i : Fin d) : (daleRankPair i).card = 2 :=
  Finset.card_pair fun h ↦ absurd (congrArg DaleElem.side h) (by simp)

/-- The weak composition `α : Fin d → ℕ` associated to `B ⊆ D`, where `daleToComp B i` counts the
elements of `B` with 0-based rank `i`. -/
def daleToComp {d : ℕ} (B : Finset (DaleElem d)) : Fin d → ℕ := fun i ↦ #{x ∈ B | x.rank = i}

theorem daleToComp_def {d : ℕ} (B : Finset (DaleElem d)) :
    daleToComp B = fun i ↦ #{x ∈ B | x.rank = i} := rfl

theorem daleToComp_apply {d : ℕ} (B : Finset (DaleElem d)) (i : Fin d) :
    daleToComp B i = #{x ∈ B | x.rank = i} := rfl

@[simp, grind =]
theorem daleToComp_empty (d : ℕ) : daleToComp (∅ : Finset (DaleElem d)) = 0 := by
  ext i; simp [daleToComp_apply]

/-- Every part `daleToComp B i` of the weak composition of `B ⊆ D` is at most `2`. -/
theorem daleToComp_le_two {d : ℕ} (B : Finset (DaleElem d)) (i : Fin d) : daleToComp B i ≤ 2 := by
  rw [daleToComp_apply, ← card_daleRankPair i]
  exact Finset.card_le_card fun x hx ↦ (mem_daleRankPair_iff i x).mpr (Finset.mem_filter.mp hx).2

private lemma sum_daleToComp_filter {d : ℕ} (B : Finset (DaleElem d))
    (P : Fin d → Prop) [DecidablePred P] :
    ∑ m ∈ Finset.univ.filter P, daleToComp B m = #{x ∈ B | P x.rank} := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := DaleElem.rank) (t := Finset.univ.filter P)
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)]
  refine Finset.sum_congr rfl fun m hm ↦ congrArg Finset.card (Finset.ext fun x ↦ ?_)
  have hmP : P m := (Finset.mem_filter.mp hm).2
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨hxB, _⟩, hxm⟩ ↦ ⟨hxB, hxm⟩, fun ⟨hxB, hxm⟩ ↦ ⟨⟨hxB, hxm ▸ hmP⟩, hxm⟩⟩

/-- The sum of parts of `daleToComp B` equals the cardinality `B.card`. -/
@[simp, grind =]
theorem sum_daleToComp {d : ℕ} (B : Finset (DaleElem d)) : ∑ i, daleToComp B i = B.card := by
  simpa using sum_daleToComp_filter B (fun _ ↦ True)

/-- Whenever `B.card ≤ d`, the composition `daleToComp B` belongs to `daleWeakCompositions d`. -/
theorem daleToComp_mem_daleWeakCompositions {d : ℕ} {B : Finset (DaleElem d)} (hB : B.card ≤ d) :
    daleToComp B ∈ daleWeakCompositions d :=
  mem_daleWeakCompositions_iff.mpr ⟨daleToComp_le_two B, (sum_daleToComp B).trans_le hB⟩

/-- The 1-based ordered rank `r_j = \min \{ m ∈ {1, …, k} \mid j ≤ ∑_{i < m} α_i \}` of a weak
composition `α : Fin k → ℕ` for `1 ≤ j ≤ ∑ i, α i`, and `0` outside that range. -/
def compRank {k : ℕ} (α : Fin k → ℕ) (j : ℕ) : ℕ :=
  if h : 1 ≤ j ∧ j ≤ ∑ i, α i then
    ((Finset.Icc 1 k).filter
      (fun m ↦ j ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m), α i)).min'
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨by by_contra hk; simp [Nat.eq_zero_of_not_pos hk] at h; omega, le_rfl⟩,
        by simpa [Fin.isLt] using h.2⟩⟩
  else 0

theorem compRank_def {k : ℕ} (α : Fin k → ℕ) (j : ℕ) :
    compRank α j =
      if h : 1 ≤ j ∧ j ≤ ∑ i, α i then
        ((Finset.Icc 1 k).filter
          (fun m ↦ j ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m), α i)).min'
          ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨by by_contra hk; simp [Nat.eq_zero_of_not_pos hk] at h; omega, le_rfl⟩,
            by simpa [Fin.isLt] using h.2⟩⟩
      else 0 := rfl

@[simp, grind =]
theorem compRank_zero {k : ℕ} (α : Fin k → ℕ) : compRank α 0 = 0 := by simp [compRank_def]

/-- Outside `j ≤ ∑ i, α i`, `compRank α j` evaluates to `0`. -/
theorem compRank_eq_zero_of_gt {k : ℕ} (α : Fin k → ℕ) {j : ℕ} (hj : ∑ i, α i < j) :
    compRank α j = 0 := by
  have hnot : ¬ (1 ≤ j ∧ j ≤ ∑ i, α i) := by omega
  simp [compRank_def, hnot]

/-- For `1 ≤ j ≤ ∑ i, α i`, `compRank α j` lies in `[1, k]`. -/
theorem compRank_bounds {k : ℕ} (α : Fin k → ℕ) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ ∑ i, α i) :
    1 ≤ compRank α j ∧ compRank α j ≤ k := by
  have hmem : compRank α j ∈ (Finset.Icc 1 k).filter
      (fun m ↦ j ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m), α i) := by
    simp only [compRank_def, hj₁, hj₂, and_self, ↓reduceDIte]; exact Finset.min'_mem _ _
  exact Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1

/-- Galois characterization of `compRank α j` for `1 ≤ j ≤ ∑ i, α i`: `compRank α j ≤ m` holds if
and only if `j` is at most the `m`-prefix sum of `α`. -/
theorem compRank_le_iff {k : ℕ} (α : Fin k → ℕ) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ ∑ i, α i)
    (m : ℕ) :
    compRank α j ≤ m ↔ j ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m), α i := by
  have hmem : compRank α j ∈ (Finset.Icc 1 k).filter
      (fun m' ↦ j ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m'), α i) := by
    simp only [compRank_def, hj₁, hj₂, and_self, ↓reduceDIte]; exact Finset.min'_mem _ _
  obtain ⟨hIcc, hspec⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hge1, hlek⟩ := Finset.mem_Icc.mp hIcc
  refine ⟨fun hle ↦ hspec.trans (Finset.sum_le_sum_of_subset fun i hi ↦ ?_), fun hsum ↦ ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  · rcases eq_or_ne m 0 with rfl | hm0
    · simp at hsum; omega
    · by_cases hmk : m ≤ k
      · simp only [compRank_def, hj₁, hj₂, and_self, ↓reduceDIte]
        exact Finset.min'_le _ m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmk⟩, hsum⟩)
      · omega

private lemma compRank_finCongr {k₁ k₂ : ℕ} (h : k₁ = k₂) (α : Fin k₂ → ℕ) (j : ℕ) :
    compRank (α ∘ finCongr h) j = compRank α j := by subst h; rfl

private lemma sum_cases_filter_lt {k : ℕ} (c : ℕ) (α : Fin k → ℕ) (m : ℕ) :
    ∑ idx ∈ Finset.univ.filter (fun idx : Fin (k + 1) ↦ idx.val < m + 1), Fin.cases c α idx =
      c + ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m), α i := by
  have hfilt : Finset.univ.filter (fun idx : Fin (k + 1) ↦ idx.val < m + 1) =
      insert 0 ((Finset.univ.filter (fun i : Fin k ↦ i.val < m)).map
        ⟨Fin.succ, Fin.succ_injective _⟩) := by
    ext idx; refine Fin.cases (by simp) (fun i ↦ by simp) idx
  rw [hfilt, Finset.sum_insert (by simp), Finset.sum_map]; simp

private lemma compRank_cases_add {k : ℕ} (c : ℕ) (α : Fin k → ℕ) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ ∑ i, α i) :
    compRank (Fin.cases c α) (j + c) = compRank α j + 1 := by
  have hsum : ∑ idx : Fin (k + 1), Fin.cases c α idx = c + ∑ i, α i := by
    rw [Fin.sum_univ_succ, Fin.cases_zero]; simp
  have hjc₁ : 1 ≤ j + c := by omega
  have hjc₂ : j + c ≤ ∑ idx : Fin (k + 1), Fin.cases c α idx := by omega
  apply le_antisymm
  · rw [compRank_le_iff (Fin.cases c α) hjc₁ hjc₂ (compRank α j + 1), sum_cases_filter_lt]
    have := (compRank_le_iff α hj₁ hj₂ (compRank α j)).mp le_rfl; omega
  · have hnot : ¬ compRank (Fin.cases c α) (j + c) ≤ compRank α j := by
      rw [compRank_le_iff (Fin.cases c α) hjc₁ hjc₂ (compRank α j)]
      rcases eq_or_ne (compRank α j) 0 with h0 | hne0
      · have := (compRank_bounds α hj₁ hj₂).1; omega
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne0
        rw [hm, sum_cases_filter_lt]
        have hnot' : ¬ compRank α j ≤ m := by omega
        rw [compRank_le_iff α hj₁ hj₂ m] at hnot'; omega
    omega

/-- The tail sum `b_i = α_i + α_{i+1} + … + α_k` of a weak composition `α : Fin k → ℕ` from 1-based
index `i` upward. -/
def compCountGe {k : ℕ} (α : Fin k → ℕ) (i : ℕ) : ℕ :=
  ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m.val + 1), α m

theorem compCountGe_def {k : ℕ} (α : Fin k → ℕ) (i : ℕ) :
    compCountGe α i = ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i ≤ m.val + 1), α m := rfl

@[simp, grind =]
theorem compCountGe_zero {k : ℕ} (α : Fin k → ℕ) : compCountGe α 0 = ∑ m, α m := by
  simp [compCountGe_def]

@[simp, grind =]
theorem compCountGe_one {k : ℕ} (α : Fin k → ℕ) : compCountGe α 1 = ∑ m, α m := by
  rw [compCountGe_def, Finset.filter_true_of_mem]; intro m _; omega

@[simp, grind =]
theorem compCountGe_add_one {k : ℕ} (α : Fin k → ℕ) : compCountGe α (k + 1) = 0 := by
  rw [compCountGe_def, Finset.filter_eq_empty_iff.mpr, Finset.sum_empty]
  intro m _; have := m.isLt; omega

/-- Number `o` of coordinates of `α : Fin k → ℕ` equal to `1`. -/
def compOnes {k : ℕ} (α : Fin k → ℕ) : ℕ := #{i : Fin k | α i = 1}

theorem compOnes_def {k : ℕ} (α : Fin k → ℕ) : compOnes α = #{i : Fin k | α i = 1} := rfl

@[simp, grind =]
theorem compOnes_zero (k : ℕ) : compOnes (0 : Fin k → ℕ) = 0 := by simp [compOnes_def]

private lemma compOnes_finCongr {k₁ k₂ : ℕ} (h : k₁ = k₂) (α : Fin k₂ → ℕ) :
    compOnes (α ∘ finCongr h) = compOnes α := by subst h; rfl

private lemma compOnes_cases_of_ne_one {k c : ℕ} (hc : c ≠ 1) (α : Fin k → ℕ) :
    compOnes (Fin.cases c α) = compOnes α := by
  have hfilt : Finset.univ.filter (fun idx : Fin (k + 1) ↦ Fin.cases c α idx = 1) =
      (Finset.univ.filter (fun i : Fin k ↦ α i = 1)).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
    ext idx; refine Fin.cases (by simp [hc]) (fun i ↦ by simp) idx
  rw [compOnes_def, compOnes_def, hfilt, Finset.card_map]

/-- Prepending a leading part `2` to `α : Fin k → ℕ`, forming `2 ⊕ α : Fin (k + 1) → ℕ`. -/
def prependTwo {k : ℕ} (α : Fin k → ℕ) : Fin (k + 1) → ℕ := Fin.cases 2 α

theorem prependTwo_def {k : ℕ} (α : Fin k → ℕ) : prependTwo α = Fin.cases 2 α := rfl

@[simp, grind =]
theorem prependTwo_zero {k : ℕ} (α : Fin k → ℕ) : prependTwo α 0 = 2 := rfl

@[simp, grind =]
theorem prependTwo_succ {k : ℕ} (α : Fin k → ℕ) (i : Fin k) : prependTwo α i.succ = α i := by
  simp [prependTwo_def]

@[simp, grind =]
theorem sum_prependTwo {k : ℕ} (α : Fin k → ℕ) : ∑ i, prependTwo α i = 2 + ∑ i, α i := by
  rw [Fin.sum_univ_succ, prependTwo_zero]; simp

@[simp, grind =]
theorem compOnes_prependTwo {k : ℕ} (α : Fin k → ℕ) : compOnes (prependTwo α) = compOnes α :=
  compOnes_cases_of_ne_one (by decide) α

/-- Shifting index by `2` in `compRank (prependTwo α)` increments `compRank α` by `1` throughout
`1 ≤ j ≤ ∑ i, α i`. -/
theorem compRank_prependTwo_add_two_of_le {k : ℕ} (α : Fin k → ℕ) {j : ℕ}
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ ∑ i, α i) :
    compRank (prependTwo α) (j + 2) = compRank α j + 1 :=
  compRank_cases_add 2 α hj₁ hj₂

/-! ### Exact parameter bridges and `2^o` fiber counts over `C(d)` -/

/-- The ordered composition rank `compRank (daleToComp B) j` agrees with `daleSubRank B j` for every
subset `B ⊆ D` and every `j : ℕ`. -/
theorem compRank_daleToComp {d : ℕ} (B : Finset (DaleElem d)) (j : ℕ) :
    compRank (daleToComp B) j = daleSubRank B j := by
  by_cases hj : 1 ≤ j ∧ j ≤ B.card
  · obtain ⟨hj₁, hj₂⟩ := hj
    have hsum : j ≤ ∑ i, daleToComp B i := by rwa [sum_daleToComp]
    let e := B.orderEmbOfFin rfl
    let idx : Fin B.card := ⟨j - 1, by omega⟩
    let r : Fin d := (e idx).rank
    rw [show daleSubRank B j = r.val + 1 by simp [daleSubRank_def, hj₁, hj₂, e, idx, r]]
    apply le_antisymm
    · rw [compRank_le_iff (daleToComp B) hj₁ hsum (r.val + 1), sum_daleToComp_filter]
      let S : Finset (Fin B.card) := Finset.univ.filter (fun k : Fin B.card ↦ k.val < j)
      have hScard : S.card = j := by
        rw [Finset.card_bij (s := S) (t := Finset.range j) (fun k _ ↦ k.val)
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩),
          Finset.card_range]
      rw [← hScard, ← Finset.card_map e.toEmbedding]
      refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx
      have hkle : k ≤ idx :=
        Fin.le_iff_val_le_val.mpr (by have := (Finset.mem_filter.mp hk).2; dsimp [idx]; omega)
      have hrle : (e k).rank ≤ r := DaleElem.rank_mono (e.monotone hkle)
      exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem B rfl k,
        Nat.lt_succ_of_le (Fin.le_iff_val_le_val.mp hrle)⟩
    · have hnot : ¬ compRank (daleToComp B) j ≤ r.val := by
        rw [compRank_le_iff (daleToComp B) hj₁ hsum r.val, sum_daleToComp_filter]; push Not
        have hle_pred : #{x ∈ B | x.rank.val < r.val} ≤ (Finset.range (j - 1)).card := by
          refine Finset.card_le_card_of_injOn
            (fun x ↦ if hxB : x ∈ B then ((B.orderIsoOfFin rfl).symm ⟨x, hxB⟩).val else 0)
            (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
          · obtain ⟨hxB, hxr⟩ := Finset.mem_filter.mp hx
            simp only [hxB, ↓reduceDIte, Finset.mem_coe, Finset.mem_range]
            let k := (B.orderIsoOfFin rfl).symm ⟨x, hxB⟩
            have hxk : e k = x := congrArg Subtype.val ((B.orderIsoOfFin rfl).apply_symm_apply _)
            exact e.strictMono.lt_iff_lt.mp
              (DaleElem.lt_of_rank_lt (Fin.lt_def.mpr (hxk.symm ▸ hxr)))
          · have hx₁B : x₁ ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).1
            have hx₂B : x₂ ∈ B := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).1
            simp only [hx₁B, hx₂B, ↓reduceDIte] at heq
            exact congrArg Subtype.val ((B.orderIsoOfFin rfl).symm.injective (Fin.ext heq))
        rw [Finset.card_range] at hle_pred; omega
      omega
  · simp [compRank_def, daleSubRank_def, hj]

/-- The composition tail sum `compCountGe (daleToComp B) i` agrees with `daleCountGe B i` for every
subset `B ⊆ D` and every `i : ℕ`. -/
theorem compCountGe_daleToComp {d : ℕ} (B : Finset (DaleElem d)) (i : ℕ) :
    compCountGe (daleToComp B) i = daleCountGe B i := by
  rw [compCountGe_def, daleCountGe_def, sum_daleToComp_filter]

/-- Exact fiber cardinality over all subsets `B ⊆ D`: for any `α : Fin d → ℕ` with coordinatewise
parts at most `2`, there are `2 ^ compOnes α` subsets `B` with `daleToComp B = α`. -/
theorem card_filter_daleToComp_eq {d : ℕ} {α : Fin d → ℕ} (hα : ∀ i, α i ≤ 2) :
    #{B : Finset (DaleElem d) | daleToComp B = α} = 2 ^ compOnes α := by
  have hbij : #{B : Finset (DaleElem d) | daleToComp B = α} =
      #(Fintype.piFinset fun i : Fin d ↦ (daleRankPair i).powersetCard (α i)) := by
    refine Finset.card_bij (fun B _ i ↦ B.filter fun x ↦ x.rank = i) ?_
      (fun B₁ _ B₂ _ hEq ↦
        Finset.ext fun x ↦ by simpa using Finset.ext_iff.mp (congrFun hEq x.rank) x) ?_
    · intro B hB
      have hBα : daleToComp B = α := (Finset.mem_filter.mp hB).2
      rw [Fintype.mem_piFinset]; intro i; rw [Finset.mem_powersetCard]
      exact ⟨fun x hx ↦ (mem_daleRankPair_iff i x).mpr (Finset.mem_filter.mp hx).2,
        (daleToComp_apply B i).symm.trans (congrFun hBα i)⟩
    · intro F hF
      rw [Fintype.mem_piFinset] at hF
      let B : Finset (DaleElem d) := Finset.univ.biUnion F
      have hfilt : ∀ i : Fin d, B.filter (fun x ↦ x.rank = i) = F i := fun i ↦ by
        ext x; simp only [B, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨j, hj⟩, hxi⟩ ↦ ?_, fun hxi ↦ ⟨⟨i, hxi⟩,
          (mem_daleRankPair_iff i x).mp ((Finset.mem_powersetCard.mp (hF i)).1 hxi)⟩⟩
        have hxj := (mem_daleRankPair_iff j x).mp ((Finset.mem_powersetCard.mp (hF j)).1 hj)
        rwa [← hxj, hxi] at hj
      refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun i ↦ ?_⟩, funext hfilt⟩
      rw [daleToComp_apply, hfilt i, (Finset.mem_powersetCard.mp (hF i)).2]
  rw [hbij, Fintype.card_piFinset]
  have hprod : (∏ i : Fin d, #((daleRankPair i).powersetCard (α i))) =
      ∏ i : Fin d, if α i = 1 then 2 else 1 := Finset.prod_congr rfl fun i _ ↦ by
    rw [Finset.card_powersetCard, card_daleRankPair]
    rcases (by have := hα i; omega : α i = 0 ∨ α i = 1 ∨ α i = 2) with h | h | h <;> simp [h]
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, compOnes_def]

/-- For every `α ∈ daleWeakCompositions d`, the number of subsets `B ⊆ D` with `B.card ≤ d` and
`daleToComp B = α` is `2 ^ compOnes α`. -/
theorem card_daleToComp_fiber {d : ℕ} {α : Fin d → ℕ} (hα : α ∈ daleWeakCompositions d) :
    #{B ∈ (Finset.univ : Finset (DaleElem d)).powerset.filter (fun B ↦ B.card ≤ d) |
      daleToComp B = α} = 2 ^ compOnes α := by
  obtain ⟨hα_le, hα_sum⟩ := mem_daleWeakCompositions_iff.mp hα
  have hset : ((Finset.univ : Finset (DaleElem d)).powerset.filter (fun B ↦ B.card ≤ d)).filter
      (fun B ↦ daleToComp B = α) = Finset.univ.filter (fun B ↦ daleToComp B = α) := by
    ext B; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ,
      true_and, and_iff_right_iff_imp]
    intro hB; rw [← sum_daleToComp, hB]; exact hα_sum
  rw [hset, card_filter_daleToComp_eq hα_le]

/-- Grouping a sum over `{B ⊆ D | B.card ≤ d}` along `daleToComp` yields a `2 ^ compOnes α`-weighted
sum over `daleWeakCompositions d`. -/
theorem sum_daleWeakCompositions_fiber {d : ℕ} {M : Type*} [AddCommMonoid M]
    (g : (Fin d → ℕ) → M) :
    ∑ B ∈ (Finset.univ : Finset (DaleElem d)).powerset.filter (fun B ↦ B.card ≤ d),
        g (daleToComp B) =
      ∑ α ∈ daleWeakCompositions d, (2 ^ compOnes α) • g α := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun B hB ↦ daleToComp_mem_daleWeakCompositions (Finset.mem_filter.mp hB).2)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.sum_congr rfl (fun B hB ↦ congrArg g (Finset.mem_filter.mp hB).2),
    Finset.sum_const, card_daleToComp_fiber hα]

/-! ### Higher dale subsets `D' = D \ {1_l, 1_r}`, `C'(d)` fibers, and Figure 2 benchmark -/

/-- The higher dale set `D' = D \ {1_l, 1_r}` consisting of all master dale elements with positive
0-based rank (`2_l, 2_r, …, d_l, d_r`). -/
def daleHigherSet (d : ℕ) : Finset (DaleElem d) := Finset.univ.filter fun x ↦ 0 < x.rank.val

theorem daleHigherSet_def (d : ℕ) :
    daleHigherSet d = Finset.univ.filter fun x ↦ 0 < x.rank.val := rfl

@[simp, grind =]
theorem mem_daleHigherSet_iff {d : ℕ} {x : DaleElem d} :
    x ∈ daleHigherSet d ↔ 0 < x.rank.val := by simp [daleHigherSet_def]

/-- The higher weak composition `α : Fin (d - 1) → ℕ` associated to `B ⊆ D`, where
`daleHigherToComp B i` counts the elements of `B` with 0-based rank `i.val + 1`. -/
def daleHigherToComp {d : ℕ} (B : Finset (DaleElem d)) : Fin (d - 1) → ℕ :=
  fun i ↦ #{x ∈ B | x.rank.val = i.val + 1}

theorem daleHigherToComp_def {d : ℕ} (B : Finset (DaleElem d)) :
    daleHigherToComp B = fun i ↦ #{x ∈ B | x.rank.val = i.val + 1} := rfl

theorem daleHigherToComp_apply {d : ℕ} (B : Finset (DaleElem d)) (i : Fin (d - 1)) :
    daleHigherToComp B i = #{x ∈ B | x.rank.val = i.val + 1} := rfl

private lemma daleToComp_comp_finCongr {d : ℕ} (hd : 1 ≤ d) (B : Finset (DaleElem d)) :
    daleToComp B ∘ finCongr (Nat.sub_add_cancel hd) =
      Fin.cases (daleToComp B ⟨0, hd⟩) (daleHigherToComp B) := by
  ext m; refine Fin.cases rfl (fun _ ↦ ?_) m
  exact congrArg Finset.card (Finset.ext fun x ↦ by simp [Fin.ext_iff])

private lemma subset_daleHigherSet_iff {d : ℕ} (hd : 1 ≤ d) (B : Finset (DaleElem d)) :
    B ⊆ daleHigherSet d ↔ daleToComp B ⟨0, hd⟩ = 0 := by
  simp only [daleToComp_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Fin.ext_iff]
  exact ⟨fun hB x hx hr ↦ by have := mem_daleHigherSet_iff.mp (hB hx); omega,
    fun h0 x hx ↦ mem_daleHigherSet_iff.mpr (Nat.pos_of_ne_zero (h0 hx))⟩

private lemma daleToComp_finCongr_of_subset_daleHigherSet {d : ℕ} (hd : 1 ≤ d)
    {B : Finset (DaleElem d)} (hB : B ⊆ daleHigherSet d) :
    daleToComp B ∘ finCongr (Nat.sub_add_cancel hd) = Fin.cases 0 (daleHigherToComp B) := by
  rw [daleToComp_comp_finCongr hd B, (subset_daleHigherSet_iff hd B).mp hB]

/-- Every part `daleHigherToComp B i` is bounded above by `2`. -/
theorem daleHigherToComp_le_two {d : ℕ} (B : Finset (DaleElem d)) (i : Fin (d - 1)) :
    daleHigherToComp B i ≤ 2 := by
  let r : Fin d := ⟨i.val + 1, by have := i.isLt; omega⟩
  exact (congrArg Finset.card (Finset.ext fun x ↦ by simp [r, Fin.ext_iff])).trans_le
    (daleToComp_le_two B r)

/-- For any `B ⊆ daleHigherSet d`, the parts of `daleHigherToComp B` sum to `B.card`. -/
theorem sum_daleHigherToComp_of_subset {d : ℕ} {B : Finset (DaleElem d)}
    (hB : B ⊆ daleHigherSet d) : ∑ i, daleHigherToComp B i = B.card := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [Finset.eq_empty_of_forall_notMem fun x (_ : x ∈ B) ↦ Fin.elim0 x.rank]
  · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hsum := Fintype.sum_equiv (finCongr (Nat.sub_add_cancel hd))
      (daleToComp B ∘ finCongr (Nat.sub_add_cancel hd)) (daleToComp B) (fun _ ↦ rfl)
    rw [daleToComp_finCongr_of_subset_daleHigherSet hd hB, Fin.sum_univ_succ, Fin.cases_zero,
      zero_add, sum_daleToComp] at hsum
    simpa using hsum

/-- For every `(d - 1)`-element subset `B` of `daleHigherSet d`, `daleHigherToComp B` belongs to
`daleOrderCompositions d`. -/
theorem daleHigherToComp_mem {d : ℕ} {B : Finset (DaleElem d)}
    (hB : B ∈ (daleHigherSet d).powersetCard (d - 1)) :
    daleHigherToComp B ∈ daleOrderCompositions d := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
  exact mem_daleOrderCompositions_iff.mpr
    ⟨daleHigherToComp_le_two B, (sum_daleHigherToComp_of_subset hsub).trans hcard⟩

/-- For `1 ≤ d` and every `α ∈ daleOrderCompositions d`, the number of `(d - 1)`-element subsets
`B ⊆ daleHigherSet d` satisfying `daleHigherToComp B = α` is `2 ^ compOnes α`. -/
theorem card_daleHigherToComp_fiber {d : ℕ} (hd : 1 ≤ d) {α : Fin (d - 1) → ℕ}
    (hα : α ∈ daleOrderCompositions d) :
    #{B ∈ (daleHigherSet d).powersetCard (d - 1) | daleHigherToComp B = α} = 2 ^ compOnes α := by
  obtain ⟨hα_le, hα_sum⟩ := mem_daleOrderCompositions_iff.mp hα
  let e := finCongr (Nat.sub_add_cancel hd)
  let β : Fin d → ℕ := Fin.cases 0 α ∘ e.symm
  have hβ_le : ∀ m : Fin d, β m ≤ 2 := fun m ↦
    Fin.cases (motive := fun k ↦ Fin.cases 0 α k ≤ 2) (Nat.zero_le 2) hα_le (e.symm m)
  have hset : ((daleHigherSet d).powersetCard (d - 1)).filter (fun B ↦ daleHigherToComp B = α) =
      Finset.univ.filter (fun B : Finset (DaleElem d) ↦ daleToComp B = β) := by
    ext B; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_univ, true_and]
    refine ⟨fun ⟨⟨hsub, _⟩, hcomp⟩ ↦ funext fun m ↦ ?_, fun hBβ ↦ ?_⟩
    · simpa [Function.comp_apply, e, β, hcomp] using
        congrFun (daleToComp_finCongr_of_subset_daleHigherSet hd hsub) (e.symm m)
    · have hce : daleToComp B ∘ e = Fin.cases 0 α := by ext m; simpa [e, β] using congrFun hBβ (e m)
      rw [daleToComp_comp_finCongr hd B] at hce
      have hsub := (subset_daleHigherSet_iff hd B).mpr (by simpa using congrFun hce 0)
      have hcomp : daleHigherToComp B = α := funext fun i ↦ by simpa using congrFun hce i.succ
      exact ⟨⟨hsub, (sum_daleHigherToComp_of_subset hsub).symm.trans (hcomp ▸ hα_sum)⟩, hcomp⟩
  have hones : compOnes β = compOnes α := by
    rw [← compOnes_finCongr (Nat.sub_add_cancel hd),
      show β ∘ e = Fin.cases 0 α from funext fun m ↦ by simp [e, β],
      compOnes_cases_of_ne_one (by decide)]
  rw [hset, card_filter_daleToComp_eq hβ_le, hones]

/-- Grouping a sum over `(daleHigherSet d).powersetCard (d - 1)` along `daleHigherToComp` yields a
`2 ^ compOnes α`-weighted sum over `daleOrderCompositions d`. -/
theorem sum_daleOrderCompositions_fiber {d : ℕ} (hd : 1 ≤ d) {M : Type*} [AddCommMonoid M]
    (g : (Fin (d - 1) → ℕ) → M) :
    ∑ B ∈ (daleHigherSet d).powersetCard (d - 1), g (daleHigherToComp B) =
      ∑ α ∈ daleOrderCompositions d, (2 ^ compOnes α) • g α := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun B hB ↦ daleHigherToComp_mem hB)]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [Finset.sum_congr rfl (fun B hB ↦ congrArg g (Finset.mem_filter.mp hB).2),
    Finset.sum_const, card_daleHigherToComp_fiber hd hα]

private lemma daleSubRank_eq_compRank_daleHigherToComp_add_one {d : ℕ} {B : Finset (DaleElem d)}
    (hB : B ⊆ daleHigherSet d) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ B.card) :
    daleSubRank B j = compRank (daleHigherToComp B) j + 1 := by
  have hd : 1 ≤ d := by
    rcases B.eq_empty_or_nonempty with rfl | ⟨x, _⟩
    · simp at hj₂; omega
    · exact Nat.zero_lt_of_lt x.rank.isLt
  have hj_sum : j ≤ ∑ i, daleHigherToComp B i := by rwa [sum_daleHigherToComp_of_subset hB]
  rw [← compRank_daleToComp, ← compRank_finCongr (Nat.sub_add_cancel hd),
    daleToComp_finCongr_of_subset_daleHigherSet hd hB]
  simpa using compRank_cases_add 0 (daleHigherToComp B) hj₁ hj_sum

/-- For `B ∈ (daleHigherSet d).powersetCard (d - 1)` and `1 ≤ j ≤ d - 1`, the `j`-th dale rank of
`B` equals `compRank (daleHigherToComp B) j + 1`. -/
theorem daleSubRank_eq_compRank_add_one {d : ℕ} {B : Finset (DaleElem d)}
    (hB : B ∈ (daleHigherSet d).powersetCard (d - 1)) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ d - 1) :
    daleSubRank B j = compRank (daleHigherToComp B) j + 1 := by
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
  exact daleSubRank_eq_compRank_daleHigherToComp_add_one hsub hj₁ (hj₂.trans_eq hcard.symm)

/-- Adjoining `{1_l, 1_r}` to any subset `B ⊆ D` for `1 ≤ d` identifies its ordered dale ranks with
`compRank (prependTwo (daleHigherToComp B))`. -/
theorem daleSubRank_union_eq_compRank_prependTwo {d : ℕ} (hd : 1 ≤ d)
    (B : Finset (DaleElem d)) (j : ℕ) :
    daleSubRank (B ∪ {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩}) j =
      compRank (prependTwo (daleHigherToComp B)) j := by
  let U : Finset (DaleElem d) := B ∪ daleRankPair ⟨0, hd⟩
  have hU0 : daleToComp U ⟨0, hd⟩ = 2 := by
    rw [daleToComp_apply, ← card_daleRankPair ⟨0, hd⟩]
    refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [U, Finset.mem_filter, Finset.mem_union, ← mem_daleRankPair_iff ⟨0, hd⟩ x]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inr h, h⟩⟩
  have hUhigh : daleHigherToComp U = daleHigherToComp B := by
    ext i; refine congrArg Finset.card (Finset.ext fun x ↦ ?_)
    simp only [U, Finset.mem_filter, Finset.mem_union, mem_daleRankPair_iff, Fin.ext_iff]
    exact ⟨fun ⟨hxU, hxr⟩ ↦ ⟨hxU.resolve_right (by omega), hxr⟩,
      fun ⟨hxB, hxr⟩ ↦ ⟨Or.inl hxB, hxr⟩⟩
  change daleSubRank U j = _
  rw [← compRank_daleToComp, ← compRank_finCongr (Nat.sub_add_cancel hd),
    daleToComp_comp_finCongr hd U, hU0, hUhigh, prependTwo_def]

/-- For `B ⊆ daleHigherSet d` and `1 ≤ j`, the `j`-th dale rank of `B` equals the `(j + 2)`-th
composition rank of `prependTwo (daleHigherToComp B)`. -/
theorem daleSubRank_eq_compRank_prependTwo_add_two {d : ℕ} {B : Finset (DaleElem d)}
    (hB : B ⊆ daleHigherSet d) {j : ℕ} (hj : 1 ≤ j) :
    daleSubRank B j = compRank (prependTwo (daleHigherToComp B)) (j + 2) := by
  by_cases hjB : j ≤ B.card
  · have hj_sum : j ≤ ∑ i, daleHigherToComp B i := by rwa [sum_daleHigherToComp_of_subset hB]
    rw [daleSubRank_eq_compRank_daleHigherToComp_add_one hB hj hjB,
      compRank_prependTwo_add_two_of_le (daleHigherToComp B) hj hj_sum]
  · have hsum : ∑ i, prependTwo (daleHigherToComp B) i < j + 2 := by
      rw [sum_prependTwo, sum_daleHigherToComp_of_subset hB]; omega
    have hnot : ¬ (1 ≤ j ∧ j ≤ B.card) := by omega
    simp only [daleSubRank_def, hnot, ↓reduceDIte]
    exact (compRank_eq_zero_of_gt _ hsum).symm

/-- Concrete benchmark: for `[τ] = [7, 6, 1, 2, 3, 5, 4]` (`d = 6`), the weak composition
associated to `D_[τ]` is `[2, 1, 1, 2, 0, 1]`. -/
theorem daleToComp_daleRankSet_figure_two :
    List.ofFn (daleToComp (daleRankSet (CyclicPerm.mk
      (Equiv.Perm.ofWord ([6, 5, 0, 1, 2, 4, 3] : List (Fin 7)) (by decide))))) =
      [2, 1, 1, 2, 0, 1] := by
  rw [daleRankSet_figure_two]; decide

end Papers.arxiv_2105_10388
