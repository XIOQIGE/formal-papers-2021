module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanPhases

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Phase Arora Patching Pipeline (`main.tex:507-510`)

This module combines the single-line bottom-up patching (`patchVertLineBottomUp`), vertical portal
snapping (`snapVertLine`), and 0-cost point patching (`patchVertPoint`) from `EuclideanPhases.lean`
into the complete three-phase Arora patching theorem `fullAroraPatch`:
1. **0-cost vertical deduplication (`dedupVertCrossRow`)**: folds `patchVertPoint` across all
   `(u, cy, y)` triples in `vertCrossRowList W`, yielding multiplicity `≤ 2` per `(u, cy, y)`
   (hence `≤ 4` per `(u, y)` and `≤ 2` at each endpoint of a cell side) with zero length increase
   and permutation-preserved `horizCrossColList`.
2. **Phase 1 (`phase1Vert`)**: bottom-up vertical patching across all vertical lines `1 ≤ u < 2^D`,
   dedup, vertical portal snapping, and dedup. Leaves `≤ 3 * R + 8` strict-interior vertical
   crossings on every level-`ℓ` vertical cell side (`lineLevel D u ≤ ℓ ≤ D`), all at valid
   level-`ℓ` portals, and adds only corner horizontal crossings (`lineLevel D u < lineLevel D v`).
3. **Phase 2 (`phase2Horiz`)**: symmetric horizontal pass via `swapXY`, exploiting corner
   invariance of `simPatchBottomUp` and `snapVertLine` so Phase-1 corner crossings incur zero
   additional patching or snapping cost in Phase 2.
4. **Phase 3 (`phase3Corners`)**: two 0-cost deduplication passes (vertical then horizontal) giving
   `≤ 3 * R + 12` total crossings on every side of every cell at every level `1 ≤ ℓ ≤ D`, all at
   valid level-`ℓ` portals (including corners).
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

/-! ### Crossing-Row Multiplicity & Endpoint Helpers -/

section CrossRowHelpers

theorem vertCrossRowList_mem_spec {D : ℕ} {W : List (AtomicStep D)} {t : ℕ × ℕ × ℝ}
    (ht : t ∈ vertCrossRowList W) :
    1 ≤ t.1 ∧ t.1 < 2 ^ D ∧ t.2.1 < 2 ^ D ∧
    (t.2.1 : ℝ) - 1 / 2 ≤ t.2.2 ∧ t.2.2 ≤ (t.2.1 : ℝ) + 1 / 2 := by
  rw [vertCrossRowList_eq_filterMap] at ht
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp ht
  have hcy := (inLeafCell_iff D e.1.cx e.1.cy e.1.q).mp e.1.hq
  split_ifs at he with h1 h2
  · injection he with h; subst h
    exact ⟨by omega, e.2.cx.isLt, e.1.cy.isLt, hcy.2.2.1, hcy.2.2.2⟩
  · injection he with h; subst h
    exact ⟨by omega, e.1.cx.isLt, e.1.cy.isLt, hcy.2.2.1, hcy.2.2.2⟩

theorem horizCrossColList_mem_spec {D : ℕ} {W : List (AtomicStep D)} {t : ℕ × ℕ × ℝ}
    (ht : t ∈ horizCrossColList W) :
    1 ≤ t.1 ∧ t.1 < 2 ^ D ∧ t.2.1 < 2 ^ D ∧
    (t.2.1 : ℝ) - 1 / 2 ≤ t.2.2 ∧ t.2.2 ≤ (t.2.1 : ℝ) + 1 / 2 := by
  rw [← vertCrossRowList_swapXY] at ht
  exact vertCrossRowList_mem_spec ht

theorem lineYs_eq_map_vertCrossRowList {D : ℕ} (W : List (AtomicStep D)) (u : ℕ) :
    lineYs W u =
      ((vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦ t.1 = u).map fun t ↦ t.2.2 := by
  classical
  rw [lineYs_eq, vertCrossList_eq_map_rowList, List.filter_map, List.map_map, ← Multiset.map_coe]
  dsimp only [Function.comp_def]
  rw [← Multiset.filter_coe]

private theorem card_filter_eq_count {α : Type*} [DecidableEq α] (M : Multiset α) (a : α) :
    (M.filter fun x ↦ x = a).card = M.count a := by
  refine Multiset.induction_on M (by simp) fun x s ih ↦ ?_
  by_cases hx : x = a
  · subst hx; simp [ih]
  · simp [hx, ih, Ne.symm hx]

theorem lineYs_le_of_vertCrossRowList_le {D : ℕ} {W' W : List (AtomicStep D)}
    (hle : (vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)) ≤
      (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ))) (u : ℕ) :
    lineYs W' u ≤ lineYs W u := by
  classical
  rw [lineYs_eq_map_vertCrossRowList, lineYs_eq_map_vertCrossRowList]
  exact Multiset.map_le_map (Multiset.filter_le_filter _ hle)

theorem lineYs_mem_bounds {D : ℕ} {W : List (AtomicStep D)} {u : ℕ} {y : ℝ}
    (hy : y ∈ lineYs W u) :
    -(1 / 2 : ℝ) ≤ y ∧ y ≤ (2 ^ D : ℝ) - 1 / 2 := by
  classical
  rw [lineYs_eq_map_vertCrossRowList] at hy
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hy
  have hmem : t ∈ vertCrossRowList W := Multiset.mem_coe.mp (Multiset.mem_filter.mp ht).1
  obtain ⟨_, _, hcy_lt, hy1, hy2⟩ := vertCrossRowList_mem_spec hmem
  have hcy0 : (0 : ℝ) ≤ (t.2.1 : ℝ) := by positivity
  have hcy_le : (t.2.1 : ℝ) + 1 ≤ (2 ^ D : ℝ) := by exact_mod_cast hcy_lt
  exact ⟨by linarith, by linarith⟩

/-- Helper: if every element of a multiset `M` lies in a finite set `S` and has count `≤ k`,
then `M.card ≤ S.card * k`. -/
private theorem multiset_card_le_of_mem_finset {α : Type*} [DecidableEq α] (M : Multiset α)
    (S : Finset α) (k : ℕ) (hsub : ∀ x ∈ M, x ∈ S) (hcnt : ∀ x ∈ S, M.count x ≤ k) :
    M.card ≤ S.card * k := by
  have h1 : M.card = ∑ x ∈ M.toFinset, M.count x := (Multiset.toFinset_sum_count_eq M).symm
  have hsub' : M.toFinset ⊆ S := fun x hx ↦ hsub x (Multiset.mem_toFinset.mp hx)
  calc M.card = ∑ x ∈ M.toFinset, M.count x := h1
    _ ≤ ∑ x ∈ S, M.count x := Finset.sum_le_sum_of_subset hsub'
    _ ≤ ∑ _x ∈ S, k := Finset.sum_le_sum fun x hx ↦ hcnt x hx
    _ = S.card * k := by simp

theorem count_lineYs_le_four {D : ℕ} {W : List (AtomicStep D)}
    (hcnt : ∀ t : ℕ × ℕ × ℝ, (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).count t ≤ 2)
    (u : ℕ) (y₀ : ℝ) :
    (lineYs W u).count y₀ ≤ 4 := by
  classical
  set M := (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦ t.1 = u ∧ t.2.2 = y₀
  have hcount_eq : (lineYs W u).count y₀ = M.card := by
    rw [lineYs_eq_map_vertCrossRowList, ← card_filter_eq_count, Multiset.filter_map,
      Multiset.card_map, Multiset.filter_filter]
    congr 1
    refine Multiset.filter_congr fun t _ ↦ by dsimp only [Function.comp_def]; tauto
  rw [hcount_eq]
  set k := ⌊y₀ + 1 / 2⌋₊
  let S : Finset (ℕ × ℕ × ℝ) := {(u, k, y₀), (u, k - 1, y₀)}
  have hS_card : S.card ≤ 2 := Finset.card_le_two
  have hsub : ∀ t ∈ M, t ∈ S := by
    intro t ht
    obtain ⟨hmem, hu, hy⟩ := Multiset.mem_filter.mp ht
    obtain ⟨_, _, _, hy1, hy2⟩ := vertCrossRowList_mem_spec (Multiset.mem_coe.mp hmem)
    rw [hy] at hy1 hy2
    have h0 : 0 ≤ y₀ + 1 / 2 := by
      have : (0 : ℝ) ≤ (t.2.1 : ℝ) := by positivity
      linarith
    have hfl_le : (k : ℝ) ≤ y₀ + 1 / 2 := Nat.floor_le h0
    have hlt_fl : y₀ + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (y₀ + 1 / 2)
    have ht_le_k : t.2.1 ≤ k := by
      have : (t.2.1 : ℝ) < (k : ℝ) + 1 := by linarith
      have : t.2.1 < k + 1 := by exact_mod_cast this
      omega
    have hk_le_t : k ≤ t.2.1 + 1 := by
      have : (k : ℝ) ≤ (t.2.1 : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hcases : t.2.1 = k ∨ t.2.1 = k - 1 := by omega
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with h | h
    · left; exact Prod.ext hu (Prod.ext h hy)
    · right; exact Prod.ext hu (Prod.ext h hy)
  have hM_cnt : ∀ t ∈ S, M.count t ≤ 2 := fun t _ ↦
    (Multiset.count_le_of_le t (Multiset.filter_le _ _)).trans (hcnt t)
  exact (multiset_card_le_of_mem_finset M S 2 hsub hM_cnt).trans (by omega)

/-- Subadditivity of `Multiset.filter` cardinality under predicate disjunction. -/
private theorem multiset_card_filter_or_le {α : Type*} (M : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    (M.filter fun x ↦ p x ∨ q x).card ≤ (M.filter p).card + (M.filter q).card := by
  classical
  rw [← Multiset.card_add]
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x ↦ ?_)
  rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

/-- Monotonicity of `Multiset.filter` cardinality under predicate implication. -/
private theorem multiset_card_filter_le_of_imp {α : Type*} (M : Multiset α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (himp : ∀ x ∈ M, p x → q x) :
    (M.filter p).card ≤ (M.filter q).card := by
  classical
  refine Multiset.card_le_card (Multiset.le_iff_count.mpr fun x ↦ ?_)
  rw [Multiset.count_filter, Multiset.count_filter]
  split_ifs with hp hq
  · exact le_rfl
  · by_cases hmem : x ∈ M
    · exact absurd (himp x hmem hp) hq
    · simp [Multiset.count_eq_zero.mpr hmem]
  · exact Nat.zero_le _
  · exact le_rfl

/-- Combining the strict-interior bound `B` with `≤ 2` crossings per `(u, cy, y)` gives `≤ B + 4`
total crossings touching vertical side `(u, v₀, v₁)`. -/
theorem count_vertCrossRow_side_le {D : ℕ} {W : List (AtomicStep D)}
    (hcnt : ∀ t : ℕ × ℕ × ℝ, (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).count t ≤ 2)
    {u v₀ v₁ B : ℕ} (_hv : v₀ < v₁)
    (hint : ((lineYs W u).filter fun y ↦
      ((v₀ : ℝ) - 1 / 2) < y ∧ y < ((v₁ : ℝ) - 1 / 2)).card ≤ B) :
    ((vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦
      t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁).card ≤ B + 4 := by
  classical
  set M := (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ))
  set lo : ℝ := (v₀ : ℝ) - 1 / 2
  set hi : ℝ := (v₁ : ℝ) - 1 / 2
  have hbot : (M.filter fun t ↦ t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ t.2.2 = lo).card ≤ 2 := by
    refine (multiset_card_le_of_mem_finset _ {(u, v₀, lo)} 2 ?_ ?_).trans (by simp)
    · intro t ht
      obtain ⟨hmem, hu, hv0, _, hy⟩ := Multiset.mem_filter.mp ht
      obtain ⟨_, _, _, hy1, _⟩ := vertCrossRowList_mem_spec (Multiset.mem_coe.mp hmem)
      have hcy_le : t.2.1 ≤ v₀ := by
        have : (t.2.1 : ℝ) ≤ (v₀ : ℝ) := by dsimp only [lo] at hy; linarith
        exact_mod_cast this
      simp only [Finset.mem_singleton]
      exact Prod.ext hu (Prod.ext (show t.2.1 = v₀ by omega) hy)
    · intro t _
      exact (Multiset.count_le_of_le t (Multiset.filter_le _ _)).trans (hcnt t)
  have htop : (M.filter fun t ↦ t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ t.2.2 = hi).card ≤ 2 := by
    refine (multiset_card_le_of_mem_finset _ {(u, v₁ - 1, hi)} 2 ?_ ?_).trans (by simp)
    · intro t ht
      obtain ⟨hmem, hu, _, hv1, hy⟩ := Multiset.mem_filter.mp ht
      obtain ⟨_, _, _, _, hy2⟩ := vertCrossRowList_mem_spec (Multiset.mem_coe.mp hmem)
      have hv1_le : v₁ ≤ t.2.1 + 1 := by
        have : (v₁ : ℝ) ≤ (t.2.1 : ℝ) + 1 := by dsimp only [hi] at hy; linarith
        exact_mod_cast this
      simp only [Finset.mem_singleton]
      exact Prod.ext hu (Prod.ext (show t.2.1 = v₁ - 1 by omega) hy)
    · intro t _
      exact (Multiset.count_le_of_le t (Multiset.filter_le _ _)).trans (hcnt t)
  have hmid : (M.filter fun t ↦
      t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ lo < t.2.2 ∧ t.2.2 < hi).card ≤ B := by
    have h1 : (M.filter fun t ↦
        t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ lo < t.2.2 ∧ t.2.2 < hi).card ≤
        (M.filter fun t ↦ t.1 = u ∧ lo < t.2.2 ∧ t.2.2 < hi).card :=
      multiset_card_filter_le_of_imp M _ _ fun _ _ h ↦ ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩
    have h2 : (M.filter fun t ↦ t.1 = u ∧ lo < t.2.2 ∧ t.2.2 < hi).card =
        ((lineYs W u).filter fun y ↦ lo < y ∧ y < hi).card := by
      rw [lineYs_eq_map_vertCrossRowList, Multiset.filter_map, Multiset.card_map,
        Multiset.filter_filter]
      congr 1
      refine Multiset.filter_congr fun t _ ↦ by dsimp only [Function.comp_def]; tauto
    omega
  have hcov : ∀ t ∈ M, (t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁) →
      (t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ t.2.2 = lo) ∨
      ((t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ lo < t.2.2 ∧ t.2.2 < hi) ∨
       (t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ t.2.2 = hi)) := by
    intro t hmem ⟨hu, hv0, hv1⟩
    obtain ⟨_, _, _, hy1, hy2⟩ := vertCrossRowList_mem_spec (Multiset.mem_coe.mp hmem)
    have hv0R : (v₀ : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hv0
    have hv1R : (t.2.1 : ℝ) + 1 ≤ (v₁ : ℝ) := by exact_mod_cast hv1
    have hlo_le : lo ≤ t.2.2 := by dsimp only [lo]; linarith
    have hhi_le : t.2.2 ≤ hi := by dsimp only [hi]; linarith
    rcases hlo_le.eq_or_lt with h1 | h1
    · exact Or.inl ⟨hu, hv0, hv1, h1.symm⟩
    · rcases hhi_le.eq_or_lt with h2 | h2
      · exact Or.inr (Or.inr ⟨hu, hv0, hv1, h2⟩)
      · exact Or.inr (Or.inl ⟨hu, hv0, hv1, h1, h2⟩)
  have hle1 := multiset_card_filter_le_of_imp M _ _ hcov
  have hle2 := multiset_card_filter_or_le M
    (fun t ↦ t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ t.2.2 = lo)
    (fun t ↦ (t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ lo < t.2.2 ∧ t.2.2 < hi) ∨
      (t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ t.2.2 = hi))
  have hle3 := multiset_card_filter_or_le M
    (fun t ↦ t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ lo < t.2.2 ∧ t.2.2 < hi)
    (fun t ↦ t.1 = u ∧ v₀ ≤ t.2.1 ∧ t.2.1 < v₁ ∧ t.2.2 = hi)
  omega

/-- Every crossing touching level-`ℓ` vertical side `(u, q)` (including both corners `j = 0` and
`j = m`) is a valid level-`ℓ` portal once all strict-interior crossings are level-`ℓ` portals. -/
theorem portal_of_vertCrossRow_side {D ℓ m u q : ℕ} (hm : 1 ≤ m)
    {W : List (AtomicStep D)}
    (hint : ∀ y ∈ lineYs W u, cellYMin D ℓ q < y → y < cellYMax D ℓ q →
      ∃ j : Fin (m + 1), y = portalCoord (cellYMin D ℓ q) (cellWidth D ℓ) m j)
    {t : ℕ × ℕ × ℝ} (ht : t ∈ vertCrossRowList W)
    (hu : t.1 = u) (hlo : q * 2 ^ (D - ℓ) ≤ t.2.1) (hhi : t.2.1 < (q + 1) * 2 ^ (D - ℓ)) :
    ∃ j : Fin (m + 1), t.2.2 = portalCoord (cellYMin D ℓ q) (cellWidth D ℓ) m j := by
  classical
  obtain ⟨_, _, _, hy1, hy2⟩ := vertCrossRowList_mem_spec ht
  have hloR : ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast hlo
  have hhiR : (t.2.1 : ℝ) + 1 ≤ (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) := by exact_mod_cast hhi
  have h1 : cellYMin D ℓ q ≤ t.2.2 := by rw [cellYMin_eq]; linarith
  have h2 : t.2.2 ≤ cellYMax D ℓ q := by rw [cellYMax_eq_sub]; linarith
  rcases h1.eq_or_lt with heq1 | hlt1
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp [portalCoord_eq, heq1]
  · rcases h2.eq_or_lt with heq2 | hlt2
    · refine ⟨⟨m, by omega⟩, ?_⟩
      have hmR : (m : ℝ) ≠ 0 := by positivity
      rw [portalCoord_eq]
      rw [cellYMax_eq] at heq2
      rw [heq2]; field_simp
    · refine hint t.2.2 ?_ hlt1 hlt2
      rw [lineYs_eq_map_vertCrossRowList]
      exact Multiset.mem_map.mpr ⟨t, Multiset.mem_filter.mpr ⟨Multiset.mem_coe.mpr ht, hu⟩, rfl⟩

end CrossRowHelpers

/-! ### 0-Cost Vertical Deduplication (`dedupVertCrossRow`) -/

section DedupVert

private theorem head_eq_trans {D : ℕ} {W W₁ W₂ : List (AtomicStep D)}
    (hW : W ≠ []) (h1 : W₁ ≠ [])
    (h1_hd : ∀ h : W₁ ≠ [], (W₁.head h).cx = (W.head hW).cx ∧
      (W₁.head h).cy = (W.head hW).cy ∧ (W₁.head h).p = (W.head hW).p)
    (h2_hd : ∀ h : W₂ ≠ [], (W₂.head h).cx = (W₁.head h1).cx ∧
      (W₂.head h).cy = (W₁.head h1).cy ∧ (W₂.head h).p = (W₁.head h1).p) :
    ∀ h : W₂ ≠ [], (W₂.head h).cx = (W.head hW).cx ∧
      (W₂.head h).cy = (W.head hW).cy ∧ (W₂.head h).p = (W.head hW).p := fun h ↦ by
  obtain ⟨a, b, c⟩ := h2_hd h; obtain ⟨d, e, f⟩ := h1_hd h1
  exact ⟨a.trans d, b.trans e, c.trans f⟩

private theorem getLast_eq_trans {D : ℕ} {W W₁ W₂ : List (AtomicStep D)}
    (hW : W ≠ []) (h1 : W₁ ≠ [])
    (h1_gl : ∀ h : W₁ ≠ [], (W₁.getLast h).cx = (W.getLast hW).cx ∧
      (W₁.getLast h).cy = (W.getLast hW).cy ∧ (W₁.getLast h).q = (W.getLast hW).q)
    (h2_gl : ∀ h : W₂ ≠ [], (W₂.getLast h).cx = (W₁.getLast h1).cx ∧
      (W₂.getLast h).cy = (W₁.getLast h1).cy ∧ (W₂.getLast h).q = (W₁.getLast h1).q) :
    ∀ h : W₂ ≠ [], (W₂.getLast h).cx = (W.getLast hW).cx ∧
      (W₂.getLast h).cy = (W.getLast hW).cy ∧ (W₂.getLast h).q = (W.getLast hW).q := fun h ↦ by
  obtain ⟨a, b, c⟩ := h2_gl h; obtain ⟨d, e, f⟩ := h1_gl h1
  exact ⟨a.trans d, b.trans e, c.trans f⟩

private theorem patchVertPointList {D : ℕ} :
    ∀ (L : List (ℕ × ℕ × ℝ)),
      (∀ t ∈ L, 1 ≤ t.1 ∧ t.1 < 2 ^ D ∧ t.2.1 < 2 ^ D) →
      ∀ (W : List (AtomicStep D)) (hW : ValidAtomicWalk W),
        ∃ W' : List (AtomicStep D),
          ValidAtomicWalk W' ∧
          (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
            (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
          (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
            (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
          (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
          walkAtomicLen W' ≤ walkAtomicLen W ∧
          ((vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)) ≤
            (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ))) ∧
          (∀ t ∈ L, (vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)).count t ≤ 2) ∧
          (horizCrossColList W').Perm (horizCrossColList W) := by
  intro L; induction L with
  | nil =>
    intro _ W hW
    exact ⟨W, hW, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ h ↦ h,
      le_rfl, le_rfl, (fun _ h ↦ by cases h), List.Perm.refl _⟩
  | cons t₀ tl ih =>
    intro hL W hW
    obtain ⟨hu1, huD, hcyD⟩ := hL t₀ List.mem_cons_self
    obtain ⟨W₁, h1_val, h1_hd, h1_gl, h1_vis, h1_len, h1_cnt, _, h1_le, h1_hcc⟩ :=
      patchVertPoint t₀.1 hu1 huD ⟨t₀.2.1, hcyD⟩ t₀.2.2 W hW
    obtain ⟨W₂, h2_val, h2_hd, h2_gl, h2_vis, h2_len, h2_le, h2_cnt, h2_hcc⟩ :=
      ih (fun t ht ↦ hL t (List.mem_cons_of_mem _ ht)) W₁ h1_val
    refine ⟨W₂, h2_val,
      head_eq_trans hW.1 h1_val.1 h1_hd h2_hd,
      getLast_eq_trans hW.1 h1_val.1 h1_gl h2_gl,
      fun cx cy h ↦ h2_vis cx cy (h1_vis cx cy h),
      h2_len.trans h1_len, h2_le.trans h1_le, fun t ht ↦ ?_, h2_hcc.trans h1_hcc⟩
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact (Multiset.count_le_of_le t h2_le).trans h1_cnt
    · exact h2_cnt t hmem

/-- 0-cost vertical deduplication: reduces EVERY `(u, cy, y)` multiplicity in `vertCrossRowList` to
`≤ 2` as a sub-multiset, while preserving `horizCrossColList` up to permutation. -/
theorem dedupVertCrossRow {D : ℕ} (W : List (AtomicStep D)) (hW : ValidAtomicWalk W) :
    ∃ W' : List (AtomicStep D),
      ValidAtomicWalk W' ∧
      (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
        (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
      (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
        (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
      (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
      walkAtomicLen W' ≤ walkAtomicLen W ∧
      ((vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)) ≤
        (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ))) ∧
      (∀ t : ℕ × ℕ × ℝ, (vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)).count t ≤ 2) ∧
      (horizCrossColList W').Perm (horizCrossColList W) := by
  classical
  have hL : ∀ t ∈ vertCrossRowList W, 1 ≤ t.1 ∧ t.1 < 2 ^ D ∧ t.2.1 < 2 ^ D := fun t ht ↦ by
    obtain ⟨a, b, c, _, _⟩ := vertCrossRowList_mem_spec ht
    exact ⟨a, b, c⟩
  obtain ⟨W', hval, hhd, hgl, hvis, hlen, hle, hcnt, hhcc⟩ :=
    patchVertPointList (vertCrossRowList W) hL W hW
  refine ⟨W', hval, hhd, hgl, hvis, hlen, hle, fun t ↦ ?_, hhcc⟩
  by_cases hmem : t ∈ vertCrossRowList W
  · exact hcnt t hmem
  · have h0 : (vertCrossRowList W : Multiset (ℕ × ℕ × ℝ)).count t = 0 :=
      Multiset.count_eq_zero.mpr (by simpa using hmem)
    have hle_t := Multiset.count_le_of_le t hle
    omega

end DedupVert

/-! ### Pure `y`-Only Snap Map & All-Line Helpers -/

section SnapHelpers

/-- Pure `y`-only portal snapping function along vertical line `u`, matching `snapYAtLevel` on
every leaf cell containing `y`. -/
noncomputable def snapYOnLine (D u m : ℕ) (y : ℝ) : ℝ :=
  let ℓ := lineLevel D u
  let q := ⌊(y + 1 / 2) / cellWidth D ℓ⌋₊
  let v₀ := q * 2 ^ (D - ℓ)
  let v₁ := (q + 1) * 2 ^ (D - ℓ)
  if ((v₀ : ℝ) - 1 / 2) < y ∧ y < ((v₁ : ℝ) - 1 / 2) then
    portalCoord ((v₀ : ℝ) - 1 / 2) (cellWidth D ℓ) m
      (nearestPortalIdx ((v₀ : ℝ) - 1 / 2) (cellWidth D ℓ) m y)
  else y

theorem snapYAtLevel_eq_snapYOnLine {D u m : ℕ} {cy : ℕ} {y : ℝ}
    (hy1 : (cy : ℝ) - 1 / 2 ≤ y) (hy2 : y ≤ (cy : ℝ) + 1 / 2) :
    snapYAtLevel D u m cy y = snapYOnLine D u m y := by
  set ℓ := lineLevel D u
  set w := 2 ^ (D - ℓ)
  have hw_pos : 0 < w := Nat.two_pow_pos _
  have hwd_pos : 0 < cellWidth D ℓ := cellWidth_pos D ℓ
  set q₀ := cy / w
  have hv₀_eq : intervalBase D ℓ cy = q₀ * w := rfl
  have hcy_lo : q₀ * w ≤ cy := Nat.div_mul_le_self _ _
  have hcy_hi : cy + 1 ≤ (q₀ + 1) * w := by
    have := Nat.lt_mul_div_succ cy hw_pos; rw [mul_comm] at this
    change cy < (q₀ + 1) * w at this; omega
  have hloR : ((q₀ * w : ℕ) : ℝ) ≤ (cy : ℝ) := by exact_mod_cast hcy_lo
  have hhiR : (cy : ℝ) + 1 ≤ (((q₀ + 1) * w : ℕ) : ℝ) := by exact_mod_cast hcy_hi
  have hlo_y : ((q₀ * w : ℕ) : ℝ) - 1 / 2 ≤ y := by linarith
  have hhi_y : y ≤ (((q₀ + 1) * w : ℕ) : ℝ) - 1 / 2 := by linarith
  rw [snapYAtLevel_eq]; unfold snapYOnLine
  dsimp only [ℓ]
  rw [hv₀_eq, show q₀ * 2 ^ (D - ℓ) + 2 ^ (D - ℓ) = (q₀ + 1) * 2 ^ (D - ℓ) by ring]
  by_cases hstr : ((q₀ * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 < y ∧
      y < (((q₀ + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2
  · have hq_eq : ⌊(y + 1 / 2) / cellWidth D ℓ⌋₊ = q₀ := by
      rw [Nat.floor_eq_iff (div_nonneg
        (by linarith [show (0 : ℝ) ≤ ((q₀ * 2 ^ (D - ℓ) : ℕ) : ℝ) by positivity]) hwd_pos.le)]
      have h1 : (q₀ : ℝ) ≤ (y + 1 / 2) / cellWidth D ℓ := by
        rw [le_div_iff₀ hwd_pos]
        have : (q₀ : ℝ) * cellWidth D ℓ = ((q₀ * 2 ^ (D - ℓ) : ℕ) : ℝ) := by
          rw [cellWidth_eq]; push_cast; rfl
        linarith
      have h2 : (y + 1 / 2) / cellWidth D ℓ < (q₀ : ℝ) + 1 := by
        rw [div_lt_iff₀ hwd_pos]
        have : ((q₀ : ℝ) + 1) * cellWidth D ℓ = (((q₀ + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) := by
          rw [cellWidth_eq]; push_cast; rfl
        linarith
      exact ⟨h1, h2⟩
    rw [hq_eq]
  · have hcases : y = ((q₀ * w : ℕ) : ℝ) - 1 / 2 ∨ y = (((q₀ + 1) * w : ℕ) : ℝ) - 1 / 2 := by
      rcases hlo_y.eq_or_lt with h1 | h1
      · exact Or.inl h1.symm
      · rcases hhi_y.eq_or_lt with h2 | h2
        · exact Or.inr h2
        · exact absurd ⟨h1, h2⟩ hstr
    have hnot_str : ¬ (((⌊(y + 1 / 2) / cellWidth D ℓ⌋₊ * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 < y ∧
        y < (((⌊(y + 1 / 2) / cellWidth D ℓ⌋₊ + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2) := by
      rcases hcases with rfl | rfl
      · have hdiv : ((((q₀ * w : ℕ) : ℝ) - 1 / 2) + 1 / 2) / cellWidth D ℓ = (q₀ : ℝ) := by
          have : ((q₀ * w : ℕ) : ℝ) = (q₀ : ℝ) * cellWidth D ℓ := by
            dsimp only [w]; rw [cellWidth_eq]; push_cast; rfl
          rw [sub_add_cancel, this, mul_div_cancel_right₀ _ hwd_pos.ne']
        rw [hdiv, Nat.floor_natCast]; intro h; linarith
      · have hdiv : (((((q₀ + 1) * w : ℕ) : ℝ) - 1 / 2) + 1 / 2) / cellWidth D ℓ =
            ((q₀ + 1 : ℕ) : ℝ) := by
          have : (((q₀ + 1) * w : ℕ) : ℝ) = ((q₀ + 1 : ℕ) : ℝ) * cellWidth D ℓ := by
            dsimp only [w]; rw [cellWidth_eq]; push_cast; rfl
          rw [sub_add_cancel, this, mul_div_cancel_right₀ _ hwd_pos.ne']
        rw [hdiv, Nat.floor_natCast]; intro h; linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hstr,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot_str]

theorem abs_sub_snapYOnLine_le {D u m : ℕ} (hm : 1 ≤ m) (y : ℝ) :
    |snapYOnLine D u m y - y| ≤ cellWidth D (lineLevel D u) / (2 * (m : ℝ)) := by
  set ℓ := lineLevel D u
  have hwd_pos : 0 < cellWidth D ℓ := cellWidth_pos D ℓ
  unfold snapYOnLine; dsimp only [ℓ]
  split_ifs with h
  · rw [abs_sub_comm]
    have hhi_eq : (((⌊(y + 1 / 2) / cellWidth D ℓ⌋₊ * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2) +
        cellWidth D ℓ = (((⌊(y + 1 / 2) / cellWidth D ℓ⌋₊ + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) - 1 / 2 := by
      rw [cellWidth_eq]; push_cast; ring
    exact abs_sub_nearestPortal_le hwd_pos hm h.1.le (hhi_eq ▸ h.2.le)
  · rw [sub_self, abs_zero]; positivity

/-- If `snapYOnLine D u m y` falls strictly inside a level-`ℓ` cell side `(cellYMin D ℓ q,
cellYMax D ℓ q)` with `lineLevel D u ≤ ℓ ≤ D`, then it is a level-`lineLevel D u` portal on the
enclosing level-`lineLevel D u` interval AND refines to a level-`ℓ` portal. -/
theorem snapYOnLine_strict_portal {D u m ℓ q : ℕ} (hm : 1 ≤ m)
    (hℓu : lineLevel D u ≤ ℓ) (hℓD : ℓ ≤ D) {y : ℝ}
    (hlo : cellYMin D ℓ q < snapYOnLine D u m y) (hhi : snapYOnLine D u m y < cellYMax D ℓ q) :
    (∃ j_u : Fin (m + 1),
      snapYOnLine D u m y = portalCoord (cellYMin D (lineLevel D u) (q / 2 ^ (ℓ - lineLevel D u)))
        (cellWidth D (lineLevel D u)) m j_u) ∧
    (∃ j : Fin (m + 1),
      snapYOnLine D u m y = portalCoord (cellYMin D ℓ q) (cellWidth D ℓ) m j) := by
  set ℓ_u := lineLevel D u
  set q_u := q / 2 ^ (ℓ - ℓ_u)
  have hpow : 2 ^ (D - ℓ_u) = 2 ^ (ℓ - ℓ_u) * 2 ^ (D - ℓ) := by
    rw [← pow_add, show ℓ - ℓ_u + (D - ℓ) = D - ℓ_u by omega]
  have hratio_pos : 0 < 2 ^ (ℓ - ℓ_u) := Nat.two_pow_pos _
  have hlo_u : cellYMin D ℓ_u q_u ≤ cellYMin D ℓ q := by
    rw [cellYMin_eq, cellYMin_eq]
    have h1 : q_u * 2 ^ (D - ℓ_u) ≤ q * 2 ^ (D - ℓ) := by
      rw [hpow, ← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have h1R : ((q_u * 2 ^ (D - ℓ_u) : ℕ) : ℝ) ≤ ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hhi_u : cellYMax D ℓ q ≤ cellYMax D ℓ_u q_u := by
    rw [cellYMax_eq_sub, cellYMax_eq_sub]
    have h2 : (q + 1) * 2 ^ (D - ℓ) ≤ (q_u + 1) * 2 ^ (D - ℓ_u) := by
      rw [hpow, ← mul_assoc]
      have hlt := Nat.lt_mul_div_succ q hratio_pos; rw [mul_comm] at hlt
      change q < (q_u + 1) * 2 ^ (ℓ - ℓ_u) at hlt
      exact Nat.mul_le_mul_right _ (by omega)
    have h2R : (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) ≤ (((q_u + 1) * 2 ^ (D - ℓ_u) : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  set ys := snapYOnLine D u m y
  have hys_lo : cellYMin D ℓ_u q_u < ys := lt_of_le_of_lt hlo_u hlo
  have hys_hi : ys < cellYMax D ℓ_u q_u := lt_of_lt_of_le hhi hhi_u
  have hwd_pos : 0 < cellWidth D ℓ_u := cellWidth_pos D ℓ_u
  set k := ⌊(y + 1 / 2) / cellWidth D ℓ_u⌋₊
  have hstr : ((k * 2 ^ (D - ℓ_u) : ℕ) : ℝ) - 1 / 2 < y ∧
      y < (((k + 1) * 2 ^ (D - ℓ_u) : ℕ) : ℝ) - 1 / 2 := by
    by_contra hnot
    have hys_eq : ys = y := by
      dsimp only [ys]; unfold snapYOnLine; dsimp only [ℓ_u, k] at hnot ⊢
      simp only [hnot, ↓reduceIte]
    rw [hys_eq] at hys_lo hys_hi
    have hy0 : 0 ≤ y + 1 / 2 := by
      rw [cellYMin_eq] at hys_lo
      have : (0 : ℝ) ≤ ((q_u * 2 ^ (D - ℓ_u) : ℕ) : ℝ) := by positivity
      linarith
    have hk_eq : k = q_u := by
      dsimp only [k]
      rw [Nat.floor_eq_iff (div_nonneg hy0 hwd_pos.le)]
      have h1 : (q_u : ℝ) ≤ (y + 1 / 2) / cellWidth D ℓ_u := by
        rw [le_div_iff₀ hwd_pos]
        have : (q_u : ℝ) * cellWidth D ℓ_u = ((q_u * 2 ^ (D - ℓ_u) : ℕ) : ℝ) := by
          rw [cellWidth_eq]; push_cast; rfl
        rw [cellYMin_eq] at hys_lo; linarith
      have h2 : (y + 1 / 2) / cellWidth D ℓ_u < (q_u : ℝ) + 1 := by
        rw [div_lt_iff₀ hwd_pos]
        have : ((q_u : ℝ) + 1) * cellWidth D ℓ_u = (((q_u + 1) * 2 ^ (D - ℓ_u) : ℕ) : ℝ) := by
          rw [cellWidth_eq]; push_cast; rfl
        rw [cellYMax_eq_sub] at hys_hi; linarith
      exact ⟨h1, h2⟩
    rw [hk_eq] at hnot
    exact hnot ⟨by rw [cellYMin_eq] at hys_lo; exact hys_lo,
      by rw [cellYMax_eq_sub] at hys_hi; exact hys_hi⟩
  have hys_eq : ys = portalCoord (((k * 2 ^ (D - ℓ_u) : ℕ) : ℝ) - 1 / 2) (cellWidth D ℓ_u) m
      (nearestPortalIdx (((k * 2 ^ (D - ℓ_u) : ℕ) : ℝ) - 1 / 2) (cellWidth D ℓ_u) m y) := by
    dsimp only [ys]; unfold snapYOnLine; dsimp only [ℓ_u, k] at hstr ⊢
    exact ite_eq_left_iff.mpr fun h ↦ absurd hstr h
  have hmem_k := portalCoord_mem_Icc (lo := ((k * 2 ^ (D - ℓ_u) : ℕ) : ℝ) - 1 / 2) hwd_pos.le hm
    (nearestPortalIdx (((k * 2 ^ (D - ℓ_u) : ℕ) : ℝ) - 1 / 2) (cellWidth D ℓ_u) m y)
  rw [← hys_eq] at hmem_k
  have hk_hi_eq : (((k * 2 ^ (D - ℓ_u) : ℕ) : ℝ) - 1 / 2) + cellWidth D ℓ_u =
      (((k + 1) * 2 ^ (D - ℓ_u) : ℕ) : ℝ) - 1 / 2 := by
    rw [cellWidth_eq]; push_cast; ring
  have hk_eq : k = q_u := by
    have hpow_pos : 0 < 2 ^ (D - ℓ_u) := Nat.two_pow_pos _
    have h1 : k * 2 ^ (D - ℓ_u) < (q_u + 1) * 2 ^ (D - ℓ_u) := by
      have : ((k * 2 ^ (D - ℓ_u) : ℕ) : ℝ) < (((q_u + 1) * 2 ^ (D - ℓ_u) : ℕ) : ℝ) := by
        rw [cellYMax_eq_sub] at hys_hi; linarith
      exact_mod_cast this
    have h2 : q_u * 2 ^ (D - ℓ_u) < (k + 1) * 2 ^ (D - ℓ_u) := by
      have : ((q_u * 2 ^ (D - ℓ_u) : ℕ) : ℝ) < (((k + 1) * 2 ^ (D - ℓ_u) : ℕ) : ℝ) := by
        rw [cellYMin_eq] at hys_lo; linarith
      exact_mod_cast this
    nlinarith
  rw [hk_eq] at hys_eq
  set j_u := nearestPortalIdx (((q_u * 2 ^ (D - ℓ_u) : ℕ) : ℝ) - 1 / 2) (cellWidth D ℓ_u) m y
  refine ⟨⟨j_u, hys_eq⟩, ?_⟩
  exact portal_refines_level hℓu hℓD hm (dvd_mul_left _ _) j_u
    (by rw [portalCoord_eq] at hys_eq; exact hys_eq) hlo.le hhi.le

/-- Wrapper around `snapVertLine` stated directly in terms of `lineYs` and `snapYOnLine`. -/
private theorem snapVertLine_lineYs {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) (u : ℕ)
    (W : List (AtomicStep D)) (hW : ValidAtomicWalk W) :
    ∃ W' : List (AtomicStep D),
      ValidAtomicWalk W' ∧
      (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
        (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
      (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
        (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
      (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
      walkAtomicLen W' ≤ walkAtomicLen W +
        (((@Multiset.filter _ (fun y ↦ ¬ isCornerAtLevel D (lineLevel D u) y)
            (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _))
            (lineYs W u)).card : ℝ)) *
          (cellWidth D (lineLevel D u) / (m : ℝ)) ∧
      lineYs W' u = (lineYs W u).map (snapYOnLine D u m) ∧
      (∀ u' ≠ u, lineYs W' u' = lineYs W u') ∧
      (∃ extraH : List (ℕ × ℝ),
        (horizCrossList W').Perm (horizCrossList W ++ extraH) ∧
        ∀ e ∈ extraH, e.2 = (u : ℝ) - 1 / 2 ∧ lineLevel D u < lineLevel D e.1) := by
  classical
  obtain ⟨W', hval, hhd, hgl, hsub, hlen, hvc, extraH, hhc, hex⟩ := snapVertLine hD hm u W hW
  have hvis : ∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy := by
    rintro cx cy ⟨s, hs, h1, h2, h3⟩; exact ⟨s, hsub s hs, h1, h2, h3⟩
  have hcnt_le : (W.consecutivePairs.filter fun e ↦
        @decide (isStrictVertCrossAtLevel u e.1 e.2) (Classical.propDecidable _)).length ≤
      ((lineYs W u).filter fun y ↦ ¬ isCornerAtLevel D (lineLevel D u) y).card := by
    have hgen : ∀ L : List (AtomicStep D × AtomicStep D),
        (L.filter fun e ↦
          @decide (isStrictVertCrossAtLevel u e.1 e.2) (Classical.propDecidable _)).length ≤
        ((((L.filterMap fun e ↦
            if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, ptY e.1.q)
            else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then some (e.1.cx.val, ptY e.1.q)
            else none).filter fun w ↦ decide (w.1 = u)).map Prod.snd).filter
          fun y ↦ decide (¬ isCornerAtLevel D (lineLevel D u) y)).length := by
      intro L; induction L with
      | nil => simp
      | cons e tl ih =>
        rw [List.filter_cons, List.filterMap_cons]
        by_cases hst : isStrictVertCrossAtLevel u e.1 e.2
        · have hdec : @decide (isStrictVertCrossAtLevel u e.1 e.2) (Classical.propDecidable _) =
              true := decide_eq_true hst
          have hnotc : ¬ isCornerAtLevel D (lineLevel D u) (ptY e.1.q) := by
            intro hc
            exact not_strict_of_isCornerAtLevel le_rfl hc
              (e.1.cy.val / 2 ^ (D - lineLevel D u))
              ⟨hst.2.1, by
                have hv1 : intervalBase D (lineLevel D u) e.1.cy.val +
                    2 ^ (D - lineLevel D u) =
                    (e.1.cy.val / 2 ^ (D - lineLevel D u) + 1) * 2 ^ (D - lineLevel D u) := by
                  rw [intervalBase_eq]; ring
                have h2 := hst.2.2
                rw [hv1] at h2; exact h2⟩
          rcases hst.1.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · have h1 : e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val := ⟨hst.1.1, by omega⟩
            simp only [hdec, ↓reduceIte, List.length_cons, h1, and_self, List.filter_cons, hr,
              decide_true, List.map_cons, decide_eq_true hnotc]
            omega
          · have h1 : ¬ (e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val) := fun h ↦ by omega
            have h2 : e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val := ⟨hst.1.1, by omega⟩
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hdec h,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
            simp only [List.length_cons, List.filter_cons, hl, decide_true, ↓reduceIte,
              List.map_cons, decide_eq_true hnotc]
            omega
        · have hdec : @decide (isStrictVertCrossAtLevel u e.1 e.2) (Classical.propDecidable _) =
              false := decide_eq_false hst
          simp only [hdec, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · simp only [List.filter_cons]
            split_ifs
            · simp only [List.map_cons, List.filter_cons]
              split_ifs
              · simp only [List.length_cons]; omega
              · exact ih
            · exact ih
          · simp only [List.filter_cons]
            split_ifs
            · simp only [List.map_cons, List.filter_cons]
              split_ifs
              · simp only [List.length_cons]; omega
              · exact ih
            · exact ih
          · exact ih
    have h1 := hgen W.consecutivePairs
    rw [lineYs_eq, vertCrossList_eq_filterMap]
    rw [Multiset.filter_coe, Multiset.coe_card]
    exact h1
  have hvc_map : vertCrossList W' = (vertCrossList W).map
      (fun w ↦ (w.1, if w.1 = u then snapYOnLine D u m w.2 else w.2)) := by
    rw [hvc, vertCrossList_eq_filterMap]
    rw [List.map_filterMap]
    refine List.filterMap_congr fun e _ ↦ ?_
    have hcy := (inLeafCell_iff D e.1.cx e.1.cy e.1.q).mp e.1.hq
    have heq := snapYAtLevel_eq_snapYOnLine (D := D) (u := u) (m := m) hcy.2.2.1 hcy.2.2.2
    split_ifs <;> simp_all [Option.map]
  refine ⟨W', hval,
    fun hne ↦ by rw [hhd hne]; exact ⟨rfl, rfl, rfl⟩,
    fun hne ↦ by rw [hgl hne]; exact ⟨rfl, rfl, rfl⟩,
    hvis, ?_, ?_, ?_, ⟨extraH, hhc, hex⟩⟩
  · have hcntR : ((W.consecutivePairs.filter fun e ↦
        @decide (isStrictVertCrossAtLevel u e.1 e.2) (Classical.propDecidable _)).length : ℝ) ≤
      (((lineYs W u).filter fun y ↦ ¬ isCornerAtLevel D (lineLevel D u) y).card : ℝ) := by
      exact_mod_cast hcnt_le
    have hcoeff : 0 ≤ cellWidth D (lineLevel D u) / (m : ℝ) := by
      have := cellWidth_pos D (lineLevel D u); positivity
    exact hlen.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcntR hcoeff))
  · rw [lineYs_eq, lineYs_eq, hvc_map, List.filter_map, List.map_map]
    dsimp only [Function.comp_def]
    rw [Multiset.map_coe]
    refine congrArg (fun L : List ℝ ↦ (L : Multiset ℝ)) ?_
    have hgen : ∀ L : List (ℕ × ℝ),
        (L.filter fun w ↦ decide (w.1 = u)).map
          (fun w ↦ if w.1 = u then snapYOnLine D u m w.2 else w.2) =
        ((L.filter fun w ↦ decide (w.1 = u)).map Prod.snd).map (snapYOnLine D u m) := by
      intro L; induction L with
      | nil => simp
      | cons w tl ih =>
        rw [List.filter_cons]
        by_cases hu : w.1 = u <;> simp [hu, ih]
    exact hgen (vertCrossList W)
  · intro u' hu'
    rw [lineYs_eq, lineYs_eq, hvc_map, List.filter_map, List.map_map]
    congr 1
    have hgen : ∀ L : List (ℕ × ℝ),
        (L.filter fun w ↦ decide (w.1 = u')).map
          (fun w ↦ if w.1 = u then snapYOnLine D u m w.2 else w.2) =
        (L.filter fun w ↦ decide (w.1 = u')).map Prod.snd := by
      intro L; induction L with
      | nil => simp
      | cons w tl ih =>
        rw [List.filter_cons]
        by_cases hu'w : w.1 = u'
        · simp [hu'w, hu', ih]
        · simp [hu'w, ih]
    exact hgen (vertCrossList W)

end SnapHelpers

/-! ### Full Three-Phase Arora Patching (`phase1Vert`, `phase2Horiz`, `phase3Corners`) -/

section Phases123

private theorem patchAllVertLinesBottomUp {D R : ℕ} (hD : 1 ≤ D) (hR : 2 ≤ R) :
    ∀ (n : ℕ), n ≤ 2 ^ D - 1 → ∀ (W : List (AtomicStep D)) (hW : ValidAtomicWalk W),
      ∃ W' : List (AtomicStep D),
        ValidAtomicWalk W' ∧
        (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
          (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
        (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
          (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
        (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
        walkAtomicLen W' ≤ walkAtomicLen W +
          ∑ u ∈ Finset.Icc 1 n, ∑ ℓ ∈ Finset.Icc (lineLevel D u) D,
            6 * cellWidth D ℓ * ((simPatchBottomUp D R (lineLevel D u) (lineYs W u)).2 ℓ : ℝ) ∧
        (∀ u, 1 ≤ u → u ≤ n →
          lineYs W' u = (simPatchBottomUp D R (lineLevel D u) (lineYs W u)).1) ∧
        (∀ u, n < u → lineYs W' u = lineYs W u) ∧
        (∃ extraH : List (ℕ × ℝ),
          (horizCrossList W').Perm (horizCrossList W ++ extraH) ∧
          ∀ e ∈ extraH, ∃ u : ℕ, 1 ≤ u ∧ u < 2 ^ D ∧ e.2 = (u : ℝ) - 1 / 2 ∧
            lineLevel D u < lineLevel D e.1) := by
  intro n; induction n with
  | zero =>
    intro _ W hW
    exact ⟨W, hW, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ h ↦ h,
      by simp, fun _ h1 h2 ↦ by omega, fun _ _ ↦ rfl, ⟨[], by simp, fun _ h ↦ by cases h⟩⟩
  | succ n ih =>
    intro hn W hW
    obtain ⟨W₁, h1_val, h1_hd, h1_gl, h1_vis, h1_len, h1_yle, h1_ygt, ex₁, h1_hc, h1_ex⟩ :=
      ih (by omega) W hW
    set u := n + 1
    have hu1 : 1 ≤ u := by omega
    have huD : u < 2 ^ D := by have := Nat.two_pow_pos D; omega
    have hℓu_bds := lineLevel_bounds hD u
    obtain ⟨W₂, h2_val, h2_hd, h2_gl, h2_vis, h2_len, h2_yu, h2_yo, ex₂, h2_hc, h2_ex⟩ :=
      patchVertLineBottomUp hD hR u hu1 huD (D + 1 - lineLevel D u) le_rfl W₁ h1_val
    have hsub : D + 1 - (D + 1 - lineLevel D u) = lineLevel D u := by omega
    have hy1_u : lineYs W₁ u = lineYs W u := h1_ygt u (by omega)
    rw [hsub, hy1_u] at h2_len
    rw [hy1_u] at h2_yu
    have hIcc : Finset.Icc 1 (n + 1) = insert u (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp only [u]; omega
    have hnot : u ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; dsimp only [u]; omega
    refine ⟨W₂, h2_val,
      head_eq_trans hW.1 h1_val.1 h1_hd h2_hd,
      getLast_eq_trans hW.1 h1_val.1 h1_gl h2_gl,
      fun cx cy h ↦ h2_vis cx cy (h1_vis cx cy h), ?_, ?_, ?_,
      ⟨ex₁ ++ ex₂,
        h2_hc.trans ((h1_hc.append (List.Perm.refl _)).trans (by rw [List.append_assoc])),
        fun e he ↦ ?_⟩⟩
    · rw [hIcc, Finset.sum_insert hnot]
      rw [simPatchBottomUp_eq_aux]
      linarith
    · intro u' h1 h2
      by_cases heq : u' = u
      · subst heq; rw [simPatchBottomUp_eq_aux]; exact h2_yu
      · rw [h2_yo u' heq]; exact h1_yle u' h1 (by omega)
    · intro u' hgt
      rw [h2_yo u' (by omega)]; exact h1_ygt u' (by omega)
    · rcases List.mem_append.mp he with h | h
      · exact h1_ex e h
      · obtain ⟨hx, hlt⟩ := h2_ex e h
        exact ⟨u, hu1, huD, hx, hlt⟩

private theorem snapAllVertLines {D m : ℕ} (hD : 1 ≤ D) (hm : 1 ≤ m) :
    ∀ (n : ℕ), n ≤ 2 ^ D - 1 → ∀ (W : List (AtomicStep D)) (hW : ValidAtomicWalk W),
      ∃ W' : List (AtomicStep D),
        ValidAtomicWalk W' ∧
        (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
          (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
        (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
          (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
        (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
        walkAtomicLen W' ≤ walkAtomicLen W +
          ∑ u ∈ Finset.Icc 1 n,
            (((@Multiset.filter _ (fun y ↦ ¬ isCornerAtLevel D (lineLevel D u) y)
                (fun _ ↦ @instDecidableNot _ (Classical.propDecidable _))
                (lineYs W u)).card : ℝ)) *
              (cellWidth D (lineLevel D u) / (m : ℝ)) ∧
        (∀ u, 1 ≤ u → u ≤ n → lineYs W' u = (lineYs W u).map (snapYOnLine D u m)) ∧
        (∀ u, n < u → lineYs W' u = lineYs W u) ∧
        (∃ extraH : List (ℕ × ℝ),
          (horizCrossList W').Perm (horizCrossList W ++ extraH) ∧
          ∀ e ∈ extraH, ∃ u : ℕ, 1 ≤ u ∧ u < 2 ^ D ∧ e.2 = (u : ℝ) - 1 / 2 ∧
            lineLevel D u < lineLevel D e.1) := by
  classical
  intro n; induction n with
  | zero =>
    intro _ W hW
    exact ⟨W, hW, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ h ↦ h,
      by simp, fun _ h1 h2 ↦ by omega, fun _ _ ↦ rfl, ⟨[], by simp, fun _ h ↦ by cases h⟩⟩
  | succ n ih =>
    intro hn W hW
    obtain ⟨W₁, h1_val, h1_hd, h1_gl, h1_vis, h1_len, h1_yle, h1_ygt, ex₁, h1_hc, h1_ex⟩ :=
      ih (by omega) W hW
    set u := n + 1
    have hu1 : 1 ≤ u := by omega
    have huD : u < 2 ^ D := by have := Nat.two_pow_pos D; omega
    obtain ⟨W₂, h2_val, h2_hd, h2_gl, h2_vis, h2_len, h2_yu, h2_yo, ex₂, h2_hc, h2_ex⟩ :=
      snapVertLine_lineYs hD hm u W₁ h1_val
    have hy1_u : lineYs W₁ u = lineYs W u := h1_ygt u (by omega)
    rw [hy1_u] at h2_len h2_yu
    have hIcc : Finset.Icc 1 (n + 1) = insert u (Finset.Icc 1 n) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; dsimp only [u]; omega
    have hnot : u ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; dsimp only [u]; omega
    refine ⟨W₂, h2_val,
      head_eq_trans hW.1 h1_val.1 h1_hd h2_hd,
      getLast_eq_trans hW.1 h1_val.1 h1_gl h2_gl,
      fun cx cy h ↦ h2_vis cx cy (h1_vis cx cy h), ?_, ?_, ?_,
      ⟨ex₁ ++ ex₂,
        h2_hc.trans ((h1_hc.append (List.Perm.refl _)).trans (by rw [List.append_assoc])),
        fun e he ↦ ?_⟩⟩
    · rw [hIcc, Finset.sum_insert hnot]; linarith
    · intro u' h1 h2
      by_cases heq : u' = u
      · subst heq; exact h2_yu
      · rw [h2_yo u' heq]; exact h1_yle u' h1 (by omega)
    · intro u' hgt
      rw [h2_yo u' (by omega)]; exact h1_ygt u' (by omega)
    · rcases List.mem_append.mp he with h | h
      · exact h1_ex e h
      · obtain ⟨hx, hlt⟩ := h2_ex e h
        exact ⟨u, hu1, huD, hx, hlt⟩

/-- **2-Case Strict-Interior Bound After Snapping + Dedup**:
Given `W₁a'` (with `≤ R` crossings per level-`ℓ` open interval and count `≤ 4` at every point) and
`W₁c` with `lineYs W₁c u ≤ (lineYs W₁a' u).map (snapYOnLine D u m)` and count `≤ 4` at every point,
every level-`ℓ` open interval (`lineLevel D u ≤ ℓ ≤ D`) contains `≤ 3 * R + 8` elements of
`lineYs W₁c u`. -/
private theorem strict_interior_bound_after_snap {D R m u ℓ q : ℕ}
    (hm : 1 ≤ m) (hℓu : lineLevel D u ≤ ℓ) (hℓD : ℓ ≤ D) (hq : q < 2 ^ ℓ)
    {W₁a' W₁c : List (AtomicStep D)}
    (hsub : lineYs W₁c u ≤ (lineYs W₁a' u).map (snapYOnLine D u m))
    (hR_a' : ∀ q' < 2 ^ ℓ, ((lineYs W₁a' u).filter fun y ↦
      cellYMin D ℓ q' < y ∧ y < cellYMax D ℓ q').card ≤ R)
    (h4_a' : ∀ y₀ : ℝ, (lineYs W₁a' u).count y₀ ≤ 4)
    (h4_c : ∀ y₀ : ℝ, (lineYs W₁c u).count y₀ ≤ 4) :
    ((lineYs W₁c u).filter fun y ↦ cellYMin D ℓ q < y ∧ y < cellYMax D ℓ q).card ≤
      3 * R + 8 := by
  classical
  set lo := cellYMin D ℓ q
  set hi := cellYMax D ℓ q
  set w := cellWidth D ℓ
  set s := cellWidth D (lineLevel D u) / (m : ℝ)
  have hwd_pos : 0 < w := cellWidth_pos D ℓ
  have hs_pos : 0 < s := div_pos (cellWidth_pos D (lineLevel D u)) (by positivity)
  have hhi_eq : hi = lo + w := cellYMax_eq D ℓ q
  by_cases hws : w ≤ s
  · -- Case 1: `w ≤ s` → at most 1 snapped portal lies strictly in `(lo, hi)`, so card `≤ 4`.
    set M := (lineYs W₁c u).filter fun y ↦ lo < y ∧ y < hi
    have hall_eq : ∀ y₁ ∈ M, ∀ y₂ ∈ M, y₁ = y₂ := by
      intro y₁ hy₁ y₂ hy₂
      obtain ⟨hm1, hlo1, hhi1⟩ := Multiset.mem_filter.mp hy₁
      obtain ⟨hm2, hlo2, hhi2⟩ := Multiset.mem_filter.mp hy₂
      obtain ⟨z₁, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hsub hm1)
      obtain ⟨z₂, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hsub hm2)
      obtain ⟨⟨j₁, hj₁⟩, _⟩ := snapYOnLine_strict_portal hm hℓu hℓD hlo1 hhi1
      obtain ⟨⟨j₂, hj₂⟩, _⟩ := snapYOnLine_strict_portal hm hℓu hℓD hlo2 hhi2
      have hdiff_lt : |snapYOnLine D u m z₁ - snapYOnLine D u m z₂| < w := by
        rw [abs_lt]; constructor <;> linarith
      rw [hj₁, hj₂] at hdiff_lt ⊢
      rw [portalCoord_eq, portalCoord_eq] at hdiff_lt ⊢
      by_cases hj : j₁.val = j₂.val
      · rw [hj]
      · exfalso
        have hstep : (1 : ℝ) ≤ |(j₁.val : ℝ) - (j₂.val : ℝ)| := by
          rcases lt_or_gt_of_ne hj with hlt | hgt
          · have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hcalc : |cellYMin D (lineLevel D u) (q / 2 ^ (ℓ - lineLevel D u)) +
            (j₁.val : ℝ) * cellWidth D (lineLevel D u) / (m : ℝ) -
            (cellYMin D (lineLevel D u) (q / 2 ^ (ℓ - lineLevel D u)) +
              (j₂.val : ℝ) * cellWidth D (lineLevel D u) / (m : ℝ))| =
            |(j₁.val : ℝ) - (j₂.val : ℝ)| * s := by
          have : cellYMin D (lineLevel D u) (q / 2 ^ (ℓ - lineLevel D u)) +
              (j₁.val : ℝ) * cellWidth D (lineLevel D u) / (m : ℝ) -
              (cellYMin D (lineLevel D u) (q / 2 ^ (ℓ - lineLevel D u)) +
                (j₂.val : ℝ) * cellWidth D (lineLevel D u) / (m : ℝ)) =
              ((j₁.val : ℝ) - (j₂.val : ℝ)) * s := by dsimp only [s]; ring
          rw [this, abs_mul, abs_of_pos hs_pos]
        rw [hcalc] at hdiff_lt
        nlinarith
    by_cases hemp : M = 0
    · rw [hemp]; simp
    · obtain ⟨y₀, hy₀⟩ := Multiset.exists_mem_of_ne_zero hemp
      have hcard : M.card ≤ 4 := by
        refine (multiset_card_le_of_mem_finset M {y₀} 4 ?_ ?_).trans (by simp)
        · intro y hy; exact Finset.mem_singleton.mpr (hall_eq y hy y₀ hy₀)
        · intro y _
          exact (Multiset.count_le_of_le y (Multiset.filter_le _ _)).trans (h4_c y)
      omega
  · -- Case 2: `s < w` → preimage lies in 5 disjoint buckets summing to `≤ 3 * R + 8`.
    have hsw : s < w := lt_of_not_ge hws
    have hle_b : ((lineYs W₁c u).filter fun y ↦ lo < y ∧ y < hi).card ≤
        ((lineYs W₁a' u).filter fun y ↦
          lo < snapYOnLine D u m y ∧ snapYOnLine D u m y < hi).card := by
      calc ((lineYs W₁c u).filter fun y ↦ lo < y ∧ y < hi).card
          ≤ (((lineYs W₁a' u).map (snapYOnLine D u m)).filter fun y ↦ lo < y ∧ y < hi).card :=
            Multiset.card_le_card (Multiset.filter_le_filter _ hsub)
        _ = ((lineYs W₁a' u).filter fun y ↦
              lo < snapYOnLine D u m y ∧ snapYOnLine D u m y < hi).card := by
            rw [Multiset.filter_map, Multiset.card_map]; rfl
    have hpre : ((lineYs W₁a' u).filter fun y ↦
          lo < snapYOnLine D u m y ∧ snapYOnLine D u m y < hi).card ≤
        ((lineYs W₁a' u).filter fun y ↦ lo - w < y ∧ y < hi + w).card := by
      refine multiset_card_filter_le_of_imp _ _ _ fun y _ ⟨h1, h2⟩ ↦ ?_
      have hdist := abs_sub_snapYOnLine_le (D := D) (u := u) hm y
      have hs2 : cellWidth D (lineLevel D u) / (2 * (m : ℝ)) = s / 2 := by dsimp only [s]; ring
      rw [hs2, abs_le] at hdist
      exact ⟨by linarith, by linarith⟩
    have hleft : ((lineYs W₁a' u).filter fun y ↦ lo - w < y ∧ y < lo).card ≤ R := by
      by_cases hq0 : q = 0
      · have h0 : (lineYs W₁a' u).filter (fun y ↦ lo - w < y ∧ y < lo) = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro y hy
          obtain ⟨hmem, _, hlt⟩ := Multiset.mem_filter.mp hy
          have hbd := (lineYs_mem_bounds hmem).1
          have hlo0 : lo = -(1 / 2 : ℝ) := by dsimp only [lo]; rw [cellYMin_eq]; simp [hq0]
          linarith
        rw [h0]; simp
      · have hlo_prev : lo - w = cellYMin D ℓ (q - 1) := by
          dsimp only [lo, w]; rw [cellYMin_eq, cellYMin_eq, cellWidth_eq]
          have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
          push_cast; rw [hq1]; ring
        have hhi_prev : lo = cellYMax D ℓ (q - 1) := by
          dsimp only [lo]; rw [cellYMin_eq, cellYMax_eq_sub]
          have hq1 : q - 1 + 1 = q := by omega
          rw [hq1]
        rw [hlo_prev, hhi_prev]
        exact hR_a' (q - 1) (by omega)
    have hright : ((lineYs W₁a' u).filter fun y ↦ hi < y ∧ y < hi + w).card ≤ R := by
      by_cases hqtop : q + 1 = 2 ^ ℓ
      · have h0 : (lineYs W₁a' u).filter (fun y ↦ hi < y ∧ y < hi + w) = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro y hy
          obtain ⟨hmem, hgt, _⟩ := Multiset.mem_filter.mp hy
          have hbd := (lineYs_mem_bounds hmem).2
          have hhi_top : hi = (2 ^ D : ℝ) - 1 / 2 := by
            dsimp only [hi]; rw [cellYMax_eq_sub, hqtop, ← pow_add, Nat.add_sub_cancel' hℓD]
            push_cast; ring
          linarith
        rw [h0]; simp
      · have hlo_next : hi = cellYMin D ℓ (q + 1) := rfl
        have hhi_next : hi + w = cellYMax D ℓ (q + 1) := by
          dsimp only [hi, w]; rw [cellYMax_eq_sub, cellYMax_eq_sub, cellWidth_eq]; push_cast; ring
        rw [hhi_next, hlo_next]
        exact hR_a' (q + 1) (by omega)
    have hmid : ((lineYs W₁a' u).filter fun y ↦ lo < y ∧ y < hi).card ≤ R := hR_a' q hq
    have hpt_lo : ((lineYs W₁a' u).filter fun y ↦ y = lo).card ≤ 4 := by
      rw [card_filter_eq_count]; exact h4_a' lo
    have hpt_hi : ((lineYs W₁a' u).filter fun y ↦ y = hi).card ≤ 4 := by
      rw [card_filter_eq_count]; exact h4_a' hi
    have h5 : ((lineYs W₁a' u).filter fun y ↦ lo - w < y ∧ y < hi + w).card ≤
        ((lineYs W₁a' u).filter fun y ↦ lo - w < y ∧ y < lo).card +
        ((lineYs W₁a' u).filter fun y ↦ y = lo).card +
        ((lineYs W₁a' u).filter fun y ↦ lo < y ∧ y < hi).card +
        ((lineYs W₁a' u).filter fun y ↦ y = hi).card +
        ((lineYs W₁a' u).filter fun y ↦ hi < y ∧ y < hi + w).card := by
      have himp : ∀ y ∈ lineYs W₁a' u, lo - w < y ∧ y < hi + w →
          (lo - w < y ∧ y < lo) ∨
            (y = lo ∨ ((lo < y ∧ y < hi) ∨ (y = hi ∨ (hi < y ∧ y < hi + w)))) := by
        intro y _ ⟨h1, h2⟩
        rcases lt_trichotomy y lo with hlt | rfl | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · rcases lt_trichotomy y hi with hlt2 | rfl | hgt2
          · exact Or.inr (Or.inr (Or.inl ⟨hgt, hlt2⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hgt2, h2⟩)))
      have ha := multiset_card_filter_le_of_imp (lineYs W₁a' u) _ _ himp
      have hb := multiset_card_filter_or_le (lineYs W₁a' u) (fun y ↦ lo - w < y ∧ y < lo)
        (fun y ↦ y = lo ∨ ((lo < y ∧ y < hi) ∨ (y = hi ∨ (hi < y ∧ y < hi + w))))
      have hc := multiset_card_filter_or_le (lineYs W₁a' u) (fun y ↦ y = lo)
        (fun y ↦ (lo < y ∧ y < hi) ∨ (y = hi ∨ (hi < y ∧ y < hi + w)))
      have hd := multiset_card_filter_or_le (lineYs W₁a' u) (fun y ↦ lo < y ∧ y < hi)
        (fun y ↦ y = hi ∨ (hi < y ∧ y < hi + w))
      have he := multiset_card_filter_or_le (lineYs W₁a' u) (fun y ↦ y = hi)
        (fun y ↦ hi < y ∧ y < hi + w)
      omega
    omega

/-- **Phase 1 (Vertical Patching + Dedup + Snapping + Dedup)**, parametrized by a corner split
`lineYs W u = S₀ u + C u` (where `C u` consists solely of level-`lineLevel D u` corners, hence
incurs zero patching triggers and zero snapping cost). -/
theorem phase1Vert {D R m : ℕ} (hD : 1 ≤ D) (hR : 2 ≤ R) (hm : 1 ≤ m)
    (W : List (AtomicStep D)) (hW : ValidAtomicWalk W)
    (S₀ C : ℕ → Multiset ℝ)
    (hsplit : ∀ u, 1 ≤ u → u < 2 ^ D → lineYs W u = S₀ u + C u)
    (hC : ∀ u, 1 ≤ u → u < 2 ^ D → ∀ y ∈ C u, isCornerAtLevel D (lineLevel D u) y) :
    ∃ W₁ : List (AtomicStep D),
      ValidAtomicWalk W₁ ∧
      (∀ hW₁ : W₁ ≠ [], (W₁.head hW₁).cx = (W.head hW.1).cx ∧
        (W₁.head hW₁).cy = (W.head hW.1).cy ∧ (W₁.head hW₁).p = (W.head hW.1).p) ∧
      (∀ hW₁ : W₁ ≠ [], (W₁.getLast hW₁).cx = (W.getLast hW.1).cx ∧
        (W₁.getLast hW₁).cy = (W.getLast hW.1).cy ∧ (W₁.getLast hW₁).q = (W.getLast hW.1).q) ∧
      (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W₁ cx cy) ∧
      walkAtomicLen W₁ ≤ walkAtomicLen W +
        ∑ u ∈ Finset.Ico 1 (2 ^ D),
          ((∑ ℓ ∈ Finset.Icc (lineLevel D u) D,
              6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (S₀ u)).2 ℓ : ℝ)) +
            ((S₀ u).card : ℝ) * (cellWidth D (lineLevel D u) / (m : ℝ))) ∧
      (∀ u, 1 ≤ u → u < 2 ^ D → ∀ ℓ, lineLevel D u ≤ ℓ → ℓ ≤ D → ∀ q < 2 ^ ℓ,
        ((lineYs W₁ u).filter fun y ↦ cellYMin D ℓ q < y ∧ y < cellYMax D ℓ q).card ≤ 3 * R + 8 ∧
        (∀ y ∈ lineYs W₁ u, cellYMin D ℓ q < y → y < cellYMax D ℓ q →
          ∃ j : Fin (m + 1), y = portalCoord (cellYMin D ℓ q) (cellWidth D ℓ) m j)) ∧
      (∃ extraH : List (ℕ × ℝ),
        (horizCrossList W₁).Perm (horizCrossList W ++ extraH) ∧
        ∀ e ∈ extraH, ∃ u : ℕ, 1 ≤ u ∧ u < 2 ^ D ∧ e.2 = (u : ℝ) - 1 / 2 ∧
          lineLevel D u < lineLevel D e.1) := by
  classical
  have h2D_pos : 1 ≤ 2 ^ D := Nat.two_pow_pos D
  have hIco_eq : Finset.Icc 1 (2 ^ D - 1) = Finset.Ico 1 (2 ^ D) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  -- Step 1: Bottom-up patching across all vertical lines `1 ≤ u < 2^D`.
  obtain ⟨W₁a, ha_val, ha_hd, ha_gl, ha_vis, ha_len, ha_yu, _, ex₁, ha_hc, ha_ex⟩ :=
    patchAllVertLinesBottomUp hD hR (2 ^ D - 1) le_rfl W hW
  -- Step 2: 0-cost vertical deduplication (forces point multiplicity ≤ 4 before snapping).
  obtain ⟨W₁a', ha'_val, ha'_hd, ha'_gl, ha'_vis, ha'_len, ha'_le, ha'_cnt, ha'_hcc⟩ :=
    dedupVertCrossRow W₁a ha_val
  -- Step 3: Snap all strict-interior crossings on all vertical lines `1 ≤ u < 2^D`.
  obtain ⟨W₁b, hb_val, hb_hd, hb_gl, hb_vis, hb_len, hb_yu, _, ex₂, hb_hc, hb_ex⟩ :=
    snapAllVertLines hD hm (2 ^ D - 1) le_rfl W₁a' ha'_val
  -- Step 4: 0-cost vertical deduplication (forces point multiplicity ≤ 4 after snapping).
  obtain ⟨W₁c, hc_val, hc_hd, hc_gl, hc_vis, hc_len, hc_le, hc_cnt, hc_hcc⟩ :=
    dedupVertCrossRow W₁b hb_val
  have ha'_hc_perm : (horizCrossList W₁a').Perm (horizCrossList W₁a) := by
    rw [horizCrossList_eq_map_colList, horizCrossList_eq_map_colList]
    exact ha'_hcc.map _
  have hc_hc_perm : (horizCrossList W₁c).Perm (horizCrossList W₁b) := by
    rw [horizCrossList_eq_map_colList, horizCrossList_eq_map_colList]
    exact hc_hcc.map _
  refine ⟨W₁c, hc_val,
    fun hne ↦ by
      obtain ⟨a1, b1, c1⟩ := hc_hd hne; obtain ⟨a2, b2, c2⟩ := hb_hd hb_val.1
      obtain ⟨a3, b3, c3⟩ := ha'_hd ha'_val.1; obtain ⟨a4, b4, c4⟩ := ha_hd ha_val.1
      exact ⟨a1.trans (a2.trans (a3.trans a4)), b1.trans (b2.trans (b3.trans b4)),
        c1.trans (c2.trans (c3.trans c4))⟩,
    fun hne ↦ by
      obtain ⟨a1, b1, c1⟩ := hc_gl hne; obtain ⟨a2, b2, c2⟩ := hb_gl hb_val.1
      obtain ⟨a3, b3, c3⟩ := ha'_gl ha'_val.1; obtain ⟨a4, b4, c4⟩ := ha_gl ha_val.1
      exact ⟨a1.trans (a2.trans (a3.trans a4)), b1.trans (b2.trans (b3.trans b4)),
        c1.trans (c2.trans (c3.trans c4))⟩,
    fun cx cy h ↦ hc_vis cx cy (hb_vis cx cy (ha'_vis cx cy (ha_vis cx cy h))), ?_, ?_, ?_⟩
  · -- Length bound: patching triggers + snapping strict crossings, both independent of corners `C`.
    rw [hIco_eq] at ha_len hb_len
    have hpatch_eq : ∑ u ∈ Finset.Ico 1 (2 ^ D), ∑ ℓ ∈ Finset.Icc (lineLevel D u) D,
          6 * cellWidth D ℓ * ((simPatchBottomUp D R (lineLevel D u) (lineYs W u)).2 ℓ : ℝ) =
        ∑ u ∈ Finset.Ico 1 (2 ^ D), ∑ ℓ ∈ Finset.Icc (lineLevel D u) D,
          6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (S₀ u)).2 ℓ : ℝ) := by
      refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      obtain ⟨hu1, huD⟩ := Finset.mem_Ico.mp hu
      obtain ⟨hℓu, hℓD⟩ := Finset.mem_Icc.mp hℓ
      have hlu_bds := lineLevel_bounds hD u
      rw [hsplit u hu1 huD]
      have hadd := simPatchBottomUp_add_corners (R := R) (hC u hu1 huD) (S₀ u)
      have h2 : (simPatchBottomUp D R (lineLevel D u) (S₀ u + C u)).2 ℓ =
          (simPatchBottomUp D R (lineLevel D u) (S₀ u)).2 ℓ := by rw [hadd]
      rw [h2, simPatchBottomUp_prefix hlu_bds.1 hℓu hℓD]
    have hsnap_le : ∑ u ∈ Finset.Ico 1 (2 ^ D),
          (((lineYs W₁a' u).filter fun y ↦ ¬ isCornerAtLevel D (lineLevel D u) y).card : ℝ) *
            (cellWidth D (lineLevel D u) / (m : ℝ)) ≤
        ∑ u ∈ Finset.Ico 1 (2 ^ D),
          ((S₀ u).card : ℝ) * (cellWidth D (lineLevel D u) / (m : ℝ)) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      obtain ⟨hu1, huD⟩ := Finset.mem_Ico.mp hu
      have hlu_bds := lineLevel_bounds hD u
      have hcard_le : ((lineYs W₁a' u).filter fun y ↦
            ¬ isCornerAtLevel D (lineLevel D u) y).card ≤ (S₀ u).card := by
        have hle1 := Multiset.card_le_card (Multiset.filter_le_filter
          (fun y ↦ ¬ isCornerAtLevel D (lineLevel D u) y)
          (lineYs_le_of_vertCrossRowList_le ha'_le u))
        rw [ha_yu u hu1 (by omega), hsplit u hu1 huD] at hle1
        have hadd := simPatchBottomUp_add_corners (R := R) (hC u hu1 huD) (S₀ u)
        rw [hadd, Multiset.filter_add] at hle1
        have hC0 : (C u).filter (fun y ↦ ¬ isCornerAtLevel D (lineLevel D u) y) = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]
          intro y hy
          exact (Multiset.mem_filter.mp hy).2 (hC u hu1 huD y (Multiset.mem_filter.mp hy).1)
        rw [hC0, add_zero] at hle1
        have hle2 := Multiset.card_le_card (Multiset.filter_le
          (fun y ↦ ¬ isCornerAtLevel D (lineLevel D u) y)
          (simPatchBottomUp D R (lineLevel D u) (S₀ u)).1)
        have hle3 : (simPatchBottomUp D R (lineLevel D u) (S₀ u)).1.card ≤ (S₀ u).card :=
          simPatchBottomUp_card_le hR hlu_bds.1 (S₀ u)
        omega
      have hcardR : (((lineYs W₁a' u).filter fun y ↦
            ¬ isCornerAtLevel D (lineLevel D u) y).card : ℝ) ≤ ((S₀ u).card : ℝ) := by
        exact_mod_cast hcard_le
      have hcoeff : 0 ≤ cellWidth D (lineLevel D u) / (m : ℝ) := by
        have := cellWidth_pos D (lineLevel D u); positivity
      exact mul_le_mul_of_nonneg_right hcardR hcoeff
    rw [Finset.sum_add_distrib]
    linarith
  · -- Strict-interior crossing bound `≤ 3 * R + 8` & level-`ℓ` portal membership.
    intro u hu1 huD ℓ hℓu hℓD q hq
    have hlu_bds := lineLevel_bounds hD u
    have hsub_c : lineYs W₁c u ≤ (lineYs W₁a' u).map (snapYOnLine D u m) := by
      have h1 := lineYs_le_of_vertCrossRowList_le hc_le u
      rwa [hb_yu u hu1 (by omega)] at h1
    constructor
    · refine strict_interior_bound_after_snap hm hℓu hℓD hq hsub_c ?_
        (count_lineYs_le_four ha'_cnt u) (count_lineYs_le_four hc_cnt u)
      intro q' hq'
      have hle_a' := Multiset.card_le_card (Multiset.filter_le_filter
        (fun y ↦ cellYMin D ℓ q' < y ∧ y < cellYMax D ℓ q')
        (lineYs_le_of_vertCrossRowList_le ha'_le u))
      rw [ha_yu u hu1 (by omega)] at hle_a'
      exact hle_a'.trans (simPatchBottomUp_bound hR hlu_bds.1 hℓu hℓD (lineYs W u) q' hq')
    · intro y hy hlo hhi
      obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hsub_c hy)
      exact (snapYOnLine_strict_portal hm hℓu hℓD hlo hhi).2
  · -- Added horizontal crossings are strictly finer corners `(v, u - 1/2)`.
    refine ⟨ex₁ ++ ex₂, ?_, fun e he ↦ ?_⟩
    · refine hc_hc_perm.trans (hb_hc.trans ?_)
      refine ((ha'_hc_perm.trans ha_hc).append (List.Perm.refl ex₂)).trans ?_
      rw [List.append_assoc]
    · rcases List.mem_append.mp he with h | h
      · exact ha_ex e h
      · exact hb_ex e h

/-- **Phase 3 (0-cost corner deduplication in both axes)** followed by the cell-side crossing bound
`≤ 3 * R + 12` and portal membership for EVERY cell side at EVERY level `1 ≤ ℓ ≤ D`. -/
theorem fullAroraPatch {D R m : ℕ} (hD : 1 ≤ D) (hR : 2 ≤ R) (hm : 1 ≤ m)
    (W : List (AtomicStep D)) (hW : ValidAtomicWalk W) :
    ∃ W' : List (AtomicStep D),
      ValidAtomicWalk W' ∧
      (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
        (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
      (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
        (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
      (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
      walkAtomicLen W' ≤ walkAtomicLen W +
        (∑ u ∈ Finset.Ico 1 (2 ^ D),
          ((∑ ℓ ∈ Finset.Icc (lineLevel D u) D,
              6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (lineYs W u)).2 ℓ : ℝ)) +
            ((lineYs W u).card : ℝ) * (cellWidth D (lineLevel D u) / (m : ℝ)))) +
        (∑ v ∈ Finset.Ico 1 (2 ^ D),
          ((∑ ℓ ∈ Finset.Icc (lineLevel D v) D,
              6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (lineXs W v)).2 ℓ : ℝ)) +
            ((lineXs W v).card : ℝ) * (cellWidth D (lineLevel D v) / (m : ℝ)))) ∧
      (∀ u, 1 ≤ u → u < 2 ^ D → ∀ ℓ, lineLevel D u ≤ ℓ → ℓ ≤ D → ∀ q < 2 ^ ℓ,
        ((vertCrossRowList W' : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦
          t.1 = u ∧ q * 2 ^ (D - ℓ) ≤ t.2.1 ∧ t.2.1 < (q + 1) * 2 ^ (D - ℓ)).card ≤ 3 * R + 12 ∧
        (∀ t ∈ vertCrossRowList W', t.1 = u → q * 2 ^ (D - ℓ) ≤ t.2.1 →
          t.2.1 < (q + 1) * 2 ^ (D - ℓ) →
          ∃ j : Fin (m + 1), t.2.2 = portalCoord (cellYMin D ℓ q) (cellWidth D ℓ) m j)) ∧
      (∀ v, 1 ≤ v → v < 2 ^ D → ∀ ℓ, lineLevel D v ≤ ℓ → ℓ ≤ D → ∀ q < 2 ^ ℓ,
        ((horizCrossColList W' : Multiset (ℕ × ℕ × ℝ)).filter fun t ↦
          t.1 = v ∧ q * 2 ^ (D - ℓ) ≤ t.2.1 ∧ t.2.1 < (q + 1) * 2 ^ (D - ℓ)).card ≤ 3 * R + 12 ∧
        (∀ t ∈ horizCrossColList W', t.1 = v → q * 2 ^ (D - ℓ) ≤ t.2.1 →
          t.2.1 < (q + 1) * 2 ^ (D - ℓ) →
          ∃ j : Fin (m + 1), t.2.2 = portalCoord (cellXMin D ℓ q) (cellWidth D ℓ) m j)) := by
  classical
  -- Phase 1: Vertical pass on `W` (with zero corner term `C = 0`).
  obtain ⟨W₁, h1_val, h1_hd, h1_gl, h1_vis, h1_len, h1_str, exH, h1_hc, h1_exH⟩ :=
    phase1Vert hD hR hm W hW (lineYs W) (fun _ ↦ 0)
      (fun u _ _ ↦ by simp) (fun _ _ _ _ hy ↦ by simp at hy)
  -- Phase 2: Horizontal pass via `swapXY → phase1Vert → swapXY`.
  let W₁s := W₁.map AtomicStep.swapXY
  have h1s_val : ValidAtomicWalk W₁s := h1_val.swapXY
  let C_h : ℕ → Multiset ℝ := fun v ↦
    ((exH.filter fun e ↦ decide (e.1 = v)).map Prod.snd : List ℝ)
  have hsplit_h : ∀ v, 1 ≤ v → v < 2 ^ D → lineYs W₁s v = lineXs W v + C_h v := by
    intro v _ _
    rw [lineYs_swapXY, lineXs_eq, lineXs_eq]
    dsimp only [C_h]
    have hperm_v := (h1_hc.filter fun e ↦ decide (e.1 = v)).map Prod.snd
    rw [Multiset.coe_eq_coe.mpr hperm_v, List.filter_append, List.map_append, ← Multiset.coe_add]
  have hCh_corner : ∀ v, 1 ≤ v → v < 2 ^ D → ∀ x ∈ C_h v, isCornerAtLevel D (lineLevel D v) x := by
    intro v _ _ x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
    obtain ⟨he_mem, he1⟩ := List.mem_filter.mp he
    have hev : e.1 = v := of_decide_eq_true he1
    obtain ⟨u, _, _, hx_eq, hlt⟩ := h1_exH e he_mem
    rw [hev] at hlt
    have hlv_bds := lineLevel_bounds hD v
    rw [hx_eq]
    exact isCornerAtLevel_of_lineLevel_lt hD hlv_bds.1 hlv_bds.2 (by omega) le_rfl
  obtain ⟨W₂s, h2s_val, h2s_hd, h2s_gl, h2s_vis, h2s_len, h2s_str, exV, h2s_hc, h2s_exV⟩ :=
    phase1Vert hD hR hm W₁s h1s_val (lineXs W) C_h hsplit_h hCh_corner
  let W₂ := W₂s.map AtomicStep.swapXY
  have h2_val : ValidAtomicWalk W₂ := h2s_val.swapXY
  have hswap_id : ∀ L : List (AtomicStep D),
      (L.map AtomicStep.swapXY).map AtomicStep.swapXY = L := by
    intro L; rw [List.map_map]
    have : AtomicStep.swapXY ∘ AtomicStep.swapXY = (id : AtomicStep D → AtomicStep D) := by
      funext s; exact s.swapXY_swapXY
    rw [this, List.map_id]
  have h2_len : walkAtomicLen W₂ ≤ walkAtomicLen W₁ +
      ∑ v ∈ Finset.Ico 1 (2 ^ D),
        ((∑ ℓ ∈ Finset.Icc (lineLevel D v) D,
            6 * cellWidth D ℓ * ((simPatchBottomUp D R 1 (lineXs W v)).2 ℓ : ℝ)) +
          ((lineXs W v).card : ℝ) * (cellWidth D (lineLevel D v) / (m : ℝ))) := by
    simpa only [W₂, W₁s, walkAtomicLen_swapXY] using h2s_len
  -- Phase 2 does NOT touch strict-interior vertical crossings from Phase 1!
  have h2_vert_str : ∀ u, 1 ≤ u → u < 2 ^ D → ∀ ℓ, lineLevel D u ≤ ℓ → ℓ ≤ D → ∀ q < 2 ^ ℓ,
      ((lineYs W₂ u).filter fun y ↦ cellYMin D ℓ q < y ∧ y < cellYMax D ℓ q) =
        ((lineYs W₁ u).filter fun y ↦ cellYMin D ℓ q < y ∧ y < cellYMax D ℓ q) := by
    intro u _ _ ℓ hℓu hℓD q _
    have hvc2 : (vertCrossList W₂).Perm (vertCrossList W₁ ++ exV) := by
      have h := h2s_hc
      rw [← vertCrossList_swapXY W₂s] at h
      have h1 : horizCrossList W₁s = vertCrossList W₁ := horizCrossList_swapXY W₁
      simpa only [W₂, h1] using h
    have hy2_eq : lineYs W₂ u = lineYs W₁ u +
        (((exV.filter fun e ↦ decide (e.1 = u)).map Prod.snd : List ℝ) : Multiset ℝ) := by
      rw [lineYs_eq, lineYs_eq]
      have hp := (hvc2.filter fun e ↦ decide (e.1 = u)).map Prod.snd
      rw [Multiset.coe_eq_coe.mpr hp, List.filter_append, List.map_append, ← Multiset.coe_add]
    rw [hy2_eq, Multiset.filter_add]
    have hex0 : (((exV.filter fun e ↦ decide (e.1 = u)).map Prod.snd : List ℝ) :
        Multiset ℝ).filter (fun y ↦ cellYMin D ℓ q < y ∧ y < cellYMax D ℓ q) = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro y hy
      obtain ⟨hmem, hlo, hhi⟩ := Multiset.mem_filter.mp hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hmem)
      obtain ⟨he_mem, he1⟩ := List.mem_filter.mp he
      have heu : e.1 = u := of_decide_eq_true he1
      obtain ⟨v, _, _, hy_eq, hlt⟩ := h2s_exV e he_mem
      rw [heu] at hlt
      have hℓ1 : 1 ≤ ℓ := (lineLevel_bounds hD u).1.trans hℓu
      have hlv : lineLevel D v ≤ ℓ := by omega
      have hnot := not_strict_between_of_lineLevel_lt hD hℓ1 hℓD hlv
        (dvd_mul_left (2 ^ (D - ℓ)) q)
      rw [hy_eq] at hlo hhi
      rw [cellYMin_eq] at hlo; rw [cellYMax_eq_sub] at hhi
      have h1 : q * 2 ^ (D - ℓ) < v := by
        have : ((q * 2 ^ (D - ℓ) : ℕ) : ℝ) < (v : ℝ) := by linarith
        exact_mod_cast this
      have h2 : v < q * 2 ^ (D - ℓ) + 2 ^ (D - ℓ) := by
        have hmul : (q + 1) * 2 ^ (D - ℓ) = q * 2 ^ (D - ℓ) + 2 ^ (D - ℓ) := by ring
        have : (v : ℝ) < (((q + 1) * 2 ^ (D - ℓ) : ℕ) : ℝ) := by linarith
        have : v < (q + 1) * 2 ^ (D - ℓ) := by exact_mod_cast this
        omega
      exact hnot ⟨h1, h2⟩
    rw [hex0, add_zero]
  -- Phase 3a: 0-cost vertical deduplication `W₂ → W₃`.
  obtain ⟨W₃, h3_val, h3_hd, h3_gl, h3_vis, h3_len, h3_vle, h3_vcnt, h3_hcc⟩ :=
    dedupVertCrossRow W₂ h2_val
  -- Phase 3b: 0-cost horizontal deduplication `W₃ → W₄` via `swapXY → dedupVertCrossRow → swapXY`.
  obtain ⟨W₄s, h4s_val, h4s_hd, h4s_gl, h4s_vis, h4s_len, h4s_vle, h4s_vcnt, h4s_hcc⟩ :=
    dedupVertCrossRow (W₃.map AtomicStep.swapXY) h3_val.swapXY
  let W₄ := W₄s.map AtomicStep.swapXY
  have h4_val : ValidAtomicWalk W₄ := h4s_val.swapXY
  have h4_vperm : (vertCrossRowList W₄).Perm (vertCrossRowList W₃) := by
    have h := h4s_hcc
    rw [← vertCrossRowList_swapXY W₄s, horizCrossColList_swapXY] at h
    exact h
  have h4_vle : (vertCrossRowList W₄ : Multiset (ℕ × ℕ × ℝ)) ≤
      (vertCrossRowList W₂ : Multiset (ℕ × ℕ × ℝ)) := by
    rw [Multiset.coe_eq_coe.mpr h4_vperm]; exact h3_vle
  have h4_vcnt : ∀ t : ℕ × ℕ × ℝ, (vertCrossRowList W₄ : Multiset (ℕ × ℕ × ℝ)).count t ≤ 2 := by
    intro t; rw [Multiset.coe_eq_coe.mpr h4_vperm]; exact h3_vcnt t
  have h4_hle : (horizCrossColList W₄ : Multiset (ℕ × ℕ × ℝ)) ≤
      (horizCrossColList W₂ : Multiset (ℕ × ℕ × ℝ)) := by
    have h1 : horizCrossColList W₄ = vertCrossRowList W₄s := by
      dsimp only [W₄]; rw [horizCrossColList_swapXY]
    have h2 : vertCrossRowList (W₃.map AtomicStep.swapXY) = horizCrossColList W₃ :=
      vertCrossRowList_swapXY W₃
    rw [h1]; rw [h2] at h4s_vle
    exact h4s_vle.trans (Multiset.coe_eq_coe.mpr h3_hcc).le
  have h4_hcnt : ∀ t : ℕ × ℕ × ℝ, (horizCrossColList W₄ : Multiset (ℕ × ℕ × ℝ)).count t ≤ 2 := by
    intro t
    have h1 : horizCrossColList W₄ = vertCrossRowList W₄s := by
      dsimp only [W₄]; rw [horizCrossColList_swapXY]
    rw [h1]; exact h4s_vcnt t
  have h4_hd : ∀ hne : W₄ ≠ [], (W₄.head hne).cx = (W.head hW.1).cx ∧
      (W₄.head hne).cy = (W.head hW.1).cy ∧ (W₄.head hne).p = (W.head hW.1).p := by
    intro hne
    have h4s_ne : W₄s ≠ [] := h4s_val.1
    have h3s_ne : W₃.map AtomicStep.swapXY ≠ [] := h3_val.swapXY.1
    have h2s_ne : W₂s ≠ [] := h2s_val.1
    have h1s_ne : W₁s ≠ [] := h1s_val.1
    obtain ⟨hx4, hy4, hp4⟩ := h4s_hd h4s_ne
    obtain ⟨hx3, hy3, hp3⟩ := h3_hd h3_val.1
    obtain ⟨hx2, hy2, hp2⟩ := h2s_hd h2s_ne
    obtain ⟨hx1, hy1, hp1⟩ := h1_hd h1_val.1
    simp only [W₄, W₂, List.head_map, AtomicStep.swapXY_cx, AtomicStep.swapXY_cy,
      AtomicStep.swapXY_p] at hx4 hy4 hp4 hx3 hy3 hp3 ⊢
    simp only [W₁s, List.head_map, AtomicStep.swapXY_cx, AtomicStep.swapXY_cy,
      AtomicStep.swapXY_p] at hx2 hy2 hp2
    exact ⟨by rw [hy4, hx3, hy2, hx1], by rw [hx4, hy3, hx2, hy1],
      by rw [hp4, swapPt_swapPt, hp3, hp2, swapPt_swapPt, hp1]⟩
  have h4_gl : ∀ hne : W₄ ≠ [], (W₄.getLast hne).cx = (W.getLast hW.1).cx ∧
      (W₄.getLast hne).cy = (W.getLast hW.1).cy ∧ (W₄.getLast hne).q = (W.getLast hW.1).q := by
    intro hne
    have h4s_ne : W₄s ≠ [] := h4s_val.1
    have h2s_ne : W₂s ≠ [] := h2s_val.1
    obtain ⟨hx4, hy4, hq4⟩ := h4s_gl h4s_ne
    obtain ⟨hx3, hy3, hq3⟩ := h3_gl h3_val.1
    obtain ⟨hx2, hy2, hq2⟩ := h2s_gl h2s_ne
    obtain ⟨hx1, hy1, hq1⟩ := h1_gl h1_val.1
    simp only [W₄, W₂, List.getLast_map, AtomicStep.swapXY_cx, AtomicStep.swapXY_cy,
      AtomicStep.swapXY_q] at hx4 hy4 hq4 hx3 hy3 hq3 ⊢
    simp only [W₁s, List.getLast_map, AtomicStep.swapXY_cx, AtomicStep.swapXY_cy,
      AtomicStep.swapXY_q] at hx2 hy2 hq2
    exact ⟨by rw [hy4, hx3, hy2, hx1], by rw [hx4, hy3, hx2, hy1],
      by rw [hq4, swapPt_swapPt, hq3, hq2, swapPt_swapPt, hq1]⟩
  have h4_vis : ∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W₄ cx cy := by
    intro cx cy hv
    have hv1 := h1_vis cx cy hv
    have hv1s : atomicWalkVisits W₁s cy cx := atomicWalkVisits_swapXY.mpr hv1
    have hv2s := h2s_vis cy cx hv1s
    have hv2 : atomicWalkVisits W₂ cx cy := atomicWalkVisits_swapXY.mpr hv2s
    have hv3 := h3_vis cx cy hv2
    have hv3s : atomicWalkVisits (W₃.map AtomicStep.swapXY) cy cx := atomicWalkVisits_swapXY.mpr hv3
    have hv4s := h4s_vis cy cx hv3s
    exact atomicWalkVisits_swapXY.mpr hv4s
  refine ⟨W₄, h4_val, h4_hd, h4_gl, h4_vis, ?_, ?_, ?_⟩
  · have h4len : walkAtomicLen W₄ ≤ walkAtomicLen W₃ := by
      simpa only [W₄, walkAtomicLen_swapXY] using h4s_len
    linarith
  · -- Vertical side bound `≤ 3 * R + 12` & portal property.
    intro u hu1 huD ℓ hℓu hℓD q hq
    have hle_u : lineYs W₄ u ≤ lineYs W₂ u := lineYs_le_of_vertCrossRowList_le h4_vle u
    have hfilt_le : ((lineYs W₄ u).filter fun y ↦ cellYMin D ℓ q < y ∧ y < cellYMax D ℓ q) ≤
        ((lineYs W₁ u).filter fun y ↦ cellYMin D ℓ q < y ∧ y < cellYMax D ℓ q) := by
      rw [← h2_vert_str u hu1 huD ℓ hℓu hℓD q hq]
      exact Multiset.filter_le_filter _ hle_u
    have hv_lt : q * 2 ^ (D - ℓ) < (q + 1) * 2 ^ (D - ℓ) := by
      have := Nat.two_pow_pos (D - ℓ); nlinarith
    have hint_card : ((lineYs W₄ u).filter fun y ↦
        cellYMin D ℓ q < y ∧ y < cellYMax D ℓ q).card ≤ 3 * R + 8 :=
      (Multiset.card_le_card hfilt_le).trans (h1_str u hu1 huD ℓ hℓu hℓD q hq).1
    have hint_portal : ∀ y ∈ lineYs W₄ u, cellYMin D ℓ q < y → y < cellYMax D ℓ q →
        ∃ j : Fin (m + 1), y = portalCoord (cellYMin D ℓ q) (cellWidth D ℓ) m j := by
      intro y hy hlo hhi
      have hmem1 : y ∈ (lineYs W₁ u).filter fun y ↦ cellYMin D ℓ q < y ∧ y < cellYMax D ℓ q :=
        Multiset.mem_of_le hfilt_le (Multiset.mem_filter.mpr ⟨hy, hlo, hhi⟩)
      exact (h1_str u hu1 huD ℓ hℓu hℓD q hq).2 y (Multiset.mem_filter.mp hmem1).1 hlo hhi
    exact ⟨count_vertCrossRow_side_le h4_vcnt hv_lt hint_card,
      fun t ht hu hlo hhi ↦ portal_of_vertCrossRow_side hm hint_portal ht hu hlo hhi⟩
  · -- Horizontal side bound `≤ 3 * R + 12` & portal property (via `W₄s = W₄.map swapXY`).
    intro v hv1 hvD ℓ hℓv hℓD q hq
    have h4_hcol : horizCrossColList W₄ = vertCrossRowList W₄s := by
      dsimp only [W₄]; rw [horizCrossColList_swapXY]
    have h4s_ys_le : lineYs W₄s v ≤ lineYs W₂s v := by
      have h2_hcol : horizCrossColList W₂ = vertCrossRowList W₂s := by
        dsimp only [W₂]; rw [horizCrossColList_swapXY]
      have hle_s : (vertCrossRowList W₄s : Multiset (ℕ × ℕ × ℝ)) ≤
          (vertCrossRowList W₂s : Multiset (ℕ × ℕ × ℝ)) := by
        rwa [← h4_hcol, ← h2_hcol]
      exact lineYs_le_of_vertCrossRowList_le hle_s v
    have hv_lt : q * 2 ^ (D - ℓ) < (q + 1) * 2 ^ (D - ℓ) := by
      have := Nat.two_pow_pos (D - ℓ); nlinarith
    have hint_card : ((lineYs W₄s v).filter fun x ↦
        cellYMin D ℓ q < x ∧ x < cellYMax D ℓ q).card ≤ 3 * R + 8 :=
      (Multiset.card_le_card (Multiset.filter_le_filter _ h4s_ys_le)).trans
        (h2s_str v hv1 hvD ℓ hℓv hℓD q hq).1
    have hint_portal : ∀ x ∈ lineYs W₄s v, cellYMin D ℓ q < x → x < cellYMax D ℓ q →
        ∃ j : Fin (m + 1), x = portalCoord (cellYMin D ℓ q) (cellWidth D ℓ) m j := by
      intro x hx hlo hhi
      exact (h2s_str v hv1 hvD ℓ hℓv hℓD q hq).2 x (Multiset.mem_of_le h4s_ys_le hx) hlo hhi
    rw [h4_hcol]
    refine ⟨count_vertCrossRow_side_le h4s_vcnt hv_lt hint_card,
      fun t ht hv hlo hhi ↦ ?_⟩
    simpa only [cellXMin_eq, cellYMin_eq] using
      portal_of_vertCrossRow_side hm hint_portal ht hv hlo hhi

end Phases123

end Papers.arxiv_2107_10454

end
