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

public import Papers.arxiv_2105_10388.CyclicOrderingGap

/-!
# Admissible Pinnacle Orderings and Dale Enumeration

Admissibility indicator `δ_B` and exact dale-subset summation formula for `#\mathcal{O}(S)`
(`Papers.arxiv_2105_10388.admissibleOrderings`) over `ℤ` and `ℕ` under standard Lean axioms
(re-exporting `CyclicOrderingGap`), together with the `S = {3, 5, 7}` benchmark and the `S = ∅`
boundary counterexample.

## Main declarations

- `Papers.arxiv_2105_10388.daleAdmIndicator`,
  `Papers.arxiv_2105_10388.pinnacleGap_sup_eq_of_lt_daleSubRank`,
  `Papers.arxiv_2105_10388.natCast_prod_daleSubRank_eq`,
  `Papers.arxiv_2105_10388.card_admissibleOrderings_int`,
  `Papers.arxiv_2105_10388.card_admissibleOrderings`.
- `Papers.arxiv_2105_10388.card_admissibleOrderings_357`,
  `Papers.arxiv_2105_10388.isAdmissibleCyclicOrdering_empty_dale_counterexample`.

## Source correspondence

`main.tex` (Section 4, lines 1462–1489):
- `\delta_B` and `` (lines 1462–1488): `daleAdmIndicator`,
  `card_admissibleOrderings_int`, `card_admissibleOrderings`, `card_admissibleOrderings_357`.
- Boundary counterexample at `d = 0` (``, lines 1446–1458):
  `isAdmissibleCyclicOrdering_empty_dale_counterexample`.

## Formalization Notes

In `` (`main.tex` lines 1446–1453), `D_{[\tau]}` has `d + 1` dales only when `d ≥ 1`
(as noted in `main.tex` lines 1097–1104 and 1458); at `d = 0` (`S = ∅`), `D_{[\tau]} = ∅` while
`1 ∈ [0 + 1]`, falsifying the unguarded `j = 1` bound
(`Papers.arxiv_2105_10388.isAdmissibleCyclicOrdering_empty_dale_counterexample`). Requiring
`1 ≤ S.card` makes `` exact
(`Papers.arxiv_2105_10388.isAdmissibleCyclicOrdering_iff`), with `d = 0` handled by
`Papers.arxiv_2105_10388.admissibleOrderings_empty`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2105_10388

/-! ### Admissibility indicator `δ_B` and counting admissible orderings -/

section EnumerationFormula

/-- The admissibility indicator `δ_B ∈ {0, 1}` of `B ⊆ DaleElem d` with respect to `S : Finset ℕ`,
equal to `1` if `j ≤ ∑_{k < r_j} n_k` for all `1 ≤ j ≤ |B|` and `0` otherwise. -/
def daleAdmIndicator (S : Finset ℕ) {d : ℕ} (B : Finset (DaleElem d)) : ℕ :=
  if ∀ j : ℕ, 1 ≤ j → j ≤ B.card →
    j ≤ ∑ k ∈ Finset.range (daleSubRank B j), pinnacleGap S (S.sup id) k then 1 else 0

theorem daleAdmIndicator_def (S : Finset ℕ) {d : ℕ} (B : Finset (DaleElem d)) :
    daleAdmIndicator S B = if ∀ j : ℕ, 1 ≤ j → j ≤ B.card →
      j ≤ ∑ k ∈ Finset.range (daleSubRank B j), pinnacleGap S (S.sup id) k then 1 else 0 := rfl

@[simp, grind =] theorem daleAdmIndicator_eq_one_iff (S : Finset ℕ) {d : ℕ}
    (B : Finset (DaleElem d)) : daleAdmIndicator S B = 1 ↔ ∀ j : ℕ, 1 ≤ j → j ≤ B.card →
      j ≤ ∑ k ∈ Finset.range (daleSubRank B j), pinnacleGap S (S.sup id) k := by
  rw [daleAdmIndicator_def]; simp only [ite_eq_left_iff, zero_ne_one, imp_false, Decidable.not_not]

@[simp, grind =] theorem daleAdmIndicator_eq_zero_iff (S : Finset ℕ) {d : ℕ}
    (B : Finset (DaleElem d)) : daleAdmIndicator S B = 0 ↔ ¬ ∀ j : ℕ, 1 ≤ j → j ≤ B.card →
      j ≤ ∑ k ∈ Finset.range (daleSubRank B j), pinnacleGap S (S.sup id) k := by
  rw [daleAdmIndicator_def]; simp only [ite_eq_right_iff, one_ne_zero, imp_false]

/-- Whenever `d ≤ S.card`, `pinnacleGap S (S.sup id) k = pinnacleGap S n k` for every
`k < daleSubRank B j` and every `n : ℕ`. -/
theorem pinnacleGap_sup_eq_of_lt_daleSubRank {S : Finset ℕ} {d : ℕ} (hd : d ≤ S.card)
    (B : Finset (DaleElem d)) (n j : ℕ) {k : ℕ} (hk : k < daleSubRank B j) :
    pinnacleGap S (S.sup id) k = pinnacleGap S n k :=
  pinnacleGap_eq_of_lt_card (S.sup id) n (lt_of_lt_of_le hk ((daleSubRank_le B j).trans hd))

/-- For `d ≤ S.card`, `daleAdmIndicator S B = 1` may be evaluated with any ambient `n : ℕ`. -/
theorem daleAdmIndicator_eq_one_iff_of_le {S : Finset ℕ} {d : ℕ} (hd : d ≤ S.card)
    (B : Finset (DaleElem d)) (n : ℕ) : daleAdmIndicator S B = 1 ↔ ∀ j : ℕ, 1 ≤ j → j ≤ B.card →
      j ≤ ∑ k ∈ Finset.range (daleSubRank B j), pinnacleGap S n k := by
  rw [daleAdmIndicator_eq_one_iff]
  refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [sum_pinnacleGap_range_eq (S.sup id) n ((daleSubRank_le B j).trans hd)]

/-- For `1 ≤ S.card` and admissible `S`, `daleAdmIndicator S (daleRankSet τ) = 1` iff
`IsAdmissibleCyclicOrdering S τ`. -/
theorem daleAdmIndicator_daleRankSet_eq_one_iff {S : Finset ℕ}
    (hd : 1 ≤ S.card) (hS : IsAdmissiblePinnacleSet S) (τ : CyclicPerm (S.card + 1)) :
    daleAdmIndicator S (daleRankSet τ) = 1 ↔ IsAdmissibleCyclicOrdering S τ := by
  rw [daleAdmIndicator_eq_one_iff, card_daleRankSet hd τ,
    isAdmissibleCyclicOrdering_iff_of_admissible hd hS τ]

private lemma exists_zero_of_step_ge_pred' {n : ℕ} (hn : 1 ≤ n) {g : ℕ → ℤ}
    (h0 : 1 ≤ g 0) (hend : g (n - 1) ≤ 0) (hstep : ∀ i, i + 1 < n → g i - 1 ≤ g (i + 1)) :
    ∃ i ∈ Finset.range n, g i = 0 := by
  by_contra hnone; push Not at hnone
  have hall : ∀ k : ℕ, k < n → 1 ≤ g k := fun k hk ↦ by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have := ih (Nat.lt_of_succ_lt hk); have := hstep k hk
      have := hnone (k + 1) (Finset.mem_range.mpr hk); omega
  have := hall (n - 1) (by omega); omega

/-- For any `B ⊆ DaleElem d`, `∏_{i < |B|} (d + 1 - i - r_{|B| - i})` in `ℕ` casts without
truncation distortion to the corresponding `ℤ` product. -/
theorem natCast_prod_daleSubRank_eq {d : ℕ} (B : Finset (DaleElem d)) :
    ((∏ i ∈ Finset.range B.card, (d + 1 - i - daleSubRank B (B.card - i)) : ℕ) : ℤ) =
      ∏ i ∈ Finset.range B.card,
        ((d : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ)) := by
  let g : ℕ → ℤ := fun i ↦ (d : ℤ) + 1 - (i : ℤ) - (daleSubRank B (B.card - i) : ℤ)
  let gNat : ℕ → ℕ := fun i ↦ d + 1 - i - daleSubRank B (B.card - i)
  by_cases hall : ∀ i ∈ Finset.range B.card, 0 ≤ g i
  · rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hgi := hall i hi; dsimp [g, gNat] at hgi ⊢; omega
  · push Not at hall; obtain ⟨k, hk_mem, hk_neg⟩ := hall
    have hk_lt : k < B.card := Finset.mem_range.mp hk_mem
    have hg0 : 1 ≤ g 0 := by
      dsimp [g]; have := daleSubRank_bounds B (j := B.card) (by omega) le_rfl; omega
    obtain ⟨m, hm_range, hgm⟩ := exists_zero_of_step_ge_pred' (n := k + 1) (by omega) hg0
      (by simp only [Nat.add_sub_cancel]; omega) fun i hi_lt ↦ by
        dsimp [g]
        have := daleSubRank_mono B (j₁ := B.card - (i + 1)) (j₂ := B.card - i)
          (by omega) (by omega) (by omega)
        omega
    have hm_mem : m ∈ Finset.range B.card :=
      Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hm_range) (by omega))
    have hgnat_zero : gNat m = 0 := by dsimp [g, gNat] at hgm ⊢; omega
    rw [Finset.prod_eq_zero hm_mem hgnat_zero, Finset.prod_eq_zero hm_mem hgm, Nat.cast_zero]

/-- Exact dale-subset formula over `ℤ` for `#\mathcal{O}(S)` for any nonempty admissible pinnacle
set `S`. -/
theorem card_admissibleOrderings_int {S : Finset ℕ}
    (hd : 1 ≤ S.card) (hS : IsAdmissiblePinnacleSet S) :
    ((admissibleOrderings S).card : ℤ) =
      ∑ B ∈ (Finset.univ.filter (fun x : DaleElem S.card ↦ 0 < x.rank.val)).powersetCard
          (S.card - 1),
        (daleAdmIndicator S (B ∪ {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩}) : ℤ) *
          ∏ i ∈ Finset.range (S.card - 1),
            ((S.card : ℤ) + 1 - (i : ℤ) - (daleSubRank B (S.card - 1 - i) : ℤ)) := by
  let S₀ : Finset (DaleElem S.card) := {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩}
  let D' := Finset.univ.filter fun x : DaleElem S.card ↦ 0 < x.rank.val
  have hS₀_card : S₀.card = 2 :=
    Finset.card_pair fun h ↦ absurd (congrArg DaleElem.side h) (by simp)
  have hdisj_D' : Disjoint D' S₀ := Finset.disjoint_left.mpr fun x hxD hxS₀ ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hxS₀
    rcases hxS₀ with rfl | rfl <;> exact Nat.lt_irrefl 0 (Finset.mem_filter.mp hxD).2
  have hS₀_sub : ∀ τ : CyclicPerm (S.card + 1), S₀ ⊆ daleRankSet τ := fun τ x hx ↦ by
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact one_left_mem_daleRankSet hd τ
    · exact one_right_mem_daleRankSet hd τ
  have hsdiff_mem : ∀ τ : CyclicPerm (S.card + 1),
      daleRankSet τ \ S₀ ∈ D'.powersetCard (S.card - 1) := fun τ ↦ by
    rw [Finset.mem_powersetCard]; refine ⟨fun x hx ↦ ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_sdiff.mp hx).2 ?_⟩
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton]
      cases hs : x.side
      · exact Or.inl (DaleElem.ext (Fin.ext h0) hs)
      · exact Or.inr (DaleElem.ext (Fin.ext h0) hs)
    · rw [Finset.card_sdiff_of_subset (hS₀_sub τ), card_daleRankSet hd τ, hS₀_card]; omega
  have hB_iff : ∀ B ∈ D'.powersetCard (S.card - 1), ∀ τ : CyclicPerm (S.card + 1),
      daleRankSet τ \ S₀ = B ↔ B ⊆ daleRankSet τ := fun B hB τ ↦ by
    obtain ⟨hB_sub, hB_card⟩ := Finset.mem_powersetCard.mp hB
    have hdisj_B : Disjoint B S₀ := Disjoint.mono_left hB_sub hdisj_D'
    refine ⟨fun heq ↦ heq ▸ Finset.sdiff_subset, fun hsub ↦ ?_⟩
    have hunion_card : (B ∪ S₀).card = S.card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_B, hB_card, hS₀_card]; omega
    have heq : B ∪ S₀ = daleRankSet τ := Finset.eq_of_subset_of_card_le
      (Finset.union_subset hsub (hS₀_sub τ)) (by rw [card_daleRankSet hd τ, hunion_card])
    rw [← heq, Finset.union_sdiff_cancel_right hdisj_B]
  let A : Finset (CyclicPerm (S.card + 1)) := Finset.univ.filter (IsAdmissibleCyclicOrdering S)
  rw [card_admissibleOrderings_eq_card_admissibleCyclicOrdering S,
    Finset.card_eq_sum_card_fiberwise (t := D'.powersetCard (S.card - 1)) fun τ _ ↦ hsdiff_mem τ,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  obtain ⟨_, hB_card⟩ := Finset.mem_powersetCard.mp hB
  have hfilt_eq : A.filter (fun τ ↦ daleRankSet τ \ S₀ = B) = Finset.univ.filter
      (fun τ : CyclicPerm (S.card + 1) ↦ daleAdmIndicator S (B ∪ S₀) = 1 ∧ B ⊆ daleRankSet τ) := by
    ext τ; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and,
      ← daleAdmIndicator_daleRankSet_eq_one_iff hd hS τ]
    refine ⟨fun ⟨hadm, heq⟩ ↦ ?_, fun ⟨hadm, hsub⟩ ↦ ?_⟩
    · rw [← heq, Finset.sdiff_union_of_subset (hS₀_sub τ)]; exact ⟨hadm, Finset.sdiff_subset⟩
    · have hsdiff := (hB_iff B hB τ).mpr hsub
      have hun : B ∪ S₀ = daleRankSet τ := by
        rw [← hsdiff, Finset.sdiff_union_of_subset (hS₀_sub τ)]
      exact ⟨hun ▸ hadm, hsdiff⟩
  have hcnt : #{τ : CyclicPerm (S.card + 1) | daleAdmIndicator S (B ∪ S₀) = 1 ∧ B ⊆ daleRankSet τ} =
      daleAdmIndicator S (B ∪ S₀) * #{τ : CyclicPerm (S.card + 1) | B ⊆ daleRankSet τ} := by
    by_cases h1 : daleAdmIndicator S (B ∪ S₀) = 1
    · simp [h1]
    · have h0 : daleAdmIndicator S (B ∪ S₀) = 0 := by
        rw [daleAdmIndicator_eq_zero_iff]; rwa [daleAdmIndicator_eq_one_iff] at h1
      rw [Finset.filter_false_of_mem fun _ _ h ↦ h1 h.1, Finset.card_empty, h0, zero_mul]
  have hsup := card_cyclicPerm_daleRankSet_superset (B := B) (by omega)
  have hfact : ((S.card - B.card).factorial : ℤ) = 1 := by
    rw [show S.card - B.card = 1 by omega]; rfl
  rw [hfact, one_mul, hB_card] at hsup
  rw [hfilt_eq, hcnt, Nat.cast_mul, hsup]

/-- Exact dale-subset formula over `ℕ` for `#\mathcal{O}(S)` for any nonempty admissible pinnacle
set `S`. -/
theorem card_admissibleOrderings {S : Finset ℕ}
    (hd : 1 ≤ S.card) (hS : IsAdmissiblePinnacleSet S) :
    (admissibleOrderings S).card =
      ∑ B ∈ (Finset.univ.filter (fun x : DaleElem S.card ↦ 0 < x.rank.val)).powersetCard
          (S.card - 1),
        daleAdmIndicator S (B ∪ {⟨⟨0, hd⟩, .left⟩, ⟨⟨0, hd⟩, .right⟩}) *
          ∏ i ∈ Finset.range (S.card - 1),
            (S.card + 1 - i - daleSubRank B (S.card - 1 - i)) := by
  apply Nat.cast_injective (R := ℤ)
  rw [card_admissibleOrderings_int hd hS, Nat.cast_sum]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hprod := natCast_prod_daleSubRank_eq B
  rw [(Finset.mem_powersetCard.mp hB).2] at hprod
  rw [Nat.cast_mul, hprod]

end EnumerationFormula

/-! ### Concrete benchmark on `S = {3, 5, 7}` -/

section BenchmarkWitnesses

private def perm1325476 : Equiv.Perm (Fin 7) := Equiv.Perm.ofWord [0, 2, 1, 4, 3, 6, 5] (by decide)

/-- Concrete benchmark on `S = {3, 5, 7}` (`d = 3`): `S` jointly satisfies `1 ≤ S.card` and
`IsAdmissiblePinnacleSet S`, `admissibleOrderings {3, 5, 7}` consists of `[3, 5, 7]`, `[5, 3, 7]`,
`[7, 3, 5]`, `[7, 5, 3]`, and `#\mathcal{O}({3, 5, 7}) = 4`. -/
theorem card_admissibleOrderings_357 :
    1 ≤ ({3, 5, 7} : Finset ℕ).card ∧ IsAdmissiblePinnacleSet {3, 5, 7} ∧
      admissibleOrderings {3, 5, 7} = {[3, 5, 7], [5, 3, 7], [7, 3, 5], [7, 5, 3]} ∧
      (admissibleOrderings {3, 5, 7}).card = 4 := by
  have hsub : ({3, 5, 7} : Finset ℕ) ⊆ Finset.Icc 1 7 := by decide
  have hrev : ∀ {w : List ℕ}, w ∈ admissibleOrderings {3, 5, 7} →
      w.reverse ∈ admissibleOrderings {3, 5, 7} := fun hm ↦ by
    obtain ⟨π, hs, hw⟩ := (mem_admissibleOrderings_iff_of_subset (by decide) hsub).mp hm
    exact (mem_admissibleOrderings_iff_of_subset (by decide) hsub).mpr ⟨π * Fin.revPerm,
      by rwa [pinnacleSet_mul_revPerm], by rw [pinnacleWord_mul_revPerm, hw]⟩
  have hm357 : [3, 5, 7] ∈ admissibleOrderings {3, 5, 7} :=
    (mem_admissibleOrderings_iff_of_subset (by decide) hsub).mpr ⟨perm1325476, by decide, by decide⟩
  have hm537 := admissibleOrderings_357_witnesses.2.2.1
  have hm735 : [7, 3, 5] ∈ admissibleOrderings {3, 5, 7} := hrev hm537
  have hm753 : [7, 5, 3] ∈ admissibleOrderings {3, 5, 7} := hrev hm357
  have hnot375 := admissibleOrderings_357_witnesses.2.2.2
  have hnot573 : [5, 7, 3] ∉ admissibleOrderings {3, 5, 7} := fun hm ↦ hnot375 (hrev hm)
  clear hrev
  have heq : admissibleOrderings {3, 5, 7} = {[3, 5, 7], [5, 3, 7], [7, 3, 5], [7, 5, 3]} := by
    ext σ; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hm ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;> assumption⟩
    obtain ⟨_, π, _, hs, rfl⟩ := mem_admissibleOrderings_iff.mp hm
    have hlen : (pinnacleWord π).length = 3 := by rw [length_pinnacleWord π, hs]; decide
    have hmem : ∀ x ∈ pinnacleWord π, x = 3 ∨ x = 5 ∨ x = 7 := fun x hx ↦ by
      simpa using (show x ∈ ({3, 5, 7} : Finset ℕ) by
        rw [← hs, ← toFinset_pinnacleWord π, List.mem_toFinset]; exact hx)
    have hnd := nodup_pinnacleWord π
    match hw : pinnacleWord π with
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [hw] at hlen
    | [a, b, c] =>
      rw [hw] at hm hmem hnd
      rcases hmem a (by simp) with rfl | rfl | rfl <;>
        rcases hmem b (by simp) with rfl | rfl | rfl <;>
        rcases hmem c (by simp) with rfl | rfl | rfl <;> simp_all
  exact ⟨by decide, by decide, heq, by rw [heq]; decide⟩

/-- Boundary counterexample at `d = 0` (`S = ∅`, `n = 1`) when `1 ≤ S.card` is omitted: the unique
cyclic ordering `τ = CyclicPerm.mk 1` of `S = ∅` is admissible, yet `daleRankSet τ = ∅` violates
`j ≤ ∑ k ∈ range r_j, n_k` at `j = 1 ∈ [0 + 1]`. -/
theorem isAdmissibleCyclicOrdering_empty_dale_counterexample :
    (∅ : Finset ℕ) ∈ admissiblePinnacleSets 1 ∧
      IsAdmissibleCyclicOrdering ∅ (CyclicPerm.mk (1 : Equiv.Perm (Fin 1))) ∧
      ¬ (∀ j : ℕ, 1 ≤ j → j ≤ (∅ : Finset ℕ).card + 1 →
          j ≤ ∑ k ∈ Finset.range
            (daleSubRank (daleRankSet (d := 0) (CyclicPerm.mk 1)) j),
            pinnacleGap ∅ 1 k) := by
  refine ⟨(mem_admissiblePinnacleSets_iff_admissible le_rfl).mpr
    ⟨isAdmissiblePinnacleSet_empty, Finset.empty_subset _⟩, ?_, fun h ↦ ?_⟩
  · rw [isAdmissibleCyclicOrdering_def, admissibleOrderings_empty, Finset.mem_singleton]
    rfl
  · have h1 := h 1 le_rfl (by simp)
    simp [daleSubRank_def] at h1

end BenchmarkWitnesses

end Papers.arxiv_2105_10388
