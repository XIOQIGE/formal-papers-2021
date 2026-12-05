module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Towards a Practical,
   Budget-Oblivious Algorithm for the Adwords Problem under Small Bids", arXiv:2107.10777,
   https://arxiv.org/abs/2107.10777, DOI: https://doi.org/10.1007/s00453-026-01369-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10777.RankingRun

/-!
# Online Bipartite Matching: Deleted-Good Comparison, Thresholds, and No-Surpassing

Formalization of the deleted-good run comparison,
edge thresholds $u_e$, the No-Surpassing property for Online
Bipartite Matching, and the
threshold matching/revenue guarantee from `arXiv:2107.10777`:

1. **Deleted-good graph and price-partition sets**: `obmWithoutGood` ($G_j$), `obmCheaperGoods`
   ($F_1$), and `obmPricierGoods` ($F_2$).
2. **Available goods and neighbors in $\mathcal{R}$ vs. $\mathcal{R}_j$**: `obmAvailGoods`,
   `obmAvailGoodsWithout`, `obmAvailNeighbors`, `obmAvailNeighborsWithout`, and the structural
   comparisons `\label{lem.subset-j}` and `\label{cor.subset-j}`.
3. **Edge threshold, No-Surpassing, and revenue guarantee**: `obmThreshold` ($u_e$),
   coordinate-`j` independence, integrability, `OBMNoSurpassing`, `obmNoSurpassing_of_injective`,
   and `\label{lem.R}` (`obmThreshold_le_obmUtility`, `obmRevenue_eq_rankPrice_of_rankPrice_lt`,
   `obmThreshold_le_and_revenue_eq`).

## Main declarations

- `obmWithoutGood`, `obmCheaperGoods`, `obmPricierGoods`.
- `obmAvailGoods`, `obmAvailGoodsWithout`, `obmAvailNeighbors`, `obmAvailNeighborsWithout`.
- `obmAvailGoodsWithout_inter_cheaperGoods`, `obmAvailGoodsWithout_inter_pricierGoods_subset`,
  `obmAvailGoodsWithout_subset`.
- `obmAvailNeighborsWithout_inter_cheaperGoods`,
  `obmAvailNeighborsWithout_inter_pricierGoods_subset`, `obmAvailNeighborsWithout_subset`.
- `obmThreshold`, `obmThreshold_mem_Icc`, `obmThreshold_eq_of_forall_ne`,
  `obmThreshold_integrable`.
- `OBMNoSurpassing`, `obmNoSurpassing_of_injective`, `obmThreshold_le_obmUtility`,
  `obmRevenue_eq_rankPrice_of_rankPrice_lt`, `obmThreshold_le_and_revenue_eq`.

## Source correspondence

- `\label{sec.analysis}`, `\label{cor.subset-j}` (`Online.tex`,
  lines 86–125): `obmWithoutGood`, `obmCheaperGoods`, `obmPricierGoods`, `obmAvailGoods`,
  `obmAvailGoodsWithout`, `obmAvailNeighbors`, `obmAvailNeighborsWithout`,
  `obmAvailGoodsWithout_inter_cheaperGoods`, `obmAvailGoodsWithout_inter_pricierGoods_subset`,
  `obmAvailNeighborsWithout_inter_cheaperGoods`,
  `obmAvailNeighborsWithout_inter_pricierGoods_subset`, `obmAvailNeighborsWithout_subset`.
- `\label{def.threshold-Online}`, `\label{rem.threshold-name}` (`Online.tex`, lines 129–179):
  `obmThreshold`,
  `obmThreshold_mem_Icc`, `obmThreshold_eq_of_forall_ne`, `OBMNoSurpassing`,
  `obmNoSurpassing_of_injective`, `obmThreshold_le_obmUtility`,
  `obmRevenue_eq_rankPrice_of_rankPrice_lt`, `obmThreshold_le_and_revenue_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Deleted-Good Graph and Price-Comparison Subsets -/

section DeletedGoodSets

variable {B S : Type*}

/-- Edge set of the graph $G_j$ obtained by deleting good `j : S`. -/
def obmWithoutGood (E : Set (B × S)) (j : S) : Set (B × S) := {e ∈ E | e.2 ≠ j}

/-- Definitional unfolding of `obmWithoutGood`. -/
theorem obmWithoutGood_def (E : Set (B × S)) (j : S) :
    obmWithoutGood E j = {e ∈ E | e.2 ≠ j} := by rfl

/-- Membership characterization for `obmWithoutGood`. -/
@[simp, grind =]
theorem mem_obmWithoutGood_iff {E : Set (B × S)} {j : S} {e : B × S} :
    e ∈ obmWithoutGood E j ↔ e ∈ E ∧ e.2 ≠ j := by rfl

/-- Set $F_1$ of goods strictly cheaper than `j` under rank vector `w`. -/
def obmCheaperGoods (w : S → ℝ) (j : S) : Set S :=
  {k : S | rankPrice w k < rankPrice w j}

/-- Definitional unfolding of `obmCheaperGoods`. -/
theorem obmCheaperGoods_def (w : S → ℝ) (j : S) :
    obmCheaperGoods w j = {k : S | rankPrice w k < rankPrice w j} := by rfl

/-- Membership characterization for `obmCheaperGoods`. -/
@[simp, grind =]
theorem mem_obmCheaperGoods_iff {w : S → ℝ} {j k : S} :
    k ∈ obmCheaperGoods w j ↔ rankPrice w k < rankPrice w j := by rfl

/-- Set $F_2$ of goods strictly pricier than `j` under rank vector `w`. -/
def obmPricierGoods (w : S → ℝ) (j : S) : Set S :=
  {k : S | rankPrice w j < rankPrice w k}

/-- Definitional unfolding of `obmPricierGoods`. -/
theorem obmPricierGoods_def (w : S → ℝ) (j : S) :
    obmPricierGoods w j = {k : S | rankPrice w j < rankPrice w k} := by rfl

/-- Membership characterization for `obmPricierGoods`. -/
@[simp, grind =]
theorem mem_obmPricierGoods_iff {w : S → ℝ} {j k : S} :
    k ∈ obmPricierGoods w j ↔ rankPrice w j < rankPrice w k := by rfl

end DeletedGoodSets

/-! ### Available Sets and Deleted-Good Run Comparison -/

section DeletedGoodComparison

variable {B S : Type*} [Fintype B] [Fintype S]

/-- Set $T(t)$ of unmatched goods in run $\mathcal{R}$ immediately before buyer `ρ t` arrives. -/
def obmAvailGoods (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) : Finset S :=
  (rankingPrefixState tie (fun k ↦ 1 - rankPrice w k) E ρ (∅, Finset.univ) t.val t.isLt.le).2

/-- Definitional unfolding of `obmAvailGoods`. -/
theorem obmAvailGoods_def (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) :
    obmAvailGoods tie w E ρ t =
      (rankingPrefixState tie (fun k ↦ 1 - rankPrice w k) E ρ
        (∅, Finset.univ) t.val t.isLt.le).2 := by rfl

/-- Set $T_j(t)$ of unmatched goods in $\mathcal{R}_j$ immediately before buyer `ρ t` arrives. -/
def obmAvailGoodsWithout (tie : S → ℕ) (j : S) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) : Finset S :=
  (rankingPrefixState tie (fun k ↦ 1 - rankPrice w k) (obmWithoutGood E j) ρ
    (∅, @Finset.filter S (· ≠ j) (Classical.decPred _) Finset.univ) t.val t.isLt.le).2

/-- Definitional unfolding of `obmAvailGoodsWithout`. -/
theorem obmAvailGoodsWithout_def (tie : S → ℕ) (j : S) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) :
    obmAvailGoodsWithout tie j w E ρ t =
      (rankingPrefixState tie (fun k ↦ 1 - rankPrice w k) (obmWithoutGood E j) ρ
        (∅, @Finset.filter S (· ≠ j) (Classical.decPred _) Finset.univ) t.val t.isLt.le).2 := by
  rfl

/-- Available unmatched neighbors $S(t)$ of buyer `ρ t` in run $\mathcal{R}$. -/
def obmAvailNeighbors (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) : Finset S :=
  @Finset.filter S (fun k ↦ (ρ t, k) ∈ E) (Classical.decPred _) (obmAvailGoods tie w E ρ t)

/-- Definitional unfolding of `obmAvailNeighbors`. -/
theorem obmAvailNeighbors_def (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) :
    obmAvailNeighbors tie w E ρ t =
      @Finset.filter S (fun k ↦ (ρ t, k) ∈ E) (Classical.decPred _)
        (obmAvailGoods tie w E ρ t) := by rfl

/-- Membership characterization for `obmAvailNeighbors`. -/
@[simp, grind =]
theorem mem_obmAvailNeighbors_iff {tie : S → ℕ} {w : S → ℝ} {E : Set (B × S)}
    {ρ : Fin (Fintype.card B) ≃ B} {t : Fin (Fintype.card B)} {k : S} :
    k ∈ obmAvailNeighbors tie w E ρ t ↔ (ρ t, k) ∈ E ∧ k ∈ obmAvailGoods tie w E ρ t := by
  rw [obmAvailNeighbors_def, @Finset.mem_filter]; exact and_comm

/-- Available unmatched neighbors $S_j(t)$ of buyer `ρ t` in $\mathcal{R}_j$. -/
def obmAvailNeighborsWithout (tie : S → ℕ) (j : S) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) : Finset S :=
  @Finset.filter S (fun k ↦ (ρ t, k) ∈ obmWithoutGood E j) (Classical.decPred _)
    (obmAvailGoodsWithout tie j w E ρ t)

/-- Definitional unfolding of `obmAvailNeighborsWithout`. -/
theorem obmAvailNeighborsWithout_def (tie : S → ℕ) (j : S) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) :
    obmAvailNeighborsWithout tie j w E ρ t =
      @Finset.filter S (fun k ↦ (ρ t, k) ∈ obmWithoutGood E j) (Classical.decPred _)
        (obmAvailGoodsWithout tie j w E ρ t) := by rfl

/-- Membership characterization for `obmAvailNeighborsWithout`. -/
@[simp, grind =]
theorem mem_obmAvailNeighborsWithout_iff {tie : S → ℕ} {j : S} {w : S → ℝ}
    {E : Set (B × S)} {ρ : Fin (Fintype.card B) ≃ B} {t : Fin (Fintype.card B)} {k : S} :
    k ∈ obmAvailNeighborsWithout tie j w E ρ t ↔
      (ρ t, k) ∈ obmWithoutGood E j ∧ k ∈ obmAvailGoodsWithout tie j w E ρ t := by
  rw [obmAvailNeighborsWithout_def, @Finset.mem_filter]; exact and_comm

private lemma rankingPrefixState_withoutGood_rel (tie : S → ℕ) (score : S → ℝ)
    (E : Set (B × S)) (j : S) (ρ : Fin (Fintype.card B) ≃ B) (k : ℕ) (hk : k ≤ Fintype.card B) :
    let s1 := rankingPrefixState tie score (obmWithoutGood E j) ρ (∅, Finset.univ) k hk
    let s2 := rankingPrefixState tie score (obmWithoutGood E j) ρ
      (∅, @Finset.filter S (· ≠ j) (Classical.decPred _) Finset.univ) k hk
    s1.1 = s2.1 ∧ s2.2 = @Finset.filter S (· ≠ j) (Classical.decPred _) s1.2 := by
  induction k with
  | zero => dsimp only; rw [rankingPrefixState_zero, rankingPrefixState_zero]; exact ⟨rfl, rfl⟩
  | succ m ih =>
      obtain ⟨hM, hT⟩ := ih (Nat.le_of_succ_le hk); dsimp only
      rw [rankingPrefixState_succ, rankingPrefixState_succ]
      let s1 := rankingPrefixState tie score (obmWithoutGood E j) ρ (∅, Finset.univ) m
        (Nat.le_of_succ_le hk)
      let s2 := rankingPrefixState tie score (obmWithoutGood E j) ρ
        (∅, @Finset.filter S (· ≠ j) (Classical.decPred _) Finset.univ) m (Nat.le_of_succ_le hk)
      have hcb := chooseBest_congr tie
        (avail₁ := {m' | (ρ ⟨m, hk⟩, m') ∈ obmWithoutGood E j ∧ m' ∈ s1.2})
        (avail₂ := {m' | (ρ ⟨m, hk⟩, m') ∈ obmWithoutGood E j ∧ m' ∈ s2.2})
        (score₁ := score) (score₂ := score) (fun m' ↦ by
          simp only [Set.mem_ofPred_eq, mem_obmWithoutGood_iff]
          rw [hT, @Finset.mem_filter]; tauto) fun _ _ ↦ rfl
      rw [rankingStep_def, rankingStep_def, hcb]
      rcases chooseBest tie {m' : S | (ρ ⟨m, hk⟩, m') ∈ obmWithoutGood E j ∧ m' ∈ s2.2} score
          with _ | j₀
      · exact ⟨hM, hT⟩
      · exact ⟨by dsimp only; rw [hM], by
          ext x; simp only [@Finset.mem_filter]; rw [hT, @Finset.mem_filter]; tauto⟩

/-- Membership of `(ρ t, k)` in `rankingEconRun` iff `k` is chosen from `obmAvailNeighbors`. -/
theorem rankingEconRun_mem_iff_chooseBest_availNeighbors (tie : S → ℕ) (w : S → ℝ)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) (k : S) :
    (ρ t, k) ∈ rankingEconRun tie w E ρ ↔
      chooseBest tie (obmAvailNeighbors tie w E ρ t : Set S)
        (fun m ↦ 1 - rankPrice w m) = some k := by
  rw [rankingEconRun_eq_rankingPrefixState,
    rankingPrefixState_mem_fst_iff_chooseBest tie _ E ρ le_rfl t t.isLt k]
  exact iff_of_eq (congrArg (· = some k) (chooseBest_congr tie (fun m ↦ by
    simp [Set.mem_ofPred_eq, mem_obmAvailNeighbors_iff, obmAvailGoods_def]) fun _ _ ↦ rfl))

/-- Membership of `(ρ t, k)` in `rankingEconRun ... (obmWithoutGood E j)` iff `k` is chosen
from `obmAvailNeighborsWithout`. -/
theorem rankingEconRun_withoutGood_mem_iff_chooseBest_availNeighborsWithout (tie : S → ℕ)
    (j : S) (w : S → ℝ) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (t : Fin (Fintype.card B)) (k : S) :
    (ρ t, k) ∈ rankingEconRun tie w (obmWithoutGood E j) ρ ↔
      chooseBest tie (obmAvailNeighborsWithout tie j w E ρ t : Set S)
        (fun m ↦ 1 - rankPrice w m) = some k := by
  rw [rankingEconRun_eq_rankingPrefixState,
    rankingPrefixState_mem_fst_iff_chooseBest tie _ (obmWithoutGood E j) ρ le_rfl t t.isLt k]
  have hrel := rankingPrefixState_withoutGood_rel tie
    (fun m ↦ 1 - rankPrice w m) E j ρ t.val t.isLt.le
  refine iff_of_eq (congrArg (· = some k) (chooseBest_congr tie (fun m ↦ ?_) fun _ _ ↦ rfl))
  simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_obmAvailNeighborsWithout_iff,
    obmAvailGoodsWithout_def]
  rw [hrel.2, @Finset.mem_filter]; simp only [mem_obmWithoutGood_iff]; tauto

/-- Good `j` is never in `obmAvailGoodsWithout tie j w E ρ t`. -/
theorem obmAvailGoodsWithout_notMem_self (tie : S → ℕ) (j : S) (w : S → ℝ)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) :
    j ∉ obmAvailGoodsWithout tie j w E ρ t := fun hj ↦ by
  rw [obmAvailGoodsWithout_def] at hj
  have hj0 := rankingPrefixState_snd_subset tie (fun k ↦ 1 - rankPrice w k)
    (obmWithoutGood E j) ρ (∅, @Finset.filter S (· ≠ j) (Classical.decPred _) Finset.univ)
    (Nat.zero_le t.val) t.isLt.le hj
  rw [rankingPrefixState_zero, @Finset.mem_filter] at hj0; exact hj0.2 rfl

/-- Characterization of `obmAvailGoods` in terms of goods matched before step `t`. -/
theorem mem_obmAvailGoods_iff (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) (k : S) :
    k ∈ obmAvailGoods tie w E ρ t ↔
      ∀ e ∈ (rankingPrefixState tie (fun m ↦ 1 - rankPrice w m) E ρ
        (∅, Finset.univ) t.val t.isLt.le).1, e.2 ≠ k := by
  rw [obmAvailGoods_def]; exact (rankingPrefixState_invariant tie _ E ρ t.val t.isLt.le).2.2 k

/-- If `k ∉ obmAvailGoods ... t`, then good `k` is already matched in `rankingEconRun`. -/
theorem exists_mem_rankingEconRun_of_notMem_obmAvailGoods {tie : S → ℕ} {w : S → ℝ}
    {E : Set (B × S)} {ρ : Fin (Fintype.card B) ≃ B} {t : Fin (Fintype.card B)} {k : S}
    (hnot : k ∉ obmAvailGoods tie w E ρ t) : ∃ i' : B, (i', k) ∈ rankingEconRun tie w E ρ := by
  rw [mem_obmAvailGoods_iff] at hnot; push Not at hnot; obtain ⟨e, he, hek⟩ := hnot
  obtain ⟨t', ht', hefst⟩ := (rankingPrefixState_invariant tie _ E ρ t.val t.isLt.le).2.1 e he
  rw [rankingEconRun_eq_rankingPrefixState]
  refine ⟨ρ t', (rankingPrefixState_mem_fst_future_iff tie (fun m ↦ 1 - rankPrice w m) E ρ
    (∅, Finset.univ) t.isLt.le le_rfl t' ht' k).mpr ?_⟩
  have he_eq : e = (ρ t', k) := Prod.ext hefst hek; rwa [← he_eq]

private lemma obmAvailGoodsWithout_prefix_inter_cheaper (tie : S → ℕ) (j : S) {w : S → ℝ}
    (hw : Function.Injective w) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card B),
      ((rankingPrefixState tie (fun m ↦ 1 - rankPrice w m) (obmWithoutGood E j) ρ
          (∅, @Finset.filter S (· ≠ j) (Classical.decPred _) Finset.univ) k hk).2 : Set S) ∩
        obmCheaperGoods w j =
      ((rankingPrefixState tie (fun m ↦ 1 - rankPrice w m) E ρ (∅, Finset.univ) k hk).2 : Set S) ∩
        obmCheaperGoods w j := by
  intro k hk; induction k with
  | zero =>
      rw [rankingPrefixState_zero, rankingPrefixState_zero]; ext m
      simp only [Set.mem_inter_iff, Finset.mem_coe, @Finset.mem_filter, Finset.mem_univ, true_and,
        mem_obmCheaperGoods_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨fun heq ↦ lt_irrefl _ (heq ▸ h), h⟩⟩
  | succ r ih =>
      have hih := ih (Nat.le_of_succ_le hk); rw [rankingPrefixState_succ, rankingPrefixState_succ]
      let s1 := rankingPrefixState tie (fun m ↦ 1 - rankPrice w m) (obmWithoutGood E j) ρ
        (∅, @Finset.filter S (· ≠ j) (Classical.decPred _) Finset.univ) r (Nat.le_of_succ_le hk)
      let s2 := rankingPrefixState tie (fun m ↦ 1 - rankPrice w m) E ρ
        (∅, Finset.univ) r (Nat.le_of_succ_le hk)
      let avail1 : Set S := {m | (ρ ⟨r, hk⟩, m) ∈ obmWithoutGood E j ∧ m ∈ s1.2}
      let avail2 : Set S := {m | (ρ ⟨r, hk⟩, m) ∈ E ∧ m ∈ s2.2}
      let score : S → ℝ := fun m ↦ 1 - rankPrice w m
      have hs_eq : ∀ m ∈ obmCheaperGoods w j, m ∈ s1.2 ↔ m ∈ s2.2 := fun m hm ↦ by
        simpa [Set.mem_inter_iff, Finset.mem_coe, hm] using congrArg (fun S' : Set S ↦ m ∈ S') hih
      have hav_eq : ∀ m ∈ obmCheaperGoods w j, m ∈ avail1 ↔ m ∈ avail2 := fun m hm ↦ by
        have hne : m ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ (mem_obmCheaperGoods_iff.mp hm))
        simp [avail1, avail2, mem_obmWithoutGood_iff, hne, hs_eq m hm]
      by_cases hex : ∃ m : S, m ∈ avail2 ∧ m ∈ obmCheaperGoods w j
      · obtain ⟨m₀, hm₀_av, hm₀_ch⟩ := hex
        let C1 : Finset S := @Finset.filter S (· ∈ avail1) (Classical.decPred _) Finset.univ
        have hm₀_C1 : m₀ ∈ C1 := by simp [C1, (hav_eq m₀ hm₀_ch).mpr hm₀_av]
        obtain ⟨mStar, hmStar_C1, hmStar_max⟩ := C1.exists_mem_eq_sup' ⟨m₀, hm₀_C1⟩ score
        have hmStar_av1 : mStar ∈ avail1 := by simpa [C1] using hmStar_C1
        have hmStar_ch : mStar ∈ obmCheaperGoods w j := by
          have hle : score m₀ ≤ score mStar := hmStar_max ▸ C1.le_sup' score hm₀_C1
          rw [mem_obmCheaperGoods_iff] at hm₀_ch ⊢
          exact lt_of_le_of_lt (by dsimp [score] at hle; linarith) hm₀_ch
        have hlt1 : ∀ m ∈ avail1, m ≠ mStar → score m < score mStar := fun m hm hne ↦ by
          by_cases hm_ch : m ∈ obmCheaperGoods w j
          · have hle : score m ≤ score mStar := hmStar_max ▸ C1.le_sup' score (by simp [C1, hm])
            exact lt_of_le_of_ne hle fun heq ↦ hne <|
              hw ((rankPrice_eq_iff w m mStar).mp (by dsimp [score] at heq; linarith))
          · rw [mem_obmCheaperGoods_iff, not_lt] at hm_ch
            rw [mem_obmCheaperGoods_iff] at hmStar_ch; dsimp [score]; linarith
        have hlt2 : ∀ m ∈ avail2, m ≠ mStar → score m < score mStar := fun m hm hne ↦ by
          by_cases hm_ch : m ∈ obmCheaperGoods w j
          · exact hlt1 m ((hav_eq m hm_ch).mpr hm) hne
          · rw [mem_obmCheaperGoods_iff, not_lt] at hm_ch
            rw [mem_obmCheaperGoods_iff] at hmStar_ch; dsimp [score]; linarith
        ext m; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_rankingStep_snd_iff]
        change (m ∈ s1.2 ∧ ∀ j', chooseBest tie avail1 score = some j' → m ≠ j') ∧
            m ∈ obmCheaperGoods w j ↔ (m ∈ s2.2 ∧ ∀ j', chooseBest tie avail2 score = some j' →
            m ≠ j') ∧ m ∈ obmCheaperGoods w j
        rw [chooseBest_eq_some_of_forall_lt tie hmStar_av1 hlt1,
          chooseBest_eq_some_of_forall_lt tie ((hav_eq mStar hmStar_ch).mp hmStar_av1) hlt2]
        exact ⟨fun ⟨⟨hms, hne⟩, hc⟩ ↦ ⟨⟨(hs_eq m hc).mp hms, hne⟩, hc⟩,
          fun ⟨⟨hms, hne⟩, hc⟩ ↦ ⟨⟨(hs_eq m hc).mpr hms, hne⟩, hc⟩⟩
      · push Not at hex; ext m; simp only [Set.mem_inter_iff, Finset.mem_coe,
          mem_rankingStep_snd_iff]
        change (m ∈ s1.2 ∧ ∀ j', chooseBest tie avail1 score = some j' → m ≠ j') ∧
            m ∈ obmCheaperGoods w j ↔ (m ∈ s2.2 ∧ ∀ j', chooseBest tie avail2 score = some j' →
            m ≠ j') ∧ m ∈ obmCheaperGoods w j
        exact ⟨fun ⟨⟨hms, _⟩, hc⟩ ↦ ⟨⟨(hs_eq m hc).mp hms, fun j' hj' heq ↦
            hex m (heq ▸ mem_of_chooseBest_eq_some hj') hc⟩, hc⟩,
          fun ⟨⟨hms, _⟩, hc⟩ ↦ ⟨⟨(hs_eq m hc).mpr hms, fun j' hj' heq ↦
            hex m ((hav_eq m hc).mp (heq ▸ mem_of_chooseBest_eq_some hj')) hc⟩, hc⟩⟩

private lemma obmAvailGoodsWithout_prefix_inter_pricier (tie : S → ℕ) (j : S) {w : S → ℝ}
    (hw : Function.Injective w) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) :
    ∀ (k : ℕ) (hk : k ≤ Fintype.card B),
      ((rankingPrefixState tie (fun m ↦ 1 - rankPrice w m) (obmWithoutGood E j) ρ
          (∅, @Finset.filter S (· ≠ j) (Classical.decPred _) Finset.univ) k hk).2 : Set S) ∩
        obmPricierGoods w j ⊆
      ((rankingPrefixState tie (fun m ↦ 1 - rankPrice w m) E ρ (∅, Finset.univ) k hk).2 : Set S) ∩
        obmPricierGoods w j := by
  intro k hk; induction k with
  | zero =>
      rw [rankingPrefixState_zero, rankingPrefixState_zero]
      exact fun _ h ↦ ⟨Finset.mem_univ _, h.2⟩
  | succ r ih =>
      have hih := ih (Nat.le_of_succ_le hk)
      have hcheaper := obmAvailGoodsWithout_prefix_inter_cheaper tie j hw E ρ r
        (Nat.le_of_succ_le hk)
      rw [rankingPrefixState_succ, rankingPrefixState_succ]
      let s1 := rankingPrefixState tie (fun m ↦ 1 - rankPrice w m) (obmWithoutGood E j) ρ
        (∅, @Finset.filter S (· ≠ j) (Classical.decPred _) Finset.univ) r (Nat.le_of_succ_le hk)
      let s2 := rankingPrefixState tie (fun m ↦ 1 - rankPrice w m) E ρ
        (∅, Finset.univ) r (Nat.le_of_succ_le hk)
      let avail1 : Set S := {m | (ρ ⟨r, hk⟩, m) ∈ obmWithoutGood E j ∧ m ∈ s1.2}
      let avail2 : Set S := {m | (ρ ⟨r, hk⟩, m) ∈ E ∧ m ∈ s2.2}
      let score : S → ℝ := fun m ↦ 1 - rankPrice w m
      intro m hm; simp only [Set.mem_inter_iff, Finset.mem_coe, mem_rankingStep_snd_iff] at hm ⊢
      rcases hm with ⟨⟨hm_s1, hm_not⟩, hm_pr⟩
      refine ⟨⟨(hih ⟨hm_s1, hm_pr⟩).1, fun m' hm' heq ↦ ?_⟩, hm_pr⟩; subst heq
      have hm_av1 : m ∈ avail1 := ⟨⟨(mem_of_chooseBest_eq_some hm').1,
        fun heqj ↦ lt_irrefl _ (heqj ▸ (mem_obmPricierGoods_iff.mp hm_pr))⟩, hm_s1⟩
      have hno_ch2 : ∀ c ∈ avail2, c ∉ obmCheaperGoods w j := fun c hc hc_ch ↦ by
        have hle : score c ≤ score m := score_le_of_chooseBest_eq_some (A := S) hm' hc
        rw [mem_obmCheaperGoods_iff] at hc_ch; rw [mem_obmPricierGoods_iff] at hm_pr
        dsimp [score] at hle; linarith
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp (isSome_chooseBest_iff.mpr ⟨m, hm_av1⟩)
      have hl_av1 := mem_of_chooseBest_eq_some hl
      have hl_not_ch : l ∉ obmCheaperGoods w j := fun hl_ch ↦ by
        have h_in : l ∈ (s1.2 : Set S) ∩ obmCheaperGoods w j := ⟨hl_av1.2, hl_ch⟩
        rw [congrArg (fun S' : Set S ↦ l ∈ S') hcheaper] at h_in
        exact hno_ch2 l ⟨hl_av1.1.1, h_in.1⟩ hl_ch
      have hl_pr : l ∈ obmPricierGoods w j := by
        rw [mem_obmPricierGoods_iff]; rw [mem_obmCheaperGoods_iff, not_lt] at hl_not_ch
        exact lt_of_le_of_ne hl_not_ch fun heq ↦
          hl_av1.1.2.symm (hw ((rankPrice_eq_iff w j l).mp heq))
      have h1 : score l ≤ score m := score_le_of_chooseBest_eq_some (A := S) hm'
        ⟨hl_av1.1.1, (hih ⟨hl_av1.2, hl_pr⟩).1⟩
      have h2 : score m ≤ score l := score_le_of_chooseBest_eq_some (A := S) hl hm_av1
      dsimp only [score] at h1 h2
      exact (hm_not l hl).symm (hw ((rankPrice_eq_iff w l m).mp (by linarith)))

/-- First comparison (`\label{lem.subset-j}`(1)): cheaper-than-`j` unmatched goods agree. -/
theorem obmAvailGoodsWithout_inter_cheaperGoods (tie : S → ℕ) (j : S) {w : S → ℝ}
    (hw : Function.Injective w) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (t : Fin (Fintype.card B)) :
    (obmAvailGoodsWithout tie j w E ρ t : Set S) ∩ obmCheaperGoods w j =
      (obmAvailGoods tie w E ρ t : Set S) ∩ obmCheaperGoods w j := by
  rw [obmAvailGoodsWithout_def, obmAvailGoods_def]
  exact obmAvailGoodsWithout_prefix_inter_cheaper tie j hw E ρ t.val t.isLt.le

/-- Second comparison (`\label{lem.subset-j}`(2)): pricier-than-`j` unmatched goods in
$\mathcal{R}_j$ are contained in those of $\mathcal{R}$. -/
theorem obmAvailGoodsWithout_inter_pricierGoods_subset (tie : S → ℕ) (j : S) {w : S → ℝ}
    (hw : Function.Injective w) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (t : Fin (Fintype.card B)) :
    (obmAvailGoodsWithout tie j w E ρ t : Set S) ∩ obmPricierGoods w j ⊆
      (obmAvailGoods tie w E ρ t : Set S) ∩ obmPricierGoods w j := by
  rw [obmAvailGoodsWithout_def, obmAvailGoods_def]
  exact obmAvailGoodsWithout_prefix_inter_pricier tie j hw E ρ t.val t.isLt.le

/-- Unmatched goods in $\mathcal{R}_j$ are a subset of unmatched goods in $\mathcal{R}$. -/
theorem obmAvailGoodsWithout_subset (tie : S → ℕ) (j : S) {w : S → ℝ} (hw : Function.Injective w)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) (t : Fin (Fintype.card B)) :
    obmAvailGoodsWithout tie j w E ρ t ⊆ obmAvailGoods tie w E ρ t := fun k hk ↦ by
  have hne : k ≠ j := fun heq ↦ obmAvailGoodsWithout_notMem_self tie j w E ρ t (heq ▸ hk)
  rcases lt_or_gt_of_ne (fun heq ↦ hne (hw heq)) with hlt | hgt
  · have hch : k ∈ obmCheaperGoods w j := (rankPrice_lt_iff w k j).mpr hlt
    simpa [Set.mem_inter_iff, Finset.mem_coe, hch, hk] using congrArg (fun S' : Set S ↦ k ∈ S')
      (obmAvailGoodsWithout_inter_cheaperGoods tie j hw E ρ t)
  · exact (obmAvailGoodsWithout_inter_pricierGoods_subset tie j hw E ρ t
      ⟨hk, (rankPrice_lt_iff w j k).mpr hgt⟩).1

/-- Corollary (`\label{cor.subset-j}`(1)): cheaper-than-`j` available neighbors agree. -/
theorem obmAvailNeighborsWithout_inter_cheaperGoods (tie : S → ℕ) (j : S) {w : S → ℝ}
    (hw : Function.Injective w) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (t : Fin (Fintype.card B)) :
    (obmAvailNeighborsWithout tie j w E ρ t : Set S) ∩ obmCheaperGoods w j =
      (obmAvailNeighbors tie w E ρ t : Set S) ∩ obmCheaperGoods w j := by
  have hT := obmAvailGoodsWithout_inter_cheaperGoods tie j hw E ρ t; ext k
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_obmAvailNeighborsWithout_iff,
    mem_obmAvailNeighbors_iff, mem_obmWithoutGood_iff, mem_obmCheaperGoods_iff]
  refine ⟨fun ⟨⟨⟨hE, _⟩, hkT⟩, hlt⟩ ↦ ⟨⟨hE, ?_⟩, hlt⟩,
      fun ⟨⟨hE, hkT⟩, hlt⟩ ↦ ⟨⟨⟨hE, fun heq ↦ lt_irrefl _ (heq ▸ hlt)⟩, ?_⟩, hlt⟩⟩ <;>
    simpa [Set.mem_inter_iff, Finset.mem_coe, mem_obmCheaperGoods_iff, hlt, hkT] using
      congrArg (fun S' : Set S ↦ k ∈ S') hT

/-- Corollary (`\label{cor.subset-j}`(2)): pricier-than-`j` available neighbors in $\mathcal{R}_j$
are contained in those of $\mathcal{R}$. -/
theorem obmAvailNeighborsWithout_inter_pricierGoods_subset (tie : S → ℕ) (j : S) {w : S → ℝ}
    (hw : Function.Injective w) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (t : Fin (Fintype.card B)) :
    (obmAvailNeighborsWithout tie j w E ρ t : Set S) ∩ obmPricierGoods w j ⊆
      (obmAvailNeighbors tie w E ρ t : Set S) ∩ obmPricierGoods w j := by
  have hT := obmAvailGoodsWithout_inter_pricierGoods_subset tie j hw E ρ t; intro k hk
  simp only [Set.mem_inter_iff, Finset.mem_coe, mem_obmAvailNeighborsWithout_iff,
    mem_obmAvailNeighbors_iff, mem_obmWithoutGood_iff, mem_obmPricierGoods_iff] at hk ⊢
  exact ⟨⟨hk.1.1.1, (hT ⟨hk.1.2, hk.2⟩).1⟩, hk.2⟩

/-- Corollary (`\label{cor.subset-j}`(3)): available neighbors in $\mathcal{R}_j$ are a subset of
available neighbors in $\mathcal{R}$. -/
theorem obmAvailNeighborsWithout_subset (tie : S → ℕ) (j : S) {w : S → ℝ}
    (hw : Function.Injective w) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (t : Fin (Fintype.card B)) :
    obmAvailNeighborsWithout tie j w E ρ t ⊆ obmAvailNeighbors tie w E ρ t := fun _ hk ↦ by
  rw [mem_obmAvailNeighborsWithout_iff, mem_obmWithoutGood_iff] at hk
  rw [mem_obmAvailNeighbors_iff]; exact ⟨hk.1.1, obmAvailGoodsWithout_subset tie j hw E ρ t hk.2⟩

end DeletedGoodComparison

/-! ### Edge Threshold, No-Surpassing Property, and Matching Guarantee -/

section ThresholdAndNoSurpassing

variable {B S : Type*} [Fintype B] [Fintype S]

/-- Threshold $u_e$: buyer `i`'s utility in $\mathcal{R}_j$. -/
def obmThreshold (tie : S → ℕ) (j : S) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) : ℝ :=
  obmUtility tie w (obmWithoutGood E j) ρ i

/-- Definitional unfolding of `obmThreshold`. -/
theorem obmThreshold_def (tie : S → ℕ) (j : S) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    obmThreshold tie j w E ρ i = obmUtility tie w (obmWithoutGood E j) ρ i := by rfl

private theorem obmThreshold_eq_of_chooseBest (tie : S → ℕ) (j : S) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    obmThreshold tie j w E ρ i =
      match chooseBest tie (obmAvailNeighborsWithout tie j w E ρ (ρ.symm i) : Set S)
          (fun m ↦ 1 - rankPrice w m) with
      | none => 0
      | some k => 1 - rankPrice w k := by
  rw [obmThreshold_def]; have hρ := ρ.apply_symm_apply i
  rcases hopt : chooseBest tie (obmAvailNeighborsWithout tie j w E ρ (ρ.symm i) : Set S)
      (fun m ↦ 1 - rankPrice w m) with _ | k
  · exact obmUtility_eq_zero_of_unmatched fun k hk ↦ by
      rw [← hρ, rankingEconRun_withoutGood_mem_iff_chooseBest_availNeighborsWithout, hopt] at hk
      cases hk
  · exact obmUtility_eq_of_mem <| by
      rw [← hρ, rankingEconRun_withoutGood_mem_iff_chooseBest_availNeighborsWithout]; exact hopt

/-- Range bound for `obmThreshold`: if `w k ∈ [0, 1]` for `k ≠ j`, `obmThreshold ∈ [0, 1 - e⁻¹]`. -/
theorem obmThreshold_mem_Icc (tie : S → ℕ) (j : S) {w : S → ℝ}
    (hw : ∀ k : S, k ≠ j → w k ∈ Set.Icc (0 : ℝ) 1) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    obmThreshold tie j w E ρ i ∈ Set.Icc (0 : ℝ) (1 - (Real.exp 1)⁻¹) := by
  rw [obmThreshold_def]
  by_cases hmat : ∃ k : S, (i, k) ∈ rankingEconRun tie w (obmWithoutGood E j) ρ
  · obtain ⟨k, hk⟩ := hmat
    have hME := (isBipartiteMatching_iff.mp
      (rankingEconRun_isBipartiteMatching tie w (obmWithoutGood E j) ρ)).1 (i, k) hk
    have hp := rankPrice_mem_Icc_of_mem_Icc (hw k hME.2)
    rw [obmUtility_eq_of_mem hk, Set.mem_Icc]; rw [Set.mem_Icc, Real.exp_neg] at hp
    exact ⟨by linarith, by linarith⟩
  · push Not at hmat; rw [obmUtility_eq_zero_of_unmatched hmat, Set.mem_Icc]
    exact ⟨le_rfl, by have := inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one); linarith⟩

/-- Coordinate-`j` independence of `obmThreshold`. -/
theorem obmThreshold_eq_of_forall_ne (tie : S → ℕ) (j : S) {w₁ w₂ : S → ℝ}
    (hw : ∀ k : S, k ≠ j → w₁ k = w₂ k) (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B)
    (i : B) : obmThreshold tie j w₁ E ρ i = obmThreshold tie j w₂ E ρ i := by
  rw [obmThreshold_def, obmThreshold_def]
  have hM : rankingEconRun tie w₁ (obmWithoutGood E j) ρ =
      rankingEconRun tie w₂ (obmWithoutGood E j) ρ := by
    rw [rankingEconRun_eq_rankingPrefixState, rankingEconRun_eq_rankingPrefixState]
    exact congrArg Prod.fst (rankingPrefixState_congr_chooseBest tie tie _ _ (obmWithoutGood E j) ρ
      (fun _ _ ↦ chooseBest_congr tie (fun _ ↦ Iff.rfl) fun m hm ↦ by
        rw [rankPrice_def, rankPrice_def, hw m hm.1.2])
      (Fintype.card B) le_rfl)
  rw [obmUtility_def, obmUtility_def, hM]; refine Finset.sum_congr rfl fun e he ↦ ?_
  have he_ne := ((isBipartiteMatching_iff.mp
    (rankingEconRun_isBipartiteMatching tie w₂ (obmWithoutGood E j) ρ)).1 e he).2
  simp [show rankPrice w₁ e.2 = rankPrice w₂ e.2 by rw [rankPrice_def, rankPrice_def, hw e.2 he_ne]]

/-- Measurability of `w ↦ obmThreshold tie j w E ρ i`. -/
@[fun_prop]
theorem obmThreshold_measurable (tie : S → ℕ) (j : S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    Measurable (fun w : S → ℝ ↦ obmThreshold tie j w E ρ i) := by
  simp_rw [obmThreshold_def]; exact obmUtility_measurable tie (obmWithoutGood E j) ρ i

/-- Integrability of `w ↦ obmThreshold tie j w E ρ i` under `rankMeasure S`. -/
theorem obmThreshold_integrable (tie : S → ℕ) (j : S) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    Integrable (fun w : S → ℝ ↦ obmThreshold tie j w E ρ i) (rankMeasure S) := by
  simp_rw [obmThreshold_def]; exact obmUtility_integrable tie (obmWithoutGood E j) ρ i

/-- No-Surpassing property for OBM. -/
def OBMNoSurpassing (tie : S → ℕ) (w : S → ℝ) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) (j : S) : Prop :=
  (∀ k ∈ obmAvailNeighborsWithout tie j w E ρ (ρ.symm i),
    1 - rankPrice w k < 1 - rankPrice w j) →
    ∀ k ∈ obmAvailNeighbors tie w E ρ (ρ.symm i),
      1 - rankPrice w k ≤ 1 - rankPrice w j

/-- Equivalence unfolding `OBMNoSurpassing`. -/
@[simp, grind =]
theorem obmNoSurpassing_iff {tie : S → ℕ} {w : S → ℝ} {E : Set (B × S)}
    {ρ : Fin (Fintype.card B) ≃ B} {i : B} {j : S} :
    OBMNoSurpassing tie w E ρ i j ↔
      (∀ k ∈ obmAvailNeighborsWithout tie j w E ρ (ρ.symm i),
        1 - rankPrice w k < 1 - rankPrice w j) →
        ∀ k ∈ obmAvailNeighbors tie w E ρ (ρ.symm i),
          1 - rankPrice w k ≤ 1 - rankPrice w j := by rfl

/-- Lemma: `OBMNoSurpassing` holds for distinct prices. -/
theorem obmNoSurpassing_of_injective (tie : S → ℕ) {w : S → ℝ} (hw : Function.Injective w)
    (E : Set (B × S)) (ρ : Fin (Fintype.card B) ≃ B) (i : B) (j : S) :
    OBMNoSurpassing tie w E ρ i j := by
  rw [obmNoSurpassing_iff]; intro hlt k hk; by_contra hnot; rw [not_le] at hnot
  have h_in : k ∈ (obmAvailNeighbors tie w E ρ (ρ.symm i) : Set S) ∩ obmCheaperGoods w j :=
    ⟨hk, by rw [mem_obmCheaperGoods_iff]; linarith⟩
  rw [← obmAvailNeighborsWithout_inter_cheaperGoods tie j hw E ρ (ρ.symm i)] at h_in
  exact lt_irrefl _ ((hlt k h_in.1).trans hnot)

/-- First part of `\label{lem.R}`: `obmThreshold tie j w E ρ i ≤ obmUtility tie w E ρ i`. -/
theorem obmThreshold_le_obmUtility (tie : S → ℕ) (j : S) {w : S → ℝ}
    (hw_inj : Function.Injective w) (hw_mem : ∀ k : S, w k ∈ Set.Icc (0 : ℝ) 1) (E : Set (B × S))
    (ρ : Fin (Fintype.card B) ≃ B) (i : B) :
    obmThreshold tie j w E ρ i ≤ obmUtility tie w E ρ i := by
  have hρ := ρ.apply_symm_apply i; rw [obmThreshold_eq_of_chooseBest]
  rcases hopt : chooseBest tie (obmAvailNeighborsWithout tie j w E ρ (ρ.symm i) : Set S)
      (fun m ↦ 1 - rankPrice w m) with _ | k
  · exact (obmUtility_mem_Icc tie hw_mem E ρ i).1
  · have hk_av := obmAvailNeighborsWithout_subset tie j hw_inj E ρ (ρ.symm i)
      (mem_of_chooseBest_eq_some hopt)
    obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (isSome_chooseBest_iff.mpr ⟨k, hk_av⟩ :
      (chooseBest tie (obmAvailNeighbors tie w E ρ (ρ.symm i) : Set S)
        (fun m ↦ 1 - rankPrice w m)).isSome)
    rw [obmUtility_eq_of_mem (by
      rw [← hρ, rankingEconRun_mem_iff_chooseBest_availNeighbors]; exact hk')]
    exact score_le_of_chooseBest_eq_some hk' hk_av

/-- Second part of `\label{lem.R}`: when `rankPrice w j < 1 - obmThreshold tie j w E ρ i`,
good `j` is matched and accrues revenue `rankPrice w j`. -/
theorem obmRevenue_eq_rankPrice_of_rankPrice_lt (tie : S → ℕ) {E : Set (B × S)} {i : B} {j : S}
    (hij : (i, j) ∈ E) {w : S → ℝ} (hw_inj : Function.Injective w)
    (ρ : Fin (Fintype.card B) ≃ B)
    (hlt : rankPrice w j < 1 - obmThreshold tie j w E ρ i) :
    (∃ i' : B, (i', j) ∈ rankingEconRun tie w E ρ) ∧
      obmRevenue tie w E ρ j = rankPrice w j := by
  have hmat : ∃ i' : B, (i', j) ∈ rankingEconRun tie w E ρ := by
    by_cases hj_av : j ∈ obmAvailGoods tie w E ρ (ρ.symm i)
    · have hj_nb : j ∈ obmAvailNeighbors tie w E ρ (ρ.symm i) := by
        rw [mem_obmAvailNeighbors_iff, ρ.apply_symm_apply i]; exact ⟨hij, hj_av⟩
      have hbetter : ∀ k ∈ obmAvailNeighborsWithout tie j w E ρ (ρ.symm i),
          1 - rankPrice w k < 1 - rankPrice w j := fun k hk ↦ by
        obtain ⟨kB, hkB⟩ := Option.isSome_iff_exists.mp (isSome_chooseBest_iff.mpr ⟨k, hk⟩ :
          (chooseBest tie (obmAvailNeighborsWithout tie j w E ρ (ρ.symm i) : Set S)
            (fun m ↦ 1 - rankPrice w m)).isSome)
        have hthr : obmThreshold tie j w E ρ i = 1 - rankPrice w kB := by
          rw [obmThreshold_eq_of_chooseBest, hkB]
        linarith [score_le_of_chooseBest_eq_some hkB hk]
      have hbest := chooseBest_eq_some_of_forall_lt tie hj_nb fun k hk hne ↦
        lt_of_le_of_ne (obmNoSurpassing_of_injective tie hw_inj E ρ i j hbetter k hk) fun heq ↦
          hne (hw_inj ((rankPrice_eq_iff w k j).mp (by linarith)))
      exact ⟨i, by rw [← ρ.apply_symm_apply i, rankingEconRun_mem_iff_chooseBest_availNeighbors]
                   exact hbest⟩
    · exact exists_mem_rankingEconRun_of_notMem_obmAvailGoods hj_av
  obtain ⟨i', hi'⟩ := hmat; exact ⟨⟨i', hi'⟩, obmRevenue_eq_of_mem hi'⟩

/-- Combined statement of `\label{lem.R}`. -/
theorem obmThreshold_le_and_revenue_eq (tie : S → ℕ) {E : Set (B × S)} {i : B} {j : S}
    (hij : (i, j) ∈ E) {w : S → ℝ} (hw_inj : Function.Injective w)
    (hw_mem : ∀ k : S, w k ∈ Set.Icc (0 : ℝ) 1) (ρ : Fin (Fintype.card B) ≃ B) :
    obmThreshold tie j w E ρ i ≤ obmUtility tie w E ρ i ∧
      (rankPrice w j < 1 - obmThreshold tie j w E ρ i →
        (∃ i' : B, (i', j) ∈ rankingEconRun tie w E ρ) ∧
          obmRevenue tie w E ρ j = rankPrice w j) :=
  ⟨obmThreshold_le_obmUtility tie j hw_inj hw_mem E ρ i,
    fun hlt ↦ obmRevenue_eq_rankPrice_of_rankPrice_lt tie hij hw_inj ρ hlt⟩

end ThresholdAndNoSurpassing

end Papers.arxiv_2107_10777
