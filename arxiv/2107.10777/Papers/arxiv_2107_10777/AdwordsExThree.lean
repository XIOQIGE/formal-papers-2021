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

public import Papers.arxiv_2107_10777.AdwordsCounterexamples
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Strict-Budget Greedy Obstruction and Example `\label{ex.three}` (`GENERAL` Adwords)

Formalization of `\label{sec.diff-GENERAL}` and Example `\label{ex.three}` (`Adwords.tex`,
lines 31–48), contrasting deterministic strict-budget greedy algorithms with the randomized
rank-price strict-budget greedy online algorithm `adwStrictAlg` (`IsOnlineAdwordsAlg`,
`IsGreedyStrictAdwordsRun`):

- **Instances $I_1, I_2, I_3$**: `adwExThreeE12`, `adwExThreeE3`,
  `adwExThreeBid12`, `adwExThreeBid3`, `adwExThreeB`, `adwExThreeP12`, `adwExThreeP3`,
  `adwExThree_isComplete12`, `adwExThree_isComplete3`.
- **Strict-budget greedy algorithm**: `adwStrictStepChoice`, `adwStrictStepChoice_def`,
  `adwStrictMatchingAt`, `adwStrictAlg`, `adwStrictAlg_def`, `isOnlineAdwordsAlg_adwStrictAlg`,
  `IsGreedyStrictAdwordsStep`, `isGreedyStrictAdwordsStep_iff`, `IsGreedyStrictAdwordsRun`,
  `isGreedyStrictAdwordsRun_iff`, `isGreedyStrictAdwordsRun_adwStrictMatchingAt`.
- **Deterministic vs. randomized bounds (`Adwords.tex`, line 35)**:
  `adwExThree_min_strict_rev_le`, `adwExThree_expected_strict_eq_three_halves`,
  `adwExThree_min_expected_online_le_three_halves`, `adwExThree_disproof_randomized_greedy_gt_W`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

section ExThreeHelpers

private lemma mem_insert_classical_ex3 {α : Type*} (a x : α) (s : Finset α) :
    x ∈ @Insert.insert α (Finset α) (@Finset.instInsert α (Classical.decEq α)) a s ↔
      x = a ∨ x ∈ s := by let _ := Classical.decEq α; exact Finset.mem_insert

private lemma matchedQueriesFor_eq_of_mem_ex3 {Q A : Type*} (M : Finset (Q × A))
    (j : A) (S : Finset Q) (h : ∀ q, (q, j) ∈ M ↔ q ∈ S) : matchedQueriesFor M j = S := by
  ext q; rw [mem_matchedQueriesFor, h]

private lemma card_filter_lt_eq_ex3 (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
  have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < k) = (Finset.univ : Finset (Fin k)).map
      ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_fin]

private lemma matchedQueriesFor_insert_self_ex3 {Q A : Type*} (M : Finset (Q × A)) (i : Q)
    (j : A) : matchedQueriesFor
      (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) (i, j) M) j =
      @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) i (matchedQueriesFor M j) := by
  classical ext q; simp [mem_matchedQueriesFor]

private lemma matchedQueriesFor_insert_ne_ex3 {Q A : Type*} (M : Finset (Q × A)) (i : Q)
    {j l : A} (hlj : l ≠ j) : matchedQueriesFor
      (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) (i, j) M) l =
      matchedQueriesFor M l := by classical ext q; simp [mem_matchedQueriesFor, hlj]

private lemma sum_matchedQueriesFor_insert_self_ex3 {Q A : Type*} (bid : Q → A → ℕ)
    (M : Finset (Q × A)) {i : Q} {j : A} (hi : i ∉ matchedQueriesFor M j) :
    ∑ q ∈ matchedQueriesFor
      (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) (i, j) M) j, bid q j =
      (∑ q ∈ matchedQueriesFor M j, bid q j) + bid i j := by
  let _ := Classical.decEq Q; rw [matchedQueriesFor_insert_self_ex3]
  exact (Finset.sum_insert hi).trans (Nat.add_comm _ _)

end ExThreeHelpers

section ExThreeInstances

/-- Edge set for instances $I_1$ (`b = 0`) and $I_2$ (`b = 1`) of Example `\label{ex.three}`. -/
def adwExThreeE12 (W : ℕ) (b : Fin 2) : Set (Fin (W + 1) × Fin 2) := {e | e.1.val < W ∨ e.2 = b}

/-- Complete bipartite edge set for instance $I_3$ of Example `\label{ex.three}`. -/
def adwExThreeE3 (W : ℕ) : Set (Fin (2 * W) × Fin 2) := Set.univ

/-- Bid profile for instances $I_1, I_2$ (`1` on `q < W`, else `W`). -/
def adwExThreeBid12 (W : ℕ) (q : Fin (W + 1)) (_ : Fin 2) : ℕ := if q.val < W then 1 else W

/-- Unit bid profile for instance $I_3$ of Example `\label{ex.three}`. -/
def adwExThreeBid3 {W : ℕ} (_ : Fin (2 * W)) (_ : Fin 2) : ℕ := 1

/-- Symmetric budget vector `(W, W)` for Example `\label{ex.three}`. -/
def adwExThreeB (W : ℕ) : Fin 2 → ℕ := fun _ ↦ W

/-- Optimal offline matching of weight `2 * W` on $I_1$ (`b = 0`) and $I_2$ (`b = 1`). -/
def adwExThreeP12 (W : ℕ) (b : Fin 2) : Finset (Fin (W + 1) × Fin 2) :=
  @Insert.insert (Fin (W + 1) × Fin 2) (Finset (Fin (W + 1) × Fin 2))
    (@Finset.instInsert _ (Classical.decEq _)) (⟨W, Nat.lt_succ_self W⟩, b)
    ((Finset.univ.filter fun q : Fin (W + 1) ↦ q.val < W).map
      ⟨fun q ↦ (q, 1 - b), fun _ _ h ↦ (Prod.mk.inj h).1⟩)

/-- Optimal offline matching of weight `2 * W` on $I_3$. -/
def adwExThreeP3 (W : ℕ) : Finset (Fin (2 * W) × Fin 2) :=
  Finset.univ.map ⟨fun q : Fin (2 * W) ↦ (q, if q.val < W then 0 else 1),
    fun _ _ h ↦ (Prod.mk.inj h).1⟩

/-- Instances $I_1, I_2$ (`W ≥ 1`) have complete offline matching `adwExThreeP12` of weight `2*W`.
-/
theorem adwExThree_isComplete12 {W : ℕ} (hW : 1 ≤ W) (b : Fin 2) :
    IsGeneralAdwordsInstance (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W) ∧
      IsCompleteAdwordsMatching (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W)
        (adwExThreeP12 W b) ∧
      adwordsWeight (adwExThreeBid12 W) (adwExThreeP12 W b) = 2 * W := by
  classical
  have hnb : b ≠ 1 - b := by fin_cases b <;> decide
  have hP : ∀ e : Fin (W + 1) × Fin 2, e ∈ adwExThreeP12 W b ↔
      e = (⟨W, Nat.lt_succ_self W⟩, b) ∨ (e.1.val < W ∧ e.2 = 1 - b) := fun e ↦ by
    simp only [adwExThreeP12, Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨by rintro (rfl | ⟨q, hq, hqe⟩); exacts [Or.inl rfl,
        Or.inr ⟨(Prod.mk.inj hqe).1 ▸ hq, (Prod.mk.inj hqe).2.symm⟩],
      by rintro (rfl | ⟨hq, hnb'⟩); exacts [Or.inl rfl, Or.inr ⟨e.1, hq, Prod.ext rfl hnb'.symm⟩]⟩
  have hsum : ∀ j : Fin 2,
      ∑ i ∈ matchedQueriesFor (adwExThreeP12 W b) j, adwExThreeBid12 W i j = W := fun j ↦ by
    rcases eq_or_ne j b with rfl | hjb
    · rw [matchedQueriesFor_eq_of_mem_ex3 _ j {⟨W, Nat.lt_succ_self W⟩} fun q ↦ by
        simp only [hP, Finset.mem_singleton, Prod.mk.injEq, and_true]
        exact ⟨by rintro (rfl | ⟨_, h⟩); exacts [rfl, absurd h hnb], Or.inl⟩]
      simp [adwExThreeBid12]
    · obtain rfl : j = 1 - b := by fin_cases b <;> fin_cases j <;> simp_all
      rw [matchedQueriesFor_eq_of_mem_ex3 _ (1 - b)
        (Finset.univ.filter fun q : Fin (W + 1) ↦ q.val < W) fun q ↦ by
          simp only [hP, Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, and_true]
          exact ⟨by rintro (⟨_, h⟩ | hq); exacts [absurd h hnb.symm, hq], Or.inr⟩,
        Finset.sum_congr rfl fun q hq ↦ show adwExThreeBid12 W q (1 - b) = 1 by
          simp [adwExThreeBid12, (Finset.mem_filter.mp hq).2],
        Finset.sum_const, card_filter_lt_eq_ex3 (W + 1) W (by omega), smul_eq_mul, mul_one]
  refine ⟨isGeneralAdwordsInstance_iff.mpr ⟨fun _ _ _ ↦ by
      dsimp [adwExThreeBid12]; split_ifs <;> omega,
    ⟨fun _ ↦ hW, fun _ _ _ ↦ by dsimp [adwExThreeBid12, adwExThreeB]; split_ifs <;> omega⟩⟩,
    isCompleteAdwordsMatching_iff.mpr ⟨isQueryMatching_iff.mpr ⟨fun e he ↦ by
      rcases (hP e).mp he with rfl | ⟨hq, _⟩; exacts [Or.inr rfl, Or.inl hq],
      fun e₁ he₁ e₂ he₂ hq ↦ by
        rcases (hP e₁).mp he₁ with rfl | ⟨_, h1⟩ <;> rcases (hP e₂).mp he₂ with rfl | ⟨_, h2⟩ <;>
          first | rfl | exact Prod.ext hq (h1.trans h2.symm) |
            exact False.elim (by have := congrArg Fin.val hq; simp at this; omega)⟩, hsum⟩, ?_⟩
  rw [adwordsWeight_def, sum_queryMatching_eq_sum_fiber (adwExThreeP12 W b)]; simp [hsum, two_mul]

/-- Instance $I_3$ (`W ≥ 1`) has complete offline matching `adwExThreeP3` of weight `2 * W`. -/
theorem adwExThree_isComplete3 {W : ℕ} (hW : 1 ≤ W) :
    IsGeneralAdwordsInstance (adwExThreeE3 W) (adwExThreeBid3 (W := W)) (adwExThreeB W) ∧
      IsCompleteAdwordsMatching (adwExThreeE3 W) (adwExThreeBid3 (W := W)) (adwExThreeB W)
        (adwExThreeP3 W) ∧
      adwordsWeight (adwExThreeBid3 (W := W)) (adwExThreeP3 W) = 2 * W := by
  classical
  have hmem3 : ∀ {e : Fin (2 * W) × Fin 2}, e ∈ adwExThreeP3 W ↔
      e.2 = if e.1.val < W then 0 else 1 := fun {e} ↦ by
    simp only [adwExThreeP3, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, ha⟩ ↦ by rw [← (Prod.mk.inj ha).2, (Prod.mk.inj ha).1],
      fun h ↦ ⟨e.1, Prod.ext rfl h.symm⟩⟩
  refine ⟨isGeneralAdwordsInstance_iff.mpr
      ⟨fun _ _ _ ↦ Nat.one_pos, ⟨fun _ ↦ hW, fun _ _ _ ↦ hW⟩⟩,
    isCompleteAdwordsMatching_iff.mpr ⟨isQueryMatching_iff.mpr ⟨fun _ _ ↦ trivial,
      fun e₁ he₁ e₂ he₂ hq ↦ by
        rw [hmem3] at he₁ he₂; exact Prod.ext hq (he₁.trans (hq ▸ he₂.symm))⟩,
      fun j ↦ ?_⟩, ?_⟩
  · fin_cases j <;> dsimp
    · rw [matchedQueriesFor_eq_of_mem_ex3 _ 0 (Finset.univ.filter fun q : Fin (2 * W) ↦ q.val < W)
        (fun q ↦ by simp only [hmem3]; split_ifs with hq <;> simp [hq])]
      simp [adwExThreeBid3, card_filter_lt_eq_ex3 (2 * W) W (by omega), adwExThreeB]
    · have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * W))))
        (p := fun q : Fin (2 * W) ↦ q.val < W)
      rw [card_filter_lt_eq_ex3 (2 * W) W (by omega), Finset.card_univ, Fintype.card_fin] at hc
      rw [matchedQueriesFor_eq_of_mem_ex3 _ 1
        (Finset.univ.filter fun q : Fin (2 * W) ↦ ¬ q.val < W) (fun q ↦ by
          simp only [hmem3, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp_all),
        show ∑ i ∈ Finset.univ.filter fun q : Fin (2 * W) ↦ ¬ q.val < W,
          adwExThreeBid3 (W := W) i 1 =
          (Finset.univ.filter fun q : Fin (2 * W) ↦ ¬ q.val < W).card by
          simp [adwExThreeBid3]]
      dsimp [adwExThreeB]; omega
  · rw [adwordsWeight_def, adwExThreeP3, Finset.sum_map]; simp [adwExThreeBid3, two_mul]

end ExThreeInstances

section StrictGreedyAlgorithm

/-- Strict no-fake-money greedy step (`bid i j ≤ L j`). -/
def adwStrictStepChoice {Q A : Type*} [Fintype A] (tie : A → ℕ) (E : Set (Q × A))
    (bid : Q → A → ℕ) (w : A → ℝ) (i : Q) (L : A → ℕ) : Option A :=
  chooseBest tie {j : A | (i, j) ∈ E ∧ bid i j ≤ L j}
    (fun j ↦ (bid i j : ℝ) * (1 - rankPrice w j))

/-- Definitional unfolding of `adwStrictStepChoice`. -/
theorem adwStrictStepChoice_def {Q A : Type*} [Fintype A] (tie : A → ℕ) (E : Set (Q × A))
    (bid : Q → A → ℕ) (w : A → ℝ) (i : Q) (L : A → ℕ) :
    adwStrictStepChoice tie E bid w i L =
      chooseBest tie {j : A | (i, j) ∈ E ∧ bid i j ≤ L j}
        (fun j ↦ (bid i j : ℝ) * (1 - rankPrice w j)) := by rfl

/-- Strict no-fake-money greedy matching after processing `t` queries of `ρ`. -/
def adwStrictMatchingAt {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A))
    (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ) :
    ℕ → Finset (Q × A)
  | 0 => ∅
  | t + 1 => let M := adwStrictMatchingAt tie E bid B ρ w t
      if h : t < Fintype.card Q then
        match adwStrictStepChoice tie E bid w (ρ ⟨t, h⟩) (adwLeftoverOf B bid M) with
        | none => M
        | some j => @Insert.insert (Q × A) (Finset (Q × A))
            (@Finset.instInsert _ (Classical.decEq _)) (ρ ⟨t, h⟩, j) M
      else M

private lemma adwStrictMatchingAt_succ {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ)
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ)
    {t : ℕ} (ht : t < Fintype.card Q) :
    adwStrictMatchingAt tie E bid B ρ w (t + 1) =
      match adwStrictStepChoice tie E bid w (ρ ⟨t, ht⟩)
          (adwLeftoverOf B bid (adwStrictMatchingAt tie E bid B ρ w t)) with
      | none => adwStrictMatchingAt tie E bid B ρ w t
      | some j => @Insert.insert (Q × A) (Finset (Q × A))
          (@Finset.instInsert _ (Classical.decEq _)) (ρ ⟨t, ht⟩, j)
          (adwStrictMatchingAt tie E bid B ρ w t) := by
  conv_lhs => unfold adwStrictMatchingAt
  rw [dite_eq_left_of_eq_true (eq_true ht)]

/-- Randomized rank-price strict-budget greedy online Adwords algorithm. -/
def adwStrictAlg {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (w : A → ℝ)
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) :
    Finset (Q × A) :=
  adwStrictMatchingAt tie E bid B ρ w (Fintype.card Q)

/-- Definitional unfolding of `adwStrictAlg`. -/
theorem adwStrictAlg_def {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (w : A → ℝ)
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) :
    adwStrictAlg tie w E bid B ρ = adwStrictMatchingAt tie E bid B ρ w (Fintype.card Q) := by rfl

/-- A single query-arrival transition `M ↦ M'` on query `i` is strict-budget greedy if whenever
some incident bidder `j` satisfies `bid i j ≤ adwLeftoverOf B bid M j`, query `i` is matched to
some such bidder `j`, and otherwise `M' = M` (`Adwords.tex`, line 35). -/
def IsGreedyStrictAdwordsStep {Q A : Type*} (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ)
    (i : Q) (M M' : Finset (Q × A)) : Prop :=
  ((∃ j : A, (i, j) ∈ E ∧ bid i j ≤ adwLeftoverOf B bid M j) →
    ∃ j : A, (i, j) ∈ E ∧ bid i j ≤ adwLeftoverOf B bid M j ∧
      M' = @Insert.insert (Q × A) (Finset (Q × A)) (@Finset.instInsert _ (Classical.decEq _))
        (i, j) M) ∧
  ((∀ j : A, ¬ ((i, j) ∈ E ∧ bid i j ≤ adwLeftoverOf B bid M j)) → M' = M)

/-- Equivalence unfolding `IsGreedyStrictAdwordsStep`. -/
@[simp, grind =]
theorem isGreedyStrictAdwordsStep_iff {Q A : Type*} {E : Set (Q × A)} {bid : Q → A → ℕ}
    {B : A → ℕ} {i : Q} {M M' : Finset (Q × A)} :
    IsGreedyStrictAdwordsStep E bid B i M M' ↔
      ((∃ j : A, (i, j) ∈ E ∧ bid i j ≤ adwLeftoverOf B bid M j) →
        ∃ j : A, (i, j) ∈ E ∧ bid i j ≤ adwLeftoverOf B bid M j ∧
          M' = @Insert.insert (Q × A) (Finset (Q × A)) (@Finset.instInsert _ (Classical.decEq _))
            (i, j) M) ∧
      ((∀ j : A, ¬ ((i, j) ∈ E ∧ bid i j ≤ adwLeftoverOf B bid M j)) → M' = M) := by rfl

/-- A matching sequence `M : ℕ → Finset (Q × A)` along arrival order `ρ` is a strict-budget greedy
Adwords run if it starts empty and executes a strict-budget greedy step at every arrival `t`. -/
def IsGreedyStrictAdwordsRun {Q A : Type*} [Fintype Q] (E : Set (Q × A)) (bid : Q → A → ℕ)
    (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (M : ℕ → Finset (Q × A)) : Prop :=
  M 0 = ∅ ∧ ∀ t : Fin (Fintype.card Q),
    IsGreedyStrictAdwordsStep E bid B (ρ t) (M t.val) (M (t.val + 1))

/-- Equivalence unfolding `IsGreedyStrictAdwordsRun`. -/
@[simp, grind =]
theorem isGreedyStrictAdwordsRun_iff {Q A : Type*} [Fintype Q] {E : Set (Q × A)}
    {bid : Q → A → ℕ} {B : A → ℕ} {ρ : Fin (Fintype.card Q) ≃ Q}
    {M : ℕ → Finset (Q × A)} :
    IsGreedyStrictAdwordsRun E bid B ρ M ↔
      M 0 = ∅ ∧ ∀ t : Fin (Fintype.card Q),
        IsGreedyStrictAdwordsStep E bid B (ρ t) (M t.val) (M (t.val + 1)) := by rfl

/-- Every run of `adwStrictMatchingAt` is a strict-budget greedy Adwords run. -/
theorem isGreedyStrictAdwordsRun_adwStrictMatchingAt {Q A : Type*} [Fintype Q] [Fintype A]
    (tie : A → ℕ) (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ)
    (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ) :
    IsGreedyStrictAdwordsRun E bid B ρ (adwStrictMatchingAt tie E bid B ρ w) := by
  rw [isGreedyStrictAdwordsRun_iff]; refine ⟨rfl, fun t ↦ ?_⟩
  rw [isGreedyStrictAdwordsStep_iff, adwStrictMatchingAt_succ tie E bid B ρ w t.isLt]
  rcases hopt : adwStrictStepChoice tie E bid w (ρ t)
      (adwLeftoverOf B bid (adwStrictMatchingAt tie E bid B ρ w t.val)) with _ | j
  · exact ⟨fun ⟨a, ha⟩ ↦ absurd ha ((chooseBest_eq_none_iff.mp hopt) a), fun _ ↦ rfl⟩
  · have hj := mem_of_chooseBest_eq_some hopt
    exact ⟨fun _ ↦ ⟨j, hj.1, hj.2, rfl⟩, fun hno ↦ False.elim (hno j ⟨hj.1, hj.2⟩)⟩

private lemma adwStrict_realMoney_eq_weight {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ)
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ)
    (t : ℕ) :
    adwRealMoneyOf B bid (adwStrictMatchingAt tie E bid B ρ w t) =
      adwordsWeight bid (adwStrictMatchingAt tie E bid B ρ w t) ∧
    IsFeasibleAdwordsMatching E bid B (adwStrictMatchingAt tie E bid B ρ w t) ∧
    ∀ e ∈ adwStrictMatchingAt tie E bid B ρ w t, (ρ.symm e.1).val < t := by
  suffices h : IsFeasibleAdwordsMatching E bid B (adwStrictMatchingAt tie E bid B ρ w t) ∧
      ∀ e ∈ adwStrictMatchingAt tie E bid B ρ w t, (ρ.symm e.1).val < t by
    refine ⟨?_, h.1, h.2⟩
    rw [adwRealMoneyOf_def, adwordsWeight_def, sum_queryMatching_eq_sum_fiber _ bid]
    exact Finset.sum_congr rfl fun j _ ↦ min_eq_right ((isFeasibleAdwordsMatching_iff.mp h.1).2 j)
  induction t with
  | zero => simp [adwStrictMatchingAt, isFeasibleAdwordsMatching_iff]
  | succ s ih =>
    obtain ⟨hfeas, hpref⟩ := ih; obtain ⟨hqm, hbud⟩ := isFeasibleAdwordsMatching_iff.mp hfeas
    by_cases hs : s < Fintype.card Q; swap
    · rw [show adwStrictMatchingAt tie E bid B ρ w (s + 1) =
          adwStrictMatchingAt tie E bid B ρ w s by simp [adwStrictMatchingAt, hs]]
      exact ⟨hfeas, fun e he ↦ Nat.lt_succ_of_lt (hpref e he)⟩
    let M := adwStrictMatchingAt tie E bid B ρ w s
    rw [adwStrictMatchingAt_succ tie E bid B ρ w hs]
    rcases hopt : adwStrictStepChoice tie E bid w (ρ ⟨s, hs⟩) (adwLeftoverOf B bid M) with _ | l
    · exact ⟨hfeas, fun e he ↦ Nat.lt_succ_of_lt (hpref e he)⟩
    · dsimp only; have hmem := mem_of_chooseBest_eq_some hopt
      have hfr_edge : ∀ e ∈ M, e.1 ≠ ρ ⟨s, hs⟩ := fun e he heq ↦ by
        have := hpref e he; rw [heq, Equiv.symm_apply_apply] at this; exact Nat.lt_irrefl s this
      have hfr : ρ ⟨s, hs⟩ ∉ matchedQueriesFor M l := fun hm ↦
        hfr_edge (ρ ⟨s, hs⟩, l) (mem_matchedQueriesFor.mp hm) rfl
      refine ⟨isFeasibleAdwordsMatching_iff.mpr ⟨isQueryMatching_iff.mpr ⟨fun e he ↦ ?_,
        fun e₁ he₁ e₂ he₂ hq ↦ ?_⟩, fun j ↦ ?_⟩, fun e he ↦ ?_⟩
      · rw [mem_insert_classical_ex3] at he
        rcases he with rfl | heM; exacts [hmem.1, (isQueryMatching_iff.mp hqm).1 e heM]
      · rw [mem_insert_classical_ex3] at he₁ he₂
        rcases he₁ with rfl | h1 <;> rcases he₂ with rfl | h2
        exacts [rfl, absurd hq.symm (hfr_edge e₂ h2), absurd hq (hfr_edge e₁ h1),
          (isQueryMatching_iff.mp hqm).2 e₁ h1 e₂ h2 hq]
      · by_cases hjl : j = l
        · subst hjl; rw [sum_matchedQueriesFor_insert_self_ex3 bid M hfr]
          have hfit := hmem.2; rw [adwLeftoverOf_def] at hfit; have hj := hbud j
          dsimp only [M] at hfit hj ⊢; omega
        · rw [matchedQueriesFor_insert_ne_ex3 M _ hjl]; exact hbud j
      · rw [mem_insert_classical_ex3] at he
        rcases he with rfl | heM; exacts [by simp, Nat.lt_succ_of_lt (hpref e heM)]

private lemma adwStrictMatchingAt_mem_iff {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ)
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ)
    {k : ℕ} (t : Fin (Fintype.card Q)) (j : A) :
    (ρ t, j) ∈ adwStrictMatchingAt tie E bid B ρ w k ↔ t.val < k ∧
      adwStrictStepChoice tie E bid w (ρ t)
        (adwLeftoverOf B bid (adwStrictMatchingAt tie E bid B ρ w t.val)) = some j := by
  induction k with
  | zero => simp [adwStrictMatchingAt]
  | succ m ih =>
    by_cases hm : m < Fintype.card Q; swap
    · rw [show adwStrictMatchingAt tie E bid B ρ w (m + 1) =
          adwStrictMatchingAt tie E bid B ρ w m by simp [adwStrictMatchingAt, hm], ih]
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨Nat.lt_succ_of_lt ht, h⟩,
        fun ⟨_, h⟩ ↦ ⟨lt_of_lt_of_le t.isLt (not_lt.mp hm), h⟩⟩
    rw [adwStrictMatchingAt_succ tie E bid B ρ w hm]
    rcases hopt : adwStrictStepChoice tie E bid w (ρ ⟨m, hm⟩)
        (adwLeftoverOf B bid (adwStrictMatchingAt tie E bid B ρ w m)) with _ | j'
    · rw [ih]; refine ⟨fun ⟨ht, h⟩ ↦ ⟨Nat.lt_succ_of_lt ht, h⟩, fun ⟨ht, h⟩ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq; · exact ⟨hlt, h⟩
      · obtain rfl : t = ⟨m, hm⟩ := Fin.ext heq; rw [hopt] at h; cases h
    · dsimp only; rw [mem_insert_classical_ex3, ih]; refine ⟨?_, ?_⟩
      · rintro (heq | ⟨ht, h⟩); swap; · exact ⟨Nat.lt_succ_of_lt ht, h⟩
        obtain ⟨hq, rfl⟩ := Prod.mk.inj heq; exact ρ.injective hq ▸ ⟨Nat.lt_succ_self m, hopt⟩
      · rintro ⟨ht, h⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
        · exact Or.inr ⟨hlt, h⟩
        · obtain rfl : t = ⟨m, hm⟩ := Fin.ext heq; rw [hopt, Option.some.injEq] at h
          exact h ▸ Or.inl rfl

private lemma adwStrictMatchingAt_prefix_eq {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ)
    {E₁ E₂ : Set (Q × A)} {bid₁ bid₂ : Q → A → ℕ} (B : A → ℕ) {ρ₁ ρ₂ : Fin (Fintype.card Q) ≃ Q}
    (w : A → ℝ) {t₀ : ℕ}
    (hagree : ∀ t : Fin (Fintype.card Q), t.val < t₀ → ρ₁ t = ρ₂ t ∧ ∀ j : A,
      (((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂) ∧
        ((ρ₁ t, j) ∈ E₁ → bid₁ (ρ₁ t) j = bid₂ (ρ₂ t) j)))
    {m : ℕ} (hm : m ≤ t₀) :
    adwStrictMatchingAt tie E₁ bid₁ B ρ₁ w m = adwStrictMatchingAt tie E₂ bid₂ B ρ₂ w m := by
  induction m with
  | zero => rfl
  | succ s ih =>
    have hMs := ih (Nat.le_of_succ_le hm)
    have hLs : adwLeftoverOf B bid₁ (adwStrictMatchingAt tie E₁ bid₁ B ρ₁ w s) =
        adwLeftoverOf B bid₂ (adwStrictMatchingAt tie E₂ bid₂ B ρ₂ w s) := funext fun j ↦ by
      rw [adwLeftoverOf_def, adwLeftoverOf_def, ← hMs]; congr 1
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hlt := (adwStrict_realMoney_eq_weight tie E₁ bid₁ B ρ₁ w _).2.2
        (q, j) (mem_matchedQueriesFor.mp hq)
      have hmemE := (isQueryMatching_iff.mp (isFeasibleAdwordsMatching_iff.mp
        (adwStrict_realMoney_eq_weight tie E₁ bid₁ B ρ₁ w _).2.1).1).1
        (q, j) (mem_matchedQueriesFor.mp hq)
      let r := ρ₁.symm q; have hr : ρ₁ r = q := ρ₁.apply_symm_apply q; rw [← hr] at hmemE ⊢
      exact ((hagree r (lt_of_lt_of_le hlt (Nat.le_of_succ_le hm))).2 j).2 hmemE |>.trans
        (by rw [(hagree r (lt_of_lt_of_le hlt (Nat.le_of_succ_le hm))).1])
    by_cases hs : s < Fintype.card Q; swap; · simp [adwStrictMatchingAt, hs, hMs]
    let ts : Fin (Fintype.card Q) := ⟨s, hs⟩; obtain ⟨hρ, hedg⟩ := hagree ts hm
    have hch : adwStrictStepChoice tie E₁ bid₁ w (ρ₁ ts)
          (adwLeftoverOf B bid₁ (adwStrictMatchingAt tie E₁ bid₁ B ρ₁ w s)) =
        adwStrictStepChoice tie E₂ bid₂ w (ρ₂ ts)
          (adwLeftoverOf B bid₂ (adwStrictMatchingAt tie E₂ bid₂ B ρ₂ w s)) := by
      rw [adwStrictStepChoice_def, adwStrictStepChoice_def, hLs]
      exact chooseBest_congr tie
        (fun j ↦ ⟨fun ⟨hE, hle⟩ ↦ ⟨(hedg j).1.mp hE, (hedg j).2 hE ▸ hle⟩,
          fun ⟨hE, hle⟩ ↦ ⟨(hedg j).1.mpr hE, (hedg j).2 ((hedg j).1.mpr hE) ▸ hle⟩⟩)
        fun j hj ↦ by rw [(hedg j).2 hj.1]
    rw [adwStrictMatchingAt_succ tie E₁ bid₁ B ρ₁ w hs,
      adwStrictMatchingAt_succ tie E₂ bid₂ B ρ₂ w hs, hch, hMs, hρ]

private lemma isDiscreteMeasurable_adwStrictAlg {Q A : Type*} [Fintype Q] [Fintype A]
    (tie : A → ℕ) (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ)
    (ρ : Fin (Fintype.card Q) ≃ Q) :
    IsDiscreteMeasurable (fun w : A → ℝ ↦ adwStrictAlg tie w E bid B ρ) := by
  classical
  let stepFn : (A → ℝ) → Fin (Fintype.card Q) → Finset (Q × A) → Finset (Q × A) :=
    fun w t M ↦ match adwStrictStepChoice tie E bid w (ρ t) (adwLeftoverOf B bid M) with
      | none => M
      | some j => @Insert.insert (Q × A) (Finset (Q × A))
          (@Finset.instInsert _ (Classical.decEq _)) (ρ t, j) M
  have hfold : ∀ (m : ℕ) (hm : m ≤ Fintype.card Q) (w : A → ℝ),
      adwStrictMatchingAt tie E bid B ρ w m = Fin.foldl m
        (fun M (t : Fin m) ↦ stepFn w ⟨t.val, lt_of_lt_of_le t.isLt hm⟩ M) ∅ := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ s ih =>
      intro hs w; rw [Fin.foldl_succ_last]; simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih (Nat.le_of_succ_le hs) w,
        adwStrictMatchingAt_succ tie E bid B ρ w (Nat.lt_of_succ_le hs)]
  rw [show (fun w : A → ℝ ↦ adwStrictAlg tie w E bid B ρ) = fun w ↦
      Fin.foldl (Fintype.card Q) (fun M t ↦ stepFn w t M) ∅ from
    funext fun w ↦ hfold (Fintype.card Q) le_rfl w]
  refine IsDiscreteMeasurable.finFoldl (Fintype.card Q) stepFn ∅ fun t M ↦ ?_
  have hc : IsDiscreteMeasurable (fun w : A → ℝ ↦
      adwStrictStepChoice tie E bid w (ρ t) (adwLeftoverOf B bid M)) := by
    simpa [adwStrictStepChoice_def] using (IsDiscreteMeasurable.const ()).chooseBest tie
      (fun _ : Unit ↦ {j : A | (ρ t, j) ∈ E ∧ bid (ρ t) j ≤ adwLeftoverOf B bid M j})
      (fun _ w j ↦ (bid (ρ t) j : ℝ) * (1 - rankPrice w j))
      fun _ j ↦ measurable_const.mul (measurable_const.sub (measurable_rankPrice j))
  rw [show (fun w : A → ℝ ↦ stepFn w t M) = (fun o : Option A ↦ Option.elim o M fun j ↦
      @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) (ρ t, j) M) ∘
      (fun w ↦ adwStrictStepChoice tie E bid w (ρ t) (adwLeftoverOf B bid M)) from
    funext fun w ↦ by
      dsimp only [stepFn, Function.comp_apply]
      cases adwStrictStepChoice tie E bid w (ρ t) (adwLeftoverOf B bid M) <;> rfl]
  exact hc.comp _

/-- `adwStrictAlg tie` is a causal randomized online Adwords algorithm (`IsOnlineAdwordsAlg`) for
every tie-breaking rule `tie : A → ℕ`. -/
theorem isOnlineAdwordsAlg_adwStrictAlg {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) :
    IsOnlineAdwordsAlg (adwStrictAlg (Q := Q) (A := A) tie) := by
  rw [isOnlineAdwordsAlg_iff]
  refine ⟨fun w E bid B ρ _ ↦ (adwStrict_realMoney_eq_weight tie E bid B ρ w _).2.1,
    fun w E₁ E₂ bid₁ bid₂ B ρ₁ ρ₂ t₀ hagree t ht j ↦ ?_, fun E bid B ρ i j ↦ ?_⟩
  · have hM := adwStrictMatchingAt_prefix_eq tie B w hagree (Nat.succ_le_of_lt ht)
    have heq : (ρ₁ t, j) ∈ adwStrictMatchingAt tie E₁ bid₁ B ρ₁ w (t.val + 1) ↔
        (ρ₂ t, j) ∈ adwStrictMatchingAt tie E₂ bid₂ B ρ₂ w (t.val + 1) := by
      rw [hM, (hagree t ht).1]
    simpa [adwStrictAlg_def, adwStrictMatchingAt_mem_iff, Nat.lt_succ_self] using heq
  · let _ := Classical.decEq (Q × A)
    simpa [Function.comp_apply] using isDiscreteMeasurable_iff.mp
      ((isDiscreteMeasurable_adwStrictAlg tie E bid B ρ).comp
        (fun M : Finset (Q × A) ↦ decide ((i, j) ∈ M))) true

end StrictGreedyAlgorithm

section ExThreeBounds

private lemma adwExThree_strict_rev_formula {W : ℕ} (tie : Fin 2 → ℕ) (w : Fin 2 → ℝ) :
    let MW := adwStrictMatchingAt tie (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W)
      (finArrival (W + 1)) w W
    adwLeftoverOf (adwExThreeB W) (adwExThreeBid12 W) MW 0 +
      adwLeftoverOf (adwExThreeB W) (adwExThreeBid12 W) MW 1 = W ∧
    ∀ b : Fin 2, adwRealMoneyOf (adwExThreeB W) (adwExThreeBid12 W)
      (adwStrictMatchingAt tie (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W)
        (finArrival (W + 1)) w (W + 1)) =
      if adwLeftoverOf (adwExThreeB W) (adwExThreeBid12 W) MW b = W then 2 * W else W := by
  let E0 := adwExThreeE12 W 0; let E1 := adwExThreeE12 W 1
  let bid := adwExThreeBid12 W; let B := adwExThreeB W; let ρ := finArrival (W + 1)
  have hprefix : ∀ m ≤ W, adwStrictMatchingAt tie E0 bid B ρ w m =
      adwStrictMatchingAt tie E1 bid B ρ w m ∧
      (adwLeftoverOf B bid (adwStrictMatchingAt tie E0 bid B ρ w m) 0 +
        adwLeftoverOf B bid (adwStrictMatchingAt tie E0 bid B ρ w m) 1 = 2 * W - m ∧
        ∀ e ∈ adwStrictMatchingAt tie E0 bid B ρ w m, e.1.val < m) := by
    intro m hm; induction m with
    | zero => simp [adwStrictMatchingAt, adwLeftoverOf_def, B, adwExThreeB]; omega
    | succ s ih =>
      obtain ⟨hMeq, hsum, hpref⟩ := ih (Nat.le_of_succ_le hm)
      let M1s := adwStrictMatchingAt tie E0 bid B ρ w s
      have hlt : s < Fintype.card (Fin (W + 1)) := by simp; omega
      let ts : Fin (Fintype.card (Fin (W + 1))) := ⟨s, hlt⟩
      have hρts : (ρ ts).val = s := finArrival_apply ts
      have hbid : ∀ l : Fin 2, bid (ρ ts) l = 1 := fun l ↦ by
        simp [bid, adwExThreeBid12, hρts, show s < W by omega]
      have hchEq : adwStrictStepChoice tie E0 bid w (ρ ts) (adwLeftoverOf B bid M1s) =
          adwStrictStepChoice tie E1 bid w (ρ ts) (adwLeftoverOf B bid M1s) :=
        chooseBest_congr tie
          (fun l ↦ by simp [E0, E1, adwExThreeE12, hρts, show s < W by omega]) fun _ _ ↦ rfl
      rcases hopt : adwStrictStepChoice tie E0 bid w (ρ ts) (adwLeftoverOf B bid M1s) with _ | j
      · exfalso; rw [adwStrictStepChoice, chooseBest_eq_none_iff] at hopt
        have h0 := hopt 0; have h1 := hopt 1
        simp only [Set.mem_ofPred_eq, E0, adwExThreeE12, hρts, show s < W by omega, true_or,
          true_and, hbid 0, hbid 1, not_le, Nat.lt_one_iff] at h0 h1
        dsimp only [M1s] at h0 h1 hsum
        simp only [adwLeftoverOf_def, B, adwExThreeB] at h0 h1 hsum; omega
      · have hjPos : 0 < adwLeftoverOf B bid M1s j := by
          have := (mem_of_chooseBest_eq_some hopt).2; rw [hbid j] at this; omega
        have hfresh : ρ ts ∉ matchedQueriesFor M1s j := fun hm ↦ by
          have := hpref _ (mem_matchedQueriesFor.mp hm); simp [ts, ρ] at this
        have hS1 : adwStrictMatchingAt tie E0 bid B ρ w (s + 1) =
            @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) (ρ ts, j) M1s := by
          rw [adwStrictMatchingAt_succ tie E0 bid B ρ w hlt, hopt]
        have hS2 : adwStrictMatchingAt tie E1 bid B ρ w (s + 1) =
            @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) (ρ ts, j) M1s := by
          rw [adwStrictMatchingAt_succ tie E1 bid B ρ w hlt, ← hMeq, ← hchEq, hopt]
        refine ⟨hS1.trans hS2.symm, ?_, fun e he ↦ ?_⟩
        · have hle : ∀ l : Fin 2, ∑ q ∈ matchedQueriesFor M1s l, bid q l ≤ W := fun l ↦
            (isFeasibleAdwordsMatching_iff.mp
              (adwStrict_realMoney_eq_weight tie E0 bid B ρ w s).2.1).2 l
          have h0 := hle 0; have h1 := hle 1
          rw [hS1]; simp only [adwLeftoverOf_def] at hsum hjPos ⊢
          rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
          · rw [sum_matchedQueriesFor_insert_self_ex3 bid _ hfresh,
              matchedQueriesFor_insert_ne_ex3 _ _ (by decide : (1 : Fin 2) ≠ 0), hbid 0]
            dsimp [M1s, B, adwExThreeB] at hsum hjPos h0 h1 ⊢; omega
          · rw [sum_matchedQueriesFor_insert_self_ex3 bid _ hfresh,
              matchedQueriesFor_insert_ne_ex3 _ _ (by decide : (0 : Fin 2) ≠ 1), hbid 1]
            dsimp [M1s, B, adwExThreeB] at hsum hjPos h0 h1 ⊢; omega
        · rw [hS1, mem_insert_classical_ex3] at he
          rcases he with rfl | heM; exacts [by simp [ts, ρ], Nat.lt_succ_of_lt (hpref e heM)]
  obtain ⟨hMeq, hsum, hpref⟩ := hprefix W le_rfl; let MW := adwStrictMatchingAt tie E0 bid B ρ w W
  have hsumW : adwLeftoverOf B bid MW 0 + adwLeftoverOf B bid MW 1 = W := by
    dsimp [MW] at hsum ⊢; omega
  refine ⟨hsumW, fun b ↦ ?_⟩
  change adwRealMoneyOf B bid
      (adwStrictMatchingAt tie (adwExThreeE12 W b) bid B ρ w (W + 1)) =
    if adwLeftoverOf B bid MW b = W then 2 * W else W
  have hltW : W < Fintype.card (Fin (W + 1)) := by simp
  have hS : ∀ j, ∑ i ∈ matchedQueriesFor MW j, bid i j = W - adwLeftoverOf B bid MW j :=
    fun j ↦ by
      have hle := (isFeasibleAdwordsMatching_iff.mp
        (adwStrict_realMoney_eq_weight tie E0 bid B ρ w W).2.1).2 j
      dsimp only [MW]; rw [adwLeftoverOf_def]; dsimp [B, adwExThreeB] at hle ⊢; omega
  have hMW : adwStrictMatchingAt tie (adwExThreeE12 W b) bid B ρ w W = MW := by
    fin_cases b; exacts [rfl, hMeq.symm]
  let qW := ρ ⟨W, hltW⟩; have hqW : qW = ⟨W, Nat.lt_succ_self W⟩ := Fin.ext (finArrival_apply _)
  have hle0 : adwLeftoverOf B bid MW 0 ≤ W := by rw [adwLeftoverOf_def]; exact Nat.sub_le _ _
  have hle1 : adwLeftoverOf B bid MW 1 ≤ W := by rw [adwLeftoverOf_def]; exact Nat.sub_le _ _
  rw [adwStrictMatchingAt_succ tie (adwExThreeE12 W b) bid B ρ w hltW, hMW]
  by_cases hLW : adwLeftoverOf B bid MW b = W
  · simp only [hLW, ↓reduceIte]
    have hch : adwStrictStepChoice tie (adwExThreeE12 W b) bid w qW (adwLeftoverOf B bid MW) =
        some b := chooseBest_eq_some_of_forall_lt _
      ⟨by simp [adwExThreeE12], by simp [bid, adwExThreeBid12, hqW, hLW]⟩
      fun l hl h ↦ absurd (by simpa [adwExThreeE12, hqW] using hl.1) h
    have hfresh : qW ∉ matchedQueriesFor MW b := fun hm ↦ by
      have := hpref _ (mem_matchedQueriesFor.mp hm); simp [hqW] at this
    rw [hch]; simp only [adwRealMoneyOf_def, Fin.sum_univ_two]
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
    · rw [sum_matchedQueriesFor_insert_self_ex3 bid _ hfresh,
        matchedQueriesFor_insert_ne_ex3 _ _ (by decide : (1 : Fin 2) ≠ 0), hS 0, hS 1,
        show bid qW 0 = W by simp [bid, adwExThreeBid12, hqW]]
      dsimp [B, adwExThreeB, MW] at hsumW hLW hle0 hle1 ⊢; omega
    · rw [sum_matchedQueriesFor_insert_self_ex3 bid _ hfresh,
        matchedQueriesFor_insert_ne_ex3 _ _ (by decide : (0 : Fin 2) ≠ 1), hS 0, hS 1,
        show bid qW 1 = W by simp [bid, adwExThreeBid12, hqW]]
      dsimp [B, adwExThreeB, MW] at hsumW hLW hle0 hle1 ⊢; omega
  · simp only [hLW, ↓reduceIte]
    have hch : adwStrictStepChoice tie (adwExThreeE12 W b) bid w qW (adwLeftoverOf B bid MW) =
        none := by
      rw [adwStrictStepChoice, chooseBest_eq_none_iff]; intro l hl
      obtain rfl : l = b := by simpa [adwExThreeE12, hqW] using hl.1
      exact hLW (le_antisymm (by rw [adwLeftoverOf_def]; exact Nat.sub_le _ _)
        (by simpa [bid, adwExThreeBid12, hqW] using hl.2))
    rw [hch, adwRealMoneyOf_def, Fin.sum_univ_two, hS 0, hS 1]
    dsimp [B, adwExThreeB] at hsumW hle0 hle1 ⊢; omega

/-- **Deterministic strict-budget greedy bound on `\label{ex.three}`**. -/
theorem adwExThree_min_strict_rev_le {W : ℕ} (tie : Fin 2 → ℕ) (w : Fin 2 → ℝ) :
    let M1 := adwStrictMatchingAt tie (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W)
      (finArrival (W + 1)) w (W + 1)
    let M2 := adwStrictMatchingAt tie (adwExThreeE12 W 1) (adwExThreeBid12 W) (adwExThreeB W)
      (finArrival (W + 1)) w (W + 1)
    min (adwRealMoneyOf (adwExThreeB W) (adwExThreeBid12 W) M1)
      (adwRealMoneyOf (adwExThreeB W) (adwExThreeBid12 W) M2) ≤ W ∧
    adwRealMoneyOf (adwExThreeB W) (adwExThreeBid12 W) M1 +
      adwRealMoneyOf (adwExThreeB W) (adwExThreeBid12 W) M2 ≤ 3 * W := by
  obtain ⟨_, hR⟩ := adwExThree_strict_rev_formula tie w; dsimp only; rw [hR 0, hR 1]
  split_ifs <;> omega

private lemma adwExThree_leftover_win {W : ℕ} (tie : Fin 2 → ℕ) {w : Fin 2 → ℝ} (c : Fin 2)
    (hlt : w c < w (1 - c)) :
    adwLeftoverOf (adwExThreeB W) (adwExThreeBid12 W)
      (adwStrictMatchingAt tie (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W)
        (finArrival (W + 1)) w W) (1 - c) = W := by
  suffices hs : ∀ m ≤ W,
      adwLeftoverOf (adwExThreeB W) (adwExThreeBid12 W)
        (adwStrictMatchingAt tie (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W)
          (finArrival (W + 1)) w m) c = W - m ∧
      adwLeftoverOf (adwExThreeB W) (adwExThreeBid12 W)
        (adwStrictMatchingAt tie (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W)
          (finArrival (W + 1)) w m) (1 - c) = W from (hs W le_rfl).2
  intro m hm; induction m with
  | zero => simp [adwStrictMatchingAt, adwLeftoverOf_def, adwExThreeB]
  | succ s ih =>
    obtain ⟨ihc, ihnc⟩ := ih (Nat.le_of_succ_le hm)
    have hs : s < Fintype.card (Fin (W + 1)) := by simp; omega
    have hsW : s < W := by omega
    let M := adwStrictMatchingAt tie (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W)
      (finArrival (W + 1)) w s
    have hbid1 : ∀ l : Fin 2, adwExThreeBid12 W (finArrival (W + 1) ⟨s, hs⟩) l = 1 :=
      fun _ ↦ by simp [adwExThreeBid12, hsW]
    have hch : adwStrictStepChoice tie (adwExThreeE12 W 0) (adwExThreeBid12 W) w
        (finArrival (W + 1) ⟨s, hs⟩)
        (adwLeftoverOf (adwExThreeB W) (adwExThreeBid12 W) M) = some c :=
      chooseBest_eq_some_of_forall_lt tie
        ⟨by simp [adwExThreeE12, hsW], by rw [hbid1 c]; dsimp only [M]; rw [ihc]; omega⟩
        fun l _ hne ↦ by
          obtain rfl : l = 1 - c := by fin_cases c <;> fin_cases l <;> simp_all
          have hp : rankPrice w c < rankPrice w (1 - c) := (rankPrice_lt_iff w _ _).mpr hlt
          rw [hbid1 c, hbid1 (1 - c)]; push_cast; linarith
    have hfr : finArrival (W + 1) ⟨s, hs⟩ ∉ matchedQueriesFor M c := fun hm' ↦ by
      have := (adwStrict_realMoney_eq_weight tie (adwExThreeE12 W 0) (adwExThreeBid12 W)
        (adwExThreeB W) (finArrival (W + 1)) w s).2.2 _ (mem_matchedQueriesFor.mp hm')
      simp at this
    rw [adwStrictMatchingAt_succ tie (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W)
      (finArrival (W + 1)) w hs, hch]
    refine ⟨?_, ?_⟩
    · rw [adwLeftoverOf_def, sum_matchedQueriesFor_insert_self_ex3 _ M hfr, hbid1 c]
      rw [adwLeftoverOf_def] at ihc
      have hle := (isFeasibleAdwordsMatching_iff.mp (adwStrict_realMoney_eq_weight tie
        (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W)
        (finArrival (W + 1)) w s).2.1).2 c
      dsimp only [adwExThreeB, M] at ihc hle ⊢; omega
    · rw [adwLeftoverOf_def, matchedQueriesFor_insert_ne_ex3 M _ (by fin_cases c <;> decide),
        ← adwLeftoverOf_def, ihnc]

private lemma adwExThree_weight3_eq {W : ℕ} (tie : Fin 2 → ℕ) (w : Fin 2 → ℝ) :
    adwordsWeight (adwExThreeBid3 (W := W))
      (adwStrictMatchingAt tie (adwExThreeE3 W) (adwExThreeBid3 (W := W)) (adwExThreeB W)
        (finArrival (2 * W)) w (2 * W)) = 2 * W := by
  let E3 := adwExThreeE3 W; let bid3 := adwExThreeBid3 (W := W)
  let B := adwExThreeB W; let ρ3 := finArrival (2 * W)
  suffices hstep3 : ∀ m ≤ 2 * W, adwordsWeight bid3 (adwStrictMatchingAt tie E3 bid3 B ρ3 w m) = m
    from hstep3 (2 * W) le_rfl
  intro m hm; induction m with
  | zero => simp [adwStrictMatchingAt]
  | succ s ih =>
    have ihs := ih (Nat.le_of_succ_le hm)
    have hs : s < Fintype.card (Fin (2 * W)) := by simp; omega
    let M := adwStrictMatchingAt tie E3 bid3 B ρ3 w s
    have hle0 := (isFeasibleAdwordsMatching_iff.mp
      (adwStrict_realMoney_eq_weight tie E3 bid3 B ρ3 w s).2.1).2 0
    have hle1 := (isFeasibleAdwordsMatching_iff.mp
      (adwStrict_realMoney_eq_weight tie E3 bid3 B ρ3 w s).2.1).2 1
    have htot : (∑ q ∈ matchedQueriesFor M 0, bid3 q 0) +
        ∑ q ∈ matchedQueriesFor M 1, bid3 q 1 = s := by
      have := sum_queryMatching_eq_sum_fiber M bid3
      rw [← adwordsWeight_def, ihs, Fin.sum_univ_two] at this; exact this.symm
    rcases hopt : adwStrictStepChoice tie E3 bid3 w (ρ3 ⟨s, hs⟩) (adwLeftoverOf B bid3 M) with _ | j
    · exfalso; rw [adwStrictStepChoice, chooseBest_eq_none_iff] at hopt
      have h0 := hopt 0; have h1 := hopt 1
      simp only [Set.mem_ofPred_eq, E3, adwExThreeE3, Set.mem_univ, true_and, bid3,
        adwExThreeBid3, not_le, Nat.lt_one_iff, adwLeftoverOf_def, B, adwExThreeB] at h0 h1
      dsimp only [M] at h0 h1 htot
      simp only [B, adwExThreeB, bid3, adwExThreeBid3] at h0 h1 hle0 hle1 htot; omega
    · have hfr : (ρ3 ⟨s, hs⟩, j) ∉ M := fun hm' ↦ by
        have := (adwStrict_realMoney_eq_weight tie E3 bid3 B ρ3 w s).2.2 _ hm'; simp at this
      let _ := Classical.decEq (Fin (2 * W) × Fin 2)
      rw [adwStrictMatchingAt_succ tie E3 bid3 B ρ3 w hs, hopt, adwordsWeight_def,
        Finset.sum_insert hfr, ← adwordsWeight_def, ihs]
      simp [bid3, adwExThreeBid3, Nat.add_comm]

/-- **Exact expected revenue of rank-price strict-budget greedy on `\label{ex.three}`
(`Adwords.tex`, line 35)**: achieves `(3/2) * W` on $I_1, I_2$ and `2 * W` on $I_3$ (`> W`). -/
theorem adwExThree_expected_strict_eq_three_halves {W : ℕ} (hW : 1 ≤ W) (tie : Fin 2 → ℕ) :
    (∀ b : Fin 2,
      (∫ w, (adwordsWeight (adwExThreeBid12 W) (adwStrictMatchingAt tie (adwExThreeE12 W b)
          (adwExThreeBid12 W) (adwExThreeB W) (finArrival (W + 1)) w (W + 1)) : ℝ)
        ∂rankMeasure (Fin 2)) = (3 / 2 : ℝ) * (W : ℝ) ∧
      (W : ℝ) < (∫ w, (adwordsWeight (adwExThreeBid12 W) (adwStrictMatchingAt tie
          (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W) (finArrival (W + 1)) w
          (W + 1)) : ℝ) ∂rankMeasure (Fin 2))) ∧
    (∫ w, (adwordsWeight (adwExThreeBid3 (W := W)) (adwStrictMatchingAt tie (adwExThreeE3 W)
        (adwExThreeBid3 (W := W)) (adwExThreeB W) (finArrival (2 * W)) w (2 * W)) : ℝ)
      ∂rankMeasure (Fin 2)) = 2 * (W : ℝ) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hI12 : ∀ b : Fin 2, (∫ w, (adwordsWeight (adwExThreeBid12 W) (adwStrictMatchingAt tie
      (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W) (finArrival (W + 1)) w
      (W + 1)) : ℝ) ∂rankMeasure (Fin 2)) = (3 / 2 : ℝ) * (W : ℝ) := fun b ↦ by
    let g : (Fin 2 → ℝ) → ℝ := fun w ↦ if w b < w (1 - b) then (W : ℝ) else 2 * (W : ℝ)
    have hae : (fun w ↦ (adwordsWeight (adwExThreeBid12 W) (adwStrictMatchingAt tie
        (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W) (finArrival (W + 1)) w
        (W + 1)) : ℝ)) =ᵐ[rankMeasure (Fin 2)] g := by
      filter_upwards [ae_rankMeasure_injective] with w hinj
      rw [← (adwStrict_realMoney_eq_weight tie (adwExThreeE12 W b) (adwExThreeBid12 W)
        (adwExThreeB W) (finArrival (W + 1)) w (W + 1)).1,
        (adwExThree_strict_rev_formula (W := W) tie w).2 b]
      have hsum := (adwExThree_strict_rev_formula (W := W) tie w).1
      dsimp only [g]; have hne_b : b ≠ 1 - b := by fin_cases b <;> decide
      rcases lt_or_gt_of_ne (fun h ↦ hne_b (hinj h)) with hlt | hgt
      · have h1 := adwExThree_leftover_win (W := W) tie b hlt
        have h0 : adwLeftoverOf (adwExThreeB W) (adwExThreeBid12 W) (adwStrictMatchingAt tie
            (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W) (finArrival (W + 1)) w W) b ≠
            W := by
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl <;>
            simp only [show (1 - (0 : Fin 2)) = 1 from rfl,
              show (1 - (1 : Fin 2)) = 0 from rfl] at h1 <;> omega
        simp [hlt, h0]
      · have h1 : w (1 - b) < w (1 - (1 - b)) := by
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl <;> simpa using hgt
        have h2 := adwExThree_leftover_win (W := W) tie (1 - b) h1
        have h2' : adwLeftoverOf (adwExThreeB W) (adwExThreeBid12 W) (adwStrictMatchingAt tie
            (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W) (finArrival (W + 1)) w W) b =
            W := by
          rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl <;> exact h2
        simp [not_lt.mpr hgt.le, h2']
    have hg_int : Integrable g (rankMeasure (Fin 2)) :=
      integrable_rankMeasure_of_bound (Measurable.ite
        (measurableSet_lt (measurable_pi_apply b) (measurable_pi_apply (1 - b)))
        measurable_const measurable_const) (2 * W) fun w ↦ by
          simp only [Real.norm_eq_abs, g]
          split_ifs
          · rw [abs_of_nonneg (by positivity)]; linarith
          · rw [abs_of_nonneg (by positivity)]
    rw [integral_congr_ae hae]
    let eSwap : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ↦ ℝ) (Equiv.swap 0 1)
    have hmp : MeasurePreserving eSwap (rankMeasure (Fin 2)) (rankMeasure (Fin 2)) := by
      rw [rankMeasure_def]; exact measurePreserving_piCongrLeft
        (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) (Equiv.swap 0 1)
    have hsum_ae : ∀ᵐ w ∂rankMeasure (Fin 2), g w + g (eSwap w) = 3 * (W : ℝ) := by
      filter_upwards [ae_rankMeasure_injective] with w hinj
      have he0 : eSwap w 0 = w 1 := by
        simp [eSwap, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      have he1 : eSwap w 1 = w 0 := by
        simp [eSwap, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
      have hne01 : w 0 ≠ w 1 := fun h ↦ absurd (hinj h) (by decide)
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl <;>
        simp only [g, show (1 - (0 : Fin 2)) = 1 from rfl,
          show (1 - (1 : Fin 2)) = 0 from rfl, he0, he1] <;>
        rcases lt_or_gt_of_ne hne01 with h | h <;> simp [h, not_lt.mpr h.le] <;> ring
    have hadd :=
      integral_add hg_int ((hmp.integrable_comp_emb eSwap.measurableEmbedding).mpr hg_int)
    dsimp only [Function.comp_apply] at hadd
    have h1 := hadd.symm.trans (integral_congr_ae hsum_ae)
    rw [hmp.integral_comp' g, integral_const] at h1
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h1; linarith
  refine ⟨fun b ↦ ⟨hI12 b, by rw [hI12 b]; linarith⟩, ?_⟩
  simp [adwExThree_weight3_eq, Measure.real]

/-- **Sharp universal online upper bound on `\label{ex.three}` (`Adwords.tex`, line 35)**: for
every `1 ≤ W` and every `IsOnlineAdwordsAlg`, `min(E[rev(I_1)], E[rev(I_2)]) ≤ (3/2) * W`. -/
theorem adwExThree_min_expected_online_le_three_halves {W : ℕ} (hW : 1 ≤ W)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (alg : Ω → Set (Fin (W + 1) × Fin 2) → (Fin (W + 1) → Fin 2 → ℕ) → (Fin 2 → ℕ) →
      (Fin (Fintype.card (Fin (W + 1))) ≃ Fin (W + 1)) → Finset (Fin (W + 1) × Fin 2))
    (halg : IsOnlineAdwordsAlg alg) :
    min (∫ ω, (adwordsWeight (adwExThreeBid12 W)
          (alg ω (adwExThreeE12 W 0) (adwExThreeBid12 W) (adwExThreeB W)
            (finArrival (W + 1))) : ℝ) ∂μ)
      (∫ ω, (adwordsWeight (adwExThreeBid12 W)
          (alg ω (adwExThreeE12 W 1) (adwExThreeBid12 W) (adwExThreeB W)
            (finArrival (W + 1))) : ℝ) ∂μ) ≤ (3 / 2 : ℝ) * (W : ℝ) := by
  let bid := adwExThreeBid12 W; let B := adwExThreeB W; let ρ := finArrival (W + 1)
  obtain ⟨hfeas, hcausal, hmeas⟩ := isOnlineAdwordsAlg_iff.mp halg
  have hint : ∀ b : Fin 2, Integrable (fun ω ↦
      (adwordsWeight bid (alg ω (adwExThreeE12 W b) bid B ρ) : ℝ)) μ := fun b ↦ by
    have heq : (fun ω ↦ (adwordsWeight bid (alg ω (adwExThreeE12 W b) bid B ρ) : ℝ)) =
        fun ω ↦ ∑ q : Fin (W + 1), ∑ j : Fin 2,
          if (q, j) ∈ alg ω (adwExThreeE12 W b) bid B ρ then (bid q j : ℝ) else 0 := by
      ext ω; rw [adwordsWeight_def, sum_queryMatching_eq_sum_fiber _ bid, Finset.sum_comm]
      push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_filter, show (Finset.univ.filter fun q : Fin (W + 1) ↦
          (q, j) ∈ alg ω (adwExThreeE12 W b) bid B ρ) =
          matchedQueriesFor (alg ω (adwExThreeE12 W b) bid B ρ) j from
        by ext q; simp [mem_matchedQueriesFor]]
    rw [heq]; refine integrable_finsetSum _ fun q _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
    have hind : (fun ω ↦
          if (q, j) ∈ alg ω (adwExThreeE12 W b) bid B ρ then (bid q j : ℝ) else 0) =
        {ω | (q, j) ∈ alg ω (adwExThreeE12 W b) bid B ρ}.indicator
          (fun _ ↦ (bid q j : ℝ)) := by
      ext ω; by_cases h : (q, j) ∈ alg ω (adwExThreeE12 W b) bid B ρ <;> simp [h]
    rw [hind]; exact (integrable_const _).indicator (hmeas _ _ _ _ q j)
  have hpw : ∀ ω : Ω,
      adwordsWeight bid (alg ω (adwExThreeE12 W 0) bid B ρ) +
        adwordsWeight bid (alg ω (adwExThreeE12 W 1) bid B ρ) ≤ 3 * W := fun ω ↦ by
    let M : Fin 2 → Finset (Fin (W + 1) × Fin 2) := fun b ↦ alg ω (adwExThreeE12 W b) bid B ρ
    have hf : ∀ b, IsFeasibleAdwordsMatching (adwExThreeE12 W b) bid B (M b) := fun b ↦
      hfeas ω _ _ _ _ (adwExThree_isComplete12 hW b).1
    have hpref_eq : ∀ (q : Fin (W + 1)), q.val < W → ∀ j : Fin 2,
        (q, j) ∈ M 0 ↔ (q, j) ∈ M 1 := fun q hq j ↦ by
      have hqρ : ρ ⟨q.val, by simp [q.isLt]⟩ = q := Fin.ext (finArrival_apply _)
      rw [← hqρ]
      exact hcausal ω (adwExThreeE12 W 0) (adwExThreeE12 W 1) bid bid B ρ ρ W
        (fun t ht ↦ ⟨rfl, fun l ↦ ⟨by simp [adwExThreeE12, ρ, ht], fun _ ↦ rfl⟩⟩)
        ⟨q.val, by simp [q.isLt]⟩ hq j
    let S : Fin 2 → Finset (Fin (W + 1)) := fun j ↦
      Finset.univ.filter fun q : Fin (W + 1) ↦ q.val < W ∧ (q, j) ∈ M 0
    have hdisj : Disjoint (S 0) (S 1) := by
      rw [Finset.disjoint_left]; intro q h0 h1
      have hqm := (isQueryMatching_iff.mp (isFeasibleAdwordsMatching_iff.mp (hf 0)).1).2
      exact absurd (Prod.mk.inj (hqm (q, 0) (Finset.mem_filter.mp h0).2.2
        (q, 1) (Finset.mem_filter.mp h1).2.2 rfl)).2 (by decide)
    have hcard_le : (S 0).card + (S 1).card ≤ W := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_card fun q hq ↦ by
        rcases Finset.mem_union.mp hq with h | h <;>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, (Finset.mem_filter.mp h).2.1⟩).trans_eq
        (card_filter_lt_eq_ex3 (W + 1) W (by omega))
    have hsum_card : ∀ (T : Finset (Fin (W + 1))), (∀ q ∈ T, q.val < W) →
        ∀ j : Fin 2, ∑ q ∈ T, bid q j = T.card := fun T hT j ↦ by
      rw [Finset.sum_congr rfl fun q hq ↦ show bid q j = 1 by
        simp [bid, adwExThreeBid12, hT q hq]]; simp
    have hMb_bound : ∀ b : Fin 2, adwordsWeight bid (M b) ≤
        (S 0).card + (S 1).card + if (S b).card = 0 then W else 0 := fun b ↦ by
      have hfb := isFeasibleAdwordsMatching_iff.mp (hf b)
      have hqm := isQueryMatching_iff.mp hfb.1; let qW : Fin (W + 1) := ⟨W, Nat.lt_succ_self W⟩
      have hfib_other : matchedQueriesFor (M b) (1 - b) = S (1 - b) := by
        ext q; rw [mem_matchedQueriesFor, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
        refine ⟨fun hm ↦ ?_, fun ⟨hq, hm0⟩ ↦ ?_⟩
        · have hlt : q.val < W := by
            rcases hqm.1 (q, 1 - b) hm with h | h; · exact h
            · exfalso; fin_cases b <;> simp at h
          exact ⟨hlt, by fin_cases b <;> [exact hm; exact (hpref_eq q hlt 0).mpr hm]⟩
        · fin_cases b <;> [exact hm0; exact (hpref_eq q hq 0).mp hm0]
      have hfib_b_sub : S b ⊆ matchedQueriesFor (M b) b := fun q hq ↦ by
        obtain ⟨hlt, hm0⟩ := (Finset.mem_filter.mp hq).2; rw [mem_matchedQueriesFor]
        fin_cases b <;> [exact hm0; exact (hpref_eq q hlt 1).mp hm0]
      have hsum_Sb : ∑ q ∈ S b, bid q b = (S b).card :=
        hsum_card (S b) (fun _ hq ↦ (Finset.mem_filter.mp hq).2.1) b
      have hsum_other : ∑ q ∈ matchedQueriesFor (M b) (1 - b), bid q (1 - b) =
          (S (1 - b)).card := by
        rw [hfib_other]; exact hsum_card _ (fun _ hq ↦ (Finset.mem_filter.mp hq).2.1) (1 - b)
      have hsum_b : ∑ q ∈ matchedQueriesFor (M b) b, bid q b ≤
          (S b).card + if (S b).card = 0 then W else 0 := by
        by_cases h0 : (S b).card = 0
        · simpa [h0, B, adwExThreeB] using hfb.2 b
        · have hnotW : qW ∉ matchedQueriesFor (M b) b := fun hmW ↦ by
            have hne : qW ∉ S b := fun hqS ↦ by
              have := (Finset.mem_filter.mp hqS).2.1; simp [qW] at this
            let _ := Classical.decEq (Fin (W + 1))
            have hle_b := (Finset.sum_le_sum_of_subset
              (Finset.insert_subset hmW hfib_b_sub)).trans (hfb.2 b)
            rw [Finset.sum_insert hne, hsum_Sb] at hle_b
            simp only [bid, adwExThreeBid12, qW, lt_self_iff_false, ↓reduceIte, B,
              adwExThreeB] at hle_b; omega
          have heq_Sb : matchedQueriesFor (M b) b = S b := by
            ext q; refine ⟨fun hm ↦ ?_, fun hq ↦ hfib_b_sub hq⟩
            rcases lt_or_eq_of_le (Nat.le_of_lt_succ q.isLt) with hlt | heq
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt, ?_⟩
              rw [mem_matchedQueriesFor] at hm
              fin_cases b <;> [exact hm; exact (hpref_eq q hlt 1).mpr hm]
            · exact absurd ((Fin.ext heq : q = qW) ▸ hm) hnotW
          rw [heq_Sb, hsum_Sb]; simp [h0]
      rw [adwordsWeight_def, sum_queryMatching_eq_sum_fiber (M b) bid, Fin.sum_univ_two]
      fin_cases b <;> dsimp at hsum_b hsum_other ⊢ <;> omega
    have hb0 := hMb_bound 0; have hb1 := hMb_bound 1; dsimp only [M] at hb0 hb1
    by_cases z0 : (S 0).card = 0 <;> by_cases z1 : (S 1).card = 0 <;>
      simp only [z0, z1, ↓reduceIte] at hb0 hb1 <;> omega
  have hint_sum : (∫ ω, (adwordsWeight bid (alg ω (adwExThreeE12 W 0) bid B ρ) : ℝ) ∂μ) +
      (∫ ω, (adwordsWeight bid (alg ω (adwExThreeE12 W 1) bid B ρ) : ℝ) ∂μ) ≤ 3 * (W : ℝ) := by
    rw [← integral_add (hint 0) (hint 1)]
    refine (integral_mono (f := fun ω ↦
        (adwordsWeight bid (alg ω (adwExThreeE12 W 0) bid B ρ) : ℝ) +
          (adwordsWeight bid (alg ω (adwExThreeE12 W 1) bid B ρ) : ℝ))
      ((hint 0).add (hint 1)) (integrable_const (3 * (W : ℝ))) fun ω ↦ ?_).trans
      (by simp [Measure.real])
    dsimp only; norm_cast; exact hpw ω
  rcases le_total
      (∫ ω, (adwordsWeight bid (alg ω (adwExThreeE12 W 0) bid B ρ) : ℝ) ∂μ)
      (∫ ω, (adwordsWeight bid (alg ω (adwExThreeE12 W 1) bid B ρ) : ℝ) ∂μ) with hle | hle
  · rw [min_eq_left hle]; linarith
  · rw [min_eq_right hle]; linarith

/-- **Disproof of `Adwords.tex` line 35 for randomized strict-budget greedy
algorithms**: for every `W ≥ 1` and tie-breaker `tie`, `adwStrictAlg tie` is a causal online
Adwords algorithm (`IsOnlineAdwordsAlg`) whose runs are strict-budget greedy on `I_1, I_2, I_3`,
yet on these complete instances (each of offline optimum `2 * W`), its expected revenue is
`(3/2) * W > W` on `I_1` (`b = 0`), `(3/2) * W > W` on `I_2` (`b = 1`), and `2 * W > W` on `I_3`.
-/
theorem adwExThree_disproof_randomized_greedy_gt_W {W : ℕ} (hW : 1 ≤ W) (tie : Fin 2 → ℕ) :
    (IsOnlineAdwordsAlg (adwStrictAlg (Q := Fin (W + 1)) (A := Fin 2) tie) ∧
      IsOnlineAdwordsAlg (adwStrictAlg (Q := Fin (2 * W)) (A := Fin 2) tie)) ∧
    ((∀ (b : Fin 2) (w : Fin 2 → ℝ),
        IsGreedyStrictAdwordsRun (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W)
          (finArrival (W + 1))
          (adwStrictMatchingAt tie (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W)
            (finArrival (W + 1)) w)) ∧
      (∀ w : Fin 2 → ℝ,
        IsGreedyStrictAdwordsRun (adwExThreeE3 W) (adwExThreeBid3 (W := W)) (adwExThreeB W)
          (finArrival (2 * W))
          (adwStrictMatchingAt tie (adwExThreeE3 W) (adwExThreeBid3 (W := W))
            (adwExThreeB W) (finArrival (2 * W)) w))) ∧
    ((∀ b : Fin 2,
        IsGeneralAdwordsInstance (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W) ∧
          IsCompleteAdwordsMatching (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W)
            (adwExThreeP12 W b) ∧
          adwordsWeight (adwExThreeBid12 W) (adwExThreeP12 W b) = 2 * W) ∧
      (IsGeneralAdwordsInstance (adwExThreeE3 W) (adwExThreeBid3 (W := W)) (adwExThreeB W) ∧
        IsCompleteAdwordsMatching (adwExThreeE3 W) (adwExThreeBid3 (W := W))
          (adwExThreeB W) (adwExThreeP3 W) ∧
        adwordsWeight (adwExThreeBid3 (W := W)) (adwExThreeP3 W) = 2 * W)) ∧
    ((∀ b : Fin 2,
        (∫ w, (adwordsWeight (adwExThreeBid12 W)
            (adwStrictAlg tie w (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W)
              (finArrival (W + 1))) : ℝ) ∂rankMeasure (Fin 2)) = (3 / 2 : ℝ) * (W : ℝ) ∧
          (W : ℝ) < (∫ w, (adwordsWeight (adwExThreeBid12 W)
            (adwStrictAlg tie w (adwExThreeE12 W b) (adwExThreeBid12 W) (adwExThreeB W)
              (finArrival (W + 1))) : ℝ) ∂rankMeasure (Fin 2))) ∧
      ((∫ w, (adwordsWeight (adwExThreeBid3 (W := W))
          (adwStrictAlg tie w (adwExThreeE3 W) (adwExThreeBid3 (W := W)) (adwExThreeB W)
            (finArrival (2 * W))) : ℝ) ∂rankMeasure (Fin 2)) = 2 * (W : ℝ) ∧
        (W : ℝ) < (∫ w, (adwordsWeight (adwExThreeBid3 (W := W))
          (adwStrictAlg tie w (adwExThreeE3 W) (adwExThreeBid3 (W := W)) (adwExThreeB W)
            (finArrival (2 * W))) : ℝ) ∂rankMeasure (Fin 2)))) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  obtain ⟨hE12, hE3⟩ := adwExThree_expected_strict_eq_three_halves hW tie
  refine ⟨⟨isOnlineAdwordsAlg_adwStrictAlg tie, isOnlineAdwordsAlg_adwStrictAlg tie⟩,
    ⟨fun b w ↦ isGreedyStrictAdwordsRun_adwStrictMatchingAt tie _ _ _ _ w,
      fun w ↦ isGreedyStrictAdwordsRun_adwStrictMatchingAt tie _ _ _ _ w⟩,
    ⟨fun b ↦ adwExThree_isComplete12 hW b, adwExThree_isComplete3 hW⟩,
    ⟨fun b ↦ by simpa [adwStrictAlg_def] using hE12 b, ?_⟩⟩
  have hE3' : (∫ w, (adwordsWeight (adwExThreeBid3 (W := W))
      (adwStrictAlg tie w (adwExThreeE3 W) (adwExThreeBid3 (W := W)) (adwExThreeB W)
        (finArrival (2 * W))) : ℝ) ∂rankMeasure (Fin 2)) = 2 * (W : ℝ) := by
    simpa [adwStrictAlg_def] using hE3
  exact ⟨hE3', by rw [hE3']; linarith⟩

end ExThreeBounds

end Papers.arxiv_2107_10777
