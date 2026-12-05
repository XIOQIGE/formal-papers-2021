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
# Capped-Bid and Modified-Utility Obstructions (`GENERAL` Adwords, Remark `\label{rem.smaller-bid}`)

Formalization of both avenues of Remark `\label{rem.smaller-bid}` (`Adwords.tex`, lines 324–334)
explaining why dispensing with fake money by capping bids or utilities at leftover budgets breaks
the primal-dual analysis of Algorithm $\mathcal{A}_3$:

1. **Avenue 1 (capped-bid rule `adwCappedStepChoice` / `adwCappedMatchingAt` /
   `adwCappedUtility`)**: on the valid `GENERAL` Adwords instance `(adwRemAv1E, adwRemAv1Bid,
   adwRemAv1B)` with `w ∈ (0, 1]^3`, capping bids at `min (bid i j) (L j)` violates the truncated
   threshold inequality `u_i ≥ u_e` (`adwRemSmallerBidAvenue1_lt_truncThreshold`).
2. **Avenue 2 (capped effective bids on a complete instance `(adwRemAv2E, adwRemAv2Bid,
   adwRemAv2B, adwRemAv2P)`)**: on a genuine complete `GENERAL` Adwords instance with valid
   `B 0`-star `S = {1}` (`adwRemAv2_isGeneral_and_complete`), using
   `min (bid i j) (L j) * (1 - p_j)` as the effective bid prevents `(1, 0)` from being matched and
   breaks Claim `\ref{claim.alpha-gen}` (`adwRemSmallerBidAvenue2_not_matched_and_rev_lt`).
3. **Literal Step-2(b)(i)-only modification (`adwStep2b1Utility`)**: keeping the unmodified matching
   `adwMatching` while setting query utility to `min (bid i j) (L j) * (1 - p_j)` preserves
   `(1, 0) ∈ M` and Claim `\ref{claim.alpha-gen}` on `(adwRemAv2*, S = {1})`, yet still breaks
   `u_i ≥ u_e` (`adwRemSmallerBidStep2b1_breaks_threshold_preserves_claim`).

## Main declarations

- `adwCappedStepChoice`, `adwCappedStepChoice_def`, `adwCappedMatchingAt`,
  `adwCappedUtility`, `adwCappedUtility_def`.
- `adwRemAv1E`, `adwRemAv1Bid`, `adwRemAv1B`, `adwRemSmallerBidAvenue1_lt_truncThreshold`.
- `adwRemAv2E`, `adwRemAv2Bid`, `adwRemAv2B`, `adwRemAv2P`, `adwRemAv2_isGeneral_and_complete`,
  `adwRemSmallerBidAvenue2_not_matched_and_rev_lt`.
- `adwStep2b1Utility`, `adwStep2b1Utility_def`, `adwStep2b1Utility_eq_of_chooseBest_some`,
  `adwRemSmallerBidStep2b1_breaks_threshold_preserves_claim`.

## Source correspondence

- `\label{rem.smaller-bid}` (`Adwords.tex`, lines 324–334): all declarations in this module.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

section ObstructionHelpers

private lemma mem_insert_classical_obs {α : Type*} (a x : α) (s : Finset α) :
    x ∈ @Insert.insert α (Finset α) (@Finset.instInsert α (Classical.decEq α)) a s ↔
      x = a ∨ x ∈ s := by
  let _ := Classical.decEq α
  exact Finset.mem_insert

private lemma matchedQueriesFor_eq_of_mem_obs {Q A : Type*} (M : Finset (Q × A))
    (j : A) (S : Finset Q) (h : ∀ q, (q, j) ∈ M ↔ q ∈ S) : matchedQueriesFor M j = S := by
  ext q
  rw [mem_matchedQueriesFor, h]

private lemma exp_neg_one_lt_two_fifths_obs : (Real.exp 1)⁻¹ < (2 / 5 : ℝ) := by
  rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
  linarith [Real.exp_one_gt_d9]

private lemma one_add_log_mem_Ioc_obs {p : ℝ} (hp0 : (Real.exp 1)⁻¹ < p) (hp1 : p ≤ 1) :
    1 + Real.log p ∈ Set.Ioc (0 : ℝ) 1 := by
  have hpPos := (inv_pos.mpr (Real.exp_pos 1)).trans hp0
  have h0 : -1 < Real.log p := by
    rw [← Real.log_exp (-1), Real.exp_neg]
    exact Real.log_lt_log (inv_pos.mpr (Real.exp_pos 1)) hp0
  have h1 : Real.log p ≤ 0 := by
    rw [← Real.log_one]
    exact Real.log_le_log hpPos hp1
  exact ⟨by linarith, by linarith⟩

private lemma rankPrice_one_add_log_obs {A : Type*} (j : A) {w : A → ℝ} {p : ℝ} (hp : 0 < p)
    (hw : w j = 1 + Real.log p) : rankPrice w j = p := by
  simp [rankPrice_def, hw, Real.exp_log hp]

private lemma chooseBest_fin2_some_obs (tie : Fin 2 → ℕ) (S : Set (Fin 2)) (sc : Fin 2 → ℝ)
    (j : Fin 2) (hj : j ∈ S) (h0 : (0 : Fin 2) ∈ S → 0 ≠ j → sc 0 < sc j)
    (h1 : (1 : Fin 2) ∈ S → 1 ≠ j → sc 1 < sc j) : chooseBest tie S sc = some j :=
  chooseBest_eq_some_of_forall_lt tie hj fun a ha hne ↦ by
    fin_cases a
    exacts [h0 ha hne, h1 ha hne]

private lemma chooseBest_fin3_some_obs (tie : Fin 3 → ℕ) (S : Set (Fin 3)) (sc : Fin 3 → ℝ)
    (j : Fin 3) (hj : j ∈ S) (h0 : (0 : Fin 3) ∈ S → 0 ≠ j → sc 0 < sc j)
    (h1 : (1 : Fin 3) ∈ S → 1 ≠ j → sc 1 < sc j)
    (h2 : (2 : Fin 3) ∈ S → 2 ≠ j → sc 2 < sc j) : chooseBest tie S sc = some j :=
  chooseBest_eq_some_of_forall_lt tie hj fun a ha hne ↦ by
    fin_cases a
    exacts [h0 ha hne, h1 ha hne, h2 ha hne]

end ObstructionHelpers

section RemarkSmallerBid

/-- Avenue 1 step choice: replaces `bid i j` by `min (bid i j) (L j)`.
-/
def adwCappedStepChoice {Q A : Type*} [Fintype A] (tie : A → ℕ) (E : Set (Q × A))
    (bid : Q → A → ℕ) (w : A → ℝ) (i : Q) (L : A → ℕ) : Option A :=
  chooseBest tie {j : A | (i, j) ∈ E ∧ 0 < L j}
    (fun j ↦ (min (bid i j) (L j) : ℝ) * (1 - rankPrice w j))

/-- Definitional unfolding of `adwCappedStepChoice`. -/
theorem adwCappedStepChoice_def {Q A : Type*} [Fintype A] (tie : A → ℕ) (E : Set (Q × A))
    (bid : Q → A → ℕ) (w : A → ℝ) (i : Q) (L : A → ℕ) :
    adwCappedStepChoice tie E bid w i L =
      chooseBest tie {j : A | (i, j) ∈ E ∧ 0 < L j}
        (fun j ↦ (min (bid i j) (L j) : ℝ) * (1 - rankPrice w j)) := by rfl

/-- Matching after `t` steps under the capped-bid rule of Avenue 1. -/
def adwCappedMatchingAt {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A))
    (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ) :
    ℕ → Finset (Q × A)
  | 0 => ∅
  | t + 1 => let M := adwCappedMatchingAt tie E bid B ρ w t
      if h : t < Fintype.card Q then
        match adwCappedStepChoice tie E bid w (ρ ⟨t, h⟩) (adwLeftoverOf B bid M) with
        | none => M
        | some j => @Insert.insert (Q × A) (Finset (Q × A))
            (@Finset.instInsert _ (Classical.decEq _)) (ρ ⟨t, h⟩, j) M
      else M

/-- Query utility under the capped-bid rule of Avenue 1. -/
def adwCappedUtility {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A))
    (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ) (i : Q) : ℝ :=
  match adwCappedStepChoice tie E bid w i (adwLeftoverOf B bid
    (adwCappedMatchingAt tie E bid B ρ w (ρ.symm i).val)) with
  | none => 0
  | some j => (min (bid i j) (adwLeftoverOf B bid
      (adwCappedMatchingAt tie E bid B ρ w (ρ.symm i).val) j) : ℝ) * (1 - rankPrice w j)

/-- Definitional unfolding of `adwCappedUtility`. -/
theorem adwCappedUtility_def {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ)
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q)
    (w : A → ℝ) (i : Q) :
    adwCappedUtility tie E bid B ρ w i =
      match adwCappedStepChoice tie E bid w i (adwLeftoverOf B bid
        (adwCappedMatchingAt tie E bid B ρ w (ρ.symm i).val)) with
      | none => 0
      | some j => (min (bid i j) (adwLeftoverOf B bid
          (adwCappedMatchingAt tie E bid B ρ w (ρ.symm i).val) j) : ℝ) *
          (1 - rankPrice w j) := by rfl

private lemma adwCapped_fin3_u2 (E : Set (Fin 3 × Fin 3)) (bid : Fin 3 → Fin 3 → ℕ)
    (B : Fin 3 → ℕ) (w : Fin 3 → ℝ) (j0 j1 j2 : Fin 3)
    (hc0 : adwCappedStepChoice (canonicalTie (Fin 3)) E bid w 0 (adwLeftoverOf B bid ∅) = some j0)
    (hc1 : adwCappedStepChoice (canonicalTie (Fin 3)) E bid w 1
      (adwLeftoverOf B bid {(0, j0)}) = some j1)
    (hc2 : adwCappedStepChoice (canonicalTie (Fin 3)) E bid w 2
      (adwLeftoverOf B bid {(1, j1), (0, j0)}) = some j2) :
    adwCappedUtility (canonicalTie (Fin 3)) E bid B (finArrival 3) w 2 =
      (min (bid 2 j2) (adwLeftoverOf B bid {(1, j1), (0, j0)} j2) : ℝ) *
        (1 - rankPrice w j2) := by
  have h1 : adwCappedMatchingAt (canonicalTie (Fin 3)) E bid B (finArrival 3) w 1 =
      {(0, j0)} := by
    rw [adwCappedMatchingAt, dite_eq_left_of_eq_true (eq_true (by decide))]
    have hs : adwCappedStepChoice (canonicalTie (Fin 3)) E bid w ((finArrival 3) ⟨0, by decide⟩)
        (adwLeftoverOf B bid ∅) = some j0 := by simpa using hc0
    rw [show adwCappedMatchingAt (canonicalTie (Fin 3)) E bid B (finArrival 3) w 0 = ∅ from rfl,
      hs]
    ext x
    simp only [mem_insert_classical_obs, Finset.mem_singleton, Finset.notMem_empty,
      or_false, Prod.ext_iff, Fin.ext_iff, finArrival_apply]
    rfl
  have h2 : adwCappedMatchingAt (canonicalTie (Fin 3)) E bid B (finArrival 3) w 2 =
      {(1, j1), (0, j0)} := by
    rw [adwCappedMatchingAt, dite_eq_left_of_eq_true (eq_true (by decide)), h1]
    have hs : adwCappedStepChoice (canonicalTie (Fin 3)) E bid w ((finArrival 3) ⟨1, by decide⟩)
        (adwLeftoverOf B bid {(0, j0)}) = some j1 := by simpa using hc1
    rw [hs]
    ext x
    simp only [mem_insert_classical_obs, Finset.mem_insert, Finset.mem_singleton,
      Prod.ext_iff, Fin.ext_iff, finArrival_apply]
    rfl
  rw [adwCappedUtility_def,
    show ((finArrival 3).symm (2 : Fin 3)).val = 2 from finArrival_symm_apply 2, h2, hc2]

private lemma adwLeftoverOf_fin3 {B : Fin 3 → ℕ} {bid : Fin 3 → Fin 3 → ℕ}
    {M : Finset (Fin 3 × Fin 3)} (S0 S1 S2 : Finset (Fin 3)) {a b c : ℕ}
    (ha : B 0 - ∑ q ∈ S0, bid q 0 = a := by decide)
    (hb : B 1 - ∑ q ∈ S1, bid q 1 = b := by decide)
    (hc : B 2 - ∑ q ∈ S2, bid q 2 = c := by decide)
    (h0 : ∀ q, (q, (0 : Fin 3)) ∈ M ↔ q ∈ S0 := by intro q; fin_cases q <;> decide)
    (h1 : ∀ q, (q, (1 : Fin 3)) ∈ M ↔ q ∈ S1 := by intro q; fin_cases q <;> decide)
    (h2 : ∀ q, (q, (2 : Fin 3)) ∈ M ↔ q ∈ S2 := by intro q; fin_cases q <;> decide) :
    adwLeftoverOf B bid M = ![a, b, c] := by
  ext j
  rw [adwLeftoverOf_def]
  fin_cases j <;> dsimp <;>
    [rw [matchedQueriesFor_eq_of_mem_obs _ 0 S0 h0];
     rw [matchedQueriesFor_eq_of_mem_obs _ 1 S1 h1];
     rw [matchedQueriesFor_eq_of_mem_obs _ 2 S2 h2]] <;> assumption

private lemma adwLeftoverOf_fin2 {Q : Type*} {B : Fin 2 → ℕ} {bid : Q → Fin 2 → ℕ}
    {M : Finset (Q × Fin 2)} (S0 S1 : Finset Q) {a b : ℕ}
    (ha : B 0 - ∑ q ∈ S0, bid q 0 = a := by decide)
    (hb : B 1 - ∑ q ∈ S1, bid q 1 = b := by decide)
    (h0 : ∀ q, (q, (0 : Fin 2)) ∈ M ↔ q ∈ S0 := by intro q; fin_cases q <;> decide)
    (h1 : ∀ q, (q, (1 : Fin 2)) ∈ M ↔ q ∈ S1 := by intro q; fin_cases q <;> decide) :
    adwLeftoverOf B bid M = ![a, b] := by
  ext j
  rw [adwLeftoverOf_def]
  fin_cases j <;> dsimp <;>
    [rw [matchedQueriesFor_eq_of_mem_obs _ 0 S0 h0];
     rw [matchedQueriesFor_eq_of_mem_obs _ 1 S1 h1]] <;> assumption

/-- Bipartite graph on `Fin 3 × Fin 3` for Avenue 1 of Remark `\label{rem.smaller-bid}`. -/
def adwRemAv1E : Set (Fin 3 × Fin 3) := {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)}

/-- Bid profile for Avenue 1 of Remark `\label{rem.smaller-bid}`. -/
def adwRemAv1Bid (q j : Fin 3) : ℕ :=
  if q = 1 ∧ j = 1 then 3 else if q = 0 then 1 else 2

/-- Budget profile `![2, 3, 2]` for Avenue 1 of Remark `\label{rem.smaller-bid}`. -/
def adwRemAv1B : Fin 3 → ℕ := ![2, 3, 2]

/-- **Avenue 1**: on the valid `GENERAL` Adwords instance `adwRemAv1*`
with `w ∈ (0, 1]^3`, capping bids at `min(bid, L)` breaks `u_i ≥ u_e` at edge `(2, 0)`. -/
theorem adwRemSmallerBidAvenue1_lt_truncThreshold :
    let w : Fin 3 → ℝ :=
      ![1 + Real.log (9 / 20 : ℝ), 1 + Real.log (1 / 2 : ℝ), 1 + Real.log (2 / 5 : ℝ)]
    IsGeneralAdwordsInstance adwRemAv1E adwRemAv1Bid adwRemAv1B ∧
      (∀ j : Fin 3, w j ∈ Set.Ioc (0 : ℝ) 1) ∧
      (2, 0) ∈ adwRemAv1E ∧
      adwCappedUtility (canonicalTie (Fin 3)) adwRemAv1E adwRemAv1Bid adwRemAv1B
          (finArrival 3) w 2 <
        min (adwCappedUtility (canonicalTie (Fin 3)) adwRemAv1E adwRemAv1Bid
            (adwBudgetWithout adwRemAv1B 0) (finArrival 3) w 2)
          ((adwRemAv1Bid 2 0 : ℝ) * (1 - (Real.exp 1)⁻¹)) := by
  let E := adwRemAv1E
  let bid := adwRemAv1Bid
  let B := adwRemAv1B
  let B0 := adwBudgetWithout B 0
  let w : Fin 3 → ℝ := ![1 + Real.log (9 / 20), 1 + Real.log (1 / 2), 1 + Real.log (2 / 5)]
  have hinst : IsGeneralAdwordsInstance E bid B := by
    rw [isGeneralAdwordsInstance_iff]
    refine ⟨fun q j _ ↦ ?_, ⟨fun j ↦ ?_, fun q j h ↦ ?_⟩⟩
    · fin_cases q <;> fin_cases j <;> decide
    · fin_cases j <;> decide
    · fin_cases q <;> fin_cases j <;> simp_all [E, bid, B, adwRemAv1E, adwRemAv1Bid, adwRemAv1B]
  have hwIoc : ∀ j : Fin 3, w j ∈ Set.Ioc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j
    · exact one_add_log_mem_Ioc_obs
        (exp_neg_one_lt_two_fifths_obs.trans (by norm_num)) (by norm_num)
    · exact one_add_log_mem_Ioc_obs
        (exp_neg_one_lt_two_fifths_obs.trans (by norm_num)) (by norm_num)
    · exact one_add_log_mem_Ioc_obs exp_neg_one_lt_two_fifths_obs (by norm_num)
  have hp0 : rankPrice w 0 = 9 / 20 := rankPrice_one_add_log_obs 0 (by norm_num) (by simp [w])
  have hp1 : rankPrice w 1 = 1 / 2 := rankPrice_one_add_log_obs 1 (by norm_num) (by simp [w])
  have hp2 : rankPrice w 2 = 2 / 5 := rankPrice_one_add_log_obs 2 (by norm_num) (by simp [w])
  have hL1 : adwLeftoverOf B bid {(0, 0)} = ![1, 3, 2] := adwLeftoverOf_fin3 {0} ∅ ∅
  have hL2 : adwLeftoverOf B bid {(1, 1), (0, 0)} = ![1, 0, 2] := adwLeftoverOf_fin3 {0} {1} ∅
  have hU_R : adwCappedUtility (canonicalTie (Fin 3)) E bid B (finArrival 3) w 2 = 11 / 20 := by
    rw [adwCapped_fin3_u2 E bid B w 0 1 0
      (by rw [show adwLeftoverOf B bid ∅ = ![2, 3, 2] by
            ext j; fin_cases j <;> simp [adwLeftoverOf_def, B, adwRemAv1B]]
          exact chooseBest_fin3_some_obs _ _ _ 0 ⟨by simp [E, adwRemAv1E], by simp⟩
            (fun _ h ↦ absurd rfl h) (fun _ _ ↦ by simp [bid, adwRemAv1Bid, hp0, hp1]; norm_num)
            (fun h _ ↦ by simp [E, adwRemAv1E] at h))
      (by rw [hL1]; exact chooseBest_fin3_some_obs _ _ _ 1 ⟨by simp [E, adwRemAv1E], by simp⟩
            (fun h _ ↦ by simp [E, adwRemAv1E] at h) (fun _ h ↦ absurd rfl h)
            (fun _ _ ↦ by simp [bid, adwRemAv1Bid, hp1, hp2]; norm_num))
      (by rw [hL2]; exact chooseBest_fin3_some_obs _ _ _ 0 ⟨by simp [E, adwRemAv1E], by simp⟩
            (fun _ h ↦ absurd rfl h) (fun h _ ↦ absurd h.2 (by decide))
            (fun h _ ↦ by simp [E, adwRemAv1E] at h)), hL2]
    simp [bid, adwRemAv1Bid, hp0]
    norm_num
  have hL1' : adwLeftoverOf B0 bid {(0, 1)} = ![0, 2, 2] := adwLeftoverOf_fin3 ∅ {0} ∅
    (by simp [B0]) (by simp [B0, B, bid, adwRemAv1B, adwRemAv1Bid]) (by simp [B0, B, adwRemAv1B])
  have hL2' : adwLeftoverOf B0 bid {(1, 2), (0, 1)} = ![0, 2, 0] := adwLeftoverOf_fin3 ∅ {0} {1}
    (by simp [B0]) (by simp [B0, B, bid, adwRemAv1B, adwRemAv1Bid])
    (by simp [B0, B, bid, adwRemAv1B, adwRemAv1Bid])
  have hU_R0 : adwCappedUtility (canonicalTie (Fin 3)) E bid B0 (finArrival 3) w 2 = 1 := by
    rw [adwCapped_fin3_u2 E bid B0 w 1 2 1
      (by rw [show adwLeftoverOf B0 bid ∅ = ![0, 3, 2] by
            ext j; fin_cases j <;> simp [adwLeftoverOf_def, B0, B, adwRemAv1B]]
          exact chooseBest_fin3_some_obs _ _ _ 1 ⟨by simp [E, adwRemAv1E], by simp⟩
            (fun h _ ↦ absurd h.2 (by decide)) (fun _ h ↦ absurd rfl h)
            (fun h _ ↦ by simp [E, adwRemAv1E] at h))
      (by rw [hL1']; exact chooseBest_fin3_some_obs _ _ _ 2 ⟨by simp [E, adwRemAv1E], by simp⟩
            (fun h _ ↦ by simp [E, adwRemAv1E] at h)
            (fun _ _ ↦ by simp [bid, adwRemAv1Bid, hp1, hp2]; norm_num) (fun _ h ↦ absurd rfl h))
      (by rw [hL2']; exact chooseBest_fin3_some_obs _ _ _ 1 ⟨by simp [E, adwRemAv1E], by simp⟩
            (fun h _ ↦ absurd h.2 (by decide)) (fun _ h ↦ absurd rfl h)
            (fun h _ ↦ by simp [E, adwRemAv1E] at h)), hL2']
    simp [bid, adwRemAv1Bid, hp1]
    norm_num
  refine ⟨hinst, hwIoc, by simp [adwRemAv1E], ?_⟩
  change adwCappedUtility _ _ _ _ _ w 2 < _
  rw [hU_R, hU_R0]
  simp only [adwRemAv1Bid]
  norm_num
  have := exp_neg_one_lt_two_fifths_obs
  linarith

/-- Bipartite graph on `Fin 3 × Fin 2` for Avenue 2 of Remark `\label{rem.smaller-bid}`. -/
def adwRemAv2E : Set (Fin 3 × Fin 2) := {(0, 0), (1, 0), (1, 1), (2, 1)}

/-- Bid profile (`bid 0 _ = 1`, `bid 1 _ = 2`, `bid 2 _ = 2`) for Avenue 2 of
Remark `\label{rem.smaller-bid}`. -/
def adwRemAv2Bid (q : Fin 3) (_j : Fin 2) : ℕ := if q = 0 then 1 else 2

/-- Budget profile `![2, 2]` for Avenue 2 of Remark `\label{rem.smaller-bid}`. -/
def adwRemAv2B : Fin 2 → ℕ := ![2, 2]

/-- Complete offline Adwords matching `{(1, 0), (2, 1)}` for Avenue 2 of
Remark `\label{rem.smaller-bid}`. -/
def adwRemAv2P : Finset (Fin 3 × Fin 2) := {(1, 0), (2, 1)}

/-- `adwRemAv2*` is a valid `GENERAL` Adwords instance with complete offline matching `adwRemAv2P`
and valid `B 0`-star `{1}`. -/
theorem adwRemAv2_isGeneral_and_complete :
    IsGeneralAdwordsInstance adwRemAv2E adwRemAv2Bid adwRemAv2B ∧
      IsCompleteAdwordsMatching adwRemAv2E adwRemAv2Bid adwRemAv2B adwRemAv2P ∧
      IsBudgetStar adwRemAv2E adwRemAv2Bid adwRemAv2B 0 {1} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isGeneralAdwordsInstance_iff]
    refine ⟨fun q j _ ↦ ?_, ⟨fun j ↦ ?_, fun q j h ↦ ?_⟩⟩
    · fin_cases q <;> fin_cases j <;> decide
    · fin_cases j <;> decide
    · fin_cases q <;> fin_cases j <;> simp_all [adwRemAv2E, adwRemAv2Bid, adwRemAv2B]
  · rw [isCompleteAdwordsMatching_iff]
    refine ⟨isQueryMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hq ↦ ?_⟩, fun j ↦ ?_⟩
    · rcases (by simpa [adwRemAv2P] using he) with rfl | rfl <;> simp [adwRemAv2E]
    · simp only [adwRemAv2P, Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
        first | rfl | (exfalso; simp at hq)
    · fin_cases j <;> dsimp <;>
        [rw [matchedQueriesFor_eq_of_mem_obs _ 0 {1} (fun q ↦ by fin_cases q <;> decide)];
         rw [matchedQueriesFor_eq_of_mem_obs _ 1 {2} (fun q ↦ by fin_cases q <;> decide)]] <;>
        decide
  · rw [isBudgetStar_iff]
    refine ⟨fun q hq ↦ ?_, by decide⟩
    rw [Finset.mem_singleton] at hq
    subst hq
    simp [adwRemAv2E]

/-- Query utility under the literal Step-2(b)(i)-only modification of Remark
`\label{rem.smaller-bid}`: keeps the unmodified matching `adwMatching`, and when query `i` matches
`j` at arrival step `t = ρ.symm i`, sets utility to
`(min (bid i j) (adwLeftoverAt tie E bid B ρ w t.val j) : ℝ) * (1 - rankPrice w j)`. -/
def adwStep2b1Utility {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A))
    (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ) (i : Q) : ℝ :=
  ∑ j : A, @ite ℝ ((i, j) ∈ adwMatching tie E bid B ρ w) (Classical.propDecidable _)
    ((min (bid i j) (adwLeftoverAt tie E bid B ρ w (ρ.symm i).val j) : ℝ) *
      (1 - rankPrice w j)) 0

/-- Definitional unfolding of `adwStep2b1Utility`. -/
theorem adwStep2b1Utility_def {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ)
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q)
    (w : A → ℝ) (i : Q) :
    adwStep2b1Utility tie E bid B ρ w i =
      ∑ j : A, @ite ℝ ((i, j) ∈ adwMatching tie E bid B ρ w) (Classical.propDecidable _)
        ((min (bid i j) (adwLeftoverAt tie E bid B ρ w (ρ.symm i).val j) : ℝ) *
          (1 - rankPrice w j)) 0 := by rfl

/-- When query `ρ t` matches `j` at step `t` in the unmodified run `adwMatching`,
`adwStep2b1Utility` equals `(min (bid (ρ t) j) (adwLeftoverAt tie E bid B ρ w t.val j) : ℝ) *
(1 - rankPrice w j)`. -/
theorem adwStep2b1Utility_eq_of_chooseBest_some {Q A : Type*} [Fintype Q] [Fintype A]
    (tie : A → ℕ) (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ)
    (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ) (t : Fin (Fintype.card Q)) {j : A}
    (hsome : adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) = some j) :
    adwStep2b1Utility tie E bid B ρ w (ρ t) =
      (min (bid (ρ t) j) (adwLeftoverAt tie E bid B ρ w t.val j) : ℝ) *
        (1 - rankPrice w j) := by
  classical
  rw [adwStep2b1Utility_def]
  have huniq : ∀ l : A, (ρ t, l) ∈ adwMatching tie E bid B ρ w ↔ l = j := fun l ↦ by
    rw [adwMatching_mem_iff, hsome, Option.some.injEq]
    exact eq_comm
  rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [(huniq l).not.mpr hlj])
    (fun h ↦ absurd (Finset.mem_univ j) h)]
  simp [(huniq j).mpr rfl]

private def adwRemAv2W : Fin 2 → ℝ :=
  ![1 + Real.log (1 / 2 : ℝ), 1 + Real.log (3 / 5 : ℝ)]

private lemma adwRemAv2_w_and_threshold :
    (∀ j : Fin 2, adwRemAv2W j ∈ Set.Ioc (0 : ℝ) 1) ∧
      rankPrice adwRemAv2W 0 = 1 / 2 ∧
      rankPrice adwRemAv2W 1 = 3 / 5 ∧
      adwTruncThreshold (canonicalTie (Fin 2)) adwRemAv2E adwRemAv2Bid adwRemAv2B
          (finArrival 3) 0 adwRemAv2W 1 = 4 / 5 := by
  have hwIoc : ∀ j : Fin 2, adwRemAv2W j ∈ Set.Ioc (0 : ℝ) 1 := fun j ↦ by
    fin_cases j <;>
      exact one_add_log_mem_Ioc_obs
        (exp_neg_one_lt_two_fifths_obs.trans (by norm_num)) (by norm_num)
  have hp0 : rankPrice adwRemAv2W 0 = 1 / 2 :=
    rankPrice_one_add_log_obs 0 (by norm_num) (by simp [adwRemAv2W])
  have hp1 : rankPrice adwRemAv2W 1 = 3 / 5 :=
    rankPrice_one_add_log_obs 1 (by norm_num) (by simp [adwRemAv2W])
  have hu0 : adwUtilityWithout (canonicalTie (Fin 2)) adwRemAv2E adwRemAv2Bid adwRemAv2B
      (finArrival 3) 0 adwRemAv2W 1 = 4 / 5 := by
    let tie := canonicalTie (Fin 2)
    let ρ := finArrival 3
    let t0 : Fin (Fintype.card (Fin 3)) := ⟨0, by simp⟩
    let t1 : Fin (Fintype.card (Fin 3)) := ⟨1, by simp⟩
    have h0 : adwMatchingAt tie adwRemAv2E adwRemAv2Bid (adwBudgetWithout adwRemAv2B 0) ρ
        adwRemAv2W 1 = ∅ := by
      have hn : adwStepChoice tie adwRemAv2E adwRemAv2Bid adwRemAv2W (ρ t0)
          (adwLeftoverOf (adwBudgetWithout adwRemAv2B 0) adwRemAv2Bid ∅) = none := by
        rw [adwStepChoice_def, chooseBest_eq_none_iff]
        intro b hb
        fin_cases b <;>
          [exact absurd hb.2 (by simp [adwLeftoverOf_def]);
           exact absurd hb.1 (by simp [adwRemAv2E, ρ, t0])]
      have hsucc := adwMatchingAt_succ tie adwRemAv2E adwRemAv2Bid
        (adwBudgetWithout adwRemAv2B 0) ρ adwRemAv2W t0
      rw [adwStep_def, show t0.val = 0 from rfl, adwMatchingAt_zero, hn] at hsucc
      exact hsucc
    have hs1 : adwStepChoice tie adwRemAv2E adwRemAv2Bid adwRemAv2W (ρ t1)
        (adwLeftoverAt tie adwRemAv2E adwRemAv2Bid (adwBudgetWithout adwRemAv2B 0) ρ
          adwRemAv2W t1.val) = some 1 := by
      rw [adwStepChoice_def]
      refine chooseBest_fin2_some_obs _ _ _ 1
        ⟨by rw [show ρ t1 = 1 from Fin.ext (by simp [t1, ρ])]; simp [adwRemAv2E], by
          rw [adwLeftoverAt_def, show t1.val = 1 from rfl, h0, adwLeftoverOf_def,
            adwBudgetWithout_of_ne _ (by decide : (1 : Fin 2) ≠ 0)]
          simp [adwRemAv2B]⟩
        (fun ha _ ↦ absurd ha.2 (by
          have hself := adwLeftoverWithoutAt_self tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ 0
            adwRemAv2W t1.val
          rw [adwLeftoverWithoutAt_def] at hself
          rw [hself]
          exact Nat.lt_irrefl 0))
        fun _ h ↦ absurd rfl h
    have h1 := adwUtility_eq_of_chooseBest_some tie adwRemAv2E adwRemAv2Bid
      (adwBudgetWithout adwRemAv2B 0) ρ adwRemAv2W t1 hs1
    rw [adwUtilityWithout_def]
    change adwUtility _ _ _ _ _ adwRemAv2W 1 = _
    rw [show ρ t1 = 1 from Fin.ext (by simp [t1, ρ])] at h1
    rw [h1]
    simp [adwRemAv2Bid, hp1]
    norm_num
  have htrunc : adwTruncThreshold (canonicalTie (Fin 2)) adwRemAv2E adwRemAv2Bid adwRemAv2B
      (finArrival 3) 0 adwRemAv2W 1 = 4 / 5 := by
    rw [adwTruncThreshold_def, hu0]
    refine min_eq_left ?_
    simp only [adwRemAv2Bid]
    have := exp_neg_one_lt_two_fifths_obs
    norm_num
    linarith
  exact ⟨hwIoc, hp0, hp1, htrunc⟩

/-- **Avenue 2**: on the complete `GENERAL` Adwords instance
`adwRemAv2*` with `w ∈ (0, 1]^2` and valid `B 0`-star `S = {1}`, using capped effective bids
`min(bid, L) * (1 - p_j)` leaves `(1, 0)` unmatched and violates Claim `\ref{claim.alpha-gen}`. -/
theorem adwRemSmallerBidAvenue2_not_matched_and_rev_lt :
    let w : Fin 2 → ℝ := ![1 + Real.log (1 / 2 : ℝ), 1 + Real.log (3 / 5 : ℝ)]
    let M := adwCappedMatchingAt (canonicalTie (Fin 2)) adwRemAv2E adwRemAv2Bid adwRemAv2B
      (finArrival 3) w 3
    (∀ j : Fin 2, w j ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsBudgetStar adwRemAv2E adwRemAv2Bid adwRemAv2B 0 {1} ∧
      adwTruncThreshold (canonicalTie (Fin 2)) adwRemAv2E adwRemAv2Bid adwRemAv2B
          (finArrival 3) 0 w 1 <
        (adwRemAv2Bid 1 0 : ℝ) * (1 - rankPrice w 0) ∧
      (1, 0) ∉ M ∧
      adwRevenueOf adwRemAv2Bid w M 0 <
        (∑ q ∈ ({1} : Finset (Fin 3)), (adwRemAv2Bid q 0 : ℝ)) * rankPrice w 0 := by
  dsimp only
  change let w : Fin 2 → ℝ := adwRemAv2W; _
  intro w
  obtain ⟨hwIoc, hp0', hp1', htrunc⟩ := adwRemAv2_w_and_threshold
  let tie := canonicalTie (Fin 2)
  let ρ := finArrival 3
  have hL0 : adwLeftoverOf adwRemAv2B adwRemAv2Bid ∅ = ![2, 2] := by
    ext j
    fin_cases j <;> simp [adwLeftoverOf_def, adwRemAv2B]
  have hc0 : adwCappedStepChoice tie adwRemAv2E adwRemAv2Bid w 0
      (adwLeftoverOf adwRemAv2B adwRemAv2Bid ∅) = some 0 := by
    rw [adwCappedStepChoice, hL0]
    exact chooseBest_fin2_some_obs _ _ _ 0 ⟨by simp [adwRemAv2E], by decide⟩
      (fun _ h ↦ absurd rfl h) fun ha _ ↦ absurd ha.1 (by simp [adwRemAv2E])
  have hL1 : adwLeftoverOf adwRemAv2B adwRemAv2Bid {(0, 0)} = ![1, 2] :=
    adwLeftoverOf_fin2 (B := adwRemAv2B) (bid := adwRemAv2Bid) {0} ∅
  have hc1 : adwCappedStepChoice tie adwRemAv2E adwRemAv2Bid w 1
      (adwLeftoverOf adwRemAv2B adwRemAv2Bid {(0, 0)}) = some 1 := by
    rw [adwCappedStepChoice, hL1]
    exact chooseBest_fin2_some_obs _ _ _ 1 ⟨by simp [adwRemAv2E], by decide⟩
      (fun _ _ ↦ by
        rw [show rankPrice w 0 = 1 / 2 from hp0', show rankPrice w 1 = 3 / 5 from hp1']
        dsimp [adwRemAv2Bid]
        norm_num)
      fun _ h ↦ absurd rfl h
  have hL2 : adwLeftoverOf adwRemAv2B adwRemAv2Bid {(1, 1), (0, 0)} = ![1, 0] :=
    adwLeftoverOf_fin2 (B := adwRemAv2B) (bid := adwRemAv2Bid) {0} {1}
  have hc2 : adwCappedStepChoice tie adwRemAv2E adwRemAv2Bid w 2
      (adwLeftoverOf adwRemAv2B adwRemAv2Bid {(1, 1), (0, 0)}) = none := by
    rw [adwCappedStepChoice, chooseBest_eq_none_iff, hL2]
    intro j hj
    fin_cases j
    · exact absurd hj.1 (by simp [adwRemAv2E])
    · exact absurd hj.2 (by decide)
  have hM2 : adwCappedMatchingAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w 2 =
      {(1, 1), (0, 0)} := by
    have hM1 : adwCappedMatchingAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w 1 = {(0, 0)} := by
      rw [adwCappedMatchingAt, dite_eq_left_of_eq_true (eq_true (by decide))]
      have hs : adwCappedStepChoice tie adwRemAv2E adwRemAv2Bid w (ρ ⟨0, by decide⟩)
          (adwLeftoverOf adwRemAv2B adwRemAv2Bid ∅) = some 0 := by simpa [ρ] using hc0
      rw [show adwCappedMatchingAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w 0 = ∅ from rfl,
        hs]
      ext x
      simp only [mem_insert_classical_obs, Finset.mem_singleton, Finset.notMem_empty,
        or_false, Prod.ext_iff, Fin.ext_iff, ρ, finArrival_apply]
      rfl
    rw [adwCappedMatchingAt, dite_eq_left_of_eq_true (eq_true (by decide)), hM1]
    have hs : adwCappedStepChoice tie adwRemAv2E adwRemAv2Bid w (ρ ⟨1, by decide⟩)
        (adwLeftoverOf adwRemAv2B adwRemAv2Bid {(0, 0)}) = some 1 := by simpa [ρ] using hc1
    rw [hs]
    ext x
    simp only [mem_insert_classical_obs, Finset.mem_insert, Finset.mem_singleton,
      Prod.ext_iff, Fin.ext_iff, ρ, finArrival_apply]
    rfl
  have hM3 : adwCappedMatchingAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w 3 =
      {(1, 1), (0, 0)} := by
    rw [adwCappedMatchingAt, dite_eq_left_of_eq_true (eq_true (by decide)), hM2]
    have hs : adwCappedStepChoice tie adwRemAv2E adwRemAv2Bid w (ρ ⟨2, by decide⟩)
        (adwLeftoverOf adwRemAv2B adwRemAv2Bid {(1, 1), (0, 0)}) = none := by
      simpa [ρ] using hc2
    rw [hs]
  have hlt1 : adwTruncThreshold tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ 0 w 1 <
      (adwRemAv2Bid 1 0 : ℝ) * (1 - rankPrice w 0) := by
    change adwTruncThreshold tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ 0 adwRemAv2W 1 < _
    rw [htrunc, show rankPrice w 0 = 1 / 2 from hp0']
    simp [adwRemAv2Bid]
    norm_num
  refine ⟨hwIoc, adwRemAv2_isGeneral_and_complete.2.2, hlt1,
    by change (1, 0) ∉ adwCappedMatchingAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w 3
       rw [hM3]; decide, ?_⟩
  change adwRevenueOf adwRemAv2Bid w
      (adwCappedMatchingAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w 3) 0 <
    (∑ q ∈ ({1} : Finset (Fin 3)), (adwRemAv2Bid q 0 : ℝ)) * rankPrice w 0
  rw [hM3, adwRevenueOf_def,
    matchedQueriesFor_eq_of_mem_obs _ 0 {0} (fun q ↦ by fin_cases q <;> decide),
    Finset.sum_singleton, Finset.sum_singleton, show rankPrice w 0 = 1 / 2 from hp0']
  simp [adwRemAv2Bid]
  norm_num

/-- **Literal Step-2(b)(i)-only modification**: on the same complete
instance `adwRemAv2*` and `w ∈ (0, 1]^2`, in the uncapped run $\mathcal{R}$:
(a) `(1, 0)` is matched and Claim `\ref{claim.alpha-gen}`'s revenue bound for the valid `B 0`-star
`S = {1}` (`1 ≤ adwRevenueOf ... 0`) still holds,
(b) yet `adwStep2b1Utility` at query `1` strictly undercuts `adwTruncThreshold` (`1/2 < 4/5`),
breaking `u_i ≥ u_e`. -/
theorem adwRemSmallerBidStep2b1_breaks_threshold_preserves_claim :
    let w : Fin 2 → ℝ := ![1 + Real.log (1 / 2 : ℝ), 1 + Real.log (3 / 5 : ℝ)]
    let M := adwMatching (canonicalTie (Fin 2)) adwRemAv2E adwRemAv2Bid adwRemAv2B
      (finArrival 3) w
    (∀ j : Fin 2, w j ∈ Set.Ioc (0 : ℝ) 1) ∧
      IsBudgetStar adwRemAv2E adwRemAv2Bid adwRemAv2B 0 {1} ∧
      (1, 0) ∈ M ∧
      (∑ q ∈ ({1} : Finset (Fin 3)), (adwRemAv2Bid q 0 : ℝ)) * rankPrice w 0 ≤
        adwRevenueOf adwRemAv2Bid w M 0 ∧
      adwStep2b1Utility (canonicalTie (Fin 2)) adwRemAv2E adwRemAv2Bid adwRemAv2B
          (finArrival 3) w 1 <
        adwTruncThreshold (canonicalTie (Fin 2)) adwRemAv2E adwRemAv2Bid adwRemAv2B
          (finArrival 3) 0 w 1 := by
  dsimp only
  change let w : Fin 2 → ℝ := adwRemAv2W; _
  intro w
  obtain ⟨hwIoc, hp0', hp1', htrunc⟩ := adwRemAv2_w_and_threshold
  let tie := canonicalTie (Fin 2)
  let ρ := finArrival 3
  let t0 : Fin (Fintype.card (Fin 3)) := ⟨0, by decide⟩
  let t1 : Fin (Fintype.card (Fin 3)) := ⟨1, by decide⟩
  have hs0 : adwStepChoice tie adwRemAv2E adwRemAv2Bid w (ρ t0)
      (adwLeftoverAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w t0.val) = some 0 := by
    rw [adwStepChoice_def, show adwLeftoverAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w t0.val =
        ![2, 2] by
      ext j
      rw [show t0.val = 0 from rfl, adwLeftoverAt_zero]
      fin_cases j <;> simp [adwRemAv2B]]
    exact chooseBest_fin2_some_obs _ _ _ 0 ⟨by simp [adwRemAv2E, ρ, t0], by decide⟩
      (fun _ h ↦ absurd rfl h) fun ha _ ↦ absurd ha.1 (by simp [adwRemAv2E, ρ, t0])
  have hM1 : adwMatchingAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w 1 = {(0, 0)} := by
    have hsucc := adwMatchingAt_succ tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w t0
    rw [adwStep_def, show t0.val = 0 from rfl, ← adwLeftoverAt_def, hs0, adwMatchingAt_zero]
      at hsucc
    rw [hsucc]
    ext x
    simp only [mem_insert_classical_obs, Finset.mem_singleton, Finset.notMem_empty,
      or_false, Prod.ext_iff, Fin.ext_iff, ρ, t0, finArrival_apply]
    rfl
  have hL1 : adwLeftoverAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w t1.val = ![1, 2] := by
    rw [adwLeftoverAt_def, show t1.val = 1 from rfl, hM1]
    exact adwLeftoverOf_fin2 (B := adwRemAv2B) (bid := adwRemAv2Bid) {0} ∅
  have hs1 : adwStepChoice tie adwRemAv2E adwRemAv2Bid w (ρ t1)
      (adwLeftoverAt tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w t1.val) = some 0 := by
    rw [adwStepChoice_def, hL1]
    exact chooseBest_fin2_some_obs _ _ _ 0 ⟨by simp [adwRemAv2E, ρ, t1], by decide⟩
      (fun _ h ↦ absurd rfl h) fun _ _ ↦ by
        rw [show rankPrice w 0 = 1 / 2 from hp0', show rankPrice w 1 = 3 / 5 from hp1']
        dsimp [adwRemAv2Bid, ρ, t1]
        norm_num
  have hmem10 : (1, 0) ∈ adwMatching tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w := by
    have h := (adwMatching_mem_iff tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w t1 0).mpr hs1
    rwa [show ρ t1 = 1 from Fin.ext (by simp [t1, ρ])] at h
  have hrev_ge : (∑ q ∈ ({1} : Finset (Fin 3)), (adwRemAv2Bid q 0 : ℝ)) * rankPrice w 0 ≤
      adwRevenueOf adwRemAv2Bid w
        (adwMatching tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w) 0 := by
    rw [Finset.sum_singleton, adwRevenueOf_def]
    exact Finset.single_le_sum
      (f := fun q ↦ (adwRemAv2Bid q 0 : ℝ) * rankPrice w 0)
      (fun q _ ↦ mul_nonneg (Nat.cast_nonneg _) (rankPrice_pos w 0).le)
      (mem_matchedQueriesFor.mpr hmem10)
  have hu2b1 : adwStep2b1Utility tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w 1 = 1 / 2 := by
    have h := adwStep2b1Utility_eq_of_chooseBest_some tie adwRemAv2E adwRemAv2Bid adwRemAv2B
      ρ w t1 hs1
    rw [show ρ t1 = 1 from Fin.ext (by simp [t1, ρ])] at h
    rw [h, hL1, show rankPrice w 0 = 1 / 2 from hp0']
    dsimp [adwRemAv2Bid]
    norm_num
  refine ⟨hwIoc, adwRemAv2_isGeneral_and_complete.2.2, hmem10, hrev_ge, ?_⟩
  change adwStep2b1Utility tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ w 1 <
    adwTruncThreshold tie adwRemAv2E adwRemAv2Bid adwRemAv2B ρ 0 adwRemAv2W 1
  rw [hu2b1, htrunc]
  norm_num

end RemarkSmallerBid

end Papers.arxiv_2107_10777
