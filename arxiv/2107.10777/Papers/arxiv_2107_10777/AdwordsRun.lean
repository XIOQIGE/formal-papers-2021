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

public import Papers.arxiv_2107_10777.AdwordsDefs

/-!
# Algorithm $\mathcal{A}_3$ Execution, Accounting, Additivity, and Deleted-Bidder Runs
Execution semantics, budget-obliviousness, prefix causality, budget-feasible truncation, primal-dual
accounting, and deleted-bidder monotonicity for Algorithm $\mathcal{A}_3$ (`Adwords.tex`).
## Main declarations
- `adwStepChoice`, `isBudgetObliviousStep_adwStepChoice`, `adwMatching`, `adwRealMoney`,
  `adwFakeMoney`, `adwUtility`, `adwRevenue`, `adwMatching_prefix_causal`, `adwFeasibleMatching`,
  `isOnlineAdwordsAlg_adwFeasibleMatching`, `adwRealMoney_sub_adwordsWeight_feasible_le`,
  `adw_additivity`, `adwLeftoverWithoutAt_le_adwLeftoverAt`, `adwTruncThreshold_le_adwUtility`.
## Source correspondence
- `\label{sec.Adwords}`,
  `\label{def.threshold-Adwords}`.
## Formalization Notes
- `Adwords.tex`, lines 88–90: in `GENERAL`, variable bids allow $T_j(i) \cap F_1 \neq T(i) \cap F_1$
  and $S_j(i) \cap F_1 \neq S(i) \cap F_1$ under `AdwordsNoSurpassing`
  (`AdwordsCounterexamples.lean`); unconditional containments via
  `adwLeftoverWithoutAt_le_adwLeftoverAt` still give $u_e \le u_i$.
-/
public section
noncomputable section
namespace Papers.arxiv_2107_10777
open MeasureTheory ProbabilityTheory Set Finset
section StepAndAccountingDefs
variable {Q A : Type*}
/-- Leftover budget of advertiser `j` under matching `M`. -/
def adwLeftoverOf (B : A → ℕ) (bid : Q → A → ℕ) (M : Finset (Q × A)) (j : A) : ℕ :=
  B j - ∑ i ∈ matchedQueriesFor M j, bid i j
/-- Definitional unfolding of `adwLeftoverOf`. -/
theorem adwLeftoverOf_def (B : A → ℕ) (bid : Q → A → ℕ) (M : Finset (Q × A)) (j : A) :
    adwLeftoverOf B bid M j = B j - ∑ i ∈ matchedQueriesFor M j, bid i j := by rfl
/-- Advertiser revenue `r_j` under matching `M` and rank vector `w`. -/
def adwRevenueOf (bid : Q → A → ℕ) (w : A → ℝ) (M : Finset (Q × A)) (j : A) : ℝ :=
  ∑ i ∈ matchedQueriesFor M j, (bid i j : ℝ) * rankPrice w j
/-- Definitional unfolding of `adwRevenueOf`. -/
theorem adwRevenueOf_def (bid : Q → A → ℕ) (w : A → ℝ) (M : Finset (Q × A)) (j : A) :
    adwRevenueOf bid w M j = ∑ i ∈ matchedQueriesFor M j, (bid i j : ℝ) * rankPrice w j := by rfl
section WithFintypeA
variable [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ)
/-- Step choice of Algorithm $\mathcal{A}_3$ with leftover budgets `L`. -/
def adwStepChoice (w : A → ℝ) (i : Q) (L : A → ℕ) : Option A :=
  chooseBest tie {j : A | (i, j) ∈ E ∧ 0 < L j} (fun j ↦ (bid i j : ℝ) * (1 - rankPrice w j))
/-- Definitional unfolding of `adwStepChoice`. -/
theorem adwStepChoice_def (w : A → ℝ) (i : Q) (L : A → ℕ) : adwStepChoice tie E bid w i L =
    chooseBest tie {j | (i, j) ∈ E ∧ 0 < L j} fun j ↦ (bid i j : ℝ) * (1 - rankPrice w j) := by rfl
/-- Algorithm $\mathcal{A}_3$'s step choice is budget-oblivious. -/
theorem isBudgetObliviousStep_adwStepChoice (w : A → ℝ) (i : Q) :
    IsBudgetObliviousStep (adwStepChoice tie E bid w i) := by
  rw [isBudgetObliviousStep_iff]; intro r₁ r₂ hr; rw [adwStepChoice_def, adwStepChoice_def]
  exact isBudgetObliviousStep_iff.mp (isBudgetObliviousStep_chooseBest tie _ _) r₁ r₂ hr
/-- Total real money spent across all advertisers under matching `M`. -/
def adwRealMoneyOf (B : A → ℕ) (bid : Q → A → ℕ) (M : Finset (Q × A)) : ℕ :=
  ∑ j : A, min (B j) (∑ i ∈ matchedQueriesFor M j, bid i j)
/-- Definitional unfolding of `adwRealMoneyOf`. -/
theorem adwRealMoneyOf_def (B : A → ℕ) (bid : Q → A → ℕ) (M : Finset (Q × A)) :
    adwRealMoneyOf B bid M = ∑ j : A, min (B j) (∑ i ∈ matchedQueriesFor M j, bid i j) := by rfl
/-- Total fake money spent across all advertisers under matching `M`. -/
def adwFakeMoneyOf (B : A → ℕ) (bid : Q → A → ℕ) (M : Finset (Q × A)) : ℕ :=
  ∑ j : A, ((∑ i ∈ matchedQueriesFor M j, bid i j) - B j)
/-- Definitional unfolding of `adwFakeMoneyOf`. -/
theorem adwFakeMoneyOf_def (B : A → ℕ) (bid : Q → A → ℕ) (M : Finset (Q × A)) :
    adwFakeMoneyOf B bid M = ∑ j : A, ((∑ i ∈ matchedQueriesFor M j, bid i j) - B j) := by rfl
/-- Query utility `u_i` under matching `M` and rank vector `w`. -/
def adwUtilityOf (bid : Q → A → ℕ) (w : A → ℝ) (M : Finset (Q × A)) (i : Q) : ℝ :=
  ∑ j : A, @ite ℝ ((i, j) ∈ M) (Classical.propDecidable _) ((bid i j : ℝ) * (1 - rankPrice w j)) 0
/-- Definitional unfolding of `adwUtilityOf`. -/
theorem adwUtilityOf_def (bid : Q → A → ℕ) (w : A → ℝ) (M : Finset (Q × A)) (i : Q) :
    adwUtilityOf bid w M i = ∑ j : A, @ite ℝ ((i, j) ∈ M) (Classical.propDecidable _)
      ((bid i j : ℝ) * (1 - rankPrice w j)) 0 := by rfl
/-- Single-step matching update of Algorithm $\mathcal{A}_3$ upon arrival of query `i`. -/
def adwStep (w : A → ℝ) (i : Q) (M : Finset (Q × A)) : Finset (Q × A) :=
  match adwStepChoice tie E bid w i (adwLeftoverOf B bid M) with
  | none => M | some j => @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) (i, j) M
/-- Definitional unfolding of `adwStep`. -/
theorem adwStep_def (w : A → ℝ) (i : Q) (M : Finset (Q × A)) :
    adwStep tie E bid B w i M = match adwStepChoice tie E bid w i (adwLeftoverOf B bid M) with
      | none => M | some j =>
          @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) (i, j) M := by rfl
end WithFintypeA
end StepAndAccountingDefs
section RunDefs
variable {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (bid : Q → A → ℕ)
  (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (w : A → ℝ)
/-- Matching produced by Algorithm $\mathcal{A}_3$ after processing `t` queries of `ρ`. -/
def adwMatchingAt : ℕ → Finset (Q × A)
  | 0 => ∅
  | t + 1 => if h : t < Fintype.card Q then adwStep tie E bid B w (ρ ⟨t, h⟩) (adwMatchingAt t)
      else adwMatchingAt t
/-- Final matching produced by Algorithm $\mathcal{A}_3$ on arrival order `ρ`. -/
def adwMatching : Finset (Q × A) := adwMatchingAt tie E bid B ρ w (Fintype.card Q)
/-- Definitional unfolding of `adwMatching`. -/
theorem adwMatching_def :
    adwMatching tie E bid B ρ w = adwMatchingAt tie E bid B ρ w (Fintype.card Q) := by rfl
/-- Leftover budget vector after processing `t` queries of `ρ`. -/
def adwLeftoverAt (t : ℕ) : A → ℕ := adwLeftoverOf B bid (adwMatchingAt tie E bid B ρ w t)
/-- Definitional unfolding of `adwLeftoverAt`. -/
theorem adwLeftoverAt_def (t : ℕ) : adwLeftoverAt tie E bid B ρ w t =
    adwLeftoverOf B bid (adwMatchingAt tie E bid B ρ w t) := by rfl
/-- Final leftover budget vector at the end of Algorithm $\mathcal{A}_3$. -/
def adwLeftover : A → ℕ := adwLeftoverOf B bid (adwMatching tie E bid B ρ w)
/-- Definitional unfolding of `adwLeftover`. -/
theorem adwLeftover_def :
    adwLeftover tie E bid B ρ w = adwLeftoverOf B bid (adwMatching tie E bid B ρ w) := by rfl
/-- Total real money `W` spent by Algorithm $\mathcal{A}_3$. -/
def adwRealMoney : ℕ := adwRealMoneyOf B bid (adwMatching tie E bid B ρ w)
/-- Definitional unfolding of `adwRealMoney`. -/
theorem adwRealMoney_def :
    adwRealMoney tie E bid B ρ w = adwRealMoneyOf B bid (adwMatching tie E bid B ρ w) := by rfl
/-- Total fake money `W_f` spent by Algorithm $\mathcal{A}_3$. -/
def adwFakeMoney : ℕ := adwFakeMoneyOf B bid (adwMatching tie E bid B ρ w)
/-- Definitional unfolding of `adwFakeMoney`. -/
theorem adwFakeMoney_def :
    adwFakeMoney tie E bid B ρ w = adwFakeMoneyOf B bid (adwMatching tie E bid B ρ w) := by rfl
/-- Query utility `u_i` at the end of Algorithm $\mathcal{A}_3$. -/
def adwUtility (i : Q) : ℝ := adwUtilityOf bid w (adwMatching tie E bid B ρ w) i
/-- Definitional unfolding of `adwUtility`. -/
theorem adwUtility_def (i : Q) :
    adwUtility tie E bid B ρ w i = adwUtilityOf bid w (adwMatching tie E bid B ρ w) i := by rfl
/-- Advertiser revenue `r_j` at the end of Algorithm $\mathcal{A}_3$. -/
def adwRevenue (j : A) : ℝ := adwRevenueOf bid w (adwMatching tie E bid B ρ w) j
/-- Definitional unfolding of `adwRevenue`. -/
theorem adwRevenue_def (j : A) :
    adwRevenue tie E bid B ρ w j = adwRevenueOf bid w (adwMatching tie E bid B ρ w) j := by rfl
/-- Budget-feasible whole-edge matching retaining edges whose full bid fits upon arrival. -/
def adwFeasibleMatching : Finset (Q × A) := (adwMatching tie E bid B ρ w).filter fun e ↦
  bid e.1 e.2 ≤ adwLeftoverAt tie E bid B ρ w (ρ.symm e.1).val e.2
end RunDefs
section AlgorithmProperties
private lemma mem_of_adwStepChoice_eq_some {Q A : Type*} [Fintype A] {tie : A → ℕ} {E : Set (Q × A)}
    {bid : Q → A → ℕ} {w : A → ℝ} {i : Q} {L : A → ℕ} {j : A}
    (h : adwStepChoice tie E bid w i L = some j) : (i, j) ∈ E ∧ 0 < L j :=
  mem_of_chooseBest_eq_some (adwStepChoice_def tie E bid w i L ▸ h)
private lemma matchedQueriesFor_insert_self {Q A : Type*} (M : Finset (Q × A)) (i : Q) (j : A) :
    matchedQueriesFor (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) (i, j) M) j =
      @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _)) i (matchedQueriesFor M j) := by
  classical ext q; simp [mem_matchedQueriesFor]
private lemma matchedQueriesFor_insert_ne {Q A : Type*} (M : Finset (Q × A)) (i : Q) {j l : A}
    (hlj : l ≠ j) : matchedQueriesFor (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
      (i, j) M) l = matchedQueriesFor M l := by classical ext q; simp [mem_matchedQueriesFor, hlj]
private lemma sum_matchedQueriesFor_insert_self {Q A : Type*} (bid : Q → A → ℕ) (M : Finset (Q × A))
    {i : Q} {j : A} (hi : i ∉ matchedQueriesFor M j) : ∑ q ∈ matchedQueriesFor (@Insert.insert _ _
      (@Finset.instInsert _ (Classical.decEq _)) (i, j) M) j, bid q j =
      (∑ q ∈ matchedQueriesFor M j, bid q j) + bid i j := by
  let _ := Classical.decEq Q; rw [matchedQueriesFor_insert_self]
  exact (Finset.sum_insert hi).trans (Nat.add_comm _ _)
private lemma integrable_of_discrete_finset {Q A : Type*} [Finite Q] [Fintype A]
    {M : (A → ℝ) → Finset (Q × A)} (hM : IsDiscreteMeasurable M) (g : Finset (Q × A) → ℕ) :
    Integrable (fun w ↦ (g (M w) : ℝ)) (rankMeasure A) := by
  let _ := Fintype.ofFinite Q; let _ := Classical.decEq Q; let _ := Classical.decEq A
  exact hM.integrable_uniformPi (F := fun S _ ↦ (g S : ℝ)) (fun _ ↦ measurable_const)
    ⟨(Finset.univ.sup g : ℕ), fun S _ _ ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Finset.le_sup (f := g) (Finset.mem_univ S)⟩
variable {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (bid : Q → A → ℕ)
  (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q)
/-- Initially (`t = 0`), Algorithm $\mathcal{A}_3$ has matched no edges. -/
@[simp] theorem adwMatchingAt_zero (w : A → ℝ) : adwMatchingAt tie E bid B ρ w 0 = ∅ := by rfl
/-- Step-`t + 1` recurrence of `adwMatchingAt` for `t : Fin (Fintype.card Q)`. -/
theorem adwMatchingAt_succ (w : A → ℝ) (t : Fin (Fintype.card Q)) : adwMatchingAt tie E bid B ρ w
    (t.val + 1) = adwStep tie E bid B w (ρ t) (adwMatchingAt tie E bid B ρ w t.val) := by
  simp [adwMatchingAt, t.isLt]
/-- Stationarity of `adwMatchingAt` once `Fintype.card Q ≤ t`. -/
@[simp] theorem adwMatchingAt_succ_of_ge (w : A → ℝ) {t : ℕ} (ht : Fintype.card Q ≤ t) :
    adwMatchingAt tie E bid B ρ w (t + 1) = adwMatchingAt tie E bid B ρ w t := by
  simp [adwMatchingAt, Nat.not_lt.mpr ht]
private lemma adwMatchingAt_mem_iff (w : A → ℝ) {k : ℕ} (t : Fin (Fintype.card Q)) (j : A) :
    (ρ t, j) ∈ adwMatchingAt tie E bid B ρ w k ↔ t.val < k ∧
      adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) = some j := by
  induction k with | zero => simp | succ m ih =>
    by_cases hm : m < Fintype.card Q; swap
    · simp only [adwMatchingAt, hm, ↓reduceDIte, ih]
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨Nat.lt_succ_of_lt ht, h⟩,
        fun ⟨_, h⟩ ↦ ⟨lt_of_lt_of_le t.isLt (not_lt.mp hm), h⟩⟩
    simp only [adwMatchingAt, hm, ↓reduceDIte, adwStep_def]
    rcases hopt : adwStepChoice tie E bid w (ρ ⟨m, hm⟩)
        (adwLeftoverOf B bid (adwMatchingAt tie E bid B ρ w m)) with _ | j'
    · rw [ih]; refine ⟨fun ⟨ht, h⟩ ↦ ⟨Nat.lt_succ_of_lt ht, h⟩, fun ⟨ht, h⟩ ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl; · exact ⟨hlt, h⟩
      rw [adwLeftoverAt_def, hopt] at h; cases h
    · dsimp only; rw [@Finset.mem_insert (Q × A) (Classical.decEq _), ih]; refine ⟨?_, ?_⟩
      · rintro (heq | ⟨ht, h⟩); swap; · exact ⟨Nat.lt_succ_of_lt ht, h⟩
        obtain ⟨hq, rfl⟩ := Prod.mk.inj heq
        exact ρ.injective hq ▸ ⟨Nat.lt_succ_self m, by simpa [adwLeftoverAt_def] using hopt⟩
      · rintro ⟨ht, h⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
        · exact Or.inr ⟨hlt, h⟩
        · obtain rfl : t = ⟨m, hm⟩ := Fin.ext heq
          rw [adwLeftoverAt_def, hopt, Option.some.injEq] at h; exact h ▸ Or.inl rfl
private lemma adwMatchingAt_mem_edge_iff (w : A → ℝ) {k : ℕ} (e : Q × A) :
    e ∈ adwMatchingAt tie E bid B ρ w k ↔ (ρ.symm e.1).val < k ∧ adwStepChoice tie E bid w e.1
      (adwLeftoverAt tie E bid B ρ w (ρ.symm e.1).val) = some e.2 := by
  simpa [ρ.apply_symm_apply] using adwMatchingAt_mem_iff tie E bid B ρ w (k := k) (ρ.symm e.1) e.2
private lemma adwMatchingAt_fresh_query (w : A → ℝ) (t : Fin (Fintype.card Q)) (l : A) :
    (ρ t, l) ∉ adwMatchingAt tie E bid B ρ w t.val := by simp [adwMatchingAt_mem_iff]
private lemma adwMatchingAt_mem_prefix (w : A → ℝ) (t : ℕ) {e : Q × A}
    (he : e ∈ adwMatchingAt tie E bid B ρ w t) :
    e ∈ E ∧ ∃ s : Fin (Fintype.card Q), s.val < t ∧ e.1 = ρ s := by
  obtain ⟨hlt, hch⟩ := (adwMatchingAt_mem_edge_iff tie E bid B ρ w e).mp he
  exact ⟨(mem_of_adwStepChoice_eq_some hch).1, ρ.symm e.1, hlt, (ρ.apply_symm_apply e.1).symm⟩
/-- Membership characterization for `(ρ t, j)` in `adwMatching tie E bid B ρ w`. -/
theorem adwMatching_mem_iff (w : A → ℝ) (t : Fin (Fintype.card Q)) (j : A) :
    (ρ t, j) ∈ adwMatching tie E bid B ρ w ↔
      adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) = some j := by
  rw [adwMatching_def, adwMatchingAt_mem_iff]; exact and_iff_right t.isLt
/-- Membership characterization for `adwFeasibleMatching`. -/
@[simp] theorem mem_adwFeasibleMatching_iff (w : A → ℝ) (e : Q × A) :
    e ∈ adwFeasibleMatching tie E bid B ρ w ↔ e ∈ adwMatching tie E bid B ρ w ∧
      bid e.1 e.2 ≤ adwLeftoverAt tie E bid B ρ w (ρ.symm e.1).val e.2 := by exact Finset.mem_filter
/-- The final matching produced by Algorithm $\mathcal{A}_3$ is a valid query matching in `E`. -/
theorem isQueryMatching_adwMatching (w : A → ℝ) :
    IsQueryMatching E (adwMatching tie E bid B ρ w) := by
  rw [isQueryMatching_iff]; refine ⟨fun e he ↦ (adwMatchingAt_mem_prefix tie E bid B ρ w _ he).1,
    fun e₁ he₁ e₂ he₂ hf ↦ Prod.ext hf ?_⟩
  have h1 := ((adwMatchingAt_mem_edge_iff tie E bid B ρ w e₁).mp he₁).2; rw [hf] at h1
  exact Option.some.inj (h1.symm.trans ((adwMatchingAt_mem_edge_iff tie E bid B ρ w e₂).mp he₂).2)
/-- Initial leftover budget of advertiser `j` equals `B j`. -/
@[simp] theorem adwLeftoverAt_zero (w : A → ℝ) (j : A) :
    adwLeftoverAt tie E bid B ρ w 0 j = B j := by simp [adwLeftoverAt_def, adwLeftoverOf_def]
/-- Leftover budgets decrease monotonically with `t`. -/
theorem adwLeftoverAt_antitone (w : A → ℝ) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (j : A) :
    adwLeftoverAt tie E bid B ρ w t₂ j ≤ adwLeftoverAt tie E bid B ρ w t₁ j := by
  refine Nat.sub_le_sub_left (Finset.sum_le_sum_of_subset fun q hq ↦ ?_) _
  rw [mem_matchedQueriesFor, adwMatchingAt_mem_edge_iff] at hq ⊢
  exact ⟨lt_of_lt_of_le hq.1 ht, hq.2⟩
/-- When query `ρ t` is unmatched, leftover budgets remain unchanged. -/
theorem adwLeftoverAt_succ_none (w : A → ℝ) (t : Fin (Fintype.card Q))
    (hnone : adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) = none) (l : A) :
    adwLeftoverAt tie E bid B ρ w (t.val + 1) l = adwLeftoverAt tie E bid B ρ w t.val l := by
  rw [adwLeftoverAt_def, adwMatchingAt_succ, adwStep_def, ← adwLeftoverAt_def, hnone]; rfl
/-- When query `ρ t` is matched to `j`, `j`'s leftover budget drops by `min L_j (bid (ρ t) j)`. -/
theorem adwLeftoverAt_succ_some_self (w : A → ℝ) (t : Fin (Fintype.card Q)) {j : A}
    (hsome : adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) = some j) :
    adwLeftoverAt tie E bid B ρ w (t.val + 1) j = adwLeftoverAt tie E bid B ρ w t.val j -
      min (adwLeftoverAt tie E bid B ρ w t.val j) (bid (ρ t) j) := by
  rw [adwLeftoverAt_def, adwMatchingAt_succ, adwStep_def, ← adwLeftoverAt_def, hsome]; dsimp only
  rw [adwLeftoverOf_def, sum_matchedQueriesFor_insert_self _ _ (mem_matchedQueriesFor.not.mpr
    (adwMatchingAt_fresh_query tie E bid B ρ w t j)), adwLeftoverAt_def, adwLeftoverOf_def,
    ← Nat.sub_add_eq]; omega
/-- When query `ρ t` is matched to `j`, every `l ≠ j` keeps its leftover budget. -/
theorem adwLeftoverAt_succ_some_ne (w : A → ℝ) (t : Fin (Fintype.card Q)) {j l : A} (hlj : l ≠ j)
    (hsome : adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) = some j) :
    adwLeftoverAt tie E bid B ρ w (t.val + 1) l = adwLeftoverAt tie E bid B ρ w t.val l := by
  rw [adwLeftoverAt_def, adwMatchingAt_succ, adwStep_def, ← adwLeftoverAt_def, hsome]; dsimp only
  rw [adwLeftoverOf_def, matchedQueriesFor_insert_ne _ _ hlj]; rfl
private lemma adwMatchingAt_and_leftoverAt_prefix_eq {E₁ E₂ : Set (Q × A)} {bid₁ bid₂ : Q → A → ℕ}
    {ρ₁ ρ₂ : Fin (Fintype.card Q) ≃ Q} (w : A → ℝ) {t₀ : ℕ}
    (hagree : ∀ t : Fin (Fintype.card Q), t.val < t₀ → ρ₁ t = ρ₂ t ∧ ∀ j : A,
      (((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂) ∧ ((ρ₁ t, j) ∈ E₁ → bid₁ (ρ₁ t) j = bid₂ (ρ₂ t) j)))
    {m : ℕ} (hm : m ≤ t₀) :
    adwMatchingAt tie E₁ bid₁ B ρ₁ w m = adwMatchingAt tie E₂ bid₂ B ρ₂ w m ∧
      adwLeftoverAt tie E₁ bid₁ B ρ₁ w m = adwLeftoverAt tie E₂ bid₂ B ρ₂ w m := by
  have hL : ∀ {k : ℕ}, k ≤ t₀ → adwMatchingAt tie E₁ bid₁ B ρ₁ w k =
      adwMatchingAt tie E₂ bid₂ B ρ₂ w k → adwLeftoverAt tie E₁ bid₁ B ρ₁ w k =
      adwLeftoverAt tie E₂ bid₂ B ρ₂ w k := fun hk hMk ↦ funext fun j ↦ by
    rw [adwLeftoverAt_def, adwLeftoverAt_def, ← hMk, adwLeftoverOf_def, adwLeftoverOf_def]; congr 1
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hqE, r, hrlt, rfl⟩ := adwMatchingAt_mem_prefix tie E₁ bid₁ B ρ₁ w _
      (mem_matchedQueriesFor.mp hq)
    exact ((hagree r (lt_of_lt_of_le hrlt hk)).2 j).2 hqE |>.trans
      (by rw [(hagree r (lt_of_lt_of_le hrlt hk)).1])
  suffices hM : adwMatchingAt tie E₁ bid₁ B ρ₁ w m = adwMatchingAt tie E₂ bid₂ B ρ₂ w m from
    ⟨hM, hL hm hM⟩
  induction m with | zero => rfl | succ s ih =>
    have hMs := ih (Nat.le_of_succ_le hm); have hLs := hL (Nat.le_of_succ_le hm) hMs
    by_cases hs : s < Fintype.card Q; swap; · simp [adwMatchingAt, hs, hMs]
    let ts : Fin (Fintype.card Q) := ⟨s, hs⟩; obtain ⟨hρ, hedg⟩ := hagree ts hm
    have hch : adwStepChoice tie E₁ bid₁ w (ρ₁ ts) (adwLeftoverAt tie E₁ bid₁ B ρ₁ w s) =
        adwStepChoice tie E₂ bid₂ w (ρ₂ ts) (adwLeftoverAt tie E₂ bid₂ B ρ₂ w s) := by
      rw [adwStepChoice_def, adwStepChoice_def, hLs]; exact chooseBest_congr tie
        (fun j ↦ and_congr_left' (hedg j).1) fun j hj ↦ by rw [(hedg j).2 hj.1]
    simp only [adwMatchingAt, hs, ↓reduceDIte, adwStep_def, ← adwLeftoverAt_def]
    change (match adwStepChoice tie E₁ bid₁ w (ρ₁ ts) (adwLeftoverAt tie E₁ bid₁ B ρ₁ w s) with
      | none => _ | some j => _) = (match adwStepChoice tie E₂ bid₂ w (ρ₂ ts)
      (adwLeftoverAt tie E₂ bid₂ B ρ₂ w s) with | none => _ | some j => _); rw [hch, hMs, hρ]
/-- **Prefix causality of Algorithm $\mathcal{A}_3$**: matching decisions before step `t₀` depend
only on revealed query arrivals, incident edges, and bids before `t₀`. -/
theorem adwMatching_prefix_causal {E₁ E₂ : Set (Q × A)} {bid₁ bid₂ : Q → A → ℕ}
    {ρ₁ ρ₂ : Fin (Fintype.card Q) ≃ Q} (w : A → ℝ) (t₀ : ℕ)
    (hagree : ∀ t : Fin (Fintype.card Q), t.val < t₀ → ρ₁ t = ρ₂ t ∧ ∀ j : A,
      (((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂) ∧ ((ρ₁ t, j) ∈ E₁ → bid₁ (ρ₁ t) j = bid₂ (ρ₂ t) j)))
    (t : Fin (Fintype.card Q)) (ht : t.val < t₀) (j : A) :
    (ρ₁ t, j) ∈ adwMatching tie E₁ bid₁ B ρ₁ w ↔ (ρ₂ t, j) ∈ adwMatching tie E₂ bid₂ B ρ₂ w := by
  have hM := (adwMatchingAt_and_leftoverAt_prefix_eq tie B w hagree (Nat.succ_le_of_lt ht)).1
  have heq : ((ρ₁ t, j) ∈ adwMatchingAt tie E₁ bid₁ B ρ₁ w (t.val + 1)) ↔
      ((ρ₂ t, j) ∈ adwMatchingAt tie E₂ bid₂ B ρ₂ w (t.val + 1)) := by rw [hM, (hagree t ht).1]
  simpa [adwMatching_mem_iff, adwMatchingAt_mem_iff, Nat.lt_succ_self] using heq
private lemma adwFeasible_per_bidder (w : A → ℝ) (j : A) :
    (∑ i ∈ matchedQueriesFor (adwFeasibleMatching tie E bid B ρ w) j, bid i j) ≤
      min (B j) (∑ i ∈ matchedQueriesFor (adwMatching tie E bid B ρ w) j, bid i j) ∧
    min (B j) (∑ i ∈ matchedQueriesFor (adwMatching tie E bid B ρ w) j, bid i j) -
      (∑ i ∈ matchedQueriesFor (adwFeasibleMatching tie E bid B ρ w) j, bid i j) ≤
      maxBidMinusOne E bid j := by
  let p : Q × A → Prop := fun e ↦ bid e.1 e.2 ≤ adwLeftoverAt tie E bid B ρ w (ρ.symm e.1).val e.2
  let sa := fun t : ℕ ↦ ∑ i ∈ matchedQueriesFor (adwMatchingAt tie E bid B ρ w t) j, bid i j
  let sf := fun t : ℕ ↦
    ∑ i ∈ matchedQueriesFor ((adwMatchingAt tie E bid B ρ w t).filter p) j, bid i j
  suffices hinv : ∀ t : ℕ, (sa t ≤ B j ∧ sf t = sa t) ∨
      (B j < sa t ∧ sf t ≤ B j ∧ B j - sf t ≤ maxBidMinusOne E bid j) by
    change sf (Fintype.card Q) ≤ min (B j) (sa (Fintype.card Q)) ∧
      min (B j) (sa (Fintype.card Q)) - sf (Fintype.card Q) ≤ maxBidMinusOne E bid j
    rcases hinv (Fintype.card Q) with ⟨hle, hfeq⟩ | ⟨hgt, hle, hgap⟩
    exacts [by rw [hfeq, min_eq_right hle]; exact ⟨le_rfl, by omega⟩,
      by rw [min_eq_left hgt.le]; exact ⟨hle, hgap⟩]
  intro t; induction t with | zero => left; simp [sa, sf] | succ m ih =>
    by_cases hm : m < Fintype.card Q; swap; · simpa [sa, sf, adwMatchingAt, hm] using ih
    let tm : Fin (Fintype.card Q) := ⟨m, hm⟩; let M := adwMatchingAt tie E bid B ρ w m
    rcases hopt : adwStepChoice tie E bid w (ρ tm) (adwLeftoverOf B bid M) with _ | l
    · simpa [sa, sf, adwMatchingAt, hm, adwStep_def, M, tm, hopt] using ih
    · let _ := Classical.decEq (Q × A)
      have hM : adwMatchingAt tie E bid B ρ w (m + 1) = insert (ρ tm, l) M := by
        simp [adwMatchingAt, hm, adwStep_def, M, tm, hopt]
      by_cases hlj : l = j; swap
      · have hneM : sa (m + 1) = sa m := by
          dsimp [sa]; rw [hM, matchedQueriesFor_insert_ne M (ρ tm) (Ne.symm hlj)]
        have hneF : sf (m + 1) = sf m := by
          dsimp [sf]; rw [hM, Finset.filter_insert]; split_ifs
          exacts [by rw [matchedQueriesFor_insert_ne (M.filter p) (ρ tm) (Ne.symm hlj)], rfl]
        rwa [hneM, hneF]
      subst hlj; have hmem := mem_of_adwStepChoice_eq_some hopt
      have hLpos : 0 < B l - sa m := hmem.2
      rcases ih with ⟨hle, hfeq⟩ | ⟨hgt, _, _⟩; swap; · omega
      have hfrM := mem_matchedQueriesFor.not.mpr (adwMatchingAt_fresh_query tie E bid B ρ w tm l)
      have hsa : sa (m + 1) = sa m + bid (ρ tm) l := by
        dsimp [sa]; rw [hM]; exact sum_matchedQueriesFor_insert_self bid M hfrM
      have hp : p (ρ tm, l) ↔ bid (ρ tm) l ≤ B l - sa m := by
        simp [p, tm, adwLeftoverAt_def, adwLeftoverOf_def, sa]
      by_cases hfit : bid (ρ tm) l ≤ B l - sa m
      · have hsf : sf (m + 1) = sf m + bid (ρ tm) l := by
          dsimp [sf]; rw [hM, Finset.filter_insert]; simp only [hp.mpr hfit, ↓reduceIte]
          exact sum_matchedQueriesFor_insert_self bid (M.filter p) fun hc ↦ hfrM
            (mem_matchedQueriesFor.mpr (Finset.mem_filter.mp (mem_matchedQueriesFor.mp hc)).1)
        left; omega
      · have hsf : sf (m + 1) = sf m := by
          dsimp [sf]; rw [hM, Finset.filter_insert]; simp [hp.not.mpr hfit, M]
        have hb := sub_one_le_maxBidMinusOne bid hmem.1; right; omega
/-- `adwFeasibleMatching` is always a budget-feasible Adwords matching in `E`. -/
theorem isFeasibleAdwordsMatching_adwFeasibleMatching (w : A → ℝ) :
    IsFeasibleAdwordsMatching E bid B (adwFeasibleMatching tie E bid B ρ w) := by
  obtain ⟨hE, huniq⟩ := isQueryMatching_iff.mp (isQueryMatching_adwMatching tie E bid B ρ w)
  rw [isFeasibleAdwordsMatching_iff]; exact ⟨isQueryMatching_iff.mpr
    ⟨fun e he ↦ hE e (mem_adwFeasibleMatching_iff _ _ _ _ _ _ _ |>.mp he).1,
      fun e₁ he₁ e₂ he₂ hq ↦ huniq e₁ (mem_adwFeasibleMatching_iff _ _ _ _ _ _ _ |>.mp he₁).1 e₂
        (mem_adwFeasibleMatching_iff _ _ _ _ _ _ _ |>.mp he₂).1 hq⟩,
    fun j ↦ (adwFeasible_per_bidder tie E bid B ρ w j).1.trans (min_le_left _ _)⟩
/-- Dropping overshooting final edges loses at most `∑ j : A, maxBidMinusOne E bid j` real money. -/
theorem adwRealMoney_sub_adwordsWeight_feasible_le (w : A → ℝ) :
    adwRealMoney tie E bid B ρ w - adwordsWeight bid (adwFeasibleMatching tie E bid B ρ w) ≤
      ∑ j : A, maxBidMinusOne E bid j := by
  have hper := adwFeasible_per_bidder tie E bid B ρ w
  let a := fun j : A ↦ ∑ i ∈ matchedQueriesFor (adwFeasibleMatching tie E bid B ρ w) j, bid i j
  let b := fun j : A ↦ min (B j) (∑ i ∈ matchedQueriesFor (adwMatching tie E bid B ρ w) j, bid i j)
  have hadd : (∑ j : A, (b j - a j)) + (∑ j : A, a j) = ∑ j : A, b j :=
    Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hper j).1)
  rw [adwRealMoney_def, adwRealMoneyOf_def, adwordsWeight_def, sum_queryMatching_eq_sum_fiber _ bid]
  change (∑ j, b j) - (∑ j, a j) ≤ _; rw [show (∑ j, b j) - (∑ j, a j) = ∑ j, (b j - a j) by omega]
  exact Finset.sum_le_sum fun j _ ↦ (hper j).2
/-- If query `ρ t` is unmatched, its utility `u_{ρ t}` is `0`. -/
theorem adwUtility_eq_of_chooseBest_none (w : A → ℝ) (t : Fin (Fintype.card Q))
    (hnone : adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) = none) :
    adwUtility tie E bid B ρ w (ρ t) = 0 := by
  rw [adwUtility_def, adwUtilityOf_def]; exact Finset.sum_eq_zero fun j _ ↦ by
    simp [show (ρ t, j) ∉ adwMatching tie E bid B ρ w by rw [adwMatching_mem_iff, hnone]; simp]
/-- If query `ρ t` is matched to `j`, its utility `u_{ρ t}` equals `bid (ρ t) j * (1 - p_j)`. -/
theorem adwUtility_eq_of_chooseBest_some (w : A → ℝ) (t : Fin (Fintype.card Q)) {j : A}
    (hsome : adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) = some j) :
    adwUtility tie E bid B ρ w (ρ t) = (bid (ρ t) j : ℝ) * (1 - rankPrice w j) := by
  classical
  rw [adwUtility_def, adwUtilityOf_def]
  have huniq : ∀ l : A, (ρ t, l) ∈ adwMatching tie E bid B ρ w ↔ l = j := fun l ↦ by
    rw [adwMatching_mem_iff, hsome, Option.some.injEq]; exact eq_comm
  rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [(huniq l).not.mpr hlj])
    (fun h ↦ absurd (Finset.mem_univ j) h)]; simp [(huniq j).mpr rfl]
/-- Query utilities are nonnegative whenever `w l ≤ 1` for all `l : A`. -/
theorem adwUtility_nonneg {w : A → ℝ} (hw : ∀ l : A, w l ≤ 1) (i : Q) :
    0 ≤ adwUtility tie E bid B ρ w i := by
  rw [adwUtility_def, adwUtilityOf_def]; exact Finset.sum_nonneg fun j _ ↦ by
    split_ifs; exacts [mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (rankPrice_le_one_of_le_one (hw j))), le_rfl]
/-- For each advertiser `j : A`, fake money incurred by `j` is at most `maxBidMinusOne E bid j`. -/
theorem adwFakeMoney_per_bidder_le (w : A → ℝ) (j : A) :
    (∑ i ∈ matchedQueriesFor (adwMatching tie E bid B ρ w) j, bid i j) - B j ≤
      maxBidMinusOne E bid j := by
  suffices h : ∀ t : ℕ, (∑ i ∈ matchedQueriesFor (adwMatchingAt tie E bid B ρ w t) j, bid i j) -
      B j ≤ maxBidMinusOne E bid j from h (Fintype.card Q)
  intro t; induction t with | zero => simp | succ m ih =>
    rw [adwMatchingAt]; split_ifs with hm; swap; · exact ih
    rw [adwStep_def]; rcases hopt : adwStepChoice tie E bid w (ρ ⟨m, hm⟩)
        (adwLeftoverOf B bid (adwMatchingAt tie E bid B ρ w m)) with _ | l; · exact ih
    dsimp only; by_cases hlj : l = j; swap
    · rw [matchedQueriesFor_insert_ne _ _ (Ne.symm hlj)]; exact ih
    subst hlj; have hmem := mem_of_adwStepChoice_eq_some hopt; have hPos := hmem.2
    have hfr := mem_matchedQueriesFor.not.mpr (adwMatchingAt_fresh_query tie E bid B ρ w ⟨m, hm⟩ l)
    dsimp only at hfr; rw [adwLeftoverOf_def] at hPos
    rw [sum_matchedQueriesFor_insert_self bid _ hfr]
    exact (show _ ≤ bid (ρ ⟨m, hm⟩) l - 1 by omega).trans (sub_one_le_maxBidMinusOne _ hmem.1)
/-- Total fake money spent by Algorithm $\mathcal{A}_3$ is at most `∑ j, maxBidMinusOne E bid j`. -/
theorem adwFakeMoney_le_sum_maxBidMinusOne (w : A → ℝ) :
    adwFakeMoney tie E bid B ρ w ≤ ∑ j : A, maxBidMinusOne E bid j := by
  exact Finset.sum_le_sum fun _ _ ↦ adwFakeMoney_per_bidder_le ..
private lemma isDiscreteMeasurable_adwMatchingAt (t : ℕ) :
    IsDiscreteMeasurable (fun w : A → ℝ ↦ adwMatchingAt tie E bid B ρ w t) := by
  classical
  induction t with | zero => exact IsDiscreteMeasurable.const ∅ | succ m ih =>
    by_cases hm : m < Fintype.card Q; swap; · simpa [adwMatchingAt, hm] using ih
    rw [show (fun w : A → ℝ ↦ adwMatchingAt tie E bid B ρ w (m + 1)) = fun w ↦ adwStep tie E bid B w
      (ρ ⟨m, hm⟩) (adwMatchingAt tie E bid B ρ w m) from funext fun w ↦ by simp [adwMatchingAt, hm]]
    refine ih.bind (H := fun M w ↦ adwStep tie E bid B w (ρ ⟨m, hm⟩) M) fun M ↦ ?_
    have hc : IsDiscreteMeasurable (fun w : A → ℝ ↦ adwStepChoice tie E bid w (ρ ⟨m, hm⟩)
        (adwLeftoverOf B bid M)) := by
      simpa [adwStepChoice_def] using (IsDiscreteMeasurable.const ()).chooseBest tie
        (fun _ : Unit ↦ {j : A | (ρ ⟨m, hm⟩, j) ∈ E ∧ 0 < adwLeftoverOf B bid M j})
        (fun _ w j ↦ (bid (ρ ⟨m, hm⟩) j : ℝ) * (1 - rankPrice w j))
        fun _ j ↦ measurable_const.mul (measurable_const.sub (measurable_rankPrice j))
    rw [show (fun w : A → ℝ ↦ adwStep tie E bid B w (ρ ⟨m, hm⟩) M) = (fun o : Option A ↦
      Option.elim o M fun j ↦ @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
        (ρ ⟨m, hm⟩, j) M) ∘ (fun w ↦ adwStepChoice tie E bid w (ρ ⟨m, hm⟩) (adwLeftoverOf B bid M))
      from funext fun w ↦ by
        simp only [adwStep_def, Function.comp_apply]
        cases adwStepChoice tie E bid w (ρ ⟨m, hm⟩) (adwLeftoverOf B bid M) <;> rfl]
    exact hc.comp _
/-- Discrete measurability of the final matching `adwMatching`. -/
theorem isDiscreteMeasurable_adwMatching : IsDiscreteMeasurable (fun w : A → ℝ ↦
    adwMatching tie E bid B ρ w) := by exact isDiscreteMeasurable_adwMatchingAt tie E bid B ρ _
private lemma isDiscreteMeasurable_adwFeasibleMatching :
    IsDiscreteMeasurable (fun w : A → ℝ ↦ adwFeasibleMatching tie E bid B ρ w) := by
  have hpi : IsDiscreteMeasurable (fun (w : A → ℝ) (s : Fin (Fintype.card Q)) ↦
      adwMatchingAt tie E bid B ρ w s.val) := by
    rw [isDiscreteMeasurable_iff]; intro g
    rw [show {w | (fun s : Fin (Fintype.card Q) ↦ adwMatchingAt tie E bid B ρ w s.val) = g} =
      ⋂ s, {w | adwMatchingAt tie E bid B ρ w s.val = g s} by ext w; simp [funext_iff]]
    exact MeasurableSet.iInter fun s ↦ isDiscreteMeasurable_iff.mp
      (isDiscreteMeasurable_adwMatchingAt tie E bid B ρ s.val) (g s)
  exact (hpi.prodMk (isDiscreteMeasurable_adwMatching tie E bid B ρ)).comp
    (fun p : (Fin (Fintype.card Q) → Finset (Q × A)) × Finset (Q × A) ↦
      p.2.filter fun e : Q × A ↦ bid e.1 e.2 ≤ adwLeftoverOf B bid (p.1 (ρ.symm e.1)) e.2)
/-- `adwFeasibleMatching` satisfies `IsOnlineAdwordsAlg`. -/
theorem isOnlineAdwordsAlg_adwFeasibleMatching : IsOnlineAdwordsAlg (fun (w : A → ℝ)
    (E' : Set (Q × A)) bid' B' ρ' ↦ adwFeasibleMatching tie E' bid' B' ρ' w) := by
  rw [isOnlineAdwordsAlg_iff]
  refine ⟨fun w E' bid' B' ρ' _ ↦ isFeasibleAdwordsMatching_adwFeasibleMatching tie E' bid' B' ρ' w,
    fun w E₁ E₂ bid₁ bid₂ B' ρ₁ ρ₂ t₀ hagree t ht j ↦ ?_, fun E' bid' B' ρ' i j ↦ ?_⟩
  · rw [mem_adwFeasibleMatching_iff, mem_adwFeasibleMatching_iff, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    obtain ⟨_, hL⟩ := adwMatchingAt_and_leftoverAt_prefix_eq tie B' w hagree ht.le
    have hmem := adwMatching_prefix_causal tie B' w t₀ hagree t ht j
    refine ⟨fun ⟨hm, hfit⟩ ↦ ⟨hmem.mp hm, ?_⟩, fun ⟨hm, hfit⟩ ↦ ⟨hmem.mpr hm, ?_⟩⟩
    · rwa [← hL, ← (hagree t ht).2 j |>.2 ((isQueryMatching_iff.mp (isQueryMatching_adwMatching tie
        E₁ bid₁ B' ρ₁ w)).1 _ hm)]
    · rwa [hL, (hagree t ht).2 j |>.2 ((isQueryMatching_iff.mp (isQueryMatching_adwMatching tie E₁
        bid₁ B' ρ₁ w)).1 _ (hmem.mpr hm))]
  · let _ := Classical.decEq (Q × A); simpa [Function.comp_apply] using isDiscreteMeasurable_iff.mp
      ((isDiscreteMeasurable_adwFeasibleMatching tie E' bid' B' ρ').comp
        (fun M : Finset (Q × A) ↦ decide ((i, j) ∈ M))) true
/-- Bochner integrability of the feasible matching weight under `rankMeasure A`. -/
theorem integrable_adwordsWeight_adwFeasibleMatching : Integrable (fun w ↦
    (adwordsWeight bid (adwFeasibleMatching tie E bid B ρ w) : ℝ)) (rankMeasure A) := by
  exact integrable_of_discrete_finset (isDiscreteMeasurable_adwFeasibleMatching tie E bid B ρ) _
private lemma measurable_adwUtility (i : Q) : Measurable (fun w ↦ adwUtility tie E bid B ρ w i) :=
  (isDiscreteMeasurable_adwMatching tie E bid B ρ).measurable_real
    (F := fun M w ↦ adwUtilityOf bid w M i) fun _ ↦ Finset.measurable_sum _ fun j _ ↦ by
      split_ifs; exacts [measurable_const.mul (measurable_const.sub (measurable_rankPrice j)),
        measurable_const]
/-- Bochner integrability of `adwRealMoney` under `rankMeasure A`. -/
theorem integrable_adwRealMoney :
    Integrable (fun w ↦ (adwRealMoney tie E bid B ρ w : ℝ)) (rankMeasure A) := by
  exact integrable_of_discrete_finset (isDiscreteMeasurable_adwMatching tie E bid B ρ) _
/-- Bochner integrability of `adwFakeMoney` under `rankMeasure A`. -/
theorem integrable_adwFakeMoney :
    Integrable (fun w ↦ (adwFakeMoney tie E bid B ρ w : ℝ)) (rankMeasure A) := by
  exact integrable_of_discrete_finset (isDiscreteMeasurable_adwMatching tie E bid B ρ) _
/-- Bochner integrability of `adwUtility` under `rankMeasure A`. -/
theorem integrable_adwUtility (i : Q) :
    Integrable (fun w ↦ adwUtility tie E bid B ρ w i) (rankMeasure A) := by
  refine integrable_rankMeasure_of_ae_bound (measurable_adwUtility tie E bid B ρ i)
    (∑ j : A, (bid i j : ℝ)) (ae_rankMeasure_mem_Ioc.mono fun w hw ↦ ?_)
  rw [Real.norm_eq_abs, adwUtility_def, adwUtilityOf_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_); split_ifs
  · have h1 := one_sub_rankPrice_mem_Ico_of_mem_Ioc (hw j)
    have h2 : 1 - (Real.exp 1)⁻¹ ≤ 1 := by linarith [inv_nonneg.mpr (Real.exp_pos 1).le]
    rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2, h2]⟩)
  · simp
/-- Bochner integrability of `adwRevenue` under `rankMeasure A`. -/
theorem integrable_adwRevenue (j : A) :
    Integrable (fun w ↦ adwRevenue tie E bid B ρ w j) (rankMeasure A) := by
  refine (isDiscreteMeasurable_adwMatching tie E bid B ρ).integrable_uniformPi
    (F := fun M w ↦ adwRevenueOf bid w M j) (fun _ ↦ Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (measurable_rankPrice j)) ⟨∑ i : Q, (bid i j : ℝ), fun M w hw ↦ ?_⟩
  classical rw [adwRevenueOf_def, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (rankPrice_pos w j).le)]
  exact (Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _)
    (rankPrice_le_one_of_le_one (hw j).2)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ ↦ Nat.cast_nonneg _)
/-- Tie-breaking independence of `adwMatchingAt` whenever effective bids are injective per query. -/
theorem adwMatchingAt_congr_tie (tie₁ tie₂ : A → ℕ) {w : A → ℝ}
    (hinj : ∀ q : Q, InjOn (fun l : A ↦ (bid q l : ℝ) * (1 - rankPrice w l)) {l : A | (q, l) ∈ E})
    (t : ℕ) : adwMatchingAt tie₁ E bid B ρ w t = adwMatchingAt tie₂ E bid B ρ w t := by
  induction t with | zero => rfl | succ m ih =>
    by_cases hm : m < Fintype.card Q; swap; · simp [adwMatchingAt, hm, ih]
    simp only [adwMatchingAt, hm, ↓reduceDIte, ih, adwStep_def]; congr 1
    rw [adwStepChoice_def, adwStepChoice_def]
    rcases h1 : chooseBest tie₁ {l | (ρ ⟨m, hm⟩, l) ∈ E ∧ 0 < adwLeftoverOf B bid
        (adwMatchingAt tie₂ E bid B ρ w m) l}
        (fun l ↦ (bid (ρ ⟨m, hm⟩) l : ℝ) * (1 - rankPrice w l)) with _ | j
    exacts [(chooseBest_eq_none_iff.mpr (chooseBest_eq_none_iff.mp h1)).symm,
      (chooseBest_eq_some_of_forall_lt tie₂ (mem_of_chooseBest_eq_some h1) fun x hx hne ↦
        lt_of_le_of_ne (score_le_of_chooseBest_eq_some (k := x) h1 hx) fun h ↦
          hne (hinj _ hx.1 (mem_of_chooseBest_eq_some h1).1 h)).symm]
/-- Tie-breaking independence of `adwMatching` whenever effective bids are injective per query. -/
theorem adwMatching_congr_tie (tie₁ tie₂ : A → ℕ) {w : A → ℝ}
    (hinj : ∀ q : Q, InjOn (fun l : A ↦ (bid q l : ℝ) * (1 - rankPrice w l)) {l : A | (q, l) ∈ E}) :
    adwMatching tie₁ E bid B ρ w = adwMatching tie₂ E bid B ρ w := by
  exact adwMatchingAt_congr_tie E bid B ρ tie₁ tie₂ hinj (Fintype.card Q)
end AlgorithmProperties
section Additivity
variable {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (bid : Q → A → ℕ)
  (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q)
/-- Pointwise primal-dual accounting identity `W + W_f = ∑_i u_i + ∑_j r_j`. -/
theorem adwRealMoney_add_adwFakeMoney_eq (w : A → ℝ) :
    ((adwRealMoney tie E bid B ρ w : ℝ) + (adwFakeMoney tie E bid B ρ w : ℝ)) =
      (∑ i : Q, adwUtility tie E bid B ρ w i) + (∑ j : A, adwRevenue tie E bid B ρ w j) := by
  classical
  let M := adwMatching tie E bid B ρ w
  have hLHS :
      adwRealMoney tie E bid B ρ w + adwFakeMoney tie E bid B ρ w = adwordsWeight bid M := by
    rw [adwRealMoney_def, adwFakeMoney_def, adwRealMoneyOf_def, adwFakeMoneyOf_def,
      adwordsWeight_def, sum_queryMatching_eq_sum_fiber M bid, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [M]; omega
  have hUtil : (∑ i, adwUtility tie E bid B ρ w i) =
      ∑ e ∈ M, (bid e.1 e.2 : ℝ) * (1 - rankPrice w e.2) := by
    simp only [adwUtility_def, adwUtilityOf_def]; rw [Finset.sum_comm,
      sum_queryMatching_eq_sum_fiber M fun i j ↦ (bid i j : ℝ) * (1 - rankPrice w j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← show (Finset.univ.filter fun i : Q ↦ (i, j) ∈ M) = matchedQueriesFor M j by
      ext i; simp [mem_matchedQueriesFor], Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  rw [← Nat.cast_add, hLHS, adwordsWeight_def, hUtil, show (∑ j, adwRevenue tie E bid B ρ w j) =
    ∑ e ∈ M, (bid e.1 e.2 : ℝ) * rankPrice w e.2 from (sum_queryMatching_eq_sum_fiber M _).symm,
    ← Finset.sum_add_distrib]; push_cast; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Additivity Lemma**: expected `W + W_f` equals expected utilities plus
expected revenues. -/
theorem adw_additivity :
    ∫ w, ((adwRealMoney tie E bid B ρ w : ℝ) + (adwFakeMoney tie E bid B ρ w : ℝ)) ∂rankMeasure A =
      (∑ i : Q, ∫ w, adwUtility tie E bid B ρ w i ∂rankMeasure A) +
      (∑ j : A, ∫ w, adwRevenue tie E bid B ρ w j ∂rankMeasure A) := by
  rw [funext (adwRealMoney_add_adwFakeMoney_eq tie E bid B ρ), integral_add
    (integrable_finsetSum _ fun i _ ↦ integrable_adwUtility tie E bid B ρ i)
    (integrable_finsetSum _ fun j _ ↦ integrable_adwRevenue tie E bid B ρ j),
    integral_finsetSum _ fun i _ ↦ integrable_adwUtility tie E bid B ρ i,
    integral_finsetSum _ fun j _ ↦ integrable_adwRevenue tie E bid B ρ j]
end Additivity
section MultisetDefs
variable {A : Type*}
/-- Budget profile with advertiser `j` removed (`B' j = 0`), inducing run $\mathcal{R}_j$. -/
def adwBudgetWithout (B : A → ℕ) (j l : A) : ℕ := @ite ℕ (l = j) (Classical.propDecidable _) 0 (B l)
/-- In `adwBudgetWithout B j`, advertiser `j` has budget `0`. -/
@[simp] theorem adwBudgetWithout_self (B : A → ℕ) (j : A) : adwBudgetWithout B j j = 0 := by
  simp [adwBudgetWithout]
/-- In `adwBudgetWithout B j`, every advertiser `l ≠ j` retains budget `B l`. -/
@[simp] theorem adwBudgetWithout_of_ne (B : A → ℕ) {j l : A} (h : l ≠ j) :
    adwBudgetWithout B j l = B l := by simp [adwBudgetWithout, h]
/-- Multiset intersection `M₁ ∩ M₂` (coordinatewise minimum multiplicity). -/
def adwMultisetInter (M₁ M₂ : Multiset A) : Multiset A :=
  @Inter.inter (Multiset A) (@Multiset.instInter A (Classical.decEq A)) M₁ M₂
private lemma adwMultisetInter_mono_left {M₁ M₂ : Multiset A} (h : M₁ ≤ M₂) (F : Multiset A) :
    adwMultisetInter M₁ F ≤ adwMultisetInter M₂ F := by
  let _ := Classical.decEq A; rw [adwMultisetInter, adwMultisetInter]
  rw [Multiset.le_iff_count] at h ⊢; intro a; simp [min_le_min_right _ (h a)]
section WithFintypeMultiset
variable [Fintype A]
/-- Constructs a `Multiset A` containing `mult l` copies of each `l : A`. -/
def adwMultisetOf (mult : A → ℕ) : Multiset A :=
  Finset.univ.sum fun l ↦ Multiset.replicate (mult l) l
/-- Multiplicity of `a : A` in `adwMultisetOf mult` equals `mult a`. -/
theorem count_adwMultisetOf [DecidableEq A] (mult : A → ℕ) (a : A) :
    (adwMultisetOf mult).count a = mult a := by
  rw [adwMultisetOf, Multiset.count_sum']; simp [Multiset.count_replicate]
private lemma adwMultisetOf_le_iff {m₁ m₂ : A → ℕ} :
    adwMultisetOf m₁ ≤ adwMultisetOf m₂ ↔ ∀ a : A, m₁ a ≤ m₂ a := by
  classical rw [Multiset.le_iff_count]; simp [count_adwMultisetOf]
/-- Intersection of `adwMultisetOf` multisets takes coordinatewise minimum multiplicity. -/
theorem adwMultisetInter_adwMultisetOf (m₁ m₂ : A → ℕ) :
    adwMultisetInter (adwMultisetOf m₁) (adwMultisetOf m₂) =
      adwMultisetOf fun a ↦ min (m₁ a) (m₂ a) := by
  let _ := Classical.decEq A; rw [adwMultisetInter, Multiset.ext]; intro a
  rw [Multiset.count_inter, count_adwMultisetOf, count_adwMultisetOf, count_adwMultisetOf]
/-- Multiset $F_1$ of cheaper advertisers (`rankPrice w l < rankPrice w j`), `B l` copies each. -/
def adwCheaperMultiset (B : A → ℕ) (w : A → ℝ) (j : A) : Multiset A :=
  adwMultisetOf fun l ↦ @ite ℕ (rankPrice w l < rankPrice w j) (Classical.propDecidable _) (B l) 0
/-- Definitional unfolding of `adwCheaperMultiset`. -/
theorem adwCheaperMultiset_def (B : A → ℕ) (w : A → ℝ) (j : A) : adwCheaperMultiset B w j =
    adwMultisetOf fun l ↦ @ite ℕ (rankPrice w l < rankPrice w j) (Classical.propDecidable _)
      (B l) 0 := by rfl
/-- Multiset $F_2$ of pricier advertisers (`rankPrice w j < rankPrice w l`), `B l` copies each. -/
def adwPricierMultiset (B : A → ℕ) (w : A → ℝ) (j : A) : Multiset A :=
  adwMultisetOf fun l ↦ @ite ℕ (rankPrice w j < rankPrice w l) (Classical.propDecidable _) (B l) 0
end WithFintypeMultiset
end MultisetDefs
section RunsAndThreshold
variable {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (bid : Q → A → ℕ)
  (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q)
/-- Leftover budget vector in deleted-bidder run $\mathcal{R}_j$ after `t` queries. -/
def adwLeftoverWithoutAt (j : A) (w : A → ℝ) (t : ℕ) : A → ℕ :=
  adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w t
/-- Definitional unfolding of `adwLeftoverWithoutAt`. -/
theorem adwLeftoverWithoutAt_def (j : A) (w : A → ℝ) (t : ℕ) : adwLeftoverWithoutAt tie E bid B ρ j
    w t = adwLeftoverAt tie E bid (adwBudgetWithout B j) ρ w t := by rfl
/-- Query utility `u_i` in deleted-bidder run $\mathcal{R}_j$. -/
def adwUtilityWithout (j : A) (w : A → ℝ) (i : Q) : ℝ :=
  adwUtility tie E bid (adwBudgetWithout B j) ρ w i
/-- Definitional unfolding of `adwUtilityWithout`. -/
theorem adwUtilityWithout_def (j : A) (w : A → ℝ) (i : Q) : adwUtilityWithout tie E bid B ρ j w i =
    adwUtility tie E bid (adwBudgetWithout B j) ρ w i := by rfl
/-- In run $\mathcal{R}_j$, advertiser `j`'s leftover budget is `0` at every step `t`. -/
theorem adwLeftoverWithoutAt_self (j : A) (w : A → ℝ) (t : ℕ) :
    adwLeftoverWithoutAt tie E bid B ρ j w t j = 0 := by
  exact Nat.eq_zero_of_le_zero ((adwBudgetWithout_self B j) ▸ Nat.sub_le _ _)
/-- Multiset $T(t)$ of available advertiser copies in run $\mathcal{R}$ before step `t`. -/
def adwAvailMultiset (w : A → ℝ) (t : ℕ) : Multiset A :=
  adwMultisetOf (adwLeftoverAt tie E bid B ρ w t)
/-- Definitional unfolding of `adwAvailMultiset`. -/
theorem adwAvailMultiset_def (w : A → ℝ) (t : ℕ) :
    adwAvailMultiset tie E bid B ρ w t = adwMultisetOf (adwLeftoverAt tie E bid B ρ w t) := by rfl
/-- Multiset $T_j(t)$ of available advertiser copies in run $\mathcal{R}_j$ before step `t`. -/
def adwAvailMultisetWithout (j : A) (w : A → ℝ) (t : ℕ) : Multiset A :=
  adwMultisetOf (adwLeftoverWithoutAt tie E bid B ρ j w t)
/-- Definitional unfolding of `adwAvailMultisetWithout`. -/
theorem adwAvailMultisetWithout_def (j : A) (w : A → ℝ) (t : ℕ) : adwAvailMultisetWithout tie E bid
    B ρ j w t = adwMultisetOf (adwLeftoverWithoutAt tie E bid B ρ j w t) := by rfl
/-- Multiset $S(t)$ of available neighbor copies for query `i` in run $\mathcal{R}$. -/
def adwNeighborMultiset (w : A → ℝ) (t : ℕ) (i : Q) : Multiset A := adwMultisetOf fun l ↦
  @ite ℕ ((i, l) ∈ E) (Classical.propDecidable _) (adwLeftoverAt tie E bid B ρ w t l) 0
/-- Definitional unfolding of `adwNeighborMultiset`. -/
theorem adwNeighborMultiset_def (w : A → ℝ) (t : ℕ) (i : Q) : adwNeighborMultiset tie E bid B ρ w t
    i = adwMultisetOf fun l ↦ @ite ℕ ((i, l) ∈ E) (Classical.propDecidable _)
      (adwLeftoverAt tie E bid B ρ w t l) 0 := by rfl
/-- Multiset $S_j(t)$ of available neighbor copies for query `i` in run $\mathcal{R}_j$. -/
def adwNeighborMultisetWithout (j : A) (w : A → ℝ) (t : ℕ) (i : Q) : Multiset A := adwMultisetOf
  fun l ↦ @ite ℕ ((i, l) ∈ E ∧ l ≠ j) (Classical.propDecidable _)
    (adwLeftoverWithoutAt tie E bid B ρ j w t l) 0
/-- Definitional unfolding of `adwNeighborMultisetWithout`. -/
theorem adwNeighborMultisetWithout_def (j : A) (w : A → ℝ) (t : ℕ) (i : Q) :
    adwNeighborMultisetWithout tie E bid B ρ j w t i = adwMultisetOf fun l ↦
      @ite ℕ ((i, l) ∈ E ∧ l ≠ j) (Classical.propDecidable _)
        (adwLeftoverWithoutAt tie E bid B ρ j w t l) 0 := by rfl
variable {tie}
/-- **Unconditional leftover monotonicity**: leftover budget in $\mathcal{R}_j$ never exceeds
that in $\mathcal{R}$. -/
theorem adwLeftoverWithoutAt_le_adwLeftoverAt (htie : Function.Injective tie) (j : A) (w : A → ℝ)
    (t : ℕ) (l : A) :
    adwLeftoverWithoutAt tie E bid B ρ j w t l ≤ adwLeftoverAt tie E bid B ρ w t l := by
  induction t generalizing l with
  | zero => by_cases h : l = j <;> simp [adwLeftoverWithoutAt_def, h]
  | succ m ih =>
    by_cases hm : m < Fintype.card Q; swap
    · simpa [adwLeftoverWithoutAt_def, adwLeftoverAt_def, adwMatchingAt, hm] using ih l
    let t : Fin (Fintype.card Q) := ⟨m, hm⟩; let L := adwLeftoverAt tie E bid B ρ w m
    let L' := adwLeftoverWithoutAt tie E bid B ρ j w m
    have hsub : {a : A | (ρ t, a) ∈ E ∧ 0 < L' a} ⊆ {a : A | (ρ t, a) ∈ E ∧ 0 < L a} :=
      fun a ha ↦ ⟨ha.1, lt_of_lt_of_le ha.2 (ih a)⟩
    rcases hopt : adwStepChoice tie E bid w (ρ t) L with _ | r
    · have hnone : adwStepChoice tie E bid w (ρ t) L' = none := by
        rw [adwStepChoice_def, chooseBest_eq_none_iff] at hopt ⊢; exact fun a ha ↦ hopt a (hsub ha)
      rw [adwLeftoverWithoutAt_def, adwLeftoverAt_succ_none _ _ _ _ _ _ t hnone,
        adwLeftoverAt_succ_none _ _ _ _ _ _ t hopt]; exact ih l
    · by_cases hrA : r ∈ {a : A | (ρ t, a) ∈ E ∧ 0 < L' a}
      · have hopt' : adwStepChoice tie E bid w (ρ t) L' = some r := by
          rw [adwStepChoice_def] at hopt ⊢; exact chooseBest_subset_eq_some htie hsub hopt hrA
        by_cases hlr : l = r; swap
        · rw [adwLeftoverWithoutAt_def, adwLeftoverAt_succ_some_ne _ _ _ _ _ _ t hlr hopt',
            adwLeftoverAt_succ_some_ne _ _ _ _ _ _ t hlr hopt]; exact ih l
        subst hlr; rw [adwLeftoverWithoutAt_def, adwLeftoverAt_succ_some_self _ _ _ _ _ _ t hopt',
          adwLeftoverAt_succ_some_self _ _ _ _ _ _ t hopt]
        have hle := ih l; rw [adwLeftoverWithoutAt_def] at hle; dsimp only [t, L, L'] at *; omega
      · by_cases hlr : l = r; swap
        · rw [adwLeftoverAt_succ_some_ne _ _ _ _ _ _ t hlr hopt]
          exact (adwLeftoverAt_antitone _ _ _ _ _ _ (Nat.le_add_right m 1) l).trans (ih l)
        subst hlr; exact (Nat.eq_zero_of_le_zero ((adwLeftoverAt_antitone tie E bid
          (adwBudgetWithout B j) ρ w (Nat.le_add_right m 1) l).trans (Nat.eq_zero_of_not_pos
          fun hp ↦ hrA ⟨(mem_of_adwStepChoice_eq_some hopt).1, hp⟩).le)).le.trans (Nat.zero_le _)
/-- Unconditional multiset containment $T_j(t) \subseteq T(t)$. -/
theorem adwAvailMultisetWithout_le (htie : Function.Injective tie) (j : A) (w : A → ℝ) (t : ℕ) :
    adwAvailMultisetWithout tie E bid B ρ j w t ≤ adwAvailMultiset tie E bid B ρ w t := by
  exact adwMultisetOf_le_iff.mpr (adwLeftoverWithoutAt_le_adwLeftoverAt E bid B ρ htie j w t)
/-- Unconditional multiset containment $S_j(t) \subseteq S(t)$. -/
theorem adwNeighborMultisetWithout_le (htie : Function.Injective tie) (j : A) (w : A → ℝ) (t : ℕ)
    (i : Q) : adwNeighborMultisetWithout tie E bid B ρ j w t i ≤
      adwNeighborMultiset tie E bid B ρ w t i := by
  refine adwMultisetOf_le_iff.mpr fun l ↦ ?_; split_ifs with h1 h2 h2
  exacts [adwLeftoverWithoutAt_le_adwLeftoverAt E bid B ρ htie j w t l, absurd h1.1 h2,
    Nat.zero_le _, le_rfl]
/-- Unconditional multiset containment $T_j(t) \cap F_1 \subseteq T(t) \cap F_1$. -/
theorem adwAvailMultisetWithout_inter_cheaper_le (htie : Function.Injective tie) (j : A) (w : A → ℝ)
    (t : ℕ) : adwMultisetInter (adwAvailMultisetWithout tie E bid B ρ j w t)
      (adwCheaperMultiset B w j) ≤
      adwMultisetInter (adwAvailMultiset tie E bid B ρ w t) (adwCheaperMultiset B w j) := by
  exact adwMultisetInter_mono_left (adwAvailMultisetWithout_le E bid B ρ htie j w t) _
/-- Unconditional multiset containment $S_j(t) \cap F_1 \subseteq S(t) \cap F_1$. -/
theorem adwNeighborMultisetWithout_inter_cheaper_le (htie : Function.Injective tie) (j : A)
    (w : A → ℝ) (t : ℕ) (i : Q) :
    adwMultisetInter (adwNeighborMultisetWithout tie E bid B ρ j w t i) (adwCheaperMultiset B w j) ≤
      adwMultisetInter (adwNeighborMultiset tie E bid B ρ w t i) (adwCheaperMultiset B w j) := by
  exact adwMultisetInter_mono_left (adwNeighborMultisetWithout_le E bid B ρ htie j w t i) _
/-- Unconditional multiset containment $T_j(t) \cap F_2 \subseteq T(t) \cap F_2$. -/
theorem adwAvailMultisetWithout_inter_pricier_le (htie : Function.Injective tie) (j : A) (w : A → ℝ)
    (t : ℕ) : adwMultisetInter (adwAvailMultisetWithout tie E bid B ρ j w t)
      (adwPricierMultiset B w j) ≤
      adwMultisetInter (adwAvailMultiset tie E bid B ρ w t) (adwPricierMultiset B w j) := by
  exact adwMultisetInter_mono_left (adwAvailMultisetWithout_le E bid B ρ htie j w t) _
/-- Unconditional multiset containment $S_j(t) \cap F_2 \subseteq S(t) \cap F_2$. -/
theorem adwNeighborMultisetWithout_inter_pricier_le (htie : Function.Injective tie) (j : A)
    (w : A → ℝ) (t : ℕ) (i : Q) :
    adwMultisetInter (adwNeighborMultisetWithout tie E bid B ρ j w t i) (adwPricierMultiset B w j) ≤
      adwMultisetInter (adwNeighborMultiset tie E bid B ρ w t i) (adwPricierMultiset B w j) := by
  exact adwMultisetInter_mono_left (adwNeighborMultisetWithout_le E bid B ρ htie j w t i) _
variable (tie)
/-- Truncated threshold $u_e$ for `(i, j)`. -/
def adwTruncThreshold (j : A) (w : A → ℝ) (i : Q) : ℝ :=
  min (adwUtilityWithout tie E bid B ρ j w i) ((bid i j : ℝ) * (1 - (Real.exp 1)⁻¹))
/-- Definitional unfolding of `adwTruncThreshold`. -/
theorem adwTruncThreshold_def (j : A) (w : A → ℝ) (i : Q) : adwTruncThreshold tie E bid B ρ j w i =
    min (adwUtilityWithout tie E bid B ρ j w i) ((bid i j : ℝ) * (1 - (Real.exp 1)⁻¹)) := by rfl
/-- The truncated threshold $u_e$ is independent of coordinate `j` of `w`. -/
theorem adwTruncThreshold_mergeRankCoord (j : A) (x : ℝ) (wRest : {k : A // k ≠ j} → ℝ) (i : Q) :
    adwTruncThreshold tie E bid B ρ j (@mergeRankCoord A (Classical.decEq A) j x wRest) i =
      adwTruncThreshold tie E bid B ρ j (@mergeRankCoord A (Classical.decEq A) j 0 wRest) i := by
  classical
  let g := fun y : ℝ ↦ @mergeRankCoord A (Classical.decEq A) j y wRest
  have hg : ∀ {l : A}, l ≠ j → g x l = g 0 l := fun hne ↦ by
    dsimp [g]; convert (mergeRankCoord_of_ne hne x wRest).trans
      (mergeRankCoord_of_ne hne 0 wRest).symm
  have hMeq : ∀ t : ℕ, adwMatchingAt tie E bid (adwBudgetWithout B j) ρ (g x) t =
      adwMatchingAt tie E bid (adwBudgetWithout B j) ρ (g 0) t := fun t ↦ by
    induction t with | zero => rfl | succ m ih =>
      by_cases hm : m < Fintype.card Q; swap; · simp [adwMatchingAt, hm, ih]
      simp only [adwMatchingAt, hm, ↓reduceDIte] at ih ⊢; rw [ih, adwStep_def, adwStep_def]; congr 1
      rw [adwStepChoice_def, adwStepChoice_def]; refine chooseBest_congr tie (fun _ ↦ Iff.rfl)
        fun l hl ↦ ?_
      have hne : l ≠ j := fun hlj ↦ by
        subst hlj
        exact Nat.lt_irrefl 0 ((adwLeftoverWithoutAt_self tie E bid B ρ l (g 0) m) ▸ hl.2)
      simp [rankPrice_def, hg hne]
  change adwTruncThreshold tie E bid B ρ j (g x) i = adwTruncThreshold tie E bid B ρ j (g 0) i
  simp only [adwTruncThreshold_def, adwUtilityWithout_def, adwUtility_def, adwUtilityOf_def,
    adwMatching_def, hMeq (Fintype.card Q)]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  by_cases hlj : l = j; swap; · simp [rankPrice_def, hg hlj]
  subst hlj; rw [← adwMatching_def]; simp [show (i, l) ∉ adwMatching tie E bid
    (adwBudgetWithout B l) ρ (g 0) from fun hm ↦ by
    rw [← ρ.apply_symm_apply i, adwMatching_mem_iff] at hm
    exact Nat.lt_irrefl 0 ((adwLeftoverWithoutAt_self tie E bid B ρ l (g 0) (ρ.symm i).val) ▸
      (mem_of_adwStepChoice_eq_some hm).2)]
/-- Nonnegativity of `adwTruncThreshold` whenever `w l ≤ 1` for all `l : A`. -/
theorem adwTruncThreshold_nonneg (j : A) {w : A → ℝ} (hw : ∀ l : A, w l ≤ 1) (i : Q) :
    0 ≤ adwTruncThreshold tie E bid B ρ j w i := by
  exact le_min (adwUtility_nonneg tie E bid (adwBudgetWithout B j) ρ hw i) (mul_nonneg
    (Nat.cast_nonneg _) (sub_nonneg.mpr (inv_le_one_iff₀.mpr (Or.inr (Real.one_le_exp
      zero_le_one)))))
/-- Upper bound `adwTruncThreshold ≤ bid i j * (1 - e⁻¹)`. -/
theorem adwTruncThreshold_le_cap (j : A) (w : A → ℝ) (i : Q) : adwTruncThreshold tie E bid B ρ j w
    i ≤ (bid i j : ℝ) * (1 - (Real.exp 1)⁻¹) := by exact min_le_right _ _
/-- **Unconditional truncated threshold bound**: `u_e ≤ u_i` when `tie` is injective and `w ≤ 1`. -/
theorem adwTruncThreshold_le_adwUtility {tie : A → ℕ} (htie : Function.Injective tie) (j : A)
    {w : A → ℝ} (hw : ∀ l : A, w l ≤ 1) (i : Q) :
    adwTruncThreshold tie E bid B ρ j w i ≤ adwUtility tie E bid B ρ w i := by
  refine (min_le_left _ _).trans ?_; let t : Fin (Fintype.card Q) := ρ.symm i
  rw [← ρ.apply_symm_apply i]; rcases hopt' : adwStepChoice tie E bid w (ρ t)
    (adwLeftoverWithoutAt tie E bid B ρ j w t.val) with _ | l
  · rw [adwUtilityWithout_def, adwUtility_eq_of_chooseBest_none _ _ _ _ _ _ t hopt']
    exact adwUtility_nonneg tie E bid B ρ hw (ρ t)
  · have hmem' := mem_of_adwStepChoice_eq_some hopt'
    have hav : l ∈ {a : A | (ρ t, a) ∈ E ∧ 0 < adwLeftoverAt tie E bid B ρ w t.val a} := ⟨hmem'.1,
      lt_of_lt_of_le hmem'.2 (adwLeftoverWithoutAt_le_adwLeftoverAt E bid B ρ htie j w t.val l)⟩
    rcases hopt : adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) with _ | m
    · rw [adwStepChoice_def, chooseBest_eq_none_iff] at hopt; exact absurd hav (hopt l)
    · rw [adwUtilityWithout_def, adwUtility_eq_of_chooseBest_some _ _ _ _ _ _ t hopt',
        adwUtility_eq_of_chooseBest_some _ _ _ _ _ _ t hopt]
      rw [adwStepChoice_def] at hopt; exact score_le_of_chooseBest_eq_some hopt hav
/-- Measurability of `adwTruncThreshold` with respect to the rank vector `w`. -/
theorem measurable_adwTruncThreshold (j : A) (i : Q) :
    Measurable (fun w ↦ adwTruncThreshold tie E bid B ρ j w i) := by
  exact (measurable_adwUtility tie E bid (adwBudgetWithout B j) ρ i).min measurable_const
/-- Bochner integrability of `adwTruncThreshold` under `rankMeasure A`. -/
theorem integrable_adwTruncThreshold (j : A) (i : Q) :
    Integrable (fun w ↦ adwTruncThreshold tie E bid B ρ j w i) (rankMeasure A) := by
  refine integrable_rankMeasure_of_ae_bound (measurable_adwTruncThreshold tie E bid B ρ j i)
    (bid i j) (ae_rankMeasure_mem_Ioc.mono fun w hw ↦ ?_)
  rw [Real.norm_of_nonneg (adwTruncThreshold_nonneg tie E bid B ρ j (fun l ↦ (hw l).2) i)]
  exact (adwTruncThreshold_le_cap tie E bid B ρ j w i).trans (mul_le_of_le_one_right
    (Nat.cast_nonneg _) (by linarith [inv_nonneg.mpr (Real.exp_pos 1).le]))
end RunsAndThreshold
end Papers.arxiv_2107_10777
