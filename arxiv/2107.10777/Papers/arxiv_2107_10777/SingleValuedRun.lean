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
# Online Algorithm $\mathcal{A}_2$ for `SINGLE-VALUED`: Execution, Feasibility, and Decomposition

Formalization of the randomized online algorithm $\mathcal{A}_2$ for the
Single-Valued Adwords problem (`SINGLE-VALUED`) in `arXiv:2107.10777`, together with its
budget-obliviousness, online prefix causality, offline $b$-matching feasibility, discrete
measurability, `rankMeasure` integrability, and revenue-utility decomposition:

1. **Effective bids and budget-oblivious query step**: `svEffectiveBid`, `svStepChoice`,
   `isBudgetObliviousStep_svStepChoice`, `svStep`, `svMatching`, `svMatchingAt`, `svDegree`,
   `svWeight`, `svMatchingUtility`, `svMatchingRevenue`, `svUtility`, and `svRevenue`.
2. **Feasibility and online prefix causality**: `isOfflineBMatching_svMatching`,
   `isFeasibleAdwordsMatching_svMatching`, `svDegree_le`, `notMem_svMatchingAt_step`,
   `matchedQueriesFor_svStep_card`, and `svMatching_prefix_causal`.
3. **Discrete measurability and `rankMeasure` integrability**:
   `ae_rankMeasure_injective_svEffectiveBid`, `isDiscreteMeasurable_svMatching`,
   `integrable_svWeight`, `integrable_svUtility`, and `integrable_svRevenue`.
4. **Revenue-utility decomposition**:
   `svWeight_eq_sum_svUtility_add_sum_svRevenue` and
   `svExpectedWeight_eq_sum_svUtility_add_sum_svRevenue`.

## Main declarations

- `svEffectiveBid`, `ae_rankMeasure_injective_svEffectiveBid`, `svStepChoice`,
  `isBudgetObliviousStep_svStepChoice`, `svStep`, `svMatching`, `svMatchingAt`.
- `svDegree`, `svWeight`, `svMatchingUtility`, `svMatchingRevenue`, `svUtility`, `svRevenue`.
- `isOfflineBMatching_svMatching`, `isFeasibleAdwordsMatching_svMatching`, `svDegree_le`,
  `svMatching_prefix_causal`.
- `isDiscreteMeasurable_svMatching`, `integrable_svWeight`, `integrable_svUtility`,
  `integrable_svRevenue`.
- `svWeight_eq_sum_svUtility_add_sum_svRevenue`,
  `svExpectedWeight_eq_sum_svUtility_add_sum_svRevenue`.

## Source correspondence

- `\label{sec.Single-Adwords}`, `\label{sec.analysis}` (`Single-Valued.tex`,
  lines 2–26, 51–90, 106): `svEffectiveBid`, `ae_rankMeasure_injective_svEffectiveBid`,
  `svStepChoice`, `isBudgetObliviousStep_svStepChoice`, `svStep`, `svMatching`, `svMatchingAt`,
  `svDegree`, `svWeight`, `svUtility`, `svRevenue`, `isOfflineBMatching_svMatching`,
  `svMatching_prefix_causal`.
- `\label{lem.add-SINGLE}` (`Single-Valued.tex`, lines 29–38):
  `svWeight_eq_sum_svUtility_add_sum_svRevenue`,
  `svExpectedWeight_eq_sum_svUtility_add_sum_svRevenue`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Effective Bids and Algorithm $\mathcal{A}_2$ -/

section EffectiveBidAndChoice

variable {Q A : Type*}

/-- Effective bid `eb(j) = b_j * (1 - p_j)` offered by advertiser `j : A` under single-valued bids
`b : A → ℕ` and rank vector `w : A → ℝ` with price `p_j = rankPrice w j = exp (w j - 1)`. -/
def svEffectiveBid (b : A → ℕ) (w : A → ℝ) (j : A) : ℝ :=
  (b j : ℝ) * (1 - rankPrice w j)

/-- Definitional unfolding of `svEffectiveBid`. -/
theorem svEffectiveBid_def (b : A → ℕ) (w : A → ℝ) (j : A) :
    svEffectiveBid b w j = (b j : ℝ) * (1 - rankPrice w j) := by rfl

/-- When `w j ∈ (0, 1]`, the effective bid `svEffectiveBid b w j` lies in `[0, b j * (1 - e⁻¹)]`. -/
theorem svEffectiveBid_mem_Icc_of_mem_Ioc (b : A → ℕ) {w : A → ℝ} {j : A}
    (hw : w j ∈ Set.Ioc (0 : ℝ) 1) :
    svEffectiveBid b w j ∈ Set.Icc (0 : ℝ) ((b j : ℝ) * (1 - (Real.exp 1)⁻¹)) := by
  have hp := one_sub_rankPrice_mem_Ico_of_mem_Ioc hw
  rw [svEffectiveBid_def, Set.mem_Icc]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) hp.1,
    mul_le_mul_of_nonneg_left hp.2.le (Nat.cast_nonneg _)⟩

/-- Measurability of `ω ↦ svEffectiveBid b (w ω) j` for coordinatewise measurable `w`. -/
@[fun_prop]
theorem measurable_svEffectiveBid {Ω : Type*} [MeasurableSpace Ω] (b : A → ℕ)
    {w : Ω → A → ℝ} (hw : ∀ a : A, Measurable (fun ω ↦ w ω a)) (j : A) :
    Measurable (fun ω ↦ svEffectiveBid b (w ω) j) := by
  have h := (measurable_rankPrice j).comp (measurable_pi_iff.mpr hw)
  simp only [svEffectiveBid_def]
  exact measurable_const.mul (measurable_const.sub h)

/-- Under positive single-valued bids `∀ a, 0 < b a`, the effective bids `svEffectiveBid b w` are
almost surely pairwise distinct (`Function.Injective`) under `rankMeasure A`. -/
theorem ae_rankMeasure_injective_svEffectiveBid [Fintype A] {b : A → ℕ}
    (hb : ∀ a : A, 0 < b a) :
    ∀ᵐ w ∂rankMeasure A, Function.Injective (svEffectiveBid b w) := by
  filter_upwards [ae_rankMeasure_pairwise_pos_mul_one_sub_exp_ne (Q := Unit) (A := A)
    (fun _ a ↦ (b a : ℝ)) (fun _ a ↦ Nat.cast_pos.mpr (hb a))] with w hw
  intro a₁ a₂ heq
  by_contra hne
  exact hw () hne (by simpa only [svEffectiveBid_def] using heq)

/-- Single-query selection rule of Algorithm $\mathcal{A}_2$, choosing an available neighbor
`j ∈ neighbors` with `0 < rem j` maximizing `svEffectiveBid b w` under tie-breaker `tie`. -/
def svStepChoice [Fintype A] (tie b : A → ℕ) (w : A → ℝ) (neighbors : Set A) (rem : A → ℕ) :
    Option A :=
  chooseBest tie {j : A | j ∈ neighbors ∧ 0 < rem j} (svEffectiveBid b w)

/-- Definitional unfolding of `svStepChoice`. -/
theorem svStepChoice_def [Fintype A] (tie b : A → ℕ) (w : A → ℝ) (neighbors : Set A)
    (rem : A → ℕ) :
    svStepChoice tie b w neighbors rem =
      chooseBest tie {j : A | j ∈ neighbors ∧ 0 < rem j} (svEffectiveBid b w) := by rfl

/-- Algorithm $\mathcal{A}_2$'s per-query decision `svStepChoice` is budget-oblivious: it depends
on remaining capacities `rem` solely through positivity `0 < rem j`. -/
theorem isBudgetObliviousStep_svStepChoice [Fintype A] (tie b : A → ℕ) (w : A → ℝ)
    (neighbors : Set A) : IsBudgetObliviousStep (svStepChoice tie b w neighbors) := by
  rw [show svStepChoice tie b w neighbors =
      fun rem ↦ chooseBest tie {j : A | j ∈ neighbors ∧ 0 < rem j} (svEffectiveBid b w) from
    funext (svStepChoice_def tie b w neighbors)]
  exact isBudgetObliviousStep_chooseBest tie (· ∈ neighbors) (svEffectiveBid b w)

/-- One query-arrival update of the matching `M : Finset (Q × A)` in Algorithm $\mathcal{A}_2$
when query `i : Q` arrives. -/
def svStep [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ) (w : A → ℝ) (i : Q)
    (M : Finset (Q × A)) : Finset (Q × A) :=
  match svStepChoice tie b w {j : A | (i, j) ∈ E} (fun j ↦ k j - (matchedQueriesFor M j).card) with
  | none => M
  | some j =>
      @insert (Q × A) (Finset (Q × A))
        (@Finset.instInsert (Q × A) (Classical.decEq (Q × A))) (i, j) M

/-- Definitional unfolding of `svStep`. -/
theorem svStep_def [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ) (w : A → ℝ)
    (i : Q) (M : Finset (Q × A)) :
    svStep tie E b k w i M =
      match svStepChoice tie b w {j : A | (i, j) ∈ E}
          (fun j ↦ k j - (matchedQueriesFor M j).card) with
      | none => M
      | some j =>
          @insert (Q × A) (Finset (Q × A))
            (@Finset.instInsert (Q × A) (Classical.decEq (Q × A))) (i, j) M := by rfl

/-- Utility `u_i` accrued by query `i : Q` from an edge set `M : Finset (Q × A)`. -/
def svMatchingUtility [Fintype A] (b : A → ℕ) (w : A → ℝ) (M : Finset (Q × A)) (i : Q) : ℝ :=
  ∑ j : A, @ite ℝ ((i, j) ∈ M) (Classical.propDecidable _) (svEffectiveBid b w j) 0

/-- Definitional unfolding of `svMatchingUtility`. -/
theorem svMatchingUtility_def [Fintype A] (b : A → ℕ) (w : A → ℝ) (M : Finset (Q × A)) (i : Q) :
    svMatchingUtility b w M i =
      ∑ j : A, @ite ℝ ((i, j) ∈ M) (Classical.propDecidable _) (svEffectiveBid b w j) 0 := by rfl

/-- Revenue `r_j` accrued by advertiser `j : A` from an edge set `M : Finset (Q × A)`. -/
def svMatchingRevenue (b : A → ℕ) (w : A → ℝ) (M : Finset (Q × A)) (j : A) : ℝ :=
  ((matchedQueriesFor M j).card : ℝ) * ((b j : ℝ) * rankPrice w j)

/-- Definitional unfolding of `svMatchingRevenue`. -/
theorem svMatchingRevenue_def (b : A → ℕ) (w : A → ℝ) (M : Finset (Q × A)) (j : A) :
    svMatchingRevenue b w M j =
      ((matchedQueriesFor M j).card : ℝ) * ((b j : ℝ) * rankPrice w j) := by rfl

end EffectiveBidAndChoice

section RunDefinitions

variable {Q A : Type*} [Fintype Q] [Fintype A]
variable (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ) (w : A → ℝ)
  (ρ : Fin (Fintype.card Q) ≃ Q)

/-- Full matching `M` produced by Algorithm $\mathcal{A}_2$ processing queries in arrival order
`ρ : Fin (Fintype.card Q) ≃ Q`. -/
def svMatching : Finset (Q × A) :=
  Fin.foldl (Fintype.card Q) (fun M t ↦ svStep tie E b k w (ρ t) M) ∅

/-- Definitional unfolding of `svMatching`. -/
theorem svMatching_def :
    svMatching tie E b k w ρ =
      Fin.foldl (Fintype.card Q) (fun M t ↦ svStep tie E b k w (ρ t) M) ∅ := by rfl

/-- Prefix matching produced by Algorithm $\mathcal{A}_2$ just before arrival step `m : ℕ`. -/
def svMatchingAt : ℕ → Finset (Q × A)
  | 0 => ∅
  | m + 1 =>
      if hm : m < Fintype.card Q then
        svStep tie E b k w (ρ ⟨m, hm⟩) (svMatchingAt m)
      else
        svMatchingAt m

/-- At step `0`, the prefix matching `svMatchingAt` is empty. -/
@[simp, grind =]
theorem svMatchingAt_zero : svMatchingAt tie E b k w ρ 0 = ∅ := by rfl

/-- Transition step of `svMatchingAt` for arrival index `m < Fintype.card Q`. -/
@[simp]
theorem svMatchingAt_succ_of_lt {m : ℕ} (hm : m < Fintype.card Q) :
    svMatchingAt tie E b k w ρ (m + 1) =
      svStep tie E b k w (ρ ⟨m, hm⟩) (svMatchingAt tie E b k w ρ m) := by
  simp [svMatchingAt, hm]

/-- Stationarity of `svMatchingAt` once `Fintype.card Q ≤ m`. -/
@[simp]
theorem svMatchingAt_succ_of_ge {m : ℕ} (hm : Fintype.card Q ≤ m) :
    svMatchingAt tie E b k w ρ (m + 1) = svMatchingAt tie E b k w ρ m := by
  have hnot : ¬ m < Fintype.card Q := Nat.not_lt.mpr hm
  simp [svMatchingAt, hnot]

private lemma svMatchingAt_eq_finFoldl (m : ℕ) (hm : m ≤ Fintype.card Q) :
    svMatchingAt tie E b k w ρ m =
      Fin.foldl m (fun M (t : Fin m) ↦
        svStep tie E b k w (ρ ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩) M) ∅ := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hmLt : m < Fintype.card Q := hm
      rw [svMatchingAt_succ_of_lt tie E b k w ρ hmLt, Fin.foldl_succ_last, ih hmLt.le]
      rfl

/-- At `m = Fintype.card Q`, `svMatchingAt` coincides with the full output `svMatching`. -/
@[simp]
theorem svMatchingAt_card :
    svMatchingAt tie E b k w ρ (Fintype.card Q) = svMatching tie E b k w ρ := by
  rw [svMatchingAt_eq_finFoldl _ _ _ _ _ _ _ le_rfl, svMatching_def]

/-- Final degree `d_j` of advertiser `j : A` at the end of `svMatching`. -/
def svDegree (j : A) : ℕ :=
  (matchedQueriesFor (svMatching tie E b k w ρ) j).card

/-- Definitional unfolding of `svDegree`. -/
theorem svDegree_def (j : A) :
    svDegree tie E b k w ρ j = (matchedQueriesFor (svMatching tie E b k w ρ) j).card := by rfl

/-- Total single-valued weight `W` of the matching produced by `svMatching`. -/
def svWeight : ℕ :=
  singleValuedWeight b (svMatching tie E b k w ρ)

/-- Definitional unfolding of `svWeight`. -/
theorem svWeight_def :
    svWeight tie E b k w ρ = singleValuedWeight b (svMatching tie E b k w ρ) := by rfl

/-- Utility `u_i` of query `i : Q` in the run `svMatching`. -/
def svUtility (i : Q) : ℝ :=
  svMatchingUtility b w (svMatching tie E b k w ρ) i

/-- Definitional unfolding of `svUtility`. -/
theorem svUtility_def (i : Q) :
    svUtility tie E b k w ρ i = svMatchingUtility b w (svMatching tie E b k w ρ) i := by rfl

/-- Total revenue `r_j` accrued by advertiser `j : A` in the run `svMatching`. -/
def svRevenue (j : A) : ℝ :=
  svMatchingRevenue b w (svMatching tie E b k w ρ) j

/-- Definitional unfolding of `svRevenue`. -/
theorem svRevenue_def (j : A) :
    svRevenue tie E b k w ρ j = svMatchingRevenue b w (svMatching tie E b k w ρ) j := by rfl

end RunDefinitions

/-! ### Prefix Invariants, $b$-Matching Feasibility, and Online Causality -/

section PrefixAndFeasibility

variable {Q A : Type*}

private lemma svStep_subset [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ)
    (w : A → ℝ) (i : Q) (M : Finset (Q × A)) : M ⊆ svStep tie E b k w i M := by
  classical
  rw [svStep_def]
  cases svStepChoice tie b w {j : A | (i, j) ∈ E} (fun j ↦ k j - (matchedQueriesFor M j).card)
  · exact Finset.Subset.rfl
  · exact fun e he ↦ by convert Finset.mem_insert_of_mem he

private lemma matchedQueriesFor_insert_self {M : Finset (Q × A)} {i : Q} {j : A}
    (hNot : (i, j) ∉ M) :
    (matchedQueriesFor (@insert (Q × A) (Finset (Q × A))
        (@Finset.instInsert (Q × A) (Classical.decEq (Q × A))) (i, j) M) j).card =
      (matchedQueriesFor M j).card + 1 := by
  classical
  have hset : matchedQueriesFor (@insert (Q × A) (Finset (Q × A))
      (@Finset.instInsert (Q × A) (Classical.decEq (Q × A))) (i, j) M) j =
      insert i (matchedQueriesFor M j) := by
    ext q
    simp only [mem_matchedQueriesFor]
    rw [@Finset.mem_insert, Finset.mem_insert]
    simp [Prod.mk.injEq]
  rw [hset, Finset.card_insert_of_notMem (by rwa [mem_matchedQueriesFor])]

private lemma matchedQueriesFor_insert_of_ne {M : Finset (Q × A)} {i : Q} {j l : A}
    (hlj : l ≠ j) :
    matchedQueriesFor (@insert (Q × A) (Finset (Q × A))
        (@Finset.instInsert (Q × A) (Classical.decEq (Q × A))) (i, j) M) l =
      matchedQueriesFor M l := by
  ext q
  simp only [mem_matchedQueriesFor]
  rw [@Finset.mem_insert]
  simp [Prod.mk.injEq, hlj]

/-- Single-step degree evolution under `svStep` when query `i` has not yet been matched in `M`. -/
theorem matchedQueriesFor_svStep_card [Fintype A] (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ)
    (w : A → ℝ) (i : Q) (M : Finset (Q × A)) (hNot : ∀ j' : A, (i, j') ∉ M) (l : A) :
    (matchedQueriesFor M l).card ≤ (matchedQueriesFor (svStep tie E b k w i M) l).card ∧
      (matchedQueriesFor (svStep tie E b k w i M) l).card ≤ (matchedQueriesFor M l).card + 1 ∧
      (svStepChoice tie b w {a : A | (i, a) ∈ E}
        (fun a ↦ k a - (matchedQueriesFor M a).card) = some l →
        (matchedQueriesFor (svStep tie E b k w i M) l).card = (matchedQueriesFor M l).card + 1) ∧
      (svStepChoice tie b w {a : A | (i, a) ∈ E}
        (fun a ↦ k a - (matchedQueriesFor M a).card) ≠ some l →
        (matchedQueriesFor (svStep tie E b k w i M) l).card = (matchedQueriesFor M l).card) := by
  rw [svStep_def]
  cases h : svStepChoice tie b w {a : A | (i, a) ∈ E}
      (fun a ↦ k a - (matchedQueriesFor M a).card) with
  | none => exact ⟨le_rfl, Nat.le_succ _, fun h1 ↦ by simp at h1, fun _ ↦ rfl⟩
  | some a =>
      by_cases hal : l = a
      · subst hal
        rw [matchedQueriesFor_insert_self (hNot l)]
        exact ⟨Nat.le_succ _, le_rfl, fun _ ↦ rfl, fun hn ↦ absurd rfl hn⟩
      · rw [matchedQueriesFor_insert_of_ne hal]
        exact ⟨le_rfl, Nat.le_succ _, fun heq ↦ absurd (Option.some.inj heq).symm hal,
          fun _ ↦ rfl⟩

section FiniteRun

variable [Fintype Q] [Fintype A]
variable (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ) (w : A → ℝ)
  (ρ : Fin (Fintype.card Q) ≃ Q)

private lemma svMatchingAt_invariant (m : ℕ) :
    IsOfflineBMatching E k (svMatchingAt tie E b k w ρ m) ∧
      ∀ e ∈ svMatchingAt tie E b k w ρ m, (ρ.symm e.1).val < m := by
  classical
  induction m with
  | zero =>
      exact ⟨isOfflineBMatching_iff.mpr ⟨isQueryMatching_empty E, fun _ ↦ by simp⟩,
        fun _ he ↦ by simp at he⟩
  | succ m ih =>
      by_cases hm : m < Fintype.card Q
      · rw [svMatchingAt_succ_of_lt tie E b k w ρ hm, svStep_def]
        let M := svMatchingAt tie E b k w ρ m
        cases hch : svStepChoice tie b w {j : A | (ρ ⟨m, hm⟩, j) ∈ E}
            (fun j ↦ k j - (matchedQueriesFor M j).card) with
        | none => exact ⟨ih.1, fun e he ↦ Nat.lt_succ_of_lt (ih.2 e he)⟩
        | some j =>
            rw [svStepChoice_def] at hch
            have hjM := mem_of_chooseBest_eq_some hch
            have hNS : ∀ j', (ρ ⟨m, hm⟩, j') ∉ M := fun _ h ↦
              Nat.lt_irrefl m (by simpa using ih.2 _ h)
            have hQM := isQueryMatching_iff.mp (isOfflineBMatching_iff.mp ih.1).1
            refine ⟨isOfflineBMatching_iff.mpr
              ⟨isQueryMatching_iff.mpr ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩,
                fun l ↦ ?_⟩, fun e he ↦ ?_⟩
            · rw [@Finset.mem_insert] at he
              rcases he with rfl | h <;> [exact hjM.1; exact hQM.1 e h]
            · rw [@Finset.mem_insert] at he₁ he₂
              rcases he₁ with rfl | h₁ <;> rcases he₂ with rfl | h₂
              · rfl
              · exact absurd (by convert h₂ : (ρ ⟨m, hm⟩, e₂.2) ∈ M) (hNS e₂.2)
              · exact absurd (by convert h₁; exact heq.symm : (ρ ⟨m, hm⟩, e₁.2) ∈ M) (hNS e₁.2)
              · exact hQM.2 e₁ h₁ e₂ h₂ heq
            · by_cases hlj : l = j
              · subst hlj
                rw [matchedQueriesFor_insert_self (hNS l)]
                exact Nat.lt_of_sub_pos hjM.2
              · rw [matchedQueriesFor_insert_of_ne hlj]
                exact (isOfflineBMatching_iff.mp ih.1).2 l
            · rw [@Finset.mem_insert] at he
              rcases he with rfl | h <;> [simp; exact Nat.lt_succ_of_lt (ih.2 e h)]
      · rw [svMatchingAt_succ_of_ge tie E b k w ρ (Nat.le_of_not_lt hm)]
        exact ⟨ih.1, fun e h ↦ Nat.lt_succ_of_lt (ih.2 e h)⟩

/-- Query `ρ ⟨m, hm⟩` has no incident edges in the prefix matching `svMatchingAt ... m`. -/
theorem notMem_svMatchingAt_step (m : ℕ) (hm : m < Fintype.card Q) (j : A) :
    (ρ ⟨m, hm⟩, j) ∉ svMatchingAt tie E b k w ρ m := by
  intro hmem
  exact Nat.lt_irrefl m (by simpa using (svMatchingAt_invariant tie E b k w ρ m).2 _ hmem)

/-- Monotonicity of `svMatchingAt` in the arrival step index. -/
theorem svMatchingAt_subset_of_le {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    svMatchingAt tie E b k w ρ m₁ ⊆ svMatchingAt tie E b k w ρ m₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
      rename_i m _
      by_cases hm : m < Fintype.card Q
      · rw [svMatchingAt_succ_of_lt tie E b k w ρ hm]
        exact ih.trans (svStep_subset _ _ _ _ _ _ _)
      · rw [svMatchingAt_succ_of_ge tie E b k w ρ (Nat.le_of_not_lt hm)]
        exact ih

/-- Every prefix matching `svMatchingAt ... m` for `m ≤ Fintype.card Q` is contained in
`svMatching`. -/
theorem svMatchingAt_subset_svMatching {m : ℕ} (hm : m ≤ Fintype.card Q) :
    svMatchingAt tie E b k w ρ m ⊆ svMatching tie E b k w ρ := by
  rw [← svMatchingAt_card tie E b k w ρ]
  exact svMatchingAt_subset_of_le tie E b k w ρ hm

/-- Algorithm $\mathcal{A}_2$ always produces a feasible offline $b$-matching in `E` with
advertiser capacities `k`. -/
theorem isOfflineBMatching_svMatching : IsOfflineBMatching E k (svMatching tie E b k w ρ) := by
  rw [← svMatchingAt_card tie E b k w ρ]
  exact (svMatchingAt_invariant tie E b k w ρ (Fintype.card Q)).1

/-- Viewed as a `GENERAL` Adwords instance with query-independent bids `b j` and budgets
`k j * b j`, `svMatching` is always a budget-feasible Adwords matching. -/
theorem isFeasibleAdwordsMatching_svMatching :
    IsFeasibleAdwordsMatching E (fun _ j ↦ b j) (fun j ↦ k j * b j)
      (svMatching tie E b k w ρ) := by
  have hB := isOfflineBMatching_iff.mp (isOfflineBMatching_svMatching tie E b k w ρ)
  refine isFeasibleAdwordsMatching_iff.mpr ⟨hB.1, fun j ↦ ?_⟩
  rw [Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right (b j) (hB.2 j)

/-- At any arrival step `m`, advertiser `j`'s degree in `svMatchingAt ... m` is at most `k j`. -/
theorem svMatchingAt_degree_le (m : ℕ) (j : A) :
    (matchedQueriesFor (svMatchingAt tie E b k w ρ m) j).card ≤ k j := by
  exact (isOfflineBMatching_iff.mp (svMatchingAt_invariant tie E b k w ρ m).1).2 j

/-- Advertiser `j`'s final degree `svDegree` never exceeds its capacity `k j`. -/
theorem svDegree_le (j : A) : svDegree tie E b k w ρ j ≤ k j := by
  rw [svDegree_def]
  exact (isOfflineBMatching_iff.mp (isOfflineBMatching_svMatching tie E b k w ρ)).2 j

/-- An edge incident to `ρ t` belongs to `svMatching` if and only if it belongs to the prefix
matching `svMatchingAt ... (t.val + 1)` right after step `t`. -/
theorem mem_svMatching_iff_mem_svMatchingAt_succ (t : Fin (Fintype.card Q)) (j : A) :
    (ρ t, j) ∈ svMatching tie E b k w ρ ↔
      (ρ t, j) ∈ svMatchingAt tie E b k w ρ (t.val + 1) := by
  classical
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ svMatchingAt_subset_svMatching tie E b k w ρ t.isLt hmem⟩
  rw [← svMatchingAt_card] at hmem
  suffices h : ∀ n, t.val + 1 ≤ n → (ρ t, j) ∈ svMatchingAt tie E b k w ρ n →
      (ρ t, j) ∈ svMatchingAt tie E b k w ρ (t.val + 1) from h _ t.isLt hmem
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
      intro hmle hm'
      rcases Nat.eq_or_lt_of_le hmle with heq | hlt
      · rw [show m + 1 = t.val + 1 from heq.symm] at hm'
        exact hm'
      · apply ih (Nat.lt_succ_iff.mp hlt)
        by_cases hm : m < Fintype.card Q
        · rw [svMatchingAt_succ_of_lt tie E b k w ρ hm, svStep_def] at hm'
          cases hch : svStepChoice tie b w {a : A | (ρ ⟨m, hm⟩, a) ∈ E}
              (fun a ↦ k a - (matchedQueriesFor (svMatchingAt tie E b k w ρ m) a).card) with
          | none => simpa [hch] using hm'
          | some a =>
              simp only [hch] at hm'
              rw [@Finset.mem_insert] at hm'
              rcases hm' with heq | hprev
              · have : t.val = m := congrArg Fin.val (ρ.injective (Prod.mk.inj heq).1)
                omega
              · exact hprev
        · rwa [svMatchingAt_succ_of_ge tie E b k w ρ (Nat.le_of_not_lt hm)] at hm'

end FiniteRun

/-- Online prefix causality for Algorithm $\mathcal{A}_2$: if two graphs `E₁, E₂` and arrival
orders `ρ₁, ρ₂` agree on all queries arriving before step `m`, then `svMatchingAt` agrees up to `m`
and `svMatching` makes identical matching decisions on those first `m` queries. -/
theorem svMatching_prefix_causal [Fintype Q] [Fintype A] (tie : A → ℕ) (b k : A → ℕ) (w : A → ℝ)
    {E₁ E₂ : Set (Q × A)} {ρ₁ ρ₂ : Fin (Fintype.card Q) ≃ Q} (m : ℕ)
    (hpref : ∀ t : Fin (Fintype.card Q), t.val < m →
      ρ₁ t = ρ₂ t ∧ ∀ j : A, ((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂)) :
    (∀ s : ℕ, s ≤ m → svMatchingAt tie E₁ b k w ρ₁ s = svMatchingAt tie E₂ b k w ρ₂ s) ∧
      ∀ t : Fin (Fintype.card Q), t.val < m → ∀ j : A,
        ((ρ₁ t, j) ∈ svMatching tie E₁ b k w ρ₁ ↔ (ρ₂ t, j) ∈ svMatching tie E₂ b k w ρ₂) := by
  have hat : ∀ s, s ≤ m → svMatchingAt tie E₁ b k w ρ₁ s = svMatchingAt tie E₂ b k w ρ₂ s := by
    intro s hs
    induction s with
    | zero => simp
    | succ s ih =>
        by_cases hc : s < Fintype.card Q
        · have hslt : s < m := hs
          obtain ⟨hρ, hE⟩ := hpref ⟨s, hc⟩ hslt
          rw [svMatchingAt_succ_of_lt tie E₁ b k w ρ₁ hc,
            svMatchingAt_succ_of_lt tie E₂ b k w ρ₂ hc, ih hslt.le, svStep_def, svStep_def, ← hρ]
          have hchoice :
              svStepChoice tie b w {j : A | (ρ₁ ⟨s, hc⟩, j) ∈ E₁}
                  (fun j ↦ k j - (matchedQueriesFor (svMatchingAt tie E₂ b k w ρ₂ s) j).card) =
                svStepChoice tie b w {j : A | (ρ₁ ⟨s, hc⟩, j) ∈ E₂}
                  (fun j ↦ k j - (matchedQueriesFor (svMatchingAt tie E₂ b k w ρ₂ s) j).card) := by
            rw [svStepChoice_def, svStepChoice_def]
            exact chooseBest_congr tie (fun j ↦ by
              simp only [Set.mem_ofPred_eq]
              exact and_congr_left fun _ ↦ by simpa [hρ] using hE j) fun _ _ ↦ rfl
          rw [hchoice]
        · rw [svMatchingAt_succ_of_ge tie E₁ b k w ρ₁ (Nat.le_of_not_lt hc),
            svMatchingAt_succ_of_ge tie E₂ b k w ρ₂ (Nat.le_of_not_lt hc),
            ih (Nat.le_of_succ_le hs)]
  exact ⟨hat, fun t ht j ↦ by
    rw [mem_svMatching_iff_mem_svMatchingAt_succ, mem_svMatching_iff_mem_svMatchingAt_succ,
      hat (t.val + 1) ht, (hpref t ht).1]⟩

end PrefixAndFeasibility

/-! ### Utility, Revenue, Discrete Measurability, and Integrability -/

section MatchingValues

variable {Q A : Type*} [Fintype A]

/-- If `M` is a query matching containing `(i, j)`, then `svMatchingUtility b w M i` equals
`svEffectiveBid b w j`. -/
theorem svMatchingUtility_eq_of_mem {E : Set (Q × A)} (b : A → ℕ) (w : A → ℝ)
    {M : Finset (Q × A)} (hM : IsQueryMatching E M) {i : Q} {j : A} (hij : (i, j) ∈ M) :
    svMatchingUtility b w M i = svEffectiveBid b w j := by
  classical
  have hM' := isQueryMatching_iff.mp hM
  rw [svMatchingUtility_def, Finset.sum_eq_single j]
  · simp [hij]
  · intro l _ hlj
    have hnot : (i, l) ∉ M := fun hmem ↦ hlj (Prod.mk.inj (hM'.2 (i, l) hmem (i, j) hij rfl)).2
    simp [hnot]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- If query `i` has no incident edge in `M`, then `svMatchingUtility b w M i = 0`. -/
theorem svMatchingUtility_eq_zero_of_forall_not_mem (b : A → ℕ) (w : A → ℝ)
    {M : Finset (Q × A)} {i : Q} (h : ∀ j : A, (i, j) ∉ M) :
    svMatchingUtility b w M i = 0 := by
  classical
  rw [svMatchingUtility_def]
  exact Finset.sum_eq_zero fun j _ ↦ by simp [h j]

/-- `svMatchingUtility b w M i` is nonnegative whenever `∀ j, w j ≤ 1`. -/
theorem svMatchingUtility_nonneg (b : A → ℕ) {w : A → ℝ} (hw : ∀ j, w j ≤ 1)
    (M : Finset (Q × A)) (i : Q) : 0 ≤ svMatchingUtility b w M i := by
  classical
  rw [svMatchingUtility_def]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · rw [svEffectiveBid_def]
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (rankPrice_le_one_of_le_one (hw j)))
  · exact le_rfl

/-- Query utility `svUtility` is nonnegative whenever `∀ j, w j ≤ 1`. -/
theorem svUtility_nonneg [Fintype Q] (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ)
    {w : A → ℝ} (hw : ∀ j, w j ≤ 1) (ρ : Fin (Fintype.card Q) ≃ Q) (i : Q) :
    0 ≤ svUtility tie E b k w ρ i := by
  rw [svUtility_def]
  exact svMatchingUtility_nonneg b hw _ i

/-- Advertiser revenue `svRevenue` is always nonnegative. -/
theorem svRevenue_nonneg [Fintype Q] (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ)
    (w : A → ℝ) (ρ : Fin (Fintype.card Q) ≃ Q) (j : A) : 0 ≤ svRevenue tie E b k w ρ j := by
  rw [svRevenue_def, svMatchingRevenue_def]
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (rankPrice_pos w j).le)

end MatchingValues

section MeasurabilityAndIntegrability

private lemma norm_svEffectiveBid_le_of_mem_Ioc {A : Type*} (b : A → ℕ) {w : A → ℝ}
    (hw : ∀ a, w a ∈ Set.Ioc (0 : ℝ) 1) (j : A) : ‖svEffectiveBid b w j‖ ≤ (b j : ℝ) := by
  rw [svEffectiveBid_def, Real.norm_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (one_sub_rankPrice_mem_Ico_of_mem_Ioc (hw j)).1)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [rankPrice_pos w j])

/-- Discrete-measurability of `svMatching` for any coordinatewise measurable `w : Ω → A → ℝ`. -/
theorem isDiscreteMeasurable_svMatching_of_measurable {Q A Ω : Type*} [Fintype Q] [Fintype A]
    [MeasurableSpace Ω] (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ) {w : Ω → A → ℝ}
    (hw : ∀ a, Measurable (fun ω ↦ w ω a)) (ρ : Fin (Fintype.card Q) ≃ Q) :
    IsDiscreteMeasurable (fun ω ↦ svMatching tie E b k (w ω) ρ) := by
  classical
  rw [show (fun ω ↦ svMatching tie E b k (w ω) ρ) =
      fun ω ↦ Fin.foldl (Fintype.card Q) (fun M t ↦ svStep tie E b k (w ω) (ρ t) M) ∅ from
    funext fun ω ↦ svMatching_def tie E b k (w ω) ρ]
  refine IsDiscreteMeasurable.finFoldl (Fintype.card Q) _ ∅ fun t M ↦ ?_
  have hch : IsDiscreteMeasurable (fun ω ↦ svStepChoice tie b (w ω) {j : A | (ρ t, j) ∈ E}
      (fun j ↦ k j - (matchedQueriesFor M j).card)) := by
    rw [show (fun ω ↦ svStepChoice tie b (w ω) {j : A | (ρ t, j) ∈ E}
        (fun j ↦ k j - (matchedQueriesFor M j).card)) =
      fun ω ↦ chooseBest tie {j : A | (ρ t, j) ∈ E ∧ 0 < k j - (matchedQueriesFor M j).card}
        (svEffectiveBid b (w ω)) from funext fun ω ↦ svStepChoice_def _ _ _ _ _]
    exact IsDiscreteMeasurable.chooseBest (A := A) (α := Unit) tie (IsDiscreteMeasurable.const ())
      (fun _ ↦ {j : A | (ρ t, j) ∈ E ∧ 0 < k j - (matchedQueriesFor M j).card})
      (fun _ ω j ↦ svEffectiveBid b (w ω) j) fun _ j ↦ measurable_svEffectiveBid b hw j
  let upd : Option A → Finset (Q × A) := fun o ↦ match o with
    | none => M
    | some j =>
        @insert (Q × A) (Finset (Q × A))
          (@Finset.instInsert (Q × A) (Classical.decEq (Q × A))) (ρ t, j) M
  rw [show (fun ω ↦ svStep tie E b k (w ω) (ρ t) M) =
      upd ∘ fun ω ↦ svStepChoice tie b (w ω) {j : A | (ρ t, j) ∈ E}
        (fun j ↦ k j - (matchedQueriesFor M j).card) from
    funext fun ω ↦ svStep_def tie E b k (w ω) (ρ t) M]
  exact hch.comp upd

/-- Discrete-measurability of `w ↦ svMatching tie E b k w ρ` on `A → ℝ`. -/
theorem isDiscreteMeasurable_svMatching {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ)
    (E : Set (Q × A)) (b k : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) :
    IsDiscreteMeasurable (fun w : A → ℝ ↦ svMatching tie E b k w ρ) := by
  exact isDiscreteMeasurable_svMatching_of_measurable tie E b k (fun a ↦ measurable_pi_apply a) ρ

/-- Any discrete-measurable matching map yields an integrable `svMatchingUtility` under
`rankMeasure A`. -/
theorem integrable_svMatchingUtility_rankMeasure {Q A : Type*} [Finite Q] [Fintype A]
    {g : (A → ℝ) → Finset (Q × A)} (hg : IsDiscreteMeasurable g) (b : A → ℕ) (i : Q) :
    Integrable (fun w ↦ svMatchingUtility b w (g w) i) (rankMeasure A) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  refine hg.integrable_uniformPi (F := fun M w ↦ svMatchingUtility b w M i) (fun M ↦ ?_)
    ⟨∑ j : A, (b j : ℝ), fun M w hw ↦ ?_⟩
  · simp_rw [svMatchingUtility_def]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    split_ifs <;> [exact measurable_svEffectiveBid b (fun a ↦ measurable_pi_apply a) j;
      exact measurable_const]
  · rw [svMatchingUtility_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    split_ifs <;> [exact norm_svEffectiveBid_le_of_mem_Ioc b hw j; simp]

/-- Any discrete-measurable matching map yields an integrable `svMatchingRevenue` under
`rankMeasure A`. -/
theorem integrable_svMatchingRevenue_rankMeasure {Q A : Type*} [Finite Q] [Fintype A]
    {g : (A → ℝ) → Finset (Q × A)} (hg : IsDiscreteMeasurable g) (b : A → ℕ) (j : A) :
    Integrable (fun w ↦ svMatchingRevenue b w (g w) j) (rankMeasure A) := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  refine hg.integrable_uniformPi (F := fun M w ↦ svMatchingRevenue b w M j) (fun M ↦ ?_)
    ⟨(Fintype.card Q : ℝ) * (b j : ℝ), fun M w hw ↦ ?_⟩
  · simp_rw [svMatchingRevenue_def]
    exact measurable_const.mul (measurable_const.mul (measurable_rankPrice j))
  · rw [svMatchingRevenue_def, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (rankPrice_pos w j).le))]
    exact mul_le_mul (Nat.cast_le.mpr (Finset.card_le_univ _)) (mul_le_of_le_one_right
      (Nat.cast_nonneg _) (rankPrice_le_one_of_le_one (hw j).2))
      (mul_nonneg (Nat.cast_nonneg _) (rankPrice_pos w j).le) (Nat.cast_nonneg _)

section RunIntegrable

variable {Q A : Type*} [Fintype Q] [Fintype A]
variable (tie : A → ℕ) (E : Set (Q × A)) (b k : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q)

/-- Total weight `(svWeight ... w ρ : ℝ)` is Bochner integrable under `rankMeasure A`. -/
theorem integrable_svWeight :
    Integrable (fun w ↦ (svWeight tie E b k w ρ : ℝ)) (rankMeasure A) := by
  classical
  simp_rw [svWeight_def]
  refine (isDiscreteMeasurable_svMatching tie E b k ρ).integrable_uniformPi
    (F := fun M _ ↦ (singleValuedWeight b M : ℝ)) (fun _ ↦ measurable_const)
    ⟨∑ e : Q × A, (b e.2 : ℝ), fun M _ _ ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), singleValuedWeight_def, Nat.cast_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M)
    fun _ _ _ ↦ Nat.cast_nonneg _

/-- Query utility `svUtility ... w ρ i` is Bochner integrable under `rankMeasure A`. -/
theorem integrable_svUtility (i : Q) :
    Integrable (fun w ↦ svUtility tie E b k w ρ i) (rankMeasure A) := by
  simp_rw [svUtility_def]
  exact integrable_svMatchingUtility_rankMeasure (isDiscreteMeasurable_svMatching tie E b k ρ) b i

/-- Advertiser revenue `svRevenue ... w ρ j` is Bochner integrable under `rankMeasure A`. -/
theorem integrable_svRevenue (j : A) :
    Integrable (fun w ↦ svRevenue tie E b k w ρ j) (rankMeasure A) := by
  simp_rw [svRevenue_def]
  exact integrable_svMatchingRevenue_rankMeasure (isDiscreteMeasurable_svMatching tie E b k ρ) b j

end RunIntegrable

end MeasurabilityAndIntegrability

/-! ### Revenue-Utility Decomposition -/

section Decomposition

variable {Q A : Type*} [Fintype Q] [Fintype A]

private lemma singleValuedWeight_eq_sum_svMatchingUtility_add_sum_svMatchingRevenue
    (b : A → ℕ) (w : A → ℝ) (M : Finset (Q × A)) :
    (singleValuedWeight b M : ℝ) =
      (∑ i : Q, svMatchingUtility b w M i) + (∑ j : A, svMatchingRevenue b w M j) := by
  classical
  have hU : ∑ i : Q, svMatchingUtility b w M i =
      ∑ j : A, ((matchedQueriesFor M j).card : ℝ) * ((b j : ℝ) * (1 - rankPrice w j)) := by
    simp only [svMatchingUtility_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [show ∀ i : Q, @ite ℝ ((i, j) ∈ M) (Classical.propDecidable _)
        (svEffectiveBid b w j) 0 = if (i, j) ∈ M then svEffectiveBid b w j else 0 from
      fun _ ↦ by split_ifs <;> rfl, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter fun i : Q ↦ (i, j) ∈ M) = matchedQueriesFor M j from by
      ext i; simp [mem_matchedQueriesFor], svEffectiveBid_def]
  rw [hU, singleValuedWeight_def, sum_queryMatching_eq_sum_fiber M fun _ j ↦ b j, Nat.cast_sum]
  simp only [svMatchingRevenue_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_const, smul_eq_mul, Nat.cast_mul]
    ring

/-- Pointwise revenue-utility decomposition: in every run of Algorithm $\mathcal{A}_2$, total
weight `svWeight` equals `∑ i, svUtility i + ∑ j, svRevenue j`. -/
theorem svWeight_eq_sum_svUtility_add_sum_svRevenue (tie : A → ℕ) (E : Set (Q × A))
    (b k : A → ℕ) (w : A → ℝ) (ρ : Fin (Fintype.card Q) ≃ Q) :
    (svWeight tie E b k w ρ : ℝ) =
      (∑ i : Q, svUtility tie E b k w ρ i) + (∑ j : A, svRevenue tie E b k w ρ j) := by
  simp only [svWeight_def, svUtility_def, svRevenue_def]
  exact singleValuedWeight_eq_sum_svMatchingUtility_add_sum_svMatchingRevenue b w _

/-- Expected revenue-utility decomposition:
`E[W] = ∑ i : Q, E[u_i] + ∑ j : A, E[r_j]` under `rankMeasure A`. -/
theorem svExpectedWeight_eq_sum_svUtility_add_sum_svRevenue (tie : A → ℕ) (E : Set (Q × A))
    (b k : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) :
    ∫ w, (svWeight tie E b k w ρ : ℝ) ∂rankMeasure A =
      (∑ i : Q, ∫ w, svUtility tie E b k w ρ i ∂rankMeasure A) +
        (∑ j : A, ∫ w, svRevenue tie E b k w ρ j ∂rankMeasure A) := by
  rw [show (fun w ↦ (svWeight tie E b k w ρ : ℝ)) =
      fun w ↦ (∑ i : Q, svUtility tie E b k w ρ i) + (∑ j : A, svRevenue tie E b k w ρ j) from
      funext fun w ↦ svWeight_eq_sum_svUtility_add_sum_svRevenue tie E b k w ρ,
    integral_add (integrable_finsetSum _ fun i _ ↦ integrable_svUtility tie E b k ρ i)
      (integrable_finsetSum _ fun j _ ↦ integrable_svRevenue tie E b k ρ j),
    integral_finsetSum _ fun i _ ↦ integrable_svUtility tie E b k ρ i,
    integral_finsetSum _ fun j _ ↦ integrable_svRevenue tie E b k ρ j]

end Decomposition

end Papers.arxiv_2107_10777
