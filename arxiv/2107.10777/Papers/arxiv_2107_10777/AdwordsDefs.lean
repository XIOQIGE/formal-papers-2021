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

public import Papers.arxiv_2107_10777.Defs

/-!
# Adwords Models (`GENERAL`, `SINGLE-VALUED`, `SMALL`) and Budget-Obliviousness

Problem-instance interfaces, query-to-advertiser matchings, offline $b$-matchings and budget
matchings, small-bid ratio $\mu(I)$, and budget-oblivious selection rules (`arXiv:2107.10777`):

1. **Query matchings and advertiser fibers**: `IsQueryMatching`, `matchedQueriesFor`, fiber-sum
   identity `sum_queryMatching_eq_sum_fiber`, and upper bound `sum_matchedQueriesFor_le_sum_univ`.
2. **`SINGLE-VALUED` and `GENERAL` Adwords**: `IsSingleValuedParams`, `IsOfflineBMatching`,
   `IsCompleteBMatching`, `singleValuedWeight`, `IsGeneralAdwordsInstance`, `adwordsWeight`,
   `IsFeasibleAdwordsMatching`, `IsCompleteAdwordsMatching`, and causal online algorithm predicate
   `IsOnlineAdwordsAlg`.
3. **Small-bid ratio $\mu(I)$ (`SMALL`)**: `maxBidMinusOne` and `smallBidRatio`, with nonnegativity,
   characterization, and attainment lemmas.
4. **Budget-obliviousness**: `IsBudgetObliviousStep`, positive benchmark
   `isBudgetObliviousStep_chooseBest`, and negative benchmark
   `not_isBudgetObliviousStep_fractionScaled_chooseBest` contrasting budget-oblivious selection
   with fraction-of-budget scaling.

## Main declarations

- `IsQueryMatching`, `matchedQueriesFor`, `sum_queryMatching_eq_sum_fiber`,
  `sum_matchedQueriesFor_le_sum_univ`.
- `IsOfflineBMatching`, `IsCompleteBMatching`, `singleValuedWeight`,
  `singleValuedWeight_eq_sum_mul`.
- `IsGeneralAdwordsInstance`, `adwordsWeight`, `IsFeasibleAdwordsMatching`,
  `IsCompleteAdwordsMatching`, `adwordsWeight_eq_sum_budget`, `IsOnlineAdwordsAlg`,
  `IsSingleValuedParams`.
- `maxBidMinusOne`, `smallBidRatio`, `smallBidRatio_le_iff`, `exists_eq_smallBidRatio`.
- `IsBudgetObliviousStep`, `isBudgetObliviousStep_chooseBest`,
  `not_isBudgetObliviousStep_fractionScaled_chooseBest`.

## Source correspondence

- `\label{sec.prelim}`, `\label{rem.objective}` (`Introduction.tex`, lines 36–39; `Prelim.tex`,
  lines 12–28): `IsQueryMatching`, `IsGeneralAdwordsInstance`, `adwordsWeight`,
  `IsFeasibleAdwordsMatching`, `IsOnlineAdwordsAlg`, `IsSingleValuedParams`, `IsOfflineBMatching`,
  `singleValuedWeight`, `maxBidMinusOne`, `smallBidRatio`.
- `\label{rem.complete-matching}` (`Prelim.tex`, lines 54–57): `IsCompleteBMatching`,
  `singleValuedWeight_eq_sum_mul`, `IsCompleteAdwordsMatching`, `adwordsWeight_eq_sum_budget`.
- Budget-obliviousness vs. fraction-of-budget scaling (`ms.tex` abstract; `Introduction.tex`,
  line 23): `IsBudgetObliviousStep`, `isBudgetObliviousStep_chooseBest`,
  `not_isBudgetObliviousStep_fractionScaled_chooseBest`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

/-! ### Query Matchings, `SINGLE-VALUED`, and `GENERAL` Adwords -/

section QueryMatchingAndOffline

variable {Q A : Type*}

/-- A finite edge set `P : Finset (Q × A)` is a query-to-advertiser matching in `E : Set (Q × A)`
if every edge of `P` belongs to `E` and each query `i : Q` is matched to at most one advertiser
`j : A`. -/
def IsQueryMatching (E : Set (Q × A)) (P : Finset (Q × A)) : Prop :=
  (∀ e ∈ P, e ∈ E) ∧ (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁.1 = e₂.1 → e₁ = e₂)

/-- Equivalence unfolding `IsQueryMatching`. -/
@[simp, grind =]
theorem isQueryMatching_iff {E : Set (Q × A)} {P : Finset (Q × A)} :
    IsQueryMatching E P ↔
      (∀ e ∈ P, e ∈ E) ∧ (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁.1 = e₂.1 → e₁ = e₂) := by rfl

/-- The empty edge set is a query matching in any graph `E`. -/
theorem isQueryMatching_empty (E : Set (Q × A)) : IsQueryMatching E ∅ := by
  simp [isQueryMatching_iff]

/-- The finite set of queries matched to advertiser `j : A` under `P : Finset (Q × A)`. -/
def matchedQueriesFor (P : Finset (Q × A)) (j : A) : Finset Q :=
  @Finset.filter Q (fun i ↦ (i, j) ∈ P) (Classical.decPred _)
    (@Finset.image (Q × A) Q (Classical.decEq Q) Prod.fst P)

/-- Definitional unfolding of `matchedQueriesFor`. -/
theorem matchedQueriesFor_def (P : Finset (Q × A)) (j : A) :
    matchedQueriesFor P j =
      @Finset.filter Q (fun i ↦ (i, j) ∈ P) (Classical.decPred _)
        (@Finset.image (Q × A) Q (Classical.decEq Q) Prod.fst P) := by rfl

/-- Membership characterization for `matchedQueriesFor`: `i ∈ matchedQueriesFor P j` holds if and
only if `(i, j) ∈ P`. -/
@[simp, grind =]
theorem mem_matchedQueriesFor {P : Finset (Q × A)} {j : A} {i : Q} :
    i ∈ matchedQueriesFor P j ↔ (i, j) ∈ P := by
  rw [matchedQueriesFor_def, @Finset.mem_filter, @Finset.mem_image]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨(i, j), h, rfl⟩, h⟩⟩

/-- No queries are matched to `j` under the empty edge set. -/
@[simp]
theorem matchedQueriesFor_empty (j : A) : matchedQueriesFor (∅ : Finset (Q × A)) j = ∅ := by
  ext i; simp

/-- Under a query matching `P`, the query fibers `matchedQueriesFor P j` for distinct advertisers
`j` are pairwise disjoint. -/
theorem IsQueryMatching.pairwiseDisjoint_matchedQueriesFor {E : Set (Q × A)}
    {P : Finset (Q × A)} (hP : IsQueryMatching E P) :
    (Set.univ : Set A).PairwiseDisjoint (matchedQueriesFor P) := by
  rw [isQueryMatching_iff] at hP
  intro j₁ _ j₂ _ hne
  change Disjoint (matchedQueriesFor P j₁) (matchedQueriesFor P j₂)
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_matchedQueriesFor] at hi₁ hi₂
  exact hne (Prod.mk.inj (hP.2 (i, j₁) hi₁ (i, j₂) hi₂ rfl)).2

/-- Partitioning a sum over `e ∈ P` into advertiser fibers `matchedQueriesFor P j`. -/
theorem sum_queryMatching_eq_sum_fiber {M : Type*} [Fintype A] [AddCommMonoid M]
    (P : Finset (Q × A)) (f : Q → A → M) :
    ∑ e ∈ P, f e.1 e.2 = ∑ j : A, ∑ i ∈ matchedQueriesFor P j, f i j := by
  classical
  rw [← Finset.sum_sigma (Finset.univ : Finset A) (matchedQueriesFor P) fun p ↦ f p.2 p.1]
  refine Finset.sum_bij (fun e _ ↦ ⟨e.2, e.1⟩)
    (fun e he ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ e.2, mem_matchedQueriesFor.mpr he⟩) ?_
    (fun ⟨j, i⟩ hmem ↦ ⟨(i, j), mem_matchedQueriesFor.mp (Finset.mem_sigma.mp hmem).2, rfl⟩)
    (fun _ _ ↦ rfl)
  rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
  cases heq
  rfl

/-- Summing a nonnegative query function `g : Q → ℝ` across all advertiser fibers of a query
matching `P` never exceeds `∑ i : Q, g i`. -/
theorem sum_matchedQueriesFor_le_sum_univ [Fintype Q] [Fintype A]
    {E : Set (Q × A)} {P : Finset (Q × A)} (hP : IsQueryMatching E P)
    {g : Q → ℝ} (hg : ∀ i : Q, 0 ≤ g i) :
    ∑ j : A, ∑ i ∈ matchedQueriesFor P j, g i ≤ ∑ i : Q, g i := by
  classical
  have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint (matchedQueriesFor P) := by
    rw [Finset.coe_univ]
    exact hP.pairwiseDisjoint_matchedQueriesFor
  rw [← Finset.sum_biUnion hdisj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hg i

/-- An offline $b$-matching `P` in `E` with advertiser capacities `k : A → ℕ`. -/
def IsOfflineBMatching (E : Set (Q × A)) (k : A → ℕ) (P : Finset (Q × A)) : Prop :=
  IsQueryMatching E P ∧ ∀ j : A, (matchedQueriesFor P j).card ≤ k j

/-- Equivalence unfolding `IsOfflineBMatching`. -/
@[simp, grind =]
theorem isOfflineBMatching_iff {E : Set (Q × A)} {k : A → ℕ} {P : Finset (Q × A)} :
    IsOfflineBMatching E k P ↔
      IsQueryMatching E P ∧ ∀ j : A, (matchedQueriesFor P j).card ≤ k j := by rfl

/-- A complete offline $b$-matching `P` in `E`: each advertiser `j` is matched `k j` times. -/
def IsCompleteBMatching (E : Set (Q × A)) (k : A → ℕ) (P : Finset (Q × A)) : Prop :=
  IsQueryMatching E P ∧ ∀ j : A, (matchedQueriesFor P j).card = k j

/-- Equivalence unfolding `IsCompleteBMatching`. -/
@[simp, grind =]
theorem isCompleteBMatching_iff {E : Set (Q × A)} {k : A → ℕ} {P : Finset (Q × A)} :
    IsCompleteBMatching E k P ↔
      IsQueryMatching E P ∧ ∀ j : A, (matchedQueriesFor P j).card = k j := by rfl

/-- Every complete $b$-matching is a feasible offline $b$-matching. -/
theorem IsCompleteBMatching.isOfflineBMatching {E : Set (Q × A)} {k : A → ℕ} {P : Finset (Q × A)}
    (hP : IsCompleteBMatching E k P) : IsOfflineBMatching E k P := ⟨hP.1, fun j ↦ (hP.2 j).le⟩

/-- Total weight `∑ e ∈ P, b e.2` of a matching `P` in `SINGLE-VALUED` Adwords. -/
def singleValuedWeight (b : A → ℕ) (P : Finset (Q × A)) : ℕ := ∑ e ∈ P, b e.2

/-- Definitional unfolding of `singleValuedWeight`. -/
theorem singleValuedWeight_def (b : A → ℕ) (P : Finset (Q × A)) :
    singleValuedWeight b P = ∑ e ∈ P, b e.2 := by rfl

/-- The single-valued weight of the empty matching is `0`. -/
@[simp]
theorem singleValuedWeight_empty (b : A → ℕ) :
    singleValuedWeight b (∅ : Finset (Q × A)) = 0 := by simp [singleValuedWeight_def]

/-- Under a complete $b$-matching `P` with capacities `k`, total weight is `∑ j : A, k j * b j`. -/
theorem singleValuedWeight_eq_sum_mul [Fintype A] (b : A → ℕ) {E : Set (Q × A)} {k : A → ℕ}
    {P : Finset (Q × A)} (hP : IsCompleteBMatching E k P) :
    singleValuedWeight b P = ∑ j : A, k j * b j := by
  rw [isCompleteBMatching_iff] at hP
  rw [singleValuedWeight_def, sum_queryMatching_eq_sum_fiber P fun _ j ↦ b j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_const, smul_eq_mul, hP.2 j]

/-- Positivity and budget-dominance conditions for `(E, bid, B)` in `GENERAL` Adwords. -/
def IsGeneralAdwordsInstance (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) : Prop :=
  (∀ i j, (i, j) ∈ E → 0 < bid i j) ∧ (∀ j, 0 < B j) ∧ (∀ i j, (i, j) ∈ E → bid i j ≤ B j)

/-- Equivalence unfolding `IsGeneralAdwordsInstance`. -/
@[simp, grind =]
theorem isGeneralAdwordsInstance_iff {E : Set (Q × A)} {bid : Q → A → ℕ} {B : A → ℕ} :
    IsGeneralAdwordsInstance E bid B ↔
      (∀ i j, (i, j) ∈ E → 0 < bid i j) ∧
        (∀ j, 0 < B j) ∧ (∀ i j, (i, j) ∈ E → bid i j ≤ B j) := by rfl

/-- Total bid weight `∑ e ∈ P, bid e.1 e.2` of an edge set `P` in `GENERAL` Adwords. -/
def adwordsWeight (bid : Q → A → ℕ) (P : Finset (Q × A)) : ℕ := ∑ e ∈ P, bid e.1 e.2

/-- Definitional unfolding of `adwordsWeight`. -/
theorem adwordsWeight_def (bid : Q → A → ℕ) (P : Finset (Q × A)) :
    adwordsWeight bid P = ∑ e ∈ P, bid e.1 e.2 := by rfl

/-- The Adwords weight of the empty matching is `0`. -/
@[simp]
theorem adwordsWeight_empty (bid : Q → A → ℕ) :
    adwordsWeight bid (∅ : Finset (Q × A)) = 0 := by simp [adwordsWeight_def]

/-- For query-independent bids `bid i j = b j`, `adwordsWeight` equals `singleValuedWeight`. -/
@[simp]
theorem adwordsWeight_const_left (b : A → ℕ) (P : Finset (Q × A)) :
    adwordsWeight (fun _ j ↦ b j) P = singleValuedWeight b P := by
  rw [adwordsWeight_def, singleValuedWeight_def]

/-- An offline Adwords matching `P` is budget-feasible if each advertiser spends at most `B j`. -/
def IsFeasibleAdwordsMatching (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ)
    (P : Finset (Q × A)) : Prop :=
  IsQueryMatching E P ∧ ∀ j : A, (∑ i ∈ matchedQueriesFor P j, bid i j) ≤ B j

/-- Equivalence unfolding `IsFeasibleAdwordsMatching`. -/
@[simp, grind =]
theorem isFeasibleAdwordsMatching_iff {E : Set (Q × A)} {bid : Q → A → ℕ} {B : A → ℕ}
    {P : Finset (Q × A)} :
    IsFeasibleAdwordsMatching E bid B P ↔
      IsQueryMatching E P ∧ ∀ j : A, (∑ i ∈ matchedQueriesFor P j, bid i j) ≤ B j := by rfl

/-- An offline Adwords matching `P` is complete if each advertiser spends its full budget `B j`. -/
def IsCompleteAdwordsMatching (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ)
    (P : Finset (Q × A)) : Prop :=
  IsQueryMatching E P ∧ ∀ j : A, (∑ i ∈ matchedQueriesFor P j, bid i j) = B j

/-- Equivalence unfolding `IsCompleteAdwordsMatching`. -/
@[simp, grind =]
theorem isCompleteAdwordsMatching_iff {E : Set (Q × A)} {bid : Q → A → ℕ} {B : A → ℕ}
    {P : Finset (Q × A)} :
    IsCompleteAdwordsMatching E bid B P ↔
      IsQueryMatching E P ∧ ∀ j : A, (∑ i ∈ matchedQueriesFor P j, bid i j) = B j := by rfl

/-- Every complete Adwords matching is budget-feasible. -/
theorem IsCompleteAdwordsMatching.isFeasibleAdwordsMatching {E : Set (Q × A)} {bid : Q → A → ℕ}
    {B : A → ℕ} {P : Finset (Q × A)} (hP : IsCompleteAdwordsMatching E bid B P) :
    IsFeasibleAdwordsMatching E bid B P := ⟨hP.1, fun j ↦ (hP.2 j).le⟩

/-- Under a complete Adwords matching `P`, the total weight equals `∑ j : A, B j`. -/
theorem adwordsWeight_eq_sum_budget [Fintype A] {E : Set (Q × A)} {bid : Q → A → ℕ} {B : A → ℕ}
    {P : Finset (Q × A)} (hP : IsCompleteAdwordsMatching E bid B P) :
    adwordsWeight bid P = ∑ j : A, B j := by
  rw [isCompleteAdwordsMatching_iff] at hP
  rw [adwordsWeight_def, sum_queryMatching_eq_sum_fiber P bid]
  exact Finset.sum_congr rfl fun j _ ↦ hP.2 j

/-- Causal randomized online Adwords algorithm producing a budget-feasible query matching in `E`
whose prefix decisions depend only on revealed query arrivals and incident bids, with measurable
matched queries per advertiser. -/
def IsOnlineAdwordsAlg {Ω : Type*} [Fintype Q] [MeasurableSpace Ω]
    (alg : Ω → Set (Q × A) → (Q → A → ℕ) → (A → ℕ) → (Fin (Fintype.card Q) ≃ Q) →
      Finset (Q × A)) : Prop :=
  (∀ ω E bid B ρ, IsGeneralAdwordsInstance E bid B →
    IsFeasibleAdwordsMatching E bid B (alg ω E bid B ρ)) ∧
    (∀ ω E₁ E₂ bid₁ bid₂ B ρ₁ ρ₂ (t₀ : ℕ),
      (∀ t : Fin (Fintype.card Q), t.val < t₀ →
        ρ₁ t = ρ₂ t ∧ ∀ j : A,
          (((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂) ∧
            ((ρ₁ t, j) ∈ E₁ → bid₁ (ρ₁ t) j = bid₂ (ρ₂ t) j))) →
      ∀ t : Fin (Fintype.card Q), t.val < t₀ →
        ∀ j : A, ((ρ₁ t, j) ∈ alg ω E₁ bid₁ B ρ₁ ↔ (ρ₂ t, j) ∈ alg ω E₂ bid₂ B ρ₂)) ∧
    (∀ E bid B ρ (i : Q) (j : A), MeasurableSet {ω : Ω | (i, j) ∈ alg ω E bid B ρ})

/-- Equivalence unfolding `IsOnlineAdwordsAlg`. -/
@[simp, grind =]
theorem isOnlineAdwordsAlg_iff {Ω : Type*} [Fintype Q] [MeasurableSpace Ω]
    {alg : Ω → Set (Q × A) → (Q → A → ℕ) → (A → ℕ) → (Fin (Fintype.card Q) ≃ Q) →
      Finset (Q × A)} :
    IsOnlineAdwordsAlg alg ↔
      (∀ ω E bid B ρ, IsGeneralAdwordsInstance E bid B →
        IsFeasibleAdwordsMatching E bid B (alg ω E bid B ρ)) ∧
        (∀ ω E₁ E₂ bid₁ bid₂ B ρ₁ ρ₂ (t₀ : ℕ),
          (∀ t : Fin (Fintype.card Q), t.val < t₀ →
            ρ₁ t = ρ₂ t ∧ ∀ j : A,
              (((ρ₁ t, j) ∈ E₁ ↔ (ρ₂ t, j) ∈ E₂) ∧
                ((ρ₁ t, j) ∈ E₁ → bid₁ (ρ₁ t) j = bid₂ (ρ₂ t) j))) →
          ∀ t : Fin (Fintype.card Q), t.val < t₀ →
            ∀ j : A, ((ρ₁ t, j) ∈ alg ω E₁ bid₁ B ρ₁ ↔ (ρ₂ t, j) ∈ alg ω E₂ bid₂ B ρ₂)) ∧
        (∀ E bid B ρ (i : Q) (j : A),
          MeasurableSet {ω : Ω | (i, j) ∈ alg ω E bid B ρ}) := by rfl

end QueryMatchingAndOffline

/-- Positivity parameters `0 < b j` and `0 < k j` for `SINGLE-VALUED` Adwords. -/
def IsSingleValuedParams {A : Type*} (b k : A → ℕ) : Prop :=
  (∀ j : A, 0 < b j) ∧ (∀ j : A, 0 < k j)

/-- Equivalence unfolding `IsSingleValuedParams`. -/
@[simp, grind =]
theorem isSingleValuedParams_iff {A : Type*} {b k : A → ℕ} :
    IsSingleValuedParams b k ↔ (∀ j : A, 0 < b j) ∧ (∀ j : A, 0 < k j) := by rfl

/-- Embedding `SINGLE-VALUED` parameters `(b, k)` into a `GENERAL` Adwords instance. -/
theorem IsSingleValuedParams.isGeneralAdwordsInstance {Q A : Type*} (E : Set (Q × A))
    {b k : A → ℕ} (hbk : IsSingleValuedParams b k) :
    IsGeneralAdwordsInstance E (fun _ j ↦ b j) (fun j ↦ k j * b j) := by
  rw [isSingleValuedParams_iff] at hbk
  exact isGeneralAdwordsInstance_iff.mpr
    ⟨fun _ j _ ↦ hbk.1 j, fun j ↦ Nat.mul_pos (hbk.2 j) (hbk.1 j),
      fun _ j _ ↦ Nat.le_mul_of_pos_left (b j) (hbk.2 j)⟩

/-! ### Small-Bid Ratio $\mu(I)$ (`SMALL`) -/

section SmallBids

variable {Q A : Type*} [Fintype Q]

/-- Maximum of `bid i j - 1` over all queries `i : Q` with `(i, j) ∈ E`, defaulting to `0` when
advertiser `j` has no incident edges in `E`. -/
def maxBidMinusOne (E : Set (Q × A)) (bid : Q → A → ℕ) (j : A) : ℕ :=
  (@Finset.filter Q (fun i ↦ (i, j) ∈ E) (Classical.decPred _) Finset.univ).sup
    fun i ↦ bid i j - 1

/-- Definitional unfolding of `maxBidMinusOne`. -/
theorem maxBidMinusOne_def (E : Set (Q × A)) (bid : Q → A → ℕ) (j : A) :
    maxBidMinusOne E bid j =
      (@Finset.filter Q (fun i ↦ (i, j) ∈ E) (Classical.decPred _) Finset.univ).sup
        fun i ↦ bid i j - 1 := by rfl

/-- For every incident edge `(i, j) ∈ E`, `bid i j - 1 ≤ maxBidMinusOne E bid j`. -/
theorem sub_one_le_maxBidMinusOne {E : Set (Q × A)} (bid : Q → A → ℕ) {i : Q} {j : A}
    (hij : (i, j) ∈ E) : bid i j - 1 ≤ maxBidMinusOne E bid j := by
  classical
  rw [maxBidMinusOne_def]
  exact Finset.le_sup (f := fun i ↦ bid i j - 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)

/-- Upper-bound characterization for `maxBidMinusOne`. -/
theorem maxBidMinusOne_le_iff {E : Set (Q × A)} {bid : Q → A → ℕ} {j : A} {m : ℕ} :
    maxBidMinusOne E bid j ≤ m ↔ ∀ i : Q, (i, j) ∈ E → bid i j - 1 ≤ m := by
  classical
  rw [maxBidMinusOne_def, Finset.sup_le_iff]
  exact ⟨fun h i hij ↦ h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩),
    fun h i hi ↦ h i (Finset.mem_filter.mp hi).2⟩

/-- Whenever advertiser `j` has at least one incident edge in `E`, `maxBidMinusOne E bid j` is
attained at some incident query `i`. -/
theorem exists_mem_eq_maxBidMinusOne {E : Set (Q × A)} (bid : Q → A → ℕ) {j : A}
    (h : ∃ i : Q, (i, j) ∈ E) :
    ∃ i : Q, (i, j) ∈ E ∧ maxBidMinusOne E bid j = bid i j - 1 := by
  classical
  let S : Finset Q := Finset.univ.filter fun i ↦ (i, j) ∈ E
  have hS : S.Nonempty := let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  obtain ⟨i, hiS, heq⟩ := S.exists_mem_eq_sup' hS fun i ↦ bid i j - 1
  refine ⟨i, (Finset.mem_filter.mp hiS).2, ?_⟩
  rw [maxBidMinusOne_def]
  change S.sup (fun i ↦ bid i j - 1) = bid i j - 1
  exact le_antisymm
    (Finset.sup_le fun k hk ↦ heq ▸ S.le_sup' (fun i ↦ bid i j - 1) hk)
    (Finset.le_sup (f := fun i ↦ bid i j - 1) hiS)

/-- Small-bid ratio `μ(I) = max_{j ∈ A} ((max_{(i, j) ∈ E} (bid i j - 1)) / B j)` of an Adwords
instance, defaulting to `0` when `A` is empty. -/
def smallBidRatio [Fintype A] (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) : ℝ :=
  @dite ℝ (Finset.univ : Finset A).Nonempty (Classical.propDecidable _)
    (fun h ↦ (Finset.univ : Finset A).sup' h fun j ↦ (maxBidMinusOne E bid j : ℝ) / (B j : ℝ))
    (fun _ ↦ 0)

/-- Definitional unfolding of `smallBidRatio`. -/
theorem smallBidRatio_def [Fintype A] (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) :
    smallBidRatio E bid B =
      @dite ℝ (Finset.univ : Finset A).Nonempty (Classical.propDecidable _)
        (fun h ↦ (Finset.univ : Finset A).sup' h
          fun j ↦ (maxBidMinusOne E bid j : ℝ) / (B j : ℝ))
        (fun _ ↦ 0) := by rfl

/-- The small-bid ratio `smallBidRatio E bid B` is always nonnegative. -/
theorem smallBidRatio_nonneg [Fintype A] (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) :
    0 ≤ smallBidRatio E bid B := by
  rw [smallBidRatio_def]; split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      ((Finset.univ : Finset A).le_sup' (fun j ↦ (maxBidMinusOne E bid j : ℝ) / (B j : ℝ)) hj)
  · exact le_rfl

/-- Every advertiser's ratio `(maxBidMinusOne E bid j : ℝ) / (B j : ℝ)` is bounded above by
`smallBidRatio E bid B`. -/
theorem div_le_smallBidRatio [Fintype A] (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (j : A) :
    (maxBidMinusOne E bid j : ℝ) / (B j : ℝ) ≤ smallBidRatio E bid B := by
  rw [smallBidRatio_def]; split_ifs with h
  · exact (Finset.univ : Finset A).le_sup'
      (fun k ↦ (maxBidMinusOne E bid k : ℝ) / (B k : ℝ)) (Finset.mem_univ j)
  · exact absurd ⟨j, Finset.mem_univ j⟩ h

/-- For `0 ≤ c`, `smallBidRatio E bid B ≤ c` holds iff every advertiser's ratio is at most `c`. -/
theorem smallBidRatio_le_iff [Fintype A] {E : Set (Q × A)} {bid : Q → A → ℕ} {B : A → ℕ}
    {c : ℝ} (hc : 0 ≤ c) :
    smallBidRatio E bid B ≤ c ↔ ∀ j : A, (maxBidMinusOne E bid j : ℝ) / (B j : ℝ) ≤ c := by
  refine ⟨fun h j ↦ (div_le_smallBidRatio E bid B j).trans h, fun h ↦ ?_⟩
  rw [smallBidRatio_def]; split_ifs with hne
  · exact Finset.sup'_le hne _ fun j _ ↦ h j
  · exact hc

/-- When `A` is nonempty, `smallBidRatio E bid B` is attained at some advertiser `j : A`. -/
theorem exists_eq_smallBidRatio [Fintype A] [Nonempty A] (E : Set (Q × A)) (bid : Q → A → ℕ)
    (B : A → ℕ) :
    ∃ j : A, smallBidRatio E bid B = (maxBidMinusOne E bid j : ℝ) / (B j : ℝ) := by
  rw [smallBidRatio_def]; split_ifs with h
  · obtain ⟨j, _, heq⟩ := (Finset.univ : Finset A).exists_mem_eq_sup' h
      fun k ↦ (maxBidMinusOne E bid k : ℝ) / (B k : ℝ)
    exact ⟨j, heq⟩
  · exact absurd Finset.univ_nonempty h

end SmallBids

/-! ### Budget-Obliviousness -/

section BudgetOblivious

/-- Decision rule `step : (A → ℕ) → α` depending on `rem` solely through `0 < rem j`. -/
def IsBudgetObliviousStep {A α : Type*} (step : (A → ℕ) → α) : Prop :=
  ∀ rem₁ rem₂ : A → ℕ, (∀ j : A, (0 < rem₁ j ↔ 0 < rem₂ j)) → step rem₁ = step rem₂

/-- Equivalence unfolding `IsBudgetObliviousStep`. -/
@[simp, grind =]
theorem isBudgetObliviousStep_iff {A α : Type*} {step : (A → ℕ) → α} :
    IsBudgetObliviousStep step ↔
      ∀ rem₁ rem₂ : A → ℕ, (∀ j : A, (0 < rem₁ j ↔ 0 < rem₂ j)) → step rem₁ = step rem₂ := by rfl

/-- Selecting via `chooseBest tie {j : A | P j ∧ 0 < rem j} score` with `rem`-independent `score`
is budget-oblivious. -/
theorem isBudgetObliviousStep_chooseBest {A : Type*} [Fintype A]
    (tie : A → ℕ) (P : A → Prop) (score : A → ℝ) :
    IsBudgetObliviousStep
      (fun rem : A → ℕ ↦ chooseBest tie {j : A | P j ∧ 0 < rem j} score) := by
  rw [isBudgetObliviousStep_iff]
  exact fun _ _ hrem ↦
    chooseBest_congr tie (fun j ↦ by simp only [Set.mem_ofPred_eq, hrem j]) fun _ _ ↦ rfl

/-- Negative benchmark on nontrivial `A`: the fraction-scaled `chooseBest` rule scoring `j` by
`b * (1 - exp (-(rem j : ℝ) / B))` is not budget-oblivious for `0 < b` and `0 < B`. -/
theorem not_isBudgetObliviousStep_fractionScaled_chooseBest
    {A : Type*} [Fintype A] [Nontrivial A] (tie : A → ℕ) {b B : ℕ} (hb : 0 < b) (hB : 0 < B) :
    ¬ IsBudgetObliviousStep (fun rem : A → ℕ ↦ chooseBest tie {j : A | 0 < rem j}
        (fun j ↦ (b : ℝ) * (1 - Real.exp (-(rem j : ℝ) / (B : ℝ))))) := by
  classical
  rw [isBudgetObliviousStep_iff]
  intro hobliv
  obtain ⟨j₁, j₂, hne⟩ := exists_pair_ne A
  let rem₁ : A → ℕ := fun j ↦ if j = j₁ then 2 else if j = j₂ then 1 else 0
  let rem₂ : A → ℕ := fun j ↦ if j = j₁ then 1 else if j = j₂ then 2 else 0
  have hpos : ∀ j : A, 0 < rem₁ j ↔ 0 < rem₂ j := fun j ↦ by
    by_cases h1 : j = j₁
    · subst h1; simp [rem₁, rem₂]
    · by_cases h2 : j = j₂
      · subst h2; simp [rem₁, rem₂, h1]
      · simp [rem₁, rem₂, h1, h2]
  have hstrict : (b : ℝ) * (1 - Real.exp (-(1 : ℝ) / (B : ℝ))) <
      (b : ℝ) * (1 - Real.exp (-(2 : ℝ) / (B : ℝ))) := by
    have hexp : Real.exp (-(2 : ℝ) / (B : ℝ)) < Real.exp (-(1 : ℝ) / (B : ℝ)) :=
      Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (by norm_num) (Nat.cast_pos.mpr hB))
    exact mul_lt_mul_of_pos_left (by linarith) (Nat.cast_pos.mpr hb)
  have hbest₁ : chooseBest tie {j : A | 0 < rem₁ j}
      (fun j ↦ (b : ℝ) * (1 - Real.exp (-(rem₁ j : ℝ) / (B : ℝ)))) = some j₁ := by
    refine chooseBest_eq_some_of_forall_lt tie (by simp [rem₁]) fun k hk hkne ↦ ?_
    have hk2 : k = j₂ := by by_contra hknot2; simp [rem₁, hkne, hknot2] at hk
    subst hk2; simpa [rem₁, hne.symm] using hstrict
  have hbest₂ : chooseBest tie {j : A | 0 < rem₂ j}
      (fun j ↦ (b : ℝ) * (1 - Real.exp (-(rem₂ j : ℝ) / (B : ℝ)))) = some j₂ := by
    refine chooseBest_eq_some_of_forall_lt tie (by simp [rem₂, hne.symm]) fun k hk hkne ↦ ?_
    have hk1 : k = j₁ := by by_contra hknot1; simp [rem₂, hknot1, hkne] at hk
    subst hk1; simpa [rem₂, hne.symm] using hstrict
  have heq : chooseBest tie {j : A | 0 < rem₁ j}
        (fun j ↦ (b : ℝ) * (1 - Real.exp (-(rem₁ j : ℝ) / (B : ℝ)))) =
      chooseBest tie {j : A | 0 < rem₂ j}
        (fun j ↦ (b : ℝ) * (1 - Real.exp (-(rem₂ j : ℝ) / (B : ℝ)))) := hobliv rem₁ rem₂ hpos
  rw [hbest₁, hbest₂, Option.some.injEq] at heq
  exact hne heq

end BudgetOblivious

end Papers.arxiv_2107_10777
