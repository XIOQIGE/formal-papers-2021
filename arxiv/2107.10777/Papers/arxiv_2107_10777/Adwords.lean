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

public import Papers.arxiv_2107_10777.AdwordsRun

/-!
# Conditional Competitive Analysis of Algorithm $\mathcal{A}_3$ (`GENERAL` Adwords)

Conditional primal-dual analysis of Algorithm $\mathcal{A}_3$ under the standing Assumption of
No-Surpassing for `GENERAL` (`Adwords.tex`, Section `\ref{sec.SMALL}` and Section
`\ref{sec.analysis-gen}`):

1. **No-Surpassing and tie-breaking independence**: defines `AdwordsNoSurpassingForTie` and
   `AdwordsNoSurpassing`, proving tie-independence `adwordsNoSurpassing_iff_of_tie` and almost-sure
   strict dominance `ae_adwordsNoSurpassing_lt`.
2. **$B_j$-stars and sub-budget stars**: defines `IsBudgetStar`,
   `IsSubBudgetStar`, and expected star contribution `adwStarContribution`.
3. **Conditional revenue lower bound and star lemma**: proves
`adwClaimAlphaGen_of_subBudgetStar`, `adwClaimAlphaGen`,
   `adwSubBudgetStarGen`, `adwBStarGen_of_tie`, and `adwBStarGen`.
4. **Main Adwords Lemma**: proves `adwLemma_of_feasible` (for arbitrary
   budget-feasible matchings per `\label{rem.complete-matching}`), `adwLemma_of_tie`, `adwLemma`,
   and `adwLemma_budgetOblivious`.

## Main declarations

- `AdwordsNoSurpassingForTie`, `AdwordsNoSurpassing`, `adwordsNoSurpassing_iff_of_tie`,
  `ae_adwordsNoSurpassing_lt`.
- `IsBudgetStar`, `IsSubBudgetStar`, `adwStarContribution`, `adwStarContribution_congr_tie`.
- `adwClaimAlphaGen_of_subBudgetStar`, `adwClaimAlphaGen`, `adwSubBudgetStarGen`,
  `adwBStarGen_of_tie`, `adwBStarGen`.
- `adwLemma_of_feasible`, `adwLemma_of_tie`, `adwLemma`, `adwLemma_budgetOblivious`.

## Source correspondence

- Assumption of No-Surpassing (`Adwords.tex`, lines 22–23): `AdwordsNoSurpassingForTie`,
  `AdwordsNoSurpassing`, `adwordsNoSurpassing_iff_of_tie`.
- `\label{def.j-star-gen}` (`Adwords.tex`, lines 159–162): `IsBudgetStar`, `IsSubBudgetStar`,
  `adwStarContribution`.
- `\label{claim.alpha-gen}`, `\label{lem.B-star-gen}` (`Adwords.tex`, lines 168–223):
  `adwClaimAlphaGen_of_subBudgetStar`, `adwClaimAlphaGen`, `adwSubBudgetStarGen`, `adwBStarGen`.
- `\label{lem.Adwords}`, `\label{rem.complete-matching}` (`Adwords.tex`, lines 63, 226–242):
  `adwLemma_of_feasible`, `adwLemma_of_tie`, `adwLemma`, `adwLemma_budgetOblivious`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_10777

open MeasureTheory ProbabilityTheory Set Finset

section Definitions

/-- **Assumption of No-Surpassing (`GENERAL`)** parameterized by tie-breaking rule `tie`: for every
rank vector `w ∈ (0, 1]^A` with per-query injective effective bids, whenever advertiser `j`'s
effective bid on `ρ t` strictly exceeds the deleted-bidder utility `u_{ρ t}(\mathcal{R}_j)`, no
available neighbor of `ρ t` in run $\mathcal{R}$ surpasses `j`'s effective bid. -/
def AdwordsNoSurpassingForTie {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ)
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) : Prop :=
  ∀ (j : A) (t : Fin (Fintype.card Q)), (ρ t, j) ∈ E →
    ∀ w : A → ℝ, (∀ l : A, w l ∈ Set.Ioc (0 : ℝ) 1) →
      (∀ q : Q, Set.InjOn (fun l : A ↦ (bid q l : ℝ) * (1 - rankPrice w l))
        {l : A | (q, l) ∈ E}) →
      adwUtilityWithout tie E bid B ρ j w (ρ t) < (bid (ρ t) j : ℝ) * (1 - rankPrice w j) →
      ∀ l : A, (ρ t, l) ∈ E → 0 < adwLeftoverAt tie E bid B ρ w t.val l →
        (bid (ρ t) l : ℝ) * (1 - rankPrice w l) ≤ (bid (ρ t) j : ℝ) * (1 - rankPrice w j)

/-- Equivalence unfolding `AdwordsNoSurpassingForTie`. -/
@[simp, grind =]
theorem adwordsNoSurpassingForTie_iff {Q A : Type*} [Fintype Q] [Fintype A] {tie : A → ℕ}
    {E : Set (Q × A)} {bid : Q → A → ℕ} {B : A → ℕ} {ρ : Fin (Fintype.card Q) ≃ Q} :
    AdwordsNoSurpassingForTie tie E bid B ρ ↔
      ∀ (j : A) (t : Fin (Fintype.card Q)), (ρ t, j) ∈ E →
        ∀ w : A → ℝ, (∀ l : A, w l ∈ Set.Ioc (0 : ℝ) 1) →
          (∀ q : Q, Set.InjOn (fun l : A ↦ (bid q l : ℝ) * (1 - rankPrice w l))
            {l : A | (q, l) ∈ E}) →
          adwUtilityWithout tie E bid B ρ j w (ρ t) < (bid (ρ t) j : ℝ) * (1 - rankPrice w j) →
          ∀ l : A, (ρ t, l) ∈ E → 0 < adwLeftoverAt tie E bid B ρ w t.val l →
            (bid (ρ t) l : ℝ) * (1 - rankPrice w l) ≤
              (bid (ρ t) j : ℝ) * (1 - rankPrice w j) := by rfl

/-- Standing **Assumption of No-Surpassing for `GENERAL`** (`Adwords.tex`, lines 22–23). -/
def AdwordsNoSurpassing {Q A : Type*} [Fintype Q] [Fintype A] (E : Set (Q × A))
    (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) : Prop :=
  AdwordsNoSurpassingForTie (canonicalTie A) E bid B ρ

/-- Equivalence unfolding `AdwordsNoSurpassing`. -/
@[simp, grind =]
theorem adwordsNoSurpassing_iff {Q A : Type*} [Fintype Q] [Fintype A] {E : Set (Q × A)}
    {bid : Q → A → ℕ} {B : A → ℕ} {ρ : Fin (Fintype.card Q) ≃ Q} :
    AdwordsNoSurpassing E bid B ρ ↔
      ∀ (j : A) (t : Fin (Fintype.card Q)), (ρ t, j) ∈ E →
        ∀ w : A → ℝ, (∀ l : A, w l ∈ Set.Ioc (0 : ℝ) 1) →
          (∀ q : Q, Set.InjOn (fun l : A ↦ (bid q l : ℝ) * (1 - rankPrice w l))
            {l : A | (q, l) ∈ E}) →
          adwUtilityWithout (canonicalTie A) E bid B ρ j w (ρ t) <
            (bid (ρ t) j : ℝ) * (1 - rankPrice w j) →
          ∀ l : A, (ρ t, l) ∈ E → 0 < adwLeftoverAt (canonicalTie A) E bid B ρ w t.val l →
            (bid (ρ t) l : ℝ) * (1 - rankPrice w l) ≤
              (bid (ρ t) j : ℝ) * (1 - rankPrice w j) := by rfl

/-- A `B j`-star centered at advertiser `j`: incident queries `S` whose
bids to `j` sum to `B j`. -/
def IsBudgetStar {Q A : Type*} (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (j : A)
    (S : Finset Q) : Prop :=
  (∀ i ∈ S, (i, j) ∈ E) ∧ ∑ i ∈ S, bid i j = B j

/-- Equivalence unfolding `IsBudgetStar`. -/
@[simp, grind =]
theorem isBudgetStar_iff {Q A : Type*} {E : Set (Q × A)} {bid : Q → A → ℕ} {B : A → ℕ} {j : A}
    {S : Finset Q} :
    IsBudgetStar E bid B j S ↔ (∀ i ∈ S, (i, j) ∈ E) ∧ ∑ i ∈ S, bid i j = B j := by rfl

/-- A sub-budget star centered at advertiser `j`: incident queries `S` whose bids to `j` sum to at
most `B j` (supporting arbitrary budget-feasible matchings per `\label{rem.complete-matching}`). -/
def IsSubBudgetStar {Q A : Type*} (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (j : A)
    (S : Finset Q) : Prop :=
  (∀ i ∈ S, (i, j) ∈ E) ∧ ∑ i ∈ S, bid i j ≤ B j

/-- Equivalence unfolding `IsSubBudgetStar`. -/
@[simp, grind =]
theorem isSubBudgetStar_iff {Q A : Type*} {E : Set (Q × A)} {bid : Q → A → ℕ} {B : A → ℕ} {j : A}
    {S : Finset Q} :
    IsSubBudgetStar E bid B j S ↔ (∀ i ∈ S, (i, j) ∈ E) ∧ ∑ i ∈ S, bid i j ≤ B j := by rfl

/-- Every exact `B j`-star is a sub-budget star. -/
theorem IsBudgetStar.isSubBudgetStar {Q A : Type*} {E : Set (Q × A)} {bid : Q → A → ℕ} {B : A → ℕ}
    {j : A} {S : Finset Q} (hS : IsBudgetStar E bid B j S) : IsSubBudgetStar E bid B j S := by
  rw [isBudgetStar_iff] at hS
  exact isSubBudgetStar_iff.mpr ⟨hS.1, hS.2.le⟩

/-- Expected contribution $\mathbb{E}[X_j] = \mathbb{E}[r_j] + \sum_{i \in S} \mathbb{E}[u_i]$ of a
star `(j, S)`. -/
def adwStarContribution {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ) (E : Set (Q × A))
    (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (j : A) (S : Finset Q) : ℝ :=
  (∫ w, adwRevenue tie E bid B ρ w j ∂rankMeasure A) +
    ∑ i ∈ S, ∫ w, adwUtility tie E bid B ρ w i ∂rankMeasure A

/-- Definitional unfolding of `adwStarContribution`. -/
theorem adwStarContribution_def {Q A : Type*} [Fintype Q] [Fintype A] (tie : A → ℕ)
    (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ) (ρ : Fin (Fintype.card Q) ≃ Q) (j : A)
    (S : Finset Q) :
    adwStarContribution tie E bid B ρ j S =
      (∫ w, adwRevenue tie E bid B ρ w j ∂rankMeasure A) +
        ∑ i ∈ S, ∫ w, adwUtility tie E bid B ρ w i ∂rankMeasure A := by rfl

end Definitions

section ConditionalProofs

private lemma ae_rankMeasure_injOn_adw {Q A : Type*} [Finite Q] [Fintype A] (E : Set (Q × A))
    (bid : Q → A → ℕ) (B : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B) :
    ∀ᵐ w ∂rankMeasure A, ∀ q : Q, Set.InjOn
      (fun l : A ↦ (bid q l : ℝ) * (1 - rankPrice w l)) {l : A | (q, l) ∈ E} := by
  classical
  rw [isGeneralAdwordsInstance_iff] at hinst
  let c : Q → A → ℝ := fun q l ↦ if (q, l) ∈ E then (bid q l : ℝ) else 1
  have hc : ∀ q l, 0 < c q l := fun q l ↦ by
    simp only [c]; split_ifs with h <;> [exact_mod_cast hinst.1 q l h; exact one_pos]
  filter_upwards [ae_rankMeasure_pairwise_pos_mul_one_sub_exp_ne c hc] with w hw q l₁ h₁ l₂ h₂ heq
  by_contra hne; have hpw := hw q hne
  simp only [c, show (q, l₁) ∈ E from h₁, show (q, l₂) ∈ E from h₂, ↓reduceIte] at hpw
  exact hpw heq

private lemma mergeRankCoord_zero_le_one {A : Type*} (j : A) {wRest : {k : A // k ≠ j} → ℝ}
    (hwRest : ∀ k, wRest k ∈ Set.Ioc (0 : ℝ) 1) (l : A) :
    @mergeRankCoord A (Classical.decEq A) j 0 wRest l ≤ 1 := by
  classical
  by_cases hlj : l = j
  · subst hlj; simp
  · rw [mergeRankCoord_of_ne hlj]; exact (hwRest ⟨l, hlj⟩).2

private lemma integral_exp_sub_one_lt_threshold {b u0 : ℝ} (hb : 0 < b) (hu0 : 0 ≤ u0)
    (hle : u0 ≤ b * (1 - (Real.exp 1)⁻¹)) :
    (∫ x in (0 : ℝ)..1, if u0 < b * (1 - Real.exp (x - 1)) then b * Real.exp (x - 1) else 0) =
      b * (1 - (Real.exp 1)⁻¹) - u0 := by
  have hexp : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr (Real.exp_pos 1)
  have hpos1 : (Real.exp 1)⁻¹ ≤ 1 - u0 / b := by
    have := (div_le_iff₀ hb).mpr (mul_comm (1 - (Real.exp 1)⁻¹) b ▸ hle); linarith
  let t : ℝ := 1 + Real.log (1 - u0 / b)
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by
      have := Real.log_le_log hexp hpos1; rw [Real.log_inv, Real.log_exp] at this; linarith, by
      have := Real.log_le_log (hexp.trans_le hpos1)
        (by linarith [div_nonneg hu0 hb.le] : 1 - u0 / b ≤ 1)
      rw [Real.log_one] at this; linarith⟩
  have hexp_t : Real.exp (t - 1) = 1 - u0 / b := by simp [t, Real.exp_log (hexp.trans_le hpos1)]
  have hfun : (fun x : ℝ ↦ if u0 < b * (1 - Real.exp (x - 1)) then b * Real.exp (x - 1) else 0) =
      fun x : ℝ ↦ b * (if x < t then Real.exp (x - 1) else 0) := funext fun x ↦ by
    have hiff : u0 < b * (1 - Real.exp (x - 1)) ↔ x < t :=
      ((div_lt_iff₀ hb).trans (by rw [mul_comm])).symm.trans (by
        rw [show u0 / b < 1 - Real.exp (x - 1) ↔ Real.exp (x - 1) < Real.exp (t - 1) from by
          rw [hexp_t]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩]
        exact Real.exp_lt_exp.trans (sub_lt_sub_iff_right 1))
    simp only [hiff]; split_ifs <;> ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_exp_sub_one_indicator_Iio htIcc, hexp_t]
  field_simp [hb.ne']; ring

variable {Q A : Type*} [Fintype Q] [Fintype A] (E : Set (Q × A)) (bid : Q → A → ℕ) (B : A → ℕ)
  (ρ : Fin (Fintype.card Q) ≃ Q)

/-- **Tie-breaking independence of No-Surpassing**: `AdwordsNoSurpassingForTie tie` is equivalent to
`AdwordsNoSurpassing` for every `tie : A → ℕ`, since per-query injective effective bids eliminate
all ties along both $\mathcal{R}$ and $\mathcal{R}_j$. -/
theorem adwordsNoSurpassing_iff_of_tie (tie : A → ℕ) :
    AdwordsNoSurpassingForTie tie E bid B ρ ↔ AdwordsNoSurpassing E bid B ρ := by
  have hsym : ∀ (t₁ t₂ : A → ℕ),
      AdwordsNoSurpassingForTie t₁ E bid B ρ → AdwordsNoSurpassingForTie t₂ E bid B ρ := by
    intro t₁ t₂ h j t hjE w hw hinj hstrict l hlE hLpos
    have hu : adwUtilityWithout t₁ E bid B ρ j w (ρ t) =
        adwUtilityWithout t₂ E bid B ρ j w (ρ t) := by
      rw [adwUtilityWithout_def, adwUtilityWithout_def, adwUtility_def, adwUtility_def,
        adwMatching_congr_tie E bid (adwBudgetWithout B j) ρ t₁ t₂ hinj]
    have hL : adwLeftoverAt t₁ E bid B ρ w t.val l = adwLeftoverAt t₂ E bid B ρ w t.val l := by
      rw [adwLeftoverAt_def, adwLeftoverAt_def, adwMatchingAt_congr_tie E bid B ρ t₁ t₂ hinj]
    exact h j t hjE w hw hinj (hu.symm ▸ hstrict) l hlE (hL.symm ▸ hLpos)
  exact ⟨hsym tie (canonicalTie A), hsym (canonicalTie A) tie⟩

/-- Under `IsGeneralAdwordsInstance` and `AdwordsNoSurpassing`, almost surely under `rankMeasure A`
and for every `tie : A → ℕ`, whenever `j` beats the deleted-bidder utility on `ρ t`, `j` strictly
beats every distinct available neighbor `l ≠ j` in run $\mathcal{R}$. -/
theorem ae_adwordsNoSurpassing_lt (tie : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) :
    ∀ᵐ w ∂rankMeasure A, ∀ (j : A) (t : Fin (Fintype.card Q)), (ρ t, j) ∈ E →
      adwUtilityWithout tie E bid B ρ j w (ρ t) < (bid (ρ t) j : ℝ) * (1 - rankPrice w j) →
      ∀ l : A, l ≠ j → (ρ t, l) ∈ E → 0 < adwLeftoverAt tie E bid B ρ w t.val l →
        (bid (ρ t) l : ℝ) * (1 - rankPrice w l) < (bid (ρ t) j : ℝ) * (1 - rankPrice w j) := by
  have hns' := (adwordsNoSurpassing_iff_of_tie E bid B ρ tie).mpr hns
  filter_upwards [ae_rankMeasure_mem_Ioc, ae_rankMeasure_injOn_adw E bid B hinst] with w hw hinj
    j t hjE hstrict l hlj hlE hLpos
  exact lt_of_le_of_ne (hns' j t hjE w hw hinj hstrict l hlE hLpos) fun heq ↦
    hlj (hinj (ρ t) hlE hjE heq)

/-- Expected star contribution `adwStarContribution` is independent of `tie` under
`IsGeneralAdwordsInstance`. -/
theorem adwStarContribution_congr_tie (tie₁ tie₂ : A → ℕ)
    (hinst : IsGeneralAdwordsInstance E bid B) (j : A) (S : Finset Q) :
    adwStarContribution tie₁ E bid B ρ j S = adwStarContribution tie₂ E bid B ρ j S := by
  have hae := ae_rankMeasure_injOn_adw E bid B hinst
  rw [adwStarContribution_def, adwStarContribution_def]; congr 1
  · exact integral_congr_ae (hae.mono fun w hinj ↦ by
      dsimp only
      rw [adwRevenue_def, adwRevenue_def, adwMatching_congr_tie E bid B ρ tie₁ tie₂ hinj])
  · refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (hae.mono fun w hinj ↦ ?_)
    dsimp only; rw [adwUtility_def, adwUtility_def, adwMatching_congr_tie E bid B ρ tie₁ tie₂ hinj]

/-- **Sub-budget star conditional revenue lower bound**: for any
`tie : A → ℕ` and any sub-budget star `(j, S)`, advertiser `j`'s realized revenue dominates the
sum of `bid i j * p_j` over star queries where `j`'s effective bid exceeds `adwTruncThreshold`. -/
theorem adwClaimAlphaGen_of_subBudgetStar (tie : A → ℕ) (j : A) (S : Finset Q)
    (hS : IsSubBudgetStar E bid B j S) (hns : AdwordsNoSurpassing E bid B ρ) {w : A → ℝ}
    (hw : ∀ l : A, w l ∈ Set.Ioc (0 : ℝ) 1)
    (hinj : ∀ q : Q, Set.InjOn (fun l : A ↦ (bid q l : ℝ) * (1 - rankPrice w l))
      {l : A | (q, l) ∈ E}) :
    (∑ i ∈ S, @ite ℝ (adwTruncThreshold tie E bid B ρ j w i <
        (bid i j : ℝ) * (1 - rankPrice w j)) (Classical.propDecidable _)
        ((bid i j : ℝ) * rankPrice w j) 0) ≤ adwRevenue tie E bid B ρ w j := by
  classical
  rw [isSubBudgetStar_iff] at hS
  have hns' := (adwordsNoSurpassing_iff_of_tie E bid B ρ tie).mpr hns
  let M := adwMatching tie E bid B ρ w; have hpPos := rankPrice_pos w j
  by_cases hL : adwLeftover tie E bid B ρ w j = 0
  · have hBle : (B j : ℝ) ≤ ∑ i ∈ matchedQueriesFor M j, (bid i j : ℝ) := by
      rw [adwLeftover_def, adwLeftoverOf_def] at hL; dsimp only [M]
      exact_mod_cast (by omega : B j ≤ ∑ i ∈ matchedQueriesFor (adwMatching tie E bid B ρ w) j,
        bid i j)
    have hSle : (∑ i ∈ S, (bid i j : ℝ)) ≤ (B j : ℝ) := by exact_mod_cast hS.2
    calc _ ≤ ∑ i ∈ S, (bid i j : ℝ) * rankPrice w j := Finset.sum_le_sum fun i _ ↦ by
            split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) hpPos.le]
      _ = (∑ i ∈ S, (bid i j : ℝ)) * rankPrice w j := (Finset.sum_mul S _ _).symm
      _ ≤ _ := by rw [adwRevenue_def, adwRevenueOf_def, ← Finset.sum_mul]
                  exact mul_le_mul_of_nonneg_right (hSle.trans hBle) hpPos.le
  · have hLpos := Nat.pos_of_ne_zero hL
    have hmem : ∀ i ∈ S, adwTruncThreshold tie E bid B ρ j w i <
        (bid i j : ℝ) * (1 - rankPrice w j) → i ∈ matchedQueriesFor M j := fun i hiS hlt ↦ by
      have hstrict : adwUtilityWithout tie E bid B ρ j w i <
          (bid i j : ℝ) * (1 - rankPrice w j) := by
        by_contra hge; rw [not_lt] at hge
        have hexp : (Real.exp 1)⁻¹ ≤ rankPrice w j := by
          rw [rankPrice_def, ← Real.exp_neg]; exact Real.exp_le_exp.mpr (by linarith [(hw j).1])
        rw [adwTruncThreshold_def] at hlt
        exact absurd (lt_of_le_of_lt (le_min hge (mul_le_mul_of_nonneg_left (sub_le_sub_left hexp 1)
          (Nat.cast_nonneg (bid i j)))) hlt) (lt_irrefl _)
      let t := ρ.symm i; have hti := ρ.apply_symm_apply i
      have hL_t : 0 < adwLeftoverAt tie E bid B ρ w t.val j := by
        rw [adwLeftover_def, adwMatching_def, ← adwLeftoverAt_def] at hLpos
        exact lt_of_lt_of_le hLpos (adwLeftoverAt_antitone tie E bid B ρ w t.isLt.le j)
      have hstep : adwStepChoice tie E bid w (ρ t) (adwLeftoverAt tie E bid B ρ w t.val) =
          some j := by
        rw [adwStepChoice_def]; exact chooseBest_eq_some_of_forall_lt tie ⟨hti ▸ hS.1 i hiS, hL_t⟩
          fun l hl hlj ↦ lt_of_le_of_ne (hns' j t (hti ▸ hS.1 i hiS) w hw hinj (hti ▸ hstrict) l
            hl.1 hl.2) fun heq ↦ hlj (hinj (ρ t) hl.1 (hti ▸ hS.1 i hiS) heq)
      rw [← hti]; exact mem_matchedQueriesFor.mpr ((adwMatching_mem_iff _ _ _ _ _ w t j).mpr hstep)
    rw [(Finset.sum_filter (s := S) (p := fun i ↦ adwTruncThreshold tie E bid B ρ j w i <
        (bid i j : ℝ) * (1 - rankPrice w j)) (f := fun i ↦ (bid i j : ℝ) * rankPrice w j)).symm,
      adwRevenue_def, adwRevenueOf_def]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ let hfi := Finset.mem_filter.mp hi; hmem i hfi.1 hfi.2)
      fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _) hpPos.le

/-- **Claim `\label{claim.alpha-gen}`**: conditional revenue lower bound for a `B j`-star. -/
theorem adwClaimAlphaGen (j : A) (S : Finset Q) (hS : IsBudgetStar E bid B j S)
    (hns : AdwordsNoSurpassing E bid B ρ) {w : A → ℝ} (hw : ∀ l : A, w l ∈ Set.Ioc (0 : ℝ) 1)
    (hinj : ∀ q : Q, Set.InjOn (fun l : A ↦ (bid q l : ℝ) * (1 - rankPrice w l))
      {l : A | (q, l) ∈ E}) :
    (∑ i ∈ S, @ite ℝ (adwTruncThreshold (canonicalTie A) E bid B ρ j w i <
        (bid i j : ℝ) * (1 - rankPrice w j)) (Classical.propDecidable _)
        ((bid i j : ℝ) * rankPrice w j) 0) ≤ adwRevenue (canonicalTie A) E bid B ρ w j := by
  exact adwClaimAlphaGen_of_subBudgetStar E bid B ρ (canonicalTie A) j S hS.isSubBudgetStar hns
    hw hinj

/-- **Sub-budget Star Lemma (`\label{lem.B-star-gen}` generalized)**: for any `tie : A → ℕ` and any
sub-budget star `(j, S)`, expected star contribution is at least `(∑ i ∈ S, bid i j) * (1 - e⁻¹)`.
-/
theorem adwSubBudgetStarGen (tie : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) (j : A) (S : Finset Q)
    (hS : IsSubBudgetStar E bid B j S) :
    ((∑ i ∈ S, bid i j : ℕ) : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      adwStarContribution tie E bid B ρ j S := by
  classical
  rw [adwStarContribution_congr_tie E bid B ρ tie (canonicalTie A) hinst j S]
  have hinst' := isGeneralAdwordsInstance_iff.mp hinst
  have hS' := isSubBudgetStar_iff.mp hS
  let ct := canonicalTie A
  let f : Q → (A → ℝ) → ℝ := fun i w ↦ if adwTruncThreshold ct E bid B ρ j w i <
      (bid i j : ℝ) * (1 - rankPrice w j) then (bid i j : ℝ) * rankPrice w j else 0
  have hf_int : ∀ i : Q, Integrable (f i) (rankMeasure A) := fun i ↦
    integrable_rankMeasure_of_ae_bound (Measurable.ite (measurableSet_lt
      (measurable_adwTruncThreshold ct E bid B ρ j i) (measurable_const.mul (measurable_const.sub
      (measurable_rankPrice j)))) (measurable_const.mul (measurable_rankPrice j)) measurable_const)
      (bid i j : ℝ) (ae_rankMeasure_mem_Ioc.mono fun w hw ↦ by
        simp only [f]; split_ifs
        · rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (rankPrice_pos w j).le)]
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) (rankPrice_le_one_of_le_one (hw j).2)
        · simp)
  have hrev_lb : (∑ i ∈ S, ∫ w, f i w ∂rankMeasure A) ≤
      ∫ w, adwRevenue ct E bid B ρ w j ∂rankMeasure A := by
    rw [← integral_finsetSum S fun i _ ↦ hf_int i]
    exact integral_mono_ae (integrable_finsetSum S fun i _ ↦ hf_int i) (integrable_adwRevenue ct
      E bid B ρ j) ((ae_rankMeasure_mem_Ioc.and (ae_rankMeasure_injOn_adw E bid B hinst)).mono
      fun w hw ↦ adwClaimAlphaGen_of_subBudgetStar E bid B ρ ct j S hS hns hw.1 hw.2)
  have hf_eq : ∀ i ∈ S, ∫ w, f i w ∂rankMeasure A = (bid i j : ℝ) * (1 - (Real.exp 1)⁻¹) -
      ∫ w, adwTruncThreshold ct E bid B ρ j w i ∂rankMeasure A := fun i hiS ↦ by
    have hb : (0 : ℝ) < (bid i j : ℝ) := by exact_mod_cast hinst'.1 i j (hS'.1 i hiS)
    have h0_int : Integrable (fun wRest : {k : A // k ≠ j} → ℝ ↦ adwTruncThreshold ct
        E bid B ρ j (mergeRankCoord j 0 wRest) i) (rankMeasure {k : A // k ≠ j}) :=
      integrable_rankMeasure_of_ae_bound ((measurable_adwTruncThreshold ct E bid B ρ j i).comp
        ((measurable_mergeRankCoord j).comp (measurable_const.prodMk measurable_id))) (bid i j)
        (ae_rankMeasure_mem_Ioc.mono fun wRest hwRest ↦ by
          rw [Real.norm_of_nonneg (adwTruncThreshold_nonneg ct E bid B ρ j
            (mergeRankCoord_zero_le_one j hwRest) i)]
          exact (adwTruncThreshold_le_cap ct E bid B ρ j _ i).trans (mul_le_of_le_one_right
            (Nat.cast_nonneg _) (by linarith [inv_nonneg.mpr (Real.exp_pos 1).le])))
    rw [integral_rankMeasure_split j (hf_int i), integral_rankMeasure_split j
        (integrable_adwTruncThreshold ct E bid B ρ j i), integral_congr_ae
        (ae_rankMeasure_mem_Ioc.mono fun wRest hwRest ↦ by
          simpa only [f, adwTruncThreshold_mergeRankCoord, rankPrice_def, mergeRankCoord_self]
            using integral_exp_sub_one_lt_threshold hb (adwTruncThreshold_nonneg ct E bid B ρ j
              (mergeRankCoord_zero_le_one j hwRest) i) (adwTruncThreshold_le_cap ct E bid B ρ j
              _ i)), show (fun wRest : {k : A // k ≠ j} → ℝ ↦ ∫ x in (0 : ℝ)..1,
        adwTruncThreshold ct E bid B ρ j (mergeRankCoord j x wRest) i) = fun wRest ↦
        adwTruncThreshold ct E bid B ρ j (mergeRankCoord j 0 wRest) i from funext fun wRest ↦ by
          simp_rw [adwTruncThreshold_mergeRankCoord ct E bid B ρ j _ wRest i]; simp,
      integral_sub (integrable_const _) h0_int, integral_const]; simp [Measure.real]
  have hu_le : ∀ i ∈ S, ∫ w, adwTruncThreshold ct E bid B ρ j w i ∂rankMeasure A ≤
      ∫ w, adwUtility ct E bid B ρ w i ∂rankMeasure A := fun i _ ↦
    integral_mono_ae (integrable_adwTruncThreshold ct E bid B ρ j i) (integrable_adwUtility ct
      E bid B ρ i) (ae_rankMeasure_mem_Ioc.mono fun w hw ↦ adwTruncThreshold_le_adwUtility E bid B
      ρ (injective_canonicalTie A) j (fun l ↦ (hw l).2) i)
  rw [adwStarContribution_def]
  calc ((∑ i ∈ S, bid i j : ℕ) : ℝ) * (1 - (Real.exp 1)⁻¹) =
          ∑ i ∈ S, ((bid i j : ℝ) * (1 - (Real.exp 1)⁻¹)) := by
            push_cast; exact Finset.sum_mul S _ _
    _ = (∑ i ∈ S, ∫ w, f i w ∂rankMeasure A) +
          ∑ i ∈ S, ∫ w, adwTruncThreshold ct E bid B ρ j w i ∂rankMeasure A := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i hi ↦ by rw [hf_eq i hi]; ring
    _ ≤ _ := add_le_add hrev_lb (Finset.sum_le_sum hu_le)

/-- Arbitrary-tie variant of **Key Lemma `\label{lem.B-star-gen}`** for a `B j`-star. -/
theorem adwBStarGen_of_tie (tie : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) (j : A) (S : Finset Q) (hS : IsBudgetStar E bid B j S) :
    (B j : ℝ) * (1 - (Real.exp 1)⁻¹) ≤ adwStarContribution tie E bid B ρ j S := by
  have h := adwSubBudgetStarGen E bid B ρ tie hinst hns j S hS.isSubBudgetStar
  rwa [(isBudgetStar_iff.mp hS).2] at h

/-- **Key Lemma**: every `B j`-star `S` contributes at least
`B j * (1 - e⁻¹)` in expectation. -/
theorem adwBStarGen (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) (j : A) (S : Finset Q) (hS : IsBudgetStar E bid B j S) :
    (B j : ℝ) * (1 - (Real.exp 1)⁻¹) ≤ adwStarContribution (canonicalTie A) E bid B ρ j S := by
  exact adwBStarGen_of_tie E bid B ρ (canonicalTie A) hinst hns j S hS

/-- **Main Adwords Lemma for arbitrary budget-feasible matchings**: for every `tie : A → ℕ` and
every budget-feasible offline
matching `P`, expected `W + W_f` is at least `(1 - e⁻¹) * w(P)`. -/
theorem adwLemma_of_feasible (tie : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) {P : Finset (Q × A)}
    (hfeas : IsFeasibleAdwordsMatching E bid B P) :
    (1 - (Real.exp 1)⁻¹) * (adwordsWeight bid P : ℝ) ≤
      ∫ w, ((adwRealMoney tie E bid B ρ w : ℝ) +
        (adwFakeMoney tie E bid B ρ w : ℝ)) ∂rankMeasure A := by
  obtain ⟨hP, hBle⟩ := isFeasibleAdwordsMatching_iff.mp hfeas
  have hP_eq : ∑ j : A, ((∑ i ∈ matchedQueriesFor P j, bid i j : ℕ) : ℝ) * (1 - (Real.exp 1)⁻¹) =
      (1 - (Real.exp 1)⁻¹) * (adwordsWeight bid P : ℝ) := by
    rw [← Finset.sum_mul, mul_comm, adwordsWeight_def, sum_queryMatching_eq_sum_fiber P bid]
    push_cast; rfl
  have hsum_u := sum_matchedQueriesFor_le_sum_univ hP fun i ↦
    integral_nonneg_of_ae (ae_rankMeasure_mem_Ioc.mono fun w hw ↦
      adwUtility_nonneg tie E bid B ρ (fun l ↦ (hw l).2) i)
  rw [← hP_eq, adw_additivity]
  have h1 : ∑ j : A, ((∑ i ∈ matchedQueriesFor P j, bid i j : ℕ) : ℝ) * (1 - (Real.exp 1)⁻¹) ≤
      ∑ j : A, adwStarContribution tie E bid B ρ j (matchedQueriesFor P j) :=
    Finset.sum_le_sum fun j _ ↦ adwSubBudgetStarGen E bid B ρ tie hinst hns j _
      (isSubBudgetStar_iff.mpr
        ⟨fun i hi ↦ (isQueryMatching_iff.mp hP).1 (i, j) (mem_matchedQueriesFor.mp hi), hBle j⟩)
  simp only [adwStarContribution_def, Finset.sum_add_distrib] at h1; linarith [hsum_u]

/-- Arbitrary-tie variant of `adwLemma` for a complete offline matching `P`. -/
theorem adwLemma_of_tie (tie : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) {P : Finset (Q × A)}
    (hcomp : IsCompleteAdwordsMatching E bid B P) :
    (1 - (Real.exp 1)⁻¹) * (adwordsWeight bid P : ℝ) ≤
      ∫ w, ((adwRealMoney tie E bid B ρ w : ℝ) +
        (adwFakeMoney tie E bid B ρ w : ℝ)) ∂rankMeasure A := by
  exact adwLemma_of_feasible E bid B ρ tie hinst hns hcomp.isFeasibleAdwordsMatching

/-- **Main Adwords Lemma**: under `AdwordsNoSurpassing`, expected total
real plus fake money spent by Algorithm $\mathcal{A}_3$ is at least `(1 - e⁻¹) * w(P)`. -/
theorem adwLemma (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) {P : Finset (Q × A)}
    (hcomp : IsCompleteAdwordsMatching E bid B P) :
    (1 - (Real.exp 1)⁻¹) * (adwordsWeight bid P : ℝ) ≤
      ∫ w, ((adwRealMoney (canonicalTie A) E bid B ρ w : ℝ) +
        (adwFakeMoney (canonicalTie A) E bid B ρ w : ℝ)) ∂rankMeasure A := by
  exact adwLemma_of_tie E bid B ρ (canonicalTie A) hinst hns hcomp

/-- Combined statement of **Lemma `\label{lem.Adwords}`** (`Adwords.tex`, lines 226–231): Algorithm
$\mathcal{A}_3$ achieves expected `W + W_f ≥ (1 - e⁻¹) * w(P)` and uses a budget-oblivious step
rule at every query. -/
theorem adwLemma_budgetOblivious (tie : A → ℕ) (hinst : IsGeneralAdwordsInstance E bid B)
    (hns : AdwordsNoSurpassing E bid B ρ) {P : Finset (Q × A)}
    (hfeas : IsFeasibleAdwordsMatching E bid B P) :
    (1 - (Real.exp 1)⁻¹) * (adwordsWeight bid P : ℝ) ≤
      (∫ w, ((adwRealMoney tie E bid B ρ w : ℝ) +
        (adwFakeMoney tie E bid B ρ w : ℝ)) ∂rankMeasure A) ∧
      ∀ (w : A → ℝ) (i : Q), IsBudgetObliviousStep (adwStepChoice tie E bid w i) := by
  exact ⟨adwLemma_of_feasible E bid B ρ tie hinst hns hfeas,
    fun w i ↦ isBudgetObliviousStep_adwStepChoice tie E bid w i⟩

end ConditionalProofs

end Papers.arxiv_2107_10777
