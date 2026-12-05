module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Siew, Kun Guo, Desmond Cai, Lingxiang
   Li, Tony Q. S. Quek, "Let's Share VMs: Optimal Placement and Pricing across Base Stations in
   MEC Systems", arXiv:2101.06129 (v1), https://arxiv.org/abs/2101.06129. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Function.Basic
public import Papers.arxiv_2101_06129.SystemModel

import Mathlib.Tactic.Linarith

/-!
# Auction Pricing Mechanisms (`OPA` and `iCAT` Core)

Formalizes the Optimal Pricing Auction (`OPA`) and the core pruning/confluence dynamics and
revenue identity of the Incentive Compatible Truthful Auction (`iCAT`) for the single-base-station
normalized pricing subproblem (`NP-k`) under standard Lean axioms:

1. **Optimal Pricing Auction (`OPA`)**: selects a revenue-maximizing price from the submitted bid
   support, achieving exact global optimality (`bsOptRev`) when users bid truthfully, together with
   the strict revenue drop inequality below any active bid support point.
2. **Incentive Compatible Truthful Auction (`iCAT`) Core**: iteratively prunes users unwilling to
   pay the posted price `R / min (∑ i ∈ S, r i) v`. We prove order-independence (confluence) of
   arbitrary single-user removal sequences to the greatest accepting subset `icatWinners`, along
   with the exact price/revenue identity `bsRevenue_icatPrice_eq_icatRevenue`.

## Main declarations

- `Papers.arxiv_2101_06129.bsDemand_congr`, `Papers.arxiv_2101_06129.bsRevenue_congr`,
  `Papers.arxiv_2101_06129.bsDemand_eq_of_no_val_in_Ico`,
  `Papers.arxiv_2101_06129.bsRevenue_lt_of_no_val_in_Ico`: base-station revenue congruence and
  strict sub-bid revenue drop inequality.
- `Papers.arxiv_2101_06129.opaPrice`, `Papers.arxiv_2101_06129.opaRevenue`,
  `Papers.arxiv_2101_06129.opaRevenue_eq_bsOptRev`,
  `Papers.arxiv_2101_06129.opa_optimal_of_truthful`: `OPA` mechanism and optimality.
- `Papers.arxiv_2101_06129.icatPostedPrice`, `Papers.arxiv_2101_06129.ICatAccepts`,
  `Papers.arxiv_2101_06129.icatPruneStep`, `Papers.arxiv_2101_06129.ICatSingleStep`,
  `Papers.arxiv_2101_06129.icatWinners`,
  `Papers.arxiv_2101_06129.icatWinners_subset_icatPruneStep`,
  `Papers.arxiv_2101_06129.isGreatest_acceptingSubset_icatWinners`,
  `Papers.arxiv_2101_06129.icatSingleStep_terminates_eq_icatWinners`,
  `Papers.arxiv_2101_06129.icatSingleStep_normalForm_eq_icatWinners`: `iCAT` pruning and
  order-independence / confluence.
- `Papers.arxiv_2101_06129.icatPrice`, `Papers.arxiv_2101_06129.icatRevenue`,
  `Papers.arxiv_2101_06129.bsRevenue_icatPrice_eq_icatRevenue`: `iCAT` price and realized
  revenue characterization.

## Source correspondence

- `main.tex` (`arXiv:2101.06129v1`, Section V
  ``):
  - Subsection V-A (`OPA`, Algorithm 1 ``, Equation ``,
    Theorem 2 ``): `opaPrice`, `opaRevenue`, `opa_optimal_of_truthful`,
    `opaRevenue_eq_bsOptRev`, `bsRevenue_lt_of_no_val_in_Ico`.
  - Subsection V-B (`iCAT`, Algorithm 2 ``): `icatPostedPrice`,
    `ICatAccepts`, `icatPruneStep`, `ICatSingleStep`, `icatWinners`,
    `icatSingleStep_terminates_eq_icatWinners`, `icatSingleStep_normalForm_eq_icatWinners`,
    `icatPrice`, `icatRevenue`, `bsRevenue_icatPrice_eq_icatRevenue`.

## Formalization Notes

None for `OPA` or the `iCAT` pruning algorithm; see `IcatGuarantees.lean` for Theorem 4 notes.
-/

@[expose] public section

namespace Papers.arxiv_2101_06129

open scoped BigOperators
open Finset

section Helpers

variable {ι : Type*}

/-- Base-station demand depends only on user valuations within `U`. -/
lemma bsDemand_congr {U : Finset ι} (r : ι → ℕ) {u₁ u₂ : ι → ℝ}
    (hu : ∀ i ∈ U, u₁ i = u₂ i) (p : ℝ) : bsDemand U r u₁ p = bsDemand U r u₂ p := by
  rw [bsDemand_def, bsDemand_def]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [hu i hi]

/-- Base-station revenue depends only on user valuations within `U`. -/
lemma bsRevenue_congr {U : Finset ι} (r : ι → ℕ) {u₁ u₂ : ι → ℝ}
    (hu : ∀ i ∈ U, u₁ i = u₂ i) (v : ℕ) (p : ℝ) :
    bsRevenue U r u₁ v p = bsRevenue U r u₂ v p := by
  rw [bsRevenue_def, bsRevenue_def, bsDemand_congr r hu p]

/-- Base-station demand is unchanged between `p` and `b` when `p ≤ b` and no user in `U` has
valuation in `[p, b)`. -/
lemma bsDemand_eq_of_no_val_in_Ico {U : Finset ι} (r : ι → ℕ) (u : ι → ℝ) {p b : ℝ}
    (hpb : p ≤ b) (hno : ∀ j ∈ U, u j ∉ Set.Ico p b) :
    bsDemand U r u p = bsDemand U r u b := by
  rw [bsDemand_def, bsDemand_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjno := hno j hj
  rw [Set.mem_Ico, not_and_or, not_lt] at hjno
  by_cases hbj : b ≤ u j
  · simp [hpb.trans hbj, hbj]
  · have hpj : ¬ p ≤ u j := hjno.elim id fun hle _ ↦ hbj hle
    simp [hpj, hbj]

/-- Strict sub-bid revenue drop inequality: lowering the posted price strictly below `b` without
crossing any user valuation in `U` strictly decreases base-station revenue whenever supply and
demand at `b` are positive. -/
theorem bsRevenue_lt_of_no_val_in_Ico (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ)
    {p b : ℝ} (hpb : p < b) (hno : ∀ j ∈ U, u j ∉ Set.Ico p b)
    (hv : 0 < v) (hdem : 0 < bsDemand U r u b) :
    bsRevenue U r u v p < bsRevenue U r u v b := by
  rw [bsRevenue_def, bsRevenue_def, bsDemand_eq_of_no_val_in_Ico r u hpb.le hno]
  exact mul_lt_mul_of_pos_right hpb (lt_min hdem (Nat.cast_pos.mpr hv))

end Helpers

/-! ### 1. Optimal Pricing Auction (`OPA`) -/

section OPA

variable {ι : Type*}

/-- Posted unit VM price selected by the Optimal Pricing Auction (`OPA`): chooses a maximizer of
`bsRevenue U r b v` over the submitted bid support `U.image b` when `U` is nonempty, and `0`
when `U = ∅`. -/
noncomputable def opaPrice (U : Finset ι) (r : ι → ℕ) (b : ι → ℝ) (v : ℕ) : ℝ :=
  if hU : U.Nonempty then
    Classical.choose (Finset.exists_mem_eq_sup' (hU.image b) (bsRevenue U r b v))
  else 0

/-- Definitional expansion of `opaPrice`. -/
lemma opaPrice_def (U : Finset ι) (r : ι → ℕ) (b : ι → ℝ) (v : ℕ) :
    opaPrice U r b v = if hU : U.Nonempty then
      Classical.choose (Finset.exists_mem_eq_sup' (hU.image b) (bsRevenue U r b v)) else 0 := rfl

/-- `opaPrice` on the empty user set equals `0`. -/
@[simp, grind =]
lemma opaPrice_empty (r : ι → ℕ) (b : ι → ℝ) (v : ℕ) : opaPrice (∅ : Finset ι) r b v = 0 := by
  rw [opaPrice_def, dite_eq_right Finset.not_nonempty_empty]

/-- When `U` is nonempty, `opaPrice U r b v` belongs to the submitted bid set `U.image b`. -/
lemma opaPrice_mem_image (U : Finset ι) (r : ι → ℕ) (b : ι → ℝ) (v : ℕ) (hU : U.Nonempty) :
    opaPrice U r b v ∈ U.image b := by
  rw [opaPrice_def, dite_eq_left hU]
  exact (Classical.choose_spec
    (Finset.exists_mem_eq_sup' (hU.image b) (bsRevenue U r b v))).1

/-- `opaPrice U r b v` is nonnegative provided all bids in `U` are nonnegative. -/
lemma opaPrice_nonneg (U : Finset ι) (r : ι → ℕ) {b : ι → ℝ} (hb : ∀ i ∈ U, 0 ≤ b i) (v : ℕ) :
    0 ≤ opaPrice U r b v := by
  by_cases hU : U.Nonempty
  · obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp (opaPrice_mem_image U r b v hU)
    exact heq ▸ hb i hi
  · rw [opaPrice_def, dite_eq_right hU]

/-- Realized base-station revenue under `OPA`. -/
noncomputable def opaRevenue (U : Finset ι) (r : ι → ℕ) (b : ι → ℝ) (v : ℕ) : ℝ :=
  bsRevenue U r b v (opaPrice U r b v)

/-- Definitional expansion of `opaRevenue`. -/
lemma opaRevenue_def (U : Finset ι) (r : ι → ℕ) (b : ι → ℝ) (v : ℕ) :
    opaRevenue U r b v = bsRevenue U r b v (opaPrice U r b v) := rfl

/-- When `U` is nonempty, `opaRevenue U r b v` equals the supremum of `bsRevenue U r b v` over
`U.image b`. -/
lemma opaRevenue_eq_sup' (U : Finset ι) (r : ι → ℕ) (b : ι → ℝ) (v : ℕ) (hU : U.Nonempty) :
    opaRevenue U r b v = (U.image b).sup' (hU.image b) (bsRevenue U r b v) := by
  rw [opaRevenue_def, opaPrice_def, dite_eq_left hU]
  exact (Classical.choose_spec
    (Finset.exists_mem_eq_sup' (hU.image b) (bsRevenue U r b v))).2.symm

/-- Every bid `b i` (`i ∈ U`) yields revenue at most `opaRevenue U r b v`. -/
lemma bsRevenue_le_opaRevenue {U : Finset ι} (r : ι → ℕ) (b : ι → ℝ) (v : ℕ)
    {i : ι} (hi : i ∈ U) : bsRevenue U r b v (b i) ≤ opaRevenue U r b v := by
  rw [opaRevenue_eq_sup' U r b v ⟨i, hi⟩]
  exact Finset.le_sup' (bsRevenue U r b v) (Finset.mem_image_of_mem b hi)

/-- `opaRevenue` is nonnegative whenever all bids in `U` are nonnegative. -/
lemma opaRevenue_nonneg (U : Finset ι) (r : ι → ℕ) {b : ι → ℝ}
    (hb : ∀ i ∈ U, 0 ≤ b i) (v : ℕ) : 0 ≤ opaRevenue U r b v :=
  bsRevenue_nonneg U r b v (opaPrice_nonneg U r hb v)

/-- `opaRevenue` never exceeds the optimal pricing revenue `bsOptRev`. -/
lemma opaRevenue_le_bsOptRev (U : Finset ι) (r : ι → ℕ) (b : ι → ℝ) (v : ℕ) :
    opaRevenue U r b v ≤ bsOptRev U r b v :=
  bsRevenue_le_bsOptRev U r b v (opaPrice U r b v)

/-- `opaRevenue` equals `bsOptRev` whenever all bids in `U` are nonnegative. -/
theorem opaRevenue_eq_bsOptRev (U : Finset ι) (r : ι → ℕ) {b : ι → ℝ}
    (hb : ∀ i ∈ U, 0 ≤ b i) (v : ℕ) : opaRevenue U r b v = bsOptRev U r b v := by
  refine le_antisymm (opaRevenue_le_bsOptRev U r b v) ?_
  rw [bsOptRev_def]
  refine Finset.sup'_le _ _ fun p hp ↦ ?_
  rw [candidatePrices_def] at hp
  rcases Finset.mem_insert.mp hp with rfl | himg
  · rw [bsRevenue_zero]; exact opaRevenue_nonneg U r hb v
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg; exact bsRevenue_le_opaRevenue r b v hi

/-- `opaRevenue` depends only on bids within `U`. -/
lemma opaRevenue_congr {U : Finset ι} (r : ι → ℕ) {b₁ b₂ : ι → ℝ}
    (hb : ∀ i ∈ U, b₁ i = b₂ i) (v : ℕ) : opaRevenue U r b₁ v = opaRevenue U r b₂ v := by
  by_cases hU : U.Nonempty
  · rw [opaRevenue_eq_sup' U r b₁ v hU, opaRevenue_eq_sup' U r b₂ v hU]
    have himg : U.image b₁ = U.image b₂ := Finset.image_congr hb
    refine le_antisymm (Finset.sup'_le _ _ fun p hp ↦ ?_) (Finset.sup'_le _ _ fun p hp ↦ ?_)
    · rw [bsRevenue_congr r hb v p]; exact Finset.le_sup' (bsRevenue U r b₂ v) (himg ▸ hp)
    · rw [← bsRevenue_congr r hb v p]; exact Finset.le_sup' (bsRevenue U r b₁ v) (himg.symm ▸ hp)
  · rw [Finset.not_nonempty_iff_eq_empty] at hU; subst hU
    simp [opaRevenue_def, bsRevenue_def, bsDemand_def]

/-- Optimality of `OPA` under truthful bidding: when `U` is nonempty, true valuations are
nonnegative, and `b i = u i` for all `i ∈ U`, `opaPrice U r b v` lies in `U.image b`, maximizes
`bsRevenue U r u v` over all real prices, and achieves `opaRevenue U r b v = bsOptRev U r u v`. -/
theorem opa_optimal_of_truthful (U : Finset ι) (r : ι → ℕ) {u b : ι → ℝ}
    (hU : U.Nonempty) (hu : ∀ i ∈ U, 0 ≤ u i) (hb : ∀ i ∈ U, b i = u i) (v : ℕ) :
    opaPrice U r b v ∈ U.image b ∧
      IsGreatest ((bsRevenue U r u v) '' Set.univ) (bsRevenue U r u v (opaPrice U r b v)) ∧
      opaRevenue U r b v = bsOptRev U r u v := by
  have hb0 : ∀ i ∈ U, 0 ≤ b i := fun i hi ↦ (hb i hi) ▸ hu i hi
  have hrev_eq : bsRevenue U r u v (opaPrice U r b v) = bsOptRev U r u v := by
    calc bsRevenue U r u v (opaPrice U r b v)
        = bsRevenue U r b v (opaPrice U r b v) :=
          bsRevenue_congr r (fun i hi ↦ (hb i hi).symm) v _
      _ = opaRevenue U r b v := (opaRevenue_def U r b v).symm
      _ = bsOptRev U r b v := opaRevenue_eq_bsOptRev U r hb0 v
      _ = bsOptRev U r u v := by
          refine le_antisymm ?_ ?_
          · obtain ⟨p, _, hp⟩ := (isGreatest_bsRevenue_univ U r b v).1
            rw [← hp, bsRevenue_congr r hb v p]; exact bsRevenue_le_bsOptRev U r u v p
          · obtain ⟨p, _, hp⟩ := (isGreatest_bsRevenue_univ U r u v).1
            rw [← hp, bsRevenue_congr r (fun i hi ↦ (hb i hi).symm) v p]
            exact bsRevenue_le_bsOptRev U r b v p
  refine ⟨opaPrice_mem_image U r b v hU, hrev_eq ▸ isGreatest_bsRevenue_univ U r u v, ?_⟩
  rw [opaRevenue_def, bsRevenue_congr r hb v _, hrev_eq]

end OPA

/-! ### 2. Incentive Compatible Truthful Auction (`iCAT`) Core -/

section ICAT

variable {ι : Type*}

/-- Posted unit VM price in `iCAT` for active user set `S`, request profile `r`, supply `v`,
and target revenue `R`: `R / min (∑ i ∈ S, r i) v`. -/
noncomputable def icatPostedPrice (S : Finset ι) (r : ι → ℕ) (v : ℕ) (R : ℝ) : ℝ :=
  R / min (∑ i ∈ S, (r i : ℝ)) (v : ℝ)

/-- Definitional expansion of `icatPostedPrice`. -/
lemma icatPostedPrice_def (S : Finset ι) (r : ι → ℕ) (v : ℕ) (R : ℝ) :
    icatPostedPrice S r v R = R / min (∑ i ∈ S, (r i : ℝ)) (v : ℝ) := rfl

/-- `icatPostedPrice` at target revenue `0` equals `0`. -/
@[simp, grind =]
lemma icatPostedPrice_zero (S : Finset ι) (r : ι → ℕ) (v : ℕ) :
    icatPostedPrice S r v 0 = 0 := by simp [icatPostedPrice_def]

/-- `icatPostedPrice` is nonnegative whenever `0 ≤ R`. -/
lemma icatPostedPrice_nonneg (S : Finset ι) (r : ι → ℕ) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ icatPostedPrice S r v R :=
  div_nonneg hR (le_min (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg v))

/-- `icatPostedPrice` is antitone in the active user set `S` when `0 ≤ R` and the smaller set
has positive capacity if `0 < R`. -/
lemma icatPostedPrice_anti_of_subset {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) (r : ι → ℕ) (v : ℕ)
    {R : ℝ} (hR : 0 ≤ R) (hguard : 0 < R → 0 < min (∑ j ∈ S₁, (r j : ℝ)) (v : ℝ)) :
    icatPostedPrice S₂ r v R ≤ icatPostedPrice S₁ r v R := by
  rw [icatPostedPrice_def, icatPostedPrice_def]
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp
  · have hsum : ∑ j ∈ S₁, (r j : ℝ) ≤ ∑ j ∈ S₂, (r j : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ Nat.cast_nonneg _
    exact div_le_div_of_nonneg_left hR (hguard hRpos) (min_le_min_right (v : ℝ) hsum)

/-- User `i` accepts the `iCAT` offer on active set `S` with valuation `u i` when the available
resource cap `min (∑ j ∈ S, r j) v` is positive whenever `0 < R` (guarding totalized division by
`0`) and `icatPostedPrice S r v R ≤ u i`. -/
def ICatAccepts (S : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) (i : ι) : Prop :=
  (0 < R → 0 < min (∑ j ∈ S, (r j : ℝ)) (v : ℝ)) ∧ icatPostedPrice S r v R ≤ u i

/-- Definitional expansion of `ICatAccepts`. -/
lemma icatAccepts_def (S : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) (i : ι) :
    ICatAccepts S r u v R i ↔
      (0 < R → 0 < min (∑ j ∈ S, (r j : ℝ)) (v : ℝ)) ∧ icatPostedPrice S r v R ≤ u i := Iff.rfl

/-- Acceptance in `iCAT` is monotone in the active set `S` when `0 ≤ R`. -/
lemma icatAccepts_mono {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) {R : ℝ} (hR : 0 ≤ R) {i : ι} (hi : ICatAccepts S₁ r u v R i) :
    ICatAccepts S₂ r u v R i := by
  rw [icatAccepts_def] at hi ⊢
  refine ⟨fun hRpos ↦ ?_, (icatPostedPrice_anti_of_subset hS r v hR hi.1).trans hi.2⟩
  have hsum : ∑ j ∈ S₁, (r j : ℝ) ≤ ∑ j ∈ S₂, (r j : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ Nat.cast_nonneg _
  exact lt_of_lt_of_le (hi.1 hRpos) (min_le_min_right (v : ℝ) hsum)

/-- Simultaneous pruning round in `iCAT`: retains all users in `S` who accept the posted price
for `S`. -/
noncomputable def icatPruneStep (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ)
    (S : Finset ι) : Finset ι :=
  @Finset.filter ι (fun i ↦ ICatAccepts S r u v R i) (Classical.decPred _) S

/-- Definitional expansion of `icatPruneStep`. -/
lemma icatPruneStep_def (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) (S : Finset ι) :
    icatPruneStep r u v R S =
      @Finset.filter ι (fun i ↦ ICatAccepts S r u v R i) (Classical.decPred _) S := rfl

/-- Membership characterization for `icatPruneStep`. -/
@[simp, grind =]
lemma mem_icatPruneStep (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) (S : Finset ι) (i : ι) :
    i ∈ icatPruneStep r u v R S ↔ i ∈ S ∧ ICatAccepts S r u v R i := by
  classical
  rw [icatPruneStep_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _) S i

/-- Each simultaneous pruning round produces a subset of the current active set. -/
lemma icatPruneStep_subset (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) (S : Finset ι) :
    icatPruneStep r u v R S ⊆ S := fun _ hi ↦ (mem_icatPruneStep r u v R S _).mp hi |>.1

/-- A set `S` is a fixed point of `icatPruneStep` iff every user in `S` accepts the offer for `S`.
-/
lemma icatPruneStep_eq_self_iff (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) (S : Finset ι) :
    icatPruneStep r u v R S = S ↔ ∀ i ∈ S, ICatAccepts S r u v R i := by
  simp [Finset.ext_iff, mem_icatPruneStep]

/-- Single-user removal step in `iCAT`: removes one rejecting user `i ∈ S` to form `S.erase i`.
-/
def ICatSingleStep [DecidableEq ι] (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ)
    (S S' : Finset ι) : Prop :=
  ∃ i ∈ S, ¬ ICatAccepts S r u v R i ∧ S' = S.erase i

/-- Definitional expansion of `ICatSingleStep`. -/
lemma icatSingleStep_def [DecidableEq ι] (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ)
    (S S' : Finset ι) :
    ICatSingleStep r u v R S S' ↔ ∃ i ∈ S, ¬ ICatAccepts S r u v R i ∧ S' = S.erase i := Iff.rfl

/-- Surviving winner set of `iCAT` after `U.card` simultaneous pruning rounds starting from `U`.
-/
noncomputable def icatWinners (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) (R : ℝ) : Finset ι :=
  (icatPruneStep r u v R)^[U.card] U

/-- Definitional expansion of `icatWinners`. -/
lemma icatWinners_def (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) :
    icatWinners U r u v R = (icatPruneStep r u v R)^[U.card] U := rfl

private lemma iterate_icatPruneStep_subset (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) (R : ℝ) (n : ℕ) : (icatPruneStep r u v R)^[n] U ⊆ U := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact (icatPruneStep_subset r u v R _).trans ih

/-- `icatWinners U r u v R` is always a subset of `U`. -/
lemma icatWinners_subset (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) :
    icatWinners U r u v R ⊆ U := iterate_icatPruneStep_subset U r u v R U.card

/-- When `U` is nonempty, `icatWinners U r u v R` is contained in the first pruning round
`icatPruneStep r u v R U`. -/
lemma icatWinners_subset_icatPruneStep {U : Finset ι} (hU : U.Nonempty) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) (R : ℝ) :
    icatWinners U r u v R ⊆ icatPruneStep r u v R U := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hU.card_pos.ne'
  rw [icatWinners_def, hk, Function.iterate_succ_apply]
  exact iterate_icatPruneStep_subset (icatPruneStep r u v R U) r u v R k

private lemma iterate_icatPruneStep_stabilizes (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) (R : ℝ) :
    icatPruneStep r u v R ((icatPruneStep r u v R)^[U.card] U) =
      (icatPruneStep r u v R)^[U.card] U := by
  let f := icatPruneStep r u v R; change f (f^[U.card] U) = f^[U.card] U
  by_contra hne
  have hneq : ∀ k ≤ U.card, f (f^[k] U) ≠ f^[k] U := by
    intro k hk heq
    have hconst : ∀ m, f^[m + k] U = f^[k] U := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ihm => rw [Nat.succ_add, Function.iterate_succ_apply', ihm, heq]
    have h1 := hconst (U.card - k); have h2 := hconst (U.card - k + 1)
    rw [Nat.sub_add_cancel hk] at h1
    rw [Nat.add_right_comm, Nat.sub_add_cancel hk, Function.iterate_succ_apply'] at h2
    exact hne (h2.trans h1.symm)
  have hcard : ∀ k ≤ U.card + 1, (f^[k] U).card + k ≤ U.card := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        have hk' : k ≤ U.card := Nat.lt_succ_iff.mp hk
        have hsub : f^[k + 1] U ⊂ f^[k] U := by
          rw [Function.iterate_succ_apply']
          exact Finset.ssubset_iff_subset_ne.mpr ⟨icatPruneStep_subset r u v R _, hneq k hk'⟩
        have hlt := Finset.card_lt_card hsub; have ihk := ih (Nat.le_succ_of_le hk'); omega
  have hbad := hcard (U.card + 1) le_rfl; omega

/-- `icatWinners` is a fixed point of `icatPruneStep`. -/
lemma icatPruneStep_icatWinners (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) :
    icatPruneStep r u v R (icatWinners U r u v R) = icatWinners U r u v R :=
  iterate_icatPruneStep_stabilizes U r u v R

/-- Every surviving user in `icatWinners U r u v R` accepts the offer at `icatWinners U r u v R`.
-/
lemma icatAccepts_of_mem_icatWinners {U : Finset ι} (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ)
    {i : ι} (hi : i ∈ icatWinners U r u v R) :
    ICatAccepts (icatWinners U r u v R) r u v R i :=
  (icatPruneStep_eq_self_iff r u v R _).mp (icatPruneStep_icatWinners U r u v R) i hi

/-- Any subset `A ⊆ U` whose members all accept the offer for `A` is contained in
`icatWinners U r u v R` when `0 ≤ R`. -/
lemma subset_icatWinners_of_accepting {U A : Finset ι} (hAU : A ⊆ U) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) {R : ℝ} (hR : 0 ≤ R) (hacc : ∀ i ∈ A, ICatAccepts A r u v R i) :
    A ⊆ icatWinners U r u v R := by
  rw [icatWinners_def]
  have hstep : ∀ n, A ⊆ (icatPruneStep r u v R)^[n] U := fun n ↦ by
    induction n with
    | zero => exact hAU
    | succ n ih =>
        rw [Function.iterate_succ_apply']; intro i hi; rw [mem_icatPruneStep]
        exact ⟨ih hi, icatAccepts_mono ih r u v hR (hacc i hi)⟩
  exact hstep U.card

/-- `icatWinners U r u v R` is the greatest accepting subset of `U` (under `⊆`) whenever `0 ≤ R`.
-/
theorem isGreatest_acceptingSubset_icatWinners (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    IsGreatest {A : Finset ι | A ⊆ U ∧ ∀ i ∈ A, ICatAccepts A r u v R i}
      (icatWinners U r u v R) :=
  ⟨⟨icatWinners_subset U r u v R, fun _ hi ↦ icatAccepts_of_mem_icatWinners r u v R hi⟩,
    fun _ ⟨hAU, hacc⟩ ↦ subset_icatWinners_of_accepting hAU r u v hR hacc⟩

/-- `icatWinners` depends only on valuations within `U`. -/
lemma icatWinners_congr {U : Finset ι} (r : ι → ℕ) {u₁ u₂ : ι → ℝ}
    (hu : ∀ i ∈ U, u₁ i = u₂ i) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    icatWinners U r u₁ v R = icatWinners U r u₂ v R := by
  have hcongr : ∀ {A : Finset ι}, A ⊆ U →
      ((∀ i ∈ A, ICatAccepts A r u₁ v R i) ↔ (∀ i ∈ A, ICatAccepts A r u₂ v R i)) := by
    intro A hAU; refine forall₂_congr fun i hi ↦ ?_
    rw [icatAccepts_def, icatAccepts_def, hu i (hAU hi)]
  refine le_antisymm ?_ ?_
  · exact subset_icatWinners_of_accepting (icatWinners_subset U r u₁ v R) r u₂ v hR
      ((hcongr (icatWinners_subset U r u₁ v R)).mp
        fun _ hi ↦ icatAccepts_of_mem_icatWinners r u₁ v R hi)
  · exact subset_icatWinners_of_accepting (icatWinners_subset U r u₂ v R) r u₁ v hR
      ((hcongr (icatWinners_subset U r u₂ v R)).mpr
        fun _ hi ↦ icatAccepts_of_mem_icatWinners r u₂ v R hi)

private lemma icatWinners_subset_of_singleStep [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u : ι → ℝ) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) {S S' : Finset ι}
    (hW : icatWinners U r u v R ⊆ S) (hstep : ICatSingleStep r u v R S S') :
    icatWinners U r u v R ⊆ S' := by
  obtain ⟨i, _, hnot, rfl⟩ := hstep
  intro j hj; refine Finset.mem_erase.mpr ⟨?_, hW hj⟩; rintro rfl
  exact hnot (icatAccepts_mono hW r u v hR (icatAccepts_of_mem_icatWinners r u v R hj))

/-- Order-independence / confluence of `iCAT`: any sequence of single-user removals starting from
`U` and reaching a terminal set `S` (where every remaining user accepts) terminates at the exact
same set `S = icatWinners U r u v R`. -/
theorem icatSingleStep_terminates_eq_icatWinners [DecidableEq ι] (U : Finset ι)
    (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) {S : Finset ι}
    (hsteps : Relation.ReflTransGen (ICatSingleStep r u v R) U S)
    (hterm : ∀ i ∈ S, ICatAccepts S r u v R i) : S = icatWinners U r u v R := by
  have hinv : S ⊆ U ∧ icatWinners U r u v R ⊆ S := by
    clear hterm
    induction hsteps with
    | refl => exact ⟨Subset.rfl, icatWinners_subset U r u v R⟩
    | tail _ hstep ih =>
        obtain ⟨hSU, hWS⟩ := ih; obtain ⟨i, hi, hnot, hEq⟩ := hstep
        refine ⟨?_, icatWinners_subset_of_singleStep U r u v hR hWS ⟨i, hi, hnot, hEq⟩⟩
        rw [hEq]; exact (Finset.erase_subset i _).trans hSU
  exact le_antisymm (subset_icatWinners_of_accepting hinv.1 r u v hR hterm) hinv.2

/-- A set `S` has no outgoing `ICatSingleStep` transitions iff every user in `S` accepts the offer
for `S`. -/
lemma icatSingleStep_not_exists_iff [DecidableEq ι] (r : ι → ℕ) (u : ι → ℝ) (v : ℕ)
    (R : ℝ) (S : Finset ι) :
    (¬ ∃ S', ICatSingleStep r u v R S S') ↔ ∀ i ∈ S, ICatAccepts S r u v R i := by
  simp only [icatSingleStep_def, not_exists, not_and]
  exact ⟨fun h i hi ↦ by by_contra hnot; exact h (S.erase i) i hi hnot rfl,
    fun h _ i hi hnot _ ↦ hnot (h i hi)⟩

/-- Normal-form confluence of `iCAT`: any irreducible endpoint of single-user removals from `U`
equals `icatWinners U r u v R`. -/
theorem icatSingleStep_normalForm_eq_icatWinners [DecidableEq ι] (U : Finset ι)
    (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) {S : Finset ι}
    (hsteps : Relation.ReflTransGen (ICatSingleStep r u v R) U S)
    (hnf : ¬ ∃ S', ICatSingleStep r u v R S S') : S = icatWinners U r u v R :=
  icatSingleStep_terminates_eq_icatWinners U r u v hR hsteps
    ((icatSingleStep_not_exists_iff r u v R S).mp hnf)

/-- Final posted price output by `iCAT`: `icatPostedPrice (icatWinners U r u v R) r v R` when
winners exist, and `0` otherwise. -/
noncomputable def icatPrice (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) : ℝ :=
  if (icatWinners U r u v R).Nonempty then icatPostedPrice (icatWinners U r u v R) r v R else 0

/-- Definitional expansion of `icatPrice`. -/
lemma icatPrice_def (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) :
    icatPrice U r u v R =
      if (icatWinners U r u v R).Nonempty then
        icatPostedPrice (icatWinners U r u v R) r v R
      else 0 :=
  rfl

/-- `icatPrice` is nonnegative whenever `0 ≤ R`. -/
lemma icatPrice_nonneg (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ icatPrice U r u v R := by
  rw [icatPrice_def]; split_ifs
  · exact icatPostedPrice_nonneg _ r v hR
  · exact le_rfl

/-- Revenue obtained by `iCAT`: `R` if `icatWinners U r u v R` is nonempty, and `0` otherwise. -/
noncomputable def icatRevenue (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) : ℝ :=
  if (icatWinners U r u v R).Nonempty then R else 0

/-- Definitional expansion of `icatRevenue`. -/
lemma icatRevenue_def (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) :
    icatRevenue U r u v R = if (icatWinners U r u v R).Nonempty then R else 0 := rfl

/-- `icatRevenue` on the empty user set equals `0`. -/
@[simp, grind =]
lemma icatRevenue_empty (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) (R : ℝ) :
    icatRevenue (∅ : Finset ι) r u v R = 0 := by
  have hsub := icatWinners_subset (∅ : Finset ι) r u v R
  rw [Finset.subset_empty] at hsub; simp [icatRevenue_def, hsub]

/-- `icatRevenue` is nonnegative whenever `0 ≤ R`. -/
lemma icatRevenue_nonneg (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ icatRevenue U r u v R := by rw [icatRevenue_def]; split_ifs <;> linarith

/-- `icatRevenue` never exceeds `R` when `0 ≤ R`. -/
lemma icatRevenue_le (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    icatRevenue U r u v R ≤ R := by rw [icatRevenue_def]; split_ifs <;> linarith

/-- `icatRevenue` depends only on valuations within `U`. -/
lemma icatRevenue_congr {U : Finset ι} (r : ι → ℕ) {u₁ u₂ : ι → ℝ}
    (hu : ∀ i ∈ U, u₁ i = u₂ i) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    icatRevenue U r u₁ v R = icatRevenue U r u₂ v R := by
  rw [icatRevenue_def, icatRevenue_def, icatWinners_congr r hu v hR]

/-- Realized base-station revenue `bsRevenue U r u v (icatPrice U r u v R)` equals
`icatRevenue U r u v R` for every `0 ≤ R`. -/
theorem bsRevenue_icatPrice_eq_icatRevenue (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    bsRevenue U r u v (icatPrice U r u v R) = icatRevenue U r u v R := by
  classical
  let W := icatWinners U r u v R
  rw [icatPrice_def, icatRevenue_def]
  change bsRevenue U r u v (if W.Nonempty then icatPostedPrice W r v R else 0) =
    if W.Nonempty then R else 0
  by_cases hW : W.Nonempty
  · rw [ite_eq_left hW, ite_eq_left hW]
    rcases eq_or_lt_of_le hR with rfl | hRpos
    · simp [bsRevenue_def]
    · obtain ⟨i₀, hi₀⟩ := hW
      have hmin_pos : 0 < min (∑ j ∈ W, (r j : ℝ)) (v : ℝ) :=
        (icatAccepts_of_mem_icatWinners r u v R hi₀).1 hRpos
      let p := icatPostedPrice W r v R; let U' := U.filter (fun i ↦ p ≤ u i)
      have hWU' : W ⊆ U' := fun j hj ↦ Finset.mem_filter.mpr
        ⟨icatWinners_subset U r u v R hj, (icatAccepts_of_mem_icatWinners r u v R hj).2⟩
      have hU'W : U' ⊆ W := by
        refine subset_icatWinners_of_accepting (Finset.filter_subset _ U) r u v hR fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        have hsum : ∑ k ∈ W, (r k : ℝ) ≤ ∑ k ∈ U', (r k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hWU' fun _ _ _ ↦ Nat.cast_nonneg _
        exact ⟨fun _ ↦ lt_of_lt_of_le hmin_pos (min_le_min_right (v : ℝ) hsum),
          (icatPostedPrice_anti_of_subset hWU' r v hR (fun _ ↦ hmin_pos)).trans hj.2⟩
      have hdem : bsDemand U r u p = ∑ j ∈ W, (r j : ℝ) := by
        rw [bsDemand_def, ← Finset.sum_filter]
        change ∑ j ∈ U', (r j : ℝ) = ∑ j ∈ W, (r j : ℝ); rw [le_antisymm hU'W hWU']
      rw [bsRevenue_def, hdem]
      change icatPostedPrice W r v R * min (∑ j ∈ W, (r j : ℝ)) (v : ℝ) = R
      rw [icatPostedPrice_def]; exact div_mul_cancel₀ R (ne_of_gt hmin_pos)
  · rw [ite_eq_right hW, ite_eq_right hW, bsRevenue_zero]

end ICAT

end Papers.arxiv_2101_06129
