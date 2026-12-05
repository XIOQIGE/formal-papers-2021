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

public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2101_06129.IcatGuarantees

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Partitioning Users For Truthfulness (`PUFF`): Mechanism, DSIC, and Split Bound

Formalizes the `PUFF` user-partitioning auction mechanism, its dominant-strategy incentive
compatibility, its individual rationality, and the deterministic `min (R₁, R₂)` split lower bound
under standard Lean axioms, together with intended-domain mechanism witnesses on
`sectionVISimNetwork` and `sampleMECNetwork`.

## Main declarations

- `Papers.arxiv_2101_06129.puffCap₁`, `Papers.arxiv_2101_06129.puffCap₁_def`,
  `Papers.arxiv_2101_06129.puffCap₂`, `Papers.arxiv_2101_06129.puffCap₂_def`,
  `Papers.arxiv_2101_06129.puffCap₁_le_puffCap₂`,
  `Papers.arxiv_2101_06129.one_le_puffCap₁`: capacity splitting rules (`⌊v / 2⌋`, `⌈v / 2⌉`
  under excess demand and `v` otherwise).
- `Papers.arxiv_2101_06129.puffRevenueOnSplit`,
  `Papers.arxiv_2101_06129.puffExpectedRevCoin`,
  `Papers.arxiv_2101_06129.puffExpectedRevEqual`: realized and expected `PUFF` revenues under
  coin-flip (`U.powerset`) and equal-size (`U.powersetCard (U.card / 2)`) partitions.
- `Papers.arxiv_2101_06129.puffUserPayoffOnSplit`,
  `Papers.arxiv_2101_06129.puffExpectedPayoffCoin`,
  `Papers.arxiv_2101_06129.puffExpectedPayoffEqual`,
  `Papers.arxiv_2101_06129.puff_individuallyRational_onSplit`,
  `Papers.arxiv_2101_06129.puff_individuallyRational_coin`,
  `Papers.arxiv_2101_06129.puff_individuallyRational_equal`,
  `Papers.arxiv_2101_06129.puff_dsic_onSplit`,
  `Papers.arxiv_2101_06129.puff_dsic_coin`,
  `Papers.arxiv_2101_06129.puff_dsic_equal`: individual rationality and dominant-strategy
  incentive compatibility (`DSIC`) of `PUFF`.
- `Papers.arxiv_2101_06129.min_le_puffRevenueOnSplit`: `min (R₁, R₂)` revenue lower bound on
  every partition split.
- `Papers.arxiv_2101_06129.sectionVISimNetwork_bs3_mechanisms_witness`,
  `Papers.arxiv_2101_06129.sampleMECNetwork_bs0_mechanisms_witness`: intended-domain non-vacuity
  witnesses jointly instantiating `OPA`, `iCAT`, and `PUFF`.

## Source correspondence

- `main.tex` (`arXiv:2101.06129v1`, Subsection V-C):
  - Algorithm 3 (``): `puffCap₁`, `puffCap₂`, `puffRevenueOnSplit`,
    `puffExpectedRevCoin`, `puffExpectedRevEqual`.
  - Theorem 5 (`PUFF` is DSIC): `puff_dsic_onSplit`, `puff_dsic_coin`, `puff_dsic_equal`.
  - Lemma 2 (`PUFF` revenue is at least `min (R₁, R₂)`): `min_le_puffRevenueOnSplit`.

## Formalization Notes

None for Algorithm 3, Theorem 5, or Lemma 2; see `PuffCompetitiveness.lean` and `Errata.lean` for
Theorem 6 (`4`-competitiveness).
-/

@[expose] public section

namespace Papers.arxiv_2101_06129

open scoped BigOperators
open Finset

section PUFF

variable {ι : Type*}

/-- VM capacity allocated to the first partition subset `S₁` in `PUFF`: `v / 2` when total demand
`∑ i ∈ U, r i` strictly exceeds `v`, and `v` otherwise. -/
def puffCap₁ (U : Finset ι) (r : ι → ℕ) (v : ℕ) : ℕ :=
  if v < ∑ i ∈ U, r i then v / 2 else v

/-- Definitional expansion of `puffCap₁`. -/
lemma puffCap₁_def (U : Finset ι) (r : ι → ℕ) (v : ℕ) :
    puffCap₁ U r v = if v < ∑ i ∈ U, r i then v / 2 else v :=
  rfl

/-- VM capacity allocated to the second partition subset `U \ S₁` in `PUFF`: `(v + 1) / 2` when
total demand `∑ i ∈ U, r i` strictly exceeds `v`, and `v` otherwise. -/
def puffCap₂ (U : Finset ι) (r : ι → ℕ) (v : ℕ) : ℕ :=
  if v < ∑ i ∈ U, r i then (v + 1) / 2 else v

/-- Definitional expansion of `puffCap₂`. -/
lemma puffCap₂_def (U : Finset ι) (r : ι → ℕ) (v : ℕ) :
    puffCap₂ U r v = if v < ∑ i ∈ U, r i then (v + 1) / 2 else v :=
  rfl

/-- `puffCap₁` never exceeds `puffCap₂`. -/
lemma puffCap₁_le_puffCap₂ (U : Finset ι) (r : ι → ℕ) (v : ℕ) :
    puffCap₁ U r v ≤ puffCap₂ U r v := by
  rw [puffCap₁_def, puffCap₂_def]
  split_ifs <;> omega

/-- When `2 ≤ v`, `puffCap₁ U r v` is at least `1`. -/
lemma one_le_puffCap₁ (U : Finset ι) (r : ι → ℕ) {v : ℕ} (hv : 2 ≤ v) :
    1 ≤ puffCap₁ U r v := by
  rw [puffCap₁_def]
  split_ifs <;> omega

/-- Realized `PUFF` revenue on a fixed split `S₁` of `U`. -/
noncomputable def puffRevenueOnSplit [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (b : ι → ℝ) (v : ℕ) (S₁ : Finset ι) : ℝ :=
  icatRevenue S₁ r b (puffCap₁ U r v) (opaRevenue (U \ S₁) r b (puffCap₂ U r v)) +
    icatRevenue (U \ S₁) r b (puffCap₂ U r v) (opaRevenue S₁ r b (puffCap₁ U r v))

/-- Definitional expansion of `puffRevenueOnSplit`. -/
lemma puffRevenueOnSplit_def [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (b : ι → ℝ) (v : ℕ) (S₁ : Finset ι) :
    puffRevenueOnSplit U r b v S₁ =
      icatRevenue S₁ r b (puffCap₁ U r v) (opaRevenue (U \ S₁) r b (puffCap₂ U r v)) +
        icatRevenue (U \ S₁) r b (puffCap₂ U r v) (opaRevenue S₁ r b (puffCap₁ U r v)) :=
  rfl

/-- `puffRevenueOnSplit` is nonnegative whenever all bids in `U` are nonnegative and `S₁ ⊆ U`.
-/
lemma puffRevenueOnSplit_nonneg [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    {b : ι → ℝ} (hb : ∀ i ∈ U, 0 ≤ b i) (v : ℕ) {S₁ : Finset ι} (hS₁ : S₁ ⊆ U) :
    0 ≤ puffRevenueOnSplit U r b v S₁ := by
  rw [puffRevenueOnSplit_def]
  have hR₁ := opaRevenue_nonneg S₁ r (fun i hi ↦ hb i (hS₁ hi)) (puffCap₁ U r v)
  have hR₂ := opaRevenue_nonneg (U \ S₁) r (fun i hi ↦ hb i (Finset.sdiff_subset hi))
    (puffCap₂ U r v)
  exact add_nonneg (icatRevenue_nonneg S₁ r b _ hR₂) (icatRevenue_nonneg (U \ S₁) r b _ hR₁)

/-- Expected revenue of `PUFF` under uniform independent coin-flip partitioning (`S₁ ∈ U.powerset`).
-/
noncomputable def puffExpectedRevCoin [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (b : ι → ℝ) (v : ℕ) : ℝ :=
  (∑ S₁ ∈ U.powerset, puffRevenueOnSplit U r b v S₁) / (2 ^ U.card : ℝ)

/-- Definitional expansion of `puffExpectedRevCoin`. -/
lemma puffExpectedRevCoin_def [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (b : ι → ℝ) (v : ℕ) : puffExpectedRevCoin U r b v =
      (∑ S₁ ∈ U.powerset, puffRevenueOnSplit U r b v S₁) / (2 ^ U.card : ℝ) :=
  rfl

/-- `puffExpectedRevCoin` is nonnegative whenever all bids in `U` are nonnegative. -/
lemma puffExpectedRevCoin_nonneg [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    {b : ι → ℝ} (hb : ∀ i ∈ U, 0 ≤ b i) (v : ℕ) : 0 ≤ puffExpectedRevCoin U r b v :=
  div_nonneg (Finset.sum_nonneg fun _ hS₁ ↦
    puffRevenueOnSplit_nonneg U r hb v (Finset.mem_powerset.mp hS₁)) (by positivity)

/-- Expected revenue of `PUFF` under uniform equal-size partitioning
(`S₁ ∈ U.powersetCard (U.card / 2)`). -/
noncomputable def puffExpectedRevEqual [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (b : ι → ℝ) (v : ℕ) : ℝ :=
  (∑ S₁ ∈ U.powersetCard (U.card / 2), puffRevenueOnSplit U r b v S₁) /
    ((U.card.choose (U.card / 2) : ℕ) : ℝ)

/-- Definitional expansion of `puffExpectedRevEqual`. -/
lemma puffExpectedRevEqual_def [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (b : ι → ℝ) (v : ℕ) : puffExpectedRevEqual U r b v =
      (∑ S₁ ∈ U.powersetCard (U.card / 2), puffRevenueOnSplit U r b v S₁) /
        ((U.card.choose (U.card / 2) : ℕ) : ℝ) :=
  rfl

/-- `puffExpectedRevEqual` is nonnegative whenever all bids in `U` are nonnegative. -/
lemma puffExpectedRevEqual_nonneg [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    {b : ι → ℝ} (hb : ∀ i ∈ U, 0 ≤ b i) (v : ℕ) : 0 ≤ puffExpectedRevEqual U r b v :=
  div_nonneg (Finset.sum_nonneg fun _ hS₁ ↦
    puffRevenueOnSplit_nonneg U r hb v (Finset.mem_powersetCard.mp hS₁).1) (Nat.cast_nonneg _)

/-- Payoff of user `i` in `PUFF` on a fixed split `S₁` of `U`. -/
noncomputable def puffUserPayoffOnSplit [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) (S₁ : Finset ι) (i : ι) : ℝ :=
  if i ∈ S₁ then
    icatUserPayoff S₁ r u b (puffCap₁ U r v) (opaRevenue (U \ S₁) r b (puffCap₂ U r v)) i
  else if i ∈ U \ S₁ then
    icatUserPayoff (U \ S₁) r u b (puffCap₂ U r v) (opaRevenue S₁ r b (puffCap₁ U r v)) i
  else 0

/-- Definitional expansion of `puffUserPayoffOnSplit`. -/
lemma puffUserPayoffOnSplit_def [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) (S₁ : Finset ι) (i : ι) :
    puffUserPayoffOnSplit U r u b v S₁ i = if i ∈ S₁ then
      icatUserPayoff S₁ r u b (puffCap₁ U r v) (opaRevenue (U \ S₁) r b (puffCap₂ U r v)) i
    else if i ∈ U \ S₁ then
      icatUserPayoff (U \ S₁) r u b (puffCap₂ U r v) (opaRevenue S₁ r b (puffCap₁ U r v)) i
    else 0 :=
  rfl

/-- Expected payoff of user `i` in `PUFF` under uniform coin-flip partitioning. -/
noncomputable def puffExpectedPayoffCoin [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) (i : ι) : ℝ :=
  (∑ S₁ ∈ U.powerset, puffUserPayoffOnSplit U r u b v S₁ i) / (2 ^ U.card : ℝ)

/-- Definitional expansion of `puffExpectedPayoffCoin`. -/
lemma puffExpectedPayoffCoin_def [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) (i : ι) : puffExpectedPayoffCoin U r u b v i =
      (∑ S₁ ∈ U.powerset, puffUserPayoffOnSplit U r u b v S₁ i) / (2 ^ U.card : ℝ) :=
  rfl

/-- Expected payoff of user `i` in `PUFF` under uniform equal-size partitioning. -/
noncomputable def puffExpectedPayoffEqual [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) (i : ι) : ℝ :=
  (∑ S₁ ∈ U.powersetCard (U.card / 2), puffUserPayoffOnSplit U r u b v S₁ i) /
    ((U.card.choose (U.card / 2) : ℕ) : ℝ)

/-- Definitional expansion of `puffExpectedPayoffEqual`. -/
lemma puffExpectedPayoffEqual_def [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) (i : ι) : puffExpectedPayoffEqual U r u b v i =
      (∑ S₁ ∈ U.powersetCard (U.card / 2), puffUserPayoffOnSplit U r u b v S₁ i) /
        ((U.card.choose (U.card / 2) : ℕ) : ℝ) :=
  rfl

/-- Individual rationality of `PUFF` on any fixed split `S₁` when user `i` bids truthfully. -/
theorem puff_individuallyRational_onSplit [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) (S₁ : Finset ι) {i : ι} (hb : b i = u i) :
    0 ≤ puffUserPayoffOnSplit U r u b v S₁ i := by
  rw [puffUserPayoffOnSplit_def]
  split_ifs
  · exact icat_individuallyRational S₁ r u b _ _ hb
  · exact icat_individuallyRational (U \ S₁) r u b _ _ hb
  · exact le_rfl

/-- Individual rationality of `PUFF` under coin-flip partitioning when user `i` bids truthfully. -/
theorem puff_individuallyRational_coin [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) {i : ι} (hb : b i = u i) : 0 ≤ puffExpectedPayoffCoin U r u b v i :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ puff_individuallyRational_onSplit U r u b v _ hb)
    (by positivity)

/-- Individual rationality of `PUFF` under equal-size partitioning when user `i` bids truthfully.
-/
theorem puff_individuallyRational_equal [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) {i : ι} (hb : b i = u i) : 0 ≤ puffExpectedPayoffEqual U r u b v i :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ puff_individuallyRational_onSplit U r u b v _ hb)
    (Nat.cast_nonneg _)

/-- Dominant-strategy incentive compatibility (`DSIC`) of `PUFF` on every split `S₁` of `U` when
other users' bids in `U` are nonnegative. -/
theorem puff_dsic_onSplit [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) {S₁ : Finset ι} (hS₁ : S₁ ⊆ U) {i : ι}
    (hb : ∀ j ∈ U, j ≠ i → 0 ≤ b j) (b_i' : ℝ) :
    puffUserPayoffOnSplit U r u (Function.update b i b_i') v S₁ i ≤
      puffUserPayoffOnSplit U r u (Function.update b i (u i)) v S₁ i := by
  rw [puffUserPayoffOnSplit_def, puffUserPayoffOnSplit_def]
  split_ifs with hi1 hi2
  · have hi_not_sdiff : i ∉ U \ S₁ := fun h ↦ (Finset.mem_sdiff.mp h).2 hi1
    have hR_dev : opaRevenue (U \ S₁) r (Function.update b i b_i') (puffCap₂ U r v) =
        opaRevenue (U \ S₁) r b (puffCap₂ U r v) := opaRevenue_congr r
      (fun j hj ↦ Function.update_of_ne (fun h ↦ by subst h; exact hi_not_sdiff hj) b_i' b) _
    have hR_star : opaRevenue (U \ S₁) r (Function.update b i (u i)) (puffCap₂ U r v) =
        opaRevenue (U \ S₁) r b (puffCap₂ U r v) := opaRevenue_congr r
      (fun j hj ↦ Function.update_of_ne (fun h ↦ by subst h; exact hi_not_sdiff hj) (u i) b) _
    have hR_nonneg : 0 ≤ opaRevenue (U \ S₁) r b (puffCap₂ U r v) := by
      refine opaRevenue_nonneg (U \ S₁) r (fun j hj ↦ ?_) _
      rw [Finset.mem_sdiff] at hj
      exact hb j hj.1 (fun h ↦ hj.2 (h ▸ hi1))
    rw [hR_dev, hR_star]
    exact icat_dsic S₁ r u b (puffCap₁ U r v) hR_nonneg i b_i'
  · have hR_dev : opaRevenue S₁ r (Function.update b i b_i') (puffCap₁ U r v) =
        opaRevenue S₁ r b (puffCap₁ U r v) := opaRevenue_congr r
      (fun j hj ↦ Function.update_of_ne (fun h ↦ by subst h; exact hi1 hj) b_i' b) _
    have hR_star : opaRevenue S₁ r (Function.update b i (u i)) (puffCap₁ U r v) =
        opaRevenue S₁ r b (puffCap₁ U r v) := opaRevenue_congr r
      (fun j hj ↦ Function.update_of_ne (fun h ↦ by subst h; exact hi1 hj) (u i) b) _
    have hR_nonneg : 0 ≤ opaRevenue S₁ r b (puffCap₁ U r v) :=
      opaRevenue_nonneg S₁ r (fun j hj ↦ hb j (hS₁ hj) (fun h ↦ hi1 (h ▸ hj))) _
    rw [hR_dev, hR_star]
    exact icat_dsic (U \ S₁) r u b (puffCap₂ U r v) hR_nonneg i b_i'
  · exact le_rfl

/-- Dominant-strategy incentive compatibility (`DSIC`) of `PUFF` in expectation over uniform
coin-flip partitions. -/
theorem puff_dsic_coin [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) {i : ι} (hb : ∀ j ∈ U, j ≠ i → 0 ≤ b j) (b_i' : ℝ) :
    puffExpectedPayoffCoin U r u (Function.update b i b_i') v i ≤
      puffExpectedPayoffCoin U r u (Function.update b i (u i)) v i :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ hS₁ ↦
    puff_dsic_onSplit U r u b v (Finset.mem_powerset.mp hS₁) hb b_i') (by positivity)

/-- Dominant-strategy incentive compatibility (`DSIC`) of `PUFF` in expectation over uniform
equal-size partitions. -/
theorem puff_dsic_equal [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) {i : ι} (hb : ∀ j ∈ U, j ≠ i → 0 ≤ b j) (b_i' : ℝ) :
    puffExpectedPayoffEqual U r u (Function.update b i b_i') v i ≤
      puffExpectedPayoffEqual U r u (Function.update b i (u i)) v i :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ hS₁ ↦
    puff_dsic_onSplit U r u b v (Finset.mem_powersetCard.mp hS₁).1 hb b_i') (Nat.cast_nonneg _)

/-- On any partition `(S₁, U \ S₁)`, the realized `PUFF` revenue is at least
`min (opaRevenue S₁ r u (puffCap₁ U r v)) (opaRevenue (U \ S₁) r u (puffCap₂ U r v))`. -/
theorem min_le_puffRevenueOnSplit [DecidableEq ι] (U : Finset ι) (r : ι → ℕ)
    {u : ι → ℝ} (hu : ∀ i ∈ U, 0 ≤ u i) (v : ℕ) {S₁ : Finset ι} (hS₁ : S₁ ⊆ U) :
    min (opaRevenue S₁ r u (puffCap₁ U r v))
        (opaRevenue (U \ S₁) r u (puffCap₂ U r v)) ≤
      puffRevenueOnSplit U r u v S₁ := by
  rw [puffRevenueOnSplit_def]
  have hu₁ : ∀ i ∈ S₁, 0 ≤ u i := fun i hi ↦ hu i (hS₁ hi)
  have hu₂ : ∀ i ∈ U \ S₁, 0 ≤ u i := fun i hi ↦ hu i (Finset.sdiff_subset hi)
  have hR₁_nn := opaRevenue_nonneg S₁ r hu₁ (puffCap₁ U r v)
  have hR₂_nn := opaRevenue_nonneg (U \ S₁) r hu₂ (puffCap₂ U r v)
  have hR₁_opt := opaRevenue_eq_bsOptRev S₁ r hu₁ (puffCap₁ U r v)
  have hR₂_opt := opaRevenue_eq_bsOptRev (U \ S₁) r hu₂ (puffCap₂ U r v)
  rcases le_total (opaRevenue (U \ S₁) r u (puffCap₂ U r v))
      (opaRevenue S₁ r u (puffCap₁ U r v)) with h21 | h12
  · have hicat₁ := icat_revenue_eq_of_le_bsOptRev S₁ r hu₁ (puffCap₁ U r v) hR₂_nn (hR₁_opt ▸ h21)
    have hicat₂ := icatRevenue_nonneg (U \ S₁) r u (puffCap₂ U r v) hR₁_nn
    rw [min_eq_right h21, hicat₁]
    linarith
  · have hicat₂ :=
      icat_revenue_eq_of_le_bsOptRev (U \ S₁) r hu₂ (puffCap₂ U r v) hR₁_nn (hR₂_opt ▸ h12)
    have hicat₁ := icatRevenue_nonneg S₁ r u (puffCap₁ U r v) hR₂_nn
    rw [min_eq_left h12, hicat₂]
    linarith

end PUFF

section Witnesses

/-- Auxiliary lower bound for `bsOptRevTwo` via a pair of users `(i, j)` willing to pay `u k`. -/
lemma bsOptRevTwo_ge_of_pair {ι : Type*} (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) {i j k : ι} (hi : i ∈ U) (hj : j ∈ U) (hk : k ∈ U) (hij : i ≠ j)
    (hpi : u k ≤ u i) (hpj : u k ≤ u j) (hcap : v ≤ r i + r j) :
    u k * (v : ℝ) ≤ bsOptRevTwo U r u v := by
  classical
  have hp_cand : u k ∈ twoWinnerPrices U u := by
    rw [mem_twoWinnerPrices]
    refine ⟨val_mem_candidatePrices u hk, ?_⟩
    have hsub : ({i, j} : Finset ι) ⊆ U.filter (fun x ↦ u k ≤ u x) := fun x hx ↦ by
      rw [Finset.mem_filter]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact ⟨hi, hpi⟩
      · rw [Finset.mem_singleton] at hx'; subst hx'; exact ⟨hj, hpj⟩
    exact (Finset.card_pair hij).symm ▸ Finset.card_le_card hsub
  have hdem : (v : ℝ) ≤ bsDemand U r u (u k) := by
    rw [bsDemand_def]
    have hsub : ({i, j} : Finset ι) ⊆ U := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hi
      · rw [Finset.mem_singleton] at hx'; subst hx'; exact hj
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun x ↦ if u k ≤ u x then (r x : ℝ) else 0) (fun _ _ _ ↦ by split_ifs <;> positivity)
    rw [Finset.sum_pair hij, ite_eq_left hpi, ite_eq_left hpj] at hsum
    exact le_trans (by exact_mod_cast hcap) hsum
  refine le_trans ?_ (bsRevenue_le_bsOptRevTwo r u v hp_cand)
  rw [bsRevenue_def, min_eq_right hdem]

/-- Non-vacuity witness on `sectionVISimNetwork` (`K = 5`, `V = 10`, base station `3` with `4`
users): `OPA` attains `bsOptRev` with positive revenue, `iCAT` attains target revenue `R = 2`
while remaining dominant-strategy incentive compatible, and `PUFF` satisfies DSIC and the
`min (R₁, R₂)` split bound. -/
theorem sectionVISimNetwork_bs3_mechanisms_witness :
    let k : Fin 5 := ⟨3, by omega⟩
    let U := sectionVISimNetwork.users k
    let r := sectionVISimNetwork.req k
    let u := sectionVISimNetwork.val k
    let v : ℕ := 5
    let S₁ : Finset (sectionVISimNetwork.User k) := {⟨0, by decide⟩, ⟨1, by decide⟩}
    (opaPrice U r u v ∈ U.image u ∧
      IsGreatest ((bsRevenue U r u v) '' Set.univ) (bsRevenue U r u v (opaPrice U r u v)) ∧
      opaRevenue U r u v = bsOptRev U r u v) ∧
    (0 < (2 : ℝ) ∧ (2 : ℝ) ≤ bsOptRevTwo U r u v ∧ icatRevenue U r u v 2 = 2) ∧
    (∀ i b_i', icatUserPayoff U r u (Function.update u i b_i') v 2 i ≤
      icatUserPayoff U r u (Function.update u i (u i)) v 2 i) ∧
    (min (opaRevenue S₁ r u (puffCap₁ U r v))
        (opaRevenue (U \ S₁) r u (puffCap₂ U r v)) ≤
      puffRevenueOnSplit U r u v S₁) ∧
    (∀ i b_i', puffExpectedPayoffCoin U r u (Function.update u i b_i') v i ≤
      puffExpectedPayoffCoin U r u (Function.update u i (u i)) v i) ∧
    (∀ i b_i', puffExpectedPayoffEqual U r u (Function.update u i b_i') v i ≤
      puffExpectedPayoffEqual U r u (Function.update u i (u i)) v i) := by
  dsimp only
  let k : Fin 5 := ⟨3, by omega⟩
  let U := sectionVISimNetwork.users k
  let r := sectionVISimNetwork.req k
  let u := sectionVISimNetwork.val k
  let v : ℕ := 5
  let i0 : sectionVISimNetwork.User k := ⟨0, by decide⟩
  let i1 : sectionVISimNetwork.User k := ⟨1, by decide⟩
  let i2 : sectionVISimNetwork.User k := ⟨2, by decide⟩
  let S₁ : Finset (sectionVISimNetwork.User k) := {i0, i1}
  have hu : ∀ i ∈ U, 0 ≤ u i := sectionVISimNetwork.val_nonneg k
  have hi0_val : u i0 = 1 := by
    dsimp only [u]; rw [sectionVISimNetwork_val, simVal_apply]; rfl
  have hi1_val : u i1 = 4 / 5 := by
    dsimp only [u]; rw [sectionVISimNetwork_val, simVal_apply]; rfl
  have hi2_val : u i2 = 7 / 10 := by
    dsimp only [u]; rw [sectionVISimNetwork_val, simVal_apply]; rfl
  have hi0_req : r i0 = 3 := by
    dsimp only [r]; rw [sectionVISimNetwork_req, simReq_apply]; rfl
  have hi1_req : r i1 = 2 := by
    dsimp only [r]; rw [sectionVISimNetwork_req, simReq_apply]; rfl
  have hrev_ge : (2 : ℝ) ≤ bsOptRevTwo U r u v := by
    have h := bsOptRevTwo_ge_of_pair U r u v (Finset.mem_univ i0) (Finset.mem_univ i1)
      (Finset.mem_univ i2) (Fin.ne_of_val_ne (by decide))
      (by rw [hi2_val, hi0_val]; norm_num) (by rw [hi2_val, hi1_val]; norm_num)
      (by rw [hi0_req, hi1_req])
    rw [hi2_val] at h
    norm_num [v] at h
    linarith
  exact ⟨opa_optimal_of_truthful U r ⟨i0, Finset.mem_univ _⟩ hu (fun _ _ ↦ rfl) v,
    ⟨by norm_num, hrev_ge, icat_revenue_of_le_bsOptRevTwo U r hu v (by norm_num) hrev_ge⟩,
    fun i b_i' ↦ icat_dsic U r u u v (by norm_num) i b_i',
    min_le_puffRevenueOnSplit U r hu v (Finset.subset_univ S₁),
    fun i b_i' ↦ puff_dsic_coin U r u u v (fun j hj _ ↦ hu j hj) b_i',
    fun i b_i' ↦ puff_dsic_equal U r u u v (fun j hj _ ↦ hu j hj) b_i'⟩

/-- Non-vacuity witness on `sampleMECNetwork` (`K = 3`, `V = 6`, base station `0` with `3` users):
jointly instantiates `OPA`, `iCAT`, and `PUFF`. -/
theorem sampleMECNetwork_bs0_mechanisms_witness :
    let k : Fin 3 := ⟨0, by omega⟩
    let U := sampleMECNetwork.users k
    let r := sampleMECNetwork.req k
    let u := sampleMECNetwork.val k
    let v : ℕ := 3
    let S₁ : Finset (sampleMECNetwork.User k) := {⟨0, by omega⟩}
    opaRevenue U r u v = bsOptRev U r u v ∧
    (2 : ℝ) ≤ bsOptRevTwo U r u v ∧
    icatRevenue U r u v 2 = 2 ∧
    min (opaRevenue S₁ r u (puffCap₁ U r v))
        (opaRevenue (U \ S₁) r u (puffCap₂ U r v)) ≤
      puffRevenueOnSplit U r u v S₁ ∧
    (∀ i b_i', puffExpectedPayoffCoin U r u (Function.update u i b_i') v i ≤
      puffExpectedPayoffCoin U r u (Function.update u i (u i)) v i) ∧
    (∀ i b_i', puffExpectedPayoffEqual U r u (Function.update u i b_i') v i ≤
      puffExpectedPayoffEqual U r u (Function.update u i (u i)) v i) := by
  dsimp only
  let k : Fin 3 := ⟨0, by omega⟩
  let U := sampleMECNetwork.users k
  let r := sampleMECNetwork.req k
  let u := sampleMECNetwork.val k
  let v : ℕ := 3
  let i0 : sampleMECNetwork.User k := ⟨0, by omega⟩
  let i1 : sampleMECNetwork.User k := ⟨1, by omega⟩
  let S₁ : Finset (sampleMECNetwork.User k) := {i0}
  have hu : ∀ i ∈ U, 0 ≤ u i := sampleMECNetwork.val_nonneg k
  have hi0_val : u i0 = 9 / 10 := by
    dsimp only [u]; rw [sampleMECNetwork_val]
  have hi1_val : u i1 = 7 / 10 := by
    dsimp only [u]; rw [sampleMECNetwork_val]
  have hi0_req : r i0 = 1 := by
    dsimp only [r]; rw [sampleMECNetwork_req]
  have hi1_req : r i1 = 2 := by
    dsimp only [r]; rw [sampleMECNetwork_req]
  have hrev_ge : (2 : ℝ) ≤ bsOptRevTwo U r u v := by
    have h := bsOptRevTwo_ge_of_pair U r u v (Finset.mem_univ i0) (Finset.mem_univ i1)
      (Finset.mem_univ i1) (Fin.ne_of_val_ne (by decide))
      (by rw [hi1_val, hi0_val]; norm_num) le_rfl (by rw [hi0_req, hi1_req])
    rw [hi1_val] at h
    norm_num [v] at h
    linarith
  exact ⟨opaRevenue_eq_bsOptRev U r hu v, hrev_ge,
    icat_revenue_of_le_bsOptRevTwo U r hu v (by norm_num) hrev_ge,
    min_le_puffRevenueOnSplit U r hu v (Finset.subset_univ S₁),
    fun i b_i' ↦ puff_dsic_coin U r u u v (fun j hj _ ↦ hu j hj) b_i',
    fun i b_i' ↦ puff_dsic_equal U r u u v (fun j hj _ ↦ hu j hj) b_i'⟩

end Witnesses

end Papers.arxiv_2101_06129
