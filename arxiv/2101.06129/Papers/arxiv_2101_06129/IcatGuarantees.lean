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

public import Papers.arxiv_2101_06129.AuctionMechanisms

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# `iCAT` Incentive Compatibility and Revenue Guarantees

Formalizes the game-theoretic and revenue guarantees of the Incentive Compatible Truthful Auction
(`iCAT`) under standard Lean axioms:

1. **Truthfulness (`DSIC`) and Individual Rationality**: user payoff `icatUserPayoff`, individual
   rationality `icat_individuallyRational`, round-by-round dominance of accepting/rejecting
   (`icat_round_reject_dominated`, `icat_round_accept_dominated`), and global dominant-strategy
   incentive compatibility (`icat_dsic`).
2. **Revenue Characterization Relative to `bsOptRev` and `bsOptRevTwo`**: defines the two-winner
   candidate price set `twoWinnerPrices` and two-winner benchmark `bsOptRevTwo`, proves
   `bsOptRevTwo_le_bsOptRev`, and establishes the sharp `iCAT` revenue characterization:
   `icatRevenue = R` whenever `0 ≤ R ≤ bsOptRev` (`icat_revenue_eq_of_le_bsOptRev`), in
   particular when `0 ≤ R ≤ bsOptRevTwo` (`icat_revenue_of_le_bsOptRevTwo`), and
   `icatRevenue = 0` whenever `bsOptRev < R` (`icat_revenue_eq_zero_of_bsOptRev_lt`).

## Main declarations

- `Papers.arxiv_2101_06129.icatUserPayoff`,
  `Papers.arxiv_2101_06129.icat_individuallyRational`,
  `Papers.arxiv_2101_06129.icat_round_reject_dominated`,
  `Papers.arxiv_2101_06129.icat_round_accept_dominated`,
  `Papers.arxiv_2101_06129.icat_dsic`,
  `Papers.arxiv_2101_06129.icat_dsic_mul_req`: `iCAT` individual rationality, round dominance,
  and DSIC.
- `Papers.arxiv_2101_06129.twoWinnerPrices`, `Papers.arxiv_2101_06129.bsOptRevTwo`,
  `Papers.arxiv_2101_06129.bsOptRevTwo_le_bsOptRev`,
  `Papers.arxiv_2101_06129.isGreatest_bsRevenue_twoWinner`,
  `Papers.arxiv_2101_06129.icat_revenue_of_le_bsOptRevTwo`,
  `Papers.arxiv_2101_06129.icat_revenue_eq_of_le_bsOptRev`,
  `Papers.arxiv_2101_06129.icat_revenue_eq_zero_of_bsOptRev_lt`: `iCAT` revenue guarantees and
  sharp optimality threshold.

## Source correspondence

- `main.tex` (`arXiv:2101.06129v1`, Subsection V-B):
  - Theorem 3 (``): `icatUserPayoff`, `icat_individuallyRational`,
    `icat_round_reject_dominated`, `icat_round_accept_dominated`, `icat_dsic`.
  - Theorem 4: `twoWinnerPrices`, `bsOptRevTwo`, `bsOptRevTwo_le_bsOptRev`,
    `icat_revenue_of_le_bsOptRevTwo`, `icat_revenue_eq_of_le_bsOptRev`,
    `icat_revenue_eq_zero_of_bsOptRev_lt`.

## Formalization Notes

- Theorem 4 in `arXiv:2101.06129v1` states that `iCAT` achieves `R` if `OptRev^{\ge 2} \ge R`
  and `0` otherwise; in fact `iCAT` achieves `R` whenever `R \le \mathrm{bsOptRev}` (including
  single-winner regimes where `OptRev^{\ge 2} < R \le \mathrm{bsOptRev}`), and `0` when
  `\mathrm{bsOptRev} < R`.
-/

@[expose] public section

namespace Papers.arxiv_2101_06129

open scoped BigOperators
open Finset

section IcatGuarantees

variable {ι : Type*}

/-- Per-unit payoff of user `i` in `iCAT` when true valuations are `u` and reported bids are `b`:
`u i - icatPrice U r b v R` if `i ∈ icatWinners U r b v R`, and `0` otherwise. -/
noncomputable def icatUserPayoff (U : Finset ι) (r : ι → ℕ) (u b : ι → ℝ)
    (v : ℕ) (R : ℝ) (i : ι) : ℝ :=
  @ite ℝ (i ∈ icatWinners U r b v R) (Classical.propDecidable _)
    (u i - icatPrice U r b v R) 0

/-- Definitional expansion of `icatUserPayoff`. -/
lemma icatUserPayoff_def (U : Finset ι) (r : ι → ℕ) (u b : ι → ℝ) (v : ℕ) (R : ℝ) (i : ι) :
    icatUserPayoff U r u b v R i =
      @ite ℝ (i ∈ icatWinners U r b v R) (Classical.propDecidable _)
        (u i - icatPrice U r b v R) 0 :=
  rfl

/-- Payoff of a losing user in `iCAT` is `0`. -/
@[simp, grind =]
lemma icatUserPayoff_of_notMem {U : Finset ι} {r : ι → ℕ} {u b : ι → ℝ}
    {v : ℕ} {R : ℝ} {i : ι} (hi : i ∉ icatWinners U r b v R) :
    icatUserPayoff U r u b v R i = 0 := by
  rw [icatUserPayoff_def, ite_eq_right hi]

/-- Payoff of a winning user in `iCAT` equals `u i - icatPostedPrice (icatWinners U r b v R) r v R`.
-/
lemma icatUserPayoff_of_mem {U : Finset ι} {r : ι → ℕ} {u b : ι → ℝ}
    {v : ℕ} {R : ℝ} {i : ι} (hi : i ∈ icatWinners U r b v R) :
    icatUserPayoff U r u b v R i = u i - icatPostedPrice (icatWinners U r b v R) r v R := by
  rw [icatUserPayoff_def, ite_eq_left hi, icatPrice_def, ite_eq_left ⟨i, hi⟩]

/-- Individual rationality of `iCAT`: whenever user `i` reports truthfully (`b i = u i`),
user `i`'s payoff is nonnegative. -/
theorem icat_individuallyRational (U : Finset ι) (r : ι → ℕ) (u b : ι → ℝ)
    (v : ℕ) (R : ℝ) {i : ι} (hb : b i = u i) : 0 ≤ icatUserPayoff U r u b v R i := by
  by_cases hi : i ∈ icatWinners U r b v R
  · rw [icatUserPayoff_of_mem hi]
    have hacc := (icatAccepts_of_mem_icatWinners r b v R hi).2
    rw [hb] at hacc
    linarith
  · rw [icatUserPayoff_of_notMem hi]

/-- Round-by-round dominance of accepting: any deviating bid `b_i'` that rejects at active set `S`
exits the auction with payoff `0`, which is dominated by bidding truthfully `u i`. -/
theorem icat_round_reject_dominated [DecidableEq ι] (S : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) (R : ℝ) (i : ι) (b_i' : ℝ)
    (hrej : ¬ ICatAccepts S r (Function.update b i b_i') v R i) :
    icatUserPayoff S r u (Function.update b i b_i') v R i = 0 ∧
      icatUserPayoff S r u (Function.update b i b_i') v R i ≤
        icatUserPayoff S r u (Function.update b i (u i)) v R i := by
  have hnot_win : i ∉ icatWinners S r (Function.update b i b_i') v R := by
    intro hmem
    by_cases hS : S.Nonempty
    · have hsub := icatWinners_subset_icatPruneStep hS r (Function.update b i b_i') v R hmem
      rw [mem_icatPruneStep] at hsub
      exact hrej hsub.2
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      exact Finset.notMem_empty i (icatWinners_subset ∅ r _ v R hmem)
  have hpay0 : icatUserPayoff S r u (Function.update b i b_i') v R i = 0 :=
    icatUserPayoff_of_notMem hnot_win
  exact ⟨hpay0, hpay0 ▸ icat_individuallyRational S r u (Function.update b i (u i)) v R
    (Function.update_self i (u i) b)⟩

/-- Round-by-round dominance of rejecting when `u i < icatPostedPrice S r v R`: posted prices rise
in every accepting sub-round `T ⊆ S`, so overbidding yields nonpositive payoff `≤ 0`, whereas
truthful reporting `u i` yields payoff `0`. -/
theorem icat_round_accept_dominated [DecidableEq ι] (S : Finset ι) (r : ι → ℕ)
    (u b : ι → ℝ) (v : ℕ) {R : ℝ} (hR : 0 ≤ R) {i : ι}
    (hgt : u i < icatPostedPrice S r v R) (b_i' : ℝ) :
    (∀ T ⊆ S, i ∈ T → ICatAccepts T r (Function.update b i b_i') v R i →
      icatPostedPrice S r v R ≤ icatPostedPrice T r v R) ∧
      icatUserPayoff S r u (Function.update b i b_i') v R i ≤ 0 ∧
      icatUserPayoff S r u (Function.update b i (u i)) v R i = 0 := by
  have hprice_rise : ∀ T ⊆ S, i ∈ T → ICatAccepts T r (Function.update b i b_i') v R i →
      icatPostedPrice S r v R ≤ icatPostedPrice T r v R :=
    fun T hTS _ haccT ↦ icatPostedPrice_anti_of_subset hTS r v hR haccT.1
  refine ⟨hprice_rise, ?_, ?_⟩
  · by_cases hwin : i ∈ icatWinners S r (Function.update b i b_i') v R
    · rw [icatUserPayoff_of_mem hwin]
      have hle := hprice_rise _ (icatWinners_subset S r (Function.update b i b_i') v R) hwin
        (icatAccepts_of_mem_icatWinners r (Function.update b i b_i') v R hwin)
      linarith
    · rw [icatUserPayoff_of_notMem hwin]
  · refine icatUserPayoff_of_notMem fun hwin ↦ ?_
    have hacc_u := icatAccepts_of_mem_icatWinners r (Function.update b i (u i)) v R hwin
    have hle := hacc_u.2
    rw [Function.update_self] at hle
    have hprice_le : icatPostedPrice S r v R ≤
        icatPostedPrice (icatWinners S r (Function.update b i (u i)) v R) r v R :=
      icatPostedPrice_anti_of_subset
        (icatWinners_subset S r (Function.update b i (u i)) v R) r v hR hacc_u.1
    linarith

/-- Dominant-strategy incentive compatibility (`DSIC`) of `iCAT`: for any `0 ≤ R`, user `i`,
other users' bid profile `b`, and deviating bid `b_i'`, reporting the true valuation `u i`
maximizes user `i`'s payoff. -/
theorem icat_dsic [DecidableEq ι] (U : Finset ι) (r : ι → ℕ) (u b : ι → ℝ)
    (v : ℕ) {R : ℝ} (hR : 0 ≤ R) (i : ι) (b_i' : ℝ) :
    icatUserPayoff U r u (Function.update b i b_i') v R i ≤
      icatUserPayoff U r u (Function.update b i (u i)) v R i := by
  let bStar := Function.update b i (u i)
  let bDev := Function.update b i b_i'
  change icatUserPayoff U r u bDev v R i ≤ icatUserPayoff U r u bStar v R i
  have hir : 0 ≤ icatUserPayoff U r u bStar v R i :=
    icat_individuallyRational U r u bStar v R (Function.update_self i (u i) b)
  by_cases hi_dev : i ∈ icatWinners U r bDev v R
  · rw [icatUserPayoff_of_mem hi_dev]
    let WDev := icatWinners U r bDev v R
    let WStar := icatWinners U r bStar v R
    by_cases hlt : u i < icatPostedPrice WDev r v R
    · exact (sub_neg.mpr hlt).le.trans hir
    · push Not at hlt
      have hacc_star : ∀ j ∈ WDev, ICatAccepts WDev r bStar v R j := by
        intro j hj
        have hj_dev := icatAccepts_of_mem_icatWinners r bDev v R hj
        refine ⟨hj_dev.1, ?_⟩
        by_cases hji : j = i
        · subst hji; simpa [bStar] using hlt
        · have hbj : bStar j = bDev j := by simp [bStar, bDev, hji]
          rw [hbj]
          exact hj_dev.2
      have hsub : WDev ⊆ WStar :=
        subset_icatWinners_of_accepting (icatWinners_subset U r bDev v R) r bStar v hR hacc_star
      rw [icatUserPayoff_of_mem (hsub hi_dev)]
      have hprice_le : icatPostedPrice WStar r v R ≤ icatPostedPrice WDev r v R :=
        icatPostedPrice_anti_of_subset hsub r v hR
          (icatAccepts_of_mem_icatWinners r bDev v R hi_dev).1
      linarith
  · rw [icatUserPayoff_of_notMem hi_dev]
    exact hir

/-- Dominant-strategy incentive compatibility (`DSIC`) of `iCAT` for request-weighted total user
payoff `(r i : ℝ) * icatUserPayoff U r u b v R i`. -/
theorem icat_dsic_mul_req [DecidableEq ι] (U : Finset ι) (r : ι → ℕ) (u b : ι → ℝ)
    (v : ℕ) {R : ℝ} (hR : 0 ≤ R) (i : ι) (b_i' : ℝ) :
    (r i : ℝ) * icatUserPayoff U r u (Function.update b i b_i') v R i ≤
      (r i : ℝ) * icatUserPayoff U r u (Function.update b i (u i)) v R i :=
  mul_le_mul_of_nonneg_left (icat_dsic U r u b v hR i b_i') (Nat.cast_nonneg (r i))

/-- Candidate prices in `candidatePrices U u` at which at least two users in `U` are willing to
rent VMs (`p ≤ u i`). -/
noncomputable def twoWinnerPrices (U : Finset ι) (u : ι → ℝ) : Finset ℝ :=
  @Finset.filter ℝ
    (fun p ↦ 2 ≤ (@Finset.filter ι (fun i ↦ p ≤ u i) (Classical.decPred _) U).card)
    (Classical.decPred _) (candidatePrices U u)

/-- Definitional expansion of `twoWinnerPrices`. -/
lemma twoWinnerPrices_def (U : Finset ι) (u : ι → ℝ) :
    twoWinnerPrices U u = @Finset.filter ℝ
      (fun p ↦ 2 ≤ (@Finset.filter ι (fun i ↦ p ≤ u i) (Classical.decPred _) U).card)
      (Classical.decPred _) (candidatePrices U u) :=
  rfl

/-- Membership characterization for `twoWinnerPrices`. -/
@[simp, grind =]
lemma mem_twoWinnerPrices (U : Finset ι) (u : ι → ℝ) (p : ℝ) :
    p ∈ twoWinnerPrices U u ↔ p ∈ candidatePrices U u ∧
      2 ≤ (@Finset.filter ι (fun i ↦ p ≤ u i) (Classical.decPred _) U).card := by
  classical
  rw [twoWinnerPrices_def]
  exact @Finset.mem_filter _ _ (Classical.decPred _) (candidatePrices U u) p

/-- `twoWinnerPrices U u` is a subset of `candidatePrices U u`. -/
lemma twoWinnerPrices_subset (U : Finset ι) (u : ι → ℝ) :
    twoWinnerPrices U u ⊆ candidatePrices U u :=
  fun p hp ↦ (mem_twoWinnerPrices U u p).mp hp |>.1

/-- Two-winner benchmark revenue `OptRev^{\ge 2}`: maximum of `bsRevenue U r u v p` over
`p ∈ candidatePrices U u` having at least two accepting users in `U`, and `0` if none exist. -/
noncomputable def bsOptRevTwo (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) : ℝ :=
  if h : (twoWinnerPrices U u).Nonempty then
    (twoWinnerPrices U u).sup' h (bsRevenue U r u v) else 0

/-- Definitional expansion of `bsOptRevTwo`. -/
lemma bsOptRevTwo_def (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) :
    bsOptRevTwo U r u v = if h : (twoWinnerPrices U u).Nonempty then
      (twoWinnerPrices U u).sup' h (bsRevenue U r u v) else 0 :=
  rfl

/-- `bsOptRevTwo` is always nonnegative when user valuations in `U` are nonnegative. -/
lemma bsOptRevTwo_nonneg (U : Finset ι) (r : ι → ℕ) {u : ι → ℝ}
    (hu : ∀ i ∈ U, 0 ≤ u i) (v : ℕ) : 0 ≤ bsOptRevTwo U r u v := by
  rw [bsOptRevTwo_def]
  split_ifs with h
  · obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup' h (bsRevenue U r u v)
    rw [hmax]
    have hpcand := twoWinnerPrices_subset U u hp
    rw [candidatePrices_def] at hpcand
    rcases Finset.mem_insert.mp hpcand with rfl | himg
    · rw [bsRevenue_zero]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg
      exact bsRevenue_nonneg U r u v (hu i hi)
  · exact le_rfl

/-- Every two-winner candidate price achieves revenue at most `bsOptRevTwo U r u v`. -/
lemma bsRevenue_le_bsOptRevTwo {U : Finset ι} (r : ι → ℕ) (u : ι → ℝ) (v : ℕ)
    {p : ℝ} (hp : p ∈ twoWinnerPrices U u) : bsRevenue U r u v p ≤ bsOptRevTwo U r u v := by
  rw [bsOptRevTwo_def, dite_eq_left ⟨p, hp⟩]
  exact Finset.le_sup' (bsRevenue U r u v) hp

/-- `bsOptRevTwo` is always at most `bsOptRev`. -/
theorem bsOptRevTwo_le_bsOptRev (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ) (v : ℕ) :
    bsOptRevTwo U r u v ≤ bsOptRev U r u v := by
  rw [bsOptRevTwo_def]
  split_ifs with h
  · exact Finset.sup'_le h _ fun p _ ↦ bsRevenue_le_bsOptRev U r u v p
  · exact bsOptRev_nonneg U r u v

/-- When `2 ≤ U.card` and user valuations in `U` are nonnegative, `bsOptRevTwo U r u v` is the
exact global maximum (`IsGreatest`) of `bsRevenue U r u v p` over all real prices `p : ℝ`
having at least two accepting users `2 ≤ (U.filter (fun i ↦ p ≤ u i)).card`. -/
theorem isGreatest_bsRevenue_twoWinner (U : Finset ι) (r : ι → ℕ) {u : ι → ℝ}
    (hu : ∀ i ∈ U, 0 ≤ u i) (hU2 : 2 ≤ U.card) (v : ℕ) :
    IsGreatest
      {rev : ℝ | ∃ p : ℝ,
        2 ≤ (@Finset.filter ι (fun i ↦ p ≤ u i) (Classical.decPred _) U).card ∧
        bsRevenue U r u v p = rev}
      (bsOptRevTwo U r u v) := by
  have h0_filter :
      @Finset.filter ι (fun i ↦ (0 : ℝ) ≤ u i) (Classical.decPred _) U = U := by
    ext i
    rw [@Finset.mem_filter _ _ (Classical.decPred _) U i]
    exact and_iff_left_of_imp (hu i)
  have h0_mem : (0 : ℝ) ∈ twoWinnerPrices U u := by
    rw [mem_twoWinnerPrices, h0_filter]
    exact ⟨zero_mem_candidatePrices U u, hU2⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨pStar, hpStar_mem, hmax⟩ :=
      Finset.exists_mem_eq_sup' ⟨0, h0_mem⟩ (bsRevenue U r u v)
    refine ⟨pStar, ((mem_twoWinnerPrices U u pStar).mp hpStar_mem).2, ?_⟩
    rw [bsOptRevTwo_def, dite_eq_left ⟨0, h0_mem⟩, ← hmax]
  · rintro _ ⟨p, hp2, rfl⟩
    by_cases hp0 : p ≤ 0
    · exact (bsRevenue_nonpos U r u v hp0).trans (bsOptRevTwo_nonneg U r hu v)
    · push Not at hp0
      let S := @Finset.filter ι (fun i ↦ p ≤ u i) (Classical.decPred _) U
      have hS : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_two hp2)
      let pStar := (S.image u).min' (hS.image u)
      have hpStar_mem_img : pStar ∈ S.image u := Finset.min'_mem (S.image u) (hS.image u)
      obtain ⟨i₀, hi₀S, hi₀_eq⟩ := Finset.mem_image.mp hpStar_mem_img
      rw [@Finset.mem_filter _ _ (Classical.decPred _) U i₀] at hi₀S
      have hp_le : p ≤ pStar := hi₀_eq ▸ hi₀S.2
      have hpStar_cand : pStar ∈ candidatePrices U u :=
        hi₀_eq ▸ val_mem_candidatePrices u hi₀S.1
      have hpStar_le_of_mem : ∀ i ∈ S, pStar ≤ u i := fun i hi ↦
        Finset.min'_le (S.image u) (u i) (Finset.mem_image_of_mem u hi)
      have hS_sub : S ⊆ @Finset.filter ι (fun i ↦ pStar ≤ u i) (Classical.decPred _) U := by
        intro i hi
        rw [@Finset.mem_filter _ _ (Classical.decPred _) U i]
        have hiS := hi
        rw [@Finset.mem_filter _ _ (Classical.decPred _) U i] at hiS
        exact ⟨hiS.1, hpStar_le_of_mem i hi⟩
      have hpStar_two : pStar ∈ twoWinnerPrices U u :=
        (mem_twoWinnerPrices U u pStar).mpr
          ⟨hpStar_cand, hp2.trans (Finset.card_le_card hS_sub)⟩
      have hdem : bsDemand U r u pStar = bsDemand U r u p := by
        rw [bsDemand_def, bsDemand_def]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hiff : pStar ≤ u i ↔ p ≤ u i :=
          ⟨fun h ↦ hp_le.trans h,
            fun h ↦ hpStar_le_of_mem i
              ((@Finset.mem_filter _ _ (Classical.decPred _) U i).mpr ⟨hi, h⟩)⟩
        by_cases h : p ≤ u i
        · simp [h, hiff.mpr h]
        · have h' : ¬ pStar ≤ u i := fun hps ↦ h (hiff.mp hps)
          simp [h, h']
      have hrev_le : bsRevenue U r u v p ≤ bsRevenue U r u v pStar := by
        rw [bsRevenue_def, bsRevenue_def, hdem]
        exact mul_le_mul_of_nonneg_right hp_le
          (le_min (bsDemand_nonneg U r u p) (Nat.cast_nonneg v))
      exact hrev_le.trans (bsRevenue_le_bsOptRevTwo r u v hpStar_two)

/-- Sharp revenue guarantee of `iCAT`: for `0 ≤ R` and nonnegative user valuations in `U`,
if `R ≤ bsOptRev U r u v`, then `icatRevenue U r u v R = R`. -/
theorem icat_revenue_eq_of_le_bsOptRev (U : Finset ι) (r : ι → ℕ) {u : ι → ℝ}
    (hu : ∀ i ∈ U, 0 ≤ u i) (v : ℕ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ bsOptRev U r u v) : icatRevenue U r u v R = R := by
  classical
  rw [icatRevenue_def]
  rcases eq_or_lt_of_le hR0 with rfl | hRpos
  · by_cases hU : U.Nonempty
    · have hsub : U ⊆ icatWinners U r u v 0 :=
        subset_icatWinners_of_accepting Subset.rfl r u v le_rfl fun i hi ↦
          ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), (icatPostedPrice_zero U r v).symm ▸ hu i hi⟩
      rw [ite_eq_left (hU.mono hsub)]
    · rw [ite_eq_right (fun hW ↦ hU (hW.mono (icatWinners_subset U r u v 0)))]
  · obtain ⟨pStar, hpStar_cand, hmax⟩ := Finset.exists_mem_eq_sup'
      (Finset.insert_nonempty 0 (U.image u)) (bsRevenue U r u v)
    have hrev_eq : bsRevenue U r u v pStar = bsOptRev U r u v :=
      hmax.symm.trans (bsOptRev_def U r u v).symm
    have hrev_pos : 0 < bsRevenue U r u v pStar := hrev_eq ▸ lt_of_lt_of_le hRpos hR
    have hpStar_ne : pStar ≠ 0 := by
      rintro rfl
      rw [bsRevenue_zero] at hrev_pos
      exact lt_irrefl 0 hrev_pos
    obtain ⟨i₀, hi₀U, hi₀_eq⟩ := Finset.mem_image.mp
      ((Finset.mem_insert.mp hpStar_cand).resolve_left hpStar_ne)
    let SStar := U.filter (fun i ↦ pStar ≤ u i)
    have hSStar_ne : SStar.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨hi₀U, hi₀_eq.symm.le⟩⟩
    have hdem_eq : bsDemand U r u pStar = ∑ i ∈ SStar, (r i : ℝ) := by
      rw [bsDemand_def, ← Finset.sum_filter]
    have hprod_ge : R ≤ pStar * min (∑ i ∈ SStar, (r i : ℝ)) (v : ℝ) := by
      rw [← hdem_eq, ← bsRevenue_def, hrev_eq]
      exact hR
    have hmin_pos : 0 < min (∑ i ∈ SStar, (r i : ℝ)) (v : ℝ) := by
      by_contra hle
      push Not at hle
      have hmin0 : min (∑ i ∈ SStar, (r i : ℝ)) (v : ℝ) = 0 :=
        le_antisymm hle
          (le_min (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg v))
      rw [hmin0, mul_zero] at hprod_ge
      linarith
    have hprice_le : icatPostedPrice SStar r v R ≤ pStar := by
      rw [icatPostedPrice_def, div_le_iff₀ hmin_pos]
      simpa [mul_comm] using hprod_ge
    have hsub : SStar ⊆ icatWinners U r u v R := by
      refine subset_icatWinners_of_accepting (Finset.filter_subset _ U) r u v hR0 fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      exact ⟨fun _ ↦ hmin_pos, hprice_le.trans hi.2⟩
    rw [ite_eq_left (hSStar_ne.mono hsub)]

/-- `iCAT` achieves target revenue `R` whenever `0 ≤ R ≤ bsOptRevTwo U r u v` and user
valuations in `U` are nonnegative. -/
theorem icat_revenue_of_le_bsOptRevTwo (U : Finset ι) (r : ι → ℕ) {u : ι → ℝ}
    (hu : ∀ i ∈ U, 0 ≤ u i) (v : ℕ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R ≤ bsOptRevTwo U r u v) : icatRevenue U r u v R = R :=
  icat_revenue_eq_of_le_bsOptRev U r hu v hR0 (hR.trans (bsOptRevTwo_le_bsOptRev U r u v))

/-- When target revenue `R` strictly exceeds `bsOptRev U r u v`, `iCAT` produces `0` revenue. -/
theorem icat_revenue_eq_zero_of_bsOptRev_lt (U : Finset ι) (r : ι → ℕ) (u : ι → ℝ)
    (v : ℕ) {R : ℝ} (hR : bsOptRev U r u v < R) : icatRevenue U r u v R = 0 := by
  rw [icatRevenue_def]
  split_ifs with hW
  · exfalso
    obtain ⟨i₀, hi₀⟩ := hW
    let W := icatWinners U r u v R
    have hRpos : 0 < R := lt_of_le_of_lt (bsOptRev_nonneg U r u v) hR
    have hmin_pos : 0 < min (∑ j ∈ W, (r j : ℝ)) (v : ℝ) :=
      (icatAccepts_of_mem_icatWinners r u v R hi₀).1 hRpos
    let p := icatPostedPrice W r v R
    have hdem_le : ∑ j ∈ W, (r j : ℝ) ≤ bsDemand U r u p := by
      rw [bsDemand_def]
      calc ∑ j ∈ W, (r j : ℝ)
          = ∑ j ∈ W, (if p ≤ u j then (r j : ℝ) else 0) :=
            Finset.sum_congr rfl fun j hj ↦
              (ite_eq_left (icatAccepts_of_mem_icatWinners r u v R hj).2).symm
        _ ≤ ∑ j ∈ U, (if p ≤ u j then (r j : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg (icatWinners_subset U r u v R) fun _ _ _ ↦ by
              split_ifs <;> positivity
    have hR_le : R ≤ bsRevenue U r u v p := by
      rw [bsRevenue_def]
      calc R = p * min (∑ j ∈ W, (r j : ℝ)) (v : ℝ) := (div_mul_cancel₀ R (ne_of_gt hmin_pos)).symm
        _ ≤ p * min (bsDemand U r u p) (v : ℝ) :=
          mul_le_mul_of_nonneg_left (min_le_min_right (v : ℝ) hdem_le) (div_pos hRpos hmin_pos).le
    exact absurd (hR_le.trans (bsRevenue_le_bsOptRev U r u v p)) (not_le_of_gt hR)
  · rfl

end IcatGuarantees

end Papers.arxiv_2101_06129
