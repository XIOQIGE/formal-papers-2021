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

public import Papers.arxiv_2101_06129.CombinedAlgorithm
public import Papers.arxiv_2101_06129.PerturbationAnalysis

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples (`arXiv:2101.06129v1`)

Provides compiling Lean 4 counterexamples on genuine, non-degenerate `MECNetwork` carriers verifying
each item documented in `Papers/arxiv_2101_06129/README.md` (`## Formalization Notes`) under
standard Lean axioms:

1. **Theorem 4 (`main.tex:647–649`, `iCAT` Revenue Threshold)**: `errataThm4Network` has `3` users
   at base station `0` (`r = 1`, `u = ![1, 1/5, 1/5]`, supply `v = 1`), giving
   `bsOptRevTwo ≤ 1/5 < 1 ≤ bsOptRev`, so target `R = 1` satisfies `bsOptRevTwo < R` yet
   `icatRevenue = R ≠ 0`, disproving the literal `"0 otherwise"` clause against `OptRev^{\ge 2}`.
2. **Theorem 6 (`main.tex:723–743`, `PUFF` 4-Competitiveness)**:
   - *Missing `2 ≤ v` supply floor*: on `errataThm6UnitSupplyNetwork` (`v = 1`, even user count
     `2` unit-request users with valuations `1, 4/5`), `0 < bsOptRevTwo / 4` yet
     `puffExpectedRevCoin = 0` and `puffExpectedRevEqual = 0`.
   - *Single-winner `bsOptRev` gap*: on `errataThm6SingleWinnerNetwork` (`v = 2`, unit requests,
     valuations `1, 1/10`), `bsOptRev = 1` while `puffExpectedRevCoin ≤ 1 / 10 < 1 / 4` and
     `puffExpectedRevEqual ≤ 1 / 10 < 1 / 4`.
   - *Reversed inequality `(c)` in Eq. (16)*: on `U* = Fin 4` and `v = 2`, the expected split
     bound yields `7 / 8 < 1 = min (2 / 2) (5 / 4)`.
3. **Equation (25) (`main.tex:821–823`, Perturbed Revenue Gap)**: on `errataEq25Network` (`K = 2`,
   `V = 1`, symmetric `npOptRev = 1`), with `a = 1`, `ψ = 1 / 2`, `β = 1 / 20`, and asymmetric
   error weights `ρ (-1) = 9/10`, `ρ 0 = 1/20`, `ρ 1 = 1/20`, the unperturbed bound RHS satisfies
   `2 * ΦMax * (1 - exp (-2 * β * ψMax)) ≤ 1 / 10`, whereas both the pointwise and total expected
   perturbed-revenue gaps strictly exceed `1 / 10` under both prior and stationary conditional
   perturbed evaluations.
4. **Theorem 1 Proof Eq. (11) (`main.tex:479`, Multiplier Sign `λ ≥ 0`)**: on
   `errataThm1KktNetwork` (`K = 2`, `V = 1`, `1` unit-request user per base station with
   valuation `1 / 4`), at `β = 1` the Gibbs–Boltzmann distribution `π* = mapStationaryDist` and
   Lagrange multiplier `λ* = vpApproxMultiplier` satisfy KKT stationarity and normalization
   `∑ v, π* v = 1`, yet `λ* = Real.log (2 * Real.exp (-(3 / 4))) < 0`.

## Main declarations

- `Papers.arxiv_2101_06129.errataThm4Network`,
  `Papers.arxiv_2101_06129.errata_thm4_icat_nonzero_above_bsOptRevTwo`: Theorem 4 counterexample.
- `Papers.arxiv_2101_06129.errataThm6UnitSupplyNetwork`,
  `Papers.arxiv_2101_06129.errata_thm6_supply_one_counterexample`: Theorem 6 (`v = 1`)
  counterexample.
- `Papers.arxiv_2101_06129.errataThm6SingleWinnerNetwork`,
  `Papers.arxiv_2101_06129.errata_thm6_bsOptRev_counterexample`: unconstrained `bsOptRev`
  counterexample at `v = 2`.
- `Papers.arxiv_2101_06129.errata_thm6_proof_step_c_counterexample`: exact failure of proof
  inequality `(c)` (`7 / 8 < 1`).
- `Papers.arxiv_2101_06129.errataEq25Network`,
  `Papers.arxiv_2101_06129.errata_eq25_counterexample`: Equation (25) counterexample showing the
  necessity of the additive `ψMax` term.
- `Papers.arxiv_2101_06129.errataThm1KktNetwork`,
  `Papers.arxiv_2101_06129.errata_thm1_kkt_lambda_neg`: Theorem 1 proof Equation (11)
  counterexample showing `vpApproxMultiplier < 0`.

## Source correspondence

- `main.tex` (`arXiv:2101.06129v1`, lines 479, 647–649, 723–743,
  821–823).
-/

@[expose] public section

namespace Papers.arxiv_2101_06129

open scoped BigOperators
open Finset

section ErrataCounterexamples

/-! ### 1. Theorem 4 Counterexample (`bsOptRevTwo < R ≤ bsOptRev`) -/

/-- Valuations `(1, 1/5, 1/5)` at base station `0` and `(4/5, 3/5, 2/5)` at base station `1`. -/
noncomputable def errataThm4Val (k : Fin 2) (i : Fin 3) : ℝ :=
  match k.val, i.val with
  | 0, 0 => 1
  | 0, 1 => 1 / 5
  | 0, 2 => 1 / 5
  | 1, 0 => 4 / 5
  | 1, 1 => 3 / 5
  | 1, 2 => 2 / 5
  | _, _ => 0

/-- Evaluation of `errataThm4Val`. -/
lemma errataThm4Val_apply (k : Fin 2) (i : Fin 3) :
    errataThm4Val k i =
      match k.val, i.val with
      | 0, 0 => 1
      | 0, 1 => 1 / 5
      | 0, 2 => 1 / 5
      | 1, 0 => 4 / 5
      | 1, 1 => 3 / 5
      | 1, 2 => 2 / 5
      | _, _ => 0 :=
  rfl

/-- Concrete 2-BS, 2-VM `MECNetwork` counterexample for the literal `"0 otherwise"` clause of
Theorem 4 (`main.tex:647–649`) at `v = 1`. -/
noncomputable def errataThm4Network : MECNetwork 2 where
  totalVMs := 2
  User _ := Fin 3
  users _ := Finset.univ
  req _ _ := 1
  val := errataThm4Val
  val_nonneg k i _ := by fin_cases k <;> fin_cases i <;> norm_num [errataThm4Val]
  val_le_one k i _ := by fin_cases k <;> fin_cases i <;> norm_num [errataThm4Val]

/-- Evaluation of `errataThm4Network.val`. -/
lemma errataThm4Network_val (k : Fin 2) (i : errataThm4Network.User k) :
    errataThm4Network.val k i = errataThm4Val k i :=
  rfl

/-- Counterexample to the literal Theorem 4 claim: at base station `0` of `errataThm4Network` with
`v = 1`, `bsOptRevTwo ≤ 1 / 5 < 1 ≤ bsOptRev`, yet for target `R = 1` (`bsOptRevTwo < R`) we obtain
`icatRevenue U r u 1 1 = 1 ≠ 0`. -/
theorem errata_thm4_icat_nonzero_above_bsOptRevTwo :
    let k : Fin 2 := ⟨0, by omega⟩
    let U := errataThm4Network.users k
    let r := errataThm4Network.req k
    let u := errataThm4Network.val k
    bsOptRevTwo U r u 1 < (1 : ℝ) ∧
      (1 : ℝ) ≤ bsOptRev U r u 1 ∧
      icatRevenue U r u 1 1 = 1 ∧
      icatRevenue U r u 1 1 ≠ 0 := by
  dsimp only
  let k : Fin 2 := ⟨0, by omega⟩
  let U : Finset (Fin 3) := Finset.univ
  let r : Fin 3 → ℕ := fun _ ↦ 1
  let u : Fin 3 → ℝ := errataThm4Val k
  suffices h : bsOptRevTwo U r u 1 < (1 : ℝ) ∧
      (1 : ℝ) ≤ bsOptRev U r u 1 ∧
      icatRevenue U r u 1 1 = 1 ∧
      icatRevenue U r u 1 1 ≠ 0 from h
  have hu : ∀ i ∈ U, 0 ≤ u i := errataThm4Network.val_nonneg k
  have htwo_le : bsOptRevTwo U r u 1 ≤ 1 / 5 := by
    rw [bsOptRevTwo_def]
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun p hp ↦ ?_
      rw [mem_twoWinnerPrices] at hp
      have hp_le : p ≤ 1 / 5 := by
        by_contra hgt
        push Not at hgt
        have hsub : (U.filter (fun i ↦ p ≤ u i)) ⊆ ({(0 : Fin 3)} : Finset (Fin 3)) := by
          intro i hi
          rw [Finset.mem_filter] at hi
          have hpu := hi.2
          dsimp only [u] at hpu
          rw [errataThm4Val_apply] at hpu
          fin_cases i
          · simp
          · exfalso; norm_num at hpu; linarith
          · exfalso; norm_num at hpu; linarith
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_singleton] at hcard
        omega
      have hdem_nn : 0 ≤ bsDemand U r u p := bsDemand_nonneg U r u p
      have hmin : min (bsDemand U r u p) ((1 : ℕ) : ℝ) ≤ 1 := by
        rw [Nat.cast_one]
        exact min_le_right _ _
      by_cases hp0 : 0 ≤ p
      · rw [bsRevenue_def]
        exact (mul_le_mul hp_le hmin (le_min hdem_nn (Nat.cast_nonneg 1)) (by norm_num)).trans
          (by norm_num)
      · push Not at hp0
        exact (bsRevenue_nonpos U r u 1 hp0.le).trans (by norm_num)
    · norm_num
  have hopt_ge : (1 : ℝ) ≤ bsOptRev U r u 1 := by
    have hdem : (1 : ℝ) ≤ bsDemand U r u 1 := by
      rw [bsDemand_def]
      refine le_trans ?_ (Finset.single_le_sum
        (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (0 : Fin 3)))
      have hval0 : u 0 = 1 := by
        dsimp only [u]; rw [errataThm4Val_apply]; rfl
      have hreq0 : r 0 = 1 := rfl
      rw [hval0, hreq0]
      norm_num
    calc (1 : ℝ) = 1 * min (bsDemand U r u 1) ((1 : ℕ) : ℝ) := by
          rw [Nat.cast_one, min_eq_right hdem, mul_one]
      _ = bsRevenue U r u 1 1 := (bsRevenue_def U r u 1 1).symm
      _ ≤ bsOptRev U r u 1 := bsRevenue_le_bsOptRev U r u 1 1
  have hicat := icat_revenue_eq_of_le_bsOptRev U r hu 1 zero_le_one hopt_ge
  exact ⟨lt_of_le_of_lt htwo_le (by norm_num), hopt_ge, hicat, by rw [hicat]; norm_num⟩

/-! ### 2. Theorem 6 Counterexamples (`v = 1`, `bsOptRev`, and Inequality `(c)`) -/

/-- Valuations `(1, 4/5)` at base station `0` and `(4/5, 3/5)` at base station `1`. -/
noncomputable def errataThm6UnitVal (k : Fin 2) (i : Fin 2) : ℝ :=
  match k.val, i.val with
  | 0, 0 => 1
  | 0, 1 => 4 / 5
  | 1, 0 => 4 / 5
  | 1, 1 => 3 / 5
  | _, _ => 0

/-- Evaluation of `errataThm6UnitVal`. -/
lemma errataThm6UnitVal_apply (k : Fin 2) (i : Fin 2) :
    errataThm6UnitVal k i =
      match k.val, i.val with
      | 0, 0 => 1
      | 0, 1 => 4 / 5
      | 1, 0 => 4 / 5
      | 1, 1 => 3 / 5
      | _, _ => 0 :=
  rfl

/-- Concrete even-user-count, unit-request `MECNetwork` counterexample showing that Theorem 6
fails at supply `v = 1`: excess demand triggers `puffCap₁ = ⌊1 / 2⌋ = 0`, collapsing `PUFF`
revenue to `0` while `0 < bsOptRevTwo / 4`. -/
noncomputable def errataThm6UnitSupplyNetwork : MECNetwork 2 where
  totalVMs := 2
  User _ := Fin 2
  users _ := Finset.univ
  req _ _ := 1
  val := errataThm6UnitVal
  val_nonneg k i _ := by fin_cases k <;> fin_cases i <;> norm_num [errataThm6UnitVal]
  val_le_one k i _ := by fin_cases k <;> fin_cases i <;> norm_num [errataThm6UnitVal]

/-- Evaluation of `errataThm6UnitSupplyNetwork.val`. -/
lemma errataThm6UnitSupplyNetwork_val (k : Fin 2) (i : errataThm6UnitSupplyNetwork.User k) :
    errataThm6UnitSupplyNetwork.val k i = errataThm6UnitVal k i :=
  rfl

private lemma icatRevenue_target_zero {ι : Type*} (U : Finset ι) (r : ι → ℕ)
    (b : ι → ℝ) (v : ℕ) : icatRevenue U r b v 0 = 0 := by
  rw [icatRevenue_def]
  split_ifs <;> rfl

private lemma bsOptRev_zero {ι : Type*} (U : Finset ι) (r : ι → ℕ)
    (u : ι → ℝ) : bsOptRev U r u 0 = 0 := by
  rw [bsOptRev_def]
  refine le_antisymm
    (Finset.sup'_le _ _ fun p _ ↦ by
      rw [bsRevenue_def, Nat.cast_zero, min_eq_right (bsDemand_nonneg _ _ _ _), mul_zero])
    (le_trans
      (by rw [bsRevenue_def, Nat.cast_zero, min_eq_right (bsDemand_nonneg _ _ _ _), mul_zero])
      (Finset.le_sup' _ (zero_mem_candidatePrices _ _)))

/-- Failure of Theorem 6 when `v = 1` (even with `Even U.card` for Algorithm 3's equal-size
partition) under both coin-flip and equal-size partitioning: `0 < bsOptRevTwo U r u 1 / 4` yet
`puffExpectedRevCoin U r u 1 = 0` and `puffExpectedRevEqual U r u 1 = 0`. -/
theorem errata_thm6_supply_one_counterexample :
    let k : Fin 2 := ⟨0, by omega⟩
    let U := errataThm6UnitSupplyNetwork.users k
    let r := errataThm6UnitSupplyNetwork.req k
    let u := errataThm6UnitSupplyNetwork.val k
    Even U.card ∧
      (∀ i ∈ U, r i = 1) ∧
      0 < bsOptRevTwo U r u 1 / 4 ∧
      puffExpectedRevCoin U r u 1 = 0 ∧
      puffExpectedRevEqual U r u 1 = 0 ∧
      puffExpectedRevCoin U r u 1 < bsOptRevTwo U r u 1 / 4 ∧
      puffExpectedRevEqual U r u 1 < bsOptRevTwo U r u 1 / 4 := by
  dsimp only
  let k : Fin 2 := ⟨0, by omega⟩
  let U : Finset (Fin 2) := Finset.univ
  let r : Fin 2 → ℕ := fun _ ↦ 1
  let u : Fin 2 → ℝ := errataThm6UnitVal k
  suffices h : Even U.card ∧
      (∀ i ∈ U, r i = 1) ∧
      0 < bsOptRevTwo U r u 1 / 4 ∧
      puffExpectedRevCoin U r u 1 = 0 ∧
      puffExpectedRevEqual U r u 1 = 0 ∧
      puffExpectedRevCoin U r u 1 < bsOptRevTwo U r u 1 / 4 ∧
      puffExpectedRevEqual U r u 1 < bsOptRevTwo U r u 1 / 4 from h
  have heven : Even U.card := by simp [U]
  have hu : ∀ i ∈ U, 0 ≤ u i := errataThm6UnitSupplyNetwork.val_nonneg k
  have hr : ∀ i ∈ U, r i = 1 := fun _ _ ↦ rfl
  have hcap₁ : puffCap₁ U r 1 = 0 := by
    rw [puffCap₁_def]
    have hsum : (1 : ℕ) < ∑ i ∈ U, r i := by
      have hcard : U.card = 2 := Fintype.card_fin 2
      have heq : ∑ i ∈ U, r i = 2 := by
        calc ∑ i ∈ U, r i = ∑ _i ∈ U, 1 := Finset.sum_congr rfl fun i hi ↦ hr i hi
          _ = U.card := by simp
          _ = 2 := hcard
      omega
    rw [ite_eq_left hsum]
  have hsplit_zero : ∀ S₁ : Finset (Fin 2), puffRevenueOnSplit U r u 1 S₁ = 0 := by
    intro S₁
    rw [puffRevenueOnSplit_def, hcap₁,
      opaRevenue_eq_bsOptRev S₁ r (fun i _ ↦ hu i (mem_univ i)) 0,
      bsOptRev_zero, icatRevenue_target_zero]
    have hicat₁ : icatRevenue S₁ r u 0 (opaRevenue (U \ S₁) r u (puffCap₂ U r 1)) = 0 := by
      rcases eq_or_lt_of_le (opaRevenue_nonneg (U \ S₁) r
          (fun i _ ↦ hu i (mem_univ i)) (puffCap₂ U r 1)) with h0 | hpos
      · rw [← h0, icatRevenue_target_zero]
      · refine icat_revenue_eq_zero_of_bsOptRev_lt S₁ r u 0 ?_
        rw [bsOptRev_zero]
        exact hpos
    rw [hicat₁, add_zero]
  have hcoin0 : puffExpectedRevCoin U r u 1 = 0 := by
    rw [puffExpectedRevCoin_def]
    simp [hsplit_zero]
  have heq0 : puffExpectedRevEqual U r u 1 = 0 := by
    rw [puffExpectedRevEqual_def]
    simp [hsplit_zero]
  have hbench_pos : 0 < bsOptRevTwo U r u 1 / 4 := by
    let i0 : Fin 2 := ⟨0, by decide⟩
    let i1 : Fin 2 := ⟨1, by decide⟩
    have hi0 : u i0 = 1 := by
      dsimp only [u]; rw [errataThm6UnitVal_apply]; rfl
    have hi1 : u i1 = 4 / 5 := by
      dsimp only [u]; rw [errataThm6UnitVal_apply]; rfl
    have hge := bsOptRevTwo_ge_of_pair U r u 1 (mem_univ i0) (mem_univ i1) (mem_univ i1)
      (Fin.ne_of_val_ne (by decide)) (by rw [hi1, hi0]; norm_num) le_rfl (by simp [r])
    rw [hi1] at hge
    norm_num at hge
    linarith
  exact ⟨heven, hr, hbench_pos, hcoin0, heq0, by linarith, by linarith⟩

/-- Valuations `(1, 1/10)` at both base stations for the `bsOptRev` gap counterexample at
`v = 2`. -/
noncomputable def errataThm6SingleVal (_ : Fin 2) (i : Fin 2) : ℝ :=
  if i.val = 0 then 1 else 1 / 10

/-- Evaluation of `errataThm6SingleVal`. -/
lemma errataThm6SingleVal_apply (k : Fin 2) (i : Fin 2) :
    errataThm6SingleVal k i = if i.val = 0 then 1 else 1 / 10 :=
  rfl

/-- Unit-request 2-BS, 4-VM `MECNetwork` showing why Theorem 6 requires `bsOptRevTwo` rather than
unconstrained `bsOptRev`: at `v = 2`, `bsOptRev = 1` yet `puffExpectedRevCoin ≤ 1 / 10 < 1 / 4` and
`puffExpectedRevEqual ≤ 1 / 10 < 1 / 4`. -/
noncomputable def errataThm6SingleWinnerNetwork : MECNetwork 2 where
  totalVMs := 4
  User _ := Fin 2
  users _ := Finset.univ
  req _ _ := 1
  val := errataThm6SingleVal
  val_nonneg _ i _ := by fin_cases i <;> norm_num [errataThm6SingleVal]
  val_le_one _ i _ := by fin_cases i <;> norm_num [errataThm6SingleVal]

/-- Evaluation of `errataThm6SingleWinnerNetwork.val`. -/
lemma errataThm6SingleWinnerNetwork_val (k : Fin 2) (i : errataThm6SingleWinnerNetwork.User k) :
    errataThm6SingleWinnerNetwork.val k i = errataThm6SingleVal k i :=
  rfl

/-- Unconstrained `bsOptRev` counterexample: on `errataThm6SingleWinnerNetwork` at `v = 2`,
`bsOptRev U r u 2 ≥ 1` while `puffExpectedRevCoin U r u 2 ≤ 1 / 10 < bsOptRev U r u 2 / 4` and
`puffExpectedRevEqual U r u 2 ≤ 1 / 10 < bsOptRev U r u 2 / 4`. -/
theorem errata_thm6_bsOptRev_counterexample :
    let k : Fin 2 := ⟨0, by omega⟩
    let U := errataThm6SingleWinnerNetwork.users k
    let r := errataThm6SingleWinnerNetwork.req k
    let u := errataThm6SingleWinnerNetwork.val k
    (∀ i ∈ U, r i = 1) ∧
      (1 : ℝ) ≤ bsOptRev U r u 2 ∧
      puffExpectedRevCoin U r u 2 ≤ 1 / 10 ∧
      puffExpectedRevEqual U r u 2 ≤ 1 / 10 ∧
      puffExpectedRevCoin U r u 2 < bsOptRev U r u 2 / 4 ∧
      puffExpectedRevEqual U r u 2 < bsOptRev U r u 2 / 4 := by
  dsimp only
  let k : Fin 2 := ⟨0, by omega⟩
  let U : Finset (Fin 2) := Finset.univ
  let r : Fin 2 → ℕ := fun _ ↦ 1
  let u : Fin 2 → ℝ := errataThm6SingleVal k
  suffices h : (∀ i ∈ U, r i = 1) ∧
      (1 : ℝ) ≤ bsOptRev U r u 2 ∧
      puffExpectedRevCoin U r u 2 ≤ 1 / 10 ∧
      puffExpectedRevEqual U r u 2 ≤ 1 / 10 ∧
      puffExpectedRevCoin U r u 2 < bsOptRev U r u 2 / 4 ∧
      puffExpectedRevEqual U r u 2 < bsOptRev U r u 2 / 4 from h
  let i0 : Fin 2 := 0
  let i1 : Fin 2 := 1
  have hr : ∀ i ∈ U, r i = 1 := fun _ _ ↦ rfl
  have hu : ∀ i ∈ U, 0 ≤ u i := errataThm6SingleWinnerNetwork.val_nonneg k
  have hi0_val : u i0 = 1 := by
    dsimp only [u]; rw [errataThm6SingleVal_apply]; rfl
  have hi1_val : u i1 = 1 / 10 := by
    dsimp only [u]; rw [errataThm6SingleVal_apply]; rfl
  have hopt_ge : (1 : ℝ) ≤ bsOptRev U r u 2 := by
    have hdem : (1 : ℝ) ≤ bsDemand U r u 1 := by
      rw [bsDemand_def]
      refine le_trans ?_ (Finset.single_le_sum
        (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i0))
      have hr0 : r i0 = 1 := rfl
      rw [hi0_val, hr0]
      norm_num
    have hdem_le2 : bsDemand U r u 1 ≤ 2 := by
      rw [bsDemand_def]
      calc ∑ i ∈ U, (if 1 ≤ u i then (r i : ℝ) else 0)
          ≤ ∑ _i ∈ U, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hri : (r i : ℝ) = 1 := by simp [r]
            rw [hri]; split_ifs <;> norm_num
        _ = 2 := by simp [U]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ 1 * min (bsDemand U r u 1) ((2 : ℕ) : ℝ) := by
          rw [Nat.cast_two, min_eq_left hdem_le2]
          linarith
      _ = bsRevenue U r u 2 1 := (bsRevenue_def U r u 2 1).symm
      _ ≤ bsOptRev U r u 2 := bsRevenue_le_bsOptRev U r u 2 1
  have hsum_eq : ∑ i ∈ U, r i = 2 := by
    have hcard : U.card = 2 := Fintype.card_fin 2
    calc ∑ i ∈ U, r i = ∑ _i ∈ U, 1 := Finset.sum_congr rfl fun i hi ↦ hr i hi
      _ = U.card := by simp
      _ = 2 := hcard
  have hcap₁ : puffCap₁ U r 2 = 2 := by rw [puffCap₁_def, ite_eq_right (by omega)]
  have hcap₂ : puffCap₂ U r 2 = 2 := by rw [puffCap₂_def, ite_eq_right (by omega)]
  have hsing₁_opt : bsOptRev ({i1} : Finset (Fin 2)) r u 2 ≤ 1 / 10 := by
    rw [bsOptRev_def]
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rw [bsRevenue_def]
    have hp_val : p = 0 ∨ p = 1 / 10 := by
      rw [candidatePrices_def] at hp
      rcases mem_insert.mp hp with rfl | himg
      · left; rfl
      · right
        obtain ⟨j, hj, rfl⟩ := mem_image.mp himg
        rw [mem_singleton] at hj
        subst hj
        exact hi1_val
    have hdem_le : bsDemand ({i1} : Finset (Fin 2)) r u p ≤ 1 := by
      rw [bsDemand_def, sum_singleton]
      have hr1 : (r i1 : ℝ) = 1 := by simp [r]
      rw [hr1]
      split_ifs <;> norm_num
    rcases hp_val with rfl | rfl
    · simp
    · calc (1 / 10 : ℝ) * min (bsDemand {i1} r u (1 / 10)) ((2 : ℕ) : ℝ)
          ≤ (1 / 10 : ℝ) * 1 := mul_le_mul_of_nonneg_left
            ((min_le_left _ _).trans hdem_le) (by norm_num)
        _ = 1 / 10 := mul_one _
  have hsing₀_opt : (1 : ℝ) ≤ bsOptRev ({i0} : Finset (Fin 2)) r u 2 := by
    have hdem : bsDemand ({i0} : Finset (Fin 2)) r u 1 = 1 := by
      rw [bsDemand_def, sum_singleton, hi0_val]
      have hr0 : (r i0 : ℝ) = 1 := by simp [r]
      rw [hr0]
      simp
    calc (1 : ℝ) = 1 * min (1 : ℝ) 2 := by norm_num
      _ = 1 * min (bsDemand {i0} r u 1) ((2 : ℕ) : ℝ) := by
          rw [Nat.cast_two, hdem]
      _ = bsRevenue {i0} r u 2 1 := (bsRevenue_def {i0} r u 2 1).symm
      _ ≤ bsOptRev {i0} r u 2 := bsRevenue_le_bsOptRev {i0} r u 2 1
  have hsplit_le : ∀ S₁ ∈ U.powerset, puffRevenueOnSplit U r u 2 S₁ ≤ 1 / 10 := by
    intro S₁ _
    rw [puffRevenueOnSplit_def, hcap₁, hcap₂]
    by_cases h0 : i0 ∈ S₁ <;> by_cases h1 : i1 ∈ S₁
    · dsimp only [i0, i1] at h0 h1
      have hsdiff : U \ S₁ = ∅ := by
        ext j
        simp only [U, mem_sdiff, mem_univ, true_and, notMem_empty, iff_false, Classical.not_not]
        fin_cases j
        · exact h0
        · exact h1
      have hR₂ : opaRevenue (U \ S₁) r u 2 = 0 := by
        rw [hsdiff, opaRevenue_eq_bsOptRev ∅ r (fun _ h ↦ absurd h (notMem_empty _)) 2,
          bsOptRev_def]
        refine le_antisymm
          (Finset.sup'_le _ _ fun p _ ↦ by simp [bsRevenue_def, bsDemand_def])
          (le_trans (by simp [bsRevenue_def, bsDemand_def])
            (Finset.le_sup' _ (zero_mem_candidatePrices _ _)))
      rw [hR₂, icatRevenue_target_zero]
      have hzero : icatRevenue (U \ S₁) r u 2 (opaRevenue S₁ r u 2) = 0 := by
        rw [hsdiff, icatRevenue_def]
        split_ifs with hne
        · exfalso; obtain ⟨x, hx⟩ := hne; exact notMem_empty x (icatWinners_subset _ _ _ _ _ hx)
        · rfl
      rw [hzero]; norm_num
    · dsimp only [i0, i1] at h0 h1
      have hS₁_eq : S₁ = {i0} := by
        ext j; fin_cases j <;> simp_all [i0, i1]
      have hsdiff_eq : U \ S₁ = {i1} := by
        ext j; simp only [U, mem_sdiff, mem_univ, true_and]; fin_cases j <;> simp_all [i0, i1]
      rw [hsdiff_eq]
      rw [hS₁_eq]
      have hicat₁ : icatRevenue {i0} r u 2 (opaRevenue {i1} r u 2) ≤ 1 / 10 := by
        have hR₂_nn := opaRevenue_nonneg {i1} r (fun j _ ↦ hu j (mem_univ j)) 2
        refine (icatRevenue_le {i0} r u 2 hR₂_nn).trans ?_
        rw [opaRevenue_eq_bsOptRev {i1} r (fun j _ ↦ hu j (mem_univ j)) 2]
        exact hsing₁_opt
      have hicat₂ : icatRevenue {i1} r u 2 (opaRevenue {i0} r u 2) = 0 := by
        refine icat_revenue_eq_zero_of_bsOptRev_lt {i1} r u 2 ?_
        rw [opaRevenue_eq_bsOptRev {i0} r (fun j _ ↦ hu j (mem_univ j)) 2]
        exact hsing₁_opt.trans_lt (by linarith)
      linarith
    · dsimp only [i0, i1] at h0 h1
      have hS₁_eq : S₁ = {i1} := by
        ext j; fin_cases j <;> simp_all [i0, i1]
      have hsdiff_eq : U \ S₁ = {i0} := by
        ext j; simp only [U, mem_sdiff, mem_univ, true_and]; fin_cases j <;> simp_all [i0, i1]
      rw [hsdiff_eq]
      rw [hS₁_eq]
      have hicat₁ : icatRevenue {i1} r u 2 (opaRevenue {i0} r u 2) = 0 := by
        refine icat_revenue_eq_zero_of_bsOptRev_lt {i1} r u 2 ?_
        rw [opaRevenue_eq_bsOptRev {i0} r (fun j _ ↦ hu j (mem_univ j)) 2]
        exact hsing₁_opt.trans_lt (by linarith)
      have hicat₂ : icatRevenue {i0} r u 2 (opaRevenue {i1} r u 2) ≤ 1 / 10 := by
        have hR₁_nn := opaRevenue_nonneg {i1} r (fun j _ ↦ hu j (mem_univ j)) 2
        refine (icatRevenue_le {i0} r u 2 hR₁_nn).trans ?_
        rw [opaRevenue_eq_bsOptRev {i1} r (fun j _ ↦ hu j (mem_univ j)) 2]
        exact hsing₁_opt
      linarith
    · dsimp only [i0, i1] at h0 h1
      have hS₁_eq : S₁ = ∅ := by
        ext j; fin_cases j <;> simp_all
      have hR₁ : opaRevenue S₁ r u 2 = 0 := by
        rw [hS₁_eq, opaRevenue_eq_bsOptRev ∅ r (fun _ h ↦ absurd h (notMem_empty _)) 2,
          bsOptRev_def]
        refine le_antisymm
          (Finset.sup'_le _ _ fun p _ ↦ by simp [bsRevenue_def, bsDemand_def])
          (le_trans (by simp [bsRevenue_def, bsDemand_def])
            (Finset.le_sup' _ (zero_mem_candidatePrices _ _)))
      rw [hR₁, icatRevenue_target_zero]
      have hzero : icatRevenue S₁ r u 2 (opaRevenue (U \ S₁) r u 2) = 0 := by
        rw [hS₁_eq, icatRevenue_def]
        split_ifs with hne
        · exfalso; obtain ⟨x, hx⟩ := hne; exact notMem_empty x (icatWinners_subset _ _ _ _ _ hx)
        · rfl
      rw [hzero]; norm_num
  have hcoin_le : puffExpectedRevCoin U r u 2 ≤ 1 / 10 := by
    rw [puffExpectedRevCoin_def]
    have hcard : U.card = 2 := Fintype.card_fin 2
    have hpow : (2 ^ U.card : ℝ) = 4 := by rw [hcard]; norm_num
    rw [hpow, div_le_iff₀ (by norm_num)]
    calc ∑ S₁ ∈ U.powerset, puffRevenueOnSplit U r u 2 S₁
        ≤ ∑ _S₁ ∈ U.powerset, (1 / 10 : ℝ) := Finset.sum_le_sum hsplit_le
      _ = (U.powerset.card : ℝ) * (1 / 10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 4 * (1 / 10 : ℝ) := by rw [Finset.card_powerset, hcard]; norm_num
      _ = (1 / 10 : ℝ) * 4 := by ring
  have heq_le : puffExpectedRevEqual U r u 2 ≤ 1 / 10 := by
    rw [puffExpectedRevEqual_def]
    have hcard : U.card = 2 := Fintype.card_fin 2
    have hchoose : ((U.card.choose (U.card / 2) : ℕ) : ℝ) = 2 := by rw [hcard]; norm_num
    rw [hchoose, div_le_iff₀ (by norm_num)]
    calc ∑ S₁ ∈ U.powersetCard (U.card / 2), puffRevenueOnSplit U r u 2 S₁
        ≤ ∑ _S₁ ∈ U.powersetCard (U.card / 2), (1 / 10 : ℝ) :=
          Finset.sum_le_sum fun S₁ hS₁ ↦
            hsplit_le S₁ (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hS₁).1)
      _ = ((U.powersetCard (U.card / 2)).card : ℝ) * (1 / 10 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((U.card.choose (U.card / 2) : ℕ) : ℝ) * (1 / 10 : ℝ) := by
          rw [Finset.card_powersetCard]
      _ = (1 / 10 : ℝ) * 2 := by rw [hchoose]; ring
  exact ⟨hr, hopt_ge, hcoin_le, heq_le, by linarith, by linarith⟩

/-- Counterexample to proof inequality `(c)` of Theorem 6 (`main.tex:733`): on `U* = Fin 4`
and `v = 2`, `𝔼[min (min A ⌊v/2⌋) (min B ⌈v/2⌉)] = 7 / 8 < 1 = min ⌊v/2⌋ 𝔼[min A B]`. -/
theorem errata_thm6_proof_step_c_counterexample :
    let Ustar : Finset (Fin 4) := Finset.univ
    let v : ℕ := 2
    let lhs := (∑ S₁ ∈ Ustar.powerset,
      ((min (min (Ustar ∩ S₁).card (v / 2)) (min (Ustar \ S₁).card ((v + 1) / 2)) : ℕ) : ℝ)) /
        (2 ^ Ustar.card : ℝ)
    let rhs := min ((v / 2 : ℕ) : ℝ)
      ((∑ S₁ ∈ Ustar.powerset, ((min (Ustar ∩ S₁).card (Ustar \ S₁).card : ℕ) : ℝ)) /
        (2 ^ Ustar.card : ℝ))
    lhs = 7 / 8 ∧ rhs = 1 ∧ lhs < rhs := by
  dsimp only
  have hlhs_nat : ∑ S₁ ∈ (Finset.univ : Finset (Fin 4)).powerset,
      min (min (Finset.univ ∩ S₁).card (2 / 2)) (min (Finset.univ \ S₁).card ((2 + 1) / 2)) =
      14 := by decide
  have hrhs_nat : ∑ S₁ ∈ (Finset.univ : Finset (Fin 4)).powerset,
      min (Finset.univ ∩ S₁).card (Finset.univ \ S₁).card = 20 := by decide
  have hlhs_real : (∑ S₁ ∈ (Finset.univ : Finset (Fin 4)).powerset,
      ((min (min (Finset.univ ∩ S₁).card (2 / 2))
        (min (Finset.univ \ S₁).card ((2 + 1) / 2)) : ℕ) : ℝ)) = 14 := by
    exact_mod_cast hlhs_nat
  have hrhs_real : (∑ S₁ ∈ (Finset.univ : Finset (Fin 4)).powerset,
      ((min (Finset.univ ∩ S₁).card (Finset.univ \ S₁).card : ℕ) : ℝ)) = 20 := by
    exact_mod_cast hrhs_nat
  have hcard : (2 ^ (Finset.univ : Finset (Fin 4)).card : ℝ) = 16 := by norm_num
  rw [hlhs_real, hrhs_real, hcard]
  norm_num

/-! ### 3. Equation (25) Counterexample (`main.tex:821–823`, Missing `+ ψMax`) -/

/-- Symmetric 2-BS, 1-VM `MECNetwork` (`req = 1`, `val = 1`, `2` users per BS) where every
feasible placement `v ∈ vmConfigFinset 2 1` satisfies `npOptRev = 1` (`ΦMax = 1`). -/
noncomputable def errataEq25Network : MECNetwork 2 where
  totalVMs := 1
  User _ := Fin 2
  users _ := Finset.univ
  req _ _ := 1
  val _ _ := 1
  val_nonneg _ _ _ := zero_le_one
  val_le_one _ _ _ := le_rfl

/-- On `errataEq25Network`, every placement `v ∈ vmConfigFinset 2 1` yields `npOptRev = 1`. -/
lemma errataEq25Network_npOptRev (v : VmConfig 2 errataEq25Network.totalVMs) :
    npOptRev errataEq25Network v.1 = 1 := by
  have hsum : v.1 0 + v.1 1 = 1 := by
    have h := mem_vmConfigFinset.mp v.2
    simpa [errataEq25Network, Fin.sum_univ_two] using h
  have hbs_one : ∀ k : Fin 2, bsOptRev (errataEq25Network.users k) (errataEq25Network.req k)
      (errataEq25Network.val k) 1 = 1 := by
    intro k
    have hge : (1 : ℝ) ≤ bsOptRev (errataEq25Network.users k) (errataEq25Network.req k)
        (errataEq25Network.val k) 1 := by
      have hdem : bsDemand (errataEq25Network.users k) (errataEq25Network.req k)
          (errataEq25Network.val k) 1 = 2 := by
        rw [bsDemand_def]
        simp [errataEq25Network]
      calc (1 : ℝ) = 1 * min (2 : ℝ) ((1 : ℕ) : ℝ) := by norm_num
        _ = 1 * min (bsDemand (errataEq25Network.users k) (errataEq25Network.req k)
              (errataEq25Network.val k) 1) ((1 : ℕ) : ℝ) := by rw [hdem]
        _ = bsRevenue (errataEq25Network.users k) (errataEq25Network.req k)
            (errataEq25Network.val k) 1 1 := (bsRevenue_def _ _ _ _ _).symm
        _ ≤ bsOptRev _ _ _ _ := bsRevenue_le_bsOptRev _ _ _ _ _
    have hle : bsOptRev (errataEq25Network.users k) (errataEq25Network.req k)
        (errataEq25Network.val k) 1 ≤ 1 := by
      rw [bsOptRev_def]
      refine Finset.sup'_le _ _ fun p hp ↦ ?_
      have hp_le : p ≤ 1 := by
        rw [candidatePrices_def] at hp
        rcases mem_insert.mp hp with rfl | himg
        · exact zero_le_one
        · obtain ⟨_, _, rfl⟩ := mem_image.mp himg; exact le_rfl
      have hdem_nn := bsDemand_nonneg (errataEq25Network.users k) (errataEq25Network.req k)
        (errataEq25Network.val k) p
      by_cases hp0 : 0 ≤ p
      · rw [bsRevenue_def]
        exact (mul_le_mul hp_le (min_le_right _ _) (le_min hdem_nn (Nat.cast_nonneg 1))
          zero_le_one).trans (by norm_num)
      · push Not at hp0
        exact (bsRevenue_nonpos _ _ _ _ hp0.le).trans zero_le_one
    exact le_antisymm hle hge
  have hbs_zero : ∀ k : Fin 2, bsOptRev (errataEq25Network.users k) (errataEq25Network.req k)
      (errataEq25Network.val k) 0 = 0 := by
    intro k
    rw [bsOptRev_def]
    refine le_antisymm
      (Finset.sup'_le _ _ fun p _ ↦ by
        rw [bsRevenue_def, Nat.cast_zero, min_eq_right (bsDemand_nonneg _ _ _ _), mul_zero])
      (le_trans (by simp [bsRevenue_def]) (Finset.le_sup' _ (zero_mem_candidatePrices _ _)))
  rw [npOptRev_def, Fin.sum_univ_two]
  rcases (by omega : (v.1 0 = 1 ∧ v.1 1 = 0) ∨ (v.1 0 = 0 ∧ v.1 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1, hbs_one 0, hbs_zero 1, add_zero]
  · rw [h0, h1, hbs_zero 0, hbs_one 1, zero_add]

/-- Counterexample to un-repaired Equation (25) (`main.tex:821–823`) on `errataEq25Network`:
with `a = 1`, `ψ = 1 / 2`, `β = 1 / 20`, and `ρ (-1) = 9/10`, `ρ 0 = 1/20`, `ρ 1 = 1/20`, the
claimed RHS `2 * ΦMax * (1 - exp (-2 * β * ψMax))` is at most `1 / 10`, yet both the prior and
stationary perturbed-revenue discrepancies (pointwise and expected) strictly exceed `1 / 10`. -/
theorem errata_eq25_counterexample :
    let Vcfg := VmConfig 2 errataEq25Network.totalVMs
    let Φ : Vcfg → ℝ := fun v ↦ npOptRev errataEq25Network v.1
    let a : Vcfg → ℕ := fun _ ↦ 1
    let ψ : Vcfg → ℝ := fun _ ↦ 1 / 2
    let ρ : Vcfg → ℤ → ℝ :=
      fun _ n ↦ if n = -1 then 9 / 10 else if n = 0 then 1 / 20 else if n = 1 then 1 / 20 else 0
    let β : ℝ := 1 / 20
    let ψMax : ℝ := 1 / 2
    let ΦMax : ℝ := vpOptRev errataEq25Network (by omega)
    let πStar : Vcfg → ℝ := fun v ↦ mapStationaryDist errataEq25Network β v.1
    let piBar := perturbedLumpedDist Φ a ψ ρ β
    let phiBarPrior : Vcfg → ℝ := fun v ↦
      ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ),
        ρ v n * (Φ v + ((n : ℝ) / (a v : ℝ)) * ψ v)
    let phiBarStat : Vcfg → ℝ := fun v ↦
      (∑ n : QuantizedErrorIndex (a v),
        perturbedDist Φ a ψ ρ β ⟨v, n⟩ * perturbedConfigVal Φ a ψ ⟨v, n⟩) / piBar v
    let v₀ : Vcfg := ⟨![1, 0], by
      rw [mem_vmConfigFinset]; simp [errataEq25Network, Fin.sum_univ_two]⟩
    ΦMax = 1 ∧
      (∀ v, |phiBarPrior v - Φ v| ≤ ψMax) ∧
      (∀ v, |phiBarStat v - Φ v| ≤ ψMax) ∧
      2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) ≤ 1 / 10 ∧
      2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) < |πStar v₀ * Φ v₀ - piBar v₀ * phiBarPrior v₀| ∧
      2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) < |πStar v₀ * Φ v₀ - piBar v₀ * phiBarStat v₀| ∧
      2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) <
        |∑ v : Vcfg, πStar v * Φ v - ∑ v : Vcfg, piBar v * phiBarPrior v| ∧
      2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) <
        |∑ v : Vcfg, πStar v * Φ v -
          ∑ x : PerturbedState Vcfg a,
            perturbedDist Φ a ψ ρ β x * perturbedConfigVal Φ a ψ x| := by
  dsimp only
  let Vcfg := VmConfig 2 errataEq25Network.totalVMs
  let Φ : Vcfg → ℝ := fun v ↦ npOptRev errataEq25Network v.1
  let a : Vcfg → ℕ := fun _ ↦ 1
  let ψ : Vcfg → ℝ := fun _ ↦ 1 / 2
  let ρ : Vcfg → ℤ → ℝ :=
    fun _ n ↦ if n = -1 then 9 / 10 else if n = 0 then 1 / 20 else if n = 1 then 1 / 20 else 0
  let β : ℝ := 1 / 20
  let ψMax : ℝ := 1 / 2
  let ΦMax : ℝ := vpOptRev errataEq25Network (by omega)
  let πStar : Vcfg → ℝ := fun v ↦ mapStationaryDist errataEq25Network β v.1
  let piBar := perturbedLumpedDist Φ a ψ ρ β
  let phiBarPrior : Vcfg → ℝ := fun v ↦
    ∑ n ∈ Finset.Icc (-(a v : ℤ)) (a v : ℤ), ρ v n * (Φ v + ((n : ℝ) / (a v : ℝ)) * ψ v)
  let phiBarStat : Vcfg → ℝ := fun v ↦
    (∑ n : QuantizedErrorIndex (a v),
      perturbedDist Φ a ψ ρ β ⟨v, n⟩ * perturbedConfigVal Φ a ψ ⟨v, n⟩) / piBar v
  let v₀ : Vcfg := ⟨![1, 0], by
    rw [mem_vmConfigFinset]; simp [errataEq25Network, Fin.sum_univ_two]⟩
  have hΦ_eq : ∀ v : Vcfg, Φ v = 1 := errataEq25Network_npOptRev
  have hcard_cfg : (vmConfigFinset 2 errataEq25Network.totalVMs).card = 2 := by
    rw [card_vmConfigFinset 2 errataEq25Network.totalVMs (by omega)]
    rfl
  have hFintype_card : Fintype.card Vcfg = 2 := by
    rw [Fintype.card_coe, hcard_cfg]
  have hΦMax : ΦMax = 1 := by
    dsimp only [ΦMax]
    rw [vpOptRev_def]
    exact le_antisymm
      (Finset.sup'_le _ _ fun v hv ↦ (hΦ_eq ⟨v, hv⟩).le)
      ((hΦ_eq v₀).symm.trans_le (Finset.le_sup' (npOptRev errataEq25Network) v₀.2))
  have hπStar_eq : ∀ v : Vcfg, πStar v = 1 / 2 := by
    intro v
    dsimp only [πStar]
    rw [mapStationaryDist_apply]
    have hnum : Real.exp (β * npOptRev errataEq25Network v.1) = Real.exp β := by
      change Real.exp (β * Φ v) = Real.exp β
      rw [hΦ_eq v, mul_one]
    have hden : ∑ w ∈ vmConfigFinset 2 errataEq25Network.totalVMs,
        Real.exp (β * npOptRev errataEq25Network w) = 2 * Real.exp β := by
      calc ∑ w ∈ vmConfigFinset 2 errataEq25Network.totalVMs,
            Real.exp (β * npOptRev errataEq25Network w)
          = ∑ w ∈ vmConfigFinset 2 errataEq25Network.totalVMs, Real.exp β := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            change Real.exp (β * Φ ⟨w, hw⟩) = Real.exp β
            rw [hΦ_eq ⟨w, hw⟩, mul_one]
        _ = (vmConfigFinset 2 errataEq25Network.totalVMs).card * Real.exp β := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * Real.exp β := by rw [hcard_cfg]; norm_num
    rw [hnum, hden, div_mul_eq_div_div, div_right_comm, div_self (Real.exp_pos _).ne']
  have hphiBarPrior_eq : ∀ v : Vcfg, phiBarPrior v = 23 / 40 := by
    intro v
    dsimp only [phiBarPrior]
    have ha1 : (a v : ℤ) = 1 := rfl
    rw [ha1]
    have hicc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hicc, sum_insert (by decide), sum_insert (by decide), sum_singleton, hΦ_eq v]
    norm_num [ρ, a, ψ]
  have hprior_err : ∀ v : Vcfg, |phiBarPrior v - Φ v| ≤ ψMax := by
    intro v
    rw [hphiBarPrior_eq v, hΦ_eq v]
    norm_num [ψMax]
  have hrhs_le : 2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) ≤ 1 / 10 := by
    have hexp := Real.add_one_le_exp (-1 / 20 : ℝ)
    have harg : -2 * β * ψMax = -1 / 20 := by norm_num [β, ψMax]
    rw [hΦMax, harg]
    linarith
  have hσ_const : ∃ σ₀ : ℝ, 0 < σ₀ ∧ (∀ v : Vcfg, perturbedWeightFactor a ψ ρ β v = σ₀) ∧
      σ₀ = (9 / 10 : ℝ) * Real.exp (-1 / 40) + (1 / 20 : ℝ) + (1 / 20 : ℝ) * Real.exp (1 / 40) := by
    let σ₀ : ℝ :=
      (9 / 10 : ℝ) * Real.exp (-1 / 40) + (1 / 20 : ℝ) + (1 / 20 : ℝ) * Real.exp (1 / 40)
    refine ⟨σ₀, by positivity, fun v ↦ ?_, rfl⟩
    rw [perturbedWeightFactor_def]
    have ha1 : (a v : ℤ) = 1 := rfl
    rw [ha1]
    have hicc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hicc, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    simp only [ρ, Int.reduceNeg, ↓reduceIte, Int.cast_neg, Int.cast_one, Int.cast_zero]
    norm_num [β, a, ψ, σ₀]
    ring
  obtain ⟨σ₀, hσ₀_pos, hσ_eq, hσ₀_def⟩ := hσ_const
  have hpiBar_eq : ∀ v : Vcfg, piBar v = 1 / 2 := by
    intro v
    dsimp only [piBar]
    rw [perturbedLumpedDist_eq, hσ_eq v, hΦ_eq v, mul_one]
    have hsum : ∑ w : Vcfg, perturbedWeightFactor a ψ ρ β w * Real.exp (β * Φ w) =
        2 * (σ₀ * Real.exp β) := by
      have hterm : ∀ w : Vcfg,
          perturbedWeightFactor a ψ ρ β w * Real.exp (β * Φ w) = σ₀ * Real.exp β := fun w ↦ by
        rw [hσ_eq w, hΦ_eq w, mul_one]
      rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_const, Finset.card_univ,
        hFintype_card, nsmul_eq_mul]
      norm_num
    rw [hsum, ← div_div, div_right_comm, div_self (mul_pos hσ₀_pos (Real.exp_pos β)).ne']
  have hpt_prior : 2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) <
      |πStar v₀ * Φ v₀ - piBar v₀ * phiBarPrior v₀| := by
    rw [hπStar_eq v₀, hΦ_eq v₀, hpiBar_eq v₀, hphiBarPrior_eq v₀]
    have hval : |(1 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * (23 / 40)| = 17 / 80 := by norm_num
    linarith
  have hexp_prior : 2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) <
      |∑ v : Vcfg, πStar v * Φ v - ∑ v : Vcfg, piBar v * phiBarPrior v| := by
    have hs1 : ∑ v : Vcfg, πStar v * Φ v = 1 := by
      have ht : ∀ v : Vcfg, πStar v * Φ v = 1 / 2 := fun v ↦ by rw [hπStar_eq v, hΦ_eq v, mul_one]
      rw [Finset.sum_congr rfl fun v _ ↦ ht v, Finset.sum_const, Finset.card_univ, hFintype_card,
        nsmul_eq_mul]
      norm_num
    have hs2 : ∑ v : Vcfg, piBar v * phiBarPrior v = 23 / 40 := by
      have ht : ∀ v : Vcfg, piBar v * phiBarPrior v = 23 / 80 := fun v ↦ by
        rw [hpiBar_eq v, hphiBarPrior_eq v]; norm_num
      rw [Finset.sum_congr rfl fun v _ ↦ ht v, Finset.sum_const, Finset.card_univ, hFintype_card,
        nsmul_eq_mul]
      norm_num
    rw [hs1, hs2]
    have hval : |(1 : ℝ) - 23 / 40| = 17 / 40 := by norm_num
    linarith
  let D₀ : ℝ := (1 / 20 : ℝ) * Real.exp (1 / 40) - (9 / 10 : ℝ) * Real.exp (-1 / 40)
  have hdenom :
      ∑ y : PerturbedState Vcfg a,
        Real.exp (β * perturbedConfigVal Φ a ψ y) * ρ y.1 y.2.1 =
      2 * (σ₀ * Real.exp β) := by
    rw [Fintype.sum_sigma]
    have hfib : ∀ v : Vcfg,
        ∑ n : QuantizedErrorIndex (a v),
          Real.exp (β * perturbedConfigVal Φ a ψ ⟨v, n⟩) * ρ v n.1 =
          σ₀ * Real.exp β := by
      intro v
      calc ∑ n : QuantizedErrorIndex (a v),
            Real.exp (β * perturbedConfigVal Φ a ψ ⟨v, n⟩) * ρ v n.1
          = perturbedWeightFactor a ψ ρ β v * Real.exp (β * Φ v) := by
            have hterm : ∀ n : QuantizedErrorIndex (a v),
                Real.exp (β * perturbedConfigVal Φ a ψ ⟨v, n⟩) * ρ v n.1 =
                  (ρ v n.1 * Real.exp (β * ((n.1 : ℝ) / (a v : ℝ)) * ψ v)) *
                    Real.exp (β * Φ v) := by
              intro n
              rw [perturbedConfigVal_def]
              have harg : β * (Φ v + ((n.1 : ℝ) / (a v : ℝ)) * ψ v) =
                  β * ((n.1 : ℝ) / (a v : ℝ)) * ψ v + β * Φ v := by ring
              rw [harg, Real.exp_add]; ring
            simp_rw [hterm, ← Finset.sum_mul]
            congr 1
        _ = σ₀ * Real.exp β := by rw [hσ_eq v, hΦ_eq v, mul_one]
    rw [Finset.sum_congr rfl fun v _ ↦ hfib v, Finset.sum_const, Finset.card_univ, hFintype_card,
      nsmul_eq_mul]
    norm_num
  have hfib_num : ∀ v : Vcfg,
      ∑ n : QuantizedErrorIndex (a v),
        (Real.exp (β * perturbedConfigVal Φ a ψ ⟨v, n⟩) * ρ v n.1) *
          perturbedConfigVal Φ a ψ ⟨v, n⟩ =
        Real.exp β * (σ₀ + (1 / 2 : ℝ) * D₀) := by
    intro v
    have ha1 : (a v : ℤ) = 1 := rfl
    have hsum_icc : ∑ n : QuantizedErrorIndex (a v),
        (Real.exp (β * perturbedConfigVal Φ a ψ ⟨v, n⟩) * ρ v n.1) *
          perturbedConfigVal Φ a ψ ⟨v, n⟩ =
        ∑ n ∈ Finset.Icc (-1 : ℤ) 1,
          (Real.exp (β * (1 + ((n : ℝ) / 1) * (1 / 2))) * ρ v n) *
            (1 + ((n : ℝ) / 1) * (1 / 2)) := by
      rw [← Finset.sum_coe_sort (Finset.Icc (-1 : ℤ) 1)]
      refine Fintype.sum_equiv
        { toFun := fun ⟨m, hm⟩ ↦ ⟨m, ha1 ▸ hm⟩
          invFun := fun ⟨m, hm⟩ ↦ ⟨m, ha1.symm ▸ hm⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl } _ _ fun ⟨m, hm⟩ ↦ by
        rw [perturbedConfigVal_def]
        simp [hΦ_eq v, a, ψ]
    have hicc : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
    rw [hsum_icc, hicc, sum_insert (by decide), sum_insert (by decide), sum_singleton]
    have hargm1 : β * (1 + (-1 : ℝ) / 1 * (1 / 2 : ℝ)) = β + (-1 / 40 : ℝ) := by
      norm_num [β]
    have harg0 : β * (1 + (0 : ℝ) / 1 * (1 / 2 : ℝ)) = β := by norm_num [β]
    have hargp1 : β * (1 + (1 : ℝ) / 1 * (1 / 2 : ℝ)) = β + (1 / 40 : ℝ) := by
      norm_num [β]
    simp only [ρ, Int.reduceNeg, ↓reduceIte, Int.cast_neg, Int.cast_one, Int.cast_zero]
    rw [hargm1, harg0, hargp1, Real.exp_add, Real.exp_add]
    dsimp only [D₀]
    rw [hσ₀_def]
    norm_num
    ring
  have hphiBarStat_eq : ∀ v : Vcfg, phiBarStat v = 1 + D₀ / (2 * σ₀) := by
    intro v
    dsimp only [phiBarStat]
    simp_rw [perturbedDist_def, div_mul_eq_mul_div, ← Finset.sum_div, hfib_num v, hdenom,
      hpiBar_eq v]
    have hne0 : 2 * (σ₀ * Real.exp β) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_pos hσ₀_pos (Real.exp_pos β)).ne'
    field_simp [hne0]
  have hexp_m : (39 / 40 : ℝ) ≤ Real.exp (-1 / 40) := by
    linarith [Real.add_one_le_exp (-1 / 40 : ℝ)]
  have hexp_m_le : Real.exp (-1 / 40) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hexp_p_le : Real.exp (1 / 40) ≤ 40 / 39 := by
    have hneg : Real.exp (1 / 40 : ℝ) = (Real.exp (-1 / 40 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; norm_num
    rw [hneg]
    calc (Real.exp (-1 / 40 : ℝ))⁻¹ ≤ (39 / 40 : ℝ)⁻¹ :=
          inv_anti₀ (by norm_num) hexp_m
      _ = 40 / 39 := by norm_num
  have hσ_le : σ₀ ≤ 11 / 10 := by
    rw [hσ₀_def]
    linarith
  have hnegD : (4 / 5 : ℝ) ≤ -D₀ := by
    dsimp only [D₀]
    linarith
  have hD_abs_le : |D₀| ≤ σ₀ := by
    have h1 : -σ₀ ≤ D₀ := by
      dsimp only [D₀]
      rw [hσ₀_def]
      linarith [Real.exp_pos (1 / 40 : ℝ), Real.exp_pos (-1 / 40 : ℝ)]
    have h2 : D₀ ≤ σ₀ := by
      dsimp only [D₀]
      rw [hσ₀_def]
      linarith [Real.exp_pos (1 / 40 : ℝ), Real.exp_pos (-1 / 40 : ℝ)]
    exact abs_le.mpr ⟨h1, h2⟩
  have hstat_err : ∀ v : Vcfg, |phiBarStat v - Φ v| ≤ ψMax := by
    intro v
    rw [hphiBarStat_eq v, hΦ_eq v, add_sub_cancel_left, abs_div,
      abs_of_pos (mul_pos (by norm_num) hσ₀_pos)]
    calc |D₀| / (2 * σ₀) ≤ σ₀ / (2 * σ₀) :=
          div_le_div_of_nonneg_right hD_abs_le (by positivity)
      _ = 1 / 2 := by field_simp [hσ₀_pos.ne']
  have hgap_gt : (4 / 11 : ℝ) ≤ -D₀ / (2 * σ₀) := by
    calc (4 / 11 : ℝ) = (4 / 5 : ℝ) / (2 * (11 / 10)) := by norm_num
      _ ≤ -D₀ / (2 * (11 / 10)) := div_le_div_of_nonneg_right hnegD (by norm_num)
      _ ≤ -D₀ / (2 * σ₀) := div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have hpt_stat : 2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) <
      |πStar v₀ * Φ v₀ - piBar v₀ * phiBarStat v₀| := by
    rw [hπStar_eq v₀, hΦ_eq v₀, hpiBar_eq v₀, hphiBarStat_eq v₀]
    have hsub : (1 / 2 : ℝ) * 1 - (1 / 2 : ℝ) * (1 + D₀ / (2 * σ₀)) =
        (1 / 2 : ℝ) * (-D₀ / (2 * σ₀)) := by ring
    rw [hsub]
    have hle_abs : (1 / 2 : ℝ) * (-D₀ / (2 * σ₀)) ≤ |(1 / 2 : ℝ) * (-D₀ / (2 * σ₀))| :=
      le_abs_self _
    linarith
  have hexp_stat : 2 * ΦMax * (1 - Real.exp (-2 * β * ψMax)) <
      |∑ v : Vcfg, πStar v * Φ v -
        ∑ x : PerturbedState Vcfg a,
          perturbedDist Φ a ψ ρ β x * perturbedConfigVal Φ a ψ x| := by
    have hs1 : ∑ v : Vcfg, πStar v * Φ v = 1 := by
      have ht : ∀ v : Vcfg, πStar v * Φ v = 1 / 2 := fun v ↦ by rw [hπStar_eq v, hΦ_eq v, mul_one]
      rw [Finset.sum_congr rfl fun v _ ↦ ht v, Finset.sum_const, Finset.card_univ, hFintype_card,
        nsmul_eq_mul]
      norm_num
    have hnum : ∑ x : PerturbedState Vcfg a,
        (Real.exp (β * perturbedConfigVal Φ a ψ x) * ρ x.1 x.2.1) *
          perturbedConfigVal Φ a ψ x =
        2 * (Real.exp β * (σ₀ + (1 / 2 : ℝ) * D₀)) := by
      rw [Fintype.sum_sigma, Finset.sum_congr rfl fun v _ ↦ hfib_num v, Finset.sum_const,
        Finset.card_univ, hFintype_card, nsmul_eq_mul]
      norm_num
    have hmean_eq :
        ∑ x : PerturbedState Vcfg a,
            perturbedDist Φ a ψ ρ β x * perturbedConfigVal Φ a ψ x =
          1 + D₀ / (2 * σ₀) := by
      simp_rw [perturbedDist_def, div_mul_eq_mul_div, ← Finset.sum_div, hnum, hdenom]
      have hne0 : 2 * (σ₀ * Real.exp β) ≠ 0 :=
        mul_ne_zero (by norm_num) (mul_pos hσ₀_pos (Real.exp_pos β)).ne'
      field_simp [hne0]
    rw [hs1, hmean_eq]
    have hsub : 1 - (1 + D₀ / (2 * σ₀)) = -D₀ / (2 * σ₀) := by ring
    rw [hsub]
    have hle_abs : -D₀ / (2 * σ₀) ≤ |-D₀ / (2 * σ₀)| := le_abs_self _
    linarith
  exact ⟨hΦMax, hprior_err, hstat_err, hrhs_le, hpt_prior, hpt_stat, hexp_prior, hexp_stat⟩

/-! ### 4. Theorem 1 Proof Eq. (11) Counterexample (`λ* < 0`) -/

/-- Symmetric 2-BS, 1-VM `MECNetwork` (`req = 1`, `val = 1 / 4`, `1` user per BS) where every
feasible placement `v ∈ vmConfigFinset 2 1` satisfies `npOptRev = 1 / 4`, yielding a strictly
negative KKT equality multiplier `vpApproxMultiplier errataThm1KktNetwork 1 < 0` at `β = 1`. -/
noncomputable def errataThm1KktNetwork : MECNetwork 2 where
  totalVMs := 1
  User _ := Fin 1
  users _ := Finset.univ
  req _ _ := 1
  val _ _ := 1 / 4
  val_nonneg := by norm_num
  val_le_one := by norm_num

/-- On `errataThm1KktNetwork`, every placement `v ∈ vmConfigFinset 2 1` yields
`npOptRev = 1 / 4`. -/
lemma errataThm1KktNetwork_npOptRev (v : VmConfig 2 errataThm1KktNetwork.totalVMs) :
    npOptRev errataThm1KktNetwork v.1 = 1 / 4 := by
  have hsum : v.1 0 + v.1 1 = 1 := by
    have h := mem_vmConfigFinset.mp v.2
    simpa [errataThm1KktNetwork, Fin.sum_univ_two] using h
  have hbs_one : ∀ k : Fin 2, bsOptRev (errataThm1KktNetwork.users k) (errataThm1KktNetwork.req k)
      (errataThm1KktNetwork.val k) 1 = 1 / 4 := by
    intro k
    have hge : (1 / 4 : ℝ) ≤ bsOptRev (errataThm1KktNetwork.users k) (errataThm1KktNetwork.req k)
        (errataThm1KktNetwork.val k) 1 := by
      have hdem : bsDemand (errataThm1KktNetwork.users k) (errataThm1KktNetwork.req k)
          (errataThm1KktNetwork.val k) (1 / 4) = 1 := by
        rw [bsDemand_def]
        simp [errataThm1KktNetwork]
      calc (1 / 4 : ℝ) = (1 / 4 : ℝ) * min (1 : ℝ) ((1 : ℕ) : ℝ) := by norm_num
        _ = (1 / 4 : ℝ) * min (bsDemand (errataThm1KktNetwork.users k)
              (errataThm1KktNetwork.req k) (errataThm1KktNetwork.val k) (1 / 4))
              ((1 : ℕ) : ℝ) := by rw [hdem]
        _ = bsRevenue (errataThm1KktNetwork.users k) (errataThm1KktNetwork.req k)
            (errataThm1KktNetwork.val k) 1 (1 / 4) := (bsRevenue_def _ _ _ _ _).symm
        _ ≤ bsOptRev _ _ _ _ := bsRevenue_le_bsOptRev _ _ _ _ _
    have hle : bsOptRev (errataThm1KktNetwork.users k) (errataThm1KktNetwork.req k)
        (errataThm1KktNetwork.val k) 1 ≤ 1 / 4 := by
      rw [bsOptRev_def]
      refine Finset.sup'_le _ _ fun p hp ↦ ?_
      have hp_le : p ≤ 1 / 4 := by
        rw [candidatePrices_def] at hp
        rcases mem_insert.mp hp with rfl | himg
        · norm_num
        · obtain ⟨w, _, rfl⟩ := mem_image.mp himg
          have hval : errataThm1KktNetwork.val k w = 1 / 4 := rfl
          rw [hval]
      have hdem_nn := bsDemand_nonneg (errataThm1KktNetwork.users k) (errataThm1KktNetwork.req k)
        (errataThm1KktNetwork.val k) p
      by_cases hp0 : 0 ≤ p
      · rw [bsRevenue_def]
        exact (mul_le_mul hp_le (min_le_right _ _) (le_min hdem_nn (Nat.cast_nonneg 1))
          (by norm_num)).trans (by norm_num)
      · push Not at hp0
        exact (bsRevenue_nonpos _ _ _ _ hp0.le).trans (by norm_num)
    exact le_antisymm hle hge
  have hbs_zero : ∀ k : Fin 2, bsOptRev (errataThm1KktNetwork.users k) (errataThm1KktNetwork.req k)
      (errataThm1KktNetwork.val k) 0 = 0 := by
    intro k
    rw [bsOptRev_def]
    refine le_antisymm
      (Finset.sup'_le _ _ fun p _ ↦ by
        rw [bsRevenue_def, Nat.cast_zero, min_eq_right (bsDemand_nonneg _ _ _ _), mul_zero])
      (le_trans (by simp [bsRevenue_def]) (Finset.le_sup' _ (zero_mem_candidatePrices _ _)))
  rw [npOptRev_def, Fin.sum_univ_two]
  rcases (by omega : (v.1 0 = 1 ∧ v.1 1 = 0) ∨ (v.1 0 = 0 ∧ v.1 1 = 1)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h0, h1, hbs_one 0, hbs_zero 1, add_zero]
  · rw [h0, h1, hbs_zero 0, hbs_one 1, zero_add]

/-- Counterexample to Equation (11) (`λ ≥ 0`) in the proof of Theorem 1 (`main.tex:479`):
on `errataThm1KktNetwork` at `β = 1`, `π* = mapStationaryDist errataThm1KktNetwork 1` and
`λ* = vpApproxMultiplier errataThm1KktNetwork 1` satisfy KKT stationarity (Eq. 9) and primal
normalization `∑ v, π* v = 1` (Eq. 10), while `λ* = Real.log (2 * Real.exp (-(3 / 4))) < 0`. -/
theorem errata_thm1_kkt_lambda_neg :
    (∀ v ∈ vmConfigFinset 2 errataThm1KktNetwork.totalVMs,
      npOptRev errataThm1KktNetwork v -
        (1 / 1 : ℝ) * (Real.log (mapStationaryDist errataThm1KktNetwork 1 v) + 1) -
        vpApproxMultiplier errataThm1KktNetwork 1 = 0) ∧
      (∑ v ∈ vmConfigFinset 2 errataThm1KktNetwork.totalVMs,
        mapStationaryDist errataThm1KktNetwork 1 v = 1) ∧
      vpApproxMultiplier errataThm1KktNetwork 1 < 0 := by
  refine ⟨fun v _ ↦ vpApprox_kkt_stationarity errataThm1KktNetwork (by omega) zero_lt_one,
    sum_mapStationaryDist errataThm1KktNetwork (by omega) 1, ?_⟩
  have hcard_cfg : (vmConfigFinset 2 errataThm1KktNetwork.totalVMs).card = 2 := by
    rw [card_vmConfigFinset 2 errataThm1KktNetwork.totalVMs (by omega)]
    rfl
  have hsum_exp :
      ∑ v ∈ vmConfigFinset 2 errataThm1KktNetwork.totalVMs,
          Real.exp ((1 : ℝ) * npOptRev errataThm1KktNetwork v - 1) =
        2 * Real.exp (-(3 / 4 : ℝ)) := by
    have hterm :
        ∀ v ∈ vmConfigFinset 2 errataThm1KktNetwork.totalVMs,
          Real.exp ((1 : ℝ) * npOptRev errataThm1KktNetwork v - 1) =
            Real.exp (-(3 / 4 : ℝ)) := by
      intro v hv
      rw [errataThm1KktNetwork_npOptRev ⟨v, hv⟩]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard_cfg]
    norm_num
  have hlam_eq :
      vpApproxMultiplier errataThm1KktNetwork 1 = Real.log (2 * Real.exp (-(3 / 4 : ℝ))) := by
    rw [vpApproxMultiplier_def, hsum_exp]
    norm_num
  have hpow_lt : (2 : ℝ) ^ 4 < (Real.exp (3 / 4 : ℝ)) ^ 4 := by
    have hsum4 : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) ≤ Real.exp 1 :=
      Real.sum_le_exp_of_nonneg zero_le_one 4
    have hsum4_val : ∑ i ∈ Finset.range 4, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) = 8 / 3 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hexp1 : (8 / 3 : ℝ) ≤ Real.exp 1 := hsum4_val ▸ hsum4
    have hexp3 : (8 / 3 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := by gcongr
    have hpow4 : (Real.exp (3 / 4 : ℝ)) ^ 4 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [hpow4]
    linarith [show (2 : ℝ) ^ 4 < (8 / 3 : ℝ) ^ 3 by norm_num]
  have h2_lt : (2 : ℝ) < Real.exp (3 / 4 : ℝ) :=
    lt_of_pow_lt_pow_left₀ 4 (Real.exp_pos _).le hpow_lt
  have harg_lt : 2 * Real.exp (-(3 / 4 : ℝ)) < 1 := by
    rw [Real.exp_neg]
    calc
      2 * (Real.exp (3 / 4 : ℝ))⁻¹
        < Real.exp (3 / 4 : ℝ) * (Real.exp (3 / 4 : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_right h2_lt (inv_pos.mpr (Real.exp_pos _))
      _ = 1 := mul_inv_cancel₀ (Real.exp_pos _).ne'
  rw [hlam_eq]
  exact Real.log_neg (by positivity) harg_lt

end ErrataCounterexamples

end Papers.arxiv_2101_06129
