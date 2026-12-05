module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Pavlos S. Bouzinis, Panagiotis D. Diamantoulakis,
and George K. Karagiannidis, "Wireless Federated Learning (WFL) for 6G Networks - Part II:
The Compute-then-Transmit NOMA Paradigm", arXiv:2104.12005 (v1),
https://arxiv.org/abs/2104.12005. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Convex.LogLaplace
public import Papers.arxiv_2104_12005.TimeSharing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compute-then-Transmit NOMA with Fixed Decoding Order and Protocol Dominance

Formalization of Section 3.2 (Eqs. (20)–(25)) and Section 4 of `arXiv:2104.12005v1` (*Wireless
Federated Learning (WFL) for 6G Networks -- Part II: The Compute-then-Transmit NOMA Paradigm*),
verified under standard Lean axioms:

1. **Canonical ascending decoding order (``–``,
   Eqs. (20)–(22))**: identity between `sortedFdoSinr` / `sortedFdoRate` and `fdoSinr` / `fdoRate`
   at `Equiv.refl (Fin N)`, equivalence between `SortedFdoFeasible` and `FdoProblemFeasible` at
   `Equiv.refl (Fin N)`, existence of a channel-gain-sorting permutation, and a concrete
   heterogeneous 2-user witness showing that reverse decoding order can achieve strictly smaller
   total delay than ascending order even when `g_0 > g_1`.
2. **Rate-to-`SINR` discrepancy in Eq. (23) and exponential substitution equivalence
   (``, Eqs. (23)–(25))**: formalization of `literalEq23RateBound` and
   `repairedEq23RateBound`, exact equivalence with `Z \le sortedFdoRate`, explicit refutation of
   the literal inequality on `sampleTwoUserNetwork`, strict positivity of transmit energies under
   `SortedFdoFeasible`, and exact equivalence between `SortedFdoFeasible` and `LogFdoFeasible`.
3. **Joint convexity of `` (Eq. (25))**: global convexity of
   `x \mapsto \ln(2^{(Z / B) \exp(-x)} - 1)` via second-derivative positivity, joint convexity of
   `logFdoConstraint` on `Set.univ` via `EuclideanSpace \mathbb{R} (Fin (N + 1))` and
   `TauCeti.convexOn_logLaplace`, and convexity of the `LogFdoFeasible` feasible set and delay
   objective `(\tau, \tilde{t}, \tilde{E}) \mapsto \tau + \exp(\tilde{t})`.
4. **Dominance of `CT-NOMA` with `TS` over `CT-NOMA` with `FDO` and `TDMA` (Section 4)**:
   inclusion of every `FDO`-feasible point (for all `\pi`) and every `TDMA`-feasible point inside
   `PrimaryFeasible`, yielding `FeasibleAt net \tau` and `totalDelay net \tau \le \tau + t`, plus
   a simultaneous non-vacuity witness on `sampleTwoUserNetwork`.

## Main declarations

* `Papers.arxiv_2104_12005.sortedFdoSinr_eq_fdoSinr_refl`,
  `Papers.arxiv_2104_12005.sortedFdoRate_eq_fdoRate_refl`,
  `Papers.arxiv_2104_12005.sortedFdoFeasible_iff_fdoProblemFeasible_refl`,
  `Papers.arxiv_2104_12005.card_decodingOrders_eq_factorial`,
  `Papers.arxiv_2104_12005.exists_perm_antitone_channelGain`,
  `Papers.arxiv_2104_12005.exists_fdo_perm_strictly_better_than_ascending`.
* `Papers.arxiv_2104_12005.literalEq23RateBound`,
  `Papers.arxiv_2104_12005.repairedEq23RateBound`,
  `Papers.arxiv_2104_12005.repairedEq23RateBound_iff_le_sortedFdoRate`,
  `Papers.arxiv_2104_12005.not_literalEq23_of_sortedFdoFeasible_sampleTwoUserNetwork`,
  `Papers.arxiv_2104_12005.energy_pos_of_sortedFdoFeasible`,
  `Papers.arxiv_2104_12005.logFdoFeasible_iff_sortedFdoFeasible_exp`,
  `Papers.arxiv_2104_12005.exists_sortedFdoFeasible_iff_exists_logFdoFeasible`,
  `Papers.arxiv_2104_12005.isMin_sortedFdo_iff_isMin_logFdo`.
* `Papers.arxiv_2104_12005.convexOn_logExpSubOne`,
  `Papers.arxiv_2104_12005.convexOn_logFdoConstraint`,
  `Papers.arxiv_2104_12005.convex_logFdoFeasibleSet`,
  `Papers.arxiv_2104_12005.convexOn_logFdoObjective`.
* `Papers.arxiv_2104_12005.primaryFeasible_of_fdoProblemFeasible`,
  `Papers.arxiv_2104_12005.primaryFeasible_of_sortedFdoFeasible`,
  `Papers.arxiv_2104_12005.totalDelay_le_of_fdoProblemFeasible`,
  `Papers.arxiv_2104_12005.primaryFeasible_of_tdmaFeasible`,
  `Papers.arxiv_2104_12005.totalDelay_le_of_tdmaFeasible`,
  `Papers.arxiv_2104_12005.sampleTwoUserNetwork_joint_nonvacuity`.

## Source correspondence

* `FL_NOMA.tex` (`arXiv:2104.12005v1`):
  - Section 3.2, Eqs. (20)–(22) ``, ``,
    `` (lines 244–272): `sortedFdoSinr_eq_fdoSinr_refl`,
    `sortedFdoRate_eq_fdoRate_refl`, `sortedFdoFeasible_iff_fdoProblemFeasible_refl`,
    `card_decodingOrders_eq_factorial`, `exists_perm_antitone_channelGain`,
    `exists_fdo_perm_strictly_better_than_ascending`.
  - Section 3.2, Eqs. (23)–(25) `` (lines 274–298):
    `literalEq23RateBound`, `repairedEq23RateBound`,
    `repairedEq23RateBound_iff_le_sortedFdoRate`,
    `not_literalEq23_of_sortedFdoFeasible_sampleTwoUserNetwork`,
    `energy_pos_of_sortedFdoFeasible`, `logFdoFeasible_iff_sortedFdoFeasible_exp`,
    `exists_sortedFdoFeasible_iff_exists_logFdoFeasible`, `isMin_sortedFdo_iff_isMin_logFdo`,
    `convexOn_logExpSubOne`, `convexOn_logFdoConstraint`, `convex_logFdoFeasibleSet`,
    `convexOn_logFdoObjective`.
  - Section 4 (lines 309–340): `primaryFeasible_of_fdoProblemFeasible`,
    `primaryFeasible_of_sortedFdoFeasible`, `totalDelay_le_of_fdoProblemFeasible`,
    `primaryFeasible_of_tdmaFeasible`, `totalDelay_le_of_tdmaFeasible`,
    `sampleTwoUserNetwork_joint_nonvacuity`.

## Formalization Notes

* In Section 3.2, unnumbered Eq. (23) (`FL_NOMA.tex`, line 275) writes
  `2^{Z / (t B)} \le E_n g_n / (\sum_{i = n + 1}^N E_i g_i + t B N_0)`, omitting `- 1` on the
  left-hand side when inverting `Z \le t B \log_2(1 + \mathrm{SINR}_n)` (whereas lines 280 and 292
  restore `2^{(Z / B) \exp(-\tilde{t})} - 1`). We formalize both `literalEq23RateBound` and
  `repairedEq23RateBound`, prove equivalence in `repairedEq23RateBound_iff_le_sortedFdoRate`,
  and exhibit a `SortedFdoFeasible` point on `sampleTwoUserNetwork` refuting
  `literalEq23RateBound` in `not_literalEq23_of_sortedFdoFeasible_sampleTwoUserNetwork`.
-/

public section

open Filter Finset Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2104_12005

/-! ### 1. Canonical Ascending Decoding Order -/

/-- When `t ≠ 0`, `sortedFdoSinr` coincides with `fdoSinr` under `Equiv.refl (Fin N)`. -/
theorem sortedFdoSinr_eq_fdoSinr_refl {N : ℕ} (B N₀ : ℝ) {t : ℝ} (ht : t ≠ 0)
    (g E : Fin N → ℝ) (n : Fin N) :
    sortedFdoSinr B N₀ t g E n = fdoSinr B N₀ t g E (Equiv.refl (Fin N)) n := by
  rw [sortedFdoSinr_def, fdoSinr_eq_energy_form B N₀ ht g E (Equiv.refl (Fin N)) n]; rfl

/-- When `t ≠ 0`, `sortedFdoRate` coincides with `fdoRate` under `Equiv.refl (Fin N)`. -/
theorem sortedFdoRate_eq_fdoRate_refl {N : ℕ} (B N₀ : ℝ) {t : ℝ} (ht : t ≠ 0)
    (g E : Fin N → ℝ) (n : Fin N) :
    sortedFdoRate B N₀ t g E n = fdoRate B N₀ t g E (Equiv.refl (Fin N)) n := by
  rw [sortedFdoRate_def, fdoRate_def, sortedFdoSinr_eq_fdoSinr_refl B N₀ ht g E n]

/-- Equivalence between `SortedFdoFeasible` and `FdoProblemFeasible` at the canonical ascending
decoding order `Equiv.refl (Fin N)`. -/
theorem sortedFdoFeasible_iff_fdoProblemFeasible_refl {N : ℕ} (net : WflNetwork N)
    (τ t : ℝ) (E : Fin N → ℝ) :
    SortedFdoFeasible net τ t E ↔ FdoProblemFeasible net τ t E (Equiv.refl (Fin N)) := by
  rw [sortedFdoFeasible_iff, fdoProblemFeasible_iff, fdoAchievable_iff]
  constructor <;> rintro ⟨hC1, hC2, hτ, ht, hE⟩ <;> refine ⟨hC1, fun n ↦ ?_, hτ, ht, hE⟩
  · rw [← sortedFdoRate_eq_fdoRate_refl net.bandwidth net.noisePsd ht.ne' net.channelGain E n]
    exact hC2 n
  · rw [sortedFdoRate_eq_fdoRate_refl net.bandwidth net.noisePsd ht.ne' net.channelGain E n]
    exact hC2 n

/-- The set of all possible fixed decoding orders among `N` users has cardinality `N!`. -/
theorem card_decodingOrders_eq_factorial (N : ℕ) :
    Fintype.card (Equiv.Perm (Fin N)) = Nat.factorial N := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Every `WflNetwork N` admits a user permutation sorting channel gains nonincreasingly. -/
theorem exists_perm_antitone_channelGain {N : ℕ} (net : WflNetwork N) :
    ∃ σ : Equiv.Perm (Fin N), Antitone (net.channelGain ∘ σ) :=
  ⟨Tuple.sortDesc net.channelGain, Tuple.antitone_sortDesc net.channelGain⟩

/-- Nonnegativity of `sortedFdoSinr` under nonnegative parameters. -/
theorem sortedFdoSinr_nonneg {N : ℕ} {B N₀ t : ℝ} (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (ht : 0 ≤ t)
    {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i) (n : Fin N) :
    0 ≤ sortedFdoSinr B N₀ t g E n := by
  rw [sortedFdoSinr_def]
  exact div_nonneg (mul_nonneg (hE n) (hg n))
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hE i) (hg i))
      (mul_nonneg (mul_nonneg ht hB) hN₀))

/-- Nonnegativity of `sortedFdoRate` under nonnegative parameters. -/
theorem sortedFdoRate_nonneg {N : ℕ} {B N₀ t : ℝ} (hB : 0 ≤ B) (hN₀ : 0 ≤ N₀) (ht : 0 ≤ t)
    {g E : Fin N → ℝ} (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i) (n : Fin N) :
    0 ≤ sortedFdoRate B N₀ t g E n := by
  rw [sortedFdoRate_def]
  have hsinr := sortedFdoSinr_nonneg hB hN₀ ht hg hE n
  exact mul_nonneg (mul_nonneg ht hB) (Real.logb_nonneg one_lt_two (by linarith))

/-! ### 2. Rate-to-SINR Reformulation and Exponential Change of Variables -/

/-- Unshifted exponential rate-to-`SINR` inequality `2^{Z / (t B)} ≤ sortedFdoSinr B N₀ t g E n`
omitting the `- 1` term. -/
def literalEq23RateBound {N : ℕ} (B N₀ t Z : ℝ) (g E : Fin N → ℝ) (n : Fin N) : Prop :=
  (2 : ℝ) ^ (Z / (t * B)) ≤ sortedFdoSinr B N₀ t g E n

/-- Characterization of `literalEq23RateBound`. -/
@[simp, grind =]
theorem literalEq23RateBound_iff {N : ℕ} (B N₀ t Z : ℝ) (g E : Fin N → ℝ) (n : Fin N) :
    literalEq23RateBound B N₀ t Z g E n ↔
      (2 : ℝ) ^ (Z / (t * B)) ≤ sortedFdoSinr B N₀ t g E n :=
  Iff.rfl

/-- Repaired exponential rate-to-`SINR` inequality
`2^{Z / (t B)} - 1 ≤ sortedFdoSinr B N₀ t g E n`. -/
def repairedEq23RateBound {N : ℕ} (B N₀ t Z : ℝ) (g E : Fin N → ℝ) (n : Fin N) : Prop :=
  (2 : ℝ) ^ (Z / (t * B)) - 1 ≤ sortedFdoSinr B N₀ t g E n

/-- Characterization of `repairedEq23RateBound`. -/
@[simp, grind =]
theorem repairedEq23RateBound_iff {N : ℕ} (B N₀ t Z : ℝ) (g E : Fin N → ℝ) (n : Fin N) :
    repairedEq23RateBound B N₀ t Z g E n ↔
      (2 : ℝ) ^ (Z / (t * B)) - 1 ≤ sortedFdoSinr B N₀ t g E n :=
  Iff.rfl

/-- Exact equivalence between `repairedEq23RateBound` and `Z ≤ sortedFdoRate B N₀ t g E n` for
`0 < t`, `0 < B`, `0 < N₀`, and nonnegative channel gains and energies. -/
theorem repairedEq23RateBound_iff_le_sortedFdoRate {N : ℕ} {B N₀ t : ℝ} (Z : ℝ)
    (ht : 0 < t) (hB : 0 < B) (hN₀ : 0 < N₀) {g E : Fin N → ℝ}
    (hg : ∀ i, 0 ≤ g i) (hE : ∀ i, 0 ≤ E i) (n : Fin N) :
    repairedEq23RateBound B N₀ t Z g E n ↔ Z ≤ sortedFdoRate B N₀ t g E n := by
  rw [repairedEq23RateBound_iff, sortedFdoRate_def]
  have htb : 0 < t * B := mul_pos ht hB
  have h1sinr : 0 < 1 + sortedFdoSinr B N₀ t g E n := by
    linarith [sortedFdoSinr_nonneg hB.le hN₀.le ht.le hg hE n]
  have hrpow_pos : 0 < (2 : ℝ) ^ (Z / (t * B)) := Real.rpow_pos_of_pos two_pos _
  constructor
  · intro h
    have hlog := (Real.logb_le_logb one_lt_two hrpow_pos h1sinr).mpr (by linarith)
    rw [Real.logb_rpow two_pos one_lt_two.ne'] at hlog
    exact ((div_le_iff₀ htb).mp hlog).trans_eq (mul_comm _ _)
  · intro h
    have hdiv : Z / (t * B) ≤ Real.logb 2 (1 + sortedFdoSinr B N₀ t g E n) :=
      (div_le_iff₀ htb).mpr (h.trans_eq (mul_comm _ _))
    have hrpow := Real.rpow_le_rpow_of_exponent_le one_lt_two.le hdiv
    rw [Real.rpow_logb two_pos one_lt_two.ne' h1sinr] at hrpow
    linarith

private lemma one_le_logb_two {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [← Real.logb_self_eq_one one_lt_two]
  exact (Real.logb_le_logb one_lt_two two_pos (by linarith)).mpr hx

private noncomputable def heteroFdoNetwork : WflNetwork 2 where
  dataSamples := fun _ ↦ 1
  cyclesPerSample := fun _ ↦ 1
  maxCpuFreq := fun _ ↦ 2
  maxEnergy := ![9 / 32, 3]
  channelGain := ![4, 3]
  bandwidth := 1
  noisePsd := 1
  switchedCap := 1 / 128
  modelSize := 1

private lemma isWellPosed_heteroFdoNetwork : IsWellPosed heteroFdoNetwork where
  n_pos := by decide
  dataSamples_pos := Fin.forall_fin_two.mpr ⟨by norm_num [heteroFdoNetwork],
    by norm_num [heteroFdoNetwork]⟩
  cyclesPerSample_pos := Fin.forall_fin_two.mpr ⟨by norm_num [heteroFdoNetwork],
    by norm_num [heteroFdoNetwork]⟩
  maxCpuFreq_pos := Fin.forall_fin_two.mpr ⟨by norm_num [heteroFdoNetwork],
    by norm_num [heteroFdoNetwork]⟩
  maxEnergy_pos := Fin.forall_fin_two.mpr ⟨by norm_num [heteroFdoNetwork],
    by norm_num [heteroFdoNetwork]⟩
  channelGain_pos := Fin.forall_fin_two.mpr ⟨by norm_num [heteroFdoNetwork],
    by norm_num [heteroFdoNetwork]⟩
  bandwidth_pos := by norm_num [heteroFdoNetwork]
  noisePsd_pos := by norm_num [heteroFdoNetwork]
  switchedCap_pos := by norm_num [heteroFdoNetwork]
  modelSize_pos := by norm_num [heteroFdoNetwork]

private lemma three_fifths_lt_log_two : (3 / 5 : ℝ) < Real.log 2 := by
  have h1 : (4 / 5 : ℝ) < Real.exp (-1 / 5) := by
    linarith [Real.add_one_lt_exp (show (-1 / 5 : ℝ) ≠ 0 by norm_num)]
  have h2 : Real.exp (1 / 5) < 5 / 4 := by
    rw [show (-1 / 5 : ℝ) = -(1 / 5 : ℝ) by ring, Real.exp_neg] at h1
    have hmul := mul_lt_mul_of_pos_right h1 (Real.exp_pos (1 / 5))
    rw [inv_mul_cancel₀ (Real.exp_ne_zero (1 / 5))] at hmul
    linarith
  have h3 : Real.exp (3 / 5) < 2 := by
    have hpow : Real.exp (3 / 5) = Real.exp (1 / 5) ^ 3 := by
      rw [← Real.exp_nat_mul]; congr 1; norm_num
    rw [hpow]
    linarith [pow_lt_pow_left₀ h2 (Real.exp_pos (1 / 5)).le (by decide : 3 ≠ 0),
      show ((5 / 4 : ℝ) ^ 3) < 2 by norm_num]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos (3 / 5)) h3

/-- Heterogeneity observation for fixed decoding order: there exists a well-posed 2-user network
with strictly descending channel gains (`g_1 < g_0`) where reverse decoding order `Equiv.swap 0 1`
achieves a total delay strictly smaller than every feasible point of ascending order. -/
theorem exists_fdo_perm_strictly_better_than_ascending :
    ∃ (net : WflNetwork 2) (_ : IsWellPosed net) (τ₀ t₀ : ℝ) (E₀ : Fin 2 → ℝ),
      net.channelGain 1 < net.channelGain 0 ∧
      Antitone net.channelGain ∧
      FdoProblemFeasible net τ₀ t₀ E₀ (Equiv.swap 0 1) ∧
      ∀ τ t : ℝ, ∀ E : Fin 2 → ℝ, SortedFdoFeasible net τ t E → τ₀ + t₀ < τ + t := by
  let net := heteroFdoNetwork
  have hwp : IsWellPosed net := isWellPosed_heteroFdoNetwork
  refine ⟨net, hwp, 1 / 2, 1, ![1 / 4, 2], by norm_num [net, heteroFdoNetwork], ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ le_rfl, fun _ ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ absurd h (by decide), fun _ ↦ le_rfl⟩⟩
    norm_num [net, heteroFdoNetwork]
  · rw [fdoProblemFeasible_iff, fdoAchievable_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, ?_,
      one_pos, Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩
    · norm_num [net, heteroFdoNetwork, localCompEnergyOfTime_def]
    · norm_num [net, heteroFdoNetwork, localCompEnergyOfTime_def]
    · rw [fdoRate_def, fdoSinr_eq_energy_form _ _ one_ne_zero]
      have hfilt : Finset.univ.filter (fun i : Fin 2 ↦
          (Equiv.swap (0 : Fin 2) 1) 0 < (Equiv.swap (0 : Fin 2) 1) i) = ∅ := by decide
      rw [hfilt, Finset.sum_empty]; norm_num [net, heteroFdoNetwork]
    · rw [fdoRate_def, fdoSinr_eq_energy_form _ _ one_ne_zero]
      have hfilt : Finset.univ.filter (fun i : Fin 2 ↦
          (Equiv.swap (0 : Fin 2) 1) 1 < (Equiv.swap (0 : Fin 2) 1) i) = {0} := by decide
      rw [hfilt, Finset.sum_singleton]
      have hval : 1 + ((![1 / 4, 2] : Fin 2 → ℝ) 1 * net.channelGain 1) /
          ((![1 / 4, 2] : Fin 2 → ℝ) 0 * net.channelGain 0 +
            1 * net.bandwidth * net.noisePsd) = 4 := by norm_num [net, heteroFdoNetwork]
      rw [hval]
      simpa [net, heteroFdoNetwork] using one_le_logb_two (show (2 : ℝ) ≤ 4 by norm_num)
    · rw [minCompTimeFreq_def]
      simp only [Nat.ofNat_pos, ↓reduceDIte]
      exact Finset.sup'_le _ _ (Fin.forall_fin_two.mpr ⟨by norm_num [net, heteroFdoNetwork],
        by norm_num [net, heteroFdoNetwork]⟩)
  · intro τ t E hfeas
    by_contra hle; push Not at hle
    rw [sortedFdoFeasible_iff] at hfeas; rcases hfeas with ⟨hC1, hC2, hτ, ht, hE⟩
    have hfreq : (1 / 2 : ℝ) ≤ minCompTimeFreq net := by
      rw [minCompTimeFreq_def]; simp only [Nat.ofNat_pos, ↓reduceDIte]
      simpa [net, heteroFdoNetwork] using Finset.le_sup'
        (fun n : Fin 2 ↦ net.cyclesPerSample n * net.dataSamples n / net.maxCpuFreq n)
        (Finset.mem_univ (0 : Fin 2))
    have hτ_ge : (1 / 2 : ℝ) ≤ τ := hfreq.trans hτ
    have ht_le : t ≤ 1 := by linarith
    have hτ_pos : 0 < τ := by linarith
    have hcomp_pos : 0 < localCompEnergyOfTime net.switchedCap (net.cyclesPerSample 0)
        (net.dataSamples 0) τ := by
      rw [localCompEnergyOfTime_def]
      have hζ := hwp.switchedCap_pos; have hc := hwp.cyclesPerSample_pos 0
      have hD := hwp.dataSamples_pos 0; positivity
    have hE0_lt : E 0 * 4 < 9 / 8 := by
      have hmax0 : net.maxEnergy 0 = 9 / 32 := rfl; linarith [hC1 0]
    have hg_nn : ∀ i : Fin 2, 0 ≤ net.channelGain i := fun i ↦ (hwp.channelGain_pos i).le
    have hu0 := (repairedEq23RateBound_iff_le_sortedFdoRate net.modelSize ht
      hwp.bandwidth_pos hwp.noisePsd_pos hg_nn hE 0).mpr (hC2 0)
    have hu1 := (repairedEq23RateBound_iff_le_sortedFdoRate net.modelSize ht
      hwp.bandwidth_pos hwp.noisePsd_pos hg_nn hE 1).mpr (hC2 1)
    rw [repairedEq23RateBound_iff, sortedFdoSinr_def] at hu0 hu1
    have hfilt0 : Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) < i) = {1} := by decide
    have hfilt1 : Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) < i) = ∅ := by decide
    rw [hfilt0, Finset.sum_singleton] at hu0; rw [hfilt1, Finset.sum_empty, zero_add] at hu1
    change (2 : ℝ) ^ ((1 : ℝ) / (t * 1)) - 1 ≤ (E 0 * 4) / (E 1 * 3 + t * 1 * 1) at hu0
    change (2 : ℝ) ^ ((1 : ℝ) / (t * 1)) - 1 ≤ (E 1 * 3) / (t * 1 * 1) at hu1
    simp only [mul_one] at hu0 hu1
    set u : ℝ := (2 : ℝ) ^ (1 / t) - 1
    have hu_add_ge : 2 ≤ u + 1 := by
      dsimp only [u]; rw [sub_add_cancel]
      simpa using Real.rpow_le_rpow_of_exponent_le one_lt_two.le ((one_le_div ht).mpr ht_le)
    have hu_pos : 0 < u := by linarith
    have htu_gt : 3 / 5 < t * u := by
      have hx_ne : (1 / t) * Real.log 2 ≠ 0 :=
        mul_ne_zero (one_div_ne_zero ht.ne') (Real.log_pos one_lt_two).ne'
      have hexp := Real.add_one_lt_exp hx_ne
      have hrpow_eq : (2 : ℝ) ^ (1 / t) = Real.exp ((1 / t) * Real.log 2) := by
        rw [Real.rpow_def_of_pos two_pos, mul_comm]
      have hu_gt : (1 / t) * Real.log 2 < u := by dsimp only [u]; linarith
      have hmul := mul_lt_mul_of_pos_left hu_gt ht
      have hcancel : t * ((1 / t) * Real.log 2) = Real.log 2 := by field_simp [ht.ne']
      rw [hcancel] at hmul; linarith [three_fifths_lt_log_two]
    have hE1_ge : u * t ≤ E 1 * 3 := (le_div_iff₀ ht).mp hu1
    have hden0_pos : 0 < E 1 * 3 + t := by linarith [hE 1]
    have hE0_ge : u * (E 1 * 3 + t) ≤ E 0 * 4 := (le_div_iff₀ hden0_pos).mp hu0
    nlinarith

private lemma sampleTwoUserNetwork_spec :
    sampleTwoUserNetwork.dataSamples = (fun _ ↦ 1) ∧
      sampleTwoUserNetwork.cyclesPerSample = (fun _ ↦ 1) ∧
      sampleTwoUserNetwork.maxCpuFreq = (fun _ ↦ 2) ∧
      sampleTwoUserNetwork.maxEnergy = ![2, 5] ∧
      sampleTwoUserNetwork.channelGain = ![4, 1] ∧
      sampleTwoUserNetwork.bandwidth = 1 ∧
      sampleTwoUserNetwork.noisePsd = 1 ∧
      sampleTwoUserNetwork.switchedCap = 1 ∧
      sampleTwoUserNetwork.modelSize = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma minCompTimeFreq_sampleTwoUserNetwork_le {τ : ℝ} (hτ : 1 / 2 ≤ τ) :
    minCompTimeFreq sampleTwoUserNetwork ≤ τ := by
  rcases sampleTwoUserNetwork_spec with ⟨hD, hc, hf, _, _, _, _, _, _⟩
  rw [minCompTimeFreq_def]; simp only [Nat.ofNat_pos, ↓reduceDIte]
  refine Finset.sup'_le _ _ (Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩) <;>
    · rw [hc, hD, hf]; norm_num; linarith

/-- Explicit counterexample on `sampleTwoUserNetwork`: `(2, 1, ![7/4, 4])` satisfies
`SortedFdoFeasible` while refuting `literalEq23RateBound` at user `0`. -/
theorem not_literalEq23_of_sortedFdoFeasible_sampleTwoUserNetwork :
    SortedFdoFeasible sampleTwoUserNetwork 2 1 ![7 / 4, 4] ∧
      ¬ literalEq23RateBound sampleTwoUserNetwork.bandwidth sampleTwoUserNetwork.noisePsd 1
          sampleTwoUserNetwork.modelSize sampleTwoUserNetwork.channelGain ![7 / 4, 4] 0 := by
  rcases sampleTwoUserNetwork_spec with ⟨hD, hc, _, hEmax, hg, hB, hN₀, hζ, hZ⟩
  have hfilt0 : Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) < i) = {1} := by decide
  have hfilt1 : Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) < i) = ∅ := by decide
  constructor
  · rw [sortedFdoFeasible_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      minCompTimeFreq_sampleTwoUserNetwork_le (by norm_num), zero_lt_one,
      Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩⟩
    · rw [localCompEnergyOfTime_def, hζ, hc, hD, hEmax]; norm_num
    · rw [localCompEnergyOfTime_def, hζ, hc, hD, hEmax]; norm_num
    · rw [sortedFdoRate_def, sortedFdoSinr_def, hfilt0, Finset.sum_singleton, hZ, hB, hN₀, hg]
      have hval : 1 + (![7 / 4, 4] 0 * (![4, 1] : Fin 2 → ℝ) 0) /
          (![7 / 4, 4] 1 * (![4, 1] : Fin 2 → ℝ) 1 + 1 * 1 * 1) = (12 / 5 : ℝ) := by norm_num
      rw [hval, one_mul, one_mul]; exact one_le_logb_two (by norm_num)
    · rw [sortedFdoRate_def, sortedFdoSinr_def, hfilt1, Finset.sum_empty, hZ, hB, hN₀, hg]
      have hval : 1 + (![7 / 4, 4] 1 * (![4, 1] : Fin 2 → ℝ) 1) /
          (0 + 1 * 1 * 1) = (5 : ℝ) := by norm_num
      rw [hval, one_mul, one_mul]; exact one_le_logb_two (by norm_num)
  · rw [literalEq23RateBound_iff, sortedFdoSinr_def, hfilt0, Finset.sum_singleton, hB, hN₀, hZ,
      hg]
    norm_num

/-- Under `IsWellPosed net`, every `SortedFdoFeasible` energy allocation is strictly positive in
every coordinate because `0 < net.modelSize`. -/
theorem energy_pos_of_sortedFdoFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E : Fin N → ℝ} (h : SortedFdoFeasible net τ t E) (n : Fin N) :
    0 < E n := by
  rw [sortedFdoFeasible_iff] at h
  rcases h with ⟨_, hC2, _, _, hE⟩
  rcases eq_or_lt_of_le (hE n) with h0 | hpos
  · exfalso
    have hn := hC2 n
    rw [sortedFdoRate_def, sortedFdoSinr_def, ← h0, zero_mul, zero_div, add_zero,
      Real.logb_one, mul_zero] at hn
    exact not_le_of_gt (IsWellPosed.modelSize_pos (net := net)) hn
  · exact hpos

private lemma logFdoConstraint_nonpos_iff {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    (tTilde : ℝ) (ETilde : Fin N → ℝ) (n : Fin N) :
    logFdoConstraint net tTilde ETilde n ≤ 0 ↔
      net.modelSize ≤
        sortedFdoRate net.bandwidth net.noisePsd (Real.exp tTilde) net.channelGain
          (fun i ↦ Real.exp (ETilde i)) n := by
  have hB : 0 < net.bandwidth := IsWellPosed.bandwidth_pos (net := net)
  have hN₀ : 0 < net.noisePsd := IsWellPosed.noisePsd_pos (net := net)
  have hZ : 0 < net.modelSize := IsWellPosed.modelSize_pos (net := net)
  have hg_pos : ∀ i : Fin N, 0 < net.channelGain i := IsWellPosed.channelGain_pos (net := net)
  have ht : 0 < Real.exp tTilde := Real.exp_pos tTilde
  have hE : ∀ i : Fin N, 0 ≤ Real.exp (ETilde i) := fun i ↦ (Real.exp_pos (ETilde i)).le
  rw [← repairedEq23RateBound_iff_le_sortedFdoRate net.modelSize ht hB hN₀
    (fun i ↦ (hg_pos i).le) hE n, repairedEq23RateBound_iff, logFdoConstraint_def,
    sortedFdoSinr_def]
  set α : ℝ := net.modelSize / net.bandwidth * Real.exp (-tTilde)
  have hα_pos : 0 < α := mul_pos (div_pos hZ hB) (Real.exp_pos (-tTilde))
  have hα_eq : net.modelSize / (Real.exp tTilde * net.bandwidth) = α := by
    dsimp only [α]; rw [Real.exp_neg]; ring
  rw [hα_eq]
  have hpow_sub_pos : 0 < (2 : ℝ) ^ α - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hα_pos)
  set S := Finset.univ.filter (fun i : Fin N ↦ n < i)
  set I : ℝ := (∑ i ∈ S, Real.exp (ETilde i - ETilde n) * net.channelGain i) +
    Real.exp (tTilde - ETilde n) * net.bandwidth * net.noisePsd
  have hI_pos : 0 < I := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hg_pos i).le)
    (mul_pos (mul_pos (Real.exp_pos _) hB) hN₀)
  set D : ℝ := (∑ i ∈ S, Real.exp (ETilde i) * net.channelGain i) +
    Real.exp tTilde * net.bandwidth * net.noisePsd
  have hD_pos : 0 < D := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Real.exp_pos _).le (hg_pos i).le)
    (mul_pos (mul_pos ht hB) hN₀)
  have hI_eq : I = D / Real.exp (ETilde n) := by
    dsimp only [I, D]; rw [add_div, Finset.sum_div]; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.exp_sub]; ring
    · rw [Real.exp_sub]; ring
  have hlog_iff : Real.log ((2 : ℝ) ^ α - 1) + Real.log I - Real.log (net.channelGain n) ≤ 0 ↔
      ((2 : ℝ) ^ α - 1) * I ≤ net.channelGain n := by
    rw [sub_nonpos, ← Real.log_mul hpow_sub_pos.ne' hI_pos.ne',
      Real.log_le_log_iff (mul_pos hpow_sub_pos hI_pos) (hg_pos n)]
  rw [hlog_iff, hI_eq, ← mul_div_assoc, div_le_iff₀ (Real.exp_pos (ETilde n))]
  change ((2 : ℝ) ^ α - 1) * D ≤ net.channelGain n * Real.exp (ETilde n) ↔
    (2 : ℝ) ^ α - 1 ≤ (Real.exp (ETilde n) * net.channelGain n) / D
  rw [le_div_iff₀ hD_pos, mul_comm (net.channelGain n) (Real.exp (ETilde n))]

/-- Exact equivalence between `LogFdoFeasible` and `SortedFdoFeasible` under the exponential
substitution `t = \exp(\tilde{t})` and `E_n = \exp(\tilde{E}_n)`. -/
theorem logFdoFeasible_iff_sortedFdoFeasible_exp {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    (τ tTilde : ℝ) (ETilde : Fin N → ℝ) :
    LogFdoFeasible net τ tTilde ETilde ↔
      SortedFdoFeasible net τ (Real.exp tTilde) (fun n ↦ Real.exp (ETilde n)) := by
  rw [logFdoFeasible_iff, sortedFdoFeasible_iff]
  constructor
  · rintro ⟨hC1, hC2, hτ⟩
    exact ⟨hC1, fun n ↦ (logFdoConstraint_nonpos_iff net tTilde ETilde n).mp (hC2 n), hτ,
      Real.exp_pos tTilde, fun n ↦ (Real.exp_pos (ETilde n)).le⟩
  · rintro ⟨hC1, hC2, hτ, _, _⟩
    exact ⟨hC1, fun n ↦ (logFdoConstraint_nonpos_iff net tTilde ETilde n).mpr (hC2 n), hτ⟩

/-- Existence equivalence between the canonical-order `FDO` formulation and its convexified
logarithmic reformulation: `(\tau, t)` admits a `SortedFdoFeasible` energy vector `E` if and only
if `0 < t` and `(\tau, \ln t)` admits a `LogFdoFeasible` log-energy vector `\tilde{E}`. -/
theorem exists_sortedFdoFeasible_iff_exists_logFdoFeasible {N : ℕ} (net : WflNetwork N)
    [IsWellPosed net] (τ t : ℝ) :
    (∃ E : Fin N → ℝ, SortedFdoFeasible net τ t E) ↔
      0 < t ∧ ∃ ETilde : Fin N → ℝ, LogFdoFeasible net τ (Real.log t) ETilde := by
  constructor
  · rintro ⟨E, h⟩
    have ht : 0 < t := ((sortedFdoFeasible_iff net τ t E).mp h).2.2.2.1
    have hE_pos : ∀ n : Fin N, 0 < E n := energy_pos_of_sortedFdoFeasible h
    refine ⟨ht, fun n ↦ Real.log (E n), ?_⟩
    rw [logFdoFeasible_iff_sortedFdoFeasible_exp, Real.exp_log ht]
    rwa [show (fun n : Fin N ↦ Real.exp (Real.log (E n))) = E from
      funext fun n ↦ Real.exp_log (hE_pos n)]
  · rintro ⟨ht, ETilde, hlog⟩
    refine ⟨fun n ↦ Real.exp (ETilde n), ?_⟩
    rwa [logFdoFeasible_iff_sortedFdoFeasible_exp, Real.exp_log ht] at hlog

/-- Global-minimizer equivalence between canonical-order `FDO` (`SortedFdoFeasible`, objective
`\tau + t`) and its convexified exponential-substitution reformulation (`LogFdoFeasible`, objective
`\tau + \exp(\tilde{t})`). -/
theorem isMin_sortedFdo_iff_isMin_logFdo {N : ℕ} (net : WflNetwork N) [IsWellPosed net]
    (τStar tTildeStar : ℝ) (ETildeStar : Fin N → ℝ) :
    (SortedFdoFeasible net τStar (Real.exp tTildeStar) (fun n ↦ Real.exp (ETildeStar n)) ∧
      ∀ τ t : ℝ, ∀ E : Fin N → ℝ, SortedFdoFeasible net τ t E →
        τStar + Real.exp tTildeStar ≤ τ + t) ↔
      (LogFdoFeasible net τStar tTildeStar ETildeStar ∧
        ∀ τ tTilde : ℝ, ∀ ETilde : Fin N → ℝ, LogFdoFeasible net τ tTilde ETilde →
          τStar + Real.exp tTildeStar ≤ τ + Real.exp tTilde) := by
  rw [← logFdoFeasible_iff_sortedFdoFeasible_exp]
  refine and_congr_right fun _ ↦ ⟨fun hmin τ tTilde ETilde hlog ↦
    hmin τ (Real.exp tTilde) (fun n ↦ Real.exp (ETilde n))
      ((logFdoFeasible_iff_sortedFdoFeasible_exp net τ tTilde ETilde).mp hlog),
    fun hmin τ t E hsfdo ↦ ?_⟩
  have ht : 0 < t := ((sortedFdoFeasible_iff net τ t E).mp hsfdo).2.2.2.1
  have hE_pos : ∀ n : Fin N, 0 < E n := energy_pos_of_sortedFdoFeasible hsfdo
  have hlog : LogFdoFeasible net τ (Real.log t) (fun n ↦ Real.log (E n)) := by
    rw [logFdoFeasible_iff_sortedFdoFeasible_exp, Real.exp_log ht,
      show (fun n : Fin N ↦ Real.exp (Real.log (E n))) = E from
        funext fun n ↦ Real.exp_log (hE_pos n)]
    exact hsfdo
  simpa only [Real.exp_log ht] using hmin τ (Real.log t) (fun n ↦ Real.log (E n)) hlog

/-! ### 3. Joint Convexity of the Exponential-Substitution FDO Problem -/

private lemma strictMonoOn_mulExpDivExpSubOne :
    StrictMonoOn (fun u : ℝ ↦ (u * Real.exp u) / (Real.exp u - 1)) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · refine ContinuousOn.div (continuousOn_id.mul Real.continuous_exp.continuousOn)
      (Real.continuous_exp.continuousOn.sub continuousOn_const) fun u hu ↦
        sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (Set.mem_Ioi.mp hu)).ne'
  · rw [interior_Ioi]
    intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    have hden_pos : 0 < Real.exp u - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hu0)
    have hd_div : HasDerivAt (fun y : ℝ ↦ (y * Real.exp y) / (Real.exp y - 1))
        (((1 * Real.exp u + u * Real.exp u) * (Real.exp u - 1) -
          u * Real.exp u * Real.exp u) / (Real.exp u - 1) ^ 2) u :=
      ((hasDerivAt_id u).mul (Real.hasDerivAt_exp u)).div
        ((Real.hasDerivAt_exp u).sub_const 1) hden_pos.ne'
    rw [hd_div.deriv, show (1 * Real.exp u + u * Real.exp u) * (Real.exp u - 1) -
      u * Real.exp u * Real.exp u = Real.exp u * (Real.exp u - 1 - u) by ring]
    have hexp_gt : 0 < Real.exp u - 1 - u := by linarith [Real.add_one_lt_exp hu0.ne']
    exact div_pos (mul_pos (Real.exp_pos u) hexp_gt) (sq_pos_of_pos hden_pos)

/-- Global convexity of `x ↦ \ln(2^{(Z / B) \exp(-x)} - 1)` on `Set.univ` for `0 < Z` and
`0 < B`. -/
theorem convexOn_logExpSubOne {Z B : ℝ} (hZ : 0 < Z) (hB : 0 < B) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.log ((2 : ℝ) ^ ((Z / B) * Real.exp (-x)) - 1)) := by
  set c : ℝ := (Z / B) * Real.log 2
  have hc : 0 < c := mul_pos (div_pos hZ hB) (Real.log_pos one_lt_two)
  let u : ℝ → ℝ := fun x ↦ c * Real.exp (-x)
  have hu_pos : ∀ x : ℝ, 0 < u x := fun x ↦ mul_pos hc (Real.exp_pos (-x))
  have hfun : (fun x : ℝ ↦ Real.log ((2 : ℝ) ^ ((Z / B) * Real.exp (-x)) - 1)) =
      fun x : ℝ ↦ Real.log (Real.exp (u x) - 1) := by
    ext x; congr 2; rw [Real.rpow_def_of_pos two_pos]; dsimp only [u, c]; ring_nf
  rw [hfun]
  refine (StrictMonoOn.strictConvexOn_of_deriv convex_univ ?_ ?_).convexOn
  · refine ContinuousOn.log ?_ fun x _ ↦
      sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (hu_pos x)).ne'
    exact (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg))).continuousOn.sub
      continuousOn_const
  · rw [interior_univ]
    have hderiv : ∀ x : ℝ, deriv (fun y : ℝ ↦ Real.log (Real.exp (u y) - 1)) x =
        -((u x * Real.exp (u x)) / (Real.exp (u x) - 1)) := by
      intro x
      have hdu : HasDerivAt u (-u x) x := by
        convert ((hasDerivAt_neg x).exp).const_mul c using 1; dsimp only [u]; ring
      have hd_sub : HasDerivAt (fun y : ℝ ↦ Real.exp (u y) - 1) (Real.exp (u x) * (-u x)) x :=
        ((Real.hasDerivAt_exp (u x)).comp x hdu).sub_const 1
      have hden_pos : 0 < Real.exp (u x) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (hu_pos x))
      rw [(hd_sub.log hden_pos.ne').deriv]; ring
    intro x _ y _ hxy
    rw [hderiv x, hderiv y, neg_lt_neg_iff]
    exact strictMonoOn_mulExpDivExpSubOne (hu_pos y) (hu_pos x)
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hxy)) hc)

/-- Joint convexity of `(tTilde, ETilde) ↦ logFdoConstraint net tTilde ETilde n` on `Set.univ`
under `IsWellPosed net`, proved via `TauCeti.convexOn_logLaplace`. -/
theorem convexOn_logFdoConstraint {N : ℕ} (net : WflNetwork N) [IsWellPosed net] (n : Fin N) :
    ConvexOn ℝ Set.univ (fun q : ℝ × (Fin N → ℝ) ↦ logFdoConstraint net q.1 q.2 n) := by
  classical
  let V := EuclideanSpace ℝ (Fin (N + 1))
  let eV : V ≃L[ℝ] (Fin (N + 1) → ℝ) := EuclideanSpace.equiv (Fin (N + 1)) ℝ
  let basis (k : Fin (N + 1)) : Fin (N + 1) → ℝ := Pi.single k 1
  let embed : (ℝ × (Fin N → ℝ)) →ₗ[ℝ] V :=
    { toFun := fun q ↦ eV.symm (Fin.cases q.1 q.2)
      map_add' := fun q₁ q₂ ↦ eV.injective <| by
        rw [map_add, eV.apply_symm_apply, eV.apply_symm_apply, eV.apply_symm_apply]
        ext k; cases k using Fin.cases <;> rfl
      map_smul' := fun c q ↦ eV.injective <| by
        rw [map_smul, eV.apply_symm_apply, eV.apply_symm_apply]
        ext k; cases k using Fin.cases <;> rfl }
  let vNoise : V := eV.symm (basis 0 - basis n.succ)
  let vInterf : Fin N → V := fun i ↦ eV.symm (basis i.succ - basis n.succ)
  let F : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ n < i)
  let S : Finset V := insert vNoise (F.image vInterf)
  let w : V → ℝ := fun v ↦
    (eV v 0) * (net.bandwidth * net.noisePsd) + ∑ j ∈ F, (eV v j.succ) * net.channelGain j
  have hvNoise_not_mem : vNoise ∉ F.image vInterf := by
    rw [Finset.mem_image]
    rintro ⟨i, _, hEq⟩
    have h0 := congrArg (fun v : V ↦ eV v 0) hEq
    simp only [vInterf, vNoise, basis, eV.apply_symm_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm,
      Pi.single_eq_of_ne (Fin.succ_ne_zero n).symm, sub_zero] at h0
    exact zero_ne_one h0
  have hvInterf_inj : Set.InjOn vInterf (F : Set (Fin N)) := by
    intro i₁ hi₁ i₂ _ hEq
    have hi₁_ne : i₁ ≠ n := (Finset.mem_filter.mp hi₁).2.ne'
    have hcoord := congrArg (fun v : V ↦ eV v i₁.succ) hEq
    simp only [vInterf, basis, eV.apply_symm_apply, Pi.sub_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne ((Fin.succ_injective _).ne_iff.mpr hi₁_ne)] at hcoord
    by_contra hne
    rw [Pi.single_eq_of_ne (fun h ↦ hne (Fin.succ_injective _ h))] at hcoord
    norm_num at hcoord
  have hw_noise : w vNoise = net.bandwidth * net.noisePsd := by
    dsimp only [w, vNoise]; rw [eV.apply_symm_apply]
    have h0 : (basis 0 - basis n.succ) 0 = 1 := by simp [basis]
    have hsum0 : ∑ j ∈ F, (basis 0 - basis n.succ) j.succ * net.channelGain j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj_ne : j.succ ≠ n.succ :=
          fun h ↦ (Finset.mem_filter.mp hj).2.ne' (Fin.succ_injective _ h)
        simp [basis, Pi.single_eq_of_ne hj_ne]
    rw [h0, hsum0]; ring
  have hw_interf : ∀ i ∈ F, w (vInterf i) = net.channelGain i := by
    intro i hi
    dsimp only [w, vInterf]; rw [eV.apply_symm_apply]
    have hi_ne : i.succ ≠ n.succ :=
      fun h ↦ (Finset.mem_filter.mp hi).2.ne' (Fin.succ_injective _ h)
    have h0 : (basis i.succ - basis n.succ) 0 = 0 := by simp [basis]
    have hsum : ∑ j ∈ F, (basis i.succ - basis n.succ) j.succ * net.channelGain j =
        net.channelGain i := by
      rw [Finset.sum_eq_single i]
      · simp [basis, Pi.single_eq_of_ne hi_ne]
      · intro j hj hji
        have hj_ne : j.succ ≠ n.succ :=
          fun h ↦ (Finset.mem_filter.mp hj).2.ne' (Fin.succ_injective _ h)
        have hji_succ : j.succ ≠ i.succ := fun h ↦ hji (Fin.succ_injective _ h)
        simp [basis, Pi.single_eq_of_ne hji_succ, Pi.single_eq_of_ne hj_ne]
      · exact fun hi_abs ↦ absurd hi hi_abs
    rw [h0, zero_mul, zero_add, hsum]
  have hw_pos : ∀ v ∈ S, 0 < w v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hvF
    · rw [hw_noise]
      exact mul_pos (IsWellPosed.bandwidth_pos (net := net))
        (IsWellPosed.noisePsd_pos (net := net))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvF
      rw [hw_interf i hi]; exact IsWellPosed.channelGain_pos (net := net) i
  set W : ℝ := ∑ v ∈ S, w v
  have hW_pos : 0 < W := Finset.sum_pos hw_pos ⟨vNoise, Finset.mem_insert_self _ _⟩
  let c : V → ℝ := fun v ↦ w v / W
  have hc_pos : ∀ v ∈ S, 0 < c v := fun v hv ↦ div_pos (hw_pos v hv) hW_pos
  have hc_sum : ∑ v ∈ S, c v = 1 := by dsimp only [c]; rw [← Finset.sum_div, div_self hW_pos.ne']
  have hinner_single : ∀ (q : ℝ × (Fin N → ℝ)) (k : Fin (N + 1)),
      ⟪embed q, eV.symm (basis k)⟫ = Fin.cases q.1 q.2 k := by
    intro q k
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have hemb : (embed q).ofLp = Fin.cases q.1 q.2 := eV.apply_symm_apply _
    have hsing : (eV.symm (basis k)).ofLp = basis k := eV.apply_symm_apply _
    change ∑ x : Fin (N + 1), (eV.symm (basis k)).ofLp x * (embed q).ofLp x = _
    rw [hemb, hsing, Finset.sum_eq_single k]
    · simp [basis]
    · intro x _ hxk; simp [basis, Pi.single_eq_of_ne hxk]
    · exact fun hk ↦ absurd (Finset.mem_univ k) hk
  have hinner_noise : ∀ q : ℝ × (Fin N → ℝ), ⟪embed q, vNoise⟫ = q.1 - q.2 n := fun q ↦ by
    have hsub : vNoise = eV.symm (basis 0) - eV.symm (basis n.succ) := map_sub eV.symm _ _
    rw [hsub, inner_sub_right, hinner_single q 0, hinner_single q n.succ]; rfl
  have hinner_interf : ∀ (q : ℝ × (Fin N → ℝ)) (i : Fin N),
      ⟪embed q, vInterf i⟫ = q.2 i - q.2 n := fun q i ↦ by
    have hsub : vInterf i = eV.symm (basis i.succ) - eV.symm (basis n.succ) := map_sub eV.symm _ _
    rw [hsub, inner_sub_right, hinner_single q i.succ, hinner_single q n.succ]; rfl
  have hlse_eq : ∀ q : ℝ × (Fin N → ℝ), logFdoConstraint net q.1 q.2 n =
      Real.log ((2 : ℝ) ^ (net.modelSize / net.bandwidth * Real.exp (-q.1)) - 1) +
        TauCeti.logLaplace S c (embed q) + (Real.log W - Real.log (net.channelGain n)) := by
    intro q
    have hsum_w : (∑ i ∈ F, Real.exp (q.2 i - q.2 n) * net.channelGain i) +
        Real.exp (q.1 - q.2 n) * net.bandwidth * net.noisePsd =
        W * TauCeti.expPoly S c (embed q) := by
      rw [TauCeti.expPoly_apply, Finset.mul_sum]
      have hlhs : ∑ v ∈ S, W * (c v * Real.exp ⟪embed q, v⟫) =
          ∑ v ∈ S, w v * Real.exp ⟪embed q, v⟫ :=
        Finset.sum_congr rfl fun v _ ↦ by dsimp only [c]; field_simp [hW_pos.ne']
      rw [hlhs]; dsimp only [S]
      rw [Finset.sum_insert hvNoise_not_mem, Finset.sum_image hvInterf_inj, hw_noise,
        hinner_noise]
      have hcongr : ∑ i ∈ F, w (vInterf i) * Real.exp ⟪embed q, vInterf i⟫ =
          ∑ i ∈ F, Real.exp (q.2 i - q.2 n) * net.channelGain i :=
        Finset.sum_congr rfl fun i hi ↦ by rw [hw_interf i hi, hinner_interf q i, mul_comm]
      rw [hcongr]; ring
    rw [logFdoConstraint_def]
    change Real.log ((2 : ℝ) ^ (net.modelSize / net.bandwidth * Real.exp (-q.1)) - 1) +
        Real.log ((∑ i ∈ F, Real.exp (q.2 i - q.2 n) * net.channelGain i) +
          Real.exp (q.1 - q.2 n) * net.bandwidth * net.noisePsd) -
        Real.log (net.channelGain n) = _
    rw [hsum_w, Real.log_mul hW_pos.ne' (TauCeti.expPoly_pos hc_pos hc_sum (embed q)).ne',
      TauCeti.logLaplace_apply]
    ring
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb hab ↦ ?_⟩
  have hc1 := (convexOn_logExpSubOne (IsWellPosed.modelSize_pos (net := net))
    (IsWellPosed.bandwidth_pos (net := net))).2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
  have hc2 := (TauCeti.convexOn_logLaplace hc_pos hc_sum).2
    (Set.mem_univ (embed q₁)) (Set.mem_univ (embed q₂)) ha hb hab
  rw [← map_smul, ← map_smul, ← map_add] at hc2
  dsimp only
  rw [hlse_eq (a • q₁ + b • q₂), hlse_eq q₁, hlse_eq q₂]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hc1 hc2 ⊢
  have hconst : Real.log W - Real.log (net.channelGain n) =
      (a + b) * (Real.log W - Real.log (net.channelGain n)) := by rw [hab, one_mul]
  linarith

/-- Convexity of the feasible set `{p | LogFdoFeasible net p.1 p.2.1 p.2.2}` in
`(\tau, \tilde{t}, \tilde{E})`. -/
theorem convex_logFdoFeasibleSet {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    Convex ℝ {p : ℝ × ℝ × (Fin N → ℝ) | LogFdoFeasible net p.1 p.2.1 p.2.2} := by
  rintro ⟨τ₁, tTilde₁, ETilde₁⟩ hp₁ ⟨τ₂, tTilde₂, ETilde₂⟩ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, logFdoFeasible_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨hC1₁, hC2₁, hτ₁⟩; rcases hp₂ with ⟨hC1₂, hC2₂, hτ₂⟩
  have hτ_min : minCompTimeFreq net ≤ a * τ₁ + b * τ₂ := by
    linear_combination mul_le_mul_of_nonneg_left hτ₁ ha +
      mul_le_mul_of_nonneg_left hτ₂ hb + minCompTimeFreq net * hab.symm
  have hτ₁_pos : 0 < τ₁ := lt_of_lt_of_le (minCompTimeFreq_pos net) hτ₁
  have hτ₂_pos : 0 < τ₂ := lt_of_lt_of_le (minCompTimeFreq_pos net) hτ₂
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, hτ_min⟩
  · have hconv_comp := (strictConvexOn_localCompEnergyOfTime
      (IsWellPosed.switchedCap_pos (net := net)) (IsWellPosed.cyclesPerSample_pos (net := net) n)
      (IsWellPosed.dataSamples_pos (net := net) n)).convexOn.2 hτ₁_pos hτ₂_pos ha hb hab
    have hconv_exp := convexOn_exp.2 (Set.mem_univ (ETilde₁ n)) (Set.mem_univ (ETilde₂ n)) ha hb
      hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hconv_comp hconv_exp ⊢
    have hmax : a * net.maxEnergy n + b * net.maxEnergy n = net.maxEnergy n := by
      rw [← add_mul, hab, one_mul]
    linarith [mul_le_mul_of_nonneg_left (hC1₁ n) ha, mul_le_mul_of_nonneg_left (hC1₂ n) hb]
  · have hconv_c2 := (convexOn_logFdoConstraint net n).2
      (Set.mem_univ (tTilde₁, ETilde₁)) (Set.mem_univ (tTilde₂, ETilde₂)) ha hb hab
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hconv_c2 ⊢
    linarith [mul_nonpos_of_nonneg_of_nonpos ha (hC2₁ n),
      mul_nonpos_of_nonneg_of_nonpos hb (hC2₂ n)]

/-- Convexity of `(\tau, \tilde{t}, \tilde{E}) ↦ \tau + \exp(\tilde{t})` on the `LogFdoFeasible`
set. -/
theorem convexOn_logFdoObjective {N : ℕ} (net : WflNetwork N) [IsWellPosed net] :
    ConvexOn ℝ {p : ℝ × ℝ × (Fin N → ℝ) | LogFdoFeasible net p.1 p.2.1 p.2.2}
      (fun p ↦ p.1 + Real.exp p.2.1) := by
  refine ⟨convex_logFdoFeasibleSet net, fun p₁ _ p₂ _ a b ha hb hab ↦ ?_⟩
  have hexp := convexOn_exp.2 (Set.mem_univ p₁.2.1) (Set.mem_univ p₂.2.1) ha hb hab
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hexp ⊢
  linarith

/-! ### 4. Protocol Dominance of CT-NOMA with Time-Sharing and Joint Non-Vacuity -/

/-- **Dominance of `CT-NOMA` with `TS` over `CT-NOMA` with `FDO`**: every feasible point
`(\tau, t, E)` under any fixed decoding order `\pi` is feasible for `CT-NOMA` with `TS`. -/
theorem primaryFeasible_of_fdoProblemFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E : Fin N → ℝ} {π : Equiv.Perm (Fin N)}
    (h : FdoProblemFeasible net τ t E π) : PrimaryFeasible net τ t E := by
  rw [fdoProblemFeasible_iff] at h; rcases h with ⟨hC1, hFdo, hτ, ht, hE⟩
  exact (primaryFeasible_iff net τ t E).mpr ⟨hC1, inMacCapacityRegion_of_fdoAchievable
    (IsWellPosed.bandwidth_pos (net := net)) (IsWellPosed.noisePsd_pos (net := net)) ht
    (fun i ↦ (IsWellPosed.channelGain_pos (net := net) i).le) hE hFdo, hτ, ht, hE⟩

/-- Every `SortedFdoFeasible` tuple is `PrimaryFeasible`. -/
theorem primaryFeasible_of_sortedFdoFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E : Fin N → ℝ} (h : SortedFdoFeasible net τ t E) : PrimaryFeasible net τ t E :=
  primaryFeasible_of_fdoProblemFeasible
    ((sortedFdoFeasible_iff_fdoProblemFeasible_refl net τ t E).mp h)

/-- Delay dominance of `CT-NOMA` with `TS` over `CT-NOMA` with `FDO` for every order `\pi`:
`FdoProblemFeasible net \tau t E \pi` implies `FeasibleAt net \tau` and
`totalDelay net \tau \le \tau + t`. -/
theorem totalDelay_le_of_fdoProblemFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E : Fin N → ℝ} {π : Equiv.Perm (Fin N)}
    (h : FdoProblemFeasible net τ t E π) : FeasibleAt net τ ∧ totalDelay net τ ≤ τ + t := by
  have hp := primaryFeasible_of_fdoProblemFeasible h
  have hfeas := feasibleAt_of_primaryFeasible hp
  refine ⟨hfeas, ?_⟩
  rw [totalDelay_def]; linarith [optTransmissionTime_le_of_primaryFeasible hfeas hp]

/-- Delay dominance of `CT-NOMA` with `TS` over canonical-order `CT-NOMA` with `FDO`. -/
theorem totalDelay_le_of_sortedFdoFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E : Fin N → ℝ} (h : SortedFdoFeasible net τ t E) :
    FeasibleAt net τ ∧ totalDelay net τ ≤ τ + t :=
  totalDelay_le_of_fdoProblemFeasible
    ((sortedFdoFeasible_iff_fdoProblemFeasible_refl net τ t E).mp h)

private lemma convexOn_negLogbRate_Ici {B N₀ : ℝ} (hB : 0 < B) (hN₀ : 0 < N₀) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ -B * Real.logb 2 (1 + x / (B * N₀))) := by
  rw [show (fun x : ℝ ↦ -B * Real.logb 2 (1 + x / (B * N₀))) =
    fun x : ℝ ↦ (-B / Real.log 2) * Real.log (1 + x / (B * N₀)) by ext x; rw [Real.logb]; ring]
  refine (StrictMonoOn.strictConvexOn_of_deriv (convex_Ici 0) ?_ ?_).convexOn
  · refine (ContinuousOn.log
      (continuousOn_const.add (continuousOn_id.div_const (B * N₀))) fun x hx ↦ ?_).const_smul
      (-B / Real.log 2)
    change 1 + x / (B * N₀) ≠ 0
    linarith [div_nonneg (Set.mem_Ici.mp hx) (mul_pos hB hN₀).le]
  · rw [interior_Ici]
    have hderiv : ∀ x : ℝ, 0 < x →
        deriv (fun t : ℝ ↦ (-B / Real.log 2) * Real.log (1 + t / (B * N₀))) x =
          -(1 / (N₀ * Real.log 2)) * (1 + x / (B * N₀))⁻¹ := fun x hx ↦ by
      have hpos : 0 < 1 + x / (B * N₀) := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t / (B * N₀)) (1 / (B * N₀)) x := by
        simpa using ((hasDerivAt_id x).div_const (B * N₀)).const_add 1
      rw [((hd1.log hpos.ne').const_mul (-B / Real.log 2)).deriv]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
    intro x hx y hy hxy
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [hderiv x hx0, hderiv y (Set.mem_Ioi.mp hy)]
    have hinv : (1 + y / (B * N₀))⁻¹ < (1 + x / (B * N₀))⁻¹ :=
      inv_strictAnti₀ (by positivity) (by gcongr)
    have hc : 0 < 1 / (N₀ * Real.log 2) := div_pos one_pos (mul_pos hN₀ (Real.log_pos one_lt_two))
    nlinarith

/-- **Dominance of `CT-NOMA` with `TS` over `TDMA`**: every `TDMA`-feasible tuple
`(\tau, t, E, \theta)` yields a `PrimaryFeasible` tuple `(\tau, t, E)` for `CT-NOMA` with `TS`. -/
theorem primaryFeasible_of_tdmaFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E θ : Fin N → ℝ} (h : TdmaFeasible net τ t E θ) :
    PrimaryFeasible net τ t E := by
  rw [tdmaFeasible_iff] at h; rcases h with ⟨hC1, hTdma, hτ, ht, hE, hθ_pos, hθ_sum⟩
  rw [primaryFeasible_iff, inMacCapacityRegion_iff]
  refine ⟨hC1, fun S hS ↦ ?_, hτ, ht, hE⟩
  have hB : 0 < net.bandwidth := IsWellPosed.bandwidth_pos (net := net)
  have hN₀ : 0 < net.noisePsd := IsWellPosed.noisePsd_pos (net := net)
  have hg : ∀ i : Fin N, 0 ≤ net.channelGain i :=
    fun i ↦ (IsWellPosed.channelGain_pos (net := net) i).le
  set θS : ℝ := ∑ i ∈ S, θ i
  have hθS_pos : 0 < θS := Finset.sum_pos (fun i _ ↦ hθ_pos i) hS
  have hθS_le : θS ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hθ_pos i).le).trans hθ_sum
  have hZ_le : ∑ _i ∈ S, net.modelSize ≤ ∑ i ∈ S,
      θ i * t * net.bandwidth *
        Real.logb 2 (1 + (E i * net.channelGain i) / (θ i * t * net.bandwidth * net.noisePsd)) :=
    Finset.sum_le_sum fun i _ ↦ hTdma i
  let f : ℝ → ℝ := fun x ↦ -net.bandwidth * Real.logb 2 (1 + x / (net.bandwidth * net.noisePsd))
  let wt : Fin N → ℝ := fun i ↦ θ i / θS
  let pt : Fin N → ℝ := fun i ↦ (E i * net.channelGain i) / (θ i * t)
  have hwt_nn : ∀ i ∈ S, 0 ≤ wt i := fun i _ ↦ div_nonneg (hθ_pos i).le hθS_pos.le
  have hwt_sum : ∑ i ∈ S, wt i = 1 := by
    dsimp only [wt]; rw [← Finset.sum_div, div_self hθS_pos.ne']
  have hpt_mem : ∀ i ∈ S, pt i ∈ Set.Ici (0 : ℝ) := fun i _ ↦
    Set.mem_Ici.mpr (div_nonneg (mul_nonneg (hE i) (hg i)) (mul_pos (hθ_pos i) ht).le)
  have hjensen := (convexOn_negLogbRate_Ici hB hN₀).map_sum_le hwt_nn hwt_sum hpt_mem
  simp only [smul_eq_mul] at hjensen
  set s : ℝ := ∑ i ∈ S, E i * net.channelGain i
  have havg_eq : ∑ i ∈ S, wt i * pt i = s / (θS * t) := by
    dsimp only [s]; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [wt, pt]; have hθi : θ i ≠ 0 := (hθ_pos i).ne'
    field_simp [hθi, hθS_pos.ne', ht.ne']
  rw [havg_eq] at hjensen
  have hjensen_scaled := mul_le_mul_of_nonneg_left hjensen (mul_pos hθS_pos ht).le
  have hlhs_eq : (θS * t) * f (s / (θS * t)) =
      -(net.bandwidth * (θS * t) *
        Real.logb 2 (1 + s / ((θS * t) * net.bandwidth * net.noisePsd))) := by
    dsimp only [f]
    have hdiv : (s / (θS * t)) / (net.bandwidth * net.noisePsd) =
        s / ((θS * t) * net.bandwidth * net.noisePsd) := by
      field_simp [hθS_pos.ne', ht.ne', hB.ne', hN₀.ne']
    rw [hdiv]; ring
  have hrhs_eq : (θS * t) * (∑ i ∈ S, wt i * f (pt i)) = -∑ i ∈ S, θ i * t * net.bandwidth *
      Real.logb 2 (1 + (E i * net.channelGain i) / (θ i * t * net.bandwidth * net.noisePsd)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [wt, f, pt]; have hθi : θ i ≠ 0 := (hθ_pos i).ne'
    have hdiv : ((E i * net.channelGain i) / (θ i * t)) / (net.bandwidth * net.noisePsd) =
        (E i * net.channelGain i) / (θ i * t * net.bandwidth * net.noisePsd) := by
      field_simp [hθi, ht.ne', hB.ne', hN₀.ne']
    rw [hdiv]; field_simp [hθS_pos.ne']
  rw [hlhs_eq, hrhs_eq, neg_le_neg_iff] at hjensen_scaled
  have hs_nn : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hE i) (hg i)
  have hdur_le : net.bandwidth * (θS * t) *
        Real.logb 2 (1 + s / ((θS * t) * net.bandwidth * net.noisePsd)) ≤
      net.bandwidth * t * Real.logb 2 (1 + s / (t * net.bandwidth * net.noisePsd)) := by
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0]; simp
    · exact (strictMonoOn_rateOfDuration hB hN₀ hs_pos).monotoneOn
        (mul_pos hθS_pos ht) ht (mul_le_of_le_one_left ht.le hθS_le)
  have hmac_eq : net.bandwidth * t * Real.logb 2 (1 + s / (t * net.bandwidth * net.noisePsd)) =
      macCapacityBound net.bandwidth net.noisePsd t net.channelGain E S := by
    rw [macCapacityBound_def]; dsimp only [s]; ring
  exact hZ_le.trans (hjensen_scaled.trans (hdur_le.trans_eq hmac_eq))

/-- Delay dominance of `CT-NOMA` with `TS` over `TDMA`: `TdmaFeasible net \tau t E \theta` implies
`FeasibleAt net \tau` and `totalDelay net \tau \le \tau + t`. -/
theorem totalDelay_le_of_tdmaFeasible {N : ℕ} {net : WflNetwork N} [IsWellPosed net]
    {τ t : ℝ} {E θ : Fin N → ℝ} (h : TdmaFeasible net τ t E θ) :
    FeasibleAt net τ ∧ totalDelay net τ ≤ τ + t := by
  have hp := primaryFeasible_of_tdmaFeasible h
  have hfeas := feasibleAt_of_primaryFeasible hp
  refine ⟨hfeas, ?_⟩
  rw [totalDelay_def]; linarith [optTransmissionTime_le_of_primaryFeasible hfeas hp]

/-- Joint intended-domain non-vacuity witness on `sampleTwoUserNetwork`: the explicit parameters
`\tau_0 = 2`, `t_0 = 2`, `E_0 = ![7/4, 4]`, `\theta_0 = ![1/2, 1/2]` simultaneously satisfy
`TdmaFeasible`, `SortedFdoFeasible`, `FdoProblemFeasible`, `LogFdoFeasible`, `PrimaryFeasible`,
`ReducedTSFeasible`, `SortedSuffixFeasible`, and `FeasibleAt`. -/
theorem sampleTwoUserNetwork_joint_nonvacuity :
    let τ₀ : ℝ := 2
    let t₀ : ℝ := 2
    let E₀ : Fin 2 → ℝ := ![7 / 4, 4]
    let θ₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    TdmaFeasible sampleTwoUserNetwork τ₀ t₀ E₀ θ₀ ∧
      SortedFdoFeasible sampleTwoUserNetwork τ₀ t₀ E₀ ∧
      FdoProblemFeasible sampleTwoUserNetwork τ₀ t₀ E₀ (Equiv.refl (Fin 2)) ∧
      LogFdoFeasible sampleTwoUserNetwork τ₀ (Real.log t₀) (fun n ↦ Real.log (E₀ n)) ∧
      PrimaryFeasible sampleTwoUserNetwork τ₀ t₀ E₀ ∧
      ReducedTSFeasible sampleTwoUserNetwork τ₀ t₀ ∧
      SortedSuffixFeasible sampleTwoUserNetwork τ₀ t₀ ∧
      FeasibleAt sampleTwoUserNetwork τ₀ := by
  intro τ₀ t₀ E₀ θ₀
  rcases sampleTwoUserNetwork_spec with ⟨hD, hc, _, hEmax, hg, hB, hN₀, hζ, hZ⟩
  have hfreq : minCompTimeFreq sampleTwoUserNetwork ≤ τ₀ :=
    minCompTimeFreq_sampleTwoUserNetwork_le (by norm_num [τ₀])
  have hC1 : ∀ n : Fin 2,
      localCompEnergyOfTime sampleTwoUserNetwork.switchedCap
        (sampleTwoUserNetwork.cyclesPerSample n) (sampleTwoUserNetwork.dataSamples n) τ₀ +
          E₀ n ≤ sampleTwoUserNetwork.maxEnergy n := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      · rw [localCompEnergyOfTime_def, hζ, hc, hD, hEmax]; norm_num [τ₀, E₀]
  have htdma : TdmaFeasible sampleTwoUserNetwork τ₀ t₀ E₀ θ₀ := by
    rw [tdmaFeasible_iff]
    refine ⟨hC1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, hfreq, by norm_num [t₀],
      Fin.forall_fin_two.mpr ⟨by norm_num [E₀], by norm_num [E₀]⟩,
      Fin.forall_fin_two.mpr ⟨by norm_num [θ₀], by norm_num [θ₀]⟩,
      by norm_num [Fin.sum_univ_two, θ₀]⟩
    · rw [hZ, hB, hN₀, hg]
      have hval : 1 + (E₀ 0 * (![4, 1] : Fin 2 → ℝ) 0) / (θ₀ 0 * t₀ * 1 * 1) = 8 := by
        norm_num [E₀, θ₀, t₀]
      have hprod : θ₀ 0 * t₀ * 1 = 1 := by norm_num [θ₀, t₀]
      rw [hval, hprod, one_mul]; exact one_le_logb_two (by norm_num)
    · rw [hZ, hB, hN₀, hg]
      have hval : 1 + (E₀ 1 * (![4, 1] : Fin 2 → ℝ) 1) / (θ₀ 1 * t₀ * 1 * 1) = 5 := by
        norm_num [E₀, θ₀, t₀]
      have hprod : θ₀ 1 * t₀ * 1 = 1 := by norm_num [θ₀, t₀]
      rw [hval, hprod, one_mul]; exact one_le_logb_two (by norm_num)
  have hfdo : SortedFdoFeasible sampleTwoUserNetwork τ₀ t₀ E₀ := by
    have hfilt0 : Finset.univ.filter (fun i : Fin 2 ↦ (0 : Fin 2) < i) = {1} := by decide
    have hfilt1 : Finset.univ.filter (fun i : Fin 2 ↦ (1 : Fin 2) < i) = ∅ := by decide
    rw [sortedFdoFeasible_iff]
    refine ⟨hC1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, hfreq, by norm_num [t₀],
      Fin.forall_fin_two.mpr ⟨by norm_num [E₀], by norm_num [E₀]⟩⟩
    · rw [sortedFdoRate_def, sortedFdoSinr_def, hfilt0, Finset.sum_singleton, hZ, hB, hN₀, hg]
      have hval : 1 + (E₀ 0 * (![4, 1] : Fin 2 → ℝ) 0) /
          (E₀ 1 * (![4, 1] : Fin 2 → ℝ) 1 + t₀ * 1 * 1) = (13 / 6 : ℝ) := by norm_num [E₀, t₀]
      have hprod : t₀ * 1 = 2 := by norm_num [t₀]
      rw [hval, hprod]; linarith [one_le_logb_two (show (2 : ℝ) ≤ 13 / 6 by norm_num)]
    · rw [sortedFdoRate_def, sortedFdoSinr_def, hfilt1, Finset.sum_empty, hZ, hB, hN₀, hg]
      have hval : 1 + (E₀ 1 * (![4, 1] : Fin 2 → ℝ) 1) / (0 + t₀ * 1 * 1) = 3 := by
        norm_num [E₀, t₀]
      have hprod : t₀ * 1 = 2 := by norm_num [t₀]
      rw [hval, hprod]; linarith [one_le_logb_two (show (2 : ℝ) ≤ 3 by norm_num)]
  have hfdo_refl : FdoProblemFeasible sampleTwoUserNetwork τ₀ t₀ E₀ (Equiv.refl (Fin 2)) :=
    (sortedFdoFeasible_iff_fdoProblemFeasible_refl sampleTwoUserNetwork τ₀ t₀ E₀).mp hfdo
  have hlog : LogFdoFeasible sampleTwoUserNetwork τ₀ (Real.log t₀) (fun n ↦ Real.log (E₀ n)) := by
    rw [logFdoFeasible_iff_sortedFdoFeasible_exp, Real.exp_log (by norm_num [t₀])]
    have hE_eq : (fun n : Fin 2 ↦ Real.exp (Real.log (E₀ n))) = E₀ :=
      funext (Fin.forall_fin_two.mpr ⟨Real.exp_log (by norm_num [E₀]),
        Real.exp_log (by norm_num [E₀])⟩)
    rwa [hE_eq]
  have hp : PrimaryFeasible sampleTwoUserNetwork τ₀ t₀ E₀ :=
    primaryFeasible_of_sortedFdoFeasible hfdo
  have hfeas : FeasibleAt sampleTwoUserNetwork τ₀ := feasibleAt_of_primaryFeasible hp
  have hred : ReducedTSFeasible sampleTwoUserNetwork τ₀ t₀ :=
    (reducedTSFeasible_iff_exists_primaryFeasible hfeas.1).mpr ⟨E₀, hp⟩
  have hsuf : SortedSuffixFeasible sampleTwoUserNetwork τ₀ t₀ :=
    (sortedSuffixFeasible_iff_exists_primaryFeasible hfeas.1).mpr ⟨E₀, hp⟩
  exact ⟨htdma, hfdo, hfdo_refl, hlog, hp, hred, hsuf, hfeas⟩

end Papers.arxiv_2104_12005
