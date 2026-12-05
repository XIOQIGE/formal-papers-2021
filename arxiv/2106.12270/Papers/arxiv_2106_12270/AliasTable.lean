module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans-Peter Lehmann, Lorenz
   Hübschle-Schneider, Peter Sanders, "Weighted Random Sampling on GPUs", arXiv:2106.12270,
   https://arxiv.org/abs/2106.12270. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alias Tables, Walker Sampling, and Vose's Linear-Time Construction

This module formalizes the weighted random sampling problem and alias table preliminaries from
Section 1 and Section 2.2 of Lehmann, Hübschle-Schneider, and Sanders,
*Weighted Random Sampling on GPUs* (`arXiv:2106.12270`, `main.tex:96–125`).

## Main definitions

- `Papers.arxiv_2106_12270.AliasTable`: an `N`-row alias table storing a threshold weight
  `T.weight i` and an alias index `T.aliasIdx i` for each row `i : Fin N`.
- `Papers.arxiv_2106_12270.AliasTable.IsValidFor`: the bucket-mass conservation invariant
  ensuring that each row carries total weight `W / N` and the table represents the weights `w`.
- `Papers.arxiv_2106_12270.weightedPMF`: the target discrete weighted distribution
  `P(i) = w_i / W` on `Fin N` (`main.tex:97`).
- `Papers.arxiv_2106_12270.AliasTable.walkerSamplePMF`: Walker's `O(1)` discrete sampling
  procedure (`main.tex:110`, `219`).
- `Papers.arxiv_2106_12270.AliasTable.walkerSampleOfUnit`: Walker's continuous uniform
  `U ∈ (0, 1]` sampling map using `k = ⌈U · N⌉` and `frac(U · N) · (W / N) < T^w_k`
  (`main.tex:110`).
- `Papers.arxiv_2106_12270.voseConstruct`: Vose's linear-time `O(N)` sequential alias-table
  construction using explicit light and heavy worklists (`main.tex:121`).

## Main results

- `Papers.arxiv_2106_12270.AliasTable.walkerSamplePMF_eq_weightedPMF`: sampling from a valid
  alias table reproduces the exact weighted distribution `weightedPMF`.
- `Papers.arxiv_2106_12270.AliasTable.volume_walkerSampleOfUnit_eq`: under Lebesgue measure on
  `(0, 1]`, `walkerSampleOfUnit` outputs item `j` with exact probability `w_j / W`.
- `Papers.arxiv_2106_12270.voseConstruct_valid`: Vose's worklist construction produces a valid
  alias table for every nonnegative weight vector on `Fin N` (`N ≥ 1`), in at most `N` loop steps
  (`voseConstruct_steps_le`).
- `Papers.arxiv_2106_12270.exists_aliasTable`: every discrete distribution on `Fin N` admits
  a valid alias table (`main.tex:110`).
-/

public section

namespace Papers.arxiv_2106_12270

open scoped ENNReal NNReal
open MeasureTheory Set

/-! ### Alias table structure and weighted distributions -/

/-- An alias table for `N` items (`main.tex:110`): each row `i : Fin N` stores a threshold weight
`weight i` (representing the share of item `i` in bucket `i`) and an alias item `aliasIdx i`. -/
@[ext]
structure AliasTable (N : ℕ) where
  /-- Threshold weight `T^w_i` in row `i`. -/
  weight : Fin N → ℝ
  /-- Alias item `T^a_i` in row `i`. -/
  aliasIdx : Fin N → Fin N

/-- Total weight `W = ∑ i, w i` of a finite weight vector (`main.tex:97`). -/
def totalWeight {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, w i

/-- Unfolding lemma for `totalWeight`. -/
theorem totalWeight_eq_sum {N : ℕ} (w : Fin N → ℝ) :
    totalWeight w = ∑ i : Fin N, w i := by rfl

/-- Average weight `W / N` allocated to each alias-table bucket (`main.tex:110`). -/
noncomputable def avgWeight {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  totalWeight w / (N : ℝ)

/-- Unfolding lemma for `avgWeight`. -/
theorem avgWeight_eq_div {N : ℕ} (w : Fin N → ℝ) :
    avgWeight w = totalWeight w / (N : ℝ) := by rfl

/-- Total weight is nonnegative when every entry is nonnegative. -/
theorem totalWeight_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ totalWeight w :=
  Finset.sum_nonneg fun i _ ↦ hw i

/-- Average weight is nonnegative when every entry is nonnegative. -/
theorem avgWeight_nonneg {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ avgWeight w :=
  div_nonneg (totalWeight_nonneg hw) (Nat.cast_nonneg N)

/-- Average weight is strictly positive when `N > 0` and the total weight is positive. -/
theorem avgWeight_pos {N : ℕ} [NeZero N] {w : Fin N → ℝ} (hW : 0 < totalWeight w) :
    0 < avgWeight w :=
  div_pos hW (Nat.cast_pos.mpr (NeZero.pos N))

/-- Multiplying the average weight by `N` recovers the total weight whenever `N > 0`. -/
theorem mul_avgWeight {N : ℕ} [NeZero N] (w : Fin N → ℝ) :
    (N : ℝ) * avgWeight w = totalWeight w := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold avgWeight
  field_simp [hN]

/-- An alias table `T` is valid for a weight vector `w` when every bucket threshold satisfies
`0 ≤ T^w_i ≤ W / N` and every item `j` receives total weight `w_j` from its own row plus all rows
whose alias is `j` (`main.tex:110`). -/
def AliasTable.IsValidFor {N : ℕ} (T : AliasTable N) (w : Fin N → ℝ) : Prop :=
  (∀ i : Fin N, 0 ≤ T.weight i ∧ T.weight i ≤ avgWeight w) ∧
  ∀ j : Fin N,
    T.weight j + ∑ k ∈ Finset.univ.filter (fun k ↦ T.aliasIdx k = j), (avgWeight w - T.weight k) =
      w j

/-- Constructor lemma for `AliasTable.IsValidFor`. -/
theorem AliasTable.isValidFor_mk {N : ℕ} {T : AliasTable N} {w : Fin N → ℝ}
    (hb : ∀ i : Fin N, 0 ≤ T.weight i ∧ T.weight i ≤ avgWeight w)
    (hm : ∀ j : Fin N,
      T.weight j +
        ∑ k ∈ Finset.univ.filter (fun k ↦ T.aliasIdx k = j), (avgWeight w - T.weight k) = w j) :
    T.IsValidFor w :=
  ⟨hb, hm⟩

/-- Bucket threshold bounds extracted from `AliasTable.IsValidFor`. -/
theorem AliasTable.IsValidFor.weight_bounds {N : ℕ} {T : AliasTable N} {w : Fin N → ℝ}
    (hT : T.IsValidFor w) (i : Fin N) : 0 ≤ T.weight i ∧ T.weight i ≤ avgWeight w :=
  hT.1 i

/-- Bucket mass-conservation identity extracted from `AliasTable.IsValidFor`. -/
theorem AliasTable.IsValidFor.mass_eq {N : ℕ} {T : AliasTable N} {w : Fin N → ℝ}
    (hT : T.IsValidFor w) (j : Fin N) :
    T.weight j + ∑ k ∈ Finset.univ.filter (fun k ↦ T.aliasIdx k = j), (avgWeight w - T.weight k) =
      w j :=
  hT.2 j

/-- Validity implies every represented weight is nonnegative. -/
theorem AliasTable.IsValidFor.weight_nonneg {N : ℕ} {T : AliasTable N} {w : Fin N → ℝ}
    (hT : T.IsValidFor w) (j : Fin N) : 0 ≤ w j := by
  rw [← hT.2 j]
  exact add_nonneg (hT.1 j).1 (Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr (hT.1 k).2)

/-- The discrete weighted probability distribution `P(i) = w_i / W` (`main.tex:97`). -/
noncomputable def weightedPMF {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) : PMF (Fin N) :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i / totalWeight w)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ div_nonneg (hw i) hW.le)]
    rw [← Finset.sum_div]
    change ENNReal.ofReal (totalWeight w / totalWeight w) = 1
    rw [div_self hW.ne', ENNReal.ofReal_one]

/-- Point mass of `weightedPMF` at item `i`. -/
@[simp]
theorem weightedPMF_apply {N : ℕ} (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hW : 0 < totalWeight w) (i : Fin N) :
    weightedPMF w hw hW i = ENNReal.ofReal (w i / totalWeight w) :=
  PMF.ofFintype_apply _ i

/-! ### Walker's `O(1)` alias-table sampling (discrete `PMF` and continuous `(0, 1]`) -/

/-- Bernoulli distribution on `Bool` returning `true` with probability `p ≤ 1`. -/
noncomputable def coinPMF (p : ℝ≥0) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞)) <| by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    exact add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.mpr hp)

/-- Point mass of `coinPMF`. -/
theorem coinPMF_apply (p : ℝ≥0) (hp : p ≤ 1) (b : Bool) :
    coinPMF p hp b = if b then (p : ℝ≥0∞) else 1 - (p : ℝ≥0∞) :=
  PMF.ofFintype_apply _ b

/-- Clamped probability `min 1 (max 0 (T^w_k / avg)) ∈ [0, 1]` of keeping item `k` in row `k`. -/
noncomputable def AliasTable.rowKeepProb {N : ℕ} (T : AliasTable N) (avg : ℝ) (k : Fin N) : ℝ≥0 :=
  ⟨min 1 (max 0 (T.weight k / avg)), le_min zero_le_one (le_max_left 0 _)⟩

/-- `rowKeepProb` never exceeds `1`. -/
theorem AliasTable.rowKeepProb_le_one {N : ℕ} (T : AliasTable N) (avg : ℝ) (k : Fin N) :
    T.rowKeepProb avg k ≤ 1 :=
  Subtype.mk_le_mk.mpr (min_le_left 1 _)

/-- When `0 < avg` and `0 ≤ T^w_k ≤ avg`, `rowKeepProb` equals the exact ratio `T^w_k / avg`. -/
theorem AliasTable.coe_rowKeepProb_eq {N : ℕ} (T : AliasTable N) {avg : ℝ} (havg : 0 < avg)
    {k : Fin N} (h0 : 0 ≤ T.weight k) (hle : T.weight k ≤ avg) :
    (T.rowKeepProb avg k : ℝ) = T.weight k / avg := by
  have hdiv0 : 0 ≤ T.weight k / avg := div_nonneg h0 havg.le
  have hdiv1 : T.weight k / avg ≤ 1 := (div_le_one havg).mpr hle
  change min 1 (max 0 (T.weight k / avg)) = T.weight k / avg
  rw [max_eq_right hdiv0, min_eq_right hdiv1]

/-- Sampling distribution inside a single alias-table row `k`: returns `k` with probability
`T.rowKeepProb avg k` and `T.aliasIdx k` with the complementary probability (`main.tex:110`). -/
noncomputable def AliasTable.rowSamplePMF {N : ℕ} (T : AliasTable N) (avg : ℝ) (k : Fin N) :
    PMF (Fin N) :=
  (coinPMF (T.rowKeepProb avg k) (T.rowKeepProb_le_one avg k)).map
    fun keep ↦ if keep then k else T.aliasIdx k

/-- Point mass of `rowSamplePMF` at item `j`. -/
theorem AliasTable.rowSamplePMF_apply {N : ℕ} (T : AliasTable N) (avg : ℝ) (k j : Fin N) :
    T.rowSamplePMF avg k j =
      (if j = k then (T.rowKeepProb avg k : ℝ≥0∞) else 0) +
      (if j = T.aliasIdx k then (1 - (T.rowKeepProb avg k : ℝ≥0∞)) else 0) := by
  unfold AliasTable.rowSamplePMF
  rw [PMF.map_apply, tsum_bool]
  simp only [coinPMF_apply, ↓reduceIte, Bool.false_eq_true]
  exact add_comm _ _

/-- Walker's `O(1)` alias-table sampling distribution: choose a uniform row `k : Fin N` and then
draw from `T.rowSamplePMF avg k` (`main.tex:110`, `219`). -/
noncomputable def AliasTable.walkerSamplePMF {N : ℕ} [NeZero N] (T : AliasTable N) (avg : ℝ) :
    PMF (Fin N) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin N)).bind (T.rowSamplePMF avg)

/-- Unfolding lemma for `AliasTable.walkerSamplePMF`. -/
theorem AliasTable.walkerSamplePMF_eq_bind {N : ℕ} [NeZero N] (T : AliasTable N) (avg : ℝ) :
    T.walkerSamplePMF avg =
      (Cslib.Probability.PMF.uniformOfFintype (Fin N)).bind (T.rowSamplePMF avg) := by rfl

/-- Walker's sampling procedure on a valid alias table reproduces `weightedPMF` exactly
(`main.tex:110`, `219`). -/
theorem AliasTable.walkerSamplePMF_eq_weightedPMF {N : ℕ} [NeZero N] {T : AliasTable N}
    {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) (hT : T.IsValidFor w) :
    T.walkerSamplePMF (avgWeight w) = weightedPMF w hw hW := by
  ext j
  have hNpos : 0 < N := NeZero.pos N
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have havg : 0 < avgWeight w := avgWeight_pos hW
  unfold AliasTable.walkerSamplePMF
  rw [PMF.bind_apply, tsum_fintype, weightedPMF_apply]
  have hterm : ∀ k : Fin N,
      Cslib.Probability.PMF.uniformOfFintype (Fin N) k * T.rowSamplePMF (avgWeight w) k j =
      ENNReal.ofReal ((if j = k then T.weight k else 0) / totalWeight w) +
      ENNReal.ofReal ((if j = T.aliasIdx k then avgWeight w - T.weight k else 0) /
        totalWeight w) := by
    intro k
    rw [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, T.rowSamplePMF_apply,
      mul_add]
    have hprob := T.coe_rowKeepProb_eq havg (hT.1 k).1 (hT.1 k).2
    have hinv : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hNreal, ENNReal.ofReal_natCast]
    have hmul1 : (N : ℝ≥0∞)⁻¹ * (T.rowKeepProb (avgWeight w) k : ℝ≥0∞) =
        ENNReal.ofReal (T.weight k / totalWeight w) := by
      rw [hinv, ← ENNReal.ofReal_coe_nnreal, hprob,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hNreal.le)]
      congr 1
      unfold avgWeight
      field_simp [hNreal.ne', hW.ne']
    have hmul2 : (N : ℝ≥0∞)⁻¹ * (1 - (T.rowKeepProb (avgWeight w) k : ℝ≥0∞)) =
        ENNReal.ofReal ((avgWeight w - T.weight k) / totalWeight w) := by
      rw [hinv, ← ENNReal.ofReal_coe_nnreal, hprob, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (div_nonneg (hT.1 k).1 havg.le),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hNreal.le)]
      congr 1
      unfold avgWeight
      field_simp [hNreal.ne', hW.ne']
    congr 1
    · split_ifs
      · exact hmul1
      · simp
    · split_ifs
      · exact hmul2
      · simp
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
        split_ifs <;> positivity [hT.1 k |>.1, hW.le]),
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
        split_ifs
        · exact div_nonneg (sub_nonneg.mpr (hT.1 k).2) hW.le
        · exact div_nonneg le_rfl hW.le)]
  rw [← ENNReal.ofReal_add
    (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity [hT.1 k |>.1, hW.le])
    (Finset.sum_nonneg fun k _ ↦ by
      split_ifs
      · exact div_nonneg (sub_nonneg.mpr (hT.1 k).2) hW.le
      · exact div_nonneg le_rfl hW.le)]
  congr 1
  simp only [← Finset.sum_div]
  rw [← add_div]
  congr 1
  have h1 : (∑ k : Fin N, if j = k then T.weight k else 0) = T.weight j := by
    simp
  have h2 : (∑ k : Fin N, if j = T.aliasIdx k then avgWeight w - T.weight k else 0) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ T.aliasIdx k = j), (avgWeight w - T.weight k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [eq_comm]
  rw [h1, h2, hT.2 j]

/-- Continuous uniform sampling map from `U ∈ (0, 1]` using Walker's rule (`main.tex:110`):
select row `k = ⌈U · N⌉` (0-indexed as `⌈U · N⌉ - 1`) and return `k` if
`frac(U · N) · avg < T^w_k`, otherwise `T^a_k`. -/
noncomputable def AliasTable.walkerSampleOfUnit {N : ℕ} [NeZero N] (T : AliasTable N) (avg : ℝ)
    (u : ℝ) : Fin N :=
  let k : Fin N := ⟨min (Nat.ceil (u * (N : ℝ)) - 1) (N - 1), by
    have := NeZero.pos N; omega⟩
  if Int.fract (u * (N : ℝ)) * avg < T.weight k then k else T.aliasIdx k

/-- Helper: on the open subinterval `(k / N, (k + 1) / N)`, `walkerSampleOfUnit` selects row `k`
and tests whether `u < (k + T^w_k / avg) / N`. -/
private theorem walkerSampleOfUnit_on_Ioo {N : ℕ} [NeZero N] (T : AliasTable N) {avg : ℝ}
    (havg : 0 < avg) (k : Fin N) {u : ℝ}
    (hu : u ∈ Ioo ((k : ℝ) / (N : ℝ)) (((k : ℕ) + 1 : ℝ) / (N : ℝ))) :
    T.walkerSampleOfUnit avg u =
      if u < ((k : ℝ) + T.weight k / avg) / (N : ℝ) then k else T.aliasIdx k := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hu1 : (k : ℝ) < u * (N : ℝ) := (div_lt_iff₀ hNpos).mp hu.1
  have hu2 : u * (N : ℝ) < (k : ℕ) + 1 := (lt_div_iff₀ hNpos).mp hu.2
  have hceil : Nat.ceil (u * (N : ℝ)) = (k : ℕ) + 1 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by exact_mod_cast hu2.le)
    · have hklt : (k : ℕ) < Nat.ceil (u * (N : ℝ)) := Nat.lt_ceil.mpr (by exact_mod_cast hu1)
      omega
  have hk_eq : (⟨min (Nat.ceil (u * (N : ℝ)) - 1) (N - 1), by
      have := NeZero.pos N; omega⟩ : Fin N) = k := by
    ext
    simp only [hceil, Nat.add_sub_cancel]
    exact Nat.min_eq_left (by omega)
  have hfloor : ⌊u * (N : ℝ)⌋ = (k : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hu1.le, by exact_mod_cast hu2⟩
  have hfract : Int.fract (u * (N : ℝ)) = u * (N : ℝ) - (k : ℝ) := by
    rw [Int.fract, hfloor, Int.cast_natCast]
  unfold AliasTable.walkerSampleOfUnit
  simp only [hk_eq, hfract]
  have hcond : (u * (N : ℝ) - (k : ℝ)) * avg < T.weight k ↔
      u < ((k : ℝ) + T.weight k / avg) / (N : ℝ) := by
    rw [lt_div_iff₀ hNpos, ← lt_div_iff₀ havg]
    constructor <;> intro h <;> linarith
  by_cases hc : (u * (N : ℝ) - (k : ℝ)) * avg < T.weight k
  · simp [hc, hcond.mp hc]
  · simp [hc, mt hcond.mpr hc]

/-- Under Lebesgue measure on `(0, 1]`, Walker's continuous uniform sampling map (`main.tex:110`)
outputs each item `j : Fin N` with exact probability `w_j / W`. -/
theorem AliasTable.volume_walkerSampleOfUnit_eq {N : ℕ} [NeZero N] {T : AliasTable N}
    {w : Fin N → ℝ} (hW : 0 < totalWeight w) (hT : T.IsValidFor w) (j : Fin N) :
    volume {u ∈ Ioc (0 : ℝ) 1 | T.walkerSampleOfUnit (avgWeight w) u = j} =
      ENNReal.ofReal (w j / totalWeight w) := by
  have hNpos : 0 < N := NeZero.pos N
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have havg : 0 < avgWeight w := avgWeight_pos hW
  let subI : Fin N → Set ℝ := fun k ↦ Ioo ((k : ℝ) / (N : ℝ)) (((k : ℕ) + 1 : ℝ) / (N : ℝ))
  let endpoints : Set ℝ := ⋃ k : Fin N, {(((k : ℕ) + 1 : ℝ) / (N : ℝ))}
  let S : Set ℝ := {u | T.walkerSampleOfUnit (avgWeight w) u = j}
  have hend_zero : volume endpoints = 0 :=
    measure_iUnion_null fun _ ↦ Real.volume_singleton
  have hcover : Ioc (0 : ℝ) 1 ⊆ (⋃ k : Fin N, subI k) ∪ endpoints := by
    intro u hu
    have hu1 : (0 : ℝ) < u * (N : ℝ) := mul_pos hu.1 hNreal
    have hu2 : u * (N : ℝ) ≤ (N : ℝ) := by nlinarith [hu.2]
    have hceil_pos : 1 ≤ Nat.ceil (u * (N : ℝ)) := Nat.one_le_iff_ne_zero.mpr <| by
      intro h0
      have hle0 : Nat.ceil (u * (N : ℝ)) ≤ 0 := by omega
      have : u * (N : ℝ) ≤ (0 : ℕ) := Nat.ceil_le.mp hle0
      simp only [Nat.cast_zero] at this
      linarith
    have hceil_le : Nat.ceil (u * (N : ℝ)) ≤ N := Nat.ceil_le.mpr hu2
    let k : Fin N := ⟨Nat.ceil (u * (N : ℝ)) - 1, by omega⟩
    have hk_add : (k : ℕ) + 1 = Nat.ceil (u * (N : ℝ)) := by simp [k]; omega
    have hlt_left : (k : ℝ) < u * (N : ℝ) := by
      have : (k : ℕ) < Nat.ceil (u * (N : ℝ)) := by omega
      exact_mod_cast Nat.lt_ceil.mp this
    have hle_right : u * (N : ℝ) ≤ ((k : ℕ) + 1 : ℝ) := by
      rw [← Nat.cast_add_one, hk_add]
      exact Nat.le_ceil _
    rcases lt_or_eq_of_le hle_right with hlt | heq
    · left
      exact mem_iUnion.mpr ⟨k, (div_lt_iff₀ hNreal).mpr hlt_left, (lt_div_iff₀ hNreal).mpr hlt⟩
    · right
      exact mem_iUnion.mpr ⟨k, by
        rw [mem_singleton_iff]
        exact (eq_div_iff hNreal.ne').mpr heq⟩
  have hsub_Ioc : ∀ k : Fin N, subI k ⊆ Ioc (0 : ℝ) 1 := by
    intro k u hu
    constructor
    · exact lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hNreal.le) hu.1
    · have hk1 : ((k : ℕ) + 1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      exact le_trans hu.2.le ((div_le_one hNreal).mpr hk1)
  have hvol_eq : volume (Ioc (0 : ℝ) 1 ∩ S) = volume ((⋃ k : Fin N, subI k) ∩ S) := by
    apply le_antisymm
    · calc volume (Ioc (0 : ℝ) 1 ∩ S)
          ≤ volume (((⋃ k : Fin N, subI k) ∪ endpoints) ∩ S) :=
            measure_mono (inter_subset_inter_left S hcover)
        _ = volume (((⋃ k : Fin N, subI k) ∩ S) ∪ (endpoints ∩ S)) := by
            rw [union_inter_distrib_right]
        _ ≤ volume ((⋃ k : Fin N, subI k) ∩ S) + volume (endpoints ∩ S) := measure_union_le _ _
        _ = volume ((⋃ k : Fin N, subI k) ∩ S) := by
            have h0 : volume (endpoints ∩ S) = 0 :=
              measure_mono_null inter_subset_left hend_zero
            rw [h0, add_zero]
    · exact measure_mono (inter_subset_inter_left S (iUnion_subset hsub_Ioc))
  change volume (Ioc (0 : ℝ) 1 ∩ S) = _
  rw [hvol_eq, iUnion_inter]
  have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin N ↦ subI k ∩ S) := by
    intro k₁ k₂ hne
    refine Disjoint.mono inter_subset_left inter_subset_left ?_
    rw [Set.disjoint_left]
    intro u hu1 hu2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : ((k₁ : ℕ) + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have : (((k₁ : ℕ) + 1 : ℝ) / (N : ℝ)) ≤ (k₂ : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hle hNreal.le
      linarith [hu1.2, hu2.1]
    · have hle : ((k₂ : ℕ) + 1 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have : (((k₂ : ℕ) + 1 : ℝ) / (N : ℝ)) ≤ (k₁ : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hle hNreal.le
      linarith [hu2.2, hu1.1]
  have hmeas_piece : ∀ k : Fin N, MeasurableSet (subI k ∩ S) ∧
      volume (subI k ∩ S) =
        ENNReal.ofReal ((if j = k then T.weight k else 0) / totalWeight w) +
        ENNReal.ofReal ((if j = T.aliasIdx k then avgWeight w - T.weight k else 0) /
          totalWeight w) := by
    intro k
    let a : ℝ := (k : ℝ) / (N : ℝ)
    let b : ℝ := ((k : ℕ) + 1 : ℝ) / (N : ℝ)
    let c : ℝ := ((k : ℝ) + T.weight k / avgWeight w) / (N : ℝ)
    have h0 : 0 ≤ T.weight k / avgWeight w := div_nonneg (hT.1 k).1 havg.le
    have h1 : T.weight k / avgWeight w ≤ 1 := (div_le_one havg).mpr (hT.1 k).2
    have hac : a ≤ c := div_le_div_of_nonneg_right (by linarith) hNreal.le
    have hcb : c ≤ b := div_le_div_of_nonneg_right (by linarith) hNreal.le
    have hca_eq : c - a = T.weight k / totalWeight w := by
      dsimp only [a, c]
      unfold avgWeight
      field_simp [hNreal.ne', hW.ne']
      ring
    have hbc_eq : b - c = (avgWeight w - T.weight k) / totalWeight w := by
      dsimp only [b, c]
      unfold avgWeight
      field_simp [hNreal.ne', hW.ne']
      ring
    have hba_eq : b - a = (T.weight k + (avgWeight w - T.weight k)) / totalWeight w := by
      dsimp only [a, b]
      unfold avgWeight
      field_simp [hNreal.ne', hW.ne']
      ring
    by_cases hkj : j = k <;> by_cases haj : j = T.aliasIdx k
    · have hset : subI k ∩ S = Ioo a b := by
        ext u
        simp only [mem_inter_iff, mem_ofPred_eq, subI, S]
        constructor
        · exact fun h ↦ h.1
        · intro hu
          refine ⟨hu, ?_⟩
          rw [walkerSampleOfUnit_on_Ioo T havg k hu]
          split_ifs
          · exact hkj.symm
          · exact haj.symm
      rw [hset]
      refine ⟨measurableSet_Ioo, ?_⟩
      rw [Real.volume_Ioo, hba_eq, add_div,
        ENNReal.ofReal_add (div_nonneg (hT.1 k).1 hW.le)
          (div_nonneg (sub_nonneg.mpr (hT.1 k).2) hW.le)]
      have h1 : (if j = k then T.weight k else 0) = T.weight k := by simp [hkj]
      have h2 : (if j = T.aliasIdx k then avgWeight w - T.weight k else 0) =
          avgWeight w - T.weight k := by simp [haj]
      rw [h1, h2]
    · have hset : subI k ∩ S = Ioo a c := by
        ext u
        simp only [mem_inter_iff, mem_ofPred_eq, subI, S]
        constructor
        · rintro ⟨hu, hval⟩
          rw [walkerSampleOfUnit_on_Ioo T havg k hu] at hval
          by_cases hlt : u < c
          · exact ⟨hu.1, hlt⟩
          · dsimp only [c] at hlt
            simp only [hlt, ↓reduceIte] at hval
            exact absurd hval.symm haj
        · intro hu
          have hu' : u ∈ subI k := ⟨hu.1, lt_of_lt_of_le hu.2 hcb⟩
          refine ⟨hu', ?_⟩
          rw [walkerSampleOfUnit_on_Ioo T havg k hu']
          have hlt : u < ((k : ℝ) + T.weight k / avgWeight w) / (N : ℝ) := hu.2
          simp only [hlt, ↓reduceIte]
          exact hkj.symm
      rw [hset]
      refine ⟨measurableSet_Ioo, ?_⟩
      rw [Real.volume_Ioo, hca_eq]
      have h1 : (if j = k then T.weight k else 0) = T.weight k := by simp [hkj]
      have h2 : (if j = T.aliasIdx k then avgWeight w - T.weight k else 0) = 0 := by simp [haj]
      rw [h1, h2]
      simp
    · have hset : subI k ∩ S = Ioo a b ∩ Ici c := by
        ext u
        simp only [mem_inter_iff, mem_ofPred_eq, mem_Ici, subI, S]
        constructor
        · rintro ⟨hu, hval⟩
          rw [walkerSampleOfUnit_on_Ioo T havg k hu] at hval
          by_cases hlt : u < c
          · dsimp only [c] at hlt
            simp only [hlt, ↓reduceIte] at hval
            exact absurd hval.symm hkj
          · exact ⟨hu, not_lt.mp hlt⟩
        · rintro ⟨hu, hge⟩
          refine ⟨hu, ?_⟩
          rw [walkerSampleOfUnit_on_Ioo T havg k hu]
          have hnot : ¬ u < ((k : ℝ) + T.weight k / avgWeight w) / (N : ℝ) := not_lt.mpr hge
          simp only [hnot, ↓reduceIte]
          exact haj.symm
      rw [hset]
      refine ⟨measurableSet_Ioo.inter measurableSet_Ici, ?_⟩
      have hvol_piece : volume (Ioo a b ∩ Ici c) = ENNReal.ofReal (b - c) := by
        rcases eq_or_lt_of_le hac with heq_ac | hlt
        · have heq : Ioo a b ∩ Ici c = Ioo a b := by
            ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ici, ← heq_ac]
            exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1.le⟩⟩
          rw [heq, Real.volume_Ioo, heq_ac]
        · have heq : Ioo a b ∩ Ici c = Ico c b := by
            ext u; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
            exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨lt_of_lt_of_le hlt h.1, h.2⟩, h.1⟩⟩
          rw [heq, Real.volume_Ico]
      rw [hvol_piece, hbc_eq]
      have h1 : (if j = k then T.weight k else 0) = 0 := by simp [hkj]
      have h2 : (if j = T.aliasIdx k then avgWeight w - T.weight k else 0) =
          avgWeight w - T.weight k := by simp [haj]
      rw [h1, h2]
      simp
    · have hset : subI k ∩ S = ∅ := by
        ext u
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, subI, S]
        intro hu hval
        rw [walkerSampleOfUnit_on_Ioo T havg k hu] at hval
        split_ifs at hval
        · exact hkj hval.symm
        · exact haj hval.symm
      rw [hset]
      refine ⟨MeasurableSet.empty, ?_⟩
      simp [hkj, haj]
  rw [measure_iUnion hdisj (fun k ↦ (hmeas_piece k).1), tsum_fintype]
  simp_rw [(hmeas_piece _).2, Finset.sum_add_distrib]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
        split_ifs <;> positivity [hT.1 k |>.1, hW.le]),
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by
        split_ifs
        · exact div_nonneg (sub_nonneg.mpr (hT.1 k).2) hW.le
        · exact div_nonneg le_rfl hW.le)]
  rw [← ENNReal.ofReal_add
    (Finset.sum_nonneg fun k _ ↦ by split_ifs <;> positivity [hT.1 k |>.1, hW.le])
    (Finset.sum_nonneg fun k _ ↦ by
      split_ifs
      · exact div_nonneg (sub_nonneg.mpr (hT.1 k).2) hW.le
      · exact div_nonneg le_rfl hW.le)]
  congr 1
  simp only [← Finset.sum_div]
  rw [← add_div]
  congr 1
  have h1 : (∑ k : Fin N, if j = k then T.weight k else 0) = T.weight j := by
    simp
  have h2 : (∑ k : Fin N, if j = T.aliasIdx k then avgWeight w - T.weight k else 0) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ T.aliasIdx k = j), (avgWeight w - T.weight k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [eq_comm]
  rw [h1, h2, hT.2 j]

/-! ### Vose's linear-time `O(N)` sequential alias-table construction (`main.tex:121`) -/

/-- Vose's sequential construction loop (`main.tex:121`): given worklists `light` (items with weight
`≤ avg`) and `heavy` (items with weight `> avg`), repeatedly pairs a heavy item `j` with a light
item `i`, fills bucket `i` with `(w_i, j)`, updates `j`'s residual weight, and moves `j` to
`light` once its weight drops to `≤ avg`. -/
noncomputable def voseLoop {N : ℕ} (avg : ℝ) (light heavy : List (Fin N × ℝ))
    (T : AliasTable N) : AliasTable N :=
  match heavy with
  | [] =>
    match light with
    | [] => T
    | (i, _) :: ltail =>
      voseLoop avg ltail [] ⟨Function.update T.weight i avg, Function.update T.aliasIdx i i⟩
  | (j, wj) :: htail =>
    match light with
    | [] => T
    | (i, wi) :: ltail =>
      let T' : AliasTable N :=
        ⟨Function.update T.weight i wi, Function.update T.aliasIdx i j⟩
      let wj' := wj - (avg - wi)
      if wj' ≤ avg then
        voseLoop avg ((j, wj') :: ltail) htail T'
      else
        voseLoop avg ltail ((j, wj') :: htail) T'
termination_by light.length + heavy.length

/-- Number of worklist iterations executed by `voseLoop`. -/
noncomputable def voseLoopSteps {N : ℕ} (avg : ℝ) (light heavy : List (Fin N × ℝ)) : ℕ :=
  match heavy with
  | [] =>
    match light with
    | [] => 0
    | _ :: ltail => 1 + voseLoopSteps avg ltail []
  | (j, wj) :: htail =>
    match light with
    | [] => 0
    | (_, wi) :: ltail =>
      let wj' := wj - (avg - wi)
      if wj' ≤ avg then
        1 + voseLoopSteps avg ((j, wj') :: ltail) htail
      else
        1 + voseLoopSteps avg ltail ((j, wj') :: htail)
termination_by light.length + heavy.length

/-- Initial worklist of light items (`w_i ≤ W / N`, `main.tex:121`). -/
noncomputable def initLight {N : ℕ} (w : Fin N → ℝ) : List (Fin N × ℝ) :=
  (List.finRange N).filterMap fun i ↦
    if w i ≤ avgWeight w then some (i, w i) else none

/-- Initial worklist of heavy items (`w_i > W / N`, `main.tex:121`). -/
noncomputable def initHeavy {N : ℕ} (w : Fin N → ℝ) : List (Fin N × ℝ) :=
  (List.finRange N).filterMap fun i ↦
    if avgWeight w < w i then some (i, w i) else none

/-- Vose's linear-time `O(N)` sequential alias-table construction (`main.tex:121`). -/
noncomputable def voseConstruct {N : ℕ} (w : Fin N → ℝ) : AliasTable N :=
  voseLoop (avgWeight w) (initLight w) (initHeavy w) ⟨fun _ ↦ 0, id⟩

/-- Residual weight of item `x` carried in a worklist `xs`. -/
private def listWeight {N : ℕ} (xs : List (Fin N × ℝ)) (x : Fin N) : ℝ :=
  (xs.map fun p ↦ if p.1 = x then p.2 else 0).sum

private theorem listWeight_nil {N : ℕ} (x : Fin N) :
    listWeight ([] : List (Fin N × ℝ)) x = 0 := rfl

private theorem listWeight_cons {N : ℕ} (p : Fin N × ℝ) (xs : List (Fin N × ℝ)) (x : Fin N) :
    listWeight (p :: xs) x = (if p.1 = x then p.2 else 0) + listWeight xs x := rfl

private theorem listWeight_append {N : ℕ} (xs ys : List (Fin N × ℝ)) (x : Fin N) :
    listWeight (xs ++ ys) x = listWeight xs x + listWeight ys x := by
  simp [listWeight, List.map_append, List.sum_append]

/-- Invariant maintained throughout Vose's construction loop. -/
private structure VoseInv {N : ℕ} (w : Fin N → ℝ) (avg : ℝ)
    (light heavy : List (Fin N × ℝ)) (filled : Finset (Fin N)) (T : AliasTable N) : Prop where
  light_bounds : ∀ p ∈ light, 0 ≤ p.2 ∧ p.2 ≤ avg
  heavy_gt : ∀ p ∈ heavy, avg < p.2
  nodup_keys : (light.map Prod.fst ++ heavy.map Prod.fst).Nodup
  disj_filled : ∀ x ∈ filled, x ∉ light.map Prod.fst ∧ x ∉ heavy.map Prod.fst
  cover : ∀ x : Fin N, x ∈ filled ∨ x ∈ light.map Prod.fst ∨ x ∈ heavy.map Prod.fst
  filled_bounds : ∀ i ∈ filled, 0 ≤ T.weight i ∧ T.weight i ≤ avg
  conservation : ∀ x : Fin N,
    (if x ∈ filled then T.weight x else 0) +
    (∑ k ∈ filled.filter (fun k ↦ T.aliasIdx k = x), (avg - T.weight k)) +
    listWeight (light ++ heavy) x = w x
  balance : ((light ++ heavy).map Prod.snd).sum = ((light.length + heavy.length : ℕ) : ℝ) * avg

private theorem sum_le_length_mul_of_le {α : Type*} (xs : List (α × ℝ)) (avg : ℝ)
    (h : ∀ p ∈ xs, p.2 ≤ avg) : (xs.map Prod.snd).sum ≤ (xs.length : ℝ) * avg := by
  induction xs with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hp : p.2 ≤ avg := h p (by simp)
    have htl : (tl.map Prod.snd).sum ≤ (tl.length : ℝ) * avg :=
      ih fun q hq ↦ h q (by simp [hq])
    linarith

private theorem sum_gt_length_mul_of_gt {α : Type*} (xs : List (α × ℝ)) (avg : ℝ)
    (hne : xs ≠ []) (h : ∀ p ∈ xs, avg < p.2) :
    (xs.length : ℝ) * avg < (xs.map Prod.snd).sum := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hp : avg < p.2 := h p (by simp)
    cases tl with
    | nil => simp; linarith
    | cons q tl' =>
      have htl := ih (List.cons_ne_nil _ _) (fun r hr ↦ h r (by simp [hr]))
      linarith

private theorem voseLoop_preserves {N : ℕ} (w : Fin N → ℝ) (avg : ℝ)
    (havg : avg = avgWeight w)
    (light heavy : List (Fin N × ℝ)) (filled : Finset (Fin N)) (T : AliasTable N)
    (hinv : VoseInv w avg light heavy filled T) :
    (voseLoop avg light heavy T).IsValidFor w := by
  cases heavy with
  | nil =>
    cases light with
    | nil =>
      rw [voseLoop]
      have hfilled : filled = Finset.univ := by
        ext x
        simp only [Finset.mem_univ, iff_true]
        rcases hinv.cover x with hx | hx | hx
        · exact hx
        · simp at hx
        · simp at hx
      subst havg
      refine ⟨fun i ↦ hinv.filled_bounds i (hfilled ▸ Finset.mem_univ i), fun j ↦ ?_⟩
      have hc := hinv.conservation j
      rw [hfilled] at hc
      simpa [listWeight_nil] using hc
    | cons p ltail =>
      rcases p with ⟨i, wi⟩
      rw [voseLoop]
      have hwi_le : wi ≤ avg := (hinv.light_bounds (i, wi) (by simp)).2
      have htl_le : (ltail.map Prod.snd).sum ≤ (ltail.length : ℝ) * avg :=
        sum_le_length_mul_of_le ltail avg fun q hq ↦ (hinv.light_bounds q (by simp [hq])).2
      have hbal : wi + (ltail.map Prod.snd).sum = ((ltail.length + 1 : ℕ) : ℝ) * avg := by
        simpa [List.append_nil, List.map_cons, List.sum_cons, List.length_cons] using hinv.balance
      have hwi_eq : wi = avg := by
        push_cast at hbal
        linarith
      have hi_not_filled : i ∉ filled := by
        intro hmem
        exact (hinv.disj_filled i hmem).1 (by simp)
      have hi_not_ltail : i ∉ ltail.map Prod.fst := by
        have hnd := hinv.nodup_keys
        simp only [List.map_cons, List.map_nil, List.append_nil, List.nodup_cons] at hnd
        exact hnd.1
      let T' : AliasTable N :=
        ⟨Function.update T.weight i avg, Function.update T.aliasIdx i i⟩
      have hinv' : VoseInv w avg ltail [] (insert i filled) T' := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro q hq; exact hinv.light_bounds q (by simp [hq])
        · intro q hq; simp at hq
        · have hnd := hinv.nodup_keys
          simp only [List.map_cons, List.map_nil, List.append_nil, List.nodup_cons] at hnd
          simpa using hnd.2
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ⟨hi_not_ltail, by simp⟩
          · exact ⟨fun hmem ↦ (hinv.disj_filled x hx').1 (by simp [hmem]), by simp⟩
        · intro x
          rcases hinv.cover x with hx | hx | hx
          · exact Or.inl (Finset.mem_insert_of_mem hx)
          · simp only [List.map_cons, List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact Or.inl (Finset.mem_insert_self x filled)
            · exact Or.inr (Or.inl hx')
          · simp at hx
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · have h0 : 0 ≤ avg := by linarith [(hinv.light_bounds (x, wi) (by simp)).1, hwi_eq]
            simp [T', h0]
          · have hne : x ≠ i := fun h ↦ hi_not_filled (h ▸ hx')
            simpa [T', hne] using hinv.filled_bounds x hx'
        · intro x
          have hc := hinv.conservation x
          have hsum_eq :
              ∑ k ∈ (insert i filled).filter (fun k ↦ T'.aliasIdx k = x), (avg - T'.weight k) =
              ∑ k ∈ filled.filter (fun k ↦ T.aliasIdx k = x), (avg - T.weight k) := by
            rw [Finset.filter_insert]
            split_ifs with hix
            · rw [Finset.sum_insert (by simp [hi_not_filled])]
              have hself : avg - T'.weight i = 0 := by simp [T']
              rw [hself, zero_add]
              refine Finset.sum_congr ?_ fun k hk ↦ ?_
              · ext k
                simp only [Finset.mem_filter]
                refine and_congr_right fun hkf ↦ ?_
                have hne : k ≠ i := fun h ↦ hi_not_filled (h ▸ hkf)
                simp [T', hne]
              · have hne : k ≠ i := fun h ↦ hi_not_filled (h ▸ (Finset.mem_filter.mp hk).1)
                simp [T', hne]
            · refine Finset.sum_congr ?_ fun k hk ↦ ?_
              · ext k
                simp only [Finset.mem_filter]
                refine and_congr_right fun hkf ↦ ?_
                have hne : k ≠ i := fun h ↦ hi_not_filled (h ▸ hkf)
                simp [T', hne]
              · have hne : k ≠ i := fun h ↦ hi_not_filled (h ▸ (Finset.mem_filter.mp hk).1)
                simp [T', hne]
          rw [hsum_eq]
          by_cases hxi : x = i
          · subst hxi
            simp only [Finset.mem_insert_self, ↓reduceIte, T', Function.update_self,
              List.append_nil]
            simp only [hi_not_filled, ↓reduceIte, zero_add, List.append_nil, listWeight_cons,
              hwi_eq] at hc
            linarith
          · have hne : i ≠ x := Ne.symm hxi
            simp only [Finset.mem_insert, hxi, false_or, T', Function.update_of_ne hxi,
              List.append_nil]
            simp only [List.append_nil, listWeight_cons, hne, ↓reduceIte, zero_add] at hc
            exact hc
        · simp only [List.append_nil, List.length_nil, add_zero]
          push_cast at hbal
          linarith
      exact voseLoop_preserves w avg havg ltail [] (insert i filled) T' hinv'
  | cons q htail =>
    rcases q with ⟨j, wj⟩
    cases light with
    | nil =>
      exfalso
      have hgt := sum_gt_length_mul_of_gt ((j, wj) :: htail) avg (List.cons_ne_nil _ _)
        hinv.heavy_gt
      have hbal : (((j, wj) :: htail).map Prod.snd).sum =
          (((j, wj) :: htail).length : ℝ) * avg := by
        simpa using hinv.balance
      linarith
    | cons p ltail =>
      rcases p with ⟨i, wi⟩
      rw [voseLoop]
      have hwi := hinv.light_bounds (i, wi) (by simp)
      have hwj := hinv.heavy_gt (j, wj) (by simp)
      have hnd := hinv.nodup_keys
      simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_append,
        List.mem_cons] at hnd
      have hij : i ≠ j := fun h ↦ hnd.1 (Or.inr (Or.inl h))
      have hi_not_ltail : i ∉ ltail.map Prod.fst := fun h ↦ hnd.1 (Or.inl h)
      have hi_not_htail : i ∉ htail.map Prod.fst := fun h ↦ hnd.1 (Or.inr (Or.inr h))
      have hnd_lt_ht : (ltail.map Prod.fst ++ j :: htail.map Prod.fst).Nodup := hnd.2
      have hj_not_ltail : j ∉ ltail.map Prod.fst := by
        rw [List.nodup_append] at hnd_lt_ht
        intro hmem
        exact hnd_lt_ht.2.2 j hmem j (by simp) rfl
      have hj_not_htail : j ∉ htail.map Prod.fst := by
        rw [List.nodup_append] at hnd_lt_ht
        exact (List.nodup_cons.mp hnd_lt_ht.2.1).1
      have hi_not_filled : i ∉ filled := fun h ↦ (hinv.disj_filled i h).1 (by simp)
      have hj_not_filled : j ∉ filled := fun h ↦ (hinv.disj_filled j h).2 (by simp)
      let T' : AliasTable N :=
        ⟨Function.update T.weight i wi, Function.update T.aliasIdx i j⟩
      let wj' : ℝ := wj - (avg - wi)
      have hwj'_pos : 0 < wj' := by dsimp [wj']; linarith
      have hcons_step : ∀ x : Fin N,
          (if x ∈ insert i filled then T'.weight x else 0) +
          (∑ k ∈ (insert i filled).filter (fun k ↦ T'.aliasIdx k = x), (avg - T'.weight k)) +
          ((if j = x then wj' else 0) + listWeight ltail x + listWeight htail x) = w x := by
        intro x
        have hc := hinv.conservation x
        rw [listWeight_append, listWeight_cons, listWeight_cons] at hc
        have hsum_rest :
            ∑ k ∈ filled.filter (fun k ↦ T'.aliasIdx k = x), (avg - T'.weight k) =
            ∑ k ∈ filled.filter (fun k ↦ T.aliasIdx k = x), (avg - T.weight k) := by
          refine Finset.sum_congr ?_ fun k hk ↦ ?_
          · ext k
            simp only [Finset.mem_filter]
            refine and_congr_right fun hkf ↦ ?_
            have hne : k ≠ i := fun h ↦ hi_not_filled (h ▸ hkf)
            simp [T', hne]
          · have hne : k ≠ i := fun h ↦ hi_not_filled (h ▸ (Finset.mem_filter.mp hk).1)
            simp [T', hne]
        rw [Finset.filter_insert]
        by_cases hxi : x = i
        · subst hxi
          have hji : j ≠ x := Ne.symm hij
          simp only [T', Function.update_self, hji, ↓reduceIte, hsum_rest, Finset.mem_insert_self,
            zero_add]
          simp only [hi_not_filled, ↓reduceIte, zero_add, hji] at hc
          linarith
        · by_cases hxj : x = j
          · subst hxj
            have hcond : T'.aliasIdx i = x := by simp [T']
            simp only [hcond, ↓reduceIte]
            rw [Finset.sum_insert (by simp [hi_not_filled]), hsum_rest]
            simp only [Finset.mem_insert, hxi, false_or, hj_not_filled, ↓reduceIte, T',
              Function.update_self, zero_add]
            have hne_ix : i ≠ x := Ne.symm hxi
            simp only [hj_not_filled, ↓reduceIte, zero_add, hne_ix] at hc
            dsimp only [wj']
            linarith
          · have hcond : ¬ T'.aliasIdx i = x := by simp [T', Ne.symm hxj]
            simp only [hcond, ↓reduceIte, hsum_rest]
            have hne_ix : i ≠ x := Ne.symm hxi
            have hne_jx : j ≠ x := Ne.symm hxj
            simp only [Finset.mem_insert, hxi, false_or, T', Function.update_of_ne hxi, hne_jx,
              ↓reduceIte, zero_add]
            simp only [hne_ix, hne_jx, ↓reduceIte, zero_add] at hc
            linarith
      have hbal_orig : wi + ((ltail.map Prod.snd).sum + (wj + (htail.map Prod.snd).sum)) =
          ((ltail.length + 1 + (htail.length + 1) : ℕ) : ℝ) * avg := by
        simpa [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.length_cons]
          using hinv.balance
      have hfilled_bounds' : ∀ x ∈ insert i filled, 0 ≤ T'.weight x ∧ T'.weight x ≤ avg := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · simpa [T'] using hwi
        · have hne : x ≠ i := fun h ↦ hi_not_filled (h ▸ hx')
          simpa [T', hne] using hinv.filled_bounds x hx'
      split_ifs with hle
      · have hinv' : VoseInv w avg ((j, wj') :: ltail) htail (insert i filled) T' := by
          refine ⟨?_, ?_, ?_, ?_, ?_, hfilled_bounds', ?_, ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hwj'_pos.le, hle⟩
            · exact hinv.light_bounds r (by simp [hr'])
          · intro r hr; exact hinv.heavy_gt r (by simp [hr])
          · rw [List.map_cons, List.cons_append, List.nodup_cons]
            refine ⟨?_, ?_⟩
            · rw [List.mem_append]; push Not; exact ⟨hj_not_ltail, hj_not_htail⟩
            · rw [List.nodup_append] at hnd_lt_ht ⊢
              exact ⟨hnd_lt_ht.1, (List.nodup_cons.mp hnd_lt_ht.2.1).2,
                fun a ha b hb ↦ hnd_lt_ht.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · simp only [List.map_cons, List.mem_cons, not_or]
              exact ⟨⟨hij, hi_not_ltail⟩, hi_not_htail⟩
            · have hxj : x ≠ j := fun h ↦ hj_not_filled (h ▸ hx')
              refine ⟨?_, fun h ↦ (hinv.disj_filled x hx').2 (by simp [h])⟩
              simp only [List.map_cons, List.mem_cons, not_or]
              exact ⟨hxj, fun h ↦ (hinv.disj_filled x hx').1 (by simp [h])⟩
          · intro x
            rcases hinv.cover x with hx | hx | hx
            · exact Or.inl (Finset.mem_insert_of_mem hx)
            · simp only [List.map_cons, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact Or.inl (Finset.mem_insert_self x filled)
              · exact Or.inr (Or.inl (by simp [hx']))
            · simp only [List.map_cons, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr hx')
          · intro x
            have hc' := hcons_step x
            rw [listWeight_append, listWeight_cons]
            linarith
          · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
              List.length_cons]
            push_cast at hbal_orig ⊢
            dsimp only [wj']
            linarith
        exact voseLoop_preserves w avg havg ((j, wj') :: ltail) htail (insert i filled) T' hinv'
      · have hinv' : VoseInv w avg ltail ((j, wj') :: htail) (insert i filled) T' := by
          refine ⟨?_, ?_, ?_, ?_, ?_, hfilled_bounds', ?_, ?_⟩
          · intro r hr; exact hinv.light_bounds r (by simp [hr])
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact lt_of_not_ge hle
            · exact hinv.heavy_gt r (by simp [hr'])
          · simpa using hnd_lt_ht
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · refine ⟨hi_not_ltail, ?_⟩
              simp only [List.map_cons, List.mem_cons, not_or]
              exact ⟨hij, hi_not_htail⟩
            · have hxj : x ≠ j := fun h ↦ hj_not_filled (h ▸ hx')
              refine ⟨fun h ↦ (hinv.disj_filled x hx').1 (by simp [h]), ?_⟩
              simp only [List.map_cons, List.mem_cons, not_or]
              exact ⟨hxj, fun h ↦ (hinv.disj_filled x hx').2 (by simp [h])⟩
          · intro x
            rcases hinv.cover x with hx | hx | hx
            · exact Or.inl (Finset.mem_insert_of_mem hx)
            · simp only [List.map_cons, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact Or.inl (Finset.mem_insert_self x filled)
              · exact Or.inr (Or.inl hx')
            · exact Or.inr (Or.inr hx)
          · intro x
            have hc' := hcons_step x
            rw [listWeight_append, listWeight_cons]
            linarith
          · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
              List.length_cons]
            push_cast at hbal_orig ⊢
            dsimp only [wj']
            linarith
        exact voseLoop_preserves w avg havg ltail ((j, wj') :: htail) (insert i filled) T' hinv'
termination_by light.length + heavy.length

/-- Vose's construction loop runs in at most `light.length + heavy.length` iterations (`O(N)`). -/
theorem voseLoopSteps_le {N : ℕ} (avg : ℝ) (light heavy : List (Fin N × ℝ)) :
    voseLoopSteps avg light heavy ≤ light.length + heavy.length := by
  cases heavy with
  | nil =>
    cases light with
    | nil => simp [voseLoopSteps]
    | cons p ltail =>
      rw [voseLoopSteps]
      have ih := voseLoopSteps_le avg ltail []
      simp only [List.length_cons, List.length_nil, add_zero] at ih ⊢
      omega
  | cons q htail =>
    rcases q with ⟨j, wj⟩
    cases light with
    | nil => simp [voseLoopSteps]
    | cons p ltail =>
      rcases p with ⟨i, wi⟩
      rw [voseLoopSteps]
      split_ifs
      · have ih := voseLoopSteps_le avg ((j, wj - (avg - wi)) :: ltail) htail
        simp only [List.length_cons] at ih ⊢
        omega
      · have ih := voseLoopSteps_le avg ltail ((j, wj - (avg - wi)) :: htail)
        simp only [List.length_cons] at ih ⊢
        omega
termination_by light.length + heavy.length

private theorem mem_initLight_iff {N : ℕ} {w : Fin N → ℝ} {p : Fin N × ℝ} :
    p ∈ initLight w ↔ w p.1 ≤ avgWeight w ∧ p.2 = w p.1 := by
  unfold initLight
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hle
    cases hi; exact ⟨hle, rfl⟩
  · rintro ⟨hle, heq⟩
    refine ⟨p.1, ?_⟩
    simp only [hle, ↓reduceIte, Option.some.injEq]
    exact Prod.ext rfl heq.symm

private theorem mem_initHeavy_iff {N : ℕ} {w : Fin N → ℝ} {p : Fin N × ℝ} :
    p ∈ initHeavy w ↔ avgWeight w < w p.1 ∧ p.2 = w p.1 := by
  unfold initHeavy
  simp only [List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split_ifs at hi with hgt
    cases hi; exact ⟨hgt, rfl⟩
  · rintro ⟨hgt, heq⟩
    refine ⟨p.1, ?_⟩
    simp only [hgt, ↓reduceIte, Option.some.injEq]
    exact Prod.ext rfl heq.symm

private theorem initLight_map_fst {N : ℕ} (w : Fin N → ℝ) :
    (initLight w).map Prod.fst = (List.finRange N).filter (fun i ↦ decide (w i ≤ avgWeight w)) := by
  unfold initLight
  induction (List.finRange N) with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases h : w a ≤ avgWeight w
    · simp [h, ih]
    · simp [h, ih]

private theorem initHeavy_map_fst {N : ℕ} (w : Fin N → ℝ) :
    (initHeavy w).map Prod.fst = (List.finRange N).filter (fun i ↦ decide (avgWeight w < w i)) := by
  unfold initHeavy
  induction (List.finRange N) with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.filter_cons]
    by_cases h : avgWeight w < w a
    · simp [h, ih]
    · simp [h, ih]

private theorem initLight_heavy_length {N : ℕ} (w : Fin N → ℝ) :
    (initLight w).length + (initHeavy w).length = N := by
  have h1 : (initLight w).length = ((initLight w).map Prod.fst).length := by simp
  have h2 : (initHeavy w).length = ((initHeavy w).map Prod.fst).length := by simp
  rw [h1, h2, initLight_map_fst, initHeavy_map_fst]
  have hcompl : ∀ i : Fin N, decide (avgWeight w < w i) = !decide (w i ≤ avgWeight w) := by
    intro i; by_cases h : w i ≤ avgWeight w
    · simp [h, not_lt.mpr h]
    · simp [h, lt_of_not_ge h]
  simp_rw [hcompl]
  have hlen : ∀ (l : List (Fin N)) (p : Fin N → Bool),
      (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
    intro l p
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega
  rw [hlen, List.length_finRange]

private theorem init_sum_filterMap {N : ℕ} (w : Fin N → ℝ) (f : Fin N → ℝ)
    (l : List (Fin N)) :
    (((l.filterMap fun i ↦ if w i ≤ avgWeight w then some (i, w i) else none).map
        (fun p ↦ f p.1 * p.2)).sum) +
    (((l.filterMap fun i ↦ if avgWeight w < w i then some (i, w i) else none).map
        (fun p ↦ f p.1 * p.2)).sum) =
    (l.map fun i ↦ f i * w i).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    by_cases h : w a ≤ avgWeight w
    · have h' : ¬ avgWeight w < w a := not_lt.mpr h
      simp only [h, h', ↓reduceIte, List.map_cons, List.sum_cons]
      linarith
    · have h' : avgWeight w < w a := lt_of_not_ge h
      simp only [h, h', ↓reduceIte, List.map_cons, List.sum_cons]
      linarith

/-- Vose's construction terminates in at most `N` iterations (`O(N)` work, `main.tex:121`). -/
theorem voseConstruct_steps_le {N : ℕ} (w : Fin N → ℝ) :
    voseLoopSteps (avgWeight w) (initLight w) (initHeavy w) ≤ N := by
  calc voseLoopSteps (avgWeight w) (initLight w) (initHeavy w)
      ≤ (initLight w).length + (initHeavy w).length := voseLoopSteps_le _ _ _
    _ = N := initLight_heavy_length w

/-- Vose's construction produces a valid alias table for every nonnegative weight vector on
`Fin N` with `N ≥ 1` (`main.tex:121`). -/
theorem voseConstruct_valid {N : ℕ} [NeZero N] {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (voseConstruct w).IsValidFor w := by
  unfold voseConstruct
  refine voseLoop_preserves w (avgWeight w) rfl (initLight w) (initHeavy w) ∅ ⟨fun _ ↦ 0, id⟩ ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_initLight_iff.mp hp with ⟨hle, heq⟩
    rw [heq]; exact ⟨hw p.1, hle⟩
  · intro p hp
    rcases mem_initHeavy_iff.mp hp with ⟨hgt, heq⟩
    rw [heq]; exact hgt
  · rw [initLight_map_fst, initHeavy_map_fst, List.nodup_append]
    refine ⟨(List.nodup_finRange N).filter _, (List.nodup_finRange N).filter _, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
    linarith
  · intro x hx; simp at hx
  · intro x
    rw [initLight_map_fst, initHeavy_map_fst]
    by_cases h : w x ≤ avgWeight w
    · exact Or.inr (Or.inl (by simp [h]))
    · exact Or.inr (Or.inr (by simp [lt_of_not_ge h]))
  · intro i hi; simp at hi
  · intro x
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.filter_empty, Finset.sum_empty, add_zero,
      zero_add, listWeight_append]
    have hstep := init_sum_filterMap w (fun i ↦ if i = x then (1 : ℝ) else 0) (List.finRange N)
    have hl : listWeight (initLight w) x =
        ((initLight w).map fun p ↦ (if p.1 = x then (1 : ℝ) else 0) * p.2).sum := by
      unfold listWeight; congr 1; refine List.map_congr_left fun p _ ↦ ?_; split_ifs <;> simp
    have hh : listWeight (initHeavy w) x =
        ((initHeavy w).map fun p ↦ (if p.1 = x then (1 : ℝ) else 0) * p.2).sum := by
      unfold listWeight; congr 1; refine List.map_congr_left fun p _ ↦ ?_; split_ifs <;> simp
    rw [hl, hh]
    unfold initLight initHeavy
    rw [hstep]
    have hfin : ((List.finRange N).map fun i ↦ (if i = x then (1 : ℝ) else 0) * w i).sum =
        ∑ i : Fin N, (if i = x then (1 : ℝ) else 0) * w i := by
      rw [← Fin.sum_univ_def]
    rw [hfin]
    simp
  · rw [List.map_append, List.sum_append, initLight_heavy_length, mul_avgWeight]
    have hstep := init_sum_filterMap w (fun _ ↦ (1 : ℝ)) (List.finRange N)
    simp only [one_mul] at hstep
    unfold initLight initHeavy totalWeight
    rw [hstep, ← Fin.sum_univ_def]

/-- Every discrete probability distribution on `Fin N` (`N ≥ 1`) admits a valid alias table
(`main.tex:110`: "It is possible to construct an alias table for every discrete distribution."). -/
theorem exists_aliasTable {N : ℕ} [NeZero N] (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ T : AliasTable N, T.IsValidFor w :=
  ⟨voseConstruct w, voseConstruct_valid hw⟩

/-- Sampling from Vose's constructed alias table yields the exact weighted distribution
(`main.tex:110`, `121`). -/
theorem walkerSamplePMF_voseConstruct {N : ℕ} [NeZero N] (w : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : 0 < totalWeight w) :
    (voseConstruct w).walkerSamplePMF (avgWeight w) = weightedPMF w hw hW :=
  AliasTable.walkerSamplePMF_eq_weightedPMF hw hW (voseConstruct_valid hw)

/-! ### Non-degenerate joint-hypothesis witness -/

/-- Non-degenerate 3-item weighted distribution `[1, 2, 6]` with distinct light and heavy items
witnessing Vose's construction and both discrete and continuous Walker sampling. -/
theorem aliasTable_nonvacuity_witness :
    let w : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 6
    (∀ i, 0 ≤ w i) ∧ 0 < totalWeight w ∧
      (voseConstruct w).IsValidFor w ∧
      ∃ T : AliasTable 3, T.IsValidFor w ∧
        T.weight 0 = 1 ∧ T.aliasIdx 0 = 2 ∧
        T.weight 1 = 2 ∧ T.aliasIdx 1 = 2 ∧
        T.weight 2 = 3 ∧ T.aliasIdx 2 = 2 := by
  intro w
  have hw : ∀ i, 0 ≤ w i := by intro i; fin_cases i <;> norm_num [w]
  have hW : totalWeight w = 9 := by
    simp only [totalWeight, Fin.sum_univ_three, w]
    norm_num
  have hWpos : 0 < totalWeight w := by linarith
  have havg : avgWeight w = 3 := by simp only [avgWeight, hW]; norm_num
  let T : AliasTable 3 :=
    ⟨fun i ↦ match i with | 0 => 1 | 1 => 2 | 2 => 3, fun _ ↦ 2⟩
  refine ⟨hw, hWpos, voseConstruct_valid hw, T, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun i ↦ by fin_cases i <;> norm_num [T, havg], fun j ↦ ?_⟩
  rw [Finset.sum_filter]
  fin_cases j
  · simp [T, w]
  · simp [T, w]
  · simp [T, havg, Fin.sum_univ_three, w]; norm_num

end Papers.arxiv_2106_12270
