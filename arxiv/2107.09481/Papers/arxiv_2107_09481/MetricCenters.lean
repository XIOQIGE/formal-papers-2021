module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Fedor V. Fomin, Petr
   A. Golovach, Nidhi Purohit, Kirill Simonov, "FPT Approximation for Fair Minimum-Load
   Clustering", arXiv:2107.09481, https://arxiv.org/abs/2107.09481. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.IID
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2107_09481.Defs

import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric Center List Sampling (Theorem `thm:metric_centers`)

Formalizes the shared randomized branching-list probability engine, the minimum-load
deduction from per-cluster additive-multiplicative bounds (`main.tex:708–710, 724–726`),
and a self-contained proof of Theorem `thm:metric_centers` (`main.tex:716–727`,
adapting Goyal–Jaiswal–Kumar's $D$-sampling algorithm [GoyalJK20] to minimum-load
clustering) together with its distinct-center strengthening used by Theorem `thm:fpt_approx`.

## Main definitions

* `weightedFinsetPMF`: discrete sampling proportional to nonnegative weights on a `Finset`.
* `extendListPMF`, `iteratedBranchListPMF`: generic depth-`k` randomized candidate-list
  branching construction over `PMF`.
* `pointSetDist`, `nearestFacility`, `kNearestFacilities`: distance to a center set and
  the `k` nearest facilities in `F`.
* `metricCenterListPMF`: the randomized $(k/\epsilon)^{O(k)}$-size candidate list algorithm
  for general metric spaces (`thm:metric_centers`).

## Main results

* `toOuterMeasure_iid_forall_not_mem` and `toOuterMeasure_iid_miss_toReal_le_of_ceil`:
  exponential failure bound for repeated independent sampling.
* `iteratedBranchListPMF_length_le` and `iteratedBranchListPMF_failure_le`:
  list-size bound $M^k$ and $k$-step sequential union bound.
* `minLoad_approx_of_propertyI`: Bandyapadhyay et al.'s minimum-load deduction
  (`main.tex:708–710, 724–726`).
* `metricCenterListPMF_length_le` and `metricCenterListPMF_length_asymptotic`:
  candidate list size bound $(k / \epsilon)^{O(k)}$.
* `metricCenterListPMF_spec` (Theorem `thm:metric_centers`, `main.tex:716–727`):
  with probability $\ge 1/2$, the list contains a $k$-tuple of centers in $F$ satisfying
  Property-I and achieving $(3 + \epsilon) \max_i \mathrm{cost}(P_i^*)$.
* `metricCenterListPMF_distinct_spec`: distinct-center strengthening yielding an injective
  $k$-tuple of centers in $F$ whenever the optimal centers are distinct.
* `not_metric_centers_distinct_of_repeated_opt`: concrete witness documenting why arbitrary
  partitions with repeated optimal centers require $k$-tuples rather than distinct $k$-sets.
-/

public section

namespace Papers.arxiv_2107_09481

open scoped ENNReal
open Cslib.Probability.PMF

section RandomizedSamplingEngine

variable {α : Type*}

/-- Discrete probability distribution on a nonempty `Finset` `P` proportional to nonnegative
weights `w : α → ℝ` (falling back to the uniform distribution on `P` if `∑ x ∈ P, w x ≤ 0`). -/
noncomputable def weightedFinsetPMF (P : Finset α) (hP : P.Nonempty) (w : α → ℝ)
    (hw : ∀ x ∈ P, 0 ≤ w x) : PMF α := by
  classical
  exact if hW : 0 < ∑ x ∈ P, w x then
    PMF.ofFinset (fun x ↦ if x ∈ P then ENNReal.ofReal (w x / ∑ y ∈ P, w y) else 0) P
      (by
        classical
        calc (∑ x ∈ P, if x ∈ P then ENNReal.ofReal (w x / ∑ y ∈ P, w y) else 0)
            = ∑ x ∈ P, ENNReal.ofReal (w x / ∑ y ∈ P, w y) :=
              Finset.sum_congr rfl fun x hx ↦ by simp [hx]
          _ = ENNReal.ofReal (∑ x ∈ P, w x / ∑ y ∈ P, w y) :=
              (ENNReal.ofReal_sum_of_nonneg fun x hx ↦ div_nonneg (hw x hx) hW.le).symm
          _ = ENNReal.ofReal ((∑ x ∈ P, w x) / ∑ y ∈ P, w y) := by rw [← Finset.sum_div]
          _ = 1 := by rw [div_self hW.ne', ENNReal.ofReal_one])
      (fun x hx ↦ by simp [hx])
  else
    uniformOfFinset P hP

/-- Pointwise mass formula for `weightedFinsetPMF` when the total weight is positive. -/
theorem weightedFinsetPMF_apply_of_pos {P : Finset α} {hP : P.Nonempty} {w : α → ℝ}
    {hw : ∀ x ∈ P, 0 ≤ w x} (hW : 0 < ∑ x ∈ P, w x) (x : α) [Decidable (x ∈ P)] :
    weightedFinsetPMF P hP w hw x =
      if x ∈ P then ENNReal.ofReal (w x / ∑ y ∈ P, w y) else 0 := by
  unfold weightedFinsetPMF
  simp only [hW, ↓reduceDIte, PMF.ofFinset_apply]
  by_cases hx : x ∈ P <;> simp [hx]

/-- When total weight `W = ∑ x ∈ P, w x > 0`, the probability of event `E` under
`weightedFinsetPMF` equals `(∑ x ∈ P.filter (· ∈ E), w x) / W`. -/
theorem toOuterMeasure_weightedFinsetPMF_toReal {P : Finset α} {hP : P.Nonempty} {w : α → ℝ}
    {hw : ∀ x ∈ P, 0 ≤ w x} (hW : 0 < ∑ x ∈ P, w x) (E : Set α) [DecidablePred (· ∈ E)] :
    ((weightedFinsetPMF P hP w hw).toOuterMeasure E).toReal =
      (∑ x ∈ P.filter (· ∈ E), w x) / ∑ x ∈ P, w x := by
  classical
  rw [PMF.toOuterMeasure_apply]
  have htsum : ∑' x : α, E.indicator (weightedFinsetPMF P hP w hw) x =
      ∑ x ∈ P.filter (· ∈ E), ENNReal.ofReal (w x / ∑ y ∈ P, w y) := by
    rw [tsum_eq_sum (s := P.filter (· ∈ E))]
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp only [Finset.mem_filter] at hx
      rw [Set.indicator_of_mem hx.2, weightedFinsetPMF_apply_of_pos hW x]
      simp [hx.1]
    · intro x hx
      simp only [Finset.mem_filter, not_and] at hx
      by_cases hxP : x ∈ P
      · simp [Set.indicator_of_notMem (hx hxP)]
      · by_cases hxE : x ∈ E
        · rw [Set.indicator_of_mem hxE, weightedFinsetPMF_apply_of_pos hW x]
          simp [hxP]
        · simp [Set.indicator_of_notMem hxE]
  rw [htsum, ← ENNReal.ofReal_sum_of_nonneg
      (fun x hx ↦ div_nonneg (hw x (Finset.mem_filter.mp hx).1) hW.le),
    ← Finset.sum_div, ENNReal.toReal_ofReal]
  exact div_nonneg (Finset.sum_nonneg fun x hx ↦ hw x (Finset.mem_filter.mp hx).1) hW.le

/-- Exact miss probability for `b` independent draws from `μ` missing event `E`. -/
theorem toOuterMeasure_iid_forall_not_mem (μ : PMF α) (E : Set α) :
    ∀ b : ℕ, (iid μ b).toOuterMeasure {v : Fin b → α | ∀ i : Fin b, v i ∉ E} =
      (μ.toOuterMeasure Eᶜ) ^ b
  | 0 => by
    have hset : {v : Fin 0 → α | ∀ i : Fin 0, v i ∉ E} = Set.univ := by
      ext v; simp
    rw [hset, iid, pow_zero, PMF.toOuterMeasure_pure_apply]
    simp
  | b + 1 => by
    classical
    have hbind : iid μ (b + 1) = μ.bind fun a ↦ (iid μ b).map (Fin.cons a) := rfl
    rw [hbind, PMF.toOuterMeasure_bind_apply, pow_succ']
    have hinner : ∀ a : α,
        ((iid μ b).map (Fin.cons a)).toOuterMeasure {v : Fin (b + 1) → α | ∀ i, v i ∉ E} =
        if a ∈ Eᶜ then (μ.toOuterMeasure Eᶜ) ^ b else 0 := by
      intro a
      rw [PMF.toOuterMeasure_map_apply]
      by_cases ha : a ∈ Eᶜ
      · simp only [ha, ↓reduceIte]
        have hpre : (Fin.cons a ⁻¹' {v : Fin (b + 1) → α | ∀ i, v i ∉ E}) =
            {w : Fin b → α | ∀ j : Fin b, w j ∉ E} := by
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero,
            Fin.cons_succ]
          exact and_iff_right ha
        rw [hpre, toOuterMeasure_iid_forall_not_mem μ E b]
      · simp only [ha, ↓reduceIte]
        have hpre : (Fin.cons a ⁻¹' {v : Fin (b + 1) → α | ∀ i, v i ∉ E}) = ∅ := by
          ext w
          simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hall
          exact ha (hall 0)
        rw [hpre]
        simp
    simp_rw [hinner]
    have hrew : (fun a : α ↦ μ a * if a ∈ Eᶜ then (μ.toOuterMeasure Eᶜ) ^ b else 0) =
        fun a : α ↦ (Eᶜ).indicator μ a * (μ.toOuterMeasure Eᶜ) ^ b := by
      ext a
      by_cases ha : a ∈ Eᶜ <;> simp [Set.indicator, ha]
    rw [hrew, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]

/-- Exponential miss-probability bound for `b` independent draws: if each draw hits `E` with
probability at least `p`, then missing `E` in all `b` draws has probability at most
`exp (-p * b)`. -/
theorem toOuterMeasure_iid_miss_toReal_le_exp (μ : PMF α) (E : Set α) {p : ℝ}
    (hp : p ≤ (μ.toOuterMeasure E).toReal) (b : ℕ) :
    ((iid μ b).toOuterMeasure {v : Fin b → α | ∀ i : Fin b, v i ∉ E}).toReal ≤
      Real.exp (-p * (b : ℝ)) := by
  rw [toOuterMeasure_iid_forall_not_mem, ENNReal.toReal_pow]
  have hcompl : (μ.toOuterMeasure Eᶜ).toReal = 1 - (μ.toOuterMeasure E).toReal := by
    have hadd := toOuterMeasure_toReal_add_compl μ E
    linarith
  have h1p : (μ.toOuterMeasure Eᶜ).toReal ≤ 1 - p := by linarith
  have hnn : 0 ≤ (μ.toOuterMeasure Eᶜ).toReal := ENNReal.toReal_nonneg
  have hexp : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have hpow : ((μ.toOuterMeasure Eᶜ).toReal) ^ b ≤ (Real.exp (-p)) ^ b :=
    pow_le_pow_left₀ hnn (le_trans h1p hexp) b
  rw [← Real.exp_nat_mul] at hpow
  simpa [mul_comm] using hpow

/-- Ceiling-threshold corollary: if `0 < p`, `0 < δ`, and `⌈(1 / p) * log (1 / δ)⌉₊ ≤ b`,
then `b` independent draws miss `E` with probability at most `δ`. -/
theorem toOuterMeasure_iid_miss_toReal_le_of_ceil (μ : PMF α) (E : Set α) {p δ : ℝ}
    (hp0 : 0 < p) (hp : p ≤ (μ.toOuterMeasure E).toReal) (hδ0 : 0 < δ) {b : ℕ}
    (hb : ⌈(1 / p) * Real.log (1 / δ)⌉₊ ≤ b) :
    ((iid μ b).toOuterMeasure {v : Fin b → α | ∀ i : Fin b, v i ∉ E}).toReal ≤ δ := by
  have h1 := toOuterMeasure_iid_miss_toReal_le_exp μ E hp b
  have hb_real : (1 / p) * Real.log (1 / δ) ≤ (b : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hb)
  have hmul : Real.log (1 / δ) ≤ p * (b : ℝ) := by
    have := mul_le_mul_of_nonneg_left hb_real hp0.le
    rwa [← mul_assoc, mul_one_div_cancel hp0.ne', one_mul] at this
  have hneg : -p * (b : ℝ) ≤ Real.log δ := by
    have hlog : Real.log (1 / δ) = -Real.log δ := by
      rw [one_div, Real.log_inv]
    linarith
  calc ((iid μ b).toOuterMeasure {v : Fin b → α | ∀ i : Fin b, v i ∉ E}).toReal
      ≤ Real.exp (-p * (b : ℝ)) := h1
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr hneg
    _ = δ := Real.exp_log hδ0

/-- One branching step extending every `j`-tuple `c ∈ L` by a random candidate list `step c`. -/
noncomputable def extendListPMF {j : ℕ} (step : (Fin j → α) → PMF (List α)) :
    List (Fin j → α) → PMF (List (Fin (j + 1) → α))
  | [] => PMF.pure []
  | c :: rest =>
    (step c).bind fun cands ↦
      (extendListPMF step rest).map fun tail ↦
        (cands.map (Fin.snoc c)) ++ tail

/-- Length bound for `extendListPMF`: if every step produces at most `M` candidates, then
`extendListPMF` multiplies the list length by at most `M`. -/
theorem extendListPMF_length_le {j M : ℕ} {step : (Fin j → α) → PMF (List α)}
    (hstep : ∀ c, ∀ cands ∈ (step c).support, cands.length ≤ M) :
    ∀ L : List (Fin j → α), ∀ L' ∈ (extendListPMF step L).support, L'.length ≤ L.length * M
  | [], L', hL' => by
    simp only [extendListPMF, PMF.support_pure, Set.mem_singleton_iff] at hL'
    subst hL'
    simp
  | c :: rest, L', hL' => by
    simp only [extendListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hL'
    rcases hL' with ⟨cands, hcands, tail, htail, rfl⟩
    have h1 := hstep c cands hcands
    have h2 := extendListPMF_length_le hstep rest tail htail
    simp only [List.length_append, List.length_map, List.length_cons]
    have hmul : (rest.length + 1) * M = M + rest.length * M := by ring
    omega

/-- Conditional survival bound for `extendListPMF`: if `c ∈ L` and `step c` fails to produce a
`Good` extension with probability at most `δ`, then `extendListPMF step L` fails to contain a
`Good` extension of any element with probability at most `δ`. -/
theorem extendListPMF_failure_le {j : ℕ} {step : (Fin j → α) → PMF (List α)}
    {GoodNext : (Fin (j + 1) → α) → Prop} {δ : ℝ≥0∞} :
    ∀ {L : List (Fin j → α)} {c : Fin j → α}, c ∈ L →
      (step c).toOuterMeasure {cands | ∀ x ∈ cands, ¬ GoodNext (Fin.snoc c x)} ≤ δ →
      (extendListPMF step L).toOuterMeasure {L' | ∀ c' ∈ L', ¬ GoodNext c'} ≤ δ
  | [], _, hc, _ => by cases hc
  | a :: rest, c, hc, hδ => by
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hrest
    · unfold extendListPMF
      rw [PMF.toOuterMeasure_bind_apply]
      calc ∑' cands, step c cands *
            ((extendListPMF step rest).map fun tail ↦ cands.map (Fin.snoc c) ++ tail).toOuterMeasure
              {L' | ∀ c' ∈ L', ¬ GoodNext c'}
          ≤ ∑' cands,
              {cands | ∀ x ∈ cands, ¬ GoodNext (Fin.snoc c x)}.indicator (step c) cands := by
            refine tsum_le_tsum fun cands ↦ ?_
            by_cases hbad : ∀ x ∈ cands, ¬ GoodNext (Fin.snoc c x)
            · have hmem : cands ∈ {cands | ∀ x ∈ cands, ¬ GoodNext (Fin.snoc c x)} := hbad
              rw [Set.indicator_of_mem hmem]
              exact mul_le_of_le_one_right bot_le (toOuterMeasure_le_one _ _)
            · push Not at hbad
              rcases hbad with ⟨x, hx, hgood⟩
              have hzero : ((extendListPMF step rest).map fun tail ↦
                  cands.map (Fin.snoc c) ++ tail).toOuterMeasure
                    {L' | ∀ c' ∈ L', ¬ GoodNext c'} = 0 := by
                rw [PMF.toOuterMeasure_map_apply]
                have hempty : ((fun tail ↦ cands.map (Fin.snoc c) ++ tail) ⁻¹'
                    {L' | ∀ c' ∈ L', ¬ GoodNext c'}) = ∅ := by
                  ext tail
                  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                    iff_false]
                  intro hall
                  exact hall (Fin.snoc c x) (List.mem_append_left _ (List.mem_map_of_mem hx)) hgood
                rw [hempty]
                simp
              rw [hzero, mul_zero]
              exact bot_le
        _ = (step c).toOuterMeasure {cands | ∀ x ∈ cands, ¬ GoodNext (Fin.snoc c x)} :=
            (PMF.toOuterMeasure_apply _ _).symm
        _ ≤ δ := hδ
    · unfold extendListPMF
      refine toOuterMeasure_bind_le _ _ _ fun cands ↦ ?_
      rw [PMF.toOuterMeasure_map_apply]
      have hsub : ((fun tail ↦ cands.map (Fin.snoc a) ++ tail) ⁻¹'
          {L' | ∀ c' ∈ L', ¬ GoodNext c'}) ⊆ {tail | ∀ c' ∈ tail, ¬ GoodNext c'} := by
        intro tail htail c' hc'
        exact htail c' (List.mem_append_right _ hc')
      exact le_trans ((extendListPMF step rest).toOuterMeasure.mono hsub)
        (extendListPMF_failure_le hrest hδ)

/-- Iterated `k`-step randomized branching list builder starting from `[Fin.elim0]`. -/
noncomputable def iteratedBranchListPMF (step : (j : ℕ) → (Fin j → α) → PMF (List α)) :
    (k : ℕ) → PMF (List (Fin k → α))
  | 0 => PMF.pure [Fin.elim0]
  | k + 1 => (iteratedBranchListPMF step k).bind (extendListPMF (step k))

/-- List-size bound for `iteratedBranchListPMF`: every list in the support of step `k` has
length at most `M ^ k`. -/
theorem iteratedBranchListPMF_length_le {M : ℕ}
    {step : (j : ℕ) → (Fin j → α) → PMF (List α)} :
    ∀ k : ℕ, (∀ j < k, ∀ c, ∀ cands ∈ (step j c).support, cands.length ≤ M) →
      ∀ L ∈ (iteratedBranchListPMF step k).support, L.length ≤ M ^ k
  | 0, _, L, hL => by
    simp only [iteratedBranchListPMF, PMF.support_pure, Set.mem_singleton_iff] at hL
    subst hL
    simp
  | k + 1, hstep, L', hL' => by
    simp only [iteratedBranchListPMF, PMF.mem_support_bind_iff] at hL'
    rcases hL' with ⟨L, hL, hL'⟩
    have h1 := iteratedBranchListPMF_length_le k (fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)) L hL
    have h2 := extendListPMF_length_le (hstep k (Nat.lt_succ_self k)) L L' hL'
    rw [pow_succ]
    exact le_trans h2 (Nat.mul_le_mul_right M h1)

/-- Sequential union bound for `iteratedBranchListPMF`: if `Good 0 Fin.elim0` holds and each step
`j < k` extends any `Good j` tuple to a `Good (j + 1)` tuple with failure probability at most
`δ ≥ 0`, then the final list fails to contain a `Good k` tuple with probability at most
`k * δ`. -/
theorem iteratedBranchListPMF_failure_le
    {step : (j : ℕ) → (Fin j → α) → PMF (List α)}
    {Good : (j : ℕ) → (Fin j → α) → Prop} (hGood0 : Good 0 Fin.elim0)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ k : ℕ,
      (∀ j < k, ∀ c : Fin j → α, Good j c →
        ((step j c).toOuterMeasure
          {cands | ∀ x ∈ cands, ¬ Good (j + 1) (Fin.snoc c x)}).toReal ≤ δ) →
      ((iteratedBranchListPMF step k).toOuterMeasure {L | ∀ c ∈ L, ¬ Good k c}).toReal ≤
        (k : ℝ) * δ
  | 0, _ => by
    have hzero : (iteratedBranchListPMF step 0).toOuterMeasure {L | ∀ c ∈ L, ¬ Good 0 c} = 0 := by
      rw [iteratedBranchListPMF, PMF.toOuterMeasure_pure_apply]
      simpa using hGood0
    rw [hzero]
    simp
  | k + 1, hstep => by
    unfold iteratedBranchListPMF
    set pre : Set (List (Fin k → α)) := {L | ∃ c ∈ L, Good k c}
    set fail : Set (List (Fin (k + 1) → α)) := {L' | ∀ c' ∈ L', ¬ Good (k + 1) c'}
    have hcompl : preᶜ = {L | ∀ c ∈ L, ¬ Good k c} := by
      ext L
      simp [pre]
    have hbound := toOuterMeasure_bind_failure_toReal_le
      (iteratedBranchListPMF step k) (extendListPMF (step k)) pre fail hδ fun L _ hL ↦ by
        rcases hL with ⟨c, hcL, hcGood⟩
        have hstep_enn : (step k c).toOuterMeasure
            {cands | ∀ x ∈ cands, ¬ Good (k + 1) (Fin.snoc c x)} ≤ ENNReal.ofReal δ :=
          (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hδ).mpr
            (hstep k (Nat.lt_succ_self k) c hcGood)
        have hext := extendListPMF_failure_le hcL hstep_enn
        exact (ENNReal.le_ofReal_iff_toReal_le (toOuterMeasure_ne_top _ _) hδ).mp hext
    rw [hcompl] at hbound
    have hih := iteratedBranchListPMF_failure_le hGood0 hδ k
      fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    push_cast
    linarith

end RandomizedSamplingEngine

section MinLoadDeduction

variable {X : Type*} [PseudoMetricSpace X]

/-- **Minimum-load deduction from per-cluster additive-multiplicative bounds
(`main.tex:708–710, 724–726`)**: if centers `c : Fin k → X` and permutation `π` satisfy
$\mathrm{cost}_{c_j}(O_{\pi(j)}) \le (\alpha + \epsilon/2)\,\mathrm{opt}_{\pi(j)} +
\frac{\epsilon}{2k} \sum_i \mathrm{opt}_i$ for all $j \in [k]$, then
$\mathrm{cost}_c(O) \le (\alpha + \epsilon) \max_i \mathrm{opt}_i$. -/
theorem minLoad_approx_of_propertyI {k : ℕ} (hk : 0 < k) {α_fac ε : ℝ} (hα : 0 ≤ α_fac)
    (hε : 0 ≤ ε) {c : Fin k → X} {O : Fin k → Finset X} {opt : Fin k → ℝ}
    {π : Equiv.Perm (Fin k)}
    (hprop : ∀ j : Fin k,
      clusterCost (c j) (O (π j)) ≤
        (α_fac + ε / 2) * opt (π j) + (ε / (2 * (k : ℝ))) * ∑ i : Fin k, opt i) :
    permClusteringCost c O ≤
      (α_fac + ε) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) opt := by
  set M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) opt
  have hsum_le : ∑ i : Fin k, opt i ≤ (k : ℝ) * M := by
    calc ∑ i : Fin k, opt i
        ≤ ∑ _i : Fin k, M :=
          Finset.sum_le_sum fun i _ ↦ Finset.le_sup' (f := opt) (Finset.mem_univ i)
      _ = (k : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hclust : clusteringCost c (O ∘ π) ≤ (α_fac + ε) * M := by
    rw [clusteringCost_le_iff hk]
    intro j
    have hopt_j : opt (π j) ≤ M := Finset.le_sup' (f := opt) (Finset.mem_univ (π j))
    have h1 := hprop j
    have h2 : (ε / (2 * (k : ℝ))) * ∑ i : Fin k, opt i ≤ (ε / 2) * M := by
      calc (ε / (2 * (k : ℝ))) * ∑ i : Fin k, opt i
          ≤ (ε / (2 * (k : ℝ))) * ((k : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (ε / 2) * M := by field_simp [hkpos.ne']
    have h3 : (α_fac + ε / 2) * opt (π j) ≤ (α_fac + ε / 2) * M :=
      mul_le_mul_of_nonneg_left hopt_j (by linarith)
    dsimp only [Function.comp_apply]
    linarith
  exact le_trans (permClusteringCost_le c O π) hclust

end MinLoadDeduction

section NearestFacilities

variable {X : Type*} [PseudoMetricSpace X]

/-- Distance from a point `x` to a finite set of centers `C` (defined as `0` when `C = ∅`). -/
noncomputable def pointSetDist (C : Finset X) (x : X) : ℝ :=
  if hC : C.Nonempty then C.inf' hC fun c ↦ dist x c else 0

theorem pointSetDist_nonneg (C : Finset X) (x : X) : 0 ≤ pointSetDist C x := by
  unfold pointSetDist
  split_ifs with hC
  · exact Finset.le_inf' hC _ fun c _ ↦ dist_nonneg
  · exact le_rfl

theorem pointSetDist_le {C : Finset X} {c : X} (hc : c ∈ C) (x : X) :
    pointSetDist C x ≤ dist x c := by
  unfold pointSetDist
  have hC : C.Nonempty := ⟨c, hc⟩
  simp only [hC, ↓reduceDIte]
  exact Finset.inf'_le (f := fun y ↦ dist x y) hc

theorem exists_mem_pointSetDist_eq {C : Finset X} (hC : C.Nonempty) (x : X) :
    ∃ c ∈ C, pointSetDist C x = dist x c := by
  unfold pointSetDist
  simp only [hC, ↓reduceDIte]
  obtain ⟨c, hc, hmin⟩ := Finset.exists_min_image C (fun y ↦ dist x y) hC
  refine ⟨c, hc, le_antisymm (Finset.inf'_le (f := fun y ↦ dist x y) hc) ?_⟩
  exact Finset.le_inf' hC _ hmin

theorem pointSetDist_triangle (C : Finset X) (x y : X) :
    pointSetDist C x ≤ dist x y + pointSetDist C y := by
  by_cases hC : C.Nonempty
  · obtain ⟨c, hc, hcy⟩ := exists_mem_pointSetDist_eq hC y
    rw [hcy]
    exact le_trans (pointSetDist_le hc x) (dist_triangle x y c)
  · unfold pointSetDist
    simp only [hC, ↓reduceDIte, add_zero]
    exact dist_nonneg

/-- A facility in a nonempty finite set `S` minimizing distance to `q`. -/
noncomputable def nearestFacility (S : Finset X) (hS : S.Nonempty) (q : X) : X :=
  Classical.choose (Finset.exists_min_image S (fun f ↦ dist q f) hS)

theorem nearestFacility_mem (S : Finset X) (hS : S.Nonempty) (q : X) :
    nearestFacility S hS q ∈ S :=
  (Classical.choose_spec (Finset.exists_min_image S (fun f ↦ dist q f) hS)).1

theorem nearestFacility_le (S : Finset X) (hS : S.Nonempty) (q : X) :
    ∀ f ∈ S, dist q (nearestFacility S hS q) ≤ dist q f :=
  (Classical.choose_spec (Finset.exists_min_image S (fun f ↦ dist q f) hS)).2

/-- Iteratively collects up to `m` nearest facilities in `F` to an anchor point `q`. -/
noncomputable def kNearestFacilities [DecidableEq X] (F : Finset X) : ℕ → X → Finset X
  | 0, _ => ∅
  | m + 1, q =>
    let prev := kNearestFacilities F m q
    if h : (F \ prev).Nonempty then
      insert (nearestFacility (F \ prev) h q) prev
    else
      prev

theorem kNearestFacilities_subset [DecidableEq X] (F : Finset X) :
    ∀ (m : ℕ) (q : X), kNearestFacilities F m q ⊆ F
  | 0, _ => Finset.empty_subset F
  | m + 1, q => by
    unfold kNearestFacilities
    dsimp only
    split_ifs with h
    · intro x hx
      simp only [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact (Finset.mem_sdiff.mp (nearestFacility_mem _ h q)).1
      · exact kNearestFacilities_subset F m q hx
    · exact kNearestFacilities_subset F m q

theorem kNearestFacilities_card [DecidableEq X] (F : Finset X) :
    ∀ (m : ℕ) (q : X), (kNearestFacilities F m q).card = min m F.card
  | 0, _ => by simp [kNearestFacilities]
  | m + 1, q => by
    have hsub := kNearestFacilities_subset F m q
    have hcard := kNearestFacilities_card F m q
    unfold kNearestFacilities
    dsimp only
    split_ifs with h
    · have hmem := nearestFacility_mem (F \ kNearestFacilities F m q) h q
      have hnot : nearestFacility (F \ kNearestFacilities F m q) h q ∉
          kNearestFacilities F m q := (Finset.mem_sdiff.mp hmem).2
      rw [Finset.card_insert_of_notMem hnot, hcard]
      have hlt : (kNearestFacilities F m q).card < F.card := by
        obtain ⟨y, hy⟩ := h
        have hyF : y ∈ F := (Finset.mem_sdiff.mp hy).1
        have hyP : y ∉ kNearestFacilities F m q := (Finset.mem_sdiff.mp hy).2
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hsub, fun heq ↦ hyP (heq.symm ▸ hyF)⟩)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      have heq : kNearestFacilities F m q = F := Finset.Subset.antisymm hsub h
      have hFcard : F.card = min m F.card := by rw [← hcard, heq]
      omega

theorem kNearestFacilities_mem_or_le [DecidableEq X] (F : Finset X) :
    ∀ (m : ℕ) (q : X), ∀ f ∈ F,
      f ∈ kNearestFacilities F m q ∨
        ∀ c ∈ kNearestFacilities F m q, dist q c ≤ dist q f
  | 0, _, _, _ => Or.inr fun _ hc ↦ by simp [kNearestFacilities] at hc
  | m + 1, q, f, hf => by
    have hih := kNearestFacilities_mem_or_le F m q f hf
    unfold kNearestFacilities
    dsimp only
    split_ifs with h
    · rcases hih with hmem | hle
      · exact Or.inl (Finset.mem_insert_of_mem hmem)
      · by_cases hfprev : f ∈ kNearestFacilities F m q
        · exact Or.inl (Finset.mem_insert_of_mem hfprev)
        · right
          intro c hc
          simp only [Finset.mem_insert] at hc
          rcases hc with rfl | hc
          · exact nearestFacility_le _ h q f (Finset.mem_sdiff.mpr ⟨hf, hfprev⟩)
          · exact hle c hc
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      exact Or.inl (h hf)

/-- Hall-style avoidance corollary: if `f* ∈ F \ B` and `B.card < min k F.card`, then the `k`
nearest facilities to `q` contain a facility `c ∉ B` at least as close to `q` as `f*`. -/
theorem exists_mem_kNearestFacilities_notMem_le [DecidableEq X] {F B : Finset X} {k : ℕ}
    {q fstar : X} (hfstar : fstar ∈ F) (hfB : fstar ∉ B) (hB : B.card < min k F.card) :
    ∃ c ∈ kNearestFacilities F k q, c ∉ B ∧ dist q c ≤ dist q fstar := by
  rcases kNearestFacilities_mem_or_le F k q fstar hfstar with hmem | hle
  · exact ⟨fstar, hmem, hfB, le_rfl⟩
  · have hnotSub : ¬ kNearestFacilities F k q ⊆ B := by
      intro hsub
      have := Finset.card_le_card hsub
      rw [kNearestFacilities_card] at this
      omega
    rw [Finset.not_subset] at hnotSub
    obtain ⟨c, hcA, hcB⟩ := hnotSub
    exact ⟨c, hcA, hcB, hle c hcA⟩

end NearestFacilities

section MetricCenterAlgorithm

variable {X : Type*} [PseudoMetricSpace X]

/-- Number of $D$-sampling draws per center-selection stage in `metricCenterListPMF`. -/
noncomputable def metricSampleCount (k : ℕ) (ε : ℝ) : ℕ :=
  ⌈(7200 * (k : ℝ) / ε ^ 3) * Real.log (2 * (k : ℝ))⌉₊ + 1

/-- One randomized stage of `metricCenterListPMF`: draws `metricSampleCount k ε` points from `P`
(uniformly at stage `0`, and proportional to distance to the prefix `c` at stages `j > 0`), forms
anchors `samples ++ List.ofFn c`, and collects the `k` nearest facilities in `F` to each anchor. -/
noncomputable def metricStepPMF [DecidableEq X] (P : Finset X) (hP : P.Nonempty)
    (F : Finset X) (k : ℕ) (ε : ℝ) (j : ℕ) (c : Fin j → X) : PMF (List X) :=
  let μ : PMF X :=
    if j = 0 then
      uniformOfFinset P hP
    else
      weightedFinsetPMF P hP (pointSetDist (Finset.univ.image c))
        fun x _ ↦ pointSetDist_nonneg _ x
  (iid μ (metricSampleCount k ε)).map fun samples ↦
    (List.ofFn samples ++ List.ofFn c).flatMap fun q ↦
      (kNearestFacilities F k q).toList

/-- Randomized $(k/\epsilon)^{O(k)}$-size candidate-center list generator for general metric
spaces (Theorem `thm:metric_centers`, `main.tex:716–727`). -/
noncomputable def metricCenterListPMF [DecidableEq X] (P : Finset X) (hP : P.Nonempty)
    (F : Finset X) (k : ℕ) (ε : ℝ) : PMF (List (Fin k → X)) :=
  iteratedBranchListPMF (metricStepPMF P hP F k ε) k

/-- Exact branching list-size bound for `metricCenterListPMF`. -/
theorem metricCenterListPMF_length_le [DecidableEq X] (P : Finset X) (hP : P.Nonempty)
    (F : Finset X) (k : ℕ) (ε : ℝ) :
    ∀ L ∈ (metricCenterListPMF P hP F k ε).support,
      L.length ≤ ((metricSampleCount k ε + k) * k) ^ k := by
  refine iteratedBranchListPMF_length_le k ?_
  intro j hj c cands hcands
  simp only [metricStepPMF, PMF.mem_support_map_iff] at hcands
  rcases hcands with ⟨samples, _, rfl⟩
  have hlen : ((List.ofFn samples ++ List.ofFn c).flatMap fun q ↦
      (kNearestFacilities F k q).toList).length ≤
      (List.ofFn samples ++ List.ofFn c).length * k := by
    induction (List.ofFn samples ++ List.ofFn c) with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have ha : (kNearestFacilities F k a).toList.length ≤ k := by
        rw [Finset.length_toList, kNearestFacilities_card]
        exact Nat.min_le_left k F.card
      have hmul : (l.length + 1) * k = k + l.length * k := by ring
      omega
  refine le_trans hlen ?_
  simp only [List.length_append, List.length_ofFn]
  exact Nat.mul_le_mul_right k (Nat.add_le_add_left (Nat.le_of_lt hj) _)

/-- Explicit $(k / \epsilon)^{O(k)}$ asymptotic list-size bound for `metricCenterListPMF`
(`main.tex:718`). -/
theorem metricCenterListPMF_length_asymptotic [DecidableEq X] (P : Finset X) (hP : P.Nonempty)
    (F : Finset X) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ L ∈ (metricCenterListPMF P hP F k ε).support,
      (L.length : ℝ) ≤ (25 * (k : ℝ) / ε) ^ (3 * k) := by
  intro L hL
  have hlen := metricCenterListPMF_length_le P hP F k ε L hL
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hε3_pos : (0 : ℝ) < ε ^ 3 := pow_pos hε0 3
  have hε3_le : ε ^ 3 ≤ 1 := by nlinarith [sq_nonneg ε]
  have hlog : Real.log (2 * (k : ℝ)) ≤ 2 * (k : ℝ) := by
    have hpos : (0 : ℝ) < 2 * (k : ℝ) := by linarith
    linarith [Real.log_le_sub_one_of_pos hpos]
  have harg : (7200 * (k : ℝ) / ε ^ 3) * Real.log (2 * (k : ℝ)) ≤
      14400 * (k : ℝ) ^ 2 / ε ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 7200 * (k : ℝ) / ε ^ 3)
    calc (7200 * (k : ℝ) / ε ^ 3) * Real.log (2 * (k : ℝ))
        ≤ (7200 * (k : ℝ) / ε ^ 3) * (2 * (k : ℝ)) := hmul
      _ = 14400 * (k : ℝ) ^ 2 / ε ^ 3 := by ring
  have hceil : (⌈(7200 * (k : ℝ) / ε ^ 3) * Real.log (2 * (k : ℝ))⌉₊ : ℝ) ≤
      14400 * (k : ℝ) ^ 2 / ε ^ 3 + 1 := by
    have hnn : 0 ≤ (7200 * (k : ℝ) / ε ^ 3) * Real.log (2 * (k : ℝ)) := by
      have h1 : (1 : ℝ) ≤ 2 * (k : ℝ) := by linarith
      exact mul_nonneg (by positivity) (Real.log_nonneg h1)
    linarith [Nat.ceil_lt_add_one hnn]
  have h1_le : (1 : ℝ) ≤ (k : ℝ) ^ 2 / ε ^ 3 := by
    rw [one_le_div hε3_pos]
    nlinarith
  have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 / ε ^ 3 := by
    rw [le_div_iff₀ hε3_pos]
    nlinarith
  have hbase : (((metricSampleCount k ε + k) * k : ℕ) : ℝ) ≤ (25 * (k : ℝ) / ε) ^ 3 := by
    push_cast [metricSampleCount]
    have hsum : (⌈(7200 * (k : ℝ) / ε ^ 3) * Real.log (2 * (k : ℝ))⌉₊ : ℝ) + 1 + (k : ℝ) ≤
        14403 * (k : ℝ) ^ 2 / ε ^ 3 := by
      have hadd : 14400 * (k : ℝ) ^ 2 / ε ^ 3 + 2 * ((k : ℝ) ^ 2 / ε ^ 3) +
          (k : ℝ) ^ 2 / ε ^ 3 = 14403 * (k : ℝ) ^ 2 / ε ^ 3 := by ring
      linarith
    calc ((⌈(7200 * (k : ℝ) / ε ^ 3) * Real.log (2 * (k : ℝ))⌉₊ : ℝ) + 1 + (k : ℝ)) * (k : ℝ)
        ≤ (14403 * (k : ℝ) ^ 2 / ε ^ 3) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = 14403 * ((k : ℝ) / ε) ^ 3 := by ring
      _ ≤ 15625 * ((k : ℝ) / ε) ^ 3 := by
          have : (0 : ℝ) ≤ ((k : ℝ) / ε) ^ 3 := by positivity
          linarith
      _ = (25 * (k : ℝ) / ε) ^ 3 := by ring
  calc (L.length : ℝ)
      ≤ (((((metricSampleCount k ε + k) * k) ^ k : ℕ) : ℝ)) := by exact_mod_cast hlen
    _ = (((metricSampleCount k ε + k) * k : ℕ) : ℝ) ^ k := by push_cast; rfl
    _ ≤ ((25 * (k : ℝ) / ε) ^ 3) ^ k := pow_le_pow_left₀ (by positivity) hbase k
    _ = (25 * (k : ℝ) / ε) ^ (3 * k) := by rw [← pow_mul]

/-- Every candidate facility emitted by `metricStepPMF` belongs to `F`. -/
private theorem metricStepPMF_mem_F [DecidableEq X] {P : Finset X} {hP : P.Nonempty}
    {F : Finset X} {k : ℕ} {ε : ℝ} {j : ℕ} {c : Fin j → X} {cands : List X}
    (hcands : cands ∈ (metricStepPMF P hP F k ε j c).support) :
    ∀ f ∈ cands, f ∈ F := by
  simp only [metricStepPMF, PMF.mem_support_map_iff] at hcands
  rcases hcands with ⟨samples, _, rfl⟩
  intro f hf
  simp only [List.mem_flatMap, Finset.mem_toList] at hf
  rcases hf with ⟨q, _, hfq⟩
  exact kNearestFacilities_subset F k q hfq

/-- Triangle-inequality bound for replacing center `cstar` with any facility `f` at least as close
to anchor `q` as `cstar`. -/
private theorem clusterCost_le_of_dist_le (O_r : Finset X) (cstar q f : X)
    (hf : dist q f ≤ dist q cstar) :
    clusterCost f O_r ≤ clusterCost cstar O_r + 2 * (O_r.card : ℝ) * dist q cstar := by
  rw [clusterCost_eq_sum, clusterCost_eq_sum]
  have hpt : ∀ x ∈ O_r, dist x f ≤ dist x cstar + 2 * dist q cstar := by
    intro x _
    have h1 := dist_triangle x cstar f
    have h2 := dist_triangle cstar q f
    rw [dist_comm cstar q] at h2
    linarith
  calc ∑ x ∈ O_r, dist x f
      ≤ ∑ x ∈ O_r, (dist x cstar + 2 * dist q cstar) := Finset.sum_le_sum hpt
    _ = (∑ x ∈ O_r, dist x cstar) + ∑ _x ∈ O_r, (2 * dist q cstar) := Finset.sum_add_distrib
    _ = (∑ x ∈ O_r, dist x cstar) + 2 * (O_r.card : ℝ) * dist q cstar := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Markov good-core cardinality bound: for any cluster `O_r` and `0 < ε < 1`, at least an `ε / 9`
fraction of points in `O_r` lie within distance `(1 + ε / 8)` times the average radius from
`cstar`. -/
private theorem card_goodCore_ge (O_r : Finset X) (cstar : X) {ε : ℝ} (hε1 : ε < 1) :
    (ε / 9) * (O_r.card : ℝ) ≤
      ((O_r.filter fun x ↦
          dist x cstar ≤ (1 + ε / 8) * (clusterCost cstar O_r / (O_r.card : ℝ))).card : ℝ) := by
  classical
  set avg := clusterCost cstar O_r / (O_r.card : ℝ)
  set G := O_r.filter fun x ↦ dist x cstar ≤ (1 + ε / 8) * avg
  by_cases hO : O_r.Nonempty
  · have hcard_pos : (0 : ℝ) < (O_r.card : ℝ) := Nat.cast_pos.mpr hO.card_pos
    have havg_nn : 0 ≤ avg := div_nonneg (clusterCost_nonneg _ _) hcard_pos.le
    rcases havg_nn.eq_or_lt with havg0 | havg_pos
    · have hcost0 : clusterCost cstar O_r = 0 := by
        have := div_eq_zero_iff.mp havg0.symm
        exact this.resolve_right hcard_pos.ne'
      have hGeq : G = O_r := by
        refine Finset.filter_true_of_mem fun x hx ↦ ?_
        have hzero : dist x cstar = 0 := by
          rw [clusterCost_eq_sum] at hcost0
          exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ dist_nonneg).mp hcost0 x hx
        rw [hzero, ← havg0, mul_zero]
      rw [hGeq]
      nlinarith
    · have hsub : G ⊆ O_r := Finset.filter_subset _ O_r
      have hsum_ge : (((O_r \ G).card : ℝ)) * ((1 + ε / 8) * avg) ≤ clusterCost cstar O_r := by
        rw [clusterCost_eq_sum]
        calc (((O_r \ G).card : ℝ)) * ((1 + ε / 8) * avg)
            = ∑ _x ∈ O_r \ G, ((1 + ε / 8) * avg) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ O_r \ G, dist x cstar := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              simp only [G, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le] at hx
              exact le_of_lt (hx.2 hx.1)
          _ ≤ ∑ x ∈ O_r, dist x cstar :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ ↦ dist_nonneg
      have hcard_sdiff : ((O_r \ G).card : ℝ) = (O_r.card : ℝ) - (G.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      have hcost_eq : clusterCost cstar O_r = (O_r.card : ℝ) * avg := by
        dsimp only [avg]
        field_simp [hcard_pos.ne']
      rw [hcard_sdiff, hcost_eq] at hsum_ge
      have hdiv : ((O_r.card : ℝ) - (G.card : ℝ)) * (1 + ε / 8) ≤ (O_r.card : ℝ) := by
        have : (((O_r.card : ℝ) - (G.card : ℝ)) * (1 + ε / 8)) * avg ≤ (O_r.card : ℝ) * avg := by
          linarith
        exact le_of_mul_le_mul_right this havg_pos
      have hGnn : (0 : ℝ) ≤ (G.card : ℝ) := Nat.cast_nonneg _
      nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hO
    subst hO
    simp

/-- Shared single-stage anchor-hitting analysis for `metricStepPMF`: given a partial assignment `c`
covering clusters `σ : Fin j ↪ Fin k` with Property-I cost bounds, the random anchor list
`List.ofFn samples ++ List.ofFn c` fails with probability at most `1 / (2 * k)` to contain an
anchor `q` that yields a Property-I center for some uncovered cluster `r ∉ Set.range σ`. -/
private theorem metricStep_goodAnchor_failure_le [DecidableEq X]
    {P : Finset X} (hP : P.Nonempty) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {O : Fin k → Finset X} (hpart : IsPartitionOf P O) {cOpt : Fin k → X}
    {j : ℕ} (hj : j < k) (c : Fin j → X) (σ : Fin j ↪ Fin k)
    (hcov : ∀ m : Fin j,
      clusterCost (c m) (O (σ m)) ≤
        (3 + ε / 2) * clusterCost (cOpt (σ m)) (O (σ m)) +
          (ε / (2 * (k : ℝ))) * ∑ i : Fin k, clusterCost (cOpt i) (O i)) :
    let μ : PMF X :=
      if j = 0 then uniformOfFinset P hP
      else weightedFinsetPMF P hP (pointSetDist (Finset.univ.image c))
        fun x _ ↦ pointSetDist_nonneg _ x
    let GoodAnchor : X → Prop := fun q ↦
      ∃ r : Fin k, r ∉ Set.range σ ∧
        ∀ f : X, dist q f ≤ dist q (cOpt r) →
          clusterCost f (O r) ≤
            (3 + ε / 2) * clusterCost (cOpt r) (O r) +
              (ε / (2 * (k : ℝ))) * ∑ i : Fin k, clusterCost (cOpt i) (O i)
    ((iid μ (metricSampleCount k ε)).toOuterMeasure
      {samples | ∀ q ∈ List.ofFn samples ++ List.ofFn c, ¬ GoodAnchor q}).toReal ≤
      1 / (2 * (k : ℝ)) := by
  classical
  intro μ GoodAnchor
  set opt : Fin k → ℝ := fun i ↦ clusterCost (cOpt i) (O i)
  set TOT : ℝ := ∑ i : Fin k, opt i
  have hopt_nn : ∀ i : Fin k, 0 ≤ opt i := fun i ↦ clusterCost_nonneg _ _
  have hTOT_nn : 0 ≤ TOT := Finset.sum_nonneg fun i _ ↦ hopt_nn i
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set p_min : ℝ := ε ^ 3 / (7200 * (k : ℝ))
  have hp_min_pos : 0 < p_min := by positivity
  have hδ_pos : (0 : ℝ) < 1 / (2 * (k : ℝ)) := by positivity
  have hceil_le : ⌈(1 / p_min) * Real.log (1 / (1 / (2 * (k : ℝ))))⌉₊ ≤
      metricSampleCount k ε := by
    have hrew1 : 1 / p_min = 7200 * (k : ℝ) / ε ^ 3 := by
      dsimp only [p_min]; field_simp
    have hrew2 : 1 / (1 / (2 * (k : ℝ))) = 2 * (k : ℝ) := by field_simp
    rw [hrew1, hrew2]
    exact Nat.le_succ _
  -- Helper: any point in the good core of an uncovered nonempty cluster is a `GoodAnchor`.
  have hcore_good : ∀ (r : Fin k), r ∉ Set.range σ →
      ∀ x ∈ (O r).filter (fun x ↦
          dist x (cOpt r) ≤ (1 + ε / 8) * (opt r / ((O r).card : ℝ))),
        GoodAnchor x := by
    intro r hr x hx
    simp only [Finset.mem_filter] at hx
    refine ⟨r, hr, fun f hf ↦ ?_⟩
    have h1 := clusterCost_le_of_dist_le (O r) (cOpt r) x f hf
    have hOr_pos : (0 : ℝ) < ((O r).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, hx.1⟩)
    have h2 : 2 * ((O r).card : ℝ) * dist x (cOpt r) ≤ (2 + ε / 4) * opt r := by
      have hmul := mul_le_mul_of_nonneg_left hx.2 (by positivity : (0 : ℝ) ≤ 2 * ((O r).card : ℝ))
      calc 2 * ((O r).card : ℝ) * dist x (cOpt r)
          ≤ 2 * ((O r).card : ℝ) * ((1 + ε / 8) * (opt r / ((O r).card : ℝ))) := hmul
        _ = (2 + ε / 4) * opt r := by field_simp [hOr_pos.ne']; ring
    have h3 : 0 ≤ (ε / (2 * (k : ℝ))) * TOT := by positivity
    nlinarith [hopt_nn r]
  -- Helper: bounding the miss probability of `List.ofFn samples ++ List.ofFn c` via `iid` miss.
  have hmiss_of_hit : p_min ≤ (μ.toOuterMeasure {q | GoodAnchor q}).toReal →
      ((iid μ (metricSampleCount k ε)).toOuterMeasure
        {samples | ∀ q ∈ List.ofFn samples ++ List.ofFn c, ¬ GoodAnchor q}).toReal ≤
        1 / (2 * (k : ℝ)) := by
    intro hhit
    have hsub : {samples : Fin (metricSampleCount k ε) → X |
        ∀ q ∈ List.ofFn samples ++ List.ofFn c, ¬ GoodAnchor q} ⊆
        {samples | ∀ t, samples t ∉ {q | GoodAnchor q}} := by
      intro samples hsamples t ht
      exact hsamples (samples t) (List.mem_append_left _ (List.mem_ofFn.mpr ⟨t, rfl⟩)) ht
    have hmono : ((iid μ (metricSampleCount k ε)).toOuterMeasure
        {samples | ∀ q ∈ List.ofFn samples ++ List.ofFn c, ¬ GoodAnchor q}).toReal ≤
        ((iid μ (metricSampleCount k ε)).toOuterMeasure
          {samples | ∀ t, samples t ∉ {q | GoodAnchor q}}).toReal :=
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        ((iid μ (metricSampleCount k ε)).toOuterMeasure.mono hsub)
    exact le_trans hmono
      (toOuterMeasure_iid_miss_toReal_le_of_ceil μ {q | GoodAnchor q}
        hp_min_pos hhit hδ_pos hceil_le)
  -- Split between stage `j = 0` (uniform) and stage `j > 0` (`D`-sampling).
  by_cases hj0 : j = 0
  · subst hj0
    apply hmiss_of_hit
    have hμ : μ = uniformOfFinset P hP := by simp [μ]
    rw [hμ, toOuterMeasure_uniformOfFinset_toReal]
    set G : Fin k → Finset X := fun r ↦
      (O r).filter fun x ↦ dist x (cOpt r) ≤ (1 + ε / 8) * (opt r / ((O r).card : ℝ))
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k)) G := by
      intro a _ b _ hab
      exact (hpart.disjoint hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hGsub : Finset.univ.biUnion G ⊆ P.filter (· ∈ {q | GoodAnchor q}) := by
      intro x hx
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨r, hxr⟩
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · exact hpart.subset r (Finset.mem_filter.mp hxr).1
      · exact hcore_good r (fun ⟨m, _⟩ ↦ Fin.elim0 m) x hxr
    have hcard_P : P.card = ∑ r : Fin k, (O r).card := by
      rw [← hpart.biUnion_eq, Finset.card_biUnion]
      intro a _ b _ hab
      exact hpart.disjoint hab
    have hcard_G : (ε / 9) * (P.card : ℝ) ≤ ((P.filter (· ∈ {q | GoodAnchor q})).card : ℝ) := by
      calc (ε / 9) * (P.card : ℝ)
          = (ε / 9) * ∑ r : Fin k, ((O r).card : ℝ) := by rw [hcard_P]; push_cast; rfl
        _ = ∑ r : Fin k, (ε / 9) * ((O r).card : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ r : Fin k, ((G r).card : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ card_goodCore_ge (O r) (cOpt r) hε1
        _ = (((Finset.univ.biUnion G).card : ℕ) : ℝ) := by
            rw [Finset.card_biUnion hdisj]; push_cast; rfl
        _ ≤ ((P.filter (· ∈ {q | GoodAnchor q})).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hGsub)
    have hPpos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr hP.card_pos
    have hdiv : ε / 9 ≤ ((P.filter (· ∈ {q | GoodAnchor q})).card : ℝ) / (P.card : ℝ) := by
      rw [le_div_iff₀ hPpos]
      exact hcard_G
    have hp_le : p_min ≤ ε / 9 := by
      dsimp only [p_min]
      have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
      have hε3_le : ε ^ 3 ≤ ε := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact le_trans hp_le hdiv
  · -- Stage `j > 0`: `D`-sampling relative to `C_prev = image c`.
    set C_prev : Finset X := Finset.univ.image c
    have hj_pos : 0 < j := Nat.pos_of_ne_zero hj0
    have hCprev : C_prev.Nonempty := ⟨c ⟨0, hj_pos⟩, Finset.mem_image_of_mem c (Finset.mem_univ _)⟩
    set U : Finset (Fin k) := Finset.univ.filter fun r ↦ r ∉ Set.range σ
    have hU_nonempty : U.Nonempty := by
      have hcard_img : (Finset.univ.image σ).card = j := by
        rw [Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]
      have hnotSub : ¬ (Finset.univ : Finset (Fin k)) ⊆ Finset.univ.image σ := by
        intro hsub
        have := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin, hcard_img] at this
        omega
      rw [Finset.not_subset] at hnotSub
      obtain ⟨r, _, hr⟩ := hnotSub
      refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩⟩
      simpa [Set.mem_range] using hr
    set R : Fin k → ℝ := fun r ↦ pointSetDist C_prev (cOpt r)
    -- Case A: some uncovered cluster `r ∈ U` is already close to `C_prev`.
    by_cases hCaseA : ∃ r ∈ U,
        ((O r).card : ℝ) * R r ≤ (1 + ε / 4) * opt r + (ε / (4 * (k : ℝ))) * TOT
    · obtain ⟨r, hrU, hr_close⟩ := hCaseA
      have hr_uncov : r ∉ Set.range σ := (Finset.mem_filter.mp hrU).2
      obtain ⟨q0, hq0C, hq0_eq⟩ := exists_mem_pointSetDist_eq hCprev (cOpt r)
      have hq0_good : GoodAnchor q0 := by
        refine ⟨r, hr_uncov, fun f hf ↦ ?_⟩
        have h1 := clusterCost_le_of_dist_le (O r) (cOpt r) q0 f hf
        have hdist_eq : dist q0 (cOpt r) = R r := by
          rw [dist_comm, ← hq0_eq]
        rw [hdist_eq] at h1
        dsimp only [opt, TOT] at hr_close
        have h2 := mul_le_mul_of_nonneg_left hr_close (by norm_num : (0 : ℝ) ≤ 2)
        have hring :
            2 * ((1 + ε / 4) * clusterCost (cOpt r) (O r) +
              ε / (4 * (k : ℝ)) * ∑ i : Fin k, clusterCost (cOpt i) (O i)) =
            (2 + ε / 2) * clusterCost (cOpt r) (O r) +
              ε / (2 * (k : ℝ)) * ∑ i : Fin k, clusterCost (cOpt i) (O i) := by ring
        linarith
      have hq0_list : q0 ∈ List.ofFn c := by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hq0C
        exact List.mem_ofFn.mpr ⟨m, rfl⟩
      have hempty : {samples : Fin (metricSampleCount k ε) → X |
          ∀ q ∈ List.ofFn samples ++ List.ofFn c, ¬ GoodAnchor q} = ∅ := by
        ext samples
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hbad
        exact hbad q0 (List.mem_append_right _ hq0_list) hq0_good
      rw [hempty]
      simp
    · -- Case B: every uncovered cluster `r ∈ U` lies far from `C_prev`.
      push Not at hCaseA
      apply hmiss_of_hit
      have hμ : μ = weightedFinsetPMF P hP (pointSetDist C_prev)
          fun x _ ↦ pointSetDist_nonneg _ x := by simp [μ, hj0, C_prev]
      rw [hμ]
      set W : Fin k → ℝ := fun i ↦ ∑ x ∈ O i, pointSetDist C_prev x
      have hW_nn : ∀ i : Fin k, 0 ≤ W i :=
        fun i ↦ Finset.sum_nonneg fun x _ ↦ pointSetDist_nonneg _ _
      -- Lower bound on `W r` for each `r ∈ U`.
      have hW_lb : ∀ r ∈ U,
          (ε / 4) * opt r + (ε / (4 * (k : ℝ))) * TOT < W r := by
        intro r hr
        have h1 := hCaseA r hr
        have h2 : ((O r).card : ℝ) * R r ≤ opt r + W r := by
          rw [show opt r = ∑ x ∈ O r, dist x (cOpt r) from clusterCost_eq_sum _ _]
          calc ((O r).card : ℝ) * R r
              = ∑ _x ∈ O r, R r := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ O r, (dist x (cOpt r) + pointSetDist C_prev x) := by
                refine Finset.sum_le_sum fun x _ ↦ ?_
                have := pointSetDist_triangle C_prev (cOpt r) x
                rwa [dist_comm (cOpt r) x] at this
            _ = (∑ x ∈ O r, dist x (cOpt r)) + W r := Finset.sum_add_distrib
        linarith
      -- Upper bound on `W r` for each `r ∈ U`.
      have hW_ub : ∀ r ∈ U, W r ≤ 2 * (((O r).card : ℝ) * R r) := by
        intro r hr
        have h1 := hCaseA r hr
        have h2 : W r ≤ opt r + ((O r).card : ℝ) * R r := by
          rw [show opt r = ∑ x ∈ O r, dist x (cOpt r) from clusterCost_eq_sum _ _]
          calc W r
              ≤ ∑ x ∈ O r, (dist x (cOpt r) + R r) :=
                Finset.sum_le_sum fun x _ ↦ pointSetDist_triangle C_prev x (cOpt r)
            _ = (∑ x ∈ O r, dist x (cOpt r)) + ((O r).card : ℝ) * R r := by
                rw [Finset.sum_add_distrib]; simp [Finset.sum_const, nsmul_eq_mul]
        have h3 : 0 ≤ (ε / 4) * opt r + (ε / (4 * (k : ℝ))) * TOT := by
          have := hopt_nn r
          positivity
        linarith
      set S_U : ℝ := ∑ r ∈ U, W r
      set S_cov : ℝ := ∑ i ∈ Uᶜ, W i
      have hSU_pos : 0 < S_U := by
        obtain ⟨r0, hr0⟩ := hU_nonempty
        have hr0_pos : 0 < W r0 := by
          have h := hW_lb r0 hr0
          have : 0 ≤ (ε / 4) * opt r0 + (ε / (4 * (k : ℝ))) * TOT := by
            have := hopt_nn r0
            positivity
          linarith
        exact lt_of_lt_of_le hr0_pos (Finset.single_le_sum (fun r _ ↦ hW_nn r) hr0)
      have hTOT_le_SU : (ε / (4 * (k : ℝ))) * TOT ≤ S_U := by
        obtain ⟨r0, hr0⟩ := hU_nonempty
        have h1 := hW_lb r0 hr0
        have h2 : W r0 ≤ S_U := Finset.single_le_sum (fun r _ ↦ hW_nn r) hr0
        have h3 : 0 ≤ (ε / 4) * opt r0 := mul_nonneg (by positivity) (hopt_nn r0)
        linarith
      -- Total weight `W_tot = S_cov + S_U > 0`.
      have hWtot_eq : ∑ x ∈ P, pointSetDist C_prev x = S_cov + S_U := by
        rw [hpart.sum_eq]
        have hsplit := Finset.sum_add_sum_compl U W
        linarith
      have hWtot_pos : 0 < ∑ x ∈ P, pointSetDist C_prev x := by
        rw [hWtot_eq]
        have hScov_nn : 0 ≤ S_cov := Finset.sum_nonneg fun i _ ↦ hW_nn i
        linarith
      rw [toOuterMeasure_weightedFinsetPMF_toReal hWtot_pos]
      -- Upper bound on covered weight `S_cov ≤ 4 * TOT`.
      have hScov_le : S_cov ≤ 4 * TOT := by
        have hcompl_eq : Uᶜ = Finset.univ.image σ := by
          ext i
          simp [U, Set.mem_range]
        have hScov_rew : S_cov = ∑ m : Fin j, W (σ m) := by
          dsimp only [S_cov]
          rw [hcompl_eq, Finset.sum_image (fun a _ b _ hab ↦ σ.injective hab)]
        have hWm_le : ∀ m : Fin j, W (σ m) ≤ clusterCost (c m) (O (σ m)) := by
          intro m
          rw [clusterCost_eq_sum]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          exact pointSetDist_le (Finset.mem_image_of_mem c (Finset.mem_univ m)) x
        have hsum_opt_cov : ∑ m : Fin j, opt (σ m) ≤ TOT := by
          have : ∑ m : Fin j, opt (σ m) = ∑ i ∈ Finset.univ.image σ, opt i :=
            (Finset.sum_image (fun a _ b _ hab ↦ σ.injective hab)).symm
          rw [this]
          exact Finset.sum_le_univ_sum_of_nonneg hopt_nn
        calc S_cov
            = ∑ m : Fin j, W (σ m) := hScov_rew
          _ ≤ ∑ m : Fin j, ((3 + ε / 2) * opt (σ m) + (ε / (2 * (k : ℝ))) * TOT) :=
              Finset.sum_le_sum fun m _ ↦ le_trans (hWm_le m) (hcov m)
          _ = (3 + ε / 2) * (∑ m : Fin j, opt (σ m)) +
                (j : ℝ) * ((ε / (2 * (k : ℝ))) * TOT) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
          _ ≤ (3 + ε / 2) * TOT + (k : ℝ) * ((ε / (2 * (k : ℝ))) * TOT) := by
              have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj.le
              have h1 := mul_le_mul_of_nonneg_left hsum_opt_cov (by linarith : (0 : ℝ) ≤ 3 + ε / 2)
              have h2 := mul_le_mul_of_nonneg_right hj_le
                (by positivity : (0 : ℝ) ≤ (ε / (2 * (k : ℝ))) * TOT)
              linarith
          _ = (3 + ε) * TOT := by field_simp [hkpos.ne']; ring
          _ ≤ 4 * TOT := by nlinarith
      have hWtot_le : ∑ x ∈ P, pointSetDist C_prev x ≤ (17 * (k : ℝ) / ε) * S_U := by
        rw [hWtot_eq]
        have h4TOT : 4 * TOT ≤ (16 * (k : ℝ) / ε) * S_U := by
          have := mul_le_mul_of_nonneg_left hTOT_le_SU
            (by positivity : (0 : ℝ) ≤ 16 * (k : ℝ) / ε)
          have hrew : (16 * (k : ℝ) / ε) * ((ε / (4 * (k : ℝ))) * TOT) = 4 * TOT := by
            field_simp [hε0.ne', hkpos.ne']
            ring
          linarith
        have h1_le : (1 : ℝ) ≤ (k : ℝ) / ε := by
          rw [one_le_div hε0]
          linarith
        have hSU_le : S_U ≤ ((k : ℝ) / ε) * S_U := by nlinarith
        have hadd : (16 * (k : ℝ) / ε) * S_U + ((k : ℝ) / ε) * S_U = (17 * (k : ℝ) / ε) * S_U := by
          ring
        linarith
      -- Lower bound on good-core weight inside each uncovered cluster `r ∈ U`.
      set G : Fin k → Finset X := fun r ↦
        (O r).filter fun x ↦ dist x (cOpt r) ≤ (1 + ε / 8) * (opt r / ((O r).card : ℝ))
      have hGr_wt : ∀ r ∈ U, (ε ^ 2 / 180) * W r ≤ ∑ x ∈ G r, pointSetDist C_prev x := by
        intro r hr
        have h1 := hCaseA r hr
        have hprod_pos : 0 < ((O r).card : ℝ) * R r := by
          have : 0 ≤ (1 + ε / 4) * opt r + (ε / (4 * (k : ℝ))) * TOT := by
            have := hopt_nn r
            positivity
          linarith
        have hOr_pos : (0 : ℝ) < ((O r).card : ℝ) := by
          by_contra hle
          push Not at hle
          have h0 : ((O r).card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
          rw [h0, zero_mul] at hprod_pos
          exact lt_irrefl 0 hprod_pos
        have hRr_pos : 0 < R r := by
          by_contra hle
          push Not at hle
          have h0 : R r = 0 := le_antisymm hle (pointSetDist_nonneg _ _)
          rw [h0, mul_zero] at hprod_pos
          exact lt_irrefl 0 hprod_pos
        set avg := opt r / ((O r).card : ℝ)
        have havg_nn : 0 ≤ avg := div_nonneg (hopt_nn r) hOr_pos.le
        have havg_lt : (1 + ε / 4) * avg ≤ R r := by
          have hmul : (1 + ε / 4) * opt r ≤ ((O r).card : ℝ) * R r := by
            have : 0 ≤ (ε / (4 * (k : ℝ))) * TOT := by positivity
            linarith
          dsimp only [avg]
          rw [mul_div_assoc', div_le_iff₀ hOr_pos]
          linarith
        -- Every `x ∈ G r` has `pointSetDist C_prev x ≥ (ε / 10) * R r`.
        have hpt_lb : ∀ x ∈ G r, (ε / 10) * R r ≤ pointSetDist C_prev x := by
          intro x hx
          have hx_dist : dist x (cOpt r) ≤ (1 + ε / 8) * avg := (Finset.mem_filter.mp hx).2
          have htri := pointSetDist_triangle C_prev (cOpt r) x
          rw [dist_comm (cOpt r) x] at htri
          have hstep : (1 + ε / 8) * avg ≤ (1 - ε / 10) * R r := by
            have hcoef : (1 + ε / 8) ≤ (1 - ε / 10) * (1 + ε / 4) := by nlinarith
            calc (1 + ε / 8) * avg
                ≤ (1 - ε / 10) * (1 + ε / 4) * avg :=
                  mul_le_mul_of_nonneg_right hcoef havg_nn
              _ = (1 - ε / 10) * ((1 + ε / 4) * avg) := by ring
              _ ≤ (1 - ε / 10) * R r :=
                  mul_le_mul_of_nonneg_left havg_lt (by linarith)
          change R r ≤ dist x (cOpt r) + pointSetDist C_prev x at htri
          linarith
        have hcard_ge := card_goodCore_ge (O r) (cOpt r) hε1
        have hsum_Gr : ((G r).card : ℝ) * ((ε / 10) * R r) ≤ ∑ x ∈ G r, pointSetDist C_prev x := by
          calc ((G r).card : ℝ) * ((ε / 10) * R r)
              = ∑ _x ∈ G r, ((ε / 10) * R r) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ x ∈ G r, pointSetDist C_prev x := Finset.sum_le_sum hpt_lb
        have hchain : (ε ^ 2 / 90) * (((O r).card : ℝ) * R r) ≤
            ((G r).card : ℝ) * ((ε / 10) * R r) := by
          have := mul_le_mul_of_nonneg_right hcard_ge (by positivity : (0 : ℝ) ≤ (ε / 10) * R r)
          linarith
        have hW_half : W r / 2 ≤ ((O r).card : ℝ) * R r := by linarith [hW_ub r hr]
        have hfinal : (ε ^ 2 / 180) * W r ≤ (ε ^ 2 / 90) * (((O r).card : ℝ) * R r) := by
          have := mul_le_mul_of_nonneg_left hW_half (by positivity : (0 : ℝ) ≤ ε ^ 2 / 90)
          linarith
        exact le_trans hfinal (le_trans hchain hsum_Gr)
      -- Sum good-core weights across `U` to lower-bound the total weight of `GoodAnchor` points.
      have hdisj : Set.PairwiseDisjoint (U : Set (Fin k)) G := by
        intro a _ b _ hab
        exact (hpart.disjoint hab).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hGsub : U.biUnion G ⊆ P.filter (· ∈ {q | GoodAnchor q}) := by
        intro x hx
        simp only [Finset.mem_biUnion] at hx
        rcases hx with ⟨r, hrU, hxr⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact hpart.subset r (Finset.mem_filter.mp hxr).1
        · exact hcore_good r (Finset.mem_filter.mp hrU).2 x hxr
      have hnum_ge : (ε ^ 2 / 180) * S_U ≤
          ∑ x ∈ P.filter (· ∈ {q | GoodAnchor q}), pointSetDist C_prev x := by
        calc (ε ^ 2 / 180) * S_U
            = ∑ r ∈ U, (ε ^ 2 / 180) * W r := Finset.mul_sum _ _ _
          _ ≤ ∑ r ∈ U, ∑ x ∈ G r, pointSetDist C_prev x := Finset.sum_le_sum hGr_wt
          _ = ∑ x ∈ U.biUnion G, pointSetDist C_prev x := (Finset.sum_biUnion hdisj).symm
          _ ≤ ∑ x ∈ P.filter (· ∈ {q | GoodAnchor q}), pointSetDist C_prev x :=
              Finset.sum_le_sum_of_subset_of_nonneg hGsub fun _ _ _ ↦ pointSetDist_nonneg _ _
      rw [le_div_iff₀ hWtot_pos]
      have hmul := mul_le_mul_of_nonneg_left hWtot_le hp_min_pos.le
      have hconst : p_min * ((17 * (k : ℝ) / ε) * S_U) ≤ (ε ^ 2 / 180) * S_U := by
        have hrew : p_min * ((17 * (k : ℝ) / ε) * S_U) = (17 / 7200) * ε ^ 2 * S_U := by
          dsimp only [p_min]
          field_simp [hε0.ne', hkpos.ne']
        rw [hrew]
        have : 0 ≤ ε ^ 2 * S_U := by positivity
        linarith
      exact le_trans hmul (le_trans hconst hnum_ge)

private theorem snoc_injective_of_notMem_range {α : Type*} {j : ℕ} {f : Fin j → α} {x : α}
    (hf : Function.Injective f) (hx : x ∉ Set.range f) :
    Function.Injective (Fin.snoc f x) := by
  intro a b
  refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun l ↦ ?_) b <;> intro hab
  · rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
    exact False.elim (hx ⟨l, hab.symm⟩)
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
    exact False.elim (hx ⟨i, hab⟩)
  · simp only [Fin.snoc_castSucc] at hab
    exact congrArg Fin.castSucc (hf hab)

/-- **Theorem `thm:metric_centers` (`main.tex:716–727`)**: for any nonempty finite point set `P`,
nonempty finite facility set `F`, `k ≥ 1`, `0 < ε < 1`, and any `k`-partition `O` of `P`,
`metricCenterListPMF` outputs a list of $k$-tuples of centers in `F` of size $(k/\epsilon)^{O(k)}$
such that with probability at least $1/2$, there exists a tuple `c ∈ L` in `F` satisfying
Property-I and achieving minimum-load cost at most $(3 + \epsilon) \max_i \mathrm{cost}(O_i)$. -/
theorem metricCenterListPMF_spec [DecidableEq X] (P : Finset X) (hP : P.Nonempty)
    (F : Finset X) (hF : F.Nonempty) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (O : Fin k → Finset X) (hpart : IsPartitionOf P O) :
    (1 / 2 : ℝ) ≤
      ((metricCenterListPMF P hP F k ε).toOuterMeasure
        {L | ∃ c ∈ L, (∀ j : Fin k, c j ∈ F) ∧
          permClusteringCost c O ≤
            (3 + ε) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
              (fun i ↦ optClusterCostFin F hF (O i))}).toReal := by
  classical
  have hopt_ex : ∀ i : Fin k, ∃ f ∈ F, clusterCost f (O i) = optClusterCostFin F hF (O i) :=
    fun i ↦ let ⟨f, hf, hfeq⟩ := exists_mem_optClusterCostFin_eq F hF (O i); ⟨f, hf, hfeq.symm⟩
  choose cOpt hcOpt_mem hcOpt_eq using hopt_ex
  set opt : Fin k → ℝ := fun i ↦ clusterCost (cOpt i) (O i)
  set TOT : ℝ := ∑ i : Fin k, opt i
  set Good : (j : ℕ) → (Fin j → X) → Prop := fun j c ↦
    (∀ m : Fin j, c m ∈ F) ∧
      ∃ σ : Fin j ↪ Fin k, ∀ m : Fin j,
        clusterCost (c m) (O (σ m)) ≤
          (3 + ε / 2) * opt (σ m) + (ε / (2 * (k : ℝ))) * TOT
  have hGood0 : Good 0 Fin.elim0 :=
    ⟨fun m ↦ Fin.elim0 m, ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun m ↦ Fin.elim0 m⟩⟩
  have hstep : ∀ j < k, ∀ c : Fin j → X, Good j c →
      ((metricStepPMF P hP F k ε j c).toOuterMeasure
        {cands | ∀ x ∈ cands, ¬ Good (j + 1) (Fin.snoc c x)}).toReal ≤ 1 / (2 * (k : ℝ)) := by
    intro j hj c ⟨hcF, σ, hcov⟩
    set μ : PMF X :=
      if j = 0 then uniformOfFinset P hP
      else weightedFinsetPMF P hP (pointSetDist (Finset.univ.image c))
        fun x _ ↦ pointSetDist_nonneg _ x
    set GoodAnchor : X → Prop := fun q ↦
      ∃ r : Fin k, r ∉ Set.range σ ∧
        ∀ f : X, dist q f ≤ dist q (cOpt r) →
          clusterCost f (O r) ≤ (3 + ε / 2) * opt r + (ε / (2 * (k : ℝ))) * TOT
    have hfail := metricStep_goodAnchor_failure_le hP hk hε0 hε1 hpart hj c σ hcov
    have hmap : (metricStepPMF P hP F k ε j c).toOuterMeasure
        {cands | ∀ x ∈ cands, ¬ Good (j + 1) (Fin.snoc c x)} ≤
        (iid μ (metricSampleCount k ε)).toOuterMeasure
          {samples | ∀ q ∈ List.ofFn samples ++ List.ofFn c, ¬ GoodAnchor q} := by
      unfold metricStepPMF
      rw [PMF.toOuterMeasure_map_apply]
      refine (iid μ (metricSampleCount k ε)).toOuterMeasure.mono ?_
      intro samples hsamples q hq hgood
      rcases hgood with ⟨r, hr_uncov, hr_bound⟩
      have hmin_pos : (∅ : Finset X).card < min k F.card := by
        simp only [Finset.card_empty]
        exact lt_min hk hF.card_pos
      obtain ⟨f, hfA, _, hfd⟩ := exists_mem_kNearestFacilities_notMem_le
        (hcOpt_mem r) (Finset.notMem_empty _) hmin_pos (q := q)
      have hf_cands : f ∈ (List.ofFn samples ++ List.ofFn c).flatMap
          fun q' ↦ (kNearestFacilities F k q').toList :=
        List.mem_flatMap.mpr ⟨q, hq, Finset.mem_toList.mpr hfA⟩
      have hf_good : Good (j + 1) (Fin.snoc c f) := by
        refine ⟨?_, ⟨⟨Fin.snoc σ r, snoc_injective_of_notMem_range σ.injective hr_uncov⟩, ?_⟩⟩
        · intro m
          refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · simpa using kNearestFacilities_subset F k q hfA
          · simpa using hcF i
        · intro m
          refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · simpa using hr_bound f hfd
          · simpa using hcov i
      exact hsamples f hf_cands hf_good
    exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hmap) hfail
  have hfail_all := iteratedBranchListPMF_failure_le hGood0
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ))) k hstep
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hhalf : (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2 := by field_simp [hkpos.ne']
  rw [hhalf] at hfail_all
  set Target : Set (List (Fin k → X)) :=
    {L | ∃ c ∈ L, (∀ j : Fin k, c j ∈ F) ∧
      permClusteringCost c O ≤
        (3 + ε) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          (fun i ↦ optClusterCostFin F hF (O i))}
  have hsub_compl : Targetᶜ ⊆ {L | ∀ c ∈ L, ¬ Good k c} := by
    intro L hL c hcL ⟨hcF, σ, hcov⟩
    apply hL
    refine ⟨c, hcL, hcF, ?_⟩
    let π : Equiv.Perm (Fin k) :=
      Equiv.ofBijective σ (Finite.injective_iff_bijective.mp σ.injective)
    have hπ : ∀ j : Fin k, π j = σ j := fun _ ↦ rfl
    have hmin := minLoad_approx_of_propertyI hk (by norm_num : (0 : ℝ) ≤ 3) hε0.le (π := π)
      (opt := opt) fun j ↦ by simpa [hπ, TOT] using hcov j
    have hopt_eq_fun : opt = fun i ↦ optClusterCostFin F hF (O i) := funext hcOpt_eq
    simpa [hopt_eq_fun] using hmin
  have hcompl_le : ((metricCenterListPMF P hP F k ε).toOuterMeasure Targetᶜ).toReal ≤ 1 / 2 :=
    le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((metricCenterListPMF P hP F k ε).toOuterMeasure.mono hsub_compl)) hfail_all
  have hadd := toOuterMeasure_toReal_add_compl (metricCenterListPMF P hP F k ε) Target
  linarith

/-- **Distinct-center strengthening of Theorem `thm:metric_centers`**: whenever `k ≤ F.card` and
the target partition `O` is realized by `k` *distinct* facilities `cOpt : Fin k → X` in `F` (as in
every feasible FMLkC solution `(C*, φ*)` in Theorem `thm:fpt_approx`), `metricCenterListPMF`
outputs with probability at least $1/2$ an *injective* $k$-tuple `c ∈ L` in `F` whose minimum-load
cost on `O` is at most $(3 + \epsilon) \max_i \mathrm{cost}_{c_i^*}(O_i)$. -/
theorem metricCenterListPMF_distinct_spec [DecidableEq X] (P : Finset X) (hP : P.Nonempty)
    (F : Finset X) {k : ℕ} (hk : 0 < k) (hkF : k ≤ F.card) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (O : Fin k → Finset X) (hpart : IsPartitionOf P O)
    (cOpt : Fin k → X) (hcOpt_mem : ∀ i : Fin k, cOpt i ∈ F) (hcOpt_inj : Function.Injective cOpt) :
    (1 / 2 : ℝ) ≤
      ((metricCenterListPMF P hP F k ε).toOuterMeasure
        {L | ∃ c ∈ L, Function.Injective c ∧ (∀ j : Fin k, c j ∈ F) ∧
          permClusteringCost c O ≤
            (3 + ε) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
              (fun i ↦ clusterCost (cOpt i) (O i))}).toReal := by
  classical
  set opt : Fin k → ℝ := fun i ↦ clusterCost (cOpt i) (O i)
  set TOT : ℝ := ∑ i : Fin k, opt i
  set Good : (j : ℕ) → (Fin j → X) → Prop := fun j c ↦
    Function.Injective c ∧ (∀ m : Fin j, c m ∈ F) ∧
      ∃ σ : Fin j ↪ Fin k,
        (∀ m : Fin j, ∀ r : Fin k, r ∉ Set.range σ → c m ≠ cOpt r) ∧
        ∀ m : Fin j,
          clusterCost (c m) (O (σ m)) ≤
            (3 + ε / 2) * opt (σ m) + (ε / (2 * (k : ℝ))) * TOT
  have hGood0 : Good 0 Fin.elim0 :=
    ⟨fun a ↦ Fin.elim0 a, fun m ↦ Fin.elim0 m,
      ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun m ↦ Fin.elim0 m, fun m ↦ Fin.elim0 m⟩⟩
  have hstep : ∀ j < k, ∀ c : Fin j → X, Good j c →
      ((metricStepPMF P hP F k ε j c).toOuterMeasure
        {cands | ∀ x ∈ cands, ¬ Good (j + 1) (Fin.snoc c x)}).toReal ≤ 1 / (2 * (k : ℝ)) := by
    intro j hj c ⟨hc_inj, hcF, σ, hno_coll, hcov⟩
    set μ : PMF X :=
      if j = 0 then uniformOfFinset P hP
      else weightedFinsetPMF P hP (pointSetDist (Finset.univ.image c))
        fun x _ ↦ pointSetDist_nonneg _ x
    set GoodAnchor : X → Prop := fun q ↦
      ∃ r : Fin k, r ∉ Set.range σ ∧
        ∀ f : X, dist q f ≤ dist q (cOpt r) →
          clusterCost f (O r) ≤ (3 + ε / 2) * opt r + (ε / (2 * (k : ℝ))) * TOT
    have hfail := metricStep_goodAnchor_failure_le hP hk hε0 hε1 hpart hj c σ hcov
    have hmap : (metricStepPMF P hP F k ε j c).toOuterMeasure
        {cands | ∀ x ∈ cands, ¬ Good (j + 1) (Fin.snoc c x)} ≤
        (iid μ (metricSampleCount k ε)).toOuterMeasure
          {samples | ∀ q ∈ List.ofFn samples ++ List.ofFn c, ¬ GoodAnchor q} := by
      unfold metricStepPMF
      rw [PMF.toOuterMeasure_map_apply]
      refine (iid μ (metricSampleCount k ε)).toOuterMeasure.mono ?_
      intro samples hsamples q hq hgood
      rcases hgood with ⟨r, hr_uncov, hr_bound⟩
      set U : Finset (Fin k) := Finset.univ.filter fun r' ↦ r' ∉ Set.range σ
      have hrU : r ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_uncov⟩
      set B : Finset X := Finset.univ.image c ∪ (U.erase r).image cOpt
      have hU_card : U.card = k - j := by
        have hcompl_eq : Uᶜ = Finset.univ.image σ := by
          ext i
          simp [U, Set.mem_range]
        have hadd := Finset.card_add_card_compl U
        rw [hcompl_eq, Finset.card_image_of_injective _ σ.injective,
          Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hadd
        omega
      have hB_card : B.card < min k F.card := by
        have h1 : B.card ≤ (Finset.univ.image c).card + ((U.erase r).image cOpt).card :=
          Finset.card_union_le _ _
        have h2 : (Finset.univ.image c).card ≤ j := le_trans Finset.card_image_le (by simp)
        have h3 : ((U.erase r).image cOpt).card ≤ (U.erase r).card := Finset.card_image_le
        have h4 : (U.erase r).card = k - j - 1 := by
          rw [Finset.card_erase_of_mem hrU, hU_card]
        omega
      have hcOpt_notB : cOpt r ∉ B := by
        simp only [B, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_erase, not_or, not_exists, not_and]
        refine ⟨fun m hm ↦ hno_coll m r hr_uncov hm, fun r' hr' hr'eq ↦ hr'.1 (hcOpt_inj hr'eq)⟩
      obtain ⟨f, hfA, hfB, hfd⟩ := exists_mem_kNearestFacilities_notMem_le
        (hcOpt_mem r) hcOpt_notB hB_card (q := q)
      have hf_not_c : f ∉ Set.range c := by
        rintro ⟨m, hm⟩
        exact hfB (Finset.mem_union_left _ (hm ▸ Finset.mem_image_of_mem c (Finset.mem_univ m)))
      have hf_not_opt : ∀ r' : Fin k, r' ∉ Set.range σ → r' ≠ r → f ≠ cOpt r' := by
        intro r' hr' hr'ne hm
        have hr'U : r' ∈ U.erase r :=
          Finset.mem_erase.mpr ⟨hr'ne, Finset.mem_filter.mpr ⟨Finset.mem_univ r', hr'⟩⟩
        exact hfB (Finset.mem_union_right _ (hm ▸ Finset.mem_image_of_mem cOpt hr'U))
      have hf_cands : f ∈ (List.ofFn samples ++ List.ofFn c).flatMap
          fun q' ↦ (kNearestFacilities F k q').toList :=
        List.mem_flatMap.mpr ⟨q, hq, Finset.mem_toList.mpr hfA⟩
      have hf_good : Good (j + 1) (Fin.snoc c f) := by
        refine ⟨snoc_injective_of_notMem_range hc_inj hf_not_c, ?_,
          ⟨⟨Fin.snoc σ r, snoc_injective_of_notMem_range σ.injective hr_uncov⟩, ?_, ?_⟩⟩
        · intro m
          refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · simpa using kNearestFacilities_subset F k q hfA
          · simpa using hcF i
        · intro m r' hr'
          have hr'_not_σ : r' ∉ Set.range σ := fun ⟨i, hi⟩ ↦
            hr' ⟨i.castSucc, by simpa using hi⟩
          have hr'_ne_r : r' ≠ r := fun heq ↦
            hr' ⟨Fin.last j, by simpa using heq.symm⟩
          refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · simpa using hf_not_opt r' hr'_not_σ hr'_ne_r
          · simpa using hno_coll i r' hr'_not_σ
        · intro m
          refine Fin.lastCases ?_ (fun i ↦ ?_) m
          · simpa using hr_bound f hfd
          · simpa using hcov i
      exact hsamples f hf_cands hf_good
    exact le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) hmap) hfail
  have hfail_all := iteratedBranchListPMF_failure_le hGood0
    (by positivity : (0 : ℝ) ≤ 1 / (2 * (k : ℝ))) k hstep
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hhalf : (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2 := by field_simp [hkpos.ne']
  rw [hhalf] at hfail_all
  set Target : Set (List (Fin k → X)) :=
    {L | ∃ c ∈ L, Function.Injective c ∧ (∀ j : Fin k, c j ∈ F) ∧
      permClusteringCost c O ≤
        (3 + ε) * Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          (fun i ↦ clusterCost (cOpt i) (O i))}
  have hsub_compl : Targetᶜ ⊆ {L | ∀ c ∈ L, ¬ Good k c} := by
    intro L hL c hcL ⟨hc_inj, hcF, σ, _, hcov⟩
    apply hL
    refine ⟨c, hcL, hc_inj, hcF, ?_⟩
    let π : Equiv.Perm (Fin k) :=
      Equiv.ofBijective σ (Finite.injective_iff_bijective.mp σ.injective)
    have hπ : ∀ j : Fin k, π j = σ j := fun _ ↦ rfl
    exact minLoad_approx_of_propertyI hk (by norm_num : (0 : ℝ) ≤ 3) hε0.le (π := π)
      (opt := opt) fun j ↦ by simpa [hπ, TOT] using hcov j
  have hcompl_le : ((metricCenterListPMF P hP F k ε).toOuterMeasure Targetᶜ).toReal ≤ 1 / 2 :=
    le_trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      ((metricCenterListPMF P hP F k ε).toOuterMeasure.mono hsub_compl)) hfail_all
  have hadd := toOuterMeasure_toReal_add_compl (metricCenterListPMF P hP F k ε) Target
  linarith

end MetricCenterAlgorithm

section DistinctCenterCounterexample

/-- Concrete witness on `ℝ` showing that for an arbitrary `2`-partition whose optimal facilities in
`F` coincide (`F = {0, 1000}`, `O 0 = {-1}`, `O 1 = {1}`), no *distinct* pair of facilities in `F`
achieves `(3 + 1 / 2) * max_i optClusterCostFin F hF (O i)`. Consequently `thm:metric_centers`
holds for $k$-tuples in `F` (`metricCenterListPMF_spec`), whereas distinctness requires distinct
optimal centers (`metricCenterListPMF_distinct_spec`). -/
theorem not_metric_centers_distinct_of_repeated_opt :
    let F : Finset ℝ := {(0 : ℝ), 1000}
    let P : Finset ℝ := {(-1 : ℝ), 1}
    let O : Fin 2 → Finset ℝ := fun i ↦ if i = 0 then {(-1 : ℝ)} else {(1 : ℝ)}
    have hF : F.Nonempty := ⟨0, by simp [F]⟩
    IsPartitionOf P O ∧
      ∀ c : Fin 2 → ℝ, Function.Injective c → (∀ j : Fin 2, c j ∈ F) →
        (3 + (1 / 2 : ℝ)) *
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩)
            (fun i ↦ optClusterCostFin F hF (O i)) < permClusteringCost c O := by
  intro F P O hF
  refine ⟨isPartitionOf_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [O] <;> norm_num
  · intro x
    simp only [O, P, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
    · rintro ⟨i, hi⟩
      fin_cases i <;> simp_all
  · intro c hc_inj hcF
    have hopt0 : optClusterCostFin F hF (O 0) ≤ 1 := by
      calc optClusterCostFin F hF (O 0)
          ≤ clusterCost 0 (O 0) := optClusterCostFin_le F hF (O 0) (by simp [F])
        _ = 1 := by simp [clusterCost_eq_sum, O]
    have hopt1 : optClusterCostFin F hF (O 1) ≤ 1 := by
      calc optClusterCostFin F hF (O 1)
          ≤ clusterCost 0 (O 1) := optClusterCostFin_le F hF (O 1) (by simp [F])
        _ = 1 := by simp [clusterCost_eq_sum, O]
    have hsup_le : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by decide⟩⟩)
        (fun i ↦ optClusterCostFin F hF (O i)) ≤ 1 := by
      rw [Finset.sup'_le_iff]
      intro i _
      fin_cases i
      · exact hopt0
      · exact hopt1
    have h1000 : ∃ j : Fin 2, c j = 1000 := by
      have h0 := hcF 0
      have h1 := hcF 1
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at h0 h1
      rcases h0 with h0 | h0
      · rcases h1 with h1 | h1
        · exact False.elim (by have := hc_inj (h0.trans h1.symm); exact absurd this (by decide))
        · exact ⟨1, h1⟩
      · exact ⟨0, h0⟩
    obtain ⟨j0, hj0⟩ := h1000
    have hge : (999 : ℝ) ≤ permClusteringCost c O := by
      obtain ⟨π, hπ⟩ := exists_perm_clusteringCost_eq c O
      rw [hπ]
      have hcl : (999 : ℝ) ≤ clusterCost (c j0) (O (π j0)) := by
        rw [hj0, clusterCost_eq_sum]
        generalize π j0 = r
        fin_cases r
        · simp [O, Real.dist_eq]; norm_num
        · simp [O, Real.dist_eq]; norm_num
      exact le_trans hcl (clusterCost_le_clusteringCost c (O ∘ π) j0)
    linarith

end DistinctCenterCounterexample

end Papers.arxiv_2107_09481
