module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import Papers.arxiv_2102_08476.BlackboardDisj
public import CslibFrontier.Computability.Streaming.MultiPass
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2: Multi-Pass Space Lower Bound for `e^{1 - 1/k}`-Approximation of `UC`

This module formalizes Section 5.2 of McGregor, Tench, and Vu (arXiv:2102.08476):
* **Calculus Lemma (`main.tex:541-543`)**: `ucExpFn k n ℓ = (ℓ / k) * exp(-(ℓ - 1) / k) * n` is
  increasing on `(-∞, k]` and decreasing on `[k, +∞)`, attaining its global maximum at `ℓ = k`.
* **Theorem `thm:lower-bound-1` (`main.tex:518-563`)**: via a random-partition reduction from
  `k`-player unique set disjointness `DISJ(m, k)` (`BlackboardDisj.lean`) and Hoeffding's
  inequality over `n = O(ε⁻² k log m)` elements, any `p`-pass randomized streaming algorithm
  achieving an approximation factor strictly better than `exp (1 - 1 / k) / (1 + ε)` for
  `Max Unique Coverage` (either set output or value output) with error at most `1 / 512` requires
  `Ω(m / (p * k ^ 2))` bits of space (`m ≤ 100 * p * k ^ 2 * b`).

## Main definitions

* `Papers.arxiv_2102_08476.ucExpFn`: expected unique-coverage upper bound `g(ℓ)`.

## Main results

* `Papers.arxiv_2102_08476.hasDerivAt_ucExpFn`,
  `Papers.arxiv_2102_08476.ucExpFn_monotoneOn`,
  `Papers.arxiv_2102_08476.ucExpFn_antitoneOn`,
  `Papers.arxiv_2102_08476.ucExpFn_le_at_k`: Calculus Lemma (`main.tex:541-543`).
* `Papers.arxiv_2102_08476.theorem_lower_bound_1`,
  `Papers.arxiv_2102_08476.theorem_lower_bound_1_val`: Section 5.2 Theorem (`thm:lower-bound-1`).
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Cslib.Streaming Cslib.Probability
open scoped ENNReal

/-! ### Calculus Lemma (`main.tex:541-543`) -/

section CalculusLemma

/-- The upper-bound function `g(ℓ) = (ℓ / k) * exp (-(ℓ - 1) / k) * n` from the Section 5.2
Calculus Lemma (`main.tex:541-543`). -/
noncomputable def ucExpFn (k : ℕ) (n ℓ : ℝ) : ℝ :=
  (ℓ / (k : ℝ)) * Real.exp (-(ℓ - 1) / (k : ℝ)) * n

/-- Derivative of `ucExpFn k n` (`main.tex:547`):
`g'(ℓ) = exp ((1 - ℓ) / k) * (k - ℓ) / k ^ 2 * n`. -/
theorem hasDerivAt_ucExpFn {k : ℕ} (hk : 0 < k) (n ℓ : ℝ) :
    HasDerivAt (ucExpFn k n)
      (Real.exp ((1 - ℓ) / (k : ℝ)) * ((k : ℝ) - ℓ) / (k : ℝ) ^ 2 * n) ℓ := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h1 : HasDerivAt (fun x : ℝ => x / (k : ℝ)) (1 / (k : ℝ)) ℓ :=
    (hasDerivAt_id ℓ).div_const (k : ℝ)
  have harg : HasDerivAt (fun x : ℝ => -(x - 1) / (k : ℝ)) (-1 / (k : ℝ)) ℓ := by
    have ha := ((hasDerivAt_id ℓ).sub_const (1 : ℝ)).neg.div_const (k : ℝ)
    simpa using ha
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x - 1) / (k : ℝ)))
      (Real.exp (-(ℓ - 1) / (k : ℝ)) * (-1 / (k : ℝ))) ℓ := harg.exp
  have h3 : HasDerivAt (ucExpFn k n)
      ((1 / (k : ℝ) * Real.exp (-(ℓ - 1) / (k : ℝ)) +
        ℓ / (k : ℝ) * (Real.exp (-(ℓ - 1) / (k : ℝ)) * (-1 / (k : ℝ)))) * n) ℓ :=
    (h1.mul h2).mul_const n
  convert h3 using 1
  have hneg : -(ℓ - 1) / (k : ℝ) = (1 - ℓ) / (k : ℝ) := by ring
  rw [hneg]
  field_simp [hkR]
  ring

/-- **Calculus Lemma (`main.tex:541-543`, increasing branch)**: `ucExpFn k n` is increasing on
`(-∞, k]`. -/
theorem ucExpFn_monotoneOn {k : ℕ} (hk : 0 < k) {n : ℝ} (hn : 0 ≤ n) :
    MonotoneOn (ucExpFn k n) (Set.Iic (k : ℝ)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Iic _) ?_ ?_ ?_
  · exact fun ℓ _ => (hasDerivAt_ucExpFn hk n ℓ).continuousAt.continuousWithinAt
  · exact fun ℓ _ => (hasDerivAt_ucExpFn hk n ℓ).differentiableAt.differentiableWithinAt
  · intro ℓ hℓ
    rw [(hasDerivAt_ucExpFn hk n ℓ).deriv]
    rw [interior_Iic] at hℓ
    have hsub : 0 ≤ (k : ℝ) - ℓ := by linarith [Set.mem_Iio.mp hℓ]
    positivity

/-- **Calculus Lemma (`main.tex:541-543`, decreasing branch)**: `ucExpFn k n` is decreasing on
`[k, +∞)`. -/
theorem ucExpFn_antitoneOn {k : ℕ} (hk : 0 < k) {n : ℝ} (hn : 0 ≤ n) :
    AntitoneOn (ucExpFn k n) (Set.Ici (k : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
  · exact fun ℓ _ => (hasDerivAt_ucExpFn hk n ℓ).continuousAt.continuousWithinAt
  · exact fun ℓ _ => (hasDerivAt_ucExpFn hk n ℓ).differentiableAt.differentiableWithinAt
  · intro ℓ hℓ
    rw [(hasDerivAt_ucExpFn hk n ℓ).deriv]
    rw [interior_Ici] at hℓ
    have hsub : (k : ℝ) - ℓ ≤ 0 := by linarith [Set.mem_Ioi.mp hℓ]
    have hexp : 0 ≤ Real.exp ((1 - ℓ) / (k : ℝ)) := (Real.exp_pos _).le
    have hden : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg _
    have hnum : Real.exp ((1 - ℓ) / (k : ℝ)) * ((k : ℝ) - ℓ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hexp hsub
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hnum hden) hn

/-- Global maximum of `ucExpFn k n` at `ℓ = k`: `ucExpFn k n ℓ ≤ exp (-((k : ℝ) - 1) / k) * n`. -/
theorem ucExpFn_le_at_k {k : ℕ} (hk : 0 < k) {n : ℝ} (hn : 0 ≤ n) (ℓ : ℝ) :
    ucExpFn k n ℓ ≤ Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * n := by
  have hat : ucExpFn k n (k : ℝ) = Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * n := by
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    simp [ucExpFn, div_self hkR]
  rw [← hat]
  rcases le_total ℓ (k : ℝ) with hle | hge
  · exact ucExpFn_monotoneOn hk hn hle le_rfl hle
  · exact ucExpFn_antitoneOn hk hn le_rfl hge hge

end CalculusLemma

/-! ### Random-Partition Reduction from `DISJ(m, k)` (`main.tex:523-563`) -/

section RandomPartitionReduction

/-- Set `V^i_j` assigned to element `i : Fin m` and player `j : Fin k` under the random partition
`P : Fin n → Fin m → Fin k` (`main.tex:523-526`). -/
private def partSet {n m k : ℕ} (P : Fin n → Fin m → Fin k) (i : Fin m) (j : Fin k) :
    Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n => P v i = j

/-- Stream emitted by player `j : Fin k` on private input `xj` under partition `P`. -/
private def playerStream {n m k : ℕ} (P : Fin n → Fin m → Fin k) (j : Fin k)
    (xj : Fin m → Bool) : List (Finset (Fin n)) :=
  (List.finRange m).filterMap fun i => if xj i then some (partSet P i j) else none

private theorem mem_playerStream_iff {n m k : ℕ} (P : Fin n → Fin m → Fin k) (j : Fin k)
    (xj : Fin m → Bool) (S : Finset (Fin n)) :
    S ∈ playerStream P j xj ↔ ∃ i : Fin m, xj i = true ∧ partSet P i j = S := by
  simp only [playerStream, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    cases h : xj i
    · simp [h] at hi
    · simp only [h, ite_true, Option.some.injEq] at hi
      exact ⟨i, h, hi⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨i, by simp [h]⟩

private theorem mem_concatStreams_playerStream_iff {n m k : ℕ} (P : Fin n → Fin m → Fin k)
    (x : Fin k → Fin m → Bool) (S : Finset (Fin n)) :
    S ∈ concatStreams (playerStream P) x ↔
      ∃ (j : Fin k) (i : Fin m), x j i = true ∧ partSet P i j = S := by
  simp only [mem_concatStreams_iff, mem_playerStream_iff]

private theorem length_playerStream {n m k : ℕ} (P : Fin n → Fin m → Fin k) (j : Fin k)
    (xj : Fin m → Bool) :
    (playerStream P j xj).length = (Finset.univ.filter fun i : Fin m => xj i = true).card := by
  have hlen : ∀ l : List (Fin m),
      (l.filterMap fun i => if xj i then some (partSet P i j) else none).length =
      (l.filter fun i => xj i).length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      cases h : xj a <;> simp [h, ih]
  rw [playerStream, hlen]
  have hnodup : (List.finRange m).Nodup := List.nodup_finRange m
  have hfilt : ((List.finRange m).filter fun i => xj i).toFinset =
      Finset.univ.filter fun i : Fin m => xj i = true := by
    ext i; simp
  rw [← hfilt, List.toFinset_card_of_nodup (hnodup.filter _)]

private theorem length_concatStreams_playerStream_le {n m k : ℕ} (P : Fin n → Fin m → Fin k)
    (x : Fin k → Fin m → Bool) (hprom : DisjNO x ∨ DisjYES x) :
    (concatStreams (playerStream P) x).length ≤ m + k := by
  have hsum : (concatStreams (playerStream P) x).length =
      ∑ i : Fin m, (Finset.univ.filter fun j : Fin k => x j i = true).card := by
    rw [length_concatStreams]
    simp_rw [length_playerStream, Finset.card_filter]
    exact Finset.sum_comm
  rw [hsum]
  rcases hprom with hno | ⟨tstar, _, hother⟩
  · have h1 : ∑ i : Fin m, (Finset.univ.filter fun j : Fin k => x j i = true).card ≤
        ∑ _i : Fin m, 1 := Finset.sum_le_sum fun i _ => hno i
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
    omega
  · rw [← Finset.add_sum_erase Finset.univ _ (mem_univ tstar)]
    have ht : (Finset.univ.filter fun j : Fin k => x j tstar = true).card ≤ k :=
      (Finset.card_filter_le _ _).trans_eq (by simp)
    have hr : ∑ i ∈ Finset.univ.erase tstar,
          (Finset.univ.filter fun j : Fin k => x j i = true).card ≤ m := by
      calc ∑ i ∈ Finset.univ.erase tstar,
              (Finset.univ.filter fun j : Fin k => x j i = true).card
          ≤ ∑ _i ∈ Finset.univ.erase tstar, 1 :=
            Finset.sum_le_sum fun i hi => hother i (mem_erase.mp hi).1
        _ = (Finset.univ.erase tstar).card := by simp
        _ ≤ m := (Finset.card_erase_le).trans_eq (by simp)
    omega

/-- **YES Instance (`main.tex:560`)**: for every partition `P` and every `DisjYES x`, the unique
shared index `i*` contributes `k` pairwise-disjoint sets covering `[n]` uniquely, so
`maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset = n`. -/
private theorem maxUniqueCoverage_yes {n m k : ℕ} (P : Fin n → Fin m → Fin k)
    (x : Fin k → Fin m → Bool) (hyes : DisjYES x) :
    maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset = n := by
  obtain ⟨tstar, hall, _⟩ := hyes
  apply le_antisymm
  · obtain ⟨C, _, _, hEq⟩ :=
      exists_opt_maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset
    rw [← hEq]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · let C : Finset (Finset (Fin n)) := Finset.univ.image fun j : Fin k => partSet P tstar j
    have hCsub : C ⊆ (concatStreams (playerStream P) x).toFinset := by
      intro S hS
      obtain ⟨j, _, rfl⟩ := mem_image.mp hS
      rw [List.mem_toFinset, mem_concatStreams_playerStream_iff]
      exact ⟨j, tstar, hall j, rfl⟩
    have hCcard : C.card ≤ k := (Finset.card_image_le).trans_eq (by simp)
    have huc : uniquelyCovered C = Finset.univ := by
      ext v
      simp only [mem_uniquelyCovered_iff_existsUnique, mem_univ, iff_true]
      refine ⟨partSet P tstar (P v tstar),
        ⟨mem_image_of_mem _ (mem_univ _), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, fun S ⟨hSC, hvS⟩ => ?_⟩
      obtain ⟨j, _, rfl⟩ := mem_image.mp hSC
      have hvj : P v tstar = j := (mem_filter.mp hvS).2
      rw [hvj]
    have hle : (uniquelyCovered C).card ≤
        maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset :=
      card_uniquelyCovered_le_maxUniqueCoverage hCsub hCcard
    rw [huc, card_univ, Fintype.card_fin] at hle
    exact hle

/-- Cardinality of nonempty subsets of `Fin m` of size at most `k` is at most `(m + 1) ^ k`. -/
private theorem card_powerset_le_k (m k : ℕ) :
    ((Finset.univ : Finset (Fin m)).powerset.filter fun I => 1 ≤ I.card ∧ I.card ≤ k).card ≤
      (m + 1) ^ k := by
  let sub := (Finset.univ : Finset (Fin m)).powerset.filter fun I => 1 ≤ I.card ∧ I.card ≤ k
  let f : {I // I ∈ sub} → (Fin k → Option (Fin m)) := fun ⟨I, hI⟩ r =>
    if hr : r.val < I.card then some (I.orderEmbOfFin rfl ⟨r.val, hr⟩) else none
  have hf_inj : Function.Injective f := by
    intro ⟨I₁, hI₁⟩ ⟨I₂, hI₂⟩ hEq
    have hle₁ : I₁.card ≤ k := (mem_filter.mp hI₁).2.2
    have hle₂ : I₂.card ≤ k := (mem_filter.mp hI₂).2.2
    refine Subtype.ext ?_
    ext a
    have hmem (I : Finset (Fin m)) (hI : I ∈ sub) (hle : I.card ≤ k) :
        a ∈ I ↔ ∃ r : Fin k, f ⟨I, hI⟩ r = some a := by
      constructor
      · intro ha
        have hrng : a ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact ha
        obtain ⟨idx, hidx⟩ := hrng
        refine ⟨⟨idx.val, idx.isLt.trans_le hle⟩, ?_⟩
        simp only [f, dite_eq_left idx.isLt, hidx]
      · rintro ⟨r, hr⟩
        simp only [f] at hr
        by_cases hlt : r.val < I.card
        · simp only [dite_eq_left hlt, Option.some.injEq] at hr
          rw [← hr]
          exact Finset.orderEmbOfFin_mem I rfl ⟨r.val, hlt⟩
        · simp only [dite_eq_right hlt] at hr
          cases hr
    rw [hmem I₁ hI₁ hle₁, hmem I₂ hI₂ hle₂, hEq]
  have hcard1 : sub.card = Fintype.card {I // I ∈ sub} := (Fintype.card_coe sub).symm
  rw [hcard1]
  calc Fintype.card {I // I ∈ sub}
      ≤ Fintype.card (Fin k → Option (Fin m)) := Fintype.card_le_of_injective f hf_inj
    _ = (m + 1) ^ k := by simp [Fintype.card_option, Fintype.card_fin]

/-- Single-element probability that `a : Fin m → Fin k` agrees with `jOf` on exactly one index
`i ∈ I`: equals `(|I| / k) * (1 - 1 / k) ^ (|I| - 1)` (`main.tex:532`). -/
private theorem expect_unique_hit {m k : ℕ} [Nonempty (Fin k)] (hk : 1 ≤ k)
    (jOf : Fin m → Fin k) (I : Finset (Fin m)) (hI1 : 1 ≤ I.card) :
    ∑ a : Fin m → Fin k,
        ((PMF.uniformOfFintype (Fin m → Fin k)) a).toReal *
          (if (I.filter fun i => a i = jOf i).card = 1 then (1 : ℝ) else 0) =
      ((I.card : ℝ) / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (I.card - 1) := by
  classical
  let hitSet : Finset (Fin m → Fin k) :=
    Finset.univ.filter fun a => (I.filter fun i => a i = jOf i).card = 1
  let fiber (i0 : Fin m) : Finset (Fin m → Fin k) :=
    Finset.univ.filter fun a => a i0 = jOf i0 ∧ ∀ i ∈ I.erase i0, a i ≠ jOf i
  have hhit_eq : hitSet = I.biUnion fiber := by
    ext a
    simp only [hitSet, fiber, mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · intro h1
      obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h1
      have hmem : i0 ∈ I.filter fun i => a i = jOf i := by rw [hi0]; exact mem_singleton_self i0
      obtain ⟨hi0I, ha0⟩ := mem_filter.mp hmem
      refine ⟨i0, hi0I, ha0, fun i hi hEq => ?_⟩
      have hmi : i ∈ I.filter fun j => a j = jOf j :=
        mem_filter.mpr ⟨(mem_erase.mp hi).2, hEq⟩
      rw [hi0, mem_singleton] at hmi
      exact (mem_erase.mp hi).1 hmi
    · rintro ⟨i0, hi0I, ha0, hrest⟩
      have heq : (I.filter fun i => a i = jOf i) = {i0} := by
        ext i; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hiI, hai⟩
          by_contra hne
          exact hrest i (mem_erase.mpr ⟨hne, hiI⟩) hai
        · rintro rfl; exact ⟨hi0I, ha0⟩
      rw [heq, card_singleton]
  have hdisj : (I : Set (Fin m)).PairwiseDisjoint fiber := by
    intro i1 hi1 i2 hi2 hne
    change Disjoint (fiber i1) (fiber i2)
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    have h1 := (mem_filter.mp ha1).2
    have h2 := (mem_filter.mp ha2).2
    exact h1.2 i2 (mem_erase.mpr ⟨hne.symm, hi2⟩) h2.1
  have hfiber_card (i0 : Fin m) (hi0I : i0 ∈ I) :
      (fiber i0).card = (k - 1) ^ (I.card - 1) * k ^ (m - I.card) := by
    let S (i : Fin m) : Finset (Fin k) :=
      if i = i0 then {jOf i0}
      else if i ∈ I.erase i0 then Finset.univ.erase (jOf i)
      else Finset.univ
    have hfeq : fiber i0 = Fintype.piFinset S := by
      ext a
      simp only [fiber, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro ⟨ha0, hrest⟩ i
        simp only [S]
        split_ifs with h1 h2
        · subst h1; exact mem_singleton.mpr ha0
        · exact mem_erase.mpr ⟨hrest i h2, mem_univ _⟩
        · exact mem_univ _
      · intro hall
        refine ⟨?_, fun i hi => ?_⟩
        · have h0 := hall i0
          simp only [S, ite_true, mem_singleton] at h0
          exact h0
        · have hi' := hall i
          have hne : i ≠ i0 := (mem_erase.mp hi).1
          simp only [S, ite_eq_right hne, ite_eq_left hi] at hi'
          exact (mem_erase.mp hi').1
    rw [hfeq, Fintype.card_piFinset]
    have hprod_split : ∏ i : Fin m, (S i).card =
        (S i0).card * (∏ i ∈ I.erase i0, (S i).card) * (∏ i ∈ Finset.univ \ I, (S i).card) := by
      have hu : Finset.univ = I ∪ (Finset.univ \ I) := by ext x; simp
      have hd : Disjoint I (Finset.univ \ I) := disjoint_sdiff_self_right
      conv_lhs => rw [hu]
      rw [Finset.prod_union hd, ← Finset.mul_prod_erase I _ hi0I]
    rw [hprod_split]
    have h1 : (S i0).card = 1 := by simp [S]
    have h2 : ∏ i ∈ I.erase i0, (S i).card = (k - 1) ^ (I.card - 1) := by
      have hpt : ∀ i ∈ I.erase i0, (S i).card = k - 1 := fun i hi => by
        have hne : i ≠ i0 := (mem_erase.mp hi).1
        simp only [S, ite_eq_right hne, ite_eq_left hi, card_erase_of_mem (mem_univ _),
          card_univ, Fintype.card_fin]
      rw [Finset.prod_congr rfl hpt, Finset.prod_const, card_erase_of_mem hi0I]
    have h3 : ∏ i ∈ Finset.univ \ I, (S i).card = k ^ (m - I.card) := by
      have hpt : ∀ i ∈ Finset.univ \ I, (S i).card = k := fun i hi => by
        have hnotI : i ∉ I := (mem_sdiff.mp hi).2
        have hne : i ≠ i0 := fun h => hnotI (h ▸ hi0I)
        have hne' : i ∉ I.erase i0 := fun h => hnotI (mem_erase.mp h).2
        simp only [S, ite_eq_right hne, ite_eq_right hne', card_univ, Fintype.card_fin]
      rw [Finset.prod_congr rfl hpt, Finset.prod_const,
        card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin]
    rw [h1, h2, h3, one_mul]
  have hhit_card : hitSet.card = I.card * (k - 1) ^ (I.card - 1) * k ^ (m - I.card) := by
    rw [hhit_eq, Finset.card_biUnion hdisj, Finset.sum_congr rfl hfiber_card, Finset.sum_const,
      smul_eq_mul, mul_assoc]
  have hsum_eq : ∑ a : Fin m → Fin k,
        ((PMF.uniformOfFintype (Fin m → Fin k)) a).toReal *
          (if (I.filter fun i => a i = jOf i).card = 1 then (1 : ℝ) else 0) =
      (hitSet.card : ℝ) / ((k : ℝ) ^ m) := by
    have hcard_tot : (Fintype.card (Fin m → Fin k) : ℝ) = (k : ℝ) ^ m := by
      simp [Fintype.card_fin]
    have hpt (a : Fin m → Fin k) :
        ((PMF.uniformOfFintype (Fin m → Fin k)) a).toReal *
          (if (I.filter fun i => a i = jOf i).card = 1 then (1 : ℝ) else 0) =
        if a ∈ hitSet then ((k : ℝ) ^ m)⁻¹ else 0 := by
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard_tot]
      by_cases h : (I.filter fun i => a i = jOf i).card = 1
      · have hm : a ∈ hitSet := mem_filter.mpr ⟨mem_univ _, h⟩
        simp [h, hm]
      · have hm : a ∉ hitSet := fun hx => h (mem_filter.mp hx).2
        simp [h, hm]
    simp_rw [hpt]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, div_eq_mul_inv]
  rw [hsum_eq, hhit_card]
  have hIm : I.card ≤ m := (Finset.card_le_univ I).trans_eq (Fintype.card_fin m)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hkm : (k : ℝ) ^ m = (k : ℝ) * (k : ℝ) ^ (I.card - 1) * (k : ℝ) ^ (m - I.card) := by
    rw [← pow_succ', ← pow_add]
    congr 1; omega
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
  have hone : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hkpos.ne']
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hsub, hkm, hone, div_pow]
  field_simp [hkpos.ne']

/-- **NO Instance Concentration (`main.tex:530-558`)**: under `DisjNO x` and uniform `P`, the
probability that `maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset` exceeds
`(1 + ε) * exp (-((k : ℝ) - 1) / k) * n` is at most
`(m + 1) ^ k * exp (-2 * n * (ε * exp (-((k : ℝ) - 1) / k)) ^ 2)`. -/
private theorem prob_maxUniqueCoverage_no_gt {n m k : ℕ} [Nonempty (Fin k)]
    (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (x : Fin k → Fin m → Bool) (hno : DisjNO x) :
    let ν : PMF (Fin n → Fin m → Fin k) :=
      PMF.pi fun _ : Fin n => PMF.uniformOfFintype (Fin m → Fin k)
    let γ : ℝ := ε * Real.exp (-((k : ℝ) - 1) / (k : ℝ))
    (ν.toOuterMeasure {P | (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) <
        (maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset : ℝ)}).toReal ≤
      ((m + 1 : ℝ) ^ k) * Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
  classical
  intro ν γ
  let jOf (i : Fin m) : Fin k :=
    if h : ∃ j : Fin k, x j i = true then Classical.choose h else ⟨0, hk⟩
  have hjOf_unique {j : Fin k} {i : Fin m} (hx : x j i = true) : j = jOf i := by
    have hex : ∃ j' : Fin k, x j' i = true := ⟨j, hx⟩
    have hch : x (jOf i) i = true := by
      simp only [jOf, dite_eq_left hex]; exact Classical.choose_spec hex
    have hle := hno i
    by_contra hne
    have hsub : ({j, jOf i} : Finset (Fin k)) ⊆ Finset.univ.filter fun j' => x j' i = true := by
      intro j' hj'
      rcases mem_insert.mp hj' with rfl | hj''
      · exact mem_filter.mpr ⟨mem_univ _, hx⟩
      · rw [mem_singleton.mp hj'']; exact mem_filter.mpr ⟨mem_univ _, hch⟩
    have h2 : 2 ≤ (Finset.univ.filter fun j' => x j' i = true).card := by
      calc 2 = ({j, jOf i} : Finset (Fin k)).card := (card_pair hne).symm
        _ ≤ _ := card_le_card hsub
    omega
  let sub := (Finset.univ : Finset (Fin m)).powerset.filter fun I => 1 ≤ I.card ∧ I.card ≤ k
  let badI (I : Finset (Fin m)) : Set (Fin n → Fin m → Fin k) :=
    {P | (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) ≤
      ∑ v : Fin n, if (I.filter fun i => P v i = jOf i).card = 1 then (1 : ℝ) else 0}
  have hsub_event :
      {P : Fin n → Fin m → Fin k |
        (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) <
          (maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset : ℝ)} ⊆
      ⋃ I ∈ sub, badI I := by
    intro P hP
    simp only [Set.mem_ofPred_eq] at hP
    have hpos : 0 < maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset := by
      have h0 : (0 : ℝ) ≤ (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) := by
        positivity
      exact_mod_cast (h0.trans_lt hP)
    obtain ⟨C, hCsub, hCk, hCuc⟩ :=
      exists_opt_maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset
    have hCne : C.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, uniquelyCovered_empty, card_empty] at hCuc
      omega
    have hexI (S : Finset (Fin n)) (hS : S ∈ C) : ∃ i : Fin m, partSet P i (jOf i) = S := by
      have hSm := List.mem_toFinset.mp (hCsub hS)
      obtain ⟨j, i, hxji, hEq⟩ := (mem_concatStreams_playerStream_iff P x S).mp hSm
      exact ⟨i, by rw [← hjOf_unique hxji, hEq]⟩
    let iOf (S : Finset (Fin n)) : Fin m :=
      if h : S ∈ C then Classical.choose (hexI S h) else
        Classical.choose (hexI hCne.choose hCne.choose_spec)
    have hiOf_spec {S : Finset (Fin n)} (hS : S ∈ C) : partSet P (iOf S) (jOf (iOf S)) = S := by
      simp only [iOf, dite_eq_left hS]
      exact Classical.choose_spec (hexI S hS)
    let I : Finset (Fin m) := C.image iOf
    have hI_mem : I ∈ sub := by
      simp only [sub, mem_filter, mem_powerset]
      refine ⟨subset_univ _, ?_, (Finset.card_image_le).trans hCk⟩
      exact Finset.Nonempty.card_pos (hCne.image iOf)
    refine Set.mem_iUnion₂.mpr ⟨I, hI_mem, ?_⟩
    simp only [badI, Set.mem_ofPred_eq]
    have huc_le : ((uniquelyCovered C).card : ℝ) ≤
        ∑ v : Fin n, if (I.filter fun i => P v i = jOf i).card = 1 then (1 : ℝ) else 0 := by
      have hcard_eq : ((Finset.univ.filter fun v : Fin n =>
            (I.filter fun i => P v i = jOf i).card = 1).card : ℝ) =
          ∑ v : Fin n, if (I.filter fun i => P v i = jOf i).card = 1 then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
      rw [← hcard_eq]
      exact_mod_cast Finset.card_le_card fun v hv => by
        obtain ⟨S0, ⟨hS0C, hvS0⟩, huniq⟩ := mem_uniquelyCovered_iff_existsUnique.mp hv
        refine mem_filter.mpr ⟨mem_univ _, Finset.card_eq_one.mpr ⟨iOf S0, ?_⟩⟩
        ext i
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hiI, hvi⟩
          obtain ⟨S1, hS1C, rfl⟩ := mem_image.mp hiI
          have hvS1 : v ∈ S1 := by
            rw [← hiOf_spec hS1C]; exact mem_filter.mpr ⟨mem_univ _, hvi⟩
          have hS10 : S1 = S0 := huniq S1 ⟨hS1C, hvS1⟩
          rw [hS10]
        · rintro rfl
          refine ⟨mem_image_of_mem iOf hS0C, ?_⟩
          have hv' : v ∈ partSet P (iOf S0) (jOf (iOf S0)) := by rw [hiOf_spec hS0C]; exact hvS0
          exact (mem_filter.mp hv').2
    rw [← hCuc] at hP
    exact hP.le.trans huc_le
  have hper_I (I : Finset (Fin m)) (hI : I ∈ sub) :
      (ν.toOuterMeasure (badI I)).toReal ≤ Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
    have hI1 : 1 ≤ I.card := (mem_filter.mp hI).2.1
    let score (_v : Fin n) (a : Fin m → Fin k) : ℝ :=
      if (I.filter fun i => a i = jOf i).card = 1 then 1 else 0
    have hscore : ∀ (v : Fin n) (a : Fin m → Fin k),
        a ∈ (PMF.uniformOfFintype (Fin m → Fin k)).support → score v a ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ a _
      dsimp only [score]; split_ifs <;> simp
    have hmean_one :
        ∑ a : Fin m → Fin k,
            ((PMF.uniformOfFintype (Fin m → Fin k)) a).toReal *
              (if (I.filter fun i => a i = jOf i).card = 1 then (1 : ℝ) else 0) ≤
          Real.exp (-((k : ℝ) - 1) / (k : ℝ)) := by
      have hex := expect_unique_hit hk jOf I hI1
      have hle_exp : (1 - 1 / (k : ℝ)) ^ (I.card - 1) ≤
          Real.exp (-((I.card - 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have hbase : 0 ≤ 1 - 1 / (k : ℝ) := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
          have hdiv : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1 (by positivity)
          linarith
        have hstep : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
          linarith [Real.add_one_le_exp (-(1 / (k : ℝ)))]
        calc (1 - 1 / (k : ℝ)) ^ (I.card - 1)
            ≤ (Real.exp (-(1 / (k : ℝ)))) ^ (I.card - 1) := pow_le_pow_left₀ hbase hstep _
          _ = Real.exp (((I.card - 1 : ℕ) : ℝ) * (-(1 / (k : ℝ)))) := by
                rw [← Real.exp_nat_mul]
          _ = Real.exp (-((I.card - 1 : ℕ) : ℝ) / (k : ℝ)) := by congr 1; ring
      have hcast : ((I.card - 1 : ℕ) : ℝ) = (I.card : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hI1
      have h1 : ((I.card : ℝ) / (k : ℝ)) * (1 - 1 / (k : ℝ)) ^ (I.card - 1) ≤
          ucExpFn k 1 (I.card : ℝ) := by
        rw [ucExpFn, mul_one, ← hcast]
        exact mul_le_mul_of_nonneg_left hle_exp (by positivity)
      have h2 := ucExpFn_le_at_k hk (n := 1) zero_le_one (I.card : ℝ)
      rw [mul_one] at h2
      linarith
    have hmean_sum :
        (∑ v : Fin n, ∑ a : Fin m → Fin k,
            ((PMF.uniformOfFintype (Fin m → Fin k)) a).toReal * score v a) ≤
          Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) := by
      have hconst (v : Fin n) :
          ∑ a : Fin m → Fin k,
              ((PMF.uniformOfFintype (Fin m → Fin k)) a).toReal * score v a ≤
            Real.exp (-((k : ℝ) - 1) / (k : ℝ)) := by
        simpa [score] using hmean_one
      calc ∑ v : Fin n, ∑ a : Fin m → Fin k,
              ((PMF.uniformOfFintype (Fin m → Fin k)) a).toReal * score v a
          ≤ ∑ _v : Fin n, Real.exp (-((k : ℝ) - 1) / (k : ℝ)) :=
            Finset.sum_le_sum fun v _ => hconst v
        _ = Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_comm]
    have hhoeff := PMF.pi_sum_ge_mean_add_card_mul
      (fun _ : Fin n => PMF.uniformOfFintype (Fin m → Fin k)) score hscore
      (γ := γ) (by positivity)
    rw [Fintype.card_fin] at hhoeff
    refine (PMF.toOuterMeasure_toReal_mono ν fun P hP => ?_).trans hhoeff
    simp only [badI, Set.mem_ofPred_eq] at hP ⊢
    have hthr : (∑ v : Fin n, ∑ a : Fin m → Fin k,
        ((PMF.uniformOfFintype (Fin m → Fin k)) a).toReal * score v a) + (n : ℝ) * γ ≤
        (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) := by
      dsimp only [γ]; linarith
    exact hthr.trans hP
  have hunion : (ν.toOuterMeasure (⋃ I ∈ sub, badI I)).toReal ≤
      ∑ I ∈ sub, (ν.toOuterMeasure (badI I)).toReal := by
    have hle_enn : ν.toOuterMeasure (⋃ I ∈ sub, badI I) ≤
        ∑ I ∈ sub, ν.toOuterMeasure (badI I) := by
      have hbi : (⋃ I ∈ sub, badI I) = ⋃ I : {I // I ∈ sub}, badI I.1 := by
        ext P; simp
      rw [hbi]
      calc ν.toOuterMeasure (⋃ I : {I // I ∈ sub}, badI I.1)
          ≤ ∑' I : {I // I ∈ sub}, ν.toOuterMeasure (badI I.1) :=
            MeasureTheory.measure_iUnion_le _
        _ = ∑ I : {I // I ∈ sub}, ν.toOuterMeasure (badI I.1) := tsum_fintype _
        _ = ∑ I ∈ sub, ν.toOuterMeasure (badI I) :=
            Finset.sum_coe_sort sub (fun I => ν.toOuterMeasure (badI I))
    have htop : (∑ I ∈ sub, ν.toOuterMeasure (badI I)) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun I _ => PMF.toOuterMeasure_ne_top ν _
    calc (ν.toOuterMeasure (⋃ I ∈ sub, badI I)).toReal
        ≤ (∑ I ∈ sub, ν.toOuterMeasure (badI I)).toReal := ENNReal.toReal_mono htop hle_enn
      _ = ∑ I ∈ sub, (ν.toOuterMeasure (badI I)).toReal :=
          ENNReal.toReal_sum fun I _ => PMF.toOuterMeasure_ne_top ν _
  calc (ν.toOuterMeasure {P | (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) <
          (maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset : ℝ)}).toReal
      ≤ (ν.toOuterMeasure (⋃ I ∈ sub, badI I)).toReal :=
        PMF.toOuterMeasure_toReal_mono ν hsub_event
    _ ≤ ∑ I ∈ sub, (ν.toOuterMeasure (badI I)).toReal := hunion
    _ ≤ ∑ _I ∈ sub, Real.exp (-2 * (n : ℝ) * γ ^ 2) := Finset.sum_le_sum hper_I
    _ = (sub.card : ℝ) * Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m + 1 : ℝ) ^ k) * Real.exp (-2 * (n : ℝ) * γ ^ 2) := by
        have hsub_le : (sub.card : ℝ) ≤ (m + 1 : ℝ) ^ k := by
          exact_mod_cast card_powerset_le_k m k
        exact mul_le_mul_of_nonneg_right hsub_le (Real.exp_pos _).le

/-- Helper bounding the joint error over `(P, A) ~ ν × μ` when the bad-partition probability and
per-stream algorithm failure probability are each at most `1 / 512`. -/
private theorem bind_map_error_le {ω σ β : Type*} [Finite ω]
    (ν : PMF ω) (μ : PMF σ) (f : ω → σ → β) (S : Set β) (badP : Set ω)
    (hbad : (ν.toOuterMeasure badP).toReal ≤ 1 / 512)
    (hgood : ∀ r ∉ badP, ((μ.map (f r)).toOuterMeasure S).toReal ≤ 1 / 512) :
    ((ν.bind fun r => μ.map (f r)).toOuterMeasure S).toReal ≤ 1 / 256 := by
  classical
  let := Fintype.ofFinite ω
  have hbind : ((ν.bind fun r => μ.map (f r)).toOuterMeasure S).toReal =
      ∑ r : ω, (ν r).toReal * ((μ.map (f r)).toOuterMeasure S).toReal := by
    rw [PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top ν r)
        (PMF.toOuterMeasure_ne_top _ _)]
    refine Finset.sum_congr rfl fun r _ => ENNReal.toReal_mul
  have hbad_sum : (ν.toOuterMeasure badP).toReal =
      ∑ r : ω, if r ∈ badP then (ν r).toReal else 0 := by
    rw [PMF.toOuterMeasure_apply_toReal]
  rw [hbind]
  have hpt (r : ω) :
      (ν r).toReal * ((μ.map (f r)).toOuterMeasure S).toReal ≤
        (if r ∈ badP then (ν r).toReal else 0) + (ν r).toReal * (1 / 512 : ℝ) := by
    by_cases hr : r ∈ badP
    · rw [ite_eq_left hr]
      have hle1 : ((μ.map (f r)).toOuterMeasure S).toReal ≤ 1 :=
        PMF.toOuterMeasure_toReal_le_one _ _
      have hnn : 0 ≤ (ν r).toReal := ENNReal.toReal_nonneg
      nlinarith
    · rw [ite_eq_right hr, zero_add]
      exact mul_le_mul_of_nonneg_left (hgood r hr) ENNReal.toReal_nonneg
  calc ∑ r : ω, (ν r).toReal * ((μ.map (f r)).toOuterMeasure S).toReal
      ≤ ∑ r : ω, ((if r ∈ badP then (ν r).toReal else 0) + (ν r).toReal * (1 / 512 : ℝ)) :=
        Finset.sum_le_sum fun r _ => hpt r
    _ = (∑ r : ω, if r ∈ badP then (ν r).toReal else 0) +
          (∑ r : ω, (ν r).toReal) * (1 / 512 : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (ν.toOuterMeasure badP).toReal + 1 / 512 := by
        rw [← hbad_sum, PMF.sum_toReal ν, one_mul]
    _ ≤ 1 / 256 := by linarith

/-- **Section 5.2 Theorem (`thm:lower-bound-1`, `main.tex:518-563`, Set Output)**: For any
`m ≥ 1`, `k ≥ 2`, `p ≥ 1`, `ε > 0`, and approximation ratio
`1 ≤ α_approx < exp (1 - 1 / k) / (1 + ε)`, there exists a universe size `n` such that any
`p`-pass randomized streaming algorithm using at most `b` bits of space on streams of length at
most `m + k` that solves `MaxUniqueCoverageApproxRel k α_approx` with error at most `1 / 512`
requires `Ω(m / (p * k ^ 2))` bits of space (explicitly `m ≤ 100 * p * k ^ 2 * b`). -/
theorem theorem_lower_bound_1 {m k p : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hp : 1 ≤ p)
    {ε α_approx : ℝ} (hε : 0 < ε) (hα1 : 1 ≤ α_approx)
    (hα : α_approx < Real.exp (1 - 1 / (k : ℝ)) / (1 + ε)) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {σ : Type*} {b : ℕ}
        (μ : MultiPass.Randomized σ (Finset (Fin n)) (Finset (Finset (Fin n)))),
        μ.SpaceLE p (m + k) b →
        (∀ s : List (Finset (Fin n)), s.length ≤ m + k →
          (μ.toOuterMeasure {A |
            ¬MaxUniqueCoverageApproxRel k α_approx (fun _ => True) s (A.run p s)}).toReal ≤
              1 / 512) →
        m ≤ 100 * p * k ^ 2 * b := by
  classical
  have hk1 : 1 ≤ k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  let γ : ℝ := ε * Real.exp (-((k : ℝ) - 1) / (k : ℝ))
  have hγ : 0 < γ := by positivity
  let n : ℕ := Nat.ceil (((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512) / (2 * γ ^ 2)) + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨n, hn1, fun {_σ b} μ hsp hsol => ?_⟩
  let ν : PMF (Fin n → Fin m → Fin k) :=
    PMF.pi fun _ : Fin n => PMF.uniformOfFintype (Fin m → Fin k)
  let τ : ℝ := (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ)
  let dec (C : Finset (Finset (Fin n))) : Bool := decide (τ < ((uniquelyCovered C).card : ℝ))
  have htail_le : ((m + 1 : ℝ) ^ k) * Real.exp (-2 * (n : ℝ) * γ ^ 2) ≤ 1 / 512 := by
    have hn_ge : ((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512) / (2 * γ ^ 2) ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512) / (2 * γ ^ 2))
      have h2 : (Nat.ceil (((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512) / (2 * γ ^ 2)) : ℝ) ≤
          (n : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      exact h1.trans h2
    have hmul : (k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512 ≤ 2 * (n : ℝ) * γ ^ 2 := by
      have hden : 0 < 2 * γ ^ 2 := by positivity
      have := (div_le_iff₀ hden).mp hn_ge
      linarith
    have hexp_le : Real.exp (-2 * (n : ℝ) * γ ^ 2) ≤
        Real.exp (-((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_eq : Real.exp (-((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512)) =
        (((m + 1 : ℝ) ^ k) * 512)⁻¹ := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by positivity : (0 : ℝ) < (m + 1 : ℝ)),
        Real.exp_log (by norm_num : (0 : ℝ) < 512)]
    rw [hexp_eq] at hexp_le
    calc ((m + 1 : ℝ) ^ k) * Real.exp (-2 * (n : ℝ) * γ ^ 2)
        ≤ ((m + 1 : ℝ) ^ k) * (((m + 1 : ℝ) ^ k) * 512)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 / 512 := by
          have hmpos : ((m + 1 : ℝ) ^ k) ≠ 0 := by positivity
          field_simp [hmpos]
  have hτ_lt : τ < (n : ℝ) / α_approx := by
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp_eq : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hkR]
    have hα_pos : 0 < α_approx := by linarith
    have h1 : α_approx * (1 + ε) < Real.exp (((k : ℝ) - 1) / (k : ℝ)) := by
      rw [← hexp_eq]
      exact (lt_div_iff₀ (by linarith)).mp hα
    have h2 : (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) < 1 / α_approx := by
      rw [neg_div, Real.exp_neg, lt_div_iff₀ hα_pos]
      have h3 : (1 + ε) * (Real.exp (((k : ℝ) - 1) / (k : ℝ)))⁻¹ * α_approx =
          (α_approx * (1 + ε)) / Real.exp (((k : ℝ) - 1) / (k : ℝ)) := by ring
      rw [h3, div_lt_one (Real.exp_pos _)]
      exact h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have := mul_lt_mul_of_pos_right h2 hn_pos
    simpa [τ, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using this
  have hbound := multipass_disj_space_lower_bound_random hm hk1 hp ν μ hsp
    (fun P => playerStream P)
    (fun P _ x hprom => length_concatStreams_playerStream_le P x hprom) dec
    (fun x hno => by
      let badP : Set (Fin n → Fin m → Fin k) :=
        {P | τ < (maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset : ℝ)}
      refine bind_map_error_le ν μ (fun P A => dec (A.run p (concatStreams (playerStream P) x)))
        {b | b ≠ false} badP
        ((prob_maxUniqueCoverage_no_gt hk1 hε x hno).trans htail_le) (fun P hP => ?_)
      have hP_le : (maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset : ℝ) ≤ τ :=
        not_lt.mp hP
      rw [PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans
        (hsol _ (length_concatStreams_playerStream_le P x (Or.inl hno)))
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hA ⊢
      intro hR
      obtain ⟨hsub, hcard, _⟩ := hR trivial
      have hle_uc : ((uniquelyCovered (A.run p (concatStreams (playerStream P) x))).card : ℝ) ≤
          τ := (Nat.cast_le.mpr (card_uniquelyCovered_le_maxUniqueCoverage hsub hcard)).trans hP_le
      have hdec : dec (A.run p (concatStreams (playerStream P) x)) = false :=
        decide_eq_false (not_lt.mpr hle_uc)
      exact hA hdec)
    (fun x hyes => by
      refine bind_map_error_le ν μ (fun P A => dec (A.run p (concatStreams (playerStream P) x)))
        {b | b ≠ true} ∅ (by simp) (fun P _ => ?_)
      rw [PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans
        (hsol _ (length_concatStreams_playerStream_le P x (Or.inr hyes)))
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hA ⊢
      intro hR
      obtain ⟨_, _, happrox⟩ := hR trivial
      rw [maxUniqueCoverage_yes P x hyes] at happrox
      have hgt : τ < ((uniquelyCovered (A.run p (concatStreams (playerStream P) x))).card : ℝ) :=
        hτ_lt.trans_le ((div_le_iff₀ (by linarith)).mpr (by linarith))
      exact hA (decide_eq_true hgt))
  have hreal : (m : ℝ) ≤ ((100 * p * k ^ 2 * b : ℕ) : ℝ) := by
    push_cast at hbound ⊢
    linarith
  exact_mod_cast hreal

/-- **Section 5.2 Theorem (`thm:lower-bound-1`, `main.tex:518-563`, Value Estimation)**: Any
`p`-pass randomized streaming algorithm estimating the value of `Max Unique Coverage` to a factor
strictly better than `exp (1 - 1 / k) / (1 + ε)` with error at most `1 / 512` requires
`m ≤ 100 * p * k ^ 2 * b` bits of space. -/
theorem theorem_lower_bound_1_val {m k p : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (hp : 1 ≤ p)
    {ε α_approx : ℝ} (hε : 0 < ε) (hα1 : 1 ≤ α_approx)
    (hα : α_approx < Real.exp (1 - 1 / (k : ℝ)) / (1 + ε)) :
    ∃ n : ℕ, 1 ≤ n ∧
      ∀ {σ : Type*} {b : ℕ} (μ : MultiPass.Randomized σ (Finset (Fin n)) ℝ),
        μ.SpaceLE p (m + k) b →
        (∀ s : List (Finset (Fin n)), s.length ≤ m + k →
          (μ.toOuterMeasure {A |
            ¬MaxUniqueCoverageValApproxRel k α_approx (fun _ => True) s (A.run p s)}).toReal ≤
              1 / 512) →
        m ≤ 100 * p * k ^ 2 * b := by
  classical
  have hk1 : 1 ≤ k := by omega
  have : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  let γ : ℝ := ε * Real.exp (-((k : ℝ) - 1) / (k : ℝ))
  have hγ : 0 < γ := by positivity
  let n : ℕ := Nat.ceil (((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512) / (2 * γ ^ 2)) + 1
  have hn1 : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  refine ⟨n, hn1, fun {_σ b} μ hsp hsol => ?_⟩
  let ν : PMF (Fin n → Fin m → Fin k) :=
    PMF.pi fun _ : Fin n => PMF.uniformOfFintype (Fin m → Fin k)
  let τ : ℝ := (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ)
  let dec (val : ℝ) : Bool := decide (τ < val)
  have htail_le : ((m + 1 : ℝ) ^ k) * Real.exp (-2 * (n : ℝ) * γ ^ 2) ≤ 1 / 512 := by
    have hn_ge : ((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512) / (2 * γ ^ 2) ≤ (n : ℝ) := by
      have h1 := Nat.le_ceil (((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512) / (2 * γ ^ 2))
      have h2 : (Nat.ceil (((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512) / (2 * γ ^ 2)) : ℝ) ≤
          (n : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      exact h1.trans h2
    have hmul : (k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512 ≤ 2 * (n : ℝ) * γ ^ 2 := by
      have hden : 0 < 2 * γ ^ 2 := by positivity
      have := (div_le_iff₀ hden).mp hn_ge
      linarith
    have hexp_le : Real.exp (-2 * (n : ℝ) * γ ^ 2) ≤
        Real.exp (-((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hexp_eq : Real.exp (-((k : ℝ) * Real.log (m + 1 : ℝ) + Real.log 512)) =
        (((m + 1 : ℝ) ^ k) * 512)⁻¹ := by
      rw [Real.exp_neg, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by positivity : (0 : ℝ) < (m + 1 : ℝ)),
        Real.exp_log (by norm_num : (0 : ℝ) < 512)]
    rw [hexp_eq] at hexp_le
    calc ((m + 1 : ℝ) ^ k) * Real.exp (-2 * (n : ℝ) * γ ^ 2)
        ≤ ((m + 1 : ℝ) ^ k) * (((m + 1 : ℝ) ^ k) * 512)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = 1 / 512 := by
          have hmpos : ((m + 1 : ℝ) ^ k) ≠ 0 := by positivity
          field_simp [hmpos]
  have hτ_lt : τ < (n : ℝ) / α_approx := by
    have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp_eq : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by field_simp [hkR]
    have hα_pos : 0 < α_approx := by linarith
    have h1 : α_approx * (1 + ε) < Real.exp (((k : ℝ) - 1) / (k : ℝ)) := by
      rw [← hexp_eq]
      exact (lt_div_iff₀ (by linarith)).mp hα
    have h2 : (1 + ε) * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) < 1 / α_approx := by
      rw [neg_div, Real.exp_neg, lt_div_iff₀ hα_pos]
      have h3 : (1 + ε) * (Real.exp (((k : ℝ) - 1) / (k : ℝ)))⁻¹ * α_approx =
          (α_approx * (1 + ε)) / Real.exp (((k : ℝ) - 1) / (k : ℝ)) := by ring
      rw [h3, div_lt_one (Real.exp_pos _)]
      exact h1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have := mul_lt_mul_of_pos_right h2 hn_pos
    simpa [τ, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using this
  have hbound := multipass_disj_space_lower_bound_random hm hk1 hp ν μ hsp
    (fun P => playerStream P)
    (fun P _ x hprom => length_concatStreams_playerStream_le P x hprom) dec
    (fun x hno => by
      let badP : Set (Fin n → Fin m → Fin k) :=
        {P | τ < (maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset : ℝ)}
      refine bind_map_error_le ν μ (fun P A => dec (A.run p (concatStreams (playerStream P) x)))
        {b | b ≠ false} badP
        ((prob_maxUniqueCoverage_no_gt hk1 hε x hno).trans htail_le) (fun P hP => ?_)
      have hP_le : (maxUniqueCoverage k (concatStreams (playerStream P) x).toFinset : ℝ) ≤ τ :=
        not_lt.mp hP
      rw [PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans
        (hsol _ (length_concatStreams_playerStream_le P x (Or.inl hno)))
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hA ⊢
      intro hR
      obtain ⟨_, hhi⟩ := hR trivial
      have hdec : dec (A.run p (concatStreams (playerStream P) x)) = false :=
        decide_eq_false (not_lt.mpr (hhi.trans hP_le))
      exact hA hdec)
    (fun x hyes => by
      refine bind_map_error_le ν μ (fun P A => dec (A.run p (concatStreams (playerStream P) x)))
        {b | b ≠ true} ∅ (by simp) (fun P _ => ?_)
      rw [PMF.toOuterMeasure_map_apply]
      refine (PMF.toOuterMeasure_toReal_mono μ fun A hA => ?_).trans
        (hsol _ (length_concatStreams_playerStream_le P x (Or.inr hyes)))
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hA ⊢
      intro hR
      obtain ⟨hlo, _⟩ := hR trivial
      rw [maxUniqueCoverage_yes P x hyes] at hlo
      have hgt : τ < A.run p (concatStreams (playerStream P) x) :=
        hτ_lt.trans_le ((div_le_iff₀ (by linarith)).mpr (by linarith))
      exact hA (decide_eq_true hgt))
  have hreal : (m : ℝ) ≤ ((100 * p * k ^ 2 * b : ℕ) : ℝ) := by
    push_cast at hbound ⊢
    linarith
  exact_mod_cast hreal

/-- **Case-1 Source Note Counterexample (`main.tex:536`)**: in the proof of `thm:lower-bound-1`,
applying Hoeffding's inequality to a deviation of `t = ε * exp (-(k - 1) / k) * n` yields
`exp (-2 * ε ^ 2 * exp (-2 * (k - 1) / k) * n)` rather than the literal printed RHS
`exp (-2 * ε ^ 2 * exp (-2 * (ℓ - 1) / k) * n)`. For `n = 1`, `m = 1`, `k = 2`, `ℓ = 1`, and
`ε = 4 / 5` in the exact random-partition model, the true tail probability is `1 / 2`, which
strictly exceeds the printed RHS `exp (-32 / 25)`. -/
theorem hoeffding_exponent_counterexample :
    let ν : PMF (Fin 1 → Fin 1 → Fin 2) :=
      PMF.pi fun _ : Fin 1 => PMF.uniformOfFintype (Fin 1 → Fin 2)
    let μ₁ : ℝ := 1 / 2
    let ε : ℝ := 4 / 5
    let k : ℕ := 2
    let ℓ : ℕ := 1
    let n : ℕ := 1
    Real.exp (-2 * ε ^ 2 * Real.exp (-2 * ((ℓ : ℝ) - 1) / (k : ℝ)) * (n : ℝ)) <
      (ν.toOuterMeasure {P |
        μ₁ + ε * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) <
          ((uniquelyCovered ({Finset.univ.filter fun v : Fin 1 => P v 0 = 0} :
            Finset (Finset (Fin 1)))).card : ℝ)}).toReal := by
  intro ν μ₁ ε k ℓ n
  have hexp_half : (8 / 5 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    have h1 : (9 / 8 : ℝ) ≤ Real.exp (1 / 8 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 8 : ℝ)]
    have h4 : (9 / 8 : ℝ) ^ 4 ≤ Real.exp (1 / 8 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h1 4
    rw [← Real.exp_nat_mul] at h4
    have harg : (4 : ℕ) * (1 / 8 : ℝ) = 1 / 2 := by norm_num
    rw [harg] at h4
    have hnum : (8 / 5 : ℝ) < (9 / 8 : ℝ) ^ 4 := by norm_num
    linarith
  have hdev_lt : μ₁ + ε * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) < 1 := by
    dsimp only [μ₁, ε, k, n]
    have harg : -(((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = -(1 / 2 : ℝ) := by norm_num
    rw [harg, Real.exp_neg]
    have hinv : (Real.exp (1 / 2 : ℝ))⁻¹ < 5 / 8 := by
      have hpos : (0 : ℝ) < 8 / 5 := by norm_num
      have := inv_strictAnti₀ hpos hexp_half
      norm_num at this
      exact this
    push_cast
    linarith
  have hdev_pos : 0 < μ₁ + ε * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) := by
    dsimp only [μ₁, ε, k, n]
    positivity
  have hprob :
      (ν.toOuterMeasure {P |
        μ₁ + ε * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) <
          ((uniquelyCovered ({Finset.univ.filter fun v : Fin 1 => P v 0 = 0} :
            Finset (Finset (Fin 1)))).card : ℝ)}).toReal =
        1 / 2 := by
    have hset : {P : Fin 1 → Fin 1 → Fin 2 |
        μ₁ + ε * Real.exp (-((k : ℝ) - 1) / (k : ℝ)) * (n : ℝ) <
          ((uniquelyCovered ({Finset.univ.filter fun v : Fin 1 => P v 0 = 0} :
            Finset (Finset (Fin 1)))).card : ℝ)} =
        {P | P 0 0 = 0} := by
      ext P
      simp only [Set.mem_ofPred_eq, uniquelyCovered_singleton]
      have hcard : (Finset.univ.filter fun v : Fin 1 => P v 0 = 0).card =
          if P 0 0 = 0 then 1 else 0 := by
        by_cases h0 : P 0 0 = 0
        · have heq : (Finset.univ.filter fun v : Fin 1 => P v 0 = 0) = {0} := by
            ext v; fin_cases v; simp [h0]
          rw [heq, Finset.card_singleton, ite_eq_left h0]
        · have heq : (Finset.univ.filter fun v : Fin 1 => P v 0 = 0) = ∅ := by
            ext v; fin_cases v; simp [h0]
          rw [heq, Finset.card_empty, ite_eq_right h0]
      rw [hcard]
      by_cases h0 : P 0 0 = 0
      · rw [ite_eq_left h0]; simpa [h0] using hdev_lt
      · rw [ite_eq_right h0]; simp only [h0, iff_false, not_lt, Nat.cast_zero]; exact hdev_pos.le
    rw [hset, PMF.toOuterMeasure_apply_toReal]
    have hval (P : Fin 1 → Fin 1 → Fin 2) : (ν P).toReal = 1 / 2 := by
      simp only [ν, PMF.pi_apply, PMF.uniformOfFintype_apply, Fintype.prod_unique,
        Fintype.card_fun, Fintype.card_fin]
      norm_num
    have hfilt : (Finset.univ.filter fun P : Fin 1 → Fin 1 → Fin 2 => P 0 0 = 0).card = 1 := by
      have heq : (Finset.univ.filter fun P : Fin 1 → Fin 1 → Fin 2 => P 0 0 = 0) =
          {fun _ _ => 0} := by
        ext P
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; funext v i; fin_cases v; fin_cases i; exact h
        · intro h; rw [h]
      rw [heq, Finset.card_singleton]
    have hsum : ∑ P : Fin 1 → Fin 1 → Fin 2, (if P 0 0 = 0 then (ν P).toReal else 0) =
        1 / 2 := by
      simp_rw [hval, ← Finset.sum_filter, Finset.sum_const, hfilt, one_smul]
    have htot : ∑ P : Fin 1 → Fin 1 → Fin 2,
        ({P : Fin 1 → Fin 1 → Fin 2 | P 0 0 = 0}.indicator (fun P => (ν P).toReal) P) = 1 / 2 := by
      rw [← hsum]
      refine Finset.sum_congr rfl fun P _ => ?_
      simp [Set.indicator]
    exact htot
  rw [hprob]
  dsimp only [ε, k, ℓ, n]
  have harg : -2 * (4 / 5 : ℝ) ^ 2 * Real.exp (-2 * (((1 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ)) *
      ((1 : ℕ) : ℝ) = -(32 / 25 : ℝ) := by
    have hz : -2 * (((1 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 0 := by norm_num
    rw [hz, Real.exp_zero]
    norm_num
  rw [harg, Real.exp_neg]
  have h2 : (2 : ℝ) < Real.exp (32 / 25 : ℝ) := by
    linarith [Real.add_one_le_exp (32 / 25 : ℝ)]
  have := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) h2
  norm_num at this
  exact this

end RandomPartitionReduction

end Papers.arxiv_2102_08476

end
