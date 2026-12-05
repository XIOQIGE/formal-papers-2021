module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jonathan L. Merzel, "A Linear Division-Based Recursion with Number Theoretic Applications",
arXiv:2101.10428 (v1, 2021-01-25), https://arxiv.org/abs/2101.10428. Original paper copyright (c)
2021 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Probability.Exchangeability.AsymptoticDensity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_10428.DivisionRecursion

/-!
# Natural Density and Oddly Divisible Numbers

Formalizes natural density on $\mathbb{N}$ (reusing the canonical `PaperLib` predicate
`ProbabilityTheory.HasAsymptoticDensity`) and Section 2 Application 1 of Jonathan L. Merzel,
*A Linear Division-Based Recursion with Number Theoretic Applications* (`arXiv:2101.10428v1`):

- **Natural density on $\mathbb{N}$**: `Papers.«arxiv-2101.10428».HasNaturalDensity` (a transparent
  abbreviation for `ProbabilityTheory.HasAsymptoticDensity`) with uniqueness, bounds $[0, 1]$, and
  `Set.Icc 1 N` / `Finset.Icc 1 N` cardinality bridges.
- **Application 1 (Oddly and evenly divisible numbers)**: for $m > 1$, a positive integer $n$ is
  oddly (resp. evenly) divisible by $m$ when the largest $t \ge 0$ with $m^t \mid n$ is odd
  (resp. even); numbers not divisible by $m$ are evenly divisible ($t = 0$). Using the recursion
  $G(n) = \lfloor n / m \rfloor - G(\lfloor n / m \rfloor)$, the natural density of integers oddly
  divisible by $m$ is $1 / (m + 1)$, and the natural density of integers evenly divisible by $m$
  is $m / (m + 1)$.

## Main declarations

- `Papers.«arxiv-2101.10428».HasNaturalDensity`: asymptotic natural density predicate on `Set ℕ`
  (`ProbabilityTheory.HasAsymptoticDensity`).
- `Papers.«arxiv-2101.10428».hasNaturalDensity_iff_tendsto_Icc_ncard`: `Set.Icc 1 N` bridge.
- `Papers.«arxiv-2101.10428».hasNaturalDensity_iff_tendsto_filter_card`: `Finset.filter` bridge.
- `Papers.«arxiv-2101.10428».IsOddlyDivisible`, `Papers.«arxiv-2101.10428».IsEvenlyDivisible`:
  odd and even divisibility predicates.
- `Papers.«arxiv-2101.10428».oddlyDivisibleCount`, `Papers.«arxiv-2101.10428».evenlyDivisibleCount`:
  counting functions on `{1, ..., N}`.
- `Papers.«arxiv-2101.10428».oddlyDivisibleCount_rec`: linear division-based recursion for
  `oddlyDivisibleCount`.
- `Papers.«arxiv-2101.10428».hasNaturalDensity_isOddlyDivisible`: natural density $1 / (m + 1)$
  for oddly divisible integers.
- `Papers.«arxiv-2101.10428».hasNaturalDensity_isEvenlyDivisible`: natural density $m / (m + 1)$
  for evenly divisible integers.

## Source correspondence

- Section 2 Application 1 (`main.tex` lines 175–202):
  `Papers.«arxiv-2101.10428».IsOddlyDivisible`, `Papers.«arxiv-2101.10428».IsEvenlyDivisible`,
  `Papers.«arxiv-2101.10428».isEvenlyDivisible_of_not_dvd`,
  `Papers.«arxiv-2101.10428».oddlyDivisibleCount_rec`,
  `Papers.«arxiv-2101.10428».hasNaturalDensity_isOddlyDivisible`,
  `Papers.«arxiv-2101.10428».hasNaturalDensity_isEvenlyDivisible`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_10428

open Filter

open scoped Topology

/-! ### Natural Density on `Set ℕ` -/

/-- A subset `S : Set ℕ` has natural (asymptotic) density `d : ℝ`, reusing the canonical
`PaperLib` predicate `ProbabilityTheory.HasAsymptoticDensity`. -/
abbrev HasNaturalDensity (S : Set ℕ) (d : ℝ) : Prop :=
  ProbabilityTheory.HasAsymptoticDensity S d

/-- Uniqueness of natural density. -/
theorem HasNaturalDensity.unique {S : Set ℕ} {d₁ d₂ : ℝ}
    (h₁ : HasNaturalDensity S d₁) (h₂ : HasNaturalDensity S d₂) : d₁ = d₂ :=
  ProbabilityTheory.HasAsymptoticDensity.unique h₁ h₂

/-- Natural density is nonnegative. -/
theorem HasNaturalDensity.nonneg {S : Set ℕ} {d : ℝ} (h : HasNaturalDensity S d) : 0 ≤ d :=
  ProbabilityTheory.HasAsymptoticDensity.nonneg h

/-- Natural density is at most `1`. -/
theorem HasNaturalDensity.le_one {S : Set ℕ} {d : ℝ} (h : HasNaturalDensity S d) : d ≤ 1 :=
  ProbabilityTheory.HasAsymptoticDensity.le_one h

private lemma natInitialCount_eq_ncard_Icc_sub_add (S : Set ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (ProbabilityTheory.natInitialCount S N : ℝ) + (S.indicator (1 : ℕ → ℝ) N) =
      (Set.ncard (S ∩ Set.Icc 1 N) : ℝ) + (S.indicator (1 : ℕ → ℝ) 0) := by
  classical
  have hinit : (ProbabilityTheory.natInitialCount S N : ℝ) =
      ∑ k ∈ Finset.range N, S.indicator (1 : ℕ → ℝ) k := by
    rw [ProbabilityTheory.natInitialCount_def]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ S <;> simp [hk]
  have hncard : (Set.ncard (S ∩ Set.Icc 1 N) : ℝ) =
      ∑ k ∈ Finset.Icc 1 N, S.indicator (1 : ℕ → ℝ) k := by
    have hcard : Set.ncard (S ∩ Set.Icc 1 N) = ((Finset.Icc 1 N).filter (· ∈ S)).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext n
      simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      tauto
    rw [hcard, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ S <;> simp [hk]
  rw [hinit, hncard]
  have h1 : Finset.range (N + 1) = insert N (Finset.range N) := Finset.range_add_one
  have h2 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum1 : ∑ k ∈ Finset.range (N + 1), S.indicator (1 : ℕ → ℝ) k =
      S.indicator (1 : ℕ → ℝ) N + ∑ k ∈ Finset.range N, S.indicator (1 : ℕ → ℝ) k := by
    rw [h1, Finset.sum_insert Finset.notMem_range_self]
  have hsum2 : ∑ k ∈ Finset.range (N + 1), S.indicator (1 : ℕ → ℝ) k =
      S.indicator (1 : ℕ → ℝ) 0 + ∑ k ∈ Finset.Icc 1 N, S.indicator (1 : ℕ → ℝ) k := by
    rw [h2, Finset.sum_insert (by simp)]
  linarith

/-- Equivalence between `HasNaturalDensity` (`ProbabilityTheory.HasAsymptoticDensity`) and the
`{1, ..., N}` counting limit `|S ∩ {1, ..., N}| / N → d`. -/
theorem hasNaturalDensity_iff_tendsto_Icc_ncard {S : Set ℕ} {d : ℝ} :
    HasNaturalDensity S d ↔
      Tendsto (fun N : ℕ ↦ (Set.ncard (S ∩ Set.Icc 1 N) : ℝ) / (N : ℝ)) atTop (𝓝 d) := by
  rw [HasNaturalDensity, ProbabilityTheory.hasAsymptoticDensity_iff]
  have hdiff : Tendsto (fun N : ℕ ↦
      (Set.ncard (S ∩ Set.Icc 1 N) : ℝ) / (N : ℝ) - ProbabilityTheory.natInitialDensity S N)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have heq := natInitialCount_eq_ncard_Icc_sub_add S hN
    rw [ProbabilityTheory.natInitialDensity_def, ← sub_div, Real.norm_eq_abs, abs_div,
      abs_of_pos hNpos]
    have hsub : (Set.ncard (S ∩ Set.Icc 1 N) : ℝ) - (ProbabilityTheory.natInitialCount S N : ℝ) =
        S.indicator (1 : ℕ → ℝ) N - S.indicator (1 : ℕ → ℝ) 0 := by linarith
    have habs : |S.indicator (1 : ℕ → ℝ) N - S.indicator (1 : ℕ → ℝ) 0| ≤ 1 := by
      by_cases h1 : N ∈ S <;> by_cases h0 : (0 : ℕ) ∈ S <;> simp [h1, h0]
    rw [hsub, div_eq_mul_inv]
    calc |S.indicator (1 : ℕ → ℝ) N - S.indicator (1 : ℕ → ℝ) 0| * (N : ℝ)⁻¹
        ≤ 1 * (N : ℝ)⁻¹ := mul_le_mul_of_nonneg_right habs (by positivity)
      _ = (N : ℝ)⁻¹ := one_mul _
  constructor
  · intro h
    have hadd := h.add hdiff
    rw [add_zero] at hadd
    refine hadd.congr fun N ↦ ?_
    ring
  · intro h
    have hsub := h.sub hdiff
    rw [sub_zero] at hsub
    refine hsub.congr fun N ↦ ?_
    ring

/-- Equivalence between `HasNaturalDensity` and `Finset.filter` cardinality convergence when the
membership predicate is decidable. -/
theorem hasNaturalDensity_iff_tendsto_filter_card (p : ℕ → Prop) [DecidablePred p] (d : ℝ) :
    HasNaturalDensity {n : ℕ | p n} d ↔
      Tendsto (fun N : ℕ ↦ (((Finset.Icc 1 N).filter p).card : ℝ) / (N : ℝ)) atTop (𝓝 d) := by
  have heq : ∀ N : ℕ, Set.ncard ({n : ℕ | p n} ∩ Set.Icc 1 N) =
      ((Finset.Icc 1 N).filter p).card := by
    intro N
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    simp [Set.mem_Icc, Finset.mem_Icc, and_comm]
  simp_rw [hasNaturalDensity_iff_tendsto_Icc_ncard, heq]

/-! ### Application 1: Numbers Oddly and Evenly Divisible by `m > 1` -/

/-- A positive integer `n` is oddly divisible by `m` if the largest nonnegative integer `t` with
`m ^ t ∣ n` is odd. -/
def IsOddlyDivisible (m n : ℕ) : Prop :=
  ∃ t : ℕ, Odd t ∧ m ^ t ∣ n ∧ ¬ m ^ (t + 1) ∣ n

/-- Definitional unfolding of `Papers.«arxiv-2101.10428».IsOddlyDivisible`. -/
lemma isOddlyDivisible_def {m n : ℕ} :
    IsOddlyDivisible m n ↔ ∃ t : ℕ, Odd t ∧ m ^ t ∣ n ∧ ¬ m ^ (t + 1) ∣ n :=
  Iff.rfl

/-- `0` is not oddly divisible by any `m`. -/
@[simp]
theorem not_isOddlyDivisible_zero (m : ℕ) : ¬ IsOddlyDivisible m 0 := by
  rintro ⟨_, _, -, h⟩
  exact h (dvd_zero _)

/-- A positive integer `n` is evenly divisible by `m` if the largest nonnegative integer `t` with
`m ^ t ∣ n` is even. -/
def IsEvenlyDivisible (m n : ℕ) : Prop :=
  ∃ t : ℕ, Even t ∧ m ^ t ∣ n ∧ ¬ m ^ (t + 1) ∣ n

/-- Definitional unfolding of `Papers.«arxiv-2101.10428».IsEvenlyDivisible`. -/
lemma isEvenlyDivisible_def {m n : ℕ} :
    IsEvenlyDivisible m n ↔ ∃ t : ℕ, Even t ∧ m ^ t ∣ n ∧ ¬ m ^ (t + 1) ∣ n :=
  Iff.rfl

/-- `0` is not evenly divisible by any `m`. -/
@[simp]
theorem not_isEvenlyDivisible_zero (m : ℕ) : ¬ IsEvenlyDivisible m 0 := by
  rintro ⟨_, _, -, h⟩
  exact h (dvd_zero _)

/-- For `m > 1` and `n > 0`, there is a unique nonnegative integer `t` with `m ^ t ∣ n` and
`¬ m ^ (t + 1) ∣ n`. -/
theorem existsUnique_pow_dvd_not_pow_succ_dvd {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    ∃! t : ℕ, m ^ t ∣ n ∧ ¬ m ^ (t + 1) ∣ n := by
  classical
  have hex : ∃ t : ℕ, ¬ m ^ (t + 1) ∣ n := by
    refine ⟨n, fun hdvd ↦ ?_⟩
    have hle : m ^ (n + 1) ≤ n := Nat.le_of_dvd hn hdvd
    have hlt1 : n < 2 ^ n := Nat.lt_two_pow_self
    have hlt2 : 2 ^ n ≤ m ^ n := Nat.pow_le_pow_left hm n
    have hlt3 : m ^ n ≤ m ^ (n + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
    omega
  let t := Nat.find hex
  have ht_not : ¬ m ^ (t + 1) ∣ n := Nat.find_spec hex
  have ht_dvd : m ^ t ∣ n := by
    rcases eq_or_ne t 0 with h0 | hne
    · rw [h0, pow_zero]
      exact one_dvd n
    · have hmin := Nat.find_min hex (Nat.pred_lt hne)
      push Not at hmin
      rwa [Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)] at hmin
  refine ⟨t, ⟨ht_dvd, ht_not⟩, fun s ⟨hs_dvd, hs_not⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hst | hts
  · exact hs_not (dvd_trans (Nat.pow_dvd_pow m hst) ht_dvd)
  · exact ht_not (dvd_trans (Nat.pow_dvd_pow m hts) hs_dvd)

/-- A positive integer not divisible by `m` is evenly divisible by `m` (`t = 0`). -/
theorem isEvenlyDivisible_of_not_dvd {m n : ℕ} (hndvd : ¬ m ∣ n) :
    IsEvenlyDivisible m n :=
  ⟨0, ⟨0, rfl⟩, by simp, by simpa⟩

/-- Every number oddly divisible by `m` is divisible by `m`. -/
theorem dvd_of_isOddlyDivisible {m n : ℕ} (h : IsOddlyDivisible m n) : m ∣ n := by
  obtain ⟨t, ht_odd, hdvd, _⟩ := h
  have ht_pos : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · exact absurd ht_odd (by decide)
    · exact hpos
  calc m = m ^ 1 := (pow_one m).symm
    _ ∣ m ^ t := Nat.pow_dvd_pow m ht_pos
    _ ∣ n := hdvd

/-- For `m > 1` and `n > 0`, `IsOddlyDivisible m n ↔ ¬ IsEvenlyDivisible m n`. -/
theorem isOddlyDivisible_iff_not_isEvenlyDivisible {m n : ℕ} (hm : 1 < m) (hn : 0 < n) :
    IsOddlyDivisible m n ↔ ¬ IsEvenlyDivisible m n := by
  obtain ⟨t, ⟨ht_dvd, ht_not⟩, ht_uniq⟩ := existsUnique_pow_dvd_not_pow_succ_dvd hm hn
  constructor
  · rintro ⟨t₁, ht₁_odd, hdvd₁, hnot₁⟩ ⟨t₂, ht₂_even, hdvd₂, hnot₂⟩
    have h1 : t₁ = t := ht_uniq t₁ ⟨hdvd₁, hnot₁⟩
    have h2 : t₂ = t := ht_uniq t₂ ⟨hdvd₂, hnot₂⟩
    rw [h1] at ht₁_odd
    rw [h2] at ht₂_even
    exact (Nat.not_odd_iff_even.mpr ht₂_even) ht₁_odd
  · intro hne
    by_cases hodd : Odd t
    · exact ⟨t, hodd, ht_dvd, ht_not⟩
    · exact absurd ⟨t, Nat.not_odd_iff_even.mp hodd, ht_dvd, ht_not⟩ hne

/-- For `m > 1` and `j : ℕ`, `m * j` is oddly divisible by `m` iff `j` is evenly divisible by
`m`. -/
theorem isOddlyDivisible_mul_iff {m j : ℕ} (hm : 1 < m) :
    IsOddlyDivisible m (m * j) ↔ IsEvenlyDivisible m j := by
  have hm0 : 0 < m := by omega
  constructor
  · rintro ⟨t, ht_odd, hdvd, hnot⟩
    have ht_pos : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | hpos
      · exact absurd ht_odd (by decide)
      · exact hpos
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rcases ht_odd with ⟨k, hk⟩
    refine ⟨s, ⟨k, by omega⟩, ?_, ?_⟩
    · rw [pow_succ'] at hdvd
      exact (Nat.mul_dvd_mul_iff_left hm0).mp hdvd
    · rw [pow_succ'] at hnot
      exact fun h ↦ hnot ((Nat.mul_dvd_mul_iff_left hm0).mpr h)
  · rintro ⟨s, hs_even, hdvd, hnot⟩
    refine ⟨s + 1, hs_even.add_one, ?_, ?_⟩
    · rw [pow_succ']
      exact (Nat.mul_dvd_mul_iff_left hm0).mpr hdvd
    · rw [pow_succ']
      exact fun h ↦ hnot ((Nat.mul_dvd_mul_iff_left hm0).mp h)

/-- Counting function `G(n) = |{1 ≤ i ≤ n : i is oddly divisible by m}|`. -/
noncomputable def oddlyDivisibleCount (m n : ℕ) : ℕ :=
  Set.ncard ({i : ℕ | IsOddlyDivisible m i} ∩ Set.Icc 1 n)

/-- Definitional unfolding of `Papers.«arxiv-2101.10428».oddlyDivisibleCount`. -/
lemma oddlyDivisibleCount_def (m n : ℕ) :
    oddlyDivisibleCount m n = Set.ncard ({i : ℕ | IsOddlyDivisible m i} ∩ Set.Icc 1 n) := by
  rw [oddlyDivisibleCount]

/-- Counting function `|{1 ≤ i ≤ n : i is evenly divisible by m}|`. -/
noncomputable def evenlyDivisibleCount (m n : ℕ) : ℕ :=
  Set.ncard ({i : ℕ | IsEvenlyDivisible m i} ∩ Set.Icc 1 n)

/-- Definitional unfolding of `Papers.«arxiv-2101.10428».evenlyDivisibleCount`. -/
lemma evenlyDivisibleCount_def (m n : ℕ) :
    evenlyDivisibleCount m n = Set.ncard ({i : ℕ | IsEvenlyDivisible m i} ∩ Set.Icc 1 n) := by
  rw [evenlyDivisibleCount]

/-- `oddlyDivisibleCount m 0 = 0`. -/
@[simp]
theorem oddlyDivisibleCount_zero (m : ℕ) : oddlyDivisibleCount m 0 = 0 := by
  simp [oddlyDivisibleCount]

/-- `evenlyDivisibleCount m 0 = 0`. -/
@[simp]
theorem evenlyDivisibleCount_zero (m : ℕ) : evenlyDivisibleCount m 0 = 0 := by
  simp [evenlyDivisibleCount]

/-- Bijection between oddly divisible numbers `≤ n` and evenly divisible numbers `≤ n / m`:
`oddlyDivisibleCount m n = evenlyDivisibleCount m (n / m)`. -/
theorem oddlyDivisibleCount_eq_evenlyDivisibleCount_div {m : ℕ} (hm : 1 < m) (n : ℕ) :
    oddlyDivisibleCount m n = evenlyDivisibleCount m (n / m) := by
  have hm0 : 0 < m := by omega
  let A : Set ℕ := {j : ℕ | IsEvenlyDivisible m j} ∩ Set.Icc 1 (n / m)
  let B : Set ℕ := {i : ℕ | IsOddlyDivisible m i} ∩ Set.Icc 1 n
  have himage : (fun j : ℕ ↦ m * j) '' A = B := by
    ext i
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, A, B]
    constructor
    · rintro ⟨j, ⟨hj_even, hj1, hjn⟩, rfl⟩
      refine ⟨(isOddlyDivisible_mul_iff hm).mpr hj_even, ?_, ?_⟩
      · exact Nat.mul_pos hm0 hj1
      · exact le_trans (Nat.mul_le_mul_left m hjn) (Nat.mul_div_le n m)
    · rintro ⟨hi_odd, hi1, hin⟩
      obtain ⟨j, rfl⟩ := dvd_of_isOddlyDivisible hi_odd
      refine ⟨j, ⟨(isOddlyDivisible_mul_iff hm).mp hi_odd, ?_, ?_⟩, rfl⟩
      · by_contra hj0
        have hjz : j = 0 := by omega
        rw [hjz, mul_zero] at hi1
        omega
      · exact (Nat.le_div_iff_mul_le hm0).mpr (by rwa [mul_comm])
  have hinj : Set.InjOn (fun j : ℕ ↦ m * j) A := fun j₁ _ j₂ _ heq ↦
    mul_left_cancel₀ hm0.ne' heq
  change B.ncard = A.ncard
  rw [← himage, hinj.ncard_image]

/-- Partition identity `oddlyDivisibleCount m N + evenlyDivisibleCount m N = N` for `m > 1`. -/
theorem oddlyDivisibleCount_add_evenlyDivisibleCount {m : ℕ} (hm : 1 < m) (N : ℕ) :
    oddlyDivisibleCount m N + evenlyDivisibleCount m N = N := by
  let S₁ : Set ℕ := {i : ℕ | IsOddlyDivisible m i} ∩ Set.Icc 1 N
  let S₂ : Set ℕ := {i : ℕ | IsEvenlyDivisible m i} ∩ Set.Icc 1 N
  have hfin₁ : S₁.Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hfin₂ : S₂.Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    intro i hi₁ hi₂
    have hi_pos : 0 < i := hi₁.2.1
    exact (isOddlyDivisible_iff_not_isEvenlyDivisible hm hi_pos).mp hi₁.1 hi₂.1
  have hunion : S₁ ∪ S₂ = Set.Icc 1 N := by
    ext i
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, S₁, S₂]
    constructor
    · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
    · intro hi
      by_cases hodd : IsOddlyDivisible m i
      · exact Or.inl ⟨hodd, hi⟩
      · exact Or.inr ⟨(isOddlyDivisible_iff_not_isEvenlyDivisible hm hi.1).not_left.mp hodd, hi⟩
  rw [oddlyDivisibleCount, evenlyDivisibleCount, ← Set.ncard_union_eq hdisj hfin₁ hfin₂, hunion,
    ← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]
  omega

/-- Linear division-based recursion satisfied by `oddlyDivisibleCount m`:
`G(N) = ⌊N / m⌋ - G(⌊N / m⌋)` in `ℝ`. -/
theorem oddlyDivisibleCount_rec {m : ℕ} (hm : 1 < m) (N : ℕ) :
    (oddlyDivisibleCount m N : ℝ) =
      1 * ((N / m : ℕ) : ℝ) + (-1 : ℝ) * (oddlyDivisibleCount m (N / m) : ℝ) := by
  have hpart := oddlyDivisibleCount_add_evenlyDivisibleCount hm (N / m)
  have heq := oddlyDivisibleCount_eq_evenlyDivisibleCount_div hm N
  have hnat : oddlyDivisibleCount m N + oddlyDivisibleCount m (N / m) = N / m := by omega
  have hreal := congrArg (Nat.cast (R := ℝ)) hnat
  push_cast at hreal
  linarith

/-- For every integer `m > 1`, the natural density of integers oddly divisible by `m` is
`1 / (m + 1)`. -/
theorem hasNaturalDensity_isOddlyDivisible {m : ℕ} (hm : 1 < m) :
    HasNaturalDensity {n : ℕ | IsOddlyDivisible m n} (1 / ((m : ℝ) + 1)) := by
  have hF : Tendsto (fun N : ℕ ↦ (N : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hN_ne).symm
  have hβ : |(-1 : ℝ)| < (m : ℝ) := by
    rw [abs_neg, abs_one]
    exact_mod_cast hm
  have hrec := tendsto_div_self_of_linearDivisionRecursion_real (F := fun N : ℕ ↦ (N : ℝ))
    (G := fun N : ℕ ↦ (oddlyDivisibleCount m N : ℝ)) hm hF hβ (oddlyDivisibleCount_rec hm)
    (by simp) (by simp)
  rw [hasNaturalDensity_iff_tendsto_Icc_ncard]
  simpa [oddlyDivisibleCount, sub_neg_eq_add] using hrec

/-- For every integer `m > 1`, the natural density of integers evenly divisible by `m` is
`m / (m + 1)`. -/
theorem hasNaturalDensity_isEvenlyDivisible {m : ℕ} (hm : 1 < m) :
    HasNaturalDensity {n : ℕ | IsEvenlyDivisible m n} ((m : ℝ) / ((m : ℝ) + 1)) := by
  have hodd : Tendsto (fun N : ℕ ↦ (oddlyDivisibleCount m N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / ((m : ℝ) + 1))) :=
    (hasNaturalDensity_iff_tendsto_Icc_ncard.mp (hasNaturalDensity_isOddlyDivisible hm))
  have hsub : Tendsto (fun N : ℕ ↦ 1 - (oddlyDivisibleCount m N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 - 1 / ((m : ℝ) + 1))) :=
    tendsto_const_nhds.sub hodd
  have hcongr : Tendsto (fun N : ℕ ↦ (evenlyDivisibleCount m N : ℝ) / (N : ℝ))
      atTop (𝓝 (1 - 1 / ((m : ℝ) + 1))) := by
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpart : (oddlyDivisibleCount m N : ℝ) + (evenlyDivisibleCount m N : ℝ) = (N : ℝ) := by
      exact_mod_cast oddlyDivisibleCount_add_evenlyDivisibleCount hm N
    field_simp
    linarith
  have hlim : (1 : ℝ) - 1 / ((m : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := by
    have hm_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hlim] at hcongr
  rw [hasNaturalDensity_iff_tendsto_Icc_ncard]
  simpa [evenlyDivisibleCount] using hcongr

end Papers.arxiv_2101_10428
