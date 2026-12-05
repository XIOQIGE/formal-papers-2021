module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Ulas, "Some observations and
   speculations on partitions into $d$-th powers", arXiv:2102.05355,
   https://arxiv.org/abs/2102.05355, DOI: https://doi.org/10.1017/S0004972721000034. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition

/-!
# Definitions and Combinatorial Carriers for $d$-th Power Partitions

This module defines the canonical partition-theoretic and arithmetic functions studied in Maciej
Ulas's work on partitions into $d$-th powers, built directly over Mathlib's `Nat.Partition` and
`PaperLib`'s `Combinatorics.ColoredPartition` and `Combinatorics.weightedPartitionCountOn`.

## Main declarations

- Part predicates: `Papers.arxiv_2102_05355.IsPowPart`,
  `Papers.arxiv_2102_05355.IsPowPartNotDvdOne`, `Papers.arxiv_2102_05355.IsPowPartNotDvd`,
  `Papers.arxiv_2102_05355.IsTruncPowPart`, `Papers.arxiv_2102_05355.IsOddPowPart`.
- General restricted-partition bridge:
  `Papers.arxiv_2102_05355.restrictedEquivColoredPartition`,
  `Papers.arxiv_2102_05355.card_restricted_eq_weightedPartitionCountOn`.
- Partition counts: `Papers.arxiv_2102_05355.powPartitionCount` ($p_d(n)$),
  `Papers.arxiv_2102_05355.powPartitionTruncCount` ($p_{d,k}(n)$),
  `Papers.arxiv_2102_05355.powPartitionA` ($A_{p_1, p_2}(n)$),
  `Papers.arxiv_2102_05355.powColorWeight`,
  `Papers.arxiv_2102_05355.distinctColoredPartitionCount`,
  `Papers.arxiv_2102_05355.powPartitionB` ($B_{p_1, p_2}(n)$),
  `Papers.arxiv_2102_05355.powPartitionC` ($C_{p_1, p_2}(n)$),
  `Papers.arxiv_2102_05355.powPartitionD` ($D_{p_2}(n)$),
  `Papers.arxiv_2102_05355.powPartitionD_eq_card_filter_le`.
- Divisor power sum: `Papers.arxiv_2102_05355.sigmaPow` ($\sigma^{(d)}(n)$) and its bridge
  `Papers.arxiv_2102_05355.sigmaPow_eq_weightedDivisorSum`.
- Computable evaluators and exact small-index values for $d = 2$ and $(p_1, p_2) = (2, 3)$.

## Source correspondence

Source file: `main.tex`:
- Section 1 (lines 64–73): `IsPowPart`, `powPartitionCount`.
- Section 1 & Section 2 (lines 81, 89–97): `IsPowPartNotDvd`, `powPartitionA`, `powColorWeight`,
  `distinctColoredPartitionCount`, `powPartitionB`, `powPartitionC`.
- Section 2 (line 158): `IsOddPowPart`, `powPartitionD`.
- Section 3 (lines 177–191): `sigmaPow`, `IsTruncPowPart`, `powPartitionTruncCount`.

## Formalization notes

None for the definitions themselves; typographical and boundary discrepancies in the congruence
system and recurrences are documented in `Papers/arxiv_2102_05355/README.md`
(`## Formalization Notes`).
-/

@[expose] public section

open scoped Finset
open Combinatorics

namespace Papers.arxiv_2102_05355

private lemma pow_inj_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (fun k : ℕ ↦ k ^ d) :=
  (Nat.pow_left_strictMono (by omega)).injective

private lemma pow_dvd_pow_iff_of_one_le {p k d : ℕ} (hd : 1 ≤ d) :
    p ^ d ∣ k ^ d ↔ p ∣ k :=
  Nat.pow_dvd_pow_iff (by omega)

/-! ### Decidable $d$-th power part predicates -/

/-- Predicate asserting that `m` is the `d`-th power of some positive integer `k > 0`. -/
def IsPowPart (d m : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ k ^ d = m

/-- Definitional unfolding of `IsPowPart`. -/
theorem isPowPart_def (d m : ℕ) : IsPowPart d m = (∃ k : ℕ, 0 < k ∧ k ^ d = m) := rfl

/-- Bounded characterization of `IsPowPart` for decidability. -/
theorem isPowPart_iff_exists_lt (d m : ℕ) :
    IsPowPart d m ↔ ∃ k < m + 1, 0 < k ∧ k ^ d = m := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨1, by simp, Nat.one_pos, rfl⟩
    · refine ⟨k, ?_, hk, rfl⟩
      exact Nat.lt_succ_of_le (le_trans (by simp) (Nat.pow_le_pow_right hk hd))
  · rintro ⟨k, _, hk, hkm⟩
    exact ⟨k, hk, hkm⟩

/-- Decidability of `IsPowPart d` via bounded search below `m + 1`. -/
instance instDecidablePredIsPowPart (d : ℕ) : DecidablePred (IsPowPart d) := fun m ↦
  decidable_of_iff (∃ k < m + 1, 0 < k ∧ k ^ d = m) (isPowPart_iff_exists_lt d m).symm

@[simp]
theorem not_isPowPart_zero (d : ℕ) : ¬ IsPowPart d 0 := by
  rintro ⟨k, hk, h0⟩
  have hpos : 0 < k ^ d := pow_pos hk d
  omega

@[simp]
theorem isPowPart_one (d : ℕ) : IsPowPart d 1 :=
  ⟨1, Nat.one_pos, one_pow d⟩

/-- Every positive integer `k` has `k ^ d` satisfying `IsPowPart d`. -/
theorem isPowPart_pow {d k : ℕ} (hk : 0 < k) : IsPowPart d (k ^ d) :=
  ⟨k, hk, rfl⟩

/-- When `1 ≤ d` and `0 < m`, `IsPowPart d m` is equivalent to `∃ k, k ^ d = m`. -/
theorem isPowPart_iff_exists {d m : ℕ} (hd : 1 ≤ d) (hm : 0 < m) :
    IsPowPart d m ↔ ∃ k : ℕ, k ^ d = m := by
  refine ⟨fun ⟨k, _, h⟩ ↦ ⟨k, h⟩, fun ⟨k, h⟩ ↦ ⟨k, ?_, h⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [zero_pow (by omega)] at h; omega
  · exact hk

/-- Predicate asserting that `m = k ^ d` for some `k > 0` with `p ^ d ∤ m`. -/
def IsPowPartNotDvdOne (d p m : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ^ d = m ∧ ¬ p ^ d ∣ m

/-- Definitional unfolding of `IsPowPartNotDvdOne`. -/
theorem isPowPartNotDvdOne_def (d p m : ℕ) :
    IsPowPartNotDvdOne d p m = (∃ k : ℕ, 0 < k ∧ k ^ d = m ∧ ¬ p ^ d ∣ m) := rfl

/-- Bounded characterization of `IsPowPartNotDvdOne` for decidability. -/
theorem isPowPartNotDvdOne_iff_exists_lt (d p m : ℕ) :
    IsPowPartNotDvdOne d p m ↔ ∃ k < m + 1, 0 < k ∧ k ^ d = m ∧ ¬ p ^ d ∣ m := by
  constructor
  · rintro ⟨k, hk, hkm, hdvd⟩
    obtain ⟨k', hklt, hk', hk'm⟩ := (isPowPart_iff_exists_lt d m).mp ⟨k, hk, hkm⟩
    exact ⟨k', hklt, hk', hk'm, hdvd⟩
  · rintro ⟨k, _, hk, hkm, hdvd⟩
    exact ⟨k, hk, hkm, hdvd⟩

/-- Decidability of `IsPowPartNotDvdOne d p` via bounded search below `m + 1`. -/
instance instDecidablePredIsPowPartNotDvdOne (d p : ℕ) :
    DecidablePred (IsPowPartNotDvdOne d p) := fun m ↦
  decidable_of_iff (∃ k < m + 1, 0 < k ∧ k ^ d = m ∧ ¬ p ^ d ∣ m)
    (isPowPartNotDvdOne_iff_exists_lt d p m).symm

/-- For `1 ≤ d`, `IsPowPartNotDvdOne d p m` matches `p ∤ k` on the base `k`. -/
theorem isPowPartNotDvdOne_iff_not_dvd_base {d p m : ℕ} (hd : 1 ≤ d) :
    IsPowPartNotDvdOne d p m ↔ ∃ k : ℕ, 0 < k ∧ k ^ d = m ∧ ¬ p ∣ k := by
  constructor
  · rintro ⟨k, hk, rfl, hnd⟩
    exact ⟨k, hk, rfl, fun hpk ↦ hnd ((pow_dvd_pow_iff_of_one_le hd).mpr hpk)⟩
  · rintro ⟨k, hk, rfl, hnd⟩
    exact ⟨k, hk, rfl, fun hpk ↦ hnd ((pow_dvd_pow_iff_of_one_le hd).mp hpk)⟩

@[simp]
theorem not_isPowPartNotDvdOne_zero (d p : ℕ) : ¬ IsPowPartNotDvdOne d p 0 := by
  rintro ⟨k, hk, h0, _⟩
  have hpos : 0 < k ^ d := pow_pos hk d
  omega

/-- Predicate asserting that `m = k ^ d` for some `k > 0` with `p₁ ^ d ∤ m` and `p₂ ^ d ∤ m`. -/
def IsPowPartNotDvd (d p₁ p₂ m : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ^ d = m ∧ ¬ p₁ ^ d ∣ m ∧ ¬ p₂ ^ d ∣ m

/-- Definitional unfolding of `IsPowPartNotDvd`. -/
theorem isPowPartNotDvd_def (d p₁ p₂ m : ℕ) :
    IsPowPartNotDvd d p₁ p₂ m =
      (∃ k : ℕ, 0 < k ∧ k ^ d = m ∧ ¬ p₁ ^ d ∣ m ∧ ¬ p₂ ^ d ∣ m) := rfl

/-- Bounded characterization of `IsPowPartNotDvd` for decidability. -/
theorem isPowPartNotDvd_iff_exists_lt (d p₁ p₂ m : ℕ) :
    IsPowPartNotDvd d p₁ p₂ m ↔
      ∃ k < m + 1, 0 < k ∧ k ^ d = m ∧ ¬ p₁ ^ d ∣ m ∧ ¬ p₂ ^ d ∣ m := by
  constructor
  · rintro ⟨k, hk, hkm, h1, h2⟩
    obtain ⟨k', hklt, hk', hk'm⟩ := (isPowPart_iff_exists_lt d m).mp ⟨k, hk, hkm⟩
    exact ⟨k', hklt, hk', hk'm, h1, h2⟩
  · rintro ⟨k, _, hk, hkm, h1, h2⟩
    exact ⟨k, hk, hkm, h1, h2⟩

/-- Decidability of `IsPowPartNotDvd d p₁ p₂`. -/
instance instDecidablePredIsPowPartNotDvd (d p₁ p₂ : ℕ) :
    DecidablePred (IsPowPartNotDvd d p₁ p₂) := fun m ↦
  decidable_of_iff (∃ k < m + 1, 0 < k ∧ k ^ d = m ∧ ¬ p₁ ^ d ∣ m ∧ ¬ p₂ ^ d ∣ m)
    (isPowPartNotDvd_iff_exists_lt d p₁ p₂ m).symm

/-- For `1 ≤ d`, `IsPowPartNotDvd d p₁ p₂ m` is equivalent to `p₁ ∤ k ∧ p₂ ∤ k` on the base `k`. -/
theorem isPowPartNotDvd_iff_not_dvd_base {d p₁ p₂ m : ℕ} (hd : 1 ≤ d) :
    IsPowPartNotDvd d p₁ p₂ m ↔ ∃ k : ℕ, 0 < k ∧ k ^ d = m ∧ ¬ p₁ ∣ k ∧ ¬ p₂ ∣ k := by
  constructor
  · rintro ⟨k, hk, rfl, h1, h2⟩
    exact ⟨k, hk, rfl, fun h ↦ h1 ((pow_dvd_pow_iff_of_one_le hd).mpr h),
      fun h ↦ h2 ((pow_dvd_pow_iff_of_one_le hd).mpr h)⟩
  · rintro ⟨k, hk, rfl, h1, h2⟩
    exact ⟨k, hk, rfl, fun h ↦ h1 ((pow_dvd_pow_iff_of_one_le hd).mp h),
      fun h ↦ h2 ((pow_dvd_pow_iff_of_one_le hd).mp h)⟩

/-- Symmetry of `IsPowPartNotDvd` in `p₁` and `p₂`. -/
theorem isPowPartNotDvd_comm (d p₁ p₂ m : ℕ) :
    IsPowPartNotDvd d p₁ p₂ m ↔ IsPowPartNotDvd d p₂ p₁ m := by
  constructor <;> rintro ⟨k, hk, hkm, h1, h2⟩ <;> exact ⟨k, hk, hkm, h2, h1⟩

@[simp]
theorem not_isPowPartNotDvd_zero (d p₁ p₂ : ℕ) : ¬ IsPowPartNotDvd d p₁ p₂ 0 := by
  rintro ⟨k, hk, h0, _⟩
  have hpos : 0 < k ^ d := pow_pos hk d
  omega

/-- Predicate asserting that `m = i ^ d` for some `1 ≤ i ≤ k`. -/
def IsTruncPowPart (d k m : ℕ) : Prop := ∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ i ^ d = m

/-- Definitional unfolding of `IsTruncPowPart`. -/
theorem isTruncPowPart_def (d k m : ℕ) :
    IsTruncPowPart d k m = (∃ i : ℕ, 1 ≤ i ∧ i ≤ k ∧ i ^ d = m) := rfl

/-- Bounded characterization of `IsTruncPowPart` for decidability. -/
theorem isTruncPowPart_iff_exists_lt (d k m : ℕ) :
    IsTruncPowPart d k m ↔ ∃ i < k + 1, 1 ≤ i ∧ i ^ d = m := by
  constructor
  · rintro ⟨i, hi1, hik, him⟩; exact ⟨i, by omega, hi1, him⟩
  · rintro ⟨i, hik, hi1, him⟩; exact ⟨i, hi1, by omega, him⟩

/-- Decidability of `IsTruncPowPart d k`. -/
instance instDecidablePredIsTruncPowPart (d k : ℕ) : DecidablePred (IsTruncPowPart d k) := fun m ↦
  decidable_of_iff (∃ i < k + 1, 1 ≤ i ∧ i ^ d = m)
    (isTruncPowPart_iff_exists_lt d k m).symm

/-- For `m < (k + 1) ^ d`, truncated power membership coincides with `IsPowPart`. -/
theorem isTruncPowPart_iff_isPowPart_of_lt {d k m : ℕ} (hm : m < (k + 1) ^ d) :
    IsTruncPowPart d k m ↔ IsPowPart d m := by
  constructor
  · rintro ⟨i, hi, _, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨i, hi, ?_, rfl⟩
    by_contra! hlt
    have hpow : (k + 1) ^ d ≤ i ^ d := Nat.pow_le_pow_left hlt d
    omega

@[simp]
theorem not_isTruncPowPart_zero (d k : ℕ) : ¬ IsTruncPowPart d k 0 := by
  rintro ⟨i, hi, _, h0⟩
  have hpos : 0 < i ^ d := pow_pos hi d
  omega

/-- Predicate asserting that `m = k ^ d` for some odd natural number `k`. -/
def IsOddPowPart (d m : ℕ) : Prop := ∃ k : ℕ, Odd k ∧ k ^ d = m

/-- Definitional unfolding of `IsOddPowPart`. -/
theorem isOddPowPart_def (d m : ℕ) : IsOddPowPart d m = (∃ k : ℕ, Odd k ∧ k ^ d = m) := rfl

/-- Bounded characterization of `IsOddPowPart` for decidability. -/
theorem isOddPowPart_iff_exists_lt (d m : ℕ) :
    IsOddPowPart d m ↔ ∃ k < m + 1, Odd k ∧ k ^ d = m := by
  constructor
  · rintro ⟨k, hodd, rfl⟩
    have hk : 0 < k := hodd.pos
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨1, by simp, odd_one, rfl⟩
    · refine ⟨k, ?_, hodd, rfl⟩
      have hle : k ≤ k ^ d := le_trans (by simp) (Nat.pow_le_pow_right hk hd)
      omega
  · rintro ⟨k, _, hodd, hkm⟩
    exact ⟨k, hodd, hkm⟩

/-- Decidability of `IsOddPowPart d`. -/
instance instDecidablePredIsOddPowPart (d : ℕ) : DecidablePred (IsOddPowPart d) := fun m ↦
  decidable_of_iff (∃ k < m + 1, Odd k ∧ k ^ d = m) (isOddPowPart_iff_exists_lt d m).symm

/-- `IsOddPowPart d m` is equivalent to `∃ k > 0, k ^ d = m ∧ ¬ 2 ∣ k`. -/
theorem isOddPowPart_iff_not_two_dvd {d m : ℕ} :
    IsOddPowPart d m ↔ ∃ k : ℕ, 0 < k ∧ k ^ d = m ∧ ¬ 2 ∣ k := by
  constructor
  · rintro ⟨k, hodd, rfl⟩
    exact ⟨k, hodd.pos, rfl, Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp hodd)⟩
  · rintro ⟨k, _, rfl, hk2⟩
    exact ⟨k, Nat.not_even_iff_odd.mp (fun h ↦ hk2 (even_iff_two_dvd.mp h)), rfl⟩

/-- When `1 ≤ d`, `IsOddPowPart d m` coincides with `IsPowPartNotDvdOne d 2 m`. -/
theorem isOddPowPart_iff_isPowPartNotDvdOne {d m : ℕ} (hd : 1 ≤ d) :
    IsOddPowPart d m ↔ IsPowPartNotDvdOne d 2 m :=
  isOddPowPart_iff_not_two_dvd.trans (isPowPartNotDvdOne_iff_not_dvd_base hd).symm

@[simp]
theorem not_isOddPowPart_zero (d : ℕ) : ¬ IsOddPowPart d 0 := by
  rintro ⟨k, hk, h0⟩
  have hpos : 0 < k ^ d := pow_pos hk.pos d
  omega

/-! ### General restricted-partition bridge to `weightedPartitionCountOn` -/

/-- Canonical equivalence between `P`-restricted partitions of `n` and `1`-colored partitions
restricted to `{m | P m}`. -/
def restrictedEquivColoredPartition (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    ↥(Nat.Partition.restricted n P) ≃
      ColoredPartition ({m | P m}.indicator (fun _ ↦ 1)) n where
  toFun p :=
    { parts := p.1.parts.map (·, 0)
      parts_pos hm := by
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hm
        exact p.1.parts_pos hk
      parts_color hm := by
        classical
        obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.mp hm
        have hkP : P k := (Finset.mem_filter.mp p.2).2 k hk
        rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hkP)]
        exact Nat.zero_lt_one
      parts_sum := by simp [p.1.parts_sum] }
  invFun Λ :=
    ⟨{ parts := Λ.parts.map Prod.fst
       parts_pos hm := by
         obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hm
         exact Λ.parts_pos hq
       parts_sum := Λ.parts_sum },
     by
       rw [Nat.Partition.restricted, Finset.mem_filter]
       refine ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
       classical
       obtain ⟨⟨m, c⟩, hmc, rfl⟩ := Multiset.mem_map.mp hi
       have hcol := Λ.parts_color hmc
       by_contra hnot
       rw [Set.indicator_of_notMem (Set.mem_ofPred.not.mpr hnot)] at hcol
       exact Nat.not_lt_zero c hcol⟩
  left_inv p := by
    ext1; ext1
    change (p.1.parts.map (·, 0)).map Prod.fst = p.1.parts
    rw [Multiset.map_map]; simp
  right_inv Λ := by
    apply ColoredPartition.ext
    change (Λ.parts.map Prod.fst).map (·, 0) = Λ.parts
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' Λ.parts]
    refine Multiset.map_congr rfl fun q hq ↦ ?_
    have hcol : q.2 < ({m | P m}.indicator (fun _ ↦ 1) q.1) := Λ.parts_color hq
    have hc0 : q.2 = 0 := by
      classical
      by_cases hP : P q.1
      · rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hP)] at hcol; omega
      · rw [Set.indicator_of_notMem (Set.mem_ofPred.not.mpr hP)] at hcol
        exact absurd hcol (Nat.not_lt_zero _)
    exact Prod.ext rfl hc0.symm

@[simp]
theorem restrictedEquivColoredPartition_apply_parts (P : ℕ → Prop) [DecidablePred P] (n : ℕ)
    (p : ↥(Nat.Partition.restricted n P)) :
    (restrictedEquivColoredPartition P n p).parts = p.1.parts.map (·, 0) := rfl

@[simp]
theorem restrictedEquivColoredPartition_symm_apply_parts (P : ℕ → Prop) [DecidablePred P] (n : ℕ)
    (Λ : ColoredPartition ({m | P m}.indicator (fun _ ↦ 1)) n) :
    ((restrictedEquivColoredPartition P n).symm Λ).1.parts = Λ.parts.map Prod.fst := rfl

/-- Cardinality of `Nat.Partition.restricted n P` equals
`weightedPartitionCountOn {m | P m} (fun _ ↦ 1) n`. -/
theorem card_restricted_eq_weightedPartitionCountOn (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    #(Nat.Partition.restricted n P) = weightedPartitionCountOn {m | P m} (fun _ ↦ 1) n := by
  rw [← Fintype.card_coe (Nat.Partition.restricted n P),
    Fintype.card_congr (restrictedEquivColoredPartition P n),
    card_coloredPartition, weightedPartitionCountOn_def]

/-! ### Partition counting functions and divisor power sum -/

/-- Number $p_d(n)$ of partitions of $n$ into $d$-th powers of positive integers. -/
def powPartitionCount (d n : ℕ) : ℕ :=
  #(Nat.Partition.restricted n (IsPowPart d))

/-- Definitional unfolding of `powPartitionCount`. -/
theorem powPartitionCount_def (d n : ℕ) :
    powPartitionCount d n = #(Nat.Partition.restricted n (IsPowPart d)) := rfl

/-- Bridge from `powPartitionCount d n` to `weightedPartitionCountOn {m | IsPowPart d m} 1 n`. -/
theorem powPartitionCount_eq_weightedPartitionCountOn (d n : ℕ) :
    powPartitionCount d n = weightedPartitionCountOn {m | IsPowPart d m} (fun _ ↦ 1) n :=
  card_restricted_eq_weightedPartitionCountOn (IsPowPart d) n

@[simp, grind =]
theorem powPartitionCount_zero (d : ℕ) : powPartitionCount d 0 = 1 := by
  rw [powPartitionCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_zero]

@[simp, grind =]
theorem powPartitionCount_one (d : ℕ) : powPartitionCount d 1 = 1 := by
  rw [powPartitionCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_one,
    Set.indicator_of_mem (isPowPart_one d)]

/-- For all `d` and `n`, `0 < powPartitionCount d n` (since `1 = 1 ^ d` is always a valid part). -/
theorem powPartitionCount_pos (d n : ℕ) : 0 < powPartitionCount d n := by
  rw [powPartitionCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_def]
  refine weightedPartitionCount_pos ?_ n
  classical
  rw [Set.indicator_of_mem (Set.mem_ofPred.mpr (isPowPart_one d))]

/-- `powPartitionCount d` is monotone in `n`. -/
theorem monotone_powPartitionCount (d : ℕ) : Monotone (powPartitionCount d) := by
  have hmono : Monotone (weightedPartitionCount ({m | IsPowPart d m}.indicator (fun _ ↦ 1))) := by
    refine monotone_weightedPartitionCount_of_one_le ?_
    classical
    rw [Set.indicator_of_mem (Set.mem_ofPred.mpr (isPowPart_one d))]
  intro m n hmn
  rw [powPartitionCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_def,
    powPartitionCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_def]
  exact hmono hmn

/-- Computable DP evaluation bridge for `powPartitionCount d n`. -/
theorem powPartitionCount_eq_compute (d n : ℕ) :
    powPartitionCount d n =
      weightedPartitionCompute (fun m ↦ if IsPowPart d m then 1 else 0) n := by
  rw [powPartitionCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_def,
    weightedPartitionCompute_eq]
  refine weightedPartitionCount_congr fun m _ _ ↦ ?_
  by_cases hm : IsPowPart d m
  · rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hm), ite_eq_left hm]
  · rw [Set.indicator_of_notMem (Set.mem_ofPred.not.mpr hm), ite_eq_right hm]

/-- Number $p_{d,k}(n)$ of partitions of $n$ into $d$-th powers $i^d$ with $1 \le i \le k$. -/
def powPartitionTruncCount (d k n : ℕ) : ℕ :=
  #(Nat.Partition.restricted n (IsTruncPowPart d k))

/-- Definitional unfolding of `powPartitionTruncCount`. -/
theorem powPartitionTruncCount_def (d k n : ℕ) :
    powPartitionTruncCount d k n = #(Nat.Partition.restricted n (IsTruncPowPart d k)) := rfl

/-- Bridge from `powPartitionTruncCount` to `weightedPartitionCountOn`. -/
theorem powPartitionTruncCount_eq_weightedPartitionCountOn (d k n : ℕ) :
    powPartitionTruncCount d k n =
      weightedPartitionCountOn {m | IsTruncPowPart d k m} (fun _ ↦ 1) n :=
  card_restricted_eq_weightedPartitionCountOn (IsTruncPowPart d k) n

@[simp, grind =]
theorem powPartitionTruncCount_zero (d k : ℕ) : powPartitionTruncCount d k 0 = 1 := by
  rw [powPartitionTruncCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_zero]

/-- When `k = 0`, `powPartitionTruncCount d 0 n` is `1` at `n = 0` and `0` for `n ≥ 1`. -/
@[simp, grind =]
theorem powPartitionTruncCount_zero_left (d n : ℕ) :
    powPartitionTruncCount d 0 n = if n = 0 then 1 else 0 := by
  rw [powPartitionTruncCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_def]
  rw [weightedPartitionCount_congr (β := fun _ ↦ 0)]
  · exact weightedPartitionCount_zero_fun n
  · intro m _ _
    have hnot : ¬ IsTruncPowPart d 0 m := by rintro ⟨i, hi1, hi0, _⟩; omega
    simp [Set.indicator_of_notMem, hnot]

/-- Truncated power partition count never exceeds the unrestricted power partition count. -/
theorem powPartitionTruncCount_le (d k n : ℕ) :
    powPartitionTruncCount d k n ≤ powPartitionCount d n := by
  rw [powPartitionTruncCount_eq_weightedPartitionCountOn,
    powPartitionCount_eq_weightedPartitionCountOn]
  exact weightedPartitionCountOn_mono
    (fun m _ _ ⟨i, hi, _, him⟩ ↦ ⟨i, hi, him⟩) (fun _ _ _ _ ↦ le_rfl)

/-- Computable DP evaluation bridge for `powPartitionTruncCount d k n`. -/
theorem powPartitionTruncCount_eq_compute (d k n : ℕ) :
    powPartitionTruncCount d k n =
      weightedPartitionCompute (fun m ↦ if IsTruncPowPart d k m then 1 else 0) n := by
  rw [powPartitionTruncCount_eq_weightedPartitionCountOn, weightedPartitionCountOn_def,
    weightedPartitionCompute_eq]
  refine weightedPartitionCount_congr fun m _ _ ↦ ?_
  by_cases hm : IsTruncPowPart d k m
  · rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hm), ite_eq_left hm]
  · rw [Set.indicator_of_notMem (Set.mem_ofPred.not.mpr hm), ite_eq_right hm]

/-- Number $A_{p_1, p_2}(n)$ of partitions of $n$ into $d$-th powers of positive integers not
divisible by $p_1^d$ or $p_2^d$. -/
def powPartitionA (d p₁ p₂ n : ℕ) : ℕ :=
  #(Nat.Partition.restricted n (IsPowPartNotDvd d p₁ p₂))

/-- Definitional unfolding of `powPartitionA`. -/
theorem powPartitionA_def (d p₁ p₂ n : ℕ) :
    powPartitionA d p₁ p₂ n = #(Nat.Partition.restricted n (IsPowPartNotDvd d p₁ p₂)) := rfl

/-- Bridge from `powPartitionA` to `weightedPartitionCountOn`. -/
theorem powPartitionA_eq_weightedPartitionCountOn (d p₁ p₂ n : ℕ) :
    powPartitionA d p₁ p₂ n =
      weightedPartitionCountOn {m | IsPowPartNotDvd d p₁ p₂ m} (fun _ ↦ 1) n :=
  card_restricted_eq_weightedPartitionCountOn (IsPowPartNotDvd d p₁ p₂) n

@[simp, grind =]
theorem powPartitionA_zero (d p₁ p₂ : ℕ) : powPartitionA d p₁ p₂ 0 = 1 := by
  rw [powPartitionA_eq_weightedPartitionCountOn, weightedPartitionCountOn_zero]

/-- Symmetry of $A_{p_1, p_2}(n)$ in $p_1$ and $p_2$. -/
theorem powPartitionA_comm (d p₁ p₂ n : ℕ) :
    powPartitionA d p₁ p₂ n = powPartitionA d p₂ p₁ n := by
  rw [powPartitionA_eq_weightedPartitionCountOn, powPartitionA_eq_weightedPartitionCountOn]
  exact weightedPartitionCountOn_congr
    (fun m _ _ ↦ isPowPartNotDvd_comm d p₁ p₂ m) (fun _ _ _ _ ↦ rfl)

/-- Computable DP evaluation bridge for `powPartitionA d p₁ p₂ n`. -/
theorem powPartitionA_eq_compute (d p₁ p₂ n : ℕ) :
    powPartitionA d p₁ p₂ n =
      weightedPartitionCompute (fun m ↦ if IsPowPartNotDvd d p₁ p₂ m then 1 else 0) n := by
  rw [powPartitionA_eq_weightedPartitionCountOn, weightedPartitionCountOn_def,
    weightedPartitionCompute_eq]
  refine weightedPartitionCount_congr fun m _ _ ↦ ?_
  by_cases hm : IsPowPartNotDvd d p₁ p₂ m
  · rw [Set.indicator_of_mem (Set.mem_ofPred.mpr hm), ite_eq_left hm]
  · rw [Set.indicator_of_notMem (Set.mem_ofPred.not.mpr hm), ite_eq_right hm]

/-- Color multiplicity sequence assigning $p_1^d - 1$ colors to every $d$-th power $m = k^d$
($k > 0$) not divisible by $p_2^d$, and $0$ colors otherwise. -/
def powColorWeight (d p₁ p₂ m : ℕ) : ℕ :=
  if IsPowPartNotDvdOne d p₂ m then p₁ ^ d - 1 else 0

/-- Definitional unfolding of `powColorWeight`. -/
theorem powColorWeight_def (d p₁ p₂ m : ℕ) :
    powColorWeight d p₁ p₂ m =
      if IsPowPartNotDvdOne d p₂ m then p₁ ^ d - 1 else 0 := rfl

@[simp, grind =]
theorem powColorWeight_zero (d p₁ p₂ : ℕ) : powColorWeight d p₁ p₂ 0 = 0 := by
  simp [powColorWeight]

/-- Evaluation of `powColorWeight` at `m = k ^ d` when `1 ≤ d`, `0 < k`, and `¬ p₂ ∣ k`. -/
theorem powColorWeight_pow_of_not_dvd {d p₁ p₂ k : ℕ} (hd : 1 ≤ d) (hk : 0 < k)
    (hnd : ¬ p₂ ∣ k) :
    powColorWeight d p₁ p₂ (k ^ d) = p₁ ^ d - 1 := by
  rw [powColorWeight_def,
    ite_eq_left ((isPowPartNotDvdOne_iff_not_dvd_base hd).mpr ⟨k, hk, rfl, hnd⟩)]

/-- Vanishing of `powColorWeight` when `¬ IsPowPartNotDvdOne d p₂ m` (e.g., `p₂ ∣ k`). -/
theorem powColorWeight_pow_of_dvd {d p₁ p₂ k : ℕ} (hd : 1 ≤ d) (hdvd : p₂ ∣ k) :
    powColorWeight d p₁ p₂ (k ^ d) = 0 := by
  rw [powColorWeight_def, ite_eq_right]
  intro h
  obtain ⟨j, _, hj, hjnd⟩ := (isPowPartNotDvdOne_iff_not_dvd_base hd).mp h
  obtain rfl : j = k := pow_inj_of_one_le hd hj
  exact hjnd hdvd

/-- Number of $\alpha$-colored partitions of $n$ with distinct colored parts (`Λ.parts.Nodup`). -/
noncomputable def distinctColoredPartitionCount (α : ℕ → ℕ) (n : ℕ) : ℕ :=
  #(Finset.univ.filter fun Λ : ColoredPartition α n ↦ Λ.parts.Nodup)

/-- Definitional unfolding of `distinctColoredPartitionCount`. -/
theorem distinctColoredPartitionCount_def (α : ℕ → ℕ) (n : ℕ) :
    distinctColoredPartitionCount α n =
      #(Finset.univ.filter fun Λ : ColoredPartition α n ↦ Λ.parts.Nodup) := rfl

@[simp, grind =]
theorem distinctColoredPartitionCount_zero (α : ℕ → ℕ) :
    distinctColoredPartitionCount α 0 = 1 := by
  rw [distinctColoredPartitionCount_def]
  have hflt : (Finset.univ.filter fun Λ : ColoredPartition α 0 ↦ Λ.parts.Nodup) = Finset.univ := by
    ext Λ
    simp [ColoredPartition.eq_empty Λ]
  rw [hflt, Finset.card_univ, Fintype.card_unique]

/-- Number $B_{p_1, p_2}(n)$ of partitions of $n$ into distinct $d$-th powers not divisible by
$p_2^d$ with $p_1^d - 1$ colors. -/
noncomputable def powPartitionB (d p₁ p₂ n : ℕ) : ℕ :=
  distinctColoredPartitionCount (powColorWeight d p₁ p₂) n

/-- Definitional unfolding of `powPartitionB`. -/
theorem powPartitionB_def (d p₁ p₂ n : ℕ) :
    powPartitionB d p₁ p₂ n = distinctColoredPartitionCount (powColorWeight d p₁ p₂) n := rfl

@[simp, grind =]
theorem powPartitionB_zero (d p₁ p₂ : ℕ) : powPartitionB d p₁ p₂ 0 = 1 :=
  distinctColoredPartitionCount_zero _

/-- Number $C_{p_1, p_2}(n)$ of partitions of $n$ into $d$-th powers not divisible by $p_2^d$
with $p_1^d - 1$ colors. -/
noncomputable def powPartitionC (d p₁ p₂ n : ℕ) : ℕ :=
  Fintype.card (ColoredPartition (powColorWeight d p₁ p₂) n)

/-- Definitional unfolding of `powPartitionC`. -/
theorem powPartitionC_def (d p₁ p₂ n : ℕ) :
    powPartitionC d p₁ p₂ n = Fintype.card (ColoredPartition (powColorWeight d p₁ p₂) n) := rfl

/-- Bridge from `powPartitionC` to `weightedPartitionCount (powColorWeight d p₁ p₂)`. -/
theorem powPartitionC_eq_weightedPartitionCount (d p₁ p₂ n : ℕ) :
    powPartitionC d p₁ p₂ n = weightedPartitionCount (powColorWeight d p₁ p₂) n :=
  card_coloredPartition (powColorWeight d p₁ p₂) n

@[simp, grind =]
theorem powPartitionC_zero (d p₁ p₂ : ℕ) : powPartitionC d p₁ p₂ 0 = 1 := by
  rw [powPartitionC_eq_weightedPartitionCount, weightedPartitionCount_zero]

/-- Computable DP evaluation bridge for `powPartitionC d p₁ p₂ n`. -/
theorem powPartitionC_eq_compute (d p₁ p₂ n : ℕ) :
    powPartitionC d p₁ p₂ n = weightedPartitionCompute (powColorWeight d p₁ p₂) n := by
  rw [powPartitionC_eq_weightedPartitionCount, weightedPartitionCompute_eq]

/-- Number $D_{p_2}(n)$ of partitions of $n$ into $d$-th powers of odd integers in which no part
appears more than $p_2^d - 1$ times (`< p₂^d`). -/
def powPartitionD (d p₂ n : ℕ) : ℕ :=
  #(Nat.Partition.restricted n (IsOddPowPart d) ∩ Nat.Partition.countRestricted n (p₂ ^ d))

/-- Definitional unfolding of `powPartitionD`. -/
theorem powPartitionD_def (d p₂ n : ℕ) :
    powPartitionD d p₂ n =
      #(Nat.Partition.restricted n (IsOddPowPart d) ∩
        Nat.Partition.countRestricted n (p₂ ^ d)) := rfl

@[simp, grind =]
theorem powPartitionD_zero (d p₂ : ℕ) : powPartitionD d p₂ 0 = 1 := by
  rw [powPartitionD_def]
  have hsub : (Nat.Partition.restricted 0 (IsOddPowPart d) ∩
      Nat.Partition.countRestricted 0 (p₂ ^ d)) = Finset.univ := by
    ext p
    simp [Nat.Partition.restricted, Nat.Partition.countRestricted,
      Nat.Partition.partition_zero_parts]
  rw [hsub, Finset.card_univ, Fintype.card_unique]

/-- For `1 ≤ p₂`, `p.parts.count m < p₂ ^ d` matches "no part appears more than
$p_2^d - 1$ times" (`p.parts.count m ≤ p₂ ^ d - 1`). -/
theorem powPartitionD_eq_card_filter_le {d p₂ n : ℕ} (hp₂ : 1 ≤ p₂) :
    powPartitionD d p₂ n =
      #(Finset.univ.filter fun p : Nat.Partition n ↦
        (∀ m ∈ p.parts, IsOddPowPart d m) ∧ ∀ m ∈ p.parts, p.parts.count m ≤ p₂ ^ d - 1) := by
  rw [powPartitionD_def]
  have hpos : 1 ≤ p₂ ^ d := Nat.one_le_pow d p₂ hp₂
  congr 1; ext p
  simp only [Finset.mem_inter, Nat.Partition.restricted, Nat.Partition.countRestricted,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr Iff.rfl (forall₂_congr fun m _ ↦ ?_)
  omega

/-- Divisor $d$-th power sum $\sigma^{(d)}(n) := \sum_{k^d \mid n} k^d$ with $\sigma^{(d)}(0) = 0$.
-/
def sigmaPow (d n : ℕ) : ℕ :=
  if n = 0 then 0 else ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k ^ d ∣ n), k ^ d

/-- Definitional unfolding of `sigmaPow`. -/
theorem sigmaPow_def (d n : ℕ) :
    sigmaPow d n =
      if n = 0 then 0 else ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ k ^ d ∣ n), k ^ d := rfl

@[simp, grind =]
theorem sigmaPow_zero (d : ℕ) : sigmaPow d 0 = 0 := by simp [sigmaPow]

@[simp, grind =]
theorem sigmaPow_one (d : ℕ) : sigmaPow d 1 = 1 := by
  rw [sigmaPow_def, ite_eq_right Nat.one_ne_zero, Finset.Icc_self, Finset.sum_filter]
  simp

/-- Bridge from `sigmaPow d n` to `weightedDivisorSum` for `1 ≤ d`. -/
theorem sigmaPow_eq_weightedDivisorSum {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    sigmaPow d n = weightedDivisorSum ({m | IsPowPart d m}.indicator (fun _ ↦ 1)) n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [sigmaPow_def, ite_eq_right hn.ne', weightedDivisorSum_def]
    have hsum : (∑ m ∈ n.divisors, m * {m | IsPowPart d m}.indicator (fun _ ↦ 1) m) =
        ∑ m ∈ n.divisors.filter (IsPowPart d), m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : IsPowPart d m
      · simp [Set.indicator_of_mem, hm]
      · simp [Set.indicator_of_notMem, hm]
    rw [hsum]
    refine Finset.sum_bij (fun k _ ↦ k ^ d) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at hk ⊢
      exact ⟨⟨hk.2, hn.ne'⟩, isPowPart_pow hk.1.1⟩
    · intro a _ b _ hab
      exact pow_inj_of_one_le hd hab
    · intro m hm
      simp only [Finset.mem_filter, Nat.mem_divisors] at hm
      obtain ⟨k, hk, rfl⟩ := hm.2
      have hkd : k ^ d ≤ n := Nat.le_of_dvd hn hm.1.1
      have hkle : k ≤ k ^ d := le_trans (by simp) (Nat.pow_le_pow_right hk hd)
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkle.trans hkd⟩, hm.1.1⟩, rfl⟩

/-! ### Exact concrete values and non-vacuity computations -/

private lemma eq_replicate_one_of_odd_sq_lt_nine {n : ℕ} (hn : n < 9)
    {p : Nat.Partition n} (hp : p ∈ Nat.Partition.restricted n (IsOddPowPart 2)) :
    p.parts = Multiset.replicate n 1 := by
  have hall : ∀ m ∈ p.parts, m = 1 := by
    intro m hm
    obtain ⟨k, hodd, rfl⟩ := (Finset.mem_filter.mp hp).2 m hm
    have hmn : k ^ 2 ≤ n := Nat.Partition.le_of_mem_parts hm
    have hklt : k < 3 := by
      by_contra! hge
      have hk9 : 9 ≤ k ^ 2 := by nlinarith
      omega
    have hkmod : k % 2 = 1 := Nat.odd_iff.mp hodd
    have hkeq : k = 1 := by omega
    simp [hkeq]
  have hrep := Multiset.eq_replicate_card.mpr hall
  have hcard : Multiset.card p.parts = n := by
    simpa [Multiset.sum_replicate, smul_eq_mul, mul_one] using
      (congrArg Multiset.sum hrep.symm).trans p.parts_sum
  rwa [hcard] at hrep

/-- Closed form for $D_{p_2}(n)$ at $d = 2$ and $1 \le n < 9$: equals `1` if `n < p₂^2` and `0`
otherwise. -/
theorem powPartitionD_two_of_lt_nine {p₂ n : ℕ} (hn1 : 1 ≤ n) (hn9 : n < 9) :
    powPartitionD 2 p₂ n = if n < p₂ ^ 2 then 1 else 0 := by
  rw [powPartitionD_def]
  let ones : Nat.Partition n :=
    { parts := Multiset.replicate n 1
      parts_pos := fun {m} hm ↦ by rw [(Multiset.mem_replicate.mp hm).2]; exact Nat.one_pos
      parts_sum := by simp }
  by_cases hlt : n < p₂ ^ 2
  · rw [ite_eq_left hlt, Finset.card_eq_one]
    refine ⟨ones, Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and, ones]
      intro m hm
      rw [(Multiset.mem_replicate.mp hm).2]
      exact ⟨1, odd_one, one_pow 2⟩
    · simp only [Nat.Partition.countRestricted, Finset.mem_filter, Finset.mem_univ, true_and, ones]
      intro m hm
      rw [(Multiset.mem_replicate.mp hm).2, Multiset.count_replicate]
      simpa using hlt
    · intro q hq
      ext1
      exact eq_replicate_one_of_odd_sq_lt_nine hn9 (Finset.mem_inter.mp hq).1
  · rw [ite_eq_right hlt, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_inter.mp hq
    have hparts := eq_replicate_one_of_odd_sq_lt_nine hn9 hq1
    have hmem : 1 ∈ q.parts := by rw [hparts]; exact Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
    have hcnt := (Finset.mem_filter.mp hq2).2 1 hmem
    rw [hparts, Multiset.count_replicate] at hcnt
    simp only [↓reduceIte] at hcnt
    omega

/-- Exact value $D_3(9) = 1$ (since $9 = 3^2$ is the unique odd-square partition of $9$ with all
multiplicities $< 9$). -/
theorem powPartitionD_two_three_nine : powPartitionD 2 3 9 = 1 := by
  rw [powPartitionD_def, Finset.card_eq_one]
  refine ⟨Nat.Partition.indiscrete 9, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩⟩
  · simp only [Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.Partition.indiscrete_parts (by decide : (9 : ℕ) ≠ 0)]
    intro m hm
    rw [Multiset.mem_singleton.mp hm]
    exact ⟨3, by decide, by decide⟩
  · simp only [Nat.Partition.countRestricted, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.Partition.indiscrete_parts (by decide : (9 : ℕ) ≠ 0)]
    intro m hm
    rw [Multiset.mem_singleton.mp hm]
    simp
  · intro q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_inter.mp hq
    have hmem_case : ∀ m ∈ q.parts, m = 1 ∨ m = 9 := by
      intro m hm
      obtain ⟨k, hodd, rfl⟩ := (Finset.mem_filter.mp hq1).2 m hm
      have hmn : k ^ 2 ≤ 9 := Nat.Partition.le_of_mem_parts hm
      have hklt : k < 4 := by
        by_contra! hge
        have hk16 : 16 ≤ k ^ 2 := by nlinarith
        omega
      have hkmod : k % 2 = 1 := Nat.odd_iff.mp hodd
      have hk13 : k = 1 ∨ k = 3 := by omega
      rcases hk13 with rfl | rfl <;> simp
    by_cases h9 : 9 ∈ q.parts
    · have hsum : 9 + (q.parts.erase 9).sum = 9 := by
        simpa [q.parts_sum] using congrArg Multiset.sum (Multiset.cons_erase h9)
      have he0 : q.parts.erase 9 = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
        have hxpos := q.parts_pos (Multiset.mem_of_mem_erase hx)
        have hxle : x ≤ (q.parts.erase 9).sum := Multiset.le_sum_of_mem hx
        omega
      ext1
      rw [Nat.Partition.indiscrete_parts (by decide : (9 : ℕ) ≠ 0)]
      simpa [he0] using (Multiset.cons_erase h9).symm
    · have hall1 : ∀ m ∈ q.parts, m = 1 := fun m hm ↦
        (hmem_case m hm).resolve_right (fun h ↦ h9 (h ▸ hm))
      have hrep := Multiset.eq_replicate_card.mpr hall1
      have hcard : q.parts.card = 9 := by
        simpa [Multiset.sum_replicate, smul_eq_mul, mul_one] using
          (congrArg Multiset.sum hrep.symm).trans q.parts_sum
      rw [hcard] at hrep
      have h1mem : 1 ∈ q.parts := by rw [hrep]; simp
      have hcnt := (Finset.mem_filter.mp hq2).2 1 h1mem
      rw [hrep, Multiset.count_replicate] at hcnt
      simp at hcnt

/-- Exact small values of $p_2(n)$ for $n = 2, \dots, 10$, verified by
`weightedPartitionCompute`. -/
theorem powPartitionCount_two_small_values :
    powPartitionCount 2 2 = 1 ∧ powPartitionCount 2 3 = 1 ∧
      powPartitionCount 2 4 = 2 ∧ powPartitionCount 2 5 = 2 ∧
      powPartitionCount 2 6 = 2 ∧ powPartitionCount 2 7 = 2 ∧
      powPartitionCount 2 8 = 3 ∧ powPartitionCount 2 9 = 4 ∧
      powPartitionCount 2 10 = 4 := by
  simp_rw [powPartitionCount_eq_compute]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

/-- Exact small values of $A_{2,3}$, $C_{2,3}$, $C_{3,2}$, $D_3$, and $D_2$ for $d = 2$
serving as joint intended-domain computation witnesses. -/
theorem powPartition_two_three_small_values :
    powPartitionA 2 2 3 1 = 1 ∧ powPartitionA 2 2 3 2 = 1 ∧
      powPartitionA 2 2 3 4 = 1 ∧ powPartitionA 2 2 3 9 = 1 ∧
      powPartitionC 2 2 3 1 = 3 ∧ powPartitionC 2 2 3 2 = 6 ∧
      powPartitionC 2 3 2 1 = 8 ∧
      powPartitionD 2 3 1 = 1 ∧ powPartitionD 2 3 4 = 1 ∧
      powPartitionD 2 3 9 = 1 ∧ powPartitionD 2 2 4 = 0 := by
  simp_rw [powPartitionA_eq_compute, powPartitionC_eq_compute]
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, powPartitionD_two_three_nine, ?_⟩
  · simp [powPartitionD_two_of_lt_nine (p₂ := 3) (n := 1)]
  · simp [powPartitionD_two_of_lt_nine (p₂ := 3) (n := 4)]
  · simp [powPartitionD_two_of_lt_nine (p₂ := 2) (n := 4)]

end Papers.arxiv_2102_05355
