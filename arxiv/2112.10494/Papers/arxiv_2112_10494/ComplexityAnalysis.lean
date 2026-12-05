module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hossein Bahonar, Mohammad Javad
   Omidi, "Centralized QoS-Aware Resource Allocation for D2D Communications with Multiple D2D
   Pairs in One Resource Block", arXiv:2112.10494 (v1), https://arxiv.org/abs/2112.10494, DOI:
   https://doi.org/10.1109/ICEE.2018.8472554. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10494.SystemModel
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Complexity and Signaling Overhead Analysis (`arXiv:2112.10494v1`)

This module formalizes Section V (`\label{SecComp}`, lines 418–450) and the `N = 5, M = 25`
parameter benchmark from Table I of Mohammad Hossein Bahonar and Mohammad Javad
Omidi, *Centralized QoS-Aware Resource Allocation for D2D Communications with Multiple D2D Pairs
in One Resource Block* (`arXiv:2112.10494v1`).

## Main declarations

* `singlePairStatesPerCue` and `multiPairStatesPerCue`: per-CUE matching state counts (`m + 1`
  under at-most-one-pair-per-RB reuse and `2 ^ m` under arbitrary multi-pair reuse), with
  cardinality theorems `card_option_fin_eq_singlePairStatesPerCue`,
  `card_finset_fin_eq_multiPairStatesPerCue`, and comparisons
  `singlePairStatesPerCue_le_multiPairStatesPerCue` and
  `singlePairStatesPerCue_lt_multiPairStatesPerCue`.
* `optimalMatchingStates`: total per-CUE subset matching state count `n * ∑ k, Nat.choose m k`,
  with binomial identity `optimalMatchingStates_eq` (`n * 2 ^ m`), cardinality theorem
  `card_cue_subset_pairs_eq`, and admission bound `proposed_admissions_lt_optimalMatchingStates`.
* `validReuseEquiv` and `card_validReuse_eq`: explicit equivalence between valid reuse matrices
  `{ρ : ReuseMatrix n m // IsValidReuse ρ}` and column assignments `Fin m → Option (Fin n)`,
  proving `Fintype.card {ρ : ReuseMatrix n m // IsValidReuse ρ} = (n + 1) ^ m`, together with the
  comparison `optimalMatchingStates_lt_card_validReuse` for `2 ≤ n` and `2 ≤ m`.
* `optimalSignalingOverhead`: total channel-gain signaling count `n * (m + 1) + 2 * m + m * (m - 1)`
  for exhaustive/AllCSI allocation, decomposed into the five channel-gain families of
  `D2DCellularNetwork` in `optimalSignalingOverhead_eq_link_sum`, `card_offDiag_d2d_pairs`, and
  `optimalSignalingOverhead_eq_channel_gain_cards`.
* `rbD2dSet` and `proposedSignalingOverhead`: per-RB admitted D2D pair sets and intra-RB signaling
  overhead `n * (m + 1) + 2 * m + ∑ i, (S i).card * ((S i).card - 1)`, with intra-RB off-diagonal
  pair characterization (`proposedSignalingOverhead_eq_intra_rb_offDiag`), uniform-load closed form
  (`proposedSignalingOverhead_uniform_eq`), overhead dominance
  (`proposedSignalingOverhead_le_optimal`, `proposedSignalingOverhead_lt_optimal_of_two_rbs`), and
  cross-RB reduction identity (`signalingReduction_eq_cross_pairs`).
* `tableI_benchmark_n5_m25`: concrete benchmark witness for `n = 5` CUEs and `m = 25` D2D pairs.

## Source correspondence

All references are to compiled lines of `bare_conf.tex`
(`arXiv:2112.10494v1`), ignoring `%`-commented lines:
* Section V (`\label{SecComp}`, lines 420–421): `singlePairStatesPerCue`,
  `card_option_fin_eq_singlePairStatesPerCue`, `multiPairStatesPerCue`,
  `card_finset_fin_eq_multiPairStatesPerCue`, `singlePairStatesPerCue_le_multiPairStatesPerCue`,
  and `singlePairStatesPerCue_lt_multiPairStatesPerCue`.
* Section V, `\eqref{NStatesOptimal}` (lines 422–427): `optimalMatchingStates`,
  `optimalMatchingStates_eq`, `card_cue_subset_pairs_eq`, `validReuseEquiv`,
  `card_validReuse_eq`, and `proposed_admissions_lt_optimalMatchingStates`.
* Section V, `\eqref{NSignalingOptimal}` (lines 438–443): `optimalSignalingOverhead`,
  `optimalSignalingOverhead_eq_link_sum`, `card_offDiag_d2d_pairs`, and
  `optimalSignalingOverhead_eq_channel_gain_cards`.
* Section V, `\eqref{NSignalingProposed}` (lines 444–450): `rbD2dSet`, `proposedSignalingOverhead`,
  `proposedSignalingOverhead_eq_intra_rb_offDiag`, `proposedSignalingOverhead_uniform_eq`,
  `proposedSignalingOverhead_le_optimal`, `proposedSignalingOverhead_lt_optimal_of_two_rbs`, and
  `signalingReduction_eq_cross_pairs`.
* Section VI, Table I (`\label{T2}`, lines 473–474): `tableI_benchmark_n5_m25`.
-/

namespace Papers.arxiv_2112_10494

@[expose] public section

open Finset

/-! ### 1. Per-CUE and Total Matching State Counts -/

/-- Number of possible D2D matching states for a single CUE when at most one D2D pair may reuse
each resource block (`m + 1`). -/
def singlePairStatesPerCue (m : ℕ) : ℕ :=
  m + 1

/-- Definitional unfolding of `Papers.arxiv_2112_10494.singlePairStatesPerCue`. -/
theorem singlePairStatesPerCue_def :
    singlePairStatesPerCue = fun m ↦ m + 1 :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.singlePairStatesPerCue`. -/
@[simp, grind =]
theorem singlePairStatesPerCue_apply (m : ℕ) :
    singlePairStatesPerCue m = m + 1 :=
  rfl

/-- Cardinality interpretation of single-pair matching states per CUE: there are `m + 1` choices
in `Option (Fin m)` (either no pair or one of the `m` D2D pairs). -/
theorem card_option_fin_eq_singlePairStatesPerCue (m : ℕ) :
    Fintype.card (Option (Fin m)) = singlePairStatesPerCue m := by
  rw [Fintype.card_option, Fintype.card_fin, singlePairStatesPerCue_apply]

/-- Number of possible D2D matching states for a single CUE when any subset of the `m` D2D pairs
may reuse its resource block (`2 ^ m`). -/
def multiPairStatesPerCue (m : ℕ) : ℕ :=
  2 ^ m

/-- Definitional unfolding of `Papers.arxiv_2112_10494.multiPairStatesPerCue`. -/
theorem multiPairStatesPerCue_def :
    multiPairStatesPerCue = fun m ↦ 2 ^ m :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.multiPairStatesPerCue`. -/
@[simp, grind =]
theorem multiPairStatesPerCue_apply (m : ℕ) :
    multiPairStatesPerCue m = 2 ^ m :=
  rfl

/-- Cardinality interpretation of multi-pair matching states per CUE: there are `2 ^ m` subsets
in `Finset (Fin m)`. -/
theorem card_finset_fin_eq_multiPairStatesPerCue (m : ℕ) :
    Fintype.card (Finset (Fin m)) = multiPairStatesPerCue m := by
  rw [Fintype.card_finset, Fintype.card_fin, multiPairStatesPerCue_apply]

/-- For every number `m` of D2D pairs, single-pair per-CUE states never exceed multi-pair per-CUE
states. -/
theorem singlePairStatesPerCue_le_multiPairStatesPerCue (m : ℕ) :
    singlePairStatesPerCue m ≤ multiPairStatesPerCue m := by
  rw [singlePairStatesPerCue_apply, multiPairStatesPerCue_apply]
  induction m with
  | zero => decide
  | succ k ih =>
    calc
      k + 1 + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left Nat.one_le_two_pow _
      _ = 2 ^ (k + 1) := by ring

/-- Whenever `2 ≤ m`, multi-pair reuse admits strictly more per-CUE matching states than
single-pair reuse. -/
theorem singlePairStatesPerCue_lt_multiPairStatesPerCue {m : ℕ} (hm : 2 ≤ m) :
    singlePairStatesPerCue m < multiPairStatesPerCue m := by
  rw [singlePairStatesPerCue_apply, multiPairStatesPerCue_apply]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero => decide
  | succ j ih =>
    calc
      (j + 1 + 2) + 1 = (j + 2 + 1) + 1 := by ring
      _ < 2 ^ (j + 2) + 1 := Nat.add_lt_add_right ih 1
      _ ≤ 2 ^ (j + 2) + 2 ^ (j + 2) := Nat.add_le_add_left Nat.one_le_two_pow _
      _ = 2 ^ (j + 1 + 2) := by ring

/-- Total per-CUE subset matching state count across `n` CUEs and `m` D2D pairs, summed by subset
size `k ∈ {0, ..., m}`. -/
def optimalMatchingStates (n m : ℕ) : ℕ :=
  n * ∑ k ∈ Finset.range (m + 1), Nat.choose m k

/-- Definitional unfolding of `Papers.arxiv_2112_10494.optimalMatchingStates`. -/
theorem optimalMatchingStates_def :
    optimalMatchingStates = fun n m ↦ n * ∑ k ∈ Finset.range (m + 1), Nat.choose m k :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.optimalMatchingStates`. -/
@[simp, grind =]
theorem optimalMatchingStates_apply (n m : ℕ) :
    optimalMatchingStates n m = n * ∑ k ∈ Finset.range (m + 1), Nat.choose m k :=
  rfl

/-- Closed-form binomial identity for the total per-CUE subset matching state count:
`optimalMatchingStates n m = n * 2 ^ m`. -/
theorem optimalMatchingStates_eq (n m : ℕ) :
    optimalMatchingStates n m = n * 2 ^ m := by
  rw [optimalMatchingStates_apply, Nat.sum_range_choose]

/-- Relation between total matching states and per-CUE multi-pair states. -/
theorem optimalMatchingStates_eq_mul_multiPairStatesPerCue (n m : ℕ) :
    optimalMatchingStates n m = n * multiPairStatesPerCue m := by
  rw [optimalMatchingStates_eq, multiPairStatesPerCue_apply]

/-- Combinatorial interpretation of `optimalMatchingStates n m` as the cardinality of pairs
`(i, S)` consisting of a CUE `i` and a subset `S` of D2D pairs. -/
theorem card_cue_subset_pairs_eq (n m : ℕ) :
    Fintype.card (Fin n × Finset (Fin m)) = optimalMatchingStates n m := by
  rw [Fintype.card_prod, Fintype.card_fin, card_finset_fin_eq_multiPairStatesPerCue,
    multiPairStatesPerCue_apply, optimalMatchingStates_eq]

private lemma findCue_eq_some_iff {n m : ℕ} {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ)
    (j : Fin m) (i : Fin n) :
    (if h : ∃ k : Fin n, ρ k j = 1 then
      some (Fin.find (fun k : Fin n ↦ ρ k j = 1) h)
    else none) = some i ↔ ρ i j = 1 := by
  split_ifs with hex
  · constructor
    · intro h
      injection h with heq
      rw [← heq]
      exact Fin.find_spec (p := fun k : Fin n ↦ ρ k j = 1) hex
    · intro hi
      congr 1
      have hspec := Fin.find_spec (p := fun k : Fin n ↦ ρ k j = 1) hex
      by_contra hne
      have hz := hρ.eq_zero_of_ne_of_eq_one hi hne
      omega
  · exact ⟨fun h ↦ False.elim h, fun hi ↦ absurd ⟨i, hi⟩ hex⟩

private lemma findCue_eq_none_iff {n m : ℕ} {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ)
    (j : Fin m) :
    (if h : ∃ k : Fin n, ρ k j = 1 then
      some (Fin.find (fun k : Fin n ↦ ρ k j = 1) h)
    else none) = none ↔ reuseCount ρ j = 0 := by
  split_ifs with hex
  · constructor
    · intro h
      exact False.elim h
    · intro h0
      exfalso
      obtain ⟨i, hi⟩ := hex
      have hz := hρ.eq_zero_of_reuseCount_eq_zero h0 i
      omega
  · constructor
    · intro _
      have hzero : ∀ i : Fin n, ρ i j = 0 := fun i ↦ by
        rcases ((isValidReuse_iff ρ).mp hρ).1 i j with h0 | h1
        · exact h0
        · exact False.elim (hex ⟨i, h1⟩)
      rw [reuseCount_apply]
      exact Finset.sum_eq_zero fun i _ ↦ hzero i
    · intro _
      rfl

/-- Explicit equivalence between valid resource reuse matrices `ρ : ReuseMatrix n m` (in which
each D2D pair reuses at most one CUE's RB) and column-assignment maps `Fin m → Option (Fin n)`. -/
def validReuseEquiv (n m : ℕ) :
    {ρ : ReuseMatrix n m // IsValidReuse ρ} ≃ (Fin m → Option (Fin n)) where
  toFun x j :=
    if h : ∃ i : Fin n, x.1 i j = 1 then
      some (Fin.find (fun i : Fin n ↦ x.1 i j = 1) h)
    else none
  invFun f :=
    ⟨Matrix.of fun i j ↦ if f j = some i then 1 else 0, by
      rw [isValidReuse_iff]
      refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
      · simp only [Matrix.of_apply]
        split_ifs <;> simp
      · rw [reuseCount_apply]
        simp only [Matrix.of_apply]
        cases hf : f j with
        | none => simp
        | some i₀ =>
          simp only [Option.some.injEq]
          rw [Finset.sum_ite_eq Finset.univ i₀ (fun _ ↦ 1)]
          simp⟩
  left_inv x := by
    rcases x with ⟨ρ, hρ⟩
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply]
    by_cases h : (if h₁ : ∃ k : Fin n, ρ k j = 1 then
        some (Fin.find (fun k : Fin n ↦ ρ k j = 1) h₁) else none) = some i
    · simp only [h, ↓reduceIte]
      exact ((findCue_eq_some_iff hρ j i).mp h).symm
    · simp only [h, ↓reduceIte]
      rcases ((isValidReuse_iff ρ).mp hρ).1 i j with hx0 | hx1
      · exact hx0.symm
      · exact False.elim (h ((findCue_eq_some_iff hρ j i).mpr hx1))
  right_inv f := by
    funext j
    let ρ : ReuseMatrix n m := Matrix.of fun i j ↦ if f j = some i then 1 else 0
    have hρ : IsValidReuse ρ := by
      rw [isValidReuse_iff]
      refine ⟨fun i c ↦ ?_, fun c ↦ ?_⟩
      · simp only [ρ, Matrix.of_apply]
        split_ifs <;> simp
      · rw [reuseCount_apply]
        simp only [ρ, Matrix.of_apply]
        cases hc : f c with
        | none => simp
        | some i₀ =>
          simp only [Option.some.injEq]
          rw [Finset.sum_ite_eq Finset.univ i₀ (fun _ ↦ 1)]
          simp
    cases hf : f j with
    | none =>
      change (if h : ∃ i : Fin n, ρ i j = 1 then
        some (Fin.find (fun i : Fin n ↦ ρ i j = 1) h) else none) = none
      rw [findCue_eq_none_iff hρ j, reuseCount_apply]
      simp [ρ, hf]
    | some i₀ =>
      change (if h : ∃ i : Fin n, ρ i j = 1 then
        some (Fin.find (fun i : Fin n ↦ ρ i j = 1) h) else none) = some i₀
      rw [findCue_eq_some_iff hρ j i₀]
      simp [ρ, hf]

/-- Definitional unfolding of `Papers.arxiv_2112_10494.validReuseEquiv`. -/
theorem validReuseEquiv_def (n m : ℕ) (x : {ρ : ReuseMatrix n m // IsValidReuse ρ})
    (j : Fin m) :
    validReuseEquiv n m x j =
      if h : ∃ i : Fin n, x.1 i j = 1 then
        some (Fin.find (fun i : Fin n ↦ x.1 i j = 1) h)
      else none :=
  rfl

/-- Evaluation lemma for the inverse of `Papers.arxiv_2112_10494.validReuseEquiv`. -/
@[simp, grind =]
theorem validReuseEquiv_symm_apply (n m : ℕ) (f : Fin m → Option (Fin n)) (i : Fin n)
    (j : Fin m) :
    ((validReuseEquiv n m).symm f).1 i j = if f j = some i then 1 else 0 :=
  rfl

/-- Characterization of when `validReuseEquiv n m x j` equals `some i`. -/
@[simp, grind =]
theorem validReuseEquiv_apply_eq_some_iff (n m : ℕ)
    (x : {ρ : ReuseMatrix n m // IsValidReuse ρ}) (j : Fin m) (i : Fin n) :
    validReuseEquiv n m x j = some i ↔ x.1 i j = 1 := by
  rcases x with ⟨ρ, hρ⟩
  exact findCue_eq_some_iff hρ j i

/-- Characterization of when `validReuseEquiv n m x j` equals `none`. -/
@[simp, grind =]
theorem validReuseEquiv_apply_eq_none_iff (n m : ℕ)
    (x : {ρ : ReuseMatrix n m // IsValidReuse ρ}) (j : Fin m) :
    validReuseEquiv n m x j = none ↔ reuseCount x.1 j = 0 := by
  rcases x with ⟨ρ, hρ⟩
  exact findCue_eq_none_iff hρ j

/-- Canonical `Fintype` instance on valid reuse matrices induced by `validReuseEquiv`. -/
instance instFintypeValidReuse (n m : ℕ) :
    Fintype {ρ : ReuseMatrix n m // IsValidReuse ρ} :=
  Fintype.ofEquiv (Fin m → Option (Fin n)) (validReuseEquiv n m).symm

/-- Exact count of all globally valid resource reuse matrices for `n` CUEs and `m` D2D pairs:
each of the `m` D2D pairs independently selects either one of the `n` CUEs or denial (`none`),
yielding `(n + 1) ^ m` matrices. -/
theorem card_validReuse_eq (n m : ℕ) :
    Fintype.card {ρ : ReuseMatrix n m // IsValidReuse ρ} = (n + 1) ^ m := by
  rw [Fintype.card_congr (validReuseEquiv n m), Fintype.card_fun, Fintype.card_option,
    Fintype.card_fin, Fintype.card_fin]

/-- For a single CUE (`n = 1`), the per-CUE subset state count equals the number of valid reuse
matrices. -/
theorem optimalMatchingStates_eq_card_validReuse_of_one (m : ℕ) :
    optimalMatchingStates 1 m = Fintype.card {ρ : ReuseMatrix 1 m // IsValidReuse ρ} := by
  rw [optimalMatchingStates_eq, card_validReuse_eq, one_mul]

/-- Whenever `2 ≤ n` and `2 ≤ m`, the number of globally valid reuse matrices strictly exceeds the
per-CUE subset count `n * 2 ^ m`. -/
theorem optimalMatchingStates_lt_card_validReuse {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    optimalMatchingStates n m < Fintype.card {ρ : ReuseMatrix n m // IsValidReuse ρ} := by
  rw [optimalMatchingStates_eq, card_validReuse_eq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
    clear hn
    calc
      (t + 2) * 2 ^ (0 + 2) = 4 * t + 8 := by ring
      _ < 6 * t + 9 := by omega
      _ ≤ t ^ 2 + 6 * t + 9 := Nat.le_add_left _ _
      _ = (t + 2 + 1) ^ (0 + 2) := by ring
  | succ j ih =>
    calc
      n * 2 ^ (j + 1 + 2) = 2 * (n * 2 ^ (j + 2)) := by ring
      _ < 2 * (n + 1) ^ (j + 2) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (n + 1) * (n + 1) ^ (j + 2) := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 1) ^ (j + 1 + 2) := by ring

/-- Any admission count `k ≤ m` across `n ≥ 1` CUEs is strictly smaller than the exhaustive
per-CUE subset matching state count `optimalMatchingStates n m`. -/
theorem proposed_admissions_lt_optimalMatchingStates {n m : ℕ} (k : ℕ)
    (hk : k ≤ m) (hn : 1 ≤ n) : k < optimalMatchingStates n m := by
  rw [optimalMatchingStates_eq]
  calc
    k ≤ m := hk
    _ < 2 ^ m := Nat.lt_two_pow_self
    _ = 1 * 2 ^ m := (one_mul _).symm
    _ ≤ n * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) hn

/-- For any reuse matrix, the number of admitted D2D pairs is strictly smaller than
`optimalMatchingStates n m` whenever `1 ≤ n`. -/
theorem admittedPairs_card_lt_optimalMatchingStates {n m : ℕ} (ρ : ReuseMatrix n m)
    (hn : 1 ≤ n) :
    (Finset.univ.filter (fun j : Fin m ↦ reuseCount ρ j = 1)).card <
      optimalMatchingStates n m := by
  refine proposed_admissions_lt_optimalMatchingStates _ ?_ hn
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin m)

/-- Under uniform load across `n` CUEs, the total number of mean step evaluations `n * (m / n)` is
bounded above by `m` and is strictly smaller than `optimalMatchingStates n m` when `1 ≤ n`. -/
theorem mean_admissions_lt_optimalMatchingStates {n m : ℕ} (hn : 1 ≤ n) :
    n * (m / n) < optimalMatchingStates n m :=
  proposed_admissions_lt_optimalMatchingStates (n * (m / n)) (Nat.mul_div_le m n) hn

/-! ### 2. Signaling Overhead Analysis -/

/-- Total number of channel gains transmitted to the base station under optimal / AllCSI
centralized resource allocation: `n * (m + 1) + 2 * m + m * (m - 1)`. -/
def optimalSignalingOverhead (n m : ℕ) : ℕ :=
  n * (m + 1) + 2 * m + m * (m - 1)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.optimalSignalingOverhead`. -/
theorem optimalSignalingOverhead_def :
    optimalSignalingOverhead = fun n m ↦ n * (m + 1) + 2 * m + m * (m - 1) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.optimalSignalingOverhead`. -/
@[simp, grind =]
theorem optimalSignalingOverhead_apply (n m : ℕ) :
    optimalSignalingOverhead n m = n * (m + 1) + 2 * m + m * (m - 1) :=
  rfl

/-- Decomposition of `optimalSignalingOverhead` into the five channel-gain families of a
`D2DCellularNetwork`: `gCB` (`n`), `hCD` (`n * m`), `gD` (`m`), `hDB` (`m`), and off-diagonal
`hDD` (`m * (m - 1)`). -/
theorem optimalSignalingOverhead_eq_link_sum (n m : ℕ) :
    optimalSignalingOverhead n m = n + n * m + m + m + m * (m - 1) := by
  rw [optimalSignalingOverhead_apply]
  ring

/-- The number of ordered off-diagonal D2D-to-D2D pairs `(k, j)` with `k ≠ j` equals
`m * (m - 1)`. -/
theorem card_offDiag_d2d_pairs (m : ℕ) :
    (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2)).card = m * (m - 1) := by
  have hfilter :
      Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin m)).offDiag := by
    ext p
    simp [Finset.mem_offDiag]
  rw [hfilter, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one]

/-- Exact match between `optimalSignalingOverhead n m` and the sum of the cardinalities of the
domain index sets of the five channel-gain fields in `D2DCellularNetwork n m`. -/
theorem optimalSignalingOverhead_eq_channel_gain_cards (n m : ℕ) :
    optimalSignalingOverhead n m =
      Fintype.card (Fin n) + Fintype.card (Fin n × Fin m) +
        Fintype.card (Fin m) + Fintype.card (Fin m) +
        (Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2)).card := by
  rw [optimalSignalingOverhead_eq_link_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, card_offDiag_d2d_pairs]

/-- Set of D2D pairs assigned to CUE `i`'s resource block under reuse matrix `ρ`. -/
def rbD2dSet {n m : ℕ} (ρ : ReuseMatrix n m) (i : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun j ↦ ρ i j = 1)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.rbD2dSet`. -/
theorem rbD2dSet_def {n m : ℕ} (ρ : ReuseMatrix n m) :
    rbD2dSet ρ = fun i ↦ Finset.univ.filter (fun j ↦ ρ i j = 1) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.rbD2dSet`. -/
@[simp, grind =]
theorem rbD2dSet_apply {n m : ℕ} (ρ : ReuseMatrix n m) (i : Fin n) :
    rbD2dSet ρ i = Finset.univ.filter (fun j ↦ ρ i j = 1) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2112_10494.rbD2dSet`. -/
theorem mem_rbD2dSet_iff {n m : ℕ} (ρ : ReuseMatrix n m) (i : Fin n) (j : Fin m) :
    j ∈ rbD2dSet ρ i ↔ ρ i j = 1 := by
  simp

/-- Under a valid reuse matrix `ρ`, the per-RB D2D sets `rbD2dSet ρ i` are pairwise disjoint. -/
theorem pairwise_disjoint_rbD2dSet {n m : ℕ} {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ) :
    Pairwise fun i₁ i₂ ↦ Disjoint (rbD2dSet ρ i₁) (rbD2dSet ρ i₂) := by
  intro i₁ i₂ hne
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [mem_rbD2dSet_iff] at hj₁ hj₂
  have hz := hρ.eq_zero_of_ne_of_eq_one hj₁ hne.symm
  omega

/-- Under a valid reuse matrix `ρ`, the union of `rbD2dSet ρ i` over all CUEs `i` equals the
set of admitted D2D pairs (`reuseCount ρ j = 1`). -/
theorem biUnion_rbD2dSet_eq_admitted {n m : ℕ} {ρ : ReuseMatrix n m} (hρ : IsValidReuse ρ) :
    Finset.univ.biUnion (rbD2dSet ρ) =
      Finset.univ.filter (fun j : Fin m ↦ reuseCount ρ j = 1) := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_rbD2dSet_iff, Finset.mem_filter]
  constructor
  · rintro ⟨i, hi⟩
    rcases hρ.reuseCount_eq_zero_or_one j with h0 | h1
    · have hz := hρ.eq_zero_of_reuseCount_eq_zero h0 i
      omega
    · exact h1
  · intro hj
    obtain ⟨i, ⟨hi, _⟩, _⟩ := hρ.exists_unique_cue_of_reuseCount_eq_one hj
    exact ⟨i, hi⟩

/-- Channel-gain signaling overhead of the proposed intra-RB scheme for a family of per-RB
admitted D2D sets `S : Fin n → Finset (Fin m)`. -/
def proposedSignalingOverhead (n m : ℕ) (S : Fin n → Finset (Fin m)) : ℕ :=
  n * (m + 1) + 2 * m + ∑ i, (S i).card * ((S i).card - 1)

/-- Definitional unfolding of `Papers.arxiv_2112_10494.proposedSignalingOverhead`. -/
theorem proposedSignalingOverhead_def :
    proposedSignalingOverhead =
      fun n m S ↦ n * (m + 1) + 2 * m + ∑ i, (S i).card * ((S i).card - 1) :=
  rfl

/-- Evaluation lemma for `Papers.arxiv_2112_10494.proposedSignalingOverhead`. -/
@[simp, grind =]
theorem proposedSignalingOverhead_apply (n m : ℕ) (S : Fin n → Finset (Fin m)) :
    proposedSignalingOverhead n m S =
      n * (m + 1) + 2 * m + ∑ i, (S i).card * ((S i).card - 1) :=
  rfl

/-- Expresses the D2D-to-D2D signaling term of `proposedSignalingOverhead` as the sum over all
resource blocks of the number of ordered intra-RB off-diagonal D2D pairs `(k, j)`. -/
theorem proposedSignalingOverhead_eq_intra_rb_offDiag (n m : ℕ)
    (S : Fin n → Finset (Fin m)) :
    proposedSignalingOverhead n m S =
      n * (m + 1) + 2 * m +
        ∑ i, ((S i ×ˢ S i).filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2)).card := by
  rw [proposedSignalingOverhead_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilter :
      (S i ×ˢ S i).filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2) = (S i).offDiag := by
    ext p
    simp [Finset.mem_offDiag, Finset.mem_product, and_assoc]
  rw [hfilter, Finset.offDiag_card, Nat.mul_sub_one]

/-- When `S` is pairwise disjoint, the intra-RB off-diagonal D2D signaling term equals the
cardinality of all ordered distinct D2D pairs `(k, j)` co-assigned to a common RB. -/
theorem proposedSignalingOverhead_eq_disjoint_intra_rb_offDiag {n m : ℕ}
    (S : Fin n → Finset (Fin m)) (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂)) :
    proposedSignalingOverhead n m S =
      n * (m + 1) + 2 * m +
        (Finset.univ.filter
          (fun p : Fin m × Fin m ↦ p.1 ≠ p.2 ∧ ∃ i, p.1 ∈ S i ∧ p.2 ∈ S i)).card := by
  rw [proposedSignalingOverhead_eq_intra_rb_offDiag]
  congr 1
  have hfilter_eq :
      Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2 ∧ ∃ i, p.1 ∈ S i ∧ p.2 ∈ S i) =
        Finset.univ.biUnion fun i ↦ (S i ×ˢ S i).filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product]
    exact ⟨fun ⟨hne, i, h1, h2⟩ ↦ ⟨i, ⟨h1, h2⟩, hne⟩, fun ⟨i, ⟨h1, h2⟩, hne⟩ ↦ ⟨hne, i, h1, h2⟩⟩
  rw [hfilter_eq, Finset.card_biUnion]
  intro i₁ _ i₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
  exact Finset.disjoint_left.mp (hdisj hne) hp₁.1.1 hp₂.1.1

/-- Closed-form signaling overhead under uniform RB loading: if every CUE admits `q ≥ 1` D2D pairs
and `m = n * q` with `n ≥ 1`, then `proposedSignalingOverhead n m S` equals
`n * (m + 1) + 2 * m + m * (m / n - 1)`. -/
theorem proposedSignalingOverhead_uniform_eq {n m q : ℕ} (S : Fin n → Finset (Fin m))
    (hcard : ∀ i, (S i).card = q) (hm : m = n * q) (hq : 1 ≤ q) (hn : 1 ≤ n) :
    proposedSignalingOverhead n m S = n * (m + 1) + 2 * m + m * (m / n - 1) := by
  rw [proposedSignalingOverhead_apply]
  have hdiv : m / n = q := by
    rw [hm, Nat.mul_div_right q hn]
  have hsum : (∑ i : Fin n, (S i).card * ((S i).card - 1)) + m = m * (m / n - 1) + m := by
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc
      n * (q * (q - 1)) + m = n * (q * (q - 1)) + n * q := by rw [hm]
      _ = n * (q * (q - 1 + 1)) := by ring
      _ = n * (q * q) := by rw [Nat.sub_add_cancel hq]
      _ = m * (m / n) := by rw [hdiv, hm, mul_assoc]
      _ = m * (m / n - 1 + 1) := by rw [Nat.sub_add_cancel (hdiv.symm ▸ hq)]
      _ = m * (m / n - 1) + m := by ring
  rw [Nat.add_right_cancel hsum]

private lemma sum_mul_sub_one_add_cross_eq {n : ℕ} (a : Fin n → ℕ) :
    (∑ i, a i * (a i - 1)) + (∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j) =
      (∑ i, a i) * ((∑ i, a i) - 1) := by
  let s : ℕ := ∑ i, a i
  have hself : ∀ i, a i * (a i - 1) + a i = a i * a i := fun i ↦ by
    cases h : a i with
    | zero => simp
    | succ k =>
      have : k + 1 - 1 = k := rfl
      rw [this]
      ring
  have hdiag : (∑ i, a i * (a i - 1)) + s = ∑ i, a i * a i := by
    dsimp [s]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hself i
  have hsq : (∑ i, a i * a i) + (∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j) = s * s := by
    dsimp [s]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.add_sum_erase Finset.univ (fun j ↦ a i * a j) (Finset.mem_univ i)
  have hss : s * (s - 1) + s = s * s := by
    cases hs : s with
    | zero => simp
    | succ k =>
      have : k + 1 - 1 = k := rfl
      rw [this]
      ring
  have htot :
      (∑ i, a i * (a i - 1)) + (∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j) + s =
        s * (s - 1) + s := by
    calc
      (∑ i, a i * (a i - 1)) + (∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j) + s =
          ((∑ i, a i * (a i - 1)) + s) + ∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j := by
        ring
      _ = (∑ i, a i * a i) + ∑ i, ∑ j ∈ Finset.univ.erase i, a i * a j := by rw [hdiag]
      _ = s * s := hsq
      _ = s * (s - 1) + s := hss.symm
  exact Nat.add_right_cancel htot

private lemma sum_card_le_of_pairwise_disjoint {n m : ℕ} (S : Fin n → Finset (Fin m))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂)) :
    (∑ i, (S i).card) ≤ m := by
  have hpair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint S :=
    fun i₁ _ i₂ _ hne ↦ hdisj hne
  calc
    (∑ i, (S i).card) = (Finset.univ.biUnion S).card := (Finset.card_biUnion hpair).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
    _ = m := Finset.card_fin m

/-- For any pairwise disjoint family of per-RB D2D sets `S`, the proposed signaling overhead never
exceeds the optimal / AllCSI signaling overhead. -/
theorem proposedSignalingOverhead_le_optimal {n m : ℕ} (S : Fin n → Finset (Fin m))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂)) :
    proposedSignalingOverhead n m S ≤ optimalSignalingOverhead n m := by
  rw [proposedSignalingOverhead_apply, optimalSignalingOverhead_apply]
  refine Nat.add_le_add_left ?_ _
  have hid := sum_mul_sub_one_add_cross_eq (fun i ↦ (S i).card)
  have hle1 : (∑ i, (S i).card * ((S i).card - 1)) ≤
      (∑ i, (S i).card) * ((∑ i, (S i).card) - 1) := by
    rw [← hid]
    exact Nat.le_add_right _ _
  have hsm : (∑ i, (S i).card) ≤ m := sum_card_le_of_pairwise_disjoint S hdisj
  have hle2 : (∑ i, (S i).card) * ((∑ i, (S i).card) - 1) ≤ m * (m - 1) :=
    Nat.mul_le_mul hsm (Nat.sub_le_sub_right hsm 1)
  exact hle1.trans hle2

/-- Specialization of `proposedSignalingOverhead_le_optimal` to the per-RB sets `rbD2dSet ρ` of any
valid reuse matrix `ρ`. -/
theorem proposedSignalingOverhead_rbD2dSet_le_optimal {n m : ℕ} {ρ : ReuseMatrix n m}
    (hρ : IsValidReuse ρ) :
    proposedSignalingOverhead n m (rbD2dSet ρ) ≤ optimalSignalingOverhead n m :=
  proposedSignalingOverhead_le_optimal (rbD2dSet ρ) (pairwise_disjoint_rbD2dSet hρ)

/-- Whenever a pairwise disjoint RB assignment `S` admits at least one D2D pair on each of two
distinct resource blocks, the proposed signaling overhead is strictly smaller than the optimal /
AllCSI signaling overhead. -/
theorem proposedSignalingOverhead_lt_optimal_of_two_rbs {n m : ℕ} (S : Fin n → Finset (Fin m))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂))
    (htwo : ∃ i j, i ≠ j ∧ (S i).Nonempty ∧ (S j).Nonempty) :
    proposedSignalingOverhead n m S < optimalSignalingOverhead n m := by
  rw [proposedSignalingOverhead_apply, optimalSignalingOverhead_apply]
  refine Nat.add_lt_add_left ?_ _
  rcases htwo with ⟨i₀, j₀, hne, hi₀, hj₀⟩
  have hpos_prod : 0 < (S i₀).card * (S j₀).card :=
    Nat.mul_pos hi₀.card_pos hj₀.card_pos
  have hpos_cross : 0 < ∑ i, ∑ j ∈ Finset.univ.erase i, (S i).card * (S j).card := by
    have hinner : (S i₀).card * (S j₀).card ≤
        ∑ j ∈ Finset.univ.erase i₀, (S i₀).card * (S j).card :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le ((S i₀).card * (S j).card))
        (Finset.mem_erase.mpr ⟨hne.symm, mem_univ j₀⟩)
    have houter : (∑ j ∈ Finset.univ.erase i₀, (S i₀).card * (S j).card) ≤
        ∑ i, ∑ j ∈ Finset.univ.erase i, (S i).card * (S j).card :=
      Finset.single_le_sum
        (fun i _ ↦ Nat.zero_le (∑ j ∈ Finset.univ.erase i, (S i).card * (S j).card))
        (Finset.mem_univ i₀)
    exact lt_of_lt_of_le hpos_prod (hinner.trans houter)
  have hid := sum_mul_sub_one_add_cross_eq (fun i ↦ (S i).card)
  have hlt1 : (∑ i, (S i).card * ((S i).card - 1)) <
      (∑ i, (S i).card) * ((∑ i, (S i).card) - 1) := by
    rw [← hid]
    exact Nat.lt_add_of_pos_right hpos_cross
  have hsm : (∑ i, (S i).card) ≤ m := sum_card_le_of_pairwise_disjoint S hdisj
  have hle2 : (∑ i, (S i).card) * ((∑ i, (S i).card) - 1) ≤ m * (m - 1) :=
    Nat.mul_le_mul hsm (Nat.sub_le_sub_right hsm 1)
  exact lt_of_lt_of_le hlt1 hle2

/-- Exact signaling overhead reduction when `S` partitions all `m` D2D pairs across the `n`
resource blocks: the difference `optimalSignalingOverhead - proposedSignalingOverhead` equals the
number of ordered cross-RB D2D pairs. -/
theorem signalingReduction_eq_cross_pairs {n m : ℕ} (S : Fin n → Finset (Fin m))
    (hdisj : Pairwise fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂))
    (hcover : Finset.univ.biUnion S = Finset.univ) :
    optimalSignalingOverhead n m - proposedSignalingOverhead n m S =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (S i).card * (S j).card := by
  have hpair : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint S :=
    fun i₁ _ i₂ _ hne ↦ hdisj hne
  have hsum : (∑ i, (S i).card) = m := by
    calc
      (∑ i, (S i).card) = (Finset.univ.biUnion S).card := (Finset.card_biUnion hpair).symm
      _ = (Finset.univ : Finset (Fin m)).card := by rw [hcover]
      _ = m := Finset.card_fin m
  have hid := sum_mul_sub_one_add_cross_eq (fun i ↦ (S i).card)
  rw [hsum] at hid
  have hadd :
      (∑ i, ∑ j ∈ Finset.univ.erase i, (S i).card * (S j).card) +
          proposedSignalingOverhead n m S =
        optimalSignalingOverhead n m := by
    rw [add_comm, proposedSignalingOverhead_apply, optimalSignalingOverhead_apply, add_assoc, hid]
  exact Nat.sub_eq_of_eq_add hadd.symm

/-! ### 3. Concrete Benchmark Witness (`n = 5, m = 25`, Table I Parameters) -/

private def tableIAssign : Fin 25 → Option (Fin 5) :=
  fun j ↦ some ⟨j.1 / 5, by omega⟩

private def tableIUniformReuse : ReuseMatrix 5 25 :=
  ((validReuseEquiv 5 25).symm tableIAssign).1

private lemma tableIUniformReuse_isValid : IsValidReuse tableIUniformReuse :=
  ((validReuseEquiv 5 25).symm tableIAssign).2

private lemma rbD2dSet_tableIUniformReuse_card (i : Fin 5) :
    (rbD2dSet tableIUniformReuse i).card = 5 := by
  let f : Fin 5 → Fin 25 := fun r ↦ ⟨5 * i.1 + r.1, by omega⟩
  have hfinj : Function.Injective f := fun r₁ r₂ h ↦ Fin.ext (by
    have hval := congrArg Fin.val h
    dsimp [f] at hval
    omega)
  have heq : rbD2dSet tableIUniformReuse i = Finset.univ.map ⟨f, hfinj⟩ := by
    ext j
    simp only [mem_rbD2dSet_iff, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and, tableIUniformReuse, validReuseEquiv_symm_apply, tableIAssign, Option.some.injEq]
    constructor
    · intro hj
      by_cases hdiv : j.1 / 5 = i.1
      · refine ⟨⟨j.1 % 5, Nat.mod_lt _ (by decide)⟩, Fin.ext ?_⟩
        dsimp [f]
        omega
      · simp [Fin.ext_iff, hdiv] at hj
    · rintro ⟨r, rfl⟩
      have hdiv : (5 * i.1 + r.1) / 5 = i.1 := by
        have hr : r.1 < 5 := r.2
        omega
      simp [f, hdiv]
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma rbD2dSet_tableIUniformReuse_cover :
    Finset.univ.biUnion (rbD2dSet tableIUniformReuse) = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_rbD2dSet_iff, iff_true]
  refine ⟨⟨j.1 / 5, by omega⟩, ?_⟩
  simp [tableIUniformReuse, validReuseEquiv_symm_apply, tableIAssign]

/-- Concrete benchmark verification for `n = 5` CUEs and `m = 25` D2D pairs under uniform
`5`-per-RB admission: exhibits an explicit valid reuse matrix achieving matching state and
signaling counts `26`, `2 ^ 25`, `5 * 2 ^ 25`, `6 ^ 25`, `780`, `280`, and a `500`-link
signaling reduction. -/
theorem tableI_benchmark_n5_m25 :
    ∃ (ρ : ReuseMatrix 5 25),
      IsValidReuse ρ ∧
      (∀ i, (rbD2dSet ρ i).card = 5) ∧
      Finset.univ.biUnion (rbD2dSet ρ) = Finset.univ ∧
      singlePairStatesPerCue 25 = 26 ∧
      multiPairStatesPerCue 25 = 2 ^ 25 ∧
      optimalMatchingStates 5 25 = 5 * 2 ^ 25 ∧
      Fintype.card {σ : ReuseMatrix 5 25 // IsValidReuse σ} = 6 ^ 25 ∧
      optimalSignalingOverhead 5 25 = 780 ∧
      proposedSignalingOverhead 5 25 (rbD2dSet ρ) = 280 ∧
      optimalSignalingOverhead 5 25 -
        proposedSignalingOverhead 5 25 (rbD2dSet ρ) = 500 := by
  refine ⟨tableIUniformReuse, tableIUniformReuse_isValid, rbD2dSet_tableIUniformReuse_card,
    rbD2dSet_tableIUniformReuse_cover, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact optimalMatchingStates_eq 5 25
  · rw [card_validReuse_eq]
  · rw [optimalSignalingOverhead_apply]
  · exact (proposedSignalingOverhead_uniform_eq (rbD2dSet tableIUniformReuse)
      rbD2dSet_tableIUniformReuse_card rfl (by decide) (by decide)).trans (by norm_num)
  · have hopt : optimalSignalingOverhead 5 25 = 780 := by
      rw [optimalSignalingOverhead_apply]
    have hprop : proposedSignalingOverhead 5 25 (rbD2dSet tableIUniformReuse) = 280 :=
      (proposedSignalingOverhead_uniform_eq (rbD2dSet tableIUniformReuse)
        rbD2dSet_tableIUniformReuse_card rfl (by decide) (by decide)).trans (by norm_num)
    rw [hopt, hprop]

end

end Papers.arxiv_2112_10494
