module

/-
Source paper attribution (adapted work):
Authors: Zexin Pan and Art B. Owen.
Title: "The nonzero gain coefficients of Sobol's sequences are always powers of two".
Source: arXiv:2106.10534v1 (https://arxiv.org/abs/2106.10534), June 2021; Journal of Complexity
(2023), https://doi.org/10.1016/j.jco.2022.101700.
Copyright © 2021 Zexin Pan and Art B. Owen. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source paper; no endorsement
by the original authors or licensors is implied.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalNet
public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.DigitalSequence
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.MeasureTheory.Measure.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Intervals, `(t, m, s)`-Nets, and General Scrambling Gain Bounds

This module formalizes the foundational definitions and general base-`b` bounds from Sections 2
and 3 of Zexin Pan and Art B. Owen, *"The nonzero gain coefficients of Sobol's sequences are
always powers of two"* (`arXiv:2106.10534v1`), building on canonical `QMC` carriers:

1. Base-`b` elementary intervals `elementaryInterval` on `[0, 1)^s`, their pairwise
   disjointness, floor cell-index characterization, partition of `QMC.halfOpenUnitCube`, and
   exact Lebesgue volume `b ^ (-∑ j, k j)`.
2. Subset-parameterized elementary intervals `subElementaryInterval`, their reduction to
   `elementaryInterval` via zero extension outside `u`, exact Lebesgue volume
   `b ^ (-∑ j : ↥u, k j)`, refined `(k + 1)`-level volume `b ^ (-(|u| + ∑ j : ↥u, k j))`, and a
   disproof of the inline volume expression `b ^ (-|u| - |k|)` stated for `E(u, k, c)`.
3. Base-`b` `(t, m, s)`-nets (`IsTMSNet`) and `(t, s)`-sequences (`IsTSSequence`),
   subset-interval equidistribution, monotonicity in `t`, the 1D `t = 0` grid net, coordinate
   projections, block decompositions of `(t, s)`-sequences, and the base-`2` van der Corput
   `(0, 1)`-sequence witness `isTSSequence_id_one_witness`.
4. Scrambling gain coefficients `gainCoeff` and maximal gain `maxGainCoeff`, universal
   nonnegativity `0 ≤ gainCoeff`, variance bound, vanishing on `(t, m, s)`-nets when
   `|u| + ∑ j, k j ≤ m - t`, coarse-cell coincidence upper bound, the general `(t, m, s)`-net
   gain bound `gainCoeff b x u k ≤ b ^ (t + |u| - 1)` (`maxGainCoeff b x ≤ b ^ (t + s - 1)`), and
   Remark 1's base-`3` bound comparison `remark_base3_bound_comparison`.

## Main declarations

- `elementaryInterval`, `volume_elementaryInterval`, `iUnion_elementaryInterval`:
  standard `s`-dimensional base-`b` elementary intervals, Lebesgue volume, and partition of
  `[0, 1)^s`.
- `subElementaryInterval`, `volume_subElementaryInterval`,
  `volume_subElementaryInterval_succ`,
  `volume_subElementaryInterval_ne_neg_card_add_sum`: subset-parameterized elementary
  intervals, exact volumes, and statement-discrepancy disproof.
- `IsTMSNet`, `IsTSSequence`, `isTMSNet_iff_le`, `IsTMSNet.proj`, `isTMSNet_zero_one`,
  `isTSSequence_id_one_witness`: `(t, m, s)`-nets and `(t, s)`-sequences in base `b`.
- `gainCoeff`, `maxGainCoeff`, `gainCoeff_nonneg`, `IsTMSNet.gainCoeff_eq_zero`,
  `gainCoeff_le_coarse_matches`, `IsTMSNet.gainCoeff_le_pow`,
  `IsTMSNet.maxGainCoeff_le_pow`, `remark_base3_bound_comparison`: scrambling gain coefficients
  and sharp base-`b` / base-`2` bounds on `(t, m, s)`-nets.

## Source correspondence

Corresponds to Zexin Pan and Art B. Owen (`arXiv:2106.10534v1`):
- Section 2.1 (Definitions 1–3): `elementaryInterval`, `IsTMSNet`, `IsTSSequence`, 1D `t = 0`
  net, coordinate projections, and `(t, s)`-sequence subblocks.
- Section 2.3 (equations (5)–(7)): `subElementaryInterval`, `gainCoeff`, `maxGainCoeff`,
  variance bound, zero-gain property, and coarse-cell match upper bound.
- Section 3 (Corollary 3 and Remark 1): `IsTMSNet.gainCoeff_le_pow`,
  `IsTMSNet.gainCoeff_two_le_two_pow`, `IsTMSNet.maxGainCoeff_le_pow`,
  `IsTMSNet.maxGainCoeff_two_le_two_pow`, and `remark_base3_bound_comparison`.

## Formalization notes

- Immediately following equation (5) in Section 2.3, the source text writes
  `vol(E(u, k, x)) = b ^ (-|u| - |k|)` (with `x` in place of `c` and an extra `-|u|` in the
  exponent). From the definition
  `E(u, k, c) = ∏_{j ∈ u} [c_j / b^{k_j}, (c_j + 1) / b^{k_j}) × ∏_{j ∉ u} [0, 1)`, the exact
  Lebesgue volume is `b ^ (-∑_{j ∈ u} k_j)` (`volume_subElementaryInterval`), whereas
  `b ^ (-(|u| + ∑_{j ∈ u} k_j))` is the volume of the refined sub-intervals `E(u, k + 1, c)`
  (`volume_subElementaryInterval_succ`). For all `b ≥ 2` and nonempty `u`, the two expressions
  are distinct (`volume_subElementaryInterval_ne_neg_card_add_sum`).
-/

public section

namespace Papers.arxiv_2106_10534

open scoped BigOperators
open MeasureTheory Set QMC

/-! ### 1. Elementary Intervals -/

/-- An `s`-dimensional base-`b` elementary interval
`∏ j, [c j / b ^ k j, (c j + 1) / b ^ k j)`. -/
@[expose] noncomputable def elementaryInterval (b : ℕ) {s : ℕ} (k c : Fin s → ℕ) :
    Set (Fin s → ℝ) :=
  QMC.elemInterval b s c k

/-- Definitional unfolding of `elementaryInterval`. -/
lemma elementaryInterval_def (b : ℕ) {s : ℕ} (k c : Fin s → ℕ) :
    elementaryInterval b k c =
      Set.pi Set.univ fun j ↦
        Set.Ico ((c j : ℝ) / (b : ℝ) ^ k j) (((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j) := by
  simp only [elementaryInterval, QMC.elemInterval_def, NumberTheory.Discrepancy.axisBox_def,
    Nat.cast_add, Nat.cast_one]

/-- Coordinatewise membership characterization of `elementaryInterval`. -/
@[grind =]
lemma mem_elementaryInterval {b s : ℕ} {k c : Fin s → ℕ} {x : Fin s → ℝ} :
    x ∈ elementaryInterval b k c ↔
      ∀ j : Fin s,
        (c j : ℝ) / (b : ℝ) ^ k j ≤ x j ∧ x j < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j := by
  simp [elementaryInterval_def]

/-- Every valid base-`b` elementary interval (`0 < b`, `c j < b ^ k j`) lies inside `[0, 1)^s`. -/
lemma elementaryInterval_subset_halfOpenUnitCube {b s : ℕ} (hb : 0 < b) {k c : Fin s → ℕ}
    (hc : ∀ j, c j < b ^ k j) :
    elementaryInterval b k c ⊆ halfOpenUnitCube s :=
  QMC.elemInterval_subset_halfOpenUnitCube hb hc

/-- Membership in `elementaryInterval b k c` for `x ∈ [0, 1)^s` and `0 < b` is equivalent to
`c j = Int.toNat ⌊b ^ k j * x j⌋` in every coordinate. -/
lemma mem_elementaryInterval_iff_floor_eq {b s : ℕ} (hb : 0 < b) {k c : Fin s → ℕ}
    {x : Fin s → ℝ} (hx : x ∈ halfOpenUnitCube s) :
    x ∈ elementaryInterval b k c ↔
      ∀ j : Fin s, c j = Int.toNat (Int.floor ((b : ℝ) ^ k j * x j)) := by
  rw [mem_elementaryInterval]
  refine forall_congr' fun j ↦ ?_
  rw [halfOpenUnitCube_def] at hx
  have hxj0 : 0 ≤ x j := (hx j (Set.mem_univ j)).1
  have hbp : (0 : ℝ) < (b : ℝ) ^ k j := by positivity
  have hnn : 0 ≤ (b : ℝ) ^ k j * x j := by positivity
  rw [div_le_iff₀ hbp, lt_div_iff₀ hbp, mul_comm (x j)]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hfl : Int.floor ((b : ℝ) ^ k j * x j) = (c j : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    rw [hfl, Int.toNat_natCast]
  · intro hcj
    have hfl_nn : 0 ≤ Int.floor ((b : ℝ) ^ k j * x j) := Int.floor_nonneg.2 hnn
    have hfl : (c j : ℤ) = Int.floor ((b : ℝ) ^ k j * x j) := by
      rw [hcj, Int.toNat_of_nonneg hfl_nn]
    exact ⟨by exact_mod_cast hfl ▸ Int.floor_le ((b : ℝ) ^ k j * x j),
      by exact_mod_cast hfl ▸ Int.lt_floor_add_one ((b : ℝ) ^ k j * x j)⟩

/-- For `0 < b`, distinct cell-index tuples `c₁ ≠ c₂` give disjoint elementary intervals at fixed
`k`. -/
lemma pairwiseDisjoint_elementaryInterval {b s : ℕ} (hb : 0 < b) (k : Fin s → ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin s → ℕ)) (elementaryInterval b k) := by
  intro c₁ _ c₂ _ hne
  change Disjoint (elementaryInterval b k c₁) (elementaryInterval b k c₂)
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  funext j
  obtain ⟨hlo₁, hhi₁⟩ := mem_elementaryInterval.1 hx₁ j
  obtain ⟨hlo₂, hhi₂⟩ := mem_elementaryInterval.1 hx₂ j
  have hbp : (0 : ℝ) < (b : ℝ) ^ k j := by positivity
  have h1 : (c₁ j : ℝ) < ((c₂ j + 1 : ℕ) : ℝ) := by
    have := lt_of_le_of_lt hlo₁ hhi₂
    rwa [div_lt_div_iff_of_pos_right hbp] at this
  have h2 : (c₂ j : ℝ) < ((c₁ j + 1 : ℕ) : ℝ) := by
    have := lt_of_le_of_lt hlo₂ hhi₁
    rwa [div_lt_div_iff_of_pos_right hbp] at this
  have hn1 : c₁ j < c₂ j + 1 := by exact_mod_cast h1
  have hn2 : c₂ j < c₁ j + 1 := by exact_mod_cast h2
  omega

private lemma floor_nonneg_and_toNat_lt {b s : ℕ} (hb : 0 < b) {x : Fin s → ℝ}
    (hx : x ∈ halfOpenUnitCube s) (j : Fin s) (a : ℕ) :
    0 ≤ Int.floor ((b : ℝ) ^ a * x j) ∧
      Int.toNat (Int.floor ((b : ℝ) ^ a * x j)) < b ^ a := by
  rw [halfOpenUnitCube_def] at hx
  obtain ⟨hx0, hx1⟩ := hx j (Set.mem_univ j)
  have hbp : (0 : ℝ) < (b : ℝ) ^ a := by positivity
  have hlt : (b : ℝ) ^ a * x j < ((b ^ a : ℕ) : ℝ) := by push_cast; nlinarith
  have hfl_nn : 0 ≤ Int.floor ((b : ℝ) ^ a * x j) := Int.floor_nonneg.2 (by positivity)
  have hfl_lt : Int.floor ((b : ℝ) ^ a * x j) < ((b ^ a : ℕ) : ℤ) :=
    Int.floor_lt.2 (by exact_mod_cast hlt)
  exact ⟨hfl_nn, (Int.toNat_lt hfl_nn).2 hfl_lt⟩

/-- For `0 < b`, the union of valid base-`b` elementary intervals (`c j < b ^ k j`) at level `k`
equals `[0, 1)^s`. -/
theorem iUnion_elementaryInterval {b s : ℕ} (hb : 0 < b) (k : Fin s → ℕ) :
    (⋃ (c : Fin s → ℕ) (_ : ∀ j, c j < b ^ k j), elementaryInterval b k c) =
      halfOpenUnitCube s := by
  apply Set.Subset.antisymm
  · exact Set.iUnion₂_subset fun c hc ↦ elementaryInterval_subset_halfOpenUnitCube hb hc
  · intro x hx
    refine Set.mem_iUnion₂.2 ⟨fun j ↦ Int.toNat (Int.floor ((b : ℝ) ^ k j * x j)),
      fun j ↦ (floor_nonneg_and_toNat_lt hb hx j (k j)).2,
      (mem_elementaryInterval_iff_floor_eq hb hx).2 fun _ ↦ rfl⟩

/-- For `0 < b`, exact Lebesgue volume of `elementaryInterval b k c` in `1 / b ^ (∑ j, k j)`
form. -/
theorem volume_elementaryInterval_div {b s : ℕ} (hb : 0 < b) (k c : Fin s → ℕ) :
    volume (elementaryInterval b k c) =
      ENNReal.ofReal (1 / (b : ℝ) ^ (∑ j : Fin s, k j)) := by
  rw [elementaryInterval_def, volume_pi_pi]
  have hcoord : ∀ j : Fin s,
      volume (Set.Ico ((c j : ℝ) / (b : ℝ) ^ k j) (((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j)) =
        ENNReal.ofReal (1 / (b : ℝ) ^ k j) := fun j ↦ by
    rw [Real.volume_Ico]
    congr 1
    push_cast
    ring
  simp_rw [hcoord]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
  congr 1
  simp_rw [one_div, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]

/-- For `0 < b`, exact Lebesgue volume `b ^ (-∑ j, k j)` of `elementaryInterval b k c`. -/
theorem volume_elementaryInterval {b s : ℕ} (hb : 0 < b) (k c : Fin s → ℕ) :
    volume (elementaryInterval b k c) =
      ENNReal.ofReal ((b : ℝ) ^ (-(∑ j : Fin s, (k j : ℤ)))) := by
  rw [volume_elementaryInterval_div hb]
  congr 1
  rw [zpow_neg, ← Nat.cast_sum, zpow_natCast, one_div]

/-! ### 2. Subset-Parameterized Elementary Intervals and Volume Discrepancy -/

/-- Subset-parameterized base-`b` elementary interval
`E(u, k, c) = ∏_{j ∈ u} [c j / b ^ k j, (c j + 1) / b ^ k j) × ∏_{j ∉ u} [0, 1)`. -/
@[expose] noncomputable def subElementaryInterval (b : ℕ) {s : ℕ} (u : Finset (Fin s))
    (k c : ↥u → ℕ) : Set (Fin s → ℝ) :=
  {x : Fin s → ℝ | (∀ j : Fin s, j ∉ u → x j ∈ Set.Ico (0 : ℝ) 1) ∧
    ∀ j : ↥u, x j.1 ∈ Set.Ico ((c j : ℝ) / (b : ℝ) ^ k j) (((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j)}

/-- Definitional unfolding of `subElementaryInterval`. -/
lemma subElementaryInterval_def (b : ℕ) {s : ℕ} (u : Finset (Fin s)) (k c : ↥u → ℕ) :
    subElementaryInterval b u k c =
      {x : Fin s → ℝ | (∀ j : Fin s, j ∉ u → x j ∈ Set.Ico (0 : ℝ) 1) ∧
        ∀ j : ↥u,
          x j.1 ∈ Set.Ico ((c j : ℝ) / (b : ℝ) ^ k j) (((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j)} :=
  rfl

/-- Coordinatewise membership characterization of `subElementaryInterval`. -/
@[simp, grind =]
lemma mem_subElementaryInterval {b s : ℕ} {u : Finset (Fin s)} {k c : ↥u → ℕ} {x : Fin s → ℝ} :
    x ∈ subElementaryInterval b u k c ↔
      (∀ j : Fin s, j ∉ u → 0 ≤ x j ∧ x j < 1) ∧
        ∀ j : ↥u,
          (c j : ℝ) / (b : ℝ) ^ k j ≤ x j.1 ∧ x j.1 < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j :=
  Iff.rfl

/-- Extending `k, c : ↥u → ℕ` by `0` outside `u` identifies `subElementaryInterval b u k c` with
`elementaryInterval`. -/
theorem subElementaryInterval_eq_elementaryInterval (b : ℕ) {s : ℕ}
    (u : Finset (Fin s)) (k c : ↥u → ℕ) :
    subElementaryInterval b u k c =
      elementaryInterval b
        (fun j ↦ if hj : j ∈ u then k ⟨j, hj⟩ else 0)
        (fun j ↦ if hj : j ∈ u then c ⟨j, hj⟩ else 0) := by
  ext x
  simp only [mem_subElementaryInterval, mem_elementaryInterval]
  constructor
  · rintro ⟨hout, hin⟩ j
    by_cases hj : j ∈ u
    · simpa [hj] using hin ⟨j, hj⟩
    · simpa [hj] using hout j hj
  · intro hx
    refine ⟨fun j hj ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
    · simpa [hj] using hx j
    · simpa [hj] using hx j

/-- For valid cell indices `c j < b ^ k j` (`0 < b`), `subElementaryInterval b u k c` equals the
subset of `halfOpenUnitCube s` constrained on coordinates in `u`. -/
lemma subElementaryInterval_eq_sep_halfOpenUnitCube {b s : ℕ} (hb : 0 < b)
    (u : Finset (Fin s)) {k c : ↥u → ℕ} (hc : ∀ j : ↥u, c j < b ^ k j) :
    subElementaryInterval b u k c =
      {x ∈ halfOpenUnitCube s |
        ∀ j : ↥u,
          x j.1 ∈ Set.Ico ((c j : ℝ) / (b : ℝ) ^ k j) (((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j)} := by
  rw [subElementaryInterval_eq_elementaryInterval]
  have hc' : ∀ j : Fin s,
      (if hj : j ∈ u then c ⟨j, hj⟩ else 0) < b ^ (if hj : j ∈ u then k ⟨j, hj⟩ else 0) := by
    intro j
    by_cases hj : j ∈ u
    · simp [hj, hc ⟨j, hj⟩]
    · simp [hj]
  ext x
  constructor
  · intro hx
    refine ⟨elementaryInterval_subset_halfOpenUnitCube hb hc' hx, fun ⟨j, hj⟩ ↦ ?_⟩
    have h := mem_elementaryInterval.1 hx j
    simpa [hj] using h
  · rintro ⟨hx, hin⟩
    rw [mem_elementaryInterval]
    intro j
    by_cases hj : j ∈ u
    · simpa [hj] using hin ⟨j, hj⟩
    · rw [halfOpenUnitCube_def] at hx
      simpa [hj] using hx j (Set.mem_univ j)

/-- For `x ∈ halfOpenUnitCube s`, membership in `subElementaryInterval b u k c` depends only on the
coordinates in `u`. -/
lemma mem_subElementaryInterval_of_mem_halfOpenUnitCube {b s : ℕ} {u : Finset (Fin s)}
    {k c : ↥u → ℕ} {x : Fin s → ℝ} (hx : x ∈ halfOpenUnitCube s) :
    x ∈ subElementaryInterval b u k c ↔
      ∀ j : ↥u,
        (c j : ℝ) / (b : ℝ) ^ k j ≤ x j.1 ∧ x j.1 < ((c j + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j := by
  rw [mem_subElementaryInterval, and_iff_right_iff_imp]
  intro _ j _
  rw [halfOpenUnitCube_def] at hx
  exact hx j (Set.mem_univ j)

private lemma sum_extend_zero {M : Type*} [AddCommMonoid M] {s : ℕ} (u : Finset (Fin s))
    (f : ↥u → M) :
    (∑ j : Fin s, if hj : j ∈ u then f ⟨j, hj⟩ else 0) = ∑ j : ↥u, f j := by
  have hsub : (∑ j : Fin s, if hj : j ∈ u then f ⟨j, hj⟩ else 0) =
      ∑ j ∈ u, if hj : j ∈ u then f ⟨j, hj⟩ else 0 :=
    (Finset.sum_subset (Finset.subset_univ u) fun j _ hj ↦ by simp [hj]).symm
  rw [hsub]
  symm
  refine Finset.sum_bij (fun (j : ↥u) _ ↦ j.1) (fun j _ ↦ j.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun j hj ↦ ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
    (fun ⟨j, hj⟩ _ ↦ by simp [hj])

/-- For `0 < b`, exact Lebesgue volume `b ^ (-∑ j : ↥u, k j)` of
`subElementaryInterval b u k c`. -/
theorem volume_subElementaryInterval {b s : ℕ} (hb : 0 < b) (u : Finset (Fin s))
    (k c : ↥u → ℕ) :
    volume (subElementaryInterval b u k c) =
      ENNReal.ofReal ((b : ℝ) ^ (-(∑ j : ↥u, (k j : ℤ)))) := by
  rw [subElementaryInterval_eq_elementaryInterval, volume_elementaryInterval hb]
  congr 3
  rw [← sum_extend_zero u (fun j ↦ (k j : ℤ))]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

/-- For `0 < b`, exact Lebesgue volume `b ^ (-(|u| + ∑ j : ↥u, k j))` of the refined sub-interval
`subElementaryInterval b u (fun j ↦ k j + 1) c`. -/
theorem volume_subElementaryInterval_succ {b s : ℕ} (hb : 0 < b) (u : Finset (Fin s))
    (k c : ↥u → ℕ) :
    volume (subElementaryInterval b u (fun j ↦ k j + 1) c) =
      ENNReal.ofReal ((b : ℝ) ^ (-((u.card : ℤ) + ∑ j : ↥u, (k j : ℤ)))) := by
  rw [volume_subElementaryInterval hb]
  congr 3
  push_cast
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_one,
    add_comm]

/-- Whenever `2 ≤ b` and `u` is nonempty, `volume (subElementaryInterval b u k c)` is distinct from
`ENNReal.ofReal (b ^ (-(|u| + ∑ j : ↥u, k j)))`. -/
theorem volume_subElementaryInterval_ne_neg_card_add_sum {b s : ℕ} (hb : 2 ≤ b)
    {u : Finset (Fin s)} (hu : u.Nonempty) (k c : ↥u → ℕ) :
    volume (subElementaryInterval b u k c) ≠
      ENNReal.ofReal ((b : ℝ) ^ (-((u.card : ℤ) + ∑ j : ↥u, (k j : ℤ)))) := by
  rw [volume_subElementaryInterval (by omega)]
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hucard : (0 : ℤ) < (u.card : ℤ) := by exact_mod_cast hu.card_pos
  have hexp : -((u.card : ℤ) + ∑ j : ↥u, (k j : ℤ)) < -(∑ j : ↥u, (k j : ℤ)) := by omega
  have hlt : (b : ℝ) ^ (-((u.card : ℤ) + ∑ j : ↥u, (k j : ℤ))) <
      (b : ℝ) ^ (-(∑ j : ↥u, (k j : ℤ))) := zpow_lt_zpow_right₀ hb1 hexp
  have hpos : 0 < (b : ℝ) ^ (-(∑ j : ↥u, (k j : ℤ))) := zpow_pos (by linarith) _
  exact ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt).ne'

/-- Concrete `b = 2, s = 4` instance showing `volume (subElementaryInterval 2 {0, 1} 1 0) = 1/4 ≠
1/16 = 2 ^ (-(|{0, 1}| + ∑ j, k j))`. -/
theorem volume_subElementaryInterval_base2_dim4_ne :
    let u : Finset (Fin 4) := {0, 1}
    let k : ↥u → ℕ := fun _ ↦ 1
    let c : ↥u → ℕ := fun _ ↦ 0
    volume (subElementaryInterval 2 u k c) = ENNReal.ofReal (1 / 4 : ℝ) ∧
      volume (subElementaryInterval 2 u k c) ≠
        ENNReal.ofReal ((2 : ℝ) ^ (-((u.card : ℤ) + ∑ j : ↥u, (k j : ℤ)))) := by
  intro u k c
  refine ⟨?_, volume_subElementaryInterval_ne_neg_card_add_sum (by norm_num) ⟨0, by simp [u]⟩ k c⟩
  rw [volume_subElementaryInterval (by norm_num)]
  have hsum : ∑ j : ↥u, (k j : ℤ) = 2 := by decide
  rw [hsum]
  norm_num

/-! ### 3. `(t, m, s)`-Nets and `(t, s)`-Sequences -/

/-- A `(t, m, s)`-net in base `b`: canonical `QMC.IsTMSNet` point configuration in `[0, 1)^s`
(`1 ≤ s`, `t ≤ m`) equidistributed on all valid elementary intervals of order `∑ j, k j = m - t`
(and hence `∑ j, k j ≤ m - t`). -/
abbrev IsTMSNet (b t m s : ℕ) (x : Fin (b ^ m) → Fin s → ℝ) : Prop :=
  QMC.IsTMSNet b t m s x

private lemma mem_Ico_div_pow_iff {b : ℕ} (hb : 0 < b) (a k r : ℕ) (z : ℝ) :
    z ∈ Set.Ico ((a : ℝ) / (b : ℝ) ^ k) (((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k) ↔
      ∃ q ∈ Finset.range (b ^ r),
        z ∈ Set.Ico (((a * b ^ r + q : ℕ) : ℝ) / (b : ℝ) ^ (k + r))
          (((a * b ^ r + q + 1 : ℕ) : ℝ) / (b : ℝ) ^ (k + r)) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hbk : (0 : ℝ) < (b : ℝ) ^ k := by positivity
  have hbr : (0 : ℝ) < (b : ℝ) ^ r := by positivity
  have hbkr : (0 : ℝ) < (b : ℝ) ^ (k + r) := by positivity
  simp only [Set.mem_Ico, Finset.mem_range]
  constructor
  · rintro ⟨hz1, hz2⟩
    have hlo : ((a * b ^ r : ℕ) : ℝ) ≤ z * (b : ℝ) ^ (k + r) := by
      push_cast; rw [pow_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hbk).1 hz1) hbr.le
    have hhi : z * (b : ℝ) ^ (k + r) < (((a + 1) * b ^ r : ℕ) : ℝ) := by
      push_cast at hz2 ⊢; rw [pow_add, ← mul_assoc]
      exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hbk).1 hz2) hbr
    let n : ℕ := Nat.floor (z * (b : ℝ) ^ (k + r))
    have hn_ge : a * b ^ r ≤ n := Nat.le_floor (by simpa using hlo)
    have hn_lt : n < (a + 1) * b ^ r :=
      Nat.cast_lt.1 ((Nat.floor_le (le_trans (Nat.cast_nonneg _) hlo)).trans_lt hhi)
    have hmul_add : (a + 1) * b ^ r = a * b ^ r + b ^ r := by ring
    refine ⟨n - a * b ^ r, by omega, ?_, ?_⟩
    · rw [show a * b ^ r + (n - a * b ^ r) = n by omega, div_le_iff₀ hbkr]
      exact Nat.floor_le (le_trans (Nat.cast_nonneg _) hlo)
    · rw [show a * b ^ r + (n - a * b ^ r) = n by omega, lt_div_iff₀ hbkr]
      push_cast; exact Nat.lt_floor_add_one _
  · rintro ⟨q, hq, hz1, hz2⟩
    have h1 : (a : ℝ) / (b : ℝ) ^ k ≤ ((a * b ^ r + q : ℕ) : ℝ) / (b : ℝ) ^ (k + r) := by
      rw [div_le_div_iff₀ hbk hbkr, pow_add]
      push_cast; nlinarith [show (0 : ℝ) ≤ q by positivity]
    have h2 : ((a * b ^ r + q + 1 : ℕ) : ℝ) / (b : ℝ) ^ (k + r) ≤
        ((a + 1 : ℕ) : ℝ) / (b : ℝ) ^ k := by
      rw [div_le_div_iff₀ hbkr hbk, pow_add]
      have hnat : a * b ^ r + q + 1 ≤ (a + 1) * b ^ r := by nlinarith
      have hreal : ((a * b ^ r + q + 1 : ℕ) : ℝ) ≤ (((a + 1) * b ^ r : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal ⊢; nlinarith
    exact ⟨h1.trans hz1, hz2.trans_le h2⟩

/-- For `0 < b`, `IsTMSNet b t m s x` is equivalent to equidistribution across all elementary
intervals of order `∑ j, k j ≤ m - t` (with point count `b ^ (m - ∑ j, k j)`). -/
theorem isTMSNet_iff_le {b t m s : ℕ} (hb : 0 < b) (x : Fin (b ^ m) → Fin s → ℝ) :
    IsTMSNet b t m s x ↔
      1 ≤ s ∧ t ≤ m ∧ (∀ i, x i ∈ halfOpenUnitCube s) ∧
        ∀ k c : Fin s → ℕ, (∀ j, c j < b ^ k j) → ∑ j, k j ≤ m - t →
          NumberTheory.Discrepancy.pointCount x (elementaryInterval b k c) =
            b ^ (m - ∑ j, k j) := by
  classical
  rw [IsTMSNet, QMC.isTMSNet_iff]
  refine ⟨fun ⟨hs, htm, hcube, hexact⟩ ↦ ⟨hs, htm, hcube, fun k c hc hk ↦ ?_⟩,
    fun ⟨hs, htm, hcube, hle⟩ ↦ ⟨hs, htm, hcube, fun c k hc hk ↦ ?_⟩⟩
  · let j₀ : Fin s := ⟨0, hs⟩
    let r : ℕ := (m - t) - ∑ j, k j
    let k' : Fin s → ℕ := Function.update k j₀ (k j₀ + r)
    let c' : ℕ → Fin s → ℕ := fun q ↦ Function.update c j₀ (c j₀ * b ^ r + q)
    have hk'_sum : ∑ j : Fin s, k' j = m - t := by
      have h1 := Finset.add_sum_erase Finset.univ k' (Finset.mem_univ j₀)
      have h2 := Finset.add_sum_erase Finset.univ k (Finset.mem_univ j₀)
      have hrest : ∑ j ∈ Finset.univ.erase j₀, k' j = ∑ j ∈ Finset.univ.erase j₀, k j :=
        Finset.sum_congr rfl fun j hj ↦ Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      dsimp only [k'] at h1
      rw [← h1, hrest, Function.update_self]; omega
    have hc' : ∀ q < b ^ r, ∀ j, c' q j < b ^ k' j := fun q hq j ↦ by
      rcases eq_or_ne j j₀ with rfl | hj
      · simp only [c', k', Function.update_self, pow_add]
        have h1 : c j₀ * b ^ r + q < (c j₀ + 1) * b ^ r := by nlinarith
        exact h1.trans_le (Nat.mul_le_mul_right _ (hc j₀))
      · simp only [c', k', Function.update_of_ne hj]; exact hc j
    have hmem : ∀ y : Fin s → ℝ,
        y ∈ elementaryInterval b k c ↔
          ∃ q ∈ Finset.range (b ^ r), y ∈ elementaryInterval b k' (c' q) := fun y ↦ by
      simp only [elementaryInterval, QMC.mem_elemInterval]
      constructor
      · intro hy
        have hy0_in : y j₀ ∈ Set.Ico ((c j₀ : ℝ) / (b : ℝ) ^ k j₀)
            (((c j₀ + 1 : ℕ) : ℝ) / (b : ℝ) ^ k j₀) := by
          push_cast; exact hy j₀
        obtain ⟨q, hq, hy0⟩ := (mem_Ico_div_pow_iff hb (c j₀) (k j₀) r (y j₀)).1 hy0_in
        refine ⟨q, hq, fun j ↦ ?_⟩
        rcases eq_or_ne j j₀ with rfl | hj
        · simpa [c', k'] using hy0
        · simpa [c', k', Function.update_of_ne hj] using hy j
      · rintro ⟨q, hq, hy⟩ j
        rcases eq_or_ne j j₀ with rfl | hj
        · have hy0 := (mem_Ico_div_pow_iff hb (c j₀) (k j₀) r (y j₀)).2 ⟨q, hq, by
            simpa [c', k'] using hy j₀⟩
          push_cast at hy0
          exact hy0
        · simpa [c', k', Function.update_of_ne hj] using hy j
    have hdisj : Set.Pairwise (Finset.range (b ^ r) : Set ℕ) fun q₁ q₂ ↦
        Disjoint (Finset.univ.filter fun i ↦ x i ∈ elementaryInterval b k' (c' q₁))
          (Finset.univ.filter fun i ↦ x i ∈ elementaryInterval b k' (c' q₂)) := by
      intro q₁ _ q₂ _ hne
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have hne_c : c' q₁ ≠ c' q₂ := fun heq ↦ by
        have := congr_fun heq j₀
        simp only [c', Function.update_self] at this
        exact hne (by omega)
      have hd := pairwiseDisjoint_elementaryInterval hb k' (Set.mem_univ _) (Set.mem_univ _) hne_c
      exact Set.disjoint_left.1 hd (Finset.mem_filter.1 hi₁).2 (Finset.mem_filter.1 hi₂).2
    have hfilter : (Finset.univ.filter fun i ↦ x i ∈ elementaryInterval b k c) =
        (Finset.range (b ^ r)).biUnion
          (fun q ↦ Finset.univ.filter fun i ↦ x i ∈ elementaryInterval b k' (c' q)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact hmem (x i)
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilter, Finset.card_biUnion hdisj]
    have hsum_eq : ∑ q ∈ Finset.range (b ^ r),
        (Finset.univ.filter fun i ↦ x i ∈ elementaryInterval b k' (c' q)).card =
        ∑ _ ∈ Finset.range (b ^ r), b ^ t := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [← NumberTheory.Discrepancy.pointCount_eq_card_filter]
      exact hexact (c' q) k' (hc' q (Finset.mem_range.1 hq)) hk'_sum
    rw [hsum_eq, Finset.sum_const, Finset.card_range, smul_eq_mul, ← pow_add,
      show r + t = m - ∑ j, k j by omega]
  · have h := hle k c hc (le_of_eq hk)
    rw [hk, Nat.sub_sub_self htm] at h
    exact h

/-- Every valid elementary interval `elementaryInterval b k c` with `∑ j, k j ≤ m - t` contains
`b ^ (m - ∑ j, k j)` points of a `(t, m, s)`-net (`0 < b`). -/
theorem IsTMSNet.pointCount_elementaryInterval {b t m s : ℕ} (hb : 0 < b)
    {x : Fin (b ^ m) → Fin s → ℝ} (hx : IsTMSNet b t m s x)
    {k c : Fin s → ℕ} (hc : ∀ j, c j < b ^ k j) (hk : ∑ j, k j ≤ m - t) :
    NumberTheory.Discrepancy.pointCount x (elementaryInterval b k c) = b ^ (m - ∑ j, k j) :=
  ((isTMSNet_iff_le hb x).1 hx).2.2.2 k c hc hk

/-- Every subset-parameterized elementary interval `subElementaryInterval b u k c` with
`c j < b ^ k j` and `∑ j : ↥u, k j ≤ m - t` contains `b ^ (m - ∑ j : ↥u, k j)` points of a
`(t, m, s)`-net (`0 < b`). -/
theorem IsTMSNet.pointCount_subElementaryInterval {b t m s : ℕ} (hb : 0 < b)
    {x : Fin (b ^ m) → Fin s → ℝ} (hx : IsTMSNet b t m s x)
    (u : Finset (Fin s)) {k c : ↥u → ℕ}
    (hc : ∀ j : ↥u, c j < b ^ k j) (hk : ∑ j : ↥u, k j ≤ m - t) :
    NumberTheory.Discrepancy.pointCount x (subElementaryInterval b u k c) =
      b ^ (m - ∑ j : ↥u, k j) := by
  have hc' : ∀ j : Fin s,
      (if hj : j ∈ u then c ⟨j, hj⟩ else 0) < b ^ (if hj : j ∈ u then k ⟨j, hj⟩ else 0) := by
    intro j
    by_cases hj : j ∈ u
    · simp [hj, hc ⟨j, hj⟩]
    · simp [hj]
  have hsum : (∑ j : Fin s, if hj : j ∈ u then k ⟨j, hj⟩ else 0) = ∑ j : ↥u, k j :=
    sum_extend_zero u k
  rw [subElementaryInterval_eq_elementaryInterval,
    hx.pointCount_elementaryInterval hb hc' (hsum ▸ hk), hsum]

/-- Monotonicity of `(t, m, s)`-nets in the quality parameter: if `1 < b` and `t ≤ t' ≤ m`,
every `(t, m, s)`-net is also a `(t', m, s)`-net. -/
theorem IsTMSNet.mono {b t t' m s : ℕ} (hb : 1 < b) (htt' : t ≤ t') (ht'm : t' ≤ m)
    {x : Fin (b ^ m) → Fin s → ℝ} (hx : IsTMSNet b t m s x) :
    IsTMSNet b t' m s x :=
  QMC.IsTMSNet.mono hx hb htt' ht'm

/-- In one dimension, the regular `b ^ m`-point grid `i / b ^ m` is a `(0, m, 1)`-net in base `b`
for every `2 ≤ b`. -/
theorem isTMSNet_zero_one {b m : ℕ} (hb : 2 ≤ b) :
    IsTMSNet b 0 m 1 (fun (i : Fin (b ^ m)) (_ : Fin 1) ↦ (i.1 : ℝ) / (b : ℝ) ^ m) := by
  classical
  have hb0 : 0 < b := by omega
  have hbm_pos : (0 : ℝ) < (b : ℝ) ^ m := by positivity
  rw [IsTMSNet, QMC.isTMSNet_iff]
  refine ⟨le_rfl, Nat.zero_le m, fun i ↦ ?_, fun c k hc hk ↦ ?_⟩
  · rw [halfOpenUnitCube_def]
    intro _ _
    refine ⟨by positivity, (div_lt_one hbm_pos).2 ?_⟩
    exact_mod_cast i.2
  · have hk0 : k 0 = m := by simpa using hk
    have hc0 : c 0 < b ^ m := hk0 ▸ hc 0
    have hmem : ∀ i : Fin (b ^ m),
        ((fun _ : Fin 1 ↦ (i.1 : ℝ) / (b : ℝ) ^ m) ∈ QMC.elemInterval b 1 c k) ↔
          i.1 = c 0 := fun i ↦ by
      rw [QMC.mem_elemInterval, Fin.forall_fin_one, hk0]
      simp only [Set.mem_Ico]
      rw [div_le_div_iff₀ hbm_pos hbm_pos, div_lt_div_iff₀ hbm_pos hbm_pos,
        mul_le_mul_iff_left₀ hbm_pos, mul_lt_mul_iff_left₀ hbm_pos]
      have h1 : c 0 ≤ i.1 ↔ (c 0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_le.symm
      have h2 : i.1 < c 0 + 1 ↔ (i.1 : ℝ) < (c 0 : ℝ) + 1 := by exact_mod_cast Iff.rfl
      rw [← h1, ← h2]
      omega
    have hfilter : (Finset.univ.filter fun i : Fin (b ^ m) ↦
        (fun _ : Fin 1 ↦ (i.1 : ℝ) / (b : ℝ) ^ m) ∈ QMC.elemInterval b 1 c k) =
        {⟨c 0, hc0⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem i, Finset.mem_singleton,
        Fin.ext_iff]
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilter, Finset.card_singleton,
      pow_zero]

/-- Coordinate projection of a `(t, m, s)`-net along an injective index map `e : Fin s' ↪ Fin s`
is a `(t, m, s')`-net in base `b` (`0 < b`, `1 ≤ s'`). -/
theorem IsTMSNet.proj {b t m s s' : ℕ} (hb : 0 < b) (hs' : 1 ≤ s') (e : Fin s' ↪ Fin s)
    {x : Fin (b ^ m) → Fin s → ℝ} (hx : IsTMSNet b t m s x) :
    IsTMSNet b t m s' (fun i j ↦ x i (e j)) := by
  classical
  rw [isTMSNet_iff_le hb]
  refine ⟨hs', hx.le, fun i ↦ ?_, fun k' c' hc' hk' ↦ ?_⟩
  · rw [halfOpenUnitCube_def]
    intro j _
    have hxi := hx.mem_halfOpenUnitCube i
    rw [halfOpenUnitCube_def] at hxi
    exact hxi (e j) (Set.mem_univ _)
  · set k : Fin s → ℕ := fun j ↦ if h : ∃ j', e j' = j then k' h.choose else 0
    set c : Fin s → ℕ := fun j ↦ if h : ∃ j', e j' = j then c' h.choose else 0
    have hke : ∀ j' : Fin s', k (e j') = k' j' := fun j' ↦ by
      have hex : ∃ a, e a = e j' := ⟨j', rfl⟩
      simp only [k, hex, ↓reduceDIte]
      rw [e.injective hex.choose_spec]
    have hce : ∀ j' : Fin s', c (e j') = c' j' := fun j' ↦ by
      have hex : ∃ a, e a = e j' := ⟨j', rfl⟩
      simp only [c, hex, ↓reduceDIte]
      rw [e.injective hex.choose_spec]
    have hc : ∀ j : Fin s, c j < b ^ k j := fun j ↦ by
      by_cases h : ∃ j', e j' = j
      · simp only [k, c, h, ↓reduceDIte]
        exact hc' h.choose
      · simp [k, c, h]
    have hsum : ∑ j : Fin s, k j = ∑ j' : Fin s', k' j' := by
      have hsub : ∑ j : Fin s, k j = ∑ j ∈ Finset.univ.map e, k j := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
        rw [Finset.mem_map] at hj
        have hno : ¬ ∃ j', e j' = j := fun ⟨j', hej⟩ ↦ hj ⟨j', Finset.mem_univ _, hej⟩
        simp [k, hno]
      rw [hsub, Finset.sum_map]
      exact Finset.sum_congr rfl fun j' _ ↦ hke j'
    have hfilt : (Finset.univ.filter fun i : Fin (b ^ m) ↦
          (fun j ↦ x i (e j)) ∈ elementaryInterval b k' c') =
        (Finset.univ.filter fun i : Fin (b ^ m) ↦ x i ∈ elementaryInterval b k c) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_elementaryInterval]
      constructor
      · intro hi j
        by_cases h : ∃ j', e j' = j
        · obtain ⟨j', rfl⟩ := h
          simpa [hke j', hce j'] using hi j'
        · have hxi := hx.mem_halfOpenUnitCube i
          rw [halfOpenUnitCube_def] at hxi
          simpa [k, c, h] using hxi j (Set.mem_univ _)
      · intro hi j'
        simpa [hke j', hce j'] using hi (e j')
    rw [NumberTheory.Discrepancy.pointCount_eq_card_filter, hfilt,
      ← NumberTheory.Discrepancy.pointCount_eq_card_filter,
      hx.pointCount_elementaryInterval hb hc (hsum ▸ hk'), hsum]

/-- A `(t, s)`-sequence in base `b`: canonical `QMC.IsTSSequence` infinite sequence whose aligned
`b ^ m`-blocks (`m ≥ t`) form `(t, m, s)`-nets in base `b`. -/
abbrev IsTSSequence (b t s : ℕ) (x : ℕ → Fin s → ℝ) : Prop :=
  QMC.IsTSSequence b t s x

/-- For any `m ≥ t`, the initial `b ^ m` points of a `(t, s)`-sequence form a `(t, m, s)`-net. -/
theorem IsTSSequence.prefix_isTMSNet {b t m s : ℕ} (hm : t ≤ m) {x : ℕ → Fin s → ℝ}
    (hx : IsTSSequence b t s x) :
    IsTMSNet b t m s (fun i : Fin (b ^ m) ↦ x i.1) :=
  QMC.IsTSSequence.isTMSNet hx hm

/-- Every `(m + 1)`-block of a `(t, s)`-sequence (`m ≥ t`) is a `(t, m + 1, s)`-net whose `b`
consecutive `b ^ m`-subblocks are each `(t, m, s)`-nets. -/
theorem IsTSSequence.subblock_isTMSNet {b t m s : ℕ} (hm : t ≤ m) {x : ℕ → Fin s → ℝ}
    (hx : IsTSSequence b t s x) (r : ℕ) :
    IsTMSNet b t (m + 1) s (fun i : Fin (b ^ (m + 1)) ↦ x (r * b ^ (m + 1) + i.1)) ∧
      ∀ q : Fin b,
        IsTMSNet b t m s (fun i : Fin (b ^ m) ↦ x (r * b ^ (m + 1) + (q.1 * b ^ m + i.1))) := by
  rw [IsTSSequence, QMC.isTSSequence_iff] at hx
  refine ⟨hx.2 (m + 1) (by omega) r, fun q ↦ ?_⟩
  have heq : (fun i : Fin (b ^ m) ↦ x (r * b ^ (m + 1) + (q.1 * b ^ m + i.1))) =
      (fun i : Fin (b ^ m) ↦ x ((r * b + q.1) * b ^ m + i.1)) := by
    funext i
    congr 1
    rw [pow_succ']
    ring
  rw [heq]
  exact hx.2 m hm (r * b + q.1)

/-- Explicit witness of a `(0, 1)`-sequence in base `2` via the 1D digital identity generator
matrix (van der Corput sequence). -/
theorem isTSSequence_id_one_witness :
    IsTSSequence 2 0 1 (QMC.digitalSeqPoint 2 1 (fun _ i r ↦ if i = r then 1 else 0)) :=
  ((QMC.isDigitalTSSequence_iff 2 0 1 _).1 (@QMC.isDigitalTSSequence_id_one 2 ⟨Nat.prime_two⟩)).2

/-! ### 4. Scrambling Gain Coefficients, Net Bounds, and Base-3 Comparison -/

/-- Scrambling gain coefficient `Γ_{u, k}` of an `n`-point configuration `x : Fin n → Fin s → ℝ`
in base `b`. -/
@[expose] noncomputable def gainCoeff (b : ℕ) {n s : ℕ} (x : Fin n → Fin s → ℝ)
    (u : Finset (Fin s)) (k : ↥u → ℕ) : ℝ :=
  (1 / ((n : ℝ) * ((b : ℝ) - 1) ^ u.card)) *
    ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u,
      ((b : ℝ) *
        (if Int.floor ((b : ℝ) ^ (k j + 1) * x i j.1) =
            Int.floor ((b : ℝ) ^ (k j + 1) * x i' j.1) then 1 else 0) -
        (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
            Int.floor ((b : ℝ) ^ k j * x i' j.1) then 1 else 0))

/-- Definitional unfolding of `gainCoeff`. -/
lemma gainCoeff_def (b : ℕ) {n s : ℕ} (x : Fin n → Fin s → ℝ)
    (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff b x u k =
      (1 / ((n : ℝ) * ((b : ℝ) - 1) ^ u.card)) *
        ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u,
          ((b : ℝ) *
            (if Int.floor ((b : ℝ) ^ (k j + 1) * x i j.1) =
                Int.floor ((b : ℝ) ^ (k j + 1) * x i' j.1) then 1 else 0) -
            (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
                Int.floor ((b : ℝ) ^ k j * x i' j.1) then 1 else 0)) :=
  rfl

/-- Gain coefficients on `0` points vanish identically. -/
@[simp, grind =]
lemma gainCoeff_zero_points (b : ℕ) {s : ℕ} (x : Fin 0 → Fin s → ℝ)
    (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff b x u k = 0 := by
  simp [gainCoeff]

/-- Maximal scrambling gain coefficient `Γ = sup_{u ≠ ∅} sup_k Γ_{u, k}` of an `n`-point
configuration `x : Fin n → Fin s → ℝ` in base `b`. -/
@[expose] noncomputable def maxGainCoeff (b : ℕ) {n s : ℕ} (x : Fin n → Fin s → ℝ) : ℝ :=
  ⨆ (u : {u : Finset (Fin s) // u.Nonempty}) (k : ↥u.1 → ℕ), gainCoeff b x u.1 k

/-- Definitional unfolding of `maxGainCoeff`. -/
lemma maxGainCoeff_def (b : ℕ) {n s : ℕ} (x : Fin n → Fin s → ℝ) :
    maxGainCoeff b x =
      ⨆ (u : {u : Finset (Fin s) // u.Nonempty}) (k : ↥u.1 → ℕ), gainCoeff b x u.1 k :=
  rfl

private noncomputable def gainFactor (b a : ℕ) (y y' : ℝ) : ℝ :=
  (b : ℝ) * (if Int.floor ((b : ℝ) ^ (a + 1) * y) = Int.floor ((b : ℝ) ^ (a + 1) * y') then 1
    else 0) -
    (if Int.floor ((b : ℝ) ^ a * y) = Int.floor ((b : ℝ) ^ a * y') then 1 else 0)

private lemma int_floor_pow_add_div {b : ℕ} (hb : 0 < b) (a d : ℕ) (y : ℝ) :
    Int.floor ((b : ℝ) ^ (a + d) * y) / ((b : ℤ) ^ d) = Int.floor ((b : ℝ) ^ a * y) := by
  set m : ℤ := Int.floor ((b : ℝ) ^ a * y)
  set N : ℤ := Int.floor ((b : ℝ) ^ (a + d) * y)
  have hbd_pos_real : (0 : ℝ) < (b : ℝ) ^ d := by positivity
  have hbd_pos_int : (0 : ℤ) < (b : ℤ) ^ d := by positivity
  have hlo_r : (((b : ℤ) ^ d * m : ℤ) : ℝ) ≤ (b : ℝ) ^ (a + d) * y := by
    push_cast; rw [add_comm a d, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (Int.floor_le _) hbd_pos_real.le
  have hhi_r : (b : ℝ) ^ (a + d) * y < (((b : ℤ) ^ d * (m + 1) : ℤ) : ℝ) := by
    push_cast; rw [add_comm a d, pow_add, mul_assoc]
    exact mul_lt_mul_of_pos_left (Int.lt_floor_add_one _) hbd_pos_real
  have hlo : (b : ℤ) ^ d * m ≤ N := Int.le_floor.2 hlo_r
  have hhi : N < (b : ℤ) ^ d * (m + 1) := Int.floor_lt.2 hhi_r
  have hdiv := Int.mul_ediv_add_emod N ((b : ℤ) ^ d)
  have hmod_nn := Int.emod_nonneg N hbd_pos_int.ne'
  have hmod_lt := Int.emod_lt_of_pos N hbd_pos_int
  have h1 : (b : ℤ) ^ d * m < (b : ℤ) ^ d * (N / (b : ℤ) ^ d + 1) := by
    rw [mul_add, mul_one]; linarith
  have h2 : (b : ℤ) ^ d * (N / (b : ℤ) ^ d) < (b : ℤ) ^ d * (m + 1) := by linarith
  have hm_lt := Int.lt_of_mul_lt_mul_left h1 hbd_pos_int.le
  have hq_lt := Int.lt_of_mul_lt_mul_left h2 hbd_pos_int.le
  omega

private lemma int_floor_pow_mono {b : ℕ} (hb : 0 < b) {a a' : ℕ} (ha : a ≤ a') {y y' : ℝ}
    (h : Int.floor ((b : ℝ) ^ a' * y) = Int.floor ((b : ℝ) ^ a' * y')) :
    Int.floor ((b : ℝ) ^ a * y) = Int.floor ((b : ℝ) ^ a * y') := by
  have ha' : a' = a + (a' - a) := (Nat.add_sub_of_le ha).symm
  rw [ha'] at h
  have hdiv := congr_arg (· / ((b : ℤ) ^ (a' - a))) h
  simpa only [int_floor_pow_add_div hb] using hdiv

private noncomputable def fineRem (b : ℕ) (hb : 0 < b) (a : ℕ) (y : ℝ) : Fin b :=
  ⟨(Int.floor ((b : ℝ) ^ (a + 1) * y) % (b : ℤ)).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).2 (Int.emod_lt_of_pos _ (by positivity))⟩

private lemma fineRem_coe {b : ℕ} (hb : 0 < b) (a : ℕ) (y : ℝ) :
    ((fineRem b hb a y).1 : ℤ) = Int.floor ((b : ℝ) ^ (a + 1) * y) % (b : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

private lemma floor_succ_decomp {b : ℕ} (hb : 0 < b) (a : ℕ) (y : ℝ) :
    Int.floor ((b : ℝ) ^ (a + 1) * y) =
      (b : ℤ) * Int.floor ((b : ℝ) ^ a * y) + ((fineRem b hb a y).1 : ℤ) := by
  have hdiv := int_floor_pow_add_div hb a 1 y
  simp only [pow_one] at hdiv
  have he := Int.mul_ediv_add_emod (Int.floor ((b : ℝ) ^ (a + 1) * y)) (b : ℤ)
  rw [hdiv, ← fineRem_coe hb a y] at he
  exact he.symm

private lemma gainFactor_of_coarse_ne {b : ℕ} (hb : 0 < b) {a : ℕ} {y y' : ℝ}
    (hne : Int.floor ((b : ℝ) ^ a * y) ≠ Int.floor ((b : ℝ) ^ a * y')) :
    gainFactor b a y y' = 0 := by
  have hno_fine := mt (int_floor_pow_mono hb (Nat.le_succ a)) hne
  simp [gainFactor, hno_fine, hne]

private lemma gainFactor_of_coarse_eq {b : ℕ} (hb : 0 < b) {a : ℕ} {y y' : ℝ}
    (heq : Int.floor ((b : ℝ) ^ a * y) = Int.floor ((b : ℝ) ^ a * y')) :
    gainFactor b a y y' =
      (b : ℝ) * (if fineRem b hb a y = fineRem b hb a y' then 1 else 0) - 1 := by
  have hiff : (Int.floor ((b : ℝ) ^ (a + 1) * y) = Int.floor ((b : ℝ) ^ (a + 1) * y')) ↔
      fineRem b hb a y = fineRem b hb a y' := by
    rw [floor_succ_decomp hb a y, floor_succ_decomp hb a y', heq, Fin.ext_iff]
    omega
  simp [gainFactor, heq, hiff]

private lemma mem_subElementaryInterval_iff_floor_cast {b s : ℕ} (hb : 0 < b)
    {u : Finset (Fin s)} {k c : ↥u → ℕ} {x : Fin s → ℝ} (hx : x ∈ halfOpenUnitCube s) :
    x ∈ subElementaryInterval b u k c ↔
      ∀ j : ↥u, Int.floor ((b : ℝ) ^ k j * x j.1) = (c j : ℤ) := by
  rw [mem_subElementaryInterval_of_mem_halfOpenUnitCube hx]
  refine forall_congr' fun j ↦ ?_
  have hbp : (0 : ℝ) < (b : ℝ) ^ k j := by positivity
  rw [div_le_iff₀ hbp, lt_div_iff₀ hbp, mul_comm (x j.1), Int.floor_eq_iff]
  push_cast
  rfl

/-- Every scrambling gain coefficient `gainCoeff b x u k` is nonnegative for all bases `2 ≤ b`
and arbitrary point configurations `x : Fin n → Fin s → ℝ`. -/
theorem gainCoeff_nonneg {b n s : ℕ} (hb : 2 ≤ b) (x : Fin n → Fin s → ℝ)
    (u : Finset (Fin s)) (k : ↥u → ℕ) :
    0 ≤ gainCoeff b x u k := by
  classical
  have hb0 : 0 < b := by omega
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb_ne : (b : ℝ) ≠ 0 := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [gainCoeff]
  rw [gainCoeff]
  change (0 : ℝ) ≤ (1 / ((n : ℝ) * ((b : ℝ) - 1) ^ u.card)) *
    ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1)
  refine mul_nonneg (div_nonneg zero_le_one
    (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (by linarith) _))) ?_
  let q : Fin n → ↥u → ℤ := fun i j ↦ Int.floor ((b : ℝ) ^ k j * x i j.1)
  let r : Fin n → ↥u → Fin b := fun i j ↦ fineRem b hb0 (k j) (x i j.1)
  let φ : Fin b → Fin b → ℝ := fun a t ↦ (if a = t then (1 : ℝ) else 0) - 1 / (b : ℝ)
  let ψ : Fin n → (↥u → Fin b) → ℝ := fun i t ↦ ∏ j : ↥u, φ (r i j) (t j)
  have hφ : ∀ a a' : Fin b,
      (b : ℝ) * (if a = a' then (1 : ℝ) else 0) - 1 =
        (b : ℝ) * ∑ t : Fin b, φ a t * φ a' t := by
    intro a a'
    have hexp : ∀ t : Fin b, φ a t * φ a' t =
        (if a = t then (1 : ℝ) else 0) * (if a' = t then 1 else 0) -
          (1 / (b : ℝ)) * (if a = t then (1 : ℝ) else 0) -
          (1 / (b : ℝ)) * (if a' = t then (1 : ℝ) else 0) + 1 / (b : ℝ) ^ 2 := fun _ ↦ by
      dsimp [φ]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ t : Fin b, (if a = t then (1 : ℝ) else 0) = 1 := by simp
    have hs2 : ∑ t : Fin b, (if a' = t then (1 : ℝ) else 0) = 1 := by simp
    have hs3 : ∑ t : Fin b,
        (if a = t then (1 : ℝ) else 0) * (if a' = t then (1 : ℝ) else 0) =
          if a = a' then 1 else 0 := by
      by_cases haa : a = a'
      · subst haa
        have hsq : ∀ t : Fin b,
            (if a = t then (1 : ℝ) else 0) * (if a = t then (1 : ℝ) else 0) =
              if a = t then 1 else 0 := fun _ ↦ by split_ifs <;> ring
        simp_rw [hsq]; simp [hs1]
      · simp only [haa, ↓reduceIte]
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        by_cases hat : a = t
        · subst hat; simp [Ne.symm haa]
        · simp [hat]
    rw [hs1, hs2, hs3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hterm : ∀ i i' : Fin n,
      (∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1)) =
        ∑ Q ∈ Finset.univ.image q, (b : ℝ) ^ u.card *
          ∑ t : ↥u → Fin b,
            (if q i = Q then ψ i t else 0) * (if q i' = Q then ψ i' t else 0) := by
    intro i i'
    have hrhs : (∑ Q ∈ Finset.univ.image q, (b : ℝ) ^ u.card *
          ∑ t : ↥u → Fin b,
            (if q i = Q then ψ i t else 0) * (if q i' = Q then ψ i' t else 0)) =
        if q i = q i' then (b : ℝ) ^ u.card * ∑ t : ↥u → Fin b, ψ i t * ψ i' t else 0 := by
      rw [Finset.sum_eq_single (q i)]
      · by_cases hqq : q i = q i'
        · simp [hqq]
        · have hne : q i' ≠ q i := Ne.symm hqq
          simp [hqq, hne]
      · intro Q _ hQne
        have hne : q i ≠ Q := Ne.symm hQne
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_image_of_mem q (Finset.mem_univ i)) hmem
    rw [hrhs]
    by_cases hqq : q i = q i'
    · simp only [hqq, ↓reduceIte]
      have hfac : ∀ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1) =
          (b : ℝ) * ∑ t : Fin b, φ (r i j) t * φ (r i' j) t := fun j ↦ by
        rw [gainFactor_of_coarse_eq hb0 (congr_fun hqq j), hφ]
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
        Fintype.prod_sum]
      congr 1
      exact Finset.sum_congr rfl fun t _ ↦ Finset.prod_mul_distrib
    · simp only [hqq, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hqq
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (gainFactor_of_coarse_ne hb0 hj₀)
  simp_rw [hterm]
  have hswap : ∀ Q ∈ Finset.univ.image q,
      ∑ i : Fin n, ∑ i' : Fin n,
        (b : ℝ) ^ u.card * ∑ t : ↥u → Fin b,
          (if q i = Q then ψ i t else 0) * (if q i' = Q then ψ i' t else 0) =
      (b : ℝ) ^ u.card * ∑ t : ↥u → Fin b,
        (∑ i : Fin n, if q i = Q then ψ i t else 0) *
          (∑ i' : Fin n, if q i' = Q then ψ i' t else 0) := fun Q _ ↦ by
    simp_rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.sum_congr rfl hswap]
  exact Finset.sum_nonneg fun Q _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun t _ ↦ mul_self_nonneg _)

/-- Weighted gain-coefficient sum bound: if `0 ≤ σSq idx` and `gainCoeff b x (u idx) (k idx) ≤ Γ`
across `I`, `(1 / n) * ∑ idx ∈ I, gainCoeff b x (u idx) (k idx) * σSq idx` is at most
`Γ * ((∑ idx ∈ I, σSq idx) / n)`. -/
theorem sum_gainCoeff_mul_le {b n s : ℕ} {ι : Type*} (x : Fin n → Fin s → ℝ)
    (I : Finset ι) (u : ι → Finset (Fin s)) (k : ∀ idx, ↥(u idx) → ℕ)
    (σSq : ι → ℝ) (Γ : ℝ) (hσ : ∀ idx ∈ I, 0 ≤ σSq idx)
    (hΓ : ∀ idx ∈ I, gainCoeff b x (u idx) (k idx) ≤ Γ) :
    (1 / (n : ℝ)) * ∑ idx ∈ I, gainCoeff b x (u idx) (k idx) * σSq idx ≤
      Γ * ((∑ idx ∈ I, σSq idx) / (n : ℝ)) := by
  have hsum : ∑ idx ∈ I, gainCoeff b x (u idx) (k idx) * σSq idx ≤
      ∑ idx ∈ I, Γ * σSq idx :=
    Finset.sum_le_sum fun idx hidx ↦ mul_le_mul_of_nonneg_right (hΓ idx hidx) (hσ idx hidx)
  calc (1 / (n : ℝ)) * ∑ idx ∈ I, gainCoeff b x (u idx) (k idx) * σSq idx
      ≤ (1 / (n : ℝ)) * ∑ idx ∈ I, Γ * σSq idx :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = Γ * ((∑ idx ∈ I, σSq idx) / (n : ℝ)) := by
        rw [← Finset.mul_sum]
        ring

/-- Vanishing gain on `(t, m, s)`-nets: whenever `2 ≤ b`, `u` is nonempty, and
`u.card + ∑ j : ↥u, k j ≤ m - t`, every refined sub-cell contains the same number of points and
`gainCoeff b x u k = 0`. -/
theorem IsTMSNet.gainCoeff_eq_zero {b t m s : ℕ} (hb : 2 ≤ b) {x : Fin (b ^ m) → Fin s → ℝ}
    (hx : IsTMSNet b t m s x) {u : Finset (Fin s)} (hu : u.Nonempty)
    {k : ↥u → ℕ} (hk : u.card + ∑ j : ↥u, k j ≤ m - t) :
    gainCoeff b x u k = 0 := by
  classical
  have hb0 : 0 < b := by omega
  rw [gainCoeff]
  change (1 / (((b ^ m : ℕ) : ℝ) * ((b : ℝ) - 1) ^ u.card)) *
    ∑ i : Fin (b ^ m), ∑ i' : Fin (b ^ m), ∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1) = 0
  suffices hsum0 : ∀ i : Fin (b ^ m),
      ∑ i' : Fin (b ^ m), ∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1) = 0 by
    simp_rw [hsum0, Finset.sum_const_zero, mul_zero]
  intro i
  let c₀ : ↥u → ℕ := fun j ↦ Int.toNat (Int.floor ((b : ℝ) ^ k j * x i j.1))
  have hc₀_eq : ∀ j : ↥u, (c₀ j : ℤ) = Int.floor ((b : ℝ) ^ k j * x i j.1) := fun j ↦
    Int.toNat_of_nonneg (floor_nonneg_and_toNat_lt hb0 (hx.mem_halfOpenUnitCube i) j.1 (k j)).1
  have hc₀_lt : ∀ j : ↥u, c₀ j < b ^ k j := fun j ↦
    (floor_nonneg_and_toNat_lt hb0 (hx.mem_halfOpenUnitCube i) j.1 (k j)).2
  let r : Fin (b ^ m) → ↥u → Fin b := fun i' j ↦ fineRem b hb0 (k j) (x i' j.1)
  let c₁ : (↥u → Fin b) → ↥u → ℕ := fun ρ j ↦ b * c₀ j + (ρ j).1
  let S : (↥u → Fin b) → Finset (Fin (b ^ m)) := fun ρ ↦
    Finset.univ.filter fun i' ↦ x i' ∈ subElementaryInterval b u (fun j ↦ k j + 1) (c₁ ρ)
  have hc₁_lt : ∀ (ρ : ↥u → Fin b) (j : ↥u), c₁ ρ j < b ^ (k j + 1) := fun ρ j ↦ by
    have h1 : c₀ j + 1 ≤ b ^ k j := Nat.succ_le_of_lt (hc₀_lt j)
    have h2 : (ρ j).1 < b := (ρ j).2
    calc b * c₀ j + (ρ j).1 < b * c₀ j + b := by omega
      _ = b * (c₀ j + 1) := by ring
      _ ≤ b * b ^ k j := Nat.mul_le_mul_left b h1
      _ = b ^ (k j + 1) := (pow_succ' b (k j)).symm
  have hk_succ : ∑ j : ↥u, (k j + 1) ≤ m - t := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul,
      mul_one, add_comm]
    exact hk
  have hS_card : ∀ ρ : ↥u → Fin b, (S ρ).card = b ^ (m - ∑ j : ↥u, (k j + 1)) := fun ρ ↦ by
    rw [← NumberTheory.Discrepancy.pointCount_eq_card_filter]
    exact hx.pointCount_subElementaryInterval hb0 u (hc₁_lt ρ) hk_succ
  have hmem_S : ∀ (ρ : ↥u → Fin b) (i' : Fin (b ^ m)),
      i' ∈ S ρ ↔
        ∀ j : ↥u,
          Int.floor ((b : ℝ) ^ (k j + 1) * x i' j.1) = (b : ℤ) * (c₀ j : ℤ) + ((ρ j).1 : ℤ) := by
    intro ρ i'
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_subElementaryInterval_iff_floor_cast hb0 (hx.mem_halfOpenUnitCube i'), c₁]
    push_cast
    rfl
  have hdisj : ((Finset.univ : Finset (↥u → Fin b)) : Set (↥u → Fin b)).PairwiseDisjoint S := by
    intro ρ₁ _ ρ₂ _ hne
    change Disjoint (S ρ₁) (S ρ₂)
    rw [Finset.disjoint_left]
    intro i' hi₁ hi₂
    apply hne
    funext j
    have h1 := (hmem_S ρ₁ i').1 hi₁ j
    have h2 := (hmem_S ρ₂ i').1 hi₂ j
    exact Fin.ext (by omega)
  have hout : ∀ i' : Fin (b ^ m), i' ∉ Finset.univ.biUnion S →
      ∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1) = 0 := by
    intro i' hi'
    have hnotall : ¬ ∀ j : ↥u,
        Int.floor ((b : ℝ) ^ k j * x i j.1) = Int.floor ((b : ℝ) ^ k j * x i' j.1) := by
      intro hall
      refine hi' (Finset.mem_biUnion.2 ⟨r i', Finset.mem_univ _, (hmem_S (r i') i').2 fun j ↦ ?_⟩)
      rw [floor_succ_decomp hb0 (k j) (x i' j.1), ← hall j, ← hc₀_eq j]
    push Not at hnotall
    obtain ⟨j₀, hj₀⟩ := hnotall
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (gainFactor_of_coarse_ne hb0 hj₀)
  have hin : ∀ (ρ : ↥u → Fin b), ∀ i' ∈ S ρ,
      (∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1)) =
      ∏ j : ↥u, ((b : ℝ) * (if r i j = ρ j then 1 else 0) - 1) := by
    intro ρ i' hi'
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hfl_i' := (hmem_S ρ i').1 hi' j
    have hdecomp := floor_succ_decomp hb0 (k j) (x i' j.1)
    have hlt_b : (((ρ j).1 : ℤ)) < (b : ℤ) := by exact_mod_cast (ρ j).2
    have hlt_b' : (((r i' j).1 : ℤ)) < (b : ℤ) := by exact_mod_cast (r i' j).2
    have hnn_r : 0 ≤ (((ρ j).1 : ℤ)) := by positivity
    have hnn_r' : 0 ≤ (((r i' j).1 : ℤ)) := by positivity
    have heq_lin : (b : ℤ) * Int.floor ((b : ℝ) ^ k j * x i' j.1) + ((r i' j).1 : ℤ) =
        (b : ℤ) * (c₀ j : ℤ) + ((ρ j).1 : ℤ) := hdecomp.symm.trans hfl_i'
    have hq_lt1 : (b : ℤ) * Int.floor ((b : ℝ) ^ k j * x i' j.1) <
        (b : ℤ) * ((c₀ j : ℤ) + 1) := by rw [mul_add, mul_one]; linarith
    have hq_lt2 : (b : ℤ) * (c₀ j : ℤ) <
        (b : ℤ) * (Int.floor ((b : ℝ) ^ k j * x i' j.1) + 1) := by rw [mul_add, mul_one]; linarith
    have hle1 := Int.lt_of_mul_lt_mul_left hq_lt1 (by positivity)
    have hle2 := Int.lt_of_mul_lt_mul_left hq_lt2 (by positivity)
    have hcoarse_i' : Int.floor ((b : ℝ) ^ k j * x i' j.1) = (c₀ j : ℤ) := by omega
    rw [hcoarse_i'] at heq_lin
    have hr_int : ((r i' j).1 : ℤ) = ((ρ j).1 : ℤ) := by linarith
    have hr_eq_ρ : r i' j = ρ j := Fin.ext (by exact_mod_cast hr_int)
    rw [gainFactor_of_coarse_eq hb0 ((hc₀_eq j).symm.trans hcoarse_i'.symm)]
    change (b : ℝ) * (if r i j = r i' j then 1 else 0) - 1 = _
    rw [hr_eq_ρ]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.biUnion S)) (fun i' _ hi' ↦ hout i' hi'),
    Finset.sum_biUnion hdisj]
  have hρ_sum : ∀ ρ : ↥u → Fin b,
      (∑ i' ∈ S ρ, ∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1)) =
      ((b ^ (m - ∑ j : ↥u, (k j + 1)) : ℕ) : ℝ) *
        ∏ j : ↥u, ((b : ℝ) * (if r i j = ρ j then 1 else 0) - 1) := fun ρ ↦ by
    rw [Finset.sum_congr rfl (hin ρ), Finset.sum_const, hS_card ρ, nsmul_eq_mul]
  simp_rw [hρ_sum]
  rw [← Finset.mul_sum,
    ← Fintype.prod_sum (fun (j : ↥u) (a : Fin b) ↦ (b : ℝ) * (if r i j = a then 1 else 0) - 1)]
  obtain ⟨j₀, hj₀⟩ := hu
  have hzero_prod : (∏ j : ↥u, ∑ a : Fin b,
      ((b : ℝ) * (if r i j = a then 1 else 0) - 1)) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨j₀, hj₀⟩) ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hs1 : ∑ a : Fin b, (if r i ⟨j₀, hj₀⟩ = a then (1 : ℝ) else 0) = 1 := by simp
    rw [hs1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hzero_prod, mul_zero]

/-- Coarse-cell coincidence upper bound on `gainCoeff`: for all `2 ≤ b`, `gainCoeff b x u k` is
bounded above by `(1 / n)` times the number of pairs `(i, i')` sharing the same coarse floor
`⌊b ^ k_j x_{i, j}⌋` for all `j ∈ u`. -/
theorem gainCoeff_le_coarse_matches {b n s : ℕ} (hb : 2 ≤ b) (x : Fin n → Fin s → ℝ)
    (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff b x u k ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u,
        (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
            Int.floor ((b : ℝ) ^ k j * x i' j.1) then (1 : ℝ) else 0) := by
  classical
  have hb0 : 0 < b := by omega
  have hb_ge2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1_pos : (0 : ℝ) < ((b : ℝ) - 1) ^ u.card := by
    have : (0 : ℝ) < (b : ℝ) - 1 := by linarith
    positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gainCoeff]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [gainCoeff]
  change (1 / ((n : ℝ) * ((b : ℝ) - 1) ^ u.card)) *
      ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1) ≤ _
  have hpair : ∀ i i' : Fin n,
      (∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1)) ≤
      ((b : ℝ) - 1) ^ u.card * ∏ j : ↥u,
        (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
            Int.floor ((b : ℝ) ^ k j * x i' j.1) then (1 : ℝ) else 0) := by
    intro i i'
    by_cases hall : ∀ j : ↥u,
        Int.floor ((b : ℝ) ^ k j * x i j.1) = Int.floor ((b : ℝ) ^ k j * x i' j.1)
    · have hprod1 : (∏ j : ↥u,
          (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
              Int.floor ((b : ℝ) ^ k j * x i' j.1) then (1 : ℝ) else 0)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by simp [hall j]
      rw [hprod1, mul_one]
      calc (∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1))
          ≤ |∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1)| := le_abs_self _
        _ = ∏ j : ↥u, |gainFactor b (k j) (x i j.1) (x i' j.1)| := Finset.abs_prod _ _
        _ ≤ ∏ _j : ↥u, ((b : ℝ) - 1) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
            rw [gainFactor_of_coarse_eq hb0 (hall j)]
            split_ifs
            · rw [mul_one, abs_of_nonneg (by linarith)]
            · rw [mul_zero, zero_sub, abs_neg, abs_one]; linarith
        _ = ((b : ℝ) - 1) ^ u.card := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    · push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (gainFactor_of_coarse_ne hb0 hj₀),
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀]), mul_zero]
  have hsum_le : (∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1)) ≤
      ((b : ℝ) - 1) ^ u.card * ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u,
        (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
            Int.floor ((b : ℝ) ^ k j * x i' j.1) then (1 : ℝ) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i' _ ↦ hpair i i'
  calc (1 / ((n : ℝ) * ((b : ℝ) - 1) ^ u.card)) *
        ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u, gainFactor b (k j) (x i j.1) (x i' j.1)
      ≤ (1 / ((n : ℝ) * ((b : ℝ) - 1) ^ u.card)) *
          (((b : ℝ) - 1) ^ u.card * ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u,
            (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
                Int.floor ((b : ℝ) ^ k j * x i' j.1) then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u,
          (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
              Int.floor ((b : ℝ) ^ k j * x i' j.1) then (1 : ℝ) else 0) := by
        have hb1_ne : ((b : ℝ) - 1) ^ u.card ≠ 0 := hb1_pos.ne'
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp

/-- Base-`2` coarse-cell coincidence upper bound: `gainCoeff 2 x u k` is bounded above by `(1 / n)`
times the number of pairs `(i, i')` sharing `⌊2 ^ k_j x_{i, j}⌋` for all `j ∈ u`. -/
theorem gainCoeff_two_le_coarse_matches {n s : ℕ} (x : Fin n → Fin s → ℝ)
    (u : Finset (Fin s)) (k : ↥u → ℕ) :
    gainCoeff 2 x u k ≤
      (1 / (n : ℝ)) * ∑ i : Fin n, ∑ i' : Fin n, ∏ j : ↥u,
        (if Int.floor ((2 : ℝ) ^ k j * x i j.1) =
            Int.floor ((2 : ℝ) ^ k j * x i' j.1) then (1 : ℝ) else 0) := by
  simpa using gainCoeff_le_coarse_matches (b := 2) (by norm_num) x u k

private lemma exists_le_sum_eq {ι : Type*} [Fintype ι] (k : ι → ℕ) :
    ∀ S ≤ ∑ j : ι, k j, ∃ k' : ι → ℕ, (∀ j, k' j ≤ k j) ∧ ∑ j : ι, k' j = S
  | 0, _ => ⟨0, fun _ ↦ Nat.zero_le _, by simp⟩
  | S + 1, hS => by
    classical
    obtain ⟨k', hk'le, hk'sum⟩ := exists_le_sum_eq k S (by omega)
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, k' j₀ < k j₀ := by
      by_contra hall; push Not at hall
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hall j
      omega
    refine ⟨Function.update k' j₀ (k' j₀ + 1), fun j ↦ ?_, ?_⟩
    · by_cases hj : j = j₀
      · subst hj; simp [Nat.succ_le_of_lt hj₀]
      · simp [hj, hk'le j]
    · rw [← hk'sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
        ← Finset.add_sum_erase _ k' (Finset.mem_univ j₀), Function.update_self]
      have herase : ∑ j ∈ Finset.univ.erase j₀, Function.update k' j₀ (k' j₀ + 1) j =
          ∑ j ∈ Finset.univ.erase j₀, k' j :=
        Finset.sum_congr rfl fun j hj ↦
          Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
      rw [herase]; omega

/-- General `(t, m, s)`-net gain bound: for every `(t, m, s)`-net in base `2 ≤ b`, nonempty
`u ⊆ Fin s`, and `k : ↥u → ℕ`, `gainCoeff b x u k ≤ b ^ (t + u.card - 1)`. -/
theorem IsTMSNet.gainCoeff_le_pow {b t m s : ℕ} (hb : 2 ≤ b) {x : Fin (b ^ m) → Fin s → ℝ}
    (hx : IsTMSNet b t m s x) {u : Finset (Fin s)} (hu : u.Nonempty) (k : ↥u → ℕ) :
    gainCoeff b x u k ≤ (b : ℝ) ^ (t + u.card - 1) := by
  classical
  have hb0 : 0 < b := by omega
  by_cases hzero : u.card + ∑ j : ↥u, k j ≤ m - t
  · rw [hx.gainCoeff_eq_zero hb hu hzero]; positivity
  push Not at hzero
  set S : ℕ := min (∑ j : ↥u, k j) (m - t)
  obtain ⟨k', hk'le, hk'sum⟩ := exists_le_sum_eq k S (min_le_left _ _)
  have hk'_le_mt : ∑ j : ↥u, k' j ≤ m - t := hk'sum ▸ min_le_right _ _
  have hexp_le : m - ∑ j : ↥u, k' j ≤ t + u.card - 1 := by
    have htm : t ≤ m := hx.le
    have hucard : 1 ≤ u.card := hu.card_pos
    rw [hk'sum]; dsimp only [S]
    rcases le_total (∑ j : ↥u, k j) (m - t) with hle | hle
    · rw [min_eq_left hle]; omega
    · rw [min_eq_right hle]; omega
  have hrow : ∀ i : Fin (b ^ m),
      (∑ i' : Fin (b ^ m), ∏ j : ↥u,
        (if Int.floor ((b : ℝ) ^ k' j * x i j.1) =
            Int.floor ((b : ℝ) ^ k' j * x i' j.1) then (1 : ℝ) else 0)) =
      ((b ^ (m - ∑ j : ↥u, k' j) : ℕ) : ℝ) := by
    intro i
    let c' : ↥u → ℕ := fun j ↦ Int.toNat (Int.floor ((b : ℝ) ^ k' j * x i j.1))
    have hc' : ∀ j : ↥u, c' j < b ^ k' j := fun j ↦
      (floor_nonneg_and_toNat_lt hb0 (hx.mem_halfOpenUnitCube i) j.1 (k' j)).2
    have hc'_eq : ∀ j : ↥u, (c' j : ℤ) = Int.floor ((b : ℝ) ^ k' j * x i j.1) := fun j ↦
      Int.toNat_of_nonneg (floor_nonneg_and_toNat_lt hb0 (hx.mem_halfOpenUnitCube i) j.1 (k' j)).1
    have hind : ∀ i' : Fin (b ^ m),
        (∏ j : ↥u,
          (if Int.floor ((b : ℝ) ^ k' j * x i j.1) =
              Int.floor ((b : ℝ) ^ k' j * x i' j.1) then (1 : ℝ) else 0)) =
        if x i' ∈ subElementaryInterval b u k' c' then 1 else 0 := by
      intro i'
      have hmem_iff : x i' ∈ subElementaryInterval b u k' c' ↔
          ∀ j : ↥u, Int.floor ((b : ℝ) ^ k' j * x i j.1) =
            Int.floor ((b : ℝ) ^ k' j * x i' j.1) := by
        rw [mem_subElementaryInterval_iff_floor_cast hb0 (hx.mem_halfOpenUnitCube i')]
        exact forall_congr' fun j ↦ by rw [hc'_eq j, eq_comm]
      by_cases hm : x i' ∈ subElementaryInterval b u k' c'
      · simp only [hm, ↓reduceIte]
        exact Finset.prod_eq_one fun j _ ↦ by simp [hmem_iff.1 hm j]
      · simp only [hm, ↓reduceIte]
        have hnot := mt hmem_iff.2 hm; push Not at hnot
        obtain ⟨j₀, hj₀⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
    simp_rw [hind]
    rw [Finset.sum_boole, ← NumberTheory.Discrepancy.pointCount_eq_card_filter,
      hx.pointCount_subElementaryInterval hb0 u hc' hk'_le_mt]
  have hbm_pos : (0 : ℝ) < ((b ^ m : ℕ) : ℝ) := by positivity
  calc gainCoeff b x u k
      ≤ (1 / ((b ^ m : ℕ) : ℝ)) * ∑ i : Fin (b ^ m), ∑ i' : Fin (b ^ m), ∏ j : ↥u,
          (if Int.floor ((b : ℝ) ^ k j * x i j.1) =
              Int.floor ((b : ℝ) ^ k j * x i' j.1) then (1 : ℝ) else 0) :=
        gainCoeff_le_coarse_matches hb x u k
    _ ≤ (1 / ((b ^ m : ℕ) : ℝ)) * ∑ i : Fin (b ^ m), ∑ i' : Fin (b ^ m), ∏ j : ↥u,
          (if Int.floor ((b : ℝ) ^ k' j * x i j.1) =
              Int.floor ((b : ℝ) ^ k' j * x i' j.1) then (1 : ℝ) else 0) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun i' _ ↦
            Finset.prod_le_prod₀ (fun _ _ ↦ by split_ifs <;> norm_num) fun j _ ↦ ?_) (by positivity)
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (int_floor_pow_mono hb0 (hk'le j) h1) h2
        · norm_num
        · exact le_rfl
    _ = (1 / ((b ^ m : ℕ) : ℝ)) *
          (((b ^ m : ℕ) : ℝ) * ((b ^ (m - ∑ j : ↥u, k' j) : ℕ) : ℝ)) := by
        simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (b : ℝ) ^ (m - ∑ j : ↥u, k' j) := by
        have hne : ((b ^ m : ℕ) : ℝ) ≠ 0 := hbm_pos.ne'
        push_cast; field_simp
    _ ≤ (b : ℝ) ^ (t + u.card - 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hexp_le

/-- Base-`2` `(t, m, s)`-net gain bound: for every `(t, m, s)`-net in base `2`, nonempty
`u ⊆ Fin s`, and `k : ↥u → ℕ`, `gainCoeff 2 x u k ≤ 2 ^ (t + u.card - 1)`. -/
theorem IsTMSNet.gainCoeff_two_le_two_pow {t m s : ℕ} {x : Fin (2 ^ m) → Fin s → ℝ}
    (hx : IsTMSNet 2 t m s x) {u : Finset (Fin s)} (hu : u.Nonempty) (k : ↥u → ℕ) :
    gainCoeff 2 x u k ≤ (2 : ℝ) ^ (t + u.card - 1) := by
  simpa using hx.gainCoeff_le_pow (by norm_num) hu k

/-- Boundedness above of the family of scrambling gain coefficients of a `(t, m, s)`-net in base
`2 ≤ b`. -/
theorem IsTMSNet.bddAbove_gainCoeff {b t m s : ℕ} (hb : 2 ≤ b) {x : Fin (b ^ m) → Fin s → ℝ}
    (hx : IsTMSNet b t m s x) :
    (∀ u : {u : Finset (Fin s) // u.Nonempty},
      BddAbove (Set.range fun k : ↥u.1 → ℕ ↦ gainCoeff b x u.1 k)) ∧
    BddAbove (Set.range fun u : {u : Finset (Fin s) // u.Nonempty} ↦
      ⨆ k : ↥u.1 → ℕ, gainCoeff b x u.1 k) := by
  refine ⟨fun u ↦ ⟨(b : ℝ) ^ (t + u.1.card - 1), ?_⟩, ⟨(b : ℝ) ^ (t + s), ?_⟩⟩
  · rintro _ ⟨k, rfl⟩; exact hx.gainCoeff_le_pow hb u.2 k
  · rintro _ ⟨u, rfl⟩
    have hcard : u.1.card ≤ s := (Finset.card_le_univ u.1).trans (by simp)
    exact ciSup_le fun k ↦ (hx.gainCoeff_le_pow hb u.2 k).trans
      (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega))

/-- Every individual nonempty-subset gain coefficient `gainCoeff b x u k` of a `(t, m, s)`-net in
base `2 ≤ b` is at most `maxGainCoeff b x`. -/
theorem IsTMSNet.gainCoeff_le_maxGainCoeff {b t m s : ℕ} (hb : 2 ≤ b)
    {x : Fin (b ^ m) → Fin s → ℝ} (hx : IsTMSNet b t m s x)
    {u : Finset (Fin s)} (hu : u.Nonempty) (k : ↥u → ℕ) :
    gainCoeff b x u k ≤ maxGainCoeff b x := by
  obtain ⟨hbdd_inner, hbdd_outer⟩ := hx.bddAbove_gainCoeff hb
  exact (le_ciSup (hbdd_inner ⟨u, hu⟩) k).trans
    (le_ciSup hbdd_outer (⟨u, hu⟩ : {v : Finset (Fin s) // v.Nonempty}))

/-- Maximal gain bound `maxGainCoeff b x ≤ b ^ (t + s - 1)` for any `(t, m, s)`-net in base
`2 ≤ b`. -/
theorem IsTMSNet.maxGainCoeff_le_pow {b t m s : ℕ} (hb : 2 ≤ b)
    {x : Fin (b ^ m) → Fin s → ℝ} (hx : IsTMSNet b t m s x) :
    maxGainCoeff b x ≤ (b : ℝ) ^ (t + s - 1) := by
  have hne : Nonempty {u : Finset (Fin s) // u.Nonempty} :=
    ⟨⟨Finset.univ, ⟨⟨0, hx.one_le_dim⟩, Finset.mem_univ _⟩⟩⟩
  refine ciSup_le fun u ↦ ciSup_le fun k ↦ ?_
  have hcard : u.1.card ≤ s := (Finset.card_le_univ u.1).trans (by simp)
  exact (hx.gainCoeff_le_pow hb u.2 k).trans
    (pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega))

/-- Base-`2` maximal gain bound `maxGainCoeff 2 x ≤ 2 ^ (t + s - 1)` for any `(t, m, s)`-net in
base `2`. -/
theorem IsTMSNet.maxGainCoeff_two_le_two_pow {t m s : ℕ}
    {x : Fin (2 ^ m) → Fin s → ℝ} (hx : IsTMSNet 2 t m s x) :
    maxGainCoeff 2 x ≤ (2 : ℝ) ^ (t + s - 1) := by
  simpa using hx.maxGainCoeff_le_pow (by norm_num)

/-- Remark 1 base-`3` comparison: for all `t : ℕ`, the bound `3 ^ (t + d - 1)` strictly improves on
`3 ^ t * ((3 + 1) / (3 - 1)) ^ d = 3 ^ t * 2 ^ d` when `1 ≤ d ≤ 2`, and is strictly larger when
`3 ≤ d`. -/
theorem remark_base3_bound_comparison (t d : ℕ) :
    (1 ≤ d ∧ d ≤ 2 →
      (3 : ℝ) ^ (t + d - 1) < (3 : ℝ) ^ t * (((3 : ℝ) + 1) / ((3 : ℝ) - 1)) ^ d) ∧
    (3 ≤ d →
      (3 : ℝ) ^ t * (((3 : ℝ) + 1) / ((3 : ℝ) - 1)) ^ d < (3 : ℝ) ^ (t + d - 1)) := by
  have hratio : ((3 : ℝ) + 1) / ((3 : ℝ) - 1) = 2 := by norm_num
  rw [hratio]
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ t := by positivity
  refine ⟨fun ⟨hd1, hd2⟩ ↦ ?_, fun hd3 ↦ ?_⟩
  · have hd : d = 1 ∨ d = 2 := by omega
    rcases hd with rfl | rfl
    · simp only [Nat.add_sub_cancel, pow_one]
      linarith
    · rw [show t + 2 - 1 = t + 1 by omega, pow_succ]
      linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd3
    have h23 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h3k : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
    calc (3 : ℝ) ^ t * (2 : ℝ) ^ (k + 3)
        = (3 : ℝ) ^ t * (8 * (2 : ℝ) ^ k) := by ring
      _ ≤ (3 : ℝ) ^ t * (8 * (3 : ℝ) ^ k) := by gcongr
      _ < (3 : ℝ) ^ t * (9 * (3 : ℝ) ^ k) := by nlinarith
      _ = (3 : ℝ) ^ (t + (k + 3) - 1) := by
        rw [show t + (k + 3) - 1 = t + k + 2 by omega, pow_add, pow_add]
        ring

end Papers.arxiv_2106_10534
