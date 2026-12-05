module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolò Castronuovo, "On the number of
   fixed points of the map $\gamma$", arXiv:2102.02739, https://arxiv.org/abs/2102.02739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2102_02739.TrackVectors

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Track-Vector Counts, Open Conjectures, Example 6.6, and Upper Bounds for $F_n$

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Theorem 6.1 (Part 2), Corollary 6.2, Conjectures 1.2 and 6.3–6.5, Example 6.6, and Section 7 of
Niccolò Castronuovo, *On the number of fixed points of the map $\gamma$* (`arXiv:2102.02739`).

## Main declarations

* `trackVectorsAOnesB`, `trackVectorsOnesAOnes`, `mem_trackVectorsAOnesB_iff`,
  `mem_trackVectorsOnesAOnes_iff`, `card_track_a_ones_b_eq_aSeq_sub_one`,
  `card_row_entries_track_a_ones_b_eq_aSeq_sub_one`, `card_track_ones_a_ones_eq_aSeq_sub_one`,
  `card_row_entries_track_ones_a_ones_eq_aSeq_sub_one`,
  `card_row_entries_track_a_ones_b_eq_ones_a_ones`: bijection and equinumerosity between
  `a_n - 1`, track vectors `(a, (1)^p, b)` (`a, b ≥ 1, p ≥ 0`), track vectors
  `((1)^p, a, (1)^q)` (`p, q ≥ 0, a ≥ 2`), and their induced row-`n` column entries.
* `coriConjectureOne`, `coriConjectureOne_proved`, `coriConjectureTwo`,
  `conjecture_aSeq_tendsto_atTop`, `conjecture_aSeq_log_bound`,
  `conjecture_aSeq_log_bound_implies_tendsto`, `coriConjectureOne_of_aSeq_log_bound`,
  `conjecture_breadthThree_tendsto_atTop`, `conjecture_maxCreatedRow`: open conjectures formulated
  in the paper as explicit `Prop` definitions.
* `F_35_15_eq_one`, `F_35_26_eq_one`, `isCreatedAtStep_6_35_15`, `isCreatedAtStep_6_35_26`,
  `max_row_createdAtStep_6`, `createdAtStep_6_row_35_iff`, `maxCreatedRow_six_eq`,
  `maxCreatedRow_zero`: verification of Example 6.6 at Step 6 and row 35 (maximality and exact
  row-35 support) and the `i = 0` base case of Conjecture 6.5.
* `coprime_two_mul_add_one_of_F_eq_one`, `F_rowSum_le_totient`, `F_rowSum_le_self`,
  `F_rowSum_le_min_self_totient`, `mem_pingPongX1_or_X2_of_F_eq_one`,
  `F_rowSum_le_floor_wedge_bound`, `F_rowSum_le_rat_wedge_bound`,
  `F_rowSum_le_sharp_rat_wedge_bound`, `F_rowSum_le_min_wedge_totient`: Euler totient and
  wedge-exclusion upper bounds for $F_n$.

## Source correspondence

* Section 1:
  * `\label{conj1}`, `\label{conj2}`: `coriConjectureOne`, `coriConjectureOne_proved`,
    `coriConjectureTwo`.
* Section 6:
  * Theorem 6.1 (Part 2) & Corollary 6.2: `trackVectorsAOnesB`, `trackVectorsOnesAOnes`,
    `mem_trackVectorsAOnesB_iff`, `mem_trackVectorsOnesAOnes_iff`,
    `card_track_a_ones_b_eq_aSeq_sub_one`, `card_row_entries_track_a_ones_b_eq_aSeq_sub_one`,
    `card_track_ones_a_ones_eq_aSeq_sub_one`, `card_row_entries_track_ones_a_ones_eq_aSeq_sub_one`,
    `card_row_entries_track_a_ones_b_eq_ones_a_ones`.
  * Conjectures 6.3 (`\label{aninf}`), 6.4, 6.5: `conjecture_aSeq_tendsto_atTop`,
    `conjecture_aSeq_log_bound`, `conjecture_aSeq_log_bound_implies_tendsto`,
    `coriConjectureOne_of_aSeq_log_bound`, `conjecture_breadthThree_tendsto_atTop`,
    `conjecture_maxCreatedRow`, `maxCreatedRow_zero`.
  * Example 6.6: `F_35_15_eq_one`, `F_35_26_eq_one`, `isCreatedAtStep_6_35_15`,
    `isCreatedAtStep_6_35_26`, `max_row_createdAtStep_6`, `createdAtStep_6_row_35_iff`,
    `maxCreatedRow_six_eq`.
* Section 7:
  * Totient and wedge upper bounds: `coprime_two_mul_add_one_of_F_eq_one`, `F_rowSum_le_totient`,
    `F_rowSum_le_self`, `F_rowSum_le_min_self_totient`, `mem_pingPongX1_or_X2_of_F_eq_one`,
    `F_rowSum_le_floor_wedge_bound`, `F_rowSum_le_rat_wedge_bound`,
    `F_rowSum_le_sharp_rat_wedge_bound`, `F_rowSum_le_min_wedge_totient`.

## Formalization notes

* Section 6, Theorem 6.1 & Corollary 6.2: the text restricts `(a, (1)^p, b)` to `p ≥ 1`, which
  omits `p = 0` (the case `h = x`, e.g. at `n = 2` where `a_2 - 1 = 1` while no element in row `2`
  has track vector `(a, (1)^p, b)` with `p ≥ 1`), and prints `2x + 1 ∣ 2n - 2x + 1` in place of
  `2x + 1 ∣ 2n - 2h + 1`. Allowing `p ≥ 0` and using `2x + 1 ∣ 2n - 2h + 1` restores exact
  equivalence and the count `a_n - 1` for all `n ≥ 1`.
* Section 7, line 733: subtracting `((2n/3 + 1/3) - (n/2 + 1/4) - 1)` from `n` yields
  `5n/6 + 11/12` rather than `5n/6 - 13/12` (which fails for `n = 2, 3, 4`).
  `F_rowSum_le_rat_wedge_bound` and `F_rowSum_le_min_wedge_totient` state the repaired bound
  `5n/6 + 11/12`, while `F_rowSum_le_floor_wedge_bound` and `F_rowSum_le_sharp_rat_wedge_bound`
  establish the sharp bound `F_n ≤ n / 2 + (n - (2n + 1) / 3) ≤ 5n / 6 + 1 / 3`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02739

/-! ### 1. Track-Vector Counts (Theorem 6.1 Part 2 & Corollary 6.2) -/

/-- Finset of track vectors `(a, (1)^p, b)` (`1 ≤ a, b ≤ n + 1, p ≤ n`) landing in row `n`. -/
def trackVectorsAOnesB (n : ℕ) : Finset (List ℕ) :=
  ((Finset.Icc 1 (n + 1)) ×ˢ (Finset.range (n + 1)) ×ˢ (Finset.Icc 1 (n + 1))).image
    (fun t ↦ [t.1] ++ List.replicate t.2.1 1 ++ [t.2.2]) |>.filter
      (fun v ↦ (trackPoint v).1 = n)

/-- Finset of track vectors `((1)^p, a, (1)^q)` (`p, q ≤ n, 2 ≤ a ≤ n + 1`) landing in row `n`. -/
def trackVectorsOnesAOnes (n : ℕ) : Finset (List ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.Icc 2 (n + 1)) ×ˢ (Finset.range (n + 1))).image
    (fun t ↦ List.replicate t.1 1 ++ [t.2.1] ++ List.replicate t.2.2 1) |>.filter
      (fun v ↦ (trackPoint v).1 = n)

/-- Theorem 6.1 (Part 2) & Corollary 6.2 (First count): for every `n ≥ 1`, the number of
elements in row `n` with track vector `(a, (1)^p, b)` (`a, b ≥ 1, p ≥ 0`) equals `a_n - 1`. -/
theorem card_track_a_ones_b_eq_aSeq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (trackVectorsAOnesB n).card = aSeq n - 1 := by
  have hdiop := aSeq_eq_one_add_card_diophantineSols hn
  have hbij : (diophantineSols n).image
      (fun t ↦ [t.2.1] ++ List.replicate (t.2.2 - 1) 1 ++ [t.1 + 1]) = trackVectorsAOnesB n := by
    ext v; rw [Finset.mem_image, trackVectorsAOnesB, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, y, z⟩, ht, rfl⟩
      rw [mem_diophantineSols_iff] at ht
      rcases ht with ⟨hy1, hz1, heq⟩
      have hev := evalWord_track_a_ones_b (p := z - 1) hy1 (by omega : 1 ≤ x + 1)
      have hzZ : ((z - 1 : ℕ) : ℤ) = (z : ℤ) - 1 := Int.ofNat_sub hz1
      have hpt1 : (trackPoint ([y] ++ List.replicate (z - 1) 1 ++ [x + 1])).1 = n := by
        rw [trackPoint_def, hev]
        have : ((2 * y * (x + 1 - 1) * (z - 1 + 1) + y * (z - 1 + 2) + (x + 1 - 1) : ℕ) : ℤ) =
            (n : ℤ) := by
          push_cast [hzZ]; linarith
        have hnat : 2 * y * x * (z - 1 + 1) + y * (z - 1 + 2) + x = n := Int.ofNat.inj this
        have hcast : ((2 * y * x * (z - 1 + 1) + y * (z - 1 + 2) + x : ℕ) : ℤ) =
            2 * (y : ℤ) * ((x + 1 : ℕ) - 1 : ℤ) * ((z - 1 : ℕ) + 1 : ℤ) +
              (y : ℤ) * ((z - 1 : ℕ) + 2 : ℤ) + ((x + 1 : ℕ) - 1 : ℤ) := by
          push_cast; ring
        rw [← hcast, Int.toNat_natCast]; exact hnat
      refine ⟨⟨(y, z - 1, x + 1), ?_, rfl⟩, hpt1⟩
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Finset.mem_Icc]
      dsimp
      have hy_le : y ≤ n + 1 := by omega
      have hz_lt : z - 1 < n + 1 := by
        have : z ≤ y * z := by simpa using Nat.mul_le_mul_right z hy1
        omega
      have hx_le : x + 1 ≤ n + 1 := by omega
      exact ⟨⟨hy1, hy_le⟩, hz_lt, ⟨by omega, hx_le⟩⟩
    · rintro ⟨⟨⟨a, p, b⟩, ht, rfl⟩, hpt⟩
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
        Finset.mem_Icc] at ht
      dsimp at ht
      rcases ht with ⟨⟨ha1, _⟩, _, ⟨hb1, _⟩⟩
      have hev := evalWord_track_a_ones_b (p := p) ha1 hb1
      have hbZ : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb1
      rw [trackPoint_def, hev] at hpt
      dsimp only at hpt
      have hn_nat : n = 2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1) := by
        have h1 : ((2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1) : ℕ) : ℤ) = (n : ℤ) := by
          have : (((2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) + (a : ℤ) * ((p : ℤ) + 2) +
              ((b : ℤ) - 1)).toNat : ℤ)) = (n : ℤ) := by exact_mod_cast hpt
          have hnn : (0 : ℤ) ≤ 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) +
              (a : ℤ) * ((p : ℤ) + 2) + ((b : ℤ) - 1) := by
            have hb0 : (0 : ℤ) ≤ (b : ℤ) - 1 := by
              have : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
              linarith
            have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
            have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
            have hprod : (0 : ℤ) ≤ 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hb0) (by linarith)
            nlinarith
          rw [Int.toNat_of_nonneg hnn] at this; push_cast [hbZ]; exact this
        exact_mod_cast h1.symm
      refine ⟨(b - 1, a, p + 1), mem_diophantineSols_iff.mpr ⟨ha1, by omega, ?_⟩, ?_⟩
      · calc n = 2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1) := hn_nat
          _ = 2 * (b - 1) * a * (p + 1) + a * (p + 1) + (b - 1) + a := by ring
      · simp [Nat.sub_add_cancel hb1]
  have hinj : Set.InjOn (fun t : ℕ × ℕ × ℕ ↦ [t.2.1] ++ List.replicate (t.2.2 - 1) 1 ++ [t.1 + 1])
      (diophantineSols n : Set _) := by
    rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ heq
    rw [Finset.mem_coe, mem_diophantineSols_iff] at ht₁ ht₂
    have hhead : y₁ = y₂ := by
      have := congrArg List.head? heq; simpa using this
    have hlast : x₁ + 1 = x₂ + 1 := by
      have := congrArg List.getLast? heq
      dsimp at this
      rw [List.getLast?_cons_of_ne_nil (by simp), List.getLast?_cons_of_ne_nil (by simp)] at this
      simpa using this
    have hlen : (z₁ - 1) + 2 = (z₂ - 1) + 2 := by
      have := congrArg List.length heq; simp at this; omega
    have hx : x₁ = x₂ := by omega
    have hz : z₁ = z₂ := by omega
    subst hhead; subst hx; subst hz; rfl
  rw [← hbij, Finset.card_image_of_injOn hinj]; omega

/-- Theorem 6.1 (Part 2) & Corollary 6.2 (Second count): for every `n ≥ 1`, the number of
elements in row `n` with track vector `((1)^p, a, (1)^q)` (`p, q ≥ 0, a ≥ 2`) equals `a_n - 1`. -/
theorem card_track_ones_a_ones_eq_aSeq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    (trackVectorsOnesAOnes n).card = aSeq n - 1 := by
  have hdiop := aSeq_eq_one_add_card_diophantineSols hn
  have hbij : (diophantineSols n).image
      (fun t ↦ List.replicate t.1 1 ++ [t.2.2 + 1] ++ List.replicate (t.2.1 - 1) 1) =
        trackVectorsOnesAOnes n := by
    ext v; rw [Finset.mem_image, trackVectorsOnesAOnes, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, y, z⟩, ht, rfl⟩
      rw [mem_diophantineSols_iff] at ht
      rcases ht with ⟨hy1, hz1, heq⟩
      have hpt := track_ones_a_ones_point (p := p) (a := z + 1) (q := y - 1) (by omega)
      have hpt1 :
          (trackPoint (List.replicate p 1 ++ [z + 1] ++ List.replicate (y - 1) 1)).1 = n := by
        have hlin : (z + 1) * p * (2 * (y - 1) + 2) + (z + 1) * (y - 1 + 1) =
            n + p * (2 * (y - 1) + 1) := by
          have hlinZ : (((z + 1) * p * (2 * (y - 1) + 2) + (z + 1) * (y - 1 + 1) : ℕ) : ℤ) =
              ((n + p * (2 * (y - 1) + 1) : ℕ) : ℤ) := by
            rw [heq]
            zify [hy1]
            ring
          exact_mod_cast hlinZ
        omega
      refine ⟨⟨(p, z + 1, y - 1), ?_, rfl⟩, hpt1⟩
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_range]
      dsimp
      have hp_lt : p < n + 1 := by omega
      have hz_le : z + 1 ≤ n + 1 := by
        have : z ≤ y * z := by simpa using Nat.mul_le_mul_right z hy1
        omega
      have hy_lt : y - 1 < n + 1 := by omega
      exact ⟨hp_lt, ⟨by omega, hz_le⟩, hy_lt⟩
    · rintro ⟨⟨⟨p, a, q⟩, ht, rfl⟩, hpt⟩
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
        Finset.mem_range] at ht
      dsimp at ht hpt
      rcases ht with ⟨_, ⟨ha2, _⟩, _⟩
      have hpt_eq := track_ones_a_ones_point (p := p) (a := a) (q := q) (by omega)
      rw [hpt] at hpt_eq
      have hlin : n = 2 * p * (q + 1) * (a - 1) + (q + 1) * (a - 1) + p + (q + 1) := by
        have hlinZ : (n : ℤ) =
            ((2 * p * (q + 1) * (a - 1) + (q + 1) * (a - 1) + p + (q + 1) : ℕ) : ℤ) := by
          have ha1 : 1 ≤ a := by omega
          zify [ha1] at hpt_eq ⊢
          have ha0 : (0 : ℤ) ≤ (a : ℤ) - 1 := by omega
          have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
          have hq0 : (0 : ℤ) ≤ (q : ℤ) := Nat.cast_nonneg q
          have hprod : (0 : ℤ) ≤ ((a : ℤ) - 1) * (p : ℤ) * (2 * (q : ℤ) + 2) :=
            mul_nonneg (mul_nonneg ha0 hp0) (by linarith)
          linarith
        exact_mod_cast hlinZ
      refine ⟨(p, q + 1, a - 1), mem_diophantineSols_iff.mpr ⟨by omega, by omega, hlin⟩, ?_⟩
      simp [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hinj : Set.InjOn
      (fun t : ℕ × ℕ × ℕ ↦ List.replicate t.1 1 ++ [t.2.2 + 1] ++ List.replicate (t.2.1 - 1) 1)
      (diophantineSols n : Set _) := by
    rintro ⟨p₁, y₁, z₁⟩ ht₁ ⟨p₂, y₂, z₂⟩ ht₂ heq
    rw [Finset.mem_coe, mem_diophantineSols_iff] at ht₁ ht₂
    have hcnt : ∀ (p b r : ℕ), b ≠ 1 →
        (List.replicate p 1 ++ [b] ++ List.replicate r 1).count 1 = p + r := by
      intro p b r hb
      simp [List.count_append, hb]
    have hcount_one : p₁ + (y₁ - 1) = p₂ + (y₂ - 1) := by
      have := congrArg (List.count 1) heq
      dsimp at this
      rw [hcnt p₁ (z₁ + 1) (y₁ - 1) (by omega), hcnt p₂ (z₂ + 1) (y₂ - 1) (by omega)] at this
      exact this
    have htake : List.replicate p₁ 1 = List.replicate p₂ 1 := by
      have h1 := congrArg (List.takeWhile (· == 1)) heq
      have tw : ∀ (p b r : ℕ), b ≠ 1 →
          List.takeWhile (· == 1) (List.replicate p 1 ++ [b] ++ List.replicate r 1) =
            List.replicate p 1 := by
        intro p b r hb; induction p with
        | zero =>
          rw [List.replicate_zero, List.nil_append, List.singleton_append,
            List.takeWhile_cons_of_neg (by simp [hb])]
        | succ p ih =>
          rw [List.replicate_succ, List.cons_append, List.cons_append,
            List.takeWhile_cons_of_pos (by decide), ih]
      dsimp at h1
      rw [tw p₁ (z₁ + 1) (y₁ - 1) (by omega), tw p₂ (z₂ + 1) (y₂ - 1) (by omega)] at h1
      exact h1
    have hp : p₁ = p₂ := by
      have := congrArg List.length htake; simpa using this
    subst hp
    have hy : y₁ = y₂ := by omega
    subst hy
    have hz : z₁ = z₂ := by simpa [List.append_assoc] using heq
    subst hz; rfl
  rw [← hbij, Finset.card_image_of_injOn hinj]; omega

/-- Membership characterization for `trackVectorsAOnesB n`. -/
theorem mem_trackVectorsAOnesB_iff {n : ℕ} {v : List ℕ} :
    v ∈ trackVectorsAOnesB n ↔
      (trackPoint v).1 = n ∧ ∃ a b p : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ v = [a] ++ List.replicate p 1 ++ [b] := by
  rw [trackVectorsAOnesB, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨a, p, b⟩, ht, rfl⟩, hpt⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
      Finset.mem_Icc] at ht
    exact ⟨hpt, a, b, p, ht.1.1, ht.2.2.1, rfl⟩
  · rintro ⟨hpt, a, b, p, ha1, hb1, rfl⟩
    have hev := evalWord_track_a_ones_b (p := p) ha1 hb1
    have hbZ : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := Int.ofNat_sub hb1
    rw [trackPoint_def, hev] at hpt
    dsimp only at hpt
    have hnn : (0 : ℤ) ≤ 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) +
        (a : ℤ) * ((p : ℤ) + 2) + ((b : ℤ) - 1) := by
      have hb0 : (0 : ℤ) ≤ (b : ℤ) - 1 := by
        have : (1 : ℤ) ≤ (b : ℤ) := by exact_mod_cast hb1
        linarith
      have ha0 : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
      have hp0 : (0 : ℤ) ≤ (p : ℤ) := Nat.cast_nonneg p
      have hprod : (0 : ℤ) ≤ 2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) ha0) hb0) (by linarith)
      nlinarith
    have hn_nat : n = 2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1) := by
      have h1 : ((2 * a * (b - 1) * (p + 1) + a * (p + 2) + (b - 1) : ℕ) : ℤ) = (n : ℤ) := by
        have hptZ : (((2 * (a : ℤ) * ((b : ℤ) - 1) * ((p : ℤ) + 1) + (a : ℤ) * ((p : ℤ) + 2) +
            ((b : ℤ) - 1)).toNat : ℤ)) = (n : ℤ) := by exact_mod_cast hpt
        rw [Int.toNat_of_nonneg hnn] at hptZ
        push_cast [hbZ]
        exact hptZ
      exact_mod_cast h1.symm
    have hpt' : (trackPoint ([a] ++ List.replicate p 1 ++ [b])).1 = n := by
      rw [trackPoint_def, hev]
      exact hpt
    refine ⟨⟨(a, p, b), ?_, rfl⟩, hpt'⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Finset.mem_Icc]
    dsimp
    have ha_le : a ≤ n + 1 := by
      have h1 : a * (p + 2) ≤ n := by omega
      have h2 : a * 2 ≤ a * (p + 2) := Nat.mul_le_mul_left a (by omega)
      omega
    have hp_lt : p < n + 1 := by
      have h1 : a * (p + 2) ≤ n := by omega
      have h2 : 1 * (p + 2) ≤ a * (p + 2) := Nat.mul_le_mul_right (p + 2) ha1
      omega
    have hb_le : b ≤ n + 1 := by omega
    exact ⟨⟨ha1, ha_le⟩, hp_lt, ⟨hb1, hb_le⟩⟩

/-- Membership characterization for `trackVectorsOnesAOnes n`. -/
theorem mem_trackVectorsOnesAOnes_iff {n : ℕ} {v : List ℕ} :
    v ∈ trackVectorsOnesAOnes n ↔
      (trackPoint v).1 = n ∧ ∃ p a q : ℕ, 2 ≤ a ∧
        v = List.replicate p 1 ++ [a] ++ List.replicate q 1 := by
  rw [trackVectorsOnesAOnes, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨p, a, q⟩, ht, rfl⟩, hpt⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
      Finset.mem_range] at ht
    exact ⟨hpt, p, a, q, ht.2.1.1, rfl⟩
  · rintro ⟨hpt, p, a, q, ha2, rfl⟩
    have hpt_eq := track_ones_a_ones_point (p := p) (a := a) (q := q) (by omega)
    rw [hpt] at hpt_eq
    have hlin : n = 2 * p * (q + 1) * (a - 1) + (q + 1) * (a - 1) + p + (q + 1) := by
      have ha1 : 1 ≤ a := by omega
      have hlinZ : (n : ℤ) =
          ((2 * p * (q + 1) * (a - 1) + (q + 1) * (a - 1) + p + (q + 1) : ℕ) : ℤ) := by
        zify [ha1] at hpt_eq ⊢
        linarith
      exact_mod_cast hlinZ
    refine ⟨⟨(p, a, q), ?_, rfl⟩, hpt⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_range, Finset.mem_Icc, Finset.mem_range]
    dsimp
    have hp_lt : p < n + 1 := by omega
    have ha_le : a ≤ n + 1 := by
      have h1 : (q + 1) * (a - 1) ≥ 1 * (a - 1) := Nat.mul_le_mul_right (a - 1) (by omega)
      omega
    have hq_lt : q < n + 1 := by omega
    exact ⟨hp_lt, ⟨ha2, ha_le⟩, hq_lt⟩

/-- Corollary 6.2 (Row-entry count for `(a, (1)^p, b)`): for `n ≥ 1`, the number of row-`n`
column entries `(trackPoint v).2` realized by `v ∈ trackVectorsAOnesB n` equals `a_n - 1`. -/
theorem card_row_entries_track_a_ones_b_eq_aSeq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ((trackVectorsAOnesB n).image (fun v ↦ (trackPoint v).2)).card = aSeq n - 1 := by
  have hinj : Set.InjOn (fun v : List ℕ ↦ (trackPoint v).2) (trackVectorsAOnesB n : Set (List ℕ))
    := by
    intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_coe, mem_trackVectorsAOnesB_iff] at hv₁ hv₂
    rcases hv₁ with ⟨hpt₁, a₁, b₁, p₁, ha₁, hb₁, rfl⟩
    rcases hv₂ with ⟨hpt₂, a₂, b₂, p₂, ha₂, hb₂, rfl⟩
    have hv₁_valid : [a₁] ++ List.replicate p₁ 1 ++ [b₁] ≠ [] ∧
        ∀ c ∈ [a₁] ++ List.replicate p₁ 1 ++ [b₁], 1 ≤ c := by
      refine ⟨List.cons_ne_nil _ _, fun c hc ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hc
      rcases hc with (rfl | ⟨_, rfl⟩) | rfl <;> omega
    have hv₂_valid : [a₂] ++ List.replicate p₂ 1 ++ [b₂] ≠ [] ∧
        ∀ c ∈ [a₂] ++ List.replicate p₂ 1 ++ [b₂], 1 ≤ c := by
      refine ⟨List.cons_ne_nil _ _, fun c hc ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hc
      rcases hc with (rfl | ⟨_, rfl⟩) | rfl <;> omega
    apply trackPoint_injOn hv₁_valid hv₂_valid
    ext <;> [exact hpt₁.trans hpt₂.symm; exact heq]
  rw [Finset.card_image_of_injOn hinj, card_track_a_ones_b_eq_aSeq_sub_one hn]

/-- Corollary 6.2 (Row-entry count for `((1)^p, a, (1)^q)`): for `n ≥ 1`, the number of row-`n`
column entries `(trackPoint v).2` realized by `v ∈ trackVectorsOnesAOnes n` equals `a_n - 1`. -/
theorem card_row_entries_track_ones_a_ones_eq_aSeq_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ((trackVectorsOnesAOnes n).image (fun v ↦ (trackPoint v).2)).card = aSeq n - 1 := by
  have hinj :
      Set.InjOn (fun v : List ℕ ↦ (trackPoint v).2) (trackVectorsOnesAOnes n : Set (List ℕ)) := by
    intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_coe, mem_trackVectorsOnesAOnes_iff] at hv₁ hv₂
    rcases hv₁ with ⟨hpt₁, p₁, a₁, q₁, ha₁, rfl⟩
    rcases hv₂ with ⟨hpt₂, p₂, a₂, q₂, ha₂, rfl⟩
    have hv₁_valid : List.replicate p₁ 1 ++ [a₁] ++ List.replicate q₁ 1 ≠ [] ∧
        ∀ c ∈ List.replicate p₁ 1 ++ [a₁] ++ List.replicate q₁ 1, 1 ≤ c := by
      refine ⟨by simp, fun c hc ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hc
      rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
    have hv₂_valid : List.replicate p₂ 1 ++ [a₂] ++ List.replicate q₂ 1 ≠ [] ∧
        ∀ c ∈ List.replicate p₂ 1 ++ [a₂] ++ List.replicate q₂ 1, 1 ≤ c := by
      refine ⟨by simp, fun c hc ↦ ?_⟩
      simp only [List.mem_append, List.mem_singleton, List.mem_replicate] at hc
      rcases hc with (⟨_, rfl⟩ | rfl) | ⟨_, rfl⟩ <;> omega
    apply trackPoint_injOn hv₁_valid hv₂_valid
    ext <;> [exact hpt₁.trans hpt₂.symm; exact heq]
  rw [Finset.card_image_of_injOn hinj, card_track_ones_a_ones_eq_aSeq_sub_one hn]

/-- Corollary 6.2 (Direct row-entry equality): for every `n ≥ 1`, the number of row-`n` column
entries realized by track vectors `(a, (1)^p, b)` equals the number realized by
`((1)^p, a, (1)^q)`. -/
theorem card_row_entries_track_a_ones_b_eq_ones_a_ones {n : ℕ} (hn : 1 ≤ n) :
    ((trackVectorsAOnesB n).image (fun v ↦ (trackPoint v).2)).card =
      ((trackVectorsOnesAOnes n).image (fun v ↦ (trackPoint v).2)).card :=
  (card_row_entries_track_a_ones_b_eq_aSeq_sub_one hn).trans
    (card_row_entries_track_ones_a_ones_eq_aSeq_sub_one hn).symm

/-! ### 3. Open Conjectures (Conjecture 1.2 and Conjectures 6.3–6.5) and Example 6.6 -/

/-- Conjecture 1.1 (`\label{conj1}`): `F_n ≥ 3` for all `n > 7`. -/
def coriConjectureOne : Prop :=
  ∀ n : ℕ, 7 < n → 3 ≤ F_rowSum n

/-- Theorem 4.3 (`\label{Thmconj1}`) resolves `coriConjectureOne` in the affirmative. -/
theorem coriConjectureOne_proved : coriConjectureOne :=
  fun _ hn ↦ F_rowSum_ge_three hn

/-- Conjecture 1.2 (`\label{conj2}`): `\lim_{n → ∞} F_n = ∞`. -/
def coriConjectureTwo : Prop :=
  Filter.Tendsto F_rowSum Filter.atTop Filter.atTop

/-- Conjecture 6.3 (`\label{aninf}`, asymptotic part): `\lim_{n → ∞} a_n = ∞`. -/
def conjecture_aSeq_tendsto_atTop : Prop :=
  Filter.Tendsto aSeq Filter.atTop Filter.atTop

/-- Conjecture 6.3 (`\label{aninf}`, logarithmic bound): `⌊log n⌋ - 1 ≤ a_n` for all `n ≥ 1`. -/
def conjecture_aSeq_log_bound : Prop :=
  ∀ n : ℕ, 1 ≤ n → Int.floor (Real.log (n : ℝ)) - 1 ≤ (aSeq n : ℤ)

private lemma real_exp_four_lt_81 : Real.exp (4 : ℝ) < 81 := by
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h0 : (0 : ℝ) ≤ Real.exp 1 := Real.exp_nonneg 1
  have h2 : Real.exp 1 ^ 2 < 3 ^ 2 := by nlinarith
  have h4 : Real.exp 1 ^ 4 < (3 ^ 2) ^ 2 := by
    have h2_0 : (0 : ℝ) ≤ Real.exp 1 ^ 2 := sq_nonneg _
    nlinarith
  have he4 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  linarith

private lemma F_rowSum_ge_three_of_8_to_80 (n : ℕ) (hn8 : 8 ≤ n) (hn80 : n ≤ 80) :
    3 ≤ F_rowSum n := by
  have hrec : ∀ m, 8 ≤ m → m ≤ 80 → 3 ≤ ∑ k ∈ Finset.range (m + 1), FRec m k := by
    decide
  have h := hrec n hn8 hn80
  have hsum : (∑ k ∈ Finset.range (n + 1), FRec n k) = F_rowSum n := by
    rw [F_rowSum_def]
    exact Finset.sum_congr rfl fun k _ ↦ FRec_eq_F n k
  omega

/-- Conjecture 6.3 (`\label{aninf}`): the logarithmic lower bound `⌊log n⌋ - 1 ≤ a_n` implies
both `a_n → ∞` (`conjecture_aSeq_tendsto_atTop`) and Conjecture 1.1 (`coriConjectureOne`). -/
theorem conjecture_aSeq_log_bound_implies_tendsto
    (h : conjecture_aSeq_log_bound) : conjecture_aSeq_tendsto_atTop := by
  rw [conjecture_aSeq_tendsto_atTop, Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp ((b : ℝ) + 1))
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
  have hnN : N ≤ n := le_trans (le_max_left N 1) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog : (b : ℝ) + 1 < Real.log (n : ℝ) := by
    have hexp_lt : Real.exp ((b : ℝ) + 1) < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hnN)
    rw [← Real.log_exp ((b : ℝ) + 1)]
    exact Real.log_lt_log (Real.exp_pos _) hexp_lt
  have hfloor : (b : ℤ) + 1 ≤ Int.floor (Real.log (n : ℝ)) := by
    rw [Int.le_floor]
    exact_mod_cast le_of_lt hlog
  have ha := h n hn1
  omega

/-- Line 696 of `arXiv:2102.02739`: `conjecture_aSeq_log_bound` implies Conjecture 1.1
(`F_n ≥ 3` for all `n > 7`). -/
theorem coriConjectureOne_of_aSeq_log_bound
    (h : conjecture_aSeq_log_bound) : coriConjectureOne := by
  intro n hn7
  by_cases hn81 : 81 ≤ n
  · have hlog : (4 : ℝ) ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp (4 : ℝ) ≤ (n : ℝ) := by
        have h81R : (81 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn81
        linarith [real_exp_four_lt_81]
      rw [← Real.log_exp (4 : ℝ)]
      exact Real.log_le_log (Real.exp_pos 4) hexp
    have hfloor : (4 : ℤ) ≤ Int.floor (Real.log (n : ℝ)) := by
      rw [Int.le_floor]
      exact_mod_cast hlog
    have ha := h n (by omega)
    have hle := aSeq_le_F_rowSum n
    omega
  · exact F_rowSum_ge_three_of_8_to_80 n (by omega) (by omega)

/-- Conjecture 6.4: the number `c_n` of entries in row `n` with breadth `3` tends to `∞`. -/
def conjecture_breadthThree_tendsto_atTop : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦ (@Finset.filter ℕ
      (fun k ↦ ∃ v : List ℕ, v ≠ [] ∧ (∀ c ∈ v, 1 ≤ c) ∧ trackBreadth v = 3 ∧
        trackPoint v = (n, k))
      (fun _ ↦ Classical.propDecidable _) (Finset.range (n + 1))).card)
    Filter.atTop Filter.atTop

/-- Conjecture 6.5: for `i ≥ 1`, the maximal row `r_i` containing an entry created at Step `i`
satisfies `r_{2j+1} = c(j + 1)` (OEIS A061278) and `r_{2(j+1)} = b(j + 1) + c(j + 1)`
(positive terms of OEIS A001571: `2, 9, 35, 132, ...`), with `1` created entry in row `r_{2j+1}`
and `2` created entries in row `r_{2(j+1)}`. -/
def conjecture_maxCreatedRow : Prop :=
  ∀ i : ℕ,
    (∀ j : ℕ, i = 2 * j + 1 →
      let r := (cRec (j + 1)).toNat
      (∃ k ≤ r, isCreatedAtStep i r k) ∧
      (∀ n k, isCreatedAtStep i n k → n ≤ r) ∧
      (@Finset.filter ℕ (fun k ↦ isCreatedAtStep i r k)
        (fun _ ↦ Classical.propDecidable _) (Finset.range (r + 1))).card = 1) ∧
    (∀ j : ℕ, i = 2 * (j + 1) →
      let r := (bRec (j + 1) + cRec (j + 1)).toNat
      (∃ k ≤ r, isCreatedAtStep i r k) ∧
      (∀ n k, isCreatedAtStep i n k → n ≤ r) ∧
      (@Finset.filter ℕ (fun k ↦ isCreatedAtStep i r k)
        (fun _ ↦ Classical.propDecidable _) (Finset.range (r + 1))).card = 2)

/-- Example 6.6: `F_{35, 15} = 1` and `F_{35, 26} = 1`, both created at Step 6. -/
theorem F_35_15_eq_one : F 35 15 = 1 :=
  F_eq_one_of_evalWord (FreeMonoid.ofList [false, true, false, true, false]) (by decide)

theorem F_35_26_eq_one : F 35 26 = 1 :=
  F_eq_one_of_evalWord (FreeMonoid.ofList [true, false, true, false, true]) (by decide)

theorem isCreatedAtStep_6_35_15 : isCreatedAtStep 6 35 15 :=
  isCreatedAtStep_iff_mem_stepChanged.mpr
    ((mem_stepChanged_succ_iff 5 35 15).mpr
      ⟨FreeMonoid.ofList [false, true, false, true, false], rfl, by decide⟩)

theorem isCreatedAtStep_6_35_26 : isCreatedAtStep 6 35 26 :=
  isCreatedAtStep_iff_mem_stepChanged.mpr
    ((mem_stepChanged_succ_iff 5 35 26).mpr
      ⟨FreeMonoid.ofList [true, false, true, false, true], rfl, by decide⟩)

private def stepChangedList : ℕ → List (ℕ × ℕ)
  | 0 => [(0, 0)]
  | i + 1 =>
      ((stepChangedList i).filter (fun ab ↦ 0 < ab.2)).map (fun ab ↦ (ab.1 + ab.2, ab.2)) ++
        (stepChangedList i).map (fun ab ↦ (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2))

private lemma mem_stepChanged_iff_mem_stepChangedList (i : ℕ) (p : ℕ × ℕ) :
    p ∈ stepChanged i ↔ p ∈ stepChangedList i := by
  induction i generalizing p with
  | zero =>
    rw [stepChanged_zero, stepChangedList, Finset.mem_singleton, List.mem_singleton]
  | succ i ih =>
    rw [stepChanged_succ, stepChangedList, Finset.mem_union, List.mem_append,
      Finset.mem_image, Finset.mem_image, List.mem_map, List.mem_map]
    simp only [Finset.mem_filter, List.mem_filter, decide_eq_true_eq, ih]

private lemma stepChangedList_six_all_fst :
    ∀ p ∈ stepChangedList 6, p.1 ≤ 35 := by
  decide

private lemma stepChangedList_six_row_35 :
    ∀ p ∈ stepChangedList 6, p.1 = 35 → p.2 = 15 ∨ p.2 = 26 := by
  decide

/-- Example 6.6 (Maximality): every entry `(n, k)` created at Step 6 has row index `n ≤ 35`. -/
theorem max_row_createdAtStep_6 : ∀ n k, isCreatedAtStep 6 n k → n ≤ 35 := by
  intro n k h
  rw [isCreatedAtStep_iff_mem_stepChanged, mem_stepChanged_iff_mem_stepChangedList] at h
  exact stepChangedList_six_all_fst (n, k) h

/-- Example 6.6 (Exact row-35 support): the entries created at Step 6 in row 35 are precisely
`k = 15` and `k = 26`. -/
theorem createdAtStep_6_row_35_iff (k : ℕ) : isCreatedAtStep 6 35 k ↔ k = 15 ∨ k = 26 := by
  constructor
  · intro hk
    rw [isCreatedAtStep_iff_mem_stepChanged, mem_stepChanged_iff_mem_stepChangedList] at hk
    exact stepChangedList_six_row_35 (35, k) hk rfl
  · rintro (rfl | rfl)
    · exact isCreatedAtStep_6_35_15
    · exact isCreatedAtStep_6_35_26

/-- Example 6.6 (Sequence value): `b(3) + c(3) = 35`. -/
theorem maxCreatedRow_six_eq : bRec 3 + cRec 3 = 35 := by decide

/-- Conjecture 6.5 (`i = 0` base case): at Step 0, `(0, 0)` is the unique created entry and
lies in maximal row `0`. -/
theorem maxCreatedRow_zero :
    (∃ k ≤ 0, isCreatedAtStep 0 0 k) ∧
      (∀ n k, isCreatedAtStep 0 n k → n ≤ 0) ∧
      ((Finset.range 1).filter (fun k ↦ isCreatedAtStep 0 0 k)).card = 1 := by
  refine ⟨⟨0, le_rfl, isCreatedAtStep_iff_mem_stepChanged.mpr (by simp)⟩, ?_, ?_⟩
  · intro n k h
    rw [isCreatedAtStep_iff_mem_stepChanged, stepChanged_zero, Finset.mem_singleton] at h
    have hn : n = 0 := congrArg Prod.fst h
    omega
  · have hfilt : (Finset.range 1).filter (fun k ↦ isCreatedAtStep 0 0 k) = {0} := by
      ext k
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
        isCreatedAtStep_iff_mem_stepChanged, stepChanged_zero, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hk⟩
        exact congrArg Prod.snd hk
      · rintro rfl
        exact ⟨by decide, rfl⟩
    rw [hfilt, Finset.card_singleton]

/-! ### 4. Euler Totient and Wedge-Exclusion Upper Bounds for $F_n$ (Section 7) -/

/-- If `F n k = 1`, then `gcd(k, 2 * n + 1) = 1`. -/
theorem coprime_two_mul_add_one_of_F_eq_one {n k : ℕ} (hF : F n k = 1) :
    Nat.Coprime k (2 * n + 1) := by
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases pos_of_F_pos (by omega : 0 < F n k) with ⟨rfl, rfl⟩ | ⟨hk1, hkn⟩
    · simp
    · rcases Nat.eq_or_lt_of_le hkn with rfl | hkn_lt
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,
          show 2 * k + 1 = k * 2 + 1 by ring, Nat.mul_add_mod_self_left]
        rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
        · simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < k)]; simp
      · have hrec := F_eq_F_sub_mod hkn
        rw [hF] at hrec
        have hih := ih (n - k) (by omega) hrec.symm
        rw [Nat.coprime_iff_gcd_eq_one] at hih ⊢
        rw [Nat.gcd_rec, show 2 * n + 1 = k * 2 + (2 * (n - k) + 1) by omega,
          Nat.mul_add_mod_self_left, ← Nat.gcd_rec]
        have heq : 2 * n - 2 * k + 1 = 2 * (n - k) + 1 := by omega
        rw [Nat.gcd_comm, Nat.gcd_rec]; rw [heq] at hih; exact hih

private lemma F_rowSum_eq_card_filter_eq_one (n : ℕ) :
    F_rowSum n = ((Finset.range (n + 1)).filter (fun k ↦ F n k = 1)).card := by
  rw [F_rowSum_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases F_zero_or_one n k with h | h <;> simp [h]

/-- Totient upper bound: `F_n ≤ φ(2n + 1)`. -/
theorem F_rowSum_le_totient (n : ℕ) :
    F_rowSum n ≤ Nat.totient (2 * n + 1) := by
  have hsub : (Finset.range (n + 1)).filter (fun k ↦ F n k = 1) ⊆
      (Finset.range (2 * n + 1)).filter (Nat.Coprime (2 * n + 1)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk ⊢
    refine ⟨by omega, (coprime_two_mul_add_one_of_F_eq_one hk.2).symm⟩
  rw [F_rowSum_eq_card_filter_eq_one, Nat.totient_eq_card_coprime]
  exact Finset.card_le_card hsub

/-- Lower-triangular row-sum bound: `F_n ≤ n` for every `n ≥ 1`. -/
theorem F_rowSum_le_self {n : ℕ} (hn : 1 ≤ n) : F_rowSum n ≤ n := by
  have hsub : (Finset.range (n + 1)).filter (fun k ↦ F n k = 1) ⊆ Finset.Icc 1 n := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    rcases pos_of_F_pos (by omega : 0 < F n k) with ⟨rfl, _⟩ | ⟨hk1, hkn⟩
    · omega
    · exact ⟨hk1, hkn⟩
  rw [F_rowSum_eq_card_filter_eq_one]
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Combined bound `F_n ≤ min n (φ(2n + 1))` for every `n ≥ 1`. -/
theorem F_rowSum_le_min_self_totient {n : ℕ} (hn : 1 ≤ n) :
    F_rowSum n ≤ min n (Nat.totient (2 * n + 1)) :=
  le_min (F_rowSum_le_self hn) (F_rowSum_le_totient n)

private lemma evalWordReal_mem_wedge (w : FreeMonoid Bool) :
    evalWordReal w (1, 1) ∈ pingPongWedge := by
  induction w using FreeMonoid.inductionOn' with
  | one => exact one_one_mem_pingPongWedge
  | of_mul b u ih =>
    rw [evalWordReal_mul]; cases b
    · rw [evalWordReal_of_false]; exact pingPongX1_subset_wedge (affGReal_mem_pingPongX1 ih).1
    · rw [evalWordReal_of_true]; exact pingPongX2_subset_wedge (affSReal_mem_pingPongX2 ih).1

/-- Section 7 (line 732): every entry `(n, k)` with `n > 1` and `F n k = 1` lies in the
disjoint union `X₁ ∪ X₂` (in both `ℝ × ℝ` and `ℤ × ℤ`). -/
theorem mem_pingPongX1_or_X2_of_F_eq_one {n k : ℕ} (hn : 1 < n) (hF : F n k = 1) :
    ((n : ℝ), (k : ℝ)) ∈ pingPongX1 ∪ pingPongX2 ∧
      ((n : ℤ), (k : ℤ)) ∈ pingPongX1Int ∪ pingPongX2Int := by
  rcases pos_of_F_pos (by omega : 0 < F n k) with ⟨rfl, _⟩ | ⟨hk1, _⟩
  · omega
  · obtain ⟨w, hw⟩ := (F_pos_iff_mem_orbit (by omega) hk1).mp (by omega : 0 < F n k)
    cases w using FreeMonoid.mulCasesOn with
    | one =>
      rw [evalWord_one] at hw
      have : n = 1 := by have h := congrArg Prod.fst hw; dsimp at h; omega
      omega
    | of_mul b u =>
      have hu_mem : evalWordReal u (1, 1) ∈ pingPongWedge := evalWordReal_mem_wedge u
      have hwR : evalWordReal (FreeMonoid.of b * u) (1, 1) = ((n : ℝ), (k : ℝ)) := by
        have := evalWordReal_intCast (FreeMonoid.of b * u) (1, 1)
        rw [hw] at this; simpa using this
      rw [evalWordReal_mul] at hwR
      cases b
      · rw [evalWordReal_of_false] at hwR
        have hx1 : ((n : ℝ), (k : ℝ)) ∈ pingPongX1 :=
          hwR ▸ (affGReal_mem_pingPongX1 hu_mem).1
        exact ⟨Or.inl hx1, Or.inl hx1⟩
      · rw [evalWordReal_of_true] at hwR
        have hx2 : ((n : ℝ), (k : ℝ)) ∈ pingPongX2 :=
          hwR ▸ (affSReal_mem_pingPongX2 hu_mem).1
        exact ⟨Or.inr hx2, Or.inr hx2⟩

/-- Integer wedge-exclusion upper bound: for every `n > 1`,
`F_n ≤ n / 2 + (n - (2 * n + 1) / 3)`. -/
theorem F_rowSum_le_floor_wedge_bound {n : ℕ} (hn : 1 < n) :
    F_rowSum n ≤ n / 2 + (n - (2 * n + 1) / 3) := by
  have hsub : (Finset.range (n + 1)).filter (fun k ↦ F n k = 1) ⊆
      Finset.Icc 1 (n / 2) ∪ Finset.Icc ((2 * n + 1) / 3 + 1) n := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rcases pos_of_F_pos (by omega : 0 < F n k) with ⟨rfl, _⟩ | ⟨hk1, hkn⟩
    · omega
    · rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc]
      rcases (mem_pingPongX1_or_X2_of_F_eq_one hn hk.2).2 with hx1Z | hx2Z
      · rw [mem_pingPongX1Int_iff] at hx1Z
        dsimp at hx1Z
        left; omega
      · rw [mem_pingPongX2Int_iff] at hx2Z
        dsimp at hx2Z
        right; omega
  rw [F_rowSum_eq_card_filter_eq_one]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Nat.card_Icc, Nat.card_Icc]
  omega

/-- Repaired rational wedge-exclusion upper bound (Section 7): for every `n > 1`,
`(F_n : ℚ) ≤ 5 * (n : ℚ) / 6 + 11 / 12`. -/
theorem F_rowSum_le_rat_wedge_bound {n : ℕ} (hn : 1 < n) :
    (F_rowSum n : ℚ) ≤ 5 * (n : ℚ) / 6 + 11 / 12 := by
  have hint := F_rowSum_le_floor_wedge_bound hn
  have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h2 : 2 * n + 1 ≤ 3 * ((2 * n + 1) / 3) + 2 := by omega
  have hnat : 12 * F_rowSum n ≤ 10 * n + 11 := by omega
  have hrat : (12 : ℚ) * (F_rowSum n : ℚ) ≤ 10 * (n : ℚ) + 11 := by exact_mod_cast hnat
  linarith

/-- Repaired combined upper bound (Section 7): for every `n > 1`,
`(F_n : ℚ) ≤ min (5 * (n : ℚ) / 6 + 11 / 12) (φ(2n + 1) : ℚ)`. -/
theorem F_rowSum_le_min_wedge_totient {n : ℕ} (hn : 1 < n) :
    (F_rowSum n : ℚ) ≤ min (5 * (n : ℚ) / 6 + 11 / 12) (Nat.totient (2 * n + 1) : ℚ) :=
  le_min (F_rowSum_le_rat_wedge_bound hn) (by exact_mod_cast F_rowSum_le_totient n)

/-- Sharp rational wedge-exclusion upper bound: for every `n > 1`,
`(F_n : ℚ) ≤ 5 * (n : ℚ) / 6 + 1 / 3` (attained at `n = 2` where `F_2 = 2 = 5 * 2 / 6 + 1 / 3`). -/
theorem F_rowSum_le_sharp_rat_wedge_bound {n : ℕ} (hn : 1 < n) :
    (F_rowSum n : ℚ) ≤ 5 * (n : ℚ) / 6 + 1 / 3 := by
  have hint := F_rowSum_le_floor_wedge_bound hn
  have h1 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have h2 : 2 * n + 1 ≤ 3 * ((2 * n + 1) / 3) + 2 := by omega
  have hnat : 6 * F_rowSum n ≤ 5 * n + 2 := by omega
  have hrat : (6 : ℚ) * (F_rowSum n : ℚ) ≤ 5 * (n : ℚ) + 2 := by exact_mod_cast hnat
  linarith

end Papers.arxiv_2102_02739
