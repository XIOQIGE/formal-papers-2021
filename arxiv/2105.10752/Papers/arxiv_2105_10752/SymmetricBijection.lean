module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianrui Xie, "On Symmetric Invertible
   Binary Pairing Functions", arXiv:2105.10752 (v1, 2021-05-22),
   https://arxiv.org/abs/2105.10752. Original paper copyright (c) 2021 Jianrui Xie, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode; Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Data.Nat.SymmetricPairing
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2105_10752.Defs
public import Papers.arxiv_2105_10752.OrderedSector

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry and Bijectivity of the Positive-Integer Pairing Function `F`

This module formalizes Section 3 of Jianrui Xie, *On Symmetric Invertible Binary Pairing
Functions* (`arXiv:2105.10752v1`, 2021-05-22): the quarter-square pairing formula and symmetry of
`PNat.symmPair`, floor-parity identities, monotonicity along and across antidiagonal slices `S_i`
and `S_O`, injectivity/surjectivity/bijectivity on `S_O`, extension to `S-S_O` and `S_U`, and
verification of the `10 × 10` enumeration table.

## Main declarations

* `Papers.arxiv_2105_10752.symmPairPos_eq_sub_mod`,
  `Papers.arxiv_2105_10752.symmPairPos_eq_rat`,
  `Papers.arxiv_2105_10752.symmPairPos_comm`: explicit pairing formulas and symmetry.
* `Papers.arxiv_2105_10752.lemma1_pred_add`, `Papers.arxiv_2105_10752.lemma1_half_mul`,
  `Papers.arxiv_2105_10752.lemma1_pred_add_rat`,
  `Papers.arxiv_2105_10752.lemma1_half_mul_rat`: parity-floor identities on `ℕ+`.
* `Papers.arxiv_2105_10752.lemma2_diff`, `Papers.arxiv_2105_10752.lemma2_diagSliceNth`,
  `Papers.arxiv_2105_10752.lemma2_diagSlice`,
  `Papers.arxiv_2105_10752.lemma3_boundary_diff`,
  `Papers.arxiv_2105_10752.lemma3_diagSlice_succ`,
  `Papers.arxiv_2105_10752.lemma4_diagSlice_lt`,
  `Papers.arxiv_2105_10752.lemma5_orderedPairSet`,
  `Papers.arxiv_2105_10752.lemma5_orderedPairOrderIso`,
  `Papers.arxiv_2105_10752.isBinaryStrictlyMonotone_symmPairPos`: slice and sector monotonicity.
* `Papers.arxiv_2105_10752.theorem1_injective_on_orderedPairSet`,
  `Papers.arxiv_2105_10752.theorem2_next_step`,
  `Papers.arxiv_2105_10752.theorem2_orderedPairEnum_eq`,
  `Papers.arxiv_2105_10752.theorem2_surjective_on_orderedPairSet`,
  `Papers.arxiv_2105_10752.theorem3_bijective_on_orderedPairSet`,
  `Papers.arxiv_2105_10752.theorem3_eq_symmOrderedEquiv`: bijection on `S_O`.
* `Papers.arxiv_2105_10752.theorem4_symmetric_set_bijective`,
  `Papers.arxiv_2105_10752.theorem4_surjective_on_pairUniv`,
  `Papers.arxiv_2105_10752.theorem4_symmPairPos_max_min`,
  `Papers.arxiv_2105_10752.theorem4_pair_properties`,
  `Papers.arxiv_2105_10752.symmPairPos_fig2_rows`: extension to `S_U` and `10 × 10` table.

## Source correspondence

* `20210522.tex` (`arXiv:2105.10752v1`, Section 3):
  - Eq. (6) & symmetry (`234-239`): `symmPairPos_eq_sub_mod`, `symmPairPos_eq_rat`,
    `symmPairPos_comm`
  - `` (`244-256`): `lemma1_pred_add`, `lemma1_half_mul`, `lemma1_pred_add_rat`,
    `lemma1_half_mul_rat`
  - `` (`259-271`): `lemma2_diff`, `lemma2_diagSliceNth`, `lemma2_diagSlice`
  - `` & Eq. (9) (`274-291`): `lemma3_boundary_diff`, `lemma3_diagSlice_succ`
  - `` (`294-302`): `lemma4_diagSlice_lt`
  - `` (`305-312`): `lemma5_orderedPairSet`, `lemma5_orderedPairOrderIso`,
    `isBinaryStrictlyMonotone_symmPairPos`
  - `` (`317-330`): `theorem1_injective_on_orderedPairSet`
  - `` & Eq. (10) (`333-356`): `theorem2_next_step`,
    `theorem2_orderedPairEnum_eq`, `theorem2_orderedPairEnum_diff`,
    `theorem2_surjective_on_orderedPairSet`
  - `` (`360-362`): `theorem3_bijective_on_orderedPairSet`,
    `theorem3_eq_symmOrderedEquiv`
  - `` (`370-388`): `theorem4_symmetric_set_bijective`,
    `theorem4_surjective_on_pairUniv`, `theorem4_symmPairPos_max_min`, `theorem4_pair_properties`
  - Figure 2 (`390-409`): `symmPairPos_fig2_rows`.

## Formalization Notes

* Section 3, proof of `` (`20210522.tex:382`, `arXiv:2105.10752v1`): prints
  `F(x_2, y_1) = F(max(x_2, y_2), min(x_2, y_2))` with `y_1` instead of `y_2`, a typographical
  error for `F(x_2, y_2) = F(max(x_2, y_2), min(x_2, y_2))`
  (`theorem4_symmPairPos_max_min x₂ y₂`).
-/

public section

namespace Papers.arxiv_2105_10752

open Function

/-! ### Explicit Formula and Symmetry of `PNat.symmPair` -/

/-- Natural-number quarter-square formula for the symmetric pairing function on `ℕ+`:
`(PNat.symmPair m n : ℕ) = ((m + n - 1) ^ 2 - (m + n - 1) % 2) / 4 + min m n`. -/
theorem symmPairPos_eq_sub_mod (m n : ℕ+) :
    (PNat.symmPair m n : ℕ) =
      (((m : ℕ) + n - 1) ^ 2 - ((m : ℕ) + n - 1) % 2) / 4 + min (m : ℕ) n := by
  rw [PNat.coe_symmPair, Nat.quarterSq_eq_sub_mod]

/-- Exact rational formula for `PNat.symmPair`:
`((PNat.symmPair m n : ℕ) : ℚ) = (1 / 4) * ((m + n - 1) ^ 2 - (m + n - 1) % 2) + min m n`. -/
theorem symmPairPos_eq_rat (m n : ℕ+) :
    ((PNat.symmPair m n : ℕ) : ℚ) =
      (1 / 4 : ℚ) * (((m : ℚ) + n - 1) ^ 2 - ((((m : ℕ) + n - 1) % 2 : ℕ) : ℚ)) +
        min ((m : ℕ) : ℚ) n :=
  PNat.cast_symmPair_rat m n

/-- Coordinate symmetry of `PNat.symmPair`: `PNat.symmPair m n = PNat.symmPair n m`. -/
theorem symmPairPos_comm (m n : ℕ+) : PNat.symmPair m n = PNat.symmPair n m :=
  PNat.symmPair_comm m n

private theorem four_mul_symmPairPos (m n : ℕ+) :
    4 * (PNat.symmPair m n : ℕ) =
      ((m : ℕ) + n - 1) ^ 2 - ((m : ℕ) + n - 1) % 2 + 4 * min (m : ℕ) n := by
  rw [PNat.coe_symmPair, mul_add, Nat.four_mul_quarterSq]

/-! ### Parity-Floor Identities on `ℕ+` -/

private theorem floor_rat_div_two (n : ℕ) : ⌊((n : ℕ) : ℚ) / 2⌋ = ((n / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff]
  have h1 : 2 * (n / 2) ≤ n := by omega
  have h2 : n < 2 * (n / 2 + 1) := by omega
  have h1q : (2 : ℚ) * (((n / 2 : ℕ) : ℤ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast h1
  have h2q : (n : ℚ) < (2 : ℚ) * ((((n / 2 : ℕ) : ℤ) : ℚ) + 1) := by exact_mod_cast h2
  constructor <;> linarith

/-- Natural-number identity `x = ((x + 1) / 2) * 2 - x % 2` for every `x : ℕ+`. -/
theorem lemma1_pred_add (x : ℕ+) :
    (x : ℕ) = ((x : ℕ) + 1) / 2 * 2 - (x : ℕ) % 2 := by
  have hx : 1 ≤ (x : ℕ) := x.pos
  omega

/-- Natural-number identity `x = (x / 2) * 2 + x % 2` for every `x : ℕ+`. -/
theorem lemma1_half_mul (x : ℕ+) :
    (x : ℕ) = (x : ℕ) / 2 * 2 + (x : ℕ) % 2 := by
  omega

/-- Rational floor identity `x = ⌊(x + 1) / 2⌋ * 2 - x % 2` for every `x : ℕ+`. -/
theorem lemma1_pred_add_rat (x : ℕ+) :
    ((x : ℕ) : ℚ) =
      ((⌊(((x : ℕ) : ℚ) + 1) / 2⌋ : ℤ) : ℚ) * 2 - (((x : ℕ) % 2 : ℕ) : ℚ) := by
  have hcast : (((x : ℕ) : ℚ) + 1) / 2 = (((((x : ℕ) + 1 : ℕ) : ℚ)) / 2) := by
    push_cast
    ring
  rw [hcast, floor_rat_div_two, Int.cast_natCast]
  have hx : 1 ≤ (x : ℕ) := x.pos
  have hsum : (x : ℕ) + (x : ℕ) % 2 = ((x : ℕ) + 1) / 2 * 2 := by
    have := lemma1_pred_add x
    omega
  have hnat := congrArg (fun n : ℕ ↦ (n : ℚ)) hsum
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hnat
  linarith

/-- Rational floor identity `x = ⌊x / 2⌋ * 2 + x % 2` for every `x : ℕ+`. -/
theorem lemma1_half_mul_rat (x : ℕ+) :
    ((x : ℕ) : ℚ) =
      ((⌊((x : ℕ) : ℚ) / 2⌋ : ℤ) : ℚ) * 2 + (((x : ℕ) % 2 : ℕ) : ℚ) := by
  rw [floor_rat_div_two, Int.cast_natCast]
  have hnat := congrArg (fun n : ℕ ↦ (n : ℚ)) (lemma1_half_mul x)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hnat
  exact hnat

/-! ### Monotonicity Within and Across Antidiagonal Slices -/

private theorem coe_symmPair_of_mem_diagSlice {i : ℕ+} {p : ℕ+ × ℕ+}
    (hp : p ∈ diagSlice i) :
    (PNat.symmPair p.1 p.2 : ℕ) =
      (((i : ℕ) - 1) ^ 2 - ((i : ℕ) - 1) % 2) / 4 + (p.2 : ℕ) := by
  rw [mem_diagSlice] at hp
  have hsum : (p.1 : ℕ) + p.2 = i := by
    simpa [PNat.add_coe] using congrArg (fun k : ℕ+ ↦ (k : ℕ)) hp.1
  have hle : (p.2 : ℕ) ≤ p.1 := (PNat.coe_le_coe _ _).mpr hp.2
  rw [symmPairPos_eq_sub_mod, hsum, min_eq_right hle]

/-- Difference identity along a single antidiagonal slice `diagSlice i`:
`(PNat.symmPair p₂.1 p₂.2 : ℤ) - (PNat.symmPair p₁.1 p₁.2 : ℤ) = (p₂.2 : ℤ) - p₁.2`. -/
theorem lemma2_diff {i : ℕ+} {p₁ p₂ : ℕ+ × ℕ+}
    (hp₁ : p₁ ∈ diagSlice i) (hp₂ : p₂ ∈ diagSlice i) :
    (PNat.symmPair p₂.1 p₂.2 : ℤ) - (PNat.symmPair p₁.1 p₁.2 : ℤ) = (p₂.2 : ℤ) - p₁.2 := by
  have h₁ : ((PNat.symmPair p₁.1 p₁.2 : ℕ) : ℤ) =
      (((((i : ℕ) - 1) ^ 2 - ((i : ℕ) - 1) % 2) / 4 + (p₁.2 : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast coe_symmPair_of_mem_diagSlice hp₁
  have h₂ : ((PNat.symmPair p₂.1 p₂.2 : ℕ) : ℤ) =
      (((((i : ℕ) - 1) ^ 2 - ((i : ℕ) - 1) % 2) / 4 + (p₂.2 : ℕ) : ℕ) : ℤ) := by
    exact_mod_cast coe_symmPair_of_mem_diagSlice hp₂
  push_cast at h₁ h₂
  change ((PNat.symmPair p₂.1 p₂.2 : ℕ) : ℤ) - ((PNat.symmPair p₁.1 p₁.2 : ℕ) : ℤ) =
    ((p₂.2 : ℕ) : ℤ) - ((p₁.2 : ℕ) : ℤ)
  linarith

/-- Strict monotonicity of `PNat.symmPair` along `Lex (diagSlice i)`. -/
theorem lemma2_diagSlice {i : ℕ+} {p₁ p₂ : Lex (diagSlice i)} (hp : p₁ < p₂) :
    PNat.symmPair (ofLex p₁).1.1 (ofLex p₁).1.2 <
      PNat.symmPair (ofLex p₂).1.1 (ofLex p₂).1.2 := by
  have hlt : (ofLex p₁).1.2 < (ofLex p₂).1.2 := (diagSlice_lt_iff p₁ p₂).mp hp
  have hdiff := lemma2_diff (ofLex p₁).2 (ofLex p₂).2
  have hy : ((ofLex p₁).1.2 : ℕ) < (ofLex p₂).1.2 := (PNat.coe_lt_coe _ _).mpr hlt
  have hcoe : ((PNat.symmPair (ofLex p₁).1.1 (ofLex p₁).1.2 : ℕ) : ℤ) <
      ((PNat.symmPair (ofLex p₂).1.1 (ofLex p₂).1.2 : ℕ) : ℤ) := by
    have hyz : ((ofLex p₁).1.2 : ℤ) < (ofLex p₂).1.2 := by exact_mod_cast hy
    linarith
  exact (PNat.coe_lt_coe _ _).mp (Int.ofNat_lt.mp hcoe)

/-- Strict monotonicity of `PNat.symmPair` under 1-based indexing `diagSliceNth i`. -/
theorem lemma2_diagSliceNth {i a b : ℕ+} (ha : (a : ℕ) ≤ (i : ℕ) / 2)
    (hb : (b : ℕ) ≤ (i : ℕ) / 2) (hab : a < b) :
    PNat.symmPair (ofLex (diagSliceNth i a ha)).1.1 (ofLex (diagSliceNth i a ha)).1.2 <
      PNat.symmPair (ofLex (diagSliceNth i b hb)).1.1 (ofLex (diagSliceNth i b hb)).1.2 :=
  lemma2_diagSlice ((diagSliceNth_lt_iff ha hb).mpr hab)

/-- Unit step between the last element of `diagSlice i` and the first element `(i, 1)` of
`diagSlice (i + 1)` when `1 < i`. -/
theorem lemma3_boundary_diff (i : ℕ+) (hi : 1 < i) :
    (PNat.symmPair i 1 : ℕ) =
      (PNat.symmPair (ofLex (diagSliceLast i hi)).1.1
        (ofLex (diagSliceLast i hi)).1.2 : ℕ) + 1 := by
  have hi_coe : 1 < (i : ℕ) := by simpa using (PNat.coe_lt_coe 1 i).mpr hi
  let ipred : ℕ+ := ⟨(i : ℕ) - 1, by omega⟩
  have hl1a : (i : ℕ) = (i : ℕ) / 2 * 2 + (i : ℕ) % 2 := lemma1_half_mul i
  have hl1b : (i : ℕ) - 1 = (i : ℕ) / 2 * 2 - ((i : ℕ) - 1) % 2 := by
    simpa [ipred, Nat.sub_add_cancel (by omega : 1 ≤ (i : ℕ))] using lemma1_pred_add ipred
  have hmod1 : (i : ℕ) % 2 ≤ (i : ℕ) ^ 2 := by
    have hlt : (i : ℕ) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hsq : 4 ≤ (i : ℕ) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hi_coe hi_coe
    omega
  have hmod2 : ((i : ℕ) - 1) % 2 ≤ ((i : ℕ) - 1) ^ 2 := by
    have hlt : ((i : ℕ) - 1) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hsq : 1 ≤ ((i : ℕ) - 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    omega
  have hmod_le : ((i : ℕ) - 1) % 2 ≤ (i : ℕ) / 2 * 2 := by omega
  have h4a : 4 * (PNat.symmPair i 1 : ℕ) = (i : ℕ) ^ 2 - (i : ℕ) % 2 + 4 := by
    have hmin : min (i : ℕ) 1 = 1 := min_eq_right (by omega)
    simpa [PNat.one_coe, hmin, Nat.add_sub_cancel] using four_mul_symmPairPos i 1
  have h4b : 4 * (PNat.symmPair (ofLex (diagSliceLast i hi)).1.1
      (ofLex (diagSliceLast i hi)).1.2 : ℕ) =
      ((i : ℕ) - 1) ^ 2 - ((i : ℕ) - 1) % 2 + 4 * ((i : ℕ) / 2) := by
    rw [coe_diagSliceLast, four_mul_symmPairPos]
    change (((i : ℕ) - (i : ℕ) / 2) + ((i : ℕ) / 2) - 1) ^ 2 -
        (((i : ℕ) - (i : ℕ) / 2) + ((i : ℕ) / 2) - 1) % 2 +
        4 * min ((i : ℕ) - (i : ℕ) / 2) ((i : ℕ) / 2) =
      ((i : ℕ) - 1) ^ 2 - ((i : ℕ) - 1) % 2 + 4 * ((i : ℕ) / 2)
    rw [show (i : ℕ) - (i : ℕ) / 2 + (i : ℕ) / 2 - 1 = (i : ℕ) - 1 by omega,
      min_eq_right (by omega)]
  have hi1 : 1 ≤ (i : ℕ) := by omega
  zify [hmod1] at h4a
  zify [hmod2, hi1] at h4b
  zify at hl1a
  zify [hmod_le, hi1] at hl1b
  have hsq_diff : ((i : ℕ) : ℤ) ^ 2 - (((i : ℕ) : ℤ) - 1) ^ 2 = 2 * ((i : ℕ) : ℤ) - 1 := by
    ring
  have hdiff_z : ((PNat.symmPair i 1 : ℕ) : ℤ) =
      ((PNat.symmPair (ofLex (diagSliceLast i hi)).1.1
        (ofLex (diagSliceLast i hi)).1.2 : ℕ) : ℤ) + 1 := by
    linarith
  exact Int.ofNat.inj hdiff_z

private theorem lt_succ_pnat (i : ℕ+) : i < i + 1 :=
  (PNat.coe_lt_coe _ _).mp (by rw [PNat.add_coe, PNat.one_coe]; omega)

private theorem symmPair_le_diagSliceLast {i : ℕ+} {p : ℕ+ × ℕ+} (hp : p ∈ diagSlice i) :
    PNat.symmPair p.1 p.2 ≤
      PNat.symmPair (ofLex (diagSliceLast i (one_lt_of_mem_diagSlice hp))).1.1
        (ofLex (diagSliceLast i (one_lt_of_mem_diagSlice hp))).1.2 := by
  have hi := one_lt_of_mem_diagSlice hp
  rcases eq_or_lt_of_le (le_diagSliceLast hi (toLex ⟨p, hp⟩)) with heq | hlt
  · exact le_of_eq (congrArg (fun x ↦ PNat.symmPair (ofLex x).1.1 (ofLex x).1.2) heq)
  · exact (lemma2_diagSlice hlt).le

private theorem diagSliceFirst_symmPair_le {i : ℕ+} (hi : 1 < i) {p : ℕ+ × ℕ+}
    (hp : p ∈ diagSlice i) :
    PNat.symmPair (ofLex (diagSliceFirst i hi)).1.1
        (ofLex (diagSliceFirst i hi)).1.2 ≤ PNat.symmPair p.1 p.2 := by
  rcases eq_or_lt_of_le (diagSliceFirst_le hi (toLex ⟨p, hp⟩)) with heq | hlt
  · exact le_of_eq (congrArg (fun x ↦ PNat.symmPair (ofLex x).1.1 (ofLex x).1.2) heq)
  · exact (lemma2_diagSlice hlt).le

private theorem coe_diagSliceFirst_eq {i : ℕ+} (hi : 1 < i) :
    (ofLex (diagSliceFirst (i + 1) (lt_trans hi (lt_succ_pnat i)))).1 = (i, 1) := by
  rw [coe_diagSliceFirst]
  apply Prod.ext <;> apply PNat.eq
  · change ((i + 1 : ℕ+) : ℕ) - 1 = (i : ℕ)
    rw [PNat.add_coe, PNat.one_coe]
    omega
  · rfl

/-- Strict monotonicity of `PNat.symmPair` from any pair in `diagSlice i` to any pair in the
next antidiagonal slice `diagSlice (i + 1)`. -/
theorem lemma3_diagSlice_succ {i : ℕ+} {p₁ p₂ : ℕ+ × ℕ+}
    (hp₁ : p₁ ∈ diagSlice i) (hp₂ : p₂ ∈ diagSlice (i + 1)) :
    PNat.symmPair p₁.1 p₁.2 < PNat.symmPair p₂.1 p₂.2 := by
  have hi : 1 < i := one_lt_of_mem_diagSlice hp₁
  have hi1 : 1 < i + 1 := lt_trans hi (lt_succ_pnat i)
  have hp₁_le := symmPair_le_diagSliceLast hp₁
  have hmid :
      PNat.symmPair (ofLex (diagSliceLast i hi)).1.1
          (ofLex (diagSliceLast i hi)).1.2 < PNat.symmPair i 1 := by
    have hbd := lemma3_boundary_diff i hi
    exact (PNat.coe_lt_coe _ _).mp (by omega)
  have hfirst_le := diagSliceFirst_symmPair_le hi1 hp₂
  rw [coe_diagSliceFirst_eq hi] at hfirst_le
  exact lt_of_le_of_lt hp₁_le (lt_of_lt_of_le hmid hfirst_le)

/-- Strict monotonicity of `PNat.symmPair` across any pair of slices `diagSlice i` and
`diagSlice j` with `i < j`. -/
theorem lemma4_diagSlice_lt {i j : ℕ+} {p₁ p₂ : ℕ+ × ℕ+}
    (hp₁ : p₁ ∈ diagSlice i) (hp₂ : p₂ ∈ diagSlice j) (hij : i < j) :
    PNat.symmPair p₁.1 p₁.2 < PNat.symmPair p₂.1 p₂.2 := by
  have hi : 1 < i := one_lt_of_mem_diagSlice hp₁
  have hstep : ∀ d (k : ℕ+), (k : ℕ) = (i : ℕ) + 1 + d →
      ∀ {q : ℕ+ × ℕ+}, q ∈ diagSlice k →
        PNat.symmPair (ofLex (diagSliceLast i hi)).1.1
          (ofLex (diagSliceLast i hi)).1.2 < PNat.symmPair q.1 q.2 := by
    intro d
    induction d with
    | zero =>
      intro k hk q hq
      have hkeq : k = i + 1 := PNat.eq (by rw [PNat.add_coe, PNat.one_coe]; omega)
      rw [hkeq] at hq
      exact lemma3_diagSlice_succ (ofLex (diagSliceLast i hi)).2 hq
    | succ d ih =>
      intro k hk q hq
      let kprev : ℕ+ := ⟨(i : ℕ) + 1 + d, by omega⟩
      have hi_lt : 1 < kprev := (PNat.coe_lt_coe 1 kprev).mp (by
        have := (PNat.coe_lt_coe 1 i).mpr hi; change 1 < (i : ℕ) + 1 + d; omega)
      have hmid := ih kprev rfl (ofLex (diagSliceFirst kprev hi_lt)).2
      have hkeq : k = kprev + 1 := PNat.eq (by
        rw [PNat.add_coe, PNat.one_coe]; change (k : ℕ) = (i : ℕ) + 1 + d + 1; omega)
      rw [hkeq] at hq
      exact lt_trans hmid (lemma3_diagSlice_succ (ofLex (diagSliceFirst kprev hi_lt)).2 hq)
  have hij_coe : (i : ℕ) < j := (PNat.coe_lt_coe i j).mpr hij
  have hj : 1 < j := lt_trans hi hij
  have hbound := hstep ((j : ℕ) - ((i : ℕ) + 1)) j (by omega) (ofLex (diagSliceFirst j hj)).2
  exact lt_of_le_of_lt (symmPair_le_diagSliceLast hp₁)
    (lt_of_lt_of_le hbound (diagSliceFirst_symmPair_le hj hp₂))

/-- Strict monotonicity of `PNat.symmPair` along `Lex orderedPairSet`. -/
theorem lemma5_orderedPairSet {p₁ p₂ : Lex orderedPairSet} (hp : p₁ < p₂) :
    PNat.symmPair (ofLex p₁).1.1 (ofLex p₁).1.2 <
      PNat.symmPair (ofLex p₂).1.1 (ofLex p₂).1.2 := by
  have hp' := (orderedPairSet_lt_iff p₁ p₂).mp hp
  have hmem₁ : (ofLex p₁).1 ∈ diagSlice ((ofLex p₁).1.1 + (ofLex p₁).1.2) :=
    mem_orderedPairSet_iff_mem_diagSlice.mp (ofLex p₁).2
  have hmem₂ : (ofLex p₂).1 ∈ diagSlice ((ofLex p₂).1.1 + (ofLex p₂).1.2) :=
    mem_orderedPairSet_iff_mem_diagSlice.mp (ofLex p₂).2
  rcases hp' with hsum | ⟨hsum, hy⟩
  · exact lemma4_diagSlice_lt hmem₁ hmem₂ hsum
  · have hmem₂' : (ofLex p₂).1 ∈ diagSlice ((ofLex p₁).1.1 + (ofLex p₁).1.2) := by
      rw [hsum]
      exact hmem₂
    exact lemma2_diagSlice (p₁ := toLex ⟨(ofLex p₁).1, hmem₁⟩)
      (p₂ := toLex ⟨(ofLex p₂).1, hmem₂'⟩) hy

/-- Strict monotonicity of `PNat.symmPair` along the canonical 1-based order isomorphism
`orderedPairOrderIso : ℕ+ ≃o Lex orderedPairSet`. -/
theorem lemma5_orderedPairOrderIso {a b : ℕ+} (hab : a < b) :
    PNat.symmPair (ofLex (orderedPairOrderIso a)).1.1
        (ofLex (orderedPairOrderIso a)).1.2 <
      PNat.symmPair (ofLex (orderedPairOrderIso b)).1.1
        (ofLex (orderedPairOrderIso b)).1.2 :=
  lemma5_orderedPairSet (orderedPairOrderIso.strictMono hab)

/-- `PNat.symmPair` is binary strictly monotone on the ordered sector `orderedPairSet`. -/
theorem isBinaryStrictlyMonotone_symmPairPos :
    IsBinaryStrictlyMonotone orderedPairSet PNat.symmPair :=
  (isBinaryStrictlyMonotone_def orderedPairSet PNat.symmPair).mpr
    (Or.inl fun _ _ hp ↦ lemma5_orderedPairSet hp)

/-! ### Injectivity, Surjectivity, and Bijectivity on `S_O` and `S_U` -/

private theorem injective_of_isBinaryStrictlyMonotone {β : Type*} [LinearOrder β]
    {D : Set (ℕ+ × ℕ+)} [LinearOrder (Lex D)] {F : ℕ+ → ℕ+ → β}
    (hF : IsBinaryStrictlyMonotone D F) :
    Injective (fun p : D ↦ F p.1.1 p.1.2) := by
  intro p₁ p₂ hfeq
  by_contra hne
  have hlt : toLex p₁ ≠ toLex p₂ := fun h ↦ hne (toLex.injective h)
  rcases (isBinaryStrictlyMonotone_def D F).mp hF with hinc | hdec
  · rcases lt_or_gt_of_ne hlt with hp | hp
    · exact (hinc hp).ne hfeq
    · exact (hinc hp).ne' hfeq
  · rcases lt_or_gt_of_ne hlt with hp | hp
    · exact (hdec hp).ne' hfeq
    · exact (hdec hp).ne hfeq

/-- `PNat.symmPair` is injective on the ordered sector `orderedPairSet`. -/
theorem theorem1_injective_on_orderedPairSet :
    Injective (fun p : orderedPairSet ↦ PNat.symmPair p.1.1 p.1.2) :=
  injective_of_isBinaryStrictlyMonotone isBinaryStrictlyMonotone_symmPairPos

/-- Unit-step progression of `PNat.symmPair` under the successor step `orderedPairNext` on
`Lex orderedPairSet`. -/
theorem theorem2_next_step (p : Lex orderedPairSet) :
    PNat.symmPair (ofLex (orderedPairNext p)).1.1 (ofLex (orderedPairNext p)).1.2 =
      PNat.symmPair (ofLex p).1.1 (ofLex p).1.2 + 1 := by
  let i : ℕ+ := (ofLex p).1.1 + (ofLex p).1.2
  by_cases h : ((ofLex p).1.2 : ℕ) + 2 ≤ (ofLex p).1.1
  · let q := orderedPairNext p
    have hq := orderedPairNext_of_le h
    have hq_fst : ((ofLex q).1.1 : ℕ) = ((ofLex p).1.1 : ℕ) - 1 := by
      simpa using congrArg (fun x : Lex orderedPairSet ↦ ((ofLex x).1.1 : ℕ)) hq
    have hq_snd : ((ofLex q).1.2 : ℕ) = ((ofLex p).1.2 : ℕ) + 1 := by
      simpa using congrArg (fun x : Lex orderedPairSet ↦ ((ofLex x).1.2 : ℕ)) hq
    have hq_sum : (ofLex q).1.1 + (ofLex q).1.2 = i :=
      PNat.eq (by rw [PNat.add_coe, hq_fst, hq_snd, PNat.add_coe]; omega)
    have hq_mem : (ofLex q).1 ∈ diagSlice i :=
      hq_sum ▸ mem_orderedPairSet_iff_mem_diagSlice.mp (ofLex q).2
    have hdiff := lemma2_diff (mem_orderedPairSet_iff_mem_diagSlice.mp (ofLex p).2) hq_mem
    have hq_snd_z : (((ofLex q).1.2 : ℕ) : ℤ) = (((ofLex p).1.2 : ℕ) : ℤ) + 1 := by
      exact_mod_cast hq_snd
    have hcoe : (PNat.symmPair (ofLex q).1.1 (ofLex q).1.2 : ℕ) =
        (PNat.symmPair (ofLex p).1.1 (ofLex p).1.2 : ℕ) + 1 := by
      change ((PNat.symmPair (ofLex q).1.1 (ofLex q).1.2 : ℕ) : ℤ) -
          ((PNat.symmPair (ofLex p).1.1 (ofLex p).1.2 : ℕ) : ℤ) =
          (((ofLex q).1.2 : ℕ) : ℤ) - (((ofLex p).1.2 : ℕ) : ℤ) at hdiff
      omega
    exact PNat.eq (by rw [PNat.add_coe, PNat.one_coe]; exact hcoe)
  · have hle : ((ofLex p).1.2 : ℕ) ≤ (ofLex p).1.1 := (PNat.coe_le_coe _ _).mp (ofLex p).2
    have hi : 1 < i := (PNat.coe_lt_coe 1 i).mp (by
      have hx := (ofLex p).1.1.pos; have hy := (ofLex p).1.2.pos
      change 1 < ((ofLex p).1.1 : ℕ) + (ofLex p).1.2; omega)
    have hp_last : (ofLex p).1 = (ofLex (diagSliceLast i hi)).1 := by
      rw [coe_diagSliceLast]
      apply Prod.ext <;> apply PNat.eq
      · change ((ofLex p).1.1 : ℕ) =
          ((ofLex p).1.1 : ℕ) + (ofLex p).1.2 - (((ofLex p).1.1 : ℕ) + (ofLex p).1.2) / 2
        omega
      · change ((ofLex p).1.2 : ℕ) = (((ofLex p).1.1 : ℕ) + (ofLex p).1.2) / 2
        omega
    have hq : (ofLex (orderedPairNext p)).1 = (i, 1) := by rw [orderedPairNext_of_not_le h]; rfl
    apply PNat.eq
    rw [hq, hp_last, PNat.add_coe, PNat.one_coe]
    exact lemma3_boundary_diff i hi

/-- Explicit identity `PNat.symmPair (orderedPairEnum k).1 (orderedPairEnum k).2 = k` for every
`k : ℕ+`. -/
theorem theorem2_orderedPairEnum_eq (k : ℕ+) :
    PNat.symmPair (ofLex (orderedPairEnum k)).1.1
      (ofLex (orderedPairEnum k)).1.2 = k := by
  have hnat : ∀ n (m : ℕ+), (m : ℕ) = n + 1 →
      PNat.symmPair (ofLex (orderedPairEnum m)).1.1
        (ofLex (orderedPairEnum m)).1.2 = m := by
    intro n
    induction n with
    | zero =>
      intro m hm
      have hm1 : m = 1 := PNat.eq hm
      subst hm1
      rw [orderedPairEnum_one]
      exact PNat.symmPair_one_one
    | succ n ih =>
      intro m hm
      let m₀ : ℕ+ := ⟨n + 1, Nat.succ_pos _⟩
      have hm_eq : m = m₀ + 1 := PNat.eq (by rw [PNat.add_coe, PNat.one_coe]; exact hm)
      subst hm_eq
      rw [orderedPairEnum_succ, theorem2_next_step, ih m₀ rfl]
  exact hnat ((k : ℕ) - 1) k (by have hk := k.pos; omega)

/-- Index-difference identity along the canonical enumeration of `S_O`:
`F(S_O(m)) - F(S_O(n)) = m - n`. -/
theorem theorem2_orderedPairEnum_diff (m n : ℕ+) :
    (PNat.symmPair (ofLex (orderedPairEnum m)).1.1
        (ofLex (orderedPairEnum m)).1.2 : ℤ) -
      (PNat.symmPair (ofLex (orderedPairEnum n)).1.1
        (ofLex (orderedPairEnum n)).1.2 : ℤ) = (m : ℤ) - n := by
  rw [theorem2_orderedPairEnum_eq m, theorem2_orderedPairEnum_eq n]

/-- `PNat.symmPair` is surjective on the ordered sector `orderedPairSet`. -/
theorem theorem2_surjective_on_orderedPairSet :
    Surjective (fun p : orderedPairSet ↦ PNat.symmPair p.1.1 p.1.2) := by
  intro k
  exact ⟨ofLex (orderedPairEnum k), theorem2_orderedPairEnum_eq k⟩

/-- `PNat.symmPair` is a bijection from `orderedPairSet` onto `ℕ+`. -/
theorem theorem3_bijective_on_orderedPairSet :
    Bijective (fun p : orderedPairSet ↦ PNat.symmPair p.1.1 p.1.2) :=
  ⟨theorem1_injective_on_orderedPairSet, theorem2_surjective_on_orderedPairSet⟩

/-- Agreement of the paper's pairing map on `orderedPairSet` with the canonical equivalence
`PNat.symmOrderedEquiv`. -/
theorem theorem3_eq_symmOrderedEquiv (p : orderedPairSet) :
    PNat.symmPair p.1.1 p.1.2 = PNat.symmOrderedEquiv ⟨p.1, p.2⟩ :=
  (PNat.symmOrderedEquiv_apply ⟨p.1, p.2⟩).symm

/-- `PNat.symmPair` is a bijection from the transposed sector `symmetricSet orderedPairSet` onto
`ℕ+`. -/
theorem theorem4_symmetric_set_bijective :
    Bijective (fun p : symmetricSet orderedPairSet ↦ PNat.symmPair p.1.1 p.1.2) := by
  have hcomp : ∀ p : orderedPairSet,
      PNat.symmPair (orderedPairSwapEquiv p).1.1 (orderedPairSwapEquiv p).1.2 =
        PNat.symmPair p.1.1 p.1.2 := by
    intro p
    have h1 : (orderedPairSwapEquiv p).1.1 = p.1.2 :=
      congrArg Prod.fst (coe_orderedPairSwapEquiv_apply p)
    have h2 : (orderedPairSwapEquiv p).1.2 = p.1.1 :=
      congrArg Prod.snd (coe_orderedPairSwapEquiv_apply p)
    rw [h1, h2, symmPairPos_comm]
  constructor
  · intro q₁ q₂ hq
    apply orderedPairSwapEquiv.symm.injective
    apply theorem1_injective_on_orderedPairSet
    dsimp
    have hq₁ := hcomp (orderedPairSwapEquiv.symm q₁)
    have hq₂ := hcomp (orderedPairSwapEquiv.symm q₂)
    rw [orderedPairSwapEquiv.apply_symm_apply] at hq₁ hq₂
    rw [← hq₁, ← hq₂]
    exact hq
  · intro c
    obtain ⟨p, hp⟩ := theorem2_surjective_on_orderedPairSet c
    exact ⟨orderedPairSwapEquiv p, (hcomp p).trans hp⟩

/-- `PNat.symmPair` is surjective on the positive-pair universe `pairUniv`. -/
theorem theorem4_surjective_on_pairUniv :
    Surjective (fun p : pairUniv ↦ PNat.symmPair p.1.1 p.1.2) := by
  intro k
  obtain ⟨p, hp⟩ := theorem2_surjective_on_orderedPairSet k
  have hmem : p.1 ∈ pairUniv := by
    rw [← orderedPairSet_union_symmetricSet]
    exact Set.mem_union_left _ p.2
  exact ⟨⟨p.1, hmem⟩, hp⟩

/-- Ordered reduction `PNat.symmPair x y = PNat.symmPair (max x y) (min x y)`. -/
theorem theorem4_symmPairPos_max_min (x y : ℕ+) :
    PNat.symmPair x y = PNat.symmPair (max x y) (min x y) := by
  rcases le_total y x with h | h
  · rw [max_eq_left h, min_eq_right h]
  · rw [max_eq_right h, min_eq_left h, symmPairPos_comm]

/-- Symmetry and non-collision dichotomy of `PNat.symmPair` on distinct positive integer pairs
`(x₁, y₁) ≠ (x₂, y₂)`: values coincide when `(x₁, y₁) = (y₂, x₂)` and differ otherwise. -/
theorem theorem4_pair_properties {x₁ y₁ x₂ y₂ : ℕ+} (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    ((x₁, y₁) = (y₂, x₂) → PNat.symmPair x₁ y₁ = PNat.symmPair x₂ y₂) ∧
      ((x₁, y₁) ≠ (y₂, x₂) → PNat.symmPair x₁ y₁ ≠ PNat.symmPair x₂ y₂) := by
  constructor
  · intro heq
    rcases Prod.ext_iff.mp heq with ⟨hx, hy⟩
    dsimp at hx hy
    rw [hx, hy, symmPairPos_comm]
  · intro hswap heq
    let p₁ : orderedPairSet := ⟨(max x₁ y₁, min x₁ y₁), mem_orderedPairSet.mpr min_le_max⟩
    let p₂ : orderedPairSet := ⟨(max x₂ y₂, min x₂ y₂), mem_orderedPairSet.mpr min_le_max⟩
    have hp_ne : p₁ ≠ p₂ := by
      intro hp
      have hpair : (max x₁ y₁, min x₁ y₁) = (max x₂ y₂, min x₂ y₂) := congrArg Subtype.val hp
      rcases Prod.ext_iff.mp hpair with ⟨hmax, hmin⟩
      dsimp at hmax hmin
      rcases le_total y₁ x₁ with h₁ | h₁ <;> rcases le_total y₂ x₂ with h₂ | h₂
      · rw [max_eq_left h₁, max_eq_left h₂] at hmax
        rw [min_eq_right h₁, min_eq_right h₂] at hmin; exact hne (Prod.ext hmax hmin)
      · rw [max_eq_left h₁, max_eq_right h₂] at hmax
        rw [min_eq_right h₁, min_eq_left h₂] at hmin; exact hswap (Prod.ext hmax hmin)
      · rw [max_eq_right h₁, max_eq_left h₂] at hmax
        rw [min_eq_left h₁, min_eq_right h₂] at hmin; exact hswap (Prod.ext hmin hmax)
      · rw [max_eq_right h₁, max_eq_right h₂] at hmax
        rw [min_eq_left h₁, min_eq_left h₂] at hmin; exact hne (Prod.ext hmin hmax)
    have hval : PNat.symmPair p₁.1.1 p₁.1.2 = PNat.symmPair p₂.1.1 p₂.1.2 := by
      calc
        PNat.symmPair p₁.1.1 p₁.1.2 = PNat.symmPair x₁ y₁ :=
          (theorem4_symmPairPos_max_min x₁ y₁).symm
        _ = PNat.symmPair x₂ y₂ := heq
        _ = PNat.symmPair p₂.1.1 p₂.1.2 := theorem4_symmPairPos_max_min x₂ y₂
    exact hp_ne (theorem1_injective_on_orderedPairSet hval)

/-! ### Partial Enumeration Table -/

/-- Verification of the `10 × 10` enumeration table of `PNat.symmPair m n` for
`1 ≤ m, n ≤ 10`. -/
theorem symmPairPos_fig2_rows :
    (List.range 10).map (fun m ↦
      (List.range 10).map (fun n ↦
        (PNat.symmPair ⟨m + 1, Nat.succ_pos _⟩ ⟨n + 1, Nat.succ_pos _⟩ : ℕ))) =
      [ [ 1,  2,  3,  5,  7, 10, 13, 17, 21,  26],
        [ 2,  4,  6,  8, 11, 14, 18, 22, 27,  32],
        [ 3,  6,  9, 12, 15, 19, 23, 28, 33,  39],
        [ 5,  8, 12, 16, 20, 24, 29, 34, 40,  46],
        [ 7, 11, 15, 20, 25, 30, 35, 41, 47,  54],
        [10, 14, 19, 24, 30, 36, 42, 48, 55,  62],
        [13, 18, 23, 29, 35, 42, 49, 56, 63,  71],
        [17, 22, 28, 34, 41, 48, 56, 64, 72,  80],
        [21, 27, 33, 40, 47, 55, 63, 72, 81,  90],
        [26, 32, 39, 46, 54, 62, 71, 80, 90, 100] ] := by
  have hcell (m n : ℕ) :
      (PNat.symmPair (⟨m + 1, Nat.succ_pos _⟩ : ℕ+) (⟨n + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ) =
        (m + n + 1) ^ 2 / 4 + min (m + 1) (n + 1) := by
    refine (PNat.coe_symmPair _ _).trans ?_
    rw [Nat.quarterSq_def]
    change (m + 1 + (n + 1) - 1) ^ 2 / 4 + min (m + 1) (n + 1) =
      (m + n + 1) ^ 2 / 4 + min (m + 1) (n + 1)
    rw [show m + 1 + (n + 1) - 1 = m + n + 1 by omega]
  refine Eq.trans (List.map_congr_left fun m _ ↦ List.map_congr_left fun n _ ↦ hcell m n) ?_
  decide

end Papers.arxiv_2105_10752
