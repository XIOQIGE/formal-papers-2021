module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahbaz Ali, Raúl M. Falcón, Muhammad
   Khalid Mahmood, "Local fractional metric dimension of rotationally symmetric planar graphs
   arisen from planar chorded cycles", arXiv:2105.07808 (v1), https://arxiv.org/abs/2105.07808.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07808.Preliminaries
public import Papers.arxiv_2105_07808.PeriodicStrip
public import Papers.arxiv_2105_07808.Coalescence
public import Papers.arxiv_2105_07808.StripRepresentations
public import Papers.arxiv_2105_07808.ChordedCycles
public import Papers.arxiv_2105_07808.HexagonalStrip
public import Papers.arxiv_2105_07808.HexagonalAffine
public import Papers.arxiv_2105_07808.HexagonalLinear
public import Papers.arxiv_2105_07808.HexagonalBounded

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hexagonal Rotationally Symmetric Planar Graphs: Cases $H_7, H_8, H_{15}$ and Unified Asymptotics

Formalizes the remaining cases $H_7, H_8, H_{15}$ of Section 4.2, the unified Proposition 4.4
and Theorem 4.5 statements across all $17$ hexagonal chorded cycles, and the ``
asymptotic upper bounds of Shahbaz Ali, Raúl M. Falcón, and Muhammad Khalid Mahmood, *"Local
fractional metric dimension of rotationally symmetric planar graphs arisen from planar chorded
cycles"*, `arXiv:2105.07808v1`, in Lean with standard Lean axioms.

## Main declarations

* **Cases $H_7, H_8, H_{15}$**: `hexTableH7`, `hexTableH8`, `hexTableH15`, `unrolledDistHex7`,
  `unrolledDistHex8`, `unrolledDistHex15`, `unrolledStripGraph_dist_hex7`,
  `unrolledStripGraph_dist_hex8`, `unrolledStripGraph_dist_hex15`,
  `minLocalResolvingCard_rotSymm_hex7`, `localFracMetricDim_rotSymm_hex7_le`,
  `minLocalResolvingCard_rotSymm_hex8`, `localFracMetricDim_rotSymm_hex8_le`,
  `minLocalResolvingCard_rotSymm_hex15`, `localFracMetricDim_rotSymm_hex15_le`.
* **Unified Section 4.2 results**: `minLocalResolvingCard_rotSymm_hex`,
  `localFracMetricDim_rotSymm_hex_le`, `localFracMetricDim_rotSymm_hex`.
* **Table `` asymptotic bounds**: `localFracMetricDim_rotSymm_hex_const_one`,
  `localFracMetricDim_rotSymm_hex_bounded_le_two`,
  `localFracMetricDim_rotSymm_hex_upperBound_tendsto_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.07808v1`), Section 4.2
(cases $H_7, H_8, H_{15}$ and unified formulas), Section 5, and Appendix ``:
* ``(5)--(7) and unified ``: `minLocalResolvingCard_rotSymm_hex7`,
  `minLocalResolvingCard_rotSymm_hex8`, `minLocalResolvingCard_rotSymm_hex15`,
  `minLocalResolvingCard_rotSymm_hex`.
* ``(6)--(8) and unified ``: `localFracMetricDim_rotSymm_hex7_le`,
  `localFracMetricDim_rotSymm_hex8_le`, `localFracMetricDim_rotSymm_hex15_le`,
  `localFracMetricDim_rotSymm_hex_le`, `localFracMetricDim_rotSymm_hex`.
* ``: asymptotic `= 1` and `~ 2` upper-bound corollaries.

## Formalization Notes

* In `main.tex` line 411, the introductory sentence before `` refers to "$H_1$ to $H_6$",
  whereas `` gives bounds for all $H_1$ through $H_{17}$.
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Cases $H_7, H_8, H_{15}$ -/

section CasesH7H8H15

/-- Piecewise-affine unrolled distance table for $H_7$. -/
@[expose] def hexTableH7 : HexAffineTable :=
  ⟨1,
   #v[#v[1, 2, 2, 1], #v[1, 2, 2, 1], #v[0, 1, 1, 0], #v[0, 1, 1, 0]],
   #v[#v[1, 1, 0, 0], #v[2, 2, 1, 1], #v[2, 2, 1, 1], #v[1, 1, 0, 0]],
   #v[#v[#v[3, 2, 0, 2, 3], #v[4, 3, 3, 3, 3], #v[4, 3, 2, 2, 2], #v[3, 2, 1, 1, 2]],
      #v[#v[3, 3, 3, 3, 4], #v[4, 2, 0, 2, 4], #v[4, 3, 1, 1, 3], #v[3, 2, 2, 2, 3]],
      #v[#v[2, 2, 2, 3, 4], #v[3, 1, 1, 3, 4], #v[3, 2, 0, 2, 3], #v[2, 1, 1, 2, 3]],
      #v[#v[2, 1, 1, 2, 3], #v[3, 2, 2, 2, 3], #v[3, 2, 1, 1, 2], #v[2, 1, 0, 1, 2]]]⟩

/-- Piecewise-affine unrolled distance table for $H_8$. -/
@[expose] def hexTableH8 : HexAffineTable :=
  ⟨1,
   #v[#v[1, 2, 2, 1], #v[1, 2, 2, 1], #v[1, 2, 2, 1], #v[0, 1, 1, 0]],
   #v[#v[1, 1, 1, 0], #v[2, 2, 2, 1], #v[2, 2, 2, 1], #v[1, 1, 1, 0]],
   #v[#v[#v[3, 2, 0, 2, 3], #v[4, 3, 2, 2, 3], #v[4, 3, 2, 2, 3], #v[3, 2, 1, 1, 2]],
      #v[#v[3, 2, 2, 3, 4], #v[4, 2, 0, 2, 4], #v[4, 3, 1, 1, 3], #v[3, 2, 1, 2, 3]],
      #v[#v[3, 2, 2, 3, 4], #v[3, 1, 1, 3, 4], #v[4, 2, 0, 2, 4], #v[3, 2, 1, 2, 3]],
      #v[#v[2, 1, 1, 2, 3], #v[3, 2, 1, 2, 3], #v[3, 2, 1, 2, 3], #v[2, 1, 0, 1, 2]]]⟩

/-- Piecewise-affine unrolled distance table for $H_{15}$. -/
@[expose] def hexTableH15 : HexAffineTable :=
  ⟨1,
   #v[#v[1, 2, 2, 1], #v[1, 1, 1, 1], #v[0, 0, 0, 0], #v[0, 1, 1, 0]],
   #v[#v[1, 1, 0, 0], #v[2, 1, 0, 1], #v[2, 1, 0, 1], #v[1, 1, 0, 0]],
   #v[#v[#v[3, 2, 0, 2, 3], #v[4, 3, 3, 3, 3], #v[4, 3, 2, 2, 2], #v[3, 2, 1, 1, 2]],
      #v[#v[3, 3, 3, 3, 4], #v[3, 2, 0, 2, 3], #v[3, 2, 1, 1, 2], #v[3, 2, 2, 2, 3]],
      #v[#v[2, 2, 2, 3, 4], #v[2, 1, 1, 2, 3], #v[2, 1, 0, 1, 2], #v[2, 1, 1, 2, 3]],
      #v[#v[2, 1, 1, 2, 3], #v[3, 2, 2, 2, 3], #v[3, 2, 1, 1, 2], #v[2, 1, 0, 1, 2]]]⟩

private lemma hexTableH7_valid : isValidFor hexTableH7 (hexChordedCycle 6) = true := by decide
private lemma hexTableH8_valid : isValidFor hexTableH8 (hexChordedCycle 7) = true := by decide
private lemma hexTableH15_valid : isValidFor hexTableH15 (hexChordedCycle 14) = true := by decide

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_7$. -/
@[expose] def unrolledDistHex7 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => if z = 0 then 0 else az + 1
  | 0, 1 => if z = 0 ∨ z = 1 then 3 else if 0 ≤ z then az + 1 else az + 2
  | 0, 2 => if z = 0 ∨ z = 1 then 2 else if 0 ≤ z then az else az + 2
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 1, 0 => if z = -1 ∨ z = 0 then 3 else if 0 ≤ z then az + 2 else az + 1
  | 1, 1 => if z = 0 then 0 else if az = 1 then 2 else az + 2
  | 1, 2 => if z = 1 then 1 else if 0 ≤ z then az + 1 else az + 2
  | 1, 3 => if z = 0 then 2 else az + 1
  | 2, 0 => if z = -1 then 2 else if 0 ≤ z then az + 2 else az
  | 2, 1 => if z = -1 ∨ z = 0 then 1 else if 0 ≤ z then az + 2 else az + 1
  | 2, 2 => if z = 0 then 0 else az + 1
  | 2, 3 => if 0 ≤ z then az + 1 else az
  | 3, 0 => if 0 ≤ z then az + 1 else az
  | 3, 1 => if z = 0 then 2 else az + 1
  | 3, 2 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | _, _ => az

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_8$. -/
@[expose] def unrolledDistHex8 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => if z = 0 then 0 else az + 1
  | 0, 1 => if z = 0 then 2 else if 0 ≤ z then az + 1 else az + 2
  | 0, 2 => if z = 0 then 2 else if 0 ≤ z then az + 1 else az + 2
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 1, 0 => if 0 ≤ z then az + 2 else az + 1
  | 1, 1 => if z = 0 then 0 else if az = 1 then 2 else az + 2
  | 1, 2 => if z = 0 ∨ z = 1 then 1 else if z = 2 then 3 else az + 2
  | 1, 3 => az + 1
  | 2, 0 => if 0 ≤ z then az + 2 else az + 1
  | 2, 1 => if z = -1 ∨ z = 0 then 1 else if z = -2 then 3 else az + 2
  | 2, 2 => if z = 0 then 0 else if az = 1 then 2 else az + 2
  | 2, 3 => az + 1
  | 3, 0 => if 0 ≤ z then az + 1 else az
  | 3, 1 => az + 1
  | 3, 2 => az + 1
  | _, _ => az

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_{15}$. -/
@[expose] def unrolledDistHex15 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => if z = 0 then 0 else az + 1
  | 0, 1 => if z = 0 ∨ z = 1 then 3 else if 0 ≤ z then az + 1 else az + 2
  | 0, 2 => if z = 0 ∨ z = 1 then 2 else if 0 ≤ z then az else az + 2
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 1, 0 => if z = -1 ∨ z = 0 then 3 else if 0 ≤ z then az + 2 else az + 1
  | 1, 1 => if z = 0 then 0 else az + 1
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | 1, 3 => if z = 0 then 2 else az + 1
  | 2, 0 => if z = -1 then 2 else if 0 ≤ z then az + 2 else az
  | 2, 1 => if 0 ≤ z then az + 1 else az
  | 2, 2 => az
  | 2, 3 => if 0 ≤ z then az + 1 else az
  | 3, 0 => if 0 ≤ z then az + 1 else az
  | 3, 1 => if z = 0 then 2 else az + 1
  | 3, 2 => if z = 0 then 1 else if 0 ≤ z then az else az + 1
  | _, _ => az

private lemma hexDist_eq_of_ray_check {G : SimpleGraph (Fin 6)} [DecidableRel G.Adj]
    {T : HexAffineTable} (hval : isValidFor T G = true) {f : Fin 4 → Fin 4 → ℤ → ℕ}
    (hmid : ∀ a b : Fin 4, ∀ z ∈ ([-2, -1, 0, 1, 2] : List ℤ), evalHexDist T a b z = f a b z)
    (hpos : ∀ a b : Fin 4, ∀ w : ℤ, 3 ≤ w → f a b w = ((T.1 : ℤ) * w + cPosAt T a b).toNat)
    (hneg : ∀ a b : Fin 4, ∀ w : ℤ, w ≤ -3 → f a b w = ((T.1 : ℤ) * (-w) + cNegAt T a b).toNat)
    (a b : Fin 4) (z : ℤ) : (unrolledStripGraph (hexStep G)).dist (0, a) (z, b) = f a b z := by
  rw [hexDist_eq_of_isValidFor hval]
  exact evalHexDist_eq_of_ray hmid hpos hneg a b z

/-- Exact unrolled strip distances for $H_7$. -/
theorem unrolledStripGraph_dist_hex7 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle7)).dist (0, a) (z, b) =
      unrolledDistHex7 a b z := by
  rw [← hexChordedCycle_six]
  refine hexDist_eq_of_ray_check hexTableH7_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex7, cPosAt_apply, hexTableH7] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex7, cNegAt_apply, hexTableH7] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact unrolled strip distances for $H_8$. -/
theorem unrolledStripGraph_dist_hex8 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle8)).dist (0, a) (z, b) =
      unrolledDistHex8 a b z := by
  rw [← hexChordedCycle_seven]
  refine hexDist_eq_of_ray_check hexTableH8_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex8, cPosAt_apply, hexTableH8] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex8, cNegAt_apply, hexTableH8] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact unrolled strip distances for $H_{15}$. -/
theorem unrolledStripGraph_dist_hex15 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle15)).dist (0, a) (z, b) =
      unrolledDistHex15 a b z := by
  rw [← hexChordedCycle_fourteen]
  refine hexDist_eq_of_ray_check hexTableH15_valid (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex15, cPosAt_apply, hexTableH15] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex15, cNegAt_apply, hexTableH15] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact minimum local resolving neighborhood cardinality $\ell(\mathcal{G}^m(H_7))$ for
all `m ≥ 2`. -/
theorem minLocalResolvingCard_rotSymm_hex7 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle7 m).minLocalResolvingCard =
      if m ≤ 4 then 4 * m - 6 else 2 * m + 3 := by
  rw [← hexChordedCycle_six]
  exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 6) hexTableH7
    (fun m ↦ if m ≤ 4 then 4 * m - 6 else 2 * m + 3) 4 31 33
    (fun q₀ r _ ↦ by split_ifs <;> omega) hexTableH7_valid (by decide) (by decide) hm

/-- Upper bound on $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_7))$ for all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex7_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle7 m).localFracMetricDim ≤
      if m ≤ 4 then 2 * (m : ℝ) / (2 * (m : ℝ) - 3)
      else 4 * (m : ℝ) / (2 * (m : ℝ) + 3) := by
  have hle := localFracMetricDim_rotSymm_hex_le_of_minCard 6 hm
  rw [hexChordedCycle_six, minLocalResolvingCard_rotSymm_hex7 hm] at hle
  split_ifs at hle ⊢ with hm4
  · refine hle.trans_eq ?_
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hpos : 2 * (m : ℝ) - 3 ≠ 0 := by linarith
    have hpos2 : 4 * (m : ℝ) - 6 ≠ 0 := by linarith
    push_cast
    rw [div_eq_div_iff hpos2 hpos]
    ring
  · push_cast at hle ⊢; exact hle

/-- Exact minimum local resolving neighborhood cardinality $\ell(\mathcal{G}^m(H_8))$ for
all `m ≥ 2`. -/
theorem minLocalResolvingCard_rotSymm_hex8 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle8 m).minLocalResolvingCard =
      if m ≤ 4 then 2 * m else 8 := by
  rw [← hexChordedCycle_seven]
  exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 7) hexTableH8
    (fun m ↦ if m ≤ 4 then 2 * m else 8) 0 8 8
    (fun q₀ r _ ↦ by split_ifs <;> omega) hexTableH8_valid (by decide) (by decide) hm

/-- Upper bound on $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_8))$ for all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex8_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle8 m).localFracMetricDim ≤
      if m ≤ 4 then 2 else (m : ℝ) / 2 := by
  have hle := localFracMetricDim_rotSymm_hex_le_of_minCard 7 hm
  rw [hexChordedCycle_seven, minLocalResolvingCard_rotSymm_hex8 hm] at hle
  split_ifs at hle ⊢ with hm4
  · refine hle.trans_eq ?_
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp; ring
  · refine hle.trans_eq ?_; push_cast; ring

/-- Exact minimum local resolving neighborhood cardinality $\ell(\mathcal{G}^m(H_{15}))$ for
all `m ≥ 2`. -/
theorem minLocalResolvingCard_rotSymm_hex15 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle15 m).minLocalResolvingCard =
      if m ≤ 3 then 4 * m - 6 else 2 * m + 2 := by
  rw [← hexChordedCycle_fourteen]
  exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 14) hexTableH15
    (fun m ↦ if m ≤ 3 then 4 * m - 6 else 2 * m + 2) 4 30 32
    (fun q₀ r _ ↦ by split_ifs <;> omega) hexTableH15_valid (by decide) (by decide) hm

/-- Upper bound on $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_{15}))$ for all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex15_le {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle15 m).localFracMetricDim ≤
      if m ≤ 3 then 2 * (m : ℝ) / (2 * (m : ℝ) - 3)
      else 2 * (m : ℝ) / ((m : ℝ) + 1) := by
  have hle := localFracMetricDim_rotSymm_hex_le_of_minCard 14 hm
  rw [hexChordedCycle_fourteen, minLocalResolvingCard_rotSymm_hex15 hm] at hle
  split_ifs at hle ⊢ with hm3
  · refine hle.trans_eq ?_
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have hpos : 2 * (m : ℝ) - 3 ≠ 0 := by linarith
    have hpos2 : 4 * (m : ℝ) - 6 ≠ 0 := by linarith
    push_cast
    rw [div_eq_div_iff hpos2 hpos]
    ring
  · refine hle.trans_eq ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring

end CasesH7H8H15

/-! ### 2. Unified Proposition 4.4, Unified Theorem 4.5, and Asymptotic Bounds -/

section UnifiedAndAsymptotics

/-- Unified sharp formula for $\ell(\mathcal{G}^m(H_i))$ across all `i : Fin 17` with
`2 ≤ i.val` ($H_3, \dots, H_{17}$) and `m ≥ 2`, including the repaired value `4` at `m = 2` for
$H_3$. -/
theorem minLocalResolvingCard_rotSymm_hex {i : Fin 17} (hi : 2 ≤ i.val) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).minLocalResolvingCard =
      match i.val with
      | 2 => if m = 2 then 4 else 2 * m + 1
      | 3 | 9 | 11 | 16 => if m = 2 then 4 else 2 * m + 2
      | 4 | 10 | 12 => 2 * m
      | 5 | 8 | 13 | 15 => 4
      | 6 => if m ≤ 4 then 4 * m - 6 else 2 * m + 3
      | 7 => if m ≤ 4 then 2 * m else 8
      | _ => if m ≤ 3 then 4 * m - 6 else 2 * m + 2 := by
  fin_cases i <;> dsimp at hi ⊢
  · omega
  · omega
  · exact hexChordedCycle_two ▸ minLocalResolvingCard_rotSymm_hex3 hm
  · exact minLocalResolvingCard_rotSymm_hex_group2 (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_group3 (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_group4 (by decide) hm
  · exact hexChordedCycle_six ▸ minLocalResolvingCard_rotSymm_hex7 hm
  · exact hexChordedCycle_seven ▸ minLocalResolvingCard_rotSymm_hex8 hm
  · exact minLocalResolvingCard_rotSymm_hex_group4 (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_group2 (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_group3 (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_group2 (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_group3 (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_group4 (by decide) hm
  · exact hexChordedCycle_fourteen ▸ minLocalResolvingCard_rotSymm_hex15 hm
  · exact minLocalResolvingCard_rotSymm_hex_group4 (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_group2 (by decide) hm

/-- Unified upper bound for $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_i))$ across all
`i : Fin 17` ($H_1, \dots, H_{17}$) and `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex_le (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).localFracMetricDim ≤
      match i.val with
      | 0 | 1 => 1
      | 2 => 4 * (m : ℝ) / (2 * (m : ℝ) + 1)
      | 3 | 9 | 11 | 16 => if m = 2 then 2 else 2 * (m : ℝ) / ((m : ℝ) + 1)
      | 4 | 10 | 12 => 2
      | 5 | 8 | 13 | 15 => (m : ℝ)
      | 6 => if m ≤ 4 then 2 * (m : ℝ) / (2 * (m : ℝ) - 3)
             else 4 * (m : ℝ) / (2 * (m : ℝ) + 3)
      | 7 => if m ≤ 4 then 2 else (m : ℝ) / 2
      | _ => if m ≤ 3 then 2 * (m : ℝ) / (2 * (m : ℝ) - 3)
             else 2 * (m : ℝ) / ((m : ℝ) + 1) := by
  fin_cases i
  · exact le_of_eq (hexChordedCycle_zero ▸ localFracMetricDim_rotSymm_hex1 hm)
  · exact le_of_eq (hexChordedCycle_one ▸ localFracMetricDim_rotSymm_hex2 hm)
  · exact hexChordedCycle_two ▸ localFracMetricDim_rotSymm_hex3_le hm
  · exact localFracMetricDim_rotSymm_hex_group2_le (by decide) hm
  · exact localFracMetricDim_rotSymm_hex_group3_le (by decide) hm
  · exact localFracMetricDim_rotSymm_hex_group4_le (by decide) hm
  · exact hexChordedCycle_six ▸ localFracMetricDim_rotSymm_hex7_le hm
  · exact hexChordedCycle_seven ▸ localFracMetricDim_rotSymm_hex8_le hm
  · exact localFracMetricDim_rotSymm_hex_group4_le (by decide) hm
  · exact localFracMetricDim_rotSymm_hex_group2_le (by decide) hm
  · exact localFracMetricDim_rotSymm_hex_group3_le (by decide) hm
  · exact localFracMetricDim_rotSymm_hex_group2_le (by decide) hm
  · exact localFracMetricDim_rotSymm_hex_group3_le (by decide) hm
  · exact localFracMetricDim_rotSymm_hex_group4_le (by decide) hm
  · exact hexChordedCycle_fourteen ▸ localFracMetricDim_rotSymm_hex15_le hm
  · exact localFracMetricDim_rotSymm_hex_group4_le (by decide) hm
  · exact localFracMetricDim_rotSymm_hex_group2_le (by decide) hm

/-- Combined local fractional metric dimension result across all `i : Fin 17` and `m ≥ 2`, giving
exact equality `= 1` for the bipartite families $H_1, H_2$ and upper bounds for
$H_3, \dots, H_{17}$. -/
theorem localFracMetricDim_rotSymm_hex (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) :
    if i.val < 2 then (rotSymmGraph (hexChordedCycle i) m).localFracMetricDim = 1
    else (rotSymmGraph (hexChordedCycle i) m).localFracMetricDim ≤
      match i.val with
      | 2 => 4 * (m : ℝ) / (2 * (m : ℝ) + 1)
      | 3 | 9 | 11 | 16 => if m = 2 then 2 else 2 * (m : ℝ) / ((m : ℝ) + 1)
      | 4 | 10 | 12 => 2
      | 5 | 8 | 13 | 15 => (m : ℝ)
      | 6 => if m ≤ 4 then 2 * (m : ℝ) / (2 * (m : ℝ) - 3)
             else 4 * (m : ℝ) / (2 * (m : ℝ) + 3)
      | 7 => if m ≤ 4 then 2 else (m : ℝ) / 2
      | _ => if m ≤ 3 then 2 * (m : ℝ) / (2 * (m : ℝ) - 3)
             else 2 * (m : ℝ) / ((m : ℝ) + 1) := by
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ 2 ≤ i.val) with h0 | h1 | hi2
  · have : i = 0 := Fin.ext h0; subst this
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (0 : Fin 17).val < 2) h]
    exact hexChordedCycle_zero ▸ localFracMetricDim_rotSymm_hex1 hm
  · have : i = 1 := Fin.ext h1; subst this
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by decide : (1 : Fin 17).val < 2) h]
    exact hexChordedCycle_one ▸ localFracMetricDim_rotSymm_hex2 hm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    have hle := localFracMetricDim_rotSymm_hex_le i hm
    fin_cases i
    · exact absurd hi2 (by decide)
    · exact absurd hi2 (by decide)
    all_goals exact hle

/-- Constant value $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_i)) = 1$ for $i \in \{1, 2\}$
(0-indexed `{0, 1}`) and all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex_const_one
    {i : Fin 17} (hi : i ∈ ({0, 1} : Finset (Fin 17))) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).localFracMetricDim = 1 := by
  have h := localFracMetricDim_rotSymm_hex i hm
  have hlt : i.val < 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  rwa [ite_eq_left_iff.mpr fun hn ↦ absurd hlt hn] at h

/-- Uniform constant upper bound $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_i)) \le 2$ for all
`m ≥ 3` across the ten bounded hexagonal families $H_3, H_4, H_5, H_7, H_{10}, H_{11}, H_{12},
H_{13}, H_{15}, H_{17}$ (0-indexed `{2, 3, 4, 6, 9, 10, 11, 12, 14, 16}`). -/
theorem localFracMetricDim_rotSymm_hex_bounded_le_two
    {i : Fin 17} (hi : i ∈ ({2, 3, 4, 6, 9, 10, 11, 12, 14, 16} : Finset (Fin 17)))
    {m : ℕ} (hm : 3 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).localFracMetricDim ≤ 2 := by
  have hm3 : (3 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hle := hexChordedCycle_two ▸ localFracMetricDim_rotSymm_hex3_le (by omega : 2 ≤ m)
    refine hle.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  · have hle := localFracMetricDim_rotSymm_hex_group2_le (i := 3) (by decide) (by omega : 2 ≤ m)
    rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hle
    refine hle.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  · exact localFracMetricDim_rotSymm_hex_group3_le (i := 4) (by decide) (by omega : 2 ≤ m)
  · have hle := hexChordedCycle_six ▸ localFracMetricDim_rotSymm_hex7_le (by omega : 2 ≤ m)
    split_ifs at hle <;> refine hle.trans ?_ <;> rw [div_le_iff₀ (by linarith)] <;> linarith
  · have hle := localFracMetricDim_rotSymm_hex_group2_le (i := 9) (by decide) (by omega : 2 ≤ m)
    rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hle
    refine hle.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  · exact localFracMetricDim_rotSymm_hex_group3_le (i := 10) (by decide) (by omega : 2 ≤ m)
  · have hle := localFracMetricDim_rotSymm_hex_group2_le (i := 11) (by decide) (by omega : 2 ≤ m)
    rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hle
    refine hle.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  · exact localFracMetricDim_rotSymm_hex_group3_le (i := 12) (by decide) (by omega : 2 ≤ m)
  · have hle := hexChordedCycle_fourteen ▸ localFracMetricDim_rotSymm_hex15_le (by omega : 2 ≤ m)
    split_ifs at hle <;> refine hle.trans ?_ <;> rw [div_le_iff₀ (by linarith)] <;> linarith
  · have hle := localFracMetricDim_rotSymm_hex_group2_le (i := 16) (by decide) (by omega : 2 ≤ m)
    rw [ite_eq_right_iff.mpr fun h ↦ by omega] at hle
    refine hle.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith

private lemma tendsto_four_mul_div_two_mul_add (c : ℝ) :
    Filter.Tendsto (fun m : ℕ ↦ 4 * (m : ℝ) / (2 * (m : ℝ) + c)) Filter.atTop (nhds 2) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun m : ℕ ↦ 2 + c * (m : ℝ)⁻¹) Filter.atTop (nhds 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add (tendsto_const_nhds.mul hinv)
  have hdiv : Filter.Tendsto (fun m : ℕ ↦ (4 : ℝ) / (2 + c * (m : ℝ)⁻¹))
      Filter.atTop (nhds (4 / 2)) :=
    tendsto_const_nhds.div hden (by norm_num)
  rw [show (4 : ℝ) / 2 = 2 by norm_num] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil |c| + 1)] with m hm
  have hm1 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hlt : Nat.ceil |c| < m := by omega
  have hden_pos : 0 < 2 * (m : ℝ) + c := by
    have hc : |c| < (m : ℝ) := lt_of_le_of_lt (Nat.le_ceil |c|) (Nat.cast_lt.mpr hlt)
    linarith [neg_abs_le c]
  have hden_ne : 2 * (m : ℝ) + c ≠ 0 := hden_pos.ne'
  field_simp

/-- Asymptotic limit `2` of the upper bound $4m / \ell(\mathcal{G}^m(H_i))$ as $m \to \infty$
for the ten bounded hexagonal families
$H_3, H_4, H_5, H_7, H_{10}, H_{11}, H_{12}, H_{13}, H_{15}, H_{17}$. -/
theorem localFracMetricDim_rotSymm_hex_upperBound_tendsto_two
    {i : Fin 17} (hi : i ∈ ({2, 3, 4, 6, 9, 10, 11, 12, 14, 16} : Finset (Fin 17))) :
    Filter.Tendsto
      (fun m : ℕ ↦
        4 * (m : ℝ) / ((rotSymmGraph (hexChordedCycle i) m).minLocalResolvingCard : ℝ))
      Filter.atTop (nhds 2) := by
  have hi2 : 2 ≤ i.val := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (tendsto_four_mul_div_two_mul_add 1).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp [show m ≠ 2 by omega]
  · refine (tendsto_four_mul_div_two_mul_add 2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp [show m ≠ 2 by omega]
  · refine (tendsto_four_mul_div_two_mul_add 0).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp
  · refine (tendsto_four_mul_div_two_mul_add 3).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp [show ¬ (m ≤ 4) by omega]
  · refine (tendsto_four_mul_div_two_mul_add 2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp [show m ≠ 2 by omega]
  · refine (tendsto_four_mul_div_two_mul_add 0).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp
  · refine (tendsto_four_mul_div_two_mul_add 2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp [show m ≠ 2 by omega]
  · refine (tendsto_four_mul_div_two_mul_add 0).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp
  · refine (tendsto_four_mul_div_two_mul_add 2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp [show ¬ (m ≤ 3) by omega]
  · refine (tendsto_four_mul_div_two_mul_add 2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 5] with m hm
    rw [minLocalResolvingCard_rotSymm_hex hi2 (by omega)]
    simp [show m ≠ 2 by omega]

end UnifiedAndAsymptotics

end Papers.arxiv_2105_07808
