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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hexagonal Rotationally Symmetric Planar Graphs: Group (4) and Distinguished Edges

Formalizes Group (4) ($H_6, H_9, H_{14}, H_{16}$) of Section 4.2 and the distinguished-edge
resolving neighborhoods in ``--`` (including the $H_{16}$ edge
$v_1^1 v_4^1$ erratum) of Shahbaz Ali, Raúl M. Falcón, and Muhammad Khalid Mahmood, *"Local
fractional metric dimension of rotationally symmetric planar graphs arisen from planar chorded
cycles"*, `arXiv:2105.07808v1`, in Lean with standard Lean axioms. Cases $H_7, H_8, H_{15}$, the
unified Proposition 4.4 and Theorem 4.5 statements across all $17$ hexagonal chorded cycles, and the
`` asymptotic upper bounds live in `HexagonalAsymptotics.lean`.

## Main declarations

* **Group (4) ($H_6, H_9, H_{14}, H_{16}$)**: `hexTableH6`, `hexTableH9`, `hexTableH14`,
  `hexTableH16`, `unrolledDistHex6`, `unrolledDistHex9`, `unrolledDistHex14`, `unrolledDistHex16`,
  `unrolledStripGraph_dist_hex6`, `unrolledStripGraph_dist_hex9`,
  `unrolledStripGraph_dist_hex14`, `unrolledStripGraph_dist_hex16`,
  `minLocalResolvingCard_rotSymm_hex_group4`, `localFracMetricDim_rotSymm_hex_group4_le`.
* **Distinguished-edge resolving neighborhoods**: `localResolvingFinset_hex6_v4_v6`,
  `card_localResolvingFinset_hex6_v4_v6`, `localResolvingFinset_hex9_v5_v6`,
  `card_localResolvingFinset_hex9_v5_v6`, `localResolvingFinset_hex14_v4_v6`,
  `card_localResolvingFinset_hex14_v4_v6`, `localResolvingFinset_hex16_v1_v4`,
  `card_localResolvingFinset_hex16_v1_v4`, `notMem_localResolvingFinset_hex16_v1_v4_last`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.07808v1`), Section 4.2
and Appendices ``--``:
* ``(4): `minLocalResolvingCard_rotSymm_hex_group4`.
* ``(5): `localFracMetricDim_rotSymm_hex_group4_le`.
* ``, ``, ``: distinguished-edge resolving
  neighborhoods of cardinality `4` for $H_6, H_9, H_{14}, H_{16}$.

## Formalization Notes

* In `` line 713, the entry for $H_{16}$ and edge $v_1^1 v_4^1$ prints
  $V(\mathcal{G}^m(H_{14})) \setminus \{11, 41, 61, 62\}$ instead of
  $V(\mathcal{G}^m(H_{16})) \setminus \{11, 41, 61, 62\}$. The complementary set
  $\{v_1^1, v_4^1, v_6^1, v_6^2\}$ (`11, 41, 61, 62`, with $v_6^2$ in copy $2$ rather than $v_6^m$
  in copy $m$ for $m \ge 3$) is exact for $\mathcal{R}\{v_1^1, v_4^1\}$ in $\mathcal{G}^m(H_{16})$
  (`localResolvingFinset_hex16_v1_v4`, `notMem_localResolvingFinset_hex16_v1_v4_last`).
-/

public section

namespace Papers.arxiv_2105_07808

/-! ### 1. Group (4): $H_6, H_9, H_{14}, H_{16}$ -/

section Group4

/-- Piecewise-affine unrolled distance table for $H_6$. -/
@[expose] def hexTableH6 : HexAffineTable :=
  ⟨2,
   #v[#v[0, 1, 2, 1], #v[-1, 0, 1, 0], #v[-2, -1, 0, -1], #v[-1, 0, 1, 0]],
   #v[#v[0, -1, -2, -1], #v[1, 0, -1, 0], #v[2, 1, 0, 1], #v[1, 0, -1, 0]],
   #v[#v[#v[4, 2, 0, 2, 4], #v[5, 3, 2, 2, 3], #v[6, 4, 2, 2, 2], #v[5, 3, 1, 1, 3]],
      #v[#v[3, 2, 2, 3, 5], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 1, 3], #v[4, 2, 1, 2, 4]],
      #v[#v[2, 2, 2, 4, 6], #v[3, 1, 1, 3, 5], #v[4, 2, 0, 2, 4], #v[3, 1, 1, 3, 5]],
      #v[#v[3, 1, 1, 3, 5], #v[4, 2, 1, 2, 4], #v[5, 3, 1, 1, 3], #v[4, 2, 0, 2, 4]]]⟩

/-- Piecewise-affine unrolled distance table for $H_9$. -/
@[expose] def hexTableH9 : HexAffineTable :=
  ⟨2,
   #v[#v[0, 0, 1, 1], #v[0, 0, 1, 1], #v[-1, -1, 0, 0], #v[-1, -1, 0, 0]],
   #v[#v[0, 0, -1, -1], #v[0, 0, -1, -1], #v[1, 1, 0, 0], #v[1, 1, 0, 0]],
   #v[#v[#v[4, 2, 0, 2, 4], #v[4, 2, 2, 2, 4], #v[5, 3, 1, 1, 3], #v[5, 3, 1, 1, 3]],
      #v[#v[4, 2, 2, 2, 4], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 1, 3], #v[5, 3, 2, 2, 3]],
      #v[#v[3, 1, 1, 3, 5], #v[3, 1, 1, 3, 5], #v[4, 2, 0, 2, 4], #v[4, 2, 1, 2, 4]],
      #v[#v[3, 1, 1, 3, 5], #v[3, 2, 2, 3, 5], #v[4, 2, 1, 2, 4], #v[4, 2, 0, 2, 4]]]⟩

/-- Piecewise-affine unrolled distance table for $H_{14}$. -/
@[expose] def hexTableH14 : HexAffineTable :=
  ⟨2,
   #v[#v[0, 1, 2, 1], #v[-1, 0, 1, 0], #v[-2, -1, 0, -1], #v[-1, 0, 1, 0]],
   #v[#v[0, -1, -2, -1], #v[1, 0, -1, 0], #v[2, 1, 0, 1], #v[1, 0, -1, 0]],
   #v[#v[#v[4, 2, 0, 2, 4], #v[5, 3, 2, 2, 3], #v[6, 4, 2, 1, 2], #v[5, 3, 1, 1, 3]],
      #v[#v[3, 2, 2, 3, 5], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 1, 3], #v[4, 2, 1, 2, 4]],
      #v[#v[2, 1, 2, 4, 6], #v[3, 1, 1, 3, 5], #v[4, 2, 0, 2, 4], #v[3, 1, 1, 3, 5]],
      #v[#v[3, 1, 1, 3, 5], #v[4, 2, 1, 2, 4], #v[5, 3, 1, 1, 3], #v[4, 2, 0, 2, 4]]]⟩

/-- Piecewise-affine unrolled distance table for $H_{16}$. -/
@[expose] def hexTableH16 : HexAffineTable :=
  ⟨2,
   #v[#v[0, 0, 1, 1], #v[0, 0, 1, 1], #v[-1, -1, 0, 0], #v[-1, -1, 0, 0]],
   #v[#v[0, 0, -1, -1], #v[0, 0, -1, -1], #v[1, 1, 0, 0], #v[1, 1, 0, 0]],
   #v[#v[#v[4, 2, 0, 2, 4], #v[4, 2, 1, 2, 4], #v[5, 3, 1, 1, 3], #v[5, 3, 1, 1, 3]],
      #v[#v[4, 2, 1, 2, 4], #v[4, 2, 0, 2, 4], #v[5, 3, 1, 1, 3], #v[5, 3, 2, 2, 3]],
      #v[#v[3, 1, 1, 3, 5], #v[3, 1, 1, 3, 5], #v[4, 2, 0, 2, 4], #v[4, 2, 1, 2, 4]],
      #v[#v[3, 1, 1, 3, 5], #v[3, 2, 2, 3, 5], #v[4, 2, 1, 2, 4], #v[4, 2, 0, 2, 4]]]⟩

private lemma hexTableH6_valid : isValidFor hexTableH6 (hexChordedCycle 5) = true := by decide
private lemma hexTableH9_valid : isValidFor hexTableH9 (hexChordedCycle 8) = true := by decide
private lemma hexTableH14_valid : isValidFor hexTableH14 (hexChordedCycle 13) = true := by decide
private lemma hexTableH16_valid : isValidFor hexTableH16 (hexChordedCycle 15) = true := by decide

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_6$. -/
@[expose] def unrolledDistHex6 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => 2 * az
  | 0, 1 => if z = 0 ∨ z = 1 then 2 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 0, 2 => if z = 0 ∨ z = 1 then 2 else if 0 ≤ z then 2 * az - 2 else 2 * az + 2
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 0 => if z = -1 ∨ z = 0 then 2 else if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 1, 1 => 2 * az
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 3 => if z = 0 then 1 else 2 * az
  | 2, 0 => if z = -1 then 2 else if 0 ≤ z then 2 * az + 2 else 2 * az - 2
  | 2, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 2 => 2 * az
  | 2, 3 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 1 => if z = 0 then 1 else 2 * az
  | 3, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | _, _ => 2 * az

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_9$. -/
@[expose] def unrolledDistHex9 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => 2 * az
  | 0, 1 => if z = 0 then 2 else 2 * az
  | 0, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 0 => if z = 0 then 2 else 2 * az
  | 1, 1 => 2 * az
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 3 => if z = 0 ∨ z = 1 then 2 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 2, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 2 => 2 * az
  | 2, 3 => if z = 0 then 1 else 2 * az
  | 3, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 1 => if z = -1 ∨ z = 0 then 2 else if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 2 => if z = 0 then 1 else 2 * az
  | _, _ => 2 * az

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_{14}$. -/
@[expose] def unrolledDistHex14 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => 2 * az
  | 0, 1 => if z = 0 ∨ z = 1 then 2 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 0, 2 => if z = 0 then 2 else if z = 1 then 1
      else if 0 ≤ z then 2 * az - 2 else 2 * az + 2
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 0 => if z = -1 ∨ z = 0 then 2 else if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 1, 1 => 2 * az
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 3 => if z = 0 then 1 else 2 * az
  | 2, 0 => if z = -1 then 1 else if 0 ≤ z then 2 * az + 2 else 2 * az - 2
  | 2, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 2 => 2 * az
  | 2, 3 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 1 => if z = 0 then 1 else 2 * az
  | 3, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | _, _ => 2 * az

/-- Closed-form unrolled strip distance `(0, a) → (z, b)` for $H_{16}$. -/
@[expose] def unrolledDistHex16 (a b : Fin 4) (z : ℤ) : ℕ :=
  let az := z.natAbs
  match a.1, b.1 with
  | 0, 0 => 2 * az
  | 0, 1 => if z = 0 then 1 else 2 * az
  | 0, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 0, 3 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 0 => if z = 0 then 1 else 2 * az
  | 1, 1 => 2 * az
  | 1, 2 => if z = 0 then 1 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 1, 3 => if z = 0 ∨ z = 1 then 2 else if 0 ≤ z then 2 * az - 1 else 2 * az + 1
  | 2, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 1 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 2, 2 => 2 * az
  | 2, 3 => if z = 0 then 1 else 2 * az
  | 3, 0 => if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 1 => if z = -1 ∨ z = 0 then 2 else if 0 ≤ z then 2 * az + 1 else 2 * az - 1
  | 3, 2 => if z = 0 then 1 else 2 * az
  | _, _ => 2 * az

private lemma evalHexDist_hexTableH6 (a b : Fin 4) (z : ℤ) :
    evalHexDist hexTableH6 a b z = unrolledDistHex6 a b z := by
  refine evalHexDist_eq_of_ray (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex6, cPosAt_apply, hexTableH6] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex6, cNegAt_apply, hexTableH6] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

private lemma evalHexDist_hexTableH9 (a b : Fin 4) (z : ℤ) :
    evalHexDist hexTableH9 a b z = unrolledDistHex9 a b z := by
  refine evalHexDist_eq_of_ray (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex9, cPosAt_apply, hexTableH9] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex9, cNegAt_apply, hexTableH9] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

private lemma evalHexDist_hexTableH14 (a b : Fin 4) (z : ℤ) :
    evalHexDist hexTableH14 a b z = unrolledDistHex14 a b z := by
  refine evalHexDist_eq_of_ray (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex14, cPosAt_apply, hexTableH14] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex14, cNegAt_apply, hexTableH14] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

private lemma evalHexDist_hexTableH16 (a b : Fin 4) (z : ℤ) :
    evalHexDist hexTableH16 a b z = unrolledDistHex16 a b z := by
  refine evalHexDist_eq_of_ray (by decide) ?_ ?_ a b z
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex16, cPosAt_apply, hexTableH16] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonneg (by omega : 0 ≤ w)]) <;> omega
  · intro x y w hw; fin_cases x <;> fin_cases y <;>
      simp only [unrolledDistHex16, cNegAt_apply, hexTableH16] <;> dsimp <;>
      (try split_ifs) <;> zify <;> (try rw [abs_of_nonpos (by omega : w ≤ 0)]) <;> omega

/-- Exact unrolled strip distances for $H_6$. -/
theorem unrolledStripGraph_dist_hex6 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle6)).dist (0, a) (z, b) =
      unrolledDistHex6 a b z := by
  rw [← hexChordedCycle_five, hexDist_eq_of_isValidFor hexTableH6_valid, evalHexDist_hexTableH6]

/-- Exact unrolled strip distances for $H_9$. -/
theorem unrolledStripGraph_dist_hex9 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle9)).dist (0, a) (z, b) =
      unrolledDistHex9 a b z := by
  rw [← hexChordedCycle_eight, hexDist_eq_of_isValidFor hexTableH9_valid, evalHexDist_hexTableH9]

/-- Exact unrolled strip distances for $H_{14}$. -/
theorem unrolledStripGraph_dist_hex14 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle14)).dist (0, a) (z, b) =
      unrolledDistHex14 a b z := by
  rw [← hexChordedCycle_thirteen, hexDist_eq_of_isValidFor hexTableH14_valid,
    evalHexDist_hexTableH14]

/-- Exact unrolled strip distances for $H_{16}$. -/
theorem unrolledStripGraph_dist_hex16 (a b : Fin 4) (z : ℤ) :
    (unrolledStripGraph (hexStep hexChordedCycle16)).dist (0, a) (z, b) =
      unrolledDistHex16 a b z := by
  rw [← hexChordedCycle_fifteen, hexDist_eq_of_isValidFor hexTableH16_valid,
    evalHexDist_hexTableH16]

/-- Exact minimum local resolving neighborhood cardinality $\ell(\mathcal{G}^m(H_i)) = 4$ for
$i \in \{6, 9, 14, 16\}$ (0-indexed `{5, 8, 13, 15}`) and all `m ≥ 2`. -/
theorem minLocalResolvingCard_rotSymm_hex_group4
    {i : Fin 17} (hi : i ∈ ({5, 8, 13, 15} : Finset (Fin 17))) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).minLocalResolvingCard = 4 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 5) hexTableH6
      (fun _ ↦ 4) 0 4 4 (fun _ _ _ ↦ by simp) hexTableH6_valid (by decide) (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 8) hexTableH9
      (fun _ ↦ 4) 0 4 4 (fun _ _ _ ↦ by simp) hexTableH9_valid (by decide) (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 13) hexTableH14
      (fun _ ↦ 4) 0 4 4 (fun _ _ _ ↦ by simp) hexTableH14_valid (by decide) (by decide) hm
  · exact minLocalResolvingCard_rotSymm_hex_of_table (hexChordedCycle 15) hexTableH16
      (fun _ ↦ 4) 0 4 4 (fun _ _ _ ↦ by simp) hexTableH16_valid (by decide) (by decide) hm

/-- Upper bound $\mathrm{ldim}_{\mathrm{f}}(\mathcal{G}^m(H_i)) \le m$ for
$i \in \{6, 9, 14, 16\}$ (0-indexed `{5, 8, 13, 15}`) and all `m ≥ 2`. -/
theorem localFracMetricDim_rotSymm_hex_group4_le
    {i : Fin 17} (hi : i ∈ ({5, 8, 13, 15} : Finset (Fin 17))) {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph (hexChordedCycle i) m).localFracMetricDim ≤ (m : ℝ) := by
  have hle := localFracMetricDim_rotSymm_hex_le_of_minCard i hm
  rw [minLocalResolvingCard_rotSymm_hex_group4 hi hm] at hle
  linarith

end Group4

/-! ### 2. Distinguished-Edge Resolving Neighborhoods (`Table6a`--`Table6c` & $H_{16}$ Erratum) -/

section DistinguishedEdges

private lemma strip_fwd_zero (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    rotSymmSixIsoStrip (hexChordedCycle i) hm (rotSymmMk (k, 0)) = (k, 0) := by
  rw [rotSymmSixIsoStrip_mk, rotSymmVertEquiv_mk]; rfl

private lemma strip_fwd_three (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    rotSymmSixIsoStrip (hexChordedCycle i) hm (rotSymmMk (k, 3)) = (k, 1) := by
  rw [rotSymmSixIsoStrip_mk, rotSymmVertEquiv_mk]; rfl

private lemma strip_fwd_four (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    rotSymmSixIsoStrip (hexChordedCycle i) hm (rotSymmMk (k, 4)) = (k, 2) := by
  rw [rotSymmSixIsoStrip_mk, rotSymmVertEquiv_mk]; rfl

private lemma strip_fwd_five (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    rotSymmSixIsoStrip (hexChordedCycle i) hm (rotSymmMk (k, 5)) = (k, 3) := by
  rw [rotSymmSixIsoStrip_mk, rotSymmVertEquiv_mk]; rfl

private lemma strip_symm_zero (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    (rotSymmSixIsoStrip (hexChordedCycle i) hm).symm (k, 0) = rotSymmMk (k, 0) := by
  rw [← strip_fwd_zero i hm k, RelIso.symm_apply_apply]

private lemma strip_symm_one (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    (rotSymmSixIsoStrip (hexChordedCycle i) hm).symm (k, 1) = rotSymmMk (k, 3) := by
  rw [← strip_fwd_three i hm k, RelIso.symm_apply_apply]

private lemma strip_symm_two (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    (rotSymmSixIsoStrip (hexChordedCycle i) hm).symm (k, 2) = rotSymmMk (k, 4) := by
  rw [← strip_fwd_four i hm k, RelIso.symm_apply_apply]

private lemma strip_symm_three (i : Fin 17) {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    (rotSymmSixIsoStrip (hexChordedCycle i) hm).symm (k, 3) = rotSymmMk (k, 5) := by
  rw [← strip_fwd_five i hm k, RelIso.symm_apply_apply]

private lemma localResolvingFinset_rotSymm_eq_of_strip {i : Fin 17} {m : ℕ} (hm : 2 ≤ m)
    {u v : RotSymmVert 6 m} (a b : Fin 4)
    (hu : rotSymmSixIsoStrip (hexChordedCycle i) hm u = (⟨0, by omega⟩, a))
    (hv : rotSymmSixIsoStrip (hexChordedCycle i) hm v = (⟨0, by omega⟩, b))
    {S : Finset (Fin m × Fin 4)}
    (hiff : ∀ (k : Fin m) (c : Fin 4),
      ((periodicStripGraph (hexStep (hexChordedCycle i)) m).dist (⟨0, by omega⟩, a) (k, c) ≠
        (periodicStripGraph (hexStep (hexChordedCycle i)) m).dist (⟨0, by omega⟩, b) (k, c)) ↔
      (k, c) ∈ S) :
    (rotSymmGraph (hexChordedCycle i) m).localResolvingFinset s(u, v) =
      S.map (rotSymmSixIsoStrip (hexChordedCycle i) hm).symm.toEquiv.toEmbedding := by
  let φ := rotSymmSixIsoStrip (hexChordedCycle i) hm
  ext x
  simp only [mem_localResolvingFinset_iff_dist (connected_rotSymm_hex i hm), Finset.mem_map,
    RelIso.coe_fn_toEquiv, Equiv.toEmbedding_apply]
  have hdu : (rotSymmGraph (hexChordedCycle i) m).dist u x =
      (periodicStripGraph (hexStep (hexChordedCycle i)) m).dist (⟨0, by omega⟩, a) (φ x) := by
    simpa [φ, hu] using (φ.dist_eq u x).symm
  have hdv : (rotSymmGraph (hexChordedCycle i) m).dist v x =
      (periodicStripGraph (hexStep (hexChordedCycle i)) m).dist (⟨0, by omega⟩, b) (φ x) := by
    simpa [φ, hv] using (φ.dist_eq v x).symm
  rw [hdu, hdv, hiff (φ x).1 (φ x).2, Prod.eta]
  exact ⟨fun h ↦ ⟨φ x, h, φ.symm_apply_apply x⟩,
    fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, φ.apply_symm_apply]⟩

private lemma card_four_finset {α : Type*} [DecidableEq α] {x₁ x₂ x₃ x₄ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) :
    ({x₁, x₂, x₃, x₄} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]

private lemma rotSymmMk_ne_of_strip_vals {m : ℕ} (hm : 2 ≤ m) {p q : Fin m × Fin 6}
    {k₁ k₂ : Fin m} {c₁ c₂ : Fin 4}
    (hp : rotSymmSixIsoStrip (hexChordedCycle 0) hm (rotSymmMk p) = (k₁, c₁))
    (hq : rotSymmSixIsoStrip (hexChordedCycle 0) hm (rotSymmMk q) = (k₂, c₂))
    (hne : k₁.val ≠ k₂.val ∨ c₁ ≠ c₂) : rotSymmMk p ≠ rotSymmMk q := by
  intro heq
  have h := congrArg (rotSymmSixIsoStrip (hexChordedCycle 0) hm) heq
  rw [hp, hq, Prod.mk.injEq, Fin.ext_iff] at h
  rcases hne with hk | hc <;> [exact hk h.1; exact hc h.2]

private lemma card_four_rotSymm_strip {m : ℕ} (hm : 2 ≤ m) {k₁ k₂ k₃ k₄ : Fin m}
    {j₁ j₂ j₃ j₄ : Fin 6} {c₁ c₂ c₃ c₄ : Fin 4}
    (h₁ : rotSymmSixIsoStrip (hexChordedCycle 0) hm (rotSymmMk (k₁, j₁)) = (k₁, c₁))
    (h₂ : rotSymmSixIsoStrip (hexChordedCycle 0) hm (rotSymmMk (k₂, j₂)) = (k₂, c₂))
    (h₃ : rotSymmSixIsoStrip (hexChordedCycle 0) hm (rotSymmMk (k₃, j₃)) = (k₃, c₃))
    (h₄ : rotSymmSixIsoStrip (hexChordedCycle 0) hm (rotSymmMk (k₄, j₄)) = (k₄, c₄))
    (h12 : k₁.val ≠ k₂.val ∨ c₁ ≠ c₂) (h13 : k₁.val ≠ k₃.val ∨ c₁ ≠ c₃)
    (h14 : k₁.val ≠ k₄.val ∨ c₁ ≠ c₄) (h23 : k₂.val ≠ k₃.val ∨ c₂ ≠ c₃)
    (h24 : k₂.val ≠ k₄.val ∨ c₂ ≠ c₄) (h34 : k₃.val ≠ k₄.val ∨ c₃ ≠ c₄) :
    ({rotSymmMk (k₁, j₁), rotSymmMk (k₂, j₂), rotSymmMk (k₃, j₃),
      rotSymmMk (k₄, j₄)} : Finset (RotSymmVert 6 m)).card = 4 :=
  card_four_finset
    (rotSymmMk_ne_of_strip_vals hm h₁ h₂ h12) (rotSymmMk_ne_of_strip_vals hm h₁ h₃ h13)
    (rotSymmMk_ne_of_strip_vals hm h₁ h₄ h14) (rotSymmMk_ne_of_strip_vals hm h₂ h₃ h23)
    (rotSymmMk_ne_of_strip_vals hm h₂ h₄ h24) (rotSymmMk_ne_of_strip_vals hm h₃ h₄ h34)

private lemma evalHexDist_eq_of_core_eq {T : HexAffineTable} {a b : Fin 4}
    (hcPos : ∀ c : Fin 4, cPosAt T a c = cPosAt T b c)
    (hcNeg : ∀ c : Fin 4, cNegAt T a c = cNegAt T b c)
    (c : Fin 4) {z : ℤ}
    (hmid : (-2 ≤ z ∧ z ≤ 2) → evalHexDist T a c z = evalHexDist T b c z) :
    evalHexDist T a c z = evalHexDist T b c z := by
  rcases (by omega : z ≤ -3 ∨ (-2 ≤ z ∧ z ≤ 2) ∨ 3 ≤ z) with hz | hz | hz
  · rw [evalHexDist_neg_eq hz, evalHexDist_neg_eq hz, hcNeg c]
  · exact hmid hz
  · rw [evalHexDist_pos_eq hz, evalHexDist_pos_eq hz, hcPos c]

private lemma evalHexDist_ge_four_of_slope2 {T : HexAffineTable} (hs : T.1 = 2)
    (hc : ∀ x y : Fin 4, -2 ≤ cPosAt T x y ∧ -2 ≤ cNegAt T x y)
    (a c : Fin 4) {z : ℤ} (hz : z ≤ -3 ∨ 3 ≤ z) : 4 ≤ evalHexDist T a c z := by
  rcases hz with hz | hz
  · rw [evalHexDist_neg_eq hz, hs]
    have := (hc a c).2
    rw [← Int.ofNat_le, Int.toNat_of_nonneg (by omega)]
    omega
  · rw [evalHexDist_pos_eq hz, hs]
    have := (hc a c).1
    rw [← Int.ofNat_le, Int.toNat_of_nonneg (by omega)]
    omega

private lemma evalHexDist_hexTableH6_eq (c : Fin 4) {z : ℤ} (hz1 : z ≠ -1) (hz0 : z ≠ 0) :
    evalHexDist hexTableH6 1 c z = evalHexDist hexTableH6 3 c z := by
  refine evalHexDist_eq_of_core_eq (by decide) (by decide) c fun hz ↦ ?_
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp
  have hzz : z = -2 ∨ z = 1 ∨ z = 2 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hzz with rfl | rfl | rfl <;> decide

private lemma evalHexDist_hexTableH9_eq (c : Fin 4) {z : ℤ} (hz1 : z ≠ -1) (hz0 : z ≠ 0) :
    evalHexDist hexTableH9 2 c z = evalHexDist hexTableH9 3 c z := by
  refine evalHexDist_eq_of_core_eq (by decide) (by decide) c fun hz ↦ ?_
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp
  have hzz : z = -2 ∨ z = 1 ∨ z = 2 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hzz with rfl | rfl | rfl <;> decide

private lemma evalHexDist_hexTableH14_eq (c : Fin 4) {z : ℤ} (hz1 : z ≠ -1) (hz0 : z ≠ 0) :
    evalHexDist hexTableH14 1 c z = evalHexDist hexTableH14 3 c z := by
  refine evalHexDist_eq_of_core_eq (by decide) (by decide) c fun hz ↦ ?_
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp
  have hzz : z = -2 ∨ z = 1 ∨ z = 2 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hzz with rfl | rfl | rfl <;> decide

private lemma evalHexDist_hexTableH16_eq (c : Fin 4) {z : ℤ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    evalHexDist hexTableH16 0 c z = evalHexDist hexTableH16 1 c z := by
  refine evalHexDist_eq_of_core_eq (by decide) (by decide) c fun hz ↦ ?_
  have hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> simp
  have hzz : z = -2 ∨ z = -1 ∨ z = 2 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hzz with rfl | rfl | rfl <;> decide

private lemma localResolvingFinset_hex_ends {i : Fin 17} {T : HexAffineTable}
    (hval : isValidFor T (hexChordedCycle i) = true) (hs : T.1 = 2)
    (hc : ∀ x y : Fin 4, -2 ≤ cPosAt T x y ∧ -2 ≤ cNegAt T x y) {a b : Fin 4}
    (hcore : ∀ c : Fin 4, ∀ z : ℤ, z ≠ -1 → z ≠ 0 → evalHexDist T a c z = evalHexDist T b c z)
    (c0 cl : Fin 4)
    (hsmall : ∀ m ∈ ([2, 3, 4] : List ℕ),
      ((List.finRange m).all fun k ↦ (List.finRange 4).all fun c ↦
        decide (min (evalHexDist T a c k.val) (evalHexDist T a c ((k.val : ℤ) - m)) ≠
          min (evalHexDist T b c k.val) (evalHexDist T b c ((k.val : ℤ) - m))) ==
        decide ((k.val = 0 ∧ (c = c0 ∨ c = a ∨ c = b)) ∨ (k.val = m - 1 ∧ c = cl))) = true)
    (hbdy : ((List.finRange 4).all fun c ↦
      decide (evalHexDist T a c 0 ≤ 3 ∧ evalHexDist T b c 0 ≤ 3 ∧
        evalHexDist T a c (-1) ≤ 3 ∧ evalHexDist T b c (-1) ≤ 3 ∧
        ((evalHexDist T a c 0 ≠ evalHexDist T b c 0) ↔ (c = c0 ∨ c = a ∨ c = b)) ∧
        ((evalHexDist T a c (-1) ≠ evalHexDist T b c (-1)) ↔ c = cl))) = true)
    {m : ℕ} (hm : 2 ≤ m) {u v : RotSymmVert 6 m}
    (hu : rotSymmSixIsoStrip (hexChordedCycle i) hm u = (⟨0, by omega⟩, a))
    (hv : rotSymmSixIsoStrip (hexChordedCycle i) hm v = (⟨0, by omega⟩, b)) :
    (rotSymmGraph (hexChordedCycle i) m).localResolvingFinset s(u, v) =
      ({(⟨0, by omega⟩, c0), (⟨0, by omega⟩, a), (⟨0, by omega⟩, b),
        (⟨m - 1, by omega⟩, cl)} : Finset (Fin m × Fin 4)).map
        (rotSymmSixIsoStrip (hexChordedCycle i) hm).symm.toEquiv.toEmbedding := by
  refine localResolvingFinset_rotSymm_eq_of_strip hm a b hu hv fun k c ↦ ?_
  rw [hexStrip_dist_eq_min_of_isValidFor hval hm, hexStrip_dist_eq_min_of_isValidFor hval hm]
  have hmem : ((k, c) ∈ ({(⟨0, by omega⟩, c0), (⟨0, by omega⟩, a), (⟨0, by omega⟩, b),
      (⟨m - 1, by omega⟩, cl)} : Finset (Fin m × Fin 4))) ↔
      ((k.val = 0 ∧ (c = c0 ∨ c = a ∨ c = b)) ∨ (k.val = m - 1 ∧ c = cl)) := by
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
    have h0 : (k = ⟨0, by omega⟩) ↔ k.val = 0 := Fin.ext_iff
    have hl : (k = ⟨m - 1, by omega⟩) ↔ k.val = m - 1 := Fin.ext_iff
    rw [h0, hl]
    tauto
  rw [hmem]
  rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m) with rfl | rfl | rfl | hm5
  · have h := hsmall 2 (by simp)
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq,
      decide_eq_decide] at h
    exact h k c
  · have h := hsmall 3 (by simp)
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq,
      decide_eq_decide] at h
    exact h k c
  · have h := hsmall 4 (by simp)
    simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq,
      decide_eq_decide] at h
    exact h k c
  · simp only [List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq] at hbdy
    obtain ⟨ha0, hb0, ha1, hb1, hiff0, hiff1⟩ := hbdy c
    have hk := k.isLt
    rcases (by omega : k.val = 0 ∨ k.val = m - 1 ∨ (1 ≤ k.val ∧ k.val + 1 < m)) with
        hk0 | hkl | hmid
    · rw [hk0]; simp only [Nat.cast_zero, zero_sub]
      have ham := evalHexDist_ge_four_of_slope2 hs hc a c (Or.inl (by omega : -(m : ℤ) ≤ -3))
      have hbm := evalHexDist_ge_four_of_slope2 hs hc b c (Or.inl (by omega : -(m : ℤ) ≤ -3))
      rw [min_eq_left (by omega), min_eq_left (by omega), hiff0]
      exact ⟨fun h ↦ Or.inl ⟨trivial, h⟩, by rintro (⟨_, hc0⟩ | ⟨h0, _⟩); exacts [hc0, by omega]⟩
    · rw [hkl, show ((m - 1 : ℕ) : ℤ) - (m : ℤ) = -1 by omega]
      have ham :=
        evalHexDist_ge_four_of_slope2 hs hc a c (Or.inr (by omega : 3 ≤ ((m - 1 : ℕ) : ℤ)))
      have hbm :=
        evalHexDist_ge_four_of_slope2 hs hc b c (Or.inr (by omega : 3 ≤ ((m - 1 : ℕ) : ℤ)))
      rw [min_eq_right (by omega), min_eq_right (by omega), hiff1]
      exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩, by rintro (⟨h0, _⟩ | ⟨_, hcl⟩); exacts [by omega, hcl]⟩
    · rw [hcore c k.val (by omega) (by omega), hcore c ((k.val : ℤ) - m) (by omega) (by omega)]
      simp only [ne_self_iff_false, false_iff, not_or, not_and]; omega

/-- Exact resolving neighborhood $\mathcal{R}\{v_4^1, v_6^1\} = \{v_1^1, v_4^1, v_6^1, v_1^m\}$
in $\mathcal{G}^m(H_6)$ for all `m ≥ 2`. -/
theorem localResolvingFinset_hex6_v4_v6 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle6 m).localResolvingFinset
        s(rotSymmMk (⟨0, by omega⟩, 3), rotSymmMk (⟨0, by omega⟩, 5)) =
      {rotSymmMk (⟨0, by omega⟩, 0), rotSymmMk (⟨0, by omega⟩, 3),
       rotSymmMk (⟨0, by omega⟩, 5), rotSymmMk (⟨m - 1, by omega⟩, 0)} := by
  rw [← hexChordedCycle_five]
  rw [localResolvingFinset_hex_ends hexTableH6_valid (by decide) (by decide)
    evalHexDist_hexTableH6_eq 0 0 (by decide) (by decide) hm
    (strip_fwd_three 5 hm ⟨0, by omega⟩) (strip_fwd_five 5 hm ⟨0, by omega⟩)]
  simp only [Finset.map_insert, Finset.map_singleton, RelIso.coe_fn_toEquiv,
    Equiv.toEmbedding_apply, strip_symm_zero, strip_symm_one, strip_symm_three]

/-- Cardinality $|\mathcal{R}\{v_4^1, v_6^1\}| = 4$ in $\mathcal{G}^m(H_6)$ for `m ≥ 2`. -/
theorem card_localResolvingFinset_hex6_v4_v6 {m : ℕ} (hm : 2 ≤ m) :
    ((rotSymmGraph hexChordedCycle6 m).localResolvingFinset
      s(rotSymmMk (⟨0, by omega⟩, 3), rotSymmMk (⟨0, by omega⟩, 5))).card = 4 := by
  rw [localResolvingFinset_hex6_v4_v6 hm]
  exact card_four_rotSymm_strip hm (strip_fwd_zero 0 hm _) (strip_fwd_three 0 hm _)
    (strip_fwd_five 0 hm _) (strip_fwd_zero 0 hm _) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inl (by dsimp; omega)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))

/-- Exact resolving neighborhood $\mathcal{R}\{v_5^1, v_6^1\} = \{v_4^1, v_5^1, v_6^1, v_4^m\}$
in $\mathcal{G}^m(H_9)$ for all `m ≥ 2`. -/
theorem localResolvingFinset_hex9_v5_v6 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle9 m).localResolvingFinset
        s(rotSymmMk (⟨0, by omega⟩, 4), rotSymmMk (⟨0, by omega⟩, 5)) =
      {rotSymmMk (⟨0, by omega⟩, 3), rotSymmMk (⟨0, by omega⟩, 4),
       rotSymmMk (⟨0, by omega⟩, 5), rotSymmMk (⟨m - 1, by omega⟩, 3)} := by
  rw [← hexChordedCycle_eight]
  rw [localResolvingFinset_hex_ends hexTableH9_valid (by decide) (by decide)
    evalHexDist_hexTableH9_eq 1 1 (by decide) (by decide) hm
    (strip_fwd_four 8 hm ⟨0, by omega⟩) (strip_fwd_five 8 hm ⟨0, by omega⟩)]
  simp only [Finset.map_insert, Finset.map_singleton, RelIso.coe_fn_toEquiv,
    Equiv.toEmbedding_apply, strip_symm_one, strip_symm_two, strip_symm_three]

/-- Cardinality $|\mathcal{R}\{v_5^1, v_6^1\}| = 4$ in $\mathcal{G}^m(H_9)$ for `m ≥ 2`. -/
theorem card_localResolvingFinset_hex9_v5_v6 {m : ℕ} (hm : 2 ≤ m) :
    ((rotSymmGraph hexChordedCycle9 m).localResolvingFinset
      s(rotSymmMk (⟨0, by omega⟩, 4), rotSymmMk (⟨0, by omega⟩, 5))).card = 4 := by
  rw [localResolvingFinset_hex9_v5_v6 hm]
  exact card_four_rotSymm_strip hm (strip_fwd_three 0 hm _) (strip_fwd_four 0 hm _)
    (strip_fwd_five 0 hm _) (strip_fwd_three 0 hm _) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inl (by dsimp; omega)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))

/-- Exact resolving neighborhood $\mathcal{R}\{v_4^1, v_6^1\} = \{v_1^1, v_4^1, v_6^1, v_1^m\}$
in $\mathcal{G}^m(H_{14})$ for all `m ≥ 2`. -/
theorem localResolvingFinset_hex14_v4_v6 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle14 m).localResolvingFinset
        s(rotSymmMk (⟨0, by omega⟩, 3), rotSymmMk (⟨0, by omega⟩, 5)) =
      {rotSymmMk (⟨0, by omega⟩, 0), rotSymmMk (⟨0, by omega⟩, 3),
       rotSymmMk (⟨0, by omega⟩, 5), rotSymmMk (⟨m - 1, by omega⟩, 0)} := by
  rw [← hexChordedCycle_thirteen]
  rw [localResolvingFinset_hex_ends hexTableH14_valid (by decide) (by decide)
    evalHexDist_hexTableH14_eq 0 0 (by decide) (by decide) hm
    (strip_fwd_three 13 hm ⟨0, by omega⟩) (strip_fwd_five 13 hm ⟨0, by omega⟩)]
  simp only [Finset.map_insert, Finset.map_singleton, RelIso.coe_fn_toEquiv,
    Equiv.toEmbedding_apply, strip_symm_zero, strip_symm_one, strip_symm_three]

/-- Cardinality $|\mathcal{R}\{v_4^1, v_6^1\}| = 4$ in $\mathcal{G}^m(H_{14})$ for `m ≥ 2`. -/
theorem card_localResolvingFinset_hex14_v4_v6 {m : ℕ} (hm : 2 ≤ m) :
    ((rotSymmGraph hexChordedCycle14 m).localResolvingFinset
      s(rotSymmMk (⟨0, by omega⟩, 3), rotSymmMk (⟨0, by omega⟩, 5))).card = 4 := by
  rw [localResolvingFinset_hex14_v4_v6 hm]
  exact card_four_rotSymm_strip hm (strip_fwd_zero 0 hm _) (strip_fwd_three 0 hm _)
    (strip_fwd_five 0 hm _) (strip_fwd_zero 0 hm _) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inl (by dsimp; omega)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide))

/-- Exact resolving neighborhood $\mathcal{R}\{v_1^1, v_4^1\} = \{v_1^1, v_4^1, v_6^1, v_6^2\}$
in $\mathcal{G}^m(H_{16})$ for all `m ≥ 2`. -/
theorem localResolvingFinset_hex16_v1_v4 {m : ℕ} (hm : 2 ≤ m) :
    (rotSymmGraph hexChordedCycle16 m).localResolvingFinset
        s(rotSymmMk (⟨0, by omega⟩, 0), rotSymmMk (⟨0, by omega⟩, 3)) =
      {rotSymmMk (⟨0, by omega⟩, 0), rotSymmMk (⟨0, by omega⟩, 3),
       rotSymmMk (⟨0, by omega⟩, 5), rotSymmMk (⟨1, by omega⟩, 5)} := by
  rw [← hexChordedCycle_fifteen]
  have hS : (rotSymmGraph (hexChordedCycle 15) m).localResolvingFinset
      s(rotSymmMk (⟨0, by omega⟩, 0), rotSymmMk (⟨0, by omega⟩, 3)) =
      ({(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), (⟨0, by omega⟩, 3),
        (⟨1, by omega⟩, 3)} : Finset (Fin m × Fin 4)).map
        (rotSymmSixIsoStrip (hexChordedCycle 15) hm).symm.toEquiv.toEmbedding := by
    refine localResolvingFinset_rotSymm_eq_of_strip hm 0 1
      (strip_fwd_zero 15 hm ⟨0, by omega⟩) (strip_fwd_three 15 hm ⟨0, by omega⟩) fun k c ↦ ?_
    rw [hexStrip_dist_eq_min_of_isValidFor hexTableH16_valid hm,
      hexStrip_dist_eq_min_of_isValidFor hexTableH16_valid hm]
    have hmem : ((k, c) ∈ ({(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), (⟨0, by omega⟩, 3),
        (⟨1, by omega⟩, 3)} : Finset (Fin m × Fin 4))) ↔
        ((k.val = 0 ∧ (c = 0 ∨ c = 1 ∨ c = 3)) ∨ (k.val = 1 ∧ c = 3)) := by
      rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq]
      have h0 : (k = ⟨0, by omega⟩) ↔ k.val = 0 := Fin.ext_iff
      have h1 : (k = ⟨1, by omega⟩) ↔ k.val = 1 := Fin.ext_iff
      rw [h0, h1]
      tauto
    rw [hmem]
    have hsmall : ∀ n ∈ ([2, 3, 4] : List ℕ),
        ((List.finRange n).all fun k' ↦ (List.finRange 4).all fun c' ↦
          decide (min (evalHexDist hexTableH16 0 c' k'.val)
              (evalHexDist hexTableH16 0 c' ((k'.val : ℤ) - n)) ≠
            min (evalHexDist hexTableH16 1 c' k'.val)
              (evalHexDist hexTableH16 1 c' ((k'.val : ℤ) - n))) ==
          decide ((k'.val = 0 ∧ (c' = 0 ∨ c' = 1 ∨ c' = 3)) ∨
            (k'.val = 1 ∧ c' = 3))) = true := by
      decide
    rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4 ∨ 5 ≤ m) with rfl | rfl | rfl | hm5
    · have h := hsmall 2 (by simp)
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq,
        decide_eq_decide] at h
      exact h k c
    · have h := hsmall 3 (by simp)
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq,
        decide_eq_decide] at h
      exact h k c
    · have h := hsmall 4 (by simp)
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left, beq_iff_eq,
        decide_eq_decide] at h
      exact h k c
    · have hbdy : ((List.finRange 4).all fun c' ↦
          decide (evalHexDist hexTableH16 0 c' 0 ≤ 3 ∧ evalHexDist hexTableH16 1 c' 0 ≤ 3 ∧
            evalHexDist hexTableH16 0 c' 1 ≤ 3 ∧ evalHexDist hexTableH16 1 c' 1 ≤ 3 ∧
            ((evalHexDist hexTableH16 0 c' 0 ≠ evalHexDist hexTableH16 1 c' 0) ↔
              (c' = 0 ∨ c' = 1 ∨ c' = 3)) ∧
            ((evalHexDist hexTableH16 0 c' 1 ≠ evalHexDist hexTableH16 1 c' 1) ↔
              c' = 3))) = true := by
        decide
      simp only [List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq] at hbdy
      obtain ⟨ha0, hb0, ha1, hb1, hiff0, hiff1⟩ := hbdy c
      have hk := k.isLt
      rcases (by omega : k.val = 0 ∨ k.val = 1 ∨ 2 ≤ k.val) with hk0 | hk1 | hk2
      · rw [hk0]; simp only [Nat.cast_zero, zero_sub]
        have ham := evalHexDist_ge_four_of_slope2 (T := hexTableH16) (by decide) (by decide) 0 c
          (Or.inl (by omega : -(m : ℤ) ≤ -3))
        have hbm := evalHexDist_ge_four_of_slope2 (T := hexTableH16) (by decide) (by decide) 1 c
          (Or.inl (by omega : -(m : ℤ) ≤ -3))
        rw [min_eq_left (by omega), min_eq_left (by omega), hiff0]
        exact ⟨fun h ↦ Or.inl ⟨trivial, h⟩, by rintro (⟨_, hc0⟩ | ⟨h1, _⟩); exacts [hc0, by omega]⟩
      · rw [hk1]; simp only [Nat.cast_one]
        have ham := evalHexDist_ge_four_of_slope2 (T := hexTableH16) (by decide) (by decide) 0 c
          (Or.inl (by omega : 1 - (m : ℤ) ≤ -3))
        have hbm := evalHexDist_ge_four_of_slope2 (T := hexTableH16) (by decide) (by decide) 1 c
          (Or.inl (by omega : 1 - (m : ℤ) ≤ -3))
        rw [min_eq_left (by omega), min_eq_left (by omega), hiff1]
        exact ⟨fun h ↦ Or.inr ⟨trivial, h⟩, by rintro (⟨h0, _⟩ | ⟨_, h3⟩); exacts [by omega, h3]⟩
      · rw [evalHexDist_hexTableH16_eq c (by omega) (by omega),
          evalHexDist_hexTableH16_eq c (by omega) (by omega)]
        simp only [ne_self_iff_false, false_iff, not_or, not_and]; omega
  rw [hS]
  simp only [Finset.map_insert, Finset.map_singleton, RelIso.coe_fn_toEquiv,
    Equiv.toEmbedding_apply, strip_symm_zero, strip_symm_one, strip_symm_three]

/-- Cardinality $|\mathcal{R}\{v_1^1, v_4^1\}| = 4$ in $\mathcal{G}^m(H_{16})$ for `m ≥ 2`. -/
theorem card_localResolvingFinset_hex16_v1_v4 {m : ℕ} (hm : 2 ≤ m) :
    ((rotSymmGraph hexChordedCycle16 m).localResolvingFinset
      s(rotSymmMk (⟨0, by omega⟩, 0), rotSymmMk (⟨0, by omega⟩, 3))).card = 4 := by
  rw [localResolvingFinset_hex16_v1_v4 hm]
  exact card_four_rotSymm_strip hm (strip_fwd_zero 0 hm _) (strip_fwd_three 0 hm _)
    (strip_fwd_five 0 hm _) (strip_fwd_five 0 hm _) (Or.inr (by decide)) (Or.inr (by decide))
    (Or.inr (by decide)) (Or.inr (by decide)) (Or.inr (by decide)) (Or.inl (by dsimp; omega))

/-- Witness confirming that for `m ≥ 3`, the fourth resolving vertex of $v_1^1 v_4^1$ in
$\mathcal{G}^m(H_{16})$ is $v_6^2$ (`rotSymmMk (1, 5)`) and not $v_6^m$. -/
theorem notMem_localResolvingFinset_hex16_v1_v4_last {m : ℕ} (hm : 3 ≤ m) :
    rotSymmMk (⟨m - 1, by omega⟩, 5) ∉
      (rotSymmGraph hexChordedCycle16 m).localResolvingFinset
        s(rotSymmMk (⟨0, by omega⟩, 0), rotSymmMk (⟨0, by omega⟩, 3)) := by
  rw [localResolvingFinset_hex16_v1_v4 (by omega)]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h | h | h)
  · exact rotSymmMk_ne_of_strip_vals (by omega : 2 ≤ m)
      (strip_fwd_five 0 (by omega) ⟨m - 1, by omega⟩)
      (strip_fwd_zero 0 (by omega) ⟨0, by omega⟩) (Or.inr (by decide)) h
  · exact rotSymmMk_ne_of_strip_vals (by omega : 2 ≤ m)
      (strip_fwd_five 0 (by omega) ⟨m - 1, by omega⟩)
      (strip_fwd_three 0 (by omega) ⟨0, by omega⟩) (Or.inr (by decide)) h
  · exact rotSymmMk_ne_of_strip_vals (by omega : 2 ≤ m)
      (strip_fwd_five 0 (by omega) ⟨m - 1, by omega⟩)
      (strip_fwd_five 0 (by omega) ⟨0, by omega⟩) (Or.inl (by dsimp; omega)) h
  · exact rotSymmMk_ne_of_strip_vals (by omega : 2 ≤ m)
      (strip_fwd_five 0 (by omega) ⟨m - 1, by omega⟩)
      (strip_fwd_five 0 (by omega) ⟨1, by omega⟩) (Or.inl (by dsimp; omega)) h

end DistinguishedEdges

end Papers.arxiv_2105_07808
