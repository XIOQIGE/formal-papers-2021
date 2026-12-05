module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James East, Michael Hendriksen, Laurence
   Park, "On the enumeration of integer tetrahedra", arXiv:2112.00899,
   https://arxiv.org/abs/2112.00899. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00899.Realization

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diameter Bounds, Maximum Face-Perimeter, S₄-Orbits, and Stabilization

Diameter, edge, and maximum face-perimeter bounds, extremal and thin tetrahedral witnesses, the
explicit `24`-tuple `S₄`-orbit listing, and the linear stabilization realizability theorem near
the equilateral tetrahedron from East–Hendriksen–Park, *"On the enumeration of integer tetrahedra"*
(`arXiv:2112.00899`), under standard Lean axioms:

1. **Perimeter–diameter and edge bounds**: integer ceiling/floor equivalence
   `perim_diam_bounds_iff` (valid for all `n d : ℕ`), truncated natural-number division equivalence
   `perim_diam_bounds_nat_iff`, bounds on `IntegerTetrahedron` and `Tnd n d`, and the edge upper
   bounds `n - 5` and `(n - 3) / 3` on `Tn n`.
2. **Extremal and thin witness families**: uniqueness of `equilateralGraph d` at `n = 6d`, thin
   minimal-perimeter graphs `thinEqGraph d` and `thinAltGraph d` at `n = 3d + 3` (with orbit
   inequivalence for `d ≥ 3`), and `noLowerBoundGraph d` at `n = 4d + 2`, together with explicit
   refutations of the `⌈n/6⌉` edge lower bound for `d ≥ 2`.
3. **Maximum face-perimeter bounds**: `K4EdgeGraph.maxFacePerimeter` and
   `IntegerTetrahedron.maxFacePerimeter`, `Perm (Fin 4)` invariance, the unconditional equivalence
   `perim_maxFace_bounds_iff`, and ceiling/floor bounds for `IntegerTetrahedron` and `Tn n`.
4. **Explicit `S₄`-orbit tuple list**: `pairTupleList` of length `24` and orbit characterizations
   `mem_pairTupleList_iff` and `mem_pairTupleList_iff_typeD` via `typeDSubgroupThreeEquivPermFour`.
5. **Stabilization realizability theorem**: `condT2_T6_of_two_mul_sub_le_diameter` showing that
   every `K4EdgeGraph` of diameter `d ≥ 1` with `2 * (6 * d - perimeter) ≤ d` (i.e. `perimeter ≥
   5.5 * d`) satisfies `CondT2_T6` and hence is tetrahedrally realizable, complemented by the
   non-realizable boundary witness `stableFailureGraph29` at `d = 29`, `n = 146 = 6 * 29 - 28`.

## Main declarations

- `perim_diam_bounds_iff`, `perim_diam_bounds_nat_iff`,
  `IntegerTetrahedron.three_mul_diameter_add_three_le_perimeter`,
  `IntegerTetrahedron.perimeter_le_six_mul_diameter`, `Tnd_nonempty_bounds`,
  `Tn_edge_le_perim_sub_five`, `Tn_edge_le_perim_sub_three_div_three`
- `equilateralGraph`, `equilateralGraph_mem_Tnd`, `Tnd_six_mul_eq_equilateralGraph`,
  `thinEqGraph`, `thinEqGraph_mem_Tnd`, `thinAltGraph`, `thinAltGraph_mem_Tnd`,
  `thinAltGraph_not_perm_orbit_thinEqGraph`, `noLowerBoundGraph`, `noLowerBoundGraph_mem_Tnd`,
  `thinEqGraph_edge_lt_ceil_perim_div_six`, `noLowerBoundGraph_edge_lt_ceil_perim_div_six`
- `K4EdgeGraph.maxFacePerimeter`, `K4EdgeGraph.smul_maxFacePerimeter`,
  `IntegerTetrahedron.maxFacePerimeter`, `perim_maxFace_bounds_iff`,
  `IntegerTetrahedron.three_mul_maxFacePerimeter_add_three_le_two_mul_perimeter`,
  `IntegerTetrahedron.perimeter_le_two_mul_maxFacePerimeter`
- `pairTupleList`, `pairTupleList_length`, `mem_pairTupleList_iff`,
  `mem_pairTupleList_iff_typeD`
- `condT2_T6_of_two_mul_sub_le_diameter`, `two_mul_sub_le_iff_eleven_mul_le`,
  `stableFailureGraph29`, `stableFailureGraph29_properties`

## Source correspondence

- Section :
  - Explicit `S₄`-orbit enumeration : `pairTupleList`, `pairTupleList_length`,
    `mem_pairTupleList_iff`, `mem_pairTupleList_iff_typeD`.
  - Elementary edge bound `n - 5`: `Tn_edge_add_five_le_perim`, `Tn_edge_le_perim_sub_five`.
  - Lemma : `perim_diam_bounds_iff`, `perim_diam_bounds_nat_iff`,
    `IntegerTetrahedron.three_mul_diameter_add_three_le_perimeter`,
    `IntegerTetrahedron.perimeter_le_six_mul_diameter`, `Tnd_nonempty_bounds`,
    `Tn_edge_le_perim_sub_three_div_three`.
  - Remarks after Lemma : `equilateralGraph`, `Tnd_six_mul_eq_equilateralGraph`,
    `thinEqGraph`, `thinAltGraph`, `thinAltGraph_not_perm_orbit_thinEqGraph`,
    `noLowerBoundGraph`, `thinEqGraph_edge_lt_ceil_perim_div_six`,
    `noLowerBoundGraph_edge_lt_ceil_perim_div_six`.
  - Lemma : `K4EdgeGraph.maxFacePerimeter`, `IntegerTetrahedron.maxFacePerimeter`,
    `perim_maxFace_bounds_iff`,
    `IntegerTetrahedron.three_mul_maxFacePerimeter_add_three_le_two_mul_perimeter`,
    `IntegerTetrahedron.perimeter_le_two_mul_maxFacePerimeter`, and `Tn` analogues.
- Section :
  - Realizability sufficient condition near the equilateral tetrahedron:
    `condT2_T6_of_two_mul_sub_le_diameter`; boundary obstruction at `d = 29`, `n = 146`:
    `stableFailureGraph29`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_00899

/-! ### 1. Perimeter–diameter bounds and edge upper bounds -/

/-- Equivalence between the linear perimeter–diameter inequalities `3 * d + 3 ≤ n ≤ 6 * d` and
their integer ceiling/floor form `⌈n / 6⌉ ≤ d ≤ ⌊(n - 3) / 3⌋`, valid for all `n d : ℕ`. -/
theorem perim_diam_bounds_iff (n d : ℕ) :
    (3 * d + 3 ≤ n ∧ n ≤ 6 * d) ↔
      Int.ceil ((n : ℝ) / 6) ≤ (d : ℤ) ∧ (d : ℤ) ≤ Int.floor (((n : ℝ) - 3) / 3) := by
  rw [Int.ceil_le, Int.le_floor]
  constructor
  · rintro ⟨h1, h2⟩
    have h1r : 3 * (d : ℝ) + 3 ≤ (n : ℝ) := by exact_mod_cast h1
    have h2r : (n : ℝ) ≤ 6 * (d : ℝ) := by exact_mod_cast h2
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  · rintro ⟨h2, h1⟩
    push_cast at h1 h2
    have h1' : 3 * (d : ℝ) + 3 ≤ (n : ℝ) := by linarith
    have h2' : (n : ℝ) ≤ 6 * (d : ℝ) := by linarith
    exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩

/-- Truncated natural-number division equivalence for `3 * d + 3 ≤ n ≤ 6 * d` when `3 ≤ n`. -/
theorem perim_diam_bounds_nat_iff {n d : ℕ} (hn : 3 ≤ n) :
    (3 * d + 3 ≤ n ∧ n ≤ 6 * d) ↔ (n + 5) / 6 ≤ d ∧ d ≤ (n - 3) / 3 := by
  omega

/-- The perimeter of any `K4EdgeGraph` is at most six times its diameter. -/
theorem K4EdgeGraph.perimeter_le_six_mul_diameter (G : K4EdgeGraph) :
    G.perimeter ≤ 6 * G.diameter := by
  rw [K4EdgeGraph.perimeter_def, K4EdgeGraph.diameter_def]
  omega

/-- Under the face triangle conditions `(T2)`–`(T5)`, `3 * G.diameter + 3 ≤ G.perimeter`. -/
theorem K4EdgeGraph.three_mul_diameter_add_three_le_perimeter {G : K4EdgeGraph}
    (h2 : CondT2 G) (h3 : CondT3 G) (h4 : CondT4 G) (h5 : CondT5 G) :
    3 * G.diameter + 3 ≤ G.perimeter := by
  rw [condT2_def] at h2; rw [condT3_def] at h3
  rw [condT4_def] at h4; rw [condT5_def] at h5
  have hA_le : G.A ≤ G.diameter := G.edge_le_diameter 1 2
  have hB_le : G.B ≤ G.diameter := G.edge_le_diameter 0 2
  have hC_le : G.C ≤ G.diameter := G.edge_le_diameter 0 1
  have ha_le : G.a ≤ G.diameter := G.edge_le_diameter 0 3
  have hb_le : G.b ≤ G.diameter := G.edge_le_diameter 1 3
  have hc_le : G.c ≤ G.diameter := G.edge_le_diameter 2 3
  have hA := G.hA; have hB := G.hB; have hC := G.hC
  have ha := G.ha; have hb := G.hb; have hc := G.hc
  have hcases : G.diameter = G.A ∨ G.diameter = G.B ∨ G.diameter = G.C ∨
      G.diameter = G.a ∨ G.diameter = G.b ∨ G.diameter = G.c := by
    rw [K4EdgeGraph.diameter_def]; omega
  rw [K4EdgeGraph.perimeter_def]
  rcases hcases with h | h | h | h | h | h <;> omega

/-- For any integer tetrahedron `T`, `3 * T.diameter + 3 ≤ T.perimeter`. -/
theorem IntegerTetrahedron.three_mul_diameter_add_three_le_perimeter (T : IntegerTetrahedron) :
    3 * T.diameter + 3 ≤ T.perimeter := by
  have h26 : CondT2_T6 T.toK4EdgeGraph :=
    (exists_integerTetrahedron_iff_T2_T6 T.toK4EdgeGraph).mp ⟨T, rfl⟩
  rw [← T.toK4EdgeGraph_diameter, ← T.toK4EdgeGraph_perimeter]
  exact T.toK4EdgeGraph.three_mul_diameter_add_three_le_perimeter
    h26.1 h26.2.1 h26.2.2.1 h26.2.2.2.1

/-- For any integer tetrahedron `T`, `T.perimeter ≤ 6 * T.diameter`. -/
theorem IntegerTetrahedron.perimeter_le_six_mul_diameter (T : IntegerTetrahedron) :
    T.perimeter ≤ 6 * T.diameter := by
  rw [← T.toK4EdgeGraph_diameter, ← T.toK4EdgeGraph_perimeter]
  exact T.toK4EdgeGraph.perimeter_le_six_mul_diameter

/-- Integer ceiling lower bound `⌈T.perimeter / 6⌉ ≤ T.diameter` on any integer tetrahedron. -/
theorem IntegerTetrahedron.ceil_perimeter_div_six_le_diameter (T : IntegerTetrahedron) :
    Int.ceil ((T.perimeter : ℝ) / 6) ≤ (T.diameter : ℤ) :=
  ((perim_diam_bounds_iff T.perimeter T.diameter).mp
    ⟨T.three_mul_diameter_add_three_le_perimeter, T.perimeter_le_six_mul_diameter⟩).1

/-- Integer floor upper bound `T.diameter ≤ ⌊(T.perimeter - 3) / 3⌋` on any integer
tetrahedron. -/
theorem IntegerTetrahedron.diameter_le_floor_perimeter_sub_three_div_three
    (T : IntegerTetrahedron) :
    (T.diameter : ℤ) ≤ Int.floor (((T.perimeter : ℝ) - 3) / 3) :=
  ((perim_diam_bounds_iff T.perimeter T.diameter).mp
    ⟨T.three_mul_diameter_add_three_le_perimeter, T.perimeter_le_six_mul_diameter⟩).2

/-- Combined ceiling/floor diameter bounds on an integer tetrahedron. -/
theorem IntegerTetrahedron.diameter_bounds (T : IntegerTetrahedron) :
    Int.ceil ((T.perimeter : ℝ) / 6) ≤ (T.diameter : ℤ) ∧
      (T.diameter : ℤ) ≤ Int.floor (((T.perimeter : ℝ) - 3) / 3) :=
  ⟨T.ceil_perimeter_div_six_le_diameter, T.diameter_le_floor_perimeter_sub_three_div_three⟩

/-- Natural-division diameter bounds `(T.perimeter + 5) / 6 ≤ T.diameter ≤ (T.perimeter - 3) / 3`.
-/
theorem IntegerTetrahedron.diameter_nat_bounds (T : IntegerTetrahedron) :
    (T.perimeter + 5) / 6 ≤ T.diameter ∧ T.diameter ≤ (T.perimeter - 3) / 3 := by
  have h1 := T.three_mul_diameter_add_three_le_perimeter
  have h2 := T.perimeter_le_six_mul_diameter
  exact (perim_diam_bounds_nat_iff (by omega)).mp ⟨h1, h2⟩

/-- Whenever `Tnd n d` is nonempty, `3 * d + 3 ≤ n ≤ 6 * d` and `⌈n / 6⌉ ≤ d ≤ ⌊(n - 3) / 3⌋`.
-/
theorem Tnd_nonempty_bounds {n d : ℕ} (h : Nonempty (Tnd n d)) :
    (3 * d + 3 ≤ n ∧ n ≤ 6 * d) ∧
      (Int.ceil ((n : ℝ) / 6) ≤ (d : ℤ) ∧ (d : ℤ) ≤ Int.floor (((n : ℝ) - 3) / 3)) := by
  obtain ⟨G⟩ := h
  obtain ⟨T, hT, hp, hd⟩ := (mem_Tnd_iff_exists_integerTetrahedron n d G.1).mp G.2
  subst hp; subst hd
  have hlin : 3 * T.diameter + 3 ≤ T.perimeter ∧ T.perimeter ≤ 6 * T.diameter :=
    ⟨T.three_mul_diameter_add_three_le_perimeter, T.perimeter_le_six_mul_diameter⟩
  exact ⟨hlin, (perim_diam_bounds_iff T.perimeter T.diameter).mp hlin⟩

/-- Natural-division bounds for nonempty `Tnd n d`. -/
theorem Tnd_nonempty_nat_bounds {n d : ℕ} (h : Nonempty (Tnd n d)) :
    (n + 5) / 6 ≤ d ∧ d ≤ (n - 3) / 3 := by
  have hlin := (Tnd_nonempty_bounds h).1
  exact (perim_diam_bounds_nat_iff (by omega)).mp hlin

/-- Every edge label of a graph `G : Tn n` satisfies `G.1.edge i j + 5 ≤ n`. -/
theorem Tn_edge_add_five_le_perim {n : ℕ} (G : Tn n) (i j : Fin 4) :
    G.1.edge i j + 5 ≤ n := by
  have hp := G.2.1
  rw [condT1_def, K4EdgeGraph.perimeter_def] at hp
  have hA := G.1.hA; have hB := G.1.hB; have hC := G.1.hC
  have ha := G.1.ha; have hb := G.1.hb; have hc := G.1.hc
  fin_cases i <;> fin_cases j <;> simp <;> omega

/-- Every edge label of a graph `G : Tn n` is at most `n - 5`. -/
theorem Tn_edge_le_perim_sub_five {n : ℕ} (G : Tn n) (i j : Fin 4) :
    G.1.edge i j ≤ n - 5 := by
  have h := Tn_edge_add_five_le_perim G i j
  omega

/-- Every edge label of a graph `G : Tn n` satisfies `3 * G.1.edge i j + 3 ≤ n`. -/
theorem Tn_three_mul_edge_add_three_le_perim {n : ℕ} (G : Tn n) (i j : Fin 4) :
    3 * G.1.edge i j + 3 ≤ n := by
  have hp : G.1.perimeter = n := G.2.1
  have h26 := G.2.2
  have hbound := G.1.three_mul_diameter_add_three_le_perimeter
    h26.1 h26.2.1 h26.2.2.1 h26.2.2.2.1
  have hedge := G.1.edge_le_diameter i j
  omega

/-- Every edge label of a graph `G : Tn n` is at most `(n - 3) / 3`. -/
theorem Tn_edge_le_perim_sub_three_div_three {n : ℕ} (G : Tn n) (i j : Fin 4) :
    G.1.edge i j ≤ (n - 3) / 3 := by
  have h := Tn_three_mul_edge_add_three_le_perim G i j
  omega

/-- Integer floor upper bound `G.1.edge i j ≤ ⌊(n - 3) / 3⌋` for every edge of `G : Tn n`. -/
theorem Tn_edge_le_floor_perim_sub_three_div_three {n : ℕ} (G : Tn n) (i j : Fin 4) :
    (G.1.edge i j : ℤ) ≤ Int.floor (((n : ℝ) - 3) / 3) := by
  rw [Int.le_floor]
  have h : (3 * (G.1.edge i j : ℝ) + 3) ≤ (n : ℝ) := by
    exact_mod_cast Tn_three_mul_edge_add_three_le_perim G i j
  push_cast; linarith

/-! ### 2. Equilateral, thin, and no-lower-bound witness graphs -/

/-- The equilateral `K4EdgeGraph` with all six edges equal to `d ≥ 1`. -/
@[expose] def equilateralGraph (d : ℕ) (hd : 1 ≤ d) : K4EdgeGraph :=
  ⟨d, d, d, d, d, d, hd, hd, hd, hd, hd, hd⟩

theorem equilateralGraph_def (d : ℕ) (hd : 1 ≤ d) :
    equilateralGraph d hd = ⟨d, d, d, d, d, d, hd, hd, hd, hd, hd, hd⟩ := rfl

@[simp, grind =] theorem equilateralGraph_A (d : ℕ) (hd : 1 ≤ d) :
    (equilateralGraph d hd).A = d := rfl
@[simp, grind =] theorem equilateralGraph_B (d : ℕ) (hd : 1 ≤ d) :
    (equilateralGraph d hd).B = d := rfl
@[simp, grind =] theorem equilateralGraph_C (d : ℕ) (hd : 1 ≤ d) :
    (equilateralGraph d hd).C = d := rfl
@[simp, grind =] theorem equilateralGraph_a (d : ℕ) (hd : 1 ≤ d) :
    (equilateralGraph d hd).a = d := rfl
@[simp, grind =] theorem equilateralGraph_b (d : ℕ) (hd : 1 ≤ d) :
    (equilateralGraph d hd).b = d := rfl
@[simp, grind =] theorem equilateralGraph_c (d : ℕ) (hd : 1 ≤ d) :
    (equilateralGraph d hd).c = d := rfl
@[simp, grind =] theorem equilateralGraph_perimeter (d : ℕ) (hd : 1 ≤ d) :
    (equilateralGraph d hd).perimeter = 6 * d := by
  rw [K4EdgeGraph.perimeter_def]; simp; omega
@[simp, grind =] theorem equilateralGraph_diameter (d : ℕ) (hd : 1 ≤ d) :
    (equilateralGraph d hd).diameter = d := by
  rw [K4EdgeGraph.diameter_def]; simp

/-- For every `d ≥ 1`, `equilateralGraph d hd` belongs to `Tnd (6 * d) d`. -/
theorem equilateralGraph_mem_Tnd (d : ℕ) (hd : 1 ≤ d) :
    CondT1 (6 * d) (equilateralGraph d hd) ∧
      CondT1' d (equilateralGraph d hd) ∧ CondT2_T6 (equilateralGraph d hd) := by
  refine ⟨equilateralGraph_perimeter d hd, equilateralGraph_diameter d hd, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [condT2_def]; omega
  · simp [condT3_def]; omega
  · simp [condT4_def]; omega
  · simp [condT5_def]; omega
  · rw [condT6_iff_condT6Int, condT6Int_def]
    simp only [equilateralGraph_A, equilateralGraph_B, equilateralGraph_C,
      equilateralGraph_a, equilateralGraph_b, equilateralGraph_c]
    have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd
    have hlhs : (2 * (d : ℤ) ^ 2 * ((d : ℤ) ^ 2 - (d : ℤ) ^ 2 - (d : ℤ) ^ 2) +
        ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2) *
          ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2)) ^ 2 = (d : ℤ) ^ 8 := by ring
    have hrhs : (4 * (d : ℤ) ^ 2 * (d : ℤ) ^ 2 -
        ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2) *
        (4 * (d : ℤ) ^ 2 * (d : ℤ) ^ 2 -
          ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2) = 9 * (d : ℤ) ^ 8 := by ring
    rw [hlhs, hrhs]
    have hd8 : (1 : ℤ) ≤ (d : ℤ) ^ 8 := one_le_pow₀ hdZ
    linarith

/-- Uniqueness at maximum perimeter `n = 6 * d`: every graph in `Tnd (6 * d) d` equals
`equilateralGraph d hd`. -/
theorem Tnd_six_mul_eq_equilateralGraph {d : ℕ} (hd : 1 ≤ d) (G : Tnd (6 * d) d) :
    G.1 = equilateralGraph d hd := by
  have hp : G.1.perimeter = 6 * d := G.2.1
  have hdiam : G.1.diameter = d := G.2.2.1
  rw [K4EdgeGraph.perimeter_def] at hp
  rw [K4EdgeGraph.diameter_def] at hdiam
  ext <;> simp only [equilateralGraph_A, equilateralGraph_B, equilateralGraph_C,
    equilateralGraph_a, equilateralGraph_b, equilateralGraph_c] <;> omega

/-- Thin tetrahedral graph `[(1, d), (1, d), (1, d)]` of diameter `d ≥ 1` and perimeter `3d + 3`.
-/
@[expose] def thinEqGraph (d : ℕ) (hd : 1 ≤ d) : K4EdgeGraph :=
  ⟨1, 1, 1, d, d, d, by decide, by decide, by decide, hd, hd, hd⟩

theorem thinEqGraph_def (d : ℕ) (hd : 1 ≤ d) :
    thinEqGraph d hd = ⟨1, 1, 1, d, d, d, by decide, by decide, by decide, hd, hd, hd⟩ := rfl

@[simp, grind =] theorem thinEqGraph_A (d : ℕ) (hd : 1 ≤ d) : (thinEqGraph d hd).A = 1 := rfl
@[simp, grind =] theorem thinEqGraph_B (d : ℕ) (hd : 1 ≤ d) : (thinEqGraph d hd).B = 1 := rfl
@[simp, grind =] theorem thinEqGraph_C (d : ℕ) (hd : 1 ≤ d) : (thinEqGraph d hd).C = 1 := rfl
@[simp, grind =] theorem thinEqGraph_a (d : ℕ) (hd : 1 ≤ d) : (thinEqGraph d hd).a = d := rfl
@[simp, grind =] theorem thinEqGraph_b (d : ℕ) (hd : 1 ≤ d) : (thinEqGraph d hd).b = d := rfl
@[simp, grind =] theorem thinEqGraph_c (d : ℕ) (hd : 1 ≤ d) : (thinEqGraph d hd).c = d := rfl
@[simp, grind =] theorem thinEqGraph_perimeter (d : ℕ) (hd : 1 ≤ d) :
    (thinEqGraph d hd).perimeter = 3 * d + 3 := by
  rw [K4EdgeGraph.perimeter_def]; simp; omega
@[simp, grind =] theorem thinEqGraph_diameter (d : ℕ) (hd : 1 ≤ d) :
    (thinEqGraph d hd).diameter = d := by
  rw [K4EdgeGraph.diameter_def]; simp; omega

/-- For every `d ≥ 1`, `thinEqGraph d hd` belongs to `Tnd (3 * d + 3) d`. -/
theorem thinEqGraph_mem_Tnd (d : ℕ) (hd : 1 ≤ d) :
    CondT1 (3 * d + 3) (thinEqGraph d hd) ∧
      CondT1' d (thinEqGraph d hd) ∧ CondT2_T6 (thinEqGraph d hd) := by
  refine ⟨thinEqGraph_perimeter d hd, thinEqGraph_diameter d hd, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [condT2_def]
  · simp [condT3_def]; omega
  · simp [condT4_def]; omega
  · simp [condT5_def]; omega
  · rw [condT6_iff_condT6Int, condT6Int_def]
    simp only [thinEqGraph_A, thinEqGraph_B, thinEqGraph_C,
      thinEqGraph_a, thinEqGraph_b, thinEqGraph_c]
    have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd
    have hlhs : (2 * ((1 : ℕ) : ℤ) ^ 2 * ((d : ℤ) ^ 2 - ((1 : ℕ) : ℤ) ^ 2 - (d : ℤ) ^ 2) +
        (((1 : ℕ) : ℤ) ^ 2 + ((1 : ℕ) : ℤ) ^ 2 - ((1 : ℕ) : ℤ) ^ 2) *
          (((1 : ℕ) : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2)) ^ 2 = 1 := by norm_num
    have hrhs : (4 * ((1 : ℕ) : ℤ) ^ 2 * ((1 : ℕ) : ℤ) ^ 2 -
        (((1 : ℕ) : ℤ) ^ 2 + ((1 : ℕ) : ℤ) ^ 2 - ((1 : ℕ) : ℤ) ^ 2) ^ 2) *
        (4 * ((1 : ℕ) : ℤ) ^ 2 * (d : ℤ) ^ 2 -
          (((1 : ℕ) : ℤ) ^ 2 + (d : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2) =
        3 * (4 * (d : ℤ) ^ 2 - 1) := by ring
    rw [hlhs, hrhs]
    nlinarith

/-- Second thin tetrahedral family `[(1, d), (2, d - 1), (2, d - 1)]` of diameter `d ≥ 2` and
perimeter `3d + 3`. -/
@[expose] def thinAltGraph (d : ℕ) (hd : 2 ≤ d) : K4EdgeGraph :=
  ⟨1, 2, 2, d, d - 1, d - 1, by decide, by decide, by decide, by omega, by omega, by omega⟩

theorem thinAltGraph_def (d : ℕ) (hd : 2 ≤ d) : thinAltGraph d hd =
    ⟨1, 2, 2, d, d - 1, d - 1, by decide, by decide, by decide, by omega, by omega, by omega⟩ :=
  rfl

@[simp, grind =] theorem thinAltGraph_A (d : ℕ) (hd : 2 ≤ d) : (thinAltGraph d hd).A = 1 := rfl
@[simp, grind =] theorem thinAltGraph_B (d : ℕ) (hd : 2 ≤ d) : (thinAltGraph d hd).B = 2 := rfl
@[simp, grind =] theorem thinAltGraph_C (d : ℕ) (hd : 2 ≤ d) : (thinAltGraph d hd).C = 2 := rfl
@[simp, grind =] theorem thinAltGraph_a (d : ℕ) (hd : 2 ≤ d) : (thinAltGraph d hd).a = d := rfl
@[simp, grind =] theorem thinAltGraph_b (d : ℕ) (hd : 2 ≤ d) :
    (thinAltGraph d hd).b = d - 1 := rfl
@[simp, grind =] theorem thinAltGraph_c (d : ℕ) (hd : 2 ≤ d) :
    (thinAltGraph d hd).c = d - 1 := rfl
@[simp, grind =] theorem thinAltGraph_perimeter (d : ℕ) (hd : 2 ≤ d) :
    (thinAltGraph d hd).perimeter = 3 * d + 3 := by
  rw [K4EdgeGraph.perimeter_def]; simp; omega
@[simp, grind =] theorem thinAltGraph_diameter (d : ℕ) (hd : 2 ≤ d) :
    (thinAltGraph d hd).diameter = d := by
  rw [K4EdgeGraph.diameter_def]; simp; omega

/-- For every `d ≥ 2`, `thinAltGraph d hd` belongs to `Tnd (3 * d + 3) d`. -/
theorem thinAltGraph_mem_Tnd (d : ℕ) (hd : 2 ≤ d) :
    CondT1 (3 * d + 3) (thinAltGraph d hd) ∧
      CondT1' d (thinAltGraph d hd) ∧ CondT2_T6 (thinAltGraph d hd) := by
  refine ⟨thinAltGraph_perimeter d hd, thinAltGraph_diameter d hd, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [condT2_def]
  · simp [condT3_def]; omega
  · simp [condT4_def]; omega
  · simp [condT5_def]; omega
  · rw [condT6_iff_condT6Int, condT6Int_def]
    simp only [thinAltGraph_A, thinAltGraph_B, thinAltGraph_C,
      thinAltGraph_a, thinAltGraph_b, thinAltGraph_c]
    have hsub : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1 := Int.ofNat_sub (by omega)
    rw [hsub]
    have hlhs : (2 * ((1 : ℕ) : ℤ) ^ 2 * ((d : ℤ) ^ 2 - ((2 : ℕ) : ℤ) ^ 2 - ((d : ℤ) - 1) ^ 2) +
        (((1 : ℕ) : ℤ) ^ 2 + ((2 : ℕ) : ℤ) ^ 2 - ((2 : ℕ) : ℤ) ^ 2) *
          (((1 : ℕ) : ℤ) ^ 2 + ((d : ℤ) - 1) ^ 2 - ((d : ℤ) - 1) ^ 2)) ^ 2 =
        (4 * (d : ℤ) - 9) ^ 2 := by ring
    have hrhs : (4 * ((1 : ℕ) : ℤ) ^ 2 * ((2 : ℕ) : ℤ) ^ 2 -
        (((1 : ℕ) : ℤ) ^ 2 + ((2 : ℕ) : ℤ) ^ 2 - ((2 : ℕ) : ℤ) ^ 2) ^ 2) *
        (4 * ((1 : ℕ) : ℤ) ^ 2 * ((d : ℤ) - 1) ^ 2 -
          (((1 : ℕ) : ℤ) ^ 2 + ((d : ℤ) - 1) ^ 2 - ((d : ℤ) - 1) ^ 2) ^ 2) =
        15 * (4 * ((d : ℤ) - 1) ^ 2 - 1) := by ring
    rw [hlhs, hrhs]
    have hdiff : 15 * (4 * ((d : ℤ) - 1) ^ 2 - 1) - (4 * (d : ℤ) - 9) ^ 2 =
        4 * (11 * (d : ℤ) ^ 2 - 12 * (d : ℤ) - 9) := by ring
    have hpos : 0 < 11 * (d : ℤ) ^ 2 - 12 * (d : ℤ) - 9 := by
      have hdZ : (2 : ℤ) ≤ d := by exact_mod_cast hd
      nlinarith
    linarith

/-- For `d ≥ 3`, `thinAltGraph d` is not in the `Perm (Fin 4)` orbit of `thinEqGraph d`. -/
theorem thinAltGraph_not_perm_orbit_thinEqGraph {d : ℕ} (hd : 3 ≤ d) :
    ¬ ∃ σ : Equiv.Perm (Fin 4), σ • thinEqGraph d (by omega) = thinAltGraph d (by omega) := by
  rintro ⟨σ, hσ⟩
  have hB : (σ • thinEqGraph d (by omega)).B = (thinAltGraph d (by omega)).B :=
    congrArg K4EdgeGraph.B hσ
  rw [K4EdgeGraph.smul_B, thinAltGraph_B] at hB
  have hne : σ⁻¹ 0 ≠ σ⁻¹ 2 := σ⁻¹.injective.ne (by decide)
  have hedge : ∀ i j : Fin 4, i ≠ j →
      (thinEqGraph d (by omega)).edge i j = 1 ∨ (thinEqGraph d (by omega)).edge i j = d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [K4EdgeGraph.edge_def]
  rcases hedge (σ⁻¹ 0) (σ⁻¹ 2) hne with h1 | hd_eq <;> omega

/-- At the threshold `d = 2`, `thinAltGraph 2` lies in the `Perm (Fin 4)` orbit of `thinEqGraph 2`.
-/
theorem thinAltGraph_two_mem_perm_orbit :
    (Equiv.swap (0 : Fin 4) 3 * Equiv.swap 1 2) • thinEqGraph 2 (by omega) =
      thinAltGraph 2 (by omega) := by
  rw [K4EdgeGraph.swap03_swap12_smul]
  ext <;> simp

/-- Witness graph `[(d, d), (d, d), (1, 1)]` of diameter `d ≥ 1` and perimeter `4d + 2` having an
edge of length `1`. -/
@[expose] def noLowerBoundGraph (d : ℕ) (hd : 1 ≤ d) : K4EdgeGraph :=
  ⟨d, d, 1, d, d, 1, hd, hd, by decide, hd, hd, by decide⟩

theorem noLowerBoundGraph_def (d : ℕ) (hd : 1 ≤ d) :
    noLowerBoundGraph d hd = ⟨d, d, 1, d, d, 1, hd, hd, by decide, hd, hd, by decide⟩ := rfl

@[simp, grind =] theorem noLowerBoundGraph_A (d : ℕ) (hd : 1 ≤ d) :
    (noLowerBoundGraph d hd).A = d := rfl
@[simp, grind =] theorem noLowerBoundGraph_B (d : ℕ) (hd : 1 ≤ d) :
    (noLowerBoundGraph d hd).B = d := rfl
@[simp, grind =] theorem noLowerBoundGraph_C (d : ℕ) (hd : 1 ≤ d) :
    (noLowerBoundGraph d hd).C = 1 := rfl
@[simp, grind =] theorem noLowerBoundGraph_a (d : ℕ) (hd : 1 ≤ d) :
    (noLowerBoundGraph d hd).a = d := rfl
@[simp, grind =] theorem noLowerBoundGraph_b (d : ℕ) (hd : 1 ≤ d) :
    (noLowerBoundGraph d hd).b = d := rfl
@[simp, grind =] theorem noLowerBoundGraph_c (d : ℕ) (hd : 1 ≤ d) :
    (noLowerBoundGraph d hd).c = 1 := rfl
@[simp, grind =] theorem noLowerBoundGraph_perimeter (d : ℕ) (hd : 1 ≤ d) :
    (noLowerBoundGraph d hd).perimeter = 4 * d + 2 := by
  rw [K4EdgeGraph.perimeter_def]; simp; omega
@[simp, grind =] theorem noLowerBoundGraph_diameter (d : ℕ) (hd : 1 ≤ d) :
    (noLowerBoundGraph d hd).diameter = d := by
  rw [K4EdgeGraph.diameter_def]; simp; omega

/-- For every `d ≥ 1`, `noLowerBoundGraph d hd` belongs to `Tnd (4 * d + 2) d`. -/
theorem noLowerBoundGraph_mem_Tnd (d : ℕ) (hd : 1 ≤ d) :
    CondT1 (4 * d + 2) (noLowerBoundGraph d hd) ∧
      CondT1' d (noLowerBoundGraph d hd) ∧ CondT2_T6 (noLowerBoundGraph d hd) := by
  refine ⟨noLowerBoundGraph_perimeter d hd, noLowerBoundGraph_diameter d hd, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [condT2_def]; omega
  · simp [condT3_def]; omega
  · simp [condT4_def]; omega
  · simp [condT5_def]; omega
  · rw [condT6_iff_condT6Int, condT6Int_def]
    simp only [noLowerBoundGraph_A, noLowerBoundGraph_B, noLowerBoundGraph_C,
      noLowerBoundGraph_a, noLowerBoundGraph_b, noLowerBoundGraph_c]
    have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd
    have hlhs : (2 * (d : ℤ) ^ 2 * ((d : ℤ) ^ 2 - (d : ℤ) ^ 2 - ((1 : ℕ) : ℤ) ^ 2) +
        ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - ((1 : ℕ) : ℤ) ^ 2) *
          ((d : ℤ) ^ 2 + ((1 : ℕ) : ℤ) ^ 2 - (d : ℤ) ^ 2)) ^ 2 = 1 := by ring
    have hrhs : (4 * (d : ℤ) ^ 2 * (d : ℤ) ^ 2 -
        ((d : ℤ) ^ 2 + (d : ℤ) ^ 2 - ((1 : ℕ) : ℤ) ^ 2) ^ 2) *
        (4 * (d : ℤ) ^ 2 * ((1 : ℕ) : ℤ) ^ 2 -
          ((d : ℤ) ^ 2 + ((1 : ℕ) : ℤ) ^ 2 - (d : ℤ) ^ 2) ^ 2) =
        (4 * (d : ℤ) ^ 2 - 1) ^ 2 := by ring
    rw [hlhs, hrhs]
    have h3 : (3 : ℤ) ≤ 4 * (d : ℤ) ^ 2 - 1 := by nlinarith
    nlinarith only [h3]

private lemma one_lt_ceil_div_six_of_seven_le {n : ℕ} (hn : 7 ≤ n) :
    (1 : ℤ) < Int.ceil ((n : ℝ) / 6) := by
  rw [Int.lt_ceil]
  have hnr : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  push_cast; linarith

/-- For `d ≥ 2`, `thinEqGraph d` has an edge of length `1 < ⌈perimeter / 6⌉`. -/
theorem thinEqGraph_edge_lt_ceil_perim_div_six {d : ℕ} (hd : 2 ≤ d) :
    ((thinEqGraph d (by omega)).edge 1 2 : ℤ) <
      Int.ceil (((thinEqGraph d (by omega)).perimeter : ℝ) / 6) := by
  rw [K4EdgeGraph.edge_1_2, thinEqGraph_A, thinEqGraph_perimeter]
  exact one_lt_ceil_div_six_of_seven_le (by omega)

/-- For `d ≥ 2`, `noLowerBoundGraph d` has an edge of length `1 < ⌈perimeter / 6⌉`. -/
theorem noLowerBoundGraph_edge_lt_ceil_perim_div_six {d : ℕ} (hd : 2 ≤ d) :
    ((noLowerBoundGraph d (by omega)).edge 0 1 : ℤ) <
      Int.ceil (((noLowerBoundGraph d (by omega)).perimeter : ℝ) / 6) := by
  rw [K4EdgeGraph.edge_0_1, noLowerBoundGraph_C, noLowerBoundGraph_perimeter]
  exact one_lt_ceil_div_six_of_seven_le (by omega)

/-- For every `d ≥ 2`, there exists a genuine integer tetrahedron of diameter `d` and perimeter
`3d + 3` having a side strictly smaller than `⌈perimeter / 6⌉`. -/
theorem exists_integerTetrahedron_side_lt_ceil_perim_div_six {d : ℕ} (hd : 2 ≤ d) :
    ∃ T : IntegerTetrahedron, T.diameter = d ∧ T.perimeter = 3 * d + 3 ∧
      ∃ i j : Fin 4, i ≠ j ∧ (T.side i j : ℤ) < Int.ceil ((T.perimeter : ℝ) / 6) := by
  have hmem := thinEqGraph_mem_Tnd d (by omega)
  obtain ⟨T, hT, hp, hd'⟩ :=
    (mem_Tnd_iff_exists_integerTetrahedron (3 * d + 3) d (thinEqGraph d (by omega))).mp hmem
  refine ⟨T, hd', hp, 1, 2, by decide, ?_⟩
  rw [← T.toK4EdgeGraph_edge 1 2, ← T.toK4EdgeGraph_perimeter, hT]
  exact thinEqGraph_edge_lt_ceil_perim_div_six hd

/-! ### 3. Maximum face-perimeter bounds -/

/-- Maximum perimeter among the four triangular faces of a `K4EdgeGraph`. -/
@[expose] def K4EdgeGraph.maxFacePerimeter (G : K4EdgeGraph) : ℕ :=
  max (G.A + G.B + G.C) (max (G.A + G.b + G.c) (max (G.a + G.B + G.c) (G.a + G.b + G.C)))

theorem K4EdgeGraph.maxFacePerimeter_def (G : K4EdgeGraph) : G.maxFacePerimeter =
    max (G.A + G.B + G.C) (max (G.A + G.b + G.c) (max (G.a + G.B + G.c) (G.a + G.b + G.C))) :=
  rfl

private def facePerim (G : K4EdgeGraph) (v : Fin 4) : ℕ :=
  match v with
  | 0 => G.A + G.b + G.c
  | 1 => G.a + G.B + G.c
  | 2 => G.a + G.b + G.C
  | 3 => G.A + G.B + G.C

private lemma two_mul_facePerim_eq_sum (G : K4EdgeGraph) (v : Fin 4) :
    2 * facePerim G v = ∑ i : Fin 4, ∑ j : Fin 4, if i ≠ v ∧ j ≠ v then G.edge i j else 0 := by
  fin_cases v <;> simp [facePerim, Fin.sum_univ_four, K4EdgeGraph.edge_def] <;> omega

private lemma facePerim_smul (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) (v : Fin 4) :
    facePerim (σ • G) v = facePerim G (σ⁻¹ v) := by
  have h2 : 2 * facePerim (σ • G) v = 2 * facePerim G (σ⁻¹ v) := by
    rw [two_mul_facePerim_eq_sum (σ • G) v, two_mul_facePerim_eq_sum G (σ⁻¹ v)]
    have hstep : ∀ i : Fin 4,
        (∑ j : Fin 4, if i ≠ v ∧ j ≠ v then (σ • G).edge i j else 0) =
          ∑ j : Fin 4, if σ⁻¹ i ≠ σ⁻¹ v ∧ j ≠ σ⁻¹ v then G.edge (σ⁻¹ i) j else 0 := by
      intro i
      refine Fintype.sum_equiv σ⁻¹ _ _ fun j ↦ ?_
      simp [K4EdgeGraph.smul_edge]
    simp_rw [hstep]
    exact Fintype.sum_equiv σ⁻¹ _ _ fun _ ↦ rfl
  omega

/-- Maximum face-perimeter is invariant under the `Perm (Fin 4)` action. -/
@[simp, grind =]
theorem K4EdgeGraph.smul_maxFacePerimeter (σ : Equiv.Perm (Fin 4)) (G : K4EdgeGraph) :
    (σ • G).maxFacePerimeter = G.maxFacePerimeter := by
  have hmax : ∀ H : K4EdgeGraph, H.maxFacePerimeter =
      max (facePerim H 0) (max (facePerim H 1) (max (facePerim H 2) (facePerim H 3))) := by
    intro H; rw [K4EdgeGraph.maxFacePerimeter_def]; simp [facePerim]; omega
  rw [hmax (σ • G), hmax G]
  have hle : ∀ (π : Equiv.Perm (Fin 4)) (H : K4EdgeGraph),
      max (facePerim (π • H) 0) (max (facePerim (π • H) 1)
        (max (facePerim (π • H) 2) (facePerim (π • H) 3))) ≤
      max (facePerim H 0) (max (facePerim H 1) (max (facePerim H 2) (facePerim H 3))) := by
    intro π H
    have hpt : ∀ v : Fin 4, facePerim (π • H) v ≤
        max (facePerim H 0) (max (facePerim H 1) (max (facePerim H 2) (facePerim H 3))) := by
      intro v; rw [facePerim_smul]
      rcases (by omega : π⁻¹ v = 0 ∨ π⁻¹ v = 1 ∨ π⁻¹ v = 2 ∨ π⁻¹ v = 3) with
        h | h | h | h <;> rw [h] <;> omega
    exact max_le (hpt 0) (max_le (hpt 1) (max_le (hpt 2) (hpt 3)))
  refine le_antisymm (hle σ G) ?_
  have hback := hle σ⁻¹ (σ • G)
  simpa [inv_smul_smul] using hback

/-- Maximum face-perimeter of an integer tetrahedron. -/
@[expose] noncomputable def IntegerTetrahedron.maxFacePerimeter (T : IntegerTetrahedron) : ℕ :=
  max (T.side 1 2 + T.side 0 2 + T.side 0 1)
    (max (T.side 1 2 + T.side 1 3 + T.side 2 3)
      (max (T.side 0 3 + T.side 0 2 + T.side 2 3)
        (T.side 0 3 + T.side 1 3 + T.side 0 1)))

theorem IntegerTetrahedron.maxFacePerimeter_def (T : IntegerTetrahedron) :
    T.maxFacePerimeter = max (T.side 1 2 + T.side 0 2 + T.side 0 1)
      (max (T.side 1 2 + T.side 1 3 + T.side 2 3)
        (max (T.side 0 3 + T.side 0 2 + T.side 2 3)
          (T.side 0 3 + T.side 1 3 + T.side 0 1))) := rfl

/-- The maximum face-perimeter of `T.toK4EdgeGraph` equals `T.maxFacePerimeter`. -/
@[simp, grind =]
theorem IntegerTetrahedron.toK4EdgeGraph_maxFacePerimeter (T : IntegerTetrahedron) :
    T.toK4EdgeGraph.maxFacePerimeter = T.maxFacePerimeter := rfl

/-- Unconditional equivalence between the ceiling/floor inequalities for perimeter `n` and
maximum face-perimeter `M`, valid for all `n M : ℕ`. -/
theorem perim_maxFace_bounds_iff (n M : ℕ) :
    (Int.ceil ((3 * (M : ℝ) + 3) / 2) ≤ (n : ℤ) ∧ n ≤ 2 * M) ↔
      (Int.ceil ((n : ℝ) / 2) ≤ (M : ℤ) ∧ (M : ℤ) ≤ Int.floor ((2 * (n : ℝ) - 3) / 3)) := by
  rw [Int.ceil_le, Int.ceil_le, Int.le_floor]
  constructor
  · rintro ⟨h1, h2⟩
    push_cast at h1 ⊢
    have h2r : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h2, h1⟩
    push_cast at h1 h2 ⊢
    have h2' : (n : ℝ) ≤ 2 * (M : ℝ) := by linarith
    exact ⟨by linarith, by exact_mod_cast h2'⟩

/-- Equivalence between `3 * M + 3 ≤ 2 * n ∧ n ≤ 2 * M` and ceiling/floor bounds for `M`. -/
theorem perim_maxFace_equiv_iff (n M : ℕ) :
    (3 * M + 3 ≤ 2 * n ∧ n ≤ 2 * M) ↔
      (Int.ceil ((n : ℝ) / 2) ≤ (M : ℤ) ∧ (M : ℤ) ≤ Int.floor ((2 * (n : ℝ) - 3) / 3)) := by
  rw [Int.ceil_le, Int.le_floor]
  constructor
  · rintro ⟨h1, h2⟩
    have h1r : 3 * (M : ℝ) + 3 ≤ 2 * (n : ℝ) := by exact_mod_cast h1
    have h2r : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast h2
    push_cast; exact ⟨by linarith, by linarith⟩
  · rintro ⟨h2, h1⟩
    push_cast at h1 h2
    have h1r : 3 * (M : ℝ) + 3 ≤ 2 * (n : ℝ) := by linarith
    have h2r : (n : ℝ) ≤ 2 * (M : ℝ) := by linarith
    exact ⟨by exact_mod_cast h1r, by exact_mod_cast h2r⟩

/-- Sum of the four face perimeters equals twice the tetrahedron perimeter. -/
theorem K4EdgeGraph.two_mul_perimeter_eq_sum_faces (G : K4EdgeGraph) :
    2 * G.perimeter = (G.A + G.B + G.C) + (G.A + G.b + G.c) +
      (G.a + G.B + G.c) + (G.a + G.b + G.C) := by
  rw [K4EdgeGraph.perimeter_def]; omega

/-- For any `K4EdgeGraph`, `G.perimeter ≤ 2 * G.maxFacePerimeter`. -/
theorem K4EdgeGraph.perimeter_le_two_mul_maxFacePerimeter (G : K4EdgeGraph) :
    G.perimeter ≤ 2 * G.maxFacePerimeter := by
  rw [K4EdgeGraph.maxFacePerimeter_def, K4EdgeGraph.perimeter_def]
  omega

/-- Under `(T2)`–`(T5)`, `3 * G.maxFacePerimeter + 3 ≤ 2 * G.perimeter`. -/
theorem K4EdgeGraph.three_mul_maxFacePerimeter_add_three_le_two_mul_perimeter {G : K4EdgeGraph}
    (h2 : CondT2 G) (h3 : CondT3 G) (h4 : CondT4 G) (h5 : CondT5 G) :
    3 * G.maxFacePerimeter + 3 ≤ 2 * G.perimeter := by
  rw [condT2_def] at h2; rw [condT3_def] at h3
  rw [condT4_def] at h4; rw [condT5_def] at h5
  rw [K4EdgeGraph.maxFacePerimeter_def, K4EdgeGraph.perimeter_def]
  omega

/-- For any integer tetrahedron `T`, `3 * T.maxFacePerimeter + 3 ≤ 2 * T.perimeter`. -/
theorem IntegerTetrahedron.three_mul_maxFacePerimeter_add_three_le_two_mul_perimeter
    (T : IntegerTetrahedron) :
    3 * T.maxFacePerimeter + 3 ≤ 2 * T.perimeter := by
  have h26 : CondT2_T6 T.toK4EdgeGraph :=
    (exists_integerTetrahedron_iff_T2_T6 T.toK4EdgeGraph).mp ⟨T, rfl⟩
  rw [← T.toK4EdgeGraph_maxFacePerimeter, ← T.toK4EdgeGraph_perimeter]
  exact T.toK4EdgeGraph.three_mul_maxFacePerimeter_add_three_le_two_mul_perimeter
    h26.1 h26.2.1 h26.2.2.1 h26.2.2.2.1

/-- For any integer tetrahedron `T`, `T.perimeter ≤ 2 * T.maxFacePerimeter`. -/
theorem IntegerTetrahedron.perimeter_le_two_mul_maxFacePerimeter (T : IntegerTetrahedron) :
    T.perimeter ≤ 2 * T.maxFacePerimeter := by
  rw [← T.toK4EdgeGraph_maxFacePerimeter, ← T.toK4EdgeGraph_perimeter]
  exact T.toK4EdgeGraph.perimeter_le_two_mul_maxFacePerimeter

/-- Ceiling bound `⌈(3 * M + 3) / 2⌉ ≤ T.perimeter` for an integer tetrahedron. -/
theorem IntegerTetrahedron.ceil_three_mul_maxFace_add_three_div_two_le_perimeter
    (T : IntegerTetrahedron) :
    Int.ceil ((3 * (T.maxFacePerimeter : ℝ) + 3) / 2) ≤ (T.perimeter : ℤ) := by
  rw [Int.ceil_le]
  have h : 3 * (T.maxFacePerimeter : ℝ) + 3 ≤ 2 * (T.perimeter : ℝ) := by
    exact_mod_cast T.three_mul_maxFacePerimeter_add_three_le_two_mul_perimeter
  push_cast; linarith

/-- Ceiling lower bound `⌈T.perimeter / 2⌉ ≤ T.maxFacePerimeter`. -/
theorem IntegerTetrahedron.ceil_perimeter_div_two_le_maxFacePerimeter (T : IntegerTetrahedron) :
    Int.ceil ((T.perimeter : ℝ) / 2) ≤ (T.maxFacePerimeter : ℤ) :=
  ((perim_maxFace_equiv_iff T.perimeter T.maxFacePerimeter).mp
    ⟨T.three_mul_maxFacePerimeter_add_three_le_two_mul_perimeter,
      T.perimeter_le_two_mul_maxFacePerimeter⟩).1

/-- Floor upper bound `T.maxFacePerimeter ≤ ⌊(2 * T.perimeter - 3) / 3⌋`. -/
theorem IntegerTetrahedron.maxFacePerimeter_le_floor_two_mul_perimeter_sub_three_div_three
    (T : IntegerTetrahedron) :
    (T.maxFacePerimeter : ℤ) ≤ Int.floor ((2 * (T.perimeter : ℝ) - 3) / 3) :=
  ((perim_maxFace_equiv_iff T.perimeter T.maxFacePerimeter).mp
    ⟨T.three_mul_maxFacePerimeter_add_three_le_two_mul_perimeter,
      T.perimeter_le_two_mul_maxFacePerimeter⟩).2

/-- Combined ceiling/floor maximum face-perimeter bounds on an integer tetrahedron. -/
theorem IntegerTetrahedron.maxFacePerimeter_bounds (T : IntegerTetrahedron) :
    Int.ceil ((T.perimeter : ℝ) / 2) ≤ (T.maxFacePerimeter : ℤ) ∧
      (T.maxFacePerimeter : ℤ) ≤ Int.floor ((2 * (T.perimeter : ℝ) - 3) / 3) :=
  ⟨T.ceil_perimeter_div_two_le_maxFacePerimeter,
    T.maxFacePerimeter_le_floor_two_mul_perimeter_sub_three_div_three⟩

/-- For any `G : Tn n`, `3 * G.1.maxFacePerimeter + 3 ≤ 2 * n`. -/
theorem Tn_three_mul_maxFacePerimeter_add_three_le_two_mul_perim {n : ℕ} (G : Tn n) :
    3 * G.1.maxFacePerimeter + 3 ≤ 2 * n := by
  have hp : G.1.perimeter = n := G.2.1
  have h26 := G.2.2
  have hbound := G.1.three_mul_maxFacePerimeter_add_three_le_two_mul_perimeter
    h26.1 h26.2.1 h26.2.2.1 h26.2.2.2.1
  omega

/-- For any `G : Tn n`, `n ≤ 2 * G.1.maxFacePerimeter`. -/
theorem Tn_perim_le_two_mul_maxFacePerimeter {n : ℕ} (G : Tn n) :
    n ≤ 2 * G.1.maxFacePerimeter := by
  have hp : G.1.perimeter = n := G.2.1
  have hbound := G.1.perimeter_le_two_mul_maxFacePerimeter
  omega

/-- Ceiling bound `⌈(3 * M + 3) / 2⌉ ≤ n` for any `G : Tn n`. -/
theorem Tn_ceil_three_mul_maxFace_add_three_div_two_le_perim {n : ℕ} (G : Tn n) :
    Int.ceil ((3 * (G.1.maxFacePerimeter : ℝ) + 3) / 2) ≤ (n : ℤ) := by
  rw [Int.ceil_le]
  have h : 3 * (G.1.maxFacePerimeter : ℝ) + 3 ≤ 2 * (n : ℝ) := by
    exact_mod_cast Tn_three_mul_maxFacePerimeter_add_three_le_two_mul_perim G
  push_cast; linarith

/-- Ceiling lower bound `⌈n / 2⌉ ≤ G.1.maxFacePerimeter` for any `G : Tn n`. -/
theorem Tn_ceil_perim_div_two_le_maxFacePerimeter {n : ℕ} (G : Tn n) :
    Int.ceil ((n : ℝ) / 2) ≤ (G.1.maxFacePerimeter : ℤ) :=
  ((perim_maxFace_equiv_iff n G.1.maxFacePerimeter).mp
    ⟨Tn_three_mul_maxFacePerimeter_add_three_le_two_mul_perim G,
      Tn_perim_le_two_mul_maxFacePerimeter G⟩).1

/-- Floor upper bound `G.1.maxFacePerimeter ≤ ⌊(2 * n - 3) / 3⌋` for any `G : Tn n`. -/
theorem Tn_maxFacePerimeter_le_floor_two_mul_perim_sub_three_div_three {n : ℕ} (G : Tn n) :
    (G.1.maxFacePerimeter : ℤ) ≤ Int.floor ((2 * (n : ℝ) - 3) / 3) :=
  ((perim_maxFace_equiv_iff n G.1.maxFacePerimeter).mp
    ⟨Tn_three_mul_maxFacePerimeter_add_three_le_two_mul_perim G,
      Tn_perim_le_two_mul_maxFacePerimeter G⟩).2

/-- Combined ceiling/floor maximum face-perimeter bounds for any `G : Tn n`. -/
theorem Tn_maxFacePerimeter_bounds {n : ℕ} (G : Tn n) :
    Int.ceil ((n : ℝ) / 2) ≤ (G.1.maxFacePerimeter : ℤ) ∧
      (G.1.maxFacePerimeter : ℤ) ≤ Int.floor ((2 * (n : ℝ) - 3) / 3) :=
  ⟨Tn_ceil_perim_div_two_le_maxFacePerimeter G,
    Tn_maxFacePerimeter_le_floor_two_mul_perim_sub_three_div_three G⟩

/-! ### 4. Explicit 24-tuple `S₄`-orbit listing -/

/-- Explicit list of the `24` opposite-pair triples `[(A, a), (B, b), (C, c)]` forming the `S₄`
orbit of `G : K4EdgeGraph`. -/
@[expose] def pairTupleList (G : K4EdgeGraph) : List (Fin 3 → ℕ × ℕ) :=
  [ ![(G.A, G.a), (G.B, G.b), (G.C, G.c)], ![(G.A, G.a), (G.b, G.B), (G.c, G.C)],
    ![(G.a, G.A), (G.B, G.b), (G.c, G.C)], ![(G.a, G.A), (G.b, G.B), (G.C, G.c)],
    ![(G.C, G.c), (G.A, G.a), (G.B, G.b)], ![(G.c, G.C), (G.A, G.a), (G.b, G.B)],
    ![(G.c, G.C), (G.a, G.A), (G.B, G.b)], ![(G.C, G.c), (G.a, G.A), (G.b, G.B)],
    ![(G.B, G.b), (G.C, G.c), (G.A, G.a)], ![(G.b, G.B), (G.c, G.C), (G.A, G.a)],
    ![(G.B, G.b), (G.c, G.C), (G.a, G.A)], ![(G.b, G.B), (G.C, G.c), (G.a, G.A)],
    ![(G.A, G.a), (G.C, G.c), (G.B, G.b)], ![(G.A, G.a), (G.c, G.C), (G.b, G.B)],
    ![(G.a, G.A), (G.c, G.C), (G.B, G.b)], ![(G.a, G.A), (G.C, G.c), (G.b, G.B)],
    ![(G.B, G.b), (G.A, G.a), (G.C, G.c)], ![(G.b, G.B), (G.A, G.a), (G.c, G.C)],
    ![(G.B, G.b), (G.a, G.A), (G.c, G.C)], ![(G.b, G.B), (G.a, G.A), (G.C, G.c)],
    ![(G.C, G.c), (G.B, G.b), (G.A, G.a)], ![(G.c, G.C), (G.b, G.B), (G.A, G.a)],
    ![(G.c, G.C), (G.B, G.b), (G.a, G.A)], ![(G.C, G.c), (G.b, G.B), (G.a, G.A)] ]

theorem pairTupleList_def (G : K4EdgeGraph) : pairTupleList G =
    [ ![(G.A, G.a), (G.B, G.b), (G.C, G.c)], ![(G.A, G.a), (G.b, G.B), (G.c, G.C)],
      ![(G.a, G.A), (G.B, G.b), (G.c, G.C)], ![(G.a, G.A), (G.b, G.B), (G.C, G.c)],
      ![(G.C, G.c), (G.A, G.a), (G.B, G.b)], ![(G.c, G.C), (G.A, G.a), (G.b, G.B)],
      ![(G.c, G.C), (G.a, G.A), (G.B, G.b)], ![(G.C, G.c), (G.a, G.A), (G.b, G.B)],
      ![(G.B, G.b), (G.C, G.c), (G.A, G.a)], ![(G.b, G.B), (G.c, G.C), (G.A, G.a)],
      ![(G.B, G.b), (G.c, G.C), (G.a, G.A)], ![(G.b, G.B), (G.C, G.c), (G.a, G.A)],
      ![(G.A, G.a), (G.C, G.c), (G.B, G.b)], ![(G.A, G.a), (G.c, G.C), (G.b, G.B)],
      ![(G.a, G.A), (G.c, G.C), (G.B, G.b)], ![(G.a, G.A), (G.C, G.c), (G.b, G.B)],
      ![(G.B, G.b), (G.A, G.a), (G.C, G.c)], ![(G.b, G.B), (G.A, G.a), (G.c, G.C)],
      ![(G.B, G.b), (G.a, G.A), (G.c, G.C)], ![(G.b, G.B), (G.a, G.A), (G.C, G.c)],
      ![(G.C, G.c), (G.B, G.b), (G.A, G.a)], ![(G.c, G.C), (G.b, G.B), (G.A, G.a)],
      ![(G.c, G.C), (G.B, G.b), (G.a, G.A)], ![(G.C, G.c), (G.b, G.B), (G.a, G.A)] ] := rfl

/-- `pairTupleList G` has length `24`. -/
theorem pairTupleList_length (G : K4EdgeGraph) : (pairTupleList G).length = 24 := rfl

private lemma even_negCount_fin3_iff (a : SignedPerm 3) :
    Even a.negCount ↔ xor (a.sign 0) (xor (a.sign 1) (a.sign 2)) = false := by
  rw [SignedPerm.negCount_def, Finset.card_filter, Fin.sum_univ_three]
  simp only [SignedPerm.isNegative_iff]
  cases a.sign 0 <;> cases a.sign 1 <;> cases a.sign 2 <;> decide

private lemma triple_mem_pairTupleList (G : K4EdgeGraph) (p₀ p₁ p₂ : Fin 3)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (s₀ s₁ s₂ : Bool) (hs : xor s₀ (xor s₁ s₂) = false) :
    ![if s₀ then (G.pairTuple p₀).swap else G.pairTuple p₀,
      if s₁ then (G.pairTuple p₁).swap else G.pairTuple p₁,
      if s₂ then (G.pairTuple p₂).swap else G.pairTuple p₂] ∈ pairTupleList G := by
  fin_cases p₀ <;> fin_cases p₁ <;> fin_cases p₂
  all_goals first
    | exact (h01 rfl).elim
    | exact (h02 rfl).elim
    | exact (h12 rfl).elim
    | (cases s₀ <;> cases s₁ <;> cases s₂ <;> first
        | (exfalso; revert hs; decide)
        | simp [pairTupleList])

private lemma exists_typeD_pairTuple_eq (G : K4EdgeGraph) (p₀ p₁ p₂ : Fin 3)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (s₀ s₁ s₂ : Bool) (hs : xor s₀ (xor s₁ s₂) = false) :
    ∃ τ : SignedPerm.typeDSubgroup 3,
      ((typeDSubgroupThreeEquivPermFour τ) • G).pairTuple =
        ![if s₀ then (G.pairTuple p₀).swap else G.pairTuple p₀,
          if s₁ then (G.pairTuple p₁).swap else G.pairTuple p₁,
          if s₂ then (G.pairTuple p₂).swap else G.pairTuple p₂] := by
  let f : Fin 3 → Fin 3 := ![p₀, p₁, p₂]
  have hf_inj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  let ρ : SignedPerm 3 :=
    ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ![s₀, s₁, s₂]⟩
  have hρ : ρ ∈ SignedPerm.typeDSubgroup 3 := by
    rw [SignedPerm.mem_typeDSubgroup_iff, even_negCount_fin3_iff]
    exact hs
  refine ⟨(⟨ρ, hρ⟩ : SignedPerm.typeDSubgroup 3)⁻¹, ?_⟩
  funext j
  rw [typeDSubgroupThreeEquivPermFour_smul_pairTuple, Subgroup.coe_inv, inv_inv]
  fin_cases j <;> rfl

/-- Membership in `pairTupleList G` characterizes the type-`D₃` signed-permutation orbit of
`G.pairTuple`. -/
theorem mem_pairTupleList_iff_typeD (G : K4EdgeGraph) (t : Fin 3 → ℕ × ℕ) :
    t ∈ pairTupleList G ↔
      ∃ τ : SignedPerm.typeDSubgroup 3,
        ((typeDSubgroupThreeEquivPermFour τ) • G).pairTuple = t := by
  constructor
  · intro ht
    let mk := exists_typeD_pairTuple_eq G
    simp only [pairTupleList, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mk 0 1 2 (by decide) (by decide) (by decide) false false false rfl
    · exact mk 0 1 2 (by decide) (by decide) (by decide) false true true rfl
    · exact mk 0 1 2 (by decide) (by decide) (by decide) true false true rfl
    · exact mk 0 1 2 (by decide) (by decide) (by decide) true true false rfl
    · exact mk 2 0 1 (by decide) (by decide) (by decide) false false false rfl
    · exact mk 2 0 1 (by decide) (by decide) (by decide) true false true rfl
    · exact mk 2 0 1 (by decide) (by decide) (by decide) true true false rfl
    · exact mk 2 0 1 (by decide) (by decide) (by decide) false true true rfl
    · exact mk 1 2 0 (by decide) (by decide) (by decide) false false false rfl
    · exact mk 1 2 0 (by decide) (by decide) (by decide) true true false rfl
    · exact mk 1 2 0 (by decide) (by decide) (by decide) false true true rfl
    · exact mk 1 2 0 (by decide) (by decide) (by decide) true false true rfl
    · exact mk 0 2 1 (by decide) (by decide) (by decide) false false false rfl
    · exact mk 0 2 1 (by decide) (by decide) (by decide) false true true rfl
    · exact mk 0 2 1 (by decide) (by decide) (by decide) true true false rfl
    · exact mk 0 2 1 (by decide) (by decide) (by decide) true false true rfl
    · exact mk 1 0 2 (by decide) (by decide) (by decide) false false false rfl
    · exact mk 1 0 2 (by decide) (by decide) (by decide) true false true rfl
    · exact mk 1 0 2 (by decide) (by decide) (by decide) false true true rfl
    · exact mk 1 0 2 (by decide) (by decide) (by decide) true true false rfl
    · exact mk 2 1 0 (by decide) (by decide) (by decide) false false false rfl
    · exact mk 2 1 0 (by decide) (by decide) (by decide) true true false rfl
    · exact mk 2 1 0 (by decide) (by decide) (by decide) true false true rfl
    · exact mk 2 1 0 (by decide) (by decide) (by decide) false true true rfl
  · rintro ⟨τ, rfl⟩
    let ρ : SignedPerm 3 := (τ⁻¹).1
    have hρ : Even ρ.negCount := (SignedPerm.mem_typeDSubgroup_iff ρ).mp (τ⁻¹).2
    have hvec : ((typeDSubgroupThreeEquivPermFour τ) • G).pairTuple =
        ![if ρ.sign 0 then (G.pairTuple (ρ.perm 0)).swap else G.pairTuple (ρ.perm 0),
          if ρ.sign 1 then (G.pairTuple (ρ.perm 1)).swap else G.pairTuple (ρ.perm 1),
          if ρ.sign 2 then (G.pairTuple (ρ.perm 2)).swap else G.pairTuple (ρ.perm 2)] := by
      funext j
      rw [typeDSubgroupThreeEquivPermFour_smul_pairTuple]
      fin_cases j <;> rfl
    rw [hvec]
    exact triple_mem_pairTupleList G (ρ.perm 0) (ρ.perm 1) (ρ.perm 2)
      (ρ.perm.injective.ne (by decide)) (ρ.perm.injective.ne (by decide))
      (ρ.perm.injective.ne (by decide)) (ρ.sign 0) (ρ.sign 1) (ρ.sign 2)
      ((even_negCount_fin3_iff ρ).mp hρ)

/-- Membership in `pairTupleList G` characterizes the `Perm (Fin 4)` orbit of `G.pairTuple`. -/
theorem mem_pairTupleList_iff (G : K4EdgeGraph) (t : Fin 3 → ℕ × ℕ) :
    t ∈ pairTupleList G ↔ ∃ σ : Equiv.Perm (Fin 4), (σ • G).pairTuple = t := by
  rw [mem_pairTupleList_iff_typeD]
  exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨typeDSubgroupThreeEquivPermFour τ, hτ⟩,
    fun ⟨σ, hσ⟩ ↦ ⟨typeDSubgroupThreeEquivPermFour.symm σ, by simpa using hσ⟩⟩

/-! ### 5. Stabilization realizability theorem and boundary failure witness -/

private lemma exists_perm_apply_one_two {i j : Fin 4} (hij : i ≠ j) :
    ∃ τ : Equiv.Perm (Fin 4), τ 1 = i ∧ τ 2 = j := by
  let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 1 i
  have h1 : τ₁ 1 = i := Equiv.swap_apply_left 1 i
  let k : Fin 4 := τ₁⁻¹ j
  have hk1 : k ≠ 1 := by
    intro hk
    apply hij
    calc
      i = τ₁ 1 := h1.symm
      _ = τ₁ k := by rw [hk]
      _ = j := τ₁.apply_symm_apply j
  by_cases hk2 : k = 2
  · refine ⟨τ₁, h1, ?_⟩
    rw [← hk2]
    exact τ₁.apply_symm_apply j
  · refine ⟨τ₁ * Equiv.swap 2 k, ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hk1.symm, h1]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact τ₁.apply_symm_apply j

private lemma four_mul_d_sq_mul_foldY1Sq (G : K4EdgeGraph) {d : ℕ} (hA : G.A = d) :
    let dr : ℝ := d
    let u1 : ℝ := (dr - G.B) + (dr - G.C)
    4 * dr ^ 2 * foldY1Sq G =
      (3 * dr ^ 2 - 4 * dr * u1 + u1 ^ 2) * (dr ^ 2 - ((dr - G.B) - (dr - G.C)) ^ 2) := by
  have hd : (d : ℝ) ≠ 0 := by
    have hdp : 0 < d := hA ▸ G.hA
    exact (Nat.cast_pos.mpr hdp).ne'
  rw [foldY1Sq_def, foldX1_def, hA]
  field_simp [hd]
  ring

private lemma four_mul_d_sq_mul_foldY2Sq (G : K4EdgeGraph) {d : ℕ} (hA : G.A = d) :
    let dr : ℝ := d
    let u2 : ℝ := (dr - G.b) + (dr - G.c)
    4 * dr ^ 2 * foldY2Sq G =
      (3 * dr ^ 2 - 4 * dr * u2 + u2 ^ 2) * (dr ^ 2 - ((dr - G.b) - (dr - G.c)) ^ 2) := by
  have hd : (d : ℝ) ≠ 0 := by
    have hdp : 0 < d := hA ▸ G.hA
    exact (Nat.cast_pos.mpr hdp).ne'
  rw [foldY2Sq_def, foldX2_def, hA]
  field_simp [hd]
  ring

private lemma foldY_sq_bounds {d ysq d1 d2 : ℝ} (hd : 0 < d)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hu : d1 + d2 ≤ d / 2)
    (hid : 4 * d ^ 2 * ysq =
      (3 * d ^ 2 - 4 * d * (d1 + d2) + (d1 + d2) ^ 2) * (d ^ 2 - (d1 - d2) ^ 2)) :
    (3 / 4 : ℝ) * d ^ 2 - (9 / 8 : ℝ) * d * (d1 + d2) ≤ ysq ∧ ysq ≤ (3 / 4 : ℝ) * d ^ 2 := by
  have hu_nonneg : 0 ≤ d1 + d2 := add_nonneg hd1 hd2
  have hdiff_sq : (d1 - d2) ^ 2 ≤ (d1 + d2) ^ 2 := by
    have h4 : 0 ≤ 4 * d1 * d2 := by positivity
    linarith only [h4, (show (d1 + d2) ^ 2 - (d1 - d2) ^ 2 = 4 * d1 * d2 by ring)]
  have hfac1_pos : 0 ≤ 3 * d ^ 2 - 4 * d * (d1 + d2) + (d1 + d2) ^ 2 := by
    have heq : 3 * d ^ 2 - 4 * d * (d1 + d2) + (d1 + d2) ^ 2 =
        (3 * d - (d1 + d2)) * (d - (d1 + d2)) := by ring
    rw [heq]
    exact mul_nonneg (by linarith only [hd, hu]) (by linarith only [hd, hu])
  have hfac1_le : 3 * d ^ 2 - 4 * d * (d1 + d2) + (d1 + d2) ^ 2 ≤ 3 * d ^ 2 := by
    have h4u : 0 ≤ (d1 + d2) * (4 * d - (d1 + d2)) :=
      mul_nonneg hu_nonneg (by linarith only [hd, hu])
    linarith only [h4u, (show 3 * d ^ 2 - (3 * d ^ 2 - 4 * d * (d1 + d2) + (d1 + d2) ^ 2) =
      (d1 + d2) * (4 * d - (d1 + d2)) by ring)]
  have hfac2_nonneg : 0 ≤ d ^ 2 - (d1 - d2) ^ 2 := by
    have hsq_le : (d1 + d2) ^ 2 ≤ d ^ 2 := by nlinarith only [hd, hu_nonneg, hu]
    linarith only [hdiff_sq, hsq_le]
  have hfac2_le : d ^ 2 - (d1 - d2) ^ 2 ≤ d ^ 2 := by
    linarith only [sq_nonneg (d1 - d2)]
  have hupper4 : 4 * d ^ 2 * ysq ≤ 3 * d ^ 4 := by
    rw [hid]
    calc
      (3 * d ^ 2 - 4 * d * (d1 + d2) + (d1 + d2) ^ 2) * (d ^ 2 - (d1 - d2) ^ 2)
          ≤ (3 * d ^ 2) * d ^ 2 :=
            mul_le_mul hfac1_le hfac2_le hfac2_nonneg (by positivity)
      _ = 3 * d ^ 4 := by ring
  have hupper : ysq ≤ (3 / 4 : ℝ) * d ^ 2 := by
    have hden : 0 < 4 * d ^ 2 := by positivity
    nlinarith only [hupper4, hden]
  have hpoly : 2 * ((3 * d ^ 2 - 4 * d * (d1 + d2) + (d1 + d2) ^ 2) * (d ^ 2 - (d1 + d2) ^ 2)) -
      (6 * d ^ 4 - 9 * d ^ 3 * (d1 + d2)) =
      (d1 + d2) * (d * (d - 2 * (d1 + d2)) ^ 2 + 2 * (d1 + d2) ^ 2 * (2 * d - (d1 + d2))) := by
    ring
  have hpoly_nonneg : 0 ≤ (d1 + d2) * (d * (d - 2 * (d1 + d2)) ^ 2 +
      2 * (d1 + d2) ^ 2 * (2 * d - (d1 + d2))) := by
    have h2du : 0 ≤ 2 * d - (d1 + d2) := by linarith only [hd, hu]
    have hsq1 : 0 ≤ (d - 2 * (d1 + d2)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (d1 + d2) ^ 2 := sq_nonneg _
    positivity
  have hcmp : (3 * d ^ 2 - 4 * d * (d1 + d2) + (d1 + d2) ^ 2) * (d ^ 2 - (d1 + d2) ^ 2) ≤
      (3 * d ^ 2 - 4 * d * (d1 + d2) + (d1 + d2) ^ 2) * (d ^ 2 - (d1 - d2) ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hdiff_sq]) hfac1_pos
  have hlower8 : 6 * d ^ 4 - 9 * d ^ 3 * (d1 + d2) ≤ 8 * d ^ 2 * ysq := by
    linarith only [hid, hcmp, hpoly, hpoly_nonneg]
  have hlower : (3 / 4 : ℝ) * d ^ 2 - (9 / 8 : ℝ) * d * (d1 + d2) ≤ ysq := by
    have hden : 0 < 8 * d ^ 2 := by positivity
    nlinarith only [hlower8, hden]
  exact ⟨hlower, hupper⟩

private lemma condT2_T6_of_A_eq_diameter {G : K4EdgeGraph} {d : ℕ}
    (hA : G.A = d) (hd_eq : G.diameter = d) (hd : 1 ≤ d)
    (hperim : 2 * (6 * d - G.perimeter) ≤ d) : CondT2_T6 G := by
  have hle_B : G.B ≤ d := hd_eq ▸ K4EdgeGraph.edge_le_diameter G 0 2
  have hle_C : G.C ≤ d := hd_eq ▸ K4EdgeGraph.edge_le_diameter G 0 1
  have hle_a : G.a ≤ d := hd_eq ▸ K4EdgeGraph.edge_le_diameter G 0 3
  have hle_b : G.b ≤ d := hd_eq ▸ K4EdgeGraph.edge_le_diameter G 1 3
  have hle_c : G.c ≤ d := hd_eq ▸ K4EdgeGraph.edge_le_diameter G 2 3
  have hperim_le : G.perimeter ≤ 6 * d := hd_eq ▸ G.perimeter_le_six_mul_diameter
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let dB : ℝ := (d : ℝ) - G.B
  let dC : ℝ := (d : ℝ) - G.C
  let da : ℝ := (d : ℝ) - G.a
  let db : ℝ := (d : ℝ) - G.b
  let dc : ℝ := (d : ℝ) - G.c
  have hdB : 0 ≤ dB := sub_nonneg.mpr (Nat.cast_le.mpr hle_B)
  have hdC : 0 ≤ dC := sub_nonneg.mpr (Nat.cast_le.mpr hle_C)
  have hda : 0 ≤ da := sub_nonneg.mpr (Nat.cast_le.mpr hle_a)
  have hdb : 0 ≤ db := sub_nonneg.mpr (Nat.cast_le.mpr hle_b)
  have hdc : 0 ≤ dc := sub_nonneg.mpr (Nat.cast_le.mpr hle_c)
  let u1 : ℝ := dB + dC
  let u2 : ℝ := db + dc
  let s : ℝ := u1 + u2
  have hsum_dev : 2 * (s + da) ≤ (d : ℝ) := by
    have h2 : 2 * (6 * (d : ℝ) - (G.perimeter : ℝ)) ≤ (d : ℝ) := by
      have hcast := (Nat.cast_le (α := ℝ)).mpr hperim
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hperim_le, Nat.cast_mul,
        Nat.cast_ofNat] at hcast
      exact hcast
    have hgp : (G.perimeter : ℝ) = (d : ℝ) + (G.B : ℝ) + (G.C : ℝ) +
        (G.a : ℝ) + (G.b : ℝ) + (G.c : ℝ) := by
      rw [K4EdgeGraph.perimeter_def, hA]; push_cast; rfl
    have hdev : s + da = 6 * (d : ℝ) - (G.perimeter : ℝ) := by
      rw [hgp]; dsimp [s, u1, u2, dB, dC, da, db, dc]; ring
    linarith only [h2, hdev]
  have hs_le : s ≤ (d : ℝ) / 2 := by linarith only [hsum_dev, hda]
  have hu1_le : u1 ≤ (d : ℝ) / 2 := by linarith only [hs_le, hdb, hdc]
  have hu2_le : u2 ≤ (d : ℝ) / 2 := by linarith only [hs_le, hdB, hdC]
  have ha_ge : (d : ℝ) / 2 + s ≤ (G.a : ℝ) := by
    have hda_eq : da = (d : ℝ) - (G.a : ℝ) := rfl
    linarith only [hsum_dev, hda_eq]
  have h2 : CondT2 G := by
    rw [condT2_def, hA, show max d (max G.B G.C) = d by omega]
    have hBC : (d : ℝ) < ((G.B + G.C : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      have hu1_eq : u1 = ((d : ℝ) - G.B) + ((d : ℝ) - G.C) := rfl
      linarith only [hd_pos, hu1_le, hu1_eq]
    have hBC' : d < G.B + G.C := Nat.cast_lt.mp hBC
    omega
  have h3 : CondT3 G := by
    rw [condT3_def, hA, show max d (max G.b G.c) = d by omega]
    have hbc : (d : ℝ) < ((G.b + G.c : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      have hu2_eq : u2 = ((d : ℝ) - G.b) + ((d : ℝ) - G.c) := rfl
      linarith only [hd_pos, hu2_le, hu2_eq]
    have hbc' : d < G.b + G.c := Nat.cast_lt.mp hbc
    omega
  have hy1_bds := foldY_sq_bounds hd_pos hdB hdC hu1_le (four_mul_d_sq_mul_foldY1Sq G hA)
  have hy2_bds := foldY_sq_bounds hd_pos hdb hdc hu2_le (four_mul_d_sq_mul_foldY2Sq G hA)
  let x1 : ℝ := foldX1 G
  let x2 : ℝ := foldX2 G
  let y1 : ℝ := foldY1 G
  let y2 : ℝ := foldY2 G
  have hy1_pos : 0 < y1 := foldY1_pos_of_condT2 h2
  have hy2_pos : 0 < y2 := foldY2_pos_of_condT3 h3
  have hy1_sq : y1 ^ 2 = foldY1Sq G := foldY1_sq_of_condT2 h2
  have hy2_sq : y2 ^ 2 = foldY2Sq G := foldY2_sq_of_condT3 h3
  have hy1_16 : (3 / 16 : ℝ) * (d : ℝ) ^ 2 ≤ y1 ^ 2 := by
    rw [hy1_sq]; nlinarith only [hy1_bds.1, hu1_le, hd_pos]
  have hy2_16 : (3 / 16 : ℝ) * (d : ℝ) ^ 2 ≤ y2 ^ 2 := by
    rw [hy2_sq]; nlinarith only [hy2_bds.1, hu2_le, hd_pos]
  have hy_sum_16 : (15 / 16 : ℝ) * (d : ℝ) ^ 2 ≤ y1 ^ 2 + y2 ^ 2 := by
    rw [hy1_sq, hy2_sq]; nlinarith only [hy1_bds.1, hy2_bds.1, hs_le, hd_pos]
  have hy_prod : (3 / 16 : ℝ) * (d : ℝ) ^ 2 ≤ y1 * y2 := by
    have hsq : ((3 / 16 : ℝ) * (d : ℝ) ^ 2) ^ 2 ≤ (y1 * y2) ^ 2 := by
      calc
        ((3 / 16 : ℝ) * (d : ℝ) ^ 2) ^ 2
            = ((3 / 16 : ℝ) * (d : ℝ) ^ 2) * ((3 / 16 : ℝ) * (d : ℝ) ^ 2) := by ring
        _ ≤ y1 ^ 2 * y2 ^ 2 := mul_le_mul hy1_16 hy2_16 (by positivity) (by positivity)
        _ = (y1 * y2) ^ 2 := by ring
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have hsum_sq_gt : (d : ℝ) ^ 2 < (y1 + y2) ^ 2 := by
    nlinarith only [hy_sum_16, hy_prod, hd_pos]
  have hsum_gt : (d : ℝ) < y1 + y2 :=
    (sq_lt_sq₀ hd_pos.le (by positivity)).mp hsum_sq_gt
  have ha_le_d : (G.a : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hle_a
  have ha_pos_r : (0 : ℝ) ≤ (G.a : ℝ) := Nat.cast_nonneg _
  have hgap_right : (G.a : ℝ) ^ 2 < (x1 - x2) ^ 2 + (y1 + y2) ^ 2 := by
    have hsqx : 0 ≤ (x1 - x2) ^ 2 := sq_nonneg _
    have ha_sq_le : (G.a : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := (sq_le_sq₀ ha_pos_r hd_pos.le).mpr ha_le_d
    linarith only [hsum_sq_gt, ha_sq_le, hsqx]
  have hx1_bd : -u1 ≤ x1 - (d : ℝ) / 2 ∧ x1 - (d : ℝ) / 2 ≤ u1 := by
    have hid1 : 2 * (d : ℝ) * (x1 - (d : ℝ) / 2) = (dC - dB) * ((G.B : ℝ) + (G.C : ℝ)) := by
      dsimp [x1, dB, dC]; rw [foldX1_def, hA]; field_simp [hd_pos.ne']; ring
    have hBC_nonneg : 0 ≤ (G.B : ℝ) + (G.C : ℝ) := by positivity
    have hBC_le : (G.B : ℝ) + (G.C : ℝ) ≤ 2 * (d : ℝ) := by
      have hBr : (G.B : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hle_B
      have hCr : (G.C : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hle_C
      linarith only [hBr, hCr]
    have hu1_lo : -u1 ≤ dC - dB := by dsimp [u1]; linarith only [hdB, hdC]
    have hu1_hi : dC - dB ≤ u1 := by dsimp [u1]; linarith only [hdB, hdC]
    have hmul_hi : (dC - dB) * ((G.B : ℝ) + (G.C : ℝ)) ≤ u1 * (2 * (d : ℝ)) := by
      nlinarith only [hu1_hi, hBC_nonneg, hBC_le, hdB, hdC]
    have hmul_lo : -(u1 * (2 * (d : ℝ))) ≤ (dC - dB) * ((G.B : ℝ) + (G.C : ℝ)) := by
      nlinarith only [hu1_lo, hBC_nonneg, hBC_le, hdB, hdC]
    rw [← hid1] at hmul_hi hmul_lo
    exact ⟨by nlinarith only [hmul_lo, hd_pos], by nlinarith only [hmul_hi, hd_pos]⟩
  have hx2_bd : -u2 ≤ x2 - (d : ℝ) / 2 ∧ x2 - (d : ℝ) / 2 ≤ u2 := by
    have hid2 : 2 * (d : ℝ) * (x2 - (d : ℝ) / 2) = (db - dc) * ((G.c : ℝ) + (G.b : ℝ)) := by
      dsimp [x2, db, dc]; rw [foldX2_def, hA]; field_simp [hd_pos.ne']; ring
    have hcb_nonneg : 0 ≤ (G.c : ℝ) + (G.b : ℝ) := by positivity
    have hcb_le : (G.c : ℝ) + (G.b : ℝ) ≤ 2 * (d : ℝ) := by
      have hbr : (G.b : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hle_b
      have hcr : (G.c : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hle_c
      linarith only [hbr, hcr]
    have hu2_lo : -u2 ≤ db - dc := by dsimp [u2]; linarith only [hdb, hdc]
    have hu2_hi : db - dc ≤ u2 := by dsimp [u2]; linarith only [hdb, hdc]
    have hmul_hi : (db - dc) * ((G.c : ℝ) + (G.b : ℝ)) ≤ u2 * (2 * (d : ℝ)) := by
      nlinarith only [hu2_hi, hcb_nonneg, hcb_le, hdb, hdc]
    have hmul_lo : -(u2 * (2 * (d : ℝ))) ≤ (db - dc) * ((G.c : ℝ) + (G.b : ℝ)) := by
      nlinarith only [hu2_lo, hcb_nonneg, hcb_le, hdb, hdc]
    rw [← hid2] at hmul_hi hmul_lo
    exact ⟨by nlinarith only [hmul_lo, hd_pos], by nlinarith only [hmul_hi, hd_pos]⟩
  have hxdiff : (x1 - x2) ^ 2 ≤ s ^ 2 := by
    have hlo : -s ≤ x1 - x2 := by dsimp [s]; linarith only [hx1_bd.1, hx2_bd.2]
    have hhi : x1 - x2 ≤ s := by dsimp [s]; linarith only [hx1_bd.2, hx2_bd.1]
    nlinarith only [hlo, hhi]
  have hs_nonneg : 0 ≤ s := by dsimp [s, u1, u2]; linarith only [hdB, hdC, hdb, hdc]
  have hydiff_sq : y1 ^ 2 - y2 ^ 2 ≤ (9 / 8 : ℝ) * (d : ℝ) * s ∧
      -(9 / 8 : ℝ) * (d : ℝ) * s ≤ y1 ^ 2 - y2 ^ 2 := by
    rw [hy1_sq, hy2_sq]
    have hu1_nn : 0 ≤ u1 := add_nonneg hdB hdC
    have hu2_nn : 0 ≤ u2 := add_nonneg hdb hdc
    have hhu1 : 0 ≤ (9 / 8 : ℝ) * (d : ℝ) * u1 := by positivity
    have hhu2 : 0 ≤ (9 / 8 : ℝ) * (d : ℝ) * u2 := by positivity
    have hs1 : s = u1 + u2 := rfl
    exact ⟨by linarith only [hy1_bds.2, hy2_bds.1, hhu1, hs1],
      by linarith only [hy1_bds.1, hy2_bds.2, hhu2, hs1]⟩
  have hydiff : -(9 / 8 : ℝ) * s ≤ y1 - y2 ∧ y1 - y2 ≤ (9 / 8 : ℝ) * s := by
    have hsum_y_pos : 0 < y1 + y2 := add_pos hy1_pos hy2_pos
    have hfac : (y1 - y2) * (y1 + y2) = y1 ^ 2 - y2 ^ 2 := by ring
    have hmul1 : (y1 - y2) * (y1 + y2) ≤ ((9 / 8 : ℝ) * s) * (y1 + y2) := by
      rw [hfac]
      nlinarith only [hydiff_sq.1, hsum_gt, hs_nonneg]
    have hmul2 : (-(9 / 8 : ℝ) * s) * (y1 + y2) ≤ (y1 - y2) * (y1 + y2) := by
      rw [hfac]
      nlinarith only [hydiff_sq.2, hsum_gt, hs_nonneg]
    exact ⟨by nlinarith only [hmul2, hsum_y_pos], by nlinarith only [hmul1, hsum_y_pos]⟩
  have hydiff_sq2 : (y1 - y2) ^ 2 ≤ (81 / 64 : ℝ) * s ^ 2 := by
    nlinarith only [hydiff.1, hydiff.2]
  have h145 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 ≤ (145 / 64 : ℝ) * s ^ 2 := by
    linarith only [hxdiff, hydiff_sq2]
  have hpoly_s : (145 / 64 : ℝ) * s ^ 2 < ((d : ℝ) / 2 + s) ^ 2 := by
    have h64 : 64 * (((d : ℝ) / 2 + s) ^ 2 - (145 / 64 : ℝ) * s ^ 2) =
        16 * (d : ℝ) ^ 2 + 64 * (d : ℝ) * s - 81 * s ^ 2 := by ring
    have hle_s2 : 81 * s ^ 2 ≤ (81 / 2 : ℝ) * (d : ℝ) * s := by
      nlinarith only [hs_le, hs_nonneg]
    nlinarith only [h64, hle_s2, hd_pos, hs_nonneg]
  have ha_sq_ge : ((d : ℝ) / 2 + s) ^ 2 ≤ (G.a : ℝ) ^ 2 := by
    nlinarith only [ha_ge, hd_pos, hs_nonneg]
  have hgap_left : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 < (G.a : ℝ) ^ 2 := by
    linarith only [h145, hpoly_s, ha_sq_ge]
  have h6 : CondT6 G := (condT6_iff_circle_gap h2 h3).mpr ⟨hgap_left, hgap_right⟩
  exact (T2_T3_T6_iff_T2_T3_T4_T5_T6 G).mp ⟨h2, h3, h6⟩

/-- Linear stabilization realizability theorem: any `K4EdgeGraph` of diameter `d ≥ 1` satisfying
`2 * (6 * d - G.perimeter) ≤ d` (equivalently `G.perimeter ≥ 5.5 * d`) satisfies `CondT2_T6` and
therefore realizes an integer tetrahedron. -/
theorem condT2_T6_of_two_mul_sub_le_diameter {G : K4EdgeGraph} {d : ℕ}
    (hd_eq : G.diameter = d) (hd : 1 ≤ d) (hperim : 2 * (6 * d - G.perimeter) ≤ d) :
    CondT2_T6 G := by
  obtain ⟨i, j, hij, hij_eq⟩ := G.exists_edge_eq_diameter
  obtain ⟨τ, hτ1, hτ2⟩ := exists_perm_apply_one_two hij
  let σ : Equiv.Perm (Fin 4) := τ⁻¹
  have hσA : (σ • G).A = d := by
    rw [K4EdgeGraph.smul_A, inv_inv, hτ1, hτ2, hij_eq, hd_eq]
  have hσ_diam : (σ • G).diameter = d := by rw [K4EdgeGraph.smul_diameter, hd_eq]
  have hσ_perim : 2 * (6 * d - (σ • G).perimeter) ≤ d := by
    rw [K4EdgeGraph.smul_perimeter]; exact hperim
  exact (condT2_T6_smul_iff σ G).mp (condT2_T6_of_A_eq_diameter hσA hσ_diam hd hσ_perim)

/-- Arithmetic equivalence `2 * (6 * d - n) ≤ d ↔ 11 * d ≤ 2 * n` when `n ≤ 6 * d`. -/
theorem two_mul_sub_le_iff_eleven_mul_le {n d : ℕ} (hn : n ≤ 6 * d) :
    2 * (6 * d - n) ≤ d ↔ 11 * d ≤ 2 * n := by
  omega

/-- Realizability corollary of `condT2_T6_of_two_mul_sub_le_diameter`: any `K4EdgeGraph` of
diameter `d ≥ 1` with `2 * (6 * d - G.perimeter) ≤ d` comes from an `IntegerTetrahedron`. -/
theorem exists_integerTetrahedron_of_two_mul_sub_le_diameter {G : K4EdgeGraph} {d : ℕ}
    (hd_eq : G.diameter = d) (hd : 1 ≤ d) (hperim : 2 * (6 * d - G.perimeter) ≤ d) :
    ∃ T : IntegerTetrahedron, T.toK4EdgeGraph = G :=
  (exists_integerTetrahedron_iff_T2_T6 G).mpr
    (condT2_T6_of_two_mul_sub_le_diameter hd_eq hd hperim)

/-- Boundary non-realizable graph `(29, 15, 15, 29, 29, 29)` of diameter `29` and perimeter
`146 = 6 * 29 - 28`, satisfying `(T2)`–`(T5)` while failing `(T6)`. -/
@[expose] def stableFailureGraph29 : K4EdgeGraph :=
  ⟨29, 15, 15, 29, 29, 29, by decide, by decide, by decide, by decide, by decide, by decide⟩

theorem stableFailureGraph29_def : stableFailureGraph29 =
    ⟨29, 15, 15, 29, 29, 29, by decide, by decide, by decide, by decide, by decide, by decide⟩ :=
  rfl

@[simp, grind =] theorem stableFailureGraph29_A : stableFailureGraph29.A = 29 := rfl
@[simp, grind =] theorem stableFailureGraph29_B : stableFailureGraph29.B = 15 := rfl
@[simp, grind =] theorem stableFailureGraph29_C : stableFailureGraph29.C = 15 := rfl
@[simp, grind =] theorem stableFailureGraph29_a : stableFailureGraph29.a = 29 := rfl
@[simp, grind =] theorem stableFailureGraph29_b : stableFailureGraph29.b = 29 := rfl
@[simp, grind =] theorem stableFailureGraph29_c : stableFailureGraph29.c = 29 := rfl
@[simp, grind =] theorem stableFailureGraph29_perimeter :
    stableFailureGraph29.perimeter = 146 := rfl
@[simp, grind =] theorem stableFailureGraph29_diameter :
    stableFailureGraph29.diameter = 29 := rfl

/-- `stableFailureGraph29` has perimeter `6 * 29 - 28`. -/
theorem stableFailureGraph29_perimeter_eq_sub :
    stableFailureGraph29.perimeter = 6 * 29 - 28 := rfl

/-- `stableFailureGraph29` satisfies `(T2)`–`(T5)`, fails `(T6)`, and is not realized by any
integer tetrahedron. -/
theorem stableFailureGraph29_properties :
    CondT2 stableFailureGraph29 ∧ CondT3 stableFailureGraph29 ∧ CondT4 stableFailureGraph29 ∧
      CondT5 stableFailureGraph29 ∧ ¬ CondT6 stableFailureGraph29 ∧
      ¬ ∃ T : IntegerTetrahedron, T.toK4EdgeGraph = stableFailureGraph29 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [exists_integerTetrahedron_iff_T2_T6]; decide

end Papers.arxiv_2112_00899
