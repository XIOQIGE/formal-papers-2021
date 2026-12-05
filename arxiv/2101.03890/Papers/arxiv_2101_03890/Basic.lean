module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Yang Hsiao, "The Ant on a Rubber Rope
   Paradox", arXiv:2101.03890 (v1), https://arxiv.org/abs/2101.03890. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Process.HittingTime
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries

/-!
# Deterministic Kinematics of the Ant on a Rubber Rope

This module formalizes the deterministic discrete-time kinematics, the classical deterministic
example, and Lemma 1 of Ting-Yang Hsiao's note on the ant on a rubber rope paradox.

## Main declarations

- `ropeLength`: total length `l₀ + ∑ k ∈ Finset.Icc 1 m, l k` of the rubber rope after `m`
  seconds.
- `antPosition`: physical distance of the ant from the left endpoint after `m` seconds,
  incorporating uniform scaling of the rope at the end of each second.
- `antProgress`: dimensionless fraction `antPosition / ropeLength` of the rope covered by the
  ant after `m` seconds.
- `clampedAntPosition` and `clampedAntProgress`: physically clamped position and fractional
  progress capped at the right endpoint `ropeLength` (progress `1`), together with
  `lemma1_clampedAntProgress_eq` and `reachesEndpointAt_iff_clamped`.
- `antSeriesPartialSum`: partial sum `∑ j ∈ Finset.range m, x j / ropeLength l₀ l j`.
- `antProgress_eq_antSeriesPartialSum`: Lemma 1, proving that the fractional progress after `m`
  seconds equals `antSeriesPartialSum l₀ x l m`.
- `classical_antProgress_eq`, `classical_antProgress_eq_harmonic`, and
  `classical_ant_reaches_endpoint`: Section 1's classical `1` km rope / `1` cm per second
  calculation (including the `harmonic m` link) and proof that the ant reaches the right endpoint.
- `ReachesEndpointAt` and `arrivalTime`: arrival predicate and hitting time `T ∈ ℕ∞`, defined via
  `MeasureTheory.hittingAfter`, with `arrivalTime_pos` and `arrivalTime_eq_sInf_partialSum`.

## Source correspondence

- Source: `arXiv:2101.03890v1` (`main.tex`).
- Section 1, Equation `\eqref{eqn: l0}`: `classical_antProgress_eq`,
  `classical_antProgress_eq_harmonic`, `classical_ant_reaches_endpoint`.
- Section 2, Lemma 1 (`\eqref{eqn: 200}`): `antProgress_succ`,
  `antProgress_eq_antSeriesPartialSum`, `lemma1_clampedAntProgress_eq`,
  `not_reachesEndpointAt_of_lt_arrivalTime`.
- Section 2, Proof of Theorem 1 (definition of `T`): `arrivalTime`, `arrivalTime_pos`,
  `arrivalTime_eq_sInf_partialSum`.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_03890

open scoped BigOperators
open Filter Finset

public section

/-- Total length of the rubber rope after `m` seconds, starting from initial length `l₀` and
stretching by `l k` units at the end of the `k`-th second for `1 ≤ k ≤ m`. -/
@[expose] def ropeLength (l₀ : ℝ) (l : ℕ → ℝ) (m : ℕ) : ℝ :=
  l₀ + ∑ k ∈ Finset.Icc 1 m, l k

/-- Definitional unfolding of `ropeLength`. -/
theorem ropeLength_def (l₀ : ℝ) (l : ℕ → ℝ) (m : ℕ) :
    ropeLength l₀ l m = l₀ + ∑ k ∈ Finset.Icc 1 m, l k := rfl

@[simp]
theorem ropeLength_zero (l₀ : ℝ) (l : ℕ → ℝ) : ropeLength l₀ l 0 = l₀ := by
  simp [ropeLength]

@[simp]
theorem ropeLength_succ (l₀ : ℝ) (l : ℕ → ℝ) (m : ℕ) :
    ropeLength l₀ l (m + 1) = ropeLength l₀ l m + l (m + 1) := by
  simp [ropeLength, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), add_assoc]

/-- The rope length remains strictly positive when `0 < l₀` and all stretch increments up to
step `m` are nonnegative. -/
theorem ropeLength_pos {l₀ : ℝ} {l : ℕ → ℝ} {m : ℕ}
    (hl₀ : 0 < l₀) (hl : ∀ k ∈ Finset.Icc 1 m, 0 ≤ l k) :
    0 < ropeLength l₀ l m := by
  rw [ropeLength_def]
  exact add_pos_of_pos_of_nonneg hl₀ (Finset.sum_nonneg hl)

/-- The rope length is nonzero when `0 < l₀` and all stretch increments up to step `m` are
nonnegative. -/
theorem ropeLength_ne_zero {l₀ : ℝ} {l : ℕ → ℝ} {m : ℕ}
    (hl₀ : 0 < l₀) (hl : ∀ k ∈ Finset.Icc 1 m, 0 ≤ l k) :
    ropeLength l₀ l m ≠ 0 :=
  (ropeLength_pos hl₀ hl).ne'

/-- The rope length is monotone in the number of elapsed seconds when all stretch increments
are nonnegative. -/
theorem ropeLength_mono {l₀ : ℝ} {l : ℕ → ℝ} (hl : ∀ k ≥ 1, 0 ≤ l k) {m n : ℕ} (hmn : m ≤ n) :
    ropeLength l₀ l m ≤ ropeLength l₀ l n := by
  simp only [ropeLength_def]
  gcongr
  intro k hk _
  exact hl k (Finset.mem_Icc.mp hk).1

/-- Physical distance of the ant from the left endpoint of the rope after `m` seconds: during
the `(m + 1)`-st second the ant crawls `x m` units along the rope of length `ropeLength l₀ l m`,
and then the rope uniformly stretches to `ropeLength l₀ l (m + 1)`. -/
@[expose] noncomputable def antPosition (l₀ : ℝ) (x l : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (antPosition l₀ x l m + x m) * (ropeLength l₀ l (m + 1) / ropeLength l₀ l m)

@[simp]
theorem antPosition_zero (l₀ : ℝ) (x l : ℕ → ℝ) : antPosition l₀ x l 0 = 0 := rfl

@[simp]
theorem antPosition_succ (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) :
    antPosition l₀ x l (m + 1) =
      (antPosition l₀ x l m + x m) * (ropeLength l₀ l (m + 1) / ropeLength l₀ l m) := rfl

/-- The ant's physical distance from the left endpoint is nonnegative when `0 < l₀` and all
step lengths and stretch increments are nonnegative. -/
theorem antPosition_nonneg {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hx : ∀ j, 0 ≤ x j) (hl : ∀ k ≥ 1, 0 ≤ l k) (m : ℕ) :
    0 ≤ antPosition l₀ x l m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [antPosition_succ]
    refine mul_nonneg (add_nonneg ih (hx m)) (div_nonneg ?_ ?_)
    · exact le_of_lt (ropeLength_pos hl₀ fun k hk ↦ hl k (Finset.mem_Icc.mp hk).1)
    · exact le_of_lt (ropeLength_pos hl₀ fun k hk ↦ hl k (Finset.mem_Icc.mp hk).1)

/-- Fraction of the total rubber rope length covered by the ant after `m` seconds. -/
@[expose] noncomputable def antProgress (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) : ℝ :=
  antPosition l₀ x l m / ropeLength l₀ l m

/-- Definitional unfolding of `antProgress`. -/
theorem antProgress_def (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) :
    antProgress l₀ x l m = antPosition l₀ x l m / ropeLength l₀ l m := rfl

@[simp]
theorem antProgress_zero (l₀ : ℝ) (x l : ℕ → ℝ) : antProgress l₀ x l 0 = 0 := by
  simp [antProgress]

/-- Uniform stretching at the end of the `(m + 1)`-st second preserves the ant's fractional
progress, so `antProgress` increases by `x m / ropeLength l₀ l m`. -/
theorem antProgress_succ {l₀ : ℝ} {x l : ℕ → ℝ} {m : ℕ}
    (hR : ropeLength l₀ l (m + 1) ≠ 0) :
    antProgress l₀ x l (m + 1) = antProgress l₀ x l m + x m / ropeLength l₀ l m := by
  rw [antProgress_def, antPosition_succ, mul_div_assoc, div_right_comm, div_self hR, one_div,
    ← div_eq_mul_inv, add_div, antProgress_def]

/-- Physically clamped distance of the ant from the left endpoint of the rope after `m`
seconds: at each step the ant advances and stretches with the rope, capped at the right
endpoint `ropeLength l₀ l (m + 1)`. -/
@[expose] noncomputable def clampedAntPosition (l₀ : ℝ) (x l : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    min (ropeLength l₀ l (m + 1))
      ((clampedAntPosition l₀ x l m + x m) * (ropeLength l₀ l (m + 1) / ropeLength l₀ l m))

@[simp]
theorem clampedAntPosition_zero (l₀ : ℝ) (x l : ℕ → ℝ) :
    clampedAntPosition l₀ x l 0 = 0 := rfl

@[simp]
theorem clampedAntPosition_succ (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) :
    clampedAntPosition l₀ x l (m + 1) =
      min (ropeLength l₀ l (m + 1))
        ((clampedAntPosition l₀ x l m + x m) *
          (ropeLength l₀ l (m + 1) / ropeLength l₀ l m)) := rfl

/-- When `0 < l₀` and all step lengths and stretch increments are nonnegative, the physically
clamped position equals `min (ropeLength l₀ l m) (antPosition l₀ x l m)`. -/
theorem clampedAntPosition_eq_min {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hx : ∀ j, 0 ≤ x j) (hl : ∀ k ≥ 1, 0 ≤ l k) (m : ℕ) :
    clampedAntPosition l₀ x l m = min (ropeLength l₀ l m) (antPosition l₀ x l m) := by
  induction m with
  | zero =>
    rw [clampedAntPosition_zero, antPosition_zero, ropeLength_zero]
    exact (min_eq_right hl₀.le).symm
  | succ m ih =>
    have hRm : 0 < ropeLength l₀ l m :=
      ropeLength_pos hl₀ fun k hk ↦ hl k (Finset.mem_Icc.mp hk).1
    have hRm1 : 0 < ropeLength l₀ l (m + 1) :=
      ropeLength_pos hl₀ fun k hk ↦ hl k (Finset.mem_Icc.mp hk).1
    rw [clampedAntPosition_succ, ih]
    set c : ℝ := ropeLength l₀ l (m + 1) / ropeLength l₀ l m
    have hc : 0 ≤ c := div_nonneg hRm1.le hRm.le
    have hRc : ropeLength l₀ l m * c = ropeLength l₀ l (m + 1) :=
      mul_div_cancel₀ _ hRm.ne'
    rw [← min_add_add_right, min_mul_of_nonneg _ _ hc, add_mul, hRc,
      ← antPosition_succ, ← min_assoc]
    have hle : ropeLength l₀ l (m + 1) ≤ ropeLength l₀ l (m + 1) + x m * c :=
      le_add_of_nonneg_right (mul_nonneg (hx m) hc)
    rw [min_eq_left hle]

/-- Physically clamped fraction of the total rubber rope length covered by the ant after `m`
seconds, capped at `1`. -/
@[expose] noncomputable def clampedAntProgress (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) : ℝ :=
  clampedAntPosition l₀ x l m / ropeLength l₀ l m

/-- Definitional unfolding of `clampedAntProgress`. -/
theorem clampedAntProgress_def (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) :
    clampedAntProgress l₀ x l m = clampedAntPosition l₀ x l m / ropeLength l₀ l m := rfl

@[simp]
theorem clampedAntProgress_zero (l₀ : ℝ) (x l : ℕ → ℝ) :
    clampedAntProgress l₀ x l 0 = 0 := by
  simp [clampedAntProgress]

/-- When `0 < l₀` and all step lengths and stretch increments are nonnegative, the physically
clamped fractional progress equals `min 1 (antProgress l₀ x l m)`. -/
theorem clampedAntProgress_eq_min {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hx : ∀ j, 0 ≤ x j) (hl : ∀ k ≥ 1, 0 ≤ l k) (m : ℕ) :
    clampedAntProgress l₀ x l m = min 1 (antProgress l₀ x l m) := by
  have hRm : 0 < ropeLength l₀ l m :=
    ropeLength_pos hl₀ fun k hk ↦ hl k (Finset.mem_Icc.mp hk).1
  rw [clampedAntProgress_def, clampedAntPosition_eq_min hl₀ hx hl m, antProgress_def,
    div_eq_mul_inv, div_eq_mul_inv, min_mul_of_nonneg _ _ (inv_nonneg.mpr hRm.le),
    mul_inv_cancel₀ hRm.ne']

/-- Cumulative sum `∑ j ∈ Finset.range m, x j / ropeLength l₀ l j` of the per-step fractional
increments over the first `m` seconds. -/
@[expose] noncomputable def antSeriesPartialSum (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range m, x j / ropeLength l₀ l j

/-- Definitional unfolding of `antSeriesPartialSum`. -/
theorem antSeriesPartialSum_def (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) :
    antSeriesPartialSum l₀ x l m = ∑ j ∈ Finset.range m, x j / ropeLength l₀ l j := rfl

@[simp]
theorem antSeriesPartialSum_zero (l₀ : ℝ) (x l : ℕ → ℝ) :
    antSeriesPartialSum l₀ x l 0 = 0 := by
  simp [antSeriesPartialSum]

@[simp]
theorem antSeriesPartialSum_succ (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) :
    antSeriesPartialSum l₀ x l (m + 1) =
      antSeriesPartialSum l₀ x l m + x m / ropeLength l₀ l m := by
  simp [antSeriesPartialSum, Finset.sum_range_succ]

/-- The partial sums `antSeriesPartialSum l₀ x l` are monotone in `m` when `0 < l₀` and all step
lengths and stretch increments are nonnegative. -/
theorem antSeriesPartialSum_mono {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hx : ∀ j, 0 ≤ x j) (hl : ∀ k ≥ 1, 0 ≤ l k) {m n : ℕ} (hmn : m ≤ n) :
    antSeriesPartialSum l₀ x l m ≤ antSeriesPartialSum l₀ x l n := by
  simp only [antSeriesPartialSum_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn) fun j _ _ ↦ ?_
  refine div_nonneg (hx j) (le_of_lt ?_)
  exact ropeLength_pos hl₀ fun k hk ↦ hl k (Finset.mem_Icc.mp hk).1

/-- **Lemma 1** (`arXiv:2101.03890v1`, Section 2, Equation `\eqref{eqn: 200}`): after `m`
seconds, provided the intermediate rope lengths are nonzero, the ant's fractional progress
along the rubber rope equals `∑ j ∈ Finset.range m, x j / (l₀ + ∑ k ∈ Finset.Icc 1 j, l k)`. -/
theorem antProgress_eq_antSeriesPartialSum (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ)
    (hR : ∀ k ≤ m, ropeLength l₀ l k ≠ 0) :
    antProgress l₀ x l m = antSeriesPartialSum l₀ x l m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [antProgress_succ (hR (m + 1) (le_refl _)),
      ih (fun k hk ↦ hR k (Nat.le_succ_of_le hk)), antSeriesPartialSum_succ]

/-- Corollary of Lemma 1 under positivity of `l₀` and nonnegativity of the stretch increments. -/
theorem antProgress_eq_of_pos {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hl : ∀ k ≥ 1, 0 ≤ l k) (m : ℕ) :
    antProgress l₀ x l m = antSeriesPartialSum l₀ x l m := by
  refine antProgress_eq_antSeriesPartialSum l₀ x l m fun k _ ↦ ?_
  exact ropeLength_ne_zero hl₀ fun r hr ↦ hl r (Finset.mem_Icc.mp hr).1

/-- **Lemma 1 (clamped kinematics form)** (`arXiv:2101.03890v1`, Section 2, Equation
`\eqref{eqn: 200}`): if at the `m`-th second the ant has not yet reached the right endpoint
(`clampedAntProgress l₀ x l m < 1`), then its clamped fractional progress equals the partial
sum `antSeriesPartialSum l₀ x l m`. -/
theorem lemma1_clampedAntProgress_eq {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hx : ∀ j, 0 ≤ x j) (hl : ∀ k ≥ 1, 0 ≤ l k) {m : ℕ}
    (hm : clampedAntProgress l₀ x l m < 1) :
    clampedAntProgress l₀ x l m = antSeriesPartialSum l₀ x l m := by
  rw [clampedAntProgress_eq_min hl₀ hx hl m] at hm ⊢
  have hlt : antProgress l₀ x l m < 1 := by
    by_contra! hle
    rw [min_eq_left hle] at hm
    exact lt_irrefl _ hm
  rw [min_eq_right hlt.le, antProgress_eq_of_pos hl₀ hl m]

/-- Predicate stating that the ant has reached (or passed) the right endpoint of the rubber rope
at the `m`-th second, i.e., its fractional progress is at least `1`. -/
@[expose] def ReachesEndpointAt (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) : Prop :=
  1 ≤ antProgress l₀ x l m

/-- Definitional unfolding of `ReachesEndpointAt`. -/
theorem reachesEndpointAt_iff (l₀ : ℝ) (x l : ℕ → ℝ) (m : ℕ) :
    ReachesEndpointAt l₀ x l m ↔ 1 ≤ antProgress l₀ x l m := Iff.rfl

/-- Equivalent clamped-progress characterization of `ReachesEndpointAt`: under `0 < l₀`,
`0 ≤ x j`, and `0 ≤ l k`, the ant has reached the right endpoint at second `m` if and only
if `clampedAntProgress l₀ x l m = 1`. -/
theorem reachesEndpointAt_iff_clamped {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hx : ∀ j, 0 ≤ x j) (hl : ∀ k ≥ 1, 0 ≤ l k) (m : ℕ) :
    ReachesEndpointAt l₀ x l m ↔ clampedAntProgress l₀ x l m = 1 := by
  rw [reachesEndpointAt_iff, clampedAntProgress_eq_min hl₀ hx hl m, min_eq_left_iff]

/-- Equivalent formulation of `ReachesEndpointAt` in terms of `antSeriesPartialSum`. -/
theorem reachesEndpointAt_iff_le_antSeriesPartialSum {l₀ : ℝ} {x l : ℕ → ℝ} {m : ℕ}
    (hR : ∀ k ≤ m, ropeLength l₀ l k ≠ 0) :
    ReachesEndpointAt l₀ x l m ↔ 1 ≤ antSeriesPartialSum l₀ x l m := by
  rw [reachesEndpointAt_iff, antProgress_eq_antSeriesPartialSum l₀ x l m hR]

/-- Equivalent physical-position formulation of `ReachesEndpointAt`. -/
theorem reachesEndpointAt_iff_ropeLength_le_antPosition {l₀ : ℝ} {x l : ℕ → ℝ} {m : ℕ}
    (hR : 0 < ropeLength l₀ l m) :
    ReachesEndpointAt l₀ x l m ↔ ropeLength l₀ l m ≤ antPosition l₀ x l m := by
  rw [reachesEndpointAt_iff, antProgress_def, one_le_div hR]

/-- Once the ant reaches the right endpoint, it remains at or beyond the right endpoint at all
later times when `0 < l₀`, `0 ≤ x j`, and `0 ≤ l k`. -/
theorem reachesEndpointAt_mono {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hx : ∀ j, 0 ≤ x j) (hl : ∀ k ≥ 1, 0 ≤ l k) {m n : ℕ} (hmn : m ≤ n)
    (hm : ReachesEndpointAt l₀ x l m) :
    ReachesEndpointAt l₀ x l n := by
  rw [reachesEndpointAt_iff, antProgress_eq_of_pos hl₀ hl] at hm ⊢
  exact hm.trans (antSeriesPartialSum_mono hl₀ hx hl hmn)

/-- First arrival time `T ∈ ℕ∞` at which the ant reaches the right endpoint of the rubber rope,
defined via `MeasureTheory.hittingAfter`, with `⊤` (`∞`) when the ant never reaches the right
endpoint. -/
@[expose] noncomputable def arrivalTime (l₀ : ℝ) (x l : ℕ → ℝ) : ℕ∞ :=
  MeasureTheory.hittingAfter (fun m (_ : Unit) ↦ antProgress l₀ x l m) (Set.Ici 1) 0 ()

/-- Characterization of `arrivalTime` as the `sInf` of arrival seconds in `ℕ∞`. -/
theorem arrivalTime_def (l₀ : ℝ) (x l : ℕ → ℝ) :
    arrivalTime l₀ x l = sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ ReachesEndpointAt l₀ x l m} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro n ⟨m, rfl, hm⟩
    exact MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le m) hm
  · by_cases htop : arrivalTime l₀ x l = ⊤
    · rw [htop]
      exact le_top
    · have hmem : ReachesEndpointAt l₀ x l (arrivalTime l₀ x l).untopA :=
        MeasureTheory.hittingAfter_mem_set_of_ne_top htop
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
      have huntop : (arrivalTime l₀ x l).untopA = m := by
        rw [← hm]
        rfl
      rw [huntop] at hmem
      exact sInf_le ⟨m, hm.symm, hmem⟩

/-- The arrival time is finite (`< ⊤`) if and only if there exists a finite second `m : ℕ` at
which the ant reaches the right endpoint. -/
theorem arrivalTime_lt_top_iff (l₀ : ℝ) (x l : ℕ → ℝ) :
    arrivalTime l₀ x l < ⊤ ↔ ∃ m : ℕ, ReachesEndpointAt l₀ x l m := by
  have htop : arrivalTime l₀ x l = ⊤ ↔ ∀ j : ℕ, 0 ≤ j → ¬ ReachesEndpointAt l₀ x l j :=
    MeasureTheory.hittingAfter_eq_top_iff
  rw [lt_top_iff_ne_top, ne_eq, htop]
  simp

/-- If the ant reaches the right endpoint at second `m`, then `arrivalTime l₀ x l ≤ m`. -/
theorem arrivalTime_le_natCast_of_reachesEndpointAt {l₀ : ℝ} {x l : ℕ → ℝ} {m : ℕ}
    (hm : ReachesEndpointAt l₀ x l m) :
    arrivalTime l₀ x l ≤ (m : ℕ∞) :=
  MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le m) hm

/-- If `m < arrivalTime l₀ x l`, then at the `m`-th second the ant has not yet reached the
right endpoint of the rope. -/
theorem not_reachesEndpointAt_of_lt_arrivalTime {l₀ : ℝ} {x l : ℕ → ℝ} {m : ℕ}
    (hm : (m : ℕ∞) < arrivalTime l₀ x l) :
    ¬ ReachesEndpointAt l₀ x l m :=
  MeasureTheory.notMem_of_lt_hittingAfter hm (Nat.zero_le m)

/-- Because `antProgress l₀ x l 0 = 0 < 1`, the arrival time is strictly positive. -/
theorem arrivalTime_pos (l₀ : ℝ) (x l : ℕ → ℝ) : 0 < arrivalTime l₀ x l := by
  rw [← not_le]
  intro hle
  obtain ⟨j, hj, h1⟩ := MeasureTheory.hittingAfter_le_iff.mp hle
  rw [Set.Icc_self, Set.mem_singleton_iff] at hj
  subst hj
  simp only [Set.mem_Ici, antProgress_zero] at h1
  linarith

/-- **Section 2, Proof of Theorem 1 (definition of `T`)**: when `0 < l₀` and `0 ≤ l k`,
`arrivalTime l₀ x l` equals
`sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ 1 ≤ antSeriesPartialSum l₀ x l m}`. -/
theorem arrivalTime_eq_sInf_partialSum {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hl : ∀ k ≥ 1, 0 ≤ l k) :
    arrivalTime l₀ x l =
      sInf {n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ 1 ≤ antSeriesPartialSum l₀ x l m} := by
  rw [arrivalTime_def]
  simp_rw [reachesEndpointAt_iff, antProgress_eq_of_pos hl₀ hl]

/-- Physical hitting-time characterization of `arrivalTime`: under `0 < l₀`, `0 ≤ x j`, and
`0 ≤ l k`, `arrivalTime l₀ x l` coincides with the first hitting time of `{1}` by the
physically clamped fractional progress `clampedAntProgress l₀ x l`. -/
theorem arrivalTime_eq_hittingAfter_clamped {l₀ : ℝ} {x l : ℕ → ℝ} (hl₀ : 0 < l₀)
    (hx : ∀ j, 0 ≤ x j) (hl : ∀ k ≥ 1, 0 ≤ l k) :
    arrivalTime l₀ x l =
      MeasureTheory.hittingAfter (fun m (_ : Unit) ↦ clampedAntProgress l₀ x l m) {1} 0 () := by
  refine le_antisymm ?_ ?_
  · by_cases htop :
        MeasureTheory.hittingAfter (fun m (_ : Unit) ↦ clampedAntProgress l₀ x l m) {1} 0 () = ⊤
    · rw [htop]
      exact le_top
    · set T' :=
        MeasureTheory.hittingAfter (fun m (_ : Unit) ↦ clampedAntProgress l₀ x l m) {1} 0 ()
      have hmem : clampedAntProgress l₀ x l T'.untopA ∈ ({1} : Set ℝ) :=
        MeasureTheory.hittingAfter_mem_set_of_ne_top htop
      rw [Set.mem_singleton_iff] at hmem
      have hreach : ReachesEndpointAt l₀ x l T'.untopA :=
        (reachesEndpointAt_iff_clamped hl₀ hx hl T'.untopA).mpr hmem
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
      have huntop : T'.untopA = m := by
        rw [← hm]
        rfl
      rw [huntop] at hreach
      have hle : arrivalTime l₀ x l ≤ (m : ℕ∞) :=
        arrivalTime_le_natCast_of_reachesEndpointAt hreach
      exact hle.trans_eq hm
  · by_cases htop : arrivalTime l₀ x l = ⊤
    · rw [htop]
      exact le_top
    · have hreach : ReachesEndpointAt l₀ x l (arrivalTime l₀ x l).untopA :=
        MeasureTheory.hittingAfter_mem_set_of_ne_top htop
      have hclamp : clampedAntProgress l₀ x l (arrivalTime l₀ x l).untopA = 1 :=
        (reachesEndpointAt_iff_clamped hl₀ hx hl _).mp hreach
      obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp htop
      have huntop : (arrivalTime l₀ x l).untopA = m := by
        rw [← hm]
        rfl
      rw [huntop] at hclamp
      have hle :
          MeasureTheory.hittingAfter (fun k (_ : Unit) ↦ clampedAntProgress l₀ x l k) {1} 0 () ≤
            (m : WithTop ℕ) :=
        MeasureTheory.hittingAfter_le_of_mem (Nat.zero_le m) hclamp
      exact hle.trans_eq hm

/-- In the classical deterministic paradox (`l₀ = 100000` cm = `1` km, `x j = 1` cm/s,
`l k = 100000` cm/s), the rope length after `m` seconds is `100000 * (m + 1)` cm. -/
theorem classical_ropeLength_eq (m : ℕ) :
    ropeLength 100000 (fun _ ↦ 100000) m = 100000 * (m + 1 : ℝ) := by
  rw [ropeLength_def, Finset.sum_const, Nat.card_Icc]
  simp only [Nat.add_sub_cancel, nsmul_eq_mul]
  ring

/-- **Section 1, Equation `\eqref{eqn: l0}`**: in the classical deterministic paradox, after `m`
seconds the ant's fractional progress along the rubber rope is
`(1 / 100000) * ∑ k ∈ Finset.range m, 1 / (k + 1)`. -/
theorem classical_antProgress_eq (m : ℕ) :
    antProgress 100000 (fun _ ↦ 1) (fun _ ↦ 100000) m =
      (1 / 100000 : ℝ) * ∑ k ∈ Finset.range m, (1 / (k + 1 : ℝ)) := by
  rw [antProgress_eq_of_pos (by norm_num) (fun _ _ ↦ by norm_num), antSeriesPartialSum_def]
  simp_rw [classical_ropeLength_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (100000 : ℝ) ≠ 0 := by norm_num
  have h2 : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp [h1, h2]

/-- **Section 1, Equation `\eqref{eqn: l0}` (harmonic-number form)**: in the classical
deterministic paradox, after `m` seconds the ant's fractional progress equals `(1 / 100000)`
times the `m`-th harmonic number `harmonic m`. -/
theorem classical_antProgress_eq_harmonic (m : ℕ) :
    antProgress 100000 (fun _ ↦ 1) (fun _ ↦ 100000) m =
      (1 / 100000 : ℝ) * (harmonic m : ℝ) := by
  rw [classical_antProgress_eq, harmonic]
  push_cast
  simp only [one_div]

/-- **Section 1 (Classical Deterministic Paradox)**: because the harmonic series diverges, the
ant reaches the right endpoint of the rubber rope in finite time. -/
theorem classical_ant_reaches_endpoint :
    ∃ m : ℕ, ReachesEndpointAt 100000 (fun _ ↦ 1) (fun _ ↦ 100000) m := by
  have hharm := (Filter.tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop) 100000
  obtain ⟨m, hm⟩ := hharm.exists
  refine ⟨m, ?_⟩
  rw [reachesEndpointAt_iff, classical_antProgress_eq]
  linarith

/-- In the classical deterministic paradox, the physically clamped fractional progress reaches `1`
in finite time. -/
theorem classical_clampedAntProgress_reaches_one :
    ∃ m : ℕ, clampedAntProgress 100000 (fun _ ↦ 1) (fun _ ↦ 100000) m = 1 := by
  obtain ⟨m, hm⟩ := classical_ant_reaches_endpoint
  exact ⟨m, (reachesEndpointAt_iff_clamped (by norm_num) (fun _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num) m).mp hm⟩

/-- Finite arrival time in the classical deterministic paradox. -/
theorem classical_arrivalTime_lt_top :
    arrivalTime 100000 (fun _ ↦ 1) (fun _ ↦ 100000) < ⊤ :=
  (arrivalTime_lt_top_iff _ _ _).mpr classical_ant_reaches_endpoint

end

end Papers.arxiv_2101_03890
