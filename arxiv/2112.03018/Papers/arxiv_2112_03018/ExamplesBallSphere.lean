module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Mohar, "Min-max theorem for the game
   of Cops and Robber on geodesic spaces", arXiv:2112.03018, https://arxiv.org/abs/2112.03018.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.WassersteinFisherRao.Triangle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2112_03018.GameDefs

import PaperLib.Geometry.Sphere.VoronoiComparison
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import TauCeti.Analysis.InnerProductSpace.Sphere.Trigonometric

/-!
# Section 3 Examples 1 and 2: The Closed Unit Ball and the Round Sphere

Formalization of Section 3, Examples 1 and 2 of Bojan Mohar, *Min-max theorem for the game of
Cops and Robber on geodesic spaces* (`arXiv:2112.03018`,
`CR_geodesic_spaces_minmaxthm.tex`):

1. **The closed unit `n`-ball `B^n`** (`ClosedUnitBall n := Metric.closedBall 0 1` in
   `EuclideanSpace ℝ (Fin n)`): using Mohar's Markovian radial-tracking cop strategy
   `ballRadialCopStrategy`, we prove `valR (ClosedUnitBall n) 1 = 0`,
   `valC (ClosedUnitBall n) 1 = 0`, `CopsWin (ClosedUnitBall n) 1`, and
   `copNumber (ClosedUnitBall n) = 1` for every `n : ℕ`. We also formalize Besicovitch's
   evasion spiral for `2 ≤ n` (`¬ CopsAlwaysCatch (ClosedUnitBall n) 1`, hence
   `1 < strongCopNumber (ClosedUnitBall n)`), contrasting `c(B^n) = 1 < c₁(B^n)` and verifying
   both `n = 0` (`strongCopNumber = 1`) and `n ≥ 1` non-degeneracy.
2. **The round unit `n`-sphere `S^n`** (`RoundSphere n := Metric.GeodesicSphere
   (EuclideanSpace ℝ (Fin (n + 1)))`, geodesic when `[NeZero n]`): using the antipodal robber
   strategy `antipodalRobberStrategy` under constant agility `constAgility ε`, we prove
   `valC (RoundSphere n) 1 = Real.pi`, `valR (RoundSphere n) 1 = Real.pi`,
   `RobberWins (RoundSphere n) 1`, and `(2 : ℕ∞) ≤ copNumber (RoundSphere n)` (`1 < copNumber`).

## Main declarations

- **Example 1 (`ClosedUnitBall n`)**:
  - `Papers.arxiv_2112_03018.ClosedUnitBall`,
    `Papers.arxiv_2112_03018.ballCenter`,
    `Papers.arxiv_2112_03018.radialSegmentSet`,
    `Papers.arxiv_2112_03018.ballRadialStep`,
    `Papers.arxiv_2112_03018.ballRadialCopStrategy`,
    `Papers.arxiv_2112_03018.valR_closedUnitBall_one`,
    `Papers.arxiv_2112_03018.valC_closedUnitBall_one`,
    `Papers.arxiv_2112_03018.copsWin_closedUnitBall_one`,
    `Papers.arxiv_2112_03018.copNumber_closedUnitBall`,
    `Papers.arxiv_2112_03018.not_copsAlwaysCatch_closedUnitBall_one`,
    `Papers.arxiv_2112_03018.one_lt_strongCopNumber_closedUnitBall`.
- **Example 2 (`RoundSphere n`)**:
  - `Papers.arxiv_2112_03018.RoundSphere`,
    `Papers.arxiv_2112_03018.RoundSphere.northPole`,
    `Papers.arxiv_2112_03018.RoundSphere.antipode`,
    `Papers.arxiv_2112_03018.RoundSphere.instIsGeodesicSpaceRoundSphere`,
    `Papers.arxiv_2112_03018.antipodalRobberMoveStrategy`,
    `Papers.arxiv_2112_03018.antipodalRobberStrategy`,
    `Papers.arxiv_2112_03018.roundSphere_geodesic_and_diam`,
    `Papers.arxiv_2112_03018.valC_roundSphere_one`,
    `Papers.arxiv_2112_03018.valR_roundSphere_one`,
    `Papers.arxiv_2112_03018.robberWins_roundSphere_one`,
    `Papers.arxiv_2112_03018.two_le_copNumber_roundSphere`,
    `Papers.arxiv_2112_03018.one_lt_copNumber_roundSphere`.

## Source correspondence

- `CR_geodesic_spaces_minmaxthm.tex`:
  - Section 3, Footnote 1 & Example 1 (`1. The n-ball`, lines 127, 170–176).
  - Section 3, Example 2 (`2. The n-sphere`, lines 180–184).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03018

open scoped RealInnerProductSpace

section BallExample

/-! ### 1. Example 1: The Closed Unit `n`-Ball `B^n` -/

/-- The closed unit `n`-ball `B^n = {x ∈ ℝⁿ | ‖x‖₂ ≤ 1}` in `EuclideanSpace ℝ (Fin n)`. -/
abbrev ClosedUnitBall (n : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

lemma closedUnitBall_def (n : ℕ) :
    ClosedUnitBall n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by rfl

/-- The origin `0` viewed inside `ClosedUnitBall n`. -/
def ballCenter (n : ℕ) : ClosedUnitBall n :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

@[simp]
lemma ballCenter_coe (n : ℕ) :
    ((ballCenter n : ClosedUnitBall n) : EuclideanSpace ℝ (Fin n)) = 0 := by rfl

lemma norm_coe_le_one {n : ℕ} (x : ClosedUnitBall n) :
    ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
  rw [← dist_zero_right]
  exact Metric.mem_closedBall.mp x.2

lemma dist_ballCenter_le_one {n : ℕ} (x : ClosedUnitBall n) :
    dist x (ballCenter n) ≤ 1 := by
  change dist (x : EuclideanSpace ℝ (Fin n)) 0 ≤ 1
  rw [dist_zero_right]
  exact norm_coe_le_one x

lemma dist_closedUnitBall_le_two {n : ℕ} (x y : ClosedUnitBall n) : dist x y ≤ 2 := by
  calc
    dist x y ≤ dist x (ballCenter n) + dist (ballCenter n) y := dist_triangle _ _ _
    _ = dist x (ballCenter n) + dist y (ballCenter n) := by rw [dist_comm (ballCenter n) y]
    _ ≤ 1 + 1 := add_le_add (dist_ballCenter_le_one x) (dist_ballCenter_le_one y)
    _ = 2 := by norm_num

local instance instNonemptyClosedUnitBall (n : ℕ) : Nonempty (ClosedUnitBall n) :=
  ⟨ballCenter n⟩

local instance instCompactSpaceClosedUnitBall (n : ℕ) : CompactSpace (ClosedUnitBall n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

local instance instIsGeodesicSpaceClosedUnitBall (n : ℕ) :
    TauCeti.IsGeodesicSpace (ClosedUnitBall n) :=
  instIsGeodesicSpaceClosedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Non-vacuity check for `n = 0`: `ClosedUnitBall 0` is a singleton, hence `c₁(B⁰) = 1`. -/
theorem subsingleton_closedUnitBall_zero : Subsingleton (ClosedUnitBall 0) :=
  ⟨fun x y ↦ Subtype.ext (Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) y)⟩

/-- Non-vacuity check for `n ≥ 1`: `ClosedUnitBall n` contains antipodal points at
distance `2`. -/
theorem exists_dist_eq_two_closedUnitBall {n : ℕ} [NeZero n] :
    ∃ x y : ClosedUnitBall n, dist x y = 2 := by
  let idx0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx0 1
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  let x : ClosedUnitBall n :=
    ⟨-e0, by simp [Metric.mem_closedBall, dist_zero_right, norm_neg, he0]⟩
  let y : ClosedUnitBall n :=
    ⟨e0, by simp [Metric.mem_closedBall, dist_zero_right, he0]⟩
  refine ⟨x, y, ?_⟩
  change dist (-e0) e0 = 2
  rw [dist_eq_norm, show (-e0) - e0 = (-2 : ℝ) • e0 by rw [neg_smul, two_smul]; abel,
    norm_smul, Real.norm_eq_abs, he0, mul_one]
  norm_num

/-- Parameter subset of `[0, 1]` corresponding to points `β • r'` on the radial segment
`[0, r']` within distance `t` of `c`. -/
def radialSegmentSet {n : ℕ} (r' c : ClosedUnitBall n) (t : ℝ) : Set ℝ :=
  {β ∈ Set.Icc (0 : ℝ) 1 |
    dist (β • (r' : EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) ≤ t}

lemma radialSegmentSet_def {n : ℕ} (r' c : ClosedUnitBall n) (t : ℝ) :
    radialSegmentSet r' c t =
      {β ∈ Set.Icc (0 : ℝ) 1 |
        dist (β • (r' : EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) ≤ t} := by rfl

@[simp]
lemma mem_radialSegmentSet_iff {n : ℕ} {r' c : ClosedUnitBall n} {t β : ℝ} :
    β ∈ radialSegmentSet r' c t ↔
      β ∈ Set.Icc (0 : ℝ) 1 ∧
        dist (β • (r' : EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) ≤ t :=
  Iff.rfl

private lemma isCompact_radialSegmentSet {n : ℕ} (r' c : ClosedUnitBall n) (t : ℝ) :
    IsCompact (radialSegmentSet r' c t) := by
  refine isCompact_Icc.of_isClosed_subset ?_ (fun _ h ↦ h.1)
  have hcont : Continuous (fun β : ℝ ↦
      dist (β • (r' : EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n))) :=
    Continuous.dist (continuous_id.smul continuous_const) continuous_const
  exact isClosed_Icc.inter (isClosed_Iic.preimage hcont)

lemma sSup_radialSegmentSet_mem {n : ℕ} {r' c : ClosedUnitBall n} {t : ℝ}
    (hne : (radialSegmentSet r' c t).Nonempty) :
    sSup (radialSegmentSet r' c t) ∈ radialSegmentSet r' c t :=
  (isCompact_radialSegmentSet r' c t).sSup_mem hne

lemma mem_closedUnitBall_of_mem_Icc {n : ℕ} {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (r' : ClosedUnitBall n) :
    β • (r' : EuclideanSpace ℝ (Fin n)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hβ.1]
  calc
    β * ‖(r' : EuclideanSpace ℝ (Fin n))‖ ≤ 1 * 1 :=
      mul_le_mul hβ.2 (norm_coe_le_one r') (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Mohar's Markovian radial-tracking cop move on `ClosedUnitBall n`: if some point on `[0, r']`
is within distance `t` of `c`, move to the point `β • r'` on `[0, r']` maximizing `β` (closest to
`r'`); otherwise step distance `t` towards `ballCenter n`. -/
noncomputable def ballRadialStep {n : ℕ} (r' c : ClosedUnitBall n) (t : ℝ) : ClosedUnitBall n :=
  let := Classical.propDecidable
  if t < 0 then c
  else if hne : (radialSegmentSet r' c t).Nonempty then
    ⟨sSup (radialSegmentSet r' c t) • (r' : EuclideanSpace ℝ (Fin n)),
      mem_closedUnitBall_of_mem_Icc
        (mem_radialSegmentSet_iff.mp (sSup_radialSegmentSet_mem hne)).1 r'⟩
  else geodesicStep c (ballCenter n) t

lemma ballRadialStep_def {n : ℕ} (r' c : ClosedUnitBall n) (t : ℝ) :
    ballRadialStep r' c t =
      let := Classical.propDecidable
      if t < 0 then c
      else if hne : (radialSegmentSet r' c t).Nonempty then
        ⟨sSup (radialSegmentSet r' c t) • (r' : EuclideanSpace ℝ (Fin n)),
          mem_closedUnitBall_of_mem_Icc
            (mem_radialSegmentSet_iff.mp (sSup_radialSegmentSet_mem hne)).1 r'⟩
      else geodesicStep c (ballCenter n) t := by rfl

lemma dist_ballRadialStep_le {n : ℕ} (r' c : ClosedUnitBall n) {t : ℝ} (ht : 0 ≤ t) :
    dist c (ballRadialStep r' c t) ≤ t := by
  rw [ballRadialStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]
  split_ifs with hne
  · rw [Subtype.dist_eq, dist_comm]
    exact (mem_radialSegmentSet_iff.mp (sSup_radialSegmentSet_mem hne)).2
  · exact dist_geodesicStep_left ht

lemma ballRadialStep_of_nonempty {n : ℕ} {r' c : ClosedUnitBall n} {t : ℝ} (ht : 0 ≤ t)
    (hne : (radialSegmentSet r' c t).Nonempty) :
    (ballRadialStep r' c t : EuclideanSpace ℝ (Fin n)) =
      sSup (radialSegmentSet r' c t) • (r' : EuclideanSpace ℝ (Fin n)) := by
  rw [ballRadialStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]
  split_ifs
  rfl

lemma ballRadialStep_of_empty {n : ℕ} {r' c : ClosedUnitBall n} {t : ℝ} (ht : 0 ≤ t)
    (hemp : ¬ (radialSegmentSet r' c t).Nonempty) :
    ballRadialStep r' c t = geodesicStep c (ballCenter n) t := by
  rw [ballRadialStep_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)]
  split_ifs
  rfl

/-- Mohar's Markovian radial-tracking strategy for one cop on `ClosedUnitBall n`. -/
noncomputable def ballRadialCopStrategy (n : ℕ) : CopStrategy (ClosedUnitBall n) 1 where
  move r' c τ _ := ballRadialStep r' (c 0) (τ 0)
  dist_move_le r' c τ hτ i := by
    rw [Fin.eq_zero i]
    exact dist_ballRadialStep_le r' (c 0) hτ

@[simp]
lemma ballRadialCopStrategy_move (n : ℕ) (r' : ClosedUnitBall n) (c : Fin 1 → ClosedUnitBall n)
    (τ : ℕ → ℝ) (i : Fin 1) :
    (ballRadialCopStrategy n).move r' c τ i = ballRadialStep r' (c 0) (τ 0) := by rfl

private lemma radial_step_advance {n : ℕ} {r r' c : ClosedUnitBall n} {t α : ℝ}
    (ht : 0 ≤ t) (hrr' : dist r r' ≤ t) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hc : (c : EuclideanSpace ℝ (Fin n)) = α • (r : EuclideanSpace ℝ (Fin n))) :
    let β₀ := α + (1 - α) * min 1 t
    β₀ ∈ radialSegmentSet r' c t := by
  intro β₀
  have hmin0 : 0 ≤ min 1 t := le_min zero_le_one ht
  have hmin1 : min 1 t ≤ 1 := min_le_left 1 t
  have hβ0 : 0 ≤ β₀ := add_nonneg hα.1 (mul_nonneg (sub_nonneg.mpr hα.2) hmin0)
  have hβ1 : β₀ ≤ 1 := by
    have hmul : (1 - α) * min 1 t ≤ 1 - α := mul_le_of_le_one_right (sub_nonneg.mpr hα.2) hmin1
    linarith
  refine ⟨⟨hβ0, hβ1⟩, ?_⟩
  rw [hc, dist_eq_norm]
  have hsplit : β₀ • (r' : EuclideanSpace ℝ (Fin n)) - α • (r : EuclideanSpace ℝ (Fin n)) =
      (β₀ - α) • (r' : EuclideanSpace ℝ (Fin n)) +
        α • ((r' : EuclideanSpace ℝ (Fin n)) - (r : EuclideanSpace ℝ (Fin n))) := by
    rw [sub_smul, smul_sub]
    abel
  rw [hsplit]
  have hdiff : β₀ - α = (1 - α) * min 1 t := by ring
  have hdiff_nonneg : 0 ≤ β₀ - α := by
    rw [hdiff]
    exact mul_nonneg (sub_nonneg.mpr hα.2) hmin0
  have hr'norm : ‖(r' : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := norm_coe_le_one r'
  have hrr'norm : ‖(r' : EuclideanSpace ℝ (Fin n)) - (r : EuclideanSpace ℝ (Fin n))‖ ≤ t := by
    simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hrr'
  calc
    ‖(β₀ - α) • (r' : EuclideanSpace ℝ (Fin n)) +
        α • ((r' : EuclideanSpace ℝ (Fin n)) - (r : EuclideanSpace ℝ (Fin n)))‖
      ≤ ‖(β₀ - α) • (r' : EuclideanSpace ℝ (Fin n))‖ +
          ‖α • ((r' : EuclideanSpace ℝ (Fin n)) - (r : EuclideanSpace ℝ (Fin n)))‖ :=
        norm_add_le _ _
    _ = (β₀ - α) * ‖(r' : EuclideanSpace ℝ (Fin n))‖ +
          α * ‖(r' : EuclideanSpace ℝ (Fin n)) - (r : EuclideanSpace ℝ (Fin n))‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hdiff_nonneg, Real.norm_of_nonneg hα.1]
    _ ≤ (β₀ - α) * 1 + α * t := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left hr'norm hdiff_nonneg)
          (mul_le_mul_of_nonneg_left hrr'norm hα.1)
    _ ≤ (1 - α) * t + α * t := by
        rw [hdiff, mul_one]
        linarith [mul_le_mul_of_nonneg_left (min_le_right 1 t) (sub_nonneg.mpr hα.2)]
    _ = t := by ring

private lemma prod_one_add_ge_one_add_sum (δ : ℕ → ℝ) (hδ : ∀ j, 0 ≤ δ j) (k : ℕ) :
    1 + ∑ j ∈ Finset.range k, δ j ≤ ∏ j ∈ Finset.range k, (1 + δ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hsum : 0 ≤ ∑ j ∈ Finset.range k, δ j := Finset.sum_nonneg fun j _ ↦ hδ j
    have hmul : (1 + ∑ j ∈ Finset.range k, δ j) * (1 + δ k) ≤
        (∏ j ∈ Finset.range k, (1 + δ j)) * (1 + δ k) :=
      mul_le_mul_of_nonneg_right ih (by linarith [hδ k])
    nlinarith [hδ k]

private lemma decay_seq_le_inv_one_add_sum (δ : ℕ → ℝ) (hδ0 : ∀ j, 0 ≤ δ j)
    (hδ1 : ∀ j, δ j ≤ 1) :
    let a : ℕ → ℝ := Nat.rec 1 (fun j acc ↦ acc * (1 - δ j))
    ∀ k, 0 ≤ a k ∧ a k * (1 + ∑ j ∈ Finset.range k, δ j) ≤ 1 := by
  intro a
  let b : ℕ → ℝ := fun k ↦ ∏ j ∈ Finset.range k, (1 + δ j)
  have hb_pos : ∀ k, 0 < b k := fun k ↦
    Finset.prod_pos fun j _ ↦ by linarith [hδ0 j]
  have hab : ∀ k, 0 ≤ a k ∧ a k * b k ≤ 1 := by
    intro k
    induction k with
    | zero => simp [a, b]
    | succ k ih =>
      have ha_succ : a (k + 1) = a k * (1 - δ k) := rfl
      have hb_succ : b (k + 1) = b k * (1 + δ k) := Finset.prod_range_succ _ k
      have h0 : 0 ≤ a (k + 1) := by
        rw [ha_succ]
        exact mul_nonneg ih.1 (sub_nonneg.mpr (hδ1 k))
      refine ⟨h0, ?_⟩
      rw [ha_succ, hb_succ]
      have hsq : (1 - δ k) * (1 + δ k) = 1 - δ k ^ 2 := by ring
      have hprod : a k * (1 - δ k) * (b k * (1 + δ k)) = (a k * b k) * (1 - δ k ^ 2) := by
        ring
      rw [hprod]
      have h1sub : 0 ≤ 1 - δ k ^ 2 := by nlinarith [hδ0 k, hδ1 k]
      have hle1 : 1 - δ k ^ 2 ≤ 1 := by nlinarith [hδ0 k]
      calc
        (a k * b k) * (1 - δ k ^ 2) ≤ 1 * 1 := mul_le_mul ih.2 hle1 h1sub zero_le_one
        _ = 1 := one_mul 1
  intro k
  refine ⟨(hab k).1, ?_⟩
  have hle : a k * (1 + ∑ j ∈ Finset.range k, δ j) ≤ a k * b k :=
    mul_le_mul_of_nonneg_left (prod_one_add_ge_one_add_sum δ hδ0 k) (hab k).1
  exact hle.trans (hab k).2

/-- Against Mohar's radial-tracking strategy `ballRadialCopStrategy n`, every robber strategy
under any standard agility achieves outcome `0`. -/
theorem gameOutcome_ballRadialCopStrategy_eq_zero (n : ℕ) {τ : ℕ → ℝ} (hτ : IsAgility τ)
    (s : RobberStrategy (ClosedUnitBall n) 1) :
    gameOutcome τ s (ballRadialCopStrategy n) = 0 := by
  let r : ℕ → ClosedUnitBall n :=
    fun m ↦ (trajectory s.initR s.initC τ s.moveStrat (ballRadialCopStrategy n) m).1
  let c : ℕ → ClosedUnitBall n :=
    fun m ↦ (trajectory s.initR s.initC τ s.moveStrat (ballRadialCopStrategy n) m).2 0
  have hc_step : ∀ m, c (m + 1) = ballRadialStep (r (m + 1)) (c m) (τ m) := fun m ↦ by
    dsimp only [c]
    rw [trajectory_succ]
    simp only [ballRadialCopStrategy_move, shift_iterate, zero_add]
    rfl
  have hex_hit : ∃ m, (radialSegmentSet (r (m + 1)) (c m) (τ m)).Nonempty := by
    by_contra hnone
    have hnone' : ∀ m, ¬ (radialSegmentSet (r (m + 1)) (c m) (τ m)).Nonempty :=
      fun m hm ↦ hnone ⟨m, hm⟩
    obtain ⟨N, hN⟩ := hτ.exists_partialSum_ge 2
    have hdist := dist_geodesicStep_iterate_le (ballCenter n) hτ.nonneg c
      (fun m _ ↦ by rw [hc_step m, ballRadialStep_of_empty (hτ.nonneg m) (hnone' m)])
      (le_refl N)
    have hzero : dist (c N) (ballCenter n) = 0 := by
      refine le_antisymm ?_ dist_nonneg
      exact hdist.trans (max_le (le_refl 0) (by linarith [dist_ballCenter_le_one (c 0)]))
    have hcN : c N = ballCenter n := dist_eq_zero.mp hzero
    refine hnone' N ⟨0, ⟨le_refl 0, zero_le_one⟩, ?_⟩
    rw [zero_smul, hcN, ballCenter_coe, dist_self]
    exact hτ.nonneg N
  obtain ⟨m₀, hm₀⟩ := hex_hit
  let τ' : ℕ → ℝ := shift^[m₀ + 1] τ
  let δ : ℕ → ℝ := fun k ↦ min 1 (τ' k)
  let a : ℕ → ℝ := Nat.rec 1 (fun k acc ↦ acc * (1 - δ k))
  have hτ' : IsAgility τ' := hτ.shift_iterate (m₀ + 1)
  have hδ0 : ∀ k, 0 ≤ δ k := fun k ↦ le_min zero_le_one (hτ'.nonneg k)
  have hδ1 : ∀ k, δ k ≤ 1 := fun k ↦ min_le_left 1 (τ' k)
  have hinv : ∀ k, ∃ α ∈ Set.Icc (0 : ℝ) 1,
      (c (m₀ + 1 + k) : EuclideanSpace ℝ (Fin n)) =
        α • (r (m₀ + 1 + k) : EuclideanSpace ℝ (Fin n))
      ∧ 1 - α ≤ a k := by
    intro k
    induction k with
    | zero =>
      have hmem := sSup_radialSegmentSet_mem hm₀
      refine ⟨sSup (radialSegmentSet (r (m₀ + 1)) (c m₀) (τ m₀)), hmem.1, ?_, ?_⟩
      · rw [Nat.add_zero, hc_step m₀, ballRadialStep_of_nonempty (hτ.nonneg m₀) hm₀]
      · simp [a, hmem.1.1]
    | succ k ih =>
      rcases ih with ⟨α, hα, hcα, hαa⟩
      let m := m₀ + 1 + k
      have hm_τ : τ m = τ' k := by
        simp only [τ', shift_iterate, m]
        congr 1
        omega
      have hrr' : dist (r m) (r (m + 1)) ≤ τ m :=
        trajectory_robber_dist_le s.initR s.initC s.moveStrat (ballRadialCopStrategy n)
          (hτ.nonneg m)
      have hβ₀ := radial_step_advance (hτ.nonneg m) hrr' hα hcα
      have hne' : (radialSegmentSet (r (m + 1)) (c m) (τ m)).Nonempty := ⟨_, hβ₀⟩
      have hmem := sSup_radialSegmentSet_mem hne'
      have hbdd : BddAbove (radialSegmentSet (r (m + 1)) (c m) (τ m)) :=
        ⟨1, fun _ hx ↦ hx.1.2⟩
      have hle_sup : α + (1 - α) * min 1 (τ m) ≤
          sSup (radialSegmentSet (r (m + 1)) (c m) (τ m)) := le_csSup hbdd hβ₀
      refine ⟨sSup (radialSegmentSet (r (m + 1)) (c m) (τ m)), hmem.1, ?_, ?_⟩
      · rw [show m₀ + 1 + (k + 1) = m + 1 by omega, hc_step m,
          ballRadialStep_of_nonempty (hτ.nonneg m) hne']
      · have ha_succ : a (k + 1) = a k * (1 - δ k) := rfl
        rw [ha_succ]
        have h1 : 1 - sSup (radialSegmentSet (r (m + 1)) (c m) (τ m)) ≤
            (1 - α) * (1 - δ k) := by
          change 1 - sSup (radialSegmentSet (r (m + 1)) (c m) (τ m)) ≤
            (1 - α) * (1 - min 1 (τ' k))
          rw [← hm_τ]
          linarith
        have h2 : (1 - α) * (1 - δ k) ≤ a k * (1 - δ k) :=
          mul_le_mul_of_nonneg_right hαa (sub_nonneg.mpr (hδ1 k))
        exact h1.trans h2
  refine le_antisymm ?_ (gameOutcome_nonneg τ s (ballRadialCopStrategy n))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  have hex_a : ∃ k, a k ≤ ε := by
    by_cases hbig : ∃ k, 1 ≤ τ' k
    · obtain ⟨k, hk⟩ := hbig
      refine ⟨k + 1, ?_⟩
      have hδk : δ k = 1 := min_eq_left hk
      have ha_succ : a (k + 1) = a k * (1 - δ k) := rfl
      rw [ha_succ, hδk, sub_self, mul_zero]
      exact hε.le
    · push Not at hbig
      have hδ_eq : ∀ k, δ k = τ' k := fun k ↦ min_eq_right (hbig k).le
      obtain ⟨k, hk⟩ := hτ'.exists_partialSum_ge (1 / ε)
      refine ⟨k, ?_⟩
      have hdec := (decay_seq_le_inv_one_add_sum δ hδ0 hδ1 k)
      have hsum_eq : ∑ j ∈ Finset.range k, δ j = partialSum τ' k := by
        rw [partialSum_def]
        exact Finset.sum_congr rfl fun j _ ↦ hδ_eq j
      rw [hsum_eq] at hdec
      have hpos_sum : 0 < 1 + partialSum τ' k := by linarith [partialSum_nonneg hτ'.isNonneg k]
      have h1 : a k * (1 / ε) ≤ a k * (1 + partialSum τ' k) :=
        mul_le_mul_of_nonneg_left (by linarith) hdec.1
      have h2 : a k * (1 / ε) ≤ 1 := h1.trans hdec.2
      have hdiv : a k / ε = a k * (1 / ε) := by ring
      rw [← hdiv] at h2
      exact (div_le_one hε).mp h2
  obtain ⟨k, hk⟩ := hex_a
  obtain ⟨α, hα, hcα, hαa⟩ := hinv k
  calc
    gameOutcome τ s (ballRadialCopStrategy n)
      ≤ copDist (r (m₀ + 1 + k)) (trajectory s.initR s.initC τ s.moveStrat
          (ballRadialCopStrategy n) (m₀ + 1 + k)).2 :=
        gameOutcomeFrom_le_step _ _ _ _ _ (m₀ + 1 + k)
    _ ≤ dist (r (m₀ + 1 + k)) (c (m₀ + 1 + k)) := copDist_le _ _ 0
    _ = ‖(r (m₀ + 1 + k) : EuclideanSpace ℝ (Fin n)) -
          α • (r (m₀ + 1 + k) : EuclideanSpace ℝ (Fin n))‖ := by
        rw [Subtype.dist_eq, dist_eq_norm, hcα]
    _ = (1 - α) * ‖(r (m₀ + 1 + k) : EuclideanSpace ℝ (Fin n))‖ := by
        rw [show (r (m₀ + 1 + k) : EuclideanSpace ℝ (Fin n)) -
            α • (r (m₀ + 1 + k) : EuclideanSpace ℝ (Fin n)) =
            (1 - α) • (r (m₀ + 1 + k) : EuclideanSpace ℝ (Fin n)) by rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα.2)]
    _ ≤ (1 - α) * 1 := mul_le_mul_of_nonneg_left (norm_coe_le_one _) (sub_nonneg.mpr hα.2)
    _ = 1 - α := mul_one _
    _ ≤ a k := hαa
    _ ≤ ε := hk

/-- For every `n` and every standard agility `τ`,
`\overline{\mathrm{Val}}_R(B^n, 1, \tau) = 0`. -/
theorem valRAt_closedUnitBall_one (n : ℕ) {τ : ℕ → ℝ} (hτ : IsAgility τ) :
    valRAt (ClosedUnitBall n) 1 τ = 0 :=
  le_antisymm
    (valRAt_le_of_strategy (ballRadialCopStrategy n)
      fun s ↦ (gameOutcome_ballRadialCopStrategy_eq_zero n hτ s).le)
    (valRAt_nonneg τ)

/-- Example 1: `\overline{\mathrm{Val}}_R(B^n, 1) = 0` for every `n : ℕ`. -/
theorem valR_closedUnitBall_one (n : ℕ) : valR (ClosedUnitBall n) 1 = 0 :=
  le_antisymm
    (valR_le_iff.2 fun _ hτ ↦ (valRAt_closedUnitBall_one n hτ).le)
    valR_nonneg

/-- Example 1: `\underline{\mathrm{Val}}_C(B^n, 1) = 0` for every `n : ℕ`. -/
theorem valC_closedUnitBall_one (n : ℕ) : valC (ClosedUnitBall n) 1 = 0 :=
  le_antisymm (valC_le_valR.trans (valR_closedUnitBall_one n).le) valC_nonneg

/-- Example 1: One cop wins the game on `B^n` for every `n : ℕ`. -/
theorem copsWin_closedUnitBall_one (n : ℕ) : CopsWin (ClosedUnitBall n) 1 :=
  copsWin_of_valR_eq_zero (valR_closedUnitBall_one n)

/-- Example 1: The cop number of the closed unit `n`-ball is `1` for every `n : ℕ`. -/
theorem copNumber_closedUnitBall (n : ℕ) : copNumber (ClosedUnitBall n) = 1 :=
  copNumber_eq_one_of_copsWin (copsWin_closedUnitBall_one n)

/-- For `n = 0`, one cop always catches the robber on `B⁰`, so
`strongCopNumber (ClosedUnitBall 0) = 1`. -/
theorem copsAlwaysCatch_closedUnitBall_zero : CopsAlwaysCatch (ClosedUnitBall 0) 1 := by
  intro _ _
  exact ⟨CopStrategy.stay _ 1, fun s ↦ ⟨0, 0, Subsingleton.elim _ _⟩⟩

/-- The strong cop number of `ClosedUnitBall 0` is `1`. -/
theorem strongCopNumber_closedUnitBall_zero : strongCopNumber (ClosedUnitBall 0) = 1 :=
  strongCopNumber_eq_one_of_copsAlwaysCatch copsAlwaysCatch_closedUnitBall_zero

section Besicovitch

private lemma exists_orth_unit_le_inner_zero {n : ℕ} (hn : 2 ≤ n)
    (v x : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ ⟪u, x⟫ ≤ 0 := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let idx1 : Fin n := ⟨1, by omega⟩
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx0 1
  let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx1 1
  have h01 : idx0 ≠ idx1 := by
    intro h
    have hv' := congrArg Fin.val h
    simp [idx0, idx1] at hv'
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  have he01 : ⟪e0, e1⟫ = 0 := by
    dsimp only [e0, e1]
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right (fun h ↦ (h01 h).elim),
      mul_zero]
  let p := ‖v‖⁻¹ • v
  have hp_norm : ‖p‖ = 1 := by
    simp [p, norm_smul, norm_ne_zero_iff.mpr hv]
  have hp_sq : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp_norm, one_pow]
  have hex : ∃ e : EuclideanSpace ℝ (Fin n), e - ⟪e, p⟫ • p ≠ 0 := by
    by_cases h0 : e0 - ⟪e0, p⟫ • p = 0
    · refine ⟨e1, fun h1 ↦ ?_⟩
      have he0_eq : e0 = ⟪e0, p⟫ • p := sub_eq_zero.mp h0
      have he1_eq : e1 = ⟪e1, p⟫ • p := sub_eq_zero.mp h1
      have hc0 : ‖e0‖ = |⟪e0, p⟫| := by
        calc ‖e0‖ = ‖⟪e0, p⟫ • p‖ := congrArg norm he0_eq
          _ = |⟪e0, p⟫| * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = |⟪e0, p⟫| := by rw [hp_norm, mul_one]
      rw [he0_norm] at hc0
      have hc0_ne : ⟪e0, p⟫ ≠ 0 := by
        intro hz
        rw [hz, abs_zero] at hc0
        exact one_ne_zero hc0
      have hlin : ⟪e1, p⟫ • e0 = ⟪e0, p⟫ • e1 := by
        calc ⟪e1, p⟫ • e0 = ⟪e1, p⟫ • (⟪e0, p⟫ • p) := congrArg (⟪e1, p⟫ • ·) he0_eq
          _ = ⟪e0, p⟫ • (⟪e1, p⟫ • p) := smul_comm _ _ p
          _ = ⟪e0, p⟫ • e1 := congrArg (⟪e0, p⟫ • ·) he1_eq.symm
      have hip := congrArg (fun w ↦ ⟪e1, w⟫) hlin
      simp only [inner_smul_right] at hip
      have he10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, he01]
      rw [he10, mul_zero] at hip
      rw [real_inner_self_eq_norm_sq, he1_norm, one_pow, mul_one] at hip
      exact hc0_ne hip.symm
    · exact ⟨e0, h0⟩
  obtain ⟨e, hw⟩ := hex
  let w := e - ⟪e, p⟫ • p
  let q := ‖w‖⁻¹ • w
  have hqn : ‖q‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hqp : ⟪q, p⟫ = 0 := by
    simp only [q, w, real_inner_smul_left, inner_sub_left, hp_sq, mul_one, sub_self, mul_zero]
  have hqv : ⟪q, v⟫ = 0 := by
    have hv_eq : v = ‖v‖ • p := by
      simp [p, smul_smul, norm_ne_zero_iff.mpr hv]
    rw [hv_eq, inner_smul_right, hqp, mul_zero]
  by_cases hqx : ⟪q, x⟫ ≤ 0
  · exact ⟨q, hqn, hqv, hqx⟩
  · refine ⟨-q, by simpa [norm_neg] using hqn, ?_, ?_⟩
    · rw [inner_neg_left, hqv, neg_zero]
    · rw [inner_neg_left]
      linarith

private noncomputable def besicovitchUnitDir {n : ℕ} (hn : 2 ≤ n)
    (v x : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) : EuclideanSpace ℝ (Fin n) :=
  (exists_orth_unit_le_inner_zero hn v x hv).choose

private lemma besicovitchUnitDir_spec {n : ℕ} (hn : 2 ≤ n)
    (v x : EuclideanSpace ℝ (Fin n)) (hv : v ≠ 0) :
    ‖besicovitchUnitDir hn v x hv‖ = 1 ∧ ⟪besicovitchUnitDir hn v x hv, v⟫ = 0 ∧
      ⟪besicovitchUnitDir hn v x hv, x⟫ ≤ 0 :=
  (exists_orth_unit_le_inner_zero hn v x hv).choose_spec

private lemma norm_add_smul_orth_le_one {n : ℕ} (hn : 2 ≤ n)
    {x v : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hv : v ≠ 0) (ht : 0 ≤ t)
    (hle : ‖x‖ ^ 2 + t ^ 2 ≤ 3 / 4) :
    x + t • besicovitchUnitDir hn v x hv ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  obtain ⟨hu_norm, _, hux⟩ := besicovitchUnitDir_spec hn v x hv
  have hxu : ⟪x, besicovitchUnitDir hn v x hv⟫ ≤ 0 := by rwa [real_inner_comm]
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x + t • besicovitchUnitDir hn v x hv‖ ^ 2 ≤ 1 := by
    rw [norm_add_pow_two_real, norm_smul, Real.norm_of_nonneg ht, hu_norm, mul_one,
      inner_smul_right]
    nlinarith
  nlinarith [norm_nonneg (x + t • besicovitchUnitDir hn v x hv)]

private noncomputable def besicovitchMove {n : ℕ} (hn : 2 ≤ n) (r : ClosedUnitBall n)
    (c : Fin 1 → ClosedUnitBall n) (τ : ℕ → ℝ) : ClosedUnitBall n :=
  let x : EuclideanSpace ℝ (Fin n) := r
  let y : EuclideanSpace ℝ (Fin n) := c 0
  let t := τ 0
  let := Classical.propDecidable
  if h : 0 ≤ t ∧ x ≠ y ∧ ‖x‖ ^ 2 + t ^ 2 ≤ 3 / 4 then
    ⟨x + t • besicovitchUnitDir hn (x - y) x (sub_ne_zero.mpr h.2.1),
      norm_add_smul_orth_le_one hn (sub_ne_zero.mpr h.2.1) h.1 h.2.2⟩
  else r

/-- Besicovitch's orthogonal-evasion move strategy on `B^n` for `2 ≤ n`. -/
noncomputable def besicovitchRobberMoveStrategy {n : ℕ} (hn : 2 ≤ n) :
    RobberMoveStrategy (ClosedUnitBall n) 1 where
  move r c τ := besicovitchMove hn r c τ
  dist_move_le r c τ hτ := by
    dsimp only [besicovitchMove]
    split_ifs with h
    · rw [Subtype.dist_eq, dist_eq_norm]
      obtain ⟨hu_norm, _, _⟩ := besicovitchUnitDir_spec hn _ _ _
      rw [show (r : EuclideanSpace ℝ (Fin n)) -
          ((r : EuclideanSpace ℝ (Fin n)) + τ 0 • besicovitchUnitDir hn _ _ _) =
          (-τ 0) • besicovitchUnitDir hn _ _ _ by rw [neg_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hτ, hu_norm, mul_one]
    · simpa only [dist_self] using hτ

/-- Full Besicovitch evasion strategy against `1` cop on `B^n` (`2 ≤ n`), starting the robber at
`(1/2) e₀` and the cop at `0`. -/
noncomputable def besicovitchRobberStrategy {n : ℕ} (hn : 2 ≤ n) :
    RobberStrategy (ClosedUnitBall n) 1 where
  initR :=
    let idx0 : Fin n := ⟨0, by omega⟩
    let v : EuclideanSpace ℝ (Fin n) := ((1 / 2 : ℝ) • EuclideanSpace.single idx0 (1 : ℝ))
    ⟨v, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, PiLp.norm_single]
      norm_num⟩
  initC _ := ballCenter n
  moveStrat := besicovitchRobberMoveStrategy hn

private lemma sum_inv_sq_succ_le (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (1 / ((j : ℝ) + 1)) ^ 2 ≤ 2 - 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hstep : (1 / (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 ≤
        1 / ((k : ℝ) + 1) - 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
      push_cast
      rw [div_pow, one_pow, le_sub_iff_add_le]
      have hdiff : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1 + 1) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) := by
        field_simp
        ring
      have hle : ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) ≤ ((k : ℝ) + 1 + 1) ^ 2 := by nlinarith
      rw [← sub_nonneg]
      calc
        0 ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 1 + 1)) - 1 / ((k : ℝ) + 1 + 1) ^ 2 := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le (by positivity) hle
        _ = 1 / ((k : ℝ) + 1) - (1 / ((k : ℝ) + 1 + 1) ^ 2 + 1 / ((k : ℝ) + 1 + 1)) := by
          rw [← hdiff]
          ring
    push_cast at hstep ⊢
    linarith

private lemma sum_harmonic_quarter_sq_le (k : ℕ) :
    ∑ j ∈ Finset.range k, (harmonicAgility (1 / 4) j) ^ 2 ≤ 1 / 8 := by
  cases k with
  | zero => norm_num
  | succ k =>
    have hfac : ∑ j ∈ Finset.range (k + 1), (harmonicAgility (1 / 4) j) ^ 2 =
        (1 / 16 : ℝ) * ∑ j ∈ Finset.range (k + 1), (1 / ((j : ℝ) + 1)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [harmonicAgility_apply]
      ring
    rw [hfac]
    have hsum := sum_inv_sq_succ_le k
    have h2 : ∑ j ∈ Finset.range (k + 1), (1 / ((j : ℝ) + 1)) ^ 2 ≤ 2 :=
      hsum.trans (by linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity])
    linarith

/-- Besicovitch's evasion theorem (Footnote 1 & Section 3 Example 1): for `2 ≤ n`, there exist a
standard agility `τ` and a robber strategy on `B^n` that is never caught by one cop. -/
theorem exists_robberStrategy_not_copsCatch_closedUnitBall {n : ℕ} (hn : 2 ≤ n) :
    ∃ τ, IsAgility τ ∧ ∃ s : RobberStrategy (ClosedUnitBall n) 1,
      ∀ q : CopStrategy (ClosedUnitBall n) 1, ¬ CopsCatch τ s q := by
  let τ := harmonicAgility (1 / 4)
  have hτ : IsAgility τ :=
    (isDecreasingAgility_harmonicAgility (by positivity : (0 : ℝ) < 1 / 4)).isAgility
  refine ⟨τ, hτ, besicovitchRobberStrategy hn, fun q hcatch ↦ ?_⟩
  let r : ℕ → ClosedUnitBall n :=
    fun k ↦ (trajectory (besicovitchRobberStrategy hn).initR (besicovitchRobberStrategy hn).initC
      τ (besicovitchRobberStrategy hn).moveStrat q k).1
  let c : ℕ → ClosedUnitBall n :=
    fun k ↦ (trajectory (besicovitchRobberStrategy hn).initR (besicovitchRobberStrategy hn).initC
      τ (besicovitchRobberStrategy hn).moveStrat q k).2 0
  have hinv : ∀ k, (r k : EuclideanSpace ℝ (Fin n)) ≠ (c k : EuclideanSpace ℝ (Fin n)) ∧
      ‖(r k : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        1 / 4 + ∑ j ∈ Finset.range k, (τ j) ^ 2 := by
    intro k
    induction k with
    | zero =>
      change ((besicovitchRobberStrategy hn).initR : EuclideanSpace ℝ (Fin n)) ≠ 0 ∧
        ‖((besicovitchRobberStrategy hn).initR : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ 1 / 4 + 0
      dsimp only [besicovitchRobberStrategy]
      have hnorm : ‖((1 / 2 : ℝ) •
          EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ))‖ = 1 / 2 := by
        rw [norm_smul, PiLp.norm_single]
        norm_num
      refine ⟨?_, ?_⟩
      · intro h
        rw [h, norm_zero] at hnorm
        norm_num at hnorm
      · rw [hnorm]
        norm_num
    | succ k ih =>
      rcases ih with ⟨hne_k, hnorm_k⟩
      have hτk_le : τ k ≤ 1 / 4 := by
        simp only [τ, harmonicAgility_apply]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact div_le_self (by norm_num) hk1
      have hτk_nonneg : 0 ≤ τ k := hτ.nonneg k
      have hsum_bound : 1 / 4 + ∑ j ∈ Finset.range k, (τ j) ^ 2 ≤ 3 / 8 := by
        linarith [sum_harmonic_quarter_sq_le k]
      have hsmall : ‖(r k : EuclideanSpace ℝ (Fin n))‖ ^ 2 + (τ k) ^ 2 ≤ 3 / 4 := by
        nlinarith [hnorm_k, hsum_bound, hτk_nonneg, hτk_le]
      have hcond : 0 ≤ (shift^[k] τ) 0 ∧
          (r k : EuclideanSpace ℝ (Fin n)) ≠ (c k : EuclideanSpace ℝ (Fin n)) ∧
          ‖(r k : EuclideanSpace ℝ (Fin n))‖ ^ 2 + ((shift^[k] τ) 0) ^ 2 ≤ 3 / 4 := by
        simpa [shift_iterate] using ⟨hτk_nonneg, hne_k, hsmall⟩
      have hr_succ : (r (k + 1) : EuclideanSpace ℝ (Fin n)) =
          (r k : EuclideanSpace ℝ (Fin n)) +
            τ k • besicovitchUnitDir hn
              ((r k : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n)))
              (r k : EuclideanSpace ℝ (Fin n)) (sub_ne_zero.mpr hne_k) := by
        change ((trajectory _ _ τ _ q (k + 1)).1 : EuclideanSpace ℝ (Fin n)) = _
        rw [trajectory_succ]
        change (besicovitchMove hn (r k) (fun _ ↦ c k) (shift^[k] τ) :
          EuclideanSpace ℝ (Fin n)) = _
        have hc_eq : (trajectory (besicovitchRobberStrategy hn).initR
            (besicovitchRobberStrategy hn).initC τ
            (besicovitchRobberStrategy hn).moveStrat q k).2 = fun _ ↦ c k := by
          funext i
          rw [Fin.eq_zero i]
        change (besicovitchMove hn (r k)
            (trajectory (besicovitchRobberStrategy hn).initR
              (besicovitchRobberStrategy hn).initC τ
              (besicovitchRobberStrategy hn).moveStrat q k).2
            (shift^[k] τ) : EuclideanSpace ℝ (Fin n)) = _
        rw [hc_eq]
        dsimp only [besicovitchMove]
        split_ifs with h
        · simp [shift_iterate]
        · exact absurd hcond h
      obtain ⟨hu_norm, hu_orth, hu_inner⟩ := besicovitchUnitDir_spec hn
        ((r k : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n)))
        (r k : EuclideanSpace ℝ (Fin n)) (sub_ne_zero.mpr hne_k)
      have hu_inner' : ⟪(r k : EuclideanSpace ℝ (Fin n)), besicovitchUnitDir hn
          ((r k : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n)))
          (r k : EuclideanSpace ℝ (Fin n)) (sub_ne_zero.mpr hne_k)⟫ ≤ 0 := by
        rwa [real_inner_comm]
      have hu_orth' : ⟪(r k : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n)),
          besicovitchUnitDir hn
            ((r k : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n)))
            (r k : EuclideanSpace ℝ (Fin n)) (sub_ne_zero.mpr hne_k)⟫ = 0 := by
        rwa [real_inner_comm]
      have hr_sq : ‖(r (k + 1) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
          1 / 4 + ∑ j ∈ Finset.range (k + 1), (τ j) ^ 2 := by
        rw [hr_succ, norm_add_pow_two_real, norm_smul, Real.norm_of_nonneg hτk_nonneg, hu_norm,
          mul_one, inner_smul_right, Finset.sum_range_succ]
        nlinarith
      have hdist_diff :
          ‖(r (k + 1) : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
            ‖(r k : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
              (τ k) ^ 2 := by
        rw [hr_succ,
          show (r k : EuclideanSpace ℝ (Fin n)) + τ k • besicovitchUnitDir hn _ _ _ -
              (c k : EuclideanSpace ℝ (Fin n)) =
            ((r k : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n))) +
              τ k • besicovitchUnitDir hn _ _ _ by abel,
          norm_add_pow_two_real, norm_smul, Real.norm_of_nonneg hτk_nonneg, hu_norm, mul_one,
          inner_smul_right, hu_orth']
        ring
      have hc_step : dist (c k) (c (k + 1)) ≤ τ k :=
        trajectory_cop_dist_le _ _ _ q (hτ.nonneg k) 0
      have hc_sq :
          ‖(c (k + 1) : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
            (τ k) ^ 2 := by
        have hc_norm :
            ‖(c (k + 1) : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n))‖ ≤
              τ k := by
          simpa [Subtype.dist_eq, dist_eq_norm, norm_sub_rev] using hc_step
        nlinarith [norm_nonneg ((c (k + 1) : EuclideanSpace ℝ (Fin n)) -
          (c k : EuclideanSpace ℝ (Fin n))), hτk_nonneg]
      have hv_pos :
          0 < ‖(r k : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
        have hnz : ‖(r k : EuclideanSpace ℝ (Fin n)) - (c k : EuclideanSpace ℝ (Fin n))‖ ≠ 0 :=
          norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne_k)
        positivity
      have hne_succ :
          (r (k + 1) : EuclideanSpace ℝ (Fin n)) ≠ (c (k + 1) : EuclideanSpace ℝ (Fin n)) := by
        intro heq
        rw [heq] at hdist_diff
        linarith
      exact ⟨hne_succ, hr_sq⟩
  obtain ⟨k, i, hi⟩ := hcatch
  rw [Fin.eq_zero i] at hi
  exact (hinv k).1 (congrArg Subtype.val hi.symm)

/-- For `2 ≤ n`, one cop cannot guarantee catching the robber on `B^n`. -/
theorem not_copsAlwaysCatch_closedUnitBall_one {n : ℕ} (hn : 2 ≤ n) :
    ¬ CopsAlwaysCatch (ClosedUnitBall n) 1 := by
  intro hcatch
  obtain ⟨τ, hτ, s, hs⟩ := exists_robberStrategy_not_copsCatch_closedUnitBall hn
  obtain ⟨q, hq⟩ := hcatch τ hτ
  exact hs q (hq s)

/-- For `2 ≤ n`, the strong cop number of `B^n` satisfies `2 ≤ c₁(B^n)`. -/
theorem two_le_strongCopNumber_closedUnitBall {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℕ∞) ≤ strongCopNumber (ClosedUnitBall n) := by
  refine le_strongCopNumber_of_forall fun k hk hcatch ↦ ?_
  have hk0 : k ≠ 0 := hk.ne
  have hk1 : k ≠ 1 := fun h ↦ not_copsAlwaysCatch_closedUnitBall_one hn (h ▸ hcatch)
  have hk2 : 2 ≤ k := by omega
  exact_mod_cast hk2

/-- For `2 ≤ n`, `c(B^n) = 1 < c₁(B^n)`. -/
theorem one_lt_strongCopNumber_closedUnitBall {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℕ∞) < strongCopNumber (ClosedUnitBall n) :=
  lt_of_lt_of_le (by norm_num) (two_le_strongCopNumber_closedUnitBall hn)

end Besicovitch

end BallExample

section SphereExample

/-! ### 2. Example 2: The Round Unit `n`-Sphere `S^n` -/

/-- The unit `n`-sphere in `ℝ^(n + 1)` endowed with the intrinsic great-circle geodesic metric,
reusing `Metric.GeodesicSphere`. -/
abbrev RoundSphere (n : ℕ) :=
  Metric.GeodesicSphere (EuclideanSpace ℝ (Fin (n + 1)))

namespace RoundSphere

noncomputable section

/-- The north pole `e_0` of `RoundSphere n`. -/
def northPole (n : ℕ) : RoundSphere n :=
  ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by
    rw [PiLp.norm_single, norm_one])⟩⟩

/-- `RoundSphere n` is nonempty for every `n : ℕ`. -/
scoped instance instNonempty (n : ℕ) : Nonempty (RoundSphere n) :=
  ⟨northPole n⟩

/-- The antipodal map `x ↦ -x` on `RoundSphere n`. -/
@[expose] def antipode {n : ℕ} (x : RoundSphere n) : RoundSphere n :=
  ⟨-x.val⟩

/-- Unfolding lemma for `RoundSphere.antipode`. -/
theorem antipode_def {n : ℕ} (x : RoundSphere n) : x.antipode = ⟨-x.val⟩ :=
  rfl

/-- `RoundSphere.antipode` is an involution: `x.antipode.antipode = x`. -/
@[simp, grind =]
theorem antipode_antipode {n : ℕ} (x : RoundSphere n) : x.antipode.antipode = x := by
  cases x
  simp [antipode]

/-- `RoundSphere.antipode` is an involution. -/
theorem antipode_involutive (n : ℕ) : Function.Involutive (@antipode n) :=
  antipode_antipode

/-- `RoundSphere.antipode` preserves the spherical metric. -/
theorem isometry_antipode (n : ℕ) : Isometry (@antipode n) := by
  intro x y
  rw [edist_dist, edist_dist, Metric.GeodesicSphere.dist_eq, Metric.GeodesicSphere.dist_eq,
    antipode_def, antipode_def, Metric.sphericalDist_neg_left, Metric.sphericalDist_neg_right,
    sub_sub_cancel]

/-- The spherical distance from any point to its antipode is `π`. -/
@[simp]
theorem dist_antipode_self {n : ℕ} (x : RoundSphere n) : dist x x.antipode = Real.pi := by
  rw [Metric.GeodesicSphere.dist_eq, antipode_def, Metric.sphericalDist_neg_right,
    Metric.sphericalDist_self, sub_zero]

/-- The spherical distance from `x.antipode` to `y` is `π - dist x y`. -/
@[simp]
theorem dist_antipode_left {n : ℕ} (x y : RoundSphere n) :
    dist x.antipode y = Real.pi - dist x y := by
  rw [Metric.GeodesicSphere.dist_eq, Metric.GeodesicSphere.dist_eq, antipode_def,
    Metric.sphericalDist_neg_left]

/-- The spherical distance from `x` to `y.antipode` is `π - dist x y`. -/
@[simp]
theorem dist_antipode_right {n : ℕ} (x y : RoundSphere n) :
    dist x y.antipode = Real.pi - dist x y := by
  rw [Metric.GeodesicSphere.dist_eq, Metric.GeodesicSphere.dist_eq, antipode_def,
    Metric.sphericalDist_neg_right]

private lemma orthogonal_unit_exists_of_ne_zero {n : ℕ} [NeZero n]
    (p : EuclideanSpace ℝ (Fin (n + 1))) (hp : ‖p‖ = 1) :
    ∃ q : EuclideanSpace ℝ (Fin (n + 1)), ‖q‖ = 1 ∧ ⟪p, q⟫ = 0 := by
  let idx1 : Fin (n + 1) := ⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
  let e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) 1
  let e1 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single idx1 1
  have h01 : (0 : Fin (n + 1)) ≠ idx1 := by
    intro h
    have hval := congrArg Fin.val h
    simp [idx1] at hval
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  have he01 : ⟪e0, e1⟫ = 0 := by
    dsimp only [e0, e1]
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply, ite_eq_right (fun h ↦ (h01 h).elim),
      mul_zero]
  have hp_sq : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have exists_noncollinear :
      ∃ e : EuclideanSpace ℝ (Fin (n + 1)), ‖e‖ = 1 ∧ e - ⟪e, p⟫ • p ≠ 0 := by
    by_cases h0 : e0 - ⟪e0, p⟫ • p = 0
    · refine ⟨e1, he1_norm, fun h1 ↦ ?_⟩
      have he0_eq : e0 = ⟪e0, p⟫ • p := sub_eq_zero.mp h0
      have he1_eq : e1 = ⟪e1, p⟫ • p := sub_eq_zero.mp h1
      have hc0 : ‖e0‖ = |⟪e0, p⟫| := by
        calc ‖e0‖ = ‖⟪e0, p⟫ • p‖ := congrArg norm he0_eq
          _ = |⟪e0, p⟫| * ‖p‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = |⟪e0, p⟫| := by rw [hp, mul_one]
      rw [he0_norm] at hc0
      have hc0_ne : ⟪e0, p⟫ ≠ 0 := by
        intro hz
        rw [hz, abs_zero] at hc0
        exact one_ne_zero hc0
      have hlin : ⟪e1, p⟫ • e0 = ⟪e0, p⟫ • e1 := by
        calc ⟪e1, p⟫ • e0 = ⟪e1, p⟫ • (⟪e0, p⟫ • p) := by rw [← he0_eq]
          _ = ⟪e0, p⟫ • (⟪e1, p⟫ • p) := by rw [smul_smul, smul_smul, mul_comm]
          _ = ⟪e0, p⟫ • e1 := by rw [← he1_eq]
      have hip := congrArg (fun v ↦ ⟪e1, v⟫) hlin
      simp only [inner_smul_right] at hip
      have he10 : ⟪e1, e0⟫ = 0 := by rw [real_inner_comm, he01]
      rw [he10, mul_zero] at hip
      rw [real_inner_self_eq_norm_sq, he1_norm, one_pow, mul_one] at hip
      exact hc0_ne hip.symm
    · exact ⟨e0, he0_norm, h0⟩
  obtain ⟨e, -, hw⟩ := exists_noncollinear
  let w := e - ⟪e, p⟫ • p
  let q := ‖w‖⁻¹ • w
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  refine ⟨q, ?_, ?_⟩
  · simp [q, norm_smul, hwn]
  · simp only [q, w, inner_smul_right, inner_sub_right, real_inner_comm p e, hp_sq, mul_one,
      sub_self, mul_zero]

private lemma angle_cos_sin_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p q : Metric.sphere (0 : E) 1) (hpq : ⟪(p : E), (q : E)⟫ = 0)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) Real.pi) (ht : t ∈ Set.Icc (0 : ℝ) Real.pi) :
    InnerProductGeometry.angle (Real.cos s • (p : E) + Real.sin s • (q : E))
      (Real.cos t • (p : E) + Real.sin t • (q : E)) = |s - t| := by
  let u := Real.cos s • (p : E) + Real.sin s • (q : E)
  let v := Real.cos t • (p : E) + Real.sin t • (q : E)
  have hu : ‖u‖ = 1 := TauCeti.norm_cos_smul_add_sin_smul p q hpq s
  have hv : ‖v‖ = 1 := TauCeti.norm_cos_smul_add_sin_smul p q hpq t
  have hp : ⟪(p : E), (p : E)⟫ = 1 := by simp [norm_eq_of_mem_sphere]
  have hq : ⟪(q : E), (q : E)⟫ = 1 := by simp [norm_eq_of_mem_sphere]
  have hqp : ⟪(q : E), (p : E)⟫ = 0 := by rwa [real_inner_comm]
  have huv : ⟪u, v⟫ = Real.cos (s - t) := by
    simp only [u, v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hp, hq, hpq, hqp, Real.cos_sub]
    ring
  rw [InnerProductGeometry.angle, hu, hv, mul_one, div_one, huv]
  have habs : |s - t| ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨abs_nonneg _, abs_le.2 ⟨?_, ?_⟩⟩
    · linarith [hs.1, ht.2]
    · linarith [hs.2, ht.1]
  rw [← Real.cos_abs (s - t), Real.arccos_cos habs.1 habs.2]

/-- The round `n`-sphere `RoundSphere n` is a geodesic space whenever `n ≥ 1`. -/
scoped instance instIsGeodesicSpaceRoundSphere {n : ℕ} [NeZero n] :
    TauCeti.IsGeodesicSpace (RoundSphere n) where
  exists_isGeodesicSegment x y := by
    let px : EuclideanSpace ℝ (Fin (n + 1)) := x.val
    let py : EuclideanSpace ℝ (Fin (n + 1)) := y.val
    have hpx : ‖px‖ = 1 := norm_eq_of_mem_sphere x.val
    have hpy : ‖py‖ = 1 := norm_eq_of_mem_sphere y.val
    have hpx_ne : px ≠ 0 := by intro h; rw [h, norm_zero] at hpx; exact zero_ne_one hpx
    have hpy_ne : py ≠ 0 := by intro h; rw [h, norm_zero] at hpy; exact zero_ne_one hpy
    let θ := dist x y
    have hθ_eq : θ = InnerProductGeometry.angle px py := by
      rw [← Metric.sphericalDist_eq_angle x.val y.val]
      exact Metric.GeodesicSphere.dist_eq x y
    have hθ0 : 0 ≤ θ := dist_nonneg
    have hθpi : θ ≤ Real.pi := Metric.GeodesicSphere.dist_le_pi x y
    have hxy_cos : ⟪px, py⟫ = Real.cos θ := by
      rw [hθ_eq, InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hpx hpy]
    have hq_exists : ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪px, (q : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0 ∧
        py = Real.cos θ • px + Real.sin θ • (q : EuclideanSpace ℝ (Fin (n + 1))) := by
      by_cases hsin : Real.sin θ = 0
      · obtain ⟨q0, hq0_norm, hq0_inner⟩ := orthogonal_unit_exists_of_ne_zero px hpx
        refine ⟨⟨q0, mem_sphere_zero_iff_norm.mpr hq0_norm⟩, hq0_inner, ?_⟩
        rw [hsin, zero_smul, add_zero]
        have hsin_ang : Real.sin (InnerProductGeometry.angle px py) = 0 := hθ_eq ▸ hsin
        have hcos_or : InnerProductGeometry.angle px py = 0 ∨
            InnerProductGeometry.angle px py = Real.pi :=
          InnerProductGeometry.sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi.mp hsin_ang
        rcases hcos_or with h0 | hpi
        · rw [← hθ_eq] at h0
          rw [h0, Real.cos_zero, one_smul]
          exact (InnerProductGeometry.eq_of_angle_eq_zero_of_norm_eq
            (hθ_eq.symm.trans h0) (hpx.trans hpy.symm)).symm
        · rw [← hθ_eq] at hpi
          rw [hpi, Real.cos_pi, neg_one_smul]
          have h_neg : ⟪px, -py⟫ = 1 := by
            rw [inner_neg_right, hxy_cos, hpi, Real.cos_pi, neg_neg]
          have heq := InnerProductGeometry.eq_of_angle_eq_zero_of_norm_eq
            ((InnerProductGeometry.inner_eq_mul_norm_iff_angle_eq_zero hpx_ne
              (neg_ne_zero.mpr hpy_ne)).mp (by rw [h_neg, hpx, norm_neg, hpy, mul_one]))
            (by rw [hpx, norm_neg, hpy])
          exact neg_eq_iff_eq_neg.mp heq.symm
      · have hsin_pos : 0 < Real.sin θ := by
          rw [hθ_eq]
          exact lt_of_le_of_ne (InnerProductGeometry.sin_angle_nonneg px py)
            (fun h ↦ hsin (hθ_eq ▸ h.symm))
        let w := py - Real.cos θ • px
        have hpx_sq : ⟪px, px⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hpx, one_pow]
        have hpy_sq : ⟪py, py⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hpy, one_pow]
        have hw_sq : ‖w‖ ^ 2 = Real.sin θ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          have hcomm : ⟪py, px⟫ = Real.cos θ := by rw [real_inner_comm, hxy_cos]
          simp only [w, inner_sub_left, inner_sub_right, real_inner_smul_left,
            real_inner_smul_right, hpx_sq, hpy_sq, hxy_cos, hcomm]
          nlinarith [Real.cos_sq_add_sin_sq θ]
        have hw_norm : ‖w‖ = Real.sin θ := by nlinarith [norm_nonneg w]
        let q0 := (Real.sin θ)⁻¹ • w
        have hq0_norm : ‖q0‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin_pos.le), hw_norm,
            inv_mul_cancel₀ hsin_pos.ne']
        have hq0_inner : ⟪px, q0⟫ = 0 := by
          simp only [q0, w, inner_smul_right, inner_sub_right, hpx_sq, hxy_cos, mul_one,
            sub_self, mul_zero]
        refine ⟨⟨q0, mem_sphere_zero_iff_norm.mpr hq0_norm⟩, hq0_inner, ?_⟩
        simp only [q0, w, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
        abel
    obtain ⟨q, hpq, hpy_eq⟩ := hq_exists
    let γ : ℝ → RoundSphere n := fun t ↦
      ⟨⟨Real.cos (t * θ) • px + Real.sin (t * θ) • (q : EuclideanSpace ℝ (Fin (n + 1))),
        mem_sphere_zero_iff_norm.mpr (TauCeti.norm_cos_smul_add_sin_smul x.val q hpq (t * θ))⟩⟩
    refine ⟨γ, ?_, ?_, fun s hs t ht ↦ ?_⟩
    · apply Metric.GeodesicSphere.ext
      apply Subtype.ext
      change Real.cos (0 * θ) • px + Real.sin (0 * θ) • (q : EuclideanSpace ℝ (Fin (n + 1))) = px
      simp
    · apply Metric.GeodesicSphere.ext
      apply Subtype.ext
      change Real.cos (1 * θ) • px + Real.sin (1 * θ) • (q : EuclideanSpace ℝ (Fin (n + 1))) = py
      rw [one_mul, ← hpy_eq]
    · have hsθ : s * θ ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨mul_nonneg hs.1 hθ0, (mul_le_of_le_one_left hθ0 hs.2).trans hθpi⟩
      have htθ : t * θ ∈ Set.Icc (0 : ℝ) Real.pi :=
        ⟨mul_nonneg ht.1 hθ0, (mul_le_of_le_one_left hθ0 ht.2).trans hθpi⟩
      rw [Metric.GeodesicSphere.dist_eq, Metric.sphericalDist_eq_angle]
      change InnerProductGeometry.angle
        (Real.cos (s * θ) • px + Real.sin (s * θ) • (q : EuclideanSpace ℝ (Fin (n + 1))))
        (Real.cos (t * θ) • px + Real.sin (t * θ) • (q : EuclideanSpace ℝ (Fin (n + 1)))) =
        |s - t| * θ
      rw [angle_cos_sin_smul x.val q hpq hsθ htθ, ← sub_mul, abs_mul, abs_of_nonneg hθ0]

end

end RoundSphere

open scoped RoundSphere

/-- Antipodal step-by-step robber move strategy against one cop on `RoundSphere n`: whenever the
cop's antipode is within `τ 0`, move to `(c 0).antipode`; otherwise stay put. -/
noncomputable def antipodalRobberMoveStrategy (n : ℕ) :
    RobberMoveStrategy (RoundSphere n) 1 where
  move r c τ :=
    let := Classical.propDecidable
    if dist r (c 0).antipode ≤ τ 0 then (c 0).antipode else r
  dist_move_le r c τ hτ := by
    dsimp only
    split_ifs with h
    · exact h
    · simpa only [dist_self] using hτ

lemma antipodalRobberMoveStrategy_move (n : ℕ) (r : RoundSphere n) (c : Fin 1 → RoundSphere n)
    (τ : ℕ → ℝ) :
    (antipodalRobberMoveStrategy n).move r c τ =
      let := Classical.propDecidable
      if dist r (c 0).antipode ≤ τ 0 then (c 0).antipode else r := by rfl

/-- Full antipodal robber strategy on `RoundSphere n`, placing the robber at the south pole
`(northPole n).antipode` and the cop at `northPole n`. -/
noncomputable def antipodalRobberStrategy (n : ℕ) : RobberStrategy (RoundSphere n) 1 where
  initR := (RoundSphere.northPole n).antipode
  initC _ := RoundSphere.northPole n
  moveStrat := antipodalRobberMoveStrategy n

lemma antipodalRobberStrategy_initR (n : ℕ) :
    (antipodalRobberStrategy n).initR = (RoundSphere.northPole n).antipode := by rfl

lemma antipodalRobberStrategy_initC (n : ℕ) (i : Fin 1) :
    (antipodalRobberStrategy n).initC i = RoundSphere.northPole n := by rfl

lemma antipodalRobberStrategy_moveStrat (n : ℕ) :
    (antipodalRobberStrategy n).moveStrat = antipodalRobberMoveStrategy n := by rfl

/-- Under constant agility `constAgility ε` (`0 < ε`), the antipodal robber strategy guarantees
distance at least `π - ε` at every step against any cop strategy `q`. -/
theorem pi_sub_le_gameOutcome_antipodal (n : ℕ) {ε : ℝ} (hε : 0 < ε)
    (q : CopStrategy (RoundSphere n) 1) :
    Real.pi - ε ≤ gameOutcome (constAgility ε) (antipodalRobberStrategy n) q := by
  let s := antipodalRobberStrategy n
  let r : ℕ → RoundSphere n :=
    fun m ↦ (trajectory s.initR s.initC (constAgility ε) s.moveStrat q m).1
  let c : ℕ → RoundSphere n :=
    fun m ↦ (trajectory s.initR s.initC (constAgility ε) s.moveStrat q m).2 0
  have hinv : ∀ m, Real.pi - ε ≤ dist (r m) (c m) ∧ dist (r m) (c m).antipode ≤ ε := by
    intro m
    induction m with
    | zero =>
      simp only [r, c, trajectory_zero, s, antipodalRobberStrategy_initR,
        antipodalRobberStrategy_initC, RoundSphere.dist_antipode_left, dist_self, sub_zero]
      exact ⟨by linarith, hε.le⟩
    | succ m ih =>
      have hτm : (shift^[m] (constAgility ε)) 0 = ε := by
        simp [shift_iterate, constAgility_apply]
      have hrm_eq : r (m + 1) = (c m).antipode := by
        change (trajectory s.initR s.initC (constAgility ε) s.moveStrat q (m + 1)).1 = _
        rw [trajectory_succ]
        change (antipodalRobberMoveStrategy n).move (r m)
            (trajectory s.initR s.initC (constAgility ε) s.moveStrat q m).2
            (shift^[m] (constAgility ε)) = (c m).antipode
        rw [antipodalRobberMoveStrategy_move]
        have hc0 : (trajectory s.initR s.initC (constAgility ε) s.moveStrat q m).2 0 = c m := rfl
        rw [hc0, hτm, ite_eq_left_iff.mpr fun h ↦ absurd ih.2 h]
      have hcm_step : dist (c m) (c (m + 1)) ≤ ε := by
        have hstep := trajectory_cop_dist_le s.initR s.initC s.moveStrat q
          (τ := constAgility ε) (n := m) (by simp [constAgility_apply, hε.le]) 0
        simpa [c, constAgility_apply] using hstep
      rw [hrm_eq, RoundSphere.dist_antipode_left,
        (RoundSphere.isometry_antipode n).dist_eq]
      exact ⟨by linarith, hcm_step⟩
  refine le_gameOutcomeFrom_iff.2 fun m ↦ ?_
  rw [le_copDist_iff]
  intro i
  rw [Fin.eq_zero i]
  exact (hinv m).1

/-- For every `ε > 0`,
`\underline{\mathrm{Val}}_C(S^n, 1, \tau_\varepsilon) \ge \pi - \varepsilon`. -/
theorem pi_sub_le_valCAt_roundSphere_one (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Real.pi - ε ≤ valCAt (RoundSphere n) 1 (constAgility ε) :=
  le_valCAt_of_strategy (antipodalRobberStrategy n) (pi_sub_le_gameOutcome_antipodal n hε)

private lemma valR_roundSphere_le_pi (n : ℕ) : valR (RoundSphere n) 1 ≤ Real.pi := by
  refine valR_le_iff.2 fun τ _ ↦ valRAt_le_of_strategy (CopStrategy.stay _ 1) fun s ↦ ?_
  calc
    gameOutcome τ s (CopStrategy.stay (RoundSphere n) 1)
      ≤ copDist s.initR s.initC := gameOutcomeFrom_le_copDist_zero _ _ _ _ _
    _ ≤ dist s.initR (s.initC 0) := copDist_le _ _ 0
    _ ≤ Real.pi := Metric.GeodesicSphere.dist_le_pi _ _

/-- Non-vacuity check for `S^n` (`n ≥ 1`): `RoundSphere n` is a nonempty compact geodesic
space containing antipodal points at distance `π`. -/
theorem roundSphere_geodesic_and_diam {n : ℕ} [NeZero n] :
    TauCeti.IsGeodesicSpace (RoundSphere n) ∧
      dist (RoundSphere.northPole n) (RoundSphere.northPole n).antipode = Real.pi :=
  ⟨inferInstance, RoundSphere.dist_antipode_self _⟩

/-- Example 2: `\underline{\mathrm{Val}}_C(S^n, 1) = \pi`. -/
theorem valC_roundSphere_one (n : ℕ) : valC (RoundSphere n) 1 = Real.pi := by
  have hge : Real.pi ≤ valC (RoundSphere n) 1 := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have h1 : Real.pi - ε / 2 ≤ valCAt (RoundSphere n) 1 (constAgility (ε / 2)) :=
      pi_sub_le_valCAt_roundSphere_one n (half_pos hε)
    have h2 : valCAt (RoundSphere n) 1 (constAgility (ε / 2)) ≤ valC (RoundSphere n) 1 :=
      le_valC_of_agility (isAgility_constAgility (half_pos hε))
    linarith
  exact le_antisymm (valC_le_valR.trans (valR_roundSphere_le_pi n)) hge

/-- Example 2: `\overline{\mathrm{Val}}_R(S^n, 1) = \pi`. -/
theorem valR_roundSphere_one (n : ℕ) : valR (RoundSphere n) 1 = Real.pi :=
  le_antisymm (valR_roundSphere_le_pi n) ((valC_roundSphere_one n).symm.trans_le valC_le_valR)

/-- Example 2: The robber wins against one cop on `S^n`. -/
theorem robberWins_roundSphere_one (n : ℕ) : RobberWins (RoundSphere n) 1 := by
  rw [robberWins_def, valR_roundSphere_one]
  exact Real.pi_pos

/-- Example 2: One cop cannot win on `S^n`. -/
theorem not_copsWin_roundSphere_one (n : ℕ) : ¬ CopsWin (RoundSphere n) 1 := by
  rw [copsWin_def, valC_roundSphere_one]
  exact Real.pi_ne_zero

/-- Example 2: `2 ≤ c(S^n)`. -/
theorem two_le_copNumber_roundSphere (n : ℕ) :
    (2 : ℕ∞) ≤ copNumber (RoundSphere n) := by
  refine le_copNumber_of_forall fun k hk hwin ↦ ?_
  have hk0 : k ≠ 0 := hk.ne
  have hk1 : k ≠ 1 := by
    intro hk1
    subst hk1
    have hwin' : CopsWin (RoundSphere n) 1 := by
      rwa [Subsingleton.elim hk (inferInstance : NeZero 1)] at hwin
    exact not_copsWin_roundSphere_one n hwin'
  have hk2 : 2 ≤ k := by omega
  exact_mod_cast hk2

/-- Example 2: `1 < c(S^n)`. -/
theorem one_lt_copNumber_roundSphere (n : ℕ) :
    (1 : ℕ∞) < copNumber (RoundSphere n) :=
  lt_of_lt_of_le (by norm_num) (two_le_copNumber_roundSphere n)

end SphereExample

end Papers.arxiv_2112_03018

end
