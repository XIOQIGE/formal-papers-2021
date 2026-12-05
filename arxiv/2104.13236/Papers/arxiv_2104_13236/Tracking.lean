module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouya Agheli, Hamzeh Beyranvand, Mohammad
   Javad Emadi, "UAV-Assisted Underwater Sensor Networks using RF and Optical Wireless Links",
   arXiv:2104.13236 (v1), https://arxiv.org/abs/2104.13236, DOI:
   https://doi.org/10.1109/JLT.2021.3114163. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13236.Basic
public import PaperLib.Combinatorics.Grid.SquareSpiral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Quadrant Photodiode Alignment Errors and Two-Stage Tracking Procedure

This module formalizes under standard Lean axioms the quadrant photodiode (QPD) normalized optical
alignment errors, the LiDAR-assisted coarse divergence-angle sweep, and the fast-steering-mirror
(FSM) planar square-spiral fine tracking procedure for AUV–UAV free-space optical (FSO) links.

## Main declarations

* `Papers.arxiv_2104_13236.QpdReading`, `Papers.arxiv_2104_13236.QpdReading.errorX`,
  `Papers.arxiv_2104_13236.QpdReading.errorY`,
  `Papers.arxiv_2104_13236.QpdReading.meetsThreshold`,
  `Papers.arxiv_2104_13236.QpdReading.error_eq_zero_iff`: QPD readings, `[0, 1]` error bounds,
  gain invariance, and `q₁ = q₃ ∧ q₂ = q₄` perfect-alignment characterization.
* `Papers.arxiv_2104_13236.CoarseTrackingConfig`,
  `Papers.arxiv_2104_13236.section4CoarseConfig`,
  `Papers.arxiv_2104_13236.table3CoarseConfig`, `Papers.arxiv_2104_13236.coarseAcquireStep`:
  coarse sweep schedule `ψ_min + i * Δψ`, arctangent geometry, and first-detection step `n₀`.
* `Papers.arxiv_2104_13236.FineTrackingGrid`, `Papers.arxiv_2104_13236.fineTrackStep`,
  `Papers.arxiv_2104_13236.algorithm1TotalSteps`, `Papers.arxiv_2104_13236.offCenterQpdField`:
  square-spiral QPD grids (`441`, `961`, `121` points), nearest-neighbor step size, grid exhaustion,
  `n = i + n₀` bounds, threshold monotonicity, and off-center alignment witness.

## Source correspondence

* `Manuscript.tex` (`arXiv:2104.13236v1`):
  - Section 3-A, Fig. 4, Eq. (32),
    Eq. (33): `QpdReading`, `QpdReading.totalIntensity`, `QpdReading.errorX`,
    `QpdReading.errorY`, `QpdReading.meetsThreshold`, `QpdReading.errorX_mem_Icc`,
    `QpdReading.errorY_mem_Icc`, `QpdReading.scale`, `QpdReading.error_eq_zero_iff`,
    `QpdReading.symmetric`.
  - Section 3-A, Algorithm 1, Section 4, Table 1: `CoarseTrackingConfig`,
    `CoarseTrackingConfig.angleAt`, `CoarseTrackingConfig.maxStepsPerSweep`, `section4CoarseConfig`,
    `table3CoarseConfig`, `coarseAcquireStep`, `coarseAcquireStep_spec`,
    `coarseAcquireStep_exists_of_detected`.
  - Algorithm 1, Section 4, Fig. 8,
    Fig. 9, Fig. 10: `FineTrackingGrid`,
    `FineTrackingGrid.samplingPoints`, `qpdGrid40cmStep2cm`, `qpdGrid60cmStep2cm`,
    `qpdGrid40cmStep4cm`, `FineTrackingGrid.pointCm`, `FineTrackingGrid.pointCm_step_l1`,
    `FineTrackingGrid.pointCm_mem_box_iff`, `fineTrackStep`, `algorithm1TotalSteps`,
    `fineTrackStep_isSome_iff`, `fineTrackStep_spec`, `algorithm1TotalSteps_bounds`,
    `fineTrackStep_mono_threshold`, `offCenterQpdField`, `offCenterQpdField_alignment_witness`.

## Formalization Notes

None in this module.
-/

public section
noncomputable section
open Real Set PaperLib

namespace Papers.arxiv_2104_13236

/-! ### 1. Quadrant Photodiode (QPD) Tracking Error -/

/-- Optical beam intensities `(q1, q2, q3, q4)` measured across the four quadrants of a quadrant
photodiode (QPD) with nonnegative per-quadrant intensities and positive total optical power. -/
structure QpdReading where
  /-- First-quadrant (upper-right) measured optical intensity `ϑ₁`. -/
  q1 : ℝ
  /-- Second-quadrant (upper-left) measured optical intensity `ϑ₂`. -/
  q2 : ℝ
  /-- Third-quadrant (lower-left) measured optical intensity `ϑ₃`. -/
  q3 : ℝ
  /-- Fourth-quadrant (lower-right) measured optical intensity `ϑ₄`. -/
  q4 : ℝ
  /-- Nonnegativity of the first-quadrant intensity. -/
  q1_nonneg : 0 ≤ q1
  /-- Nonnegativity of the second-quadrant intensity. -/
  q2_nonneg : 0 ≤ q2
  /-- Nonnegativity of the third-quadrant intensity. -/
  q3_nonneg : 0 ≤ q3
  /-- Nonnegativity of the fourth-quadrant intensity. -/
  q4_nonneg : 0 ≤ q4
  /-- Strict positivity of total incident optical intensity across all four quadrants. -/
  total_pos : 0 < q1 + q2 + q3 + q4

namespace QpdReading

/-- Total optical intensity `ϑ₁ + ϑ₂ + ϑ₃ + ϑ₄` collected across all four quadrants. -/
def totalIntensity (q : QpdReading) : ℝ := q.q1 + q.q2 + q.q3 + q.q4
theorem totalIntensity_def (q : QpdReading) :
    q.totalIntensity = q.q1 + q.q2 + q.q3 + q.q4 := by rfl
/-- Total QPD intensity is strictly positive. -/
theorem totalIntensity_pos (q : QpdReading) : 0 < q.totalIntensity := by
  rw [totalIntensity_def]; exact q.total_pos

/-- Normalized horizontal QPD tracking error `|((ϑ₁ + ϑ₄) - (ϑ₂ + ϑ₃)) / totalIntensity|`. -/
def errorX (q : QpdReading) : ℝ := |((q.q1 + q.q4) - (q.q2 + q.q3)) / q.totalIntensity|
theorem errorX_def (q : QpdReading) :
    q.errorX = |((q.q1 + q.q4) - (q.q2 + q.q3)) / q.totalIntensity| := by rfl

/-- Normalized vertical QPD tracking error `|((ϑ₁ + ϑ₂) - (ϑ₃ + ϑ₄)) / totalIntensity|`. -/
def errorY (q : QpdReading) : ℝ := |((q.q1 + q.q2) - (q.q3 + q.q4)) / q.totalIntensity|
theorem errorY_def (q : QpdReading) :
    q.errorY = |((q.q1 + q.q2) - (q.q3 + q.q4)) / q.totalIntensity| := by rfl

/-- Alignment predicate requiring horizontal and vertical errors to lie within `(εx, εy)`. -/
def meetsThreshold (q : QpdReading) (εx εy : ℝ) : Prop := q.errorX ≤ εx ∧ q.errorY ≤ εy
@[simp] theorem meetsThreshold_iff (q : QpdReading) (εx εy : ℝ) :
    q.meetsThreshold εx εy ↔ q.errorX ≤ εx ∧ q.errorY ≤ εy := by rfl
/-- Decidability of `QpdReading.meetsThreshold` inherited from the linear order on `ℝ`. -/
instance instDecidableMeetsThreshold (q : QpdReading) (εx εy : ℝ) :
    Decidable (q.meetsThreshold εx εy) :=
  inferInstanceAs (Decidable (q.errorX ≤ εx ∧ q.errorY ≤ εy))

/-- Horizontal QPD tracking error is nonnegative. -/
theorem errorX_nonneg (q : QpdReading) : 0 ≤ q.errorX := by rw [errorX_def]; exact abs_nonneg _
/-- Horizontal QPD tracking error never exceeds `1`. -/
theorem errorX_le_one (q : QpdReading) : q.errorX ≤ 1 := by
  rw [errorX_def, abs_div, abs_of_pos q.totalIntensity_pos, div_le_one q.totalIntensity_pos,
    abs_le, totalIntensity_def]
  constructor <;> linarith [q.q1_nonneg, q.q2_nonneg, q.q3_nonneg, q.q4_nonneg]
/-- Horizontal QPD tracking error lies in `[0, 1]`. -/
theorem errorX_mem_Icc (q : QpdReading) : q.errorX ∈ Set.Icc 0 1 :=
  ⟨q.errorX_nonneg, q.errorX_le_one⟩

/-- Vertical QPD tracking error is nonnegative. -/
theorem errorY_nonneg (q : QpdReading) : 0 ≤ q.errorY := by rw [errorY_def]; exact abs_nonneg _
/-- Vertical QPD tracking error never exceeds `1`. -/
theorem errorY_le_one (q : QpdReading) : q.errorY ≤ 1 := by
  rw [errorY_def, abs_div, abs_of_pos q.totalIntensity_pos, div_le_one q.totalIntensity_pos,
    abs_le, totalIntensity_def]
  constructor <;> linarith [q.q1_nonneg, q.q2_nonneg, q.q3_nonneg, q.q4_nonneg]
/-- Vertical QPD tracking error lies in `[0, 1]`. -/
theorem errorY_mem_Icc (q : QpdReading) : q.errorY ∈ Set.Icc 0 1 :=
  ⟨q.errorY_nonneg, q.errorY_le_one⟩

/-- Scales all four quadrant intensities of `q` by a positive optical gain factor `c > 0`. -/
def scale (q : QpdReading) (c : ℝ) (hc : 0 < c) : QpdReading :=
  { q1 := c * q.q1, q2 := c * q.q2, q3 := c * q.q3, q4 := c * q.q4
    q1_nonneg := mul_nonneg hc.le q.q1_nonneg, q2_nonneg := mul_nonneg hc.le q.q2_nonneg
    q3_nonneg := mul_nonneg hc.le q.q3_nonneg, q4_nonneg := mul_nonneg hc.le q.q4_nonneg
    total_pos := by
      have hsum : c * q.q1 + c * q.q2 + c * q.q3 + c * q.q4 =
          c * (q.q1 + q.q2 + q.q3 + q.q4) := by ring
      rw [hsum]; exact mul_pos hc q.total_pos }
private lemma totalIntensity_scale (q : QpdReading) (c : ℝ) (hc : 0 < c) :
    (q.scale c hc).totalIntensity = c * q.totalIntensity := by
  rw [totalIntensity_def, totalIntensity_def]; dsimp [scale]; ring

/-- Horizontal tracking error is invariant under positive optical power scaling. -/
@[simp] theorem errorX_scale (q : QpdReading) (c : ℝ) (hc : 0 < c) :
    (q.scale c hc).errorX = q.errorX := by
  rw [errorX_def, errorX_def, totalIntensity_scale]; dsimp [scale]
  have hnum : c * q.q1 + c * q.q4 - (c * q.q2 + c * q.q3) =
      c * ((q.q1 + q.q4) - (q.q2 + q.q3)) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']
/-- Vertical tracking error is invariant under positive optical power scaling. -/
@[simp] theorem errorY_scale (q : QpdReading) (c : ℝ) (hc : 0 < c) :
    (q.scale c hc).errorY = q.errorY := by
  rw [errorY_def, errorY_def, totalIntensity_scale]; dsimp [scale]
  have hnum : c * q.q1 + c * q.q2 - (c * q.q3 + c * q.q4) =
      c * ((q.q1 + q.q2) - (q.q3 + q.q4)) := by ring
  rw [hnum, mul_div_mul_left _ _ hc.ne']

/-- Both QPD tracking errors vanish simultaneously if and only if opposite diagonal quadrants carry
equal optical intensities (`q₁ = q₃` and `q₂ = q₄`). -/
theorem error_eq_zero_iff (q : QpdReading) :
    q.errorX = 0 ∧ q.errorY = 0 ↔ q.q1 = q.q3 ∧ q.q2 = q.q4 := by
  have hne : q.totalIntensity ≠ 0 := ne_of_gt q.totalIntensity_pos
  rw [errorX_def, errorY_def, abs_eq_zero, abs_eq_zero, div_eq_zero_iff, div_eq_zero_iff]
  simp only [hne, or_false]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
private lemma meetsThreshold_zero_iff (q : QpdReading) :
    q.meetsThreshold 0 0 ↔ q.q1 = q.q3 ∧ q.q2 = q.q4 := by
  rw [meetsThreshold_iff, ← error_eq_zero_iff]
  have hx := q.errorX_nonneg; have hy := q.errorY_nonneg
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Perfectly centered symmetric QPD reading with uniform quadrant intensity `v > 0`. -/
def symmetric (v : ℝ) (hv : 0 < v) : QpdReading :=
  ⟨v, v, v, v, hv.le, hv.le, hv.le, hv.le, by linarith⟩
@[simp] theorem errorX_symmetric (v : ℝ) (hv : 0 < v) : (symmetric v hv).errorX = 0 := by
  exact ((error_eq_zero_iff (symmetric v hv)).mpr ⟨rfl, rfl⟩).1
@[simp] theorem errorY_symmetric (v : ℝ) (hv : 0 < v) : (symmetric v hv).errorY = 0 := by
  exact ((error_eq_zero_iff (symmetric v hv)).mpr ⟨rfl, rfl⟩).2

end QpdReading

/-! ### 2. Coarse Tracking Divergence-Angle Sweep -/

/-- Angular sweep parameters `(ψ_min, ψ_max, Δψ)` for the gimbal-assisted coarse tracking mode. -/
structure CoarseTrackingConfig where
  /-- Minimum sweep angle `ψ_min` (in radians). -/
  psiMin : ℝ
  /-- Maximum sweep angle `ψ_max` (in radians). -/
  psiMax : ℝ
  /-- Angular increment `Δψ` per coarse tracking step (in radians). -/
  deltaPsi : ℝ
  /-- Strict positivity of the angular step `Δψ`. -/
  deltaPsi_pos : 0 < deltaPsi
  /-- Ordering `ψ_min ≤ ψ_max` of the angular sweep interval. -/
  psiMin_le_psiMax : psiMin ≤ psiMax

/-- Divergence/gimbal angle `ψ_min + i * Δψ` applied at coarse tracking step `i`. -/
def CoarseTrackingConfig.angleAt (c : CoarseTrackingConfig) (i : ℕ) : ℝ :=
  c.psiMin + (i : ℝ) * c.deltaPsi
theorem CoarseTrackingConfig.angleAt_def (c : CoarseTrackingConfig) (i : ℕ) :
    c.angleAt i = c.psiMin + (i : ℝ) * c.deltaPsi := by rfl
/-- Strict monotonicity of the coarse sweep angle `i ↦ ψ_min + i * Δψ`. -/
theorem CoarseTrackingConfig.angleAt_strictMono (c : CoarseTrackingConfig) :
    StrictMono c.angleAt := by
  intro i j hij; rw [CoarseTrackingConfig.angleAt_def, CoarseTrackingConfig.angleAt_def]
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  nlinarith [c.deltaPsi_pos]

/-- Number of coarse tracking steps `⌊(ψ_max - ψ_min) / Δψ⌋₊ + 1` spanning `[ψ_min, ψ_max]`. -/
def CoarseTrackingConfig.maxStepsPerSweep (c : CoarseTrackingConfig) : ℕ :=
  ⌊(c.psiMax - c.psiMin) / c.deltaPsi⌋₊ + 1
theorem CoarseTrackingConfig.maxStepsPerSweep_def (c : CoarseTrackingConfig) :
    c.maxStepsPerSweep = ⌊(c.psiMax - c.psiMin) / c.deltaPsi⌋₊ + 1 := by rfl
/-- Every coarse sweep permits at least one angular step. -/
theorem CoarseTrackingConfig.maxStepsPerSweep_pos (c : CoarseTrackingConfig) :
    0 < c.maxStepsPerSweep := by
  rw [CoarseTrackingConfig.maxStepsPerSweep_def]; exact Nat.succ_pos _
/-- Step `i` stays within the upper sweep limit `ψ_max` if and only if `i < c.maxStepsPerSweep`. -/
theorem CoarseTrackingConfig.angleAt_le_psiMax_iff (c : CoarseTrackingConfig) (i : ℕ) :
    c.angleAt i ≤ c.psiMax ↔ i < c.maxStepsPerSweep := by
  rw [CoarseTrackingConfig.angleAt_def, CoarseTrackingConfig.maxStepsPerSweep_def]
  have hdiv : 0 ≤ (c.psiMax - c.psiMin) / c.deltaPsi :=
    div_nonneg (sub_nonneg.mpr c.psiMin_le_psiMax) c.deltaPsi_pos.le
  rw [Nat.lt_succ_iff, Nat.le_floor_iff hdiv, le_div_iff₀ c.deltaPsi_pos]
  constructor <;> intro h <;> linarith

/-- Geometric coarse tracking configuration for sweeping an AUV hull of length `auvLength` at link
distance `distance` using an FSO beam of waist radius `beamWaist`. -/
def section4CoarseConfig (auvLength beamWaist distance : ℝ)
    (hLen : 0 < auvLength) (hWaist : 0 < beamWaist) (hDist : 0 < distance) :
    CoarseTrackingConfig :=
  ⟨-Real.arctan ((auvLength / 2) / distance), Real.arctan ((auvLength / 2) / distance),
   2 * Real.arctan (beamWaist / distance),
   by linarith [Real.arctan_pos.mpr (div_pos hWaist hDist)],
   by linarith [Real.arctan_pos.mpr (div_pos (half_pos hLen) hDist)]⟩
/-- Benchmark coarse tracking configuration (`25` m AUV, `1.25` m beam waist, `1500` m distance). -/
def table3CoarseConfig : CoarseTrackingConfig :=
  section4CoarseConfig 25 (5 / 4) 1500 (by norm_num) (by norm_num) (by norm_num)

/-- First coarse sweep index `n₀ < maxStep` at which the AUV optical beacon is detected, or `none`
if a full sweep completes without detection. -/
def coarseAcquireStep (maxStep : ℕ) (beaconDetected : ℕ → Bool) : Option ℕ :=
  (List.range maxStep).find? beaconDetected
theorem coarseAcquireStep_def (maxStep : ℕ) (beaconDetected : ℕ → Bool) :
    coarseAcquireStep maxStep beaconDetected = (List.range maxStep).find? beaconDetected := by rfl

/-- Soundness and first-hit minimality of `coarseAcquireStep`: whenever it returns `some n₀`,
`n₀ < maxStep`, `beaconDetected n₀ = true`, and every earlier step `j < n₀` was undetected. -/
theorem coarseAcquireStep_spec {maxStep n₀ : ℕ} {beaconDetected : ℕ → Bool}
    (h : coarseAcquireStep maxStep beaconDetected = some n₀) :
    n₀ < maxStep ∧ beaconDetected n₀ = true ∧ ∀ j < n₀, beaconDetected j = false := by
  rw [coarseAcquireStep_def] at h
  have hmem : n₀ < maxStep := List.mem_range.mp (List.mem_of_find?_eq_some h)
  rw [List.find?_eq_some_iff_append] at h; obtain ⟨hdet, xs, ys, hrange, hprev⟩ := h
  refine ⟨hmem, hdet, fun j hj ↦ ?_⟩
  have hj_mem : j ∈ xs ++ n₀ :: ys := hrange ▸ List.mem_range.mpr (hj.trans hmem)
  rcases List.mem_append.mp hj_mem with hj_xs | hj_tail
  · simpa using hprev j hj_xs
  · rcases List.mem_cons.mp hj_tail with rfl | hj_ys
    · exact absurd hj (lt_irrefl _)
    · have hpw : List.Pairwise (· < ·) (xs ++ n₀ :: ys) := hrange ▸ List.pairwise_lt_range
      have hn₀_lt : n₀ < j := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 j hj_ys
      exact absurd (hj.trans hn₀_lt) (lt_irrefl _)

/-- Completeness of `coarseAcquireStep`: if the beacon is detected at some step `i < maxStep`,
`coarseAcquireStep` returns the earliest detection step `n₀ < maxStep`. -/
theorem coarseAcquireStep_exists_of_detected {maxStep : ℕ} {beaconDetected : ℕ → Bool}
    (hdet : ∃ i < maxStep, beaconDetected i = true) :
    ∃ n₀, coarseAcquireStep maxStep beaconDetected = some n₀ ∧
      n₀ < maxStep ∧ beaconDetected n₀ = true ∧ ∀ j < n₀, beaconDetected j = false := by
  obtain ⟨i, hi, hbi⟩ := hdet
  have hisSome : (coarseAcquireStep maxStep beaconDetected).isSome = true := by
    rw [coarseAcquireStep_def, List.find?_isSome]; exact ⟨i, List.mem_range.mpr hi, hbi⟩
  obtain ⟨n₀, hn₀⟩ := Option.isSome_iff_exists.mp hisSome
  exact ⟨n₀, hn₀, coarseAcquireStep_spec hn₀⟩

/-! ### 3. Fine Tracking Square-Spiral Sweep and Combined `n`-Step Procedure -/

/-- Discrete square sampling grid on the QPD active surface, parameterized by lattice half-width
`M` (spanning `[-M, M] × [-M, M]`) and physical step size `stepSizeCm > 0` in centimeters. -/
structure FineTrackingGrid where
  /-- Integer lattice half-width `M`, yielding `(2 * M + 1)²` sampling points. -/
  halfWidth : ℕ
  /-- Physical spacing (in centimeters) between adjacent QPD lattice points. -/
  stepSizeCm : ℝ
  /-- Strict positivity of the physical step size. -/
  stepSizeCm_pos : 0 < stepSizeCm

/-- Total QPD sampling point count `A_QPD = (2 * halfWidth + 1)²`. -/
def FineTrackingGrid.samplingPoints (g : FineTrackingGrid) : ℕ := (2 * g.halfWidth + 1) ^ 2
theorem FineTrackingGrid.samplingPoints_def (g : FineTrackingGrid) :
    g.samplingPoints = (2 * g.halfWidth + 1) ^ 2 := by rfl
/-- Every `FineTrackingGrid` contains at least one sampling point. -/
theorem FineTrackingGrid.samplingPoints_pos (g : FineTrackingGrid) : 0 < g.samplingPoints := by
  rw [FineTrackingGrid.samplingPoints_def]; exact sq_pos_of_pos (Nat.succ_pos _)

/-- Fine tracking QPD grid of dimension `40 × 40` cm² with `2` cm step size (`halfWidth = 10`). -/
def qpdGrid40cmStep2cm : FineTrackingGrid := ⟨10, 2, by norm_num⟩
@[simp] theorem samplingPoints_qpdGrid40cmStep2cm :
    qpdGrid40cmStep2cm.samplingPoints = 441 := by rfl
/-- Fine tracking QPD grid of dimension `60 × 60` cm² with `2` cm step size (`halfWidth = 15`). -/
def qpdGrid60cmStep2cm : FineTrackingGrid := ⟨15, 2, by norm_num⟩
@[simp] theorem samplingPoints_qpdGrid60cmStep2cm :
    qpdGrid60cmStep2cm.samplingPoints = 961 := by rfl
/-- Fine tracking QPD grid of dimension `40 × 40` cm² with `4` cm step size (`halfWidth = 5`). -/
def qpdGrid40cmStep4cm : FineTrackingGrid := ⟨5, 4, by norm_num⟩
@[simp] theorem samplingPoints_qpdGrid40cmStep4cm :
    qpdGrid40cmStep4cm.samplingPoints = 121 := by rfl

/-- Physical coordinates (in centimeters) on the QPD surface visited at fine tracking step `i`
along the planar square spiral starting from `(0, 0)`. -/
def FineTrackingGrid.pointCm (g : FineTrackingGrid) (i : ℕ) : ℝ × ℝ :=
  (g.stepSizeCm * ((Combinatorics.Grid.squareSpiral i).1 : ℝ),
   g.stepSizeCm * ((Combinatorics.Grid.squareSpiral i).2 : ℝ))
theorem FineTrackingGrid.pointCm_def (g : FineTrackingGrid) (i : ℕ) :
    g.pointCm i = (g.stepSizeCm * ((Combinatorics.Grid.squareSpiral i).1 : ℝ),
      g.stepSizeCm * ((Combinatorics.Grid.squareSpiral i).2 : ℝ)) := by rfl
@[simp] theorem FineTrackingGrid.pointCm_zero (g : FineTrackingGrid) : g.pointCm 0 = (0, 0) := by
  simp [FineTrackingGrid.pointCm_def]

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rcases le_total 0 z with hz | hz
  · lift z to ℕ using hz; exact abs_of_nonneg (Nat.cast_nonneg (α := ℝ) z)
  · lift -z to ℕ using neg_nonneg.mpr hz with m hm
    have hz' : z = -(m : ℤ) := by omega
    rw [hz', Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, abs_neg]
    exact abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)

/-- Consecutive fine tracking points are physical nearest neighbors separated by Manhattan distance
`g.stepSizeCm`. -/
theorem FineTrackingGrid.pointCm_step_l1 (g : FineTrackingGrid) (i : ℕ) :
    |(g.pointCm (i + 1)).1 - (g.pointCm i).1| +
      |(g.pointCm (i + 1)).2 - (g.pointCm i).2| = g.stepSizeCm := by
  rw [FineTrackingGrid.pointCm_def, FineTrackingGrid.pointCm_def]
  set dx : ℤ := (Combinatorics.Grid.squareSpiral (i + 1)).1 - (Combinatorics.Grid.squareSpiral i).1
  set dy : ℤ := (Combinatorics.Grid.squareSpiral (i + 1)).2 - (Combinatorics.Grid.squareSpiral i).2
  have hx : g.stepSizeCm * ((Combinatorics.Grid.squareSpiral (i + 1)).1 : ℝ) -
      g.stepSizeCm * ((Combinatorics.Grid.squareSpiral i).1 : ℝ) = g.stepSizeCm * (dx : ℝ) := by
    push_cast [dx]; ring
  have hy : g.stepSizeCm * ((Combinatorics.Grid.squareSpiral (i + 1)).2 : ℝ) -
      g.stepSizeCm * ((Combinatorics.Grid.squareSpiral i).2 : ℝ) = g.stepSizeCm * (dy : ℝ) := by
    push_cast [dy]; ring
  rw [hx, hy, abs_mul, abs_mul, abs_of_pos g.stepSizeCm_pos, abs_intCast_eq_natAbs,
    abs_intCast_eq_natAbs, ← mul_add]
  have hcast : (dx.natAbs : ℝ) + (dy.natAbs : ℝ) = 1 := by
    exact_mod_cast Combinatorics.Grid.squareSpiral_step_l1 i
  rw [hcast, mul_one]

/-- Physical QPD coordinates `g.pointCm i` lie within `[-halfWidth * stepSizeCm,
halfWidth * stepSizeCm]²` if and only if `i < g.samplingPoints`. -/
theorem FineTrackingGrid.pointCm_mem_box_iff (g : FineTrackingGrid) (i : ℕ) :
    |(g.pointCm i).1| ≤ g.halfWidth * g.stepSizeCm ∧
      |(g.pointCm i).2| ≤ g.halfWidth * g.stepSizeCm ↔ i < g.samplingPoints := by
  rw [FineTrackingGrid.pointCm_def, FineTrackingGrid.samplingPoints_def]
  simp only [abs_mul, abs_of_pos g.stepSizeCm_pos, abs_intCast_eq_natAbs]
  have hscale (n : ℕ) : g.stepSizeCm * (n : ℝ) ≤ (g.halfWidth : ℝ) * g.stepSizeCm ↔
      n ≤ g.halfWidth := by
    rw [mul_comm g.stepSizeCm, mul_le_mul_iff_left₀ g.stepSizeCm_pos]; exact Nat.cast_le
  rw [hscale, hscale, Combinatorics.Grid.squareSpiral_mem_box_iff]

/-- Fine tracking square-spiral search returning the earliest step `i < g.samplingPoints` whose QPD
reading meets thresholds `(εx, εy)`, or `none` if no grid point satisfies the threshold. -/
def fineTrackStep (g : FineTrackingGrid) (qpdField : ℤ × ℤ → QpdReading) (εx εy : ℝ) : Option ℕ :=
  (List.range g.samplingPoints).find? fun i ↦
    decide ((qpdField (Combinatorics.Grid.squareSpiral i)).meetsThreshold εx εy)
theorem fineTrackStep_def (g : FineTrackingGrid) (qpdField : ℤ × ℤ → QpdReading) (εx εy : ℝ) :
    fineTrackStep g qpdField εx εy = (List.range g.samplingPoints).find? fun i ↦
      decide ((qpdField (Combinatorics.Grid.squareSpiral i)).meetsThreshold εx εy) := by rfl
/-- Total two-stage tracking step count `n = i + n₀` combining coarse acquisition steps `n₀` with
the fine tracking square-spiral step `i`. -/
def algorithm1TotalSteps (n₀ : ℕ) (g : FineTrackingGrid) (qpdField : ℤ × ℤ → QpdReading)
    (εx εy : ℝ) : Option ℕ := (fineTrackStep g qpdField εx εy).map (fun i ↦ i + n₀)
theorem algorithm1TotalSteps_def (n₀ : ℕ) (g : FineTrackingGrid)
    (qpdField : ℤ × ℤ → QpdReading) (εx εy : ℝ) :
    algorithm1TotalSteps n₀ g qpdField εx εy =
      (fineTrackStep g qpdField εx εy).map (fun i ↦ i + n₀) := by rfl

/-- Exhaustive grid-coverage characterization: `fineTrackStep` succeeds if and only if some lattice
point inside `[-g.halfWidth, g.halfWidth]²` meets the error thresholds `(εx, εy)`. -/
theorem fineTrackStep_isSome_iff (g : FineTrackingGrid) (qpdField : ℤ × ℤ → QpdReading)
    (εx εy : ℝ) :
    (fineTrackStep g qpdField εx εy).isSome ↔
      ∃ p : ℤ × ℤ, p.1.natAbs ≤ g.halfWidth ∧ p.2.natAbs ≤ g.halfWidth ∧
        (qpdField p).meetsThreshold εx εy := by
  rw [fineTrackStep_def, List.find?_isSome]
  simp only [List.mem_range, decide_eq_true_eq, FineTrackingGrid.samplingPoints_def]
  refine ⟨fun ⟨i, hi, hm⟩ ↦ ?_, fun ⟨p, hp1, hp2, hm⟩ ↦ ?_⟩
  · have hbox := (Combinatorics.Grid.squareSpiral_mem_box_iff g.halfWidth i).mpr hi
    exact ⟨Combinatorics.Grid.squareSpiral i, hbox.1, hbox.2, hm⟩
  · obtain ⟨i, hi, hsp⟩ := Combinatorics.Grid.exists_lt_sq_of_mem_box hp1 hp2
    exact ⟨i, hi, hsp.symm ▸ hm⟩

/-- Soundness and first-hit minimality of `fineTrackStep`: whenever it returns `some i`,
`i < g.samplingPoints`, `squareSpiral i` meets `(εx, εy)`, and every prior step `j < i` fails. -/
theorem fineTrackStep_spec {g : FineTrackingGrid} {qpdField : ℤ × ℤ → QpdReading}
    {εx εy : ℝ} {i : ℕ} (h : fineTrackStep g qpdField εx εy = some i) :
    i < g.samplingPoints ∧ (qpdField (Combinatorics.Grid.squareSpiral i)).meetsThreshold εx εy ∧
      ∀ j < i, ¬ (qpdField (Combinatorics.Grid.squareSpiral j)).meetsThreshold εx εy := by
  obtain ⟨hi, hdet, hprev⟩ := coarseAcquireStep_spec (maxStep := g.samplingPoints)
    (beaconDetected := fun k ↦
      decide ((qpdField (Combinatorics.Grid.squareSpiral k)).meetsThreshold εx εy)) h
  exact ⟨hi, of_decide_eq_true hdet, fun j hj ↦ of_decide_eq_false (hprev j hj)⟩
/-- Total tracking step count `n = i + n₀` satisfies `n₀ ≤ n < n₀ + g.samplingPoints`. -/
theorem algorithm1TotalSteps_bounds {n₀ n : ℕ} {g : FineTrackingGrid}
    {qpdField : ℤ × ℤ → QpdReading} {εx εy : ℝ}
    (h : algorithm1TotalSteps n₀ g qpdField εx εy = some n) :
    n₀ ≤ n ∧ n < n₀ + g.samplingPoints := by
  rw [algorithm1TotalSteps_def, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h; have hi_lt := (fineTrackStep_spec hi).1; omega

/-- Threshold–step trade-off monotonicity: relaxing error thresholds from `(εx, εy)` to
`(εx', εy')` never increases the required fine tracking step count or total step count `i + n₀`. -/
theorem fineTrackStep_mono_threshold {g : FineTrackingGrid} {qpdField : ℤ × ℤ → QpdReading}
    {εx εy εx' εy' : ℝ} {i : ℕ} (hεx : εx ≤ εx') (hεy : εy ≤ εy')
    (hi : fineTrackStep g qpdField εx εy = some i) (n₀ : ℕ) :
    (∃ i' ≤ i, fineTrackStep g qpdField εx' εy' = some i') ∧
      (∃ n' ≤ i + n₀, algorithm1TotalSteps n₀ g qpdField εx' εy' = some n') := by
  obtain ⟨hi_lt, hm, _⟩ := fineTrackStep_spec hi
  have hm' : (qpdField (Combinatorics.Grid.squareSpiral i)).meetsThreshold εx' εy' :=
    ⟨hm.1.trans hεx, hm.2.trans hεy⟩
  have hisSome : (fineTrackStep g qpdField εx' εy').isSome = true := by
    rw [fineTrackStep_def, List.find?_isSome]
    exact ⟨i, List.mem_range.mpr hi_lt, decide_eq_true hm'⟩
  obtain ⟨i', hi'⟩ := Option.isSome_iff_exists.mp hisSome
  have hi'_le : i' ≤ i := by
    by_contra hlt; exact (fineTrackStep_spec hi').2.2 i (Nat.lt_of_not_ge hlt) hm'
  refine ⟨⟨i', hi'_le, hi'⟩, ⟨i' + n₀, Nat.add_le_add_right hi'_le n₀, ?_⟩⟩
  rw [algorithm1TotalSteps_def, hi', Option.map_some]

private lemma max_zero_sub_neg (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (by linarith : -x ≤ 0)]; ring
  · rw [max_eq_right hx, max_eq_left (by linarith : 0 ≤ -x)]; ring

/-- Explicit QPD optical intensity field centered at lattice coordinate `(3, -2)`, modeling an
off-center FSO beam after coarse acquisition whose quadrant imbalance varies continuously with
residual displacement `(3 - x, -2 - y)`. -/
def offCenterQpdField (p : ℤ × ℤ) : QpdReading :=
  let dx : ℝ := (((3 : ℤ) - p.1 : ℤ) : ℝ); let dy : ℝ := (((-2 : ℤ) - p.2 : ℤ) : ℝ)
  { q1 := 1 + max dx 0 + max dy 0, q2 := 1 + max (-dx) 0 + max dy 0
    q3 := 1 + max (-dx) 0 + max (-dy) 0, q4 := 1 + max dx 0 + max (-dy) 0
    q1_nonneg := by linarith [le_max_right dx 0, le_max_right dy 0]
    q2_nonneg := by linarith [le_max_right (-dx) 0, le_max_right dy 0]
    q3_nonneg := by linarith [le_max_right (-dx) 0, le_max_right (-dy) 0]
    q4_nonneg := by linarith [le_max_right dx 0, le_max_right (-dy) 0]
    total_pos := by
      linarith [le_max_right dx 0, le_max_right (-dx) 0, le_max_right dy 0, le_max_right (-dy) 0] }
/-- `offCenterQpdField p` achieves exact zero alignment error if and only if `p = (3, -2)`. -/
theorem offCenterQpdField_meetsThreshold_zero_iff (p : ℤ × ℤ) :
    (offCenterQpdField p).meetsThreshold 0 0 ↔ p = (3, -2) := by
  rw [QpdReading.meetsThreshold_zero_iff]; dsimp [offCenterQpdField]
  set dx : ℝ := (((3 : ℤ) - p.1 : ℤ) : ℝ); set dy : ℝ := (((-2 : ℤ) - p.2 : ℤ) : ℝ)
  have hmx := max_zero_sub_neg dx; have hmy := max_zero_sub_neg dy
  have hbal : (1 + max dx 0 + max dy 0 = 1 + max (-dx) 0 + max (-dy) 0 ∧
      1 + max (-dx) 0 + max dy 0 = 1 + max dx 0 + max (-dy) 0) ↔ dx = 0 ∧ dy = 0 := by
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hbal]; simp only [dx, dy, Int.cast_eq_zero]
  rcases p with ⟨x, y⟩; simp only [Prod.mk.injEq]; omega
/-- Concrete intended-domain alignment witness on `qpdGrid40cmStep2cm` (`441` points, `n₀ = 6`):
`offCenterQpdField` is misaligned at `(0, 0)` and reaches exact perfect alignment `(0, 0)` at step
`i = squareSpiralIdx (3, -2)` with `0 < i < 441` and total step count `n = i + 6`. -/
theorem offCenterQpdField_alignment_witness :
    ¬ (offCenterQpdField (0, 0)).meetsThreshold 0 0 ∧
      0 < Combinatorics.Grid.squareSpiralIdx (3, -2) ∧
      Combinatorics.Grid.squareSpiralIdx (3, -2) < qpdGrid40cmStep2cm.samplingPoints ∧
      (offCenterQpdField (3, -2)).errorX = 0 ∧ (offCenterQpdField (3, -2)).errorY = 0 ∧
      fineTrackStep qpdGrid40cmStep2cm offCenterQpdField 0 0 =
        some (Combinatorics.Grid.squareSpiralIdx (3, -2)) ∧
      algorithm1TotalSteps 6 qpdGrid40cmStep2cm offCenterQpdField 0 0 =
        some (Combinatorics.Grid.squareSpiralIdx (3, -2) + 6) := by
  have hmis : ¬ (offCenterQpdField (0, 0)).meetsThreshold 0 0 := by
    rw [offCenterQpdField_meetsThreshold_zero_iff]; decide
  have hi_ne : Combinatorics.Grid.squareSpiralIdx (3, -2) ≠ 0 := by
    rw [ne_eq, Combinatorics.Grid.squareSpiralIdx_eq_zero_iff]; decide
  have hi_lt : Combinatorics.Grid.squareSpiralIdx (3, -2) < qpdGrid40cmStep2cm.samplingPoints := by
    rw [FineTrackingGrid.samplingPoints_def, ← Combinatorics.Grid.squareSpiral_mem_box_iff,
      Combinatorics.Grid.squareSpiral_squareSpiralIdx]; decide
  have hzero := (offCenterQpdField_meetsThreshold_zero_iff (3, -2)).mpr rfl
  have hisSome : (fineTrackStep qpdGrid40cmStep2cm offCenterQpdField 0 0).isSome = true := by
    rw [fineTrackStep_isSome_iff]; exact ⟨(3, -2), by decide, by decide, hzero⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hisSome
  have hi_eq : i = Combinatorics.Grid.squareSpiralIdx (3, -2) := by
    have hm := (offCenterQpdField_meetsThreshold_zero_iff _).mp (fineTrackStep_spec hi).2.1
    simpa [hm] using (Combinatorics.Grid.squareSpiralIdx_squareSpiral i).symm
  subst hi_eq
  refine ⟨hmis, Nat.pos_of_ne_zero hi_ne, hi_lt,
    le_antisymm hzero.1 (offCenterQpdField (3, -2)).errorX_nonneg,
    le_antisymm hzero.2 (offCenterQpdField (3, -2)).errorY_nonneg, hi, ?_⟩
  rw [algorithm1TotalSteps_def, hi, Option.map_some]

end Papers.arxiv_2104_13236
end
