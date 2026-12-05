module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07356.DistanceEpochSchedule
public import Papers.arxiv_2108_07356.HighProbDist

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Step-Decay Distance Tracking Schedule with High Probability (`arxiv-2108.07356`)

Geometrically decaying epoch step-size schedule, horizon bounds, inductive high-probability
per-epoch tracking recursion, and high-probability time-to-track guarantees for decision-dependent
proximal stochastic gradient under sub-Gaussian drift and norm-sub-Gaussian gradient noise,
formalizing Joshua Cutler, Dmitriy Drusvyatskiy, and Zaid Harchaoui, *Stochastic Optimization
under Distributional Drift* (`arXiv:2108.07356`, JMLR 24(147):1–56, 2023) under standard Lean
axioms.

## Main declarations

* `epochLenDistHP`, `epochStartDistHP`, `totalHorizonDistHP`, `epochScheduleDistHP`:
  high-probability step-decay epoch lengths, epoch start times, total horizon, and concrete
  piecewise-constant learning-rate schedule reusing `epochCountDist` and `epochStepDist`.
* `IsEpochPSGRunDistHP`, `psgTrajectory`, `epochTrackBoundDistHP`: epoch proximal stochastic
  gradient trajectory predicate, constructive trajectory generator from an arbitrary gradient
  oracle, and per-epoch high-probability tracking error scale.
* `totalHorizonDistHP_le`, `prob_sub_eqPoint_epochStartDistHP_sq_le`, `time_to_track_high_prob`:
  total-horizon complexity bounds, inductive high-probability tracking across epochs, and the
  formal high-probability time-to-track guarantee.
* `dist_schedule_high_prob_dec_of_epochRun`, `dist_schedule_high_prob_dec`: high-probability
  time-to-track efficiency estimates expressed directly in terms of the minimal asymptotic
  tracking error `asympDistError` without requiring an external initial-distance bound `D`.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 5.2 (`thm:dist_schedul2_dec`): `dist_schedule_high_prob_dec_of_epochRun`,
  `dist_schedule_high_prob_dec`.
* Section 6.2 (`thm:time_to_track2`): `epochLenDistHP`, `epochStartDistHP`, `totalHorizonDistHP`,
  `epochScheduleDistHP`, `IsEpochPSGRunDistHP`, `time_to_track_high_prob`.
* Appendix B.1 (`pf:time_to_track2`): `epochTrackBoundDistHP`, `totalHorizonDistHP_le`,
  `prob_sub_eqPoint_epochStartDistHP_sq_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2108_07356

open VariationalAnalysis (InGamma0)

/-! ### High-Probability Step-Decay Schedule and Trajectory API -/

section ScheduleDefs

/-- Length `T_k` of epoch `k` for high-probability distance tracking:
`T_0 = ⌈(4 * L / μBar) * max(log(μBar * L * D / σ^2), 0)⌉` and
`T_{k+1} = ⌈2 * log 12 / (μBar * η_{k+1})⌉`. -/
def epochLenDistHP (μBar L ΔBar σ D : ℝ) : ℕ → ℕ
  | 0 => Nat.ceil ((4 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0)
  | k + 1 => Nat.ceil (2 * Real.log 12 / (μBar * epochStepDist μBar L ΔBar σ (k + 1)))

@[simp, grind =]
theorem epochLenDistHP_zero (μBar L ΔBar σ D : ℝ) :
    epochLenDistHP μBar L ΔBar σ D 0 =
      Nat.ceil ((4 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0) := by rfl

@[simp, grind =]
theorem epochLenDistHP_succ (μBar L ΔBar σ D : ℝ) (k : ℕ) :
    epochLenDistHP μBar L ΔBar σ D (k + 1) =
      Nat.ceil (2 * Real.log 12 / (μBar * epochStepDist μBar L ΔBar σ (k + 1))) := by rfl

/-- Starting iteration index `t_k = ∑ j ∈ Finset.range k, T_j` of epoch `k` under the
high-probability step-decay schedule. -/
def epochStartDistHP (μBar L ΔBar σ D : ℝ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, epochLenDistHP μBar L ΔBar σ D j

/-- Defining sum formula for `epochStartDistHP`. -/
theorem epochStartDistHP_def (μBar L ΔBar σ D : ℝ) (k : ℕ) :
    epochStartDistHP μBar L ΔBar σ D k =
      ∑ j ∈ Finset.range k, epochLenDistHP μBar L ΔBar σ D j := by rfl

@[simp, grind =]
theorem epochStartDistHP_zero (μBar L ΔBar σ D : ℝ) :
    epochStartDistHP μBar L ΔBar σ D 0 = 0 := by
  simp [epochStartDistHP_def]

/-- One-epoch recurrence
`epochStartDistHP μBar L ΔBar σ D (k + 1) = epochStartDistHP ... k + epochLenDistHP ... k`. -/
theorem epochStartDistHP_succ (μBar L ΔBar σ D : ℝ) (k : ℕ) :
    epochStartDistHP μBar L ΔBar σ D (k + 1) =
      epochStartDistHP μBar L ΔBar σ D k + epochLenDistHP μBar L ΔBar σ D k := by
  simp [epochStartDistHP_def, Finset.sum_range_succ]

/-- Monotonicity of `epochStartDistHP` with respect to the epoch index `k`. -/
theorem epochStartDistHP_mono (μBar L ΔBar σ D : ℝ) :
    Monotone (epochStartDistHP μBar L ΔBar σ D) := by
  intro a b hab
  simp only [epochStartDistHP_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

/-- Total iteration horizon `T = epochStartDistHP μBar L ΔBar σ D (epochCountDist μBar L ΔBar σ)`
of the `K`-epoch high-probability step-decay schedule. -/
def totalHorizonDistHP (μBar L ΔBar σ D : ℝ) : ℕ :=
  epochStartDistHP μBar L ΔBar σ D (epochCountDist μBar L ΔBar σ)

/-- Defining formula for `totalHorizonDistHP`. -/
theorem totalHorizonDistHP_def (μBar L ΔBar σ D : ℝ) :
    totalHorizonDistHP μBar L ΔBar σ D =
      epochStartDistHP μBar L ΔBar σ D (epochCountDist μBar L ΔBar σ) := by rfl

/-- Piecewise-constant learning-rate schedule equal to `epochStepDist μBar L ΔBar σ k` on each
epoch interval `[epochStartDistHP ... k, epochStartDistHP ... (k + 1))` for
`k < epochCountDist μBar L ΔBar σ`, and `1 / (2 * L)` outside the active horizon. -/
def epochScheduleDistHP (μBar L ΔBar σ D : ℝ) (t : ℕ) : ℝ := by
  classical
  exact if h : ∃ k < epochCountDist μBar L ΔBar σ,
      epochStartDistHP μBar L ΔBar σ D k ≤ t ∧ t < epochStartDistHP μBar L ΔBar σ D (k + 1)
    then epochStepDist μBar L ΔBar σ h.choose
    else 1 / (2 * L)

/-- On every epoch `[epochStartDistHP ... k, epochStartDistHP ... (k + 1))` with
`k < epochCountDist`, `epochScheduleDistHP` equals `epochStepDist μBar L ΔBar σ k`. -/
theorem epochScheduleDistHP_eq (μBar L ΔBar σ D : ℝ) {k t : ℕ}
    (hk : k < epochCountDist μBar L ΔBar σ)
    (ht_lo : epochStartDistHP μBar L ΔBar σ D k ≤ t)
    (ht_hi : t < epochStartDistHP μBar L ΔBar σ D (k + 1)) :
    epochScheduleDistHP μBar L ΔBar σ D t = epochStepDist μBar L ΔBar σ k := by
  classical
  have hex : ∃ j < epochCountDist μBar L ΔBar σ,
      epochStartDistHP μBar L ΔBar σ D j ≤ t ∧ t < epochStartDistHP μBar L ΔBar σ D (j + 1) :=
    ⟨k, hk, ht_lo, ht_hi⟩
  simp only [epochScheduleDistHP, hex, ↓reduceDIte]
  obtain ⟨_, hj_lo, hj_hi⟩ := hex.choose_spec
  have hEq : hex.choose = k := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : epochStartDistHP μBar L ΔBar σ D (hex.choose + 1) ≤
          epochStartDistHP μBar L ΔBar σ D k :=
        epochStartDistHP_mono μBar L ΔBar σ D hlt
      omega
    · have hle : epochStartDistHP μBar L ΔBar σ D (k + 1) ≤
          epochStartDistHP μBar L ΔBar σ D hex.choose :=
        epochStartDistHP_mono μBar L ΔBar σ D hgt
      omega
  rw [hEq]

/-- A proximal stochastic gradient trajectory `(r, η, g, x)` executing the high-probability
step-decay schedule `(epochStepDist ... k)` on each epoch
`[epochStartDistHP ... k, epochStartDistHP ... (k + 1))` for `k < epochCountDist`. -/
def IsEpochPSGRunDistHP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μBar L ΔBar σ D : ℝ) (r : ℕ → H → EReal) (η : ℕ → ℝ) (g x : ℕ → H) : Prop :=
  IsPSGRun r η g x ∧
    ∀ k < epochCountDist μBar L ΔBar σ, ∀ t,
      epochStartDistHP μBar L ΔBar σ D k ≤ t →
        t < epochStartDistHP μBar L ΔBar σ D (k + 1) →
        η t = epochStepDist μBar L ΔBar σ k

/-- Defining conjunction for `IsEpochPSGRunDistHP`. -/
theorem isEpochPSGRunDistHP_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (μBar L ΔBar σ D : ℝ) (r : ℕ → H → EReal) (η : ℕ → ℝ) (g x : ℕ → H) :
    IsEpochPSGRunDistHP μBar L ΔBar σ D r η g x =
      (IsPSGRun r η g x ∧
        ∀ k < epochCountDist μBar L ΔBar σ, ∀ t,
          epochStartDistHP μBar L ΔBar σ D k ≤ t →
            t < epochStartDistHP μBar L ΔBar σ D (k + 1) →
            η t = epochStepDist μBar L ΔBar σ k) := by rfl

@[simp, grind =]
theorem isEpochPSGRunDistHP_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μBar L ΔBar σ D : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H} :
    IsEpochPSGRunDistHP μBar L ΔBar σ D r η g x ↔
      IsPSGRun r η g x ∧
        ∀ k < epochCountDist μBar L ΔBar σ, ∀ t,
          epochStartDistHP μBar L ΔBar σ D k ≤ t →
            t < epochStartDistHP μBar L ΔBar σ D (k + 1) →
            η t = epochStepDist μBar L ΔBar σ k := by rfl

/-- Underlying `IsPSGRun` property of a high-probability epoch PSG trajectory. -/
theorem IsEpochPSGRunDistHP.isPSGRun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μBar L ΔBar σ D : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H}
    (h : IsEpochPSGRunDistHP μBar L ΔBar σ D r η g x) : IsPSGRun r η g x := by
  exact h.1

/-- Constant step size `epochStepDist μBar L ΔBar σ k` on epoch `k`. -/
theorem IsEpochPSGRunDistHP.step_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μBar L ΔBar σ D : ℝ} {r : ℕ → H → EReal} {η : ℕ → ℝ} {g x : ℕ → H}
    (h : IsEpochPSGRunDistHP μBar L ΔBar σ D r η g x) {k t : ℕ}
    (hk : k < epochCountDist μBar L ΔBar σ)
    (ht_lo : epochStartDistHP μBar L ΔBar σ D k ≤ t)
    (ht_hi : t < epochStartDistHP μBar L ΔBar σ D (k + 1)) :
    η t = epochStepDist μBar L ΔBar σ k := by
  exact h.2 k hk t ht_lo ht_hi

/-- Every `IsPSGRun` driven by `epochScheduleDistHP μBar L ΔBar σ D` automatically satisfies
`IsEpochPSGRunDistHP μBar L ΔBar σ D`. -/
theorem IsPSGRun.isEpochPSGRunDistHP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μBar L ΔBar σ D : ℝ} {r : ℕ → H → EReal} {g x : ℕ → H}
    (hrun : IsPSGRun r (epochScheduleDistHP μBar L ΔBar σ D) g x) :
    IsEpochPSGRunDistHP μBar L ΔBar σ D r (epochScheduleDistHP μBar L ΔBar σ D) g x := by
  exact ⟨hrun, fun _ hk _ ht_lo ht_hi ↦ epochScheduleDistHP_eq μBar L ΔBar σ D hk ht_lo ht_hi⟩

/-- Constructive proximal stochastic gradient iterate sequence generated from initial point `x₀`,
regularizers `r`, step-size schedule `η`, and state-dependent gradient oracle `gOracle`. -/
def psgTrajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℕ → H → EReal) (η : ℕ → ℝ) (gOracle : ℕ → H → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | t + 1 =>
      let xt := psgTrajectory r η gOracle x₀ t
      TauCeti.proximalMap (r t) (Real.toNNReal (η t)) (xt - η t • gOracle t xt)

@[simp, grind =]
theorem psgTrajectory_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℕ → H → EReal) (η : ℕ → ℝ) (gOracle : ℕ → H → H) (x₀ : H) :
    psgTrajectory r η gOracle x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem psgTrajectory_succ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℕ → H → EReal) (η : ℕ → ℝ) (gOracle : ℕ → H → H) (x₀ : H) (t : ℕ) :
    psgTrajectory r η gOracle x₀ (t + 1) =
      TauCeti.proximalMap (r t) (Real.toNNReal (η t))
        (psgTrajectory r η gOracle x₀ t - η t • gOracle t (psgTrajectory r η gOracle x₀ t)) := by
  rfl

/-- Whenever `∀ t, 0 < η t`, `psgTrajectory r η gOracle x₀` forms a valid `IsPSGRun`. -/
theorem isPSGRun_psgTrajectory {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {r : ℕ → H → EReal} {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) (gOracle : ℕ → H → H) (x₀ : H) :
    IsPSGRun r η (fun t ↦ gOracle t (psgTrajectory r η gOracle x₀ t))
      (psgTrajectory r η gOracle x₀) := by
  exact isPSGRun_iff.2 fun t ↦ ⟨hη t, rfl⟩

/-- Per-epoch high-probability tracking error scale
`Ē_k = c * (η_k * σ^2 / μBar + (ΔBar / (μBar * ηStar))^2)`. -/
def epochTrackBoundDistHP (c μBar L ΔBar σ : ℝ) (k : ℕ) : ℝ :=
  c * (epochStepDist μBar L ΔBar σ k * σ ^ 2 / μBar +
    (ΔBar / (μBar * (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3))) ^ 2)

/-- Defining formula for `epochTrackBoundDistHP`. -/
theorem epochTrackBoundDistHP_def (c μBar L ΔBar σ : ℝ) (k : ℕ) :
    epochTrackBoundDistHP c μBar L ΔBar σ k =
      c * (epochStepDist μBar L ΔBar σ k * σ ^ 2 / μBar +
        (ΔBar / (μBar * (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3))) ^ 2) := by rfl

/-- Exact proportionality `epochTrackBoundDistHP c μBar L ΔBar σ k = (c / 2) * epochTrackBoundDist`
linking the high-probability per-epoch error scale to the expected-value per-epoch error scale. -/
theorem epochTrackBoundDistHP_eq_mul_epochTrackBoundDist (c μBar L ΔBar σ : ℝ) (k : ℕ) :
    epochTrackBoundDistHP c μBar L ΔBar σ k = (c / 2) * epochTrackBoundDist μBar L ΔBar σ k := by
  rw [epochTrackBoundDistHP_def, epochTrackBoundDist_def]
  by_cases hμ : μBar = 0
  · simp [hμ]
  · field_simp [hμ]

end ScheduleDefs

/-! ### Step-Size, Decay, and Horizon Bounds (`pf:time_to_track2`) -/

section HorizonAndDecayBounds

private lemma rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  simpa only [Nat.cast_ofNat, one_div] using Real.rpow_inv_natCast_pow ha (by norm_num : 3 ≠ 0)

private lemma epochStepDist_bounds {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) (k : ℕ) :
    let ηStar := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
    ηStar < epochStepDist μBar L ΔBar σ k ∧
      epochStepDist μBar L ΔBar σ k ≤ 1 / (2 * L) ∧
      (1 / (2 * L)) / 2 ^ k ≤ epochStepDist μBar L ΔBar σ k := by
  intro ηStar
  have hηStar_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
  have hηStar_lt : ηStar < 1 / (2 * L) :=
    (isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow
  induction k with
  | zero =>
      simp only [epochStepDist_zero, pow_zero, div_one]
      exact ⟨hηStar_lt, le_rfl, le_rfl⟩
  | succ k ih =>
      rw [epochStepDist_succ, pow_succ]
      change ηStar < (epochStepDist μBar L ΔBar σ k + ηStar) / 2 ∧
        (epochStepDist μBar L ΔBar σ k + ηStar) / 2 ≤ 1 / (2 * L) ∧
        1 / (2 * L) / (2 ^ k * 2) ≤ (epochStepDist μBar L ΔBar σ k + ηStar) / 2
      refine ⟨by linarith [ih.1], by linarith [ih.2.1, hηStar_lt], ?_⟩
      linarith [ih.2.2, hηStar_pos,
        show 1 / (2 * L) / (2 ^ k * 2) = (1 / (2 * L) / 2 ^ k) / 2 by ring]

/-- Strict positivity of `epochScheduleDistHP μBar L ΔBar σ D t` in the low drift-to-noise
regime. -/
theorem epochScheduleDistHP_pos {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) (t : ℕ) :
    0 < epochScheduleDistHP μBar L ΔBar σ D t := by
  classical
  dsimp only [epochScheduleDistHP]
  split_ifs with h
  · exact (Real.rpow_pos_of_pos (by positivity) _).trans
      (epochStepDist_bounds hμBar hL hΔ hσ hlow h.choose).1
  · positivity

/-- Upper bound `epochScheduleDistHP μBar L ΔBar σ D t ≤ 1 / (2 * L)` in the low drift-to-noise
regime. -/
theorem epochScheduleDistHP_le {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) (t : ℕ) :
    epochScheduleDistHP μBar L ΔBar σ D t ≤ 1 / (2 * L) := by
  classical
  dsimp only [epochScheduleDistHP]
  split_ifs with h
  · exact (epochStepDist_bounds hμBar hL hΔ hσ hlow h.choose).2.1
  · exact le_rfl

/-- Constructive high-probability epoch trajectory from an arbitrary initial state `x₀` and
gradient oracle `gOracle` in the low drift-to-noise regime. -/
theorem isEpochPSGRunDistHP_psgTrajectory {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ)
    (r : ℕ → H → EReal) (gOracle : ℕ → H → H) (x₀ : H) :
    let η := epochScheduleDistHP μBar L ΔBar σ D
    IsEpochPSGRunDistHP μBar L ΔBar σ D r η
      (fun t ↦ gOracle t (psgTrajectory r η gOracle x₀ t))
      (psgTrajectory r η gOracle x₀) := by
  exact (isPSGRun_psgTrajectory
    (epochScheduleDistHP_pos hμBar hL hΔ hσ hlow) gOracle x₀).isEpochPSGRunDistHP

private lemma ratio_gt_two_of_isLowDrift {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    2 < (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
  have hlt := (isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow
  have h2cube : 1 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← pow_lt_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : 3 ≠ 0),
      rpow_one_third_cube (by norm_num)]
    norm_num
  have hprod : (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3) *
      (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
    rw [mul_pow, rpow_one_third_cube (by positivity), rpow_one_third_cube (by positivity),
      rpow_one_third_cube (by norm_num)]
    field_simp [hμBar.ne', hΔ.ne', hσ.ne']
  have hpos_r : 0 < (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hm := mul_lt_mul_of_pos_right hlt hpos_r
  rw [hprod] at hm
  have h2mul := mul_lt_mul_of_pos_left hm two_pos
  linarith [h2cube, h2mul, show 2 * ((1 / (2 * L)) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) =
      (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) by ring]

private lemma ceil_pow_two_bounds {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    let K := epochCountDist μBar L ΔBar σ
    let r := (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)
    r ≤ (2 : ℝ) ^ (K - 1) ∧ (2 : ℝ) ^ (K - 2) < r := by
  intro K r
  have hr_gt2 : 2 < r := ratio_gt_two_of_isLowDrift hμBar hL hΔ hσ hlow
  have hr_pos : 0 < r := by linarith
  have hK_ge3 : 3 ≤ K := three_le_epochCountDist hμBar hL hΔ hσ hlow
  have hceil_eq : K - 1 = Nat.ceil (Real.logb 2 r) := by
    dsimp only [K, r]
    rw [epochCountDist_def]
    omega
  have hlo : r ≤ (2 : ℝ) ^ (K - 1) := by
    rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow (by norm_num) hr_pos, hceil_eq]
    exact Nat.le_ceil _
  have hhi : (2 : ℝ) ^ (K - 2) < r := by
    have hlog_pos : 0 < Real.logb 2 r := Real.logb_pos (by norm_num) (by linarith)
    have hlt_ceil := Nat.ceil_lt_add_one hlog_pos.le
    rw [← hceil_eq] at hlt_ceil
    have hcast : ((K - 2 : ℕ) : ℝ) < Real.logb 2 r := by
      have : K - 1 = (K - 2) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_one] at hlt_ceil
      linarith
    rw [← Real.rpow_natCast, ← Real.lt_logb_iff_rpow_lt (by norm_num) hr_pos]
    exact hcast
  exact ⟨hlo, hhi⟩

private lemma sigma_sq_div_muBar_sq_EBar_eq {μBar ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hΔ : 0 < ΔBar) (hσ : 0 < σ) :
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    σ ^ 2 / (μBar ^ 2 * EBar) = (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) / μBar := by
  intro EBar
  have hE_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  have hE_cube : EBar ^ 3 = (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2 := by
    simp only [EBar]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
  rw [div_pow, div_pow, mul_pow, hE_cube, rpow_one_third_cube (by positivity)]
  field_simp [hμBar.ne', hΔ.ne', hσ.ne']

/-- Horizon upper bounds for the high-probability step-decay schedule in the low drift-to-noise
regime. -/
theorem totalHorizonDistHP_le {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hμL : μBar ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hD : 0 < D) (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    (totalHorizonDistHP μBar L ΔBar σ D : ℝ) ≤
        49 * ((L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar)) ∧
      (L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) ≤
        (L / μBar) * max (Real.log (D / EBar)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) := by
  intro EBar
  have hE_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  have hratio_eq := sigma_sq_div_muBar_sq_EBar_eq hμBar hΔ hσ
  dsimp only at hratio_eq
  have hratio_gt : 2 < σ ^ 2 / (μBar ^ 2 * EBar) := by
    have hr := ratio_gt_two_of_isLowDrift hμBar hL hΔ hσ hlow
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hL] at hr
    rw [hratio_eq, lt_div_iff₀ hμBar]
    linarith
  set K := epochCountDist μBar L ΔBar σ
  have hK_ge3 : 3 ≤ K := three_le_epochCountDist hμBar hL hΔ hσ hlow
  have hT0_le : (epochLenDistHP μBar L ΔBar σ D 0 : ℝ) ≤
      (4 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 +
        σ ^ 2 / (μBar ^ 2 * EBar) := by
    rw [epochLenDistHP_zero]
    have hnn : 0 ≤ (4 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 :=
      mul_nonneg (by positivity) (le_max_right _ _)
    linarith [Nat.ceil_lt_add_one hnn, hratio_gt]
  have hlog12 : 2 * Real.log 12 < 5 := by
    have h144 : (144 : ℝ) < Real.exp 5 := by
      have h := pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9 :
        (2.71 : ℝ) < Real.exp 1) (by norm_num) (by norm_num : 5 ≠ 0)
      rw [← Real.exp_nat_mul] at h
      linarith [show (144 : ℝ) < (2.71 : ℝ) ^ 5 by norm_num,
        show ((5 : ℕ) : ℝ) * 1 = 5 by norm_num]
    rw [show (2 : ℝ) * Real.log 12 = Real.log ((12 : ℝ) ^ 2) by rw [Real.log_pow]; norm_num,
      ← Real.log_exp 5]
    exact Real.log_lt_log (by norm_num) (by linarith [show ((12 : ℝ) ^ 2) = 144 by norm_num])
  have hTk_le : ∀ k, 1 ≤ k → (epochLenDistHP μBar L ΔBar σ D k : ℝ) ≤
      6 / (μBar * epochStepDist μBar L ΔBar σ k) := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [epochLenDistHP_succ]
    have hbd := epochStepDist_bounds hμBar hL hΔ hσ hlow (j + 1)
    have hη_pos : 0 < epochStepDist μBar L ΔBar σ (j + 1) :=
      (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
    have hμη : μBar * epochStepDist μBar L ΔBar σ (j + 1) ≤ 1 / 2 := by
      have h1 := mul_le_mul hμL hbd.2.1 hη_pos.le hL.le
      rwa [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at h1
    have hceil := Nat.ceil_lt_add_one (by positivity :
      0 ≤ 2 * Real.log 12 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)))
    have h1_lt : (1 : ℝ) < 1 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) :=
      (lt_div_iff₀ (mul_pos hμBar hη_pos)).2 (by linarith)
    linarith [hceil, div_lt_div_of_pos_right hlog12 (mul_pos hμBar hη_pos), h1_lt,
      show 5 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) +
        1 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) =
        6 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) by ring]
  have hsum_inv : ∑ k ∈ Finset.Ico 1 K, (1 / epochStepDist μBar L ΔBar σ k) ≤
      8 * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
    have hsum1 : ∑ k ∈ Finset.Ico 1 K, 1 / epochStepDist μBar L ΔBar σ k ≤
        2 * L * ∑ k ∈ Finset.Ico 1 K, (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hbd := epochStepDist_bounds hμBar hL hΔ hσ hlow k
      have hk_pos : 0 < epochStepDist μBar L ΔBar σ k :=
        (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
      rw [div_le_iff₀ hk_pos]
      have hm := mul_le_mul_of_nonneg_right hbd.2.2 (by positivity : 0 ≤ 2 * L * (2 : ℝ) ^ k)
      rwa [show (1 / (2 * L)) / 2 ^ k * (2 * L * (2 : ℝ) ^ k) = 1 by
        have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
        field_simp [hL.ne', h2k], mul_comm (epochStepDist μBar L ΔBar σ k)] at hm
    have h2s : ∑ k ∈ Finset.range K, (2 : ℝ) ^ k + 1 = (2 : ℝ) ^ K := by
      induction K with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith
    have hgeo : ∑ k ∈ Finset.Ico 1 K, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hk).2)
        (fun _ _ _ ↦ by positivity)).trans (by linarith)
    have hpowK : (2 : ℝ) ^ K = 4 * (2 : ℝ) ^ (K - 2) := by
      nth_rw 1 [show K = (K - 2) + 2 by omega]
      rw [pow_add]
      ring
    have h8 : 2 * L * (2 : ℝ) ^ K ≤ 8 * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
      rw [hpowK]
      have hK2 := (ceil_pow_two_bounds hμBar hL hΔ hσ hlow).2
      have hL8 : 2 * L * (4 * ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) =
          8 * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) := by
        field_simp [hL.ne']
        norm_num
      linarith [mul_lt_mul_of_pos_left hK2 (by positivity : 0 < 8 * L), hL8]
    linarith [hsum1, mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ 2 * L), h8]
  have hsum_tail : ∑ k ∈ Finset.Ico 1 K, (epochLenDistHP μBar L ΔBar σ D k : ℝ) ≤
      48 * (σ ^ 2 / (μBar ^ 2 * EBar)) := by
    have h1 : ∑ k ∈ Finset.Ico 1 K, (epochLenDistHP μBar L ΔBar σ D k : ℝ) ≤
        (6 / μBar) * ∑ k ∈ Finset.Ico 1 K, 1 / epochStepDist μBar L ΔBar σ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk ↦
        (hTk_le k (Finset.mem_Ico.1 hk).1).trans_eq (by ring)
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
    rwa [show (6 / μBar) * (8 * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) =
      48 * ((σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) / μBar) by ring, ← hratio_eq] at h2
  have hT_split : (totalHorizonDistHP μBar L ΔBar σ D : ℝ) =
      (epochLenDistHP μBar L ΔBar σ D 0 : ℝ) +
        ∑ k ∈ Finset.Ico 1 K, (epochLenDistHP μBar L ΔBar σ D k : ℝ) := by
    rw [totalHorizonDistHP_def, epochStartDistHP_def,
      Finset.sum_range_eq_add_Ico _ (by omega : 0 < K)]
    push_cast
    rfl
  have hlog_nn : 0 ≤ (L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 :=
    mul_nonneg (by positivity) (le_max_right _ _)
  have h4coef : (4 * L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 =
      4 * ((L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0) := by ring
  refine ⟨by linarith [hT_split, hT0_le, hsum_tail, h4coef], ?_⟩
  have hmax := max_le_max
    (Real.log_le_log (by positivity) (mul_mul_div_le_div_asymp hμBar hL hΔ hσ hD.le hlow))
    (le_refl (0 : ℝ))
  linarith [mul_le_mul_of_nonneg_left hmax (by positivity : 0 ≤ L / μBar)]

private lemma one_sub_pow_le_exp_neg {u : ℝ} (hu1 : u ≤ 1) (n : ℕ) :
    (1 - u) ^ n ≤ Real.exp (-u * (n : ℝ)) := by
  simpa only [← Real.exp_nat_mul, mul_comm (n : ℝ) (-u)] using
    pow_le_pow_left₀ (by linarith : 0 ≤ 1 - u)
      (by linarith [Real.add_one_le_exp (-u)] : 1 - u ≤ Real.exp (-u)) n

private lemma epoch_zero_hp_init_le {c μBar L ΔBar σ D : ℝ}
    (hc : 1 ≤ c) (hμBar : 0 < μBar) (hL : 0 < L) (hμL : μBar ≤ L) (hσ : 0 < σ) (hD : 0 < D) :
    (1 - μBar * epochStepDist μBar L ΔBar σ 0 / 2) ^ (epochLenDistHP μBar L ΔBar σ D 0) * D ≤
      2 * epochTrackBoundDistHP c μBar L ΔBar σ 0 := by
  have hη₀ : epochStepDist μBar L ΔBar σ 0 = 1 / (2 * L) := epochStepDist_zero μBar L ΔBar σ
  have h2E₀ : σ ^ 2 / (μBar * L) ≤ 2 * epochTrackBoundDistHP c μBar L ΔBar σ 0 := by
    rw [epochTrackBoundDistHP_def, hη₀]
    have h1 : 2 * (1 * ((1 / (2 * L)) * σ ^ 2 / μBar)) = σ ^ 2 / (μBar * L) := by
      field_simp [hμBar.ne', hL.ne']
    have hsub_nn : 0 ≤
        (ΔBar / (μBar * (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3))) ^ 2 := sq_nonneg _
    have hterm_nn : 0 ≤ (1 / (2 * L)) * σ ^ 2 / μBar +
        (ΔBar / (μBar * (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3))) ^ 2 := by positivity
    have hm := mul_le_mul_of_nonneg_right hc hterm_nn
    linarith
  have hT₀_decay :
      (1 - μBar * epochStepDist μBar L ΔBar σ 0 / 2) ^ (epochLenDistHP μBar L ΔBar σ D 0) * D ≤
        σ ^ 2 / (μBar * L) := by
    by_cases hD_le : D ≤ σ ^ 2 / (μBar * L)
    · have harg_le : μBar * L * D / σ ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos hσ)]
        have hm := mul_le_mul_of_nonneg_left hD_le (mul_pos hμBar hL).le
        rwa [show μBar * L * (σ ^ 2 / (μBar * L)) = σ ^ 2 by
          field_simp [hμBar.ne', hL.ne']] at hm
      rw [epochLenDistHP_zero, max_eq_right (Real.log_nonpos (by positivity) harg_le),
        mul_zero, Nat.ceil_zero, pow_zero, one_mul]
      exact hD_le
    · have harg_gt : 1 < μBar * L * D / σ ^ 2 := by
        rw [one_lt_div (sq_pos_of_pos hσ)]
        have hm := mul_lt_mul_of_pos_left (not_le.1 hD_le) (mul_pos hμBar hL)
        rwa [show μBar * L * (σ ^ 2 / (μBar * L)) = σ ^ 2 by
          field_simp [hμBar.ne', hL.ne']] at hm
      have hceil : (4 * L / μBar) * Real.log (μBar * L * D / σ ^ 2) ≤
          (epochLenDistHP μBar L ΔBar σ D 0 : ℝ) := by
        rw [epochLenDistHP_zero, max_eq_left (Real.log_pos harg_gt).le]
        exact Nat.le_ceil _
      have hμη : μBar * epochStepDist μBar L ΔBar σ 0 / 2 ≤ 1 := by
        rw [hη₀]
        have h1 := mul_le_mul_of_nonneg_right hμL (by positivity : 0 ≤ 1 / (2 * L))
        rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at h1
        linarith
      have hmul_le : Real.log (μBar * L * D / σ ^ 2) ≤
          μBar * epochStepDist μBar L ΔBar σ 0 / 2 *
            (epochLenDistHP μBar L ΔBar σ D 0 : ℝ) := by
        have hm := mul_le_mul_of_nonneg_left hceil
          (by positivity : 0 ≤ μBar * (1 / (2 * L)) / 2)
        rwa [← hη₀, show μBar * epochStepDist μBar L ΔBar σ 0 / 2 *
          ((4 * L / μBar) * Real.log (μBar * L * D / σ ^ 2)) =
            Real.log (μBar * L * D / σ ^ 2) by
          rw [hη₀]; field_simp [hμBar.ne', hL.ne']; ring] at hm
      have hexp : Real.exp (-(μBar * epochStepDist μBar L ΔBar σ 0 / 2) *
          (epochLenDistHP μBar L ΔBar σ D 0 : ℝ)) ≤ σ ^ 2 / (μBar * L * D) :=
        (Real.exp_le_exp.2 (by linarith :
          -(μBar * epochStepDist μBar L ΔBar σ 0 / 2) *
              (epochLenDistHP μBar L ΔBar σ D 0 : ℝ) ≤
            -Real.log (μBar * L * D / σ ^ 2))).trans_eq
          (by rw [Real.exp_neg, Real.exp_log (by positivity), inv_div])
      exact (mul_le_mul_of_nonneg_right
        ((one_sub_pow_le_exp_neg hμη _).trans hexp) hD.le).trans_eq
        (by field_simp [hD.ne'])
  exact hT₀_decay.trans h2E₀

private lemma epoch_succ_hp_decay_le {μBar L ΔBar σ D : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hμL : μBar ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) (k : ℕ) (hk : 1 ≤ k) :
    (1 - μBar * epochStepDist μBar L ΔBar σ k / 2) ^ (epochLenDistHP μBar L ΔBar σ D k) ≤
      1 / 12 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hbd := epochStepDist_bounds hμBar hL hΔ hσ hlow (j + 1)
  have hη_pos : 0 < epochStepDist μBar L ΔBar σ (j + 1) :=
    (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
  have hμη : μBar * epochStepDist μBar L ΔBar σ (j + 1) / 2 ≤ 1 := by
    have h1 := mul_le_mul hμL hbd.2.1 hη_pos.le hL.le
    rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL.ne']] at h1
    linarith
  have hpow := one_sub_pow_le_exp_neg hμη (epochLenDistHP μBar L ΔBar σ D (j + 1))
  have hceil : 2 * Real.log 12 / (μBar * epochStepDist μBar L ΔBar σ (j + 1)) ≤
      (epochLenDistHP μBar L ΔBar σ D (j + 1) : ℝ) := by
    rw [epochLenDistHP_succ]
    exact Nat.le_ceil _
  have hm := mul_le_mul_of_nonneg_left hceil
    (by positivity : 0 ≤ μBar * epochStepDist μBar L ΔBar σ (j + 1) / 2)
  rw [show μBar * epochStepDist μBar L ΔBar σ (j + 1) / 2 *
      (2 * Real.log 12 / (μBar * epochStepDist μBar L ΔBar σ (j + 1))) = Real.log 12 by
      field_simp [hμBar.ne', hη_pos.ne']] at hm
  exact hpow.trans ((Real.exp_le_exp.2 (by linarith :
    -(μBar * epochStepDist μBar L ΔBar σ (j + 1) / 2) *
        (epochLenDistHP μBar L ΔBar σ D (j + 1) : ℝ) ≤ -Real.log 12)).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]))

private lemma epochTrackBoundDistHP_prev_le {c μBar L ΔBar σ : ℝ}
    (hc : 0 ≤ c) (hμBar : 0 < μBar) (hΔ : 0 < ΔBar) (hσ : 0 < σ) (k : ℕ) :
    epochTrackBoundDistHP c μBar L ΔBar σ k ≤
      2 * epochTrackBoundDistHP c μBar L ΔBar σ (k + 1) := by
  have hηStar_pos : 0 < (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hη_le : epochStepDist μBar L ΔBar σ k ≤ 2 * epochStepDist μBar L ΔBar σ (k + 1) := by
    rw [epochStepDist_succ]
    linarith
  simp only [epochTrackBoundDistHP_def]
  have h1 : epochStepDist μBar L ΔBar σ k * σ ^ 2 / μBar ≤
      2 * (epochStepDist μBar L ΔBar σ (k + 1) * σ ^ 2 / μBar) := by
    have hm := mul_le_mul_of_nonneg_right hη_le (div_nonneg (sq_nonneg σ) hμBar.le)
    linarith [show epochStepDist μBar L ΔBar σ k * (σ ^ 2 / μBar) =
        epochStepDist μBar L ΔBar σ k * σ ^ 2 / μBar by ring,
      show 2 * epochStepDist μBar L ΔBar σ (k + 1) * (σ ^ 2 / μBar) =
        2 * (epochStepDist μBar L ΔBar σ (k + 1) * σ ^ 2 / μBar) by ring]
  have hnn : 0 ≤ (ΔBar / (μBar * (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3))) ^ 2 :=
    sq_nonneg _
  have hsum : epochStepDist μBar L ΔBar σ k * σ ^ 2 / μBar +
        (ΔBar / (μBar * (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3))) ^ 2 ≤
      2 * (epochStepDist μBar L ΔBar σ (k + 1) * σ ^ 2 / μBar +
        (ΔBar / (μBar * (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3))) ^ 2) := by
    linarith
  linarith [mul_le_mul_of_nonneg_left hsum hc]

private lemma epochTrackBoundDistHP_last_le {c μBar L ΔBar σ : ℝ}
    (hc : 0 ≤ c) (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    epochTrackBoundDistHP c μBar L ΔBar σ (epochCountDist μBar L ΔBar σ - 1) ≤
      (c / 2) * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) *
        (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3) := by
  set K := epochCountDist μBar L ΔBar σ
  set ηStar := (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3)
  set EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
  have hηStar_pos : 0 < ηStar := Real.rpow_pos_of_pos (by positivity) _
  have h54 := (asympDistObj_at_opt_eq hμBar hΔ hσ).2
  have hobj_eq : 2 * asympDistObj μBar ΔBar σ ηStar =
      (2 / μBar) * (ηStar * σ ^ 2 + ΔBar ^ 2 / (μBar * ηStar ^ 2)) := by
    rw [asympDistObj_def]
    field_simp [hμBar.ne', hηStar_pos.ne']
  have hsplit : epochTrackBoundDist μBar L ΔBar σ (K - 1) =
      (2 * σ ^ 2 / μBar) * (epochStepDist μBar L ΔBar σ (K - 1) - ηStar) +
        (54 : ℝ) ^ ((1 : ℝ) / 3) * EBar := by
    rw [← h54, hobj_eq, epochTrackBoundDist_def]
    ring
  have hdecay := epochStepDist_sub_eq μBar L ΔBar σ (K - 1)
  dsimp only at hdecay
  have hrem_le : (2 * σ ^ 2 / μBar) * (epochStepDist μBar L ΔBar σ (K - 1) - ηStar) ≤ EBar := by
    rw [hdecay]
    have h1 : 1 / (2 * L) - ηStar ≤ 1 / (2 * L) := sub_le_self _ hηStar_pos.le
    have h2 : (1 / (2 * L) - ηStar) / 2 ^ (K - 1) ≤ (1 / (2 * L)) / 2 ^ (K - 1) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    have hK1 : (1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3) ≤ 2 ^ (K - 1) :=
      (ceil_pow_two_bounds hμBar hL hΔ hσ hlow).1
    have h3 : (1 / (2 * L)) / 2 ^ (K - 1) ≤
        (1 / (2 * L)) / ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hK1
    have h4 : (2 * σ ^ 2 / μBar) *
        ((1 / (2 * L)) / ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) = EBar := by
      have h_eq : (2 * σ ^ 2 / μBar) *
          ((1 / (2 * L)) / ((1 / L) * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3))) =
          σ ^ 2 / (μBar * (σ ^ 2 * μBar / ΔBar ^ 2) ^ ((1 : ℝ) / 3)) := by
        field_simp [hμBar.ne', hL.ne']
      rw [h_eq]
      have hE_cube : EBar ^ 3 = (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2 := by
        simp only [EBar]
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
        norm_num
      refine (pow_left_inj₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1 ?_
      rw [div_pow, mul_pow, rpow_one_third_cube (by positivity), hE_cube]
      field_simp [hμBar.ne', hΔ.ne', hσ.ne']
    linarith [mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity : 0 ≤ 2 * σ ^ 2 / μBar), h4]
  have hdist_le : epochTrackBoundDist μBar L ΔBar σ (K - 1) ≤
      (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * EBar := by
    linarith [hsplit, hrem_le]
  rw [epochTrackBoundDistHP_eq_mul_epochTrackBoundDist, mul_assoc]
  exact mul_le_mul_of_nonneg_left hdist_le (div_nonneg hc zero_le_two)

end HorizonAndDecayBounds

/-! ### Inductive Per-Epoch High-Probability Tracking and Time-to-Track Guarantees -/

section HighProbTimeToTrack

private lemma nonempty_of_isProb {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hu := measure_univ (μ := P)
  rw [Set.univ_eq_empty_iff.2 h, measure_empty] at hu
  exact zero_ne_one hu

private lemma pos_L_and_muBar_le_L
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {μ L γ : ℝ} {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y)) (hγ0 : 0 ≤ γ) :
    0 < L ∧ μ - γ ≤ L := by
  obtain ⟨ω₀⟩ := nonempty_of_isProb P
  exact ⟨(hf ω₀ 0 0).pos_L, by linarith [(hf ω₀ 0 0).mu_le_L]⟩

private lemma probReal_inter_ge_of_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {A₁ A₂ B : Set Ω} {δ₁ δ₂ : ℝ}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (h₁ : 1 - δ₁ ≤ P.real A₁) (h₂ : 1 - δ₂ ≤ P.real A₂)
    (hsub : A₁ ∩ A₂ ⊆ B) :
    1 - (δ₁ + δ₂) ≤ P.real B := by
  have hc₁ : P.real A₁ᶜ ≤ δ₁ := by
    have h := measureReal_compl (μ := P) hA₁
    rw [probReal_univ] at h
    linarith
  have hc₂ : P.real A₂ᶜ ≤ δ₂ := by
    have h := measureReal_compl (μ := P) hA₂
    rw [probReal_univ] at h
    linarith
  have hc_inter : P.real (A₁ ∩ A₂)ᶜ ≤ δ₁ + δ₂ := by
    rw [Set.compl_inter]
    exact (measureReal_union_le A₁ᶜ A₂ᶜ).trans (add_le_add hc₁ hc₂)
  have hinter : 1 - (δ₁ + δ₂) ≤ P.real (A₁ ∩ A₂) := by
    have h := measureReal_compl (μ := P) (hA₁.inter hA₂)
    rw [probReal_univ] at h
    linarith
  exact hinter.trans (measureReal_mono hsub)

private lemma one_le_log_exp_one_div {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    1 ≤ Real.log (Real.exp 1 / δ) := by
  have hle : Real.exp 1 ≤ Real.exp 1 / δ := by
    simpa only [div_one] using
      div_le_div_of_nonneg_left (Real.exp_pos 1).le hδ.1 hδ.2.le
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hle

private lemma log_exp_one_div_half_le_two_mul {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    Real.log (Real.exp 1 / (δ / 2)) ≤ 2 * Real.log (Real.exp 1 / δ) := by
  have hδ0 : 0 < δ := hδ.1
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2_lt_ed : 2 < Real.exp 1 / δ := by
    have he_lt : Real.exp 1 < Real.exp 1 / δ := by
      simpa only [div_one] using div_lt_div_of_pos_left (Real.exp_pos 1) hδ0 hδ.2
    exact h2_lt_e.trans he_lt
  have hsq : Real.exp 1 / (δ / 2) ≤ (Real.exp 1 / δ) ^ 2 := by
    have heq : Real.exp 1 / (δ / 2) = 2 * (Real.exp 1 / δ) := by ring
    rw [heq, sq]
    exact mul_le_mul_of_nonneg_right h2_lt_ed.le (div_pos (Real.exp_pos 1) hδ0).le
  calc Real.log (Real.exp 1 / (δ / 2))
      ≤ Real.log ((Real.exp 1 / δ) ^ 2) := Real.log_le_log (by positivity) hsq
    _ = 2 * Real.log (Real.exp 1 / δ) := by rw [Real.log_pow]; norm_num

private lemma prob_sub_eqPoint_epochStartDistHP_one_epoch
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ D : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_mds : IsMartingaleDifference z ℱ P)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hlow : IsLowDriftToNoiseDist (μ - γ) L ΔBar σ)
    (hrun : ∀ ω, IsEpochPSGRunDistHP (μ - γ) L ΔBar σ D r η (fun t ↦ g t ω) (fun t ↦ x t ω))
    {j : ℕ} (hj : j < epochCountDist (μ - γ) L ΔBar σ) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let μBar := μ - γ
    1 - δ ≤ P.real {ω |
      ‖x (epochStartDistHP μBar L ΔBar σ D (j + 1)) ω -
          xBar (epochStartDistHP μBar L ΔBar σ D (j + 1)) ω‖ ^ 2 ≤
        (1 - μBar * epochStepDist μBar L ΔBar σ j / 2) ^
            (epochLenDistHP μBar L ΔBar σ D j) *
          ‖x (epochStartDistHP μBar L ΔBar σ D j) ω -
            xBar (epochStartDistHP μBar L ΔBar σ D j) ω‖ ^ 2 +
        epochTrackBoundDistHP 288 μBar L ΔBar σ j * Real.log (Real.exp 1 / δ)} := by
  intro μBar
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hΔ : 0 < ΔBar := (hasSubgaussianDriftNoise_iff.1 hsubg).1
  have hσ : 0 < σ := (hasSubgaussianDriftNoise_iff.1 hsubg).2.1
  obtain ⟨ω₀⟩ := nonempty_of_isProb P
  obtain ⟨hL_pos, _⟩ := pos_L_and_muBar_le_L P hf hγ0
  have hbd := epochStepDist_bounds hμBar_pos hL_pos hΔ hσ hlow j
  have hη_pos : 0 < epochStepDist μBar L ΔBar σ j :=
    (Real.rpow_pos_of_pos (by positivity) _).trans hbd.1
  have hshift := high_prob_dist_tracking_shift
    (t₀ := epochStartDistHP μBar L ΔBar σ D j) (m := epochLenDistHP μBar L ΔBar σ D j)
    hf hr hγ0 hγμ hγ hxBar (fun ω ↦ (hrun ω).isPSGRun) hx_meas hxBar_meas hz_mds hz_eq hsubg
    hη_pos hbd.2.1
    (fun s hs ↦ (hrun ω₀).step_eq hj (Nat.le_add_right _ s) (by
      rw [epochStartDistHP_succ]; exact Nat.add_lt_add_left hs _)) hδ
  dsimp only at hshift
  rw [← epochStartDistHP_succ] at hshift
  refine hshift.trans (measureReal_mono fun ω hω ↦ ?_)
  change _ ≤ _ at hω ⊢
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / δ) :=
    le_trans zero_le_one (one_le_log_exp_one_div hδ)
  have hηStar_pos : 0 < (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hdrift_le : (ΔBar / (μBar * epochStepDist μBar L ΔBar σ j)) ^ 2 ≤
      (ΔBar / (μBar * (2 * ΔBar ^ 2 / (μBar * σ ^ 2)) ^ ((1 : ℝ) / 3))) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hΔ.le (mul_pos hμBar_pos hηStar_pos)
        (mul_le_mul_of_nonneg_left hbd.1.le hμBar_pos.le)) 2
  have hE_le : 288 * (epochStepDist μBar L ΔBar σ j * σ ^ 2 / μBar +
        (ΔBar / (μBar * epochStepDist μBar L ΔBar σ j)) ^ 2) ≤
      epochTrackBoundDistHP 288 μBar L ΔBar σ j := by
    rw [epochTrackBoundDistHP_def]; linarith
  exact hω.trans (add_le_add_right (mul_le_mul_of_nonneg_right hE_le hlog_nn) _)

/-- Inductive per-epoch high-probability squared-distance tracking bound: for every epoch boundary
`1 ≤ k ≤ epochCountDist` and confidence parameter `δ ∈ (0, 1)`,
`‖x (epochStartDistHP k) - xBar (epochStartDistHP k)‖^2 ≤ 3 * epochTrackBoundDistHP 288 ... (k - 1)
* log(e / δ)` holds with probability at least `1 - δ`. -/
theorem prob_sub_eqPoint_epochStartDistHP_sq_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ D : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hx_meas : ∀ t, StronglyMeasurable[ℱ t] (x t))
    (hxBar_meas : ∀ t, StronglyMeasurable[ℱ t] (xBar t))
    (hz_mds : IsMartingaleDifference z ℱ P)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hlow : IsLowDriftToNoiseDist (μ - γ) L ΔBar σ)
    (hD_pos : 0 < D) (hD0 : ∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ≤ D)
    (hrun : ∀ ω, IsEpochPSGRunDistHP (μ - γ) L ΔBar σ D r η (fun t ↦ g t ω) (fun t ↦ x t ω))
    {k : ℕ} (hk1 : 1 ≤ k) (hkK : k ≤ epochCountDist (μ - γ) L ΔBar σ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    let μBar := μ - γ
    1 - δ ≤ P.real {ω |
      ‖x (epochStartDistHP μBar L ΔBar σ D k) ω -
          xBar (epochStartDistHP μBar L ΔBar σ D k) ω‖ ^ 2 ≤
        3 * epochTrackBoundDistHP 288 μBar L ΔBar σ (k - 1) *
          Real.log (Real.exp 1 / δ)} := by
  set μBar := μ - γ
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hΔ : 0 < ΔBar := (hasSubgaussianDriftNoise_iff.1 hsubg).1
  have hσ : 0 < σ := (hasSubgaussianDriftNoise_iff.1 hsubg).2.1
  obtain ⟨hL_pos, hμL⟩ := pos_L_and_muBar_le_L P hf hγ0
  have hdSq_meas : ∀ t, Measurable (fun ω ↦ ‖x t ω - xBar t ω‖ ^ 2) := fun t ↦
    ((((hx_meas t).sub (hxBar_meas t)).mono (ℱ.le t)).norm.measurable).pow_const 2
  revert δ
  induction k, hk1 using Nat.le_induction with
  | base =>
      intro δ hδ
      have hK_pos : 0 < epochCountDist μBar L ΔBar σ :=
        Nat.lt_of_lt_of_le (by norm_num) (three_le_epochCountDist hμBar_pos hL_pos hΔ hσ hlow)
      have hs0 := prob_sub_eqPoint_epochStartDistHP_one_epoch hf hr hγ0 hγμ hγ hxBar
        hx_meas hxBar_meas hz_mds hz_eq hsubg hlow hrun hK_pos hδ
      simp only [Nat.zero_add, epochStartDistHP_zero, Nat.sub_self] at hs0 ⊢
      refine hs0.trans (measureReal_mono fun ω hω ↦ ?_)
      change _ ≤ _ at hω ⊢
      have h1_nn : 0 ≤ 1 - μBar * epochStepDist μBar L ΔBar σ 0 / 2 := by
        have hbd := (epochStepDist_bounds hμBar_pos hL_pos hΔ hσ hlow 0).2.1
        have h1 := mul_le_mul hμL hbd (by rw [epochStepDist_zero]; positivity) hL_pos.le
        rw [show L * (1 / (2 * L)) = 1 / 2 by field_simp [hL_pos.ne']] at h1
        linarith
      have hpow_le := mul_le_mul_of_nonneg_left (hD0 ω)
        (pow_nonneg h1_nn (epochLenDistHP μBar L ΔBar σ D 0))
      have hinit := epoch_zero_hp_init_le (c := 288) (ΔBar := ΔBar)
        (by norm_num) hμBar_pos hL_pos hμL hσ hD_pos
      have hE0_nn : 0 ≤ epochTrackBoundDistHP 288 μBar L ΔBar σ 0 := by
        rw [epochTrackBoundDistHP_def, epochStepDist_zero]; positivity
      have h2E0_log : 2 * epochTrackBoundDistHP 288 μBar L ΔBar σ 0 ≤
          2 * epochTrackBoundDistHP 288 μBar L ΔBar σ 0 * Real.log (Real.exp 1 / δ) :=
        le_mul_of_one_le_right (by positivity) (one_le_log_exp_one_div hδ)
      linarith [hω, hpow_le, hinit, h2E0_log]
  | succ k hk ih =>
      intro δ hδ
      have hδ2 : δ / 2 ∈ Set.Ioo 0 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
      have hP1 := ih (Nat.le_of_succ_le hkK) hδ2
      have hP2 := prob_sub_eqPoint_epochStartDistHP_one_epoch hf hr hγ0 hγμ hγ hxBar
        hx_meas hxBar_meas hz_mds hz_eq hsubg hlow hrun hkK hδ2
      set tk := epochStartDistHP μBar L ΔBar σ D k
      set tk1 := epochStartDistHP μBar L ΔBar σ D (k + 1)
      have hA1_meas : MeasurableSet {ω | ‖x tk ω - xBar tk ω‖ ^ 2 ≤
          3 * epochTrackBoundDistHP 288 μBar L ΔBar σ (k - 1) *
            Real.log (Real.exp 1 / (δ / 2))} :=
        measurableSet_le (hdSq_meas tk) measurable_const
      have hA2_meas : MeasurableSet {ω | ‖x tk1 ω - xBar tk1 ω‖ ^ 2 ≤
          (1 - μBar * epochStepDist μBar L ΔBar σ k / 2) ^ (epochLenDistHP μBar L ΔBar σ D k) *
              ‖x tk ω - xBar tk ω‖ ^ 2 +
            epochTrackBoundDistHP 288 μBar L ΔBar σ k * Real.log (Real.exp 1 / (δ / 2))} :=
        measurableSet_le (hdSq_meas tk1)
          ((measurable_const.mul (hdSq_meas tk)).add measurable_const)
      have hunion := probReal_inter_ge_of_ge hA1_meas hA2_meas hP1 hP2
        (B := {ω | ‖x tk1 ω - xBar tk1 ω‖ ^ 2 ≤
          3 * epochTrackBoundDistHP 288 μBar L ΔBar σ k * Real.log (Real.exp 1 / δ)}) ?_
      · simpa only [Nat.add_sub_cancel, add_halves] using hunion
      · intro ω ⟨hω1, hω2⟩
        change _ ≤ _ at hω1 hω2 ⊢
        have hdec := epoch_succ_hp_decay_le (D := D) hμBar_pos hL_pos hμL hΔ hσ hlow k hk
        have hlog2_nn : 0 ≤ Real.log (Real.exp 1 / (δ / 2)) :=
          le_trans zero_le_one (one_le_log_exp_one_div hδ2)
        have hprev := epochTrackBoundDistHP_prev_le (c := 288) (L := L) (by norm_num)
          hμBar_pos hΔ hσ (k - 1)
        rw [show (k - 1) + 1 = k by omega] at hprev
        have hEk_nn : 0 ≤ epochTrackBoundDistHP 288 μBar L ΔBar σ k := by
          rw [epochTrackBoundDistHP_def]
          have hη_pos : 0 < epochStepDist μBar L ΔBar σ k :=
            (Real.rpow_pos_of_pos (by positivity) _).trans
              (epochStepDist_bounds hμBar_pos hL_pos hΔ hσ hlow k).1
          positivity
        have hstep1 :
            (1 - μBar * epochStepDist μBar L ΔBar σ k / 2) ^ (epochLenDistHP μBar L ΔBar σ D k) *
              ‖x tk ω - xBar tk ω‖ ^ 2 ≤
            (1 / 12) * (3 * epochTrackBoundDistHP 288 μBar L ΔBar σ (k - 1) *
              Real.log (Real.exp 1 / (δ / 2))) :=
          (mul_le_mul_of_nonneg_right hdec (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hω1 (by norm_num))
        have hstep2 : (1 / 12) * (3 * epochTrackBoundDistHP 288 μBar L ΔBar σ (k - 1) *
              Real.log (Real.exp 1 / (δ / 2))) ≤
            (1 / 2) * epochTrackBoundDistHP 288 μBar L ΔBar σ k *
              Real.log (Real.exp 1 / (δ / 2)) := by
          linarith [mul_le_mul_of_nonneg_right hprev hlog2_nn]
        have hlog_dbl := mul_le_mul_of_nonneg_left
          (log_exp_one_div_half_le_two_mul hδ)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hEk_nn)
        linarith [hω2, hstep1, hstep2, hlog_dbl]

/-- **Time to track with high probability**: in the low drift-to-noise regime
`ΔBar / σ < √(μBar / (16 * L^3))` under `HasSubgaussianDriftNoise` with positive initial
squared-distance bound `D ≥ ‖x 0 - xBar 0‖^2`, running decision-dependent proximal stochastic
gradient along the geometric step-decay epoch schedule achieves horizon
`T = totalHorizonDistHP μBar L ΔBar σ D ≤ 49 * ((L / μBar) * max(log(μBar * L * D / σ^2), 0) +
σ^2 / (μBar^2 * EBar))` and ensures that for every `δ ∈ (0, 1)`,
`‖x T - xBar T‖^2 ≤ 432 * (1 + 54^(1/3)) * EBar * log(e / δ)` holds with probability at least
`1 - δ`. -/
theorem time_to_track_high_prob
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ D : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hlow : IsLowDriftToNoiseDist (μ - γ) L ΔBar σ)
    (hD_pos : 0 < D) (hD0 : ∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ≤ D)
    (hrun : ∀ ω, IsEpochPSGRunDistHP (μ - γ) L ΔBar σ D r η (fun t ↦ g t ω) (fun t ↦ x t ω)) :
    let μBar := μ - γ
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    let T := totalHorizonDistHP μBar L ΔBar σ D
    (T : ℝ) ≤
        49 * ((L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar)) ∧
      (L / μBar) * max (Real.log (μBar * L * D / σ ^ 2)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) ≤
        (L / μBar) * max (Real.log (D / EBar)) 0 + σ ^ 2 / (μBar ^ 2 * EBar) ∧
      ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
        1 - δ ≤ P.real {ω | ‖x T ω - xBar T ω‖ ^ 2 ≤
          432 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * EBar * Real.log (Real.exp 1 / δ)} := by
  intro μBar EBar T
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hΔ : 0 < ΔBar := (hasSubgaussianDriftNoise_iff.1 hsubg).1
  have hσ : 0 < σ := (hasSubgaussianDriftNoise_iff.1 hsubg).2.1
  obtain ⟨hL_pos, hμL⟩ := pos_L_and_muBar_le_L P hf hγ0
  obtain ⟨hT1, hT2⟩ := totalHorizonDistHP_le hμBar_pos hL_pos hμL hΔ hσ hD_pos hlow
  have hK1 : 1 ≤ epochCountDist μBar L ΔBar σ :=
    le_trans (by norm_num) (three_le_epochCountDist hμBar_pos hL_pos hΔ hσ hlow)
  have hlast := epochTrackBoundDistHP_last_le (c := 288) (by norm_num)
    hμBar_pos hL_pos hΔ hσ hlow
  refine ⟨hT1, hT2, fun {δ} hδ ↦ ?_⟩
  have htrack := prob_sub_eqPoint_epochStartDistHP_sq_le hf hr hγ0 hγμ hγ hxBar
    hsf.stronglyMeasurable_x hsf.stronglyMeasurable_xBar hsf.isMartingaleDifference
    hz_eq hsubg hlow hD_pos hD0 hrun hK1 le_rfl hδ
  dsimp only [T]
  rw [totalHorizonDistHP_def]
  refine htrack.trans (measureReal_mono fun ω hω ↦ ?_)
  change _ ≤ _ at hω ⊢
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / δ) :=
    le_trans zero_le_one (one_le_log_exp_one_div hδ)
  have hcoef : 3 * epochTrackBoundDistHP 288 μBar L ΔBar σ
        (epochCountDist μBar L ΔBar σ - 1) ≤
      432 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * EBar := by
    linarith [hlast]
  exact hω.trans (mul_le_mul_of_nonneg_right hcoef hlog_nn)

private lemma mul_mul_asympDistError_lt_sigma_sq {μBar L ΔBar σ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    μBar * L * asympDistError μBar L ΔBar σ < σ ^ 2 := by
  rw [asympDistError_of_isLowDriftToNoiseDist hμBar hL hΔ hσ hlow]
  set EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
  have hE_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  have hE_cube : EBar ^ 3 = (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2 := by
    simp only [EBar]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlt := (isLowDriftToNoiseDist_iff_rpow_lt hμBar hL hΔ hσ).1 hlow
  have hlt3 : 2 * ΔBar ^ 2 / (μBar * σ ^ 2) < 1 / (8 * L ^ 3) := by
    have hp := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
    rw [rpow_one_third_cube (by positivity)] at hp
    rwa [show (1 / (2 * L)) ^ 3 = 1 / (8 * L ^ 3) by ring] at hp
  have h16 : 16 * L ^ 3 * ΔBar ^ 2 < σ ^ 2 * μBar := by
    have hdiv : 2 * ΔBar ^ 2 < μBar * σ ^ 2 / (8 * L ^ 3) := by
      rwa [div_lt_iff₀ (mul_pos hμBar (sq_pos_of_pos hσ)), div_mul_eq_mul_div, one_mul] at hlt3
    have hm := mul_lt_mul_of_pos_right hdiv (by positivity : 0 < 8 * L ^ 3)
    have heq : μBar * σ ^ 2 / (8 * L ^ 3) * (8 * L ^ 3) = σ ^ 2 * μBar := by
      field_simp [hL.ne']
    linarith
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).1
  rw [mul_pow, mul_pow, mul_pow, rpow_one_third_cube (by norm_num), hE_cube]
  have hmul : μBar ^ 3 * L ^ 3 * ((27 / 4 : ℝ) * (ΔBar * σ ^ 2 / μBar ^ 2) ^ 2) =
      (27 / 4 : ℝ) * L ^ 3 * ΔBar ^ 2 * σ ^ 4 / μBar := by
    field_simp [hμBar.ne']
  rw [hmul, div_lt_iff₀ hμBar]
  have hm := mul_lt_mul_of_pos_right h16 (by positivity : 0 < (27 / 64 : ℝ) * σ ^ 4)
  have hnn : 0 ≤ σ ^ 6 * μBar := by positivity
  linarith

private lemma totalHorizonDistHP_max_EBar_le_asympDistError {μBar L ΔBar σ D₀ : ℝ}
    (hμBar : 0 < μBar) (hL : 0 < L) (hμL : μBar ≤ L) (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hD₀ : 0 ≤ D₀) (hlow : IsLowDriftToNoiseDist μBar L ΔBar σ) :
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    let Err := asympDistError μBar L ΔBar σ
    (totalHorizonDistHP μBar L ΔBar σ (max D₀ EBar) : ℝ) ≤
      98 * ((L / μBar) * max (Real.log (D₀ / Err)) 0 + σ ^ 2 / (μBar ^ 2 * Err)) := by
  intro EBar Err
  have hE_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  have hD_pos : 0 < max D₀ EBar := lt_of_lt_of_le hE_pos (le_max_right _ _)
  obtain ⟨hT1, _⟩ := totalHorizonDistHP_le hμBar hL hμL hΔ hσ hD_pos hlow
  have herr_bds := asympDistError_bounds_of_isLowDriftToNoiseDist hμBar hL hΔ hσ hlow
  dsimp only at herr_bds
  have herr_pos : 0 < Err := hE_pos.trans_le herr_bds.1
  have hlog_le : max (Real.log (μBar * L * max D₀ EBar / σ ^ 2)) 0 ≤
      max (Real.log (D₀ / Err)) 0 := by
    rcases le_or_gt D₀ EBar with hle | hgt
    · rw [max_eq_right hle]
      have h1 : μBar * L * EBar / σ ^ 2 ≤ 1 := by
        have hm := mul_mul_div_le_div_asymp hμBar hL hΔ hσ hE_pos.le hlow
        dsimp only at hm
        rwa [div_self hE_pos.ne'] at hm
      rw [max_eq_right (Real.log_nonpos (by positivity) h1)]
      exact le_max_right _ _
    · rw [max_eq_left hgt.le]
      have hD₀_pos : 0 < D₀ := hE_pos.trans hgt
      have hlt_sig := mul_mul_asympDistError_lt_sigma_sq hμBar hL hΔ hσ hlow
      have hratio : μBar * L * D₀ / σ ^ 2 ≤ D₀ / Err := by
        have hinv : μBar * L / σ ^ 2 ≤ 1 / Err := by
          rw [div_le_div_iff₀ (sq_pos_of_pos hσ) herr_pos, one_mul]
          exact hlt_sig.le
        simpa only [div_eq_mul_inv, one_mul, mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_right hinv hD₀
      exact max_le_max (Real.log_le_log (by positivity) hratio) le_rfl
  have hsig_le : σ ^ 2 / (μBar ^ 2 * EBar) ≤ 2 * (σ ^ 2 / (μBar ^ 2 * Err)) := by
    have hdiv : 1 / EBar ≤ 2 / Err := by
      rw [div_le_div_iff₀ hE_pos herr_pos]
      linarith [herr_bds.2]
    have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ σ ^ 2 / μBar ^ 2)
    linarith [show σ ^ 2 / μBar ^ 2 * (1 / EBar) = σ ^ 2 / (μBar ^ 2 * EBar) by ring,
      show σ ^ 2 / μBar ^ 2 * (2 / Err) = 2 * (σ ^ 2 / (μBar ^ 2 * Err)) by ring]
  have hL_nn : 0 ≤ (L / μBar) * max (Real.log (D₀ / Err)) 0 :=
    mul_nonneg (by positivity) (le_max_right _ _)
  have hlm := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ L / μBar)
  have hsig_nn : 0 ≤ σ ^ 2 / (μBar ^ 2 * Err) := by positivity
  linarith [hT1, hlm, hsig_le]

/-- High-probability time-to-track guarantee along the canonical intrinsic initial-distance bound
`D = max (∫ ω, ‖x 0 ω - xBar 0 ω‖^2 ∂P) EBar`, stated directly in terms of the minimal asymptotic
error `asympDistError (μ - γ) L ΔBar σ` without any external bound parameter `D`. -/
theorem dist_schedule_high_prob_dec_of_epochRun
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r : ℕ → H → EReal} {η : ℕ → ℝ} {x g xBar z : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hsf : IsStochasticFramework P ℱ x xBar z)
    (hz_eq : ∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω)
    (hsubg : HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ)
    (hlow : IsLowDriftToNoiseDist (μ - γ) L ΔBar σ)
    (hrun : ∀ ω, IsEpochPSGRunDistHP (μ - γ) L ΔBar σ
      (max (∫ ω', ‖x 0 ω' - xBar 0 ω'‖ ^ 2 ∂P)
        ((ΔBar * σ ^ 2 / (μ - γ) ^ 2) ^ ((2 : ℝ) / 3)))
      r η (fun t ↦ g t ω) (fun t ↦ x t ω)) :
    let μBar := μ - γ
    let EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
    let Err := asympDistError μBar L ΔBar σ
    let T := totalHorizonDistHP μBar L ΔBar σ (max (∫ ω', ‖x 0 ω' - xBar 0 ω'‖ ^ 2 ∂P) EBar)
    (∀ ω, (T : ℝ) ≤
      98 * ((L / μBar) * max (Real.log (‖x 0 ω - xBar 0 ω‖ ^ 2 / Err)) 0 +
        σ ^ 2 / (μBar ^ 2 * Err))) ∧
    ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
      1 - δ ≤ P.real {ω | ‖x T ω - xBar T ω‖ ^ 2 ≤
        432 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * Err * Real.log (Real.exp 1 / δ)} := by
  intro μBar EBar Err T
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  have hΔ : 0 < ΔBar := (hasSubgaussianDriftNoise_iff.1 hsubg).1
  have hσ : 0 < σ := (hasSubgaussianDriftNoise_iff.1 hsubg).2.1
  obtain ⟨hL_pos, hμL⟩ := pos_L_and_muBar_le_L P hf hγ0
  have hE_pos : 0 < EBar := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨c₁, hc₁⟩ := stronglyMeasurable_bot_iff.1
    (by have h := hsf.stronglyMeasurable_x 0; rwa [hsf.filtration_zero] at h)
  obtain ⟨c₂, hc₂⟩ := stronglyMeasurable_bot_iff.1
    (by have h := hsf.stronglyMeasurable_xBar 0; rwa [hsf.filtration_zero] at h)
  have hd0_eq : ∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 = ‖c₁ - c₂‖ ^ 2 := fun ω ↦ by simp [hc₁, hc₂]
  have hint_eq : ∫ ω', ‖x 0 ω' - xBar 0 ω'‖ ^ 2 ∂P = ‖c₁ - c₂‖ ^ 2 := by
    simp_rw [hd0_eq]; rw [integral_const, probReal_univ, one_smul]
  set D := max (∫ ω', ‖x 0 ω' - xBar 0 ω'‖ ^ 2 ∂P) EBar
  have hD_pos : 0 < D := lt_of_lt_of_le hE_pos (le_max_right _ _)
  have hD0 : ∀ ω, ‖x 0 ω - xBar 0 ω‖ ^ 2 ≤ D := fun ω ↦ by
    rw [hd0_eq ω, ← hint_eq]; exact le_max_left _ _
  obtain ⟨_, _, hprob⟩ := time_to_track_high_prob hf hr hγ0 hγμ hγ hxBar hsf hz_eq hsubg
    hlow hD_pos hD0 hrun
  have herr_bds := asympDistError_bounds_of_isLowDriftToNoiseDist hμBar_pos hL_pos hΔ hσ hlow
  refine ⟨fun ω ↦ ?_, fun {δ} hδ ↦ ?_⟩
  · dsimp only [T]
    rw [hint_eq, ← hd0_eq ω]
    exact totalHorizonDistHP_max_EBar_le_asympDistError hμBar_pos hL_pos hμL hΔ hσ
      (sq_nonneg _) hlow
  · refine (hprob hδ).trans (measureReal_mono fun ω hω ↦ ?_)
    change _ ≤ _ at hω ⊢
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / δ) :=
      le_trans zero_le_one (one_le_log_exp_one_div hδ)
    have hcoef : 432 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * EBar ≤
        432 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * Err :=
      mul_le_mul_of_nonneg_left herr_bds.1 (by positivity)
    exact hω.trans (mul_le_mul_of_nonneg_right hcoef hlog_nn)

/-- **Time to track with high probability (schedule existence form)**: in the low drift-to-noise
regime `ΔBar / σ < √(μBar / (16 * L^3))`, there exist an explicit learning-rate schedule
`η : ℕ → ℝ` (`0 < η t ≤ 1 / (2 * L)`) and time horizon `T : ℕ` independent of the confidence
level `δ` such that `T ≤ 98 * ((L / μBar) * max(log(‖x₀ - xBar 0‖^2 / Err), 0) +
σ^2 / (μBar^2 * Err))` and every decision-dependent proximal stochastic gradient trajectory
starting at `x₀` under `IsStochasticFramework` and `HasSubgaussianDriftNoise` satisfies
`‖x T - xBar T‖^2 ≤ 432 * (1 + 54^(1/3)) * Err * log(e / δ)` with probability at least `1 - δ`
for all `δ ∈ (0, 1)`, where `Err = asympDistError (μ - γ) L ΔBar σ`. -/
theorem dist_schedule_high_prob_dec
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {μ L γ ΔBar σ : ℝ}
    {f : Ω → ℕ → H → H → ℝ} {gradf : Ω → ℕ → H → H → H}
    {r : ℕ → H → EReal} {x₀ : Ω → H} {xBar : ℕ → Ω → H}
    (hf : ∀ ω t y, IsSmoothStronglyConvex μ L (f ω t y) (gradf ω t y))
    (hr : ∀ t, InGamma0 (r t)) (hγ0 : 0 ≤ γ) (hγμ : γ < μ)
    (hγ : ∀ ω t x' y u, ‖gradf ω t x' u - gradf ω t y u‖ ≤ γ * ‖x' - y‖)
    (hxBar : ∀ t ω, xBar t ω = eqPoint (f ω t) (r t))
    (hℱ0 : ℱ 0 = ⊥) (hx0_meas : StronglyMeasurable[ℱ 0] x₀)
    (hxBar0_meas : StronglyMeasurable[ℱ 0] (xBar 0))
    (hΔ : 0 < ΔBar) (hσ : 0 < σ)
    (hlow : IsLowDriftToNoiseDist (μ - γ) L ΔBar σ) :
    let μBar := μ - γ
    let Err := asympDistError μBar L ΔBar σ
    ∃ (η : ℕ → ℝ) (T : ℕ),
      (∀ t, 0 < η t ∧ η t ≤ 1 / (2 * L)) ∧
      (∀ ω, (T : ℝ) ≤
        98 * ((L / μBar) * max (Real.log (‖x₀ ω - xBar 0 ω‖ ^ 2 / Err)) 0 +
          σ ^ 2 / (μBar ^ 2 * Err))) ∧
      ∀ {x g z : ℕ → Ω → H},
        (∀ ω, x 0 ω = x₀ ω) →
        (∀ ω, IsPSGRun r η (fun t ↦ g t ω) (fun t ↦ x t ω)) →
        IsStochasticFramework P ℱ x xBar z →
        (∀ t ω, z t ω = gradf ω t (x t ω) (x t ω) - g t ω) →
        HasSubgaussianDriftNoise P ℱ xBar z ΔBar σ →
        ∀ {δ : ℝ}, δ ∈ Set.Ioo 0 1 →
          1 - δ ≤ P.real {ω | ‖x T ω - xBar T ω‖ ^ 2 ≤
            432 * (1 + (54 : ℝ) ^ ((1 : ℝ) / 3)) * Err * Real.log (Real.exp 1 / δ)} := by
  intro μBar Err
  have hμBar_pos : 0 < μBar := sub_pos.2 hγμ
  obtain ⟨hL_pos, hμL⟩ := pos_L_and_muBar_le_L P hf hγ0
  set EBar := (ΔBar * σ ^ 2 / μBar ^ 2) ^ ((2 : ℝ) / 3)
  set D := max (∫ ω', ‖x₀ ω' - xBar 0 ω'‖ ^ 2 ∂P) EBar
  refine ⟨epochScheduleDistHP μBar L ΔBar σ D, totalHorizonDistHP μBar L ΔBar σ D,
    fun t ↦ ⟨epochScheduleDistHP_pos hμBar_pos hL_pos hΔ hσ hlow t,
      epochScheduleDistHP_le hμBar_pos hL_pos hΔ hσ hlow t⟩,
    fun ω ↦ ?_, fun {x g z} hx0 hrun hsf hz_eq hsubg {δ} hδ ↦ ?_⟩
  · obtain ⟨c₁, hc₁⟩ := stronglyMeasurable_bot_iff.1 (by rwa [hℱ0] at hx0_meas)
    obtain ⟨c₂, hc₂⟩ := stronglyMeasurable_bot_iff.1 (by rwa [hℱ0] at hxBar0_meas)
    have hd0_eq : ∀ ω', ‖x₀ ω' - xBar 0 ω'‖ ^ 2 = ‖c₁ - c₂‖ ^ 2 := fun ω' ↦ by simp [hc₁, hc₂]
    have hint_eq : ∫ ω', ‖x₀ ω' - xBar 0 ω'‖ ^ 2 ∂P = ‖c₁ - c₂‖ ^ 2 := by
      simp_rw [hd0_eq]; rw [integral_const, probReal_univ, one_smul]
    dsimp only [D]
    rw [hint_eq, ← hd0_eq ω]
    exact totalHorizonDistHP_max_EBar_le_asympDistError hμBar_pos hL_pos hμL hΔ hσ
      (sq_nonneg _) hlow
  · have hD_eq : D = max (∫ ω', ‖x 0 ω' - xBar 0 ω'‖ ^ 2 ∂P) EBar := by
      dsimp only [D]
      congr 2
      ext ω'
      rw [hx0 ω']
    have hepoch : ∀ ω', IsEpochPSGRunDistHP μBar L ΔBar σ
        (max (∫ ω'', ‖x 0 ω'' - xBar 0 ω''‖ ^ 2 ∂P) EBar) r
        (epochScheduleDistHP μBar L ΔBar σ D) (fun t ↦ g t ω') (fun t ↦ x t ω') := by
      intro ω'
      rw [← hD_eq]
      exact (hrun ω').isEpochPSGRunDistHP
    have hres := (dist_schedule_high_prob_dec_of_epochRun hf hr hγ0 hγμ hγ hxBar hsf hz_eq hsubg
      hlow hepoch).2 hδ
    rwa [← hD_eq] at hres

end HighProbTimeToTrack

end Papers.arxiv_2108_07356

end
