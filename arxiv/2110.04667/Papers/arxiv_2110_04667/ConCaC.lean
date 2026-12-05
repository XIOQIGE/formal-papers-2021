module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivam Bajaj, Eric Torng, Shaunak D.
   Bopardikar, Alexander Von Moll, Isaac Weintraub, Eloy Garcia, David W. Casbeer, "Competitive
   Perimeter Defense of Conical Environments", arXiv:2110.04667,
   https://arxiv.org/abs/2110.04667. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04667.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conical Compare and Capture Algorithm (Section 4.2)

This module formalizes Section 4.2 (Algorithm `algo:CaC`, Lemma `lem:CaC_finite_compt_condtn`,
and Theorem `thm:CaC`, `main.tex:374-435`) of *Competitive Perimeter Defense of Conical
Environments* (`arXiv:2110.04667`).

## Main definitions

* `Papers.arxiv_2110_04667.conCaCMaxSpeed`, `Papers.arxiv_2110_04667.conCaCMinRadius`,
  `Papers.arxiv_2110_04667.conCaCMaxRadius`: the ConCaC speed threshold and feasible radius
  interval from eq. (2) (`main.tex:415-419`).
* `Papers.arxiv_2110_04667.conCaCStartTime`, `Papers.arxiv_2110_04667.conCaCEpochStart`:
  initial wait time `1 - min 1 (x_C + r + 2 θ v x_C)` and epoch boundaries `t_k = t_1 + k · 2θx_C`.
* `Papers.arxiv_2110_04667.inConCaCRightRegion`, `Papers.arxiv_2110_04667.inConCaCLeftRegion`:
  the active-band regions `S_right^k` and `S_left^k` (`main.tex:377`).
* `Papers.arxiv_2110_04667.conCaCTrajectory`, `Papers.arxiv_2110_04667.conCaCAlg`:
  the causal Conical Compare-and-Capture trajectory and online algorithm (`algo:CaC`).

## Main results

* `Papers.arxiv_2110_04667.conCaC_interval_nonempty_iff`: equivalence between eq. (2) and
  non-emptiness of `[conCaCMinRadius P, conCaCMaxRadius P]` with `1 - 2 θ v > 0`.
* `Papers.arxiv_2110_04667.conCaC_beyond_not_lost`,
  `Papers.arxiv_2110_04667.conCaC_beyond_in_next_epoch_of_within_step`,
  `Papers.arxiv_2110_04667.conCaC_beyond_eventually_in_set`: sharp repaired forms of Lemma
  `lem:CaC_finite_compt_condtn` (`main.tex:406-411`), paired with counterexamples to the
  unqualified single-epoch and `2θ - β` phrasing (`conCaC_lemma_counterexample_far_above`,
  `conCaC_lemma_counterexample_neg_angle`).
* `Papers.arxiv_2110_04667.conCaC_two_competitive` (Theorem `thm:CaC`, `main.tex:413-435`):
  ConCaC is `2`-competitive for every feasible `x_C`, with corollaries
  `conCaC_competitiveRatio_le_two` and `conCaC_problemCompetitiveRatio_le_two`.
-/

public section

namespace Papers.arxiv_2110_04667

open scoped ENNReal

/-! ### ConCaC parameters and interval characterization -/

/-- Speed threshold `min (r / (θ (ρ + r))) ((1 - ρ) / (θ (2 - 3r + ρ)))` from Theorem `thm:CaC`,
eq. (2) (`main.tex:415-416`). -/
noncomputable def conCaCMaxSpeed (P : ProblemInstance) : ℝ :=
  min (P.r / (P.theta * (P.rho + P.r))) ((1 - P.rho) / (P.theta * (2 - 3 * P.r + P.rho)))

/-- Lower endpoint `(ρ - r) / (1 - 2 θ v)` of the feasible ConCaC radius interval. -/
noncomputable def conCaCMinRadius (P : ProblemInstance) : ℝ :=
  (P.rho - P.r) / (1 - 2 * P.theta * P.v)

/-- Upper endpoint `min (ρ + r) ((1 - r) / (1 + v θ))` of the feasible ConCaC radius interval. -/
noncomputable def conCaCMaxRadius (P : ProblemInstance) : ℝ :=
  min (P.rho + P.r) ((1 - P.r) / (1 + P.v * P.theta))

/-- Eq. (2) holds iff `1 - 2 θ v > 0` and `[conCaCMinRadius P, conCaCMaxRadius P]` is non-empty. -/
theorem conCaC_interval_nonempty_iff (P : ProblemInstance) :
    P.v ≤ conCaCMaxSpeed P ↔
      0 < 1 - 2 * P.theta * P.v ∧ conCaCMinRadius P ≤ conCaCMaxRadius P := by
  have hθ : 0 < P.theta := P.theta_pos
  have hρr : 0 < P.rho + P.r := by linarith [P.rho_pos, P.r_pos]
  have hden2_pos : 0 < 2 - 3 * P.r + P.rho := by linarith [P.r_lt_rho, P.rho_lt_one]
  have hd1 : 0 < P.theta * (P.rho + P.r) := mul_pos hθ hρr
  have hd2 : 0 < P.theta * (2 - 3 * P.r + P.rho) := mul_pos hθ hden2_pos
  have hv0 : 0 < P.v := P.v_pos
  have h1vθ : 0 < 1 + P.v * P.theta := by positivity
  constructor
  · intro hv
    simp only [conCaCMaxSpeed, le_min_iff] at hv
    rcases hv with ⟨hv1, hv2⟩
    have hm1 : P.v * (P.theta * (P.rho + P.r)) ≤ P.r := (le_div_iff₀ hd1).mp hv1
    have hm2 : P.v * (P.theta * (2 - 3 * P.r + P.rho)) ≤ 1 - P.rho := (le_div_iff₀ hd2).mp hv2
    have hden : 0 < 1 - 2 * P.theta * P.v := by
      have hlt : 2 * P.r < P.rho + P.r := by linarith [P.r_lt_rho]
      nlinarith
    refine ⟨hden, ?_⟩
    simp only [conCaCMaxRadius, le_min_iff, conCaCMinRadius]
    constructor
    · rw [div_le_iff₀ hden]
      nlinarith
    · rw [div_le_div_iff₀ hden h1vθ]
      nlinarith
  · rintro ⟨hden, hle⟩
    simp only [conCaCMaxRadius, le_min_iff, conCaCMinRadius] at hle
    rcases hle with ⟨hle1, hle2⟩
    rw [div_le_iff₀ hden] at hle1
    rw [div_le_div_iff₀ hden h1vθ] at hle2
    simp only [conCaCMaxSpeed, le_min_iff]
    constructor
    · rw [le_div_iff₀ hd1]
      nlinarith
    · rw [le_div_iff₀ hd2]
      nlinarith

/-- Key geometric bounds for any radius `xC` in `[conCaCMinRadius P, conCaCMaxRadius P]` under
`v ≤ conCaCMaxSpeed P`. -/
theorem conCaC_radius_props (P : ProblemInstance) (hv : P.v ≤ conCaCMaxSpeed P) {xC : ℝ}
    (hxL : conCaCMinRadius P ≤ xC) (hxU : xC ≤ conCaCMaxRadius P) :
    0 < xC ∧ xC ≤ 1 ∧ xC ≤ P.rho + P.r ∧
      xC + P.r + P.v * P.theta * xC ≤ 1 ∧ 2 * P.theta * P.v * xC ≤ xC + P.r - P.rho := by
  have hden : 0 < 1 - 2 * P.theta * P.v := ((conCaC_interval_nonempty_iff P).mp hv).1
  have hmin_pos : 0 < conCaCMinRadius P := div_pos (sub_pos.mpr P.r_lt_rho) hden
  have hx0 : 0 < xC := lt_of_lt_of_le hmin_pos hxL
  have hx_ρr : xC ≤ P.rho + P.r := le_trans hxU (min_le_left _ _)
  have hx_up : xC ≤ (1 - P.r) / (1 + P.v * P.theta) := le_trans hxU (min_le_right _ _)
  have hv0 : 0 < P.v := P.v_pos
  have hθ0 : 0 < P.theta := P.theta_pos
  have hv0 : 0 < P.v := P.v_pos
  have h1vθ : 0 < 1 + P.v * P.theta := by positivity
  have hband : xC + P.r + P.v * P.theta * xC ≤ 1 := by
    have := (le_div_iff₀ h1vθ).mp hx_up
    linarith
  have hx1 : xC ≤ 1 := by
    have : 0 ≤ P.v * P.theta * xC := by positivity
    linarith [P.r_pos]
  have hper : 2 * P.theta * P.v * xC ≤ xC + P.r - P.rho := by
    have := (div_le_iff₀ hden).mp hxL
    nlinarith
  exact ⟨hx0, hx1, hx_ρr, hband, hper⟩

/-! ### Active regions and Lemma `lem:CaC_finite_compt_condtn` -/

/-- Initial wait time `1 - min 1 (x_C + r + 2 θ v x_C)` from Algorithm `algo:CaC`
(`main.tex:383, 403`). -/
noncomputable def conCaCStartTime (P : ProblemInstance) (xC : ℝ) : ℝ :=
  1 - min 1 (xC + P.r + 2 * P.theta * P.v * xC)

theorem conCaCStartTime_nonneg (P : ProblemInstance) (xC : ℝ) : 0 ≤ conCaCStartTime P xC := by
  unfold conCaCStartTime
  linarith [min_le_left 1 (xC + P.r + 2 * P.theta * P.v * xC)]

/-- Start time `t_k = t_1 + k · (2 θ x_C)` of 0-indexed ConCaC epoch `k` (epoch `k + 1` in
`main.tex:384`). -/
noncomputable def conCaCEpochStart (P : ProblemInstance) (xC : ℝ) (k : ℕ) : ℝ :=
  conCaCStartTime P xC + (k : ℝ) * (2 * P.theta * xC)

/-- Membership of a polar point `(y, β)` in the right active region `S_right` (`main.tex:377`). -/
def inConCaCRightRegion (P : ProblemInstance) (xC y β : ℝ) : Prop :=
  0 ≤ β ∧ β ≤ P.theta ∧
    P.rho + β * xC * P.v < y ∧ y ≤ min 1 (xC + P.r + (2 * P.theta - β) * P.v * xC)

/-- Membership of a polar point `(y, β)` in the left active region `S_left` (`main.tex:377`). -/
def inConCaCLeftRegion (P : ProblemInstance) (xC y β : ℝ) : Prop :=
  -P.theta ≤ β ∧ β < 0 ∧
    P.rho - β * xC * P.v < y ∧ y ≤ min 1 (xC + P.r + (2 * P.theta + β) * P.v * xC)

/-- Sharp repair of Lemma `lem:CaC_finite_compt_condtn`, Part 1 (`main.tex:406-411`):
any intruder at `(y_k, β)` beyond `x_C + r + (2θ - |β|) v x_C` at epoch `k` is not lost at the
start of epoch `k + 1` (in fact `y_{k+1} > ρ + |β| v x_C`) whenever `v ≤ (x_C + r - ρ) / (2θ x_C)`.
-/
theorem conCaC_beyond_not_lost (P : ProblemInstance) {xC y β : ℝ}
    (hx0 : 0 < xC) (hβl : -P.theta ≤ β) (hβu : β ≤ P.theta)
    (hv : P.v ≤ (xC + P.r - P.rho) / (2 * P.theta * xC))
    (hy : xC + P.r + (2 * P.theta - |β|) * P.v * xC < y) :
    P.rho + |β| * xC * P.v < y - 2 * P.theta * P.v * xC := by
  have hθ0 : 0 < P.theta := P.theta_pos
  have hv0 : 0 < P.v := P.v_pos
  have h2θx : 0 < 2 * P.theta * xC := by positivity
  have hper : 2 * P.theta * P.v * xC ≤ xC + P.r - P.rho := by
    have := (le_div_iff₀ h2θx).mp hv
    linarith
  have habs : |β| ≤ P.theta := abs_le.mpr ⟨hβl, hβu⟩
  have hstep : 2 * |β| * P.v * xC ≤ 2 * P.theta * P.v * xC := by
    have : 0 ≤ 2 * P.v * xC := by positivity
    nlinarith
  linarith

/-- Sharp repair of Lemma `lem:CaC_finite_compt_condtn`, Part 2 (`main.tex:406-411`):
if an intruder lies in `(x_C + r + (2θ - |β|) v x_C, min 1 (x_C + r + (4θ - |β|) v x_C)]` at
epoch `k` and `v ≤ (x_C + r - ρ) / (2θ x_C)`, then at epoch `k + 1` it belongs to `S_right`
(if `β ≥ 0`) or `S_left` (if `β < 0`). -/
theorem conCaC_beyond_in_next_epoch_of_within_step (P : ProblemInstance) {xC y β : ℝ}
    (hx0 : 0 < xC) (hβl : -P.theta ≤ β) (hβu : β ≤ P.theta)
    (hv : P.v ≤ (xC + P.r - P.rho) / (2 * P.theta * xC))
    (hy_gt : xC + P.r + (2 * P.theta - |β|) * P.v * xC < y)
    (hy_le1 : y ≤ 1)
    (hy_step : y ≤ xC + P.r + (4 * P.theta - |β|) * P.v * xC) :
    inConCaCRightRegion P xC (y - 2 * P.theta * P.v * xC) β ∨
      inConCaCLeftRegion P xC (y - 2 * P.theta * P.v * xC) β := by
  have hlo := conCaC_beyond_not_lost P hx0 hβl hβu hv hy_gt
  have hθ0 : 0 < P.theta := P.theta_pos
  have hv0 : 0 < P.v := P.v_pos
  have h2θvx : 0 ≤ 2 * P.theta * P.v * xC := by positivity
  by_cases hβ : 0 ≤ β
  · left
    rw [abs_of_nonneg hβ] at hlo hy_step
    exact ⟨hβ, hβu, by linarith, le_min (by linarith) (by linarith)⟩
  · right
    push Not at hβ
    rw [abs_of_neg hβ] at hlo hy_step
    exact ⟨hβl, hβ, by linarith, le_min (by linarith) (by linarith)⟩

/-- Sharp repair of Lemma `lem:CaC_finite_compt_condtn`, Part 3 (`main.tex:406-411`):
any intruder with `y_k ∈ (x_C + r + (2θ - |β|) v x_C, 1]` at epoch `k` eventually enters
`S_right^{k'}` or `S_left^{k'}` at some later epoch `k' ≥ k + 1`. -/
theorem conCaC_beyond_eventually_in_set (P : ProblemInstance) {xC y β : ℝ}
    (hx0 : 0 < xC) (hβl : -P.theta ≤ β) (hβu : β ≤ P.theta)
    (hv : P.v ≤ (xC + P.r - P.rho) / (2 * P.theta * xC))
    (hy_gt : xC + P.r + (2 * P.theta - |β|) * P.v * xC < y) (hy_le1 : y ≤ 1) :
    ∃ m : ℕ, 1 ≤ m ∧
      (inConCaCRightRegion P xC (y - (m : ℝ) * (2 * P.theta * P.v * xC)) β ∨
        inConCaCLeftRegion P xC (y - (m : ℝ) * (2 * P.theta * P.v * xC)) β) := by
  have hθ0 : 0 < P.theta := P.theta_pos
  have hv0 : 0 < P.v := P.v_pos
  set step : ℝ := 2 * P.theta * P.v * xC
  have hstep_pos : 0 < step := by positivity
  set top : ℝ := xC + P.r + (2 * P.theta - |β|) * P.v * xC
  have hdiff_pos : 0 < y - top := sub_pos.mpr hy_gt
  set m : ℕ := Int.toNat ⌈(y - top) / step⌉
  have hceil_pos : (0 : ℤ) < ⌈(y - top) / step⌉ :=
    Int.ceil_pos.mpr (div_pos hdiff_pos hstep_pos)
  have hm_cast : (m : ℝ) = (⌈(y - top) / step⌉ : ℝ) := by
    have : 0 ≤ ⌈(y - top) / step⌉ := le_of_lt hceil_pos
    exact_mod_cast Int.toNat_of_nonneg this
  have hm_ge1 : 1 ≤ m := by omega
  have hm_ge : (y - top) / step ≤ (m : ℝ) := by
    rw [hm_cast]
    exact Int.le_ceil _
  have hm_lt : (m : ℝ) < (y - top) / step + 1 := by
    rw [hm_cast]
    exact Int.ceil_lt_add_one _
  have hprev_gt : top < y - ((m - 1 : ℕ) : ℝ) * step := by
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm_ge1, Nat.cast_one]
    rw [hsub]
    have hmul : ((m : ℝ) - 1) * step < y - top := (lt_div_iff₀ hstep_pos).mp (by linarith)
    linarith
  have hprev_le1 : y - ((m - 1 : ℕ) : ℝ) * step ≤ 1 := by
    have : 0 ≤ ((m - 1 : ℕ) : ℝ) * step := by positivity
    linarith
  have hprev_step : y - ((m - 1 : ℕ) : ℝ) * step ≤ xC + P.r + (4 * P.theta - |β|) * P.v * xC := by
    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub hm_ge1, Nat.cast_one]
    rw [hsub]
    have hmul : y - top ≤ (m : ℝ) * step := (div_le_iff₀ hstep_pos).mp hm_ge
    have htop_step : top + step = xC + P.r + (4 * P.theta - |β|) * P.v * xC := by
      dsimp only [top, step]; ring
    linarith
  have hnext_eq : y - ((m - 1 : ℕ) : ℝ) * step - 2 * P.theta * P.v * xC =
      y - (m : ℝ) * (2 * P.theta * P.v * xC) := by
    rw [Nat.cast_sub hm_ge1, Nat.cast_one]
    dsimp only [step]
    ring
  refine ⟨m, hm_ge1, ?_⟩
  rw [← hnext_eq]
  exact conCaC_beyond_in_next_epoch_of_within_step P hx0 hβl hβu hv hprev_gt hprev_le1 hprev_step

private abbrev mkConCaCInst (θ ρ v r : ℝ)
    (hθ0 : 0 < θ := by positivity) (hθ1 : θ ≤ Real.pi := by linarith [Real.pi_pos])
    (hρ0 : 0 < ρ := by norm_num) (hρ1 : ρ < 1 := by norm_num)
    (hv0 : 0 < v := by norm_num) (hv1 : v < 1 := by norm_num)
    (hr0 : 0 < r := by norm_num) (hr1 : r < ρ := by norm_num) : ProblemInstance :=
  ⟨θ, ρ, v, r, hθ0, hθ1, hρ0, hρ1, hv0, hv1, hr0, hr1⟩

/-- Counterexample showing why Lemma `lem:CaC_finite_compt_condtn` (`main.tex:407`) requires the
upper bound `y ≤ x_C + r + (4θ - |β|) v x_C` for single-epoch entry: when `y` is sufficiently
close to `1` and `x_C + r + 4θ v x_C < 1`, the intruder has not yet entered `S_left^{k+1}` or
`S_right^{k+1}` after a single epoch `2θ x_C`. -/
theorem conCaC_lemma_counterexample_far_above :
    ∃ (P : ProblemInstance) (xC y β : ℝ),
      P.v ≤ conCaCMaxSpeed P ∧ conCaCMinRadius P ≤ xC ∧ xC ≤ conCaCMaxRadius P ∧
      -P.theta ≤ β ∧ β ≤ P.theta ∧
      xC + P.r + (2 * P.theta - |β|) * P.v * xC < y ∧ y ≤ 1 ∧
      ¬ inConCaCRightRegion P xC (y - 2 * P.theta * P.v * xC) β ∧
      ¬ inConCaCLeftRegion P xC (y - 2 * P.theta * P.v * xC) β := by
  let P : ProblemInstance := mkConCaCInst (Real.pi / 4) (1 / 5) (1 / 20) (1 / 10)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hv : P.v ≤ conCaCMaxSpeed P := by
    simp only [conCaCMaxSpeed, le_min_iff]
    dsimp [P]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  refine ⟨P, 1 / 5, 1, 0, hv, ?_, ?_, ?_, ?_, ?_, le_rfl, ?_, ?_⟩
  · unfold conCaCMinRadius
    dsimp [P]
    rw [div_le_iff₀ (by linarith)]
    linarith
  · simp only [conCaCMaxRadius, le_min_iff]
    dsimp [P]
    constructor
    · norm_num
    · rw [le_div_iff₀ (by positivity)]
      linarith
  · dsimp [P]; linarith [Real.pi_pos]
  · dsimp [P]; positivity
  · dsimp [P]; rw [abs_zero]; linarith
  · rintro ⟨_, _, _, hle⟩
    have h2 : 1 - 2 * P.theta * P.v * (1 / 5) ≤
        1 / 5 + P.r + (2 * P.theta - 0) * P.v * (1 / 5) := le_trans hle (min_le_right _ _)
    dsimp [P] at h2
    linarith
  · rintro ⟨_, hlt, _, _⟩
    exact lt_irrefl (0 : ℝ) hlt

/-- Counterexample to the literal `2θ - β` expression for `β < 0` in Lemma
`lem:CaC_finite_compt_condtn` (`main.tex:407`, versus `2θ + β = 2θ - |β|` in `main.tex:377`). -/
theorem conCaC_lemma_counterexample_neg_angle :
    ∃ (P : ProblemInstance) (xC y β : ℝ),
      P.v ≤ conCaCMaxSpeed P ∧ conCaCMinRadius P ≤ xC ∧ xC ≤ conCaCMaxRadius P ∧
      -P.theta ≤ β ∧ β < 0 ∧
      xC + P.r + (2 * P.theta + β) * P.v * xC < y ∧
      y ≤ min 1 (xC + P.r + (2 * P.theta - β) * P.v * xC) ∧
      ¬ inConCaCLeftRegion P xC y β := by
  let P : ProblemInstance := mkConCaCInst (Real.pi / 4) (1 / 5) (1 / 20) (1 / 10)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hv : P.v ≤ conCaCMaxSpeed P := by
    simp only [conCaCMaxSpeed, le_min_iff]
    dsimp [P]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  let β : ℝ := -(Real.pi / 4)
  let xC : ℝ := 1 / 5
  let y : ℝ := xC + P.r + 2 * P.theta * P.v * xC
  refine ⟨P, xC, y, β, hv, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
  · unfold conCaCMinRadius
    dsimp [P, xC]
    rw [div_le_iff₀ (by linarith)]
    linarith
  · simp only [conCaCMaxRadius, le_min_iff]
    dsimp [P, xC]
    constructor
    · norm_num
    · rw [le_div_iff₀ (by positivity)]
      linarith
  · dsimp [β]; linarith [Real.pi_pos]
  · dsimp [P, xC, y, β]; linarith [Real.pi_pos]
  · apply le_min
    · dsimp [P, xC, y]; linarith
    · dsimp [P, xC, y, β]; linarith [Real.pi_pos]
  · rintro ⟨_, _, _, hle⟩
    have h2 : y ≤ xC + P.r + (2 * P.theta + β) * P.v * xC := le_trans hle (min_le_right _ _)
    dsimp [P, xC, y, β] at h2
    linarith [Real.pi_pos]

/-! ### ConCaC inductive epoch motion and trajectory construction -/

/-- Single-epoch angular profile on `s ∈ [0, 2θ]`: moves from `0` to `+θ` (if `goRight`) or `-θ`
(if `!goRight`) and returns to `0` at unit angular speed. -/
private noncomputable def conCaCEpochAngle (θ : ℝ) (goRight : Bool) (s : ℝ) : ℝ :=
  if goRight then θ - |s - θ| else -(θ - |s - θ|)

private theorem conCaCEpochAngle_zero (θ : ℝ) (d : Bool) (hθ : 0 ≤ θ) :
    conCaCEpochAngle θ d 0 = 0 := by
  unfold conCaCEpochAngle
  rw [zero_sub, abs_neg, abs_of_nonneg hθ, sub_self, neg_zero]
  split_ifs <;> rfl

private theorem conCaCEpochAngle_two_theta (θ : ℝ) (d : Bool) (hθ : 0 ≤ θ) :
    conCaCEpochAngle θ d (2 * θ) = 0 := by
  unfold conCaCEpochAngle
  rw [show 2 * θ - θ = θ by ring, abs_of_nonneg hθ, sub_self, neg_zero]
  split_ifs <;> rfl

private theorem conCaCEpochAngle_mem_Icc {θ s : ℝ} (d : Bool) (hs0 : 0 ≤ s) (hs2 : s ≤ 2 * θ) :
    -θ ≤ conCaCEpochAngle θ d s ∧ conCaCEpochAngle θ d s ≤ θ := by
  have habs : |s - θ| ≤ θ := abs_le.mpr ⟨by linarith, by linarith⟩
  have h0 : 0 ≤ |s - θ| := abs_nonneg _
  unfold conCaCEpochAngle
  split_ifs <;> constructor <;> linarith

private theorem abs_conCaCEpochAngle_sub_le (θ : ℝ) (d : Bool) (s₁ s₂ : ℝ) :
    |conCaCEpochAngle θ d s₁ - conCaCEpochAngle θ d s₂| ≤ |s₁ - s₂| := by
  unfold conCaCEpochAngle
  split_ifs
  · rw [show θ - |s₁ - θ| - (θ - |s₂ - θ|) = |s₂ - θ| - |s₁ - θ| by ring]
    calc
      |(|s₂ - θ| - |s₁ - θ|)| ≤ |(s₂ - θ) - (s₁ - θ)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |s₁ - s₂| := by rw [show (s₂ - θ) - (s₁ - θ) = -(s₁ - s₂) by ring, abs_neg]
  · rw [show -(θ - |s₁ - θ|) - -(θ - |s₂ - θ|) = |s₁ - θ| - |s₂ - θ| by ring]
    calc
      |(|s₁ - θ| - |s₂ - θ|)| ≤ |(s₁ - θ) - (s₂ - θ)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |s₁ - s₂| := by ring_nf

private theorem conCaCEpochAngle_true_out {θ β : ℝ} (hβθ : β ≤ θ) :
    conCaCEpochAngle θ true β = β := by
  simp only [conCaCEpochAngle, ↓reduceIte, abs_of_nonpos (sub_nonpos.mpr hβθ)]
  ring

private theorem conCaCEpochAngle_true_back {θ β : ℝ} (hβθ : β ≤ θ) :
    conCaCEpochAngle θ true (2 * θ - β) = β := by
  simp only [conCaCEpochAngle, ↓reduceIte, show 2 * θ - β - θ = θ - β by ring,
    abs_of_nonneg (sub_nonneg.mpr hβθ)]
  ring

private theorem conCaCEpochAngle_false_out {θ β : ℝ} (hβl : -θ ≤ β) :
    conCaCEpochAngle θ false (-β) = β := by
  simp only [conCaCEpochAngle, Bool.false_eq_true, ↓reduceIte,
    abs_of_nonpos (by linarith : -β - θ ≤ 0)]
  ring

private theorem conCaCEpochAngle_false_back {θ β : ℝ} (hβl : -θ ≤ β) :
    conCaCEpochAngle θ false (2 * θ + β) = β := by
  simp only [conCaCEpochAngle, Bool.false_eq_true, ↓reduceIte,
    show 2 * θ + β - θ = θ + β by ring, abs_of_nonneg (by linarith : 0 ≤ θ + β)]
  ring

/-- Position function produced by an arbitrary sequence of epoch directions `dirs : ℕ → Bool`. -/
private noncomputable def conCaCPosOfDirs (P : ProblemInstance) (xC : ℝ) (dirs : ℕ → Bool)
    (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ conCaCStartTime P xC then
    polarPt xC 0
  else
    let k : ℕ := Int.toNat ⌊(t - conCaCStartTime P xC) / (2 * P.theta * xC)⌋
    polarPt xC (conCaCEpochAngle P.theta (dirs k) ((t - conCaCEpochStart P xC k) / xC))

private theorem conCaCPosOfDirs_eq_epoch (P : ProblemInstance) {xC : ℝ} (hx0 : 0 < xC)
    (dirs : ℕ → Bool) (k : ℕ) {t : ℝ}
    (htl : conCaCEpochStart P xC k ≤ t) (htu : t ≤ conCaCEpochStart P xC (k + 1)) :
    conCaCPosOfDirs P xC dirs t =
      polarPt xC (conCaCEpochAngle P.theta (dirs k) ((t - conCaCEpochStart P xC k) / xC)) := by
  have hθ0 : 0 < P.theta := P.theta_pos
  have hT : 0 < 2 * P.theta * xC := by positivity
  have htk_ge : conCaCStartTime P xC ≤ conCaCEpochStart P xC k := by
    unfold conCaCEpochStart
    have : 0 ≤ (k : ℝ) * (2 * P.theta * xC) := by positivity
    linarith
  rcases eq_or_lt_of_le htl with rfl | htl_lt
  · rw [sub_self, zero_div, conCaCEpochAngle_zero P.theta _ (le_of_lt P.theta_pos)]
    unfold conCaCPosOfDirs
    split_ifs with hle
    · rfl
    · have hfl : ⌊(conCaCEpochStart P xC k - conCaCStartTime P xC) / (2 * P.theta * xC)⌋ = k := by
        unfold conCaCEpochStart
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hT)]
        exact Int.floor_natCast k
      simp only [hfl, Int.toNat_natCast, sub_self, zero_div,
        conCaCEpochAngle_zero P.theta _ (le_of_lt P.theta_pos)]
  · rcases eq_or_lt_of_le htu with rfl | htu_lt
    · have hdiff :
          (conCaCEpochStart P xC (k + 1) - conCaCEpochStart P xC k) / xC = 2 * P.theta := by
        unfold conCaCEpochStart
        push_cast
        field_simp [ne_of_gt hx0]
        ring
      rw [hdiff, conCaCEpochAngle_two_theta P.theta _ (le_of_lt P.theta_pos)]
      unfold conCaCPosOfDirs
      have hgt : conCaCStartTime P xC < conCaCEpochStart P xC (k + 1) := by linarith
      simp only [not_le.mpr hgt, ↓reduceIte]
      have hfl : ⌊(conCaCEpochStart P xC (k + 1) - conCaCStartTime P xC) / (2 * P.theta * xC)⌋ =
          (k + 1 : ℕ) := by
        unfold conCaCEpochStart
        rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hT)]
        exact Int.floor_natCast (k + 1)
      simp only [hfl, Int.toNat_natCast, sub_self, zero_div,
        conCaCEpochAngle_zero P.theta _ (le_of_lt P.theta_pos)]
    · unfold conCaCPosOfDirs
      have hgt : conCaCStartTime P xC < t := lt_of_le_of_lt htk_ge htl_lt
      simp only [not_le.mpr hgt, ↓reduceIte]
      have hfl : ⌊(t - conCaCStartTime P xC) / (2 * P.theta * xC)⌋ = k := by
        rw [Int.floor_eq_iff]
        unfold conCaCEpochStart at htl_lt htu_lt
        constructor
        · rw [le_div_iff₀ hT]
          push_cast
          linarith
        · rw [div_lt_iff₀ hT]
          push_cast at htu_lt ⊢
          linarith
      simp only [hfl, Int.toNat_natCast]

private theorem conCaCPosOfDirs_epochStart (P : ProblemInstance) {xC : ℝ} (hx0 : 0 < xC)
    (dirs : ℕ → Bool) (k : ℕ) :
    conCaCPosOfDirs P xC dirs (conCaCEpochStart P xC k) = polarPt xC 0 := by
  have hθ0 : 0 < P.theta := P.theta_pos
  have hT : 0 < 2 * P.theta * xC := by positivity
  have hle : conCaCEpochStart P xC k ≤ conCaCEpochStart P xC (k + 1) := by
    unfold conCaCEpochStart
    push_cast
    linarith
  rw [conCaCPosOfDirs_eq_epoch P hx0 dirs k le_rfl hle, sub_self, zero_div,
    conCaCEpochAngle_zero P.theta _ (le_of_lt P.theta_pos)]

private theorem conCaCPosOfDirs_lipschitz (P : ProblemInstance) {xC : ℝ} (hx0 : 0 < xC)
    (dirs : ℕ → Bool) : LipschitzWith 1 (conCaCPosOfDirs P xC dirs) := by
  have hθ0 : 0 < P.theta := P.theta_pos
  have hT : 0 < 2 * P.theta * xC := by positivity
  have hseg : ∀ (k : ℕ) (x y : ℝ),
      conCaCEpochStart P xC k ≤ x → x ≤ conCaCEpochStart P xC (k + 1) →
      conCaCEpochStart P xC k ≤ y → y ≤ conCaCEpochStart P xC (k + 1) →
      dist (conCaCPosOfDirs P xC dirs x) (conCaCPosOfDirs P xC dirs y) ≤ |x - y| := by
    intro k x y hxl hxu hyl hyu
    rw [conCaCPosOfDirs_eq_epoch P hx0 dirs k hxl hxu,
      conCaCPosOfDirs_eq_epoch P hx0 dirs k hyl hyu]
    calc
      dist (polarPt xC (conCaCEpochAngle P.theta (dirs k) ((x - conCaCEpochStart P xC k) / xC)))
          (polarPt xC (conCaCEpochAngle P.theta (dirs k) ((y - conCaCEpochStart P xC k) / xC)))
          ≤ xC * |conCaCEpochAngle P.theta (dirs k) ((x - conCaCEpochStart P xC k) / xC) -
            conCaCEpochAngle P.theta (dirs k) ((y - conCaCEpochStart P xC k) / xC)| :=
        dist_polarPt_same_radius_le xC _ _ (le_of_lt hx0)
      _ ≤ xC * |(x - conCaCEpochStart P xC k) / xC - (y - conCaCEpochStart P xC k) / xC| :=
        mul_le_mul_of_nonneg_left (abs_conCaCEpochAngle_sub_le P.theta (dirs k) _ _) (le_of_lt hx0)
      _ = xC * (|x - y| / xC) := by
        rw [← sub_div, show x - conCaCEpochStart P xC k - (y - conCaCEpochStart P xC k) =
          x - y by ring, abs_div, abs_of_pos hx0]
      _ = |x - y| := mul_div_cancel₀ _ (ne_of_gt hx0)
  have hprefix' : ∀ (n : ℕ) (x y : ℝ),
      x ≤ conCaCEpochStart P xC n → y ≤ conCaCEpochStart P xC n →
      dist (conCaCPosOfDirs P xC dirs x) (conCaCPosOfDirs P xC dirs y) ≤ |x - y| := by
    intro n
    induction n with
    | zero =>
      intro x y hx hy
      have hx' : x ≤ conCaCStartTime P xC := by simpa [conCaCEpochStart] using hx
      have hy' : y ≤ conCaCStartTime P xC := by simpa [conCaCEpochStart] using hy
      simp only [conCaCPosOfDirs, hx', hy', ↓reduceIte, dist_self, abs_nonneg]
    | succ k ih =>
      intro x y hx hy
      set c := conCaCEpochStart P xC k
      have hc_le : c ≤ conCaCEpochStart P xC (k + 1) := by
        dsimp only [c]; unfold conCaCEpochStart; push_cast; linarith
      rcases le_total x c with hxc | hcx <;> rcases le_total y c with hyc | hcy
      · exact ih x y hxc hyc
      · have h1 := ih x c hxc le_rfl
        have h2 := hseg k c y le_rfl hc_le hcy hy
        calc
          dist (conCaCPosOfDirs P xC dirs x) (conCaCPosOfDirs P xC dirs y)
              ≤ dist (conCaCPosOfDirs P xC dirs x) (conCaCPosOfDirs P xC dirs c) +
                dist (conCaCPosOfDirs P xC dirs c) (conCaCPosOfDirs P xC dirs y) :=
            dist_triangle _ _ _
          _ ≤ |x - c| + |c - y| := add_le_add h1 h2
          _ = |x - y| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hxc), abs_of_nonpos (sub_nonpos.mpr hcy),
              abs_of_nonpos (sub_nonpos.mpr (le_trans hxc hcy))]
            ring
      · have h1 := hseg k x c hcx hx le_rfl hc_le
        have h2 := ih c y le_rfl hyc
        calc
          dist (conCaCPosOfDirs P xC dirs x) (conCaCPosOfDirs P xC dirs y)
              ≤ dist (conCaCPosOfDirs P xC dirs x) (conCaCPosOfDirs P xC dirs c) +
                dist (conCaCPosOfDirs P xC dirs c) (conCaCPosOfDirs P xC dirs y) :=
            dist_triangle _ _ _
          _ ≤ |x - c| + |c - y| := add_le_add h1 h2
          _ = |x - y| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hcx), abs_of_nonneg (sub_nonneg.mpr hyc),
              abs_of_nonneg (sub_nonneg.mpr (le_trans hyc hcx))]
            ring
      · exact hseg k x y hcx hx hcy hy
  refine lipschitzWith_one_of_dist_le fun x y ↦ ?_
  set M : ℝ := max x y
  set n : ℕ := Int.toNat (max 0 ⌈(M - conCaCStartTime P xC) / (2 * P.theta * xC)⌉)
  have hn : M ≤ conCaCEpochStart P xC n := by
    unfold conCaCEpochStart
    have h1 : (⌈(M - conCaCStartTime P xC) / (2 * P.theta * xC)⌉ : ℝ) ≤ (n : ℝ) := by
      have hnn : 0 ≤ max 0 ⌈(M - conCaCStartTime P xC) / (2 * P.theta * xC)⌉ := le_max_left _ _
      have hcast : (n : ℝ) = (max 0 ⌈(M - conCaCStartTime P xC) / (2 * P.theta * xC)⌉ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]
      exact_mod_cast le_max_right (0 : ℤ) _
    have h2 : (M - conCaCStartTime P xC) / (2 * P.theta * xC) ≤ (n : ℝ) :=
      le_trans (Int.le_ceil _) h1
    have h3 := (div_le_iff₀ hT).mp h2
    linarith
  exact hprefix' n x y (le_trans (le_max_left x y) hn) (le_trans (le_max_right x y) hn)

private theorem conCaCPosOfDirs_inCone (P : ProblemInstance) {xC : ℝ} (hx0 : 0 < xC) (hx1 : xC ≤ 1)
    (dirs : ℕ → Bool) (t : ℝ) : inCone P.theta (conCaCPosOfDirs P xC dirs t) := by
  have hθ0 : 0 < P.theta := P.theta_pos
  have hT : 0 < 2 * P.theta * xC := by positivity
  by_cases ht : t ≤ conCaCStartTime P xC
  · simp only [conCaCPosOfDirs, ht, ↓reduceIte]
    exact inCone_polarPt (le_of_lt hx0) hx1 (by linarith [P.theta_pos]) (le_of_lt P.theta_pos)
  · push Not at ht
    set q : ℝ := (t - conCaCStartTime P xC) / (2 * P.theta * xC)
    set k : ℕ := Int.toNat ⌊q⌋
    have hq0 : 0 ≤ q := div_nonneg (by linarith) (le_of_lt hT)
    have hk_cast : (k : ℝ) = (⌊q⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq0)
    have hkl : conCaCEpochStart P xC k ≤ t := by
      unfold conCaCEpochStart
      rw [hk_cast]
      have := (le_div_iff₀ hT).mp (Int.floor_le q)
      linarith
    have hku : t ≤ conCaCEpochStart P xC (k + 1) := by
      unfold conCaCEpochStart
      push_cast
      rw [hk_cast]
      have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one q)
      linarith
    rw [conCaCPosOfDirs_eq_epoch P hx0 dirs k hkl hku]
    have hs0 : 0 ≤ (t - conCaCEpochStart P xC k) / xC := div_nonneg (by linarith) (le_of_lt hx0)
    have hs2 : (t - conCaCEpochStart P xC k) / xC ≤ 2 * P.theta := by
      rw [div_le_iff₀ hx0]
      unfold conCaCEpochStart at hku ⊢
      push_cast at hku
      linarith
    have hmem := conCaCEpochAngle_mem_Icc (dirs k) hs0 hs2
    exact inCone_polarPt (le_of_lt hx0) hx1 hmem.1 hmem.2

/-- Whether intruder `u` was already captured by `dirs` at or before `tLimit`. -/
private def capturedUpTo (P : ProblemInstance) (xC : ℝ) (dirs : ℕ → Bool) (tLimit : ℝ)
    (u : Intruder P) : Prop :=
  ∃ t, u.arrivalTime ≤ t ∧ t ≤ min tLimit (u.arrivalTime + P.travelTime) ∧
    dist (conCaCPosOfDirs P xC dirs t) (intruderPos P u t) ≤ P.r

/-- Extend a finite prefix of `k` epoch decisions with `false` beyond epoch `k`. -/
private def padDirs {k : ℕ} (prev : Fin k → Bool) : ℕ → Bool :=
  fun j ↦ if h : j < k then prev ⟨j, h⟩ else false

private theorem conCaCPosOfDirs_eq_of_dirs_agree (P : ProblemInstance) {xC : ℝ} (hx0 : 0 < xC)
    {d₁ d₂ : ℕ → Bool} {k : ℕ} (hagree : ∀ j < k, d₁ j = d₂ j) {t : ℝ}
    (ht : t ≤ conCaCEpochStart P xC k) :
    conCaCPosOfDirs P xC d₁ t = conCaCPosOfDirs P xC d₂ t := by
  by_cases hle : t ≤ conCaCStartTime P xC
  · simp only [conCaCPosOfDirs, hle, ↓reduceIte]
  · push Not at hle
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [conCaCPosOfDirs_epochStart P hx0 d₁ k, conCaCPosOfDirs_epochStart P hx0 d₂ k]
    · have hθ0 : 0 < P.theta := P.theta_pos
      have hT : 0 < 2 * P.theta * xC := by positivity
      set q : ℝ := (t - conCaCStartTime P xC) / (2 * P.theta * xC)
      set j : ℕ := Int.toNat ⌊q⌋
      have hq0 : 0 ≤ q := div_nonneg (by linarith) (le_of_lt hT)
      have hj_cast : (j : ℝ) = (⌊q⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq0)
      have hjk : j < k := by
        have hq_lt : q < (k : ℝ) := by
          rw [div_lt_iff₀ hT]
          unfold conCaCEpochStart at hlt
          linarith
        have hfl_lt : ⌊q⌋ < (k : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hq_lt)
        have : (j : ℤ) < (k : ℤ) := by
          have := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq0)
          omega
        exact_mod_cast this
      have hjl : conCaCEpochStart P xC j ≤ t := by
        unfold conCaCEpochStart
        rw [hj_cast]
        have := (le_div_iff₀ hT).mp (Int.floor_le q)
        linarith
      have hju : t ≤ conCaCEpochStart P xC (j + 1) := by
        unfold conCaCEpochStart
        push_cast
        rw [hj_cast]
        have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one q)
        linarith
      rw [conCaCPosOfDirs_eq_epoch P hx0 d₁ j hjl hju,
        conCaCPosOfDirs_eq_epoch P hx0 d₂ j hjl hju, hagree j hjk]

/-- Active right-hand intruder count at epoch `k` given prior decisions `prev`. -/
private noncomputable def conCaCRightCount (P : ProblemInstance) (xC : ℝ) (I : InputInstance P)
    (k : ℕ) (prev : Fin k → Bool) : ℕ := by
  classical
  exact (I.filter fun u ↦ decide (inConCaCRightRegion P xC
    (intruderRadius P u (conCaCEpochStart P xC k)) u.angle ∧
    ¬ capturedUpTo P xC (padDirs prev) (conCaCEpochStart P xC k) u)).length

/-- Active left-hand intruder count at epoch `k` given prior decisions `prev`. -/
private noncomputable def conCaCLeftCount (P : ProblemInstance) (xC : ℝ) (I : InputInstance P)
    (k : ℕ) (prev : Fin k → Bool) : ℕ := by
  classical
  exact (I.filter fun u ↦ decide (inConCaCLeftRegion P xC
    (intruderRadius P u (conCaCEpochStart P xC k)) u.angle ∧
    ¬ capturedUpTo P xC (padDirs prev) (conCaCEpochStart P xC k) u)).length

/-- Inductively computed epoch direction sequence of Algorithm `algo:CaC` (`true` = right `[0, θ]`,
`false` = left `[-θ, 0]`). -/
private noncomputable def conCaCDirs (P : ProblemInstance) (xC : ℝ) (I : InputInstance P) :
    ℕ → Bool :=
  fun k ↦ WellFounded.fix Nat.lt_wfRel.wf (fun n ih ↦
    let prev : Fin n → Bool := fun j ↦ ih j.val j.isLt
    decide (conCaCLeftCount P xC I n prev < conCaCRightCount P xC I n prev)) k

private theorem conCaCDirs_eq (P : ProblemInstance) (xC : ℝ) (I : InputInstance P) (k : ℕ) :
    conCaCDirs P xC I k =
      decide (conCaCLeftCount P xC I k (fun j : Fin k ↦ conCaCDirs P xC I j.val) <
        conCaCRightCount P xC I k (fun j : Fin k ↦ conCaCDirs P xC I j.val)) := by
  unfold conCaCDirs
  rw [WellFounded.fix_eq]

private theorem capturedUpTo_pad_iff (P : ProblemInstance) {xC : ℝ} (hx0 : 0 < xC)
    (I : InputInstance P) (k : ℕ) (u : Intruder P) :
    capturedUpTo P xC (padDirs (fun j : Fin k ↦ conCaCDirs P xC I j.val))
      (conCaCEpochStart P xC k) u ↔
      capturedUpTo P xC (conCaCDirs P xC I) (conCaCEpochStart P xC k) u := by
  have hagree : ∀ j < k, padDirs (fun m : Fin k ↦ conCaCDirs P xC I m.val) j =
      conCaCDirs P xC I j := by
    intro j hj
    simp [padDirs, hj]
  constructor <;> rintro ⟨t, htl, htu, htc⟩ <;> refine ⟨t, htl, htu, ?_⟩
  · have ht_le : t ≤ conCaCEpochStart P xC k := le_trans htu (min_le_left _ _)
    rwa [conCaCPosOfDirs_eq_of_dirs_agree P hx0 hagree ht_le] at htc
  · have ht_le : t ≤ conCaCEpochStart P xC k := le_trans htu (min_le_left _ _)
    rwa [conCaCPosOfDirs_eq_of_dirs_agree P hx0 hagree ht_le]

/-- ConCaC vehicle trajectory on input `I` (`algo:CaC`, `main.tex:379-403`). -/
noncomputable def conCaCTrajectory (P : ProblemInstance) (xC : ℝ) (hx0 : 0 < xC) (hx1 : xC ≤ 1)
    (I : InputInstance P) : Trajectory P where
  pos := conCaCPosOfDirs P xC (conCaCDirs P xC I)
  lipschitz := conCaCPosOfDirs_lipschitz P hx0 (conCaCDirs P xC I)
  in_cone := fun t _ ↦ conCaCPosOfDirs_inCone P hx0 hx1 (conCaCDirs P xC I) t

private theorem conCaCDirs_causal (P : ProblemInstance) {xC : ℝ} (hx0 : 0 < xC)
    (I₁ I₂ : InputInstance P) (t : ℝ) (hpre : prefixBefore I₁ t = prefixBefore I₂ t) :
    ∀ k : ℕ, conCaCEpochStart P xC k < t → conCaCDirs P xC I₁ k = conCaCDirs P xC I₂ k := by
  have hθ0 : 0 < P.theta := P.theta_pos
  have hT : 0 < 2 * P.theta * xC := by positivity
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hkt
    have hprev : (fun j : Fin k ↦ conCaCDirs P xC I₁ j.val) =
        (fun j : Fin k ↦ conCaCDirs P xC I₂ j.val) := by
      funext j
      apply ih j.val j.isLt
      have hle : conCaCEpochStart P xC j.val ≤ conCaCEpochStart P xC k := by
        unfold conCaCEpochStart
        have hj : (j.val : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_of_lt j.isLt)
        nlinarith
      exact lt_of_le_of_lt hle hkt
    rw [conCaCDirs_eq, conCaCDirs_eq, hprev]
    have hfilt_eq : ∀ (p : Intruder P → Bool),
        (∀ u, p u = true → u.arrivalTime ≤ conCaCEpochStart P xC k) →
        (I₁.filter p).length = (I₂.filter p).length := by
      intro p hp
      have hsub : ∀ I : InputInstance P, I.filter p = (prefixBefore I t).filter p := fun I ↦
        filter_eq_filter_prefixBefore I p fun u hpu ↦ lt_of_le_of_lt (hp u hpu) hkt
      rw [hsub I₁, hsub I₂, hpre]
    have hR : conCaCRightCount P xC I₁ k (fun j : Fin k ↦ conCaCDirs P xC I₂ j.val) =
        conCaCRightCount P xC I₂ k (fun j : Fin k ↦ conCaCDirs P xC I₂ j.val) := by
      classical
      unfold conCaCRightCount
      apply hfilt_eq
      intro u hu
      have hreg := (of_decide_eq_true hu).1
      have hy1 : intruderRadius P u (conCaCEpochStart P xC k) ≤ 1 :=
        le_trans hreg.2.2.2 (min_le_left _ _)
      rw [intruderRadius_eq] at hy1
      nlinarith [P.v_pos]
    have hL : conCaCLeftCount P xC I₁ k (fun j : Fin k ↦ conCaCDirs P xC I₂ j.val) =
        conCaCLeftCount P xC I₂ k (fun j : Fin k ↦ conCaCDirs P xC I₂ j.val) := by
      classical
      unfold conCaCLeftCount
      apply hfilt_eq
      intro u hu
      have hreg := (of_decide_eq_true hu).1
      have hy1 : intruderRadius P u (conCaCEpochStart P xC k) ≤ 1 :=
        le_trans hreg.2.2.2 (min_le_left _ _)
      rw [intruderRadius_eq] at hy1
      nlinarith [P.v_pos]
    rw [hL, hR]

/-- The causal Conical Compare-and-Capture online algorithm (`algo:CaC`, `main.tex:379-403`). -/
noncomputable def conCaCAlg (P : ProblemInstance) (xC : ℝ) (hx0 : 0 < xC) (hx1 : xC ≤ 1) :
    OnlineAlgorithm P where
  run := conCaCTrajectory P xC hx0 hx1
  causal := fun I₁ I₂ t _ hpre ↦ by
    change conCaCPosOfDirs P xC (conCaCDirs P xC I₁) t =
      conCaCPosOfDirs P xC (conCaCDirs P xC I₂) t
    by_cases hle : t ≤ conCaCStartTime P xC
    · simp only [conCaCPosOfDirs, hle, ↓reduceIte]
    · push Not at hle
      have hθ0 : 0 < P.theta := P.theta_pos
      have hT : 0 < 2 * P.theta * xC := by positivity
      set q : ℝ := (t - conCaCStartTime P xC) / (2 * P.theta * xC)
      set k : ℕ := Int.toNat ⌊q⌋
      have hq0 : 0 ≤ q := div_nonneg (by linarith) (le_of_lt hT)
      have hk_cast : (k : ℝ) = (⌊q⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr hq0)
      have hkl : conCaCEpochStart P xC k ≤ t := by
        unfold conCaCEpochStart
        rw [hk_cast]
        have := (le_div_iff₀ hT).mp (Int.floor_le q)
        linarith
      have hku : t ≤ conCaCEpochStart P xC (k + 1) := by
        unfold conCaCEpochStart
        push_cast
        rw [hk_cast]
        have := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one q)
        linarith
      rcases eq_or_lt_of_le hkl with hEq | hLt
      · rw [← hEq, conCaCPosOfDirs_epochStart P hx0 _ k, conCaCPosOfDirs_epochStart P hx0 _ k]
      · rw [conCaCPosOfDirs_eq_epoch P hx0 _ k hkl hku,
          conCaCPosOfDirs_eq_epoch P hx0 _ k hkl hku,
          conCaCDirs_causal P hx0 I₁ I₂ t hpre k hLt]

/-! ### Theorem `thm:CaC`: 2-competitiveness -/

/-- Every intruder in the chosen active set of epoch `k` is captured during `[t_k, t_{k+1}]`. -/
private theorem conCaC_captured_in_chosen_epoch (P : ProblemInstance) (hv : P.v ≤ conCaCMaxSpeed P)
    {xC : ℝ} (hxL : conCaCMinRadius P ≤ xC) (hxU : xC ≤ conCaCMaxRadius P)
    (I : InputInstance P) (k : ℕ) (u : Intruder P)
    (hreg : if conCaCDirs P xC I k then
        inConCaCRightRegion P xC (intruderRadius P u (conCaCEpochStart P xC k)) u.angle
      else inConCaCLeftRegion P xC (intruderRadius P u (conCaCEpochStart P xC k)) u.angle) :
    ∃ t, conCaCEpochStart P xC k ≤ t ∧ t ≤ conCaCEpochStart P xC (k + 1) ∧
      u.arrivalTime ≤ t ∧ t ≤ u.arrivalTime + P.travelTime ∧
      dist (conCaCPosOfDirs P xC (conCaCDirs P xC I) t) (intruderPos P u t) ≤ P.r := by
  have hprops := conCaC_radius_props P hv hxL hxU
  have hx0 : 0 < xC := hprops.1
  have hx_ρr : xC ≤ P.rho + P.r := hprops.2.2.1
  have hper : 2 * P.theta * P.v * xC ≤ xC + P.r - P.rho := hprops.2.2.2.2
  set tk : ℝ := conCaCEpochStart P xC k
  set yk : ℝ := intruderRadius P u tk
  set β : ℝ := u.angle
  have habs_le : |β| ≤ P.theta := abs_le.mpr ⟨u.angle_ge, u.angle_le⟩
  have hlo : P.rho + |β| * xC * P.v < yk := by
    split_ifs at hreg with hd
    · rw [abs_of_nonneg hreg.1]; exact hreg.2.2.1
    · rw [abs_of_neg hreg.2.1]; linarith [hreg.2.2.1]
  have hyk_le1 : yk ≤ 1 := by
    split_ifs at hreg with hd
    · exact le_trans hreg.2.2.2 (min_le_left _ _)
    · exact le_trans hreg.2.2.2 (min_le_left _ _)
  have hyk_up : yk ≤ xC + P.r + (2 * P.theta - |β|) * P.v * xC := by
    split_ifs at hreg with hd
    · rw [abs_of_nonneg hreg.1]; exact le_trans hreg.2.2.2 (min_le_right _ _)
    · rw [abs_of_neg hreg.2.1]; simpa [sub_neg_eq_add] using le_trans hreg.2.2.2 (min_le_right _ _)
  have harr_le : u.arrivalTime ≤ tk := by
    have : 1 - P.v * (tk - u.arrivalTime) ≤ 1 := by simpa [yk, intruderRadius_eq] using hyk_le1
    nlinarith [P.v_pos]
  set tOut : ℝ := tk + |β| * xC
  set tBack : ℝ := tk + (2 * P.theta - |β|) * xC
  have hOut_l : tk ≤ tOut := by
    have : 0 ≤ |β| * xC := mul_nonneg (abs_nonneg _) (le_of_lt hx0)
    linarith
  have hOut_u : tOut ≤ conCaCEpochStart P xC (k + 1) := by
    dsimp only [tOut, tk]
    unfold conCaCEpochStart
    push_cast
    nlinarith
  have hBack_l : tk ≤ tBack := by
    have : 0 ≤ (2 * P.theta - |β|) * xC := by nlinarith
    linarith
  have hBack_u : tBack ≤ conCaCEpochStart P xC (k + 1) := by
    dsimp only [tBack, tk]
    unfold conCaCEpochStart
    push_cast
    nlinarith [abs_nonneg β]
  have hpos_out : conCaCPosOfDirs P xC (conCaCDirs P xC I) tOut = polarPt xC β := by
    rw [conCaCPosOfDirs_eq_epoch P hx0 _ k hOut_l hOut_u]
    have hdiv : (tOut - tk) / xC = |β| := by
      dsimp only [tOut]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hx0)]
    rw [hdiv]
    split_ifs at hreg with hd
    · rw [hd, abs_of_nonneg hreg.1, conCaCEpochAngle_true_out hreg.2.1]
    · have hdf : conCaCDirs P xC I k = false := Bool.eq_false_iff.mpr hd
      rw [hdf, abs_of_neg hreg.2.1, conCaCEpochAngle_false_out hreg.1]
  have hpos_back : conCaCPosOfDirs P xC (conCaCDirs P xC I) tBack = polarPt xC β := by
    rw [conCaCPosOfDirs_eq_epoch P hx0 _ k hBack_l hBack_u]
    have hdiv : (tBack - tk) / xC = 2 * P.theta - |β| := by
      dsimp only [tBack]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (ne_of_gt hx0)]
    rw [hdiv]
    split_ifs at hreg with hd
    · rw [hd, abs_of_nonneg hreg.1, conCaCEpochAngle_true_back hreg.2.1]
    · have hdf : conCaCDirs P xC I k = false := Bool.eq_false_iff.mpr hd
      rw [hdf, abs_of_neg hreg.2.1, sub_neg_eq_add,
        conCaCEpochAngle_false_back hreg.1]
  have hrad_out : intruderRadius P u tOut = yk - |β| * xC * P.v := by
    simp only [yk, tOut, intruderRadius_eq]; ring
  have hrad_back : intruderRadius P u tBack = yk - (2 * P.theta - |β|) * P.v * xC := by
    simp only [yk, tBack, intruderRadius_eq]; ring
  by_cases hout : intruderRadius P u tOut ≤ xC + P.r
  · refine ⟨tOut, hOut_l, hOut_u, le_trans harr_le hOut_l, ?_, ?_⟩
    · have hρ_lt : P.rho < intruderRadius P u tOut := by linarith
      rw [intruderRadius_eq] at hρ_lt
      rw [ProblemInstance.travelTime_eq]
      have : P.v * (tOut - u.arrivalTime) ≤ 1 - P.rho := by linarith
      have := (le_div_iff₀ P.v_pos).mpr (by linarith : (tOut - u.arrivalTime) * P.v ≤ 1 - P.rho)
      linarith
    · rw [hpos_out, intruderPos_eq, dist_polarPt_same_angle]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · push Not at hout
    have hρ_back : P.rho < intruderRadius P u tBack := by
      have hv0 : 0 < P.v := P.v_pos
      have : 2 * |β| * P.v * xC ≥ 0 := by positivity
      linarith
    refine ⟨tBack, hBack_l, hBack_u, le_trans harr_le hBack_l, ?_, ?_⟩
    · rw [intruderRadius_eq] at hρ_back
      rw [ProblemInstance.travelTime_eq]
      have := (le_div_iff₀ P.v_pos).mpr (by linarith : (tBack - u.arrivalTime) * P.v ≤ 1 - P.rho)
      linarith
    · rw [hpos_back, intruderPos_eq, dist_polarPt_same_angle]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Theorem `thm:CaC` (`main.tex:413-435`): whenever eq. (2) holds and `xC` lies in
`[conCaCMinRadius P, conCaCMaxRadius P]`, ConCaC is `2`-competitive. -/
theorem conCaC_two_competitive (P : ProblemInstance) (hv : P.v ≤ conCaCMaxSpeed P)
    {xC : ℝ} (hxL : conCaCMinRadius P ≤ xC) (hxU : xC ≤ conCaCMaxRadius P) :
    IsCompetitive P (conCaCAlg P xC
      (conCaC_radius_props P hv hxL hxU).1 (conCaC_radius_props P hv hxL hxU).2.1) 2 := by
  classical
  have hprops := conCaC_radius_props P hv hxL hxU
  have hx0 : 0 < xC := hprops.1
  have hx1 : xC ≤ 1 := hprops.2.1
  have hband : xC + P.r + P.v * P.theta * xC ≤ 1 := hprops.2.2.2.1
  have hper : 2 * P.theta * P.v * xC ≤ xC + P.r - P.rho := hprops.2.2.2.2
  have hθ0 : 0 < P.theta := P.theta_pos
  have hv0 : 0 < P.v := P.v_pos
  have hT : 0 < 2 * P.theta * xC := by positivity
  rw [isCompetitive_iff]
  refine ⟨by norm_num, fun I ↦ ?_⟩
  let γ : Trajectory P := conCaCTrajectory P xC hx0 hx1 I
  let dirs : ℕ → Bool := conCaCDirs P xC I
  let rightSet : ℕ → Finset (Fin I.length) := fun k ↦
    Finset.univ.filter fun idx : Fin I.length ↦
      inConCaCRightRegion P xC (intruderRadius P (I.get idx) (conCaCEpochStart P xC k))
        (I.get idx).angle ∧
      ¬ capturedUpTo P xC dirs (conCaCEpochStart P xC k) (I.get idx)
  let leftSet : ℕ → Finset (Fin I.length) := fun k ↦
    Finset.univ.filter fun idx : Fin I.length ↦
      inConCaCLeftRegion P xC (intruderRadius P (I.get idx) (conCaCEpochStart P xC k))
        (I.get idx).angle ∧
      ¬ capturedUpTo P xC dirs (conCaCEpochStart P xC k) (I.get idx)
  let chosenSet : ℕ → Finset (Fin I.length) := fun k ↦
    if dirs k then rightSet k else leftSet k
  let unchosenSet : ℕ → Finset (Fin I.length) := fun k ↦
    if dirs k then leftSet k else rightSet k
  -- Helper: cardinality of filter on `Fin I.length` equals length of `List.filter`.
  have hcard_filter : ∀ (p : Intruder P → Prop) [DecidablePred p],
      (Finset.univ.filter (fun idx : Fin I.length ↦ p (I.get idx))).card =
        (I.filter (fun u ↦ decide (p u))).length := by
    intro p _
    induction I with
    | nil => simp
    | cons a l ih =>
      simp only [List.filter_cons, List.length_cons]
      have hsplit : (Finset.univ.filter (fun idx : Fin (l.length + 1) ↦
            p ((a :: l).get idx))).card =
          (if p a then 1 else 0) +
            (Finset.univ.filter (fun idx : Fin l.length ↦ p (l.get idx))).card := by
        rw [Fin.card_filter_univ_succ]
        by_cases hpa : p a <;> simp [hpa, add_comm]
      rw [hsplit, ih]
      by_cases hpa : p a <;> simp [hpa, add_comm]
  have hR_card : ∀ k, (rightSet k).card =
      conCaCRightCount P xC I k (fun j : Fin k ↦ dirs j.val) := by
    intro k
    unfold conCaCRightCount
    rw [← hcard_filter]
    congr 1
    ext idx
    simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [dirs]
    rw [capturedUpTo_pad_iff P hx0 I k (I.get idx)]
  have hL_card : ∀ k, (leftSet k).card =
      conCaCLeftCount P xC I k (fun j : Fin k ↦ dirs j.val) := by
    intro k
    unfold conCaCLeftCount
    rw [← hcard_filter]
    congr 1
    ext idx
    simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [dirs]
    rw [capturedUpTo_pad_iff P hx0 I k (I.get idx)]
  have hunchosen_le : ∀ k, (unchosenSet k).card ≤ (chosenSet k).card := by
    intro k
    have hdir : dirs k = decide (conCaCLeftCount P xC I k (fun j : Fin k ↦ dirs j.val) <
        conCaCRightCount P xC I k (fun j : Fin k ↦ dirs j.val)) := conCaCDirs_eq P xC I k
    dsimp only [chosenSet, unchosenSet]
    by_cases hlt : conCaCLeftCount P xC I k (fun j : Fin k ↦ dirs j.val) <
        conCaCRightCount P xC I k (fun j : Fin k ↦ dirs j.val)
    · have hdt : dirs k = true := by rw [hdir]; simp [hlt]
      simp only [hdt, ↓reduceIte, hL_card, hR_card]
      exact le_of_lt hlt
    · have hdf : dirs k = false := by rw [hdir]; simp [hlt]
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, hL_card, hR_card]
      exact not_lt.mp hlt
  -- Every member of `chosenSet k` is captured during `[t_k, t_{k+1}]`.
  have hchosen_cap : ∀ k idx, idx ∈ chosenSet k →
      ∃ t, conCaCEpochStart P xC k ≤ t ∧ t ≤ conCaCEpochStart P xC (k + 1) ∧
        (I.get idx).arrivalTime ≤ t ∧ t ≤ (I.get idx).arrivalTime + P.travelTime ∧
        dist (conCaCPosOfDirs P xC dirs t) (intruderPos P (I.get idx) t) ≤ P.r := by
    intro k idx hidx
    apply conCaC_captured_in_chosen_epoch P hv hxL hxU I k (I.get idx)
    dsimp only [chosenSet] at hidx
    split_ifs at hidx with hd
    · dsimp only [dirs] at hd
      simp only [hd, ↓reduceIte]
      exact (Finset.mem_filter.mp hidx).2.1
    · dsimp only [dirs] at hd
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      exact (Finset.mem_filter.mp hidx).2.1
  -- Pairwise disjointness of `chosenSet k` across epochs.
  have hchosen_disj : Set.PairwiseDisjoint (Set.univ : Set ℕ) chosenSet := by
    have hdisj_lt : ∀ {a b : ℕ}, a < b → Disjoint (chosenSet a) (chosenSet b) := by
      intro a b hlt
      rw [Finset.disjoint_left]
      intro idx h1 h2
      obtain ⟨t, _, htu, htl_arr, htu_arr, htc⟩ := hchosen_cap a idx h1
      have hle_b : conCaCEpochStart P xC (a + 1) ≤ conCaCEpochStart P xC b := by
        unfold conCaCEpochStart
        have hcast : ((a + 1 : ℕ) : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hlt
        nlinarith
      have hcap_up : capturedUpTo P xC dirs (conCaCEpochStart P xC b) (I.get idx) :=
        ⟨t, htl_arr, le_min (le_trans htu hle_b) htu_arr, htc⟩
      dsimp only [chosenSet] at h2
      split_ifs at h2 <;> exact (Finset.mem_filter.mp h2).2.2 hcap_up
    intro k₁ _ k₂ _ hne
    change Disjoint (chosenSet k₁) (chosenSet k₂)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hdisj_lt hlt
    · exact (hdisj_lt hgt).symm
  -- Handle the empty input directly, then bound all intruder deadlines by epoch `K`.
  by_cases hInil : I = []
  · subst hInil
    have hopt0 : optReward P [] = 0 :=
      Nat.eq_zero_of_le_zero (by simpa using optReward_le_length P [])
    rw [hopt0, Nat.cast_zero]
    positivity
  · have hIpos : 0 < I.length := List.length_pos_of_ne_nil hInil
    set maxEnd : ℝ := (Finset.univ : Finset (Fin I.length)).sup'
      ⟨⟨0, hIpos⟩, Finset.mem_univ _⟩
      (fun idx : Fin I.length ↦ (I.get idx).arrivalTime + P.travelTime)
    set K : ℕ := Int.toNat (max 0 ⌈(maxEnd - conCaCStartTime P xC) / (2 * P.theta * xC)⌉) + 1
    have hK_gt : ∀ idx : Fin I.length,
        (I.get idx).arrivalTime + P.travelTime < conCaCEpochStart P xC K := by
      intro idx
      have hle_max : (I.get idx).arrivalTime + P.travelTime ≤ maxEnd :=
        Finset.le_sup' (f := fun j : Fin I.length ↦ (I.get j).arrivalTime + P.travelTime)
          (Finset.mem_univ idx)
      unfold conCaCEpochStart
      have hnn : 0 ≤ max 0 ⌈(maxEnd - conCaCStartTime P xC) / (2 * P.theta * xC)⌉ :=
        le_max_left _ _
      have hcast : ((K - 1 : ℕ) : ℝ) =
          (max 0 ⌈(maxEnd - conCaCStartTime P xC) / (2 * P.theta * xC)⌉ : ℝ) := by
        dsimp only [K]
        simp only [Nat.add_sub_cancel]
        exact_mod_cast Int.toNat_of_nonneg hnn
      have hge_ceil : (maxEnd - conCaCStartTime P xC) / (2 * P.theta * xC) ≤ ((K - 1 : ℕ) : ℝ) := by
        rw [hcast]
        exact le_trans (Int.le_ceil _) (by exact_mod_cast le_max_right (0 : ℤ) _)
      have hmul : maxEnd - conCaCStartTime P xC ≤ ((K - 1 : ℕ) : ℝ) * (2 * P.theta * xC) :=
        (div_le_iff₀ hT).mp hge_ceil
      have hK_cast : (K : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
        dsimp only [K]; push_cast; ring
      rw [hK_cast]
      linarith
    -- Every lost intruder lies in `unchosenSet k` for some `k < K`.
    have hlost_sub : ∀ idx : Fin I.length, ¬ capturedBy P γ (I.get idx) →
        idx ∈ (Finset.range K).biUnion unchosenSet := by
      intro idx hnotcap
      set u : Intruder P := I.get idx
      set β : ℝ := u.angle
      have habs_le : |β| ≤ P.theta := abs_le.mpr ⟨u.angle_ge, u.angle_le⟩
      set tCrit : ℝ := u.arrivalTime + (1 - (P.rho + |β| * xC * P.v)) / P.v
      have hβxv_le : |β| * xC * P.v ≤ P.theta * xC * P.v := by
        have hxv : 0 ≤ xC * P.v := mul_nonneg (le_of_lt hx0) (le_of_lt hv0)
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right habs_le hxv
      have ht1_lt : conCaCStartTime P xC < tCrit := by
        have hyt1_gt : P.rho + |β| * xC * P.v < intruderRadius P u (conCaCStartTime P xC) := by
          rw [intruderRadius_eq]
          have hu0 : 0 ≤ u.arrivalTime := u.arrivalTime_nonneg
          have h1_gt : P.rho + |β| * xC * P.v < 1 - P.v * conCaCStartTime P xC := by
            unfold conCaCStartTime
            by_cases hmin : 1 ≤ xC + P.r + 2 * P.theta * P.v * xC
            · rw [min_eq_left hmin, sub_self, mul_zero, sub_zero]
              have hρ_lt : P.rho < xC + P.r := by nlinarith
              linarith
            · push Not at hmin
              rw [min_eq_right (le_of_lt hmin)]
              have ht1_pos : 0 < 1 - (xC + P.r + 2 * P.theta * P.v * xC) := sub_pos.mpr hmin
              have hvt1 : P.v * (1 - (xC + P.r + 2 * P.theta * P.v * xC)) <
                  1 - (xC + P.r + 2 * P.theta * P.v * xC) := by
                nlinarith [P.v_lt_one]
              have hρ_lt : P.rho < xC + P.r := by nlinarith
              have hθxv : 0 ≤ P.theta * xC * P.v := by positivity
              linarith
          nlinarith
        rw [intruderRadius_eq] at hyt1_gt
        have hmul : (conCaCStartTime P xC - u.arrivalTime) * P.v <
            1 - (P.rho + |β| * xC * P.v) := by linarith
        have := (lt_div_iff₀ P.v_pos).mpr hmul
        dsimp only [tCrit]
        linarith
      set q : ℝ := (tCrit - conCaCStartTime P xC) / (2 * P.theta * xC)
      have hq_pos : 0 < q := div_pos (sub_pos.mpr ht1_lt) hT
      have hceil_pos : (0 : ℤ) < ⌈q⌉ := Int.ceil_pos.mpr hq_pos
      set k : ℕ := Int.toNat (⌈q⌉ - 1)
      have hk_cast : (k : ℝ) = (⌈q⌉ : ℝ) - 1 := by
        have hnn : 0 ≤ ⌈q⌉ - 1 := by omega
        exact_mod_cast Int.toNat_of_nonneg hnn
      have htk_lt : conCaCEpochStart P xC k < tCrit := by
        unfold conCaCEpochStart
        rw [hk_cast]
        have h1 : (⌈q⌉ : ℝ) - 1 < q := sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one q)
        have h2 := (lt_div_iff₀ hT).mp h1
        linarith
      have htCrit_le : tCrit ≤ conCaCEpochStart P xC (k + 1) := by
        unfold conCaCEpochStart
        push_cast
        rw [hk_cast]
        have h1 : q ≤ (⌈q⌉ : ℝ) := Int.le_ceil q
        have h2 := (div_le_iff₀ hT).mp h1
        linarith
      have hCrit_le_end : tCrit ≤ u.arrivalTime + P.travelTime := by
        rw [ProblemInstance.travelTime_eq]
        dsimp only [tCrit]
        have : 0 ≤ |β| * xC * P.v := by positivity
        have : (1 - (P.rho + |β| * xC * P.v)) / P.v ≤ (1 - P.rho) / P.v :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt P.v_pos)
        linarith
      have hk_lt_K : k < K := by
        have htk_lt_tK : conCaCEpochStart P xC k < conCaCEpochStart P xC K :=
          lt_of_lt_of_le htk_lt (le_trans hCrit_le_end (le_of_lt (hK_gt idx)))
        unfold conCaCEpochStart at htk_lt_tK
        have hcast : (k : ℝ) < (K : ℝ) := by nlinarith
        exact_mod_cast hcast
      -- Show `u` lies in `rightSet k` or `leftSet k`.
      have hy_gt : P.rho + |β| * xC * P.v < intruderRadius P u (conCaCEpochStart P xC k) := by
        rw [intruderRadius_eq]
        have h1 : conCaCEpochStart P xC k - u.arrivalTime <
            (1 - (P.rho + |β| * xC * P.v)) / P.v := by dsimp only [tCrit] at htk_lt; linarith
        have h2 := (lt_div_iff₀ P.v_pos).mp h1
        linarith
      have hCrit_minus_arr : 2 * P.theta * xC ≤ tCrit - u.arrivalTime := by
        dsimp only [tCrit]
        rw [add_sub_cancel_left, le_div_iff₀ P.v_pos]
        linarith
      have hy_le1 : intruderRadius P u (conCaCEpochStart P xC k) ≤ 1 := by
        rw [intruderRadius_eq]
        have harr_le_tk : u.arrivalTime ≤ conCaCEpochStart P xC k := by
          unfold conCaCEpochStart at htCrit_le ⊢
          push_cast at htCrit_le
          linarith
        nlinarith [P.v_pos]
      have hy_up : intruderRadius P u (conCaCEpochStart P xC k) ≤
          xC + P.r + (2 * P.theta - |β|) * P.v * xC := by
        rw [intruderRadius_eq]
        have hdt_ge : tCrit - 2 * P.theta * xC ≤ conCaCEpochStart P xC k := by
          unfold conCaCEpochStart at htCrit_le ⊢
          push_cast at htCrit_le
          linarith
        have hmul_Crit : P.v * (tCrit - u.arrivalTime) = 1 - (P.rho + |β| * xC * P.v) := by
          dsimp only [tCrit]
          rw [add_sub_cancel_left, mul_div_cancel₀ _ (ne_of_gt P.v_pos)]
        have h2β : 2 * |β| * P.v * xC ≤ 2 * P.theta * P.v * xC := by linarith
        nlinarith [P.v_pos]
      have huncap : ¬ capturedUpTo P xC dirs (conCaCEpochStart P xC k) u := by
        rintro ⟨t, htl, htu, htc⟩
        exact hnotcap ((capturedBy_iff P γ u).mpr ⟨t, htl, le_trans htu (min_le_right _ _), htc⟩)
      have hmem_either : idx ∈ rightSet k ∨ idx ∈ leftSet k := by
        by_cases hβ0 : 0 ≤ β
        · left
          simp only [rightSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [abs_of_nonneg hβ0] at hy_gt hy_up
          exact ⟨⟨hβ0, u.angle_le, hy_gt, le_min hy_le1 hy_up⟩, huncap⟩
        · right
          push Not at hβ0
          simp only [leftSet, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [abs_of_neg hβ0] at hy_gt hy_up
          exact ⟨⟨u.angle_ge, hβ0, by linarith,
            le_min hy_le1 (by linarith)⟩, huncap⟩
      have hnot_chosen : idx ∉ chosenSet k := by
        intro hmem
        obtain ⟨t, _, _, htl_arr, htu_arr, htc⟩ := hchosen_cap k idx hmem
        exact hnotcap ((capturedBy_iff P γ u).mpr ⟨t, htl_arr, htu_arr, htc⟩)
      have hmem_unchosen : idx ∈ unchosenSet k := by
        dsimp only [chosenSet, unchosenSet] at hnot_chosen ⊢
        split_ifs at hnot_chosen ⊢ with hd
        · exact hmem_either.resolve_left hnot_chosen
        · exact hmem_either.resolve_right hnot_chosen
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk_lt_K, hmem_unchosen⟩
    -- Accounting chain: `lostCount ≤ ∑ unchosen ≤ ∑ chosen ≤ captureCount`.
    have hlost_le : lostCount P γ I ≤ captureCount P γ I := by
      calc
        lostCount P γ I ≤ ((Finset.range K).biUnion unchosenSet).card :=
          lostCount_le_of_subset P γ I _ hlost_sub
        _ ≤ ∑ k ∈ Finset.range K, (unchosenSet k).card := Finset.card_biUnion_le
        _ ≤ ∑ k ∈ Finset.range K, (chosenSet k).card :=
          Finset.sum_le_sum fun k _ ↦ hunchosen_le k
        _ = ((Finset.range K).biUnion chosenSet).card :=
          (Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ hchosen_disj trivial trivial hne)).symm
        _ ≤ captureCount P γ I := by
          apply card_le_captureCount_of_subset
          intro idx hidx
          rcases Finset.mem_biUnion.mp hidx with ⟨k, _, hk⟩
          obtain ⟨t, _, _, htl_arr, htu_arr, htc⟩ := hchosen_cap k idx hk
          exact (capturedBy_iff P γ (I.get idx)).mpr ⟨t, htl_arr, htu_arr, htc⟩
    have hsum : captureCount P γ I + lostCount P γ I = I.length :=
      captureCount_add_lostCount_eq_length P γ I
    have hopt_le : optReward P I ≤ I.length := optReward_le_length P I
    have hle_nat : optReward P I ≤ 2 * algReward P (conCaCAlg P xC hx0 hx1) I := by
      rw [algReward_eq]
      change optReward P I ≤ 2 * captureCount P γ I
      omega
    exact_mod_cast hle_nat

/-- Corollary of Theorem `thm:CaC`: the competitive ratio of ConCaC is at most `2`. -/
theorem conCaC_competitiveRatio_le_two (P : ProblemInstance) (hv : P.v ≤ conCaCMaxSpeed P)
    {xC : ℝ} (hxL : conCaCMinRadius P ≤ xC) (hxU : xC ≤ conCaCMaxRadius P) :
    algCompetitiveRatio P (conCaCAlg P xC
      (conCaC_radius_props P hv hxL hxU).1 (conCaC_radius_props P hv hxL hxU).2.1) ≤ 2 := by
  simpa using (isCompetitive_iff_algCompetitiveRatio_le P _ (by norm_num : (1 : ℝ) ≤ 2)).mp
    (conCaC_two_competitive P hv hxL hxU)

/-- Corollary of Theorem `thm:CaC`: the problem competitive ratio satisfies `c(P) ≤ 2` whenever
eq. (2) holds. -/
theorem conCaC_problemCompetitiveRatio_le_two (P : ProblemInstance) (hv : P.v ≤ conCaCMaxSpeed P) :
    problemCompetitiveRatio P ≤ 2 := by
  have hne := (conCaC_interval_nonempty_iff P).mp hv
  exact le_trans (problemCompetitiveRatio_le_alg P _)
    (conCaC_competitiveRatio_le_two P hv le_rfl hne.2)

/-- Non-vacuity witness for Theorem `thm:CaC`: concrete instance with `θ = π / 4`, `ρ = 1 / 2`,
`r = 1 / 4`, `v = 1 / 4` satisfies eq. (2) and has a non-empty feasible `x_C` interval. -/
theorem conCaC_nonvacuity :
    ∃ P : ProblemInstance, P.v ≤ conCaCMaxSpeed P ∧
      ∃ xC, conCaCMinRadius P ≤ xC ∧ xC ≤ conCaCMaxRadius P := by
  let P : ProblemInstance := mkConCaCInst (Real.pi / 4) (1 / 2) (1 / 4) (1 / 4)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hv : P.v ≤ conCaCMaxSpeed P := by
    simp only [conCaCMaxSpeed, le_min_iff]
    dsimp [P]
    constructor
    · rw [le_div_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ (by positivity)]
      linarith
  exact ⟨P, hv, conCaCMinRadius P, le_rfl, ((conCaC_interval_nonempty_iff P).mp hv).2⟩

end Papers.arxiv_2110_04667
