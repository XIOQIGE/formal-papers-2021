module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ghermezcheshmeh, Vahid Jamali,
   Haris Gacanin, Nikola Zlatanov, "Parametric Channel Estimation for LoS Dominated Holographic
   Massive MIMO Systems", arXiv:2112.02874 (v2), https://arxiv.org/abs/2112.02874. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Papers.arxiv_2112_02874.ChannelEstimation
public import Papers.arxiv_2112_02874.NearFieldTiles

/-!
# Iterative Channel Estimation (Algorithm 1) and Three-Pilot Initialization

Formalizes Sections 4.2–4.4 (Equations (41)–(54), Algorithm 1, and near-field per-tile extension)
of arXiv:2112.02874v2, together with a joint non-vacuity witness for the full paper pipeline.

## Main declarations

* `Papers.«arxiv-2112.02874».noisyPilot`, `Papers.«arxiv-2112.02874».iterativeStep`:
  noisy pilot model (Equation (41)) and five-pilot coordinate update (Equations (42)–(47)).
* `Papers.«arxiv-2112.02874».algorithm1`, `Papers.«arxiv-2112.02874».algorithm1_iter_le`,
  `Papers.«arxiv-2112.02874».algorithm1_stopping_criterion`,
  `Papers.«arxiv-2112.02874».algorithm1_noiseless_recovers`: Algorithm 1 bounded termination,
  convergence threshold check (Equation (48)), and noiseless exact recovery in `≤ 2` iterations.
* `Papers.«arxiv-2112.02874».activeElemDist1_eq`,
  `Papers.«arxiv-2112.02874».abs_activeElemDist2_sub_linear_le`,
  `Papers.«arxiv-2112.02874».abs_activeElemDist3_sub_linear_le`: exact and first-order
  distance approximations (Equations (50)–(52)) for the three active elements `(0,0)`,
  `(d_r, 0)`, `(0, d_r)`.
* `Papers.«arxiv-2112.02874».initAlpha1Literal`, `Papers.«arxiv-2112.02874».initAlpha1Wrapped`,
  `Papers.«arxiv-2112.02874».initAlpha_wrapped_linear_eq`,
  `Papers.«arxiv-2112.02874».abs_initAlpha_wrapped_exactDist_sub_le`,
  `Papers.«arxiv-2112.02874».initAlpha1Literal_branch_cut_jump`: three-pilot active-element
  phase initialization (Equations (53)–(54)), exact recovery under `d_r < λ / 2`, quantitative
  exact-distance bound, and principal-argument branch-cut analysis.
* `Papers.«arxiv-2112.02874».nearField_algorithm1_coherent_optimal`: Section 4.4 per-tile
  Algorithm 1 recovery combined with `coherentTilePhase`.
* `Papers.«arxiv-2112.02874».joint_paper_hypotheses_inhabited`: non-degenerate concrete witness
  jointly inhabiting all standing, Fraunhofer, active-init, and five-pilot hypotheses.

## Source correspondence

* `main.tex:603-661` (Eq. (41)–(48), Algorithm 1): `noisyPilot`, `iterativeStep`,
  `algorithm1`, `algorithm1_iter_le`, `algorithm1_stopping_criterion`,
  `algorithm1_noiseless_recovers`
* `main.tex:677-706` (Eq. (49)–(54)): `activeElemDist1`, `activeElemDist2`, `activeElemDist3`,
  `activePilotSignal`, `initAlpha1Literal`, `initAlpha2Literal`, `initAlpha1Wrapped`,
  `initAlpha2Wrapped`, `initAlpha_wrapped_linear_eq`, `abs_initAlpha_wrapped_exactDist_sub_le`
* `main.tex:707` (Section 4.4): `nearField_algorithm1_coherent_optimal`

## Formalization notes

Equations (53)–(54) (`main.tex:700-701`) subtract principal complex arguments
`arg y₂ - arg y₁` and `arg y₃ - arg y₁` directly without wrapping modulo `2π`. While this
recovers `(α₁, α₂)` on any unwrapped branch (`initAlpha_literal_linear_eq_of_branch`), crossing
the principal branch cut `(−π, π]` shifts the literal quotient by `±2π / (k₀ d_r)`
(`initAlpha1Literal_branch_cut_jump`), which is resolved for all `d₀ > 0` when `d_r < λ / 2` by
the wrapped phase difference `Complex.arg (y₂ * star y₁)` (`initAlpha_wrapped_linear_eq`).
-/

public section

namespace Papers.arxiv_2112_02874

open scoped NNReal

/-! ### 1. Iterative Channel Estimation Algorithm with Noise (Eq. (41)–(48), Algorithm 1) -/

/-- Equation (41) of the paper: noisy received pilot signal `ŷ(β₁, β₂) = √P_p G^{(ff)}(β₁, β₂) + n`.
-/
noncomputable def noisyPilot (g : LisbtArray) (Pp : ℝ) (F : ℝ≥0)
    (d0 a1 a2 b1 b2 : ℝ) (n : ℂ) : ℂ :=
  noiselessPilot g Pp F d0 a1 a2 b1 b2 + n

theorem noisyPilot_def (g : LisbtArray) (Pp : ℝ) (F : ℝ≥0) (d0 a1 a2 b1 b2 : ℝ) (n : ℂ) :
    noisyPilot g Pp F d0 a1 a2 b1 b2 n = noiselessPilot g Pp F d0 a1 a2 b1 b2 + n := by rfl

lemma noisyPilot_zero (g : LisbtArray) (Pp : ℝ) (F : ℝ≥0) (d0 a1 a2 b1 b2 : ℝ) :
    noisyPilot g Pp F d0 a1 a2 b1 b2 0 = noiselessPilot g Pp F d0 a1 a2 b1 b2 := by
  rw [noisyPilot_def, add_zero]

/-- Single five-pilot iteration step of Algorithm 1 (Equations (42)–(47)), computing `(α̂₁, α̂₂)`
from the pilot signal `y : ℝ → ℝ → ℂ` at `(β̂₁, β̂₂)`, `(β̂₁ ± v, β̂₂)`, and `(β̂₁, β̂₂ ± w)`. -/
noncomputable def iterativeStep (v w : ℝ) (y : ℝ → ℝ → ℂ) (bh1 bh2 : ℝ) : ℝ × ℝ :=
  let y0 := ‖y bh1 bh2‖
  let ypx := ‖y (bh1 + v) bh2‖
  let ymx := ‖y (bh1 - v) bh2‖
  let ypy := ‖y bh1 (bh2 + w)‖
  let ymy := ‖y bh1 (bh2 - w)‖
  (minGapAvg (candPos1 bh1 v ypx y0) (candNeg1 bh1 v ypx y0)
      (candPos2 bh1 v ymx y0) (candNeg2 bh1 v ymx y0),
    minGapAvg (candPos1 bh2 w ypy y0) (candNeg1 bh2 w ypy y0)
      (candPos2 bh2 w ymy y0) (candNeg2 bh2 w ymy y0))

theorem iterativeStep_def (v w : ℝ) (y : ℝ → ℝ → ℂ) (bh1 bh2 : ℝ) :
    iterativeStep v w y bh1 bh2 =
      (minGapAvg
          (candPos1 bh1 v ‖y (bh1 + v) bh2‖ ‖y bh1 bh2‖)
          (candNeg1 bh1 v ‖y (bh1 + v) bh2‖ ‖y bh1 bh2‖)
          (candPos2 bh1 v ‖y (bh1 - v) bh2‖ ‖y bh1 bh2‖)
          (candNeg2 bh1 v ‖y (bh1 - v) bh2‖ ‖y bh1 bh2‖),
        minGapAvg
          (candPos1 bh2 w ‖y bh1 (bh2 + w)‖ ‖y bh1 bh2‖)
          (candNeg1 bh2 w ‖y bh1 (bh2 + w)‖ ‖y bh1 bh2‖)
          (candPos2 bh2 w ‖y bh1 (bh2 - w)‖ ‖y bh1 bh2‖)
          (candNeg2 bh2 w ‖y bh1 (bh2 - w)‖ ‖y bh1 bh2‖)) := by rfl

lemma iterativeStep_noiseless_eq (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky nx ny : ℕ} (hnx : 0 < nx)
    (hny : 0 < ny) (hLx : g.lx = (Kx : ℝ) * g.lam) (hLy : g.ly = (Ky : ℝ) * g.lam)
    {v w a1 a2 bh1 bh2 : ℝ} (hKv : (Kx : ℝ) * v = nx) (hKw : (Ky : ℝ) * w = ny)
    (hx : Real.sin ((Kx : ℝ) * Real.pi * (a1 - bh1)) ≠ 0)
    (hy : Real.sin ((Ky : ℝ) * Real.pi * (a2 - bh2)) ≠ 0)
    (hmx1 : a1 - bh1 ≠ v / 2) (hmx2 : a1 - bh1 ≠ -(v / 2))
    (hmy1 : a2 - bh2 ≠ w / 2) (hmy2 : a2 - bh2 ≠ -(w / 2)) :
    iterativeStep v w (noiselessPilot g Pp F d0 a1 a2) bh1 bh2 = (a1, a2) := by
  have hrec := noiseless_five_pilot_recovery g hPp hF hd0 hnx hny hLx hLy hKv hKw hx hy
    hmx1 hmx2 hmy1 hmy2
  dsimp only at hrec
  rw [iterativeStep_def]
  exact Prod.ext hrec.1 hrec.2

lemma iterativeStep_noiseless_fixed (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky nx ny : ℕ} (hnx : 0 < nx)
    (hny : 0 < ny) (hLx : g.lx = (Kx : ℝ) * g.lam) (hLy : g.ly = (Ky : ℝ) * g.lam)
    {v w a1 a2 : ℝ} (hKv : (Kx : ℝ) * v = nx) (hKw : (Ky : ℝ) * w = ny) :
    iterativeStep v w (noiselessPilot g Pp F d0 a1 a2) a1 a2 = (a1, a2) := by
  have hrec := noiseless_recover_at_exact g hPp hF hd0 hnx hny hLx hLy (a1 := a1) (a2 := a2)
    hKv hKw
  rw [iterativeStep_def]
  exact Prod.ext hrec.2.1 hrec.2.2

/-- Bounded recursive trace for Algorithm 1 returning
`((β̂₁^(k), β̂₂^(k)), (β̂₁^(k-1), β̂₂^(k-1)), k)` from current step `k` and remaining fuel `rem`. -/
noncomputable def algorithm1TraceAux (v w δ : ℝ) (y : ℕ → ℝ → ℝ → ℂ) (Kmax : ℕ) :
    ℕ → ℕ → ℝ → ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℕ
  | k, 0, b1, b2 => ((b1, b2), (b1, b2), k)
  | k, rem + 1, b1, b2 =>
      let k' := k + 1
      let next := iterativeStep v w (y k') b1 b2
      if (next.1 - b1) ^ 2 + (next.2 - b2) ^ 2 < δ ∨ Kmax < k' then
        (next, (b1, b2), k')
      else
        algorithm1TraceAux v w δ y Kmax k' rem next.1 next.2

/-- Full Algorithm 1 execution trace starting from iteration `0` and initial pair `(b10, b20)`. -/
noncomputable def algorithm1Trace (v w δ : ℝ) (y : ℕ → ℝ → ℝ → ℂ) (Kmax : ℕ)
    (b10 b20 : ℝ) : (ℝ × ℝ) × (ℝ × ℝ) × ℕ :=
  algorithm1TraceAux v w δ y Kmax 0 (Kmax + 1) b10 b20

/-- Algorithm 1 (`main.tex:609-626`): iterative channel estimator returning the estimated
parameters `(α̂₁, α̂₂)` and iteration count `k` using `5 * k` pilots. -/
noncomputable def algorithm1 (v w δ : ℝ) (y : ℕ → ℝ → ℝ → ℂ) (Kmax : ℕ)
    (b10 b20 : ℝ) : (ℝ × ℝ) × ℕ :=
  let tr := algorithm1Trace v w δ y Kmax b10 b20
  (tr.1, tr.2.2)

theorem algorithm1Trace_def (v w δ : ℝ) (y : ℕ → ℝ → ℝ → ℂ) (Kmax : ℕ) (b10 b20 : ℝ) :
    algorithm1Trace v w δ y Kmax b10 b20 =
      algorithm1TraceAux v w δ y Kmax 0 (Kmax + 1) b10 b20 := by rfl

theorem algorithm1_def (v w δ : ℝ) (y : ℕ → ℝ → ℝ → ℂ) (Kmax : ℕ) (b10 b20 : ℝ) :
    algorithm1 v w δ y Kmax b10 b20 =
      ((algorithm1Trace v w δ y Kmax b10 b20).1,
        (algorithm1Trace v w δ y Kmax b10 b20).2.2) := by rfl

private lemma algorithm1TraceAux_spec (v w δ : ℝ) (y : ℕ → ℝ → ℝ → ℂ) (Kmax : ℕ) :
    ∀ rem k b1 b2, 1 ≤ rem → k + rem = Kmax + 1 →
      let tr := algorithm1TraceAux v w δ y Kmax k rem b1 b2
      k + 1 ≤ tr.2.2 ∧ tr.2.2 ≤ Kmax + 1 ∧
        ((tr.1.1 - tr.2.1.1) ^ 2 + (tr.1.2 - tr.2.1.2) ^ 2 < δ ∨ Kmax < tr.2.2) := by
  intro rem
  induction rem with
  | zero =>
      intro k b1 b2 hrem _
      exact False.elim (by omega)
  | succ r ih =>
      intro k b1 b2 _ hsum
      dsimp only [algorithm1TraceAux]
      split_ifs with hstop
      · exact ⟨le_rfl, by change k + 1 ≤ Kmax + 1; omega, hstop⟩
      · have hnot : ¬ ((iterativeStep v w (y (k + 1)) b1 b2).1 - b1) ^ 2 +
            ((iterativeStep v w (y (k + 1)) b1 b2).2 - b2) ^ 2 < δ ∧
            ¬ Kmax < k + 1 := by
          simpa [not_or] using hstop
        have hle : k + 1 ≤ Kmax := by omega
        have hr_pos : 1 ≤ r := by omega
        have hres := ih (k + 1) (iterativeStep v w (y (k + 1)) b1 b2).1
          (iterativeStep v w (y (k + 1)) b1 b2).2 hr_pos (by omega)
        exact ⟨by omega, hres.2.1, hres.2.2⟩

/-- Algorithm 1 always performs at least one iteration and at most `K_max + 1` iterations. -/
theorem algorithm1_iter_le (v w δ : ℝ) (y : ℕ → ℝ → ℝ → ℂ) (Kmax : ℕ) (b10 b20 : ℝ) :
    1 ≤ (algorithm1 v w δ y Kmax b10 b20).2 ∧
      (algorithm1 v w δ y Kmax b10 b20).2 ≤ Kmax + 1 := by
  have h := algorithm1TraceAux_spec v w δ y Kmax (Kmax + 1) 0 b10 b20 (by omega) (by omega)
  rw [algorithm1_def, algorithm1Trace_def]
  exact ⟨h.1, h.2.1⟩

/-- Stopping criterion of Algorithm 1 (Equation (48) / Line 5): upon termination at `tr`, either
`(β̂₁^(k) - β̂₁^(k-1))^2 + (β̂₂^(k) - β̂₂^(k-1))^2 < δ` or `k > K_max`. -/
theorem algorithm1_stopping_criterion (v w δ : ℝ) (y : ℕ → ℝ → ℝ → ℂ) (Kmax : ℕ)
    (b10 b20 : ℝ) :
    let tr := algorithm1Trace v w δ y Kmax b10 b20
    (tr.1.1 - tr.2.1.1) ^ 2 + (tr.1.2 - tr.2.1.2) ^ 2 < δ ∨ Kmax < tr.2.2 := by
  have h := algorithm1TraceAux_spec v w δ y Kmax (Kmax + 1) 0 b10 b20 (by omega) (by omega)
  rw [algorithm1Trace_def]
  exact h.2.2

/-- Exact noiseless convergence of Algorithm 1: with zero noise and `0 < δ`, `algorithm1` recovers
`(α₁, α₂)` exactly and terminates in at most `min 2 (K_max + 1)` iterations. -/
theorem algorithm1_noiseless_recovers (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 : ℝ} (hd0 : 0 < d0) {Kx Ky nx ny : ℕ} (hnx : 0 < nx)
    (hny : 0 < ny) (hLx : g.lx = (Kx : ℝ) * g.lam) (hLy : g.ly = (Ky : ℝ) * g.lam)
    {v w δ a1 a2 b10 b20 : ℝ} (hδ : 0 < δ) (hKv : (Kx : ℝ) * v = nx) (hKw : (Ky : ℝ) * w = ny)
    (hx : Real.sin ((Kx : ℝ) * Real.pi * (a1 - b10)) ≠ 0)
    (hy : Real.sin ((Ky : ℝ) * Real.pi * (a2 - b20)) ≠ 0)
    (hmx1 : a1 - b10 ≠ v / 2) (hmx2 : a1 - b10 ≠ -(v / 2))
    (hmy1 : a2 - b20 ≠ w / 2) (hmy2 : a2 - b20 ≠ -(w / 2)) (Kmax : ℕ) :
    let res := algorithm1 v w δ (fun _ ↦ noiselessPilot g Pp F d0 a1 a2) Kmax b10 b20
    res.1 = (a1, a2) ∧ 1 ≤ res.2 ∧ res.2 ≤ min 2 (Kmax + 1) := by
  have h1 := iterativeStep_noiseless_eq g hPp hF hd0 hnx hny hLx hLy hKv hKw hx hy
    hmx1 hmx2 hmy1 hmy2
  have h2 := iterativeStep_noiseless_fixed g hPp hF hd0 hnx hny hLx hLy (a1 := a1) (a2 := a2)
    hKv hKw
  dsimp only
  rw [algorithm1_def, algorithm1Trace_def]
  dsimp only [algorithm1TraceAux]
  rw [h1]
  split_ifs with hstop
  · dsimp only
    exact ⟨rfl, le_rfl, by omega⟩
  · have hge1 : 1 ≤ Kmax := by
      by_contra hlt
      exact hstop (Or.inr (by omega))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hge1
    dsimp only [algorithm1TraceAux]
    rw [h2]
    have hcond : (a1 - a1) ^ 2 + (a2 - a2) ^ 2 < δ ∨ m + 1 < 1 + 1 := by
      left
      simpa using hδ
    simp only [hcond, ↓reduceIte]
    exact ⟨trivial, by omega, by omega⟩

/-! ### 2. Three-Pilot Active-Element Initialization (Eq. (49)–(54)) -/

/-- Distance `d₁` from the user to the active element `A₁` at `(0, 0, 0)`. -/
noncomputable def activeElemDist1 (g : LisbtArray) (d0 theta phi : ℝ) : ℝ :=
  elementDist g d0 theta phi 0 0

/-- Distance `d₂` from the user to the active element `A₂` at `(d_r, 0, 0)`. -/
noncomputable def activeElemDist2 (g : LisbtArray) (d0 theta phi : ℝ) : ℝ :=
  elementDist g d0 theta phi 1 0

/-- Distance `d₃` from the user to the active element `A₃` at `(0, d_r, 0)`. -/
noncomputable def activeElemDist3 (g : LisbtArray) (d0 theta phi : ℝ) : ℝ :=
  elementDist g d0 theta phi 0 1

theorem activeElemDist1_def (g : LisbtArray) (d0 theta phi : ℝ) :
    activeElemDist1 g d0 theta phi = elementDist g d0 theta phi 0 0 := by rfl

theorem activeElemDist2_def (g : LisbtArray) (d0 theta phi : ℝ) :
    activeElemDist2 g d0 theta phi = elementDist g d0 theta phi 1 0 := by rfl

theorem activeElemDist3_def (g : LisbtArray) (d0 theta phi : ℝ) :
    activeElemDist3 g d0 theta phi = elementDist g d0 theta phi 0 1 := by rfl

/-- Equation (50) of the paper: `d₁ = d₀` for `0 ≤ d₀`. -/
theorem activeElemDist1_eq (g : LisbtArray) {d0 : ℝ} (hd0 : 0 ≤ d0) (theta phi : ℝ) :
    activeElemDist1 g d0 theta phi = d0 := by
  rw [activeElemDist1_def, elementDist_eq_alpha]
  simp [Real.sqrt_sq hd0]

private lemma abs_active_unit_sqrt_sub_linear_le {dr d0 c : ℝ} (hdr : 0 < dr)
    (hd0 : 4 * dr ≤ d0) (hc : |c| ≤ 1) :
    |d0 * √(1 + (dr ^ 2 / d0 ^ 2 - 2 * dr * c / d0)) - (d0 - dr * c)| ≤
      113 * dr ^ 2 / (64 * d0) := by
  have hd0_pos : 0 < d0 := by linarith
  set x : ℝ := dr ^ 2 / d0 ^ 2 - 2 * dr * c / d0
  have hx_ge : -1 / 2 ≤ x := by
    have hc_le : c ≤ 1 := (abs_le.mp hc).2
    have h1 : 0 ≤ dr ^ 2 / d0 ^ 2 := by positivity
    have h2 : -1 / 2 ≤ -(2 * dr * c / d0) := by
      have hmul : 2 * dr * c ≤ 2 * dr := by nlinarith
      rw [show -(1 : ℝ) / 2 = -(2 * d0) / (4 * d0) by field_simp [hd0_pos.ne']; norm_num]
      calc
        -(2 * d0) / (4 * d0) ≤ -(2 * (4 * dr)) / (4 * d0) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = -(2 * dr) / d0 := by ring
        _ ≤ -(2 * dr * c) / d0 := div_le_div_of_nonneg_right (by linarith) hd0_pos.le
        _ = -(2 * dr * c / d0) := by ring
    dsimp only [x]
    linarith
  have hx_abs : |x| ≤ 9 * dr / (4 * d0) := by
    have hratio : dr / d0 ≤ 1 / 4 := by
      rw [div_le_iff₀ hd0_pos]
      linarith
    have h1 : |dr ^ 2 / d0 ^ 2| ≤ dr / (4 * d0) := by
      rw [abs_of_nonneg (by positivity)]
      calc
        dr ^ 2 / d0 ^ 2 = (dr / d0) * (dr / d0) := by ring
        _ ≤ (1 / 4) * (dr / d0) := mul_le_mul_of_nonneg_right hratio (by positivity)
        _ = dr / (4 * d0) := by ring
    have h2 : |2 * dr * c / d0| ≤ 2 * dr / d0 := by
      rw [abs_div, abs_of_pos hd0_pos, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hdr]
      calc
        2 * dr * |c| / d0 ≤ 2 * dr * 1 / d0 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity)) hd0_pos.le
        _ = 2 * dr / d0 := by ring
    calc
      |x| ≤ |dr ^ 2 / d0 ^ 2| + |2 * dr * c / d0| := abs_sub _ _
      _ ≤ dr / (4 * d0) + 2 * dr / d0 := add_le_add h1 h2
      _ = 9 * dr / (4 * d0) := by ring
  have hrem_nn : 0 ≤ (1 + x / 2) - √(1 + x) :=
    sub_nonneg.mpr (Real.sqrt_one_add_le (by linarith))
  have hrem_le : (1 + x / 2) - √(1 + x) ≤ x ^ 2 / 4 :=
    sqrt_one_add_sub_linear_le hx_ge
  have hx_sq : x ^ 2 ≤ (9 * dr / (4 * d0)) ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg x]) hx_abs
  have hsplit : d0 * √(1 + x) - (d0 - dr * c) =
      -(d0 * ((1 + x / 2) - √(1 + x))) + dr ^ 2 / (2 * d0) := by
    dsimp only [x]
    field_simp [hd0_pos.ne']
    ring
  have hbound1 : |d0 * ((1 + x / 2) - √(1 + x))| ≤ 81 * dr ^ 2 / (64 * d0) := by
    rw [abs_mul, abs_of_pos hd0_pos, abs_of_nonneg hrem_nn]
    calc
      d0 * ((1 + x / 2) - √(1 + x)) ≤ d0 * (x ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left hrem_le hd0_pos.le
      _ ≤ d0 * ((9 * dr / (4 * d0)) ^ 2 / 4) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hx_sq (by norm_num)) hd0_pos.le
      _ = 81 * dr ^ 2 / (64 * d0) := by
        field_simp [hd0_pos.ne']
        ring
  calc
    |d0 * √(1 + x) - (d0 - dr * c)|
        = |-(d0 * ((1 + x / 2) - √(1 + x))) + dr ^ 2 / (2 * d0)| := by rw [hsplit]
    _ ≤ |-(d0 * ((1 + x / 2) - √(1 + x)))| + |dr ^ 2 / (2 * d0)| := abs_add_le _ _
    _ = |d0 * ((1 + x / 2) - √(1 + x))| + dr ^ 2 / (2 * d0) := by
        rw [abs_neg]
        congr 1
        exact abs_of_nonneg (by positivity)
    _ ≤ 81 * dr ^ 2 / (64 * d0) + dr ^ 2 / (2 * d0) := add_le_add hbound1 le_rfl
    _ = 113 * dr ^ 2 / (64 * d0) := by ring

/-- Equation (51) of the paper: quantitative first-order Taylor error bound for
`d₂ ≈ d₀ - d_r α₁` when `4 d_r ≤ d₀`. -/
theorem abs_activeElemDist2_sub_linear_le (g : LisbtArray) {d0 : ℝ} (hd0 : 4 * g.dr ≤ d0)
    (theta phi : ℝ) :
    |activeElemDist2 g d0 theta phi - (d0 - g.dr * alpha1 theta phi)| ≤
      113 * g.dr ^ 2 / (64 * d0) := by
  have hd0_pos : 0 < d0 := by have := g.hdr; linarith
  rw [activeElemDist2_def, elementDist_eq_scaled_sqrt g hd0_pos]
  simpa using abs_active_unit_sqrt_sub_linear_le g.hdr hd0 (abs_alpha1_le_one theta phi)

/-- Equation (52) of the paper: quantitative first-order Taylor error bound for
`d₃ ≈ d₀ - d_r α₂` when `4 d_r ≤ d₀`. -/
theorem abs_activeElemDist3_sub_linear_le (g : LisbtArray) {d0 : ℝ} (hd0 : 4 * g.dr ≤ d0)
    (theta phi : ℝ) :
    |activeElemDist3 g d0 theta phi - (d0 - g.dr * alpha2 theta phi)| ≤
      113 * g.dr ^ 2 / (64 * d0) := by
  have hd0_pos : 0 < d0 := by have := g.hdr; linarith
  rw [activeElemDist3_def, elementDist_eq_scaled_sqrt g hd0_pos]
  simpa using abs_active_unit_sqrt_sub_linear_le g.hdr hd0 (abs_alpha2_le_one theta phi)

/-- Equation (49) of the paper: received pilot signal `yᵢ = √P_p t_{A_i} + nᵢ` at a single
activated element at distance `d`. -/
noncomputable def activePilotSignal (g : LisbtArray) (Pp : ℝ) (F : ℝ≥0)
    (d : ℝ) (n : ℂ) : ℂ :=
  ((√Pp : ℝ) : ℂ) * elementChannel g F d + n

theorem activePilotSignal_def (g : LisbtArray) (Pp : ℝ) (F : ℝ≥0) (d : ℝ) (n : ℂ) :
    activePilotSignal g Pp F d n = ((√Pp : ℝ) : ℂ) * elementChannel g F d + n := by rfl

/-- Literal Equation (53) (`main.tex:700`): `(arg y₂ - arg y₁) / (k₀ d_r)`. -/
noncomputable def initAlpha1Literal (g : LisbtArray) (y1 y2 : ℂ) : ℝ :=
  (Complex.arg y2 - Complex.arg y1) / (g.k0 * g.dr)

/-- Literal Equation (54) (`main.tex:701`): `(arg y₃ - arg y₁) / (k₀ d_r)`. -/
noncomputable def initAlpha2Literal (g : LisbtArray) (y1 y3 : ℂ) : ℝ :=
  (Complex.arg y3 - Complex.arg y1) / (g.k0 * g.dr)

/-- Wrapped phase-difference estimator `arg(y₂ * star y₁) / (k₀ d_r)` avoiding `2π` branch-cut
jumps across `(-π, π]`. -/
noncomputable def initAlpha1Wrapped (g : LisbtArray) (y1 y2 : ℂ) : ℝ :=
  Complex.arg (y2 * star y1) / (g.k0 * g.dr)

/-- Wrapped phase-difference estimator `arg(y₃ * star y₁) / (k₀ d_r)` avoiding `2π` branch-cut
jumps across `(-π, π]`. -/
noncomputable def initAlpha2Wrapped (g : LisbtArray) (y1 y3 : ℂ) : ℝ :=
  Complex.arg (y3 * star y1) / (g.k0 * g.dr)

theorem initAlpha1Literal_def (g : LisbtArray) (y1 y2 : ℂ) :
    initAlpha1Literal g y1 y2 = (Complex.arg y2 - Complex.arg y1) / (g.k0 * g.dr) := by rfl

theorem initAlpha2Literal_def (g : LisbtArray) (y1 y3 : ℂ) :
    initAlpha2Literal g y1 y3 = (Complex.arg y3 - Complex.arg y1) / (g.k0 * g.dr) := by rfl

theorem initAlpha1Wrapped_def (g : LisbtArray) (y1 y2 : ℂ) :
    initAlpha1Wrapped g y1 y2 = Complex.arg (y2 * star y1) / (g.k0 * g.dr) := by rfl

theorem initAlpha2Wrapped_def (g : LisbtArray) (y1 y3 : ℂ) :
    initAlpha2Wrapped g y1 y3 = Complex.arg (y3 * star y1) / (g.k0 * g.dr) := by rfl

private lemma arg_activePilot_pair_eq (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {dA dB : ℝ} (hdA : 0 < dA) (hdB : 0 < dB)
    (hphase : |g.k0 * (dA - dB)| < Real.pi) :
    Complex.arg (activePilotSignal g Pp F dB 0 * star (activePilotSignal g Pp F dA 0)) =
      g.k0 * (dA - dB) := by
  let rA : ℝ := √Pp * (g.lam * √(F : ℝ) / (4 * Real.pi * dA))
  let rB : ℝ := √Pp * (g.lam * √(F : ℝ) / (4 * Real.pi * dB))
  have hrA : 0 < rA := by
    have hF' : (0 : ℝ) < F := hF
    have hlam := g.hlam
    dsimp only [rA]
    positivity
  have hrB : 0 < rB := by
    have hF' : (0 : ℝ) < F := hF
    have hlam := g.hlam
    dsimp only [rB]
    positivity
  have hyA : activePilotSignal g Pp F dA 0 =
      ((rA : ℝ) : ℂ) * Complex.exp (-((g.k0 * dA : ℝ) : ℂ) * Complex.I) := by
    rw [activePilotSignal_def, add_zero, elementChannel_def]
    dsimp only [rA]
    push_cast
    ring
  have hyB : activePilotSignal g Pp F dB 0 =
      ((rB : ℝ) : ℂ) * Complex.exp (-((g.k0 * dB : ℝ) : ℂ) * Complex.I) := by
    rw [activePilotSignal_def, add_zero, elementChannel_def]
    dsimp only [rB]
    push_cast
    ring
  have hstar : star (activePilotSignal g Pp F dA 0) =
      ((rA : ℝ) : ℂ) * Complex.exp (((g.k0 * dA : ℝ) : ℂ) * Complex.I) := by
    rw [hyA, Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
  have hprod : activePilotSignal g Pp F dB 0 * star (activePilotSignal g Pp F dA 0) =
      ((rB * rA : ℝ) : ℂ) * Complex.exp (((g.k0 * (dA - dB) : ℝ) : ℂ) * Complex.I) := by
    rw [hyB, hstar]
    have hexp : Complex.exp (-((g.k0 * dB : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((g.k0 * dA : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((g.k0 * (dA - dB) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      ((rB : ℝ) : ℂ) * Complex.exp (-((g.k0 * dB : ℝ) : ℂ) * Complex.I) *
          (((rA : ℝ) : ℂ) * Complex.exp (((g.k0 * dA : ℝ) : ℂ) * Complex.I))
          = ((rB * rA : ℝ) : ℂ) *
              (Complex.exp (-((g.k0 * dB : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((g.k0 * dA : ℝ) : ℂ) * Complex.I)) := by
            push_cast; ring
      _ = ((rB * rA : ℝ) : ℂ) * Complex.exp (((g.k0 * (dA - dB) : ℝ) : ℂ) * Complex.I) := by
            rw [hexp]
  rw [hprod, Complex.arg_real_mul _ (mul_pos hrB hrA), Complex.arg_exp_mul_I]
  have hmem : g.k0 * (dA - dB) ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hab := abs_lt.mp hphase
    exact ⟨hab.1, hab.2.le⟩
  exact (toIocMod_eq_self Real.two_pi_pos (a := -Real.pi)).mpr ⟨hmem.1, by linarith [hmem.2]⟩

/-- Exact noiseless recovery of `(α₁, α₂)` using the wrapped three-pilot active-element phase
estimators under the linearized Equations (50)–(52) whenever `d_r < λ / 2` and `d_r < d₀`. -/
theorem initAlpha_wrapped_linear_eq (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 theta phi : ℝ} (hd0 : g.dr < d0) (hdr : g.dr < g.lam / 2) :
    let y1 := activePilotSignal g Pp F d0 0
    let y2 := activePilotSignal g Pp F (d0 - g.dr * alpha1 theta phi) 0
    let y3 := activePilotSignal g Pp F (d0 - g.dr * alpha2 theta phi) 0
    initAlpha1Wrapped g y1 y2 = alpha1 theta phi ∧
      initAlpha2Wrapped g y1 y3 = alpha2 theta phi := by
  have hd0_pos : 0 < d0 := lt_trans g.hdr hd0
  have hd2_pos : 0 < d0 - g.dr * alpha1 theta phi := by
    have ha1 := (abs_le.mp (abs_alpha1_le_one theta phi)).2
    have hmul : g.dr * alpha1 theta phi ≤ g.dr := by nlinarith [g.hdr]
    linarith
  have hd3_pos : 0 < d0 - g.dr * alpha2 theta phi := by
    have ha2 := (abs_le.mp (abs_alpha2_le_one theta phi)).2
    have hmul : g.dr * alpha2 theta phi ≤ g.dr := by nlinarith [g.hdr]
    linarith
  have hkdr : g.k0 * g.dr < Real.pi := by
    rw [LisbtArray.k0_def]
    calc
      (2 * Real.pi / g.lam) * g.dr = 2 * Real.pi * (g.dr / g.lam) := by ring
      _ < 2 * Real.pi * (1 / 2) := by
          refine mul_lt_mul_of_pos_left ?_ Real.two_pi_pos
          rw [div_lt_iff₀ g.hlam]
          linarith
      _ = Real.pi := by ring
  have hkdr_pos : g.k0 * g.dr ≠ 0 := (mul_pos g.k0_pos g.hdr).ne'
  have hp1 : |g.k0 * (d0 - (d0 - g.dr * alpha1 theta phi))| < Real.pi := by
    rw [show d0 - (d0 - g.dr * alpha1 theta phi) = g.dr * alpha1 theta phi by ring,
      show g.k0 * (g.dr * alpha1 theta phi) = (g.k0 * g.dr) * alpha1 theta phi by ring,
      abs_mul, abs_of_pos (mul_pos g.k0_pos g.hdr)]
    calc
      (g.k0 * g.dr) * |alpha1 theta phi| ≤ (g.k0 * g.dr) * 1 :=
        mul_le_mul_of_nonneg_left (abs_alpha1_le_one theta phi) (mul_pos g.k0_pos g.hdr).le
      _ < Real.pi := by linarith
  have hp2 : |g.k0 * (d0 - (d0 - g.dr * alpha2 theta phi))| < Real.pi := by
    rw [show d0 - (d0 - g.dr * alpha2 theta phi) = g.dr * alpha2 theta phi by ring,
      show g.k0 * (g.dr * alpha2 theta phi) = (g.k0 * g.dr) * alpha2 theta phi by ring,
      abs_mul, abs_of_pos (mul_pos g.k0_pos g.hdr)]
    calc
      (g.k0 * g.dr) * |alpha2 theta phi| ≤ (g.k0 * g.dr) * 1 :=
        mul_le_mul_of_nonneg_left (abs_alpha2_le_one theta phi) (mul_pos g.k0_pos g.hdr).le
      _ < Real.pi := by linarith
  dsimp only
  rw [initAlpha1Wrapped_def, initAlpha2Wrapped_def,
    arg_activePilot_pair_eq g hPp hF hd0_pos hd2_pos hp1,
    arg_activePilot_pair_eq g hPp hF hd0_pos hd3_pos hp2,
    sub_sub_cancel, sub_sub_cancel, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_div_cancel_left₀ _ hkdr_pos, mul_div_cancel_left₀ _ hkdr_pos⟩

/-- Exact quantitative error bound for the wrapped three-pilot active-element estimators using the
true 3D Euclidean distances `d₁, d₂, d₃` whenever `4 d_r ≤ d₀` and `d_r < λ / 2`. -/
theorem abs_initAlpha_wrapped_exactDist_sub_le (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 : ℝ} (hd0 : 4 * g.dr ≤ d0) (hdr : g.dr < g.lam / 2)
    (theta phi : ℝ) :
    let y1 := activePilotSignal g Pp F (activeElemDist1 g d0 theta phi) 0
    let y2 := activePilotSignal g Pp F (activeElemDist2 g d0 theta phi) 0
    let y3 := activePilotSignal g Pp F (activeElemDist3 g d0 theta phi) 0
    |initAlpha1Wrapped g y1 y2 - alpha1 theta phi| ≤ 113 * g.dr / (64 * d0) ∧
      |initAlpha2Wrapped g y1 y3 - alpha2 theta phi| ≤ 113 * g.dr / (64 * d0) := by
  have hdr_pos : 0 < g.dr := g.hdr
  have hd0_pos : 0 < d0 := by linarith
  have hd1_eq : activeElemDist1 g d0 theta phi = d0 := activeElemDist1_eq g hd0_pos.le theta phi
  have hd2_bound := abs_activeElemDist2_sub_linear_le g hd0 theta phi
  have hd3_bound := abs_activeElemDist3_sub_linear_le g hd0 theta phi
  have hd2_pos : 0 < activeElemDist2 g d0 theta phi := by
    have ha1 := (abs_le.mp (abs_alpha1_le_one theta phi)).2
    have hlow := (abs_le.mp hd2_bound).1
    have hdr_le : g.dr ≤ d0 / 4 := by linarith
    have hmul : g.dr * alpha1 theta phi ≤ g.dr := by nlinarith
    have hquad : 113 * g.dr ^ 2 / (64 * d0) ≤ 113 * g.dr / 256 := by
      calc
        113 * g.dr ^ 2 / (64 * d0) = (113 * g.dr / 64) * (g.dr / d0) := by ring
        _ ≤ (113 * g.dr / 64) * (1 / 4) :=
          mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hd0_pos]; linarith) (by positivity)
        _ = 113 * g.dr / 256 := by ring
    linarith
  have hd3_pos : 0 < activeElemDist3 g d0 theta phi := by
    have ha2 := (abs_le.mp (abs_alpha2_le_one theta phi)).2
    have hlow := (abs_le.mp hd3_bound).1
    have hdr_le : g.dr ≤ d0 / 4 := by linarith
    have hmul : g.dr * alpha2 theta phi ≤ g.dr := by nlinarith
    have hquad : 113 * g.dr ^ 2 / (64 * d0) ≤ 113 * g.dr / 256 := by
      calc
        113 * g.dr ^ 2 / (64 * d0) = (113 * g.dr / 64) * (g.dr / d0) := by ring
        _ ≤ (113 * g.dr / 64) * (1 / 4) :=
          mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hd0_pos]; linarith) (by positivity)
        _ = 113 * g.dr / 256 := by ring
    linarith
  have htri2 : |activeElemDist1 g d0 theta phi - activeElemDist2 g d0 theta phi| ≤ g.dr := by
    rw [activeElemDist1_def, activeElemDist2_def, elementDist_def, elementDist_def]
    calc
      |dist (userPos d0 theta phi) (elementPos g 0 0) -
          dist (userPos d0 theta phi) (elementPos g 1 0)|
          = |dist (elementPos g 0 0) (userPos d0 theta phi) -
              dist (elementPos g 1 0) (userPos d0 theta phi)| := by
            rw [dist_comm (userPos d0 theta phi), dist_comm (userPos d0 theta phi)]
      _ ≤ dist (elementPos g 0 0) (elementPos g 1 0) := abs_dist_sub_le _ _ _
      _ = ‖elementPos g 0 0 - elementPos g 1 0‖ := dist_eq_norm _ _
      _ = g.dr := by
          have hsq : ‖elementPos g 0 0 - elementPos g 1 0‖ ^ 2 = g.dr ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            simp [elementPos_apply]
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq g.hdr.le]
  have htri3 : |activeElemDist1 g d0 theta phi - activeElemDist3 g d0 theta phi| ≤ g.dr := by
    rw [activeElemDist1_def, activeElemDist3_def, elementDist_def, elementDist_def]
    calc
      |dist (userPos d0 theta phi) (elementPos g 0 0) -
          dist (userPos d0 theta phi) (elementPos g 0 1)|
          = |dist (elementPos g 0 0) (userPos d0 theta phi) -
              dist (elementPos g 0 1) (userPos d0 theta phi)| := by
            rw [dist_comm (userPos d0 theta phi), dist_comm (userPos d0 theta phi)]
      _ ≤ dist (elementPos g 0 0) (elementPos g 0 1) := abs_dist_sub_le _ _ _
      _ = ‖elementPos g 0 0 - elementPos g 0 1‖ := dist_eq_norm _ _
      _ = g.dr := by
          have hsq : ‖elementPos g 0 0 - elementPos g 0 1‖ ^ 2 = g.dr ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
            simp [elementPos_apply]
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq g.hdr.le]
  have hkdr : g.k0 * g.dr < Real.pi := by
    rw [LisbtArray.k0_def]
    calc
      (2 * Real.pi / g.lam) * g.dr = 2 * Real.pi * (g.dr / g.lam) := by ring
      _ < 2 * Real.pi * (1 / 2) := by
          refine mul_lt_mul_of_pos_left ?_ Real.two_pi_pos
          rw [div_lt_iff₀ g.hlam]
          linarith
      _ = Real.pi := by ring
  have hp2 : |g.k0 * (activeElemDist1 g d0 theta phi - activeElemDist2 g d0 theta phi)| <
      Real.pi := by
    rw [abs_mul, abs_of_pos g.k0_pos]
    calc
      g.k0 * |activeElemDist1 g d0 theta phi - activeElemDist2 g d0 theta phi| ≤ g.k0 * g.dr :=
        mul_le_mul_of_nonneg_left htri2 g.k0_pos.le
      _ < Real.pi := hkdr
  have hp3 : |g.k0 * (activeElemDist1 g d0 theta phi - activeElemDist3 g d0 theta phi)| <
      Real.pi := by
    rw [abs_mul, abs_of_pos g.k0_pos]
    calc
      g.k0 * |activeElemDist1 g d0 theta phi - activeElemDist3 g d0 theta phi| ≤ g.k0 * g.dr :=
        mul_le_mul_of_nonneg_left htri3 g.k0_pos.le
      _ < Real.pi := hkdr
  have hkdr_ne : g.k0 * g.dr ≠ 0 := (mul_pos g.k0_pos g.hdr).ne'
  have hdr_ne : g.dr ≠ 0 := g.hdr.ne'
  dsimp only
  rw [initAlpha1Wrapped_def, initAlpha2Wrapped_def,
    arg_activePilot_pair_eq g hPp hF (by rw [hd1_eq]; exact hd0_pos) hd2_pos hp2,
    arg_activePilot_pair_eq g hPp hF (by rw [hd1_eq]; exact hd0_pos) hd3_pos hp3, hd1_eq]
  have he1 : g.k0 * (d0 - activeElemDist2 g d0 theta phi) / (g.k0 * g.dr) - alpha1 theta phi =
      -((activeElemDist2 g d0 theta phi - (d0 - g.dr * alpha1 theta phi)) / g.dr) := by
    have hk0_ne : g.k0 ≠ 0 := g.k0_pos.ne'
    field_simp [hk0_ne, hdr_ne]
    ring
  have he2 : g.k0 * (d0 - activeElemDist3 g d0 theta phi) / (g.k0 * g.dr) - alpha2 theta phi =
      -((activeElemDist3 g d0 theta phi - (d0 - g.dr * alpha2 theta phi)) / g.dr) := by
    have hk0_ne : g.k0 ≠ 0 := g.k0_pos.ne'
    field_simp [hk0_ne, hdr_ne]
    ring
  constructor
  · rw [he1, abs_neg, abs_div, abs_of_pos g.hdr]
    calc
      |activeElemDist2 g d0 theta phi - (d0 - g.dr * alpha1 theta phi)| / g.dr
          ≤ (113 * g.dr ^ 2 / (64 * d0)) / g.dr :=
            div_le_div_of_nonneg_right hd2_bound g.hdr.le
      _ = 113 * g.dr / (64 * d0) := by field_simp [hdr_ne]
  · rw [he2, abs_neg, abs_div, abs_of_pos g.hdr]
    calc
      |activeElemDist3 g d0 theta phi - (d0 - g.dr * alpha2 theta phi)| / g.dr
          ≤ (113 * g.dr ^ 2 / (64 * d0)) / g.dr :=
            div_le_div_of_nonneg_right hd3_bound g.hdr.le
      _ = 113 * g.dr / (64 * d0) := by field_simp [hdr_ne]

/-- Exact recovery for literal Equations (53)–(54) when both phases `-k₀ d₁` and `-k₀ dᵢ` share a
common `2π`-shift `2 k π` inside the principal branch `(-π, π]`. -/
theorem initAlpha_literal_linear_eq_of_branch (g : LisbtArray) {Pp : ℝ} (hPp : 0 < Pp)
    {F : ℝ≥0} (hF : 0 < F) {d0 theta phi : ℝ} (hd0 : g.dr < d0) (k : ℤ)
    (h1 : -g.k0 * d0 - (k : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi)
    (h2 : -g.k0 * (d0 - g.dr * alpha1 theta phi) - (k : ℝ) * (2 * Real.pi) ∈
      Set.Ioc (-Real.pi) Real.pi)
    (h3 : -g.k0 * (d0 - g.dr * alpha2 theta phi) - (k : ℝ) * (2 * Real.pi) ∈
      Set.Ioc (-Real.pi) Real.pi) :
    let y1 := activePilotSignal g Pp F d0 0
    let y2 := activePilotSignal g Pp F (d0 - g.dr * alpha1 theta phi) 0
    let y3 := activePilotSignal g Pp F (d0 - g.dr * alpha2 theta phi) 0
    initAlpha1Literal g y1 y2 = alpha1 theta phi ∧
      initAlpha2Literal g y1 y3 = alpha2 theta phi := by
  have hd0_pos : 0 < d0 := lt_trans g.hdr hd0
  have hd2_pos : 0 < d0 - g.dr * alpha1 theta phi := by
    have ha1 := (abs_le.mp (abs_alpha1_le_one theta phi)).2
    have hmul : g.dr * alpha1 theta phi ≤ g.dr := by nlinarith [g.hdr]
    linarith
  have hd3_pos : 0 < d0 - g.dr * alpha2 theta phi := by
    have ha2 := (abs_le.mp (abs_alpha2_le_one theta phi)).2
    have hmul : g.dr * alpha2 theta phi ≤ g.dr := by nlinarith [g.hdr]
    linarith
  have harg : ∀ {d : ℝ} (hd : 0 < d)
      (hm : -g.k0 * d - (k : ℝ) * (2 * Real.pi) ∈ Set.Ioc (-Real.pi) Real.pi),
      Complex.arg (activePilotSignal g Pp F d 0) = -g.k0 * d - (k : ℝ) * (2 * Real.pi) := by
    intro d hd hm
    let r : ℝ := √Pp * (g.lam * √(F : ℝ) / (4 * Real.pi * d))
    have hr : 0 < r := by
      have hF' : (0 : ℝ) < F := hF
      have hlam := g.hlam
      dsimp only [r]
      positivity
    have hy : activePilotSignal g Pp F d 0 =
        ((r : ℝ) : ℂ) * Complex.exp (((-g.k0 * d - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) *
          Complex.I) := by
      rw [activePilotSignal_def, add_zero, elementChannel_def]
      have hexp : Complex.exp (-((g.k0 * d : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-g.k0 * d - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
        rw [show ((-g.k0 * d - (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
          (-((g.k0 * d : ℝ) : ℂ) * Complex.I) +
            ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp]
      dsimp only [r]
      push_cast
      ring
    rw [hy, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos (a := -Real.pi)).mpr ⟨hm.1, by linarith [hm.2]⟩
  have hk0_ne : g.k0 ≠ 0 := g.k0_pos.ne'
  have hdr_ne : g.dr ≠ 0 := g.hdr.ne'
  dsimp only
  rw [initAlpha1Literal_def, initAlpha2Literal_def, harg hd0_pos h1, harg hd2_pos h2,
    harg hd3_pos h3]
  constructor <;> field_simp [hk0_ne, hdr_ne] <;> ring

/-- Discrepancy example for literal Equations (53)–(54) (`main.tex:700-701`): at
`d₀ = 200 + λ / 2 = 200.005 m` on `table1Array` (satisfying both `4 d_r ≤ d₀` and Fraunhofer
`2 D_ITS^2 / λ ≤ d₀`), `α₁ = 1/2` gives `arg y₁ = π` while `arg y₂ ≈ -3π / 4` crosses the
principal branch cut `(-π, π]`. On exact 3D distances (`activeElemDist1`, `activeElemDist2`),
`initAlpha1Literal < -7/2` whereas `initAlpha1Wrapped` stays within `113 d_r / (64 d₀)` of `1/2`;
on linearized distances `d₀ - d_r α₁`, `initAlpha1Literal = -7/2` while `initAlpha1Wrapped = 1/2`.
-/
theorem initAlpha1Literal_branch_cut_jump :
    let d0 := 200 + table1Array.lam / 2
    let theta := Real.pi / 6
    let phi := (0 : ℝ)
    let y1 := activePilotSignal table1Array 1 1 (activeElemDist1 table1Array d0 theta phi) 0
    let y2Exact := activePilotSignal table1Array 1 1
      (activeElemDist2 table1Array d0 theta phi) 0
    let y2Lin := activePilotSignal table1Array 1 1 (d0 - table1Array.dr * alpha1 theta phi) 0
    4 * table1Array.dr ≤ d0 ∧
      2 * table1Array.diagSq / table1Array.lam ≤ d0 ∧
      initAlpha1Literal table1Array y1 y2Exact < -(7 / 2) ∧
      initAlpha1Literal table1Array y1 y2Exact ≠ alpha1 theta phi ∧
      |initAlpha1Wrapped table1Array y1 y2Exact - alpha1 theta phi| ≤
        113 * table1Array.dr / (64 * d0) ∧
      initAlpha1Literal table1Array y1 y2Lin = -(7 / 2) ∧
      initAlpha1Literal table1Array y1 y2Lin ≠ alpha1 theta phi ∧
      initAlpha1Wrapped table1Array y1 y2Lin = alpha1 theta phi := by
  have ha1 : alpha1 (Real.pi / 6) 0 = 1 / 2 := by
    rw [alpha1_def, Real.sin_pi_div_six, Real.cos_zero, mul_one]
  have hk0 : table1Array.k0 = 200 * Real.pi := by
    rw [LisbtArray.k0_def, table1Array_lam]
    ring
  have hdr : table1Array.dr = 1 / 400 := by norm_num [table1Array_dr]
  have hlam : table1Array.lam = 1 / 100 := by norm_num [table1Array_lam]
  have hd0_val : 200 + table1Array.lam / 2 = (200 + 1 / 200 : ℝ) := by
    rw [hlam]
    norm_num
  have h4dr : 4 * table1Array.dr ≤ 200 + table1Array.lam / 2 := by
    norm_num [table1Array_dr, table1Array_lam]
  have hff : 2 * table1Array.diagSq / table1Array.lam ≤ 200 + table1Array.lam / 2 := by
    rw [LisbtArray.diagSq_def, LisbtArray.lx_def, LisbtArray.ly_def, LisbtArray.mx_def,
      LisbtArray.my_def, table1Array_hx, table1Array_hy]
    norm_num [table1Array_dr, table1Array_lam]
  have hd0_pos : 0 < 200 + table1Array.lam / 2 := by
    rw [hd0_val]
    norm_num
  have hd1 : activeElemDist1 table1Array (200 + table1Array.lam / 2) (Real.pi / 6) 0 =
      200 + table1Array.lam / 2 := activeElemDist1_eq table1Array hd0_pos.le _ _
  have hwrap_exact := (abs_initAlpha_wrapped_exactDist_sub_le table1Array (Pp := 1) (F := 1)
    (by norm_num) (by norm_num) h4dr (by norm_num [table1Array_dr, table1Array_lam])
    (Real.pi / 6) 0).1
  have hwrap_lin := (initAlpha_wrapped_linear_eq table1Array (Pp := 1) (F := 1) (by norm_num)
    (by norm_num) (d0 := 200 + table1Array.lam / 2) (theta := Real.pi / 6) (phi := 0)
    (by norm_num [table1Array_dr, table1Array_lam])
    (by norm_num [table1Array_dr, table1Array_lam])).1
  have hd2Lin_val : 200 + table1Array.lam / 2 - table1Array.dr * alpha1 (Real.pi / 6) 0 =
      200 + 1 / 200 - 1 / 800 := by
    rw [ha1, hd0_val, hdr]
    ring
  have hd2Lin_pos : 0 < 200 + table1Array.lam / 2 -
      table1Array.dr * alpha1 (Real.pi / 6) 0 := by
    rw [hd2Lin_val]
    norm_num
  have harg1 : Complex.arg (activePilotSignal table1Array 1 1
      (activeElemDist1 table1Array (200 + table1Array.lam / 2) (Real.pi / 6) 0) 0) =
      Real.pi := by
    rw [hd1]
    let r1 : ℝ := √1 * (table1Array.lam * √((1 : ℝ≥0) : ℝ) /
      (4 * Real.pi * (200 + table1Array.lam / 2)))
    have hr1 : 0 < r1 := by have := table1Array.hlam; dsimp only [r1]; positivity
    have hy1 : activePilotSignal table1Array 1 1 (200 + table1Array.lam / 2) 0 =
        ((r1 : ℝ) : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      rw [activePilotSignal_def, add_zero, elementChannel_def]
      have hk : -(table1Array.k0 * (200 + table1Array.lam / 2)) =
          -Real.pi + ((-20000 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hk0, hd0_val]
        push_cast
        ring
      have hexp : Complex.exp (-((table1Array.k0 * (200 + table1Array.lam / 2) : ℝ) : ℂ) *
          Complex.I) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
        rw [show -((table1Array.k0 * (200 + table1Array.lam / 2) : ℝ) : ℂ) * Complex.I =
          ((-(table1Array.k0 * (200 + table1Array.lam / 2)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, hk]
        push_cast
        rw [add_mul, Complex.exp_add,
          show (-20000 : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
            ((-20000 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one, neg_mul, Complex.exp_neg,
          Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hexp]
      dsimp only [r1]
      push_cast
      ring
    rw [hy1, Complex.arg_real_mul _ hr1, Complex.exp_pi_mul_I, Complex.arg_neg_one]
  have harg2Lin : Complex.arg (activePilotSignal table1Array 1 1
      (200 + table1Array.lam / 2 - table1Array.dr * alpha1 (Real.pi / 6) 0) 0) =
      -(3 * Real.pi / 4) := by
    let r2 : ℝ := √1 * (table1Array.lam * √((1 : ℝ≥0) : ℝ) /
      (4 * Real.pi * (200 + table1Array.lam / 2 - table1Array.dr * alpha1 (Real.pi / 6) 0)))
    have hr2 : 0 < r2 := by have := table1Array.hlam; dsimp only [r2]; positivity
    have hy2 : activePilotSignal table1Array 1 1
        (200 + table1Array.lam / 2 - table1Array.dr * alpha1 (Real.pi / 6) 0) 0 =
        ((r2 : ℝ) : ℂ) * Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
      rw [activePilotSignal_def, add_zero, elementChannel_def]
      have harg_eq : -table1Array.k0 *
          (200 + table1Array.lam / 2 - table1Array.dr * alpha1 (Real.pi / 6) 0) =
          -(3 * Real.pi / 4) + ((-20000 : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [hk0, hd2Lin_val]
        push_cast
        ring
      have hexp : Complex.exp (-((table1Array.k0 * (200 + table1Array.lam / 2 -
          table1Array.dr * alpha1 (Real.pi / 6) 0) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
        rw [show -((table1Array.k0 * (200 + table1Array.lam / 2 -
            table1Array.dr * alpha1 (Real.pi / 6) 0) : ℝ) : ℂ) * Complex.I =
          ((-table1Array.k0 * (200 + table1Array.lam / 2 -
            table1Array.dr * alpha1 (Real.pi / 6) 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          harg_eq]
        push_cast
        rw [add_mul, Complex.exp_add,
          show (-20000 : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
            ((-20000 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp]
      dsimp only [r2]
      push_cast
      ring
    rw [hy2, Complex.arg_real_mul _ hr2, Complex.arg_exp_mul_I]
    have hmem : -(3 * Real.pi / 4) ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact (toIocMod_eq_self Real.two_pi_pos (a := -Real.pi)).mpr ⟨hmem.1, by linarith [hmem.2]⟩
  set d2Ex := activeElemDist2 table1Array (200 + table1Array.lam / 2) (Real.pi / 6) 0
  set d2Lin := 200 + table1Array.lam / 2 - table1Array.dr * alpha1 (Real.pi / 6) 0
  have hd2_gt : d2Lin < d2Ex := by
    have hd2Ex_eq : d2Ex = √((200 + table1Array.lam / 2) ^ 2 + table1Array.dr ^ 2 -
        2 * (200 + table1Array.lam / 2) * table1Array.dr * (1 / 2)) := by
      dsimp only [d2Ex]
      rw [activeElemDist2_def, elementDist_eq_alpha, ha1, alpha2_def, Real.sin_zero, mul_zero,
        mul_zero, add_zero]
      ring_nf
    have hsq_lt : d2Lin ^ 2 < (200 + table1Array.lam / 2) ^ 2 + table1Array.dr ^ 2 -
        2 * (200 + table1Array.lam / 2) * table1Array.dr * (1 / 2) := by
      rw [hd2Lin_val, hd0_val, hdr]
      norm_num
    rw [hd2Ex_eq, ← Real.sqrt_sq hd2Lin_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hd2_ub : d2Ex - d2Lin ≤
      113 * table1Array.dr ^ 2 / (64 * (200 + table1Array.lam / 2)) := by
    have hbd := abs_activeElemDist2_sub_linear_le table1Array h4dr (Real.pi / 6) 0
    exact (abs_le.mp hbd).2
  have hd2Ex_pos : 0 < d2Ex := lt_trans hd2Lin_pos hd2_gt
  let eps : ℝ := table1Array.k0 * (d2Ex - d2Lin)
  have heps_pos : 0 < eps := mul_pos table1Array.k0_pos (sub_pos.mpr hd2_gt)
  have heps_lt : eps < Real.pi / 4 := by
    have h1 : eps ≤ table1Array.k0 *
        (113 * table1Array.dr ^ 2 / (64 * (200 + table1Array.lam / 2))) :=
      mul_le_mul_of_nonneg_left hd2_ub table1Array.k0_pos.le
    rw [hk0, hdr, hd0_val] at h1
    linarith [Real.pi_pos]
  have harg2Exact : Complex.arg (activePilotSignal table1Array 1 1 d2Ex 0) =
      -(3 * Real.pi / 4 + eps) := by
    let r2 : ℝ := √1 * (table1Array.lam * √((1 : ℝ≥0) : ℝ) / (4 * Real.pi * d2Ex))
    have hr2 : 0 < r2 := by have := table1Array.hlam; dsimp only [r2]; positivity
    have hy2 : activePilotSignal table1Array 1 1 d2Ex 0 =
        ((r2 : ℝ) : ℂ) * Complex.exp (((-(3 * Real.pi / 4 + eps) : ℝ) : ℂ) * Complex.I) := by
      rw [activePilotSignal_def, add_zero, elementChannel_def]
      have harg_eq : -table1Array.k0 * d2Ex =
          -(3 * Real.pi / 4 + eps) + ((-20000 : ℤ) : ℝ) * (2 * Real.pi) := by
        have hlin : -table1Array.k0 * d2Lin =
            -(3 * Real.pi / 4) + ((-20000 : ℤ) : ℝ) * (2 * Real.pi) := by
          rw [hk0, hd2Lin_val]
          push_cast
          ring
        dsimp only [eps]
        linarith
      have hexp : Complex.exp (-((table1Array.k0 * d2Ex : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((-(3 * Real.pi / 4 + eps) : ℝ) : ℂ) * Complex.I) := by
        rw [show -((table1Array.k0 * d2Ex : ℝ) : ℂ) * Complex.I =
          ((-table1Array.k0 * d2Ex : ℝ) : ℂ) * Complex.I by push_cast; ring, harg_eq]
        push_cast
        rw [add_mul, Complex.exp_add,
          show (-20000 : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
            ((-20000 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp]
      dsimp only [r2]
      push_cast
      ring
    rw [hy2, Complex.arg_real_mul _ hr2, Complex.arg_exp_mul_I]
    have hmem : -(3 * Real.pi / 4 + eps) ∈ Set.Ioc (-Real.pi) Real.pi :=
      ⟨by linarith, by linarith [Real.pi_pos]⟩
    exact (toIocMod_eq_self Real.two_pi_pos (a := -Real.pi)).mpr ⟨hmem.1, by linarith [hmem.2]⟩
  have hkdr : table1Array.k0 * table1Array.dr = Real.pi / 2 := by
    rw [hk0, hdr]
    ring
  have hlit_exact : initAlpha1Literal table1Array
      (activePilotSignal table1Array 1 1
        (activeElemDist1 table1Array (200 + table1Array.lam / 2) (Real.pi / 6) 0) 0)
      (activePilotSignal table1Array 1 1 d2Ex 0) < -(7 / 2) := by
    rw [initAlpha1Literal_def, harg1, harg2Exact, hkdr]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : (-(3 * Real.pi / 4 + eps) - Real.pi) / (Real.pi / 2) =
        -(7 / 2) - 2 * eps / Real.pi := by
      field_simp [hpi]
      ring
    rw [heq]
    have hpos : 0 < 2 * eps / Real.pi := div_pos (mul_pos two_pos heps_pos) Real.pi_pos
    linarith
  have hlit_lin : initAlpha1Literal table1Array
      (activePilotSignal table1Array 1 1
        (activeElemDist1 table1Array (200 + table1Array.lam / 2) (Real.pi / 6) 0) 0)
      (activePilotSignal table1Array 1 1 d2Lin 0) = -(7 / 2) := by
    rw [initAlpha1Literal_def, harg1, harg2Lin, hkdr]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  dsimp only
  refine ⟨h4dr, hff, hlit_exact, ?_, hwrap_exact, hlit_lin, ?_, by rwa [hd1]⟩
  · rw [ha1]
    linarith
  · rw [hlit_lin, ha1]
    norm_num

/-! ### 3. Section 4.4 Near-Field Per-Tile Recovery & Joint Non-Vacuity Witness -/

/-- Section 4.4 (`main.tex:707`): running `algorithm1` per tile `(n_x, n_y)` in the noiseless regime
and combining the recovered angles `(α̂₁, α̂₂)` with `coherentTilePhase` attains the maximum
coherent near-field channel gain `nearFieldSincChannel`. -/
theorem nearField_algorithm1_coherent_optimal (t : TileGrid) (F : ℤ → ℤ → ℝ≥0)
    (dT : ℤ → ℤ → ℝ) (hdT : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices → 0 < dT nx ny)
    (a1 a2 bh1 bh2 : ℤ → ℤ → ℝ) {Pp v w δ : ℝ} (hPp : 0 < Pp) (hδ : 0 < δ)
    (hFT : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices → 0 < F nx ny)
    {Kx Ky nxStep nyStep : ℕ} (hnx : 0 < nxStep) (hny : 0 < nyStep)
    (hLx : t.lxT = (Kx : ℝ) * t.lam) (hLy : t.lyT = (Ky : ℝ) * t.lam)
    (hKv : (Kx : ℝ) * v = nxStep) (hKw : (Ky : ℝ) * w = nyStep)
    (hx : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices →
      Real.sin ((Kx : ℝ) * Real.pi * (a1 nx ny - bh1 nx ny)) ≠ 0)
    (hy : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices →
      Real.sin ((Ky : ℝ) * Real.pi * (a2 nx ny - bh2 nx ny)) ≠ 0)
    (hmx1 : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices → a1 nx ny - bh1 nx ny ≠ v / 2)
    (hmx2 : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices → a1 nx ny - bh1 nx ny ≠ -(v / 2))
    (hmy1 : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices → a2 nx ny - bh2 nx ny ≠ w / 2)
    (hmy2 : ∀ nx ny, nx ∈ t.txIndices → ny ∈ t.tyIndices → a2 nx ny - bh2 nx ny ≠ -(w / 2))
    (Kmax : ℕ) :
    let est1 := fun nx ny ↦
      (algorithm1 v w δ (fun _ ↦ noiselessPilot t.tileArray Pp (F nx ny) (dT nx ny)
        (a1 nx ny) (a2 nx ny)) Kmax (bh1 nx ny) (bh2 nx ny)).1.1
    let est2 := fun nx ny ↦
      (algorithm1 v w δ (fun _ ↦ noiselessPilot t.tileArray Pp (F nx ny) (dT nx ny)
        (a1 nx ny) (a2 nx ny)) Kmax (bh1 nx ny) (bh2 nx ny)).1.2
    ‖nearFieldSincChannel t F dT a1 a2 (coherentTilePhase t dT) est1 est2‖ =
      ‖nearFieldSincChannel t F dT a1 a2 (coherentTilePhase t dT) a1 a2‖ := by
  have hLx' : t.tileArray.lx = (Kx : ℝ) * t.tileArray.lam := by
    rw [TileGrid.tileArray_lx, TileGrid.tileArray_lam, hLx]
  have hLy' : t.tileArray.ly = (Ky : ℝ) * t.tileArray.lam := by
    rw [TileGrid.tileArray_ly, TileGrid.tileArray_lam, hLy]
  have hest : ∀ nx ∈ t.txIndices, ∀ ny ∈ t.tyIndices,
      (algorithm1 v w δ (fun _ ↦ noiselessPilot t.tileArray Pp (F nx ny) (dT nx ny)
        (a1 nx ny) (a2 nx ny)) Kmax (bh1 nx ny) (bh2 nx ny)).1 = (a1 nx ny, a2 nx ny) := by
    intro nx hnx_mem ny hny_mem
    exact (algorithm1_noiseless_recovers t.tileArray hPp (hFT nx ny hnx_mem hny_mem)
      (hdT nx ny hnx_mem hny_mem) hnx hny hLx' hLy' hδ hKv hKw
      (hx nx ny hnx_mem hny_mem) (hy nx ny hnx_mem hny_mem) (hmx1 nx ny hnx_mem hny_mem)
      (hmx2 nx ny hnx_mem hny_mem) (hmy1 nx ny hnx_mem hny_mem)
      (hmy2 nx ny hnx_mem hny_mem) Kmax).1
  dsimp only
  rw [norm_nearFieldSincChannel_eq_coherent_iff t F hFT dT hdT a1 a2
    (coherentTilePhase t dT) _ _]
  intro nx hnx_mem ny hny_mem
  have hpair := hest nx hnx_mem ny hny_mem
  refine ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair, ?_⟩
  rw [coherentTilePhase_def, coherentTilePhase_def]
  have hc1 : Complex.exp (-((t.tileArray.k0 * dT nx ny +
      modTwoPi (-(t.tileArray.k0 * dT nx ny)) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show -((t.tileArray.k0 * dT nx ny +
        modTwoPi (-(t.tileArray.k0 * dT nx ny)) : ℝ) : ℂ) * Complex.I =
      -((t.tileArray.k0 * dT nx ny : ℝ) : ℂ) * Complex.I +
        -((modTwoPi (-(t.tileArray.k0 * dT nx ny)) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, cexp_neg_modTwoPi_mul_I, ← Complex.exp_add]
    simp
  have hc0 : Complex.exp (-((t.tileArray.k0 * dT 0 0 +
      modTwoPi (-(t.tileArray.k0 * dT 0 0)) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show -((t.tileArray.k0 * dT 0 0 +
        modTwoPi (-(t.tileArray.k0 * dT 0 0)) : ℝ) : ℂ) * Complex.I =
      -((t.tileArray.k0 * dT 0 0 : ℝ) : ℂ) * Complex.I +
        -((modTwoPi (-(t.tileArray.k0 * dT 0 0)) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_add, cexp_neg_modTwoPi_mul_I, ← Complex.exp_add]
    simp
  rw [hc1, hc0]

/-- Non-vacuity witness: all standing geometry, Fraunhofer far-field, active-element
initialization (`4 d_r ≤ d₀`, `d_r < λ / 2`), and five-pilot estimation hypotheses are jointly
inhabited on a concrete non-degenerate `15 × 15` LISBT array, and `algorithm1` recovers
`(α₁, α₂) = (0, 3/8)` in `≤ 2` iterations. -/
theorem joint_paper_hypotheses_inhabited :
    ∃ (g : LisbtArray) (Pp d0 theta phi bh1 bh2 v w δ : ℝ) (F : ℝ≥0) (Kx Ky nx ny Kmax : ℕ),
      0 < g.hx ∧ 0 < g.hy ∧ g.dr < g.lam / 2 ∧ 4 * g.dr ≤ d0 ∧
      0 < Pp ∧ 0 < F ∧ 0 < δ ∧ 2 * g.diagSq / g.lam ≤ d0 ∧
      theta ∈ Set.Icc 0 (Real.pi / 2) ∧ phi ∈ Set.Icc 0 (2 * Real.pi) ∧
      bh1 ∈ Set.Icc (-1 : ℝ) 1 ∧ bh2 ∈ Set.Icc (-1 : ℝ) 1 ∧
      0 < nx ∧ 0 < ny ∧ g.lx = (Kx : ℝ) * g.lam ∧ g.ly = (Ky : ℝ) * g.lam ∧
      (Kx : ℝ) * v = nx ∧ (Ky : ℝ) * w = ny ∧
      Real.sin ((Kx : ℝ) * Real.pi * (alpha1 theta phi - bh1)) ≠ 0 ∧
      Real.sin ((Ky : ℝ) * Real.pi * (alpha2 theta phi - bh2)) ≠ 0 ∧
      alpha1 theta phi - bh1 ≠ v / 2 ∧ alpha1 theta phi - bh1 ≠ -(v / 2) ∧
      alpha2 theta phi - bh2 ≠ w / 2 ∧ alpha2 theta phi - bh2 ≠ -(w / 2) ∧
      let res := algorithm1 v w δ
        (fun _ ↦ noiselessPilot g Pp F d0 (alpha1 theta phi) (alpha2 theta phi)) Kmax bh1 bh2
      res.1 = (alpha1 theta phi, alpha2 theta phi) ∧ res.2 ≤ 2 := by
  let g : LisbtArray :=
    { hx := 7
      hy := 7
      dr := 4 / 15
      lam := 1
      hdr := by norm_num
      hlam := by norm_num }
  refine ⟨g, 1, 100, Real.arcsin (3 / 8), Real.pi / 2, 1 / 24, 0, 1 / 4, 1 / 4, 1 / 1000, 1,
    4, 4, 1, 1, 4, by norm_num [g], by norm_num [g], by norm_num [g], by norm_num [g],
    by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, by norm_num, by norm_num,
    ?_, ?_, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hdiag : g.diagSq = 32 := by
      rw [LisbtArray.diagSq_def, LisbtArray.lx_def, LisbtArray.ly_def, LisbtArray.mx_def,
        LisbtArray.my_def]
      norm_num [g]
    rw [hdiag]
    norm_num [g]
  · exact ⟨Real.arcsin_nonneg.mpr (by norm_num), Real.arcsin_le_pi_div_two _⟩
  · exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  · rw [LisbtArray.lx_def, LisbtArray.mx_def]; norm_num [g]
  · rw [LisbtArray.ly_def, LisbtArray.my_def]; norm_num [g]
  · have ha1 : alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2) = 0 := by
      rw [alpha1_def, Real.cos_pi_div_two, mul_zero]
    rw [ha1, show (4 : ℕ) * Real.pi * (0 - (1 / 24 : ℝ)) = -(Real.pi / 6) by push_cast; ring,
      Real.sin_neg, Real.sin_pi_div_six]
    norm_num
  · have ha2 : alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2) = 3 / 8 := by
      rw [alpha2_def, Real.sin_pi_div_two, mul_one, Real.sin_arcsin (by norm_num) (by norm_num)]
    rw [ha2, show (4 : ℕ) * Real.pi * (3 / 8 - (0 : ℝ)) = Real.pi / 2 + Real.pi by
      push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_two]
    norm_num
  · have ha1 : alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2) = 0 := by
      rw [alpha1_def, Real.cos_pi_div_two, mul_zero]
    rw [ha1]
    norm_num
  · have ha1 : alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2) = 0 := by
      rw [alpha1_def, Real.cos_pi_div_two, mul_zero]
    rw [ha1]
    norm_num
  · have ha2 : alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2) = 3 / 8 := by
      rw [alpha2_def, Real.sin_pi_div_two, mul_one, Real.sin_arcsin (by norm_num) (by norm_num)]
    rw [ha2]
    norm_num
  · have ha2 : alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2) = 3 / 8 := by
      rw [alpha2_def, Real.sin_pi_div_two, mul_one, Real.sin_arcsin (by norm_num) (by norm_num)]
    rw [ha2]
    norm_num
  · have hLx : g.lx = (4 : ℕ) * g.lam := by rw [LisbtArray.lx_def, LisbtArray.mx_def]; norm_num [g]
    have hLy : g.ly = (4 : ℕ) * g.lam := by rw [LisbtArray.ly_def, LisbtArray.my_def]; norm_num [g]
    have ha1 : alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2) = 0 := by
      rw [alpha1_def, Real.cos_pi_div_two, mul_zero]
    have ha2 : alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2) = 3 / 8 := by
      rw [alpha2_def, Real.sin_pi_div_two, mul_one, Real.sin_arcsin (by norm_num) (by norm_num)]
    have hs1 : Real.sin ((4 : ℕ) * Real.pi * (alpha1 (Real.arcsin (3 / 8)) (Real.pi / 2) -
        (1 / 24 : ℝ))) ≠ 0 := by
      rw [ha1, show (4 : ℕ) * Real.pi * (0 - (1 / 24 : ℝ)) = -(Real.pi / 6) by push_cast; ring,
        Real.sin_neg, Real.sin_pi_div_six]
      norm_num
    have hs2 : Real.sin ((4 : ℕ) * Real.pi * (alpha2 (Real.arcsin (3 / 8)) (Real.pi / 2) -
        (0 : ℝ))) ≠ 0 := by
      rw [ha2, show (4 : ℕ) * Real.pi * (3 / 8 - (0 : ℝ)) = Real.pi / 2 + Real.pi by
        push_cast; ring, Real.sin_add_pi, Real.sin_pi_div_two]
      norm_num
    have hrec := algorithm1_noiseless_recovers g (Pp := 1) (F := 1) (d0 := 100)
      (Kx := 4) (Ky := 4) (nx := 1) (ny := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hLx hLy
      (v := 1 / 4) (w := 1 / 4) (δ := 1 / 1000) (by norm_num) (by norm_num) (by norm_num)
      hs1 hs2 (by rw [ha1]; norm_num) (by rw [ha1]; norm_num)
      (by rw [ha2]; norm_num) (by rw [ha2]; norm_num) 4
    exact ⟨hrec.1, le_trans hrec.2.2 (min_le_left _ _)⟩

end Papers.arxiv_2112_02874

end
