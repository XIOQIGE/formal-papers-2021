module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingxiang Wang, Cezary Kaliszyk, "JEFL:
   Joint Embedding of Formal Proof Libraries", arXiv:2107.10188,
   https://arxiv.org/abs/2107.10188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Topology.Order.MonotoneConvergence
public import Papers.arxiv_2107_10188.TTTerm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Gauthier's Iterative Pattern-Matching Scoring Algorithm and Convergence

This module formalizes Section 5 (`eq:score`, `eq:heuristic`, and the coordinate-wise monotone
convergence theorem in `[0, 1]^n`, `main.tex:810-835`) of Qingxiang Wang and Cezary Kaliszyk,
*JEFL: Joint Embedding of Formal Proof Libraries* (`arXiv:2107.10188`), which recalls the
iterative pattern-matching alignment algorithm of Gauthier and Kaliszyk.

## Main definitions

* `normFunc`: the strictly increasing normalization function `g(x) = x / (x + 1)` on `[0, ∞)`.
* `scoreStep`, `constScore`, `termScore`, `constScoreLimit`: the coupled recurrence relations
  of Equation (1) (`eq:score`, `main.tex:816-822`).
* `matchingTermPairs`, `matchingConstPairs`, `pairIndicator`, `patternCount`, `inducedCount`,
  `constOccurrenceCount`, `termWeight`, `constWeight`: the concrete `TTTerm`-library incidence
  and logarithmic heuristic weights of Equation (2) (`eq:heuristic`, `main.tex:824-833`).

## Main results

* `normFunc_mem_Ico`, `strictMonoOn_normFunc`, `continuousAt_normFunc`: range `[0, 1)`, strict
  monotonicity, and continuity of `g(x) = x / (x + 1)` on `[0, ∞)`.
* `constScore_antitone`, `constScore_tendsto`, `constScore_tendsto_pi`: coordinate-wise
  monotone convergence of `score_c^T` in `[0, 1]^n` (`main.tex:834`).
* `scoreStep_constScoreLimit`, `le_constScoreLimit_of_isFixedPoint`: the coordinate-wise limit
  is the greatest fixed point of the scoring operator in `[0, 1]^n`.
* `termScore_antitoneOn`, `termScore_tendsto`: monotone convergence of `score_t^T` for `T ≥ 1`.
* `termWeight_pos`, `constWeight_pos`, `libraryConstScore_tendsto`,
  `libraryConstScore_limit_isFixedPoint`, `libraryTermScore_tendsto`: unconditional instantiation
  to arbitrary finite `TTTerm` libraries `L₁, L₂`.
* `fig4_gauthier_convergence_positive_limit`: concrete non-degenerate witness on the Figure 4
  libraries `{fig4Term1}` and `{fig4Term2}` proving a strictly positive limit in `(0, 1)`.
-/

public section

namespace Papers.arxiv_2107_10188

open Filter Topology

/-! ### Normalization Function `g(x) = x / (x + 1)` (Section 5, `main.tex:813`) -/

/-- The normalization function `g(x) = x / (x + 1)` mapping `[0, ∞)` into `[0, 1)`
(Section 5, `main.tex:813`). -/
public noncomputable def normFunc (x : ℝ) : ℝ := x / (x + 1)

@[simp]
public theorem normFunc_zero : normFunc 0 = 0 := by
  simp [normFunc]

/-- `g(x) ≥ 0` for `x ≥ 0`. -/
public theorem normFunc_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ normFunc x := by
  unfold normFunc
  positivity

/-- `g(x) < 1` for `x ≥ 0`. -/
public theorem normFunc_lt_one {x : ℝ} (hx : 0 ≤ x) : normFunc x < 1 := by
  unfold normFunc
  rw [div_lt_one (by linarith)]
  linarith

/-- `g` maps `[0, ∞)` into `[0, 1)` (`main.tex:813`). -/
public theorem normFunc_mem_Ico {x : ℝ} (hx : 0 ≤ x) : normFunc x ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨normFunc_nonneg hx, normFunc_lt_one hx⟩

/-- `g(x) = x / (x + 1)` is strictly increasing on `[0, ∞)` (`main.tex:813`). -/
public theorem strictMonoOn_normFunc : StrictMonoOn normFunc (Set.Ici (0 : ℝ)) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ici] at hx hy
  unfold normFunc
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Monotonicity of `normFunc` on `[0, ∞)`. -/
@[gcongr]
public theorem normFunc_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    normFunc x ≤ normFunc y :=
  strictMonoOn_normFunc.monotoneOn hx (hx.trans hxy) hxy

/-- `normFunc` is continuous at every `x ≥ 0`. -/
public theorem continuousAt_normFunc {x : ℝ} (hx : 0 ≤ x) : ContinuousAt normFunc x := by
  unfold normFunc
  exact continuousAt_id.div (continuousAt_id.add continuousAt_const) (by linarith)

/-- `normFunc` is continuous on `[0, ∞)`. -/
public theorem continuousOn_normFunc : ContinuousOn normFunc (Set.Ici (0 : ℝ)) :=
  fun _ hx ↦ (continuousAt_normFunc hx).continuousWithinAt

/-! ### Coupled Recurrence Relations (`eq:score`) and Coordinate-Wise Monotone Convergence -/

section GeneralRecurrence

variable {TermIdx ConstIdx : Type*} [Fintype TermIdx] [Fintype ConstIdx]

/-- One iteration step of Gauthier's scoring recurrence rewritten in terms of constant-pair
scores (`eq:score`, `main.tex:816-822, 834`). -/
public noncomputable def scoreStep (δ : ConstIdx → TermIdx → ℝ) (wt : TermIdx → ℝ)
    (wc : ConstIdx → ℝ) (s : ConstIdx → ℝ) (c : ConstIdx) : ℝ :=
  normFunc (wc c * ∑ t : TermIdx, δ c t * (wt t * ∑ c' : ConstIdx, δ c' t * s c'))

/-- Constant-pair similarity score `score_c^T(c_j)` at iteration `T`
(Equation (1), `main.tex:818, 820`). -/
public noncomputable def constScore (δ : ConstIdx → TermIdx → ℝ) (wt : TermIdx → ℝ)
    (wc : ConstIdx → ℝ) : ℕ → ConstIdx → ℝ
  | 0, _ => 1
  | T + 1, c => scoreStep δ wt wc (constScore δ wt wc T) c

/-- Term-pair similarity score `score_t^T(t_i)` at iteration `T ≥ 1`
(Equation (1), `main.tex:819`). -/
public noncomputable def termScore (δ : ConstIdx → TermIdx → ℝ) (wt : TermIdx → ℝ)
    (wc : ConstIdx → ℝ) (T : ℕ) (t : TermIdx) : ℝ :=
  wt t * ∑ c : ConstIdx, δ c t * constScore δ wt wc (T - 1) c

/-- Base case `score_c^0(c_j) = 1` (`main.tex:818`). -/
@[simp]
public theorem constScore_zero (δ : ConstIdx → TermIdx → ℝ) (wt : TermIdx → ℝ)
    (wc : ConstIdx → ℝ) (c : ConstIdx) :
    constScore δ wt wc 0 c = 1 := by
  rfl

/-- Recurrence equation for `score_t^{T+1}(t_i)` (`main.tex:819`). -/
public theorem termScore_succ (δ : ConstIdx → TermIdx → ℝ) (wt : TermIdx → ℝ)
    (wc : ConstIdx → ℝ) (T : ℕ) (t : TermIdx) :
    termScore δ wt wc (T + 1) t =
      wt t * ∑ c : ConstIdx, δ c t * constScore δ wt wc T c := by
  simp [termScore]

/-- Recurrence equation for `score_c^{T+1}(c_j)` expressed via `termScore` (`main.tex:820`). -/
public theorem constScore_succ (δ : ConstIdx → TermIdx → ℝ) (wt : TermIdx → ℝ)
    (wc : ConstIdx → ℝ) (T : ℕ) (c : ConstIdx) :
    constScore δ wt wc (T + 1) c =
      normFunc (wc c * ∑ t : TermIdx, δ c t * termScore δ wt wc (T + 1) t) := by
  rfl

/-- Iteration form: `constScore δ wt wc T = (scoreStep δ wt wc)^[T] (fun _ ↦ 1)`. -/
public theorem constScore_eq_iterate (δ : ConstIdx → TermIdx → ℝ) (wt : TermIdx → ℝ)
    (wc : ConstIdx → ℝ) (T : ℕ) :
    constScore δ wt wc T = (scoreStep δ wt wc)^[T] (fun _ ↦ 1) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

private lemma scoreArg_nonneg {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ} {s : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (hs : ∀ c, 0 ≤ s c) (c : ConstIdx) :
    0 ≤ wc c * ∑ t : TermIdx, δ c t * (wt t * ∑ c' : ConstIdx, δ c' t * s c') :=
  mul_nonneg (hwc c) <| Finset.sum_nonneg fun t _ ↦
    mul_nonneg (hδ c t) <| mul_nonneg (hwt t) <| Finset.sum_nonneg fun c' _ ↦
      mul_nonneg (hδ c' t) (hs c')

/-- `scoreStep` maps any nonnegative score vector into `[0, 1)^n`. -/
public theorem scoreStep_mem_Ico {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ} {s : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (hs : ∀ c, 0 ≤ s c) (c : ConstIdx) :
    scoreStep δ wt wc s c ∈ Set.Ico (0 : ℝ) 1 :=
  normFunc_mem_Ico (scoreArg_nonneg hδ hwt hwc hs c)

/-- `scoreStep` is coordinate-wise monotone on nonnegative score vectors. -/
public theorem scoreStep_mono {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ} {s₁ s₂ : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (hs₁ : ∀ c, 0 ≤ s₁ c) (hle : ∀ c, s₁ c ≤ s₂ c) (c : ConstIdx) :
    scoreStep δ wt wc s₁ c ≤ scoreStep δ wt wc s₂ c := by
  unfold scoreStep
  apply normFunc_mono (scoreArg_nonneg hδ hwt hwc hs₁ c)
  apply mul_le_mul_of_nonneg_left _ (hwc c)
  apply Finset.sum_le_sum
  intro t _
  apply mul_le_mul_of_nonneg_left _ (hδ c t)
  apply mul_le_mul_of_nonneg_left _ (hwt t)
  apply Finset.sum_le_sum
  intro c' _
  exact mul_le_mul_of_nonneg_left (hle c') (hδ c' t)

/-- Every iterate `constScore δ wt wc T c` stays inside `[0, 1]`. -/
public theorem constScore_mem_Icc {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (T : ℕ) (c : ConstIdx) :
    constScore δ wt wc T c ∈ Set.Icc (0 : ℝ) 1 := by
  induction T generalizing c with
  | zero => exact ⟨by norm_num, le_rfl⟩
  | succ T ih =>
    have hmem := scoreStep_mem_Ico hδ hwt hwc (fun c' ↦ (ih c').1) c
    exact ⟨hmem.1, hmem.2.le⟩

/-- For every `T ≥ 1`, `constScore δ wt wc T c < 1`. -/
public theorem constScore_succ_lt_one {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (T : ℕ) (c : ConstIdx) :
    constScore δ wt wc (T + 1) c < 1 :=
  (scoreStep_mem_Ico hδ hwt hwc (fun c' ↦ (constScore_mem_Icc hδ hwt hwc T c').1) c).2

private lemma constScore_succ_le {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c) :
    ∀ (T : ℕ) (c : ConstIdx), constScore δ wt wc (T + 1) c ≤ constScore δ wt wc T c
  | 0, c => (constScore_succ_lt_one hδ hwt hwc 0 c).le
  | T + 1, c =>
    scoreStep_mono hδ hwt hwc
      (fun c' ↦ (constScore_mem_Icc hδ hwt hwc (T + 1) c').1)
      (constScore_succ_le hδ hwt hwc T) c

/-- Each coordinate sequence `T ↦ score_c^T(c_j)` is antitone (monotone decreasing). -/
public theorem constScore_antitone {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (c : ConstIdx) :
    Antitone (fun T ↦ constScore δ wt wc T c) :=
  antitone_nat_of_succ_le (fun T ↦ constScore_succ_le hδ hwt hwc T c)

/-- Each term-pair score sequence `T ↦ score_t^T(t_i)` is antitone on `{T | 1 ≤ T}`. -/
public theorem termScore_antitoneOn {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (t : TermIdx) :
    AntitoneOn (fun T ↦ termScore δ wt wc T t) (Set.Ici 1) := by
  intro T₁ _ T₂ _ hle
  unfold termScore
  apply mul_le_mul_of_nonneg_left _ (hwt t)
  apply Finset.sum_le_sum
  intro c _
  exact mul_le_mul_of_nonneg_left (constScore_antitone hδ hwt hwc c (Nat.sub_le_sub_right hle 1))
    (hδ c t)

/-- The coordinate-wise limit `⨅ T, score_c^T(c_j)` of the constant-pair scores. -/
public noncomputable def constScoreLimit (δ : ConstIdx → TermIdx → ℝ) (wt : TermIdx → ℝ)
    (wc : ConstIdx → ℝ) (c : ConstIdx) : ℝ :=
  ⨅ T : ℕ, constScore δ wt wc T c

/-- The limit constant-pair score lies in `[0, 1]` (and is strictly less than `1`). -/
public theorem constScoreLimit_mem_Ico {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (c : ConstIdx) :
    constScoreLimit δ wt wc c ∈ Set.Ico (0 : ℝ) 1 := by
  have hbdd : BddBelow (Set.range fun T ↦ constScore δ wt wc T c) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact (constScore_mem_Icc hδ hwt hwc T c).1⟩
  refine ⟨le_ciInf fun T ↦ (constScore_mem_Icc hδ hwt hwc T c).1, ?_⟩
  exact (ciInf_le hbdd 1).trans_lt (constScore_succ_lt_one hδ hwt hwc 0 c)

/-- **Gauthier's Coordinate-Wise Monotone Convergence Theorem** (Section 5, `main.tex:834`):
for every constant pair `c`, `score_c^T(c)` converges monotonically to `constScoreLimit δ wt wc c`
in `[0, 1)` as `T → ∞`. -/
public theorem constScore_tendsto {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (c : ConstIdx) :
    Tendsto (fun T ↦ constScore δ wt wc T c) atTop (𝓝 (constScoreLimit δ wt wc c)) := by
  have hbdd : BddBelow (Set.range fun T ↦ constScore δ wt wc T c) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact (constScore_mem_Icc hδ hwt hwc T c).1⟩
  exact tendsto_atTop_ciInf (constScore_antitone hδ hwt hwc c) hbdd

/-- Vector-valued convergence of `constScore δ wt wc` in `[0, 1]^n`. -/
public theorem constScore_tendsto_pi {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c) :
    Tendsto (constScore δ wt wc) atTop (𝓝 (constScoreLimit δ wt wc)) :=
  tendsto_pi_nhds.mpr (constScore_tendsto hδ hwt hwc)

/-- `scoreStep` is continuous at every nonnegative vector `s`. -/
public theorem continuousAt_scoreStep {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ} {s : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (hs : ∀ c, 0 ≤ s c) :
    ContinuousAt (scoreStep δ wt wc) s := by
  rw [continuousAt_pi]
  intro c
  let arg : (ConstIdx → ℝ) → ℝ := fun x ↦
    wc c * ∑ t : TermIdx, δ c t * (wt t * ∑ c' : ConstIdx, δ c' t * x c')
  have harg : Continuous arg := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun t _ ↦ ?_)
    refine continuous_const.mul (continuous_const.mul
      (continuous_finsetSum Finset.univ fun c' _ ↦ ?_))
    exact continuous_const.mul (continuous_apply c')
  have hcomp : ContinuousAt (fun x ↦ normFunc (arg x)) s :=
    (continuousAt_normFunc (scoreArg_nonneg hδ hwt hwc hs c)).comp (f := arg) harg.continuousAt
  exact hcomp

/-- The limit `constScoreLimit δ wt wc` is a fixed point of `scoreStep`. -/
public theorem scoreStep_constScoreLimit {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c) :
    scoreStep δ wt wc (constScoreLimit δ wt wc) = constScoreLimit δ wt wc := by
  have hlim := constScore_tendsto_pi hδ hwt hwc
  have hshift : Tendsto (fun T ↦ constScore δ wt wc (T + 1)) atTop
      (𝓝 (constScoreLimit δ wt wc)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hstep : Tendsto (fun T ↦ scoreStep δ wt wc (constScore δ wt wc T)) atTop
      (𝓝 (scoreStep δ wt wc (constScoreLimit δ wt wc))) :=
    (continuousAt_scoreStep hδ hwt hwc
      (fun c ↦ (constScoreLimit_mem_Ico hδ hwt hwc c).1)).tendsto.comp hlim
  exact tendsto_nhds_unique hstep hshift

/-- `constScoreLimit` is the greatest fixed point of `scoreStep` in `[0, 1]^n`. -/
public theorem le_constScoreLimit_of_isFixedPoint {δ : ConstIdx → TermIdx → ℝ}
    {wt : TermIdx → ℝ} {wc : ConstIdx → ℝ} {y : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (hy : ∀ c, y c ∈ Set.Icc (0 : ℝ) 1) (hfix : scoreStep δ wt wc y = y) (c : ConstIdx) :
    y c ≤ constScoreLimit δ wt wc c := by
  have hle : ∀ T c', y c' ≤ constScore δ wt wc T c' := by
    intro T
    induction T with
    | zero => intro c'; exact (hy c').2
    | succ T ih =>
      intro c'
      have h1 : y c' = scoreStep δ wt wc y c' := (congrFun hfix c').symm
      rw [h1]
      exact scoreStep_mono hδ hwt hwc (fun c'' ↦ (hy c'').1) ih c'
  exact le_ciInf fun T ↦ hle T c

/-- Any constant pair induced by no term pairs immediately drops to `0` and has limit `0`. -/
public theorem constScoreLimit_eq_zero_of_unmatched {δ : ConstIdx → TermIdx → ℝ}
    {wt : TermIdx → ℝ} {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    {c : ConstIdx} (hzero : ∀ t : TermIdx, δ c t = 0) :
    constScoreLimit δ wt wc c = 0 := by
  have hbdd : BddBelow (Set.range fun T ↦ constScore δ wt wc T c) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact (constScore_mem_Icc hδ hwt hwc T c).1⟩
  have h1 : constScore δ wt wc 1 c = 0 := by
    simp [constScore, scoreStep, hzero]
  exact le_antisymm (h1 ▸ ciInf_le hbdd 1) (constScoreLimit_mem_Ico hδ hwt hwc c).1

/-- Term-pair scores `score_t^T(t_i)` also converge monotonically as `T → ∞` to
`w_t(t_i) ∑_l δ(c_l, t_i) s*_c(c_l)`. -/
public theorem termScore_tendsto {δ : ConstIdx → TermIdx → ℝ} {wt : TermIdx → ℝ}
    {wc : ConstIdx → ℝ}
    (hδ : ∀ c t, 0 ≤ δ c t) (hwt : ∀ t, 0 ≤ wt t) (hwc : ∀ c, 0 ≤ wc c)
    (t : TermIdx) :
    Tendsto (fun T ↦ termScore δ wt wc T t) atTop
      (𝓝 (wt t * ∑ c : ConstIdx, δ c t * constScoreLimit δ wt wc c)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have hsum : Tendsto (fun T ↦ ∑ c : ConstIdx, δ c t * constScore δ wt wc T c) atTop
      (𝓝 (∑ c : ConstIdx, δ c t * constScoreLimit δ wt wc c)) :=
    tendsto_finsetSum Finset.univ fun c _ ↦
      (constScore_tendsto hδ hwt hwc c).const_mul (δ c t)
  simpa only [termScore_succ] using hsum.const_mul (wt t)

end GeneralRecurrence

/-! ### Concrete `TTTerm` Libraries and Heuristic Weights (`eq:heuristic`, `main.tex:824-833`) -/

section ConcreteLibraries

variable {α : Type*} [DecidableEq α]

/-- The finite set of all matching pairs of terms `(t₁, t₂) ∈ L₁ × L₂` sharing the same
canonical pattern (Section 5, `main.tex:811`). -/
public def matchingTermPairs (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] : Finset (TTTerm α × TTTerm α) :=
  (L₁ ×ˢ L₂).filter (fun p ↦ MatchingTerms isLogical p.1 p.2)

/-- The finite set of all matching pairs of constants induced by matching term pairs of
`(L₁, L₂)` (Section 5, `main.tex:812`). -/
public def matchingConstPairs (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] : Finset (α × α) :=
  (matchingTermPairs L₁ L₂ isLogical).biUnion
    (fun p ↦ (inducedConstantPairs isLogical p.1 p.2).toFinset)

/-- The indicator function `δ(c, t) ∈ {0, 1}` equal to `1` iff constant pair `c` is induced
by term pair `t` (Section 5, `main.tex:814`). -/
public def pairIndicator (isLogical : α → Prop) [DecidablePred isLogical]
    (c : α × α) (t : TTTerm α × TTTerm α) : ℝ :=
  if c ∈ inducedConstantPairs isLogical t.1 t.2 then 1 else 0

/-- `p(t_i)`: number of matching term pairs sharing the same pattern as `t_i`
(Equation (2), `main.tex:828`). -/
public def patternCount (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] (t : TTTerm α × TTTerm α) : ℕ :=
  ((matchingTermPairs L₁ L₂ isLogical).filter
    (fun t' ↦ patternOf isLogical t'.1 = patternOf isLogical t.1)).card

/-- `q(t_i)`: number of constant pairs induced by `t_i` (Equation (2), `main.tex:829`). -/
public def inducedCount (isLogical : α → Prop) [DecidablePred isLogical]
    (t : TTTerm α × TTTerm α) : ℕ :=
  (inducedConstantPairs isLogical t.1 t.2).toFinset.card

/-- `r(c_{jd})`: number of terms in library `L` containing non-logical constant `c`
(Equation (2), `main.tex:830`). -/
public def constOccurrenceCount (L : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] (c : α) : ℕ :=
  (L.filter (fun t ↦ c ∈ constantsOf isLogical t)).card

/-- Heuristic term-pair weighting function
`w_t(t_i) = (ln (2 + p(t_i)))⁻¹ * (ln (2 + q(t_i)))⁻¹` (Equation (2), `main.tex:826`). -/
public noncomputable def termWeight (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] (t : TTTerm α × TTTerm α) : ℝ :=
  (Real.log (2 + (patternCount L₁ L₂ isLogical t : ℝ)))⁻¹ *
    (Real.log (2 + (inducedCount isLogical t : ℝ)))⁻¹

/-- Heuristic constant-pair weighting function
`w_c(c_j) = (ln (2 + r(c_{j1}) * r(c_{j2})))⁻¹` (Equation (2), `main.tex:827`). -/
public noncomputable def constWeight (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] (c : α × α) : ℝ :=
  (Real.log (2 + ((constOccurrenceCount L₁ isLogical c.1 *
    constOccurrenceCount L₂ isLogical c.2 : ℕ) : ℝ)))⁻¹

/-- The indicator function `δ(c, t)` is always nonnegative. -/
public theorem pairIndicator_nonneg (isLogical : α → Prop) [DecidablePred isLogical]
    (c : α × α) (t : TTTerm α × TTTerm α) :
    0 ≤ pairIndicator isLogical c t := by
  unfold pairIndicator
  split_ifs <;> norm_num

/-- Every heuristic term weight `w_t(t_i)` is strictly positive (since `2 + p ≥ 2 > 1`
and `2 + q ≥ 2 > 1`). -/
public theorem termWeight_pos (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] (t : TTTerm α × TTTerm α) :
    0 < termWeight L₁ L₂ isLogical t := by
  unfold termWeight
  have hp : 0 < Real.log (2 + (patternCount L₁ L₂ isLogical t : ℝ)) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (patternCount L₁ L₂ isLogical t)])
  have hq : 0 < Real.log (2 + (inducedCount isLogical t : ℝ)) :=
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (inducedCount isLogical t)])
  positivity

/-- Every heuristic constant weight `w_c(c_j)` is strictly positive (since `2 + r₁ r₂ ≥ 2 > 1`). -/
public theorem constWeight_pos (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] (c : α × α) :
    0 < constWeight L₁ L₂ isLogical c := by
  unfold constWeight
  have hr : 0 < Real.log (2 + ((constOccurrenceCount L₁ isLogical c.1 *
      constOccurrenceCount L₂ isLogical c.2 : ℕ) : ℝ)) :=
    Real.log_pos (by
      linarith [Nat.cast_nonneg (α := ℝ)
        (constOccurrenceCount L₁ isLogical c.1 * constOccurrenceCount L₂ isLogical c.2)])
  positivity

/-- Constant-pair scores `score_c^T` for concrete `TTTerm` libraries `L₁, L₂`. -/
public noncomputable def libraryConstScore (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] :
    ℕ → ↥(matchingConstPairs L₁ L₂ isLogical) → ℝ :=
  constScore
    (TermIdx := ↥(matchingTermPairs L₁ L₂ isLogical))
    (ConstIdx := ↥(matchingConstPairs L₁ L₂ isLogical))
    (fun c t ↦ pairIndicator isLogical c.1 t.1)
    (fun t ↦ termWeight L₁ L₂ isLogical t.1)
    (fun c ↦ constWeight L₁ L₂ isLogical c.1)

/-- Term-pair scores `score_t^T` for concrete `TTTerm` libraries `L₁, L₂`. -/
public noncomputable def libraryTermScore (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] :
    ℕ → ↥(matchingTermPairs L₁ L₂ isLogical) → ℝ :=
  termScore
    (TermIdx := ↥(matchingTermPairs L₁ L₂ isLogical))
    (ConstIdx := ↥(matchingConstPairs L₁ L₂ isLogical))
    (fun c t ↦ pairIndicator isLogical c.1 t.1)
    (fun t ↦ termWeight L₁ L₂ isLogical t.1)
    (fun c ↦ constWeight L₁ L₂ isLogical c.1)

/-- Coordinate-wise limit of `libraryConstScore` for concrete libraries `L₁, L₂`. -/
public noncomputable def libraryConstScoreLimit (L₁ L₂ : Finset (TTTerm α))
    (isLogical : α → Prop) [DecidablePred isLogical] :
    ↥(matchingConstPairs L₁ L₂ isLogical) → ℝ :=
  constScoreLimit
    (TermIdx := ↥(matchingTermPairs L₁ L₂ isLogical))
    (ConstIdx := ↥(matchingConstPairs L₁ L₂ isLogical))
    (fun c t ↦ pairIndicator isLogical c.1 t.1)
    (fun t ↦ termWeight L₁ L₂ isLogical t.1)
    (fun c ↦ constWeight L₁ L₂ isLogical c.1)

/-- **Unconditional Convergence for Concrete `TTTerm` Libraries** (Section 5, `main.tex:834`):
for any two finite `TTTerm` libraries `L₁, L₂` and any decidable logical-constant predicate,
Gauthier's scoring algorithm with Equation (2) weights converges monotonically in `[0, 1)^n`
to a fixed point of the scoring recurrence. -/
public theorem libraryConstScore_tendsto (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] (c : ↥(matchingConstPairs L₁ L₂ isLogical)) :
    Tendsto (fun T ↦ libraryConstScore L₁ L₂ isLogical T c) atTop
      (𝓝 (libraryConstScoreLimit L₁ L₂ isLogical c)) := by
  unfold libraryConstScore libraryConstScoreLimit
  exact constScore_tendsto
    (TermIdx := ↥(matchingTermPairs L₁ L₂ isLogical))
    (ConstIdx := ↥(matchingConstPairs L₁ L₂ isLogical))
    (fun c' t' ↦ pairIndicator_nonneg isLogical c'.1 t'.1)
    (fun t' ↦ (termWeight_pos L₁ L₂ isLogical t'.1).le)
    (fun c' ↦ (constWeight_pos L₁ L₂ isLogical c'.1).le) c

/-- The limit of `libraryConstScore` is a fixed point of the concrete library scoring step. -/
public theorem libraryConstScore_limit_isFixedPoint (L₁ L₂ : Finset (TTTerm α))
    (isLogical : α → Prop) [DecidablePred isLogical] :
    scoreStep
      (TermIdx := ↥(matchingTermPairs L₁ L₂ isLogical))
      (ConstIdx := ↥(matchingConstPairs L₁ L₂ isLogical))
      (fun c t ↦ pairIndicator isLogical c.1 t.1)
      (fun t ↦ termWeight L₁ L₂ isLogical t.1)
      (fun c ↦ constWeight L₁ L₂ isLogical c.1)
      (libraryConstScoreLimit L₁ L₂ isLogical) =
    libraryConstScoreLimit L₁ L₂ isLogical := by
  unfold libraryConstScoreLimit
  exact scoreStep_constScoreLimit
    (TermIdx := ↥(matchingTermPairs L₁ L₂ isLogical))
    (ConstIdx := ↥(matchingConstPairs L₁ L₂ isLogical))
    (fun c' t' ↦ pairIndicator_nonneg isLogical c'.1 t'.1)
    (fun t' ↦ (termWeight_pos L₁ L₂ isLogical t'.1).le)
    (fun c' ↦ (constWeight_pos L₁ L₂ isLogical c'.1).le)

/-- Term-pair scores `libraryTermScore` also converge for arbitrary finite `TTTerm` libraries. -/
public theorem libraryTermScore_tendsto (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] (t : ↥(matchingTermPairs L₁ L₂ isLogical)) :
    Tendsto (fun T ↦ libraryTermScore L₁ L₂ isLogical T t) atTop
      (𝓝 (termWeight L₁ L₂ isLogical t.1 *
        ∑ c : ↥(matchingConstPairs L₁ L₂ isLogical),
          pairIndicator isLogical c.1 t.1 * libraryConstScoreLimit L₁ L₂ isLogical c)) := by
  unfold libraryTermScore libraryConstScoreLimit
  exact termScore_tendsto
    (TermIdx := ↥(matchingTermPairs L₁ L₂ isLogical))
    (ConstIdx := ↥(matchingConstPairs L₁ L₂ isLogical))
    (fun c' t' ↦ pairIndicator_nonneg isLogical c'.1 t'.1)
    (fun t' ↦ (termWeight_pos L₁ L₂ isLogical t'.1).le)
    (fun c' ↦ (constWeight_pos L₁ L₂ isLogical c'.1).le) t

/-- The number of candidate term pairs checked by Gauthier's algorithm is at most
`|L₁| * |L₂|` (quadratic in library size, Section 5.1, `main.tex:865`). -/
public theorem matchingTermPairs_card_le (L₁ L₂ : Finset (TTTerm α)) (isLogical : α → Prop)
    [DecidablePred isLogical] :
    (matchingTermPairs L₁ L₂ isLogical).card ≤ L₁.card * L₂.card := by
  calc
    (matchingTermPairs L₁ L₂ isLogical).card ≤ (L₁ ×ˢ L₂).card := Finset.card_filter_le _ _
    _ = L₁.card * L₂.card := Finset.card_product L₁ L₂

end ConcreteLibraries

/-! ### Non-Degenerate Intended-Domain Witness on Figure 4 (`fig:patt`) -/

private lemma log_three_lt : Real.log 3 < 6 / 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 5) 4
  have hsum : (∑ i ∈ Finset.range 4, (6 / 5 : ℝ) ^ i / (i.factorial : ℝ)) = 401 / 125 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum] at h
  linarith

private lemma log_five_lt : Real.log 5 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 4
  have hsum : (∑ i ∈ Finset.range 4, (2 : ℝ) ^ i / (i.factorial : ℝ)) = 19 / 3 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  rw [hsum] at h
  linarith

/-- **Non-degenerate intended-domain witness on Figure 4 (`fig:patt`)**:
on the concrete libraries `L₁ = {fig4Term1}` and `L₂ = {fig4Term2}`, Gauthier's algorithm
produces `1` matching term pair and `3` induced constant pairs `(num, real)`, `(+, *)`, `(0, 1)`,
and every constant pair converges to a strictly positive limit strictly inside `(0, 1)`. -/
public theorem fig4_gauthier_convergence_positive_limit :
    let L₁ : Finset (TTTerm String) := {fig4Term1}
    let L₂ : Finset (TTTerm String) := {fig4Term2}
    (matchingTermPairs L₁ L₂ isFig4Logical).card = 1 ∧
    (matchingConstPairs L₁ L₂ isFig4Logical).card = 3 ∧
    ∀ c : ↥(matchingConstPairs L₁ L₂ isFig4Logical),
      0 < libraryConstScoreLimit L₁ L₂ isFig4Logical c ∧
      libraryConstScoreLimit L₁ L₂ isFig4Logical c < 1 := by
  intro L₁ L₂
  have ht_eq : matchingTermPairs L₁ L₂ isFig4Logical = {(fig4Term1, fig4Term2)} := by
    ext ⟨t₁, t₂⟩
    simp only [matchingTermPairs, L₁, L₂, Finset.mem_filter, Finset.mem_product,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, _⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, fig4_matchingTerms⟩
  have hc_eq : matchingConstPairs L₁ L₂ isFig4Logical =
      {("num", "real"), ("+", "*"), ("0", "1")} := by
    simp only [matchingConstPairs, ht_eq, Finset.singleton_biUnion, fig4_inducedConstantPairs]
    ext x
    simp
  have hcard_t : (matchingTermPairs L₁ L₂ isFig4Logical).card = 1 := by
    rw [ht_eq]; rfl
  have hcard_c : (matchingConstPairs L₁ L₂ isFig4Logical).card = 3 := by
    rw [hc_eq]; decide
  refine ⟨hcard_t, hcard_c, fun c ↦ ⟨?_, ?_⟩⟩
  · -- Construct the explicit strictly positive fixed point `y = 1 - A⁻¹ ∈ (0, 1)`.
    let wt0 : ℝ := (Real.log 3)⁻¹ * (Real.log 5)⁻¹
    let wc0 : ℝ := (Real.log 3)⁻¹
    let A : ℝ := 3 * wc0 * wt0
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have hprod_lt : Real.log 3 * Real.log 3 * Real.log 5 < 3 := by
      have h1 : Real.log 3 * Real.log 3 < (6 / 5 : ℝ) * (6 / 5) :=
        mul_lt_mul'' log_three_lt log_three_lt hlog3_pos.le hlog3_pos.le
      have h2 : Real.log 3 * Real.log 3 * Real.log 5 < (6 / 5 : ℝ) * (6 / 5) * 2 :=
        mul_lt_mul'' h1 log_five_lt (mul_nonneg hlog3_pos.le hlog3_pos.le) hlog5_pos.le
      linarith
    have hA_gt : 1 < A := by
      have hden_pos : 0 < Real.log 3 * Real.log 3 * Real.log 5 := by positivity
      have hA_eq : A = 3 / (Real.log 3 * Real.log 3 * Real.log 5) := by
        simp only [A, wc0, wt0]
        field_simp
      rw [hA_eq, one_lt_div hden_pos]
      exact hprod_lt
    let y : ℝ := 1 - A⁻¹
    have hy_pos : 0 < y := by
      have hinv : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA_gt
      linarith
    have hy_le : y ≤ 1 := by
      have hinv : 0 < A⁻¹ := inv_pos.mpr (by linarith)
      linarith
    have hwt_val : ∀ t : ↥(matchingTermPairs L₁ L₂ isFig4Logical),
        termWeight L₁ L₂ isFig4Logical t.1 = wt0 := by
      intro ⟨t, ht⟩
      rw [ht_eq, Finset.mem_singleton] at ht
      subst ht
      have hp : patternCount L₁ L₂ isFig4Logical (fig4Term1, fig4Term2) = 1 := by
        simp only [patternCount, ht_eq, Finset.filter_singleton, ↓reduceIte, Finset.card_singleton]
      have hq : inducedCount isFig4Logical (fig4Term1, fig4Term2) = 3 := by
        simp only [inducedCount, fig4_inducedConstantPairs]
        decide
      simp only [termWeight, hp, hq, wt0]
      norm_num
    have hwc_val : ∀ c' : ↥(matchingConstPairs L₁ L₂ isFig4Logical),
        constWeight L₁ L₂ isFig4Logical c'.1 = wc0 := by
      intro ⟨c', hc'⟩
      rw [hc_eq] at hc'
      have hr1 : constOccurrenceCount L₁ isFig4Logical c'.1 = 1 := by
        simp only [constOccurrenceCount, L₁, Finset.filter_singleton]
        have hmem : c'.1 ∈ constantsOf isFig4Logical fig4Term1 := by
          rw [fig4_constantsOf_term1]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
          rcases hc' with rfl | rfl | rfl <;> decide
        simp [hmem]
      have hr2 : constOccurrenceCount L₂ isFig4Logical c'.2 = 1 := by
        simp only [constOccurrenceCount, L₂, Finset.filter_singleton]
        have hmem : c'.2 ∈ constantsOf isFig4Logical fig4Term2 := by
          rw [fig4_constantsOf_term2]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
          rcases hc' with rfl | rfl | rfl <;> decide
        simp [hmem]
      simp only [constWeight, hr1, hr2, wc0]
      norm_num
    have hind_val : ∀ (c' : ↥(matchingConstPairs L₁ L₂ isFig4Logical))
        (t' : ↥(matchingTermPairs L₁ L₂ isFig4Logical)),
        pairIndicator isFig4Logical c'.1 t'.1 = 1 := by
      intro ⟨c', hc'⟩ ⟨t', ht'⟩
      rw [ht_eq, Finset.mem_singleton] at ht'
      subst ht'
      rw [hc_eq] at hc'
      simp only [pairIndicator, fig4_inducedConstantPairs]
      have hmem : c' ∈ [("num", "real"), ("+", "*"), ("0", "1")] := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
        rcases hc' with rfl | rfl | rfl <;> decide
      simp [hmem]
    have hfix : scoreStep
        (TermIdx := ↥(matchingTermPairs L₁ L₂ isFig4Logical))
        (ConstIdx := ↥(matchingConstPairs L₁ L₂ isFig4Logical))
        (fun c' t' ↦ pairIndicator isFig4Logical c'.1 t'.1)
        (fun t' ↦ termWeight L₁ L₂ isFig4Logical t'.1)
        (fun c' ↦ constWeight L₁ L₂ isFig4Logical c'.1)
        (fun _ ↦ y) = fun _ ↦ y := by
      ext c'
      simp only [scoreStep, hind_val, hwt_val, hwc_val, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, hcard_c, hcard_t, nsmul_eq_mul,
        Nat.cast_one, Nat.cast_ofNat]
      have harg : wc0 * (wt0 * (3 * y)) = A * y := by
        simp only [A]
        ring
      rw [harg]
      unfold normFunc
      have hAy : A * y = A - 1 := by
        simp only [y]
        have hA_ne : A ≠ 0 := by linarith
        field_simp
      rw [hAy]
      have hA_ne : A ≠ 0 := by linarith
      simp only [y]
      field_simp
      ring
    unfold libraryConstScoreLimit
    have hle := le_constScoreLimit_of_isFixedPoint
      (TermIdx := ↥(matchingTermPairs L₁ L₂ isFig4Logical))
      (ConstIdx := ↥(matchingConstPairs L₁ L₂ isFig4Logical))
      (fun c' t' ↦ pairIndicator_nonneg isFig4Logical c'.1 t'.1)
      (fun t' ↦ (termWeight_pos L₁ L₂ isFig4Logical t'.1).le)
      (fun c' ↦ (constWeight_pos L₁ L₂ isFig4Logical c'.1).le)
      (fun _ ↦ ⟨hy_pos.le, hy_le⟩) hfix c
    exact hy_pos.trans_le hle
  · unfold libraryConstScoreLimit
    exact (constScoreLimit_mem_Ico
      (TermIdx := ↥(matchingTermPairs L₁ L₂ isFig4Logical))
      (ConstIdx := ↥(matchingConstPairs L₁ L₂ isFig4Logical))
      (fun c' t' ↦ pairIndicator_nonneg isFig4Logical c'.1 t'.1)
      (fun t' ↦ (termWeight_pos L₁ L₂ isFig4Logical t'.1).le)
      (fun c' ↦ (constWeight_pos L₁ L₂ isFig4Logical c'.1).le) c).2

end Papers.arxiv_2107_10188

end
