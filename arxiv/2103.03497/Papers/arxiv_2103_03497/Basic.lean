module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaojun Zhou, "Multiagent based state
   transition algorithm for global optimization", arXiv:2103.03497v1,
   https://arxiv.org/abs/2103.03497. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Preliminaries and Deterministic MASTA Convergence

This module formalizes Section II (basic continuous state transition algorithm operators and linear
convergence rate) and Sections III.A.1–III.A.2 (multiagent-based state transition algorithm with a
fixed or varying rate of convergence, plus the first two illustrative optimization examples) of
Xiaojun Zhou, *Multiagent based state transition algorithm for global optimization*
(`arXiv:2103.03497v1`).

## Main declarations

* `Papers.«arxiv-2103.03497».staStateStep`: unified linear state-space update `A_k x_k + B_k u_k`.
* `Papers.«arxiv-2103.03497».staRotationOp`, `staTranslationOp`, `staExpansionOp`,
  `staAxesionOp`: the four basic continuous STA operators on `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2103.03497».fixedRateSeq` and `tendsto_fixedRateSeq_of_abs_lt_one`: fixed-rate
  update `x_{k+1} = η x_k + (1 - η) best`, closed form `best + η^k (x₀ - best)`, and convergence.
* `Papers.«arxiv-2103.03497».varyingRateSeq`, `tendsto_varyingRateSeq_of_tendsto_prod`, and
  `tendsto_varyingRateSeq_of_abs_le`: varying-rate update `x_{k+1} = η_k x_k + (1 - η_k) best`,
  closed form, and convergence under product convergence or uniform contraction.
* `Papers.«arxiv-2103.03497».exists_varyingRate_abs_lt_one_not_strictAnti` and
  `exists_varyingRate_abs_lt_one_not_tendsto`: sharp counterexamples showing `∀ k, |η k| < 1`
  neither implies strict decrease when a factor vanishes nor implies convergence to `best`.
* `Papers.«arxiv-2103.03497».examObjective`, `examBest`, and convergence theorems for Examples 1–2.

## Source correspondence

* `MASTA.tex` (`arXiv:2103.03497v1`, Section II lines 546–584,
  Section III.A.1 Eq. (6) lines 612–615, Example 1 lines 628–647,
  Section III.A.2 Eq. (9) lines 651–654, Example 2 lines 664–678).

## Formalization notes

* In Section III.A.2 (`MASTA.tex:659`, `arXiv:2103.03497v1`), the text asserts that `|η_k| < 1`
  yields a strictly decreasing product sequence `{|η_0 ⋯ η_k|}` and hence convergence to `best`.
  Both claims require refinement: zero factors give a non-increasing (not strictly decreasing)
  product, and `|η_k| < 1` alone does not force the product to tend to `0` (disproved by
  `η_k = 1 - 1 / (k + 2)^2`).
-/

public section

noncomputable section

open Filter

open scoped Topology

namespace Papers.arxiv_2103_03497

section BasicSTA

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Unified state-space transition step `x_{k+1} = A_k x_k + B_k u_k` for the basic state
transition algorithm (`MASTA.tex`, Section II.A). -/
def staStateStep (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E) (u : ℕ → F) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => A k (staStateStep A B u x₀ k) + B k (u k)

@[simp]
theorem staStateStep_zero (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E) (u : ℕ → F) (x₀ : E) :
    staStateStep A B u x₀ 0 = x₀ := by
  rw [staStateStep]

@[simp]
theorem staStateStep_succ (A : ℕ → E →L[ℝ] E) (B : ℕ → F →L[ℝ] E) (u : ℕ → F) (x₀ : E)
    (k : ℕ) :
    staStateStep A B u x₀ (k + 1) =
      A k (staStateStep A B u x₀ k) + B k (u k) := by
  rw [staStateStep]

/-- Basic continuous STA rotation operator on `EuclideanSpace ℝ (Fin n)`:
`x + (α / (n * ‖x‖)) • (R_r * x)`. -/
def staRotationOp {n : ℕ} (α : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + (α / ((n : ℝ) * ‖x‖)) • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R x)

theorem staRotationOp_def {n : ℕ} (α : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    staRotationOp α R x =
      x + (α / ((n : ℝ) * ‖x‖)) • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R x) := by
  rw [staRotationOp]

/-- When `n ≠ 0` and `x ≠ 0`, the displacement of `staRotationOp` lies in the ball of radius
`(|α| / n) * ‖Matrix.toEuclideanCLM R‖`. -/
theorem norm_staRotationOp_sub_le {n : ℕ} (hn : 0 < n) (α : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖staRotationOp α R x - x‖ ≤
      (|α| / (n : ℝ)) * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [staRotationOp_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
    abs_mul, abs_of_pos hn_pos, abs_of_pos hnx]
  calc
    |α| / ((n : ℝ) * ‖x‖) * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R x‖
      ≤ (|α| / ((n : ℝ) * ‖x‖)) *
          (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R‖ * ‖x‖) := by
          gcongr
          exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R).le_opNorm x
    _ = (|α| / (n : ℝ)) * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R‖ := by
          have hnx0 : ‖x‖ ≠ 0 := hnx.ne'
          field_simp [hnx0]

/-- Basic continuous STA translation operator on `EuclideanSpace ℝ (Fin n)`:
`x + (β * r_t) • ((x - xPrev) / ‖x - xPrev‖)`. -/
def staTranslationOp {n : ℕ} (β r : ℝ) (xPrev x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x + ((β * r) / ‖x - xPrev‖) • (x - xPrev)

theorem staTranslationOp_def {n : ℕ} (β r : ℝ) (xPrev x : EuclideanSpace ℝ (Fin n)) :
    staTranslationOp β r xPrev x = x + ((β * r) / ‖x - xPrev‖) • (x - xPrev) := by
  rw [staTranslationOp]

/-- The step size of `staTranslationOp` equals `|β * r|` whenever `x ≠ xPrev`. -/
theorem norm_staTranslationOp_sub {n : ℕ} (β r : ℝ)
    {xPrev x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ xPrev) :
    ‖staTranslationOp β r xPrev x - x‖ = |β * r| := by
  have hnorm : ‖x - xPrev‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [staTranslationOp_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_div,
    abs_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
  field_simp [hnorm]

/-- Basic continuous STA expansion operator on `EuclideanSpace ℝ (Fin n)`:
`x + γ • (R_e * x)`. -/
def staExpansionOp {n : ℕ} (γ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + γ • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R x)

theorem staExpansionOp_def {n : ℕ} (γ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    staExpansionOp γ R x = x + γ • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R x) := by
  rw [staExpansionOp]

/-- Basic continuous STA axesion operator on `EuclideanSpace ℝ (Fin n)`:
`x + δ • (R_a * x)`. -/
def staAxesionOp {n : ℕ} (δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  x + δ • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R x)

theorem staAxesionOp_def {n : ℕ} (δ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    staAxesionOp δ R x = x + δ • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) R x) := by
  rw [staAxesionOp]

/-- Linear convergence ratio `‖x_{k+1} - x*‖ / ‖x_k - x*‖` at step `k` (`MASTA.tex`, Section II.B).
Meaningful when `x k ≠ xStar`. -/
def linearConvergenceRatio (x : ℕ → E) (xStar : E) (k : ℕ) : ℝ :=
  ‖x (k + 1) - xStar‖ / ‖x k - xStar‖

omit [NormedSpace ℝ E] in
theorem linearConvergenceRatio_def (x : ℕ → E) (xStar : E) (k : ℕ) :
    linearConvergenceRatio x xStar k = ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ := by
  rw [linearConvergenceRatio]

end BasicSTA

section FixedAndVaryingRate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fixed-rate MASTA update sequence (Eq. (6), `MASTA.tex:612–615`):
`x_{k+1} = η x_k + (1 - η) best`, assuming the incumbent best solution `best` stays constant. -/
def fixedRateSeq (η : ℝ) (best x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => η • fixedRateSeq η best x₀ k + (1 - η) • best

@[simp]
theorem fixedRateSeq_zero (η : ℝ) (best x₀ : E) :
    fixedRateSeq η best x₀ 0 = x₀ := by
  rw [fixedRateSeq]

@[simp]
theorem fixedRateSeq_succ (η : ℝ) (best x₀ : E) (k : ℕ) :
    fixedRateSeq η best x₀ (k + 1) = η • fixedRateSeq η best x₀ k + (1 - η) • best := by
  rw [fixedRateSeq]

/-- Closed-form expression for the fixed-rate MASTA sequence:
`x_k = best + η^k (x₀ - best)`. -/
theorem fixedRateSeq_eq (η : ℝ) (best x₀ : E) (k : ℕ) :
    fixedRateSeq η best x₀ k = best + η ^ k • (x₀ - best) := by
  induction k with
  | zero => rw [fixedRateSeq_zero, pow_zero, one_smul, add_sub_cancel]
  | succ k ih =>
      rw [fixedRateSeq_succ, ih, smul_add, smul_smul, pow_succ']
      module

/-- Difference from the leader in the fixed-rate MASTA sequence. -/
theorem fixedRateSeq_sub (η : ℝ) (best x₀ : E) (k : ℕ) :
    fixedRateSeq η best x₀ k - best = η ^ k • (x₀ - best) := by
  rw [fixedRateSeq_eq, add_sub_cancel_left]

/-- Exact linear convergence ratio `|η|` for the fixed-rate sequence whenever `η ≠ 0` and
`x₀ ≠ best`. -/
theorem linearConvergenceRatio_fixedRateSeq {η : ℝ} (hη : η ≠ 0) {best x₀ : E}
    (hx : x₀ ≠ best) (k : ℕ) :
    linearConvergenceRatio (fixedRateSeq η best x₀) best k = |η| := by
  rw [linearConvergenceRatio_def, fixedRateSeq_sub, fixedRateSeq_sub, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, pow_succ']
  have hden : |η| ^ k * ‖x₀ - best‖ ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero k (abs_ne_zero.mpr hη)) ?_
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [mul_assoc, mul_div_cancel_right₀ _ hden]

/-- If `|η| < 1` and `best` remains constant, every agent following the fixed-rate MASTA
update converges to `best`. -/
theorem tendsto_fixedRateSeq_of_abs_lt_one {η : ℝ} (hη : |η| < 1) (best x₀ : E) :
    Tendsto (fixedRateSeq η best x₀) atTop (𝓝 best) := by
  have hpow : Tendsto (fun k : ℕ ↦ η ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hη
  have hsmul : Tendsto (fun k : ℕ ↦ η ^ k • (x₀ - best)) atTop (𝓝 ((0 : ℝ) • (x₀ - best))) :=
    hpow.smul tendsto_const_nhds
  rw [zero_smul] at hsmul
  have hadd : Tendsto (fun k : ℕ ↦ best + η ^ k • (x₀ - best)) atTop (𝓝 (best + 0)) :=
    tendsto_const_nhds.add hsmul
  rw [add_zero] at hadd
  exact hadd.congr (fun k ↦ (fixedRateSeq_eq η best x₀ k).symm)

/-- Varying-rate MASTA update sequence (Eq. (9), `MASTA.tex:651–654`):
`x_{k+1} = η_k x_k + (1 - η_k) best`. -/
def varyingRateSeq (η : ℕ → ℝ) (best x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => η k • varyingRateSeq η best x₀ k + (1 - η k) • best

@[simp]
theorem varyingRateSeq_zero (η : ℕ → ℝ) (best x₀ : E) :
    varyingRateSeq η best x₀ 0 = x₀ := by
  rw [varyingRateSeq]

@[simp]
theorem varyingRateSeq_succ (η : ℕ → ℝ) (best x₀ : E) (k : ℕ) :
    varyingRateSeq η best x₀ (k + 1) =
      η k • varyingRateSeq η best x₀ k + (1 - η k) • best := by
  rw [varyingRateSeq]

/-- Closed-form expression for the varying-rate MASTA sequence:
`x_k = best + (∏ j ∈ Finset.range k, η j) • (x₀ - best)`. -/
theorem varyingRateSeq_eq (η : ℕ → ℝ) (best x₀ : E) (k : ℕ) :
    varyingRateSeq η best x₀ k = best + (∏ j ∈ Finset.range k, η j) • (x₀ - best) := by
  induction k with
  | zero => rw [varyingRateSeq_zero, Finset.range_zero, Finset.prod_empty, one_smul, add_sub_cancel]
  | succ k ih =>
      rw [varyingRateSeq_succ, ih, Finset.prod_range_succ, mul_comm _ (η k), smul_add, smul_smul]
      module

/-- Difference from the leader in the varying-rate MASTA sequence. -/
theorem varyingRateSeq_sub (η : ℕ → ℝ) (best x₀ : E) (k : ℕ) :
    varyingRateSeq η best x₀ k - best = (∏ j ∈ Finset.range k, η j) • (x₀ - best) := by
  rw [varyingRateSeq_eq, add_sub_cancel_left]

/-- Weak monotonicity (`Antitone`) of cumulative factor magnitudes when `∀ k, |η k| ≤ 1`. -/
theorem antitone_abs_prod_of_abs_le_one {η : ℕ → ℝ} (hle : ∀ k, |η k| ≤ 1) :
    Antitone (fun k ↦ |∏ j ∈ Finset.range k, η j|) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [Finset.prod_range_succ, abs_mul]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hle k) (abs_nonneg (∏ j ∈ Finset.range k, η j))

/-- Witness showing that `∀ k, |η k| < 1` does not imply `StrictAnti` of cumulative product
magnitudes when a factor vanishes (`η_k = 0`). -/
theorem exists_varyingRate_abs_lt_one_not_strictAnti :
    ∃ η : ℕ → ℝ, (∀ k, |η k| < 1) ∧ ¬ StrictAnti (fun k ↦ |∏ j ∈ Finset.range k, η j|) := by
  refine ⟨fun _ ↦ 0, fun _ ↦ by norm_num, fun hstrict ↦ ?_⟩
  have h12 : |∏ _j ∈ Finset.range 2, (0 : ℝ)| < |∏ _j ∈ Finset.range 1, (0 : ℝ)| :=
    hstrict (by norm_num : 1 < 2)
  norm_num at h12

/-- Strict monotonicity of cumulative factor magnitudes when `∀ k, η k ≠ 0` and `|η k| < 1`. -/
theorem strictAnti_abs_prod_of_pos_of_abs_lt_one {η : ℕ → ℝ}
    (hpos : ∀ k, η k ≠ 0) (hlt : ∀ k, |η k| < 1) :
    StrictAnti (fun k ↦ |∏ j ∈ Finset.range k, η j|) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  rw [Finset.prod_range_succ, abs_mul]
  have hprod_pos : 0 < |∏ j ∈ Finset.range k, η j| :=
    abs_pos.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpos j)
  simpa only [mul_one] using mul_lt_mul_of_pos_left (hlt k) hprod_pos

/-- Convergence of the varying-rate MASTA sequence whenever the cumulative product
`∏_{j < k} η_j` converges to `0`. -/
theorem tendsto_varyingRateSeq_of_tendsto_prod {η : ℕ → ℝ}
    (hprod : Tendsto (fun k ↦ ∏ j ∈ Finset.range k, η j) atTop (𝓝 0)) (best x₀ : E) :
    Tendsto (varyingRateSeq η best x₀) atTop (𝓝 best) := by
  have hsmul : Tendsto (fun k ↦ (∏ j ∈ Finset.range k, η j) • (x₀ - best)) atTop (𝓝 0) := by
    simpa only [zero_smul] using hprod.smul (tendsto_const_nhds (x := x₀ - best))
  have hadd :
      Tendsto (fun k ↦ best + (∏ j ∈ Finset.range k, η j) • (x₀ - best)) atTop (𝓝 best) := by
    simpa only [add_zero] using tendsto_const_nhds.add hsmul
  exact hadd.congr (fun k ↦ (varyingRateSeq_eq η best x₀ k).symm)

/-- Sufficient contraction criterion for varying-rate MASTA convergence: if `|η_k| ≤ c < 1`
for all `k`, then `x_k → best`. -/
theorem tendsto_varyingRateSeq_of_abs_le {η : ℕ → ℝ} {c : ℝ} (hc : c < 1)
    (hη : ∀ k, |η k| ≤ c) (best x₀ : E) :
    Tendsto (varyingRateSeq η best x₀) atTop (𝓝 best) := by
  have hc0 : 0 ≤ c := (abs_nonneg (η 0)).trans (hη 0)
  have hpow : Tendsto (fun k : ℕ ↦ c ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hc0])
  have habs : Tendsto (fun k ↦ |∏ j ∈ Finset.range k, η j|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hpow
    rw [Finset.abs_prod]
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ, pow_succ]
        exact mul_le_mul ih (hη k) (abs_nonneg _) (pow_nonneg hc0 k)
  have hprod : Tendsto (fun k ↦ ∏ j ∈ Finset.range k, η j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using habs
  exact tendsto_varyingRateSeq_of_tendsto_prod hprod best x₀

private def counterexampleEta (k : ℕ) : ℝ :=
  1 - 1 / ((k + 2 : ℝ) ^ 2)

private lemma counterexampleEta_pos (k : ℕ) : 0 < counterexampleEta k := by
  have hk : (2 : ℝ) ≤ k + 2 := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  have hsq : (4 : ℝ) ≤ (k + 2 : ℝ) ^ 2 := by nlinarith
  have hdiv : 1 / ((k + 2 : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
  unfold counterexampleEta
  linarith

private lemma counterexampleEta_abs_lt_one (k : ℕ) : |counterexampleEta k| < 1 := by
  have hk_pos : 0 < ((k + 2 : ℝ) ^ 2) := by positivity
  have hlt : counterexampleEta k < 1 := by
    unfold counterexampleEta
    linarith [one_div_pos.mpr hk_pos]
  rw [abs_of_pos (counterexampleEta_pos k)]
  exact hlt

private lemma counterexample_prod_eq (k : ℕ) :
    ∏ j ∈ Finset.range k, counterexampleEta j = ((k + 2 : ℝ)) / (2 * (k + 1 : ℝ)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      unfold counterexampleEta
      have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
      have hk2 : (k + 2 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hk1, hk2]
      ring

/-- Sharp counterexample to Section III.A.2 (`MASTA.tex:659`): a schedule `η_k` satisfying
`∀ k, 0 < η_k` and `|η_k| < 1` (so the cumulative product magnitudes are strictly decreasing)
need not converge to `best` when `x₀ ≠ best`. Specifically, `η k = 1 - 1 / (k + 2)^2` gives
`varyingRateSeq η 0 1 k > 1 / 2` for every `k`. -/
theorem exists_varyingRate_abs_lt_one_not_tendsto :
    ∃ η : ℕ → ℝ,
      (∀ k, |η k| < 1) ∧
      StrictAnti (fun k ↦ |∏ j ∈ Finset.range k, η j|) ∧
      (∀ k, (1 / 2 : ℝ) < varyingRateSeq η (0 : ℝ) 1 k) ∧
      ¬ Tendsto (varyingRateSeq η (0 : ℝ) 1) atTop (𝓝 0) := by
  refine ⟨counterexampleEta, counterexampleEta_abs_lt_one, ?_, ?_, ?_⟩
  · exact strictAnti_abs_prod_of_pos_of_abs_lt_one
      (fun k ↦ (counterexampleEta_pos k).ne') counterexampleEta_abs_lt_one
  · intro k
    rw [varyingRateSeq_eq, zero_add, sub_zero, smul_eq_mul, mul_one, counterexample_prod_eq]
    have hk1 : 0 < (k + 1 : ℝ) := by positivity
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · intro ht
    have hgt : ∀ᶠ k in atTop, varyingRateSeq counterexampleEta (0 : ℝ) 1 k < 1 / 2 :=
      ht.eventually (gt_mem_nhds (by norm_num))
    obtain ⟨k, hk⟩ := hgt.exists
    have hlow : (1 / 2 : ℝ) < varyingRateSeq counterexampleEta (0 : ℝ) 1 k := by
      rw [varyingRateSeq_eq, zero_add, sub_zero, smul_eq_mul, mul_one, counterexample_prod_eq]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith

end FixedAndVaryingRate

section ExamplesOneAndTwo

/-- Objective function in Examples 1 and 2 (`MASTA.tex:628–678`):
`f₀(x) = (x₁ - 1)^2 + (x₂ - 2 x₁^2)^2`. -/
def examObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 - 1) ^ 2 + (x 1 - 2 * x 0 ^ 2) ^ 2

theorem examObjective_def (x : EuclideanSpace ℝ (Fin 2)) :
    examObjective x = (x 0 - 1) ^ 2 + (x 1 - 2 * x 0 ^ 2) ^ 2 := by
  rw [examObjective]

/-- The unique global minimizer `[1, 2]ᵀ` in Examples 1–3 (`MASTA.tex:632, 709`). -/
def examBest : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 2]

@[simp]
theorem examBest_apply_zero : examBest 0 = 1 := by
  rw [examBest]
  rfl

@[simp]
theorem examBest_apply_one : examBest 1 = 2 := by
  rw [examBest]
  rfl

theorem examObjective_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ examObjective x := by
  rw [examObjective_def]
  positivity

@[simp]
theorem examObjective_examBest : examObjective examBest = 0 := by
  simp [examObjective_def]

/-- `examBest` is the unique global minimizer of `examObjective`. -/
theorem examObjective_eq_zero_iff (x : EuclideanSpace ℝ (Fin 2)) :
    examObjective x = 0 ↔ x = examBest := by
  constructor
  · intro hx
    rw [examObjective_def] at hx
    have h0 : (x 0 - 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 2 * x 0 ^ 2)]
    have h1 : (x 1 - 2 * x 0 ^ 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 - 2 * x 0 ^ 2)]
    have hx0 : x 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h0)
    have hx1 : x 1 = 2 := by
      have hsub : x 1 - 2 * x 0 ^ 2 = 0 := sq_eq_zero_iff.mp h1
      rw [hx0] at hsub
      linarith
    ext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
  · rintro rfl
    exact examObjective_examBest

theorem isMinOn_examObjective : IsMinOn examObjective Set.univ examBest := by
  intro x _
  rw [examObjective_examBest]
  exact examObjective_nonneg x

/-- Example 1 (`MASTA.tex:628–647`): with `η = -0.5`, every agent converges to `examBest`. -/
theorem tendsto_fixedRateSeq_exam (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fixedRateSeq (-1 / 2 : ℝ) examBest x₀) atTop (𝓝 examBest) :=
  tendsto_fixedRateSeq_of_abs_lt_one (by norm_num) examBest x₀

/-- Linearly increasing varying-rate schedule from `-0.9` to `-0.1` over `K` steps
(Example 2, `MASTA.tex:664–678`, extended smoothly beyond `K` at `-0.1`). -/
def linearVaryingSchedule (K : ℕ) (k : ℕ) : ℝ :=
  if k ≤ K then -(9 / 10 : ℝ) + ((k : ℝ) / max (K : ℝ) 1) * (4 / 5 : ℝ) else -(1 / 10 : ℝ)

theorem linearVaryingSchedule_def (K k : ℕ) :
    linearVaryingSchedule K k =
      if k ≤ K then -(9 / 10 : ℝ) + ((k : ℝ) / max (K : ℝ) 1) * (4 / 5 : ℝ)
      else -(1 / 10 : ℝ) := by
  rw [linearVaryingSchedule]

theorem abs_linearVaryingSchedule_le (K k : ℕ) : |linearVaryingSchedule K k| ≤ 9 / 10 := by
  unfold linearVaryingSchedule
  split_ifs with hk
  · have hK : 1 ≤ max (K : ℝ) 1 := le_max_right _ _
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hfrac_nonneg : 0 ≤ (k : ℝ) / max (K : ℝ) 1 := div_nonneg hk0 (by positivity)
    have hfrac_le : (k : ℝ) / max (K : ℝ) 1 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (Nat.cast_le.mpr hk).trans (le_max_left _ _)
    rw [abs_le]
    constructor <;> linarith
  · norm_num

/-- Example 2 (`MASTA.tex:664–678`): with the linear schedule from `-0.9` to `-0.1`, every agent
converges to `examBest`. -/
theorem tendsto_varyingRateSeq_exam (K : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (varyingRateSeq (linearVaryingSchedule K) examBest x₀) atTop (𝓝 examBest) :=
  tendsto_varyingRateSeq_of_abs_le (c := 9 / 10) (by norm_num)
    (abs_linearVaryingSchedule_le K) examBest x₀

end ExamplesOneAndTwo

end Papers.arxiv_2103_03497
