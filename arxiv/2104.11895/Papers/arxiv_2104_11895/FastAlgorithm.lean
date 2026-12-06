module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Algorithm
public import Papers.arxiv_2104_11895.FastOptimization
public import Papers.arxiv_2104_11895.Generalization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic

/-!
# Fast Random-Feature Solver and FNN Generalization (`algo::opt`, `cor::2`)

Formalization of the unit-normalized `algo::opt` solver (`fastOptUnitDir`, `fastOptSolver`),
repaired additive-slack and zero-noise `lemma::algo-performance` (`algo_opt_performance_zero_eps`,
`algo_opt_performance_slack`), and unconditional repaired Corollary `cor::2` (`cor_2_zero_eps`,
`cor_2_repaired`, `cor_2_log_repaired`) from Section 5.3 and Appendix I
(`text.tex:763-797, 2153-2255`) of *Achieving Small Test Error in Mildly Overparameterized Neural
Networks* (`arXiv:2104.11895v1`).

## Formalization Notes
`cor::2` (`text.tex:787-797`) applies `lemma::algo-performance` to `β_i = ℓ'(-y_i f(x_i; θ*))`
and omits `‖X‖₂ = 1` a.s. (`claim::concen-3`), `r < γ / (16 d)`, `λ₀ ≥ √n`, and the `4` / `16`
Hoeffding exponent constants (`claim::concen::1`, `claim::concen-2`), while general `ε > 0` admits
cancelling `(e₀, ±1)` outliers (`ErrataCounterexamples.lean`). Using the exact additive-slack
bound `(r γ / 17) ∑ β_i ≤ (24 / 17) r E_tel + |∑ y_i β_i relu ⟪v_j, x_i⟫|` and fixed-radius
PAC generalization yields `cor_2_zero_eps` (`ε = 0`) and `cor_2_log_repaired`
(`O(ε / γ + log n / (r γ √n) + √(log(1 / δ) / n) / γ)`) unconditionally under
`TelgarskyAssumptions`.

## Main declarations
- `Papers.arxiv_2104_11895.fastOptUnitDir`, `Papers.arxiv_2104_11895.fastOptSolver`,
  `Papers.arxiv_2104_11895.fastOptOutput`,
  `Papers.arxiv_2104_11895.fastOptPolyTermination`: unit-normalized `algo::opt` direction, FNN
  dual maximizer, output parameters, and termination predicate.
- `Papers.arxiv_2104_11895.algo_opt_performance_zero_eps`,
  `Papers.arxiv_2104_11895.algo_opt_performance_slack`: repaired `lemma::algo-performance`
  uniform over `β ∈ [0, 1]^n`.
- `Papers.arxiv_2104_11895.cor_2_zero_eps`, `Papers.arxiv_2104_11895.cor_2_repaired`,
  `Papers.arxiv_2104_11895.cor_2_log_repaired`: repaired `cor::2` generalization and complexity.
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators NNReal
open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability

namespace Papers.arxiv_2104_11895

/-! ### 1. Unit-Normalized `algo::opt` Solver (`text.tex:763-775`) -/

/-- Unit-normalized random-feature perturbation direction for `algo::opt` (`text.tex:772`). -/
@[nolint defsWithUnderscore]
def fastOptUnitDir {d n : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (β : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (j : Fin (2 * M)) :
    EuclideanSpace ℝ (Fin d) :=
  let w := (ω j : EuclideanSpace ℝ (Fin d)) + (r * altSign M j) • fastOptDirection β x y (ω j)
  if w = 0 then EuclideanSpace.single 0 1 else ‖w‖⁻¹ • w

lemma fastOptUnitDir_def {d n : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (β : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (j : Fin (2 * M)) :
    fastOptUnitDir M r β x y ω j =
      let w := (ω j : EuclideanSpace ℝ (Fin d)) +
        (r * altSign M j) • fastOptDirection β x y (ω j)
      if w = 0 then EuclideanSpace.single 0 1 else ‖w‖⁻¹ • w := by rw [fastOptUnitDir]

lemma norm_fastOptUnitDir_eq_one {d n : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (β : Fin n → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (j : Fin (2 * M)) :
    ‖fastOptUnitDir M r β x y ω j‖ = 1 := by
  rw [fastOptUnitDir_def]; dsimp only; split_ifs with hw
  · simp [PiLp.norm_single]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- `algo::opt` dual solver for `fnnMasks d` maximizing `dualCorr` over the `2 * M` unit
directions `{fastOptUnitDir M r (β θ) x y ω j | j : Fin (2 * M)}` (`text.tex:772-774`). -/
@[nolint defsWithUnderscore]
def fastOptSolver {d n m : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (ℓ : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (_s : Fin (d - d + 1)) (θ : NetParams d m) : EuclideanSpace ℝ (Fin d) :=
  let β : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet (fnnMasks d) θ (x i)))
  if _h : 0 < M then
    let hne : (Finset.univ : Finset (Fin (2 * M))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let jstar := Classical.choose ((Finset.univ : Finset (Fin (2 * M))).exists_max_image
      (fun j ↦ dualCorr ℓ (fnnMasks d) x y θ (fun _ ↦ 1) (fastOptUnitDir M r β x y ω j)) hne)
    fastOptUnitDir M r β x y ω jstar
  else EuclideanSpace.single 0 1

lemma fastOptSolver_def {d n m : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (ℓ : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (s : Fin (d - d + 1)) (θ : NetParams d m) :
    fastOptSolver M r ℓ x y ω s θ =
      let β : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet (fnnMasks d) θ (x i)))
      if _h : 0 < M then
        let hne : (Finset.univ : Finset (Fin (2 * M))).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        let jstar := Classical.choose ((Finset.univ : Finset (Fin (2 * M))).exists_max_image
          (fun j ↦ dualCorr ℓ (fnnMasks d) x y θ (fun _ ↦ 1)
            (fastOptUnitDir M r β x y ω j)) hne)
        fastOptUnitDir M r β x y ω jstar
      else EuclideanSpace.single 0 1 := by rw [fastOptSolver]

lemma norm_fastOptSolver_eq_one {d n m : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (ℓ : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (s : Fin (d - d + 1)) (θ : NetParams d m) : ‖fastOptSolver M r ℓ x y ω s θ‖ = 1 := by
  rw [fastOptSolver_def]; dsimp only; split_ifs
  · exact norm_fastOptUnitDir_eq_one M r _ x y ω _
  · simp [PiLp.norm_single]

lemma le_dualCorr_fastOptSolver {d n m : ℕ} [NeZero d] {M : ℕ} (hM : 0 < M) (r : ℝ) (ℓ : ℝ → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (s : Fin (d - d + 1)) (θ : NetParams d m) (j : Fin (2 * M)) :
    let β : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet (fnnMasks d) θ (x i)))
    |∑ i : Fin n, y i * β i * relu ⟪fastOptUnitDir M r β x y ω j, x i⟫_ℝ| ≤
      dualCorr ℓ (fnnMasks d) x y θ (fnnMasks d s.1) (fastOptSolver M r ℓ x y ω s θ) := by
  intro β
  have h1 : |∑ i : Fin n, y i * β i * relu ⟪fastOptUnitDir M r β x y ω j, x i⟫_ℝ| =
      dualCorr ℓ (fnnMasks d) x y θ (fun _ ↦ 1) (fastOptUnitDir M r β x y ω j) := by
    rw [dualCorr_def]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [maskProd_ones]; dsimp [β]; ring
  rw [h1, fastOptSolver_def]; dsimp only; split_ifs
  have hmax := Classical.choose_spec ((Finset.univ : Finset (Fin (2 * M))).exists_max_image
    (fun k ↦ dualCorr ℓ (fnnMasks d) x y θ (fun _ ↦ 1) (fastOptUnitDir M r β x y ω k))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
  rw [show fnnMasks d s.1 = fun _ ↦ 1 from funext (fnnMasks_apply d s.1)]
  exact hmax.2 j (Finset.mem_univ j)

/-- Output network parameters returned by `algo::main` paired with `fastOptSolver`. -/
@[nolint defsWithUnderscore]
def fastOptOutput {d n m : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (ℓ : ℝ → ℝ) (hm : n + 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) : NetParams d m :=
  algoOutput ℓ (fnnMasks d) (isPeriodicMaskSeries_fnnMasks NeZero.one_le)
    (by simpa [Nat.sub_self] using hm) x y lambda0 hlambda0 u₀ a₀ (fastOptSolver M r ℓ x y ω)

lemma fastOptOutput_def {d n m : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (ℓ : ℝ → ℝ) (hm : n + 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) :
    fastOptOutput M r ℓ hm x y ω lambda0 hlambda0 u₀ a₀ =
      algoOutput ℓ (fnnMasks d) (isPeriodicMaskSeries_fnnMasks NeZero.one_le)
        (by simpa [Nat.sub_self] using hm) x y lambda0 hlambda0 u₀ a₀
        (fastOptSolver M r ℓ x y ω) := by
  rw [fastOptOutput]

/-- Polynomial GD step-count termination predicate for `algo::main` paired with
`fastOptSolver`. -/
@[nolint defsWithUnderscore]
def fastOptPolyTermination {d n m : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (ℓ : ℝ → ℝ) (hm : n + 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) : Prop :=
  AlgoPolyTermination ℓ (fnnMasks d) (isPeriodicMaskSeries_fnnMasks NeZero.one_le)
    (by simpa [Nat.sub_self] using hm) x y lambda0 hlambda0 u₀ a₀ (fastOptSolver M r ℓ x y ω)

lemma fastOptPolyTermination_def {d n m : ℕ} [NeZero d] (M : ℕ) (r : ℝ) (ℓ : ℝ → ℝ) (hm : n + 1 ≤ m)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (lambda0 : ℝ) (hlambda0 : 0 < lambda0) (u₀ : Fin m → EuclideanSpace ℝ (Fin d))
    (a₀ : Fin m → ℝ) :
    fastOptPolyTermination M r ℓ hm x y ω lambda0 hlambda0 u₀ a₀ =
      AlgoPolyTermination ℓ (fnnMasks d) (isPeriodicMaskSeries_fnnMasks NeZero.one_le)
        (by simpa [Nat.sub_self] using hm) x y lambda0 hlambda0 u₀ a₀
        (fastOptSolver M r ℓ x y ω) := by
  rw [fastOptPolyTermination]

/-! ### 2. Deterministic Additive-Slack Slice for `algo::opt` -/

private lemma signed_relu_perturb_lb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u x v : E) {r s : ℝ} (hr : 0 ≤ r) (hx : ‖x‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hs : s = 1 ∨ s = -1) :
    s * (relu ⟪u, x⟫_ℝ + r * (if 0 ≤ ⟪u, x⟫_ℝ then ⟪v, x⟫_ℝ else 0)) -
      (if |⟪u, x⟫_ℝ| < r then 2 * r else 0) ≤ s * relu ⟪u + r • v, x⟫_ℝ := by
  rcases hs with rfl | rfl
  · simpa using relu_perturb_lower_bound u x v hr hx hv
  · have hrv : |r * ⟪v, x⟫_ℝ| ≤ r := by
      rw [abs_mul, abs_of_nonneg hr]
      exact mul_le_of_le_one_right hr ((abs_real_inner_le_norm v x).trans
        ((mul_le_mul hv hx (norm_nonneg x) zero_le_one).trans_eq (one_mul 1)))
    rw [inner_add_left, real_inner_smul_left]
    suffices h : relu (⟪u, x⟫_ℝ + r * ⟪v, x⟫_ℝ) ≤ relu ⟪u, x⟫_ℝ +
        r * (if 0 ≤ ⟪u, x⟫_ℝ then ⟪v, x⟫_ℝ else 0) +
        (if |⟪u, x⟫_ℝ| < r then 2 * r else 0) by linarith
    by_cases hband : |⟪u, x⟫_ℝ| < r
    · simp only [hband, ite_true]
      rcases le_or_gt 0 ⟪u, x⟫_ℝ with hu | hu
      · simp only [hu, ite_true, relu_eq_self_of_nonneg hu, relu_def]
        exact max_le (by linarith [(abs_le.mp hband.le).1, (abs_le.mp hrv).1])
          (by linarith [(abs_le.mp hband.le).1, (abs_le.mp hrv).1])
      · simp only [hu.not_ge, ite_false, relu_eq_zero_of_nonpos hu.le, zero_add, mul_zero,
          add_zero, relu_def]
        exact max_le (by linarith [(abs_le.mp hband.le).2, (abs_le.mp hrv).2]) (by linarith)
    · simp only [hband, ite_false, add_zero]
      have hge : r ≤ |⟪u, x⟫_ℝ| := le_of_not_gt hband
      rcases le_or_gt 0 ⟪u, x⟫_ℝ with hu | hu
      · rw [abs_of_nonneg hu] at hge; simp only [hu, ite_true]
        rw [relu_eq_self_of_nonneg hu, relu_eq_self_of_nonneg (by linarith [(abs_le.mp hrv).1])]
      · rw [abs_of_neg hu] at hge; simp only [hu.not_ge, ite_false, mul_zero, add_zero]
        rw [relu_eq_zero_of_nonpos hu.le, relu_eq_zero_of_nonpos (by linarith [(abs_le.mp hrv).2])]

private lemma telgarskyEmpScore_ge_neg_one {d M : ℕ} (hM : 0 < M)
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (hvbar_norm : ∀ u, ‖vbar u‖ ≤ 1)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) {y : ℝ} (hy : y = 1 ∨ y = -1) :
    -1 ≤ telgarskyEmpScore vbar ω x y := by
  have hterm : ∀ j : Fin (2 * M),
      |(if 0 ≤ ⟪x, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x⟫_ℝ else 0)| ≤ 1 :=
    fun j ↦ by
      split_ifs
      · exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul (hvbar_norm _) hx (norm_nonneg x) zero_le_one).trans_eq (one_mul 1))
      · norm_num
  have hsum : |∑ j : Fin (2 * M),
      if 0 ≤ ⟪x, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x⟫_ℝ else 0| ≤
      2 * (M : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_mul, Nat.cast_ofNat]))
  have hy1 : |y| = 1 := by rcases hy with rfl | rfl <;> simp
  have habs : |telgarskyEmpScore vbar ω x y| ≤ 1 := by
    rw [telgarskyEmpScore_def, mul_comm (y / _), ← mul_div_assoc, div_eq_mul_inv, abs_mul, abs_mul,
      hy1, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * M)]
    calc |∑ j : Fin (2 * M), _| * 1 * (2 * (M : ℝ))⁻¹
        ≤ (2 * (M : ℝ)) * (2 * (M : ℝ))⁻¹ := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  exact (abs_le.mp habs).1

private lemma algo_opt_det_slice_slack {d n M : ℕ} [NeZero d] (hM : 0 < M)
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (hvbar_norm : ∀ u, ‖vbar u‖ ≤ 1) {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : ∀ i, ‖x i‖ ≤ 1)
    {y : Fin n → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1)
    (ω : Fin (2 * M) → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {r gamma E_bad : ℝ} (hr : 0 < r) (hr_lt : r < gamma / (16 * (d : ℝ))) (hgam_le1 : gamma ≤ 1)
    (hE_bad : (∑ i : Fin n, if gamma ≤ telgarskySphereScore vbar (x i) (y i) then (0 : ℝ) else 1) ≤
      E_bad)
    (h1 : ∀ i, |randFeatInitTerm ω (x i)| ≤ r * gamma / 8)
    (h2 : ∀ i, |telgarskyEmpScore vbar ω (x i) (y i) -
      telgarskySphereScore vbar (x i) (y i)| ≤ gamma / 2)
    (h3 : ∀ i, (2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
        |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ) ≤
      4 * r * (r * (d : ℝ) + r * gamma / 8))
    {β : Fin n → ℝ} (hβ : ∀ i, β i ∈ Set.Icc 0 1) :
    ∃ j : Fin (2 * M),
      (r * gamma / 16) * (∑ i : Fin n, β i) ≤ (3 / 2 : ℝ) * r * E_bad +
        |∑ i : Fin n, y i * β i * relu ⟪(ω j : EuclideanSpace ℝ (Fin d)) +
          (r * altSign M j) • fastOptDirection β x y (ω j), x i⟫_ℝ| ∧
      (r * gamma / 17) * (∑ i : Fin n, β i) ≤ (24 / 17 : ℝ) * r * E_bad +
        |∑ i : Fin n, y i * β i * relu ⟪fastOptUnitDir M r β x y ω j, x i⟫_ℝ| := by
  have hd_pos : (0 : ℝ) < 16 * d := by have := NeZero.pos d; positivity
  have hgam_pos : 0 < gamma := by linarith [(lt_div_iff₀ hd_pos).mp (hr.trans hr_lt)]
  have h16d : (16 : ℝ) ≤ 16 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
    nlinarith
  have hr_bound : r < 1 / 16 :=
    hr_lt.trans_le (div_le_div₀ (by norm_num) hgam_le1 (by norm_num) h16d)
  let t : ℝ := r * gamma / 8
  let vstar : Fin (2 * M) → EuclideanSpace ℝ (Fin d) := fun j ↦ fastOptDirection β x y (ω j)
  have hvstar_norm : ∀ j, ‖vstar j‖ ≤ 1 := fun j ↦ norm_fastOptDirection_le_one β x y (ω j)
  let u' : Fin (2 * M) → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ (ω j : EuclideanSpace ℝ (Fin d)) + (r * altSign M j) • vstar j
  let act (v : EuclideanSpace ℝ (Fin d)) (i : Fin n) (j : Fin (2 * M)) : ℝ :=
    if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then ⟪v, x i⟫_ℝ else 0
  let band (i : Fin n) : ℝ := ((Finset.univ.filter fun j : Fin (2 * M) ↦
    |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r).card : ℝ)
  have hterm_pt (i : Fin n) (j : Fin (2 * M)) :
      y i * altSign M j * (relu ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ +
        r * altSign M j * act (vstar j) i j) -
        (if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 2 * r else 0) ≤
      y i * altSign M j * relu ⟪u' j, x i⟫_ℝ := by
    have hs : y i * altSign M j = 1 ∨ y i * altSign M j = -1 := by
      by_cases hj : j.1 < M
      · rcases hy i with h | h <;> simp [h, altSign_lt hj]
      · rcases hy i with h | h <;> simp [h, altSign_ge (not_lt.mp hj)]
    have hrel := signed_relu_perturb_lb (ω j : EuclideanSpace ℝ (Fin d)) (x i)
      (altSign M j • vstar j) hr.le (hx i)
      (by rw [norm_smul, Real.norm_eq_abs, abs_altSign, one_mul]; exact hvstar_norm j) hs
    rw [smul_smul, real_inner_smul_left] at hrel; simpa [u', act, mul_assoc] using hrel
  let LHS := (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), altSign M j *
    ∑ i : Fin n, y i * β i * relu ⟪u' j, x i⟫_ℝ
  have hLHS_ge : (∑ i : Fin n, y i * β i * randFeatInitTerm ω (x i)) +
      (∑ j : Fin (2 * M), (r / (2 * (M : ℝ))) * ∑ i : Fin n, y i * β i * act (vstar j) i j) -
      (∑ i : Fin n, β i * ((2 * r / (M : ℝ)) * band i)) ≤ LHS := by
    have hpt_avg (i : Fin n) : y i * β i * randFeatInitTerm ω (x i) +
        (r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), y i * β i * act (vstar j) i j -
        β i * ((2 * r / (M : ℝ)) * band i) ≤
        (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), y i * β i * altSign M j * relu ⟪u' j, x i⟫_ℝ := by
      have h_scale := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm_pt i j)
        (mul_nonneg (by positivity : 0 ≤ 1 / (2 * (M : ℝ))) (hβ i).1)
      simp_rw [mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add] at h_scale
      have hA : (1 / (2 * (M : ℝ)) * β i) * ∑ j : Fin (2 * M), y i * altSign M j *
          relu ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ =
          y i * β i * randFeatInitTerm ω (x i) := by
        rw [randFeatInitTerm_def]; simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hB : (1 / (2 * (M : ℝ)) * β i) * ∑ j : Fin (2 * M), y i * altSign M j *
          (r * altSign M j * act (vstar j) i j) =
          (r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), y i * β i * act (vstar j) i j := by
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsq := altSign_sq (M := M) j
        calc (1 / (2 * (M : ℝ)) * β i) * _ = (r / (2 * (M : ℝ))) * (altSign M j * altSign M j) *
              (y i * β i * act (vstar j) i j) := by ring
          _ = _ := by rw [hsq, mul_one]
      have hC : (1 / (2 * (M : ℝ)) * β i) * ∑ j : Fin (2 * M),
          (if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 2 * r else 0) ≤
          β i * ((2 * r / (M : ℝ)) * band i) := by
        have hcard : (∑ j : Fin (2 * M),
            if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 2 * r else 0) =
            (2 * r) * band i := by
          rw [show (∑ j : Fin (2 * M),
                if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then 2 * r else 0) =
              ∑ j : Fin (2 * M), (2 * r) *
                if |⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ| < r then (1 : ℝ) else 0
            from Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring,
            ← Finset.mul_sum, Finset.sum_boole]
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
        rw [hcard, show 1 / (2 * (M : ℝ)) * β i * ((2 * r) * band i) =
          β i * ((r / (M : ℝ)) * band i) by field_simp]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg M)) (Nat.cast_nonneg _))
          (hβ i).1
      have hD : (1 / (2 * (M : ℝ)) * β i) * ∑ j : Fin (2 * M),
            y i * altSign M j * relu ⟪u' j, x i⟫_ℝ =
          (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
            y i * β i * altSign M j * relu ⟪u' j, x i⟫_ℝ := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt_avg i
    have hswap1 : (∑ i : Fin n, (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
        y i * β i * altSign M j * relu ⟪u' j, x i⟫_ℝ) = LHS := by
      dsimp [LHS]; rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hswap2 : (∑ i : Fin n, (r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), y i * β i *
        act (vstar j) i j) = ∑ j : Fin (2 * M), (r / (2 * (M : ℝ))) * ∑ i : Fin n, y i * β i *
        act (vstar j) i j := by simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap1, hswap2] at hsum_i; exact hsum_i
  have hvbar_opt : r * (gamma / 2) * (∑ i : Fin n, β i) - (3 / 2 : ℝ) * r * E_bad ≤
      ∑ j : Fin (2 * M), (r / (2 * (M : ℝ))) * ∑ i : Fin n, y i * β i * act (vstar j) i j := by
    have hpt_emp : ∀ i, r * (gamma / 2) * β i -
        (3 / 2 : ℝ) * r * (if gamma ≤ telgarskySphereScore vbar (x i) (y i) then (0 : ℝ) else 1) ≤
        y i * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x i⟫_ℝ else 0) :=
      fun i ↦ by
        rw [show y i * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
              if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x i⟫_ℝ else 0) =
            r * (β i * telgarskyEmpScore vbar ω (x i) (y i)) by rw [telgarskyEmpScore_def]; ring]
        by_cases hg : gamma ≤ telgarskySphereScore vbar (x i) (y i)
        · simp only [hg, ↓reduceIte, mul_zero, sub_zero]
          have hemp : gamma / 2 ≤ telgarskyEmpScore vbar ω (x i) (y i) := by
            linarith [(abs_le.mp (h2 i)).1]
          rw [mul_assoc, mul_comm (gamma / 2) (β i)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hemp (hβ i).1) hr.le
        · simp only [hg, ↓reduceIte, mul_one]
          have hbdd := telgarskyEmpScore_ge_neg_one hM vbar hvbar_norm ω (hx i) (hy i)
          have h1 : (gamma / 2) * β i - (3 / 2 : ℝ) ≤ -β i := by
            nlinarith [(hβ i).1, (hβ i).2]
          have h2' : -β i ≤ β i * telgarskyEmpScore vbar ω (x i) (y i) := by
            nlinarith [(hβ i).1]
          nlinarith [hr]
    have hsum_emp : r * (gamma / 2) * (∑ i : Fin n, β i) - (3 / 2 : ℝ) * r * E_bad ≤
        ∑ i : Fin n, y i * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x i⟫_ℝ else 0) := by
      have hsum_l := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt_emp i
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_l
      have hbad_le : (3 / 2 : ℝ) * r *
          (∑ i : Fin n, if gamma ≤ telgarskySphereScore vbar (x i) (y i) then (0 : ℝ) else 1) ≤
          (3 / 2 : ℝ) * r * E_bad := mul_le_mul_of_nonneg_left hE_bad (by positivity)
      linarith
    refine hsum_emp.trans ?_
    rw [show (∑ i : Fin n, y i * β i * ((r / (2 * (M : ℝ))) * ∑ j : Fin (2 * M),
          if 0 ≤ ⟪x i, (ω j : EuclideanSpace ℝ (Fin d))⟫_ℝ then ⟪vbar (ω j), x i⟫_ℝ else 0)) =
        ∑ j : Fin (2 * M), (r / (2 * (M : ℝ))) * ∑ i : Fin n, y i * β i * act (vbar (ω j)) i j by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        dsimp [act]; rw [real_inner_comm (x i) (ω j : EuclideanSpace ℝ (Fin d))]; ring]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hid (v : EuclideanSpace ℝ (Fin d)) : ∑ i : Fin n, y i * β i * act v i j =
        ⟪v, ∑ i : Fin n, (y i * β i *
          (if 0 ≤ ⟪(ω j : EuclideanSpace ℝ (Fin d)), x i⟫_ℝ then 1 else 0)) • x i⟫_ℝ := by
      rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp [act]; rw [real_inner_smul_right]; split_ifs <;> ring
    rw [hid (vbar (ω j)), hid (vstar j)]
    exact inner_fastOptDirection_ge β x y (ω j) (hvbar_norm (ω j))
  have h1_sum : -(t * (∑ i : Fin n, β i)) ≤ ∑ i : Fin n, y i * β i * randFeatInitTerm ω (x i) := by
    refine neg_le_of_abs_le ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    rw [Finset.mul_sum]; simp_rw [mul_comm t]
    exact Finset.sum_le_sum fun i _ ↦ by
      have hy1 : |y i| = 1 := by rcases hy i with h | h <;> simp [h]
      rw [abs_mul, abs_mul, hy1, one_mul, abs_of_nonneg (hβ i).1]
      exact mul_le_mul_of_nonneg_left (h1 i) (hβ i).1
  have h3_sum : ∑ i : Fin n, β i * ((2 * r / (M : ℝ)) * band i) ≤
      4 * r * (r * (d : ℝ) + t) * (∑ i : Fin n, β i) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
      (mul_le_mul_of_nonneg_left (h3 i) (hβ i).1).trans_eq (mul_comm _ _)
  have h_arith : r * gamma / 16 ≤ -t + r * (gamma / 2) - 4 * r * (r * (d : ℝ) + t) := by
    have h16 : 16 * r * (d : ℝ) ≤ gamma := by linarith [(lt_div_iff₀ hd_pos).mp hr_lt]
    have h4r2d : 4 * r ^ 2 * (d : ℝ) ≤ (1 / 4 : ℝ) * (r * gamma) := by nlinarith [hr.le]
    have h4rt : 4 * r * t ≤ (1 / 32 : ℝ) * (r * gamma) := by
      calc 4 * r * t = (r / 2) * (r * gamma) := by dsimp [t]; ring
        _ ≤ ((1 / 16 : ℝ) / 2) * (r * gamma) := by gcongr
        _ = (1 / 32 : ℝ) * (r * gamma) := by ring
    calc r * gamma / 16
        ≤ -(r * gamma / 8) + r * gamma / 2 -
            ((1 / 4 : ℝ) * (r * gamma) + (1 / 32 : ℝ) * (r * gamma)) := by
          have : 0 ≤ r * gamma := by positivity
          linarith
      _ ≤ -(r * gamma / 8) + r * gamma / 2 - (4 * r ^ 2 * (d : ℝ) + 4 * r * t) := by gcongr
      _ = -t + r * (gamma / 2) - 4 * r * (r * (d : ℝ) + t) := by dsimp [t]; ring
  have hLHS_margin : (r * gamma / 16) * (∑ i : Fin n, β i) - (3 / 2 : ℝ) * r * E_bad ≤ LHS := by
    have : 0 ≤ ∑ i : Fin n, β i := Finset.sum_nonneg fun i _ ↦ (hβ i).1
    linarith [mul_le_mul_of_nonneg_right h_arith this]
  have havg_abs : (r * gamma / 16) * (∑ i : Fin n, β i) - (3 / 2 : ℝ) * r * E_bad ≤
      (1 / (2 * (M : ℝ))) * ∑ j : Fin (2 * M), |∑ i : Fin n, y i * β i * relu ⟪u' j, x i⟫_ℝ| := by
    refine hLHS_margin.trans ?_; dsimp [LHS]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← mul_assoc]
    calc (1 / (2 * (M : ℝ))) * altSign M j * _
        ≤ |(1 / (2 * (M : ℝ))) * altSign M j * _| := le_abs_self _
      _ = (1 / (2 * (M : ℝ))) * _ := by
          rw [abs_mul, abs_mul, abs_altSign, mul_one, abs_of_nonneg (by positivity)]
  have hex_j : ∃ j : Fin (2 * M),
      (r * gamma / 16) * (∑ i : Fin n, β i) - (3 / 2 : ℝ) * r * E_bad ≤
        |∑ i : Fin n, y i * β i * relu ⟪u' j, x i⟫_ℝ| := by
    by_contra hnone; push Not at hnone
    have : Nonempty (Fin (2 * M)) := ⟨⟨0, by omega⟩⟩
    have hlt_j := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hnone j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_j
    have hsc := mul_lt_mul_of_pos_left hlt_j (by positivity : 0 < 1 / (2 * (M : ℝ)))
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have heq : (1 / (2 * (M : ℝ))) * ((↑(2 * M) : ℝ) *
        ((r * gamma / 16) * (∑ i : Fin n, β i) - (3 / 2 : ℝ) * r * E_bad)) =
        (r * gamma / 16) * (∑ i : Fin n, β i) - (3 / 2 : ℝ) * r * E_bad := by
      push_cast; field_simp
    linarith [heq]
  rcases hex_j with ⟨j, hj⟩
  refine ⟨j, by linarith, ?_⟩
  let w := u' j
  have hpert_norm : ‖(r * altSign M j) • vstar j‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hr.le, abs_altSign, mul_one]
    exact mul_le_of_le_one_right hr.le (hvstar_norm j)
  have hω_norm : ‖(ω j : EuclideanSpace ℝ (Fin d))‖ = 1 := mem_sphere_zero_iff_norm.mp (ω j).2
  have hw_le : ‖w‖ ≤ 17 / 16 :=
    (norm_add_le _ _).trans (by linarith [hω_norm, hpert_norm, hr_bound])
  have hw_pos : 0 < ‖w‖ := by
    have hsub := norm_sub_le w ((r * altSign M j) • vstar j)
    dsimp [w, u'] at hsub; rw [add_sub_cancel_right] at hsub
    linarith [hω_norm, hpert_norm, hr_bound]
  have hdir_eq : fastOptUnitDir M r β x y ω j = ‖w‖⁻¹ • w := by
    rw [fastOptUnitDir_def]; dsimp only; split_ifs with h0
    · exact absurd h0 (norm_ne_zero_iff.mp hw_pos.ne')
    · rfl
  have hscale : |∑ i : Fin n, y i * β i * relu ⟪fastOptUnitDir M r β x y ω j, x i⟫_ℝ| =
      ‖w‖⁻¹ * |∑ i : Fin n, y i * β i * relu ⟪w, x i⟫_ℝ| := by
    have hsum : (∑ i : Fin n, y i * β i * relu ⟪fastOptUnitDir M r β x y ω j, x i⟫_ℝ) =
        ‖w‖⁻¹ * ∑ i : Fin n, y i * β i * relu ⟪w, x i⟫_ℝ := by
      rw [hdir_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, relu_mul_nonneg (inv_nonneg.mpr hw_pos.le)]; ring
    rw [hsum, abs_mul, abs_of_nonneg (inv_nonneg.mpr hw_pos.le)]
  rw [hscale]
  have hinv_le : (16 / 17 : ℝ) ≤ ‖w‖⁻¹ := by
    have := inv_anti₀ hw_pos hw_le; norm_num at this; exact this
  have hmul_16_17 := mul_le_mul_of_nonneg_left hj (by norm_num : (0 : ℝ) ≤ 16 / 17)
  have hnorm_rhs : (16 / 17 : ℝ) * |∑ i : Fin n, y i * β i * relu ⟪w, x i⟫_ℝ| ≤
      ‖w‖⁻¹ * |∑ i : Fin n, y i * β i * relu ⟪w, x i⟫_ℝ| :=
    mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
  linarith

/-! ### 3. Probabilistic `algo::opt` Guarantees (`lemma::algo-performance`) -/

private lemma exp_log_div_le {n : ℕ} {c delta x : ℝ} (hn : 0 < n) (hc : 0 < c)
    (hdelta : 0 < delta) (hx : Real.log (2 * c * (n : ℝ) / delta) ≤ x) :
    2 * (n : ℝ) * Real.exp (-x) ≤ delta / c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have harg : 0 < 2 * c * (n : ℝ) / delta := by positivity
  calc 2 * (n : ℝ) * Real.exp (-x)
      ≤ 2 * (n : ℝ) * Real.exp (-Real.log (2 * c * (n : ℝ) / delta)) := by gcongr
    _ = 2 * (n : ℝ) * (delta / (2 * c * (n : ℝ))) := by
        rw [Real.exp_neg, Real.exp_log harg, inv_div]
    _ = delta / c := by field_simp

private lemma exists_measurable_algo_opt_of_sample_event {d n M : ℕ} [NeZero d] (hn : 0 < n)
    (hM : 0 < M) {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px] {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure Pdata]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    (vbar : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → EuclideanSpace ℝ (Fin d))
    (hvbar_meas : Measurable vbar) (hvbar_norm : ∀ u, ‖vbar u‖ ≤ 1)
    {gamma delta r E_bad : ℝ} (hgam_pos : 0 < gamma) (hgam_le1 : gamma ≤ 1)
    (hdelta : 0 < delta) (hr : 0 < r) (hr_lt : r < gamma / (16 * (d : ℝ)))
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    (hM_cond1 : 4 * Real.log (12 * (n : ℝ) / delta) / gamma ^ 2 ≤ (M : ℝ))
    (hM_cond2 : 16 * Real.log (6 * (n : ℝ) / delta) / (r ^ 2 * gamma ^ 2) ≤ (M : ℝ))
    (A_pi : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)) (hAx_meas : MeasurableSet A_pi)
    (hAx_prob : 1 - delta / 6 ≤ (Measure.pi fun _ : Fin n ↦ Pdata).real A_pi)
    (hAx_spec : ∀ z ∈ A_pi, (∀ i, ‖(z i).1‖ = 1 ∧ ((z i).2 = 1 ∨ (z i).2 = -1)) ∧
      (∑ i : Fin n, if gamma ≤ telgarskySphereScore vbar (z i).1 (z i).2 then (0 : ℝ) else 1) ≤
        E_bad) :
    ∃ E_opt : Set (Ωx × Ωω), MeasurableSet E_opt ∧ 1 - delta ≤ (Px.prod Pω).real E_opt ∧
      ∀ p ∈ E_opt, (∀ i, ‖X i p.1‖ = 1 ∧ (Y i p.1 = 1 ∨ Y i p.1 = -1)) ∧
        ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) → ∃ j : Fin (2 * M),
          (r * gamma / 16) * (∑ i : Fin n, β i) ≤ (3 / 2 : ℝ) * r * E_bad +
            |∑ i : Fin n, Y i p.1 * β i * relu ⟪(ω j p.2 : EuclideanSpace ℝ (Fin d)) +
              (r * altSign M j) • fastOptDirection β (fun i ↦ X i p.1) (fun i ↦ Y i p.1)
                (ω j p.2), X i p.1⟫_ℝ| ∧
          (r * gamma / 17) * (∑ i : Fin n, β i) ≤ (24 / 17 : ℝ) * r * E_bad +
            |∑ i : Fin n, Y i p.1 * β i * relu ⟪fastOptUnitDir M r β (fun i ↦ X i p.1)
              (fun i ↦ Y i p.1) (fun k ↦ ω k p.2) j, X i p.1⟫_ℝ| := by
  by_cases hdelta1 : 1 < delta
  · exact ⟨∅, MeasurableSet.empty, (by linarith : 1 - delta ≤ 0).trans (by simp),
      fun _ h ↦ False.elim h⟩
  have hdelta_le1 : delta ≤ 1 := le_of_not_gt hdelta1
  let Z : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ := fun ξ i ↦ (X i ξ, Y i ξ)
  have hZ_meas : ∀ i, AEMeasurable (fun ξ ↦ Z ξ i) Px := fun i ↦ (hXY_law i).aemeasurable
  let Z' : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun ξ i ↦ (hZ_meas i).mk (fun ξ' ↦ Z ξ' i) ξ
  have hZ'_meas : Measurable Z' := measurable_pi_iff.mpr fun i ↦ (hZ_meas i).measurable_mk
  have hZ'_ae : ∀ᵐ ξ ∂Px, Z' ξ = Z ξ :=
    (ae_all_iff.mpr fun i ↦ (hZ_meas i).ae_eq_mk.symm).mono fun _ h ↦ funext h
  have hZ'_map : Px.map Z' = Measure.pi fun _ : Fin n ↦ Pdata := by
    rw [Measure.map_congr hZ'_ae, hXY_indep.map_fun_eq_pi_map hZ_meas]
    congr 1; funext i; exact (hXY_law i).map_eq
  let ω' : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    fun j ↦ (hω_law j).aemeasurable.mk (ω j)
  have hω'_meas : ∀ j, Measurable (ω' j) := fun j ↦ (hω_law j).aemeasurable.measurable_mk
  have hω'_ae : ∀ᵐ η ∂Pω, ∀ j, ω' j η = ω j η :=
    ae_all_iff.mpr fun j ↦ (hω_law j).aemeasurable.ae_eq_mk.symm
  let t : ℝ := r * gamma / 8
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let Q := (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) × Ωω
  let E_pi : Set Q := {q | q.1 ∈ A_pi ∧
    (∀ i, |randFeatInitTerm (fun j ↦ ω' j q.2) (q.1 i).1| ≤ t) ∧
    (∀ i, |telgarskyEmpScore vbar (fun j ↦ ω' j q.2) (q.1 i).1 (q.1 i).2 -
      telgarskySphereScore vbar (q.1 i).1 (q.1 i).2| ≤ gamma / 2) ∧
    (∀ i, (2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
      |⟪(ω' j q.2 : EuclideanSpace ℝ (Fin d)), (q.1 i).1⟫_ℝ| < r).card : ℝ) ≤
      4 * r * (r * (d : ℝ) + t))}
  have hx_m (i : Fin n) : Measurable (fun q : Q ↦ (q.1 i).1) :=
    measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)
  have hy_m (i : Fin n) : Measurable (fun q : Q ↦ (q.1 i).2) :=
    measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)
  have hw_m (j : Fin (2 * M)) : Measurable (fun q : Q ↦ ω' j q.2) :=
    (hω'_meas j).comp measurable_snd
  have hEpi_meas : MeasurableSet E_pi := by
    have hm1 (i : Fin n) :
        Measurable (fun q : Q ↦ randFeatInitTerm (fun j ↦ ω' j q.2) (q.1 i).1) := by
      simp_rw [randFeatInitTerm_def]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (((measurable_subtype_coe.comp (hw_m j)).inner (hx_m i)).max
          measurable_const))
    have hm2 (i : Fin n) : Measurable (fun q : Q ↦
        telgarskyEmpScore vbar (fun j ↦ ω' j q.2) (q.1 i).1 (q.1 i).2) := by
      simp_rw [telgarskyEmpScore_def]
      exact ((hy_m i).div_const _).mul (Finset.measurable_sum Finset.univ fun j _ ↦
        Measurable.ite (measurableSet_le measurable_const ((hx_m i).inner
          (measurable_subtype_coe.comp (hw_m j))))
          ((hvbar_meas.comp (hw_m j)).inner (hx_m i)) measurable_const)
    have hm3 (i : Fin n) : Measurable (fun q : Q ↦
        (2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω' j q.2 : EuclideanSpace ℝ (Fin d)), (q.1 i).1⟫_ℝ| < r).card : ℝ)) := by
      simp_rw [← Finset.sum_boole]
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
        (measurableSet_lt (continuous_abs.measurable.comp ((measurable_subtype_coe.comp
          (hw_m j)).inner (hx_m i))) measurable_const) measurable_const measurable_const)
    have h1 : MeasurableSet {q : Q | ∀ i, |randFeatInitTerm (fun j ↦ ω' j q.2) (q.1 i).1| ≤ t} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le (continuous_abs.measurable.comp (hm1 i)) measurable_const
    have h2 : MeasurableSet {q : Q | ∀ i, |telgarskyEmpScore vbar (fun j ↦ ω' j q.2)
        (q.1 i).1 (q.1 i).2 - telgarskySphereScore vbar (q.1 i).1 (q.1 i).2| ≤ gamma / 2} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le (continuous_abs.measurable.comp
        ((hm2 i).sub ((measurable_telgarskySphereScore hvbar_meas).comp
          ((measurable_pi_apply i).comp measurable_fst)))) measurable_const
    have h3 : MeasurableSet {q : Q | ∀ i, (2 * r / (M : ℝ)) * ((Finset.univ.filter
        fun j : Fin (2 * M) ↦ |⟪(ω' j q.2 : EuclideanSpace ℝ (Fin d)), (q.1 i).1⟫_ℝ| < r).card :
        ℝ) ≤ 4 * r * (r * (d : ℝ) + t)} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le (hm3 i) measurable_const
    have heq : E_pi = (Prod.fst ⁻¹' A_pi) ∩ ({q : Q | ∀ i,
        |randFeatInitTerm (fun j ↦ ω' j q.2) (q.1 i).1| ≤ t} ∩ ({q : Q | ∀ i,
        |telgarskyEmpScore vbar (fun j ↦ ω' j q.2) (q.1 i).1 (q.1 i).2 -
          telgarskySphereScore vbar (q.1 i).1 (q.1 i).2| ≤ gamma / 2} ∩ {q : Q | ∀ i,
        (2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
          |⟪(ω' j q.2 : EuclideanSpace ℝ (Fin d)), (q.1 i).1⟫_ℝ| < r).card : ℝ) ≤
        4 * r * (r * (d : ℝ) + t)})) := by ext q; simp [E_pi]
    rw [heq]; exact (hAx_meas.preimage measurable_fst).inter (h1.inter (h2.inter h3))
  have hslice : ∀ z ∈ A_pi, 1 - 5 / 6 * delta ≤ Pω.real (Prod.mk z ⁻¹' E_pi) := fun z hz ↦ by
    obtain ⟨hz_good, _⟩ := hAx_spec z hz
    have hzx : ∀ i, ‖(z i).1‖ = 1 := fun i ↦ (hz_good i).1
    have hzx1 : ∀ i, ‖(z i).1‖ ≤ 1 := fun i ↦ (hzx i).le
    have hzy : ∀ i, (z i).2 = 1 ∨ (z i).2 = -1 := fun i ↦ (hz_good i).2
    have h_exp_t : 2 * (n : ℝ) * Real.exp (-4 * (M : ℝ) * t ^ 2) ≤ delta / 3 := by
      have hexp := exp_log_div_le (c := 3) (x := 4 * (M : ℝ) * t ^ 2) hn (by norm_num) hdelta (by
        have h1 := (div_le_iff₀ (by positivity : 0 < r ^ 2 * gamma ^ 2)).mp hM_cond2
        have h2 : 4 * (M : ℝ) * t ^ 2 = (M : ℝ) * (r ^ 2 * gamma ^ 2) / 16 := by dsimp [t]; ring
        have h3 : 2 * (3 : ℝ) * (n : ℝ) / delta = 6 * (n : ℝ) / delta := by ring
        rw [h3]; linarith)
      rwa [show -(4 * (M : ℝ) * t ^ 2) = -4 * (M : ℝ) * t ^ 2 by ring] at hexp
    have h_exp_M : 2 * (n : ℝ) * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) ≤ delta / 6 := by
      have hexp := exp_log_div_le (c := 6) (x := (M : ℝ) * gamma ^ 2 / 4) hn (by norm_num) hdelta
        (by
          have h1 := (div_le_iff₀ (sq_pos_of_pos hgam_pos)).mp hM_cond1
          have h3 : 2 * (6 : ℝ) * (n : ℝ) / delta = 12 * (n : ℝ) / delta := by ring
          rw [h3]; linarith)
      rwa [show -((M : ℝ) * gamma ^ 2 / 4) = -((M : ℝ) * gamma ^ 2) / 4 by ring] at hexp
    let S1 : Set Ωω := {η | ∀ i, |randFeatInitTerm (fun j ↦ ω' j η) (z i).1| ≤ t}
    let S2 : Set Ωω := {η | ∀ i, |telgarskyEmpScore vbar (fun j ↦ ω' j η) (z i).1 (z i).2 -
      telgarskySphereScore vbar (z i).1 (z i).2| ≤ gamma / 2}
    let S3 : Set Ωω := {η | ∀ i, (2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
      |⟪(ω' j η : EuclideanSpace ℝ (Fin d)), (z i).1⟫_ℝ| < r).card : ℝ) ≤
      4 * r * (r * (d : ℝ) + t)}
    have hS1c : Pω.real S1ᶜ ≤ delta / 3 := by
      have hc1 := claim_concen_1 hM ω hω_indep hω_law hzx1 hzy ht
      have hsub : {η | ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
          |∑ i : Fin n, (z i).2 * β i * randFeatInitTerm (fun j ↦ ω j η) (z i).1| ≤
            t * ∑ i : Fin n, β i} ≤ᵐ[Pω] S1 := by
        filter_upwards [hω'_ae] with η hη hmem i
        have hb := hmem (fun k ↦ if k = i then 1 else 0) fun k ↦ by split_ifs <;> norm_num
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_one, mul_ite, mul_zero]
          at hb
        have hy1 : |(z i).2| = 1 := by rcases hzy i with h | h <;> simp [h]
        have hfun : (fun j ↦ ω' j η) = fun j ↦ ω j η := funext hη
        simpa [hfun, abs_mul, hy1] using hb
      have hS1_ge : 1 - delta / 3 ≤ Pω.real S1 :=
        (by linarith : 1 - delta / 3 ≤ _).trans (hc1.trans (ENNReal.toReal_mono
          (measure_ne_top _ _) (measure_mono_ae hsub)))
      have hmS1 (i : Fin n) :
          Measurable (fun η : Ωω ↦ randFeatInitTerm (fun j ↦ ω' j η) (z i).1) := by
        simp_rw [randFeatInitTerm_def]
        exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (((measurable_subtype_coe.comp (hω'_meas j)).inner
            measurable_const).max measurable_const))
      have hS1_m : MeasurableSet S1 := by
        change MeasurableSet {η | ∀ i, |randFeatInitTerm (fun j ↦ ω' j η) (z i).1| ≤ t}
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦
          measurableSet_le (continuous_abs.measurable.comp (hmS1 i)) measurable_const
      rw [measureReal_compl hS1_m, probReal_univ] at *; linarith
    have hS2c : Pω.real S2ᶜ ≤ delta / 6 := by
      have hsub : S2ᶜ ⊆ ⋃ i : Fin n, {η | gamma / 2 < |telgarskyEmpScore vbar (fun j ↦ ω' j η)
          (z i).1 (z i).2 - telgarskySphereScore vbar (z i).1 (z i).2|} := by
        intro η hη; simp only [S2, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hη
        exact Set.mem_iUnion.mpr hη
      have hbad : ∀ i, Pω.real {η | gamma / 2 < |telgarskyEmpScore vbar (fun j ↦ ω' j η)
          (z i).1 (z i).2 - telgarskySphereScore vbar (z i).1 (z i).2|} ≤
          2 * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) := fun i ↦ by
        have hae : {η | gamma / 2 < |telgarskyEmpScore vbar (fun j ↦ ω' j η) (z i).1 (z i).2 -
            telgarskySphereScore vbar (z i).1 (z i).2|} ≤ᵐ[Pω] {η | gamma / 2 ≤
            |telgarskyEmpScore vbar (fun j ↦ ω j η) (z i).1 (z i).2 -
              telgarskySphereScore vbar (z i).1 (z i).2|} := by
          filter_upwards [hω'_ae] with η hη hmem
          have hfun : (fun j ↦ ω' j η) = fun j ↦ ω j η := funext hη
          change gamma / 2 ≤ |telgarskyEmpScore vbar (fun j ↦ ω j η) (z i).1 (z i).2 -
            telgarskySphereScore vbar (z i).1 (z i).2|
          rw [← hfun]
          exact le_of_lt hmem
        exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae)).trans
          (telgarskyEmpScore_concentration hM ω hω_indep hω_law vbar hvbar_meas hvbar_norm
            (hzx1 i) (hzy i) hgam_pos.le)
      calc Pω.real S2ᶜ
          ≤ Pω.real (⋃ i : Fin n, {η | gamma / 2 < |telgarskyEmpScore vbar (fun j ↦ ω' j η)
              (z i).1 (z i).2 - telgarskySphereScore vbar (z i).1 (z i).2|}) :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ ≤ ∑ i : Fin n, Pω.real {η | gamma / 2 < |telgarskyEmpScore vbar (fun j ↦ ω' j η)
              (z i).1 (z i).2 - telgarskySphereScore vbar (z i).1 (z i).2|} :=
            measureReal_iUnion_fintype_le _
        _ ≤ ∑ _ : Fin n, 2 * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) :=
            Finset.sum_le_sum fun i _ ↦ hbad i
        _ = 2 * (n : ℝ) * Real.exp (-((M : ℝ) * gamma ^ 2) / 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ delta / 6 := h_exp_M
    have hS3c : Pω.real S3ᶜ ≤ delta / 3 := by
      have hc3 := claim_concen_3_repaired hM ω hω_indep hω_law hzx hr.le ht
      have hsub : {η | ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) →
          ∑ i : Fin n, β i * ((2 * r / (M : ℝ)) * ((Finset.univ.filter fun j : Fin (2 * M) ↦
            |⟪(ω j η : EuclideanSpace ℝ (Fin d)), (z i).1⟫_ℝ| < r).card : ℝ)) ≤
            4 * r * (r * (d : ℝ) + t) * ∑ i : Fin n, β i} ≤ᵐ[Pω] S3 := by
        filter_upwards [hω'_ae] with η hη hmem i
        have hb := hmem (fun k ↦ if k = i then 1 else 0) fun k ↦ by split_ifs <;> norm_num
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hb
        simpa [hη] using hb
      have hS3_ge : 1 - delta / 3 ≤ Pω.real S3 :=
        (by linarith : 1 - delta / 3 ≤ _).trans (hc3.trans (ENNReal.toReal_mono
          (measure_ne_top _ _) (measure_mono_ae hsub)))
      have hS3_m : MeasurableSet S3 := by
        change MeasurableSet {η | ∀ i, (2 * r / (M : ℝ)) * ((Finset.univ.filter
          fun j : Fin (2 * M) ↦ |⟪(ω' j η : EuclideanSpace ℝ (Fin d)), (z i).1⟫_ℝ| < r).card : ℝ) ≤
          4 * r * (r * (d : ℝ) + t)}
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun i ↦ by
          have hm : Measurable (fun η ↦ (2 * r / (M : ℝ)) * ((Finset.univ.filter
              fun j : Fin (2 * M) ↦
                |⟪(ω' j η : EuclideanSpace ℝ (Fin d)), (z i).1⟫_ℝ| < r).card : ℝ)) := by
            simp_rw [← Finset.sum_boole]
            exact measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
              Measurable.ite (measurableSet_lt (continuous_abs.measurable.comp
                ((measurable_subtype_coe.comp (hω'_meas j)).inner measurable_const))
                measurable_const) measurable_const measurable_const)
          exact measurableSet_le hm measurable_const
      rw [measureReal_compl hS3_m, probReal_univ] at *; linarith
    have hpre : Prod.mk z ⁻¹' E_pi = S1 ∩ (S2 ∩ S3) := by
      ext η; dsimp only [Q, E_pi, S1, S2, S3]; simp [hz]
    have hm123 : MeasurableSet (S1 ∩ (S2 ∩ S3)) := by
      have hm := hEpi_meas.preimage ((measurable_const (a := z)).prodMk measurable_id)
      simpa [hpre] using hm
    have hcompl : Pω.real (S1 ∩ (S2 ∩ S3))ᶜ ≤ 5 / 6 * delta := by
      rw [Set.compl_inter, Set.compl_inter]
      calc Pω.real (S1ᶜ ∪ (S2ᶜ ∪ S3ᶜ))
          ≤ Pω.real S1ᶜ + Pω.real (S2ᶜ ∪ S3ᶜ) := measureReal_union_le _ _
        _ ≤ Pω.real S1ᶜ + (Pω.real S2ᶜ + Pω.real S3ᶜ) :=
            add_le_add le_rfl (measureReal_union_le _ _)
        _ ≤ delta / 3 + (delta / 6 + delta / 3) := add_le_add hS1c (add_le_add hS2c hS3c)
        _ = 5 / 6 * delta := by ring
    rw [measureReal_compl hm123, probReal_univ] at hcompl
    rw [hpre]
    linarith
  let Pn := Measure.pi fun _ : Fin n ↦ Pdata
  have hEpi_prob : 1 - delta ≤ (Pn.prod Pω).real E_pi := by
    have hprod_eq : (Pn.prod Pω) E_pi = ∫⁻ z, Pω (Prod.mk z ⁻¹' E_pi) ∂Pn :=
      Measure.prod_apply hEpi_meas
    have h_enn : ENNReal.ofReal (1 - delta) ≤ (Pn.prod Pω) E_pi := by
      have hnn : 0 ≤ 1 - 5 / 6 * delta := by linarith
      calc ENNReal.ofReal (1 - delta)
          ≤ ENNReal.ofReal ((1 - 5 / 6 * delta) * (1 - delta / 6)) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg delta])
        _ = ENNReal.ofReal (1 - 5 / 6 * delta) * ENNReal.ofReal (1 - delta / 6) :=
            ENNReal.ofReal_mul hnn
        _ ≤ ENNReal.ofReal (1 - 5 / 6 * delta) * Pn A_pi := by
            gcongr; rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal hAx_prob
        _ = ∫⁻ z in A_pi, ENNReal.ofReal (1 - 5 / 6 * delta) ∂Pn := by rw [setLIntegral_const]
        _ ≤ ∫⁻ z in A_pi, Pω (Prod.mk z ⁻¹' E_pi) ∂Pn := setLIntegral_mono' hAx_meas fun z hz ↦ by
            rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (hslice z hz)
        _ ≤ ∫⁻ z, Pω (Prod.mk z ⁻¹' E_pi) ∂Pn := setLIntegral_le_lintegral _ _
        _ = (Pn.prod Pω) E_pi := hprod_eq.symm
    rw [measureReal_def]
    exact (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (measure_ne_top _ _)).mpr h_enn |>.trans'
      (by rw [ENNReal.toReal_ofReal (by linarith)])
  obtain ⟨S_x, hBx, hSx_m, hSx_0⟩ := exists_measurable_superset_of_null (ae_iff.mp hZ'_ae)
  obtain ⟨S_ω, hBω, hSω_m, hSω_0⟩ := exists_measurable_superset_of_null (ae_iff.mp hω'_ae)
  let Φ : Ωx × Ωω → Q := fun p ↦ (Z' p.1, p.2)
  have hΦ_m : Measurable Φ := hZ'_meas.prodMap measurable_id
  let E_opt : Set (Ωx × Ωω) := (Φ ⁻¹' E_pi) ∩ (S_xᶜ ×ˢ S_ωᶜ)
  have hEopt_m : MeasurableSet E_opt :=
    (hEpi_meas.preimage hΦ_m).inter (hSx_m.compl.prod hSω_m.compl)
  have hmap_prod : (Px.prod Pω).map Φ = Pn.prod Pω := by
    have : Φ = Prod.map Z' id := rfl
    rw [this, ← Measure.map_prod_map Px Pω hZ'_meas measurable_id, hZ'_map, Measure.map_id]
  have hpull : (Px.prod Pω).real (Φ ⁻¹' E_pi) = (Pn.prod Pω).real E_pi := by
    rw [← map_measureReal_apply hΦ_m hEpi_meas, hmap_prod]
  have hnull_compl : (Px.prod Pω) (S_xᶜ ×ˢ S_ωᶜ)ᶜ = 0 := by
    rw [Set.compl_prod_eq_union, compl_compl, compl_compl]
    have hle : (Px.prod Pω) (S_x ×ˢ Set.univ ∪ Set.univ ×ˢ S_ω) ≤
        (Px.prod Pω) (S_x ×ˢ Set.univ) + (Px.prod Pω) (Set.univ ×ˢ S_ω) := measure_union_le _ _
    have h1 : (Px.prod Pω) (S_x ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod, hSx_0, zero_mul]
    have h2 : (Px.prod Pω) (Set.univ ×ˢ S_ω) = 0 := by
      rw [Measure.prod_prod, hSω_0, mul_zero]
    exact le_antisymm (hle.trans (by rw [h1, h2, add_zero])) bot_le
  have hEopt_prob : 1 - delta ≤ (Px.prod Pω).real E_opt := by
    have hsub_ae : Φ ⁻¹' E_pi ≤ᵐ[Px.prod Pω] E_opt := by
      have hae : ∀ᵐ p ∂(Px.prod Pω), p ∈ S_xᶜ ×ˢ S_ωᶜ := by
        rw [ae_iff]; convert hnull_compl using 2
      exact hae.mono fun p hp hpi ↦ ⟨hpi, hp⟩
    exact hEpi_prob.trans (hpull.symm.le.trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)))
  refine ⟨E_opt, hEopt_m, hEopt_prob, fun p ⟨hp_pi, hp_sx, hp_sω⟩ ↦ ?_⟩
  have hZx : Z' p.1 = Z p.1 := by by_contra hbad; exact hp_sx (hBx hbad)
  have hωx : ∀ j, ω' j p.2 = ω j p.2 := by by_contra hbad; exact hp_sω (hBω hbad)
  have hzA : Z p.1 ∈ A_pi := by simpa [Φ, hZx] using hp_pi.1
  obtain ⟨hz_good, hbad_le⟩ := hAx_spec (Z p.1) hzA
  refine ⟨fun i ↦ hz_good i, fun β hβ ↦ ?_⟩
  exact algo_opt_det_slice_slack hM vbar hvbar_norm (fun i ↦ (hz_good i).1.le)
    (fun i ↦ (hz_good i).2) (fun j ↦ ω j p.2) hr hr_lt hgam_le1 hbad_le
    (fun i ↦ by simpa [Φ, hZx, show (fun j ↦ ω' j p.2) = fun j ↦ ω j p.2 from funext hωx]
      using hp_pi.2.1 i)
    (fun i ↦ by simpa [Φ, hZx, show (fun j ↦ ω' j p.2) = fun j ↦ ω j p.2 from funext hωx]
      using hp_pi.2.2.1 i)
    (fun i ↦ by simpa [Φ, hZx, hωx] using hp_pi.2.2.2 i) hβ

/-- Repaired Lemma `lemma::algo-performance` for `ε = 0` (`text.tex:777-784`): uniform over all
`β : Fin n → ℝ` with `β i ∈ [0, 1]`, assuming `‖X‖₂ = 1` a.s. under `Pdata`. -/
theorem algo_opt_performance_zero_eps {d n M : ℕ} [NeZero d] (hn : 0 < n) (hM : 0 < M)
    {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px] {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    {gamma delta : ℝ} (hdelta : 0 < delta)
    (htel : TelgarskyAssumptions Pdata 0 gamma) (hunit : ∀ᵐ xy ∂Pdata, ‖xy.1‖ = 1)
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    {r : ℝ} (hr : 0 < r) (hr_lt : r < gamma / (16 * (d : ℝ)))
    (hM_cond1 : 4 * Real.log (12 * (n : ℝ) / delta) / gamma ^ 2 ≤ (M : ℝ))
    (hM_cond2 : 16 * Real.log (6 * (n : ℝ) / delta) / (r ^ 2 * gamma ^ 2) ≤ (M : ℝ)) :
    1 - delta ≤ (Px.prod Pω).real {p : Ωx × Ωω |
      ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) → ∃ j : Fin (2 * M),
        (r * gamma / 16) * (∑ i : Fin n, β i) ≤
          |∑ i : Fin n, Y i p.1 * β i * relu ⟪(ω j p.2 : EuclideanSpace ℝ (Fin d)) +
            (r * altSign M j) • fastOptDirection β (fun i ↦ X i p.1) (fun i ↦ Y i p.1)
              (ω j p.2), X i p.1⟫_ℝ| ∧
        (r * gamma / 17) * (∑ i : Fin n, β i) ≤
          |∑ i : Fin n, Y i p.1 * β i * relu ⟪fastOptUnitDir M r β (fun i ↦ X i p.1)
            (fun i ↦ Y i p.1) (fun k ↦ ω k p.2) j, X i p.1⟫_ℝ|} := by
  have : IsProbabilityMeasure Pdata := htel.isProb
  obtain ⟨vbar, hvbar_meas, hvbar_norm, hvbar_prob⟩ := htel.exists_vbar
  let S_good : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {xy | ‖xy.1‖ = 1 ∧ (xy.2 = 1 ∨ xy.2 = -1) ∧ gamma ≤ telgarskySphereScore vbar xy.1 xy.2}
  have hS_meas : MeasurableSet S_good :=
    (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet.inter
      (((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const)).inter
        (measurableSet_le measurable_const (measurable_telgarskySphereScore hvbar_meas)))
  have hscore_ae : ∀ᵐ xy ∂Pdata, gamma ≤ telgarskySphereScore vbar xy.1 xy.2 := by
    have hge : 1 ≤ Pdata.real {xy | gamma ≤ telgarskySphereScore vbar xy.1 xy.2} := by
      simpa only [telgarskySphereScore_def, sub_zero] using hvbar_prob
    have hc0 : Pdata.real {xy | gamma ≤ telgarskySphereScore vbar xy.1 xy.2}ᶜ = 0 := by
      rw [measureReal_compl (measurableSet_le measurable_const
        (measurable_telgarskySphereScore hvbar_meas)), probReal_univ]
      linarith [measureReal_le_one (μ := Pdata)
        (s := {xy | gamma ≤ telgarskySphereScore vbar xy.1 xy.2})]
    rw [ae_iff]; exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hc0
  have hPdata_S : Pdata S_good = 1 :=
    (MeasureTheory.mem_ae_iff_prob_eq_one hS_meas).mp (hunit.and (htel.ae_y_pm_one.and hscore_ae))
  let A_pi : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ.pi fun _ ↦ S_good
  have hAx_meas : MeasurableSet A_pi := MeasurableSet.univ_pi fun _ ↦ hS_meas
  have hAx_prob : 1 - delta / 6 ≤ (Measure.pi fun _ : Fin n ↦ Pdata).real A_pi := by
    have h1 : (Measure.pi fun _ : Fin n ↦ Pdata) A_pi = 1 := by
      rw [Measure.pi_pi]; simp [hPdata_S]
    rw [measureReal_def, h1, ENNReal.toReal_one]; linarith
  have hAx_spec : ∀ z ∈ A_pi, (∀ i, ‖(z i).1‖ = 1 ∧ ((z i).2 = 1 ∨ (z i).2 = -1)) ∧
      (∑ i : Fin n, if gamma ≤ telgarskySphereScore vbar (z i).1 (z i).2 then (0 : ℝ) else 1) ≤
        (0 : ℝ) := fun z hz ↦ ⟨fun i ↦ ⟨(hz i trivial).1, (hz i trivial).2.1⟩,
      le_of_eq (Finset.sum_eq_zero fun i _ ↦ by simp [(hz i trivial).2.2])⟩
  obtain ⟨E_opt, _, hE_prob, hE_spec⟩ := exists_measurable_algo_opt_of_sample_event hn hM X Y
    hXY_indep hXY_law vbar hvbar_meas hvbar_norm htel.gamma_pos htel.gamma_le_one hdelta hr hr_lt
    ω hω_indep hω_law hM_cond1 hM_cond2 A_pi hAx_meas hAx_prob hAx_spec
  refine hE_prob.trans (measureReal_mono fun p hp β hβ ↦ ?_)
  obtain ⟨j, hj1, hj2⟩ := (hE_spec p hp).2 β hβ
  exact ⟨j, by simpa using hj1, by simpa using hj2⟩

private lemma exists_measurable_algo_opt_slack_event {d n M : ℕ} [NeZero d] (hn : 0 < n)
    (hM : 0 < M) {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px] {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    {eps gamma delta : ℝ} (hdelta : 0 < delta)
    (htel : TelgarskyAssumptions Pdata eps gamma) (hunit : ∀ᵐ xy ∂Pdata, ‖xy.1‖ = 1)
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    {r : ℝ} (hr : 0 < r) (hr_lt : r < gamma / (16 * (d : ℝ)))
    (hM_cond1 : 4 * Real.log (12 * (n : ℝ) / delta) / gamma ^ 2 ≤ (M : ℝ))
    (hM_cond2 : 16 * Real.log (6 * (n : ℝ) / delta) / (r ^ 2 * gamma ^ 2) ≤ (M : ℝ)) :
    let E_tel : ℝ := min (n : ℝ) ((n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (6 / delta) / 2))
    ∃ E_opt : Set (Ωx × Ωω), MeasurableSet E_opt ∧ 1 - delta ≤ (Px.prod Pω).real E_opt ∧
      ∀ p ∈ E_opt, (∀ i, ‖X i p.1‖ = 1 ∧ (Y i p.1 = 1 ∨ Y i p.1 = -1)) ∧
        ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) → ∃ j : Fin (2 * M),
          (r * gamma / 16) * (∑ i : Fin n, β i) ≤ (3 / 2 : ℝ) * r * E_tel +
            |∑ i : Fin n, Y i p.1 * β i * relu ⟪(ω j p.2 : EuclideanSpace ℝ (Fin d)) +
              (r * altSign M j) • fastOptDirection β (fun i ↦ X i p.1) (fun i ↦ Y i p.1)
                (ω j p.2), X i p.1⟫_ℝ| ∧
          (r * gamma / 17) * (∑ i : Fin n, β i) ≤ (24 / 17 : ℝ) * r * E_tel +
            |∑ i : Fin n, Y i p.1 * β i * relu ⟪fastOptUnitDir M r β (fun i ↦ X i p.1)
              (fun i ↦ Y i p.1) (fun k ↦ ω k p.2) j, X i p.1⟫_ℝ| := by
  intro E_tel; have : IsProbabilityMeasure Pdata := htel.isProb
  by_cases hdelta1 : 1 < delta
  · exact ⟨∅, MeasurableSet.empty, (by linarith : 1 - delta ≤ 0).trans (by simp),
      fun _ h ↦ False.elim h⟩
  have hdelta_le1 : delta ≤ 1 := le_of_not_gt hdelta1
  obtain ⟨vbar, hvbar_meas, hvbar_norm, hvbar_prob⟩ := htel.exists_vbar
  let goodPair : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {xy | gamma ≤ telgarskySphereScore vbar xy.1 xy.2}
  have hgP_meas : MeasurableSet goodPair :=
    measurableSet_le measurable_const (measurable_telgarskySphereScore hvbar_meas)
  let f_bad : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ :=
    fun xy ↦ if gamma ≤ telgarskySphereScore vbar xy.1 xy.2 then 0 else 1
  have hf_meas : Measurable f_bad := Measurable.ite hgP_meas measurable_const measurable_const
  let m_bad : ℝ := ∫ xy, f_bad xy ∂Pdata
  have hm_bad_le : m_bad ≤ eps := by
    have heq : f_bad = fun xy ↦ 1 - goodPair.indicator (fun _ ↦ (1 : ℝ)) xy := by
      ext xy; dsimp [f_bad, goodPair, Set.indicator]; split_ifs <;> norm_num
    have hind : ∫ xy, goodPair.indicator (fun _ ↦ (1 : ℝ)) xy ∂Pdata = Pdata.real goodPair :=
      integral_indicator_one hgP_meas
    dsimp [m_bad]; rw [heq, integral_sub (integrable_const 1)
      ((integrable_const (1 : ℝ)).indicator hgP_meas), integral_const, probReal_univ, one_smul,
      hind]
    have hv' : 1 - eps ≤ Pdata.real goodPair := by
      simpa only [goodPair, telgarskySphereScore_def] using hvbar_prob
    linarith
  let Pn := Measure.pi fun _ : Fin n ↦ Pdata
  have : IsProbabilityMeasure Pn := inferInstance
  let SdataU : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {xy | ‖xy.1‖ = 1 ∧ (xy.2 = 1 ∨ xy.2 = -1)}
  have hSdataU_m : MeasurableSet SdataU :=
    (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet.inter
      ((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const))
  have hSdataU_one : Pdata SdataU = 1 :=
    (MeasureTheory.mem_ae_iff_prob_eq_one hSdataU_m).mp (hunit.and htel.ae_y_pm_one)
  let t_h : ℝ := Real.sqrt ((n : ℝ) * Real.log (6 / delta) / 2)
  have ht_h_nn : 0 ≤ t_h := Real.sqrt_nonneg _
  let A_pi : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z | (∑ i : Fin n, f_bad (z i)) ≤ E_tel ∧ ∀ i, z i ∈ SdataU}
  have hAx_meas : MeasurableSet A_pi := by
    rw [show A_pi = {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        (∑ i : Fin n, f_bad (z i)) ≤ E_tel} ∩ Set.univ.pi fun _ ↦ SdataU by
      ext z; simp [A_pi]]
    exact (measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
      hf_meas.comp (measurable_pi_apply i)) measurable_const).inter
      (MeasurableSet.univ_pi fun _ ↦ hSdataU_m)
  have hAx_prob : 1 - delta / 6 ≤ Pn.real A_pi := by
    let Zb : Fin n → (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun i z ↦ f_bad (z i) - m_bad
    have hind : iIndepFun Zb Pn :=
      (iIndepFun_pi (μ := fun _ : Fin n ↦ Pdata) (fun _ ↦ measurable_id.aemeasurable)).comp
        (fun _ xy ↦ f_bad xy - m_bad) fun _ ↦ hf_meas.sub_const m_bad
    have haeZ : ∀ i, AEMeasurable (Zb i) Pn :=
      fun i ↦ ((hf_meas.comp (measurable_pi_apply i)).sub_const m_bad).aemeasurable
    have hbddZ : ∀ i, ∀ᵐ z ∂Pn, Zb i z ∈ Set.Icc (-m_bad) (1 - m_bad) := fun i ↦
      Filter.Eventually.of_forall fun z ↦ by
        dsimp [Zb, f_bad]; split_ifs <;> constructor <;> linarith
    have hmeanZ : ∀ i, ∫ z, Zb i z ∂Pn = 0 := fun i ↦ by
      have hint1 : Integrable (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ f_bad (z i)) Pn :=
        Integrable.of_bound (hf_meas.comp (measurable_pi_apply i)).aemeasurable.aestronglyMeasurable
          1 (Filter.Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs]; dsimp [f_bad]; split_ifs <;> norm_num)
      have hmap_i : Pn.map (fun z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ ↦ z i) = Pdata :=
        (measurePreserving_eval (fun _ : Fin n ↦ Pdata) i).map_eq
      have hcomp : ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ, f_bad (z i) ∂Pn = m_bad := by
        rw [← integral_map (measurable_pi_apply i).aemeasurable hf_meas.aestronglyMeasurable,
          hmap_i]
      dsimp [Zb]
      rw [integral_sub hint1 (integrable_const m_bad), integral_const, smul_eq_mul,
        probReal_univ, one_mul, hcomp, sub_self]
    let cZ : ℝ≥0 := (‖(1 - m_bad) - (-m_bad)‖₊ / 2) ^ 2
    have hcZ_val : (cZ : ℝ) = 1 / 4 := by
      have : (1 - m_bad) - (-m_bad) = (1 : ℝ) := by ring
      dsimp [cZ]; rw [this]; norm_num
    have hsum_subG := HasSubgaussianMGF.sum_of_iIndepFun hind fun i (_ : i ∈ Finset.univ) ↦
      hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (haeZ i) (hbddZ i) (hmeanZ i)
    have htail := hsum_subG.measure_ge_le ht_h_nn
    have hsum_cZ : (∑ _ : Fin n, (cZ : ℝ)) = (n : ℝ) / 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcZ_val]; ring
    rw [NNReal.coe_sum, hsum_cZ] at htail
    have hlog_nn : 0 ≤ Real.log (6 / delta) :=
      Real.log_nonneg ((one_le_div hdelta).mpr (by linarith))
    have hexp_tail : Real.exp (-(t_h ^ 2) / (2 * ((n : ℝ) / 4))) ≤ delta / 6 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hsq : t_h ^ 2 = (n : ℝ) * Real.log (6 / delta) / 2 :=
        Real.sq_sqrt (by positivity)
      rw [hsq, show -((n : ℝ) * Real.log (6 / delta) / 2) / (2 * ((n : ℝ) / 4)) =
        -Real.log (6 / delta) by field_simp; ring, Real.exp_neg,
        Real.exp_log (div_pos (by norm_num) hdelta), inv_div]
    have hA1_m : MeasurableSet {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        ∑ i : Fin n, f_bad (z i) ≤ E_tel} :=
      measurableSet_le (Finset.measurable_sum Finset.univ fun i _ ↦
        hf_meas.comp (measurable_pi_apply i)) measurable_const
    have hsub_tail : {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ |
        ∑ i : Fin n, f_bad (z i) ≤ E_tel}ᶜ ⊆
        {z | t_h ≤ ∑ i : Fin n, Zb i z} := fun z hz ↦ by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hz ⊢
      have hle_n : ∑ i : Fin n, f_bad (z i) ≤ (n : ℝ) := by
        calc ∑ i : Fin n, f_bad (z i) ≤ ∑ _ : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ by dsimp [f_bad]; split_ifs <;> norm_num
          _ = (n : ℝ) := by simp
      have hlt : (n : ℝ) * eps + t_h < ∑ i : Fin n, f_bad (z i) := by
        by_contra hle; exact hz.not_ge (le_min hle_n (not_lt.mp hle))
      have hnm : ∑ i : Fin n, m_bad = (n : ℝ) * m_bad := by simp
      have hsum_zb : ∑ i : Fin n, Zb i z = (∑ i : Fin n, f_bad (z i)) - (n : ℝ) * m_bad := by
        dsimp [Zb]; rw [Finset.sum_sub_distrib, hnm]
      have hn_nm : (n : ℝ) * m_bad ≤ (n : ℝ) * eps :=
        mul_le_mul_of_nonneg_left hm_bad_le (Nat.cast_nonneg n)
      linarith
    have hA1_prob : 1 - delta / 6 ≤ Pn.real {z | ∑ i : Fin n, f_bad (z i) ≤ E_tel} := by
      have hc := (measureReal_mono hsub_tail).trans (htail.trans hexp_tail)
      rw [measureReal_compl hA1_m, probReal_univ] at hc; linarith
    have hSdataU_pi : Pn {z | ∀ i, z i ∈ SdataU} = 1 := by
      rw [show {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ∀ i, z i ∈ SdataU} =
        Set.univ.pi fun _ ↦ SdataU by ext z; simp, Measure.pi_pi]; simp [hSdataU_one]
    have hae_pi : {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ∑ i : Fin n, f_bad (z i) ≤ E_tel}
        ≤ᵐ[Pn] A_pi := by
      have hc0 : Pn ({z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ∀ i, z i ∈ SdataU}ᶜ) = 0 := by
        rw [show {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ∀ i, z i ∈ SdataU} =
            Set.univ.pi fun _ ↦ SdataU by ext z; simp,
          measure_compl (MeasurableSet.univ_pi fun _ ↦ hSdataU_m) (measure_ne_top _ _),
          ← show {z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ | ∀ i, z i ∈ SdataU} =
            Set.univ.pi fun _ ↦ SdataU by ext z; simp, hSdataU_pi, measure_univ, tsub_self]
      have hae1 : ∀ᵐ z ∂Pn, z ∈ {z | ∀ i, z i ∈ SdataU} := by rw [ae_iff]; convert hc0 using 2
      exact hae1.mono fun z hz1 hz2 ↦ ⟨hz2, hz1⟩
    exact hA1_prob.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hae_pi))
  exact exists_measurable_algo_opt_of_sample_event hn hM X Y hXY_indep hXY_law vbar hvbar_meas
    hvbar_norm htel.gamma_pos htel.gamma_le_one hdelta hr hr_lt ω hω_indep hω_law
    hM_cond1 hM_cond2 A_pi hAx_meas hAx_prob fun z hz ↦ ⟨hz.2, hz.1⟩

/-- Repaired additive-slack `lemma::algo-performance` (`text.tex:777-784`) for general `ε ≥ 0`,
uniform over `β ∈ [0, 1]^n` under `TelgarskyAssumptions Pdata eps gamma` and `‖X‖₂ = 1` a.s. -/
theorem algo_opt_performance_slack {d n M : ℕ} [NeZero d] (hn : 0 < n) (hM : 0 < M)
    {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px] {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    {eps gamma delta : ℝ} (hdelta : 0 < delta)
    (htel : TelgarskyAssumptions Pdata eps gamma) (hunit : ∀ᵐ xy ∂Pdata, ‖xy.1‖ = 1)
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    {r : ℝ} (hr : 0 < r) (hr_lt : r < gamma / (16 * (d : ℝ)))
    (hM_cond1 : 4 * Real.log (12 * (n : ℝ) / delta) / gamma ^ 2 ≤ (M : ℝ))
    (hM_cond2 : 16 * Real.log (6 * (n : ℝ) / delta) / (r ^ 2 * gamma ^ 2) ≤ (M : ℝ)) :
    let E_tel : ℝ := min (n : ℝ) ((n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (6 / delta) / 2))
    1 - delta ≤ (Px.prod Pω).real {p : Ωx × Ωω |
      ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) → ∃ j : Fin (2 * M),
        (r * gamma / 16) * (∑ i : Fin n, β i) ≤ (3 / 2 : ℝ) * r * E_tel +
          |∑ i : Fin n, Y i p.1 * β i * relu ⟪(ω j p.2 : EuclideanSpace ℝ (Fin d)) +
            (r * altSign M j) • fastOptDirection β (fun i ↦ X i p.1) (fun i ↦ Y i p.1)
              (ω j p.2), X i p.1⟫_ℝ| ∧
        (r * gamma / 17) * (∑ i : Fin n, β i) ≤ (24 / 17 : ℝ) * r * E_tel +
          |∑ i : Fin n, Y i p.1 * β i * relu ⟪fastOptUnitDir M r β (fun i ↦ X i p.1)
            (fun i ↦ Y i p.1) (fun k ↦ ω k p.2) j, X i p.1⟫_ℝ|} := by
  intro E_tel
  obtain ⟨E_opt, _, hE_prob, hE_spec⟩ := exists_measurable_algo_opt_slack_event hn hM X Y
    hXY_indep hXY_law hdelta htel hunit ω hω_indep hω_law hr hr_lt hM_cond1 hM_cond2
  exact hE_prob.trans (measureReal_mono fun p hp ↦ (hE_spec p hp).2)


/-! ### 4. Unconditional Corollary `cor::2` (`text.tex:787-797`) -/

private lemma normSq_a_le_of_derivSum {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : Fin m → ℝ} {θ : NetParams d m} {lambda0 eps_g B : ℝ} (hn : 0 < n)
    (hLoss : LossAssumptions ℓ a_loss) (hlam0 : 0 < lambda0) (hlam : ∀ j, lambda0 / 2 ≤ lam j)
    (hgrad : ‖WithLp.toLp 2 (gradA ℓ φ x y lam θ)‖ ≤ eps_g)
    (hp_sum : ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) ≤ B) :
    ∑ j : Fin m, θ.a j ^ 2 ≤
      (4 / lambda0) * ((B * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) +
        (2 * eps_g / lambda0) ^ 2 := by
  let p : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet φ θ (x i)))
  have hp_nn : ∀ i, 0 ≤ p i := fun i ↦ hLoss.deriv_nonneg _
  have hB : 0 ≤ B := (Finset.sum_nonneg fun i _ ↦ hp_nn i).trans hp_sum
  have hsum_id : ∑ j : Fin m, lam j * θ.a j ^ 2 =
      ∑ j : Fin m, θ.a j * gradA ℓ φ x y lam θ j +
        ∑ i : Fin n, p i * (y i * reluNet φ θ (x i)) := by
    have h1 (j : Fin m) : lam j * θ.a j ^ 2 = θ.a j * gradA ℓ φ x y lam θ j +
        θ.a j * ∑ i : Fin n, p i * y i * relu ⟪θ.w j, maskProd (x i) (φ j.1)⟫_ℝ := by
      rw [gradA_apply]; ring
    simp_rw [h1, Finset.sum_add_distrib]; congr 1
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [reluNet_def, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hp_ent : ∑ i : Fin n, p i * (y i * reluNet φ θ (x i)) ≤
      (B * Real.log (n : ℝ) + Real.exp (-1)) / a_loss := by
    have hpt (i : Fin n) : p i * (y i * reluNet φ θ (x i)) ≤ p i * Real.log (1 / p i) / a_loss := by
      rcases eq_or_lt_of_le (hp_nn i) with hp0 | hp_pos
      · rw [← hp0]; simp
      · have hexp := Real.log_le_log hp_pos (hLoss.deriv_le_exp (-(y i * reluNet φ θ (x i))))
        rw [Real.log_exp] at hexp
        have hle : a_loss * (y i * reluNet φ θ (x i)) ≤ Real.log (1 / p i) := by
          rw [one_div, Real.log_inv]; linarith
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hp_pos.le)
          hLoss.a_pos.le).trans_eq' (by field_simp [hLoss.a_pos.ne'])
    exact (Finset.sum_le_sum fun i _ ↦ hpt i).trans <| by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (sum_mul_log_inv_le hn hB hp_nn hp_sum) hLoss.a_pos.le
  have hcs : ∑ j : Fin m, θ.a j * gradA ℓ φ x y lam θ j ≤ ‖WithLp.toLp 2 θ.a‖ * eps_g := by
    have h_in : ⟪WithLp.toLp 2 θ.a, WithLp.toLp 2 (gradA ℓ φ x y lam θ)⟫_ℝ =
        ∑ j : Fin m, θ.a j * gradA ℓ φ x y lam θ j := by simp [PiLp.inner_apply, mul_comm]
    rw [← h_in]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hgrad (norm_nonneg _))
  have hlam_sum : (lambda0 / 2) * ∑ j : Fin m, θ.a j ^ 2 ≤ ∑ j : Fin m, lam j * θ.a j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hlam j) (sq_nonneg _)
  have hnorm_sq : ‖WithLp.toLp 2 θ.a‖ ^ 2 = ∑ j : Fin m, θ.a j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  have ham : ‖WithLp.toLp 2 θ.a‖ * eps_g ≤
      (lambda0 / 4) * ∑ j : Fin m, θ.a j ^ 2 + eps_g ^ 2 / lambda0 := by
    have hsq : 0 ≤ ((lambda0 / 2) * ‖WithLp.toLp 2 θ.a‖ - eps_g) ^ 2 := sq_nonneg _
    rw [← hnorm_sq]; nlinarith [div_mul_cancel₀ (eps_g ^ 2) hlam0.ne']
  have hquarter : (lambda0 / 4) * ∑ j : Fin m, θ.a j ^ 2 ≤
      (B * Real.log (n : ℝ) + Real.exp (-1)) / a_loss + eps_g ^ 2 / lambda0 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hquarter (by positivity : 0 ≤ 4 / lambda0)
  have heq1 : (4 / lambda0) * ((lambda0 / 4) * ∑ j : Fin m, θ.a j ^ 2) = ∑ j : Fin m, θ.a j ^ 2 :=
    by field_simp [hlam0.ne']
  have heq2 : (4 / lambda0) * (eps_g ^ 2 / lambda0) = (2 * eps_g / lambda0) ^ 2 := by
    field_simp [hlam0.ne']; ring
  linarith

private lemma cor_2_of_opt_event {d n m M : ℕ} [NeZero d] (hn : 0 < n) (hM : 0 < M)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hLoss : LossAssumptions ℓ a_loss) (hm : n + 1 ≤ m)
    {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px] {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure Pdata]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    (hX_bdd : ∀ᵐ xy ∂Pdata, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂Pdata, xy.2 = 1 ∨ xy.2 = -1)
    {gamma delta lambda0 r E_bad : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (hgam_pos : 0 < gamma) (hr : 0 < r) (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0)
    (hE_nn : 0 ≤ E_bad) (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    (E_opt : Set (Ωx × Ωω)) (hE_meas : MeasurableSet E_opt)
    (hE_prob : 1 - delta / 2 ≤ (Px.prod Pω).real E_opt)
    (hE_spec : ∀ p ∈ E_opt, (∀ i, ‖X i p.1‖ = 1 ∧ (Y i p.1 = 1 ∨ Y i p.1 = -1)) ∧
      ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc 0 1) → ∃ j : Fin (2 * M),
        (r * gamma / 17) * (∑ i : Fin n, β i) ≤ (24 / 17 : ℝ) * r * E_bad +
          |∑ i : Fin n, Y i p.1 * β i * relu ⟪fastOptUnitDir M r β (fun i ↦ X i p.1)
            (fun i ↦ Y i p.1) (fun k ↦ ω k p.2) j, X i p.1⟫_ℝ|) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let B : ℝ := 24 * E_bad / gamma + 85 * lambda0 / (r * gamma)
    let c_bd : ℝ := (4 / lambda0) * ((B * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) + 1
    let errBd : ℝ := B / (deriv ℓ 0 * (n : ℝ)) +
      8 * c_bd / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
      4 / deriv ℓ 0 * Real.sqrt (2 * Real.log (8 / delta) / (n : ℝ))
    1 - delta ≤ (Px.prod Pω).real {p : Ωx × Ωω |
      testError Pdata (fnnMasks d) (fastOptOutput M r ℓ hm (fun i ↦ X i p.1) (fun i ↦ Y i p.1)
          (fun j ↦ ω j p.2) lambda0 hlambda0 u₀ a₀) ≤ errBd ∧
      fastOptPolyTermination M r ℓ hm (fun i ↦ X i p.1) (fun i ↦ Y i p.1) (fun j ↦ ω j p.2)
        lambda0 hlambda0 u₀ a₀} := by
  intro hlambda0 B c_bd errBd
  have hB_nn : 0 ≤ B := by positivity
  have hc_nn : 0 ≤ c_bd := by
    have := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n); have := hLoss.a_pos; positivity
  let S_pac : Set Ωx := {ξ : Ωx | ∀ (m' : ℕ) (θ : NetParams d m'),
    (∑ j : Fin m', θ.a j ^ 2) ≤ c_bd → (∀ j, ‖θ.w j‖ ≤ |θ.a j|) →
    testError Pdata (fnnMasks d) θ ≤
      (1 / ((n : ℝ) * deriv ℓ 0)) *
          ∑ i : Fin n, deriv ℓ (-(Y i ξ * reluNet (fnnMasks d) θ (X i ξ))) +
        8 * c_bd / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
        (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / (delta / 2)) / (n : ℝ))}
  have hpac : 1 - delta / 2 ≤ Px.real S_pac :=
    pac_generalization_fc hn hLoss (isPeriodicMaskSeries_fnnMasks NeZero.one_le).binary
      X Y hXY_indep hXY_law hX_bdd hY_pm hc_nn (half_pos hdelta) (by linarith)
  let A_pac : Set (Ωx × Ωω) := S_pac ×ˢ (Set.univ : Set Ωω)
  have hApac_eq : (Px.prod Pω).real A_pac = Px.real S_pac := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
  have h_inter : 1 - delta ≤ (Px.prod Pω).real (A_pac ∩ E_opt) := by
    have hsplit : (Px.prod Pω).real (A_pac ∩ E_opt) + (Px.prod Pω).real (A_pac \ E_opt) =
        (Px.prod Pω).real A_pac := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        measure_inter_add_sdiff A_pac hE_meas]
    have hdiff_le : (Px.prod Pω).real (A_pac \ E_opt) ≤ delta / 2 := by
      have h1 : (Px.prod Pω).real (A_pac \ E_opt) ≤ (Px.prod Pω).real E_optᶜ :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h ↦ h.2)
      have h2 : (Px.prod Pω).real E_optᶜ ≤ delta / 2 := by
        rw [measureReal_compl hE_meas, probReal_univ]; linarith
      exact h1.trans h2
    linarith
  refine h_inter.trans (measureReal_mono fun p ⟨hp_pac, hp_opt⟩ ↦ ?_)
  simp only [A_pac, S_pac, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hp_pac ⊢
  obtain ⟨hXY_good, hopt⟩ := hE_spec p hp_opt
  set x := fun i ↦ X i p.1; set y := fun i ↦ Y i p.1; set ωp := fun j ↦ ω j p.2
  set findDir := fastOptSolver M r ℓ x y ωp
  let hφ := isPeriodicMaskSeries_fnnMasks (NeZero.one_le (n := d))
  let hm' : (n + 1) * (d - d + 1) ≤ m := by simpa [Nat.sub_self] using hm
  set K := algoOuterBudget ℓ (fnnMasks d) x y lambda0 u₀ a₀
  set θstar := algoOutput ℓ (fnnMasks d) hφ hm' x y lambda0 hlambda0 u₀ a₀ findDir
  have hunit_dir : ∀ s θ, ‖findDir s θ‖ = 1 :=
    fun s θ ↦ norm_fastOptSolver_eq_one M r ℓ x y ωp s θ
  obtain ⟨hstat, hdual⟩ := claim_algo_2_base hn hLoss hφ hm'
    (fun i ↦ (hXY_good i).1.le) (fun i ↦ (hXY_good i).2) hlam0 hu₀ a₀ hunit_dir
  rw [algoStationaryOutput_def] at hstat
  obtain ⟨hw, hgrad, _, hlam⟩ := hstat
  obtain ⟨_, _, hpoly, _⟩ := algo_gd_steps_bound hn hLoss hφ hm' (fun i ↦ (hXY_good i).1.le)
    (fun i ↦ (hXY_good i).2) hlam0 hu₀ a₀ hunit_dir
  let β : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet (fnnMasks d) θstar (x i)))
  obtain ⟨j, hj⟩ := hopt β fun i ↦ ⟨hLoss.deriv_nonneg _, hLoss.deriv_le_one _⟩
  have hrg_pos : 0 < r * gamma := mul_pos hr hgam_pos
  have hsum_le : ∑ i : Fin n, β i ≤ B := by
    have hdc :
        |∑ i : Fin n, Y i p.1 * β i * relu ⟪fastOptUnitDir M r β x y ωp j, X i p.1⟫_ℝ| ≤
          5 * lambda0 :=
      (le_dualCorr_fastOptSolver hM r ℓ x y ωp ⟨0, by omega⟩ θstar j).trans (hdual ⟨0, by omega⟩)
    have hmul17 : (r * gamma / 17) * ∑ i : Fin n, β i ≤
        (24 / 17 : ℝ) * r * E_bad + 5 * lambda0 := by linarith
    rw [show B = ((24 / 17 : ℝ) * r * E_bad + 5 * lambda0) / (r * gamma / 17) by
      dsimp [B]; field_simp [hr.ne', hgam_pos.ne']; ring]
    exact (le_div_iff₀' (by positivity)).mpr hmul17
  have hnorm_a_sq := normSq_a_le_of_derivSum hn hLoss hlambda0 (fun j ↦ (hlam j).1) hgrad hsum_le
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast algoOuterBudget_pos ℓ (fnnMasks d) x y lambda0 u₀ a₀
  have hn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have heps_le : (2 * (lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ))) / lambda0) ^ 2 ≤ 1 := by
    have hq : 2 * (lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ))) / lambda0 =
        (8 * (K : ℝ) * Real.sqrt (n : ℝ))⁻¹ := by
      field_simp [hlambda0.ne', (by linarith : (K : ℝ) ≠ 0), (by linarith : Real.sqrt (n : ℝ) ≠ 0)]
      ring
    rw [hq, inv_pow, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by nlinarith)
  have htest := hp_pac m θstar (by linarith) (fun j ↦ (hw j).le)
  rw [show 4 / (delta / 2) = 8 / delta by ring] at htest
  have h1st : 1 / ((n : ℝ) * deriv ℓ 0) * ∑ i : Fin n, β i ≤ B / (deriv ℓ 0 * (n : ℝ)) := by
    have := hLoss.deriv_zero_pos
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
  change testError Pdata (fnnMasks d) (fastOptOutput M r ℓ hm x y ωp lambda0 hlambda0 u₀ a₀) ≤
      errBd ∧ fastOptPolyTermination M r ℓ hm x y ωp lambda0 hlambda0 u₀ a₀
  rw [fastOptOutput_def, fastOptPolyTermination_def]
  exact ⟨by dsimp [errBd]; linarith, hpoly⟩

/-- **Unconditional `ε = 0` Corollary `cor::2` (`text.tex:787-797`)**: for `fnnMasks d`, under
`TelgarskyAssumptions Pdata 0 gamma` and `‖X‖₂ = 1` a.s. (without `DataDistributionAssumptions`),
`algo::main` paired with the `2 * M`-direction `fastOptSolver` achieves polynomial runtime and
unconditional PAC generalization. -/
theorem cor_2_zero_eps {d n m M : ℕ} [NeZero d] (hn : 0 < n) (hM : 0 < M)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hLoss : LossAssumptions ℓ a_loss) (hm : n + 1 ≤ m)
    {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px] {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    {gamma delta lambda0 r : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (htel : TelgarskyAssumptions Pdata 0 gamma) (hunit : ∀ᵐ xy ∂Pdata, ‖xy.1‖ = 1)
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    (hr : 0 < r) (hr_lt : r < gamma / (16 * (d : ℝ)))
    (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    (hM_cond1 : 4 * Real.log (24 * (n : ℝ) / delta) / gamma ^ 2 ≤ (M : ℝ))
    (hM_cond2 : 16 * Real.log (12 * (n : ℝ) / delta) / (r ^ 2 * gamma ^ 2) ≤ (M : ℝ)) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let c_bd : ℝ := (4 / lambda0) * (((85 * lambda0 / (r * gamma)) * Real.log (n : ℝ) +
      Real.exp (-1)) / a_loss) + 1
    1 - delta ≤ (Px.prod Pω).real {p : Ωx × Ωω |
      testError Pdata (fnnMasks d) (fastOptOutput M r ℓ hm (fun i ↦ X i p.1) (fun i ↦ Y i p.1)
          (fun j ↦ ω j p.2) lambda0 hlambda0 u₀ a₀) ≤
        (85 * lambda0) / (deriv ℓ 0 * r * gamma * (n : ℝ)) +
          8 * c_bd / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
          4 / deriv ℓ 0 * Real.sqrt (2 * Real.log (8 / delta) / (n : ℝ)) ∧
      fastOptPolyTermination M r ℓ hm (fun i ↦ X i p.1) (fun i ↦ Y i p.1) (fun j ↦ ω j p.2)
        lambda0 hlambda0 u₀ a₀} := by
  intro hlambda0 c_bd; have : IsProbabilityMeasure Pdata := htel.isProb
  obtain ⟨vbar, hvbar_meas, hvbar_norm, hvbar_prob⟩ := htel.exists_vbar
  let S_good : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {xy | ‖xy.1‖ = 1 ∧ (xy.2 = 1 ∨ xy.2 = -1) ∧ gamma ≤ telgarskySphereScore vbar xy.1 xy.2}
  have hS_m : MeasurableSet S_good :=
    (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).measurableSet.inter
      (((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const)).inter
        (measurableSet_le measurable_const (measurable_telgarskySphereScore hvbar_meas)))
  have hsc_ae : ∀ᵐ xy ∂Pdata, gamma ≤ telgarskySphereScore vbar xy.1 xy.2 := by
    have hge : 1 ≤ Pdata.real {xy | gamma ≤ telgarskySphereScore vbar xy.1 xy.2} := by
      simpa only [telgarskySphereScore_def, sub_zero] using hvbar_prob
    have hc0 : Pdata.real {xy | gamma ≤ telgarskySphereScore vbar xy.1 xy.2}ᶜ = 0 := by
      rw [measureReal_compl (measurableSet_le measurable_const
        (measurable_telgarskySphereScore hvbar_meas)), probReal_univ]
      linarith [measureReal_le_one (μ := Pdata)
        (s := {xy | gamma ≤ telgarskySphereScore vbar xy.1 xy.2})]
    rw [ae_iff]; exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hc0
  have hP_S : Pdata S_good = 1 :=
    (MeasureTheory.mem_ae_iff_prob_eq_one hS_m).mp (hunit.and (htel.ae_y_pm_one.and hsc_ae))
  let A_pi : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) := Set.univ.pi fun _ ↦ S_good
  have hAx_prob : 1 - (delta / 2) / 6 ≤ (Measure.pi fun _ : Fin n ↦ Pdata).real A_pi := by
    have h1 : (Measure.pi fun _ : Fin n ↦ Pdata) A_pi = 1 := by rw [Measure.pi_pi]; simp [hP_S]
    rw [measureReal_def, h1, ENNReal.toReal_one]; linarith
  obtain ⟨E_opt, hE_meas, hE_prob, hE_spec⟩ := exists_measurable_algo_opt_of_sample_event hn hM X Y
    hXY_indep hXY_law vbar hvbar_meas hvbar_norm htel.gamma_pos htel.gamma_le_one
    (half_pos hdelta) hr hr_lt ω hω_indep hω_law
    (by simpa [show 12 * (n : ℝ) / (delta / 2) = 24 * (n : ℝ) / delta by ring] using hM_cond1)
    (by simpa [show 6 * (n : ℝ) / (delta / 2) = 12 * (n : ℝ) / delta by ring] using hM_cond2)
    A_pi (MeasurableSet.univ_pi fun _ ↦ hS_m) hAx_prob
    fun z hz ↦ ⟨fun i ↦ ⟨(hz i trivial).1, (hz i trivial).2.1⟩,
      le_of_eq (Finset.sum_eq_zero fun i _ ↦ by simp [(hz i trivial).2.2])⟩
  have hres := cor_2_of_opt_event hn hM hLoss hm X Y hXY_indep hXY_law htel.ae_x_norm_le
    htel.ae_y_pm_one hdelta hdelta1 htel.gamma_pos hr hlam0 le_rfl ω hu₀ a₀ E_opt hE_meas
    hE_prob fun p hp ↦ ⟨(hE_spec p hp).1, fun β hβ ↦ by
      obtain ⟨j, _, hj⟩ := (hE_spec p hp).2 β hβ; exact ⟨j, by simpa using hj⟩⟩
  refine hres.trans (measureReal_mono fun p ⟨htest, hpoly⟩ ↦ ⟨htest.trans_eq ?_, hpoly⟩)
  dsimp only [c_bd]; simp only [mul_zero, zero_div, zero_add, div_div]; congr 2; ring

/-- **Unconditional Repaired Corollary `cor::2` (`text.tex:787-797`)** for general `ε ≥ 0`
(`8 * ε ≤ γ`), without requiring `DataDistributionAssumptions`: uses the additive-slack
`algo::opt` bound with `E_tel = min n (n ε + √(n ln(12 / δ) / 2))`. -/
theorem cor_2_repaired {d n m M : ℕ} [NeZero d] (hn : 0 < n) (hM : 0 < M)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hLoss : LossAssumptions ℓ a_loss) (hm : n + 1 ≤ m)
    {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px] {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    {eps gamma delta lambda0 r : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (htel : TelgarskyAssumptions Pdata eps gamma) (hunit : ∀ᵐ xy ∂Pdata, ‖xy.1‖ = 1)
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    (hr : 0 < r) (hr_lt : r < gamma / (16 * (d : ℝ)))
    (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    (hM_cond1 : 4 * Real.log (24 * (n : ℝ) / delta) / gamma ^ 2 ≤ (M : ℝ))
    (hM_cond2 : 16 * Real.log (12 * (n : ℝ) / delta) / (r ^ 2 * gamma ^ 2) ≤ (M : ℝ)) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let E_tel : ℝ := min (n : ℝ) ((n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (12 / delta) / 2))
    let B : ℝ := 24 * E_tel / gamma + 85 * lambda0 / (r * gamma)
    let c_bd : ℝ := (4 / lambda0) * ((B * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) + 1
    1 - delta ≤ (Px.prod Pω).real {p : Ωx × Ωω |
      testError Pdata (fnnMasks d) (fastOptOutput M r ℓ hm (fun i ↦ X i p.1) (fun i ↦ Y i p.1)
          (fun j ↦ ω j p.2) lambda0 hlambda0 u₀ a₀) ≤
        B / (deriv ℓ 0 * (n : ℝ)) + 8 * c_bd / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
          4 / deriv ℓ 0 * Real.sqrt (2 * Real.log (8 / delta) / (n : ℝ)) ∧
      fastOptPolyTermination M r ℓ hm (fun i ↦ X i p.1) (fun i ↦ Y i p.1) (fun j ↦ ω j p.2)
        lambda0 hlambda0 u₀ a₀} := by
  intro hlambda0 E_tel B c_bd; have : IsProbabilityMeasure Pdata := htel.isProb
  have hE_nn : 0 ≤ E_tel := le_min (Nat.cast_nonneg n)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg n) htel.eps_nonneg) (Real.sqrt_nonneg _))
  obtain ⟨E_opt, hE_meas, hE_prob, hE_spec⟩ := exists_measurable_algo_opt_slack_event hn hM X Y
    hXY_indep hXY_law (half_pos hdelta) htel hunit ω hω_indep hω_law hr hr_lt
    (by simpa [show 12 * (n : ℝ) / (delta / 2) = 24 * (n : ℝ) / delta by ring] using hM_cond1)
    (by simpa [show 6 * (n : ℝ) / (delta / 2) = 12 * (n : ℝ) / delta by ring] using hM_cond2)
  rw [show 6 / (delta / 2) = 12 / delta by ring] at hE_spec
  exact cor_2_of_opt_event hn hM hLoss hm X Y hXY_indep hXY_law htel.ae_x_norm_le
    htel.ae_y_pm_one hdelta hdelta1 htel.gamma_pos hr hlam0 hE_nn ω hu₀ a₀ E_opt hE_meas
    hE_prob fun p hp ↦ ⟨(hE_spec p hp).1, fun β hβ ↦ by
      obtain ⟨j, _, hj⟩ := (hE_spec p hp).2 β hβ; exact ⟨j, hj⟩⟩

/-- Specialization of `cor_2_repaired` to `λ₀ = √n · ln n` (`n ≥ 3`): cancels `√n · ln n` cleanly to
exhibit the `O(ε / γ + ln n / (r γ √n) + √(ln(1 / δ) / n) / γ)` error bound and polynomial GD
step complexity (`text.tex:787-797`). -/
theorem cor_2_log_repaired {d n m M : ℕ} [NeZero d] (hn3 : 3 ≤ n) (hM : 0 < M)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hLoss : LossAssumptions ℓ a_loss) (hm : n + 1 ≤ m)
    {Ωx Ωω : Type*} [MeasurableSpace Ωx] [MeasurableSpace Ωω]
    {Px : Measure Ωx} [IsProbabilityMeasure Px] {Pω : Measure Ωω} [IsProbabilityMeasure Pω]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {Pdata : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) Pdata Px)
    {eps gamma delta r : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1)
    (htel : TelgarskyAssumptions Pdata eps gamma) (hunit : ∀ᵐ xy ∂Pdata, ‖xy.1‖ = 1)
    (ω : Fin (2 * M) → Ωω → sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (hω_indep : iIndepFun ω Pω)
    (hω_law : ∀ j, HasLaw (ω j) (uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) Pω)
    (hr : 0 < r) (hr_lt : r < gamma / (16 * (d : ℝ)))
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    (hM_cond1 : 4 * Real.log (24 * (n : ℝ) / delta) / gamma ^ 2 ≤ (M : ℝ))
    (hM_cond2 : 16 * Real.log (12 * (n : ℝ) / delta) / (r ^ 2 * gamma ^ 2) ≤ (M : ℝ)) :
    let lambda0 : ℝ := Real.sqrt (n : ℝ) * Real.log (n : ℝ)
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans
        ((by norm_num : (2.7182818286 : ℝ) ≤ 3).trans (by exact_mod_cast hn3)))
    let hlambda0 : 0 < lambda0 :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (by linarith)
    1 - delta ≤ (Px.prod Pω).real {p : Ωx × Ωω |
      testError Pdata (fnnMasks d) (fastOptOutput M r ℓ hm (fun i ↦ X i p.1) (fun i ↦ Y i p.1)
          (fun j ↦ ω j p.2) lambda0 hlambda0 u₀ a₀) ≤
        (24 + 768 / a_loss) * eps / (deriv ℓ 0 * gamma) +
          (85 + 2720 / a_loss) * Real.log (n : ℝ) / (deriv ℓ 0 * r * gamma * Real.sqrt (n : ℝ)) +
          (24 + 768 / a_loss) * Real.sqrt (Real.log (12 / delta) / 2) /
            (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) +
          4 / deriv ℓ 0 * Real.sqrt (2 * Real.log (8 / delta) / (n : ℝ)) +
          8 / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
          32 * Real.exp (-1) / (deriv ℓ 0 * a_loss * (n : ℝ) * Real.log (n : ℝ)) ∧
      fastOptPolyTermination M r ℓ hm (fun i ↦ X i p.1) (fun i ↦ Y i p.1) (fun j ↦ ω j p.2)
        lambda0 hlambda0 u₀ a₀} := by
  intro lambda0 hlog1 hlambda0; have hn : 0 < n := by omega
  have hlam0 : Real.sqrt (n : ℝ) ≤ lambda0 := le_mul_of_one_le_right (Real.sqrt_nonneg _) hlog1
  refine (cor_2_repaired hn hM hLoss hm X Y hXY_indep hXY_law hdelta hdelta1 htel hunit ω
    hω_indep hω_law hr hr_lt hlam0 hu₀ a₀ hM_cond1 hM_cond2).trans
    (measureReal_mono fun p ⟨htest, hpoly⟩ ↦ ?_)
  refine ⟨htest.trans ?_, hpoly⟩
  set E_tel : ℝ := min (n : ℝ) ((n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (12 / delta) / 2))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog12 : 0 ≤ Real.log (12 / delta) / 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hdelta).mpr (by linarith))) zero_le_two
  have hE_le : E_tel ≤ (n : ℝ) * eps + Real.sqrt (n : ℝ) * Real.sqrt (Real.log (12 / delta) / 2) :=
    (min_le_right _ _).trans (by rw [mul_div_assoc, Real.sqrt_mul hn_pos.le])
  have hsq_div : Real.sqrt (n : ℝ) / (n : ℝ) = 1 / Real.sqrt (n : ℝ) := by
    nth_rw 2 [← Real.mul_self_sqrt hn_pos.le]
    field_simp [hsq_pos.ne']
  have ha := hLoss.a_pos; have hd0 := hLoss.deriv_zero_pos; have hgam := htel.gamma_pos
  have h1 : (24 * E_tel / gamma + 85 * lambda0 / (r * gamma)) / (deriv ℓ 0 * (n : ℝ)) ≤
      24 * eps / (deriv ℓ 0 * gamma) + 24 * Real.sqrt (Real.log (12 / delta) / 2) /
        (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) +
      85 * Real.log (n : ℝ) / (deriv ℓ 0 * r * gamma * Real.sqrt (n : ℝ)) := by
    have hE_p : 24 * E_tel / (gamma * deriv ℓ 0 * (n : ℝ)) ≤
        24 * eps / (deriv ℓ 0 * gamma) + 24 * Real.sqrt (Real.log (12 / delta) / 2) /
          (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hE_le
        (by positivity : 0 ≤ 24 / (gamma * deriv ℓ 0 * (n : ℝ)))
      refine (hmul.trans_eq' (div_mul_eq_mul_div _ _ _)).trans_eq ?_
      rw [mul_add]; congr 1
      · field_simp [hgam.ne', hd0.ne', hn_pos.ne']
      · calc 24 / (gamma * deriv ℓ 0 * (n : ℝ)) *
              (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (12 / delta) / 2))
            = 24 * Real.sqrt (Real.log (12 / delta) / 2) / (deriv ℓ 0 * gamma) *
                (Real.sqrt (n : ℝ) / (n : ℝ)) := by ring
          _ = 24 * Real.sqrt (Real.log (12 / delta) / 2) / (deriv ℓ 0 * gamma) *
                (1 / Real.sqrt (n : ℝ)) := by rw [hsq_div]
          _ = _ := by ring
    have hlam_p : 85 * lambda0 / (r * gamma * deriv ℓ 0 * (n : ℝ)) =
        85 * Real.log (n : ℝ) / (deriv ℓ 0 * r * gamma * Real.sqrt (n : ℝ)) := by
      calc 85 * lambda0 / (r * gamma * deriv ℓ 0 * (n : ℝ))
          = 85 * Real.log (n : ℝ) / (deriv ℓ 0 * r * gamma) *
              (Real.sqrt (n : ℝ) / (n : ℝ)) := by dsimp [lambda0]; ring
        _ = 85 * Real.log (n : ℝ) / (deriv ℓ 0 * r * gamma) *
              (1 / Real.sqrt (n : ℝ)) := by rw [hsq_div]
        _ = _ := by ring
    have hsplit : (24 * E_tel / gamma + 85 * lambda0 / (r * gamma)) / (deriv ℓ 0 * (n : ℝ)) =
        24 * E_tel / (gamma * deriv ℓ 0 * (n : ℝ)) +
        85 * lambda0 / (r * gamma * deriv ℓ 0 * (n : ℝ)) := by
      rw [add_div, div_div, div_div]; congr 1 <;> congr 1 <;> ring
    linarith
  have h2 : 8 * ((4 / lambda0) * (((24 * E_tel / gamma + 85 * lambda0 / (r * gamma)) *
        Real.log (n : ℝ) + Real.exp (-1)) / a_loss) + 1) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) ≤
      768 * eps / (deriv ℓ 0 * a_loss * gamma) +
      768 * Real.sqrt (Real.log (12 / delta) / 2) /
        (deriv ℓ 0 * a_loss * gamma * Real.sqrt (n : ℝ)) +
      2720 * Real.log (n : ℝ) / (deriv ℓ 0 * a_loss * r * gamma * Real.sqrt (n : ℝ)) +
      8 / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
      32 * Real.exp (-1) / (deriv ℓ 0 * a_loss * (n : ℝ) * Real.log (n : ℝ)) := by
    have hE_q : 768 * E_tel / (deriv ℓ 0 * a_loss * gamma * (n : ℝ)) ≤
        768 * eps / (deriv ℓ 0 * a_loss * gamma) +
        768 * Real.sqrt (Real.log (12 / delta) / 2) /
          (deriv ℓ 0 * a_loss * gamma * Real.sqrt (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hE_le
        (by positivity : 0 ≤ 768 / (deriv ℓ 0 * a_loss * gamma * (n : ℝ)))
      refine (hmul.trans_eq' (div_mul_eq_mul_div _ _ _)).trans_eq ?_
      rw [mul_add]; congr 1
      · field_simp [hd0.ne', ha.ne', hgam.ne', hn_pos.ne']
      · calc 768 / (deriv ℓ 0 * a_loss * gamma * (n : ℝ)) *
              (Real.sqrt (n : ℝ) * Real.sqrt (Real.log (12 / delta) / 2))
            = 768 * Real.sqrt (Real.log (12 / delta) / 2) / (deriv ℓ 0 * a_loss * gamma) *
                (Real.sqrt (n : ℝ) / (n : ℝ)) := by ring
          _ = 768 * Real.sqrt (Real.log (12 / delta) / 2) / (deriv ℓ 0 * a_loss * gamma) *
                (1 / Real.sqrt (n : ℝ)) := by rw [hsq_div]
          _ = _ := by ring
    have heq : 8 * ((4 / lambda0) * (((24 * E_tel / gamma + 85 * lambda0 / (r * gamma)) *
          Real.log (n : ℝ) + Real.exp (-1)) / a_loss) + 1) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) =
        768 * E_tel / (deriv ℓ 0 * a_loss * gamma * (n : ℝ)) +
        2720 * Real.log (n : ℝ) / (deriv ℓ 0 * a_loss * r * gamma * Real.sqrt (n : ℝ)) +
        8 / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
        32 * Real.exp (-1) / (deriv ℓ 0 * a_loss * (n : ℝ) * Real.log (n : ℝ)) := by
      dsimp [lambda0]
      set s := Real.sqrt (n : ℝ)
      set L := Real.log (n : ℝ)
      have hn_eq : (n : ℝ) = s * s := (Real.mul_self_sqrt hn_pos.le).symm
      rw [hn_eq]
      field_simp [hsq_pos.ne', hlog_pos.ne', hgam.ne', ha.ne', hd0.ne', hr.ne']; ring
    linarith
  have hsum_eq : (24 + 768 / a_loss) * eps / (deriv ℓ 0 * gamma) +
      (85 + 2720 / a_loss) * Real.log (n : ℝ) / (deriv ℓ 0 * r * gamma * Real.sqrt (n : ℝ)) +
      (24 + 768 / a_loss) * Real.sqrt (Real.log (12 / delta) / 2) /
        (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) +
      4 / deriv ℓ 0 * Real.sqrt (2 * Real.log (8 / delta) / (n : ℝ)) +
      8 / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
      32 * Real.exp (-1) / (deriv ℓ 0 * a_loss * (n : ℝ) * Real.log (n : ℝ)) =
      (24 * eps / (deriv ℓ 0 * gamma) + 24 * Real.sqrt (Real.log (12 / delta) / 2) /
        (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) +
        85 * Real.log (n : ℝ) / (deriv ℓ 0 * r * gamma * Real.sqrt (n : ℝ))) +
      (768 * eps / (deriv ℓ 0 * a_loss * gamma) +
        768 * Real.sqrt (Real.log (12 / delta) / 2) /
          (deriv ℓ 0 * a_loss * gamma * Real.sqrt (n : ℝ)) +
        2720 * Real.log (n : ℝ) / (deriv ℓ 0 * a_loss * r * gamma * Real.sqrt (n : ℝ)) +
        8 / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
        32 * Real.exp (-1) / (deriv ℓ 0 * a_loss * (n : ℝ) * Real.log (n : ℝ))) +
      4 / deriv ℓ 0 * Real.sqrt (2 * Real.log (8 / delta) / (n : ℝ)) := by
    field_simp [ha.ne', hd0.ne', hgam.ne', hr.ne', hsq_pos.ne', hn_pos.ne', hlog_pos.ne']; ring
  linarith

end Papers.arxiv_2104_11895
