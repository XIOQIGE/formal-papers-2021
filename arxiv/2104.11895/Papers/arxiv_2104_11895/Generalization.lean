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

public import Papers.arxiv_2104_11895.Memorization
public import Papers.arxiv_2104_11895.Landscape
public import Papers.arxiv_2104_11895.GradientDescent
public import PaperLib.Probability.EmpiricalProcess.Basic
public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Rademacher Complexity and Generalization Bounds (`thm::other-gen`, `thm::single-gen`)

Formalization of the entropy-based parameter norm bound, Rademacher contraction for
$\mathcal{F}_c$, uniform PAC generalization over bounded balanced-weight ReLU networks, and the
repaired generalization theorems `thm::other-gen` and `thm::single-gen` from Section 3, Section 4,
and Appendices B and D (`text.tex:538-547, 578-589, 1017-1084, 1288-1305`) of
`arXiv:2104.11895v1`.

## Main declarations

- `Papers.arxiv_2104_11895.negMulLog_le_exp_neg_one`,
  `Papers.arxiv_2104_11895.sum_mul_log_inv_le`: unconditional entropy inequality via
  concavity of `Real.negMulLog`.
- `Papers.arxiv_2104_11895.gradA`,
  `Papers.arxiv_2104_11895.normSq_a_le_of_dual_bound`: second-layer gradient and parameter
  norm bounds (including quadratic completion eliminating `‖a‖₂`).
- `Papers.arxiv_2104_11895.fcSet`, `Papers.arxiv_2104_11895.clampUnit`,
  `Papers.arxiv_2104_11895.signY`, `Papers.arxiv_2104_11895.lossDerivCenteredClass`:
  norm-constrained ReLU class $\mathcal{F}_c$ and centered loss-derivative class $\mathcal{G}_c$.
- `Papers.arxiv_2104_11895.hasCountablePointwiseDense_lossDerivCenteredClass`,
  `Papers.arxiv_2104_11895.absEmpiricalRademacherComplexity_fcSet_le`,
  `Papers.arxiv_2104_11895.absPopulationRademacherComplexity_lossDerivCenteredClass_le`,
  `Papers.arxiv_2104_11895.pac_generalization_fc`: pointwise-separability, Rademacher
  complexity bound `2 c / √n` (without `(d - r + 1)` dependence), and PAC bound on
  $\mathcal{F}_c$.
- `Papers.arxiv_2104_11895.other_gen_fixed`,
  `Papers.arxiv_2104_11895.other_gen_uniform`,
  `Papers.arxiv_2104_11895.single_gen_repaired`,
  `Papers.arxiv_2104_11895.single_gen_of_dataDistribution`: repaired Theorems `thm::other-gen`
  and `thm::single-gen`, plus distribution-level corollary via Hoeffding.
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Metric Set Filter Topology Finset

namespace Papers.arxiv_2104_11895

/-! ### 1. Entropy Inequality and Parameter Norm Bound -/

/-- Unconditional upper bound `u * log (1 / u) ≤ exp (-1)` for all `u ≥ 0`. -/
theorem negMulLog_le_exp_neg_one (u : ℝ) (hu : 0 ≤ u) :
    u * Real.log (1 / u) ≤ Real.exp (-1) := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · simp [Real.exp_nonneg]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hu_pos)
    rw [Real.log_div (Real.exp_ne_zero _) hu_pos.ne', Real.log_exp] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hu_pos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hu_pos.ne', mul_one] at hmul
    rw [one_div, Real.log_inv]
    linarith

/-- Unconditional Jensen bound on `∑ i, p i * log (1 / p i)` without any threshold restriction
`(C + 2 E) / (γ n) ≤ exp (-1)` or `γ ≤ C + 2 E`. -/
theorem sum_mul_log_inv_le {n : ℕ} (hn : 0 < n) {B : ℝ} (hB : 0 ≤ B)
    {p : Fin n → ℝ} (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin n, p i ≤ B) :
    ∑ i : Fin n, p i * Real.log (1 / p i) ≤ B * Real.log (n : ℝ) + Real.exp (-1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hconv : ∀ u : ℝ, u * Real.log (1 / u) = Real.negMulLog u := fun u ↦ by
    rw [Real.negMulLog_def, one_div, Real.log_inv]; ring
  simp_rw [hconv]
  set S : ℝ := ∑ i : Fin n, p i
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun i _ ↦ hp i) with hS0 | hS_pos
  · have hp0 : ∀ i : Fin n, p i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hp k).mp hS0.symm i (Finset.mem_univ i)
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    simp only [hp0, Real.negMulLog_zero, Finset.sum_const_zero]
    positivity
  · have hjensen := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ)
      (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hn_pos.ne'])
      (fun i _ ↦ hp i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have hj_mul := mul_le_mul_of_nonneg_left hjensen hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hj_mul
    have hrhs : (n : ℝ) * Real.negMulLog ((n : ℝ)⁻¹ * S) =
        S * Real.log (n : ℝ) + S * Real.log (1 / S) := by
      rw [Real.negMulLog_def]; dsimp only
      rw [one_div, Real.log_inv, Real.log_mul (inv_ne_zero hn_pos.ne') hS_pos.ne', Real.log_inv]
      field_simp [hn_pos.ne']; ring
    rw [hrhs] at hj_mul
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    linarith [mul_le_mul_of_nonneg_right hsum hlogn, negMulLog_le_exp_neg_one S hS_pos.le]

/-- Second-layer gradient component `∂_{a_j} L_n(θ; λ)` of `empiricalLoss ℓ φ x y lam θ`. -/
@[nolint defsWithUnderscore]
def gradA {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (θ : NetParams d m) (j : Fin m) : ℝ :=
  lam j * θ.a j - ∑ i : Fin n,
    deriv ℓ (-(y i * reluNet φ θ (x i))) * y i * relu ⟪θ.w j, maskProd (x i) (φ j.1)⟫_ℝ

lemma gradA_def {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (θ : NetParams d m) (j : Fin m) :
    gradA ℓ φ x y lam θ j = lam j * θ.a j - ∑ i : Fin n,
      deriv ℓ (-(y i * reluNet φ θ (x i))) * y i * relu ⟪θ.w j, maskProd (x i) (φ j.1)⟫_ℝ := by
  rw [gradA]

@[simp]
lemma gradA_apply {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (θ : NetParams d m) (j : Fin m) :
    gradA ℓ φ x y lam θ j = lam j * θ.a j - ∑ i : Fin n,
      deriv ℓ (-(y i * reluNet φ θ (x i))) * y i * relu ⟪θ.w j, maskProd (x i) (φ j.1)⟫_ℝ := by
  rw [gradA]

/-- At every local minimum `θstar` of `empiricalLoss`, `gradA` vanishes identically. -/
theorem gradA_eq_zero_of_localMin {d n m : ℕ} {ℓ : ℝ → ℝ} {a : ℝ} {φ : ℕ → Fin d → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {lam : Fin m → ℝ}
    {θstar : NetParams d m} (hℓ : LossAssumptions ℓ a)
    (hmin : IsLocalMin (empiricalLoss ℓ φ x y lam) θstar) (j : Fin m) :
    gradA ℓ φ x y lam θstar j = 0 := by
  have hstat := localMin_deriv_a_eq_zero hℓ hmin j
  rw [gradA_def]
  have hsum : (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θstar (x i))) *
      (-(y i * relu ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ))) =
      -(∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θstar (x i))) * y i *
        relu ⟪θstar.w j, maskProd (x i) (φ j.1)⟫_ℝ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Relation `balancedGrad = 2 * gradA` at balanced parameters `mkBalancedParams a u`. -/
theorem gradA_mkBalancedParams_eq_half_balancedGrad {d n m : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (lam : Fin m → ℝ)
    (u : Fin m → EuclideanSpace ℝ (Fin d)) (a : Fin m → ℝ) (j : Fin m) :
    balancedGrad ℓ φ x y lam u a j = 2 * gradA ℓ φ x y lam (mkBalancedParams a u) j := by
  rw [balancedGrad_apply, gradA_apply, mkBalancedParams_a, mkBalancedParams_w]
  have hsum : (∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
      (-y i) * relu (a j * ⟪u j, maskProd (x i) (φ j.1)⟫_ℝ)) =
      -(∑ i : Fin n, deriv ℓ (-(y i * reluNet φ (mkBalancedParams a u) (x i))) *
        y i * relu ⟪a j • u j, maskProd (x i) (φ j.1)⟫_ℝ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left]; ring
  rw [hsum]; ring

/-- Repaired parameter norm bound (`text.tex:1017-1052`) under a dual correlation bound `≤ C`
and second-layer gradient bound `‖gradA‖₂ ≤ eps_g`: gives both the Cauchy–Schwarz bound with
`‖a‖₂` and the `‖a‖₂`-free bound obtained by quadratic completion. -/
theorem normSq_a_le_of_dual_bound {d r n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    {φ : ℕ → Fin d → ℝ} {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {lam : Fin m → ℝ} {E gamma lambda0 eps_g C : ℝ} {θ : NetParams d m}
    (hn : 0 < n) (hℓ : LossAssumptions ℓ a_loss) (hφ : IsPeriodicMaskSeries d r φ)
    (hdata : DatasetAssumptions φ x y E gamma) (hlam0 : 0 < lambda0)
    (hlam : ∀ j : Fin m, lambda0 / 2 ≤ lam j)
    (hgrad : ‖WithLp.toLp 2 (gradA ℓ φ x y lam θ)‖ ≤ eps_g)
    (hdual : ∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i *
        relu ⟪u, maskProd (x i) (φ s.1)⟫_ℝ| ≤ C) :
    (∑ j : Fin m, θ.a j ^ 2 ≤ (2 / lambda0) *
      (((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss +
        eps_g * ‖WithLp.toLp 2 θ.a‖)) ∧
    (∑ j : Fin m, θ.a j ^ 2 ≤ (4 / lambda0) *
      (((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) +
        (2 * eps_g / lambda0) ^ 2) := by
  let p : Fin n → ℝ := fun i ↦ deriv ℓ (-(y i * reluNet φ θ (x i)))
  have hp_nn : ∀ i : Fin n, 0 ≤ p i := fun i ↦ hℓ.deriv_nonneg _
  have hp_sum : ∑ i : Fin n, p i ≤ (C + 2 * E) / gamma :=
    lossDerivSum_le_of_dual_bound hφ hℓ hdata hdual
  have hB_nn : 0 ≤ (C + 2 * E) / gamma := (Finset.sum_nonneg fun i _ ↦ hp_nn i).trans hp_sum
  have h_pt : ∀ i : Fin n, p i * (y i * reluNet φ θ (x i)) ≤
      (p i * Real.log (1 / p i)) / a_loss := fun i ↦ by
    rcases eq_or_lt_of_le (hp_nn i) with hp0 | hp_pos
    · simp [← hp0]
    · have hlog : Real.log (p i) ≤ a_loss * -(y i * reluNet φ θ (x i)) := by
        simpa [Real.log_exp] using
          Real.log_le_log hp_pos (hℓ.deriv_le_exp (-(y i * reluNet φ θ (x i))))
      have hdiv : y i * reluNet φ θ (x i) ≤ Real.log (1 / p i) / a_loss := by
        rw [one_div, Real.log_inv, le_div_iff₀ hℓ.a_pos]; linarith
      calc p i * (y i * reluNet φ θ (x i))
          ≤ p i * (Real.log (1 / p i) / a_loss) := mul_le_mul_of_nonneg_left hdiv hp_pos.le
        _ = (p i * Real.log (1 / p i)) / a_loss := by ring
  have h_loss_sum : ∑ i : Fin n, p i * (y i * reluNet φ θ (x i)) ≤
      ((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss := by
    calc ∑ i : Fin n, p i * (y i * reluNet φ θ (x i))
        ≤ (∑ i : Fin n, p i * Real.log (1 / p i)) / a_loss := by
          rw [Finset.sum_div]; exact Finset.sum_le_sum fun i _ ↦ h_pt i
      _ ≤ ((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss :=
          div_le_div_of_nonneg_right (sum_mul_log_inv_le hn hB_nn hp_nn hp_sum) hℓ.a_pos.le
  have hgrad_inner : ∑ j : Fin m, θ.a j * gradA ℓ φ x y lam θ j =
      (∑ j : Fin m, lam j * θ.a j ^ 2) - ∑ i : Fin n, p i * (y i * reluNet φ θ (x i)) := by
    have hsplit : ∑ j : Fin m, θ.a j * gradA ℓ φ x y lam θ j =
        (∑ j : Fin m, lam j * θ.a j ^ 2) - ∑ j : Fin m, ∑ i : Fin n,
          p i * y i * (θ.a j * relu ⟪θ.w j, maskProd (x i) (φ j.1)⟫_ℝ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [gradA_apply, mul_sub, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun i _ ↦ by dsimp [p]; ring
    rw [hsplit, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [reluNet_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs : ∑ j : Fin m, θ.a j * gradA ℓ φ x y lam θ j ≤ eps_g * ‖WithLp.toLp 2 θ.a‖ := by
    have h_eq : ⟪WithLp.toLp 2 θ.a, WithLp.toLp 2 (gradA ℓ φ x y lam θ)⟫_ℝ =
        ∑ j : Fin m, θ.a j * gradA ℓ φ x y lam θ j := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← h_eq]
    calc ⟪WithLp.toLp 2 θ.a, WithLp.toLp 2 (gradA ℓ φ x y lam θ)⟫_ℝ
        ≤ |⟪WithLp.toLp 2 θ.a, WithLp.toLp 2 (gradA ℓ φ x y lam θ)⟫_ℝ| := le_abs_self _
      _ ≤ ‖WithLp.toLp 2 θ.a‖ * ‖WithLp.toLp 2 (gradA ℓ φ x y lam θ)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ eps_g * ‖WithLp.toLp 2 θ.a‖ := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgrad (norm_nonneg _)
  have hlam_sum : (lambda0 / 2) * ∑ j : Fin m, θ.a j ^ 2 ≤ ∑ j : Fin m, lam j * θ.a j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hlam j) (sq_nonneg _)
  have hmain : (lambda0 / 2) * ∑ j : Fin m, θ.a j ^ 2 ≤
      ((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss +
        eps_g * ‖WithLp.toLp 2 θ.a‖ := by linarith
  have hfirst : ∑ j : Fin m, θ.a j ^ 2 ≤ (2 / lambda0) *
      (((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss +
        eps_g * ‖WithLp.toLp 2 θ.a‖) := by
    have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 2 / lambda0)
    have hid : (2 / lambda0) * ((lambda0 / 2) * ∑ j : Fin m, θ.a j ^ 2) =
        ∑ j : Fin m, θ.a j ^ 2 := by field_simp [hlam0.ne']
    rwa [hid] at hmul
  refine ⟨hfirst, ?_⟩
  set R : ℝ := ‖WithLp.toLp 2 θ.a‖
  have hR_sq : R ^ 2 = ∑ j : Fin m, θ.a j ^ 2 := by
    dsimp [R]; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [← hR_sq] at hfirst ⊢
  set K : ℝ := ((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss
  have h1 : R ^ 2 ≤ (2 / lambda0) * K + (2 * eps_g / lambda0) * R := by
    calc R ^ 2 ≤ (2 / lambda0) * (K + eps_g * R) := hfirst
      _ = (2 / lambda0) * K + (2 * eps_g / lambda0) * R := by ring
  have hcomp : 0 ≤ R ^ 2 - 2 * (2 * eps_g / lambda0) * R + (2 * eps_g / lambda0) ^ 2 := by
    nlinarith [sq_nonneg (R - 2 * eps_g / lambda0)]
  have h2 : 2 * ((2 / lambda0) * K) = (4 / lambda0) * K := by ring
  linarith [h1, hcomp, h2]

/-! ### 2. Rademacher Complexity and PAC Generalization on `ℱ_c` -/

/-- Norm-constrained two-layer ReLU function class `ℱ_c` (`text.tex:1055`). -/
@[nolint defsWithUnderscore]
def fcSet (d : ℕ) (φ : ℕ → Fin d → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ (m : ℕ) (θ : NetParams d m),
    (∑ j : Fin m, θ.a j ^ 2 ≤ c) ∧ (∀ j : Fin m, ‖θ.w j‖ ≤ |θ.a j|) ∧ f = reluNet φ θ}

lemma fcSet_def (d : ℕ) (φ : ℕ → Fin d → ℝ) (c : ℝ) :
    fcSet d φ c = {f | ∃ (m : ℕ) (θ : NetParams d m),
      (∑ j : Fin m, θ.a j ^ 2 ≤ c) ∧ (∀ j : Fin m, ‖θ.w j‖ ≤ |θ.a j|) ∧
      f = reluNet φ θ} := by
  rw [fcSet]

@[simp]
lemma mem_fcSet_iff {d : ℕ} {φ : ℕ → Fin d → ℝ} {c : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ fcSet d φ c ↔ ∃ (m : ℕ) (θ : NetParams d m),
      (∑ j : Fin m, θ.a j ^ 2 ≤ c) ∧ (∀ j : Fin m, ‖θ.w j‖ ≤ |θ.a j|) ∧
      f = reluNet φ θ := by
  rw [fcSet_def]; rfl

lemma zero_mem_fcSet {d : ℕ} (φ : ℕ → Fin d → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ fcSet d φ c :=
  ⟨0, ⟨0, 0⟩, by simpa using hc, fun j ↦ j.elim0, by ext x; simp [reluNet_def]⟩

lemma abs_le_of_mem_fcSet {d : ℕ} {φ : ℕ → Fin d → ℝ} (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {c : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : f ∈ fcSet d φ c)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) : |f x| ≤ c := by
  rcases mem_fcSet_iff.mp hf with ⟨m, θ, hsum, hw, rfl⟩
  rw [reluNet_def]
  calc |∑ j : Fin m, θ.a j * relu ⟪θ.w j, maskProd x (φ j.1)⟫_ℝ|
      ≤ ∑ j : Fin m, |θ.a j| * relu ⟪θ.w j, maskProd x (φ j.1)⟫_ℝ :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (relu_nonneg _)])
    _ ≤ ∑ j : Fin m, θ.a j ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hrelu : relu ⟪θ.w j, maskProd x (φ j.1)⟫_ℝ ≤ |θ.a j| :=
          (relu_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ((mul_le_mul (hw j)
            ((norm_maskProd_le x (φ j.1) (hφ j.1)).trans hx) (norm_nonneg _)
            (abs_nonneg _)).trans_eq (mul_one _)))
        calc |θ.a j| * relu ⟪θ.w j, maskProd x (φ j.1)⟫_ℝ
            ≤ |θ.a j| * |θ.a j| := mul_le_mul_of_nonneg_left hrelu (abs_nonneg _)
          _ = θ.a j ^ 2 := by rw [← sq, sq_abs]
    _ ≤ c := hsum

/-- Unit-ball clamping map `x ↦ if ‖x‖ ≤ 1 then x else 0` ensuring uniform boundedness
everywhere on `EuclideanSpace ℝ (Fin d)`. -/
@[nolint defsWithUnderscore]
def clampUnit {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if ‖x‖ ≤ 1 then x else 0

lemma clampUnit_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    clampUnit x = if ‖x‖ ≤ 1 then x else 0 := by
  rw [clampUnit]

@[simp]
lemma clampUnit_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    clampUnit x = if ‖x‖ ≤ 1 then x else 0 := by
  rw [clampUnit]

lemma norm_clampUnit_le {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : ‖clampUnit x‖ ≤ 1 := by
  rw [clampUnit_apply]; split_ifs with hx <;> simp [*]

lemma clampUnit_eq_self {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    clampUnit x = x := by
  rw [clampUnit_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

lemma measurable_clampUnit {d : ℕ} : Measurable (clampUnit (d := d)) := by
  rw [show (clampUnit (d := d)) = fun x ↦ if ‖x‖ ≤ 1 then x else 0 from funext clampUnit_apply]
  exact Measurable.ite (isClosed_le continuous_norm continuous_const).measurableSet
    measurable_id measurable_const

/-- Binary-label clamping map `y ↦ if y = 1 ∨ y = -1 then y else 0`. -/
@[nolint defsWithUnderscore]
def signY (y : ℝ) : ℝ := if y = 1 ∨ y = -1 then y else 0

lemma signY_def (y : ℝ) : signY y = if y = 1 ∨ y = -1 then y else 0 := by
  rw [signY]

@[simp]
lemma signY_apply (y : ℝ) : signY y = if y = 1 ∨ y = -1 then y else 0 := by
  rw [signY]

lemma abs_signY_le (y : ℝ) : |signY y| ≤ 1 := by
  rw [signY_apply]; split_ifs with hy
  · rcases hy with rfl | rfl <;> norm_num
  · simp

lemma signY_eq_self {y : ℝ} (hy : y = 1 ∨ y = -1) : signY y = y := by
  rw [signY_apply]; exact ite_eq_left_iff.mpr fun h ↦ absurd hy h

lemma measurable_signY : Measurable signY := by
  have hset : MeasurableSet ({1, -1} : Set ℝ) :=
    (Set.finite_insert.mpr (Set.finite_singleton _)).measurableSet
  rw [show signY = fun y ↦ if y ∈ ({1, -1} : Set ℝ) then y else 0 by
    ext y; simp [signY_apply]]
  exact Measurable.ite hset measurable_id measurable_const

/-- Centered loss-derivative function class `𝒢_c` over `EuclideanSpace ℝ (Fin d) × ℝ`. -/
@[nolint defsWithUnderscore]
def lossDerivCenteredClass {d : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :=
  {fun xy ↦ (deriv ℓ (-(signY xy.2 * f (clampUnit xy.1))) - deriv ℓ 0) / deriv ℓ 0 |
    f ∈ fcSet d φ c}

lemma lossDerivCenteredClass_def {d : ℕ} (ℓ : ℝ → ℝ) (φ : ℕ → Fin d → ℝ) (c : ℝ) :
    lossDerivCenteredClass ℓ φ c =
      {fun xy ↦ (deriv ℓ (-(signY xy.2 * f (clampUnit xy.1))) - deriv ℓ 0) / deriv ℓ 0 |
        f ∈ fcSet d φ c} := by
  rw [lossDerivCenteredClass]

@[simp]
lemma mem_lossDerivCenteredClass_iff {d : ℕ} {ℓ : ℝ → ℝ} {φ : ℕ → Fin d → ℝ} {c : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} :
    g ∈ lossDerivCenteredClass ℓ φ c ↔ ∃ f ∈ fcSet d φ c,
      (fun xy ↦ (deriv ℓ (-(signY xy.2 * f (clampUnit xy.1))) - deriv ℓ 0) / deriv ℓ 0) = g := by
  rw [lossDerivCenteredClass_def]; rfl

private lemma hasCountablePointwiseDense_iUnion {α : Type*}
    {ℱ : ℕ → Set (α → ℝ)} (hℱ : ∀ m, HasCountablePointwiseDense (ℱ m)) :
    HasCountablePointwiseDense (⋃ m, ℱ m) := by
  choose ℱ₀ hsub hcnt hlim using fun m ↦ (hasCountablePointwiseDense_def (ℱ m)).mp (hℱ m)
  rw [hasCountablePointwiseDense_def]
  refine ⟨⋃ m, ℱ₀ m, Set.iUnion_mono hsub, Set.countable_iUnion hcnt, fun f hf ↦ ?_⟩
  rcases Set.mem_iUnion.mp hf with ⟨m, hm⟩
  obtain ⟨u, hu, htu⟩ := hlim m f hm
  exact ⟨u, fun k ↦ Set.mem_iUnion.mpr ⟨m, hu k⟩, htu⟩

/-- `lossDerivCenteredClass ℓ φ c` admits a countable pointwise-dense subclass via countable
union over network widths `m : ℕ`. -/
theorem hasCountablePointwiseDense_lossDerivCenteredClass {d : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hℓ : LossAssumptions ℓ a_loss) (φ : ℕ → Fin d → ℝ) (c : ℝ) :
    HasCountablePointwiseDense (lossDerivCenteredClass ℓ φ c) := by
  let Θ (m : ℕ) :=
    WithLp 2 (EuclideanSpace ℝ (Fin m) × PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d)))
  let S (m : ℕ) : Set (Θ m) :=
    {p | (∑ j : Fin m, (NetParams.ofProd p).a j ^ 2 ≤ c) ∧
      ∀ j : Fin m, ‖(NetParams.ofProd p).w j‖ ≤ |(NetParams.ofProd p).a j|}
  let Φ (m : ℕ) (p : Θ m) (xy : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
    (deriv ℓ (-(signY xy.2 * reluNet φ (NetParams.ofProd p) (clampUnit xy.1))) -
      deriv ℓ 0) / deriv ℓ 0
  have heq : lossDerivCenteredClass ℓ φ c = ⋃ m : ℕ, Φ m '' S m := by
    ext g
    simp only [mem_lossDerivCenteredClass_iff, mem_fcSet_iff, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨f, ⟨m, θ, hsum, hw, rfl⟩, rfl⟩
      exact ⟨m, θ.toProd, ⟨by simpa using hsum, by simpa using hw⟩, by ext xy; simp [Φ]⟩
    · rintro ⟨m, p, ⟨hsum, hw⟩, rfl⟩
      exact ⟨reluNet φ (NetParams.ofProd p), ⟨m, NetParams.ofProd p, hsum, hw, rfl⟩, rfl⟩
  rw [heq]
  refine hasCountablePointwiseDense_iUnion fun m ↦
    hasCountablePointwiseDense_image_of_continuous (S m) (Φ m) fun xy ↦ ?_
  have hof : Continuous (NetParams.ofProd (d := d) (m := m)) :=
    NetParams.isInducing_toProd.continuous_iff.mpr continuous_id
  have hnet : Continuous fun p : Θ m ↦ reluNet φ (NetParams.ofProd p) (clampUnit xy.1) :=
    (continuous_reluNet_param φ (clampUnit xy.1)).comp hof
  exact ((hℓ.deriv_lipschitz.continuous.comp
    ((continuous_const.mul hnet).neg)).sub continuous_const).div_const _

private lemma measurable_mem_lossDerivCenteredClass {d : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hℓ : LossAssumptions ℓ a_loss) (φ : ℕ → Fin d → ℝ) {c : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : g ∈ lossDerivCenteredClass ℓ φ c) :
    Measurable g := by
  rcases mem_lossDerivCenteredClass_iff.mp hg with ⟨f, hf, rfl⟩
  rcases mem_fcSet_iff.mp hf with ⟨m, θ, _, _, rfl⟩
  have hf_meas : Measurable (fun xy : EuclideanSpace ℝ (Fin d) × ℝ ↦
      reluNet φ θ (clampUnit xy.1)) :=
    (continuous_reluNet_input φ θ).measurable.comp (measurable_clampUnit.comp measurable_fst)
  exact ((hℓ.deriv_lipschitz.continuous.measurable.comp
    (((measurable_signY.comp measurable_snd).mul hf_meas).neg)).sub
    measurable_const).div_const _

private lemma abs_mem_lossDerivCenteredClass_le {d : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hℓ : LossAssumptions ℓ a_loss) (φ : ℕ → Fin d → ℝ) {c : ℝ}
    {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hg : g ∈ lossDerivCenteredClass ℓ φ c)
    (xy : EuclideanSpace ℝ (Fin d) × ℝ) : |g xy| ≤ 1 / deriv ℓ 0 := by
  rcases mem_lossDerivCenteredClass_iff.mp hg with ⟨f, _, rfl⟩
  dsimp only
  rw [abs_div, abs_of_pos hℓ.deriv_zero_pos, div_le_div_iff_of_pos_right hℓ.deriv_zero_pos]
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [hℓ.deriv_nonneg (-(signY xy.2 * f (clampUnit xy.1))), hℓ.deriv_le_one 0]
  · linarith [hℓ.deriv_le_one (-(signY xy.2 * f (clampUnit xy.1))), hℓ.deriv_nonneg 0]

private lemma expect_pi_units_congr {n : ℕ} (d₁ d₂ : DecidableEq (Fin n))
    (f : (Fin n → ℤˣ) → ℝ) :
    @Finset.expect (Fin n → ℤˣ) ℝ _ _ (@Finset.univ _ (@Pi.instFintype _ _ d₁ _ _)) f =
      @Finset.expect (Fin n → ℤˣ) ℝ _ _ (@Finset.univ _ (@Pi.instFintype _ _ d₂ _ _)) f := by
  congr 1; ext; simp

private lemma expect_sign_prod_eq_ite {n : ℕ} [DecidableEq (Fin n)] (i k : Fin n) :
    (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε k : ℤ) : ℝ)) = if i = k then 1 else 0 := by
  split_ifs with hik
  · subst hik
    have hone : ∀ ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp_rw [hone]; exact Finset.expect_const Finset.univ_nonempty 1
  · let flip : (Fin n → ℤˣ) ≃ (Fin n → ℤˣ) :=
      { toFun := fun ε ↦ Function.update ε i (-ε i)
        invFun := fun ε ↦ Function.update ε i (-ε i)
        left_inv := fun ε ↦ by ext j; by_cases hj : j = i <;> simp [hj]
        right_inv := fun ε ↦ by ext j; by_cases hj : j = i <;> simp [hj] }
    have hneg : (𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε k : ℤ) : ℝ)) =
        -(𝔼 ε : Fin n → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε k : ℤ) : ℝ)) := by
      rw [← Finset.expect_neg_distrib]
      refine Fintype.expect_equiv flip _ _ fun ε ↦ ?_
      dsimp [flip]; rw [Function.update_self, Function.update_of_ne (Ne.symm hik)]
      simp [neg_mul]
    linarith

private lemma expect_norm_sum_rademacher_le_sqrt {d n : ℕ} [DecidableEq (Fin n)]
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ ≤ 1) :
    (𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • x i‖) ≤ Real.sqrt (n : ℝ) := by
  let S : (Fin n → ℤˣ) → ℝ := fun ε ↦ ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • x i‖
  have hsq_exp : (𝔼 ε : Fin n → ℤˣ, S ε ^ 2) ≤ (n : ℝ) := by
    have hnorm_sq : ∀ ε : Fin n → ℤˣ, S ε ^ 2 =
        ∑ i : Fin n, ∑ k : Fin n, (((ε i : ℤ) : ℝ) * ((ε k : ℤ) : ℝ)) * ⟪x i, x k⟫_ℝ :=
      fun ε ↦ by
        dsimp [S]; rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hnorm_sq]; rw [Finset.expect_sum_comm]
    simp_rw [Finset.expect_sum_comm, ← Finset.expect_mul, expect_sign_prod_eq_ite]
    have hdiag : (∑ i : Fin n, ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * ⟪x i, x k⟫_ℝ) =
        ∑ i : Fin n, ‖x i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdiag]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ by nlinarith [hx i, norm_nonneg (x i)]
      _ = (n : ℝ) := by simp
  have hN_pos : (0 : ℝ) < (Fintype.card (Fin n → ℤˣ) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hjensen : (𝔼 ε : Fin n → ℤˣ, S ε) ^ 2 ≤ 𝔼 ε : Fin n → ℤˣ, S ε ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
      div_le_div_iff₀ (pow_pos hN_pos 2) hN_pos]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → ℤˣ))) (f := S)
    rw [Finset.card_univ] at hcs
    calc (∑ ε : Fin n → ℤˣ, S ε) ^ 2 * (Fintype.card (Fin n → ℤˣ) : ℝ)
        ≤ ((Fintype.card (Fin n → ℤˣ) : ℝ) * ∑ ε : Fin n → ℤˣ, S ε ^ 2) *
            (Fintype.card (Fin n → ℤˣ) : ℝ) := mul_le_mul_of_nonneg_right hcs hN_pos.le
      _ = (∑ ε : Fin n → ℤˣ, S ε ^ 2) * (Fintype.card (Fin n → ℤˣ) : ℝ) ^ 2 := by ring
  have hexp_nn : 0 ≤ 𝔼 ε : Fin n → ℤˣ, S ε := Finset.expect_nonneg fun _ _ ↦ norm_nonneg _
  simpa only [Real.sqrt_sq hexp_nn] using Real.sqrt_le_sqrt (hjensen.trans hsq_exp)

private lemma inner_maskProd_comm {d : ℕ} (v x : EuclideanSpace ℝ (Fin d)) (φ : Fin d → ℝ) :
    ⟪v, maskProd x φ⟫_ℝ = ⟪maskProd v φ, x⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, maskProd_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma absEmpiricalRademacherComplexity_reluUnit_le {d n : ℕ} (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ ≤ 1) :
    absEmpiricalRademacherComplexity
      {g : EuclideanSpace ℝ (Fin d) → ℝ |
        ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 ∧ g = fun v ↦ relu ⟪u, v⟫_ℝ} x ≤
      2 / Real.sqrt (n : ℝ) := by
  let ℒ : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
    {f | ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 ∧ f = fun v ↦ ⟪u, v⟫_ℝ}
  have himg : {g : EuclideanSpace ℝ (Fin d) → ℝ |
      ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 ∧ g = fun v ↦ relu ⟪u, v⟫_ℝ} =
      (fun f v ↦ relu (f v)) '' ℒ := by
    ext g; simp only [Set.mem_ofPred_eq, Set.mem_image, ℒ]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨fun v ↦ ⟪u, v⟫_ℝ, ⟨u, hu, rfl⟩, h.symm⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h.symm⟩⟩
  rw [himg]
  have hbdd : ∃ C : ℝ, ∀ f ∈ ℒ, ∀ i : Fin n, |f (x i)| ≤ C := ⟨1, by
    rintro _ ⟨u, hu, rfl⟩ i
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hu (hx i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))⟩
  have hcontr := absEmpiricalRademacherComplexity_comp_lipschitz_le hbdd zero_le_one relu
    (fun a b ↦ by simpa only [one_mul] using abs_relu_sub_relu_le a b) relu_zero
  have hℒ_rad : absEmpiricalRademacherComplexity ℒ x ≤ 1 / Real.sqrt (n : ℝ) := by
    rw [absEmpiricalRademacherComplexity_def]
    rw [expect_pi_units_congr (Classical.decEq (Fin n)) (instDecidableEqFin n)]
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ ℒ := ⟨0, by simp, by ext v; simp⟩
    have hε_le : ∀ ε : Fin n → ℤˣ,
        sSup ((fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦
          |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℒ) ≤
          (n : ℝ)⁻¹ * ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • x i‖ := fun ε ↦ by
      refine csSup_le (Set.Nonempty.image _ ⟨0, h0_mem⟩) ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [Fintype.card_fin]; dsimp only
      have hlin : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * ⟪u, x i⟫_ℝ) =
          ⟪u, ∑ i : Fin n, ((ε i : ℤ) : ℝ) • x i⟫_ℝ := by
        rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]
      rw [hlin, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_eq (one_mul _))
    calc (𝔼 ε : Fin n → ℤˣ, sSup ((fun f : EuclideanSpace ℝ (Fin d) → ℝ ↦
            |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * f (x i)|) '' ℒ))
        ≤ (n : ℝ)⁻¹ * 𝔼 ε : Fin n → ℤˣ, ‖∑ i : Fin n, ((ε i : ℤ) : ℝ) • x i‖ := by
          rw [Finset.mul_expect]; exact Finset.expect_le_expect fun ε _ ↦ hε_le ε
      _ ≤ (n : ℝ)⁻¹ * Real.sqrt (n : ℝ) := mul_le_mul_of_nonneg_left
          (expect_norm_sum_rademacher_le_sqrt x hx) (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = 1 / Real.sqrt (n : ℝ) := by
          have hsq : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
          calc (n : ℝ)⁻¹ * Real.sqrt (n : ℝ)
              = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) := by
                rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
            _ = 1 / Real.sqrt (n : ℝ) := by field_simp [hsq]
  exact hcontr.trans ((mul_le_mul_of_nonneg_left hℒ_rad (by norm_num)).trans_eq (by ring))

/-- Empirical Rademacher complexity bound on `{xy ↦ signY xy.2 * f (clampUnit xy.1) | f ∈ fcSet}`
without any spurious `(d - r + 1)` factor (`text.tex:1058-1075`). -/
theorem absEmpiricalRademacherComplexity_fcSet_le {d n : ℕ} (hn : 0 < n)
    {φ : ℕ → Fin d → ℝ} (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1) {c : ℝ} (hc : 0 ≤ c)
    (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :
    absEmpiricalRademacherComplexity
      {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ |
        ∃ f ∈ fcSet d φ c, g = fun xy ↦ signY xy.2 * f (clampUnit xy.1)} z ≤
      2 * c / Real.sqrt (n : ℝ) := by
  let s : Fin n → ℤˣ := fun i ↦ if signY (z i).2 = -1 then -1 else 1
  let x' : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ if signY (z i).2 = 0 then 0 else clampUnit (z i).1
  have hx' : ∀ i : Fin n, ‖x' i‖ ≤ 1 := fun i ↦ by
    dsimp [x']; split_ifs; exacts [by simp, norm_clampUnit_le _]
  have hf_zero : ∀ f ∈ fcSet d φ c, f 0 = 0 := fun f hf ↦ by
    rcases mem_fcSet_iff.mp hf with ⟨m, θ, _, _, rfl⟩
    rw [reluNet_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [show maskProd (0 : EuclideanSpace ℝ (Fin d)) (φ j.1) = 0 by
      ext k; simp [maskProd_apply], inner_zero_right, relu_zero, mul_zero]
  have hflip_term : ∀ (ε : Fin n → ℤˣ) (f : EuclideanSpace ℝ (Fin d) → ℝ),
      f ∈ fcSet d φ c →
      (Fintype.card (Fin n) : ℝ)⁻¹ *
        ∑ i, ((ε i : ℤ) : ℝ) * (signY (z i).2 * f (clampUnit (z i).1)) =
      (Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, (((s * ε) i : ℤ) : ℝ) * f (x' i) := by
    intro ε f hf
    refine congrArg (fun t ↦ (Fintype.card (Fin n) : ℝ)⁻¹ * t) (Finset.sum_congr rfl fun i _ ↦ ?_)
    dsimp [s, x']
    by_cases hy : (z i).2 = 1 ∨ (z i).2 = -1
    · rcases hy with hy1 | hy2
      · simp [signY_apply, hy1]; norm_num
      · simp [signY_apply, hy2]
    · simp [signY_apply, hy, hf_zero f hf]
  have hflip_eq :
      absEmpiricalRademacherComplexity
        {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ |
          ∃ f ∈ fcSet d φ c, g = fun xy ↦ signY xy.2 * f (clampUnit xy.1)} z =
      absEmpiricalRademacherComplexity (fcSet d φ c) x' := by
    rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
    simp_rw [expect_pi_units_congr (Classical.decEq (Fin n)) (instDecidableEqFin n)]
    refine Fintype.expect_equiv (Equiv.mulLeft s) _ _ fun ε ↦ ?_
    congr 1; ext y; constructor
    · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
      exact ⟨f, hf, (congrArg abs (hflip_term ε f hf)).symm⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨fun xy ↦ signY xy.2 * f (clampUnit xy.1), ⟨f, hf, rfl⟩,
        congrArg abs (hflip_term ε f hf)⟩
  rw [hflip_eq]
  let ℛ : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
    {g | ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 ∧ g = fun v ↦ relu ⟪u, v⟫_ℝ}
  have hℛ0 : (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈ ℛ := ⟨0, by simp, by ext v; simp⟩
  have hrad_le : absEmpiricalRademacherComplexity (fcSet d φ c) x' ≤
      c * absEmpiricalRademacherComplexity ℛ x' := by
    rw [absEmpiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
    simp_rw [expect_pi_units_congr (Classical.decEq (Fin n)) (instDecidableEqFin n)]
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    let Sε := sSup ((fun g : EuclideanSpace ℝ (Fin d) → ℝ ↦
      |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x' i)|) '' ℛ)
    have hbdd_ℛ : BddAbove ((fun g : EuclideanSpace ℝ (Fin d) → ℝ ↦
        |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x' i)|) '' ℛ) := ⟨1, by
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      dsimp only
      rw [Fintype.card_fin, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * relu ⟪u, x' i⟫_ℝ|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * relu ⟪u, x' i⟫_ℝ| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr (Nat.cast_nonneg n))
            have hε1 : |((ε i : ℤ) : ℝ)| = 1 := by
              rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
            rw [abs_mul, hε1, one_mul, abs_of_nonneg (relu_nonneg _)]
            exact (relu_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
              ((mul_le_mul hu (hx' i) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))
        _ = 1 := by simp [hn.ne']⟩
    have hsup_nn : 0 ≤ Sε := by
      have h0 : (fun g : EuclideanSpace ℝ (Fin d) → ℝ ↦
          |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * g (x' i)|) 0 = 0 := by simp
      rw [← h0]
      exact le_csSup hbdd_ℛ (Set.mem_image_of_mem _ hℛ0)
    refine csSup_le (Set.Nonempty.image _ ⟨0, zero_mem_fcSet φ hc⟩) ?_
    rintro _ ⟨f, hf, rfl⟩
    rcases mem_fcSet_iff.mp hf with ⟨m, θ, hsum, hw, rfl⟩
    have hswap : (∑ i : Fin n, ((ε i : ℤ) : ℝ) * reluNet φ θ (x' i)) =
        ∑ j : Fin m, θ.a j *
          (∑ i : Fin n, ((ε i : ℤ) : ℝ) * relu ⟪θ.w j, maskProd (x' i) (φ j.1)⟫_ℝ) := by
      calc (∑ i : Fin n, ((ε i : ℤ) : ℝ) * reluNet φ θ (x' i))
          = ∑ i : Fin n, ∑ j : Fin m, ((ε i : ℤ) : ℝ) *
              (θ.a j * relu ⟪θ.w j, maskProd (x' i) (φ j.1)⟫_ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [reluNet_def, Finset.mul_sum]
        _ = ∑ j : Fin m, ∑ i : Fin n, ((ε i : ℤ) : ℝ) *
              (θ.a j * relu ⟪θ.w j, maskProd (x' i) (φ j.1)⟫_ℝ) := Finset.sum_comm
        _ = ∑ j : Fin m, θ.a j *
              (∑ i : Fin n, ((ε i : ℤ) : ℝ) * relu ⟪θ.w j, maskProd (x' i) (φ j.1)⟫_ℝ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
    dsimp only; rw [hswap]
    have hterm : ∀ j : Fin m,
        |(Fintype.card (Fin n) : ℝ)⁻¹ * (θ.a j *
          ∑ i : Fin n, ((ε i : ℤ) : ℝ) * relu ⟪θ.w j, maskProd (x' i) (φ j.1)⟫_ℝ)| ≤
        θ.a j ^ 2 * Sε := fun j ↦ by
      rcases eq_or_ne (θ.a j) 0 with ha0 | ha_ne
      · simp [ha0, norm_le_zero_iff.mp (by simpa [ha0] using hw j)]
      · let v_j : EuclideanSpace ℝ (Fin d) := |θ.a j|⁻¹ • θ.w j
        let u_j : EuclideanSpace ℝ (Fin d) := maskProd v_j (φ j.1)
        have hu_norm : ‖u_j‖ ≤ 1 := (norm_maskProd_le v_j (φ j.1) (hφ j.1)).trans (by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_abs]
          calc |θ.a j|⁻¹ * ‖θ.w j‖ ≤ |θ.a j|⁻¹ * |θ.a j| :=
                mul_le_mul_of_nonneg_left (hw j) (inv_nonneg.mpr (abs_nonneg _))
            _ = 1 := inv_mul_cancel₀ (abs_pos.mpr ha_ne).ne')
        have hw_eq : ∀ i : Fin n,
            relu ⟪θ.w j, maskProd (x' i) (φ j.1)⟫_ℝ = |θ.a j| * relu ⟪u_j, x' i⟫_ℝ := fun i ↦ by
          have hwv : θ.w j = |θ.a j| • v_j := by
            dsimp [v_j]; rw [smul_smul, mul_inv_cancel₀ (abs_pos.mpr ha_ne).ne', one_smul]
          rw [hwv, real_inner_smul_left, relu_mul_nonneg (abs_nonneg _),
            inner_maskProd_comm v_j (x' i) (φ j.1)]
        have hsum_j : (∑ i : Fin n, ((ε i : ℤ) : ℝ) *
            relu ⟪θ.w j, maskProd (x' i) (φ j.1)⟫_ℝ) =
            |θ.a j| * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * relu ⟪u_j, x' i⟫_ℝ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hw_eq i]; ring
        rw [hsum_j]
        have hpull : (Fintype.card (Fin n) : ℝ)⁻¹ * (θ.a j * (|θ.a j| *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * relu ⟪u_j, x' i⟫_ℝ)) =
            (θ.a j * |θ.a j|) * ((Fintype.card (Fin n) : ℝ)⁻¹ *
              ∑ i : Fin n, ((ε i : ℤ) : ℝ) * relu ⟪u_j, x' i⟫_ℝ) := by ring
        rw [hpull, abs_mul, abs_mul, abs_abs, ← sq, sq_abs]
        exact mul_le_mul_of_nonneg_left
          (le_csSup hbdd_ℛ ⟨fun v ↦ relu ⟪u_j, v⟫_ℝ, ⟨u_j, hu_norm, rfl⟩, rfl⟩)
          (sq_nonneg _)
    calc |(Fintype.card (Fin n) : ℝ)⁻¹ * ∑ j : Fin m, θ.a j *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * relu ⟪θ.w j, maskProd (x' i) (φ j.1)⟫_ℝ|
        = |∑ j : Fin m, (Fintype.card (Fin n) : ℝ)⁻¹ * (θ.a j *
            ∑ i : Fin n, ((ε i : ℤ) : ℝ) * relu ⟪θ.w j, maskProd (x' i) (φ j.1)⟫_ℝ)| := by
          rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin m, θ.a j ^ 2 * Sε :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hterm j)
      _ = (∑ j : Fin m, θ.a j ^ 2) * Sε := (Finset.sum_mul _ _ _).symm
      _ ≤ c * Sε := mul_le_mul_of_nonneg_right hsum hsup_nn
  calc absEmpiricalRademacherComplexity (fcSet d φ c) x'
      ≤ c * absEmpiricalRademacherComplexity ℛ x' := hrad_le
    _ ≤ c * (2 / Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (absEmpiricalRademacherComplexity_reluUnit_le hn x' hx') hc
    _ = 2 * c / Real.sqrt (n : ℝ) := by ring

/-- Two-sided population Rademacher complexity of `lossDerivCenteredClass ℓ φ c` is at most
`4 * c / (deriv ℓ 0 * √n)`. -/
theorem absPopulationRademacherComplexity_lossDerivCenteredClass_le {d n : ℕ} (hn : 0 < n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    (P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) [IsProbabilityMeasure P]
    {c : ℝ} (hc : 0 ≤ c) :
    absPopulationRademacherComplexity (Fin n) P (lossDerivCenteredClass ℓ φ c) ≤
      4 * c / (deriv ℓ 0 * Real.sqrt (n : ℝ)) := by
  let 𝒮_c : Set (EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :=
    {g | ∃ f ∈ fcSet d φ c, g = fun xy ↦ signY xy.2 * f (clampUnit xy.1)}
  let φ_ℓ : ℝ → ℝ := fun t ↦ (deriv ℓ (-t) - deriv ℓ 0) / deriv ℓ 0
  have himg : lossDerivCenteredClass ℓ φ c = (fun g xy ↦ φ_ℓ (g xy)) '' 𝒮_c := by
    ext g
    simp only [mem_lossDerivCenteredClass_iff, Set.mem_image, Set.mem_ofPred_eq, 𝒮_c, φ_ℓ]
    exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨_, ⟨f, hf, rfl⟩, h⟩, fun ⟨_, ⟨f, hf, rfl⟩, h⟩ ↦ ⟨f, hf, h⟩⟩
  have hbdd_𝒮 : ∀ (z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ),
      ∃ C : ℝ, ∀ g ∈ 𝒮_c, ∀ i : Fin n, |g (z i)| ≤ C := fun z ↦ ⟨c, by
    rintro _ ⟨f, hf, rfl⟩ i; dsimp only; rw [abs_mul]
    exact (mul_le_mul (abs_signY_le _) (abs_le_of_mem_fcSet hφ hf (norm_clampUnit_le _))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul c)⟩
  have hφ_lip : ∀ a b : ℝ, |φ_ℓ a - φ_ℓ b| ≤ (1 / deriv ℓ 0) * |a - b| := fun a b ↦ by
    dsimp [φ_ℓ]
    rw [show (deriv ℓ (-a) - deriv ℓ 0) / deriv ℓ 0 - (deriv ℓ (-b) - deriv ℓ 0) / deriv ℓ 0 =
        (deriv ℓ (-a) - deriv ℓ (-b)) / deriv ℓ 0 by ring, abs_div,
      abs_of_pos hℓ.deriv_zero_pos, one_div, inv_mul_eq_div,
      div_le_div_iff_of_pos_right hℓ.deriv_zero_pos]
    have h1 := hℓ.deriv_lipschitz.norm_sub_le (-a) (-b)
    rw [NNReal.coe_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      show -a - -b = -(a - b) by ring, abs_neg] at h1
    exact h1
  have hpt : ∀ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
      absEmpiricalRademacherComplexity (lossDerivCenteredClass ℓ φ c) z ≤
        4 * c / (deriv ℓ 0 * Real.sqrt (n : ℝ)) := fun z ↦ by
    rw [himg]
    have h1 := absEmpiricalRademacherComplexity_comp_lipschitz_le (hbdd_𝒮 z)
      (div_nonneg zero_le_one hℓ.deriv_zero_pos.le) φ_ℓ hφ_lip (by simp [φ_ℓ]) (x := z)
    have h2 := absEmpiricalRademacherComplexity_fcSet_le hn hφ hc z
    have hle := mul_le_mul_of_nonneg_left h2
      (mul_nonneg zero_le_two (div_nonneg zero_le_one hℓ.deriv_zero_pos.le))
    exact h1.trans (hle.trans_eq (by ring))
  obtain ⟨𝒢₀, hsub, _, hlim⟩ := hasCountablePointwiseDense_lossDerivCenteredClass hℓ φ c
  have hbdd_c : ∀ g ∈ lossDerivCenteredClass ℓ φ c, ∀ xy, |g xy| ≤ 1 / deriv ℓ 0 :=
    fun g hg xy ↦ abs_mem_lossDerivCenteredClass_le hℓ φ hg xy
  rw [absPopulationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub hbdd_c hlim,
    absPopulationRademacherComplexity_def]
  calc ∫ z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
        absEmpiricalRademacherComplexity 𝒢₀ z ∂Measure.pi (fun _ : Fin n ↦ P)
      ≤ ∫ _z : Fin n → EuclideanSpace ℝ (Fin d) × ℝ,
          4 * c / (deriv ℓ 0 * Real.sqrt (n : ℝ)) ∂Measure.pi (fun _ : Fin n ↦ P) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ absEmpiricalRademacherComplexity_nonneg _ _)
          (integrable_const _) (ae_of_all _ fun z ↦ by
            rw [← absEmpiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd_c hlim z]
            exact hpt z)
    _ = 4 * c / (deriv ℓ 0 * Real.sqrt (n : ℝ)) := by simp

private lemma testError_le_one_add_integral_lossDerivCentered {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    (φ : ℕ → Fin d → ℝ) {m : ℕ} (θ : NetParams d m) :
    let g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun xy ↦
      (deriv ℓ (-(signY xy.2 * reluNet φ θ (clampUnit xy.1))) - deriv ℓ 0) / deriv ℓ 0
    testError P φ θ ≤ (∫ xy, g xy ∂P) + 1 := by
  intro g
  let q : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun xy ↦
    deriv ℓ (-(signY xy.2 * reluNet φ θ (clampUnit xy.1))) / deriv ℓ 0
  have hq_meas : Measurable q :=
    (hℓ.deriv_lipschitz.continuous.measurable.comp (((measurable_signY.comp measurable_snd).mul
      ((continuous_reluNet_input φ θ).measurable.comp
        (measurable_clampUnit.comp measurable_fst))).neg)).div_const _
  have hq_int : Integrable q P := Integrable.of_bound hq_meas.aestronglyMeasurable
    (1 / deriv ℓ 0) (ae_of_all P fun xy ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (hℓ.deriv_nonneg _) hℓ.deriv_zero_pos.le)]
      exact div_le_div_of_nonneg_right (hℓ.deriv_le_one _) hℓ.deriv_zero_pos.le)
  have hq_eq : q = fun xy ↦ g xy + 1 := by
    ext xy; dsimp [q, g]; field_simp [hℓ.deriv_zero_pos.ne']; ring
  have hint_eq : ∫ xy, q xy ∂P = (∫ xy, g xy ∂P) + 1 := by
    have hg_int : Integrable g P := by
      have : g = fun xy ↦ q xy - 1 := by ext xy; rw [hq_eq]; ring
      rw [this]; exact hq_int.sub (integrable_const 1)
    rw [hq_eq, integral_add hg_int (integrable_const 1)]; simp
  rw [← hint_eq, testError_def]
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {xy | xy.2 ≠ classSign (reluNet φ θ xy.1)}
  have hS_meas : MeasurableSet S := by
    have hsgn : Measurable classSign := by
      rw [show classSign = fun r ↦ if r > 0 then (1 : ℝ) else if r < 0 then -1 else 0 from rfl]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          measurable_const)
    exact (measurableSet_eq_fun measurable_snd
      (hsgn.comp ((continuous_reluNet_input φ θ).measurable.comp measurable_fst))).compl
  have h_ae : ∀ᵐ xy ∂P, S.indicator (fun _ ↦ (1 : ℝ)) xy ≤ q xy := by
    filter_upwards [hX_bdd, hY_pm] with xy hx hy
    dsimp only [Set.indicator]; split_ifs with hmem
    · dsimp [q]; rw [clampUnit_eq_self hx, signY_eq_self hy]
      exact (one_le_div hℓ.deriv_zero_pos).mpr
        (hℓ.deriv_zero_le_of_nonneg (neg_mul_nonneg_of_ne_classSign hy hmem))
    · exact div_nonneg (hℓ.deriv_nonneg _) hℓ.deriv_zero_pos.le
  calc P.real S = ∫ xy, S.indicator (fun _ ↦ (1 : ℝ)) xy ∂P :=
        (integral_indicator_one hS_meas).symm
    _ ≤ ∫ xy, q xy ∂P :=
        integral_mono_ae ((integrable_const (1 : ℝ)).indicator hS_meas) hq_int h_ae

private lemma exists_measurable_sample_pullback {d n : ℕ}
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx}
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    {A_pi : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)} (hA_meas : MeasurableSet A_pi) :
    ∃ E : Set Ωx, MeasurableSet E ∧ Px.real E = (Measure.pi fun _ : Fin n ↦ P).real A_pi ∧
      ∀ ξ ∈ E, (fun i ↦ (X i ξ, Y i ξ)) ∈ A_pi ∧
        (∀ i : Fin n, ‖X i ξ‖ ≤ 1) ∧ (∀ i : Fin n, Y i ξ = 1 ∨ Y i ξ = -1) := by
  let Z : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ := fun ξ i ↦ (X i ξ, Y i ξ)
  have hZ_meas : ∀ i, AEMeasurable (fun ξ ↦ Z ξ i) Px := fun i ↦ (hXY_law i).aemeasurable
  let Z' : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun ξ i ↦ (hZ_meas i).mk (fun ξ' ↦ Z ξ' i) ξ
  have hZ'_meas : Measurable Z' := measurable_pi_iff.mpr fun i ↦ (hZ_meas i).measurable_mk
  have hZ'_ae : ∀ᵐ ξ ∂Px, Z' ξ = Z ξ := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hZ_meas i).ae_eq_mk.symm] with ξ hξ
    exact funext hξ
  have hZ'_map : Px.map Z' = Measure.pi fun _ : Fin n ↦ P := by
    rw [Measure.map_congr hZ'_ae, hXY_indep.map_fun_eq_pi_map hZ_meas]
    congr 1; funext i; exact (hXY_law i).map_eq
  have hX_ae : ∀ᵐ ξ ∂Px, ∀ i : Fin n, ‖X i ξ‖ ≤ 1 := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (hXY_law i).aemeasurable ((hXY_law i).map_eq.symm ▸ hX_bdd)
  have hY_ae : ∀ᵐ ξ ∂Px, ∀ i : Fin n, Y i ξ = 1 ∨ Y i ξ = -1 := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (hXY_law i).aemeasurable ((hXY_law i).map_eq.symm ▸ hY_pm)
  have hae_all := hZ'_ae.and (hX_ae.and hY_ae)
  let Bad : Set Ωx := {ξ | ¬(Z' ξ = Z ξ ∧ (∀ i : Fin n, ‖X i ξ‖ ≤ 1) ∧
    (∀ i : Fin n, Y i ξ = 1 ∨ Y i ξ = -1))}
  obtain ⟨S_ae, hBad_sub, hS_meas, hS_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp hae_all)
  let E : Set Ωx := (Z' ⁻¹' A_pi) \ S_ae
  refine ⟨E, (hA_meas.preimage hZ'_meas).diff hS_meas, ?_, fun ξ hξ ↦ ?_⟩
  · have hdiff : Px E = Px (Z' ⁻¹' A_pi) := measure_sdiff_null hS_null
    rw [measureReal_def, hdiff, ← measureReal_def, ← map_measureReal_apply hZ'_meas hA_meas,
      hZ'_map]
  · have hgood : Z' ξ = Z ξ ∧ (∀ i : Fin n, ‖X i ξ‖ ≤ 1) ∧
        (∀ i : Fin n, Y i ξ = 1 ∨ Y i ξ = -1) := by
      by_contra hbad
      exact hξ.2 (hBad_sub hbad)
    have hmemZ : Z ξ ∈ A_pi := hgood.1 ▸ hξ.1
    exact ⟨hmemZ, hgood.2.1, hgood.2.2⟩

private lemma exists_measurable_pac_event {d n : ℕ} (hn : 0 < n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx}
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    {c delta : ℝ} (hc : 0 ≤ c) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    ∃ E_good : Set Ωx, MeasurableSet E_good ∧ 1 - delta ≤ Px.real E_good ∧
      ∀ ξ ∈ E_good, ∀ (m : ℕ) (θ : NetParams d m),
        (∑ j : Fin m, θ.a j ^ 2 ≤ c) → (∀ j : Fin m, ‖θ.w j‖ ≤ |θ.a j|) →
          testError P φ θ ≤
            (1 / ((n : ℝ) * deriv ℓ 0)) * ∑ i : Fin n, deriv ℓ (-(Y i ξ * reluNet φ θ (X i ξ))) +
              (8 * c) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
              (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / delta) / (n : ℝ)) := by
  let 𝒢 := lossDerivCenteredClass ℓ φ c
  have hsep : HasCountablePointwiseDense 𝒢 :=
    hasCountablePointwiseDense_lossDerivCenteredClass hℓ φ c
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := id hsep
  have hmeas : ∀ g ∈ 𝒢, Measurable g := fun g hg ↦ measurable_mem_lossDerivCenteredClass hℓ φ hg
  have hbdd : ∀ g ∈ 𝒢, ∀ xy, |g xy| ≤ 1 / deriv ℓ 0 :=
    fun g hg xy ↦ abs_mem_lossDerivCenteredClass_le hℓ φ hg xy
  have hC_nn : 0 ≤ 1 / deriv ℓ 0 := div_nonneg zero_le_one hℓ.deriv_zero_pos.le
  have hpac := measureReal_empiricalSupDiscrepancy_le_pac_ge P hn hsep hmeas hC_nn hbdd
    hdelta hdelta1
  have hrad := absPopulationRademacherComplexity_lossDerivCenteredClass_le hn hℓ hφ P hc
  let B : ℝ := 2 * absPopulationRademacherComplexity (Fin n) P 𝒢 +
    4 * (1 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / delta) / (n : ℝ))
  let A_pi : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z | empiricalSupDiscrepancy P 𝒢 z ≤ B}
  have hA_meas : MeasurableSet A_pi := by
    have heq_f : empiricalSupDiscrepancy (κ := Fin n) P 𝒢 =
        empiricalSupDiscrepancy P 𝒢₀ :=
      funext fun z ↦ empiricalSupDiscrepancy_eq_of_pointwiseDense P hsub hmeas hbdd hlim z
    refine measurableSet_le ?_ measurable_const
    rw [heq_f]; exact measurable_empiricalSupDiscrepancy P hcnt fun g hg ↦ hmeas g (hsub hg)
  obtain ⟨E_good, hEm, hEp, hE_spec⟩ := exists_measurable_sample_pullback X Y hXY_indep hXY_law
    hX_bdd hY_pm hA_meas
  refine ⟨E_good, hEm, hEp.symm ▸ hpac, fun ξ hξ m θ hsum hw ↦ ?_⟩
  obtain ⟨hA_mem, hX_le, hY_val⟩ := hE_spec ξ hξ
  let Zξ : Fin n → EuclideanSpace ℝ (Fin d) × ℝ := fun i ↦ (X i ξ, Y i ξ)
  let g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun xy ↦
    (deriv ℓ (-(signY xy.2 * reluNet φ θ (clampUnit xy.1))) - deriv ℓ 0) / deriv ℓ 0
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hbdd_disc : BddAbove ((fun f ↦ |empiricalExpectation Zξ f - ∫ xy, f xy ∂P|) '' 𝒢) :=
    bddAbove_empiricalSupDiscrepancy_of_osc P
      (fun f hf ↦ Integrable.of_bound (hmeas f hf).aestronglyMeasurable (1 / deriv ℓ 0)
        (ae_of_all P fun xy ↦ (Real.norm_eq_abs _).trans_le (hbdd f hf xy)))
      (B := 2 * (1 / deriv ℓ 0))
      (fun f hf a b ↦ by linarith [abs_sub (f a) (f b), hbdd f hf a, hbdd f hf b]) Zξ
  have hdisc_g : |empiricalExpectation Zξ g - ∫ xy, g xy ∂P| ≤ B :=
    (abs_sub_le_empiricalSupDiscrepancy hbdd_disc ⟨reluNet φ θ, ⟨m, θ, hsum, hw, rfl⟩, rfl⟩).trans
      hA_mem
  have hemp_g : empiricalExpectation Zξ g + 1 =
      (1 / ((n : ℝ) * deriv ℓ 0)) * ∑ i : Fin n, deriv ℓ (-(Y i ξ * reluNet φ θ (X i ξ))) := by
    rw [empiricalExpectation_def, Fintype.card_fin]
    have hsum_g : ∑ i : Fin n, g (Zξ i) =
        (∑ i : Fin n, deriv ℓ (-(Y i ξ * reluNet φ θ (X i ξ)))) / deriv ℓ 0 - (n : ℝ) := by
      have hterm_g : ∀ i : Fin n, g (Zξ i) =
          deriv ℓ (-(Y i ξ * reluNet φ θ (X i ξ))) / deriv ℓ 0 - 1 := fun i ↦ by
        dsimp [g, Zξ]
        rw [clampUnit_eq_self (hX_le i), signY_eq_self (hY_val i), sub_div,
          div_self hℓ.deriv_zero_pos.ne']
      simp_rw [hterm_g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        mul_one, ← Finset.sum_div]
    rw [hsum_g, mul_sub, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), sub_add_cancel]; ring
  have hte_int := testError_le_one_add_integral_lossDerivCentered hℓ hX_bdd hY_pm φ θ
  dsimp only at hte_int
  have hB_le : B ≤ (8 * c) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
      (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / delta) / (n : ℝ)) := by
    calc B ≤ 2 * (4 * c / (deriv ℓ 0 * Real.sqrt (n : ℝ))) +
          4 * (1 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / delta) / (n : ℝ)) := by
          dsimp [B]; exact add_le_add (mul_le_mul_of_nonneg_left hrad zero_le_two) le_rfl
      _ = (8 * c) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
          (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / delta) / (n : ℝ)) := by ring
  linarith [(abs_le.mp hdisc_g).1]

/-- Uniform PAC generalization bound on `fcSet d φ c` (`text.tex:1078-1083`). -/
theorem pac_generalization_fc {d n : ℕ} (hn : 0 < n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    {c delta : ℝ} (hc : 0 ≤ c) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    1 - delta ≤ Px.real {ξ : Ωx | ∀ (m : ℕ) (θ : NetParams d m),
      (∑ j : Fin m, θ.a j ^ 2 ≤ c) → (∀ j : Fin m, ‖θ.w j‖ ≤ |θ.a j|) →
        testError P φ θ ≤
          (1 / ((n : ℝ) * deriv ℓ 0)) * ∑ i : Fin n, deriv ℓ (-(Y i ξ * reluNet φ θ (X i ξ))) +
            (8 * c) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
            (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / delta) / (n : ℝ))} := by
  obtain ⟨E_good, _, hE_prob, hE_spec⟩ := exists_measurable_pac_event hn hℓ hφ X Y hXY_indep
    hXY_law hX_bdd hY_pm hc hdelta hdelta1
  exact hE_prob.trans (measureReal_mono fun ξ hξ ↦ hE_spec ξ hξ)

private lemma exists_measurable_pac_uniform_event {d n : ℕ} (hn : 0 < n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : ∀ j k, φ j k = 0 ∨ φ j k = 1)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    ∃ E_unif : Set Ωx, MeasurableSet E_unif ∧ 1 - delta ≤ Px.real E_unif ∧
      ∀ ξ ∈ E_unif, ∀ (m : ℕ) (θ : NetParams d m),
        (∀ j : Fin m, ‖θ.w j‖ ≤ |θ.a j|) →
          let S : ℝ := ∑ j : Fin m, θ.a j ^ 2
          testError P φ θ ≤
            (1 / ((n : ℝ) * deriv ℓ 0)) * ∑ i : Fin n, deriv ℓ (-(Y i ξ * reluNet φ θ (X i ξ))) +
              (8 * (2 * S + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
              (4 / deriv ℓ 0) * Real.sqrt (2 * (Real.log (4 / delta) +
                Real.log (4 * (S + 1))) / (n : ℝ)) := by
  let δ_k : ℕ → ℝ := fun k ↦ delta / (2 : ℝ) ^ (k + 1)
  have hδk_pos : ∀ k : ℕ, 0 < δ_k k := fun k ↦ div_pos hdelta (by positivity)
  have hδk_le1 : ∀ k : ℕ, δ_k k ≤ 1 := fun k ↦
    (div_le_self hdelta.le (one_le_pow₀ (by norm_num))).trans hdelta1
  choose E_k hE_meas hE_prob hE_spec using fun k : ℕ ↦
    exists_measurable_pac_event hn hℓ hφ X Y hXY_indep hXY_law hX_bdd hY_pm
      (by positivity : 0 ≤ (2 : ℝ) ^ k) (hδk_pos k) (hδk_le1 k)
  let E_unif : Set Ωx := ⋂ k : ℕ, E_k k
  have hEu_meas : MeasurableSet E_unif := MeasurableSet.iInter hE_meas
  have hBad_sum : Px (E_unifᶜ) ≤ ENNReal.ofReal delta := by
    dsimp [E_unif]; rw [Set.compl_iInter]
    have hle_k : ∀ k : ℕ, Px ((E_k k)ᶜ) ≤ ENNReal.ofReal (δ_k k) := fun k ↦ by
      have hprob_c : Px.real ((E_k k)ᶜ) ≤ δ_k k := by
        rw [measureReal_compl (hE_meas k), probReal_univ]; linarith [hE_prob k]
      rw [← ofReal_measureReal (s := (E_k k)ᶜ)]
      exact ENNReal.ofReal_le_ofReal hprob_c
    have htsum : (∑' k : ℕ, ENNReal.ofReal (δ_k k)) = ENNReal.ofReal delta := by
      have h1 : δ_k = fun k : ℕ ↦ (delta / 2) * (1 / 2 : ℝ) ^ k := by
        ext k; dsimp [δ_k]; rw [pow_succ, one_div, inv_pow]; ring
      have hgeom : (∑' k : ℕ, δ_k k) = delta := by
        rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
      rw [← hgeom, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (hδk_pos k).le)]
      rw [h1]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    exact (measure_iUnion_le _).trans ((tsum_le_tsum hle_k).trans_eq htsum)
  have hEu_prob : 1 - delta ≤ Px.real E_unif := by
    have hc : Px.real (E_unifᶜ) ≤ delta := by
      rw [measureReal_def, ← ENNReal.toReal_ofReal hdelta.le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hBad_sum
    rw [measureReal_compl hEu_meas, probReal_univ] at hc; linarith
  refine ⟨E_unif, hEu_meas, hEu_prob, fun ξ hξ m θ hw ↦ ?_⟩
  dsimp only
  set S : ℝ := ∑ j : Fin m, θ.a j ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpow_ex : ∃ k : ℕ, S ≤ (2 : ℝ) ^ k := by
    obtain ⟨k, hk⟩ := exists_nat_ge S
    exact ⟨k, hk.trans (by exact_mod_cast (Nat.lt_pow_self (a := 2) (n := k) (by norm_num)).le)⟩
  let k : ℕ := Nat.find hpow_ex
  have hk_le : S ≤ (2 : ℝ) ^ k := Nat.find_spec hpow_ex
  have hk_two : (2 : ℝ) ^ k ≤ 2 * S + 1 := by
    by_cases hk0 : k = 0
    · rw [hk0, pow_zero]; linarith
    · have hgt : (2 : ℝ) ^ (k - 1) < S := lt_of_not_ge (Nat.find_min hpow_ex (Nat.pred_lt hk0))
      have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0), pow_succ']
      linarith
  have hk_plus : (2 : ℝ) ^ (k + 1) ≤ 4 * (S + 1) := by rw [pow_succ']; linarith
  have hlog_k : Real.log (4 / δ_k k) ≤ Real.log (4 / delta) + Real.log (4 * (S + 1)) := by
    have h4eq : 4 / δ_k k = (4 / delta) * (2 : ℝ) ^ (k + 1) := by
      dsimp [δ_k]; field_simp [hdelta.ne']
    rw [h4eq, Real.log_mul (div_pos (by norm_num) hdelta).ne' (by positivity)]
    exact add_le_add le_rfl (Real.log_le_log (by positivity) hk_plus)
  have hbound := hE_spec k ξ (Set.mem_iInter.mp hξ k) m θ hk_le hw
  have h1 : (8 * (2 : ℝ) ^ k) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) ≤
      (8 * (2 * S + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith)
      (mul_pos hℓ.deriv_zero_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).le
  have h2 : (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / δ_k k) / (n : ℝ)) ≤
      (4 / deriv ℓ 0) * Real.sqrt (2 * (Real.log (4 / delta) +
        Real.log (4 * (S + 1))) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hlog_k zero_le_two) (Nat.cast_nonneg n)))
      (div_nonneg (by norm_num) hℓ.deriv_zero_pos.le)
  linarith

/-! ### 3. Repaired `thm::other-gen` and `thm::single-gen` -/

private lemma empiricalDerivAvg_le_of_dual_bound {d r n m : ℕ} (hn : 0 < n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ}
    {E gamma C : ℝ} {θ : NetParams d m} (hdata : DatasetAssumptions φ x y E gamma)
    (hdual : ∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
      |∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) * y i *
        relu ⟪u, maskProd (x i) (φ s.1)⟫_ℝ| ≤ C) :
    (1 / ((n : ℝ) * deriv ℓ 0)) * ∑ i : Fin n, deriv ℓ (-(y i * reluNet φ θ (x i))) ≤
      (C + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (mul_le_mul_of_nonneg_left (lossDerivSum_le_of_dual_bound hφ hℓ hdata hdual)
    (div_nonneg zero_le_one
      (mul_nonneg (Nat.cast_nonneg n) hℓ.deriv_zero_pos.le))).trans_eq ?_
  field_simp [hn_pos.ne', hℓ.deriv_zero_pos.ne', hdata.gamma_pos.ne']

/-- **Repaired Theorem `thm::other-gen`** (fixed parameter-norm budget `R_a`, `text.tex:578-589`):
for fixed `C, E, gamma, eps_g, R_a, lambda0` and i.i.d. `(X_i, Y_i) ~ P`, with probability
`≥ 1 - δ`, every parameter vector `θstar` whose realized dataset satisfies `DatasetAssumptions`,
balanced weights `‖θstar.w j‖ = |θstar.a j|`, `‖gradA‖₂ ≤ eps_g`, `‖θstar.a‖₂ ≤ R_a`, and
dual correlation bound `≤ C` achieves the explicit test-error bound. -/
theorem other_gen_fixed {d r n : ℕ} (hn : 0 < n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    {C E gamma eps_g R_a lambda0 delta : ℝ} (hlam0 : 0 < lambda0)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    1 - delta ≤ Px.real {ξ : Ωx |
      DatasetAssumptions φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) E gamma →
      ∀ (m : ℕ) (lam : Fin m → ℝ) (θstar : NetParams d m),
        (∀ j : Fin m, lambda0 / 2 ≤ lam j) →
        (∀ j : Fin m, ‖θstar.w j‖ = |θstar.a j|) →
        ‖WithLp.toLp 2 (gradA ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam θstar)‖ ≤ eps_g →
        ‖WithLp.toLp 2 θstar.a‖ ≤ R_a →
        (∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
          |∑ i : Fin n, deriv ℓ (-(Y i ξ * reluNet φ θstar (X i ξ))) * Y i ξ *
            relu ⟪u, maskProd (X i ξ) (φ s.1)⟫_ℝ| ≤ C) →
        testError P φ θstar ≤
          (C + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) +
          (16 / (lambda0 * deriv ℓ 0 * Real.sqrt (n : ℝ))) *
            (((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss +
              eps_g * R_a) +
          (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / delta) / (n : ℝ))} := by
  let K : ℝ := (2 / lambda0) *
    (((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss + eps_g * R_a)
  let c : ℝ := max 0 K
  obtain ⟨E_good, _, hE_prob, hE_spec⟩ := exists_measurable_pac_event hn hℓ hφ.binary
    X Y hXY_indep hXY_law hX_bdd hY_pm (le_max_left 0 K) hdelta hdelta1
  refine hE_prob.trans (measureReal_mono fun ξ hξ hdata m lam θstar hlam hw hgrad hRa hdual ↦ ?_)
  have hnorm_a := (normSq_a_le_of_dual_bound hn hℓ hφ hdata hlam0 hlam hgrad hdual).1
  have hsum_le : ∑ j : Fin m, θstar.a j ^ 2 ≤ K := hnorm_a.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hRa ((norm_nonneg _).trans hgrad)))
    (by positivity))
  have hc_eq : c = K := max_eq_right ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hsum_le)
  have hpac := hE_spec ξ hξ m θstar (hsum_le.trans (le_max_right 0 K)) (fun j ↦ (hw j).le)
  have h1 := empiricalDerivAvg_le_of_dual_bound hn hℓ hφ hdata hdual
  have h2 : (8 * c) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) =
      (16 / (lambda0 * deriv ℓ 0 * Real.sqrt (n : ℝ))) *
        (((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss +
          eps_g * R_a) := by
    rw [hc_eq]; dsimp [K]
    field_simp [hlam0.ne', hℓ.deriv_zero_pos.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
    ring
  linarith

/-- **Uniform repaired Theorem `thm::other-gen`** via dyadic peeling (`c_k = 2^k`): eliminates
both the fixed `R_a = ‖a*‖₂` assumption and the fixed `(C, E, gamma, eps_g, lambda0)` dependency,
holding simultaneously for all `θstar`, all sample-dependent parameters, and all widths `m`. -/
theorem other_gen_uniform {d r n : ℕ} (hn : 0 < n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    {delta : ℝ} (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    1 - delta ≤ Px.real {ξ : Ωx |
      ∀ (C E gamma eps_g lambda0 : ℝ), 0 < lambda0 →
      DatasetAssumptions φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) E gamma →
      ∀ (m : ℕ) (lam : Fin m → ℝ) (θstar : NetParams d m),
        (∀ j : Fin m, lambda0 / 2 ≤ lam j) →
        (∀ j : Fin m, ‖θstar.w j‖ = |θstar.a j|) →
        ‖WithLp.toLp 2 (gradA ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam θstar)‖ ≤ eps_g →
        (∀ s : Fin (d - r + 1), ∀ u : EuclideanSpace ℝ (Fin d), ‖u‖ ≤ 1 →
          |∑ i : Fin n, deriv ℓ (-(Y i ξ * reluNet φ θstar (X i ξ))) * Y i ξ *
            relu ⟪u, maskProd (X i ξ) (φ s.1)⟫_ℝ| ≤ C) →
        let S_bd : ℝ := (4 / lambda0) *
          (((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) +
            (2 * eps_g / lambda0) ^ 2
        testError P φ θstar ≤
          (C + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) +
          (8 * (2 * S_bd + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
          (4 / deriv ℓ 0) * Real.sqrt (2 * (Real.log (4 / delta) +
            Real.log (4 * (S_bd + 1))) / (n : ℝ))} := by
  obtain ⟨E_unif, _, hEu_prob, hEu_spec⟩ := exists_measurable_pac_uniform_event hn hℓ hφ.binary
    X Y hXY_indep hXY_law hX_bdd hY_pm hdelta hdelta1
  refine hEu_prob.trans (measureReal_mono fun ξ hξ C E gamma eps_g lambda0 hlam0 hdata m lam
      θstar hlam hw hgrad hdual ↦ ?_)
  dsimp only
  set S : ℝ := ∑ j : Fin m, θstar.a j ^ 2
  set S_bd : ℝ := (4 / lambda0) *
    (((C + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) +
      (2 * eps_g / lambda0) ^ 2
  have hS_le : S ≤ S_bd := (normSq_a_le_of_dual_bound hn hℓ hφ hdata hlam0 hlam hgrad hdual).2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpac := hEu_spec ξ hξ m θstar fun j ↦ (hw j).le
  have h1 := empiricalDerivAvg_le_of_dual_bound hn hℓ hφ hdata hdual
  have h2 : (8 * (2 * S + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) ≤
      (8 * (2 * S_bd + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith)
      (mul_pos hℓ.deriv_zero_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).le
  have h3 : (4 / deriv ℓ 0) * Real.sqrt (2 * (Real.log (4 / delta) +
        Real.log (4 * (S + 1))) / (n : ℝ)) ≤
      (4 / deriv ℓ 0) * Real.sqrt (2 * (Real.log (4 / delta) +
        Real.log (4 * (S_bd + 1))) / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (Real.log_le_log (by linarith [hS_nn])
        (by linarith))) zero_le_two) (Nat.cast_nonneg n)))
      (div_nonneg (by norm_num) hℓ.deriv_zero_pos.le)
  linarith

private lemma single_gen_measurable_event {d r n m : ℕ} (hn : 0 < n)
    (hm : (n + 1) * (d - r + 1) ≤ m) {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx}
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    {E gamma lambda0 delta : ℝ} (hlam0 : 0 < lambda0)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    ∃ E_good : Set Ωx, MeasurableSet E_good ∧ 1 - delta ≤ Px.real E_good ∧
      ∀ ξ ∈ E_good, DatasetAssumptions φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) E gamma →
      ∃ 𝒞 : Set (Fin m → ℝ), MeasurableSet 𝒞 ∧
        (volume : Measure (EuclideanSpace ℝ (Fin m)))
          ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞) = 0 ∧
        ∀ lam ∉ 𝒞, (∀ j : Fin m, lambda0 / 2 < lam j ∧ lam j < lambda0) →
          VariationalAnalysis.IsCoercive
            (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) ×
              PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))) ↦
                (empiricalLoss ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam
                  (NetParams.ofProd p) : EReal)) ∧
          ∀ θstar : NetParams d m,
            IsLocalMin (empiricalLoss ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam) θstar →
            testError P φ θstar ≤
              (lambda0 + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) +
              (16 / (lambda0 * deriv ℓ 0 * Real.sqrt (n : ℝ))) *
                (((lambda0 + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) +
              (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / delta) / (n : ℝ)) := by
  let K : ℝ := (2 / lambda0) *
    (((lambda0 + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss)
  let c : ℝ := max 0 K
  obtain ⟨E_good, hEm, hEp, hE_spec⟩ := exists_measurable_pac_event hn hℓ hφ.binary
    X Y hXY_indep hXY_law hX_bdd hY_pm (le_max_left 0 K) hdelta hdelta1
  refine ⟨E_good, hEm, hEp, fun ξ hξ hdata ↦ ?_⟩
  obtain ⟨𝒞, h𝒞_meas, h𝒞_null, hdual⟩ := localMin_dual_bound φ
    (fun i ↦ X i ξ) (fun i ↦ Y i ξ) hm hlam0 hφ hℓ
  refine ⟨𝒞, h𝒞_meas, h𝒞_null, fun lam hnot hlam ↦ ?_⟩
  have hlam_pos : ∀ j : Fin m, 0 < lam j := fun j ↦ by linarith [(hlam j).1, hlam0]
  refine ⟨empiricalLoss_isCoercive φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam hℓ hlam_pos,
    fun θstar hmin ↦ ?_⟩
  have hgrad0 : ‖WithLp.toLp 2 (gradA ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam θstar)‖ ≤ 0 := by
    have hzero : WithLp.toLp 2 (gradA ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam θstar) = 0 := by
      ext j; exact gradA_eq_zero_of_localMin hℓ hmin j
    rw [hzero, norm_zero]
  have hdual_lam := hdual lam hnot hlam θstar hmin
  have hnorm_a := (normSq_a_le_of_dual_bound hn hℓ hφ hdata hlam0
    (fun j ↦ (hlam j).1.le) hgrad0 hdual_lam).1
  simp only [zero_mul, add_zero] at hnorm_a
  have hc_eq : c = K := max_eq_right ((Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).trans hnorm_a)
  have hw_bal : ∀ j : Fin m, ‖θstar.w j‖ ≤ |θstar.a j| := fun j ↦
    ((sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
      (by rw [← localMin_balanced hℓ hlam_pos hmin j, sq_abs])).le
  have hpac := hE_spec ξ hξ m θstar (hnorm_a.trans (le_max_right 0 K)) hw_bal
  have h1 := empiricalDerivAvg_le_of_dual_bound hn hℓ hφ hdata hdual_lam
  have h2 : (8 * c) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) =
      (16 / (lambda0 * deriv ℓ 0 * Real.sqrt (n : ℝ))) *
        (((lambda0 + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) := by
    rw [hc_eq]; dsimp [K]
    field_simp [hlam0.ne', hℓ.deriv_zero_pos.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne']
    ring
  linarith

/-- **Repaired Theorem `thm::single-gen`** (`text.tex:538-547`): under `m ≥ (n + 1)(d - r + 1)`,
`lambda0 > 0`, `LossAssumptions`, and i.i.d. `(X_i, Y_i) ~ P`, with probability `≥ 1 - δ`,
whenever the realized sample satisfies `DatasetAssumptions`, outside a Lebesgue-null Borel set
`𝒞 ⊂ ℝ^m`, `empiricalLoss` is coercive and every local minimum `θstar` satisfies the explicit
test-error bound (generalizing `λ₀ ∈ (0, n)` to `λ₀ > 0` without `(λ₀ + 2E)/(γ n) ≤ e⁻¹` or
`γ ≤ λ₀ + 2E`). -/
theorem single_gen_repaired {d r n m : ℕ} (hn : 0 < n) (hm : (n + 1) * (d - r + 1) ≤ m)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    {E gamma lambda0 delta : ℝ} (hlam0 : 0 < lambda0)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    1 - delta ≤ Px.real {ξ : Ωx |
      DatasetAssumptions φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) E gamma →
      ∃ 𝒞 : Set (Fin m → ℝ), MeasurableSet 𝒞 ∧
        (volume : Measure (EuclideanSpace ℝ (Fin m)))
          ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞) = 0 ∧
        ∀ lam ∉ 𝒞, (∀ j : Fin m, lambda0 / 2 < lam j ∧ lam j < lambda0) →
          VariationalAnalysis.IsCoercive
            (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) ×
              PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))) ↦
                (empiricalLoss ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam
                  (NetParams.ofProd p) : EReal)) ∧
          ∀ θstar : NetParams d m,
            IsLocalMin (empiricalLoss ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam) θstar →
            testError P φ θstar ≤
              (lambda0 + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) +
              (16 / (lambda0 * deriv ℓ 0 * Real.sqrt (n : ℝ))) *
                (((lambda0 + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) +
              (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (4 / delta) / (n : ℝ))} := by
  obtain ⟨E_good, _, hE_prob, hE_spec⟩ := single_gen_measurable_event hn hm hℓ hφ X Y
    hXY_indep hXY_law hX_bdd hY_pm hlam0 hdelta hdelta1
  exact hE_prob.trans (measureReal_mono fun ξ hξ ↦ hE_spec ξ hξ)

private lemma exists_measurable_dataset_event {d n : ℕ} (hn : 0 < n)
    {φ : ℕ → Fin d → ℝ}
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx}
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    {eps gamma delta : ℝ} (hdist : DataDistributionAssumptions P φ eps gamma)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    let E : ℝ := min (n : ℝ) ((n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (4 / delta) / 2))
    ∃ E_data : Set Ωx, MeasurableSet E_data ∧ 1 - delta / 2 ≤ Px.real E_data ∧
      ∀ ξ ∈ E_data, DatasetAssumptions φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) E gamma := by
  intro E
  have : IsProbabilityMeasure P := hdist.isProb
  obtain ⟨h, hh_mem, hprob⟩ := hdist.margin_teacher
  have hh_cont : Continuous h := by
    rcases hh_mem with ⟨M, c, v, _, _, _, hrepr⟩
    rw [show h = reluNet φ ⟨c, v⟩ from funext hrepr]
    exact continuous_reluNet_input φ ⟨c, v⟩
  let S_margin : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {xy | gamma ≤ xy.2 * h xy.1}
  have hS_meas : MeasurableSet S_margin :=
    (isClosed_le continuous_const
      (continuous_snd.mul (hh_cont.comp continuous_fst))).measurableSet
  let f_err : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun xy ↦ if xy ∈ S_margin then 0 else 1
  have hf_meas : Measurable f_err := Measurable.ite hS_meas measurable_const measurable_const
  have hf_bdd : ∀ᵐ xy ∂P, f_err xy ∈ Set.Icc (0 : ℝ) 1 := ae_of_all P fun xy ↦ by
    dsimp [f_err]; split_ifs <;> norm_num
  have hhoef := measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding (P := P) hn
    hf_meas (a := 0) (b := 1) zero_le_one hf_bdd (δ := delta / 2) (by positivity) (by linarith)
  have hf_int : ∫ xy, f_err xy ∂P ≤ eps := by
    have hf_eq : ∀ xy, f_err xy = 1 - S_margin.indicator (fun _ ↦ (1 : ℝ)) xy := fun xy ↦ by
      dsimp [f_err, Set.indicator]; split_ifs <;> norm_num
    simp_rw [hf_eq]
    rw [integral_sub (integrable_const 1) ((integrable_const (1 : ℝ)).indicator hS_meas),
      integral_const, probReal_univ, one_smul]
    have hind : ∫ xy, S_margin.indicator (fun _ ↦ (1 : ℝ)) xy ∂P = P.real S_margin :=
      integral_indicator_one hS_meas
    linarith
  let A_pi : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ) :=
    {z | |empiricalExpectation z f_err - ∫ xy, f_err xy ∂P| ≤
      (1 - 0) * Real.sqrt (Real.log (2 / (delta / 2)) / (2 * (n : ℝ)))}
  have hA_meas : MeasurableSet A_pi := measurableSet_le
    (continuous_abs.measurable.comp
      ((measurable_empiricalExpectation hf_meas).sub measurable_const))
    measurable_const
  obtain ⟨E_data, hEd_meas, hEd_prob, hEd_spec⟩ := exists_measurable_sample_pullback X Y hXY_indep
    hXY_law hdist.ae_x_norm_le hdist.ae_y_pm_one hA_meas
  refine ⟨E_data, hEd_meas, hEd_prob.symm ▸ hhoef, fun ξ hξ ↦ ?_⟩
  obtain ⟨hA_mem, hX_le, hY_val⟩ := hEd_spec ξ hξ
  change |empiricalExpectation (fun i ↦ (X i ξ, Y i ξ)) f_err - ∫ xy, f_err xy ∂P| ≤
      (1 - 0) * Real.sqrt (Real.log (2 / (delta / 2)) / (2 * (n : ℝ))) at hA_mem
  rw [sub_zero, one_mul, show 2 / (delta / 2) = 4 / delta by ring] at hA_mem
  have hE_nn : 0 ≤ E := le_min (Nat.cast_nonneg n)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hdist.eps_nonneg) (Real.sqrt_nonneg _))
  refine ⟨hE_nn, min_le_left _ _, hdist.gamma_pos, hdist.gamma_le_one, hX_le, hY_val,
    h, hh_mem, ?_⟩
  classical
  let Ω := Finset.univ.filter fun i : Fin n ↦ gamma ≤ Y i ξ * h (X i ξ)
  let Ωc := Finset.univ.filter fun i : Fin n ↦ ¬ (gamma ≤ Y i ξ * h (X i ξ))
  have hcard_sum : (Ω.card : ℝ) + (Ωc.card : ℝ) = (n : ℝ) := by
    simpa [Ω, Ωc] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ gamma ≤ Y i ξ * h (X i ξ)) (fun _ ↦ (1 : ℝ))
  have hΩc_le_n : (Ωc.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)
  have hemp_eq : empiricalExpectation (fun i ↦ (X i ξ, Y i ξ)) f_err =
      (Ωc.card : ℝ) / (n : ℝ) := by
    rw [empiricalExpectation_def, Fintype.card_fin, div_eq_inv_mul]
    congr 1
    have hsum : (∑ i : Fin n, f_err (X i ξ, Y i ξ)) = ∑ i : Fin n,
        if ¬ (gamma ≤ Y i ξ * h (X i ξ)) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp [f_err, S_margin]; split_ifs <;> simp_all
    rw [hsum, ← Finset.sum_filter]; simp [Ωc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hΩc_div : (Ωc.card : ℝ) / (n : ℝ) ≤
      eps + Real.sqrt (Real.log (4 / delta) / (2 * (n : ℝ))) := by
    rw [← hemp_eq]; linarith [(abs_le.mp hA_mem).2]
  have hmul_le : (Ωc.card : ℝ) ≤
      (n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (4 / delta) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hΩc_div hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne', mul_add] at hmul
    have hsqrt_eq : (n : ℝ) * Real.sqrt (Real.log (4 / delta) / (2 * (n : ℝ))) =
        Real.sqrt ((n : ℝ) * Real.log (4 / delta) / 2) := by
      conv_lhs =>
        arg 1; rw [← Real.sqrt_sq hn_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg _),
        show (n : ℝ) ^ 2 * (Real.log (4 / delta) / (2 * (n : ℝ))) =
          (n : ℝ) * Real.log (4 / delta) / 2 by field_simp [hn_pos.ne']]
    rwa [hsqrt_eq] at hmul
  have hΩc_le_E : (Ωc.card : ℝ) ≤ E := le_min hΩc_le_n hmul_le
  linarith

/-- Corollary of `single_gen_repaired` under `DataDistributionAssumptions P φ eps gamma`
via Hoeffding concentration (`E = n * eps + √(n * log (4 / δ) / 2)` with `δ / 2 + δ / 2`). -/
theorem single_gen_of_dataDistribution {d r n m : ℕ} (hn : 0 < n) (hm : (n + 1) * (d - r + 1) ≤ m)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hℓ : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    {eps gamma lambda0 delta : ℝ} (hdist : DataDistributionAssumptions P φ eps gamma)
    (hlam0 : 0 < lambda0) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    let E : ℝ := (n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (4 / delta) / 2)
    1 - delta ≤ Px.real {ξ : Ωx |
      ∃ 𝒞 : Set (Fin m → ℝ), MeasurableSet 𝒞 ∧
        (volume : Measure (EuclideanSpace ℝ (Fin m)))
          ((WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) '' 𝒞) = 0 ∧
        ∀ lam ∉ 𝒞, (∀ j : Fin m, lambda0 / 2 < lam j ∧ lam j < lambda0) →
          VariationalAnalysis.IsCoercive
            (fun p : WithLp 2 (EuclideanSpace ℝ (Fin m) ×
              PiLp 2 (fun _ : Fin m ↦ EuclideanSpace ℝ (Fin d))) ↦
                (empiricalLoss ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam
                  (NetParams.ofProd p) : EReal)) ∧
          ∀ θstar : NetParams d m,
            IsLocalMin (empiricalLoss ℓ φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) lam) θstar →
            testError P φ θstar ≤
              (lambda0 + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) +
              (16 / (lambda0 * deriv ℓ 0 * Real.sqrt (n : ℝ))) *
                (((lambda0 + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) +
              (4 / deriv ℓ 0) * Real.sqrt (2 * Real.log (8 / delta) / (n : ℝ))} := by
  intro E
  have : IsProbabilityMeasure P := hdist.isProb
  let E_eff : ℝ := min (n : ℝ) E
  obtain ⟨E_good, hEg_meas, hEg_prob, hEg_spec⟩ := single_gen_measurable_event hn hm hℓ hφ X Y
    hXY_indep hXY_law hdist.ae_x_norm_le hdist.ae_y_pm_one
    (E := E_eff) (gamma := gamma) hlam0 (half_pos hdelta) (by linarith)
  obtain ⟨E_data, hEd_meas, hEd_prob, hEd_spec⟩ := exists_measurable_dataset_event hn X Y
    hXY_indep hXY_law hdist hdelta hdelta1
  have h_inter_prob : 1 - delta ≤ Px.real (E_good ∩ E_data) := by
    have hc : Px.real (E_good ∩ E_data)ᶜ ≤ delta := by
      rw [Set.compl_inter]
      have hu := measureReal_union_le (μ := Px) E_goodᶜ E_dataᶜ
      rw [measureReal_compl hEg_meas, measureReal_compl hEd_meas, probReal_univ] at hu; linarith
    rw [measureReal_compl (hEg_meas.inter hEd_meas), probReal_univ] at hc; linarith
  refine h_inter_prob.trans (measureReal_mono fun ξ ⟨hξg, hξd⟩ ↦ ?_)
  obtain ⟨𝒞, h𝒞_meas, h𝒞_null, hspec⟩ := hEg_spec ξ hξg (hEd_spec ξ hξd)
  refine ⟨𝒞, h𝒞_meas, h𝒞_null, fun lam hnot hlam ↦ ?_⟩
  obtain ⟨hcoerc, htest⟩ := hspec lam hnot hlam
  refine ⟨hcoerc, fun θstar hmin ↦ ?_⟩
  have hbd := htest θstar hmin
  rw [show 4 / (delta / 2) = 8 / delta by ring] at hbd
  have hE_le : E_eff ≤ E := min_le_right _ _
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (lambda0 + 2 * E_eff) / (deriv ℓ 0 * gamma * (n : ℝ)) ≤
      (lambda0 + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith)
      (mul_pos (mul_pos hℓ.deriv_zero_pos hdist.gamma_pos) hn_pos).le
  have h2 : (16 / (lambda0 * deriv ℓ 0 * Real.sqrt (n : ℝ))) *
      (((lambda0 + 2 * E_eff) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) ≤
      (16 / (lambda0 * deriv ℓ 0 * Real.sqrt (n : ℝ))) *
        (((lambda0 + 2 * E) / gamma * Real.log (n : ℝ) + Real.exp (-1)) / a_loss) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hdist.gamma_pos.le)
        (Real.log_nonneg (by exact_mod_cast hn))) le_rfl) hℓ.a_pos.le)
      (div_nonneg (by norm_num)
        (mul_nonneg (mul_nonneg hlam0.le hℓ.deriv_zero_pos.le) (Real.sqrt_nonneg _)))
  linarith

end Papers.arxiv_2104_11895
