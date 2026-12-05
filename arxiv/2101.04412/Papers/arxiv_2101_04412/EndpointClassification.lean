module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, "Quantum confinement in
   $\alpha$-Grushin planes", arXiv:2101.04412 (v1), https://arxiv.org/abs/2101.04412. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04412.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Limit-Point / Limit-Circle Endpoint Classification and Confinement Regimes

This module formalizes the weighted $L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$ and
$L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ integrability criteria for all four fundamental
solution pairs of the reduced fiber ODE (Equation (6)), the resulting Weyl limit-point /
limit-circle endpoint classification at $x = 0$ and $x = \infty$ across all five parameter regimes
of $\alpha \in \mathbb{R}$, the continuous-frequency confinement regime classification for the
$\alpha$-Grushin plane $M_\alpha$ (Theorem 4), and the discrete-frequency confinement regime
classification for the $\alpha$-Grushin cylinder $\widetilde{M}_\alpha$ (Theorem 3)
from Sections 3 and 4 of Eugenio Pozzoli, *Quantum confinement in $\alpha$-Grushin planes*
(`arXiv:2101.04412v1`, `Quantum_confinement.tex:403-458`).

## Main definitions

* `Papers.«arxiv-2101.04412».MemWeightedL2NearZero`: weighted square-integrability
  $\int_0^1 \psi(x)^2 x^{-\alpha}\,\mathrm{d}x < \infty$ near $x = 0$.
* `Papers.«arxiv-2101.04412».MemWeightedL2NearInfty`: weighted square-integrability
  $\int_1^\infty \psi(x)^2 x^{-\alpha}\,\mathrm{d}x < \infty$ near $x = \infty$.
* `Papers.«arxiv-2101.04412».IsEndpointLimitCircleAtZero`,
  `Papers.«arxiv-2101.04412».IsEndpointLimitPointAtZero`: Weyl limit-circle and limit-point
  conditions at $x = 0$ for the fiber mode $(\alpha, \xi)$.
* `Papers.«arxiv-2101.04412».IsEndpointLimitCircleAtInfty`,
  `Papers.«arxiv-2101.04412».IsEndpointLimitPointAtInfty`: Weyl limit-circle and limit-point
  conditions at $x = \infty$ for the fiber mode $(\alpha, \xi)$.
* `Papers.«arxiv-2101.04412».IsBothEndpointsLimitPoint`: the Weyl essential self-adjointness
  criterion that both $x = 0$ and $x = \infty$ are in the limit-point case for $V_{\alpha,\xi}$.

## Main results

* `Papers.«arxiv-2101.04412».memWeightedL2NearZero_zero_mode_both_iff`,
  `Papers.«arxiv-2101.04412».not_memWeightedL2NearInfty_zero_mode_both`,
  `Papers.«arxiv-2101.04412».memWeightedL2NearInfty_zero_mode_neither_iff`,
  `Papers.«arxiv-2101.04412».memWeightedL2NearInfty_const_one_two`: exact integrability criteria
  for the $\xi = 0$ fundamental pair $(\psi_1, \psi_2) = (1, x^{1+\alpha})$ near $0$ and $\infty$,
  including the sharp repair and $\alpha = 2$ counterexample to the prose slip at
  `Quantum_confinement.tex:443`.
* `Papers.«arxiv-2101.04412».memWeightedL2NearZero_neg_one_log`,
  `Papers.«arxiv-2101.04412».not_memWeightedL2NearInfty_neg_one_log`: logarithmic zero-mode
  integrability near $0$ and non-integrability near $\infty$ for $\alpha = -1, \xi = 0$.
* `Papers.«arxiv-2101.04412».memWeightedL2NearZero_nonzero_mode_both_iff_of_gt_neg_one`,
  `Papers.«arxiv-2101.04412».not_memWeightedL2NearInfty_nonzero_mode_both_of_gt_neg_one`,
  `Papers.«arxiv-2101.04412».not_memWeightedL2NearInfty_nonzero_mode_both_of_lt_neg_one`,
  `Papers.«arxiv-2101.04412».not_memWeightedL2NearZero_nonzero_mode_both_of_lt_neg_one`:
  exponential fundamental pair classification for $\xi \neq 0, \alpha \neq -1$.
* `Papers.«arxiv-2101.04412».memWeightedL2NearZero_neg_one_rpow_pair_iff`,
  `Papers.«arxiv-2101.04412».not_memWeightedL2NearInfty_neg_one_rpow_pair`: power fundamental pair
  classification for $\xi \neq 0, \alpha = -1$.
* `Papers.«arxiv-2101.04412».isEndpointLimitPointAtInfty`: $x = \infty$ is always in the limit-point
  case for all $(\alpha, \xi) \in \mathbb{R}^2$.
* `Papers.«arxiv-2101.04412».ae_isBothEndpointsLimitPoint_iff`: Theorem 4 continuous-frequency
  regime classification ($\text{a.e. }\xi \in \mathbb{R} \leftrightarrow
  \alpha \in (-\infty, -1) \cup [1, \infty)$) and non-confinement mode sets.
* `Papers.«arxiv-2101.04412».forall_int_isBothEndpointsLimitPoint_iff`: Theorem 3 discrete-frequency
  cylindrical regime classification ($\forall k \in \mathbb{Z} \leftrightarrow
  \alpha \in (-\infty, -3] \cup [1, \infty)$) and non-confinement Fourier mode sets.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2101_04412

/-! ### Weighted $L^2$ Membership Near $0$ and $\infty$ -/

/-- Weighted $L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$ membership near the singular boundary $x = 0$
(`Quantum_confinement.tex:435-442`). -/
def MemWeightedL2NearZero (α : ℝ) (ψ : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x ↦ (ψ x) ^ 2 * x ^ (-α)) (Ioo 0 1) volume

theorem memWeightedL2NearZero_def (α : ℝ) (ψ : ℝ → ℝ) :
    MemWeightedL2NearZero α ψ =
      IntegrableOn (fun x ↦ (ψ x) ^ 2 * x ^ (-α)) (Ioo 0 1) volume := by rfl

@[simp]
theorem memWeightedL2NearZero_iff (α : ℝ) (ψ : ℝ → ℝ) :
    MemWeightedL2NearZero α ψ ↔
      IntegrableOn (fun x ↦ (ψ x) ^ 2 * x ^ (-α)) (Ioo 0 1) volume := by rfl

/-- Weighted $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ membership near $x = \infty$
(`Quantum_confinement.tex:435-442`). -/
def MemWeightedL2NearInfty (α : ℝ) (ψ : ℝ → ℝ) : Prop :=
  IntegrableOn (fun x ↦ (ψ x) ^ 2 * x ^ (-α)) (Ioi 1) volume

theorem memWeightedL2NearInfty_def (α : ℝ) (ψ : ℝ → ℝ) :
    MemWeightedL2NearInfty α ψ =
      IntegrableOn (fun x ↦ (ψ x) ^ 2 * x ^ (-α)) (Ioi 1) volume := by rfl

@[simp]
theorem memWeightedL2NearInfty_iff (α : ℝ) (ψ : ℝ → ℝ) :
    MemWeightedL2NearInfty α ψ ↔
      IntegrableOn (fun x ↦ (ψ x) ^ 2 * x ^ (-α)) (Ioi 1) volume := by rfl

/-- Under the unitary gauge transformation $U_\alpha : \psi \mapsto x^{-\alpha/2}\psi$, unweighted
$L^2((0, 1), \mathrm{d}x)$ membership is equivalent to `MemWeightedL2NearZero α ψ`
(`Quantum_confinement.tex:435-442`). -/
theorem integrableOn_grushinGaugeMap_sq_Ioo_iff (α : ℝ) (ψ : ℝ → ℝ) :
    IntegrableOn (fun x ↦ (grushinGaugeMap α ψ x) ^ 2) (Ioo 0 1) volume ↔
      MemWeightedL2NearZero α ψ :=
  integrableOn_grushinGaugeMap_sq_iff α ψ (fun _ hx ↦ hx.1) measurableSet_Ioo

/-- Under the unitary gauge transformation $U_\alpha : \psi \mapsto x^{-\alpha/2}\psi$, unweighted
$L^2((1, \infty), \mathrm{d}x)$ membership is equivalent to `MemWeightedL2NearInfty α ψ`
(`Quantum_confinement.tex:435-442`). -/
theorem integrableOn_grushinGaugeMap_sq_Ioi_iff (α : ℝ) (ψ : ℝ → ℝ) :
    IntegrableOn (fun x ↦ (grushinGaugeMap α ψ x) ^ 2) (Ioi 1) volume ↔
      MemWeightedL2NearInfty α ψ :=
  integrableOn_grushinGaugeMap_sq_iff α ψ (fun _ (hx : 1 < _) ↦ zero_lt_one.trans hx)
    measurableSet_Ioi

/-! ### Private Measure-Theoretic Comparison Helpers -/

private theorem integrableOn_of_nonneg_le {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf_meas : Measurable f) (hg : IntegrableOn g s volume)
    (h_nonneg : ∀ x ∈ s, 0 ≤ f x) (h_le : ∀ x ∈ s, f x ≤ g x) :
    IntegrableOn f s volume := by
  refine Integrable.mono' hg hf_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [Real.norm_of_nonneg (h_nonneg x hx)]
  exact h_le x hx

private theorem not_integrableOn_of_nonneg_le {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hg_meas : Measurable g) (hg_not : ¬ IntegrableOn g s volume)
    (h_nonneg : ∀ x ∈ s, 0 ≤ g x) (h_le : ∀ x ∈ s, g x ≤ f x) :
    ¬ IntegrableOn f s volume :=
  fun hf ↦ hg_not (integrableOn_of_nonneg_le hs hg_meas hf h_nonneg h_le)

private theorem not_integrableOn_const_mul {g : ℝ → ℝ} {s : Set ℝ} {c : ℝ} (hc : c ≠ 0)
    (hg : ¬ IntegrableOn g s volume) :
    ¬ IntegrableOn (fun x ↦ c * g x) s volume := by
  intro h
  apply hg
  have h' : IntegrableOn (fun x ↦ c⁻¹ * (c * g x)) s volume := h.const_mul c⁻¹
  convert h' using 1
  ext x
  exact (inv_mul_cancel_left₀ hc (g x)).symm

private theorem rpow_sq_mul_rpow_neg (α β : ℝ) {x : ℝ} (hx : 0 < x) :
    (x ^ β) ^ 2 * x ^ (-α) = x ^ (2 * β - α) := by
  rw [← Real.rpow_natCast (x ^ β) 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  ring_nf

/-! ### Regime 1 & 2: Zero Fourier Mode ($\xi = 0$) -/

/-- The constant solution $\psi_1(x) = 1$ belongs to $L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$ if and
only if $\alpha < 1$ (`Quantum_confinement.tex:443`). -/
theorem memWeightedL2NearZero_const_one_iff (α : ℝ) :
    MemWeightedL2NearZero α (fun _ ↦ 1) ↔ α < 1 := by
  simp only [memWeightedL2NearZero_iff, one_pow, one_mul]
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- The constant solution $\psi_1(x) = 1$ belongs to $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$
if and only if $1 < \alpha$ (`Quantum_confinement.tex:443`). -/
theorem memWeightedL2NearInfty_const_one_iff (α : ℝ) :
    MemWeightedL2NearInfty α (fun _ ↦ 1) ↔ 1 < α := by
  simp only [memWeightedL2NearInfty_iff, one_pow, one_mul]
  rw [integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- The power solution $\psi_2(x) = x^{1+\alpha}$ belongs to
$L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$ if and only if $-3 < \alpha$
(`Quantum_confinement.tex:443`). -/
theorem memWeightedL2NearZero_rpow_one_add_iff (α : ℝ) :
    MemWeightedL2NearZero α (fun x ↦ x ^ (1 + α)) ↔ -3 < α := by
  rw [memWeightedL2NearZero_iff]
  have hcongr :
      IntegrableOn (fun x : ℝ ↦ (x ^ (1 + α)) ^ 2 * x ^ (-α)) (Ioo (0 : ℝ) 1) volume ↔
        IntegrableOn (fun x : ℝ ↦ x ^ (2 + α)) (Ioo (0 : ℝ) 1) volume := by
    refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [rpow_sq_mul_rpow_neg α (1 + α) hx.1]
    ring_nf
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- The power solution $\psi_2(x) = x^{1+\alpha}$ belongs to
$L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ if and only if $\alpha < -3$
(`Quantum_confinement.tex:443`). -/
theorem memWeightedL2NearInfty_rpow_one_add_iff (α : ℝ) :
    MemWeightedL2NearInfty α (fun x ↦ x ^ (1 + α)) ↔ α < -3 := by
  rw [memWeightedL2NearInfty_iff]
  have hcongr :
      IntegrableOn (fun x : ℝ ↦ (x ^ (1 + α)) ^ 2 * x ^ (-α)) (Ioi (1 : ℝ)) volume ↔
        IntegrableOn (fun x : ℝ ↦ x ^ (2 + α)) (Ioi (1 : ℝ)) volume := by
    refine integrableOn_congr_fun (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
    rw [rpow_sq_mul_rpow_neg α (1 + α) (zero_lt_one.trans hx)]
    ring_nf
  rw [hcongr, integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- Both $\xi = 0, \alpha \neq -1$ fundamental solutions $\psi_1(x) = 1$ and
$\psi_2(x) = x^{1+\alpha}$ belong to $L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$ if and only if
$\alpha \in (-3, 1)$ (`Quantum_confinement.tex:443`). -/
theorem memWeightedL2NearZero_zero_mode_both_iff (α : ℝ) :
    MemWeightedL2NearZero α (fun _ ↦ 1) ∧
      MemWeightedL2NearZero α (fun x ↦ x ^ (1 + α)) ↔ α ∈ Ioo (-3) 1 := by
  rw [memWeightedL2NearZero_const_one_iff, memWeightedL2NearZero_rpow_one_add_iff, mem_Ioo,
    and_comm]

/-- For every $\alpha \in \mathbb{R}$, the $\xi = 0$ fundamental solutions $\psi_1(x) = 1$ and
$\psi_2(x) = x^{1+\alpha}$ never BOTH belong to $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$, so
$x = \infty$ is always in the limit-point case (`Quantum_confinement.tex:443-446`). -/
theorem not_memWeightedL2NearInfty_zero_mode_both (α : ℝ) :
    ¬ (MemWeightedL2NearInfty α (fun _ ↦ 1) ∧
      MemWeightedL2NearInfty α (fun x ↦ x ^ (1 + α))) := by
  rw [memWeightedL2NearInfty_const_one_iff, memWeightedL2NearInfty_rpow_one_add_iff]
  rintro ⟨h1, h2⟩
  linarith

/-- Sharp repair for the prose statement at `Quantum_confinement.tex:443` ("Moreover,
$\psi_1, \psi_2 \notin L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ for every
$\alpha \in \mathbb{R}$"): individually, neither $\psi_1 = 1$ nor $\psi_2(x) = x^{1+\alpha}$
belongs to $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ if and only if $\alpha \in [-3, 1]$
(whereas for all $\alpha \in \mathbb{R}$ they never both belong to
$L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$). -/
theorem memWeightedL2NearInfty_zero_mode_neither_iff (α : ℝ) :
    ¬ MemWeightedL2NearInfty α (fun _ ↦ 1) ∧
      ¬ MemWeightedL2NearInfty α (fun x ↦ x ^ (1 + α)) ↔ α ∈ Icc (-3) 1 := by
  rw [memWeightedL2NearInfty_const_one_iff, memWeightedL2NearInfty_rpow_one_add_iff, mem_Icc,
    not_lt, not_lt, and_comm]

/-- Counterexample to the literal individual reading of `Quantum_confinement.tex:443` at
$\alpha = 2$: $\psi_1 = 1 \in L^2((1, \infty), x^{-2}\,\mathrm{d}x)$ since
$\int_1^\infty x^{-2}\,\mathrm{d}x = 1 < \infty$, while
$\psi_2(x) = x^3 \notin L^2((1, \infty), x^{-2}\,\mathrm{d}x)$. -/
theorem memWeightedL2NearInfty_const_one_two :
    MemWeightedL2NearInfty 2 (fun _ ↦ 1) ∧
      ¬ MemWeightedL2NearInfty 2 (fun x ↦ x ^ (1 + (2 : ℝ))) := by
  rw [memWeightedL2NearInfty_const_one_iff, memWeightedL2NearInfty_rpow_one_add_iff]
  norm_num

/-- At $\alpha = -1, \xi = 0$, the first fundamental solution $\psi_1(x) = 1$ belongs to
$L^2((0, 1), x\,\mathrm{d}x)$ (`Quantum_confinement.tex:443`). -/
theorem memWeightedL2NearZero_neg_one_const_one :
    MemWeightedL2NearZero (-1) (fun _ ↦ 1) := by
  rw [memWeightedL2NearZero_const_one_iff]
  norm_num

/-- At $\alpha = -1, \xi = 0$, the first fundamental solution $\psi_1(x) = 1$ does not belong to
$L^2((1, \infty), x\,\mathrm{d}x)$ (`Quantum_confinement.tex:443`). -/
theorem not_memWeightedL2NearInfty_neg_one_const_one :
    ¬ MemWeightedL2NearInfty (-1) (fun _ ↦ 1) := by
  rw [memWeightedL2NearInfty_const_one_iff]
  norm_num

/-- At $\alpha = -1, \xi = 0$, the second fundamental solution $\psi_2(x) = \log x$ belongs to
$L^2((0, 1), x\,\mathrm{d}x)$ (`Quantum_confinement.tex:443`). -/
theorem memWeightedL2NearZero_neg_one_log :
    MemWeightedL2NearZero (-1) Real.log := by
  rw [memWeightedL2NearZero_iff]
  have h_four_int :
      IntegrableOn (fun x : ℝ ↦ (4 : ℝ) * x ^ (0 : ℝ)) (Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (by norm_num : (-1 : ℝ) < 0)).const_mul 4
  refine integrableOn_of_nonneg_le measurableSet_Ioo (by fun_prop) h_four_int
    (fun x hx ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.1.le _)) (fun x hx ↦ ?_)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hlog_inv : Real.log ((Real.sqrt x)⁻¹) ≤ (Real.sqrt x)⁻¹ := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
    linarith
  rw [Real.log_inv, Real.log_sqrt hx.1.le] at hlog_inv
  have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
  have h_neg_log_le : -Real.log x ≤ 2 * (Real.sqrt x)⁻¹ := by linarith
  have h_sq_le : (Real.log x) ^ 2 ≤ (2 * (Real.sqrt x)⁻¹) ^ 2 := by
    have h_abs : |Real.log x| ≤ |2 * (Real.sqrt x)⁻¹| := by
      rw [abs_of_nonpos hlog_nonpos, abs_of_pos (by positivity)]
      exact h_neg_log_le
    exact sq_le_sq.mpr h_abs
  have h_rpow : x ^ (-(-1 : ℝ)) = x := by
    rw [neg_neg, Real.rpow_one]
  rw [h_rpow, Real.rpow_zero, mul_one]
  calc
    (Real.log x) ^ 2 * x ≤ (2 * (Real.sqrt x)⁻¹) ^ 2 * x :=
      mul_le_mul_of_nonneg_right h_sq_le hx.1.le
    _ = 4 * ((Real.sqrt x) ^ 2)⁻¹ * x := by ring
    _ = 4 * x⁻¹ * x := by rw [Real.sq_sqrt hx.1.le]
    _ = 4 := by
      rw [mul_assoc, inv_mul_cancel₀ hx.1.ne', mul_one]

/-- At $\alpha = -1, \xi = 0$, the second fundamental solution $\psi_2(x) = \log x$ does not belong
to $L^2((1, \infty), x\,\mathrm{d}x)$ (`Quantum_confinement.tex:443`). -/
theorem not_memWeightedL2NearInfty_neg_one_log :
    ¬ MemWeightedL2NearInfty (-1) Real.log := by
  rw [memWeightedL2NearInfty_iff]
  intro hint
  have hexp_gt_one : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hint_sub : IntegrableOn (fun x ↦ (Real.log x) ^ 2 * x ^ (-(-1 : ℝ)))
      (Ioi (Real.exp 1)) volume :=
    hint.mono_set (Ioi_subset_Ioi hexp_gt_one.le)
  have hnot_rpow : ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi (Real.exp 1)) volume := by
    rw [integrableOn_Ioi_rpow_iff (Real.exp_pos 1)]
    norm_num
  refine not_integrableOn_of_nonneg_le measurableSet_Ioi (by fun_prop) hnot_rpow
    (fun x (hx : Real.exp 1 < x) ↦ Real.rpow_nonneg ((Real.exp_pos 1).trans hx).le _)
    (fun x (hx : Real.exp 1 < x) ↦ ?_) hint_sub
  have hx_gt_one : 1 ≤ x := hexp_gt_one.le.trans hx.le
  have hlog_ge_one : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx.le
  have hsq_ge_one : 1 ≤ (Real.log x) ^ 2 := by
    nlinarith
  have hrpow_le_one : x ^ (-1 : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hx_gt_one (by norm_num)).trans_eq (Real.rpow_zero x)
  have hrpow_one : x ^ (-(-1 : ℝ)) = x := by
    rw [neg_neg, Real.rpow_one]
  rw [hrpow_one]
  calc
    x ^ (-1 : ℝ) ≤ 1 := hrpow_le_one
    _ = 1 * 1 := by ring
    _ ≤ (Real.log x) ^ 2 * x := mul_le_mul hsq_ge_one hx_gt_one zero_le_one (sq_nonneg _)

/-! ### Regime 3: Non-Zero Fourier Mode, Generic Parameter ($\xi \neq 0, \alpha \neq -1$) -/

/-- When $\alpha > -1$, any exponential solution $\psi(x) = \exp(c x^{1+\alpha})$ is bounded above
and below by positive constants on $(0, 1)$, so it belongs to
$L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$ if and only if $\alpha < 1$
(`Quantum_confinement.tex:448`). -/
theorem memWeightedL2NearZero_exp_rpow_iff {α : ℝ} (hα : -1 < α) (c : ℝ) :
    MemWeightedL2NearZero α (fun x ↦ Real.exp (c * x ^ (1 + α))) ↔ α < 1 := by
  have h1α : 0 < 1 + α := by linarith
  have h_rpow_iff : IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioo (0 : ℝ) 1) volume ↔ α < 1 := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    constructor <;> intro h <;> linarith
  rw [memWeightedL2NearZero_iff, ← h_rpow_iff]
  constructor
  · intro hint
    have h_const : IntegrableOn
        (fun x ↦ Real.exp (2 * |c|) * ((Real.exp (c * x ^ (1 + α))) ^ 2 * x ^ (-α)))
        (Ioo (0 : ℝ) 1) volume :=
      hint.const_mul (Real.exp (2 * |c|))
    refine integrableOn_of_nonneg_le measurableSet_Ioo (by fun_prop) h_const
      (fun x hx ↦ Real.rpow_nonneg hx.1.le _) (fun x hx ↦ ?_)
    have hrpow_le : x ^ (1 + α) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le h1α.le
    have hrpow_nonneg : 0 ≤ x ^ (1 + α) := Real.rpow_nonneg hx.1.le _
    have h_ge : -|c| ≤ c * x ^ (1 + α) := by
      calc
        -|c| = -|c| * 1 := by ring
        _ ≤ -|c| * x ^ (1 + α) :=
          mul_le_mul_of_nonpos_left hrpow_le (neg_nonpos.mpr (abs_nonneg c))
        _ ≤ c * x ^ (1 + α) :=
          mul_le_mul_of_nonneg_right (neg_abs_le c) hrpow_nonneg
    have hexp_sq : (Real.exp (c * x ^ (1 + α))) ^ 2 = Real.exp (2 * (c * x ^ (1 + α))) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have h_one_le : 1 ≤ Real.exp (2 * |c|) * (Real.exp (c * x ^ (1 + α))) ^ 2 := by
      rw [hexp_sq, ← Real.exp_add, Real.one_le_exp_iff]
      linarith
    calc
      x ^ (-α) = 1 * x ^ (-α) := (one_mul _).symm
      _ ≤ (Real.exp (2 * |c|) * (Real.exp (c * x ^ (1 + α))) ^ 2) * x ^ (-α) :=
        mul_le_mul_of_nonneg_right h_one_le (Real.rpow_nonneg hx.1.le _)
      _ = Real.exp (2 * |c|) * ((Real.exp (c * x ^ (1 + α))) ^ 2 * x ^ (-α)) := by ring
  · intro hint
    have h_const : IntegrableOn (fun x : ℝ ↦ Real.exp (2 * |c|) * x ^ (-α))
        (Ioo (0 : ℝ) 1) volume :=
      hint.const_mul (Real.exp (2 * |c|))
    refine integrableOn_of_nonneg_le measurableSet_Ioo (by fun_prop) h_const
      (fun x hx ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx.1.le _)) (fun x hx ↦ ?_)
    have hrpow_le : x ^ (1 + α) ≤ 1 := Real.rpow_le_one hx.1.le hx.2.le h1α.le
    have hrpow_nonneg : 0 ≤ x ^ (1 + α) := Real.rpow_nonneg hx.1.le _
    have h_le : c * x ^ (1 + α) ≤ |c| := by
      calc
        c * x ^ (1 + α) ≤ |c| * x ^ (1 + α) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) hrpow_nonneg
        _ ≤ |c| * 1 := mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg c)
        _ = |c| := mul_one _
    have hexp_sq : (Real.exp (c * x ^ (1 + α))) ^ 2 ≤ Real.exp (2 * |c|) := by
      rw [sq, ← Real.exp_add, Real.exp_le_exp]
      linarith
    exact mul_le_mul_of_nonneg_right hexp_sq (Real.rpow_nonneg hx.1.le _)

/-- When $\alpha > -1$, both fundamental solutions
$\psi_\pm(x) = \exp\bigl(\pm\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ belong to
$L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$ if and only if $\alpha < 1$
(`Quantum_confinement.tex:448`). -/
theorem memWeightedL2NearZero_nonzero_mode_both_iff_of_gt_neg_one {α : ℝ} (hα : -1 < α) (ξ : ℝ) :
    MemWeightedL2NearZero α (fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) ∧
      MemWeightedL2NearZero α (fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α)))) ↔ α < 1 := by
  have h1 : (fun x : ℝ ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) =
      fun x : ℝ ↦ Real.exp ((ξ / (1 + α)) * x ^ (1 + α)) := by
    ext x
    ring_nf
  have h2 : (fun x : ℝ ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α)))) =
      fun x : ℝ ↦ Real.exp ((-(ξ / (1 + α))) * x ^ (1 + α)) := by
    ext x
    ring_nf
  rw [h1, h2, memWeightedL2NearZero_exp_rpow_iff hα, memWeightedL2NearZero_exp_rpow_iff hα,
    and_self]

/-- When $\alpha > -1$ and $c > 0$, the growing exponential solution
$\psi(x) = \exp(c x^{1+\alpha})$ does not belong to $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$
(`Quantum_confinement.tex:448`). -/
theorem not_memWeightedL2NearInfty_exp_rpow_of_pos {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    ¬ MemWeightedL2NearInfty α (fun x ↦ Real.exp (c * x ^ (1 + α))) := by
  rw [memWeightedL2NearInfty_iff]
  have h1α : 0 < 1 + α := by linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((α - 1) / (1 + α))
  have hexp_ge : -1 ≤ (n : ℝ) * (1 + α) - α := by
    have hmul := (div_le_iff₀ h1α).mp hn
    linarith
  have h_coeff_pos : 0 < c ^ n / (n.factorial : ℝ) :=
    div_pos (pow_pos hc n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hnot_rpow : ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioi (1 : ℝ)) volume := by
    rw [integrableOn_Ioi_rpow_iff zero_lt_one]
    norm_num
  have hnot_scaled :
      ¬ IntegrableOn (fun x : ℝ ↦ (c ^ n / (n.factorial : ℝ)) * x ^ (-1 : ℝ))
        (Ioi (1 : ℝ)) volume :=
    not_integrableOn_const_mul h_coeff_pos.ne' hnot_rpow
  refine not_integrableOn_of_nonneg_le measurableSet_Ioi (by fun_prop) hnot_scaled
    (fun x (hx : 1 < x) ↦
      mul_nonneg h_coeff_pos.le (Real.rpow_nonneg (zero_lt_one.trans hx).le _))
    (fun x (hx : 1 < x) ↦ ?_)
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have h_arg_nonneg : 0 ≤ c * x ^ (1 + α) :=
    mul_nonneg hc.le (Real.rpow_nonneg hx_pos.le _)
  have h_taylor : (c * x ^ (1 + α)) ^ n / (n.factorial : ℝ) ≤ Real.exp (c * x ^ (1 + α)) :=
    Real.pow_div_factorial_le_exp (c * x ^ (1 + α)) h_arg_nonneg n
  have h_one_le_exp : 1 ≤ Real.exp (c * x ^ (1 + α)) :=
    Real.one_le_exp h_arg_nonneg
  have h_exp_le_sq : Real.exp (c * x ^ (1 + α)) ≤ (Real.exp (c * x ^ (1 + α))) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h_one_le_exp
  have h_pow_eq :
      ((c * x ^ (1 + α)) ^ n / (n.factorial : ℝ)) * x ^ (-α) =
        (c ^ n / (n.factorial : ℝ)) * x ^ ((n : ℝ) * (1 + α) - α) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 + α)) n, ← Real.rpow_mul hx_pos.le]
    have h_add : x ^ ((1 + α) * (n : ℝ)) * x ^ (-α) = x ^ ((n : ℝ) * (1 + α) - α) := by
      rw [← Real.rpow_add hx_pos]
      ring_nf
    calc
      c ^ n * x ^ ((1 + α) * (n : ℝ)) / (n.factorial : ℝ) * x ^ (-α) =
          (c ^ n / (n.factorial : ℝ)) * (x ^ ((1 + α) * (n : ℝ)) * x ^ (-α)) := by ring
      _ = (c ^ n / (n.factorial : ℝ)) * x ^ ((n : ℝ) * (1 + α) - α) := by rw [h_add]
  have h_rpow_le : x ^ (-1 : ℝ) ≤ x ^ ((n : ℝ) * (1 + α) - α) :=
    Real.rpow_le_rpow_of_exponent_le hx.le hexp_ge
  calc
    (c ^ n / (n.factorial : ℝ)) * x ^ (-1 : ℝ) ≤
        (c ^ n / (n.factorial : ℝ)) * x ^ ((n : ℝ) * (1 + α) - α) :=
      mul_le_mul_of_nonneg_left h_rpow_le h_coeff_pos.le
    _ = ((c * x ^ (1 + α)) ^ n / (n.factorial : ℝ)) * x ^ (-α) := h_pow_eq.symm
    _ ≤ (Real.exp (c * x ^ (1 + α))) ^ 2 * x ^ (-α) :=
      mul_le_mul_of_nonneg_right (h_taylor.trans h_exp_le_sq) (Real.rpow_nonneg hx_pos.le _)

/-- When $\alpha > -1$ and $\xi \neq 0$, one of $\psi_\pm(x) =
\exp\bigl(\pm\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ grows exponentially at $\infty$, so they
never both belong to $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$
(`Quantum_confinement.tex:448`). -/
theorem not_memWeightedL2NearInfty_nonzero_mode_both_of_gt_neg_one {α ξ : ℝ} (hα : -1 < α)
    (hξ : ξ ≠ 0) :
    ¬ (MemWeightedL2NearInfty α (fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) ∧
      MemWeightedL2NearInfty α (fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α))))) := by
  have h1α : 0 < 1 + α := by linarith
  have h1 : (fun x : ℝ ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) =
      fun x : ℝ ↦ Real.exp ((ξ / (1 + α)) * x ^ (1 + α)) := by
    ext x
    ring_nf
  have h2 : (fun x : ℝ ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α)))) =
      fun x : ℝ ↦ Real.exp ((-(ξ / (1 + α))) * x ^ (1 + α)) := by
    ext x
    ring_nf
  rw [h1, h2]
  rintro ⟨h_pos, h_neg⟩
  rcases lt_or_gt_of_ne hξ with hξ_lt | hξ_gt
  · have hc : 0 < -(ξ / (1 + α)) := by
      rw [neg_pos]
      exact div_neg_of_neg_of_pos hξ_lt h1α
    exact not_memWeightedL2NearInfty_exp_rpow_of_pos hα hc h_neg
  · have hc : 0 < ξ / (1 + α) := div_pos hξ_gt h1α
    exact not_memWeightedL2NearInfty_exp_rpow_of_pos hα hc h_pos

/-- When $\alpha < -1$, any exponential solution $\psi(x) = \exp(c x^{1+\alpha})$ converges to $1$
as $x \to \infty$ while $x^{-\alpha}\,\mathrm{d}x$ diverges, so it does not belong to
$L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ (`Quantum_confinement.tex:449`). -/
theorem not_memWeightedL2NearInfty_exp_rpow_of_lt_neg_one {α : ℝ} (hα : α < -1) (c : ℝ) :
    ¬ MemWeightedL2NearInfty α (fun x ↦ Real.exp (c * x ^ (1 + α))) := by
  rw [memWeightedL2NearInfty_iff]
  have h1α : 1 + α < 0 := by linarith
  have hnot_rpow : ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Ioi (1 : ℝ)) volume := by
    rw [integrableOn_Ioi_rpow_iff zero_lt_one]
    linarith
  have hnot_scaled :
      ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (-2 * |c|) * x ^ (-α)) (Ioi (1 : ℝ)) volume :=
    not_integrableOn_const_mul (Real.exp_pos _).ne' hnot_rpow
  refine not_integrableOn_of_nonneg_le measurableSet_Ioi (by fun_prop) hnot_scaled
    (fun x (hx : 1 < x) ↦
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (zero_lt_one.trans hx).le _))
    (fun x (hx : 1 < x) ↦ ?_)
  have hx_pos : 0 < x := zero_lt_one.trans hx
  have hrpow_le : x ^ (1 + α) ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hx.le h1α.le).trans_eq (Real.rpow_zero x)
  have hrpow_nonneg : 0 ≤ x ^ (1 + α) := Real.rpow_nonneg hx_pos.le _
  have h_ge : -|c| ≤ c * x ^ (1 + α) := by
    calc
      -|c| = -|c| * 1 := by ring
      _ ≤ -|c| * x ^ (1 + α) :=
        mul_le_mul_of_nonpos_left hrpow_le (neg_nonpos.mpr (abs_nonneg c))
      _ ≤ c * x ^ (1 + α) :=
        mul_le_mul_of_nonneg_right (neg_abs_le c) hrpow_nonneg
  have hexp_le : Real.exp (-2 * |c|) ≤ (Real.exp (c * x ^ (1 + α))) ^ 2 := by
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    linarith
  exact mul_le_mul_of_nonneg_right hexp_le (Real.rpow_nonneg hx_pos.le _)

/-- When $\alpha < -1$, neither of
$\psi_\pm(x) = \exp\bigl(\pm\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ belongs to
$L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ (`Quantum_confinement.tex:449`). -/
theorem not_memWeightedL2NearInfty_nonzero_mode_both_of_lt_neg_one {α : ℝ} (hα : α < -1) (ξ : ℝ) :
    ¬ (MemWeightedL2NearInfty α (fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) ∧
      MemWeightedL2NearInfty α (fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α))))) := by
  rintro ⟨h1, _⟩
  have heq : (fun x : ℝ ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) =
      fun x : ℝ ↦ Real.exp ((ξ / (1 + α)) * x ^ (1 + α)) := by
    ext x
    ring_nf
  rw [heq] at h1
  exact not_memWeightedL2NearInfty_exp_rpow_of_lt_neg_one hα (ξ / (1 + α)) h1

/-- When $\alpha < -1$ and $c > 0$, $\psi(x) = \exp(c x^{1+\alpha})$ diverges exponentially as
$x \to 0^+$, so it does not belong to $L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$
(`Quantum_confinement.tex:449`). -/
theorem not_memWeightedL2NearZero_exp_rpow_of_pos {α c : ℝ} (hα : α < -1) (hc : 0 < c) :
    ¬ MemWeightedL2NearZero α (fun x ↦ Real.exp (c * x ^ (1 + α))) := by
  rw [memWeightedL2NearZero_iff]
  have h1α : 0 < -(1 + α) := by linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((1 - α) / -(1 + α))
  have hexp_le : (n : ℝ) * (1 + α) - α ≤ -1 := by
    have hmul := (div_le_iff₀ h1α).mp hn
    linarith
  have h_coeff_pos : 0 < c ^ n / (n.factorial : ℝ) :=
    div_pos (pow_pos hc n) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hnot_rpow : ¬ IntegrableOn (fun x : ℝ ↦ x ^ (-1 : ℝ)) (Ioo (0 : ℝ) 1) volume := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
    norm_num
  have hnot_scaled :
      ¬ IntegrableOn (fun x : ℝ ↦ (c ^ n / (n.factorial : ℝ)) * x ^ (-1 : ℝ))
        (Ioo (0 : ℝ) 1) volume :=
    not_integrableOn_const_mul h_coeff_pos.ne' hnot_rpow
  refine not_integrableOn_of_nonneg_le measurableSet_Ioo (by fun_prop) hnot_scaled
    (fun x hx ↦ mul_nonneg h_coeff_pos.le (Real.rpow_nonneg hx.1.le _))
    (fun x hx ↦ ?_)
  have h_arg_nonneg : 0 ≤ c * x ^ (1 + α) :=
    mul_nonneg hc.le (Real.rpow_nonneg hx.1.le _)
  have h_taylor : (c * x ^ (1 + α)) ^ n / (n.factorial : ℝ) ≤ Real.exp (c * x ^ (1 + α)) :=
    Real.pow_div_factorial_le_exp (c * x ^ (1 + α)) h_arg_nonneg n
  have h_one_le_exp : 1 ≤ Real.exp (c * x ^ (1 + α)) :=
    Real.one_le_exp h_arg_nonneg
  have h_exp_le_sq : Real.exp (c * x ^ (1 + α)) ≤ (Real.exp (c * x ^ (1 + α))) ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (Real.exp_pos _).le h_one_le_exp
  have h_pow_eq :
      ((c * x ^ (1 + α)) ^ n / (n.factorial : ℝ)) * x ^ (-α) =
        (c ^ n / (n.factorial : ℝ)) * x ^ ((n : ℝ) * (1 + α) - α) := by
    rw [mul_pow, ← Real.rpow_natCast (x ^ (1 + α)) n, ← Real.rpow_mul hx.1.le]
    have h_add : x ^ ((1 + α) * (n : ℝ)) * x ^ (-α) = x ^ ((n : ℝ) * (1 + α) - α) := by
      rw [← Real.rpow_add hx.1]
      ring_nf
    calc
      c ^ n * x ^ ((1 + α) * (n : ℝ)) / (n.factorial : ℝ) * x ^ (-α) =
          (c ^ n / (n.factorial : ℝ)) * (x ^ ((1 + α) * (n : ℝ)) * x ^ (-α)) := by ring
      _ = (c ^ n / (n.factorial : ℝ)) * x ^ ((n : ℝ) * (1 + α) - α) := by rw [h_add]
  have h_rpow_le : x ^ (-1 : ℝ) ≤ x ^ ((n : ℝ) * (1 + α) - α) :=
    Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hexp_le
  calc
    (c ^ n / (n.factorial : ℝ)) * x ^ (-1 : ℝ) ≤
        (c ^ n / (n.factorial : ℝ)) * x ^ ((n : ℝ) * (1 + α) - α) :=
      mul_le_mul_of_nonneg_left h_rpow_le h_coeff_pos.le
    _ = ((c * x ^ (1 + α)) ^ n / (n.factorial : ℝ)) * x ^ (-α) := h_pow_eq.symm
    _ ≤ (Real.exp (c * x ^ (1 + α))) ^ 2 * x ^ (-α) :=
      mul_le_mul_of_nonneg_right (h_taylor.trans h_exp_le_sq) (Real.rpow_nonneg hx.1.le _)

/-- When $\alpha < -1$ and $\xi \neq 0$, one of
$\psi_\pm(x) = \exp\bigl(\pm\frac{\xi x^{1+\alpha}}{1+\alpha}\bigr)$ diverges exponentially at
$x = 0$, so they never both belong to $L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$
(`Quantum_confinement.tex:449`). -/
theorem not_memWeightedL2NearZero_nonzero_mode_both_of_lt_neg_one {α ξ : ℝ} (hα : α < -1)
    (hξ : ξ ≠ 0) :
    ¬ (MemWeightedL2NearZero α (fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) ∧
      MemWeightedL2NearZero α (fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α))))) := by
  have h1α : 1 + α < 0 := by linarith
  have h1 : (fun x : ℝ ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) =
      fun x : ℝ ↦ Real.exp ((ξ / (1 + α)) * x ^ (1 + α)) := by
    ext x
    ring_nf
  have h2 : (fun x : ℝ ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α)))) =
      fun x : ℝ ↦ Real.exp ((-(ξ / (1 + α))) * x ^ (1 + α)) := by
    ext x
    ring_nf
  rw [h1, h2]
  rintro ⟨h_pos, h_neg⟩
  rcases lt_or_gt_of_ne hξ with hξ_lt | hξ_gt
  · have hc : 0 < ξ / (1 + α) := div_pos_of_neg_of_neg hξ_lt h1α
    exact not_memWeightedL2NearZero_exp_rpow_of_pos hα hc h_pos
  · have hc : 0 < -(ξ / (1 + α)) := by
      rw [neg_pos]
      exact div_neg_of_pos_of_neg hξ_gt h1α
    exact not_memWeightedL2NearZero_exp_rpow_of_pos hα hc h_neg

/-! ### Regime 4: Non-Zero Fourier Mode, Critical Parameter ($\xi \neq 0, \alpha = -1$) -/

/-- At $\alpha = -1$, the power function $\psi(x) = x^\xi$ belongs to $L^2((0, 1), x\,\mathrm{d}x)$
if and only if $-1 < \xi$ (`Quantum_confinement.tex:450`). -/
theorem memWeightedL2NearZero_neg_one_rpow_iff (ξ : ℝ) :
    MemWeightedL2NearZero (-1) (fun x ↦ x ^ ξ) ↔ -1 < ξ := by
  rw [memWeightedL2NearZero_iff]
  have hcongr :
      IntegrableOn (fun x : ℝ ↦ (x ^ ξ) ^ 2 * x ^ (-(-1 : ℝ))) (Ioo (0 : ℝ) 1) volume ↔
        IntegrableOn (fun x : ℝ ↦ x ^ (2 * ξ + 1)) (Ioo (0 : ℝ) 1) volume := by
    refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [rpow_sq_mul_rpow_neg (-1) ξ hx.1]
    ring_nf
  rw [hcongr, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- At $\alpha = -1$, the power function $\psi(x) = x^\xi$ belongs to
$L^2((1, \infty), x\,\mathrm{d}x)$ if and only if $\xi < -1$ (`Quantum_confinement.tex:450`). -/
theorem memWeightedL2NearInfty_neg_one_rpow_iff (ξ : ℝ) :
    MemWeightedL2NearInfty (-1) (fun x ↦ x ^ ξ) ↔ ξ < -1 := by
  rw [memWeightedL2NearInfty_iff]
  have hcongr :
      IntegrableOn (fun x : ℝ ↦ (x ^ ξ) ^ 2 * x ^ (-(-1 : ℝ))) (Ioi (1 : ℝ)) volume ↔
        IntegrableOn (fun x : ℝ ↦ x ^ (2 * ξ + 1)) (Ioi (1 : ℝ)) volume := by
    refine integrableOn_congr_fun (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
    rw [rpow_sq_mul_rpow_neg (-1) ξ (zero_lt_one.trans hx)]
    ring_nf
  rw [hcongr, integrableOn_Ioi_rpow_iff zero_lt_one]
  constructor <;> intro h <;> linarith

/-- At $\alpha = -1$, both fundamental solutions $\psi_1(x) = x^\xi$ and $\psi_2(x) = x^{-\xi}$
belong to $L^2((0, 1), x\,\mathrm{d}x)$ if and only if $\xi \in (-1, 1)$
(`Quantum_confinement.tex:450`). -/
theorem memWeightedL2NearZero_neg_one_rpow_pair_iff (ξ : ℝ) :
    MemWeightedL2NearZero (-1) (fun x ↦ x ^ ξ) ∧
      MemWeightedL2NearZero (-1) (fun x ↦ x ^ (-ξ)) ↔ ξ ∈ Ioo (-1) 1 := by
  rw [memWeightedL2NearZero_neg_one_rpow_iff, memWeightedL2NearZero_neg_one_rpow_iff, mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- At $\alpha = -1$, the fundamental solutions $\psi_1(x) = x^\xi$ and $\psi_2(x) = x^{-\xi}$
never both belong to $L^2((1, \infty), x\,\mathrm{d}x)$ (`Quantum_confinement.tex:450`). -/
theorem not_memWeightedL2NearInfty_neg_one_rpow_pair (ξ : ℝ) :
    ¬ (MemWeightedL2NearInfty (-1) (fun x ↦ x ^ ξ) ∧
      MemWeightedL2NearInfty (-1) (fun x ↦ x ^ (-ξ))) := by
  rw [memWeightedL2NearInfty_neg_one_rpow_iff, memWeightedL2NearInfty_neg_one_rpow_iff]
  rintro ⟨h1, h2⟩
  linarith

/-! ### Unified Limit-Point / Limit-Circle Endpoint Classification -/

/-- Weyl limit-circle condition at $x = 0$ for the fiber mode $(\alpha, \xi)$: both linearly
independent fundamental solutions of the reduced fiber ODE (Equation (6)) belong to
$L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$ (`Quantum_confinement.tex:430-450`). -/
def IsEndpointLimitCircleAtZero (α ξ : ℝ) : Prop :=
  (ξ = 0 ∧ α = -1 ∧
      MemWeightedL2NearZero (-1) (fun _ ↦ 1) ∧ MemWeightedL2NearZero (-1) Real.log) ∨
    (ξ = 0 ∧ α ≠ -1 ∧
      MemWeightedL2NearZero α (fun _ ↦ 1) ∧ MemWeightedL2NearZero α (fun x ↦ x ^ (1 + α))) ∨
    (ξ ≠ 0 ∧ α = -1 ∧
      MemWeightedL2NearZero (-1) (fun x ↦ x ^ ξ) ∧
        MemWeightedL2NearZero (-1) (fun x ↦ x ^ (-ξ))) ∨
    (ξ ≠ 0 ∧ α ≠ -1 ∧
      MemWeightedL2NearZero α (fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) ∧
        MemWeightedL2NearZero α (fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α)))))

theorem isEndpointLimitCircleAtZero_def (α ξ : ℝ) :
    IsEndpointLimitCircleAtZero α ξ =
      ((ξ = 0 ∧ α = -1 ∧
          MemWeightedL2NearZero (-1) (fun _ ↦ 1) ∧ MemWeightedL2NearZero (-1) Real.log) ∨
        (ξ = 0 ∧ α ≠ -1 ∧
          MemWeightedL2NearZero α (fun _ ↦ 1) ∧ MemWeightedL2NearZero α (fun x ↦ x ^ (1 + α))) ∨
        (ξ ≠ 0 ∧ α = -1 ∧
          MemWeightedL2NearZero (-1) (fun x ↦ x ^ ξ) ∧
            MemWeightedL2NearZero (-1) (fun x ↦ x ^ (-ξ))) ∨
        (ξ ≠ 0 ∧ α ≠ -1 ∧
          MemWeightedL2NearZero α (fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) ∧
            MemWeightedL2NearZero α (fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α)))))) := by rfl

/-- Weyl limit-point condition at $x = 0$ for the fiber mode $(\alpha, \xi)$: at least one
fundamental solution fails to belong to $L^2((0, 1), x^{-\alpha}\,\mathrm{d}x)$
(`Quantum_confinement.tex:430-450`). -/
def IsEndpointLimitPointAtZero (α ξ : ℝ) : Prop :=
  ¬ IsEndpointLimitCircleAtZero α ξ

theorem isEndpointLimitPointAtZero_def (α ξ : ℝ) :
    IsEndpointLimitPointAtZero α ξ = ¬ IsEndpointLimitCircleAtZero α ξ := by rfl

@[simp]
theorem isEndpointLimitPointAtZero_iff (α ξ : ℝ) :
    IsEndpointLimitPointAtZero α ξ ↔ ¬ IsEndpointLimitCircleAtZero α ξ := by rfl

/-- Weyl limit-circle condition at $x = \infty$ for the fiber mode $(\alpha, \xi)$: both linearly
independent fundamental solutions of the reduced fiber ODE (Equation (6)) belong to
$L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$ (`Quantum_confinement.tex:430-450`). -/
def IsEndpointLimitCircleAtInfty (α ξ : ℝ) : Prop :=
  (ξ = 0 ∧ α = -1 ∧
      MemWeightedL2NearInfty (-1) (fun _ ↦ 1) ∧ MemWeightedL2NearInfty (-1) Real.log) ∨
    (ξ = 0 ∧ α ≠ -1 ∧
      MemWeightedL2NearInfty α (fun _ ↦ 1) ∧ MemWeightedL2NearInfty α (fun x ↦ x ^ (1 + α))) ∨
    (ξ ≠ 0 ∧ α = -1 ∧
      MemWeightedL2NearInfty (-1) (fun x ↦ x ^ ξ) ∧
        MemWeightedL2NearInfty (-1) (fun x ↦ x ^ (-ξ))) ∨
    (ξ ≠ 0 ∧ α ≠ -1 ∧
      MemWeightedL2NearInfty α (fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) ∧
        MemWeightedL2NearInfty α (fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α)))))

theorem isEndpointLimitCircleAtInfty_def (α ξ : ℝ) :
    IsEndpointLimitCircleAtInfty α ξ =
      ((ξ = 0 ∧ α = -1 ∧
          MemWeightedL2NearInfty (-1) (fun _ ↦ 1) ∧ MemWeightedL2NearInfty (-1) Real.log) ∨
        (ξ = 0 ∧ α ≠ -1 ∧
          MemWeightedL2NearInfty α (fun _ ↦ 1) ∧
            MemWeightedL2NearInfty α (fun x ↦ x ^ (1 + α))) ∨
        (ξ ≠ 0 ∧ α = -1 ∧
          MemWeightedL2NearInfty (-1) (fun x ↦ x ^ ξ) ∧
            MemWeightedL2NearInfty (-1) (fun x ↦ x ^ (-ξ))) ∨
        (ξ ≠ 0 ∧ α ≠ -1 ∧
          MemWeightedL2NearInfty α (fun x ↦ Real.exp (ξ * x ^ (1 + α) / (1 + α))) ∧
            MemWeightedL2NearInfty α (fun x ↦ Real.exp (-(ξ * x ^ (1 + α) / (1 + α)))))) := by rfl

/-- Weyl limit-point condition at $x = \infty$ for the fiber mode $(\alpha, \xi)$: at least one
fundamental solution fails to belong to $L^2((1, \infty), x^{-\alpha}\,\mathrm{d}x)$
(`Quantum_confinement.tex:430-450`). -/
def IsEndpointLimitPointAtInfty (α ξ : ℝ) : Prop :=
  ¬ IsEndpointLimitCircleAtInfty α ξ

theorem isEndpointLimitPointAtInfty_def (α ξ : ℝ) :
    IsEndpointLimitPointAtInfty α ξ = ¬ IsEndpointLimitCircleAtInfty α ξ := by rfl

@[simp]
theorem isEndpointLimitPointAtInfty_iff (α ξ : ℝ) :
    IsEndpointLimitPointAtInfty α ξ ↔ ¬ IsEndpointLimitCircleAtInfty α ξ := by rfl

/-- The Weyl essential self-adjointness criterion for the fiber Sturm–Liouville operator
$A_\alpha(\xi)$: both endpoints $x = 0$ and $x = \infty$ are in the limit-point case for the
effective potential $V_{\alpha,\xi}$ (`Quantum_confinement.tex:430, 451`). -/
def IsBothEndpointsLimitPoint (α ξ : ℝ) : Prop :=
  IsEndpointLimitPointAtZero α ξ ∧ IsEndpointLimitPointAtInfty α ξ

theorem isBothEndpointsLimitPoint_def (α ξ : ℝ) :
    IsBothEndpointsLimitPoint α ξ =
      (IsEndpointLimitPointAtZero α ξ ∧ IsEndpointLimitPointAtInfty α ξ) := by rfl

theorem isBothEndpointsLimitPoint_iff (α ξ : ℝ) :
    IsBothEndpointsLimitPoint α ξ ↔
      IsEndpointLimitPointAtZero α ξ ∧ IsEndpointLimitPointAtInfty α ξ := by rfl

/-- For every $(\alpha, \xi) \in \mathbb{R}^2$, the endpoint $x = \infty$ is never limit-circle
(`Quantum_confinement.tex:443-450`). -/
theorem not_isEndpointLimitCircleAtInfty (α ξ : ℝ) :
    ¬ IsEndpointLimitCircleAtInfty α ξ := by
  rw [isEndpointLimitCircleAtInfty_def]
  rintro (⟨_, _, h1, _⟩ | ⟨_, _, h12⟩ | ⟨_, _, h12⟩ | ⟨hξ, hα, h12⟩)
  · exact not_memWeightedL2NearInfty_neg_one_const_one h1
  · exact not_memWeightedL2NearInfty_zero_mode_both α h12
  · exact not_memWeightedL2NearInfty_neg_one_rpow_pair ξ h12
  · rcases lt_or_gt_of_ne hα with hα_lt | hα_gt
    · exact not_memWeightedL2NearInfty_nonzero_mode_both_of_lt_neg_one hα_lt ξ h12
    · exact not_memWeightedL2NearInfty_nonzero_mode_both_of_gt_neg_one hα_gt hξ h12

/-- For every $(\alpha, \xi) \in \mathbb{R}^2$, the endpoint $x = \infty$ is in the Weyl
limit-point case (`Quantum_confinement.tex:443-450`). -/
theorem isEndpointLimitPointAtInfty (α ξ : ℝ) :
    IsEndpointLimitPointAtInfty α ξ :=
  not_isEndpointLimitCircleAtInfty α ξ

/-- Because $x = \infty$ is always limit-point, both endpoints are limit-point if and only if
$x = 0$ is limit-point (`Quantum_confinement.tex:445-451`). -/
theorem isBothEndpointsLimitPoint_iff_atZero (α ξ : ℝ) :
    IsBothEndpointsLimitPoint α ξ ↔ IsEndpointLimitPointAtZero α ξ := by
  rw [isBothEndpointsLimitPoint_iff]
  exact and_iff_left (isEndpointLimitPointAtInfty α ξ)

/-- Zero-frequency limit-circle classification at $x = 0$ (`Quantum_confinement.tex:445-446`):
$V_{\alpha, 0}$ is limit-circle at $0$ if and only if $\alpha \in (-3, 1)$. -/
theorem isEndpointLimitCircleAtZero_zero_freq_iff (α : ℝ) :
    IsEndpointLimitCircleAtZero α 0 ↔ α ∈ Ioo (-3) 1 := by
  rw [isEndpointLimitCircleAtZero_def]
  by_cases hα : α = -1
  · subst hα
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false,
      memWeightedL2NearZero_neg_one_const_one, memWeightedL2NearZero_neg_one_log, and_self,
      mem_Ioo]
    norm_num
  · simp only [true_and, hα, false_and, ne_eq, not_false_eq_true, not_true_eq_false, or_false,
      false_or]
    exact memWeightedL2NearZero_zero_mode_both_iff α

/-- Zero-frequency limit-point classification (`Quantum_confinement.tex:445-446`):
$V_{\alpha, 0}$ is limit-point at both $0$ and $\infty$ if and only if $\alpha \notin (-3, 1)$. -/
theorem isBothEndpointsLimitPoint_zero_freq_iff (α : ℝ) :
    IsBothEndpointsLimitPoint α 0 ↔ α ∉ Ioo (-3) 1 := by
  rw [isBothEndpointsLimitPoint_iff_atZero, isEndpointLimitPointAtZero_iff,
    isEndpointLimitCircleAtZero_zero_freq_iff]

/-- Exact characterization of the limit-circle regime at $x = 0$ across all $(\alpha, \xi) \in
\mathbb{R}^2$ (`Quantum_confinement.tex:443-458`). -/
theorem isEndpointLimitCircleAtZero_iff (α ξ : ℝ) :
    IsEndpointLimitCircleAtZero α ξ ↔
      α ∈ Ioo (-1) 1 ∨ (α = -1 ∧ ξ ∈ Ioo (-1) 1) ∨ (α ∈ Ioo (-3) (-1) ∧ ξ = 0) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [isEndpointLimitCircleAtZero_zero_freq_iff]
    simp only [mem_Ioo, and_true]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy α (-1) with hlt | rfl | hgt
      · exact Or.inr (Or.inr ⟨h1, hlt⟩)
      · exact Or.inr (Or.inl ⟨rfl, by norm_num, by norm_num⟩)
      · exact Or.inl ⟨hgt, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨rfl, _, _⟩ | ⟨h1, h2⟩)
      · exact ⟨by linarith, h2⟩
      · exact ⟨by norm_num, by norm_num⟩
      · exact ⟨h1, by linarith⟩
  · rw [isEndpointLimitCircleAtZero_def]
    by_cases hα : α = -1
    · subst hα
      simp only [hξ, false_and, ne_eq, not_false_eq_true, true_and, not_true_eq_false, or_false,
        false_or, memWeightedL2NearZero_neg_one_rpow_pair_iff, mem_Ioo, and_false]
      constructor
      · intro h
        exact Or.inr ⟨h.1, h.2⟩
      · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
        · linarith
        · exact ⟨h1, h2⟩
    · simp only [hξ, false_and, ne_eq, not_false_eq_true, true_and, hα, or_false, false_or,
        and_false]
      rcases lt_or_gt_of_ne hα with hα_lt | hα_gt
      · refine ⟨fun h ↦ (not_memWeightedL2NearZero_nonzero_mode_both_of_lt_neg_one
          hα_lt hξ h).elim, ?_⟩
        rintro ⟨h1, _⟩
        linarith
      · rw [memWeightedL2NearZero_nonzero_mode_both_iff_of_gt_neg_one hα_gt]
        simp only [mem_Ioo, hα_gt, true_and]

/-! ### The Five-Regime Fiber Classification (`Quantum_confinement.tex:452-458`) -/

/-- Bullet 1 (`Quantum_confinement.tex:453`): if $\alpha \ge 1$, then both endpoints are
limit-point for every $\xi \in \mathbb{R}$. -/
theorem isBothEndpointsLimitPoint_of_one_le {α : ℝ} (hα : 1 ≤ α) (ξ : ℝ) :
    IsBothEndpointsLimitPoint α ξ := by
  rw [isBothEndpointsLimitPoint_iff_atZero, isEndpointLimitPointAtZero_iff,
    isEndpointLimitCircleAtZero_iff]
  rintro (⟨_, h1⟩ | ⟨rfl, _⟩ | ⟨⟨_, h1⟩, _⟩) <;> linarith

/-- Bullet 2 (`Quantum_confinement.tex:454`): if $\alpha \in (-1, 1)$, then $x = 0$ is limit-circle
for every $\xi \in \mathbb{R}$, so `IsBothEndpointsLimitPoint α ξ` fails for every
$\xi \in \mathbb{R}$. -/
theorem not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_one_one {α : ℝ} (hα : α ∈ Ioo (-1) 1)
    (ξ : ℝ) :
    ¬ IsBothEndpointsLimitPoint α ξ := by
  rw [isBothEndpointsLimitPoint_iff_atZero, isEndpointLimitPointAtZero_iff, not_not,
    isEndpointLimitCircleAtZero_iff]
  exact Or.inl hα

/-- Bullet 3 (`Quantum_confinement.tex:455`): if $\alpha = -1$, then both endpoints are limit-point
if and only if $\xi \notin (-1, 1)$. -/
theorem isBothEndpointsLimitPoint_neg_one_iff (ξ : ℝ) :
    IsBothEndpointsLimitPoint (-1) ξ ↔ ξ ∉ Ioo (-1) 1 := by
  rw [isBothEndpointsLimitPoint_iff_atZero, isEndpointLimitPointAtZero_iff,
    isEndpointLimitCircleAtZero_iff]
  simp [mem_Ioo]

/-- Bullet 4 (`Quantum_confinement.tex:456`): if $\alpha \in (-3, -1)$, then both endpoints are
limit-point if and only if $\xi \neq 0$. -/
theorem isBothEndpointsLimitPoint_of_mem_Ioo_neg_three_neg_one_iff {α : ℝ}
    (hα : α ∈ Ioo (-3) (-1)) (ξ : ℝ) :
    IsBothEndpointsLimitPoint α ξ ↔ ξ ≠ 0 := by
  rw [isBothEndpointsLimitPoint_iff_atZero, isEndpointLimitPointAtZero_iff,
    isEndpointLimitCircleAtZero_iff]
  have h1 : α ∉ Ioo (-1) 1 := fun h ↦ by linarith [hα.2, h.1]
  have h2 : α ≠ -1 := hα.2.ne
  simp [h1, h2, hα]

/-- Bullet 5 (`Quantum_confinement.tex:457`): if $\alpha \le -3$, then both endpoints are
limit-point for every $\xi \in \mathbb{R}$. -/
theorem isBothEndpointsLimitPoint_of_le_neg_three {α : ℝ} (hα : α ≤ -3) (ξ : ℝ) :
    IsBothEndpointsLimitPoint α ξ := by
  rw [isBothEndpointsLimitPoint_iff_atZero, isEndpointLimitPointAtZero_iff,
    isEndpointLimitCircleAtZero_iff]
  rintro (⟨h1, _⟩ | ⟨rfl, _⟩ | ⟨⟨h1, _⟩, _⟩) <;> linarith

/-! ### Theorem 4: Continuous-Frequency Confinement Regime Classification -/

/-- When $\alpha \in (-1, 1)$, the set of frequencies $\xi \in \mathbb{R}$ failing the limit-point
criterion is all of $\mathbb{R}$ (`Quantum_confinement.tex:422`). -/
theorem setOf_not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_one_one {α : ℝ}
    (hα : α ∈ Ioo (-1) 1) :
    {ξ : ℝ | ¬ IsBothEndpointsLimitPoint α ξ} = univ :=
  eq_univ_of_forall (not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_one_one hα)

/-- When $\alpha = -1$, the set of frequencies $\xi \in \mathbb{R}$ failing the limit-point
criterion is the open interval $(-1, 1)$ (`Quantum_confinement.tex:423`). -/
theorem setOf_not_isBothEndpointsLimitPoint_neg_one :
    {ξ : ℝ | ¬ IsBothEndpointsLimitPoint (-1) ξ} = Ioo (-1) 1 := by
  ext ξ
  change ¬ IsBothEndpointsLimitPoint (-1) ξ ↔ ξ ∈ Ioo (-1) 1
  rw [isBothEndpointsLimitPoint_neg_one_iff, not_not]

/-- At $\alpha = -1$, the set of non-limit-point frequencies $(-1, 1)$ has strictly positive
Lebesgue measure (`Quantum_confinement.tex:423, 428`). -/
theorem volume_setOf_not_isBothEndpointsLimitPoint_neg_one_ne_zero :
    volume {ξ : ℝ | ¬ IsBothEndpointsLimitPoint (-1) ξ} ≠ 0 := by
  rw [setOf_not_isBothEndpointsLimitPoint_neg_one, Real.volume_Ioo]
  norm_num

/-- When $\alpha \in (-3, -1)$, the only frequency $\xi \in \mathbb{R}$ failing the limit-point
criterion is $\xi = 0$ (`Quantum_confinement.tex:426`). -/
theorem setOf_not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_three_neg_one {α : ℝ}
    (hα : α ∈ Ioo (-3) (-1)) :
    {ξ : ℝ | ¬ IsBothEndpointsLimitPoint α ξ} = {0} := by
  ext ξ
  change ¬ IsBothEndpointsLimitPoint α ξ ↔ ξ ∈ ({0} : Set ℝ)
  rw [isBothEndpointsLimitPoint_of_mem_Ioo_neg_three_neg_one_iff hα, not_not, mem_singleton_iff]

/-- When $\alpha \in (-3, -1)$, the exceptional frequency set $\{0\}$ has Lebesgue measure zero
(`Quantum_confinement.tex:426`). -/
theorem volume_setOf_not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_three_neg_one {α : ℝ}
    (hα : α ∈ Ioo (-3) (-1)) :
    volume {ξ : ℝ | ¬ IsBothEndpointsLimitPoint α ξ} = 0 := by
  rw [setOf_not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_three_neg_one hα, measure_singleton]

/-- **Theorem 4 Continuous-Frequency Regime Classification** (`Quantum_confinement.tex:418-425`):
almost every Fourier frequency $\xi \in \mathbb{R}$ is in the Weyl limit-point regime at both
endpoints if and only if $\alpha \in (-\infty, -1) \cup [1, \infty)$. -/
theorem ae_isBothEndpointsLimitPoint_iff (α : ℝ) :
    (∀ᵐ ξ ∂(volume : Measure ℝ), IsBothEndpointsLimitPoint α ξ) ↔
      α ∈ Iio (-1) ∪ Ici 1 := by
  constructor
  · intro hae
    by_contra hnot
    simp only [mem_union, mem_Iio, mem_Ici, not_or, not_lt, not_le] at hnot
    rcases eq_or_lt_of_le hnot.1 with rfl | hgt
    · apply volume_setOf_not_isBothEndpointsLimitPoint_neg_one_ne_zero
      exact (ae_iff.mp hae)
    · have hmem : α ∈ Ioo (-1) 1 := ⟨hgt, hnot.2⟩
      have h_univ : volume {ξ : ℝ | ¬ IsBothEndpointsLimitPoint α ξ} = 0 := ae_iff.mp hae
      rw [setOf_not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_one_one hmem,
        Real.volume_univ] at h_univ
      exact ENNReal.top_ne_zero h_univ
  · rintro (h_lt | h_ge)
    · rcases le_or_gt α (-3) with h_le3 | h_gt3
      · exact Filter.Eventually.of_forall (isBothEndpointsLimitPoint_of_le_neg_three h_le3)
      · rw [ae_iff]
        exact volume_setOf_not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_three_neg_one
          ⟨h_gt3, h_lt⟩
    · exact Filter.Eventually.of_forall (isBothEndpointsLimitPoint_of_one_le h_ge)

/-! ### Theorem 3: Discrete-Frequency Cylindrical Confinement Regime Classification -/

/-- When $\alpha \in (-1, 1)$, all integer Fourier modes $k \in \mathbb{Z}$ fail the limit-point
criterion (`Quantum_confinement.tex:407`). -/
theorem setOf_int_not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_one_one {α : ℝ}
    (hα : α ∈ Ioo (-1) 1) :
    {k : ℤ | ¬ IsBothEndpointsLimitPoint α (k : ℝ)} = univ :=
  eq_univ_of_forall fun k ↦ not_isBothEndpointsLimitPoint_of_mem_Ioo_neg_one_one hα (k : ℝ)

/-- When $\alpha \in (-3, -1]$, the only integer Fourier mode $k \in \mathbb{Z}$ failing the
limit-point criterion is the $0^{\text{th}}$ Fourier component $k = 0$
(`Quantum_confinement.tex:408`). -/
theorem setOf_int_not_isBothEndpointsLimitPoint_of_mem_Ioc_neg_three_neg_one {α : ℝ}
    (hα : α ∈ Ioc (-3) (-1)) :
    {k : ℤ | ¬ IsBothEndpointsLimitPoint α (k : ℝ)} = {0} := by
  ext k
  change ¬ IsBothEndpointsLimitPoint α (k : ℝ) ↔ k ∈ ({0} : Set ℤ)
  rw [mem_singleton_iff]
  rcases eq_or_lt_of_le hα.2 with rfl | hlt
  · rw [isBothEndpointsLimitPoint_neg_one_iff, not_not, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
      have hk2 : k < (1 : ℤ) := by exact_mod_cast h2
      omega
    · rintro rfl
      norm_num
  · rw [isBothEndpointsLimitPoint_of_mem_Ioo_neg_three_neg_one_iff ⟨hα.1, hlt⟩, not_not,
      Int.cast_eq_zero]

/-- **Theorem 3 Discrete-Frequency Cylindrical Regime Classification**
(`Quantum_confinement.tex:403-410`): every integer Fourier mode $k \in \mathbb{Z}$ is in the Weyl
limit-point regime at both endpoints if and only if $\alpha \in (-\infty, -3] \cup [1, \infty)$. -/
theorem forall_int_isBothEndpointsLimitPoint_iff (α : ℝ) :
    (∀ k : ℤ, IsBothEndpointsLimitPoint α (k : ℝ)) ↔
      α ∈ Iic (-3) ∪ Ici 1 := by
  constructor
  · intro h_all
    by_contra hnot
    simp only [mem_union, mem_Iic, mem_Ici, not_or, not_le] at hnot
    have h0 := h_all 0
    rw [Int.cast_zero, isBothEndpointsLimitPoint_zero_freq_iff] at h0
    exact h0 ⟨hnot.1, hnot.2⟩
  · rintro (h_le | h_ge) k
    · exact isBothEndpointsLimitPoint_of_le_neg_three h_le (k : ℝ)
    · exact isBothEndpointsLimitPoint_of_one_le h_ge (k : ℝ)

end Papers.arxiv_2101_04412
